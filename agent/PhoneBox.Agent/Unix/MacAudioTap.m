// phonebox-audiotap: what the Mac is playing, as raw 16-bit stereo PCM on stdout, for the Spectrum bars widget.
//
// macOS 14.2 and later: a Core Audio process tap (a stereo mixdown of every process, or of one process with --pid)
// inside a private aggregate device, the system's own way to record what the computer plays. The first start asks
// for the "System Audio Recording Only" permission (Privacy & Security), not microphone or screen recording.
//
// Output: one line on stderr, "rate <Hz>", then little-endian 16-bit stereo frames on stdout at that rate. The tap
// is private (no other app sees it) and does not mute or change the sound. It ends when stdout closes (the agent
// stopped reading), on SIGTERM, or when the default output changes; exit codes: 0 ended, 2 unsupported macOS,
// 3 tap refused, 4 aggregate device, 5 I/O start, 6 bad arguments.
//
// It starts itself again as its own "responsible" process, so the permission is asked for and kept for this helper
// (its embedded Info.plist, MacAudioTap.plist, says why it records) rather than for the agent, which has no Info.plist.
//
// Built with clang by PhoneBox.Agent.csproj (macOS only); it runs as a child of the agent like parec on Linux.

#import <Foundation/Foundation.h>
#import <CoreAudio/CoreAudio.h>
#import <CoreAudio/CATapDescription.h>
#import <CoreAudio/AudioHardwareTapping.h>
#include <signal.h>
#include <unistd.h>
#include <errno.h>
#include <spawn.h>
#include <sys/wait.h>
#include <mach-o/dyld.h>

extern char **environ;
// libquarantine/libsystem: makes the spawned process responsible for itself, so macOS asks for (and remembers) the
// permission for this helper, whose embedded Info.plist says why it records, instead of for the agent that started it
extern int responsibility_spawnattrs_setdisclaim(posix_spawnattr_t *attrs, int disclaim) __attribute__((weak_import));

// Runs this same program again as its own responsible process and waits for it; -1 when that is not possible.
static int RespawnDisclaimed(int argc, const char *argv[])
{
    if (getenv("PHONEBOX_AUDIOTAP_CHILD") != NULL || responsibility_spawnattrs_setdisclaim == NULL) return -1;
    char path[4096];
    uint32_t size = sizeof(path);
    if (_NSGetExecutablePath(path, &size) != 0) return -1;
    posix_spawnattr_t attr;
    if (posix_spawnattr_init(&attr) != 0) return -1;
    if (responsibility_spawnattrs_setdisclaim(&attr, 1) != 0) { posix_spawnattr_destroy(&attr); return -1; }
    setenv("PHONEBOX_AUDIOTAP_CHILD", "1", 1);
    char **args = calloc((size_t)argc + 1, sizeof(char *));
    for (int i = 0; i < argc; i++) args[i] = (char *)argv[i];
    pid_t child;
    int rc = posix_spawn(&child, path, NULL, &attr, args, environ); // stdin/stdout/stderr are inherited
    posix_spawnattr_destroy(&attr);
    free(args);
    if (rc != 0) return -1;
    // pass a stop on to the child, then report how it ended (blocked, not ignored: an ignored signal is never pending)
    sigset_t set;
    sigemptyset(&set);
    sigaddset(&set, SIGTERM);
    sigaddset(&set, SIGINT);
    sigprocmask(SIG_BLOCK, &set, NULL);
    for (;;)
    {
        int status;
        pid_t done = waitpid(child, &status, WNOHANG);
        if (done == child) return WIFEXITED(status) ? WEXITSTATUS(status) : 1;
        if (done < 0 && errno != EINTR) return 1;
        sigset_t pending;
        sigpending(&pending);
        if (sigismember(&pending, SIGTERM) || sigismember(&pending, SIGINT))
        {
            int sig;
            sigwait(&set, &sig);
            kill(child, SIGTERM);
        }
        usleep(50 * 1000);
    }
}

static volatile sig_atomic_t gStop = 0;
static void onSignal(int sig) { (void)sig; gStop = 1; }

static AudioObjectID ProcessObject(pid_t pid)
{
    AudioObjectPropertyAddress addr = { kAudioHardwarePropertyTranslatePIDToProcessObject,
        kAudioObjectPropertyScopeGlobal, kAudioObjectPropertyElementMain };
    AudioObjectID obj = kAudioObjectUnknown;
    UInt32 size = sizeof(obj);
    OSStatus st = AudioObjectGetPropertyData(kAudioObjectSystemObject, &addr, sizeof(pid), &pid, &size, &obj);
    return st == noErr ? obj : kAudioObjectUnknown;
}

static NSString *TapUID(AudioObjectID tap)
{
    AudioObjectPropertyAddress addr = { kAudioTapPropertyUID, kAudioObjectPropertyScopeGlobal, kAudioObjectPropertyElementMain };
    CFStringRef uid = NULL;
    UInt32 size = sizeof(uid);
    if (AudioObjectGetPropertyData(tap, &addr, 0, NULL, &size, &uid) != noErr || uid == NULL) return nil;
    return (__bridge_transfer NSString *)uid;
}

static NSString *DefaultOutputUID(void)
{
    AudioObjectPropertyAddress addr = { kAudioHardwarePropertyDefaultSystemOutputDevice,
        kAudioObjectPropertyScopeGlobal, kAudioObjectPropertyElementMain };
    AudioObjectID dev = kAudioObjectUnknown;
    UInt32 size = sizeof(dev);
    if (AudioObjectGetPropertyData(kAudioObjectSystemObject, &addr, 0, NULL, &size, &dev) != noErr || dev == kAudioObjectUnknown)
        return nil;
    addr.mSelector = kAudioDevicePropertyDeviceUID;
    CFStringRef uid = NULL;
    size = sizeof(uid);
    if (AudioObjectGetPropertyData(dev, &addr, 0, NULL, &size, &uid) != noErr || uid == NULL) return nil;
    return (__bridge_transfer NSString *)uid;
}

static BOOL TapFormat(AudioObjectID tap, AudioStreamBasicDescription *fmt)
{
    AudioObjectPropertyAddress addr = { kAudioTapPropertyFormat, kAudioObjectPropertyScopeGlobal, kAudioObjectPropertyElementMain };
    UInt32 size = sizeof(*fmt);
    return AudioObjectGetPropertyData(tap, &addr, 0, NULL, &size, fmt) == noErr;
}

// writes all of buf, or reports that the reader has gone
static BOOL WriteAll(const void *buf, size_t len)
{
    const char *p = buf;
    while (len > 0)
    {
        ssize_t n = write(STDOUT_FILENO, p, len);
        if (n < 0) { if (errno == EINTR) continue; return NO; }
        p += n;
        len -= (size_t)n;
    }
    return YES;
}

static inline int16_t ToS16(float f)
{
    if (!(f == f)) return 0; // NaN
    if (f > 1) f = 1; else if (f < -1) f = -1;
    return (int16_t)lrintf(f * 32767.0f);
}

// The capture itself: a tap of every process (or of one), a private aggregate device clocked by the default output,
// and an I/O block that writes 16-bit stereo to stdout until told to stop.
static int Capture(pid_t pid) API_AVAILABLE(macos(14.2))
{
    signal(SIGPIPE, SIG_IGN); // a closed stdout shows up as a failed write instead
    signal(SIGTERM, onSignal);
    signal(SIGINT, onSignal);

    CATapDescription *desc;
    if (pid > 0)
    {
        AudioObjectID proc = ProcessObject(pid);
        if (proc == kAudioObjectUnknown) { fprintf(stderr, "error process %d plays no audio\n", pid); return 3; }
        desc = [[CATapDescription alloc] initStereoMixdownOfProcesses:@[ @(proc) ]];
    }
    else desc = [[CATapDescription alloc] initStereoGlobalTapButExcludeProcesses:@[]];
    desc.name = @"PhoneBox spectrum";
    desc.privateTap = YES;
    desc.muteBehavior = CATapUnmuted;

    AudioObjectID tap = kAudioObjectUnknown;
    OSStatus st = AudioHardwareCreateProcessTap(desc, &tap);
    if (st != noErr || tap == kAudioObjectUnknown) { fprintf(stderr, "error tap refused (%d)\n", (int)st); return 3; }

    NSString *tapUID = TapUID(tap);
    AudioStreamBasicDescription fmt = { 0 };
    if (tapUID == nil || !TapFormat(tap, &fmt) || fmt.mFormatID != kAudioFormatLinearPCM
        || !(fmt.mFormatFlags & kAudioFormatFlagIsFloat) || fmt.mBitsPerChannel != 32 || fmt.mChannelsPerFrame < 1)
    {
        fprintf(stderr, "error unexpected tap format\n");
        AudioHardwareDestroyProcessTap(tap);
        return 3;
    }
    const UInt32 channels = fmt.mChannelsPerFrame;
    const BOOL interleaved = !(fmt.mFormatFlags & kAudioFormatFlagIsNonInterleaved);

    // the default output drives the aggregate device's clock; without a sub-device the tap delivers nothing
    NSString *outputUID = DefaultOutputUID();
    if (outputUID == nil) { fprintf(stderr, "error no default output device\n"); AudioHardwareDestroyProcessTap(tap); return 4; }
    NSDictionary *agg = @{
        @kAudioAggregateDeviceNameKey: @"PhoneBox spectrum",
        @kAudioAggregateDeviceUIDKey: [NSUUID UUID].UUIDString,
        @kAudioAggregateDeviceMainSubDeviceKey: outputUID,
        @kAudioAggregateDeviceIsPrivateKey: @YES,
        @kAudioAggregateDeviceIsStackedKey: @NO,
        @kAudioAggregateDeviceTapAutoStartKey: @YES,
        @kAudioAggregateDeviceSubDeviceListKey: @[ @{ @kAudioSubDeviceUIDKey: outputUID } ],
        @kAudioAggregateDeviceTapListKey: @[ @{ @kAudioSubTapUIDKey: tapUID, @kAudioSubTapDriftCompensationKey: @YES } ],
    };
    AudioObjectID device = kAudioObjectUnknown;
    st = AudioHardwareCreateAggregateDevice((__bridge CFDictionaryRef)agg, &device);
    if (st != noErr) { fprintf(stderr, "error aggregate device (%d)\n", (int)st); AudioHardwareDestroyProcessTap(tap); return 4; }

    __block volatile BOOL broken = NO;
    __block int16_t *out = NULL;
    __block size_t outFrames = 0;
    AudioDeviceIOProcID proc = NULL;
    st = AudioDeviceCreateIOProcIDWithBlock(&proc, device, NULL,
        ^(const AudioTimeStamp *now, const AudioBufferList *in, const AudioTimeStamp *inTime,
          AudioBufferList *outData, const AudioTimeStamp *outTime) {
            (void)now; (void)inTime; (void)outData; (void)outTime;
            if (broken || in->mNumberBuffers == 0) return;
            UInt32 frames = interleaved ? in->mBuffers[0].mDataByteSize / (sizeof(float) * channels)
                                        : in->mBuffers[0].mDataByteSize / sizeof(float);
            if (frames == 0) return;
            if (frames > outFrames)
            {
                int16_t *grown = realloc(out, (size_t)frames * 2 * sizeof(int16_t));
                if (grown == NULL) return;
                out = grown;
                outFrames = frames;
            }
            for (UInt32 f = 0; f < frames; f++)
            {
                float l, r;
                if (interleaved)
                {
                    const float *s = (const float *)in->mBuffers[0].mData + (size_t)f * channels;
                    l = s[0];
                    r = channels > 1 ? s[1] : s[0];
                }
                else
                {
                    l = ((const float *)in->mBuffers[0].mData)[f];
                    r = in->mNumberBuffers > 1 ? ((const float *)in->mBuffers[1].mData)[f] : l;
                }
                out[2 * f] = ToS16(l);
                out[2 * f + 1] = ToS16(r);
            }
            if (!WriteAll(out, (size_t)frames * 2 * sizeof(int16_t))) broken = YES;
        });
    if (st == noErr) st = AudioDeviceStart(device, proc);
    if (st != noErr)
    {
        fprintf(stderr, "error could not start (%d)\n", (int)st);
        if (proc) AudioDeviceDestroyIOProcID(device, proc);
        AudioHardwareDestroyAggregateDevice(device);
        AudioHardwareDestroyProcessTap(tap);
        return 5;
    }
    // the aggregate device is clocked by the output it was made with: end when the default output changes
    // (speakers to headphones), and the agent starts a new tap on the new one at its next ask
    __block volatile BOOL outputChanged = NO;
    AudioObjectPropertyAddress defaultOut = { kAudioHardwarePropertyDefaultSystemOutputDevice,
        kAudioObjectPropertyScopeGlobal, kAudioObjectPropertyElementMain };
    dispatch_queue_t q = dispatch_queue_create("phonebox.audiotap.output", DISPATCH_QUEUE_SERIAL);
    AudioObjectPropertyListenerBlock onOutput = ^(UInt32 n, const AudioObjectPropertyAddress *a) { (void)n; (void)a; outputChanged = YES; };
    AudioObjectAddPropertyListenerBlock(kAudioObjectSystemObject, &defaultOut, q, onOutput);

    fprintf(stderr, "rate %.0f\n", fmt.mSampleRate);
    fflush(stderr);

    while (!gStop && !broken && !outputChanged) usleep(100 * 1000);
    AudioObjectRemovePropertyListenerBlock(kAudioObjectSystemObject, &defaultOut, q, onOutput);
    if (outputChanged) fprintf(stderr, "error the default output changed\n");

    AudioDeviceStop(device, proc);
    AudioDeviceDestroyIOProcID(device, proc);
    AudioHardwareDestroyAggregateDevice(device);
    AudioHardwareDestroyProcessTap(tap);
    free(out);
    return 0;
}

int main(int argc, const char *argv[])
{
    @autoreleasepool
    {
        pid_t pid = 0;
        for (int i = 1; i < argc; i++)
        {
            if (strcmp(argv[i], "--pid") == 0 && i + 1 < argc) pid = (pid_t)atoi(argv[++i]);
            else { fprintf(stderr, "usage: phonebox-audiotap [--pid <pid>]\n"); return 6; }
        }
        if (@available(macOS 14.2, *))
        {
            int respawned = RespawnDisclaimed(argc, argv);
            if (respawned >= 0) return respawned;
            return Capture(pid);
        }
        fprintf(stderr, "error macOS 14.2 or later is needed\n");
        return 2;
    }
}
