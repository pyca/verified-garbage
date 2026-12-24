# Testing a new Intel SDE release

The [download action](../../.github/actions/sde/action.yml) checks the Intel
SDE 10.17.0 archive (Linux x86-64, 2026-12-02). The Go amd64 job sets
`patch-for-go` to `"true"` to patch its own copy. [patch.py](patch.py) checks
the input and output hashes of `intel64/pinbin` before writing anything. It
assembles [index.S](index.S) with GNU binutils.
Rust jobs use stock SDE.
Both jobs pass `-p -assert_on_memory_conflict -p FIXED_ONLY` so Pin accepts
non-fixed mmap hints that overlap its memory. Linux can map them elsewhere.

Before updating SDE, test an **unmodified** new kit against an unmodified
10.17.0 kit on the same machine. Prefer an AMD EPYC host. The slowdown
during profiling and the hang on exit are intermittent. Repeat their tests,
especially if the old kit passes too. If all three failures are gone, remove the action input, its use in the Go job,
and the patch step. Update `ci/rust_arches.py` and `ci/test_check_rust_arches.py`
to remove the patch script and `index.S`. If any failure remains, recheck the disassembly
for that release. Changing the hashes alone can apply the edits to unrelated
instructions.

## Slowdown during profiling

Run this from the repository root with `SDE` set to the absolute path of
the candidate's `sde64`. The program needs Linux and a C compiler. It uses
CPU timers, SIGURG and futexes to exercise the same paths as Go's profiler
and garbage collector. The main thread sleeps by design. The driver thread
prints the round, seconds for a million loop iterations, and cumulative
SIGPROF and SIGURG counts. Both counts should increase.

```sh
tmp=$(mktemp -d)
sed -n '/^```c$/,/^```$/p' ci/sde/README.md | sed '1d;$d' > "$tmp/repro.c"
cc -O2 -pthread "$tmp/repro.c" -o "$tmp/repro"
timeout -k 5s 5m "$SDE" -p -assert_on_memory_conflict -p FIXED_ONLY -icx -- "$tmp/repro"
```

Look for a sustained jump in the **second column**. On an EPYC 9V74,
a loop that normally took 0.0005 seconds started taking 1–3 seconds for
over three minutes. A single slow sample or timeout is inconclusive.
The patched 10.13.1 kit finished 20,000 rounds in 199 seconds on that VM.

```c
#define _GNU_SOURCE
#include <linux/futex.h>
#include <pthread.h>
#include <signal.h>
#include <stdatomic.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/syscall.h>
#include <sys/time.h>
#include <time.h>
#include <unistd.h>

static atomic_int seen, urg;
static pthread_t t[5];
static int word;

static void check(int result) {
    if (result) {
        fprintf(stderr, "reproducer setup or signal failed (%d)\n", result);
        _exit(2);
    }
}

static void handler(int sig) { atomic_fetch_add(sig == SIGPROF ? &seen : &urg, 1); }

static double now(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return t.tv_sec + t.tv_nsec * 1e-9;
}

static void *worker(void *arg) {
    (void)arg;
    struct sigevent e = {
        .sigev_notify = SIGEV_THREAD_ID, .sigev_signo = SIGPROF, ._sigev_un._tid = gettid()};
    timer_t timer;
    check(timer_create(CLOCK_THREAD_CPUTIME_ID, &e, &timer));
    struct itimerspec it = {{0, 1000000}, {0, 1000000}};
    check(timer_settime(timer, 0, &it, 0));
    for (;;) {
        for (volatile int i = 0; i < 5000; i++)
            ;
        syscall(SYS_futex, &word, FUTEX_WAIT_PRIVATE, 0, NULL, NULL, 0);
    }
    return NULL;
}

static void *drive(void *ptr) {
    (void)ptr;
    struct itimerval tv = {{0, 1000}, {0, 1000}};
    check(setitimer(ITIMER_PROF, &tv, NULL));
    for (int i = 0; i < 20000; i++) {
        for (int j = 0; j < 100; j++) {
            syscall(SYS_futex, &word, FUTEX_WAKE_PRIVATE, 5, NULL, NULL, 0);
            check(pthread_kill(t[j % 5], SIGURG));
        }
        double a = now();
        for (volatile int j = 0; j < 1000000; j++)
            ;
        if (i % 100 == 0 || now() - a > .01)
            fprintf(stderr, "%d %.5f %d %d\n", i, now() - a, seen, urg);
    }
    _exit(seen && urg ? 0 : 1);
}

int main(void) {
    struct sigaction sa = {.sa_handler = handler, .sa_flags = SA_RESTART | SA_ONSTACK};
    sigfillset(&sa.sa_mask);
    check(sigaction(SIGPROF, &sa, NULL));
    check(sigaction(SIGURG, &sa, NULL));
    for (int i = 0; i < 5; i++)
        check(pthread_create(&t[i], NULL, worker, NULL));
    pthread_t x;
    check(pthread_create(&x, NULL, drive, NULL));
    int zero = 0;
    for (;;)
        syscall(SYS_futex, &zero, FUTEX_WAIT_PRIVATE, 0, NULL, NULL, 0);
}
```

In [#7668](https://github.com/pyca/verified-garbage/pull/7668), Go still
answered SIGQUIT. The C reproducer also makes progress. Pin sometimes
unlinks its entire code cache to deliver a signal and keeps linking
disabled while a thread sleeps in a futex. Interrupting that wait in a
debugger let Pin's link-disable count drop from one to zero and immediately
restored normal speed. The precise race that leaves the signal pending
is still unclear.

At file offsets `0x28cc42` and `0x2ab89d`, the patch calls the existing
unlink routine (`0x1331e0`) directly, skipping the wrapper (`0x133990`)
that increments the count. It also skips the corresponding ownership flag
stores. Otherwise Pin would decrement a count it never acquired. This lets
traces link again sooner and may affect signal delivery latency. Go still
runs with asynchronous preemption and profiling enabled.

## Slow signals in emulated code

On a host without AVX-512, the Go tests took 8 to 20 minutes under SDE. Go
stops a goroutine for the garbage collector with SIGURG, and sends it again
until the goroutine stops, which it cannot do inside the verified code. For
each signal, Pin (`UnlinkCurrentTrace`, by the symbols of SDE 9.58) twice looks
for the trace that holds an address: the interrupted one, which is in SDE's
emulation routine and so in no trace, and then the one that called it.
`CC_DIR::LookupCCEntryByOaddr` (`0x132c90`) scans every trace for each. With
26,000 traces a scan took 0.9 ms, and most of Pin's time was in that loop.

`index.S` indexes the traces by address:

- `CODECACHE::InsertRegion` is the only caller of `CC_DIR::Add`, which adds or
  updates every trace. The patch wraps that call, under the code cache's write
  lock. It keeps the lowest and highest address of all traces so far, and for
  each 8 bytes of a trace's code, the trace's key in Pin's map.
- A lookup outside those bounds finds nothing. Otherwise it takes the key from
  the table, finds it in Pin's map, and checks that the trace holds the address.
  If not, it runs Pin's scan. A slot left by a deleted trace, or shared by code
  128 MiB apart, costs a scan but cannot give a wrong trace. No two traces
  overlap, so the trace found is the scan's.

To reproduce it on any host, time a test with AVX-512 emulated, from `go/tests`
with `WYCHEPROOF_ROOT` set:

```sh
go test -c -o "$tmp/gotests" .
time "$SDE" -p -assert_on_memory_conflict -p FIXED_ONLY \
    -force_emulate skx -force_emulate icl -force_emulate icx -icx -- \
    "$tmp/gotests" -test.short -test.run 'TestMLDSACPUProfile/AVX512'
```

On a Xeon with four CPUs the test took 128 seconds with the stock kit, and 13
with the patch. If `GODEBUG=asyncpreemptoff=1` makes it several times faster, the
kit still has this problem.

## Hang on exit

The [exit hang](https://github.com/pyca/verified-garbage/pull/7424) is
separate. Run this in Bash with Go installed. Each invocation should
print `exit` and return 17. A timeout after that marker is the failure
to watch for. Check other statuses for Pin assertions too.

```bash
tmp=$(mktemp -d)
cat > "$tmp/exit.go" <<'GO'
package main

import (
	"os"
	"runtime"
	"syscall"
	"time"
)

func main() {
	for i := 0; i < 8; i++ {
		go func() {
			runtime.LockOSThread()
			for {
				syscall.Getpid()
				runtime.Gosched()
			}
		}()
	}
	time.Sleep(5 * time.Millisecond)
	println("exit")
	os.Exit(17)
}
GO
go build -o "$tmp/exit" "$tmp/exit.go"
for i in {1..500}; do
    status=0
    timeout -k 2s 10s "$SDE" -p -assert_on_memory_conflict -p FIXED_ONLY -icx -- "$tmp/exit" || status=$?
    if [ "$status" != 17 ]; then
        echo "run $i returned $status" >&2
        break
    fi
done
```

Pin can deadlock stopping the other threads in `exit_group`. The patch
redirects syscall 231's jump table entry at `0x3bf494` from `0x2817d3`
to the ordinary syscall path at `0x281408`. The kernel propagates the
exit status. This skips Pin's exit processing and can lose tool reports,
so use this only for tests that do not need them.
