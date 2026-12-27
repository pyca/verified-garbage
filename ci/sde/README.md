# Intel SDE and its bugs

The [download action](../../.github/actions/sde/action.yml) checks the Intel
SDE 10.17.0 archive (Linux x86-64, 2026-12-02) and patches it with
[patch.py](patch.py), which checks the hashes of each file before and after.
It assembles [ternary.S](ternary.S), [futex.S](futex.S) and [index.S](index.S)
with GNU binutils. Every job gets the fix of bug 5; only the Go amd64 job, which
sets `patch-for-go` to `"true"`, gets those of the others.
Both jobs pass `-p -assert_on_memory_conflict -p FIXED_ONLY` so Pin accepts
non-fixed mmap hints that overlap its memory. Linux can map them elsewhere.

Bugs 1 to 4 are in Pin, the engine of SDE, and bug 5 in SDE itself. Each has a program in
[repro/](repro/) that shows it:

| Bug | What happens | Fix | Program |
|---|---|---|---|
| [1](#1-a-signal-lost-at-a-futex-wait) | A thread sleeps in a futex with a signal pending, until something else wakes it | `futex.S` | [lost_signal.c](repro/lost_signal.c) |
| [2](#2-a-slowdown-while-profiling) | All code runs up to thousands of times slower, for minutes | `futex.S` (a consequence of 1) | [profiling_slowdown.c](repro/profiling_slowdown.c) |
| [3](#3-slow-signals-in-emulated-code) | Each signal costs over a millisecond | `index.S` | [trace_scan.c](repro/trace_scan.c) |
| [4](#4-a-hang-on-exit) | The process hangs in `exit_group` | a jump table entry, in `patch.py` | [exit_hang.go](repro/exit_hang.go) |
| [5](#5-slow-vpternlog) | `vpternlog` takes some 40 times as long as other emulated instructions | `ternary.S` | [ternary.c](repro/ternary.c) |

[run.py](repro/run.py) builds and runs them, and says which bugs a kit has.
It needs Linux x86-64, a C compiler and Go. `SDE` is the path of the kit's `sde64`:

```sh
python3 ci/sde/repro/run.py "$SDE"              # all of them
python3 ci/sde/repro/run.py "$SDE" lost_signal  # or some
```

On a Xeon with four CPUs:

| Program | Stock 10.17.0 | Patched |
|---|---|---|
| `lost_signal` | lost at the 8th pair of signals | none lost in 52,146 pairs |
| `profiling_slowdown` | a loop of 2.07 s within 800 rounds | none over 250 ms in 60 s |
| `trace_scan` | 1.22 ms a signal | 0.19 ms a signal |
| `exit_hang` | 11 of 400 launches hung or failed | 0 of 400 |
| `ternary` | 38.8 times as long as `vpxorq` | 3.5 times |

The exit hang is rare: a run that does not find it proves little.

## Testing a new SDE release

Before updating SDE, run `run.py` on an **unmodified** new kit and on an
unmodified 10.17.0 kit on the same machine. Repeat it for the exit hang,
especially if the old kit passes too. Drop the fix of each bug that is gone.
If all are gone, remove the action input, its use in the Go job, the patch
step, and `patch.py` with its sources, here and in `ci/rust_arches.py` and
`ci/test_check_rust_arches.py`. For a bug that remains, recheck the disassembly
for that release. Changing the hashes alone can apply the edits to unrelated
instructions. SDE 9.58's `pinbin` has symbols, which the names of Pin's
functions below are from.

## 1. A signal lost at a futex wait

Pin queues a signal that arrives while it runs its own code, and runs the
application's handler later. It checks a thread's queue before a system call,
but a signal that arrives after that check, before the system call instruction,
is only queued. The thread then sleeps in the futex with its handler not run and,
as Pin's handler returned with the signals blocked, no other signal interrupts it.
Only a futex wake ends the wait. A program where the handler is what would wake
the thread hangs.

`futex.S` handles `FUTEX_WAIT` and `FUTEX_WAIT_BITSET`. It checks the queue
again right before Pin's system call instruction, and takes Pin's own path for a
system call that a signal interrupted if it is not empty. Pin finds a signal at
the system call instruction by its address, in two places. Both now also accept
the two instructions between the new check and that one, so that no gap is left.
Other system calls that block are not changed.

## 2. A slowdown while profiling

To deliver a signal, Pin sometimes unlinks its entire code cache, and keeps
linking disabled until no signal is pending. With a signal lost as in bug 1, that
is until the sleeping thread wakes. Every jump between traces then goes through
Pin: a loop that took 0.0005 seconds took 1 to 3, for over three minutes
([#7668](https://github.com/pyca/verified-garbage/pull/7668),
[#7800](https://github.com/pyca/verified-garbage/pull/7800)).

The fix of bug 1 is enough. An earlier patch unlinked the cache without
disabling linking, which hid the slowdown but left bug 1.

## 3. Slow signals in emulated code

On a host without AVX-512, the Go tests took 8 to 20 minutes under SDE. Go
stops a goroutine for the garbage collector with SIGURG, and sends it again
until the goroutine stops, which it cannot do inside the verified code. For
each signal, Pin (`UnlinkCurrentTrace`) twice looks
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

`trace_scan.c` runs under `-force_emulate`, so it shows the bug on any host. If
the Go tests are slow and `GODEBUG=asyncpreemptoff=1` makes them several times
faster, look here first.

## 4. A hang on exit

Pin can deadlock stopping the other threads in `exit_group`
([#7424](https://github.com/pyca/verified-garbage/pull/7424)). The patch
redirects syscall 231's jump table entry at `0x3bf494` from `0x2817d3`
to the ordinary syscall path at `0x281408`. The kernel propagates the
exit status. This skips Pin's exit processing and can lose tool reports,
so use this only for tests that do not need them.

## 5. Slow vpternlog

On a host without AVX-512, SDE emulates it. Its four routines for
`vpternlogd` and `vpternlogq` (`0x27ec10` to `0x27f2ff` of `sde-mix-mt.so`: each
element size, with the third operand in memory or in a register) look up the
truth table one bit at a time, 512 times for a zmm register. SHA-3's AVX-512
code has so many of them that this was 95% of the time of its tests, and the
Skylake job took over eight minutes on such hosts instead of under one.

`ternary.S` replaces the loop over an element's bits by one over the table's
eight entries, each of which it applies to the whole element. The code around
it, which reads the operands and applies the mask, is not changed.
`ternary.c` checks every truth table with every operand and mask form.
