#!/usr/bin/env bash
# `go test -exec` wrapper that runs a Go test binary under Intel SDE presenting
# Ice Lake ("$SDE" -icx), and exits with the binary's exit status.
#
# SDE's engine, Intel Pin, sometimes deadlocks in its handling of a Go
# process's exit_group: in about 0.3-4% of exits of any Go program, a hello
# world included (SDE 9.58 and 10.13.1; never seen with C programs). The
# exiting thread waits for Pin's VM lock in PokeThreadOutOfCodeCache, as it
# stops the other threads, and they wait on the same lock or on Pin's thread
# list; the process never ends, and `go test` kills it at its timeout and
# reports a failure. A process that SIGKILL ends never reaches that code: a
# test program that hung in 8 of 186 exits never hung in 276 runs that ended
# with SIGKILL. So the test binary writes its exit code to the file
# VG_TEST_EXIT_CODE names and then kills itself (TestMain in each package),
# and this script exits with that code. A binary that dies before writing it
# (a panic) exits with its own status, as without this script.
#
# The binary still hangs, rarely, before it writes that code (3 of 156 CI
# runs, all on AMD hosts). A watchdog does not fix that: it makes the hang
# report itself. If the binary has not ended after VG_SDE_TIMEOUT seconds
# (1000: go/tests took 8-484 s in 100 green CI runs, the slowest on AMD EPYC
# 7763 and 9V74 hosts; the Go job gives the SDE pass `go test -timeout 20m`
# and the step 30 minutes, so that this fires first), it prints to stderr whether
# the exit code was written and what each of the process's threads is doing
# (its state, kernel wait channel, system call and, where readable, kernel
# stack), sends the binary SIGQUIT, which makes Go print every goroutine's
# stack if its runtime still runs, and SIGKILL 10 seconds later. `go test`'s
# own timeout would send SIGQUIT to this script, not to the binary, and print
# nothing about it.
#
# The watchdog's one capture (CI job 151382487371, 1 of 167 runs, an AMD EPYC
# 7763 host) hung in TestMLKEMCPUProfile, which runs the code under the CPU
# profiler (SIGPROF at 100 Hz) while a goroutine collects garbage in a loop:
# the runtime answered SIGQUIT, but its goroutines had stayed runnable for 12
# minutes, one spinning on a runtime lock and the collector inside gcStart,
# with most threads running and waking on futexes. Go's asynchronous
# preemption, the SIGURG with which the collector stops a goroutine, never
# landed where Go can stop it under Pin's signal handling, and was retried
# without end. So the binary runs with GODEBUG=asyncpreemptoff=1: Go then
# preempts goroutines only where they call a function, and sends no SIGURG.
# SIGPROF still arrives during the verified code; SIGURG does only in the
# tests run natively.
set -u
status=$(mktemp)
limit=${VG_SDE_TIMEOUT:-1000}
# In the background, and waited for with its stderr discarded, so that bash
# does not print "Killed" for the SIGKILL.
VG_TEST_EXIT_CODE=$status GODEBUG=${GODEBUG:+$GODEBUG,}asyncpreemptoff=1 "$SDE" -icx -- "$@" <&0 &
pid=$!

# A file of /proc, as root where sudo needs no password (CI): the kernel
# stack and another process's system call need it.
proc() { sudo -n cat "$1" 2>/dev/null || cat "$1" 2>/dev/null || echo '?'; }

watchdog() {
  sleep "$limit" &
  local s=$!
  trap 'kill "$s" 2>/dev/null; exit 0' TERM
  wait "$s"
  kill -0 "$pid" 2>/dev/null || exit 0
  {
    echo "sde_exec.sh: the test binary (pid $pid) has not ended after ${limit}s"
    if [ -s "$status" ]; then
      echo "sde_exec.sh: it wrote its exit code, $(cat "$status"), so it hangs after its tests"
    else
      echo "sde_exec.sh: it has not written its exit code, so it hangs in m.Run (its tests or their coverage)"
    fi
    for t in /proc/"$pid"/task/*; do
      echo "sde_exec.sh: thread ${t##*/}: $(awk '/^State/ {print $2, $3}' "$t/status")" \
        "wchan=$(proc "$t/wchan") syscall=$(proc "$t/syscall" | cut -d' ' -f1-3)"
      proc "$t/stack" | sed 's/^/sde_exec.sh:   /'
    done
    # The binary, and Pin's daemon for it.
    ps -o pid,ppid,stat,etime,args -p "$pid,$(pgrep -d, -f "pind -pid $pid ")" 2>/dev/null |
      sed 's/^/sde_exec.sh: /'
    echo "sde_exec.sh: sending SIGQUIT (Go prints its goroutines' stacks), then SIGKILL in 10s"
  } >&2
  kill -QUIT "$pid" 2>/dev/null
  for _ in $(seq 20); do
    sleep 0.5
    kill -0 "$pid" 2>/dev/null || exit 0
  done
  echo "sde_exec.sh: sending SIGKILL" >&2
  kill -KILL "$pid" 2>/dev/null
}
watchdog &
wd=$!

wait "$pid" 2>/dev/null
code=$?
kill "$wd" 2>/dev/null
wait "$wd" 2>/dev/null
if [ -s "$status" ]; then
  code=$(cat "$status")
fi
rm -f "$status"
exit "$code"
