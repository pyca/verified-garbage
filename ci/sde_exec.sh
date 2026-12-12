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
set -u
status=$(mktemp)
# In the background, and waited for with its stderr discarded, so that bash
# does not print "Killed" for the SIGKILL.
VG_TEST_EXIT_CODE=$status "$SDE" -icx -- "$@" <&0 &
wait $! 2>/dev/null
code=$?
if [ -s "$status" ]; then
  code=$(cat "$status")
fi
rm -f "$status"
exit "$code"
