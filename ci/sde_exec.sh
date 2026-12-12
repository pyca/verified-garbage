#!/usr/bin/env bash
# `go test -exec` wrapper that runs a Go test binary under Intel SDE presenting
# Ice Lake ("$SDE" -icx), and exits with the binary's exit status.
#
# SDE's engine, Intel Pin, sometimes deadlocks while a Go process exits: in
# about 0.3-2% of exits of any Go program, a hello world included (SDE 9.58 and
# 10.13.1; never seen with C programs). The tests have finished and printed
# their result, but every thread is left waiting on one of Pin's own locks, and
# the process never ends, so `go test` kills it at its timeout and reports a
# failure. So the test binary writes its exit code to the file
# VG_TEST_EXIT_CODE names just before it exits (TestMain in each package), and
# if the process is still alive 30 seconds after that, which a normal exit
# never is, this script kills it and exits with that code. A test that hangs
# never writes the file, and fails at `go test`'s timeout as before.
set -u
status=$(mktemp -u)
VG_TEST_EXIT_CODE=$status "$SDE" -icx -- "$@" &
pid=$!
waited=0
while kill -0 "$pid" 2>/dev/null; do
  if [ -s "$status" ]; then
    waited=$((waited + 1))
    if [ "$waited" -gt 30 ]; then
      code=$(cat "$status")
      echo "sde_exec.sh: SDE did not end the process 30 s after the tests exited with status $code; killed it" >&2
      kill -KILL "$pid"
      wait "$pid" 2>/dev/null
      rm -f "$status"
      exit "$code"
    fi
  fi
  sleep 1
done
wait "$pid"
code=$?
rm -f "$status"
exit "$code"
