"""Look for each bug of ../README.md in an SDE kit.

usage: python3 ci/sde/repro/run.py /path/to/sde64 [bug ...]

Needs Linux x86-64, a C compiler and Go. Takes about four minutes without a
bug. Exits with 1 if it finds one. The exit hang is the only one that a run
often misses.
"""

import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
FLAGS = ["-p", "-assert_on_memory_conflict", "-p", "FIXED_ONLY"]
EMULATE = [arg for chip in ("skx", "icl", "icx") for arg in ("-force_emulate", chip)]
LAUNCHES = 400


def program(sde, binary, flags=()):
    """Run a C program that exits with 1 if it finds its bug and 0 if not."""
    # The programs end by themselves: one that does not has found a bug too.
    try:
        run = subprocess.run(
            [sde, *FLAGS, *flags, "-icx", "--", binary],
            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, timeout=180,
        )
    except subprocess.TimeoutExpired:
        return True, "timed out"
    lines = run.stdout.splitlines() or [""]
    if run.returncode not in (0, 1):
        sys.exit(f"{binary} failed with {run.returncode}:\n{run.stdout[-2000:]}")
    return run.returncode == 1, lines[-1]


def exit_hang(sde, binary):
    """Launch the Go program until one launch hangs."""

    def launch(_):
        try:
            return subprocess.run(
                [sde, *FLAGS, "-icx", "--", binary],
                stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, timeout=20,
            ).returncode
        except subprocess.TimeoutExpired:
            return "hang"

    with ThreadPoolExecutor(2) as pool:
        results = list(pool.map(launch, range(LAUNCHES)))
    bad = [r for r in results if r != 17]
    return bool(bad), f"{len(bad)} of {LAUNCHES} launches hung or failed {bad[:5]}"


BUGS = {
    "lost_signal": program,
    "profiling_slowdown": program,
    "trace_scan": lambda sde, binary: program(sde, binary, EMULATE),
    "exit_hang": exit_hang,
    "ternary": lambda sde, binary: program(sde, binary, EMULATE),
}


def main():
    names = sys.argv[2:] or list(BUGS)
    if len(sys.argv) < 2 or not set(names) <= set(BUGS):
        sys.exit(f"usage: python3 ci/sde/repro/run.py /path/to/sde64 [{' | '.join(BUGS)}] ...")
    sde = str(Path(sys.argv[1]).resolve())
    found = False
    with tempfile.TemporaryDirectory() as d:
        for name in names:
            binary = f"{d}/{name}"
            if name == "exit_hang":
                build = ["go", "build", "-o", binary, str(HERE / f"{name}.go")]
            else:
                build = ["cc", "-O2", "-pthread", "-Wall", "-Wextra", "-Werror",
                         str(HERE / f"{name}.c"), "-o", binary]
            subprocess.run(build, check=True)
            bug, detail = BUGS[name](sde, binary)
            found |= bug
            print(f"{name}: {'BUG' if bug else 'ok'} ({detail})", flush=True)
    sys.exit(found)


if __name__ == "__main__":
    main()
