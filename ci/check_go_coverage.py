#!/usr/bin/env python3
"""Check that the Go module's tests cover every statement of its code.

The `Go` job runs the tests of the module `go/` in each of its CPU
configurations (natively, and under Intel SDE), each running every
implementation the CPU has as a subtest (as Go's own tests choose them, with
`impl.Select`), each writing its coverage to a directory (`-test.gocoverdir`), and
merges them into one text profile (`go tool covdata textfmt`). This script
reads that profile and fails unless every block of statements ran in some
configuration: every arm of every dispatcher, so every implementation was
chosen, and tested.

As for the Rust code (ci/merge_rust_coverage.py), a block whose lines all lie
between `// NO-COVERAGE-START` and `// NO-COVERAGE-END` does not count: code
that cannot run, with a comment saying why.

usage: check_go_coverage.py PROFILE MODULE_DIR
"""

import os
import re
import sys

BLOCK = re.compile(r"^(.+):(\d+)\.(\d+),(\d+)\.(\d+) (\d+) (\d+)$")


def module_path(module_dir):
    with open(os.path.join(module_dir, "go.mod")) as f:
        for line in f:
            if line.startswith("module "):
                return line.split()[1]
    raise SystemExit(f"{module_dir}/go.mod names no module")


def excluded_lines(path):
    """The lines between NO-COVERAGE-START and NO-COVERAGE-END markers."""
    out, start = set(), None
    with open(path) as f:
        for n, line in enumerate(f, 1):
            s = line.strip()
            if s == "// NO-COVERAGE-START":
                if start is not None:
                    raise SystemExit(f"{path}:{n}: NO-COVERAGE-START inside another")
                start = n
            elif s == "// NO-COVERAGE-END":
                if start is None:
                    raise SystemExit(f"{path}:{n}: NO-COVERAGE-END without a start")
                out.update(range(start, n + 1))
                start = None
    if start is not None:
        raise SystemExit(f"{path}:{start}: NO-COVERAGE-START without an end")
    return out


def blocks(profile):
    """Each block of the profile, its count the greatest any line gives it."""
    out = {}
    with open(profile) as f:
        for line in f:
            line = line.strip()
            if not line or line.startswith("mode:"):
                continue
            m = BLOCK.match(line)
            if not m:
                raise SystemExit(f"{profile}: cannot read {line!r}")
            key = (m[1], int(m[2]), int(m[4]), int(m[6]))
            out[key] = max(out.get(key, 0), int(m[7]))
    return out


def check(profile, module_dir):
    """The statements counted, those covered, and each uncovered block."""
    prefix = module_path(module_dir) + "/"
    excluded = {}
    total = covered = 0
    missed = []
    for (name, first, last, stmts), count in sorted(blocks(profile).items()):
        if not name.startswith(prefix):
            raise SystemExit(f"{name} is not in the module {prefix[:-1]}")
        path = os.path.join(module_dir, name[len(prefix):])
        if path not in excluded:
            excluded[path] = excluded_lines(path)
        if all(n in excluded[path] for n in range(first, last + 1)):
            continue
        total += stmts
        if count:
            covered += stmts
        else:
            missed.append(f"{path}:{first}-{last}")
    return total, covered, missed


def main(argv):
    if len(argv) != 3:
        print(__doc__, file=sys.stderr)
        return 2
    total, covered, missed = check(argv[1], argv[2])
    for m in missed:
        print(f"not covered: {m}", file=sys.stderr)
    print(f"{covered} of {total} statements covered")
    if total == 0:
        print("the profile has no statements", file=sys.stderr)
        return 1
    return 1 if missed else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
