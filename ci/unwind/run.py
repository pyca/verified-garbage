#!/usr/bin/env python3
"""Checks the unwind information of the verified functions with libunwind.

Builds `vg_unwind_check` (`vg_unwind_check.c`, which needs libunwind's
`libunwind-ptrace`), then runs the test binaries of the crate under it: at
every instruction of the first calls of each verified function, it unwinds
the stack with libunwind and checks that it finds the caller (see the C
file). x86-64 Linux only, where the emitter writes unwind information
(`TCB/Unwind.lean`).

    python3 ci/unwind/run.py --self-test      # the checker rejects wrong CFI
    python3 ci/unwind/run.py [--features F] [-c CALLS] [-s STEPS] [-- TEST-FILTER...]
    python3 ci/unwind/run.py --without-rbp-rule ...

`--self-test` builds `selftest.c`, whose functions' unwind information is
right or wrong on purpose, and checks that the checker accepts the right and
rejects each wrong one. Without it, the script builds the test binaries
(`cargo test --no-run`), and runs each under the checker (which follows
every thread of the test harness) with the filter given after `--`; it fails if a check
fails, a test fails, or no verified function was checked.

libunwind ends a walk at a frame whose rules say `rbp` is not known (as those
of every function called from outside that writes it and does not save it in
a frame do; an internal function's rules say nothing of the registers it
writes), which the checker counts but does not fail. `--without-rbp-rule` checks the rest at those points: it removes that
rule (`.cfi_undefined 6`) from the generated code while it builds the tests,
and the checker does not check `rbp` (`-R`), whose rule that leaves wrong, so
that the walk goes on to the caller.
"""

import argparse
import json
import os
import re
import subprocess
import sys
import tempfile

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import status  # noqa: E402

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))

# The verified functions of the crates of generated code, as `nm --demangle`
# names them: `verified_garbage_asm_x86_64::<module>::vg_<name>`, but the
# dispatchers (`dispatch`, `_auto`), which are Rust.
VERIFIED = re.compile(r"^verified_garbage_asm_x86_64::(?!arch::|dispatch::)[\w:]*::(vg_\w+)$")


def build_checker(out):
    exe = os.path.join(out, "vg_unwind_check")
    flags = subprocess.run(
        ["pkg-config", "--cflags", "--libs", "libunwind-ptrace"],
        check=True, capture_output=True, text=True,
    ).stdout.split()
    subprocess.run(
        ["cc", "-O2", "-Wall", "-Wextra", "-Werror", "-o", exe,
         os.path.join(HERE, "vg_unwind_check.c"), *flags],
        check=True,
    )
    return exe


def symbols(binary, keep):
    """The functions of `binary` whose (demangled) names `keep` accepts, as
    the lines of a symbol file: address, size and name."""
    out = subprocess.run(
        ["nm", "-S", "--defined-only", "--demangle", binary],
        check=True, capture_output=True, text=True,
    ).stdout
    lines = []
    for line in out.splitlines():
        parts = line.split(maxsplit=3)
        if len(parts) != 4 or parts[2] not in "tT":
            continue
        name = re.sub(r"::h[0-9a-f]{16}$", "", parts[3])
        if keep(name):
            lines.append(f"{parts[0]} {parts[1]} {name}\n")
    return lines


def recovering():
    """The x86-64 functions whose rules recover `rbp` (`status.WALK_REG`,
    `status.txt`), at whose frames libunwind goes on walking: a walk from
    inside them, or anything they call, must not stop."""
    full = set()
    for s in status.ROOT.joinpath("crates", "verified-garbage-asm-x86_64", "assembly").glob("*.s"):
        for name, cfi, undef in status.functions(s):
            if cfi and status.WALK_REG["x86_64"] not in undef:
                full.add(name)
    return full




def internal_names():
    """The internal functions, which only the verified functions call
    (`Rust.Internal`): one file each, `src/internal/<name>.rs`, whatever module
    of the crate declares them."""
    return {f[:-3] for f in os.listdir(os.path.join(CRATE_SRC, "internal")) if f.endswith(".rs")}


def mark_strict(syms):
    """`syms` with the flags of each function: "strict" if its rules recover
    `rbp`, "internal" if it is an internal function, whose
    rules leave the registers it writes as in its caller (`TCB/Unwind.lean`)."""
    full = recovering()
    internal = internal_names()
    out = []
    for line in syms:
        name = line.split(maxsplit=2)[2].strip()
        m = VERIFIED.match(name)
        flags = ""
        if m and m.group(1) in full:
            flags += " strict"
        if m and m.group(1) in internal:
            flags += " internal"
        out.append(line.rstrip("\n") + flags + "\n" if flags else line)
    return out


def run_checker(checker, binary, syms, args, out, limits=()):
    path = os.path.join(out, os.path.basename(binary) + ".syms")
    with open(path, "w") as f:
        f.writelines(syms)
    r = subprocess.run([checker, *limits, path, "--", binary, *args], capture_output=True,
                       text=True, cwd=ROOT)
    return r.returncode, r.stdout + r.stderr


def self_test(checker, out):
    exe = os.path.join(out, "selftest")
    subprocess.run(["cc", "-O0", "-fuse-ld=bfd", "-o", exe, os.path.join(HERE, "selftest.c")],
                   check=True)
    syms = symbols(exe, lambda n: n.startswith("vg_"))
    # The caller's registers are not checked in a call of an internal function.
    internal = [line.rstrip("\n") + " internal\n" if line.split()[2] == "vg_bad_reg" else line
                for line in syms]
    cases = [
        ("g", True, None, syms),
        ("c", False, "vg_bad_cfa", syms),
        ("r", False, "the caller's rbx", syms),
        ("r", True, None, internal),
        ("p", True, "(at 4 the walk stopped, rbp unknown)", syms),
        ("d", False, "vg_bad_dyn", syms),
    ]
    ok = True
    for arg, good, needle, case_syms in cases:
        code, text = run_checker(checker, exe, case_syms, [arg], out)
        sys.stdout.write(text)
        if good != (code == 0) or (needle and needle not in text):
            print(f"self-test {arg!r}: expected {'success' if good else 'a failure'}"
                  f"{' naming ' + needle if needle else ''}, got exit {code}")
            ok = False
    return ok


RBP_RULE = 'vg_cfi!(".cfi_undefined 6"),\n'
CRATE_SRC = os.path.join(ROOT, "crates", "verified-garbage-asm-x86_64", "src")


def strip_rbp_rule():
    """Removes the rule that `rbp` is not known from the generated code, and
    returns what to restore."""
    saved = {}
    for d, _, files in os.walk(CRATE_SRC):
        for f in files:
            path = os.path.join(d, f)
            with open(path) as h:
                text = h.read()
            if RBP_RULE in text:
                saved[path] = text
                with open(path, "w") as h:
                    h.write("".join(line for line in text.splitlines(True)
                                    if line.strip() + "\n" != RBP_RULE))
    return saved


def test_binaries(features, target):
    cmd = ["cargo", "test", "--locked", "--no-run", "--message-format=json"]
    if features:
        cmd += ["--features", features]
    # Linked with GNU ld, not rustc's lld: libunwind 1.6's ptrace unwinder
    # (Ubuntu's) finds the wrong FDE in a binary whose code's file offset is
    # not its address, as lld lays it out (the self-test's right unwind
    # information fails, so linked).
    env = dict(os.environ)
    env["RUSTFLAGS"] = (env.get("RUSTFLAGS", "") + " -Clink-arg=-fuse-ld=bfd").strip()
    env["CARGO_TARGET_DIR"] = os.path.join(ROOT, "target", target)
    r = subprocess.run(cmd, cwd=ROOT, check=True, capture_output=True, text=True, env=env)
    bins = []
    for line in r.stdout.splitlines():
        msg = json.loads(line)
        if msg.get("reason") == "compiler-artifact" and msg.get("executable") and \
                msg.get("profile", {}).get("test"):
            bins.append(msg["executable"])
    return bins


def main():
    p = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    p.add_argument("--self-test", action="store_true")
    p.add_argument("--features", help="the crate's features to build the tests with")
    p.add_argument("--without-rbp-rule", action="store_true")
    p.add_argument("-c", "--calls", default="2", help="calls of each function to check")
    p.add_argument("-s", "--steps", default="1000000", help="instructions of a call to step through")
    p.add_argument("filter", nargs="*", help="arguments for the test binaries")
    a = p.parse_args()
    with tempfile.TemporaryDirectory() as out:
        checker = build_checker(out)
        if a.self_test:
            return 0 if self_test(checker, out) else 1
        failed = False
        checked = 0
        limits = ["-c", a.calls, "-s", a.steps]
        if a.without_rbp_rule:
            limits.append("-R")
            saved = strip_rbp_rule()
            try:
                binaries = test_binaries(a.features, "unwind-norbp")
            finally:
                for path, text in saved.items():
                    with open(path, "w") as h:
                        h.write(text)
        else:
            binaries = test_binaries(a.features, "unwind")
        for binary in binaries:
            syms = mark_strict(symbols(binary, lambda n: VERIFIED.match(n) is not None))
            if not syms:
                print(f"{os.path.basename(binary)}: no verified functions")
                continue
            code, text = run_checker(checker, binary, syms,
                                     ["-q", *a.filter], out, limits)
            # The test harness's output, then the checker's summary.
            sys.stdout.write(text)
            m = re.search(r"(\d+) calls and (\d+) instructions checked", text)
            checked += int(m.group(2)) if m else 0
            failed |= code != 0 and not (m and int(m.group(2)) == 0 and "0 failures" in text
                                         and "exited 0" in text)
        if checked == 0:
            print("no instruction of a verified function was checked")
            failed = True
        return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
