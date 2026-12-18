#!/usr/bin/env python3
"""Checks that Go's assembler writes, for every line of the generated Go
assembly that has the model's machine code, exactly those bytes.

The proofs are about the model's machine code of each instruction
(`Instr.encode`, `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`). The Go
emitter writes, outside the module and only when asked
(`lake lean Emit.lean -- --run Emit.lean --check --go-bytes NOTES`), a
*noted* copy of each generated `vg_<goarch>.s`
(`lean/VerifiedGarbage/TCB/Go.lean`, "The bytes of each line"): the same
file, but that each line of a verified function's body the printer gives
the model's machine code of ends in those bytes, `\t// =` and their
hexadecimal digits in the order they are in memory:

    BYTE $0x49; BYTE $0x89; BYTE $0xd0	// mov r8, rdx	// =4989d0
    RET	// =c3

Go's assembler encodes the line itself, whatever its text: a Go instruction
(`PUSHQ BX`) as it chooses, `BYTE` and `WORD` as their values. So this
script checks that each file of each package under `go/internal/generated/`
is its noted copy without the notes, line for line, assembles the file with
the toolchain `go` runs (`go tool asm -S`, which lists each instruction with
its offset and source line, then each function's bytes and relocations), and
fails on any noted line whose bytes are not the model's, any such line the
listing does not have, and any relocation in such a line's bytes. The other
lines (labels, branches and calls, whose bytes the assembler and linker
choose, the address of a table, and the stubs, which are trusted) are not
checked. After a function's last instruction, Go may pad it with zeros to
its alignment (arm64), which are no line's.

Usage: python3 ci/check_go_bytes.py NOTES [--go-dir go] [--goarch amd64 ...]
"""

from __future__ import annotations

import argparse
import os
import re
import subprocess
import sys
import tempfile
from dataclasses import dataclass, field
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent

GOARCHES = ("amd64", "arm64")

# The model's bytes at the end of a line (`bytesNote`).
NOTE = re.compile(r"\t// =([0-9a-f]+)$")

# A symbol's header in the listing: `name STEXT static ... size=1079 ...`.
SYMBOL = re.compile(r"^(\S+) (S[A-Z]+) .*\bsize=(\d+)\b")
# An instruction: `\t0x0000 00000 (file.s:12)\tMOVQ ...`.
INSTR = re.compile(r"^\t0x([0-9a-f]+) \d+ \((.+):(\d+)\)\t")
# A line of the symbol's bytes: `\t0x0000 49 89 d0 ...  I..`.
HEX = re.compile(r"^\t0x([0-9a-f]+) ([0-9a-f]{2}(?: [0-9a-f]{2})*)(?:  |$)")
# A relocation: `\trel 10+4 t=R_CALL name+0`.
REL = re.compile(r"^\trel (\d+)\+(\d+) ")


@dataclass
class Function:
    """A function of the listing: its instructions' offsets and source
    lines, its bytes and its relocations."""

    name: str
    size: int
    instrs: list[tuple[int, int]] = field(default_factory=list)
    code: bytearray = field(default_factory=bytearray)
    rels: list[tuple[int, int]] = field(default_factory=list)


def notes(noted: str, text: str, name: str) -> tuple[dict[int, bytes], list[str]]:
    """The model's bytes of each line of the noted copy `noted` that has
    them, by line number, and where the copy without its notes is not the
    file's text `text`."""
    out = {}
    errors = []
    a, b = noted.split("\n"), text.split("\n")
    if len(a) != len(b):
        errors.append(f"{name}: {len(b)} lines, its noted copy {len(a)}")
    for n, (x, y) in enumerate(zip(a, b), 1):
        m = NOTE.search(x)
        if m:
            out[n] = bytes.fromhex(m.group(1))
            x = x[:m.start()]
        if x != y:
            errors.append(f"{name}:{n}: not the line of its noted copy without its note")
    return out, errors


def parse_listing(text: str, source: str) -> tuple[list[Function], list[str]]:
    """The functions (`STEXT`) of `go tool asm -S`'s listing, and what in it
    could not be read."""
    funcs: list[Function] = []
    errors: list[str] = []
    cur: Function | None = None
    for line in text.splitlines():
        if m := SYMBOL.match(line):
            cur = Function(m.group(1), int(m.group(3))) if m.group(2) == "STEXT" else None
            if cur is not None:
                funcs.append(cur)
            continue
        if cur is None:
            continue
        if m := INSTR.match(line):
            if m.group(2) != source:
                errors.append(f"{cur.name}: an instruction of {m.group(2)}:{m.group(3)}, not {source}")
            cur.instrs.append((int(m.group(1), 16), int(m.group(3))))
        elif m := HEX.match(line):
            if int(m.group(1), 16) != len(cur.code):
                errors.append(f"{cur.name}: bytes at {m.group(1)} after {len(cur.code):#x} of them")
            cur.code += bytes.fromhex(m.group(2))
        elif m := REL.match(line):
            cur.rels.append((int(m.group(1)), int(m.group(2))))
    for f in funcs:
        if len(f.code) != f.size:
            errors.append(f"{f.name}: {len(f.code)} bytes listed, of size {f.size}")
    return funcs, errors


def line_ranges(f: Function) -> tuple[dict[int, tuple[int, int]], list[str]]:
    """The bytes of each source line of `f`, `[start, end)`: from its first
    instruction to the next instruction of another line, or for the last, to
    the end of the function (with any padding after it). A line's
    instructions must be together, so that the range is all of theirs and
    nothing else."""
    ranges: dict[int, tuple[int, int]] = {}
    errors = []
    instrs = sorted(f.instrs, key=lambda i: i[0])
    i = 0
    while i < len(instrs):
        start, ln = instrs[i]
        j = i
        while j < len(instrs) and instrs[j][1] == ln:
            j += 1
        end = instrs[j][0] if j < len(instrs) else f.size
        if ln in ranges:
            errors.append(f"{f.name}: the instructions of line {ln} are not together")
        ranges[ln] = (start, end)
        i = j
    return ranges, errors


def check(funcs: list[Function], expected: dict[int, bytes], name: str) -> tuple[int, list[str]]:
    """How many lines with the model's bytes `funcs` has, and every
    difference from `expected`."""
    errors = []
    seen: set[int] = set()
    for f in funcs:
        ranges, errs = line_ranges(f)
        errors += [f"{name}: {e}" for e in errs if any(ln in expected for ln in ranges)]
        for ln, (start, end) in ranges.items():
            want = expected.get(ln)
            if want is None:
                continue
            seen.add(ln)
            got = bytes(f.code[start:end])
            # The padding after the function's last instruction.
            if end == f.size and len(got) > len(want) and not any(got[len(want):]):
                got = got[:len(want)]
            if got != want:
                errors.append(f"{name}:{ln}: {f.name}+{start:#x}: Go wrote {got.hex()}, the model's bytes are {want.hex()}")
            # A relocation of no bytes (`R_CALLIND`, which marks a call
            # through a register) changes none.
            for off, size in f.rels:
                if size and off < end and start < off + size:
                    errors.append(f"{name}:{ln}: {f.name}+{start:#x}: a relocation at {off:#x} in the line's bytes")
    for ln in sorted(set(expected) - seen):
        errors.append(f"{name}:{ln}: the model's bytes, but no instruction of the line in Go's listing")
    return len(seen), errors


def assemble(path: Path, goarch: str, go_dir: Path) -> str:
    """`go tool asm -S`'s listing of `path`, as `go build` assembles it."""
    env = dict(os.environ, GOARCH=goarch, GOOS="linux")
    goroot = subprocess.run(["go", "env", "GOROOT"], cwd=go_dir, env=env, check=True,
                            capture_output=True, text=True).stdout.strip()
    pkg = subprocess.run(["go", "list", "."], cwd=path.parent, env=env, check=True,
                         capture_output=True, text=True).stdout.strip()
    with tempfile.TemporaryDirectory() as tmp:
        r = subprocess.run(
            ["go", "tool", "asm", "-S", "-p", pkg, "-I", os.path.join(goroot, "pkg", "include"),
             "-D", "GOOS_linux", "-D", f"GOARCH_{goarch}", "-o", os.path.join(tmp, "out.o"), path.name],
            cwd=path.parent, env=env, check=False, capture_output=True, text=True)
    if r.returncode != 0:
        raise SystemExit(f"go tool asm failed on {path}:\n{r.stderr}")
    return r.stdout


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("notes", type=Path, help="the directory of the noted copies (Emit.lean's --go-bytes)")
    ap.add_argument("--go-dir", type=Path, default=ROOT / "go")
    ap.add_argument("--goarch", action="append", choices=GOARCHES)
    args = ap.parse_args()
    go_dir = args.go_dir.resolve()
    files = sorted((go_dir / "internal" / "generated").glob("*/vg_*.s"))
    errors: list[str] = []
    total = 0
    for goarch in args.goarch or GOARCHES:
        for path in [p for p in files if p.name == f"vg_{goarch}.s"]:
            name = str(path.relative_to(go_dir))
            copy = args.notes / name
            if not copy.is_file():
                errors.append(f"{name}: no noted copy, {copy}")
                continue
            expected, errs = notes(copy.read_text(encoding="utf-8"), path.read_text(encoding="utf-8"), name)
            errors += errs
            funcs, errs = parse_listing(assemble(path, goarch, go_dir), path.name)
            n, diffs = check(funcs, expected, name)
            errors += [f"{name}: {e}" for e in errs] + diffs
            print(f"{name}: {n} lines with the model's bytes, {len(diffs)} differ")
            total += n
    if total == 0:
        errors.append("no line with the model's bytes: is the Go emitter writing them?")
    for e in errors[:200]:
        print(e, file=sys.stderr)
    if len(errors) > 200:
        print(f"... and {len(errors) - 200} more", file=sys.stderr)
    return 1 if errors else 0


if __name__ == "__main__":
    sys.exit(main())
