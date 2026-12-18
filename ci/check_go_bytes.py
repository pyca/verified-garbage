#!/usr/bin/env python3
"""Checks that Go's assembler writes, for every line of the generated Go
assembly that has the model's machine code, exactly those bytes.

The proofs are about the model's machine code of each instruction
(`Instr.encode`, `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`). In each
generated `vg_<goarch>.s`, the Go emitter ends each line of a verified
function's body that the printer gives the model's machine code of in those
bytes (`lean/VerifiedGarbage/TCB/Go.lean`, "The bytes of each line"), `\t// =`
and their hexadecimal digits in the order they are in memory:

    BYTE $0x49; BYTE $0x89; BYTE $0xd0	// mov r8, rdx	// =4989d0
    RET	// =c3

Where the printer leaves a line's encoding to Go's assembler and the model's
encoder gives other encodings of its instruction (`Instr.encodeAlts`,
`lean/VerifiedGarbage/TCB/X86_64/Encode.lean`), they come before, `\t// ~`
and the digits of each, separated by `|`, and are accepted too:

    VPOR Y10, Y0, Y0	// ~c4c17debc2	// =c5adebc0

Go's assembler encodes the line itself, whatever its text: a Go instruction
(`PUSHQ BX`) as it chooses, `BYTE` and `WORD` as their values. So this
script assembles each file of each package under `go/internal/generated/`
with the toolchain `go` runs (`go tool asm -S`, which lists each instruction with
its offset and source line, then each function's bytes and relocations), and
fails on any noted line whose bytes are none of the model's, any such line the
listing does not have, and any relocation in such a line's bytes. The other
lines (labels, branches and calls, whose bytes the assembler and linker
choose, the address of a table, and the stubs, which are trusted) are not
checked. After a function's last instruction, Go may pad it with zeros to
its alignment (arm64), which are no line's.

Usage: python3 ci/check_go_bytes.py [--go-dir go] [--goarch amd64 ...]
"""

from __future__ import annotations

import argparse
import os
import re
import subprocess
import sys
from bisect import bisect_right
from concurrent.futures import ProcessPoolExecutor
from dataclasses import dataclass, field
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent

GOARCHES = ("amd64", "arm64")

# The model's bytes at the end of a line (`bytesNote`), and the other
# encodings before them, if any (`altsNote`).
NOTE = "\t// ="
ALTS = "\t// ~"

# A symbol's header in the listing: `name STEXT static ... size=1079 ...`.
SYMBOL = re.compile(r"^(\S+) (S[A-Z]+) .*\bsize=(\d+)\b")


@dataclass
class Function:
    """A function of the listing: the offset and source line of each run of
    instructions of one line, in order, its bytes and its relocations."""

    name: str
    size: int
    lines: list[tuple[int, int]] = field(default_factory=list)
    code: bytearray = field(default_factory=bytearray)
    rels: list[tuple[int, int]] = field(default_factory=list)


def notes(text: str) -> dict[int, list[bytes]]:
    """The encodings of each line of the file's text `text` that has the
    model's bytes, by line number: those first, then the others, if any."""
    out = {}
    for n, line in enumerate(text.split("\n"), 1):
        line, note, digits = line.rpartition(NOTE)
        if note:
            _, alts, others = line.rpartition(ALTS)
            out[n] = [bytes.fromhex(digits)] + ([bytes.fromhex(a) for a in others.split("|")] if alts else [])
    return out


def parse_listing(text: str, source: str) -> tuple[list[Function], list[str]]:
    """The functions (`STEXT`) of `go tool asm -S`'s listing, and what in it
    could not be read. The listing is a symbol's header, then a line for each
    instruction, `\t0x0000 00000 (file.s:12)\tMOVQ ...`, a line for each 16
    of its bytes, `\t0x0000 49 89 d0 ...  I..`, and one for each relocation,
    `\trel 10+4 t=R_CALL name+0`; this reads only what it needs of them, by
    position, a regular expression for each being twice as slow."""
    funcs: list[Function] = []
    errors: list[str] = []
    cur: Function | None = None
    for line in text.splitlines():
        if not line.startswith("\t"):
            m = SYMBOL.match(line)
            cur = Function(m[1], int(m[3])) if m and m[2] == "STEXT" else None
            if cur is not None:
                funcs.append(cur)
        elif cur is None:
            continue
        elif line.startswith("\trel "):
            off, size = line[5:].split(" ", 1)[0].split("+")
            cur.rels.append((int(off), int(size)))
        else:
            pc, rest = line[1:].split(" ", 1)
            if rest[2:3] in ("", " "):
                # Bytes: hexadecimal pairs to column 48, then their text.
                if int(pc, 16) != len(cur.code):
                    errors.append(f"{cur.name}: bytes at {pc} after {len(cur.code):#x} of them")
                cur.code += bytes.fromhex(rest[:47])
                continue
            file, _, ln = rest[rest.index("(") + 1:rest.index(")")].rpartition(":")
            if file != source:
                errors.append(f"{cur.name}: an instruction of {file}:{ln}, not {source}")
            if not cur.lines or cur.lines[-1][1] != int(ln):
                cur.lines.append((int(pc, 16), int(ln)))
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
    ends = [start for start, _ in f.lines[1:]] + [f.size]
    for (start, ln), end in zip(f.lines, ends):
        if ln in ranges:
            errors.append(f"{f.name}: the instructions of line {ln} are not together")
        ranges[ln] = (start, end)
    return ranges, errors


def check(funcs: list[Function], expected: dict[int, list[bytes]], name: str) -> tuple[int, list[str]]:
    """How many lines with the model's bytes `funcs` has, and every
    difference from `expected` (each line's encodings, any of which it may
    have)."""
    errors = []
    seen: set[int] = set()
    for f in funcs:
        ranges, errs = line_ranges(f)
        errors += [f"{name}: {e}" for e in errs if any(ln in expected for ln in ranges)]
        for ln, (start, end) in ranges.items():
            wants = expected.get(ln)
            if wants is None:
                continue
            seen.add(ln)
            got = f.code[start:end]
            # The padding after the function's last instruction.
            if not any(got == w or (end == f.size and got.startswith(w) and not any(got[len(w):]))
                       for w in wants):
                also = "".join(f", or {w.hex()}" for w in wants[1:])
                errors.append(f"{name}:{ln}: {f.name}+{start:#x}: Go wrote {got.hex()}, "
                              f"the model's bytes are {wants[0].hex()}{also}")
        # A relocation of no bytes (`R_CALLIND`, which marks a call through
        # a register) changes none; any other may not be in a noted line.
        starts = [start for start, _ in f.lines]
        for off, size in f.rels:
            for i in range(bisect_right(starts, off) - 1, bisect_right(starts, off + size - 1) if size else 0):
                start, ln = f.lines[i]
                if ln in expected:
                    errors.append(f"{name}:{ln}: {f.name}+{start:#x}: a relocation at {off:#x} in the line's bytes")
    for ln in sorted(set(expected) - seen):
        errors.append(f"{name}:{ln}: the model's bytes, but no instruction of the line in Go's listing")
    return len(seen), errors


def go_info(go_dir: Path) -> tuple[str, str]:
    """The toolchain's `GOROOT` and the module's path, asked of `go` once."""
    out = subprocess.run(["go", "list", "-m", "-f", "{{context.GOROOT}} {{.Path}}"], cwd=go_dir,
                         check=True, capture_output=True, text=True).stdout.split()
    return out[0], out[1]


def assemble(path: Path, goarch: str, goroot: str, pkg: str) -> str:
    """`go tool asm -S`'s listing of `path`, of the package `pkg`, as `go build`
    assembles it."""
    env = dict(os.environ, GOARCH=goarch, GOOS="linux")
    r = subprocess.run(
        ["go", "tool", "asm", "-S", "-p", pkg, "-I", os.path.join(goroot, "pkg", "include"),
         "-D", "GOOS_linux", "-D", f"GOARCH_{goarch}", "-o", os.devnull, path.name],
        cwd=path.parent, env=env, check=False, capture_output=True, text=True)
    if r.returncode != 0:
        raise SystemExit(f"go tool asm failed on {path}:\n{r.stderr}")
    return r.stdout


def check_file(path: Path, goarch: str, goroot: str, module: str, go_dir: Path) -> tuple[str, int, list[str]]:
    """The name of the file `path`, how many lines with the model's bytes it
    has, and every difference."""
    name = str(path.relative_to(go_dir))
    pkg = module + "/" + str(path.parent.relative_to(go_dir))
    expected = notes(path.read_text(encoding="utf-8"))
    funcs, errs = parse_listing(assemble(path, goarch, goroot, pkg), path.name)
    n, diffs = check(funcs, expected, name)
    return name, n, [f"{name}: {e}" for e in errs] + diffs


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--go-dir", type=Path, default=ROOT / "go")
    ap.add_argument("--goarch", action="append", choices=GOARCHES)
    args = ap.parse_args()
    go_dir = args.go_dir.resolve()
    files = sorted((go_dir / "internal" / "generated").glob("*/vg_*.s"))
    goroot, module = go_info(go_dir)
    jobs = [(p, goarch) for goarch in args.goarch or GOARCHES for p in files if p.name == f"vg_{goarch}.s"]
    errors: list[str] = []
    total = 0
    # Each file in a process of its own: assembling and reading the listing
    # take about the same time, and each file is independent.
    with ProcessPoolExecutor(max_workers=min(len(jobs), os.cpu_count() or 1) or 1) as pool:
        futures = [pool.submit(check_file, p, goarch, goroot, module, go_dir) for p, goarch in jobs]
        for fut in futures:
            name, n, diffs = fut.result()
            errors += diffs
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
