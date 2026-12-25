"""bench/ only: turns a QEMU exec trace (qemu-aarch64 -one-insn-per-tb -d exec,nochain) of one call into a straight-line
llvm-mca input: the dynamic instruction stream of the functions named, without the branches (counted on stderr).
Usage: python3 -I trace.py BINARY TRACE.log FUNC [FUNC...] > out.s"""
import re, subprocess, sys

binary, log, funcs = sys.argv[1], sys.argv[2], set(sys.argv[3:])
dis = subprocess.run(["llvm-objdump", "-d", "--no-show-raw-insn", "--triple=aarch64", binary],
                     capture_output=True, text=True, check=True).stdout
text, owner, cur = {}, {}, None
for line in dis.splitlines():
    m = re.match(r"^([0-9a-f]+) <(.*)>:", line)
    if m:
        cur = m.group(2)
        continue
    m = re.match(r"^\s+([0-9a-f]+):\s+(.*)$", line)
    if m:
        pc = int(m.group(1), 16)
        text[pc] = m.group(2).split("//")[0].strip()
        owner[pc] = cur
out, branches = [], 0
for line in open(log):
    m = re.search(r"\[[0-9a-f]+/([0-9a-f]+)/", line)
    if not m:
        continue
    pc = int(m.group(1), 16)
    if owner.get(pc) not in funcs:
        continue
    ins = text[pc]
    op = ins.split()[0]
    if op in ("b", "bl", "ret", "cbz", "cbnz", "blr", "br") or op.startswith("b."):
        branches += 1
        continue
    out.append(ins)
print("\n".join(out))
print(f"{len(out)} instructions, {branches} branches", file=sys.stderr)
