"""bench/ only: put the compiled prototype (gcc -S of inv.c) in place of the body of the generated
vg_p384_inv_mod_<x> of the riscv64 crate, behind a wrapper from its ABI (working space in s0) to C's
(a0), which keeps ra and t1 (that vg_p384_mul_mod_<x>, which the chain called, preserves).

usage: python3 -I splice.py p|n gcc-output.s crate-file.rs"""
import re, sys
x, src, dst = sys.argv[1:4]
lines = open(src).read().splitlines()
start = lines.index(f"vgproto_inv_{x}:")
body = []
for l in lines[start + 1:]:
    if l.strip().startswith(".size"):
        break
    if l.strip().startswith((".cfi", ".LF")):
        continue
    l = re.sub(r"\.L(\w+)", rf".Lvgp{x}_\1", l)
    body.append(l.replace("\t", " ").strip())
# the constants gcc put in .rodata (.LC*), after the function
data, on = [], False
for l in lines[start:]:
    t = l.strip()
    if t.startswith(".section") and ".rodata" in t:
        on = True; data.append(".pushsection .rodata"); continue
    if on and t.startswith((".ident", ".section")):
        break
    if on:
        data.append(re.sub(r"\.L(\w+)", rf".Lvgp{x}_\1", t))
if on:
    data.append(".popsection")
body += data
assert not any("{" in l or "}" in l for l in body)
asm = "\n".join([
    ".option push", ".option arch, +m, +c",
    "addi sp, sp, -16", "sd ra, 0(sp)", "sd t1, 8(sp)", "mv a0, s0",
    f"call .Lvgp{x}_body",
    "ld ra, 0(sp)", "ld t1, 8(sp)", "addi sp, sp, 16", "ret",
    f".Lvgp{x}_body:"] + body + [".p2align 6", ".option pop"])
rs = open(dst).read()
head = rs[:rs.index("core::arch::naked_asm!(")]
open(dst, "w").write(head + 'core::arch::naked_asm!(\n        r#"' + asm + '"#,\n    )\n}\n')
