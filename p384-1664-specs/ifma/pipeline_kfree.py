#!/usr/bin/env python3
"""pipeline.py <raw dir (Lean-printed 4qp-style)> <out dir>: apply kblend, mul8n (+K consts), shared step loop, pair conversion."""
import sys, re, os
D = "/tmp/claude-0/s/046297993360/scratchpad/agent-ifma-scratch/"
src, dst = sys.argv[1], sys.argv[2]; os.makedirs(dst, exist_ok=True)
pt = open(f"{src}/vg_p384_hcomb_point_ifma.s").read()
if os.environ.get("GPRB"):
    pt = re.sub(r"vmovq xmm(1[0-4]), rcx\nvpbroadcastq zmm\1, xmm\1", lambda m: f"vpbroadcastq zmm{m.group(1)}, rcx", pt)
open(f"{dst}/vg_p384_hcomb_point_ifma.s", "w").write(pt)
open(f"{dst}/vg_p384_mul8_ifma.s", "w").write(open(D + "mul8n.s").read())
p = pt.split("\n"); sel = p[:p.index("vzeroupper") + 1] + ["ret"]
open(f"{dst}/vg_p384_hcomb_sel_ifma.s", "w").write("\n".join(sel) + "\n")
open(f"{dst}/vg_p384_hcomb_sel2_ifma.s", "w").write("\n".join(sel).replace("[rdi+3648]", "[rdi+7952]").replace("[rdi+3680]", "[rdi+7984]") + "\n")
t = open(f"{src}/vg_p384_mul_base_ifma.s").read().split("\n")
K = [int(x.split("=")[1]) for x in open(D + "k11.txt").read().split()]
i = t.index("add r10, 3296")
ins = []
for o, k in zip((304, 312, 320), K): ins += [f"movabs rax, {k}", f"mov QWORD PTR [r10+{o}], rax"]
ins += ["mov QWORD PTR [rdi+7936], 0"] + [f"mov QWORD PTR [rdi+{8048+8*q}], 0" for q in range(8)]
t = t[:i + 1] + ins + t[i + 1:]
# shared loop: find step loops (label bodies containing mul8 calls)
labs = [(k, re.match(r"^(\d+):$", l).group(1)) for k, l in enumerate(t) if re.match(r"^(\d+):$", l)]
loops = []
for k, lab in labs:
    try: e = t.index(f"jne {lab}b", k)
    except ValueError: continue
    if any("mul8" in x for x in t[k:e]): loops.append((k, e, lab))
assert len(loops) == 2, loops
(a1, e1, l1), (a2, e2, l2) = loops
b1 = [x for x in t[a1 + 1:e1]]; b2 = [x for x in t[a2 + 1:e2]]
inner1 = re.findall(r"^(\d+):$", "\n".join(b1), re.M); inner2 = re.findall(r"^(\d+):$", "\n".join(b2), re.M)
norm = lambda b, labs: [re.sub(r"\b(" + "|".join(labs) + r")([fb]?)\b", r"L\2", x) if labs else x for x in b]
assert norm(b1, inner1) == norm(b2, inner2), "loop bodies differ"
t = t[:e1 + 1] + ["cmp QWORD PTR [rdi+7936], 0", "jne 25f", "mov QWORD PTR [rdi+7936], 1"] + t[e1 + 1:a2] + [f"jmp {l1}b", "25:"] + t[e2 + 1:]
# pair conversion
pat = ["add rbx, 1", "call {vg_p384_hcomb_point_ifma}"] + [f"vmovdqu64 YMMWORD PTR [rsp{'+'+str(64*i) if i else ''}], ymm{i}" for i in range(8)] + ["mov r13, r12", "add rbx, 16", "call {vg_p384_hcomb_point_ifma}"] + [f"vmovdqu64 YMMWORD PTR [rsp+{64*i+32}], ymm{i}" for i in range(8)] + ["sub rbx, 17"]
conv = ["add rbx, 1", "call {vg_p384_hcomb_sel_ifma}", "mov QWORD PTR [rdi+8056], r9", "mov r13, r12", "add rbx, 16", "call {vg_p384_hcomb_sel2_ifma}", "mov QWORD PTR [rdi+8088], r9", "sub rbx, 17",
        "vmovdqu64 zmm30, ZMMWORD PTR [rdi+8048]", "vbroadcasti64x4 zmm29, YMMWORD PTR [r10+136]"]
for i in range(8):
    off = 6 * i if i < 7 else 40
    conv += [f"vpbroadcastq ymm{i}, QWORD PTR [rdi+{3648+off}]", f"vpbroadcastq ymm16, QWORD PTR [rdi+{7952+off}]", f"vinserti64x4 zmm{i}, zmm{i}, ymm16, 1",
             f"vpbroadcastq ymm17, QWORD PTR [rdi+{3696+off}]", f"vpbroadcastq ymm18, QWORD PTR [rdi+{8000+off}]", f"vinserti64x4 zmm17, zmm17, ymm18, 1",
             f"vpternlogq zmm{i}, zmm17, zmm29, 216",
             (f"vpandq zmm{i}, zmm{i}, QWORD PTR [r10+96]{{{{1to8}}}}" if i < 7 else f"vpsrlq zmm{i}, zmm{i}, 16"),
             f"vpxorq zmm{i}, zmm{i}, zmm30", f"vpsubq zmm{i}, zmm{i}, zmm30", f"vmovdqu64 ZMMWORD PTR [rsp{'+'+str(64*i) if i else ''}], zmm{i}"]
out = []; k = 0; n = 0
while k < len(t):
    if t[k:k + len(pat)] == pat: out += conv; k += len(pat); n += 1
    else: out.append(t[k]); k += 1
open(f"{dst}/vg_p384_mul_base_ifma.s", "w").write("\n".join(out))
print(n, "pairs converted; loops", l1, l2)
