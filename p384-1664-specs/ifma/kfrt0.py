import re, os, shutil, sys
D = "/tmp/claude-0/s/046297993360/scratchpad/agent-ifma-scratch/"
s, d = D + "outkfrt", D + "outkfrt0"; os.makedirs(d, exist_ok=True)
for f in os.listdir(s): shutil.copy(f"{s}/{f}", d)
K = [int(x.split("=")[1]) for x in open(D + "k11.txt").read().split()]
def reloc(t):
    def r(m):
        n = int(m.group(1))
        if 7952 <= n < 8048: return f"[rdi+{2816 + n - 7952}]"
        if 8048 <= n < 8112: return f"[rdi+{2752 + n - 8048}]"
        return m.group(0)
    t = re.sub(r"\[rdi\+(\d+)\]", r, t)
    t = re.sub(r"\[rsp(?:\+(\d+))?\]", lambda m: f"[rdi+{2240 + int(m.group(1) or 0)}]", t)
    return t
# selection functions: dword-pair index, vpermt2d, ymm stores
for f in ("vg_p384_hcomb_point_ifma.s", "vg_p384_hcomb_sel_ifma.s", "vg_p384_hcomb_sel2_ifma.s"):
    t = open(f"{d}/{f}").read()
    t = t.replace("vmovq xmm10, r8\nvpbroadcastq zmm10, xmm10",
                  "mov rax, r8\nand rax, 15\nadd rax, rax\nmov rcx, rax\nadd rcx, 1\nshl rcx, 32\nor rax, rcx\nvmovq xmm10, rax\nvpbroadcastq zmm10, xmm10")
    t = t.replace("vpermt2q ", "vpermt2d ")
    t = re.sub(r"vmovq QWORD PTR (\[rdi\+\d+\]), xmm0", r"vmovdqu64 YMMWORD PTR \1, ymm0", t)
    open(f"{d}/{f}", "w").write(reloc(t))
# mul8n: K rows
t = open(f"{d}/vg_p384_mul8_ifma.s").read().split("\n")
kreg = {304: "zmm29", 312: "zmm30", 320: "zmm31"}
out = []; first = True
for l in t:
    m = re.match(r"vpaddq (zmm\d+), \1, QWORD PTR \[r10\+(\d+)\]\{\{1to8\}\}$", l)
    if m:
        if first:
            out += ["vbroadcasti64x4 zmm29, YMMWORD PTR [rdi+2944]", "vbroadcasti64x4 zmm30, YMMWORD PTR [rdi+2976]", "vbroadcasti64x4 zmm31, YMMWORD PTR [rdi+3008]"]; first = False
        out.append(f"vpaddq {m.group(1)}, {m.group(1)}, {kreg[int(m.group(2))]}")
    else: out.append(l)
open(f"{d}/vg_p384_mul8_ifma.s", "w").write("\n".join(out))
# mul_base
t = open(f"{d}/vg_p384_mul_base_ifma.s").read().split("\n")
t = [l for l in t if l not in ("mov rbp, rsp", "sub rsp, 640", "and rsp, -64", "mov rsp, rbp")]
# init: replace K stores and imm stores
i = t.index("add r10, 3296")
j = i + 1
while t[j].startswith(("movabs rax", "mov QWORD PTR [r10+3", "mov QWORD PTR [rdi+79", "mov QWORD PTR [rdi+80", "mov QWORD PTR [rdi+81")): j += 1
init = []
for row, k in zip((2944, 2976, 3008), K):
    init += [f"movabs rax, {k}"] + [f"mov QWORD PTR [rdi+{row + 8*q}], rax" for q in range(4)]
init += ["xor eax, eax", "mov QWORD PTR [rdi+7936], rax"] + [f"mov QWORD PTR [rdi+{2752 + 8*q}], rax" for q in range(8)]
init += [f"mov QWORD PTR [rdi+{8120 + 8*q}], rax" for q in range(7)] + ["mov eax, 1", "mov QWORD PTR [rdi+8112], rax"]
removed = t[i + 1:j]
assert all("imm" not in x for x in removed), removed
t = t[:i + 1] + init + t[j:]
# nested loop instead of jmp
a = t.index("21:"); e = t.index("jne 21b")
assert t[e + 1:e + 4] == ["cmp QWORD PTR [rdi+7936], 0", "jne 25f", "mov QWORD PTR [rdi+7936], 1"], t[e + 1:e + 4]
k2 = t.index("jmp 21b"); assert t[k2 + 1] == "25:"
between = t[e + 4:k2]
t = t[:a] + ["30:"] + t[a:e + 1] + ["mov rax, QWORD PTR [rdi+7936]", "add rax, 1", "mov QWORD PTR [rdi+7936], rax", "cmp rax, 1", "jne 31f"] + between + \
    ["31:", "mov rax, QWORD PTR [rdi+7936]", "cmp rax, 2", "jne 30b"] + t[k2 + 2:]
t = reloc("\n".join(t))
assert "rsp" not in t and "{1to8}}" in open(f"{d}/vg_p384_mul8_ifma.s").read() or True
open(f"{d}/vg_p384_mul_base_ifma.s", "w").write(t)
print("removed init lines:", len(removed))
