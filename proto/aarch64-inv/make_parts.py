s = open("new.S").read()
i = s.index("SYM(vg_inv6_new):"); j = s.index(".p2align 6", i)
body = s[i:j].replace("SYM(vg_inv6_new):", "SYM(vg_inv6_stub):").replace("bl SYM(vg_divsteps59_new)", "bl SYM(stub_ds)")
for a in ("30", "31", "32"):
    body = body.replace(a + ":", "4" + a[1] + ":").replace(a + "b", "4" + a[1] + "b")
extra = ".p2align 6\n.globl SYM(vg_inv6_stub)\n" + body + "\n.p2align 6\nSYM(stub_ds):\n\tmovz x4, #3\n\tmovz x5, #5\n\tmovz x6, #7\n\tmovz x7, #9\n\tret\n"
extra += ".p2align 6\n.globl SYM(ds15)\nSYM(ds15):\n\tstp x29, x30, [sp, #-16]!\n\tmovz x15, #15\n\tmovz x1, #1\n50:\n\tldr x2, [x0]\n\tldr x3, [x0, #8]\n\tbl SYM(vg_divsteps59_new)\n\tstr x4, [x0, #16]\n\tsub x15, x15, #1\n\tcbnz x15, 50b\n\tldp x29, x30, [sp], #16\n\tret\n"
open("parts.S", "w").write(s + "\n" + extra)
