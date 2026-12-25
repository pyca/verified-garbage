import sys, re
sys.path.insert(0, '.')
src = [l.rstrip() for l in open('dbl.s')]
start = src.index('vg_p384_plain_double:')
body = []
for l in src[start + 1:]:
    s = l.strip()
    if s == 'ret': break
    body.append(s)
# body[0] is 'mov v22.d[1], x19'; the interpreter's instruction list skips nothing else, so index i of parse() = body index
excl = set(map(int, open('excl.txt').read().split()))
gp = set(map(int, open('gp.txt').read().split()))
gpa = set(map(int, open('gpa.txt').read().split()))
def neon(M, other):
    ins = []
    for i in range(M):
        acc = i % 16; a = 16 + (i % 6); b = 16 + ((i * 5 + 1) % 6)
        hi = '2' if i % 2 else ''
        ar = '4s' if hi else '2s'
        ins.append(f"umlal{hi} v{acc}.2d, v{a}.{ar}, v{b}.{ar}")
    ops = ['usra v{d}.2d, v{s}.2d, #24', 'and v{d}.16b, v{d}.16b, v{s}.16b', 'ushr v{d}.2d, v{s}.2d, #24', 'add v{d}.2d, v{d}.2d, v{s}.2d']
    out = []; k = 0
    for i, x in enumerate(ins):
        out.append(x)
        while k < other and k * M <= (i + 1) * other:
            out.append(ops[k % 4].format(d=24 + (k % 8), s=(k * 3) % 16)); k += 1
    while k < other: out.append(ops[k % 4].format(d=24 + (k % 8), s=(k * 3) % 16)); k += 1
    return out
variants = []
out = ['\t.text']
for name, cut, M, other in (('base', set(), 0, 0), ('cutZ', excl, 0, 0), ('cutZG', excl | gp | gpa, 0, 0),
                            ('cutZG_n256_180', excl | gp | gpa, 256, 180), ('cutZG_n256_300', excl | gp | gpa, 256, 300),
                            ('base_n256_180', set(), 256, 180), ('cutZ_n256_180', excl, 256, 180)):
    b = [l for i, l in enumerate(body) if i not in cut]
    ins = neon(M, other)
    n = len(b); k = len(ins); o = []; idx = 0
    for t, l in enumerate(b):
        o.append(l)
        while idx < k and idx * n < (t + 1) * k: o.append(ins[idx]); idx += 1
    o += ins[idx:]
    variants.append((name, len(b), k))
    out += [f"\t.globl {name}", "\t.p2align 6", f"{name}:"] + ['\t' + x for x in o] + ['\tret']
out += ['\t.globl run','\t.p2align 6','run:',
 '\tstp x29, x30, [sp, #-192]!','\tmov x29, sp',
 '\tstp x19, x20, [sp, #16]','\tstp x21, x22, [sp, #32]','\tstp x23, x24, [sp, #48]','\tstp x25, x26, [sp, #64]','\tstp x27, x28, [sp, #80]',
 '\tstp d8, d9, [sp, #96]','\tstp d10, d11, [sp, #112]','\tstp d12, d13, [sp, #128]','\tstp d14, d15, [sp, #144]',
 '\tstr x0, [sp, #160]','\tstr x2, [sp, #168]',
 '1:','\tldr x9, [sp, #160]','\tmov x0, x1','\tstr x1, [sp, #176]','\tblr x9','\tldr x1, [sp, #176]',
 '\tldr x2, [sp, #168]','\tsubs x2, x2, #1','\tstr x2, [sp, #168]','\tb.ne 1b',
 '\tldp x19, x20, [sp, #16]','\tldp x21, x22, [sp, #32]','\tldp x23, x24, [sp, #48]','\tldp x25, x26, [sp, #64]','\tldp x27, x28, [sp, #80]',
 '\tldp d8, d9, [sp, #96]','\tldp d10, d11, [sp, #112]','\tldp d12, d13, [sp, #128]','\tldp d14, d15, [sp, #144]',
 '\tldp x29, x30, [sp], #192','\tret']
open('k.s', 'w').write('\n'.join(out) + '\n')
with open('v.h', 'w') as f:
    for n, _, _ in variants: f.write(f"extern void {n}(void);\n")
    f.write("static struct {const char*n; void(*f)(void); int m, e;} V[]={\n")
    for n, s, k in variants: f.write(f'{{"{n}",{n},{s},{k}}},\n')
    f.write("};\n")
print(variants)
