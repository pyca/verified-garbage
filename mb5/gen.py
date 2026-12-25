import sys
sys.path.insert(0, '.')
from neonz import neon_block, scalar_tail
src = [l.rstrip() for l in open('dbl.s')]
start = src.index('vg_p384_plain_double:')
body = []
for l in src[start + 1:]:
    s = l.strip()
    if s == 'ret': break
    body.append(s)
excl = set(map(int, open('excl.txt').read().split()))
out = ['\t.text']
def emit(name, b, ins, tail):
    # b ends with 'umov x19, v22.d[1]'
    assert b[-1].startswith('umov x19')
    core = b[:-1]
    n = len(core); k = len(ins); o = []; idx = 0
    for t, l in enumerate(core):
        o.append(l)
        while idx < k and idx * n < (t + 1) * k: o.append(ins[idx]); idx += 1
    o += ins[idx:] + tail + [b[-1]]
    out.extend([f"\t.globl {name}", "\t.p2align 6", f"{name}:"] + ['\t' + x for x in o] + ['\tret'])
    return len(o)
emit('base', body, [], [])
nb = neon_block(); st = scalar_tail()
cut = [l for i, l in enumerate(body) if i not in excl]
print('split: scalar', len(cut), 'neon', len(nb), 'tail', len(st))
emit('split', cut, nb, st)
open('k.s', 'w').write('\n'.join(out) + '\n')

out2 = ['\t.globl run','\t.p2align 6','run:',
 '\tstp x29, x30, [sp, #-192]!','\tmov x29, sp',
 '\tstp x19, x20, [sp, #16]','\tstp x21, x22, [sp, #32]','\tstp x23, x24, [sp, #48]','\tstp x25, x26, [sp, #64]','\tstp x27, x28, [sp, #80]',
 '\tstp d8, d9, [sp, #96]','\tstp d10, d11, [sp, #112]','\tstp d12, d13, [sp, #128]','\tstp d14, d15, [sp, #144]',
 '\tstr x0, [sp, #160]','\tstr x2, [sp, #168]',
 '1:','\tldr x9, [sp, #160]','\tmov x0, x1','\tstr x1, [sp, #176]','\tblr x9','\tldr x1, [sp, #176]',
 '\tldr x2, [sp, #168]','\tsubs x2, x2, #1','\tstr x2, [sp, #168]','\tb.ne 1b',
 '\tldp x19, x20, [sp, #16]','\tldp x21, x22, [sp, #32]','\tldp x23, x24, [sp, #48]','\tldp x25, x26, [sp, #64]','\tldp x27, x28, [sp, #80]',
 '\tldp d8, d9, [sp, #96]','\tldp d10, d11, [sp, #112]','\tldp d12, d13, [sp, #128]','\tldp d14, d15, [sp, #144]',
 '\tldp x29, x30, [sp], #192','\tret']
open('k.s', 'a').write('\n'.join(out2) + '\n')
with open('v.h', 'w') as f:
    f.write('extern void base(void); extern void split(void);\n')
    f.write('static struct {const char*n; void(*f)(void); int m, e;} V[]={{"base",base,%d,0},{"split",split,%d,%d}};\n' % (len(body), len(cut), len(nb) + len(st)))
