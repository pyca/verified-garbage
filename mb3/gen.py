import sys
src=[l.rstrip() for l in open(sys.argv[1])]
start=src.index('vg_p384_plain_double:')
body=[]
for l in src[start+1:]:
    s=l.strip()
    if s=='ret': break
    body.append(s)
out=['\t.text']
variants=[]
for M in (0,49,98,147,196,294):
  for extra in (0,1):
    if extra and M==0: continue
    name=f"dbl_{M}_{extra}"; variants.append((name,M,extra))
    ins=[]
    for i in range(M):
        acc=i%16; acc = acc if acc<8 else acc  # v0..v15
        a=16+(i%6); b=16+((i*5+1)%6)
        hi='2' if i%2 else ''
        ar='4s' if hi else '2s'
        ins.append(f"umlal{hi} v{acc}.2d, v{a}.{ar}, v{b}.{ar}")
        if extra and i%5 in (1,3):
            # carry-like work: shift and add on other regs
            j=i%8
            ins.append(f"usra v{24+j}.2d, v{acc}.2d, #28")
    n=len(body); k=len(ins)
    o=[]; idx=0
    for t,l in enumerate(body):
        o.append(l)
        while idx < k and idx*n < (t+1)*k:
            o.append(ins[idx]); idx+=1
    o+=ins[idx:]
    out+=[f"\t.globl {name}", f"\t.p2align 6", f"{name}:"]+['\t'+x for x in o]+['\tret']
# loop wrapper: run(fn, buf, n)
out+=['\t.globl run','\t.p2align 6','run:',
 '\tstp x29, x30, [sp, #-192]!','\tmov x29, sp',
 '\tstp x19, x20, [sp, #16]','\tstp x21, x22, [sp, #32]','\tstp x23, x24, [sp, #48]','\tstp x25, x26, [sp, #64]','\tstp x27, x28, [sp, #80]',
 '\tstp d8, d9, [sp, #96]','\tstp d10, d11, [sp, #112]','\tstp d12, d13, [sp, #128]','\tstp d14, d15, [sp, #144]',
 '\tstr x0, [sp, #160]','\tstr x2, [sp, #168]',
 '1:','\tldr x9, [sp, #160]','\tmov x0, x1','\tstr x1, [sp, #176]','\tblr x9','\tldr x1, [sp, #176]',
 '\tldr x2, [sp, #168]','\tsubs x2, x2, #1','\tstr x2, [sp, #168]','\tb.ne 1b',
 '\tldp x19, x20, [sp, #16]','\tldp x21, x22, [sp, #32]','\tldp x23, x24, [sp, #48]','\tldp x25, x26, [sp, #64]','\tldp x27, x28, [sp, #80]',
 '\tldp d8, d9, [sp, #96]','\tldp d10, d11, [sp, #112]','\tldp d12, d13, [sp, #128]','\tldp d14, d15, [sp, #144]',
 '\tldp x29, x30, [sp], #192','\tret']
open('k.s','w').write('\n'.join(out)+'\n')
with open('v.h','w') as f:
  for n,_,_ in variants: f.write(f"extern void {n}(void);\n")
  f.write("static struct {const char*n; void(*f)(void); int m, e;} V[]={\n")
  for n,M,e in variants: f.write(f'{{"{n}",{n},{M},{e}}},\n')
  f.write("};\n")
