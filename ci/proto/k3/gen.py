import re
C='/home/user/verified-garbage/crates/verified-garbage-asm-aarch64/'
out=['.text']
def const(n):
    s=open(C+f'src/consts/{n.lower()}.rs').read()
    body=re.search(r'Table\(\*b"\\?\n?(.*?)"\)',s,re.S)[1]
    return bytes(int(x,16) for x in re.findall(r'\\x([0-9a-f]{2})',body))
used=set()
for f in ('vg_keccak_f1600_x2_sha3','vg_keccak_f1600_x3_sha3','vg_keccak_f1600_sha3','vg_keccak_f1600','vg_keccak_f1600_lanes','vg_mldsa_rej_ntt_poly4_sha3','vg_mldsa_rej_ntt_parse','vg_keccak_absorb_blocks_sha3','vg_keccak_absorb_blocks'):
    s=open(C+f'assembly/internal/{f}.s').read()
    s=re.sub(r'//.*','',s)
    s=re.sub(r'adrp (x\d+), \{(\w+)\}\n\s*add \1, \1, \{\2\}',lambda m:(used.add(m[2]),f'adr {m[1]}, L{m[2]}')[1],s)
    s=re.sub(r'bl \{(\w+)\}',r'bl \1',s); assert not re.search(r'\{[A-Za-z_]*vg_|\{VG',s)
    s=s.replace(f+':',f'.globl {f}\n.globl _{f}\n.p2align 6\n{f}:\n_{f}:',1)
    out.append(s)
for n in sorted(used):
    b=const(n); print(n,len(b)); out.append(f'.p2align 8\nL{n}:\n'+'\n'.join('.byte '+','.join(str(x) for x in b[i:i+16]) for i in range(0,len(b),16)))
open('k.s','w').write('\n'.join(out)+'\n')
# vg_mldsa_rej_ntt_poly4_sha3 with the two-state permutation's scheduled rounds
D=C+'assembly/internal/'
x=open(D+'vg_keccak_f1600_x2_sha3.s').read().split('\n')
i0=x.index('\tmovz x17, #12, lsl #0')+2; i1=x.index('\tadd x16, x16, #32'); rb=x[i0:i1]
k=open('k.s').read()
a=k.index('.globl vg_mldsa_rej_ntt_poly4_sha3'); b=k.index('.text') if 0 else k.index('.globl vg_mldsa_rej_ntt_parse')
f=k[a:b].replace('vg_mldsa_rej_ntt_poly4_sha3','poly4b').split('\n')
out=[];j=0;n=0
while j<len(f):
    out.append(f[j])
    if f[j].strip()=='movz x17, #12, lsl #0':
        out.append(f[j+1]); e=j+2
        while f[e].strip()!='add x16, x16, #32': e+=1
        print('replacing',e-j-2,'by',len(rb)); out+=rb; j=e; n+=1; continue
    j+=1
print(n)
open('k.s','w').write(k+'\n.text\n'+'\n'.join(out)+'\n')
