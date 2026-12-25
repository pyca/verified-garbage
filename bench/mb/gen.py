"""Prototype: the last three layers of ML-DSA's inverse transform, over one or two columns."""
import re
q=8380417
br8=lambda i:int(f'{i:08b}'[::-1],2)
z=lambda i:(q-pow(1753,br8(i),q))%q
G=[[(0,1)],[(2,3)],[(4,5)],[(6,7)],[(0,2),(1,3)],[(4,6),(5,7)],[(0,4),(1,5),(2,6),(3,7)]]
S=16382
roots=[z(7-j) for j in range(6)]+[z(1)*S%q,S]
def col(regs,free,off,fin):
    R=list(regs);F=free;o=[f'ldr q{R[j]}, [x2, #{128*j+off}]' for j in range(8)]
    lane=lambda k,b:f'v{24+k//2}.s[{2*(k%2)+b}]'
    def times(d,t,k,op='sqdmulh'):
        return [f'{op} v{t}.4s, v{d}.4s, {lane(k,1)}',f'mul v{d}.4s, v{d}.4s, {lane(k,0)}',f'mls v{d}.4s, v{t}.4s, v28.s[0]']
    canon=set()
    for k,g in enumerate(G):
        for a,b in g:
            o+=[f'sub v{F}.4s, v{R[a]}.4s, v{R[b]}.4s',f'add v{R[a]}.4s, v{R[a]}.4s, v{R[b]}.4s']+times(F,R[b],k,'sqrdmulh' if k==6 else 'sqdmulh')
            R[b],F=F,R[b]
    for j in range(4): o+=times(R[j],F,7,'sqrdmulh')
    for j in range(8): o+=[f'add v{F}.4s, v{R[j]}.4s, v28.4s',f'umin v{R[j]}.4s, v{R[j]}.4s, v{F}.4s',f'str q{R[j]}, [x2, #{128*j+off}]']
    return o
def bar(x,rnd): return (x*2**31+(q//2 if rnd else 0))//q
def tail(n):
    A=col(range(8),29,0,1)
    if n==2:
        B=col(range(16,24),30,16,1); A=[x for p in zip(A,B) for x in p]
    return ['mov x2, x0',f'mov x12, #{8//n}']+['adrp x1, {MB_T}','add x1, x1, {MB_T}','ldr q24, [x1, #0]','ldr q25, [x1, #16]','ldr q26, [x1, #32]','ldr q27, [x1, #48]','ldr q28, [x1, #64]','20:']+A+[f'add x2, x2, #{16*n}','sub x12, x12, #1','cbnz x12, 20b','ret']
W=[]
for k,r in enumerate(roots): W+=[r,bar(r,k>=6)]
tab='.section .rodata\n.p2align 6\nMB_T:\n.word '+','.join(map(str,W+[q]*4))+'\n.text\n'
def out(n,L,t):
    open(n+'.s','w').write(n+':\n'+'\n'.join(L)+'\n'); open('tab_'+n+'.s','w').write(t)
out('mldsa_t1',tail(1),tab); out('mldsa_t2',tail(2),tab)
# the present last loop, alone
s=open('vg_i.s').read()
s=re.sub(r'//.*','',s); L=[l.strip() for l in s.split('\n') if l.strip()]
L=L[L.index('vg_mldsa_montgomery_inv_ntt:')+1:]
i=next(k for k,l in enumerate(L) if l.startswith('cbnz x11')); one=L[:i+1]+['ret']; st=L.index('20:')
two=[l for l in L[:st] if not l.startswith('movz x11')]+['add x0, x0, #1024','add x1, x1, #3840']+L[i+1:]
itab=open('tab_i.s').read()
out('mldsa_i1',one,itab); out('mldsa_i2',two,itab)
# five products of 16 coefficients an iteration, Montgomery reduction
def prod(c):
    o=[]
    for v in range(4):
        h,l,a,b=0+2*0+v+16,20+v,24+v%2,26+v%2
        for k in range(c):
            o+=[f'ldr q{a}, [x13, #{1024*k+16*v}]',f'ldr q{b}, [x14, #{1024*k+16*v}]',
                f'{"smull" if k==0 else "smlal"} v{l}.2d, v{a}.2s, v{b}.2s',f'{"smull2" if k==0 else "smlal2"} v{h}.2d, v{a}.4s, v{b}.4s']
        o+=[f'uzp1 v{v}.4s, v{l}.4s, v{h}.4s',f'uzp2 v{h}.4s, v{l}.4s, v{h}.4s',f'mul v{v}.4s, v{v}.4s, v30.4s',f'sqdmulh v{v}.4s, v{v}.4s, v31.4s',
            f'sshr v{v}.4s, v{v}.4s, #1',f'sub v{h}.4s, v{h}.4s, v{v}.4s',f'str q{h}, [x0, #{16*v}]']
    return ['mov x13, x1','mov x14, x2','movz w10, #8193','movk w10, #896, lsl #16','dup v30.4s, w10','movz w9, #57345','movk w9, #127, lsl #16','dup v31.4s, w9','movz x11, #16','20:']+o+['add x13, x13, #64','add x14, x14, #64','add x0, x0, #64','sub x11, x11, #1','cbnz x11, 20b','ret']
out('mldsa_p5',prod(5),'')
