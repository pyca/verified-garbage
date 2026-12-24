from try_ import *
import gen
gen.STRIDE=int(__import__('os').environ.get('S','40'))
RCV=[]
def lfsr():
    r=1
    def bit():
        nonlocal r
        b=r&1; r=(r<<1)^(0x171 if r&0x80 else 0); return b
    out=[]
    for i in range(24):
        v=0
        for j in range(7):
            if bit(): v|=1<<((1<<j)-1)
        out.append(v)
    return out
body,ins,outs=loop(); outs=list(outs); body=coalesce(body,outs)
PV=['P1','P2','P3','P4']
for k in range(1,5): cst(tuple((p+k)%5 for p in range(5)))
def order(ops): return ops
c,mp=color(body,ins,outs,PV,1); print('pressure',mp,'ops',len(body),c is not None)

def conv(lay,want,steps):
    ops.clear(); regs=[new() for _ in range(5)]; ins=list(regs)
    for ps,off in steps: regs,lay=blend(regs,lay,ps,off)
    assert lay==want,(lay,want); return list(ops),ins,regs,lay
def colorc(o,ins,outs,fix,seed=1):
    return color(o,[],[],outs_pins+list(outs),seed,fix=fix) 
import subprocess
STRIDE=40
def emit(name,body,ins,outs,seed=1,K=1):
    c,mp=color(body,ins,outs,PV,seed)
    a,ai,ao,al=conv([[(x,-r%5) for x in range(5)] for r in range(5)],REST,[((2,),4),((3,),2),((4,),1)])
    # rename outputs to loop inputs
    ca,_=color(a,[],[],PV,seed,liveout=ao,fix={o:c(i) for o,i in zip(ao,ins)})
    b,bi,bo,bl=conv(REST,[[(x,-r%5) for x in range(5)] for r in range(5)],[((2,),1),((3,),3),((4,),4)])
    cb,_=color(b,[],[],[],seed,fix=dict([(i,c(o)) for i,o in zip(bi,ins)]),liveout=bo)
    L=[f'.globl {name}','.p2align 5',f'{name}:','mov eax,1','kmovw k6,eax','mov eax,0x1f','kmovw k5,eax','mov eax,16','kmovw k4,eax','mov eax,4','kmovw k1,eax','mov eax,18','kmovw k2,eax','mov eax,8','kmovw k3,eax',f'lea r8,[rip+T_{name}]']
    for i in range(4): L.append(f'vmovdqu64 zmm{15-i},[r8+{768+gen.STRIDE*cst(tuple((p+i+1)%5 for p in range(5)))}]')
    for r in range(5): L.append(f'vmovdqu64 zmm{ca(ai[r])}{{k5}}{{z}},[rdi+{40*(-r%5)}]')
    L+=asm(a,ca)
    L+=[f'mov edx,{K}','2: mov rcx,-768','.p2align 5','1:']; L+=asm(body,c)+['add rcx,96','jne 1b','dec edx','jne 2b']
    L+=asm(b,cb)
    for r in range(5): L.append(f'vmovdqu64 [rdi+{40*(-r%5)}]{{k5}},zmm{cb(bo[r])}')
    L+=['vzeroupper','ret']
    w=[]
    for v in lfsr(): w+=[v,0,0,0]
    for t in T: w+=list(t)+[0]*(gen.STRIDE//8-5)
    w+=[0]*8
    L+=['.section .rodata','.p2align 6',f'T_{name}: .quad '+','.join(map(hex,w)),'.text']
    return '\n'.join(L)+'\n'
