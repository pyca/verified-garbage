"""order search of the present loop: so.py seed secs start cpu"""
import sys,random,time,os,pickle,subprocess
from try_ import *
import try_
from gen import rw as rds
import gen
gen.STRIDE=40
K=4
raw,ins,outs=loop(); PV=['P1','P2','P3','P4']; L0=list(try_.LABEL)
labn={}
outs=list(outs)
# labels follow the operations through the coalescing
import gen as _g
def coal(ops,labs,live):
    ops=list(ops);labs=list(labs);i=0
    while i<len(ops):
        o=ops[i]
        if o[0]=='mov' and o[2] not in live and not any(o[2] in rds(p) for p in ops[i+1:]):
            d,a=o[1],o[2]; ops=ops[:i]+[ren(p,d,a) for p in ops[i+1:]]; labs.pop(i); live[:]=[a if v==d else v for v in live]; continue
        i+=1
    return ops,labs
body,LB=coal(raw,L0,outs)
body=[x+(('#',i),) for i,x in enumerate(body)]   # unique
strip=lambda x:x[:-1]
R=lambda x:rds(x[:-1])
LDV={x[1] for x in body if x[0] in('ldc','ldrc')}
lab={x:q for x,q in zip(body,LB)}
hard=set()
for q in range(6):
    xs=[x for x in body if lab[x]==q and x[0] not in('ldc','ldrc')]
    need=set()
    seen_after=set()
    # by position: walk backwards from the chi and iota operations
    chi=[x for x in xs if (x[0]=='tern' and x[4] in(0xd2,0x9a,0xc6))]
    iota=None
    rc={x[1] for x in body if x[0]=='ldrc'}
    for x in xs:
        if x[0]=='xor' and (x[2] in rc or x[3] in rc): iota=x
    S=set(chi)|{iota}; dep=set()
    for x in reversed(xs):
        if x in S or x[1] in dep: S.add(x); dep|=R(x)
    hard|=S
FREE={x for x in body if x not in hard and x[0] not in('ldc','ldrc')}
def val(o):
    N=6; first=[10**9]*N; lastF=[-1]*N; lastH=[-1]*N
    for i,x in enumerate(o):
        if x[0] in('ldc','ldrc'): continue
        q=lab[x]; first[q]=min(first[q],i)
        if x in FREE: lastF[q]=i
        else: lastH[q]=i
    for i,x in enumerate(o):
        if x[0]=='ldrc' and x[2] and i<lastH[x[2]-1]: return False
    return all(lastH[q]<first[q+1] and lastF[q]<=lastH[q+1] for q in range(N-1))
def texts(o,seed):
    c,mp=color([strip(x) for x in o],ins,outs,PV,seed,tries=20)
    return None if c is None else [(x,frozenset(c(v) for v in R(x)),c(x[1])) for x in o],c
from build0 import lfsr
W=[]
for v in lfsr(): W+=[v,0,0,0]
for t in T: W+=list(t)
W+=[0]*8
use=[0,7,8,1]
def full(name,sq,c):
    L=[f'.globl {name}','.p2align 5',f'{name}:','mov eax,0x1f','kmovw k1,eax','lea r8,[rip+TT]']
    for i,k in enumerate(use): L.append(f'vmovdqu64 zmm{15-i},[r8+{768+40*k}]')
    for y,v in enumerate(ins): L.append(f'vmovdqu64 zmm{c(v)}{{k1}}{{z}},[rdi+{40*y}]')
    L+=[f'mov edx,{K}','2: mov rcx,-768','.p2align 5','1:']+asm([strip(x) for x,_,_ in sq],c)+['add rcx,192','jne 1b','dec edx','jne 2b']
    for y,v in enumerate(ins): L.append(f'vmovdqu64 [rdi+{40*y}]{{k1}},zmm{c(v)}')
    return '\n'.join(L+['vzeroupper','ret'])+'\n'
def meas(cs,D,cpu):
    n=len(cs)
    open(D+'/v.s','w').write('.intel_syntax noprefix\n.text\n'+''.join(full(f'C{i}',q,c) for i,(q,c) in enumerate(cs))+'.section .rodata\n.p2align 6\nTT: .quad '+','.join(map(hex,W))+'\n')
    open(D+'/t.c','w').write('#include <stdint.h>\ntypedef void F(uint64_t*);'+''.join(f'extern F C{i};' for i in range(n))+'F*const fs[]={'+','.join(f'C{i}' for i in range(n))+'};const int nf=%d;'%n)
    subprocess.check_call(f'gcc -O0 -o {D}/b hc.o {D}/t.c {D}/v.s -z noexecstack',shell=True)
    return [float(x)/K for x in subprocess.check_output(['taskset','-c',str(cpu),f'./{D}/b'],text=True).split()]
def mut(o,r):
    o=list(o); ch=False
    for _ in range(r.choice((1,1,2,3,5,8))):
        i=r.randrange(len(o)); st=r.choice((-1,1)); n=r.choice((1,1,2,3,6,12,25))
        for _ in range(n):
            j=i+st
            if not 0<=j<len(o): break
            a,b=o[i],o[j]
            if b[2] in a[1] or a[2] in b[1] or a[2]==b[2]: break
            o[i],o[j]=b,a; i=j; ch=True
    return o if ch and val([x for x,_,_ in o]) else None
if __name__=='__main__':
    sd=int(sys.argv[1]); secs=float(sys.argv[2]); cpu=int(sys.argv[4]); r=random.Random(sd); D=f'w{sd}'; os.makedirs(D,exist_ok=True)
    o=body; P0=None
    if sys.argv[3]!='-': P0=pickle.load(open(sys.argv[3],'rb')); o=P0[1]
    assert val(o),'order'
    SN=[]
    best,c=texts(o,sd if sys.argv[3]!='-' else 0)
    if P0:
        cm0=dict(P0[2]); c=lambda v:cm0[v]; best=[(x,frozenset(c(v) for v in R(x)),c(x[1])) for x in o]
    end=time.time()+secs; g=a=0; bt=None; N=110
    while time.time()<end:
        C=[(best,c)]
        while len(C)<N:
            if r.random()<.04:
                t,cc=texts([x for x,_,_ in best],r.randrange(10**6))or(None,None)
                if t: C.append((t,cc))
            else:
                m=mut(best,r)
                if m: C.append((m,c))
        t=meas(C,D,cpu); g+=1; ix=sorted(range(1,N),key=lambda i:t[i])[:5]
        u=meas([C[0]]+[C[i] for i in ix]+[C[0]]+[C[i] for i in ix],D,cpu)
        i=min(range(1,6),key=lambda i:max(u[i],u[i+6]))
        if max(u[i],u[i+6])<max(u[0],u[6])-.2 or (r.random()<.05 and max(u[i],u[i+6])<max(u[0],u[6])+1):
            best,c=C[ix[i-1]]; a+=1; v=max(u[i],u[i+6])
            if bt is None or v<bt: bt=v; keep=(best,c); SN.append((v,[x for x,_,_ in best],[(x[1],c(x[1])) for x,_,_ in best]+[(v_,c(v_)) for v_ in list(ins)+PV])); pickle.dump((v,[x for x,_,_ in best],[(x[1],c(x[1])) for x,_,_ in best]+[(v_,c(v_)) for v_ in list(ins)+PV]),open(f'o_{sd}.pkl','wb'))
        if bt and g%25==0 and max(u[0],u[6])>bt+5: best,c=keep
        if g%50==1: print(sd,g,a,round(u[0],1),bt,round(time.time()-end+secs),flush=True)
    pickle.dump(SN,open(f'sn_{sd}.pkl','wb'))
