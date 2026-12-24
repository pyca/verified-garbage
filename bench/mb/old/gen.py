import random,sys
RHO={(0,0):0}; x,y=1,0
for t in range(24): RHO[(x,y)]=(t+1)*(t+2)//2%64; x,y=y,(2*x+3*y)%5
pi=lambda x,y:(y,(2*x+3*y)%5)
ops=[]; n=[0]; T=[]; TI={}
def cst(v):
    v=tuple(v)
    if v not in TI: TI[v]=len(T); T.append(v)
    return TI[v]
def new(): n[0]+=1; return n[0]
def op(k,d,*s): ops.append((k,d)+s); return d
MASK=[(1,(1,2)),(2,(1,4)),(3,(3,))]
MR={(1,4):2,(3,):3,(2,4):4,(3,4):5}
def blend(regs,lay,ps,off):
    regs=[op('blend',new(),MR[ps],regs[r],regs[(r+off)%5]) for r in range(5)]
    return regs,[[lay[(r+(off if p in ps else 0))%5][p] for p in range(5)] for r in range(5)]
def pick(regs,lay,want):
    out=[]
    for n_,w in enumerate(want):
        S=[r for r in range(5) if set(lay[r])&set(w)]
        if len(S)==2 and any(set(lay[S[0]])&set(v) for v in want[n_+1:]): S=S[::-1]
        at={q:8*i+p for i,r in enumerate(S) for p,q in enumerate(lay[r])}
        o=[at[q] for q in w]
        if len(S)==1: out.append(perm(new(),o,regs[S[0]])); continue
        if [v%8 for v in o]==[0,1,2,3,4]:
            ps=tuple(p for p in range(5) if o[p]>=8)
            if ps not in MR: S=S[::-1]; ps=tuple(p for p in range(5) if p not in ps)
            out.append(op('blend',new(),MR[ps],regs[S[0]],regs[S[1]])); continue
        i=op('ldc',new(),cst([2*v|(2*v+1)<<32 for v in o])); t=op('mov',new(),regs[S[0]]); out.append(op('perm2',t,i,regs[S[1]]))
    return out
def moved(lay,ps,off): return [[lay[(r+(off if p in ps else 0))%5][p] for p in range(5)] for r in range(5)]
def regroup(regs,lay,c):
    for (k,ps),off in zip(MASK,(2*c%5,4*c%5,3*c%5)):
        regs=[op('blend',new(),k,regs[r],regs[(r+off)%5]) for r in range(5)]
        lay=[[lay[(r+(off if p in ps else 0))%5][p] for p in range(5)] for r in range(5)]
    return regs,lay
PIN={}
def perm(d,order,r):
    order=tuple(order)
    if order==(0,1,2,3,4): return r
    if order not in PIN: i=op('ldc',new(),cst(order)); return op('perm',d,i,r)
    return op('perm',d,PIN[order],r)
def align(regs,lay,i):
    o=[l[i] for l in lay[0]]
    R=[];L=[]
    for r,l in zip(regs,lay):
        w=sorted(l,key=lambda q:o.index(q[i])); L.append(w); R.append(perm(new(),[l.index(q) for q in w],r))
    return R,L
def rnd(regs,lay,j,step):
    p=op('mov',new(),regs[1]); op('tern',p,regs[2],regs[3],0x96); op('tern',p,regs[4],regs[0],0x96)
    col=[l[0] for l in lay[0]]; assert all([q[0] for q in l]==col for l in lay)
    a=perm(new(),[col.index((x+1)%5) for x in col],p); b=perm(new(),[col.index((x-1)%5) for x in col],p)
    a=op('rol1',new(),a)
    if step==0: regs,lay=blend(regs,lay,(1,4),2)
    R=[]
    for r,l in zip(regs,lay):
        op('tern',r,b,a,0x96); c=op('ldc',new(),cst([RHO[q] for q in l])); R.append(op('rolv',new(),r,c))
    lay=[[pi(*q) for q in l] for l in lay]
    if step==0:
        ps,off=(3,),4   # the last step, in terms of the positions before pi
        w=moved(lay,ps,off)
        o0=[q[1] for q in w[0]]
        w=[sorted(l,key=lambda q:o0.index(q[1])) for l in w]
        R=pick(R,lay,w); lay=w
    else: R,lay=align(R,lay,1)
    o=[ [q for q in l if q[1]==lay[0][0][1]][0][0] for l in lay]  # x at common y
    idx=sorted(range(5),key=lambda i:o[i]); R=[R[i] for i in idx]; lay=[lay[i] for i in idx]
    assert all(lay[(r+1)%5]==[((x+1)%5,y) for x,y in lay[r]] for r in range(5))
    B=R+[op('mov',new(),R[0]),op('mov',new(),R[1])]
    for r in range(5): op('tern',B[r],B[r+1],B[r+2],0xd2)
    return B[:5],lay
def finish(R,lay,j,step):
    if step==2:
        w=REST
        out=pick(R,lay,w); c=op('ldrc',new(),j); out[0]=op('xor',new(),out[0],c); return out,w
    z=[i for i,l in enumerate(lay) if (0,0) in l][0]; R=R[z:]+R[:z]; lay=lay[z:]+lay[:z]
    k=lay[0].index((0,0)); order=[lay[0][(k+i)%5][0] for i in range(5)]
    if step==2: order=[0,1,2,3,4]
    out=[];L=[]
    for r,l in zip(R,lay):
        w=sorted(l,key=lambda q:order.index(q[0])); L.append(w); out.append(perm(new(),[l.index(q) for q in w],r))
    c=op('ldrc',new(),j); out[0]=op('xor',new(),out[0],c)
    return out,L

REST=moved([[(x,(x-r)%5) for x in range(5)] for r in range(5)],(1,2),1)

def rw(x):
    k,d,*s=x
    if k in('tern','perm2'): return {d,s[0],s[1]}
    if k=='blend': return set(s[1:])
    if k in('ldc','ldrc'): return set()
    if k in('rol1','mov','rolvm','xorb'): return {s[0]}
    if k=='permi': return {d,s[0],s[1]}
    return set(s)
def ren(x,d,a):
    f=lambda v:a if v==d else v
    k=x[0]
    if k=='tern': return (k,f(x[1]),f(x[2]),f(x[3]),x[4])
    if k=='blend': return (k,f(x[1]),x[2],f(x[3]),f(x[4]))
    if k in('ldc','ldrc'): return (k,f(x[1]),x[2])
    if k in('rolvm','xorb'): return (k,f(x[1]),f(x[2]),x[3])
    return (k,)+tuple(map(f,x[1:]))
def coalesce(ops,live):
    """drop copies of values that are not read again"""
    ops=list(ops); i=0
    while i<len(ops):
        o=ops[i]
        if o[0]=='mov':
            d,a=o[1],o[2]
            if a not in live and not any(a in rw(p) for p in ops[i+1:]):
                ops=ops[:i]+[ren(p,d,a) for p in ops[i+1:]]
                live[:]=[a if v==d else v for v in live]; continue
        i+=1
    return ops
