from build import *
import random
LAT=dict(mov=0,tern=1,perm=3,perm2=3,rol1=1,ldc=5,ldrc=5,rolv=1,xor=1,blend=1)
PORT=dict(mov=(),tern=(0,5),perm=(5,),perm2=(5,),rol1=(0,),ldc=(2,3),ldrc=(2,3),rolv=(0,),xor=(0,5),blend=(0,5))
def deps(ops):
    """predecessors (index,latency) with anti deps for in-place tern"""
    last={}; readers={}; P=[[] for _ in ops]
    for i,o in enumerate(ops):
        k,d,*s=o
        rd=[d,s[0],s[1]] if k in('tern','perm2') else s[1:] if k=='blend' else [] if k in('ldc','ldrc') else s
        for v in rd:
            if v in last: P[i].append((last[v],LAT[ops[last[v]][0]]))
        if k in('tern','perm2') or d in readers:
            for r in readers.get(d,[]): 
                if r!=i:P[i].append((r,0))
        for v in rd: readers.setdefault(v,[]).append(i)
        last[d]=i; readers[d]=[] 
    return P
def sched(ops,rnd=None,noise=0,start=None):
    P=deps(ops); n=len(ops); S=[[] for _ in ops]
    for i,p in enumerate(P):
        for q,l in p: S[q].append((i,l))
    # tail: latency to loop end including next iteration's critical path approximated by out-latency
    h=[0]*n
    for i in reversed(range(n)):
        h[i]=max([h[j]+max(l,0) for j,l in S[i]]+[LAT[ops[i][0]] if ops[i][0] in('ldc','ldrc') else 0])
        if noise: h[i]+=rnd.random()*noise
    done={}; busy={}; out=[]; left=set(range(n)); t=0
    order=[]
    while left:
        rdy=[i for i in left if all(q in done and done[q]+l<=t for q,l in P[i])]
        rdy.sort(key=lambda i:-h[i])
        used=set()
        for i in rdy:
            pr=PORT[ops[i][0]]
            if ops[i][0] in('ldc','ldrc','mov'): done[i]=t; order.append((t,len(order),i)); left.discard(i); continue
            fr=[p for p in pr if p not in used]
            if fr: used.add(fr[0]); done[i]=t; order.append((t,len(order),i)); left.discard(i)
        t+=1
    o=[ops[i] for _,_,i in order]; L={x[1]:x for x in o if x[0] in('ldc','ldrc')}; out=[]
    for x in o:
        if x[0] in('ldc','ldrc'): continue
        for v in x[1:]:
            if v in L and x[0]!='blend' : out.append(L.pop(v))
        out.append(x)
    return out,t
if __name__=='__main__':
    from run import go
    V=[('N0',emit('N0',body,ins,outs,1)),('N0_3',emit('N0_3',body,ins,outs,1,3))]
    r=random.Random(1)
    for k in range(1,5):
        o,t=sched(body,r,0 if k==1 else 1)
        c,mp=color(o,ins,outs,PV,1)
        print(k,t,mp,c is not None,end='; ')
        if c: V.append((f'S{k}',emit(f'S{k}',o,ins,outs,1))); V.append((f'S{k}_3',emit(f'S{k}_3',o,ins,outs,1,3)))
    go(V)
