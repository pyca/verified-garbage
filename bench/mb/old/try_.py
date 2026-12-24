import random,sys,subprocess
from gen import *
import gen
for k in range(1,5): PIN[tuple((p+k)%5 for p in range(5))]='P%d'%k
NP=16
def color(ops,ins,outs,pins,seed,tries=2000,fix={},liveout=()):
    """loop body: ins[i] live in, outs[i] must share the colour of ins[i]; pins live throughout"""
    rnd=random.Random(seed)
    par={}
    def f(v):
        while v in par: v=par[v]
        return v
    for a,b in zip(ins,outs):
        if f(a)!=f(b): par[f(b)]=f(a)
    def uses(o):
        k,d,*s=o
        if k in('tern','perm2'): return [d,s[0],s[1]]
        if k=='blend': return s[1:]
        if k in('ldc','ldrc'): return []
        if k in('rolvm','xorb'): return [s[0]]
        if k=='permi': return [d,s[0],s[1]]
        if k=='rolv': return s
        return s
    live={f(o) for o in outs}|set(pins)|set(liveout); inter={}
    def add(a,b):
        if a!=b: inter.setdefault(a,set()).add(b); inter.setdefault(b,set()).add(a)
    mp=0
    for o in reversed(ops):
        d=f(o[1])
        for v in live: add(d,v)
        live.discard(d); live|={f(u) for u in uses(o)}
        mp=max(mp,len(live))
    if not ins:
        for a in live:
            for b in live: add(a,b)
    vs=[v for v in inter]
    fixed={p:15-i for i,p in enumerate(pins)}; fixed.update({f(v):x for v,x in fix.items()})
    for t in range(tries):
        c=dict(fixed); left=set(vs)-set(c); ok=True
        while left:
            v=min(left,key=lambda v:(NP-len({c[w] for w in inter[v] if w in c}),-len(inter[v]),rnd.random()))
            used={c[w] for w in inter[v] if w in c}
            fr=[i for i in range(NP) if i not in used]
            if not fr: ok=False;break
            c[v]=rnd.choice(fr[:3]); left.discard(v)
        if ok: return (lambda v:c[f(v)]),mp
    return None,mp
import re as _re
def loop():
    """the present six rounds in SSA form"""
    ops.clear(); s=open('old.lean').read()
    w=[int(x,16) for x in _re.findall(r'0x([0-9a-f]{16})',s[s.index('def tbl'):s.index('/-- Round 0')])][96:]
    nc=(len(w)-3)//5; T.clear(); TI.clear()
    for k in range(nc): cst2(tuple(w[5*k:5*k+5]))
    cur={i:new() for i in (2,4,1,3,0)}; ins=[cur[i] for i in (2,4,1,3,0)]
    pin={15:'P1',14:'P3',13:'P4',12:'P2'}
    pin={15:0,14:7,13:8,12:1}; nm={}
    for r_,k in pin.items(): nm[r_]='P%d'%(16-r_); 
    cur.update(nm); LABEL.clear()
    for q in range(6):
        b=s[s.index(f'def round{q} '):]; b=b[b.index('['):b.index(']')+1]
        for t in _re.findall(r'\.(\w+) ([0-9x a-f]+)',b):
            k=t[0]; a=[int(x,0) for x in t[1].split()]
            if k=='perm': x=('perm',new(),cur[a[1]],cur[a[2]])
            elif k=='rolv': x=('rolv',new(),cur[a[1]],cur[a[2]])
            elif k=='rol1': x=('rol1',new(),cur[a[1]])
            elif k=='xor': x=('xor',new(),cur[a[1]],cur[a[2]])
            elif k=='mov': x=('mov',new(),cur[a[1]])
            elif k=='tern': x=('tern',cur[a[0]],cur[a[1]],cur[a[2]],a[3])
            elif k=='ldc': x=('ldc',new(),a[1])
            elif k=='ldrc': x=('ldrc',new(),a[1])
            cur[a[0]]=x[1]; ops.append(x); LABEL.append(q)
    return list(ops),ins,[cur[i] for i in (2,4,1,3,0)]
LABEL=[]
def cst2(v):
    T.append(v); TI.setdefault(v,len(T)-1)
def conv(rows_in):
    ops.clear()
    regs=[new() for _ in range(5)]; ins=list(regs)
    if rows_in:
        lay=[[(x,(-r)%5) for x in range(5)] for r in range(5)]
        regs,lay=regroup(regs,lay,1); assert lay==[[(x,(x-r)%5) for x in range(5)] for r in range(5)] or 1
        if lay!=[[(x,(x-r)%5) for x in range(5)] for r in range(5)]: print('in',lay)
        return list(ops),ins,regs
    lay=[[(x,(x-r)%5) for x in range(5)] for r in range(5)]
    regs,lay=regroup(regs,lay,1); 
    return list(ops),ins,regs,lay
def asm(ops,c):
    o=[]
    z=lambda v:'zmm%d'%c(v)
    for op_ in ops:
        k,d,*s=op_
        if k=='mov': o.append(f'vmovdqa64 {z(d)},{z(s[0])}')
        elif k=='tern': o.append(f'vpternlogq {z(d)},{z(s[0])},{z(s[1])},{s[2]}')
        elif k=='perm2': o.append(f'vpermt2d {z(d)},{z(s[0])},{z(s[1])}')
        elif k=='perm': o.append(f'vpermq {z(d)},{z(s[0])},{z(s[1])}')
        elif k=='rol1': o.append(f'vprolq {z(d)},{z(s[0])},1')
        elif k=='ldc': o.append(f'vmovdqu64 {z(d)},[r8+{768+gen.STRIDE*s[0]}]')
        elif k=='ldrc': o.append(f'vmovdqu ymm{c(d)},[r8+rcx+{768+32*s[0]}]')
        elif k=='rolvm': o.append(f'vprolvq {z(d)},{z(s[0])},[r8+{768+gen.STRIDE*s[1]}]')
        elif k=='xorb': o.append(f'vpxorq {z(d)},{z(s[0])},QWORD PTR [r8+rcx+{768+32*s[1]}]{{1to8}}'.replace(',z','{k6},z',1))
        elif k=='permi': o.append(f'vpermi2q {z(d)},{z(s[0])},{z(s[1])}')
        elif k=='rolv': o.append(f'vprolvq {z(d)},{z(s[0])},{z(s[1])}')
        elif k=='xor': o.append(f'vpxorq {z(d)},{z(s[0])},{z(s[1])}')
        elif k=='blend': o.append(f'vpblendmq {z(d)}{{k{s[0]}}},{z(s[1])},{z(s[2])}')
    return o
