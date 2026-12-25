"""Prototype: search instruction orders of the straight-line pieces of a function on the CPU it runs on. hs.py name seed secs cpu"""
import sys,random,re,subprocess,os,json,time
CC=os.environ.get('CC','gcc').split(); RUN=os.environ.get('RUN','').split()
name,sd,secs,cpu=sys.argv[1],int(sys.argv[2]),float(sys.argv[3]),sys.argv[4]
A=[l.strip() for l in open(name+'.s')]; A=[l for l in A if l and not l.startswith('//') and not l.startswith('.')]
assert A[0]==name+':'; A=A[1:]
BR=re.compile(r'^\d+:$|cbn?z|b\.|bl |ret|tbn?z|b |subs|cmp|adds|csel')
# pieces of at least 40 instructions between branches and labels
seg=[];i=0
while i<len(A):
    j=i
    while j<len(A) and not BR.match(A[j]): j+=1
    e=j; LOOSE='vg_mlkem' in name   # the proofs of ML-KEM's transforms take any valid order
    while not LOOSE and e>i and re.match(r'(add|sub) x\d+, x\d+, #',A[e-1]): e-=1
    if e-i>=(40 if name.startswith("vg_") else 20): seg.append((i,e))
    i=max(j,i+1)
W=lambda t:16 if t[0]=='q' else 8
def rw(l):
    op,a=l.split(None,1); mem=None; a=a.replace(', lsl #0 ; add x',' x'); a=a.replace('sp','x31')
    m=re.search(r'\[(x\d+)(?:, #(-?\d+))?\]',a)
    if m: mem=(m[1],int(m[2] or 0)); a=a[:m.start()]
    assert '!' not in a and '], #' not in l,l
    ops=[('v' if t[0] in 'qvd' else 'x')+t[1:] for t in re.findall(r'\b([qvdwx]\d+)\b',a)]
    lane=re.match(r'[^,]*\.[sdhb]\[',a)
    if mem:
        ln=16 if a.strip()[0]=='q' else 8
        n=len(ops); rng=(mem[0],mem[1],mem[1]+ln*n)
        if op.startswith('st'): return set(ops)|{mem[0]},set(),('w',)+rng
        assert op in('ldr','ldp'),l
        return {mem[0]},set(ops),('r',)+rng
    r=set(ops[1:]); w={ops[0]}
    if op in('mls','mla','smlal','smlal2','umlal','umlal2','smlsl','smlsl2','movk','uzp','rshrn2','shrn2','sqrdmlah','bsl','bit','bif','sli','sri','tbx','xtn2','sqrshrn2') or lane: r|=w
    return r,w,None
TB=set()
for l in A:
    m=re.match(r'adrp (x\d+)',l)
    if m: TB.add(m[1])
RW=[None if BR.match(l) else rw(l) for l in A]
def dep(a,b):
    ra,wa,ma=RW[a]; rb,wb,mb=RW[b]
    if wa&(rb|wb) or ra&wb: return True
    if ma and mb and 'w' in ma[0]+mb[0] and not (ma[0]==mb[0]=='r'):
        if LOOSE and (ma[1] in TB or mb[1] in TB): return False
        if ma[1]==mb[1]: return ma[2]<mb[3] and mb[2]<ma[3]
        return True
    return False
D={}
for i,j in seg:
    for a in range(i,j):
        for b in range(a+1,j): D[a,b]=dep(a,b)
bad=lambda a,b:D[min(a,b),max(a,b)]
def fix(l):
    l=re.sub(r'^adrp (x\d+), \{(\w+)\}',r'adrp \1, \2',l); return re.sub(r'^add (x\d+), (x\d+), \{(\w+)\}',r'add \1, \2, :lo12:\3',l)
def fn(k,o):
    L=['.p2align 6',f'.globl C{k}',f'C{k}:']; p=0
    for s,(i,j) in enumerate(seg): L+=[fix(l) for l in A[p:i]]+[fix(A[x]) for x in o[s]]; p=j
    return L+[fix(l) for l in A[p:]]
TAB=open('tab_'+name+'.s').read()
def meas(os_):
    n=len(os_)
    open(DIR+'/v.s','w').write('.arch armv8.2-a+sha3\n.text\n'+''.join('\n'.join(fn(k,o))+'\n' for k,o in enumerate(os_))+TAB)
    open(DIR+'/t.c','w').write('typedef void F(void*,void*,void*,void*,void*,void*,void*,void*);'+''.join(f'extern F C{i};' for i in range(n))+'F*const fs[]={'+','.join(f'C{i}' for i in range(n))+'};const int nf=%d;'%n)
    subprocess.check_call(CC+['-DNAME="'+name+'"','-O1','-static','-o',DIR+'/b','h.c',DIR+'/t.c',DIR+'/v.s'])
    return [float(x) for x in subprocess.check_output(RUN+([] if RUN else ['taskset','-c',cpu])+[DIR+'/b'],text=True).split()]
LAT={'mul':4,'mls':4,'sqdmulh':4,'sqrdmulh':4,'smull':4,'smull2':4,'smlal':3,'smlal2':3,'ldr':6,'ldp':6}
def lst(s,r,noise):
    i,j=seg[s]; N=range(i,j); lat=lambda a:LAT.get(A[a].split()[0],2); h={}
    succ={a:[b for b in range(a+1,j) if D[a,b]] for a in N}; pred={b:[a for a in range(i,b) if D[a,b]] for b in N}
    for a in reversed(N): h[a]=lat(a)+max((h[b] for b in succ[a]),default=0)
    h={a:x+r.random()*noise-(a-i)*r.choice((0,.05,.1,.2)) for a,x in h.items()} if noise else h
    done={}; t=0; out=[]; rem=set(N); mulf=0
    while rem:
        rd=sorted((a for a in rem if all(p in done and (done[p]<=t or not RW[p][1]&RW[a][0]) for p in pred[a])),key=lambda a:-h[a]); n=0; mu=0
        for a in rd:
            m='m' in A[a].split()[0] and A[a].split()[0] in LAT
            if m and mu: continue
            mu+=m; done[a]=t+lat(a); rem.discard(a); out.append(a); n+=1
            if n==4: break
        t+=1
    return out
def ok(s,o):
    pos={a:k for k,a in enumerate(o)}; return all(pos[a]<pos[b] for (a,b),d in D.items() if d and seg[s][0]<=a<seg[s][1])
def mut(o,r):
    o=[list(x) for x in o]; ch=False; s=r.randrange(len(o)); q=o[s]; N=len(q)
    for _ in range(r.choice((1,1,2,3,5,8,16))):
        i=r.randrange(N); st=r.choice((-1,1))
        for _ in range(r.choice((1,1,2,3,6,12,25,40))):
            j=i+st
            if not 0<=j<N or bad(q[i],q[j]): break
            q[i],q[j]=q[j],q[i]; i=j; ch=True
    return o if ch else None
if __name__=='__main__':
    DIR=f'w{name}{sd}'; os.makedirs(DIR,exist_ok=True); r=random.Random(sd); base=[list(range(i,j)) for i,j in seg]
    end=time.time()+secs; M=int(os.environ.get('M','24')); L=[[lst(s,r,n) for s in range(len(seg))] for n in [0]+[1,2,4,8,12]*4]
    assert all(ok(s,o[s]) for o in L[:3] for s in range(len(seg)))
    t=meas([base]+L); k=min(range(1,len(t)),key=lambda i:t[i]); print('MB start',name,[b-a for a,b in seg],'now',round(t[0],2),'listed',round(t[1],2),'best listed',round(t[k],2),flush=True)
    ST=[]
    NM=[]
    for x in 'abvwxyzpqrs':
        if not os.path.exists(f'c{x}_{name}.json'): continue
        o=[[a for a in q if i<=a<j] for q,(i,j) in zip(json.load(open(f'c{x}_{name}.json')),seg)]
        for q in o:   # legal under the stricter dependences: an instruction comes as soon as what it depends on has
            out=[];pend=list(q);have=set()
            while pend:
                for a in pend:
                    if all(p in have for p in range(min(q),a) if D[p,a]): break
                pend.remove(a); have.add(a); out.append(a)
            q[:]=out
        ST.append(o); NM.append(x)
    assert all(ok(q,o[q]) for o in ST for q in range(len(seg)))
    CS=[base]+ST+L[k-1:k]; NM=['now']+NM+['list']; z=meas(CS*4); z=[min(z[i::len(CS)]) for i in range(len(CS))]; print('MB cmp',name,*[f'{n} {x:.1f}' for n,x in zip(NM,z)],flush=True)
    if secs==0: sys.exit()
    best=CS[min(range(len(CS)),key=lambda i:z[i])]; keep=best; bt=None; g=a=0
    while time.time()<end:
        C=[best]
        while len(C)<M:
            m=mut(best,r)
            if m: C.append(m)
        t=meas(C); g+=1; ix=sorted(range(1,M),key=lambda i:t[i])[:4]
        P=[C[0]]+[C[i] for i in ix]; u=meas(P+P); n=len(P); i=min(range(1,n),key=lambda i:max(u[i],u[i+n])); v=max(u[i],u[i+n]); w=min(u[0],u[n])
        if v<w*.9995 or (r.random()<.05 and v<w*1.0015):
            best=P[i]; a+=1
            if bt is None or v<bt: bt=v; keep=best
        elif bt and g%25==0 and w>bt*1.008: best=keep
        if g%20==1: print('MB',name,sd,g,a,round(w,2),bt and round(bt,2),flush=True)
    f=meas([base,keep]*3); print('MB end',name,sd,'now',round(min(f[0::2]),1),'best',round(min(f[1::2]),1))
    json.dump(keep,open(f'sn_{name}.json','w'))
