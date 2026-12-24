from sched import *
import sys,time,os,pickle,subprocess
sd=int(sys.argv[1]); secs=float(sys.argv[2]); r=random.Random(sd); K=4
D=f'h{sd}'; os.makedirs(D,exist_ok=True)
def attach(o):
    L={x[1]:x for x in o if x[0] in('ldc','ldrc') }; out=[]
    for x in o:
        if x[0] in('ldc','ldrc'): continue
        for v in x[1:]:
            if v in L and x[0]!='blend': out.append(L.pop(v))
        out.append(x)
    return out
def strip(o): return [x for x in o if x[0] not in('ldc','ldrc')]
LD=[x for x in body if x[0] in('ldc','ldrc')]
def meas(cands):
    T=[emit(f'C{i}',attach(LD+c),ins,outs,1,K) for i,c in enumerate(cands)]
    open(D+'/v.s','w').write('.intel_syntax noprefix\n.text\n'+''.join(T))
    n=len(cands)
    open(D+'/t.c','w').write('#include <stdint.h>\ntypedef void F(uint64_t*);'+''.join(f'extern F C{i};' for i in range(n))+'F*const fs[]={'+','.join(f'C{i}' for i in range(n))+'};const int nf=%d;'%n)
    subprocess.check_call(f'gcc -O1 -o {D}/b hc.o {D}/t.c {D}/v.s -z noexecstack',shell=True)
    return [float(x) for x in subprocess.check_output([f'./{D}/b'],text=True).split()]
from gen import rw as rds
LDV={x[1] for x in LD}
# hard labels: the ops of round r that must come before those of round r+1
SB=strip(body); lab={}; r_=0
for i,x in enumerate(SB):
    lab[x]=r_
    if x[0]=='xor': r_+=1
seen=-1; free=set()
for r_ in range(3):
    xs=[x for x in SB if lab[x]==r_]; c=max(i for i,x in enumerate(xs) if x[0]=='tern' and x[4]==0xd2)
    ix=[x for x in xs if x[0]=='xor'][0]; dep={ix[2]}
    for x in reversed(xs[c+1:]):
        if x is ix: continue
        if x[1] in dep: dep|=rds(x)
        else: free.add(x)
def indep(a,b):
    ra=rds(a)-LDV; rb=rds(b)-LDV
    return a[1] not in rb and b[1] not in ra and a[1]!=b[1]
def valid(o):
    for r_ in range(2):
        if max(i for i,x in enumerate(o) if lab[x]==r_ and x not in free)>min(i for i,x in enumerate(o) if lab[x]==r_+1): return False
        if max([i for i,x in enumerate(o) if lab[x]==r_ and x in free]+[0])>max(i for i,x in enumerate(o) if lab[x]==r_+1 and x not in free): return False
    return True
def mutate(o):
    o=list(o)
    for _ in range(r.randint(1,6)):
        i=r.randrange(len(o)); st=r.choice((-1,1)); n=r.randint(1,12)
        for _ in range(n):
            j=i+st
            if not 0<=j<len(o) or not indep(o[i],o[j]): break
            o[i],o[j]=o[j],o[i]; i=j
    return o
def ok(o):
    if not valid(o): return False
    c,mp=color(attach(LD+o),ins,outs,PV,1); return c is not None
if __name__=='__main__':
    import sched
    f=f'best{sd}.pkl'; best=strip(body)
    if len(sys.argv)>3: best=pickle.load(open(sys.argv[3],'rb'))[1]
    else:
        # the best of list schedules first
        P=[best]
        while len(P)<40:
            o=[]
            for q in range(3):
                pass
            o,_=sched.sched(best,r,r.choice((0,.5,1,2,3))); o=strip(o)
            # stable by round
            fr=set(free); o=[x for q in range(3) for x in o if lab[x]==q]
            if ok(o): P.append(o)
            else: P.append(best)
        t=meas(P); i=min(range(40),key=lambda i:t[i]); best=P[i]; print('seed',i,t[0]/K,t[i]/K)
    end=time.time()+secs; g=a=0; ref=strip(body)
    while time.time()<end:
        c=[ref,best]+[m for m in (mutate(best) for _ in range(22)) if ok(m)]
        t=meas(c); i=min(range(1,len(t)),key=lambda i:t[i]); g+=1
        if i!=1 and t[i]<t[1]-2:
            u=meas([best,c[i],best,c[i]])
            if max(u[1],u[3])<min(u[0],u[2]): best=c[i]; a+=1
        if g%40==1: print(sd,g,a,t[0]/K,t[1]/K,flush=True)
    pickle.dump((0,best),open(f,'wb')); print('end',sd,g,a,t[0]/K,t[1]/K)
