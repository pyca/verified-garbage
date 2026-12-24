from hc import *
import re
FREE=free
def cls(x): return lab.get(x)
def texts(seq,seed):
    c,_=color(seq,ins,outs,PV,seed,tries=20)
    if c is None: return None
    rd=[]; 
    for x in seq:
        rd.append((x,frozenset(c(v) for v in rds(x)),c(x[1])))
    return c,rd
HARD=[None]*3
def fuse(q,how):
    q=list(q); LDm={x[1]:x for x in q if x[0] in('ldc','ldrc')}
    out=[]; gone=set()
    for x in q:
        y=x
        if x[0]=='rolv' and 'm' in how: y=('rolvm',x[1],x[2],LDm[x[3]][2]); gone.add(x[3])
        if x[0]=='xor' and 'b' in how:
            i_=x[3] if x[3] in LDm else x[2]; o_=x[2] if i_==x[3] else x[3]
            y=('xorb',o_,o_,LDm[i_][2]) if False else ('xorb',x[1],o_,LDm[i_][2]); gone.add(i_)
        if y is not x: lab[y]=lab[x]
        out.append(y)
    return [x for x in out if not(x[0] in('ldc','ldrc') and x[1] in gone)]

def val(sq):
    # round boundaries
    lastH=[-1]*3; first=[10**9]*3; lastF=[-1]*3; lastHn=[-1]*3
    for i,(x,_,_) in enumerate(sq):
        if x[0] in('ldc','ldrc'): continue
        q=lab[x]; first[q]=min(first[q],i)
        if x in FREE: lastF[q]=i
        else: lastH[q]=i
    # a round constant is loaded in its own round (constants may cross)
    for i,(x,_,_) in enumerate(sq):
        if x[0]=='ldrc' and not (x[2]==0 or lastH[x[2]-1]<i): return False
    return all(lastH[q]<first[q+1] and lastF[q]<=lastH[q+1] for q in(0,1))
def mut(o):
    o=list(o); ch=False
    for _ in range(r.choice((1,1,2,3,5,8))):
        i=r.randrange(len(o)); st=r.choice((-1,1)); n=r.choice((1,1,2,3,6,12,25))
        for _ in range(n):
            j=i+st
            if not 0<=j<len(o): break
            a,b=o[i],o[j]
            if b[2] in a[1] or a[2] in b[1] or a[2]==b[2]: break
            o[i],o[j]=b,a; i=j; ch=True
    return o if ch and val(o) else None
tmpl={}
def fix(c):
    """prologue and epilogue for a colouring"""
    k=tuple(c(v) for v in list(ins)+PV)
    return k
def full(name,sq,c):
    t=emit2(name,[x for x,_,_ in sq],c); return t
import build
def emit2(name,seq,c):
    old=build.color
    def col(ops_,ins_,outs_,pins,seed,tries=2000,fix={},liveout=()):
        if ops_ is seq: return c,0
        return old(ops_,ins_,outs_,pins,seed,tries,fix,liveout)
    key=tuple(c(v) for v in ins)
    if key not in tmpl:
        build.color=col; tmpl[key]=build.emit('NAME',seq,ins,outs,1,K).split('1:\n')[0],build.emit('NAME',seq,ins,outs,1,K).split('jne 1b')[1]; build.color=old
    h,t=tmpl[key]
    return (h+'1:\n'+'\n'.join(asm(seq,c))+'\nadd rcx,96\njne 1b'+t).replace('NAME',name)
def meas3(cs,c,cpu):
    n=len(cs); T=[full(f'C{i}',q,cc) for i,(q,cc) in enumerate(cs)]
    open(D+'/v.s','w').write('.intel_syntax noprefix\n.text\n'+''.join(T))
    open(D+'/t.c','w').write('#include <stdint.h>\ntypedef void F(uint64_t*);'+''.join(f'extern F C{i};' for i in range(n))+'F*const fs[]={'+','.join(f'C{i}' for i in range(n))+'};const int nf=%d;'%n)
    subprocess.check_call(f'gcc -O0 -o {D}/b hc.o {D}/t.c {D}/v.s -z noexecstack',shell=True)
    return [float(x)/K for x in subprocess.check_output(['taskset','-c',str(cpu),f'./{D}/b'],text=True).split()]
if __name__=='__main__':
    q=pickle.load(open(sys.argv[3],'rb'))[1]; q=q if any(x[0]=='ldc' for x in q) else attach(LD+q)
    q=fuse(q,sys.argv[5]); cpu=int(sys.argv[4]); g=a=0; seed=sd
    c,best=texts(q,seed); cur=None; end=time.time()+secs; T0=2.
    N=150; bestT=None
    while time.time()<end:
        C=[(best,c)]
        while len(C)<N:
            if r.random()<.04:
                t=texts([x for x,_,_ in best],r.randrange(10**6))
                if t: C.append((t[1],t[0]))
            else:
                m=mut(best)
                if m: C.append((m,c))
        t=meas3(C,None,cpu); g+=1; ix=sorted(range(1,N),key=lambda i:t[i])[:5]
        u=meas3([C[0]]+[C[i] for i in ix]+[C[0]]+[C[i] for i in ix],None,cpu)
        i=min(range(1,6),key=lambda i:max(u[i],u[i+6]))
        if max(u[i],u[i+6])<max(u[0],u[6])-.2 or (r.random()<.05 and max(u[i],u[i+6])<max(u[0],u[6])+1):
            best,c=C[ix[i-1]]; a+=1
            v=max(u[i],u[i+6])
            if bestT is None or v<bestT: bestT=v; keep=(best,c); pickle.dump((v,[x for x,_,_ in best],[(x[1],c(x[1])) for x,_,_ in best]+[(v_,c(v_)) for v_ in list(ins)+PV]),open(f'b3_{sd}.pkl','wb'))
        if bestT and g%25==0 and max(u[0],u[6])>bestT+5: best,c=keep
        if g%100==1: print(sd,g,a,round(u[0],1),bestT,round(time.time()-end+secs),flush=True)
