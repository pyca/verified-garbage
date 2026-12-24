# scalar Keccak-f[1600] with andn/rorx, in place with period two: SSA of two rounds, list schedules, timed search
import random,re,subprocess,sys,time,json,os
ROT=[0,1,62,28,27,36,44,6,55,20,3,10,43,25,39,41,45,15,21,8,18,2,61,56,14]
RC=[0x1,0x8082,0x800000000000808A,0x8000000080008000,0x808B,0x80000001,0x8000000080008081,0x8000000000008009,0x8A,0x88,0x80008009,0x8000000A,0x8000808B,0x800000000000008B,0x8000000000008089,0x8000000000008003,0x8000000000008002,0x8000000000000080,0x800A,0x800000008000000A,0x8000000080008081,0x8000000000008080,0x80000001,0x8000000080008008]
SR=[[None]*5 for _ in range(5)]
plane={}
for x in range(5):
    for y in range(5):
        l=x+5*y; p=(2*x+3*y)%5; SR[p][y]=l; plane[l]=p
loc0={l:l for l in range(25)}
loc1={}
for y in range(5):
    for x in range(5):
        l=x+5*y; r=plane[l]
        loc1[l]=[s for s in SR[y] if s//5==r][0]
assert sorted(loc1.values())==list(range(25))
def m(p): return f'[rdi+{8*p}]'
# ops: (kind,dst,srcs,mem,imm) ; kinds: ld, xorm (d=s^[m]), xor, andn, ror, st, xorc
def build(rowreg=4,acc_reg=()):
    ops=[];n=[0]
    def v():
        n[0]+=1; return n[0]
    def o(k,srcs,mem=None,imm=None,d=True):
        r=v() if d else None; ops.append((k,r,tuple(srcs),mem,imm)); return r
    C=[0,-1,-2,-3,-4]
    cin=C[:]
    for rnd,(li,lo) in enumerate(((loc0,loc1),(loc1,loc0))):
        R=[o('ror',[C[(x+1)%5]],imm=63) for x in range(5)]
        D=[o('xor',[R[x],C[(x+4)%5]]) for x in range(5)]
        rows=[None]*25
        for y in range(5):
            b=[]
            for x in range(5):
                l=SR[y][x]; t=o('xorm',[D[l%5]],mem=m(li[l]))
                if ROT[l]: t=o('ror',[t],imm=64-ROT[l])
                b.append(t)
            for x in range(5):
                a=o('andn',[b[(x+1)%5],b[(x+2)%5]]); a=o('xor',[a,b[x]])
                if x==y==0: a=o('xorm',[a],mem=f'[rsi+r14+{192+8*rnd}]')
                o('st',[a],mem=m(lo[x+5*y]),d=False); rows[x+5*y]=a
        nc=[]
        order=[4,0,1,2,3]
        for x in range(5):
            c=rows[x+5*rowreg]
            for y in range(5):
                if y!=rowreg: c=o('xorm',[c],mem=m(lo[x+5*y]))
            nc.append(c)
        C=nc
    return ops,cin,C
REGS=['rax','rbx','rcx','rdx','r8','r9','r10','r11','r12','r13','r15']
INIT=['rax','rbx','rcx','rdx','r8']
class Prob:
    def __init__(s,**k):
        s.ops,s.cin,s.cout=build(**k); n=len(s.ops); s.n=n
        df={}; s.P=[set() for _ in range(n)]; lastst={}; lastld={}
        for i,(k_,d,src,mem,imm) in enumerate(s.ops):
            for x in src:
                if x in df: s.P[i].add(df[x])
            if mem and mem[1]=='r' and mem[1:4]=='rdi':
                if k_=='st':
                    s.P[i]|=set(lastld.get(mem,[])); 
                    if mem in lastst: s.P[i].add(lastst[mem])
                    lastst[mem]=i; lastld[mem]=[]
                else:
                    if mem in lastst: s.P[i].add(lastst[mem])
                    lastld.setdefault(mem,[]).append(i)
            if d is not None: df[d]=i
        s.S=[[] for _ in range(n)]
        for i in range(n):
            for j in s.P[i]: s.S[j].append(i)
        s.uses={}
        for i,o in enumerate(s.ops):
            for x in o[2]: s.uses.setdefault(x,[]).append(i)
        for c in s.cout: s.uses.setdefault(c,[]).append(n)
        L={'ld':4,'xorm':5,'xor':1,'andn':1,'ror':1,'st':1}
        s.lat=[L[o[0]] if o[0]!='st' else 4 for o in s.ops]
        s.cp=[0]*n
        for i in reversed(range(n)): s.cp[i]=s.lat[i]+max([s.cp[j] for j in s.S[i]],default=0)
    def legal(s,order):
        pos=[0]*s.n
        for i,x in enumerate(order): pos[x]=i
        return all(pos[j]<pos[i] for i in range(s.n) for j in s.P[i])
    def alloc(s,order):
        left={x:len(u) for x,u in s.uses.items()}
        reg=dict(zip(s.cin,INIT)); free=[r for r in REGS if r not in INIT]; out=[]
        for i in order:
            k,d,src,mem,imm=s.ops[i]
            dead=[]
            for x in set(src):
                left[x]-=src.count(x)
                if left[x]==0: dead.append(x)
            r=[reg[x] for x in src]
            if k=='st': out.append(f'mov {mem}, {r[0]}')
            else:
                if k in('xor','xorm'):
                    # two operand: reuse a dying source
                    cand=[x for x in src if x in dead]
                    if cand:
                        a=cand[0]; ra=reg[a]; other=[x for x in src if x!=a]
                        out.append(f'xor {ra}, '+(mem if mem else reg[other[0]])); reg[d]=ra; dead.remove(a)
                    else:
                        if not free: return None
                        q=free.pop(0); out.append(f'mov {q}, {r[0]}'); out.append(f'xor {q}, '+(mem if mem else r[1])); reg[d]=q
                else:
                    for x in dead: free.insert(0,reg[x])
                    dead=[]
                    if not free: return None
                    q=free.pop(0); reg[d]=q
                    out.append(f'rorx {q}, {r[0]}, {imm}' if k=='ror' else f'andn {q}, {r[0]}, {r[1]}')
            for x in dead: free.insert(0,reg[x])
        # fix up
        want=dict(zip(s.cout,INIT)); mv=[(reg[c],w) for c,w in want.items() if reg[c]!=w]
        while mv:
            srcs={a for a,_ in mv}
            t=[p for p in mv if p[1] not in srcs]
            if t: out.append(f'mov {t[0][1]}, {t[0][0]}'); mv.remove(t[0])
            else:
                a,w=mv[0]; f=[r for r in REGS if r not in {x for p in mv for x in p} and r not in INIT][0]
                out.append(f'mov {f}, {a}'); mv[0]=(f,w)
        return out
    def listsched(s,rnd):
        n=s.n; np=[len(p) for p in s.P]; ready=[i for i in range(n) if not np[i]]; order=[]; t=[0]*n
        left={x:len(u) for x,u in s.uses.items()}; live=len(INIT)
        wf=rnd.choice([0,1,3,6]); wi=rnd.choice([0.02,0.05,0.1,0.2,0.4]); wn=rnd.random()*3; ww=rnd.choice([0,0.5,1,2]); width=rnd.choice([3.5,4,4.5,5])
        while ready:
            c=[]
            for i in ready:
                k,d,src,_,_=s.ops[i]
                fr=sum(1 for x in set(src) if left[x]==src.count(x)); need=(d is not None)-fr
                if live+need>len(REGS): continue
                est=max([t[j]+s.lat[j] for j in s.P[i]],default=0); now=len(order)/width
                c.append((-wi*i+0.05*s.cp[i]+wf*-need-ww*max(0,est-now)+wn*rnd.random(),i,est))
            if not c: return None
            _,i,est=max(c); ready.remove(i); t[i]=max(est,len(order)/width); order.append(i)
            k,d,src,_,_=s.ops[i]
            for x in set(src):
                left[x]-=src.count(x)
                if left[x]==0: live-=1
            if d is not None: live+=1
            for j in s.S[i]:
                np[j]-=1
                if np[j]==0: ready.append(j)
        return order
def function(name,body):
    sv=[('rbx',392),('r12',408),('r13',416),('r14',424),('r15',432)]
    o=[f'.globl {name}','.p2align 6',f'{name}:']+[f'mov [rsi+{q}], {r}' for r,q in sv]+['movq xmm0, rsi','lea rsi, [rip+ks_rc]','mov r14, -192']
    for x in range(5):
        o.append(f'mov {INIT[x]}, [rdi+{8*x}]')
        for y in range(1,5): o.append(f'xor {INIT[x]}, [rdi+{8*(x+5*y)}]')
    o+=['.p2align 6',f'20:']+body+['add r14, 16','jne 20b','movq rsi, xmm0']+[f'mov {r}, [rsi+{q}]' for r,q in sv]+['ret']
    return '\n'.join(o)+'\n'
TAB='.section .rodata\n.p2align 8\n.zero 64\nks_rc:\n'+'\n'.join('.quad '+hex(r) for r in RC)+'\n.section .note.GNU-stack,"",@progbits\n'
MAIN=r'''
#include <stdint.h>
#include <stdio.h>
#include <x86intrin.h>
void k_new(uint64_t*,uint64_t*); _Alignas(64) uint64_t T[32],scr[128];
int main(){uint64_t b=~0ull;for(int r=0;r<1500;r++){_mm_lfence();uint64_t t=__rdtsc();for(int k=0;k<6;k++)k_new(T,scr);_mm_lfence();t=__rdtsc()-t;if(t<b)b=t;}printf("%.1f\n",b/6.0);}
'''
def ev(p,order,tag):
    b=p.alloc(order)
    if b is None: return None
    open(tag+'.s','w').write('.intel_syntax noprefix\n.text\n'+function('k_new',b)+TAB)
    subprocess.check_call(['gcc',tag+'_m.o',tag+'.s','-o',tag])
    return min(float(subprocess.check_output(['./'+tag])) for _ in range(2)),len(b)
def search(seed,T,start=None):
    rnd=random.Random(seed); tag=f's{seed}'
    open(tag+'_m.c','w').write(MAIN); subprocess.check_call(['gcc','-O2','-c',tag+'_m.c','-o',tag+'_m.o'])
    t0=time.time(); probs=[Prob(rowreg=r) for r in (4,0,2)]; pool=[]
    if start:
        for r,o in start: pool.append((ev(probs[r],o,tag)[0],r,o))
    while time.time()-t0<T*0.3 or len(pool)<3:
        r=rnd.randrange(3); o=probs[r].listsched(rnd)
        if not o: continue
        e=ev(probs[r],o,tag)
        if e: pool.append((e[0],r,o))
    pool.sort(key=lambda z:z[0]); print(seed,'pool',len(pool),[z[0] for z in pool[:4]],flush=True)
    best=pool[0]; cur=best; k=0; last=0
    while time.time()-t0<T:
        p=probs[cur[1]]; o=cur[2][:]
        for _ in range(rnd.randint(1,4)):
            i=rnd.randrange(p.n); x=o.pop(i); lo=i
            while lo>0 and o[lo-1] not in p.P[x]: lo-=1
            hi=i
            while hi<p.n-1 and x not in p.P[o[hi]]: hi+=1
            o.insert(rnd.randint(max(lo,i-30),min(hi,i+30)),x)
        e=ev(p,o,tag); k+=1
        if e is None: continue
        if e[0]<cur[0]+rnd.expovariate(1.0):
            cur=(e[0],p is probs[0] and 0 or cur[1],o)
            if e[0]<best[0]: best=cur
    print('KS',seed,k,'cur',cur[0],'pool',pool[0][0],'best',best[0],flush=True)
    print('KSO',seed,best[0],best[1],json.dumps(best[2],separators=(',',':')),flush=True)
    return best
if __name__=='__main__':
    os.chdir(sys.argv[3] if len(sys.argv)>3 else '.')
    search(int(sys.argv[1]),float(sys.argv[2]))
