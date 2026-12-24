"""Order search of a loop body on ARM64: ar.py target seed secs cpu [start.json]"""
import sys,random,re,subprocess,os,json,time
tgt,sd,secs,cpu=sys.argv[1],int(sys.argv[2]),float(sys.argv[3]),sys.argv[4]
START=sys.argv[5] if len(sys.argv)>5 else None
CC=os.environ.get('CC','gcc').split(); RUN=os.environ.get('RUN','').split()
def code(f):
    L=[l.strip() for l in open(f'{f}.s')]; return [l for l in L if l and not l.startswith('//')]
def rw(l):
    op,a=l.split(None,1); a=[x.strip() for x in re.split(r',(?![^\[]*\])',a)]; rs=[]
    m=None
    for x in a:
        if x.startswith('['):
            b,*o=re.split(r',\s*#',x.strip('[]')); m=(b,int(o[0]) if o else 0); rs.append(b)
        else:
            t=re.match(r'([qvd]|[xw])(\d+)',x); rs.append(None if not t else ('v' if t[1] in 'qvd' else 'x')+t[2])
    if op=='str':
        return {r for r in rs if r}|{('p',)} if 0 else {r for r in rs if r},{('m',)+m}
    if op=='ldr':
        s=[('m',)+m]+([('m',m[0],m[1]+8)] if rs[0][0]=='v' else [])
        return {r for r in rs[1:] if r}|set(s),{rs[0]}
    return {r for r in rs[1:] if r},{rs[0]}
def fix(l,f):
    if l.startswith('adrp'): return l.replace('{VG_KECCAK_RC_PAIRS}','RC2').replace('{VG_KECCAK_RC}','RC')
    m=re.match(r'add (x\d+), (x\d+), \{VG_KECCAK_RC(_PAIRS)?\}',l)
    if m: return f'add {m[1]}, {m[2]}, :lo12:RC{'2' if m[3] else ''}'
    return l.replace('{vg_keccak_f1600_lanes}','LANES')
F={'x3':'vg_keccak_f1600_x3_sha3','x2':'vg_keccak_f1600_x2_sha3','x1':'vg_keccak_f1600_lanes'}[tgt]
A=code(F)
if tgt!='x1':
    i=A.index('20:')+1; j=next(k for k,l in enumerate(A) if l.startswith('cbnz'))-(4 if tgt=='x3' else 2)
    PRE,body,POST=A[1:i],A[i:j],A[j:]; CHUNK=None
    if tgt=='x2': assert A[j].startswith('add x16'),A[j]
    else: assert A[j]=='ldr x16, [x30, #32]',A[j]
else:
    i=next(k for k,l in enumerate(A) if l.startswith('dup v28'))+1; j=next(k for k,l in enumerate(A) if l.startswith('umov x30'))
    X=A[i:j]; n=len(X)//12; assert n*12==len(X); CHUNK=[X[k*n:(k+1)*n] for k in range(12)]; PRE,POST=A[1:i],A[j:]; body=CHUNK[0]
    norm=lambda l:re.sub(r'ldr x16, \[x16, #\d+\]','RC',l)
    assert all([norm(a) for a in c]==[norm(a) for a in body] for c in CHUNK)
    PERM=code('vg_keccak_f1600')[1:]
RW=[rw(l) for l in body]; N=len(body)
if tgt=='x1':   # the table is only read
    RW=[({x for x in r if not(isinstance(x,tuple) and x[1]=='x16')},w) for r,w in RW]
SEG=(lambda i:sum(i>=k for k in (106,109,215))) if os.environ.get('BAR') else (lambda i:0)
def dep(a,b): return SEG(a)!=SEG(b) or bool(RW[a][1]&(RW[b][0]|RW[b][1]) or RW[a][0]&RW[b][1])
D=[[dep(a,b) for b in range(N)] for a in range(N)]
def fn(k,o):
    if CHUNK: B=[c[i] for c in CHUNK for i in o]
    else: B=[body[i] for i in o]
    L=['.p2align 6',f'.globl C{k}',f'C{k}:']
    if tgt=='x1': return L+[l.replace('LANES',f'L{k}') for l in (fix(l,F) for l in PERM)]+['.p2align 6',f'L{k}:']+[fix(l,F) for l in PRE+B+POST]
    return L+[fix(l,F) for l in PRE+B+POST]
exec(open('rc.py').read())
TAB='.section .rodata\n.p2align 6\nRC: .quad '+','.join(map(hex,RCS))+'\nRC2: .quad '+','.join(f'{hex(v)},{hex(v)}' for v in RCS)+'\n'
def meas(os_,rounds=None):
    n=len(os_)
    open(DIR+'/v.s','w').write('.arch armv8.2-a+sha3\n.text\n'+''.join('\n'.join(fn(k,o))+'\n' for k,o in enumerate(os_))+TAB)
    open(DIR+'/t.c','w').write('#include <stdint.h>\ntypedef void F(uint64_t*,uint64_t*,uint64_t*);'+''.join(f'extern F C{i};' for i in range(n))+'F*const fs[]={'+','.join(f'C{i}' for i in range(n))+'};const int nf=%d;const int kind=%s;'%(n,tgt[1]))
    subprocess.check_call(CC+['-O1','-static','-o',DIR+'/b','ah.c',DIR+'/t.c',DIR+'/v.s'])
    return [float(x) for x in subprocess.check_output(RUN+([] if RUN else ['taskset','-c',cpu])+[DIR+'/b'],text=True).split()]
def mut(o,r):
    o=list(o); ch=False
    for _ in range(r.choice((1,1,2,3,5,8))):
        i=r.randrange(N); st=r.choice((-1,1))
        for _ in range(r.choice((1,1,2,3,6,12,25,40))):
            j=i+st
            if not 0<=j<N or D[min(o[i],o[j])][max(o[i],o[j])]: break
            o[i],o[j]=o[j],o[i]; i=j; ch=True
    return o if ch else None
if __name__=='__main__':
    DIR=f'w{tgt}{sd}'; os.makedirs(DIR,exist_ok=True); r=random.Random(sd)
    best=json.load(open(START)) if START else list(range(N)); best=sorted(best,key=SEG); end=time.time()+secs; bt=None; SN=[]; g=a=0; M=int(os.environ.get('M','70')); keep=best
    first=None
    while time.time()<end:
        C=[best]
        while len(C)<M:
            m=mut(best,r)
            if m: C.append(m)
        t=meas(C); g+=1; ix=sorted(range(1,M),key=lambda i:t[i])[:5]
        u=meas([C[0]]+[C[i] for i in ix]+[C[0]]+[C[i] for i in ix]); i=min(range(1,6),key=lambda i:max(u[i],u[i+6])); v=max(u[i],u[i+6]); w=min(u[0],u[6])
        if first is None: first=w; print('MB start',tgt,sd,N,round(first,2),flush=True)
        if v<w*.9995 or (r.random()<.05 and v<w*1.0015):
            best=C[ix[i-1]]; a+=1
            if bt is None or v<bt: bt=v; keep=best; SN.append((round(v,2),best))
        elif bt and g%25==0 and w>bt*1.008: best=keep
        if g%25==1: print('MB',tgt,sd,g,a,round(w,2),bt and round(bt,2),round(time.time()-end+secs),flush=True)
    f=meas([list(range(N)),keep]*3); print('MB end',tgt,sd,'start',f[0::2],'best',f[1::2],'n',len(SN))
    json.dump(SN,open(f'sn_{tgt}_{sd}.json','w'))
