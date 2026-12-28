#!/usr/bin/env python3
# P-521 doubling on AArch64: word products in general registers, all else in NEON. Unproven prototype.
import sys
U=1<<58; P=(1<<521)-1
LANE=[1,2,4,5,7,8,0,3,6]           # five vectors: (1,2) (4,5) (7,8) (0,3) (6,6)
XR=['x%d'%i for i in list(range(1,18))+list(range(19,27))]

class At(tuple):
    def __new__(c,r,o): return tuple.__new__(c,(r,o))
    def __add__(a,n): return At(a[0],a[1]+n)
class Seg:
    """One product's scalar code woven with NEON code."""
    def __init__(s,k): s.k=k; s.sc=[]; s.ne=[]; s.nv=0
    # NEON in SSA: (text, dst or None, srcs, tied)
    def v(s,op,*src,imm=None,tied=False,mem=None):
        d=s.nv; s.nv+=1; s.ne.append((op,d,src,imm,tied,mem)); return d
CONST={'m':30,'m8':31,'c57':29,'s6':28,'s1':27}
class K:                       # the layout and the constants
    base={}

def addr(at,reach):
    if isinstance(at,tuple): return at
    # two base registers: x0 and x27 = x0+1024
    for r,b in (('x0',0),('x27',1024)):
        if -reach<=at-b<=reach-(32 if reach>512 else 16): return r,at-b
    raise Exception('reach %d'%at)

def off_right(i): return {1:0,2:8,4:16,5:24,7:32,8:40,0:48,3:56,6:64}[i]
# left factor: tape words t(l), l=-5..5 (2a[l+9] for l<0), and w(l)=t(l-3)+t(l)+t(l+3)
LEFTV=[('t1','t2'),('t4','t5'),('t0','t3'),('t-5','t-4'),('t-2','t-1'),('w4','w5'),('w1','w2'),('w-2','w-1'),('w-5','w-4'),('w0','w-3'),('t-3','w3')]
OFFL={n:16*i+8*j for i,p in enumerate(LEFTV) for j,n in enumerate(p)}
LEFTSZ=176

def off_left(i): return {7:176,8:184,6:192}[i] if i>5 else OFFL['t%d'%i]
def product(s,L,R,out):
    """54 products; L,R,out are offsets."""
    a=XR[:9]; d=XR[9:12]; t=XR[12:17]; c=XR[17:23]; t0,t1=XR[23:25]
    for i,j in ((1,2),(4,5),(7,8),(0,3)):
        r,o=addr(R+off_right(i),512); s.sc.append('ldp %s, %s, [%s, #%d]'%(a[i],a[j],r,o))
    r,o='x0',R+off_right(6); s.sc.append('ldr %s, [%s, #%d]'%(a[6],r,o))
    for k in range(6):
        sh=3*(k%3)-3; n='t' if k<3 else 'w'
        right=[]
        for y in range(3):
            if k<3:
                u,v=a[(3+3*k+y)%9],a[(6+3*k+y)%9]
                s.sc.append('sub %s, %s, %s'%(d[y],u,v)); right.append(d[y])
            else: right.append(a[6-3*(k%3)+y])
        want=[(OFFL['%s%d'%(n,l)],t[l-sh+2]) for l in range(sh-2,sh+3)]
        want.sort(); i=0
        while i<5:
            if i+1<5 and want[i+1][0]==want[i][0]+8:
                r,o=addr(L+want[i][0],512); s.sc.append('ldp %s, %s, [%s, #%d]'%(want[i][1],want[i+1][1],r,o)); i+=2
            else:
                r,o='x0',L+want[i][0]; s.sc.append('ldr %s, [%s, #%d]'%(want[i][1],r,o)); i+=1
        hi='smulh' if k<3 else 'umulh'
        for y in range(3):
            for x in range(3):
                w=t[x-y+2]; lo_,hi_=c[2*x],c[2*x+1]
                if y==0: s.sc+=['mul %s, %s, %s'%(lo_,w,right[y]),'%s %s, %s, %s'%(hi,hi_,w,right[y])]
                else: s.sc+=['mul %s, %s, %s'%(t0,w,right[y]),'%s %s, %s, %s'%(hi,t1,w,right[y]),'adds %s, %s, %s'%(lo_,lo_,t0),'adc %s, %s, %s'%(hi_,hi_,t1)]
        for z,(p,q) in enumerate(((c[2],c[4]),(c[1],c[3]),(c[0],c[5]))):
            r,o=addr(out+48*k+16*z,512); s.sc.append('stp %s, %s, [%s, #%d]'%(p,q,r,o))

def square(s,A,out,off=off_right):
    a=XR[:9]; d=[None]+XR[9:17]; al,ah,t0,t1=XR[17:21]; hold=XR[21:25]
    for i,j in ((1,2),(4,5),(7,8),(0,3)):
        r,o=addr(A+off(i),512); s.sc.append('ldp %s, %s, [%s, #%d]'%(a[i],a[j],r,o))
    r,o='x0',A+off(6); s.sc.append('ldr %s, [%s, #%d]'%(a[6],r,o))
    for i in range(1,9): s.sc.append('add %s, %s, %s'%(d[i],a[i],a[i]))
    # stores: vector 2n = lows of limbs (i,j), 2n+1 = highs of those below; done word by word
    pos={}
    for n in range(5):
        i,j=LANE[2*n],LANE[min(2*n+1,8)]
        pos.setdefault(('l',i),[]).append(32*n); pos.setdefault(('l',j),[]).append(32*n+8)
        pos.setdefault(('h',(i+8)%9),[]).append(32*n+16); pos.setdefault(('h',(j+8)%9),[]).append(32*n+24)
    for k in range(9):
        first=True
        for i in range(9):
            j=(k-i)%9
            if i>j: continue
            x=d[i] if i+j>=9 else a[i]
            y=d[j] if i!=j else a[j]
            if first: s.sc+=['mul %s, %s, %s'%(al,x,y),'umulh %s, %s, %s'%(ah,x,y)]; first=False
            else: s.sc+=['mul %s, %s, %s'%(t0,x,y),'umulh %s, %s, %s'%(t1,x,y),'adds %s, %s, %s'%(al,al,t0),'adc %s, %s, %s'%(ah,ah,t1)]
        for kind,reg in (('l',al),('h',ah)):
            for o in pos[(kind,k)]:
                if o>=136 and o%16==8: continue        # the second lane of the last vector is not used
                r,q='x0',out+o; s.sc.append('str %s, [%s, #%d]'%(reg,r,q))

# ---- NEON
def ld(s,at): return s.v('ld',mem=at)
def st(s,x,at): s.ne.append(('st',None,(x,),None,False,at))
def bin2(op): return lambda s,a,b: s.v(op,a,b)
add=bin2('add'); sub=bin2('sub'); zip1=bin2('zip1'); zip2=bin2('zip2'); ext=bin2('ext'); and_=bin2('and'); ushl=bin2('ushl')
def shl(s,a,n): return s.v('shl',a,imm=n)
def ushr(s,a,n): return s.v('ushr',a,imm=n)
def usra(s,a,b,n): return s.v('usra',a,b,imm=n,tied=True)
class E:                       # an element: five vectors and ranges of limbs in units of 2^58, [lo,hi]
    def __init__(e,v,lo,hi): e.v=v; e.lo=lo; e.hi=hi
def fin_mul(s,at,hi):
    v=[ld(s,at+16*i) for i in range(18)]
    for k in range(0,18,3):
        v[k+1]=usra(s,v[k+1],v[k],6); v[k+2]=ushl(s,v[k+2],'s6')
    inner=[];outer=[]
    for g,(p,q) in enumerate(((0,1),(2,0),(1,2))):
        inner.append(add(s,sub(s,v[3*p+1],v[3*q+1]),v[3*(3+g)+1]))
        outer.append(add(s,sub(s,v[3*p+2],v[3*q+2]),v[3*(3+g)+2]))
    f=add(s,zip1(s,outer[0],outer[1]),ushl(s,zip2(s,outer[2],outer[0]),'s1'))
    return E([inner[0],inner[1],inner[2],f,add(s,outer[2],ext(s,outer[1],outer[1]))],-1.001,hi+2)
def fin_sqr(s,at,hi):
    v=[ld(s,at+16*i) for i in range(10)]
    v[7]=ushl(s,v[7],'s1')
    return E([usra(s,v[2*n+1],v[2*n],6) for n in range(5)],0,hi+1)
BIAS={}
def bias(kj):
    """offset of the multiple j*p, k units a limb"""
    return BIAS.setdefault(kj,K.CONSTS+80*len(BIAS))
def lin(s,terms,fixed=None):
    """sum of c*element, plus a multiple of p that leaves no limb below zero"""
    lo=sum(c*(e.lo if c>0 else e.hi) for c,e in terms); hi=sum(c*(e.hi if c>0 else e.lo) for c,e in terms)
    b=None
    if lo<0:
        k=1
        while k*(1-2**-40)-0.0001<-lo+0.01: k+=1
        assert hi+k<64,(lo,hi,k)
        b=(k,2*k+1); hi+=k                                  # limb 8: j*2^57-k, j=2k+1 -> over k units
        hi+=0.5; lo=0
    out=[]
    for n in range(5):
        acc=ld(s,bias(b)+16*n) if b else None
        for c,e in terms:
            x=e.v[n]; m=abs(c)
            parts=[]
            if m==1: parts=[x]
            elif m==2: parts=[add(s,x,x)]
            elif m==3: parts=[x,add(s,x,x)]
            elif m==4: parts=[shl(s,x,2)]
            elif m==12: parts=[shl(s,x,2),shl(s,x,3)]
            elif m==6: parts=[add(s,x,x),shl(s,x,2)]
            else: raise Exception(m)
            for q in parts:
                if acc is None: assert c>0; acc=q
                else: acc=(add if c>0 else sub)(s,acc,q)
        out.append(acc)
    return E(out,lo,hi)
def carry(s,x):
    assert x.lo>=0 and x.hi<64,(x.lo,x.hi)
    v=x.v
    below=[zip1(s,v[3],v[0]),ext(s,v[3],v[1]),zip1(s,v[4],v[2]),zip2(s,v[2],v[0]),ext(s,v[1],v[1])]
    out=[]
    for n in range(5):
        cut=and_(s,v[n],'m8' if n==2 else 'm')
        if n==3: out.append(add(s,cut,ushl(s,below[n],'c57')))
        else: out.append(usra(s,cut,below[n],58))
    return E(out,0,1.0001)
def open_(s,at,lo,hi): return E([ld(s,at+16*n) for n in range(5)],lo,hi)
def store5(s,x,at):
    for n in range(5): st(s,x.v[n],at+16*n)
def scaled(s,x): return [shl(s,v,3) for v in x.v]
def right(s,x,at,a=None):
    a=a or scaled(s,x)
    for n in range(5): st(s,a[n],at+16*n)
    return a
def unscale(s,at,hi,off=(0,16,32,48,64)): return E([ushr(s,ld(s,at+n),3) for n in off],0,hi)
def left(s,x,at,a=None):
    a=a or scaled(s,x)                      # (1,2)(4,5)(7,8)(0,3)(6,6)
    tw={n:add(s,a[n],a[n]) for n in (1,2,4)}
    w=[add(s,add(s,a[0],a[1]),a[2])]        # (w4,w5) = (1+4+7, 2+5+8)
    for n in (2,1,0): w.append(add(s,w[-1],a[n]))   # (w1,w2) w/ 7,8 twice; (w-2,w-1); (w-5,w-4)
    # w3 = t0+t3+t6 = a0+a3+a6; w0 = t-3+t0+t3 = 2a6+a0+a3; w-3 = t-6+t-3+t0 = 2a3+2a6+a0
    e3=add(s,a[3],ext(s,a[3],a[3]))         # (a0+a3, a3+a0)
    w3=add(s,e3,a[4]); w0=add(s,w3,a[4])    # both lanes
    wm3=add(s,w0,zip1(s,ext(s,a[3],a[3]),a[3]))   # lane 0: + a3
    V={('t1','t2'):a[0],('t4','t5'):a[1],('t0','t3'):a[3],('t-5','t-4'):tw[1],('t-2','t-1'):tw[2],
       ('w4','w5'):w[0],('w1','w2'):w[1],('w-2','w-1'):w[2],('w-5','w-4'):w[3],
       ('w0','w-3'):zip1(s,w0,wm3),('t-3','w3'):zip1(s,tw[4],w3)}
    for i,p in enumerate(LEFTV): st(s,V[p],at+16*i)
    return a

# ---- layout (offsets from x0; scalar places within +-512 of x0 or x0+1024)
o=0
def place(n):
    global o; r=o; o+=n; return r
K.U=K.D=place(80); K.V=K.L=place(208); K.X=place(176); K.G=place(80); K.Z=place(176); K.N=K.NB=place(80)
K.PA=K.PZ=place(288); K.PB=place(288)
assert o<=1536,o
K.v=K.PG=o; o+=80; K.GG=o; o+=80; K.F=o; o+=80; K.CONSTS=o; o+=80*8
def doubling():
    segs=[]
    s=Seg('UV'); segs.append(s); product(s,K.V,K.U,K.PB)
    g=carry(s,fin_sqr(s,K.PG,18)); right(s,g,K.G)
    s=Seg('Xg'); segs.append(s); product(s,K.X,K.G,K.PA)
    l=carry(s,lin(s,[(1,fin_mul(s,K.PB,36)),(-1,open_(s,K.F,-1.001,20)),(1,unscale(s,K.G,1.0001))]))
    a=left(s,l,K.L); st(s,a[2],K.L+176); st(s,a[4],K.L+192)
    s=Seg('LL'); segs.append(s); square(s,K.L,K.PB,off_left)
    store5(s,fin_mul(s,K.PA,18),K.v)
    s=Seg('gg'); segs.append(s); square(s,K.G,K.PA)
    d=carry(s,lin(s,[(1,fin_sqr(s,K.PB,18)),(-1,open_(s,K.v,-1.001,20))])); right(s,d,K.D)
    s=Seg('LD'); segs.append(s); product(s,K.L,K.D,K.PB)
    store5(s,fin_sqr(s,K.PA,18),K.GG)
    x=carry(s,lin(s,[(3,unscale(s,K.D,1.0001)),(1,open_(s,K.v,-1.001,20))])); left(s,x,K.X)
    s=Seg('ZN'); segs.append(s); product(s,K.Z,K.N,K.PA)
    f=fin_mul(s,K.PB,18); store5(s,f,K.F)
    n=carry(s,lin(s,[(2,f),(1,open_(s,K.GG,0,19))])); right(s,n,K.N)
    s=Seg('NN'); segs.append(s); square(s,K.N,K.PG)
    left(s,carry(s,lin(s,[(1,fin_mul(s,K.PA,18))])),K.Z)
    n=unscale(s,K.N,1.0001); d=unscale(s,K.D,1.0001); l=unscale(s,K.L,1.0001,(0,16,176,32,192))
    right(s,lin(s,[(1,d),(1,n)]),K.U)
    left(s,carry(s,lin(s,[(1,d),(1,l),(-1,n)])),K.V)
    return segs
CONS=['m','m8','c57','s6','s1']
def alloc(s,fixed={},free0=None):
    """SSA to registers; pairs of loads and stores are joined"""
    last={}
    for i,(op,d,src,imm,tied,mem) in enumerate(s.ne):
        for q in src:
            if isinstance(q,int): last[q]=i
    free=list(free0 or range(0,27)); reg={}; out=[]; peak=0
    V=lambda q: fixed.get(q,CONST.get(q)) if isinstance(q,str) else reg[q]
    for i,(op,d,src,imm,tied,mem) in enumerate(s.ne):
        t=[V(q) for q in src]
        dying=[q for q in dict.fromkeys(q for q in src if isinstance(q,int)) if last[q]==i]
        if tied:
            if last[src[0]]!=i:
                r=free.pop(0); out.append(('mov v%d.16b, v%d.16b'%(r,t[0]),None)); t[0]=r
            else: dying.remove(src[0])
            reg[d]=t[0]
        for q in dying: free.append(reg[q])
        if d is not None and not tied: 
            if d not in last: raise Exception('dead %s'%op)
            reg[d]=free.pop(0) if free else 1/0
        peak=max(peak,(27 if free0 is None else len(free0))-len(free))
        D=reg.get(d)
        if op=='ld': out.append(('ld',D,mem))
        elif op=='st': out.append(('st',t[0],mem))
        elif op in('add','sub','zip1','zip2','ushl'): out.append(('%s v%d.2d, v%d.2d, v%d.2d'%(op,D,t[0],t[1]),None))
        elif op=='out': out.append(('mov v%d.16b, v%d.16b'%(imm,t[0]),None))
        elif op=='zero': out.append(('movi v%d.2d, #0'%D,None))
        elif op=='and': out.append(('and v%d.16b, v%d.16b, v%d.16b'%(D,t[0],t[1]),None))
        elif op=='ext': out.append(('ext v%d.16b, v%d.16b, v%d.16b, #8'%(D,t[0],t[1]),None))
        elif op in('shl','ushr'): out.append(('%s v%d.2d, v%d.2d, #%d'%(op,D,t[0],imm),None))
        elif op=='usra': out.append(('usra v%d.2d, v%d.2d, #%d'%(D,t[1],imm),None))
        else: raise Exception(op)
    # join
    r=[];i=0
    while i<len(out):
        x=out[i]
        if x[0] in('ld','st'):
            y=out[i+1] if i+1<len(out) else (None,)
            if y[0]==x[0] and y[2]==x[2]+16 and (x[0]=='st' or x[1]!=y[1]):
                try: b,q=addr(x[2],1024); r.append('%sp q%d, q%d, [%s, #%d]'%(x[0],x[1],y[1],b,q)); i+=2; continue
                except Exception: pass
            b,q=x[2] if isinstance(x[2],tuple) else ('x0',x[2])
            r.append('%s q%d, [%s, #%d]'%({'ld':'ldr','st':'str'}[x[0]] if q>=0 else {'ld':'ldur','st':'stur'}[x[0]],x[1],b,q)); i+=1
        else: r.append(x[0]); i+=1
    return r,peak
LAG=(0,1)
def weave(a,b):
    LAG=sys.modules['gen'].LAG if 'gen' in sys.modules else (0,1)
    """b runs while a goes from the fraction LAG[0] to LAG[1]"""
    n,m=len(a),len(b); i=j=0; r=[]; p,q=LAG
    while i<n or j<m:
        if j>=m or (i<n and i<=n*(p+(q-p)*j/m)): r.append(a[i]); i+=1
        else: r.append(b[j]); j+=1
    return r
def text(segs,quiet=False):
    r=[]
    for s in segs:
        ne,peak=alloc(s)
        if not quiet: print('%-4s scalar %d neon %d peak %d'%(s.k,len(s.sc),len(ne),peak),file=sys.stderr)
        h=s.sc[:5]; r+=h+weave(s.sc[5:],ne)
    return r
def biasval(k,j):
    l=[k*U-j]+[k*(U-1)]*7+[j*(U//2)-k]
    assert sum(x<<(58*i) for i,x in enumerate(l))%P==0; return l
VARS={'hyb_dbl':(0,1)}
if __name__=='__main__':
    sys.modules['gen']=sys.modules['__main__']
    segs=doubling(); f=open(sys.argv[1],'w'); f.write('\t.text\n'); names=[]
    for nm,l in VARS.items():
        t=text(segs,nm!='hyb_dbl'); names.append(nm)
        f.write('\t.globl %s\n\t.p2align 6\n%s:\n'%(nm,nm)+''.join('\t'+x+'\n' for x in t)+'\tret\n')
    import madd
    for nm,t in madd.functions().items(): names.append(nm); f.write('\t.globl %s\n\t.p2align 6\n%s:\n'%(nm,nm)+''.join('\t'+x+'\n' for x in t)+'\tret\n')
    f.close()
    h=open(sys.argv[2],'w')
    h.write('\n'.join('#define O_%s %d'%(n,getattr(K,n)) for n in('U','V','X','G','L','D','Z','N','NB','PA','PB','PG','PZ','F','v','GG','CONSTS'))+'\n')
    h.write('static const struct{int at;uint64_t w[10];} bias[]={'+','.join('{%d,{%s}}'%(at,','.join('%dull'%biasval(*kj)[i] for i in LANE+[6])) for kj,at in BIAS.items())+'};\n')
    h.write(''.join('void %s(void);'%n for n in names)+'\n#define EL_ENTRY %d\n#define VARS '%madd.el('entry')+' '.join('H(%s);'%n for n in names if 'leaf' not in n and n!='hyb_fin')+'\n')
    h.write('#define AREA %d\n'%(2304+288*len(madd.EL))); h.close()
