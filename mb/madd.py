# The mixed addition on the doubling's state, by a function that multiplies and finishes the product before.
import gen
from gen import *
K_=gen.K
AD=dict(L='x23',O='x24',I='x25',T='x26')     # left factor, out, in, to
def leafscalar(sc):
    a=['x%d'%i for i in range(1,10)]; t=['x%d'%i for i in range(10,15)]; c=['x15','x16','x17','x19','x20','x21']; t0,t1='x22','x27'
    for i,j in ((1,2),(4,5),(7,8),(0,3)): sc.append('ldp %s, %s, [x22, #%d]'%(a[i],a[j],off_right(i)))
    sc.append('ldr %s, [x22, #64]'%a[6])
    for k in (3,4,5,0,1,2):
        if k==0:
            for i in range(3):                      # X0,X1,X2 -> X1-X2, X2-X0, X0-X1
                x,y,z=a[i],a[3+i],a[6+i]
                sc+=['sub %s, %s, %s'%(t0,x,y),'sub %s, %s, %s'%(x,z,x),'sub %s, %s, %s'%(y,y,z),'mov %s, %s'%(z,t0)]
        # now a[0..2]=X2-X0 (B), a[3..5]=X1-X2 (A), a[6..8]=X0-X1 (C)
        sh=3*(k%3)-3; n='t' if k<3 else 'w'
        right=[a[6-3*(k%3)+y] for y in range(3)] if k>=3 else [a[{0:3,1:0,2:6}[k]+y] for y in range(3)]
        want=sorted((OFFL['%s%d'%(n,l)],t[l-sh+2]) for l in range(sh-2,sh+3)); i=0
        while i<5:
            if i<4 and want[i+1][0]==want[i][0]+8: sc.append('ldp %s, %s, [x23, #%d]'%(want[i][1],want[i+1][1],want[i][0])); i+=2
            else: sc.append('ldr %s, [x23, #%d]'%(want[i][1],want[i][0])); i+=1
        hi='smulh' if k<3 else 'umulh'
        for y in range(3):
            for x in range(3):
                w=t[x-y+2]; l_,h_=c[2*x],c[2*x+1]
                if y==0: sc+=['mul %s, %s, %s'%(l_,w,right[y]),'%s %s, %s, %s'%(hi,h_,w,right[y])]
                else: sc+=['mul %s, %s, %s'%(t0,w,right[y]),'%s %s, %s, %s'%(hi,t1,w,right[y]),'adds %s, %s, %s'%(l_,l_,t0),'adc %s, %s, %s'%(h_,h_,t1)]
        for z,(p,q) in enumerate(((c[2],c[4]),(c[1],c[3]),(c[0],c[5]))): sc.append('stp %s, %s, [x24, #%d]'%(p,q,48*k+16*z))
def finglue(s):
    """v0-v4: what is added; v26: the shift; from x25 to x26: left form with 7,8 and 6, then right form"""
    x=fin_mul(s,At('x25',0),20)
    y=E([add(s,'a%d'%n,ushl(s,x.v[n],'sh')) for n in range(5)],0,60)
    c=carry(s,y); a=left(s,c,At('x26',0)); st(s,a[2],At('x26',176)); st(s,a[4],At('x26',192)); right(s,c,At('x26',208),a)
import re
EL={}                                  # elements of 288 bytes behind the constants
def el(n):
    if n not in EL: EL[n]=2304+288*len(EL)
    return EL[n]
def rd8(s,at,form):
    """five vectors, times 8, of an element: r at its right form, l at its left form"""
    if form=='r': return [ld(s,at+16*n) for n in range(5)]
    a=[ld(s,at+OFFL['t1']),ld(s,at+OFFL['t4']),ushr(s,ld(s,at+OFFL['t-2']),1),ld(s,at+OFFL['t0'])]
    x=ushr(s,ld(s,at+OFFL['t-3']),1)
    return a+[zip1(s,x,x)]
class Code:
    def __init__(c): c.r=[]; c.n=0; c.prev=None; c.buf=0
    def glue(c,f):
        s=Seg(''); f(s); r,_=alloc(s,{},range(5,26)); c.r+=r
    def ptr(c,r,at): c.r.append('add %s, x0, #%d'%(r,at) if at<4096 else 'mov %s, #%d\n\tadd %s, x0, %s'%(r,at,r,r))
    def addend(c,terms,shift,dst):
        def f(s):
            t=[(k,E(g(s),0,h)) for k,h,g in terms]
            x=lin(s,t+[(1<<shift,E(None,-1.001,21))])if 0 else None
            # like lin, with the product's range, but without its vectors
            lo=-1.001*(1<<shift); hi=20.01*(1<<shift)
            for k,h,g in terms: lo+=min(0,k*h); hi+=max(0,k*h)
            k=1
            while k-0.001<-lo+0.01: k+=1
            assert hi+k+.6<64,(hi,k)
            b=(k,2*k+1); out=[]
            for n in range(5):
                acc=ld(s,bias(b)+16*n)
                for k_,e in t:
                    y=e.v[n]; m=abs(k_); bit=0
                    while m:
                        if m&1: acc=(add if k_>0 else sub)(s,acc,shl(s,y,bit) if bit else y)
                        m>>=1; bit+=1
                out.append(acc)
            for n in range(5): s.ne.append(('out',None,(out[n],),n,False,None))
        c.glue(f)
        c.r.append('movi v26.16b, #0' if shift==0 else 'dup v26.2d, x%d'%0 if 0 else 'ushr v26.2d, v27.2d, #0' if 0 else {1:'dup v26.2d, v27.d[0]'}.get(shift,'dup v26.2d, v27.d[0]\n\tshl v26.2d, v26.2d, #%d'%(shift-1)))
        c.ptr('x26',dst)
    def mul(c,L,R,fin=None):
        """start L*R, and finish the product before: (to, shift, terms)"""
        if fin: c.addend(fin[2],fin[1],fin[0])
        else: c.addend([],0,el('junk'))
        out,inn=(K.PA,K.PB) if c.buf==0 else (K.PB,K.PA); c.buf^=1
        c.ptr('x23',L); c.ptr('x22',R); c.ptr('x24',out); c.ptr('x25',inn); c.r+=['bl hyb_leaf','add x27, x0, #1024']
    def fin(c,fin):
        c.addend(fin[2],fin[1],fin[0]); c.ptr('x25',K.PB if c.buf==0 else K.PA); c.r+=['bl hyb_fin','add x27, x0, #1024']
def triple(at,form,to):
    def f(s):
        for n,x in enumerate(rd8(s,at,form)): st(s,add(s,x,add(s,x,x)),to+16*n)
    return f
R=lambda n:el(n)+208
un=lambda n:(lambda s:[ushr(s,x,3) for x in rd8(s,R(n),'r')])     # an element's limbs
unl=lambda at:(lambda s:[ushr(s,x,3) for x in rd8(s,at,'l')])
unr=lambda at:(lambda s:[ushr(s,x,3) for x in rd8(s,at,'r')])
def entry(c,slot,to):
    """nine words in a row to the right form"""
    a=['x%d'%i for i in range(1,10)]
    c.ptr('x26',slot); c.ptr('x25',to)
    c.r+=['ldp %s, %s, [x26, #%d]'%(a[i],a[i+1],8*i) for i in (0,2,4,6)]+['ldr x9, [x26, #64]']+['lsl %s, %s, #3'%(x,x) for x in a]
    c.r+=['stp %s, %s, [x25, #%d]'%(a[i],a[j],off_right(i)) for i,j in((1,2),(4,5),(7,8),(0,3))]+['stp %s, %s, [x25, #64]'%(a[6],a[6])]
SX,SY=el('entry'),el('entry')+144
def addition():
    c=Code(); g=c.glue
    entry(c,SX,el('x')+208); entry(c,SY,el('y')+208)
    g(triple(K.Z,'l',el('Z3')))
    c.mul(K.Z,el('Z3'))                                                             # a3 = 3 Z^2
    c.fin((el('a3'),0,[]))
    c.mul(el('a3'),R('x'))                                                          # 3 x Z^2
    c.mul(el('a3'),el('Z3'),(el('h'),0,[(-1,1.0001,unl(K.X))]))                     # b9; h
    g(triple(R('h'),'r',el('h3')))
    c.mul(el('h'),el('h3'),(el('b9'),0,[]))                                         # c3 = 3 h^2
    c.mul(el('b9'),R('y'),(el('c3'),0,[]))                                          # s9 = 9 y Z^3
    c.mul(K.X,R('c3'),(el('R'),1,[(-9,1.0001,unr(K.N))]))                           # w3; R
    c.mul(el('h'),el('Z3'),(el('w3'),0,[]))                                         # 3 Z h
    c.mul(el('h'),R('c3'),(el('Z'),1,[]))                                           # e12/4; Z = 6 Z h
    c.mul(el('R'),R('R'),(el('e'),2-2,[]))                                          # R^2; e = e12/4
    c.mul(el('e'),K.N,(el('Xs'),0,[(-4,1.0001,un('e')),(-8,1.0001,un('w3'))]))      # N e
    def T(s):
        x=carry(s,lin(s,[(4,E(un('w3')(s),0,1.0001)),(-1,E(un('Xs')(s),0,1.0001))])); right(s,x,el('T'))
    g(T)
    c.mul(el('R'),el('T'),(el('q'),0,[]))                                           # q = N e
    # N = 2 R T - 18*4 q: 72 is too large at once, so q4 = 4 q first
    def q4(s): right(s,carry(s,lin(s,[(4,E(un('q')(s),0,1.0001))])),el('q4'))
    g(q4)
    c.mul(el('Z'),R('Z'),(el('N'),1,[(-18,1.0001,unr(el('q4')))]))                   # A; N
    c.mul(el('N'),R('N'),(el('A'),0,[]))                                            # g
    def st8(s):
        A=E(un('A')(s),0,1.0001); X=E(un('Xs')(s),0,1.0001)
        right(s,lin(s,[(1,X),(1,A)]),K.U)
        left(s,carry(s,lin(s,[(3,X),(-3,A)])),K.V)
        left(s,carry(s,lin(s,[(3,X)])),K.X)
        for n in range(5): st(s,ld(s,R('N')+16*n),K.N+16*n)
        for o in range(0,176,16): st(s,ld(s,el('Z')+o),K.Z+o)
    g(st8)
    c.fin((el('g'),0,[]))
    def pend(s):                                                                    # g as a square that is not finished, and F = g
        z=s.v('zero')
        for n,x in enumerate(rd8(s,R('g'),'r')):
            st(s,shl(s,x,3),K.PG+32*n); st(s,z,K.PG+32*n+16); st(s,ushr(s,x,3),K.F+16*n)
    g(pend)
    return c.r
def functions():
    s=Seg('leaf'); leafscalar(s.sc); finglue(s)
    fx={'a%d'%n:n for n in range(5)}; fx['sh']=26
    ne,peak=alloc(s,fx,range(5,26))
    s2=Seg('fin'); finglue(s2); nf,_=alloc(s2,fx,range(5,26))
    a=addition()
    print('leaf %d (scalar %d neon %d peak %d) fin %d addition %d; elements to %d'%(len(s.sc)+len(ne),len(s.sc),len(ne),peak,len(nf),len(a),2304+288*len(EL)),file=sys.stderr)
    out={}
    for nm,l in {'':(0,1),'8':(0,.8),'6':(0,.6),'5':(0,.5),'4':(0,.4),'3':(0,.3)}.items():
        gen.LAG=l; out['hyb_leaf'+nm]=s.sc[:5]+weave(s.sc[5:],ne)
        out['hyb_add'+nm]=['str x30, [x0, #%d]'%(el('entry')+80)]+[x.replace('hyb_leaf','hyb_leaf'+nm) for x in a]+['ldr x30, [x0, #%d]'%(el('entry')+80)]
    gen.LAG=(0,1); out['hyb_fin']=nf
    return out
