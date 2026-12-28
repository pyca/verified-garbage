import subprocess,random,sys,re
sys.path.insert(0,'.'); import gen
P=gen.P; inv=lambda x:pow(x,-1,P); O={m[1]:int(m[2]) for m in re.finditer(r'#define O_(\w+) (\d+)',open('/tmp/dbl.h').read())}
Gx=0xc6858e06b70404e9cd9e3ecb662395b4429c648139053fb521f828af606b4d3dbaa14b5e77efe75928fe1dc127a2ffa8de3348b3c1856a429bf97e7e31c2e5bd66
Gy=0x11839296a789a3bc0045c8a5fb42c7d1bd998f54449579b446817afbd17273e662c97ee72995ef42640c550b9013fad0761353c7086a272c24088be94769fd16650
def dbl(p):
    x,y=p; l=(3*x*x-3)*inv(2*y)%P; X=(l*l-2*x)%P; return X,(l*(x-X)-y)%P
lim=lambda v:[v>>(58*i)&(2**58-1) for i in range(9)]
out=[]
def words(at,m):
    for o,w in m.items(): out.append('%d %x'%(at+o,w%2**64))
R=lambda v:{gen.off_right(i):8*x for i,x in enumerate(lim(v))}
def T(v):
    a=lim(v); t={l:8*(a[l] if l>=0 else 2*a[l+9]) for l in range(-8,9)}
    m={gen.OFFL['t%d'%l]:t[l] for l in range(-5,6)}; m.update({gen.OFFL['w%d'%l]:t[l-3]+t[l]+t[l+3] for l in range(-5,6)})
    m.update({176:8*a[7],184:8*a[8],192:8*a[6]}); return m
z=random.getrandbits(520); x,y=Gx,Gy
X=3*x*z*z%P; N=2*y*z**3%P; A=z*z%P
z0=z;N0=N;g=N*N%P; U=(x*z*z+A)%P; V=3*(x*z*z-A)%P; F=g; U0=U;V0=V
words(O['U'],R(U)); words(O['V'],T(V)); words(O['X'],{k:q for k,q in T(X).items() if k<176}); words(O['N'],R(N))
def sqp(v):   # pending square: value v as limbs: low words <<6
    m={}; a=lim(v)
    for n in range(5):
        i,j=gen.LANE[2*n],gen.LANE[min(2*n+1,8)]; m[32*n]=a[i]<<6; m[32*n+8]=a[j]<<6
        m[32*n+16]=m[32*n+24]=0
    return m
words(O['PG'],sqp(g))
def mulp(v):
    a=lim(v); m={i:0 for i in range(0,288,8)}
    for k in range(3):
        b=144+48*k; m[b]=a[3*k+1]<<6; m[b+8]=a[3*k+2]<<6; m[b+32]=a[3*k]<<6
    return m
words(O['Z'],{k:q for k,q in T(z).items() if k<176}); f=lim(F); words(O['F'],{8*n:f[gen.LANE[min(n,8)]] for n in range(10)})
n=int(sys.argv[1])
qx,qy=Gx,Gy
for _ in range(3): qx,qy=dbl((qx,qy))
E=int(re.search(r'#define EL_ENTRY (\d+)',open('/tmp/dbl.h').read())[1])
words(E,{8*i:a for i,a in enumerate(lim(qx))}); words(E+144,{8*i:a for i,a in enumerate(lim(qy))})
r=subprocess.run(['qemu-aarch64','/tmp/t.bin',str(n)]+sys.argv[2:],input='\n'.join(out),text=True,capture_output=True).stdout.split()
r=[int(x,16) for x in r]
g64=lambda at:r[at//8]
rd=lambda at,off:sum((g64(at+off(i))>>3)<<(58*i) for i in range(9))%P
X=rd(O['X'],lambda i:gen.off_left(i)) if 0 else None
def rdT(at): return sum((g64(at+gen.OFFL['t%d'%i])>>3)<<(58*i) for i in range(6))+((g64(at+gen.OFFL['t-3'])>>4)<<(58*6))+((g64(at+gen.OFFL['t-2'])>>4)<<(58*7))+((g64(at+gen.OFFL['t-1'])>>4)<<(58*8))
X=rdT(O['X'])%P; N=rd(O['N'],gen.off_right); U=rd(O['U'],gen.off_right); V=rdT(O['V'])%P
def sg(x): return x-2**64 if x>>63 else x
def fm(at):
    c=[0]*9
    q=[[(g64(at+48*k+8*i)) for i in range(6)] for k in range(6)]
    blk=[]
    for b in q:
        lo=[b[4],b[0],b[1]]; hi=[b[2],b[3],b[5]]; blk.append([l+(sg(h)<<64) for l,h in zip(lo,hi)])
    tot=0
    for gg,(p,qq) in enumerate(((0,1),(2,0),(1,2))):
        for i in range(3): tot+=(blk[p][i]-blk[qq][i]+0)*2**(58*(3*gg+i))
    for gg in range(3):
        for i in range(3):
            b=q[3+gg]; lo=[b[4],b[0],b[1]][i]; hi=[b[2],b[3],b[5]][i]; tot+=(lo+(hi<<64))*2**(58*(3*gg+i))
    return tot*inv(64)%P
z=rdT(O['Z'])%P
p=(Gx,Gy)
for _ in range(n): p=dbl(p)
if len(sys.argv)>2:
    if n&1: p=(p[0],P-p[1])
    l=(p[1]-qy)*inv(p[0]-qx)%P; x3=(l*l-p[0]-qx)%P; p=(x3,(l*(qx-x3)-qy)%P)
    if len(sys.argv)>3: p=dbl(dbl(dbl(p)))
got=(X*inv(3*z*z)%P, N*inv(2*z**3)%P)
print(got[0]==p[0], got[1] in (p[1],P-p[1]), 'neg' if got[1]!=p[1] else '')
if n==1 and len(sys.argv)<3 and got[0]!=p[0]:
    X0=3*x*z0*z0%P
    L=(U0*V0-F+g)%P; v=X0*g%P; D=(L*L-v)%P; X1=(3*D+v)%P; G=g*g%P; Fn=L*D%P; Zn=z0*N0%P; Nn=(2*Fn+G)%P; Un=(D+Nn)%P; Vn=(D+L-Nn)%P
    print('formula',X1*inv(3*Zn*Zn)%P==p[0], Nn*inv(2*Zn**3)%P in(p[1],P-p[1]))
    e5=lambda at:sum(sg(g64(at+8*i))*2**(58*gen.LANE[i]) for i in range(9))%P
    print('g',rd(O['G'],gen.off_right)==g,'v',0,'D',rd(O['D'],gen.off_right)==Un,'X',X==X1,'F',e5(O['F'])==Fn,'N',N==Nn,'Z',z==Zn,'V',V==Vn,'U',U==Un)
    print('fm',fm(O['PA'])==Zn, fm(O['PA'])*inv(Zn)%P, fm(O['PA'])*inv(z)%P)
    print([hex(q) for q in lim(Zn)]); print([hex(g64(O['Z']+gen.OFFL['t%d'%i])>>3) for i in range(6)])
