import subprocess,random,sys
P=2**384-2**128-2**96+2**32-1
n=0xffffffffffffffffffffffffffffffffffffffffffffffffc7634d81f4372ddf581a0db248b0a77aecec196accc52973
G=(0xaa87ca22be8b05378eb1c71ef320ad746e1d3b628ba79b9859f741e082542a385502f25dbf55296c3a545e3872760ab7,0x3617de4a96262c6f5d9e98bf9292dc29f8f41dbd289a147ce9da3113b5f0b8c00a60b1ce1d7e819d7a431d7c90ea0e5f)
def add(p,q):
    if p is None: return q
    if q is None: return p
    if p[0]==q[0]:
        if (p[1]+q[1])%P==0: return None
        l=(3*p[0]**2-3)*pow(2*p[1],-1,P)
    else: l=(q[1]-p[1])*pow(q[0]-p[0],-1,P)
    x=(l*l-p[0]-q[0])%P; return (x,(l*(p[0]-x)-p[1])%P)
def mul(k):
    r=None;q=G
    while k:
        if k&1: r=add(r,q)
        q=add(q,q);k>>=1
    return r
if __name__=='__main__':
    random.seed(1); N=int(sys.argv[1]) if len(sys.argv)>1 else 20
    ks=[1,2,3,n-1,n-2,2**383]+[random.randrange(1,n) for _ in range(N)]
    i=b''.join(k.to_bytes(48,'little') for k in ks)
    o=subprocess.run(['./h','test'],input=i,capture_output=True)
    if o.returncode: print('exit',o.returncode,o.stderr[:200])
    L=o.stdout.decode().split('\n')[:-1]; m=len(L)//len(ks); ok={}
    for j,k in enumerate(ks):
        x,y=mul(k)
        for l in L[j*m:j*m+m]:
            nm,h=l.split(); b=bytes.fromhex(h); X,Y,Z=[int.from_bytes(b[48*q:48*q+48],'little') for q in range(3)]
            ok.setdefault(nm,[]).append(Z%P!=0 and (X-x*Z)%P==0 and (Y-y*Z)%P==0)
    for a,b in ok.items(): print(a,sum(b),'/',len(b))
