import subprocess,random,sys
P=2**521-1; random.seed(int(sys.argv[1]) if len(sys.argv)>1 else 1)
n=int('1'+'f'*64+'fa51868783bf2f966b7fcc0148f709a5d03bb5c9b8899c47aebb6fb71e91386409',16); assert n.bit_length()==521
G=(0x00c6858e06b70404e9cd9e3ecb662395b4429c648139053fb521f828af606b4d3dbaa14b5e77efe75928fe1dc127a2ffa8de3348b3c1856a429bf97e7e31c2e5bd66,0x011839296a789a3bc0045c8a5fb42c7d1bd998f54449579b446817afbd17273e662c97ee72995ef42640c550b9013fad0761353c7086a272c24088be94769fd16650)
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
ks=[1,2,3,n-1,n-2,2**520]+[random.randrange(1,n) for _ in range(20)]
i=b''.join(k.to_bytes(72,'little')+(2**110).to_bytes(72,'little') for k in ks)
o=subprocess.run(['./h','test'],input=i,capture_output=True)
print(o.returncode,o.stderr[:200])
L=o.stdout.decode().split('\n')[:-1]; m=len(L)//len(ks); ok={}
for j,k in enumerate(ks):
    x,y=mul(k)
    for l in L[j*m:j*m+m]:
        nm,h=l.split(); b=bytes.fromhex(h); X,Y,Z=[int.from_bytes(b[72*q:72*q+72],'little') for q in range(3)]
        ok.setdefault(nm,[]).append(Z%P!=0 and (X-x*Z)%P==0 and (Y-y*Z)%P==0)
for a,b in ok.items(): print(a,sum(b),'/',len(b))
if len(sys.argv)>2: print([k.bit_length() for k in ks],[int(x) for x in list(ok.values())[0]], n.bit_length())
