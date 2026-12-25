import subprocess,zlib,base64,sys,os
S=sys.argv[1]; sd=sys.argv[2]; N=sys.argv[3:]; cpus=[1,2,3]
for q in range(0,len(N),3):
    P=[(n,subprocess.Popen(['python3','hs.py',n,sd,S,str(c)],stdout=open('l'+n,'w'),stderr=subprocess.STDOUT)) for n,c in zip(N[q:q+3],cpus)]
    for n,p in P: p.wait()
    for n,_ in P:
        L=[l for l in open('l'+n).read().split('\n') if l]; print('\n'.join(l if l.startswith('MB') else 'MB '+l for l in L[:1]+L[1:-3][::max(1,len(L)//6)]+L[-3:]),flush=True)
        if os.path.exists(f'sn_{n}.json'):
            b=base64.b64encode(zlib.compress(open(f'sn_{n}.json','rb').read(),9)).decode()
            for i in range(0,len(b),3000): print(f'MB D {n} {i//3000} {b[i:i+3000]}')
