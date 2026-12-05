import subprocess,os,re,bisect,collections,sys
d=os.path.join(os.path.dirname(os.path.abspath(__file__)),'prof')
env={k:v for k,v in os.environ.items() if k!='CARGO_TARGET_DIR'}
subprocess.run(['cargo','build','--release'],cwd=d,check=True,env=env)
b=d+'/target/release/prof'
sy=[]
for l in subprocess.run(['nm',b],capture_output=True,text=True).stdout.splitlines():
    f=l.split()
    if len(f)==3 and f[1] in 'tT' and not f[2].startswith('$'): sy.append((int(f[0],16),f[2]))
sy.sort(); ad=[a for a,_ in sy]
def nm(s):
    m=re.findall(r'(?<=\d)vg_\w+',s)
    if m:
        s=m[0]
        k=re.search(r'\d+vg_',s)
        if k: s=s[:k.start()]
    return s[-70:]
for alg,ops in (('65',('keygen','sign','verify')),('768',('keygen','encaps','decaps'))):
    for op in ops:
        o=subprocess.run([b,alg,op,'40000' if alg=='65' else '200000'],capture_output=True,text=True).stdout
        c=collections.Counter(); t=0; off=collections.defaultdict(collections.Counter)
        for l in o.splitlines():
            if l.startswith('H '):
                _,a,n=l.split(); a=int(a,16); n=int(n); i=bisect.bisect_right(ad,a)-1; s=nm(sy[i][1]); c[s]+=n; t+=n
        print('==',alg,op,o.splitlines()[0])
        for s,n in c.most_common(20): print('  %5.1f%% %s'%(100*n/t,s))
open('bench-results.json','w').write('{}')
