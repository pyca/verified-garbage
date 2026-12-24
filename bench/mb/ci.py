import json,pickle,subprocess,os,sys,zlib,base64,random
os.environ['S']='40'
def tup(x): return tuple(tup(i) for i in x) if isinstance(x,list) else x
S=json.load(open('start.json')); C={}
for k,(t,o,m) in S.items():
    o=[tup(x) for x in o]; m=[tup(x) for x in m]; pickle.dump((t,o,m),open(f's{k}.pkl','wb')); C[k]=(o,m)
subprocess.check_call('gcc -O1 -c hc.c && cp hc.o old/',shell=True)
A=sys.argv; sys.argv=['x','99','1']
import hc3
sys.argv=A
def ev(C,cpu=0):
    ks=list(C); T=[]
    for i,k in enumerate(ks):
        o,m=C[k]; cm=dict(m); c=lambda v,cm=cm:cm[v]
        T.append(hc3.full(f'C{i}',[(x,0,0) for x in o],c))
    n=len(ks); D=hc3.D
    open(D+'/v.s','w').write('.intel_syntax noprefix\n.text\n'+''.join(T))
    open(D+'/t.c','w').write('#include <stdint.h>\ntypedef void F(uint64_t*);extern F OURS;'+''.join(f'extern F C{i};' for i in range(n))+'F*const fs[]={OURS,'+','.join(f'C{i}' for i in range(n))+'};const int nf=%d;'%(n+1))
    subprocess.check_call(f'gcc -O0 -o {D}/b hc.o ours.s {D}/t.c {D}/v.s -z noexecstack',shell=True)
    for _ in range(2):
        t=[float(x)/4 for x in subprocess.check_output(['taskset','-c',str(cpu),f'./{D}/b'],text=True).split()]
        print('MB',' '.join(f'{k}={v:.0f}' for k,v in zip(['ours']+ks,t)),flush=True)
    return dict(zip(ks,t))
t=ev(C); b=min(t,key=lambda k:t[k])
secs=A[1]
P=[subprocess.Popen(['python3','hc3.py','11',secs,f's{b}.pkl','0','0'],stdout=subprocess.DEVNULL),
   subprocess.Popen(['python3','so.py','12',secs,'-','2'],stdout=open('so.log','w'),cwd='old')]
for p in P: p.wait()
print('MB',[l for l in open('so.log')][-1].strip())
for n,f in (('new','b3_11.pkl'),('old','old/o_12.pkl')):
    p=pickle.load(open(f,'rb')); print('MB',n,p[0]); print('MBDATA',n,base64.b64encode(zlib.compress(json.dumps([p[1],p[2]]).encode())).decode())
