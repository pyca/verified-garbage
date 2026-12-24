"""Time stored orders of the present rounds, then climb from the Intel ones and print the snapshots."""
import sys,json,subprocess,os,pickle,zlib,base64
sys.argv=['x','1','1','-','0']
from so import *
vs,CD=json.load(open('cands.json')); vs=[tuple(v) if isinstance(v,list) else v for v in vs]; names=['base']; C=[texts(body,0)]
for n,(o,m) in CD.items():
    cm=dict(zip(vs,m)); names.append(n); C.append(([(body[i],None,None) for i in o],lambda v,cm=cm:cm[v]))
os.makedirs('wc',exist_ok=True)
T=[meas(C,'wc','1') for _ in range(7)]
for i,n in enumerate(names): print('MB T',n,*[round(t[i],1) for t in T])
sys.stdout.flush()
ix={x:i for i,x in enumerate(body)}
def dump(n):
    o,m=CD[n]; cm=dict(zip(vs,m)); pickle.dump((0,[body[i] for i in o],list(cm.items())),open(f'st_{n}.pkl','wb'))
last={s:[n for n in CD if n.startswith(f's{s}_')][-1] for s in (21,22,23)}
P=[]
for k,(sd,n) in enumerate(((31,'i11'),(32,last[22]))):
    dump(n); P.append(subprocess.Popen(['python3','so2.py',str(sd),'240',f'st_{n}.pkl',str(2*k)],stdout=open(f'l{sd}','w')))
for p in P: p.wait()
for sd in (31,32):
    S=pickle.load(open(f'sn_{sd}.pkl','rb')); print('MB climb',sd,[round(x[0]) for x in S])
    d=[[round(v,1),[ix[x] for x in o],[dict(m).get(u,99) for u in vs]] for v,o,m in S]
    b=base64.b64encode(zlib.compress(json.dumps(d,separators=(',',':')).encode(),9)).decode()
    for i in range(0,len(b),3000): print(f'MB D{sd}',i//3000,b[i:i+3000])
