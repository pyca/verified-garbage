import subprocess,json,zlib,base64,os
os.environ['BAR']='1'
P=[(s,subprocess.Popen(['python3','ar.py','x1',str(s),'420',str(c)]+st,stdout=open(f'l{s}','w'),stderr=subprocess.STDOUT)) for s,c,st in ((71,1,['s_692.json']),(72,2,['s_148.json']),(73,3,[]))]
for s,p in P: p.wait()
for s,_ in P:
    L=[l for l in open(f'l{s}').read().split('\n') if l]; print('\n'.join('MB '+l.replace('MB ','') for l in L[:2]+L[-3:]))
    b=base64.b64encode(zlib.compress(open(f'sn_x1_{s}.json','rb').read(),9)).decode()
    for i in range(0,len(b),3000): print(f'MB D {s} {i//3000} {b[i:i+3000]}')
