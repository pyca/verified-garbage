import subprocess,json,zlib,base64,sys,os
S=sys.argv[1]
P=[(t,s,subprocess.Popen(['python3','ar.py',t,str(s),S,str(c)],stdout=open(f'l{t}{s}','w'),stderr=subprocess.STDOUT)) for t,s,c in (('x1',int(sys.argv[2]),1),('x2',int(sys.argv[2]),2),('x3',int(sys.argv[2]),3))]
for t,s,p in P: p.wait()
for t,s,_ in P:
    L=open(f'l{t}{s}').read().split('\n'); L=[l for l in L if l]; print('\n'.join('MB '+l if not l.startswith('MB') else l for l in L[:1]+L[1:-3][::max(1,len(L)//12)]+L[-3:]))
    if os.path.exists(f'sn_{t}_{s}.json'):
        b=base64.b64encode(zlib.compress(open(f'sn_{t}_{s}.json','rb').read(),9)).decode()
        for i in range(0,len(b),3000): print(f'MB D {t} {i//3000} {b[i:i+3000]}')
