import sys,json,statistics as st,os
t=sys.argv[1]; sys.argv=['x',t,'0','0',sys.argv[2]]
import ar
ar.DIR='wc'+t; os.makedirs(ar.DIR,exist_ok=True)
C=json.load(open(f'cands_{t}.json')); nm=['base']+[c[0] for c in C]; os_=[list(range(ar.N))]+[c[1] for c in C]
T=[ar.meas(os_) for _ in range(5)]
for i,n in enumerate(nm): print('MB T',t+'_'+n,*[round(x[i],2) for x in T])
