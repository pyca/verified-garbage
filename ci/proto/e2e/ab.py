import subprocess,os,statistics
for op in ('encaps','decaps'):
    r={0:[],1:[]}
    for i in range(40):
        for z in ((0,1) if i%2 else (1,0)):
            e=dict(os.environ)
            if z: e.update(ZP='1',ZOFF='5f600')
            r[z].append(float(subprocess.run(['taskset','-c','1','./prof','768',op,'20000'],env=e,capture_output=True,text=True).stdout.split()[0]))
    for z in (0,1): print(op,'new' if z else 'old','min %.3f q1 %.3f med %.3f ns'%(min(r[z]),sorted(r[z])[10],statistics.median(r[z])))
