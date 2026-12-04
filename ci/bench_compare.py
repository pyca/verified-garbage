import subprocess,os,sys
d=os.path.join(os.path.dirname(os.path.abspath(__file__)),'proto')
r=subprocess.run("grep -m1 'model name' /proc/cpuinfo; gcc -O2 all3.c cg.s cgr.s mg.s mp.s mi.s mo.s fz.s wa.s new_ntt.s zs.S zn.S z.S s0.s s2.s s123.s s13.s s2o.s s123o.s s3.s s23.s -o y && gcc -O2 inv3.c cg.s fz.s new_ntt.s new_montgomery_inv_ntt.s wa.s wi.s dot5.s s23.s s23a.s s23b.s s23ab.s s23ac.s s23abc.s s23bc.s s23c.s s23abo.s -o y2 && for i in 1 2; do ./y; ./y2; done",shell=True,cwd=d,capture_output=True,text=True)
o=r.stdout+r.stderr
print(o)
if '--summary' in sys.argv: open(sys.argv[sys.argv.index('--summary')+1],'a').write('```\n'+o+'```\n')
if '--json' in sys.argv: open(sys.argv[sys.argv.index('--json')+1],'w').write('{}')
