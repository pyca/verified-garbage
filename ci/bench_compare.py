import subprocess,os
d=os.path.join(os.path.dirname(os.path.abspath(__file__)),'proto')
r=subprocess.run("grep -m1 'model name' /proc/cpuinfo; gcc -O2 d.c zn.S zs.S vg_*.s -o d && gcc -O2 v.c v.S zn.S vg_*.s -o v && for i in 1 2 3; do ./d; ./v; done",shell=True,cwd=d,capture_output=True,text=True)
print(r.stdout,r.stderr)
open('bench-results.json','w').write('{}')
