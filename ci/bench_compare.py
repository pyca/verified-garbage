import subprocess,os
d=os.path.join(os.path.dirname(os.path.abspath(__file__)),'proto')
print(subprocess.run("grep -m1 'model name' /proc/cpuinfo; gcc -O2 m4.c m.s -o m4 && gcc -O3 -march=sapphirerapids b.c vg_*.s -o b && for i in 1 2 3; do ./m4; ./b; done",shell=True,cwd=d,capture_output=True,text=True))
open('bench-results.json','w').write('{}')
