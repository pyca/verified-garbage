import subprocess,os,sys
d=os.path.join(os.path.dirname(os.path.abspath(__file__)),'proto')
r=subprocess.run("uname -a; sysctl -n machdep.cpu.brand_string; lscpu | grep -i 'model name'; grep -m1 part /proc/cpuinfo; cd k3 && cc -O2 -march=armv8.2-a+sha3 t.c k.s -o y && ./y",shell=True,cwd=d,capture_output=True,text=True)
o=r.stdout+r.stderr
print(o)
if '--summary' in sys.argv: open(sys.argv[sys.argv.index('--summary')+1],'a').write('```\n'+o+'```\n')
if '--json' in sys.argv: open(sys.argv[sys.argv.index('--json')+1],'w').write('{}')
