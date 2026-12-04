import subprocess,os,sys
d=os.path.join(os.path.dirname(os.path.abspath(__file__)),'proto')
r=subprocess.run("grep -m1 'model name' /proc/cpuinfo; cd k8 && gunzip -f a.gz b.gz; chmod +x a b; for i in 1 2; do echo masked; ./a; echo plain; ./b; done",shell=True,cwd=d,capture_output=True,text=True)
o=r.stdout+r.stderr
print(o)
if '--summary' in sys.argv: open(sys.argv[sys.argv.index('--summary')+1],'a').write('```\n'+o+'```\n')
if '--json' in sys.argv: open(sys.argv[sys.argv.index('--json')+1],'w').write('{}')
