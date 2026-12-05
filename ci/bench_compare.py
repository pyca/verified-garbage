import subprocess,os,sys
d=os.path.join(os.path.dirname(os.path.abspath(__file__)),'proto')
r=subprocess.run("grep -m1 'model name' /proc/cpuinfo; cd vb; chmod +x p; ./p; ./p",shell=True,cwd=d,capture_output=True,text=True)
o=r.stdout+r.stderr
print(o)
