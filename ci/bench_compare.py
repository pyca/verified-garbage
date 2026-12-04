import subprocess,os,sys
d=os.path.join(os.path.dirname(os.path.abspath(__file__)),'proto')
r=subprocess.run("grep -m1 -i 'model name\|CPU part' /proc/cpuinfo; lscpu | grep -i 'model name'; cd a64 && gcc -O3 -mcpu=native w.c fused_pair_z.s fused_pair_r0.s ntt_positive.s win.s var.s signed_add_norm.s -o y && ./y",shell=True,cwd=d,capture_output=True,text=True)
o=r.stdout+r.stderr
print(o)
if '--summary' in sys.argv: open(sys.argv[sys.argv.index('--summary')+1],'a').write('```\n'+o+'```\n')
if '--json' in sys.argv: open(sys.argv[sys.argv.index('--json')+1],'w').write('{}')
