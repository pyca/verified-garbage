import bisect,collections,re,sys,subprocess
A=[];N=[]
for l in subprocess.run(['nm','-n','drva'],capture_output=True,text=True).stdout.split('\n'):
    a=l.split()
    if len(a)==3: A.append(int(a[0],16)); N.append(a[2])
c=collections.Counter(); t=0
for l in open('ips.txt'):
    x=int(l,16); i=bisect.bisect(A,x)-1; c[N[i] if 0<=i else '?']+=1; t+=1
for k,v in c.most_common(9):
    m=re.findall(r'(vg_\w+?)(?:17h|E|$)',k) or [k[-50:]]
    print('   %5.1f%% %s'%(100*v/t,m[-1]))
