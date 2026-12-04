gcc -O2 -shared -fPIC -o p.so p.c
for op in "$@"; do ./drv $op 2 | sed 's/$/ cycles/'; LD_PRELOAD=./p.so ./drv $op 4 >/dev/null; nm -n drv > nm.txt
python3 - <<'P'
import bisect,collections,re
A=[];N=[]
for l in open('nm.txt'):
    a=l.split()
    if len(a)==3: A.append(int(a[0],16)); N.append(a[2])
c=collections.Counter(); t=0
for l in open('ips.txt'):
    x=int(l,16); i=bisect.bisect(A,x)-1; c[N[i] if 0<=i and x<A[-1]+99999 else '?']+=1; t+=1
for k,v in c.most_common(12):
    m=re.findall(r'\d+(vg_\w+?)(?:E|$|\d*vg_)',k) or [k[-50:]]
    print('  %5.1f%% %s cycles'%(100*v/t,m[-1]))
P
done
