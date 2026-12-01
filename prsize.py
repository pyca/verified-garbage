"""python3 prsize.py BASE HEAD: code size of the AArch64 crate, bytes per function (as laid out: padded to 64), as a Markdown table."""
import re,subprocess,sys
D='crates/verified-garbage-asm-aarch64/assembly'
def git(*a): return subprocess.run(['git',*a],capture_output=True,text=True,check=True).stdout
def funcs(ref):
    out={}; cur=None; where={}
    for f in git('ls-tree','-r','--name-only',ref,D).split():
        for l in git('show',f'{ref}:{f}').split('\n'):
            m=re.match(r'^([A-Za-z_]\w*):\s*$',l)
            if m: cur=m[1]; out[cur]=0; where[cur]=f.split('/')[-1]
            elif cur and l.startswith('\t') and not l.strip().startswith(('//','.')): out[cur]+=4
    return {k:-(-v//64)*64 for k,v in out.items()},where
base,head=sys.argv[1:3]
b=git('merge-base',base,head).strip(); (x,wx),(y,wy)=funcs(b),funcs(head)
ch=[k for k in x.keys()|y.keys() if x.get(k)!=y.get(k)]
fmt=lambda v:'–' if v is None else f'{v:,}'
def row(n,a,b): print(f'| {n} | {fmt(a)} | {fmt(b)} | {(b or 0)-(a or 0):+,} |')
if len(ch)<=20:
    print('| Function (bytes) | Before | After | Change |\n| --- | --: | --: | --: |')
    for k in sorted(ch,key=lambda k:y.get(k,0)-x.get(k,0)): row(f'`{k}`',x.get(k),y.get(k))
else:
    g={}
    for k in ch: g.setdefault(re.sub(r'_\d+\.s$','_N.s',wy.get(k) or wx[k]) if 'ladder_field' in k else (wy.get(k) or wx[k]),[]).append(k)
    print('| File (bytes) | Functions changed | Before | After | Change |\n| --- | --: | --: | --: | --: |')
    G=sorted(g.items(),key=lambda t:sum(y.get(k,0)-x.get(k,0) for k in t[1]))
    if len(G)>25: G=sorted(G,key=lambda t:-abs(sum(y.get(k,0)-x.get(k,0) for k in t[1]))); rest=[k for _,ks in G[22:] for k in ks]; G=sorted(G[:22],key=lambda t:sum(y.get(k,0)-x.get(k,0) for k in t[1]))+[('%d other files'%len(G[22:]),rest)]
    for f,ks in G:
        a=sum(x.get(k,0) for k in ks); c=sum(y.get(k,0) for k in ks)
        print(f'| `{f}` | {len(ks)} | {a:,} | {c:,} | {c-a:+,} |')
tx,ty=sum(x.values()),sum(y.values())
col='| ' if len(ch)<=20 else '| | '
print(f'| **Whole AArch64 crate** {col}**{tx:,}** | **{ty:,}** | **{ty-tx:+,} ({100*(ty-tx)/tx:+.2f}%)** |')
