"""python3 prbench.py RUN...: Benchmarks workflow runs as Markdown: a summary table, and a folded one with a line per benchmark group."""
import json,re,subprocess,sys,statistics as st
R='repos/pyca/verified-garbage'
def gh(*a): return subprocess.run(['gh','api',*a],capture_output=True,check=True).stdout.decode(errors='replace')
data={}; runs={}
for run in sys.argv[1:]:
    for j in json.loads(gh(f'{R}/actions/runs/{run}/jobs'))['jobs']:
        if 'Compare' not in j['name']: continue
        m=re.search(r'VG_CPU_FEATURES=([^)]*)',j['name']); cfg=m[1] if m else 'default'
        runs.setdefault(cfg,[]); runs[cfg].append(run) if run not in runs[cfg] else None
        for n,a,b,p,s in re.findall(r'\| `([^`]+)` \| ([^|]+) \| ([^|]+) \| ([\d.]+)% (faster|slower)',gh(f'{R}/actions/jobs/{j["id"]}/logs')):
            data.setdefault(cfg,{})[n]=(float(p)*(1 if s=='slower' else -1),a.strip(),b.strip())
pc=lambda p:'0.0%' if abs(p)<.05 else f'{p:+.1f}%'
print('| Features | Rows | Fastest | Median | Slowest | Rows over 1% slower |\n| --- | --: | --: | --: | --: | --- |')
for c,d in data.items():
    v=sorted(x[0] for x in d.values())
    over=[f'`{n}` {pc(x[0])} ({x[1]} → {x[2]})' for n,x in sorted(d.items(),key=lambda t:-t[1][0]) if x[0]>1.0]
    L=', '.join(f'[run](https://github.com/pyca/verified-garbage/actions/runs/{r})' for r in runs[c])
    print(f'| {c} ({L}) | {len(v)} | {pc(v[0])} | {pc(st.median(v))} | {pc(v[-1])} | {"<br>".join(over) or "none"} |')
cfg=list(data); groups={}
for c in cfg:
    for n,x in data[c].items(): groups.setdefault(n.rpartition('/')[0],{}).setdefault(c,[]).append(x)
print('\n<details><summary>Every benchmark (range over sizes; change against base, negative is faster)</summary>\n')
print('| Benchmark | '+' | '.join(cfg)+' |\n| --- | '+' | '.join('--:' for _ in cfg)+' |')
for g,d in sorted(groups.items()):
    def cell(v):
        if not v: return '–'
        if len(v)==1: return f'{v[0][1]} → {v[0][2]} ({pc(v[0][0])})'
        a,b=min(v)[0],max(v)[0]; return pc(a) if pc(a)==pc(b) else f'{pc(a)} … {pc(b)}'
    print(f'| `{g}` | '+' | '.join(cell(d.get(c)) for c in cfg)+' |')
print('\n</details>')
