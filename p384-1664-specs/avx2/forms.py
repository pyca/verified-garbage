"""Distinct instruction forms of v6-sqr's functions vs every form in main's generated x86-64 assembly."""
import re, glob, sys, collections
def split_ops(s):
    out, d, cur = [], 0, ''
    for ch in s:
        if ch == '[': d += 1
        if ch == ']': d -= 1
        if ch == ',' and d == 0: out.append(cur.strip()); cur = ''
        else: cur += ch
    if cur.strip(): out.append(cur.strip())
    return out
R64 = set('rax rbx rcx rdx rsi rdi rbp rsp r8 r9 r10 r11 r12 r13 r14 r15'.split())
R32 = set('eax ebx ecx edx esi edi ebp esp r8d r9d r10d r11d r12d r13d r14d r15d'.split())
R8 = set('al bl cl dl sil dil r8b r9b r10b r11b r12b r13b r14b r15b'.split())
def kind(o):
    o = o.strip()
    m = re.match(r'(BYTE|WORD|DWORD|QWORD|XMMWORD|YMMWORD|ZMMWORD) PTR', o)
    if m: return {'BYTE': 'm8', 'WORD': 'm16', 'DWORD': 'm32', 'QWORD': 'm64', 'XMMWORD': 'm128', 'YMMWORD': 'm256', 'ZMMWORD': 'm512'}[m.group(1)]
    if o.startswith('['): return 'm'
    m = re.fullmatch(r'([xyz])mm(\d+)', o)
    if m: return f'{m.group(1)}mm' + ('' if int(m.group(2)) < 16 else 'H')
    if o in R64: return 'r64'
    if o in R32: return 'r32'
    if o in R8: return 'r8'
    if re.fullmatch(r'-?(0x[0-9a-fA-F]+|\d+)', o): return 'imm'
    if re.fullmatch(r'\d+[bf]', o) or o.startswith('{') : return 'label'
    return '?' + o
def forms(path):
    F = collections.OrderedDict()
    for ln, l in enumerate(open(path), 1):
        l = l.strip()
        if not l or l.startswith('//') or l.startswith('.') or l.endswith(':') or l.startswith('naked_asm') or ' = sym ' in l or l in (')', '}', 'ret'): continue
        l = re.sub(r'\s+', ' ', l)
        op, _, rest = l.partition(' ')
        f = op + ' ' + ', '.join(kind(o) for o in split_ops(rest)) if rest else op
        if op == 'call': f = 'call label'
        F.setdefault(f, (path.split('/')[-1], ln, l))
    return F
main = set()
for p in glob.glob('/home/user/verified-garbage/crates/verified-garbage-asm-x86_64/assembly/**/*.s', recursive=True):
    main |= set(forms(p))
mine = collections.OrderedDict()
for p in sorted(glob.glob(''+(sys.argv[1] if len(sys.argv)>1 and not sys.argv[1].startswith("-") else "spec")+'/*.s')):
    for f, v in forms(p).items(): mine.setdefault(f, v)
new = [(f, v) for f, v in mine.items() if f not in main]
print(f'{len(mine)} distinct forms; {len(mine) - len(new)} occur in main\'s generated code; {len(new)} do not:')
for f, v in new: print(f'  {f:45s} first: {v[0]}:{v[1]}  `{v[2]}`')
if '-a' in sys.argv:
    for f in mine: print('ALL', f, 'main' if f in main else 'NEW')
