# forms.py FILES... : distinct instruction forms (mnemonic + operand kinds) of Intel-syntax text
import sys, re, collections
R64 = set('rax rbx rcx rdx rsi rdi rbp rsp'.split()) | {f'r{i}' for i in range(8, 16)}
R32 = set('eax ebx ecx edx esi edi ebp esp'.split()) | {f'r{i}d' for i in range(8, 16)}
R8 = set('al bl cl dl sil dil bpl spl'.split()) | {f'r{i}b' for i in range(8, 16)}
def kind(o):
    o = o.strip()
    if o in R64: return 'rsp' if o == 'rsp' else 'r64'
    if o in R32: return 'r32'
    if o in R8: return 'r8'
    if re.fullmatch(r'xmm\d+', o): return 'xmm'
    if re.fullmatch(r'ymm\d+', o): return 'ymm'
    m = re.fullmatch(r'(BYTE|WORD|DWORD|QWORD|XMMWORD|YMMWORD|ZMMWORD)?\s*(PTR)?\s*\[(.*)\]', o)
    if m:
        sz = {'BYTE': 'm8', 'WORD': 'm16', 'DWORD': 'm32', 'QWORD': 'm64', 'XMMWORD': 'm128', 'YMMWORD': 'm256', 'ZMMWORD': 'm512', 'DWORD PTR': 'm32', None: 'm'}[m.group(1)]
        e = m.group(3).replace(' ', '')
        if e.startswith('rip'): a = 'rip'
        elif '*' in e: a = 'b+i*s'
        elif e.startswith('rsp'): a = 'rsp+d'
        else: a = 'b+d'
        return f'{sz}[{a}]'
    if re.fullmatch(r'-?(0x[0-9a-fA-F]+|\d+)', o):
        v = int(o, 0)
        if v < 0: v += 1 << 64
        sv = v - (1 << 64) if v >= 1 << 63 else v
        if -128 <= sv < 128: return 'imm8'
        if -2**31 <= sv < 2**31: return 'imm32'
        if v < 2**32: return 'imm32u'
        return 'imm64'
    if re.fullmatch(r'\d+[bf]', o) or o.startswith('{'): return 'label'
    return '?' + o
forms = collections.Counter()
ex = {}
for f in sys.argv[1:]:
    for l in open(f):
        l = l.split('//')[0].strip()
        if not l or l.endswith(':') or l.startswith(('.', '#')): continue
        m = re.match(r'(\w+)\s*(.*)$', l)
        op, rest = m.group(1), m.group(2)
        ops = [x for x in re.split(r',(?![^\[]*\])', rest) if x.strip()] if rest else []
        k = op + ' ' + ', '.join(kind(o) for o in ops)
        forms[k] += 1
        ex.setdefault(k, l)
for k in sorted(forms): print(f'{forms[k]:6d}\t{k}\t\t{ex[k]}')
