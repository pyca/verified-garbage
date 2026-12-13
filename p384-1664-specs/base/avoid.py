#!/usr/bin/env python3
"""avoid.py IN OUT [--keep-mulm]: rewrite base_pairs_plain.s without the x86-64 forms
the Lean model lacks (Appendix A of base_pairs_spec.md), by the avoidances listed there.
With --keep-mulm, `mul m64` is kept (every other form is still avoided)."""
import re, sys

src, dst = sys.argv[1], sys.argv[2]
keep_mulm = '--keep-mulm' in sys.argv
L = open(src).read().split('\n')

FLAG_READ = re.compile(r'^\s*(adc|sbb|cmov\w+|j(?!mp)\w+|set\w+)\b')
FLAG_WRITE = re.compile(r'^\s*(add|sub|xor|and|or|cmp|test|imul|mul|shl|shr|sar|neg|call|ret)\b')

def flags_dead(i):
    """Flags written at line i are dead: the next flag reader comes after a writer."""
    for l in L[i + 1:]:
        if FLAG_READ.match(l):
            return False
        if FLAG_WRITE.match(l):
            return True
        if re.match(r'^\s*\d+:', l) or re.match(r'^\s*jmp', l):
            return False
    return False

def reg_dead_after(i, reg):
    """`reg` is written before it is read after line i (straight-line scan)."""
    r = re.compile(r'\b%s\b' % reg)
    for l in L[i + 1:]:
        # mul2/sqr2 (from line 1532) clobber rax and rcx: dead at their ret
        if l.strip() == 'ret' and i >= 1531:
            return True
        m = re.match(r'^\s*(\w+)\s+(.*)$', l)
        if not m:
            if re.match(r'^\s*\d+:', l):
                return False
            continue
        op, args = m.group(1), m.group(2)
        parts = [a.strip() for a in re.split(r',(?![^\[]*\])', args)]
        if any(r.search(p) for p in parts[1:]) or (parts and '[' in parts[0] and r.search(parts[0])):
            return False
        r32 = {'rax': 'eax', 'rcx': 'ecx'}[reg]
        if any(re.search(r'\b%s\b' % r32, p) for p in parts[1:]):
            return False
        if op in ('mov', 'movzx', 'lea') and parts[0] in (reg, r32):
            return True
        if op == 'xor' and len(parts) == 2 and parts[0] == parts[1] and parts[0] in (reg, r32):
            return True
        if parts and r.search(parts[0]):
            return False
        if op in ('call', 'ret', 'jmp') or op.startswith('j'):
            return False
    return False

out = []
stats = {}
def note(k, extra):
    stats[k] = stats.get(k, (0, 0))
    stats[k] = (stats[k][0] + 1, stats[k][1] + extra)

# phase-1 preload registers (free in phase 1 of mul2/sqr2; rbx, r13 saved first)
PRE = ['r10', 'r11', 'r12', 'rbx', 'r13', 'rbp']
sub = None          # '90' or '91'
phase1 = False
pending_preload = None
preload_map = {}
i = 0
while i < len(L):
    l = L[i]
    s = l.strip()
    m = re.match(r'^(\d+):$', s)
    if m:
        sub = m.group(1) if m.group(1) in ('90', '91') else sub
        if m.group(1) in ('90', '91'):
            phase1 = True
            preload_map = {}
        out.append(l); i += 1; continue
    # after the two entry saves of a subroutine: preload b (mul2) / a (sqr2)
    if phase1 and not keep_mulm and s == 'mov QWORD PTR [rsp+72], r13':
        out.append(l)
        base = 'rbp' if sub == '90' else 'rsi'
        js = range(6) if sub == '90' else range(1, 6)
        for k, j in enumerate(js):
            r = PRE[k]
            out.append(f'\tmov {r}, QWORD PTR [{base}+{8*j}]')
            preload_map[f'[{base}+{8*j}]'] = r
        note('mul m64 phase-1 preload', len(js))
        i += 1; continue
    # end of phase 1: first product-2 mul
    if phase1 and re.match(r'mov rax, QWORD PTR \[r14\+0\]', s):
        phase1 = False
    m = re.match(r'^mul QWORD PTR (\[(\w+)\+(\d+)\])$', s)
    if m and not keep_mulm:
        if phase1:
            r = preload_map[m.group(1)]
            out.append(f'\tmul {r}'); note('mul m64 (phase 1 -> preloaded reg)', 0)
        else:
            assert m.group(2) != 'rdx'
            out.append(f'\tmov rdx, QWORD PTR {m.group(1)}')
            out.append('\tmul rdx'); note('mul m64 (-> mov rdx; mul rdx)', 1)
        i += 1; continue
    # lea r, [b+d] / [b+b]
    m = re.match(r'^lea (\w+), \[(\w+)([+-])(\w+)\]$', s)
    if m and m.group(2) != 'rip':
        r, b, sgn, d = m.groups()
        assert flags_dead(i), (i + 1, l)
        if d.isdigit():
            op = 'add' if sgn == '+' else 'sub'
            if r == b:
                out.append(f'\t{op} {r}, {d}'); note('lea (r==b)', 0)
            else:
                out.append(f'\tmov {r}, {b}')
                out.append(f'\t{op} {r}, {d}'); note('lea -> mov+add', 1)
        else:
            assert sgn == '+' and r not in (b, d)
            out.append(f'\tmov {r}, {b}')
            out.append(f'\tadd {r}, {d}'); note('lea [b+i] -> mov+add', 1)
        i += 1; continue
    # adc/add m64, r64 (sqr_fix): rcx is free in that pass
    m = re.match(r'^(adc|add) QWORD PTR (\[rsp\+\d+\]), (\w+)$', s)
    if m:
        op, mem, r = m.groups()
        assert reg_dead_after(i, 'rcx'), (i + 1, l)
        out += [f'\tmov rcx, QWORD PTR {mem}', f'\t{op} rcx, {r}', f'\tmov QWORD PTR {mem}, rcx']
        note('adc/add m64,r64 -> mov/adc/mov', 2)
        i += 1; continue
    # neg r8 (r8 in {0,-1}, only CF used): add r8, r8
    m = re.match(r'^neg (\w+)$', s)
    if m:
        r = m.group(1)
        out.append(f'\tadd {r}, {r}'); note('neg -> add r,r', 0)
        i += 1; continue
    # cmovs rsi, r8 after `test rsi, rsi` (rsi >= -1): cmp rsi, -1; cmove
    if s == 'cmovs rsi, r8':
        assert out[-1].strip() == 'test rsi, rsi'
        out[-1] = '\tcmp rsi, -1'
        out.append('\tcmove rsi, r8'); note('cmovs -> cmp -1 + cmove', 0)
        i += 1; continue
    # imul r, m64, imm
    m = re.match(r'^imul (\w+), QWORD PTR (\[rsp\+\d+\]), (\d+)$', s)
    if m:
        r, mem, imm = m.groups()
        # the loop's first digit: rdx was just stored to [rsp+32]
        if mem == '[rsp+32]' and L[i - 2].strip() == 'mov QWORD PTR [rsp+32], rdx':
            out.append(f'\timul {r}, rdx, {imm}'); note('imul r,m,imm -> imul r,rdx,imm', 0)
        else:
            out += [f'\tmov {r}, QWORD PTR {mem}', f'\timul {r}, {r}, {imm}']
            note('imul r,m,imm -> mov+imul', 1)
        i += 1; continue
    # mov/sub/cmp m64, imm through rax (dead at each site: checked)
    m = re.match(r'^(mov|sub|cmp) QWORD PTR (\[rsp\+\d+\]), (\d+)$', s)
    if m:
        op, mem, imm = m.groups()
        # lines 740, 742 (cmp; jne 22b / je 23f): rax is written first at 22 (the
        # rewritten `sub [rsp+8], 1`), at 23 (`lea rax`) and on the fall-through: by hand
        assert i + 1 in (740, 742) or reg_dead_after(i, 'rax'), (i + 1, l)
        if op == 'mov':
            out += [f'\tmov eax, {imm}', f'\tmov QWORD PTR {mem}, rax']; note('mov m,imm', 1)
        elif op == 'sub':
            assert flags_dead(i)
            out += [f'\tmov rax, QWORD PTR {mem}', f'\tsub rax, {imm}', f'\tmov QWORD PTR {mem}, rax']
            note('sub m,imm', 2)
        else:
            assert imm == '0'
            out += [f'\tmov rax, QWORD PTR {mem}', '\ttest rax, rax']; note('cmp m,imm', 1)
        i += 1; continue
    out.append(l); i += 1

open(dst, 'w').write('\n'.join(out))
for k, (n, e) in stats.items():
    print(f'{n:4d} sites {e:+5d} instr  {k}', file=sys.stderr)
