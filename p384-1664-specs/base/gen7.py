# gen7: gen5 (pairs mul2/sqr2, plain scaling) on the TRANSPOSED plain table VG_P384_HCOMB4T
# (comb c at 3072 c; column q (qword q of every entry: x0..x5, y0..y5) at +256 q; entry e at +8 e).
#
# Selection, column-wise with pair masks in memory:
#   sel_begin: 16 masks M_k (k = 0..15) for entries 2k, 2k+1 (qword lanes): pcmpeqd of [2k+1,2k+1,2k+2,2k+2]
#     with the index (1..32) broadcast, stored at MASKS + 16 k; accumulators xmm0..xmm11 (one per column) = 0;
#     column pointer [rsp+24] = comb base, mask pointer [rsp+MPTR] = MASKS.
#   unit (woven into mul2/sqr2: 3 per mul2, 4 per sqr2 = 16 per madd): load M_k into xmm12; for each column q:
#     movdqu xmm13, [P + 256 q]; pand xmm13, xmm12; por xmm_q, xmm13; then P += 16, M += 16.
#   sel_store (next step's top): per column, lane 0 | lane 1 (pshufd 0x4e, por); two columns joined by punpcklqdq and
#     stored to XS + 8 q (XS, YS contiguous: the 12 words of the entry).
#   In the doubling (and around the init/end pairs) the units read the table base with the ZEROS masks: no change.
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import fe
import gen, gen2, gen3, gen5
from gen import T, XS, YS, X1, Y1, ZZ1, ZZZ1, parse_opts
from gen5 import Gen5

MASKS = 0x1200   # 16 masks, 256 B (state words free in the baseline)
ZEROS = 0x1300   # 32 zero masks, 512 B
MPTR = 416       # frame: mask pointer
gen2.FRAME = 424
TABLE = 'VG_P384_HCOMB4T'


def unit_code(A, P, M, preg='rax', mreg='rdx', load=True):
    if load:
        A(f'mov {preg}, QWORD PTR {P}')
        A(f'mov {mreg}, QWORD PTR {M}')
    A(f'movdqu xmm12, XMMWORD PTR [{mreg}]')
    for q in range(12):
        A(f'movdqu xmm13, XMMWORD PTR [{preg}+{256 * q}]')
        A('pand xmm13, xmm12')
        A(f'por xmm{q}, xmm13')
    A(f'add {preg}, 16')
    A(f'add {mreg}, 16')
    if load:
        A(f'mov QWORD PTR {P}, {preg}')
        A(f'mov QWORD PTR {M}, {mreg}')


def masks_code(A):
    """r8 = index (1..32): the 16 pair masks to MASKS; accumulators zeroed."""
    A('movq xmm15, r8')
    A('pshufd xmm15, xmm15, 0')
    A('mov rax, 0x100000001')
    A('movq xmm14, rax')
    A('mov rax, 0x200000002')
    A('movq xmm13, rax')
    A('punpcklqdq xmm14, xmm13')       # [1, 1, 2, 2]
    A('pshufd xmm13, xmm13, 0')        # [2, 2, 2, 2]
    for k in range(16):
        A('movdqa xmm12, xmm14')
        A('pcmpeqd xmm12, xmm15')
        A('paddd xmm14, xmm13')
        A(f'movdqu XMMWORD PTR [rdi+{MASKS + 16 * k}], xmm12')
    for q in range(12):
        A(f'pxor xmm{q}, xmm{q}')


def fold_code(A, dst=XS):
    for q in range(0, 12, 2):
        for r in (q, q + 1):
            A(f'pshufd xmm12, xmm{r}, 0x4e')
            A(f'por xmm{r}, xmm12')
        A(f'punpcklqdq xmm{q}, xmm{q + 1}')
        A(f'movdqu XMMWORD PTR [rdi+{dst + 8 * q}], xmm{q}')


class Gen7(Gen5):
    def __init__(self, opts):
        opts = dict(opts)
        opts.setdefault('nmul2', '3')
        opts.setdefault('nsqr2', '4')
        super().__init__(opts)
        self.sh = dict(self.sh, table=TABLE)

    def sel_begin(self):
        A = self.A
        masks_code(A)
        A(f'mov QWORD PTR [rsp+{gen2.SELP}], rdx')
        A('mov rax, rdi')
        A(f'add rax, {MASKS}')
        A(f'mov QWORD PTR [rsp+{MPTR}], rax')
        self.sel_next = 0

    def sel_entries(self, A, n, slot):
        off = slot - gen2.SELP
        for _ in range(n):
            unit_code(A, f'[rsp+{slot}]', f'[rsp+{MPTR + off}]')

    def sel_chunk(self, n):
        e0 = self.sel_next
        e1 = min(16, e0 + n)
        self.sel_entries(self.A, e1 - e0, gen2.SELP)
        self.sel_next = e1

    def sel_store(self):
        fold_code(self.A)

    def reset_selp(self):
        A = self.A
        A('lea rax, [rip + {' + TABLE + '}]')
        A(f'mov QWORD PTR [rsp+{gen2.SELP}], rax')
        A('mov rax, rdi')
        A(f'add rax, {ZEROS}')
        A(f'mov QWORD PTR [rsp+{MPTR}], rax')

    def gen(self):
        text = super().gen()
        text = text.replace('{VG_P384_HCOMB4}', '{' + TABLE + '}')
        # the first selection loop (gen2: 32 entries) -> 16 units
        assert text.count('\tmov ecx, 32\n79:\n') == 1
        text = text.replace('\tmov ecx, 32\n79:\n', '\tmov ecx, 16\n79:\n')
        # the template's row selection of the first point -> transposed (pointers in r10, r11; no frame yet)
        L = text.split('\n')
        i0 = L.index('\tmovq xmm13,r8')
        i1 = L.index('\tmovdqu XMMWORD PTR [rdi+0x450],xmm5')
        assert i0 < i1 and L[i0 - 1] == '\tadd rdx,rax'
        B = fe.Asm()
        B('pxor xmm12, xmm12')
        for i in range(32):
            B(f'movdqu XMMWORD PTR [rdi+{ZEROS + 16 * i}], xmm12')
        masks_code(B)
        B('mov r10, rdx')
        B('mov r11, rdi')
        B(f'add r11, {MASKS}')
        B('mov ecx, 16')
        B.label('78:')
        unit_code(B, None, None, 'r10', 'r11', load=False)
        B('sub ecx, 1')
        B('jne 78b')
        fold_code(B)
        L = L[:i0] + B.l + L[i1 + 1:]
        return '\n'.join(L)


if __name__ == '__main__':
    sys.stdout.write(Gen7(parse_opts(sys.argv[1:])).gen())
