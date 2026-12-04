module

public import VerifiedGarbage.Impl.Fe48.X86_64.Pts
public import VerifiedGarbage.Impl.Mont.X86_64

/-!
# Multiples of the generator in vectors, on x86-64 with AVX512_IFMA

What the combs of P-384 (`P384Comb.lean`) and P-521 (`P521Comb.lean`) share.
`[k]G` for a secret `k` is the sum of Booth digits of 7 bits, each added to the
accumulator as an entry of its own table of 64 points, none of which is read
more than another. The digits are an odd number's, `k` or `n - k`, so that no
addition is of a point to itself or to its negative.

The accumulator is `(X, Y)` with `ZZ = Z²` and `ZZZ = Z³`, in slot `SA` as
`[ZZ, ZZZ, Y, X]`. An addition of `(x, y)` is 12 products, in three vectors:
its first two, `ZZ x` and `ZZZ y`, are done with the addition before, which
leaves `[_, _, R, P]` for `P = ZZ x - X` and `R = ZZZ y - Y` in slot `SB`.
-/

@[expose] public section

namespace VG.Impl.Fe48.X86_64.Comb

open VG VG.X86_64
open VG.Impl.Rsa.X86_64.CrtIfma (at_)
open VG.Impl.Mont.X86_64 (sc)

/-! ## The addition, for elements of `n` limbs and slots from `base` -/

/-- The mask at `r10 + 240`, all ones if the digit before was zero, into `ymm 30`. -/
def keep : Instr := .evLoad (v 30) (at_ .r10 240)

section
variable (n base : Nat)

/-- `[ZZ, ZZZ, R, P]` by `[x', y', R, P]`, for the next entry `(x', y')` in slot `SE`. -/
def madd1 : List Instr := limbs n [mk 29 12] fun i => let t := (2 * n + ·)
  [lds n base i SA i, lds n base (t 0) SB i, lds n base (n + i) SE i, bl i (t 0) 29, bl (n + i) (t 0) 29]

/-- After `[ZZ x', ZZZ y', R², P²]`: `[ZZ x', ZZ, X, P]` by `P²`. -/
def madd2 : List Instr := limbs n [mk 31 1, mk 30 8] fun i => let t := (2 * n + ·)
  [sts n base SE i i, prm (n + i) i 3 3 3 3, lds n base (t 0) SA i, prm (t 0) (t 0) 0 0 3 0, lds n base (t 1) SB i, bl (t 0) (t 1) 30, bl (t 0) i 31, mov i (t 0)]

/-- After `[ZZ' x', ZZ', X P², P³]`: `[ZZZ, ZZZ y', R, Y]` by `[P³, P³, X P² - X', P³]`. -/
def madd3 : List Instr := limbs n [mk 29 2, mk 30 4] fun i => let t := (2 * n + ·)
  [prm (n + i) i 3 3 3 3, pad (t 0) i i, pad (t 0) (t 0) (n + i), lds n base (t 1) SE i, psb (t 0) (t 1) (t 0), psb (t 2) i (t 0),
    bl (n + i) (t 2) 30, bl i (t 0) 30, sts n base ST i i, lds n base (t 0) SA i, prm (t 0) (t 0) 1 1 1 2, bl (t 0) (t 1) 29, lds n base (t 2) SB i, bl (t 0) (t 2) 30,
    mov i (t 0)]

/-- After `[ZZZ', ZZZ' y', R (X P² - X'), Y P³]`: the sum, or the accumulator before by the mask, and its `[_, _, R', P']` for `(x', y')`. -/
def madd4 : List Instr := limbs n [mk 27 2, mk 28 4, mk 29 1, keep] fun i => let t := (2 * n + ·)
  [lds n base (t 0) ST i, mov (t 1) (t 0), bl (t 1) i 29, prm (t 1) (t 1) 1 0 2 2, prm (t 2) i 3 3 3 3, psb (t 2) i (t 2), bl (t 1) (t 2) 28,
    lds n base (t 2) SA i, bl (t 1) (t 2) 30, sts n base SA i (t 1), bl (t 0) i 27, lds n base (t 2) SE i, bl (t 0) (t 2) 30, prm (t 0) (t 0) 1 1 1 0,
    psb (t 0) (t 0) (t 1), sts n base SB i (t 0)]

def madd (mul4 : Prog isa) : Prog isa :=
  .seq (.block (madd1 n base)) <| .seq mul4 <| .seq (.block (madd2 n base)) <| .seq mul4 <| .seq (.block (madd3 n base)) <| .seq mul4 (.block (madd4 n base))

/-- `[X, Y, ZZ, _]` by `[ZZZ, ZZ, ZZZ, _]`: projective coordinates. -/
def out : List Instr := limbs n [] fun i => [lds n base i SA i, prm (n + i) i 1 0 1 1, prm i i 3 2 0 0]

end

/-! ## The entries -/

/-- Booth's digit `rbx`, of the number after a word of zeros at `d`: its magnitude in `rax`, and `r9` all ones if it is negative. -/
def booth (d : Nat) : List Instr :=
  [.mov .rcx (.reg .rbx), .shift .shl .rcx 3, .alu .sub .rcx (.reg .rbx), .alu .add .rcx (.imm 63), .mov .rdx (.reg .rcx), .shift .shr .rdx 3,
    .alu .add .rdx (.reg .rdi), .mov .rax (.mem (at_ .rdx d)), .alu .and .rcx (.imm 7), .shiftCl .shr .rax, .alu .and .rax (.imm 255),
    .mov .rdx (.reg .rax), .shift .shr .rdx 7, .alu32 .xor .r9 (.reg .r9), .alu .sub .r9 (.reg .rdx), .alu .xor .rax (.reg .r9), .alu .and .rax (.imm 255), .alu .add .rax (.imm 1), .shift .shr .rax 1]

/-- The entry less one in `r8`, and `r12` all ones if the digit is zero. -/
def index : List Instr := [.mov .r8 (.reg .rax), .alu .sub .r8 (.imm 1), .alu .sbb .r12 (.reg .r12)]

def xr (i : Nat) : XReg := [.xmm0, .xmm1, .xmm2, .xmm3, .xmm4, .xmm5, .xmm6, .xmm7, .xmm8, .xmm9, .xmm10, .xmm11, .xmm12, .xmm13, .xmm14, .xmm15].getD i .xmm0

/-- Bit `b` of `r8` in all of `zmm (10 + b)`. -/
def mask (b : Nat) : List Instr :=
  [.mov .rax (.reg .r8), .shift .shl .rax (63 - b), .shift .shr .rax 63, .alu32 .xor .rcx (.reg .rcx), .alu .sub .rcx (.reg .rax), .vop (.vmovq (xr (10 + b)) .rcx),
    .zop (.vpbroadcastq (xr (10 + b)) (xr (10 + b)))]

/-- The 64 bytes at `rdx + o` of the one of `2^l` values of `len` bytes that the bits from `zmm m` on choose, into `zmm r`. -/
def tree (len m : Nat) : Nat → Nat → Nat → List Instr
  | 0, o, r => [.vmovdqu32Load (xr r) (at_ .rdx o)]
  | l + 1, o, r => tree len m l o r ++ tree len m l (o + 2 ^ l * len) (r + 1) ++ [.zop (.vpternlogd (xr r) (xr (r + 1)) (xr (m + l)) 0xD8)]

/-- The `64 c` bytes at `rdx` to `d`, from those of each group of `2^a` entries that the high bits of `r8` choose. -/
def rows (a c d : Nat) : Prog isa :=
  .seq (.block ((List.range 6).flatMap mask ++ ([.mov .r11 (.reg .rdi), .alu .add .r11 (.imm (BitVec.ofNat 32 d)), .mov32 .rcx (.imm (BitVec.ofNat 32 c))] : List Instr))) <|
  .loop (.block (tree (64 * c) (10 + a) (6 - a) 0 0 ++ ([.vmovdqu32Store (at_ .r11 0) .xmm0, .alu .add .rdx (.imm 64), .alu .add .r11 (.imm 64), .alu .sub .rcx (.imm 1)] : List Instr))) .ne

/-- The mask for the next addition from `r12`. -/
def putKeep : List Instr := (List.range 4).map fun i => .store (at_ .r10 (240 + 8 * i)) .r12

/-- `rcx` all ones if the number at `k` is even, else zero. -/
def parity (k : Nat) : List Instr := [.mov .rcx (.mem (sc k)), .alu .and .rcx (.imm 1), .alu .sub .rcx (.imm 1)]

end VG.Impl.Fe48.X86_64.Comb
