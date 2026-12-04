module

public import VerifiedGarbage.Impl.Fe48.X86_64.P521Joint

/-!
# P-521 on x86-64 with AVX512_IFMA: multiples of the generator

`[k]G` for a secret `k`, in vectors (`P521.lean`), by the comb's table
(`VG_P521_COMB`): `75` Booth digits of 7 bits, each added to the accumulator
as an entry of its own table of 64 points, none of which is read more than
another. The digits are an odd number's, `k` or `n - k`, so that no addition
is of a point to itself or to its negative.

The accumulator is `(X, Y)` with `ZZ = Z²` and `ZZZ = Z³`, in slot `SA` as
`[ZZ, ZZZ, Y, X]`. An addition of `(x, y)` is 12 products, in three vectors:
its first two, `ZZ x` and `ZZZ y`, are done with the addition before, which
leaves `[_, _, R, P]` for `P = ZZ x - X` and `R = ZZZ y - Y` in slot `SB`.
-/

@[expose] public section

namespace VG.Impl.Fe48.X86_64.P521.Comb

open VG.Impl.Rsa.X86_64.CrtIfma (at_)
open VG VG.X86_64 VG.Impl.Mont VG.Impl.Mont.X86_64 VG.Impl.Weierstrass VG.Impl.Weierstrass.X86_64

/-! ## The working space

The constants; the entry selected; the odd scalar after a word of zeros, so that Booth's
digit `j` is the byte at bit `7 j + 63`; and the four entries from which it is selected. -/

def KC : Nat := 5312
def EN : Nat := 5632
def KD : Nat := 5824
def E4 : Nat := 5952

def ldc (d f i : Nat) : Instr := lds 11 SLOTS d f i
def stc (f i r : Nat) : Instr := sts 11 SLOTS f i r

/-! ## The addition -/

/-- The mask at `r10 + 240`, all ones if the digit before was zero, into `ymm 30`. -/
def keep : Instr := .evLoad (v 30) (at_ .r10 240)

/-- `[ZZ, ZZZ, R, P]` by `[x', y', R, P]`, for the next entry `(x', y')` in slot `SE`. -/
def madd1 : List Instr := limbs 11 [mk 29 12] fun i => let t := (22 + ·)
  [ldc i SA i, ldc (t 0) SB i, ldc (11 + i) SE i, bl i (t 0) 29, bl (11 + i) (t 0) 29]

/-- After `[ZZ x', ZZZ y', R², P²]`: `[ZZ x', ZZ, X, P]` by `P²`. -/
def madd2 : List Instr := limbs 11 [mk 31 1, mk 30 8] fun i => let t := (22 + ·)
  [stc SE i i, prm (11 + i) i 3 3 3 3, ldc (t 0) SA i, prm (t 0) (t 0) 0 0 3 0, ldc (t 1) SB i, bl (t 0) (t 1) 30, bl (t 0) i 31, mov i (t 0)]

/-- After `[ZZ' x', ZZ', X P², P³]`: `[ZZZ, ZZZ y', R, Y]` by `[P³, P³, X P² - X', P³]`. -/
def madd3 : List Instr := limbs 11 [mk 29 2, mk 30 4] fun i => let t := (22 + ·)
  [prm (11 + i) i 3 3 3 3, pad (t 0) i i, pad (t 0) (t 0) (11 + i), ldc (t 1) SE i, psb (t 0) (t 1) (t 0), psb (t 2) i (t 0),
    bl (11 + i) (t 2) 30, bl i (t 0) 30, stc ST i i, ldc (t 0) SA i, prm (t 0) (t 0) 1 1 1 2, bl (t 0) (t 1) 29, ldc (t 2) SB i, bl (t 0) (t 2) 30,
    mov i (t 0)]

/-- After `[ZZZ', ZZZ' y', R (X P² - X'), Y P³]`: the sum, or the accumulator before by the mask, and its `[_, _, R', P']` for `(x', y')`. -/
def madd4 : List Instr := limbs 11 [mk 27 2, mk 28 4, mk 29 1, keep] fun i => let t := (22 + ·)
  [ldc (t 0) ST i, mov (t 1) (t 0), bl (t 1) i 29, prm (t 1) (t 1) 1 0 2 2, prm (t 2) i 3 3 3 3, psb (t 2) i (t 2), bl (t 1) (t 2) 28,
    ldc (t 2) SA i, bl (t 1) (t 2) 30, stc SA i (t 1), bl (t 0) i 27, ldc (t 2) SE i, bl (t 0) (t 2) 30, prm (t 0) (t 0) 1 1 1 0,
    psb (t 0) (t 0) (t 1), stc SB i (t 0)]

def madd : Prog isa := .seq (.block madd1) <| .seq mul4 <| .seq (.block madd2) <| .seq mul4 <| .seq (.block madd3) <| .seq mul4 (.block madd4)

/-! ## The entries -/

/-- Booth's digit `rbx`: its magnitude in `rax`, and `r9` all ones if it is negative. -/
def digit : List Instr :=
  [.mov .rcx (.reg .rbx), .shift .shl .rcx 3, .alu .sub .rcx (.reg .rbx), .alu .add .rcx (.imm 63), .mov .rdx (.reg .rcx), .shift .shr .rdx 3,
    .alu .add .rdx (.reg .rdi), .mov .rax (.mem (at_ .rdx KD)), .alu .and .rcx (.imm 7), .shiftCl .shr .rax, .alu .and .rax (.imm 255),
    .mov .rdx (.reg .rax), .shift .shr .rdx 7, .alu32 .xor .r9 (.reg .r9), .alu .sub .r9 (.reg .rdx), .alu .xor .rax (.reg .r9), .alu .and .rax (.imm 255), .alu .add .rax (.imm 1), .shift .shr .rax 1]

/-- The entry less one in `r8`, and `r12` all ones if the digit is zero. -/
def entry : List Instr := [.mov .r8 (.reg .rax), .alu .sub .r8 (.imm 1), .alu .sbb .r12 (.reg .r12)]

/-- `rdx` at the digit's table. -/
def table : List Instr :=
  [.mov .rax (.reg .rbx), .mov32 .rcx (.imm 9216), .mul .rcx, .leaSym .rdx "VG_P521_COMB", .alu .add .rdx (.reg .rax)]

def xr (i : Nat) : XReg := [.xmm0, .xmm1, .xmm2, .xmm3, .xmm4, .xmm5, .xmm6, .xmm7, .xmm8, .xmm9, .xmm10, .xmm11, .xmm12, .xmm13, .xmm14, .xmm15].getD i .xmm0

/-- Bit `b` of `r8` in all of `zmm (10 + b)`. -/
def mask (b : Nat) : List Instr :=
  [.mov .rax (.reg .r8), .shift .shl .rax (63 - b), .shift .shr .rax 63, .alu32 .xor .rcx (.reg .rcx), .alu .sub .rcx (.reg .rax), .vop (.vmovq (xr (10 + b)) .rcx),
    .zop (.vpbroadcastq (xr (10 + b)) (xr (10 + b)))]

/-- The 64 bytes at `rdx + o` of the one of `2^l` values of `len` bytes that the bits from `zmm m` on choose, into `zmm r`. -/
def tree (len m : Nat) : Nat → Nat → Nat → List Instr
  | 0, o, r => [.vmovdqu32Load (xr r) (at_ .rdx o)]
  | l + 1, o, r => tree len m l o r ++ tree len m l (o + 2 ^ l * len) (r + 1) ++ [.zop (.vpternlogd (xr r) (xr (r + 1)) (xr (m + l)) 0xD8)]

/-- The four entries that the high bits choose to `E4`, then the one that the low bits do to `EN`. -/
def select : Prog isa :=
  .seq (.block ((List.range 6).flatMap mask ++ ([.mov .r11 (.reg .rdi), .alu .add .r11 (.imm (BitVec.ofNat 32 E4)), .mov32 .rcx (.imm 9)] : List Instr))) <|
  .seq (.loop (.block (tree 576 12 4 0 0 ++ ([.vmovdqu32Store (at_ .r11 0) .xmm0, .alu .add .rdx (.imm 64), .alu .add .r11 (.imm 64), .alu .sub .rcx (.imm 1)] : List Instr))) .ne) <|
  .block (([.mov .rdx (.reg .rdi), .alu .add .rdx (.imm (BitVec.ofNat 32 E4))] : List Instr) ++
    ([0, 64, 80].flatMap fun c => tree 144 10 2 c 0 ++ ([.vmovdqu32Store (sc (EN + c)) .xmm0] : List Instr)) ++ ([.vop .vzeroupper] : List Instr))

/-- The point of digit `rbx` into slot `SE`, as `(x, y, 0, 0)`. -/
def point : Prog isa :=
  .seq (.block (digit ++ entry ++ table)) <| .seq select <|
  .block (([.mov .rdx (.reg .rdi), .alu .add .rdx (.imm (BitVec.ofNat 32 EN))] : List Instr) ++ gEnt ++ saveE)

/-! ## The loop -/

/-- The accumulator `(x, y)`, with `ZZ = ZZZ = 1`, from slot `SE`, and the mask that keeps it. -/
def set : List Instr :=
  ([.alu32 .xor .rax (.reg .rax)] : List Instr) ++ ((List.range 10).map fun i => .store (sc (SLOTS + 32 * (i + 1) + 24)) .rax) ++
    ([.mov32 .rax (.imm 1), .store (sc (SLOTS + 24)) .rax] : List Instr) ++ (limbs 11 [] fun i => [ldc i SE i, prm i i 3 3 1 0, stc SA i i, stc SB i i]) ++
    ([.alu32 .xor .r12 (.reg .r12), .alu .sub .r12 (.imm 1)] : List Instr)

/-- The mask for the next addition from `r12`. -/
def putKeep : List Instr := (List.range 4).map fun i => .store (at_ .r10 (240 + 8 * i)) .r12

/-- The point of digit `rbx` added, and the next one selected, if there is one. -/
def step : Prog isa :=
  .seq (.block (putKeep ++ ([.alu .add .rbx (.imm 1), .alu .cmp .rbx (.imm 75)] : List Instr))) <|
  .seq (.ite .e (.block []) point) <| .seq madd (.block [.alu .cmp .rbx (.imm 75)])

/-- `[X, Y, ZZ, _]` by `[ZZZ, ZZ, ZZZ, _]`: projective coordinates. -/
def out : List Instr := limbs 11 [] fun i => [ldc i SA i, prm (11 + i) i 1 0 1 1, prm i i 3 2 0 0]

/-- The odd scalar, the constants and the first digit. -/
def init : List Instr :=
  ([.alu32 .xor .rax (.reg .rax), .store (sc KD) .rax] : List Instr) ++ copy 9 (KD + 8) KS ++ oddScalar 9 Spec.P521.curve.n (KD + 8) S1 ++
    setConst 34 KC knum ++ ([.mov .r10 (.reg .rdi), .alu .add .r10 (.imm (BitVec.ofNat 32 KC)), .alu32 .xor .rbx (.reg .rbx)] : List Instr)

/-- `[k]G` into `R`, in projective coordinates, for the `k` at `KS`, below the order and not zero. -/
def comb (M : Mod) : Prog isa :=
  .seq (.block init) <|
  .seq point <| .seq (.block set) <| .seq (.loop step .ne) <| .seq (.block out) <| .seq mul4 <| .seq (toW M) <|
  .block (Mont.X86_64.sub M S1 280 RY ++ parity KS ++ sel 9 RY RY S1)
where
  /-- `rcx` all ones if the number at `k` is even, else zero. -/
  parity (k : Nat) : List Instr := [.mov .rcx (.mem (sc k)), .alu .and .rcx (.imm 1), .alu .sub .rcx (.imm 1)]

end VG.Impl.Fe48.X86_64.P521.Comb
