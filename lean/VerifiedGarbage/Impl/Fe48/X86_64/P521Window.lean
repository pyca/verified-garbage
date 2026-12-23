module

public import VerifiedGarbage.Impl.Fe48.X86_64.P521Code
public import VerifiedGarbage.Impl.Weierstrass.X86_64.TComb
public import VerifiedGarbage.Impl.Weierstrass.X86_64.Window
public import VerifiedGarbage.Impl.Weierstrass.X86_64.WinJacOdd

/-!
# P-521 on x86-64 with AVX512_IFMA: scalar multiplication by odd 5-bit windows

`[k]P` for an odd `k`, in vectors (`P521.lean`): `k` is `105` odd digits of
5 bits, the highest of them 1, and each other one is five doublings and an
addition from a table of `P`, `3 P`, …, `31 P`. The table is of limbs, in
affine coordinates, and the vectors make it too: `2 P` is added to `P`, then to
each sum, with one `Z` for both (co-Z additions, `tadd`), and one inversion
gives every sum's `Z⁻¹`, the last sum first (`tback`). Verification's table
(`P521Joint.lean`) is the first eight entries of such a table.
-/

@[expose] public section

namespace VG.Impl.Fe48.X86_64.P521

open VG.Impl.Rsa.X86_64.CrtIfma (at_)
open VG VG.X86_64 VG.Impl.Mont VG.Impl.Mont.X86_64 VG.Impl.Weierstrass VG.Impl.Weierstrass.X86_64

/-! ## The working space

Nine words each: the result at `RX`, `RY` and `RZ`; an inverse, and the point
and the scalar, which the caller gives; four numbers for the vectors at `S1`
on; and the parts of three others. Then the constants, and the vectors' slots
and the table. -/

def RX : Nat := 1072
def RY : Nat := 1144
def RZ : Nat := 1216
def ACC : Nat := 2152
def KS : Nat := 2296
def PX : Nat := 2800
def PY : Nat := 3160
def S1 : Nat := 1704
def S2 : Nat := 1776
def S3 : Nat := 1848
def S4 : Nat := 1920
def B1 : Nat := 1992
def B2 : Nat := 2064
def B3 : Nat := 1288
def C2 : Nat := 2224
/-- The digits, until the loop is done. -/
def DG : Nat := 1288
def KB : Nat := 2440
def SLOTS : Nat := 3328
def TB : Nat := 5376

/-! ## Points -/

/-- A part of the code as a function of its own, which ECDH and verification share: a definition's `f` makes its longest
parts functions, or leaves them in place, as the proofs run them. -/
def part (n : String) (c : Prog isa) : Prog isa := .call ("vg_p521_" ++ n ++ "_ifma") c

/-- `ymm0`–`ymm10` squared. -/
def sqr4 : Prog isa := .call "vg_p521_sqr4_ifma" (.block (carI ++ sqrI))
/-- `ymm0`–`ymm10` by `ymm11`–`ymm21`. -/
def mul4 : Prog isa := .call "vg_p521_mul4_ifma" (.block (car2I ++ mulI))

/-- The accumulator doubled. -/
def dbl : Prog isa :=
  .seq sqr4 <| .seq (.block (dbl1 11 SLOTS)) <| .seq sqr4 <| .seq (.block (dbl2 11 SLOTS)) <| .seq sqr4 (.block (dbl3 11 SLOTS))

/-- The entry in its slot added to the accumulator. -/
def add : Prog isa :=
  .seq (.block (add1 11 SLOTS)) <| .seq mul4 <| .seq (.block (add2 11 SLOTS)) <| .seq mul4 <| .seq (.block (add3 11 SLOTS)) <|
  .seq mul4 <| .seq (.block (add4 11 SLOTS)) <| .seq mul4 (.block (add5 11 SLOTS))

/-- `2 P` and `P` with one `Z`, from `(x, y, 0, 1)`. -/
def tdbl : Prog isa :=
  .seq sqr4 <| .seq (.block (tdbl1 11 SLOTS)) <| .seq mul4 <| .seq (.block (tdbl2 11 SLOTS)) <| .seq mul4 (.block (tdbl3 11 SLOTS))

/-- `2 P` and the next sum. -/
def tadd : Prog isa := .seq mul4 <| .seq (.block (tadd1 11 SLOTS)) <| .seq mul4 (.block (tadd2 11 SLOTS))

/-- A sum in affine coordinates. -/
def taff : Prog isa := .seq (.block (tback1 11 SLOTS)) <| .seq mul4 <| .seq (.block (tback2 11 SLOTS)) mul4

/-! ## Between words and the vectors -/

/-- The constants at `KB`: the blocks', and the mask of a negative digit's `y`. -/
def knum : Nat := (kwords ++ [0, 0, 0, 0]).foldr (fun w a => w + 2 ^ 64 * a) 0

/-- Limb `i` of the nine words at `S1 + rcx`, into the lane at `rdx` of slot `SE`. -/
def limb (i : Nat) : List Instr :=
  [.mov .rax (.mem (at_ .rcx (S1 + e i / 8))), .shift .shl .rax (64 - w i - e i % 8), .shift .shr .rax (64 - w i),
    .store (at_ .rdx (SLOTS + 32 * i)) .rax]

/-- The numbers at `S1`, …, `S4` into slot `SE`, and `r10` at the constants, after `out` is copied from `xmm10` to
`rsi`, where the vector code that follows keeps it. -/
def toV : Prog isa := .call "vg_p521_limbs_ifma" <|
  .seq (.block [.movqR .rsi .xmm10, .mov .r10 (.reg .rdi), .alu .add .r10 (.imm (BitVec.ofNat 32 KB)), .mov .rcx (.reg .rdi), .mov .rdx (.reg .rdi), .mov32 .r8 (.imm 4)]) <|
  .loop (.block ((List.range 11).flatMap limb ++ [.alu .add .rcx (.imm 72), .alu .add .rdx (.imm 8), .alu .sub .r8 (.imm 1)])) .ne

/-- Limb `i` of lane `l` of slot `ST`. -/
def lm (l i : Nat) : Src := .mem (sc (SLOTS + (352 * ST + 32 * i) + 8 * l))

/-- The even limbs of lane `l` of slot `ST` as nine words, the last limb's below `2^47`, and the odd limbs, with what is above
in the last even one. -/
def packE (l : Nat) : List Instr :=
  [.mov .r8 (lm l 0), .mov .r9 (lm l 2), .mov .r10 (.reg .r9), .shift .shl .r9 31, .shift .shr .r10 33,
    .mov .r11 (lm l 4), .mov .rax (.reg .r11), .shift .shl .rax 62, .shift .shr .r11 2, .alu .add .r10 (.reg .rax),
    .mov .r12 (lm l 6), .mov .r13 (.reg .r12), .shift .shl .r12 29, .shift .shr .r13 35,
    .mov .r14 (lm l 8), .mov .rax (.reg .r14), .shift .shl .rax 59, .shift .shr .r14 5, .alu .add .r13 (.reg .rax),
    .mov .rcx (lm l 10), .shift .shl .rcx 17, .shift .shr .rcx 17, .mov .rbx (.reg .rcx), .shift .shl .rcx 26, .shift .shr .rbx 38]
def packO (l : Nat) : List Instr :=
  [.mov .r8 (lm l 1), .mov .r9 (.reg .r8), .shift .shl .r8 48, .shift .shr .r9 16, .mov .rax (lm l 10), .shift .shr .rax 47,
    .alu .add .r8 (.reg .rax), .mov .r10 (lm l 3), .shift .shl .r10 15, .mov .r11 (lm l 5), .mov .r12 (.reg .r11), .shift .shl .r11 45,
    .shift .shr .r12 19, .mov .r13 (lm l 7), .shift .shl .r13 12, .mov .r14 (lm l 9), .mov .rcx (.reg .r14), .shift .shl .r14 43,
    .shift .shr .rcx 21, .alu32 .xor .rbx (.reg .rbx)]

def words9 : List Reg := [.r8, .r9, .r10, .r11, .r12, .r13, .r14, .rcx, .rbx]

/-- Lane `l` of slot `ST`, whose limbs are little above their bits, as two numbers below `p`. -/
def pack (l a b : Nat) : List Instr := packE l ++ stores words9 a ++ packO l ++ stores words9 b

/-- `ymm0`–`ymm10` into slot `ST`. -/
def save : List Instr := (List.range 11).map fun i => sts 11 SLOTS ST i i

/-- The elements in `ymm0`–`ymm10`, but the last, each as the sum of a number in `R` and another, and a constant. -/
def words : Prog isa := .call "vg_p521_words_ifma" <| .block (carI ++ save ++ vzOut ++
  pack 0 RX B1 ++ pack 1 RY B2 ++ pack 2 RZ B3 ++ setConst 9 C2 (2 ^ 111))

/-- Twice the elements, in Montgomery's form. -/
def toW (M : Mod) : Prog isa :=
  .seq words (fprogB M [.add RX RX B1, .add RY RY B2, .add RZ RZ B3, .mul RX RX C2, .mul RY RY C2, .mul RZ RZ C2])

/-! ## The table -/

/-- `rdx` at entry `rbx + 1`. -/
def tptr : List Instr :=
  [.mov .rax (.reg .rbx), .shift .shl .rax 5, .mov .rdx (.reg .rax), .shift .shl .rdx 1, .alu .add .rax (.reg .rdx), .shift .shl .rdx 2,
    .alu .add .rdx (.reg .rax), .alu .add .rdx (.reg .rdi), .alu .add .rdx (.imm (BitVec.ofNat 32 (TB + 352)))]

/-- Slot `ST` to where `rdx` is, and from there. -/
def tput : List Instr := (List.range 11).flatMap fun i => [lds 11 SLOTS 22 ST i, .evStore (at_ .rdx (32 * i)) (v 22)]
def tget : List Instr := (List.range 11).flatMap fun i => [.evLoad (v 22) (at_ .rdx (32 * i)), sts 11 SLOTS ST i 22]

/-- Slot `SE` in the registers. -/
def getE : List Instr := (List.range 11).map fun i => lds 11 SLOTS i SE i

/-- `ymm0`–`ymm10` into slot `ST`, with lanes 2 and 3 zero. -/
def ent : List Instr := limbs 11 [mk 31 3] fun i => [pan i i 31, sts 11 SLOTS ST i i]

/-- The sums `3 P`, `5 P`, …, of which there are `n`, each as `[X, Y, u, _]` where its `Z` is the one before's times `u`. -/
def tfwd (n : Nat) (f : String → Prog isa → Prog isa := fun _ c => c) : Prog isa :=
  .seq (.block getE) <| .seq (f "table_double" tdbl) <| .seq (.block [.alu32 .xor .rbx (.reg .rbx)]) <|
  .loop (.seq (f "table_add" tadd) (.block (tptr ++ tput ++ [.alu .add .rbx (.imm 1), .alu .cmp .rbx (.imm (BitVec.ofNat 32 n))]))) .ne

/-- The sums in affine coordinates, the last first, from the inverse of the last's `Z` in lane 0 of slot `SE`. -/
def tback (n : Nat) (f : String → Prog isa → Prog isa := fun _ c => c) : Prog isa :=
  .seq (.block [.mov32 .rbx (.imm (BitVec.ofNat 32 n))]) <|
  .loop (f "table_entry" <| .seq (.block ([.alu .sub .rbx (.imm 1)] ++ tptr ++ tget)) <| .seq taff <| .block (ent ++ tput ++ [.alu .test .rbx (.reg .rbx)])) .ne

/-- `P`, out of Montgomery's form, into slot `SE`, as `(x, y, 0, 1)`. -/
def point (M : Mod) : Prog isa := .seq (fprogB M [.mul S1 PX S4, .mul S2 PY S4]) toV

/-- The table of `P`, `3 P`, …, `(2 n + 1) P`: its parts that do not depend on `n` as functions of their own, which the
tables of every `n` share. -/
def vtab (M : Mod) (inv : Prog isa) (n : Nat) (f : String → Prog isa → Prog isa := fun _ c => c) : Prog isa :=
  .seq (.block (setConst 18 S3 (2 ^ 576) ++ setConst 34 KB knum)) <| .seq (point M) <| .seq (tfwd n f) <|
  .seq (.block (tz 11 SLOTS)) <| .seq (f "to_w" (toW M)) <| .seq inv <| .seq (f "table_inv" (fprogB M [.mul S1 ACC S4, .add S1 S1 S1])) <|
  .seq toV (tback n f)

/-! ## The loop -/

/-- The first entry. -/
def ent0 (M : Mod) : Prog isa :=
  .seq (point M) <| .block (getE ++ ent ++ ([.mov .rdx (.reg .rdi), .alu .add .rdx (.imm (BitVec.ofNat 32 TB))] : List Instr) ++ tput)

/-- The first entry, and the accumulator `P`. -/
def first (M : Mod) : Prog isa :=
  .seq (ent0 M) <| .seq (.block getE) <| .seq sqr4 <| .block (set1 11 SLOTS ++ ([.mov32 .rbx (.imm 104)] : List Instr))

/-- Digit `2 e - 31` for `j = rbx`, where `e` is bits `5 j + 1` to `5 j + 5` of the number at `DG`: the entry of its magnitude
in `r8`, and `r9` all ones if it is negative (`e < 16`). -/
def digit : List Instr :=
  [.mov .rcx (.reg .rbx), .shift .shl .rcx 2, .alu .add .rcx (.reg .rbx), .alu .add .rcx (.imm 1),
    .mov .rdx (.reg .rcx), .shift .shr .rdx 3, .alu .add .rdx (.reg .rdi), .mov .rax (.mem (at_ .rdx DG)),
    .alu .and .rcx (.imm 7), .shiftx .shrx .rax .rax .rcx,
    .alu .and .rax (.imm 31), .mov .r9 (.reg .rax), .shift .shr .r9 4, .alu .sub .r9 (.imm 1), .alu .xor .rax (.reg .r9),
    .alu .and .rax (.imm 15), .alu .add .rax (.imm 1), .mov .r8 (.reg .rax), .mov .rdx (.reg .rdi),
    .alu .add .rdx (.imm (BitVec.ofNat 32 TB)), .store (sc (KB + 248)) .r9]

/-- The entry's `y` negated where the mask says so. -/
def neg : List Instr := limbs 11 [.evLoad (v 30) (at_ .r10 240)] fun i =>
  [lds 11 SLOTS 16 SE i, pxr 17, psb 17 17 16, bl 16 17 30, sts 11 SLOTS SE i 16]

/-- The entry for the digit from the table to `SLOTS`: its first 320 bytes in ten 32-byte
accumulators, then its last 32 in one, so that `xmm10`, where the curve functions keep their
output's address (`setupWith`), stays out of the accumulators (`selAcc`). -/
def selW : List Instr :=
  selPassY SLOTS 16 352 10 (qY 20) ++ [.alu .add .rdx (.imm 320)] ++ selPassY (SLOTS + 320) 16 352 1 (qY 2) ++
    [.alu .sub .rdx (.imm 320)]

/-- Iteration `j = rbx - 1`: `R = 32 R + [d_j]P`. -/
def step (f : String → Prog isa → Prog isa := fun _ c => c) : Prog isa :=
  .seq (.block (([.alu .sub .rbx (.imm 1)] : List Instr) ++ digit ++ selW ++ neg ++ load 11 SLOTS ++
    ([.mov32 .r11 (.imm 5)] : List Instr))) <|
  .seq (.loop (.seq (f "double" dbl) (.block [.alu .sub .r11 (.imm 1)])) .ne) <|
  .seq (f "add" add) (.block [.alu .test .rbx (.reg .rbx)])

/-- `[k]P` into `R`, in projective coordinates, for the odd `k` at `KS`; `out` back into `xmm10` from `rsi` before the
first entry's products, and after the last vector code (`words`). -/
def vwindow (M : Mod) (inv : Prog isa) (f : String → Prog isa → Prog isa := fun _ c => c) : Prog isa :=
  .seq (vtab M inv 15 f) <| .seq (.block [.xop (.movq .xmm10 .rsi)]) <| .seq (first M) <| .seq (.block (WinCfg.addConst 9 KS DG (2 ^ 525 - 1) ++ ([.mov .r10 (.reg .rdi), .alu .add .r10 (.imm (BitVec.ofNat 32 KB))] : List Instr))) <|
  .seq (.loop (step f) .ne) <| .seq (.block (out1 11 SLOTS)) <| .seq (toW M) <|
  fprogB M [.mul RX RX RZ, .mul S1 RZ RZ, .mul RZ S1 RZ]

end VG.Impl.Fe48.X86_64.P521
