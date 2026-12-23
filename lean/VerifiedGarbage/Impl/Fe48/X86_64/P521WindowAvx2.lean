module

public import VerifiedGarbage.Impl.Fe48.X86_64.P521Avx2
public import VerifiedGarbage.Impl.Fe48.X86_64.P521Window

/-!
# P-521 on x86-64 with AVX2: scalar multiplication by odd 5-bit windows

The method of `P521Window.lean`, with elements of nine limbs of 58 bits (`P521Avx2.lean`), and the same places in the working
space, but for the table's.
-/

@[expose] public section

namespace VG.Impl.Fe48.X86_64.P521.Avx2

open VG.Impl.Rsa.X86_64.CrtIfma (at_)
open VG VG.X86_64 VG.Impl.Mont VG.Impl.Mont.X86_64 VG.Impl.Weierstrass VG.Impl.Weierstrass.X86_64
open VG.Impl.Fe48.X86_64.P384.Avx2 (sub and shl mv ld)

def TB : Nat := 5888

/-! ## Points -/

/-- A part of the code as a function of its own, which ECDH and verification share. -/
def part (n : String) (c : Prog isa) : Prog isa := .call ("vg_p521_" ++ n ++ "_avx2") c

/-- `part` for code whose scalar products are without BMI2 and ADX (`Mod.adx`): the parts that run them,
`to_w` and `table_inv`, under names of their own. -/
def partNoAdx (n : String) (c : Prog isa) : Prog isa :=
  if n == "to_w" || n == "table_inv" then .call ("vg_p521_" ++ n ++ "_avx2_noadx") c else part n c

/-- `ymm0`–`ymm8` squared. -/
def sqr4 : Prog isa := .call "vg_p521_sqr4_avx2" (.block (sqrSplit ++ sqrTiles))
/-- `ymm0`–`ymm8` by the second factors. -/
def mul4 : Prog isa := .call "vg_p521_mul4_avx2" (.block (mulSplit ++ mulTiles))

/-- The accumulator doubled. -/
def dbl : Prog isa :=
  .seq sqr4 <| .seq (.block (dbl1 9 SLOTS)) <| .seq sqr4 <| .seq (.block (dbl2 9 SLOTS)) <| .seq sqr4 (.block (dbl3 9 SLOTS .avx2))

/-- The entry in its slot added to the accumulator. -/
def addE : Prog isa :=
  .seq (.block (add1 9 SLOTS .avx2)) <| .seq mul4 <| .seq (.block (add2 9 SLOTS .avx2)) <| .seq mul4 <| .seq (.block (add3 9 SLOTS .avx2)) <|
  .seq mul4 <| .seq (.block (add4 9 SLOTS .avx2)) <| .seq mul4 (.block (add5 9 SLOTS .avx2))

/-- `2 P` and `P` with one `Z`, from `(x, y, 0, 1)`. -/
def tdbl : Prog isa :=
  .seq sqr4 <| .seq (.block (tdbl1 9 SLOTS .avx2)) <| .seq mul4 <| .seq (.block (tdbl2 9 SLOTS .avx2)) <| .seq mul4 (.block (tdbl3 9 SLOTS .avx2))

/-- `2 P` and the next sum. -/
def tadd : Prog isa := .seq mul4 <| .seq (.block (tadd1 9 SLOTS .avx2)) <| .seq mul4 (.block (tadd2 9 SLOTS .avx2))

/-- A sum in affine coordinates. -/
def taff : Prog isa := .seq (.block (tback1 9 SLOTS .avx2)) <| .seq mul4 <| .seq (.block (tback2 9 SLOTS .avx2)) mul4

/-! ## Between words and the vectors -/

/-- The constants at `KB`: the blocks', and the mask of a negative digit's `y`. -/
def kw : List Nat := pool.flatMap fun k => [k.w0, k.w1, k.w2, k.w3]
def knum : Nat := (kw ++ [0, 0, 0, 0]).foldr (fun w a => w + 2 ^ 64 * a) 0

/-- Limb `i` of the nine words at `S1 + rcx`, into the lane at `rdx` of slot `SE`. -/
def limb (i : Nat) : List Instr :=
  .mov .rax (.mem (at_ .rcx (S1 + 58 * i / 8))) :: (if 58 * i % 8 = 6 then [] else [.shift .shl .rax (6 - 58 * i % 8)]) ++
    [.shift .shr .rax 6, .store (at_ .rdx (SLOTS + 32 * i)) .rax]

/-- The numbers at `S1`, …, `S4` into slot `SE`, and `r10` at the constants, after `out` is copied from `xmm10` to
`rsi`, where the vector code that follows keeps it. -/
def toV : Prog isa := .call "vg_p521_limbs_avx2" <|
  .seq (.block [.movqR .rsi .xmm10, .mov .r10 (.reg .rdi), .alu .add .r10 (.imm (BitVec.ofNat 32 KB)), .mov .rcx (.reg .rdi), .mov .rdx (.reg .rdi), .mov32 .r8 (.imm 4)]) <|
  .loop (.block ((List.range 9).flatMap limb ++ [.alu .add .rcx (.imm 72), .alu .add .rdx (.imm 8), .alu .sub .r8 (.imm 1)])) .ne

/-- Limb `i` of lane `l` of slot `ST`. -/
def lm (l i : Nat) : Src := .mem (sc (SLOTS + (288 * ST + 32 * i) + 8 * l))

/-- The even limbs of lane `l` of slot `ST` as nine words, the last limb's below `2^57`, and the odd limbs, with what is above
in the last even one. -/
def packE (l : Nat) : List Instr :=
  [.mov .r8 (lm l 0), .mov .r9 (lm l 2), .mov .r10 (.reg .r9), .shift .shl .r9 52, .shift .shr .r10 12,
    .mov .r11 (lm l 4), .mov .r12 (.reg .r11), .shift .shl .r11 40, .shift .shr .r12 24,
    .mov .r13 (lm l 6), .mov .r14 (.reg .r13), .shift .shl .r13 28, .shift .shr .r14 36,
    .mov .rcx (lm l 8), .shift .shl .rcx 7, .shift .shr .rcx 7, .mov .rbx (.reg .rcx), .shift .shl .rcx 16, .shift .shr .rbx 48]
def packO (l : Nat) : List Instr :=
  [.mov .r8 (lm l 1), .mov .r9 (.reg .r8), .shift .shl .r8 58, .shift .shr .r9 6, .mov .rax (lm l 8), .shift .shr .rax 57,
    .alu .add .r8 (.reg .rax), .mov .r10 (lm l 3), .mov .r11 (.reg .r10), .shift .shl .r10 46, .shift .shr .r11 18,
    .mov .r12 (lm l 5), .mov .r13 (.reg .r12), .shift .shl .r12 34, .shift .shr .r13 30,
    .mov .r14 (lm l 7), .mov .rcx (.reg .r14), .shift .shl .r14 22, .shift .shr .rcx 42, .alu32 .xor .rbx (.reg .rbx)]

/-- Lane `l` of slot `ST`, whose limbs are little above their bits, as two numbers below `p`. -/
def pack (l a b : Nat) : List Instr := packE l ++ stores words9 a ++ packO l ++ stores words9 b

/-- `ymm0`–`ymm8` into slot `ST`. -/
def save : List Instr := (List.range 9).map fun i => Vec.avx2.sts 9 SLOTS ST i i

/-- `ymm0`–`ymm8`, carried: their halves, and these together again. -/
def car : List Instr :=
  ld 15 kM29 :: split 9 (fun i => ([], i)) fun h r =>
    if h = 0 then [pad2 0 0 r] else if h % 2 = 0 then [mv (h / 2) r] else shl r r 29 :: if h = 1 then [mv 0 r] else [pad2 (h / 2) (h / 2) r]

/-- The elements in `ymm0`–`ymm8`, but the last, each as the sum of a number in `R` and another, and a constant. -/
def words : Prog isa := .call "vg_p521_words_avx2" <| .block (car ++ save ++ vzOut ++
  pack 0 RX B1 ++ pack 1 RY B2 ++ pack 2 RZ B3 ++ setConst 9 C2 (2 ^ 111))

/-- Twice the elements, in Montgomery's form. -/
def toW (M : Mod) : Prog isa :=
  .seq words (fprogB M [.add RX RX B1, .add RY RY B2, .add RZ RZ B3, .mul RX RX C2, .mul RY RY C2, .mul RZ RZ C2])

/-! ## The table -/

/-- `rdx` at entry `rbx + 1`. -/
def tptr : List Instr :=
  [.mov .rax (.reg .rbx), .shift .shl .rax 5, .mov .rdx (.reg .rax), .shift .shl .rdx 3, .alu .add .rdx (.reg .rax),
    .alu .add .rdx (.reg .rdi), .alu .add .rdx (.imm (BitVec.ofNat 32 (TB + 288)))]

/-- Slot `ST` to where `rdx` is, and from there. -/
def tput : List Instr := (List.range 9).flatMap fun i => [Vec.avx2.lds 9 SLOTS 15 ST i, Vec.avx2.stm (at_ .rdx (32 * i)) 15]
def tget : List Instr := (List.range 9).flatMap fun i => [Vec.avx2.ldm 15 (at_ .rdx (32 * i)), Vec.avx2.sts 9 SLOTS ST i 15]

/-- Slot `SE` in the registers. -/
def getE : List Instr := (List.range 9).map fun i => Vec.avx2.lds 9 SLOTS i SE i

/-- `ymm0`–`ymm8` into slot `ST`, with lanes 2 and 3 zero. -/
def ent : List Instr := Vec.avx2.limbs 9 [(31, 3)] fun _ pan i => [pan i i 31, Vec.avx2.sts 9 SLOTS ST i i]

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
  .seq (.block (setConst 18 S3 (2 ^ 576) ++ setConst 24 KB knum)) <| .seq (point M) <| .seq (tfwd n f) <|
  .seq (.block (tz 9 SLOTS .avx2)) <| .seq (f "to_w" (toW M)) <| .seq inv <| .seq (f "table_inv" (fprogB M [.mul S1 ACC S4, .add S1 S1 S1])) <|
  .seq toV (tback n f)

/-! ## The loop -/

/-- The first entry. -/
def ent0 (M : Mod) : Prog isa :=
  .seq (point M) <| .block (getE ++ ent ++ ([.mov .rdx (.reg .rdi), .alu .add .rdx (.imm (BitVec.ofNat 32 TB))] : List Instr) ++ tput)

/-- The first entry, and the accumulator `P`. -/
def first (M : Mod) : Prog isa :=
  .seq (ent0 M) <| .seq (.block getE) <| .seq sqr4 <| .block (set1 9 SLOTS .avx2 ++ ([.mov32 .rbx (.imm 104)] : List Instr))

/-- Digit `2 e - 31` for `j = rbx`, where `e` is bits `5 j + 1` to `5 j + 5` of the number at `DG`: the entry of its magnitude
in `r8`, and `r9` all ones if it is negative (`e < 16`). -/
def digit : List Instr :=
  [.mov .rcx (.reg .rbx), .shift .shl .rcx 2, .alu .add .rcx (.reg .rbx), .alu .add .rcx (.imm 1),
    .mov .rdx (.reg .rcx), .shift .shr .rdx 3, .alu .add .rdx (.reg .rdi), .mov .rax (.mem (at_ .rdx DG)),
    .alu .and .rcx (.imm 7), .shiftx .shrx .rax .rax .rcx,
    .alu .and .rax (.imm 31), .mov .r9 (.reg .rax), .shift .shr .r9 4, .alu .sub .r9 (.imm 1), .alu .xor .rax (.reg .r9),
    .alu .and .rax (.imm 15), .alu .add .rax (.imm 1), .mov .r8 (.reg .rax), .mov .rdx (.reg .rdi),
    .alu .add .rdx (.imm (BitVec.ofNat 32 TB)), .store (sc (KB + 168)) .r9]

/-- The entry's `y` negated where the mask says so. -/
def neg : List Instr := ld 15 (at_ .r10 160) ::
  (List.range 9).flatMap fun i => [Vec.avx2.lds 9 SLOTS 9 SE i, and 10 9 15, sub 9 9 10, sub 9 9 10, Vec.avx2.sts 9 SLOTS SE i 9]

/-- Iteration `j = rbx - 1`: `R = 32 R + [d_j]P`. -/
def step (f : String → Prog isa → Prog isa := fun _ c => c) : Prog isa :=
  .seq (.block (([.alu .sub .rbx (.imm 1)] : List Instr) ++ digit ++ selPassY SLOTS 16 288 9 (qY 18) ++ neg ++ load 9 SLOTS ++
    ([.mov32 .r11 (.imm 5)] : List Instr))) <|
  .seq (.loop (.seq (f "double" dbl) (.block [.alu .sub .r11 (.imm 1)])) .ne) <|
  .seq (f "add" addE) (.block [.alu .test .rbx (.reg .rbx)])

/-- `[k]P` into `R`, in projective coordinates, for the odd `k` at `KS`; `out` back into `xmm10` from `rsi` before the
first entry's products, and after the last vector code (`words`). -/
def vwindow (M : Mod) (inv : Prog isa) (f : String → Prog isa → Prog isa := fun _ c => c) : Prog isa :=
  .seq (vtab M inv 15 f) <| .seq (.block [.xop (.movq .xmm10 .rsi)]) <| .seq (first M) <| .seq (.block (WinCfg.addConst 9 KS DG (2 ^ 525 - 1) ++ ([.mov .r10 (.reg .rdi), .alu .add .r10 (.imm (BitVec.ofNat 32 KB))] : List Instr))) <|
  .seq (.loop (step f) .ne) <| .seq (.block (out1 9 SLOTS .avx2)) <| .seq (toW M) <|
  fprogB M [.mul RX RX RZ, .mul S1 RZ RZ, .mul RZ S1 RZ]

end VG.Impl.Fe48.X86_64.P521.Avx2
