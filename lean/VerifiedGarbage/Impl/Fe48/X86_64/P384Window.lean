module

public import VerifiedGarbage.Impl.Fe48.X86_64.P384Code
public import VerifiedGarbage.Impl.Weierstrass.X86_64.WinJacA
public import VerifiedGarbage.Impl.Weierstrass.X86_64.WinJacOdd

/-!
# P-384 on x86-64 with AVX512_IFMA: scalar multiplication by odd 5-bit windows

`vwindow` is `JacWinCfg.windowO` (`Impl/Weierstrass/X86_64/WinJacOdd.lean`)
with the accumulator in vectors (`P384.lean`), and a table of affine points,
not in Montgomery's form, that the vectors make too (`vtab`): `2 P` is added
to `P`, then to each sum, with one `Z` for both (co-Z additions, `tadd`), and
one inversion gives every sum's `Z⁻¹`, the last sum first (`tback`).
-/

@[expose] public section

namespace VG.Impl.Fe48.X86_64.P384

open VG.Impl.Rsa.X86_64.CrtIfma (at_)
open VG VG.X86_64 VG.Impl.Mont VG.Impl.Mont.X86_64 VG.Impl.Weierstrass VG.Impl.Weierstrass.X86_64

/-- Where the vectors' slots and the constants are in the working space. -/
def SLOTS : Nat := 2240
def KB : Nat := 3296

/-- `ymm0`–`ymm7` squared. -/
def sqr4 : Prog isa := .call "vg_p384_sqr4_ifma" (.block (carI ++ sqrI))
/-- `ymm0`–`ymm7` by `ymm8`–`ymm15`. -/
def mul4 : Prog isa := .call "vg_p384_mul4_ifma" (.block (car2I ++ mulI))

/-- The accumulator doubled. -/
def dbl : Prog isa :=
  .seq sqr4 <| .seq (.block (dbl1 SLOTS)) <| .seq sqr4 <| .seq (.block (dbl2 SLOTS)) <| .seq sqr4 (.block (dbl3 SLOTS))

/-- The entry in its slot added to the accumulator. -/
def add : Prog isa :=
  .seq (.block (add1 SLOTS)) <| .seq mul4 <| .seq (.block (add2 SLOTS)) <| .seq mul4 <| .seq (.block (add3 SLOTS)) <|
  .seq mul4 <| .seq (.block (add4 SLOTS)) <| .seq mul4 (.block (add5 SLOTS))

/-- Where limb `i` of lane `l` of slot `f` is. -/
def la (f l i : Nat) : Nat := SLOTS + (256 * f + 32 * i) + 8 * l

/-- Three words at `a` as four limbs of 48 bits, at `o` and each 32 bytes on (`r9 = 2^48 - 1`). -/
def split3 (a o : Nat) : List Instr :=
  [.mov .rax (.mem (sc a)), .mov .rcx (.mem (sc (a + 8))), .mov .rdx (.mem (sc (a + 16))),
    .mov .r8 (.reg .rax), .alu .and .r8 (.reg .r9), .store (sc o) .r8,
    .shift .shr .rax 48, .mov .r8 (.reg .rcx), .shift .shl .r8 16, .alu .or .rax (.reg .r8), .alu .and .rax (.reg .r9),
    .store (sc (o + 32)) .rax,
    .shift .shr .rcx 32, .mov .r8 (.reg .rdx), .shift .shl .r8 32, .alu .or .rcx (.reg .r8), .alu .and .rcx (.reg .r9),
    .store (sc (o + 64)) .rcx, .shift .shr .rdx 16, .store (sc (o + 96)) .rdx]

/-- The six words at `a` as limbs into lane `l` of the entry's slot. -/
def limbs6 (a l : Nat) : List Instr :=
  [.mov .r9 (.imm (-1)), .shift .shr .r9 16] ++ split3 a (la SE l 0) ++ split3 (a + 24) (la SE l 4)

/-- The words of `x` and `y` at `a` as limbs into lanes 0 and 1 of the entry's slot. -/
def entry (a : Nat) : List Instr :=
  [.mov .r9 (.imm (-1)), .shift .shr .r9 16] ++ split3 a (la SE 0 0) ++ split3 (a + 24) (la SE 0 4) ++
  split3 (a + 48) (la SE 1 0) ++ split3 (a + 72) (la SE 1 4)

/-- `r10` at the constants. -/
def ptr : List Instr := [.mov .r10 (.reg .rdi), .alu .add .r10 (.imm (BitVec.ofNat 32 KB))]

/-- After the square of the first entry `(x, y, 0, 1)`: the accumulator. -/
def set1 (base : Nat) : List Instr := limbs [mk 28 2, mk 30 4, mk 31 8] fun i =>
  [lds base 16 SE i, prm 17 16 0 0 0 0, pxr 18, psb 17 18 17, prm 19 16 3 3 3 3, bl 17 19 31, sts base SA i 17,
   prm 20 i 0 0 0 0, psb 21 20 19, pad 22 21 21, pad 21 21 22, pad 21 21 21, prm 22 16 1 1 1 1, pad 22 22 22, pad 23 22 19,
   bl 21 22 28, bl 21 20 30, bl 21 23 31, sts base SB i 21]

/-- `(4 X, 8 Y, 2 Z, 2 Z)`. -/
def out1 (base : Nat) : List Instr := limbs [mk 29 1, mk 30 2] fun i =>
  [lds base 16 SA i, prm 16 16 2 2 2 2, pxr 17, psb 17 17 16, pad 17 17 17, pad 17 17 17, lds base 18 SB i, prm 19 18 3 3 3 3,
   prm 20 18 1 1 1 1, psb 19 19 20, pad i 19 19, pad 20 20 20, pad 20 20 20, bl i 17 29, bl i 20 30]

/-- `ymm0`–`ymm7` into slot `f`. -/
def save (f : Nat) : List Instr := (List.range 8).map fun i => sts SLOTS f i i

/-- The entry's slot zero. -/
def zeroE : List Instr := pxr 0 :: (List.range 8).map fun i => sts SLOTS SE i 0

/-- The constants as a number. -/
def knum : Nat := kwords.foldr (fun w a => w + 2 ^ 64 * a) 0

/-- The first entry as the accumulator. -/
def first (K : JacWinCfg) : Prog isa :=
  .seq (.block (ptr ++ zeroE ++ entry K.tbl ++
    [.mov32 .rax (.imm 1), .store (sc (la SE 3 0)) .rax] ++ (List.range 8).map fun i => lds SLOTS i SE i)) <|
  .seq sqr4 <|
  .block (set1 SLOTS ++ [.alu32 .xor .rax (.reg .rax), .store (sc (la SE 3 0)) .rax, .mov32 .rbx (.imm (BitVec.ofNat 32 (K.J - 1)))])

/-- Iteration `j = rbx - 1`: `R = 32 R + [d_j]P`. The entry is made first, so that its words are in memory when the
addition loads them. -/
def step (K : JacWinCfg) : Prog isa :=
  .seq (.block ([.alu .sub .rbx (.imm 1)] ++ K.digitO ++ K.selectA)) <|
  .seq (.block K.tc.negY) <|
  .seq (.block (entry K.E.x ++ ptr ++ load SLOTS ++ [.mov32 .r11 (.imm 5)])) <|
  .seq (.loop (.seq dbl (.block [.alu .sub .r11 (.imm 1)])) .ne) <|
  .seq add (.block [.alu .test .rbx (.reg .rbx)])

/-- The odd limbs of lane `l` of slot `ST` as words, and what is above them in `r14`. -/
def packO (l : Nat) : List Instr :=
  [.mov .rax (.mem (sc (la ST l 1))), .mov .rcx (.mem (sc (la ST l 3))), .mov .rdx (.mem (sc (la ST l 5))), .mov .r14 (.mem (sc (la ST l 7))),
    .mov .r8 (.reg .rax), .shift .shl .r8 48, .shift .shr .rax 16, .mov .r9 (.reg .rcx), .shift .shl .r9 16, .shift .shr .rcx 48,
    .mov .r10 (.reg .rdx), .shift .shl .r10 48, .alu .or .r10 (.reg .rcx), .shift .shr .rdx 16,
    .mov .r11 (.reg .r14), .shift .shl .r11 16, .shift .shr .r14 48]

/-- Its even limbs as words. -/
def packE (l : Nat) : List Instr :=
  [.mov .r8 (.mem (sc (la ST l 0))), .mov .r9 (.mem (sc (la ST l 2))), .mov .r10 (.reg .r9), .shift .shl .r9 32, .shift .shr .r10 32,
    .mov .r11 (.mem (sc (la ST l 4))), .mov .r12 (.mem (sc (la ST l 6))), .mov .r13 (.reg .r12), .shift .shl .r12 32, .shift .shr .r13 32]

/-- The limbs of lane `l` of slot `ST`, below `2^49`, reduced into the words at `o`. -/
def pack (M : Mod) (l o : Nat) : List Instr :=
  packO l ++ stores [.r8, .rax, .r9, .r10, .rdx, .r11] o ++ packE l ++
  chain .add .adc [.r8, .r9, .r10, .r11, .r12, .r13] o ++ [.alu .adc .r14 (.imm 0)] ++
  csub M [.r8, .r9, .r10, .r11, .r12, .r13] .r14 ++ stores [.r8, .r9, .r10, .r11, .r12, .r13] o

/-- `R` from the accumulator, in Montgomery's form (`r2 = R² mod p`). -/
def outR (K : JacWinCfg) (r2 : Nat) : Prog isa :=
  .seq (.block (out1 SLOTS ++ carI ++ save ST ++ [.vop .vzeroupper] ++ pack K.M 0 K.R.x ++ pack K.M 1 K.R.y ++
    pack K.M 2 K.R.z ++ setConst K.M.n K.D.y r2))
    (fprogB K.M [.mul K.R.x K.R.x K.D.y, .mul K.R.y K.R.y K.D.y, .mul K.R.z K.R.z K.D.y])

/-- The blocks' constants. -/
def consts : Prog isa := .call "vg_p384_consts_ifma" (.block (setConst kwords.length KB knum))

/-- `rdx` at byte `o + 256 rbx` of the working space. -/
def tptr (o : Nat) : List Instr :=
  [.mov .rdx (.reg .rbx), .shift .shl .rdx 8, .alu .add .rdx (.reg .rdi), .alu .add .rdx (.imm (BitVec.ofNat 32 o))]

/-- Slot `ST` to where `rdx` is. -/
def tput : List Instr := (List.range 8).flatMap fun i => [lds SLOTS 16 ST i, .evStore (at_ .rdx (32 * i)) (v 16)]

/-- Slot `ST` from where `rdx` is. -/
def tget : List Instr := (List.range 8).flatMap fun i => [.evLoad (v 16) (at_ .rdx (32 * i)), sts SLOTS ST i 16]

/-- `2 P` and `P` with one `Z`, from `(x, y, 0, 1)`. -/
def tdbl : Prog isa :=
  .seq sqr4 <| .seq (.block (tdbl1 SLOTS)) <| .seq mul4 <| .seq (.block (tdbl2 SLOTS)) <| .seq mul4 (.block (tdbl3 SLOTS))

/-- `2 P` and the next sum. -/
def tadd : Prog isa := .seq mul4 <| .seq (.block (tadd1 SLOTS)) <| .seq mul4 (.block (tadd2 SLOTS))

/-- The sums `3 P`, `5 P`, …, of which there are `n`, each as `[X, Y, u, _]` where its `Z` is the one before's times `u`,
256 bytes each from `K.tbl`. -/
def tfwd (K : JacWinCfg) (n : Nat) : Prog isa :=
  .seq (.block ((List.range 8).map fun i => lds SLOTS i SE i)) <| .seq tdbl <| .seq (.block [.alu32 .xor .rbx (.reg .rbx)]) <|
  .loop (.seq tadd (.block (tptr K.tbl ++ tput ++ [.alu .add .rbx (.imm 1), .alu .cmp .rbx (.imm (BitVec.ofNat 32 n))]))) .ne

/-- The two coordinates at `D` to entry `rbx + 2` of the table. -/
def tent (K : JacWinCfg) : List Instr :=
  [.mov .rdx (.reg .rbx), .shift .shl .rdx 8, .mov .rax (.reg .rbx), .shift .shl .rax 4, .alu .sub .rdx (.reg .rax),
    .alu .add .rdx (.reg .rdi), .alu .add .rdx (.imm (BitVec.ofNat 32 (K.ent 2 0)))] ++
  (List.range 12).flatMap fun i => [.mov .rax (.mem (sc (K.D.x + 8 * i))), .store (at_ .rdx (8 * i)) .rax]

/-- A sum in affine coordinates. -/
def taff : Prog isa := .seq (.block (tback1 SLOTS)) <| .seq mul4 <| .seq (.block (tback2 SLOTS)) mul4

/-- The sums in affine coordinates, the last first, from the inverse of the last's `Z` in lane 0 of slot `SE`. The entry
of a sum is written over sums that were already read. -/
def tback (K : JacWinCfg) (n : Nat) : Prog isa :=
  .seq (.block [.mov32 .rbx (.imm (BitVec.ofNat 32 n))]) <|
  .loop (.seq (.block ([.alu .sub .rbx (.imm 1)] ++ ptr ++ tptr K.tbl ++ tget)) <| .seq taff <|
    .block (carI ++ save ST ++ [.vop .vzeroupper] ++ pack K.M 0 K.D.x ++ pack K.M 1 K.D.y ++ tent K ++ [.alu .test .rbx (.reg .rbx)])) .ne

/-- The table of `P`, `3 P`, …, `(2 n + 1) P` in affine coordinates and not in Montgomery's form (`ri = R⁻¹ mod p`). -/
def vtab (K : JacWinCfg) (n : Nat) (inv : Prog isa) (ri : Nat) : Prog isa :=
  .seq (.block (setConst K.M.n K.D.y 1)) <|
  .seq (fprogB K.M [.mul K.R.x K.P.x K.D.y, .mul K.R.y K.P.y K.D.y]) <| .seq consts <|
  .seq (.block (ptr ++ zeroE ++ entry K.R.x ++ [.mov32 .rax (.imm 1), .store (sc (la SE 3 0)) .rax])) <| .seq (tfwd K n) <|
  .seq (.block (tz SLOTS ++ carI ++ save ST ++ [.vop .vzeroupper] ++ pack K.M 0 K.R.z)) <|
  .seq inv <| .seq (.block (setConst K.M.n K.D.y ri)) <| .seq (fprogB K.M [.mul K.E.x K.E.x K.D.y]) <| .seq consts <|
  .seq (.block (limbs6 K.E.x 0)) <| .seq (tback K n) (.block (copy 12 (K.ent 1 0) K.R.x))

/-- `[k]P` into `R`, in projective coordinates. -/
def vwindow (K : JacWinCfg) (inv : Prog isa) (r2 ri : Nat) : Prog isa :=
  .seq (vtab K 15 inv ri) <| .seq (first K) <| .seq (.loop (step K) .ne) <| .seq (outR K r2) <|
  .seq (.block K.tc.outFix) (coldB K.coldFn K.M K.tc.outOps)

end VG.Impl.Fe48.X86_64.P384
