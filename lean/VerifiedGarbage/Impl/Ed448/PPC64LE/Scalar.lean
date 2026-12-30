module

public import VerifiedGarbage.Impl.X448.PPC64LE
public import VerifiedGarbage.Impl.Ed25519.PPC64LE.Scalar
public import VerifiedGarbage.Spec.Ed448

/-!
# Ed448 on PPC64LE: scalars modulo `L`

`vg_ed448_scalar_reduce(out = r3, wide = r4, scratch = r5)` and
`vg_ed448_scalar_mul_add(out = r3, r = r4, k = r5, s = r6, scratch = r7)`.

The reduction folds the input into a remainder `r < L` a 64-bit word at a
time, from the top, as Ed25519's does on this target
(`Impl/Ed25519/PPC64LE/Scalar.lean`). With `L = 2⁴⁴⁶ - c`, `c < 2²²⁴`, the
next word `w` gives `v = 2⁶⁴ r + w = h 2⁴⁴⁶ + l`, and `x = l + h c` is below
`2L` and congruent to it. Then `x + c` reaches `2⁴⁴⁶` exactly when `x ≥ L`,
and less `2⁴⁴⁶` it is `x - L`; if it does not, `c` is taken away again, under
a mask. The remainder stays in registers and is stored at `SR` at the end.
The bytes above the input's last whole word are its first remainder.

Multiply-add reduces `k`, `s` and `r` modulo `L` into `SK`, `SS` and `SA`,
multiplies the first two with X448's rows (its field multiplication without
the reduction, into X448's `ACC`), adds the third, and reduces the 112 bytes
of the sum, copied to `WIDE`.

The working space's base is in `r6`. The nonvolatile registers the functions
use are saved at `SAVE`; the pointers stay in nonvolatile registers (`r14`,
`r17`, `r26`, `r27`), which are never stored. The only branches are on the
counter of bytes, and every address is a pointer plus a constant or that
counter, so only the pointers can affect timing.
-/

@[expose] public section

namespace VG.Impl.Ed448.PPC64LE

open VG.PPC64LE
open VG.Impl.X448.PPC64LE (pass zeroAcc row addSrc ldSrc ACC)
open VG.Impl.Ed25519.PPC64LE (movImm64)

/-! ## The layout of the working space -/

/-- The remainder of a reduction, and the sum of verification's check that a
scalar is below `L`. -/
def SR : Nat := 0
def SD : Nat := 56
/-- The reduced `k`, `s` and `r` of multiply-add. -/
def SK : Nat := 112
def SS : Nat := 168
def SA : Nat := 224
/-- The bytes of `k s + r`. -/
def WIDE : Nat := 280
/-- Where the functions save the nonvolatile registers. -/
def SAVE : Nat := 1064

/-! ## A scalar below `L` -/

/-- Word `k` of `2⁴⁴⁸ - 1 - L`. -/
def scalarComplement (k : Nat) : Nat := 2 ^ 32 - 1 - Spec.Ed448.L / 2 ^ (32 * k) % 2 ^ 32

/-- Word `k` of the remainder at `o` plus that of the complement, which `lis`
and `ori` build and `rlwinm` zero-extends. -/
def scalarSubtractSrc (o k : Nat) : List Instr :=
  [.load .w .r7 .r6 (o + 4 * k), .lis .r5 (BitVec.ofNat 16 (scalarComplement k / 2 ^ 16)),
    .ori .r5 .r5 (BitVec.ofNat 16 (scalarComplement k)), .rotr .w .r5 .r5 0, .add .r7 .r7 .r5]

/-! ## One word -/

/-- The words of `c = 2⁴⁴⁶ - L`, which `r28`–`r31` hold. -/
def cWord (k : Nat) : BitVec 64 := BitVec.ofNat 64 ((2 ^ 446 - Spec.Ed448.L) / 2 ^ (64 * k))

/-- The next word from the top, at `r14 + r15 - 8`, into `r19`. -/
def scalarLoad : List Instr := [.subi .r15 .r15 8, .add .r18 .r14 .r15, .load .d .r19 .r18 0]

/-- From `r = (r₀, …, r₆)` in `r3`, `r4`, `r5`, `r7`, `r8`, `r10`, `r11` and
`w` in `r19`: `h = r₆ 2² | r₅ >> 62` (`r12`), and
`l = (w, r₀, …, r₄, r₅ mod 2⁶²)` in `r`'s registers. -/
def foldPrep : List Instr :=
  [.lsr .d .r12 .r10 62, .lsl .r11 .r11 2, .logic .or .r12 .r12 .r11,
    .lsl .r11 .r10 2, .lsr .d .r11 .r11 2, .addi .r10 .r8 0, .addi .r8 .r7 0, .addi .r7 .r5 0,
    .addi .r5 .r4 0, .addi .r4 .r3 0, .addi .r3 .r19 0]

/-- The low words of `h c` added. -/
def foldLow : List Instr :=
  [.mul .r18 .r12 .r28, .addc .r3 .r3 .r18, .mul .r18 .r12 .r29, .adde .r4 .r4 .r18,
    .mul .r18 .r12 .r30, .adde .r5 .r5 .r18, .mul .r18 .r12 .r31, .adde .r7 .r7 .r18,
    .addze .r8 .r8, .addze .r10 .r10, .addze .r11 .r11]

/-- The high words of `h c` added. -/
def foldHigh : List Instr :=
  [.mulhu .r18 .r12 .r28, .addc .r4 .r4 .r18, .mulhu .r18 .r12 .r29, .adde .r5 .r5 .r18,
    .mulhu .r18 .r12 .r30, .adde .r7 .r7 .r18, .mulhu .r18 .r12 .r31, .adde .r8 .r8 .r18,
    .addze .r10 .r10, .addze .r11 .r11]

/-- `x + c`. -/
def foldAddC : List Instr :=
  [.addc .r3 .r3 .r28, .adde .r4 .r4 .r29, .adde .r5 .r5 .r30, .adde .r7 .r7 .r31,
    .addze .r8 .r8, .addze .r10 .r10, .addze .r11 .r11]

/-- Bit 446 taken off, and the mask `r12`: zero if it was 1, else all ones. -/
def foldMask : List Instr :=
  [.lsr .d .r12 .r11 62, .subi .r12 .r12 1, .lsl .r11 .r11 2, .lsr .d .r11 .r11 2]

/-- `c` taken away under the mask. -/
def foldSubC : List Instr :=
  [.logic .and .r18 .r28 .r12, .subc .r3 .r3 .r18, .logic .and .r18 .r29 .r12, .sube .r4 .r4 .r18,
    .logic .and .r18 .r30 .r12, .sube .r5 .r5 .r18, .logic .and .r18 .r31 .r12, .sube .r7 .r7 .r18,
    .li .r18 0, .sube .r8 .r8 .r18, .sube .r10 .r10 .r18, .sube .r11 .r11 .r18]

/-- From the remainder `r < L` and the next word `w` in `r19`: `(2⁶⁴ r + w) mod L`. -/
def wordFold : List Instr := foldPrep ++ foldLow ++ foldHigh ++ foldAddC ++ foldMask ++ foldSubC

def scalarWord : List Instr := scalarLoad ++ wordFold

/-- The other words of the first remainder, which is in `r3`, and `c`. -/
def scalarInit : List Instr :=
  [.li .r4 0, .li .r5 0, .li .r7 0, .li .r8 0, .li .r10 0, .li .r11 0] ++ movImm64 .r28 (cWord 0) ++
    movImm64 .r29 (cWord 1) ++ movImm64 .r30 (cWord 2) ++ movImm64 .r31 (cWord 3)

/-- The remainder, into `SR`. -/
def scalarStore : List Instr :=
  [.store .d .r3 .r6 SR, .store .d .r4 .r6 (SR + 8), .store .d .r5 .r6 (SR + 16), .store .d .r7 .r6 (SR + 24),
    .store .d .r8 .r6 (SR + 32), .store .d .r10 .r6 (SR + 40), .store .d .r11 .r6 (SR + 48)]

/-- The integer at `r14` modulo `L`, into `SR`: its `r15 > 0` low bytes, a
multiple of eight, and those above them in `r3`. -/
def scalarEngine : Prog isa :=
  .seq (.block scalarInit) (.seq (.loop (.block scalarWord) (.nonzero .d .r15)) (.block scalarStore))

/-- The `n mod 8` bytes above the last whole word of the `n` at `r14`, into `r3`. -/
def scalarTop (n : Nat) : List Instr :=
  .li .r3 0 :: (List.range (n % 8)).flatMap fun i =>
    [.lsl .r3 .r3 8, .lbz .r4 .r14 (n - 1 - i), .add .r3 .r3 .r4]

/-- The `n` bytes at `r14` modulo `L`, into `SR`. The incoming link waits in
`r9`, which the reduction keeps. -/
def scalarEngineCall (n : Nat) : Prog isa :=
  .seq (.block (scalarTop n ++ [.mflr .r9, .li .r15 (8 * (n / 8))])) <|
    .seq (.call "vg_ed448_scalar_engine" scalarEngine) (.block [.mtlr .r9])

/-! ## Saving the nonvolatile registers -/

/-- The nonvolatile registers the functions change. -/
def savedRegs : List Reg := [.r14, .r15, .r16, .r17, .r18, .r19, .r26, .r27, .r28, .r29, .r30, .r31]

def scalarSave (base : Reg) : List Instr :=
  (List.range 12).map fun i => .store .d (savedRegs.getD i .r14) base (SAVE + 8 * i)

def scalarRestore : List Instr :=
  (List.range 12).map fun i => .load .d (savedRegs.getD i .r14) .r6 (SAVE + 8 * i)

/-! ## The output -/

def packStep (a k : Nat) : List Instr := [.load .w .r7 .r6 (a + 4 * k), .store .w .r7 .r14 (4 * k)]

/-- The `n` words at `a` to the bytes at `r14`. -/
def packWords (a n : Nat) : List Instr := (List.range n).flatMap (packStep a)

/-- The remainder at `a` as the 57 bytes at `r14`: its fourteen words and a zero byte. -/
def packScalar (a : Nat) : List Instr := packWords a 14 ++ [.li .r7 0, .stb .r7 .r14 56]

/-- The remainder at `SR` to the output (in `r27`), and the registers restored. -/
def scalarFinish : List Instr := [.addi .r14 .r27 0] ++ packScalar SR ++ scalarRestore

/-- The seven doublewords at `rs + so` to `rd + d`, through `r7`. -/
def cp7 (rs : Reg) (so : Nat) (rd : Reg) (d : Nat) : List Instr :=
  (List.range 7).flatMap fun k => [.load .d .r7 rs (so + 8 * k), .store .d .r7 rd (d + 8 * k)]

/-! ## `vg_ed448_scalar_reduce(out = r3, wide = r4, scratch = r5)` -/

def scalarReduceSetup : List Instr :=
  scalarSave .r5 ++ [.addi .r6 .r5 0, .addi .r27 .r3 0, .addi .r14 .r4 0]

def scalarReduce : Prog isa :=
  .seq (.block scalarReduceSetup) (.seq (scalarEngineCall 114) (.block scalarFinish))

/-! ## `vg_ed448_scalar_mul_add(out = r3, r = r4, k = r5, s = r6, scratch = r7)` -/

/-- The registers saved, the output's address into `r27`, `r` into `r26`, `s`
into `r17`, the working space into `r6`, and `k` into `r14`. -/
def scalarMulAddArgs : List Instr :=
  scalarSave .r7 ++ [.addi .r27 .r3 0, .addi .r26 .r4 0, .addi .r17 .r6 0, .addi .r6 .r7 0, .addi .r14 .r5 0]

/-- Reduce the input and move the result from `SR` to its slot. -/
def scalarInput (o : Nat) : Prog isa :=
  .seq (scalarEngineCall 57) (.block (cp7 .r6 SR .r6 o))

/-- `k`, `s` and `r` modulo `L` into `SK`, `SS` and `SA`. -/
def scalarInputs : Prog isa :=
  .seq (scalarInput SK) <| .seq (.block [.addi .r14 .r17 0]) <| .seq (scalarInput SS) <|
    .seq (.block [.addi .r14 .r26 0]) (scalarInput SA)

/-- The 28 limbs of the product of `SK` and `SS` at `ACC`. -/
def scalarProduct : Prog isa :=
  .seq (.block (zeroAcc ++ [.addi .r9 .r6 0, .li .r11 14])) (.loop (.block (row SK SS)) (.nonzero .d .r11))

/-- `SA` added to the product, and the sum's 112 bytes to `WIDE`. -/
def scalarSum : List Instr :=
  [.li .r8 0] ++ pass .r6 ACC (addSrc ACC SA) ++ pass .r6 (ACC + 56) (ldSrc (ACC + 56)) ++
    [.addi .r14 .r6 WIDE] ++ packWords ACC 28

def scalarMulAdd : Prog isa :=
  .seq (.block scalarMulAddArgs) <| .seq scalarInputs <| .seq scalarProduct <|
    .seq (.block scalarSum) <| .seq (scalarEngineCall 112) (.block scalarFinish)

end VG.Impl.Ed448.PPC64LE
