module

public import VerifiedGarbage.Impl.Rsa.PPC64LE.KeyWs
public import VerifiedGarbage.Impl.Bignum.PPC64LE.Precompute

/-!
# Division by words for the RSA key checks on PPC64LE

`divW a r m t sv`: `[r] := [a] mod [m]` for a divisor of `wd = w / 4` words
of 64 bits (`w` digits of 32 bits for the working space's numbers, a
multiple of 4), by long division a word at a time (Knuth, TAOCP vol. 2,
§4.3.1, Algorithm D), with `vg_rsa_public_precompute`'s word step
(`Precompute.wordStepU`): `[r] := ([r] 2^64 + u) mod [m]` for each of
`[a]`'s words `u` below `j₀`, most significant first, from `[r]` its words from `j₀` on.

The step needs the divisor normalized: `P = 2^z`, `d'` and `d'ₗ`, the top two
words of `[m] P`, are computed for any top word that is not zero
(`Precompute.norm`, by masks), then the reciprocal `v` of `d'` by restoring
division (`Precompute.recip`), all in the temporary `[t]`. Both run a fixed
number of steps, whatever the divisor.

The step uses the nonvolatile `r14`–`r18`, `r20` and `r22`, saved in the
array `sv` and restored. `[r]`'s `w` digits are zeroed first
(`Precompute.zeroWords`). Then `r5` holds `[r]`'s address, `r10` `[m]`'s,
`r9` `[t]`'s, `r11` `w / 2`, `r8` the address of the word `u` and `r4` the
steps left. Every address and count depends only on `w` and the base: none on
the numbers.
-/

@[expose] public section

namespace VG.Impl.Rsa.PPC64LE.KeyDiv

open VG.PPC64LE VG.Impl.Rsa.PPC64LE.Keys
open VG.Impl.Bignum.PPC64LE.Precompute (norm recip wordStepU zeroWords)

/-- `r14`–`r18`, `r20` and `r22` into the array `sv`. -/
def save (sv : Nat) : List Instr :=
  ptr .r5 sv ++ [.store .d .r14 .r5 0, .store .d .r15 .r5 8, .store .d .r16 .r5 16, .store .d .r17 .r5 24,
    .store .d .r18 .r5 32, .store .d .r20 .r5 40, .store .d .r22 .r5 48]

/-- And back. -/
def restore (sv : Nat) : List Instr :=
  ptr .r5 sv ++ [.load .d .r14 .r5 0, .load .d .r15 .r5 8, .load .d .r16 .r5 16, .load .d .r17 .r5 24,
    .load .d .r18 .r5 32, .load .d .r20 .r5 40, .load .d .r22 .r5 48]

/-- `[m]`'s top word (`w / 4 - 1`) plus 1 if it is zero (`(x | -x)`'s top
bit is set exactly for `x ≠ 0`), so that it never is: the divisor is
unchanged unless its top word is zero. -/
def fixTop (m : Nat) : List Instr :=
  ptr .r10 m ++ [.lsr .d .r11 .r29 1, .lsl .r12 .r11 2, .add .r12 .r12 .r10, .subi .r12 .r12 8, .load .d .r0 .r12 0,
    .li .r3 0, .sub .r3 .r3 .r0, .logic .or .r3 .r3 .r0, .lsr .d .r3 .r3 63, .li .r6 1, .logic .xor .r3 .r3 .r6,
    .add .r0 .r0 .r3, .store .d .r0 .r12 0]

/-- `r10 :=` `[m]`'s address, `r9 :=` `[t]`'s, `r11 := w / 2`. -/
def normSetup (m t : Nat) : List Instr := ptr .r10 m ++ ptr .r9 t ++ [.lsr .d .r11 .r29 1]

/-- `r10 :=` `[m]`'s address, `r9 :=` `[t]`'s, and `dw` sets `r11 := 2 D`
for a divisor of `D` words. -/
def normSetupG (m t : Nat) (dw : List Instr) : List Instr := ptr .r10 m ++ ptr .r9 t ++ dw

/-! ## The dividend's length

The dividend `[a]` has `X` words: its `2 wd` (`top = none`), or `wd + k` (`top = some k`), the
words above them zero. The remainder starts as its `wd - 1` words from `j₀ = X - wd + 1` on, below
the divisor, and the steps bring down its words `j₀ - 1` to 0. -/

/-- `r6 +=` the bytes of `j₀` words, `j₀ = wd + 1` or `k + 1`, `w = 4 wd` in `r29`. -/
def srcOff : Option Nat → List Instr
  | none => [.lsl .r0 .r29 1, .add .r6 .r6 .r0, .addi .r6 .r6 8]
  | some k => [.addi .r6 .r6 (8 * (k + 1))]

/-- `r5 :=` `[r]`'s address, `r6 :=` that of `[a]`'s word `j₀`, `r8 := 2 (wd - 1)` digits. -/
def seedSetup (top : Option Nat) (a r : Nat) : List Instr :=
  ptr .r5 r ++ ptr .r6 a ++ srcOff top ++ [.lsr .d .r8 .r29 1, .subi .r8 .r8 2]

/-- `[r]`'s low `wd - 1` words: `[a]`'s from `j₀` on. -/
def seed (top : Option Nat) (a r : Nat) : Prog isa := .seq (.block (seedSetup top a r)) (countLoop .r8 copyBody)

/-- `r8 +=` the bytes of `j₀ - 1` words, `r4 := j₀`, from `r11 = 2 wd`. -/
def stepsCount : Option Nat → List Instr
  | none => [.lsl .r0 .r11 2, .add .r8 .r8 .r0, .lsr .d .r4 .r11 1, .addi .r4 .r4 1]
  | some k => [.addi .r8 .r8 (8 * k), .li .r4 (k + 1)]

/-- `r5 := [r]`'s address, `r8 :=` the address of `[a]`'s word `j₀ - 1`, `r4 := j₀` steps. -/
def stepsSetup (top : Option Nat) (a r : Nat) : List Instr :=
  ptr .r5 r ++ ptr .r8 a ++ stepsCount top

/-- `r5 := [r]`'s address, `aw` sets `r4 :=` the dividend's words `A`, and
`r8 :=` the address of its top word: the steps from a remainder of zero. -/
def stepsSetupG (a r : Nat) (aw : List Instr) : List Instr :=
  ptr .r5 r ++ ptr .r8 a ++ aw ++ [.lsl .r0 .r4 3, .add .r8 .r8 .r0, .subi .r8 .r8 8]

/-- A step, then, with the quotient (`q`), its digit `q̂` (`r18`) less the
add-back's borrow (`r12`, `-1` or `0`) over the dividend's word it brought
down; then `u`'s address a word down and a step less. -/
def stepG (q : Bool) : Prog isa :=
  .seq wordStepU (.block ((if q then [.add .r0 .r18 .r12, .store .d .r0 .r8 0] else []) ++
    [.subi .r8 .r8 8, .subi .r4 .r4 1]))

/-- A step without the quotient. -/
def step : Prog isa := stepG false

/-- The registers saved and `[r]` zeroed. -/
def prepA (r sv : Nat) : Prog isa :=
  seqs [.block (save sv), .block (ptr .r14 r ++ [.addi .r11 .r29 0]), zeroWords]

/-- The divisor and the temporary, and the steps' registers. -/
def prepB (top : Option Nat) (a r m t : Nat) : Prog isa :=
  seqs [.block (normSetup m t), norm, recip, .block (stepsSetup top a r)]

/-- `[r] := [a] mod [m]`, for `[m]`'s top word not zero, through `[t]` and the
save area `sv`, the dividend's words `top`'s. -/
def divW (a r m t sv : Nat) (top : Option Nat := none) : Prog isa :=
  seqs [prepA r sv, seed top a r, prepB top a r m t, .loop step (.nonzero .d .r4), .block (restore sv)]

/-- `[r] := [a] mod [m]` and, with `q`, `[a] :=` the quotient, for `[m]` of
`D` words (`dw`: `r11 := 2 D`) whose top word is not zero, `[a]` of `A`
words (`aw`: `r4 := A`) brought down from a remainder of zero, and `[r]` of
`w / 2 ≥ D + 1` words, through `[t]` and the save area `sv`: `divW`'s steps
(`stepG`). -/
def divG (q : Bool) (a r m t sv : Nat) (dw aw : List Instr) : Prog isa := seqs [prepA r sv,
  .block (normSetupG m t dw), norm, recip, .block (stepsSetupG a r aw), .loop (stepG q) (.nonzero .d .r4),
  .block (restore sv)]

/-- `[r] := [a] mod [m]` and `[a] :=` the quotient. -/
def divQ (a r m t sv : Nat) (dw aw : List Instr) : Prog isa := divG true a r m t sv dw aw

/-! ## As functions

`divW` as an internal function for every caller, on arrays 0–4 of a base
`r31` that the caller moves up to array `j` and back: the save area `j`, the
remainder `j + 1`, the divisor `j + 2`, the temporary `j + 3` and the dividend
`j + 4`. The link register is kept in `r24`, which `divW` does not write: its
callers save `r24` on entry and restore it on exit, and use it for nothing else. -/

/-- `vg_rsa_key_div_w` (`top = none`) and `vg_rsa_key_div_w1` (`top = some 1`). -/
def divWFn (top : Option Nat) : Prog isa := divW 4 1 2 3 0 top

/-- The function's name for `top`. -/
def divWName : Option Nat → String
  | none => "vg_rsa_key_div_w"
  | some k => s!"vg_rsa_key_div_w{k}"

/-- `divW (j + 4) (j + 1) (j + 2) (j + 3) j top`, by a call of the function. -/
def divWCall (j : Nat) (top : Option Nat := none) : Prog isa :=
  .seq (.block [.li .r0 j, .mul .r0 .r0 .r30, .add .r31 .r31 .r0, .mflr .r24]) <|
  .seq (.call (divWName top) (divWFn top)) (.block [.mtlr .r24, .li .r0 j, .mul .r0 .r0 .r30, .sub .r31 .r31 .r0])

end VG.Impl.Rsa.PPC64LE.KeyDiv
