module

public import VerifiedGarbage.Impl.Fe48.X86_64.P521KCode
public import VerifiedGarbage.Impl.Fe48.X86_64.P384LanesK
public import VerifiedGarbage.Impl.Fe48.X86_64.P521Window

/-!
# P-521 on x86-64 with AVX512_IFMA: `[k]P` by the six-base comb

The bases `P_v = 2^(87 v) P` (`v < 6`) from 435 doublings in the slope plane, one table of the 32 points
`P_5 ± P_4 ± … ± P_0` (as `x` and `2 y` at a common scale), and a chain of 87 steps `R ← 2 R + T_c` from `R = 2 P`,
each column's entry chosen by its six bits of `u = (k + 2^522 - 1 - 2^88) / 2` (`k` the odd scalar). Elements are four
lanes of 11 limbs in 352-byte slots; every block of linear combinations is a loop over the limbs (`LanesK.loopBody`),
with the biases that keep its limbs from below zero taken from a slot of constants (`CS`); every product is
`P521K.mulKLit` through slots, after the carries its factors need (`P521K.mlW`). The steps are a generator's
(`entSteps`, `tblSteps`, `initSteps`, `bodySteps`, `finSteps`). The digits are computed first, from the bits of
`k + 2^522 - 1 - 2^88`, into a byte a column at `MK`; the lookup reads the table's 16 elements under masks of the
digit's one-hot word.

Nothing here is trusted or proved.
-/

@[expose] public section

namespace VG.Impl.Fe48.X86_64.P521C6

open VG VG.X86_64 VG.Impl.Mont VG.Impl.Weierstrass.X86_64
open VG.Impl.Rsa.X86_64.CrtIfma (at_ vreg)
open VG.Impl.Fe48.X86_64.P521K (ldA11 ldB11 stR11 stS11 carA mulKLit kwordsK)

/-- What a sum of two slots `a` and `b` computes: `a + b`, `b - a` or `2 b - a`. -/
inductive SumK
  | add | sub | dsub
  deriving DecidableEq

/-- A step of the comb: a linear block (its input places and outputs), a product of slots (bytes; the result left in
`ymm0`–`ymm10` where `o` is 0), carrying either factor first, a carry of a slot into a slot, or a sum
(`SumK`) of the slots `a` and `b` into the slot `o`, with `c` times the bias added. -/
inductive Step
  | lin (ins : List Nat) (outs : List Lanes.OutV)
  | mul (ca cb : Bool) (a b o : Nat)
  | car (a o : Nat)
  | sum (k : SumK) (c a b o : Nat)

/-- A block's own masks, in `k6` and `k7` (none where it is 16). -/
def kpre (m6 m7 : Nat) : List Instr :=
  (if m6 < 16 then LanesK.setK .k6 m6 else []) ++ (if m7 < 16 then LanesK.setK .k7 m7 else [])

/-- A linear block as a loop over the 11 limbs, through `r11`, counted in `rcx`. -/
def loopLin (ins : List Nat) (outs : List Lanes.OutV) : Prog isa :=
  .seq (.block (kpre (LanesK.loopM6 0 0 0 ins outs) (LanesK.loopM7 0 0 0 ins outs) ++
      [.lea .r11 (at_ .rdi 0), .mov32 .rcx (.imm 11)]))
    (.loop (.block (LanesK.loopBody 0 0 0 ins outs ++ [.alu .add .r11 (.imm 32), .alu .sub .rcx (.imm 1)])) .ne)

/-- Pointers to the working space. -/
def leaL : List (Reg × Nat) → List Instr := List.map fun p => .lea p.1 (at_ .rdi p.2)

def prodLeas (sq : Bool) (a b o : Nat) : List (Reg × Nat) :=
  (if a = 0 then [] else [(.r8, a)]) ++ (if a = 0 ∨ sq = true then [] else [(.r9, b)]) ++ (if o = 0 then [] else [(.rdx, o)])

/-- A carry (`sq`, of the slot at `a`) or a product (of the slots at `a` and `b`) by `code`, the result to the slot at
`o`: after the pointers, a function of its own, `n`, which every such step shares. -/
def prodC (n : String) (code : Prog isa) (sq : Bool) (a b o : Nat) : Prog isa :=
  if a = 0 ∧ o = 0 then code else
    .seq (.block (leaL (prodLeas sq a b o))) <| .call n <|
      .seq (.block (if a = 0 then [] else ldA11 ++ (if sq then [] else ldB11)))
        (.seq code (.block (if o = 0 then [] else stR11)))

/-- The product of `ymm0`–`ymm10` and `ymm11`–`ymm21`, a function every product calls. -/
def mulkP : Prog isa := .call "vg_p521_mulk_ifma" (.block mulKLit)

/-- A product: its factors' carries, where they need them, then `mulkP`. -/
def mlP (ca cb : Bool) : Prog isa := .seq (.block (P521K.carsW ca cb)) mulkP

/-- The name of a product's function: which factors it carries, and whether it stores its result. -/
def mulName (ca cb st : Bool) : String :=
  "vg_p521_mul" ++ (if ca then "_ca" else "") ++ (if cb then "_cb" else "") ++ (if st then "" else "_r") ++ "_ifma"

/-- The name of a carry's function: whether it stores its result. -/
def carName (st : Bool) : String := "vg_p521_carry" ++ (if st then "" else "_r") ++ "_ifma"

/-- The slot whose lane 0 holds the sums' bias. -/
def SC : Nat := 3328

/-- Limb `j` of a sum's bias, `c` times lane 0 of the slot at `SC`, added to the limb in `ymm(11 + j)`. -/
def biasI (c j : Nat) : List Instr :=
  if c = 0 then [] else
    [.evBroadcastLoad (vreg 22) (at_ .rdi (SC + 32 * j))] ++
      (if c = 3 then [.eop (.bin .vpaddq (vreg (11 + j)) (vreg (11 + j)) (vreg 22))] else []) ++
      [.eop (.shift .vpsllq (vreg 22) (vreg 22) 1), .eop (.bin .vpaddq (vreg (11 + j)) (vreg (11 + j)) (vreg 22))]

/-- Limb `j` of a sum of the limbs in `ymm(j)` and `ymm(11 + j)`, into the second. -/
def sumI (k : SumK) (c j : Nat) : List Instr :=
  (match k with
    | .add => [.eop (.bin .vpaddq (vreg (11 + j)) (vreg (11 + j)) (vreg j))]
    | .sub => [.eop (.bin .vpsubq (vreg (11 + j)) (vreg (11 + j)) (vreg j))]
    | .dsub => [.eop (.shift .vpsllq (vreg (11 + j)) (vreg (11 + j)) 1),
        .eop (.bin .vpsubq (vreg (11 + j)) (vreg (11 + j)) (vreg j))]) ++ biasI c j

/-- A sum's work on the registers. -/
def sumBody (k : SumK) (c : Nat) : List Instr := (List.range 11).flatMap (sumI k c)

def sumName (k : SumK) (c : Nat) : String :=
  "vg_p521_" ++ (match k with | .add => "add" | .sub => "sub" | .dsub => "dsub") ++ (if c = 0 then "" else toString c) ++ "_ifma"

/-- A sum of the slots at `a` and `b` into the slot at `o`: after the pointers, a function that every such sum shares. -/
def sumC (k : SumK) (c a b o : Nat) : Prog isa :=
  .seq (.block (leaL [(.r8, a), (.r9, b), (.rdx, o)]))
    (.call (sumName k c) (.block (ldA11 ++ (ldB11 ++ (sumBody k c ++ stS11)))))

/-- Its code; a product or carry after an empty block, where the proof reorders what it knows, at no cost in code. -/
def Step.progs : Step → List (Prog isa)
  | .lin ins outs => [loopLin ins outs]
  | .mul ca cb a b o => [.block [], prodC (mulName ca cb (o != 0)) (mlP ca cb) false a b o]
  | .car a o => [.block [], prodC (carName (o != 0)) (.block carA) true a 0 o]
  | .sum k c a b o => [sumC k c a b o]

/-- Programs one after the other. -/
def seqP : List (Prog isa) → Prog isa
  | [] => .block []
  | [p] => p
  | p :: r => .seq p (seqP r)

/-- Steps in order. -/
def steps (l : List Step) : Prog isa := seqP (l.flatMap Step.progs)

/-! ## The generator's steps -/

def entSteps : List Step := [
  .lin [136]
    [⟨271, [[⟨0, 0, 1, false⟩], [⟨0, 1, 2, false⟩], [⟨0, 3, 1, false⟩], []]⟩],
  .lin [271, 147]
    [⟨282, [[⟨0, 0, 1, false⟩, ⟨0, 2, 1, true⟩, ⟨1, 0, 2, false⟩], [⟨0, 1, 1, false⟩], [], []]⟩,
    ⟨293, [[⟨0, 0, 3, false⟩, ⟨0, 2, 3, false⟩], [⟨0, 1, 1, false⟩], [], []]⟩],
  .mul true true 8000 8352 8000,
  .lin [282, 271]
    [⟨304, [[⟨0, 0, 1, false⟩], [⟨1, 0, 1, false⟩], [⟨0, 1, 1, false⟩], []]⟩,
    ⟨315, [[⟨0, 0, 1, false⟩], [⟨0, 1, 1, false⟩], [⟨0, 1, 1, false⟩], []]⟩],
  .mul false false 8704 9056 8704,
  .lin [304, 147, 282]
    [⟨326, [[⟨0, 1, 3, false⟩, ⟨0, 0, 1, true⟩, ⟨1, 0, 2, false⟩], [⟨2, 0, 1, false⟩], [], []]⟩,
    ⟨337, [[⟨0, 1, 3, false⟩, ⟨0, 0, 1, true⟩, ⟨1, 0, 2, false⟩], [⟨0, 1, 3, false⟩, ⟨0, 0, 1, true⟩, ⟨1, 0, 2, false⟩], [], []]⟩],
  .mul true true 9408 9760 9408,
  .lin [326, 271, 304, 147]
    [⟨348, [[⟨0, 0, 1, false⟩], [⟨1, 1, 1, false⟩], [⟨0, 1, 2, false⟩, ⟨2, 2, 1, true⟩, ⟨3, 0, 2, false⟩], [⟨0, 1, 2, false⟩]]⟩,
    ⟨359, [[⟨2, 1, 3, false⟩, ⟨2, 0, 1, true⟩, ⟨3, 0, 2, false⟩], [⟨0, 1, 2, false⟩, ⟨2, 2, 1, true⟩, ⟨3, 0, 2, false⟩], [⟨0, 1, 2, false⟩, ⟨2, 2, 1, true⟩, ⟨3, 0, 2, false⟩], [⟨0, 1, 2, false⟩, ⟨2, 2, 1, true⟩, ⟨3, 0, 2, false⟩]]⟩],
  .mul true true 10112 10464 10112,
  .lin [348, 147]
    [⟨370, [[⟨0, 0, 1, false⟩], [⟨0, 1, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩, ⟨0, 2, 1, true⟩, ⟨1, 0, 2, false⟩]]⟩],
  .car 10816 4032]

def tblSteps : List Step := [
  .lin [205, 227, 238, 249]
    [⟨381, [[⟨0, 0, 1, false⟩], [⟨1, 0, 1, false⟩], [⟨2, 0, 1, false⟩], [⟨3, 0, 1, false⟩]]⟩,
    ⟨392, [[⟨0, 1, 1, false⟩], [⟨1, 1, 1, false⟩], [⟨2, 1, 1, false⟩], [⟨3, 1, 1, false⟩]]⟩,
    ⟨403, [[⟨0, 2, 1, false⟩], [⟨1, 2, 1, false⟩], [⟨2, 2, 1, false⟩], [⟨3, 2, 1, false⟩]]⟩,
    ⟨414, [[⟨0, 3, 1, false⟩], [⟨1, 3, 1, false⟩], [⟨2, 3, 1, false⟩], [⟨3, 3, 1, false⟩]]⟩],
  .lin [414, 403]
    [⟨425, [[⟨0, 0, 1, false⟩, ⟨1, 0, 1, false⟩], [⟨0, 1, 1, false⟩, ⟨1, 1, 1, false⟩], [⟨0, 2, 1, false⟩, ⟨1, 2, 1, false⟩], [⟨0, 3, 1, false⟩, ⟨1, 3, 1, false⟩]]⟩],
  .mul false false 11872 12224 12224,
  .mul true false 12576 12576 12928,
  .mul false false 11168 11872 11872,
  .mul false false 11520 11520 13280,
  .mul false false 13280 11520 13280,
  .mul false false 13280 11168 13280,
  .mul false false 12224 11168 12224,
  .lin [436, 403]
    [⟨458, [[⟨0, 0, 1, false⟩, ⟨1, 0, 4, false⟩], [⟨0, 1, 1, false⟩, ⟨1, 1, 4, false⟩], [⟨0, 2, 1, false⟩, ⟨1, 2, 4, false⟩], [⟨0, 3, 1, false⟩, ⟨1, 3, 4, false⟩]]⟩],
  .mul true true 13632 13632 13984,
  .mul false false 12224 12576 12576,
  .lin [469, 425, 147]
    [⟨480, [[⟨0, 0, 1, false⟩, ⟨1, 0, 24, true⟩, ⟨2, 0, 1, false⟩, ⟨2, 1, 3, false⟩], [⟨0, 1, 1, false⟩, ⟨1, 1, 24, true⟩, ⟨2, 0, 1, false⟩, ⟨2, 1, 3, false⟩], [⟨0, 2, 1, false⟩, ⟨1, 2, 24, true⟩, ⟨2, 0, 1, false⟩, ⟨2, 1, 3, false⟩], [⟨0, 3, 1, false⟩, ⟨1, 3, 24, true⟩, ⟨2, 0, 1, false⟩, ⟨2, 1, 3, false⟩]]⟩],
  .mul false false 13280 13280 14688,
  .mul false false 14688 13280 13280,
  .lin [260, 158, 216]
    [⟨502, [[⟨0, 0, 1, false⟩], [⟨1, 0, 1, false⟩], [⟨2, 0, 1, false⟩], [⟨2, 0, 1, false⟩]]⟩,
    ⟨513, [[⟨0, 1, 1, false⟩], [⟨1, 1, 1, false⟩], [⟨2, 1, 1, false⟩], [⟨2, 1, 1, false⟩]]⟩,
    ⟨524, [[⟨0, 2, 1, false⟩], [⟨1, 2, 1, false⟩], [⟨2, 2, 1, false⟩], [⟨2, 2, 1, false⟩]]⟩,
    ⟨293, [[⟨0, 3, 1, false⟩], [⟨1, 3, 1, false⟩], [⟨2, 3, 1, false⟩], [⟨2, 3, 1, false⟩]]⟩],
  .lin [293, 524]
    [⟨315, [[⟨0, 0, 1, false⟩, ⟨1, 0, 1, false⟩], [⟨0, 1, 1, false⟩, ⟨1, 1, 1, false⟩], [⟨0, 2, 1, false⟩, ⟨1, 2, 1, false⟩], [⟨0, 3, 1, false⟩, ⟨1, 3, 1, false⟩]]⟩],
  .mul false false 15744 8352 8352,
  .mul true false 9056 9056 8000,
  .mul false false 15040 15744 15744,
  .mul false false 15392 15392 9760,
  .mul false false 9760 15392 9760,
  .mul false false 9760 15040 9760,
  .mul false false 8352 15040 8352,
  .lin [282, 524]
    [⟨271, [[⟨0, 0, 1, false⟩, ⟨1, 0, 4, false⟩], [⟨0, 1, 1, false⟩, ⟨1, 1, 4, false⟩], [⟨0, 2, 1, false⟩, ⟨1, 2, 4, false⟩], [⟨0, 3, 1, false⟩, ⟨1, 3, 4, false⟩]]⟩],
  .mul true true 7648 7648 8704,
  .mul false false 8352 9056 9056,
  .lin [304, 315, 147]
    [⟨326, [[⟨0, 0, 1, false⟩, ⟨1, 0, 24, true⟩, ⟨2, 0, 1, false⟩, ⟨2, 1, 3, false⟩], [⟨0, 1, 1, false⟩, ⟨1, 1, 24, true⟩, ⟨2, 0, 1, false⟩, ⟨2, 1, 3, false⟩], [⟨0, 2, 1, false⟩, ⟨1, 2, 24, true⟩, ⟨2, 0, 1, false⟩, ⟨2, 1, 3, false⟩], [⟨0, 3, 1, false⟩, ⟨1, 3, 24, true⟩, ⟨2, 0, 1, false⟩, ⟨2, 1, 3, false⟩]]⟩],
  .mul false false 9760 9760 10464,
  .mul false false 10464 9760 9760,
  .mul true true 14336 9408 10112,
  .lin [348]
    [⟨370, [[⟨0, 1, 1, false⟩], [⟨0, 0, 1, false⟩], [⟨0, 3, 1, false⟩], [⟨0, 2, 1, false⟩]]⟩],
  .mul false false 10112 10816 5536,
  .lin [205]
    [⟨227, [[⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩], [⟨0, 0, 1, false⟩], [⟨0, 1, 1, false⟩]]⟩],
  .mul false false 10816 6240 10816,
  .mul false false 10112 10816 10112,
  .mul false true 10816 9408 9408,
  .mul false true 10816 14336 10816,
  .mul false false 9408 9408 6592,
  .mul false false 6592 9408 9408,
  .mul false false 14688 6592 14688,
  .mul false true 14688 13632 14688,
  .lin [491]
    [⟨249, [[⟨0, 0, 3, false⟩], [⟨0, 1, 3, false⟩], [⟨0, 2, 3, false⟩], [⟨0, 3, 3, false⟩]]⟩],
  .mul false false 13280 9408 13280,
  .mul false false 12224 13280 12224,
  .lin [414]
    [⟨392, [[⟨0, 0, 108, false⟩], [⟨0, 1, 108, false⟩], [⟨0, 2, 108, false⟩], [⟨0, 3, 108, false⟩]]⟩],
  .mul false false 10816 10816 11168,
  .mul false false 11168 10816 10816,
  .mul false false 10464 11168 10464,
  .mul false true 10464 7648 10464,
  .lin [359]
    [⟨403, [[⟨0, 0, 3, false⟩], [⟨0, 1, 3, false⟩], [⟨0, 2, 3, false⟩], [⟨0, 3, 3, false⟩]]⟩],
  .mul false false 9760 10816 9760,
  .mul false false 8352 9760 8352,
  .lin [293, 403, 249]
    [⟨436, [[⟨0, 0, 108, false⟩], [⟨0, 1, 108, false⟩], [⟨0, 2, 108, false⟩], [⟨0, 3, 108, false⟩]]⟩,
    ⟨425, [[⟨1, 1, 1, false⟩], [⟨2, 2, 1, false⟩], [⟨1, 1, 1, false⟩], [⟨2, 2, 1, false⟩]]⟩],
  .lin [436, 392, 403, 249]
    [⟨469, [[⟨0, 1, 1, false⟩], [⟨1, 2, 1, false⟩], [⟨0, 1, 1, false⟩], [⟨1, 2, 1, false⟩]]⟩,
    ⟨158, [[⟨2, 0, 1, false⟩], [⟨3, 1, 1, false⟩], [⟨2, 0, 1, false⟩], [⟨3, 1, 1, false⟩]]⟩,
    ⟨216, [[⟨0, 0, 1, false⟩], [⟨1, 1, 1, false⟩], [⟨0, 0, 1, false⟩], [⟨1, 1, 1, false⟩]]⟩,
    ⟨260, [[⟨3, 3, 1, false⟩], [⟨3, 0, 1, false⟩], [⟨2, 2, 1, false⟩], [⟨2, 2, 1, false⟩]]⟩],
  .lin [392, 436, 158, 425, 147]
    [⟨513, [[⟨0, 3, 1, false⟩], [⟨0, 0, 1, false⟩], [⟨1, 2, 1, false⟩], [⟨1, 2, 1, false⟩]]⟩,
    ⟨502, [[⟨2, 0, 1, false⟩, ⟨3, 0, 1, true⟩, ⟨4, 0, 4, false⟩], [⟨2, 1, 1, false⟩, ⟨3, 1, 1, true⟩, ⟨4, 0, 4, false⟩], [⟨2, 2, 1, false⟩, ⟨3, 2, 1, true⟩, ⟨4, 0, 4, false⟩], [⟨2, 3, 1, false⟩, ⟨3, 3, 1, true⟩, ⟨4, 0, 4, false⟩]]⟩],
  .lin [502]
    [⟨524, [[⟨0, 1, 1, false⟩], [⟨0, 0, 1, false⟩], [⟨0, 3, 1, false⟩], [⟨0, 2, 1, false⟩]]⟩],
  .mul true true 15040 15744 8000,
  .lin [282]
    [⟨315, [[⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩], [⟨0, 0, 1, false⟩], [⟨0, 1, 1, false⟩]]⟩],
  .mul false true 9056 15744 9056,
  .mul false true 9056 15040 15040,
  .mul false false 15040 15040 8704,
  .mul false false 8704 15040 5536,
  .mul false false 8704 12576 12576,
  .mul false false 8704 4032 4032,
  .mul false true 5536 13984 6240,
  .lin [216, 469, 147]
    [⟨480, [[⟨0, 0, 1, false⟩, ⟨1, 0, 1, true⟩, ⟨2, 0, 5, false⟩, ⟨2, 1, 5, false⟩, ⟨2, 2, 1, false⟩], [⟨0, 1, 1, false⟩, ⟨1, 1, 1, true⟩, ⟨2, 0, 5, false⟩, ⟨2, 1, 5, false⟩, ⟨2, 2, 1, false⟩], [⟨0, 2, 1, false⟩, ⟨1, 2, 1, true⟩, ⟨2, 0, 5, false⟩, ⟨2, 1, 5, false⟩, ⟨2, 2, 1, false⟩], [⟨0, 3, 1, false⟩, ⟨1, 3, 1, true⟩, ⟨2, 0, 5, false⟩, ⟨2, 1, 5, false⟩, ⟨2, 2, 1, false⟩]]⟩],
  .mul false true 9056 14336 14336,
  .mul false false 14336 14336 6592,
  .lin [238, 425, 158, 147]
    [⟨458, [[⟨0, 0, 1, false⟩, ⟨1, 0, 1, true⟩, ⟨2, 0, 1, true⟩, ⟨3, 0, 3, false⟩], [⟨0, 1, 1, false⟩, ⟨1, 1, 1, true⟩, ⟨2, 1, 1, true⟩, ⟨3, 0, 3, false⟩], [⟨0, 2, 1, false⟩, ⟨1, 2, 1, true⟩, ⟨2, 2, 1, true⟩, ⟨3, 0, 3, false⟩], [⟨0, 3, 1, false⟩, ⟨1, 3, 1, true⟩, ⟨2, 3, 1, true⟩, ⟨3, 0, 3, false⟩]]⟩,
    ⟨491, [[⟨1, 0, 2, false⟩, ⟨2, 0, 1, false⟩, ⟨0, 0, 1, true⟩, ⟨3, 0, 2, false⟩], [⟨1, 1, 2, false⟩, ⟨2, 1, 1, false⟩, ⟨0, 1, 1, true⟩, ⟨3, 0, 2, false⟩], [⟨1, 2, 2, false⟩, ⟨2, 2, 1, false⟩, ⟨0, 2, 1, true⟩, ⟨3, 0, 2, false⟩], [⟨1, 3, 2, false⟩, ⟨2, 3, 1, false⟩, ⟨0, 3, 1, true⟩, ⟨3, 0, 2, false⟩]]⟩],
  .mul false true 14336 14688 14336,
  .lin [480, 227, 147, 216, 469]
    [⟨326, [[⟨0, 0, 1, false⟩, ⟨1, 0, 1, true⟩, ⟨2, 0, 2, false⟩], [⟨0, 1, 1, false⟩, ⟨1, 1, 1, true⟩, ⟨2, 0, 2, false⟩], [⟨0, 2, 1, false⟩, ⟨1, 2, 1, true⟩, ⟨2, 0, 2, false⟩], [⟨0, 3, 1, false⟩, ⟨1, 3, 1, true⟩, ⟨2, 0, 2, false⟩]]⟩,
    ⟨447, [[⟨3, 0, 1, true⟩, ⟨4, 0, 1, true⟩, ⟨2, 0, 1, false⟩, ⟨2, 1, 3, false⟩, ⟨2, 2, 3, false⟩], [⟨3, 1, 1, true⟩, ⟨4, 1, 1, true⟩, ⟨2, 0, 1, false⟩, ⟨2, 1, 3, false⟩, ⟨2, 2, 3, false⟩], [⟨3, 2, 1, true⟩, ⟨4, 2, 1, true⟩, ⟨2, 0, 1, false⟩, ⟨2, 1, 3, false⟩, ⟨2, 2, 3, false⟩], [⟨3, 3, 1, true⟩, ⟨4, 3, 1, true⟩, ⟨2, 0, 1, false⟩, ⟨2, 1, 3, false⟩, ⟨2, 2, 3, false⟩]]⟩],
  .mul false true 9056 13280 9056,
  .mul false false 9056 9056 12224,
  .lin [414, 425, 158, 147]
    [⟨381, [[⟨0, 0, 1, false⟩, ⟨1, 0, 1, true⟩, ⟨2, 0, 1, true⟩, ⟨3, 0, 3, false⟩], [⟨0, 1, 1, false⟩, ⟨1, 1, 1, true⟩, ⟨2, 1, 1, true⟩, ⟨3, 0, 3, false⟩], [⟨0, 2, 1, false⟩, ⟨1, 2, 1, true⟩, ⟨2, 2, 1, true⟩, ⟨3, 0, 3, false⟩], [⟨0, 3, 1, false⟩, ⟨1, 3, 1, true⟩, ⟨2, 3, 1, true⟩, ⟨3, 0, 3, false⟩]]⟩,
    ⟨271, [[⟨1, 0, 2, false⟩, ⟨2, 0, 1, false⟩, ⟨0, 0, 1, true⟩, ⟨3, 0, 2, false⟩], [⟨1, 1, 2, false⟩, ⟨2, 1, 1, false⟩, ⟨0, 1, 1, true⟩, ⟨3, 0, 2, false⟩], [⟨1, 2, 2, false⟩, ⟨2, 2, 1, false⟩, ⟨0, 2, 1, true⟩, ⟨3, 0, 2, false⟩], [⟨1, 3, 2, false⟩, ⟨2, 3, 1, false⟩, ⟨0, 3, 1, true⟩, ⟨3, 0, 2, false⟩]]⟩],
  .mul false true 9056 7648 9056,
  .lin [315, 227, 147]
    [⟨359, [[⟨0, 0, 1, false⟩, ⟨1, 0, 1, true⟩, ⟨2, 0, 2, false⟩], [⟨0, 1, 1, false⟩, ⟨1, 1, 1, true⟩, ⟨2, 0, 2, false⟩], [⟨0, 2, 1, false⟩, ⟨1, 2, 1, true⟩, ⟨2, 0, 2, false⟩], [⟨0, 3, 1, false⟩, ⟨1, 3, 1, true⟩, ⟨2, 0, 2, false⟩]]⟩],
  .mul false false 8704 7296 8704,
  .mul false true 5536 15392 5536,
  .mul false false 10112 15040 10112,
  .lin [458, 381, 326, 359, 304, 205]
    [⟨370, [[⟨0, 0, 1, false⟩], [⟨1, 0, 1, false⟩], [⟨0, 1, 1, false⟩], [⟨1, 1, 1, false⟩]]⟩,
    ⟨337, [[⟨2, 0, 1, false⟩], [⟨3, 0, 1, false⟩], [⟨2, 1, 1, false⟩], [⟨3, 1, 1, false⟩]]⟩,
    ⟨293, [[⟨4, 0, 1, false⟩], [⟨4, 0, 1, false⟩], [⟨4, 1, 1, false⟩], [⟨4, 1, 1, false⟩]]⟩,
    ⟨249, [[⟨5, 0, 1, false⟩], [⟨5, 0, 1, false⟩], [⟨5, 1, 1, false⟩], [⟨5, 1, 1, false⟩]]⟩],
  .lin [304, 205, 293, 370, 147]
    [⟨403, [[⟨0, 2, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨0, 2, 1, false⟩]]⟩,
    ⟨392, [[⟨1, 2, 1, false⟩], [⟨1, 2, 1, false⟩], [⟨1, 2, 1, false⟩], [⟨1, 2, 1, false⟩]]⟩,
    ⟨436, [[⟨2, 0, 1, false⟩, ⟨3, 0, 1, true⟩, ⟨4, 0, 5, false⟩], [⟨2, 1, 1, false⟩, ⟨3, 1, 1, true⟩, ⟨4, 0, 5, false⟩], [⟨2, 2, 1, false⟩, ⟨3, 2, 1, true⟩, ⟨4, 0, 5, false⟩], [⟨2, 3, 1, false⟩, ⟨3, 3, 1, true⟩, ⟨4, 0, 5, false⟩]]⟩],
  .lin [436]
    [⟨282, [[⟨0, 1, 1, false⟩], [⟨0, 0, 1, false⟩], [⟨0, 3, 1, false⟩], [⟨0, 2, 1, false⟩]]⟩],
  .mul true true 12928 8000 15744,
  .lin [524]
    [⟨238, [[⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩], [⟨0, 0, 1, false⟩], [⟨0, 1, 1, false⟩]]⟩],
  .mul false true 6592 8000 6592,
  .mul false true 6592 12928 12928,
  .mul false false 12928 12928 14688,
  .mul false false 14688 12928 14336,
  .mul false true 14688 10816 10816,
  .mul false false 14688 8352 8352,
  .mul false false 14336 9760 13984,
  .lin [249, 337, 147]
    [⟨216, [[⟨0, 0, 1, false⟩, ⟨1, 0, 1, true⟩, ⟨2, 0, 4, false⟩], [⟨0, 1, 1, false⟩, ⟨1, 1, 1, true⟩, ⟨2, 0, 4, false⟩], [⟨0, 2, 1, false⟩, ⟨1, 2, 1, true⟩, ⟨2, 0, 4, false⟩], [⟨0, 3, 1, false⟩, ⟨1, 3, 1, true⟩, ⟨2, 0, 4, false⟩]]⟩],
  .mul false true 6592 5888 5888,
  .mul false false 5888 5888 13280,
  .lin [447, 370, 293, 147]
    [⟨425, [[⟨0, 0, 1, false⟩, ⟨1, 0, 1, true⟩, ⟨2, 0, 1, true⟩, ⟨3, 0, 3, false⟩], [⟨0, 1, 1, false⟩, ⟨1, 1, 1, true⟩, ⟨2, 1, 1, true⟩, ⟨3, 0, 3, false⟩], [⟨0, 2, 1, false⟩, ⟨1, 2, 1, true⟩, ⟨2, 2, 1, true⟩, ⟨3, 0, 3, false⟩], [⟨0, 3, 1, false⟩, ⟨1, 3, 1, true⟩, ⟨2, 3, 1, true⟩, ⟨3, 0, 3, false⟩]]⟩,
    ⟨158, [[⟨1, 0, 2, false⟩, ⟨2, 0, 1, false⟩, ⟨0, 0, 1, true⟩, ⟨3, 0, 2, false⟩], [⟨1, 1, 2, false⟩, ⟨2, 1, 1, false⟩, ⟨0, 1, 1, true⟩, ⟨3, 0, 2, false⟩], [⟨1, 2, 2, false⟩, ⟨2, 2, 1, false⟩, ⟨0, 2, 1, true⟩, ⟨3, 0, 2, false⟩], [⟨1, 3, 2, false⟩, ⟨2, 3, 1, false⟩, ⟨0, 3, 1, true⟩, ⟨3, 0, 2, false⟩]]⟩],
  .mul false true 5888 4032 5888,
  .lin [216, 469, 147, 249, 337]
    [⟨414, [[⟨0, 0, 1, false⟩, ⟨1, 0, 1, true⟩, ⟨2, 0, 2, false⟩], [⟨0, 1, 1, false⟩, ⟨1, 1, 1, true⟩, ⟨2, 0, 2, false⟩], [⟨0, 2, 1, false⟩, ⟨1, 2, 1, true⟩, ⟨2, 0, 2, false⟩], [⟨0, 3, 1, false⟩, ⟨1, 3, 1, true⟩, ⟨2, 0, 2, false⟩]]⟩,
    ⟨271, [[⟨3, 0, 1, true⟩, ⟨4, 0, 1, true⟩, ⟨2, 0, 5, false⟩], [⟨3, 1, 1, true⟩, ⟨4, 1, 1, true⟩, ⟨2, 0, 5, false⟩], [⟨3, 2, 1, true⟩, ⟨4, 2, 1, true⟩, ⟨2, 0, 5, false⟩], [⟨3, 3, 1, true⟩, ⟨4, 3, 1, true⟩, ⟨2, 0, 5, false⟩]]⟩],
  .mul false true 6592 7648 6592,
  .mul false false 6592 6592 9056,
  .lin [315, 370, 293, 147]
    [⟨227, [[⟨0, 0, 1, false⟩, ⟨1, 0, 1, true⟩, ⟨2, 0, 1, true⟩, ⟨3, 0, 3, false⟩], [⟨0, 1, 1, false⟩, ⟨1, 1, 1, true⟩, ⟨2, 1, 1, true⟩, ⟨3, 0, 3, false⟩], [⟨0, 2, 1, false⟩, ⟨1, 2, 1, true⟩, ⟨2, 2, 1, true⟩, ⟨3, 0, 3, false⟩], [⟨0, 3, 1, false⟩, ⟨1, 3, 1, true⟩, ⟨2, 3, 1, true⟩, ⟨3, 0, 3, false⟩]]⟩,
    ⟨260, [[⟨1, 0, 2, false⟩, ⟨2, 0, 1, false⟩, ⟨0, 0, 1, true⟩, ⟨3, 0, 2, false⟩], [⟨1, 1, 2, false⟩, ⟨2, 1, 1, false⟩, ⟨0, 1, 1, true⟩, ⟨3, 0, 2, false⟩], [⟨1, 2, 2, false⟩, ⟨2, 2, 1, false⟩, ⟨0, 2, 1, true⟩, ⟨3, 0, 2, false⟩], [⟨1, 3, 2, false⟩, ⟨2, 3, 1, false⟩, ⟨0, 3, 1, true⟩, ⟨3, 0, 2, false⟩]]⟩],
  .mul false true 6592 7296 6592,
  .lin [238, 469, 147]
    [⟨513, [[⟨0, 0, 1, false⟩, ⟨1, 0, 1, true⟩, ⟨2, 0, 2, false⟩], [⟨0, 1, 1, false⟩, ⟨1, 1, 1, true⟩, ⟨2, 0, 2, false⟩], [⟨0, 2, 1, false⟩, ⟨1, 2, 1, true⟩, ⟨2, 0, 2, false⟩], [⟨0, 3, 1, false⟩, ⟨1, 3, 1, true⟩, ⟨2, 0, 2, false⟩]]⟩],
  .mul false false 11872 14688 11872,
  .mul false false 11520 14336 11520,
  .mul false false 10112 12928 10112,
  .lin [425, 227, 414, 513]
    [⟨502, [[⟨0, 0, 1, false⟩], [⟨1, 0, 1, false⟩], [⟨0, 1, 1, false⟩], [⟨1, 1, 1, false⟩]]⟩,
    ⟨458, [[⟨2, 0, 1, false⟩], [⟨3, 0, 1, false⟩], [⟨2, 1, 1, false⟩], [⟨3, 1, 1, false⟩]]⟩,
    ⟨381, [[⟨0, 2, 1, false⟩], [⟨1, 2, 1, false⟩], [⟨0, 3, 1, false⟩], [⟨1, 3, 1, false⟩]]⟩,
    ⟨326, [[⟨2, 2, 1, false⟩], [⟨3, 2, 1, false⟩], [⟨2, 3, 1, false⟩], [⟨3, 3, 1, false⟩]]⟩],
  .lin [381, 502, 147]
    [⟨359, [[⟨0, 0, 1, false⟩, ⟨1, 0, 1, true⟩, ⟨2, 0, 4, false⟩], [⟨0, 1, 1, false⟩, ⟨1, 0, 1, true⟩, ⟨2, 0, 4, false⟩], [⟨0, 2, 1, false⟩, ⟨1, 0, 1, true⟩, ⟨2, 0, 4, false⟩], [⟨0, 3, 1, false⟩, ⟨1, 0, 1, true⟩, ⟨2, 0, 4, false⟩]]⟩,
    ⟨304, [[⟨0, 0, 1, false⟩, ⟨1, 1, 1, true⟩, ⟨2, 0, 4, false⟩], [⟨0, 1, 1, false⟩, ⟨1, 1, 1, true⟩, ⟨2, 0, 4, false⟩], [⟨0, 2, 1, false⟩, ⟨1, 1, 1, true⟩, ⟨2, 0, 4, false⟩], [⟨0, 3, 1, false⟩, ⟨1, 1, 1, true⟩, ⟨2, 0, 4, false⟩]]⟩,
    ⟨205, [[⟨0, 0, 1, false⟩, ⟨1, 2, 1, true⟩, ⟨2, 0, 4, false⟩], [⟨0, 1, 1, false⟩, ⟨1, 2, 1, true⟩, ⟨2, 0, 4, false⟩], [⟨0, 2, 1, false⟩, ⟨1, 2, 1, true⟩, ⟨2, 0, 4, false⟩], [⟨0, 3, 1, false⟩, ⟨1, 2, 1, true⟩, ⟨2, 0, 4, false⟩]]⟩,
    ⟨524, [[⟨0, 0, 1, false⟩, ⟨1, 3, 1, true⟩, ⟨2, 0, 4, false⟩], [⟨0, 1, 1, false⟩, ⟨1, 3, 1, true⟩, ⟨2, 0, 4, false⟩], [⟨0, 2, 1, false⟩, ⟨1, 3, 1, true⟩, ⟨2, 0, 4, false⟩], [⟨0, 3, 1, false⟩, ⟨1, 3, 1, true⟩, ⟨2, 0, 4, false⟩]]⟩],
  .mul true true 10464 8704 8000,
  .mul true true 5536 15744 13280,
  .mul false false 8000 13280 4032,
  .lin [158]
    [⟨216, [[⟨0, 1, 1, false⟩], [⟨0, 0, 1, false⟩], [⟨0, 3, 1, false⟩], [⟨0, 2, 1, false⟩]]⟩],
  .mul false false 4032 5888 9760,
  .lin [337]
    [⟨249, [[⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩], [⟨0, 0, 1, false⟩], [⟨0, 1, 1, false⟩]]⟩],
  .mul false false 5888 6944 5888,
  .mul false false 4032 5888 4032,
  .mul false false 13280 5888 13280,
  .mul false false 8000 5888 8000,
  .mul false true 13280 8704 8704,
  .mul false true 13280 10464 13280,
  .mul false true 8000 15744 15744,
  .mul false true 8000 5536 8000,
  .mul false false 4032 4032 7648,
  .mul false false 7648 4032 10816,
  .mul false false 10112 4032 10112,
  .mul false true 7648 11168 11168,
  .mul false true 7648 15040 15040,
  .mul false false 11872 7648 11872,
  .mul false false 11520 10816 11520,
  .mul false false 10816 13632 10816,
  .lin [147]
    [⟨293, [[⟨0, 3, 1, false⟩], [⟨0, 3, 1, false⟩], [⟨0, 3, 1, false⟩], [⟨0, 3, 1, false⟩]]⟩],
  .mul false false 8352 10112 8352,
  .mul false false 8352 8352 9056,
  .mul false false 9056 8352 9056,
  .lin [326, 458, 147]
    [⟨260, [[⟨0, 0, 1, false⟩, ⟨1, 0, 1, true⟩, ⟨2, 0, 3, false⟩], [⟨0, 1, 1, false⟩, ⟨1, 0, 1, true⟩, ⟨2, 0, 3, false⟩], [⟨0, 2, 1, false⟩, ⟨1, 0, 1, true⟩, ⟨2, 0, 3, false⟩], [⟨0, 3, 1, false⟩, ⟨1, 0, 1, true⟩, ⟨2, 0, 3, false⟩]]⟩],
  .mul false true 8704 7296 7296,
  .mul false false 7296 7296 6592,
  .lin [238, 502, 381, 147]
    [⟨469, [[⟨0, 0, 1, false⟩, ⟨1, 0, 1, true⟩, ⟨2, 0, 1, true⟩, ⟨3, 0, 3, false⟩], [⟨0, 1, 1, false⟩, ⟨1, 0, 1, true⟩, ⟨2, 1, 1, true⟩, ⟨3, 0, 3, false⟩], [⟨0, 2, 1, false⟩, ⟨1, 0, 1, true⟩, ⟨2, 2, 1, true⟩, ⟨3, 0, 3, false⟩], [⟨0, 3, 1, false⟩, ⟨1, 0, 1, true⟩, ⟨2, 3, 1, true⟩, ⟨3, 0, 3, false⟩]]⟩,
    ⟨491, [[⟨1, 0, 2, false⟩, ⟨2, 0, 1, false⟩, ⟨0, 0, 1, true⟩, ⟨3, 0, 2, false⟩], [⟨1, 0, 2, false⟩, ⟨2, 1, 1, false⟩, ⟨0, 1, 1, true⟩, ⟨3, 0, 2, false⟩], [⟨1, 0, 2, false⟩, ⟨2, 2, 1, false⟩, ⟨0, 2, 1, true⟩, ⟨3, 0, 2, false⟩], [⟨1, 0, 2, false⟩, ⟨2, 3, 1, false⟩, ⟨0, 3, 1, true⟩, ⟨3, 0, 2, false⟩]]⟩],
  .mul false true 7296 14688 7296,
  .lin [260, 370, 147]
    [⟨480, [[⟨0, 0, 2, false⟩, ⟨1, 0, 2, true⟩, ⟨2, 0, 3, false⟩], [⟨0, 1, 2, false⟩, ⟨1, 0, 2, true⟩, ⟨2, 0, 3, false⟩], [⟨0, 2, 2, false⟩, ⟨1, 0, 2, true⟩, ⟨2, 0, 3, false⟩], [⟨0, 3, 2, false⟩, ⟨1, 0, 2, true⟩, ⟨2, 0, 3, false⟩]]⟩],
  .car 13984 13984,
  .car 14336 14336,
  .lin [326, 458, 147]
    [⟨436, [[⟨0, 0, 1, true⟩, ⟨1, 0, 1, true⟩, ⟨2, 0, 7, false⟩], [⟨0, 1, 1, true⟩, ⟨1, 0, 1, true⟩, ⟨2, 0, 7, false⟩], [⟨0, 2, 1, true⟩, ⟨1, 0, 1, true⟩, ⟨2, 0, 7, false⟩], [⟨0, 3, 1, true⟩, ⟨1, 0, 1, true⟩, ⟨2, 0, 7, false⟩]]⟩],
  .mul false true 8704 12928 8704,
  .mul false false 8704 8704 12576,
  .lin [425, 502, 381, 147]
    [⟨227, [[⟨0, 0, 1, false⟩, ⟨1, 0, 1, true⟩, ⟨2, 0, 1, true⟩, ⟨3, 0, 3, false⟩], [⟨0, 1, 1, false⟩, ⟨1, 0, 1, true⟩, ⟨2, 1, 1, true⟩, ⟨3, 0, 3, false⟩], [⟨0, 2, 1, false⟩, ⟨1, 0, 1, true⟩, ⟨2, 2, 1, true⟩, ⟨3, 0, 3, false⟩], [⟨0, 3, 1, false⟩, ⟨1, 0, 1, true⟩, ⟨2, 3, 1, true⟩, ⟨3, 0, 3, false⟩]]⟩,
    ⟨414, [[⟨1, 0, 2, false⟩, ⟨2, 0, 1, false⟩, ⟨0, 0, 1, true⟩, ⟨3, 0, 2, false⟩], [⟨1, 0, 2, false⟩, ⟨2, 1, 1, false⟩, ⟨0, 1, 1, true⟩, ⟨3, 0, 2, false⟩], [⟨1, 0, 2, false⟩, ⟨2, 2, 1, false⟩, ⟨0, 2, 1, true⟩, ⟨3, 0, 2, false⟩], [⟨1, 0, 2, false⟩, ⟨2, 3, 1, false⟩, ⟨0, 3, 1, true⟩, ⟨3, 0, 2, false⟩]]⟩],
  .mul false true 8704 12224 8704,
  .lin [304, 370, 147]
    [⟨513, [[⟨0, 0, 2, false⟩, ⟨1, 0, 2, true⟩, ⟨2, 0, 3, false⟩], [⟨0, 1, 2, false⟩, ⟨1, 0, 2, true⟩, ⟨2, 0, 3, false⟩], [⟨0, 2, 2, false⟩, ⟨1, 0, 2, true⟩, ⟨2, 0, 3, false⟩], [⟨0, 3, 2, false⟩, ⟨1, 0, 2, true⟩, ⟨2, 0, 3, false⟩]]⟩],
  .car 6240 6240,
  .car 15392 15392,
  .lin [326, 458, 147]
    [⟨337, [[⟨0, 0, 1, false⟩, ⟨1, 1, 1, true⟩, ⟨2, 0, 3, false⟩], [⟨0, 1, 1, false⟩, ⟨1, 1, 1, true⟩, ⟨2, 0, 3, false⟩], [⟨0, 2, 1, false⟩, ⟨1, 1, 1, true⟩, ⟨2, 0, 3, false⟩], [⟨0, 3, 1, false⟩, ⟨1, 1, 1, true⟩, ⟨2, 0, 3, false⟩]]⟩],
  .mul false true 13280 9760 9760,
  .mul false false 9760 9760 6944,
  .lin [249, 502, 381, 147]
    [⟨216, [[⟨0, 0, 1, false⟩, ⟨1, 1, 1, true⟩, ⟨2, 0, 1, true⟩, ⟨3, 0, 3, false⟩], [⟨0, 1, 1, false⟩, ⟨1, 1, 1, true⟩, ⟨2, 1, 1, true⟩, ⟨3, 0, 3, false⟩], [⟨0, 2, 1, false⟩, ⟨1, 1, 1, true⟩, ⟨2, 2, 1, true⟩, ⟨3, 0, 3, false⟩], [⟨0, 3, 1, false⟩, ⟨1, 1, 1, true⟩, ⟨2, 3, 1, true⟩, ⟨3, 0, 3, false⟩]]⟩,
    ⟨359, [[⟨1, 1, 2, false⟩, ⟨2, 0, 1, false⟩, ⟨0, 0, 1, true⟩, ⟨3, 0, 2, false⟩], [⟨1, 1, 2, false⟩, ⟨2, 1, 1, false⟩, ⟨0, 1, 1, true⟩, ⟨3, 0, 2, false⟩], [⟨1, 1, 2, false⟩, ⟨2, 2, 1, false⟩, ⟨0, 2, 1, true⟩, ⟨3, 0, 2, false⟩], [⟨1, 1, 2, false⟩, ⟨2, 3, 1, false⟩, ⟨0, 3, 1, true⟩, ⟨3, 0, 2, false⟩]]⟩],
  .mul false true 9760 10464 9760,
  .lin [337, 370, 147]
    [⟨205, [[⟨0, 0, 2, false⟩, ⟨1, 1, 2, true⟩, ⟨2, 0, 3, false⟩], [⟨0, 1, 2, false⟩, ⟨1, 1, 2, true⟩, ⟨2, 0, 3, false⟩], [⟨0, 2, 2, false⟩, ⟨1, 1, 2, true⟩, ⟨2, 0, 3, false⟩], [⟨0, 3, 2, false⟩, ⟨1, 1, 2, true⟩, ⟨2, 0, 3, false⟩]]⟩],
  .car 5888 5888,
  .car 5536 5536,
  .lin [326, 458, 147]
    [⟨158, [[⟨0, 0, 1, true⟩, ⟨1, 1, 1, true⟩, ⟨2, 0, 7, false⟩], [⟨0, 1, 1, true⟩, ⟨1, 1, 1, true⟩, ⟨2, 0, 7, false⟩], [⟨0, 2, 1, true⟩, ⟨1, 1, 1, true⟩, ⟨2, 0, 7, false⟩], [⟨0, 3, 1, true⟩, ⟨1, 1, 1, true⟩, ⟨2, 0, 7, false⟩]]⟩],
  .mul false true 13280 4032 13280,
  .mul false false 13280 13280 7648,
  .lin [271, 502, 381, 147]
    [⟨348, [[⟨0, 0, 1, false⟩, ⟨1, 1, 1, true⟩, ⟨2, 0, 1, true⟩, ⟨3, 0, 3, false⟩], [⟨0, 1, 1, false⟩, ⟨1, 1, 1, true⟩, ⟨2, 1, 1, true⟩, ⟨3, 0, 3, false⟩], [⟨0, 2, 1, false⟩, ⟨1, 1, 1, true⟩, ⟨2, 2, 1, true⟩, ⟨3, 0, 3, false⟩], [⟨0, 3, 1, false⟩, ⟨1, 1, 1, true⟩, ⟨2, 3, 1, true⟩, ⟨3, 0, 3, false⟩]]⟩,
    ⟨238, [[⟨1, 1, 2, false⟩, ⟨2, 0, 1, false⟩, ⟨0, 0, 1, true⟩, ⟨3, 0, 2, false⟩], [⟨1, 1, 2, false⟩, ⟨2, 1, 1, false⟩, ⟨0, 1, 1, true⟩, ⟨3, 0, 2, false⟩], [⟨1, 1, 2, false⟩, ⟨2, 2, 1, false⟩, ⟨0, 2, 1, true⟩, ⟨3, 0, 2, false⟩], [⟨1, 1, 2, false⟩, ⟨2, 3, 1, false⟩, ⟨0, 3, 1, true⟩, ⟨3, 0, 2, false⟩]]⟩],
  .mul false true 13280 6592 13280,
  .lin [447, 370, 147]
    [⟨491, [[⟨0, 0, 2, false⟩, ⟨1, 1, 2, true⟩, ⟨2, 0, 3, false⟩], [⟨0, 1, 2, false⟩, ⟨1, 1, 2, true⟩, ⟨2, 0, 3, false⟩], [⟨0, 2, 2, false⟩, ⟨1, 1, 2, true⟩, ⟨2, 0, 3, false⟩], [⟨0, 3, 2, false⟩, ⟨1, 1, 2, true⟩, ⟨2, 0, 3, false⟩]]⟩],
  .car 10112 10112,
  .car 14688 14688,
  .lin [326, 458, 147]
    [⟨260, [[⟨0, 0, 1, false⟩, ⟨1, 2, 1, true⟩, ⟨2, 0, 3, false⟩], [⟨0, 1, 1, false⟩, ⟨1, 2, 1, true⟩, ⟨2, 0, 3, false⟩], [⟨0, 2, 1, false⟩, ⟨1, 2, 1, true⟩, ⟨2, 0, 3, false⟩], [⟨0, 3, 1, false⟩, ⟨1, 2, 1, true⟩, ⟨2, 0, 3, false⟩]]⟩],
  .mul false true 15744 7296 7296,
  .mul false false 7296 7296 12928,
  .lin [436, 502, 381, 147]
    [⟨425, [[⟨0, 0, 1, false⟩, ⟨1, 2, 1, true⟩, ⟨2, 0, 1, true⟩, ⟨3, 0, 3, false⟩], [⟨0, 1, 1, false⟩, ⟨1, 2, 1, true⟩, ⟨2, 1, 1, true⟩, ⟨3, 0, 3, false⟩], [⟨0, 2, 1, false⟩, ⟨1, 2, 1, true⟩, ⟨2, 2, 1, true⟩, ⟨3, 0, 3, false⟩], [⟨0, 3, 1, false⟩, ⟨1, 2, 1, true⟩, ⟨2, 3, 1, true⟩, ⟨3, 0, 3, false⟩]]⟩,
    ⟨414, [[⟨1, 2, 2, false⟩, ⟨2, 0, 1, false⟩, ⟨0, 0, 1, true⟩, ⟨3, 0, 2, false⟩], [⟨1, 2, 2, false⟩, ⟨2, 1, 1, false⟩, ⟨0, 1, 1, true⟩, ⟨3, 0, 2, false⟩], [⟨1, 2, 2, false⟩, ⟨2, 2, 1, false⟩, ⟨0, 2, 1, true⟩, ⟨3, 0, 2, false⟩], [⟨1, 2, 2, false⟩, ⟨2, 3, 1, false⟩, ⟨0, 3, 1, true⟩, ⟨3, 0, 2, false⟩]]⟩],
  .mul false true 7296 12224 7296,
  .lin [260, 370, 147]
    [⟨304, [[⟨0, 0, 2, false⟩, ⟨1, 2, 2, true⟩, ⟨2, 0, 3, false⟩], [⟨0, 1, 2, false⟩, ⟨1, 2, 2, true⟩, ⟨2, 0, 3, false⟩], [⟨0, 2, 2, false⟩, ⟨1, 2, 2, true⟩, ⟨2, 0, 3, false⟩], [⟨0, 3, 2, false⟩, ⟨1, 2, 2, true⟩, ⟨2, 0, 3, false⟩]]⟩],
  .car 12576 12576,
  .car 8704 8704,
  .lin [326, 458, 147]
    [⟨249, [[⟨0, 0, 1, true⟩, ⟨1, 2, 1, true⟩, ⟨2, 0, 7, false⟩], [⟨0, 1, 1, true⟩, ⟨1, 2, 1, true⟩, ⟨2, 0, 7, false⟩], [⟨0, 2, 1, true⟩, ⟨1, 2, 1, true⟩, ⟨2, 0, 7, false⟩], [⟨0, 3, 1, true⟩, ⟨1, 2, 1, true⟩, ⟨2, 0, 7, false⟩]]⟩],
  .mul false true 15744 6944 15744,
  .mul false false 15744 15744 10464,
  .lin [359, 502, 381, 147]
    [⟨337, [[⟨0, 0, 1, false⟩, ⟨1, 2, 1, true⟩, ⟨2, 0, 1, true⟩, ⟨3, 0, 3, false⟩], [⟨0, 1, 1, false⟩, ⟨1, 2, 1, true⟩, ⟨2, 1, 1, true⟩, ⟨3, 0, 3, false⟩], [⟨0, 2, 1, false⟩, ⟨1, 2, 1, true⟩, ⟨2, 2, 1, true⟩, ⟨3, 0, 3, false⟩], [⟨0, 3, 1, false⟩, ⟨1, 2, 1, true⟩, ⟨2, 3, 1, true⟩, ⟨3, 0, 3, false⟩]]⟩,
    ⟨158, [[⟨1, 2, 2, false⟩, ⟨2, 0, 1, false⟩, ⟨0, 0, 1, true⟩, ⟨3, 0, 2, false⟩], [⟨1, 2, 2, false⟩, ⟨2, 1, 1, false⟩, ⟨0, 1, 1, true⟩, ⟨3, 0, 2, false⟩], [⟨1, 2, 2, false⟩, ⟨2, 2, 1, false⟩, ⟨0, 2, 1, true⟩, ⟨3, 0, 2, false⟩], [⟨1, 2, 2, false⟩, ⟨2, 3, 1, false⟩, ⟨0, 3, 1, true⟩, ⟨3, 0, 2, false⟩]]⟩],
  .mul false true 15744 4032 15744,
  .lin [524, 370, 147]
    [⟨271, [[⟨0, 0, 2, false⟩, ⟨1, 2, 2, true⟩, ⟨2, 0, 3, false⟩], [⟨0, 1, 2, false⟩, ⟨1, 2, 2, true⟩, ⟨2, 0, 3, false⟩], [⟨0, 2, 2, false⟩, ⟨1, 2, 2, true⟩, ⟨2, 0, 3, false⟩], [⟨0, 3, 2, false⟩, ⟨1, 2, 2, true⟩, ⟨2, 0, 3, false⟩]]⟩],
  .car 9760 9760,
  .car 7648 7648,
  .lin [326, 458, 147]
    [⟨238, [[⟨0, 0, 1, false⟩, ⟨1, 3, 1, true⟩, ⟨2, 0, 3, false⟩], [⟨0, 1, 1, false⟩, ⟨1, 3, 1, true⟩, ⟨2, 0, 3, false⟩], [⟨0, 2, 1, false⟩, ⟨1, 3, 1, true⟩, ⟨2, 0, 3, false⟩], [⟨0, 3, 1, false⟩, ⟨1, 3, 1, true⟩, ⟨2, 0, 3, false⟩]]⟩],
  .mul false true 8000 6592 6592,
  .mul false false 6592 6592 13280,
  .lin [447, 502, 381, 147]
    [⟨436, [[⟨0, 0, 1, false⟩, ⟨1, 3, 1, true⟩, ⟨2, 0, 1, true⟩, ⟨3, 0, 3, false⟩], [⟨0, 1, 1, false⟩, ⟨1, 3, 1, true⟩, ⟨2, 1, 1, true⟩, ⟨3, 0, 3, false⟩], [⟨0, 2, 1, false⟩, ⟨1, 3, 1, true⟩, ⟨2, 2, 1, true⟩, ⟨3, 0, 3, false⟩], [⟨0, 3, 1, false⟩, ⟨1, 3, 1, true⟩, ⟨2, 3, 1, true⟩, ⟨3, 0, 3, false⟩]]⟩,
    ⟨414, [[⟨1, 3, 2, false⟩, ⟨2, 0, 1, false⟩, ⟨0, 0, 1, true⟩, ⟨3, 0, 2, false⟩], [⟨1, 3, 2, false⟩, ⟨2, 1, 1, false⟩, ⟨0, 1, 1, true⟩, ⟨3, 0, 2, false⟩], [⟨1, 3, 2, false⟩, ⟨2, 2, 1, false⟩, ⟨0, 2, 1, true⟩, ⟨3, 0, 2, false⟩], [⟨1, 3, 2, false⟩, ⟨2, 3, 1, false⟩, ⟨0, 3, 1, true⟩, ⟨3, 0, 2, false⟩]]⟩],
  .mul false true 6592 12224 6592,
  .lin [238, 370, 147]
    [⟨260, [[⟨0, 0, 2, false⟩, ⟨1, 3, 2, true⟩, ⟨2, 0, 3, false⟩], [⟨0, 1, 2, false⟩, ⟨1, 3, 2, true⟩, ⟨2, 0, 3, false⟩], [⟨0, 2, 2, false⟩, ⟨1, 3, 2, true⟩, ⟨2, 0, 3, false⟩], [⟨0, 3, 2, false⟩, ⟨1, 3, 2, true⟩, ⟨2, 0, 3, false⟩]]⟩],
  .car 12928 12928,
  .car 7296 7296,
  .lin [326, 458, 147]
    [⟨249, [[⟨0, 0, 1, true⟩, ⟨1, 3, 1, true⟩, ⟨2, 0, 7, false⟩], [⟨0, 1, 1, true⟩, ⟨1, 3, 1, true⟩, ⟨2, 0, 7, false⟩], [⟨0, 2, 1, true⟩, ⟨1, 3, 1, true⟩, ⟨2, 0, 7, false⟩], [⟨0, 3, 1, true⟩, ⟨1, 3, 1, true⟩, ⟨2, 0, 7, false⟩]]⟩],
  .mul false true 8000 6944 8000,
  .mul false false 8000 8000 10464,
  .lin [359, 502, 381, 147]
    [⟨158, [[⟨0, 0, 1, false⟩, ⟨1, 3, 1, true⟩, ⟨2, 0, 1, true⟩, ⟨3, 0, 3, false⟩], [⟨0, 1, 1, false⟩, ⟨1, 3, 1, true⟩, ⟨2, 1, 1, true⟩, ⟨3, 0, 3, false⟩], [⟨0, 2, 1, false⟩, ⟨1, 3, 1, true⟩, ⟨2, 2, 1, true⟩, ⟨3, 0, 3, false⟩], [⟨0, 3, 1, false⟩, ⟨1, 3, 1, true⟩, ⟨2, 3, 1, true⟩, ⟨3, 0, 3, false⟩]]⟩,
    ⟨524, [[⟨1, 3, 2, false⟩, ⟨2, 0, 1, false⟩, ⟨0, 0, 1, true⟩, ⟨3, 0, 2, false⟩], [⟨1, 3, 2, false⟩, ⟨2, 1, 1, false⟩, ⟨0, 1, 1, true⟩, ⟨3, 0, 2, false⟩], [⟨1, 3, 2, false⟩, ⟨2, 2, 1, false⟩, ⟨0, 2, 1, true⟩, ⟨3, 0, 2, false⟩], [⟨1, 3, 2, false⟩, ⟨2, 3, 1, false⟩, ⟨0, 3, 1, true⟩, ⟨3, 0, 2, false⟩]]⟩],
  .mul false true 8000 15744 8000,
  .lin [282, 370, 147]
    [⟨447, [[⟨0, 0, 2, false⟩, ⟨1, 3, 2, true⟩, ⟨2, 0, 3, false⟩], [⟨0, 1, 2, false⟩, ⟨1, 3, 2, true⟩, ⟨2, 0, 3, false⟩], [⟨0, 2, 2, false⟩, ⟨1, 3, 2, true⟩, ⟨2, 0, 3, false⟩], [⟨0, 3, 2, false⟩, ⟨1, 3, 2, true⟩, ⟨2, 0, 3, false⟩]]⟩],
  .car 4032 4032,
  .car 13280 13280]

def initSteps : List Step := [
  .lin [414, 147]
    [⟨414, [[⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩]]⟩,
    ⟨238, [[], [], [], [⟨1, 3, 1, false⟩]]⟩],
  .lin [392, 147, 403, 414]
    [⟨458, [[⟨0, 0, 1, false⟩], [⟨1, 3, 1, false⟩], [⟨2, 0, 1, false⟩], [⟨3, 0, 1, false⟩]]⟩,
    ⟨326, [[⟨1, 3, 1, false⟩], [⟨1, 3, 1, false⟩], [⟨1, 3, 1, false⟩], [⟨1, 3, 1, false⟩]]⟩],
  .mul false false 9408 13632 9408]

def bodySteps : List Step := [
  .lin [326, 238, 147, 414]
    [⟨249, [[⟨0, 3, 1, false⟩, ⟨0, 2, 1, true⟩, ⟨1, 0, 4, true⟩, ⟨2, 0, 6, false⟩], [⟨3, 1, 1, false⟩], [⟨1, 1, 1, false⟩], []]⟩,
    ⟨502, [[⟨0, 3, 1, false⟩, ⟨0, 2, 1, true⟩, ⟨1, 0, 4, true⟩, ⟨2, 0, 6, false⟩], [⟨0, 1, 1, false⟩], [⟨0, 1, 1, false⟩], []]⟩],
  .mul true true 15040 6944 15040,
  .lin [502, 326, 147, 238]
    [⟨249, [[⟨0, 1, 1, false⟩, ⟨1, 0, 2, true⟩, ⟨0, 2, 1, false⟩, ⟨2, 0, 3, false⟩], [⟨0, 0, 1, false⟩], [⟨1, 3, 1, false⟩, ⟨1, 2, 1, true⟩, ⟨3, 0, 4, true⟩, ⟨2, 0, 6, false⟩], []]⟩,
    ⟨381, [[⟨0, 1, 1, false⟩, ⟨1, 0, 2, true⟩, ⟨0, 2, 1, false⟩, ⟨2, 0, 3, false⟩], [⟨1, 3, 1, false⟩, ⟨1, 2, 2, false⟩, ⟨3, 0, 8, false⟩], [⟨1, 0, 2, false⟩, ⟨0, 2, 1, true⟩, ⟨2, 0, 2, false⟩], []]⟩],
  .mul true true 6944 11168 11168,
  .lin [502, 326, 147, 381]
    [⟨249, [[⟨0, 1, 1, false⟩, ⟨1, 0, 2, true⟩, ⟨0, 2, 1, false⟩, ⟨2, 0, 3, false⟩], [⟨3, 0, 1, false⟩, ⟨3, 1, 4, true⟩, ⟨2, 0, 5, false⟩], [⟨3, 2, 1, false⟩], []]⟩,
    ⟨359, [[⟨3, 0, 1, false⟩, ⟨3, 1, 4, true⟩, ⟨2, 0, 5, false⟩], [⟨3, 0, 1, false⟩, ⟨3, 1, 4, true⟩, ⟨2, 0, 5, false⟩], [⟨0, 0, 1, false⟩], []]⟩],
  .mul true true 6944 10464 10464,
  .lin [381, 326, 502, 147, 359, 238]
    [⟨249, [[⟨0, 2, 1, false⟩], [⟨1, 0, 2, false⟩, ⟨2, 2, 1, true⟩, ⟨3, 0, 2, false⟩], [⟨4, 1, 1, false⟩], [⟨5, 3, 1, false⟩]]⟩,
    ⟨238, [[⟨4, 0, 1, false⟩, ⟨4, 2, 4, false⟩], [⟨4, 0, 1, false⟩, ⟨4, 2, 8, false⟩], [⟨0, 0, 1, false⟩, ⟨0, 1, 4, true⟩, ⟨3, 0, 5, false⟩], [⟨4, 1, 1, false⟩]]⟩],
  .mul true true 6944 6592 6592,
  .lin [359, 326, 414, 238]
    [⟨249, [[⟨0, 0, 1, false⟩, ⟨0, 2, 4, false⟩], [⟨1, 1, 1, false⟩], [⟨2, 0, 1, false⟩], [⟨2, 2, 1, false⟩]]⟩,
    ⟨326, [[⟨3, 1, 2, false⟩, ⟨0, 1, 1, false⟩], [⟨3, 2, 1, false⟩], [⟨3, 3, 1, false⟩], [⟨3, 3, 1, false⟩]]⟩],
  .mul true true 9408 6944 9408,
  .lin [238, 414]
    [⟨238, [[⟨0, 0, 1, false⟩], [⟨1, 1, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩]]⟩,
    ⟨414, [[⟨1, 2, 1, false⟩], [⟨1, 3, 1, false⟩], [⟨1, 2, 1, false⟩], [⟨1, 3, 1, false⟩]]⟩]]

def finSteps : List Step := [
  .lin [238, 326]
    [⟨524, [[⟨0, 1, 1, false⟩], [⟨1, 2, 2, false⟩, ⟨0, 0, 8, false⟩], [⟨0, 3, 2, false⟩], []]⟩,
    ⟨282, [[⟨1, 1, 1, false⟩], [⟨1, 1, 1, false⟩], [⟨1, 1, 1, false⟩], []]⟩],
  .mul false true 8000 15744 8000,
  .lin [282, 326, 147, 293, 238, 315]
    [⟨370, [[⟨0, 1, 1, false⟩], [⟨1, 0, 2, false⟩, ⟨0, 0, 1, true⟩, ⟨2, 0, 2, false⟩], [⟨0, 2, 1, false⟩], []]⟩,
    ⟨403, [[⟨3, 0, 1, false⟩], [⟨4, 3, 1, false⟩], [⟨5, 0, 1, false⟩], []]⟩],
  .mul false true 11872 10816 0]

/-- The table's entries `(X, N)` (slots), entry `t = 2 g + s`. -/
def tab : List (Nat × Nat) :=
  [(13984, 14336), (6240, 15392), (5888, 5536), (10112, 14688), (12576, 8704), (9760, 7648), (12928, 7296), (4032, 13280)]

/-- The chain's entry `T`. -/
def TS : Nat := 12224

/-! ## Constants -/

/-- The number of the words `f 0`, …, `f (n - 1)`. -/
def wordsNum (f : Nat → Nat) (n : Nat) : Nat := (List.range n).foldr (fun i a => f i + 2 ^ 64 * a) 0

/-- Limb `j` of `x`: its bits `e j` to `e (j + 1)`. -/
def limbW (x j : Nat) : Nat := (x >>> P521.e j) % 2 ^ P521.w j

/-- `24⁻¹` modulo `p`. -/
def inv24 : Nat := 4862565009259181881445513066015986862232516670934841331654411616923093088240006370253479745468530309775584887235632274442961408166465956033906603372873165482

/-- The slot of constants: the biases `k p` in limbs `k (2 ^ w - 1)` for `k` 1, 8 and 64 in lanes 0 to 2, `24⁻¹` in lane 3. -/
def CS : Nat := 3680

def constW (i : Nat) : Nat :=
  let r := i / 4
  let k := i % 4
  if k = 0 then 2 ^ P521.w r - 1 else if k = 1 then 8 * (2 ^ P521.w r - 1) else if k = 2 then 64 * (2 ^ P521.w r - 1)
  else limbW inv24 r

def setC : List Instr := setConst 44 CS (wordsNum constW 44)

/-- The slot of constants after the table: lane 3 becomes 1. -/
def constW1 (i : Nat) : Nat := if i % 4 = 3 then limbW 1 (i / 4) else constW i

def setOne : List Instr := setConst 44 CS (wordsNum constW1 44)

/-- The plane's slot of constants: `3 p` and `2 p` in lanes 0 and 2 (limbs `3 (2 ^ w - 1)`, `2 (2 ^ w - 1)`). -/
def PS : Nat := 7648

def planeW (i : Nat) : Nat :=
  let r := i / 4
  let k := i % 4
  if k = 0 then 3 * (2 ^ P521.w r - 1) else if k = 2 then 2 * (2 ^ P521.w r - 1) else 0

def setPS : List Instr := setConst 44 PS (wordsNum planeW 44)

/-- The name of the static of the products' constants and the lookup's rows. -/
def constsName : String := "VG_P521_ECDH_IFMA"

/-- The lookup rows: word `i` is `2 ^ i`. -/
def selWords : List (BitVec 64) := (List.range 32).map fun i => BitVec.ofNat 64 (2 ^ i)

/-- Where the lookup rows start in the static. -/
def selOff : Nat := 8 * kwordsK.length

def constsWords : List (BitVec 64) := kwordsK.map (BitVec.ofNat 64) ++ selWords

/-- The table of constants of the functions that run the comb (`Artifact.consts`). -/
def ecdhConsts : List (String × List (BitVec 64)) := [(constsName, constsWords)]

/-! ## Digits -/

/-- `k + 2^522 - 1 - 2^88`, ten words. -/
def U0 : Nat := 4640

/-- What the scalar's prep adds. -/
def combC : Nat := 2 ^ 522 - 1 - 2 ^ 88

/-- Where the digits go: byte `c` for column `c`. -/
def MK : Nat := 4384

/-- Bit `rbx + t` of the number at `U0`, into `r`, through `rcx` and `rdx`. -/
def bitTo (r : Reg) (t : Nat) : List Instr :=
  [.lea .rcx { base := .rbx, disp := t }, .mov .rdx (.reg .rcx), .shift .shr .rdx 3,
   .mov r (.mem { base := .rdi, index := some .rdx, disp := U0 }), .alu .and .rcx (.imm 7), .shiftCl .shr r,
   .alu .and r (.imm 1)]

/-- Column `rbx`'s digit: with `b_v` bit `87 v + rbx` of `u` (bit `87 v + rbx + 1` at `U0`) and `a_v = b_v xor b_5`, the
index `16 a_4 + 8 a_3 + 4 a_2 + ((2 a_1 + a_0) xor 3 a_2)` and `b_5` at bit 5. -/
def digBody : List Instr :=
  bitTo .r8 436 ++ bitTo .r9 1 ++ [.alu .xor .r9 (.reg .r8)] ++ bitTo .r11 88 ++ [.alu .xor .r11 (.reg .r8),
   .lea .r9 { base := .r9, index := some .r11, scale := 2 }] ++ bitTo .r11 175 ++ [.alu .xor .r11 (.reg .r8),
   .lea .rdx { base := .r11, index := some .r11, scale := 2 }, .alu .xor .r9 (.reg .rdx),
   .lea .r9 { base := .r9, index := some .r11, scale := 4 }] ++ bitTo .r11 262 ++ [.alu .xor .r11 (.reg .r8),
   .lea .r9 { base := .r9, index := some .r11, scale := 8 }] ++ bitTo .r11 349 ++ [.alu .xor .r11 (.reg .r8),
   .shift .shl .r11 4, .alu .add .r9 (.reg .r11), .shift .shl .r8 5, .alu .or .r9 (.reg .r8),
   .store8 { base := .rdi, index := some .rbx, disp := MK } .r9, .alu .add .rbx (.imm 1), .alu .cmp .rbx (.imm 87)]

def digits : Prog isa :=
  .seq (.block [.alu32 .xor .rbx (.reg .rbx)]) (.loop (.block digBody) .ne)

/-! ## The lookup -/

/-- The scalar part: `k7` from bit 5 of column `rcx`'s digit, and `rcx = 2 ^ idx` from its low 5 bits. -/
def selScal : List Instr :=
  [.movzx8 .rax { base := .rdi, index := some .rcx, disp := MK },
   .mov .rdx (.reg .rax), .shift .shr .rdx 5, .alu .sub .rdx (.imm 1), .alu .and .rdx (.imm 15), .kmovwK .k7 .rdx,
   .alu .and .rax (.imm 31), .mov .rcx (.reg .rax), .mov32 .rax (.imm 1), .shiftCl .shl .rax, .mov .rcx (.reg .rax)]

/-- Slot pair `t`'s mask: lane `j` all ones where `2 ^ idx` has bit `4 t + j`. -/
def selMask (t : Nat) : List Instr :=
  [.evLoad (vreg (21 + t)) (at_ .r9 (32 * t)), .eop (.bin .vpandq (vreg (21 + t)) (vreg (21 + t)) (vreg 20)),
   .eop (.bin .vpsubq (vreg (21 + t)) (vreg 19) (vreg (21 + t))), .eop (.vpsraq (vreg (21 + t)) (vreg (21 + t)) 63)]

def selMasks : List Instr :=
  selScal ++ [.eop (.vmovq (vreg 20) .rcx), .eop (.vpbroadcastq (vreg 20) (vreg 20)),
   .eop (.bin .vpxorq (vreg 19) (vreg 19) (vreg 19)), .lea .r9 (at_ .r10 selOff)] ++ (List.range 8).flatMap selMask

/-- Slot pair `t` of the table, at `r11`, under its mask, into `ymm16` (`x`) and `ymm17` (`n`). -/
def selTerm (t : Nat) : List Instr :=
  [.evLoad (vreg 18) (at_ .r11 (tab.getD t (0, 0)).1), .eop (.vpternlogq (vreg 16) (vreg (21 + t)) (vreg 18) 248),
   .evLoad (vreg 18) (at_ .r11 (tab.getD t (0, 0)).2), .eop (.vpternlogq (vreg 17) (vreg (21 + t)) (vreg 18) 248)]

def selRed (r : Nat) : List Instr :=
  [.eop (.vpermq (vreg 18) (vreg r) 78), .eop (.bin .vporq (vreg r) (vreg r) (vreg 18)),
   .eop (.vpermq (vreg 18) (vreg r) 177), .eop (.bin .vporq (vreg r) (vreg r) (vreg 18))]

/-- One limb (at `r11`): the entry's `x` and `n` (negated with `8 p` under `k7`) into lanes 2 and 3 of the slot `d`. -/
def selLimb (d : Nat) : List Instr :=
  [.eop (.bin .vpxorq (vreg 16) (vreg 16) (vreg 16)), .eop (.bin .vpxorq (vreg 17) (vreg 17) (vreg 17))] ++
  (List.range 8).flatMap selTerm ++ selRed 16 ++ selRed 17 ++
  [.evBroadcastLoad (vreg 18) (at_ .r11 (CS + 8)), .kAddSub true (vreg 17) .k7 (vreg 18) (vreg 17),
   .evLoad (vreg 19) (at_ .r11 d), .eop (.bin .vpxorq (vreg 18) (vreg 18) (vreg 18)),
   .kAddSub false (vreg 19) .k4 (vreg 16) (vreg 18), .kAddSub false (vreg 19) .k5 (vreg 17) (vreg 18),
   .evStore (at_ .r11 d) (vreg 19)]

/-- The lookup of column `rcx`'s entry into lanes 2 and 3 of the slot `d`. -/
def lookup (pre : List Instr) (d : Nat) : Prog isa :=
  .seq (.block (pre ++ selMasks ++ [.lea .r11 (at_ .rdi 0), .mov32 .rcx (.imm 11)]))
    (.loop (.block (selLimb d ++ [.alu .add .r11 (.imm 32), .alu .sub .rcx (.imm 1)])) .ne)

/-! ## The plane -/

/-- The working state's slot. -/
def ST : Nat := 4032

/-- Lane `l` of limb `j` of the state, broadcast. -/
def stL (j l : Nat) : MemOp := at_ .rdi (ST + 32 * j + 8 * l)

/-- Round 1's factor: `(H - s - t + 3 p, s, H - s + 2 p, t)` into `ymm0`–`ymm10` (`k6` lanes 0 and 2). -/
def r1 : List Instr := (List.range 11).flatMap fun j =>
  [.evLoad (vreg j) (at_ .rdi (PS + 32 * j)), .kAddSubBcst false (vreg j) .k6 (vreg j) (stL j 3),
   .kAddSubBcst true (vreg j) .k6 (vreg j) (stL j 0), .kAddSubBcst true (vreg j) .k2 (vreg j) (stL j 2),
   .kAddSubBcst false (vreg j) .k3 (vreg j) (stL j 0), .kAddSubBcst false (vreg j) .k5 (vreg j) (stL j 2)]

/-- The other factor: lanes `(0, 0, 2, 3)` of the first. -/
def perm1 : List Instr := (List.range 11).map fun j => .eop (.vpermq (vreg (11 + j)) (vreg j) 224)

/-- Round 2's factors from round 1's product `(e, G, u, t')`: `F = G - u + 2 p`, `(e, eta, F, t')` and `(G, F, F, F)`. -/
def r2 : List Instr := .eop (.bin .vpxorq (vreg 26) (vreg 26) (vreg 26)) :: (List.range 11).flatMap fun j =>
  [.eop (.vpermq (vreg 22) (vreg j) 85), .eop (.vpermq (vreg (11 + j)) (vreg j) 170),
   .eop (.bin .vpsubq (vreg (11 + j)) (vreg 22) (vreg (11 + j))), .evBroadcastLoad (vreg 24) (at_ .rdi (PS + 32 * j + 16)),
   .eop (.bin .vpaddq (vreg (11 + j)) (vreg (11 + j)) (vreg 24)), .kAddSubBcst false (vreg j) .k3 (vreg 26) (stL j 1),
   .kAddSub false (vreg j) .k4 (vreg (11 + j)) (vreg 26), .kAddSub false (vreg (11 + j)) .k2 (vreg 22) (vreg 26)]

/-- `ymm0`–`ymm10` into the state's slot. -/
def stSt : List Instr := (List.range 11).map fun j => .evStore (at_ .rdi (ST + 32 * j)) (vreg j)

/-- One doubling of the state in its slot. -/
def dblCode : Prog isa :=
  .seq (.block (kpre 5 16 ++ r1)) <| .seq (.block carA) <| .seq (.block perm1) <| .seq (mlP false false) <|
  .seq (.block r2) <| .seq (mlP true false) (.block stSt)

def dblP : Prog isa := .call "vg_p521_plane_dbl_ifma" dblCode

/-- `n` doublings, counted down in `rbx`. -/
def dblLoop (n : Nat) : Prog isa :=
  .seq (.block [.mov32 .rbx (.imm (BitVec.ofNat 32 n))])
    (.loop (.seq dblP (.block [.alu .sub .rbx (.imm 1), .alu .test .rbx (.reg .rbx)])) .ne)

/-- The lanes of input 0, plainly. -/
def idLanes : List (List Lanes.LT) := (List.range 4).map fun k => [⟨0, k, 1, false⟩]

/-- The state into the slot at `d`. -/
def saveSt (d : Nat) : Prog isa := steps [.lin [ST / 32 + 32] [⟨d / 32 + 32, idLanes⟩]]

/-- The states for 0, 1, 87, 174, 261, 348 and 435 doublings (the last left in the state's slot). -/
def plane : Prog isa :=
  .seq (.block setPS) <| .seq (saveSt 5536) <| .seq dblP <| .seq (saveSt 5888) <| .seq (dblLoop 86) <|
  .seq (saveSt 6240) <| .seq (dblLoop 87) <| .seq (saveSt 6592) <| .seq (dblLoop 87) <| .seq (saveSt 6944) <|
  .seq (dblLoop 87) <| .seq (saveSt 7296) <| dblLoop 87

/-! ## The comb -/

/-- The chain's 87 columns, `rbx` from 87 down: column `rbx - 1`, with the lookup of column `rbx - 2` (mod 87). -/
def chain : Prog isa :=
  .seq (.block [.mov32 .rbx (.imm 87)]) <|
  .loop (.seq (lookup [.lea .rcx { base := .rbx, disp := -2 }, .mov .rdx (.reg .rcx), .shift .sar .rdx 63,
      .alu .and .rdx (.imm 87), .alu .add .rcx (.reg .rdx)] TS)
    (.seq (steps bodySteps) (.block [.alu .sub .rbx (.imm 1)]))) .ne

/-- `[k]P` into `R` (twice its projective coordinates, in Montgomery's form, below `p`), for the odd `k` at `KS` and
`P` at `PX`, `PY` in Montgomery's form. -/
def combWin (M : Mod) : Prog isa :=
  .seq (.block (setConst 18 P521.S3 (2 ^ 576))) <| .seq (P521.point M) <|
  .seq (.block (WinCfg.addConst 9 P521.KS U0 combC)) <| .seq digits <|
  .seq (.block ([.leaSym .r10 constsName] ++ LanesK.kInit ++ setC)) <|
  .seq (steps entSteps) <| .seq plane <| .seq (steps tblSteps) <| .seq (.block setOne) <|
  .seq (lookup [.mov32 .rcx (.imm 86)] TS) <| .seq (steps initSteps) <| .seq chain <| .seq (steps finSteps) <|
  .seq (.block (setConst 34 P521.KB P521.knum ++ [.mov .r10 (.reg .rdi), .alu .add .r10 (.imm (BitVec.ofNat 32 P521.KB))])) <|
  P521.toW M

end VG.Impl.Fe48.X86_64.P521C6
