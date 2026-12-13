module

public import VerifiedGarbage.Impl.P384.X86_64.PairProg
public import VerifiedGarbage.Impl.Weierstrass.X86_64.TCombHJ

/-!
# P-384's signed comb by products two at a time, on x86-64

The signed comb of `TCombCfg.combHJ` (`Impl/Weierstrass/X86_64/TCombHJ.lean`) for P-384's 16
combs of 6 teeth in 4 rounds, all its combs in one loop (`rbx = c + 16 r + 1` counting down), but:

* its table plain (not in Montgomery's form) and by columns (`tcombWordsCols`, at the static
  `tsym`), each entry selected one step ahead, during the previous comb's mixed addition: the
  calls of `vg_p384_mul2` (and `vg_p384_unit`) run its units (`selUnit`), 16 of them a selection,
  from the column pointer and the counter that `selSet` sets, and `fold` stores the entry to
  `E.x`, `E.y`;
* `A`'s `ZZ` and `ZZZ` scaled by `R`, so that the mixed addition of a plain entry
  (`maddP`) is the sum's (`R²` in `ZZ` and `ZZZ` at the start, `A`'s `X` and `Y` the entry's
  times `R²`), and the doubling (`dblP`) and the end unscale them by a product with the
  integer 1 (`setOne`, in `E.y`);
* the doubling's and the end's units read the table under a mask that is never set
  (`zeroSel`: index zero), so that they keep the accumulators.

`rsi`, which the products change, is kept at `RSIW` and restored at the end; `rbx` at `RBXW`
while the next selection is set up for comb `rbx - 1` (comb `0` again after comb `0`).
-/

@[expose] public section

namespace VG.Impl.P384.X86_64.Pairs

open VG.X86_64 VG.Impl.Mont VG.Impl.Mont.X86_64 VG.Impl.Weierstrass VG.Impl.Weierstrass.X86_64

/-- Where `rbx` is kept while the next selection is set up: the last word of `EM`'s slot. -/
def RBXW : Nat := 2024
/-- Where `rsi` is kept: the word past the planes of the bits of the scalar. -/
def RSIW : Nat := 2608

/-- `R² mod p`. -/
def rrP : Nat := 115792089291236088764149366330485615516483229599873605960255493794524727083009

variable (K : TCombCfg) (tsym : String) (oneS : Nat)

/-- The mixed addition's slots: `A`, `ZZZ` in `S.t5`, the entry in `E.x`, `E.y`, the
temporaries `E.z`, `S.t0`, …, `S.t4`, `neg`, the integer 1 not read (`oneS`), zero. -/
def sm : PSl :=
  ⟨K.A.x, K.A.y, K.A.z, K.S.t5, K.E.x, K.E.y, K.E.z, K.S.t0, K.S.t1, K.S.t2, K.S.t3, K.S.t4, K.neg, oneS, K.zero⟩

/-- The doubling's slots: the mixed addition's, but the integer 1 in `E.y` and `oneS` (not read)
for the entry's `y`. -/
def sd : PSl := { sm K oneS with ys := oneS, one := K.E.y }

/-- The selection's start: the column pointer `rdx` to `COLP`, the counter `[1, 1, 2, 2]` to
`CTR`, its step `[2, 2, 2, 2]` in `xmm14`, the index `r8` in every doubleword of `xmm15`, and the
accumulators cleared if `clr`, through `rax`, `xmm12` and `xmm13`. -/
def selSet (clr : Bool) : List Instr :=
  [.store (sc COLP) .rdx, .mov32 .rax (.imm 1), .xop (.movq .xmm12 .rax), .mov32 .rax (.imm 2),
    .xop (.movq .xmm13 .rax), .xop (.pshufd .xmm14 .xmm13 0), .xop (.bin .punpckldq .xmm12 .xmm13),
    .xop (.pshufd .xmm12 .xmm12 0x50), .movdquStore (sc CTR) .xmm12, .xop (.movq .xmm15 .r8),
    .xop (.pshufd .xmm15 .xmm15 0)] ++
  if clr then (List.range 12).map fun q => .xop (.bin .pxor (selX q) (selX q)) else []

/-- The selection of entry `r8` of comb `rbx mod 16`'s table (`selSetupG` of the table at `tsym`), through
`rax`, `rcx` and `rdx`. -/
def selBegin : List Instr := TCombCfg.selSetupG { K with tsym := tsym } 4 16 ++ selSet true

/-- Units that keep the accumulators: index zero, the column pointer at the table. -/
def zeroSel : List Instr := [.leaSym .rdx tsym, .alu32 .xor .r8 (.reg .r8)] ++ selSet false

/-- The 16 units of a selection, outside the products, counted in `rcx`. -/
def selLoop : Prog isa :=
  .seq (.block [.mov32 .rcx (.imm 16)]) (.loop (.block (selUnit ++ [.alu .sub .rcx (.imm 1)])) .ne)

/-- Accumulator `q`'s two quadwords or'd into its low one. -/
def foldQ (q : Nat) : List Instr :=
  [.xop (.bin .movdqa .xmm12 (selX q)), .xop (.bin .punpckhqdq .xmm12 .xmm12), .xop (.bin .por (selX q) .xmm12)]

/-- The selected entry from the accumulators to `E.x` and `E.y` (contiguous). -/
def fold : List Instr :=
  (List.range 12).flatMap foldQ ++ (List.range 6).flatMap fun i =>
    [.xop (.bin .punpcklqdq (selX (2 * i)) (selX (2 * i + 1))), .movdquStore (sc (K.E.x + 16 * i)) (selX (2 * i))]

/-- `rbx` kept at `RBXW`, and `rbx = rbx - 1` but `0` for `0`, through `rax`. -/
def clamp : List Instr :=
  [.store (sc RBXW) .rbx, .mov .rax (.reg .rbx), .alu .sub .rax (.imm 1), .alu .adc .rax (.imm 0),
    .mov .rbx (.reg .rax)]

/-- The next selection, of comb `rbx - 1` (`0` for `rbx = 0`), then `rbx` back. -/
def nextSel : List Instr := clamp ++ K.hdigit 1 0 ++ selBegin K tsym ++ [.mov .rbx (.mem (sc RBXW))]

/-- The integer 1 in `E.y`, and units that keep the accumulators. -/
def oneZero : List Instr := setConst 6 K.E.y 1 ++ zeroSel tsym

/-! The pieces the start and the steps share, as functions (`vg_p384_comb_*`): the entry folded, negated,
the next selection set up, its 16 units, and the integer 1 with the selection that keeps the accumulators. -/

/-- `fold`, as a function. -/
def foldC : Prog isa := .call "vg_p384_comb_fold" (.block (fold K))
/-- `hnegY`, as a function. -/
def negC : Prog isa := .call "vg_p384_comb_negy" (.block (K.hnegY 1 0))
/-- `nextSel`, as a function. -/
def nextC : Prog isa := .call "vg_p384_comb_next" (.block (nextSel K tsym))
/-- `selLoop`, as a function. -/
def selC : Prog isa := .call "vg_p384_comb_sel" selLoop
/-- `oneZero`, as a function. -/
def oneC : Prog isa := .call "vg_p384_comb_one" (.block (oneZero K tsym))

/-- Comb `rbx - 1 = c + 16 r`: its entry from the accumulators, negated if its top tooth is clear,
the next selection set up, the mixed addition (with the next selection's units), `rbx` back from
`RBXW` (the products change it), then `A` doubled where that was comb `0` of a round but round `0`,
and `ZF` for `rbx = 0`. -/
def stepP : Prog isa :=
  .seq (foldC K) <| .seq (.block [.alu .sub .rbx (.imm 1)]) <| .seq (negC K) <| .seq (nextC K tsym) <|
  .seq (pprog K.M (maddP (sm K oneS))) <|
  .seq (.block (.mov .rbx (.mem (sc RBXW)) :: TCombCfg.modNc 4 16 ++ [.alu .test .rax (.reg .rax)])) <|
  .ite .ne (.block [.alu .test .rbx (.reg .rbx)])
    (.seq (.block [.alu .test .rbx (.reg .rbx)])
      (.ite .e (.block []) (.seq (oneC K tsym) (.seq (pprog K.M (dblP (sd K oneS)))
        (.block [.mov .rbx (.mem (sc RBXW)), .alu .test .rbx (.reg .rbx)])))))

/-- The signed comb: `rsi` kept; `A` the entry of comb 15 of round 3 times `R²` (`X`, `Y`) and
`R²` (`ZZ`, `ZZZ`); the next selection; the loop (`stepP`); `ZZ` and `ZZZ` unscaled, `A` in
projective coordinates `(X·ZZZ : Y·ZZ : ZZ·ZZZ)`, with `Y` one where `Z = 0` (`outFix`); `rsi`
back. -/
def combP : Prog isa :=
  .seq (.block ([.store (sc RSIW) .rsi, .mov32 .rbx (.imm 63)] ++ K.hdigit 1 0 ++ selBegin K tsym)) <|
  .seq selC <|
  .seq (foldC K) <| .seq (negC K) <|
  .seq (.block (setConst 6 K.A.z rrP ++ copy 6 K.S.t5 K.A.z ++ zeroSel tsym)) <|
  .seq (pprog K.M [.mul2 K.A.x K.E.x K.A.z K.A.y K.E.y K.A.z]) <|
  .seq (.block [.mov32 .rbx (.imm 63)]) <| .seq (nextC K tsym) <|
  .seq selC <|
  .seq (.loop (stepP K tsym oneS) .ne) <|
  .seq (oneC K tsym) <|
  .seq (pprog K.M [.mul2 K.A.z K.A.z K.E.y K.S.t5 K.S.t5 K.E.y, .mul2 K.A.x K.A.x K.S.t5 K.A.y K.A.y K.A.z,
    .mul2 K.A.z K.A.z K.S.t5 K.E.z K.zero K.zero]) <|
  .block (K.outFix ++ [.mov .rsi (.mem (sc RSIW))])

end VG.Impl.P384.X86_64.Pairs
