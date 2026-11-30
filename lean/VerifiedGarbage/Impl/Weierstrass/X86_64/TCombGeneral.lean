module

public import VerifiedGarbage.Impl.Weierstrass.X86_64.TComb
public import VerifiedGarbage.Impl.Weierstrass.X86_64.WinJacOddP

/-!
# Short Weierstrass curves on x86-64: the fixed-base comb for any `a`

The comb of `Impl/Weierstrass/X86_64/TComb.lean` (`TCombCfg.comb`), its
additions by the complete formulas for any `a` (`rcb`, Renes, Costello and
Batina's Algorithm 1) rather than those for `a = -3`: for a curve such as
brainpoolP256r1, whose `a` is not `-3`. The entry, selected and negated as
there, is added to `A` with `a R mod p` in `S.a` and `3 b R mod p` in the slot
of `-y` (`neg`), which the negation has finished with, set each iteration
(`b3`, a constant), so that the comb's other slots are those of
`TCombCfg.comb`. The addition is a call of `fn`, whose code the window method
of the curve's verification calls too (`WinCfg.stepA`). As there, `A` takes
the sum unless the digit is zero. This is AArch64's `TCombCfg.generalComb`
(`Impl/Weierstrass/AArch64/TCombGeneral.lean`).
-/

@[expose] public section

namespace VG.Impl.Weierstrass.X86_64.TCombCfg

open VG.X86_64 VG.Impl.Mont VG.Impl.Mont.X86_64 VG.Impl.Weierstrass

variable (K : TCombCfg)

/-- The complete addition's slots: `K.S`, with `3 b R mod p` in `neg`. -/
def generalS : RcbSlots := { K.S with b3 := K.neg }

/-- The magnitude in `r8` broadcast to `xmm13`, one to `xmm12` and the counter
`xmm11`, the accumulators cleared, and `rcx` the entries to go through. -/
def selInitL : List Instr :=
  [.xop (.movq .xmm13 .r8), .xop (.pshufd .xmm13 .xmm13 0), .mov32 .rcx (.imm 1),
    .xop (.movq .xmm12 .rcx), .xop (.pshufd .xmm12 .xmm12 0), .xop (.bin .movdqa .xmm11 .xmm12)] ++
  ((List.range K.M.n).map (fun c => .xop (.bin .pxor (selAcc c) (selAcc c)))) ++
  [.mov32 .rcx (.imm (BitVec.ofNat 32 K.H))]

/-- The entry at `rdx` kept in the accumulators under its mask (`selEntryX`),
and `rdx` at the next. -/
def selBodyL : List Instr :=
  selEntryX (16 * K.M.n) K.M.n 1 ++
    [.alu .add .rdx (.imm (BitVec.ofNat 32 (16 * K.M.n))), .alu .sub .rcx (.imm 1)]

/-- `select` with a loop over the table's entries. -/
def selectL : Prog isa :=
  .seq (.block (K.selSetup ++ K.selInitL)) <| .seq (.loop (.block K.selBodyL) .ne) <|
  .block ((List.range K.M.n).map (fun c => .movdquStore (sc (K.E.x + 16 * c)) (selAcc c)) ++ K.selOne)

/-- Iteration `j = rbx - 1`: `step`, adding by a call `fn` of `rcb` (inline if
none), with `3 b R mod p` (`b3`) put in `neg` first. -/
def generalStep (b3 : Nat) (fn : Option String) (publicLookup : Bool := false) : Prog isa :=
  .seq (.block ([.alu .sub .rbx (.imm 1)] ++ K.digit)) <|
  .seq (if publicLookup then .block K.selectPublic else K.selectL) <|
  .seq (.block K.negY) <|
  .seq (.block (setConst K.M.n K.neg b3)) <|
  .seq (match fn with
    | some f => .call f (fprogB K.M (rcb K.generalS K.A K.E K.D))
    | none => fprogB K.M (rcb K.generalS K.A K.E K.D)) <|
  .block (K.digit ++ eqMask 0 ++ selPt K.M.n K.A K.D K.A ++ [.alu .test .rbx (.reg .rbx)])

/-- `[k]G` into `A`, by `generalStep`. -/
def generalComb (b3 : Nat) (fn : Option String) (publicLookup : Bool := false) : Prog isa :=
  .seq (.block K.init) (.loop (K.generalStep b3 fn publicLookup) .ne)

end VG.Impl.Weierstrass.X86_64.TCombCfg
