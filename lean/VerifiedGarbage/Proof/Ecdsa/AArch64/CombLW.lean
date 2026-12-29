module

public import VerifiedGarbage.Impl.Ecdsa.AArch64.CombLW
public import VerifiedGarbage.Proof.Ecdsa.AArch64.CombL
public import VerifiedGarbage.Proof.Weierstrass.AArch64.TCombLoopW
import VerifiedGarbage.Proof.Ecdsa.AArch64.Lays
import VerifiedGarbage.Proof.Framework.Omega

/-!
# ECDSA on AArch64: the fixed-base comb of a few rounds, its additions woven with the selections

`CombLW.comb c w nc st r madd ar` computes `[k]G` (`combLW_ok`), by `TCombCfg.combLW_ok`'s comb.
-/

-- separate module: the comb is generic in the curve, and P-224's comb is to use it as P-256's does.

@[expose] public section

namespace VG.Proof.Ecdsa.AArch64

open VG VG.AArch64 VG.Impl.Mont.AArch64 VG.Impl.Mont VG.Impl.Weierstrass.AArch64 VG.Impl.Weierstrass
open VG.Impl.Ecdsa.AArch64
open VG.Proof.Mont.AArch64 VG.Proof.Mont VG.Proof.Weierstrass.AArch64 VG.Proof.Weierstrass Spec.Weierstrass
open VG.Proof.Ecdsa.Verify.AArch64 (HFixed)

/-- `CombLW.comb` of the scalar at slot `src`, from any state with what it reads: `combWithG_ok`, its loop by
`combLW_ok` of `TCombLoopW.lean`. -/
theorem combLWG_ok {c : VG.Impl.Ecdsa.AArch64.Cfg} (hc : BaseCfgOk c) (hC : Law c.C) {w nc st r q : Nat}
    {P : Point c.C} (h : CombLOk c w nc st r q P) (hnc : 3 ≤ nc) (hst : 2 ≤ st)
    {arM ar : Mod → List FOp → Prog isa} {mc : List Instr} {name : String} {X : List Reg}
    (har : FieldCompilerCorrect arM (size c))
    (hblk : arM (CombL.cfgL c w nc st).M (maddZIP (CombL.cfgL c w nc st).S (CombL.cfgL c w nc st).A
      (CombL.cfgL c w nc st).E (CombL.cfgL c w nc st).zzz) = .block mc)
    (hck : HWChecks (CombL.cfgL c w nc st) (size c) mc)
    (hload : (CombL.cfgL c w nc st).loadE.all (fun i => !clobbers i .x21) = true)
    (hon : FieldCompilerOn (CombL.cfgL c w nc st).M c.C X ar (size c))
    (hX : ∀ r ∈ X, r ∈ tcombClob (CombL.cfgL c w nc st).M.n ∧ r ≠ .x19)
    {src : Nat} (hsrc : src < 45) (hsrcT : src ≠ TMP) (hsrc01 : src ∉ [T0, T1])
    {base : Addr} {k : Nat} {T : Addr} {s : State} (hs : Scr s base (size c))
    (hm : ModOkA c.combCfg.M (size c) c.C.p s.mem base) (hf : HFixed c base s T)
    (hkK : wordsVal s.mem base (c.sl src) c.n = k) :
    WP isa (CombLW.comb c src w nc st r ((CombL.cfgL c w nc st).maddCallW name mc) ar) s fun s' =>
      KeepRegs (tcombClob c.combCfg.M.n) s s' ∧
      Unch base (hPrepW c ++ tcombW (CombL.cfgL c w nc st)) s.mem s'.mem ∧
      ModOkA c.combCfg.M (size c) c.C.p s'.mem base ∧
      (∀ x ∈ [c.combCfg.A.x, c.combCfg.A.y, c.combCfg.A.z], wordsVal s'.mem base x c.combCfg.M.n < c.C.p) ∧
      (k < c.C.n → Rep c.C (tmv c.C c.combCfg.M.n base s' c.combCfg.A.x)
        (tmv c.C c.combCfg.M.n base s' c.combCfg.A.y) (tmv c.C c.combCfg.M.n base s' c.combCfg.A.z)
        (mul k (G c.C))) := by
  have hZ := h.hcomb hc hC
  unfold CombLW.comb
  refine combWithG_ok hc hC h ?_ hsrc hsrcT hsrc01 hs hm hf hkK
  intro base T s B g hs hM hF hsafe
  exact VG.Proof.Weierstrass.AArch64.combLW_ok (name := name) hon hX
    ⟨⟨hZ.O, hZ.V, hZ.ord, hZ.kb, har, hblk, hck, hnc, hst, hZ.sum, hZ.quiet, hload⟩, hs, hM, hF, hsafe⟩

/-- `CombLW.comb` of a signature's scalar slot is a comb for the signature. -/
theorem combLW_ok {c : VG.Impl.Ecdsa.AArch64.Cfg} (hc : BaseCfgOk c) (hC : Law c.C) {w nc st r q : Nat}
    {P : Point c.C} (h : CombLOk c w nc st r q P) (hnc : 3 ≤ nc) (hst : 2 ≤ st)
    {arM ar : Mod → List FOp → Prog isa} {mc : List Instr} {name : String} {X : List Reg}
    (har : FieldCompilerCorrect arM (size c))
    (hblk : arM (CombL.cfgL c w nc st).M (maddZIP (CombL.cfgL c w nc st).S (CombL.cfgL c w nc st).A
      (CombL.cfgL c w nc st).E (CombL.cfgL c w nc st).zzz) = .block mc)
    (hck : HWChecks (CombL.cfgL c w nc st) (size c) mc)
    (hload : (CombL.cfgL c w nc st).loadE.all (fun i => !clobbers i .x21) = true)
    (hon : FieldCompilerOn (CombL.cfgL c w nc st).M c.C X ar (size c))
    (hX : ∀ r ∈ X, r ∈ tcombClob (CombL.cfgL c w nc st).M.n ∧ r ≠ .x19) :
    CombCorrect c (CombLW.comb c K w nc st r ((CombL.cfgL c w nc st).maddCallW name mc) ar) := by
  have hZ := h.hcomb hc hC
  unfold CombLW.comb
  intro base k T s
  refine combWith_ok hc hC h ?_
  intro base T s B g hs hM hF hsafe
  exact VG.Proof.Weierstrass.AArch64.combLW_ok (name := name) hon hX
    ⟨⟨hZ.O, hZ.V, hZ.ord, hZ.kb, har, hblk, hck, hnc, hst, hZ.sum, hZ.quiet, hload⟩, hs, hM, hF, hsafe⟩

end VG.Proof.Ecdsa.AArch64
