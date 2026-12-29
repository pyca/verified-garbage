module

public import VerifiedGarbage.Impl.Ecdsa.AArch64.CombLC
public import VerifiedGarbage.Proof.Ecdsa.AArch64.CombL
public import VerifiedGarbage.Proof.Weierstrass.AArch64.TCombLoopC
import VerifiedGarbage.Proof.Ecdsa.AArch64.Lays
import VerifiedGarbage.Proof.Framework.Omega

/-!
# ECDSA on AArch64: the fixed-base comb of many rounds, its products woven with the selections

`CombLC.comb c name w nc st r` computes `[k]G` (`combLC_ok`), by `TCombCfg.combLC_ok`'s comb.
-/

@[expose] public section

namespace VG.Proof.Ecdsa.AArch64

open VG VG.AArch64 VG.Impl.Mont.AArch64 VG.Impl.Mont VG.Impl.Weierstrass.AArch64 VG.Impl.Weierstrass
open VG.Impl.Ecdsa.AArch64
open VG.Proof.Mont.AArch64 VG.Proof.Mont VG.Proof.Weierstrass.AArch64 VG.Proof.Weierstrass Spec.Weierstrass
open VG.Proof.Ecdsa.Verify.AArch64 (HFixed)

/-- `CombLC.comb` is a comb for the signature. -/
theorem combLC_ok {c : VG.Impl.Ecdsa.AArch64.Cfg} (hc : BaseCfgOk c) (hC : Law c.C) {w nc st r q : Nat}
    {P : Point c.C} (h : CombLOk c w nc st r q P) (hnc : 3 ≤ nc) (hst : 2 ≤ st)
    (hfld : (prodField? (CombL.cfgL c w nc st).M).isSome = true)
    (hsl : prodSlots (maddZIP (CombL.cfgL c w nc st).S (CombL.cfgL c w nc st).A (CombL.cfgL c w nc st).E
      (CombL.cfgL c w nc st).zzz) = true)
    (hneg : ((CombL.cfgL c w nc st).negYBy ((CombL.cfgL c w nc st).hsignMaskR st)).all (fun i => !clobbers i .x30) = true)
    {name : String} (hload : (CombL.cfgL c w nc st).loadE.all (fun i => !clobbers i .x21) = true) :
    CombCorrect c (CombLC.comb c name w nc st r) := by
  have hZ := h.hcomb hc hC
  obtain ⟨F, hF⟩ := Option.isSome_iff_exists.mp hfld
  unfold CombLC.comb
  intro base k T s
  refine combWith_ok hc hC h ?_
  intro base T s B g hs hM hX hsafe
  exact VG.Proof.Weierstrass.AArch64.combLC_ok
    ⟨⟨hZ.O, hZ.V, hZ.ord, hZ.kb, hnc, hst, hZ.sum, hZ.quiet, hload⟩, hs, hM, hX, hsafe⟩ ⟨hF, hsl, hneg⟩

end VG.Proof.Ecdsa.AArch64
