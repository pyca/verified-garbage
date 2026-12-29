module

public import VerifiedGarbage.Impl.P256.HCombW
public import VerifiedGarbage.Proof.Weierstrass.AArch64.Forward.OptimizeOk
public import VerifiedGarbage.Proof.Weierstrass.AArch64.JacTiming
import VerifiedGarbage.Proof.Weierstrass.AArch64.Blocks
import VerifiedGarbage.Proof.Weierstrass.AArch64.Forward.Double

@[expose] public section

/-! The forwarded field program of P-256's woven comb (`Impl.P256.HCombW.program`) refines `fprogB`'s,
from a certificate (`Case`). -/

namespace VG.Proof.Weierstrass.AArch64.Forward.HCombW
open VG VG.AArch64 VG.Impl.Mont VG.Impl.Weierstrass VG.Impl.Weierstrass.AArch64
open VG.Proof.Mont VG.Proof.Mont.AArch64
open VG.Impl.P256.HCombW

def original := fprog VG.Impl.P256.HCombW.K.M operations
def optimized := VG.Impl.Weierstrass.AArch64.Forward.optimize original

structure Case : Prop where
  checked : OptChecked 8192 original optimized
  leftBound : ∀ i∈original,instrBound i≤8192
  rightBound : ∀ i∈optimized,instrBound i≤8192
  clob : ∀ r∈optimized.flatMap instrClob,r∈VG.Proof.Mont.AArch64.clob 4

theorem refinement (c : Case) {M : Mod} {ops : List FOp}
    (sel : selected M ops)
    {base : Addr} {size : Nat} {s : State} (hs : Scr s base size) (hsize : 8192≤size)
    {Q : State → Prop} (hq : WP isa (fprogB M ops) s Q) :
    WP isa (program M ops) s fun t =>
      ∃ u,Q u ∧ t.mem=u.mem ∧ KeepRegs (VG.Proof.Mont.AArch64.clob M.n) s t := by
  rw [program,ite_eq_left sel]
  obtain ⟨rfl,rfl⟩ := sel
  have h := c.checked.refine (by decide) (by decide) hs
    (fun i hi => Nat.le_trans (c.leftBound i hi) hsize)
    (fun i hi => Nat.le_trans (c.rightBound i hi) hsize) ((fprogB_wp _ _ (callOf_small (by decide))).mp hq)
  exact WP.mono h fun t ⟨u,hu,he,hk⟩ => ⟨u,hu,he,hk.mono c.clob⟩

theorem field_ok (c : Case) {M : Mod} {base : Addr} {size m : Nat} [NeZero m]
    {Sl : Nat → Prop} (hL : Lay M size Sl) (hAl : Aligned M Sl)
    (hm : UnitMod m (2^(64*M.n))) (hsize : 8192≤size) (ops : List FOp)
    {V : List Nat} {E : Nat → Fin m} {s : State} (hI : Inv M base size m Sl V E s)
    (hSl : ∀ op∈ops,∀ x∈op.out::op.ins,Sl x) (hLo : ∀ op∈ops, Low M (op.out::op.ins))
    (hV : readsOk ops V=true) :
    WP isa (program M ops) s fun t =>
      ProgKeep M base (ops.map FOp.out) s t ∧
      Inv M base size m Sl (validAfter ops V) (runOps ops E) t := by
  have hb := fprogB_ok (share := false) hL hAl hm ops hI hSl hLo hV
  by_cases sel : selected M ops
  · exact WP.mono (refinement c sel hI.scr hsize hb)
      fun _ ⟨_,⟨hk,hi⟩,he,kt⟩ => transfer_post he kt hk hi
  · rw [program,ite_eq_right sel]
    exact hb

end VG.Proof.Weierstrass.AArch64.Forward.HCombW
