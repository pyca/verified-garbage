module

public import VerifiedGarbage.Impl.Ecdsa.P224.AArch64
public import VerifiedGarbage.Proof.Weierstrass.AArch64.Forward.OptimizeOk
public import VerifiedGarbage.Proof.Weierstrass.AArch64.FprogJ
import VerifiedGarbage.Proof.Weierstrass.AArch64.Blocks
import VerifiedGarbage.Proof.Weierstrass.AArch64.Forward.Double
import VerifiedGarbage.Proof.Weierstrass.AArch64.Forward.OptimizeK
import VerifiedGarbage.Proof.Weierstrass.AArch64.Forward.Snapshot
import VerifiedGarbage.Proof.Ed25519.AArch64.RowAcc
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Impl.Ecdsa.P224.AArch64
meta import VerifiedGarbage.Proof.Weierstrass.AArch64.Forward.OptimizeOk
meta import VerifiedGarbage.Proof.Weierstrass.AArch64.FprogJ
meta import VerifiedGarbage.Proof.Weierstrass.AArch64.Blocks
meta import VerifiedGarbage.Proof.Weierstrass.AArch64.Forward.Double
meta import VerifiedGarbage.Proof.Weierstrass.AArch64.Forward.OptimizeK
meta import VerifiedGarbage.Proof.Weierstrass.AArch64.Forward.Snapshot
meta import VerifiedGarbage.Proof.Ed25519.AArch64.RowAcc
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.RegionsSub

@[expose] public section

/-! P-224's woven comb's forwarded mixed addition (`Impl.Ecdsa.AArch64.programP224`) refines
`fprogB`'s, from its certificate, as P-256's (`Forward.HCombW`): so `programP224` is a correct
field compiler. -/

namespace VG.Proof.Weierstrass.AArch64.Forward.P224Madd
open VG VG.AArch64 VG.Impl.Mont VG.Impl.Weierstrass VG.Impl.Weierstrass.AArch64
open VG.Proof.Mont VG.Proof.Mont.AArch64
open VG.Impl.Ecdsa.AArch64 (cfg5P224 programP224 maddSelP224 mixedP224)

def original : List Instr := fprog cfg5P224.M (maddZIP cfg5P224.S cfg5P224.A cfg5P224.E cfg5P224.zzz)
def optimized : List Instr := VG.Impl.Weierstrass.AArch64.Forward.optimize original
materialize_value leftCode := original
forward_state rightCode.lit := optimized
theorem rightCode.lit_eq : optimized=rightCode.lit := optimize_of_lit leftCode.lit_eq (by kernel_rfl)
theorem original_lit : original=leftCode.lit := leftCode.lit_eq
theorem optimized_lit : optimized=rightCode.lit := rightCode.lit_eq

theorem wf : wfK 8192 original (RegSet.empty,false)=true := by
  rw [original_lit]; decide +kernel

theorem leftBound : ∀ i∈original,instrBound i≤8192 := by
  rw [original_lit]; exact bound_of_listAllK (by decide +kernel)

private theorem rightOk : listAllK (instrOkK 8192 (RegSet.ofList (VG.Proof.Mont.AArch64.clob 4))
    [(0,8192)]) rightCode.lit=true := by decide +kernel

theorem rightBound : ∀ i∈optimized,instrBound i≤8192 := by
  rw [optimized_lit]; exact bound_of_instrOk rightOk

theorem clob : ∀ r∈optimized.flatMap instrClob,r∈VG.Proof.Mont.AArch64.clob 4 := by
  rw [optimized_lit]; exact clob_of_instrOk rightOk

theorem checked : OptChecked 8192 original optimized :=
  ⟨rfl,wf,writes_of_bound leftBound,writes_of_bound rightBound⟩

theorem refinement {M : Mod} {ops : List FOp} (sel : maddSelP224 M ops)
    {base : Addr} {size : Nat} {s : State} (hs : Scr s base size) (hsize : 8192≤size)
    {Q : State → Prop} (hq : WP isa (fprogB M ops) s Q) :
    WP isa (programP224 M ops) s fun t =>
      ∃ u,Q u ∧ t.mem=u.mem ∧ KeepRegs (VG.Proof.Mont.AArch64.clob M.n) s t := by
  rw [programP224,ite_eq_left sel]
  obtain ⟨hn4,hf⟩ := sel
  have hq' := (fprogB_wp _ _ (callOf_small (by rw [hn4]))).mp hq
  rw [hf] at hq' ⊢
  have h := checked.refine (by decide) (by decide) hs
    (fun i hi => Nat.le_trans (leftBound i hi) hsize)
    (fun i hi => Nat.le_trans (rightBound i hi) hsize) hq'
  exact WP.mono h fun t ⟨u,hu,he,hk⟩ => ⟨u,hu,he,hk.mono fun r hr => by rw [hn4]; exact clob r hr⟩

theorem compiler_correct {size : Nat} (hsize : 8192≤size) : FieldCompilerCorrect programP224 size := by
  intro M base m _ Sl hL hAl hm ops V E s hI hS hLo hV
  have hb := fprogB_ok (share := false) hL hAl hm ops hI hS hLo hV
  by_cases sel : maddSelP224 M ops
  · exact WP.mono (refinement sel hI.scr hsize hb)
      fun _ ⟨_,⟨hk,hi⟩,he,kt⟩ => transfer_post he kt hk hi
  · rw [programP224,ite_eq_right sel]
    exact hb

/-- `programP224` gives the woven call's block for the mixed addition. -/
theorem madd_block : programP224 cfg5P224.M (maddZIP cfg5P224.S cfg5P224.A cfg5P224.E cfg5P224.zzz) =
    .block mixedP224 := by
  rw [programP224, ite_eq_left ⟨rfl, rfl⟩]; rfl

end VG.Proof.Weierstrass.AArch64.Forward.P224Madd
