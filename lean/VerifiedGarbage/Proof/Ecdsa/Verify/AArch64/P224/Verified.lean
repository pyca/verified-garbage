module

import VerifiedGarbage.Proof.Weierstrass.AArch64.P224Window

public import VerifiedGarbage.Proof.Ecdsa.Verify.Contract
meta import VerifiedGarbage.Proof.Ecdsa.Verify.Contract
import VerifiedGarbage.Proof.Ecdsa.Verify.AArch64.Main
public import VerifiedGarbage.Proof.Ecdsa.Verify.AArch64.JacPrefix
public import VerifiedGarbage.Proof.Ecdsa.Verify.AArch64.P224.Contract
import VerifiedGarbage.Proof.Ecdsa.AArch64.P224.Verified
import VerifiedGarbage.Proof.Ecdsa.AArch64.P224.Comb
public import VerifiedGarbage.Proof.Framework.AArch64.TaintSym
public import VerifiedGarbage.Proof.Weierstrass.AArch64.TCombGeneral
public import VerifiedGarbage.Proof.Ecdsa.AArch64.Abi
import VerifiedGarbage.Proof.Ecdsa.Verify.AArch64.P224.Lit
public import VerifiedGarbage.Impl.Ecdsa.Verify.P224.AArch64
import Batteries.Data.List.Lemmas
meta import VerifiedGarbage.Proof.Ecdsa.Verify.AArch64.Main
meta import VerifiedGarbage.Proof.Ecdsa.Verify.AArch64.JacPrefix
meta import VerifiedGarbage.Proof.Ecdsa.Verify.AArch64.P224.Contract
meta import VerifiedGarbage.Proof.Ecdsa.AArch64.P224.Verified
meta import VerifiedGarbage.Proof.Ecdsa.AArch64.P224.Comb
meta import VerifiedGarbage.Proof.Framework.AArch64.TaintSym
meta import VerifiedGarbage.Proof.Weierstrass.AArch64.TCombGeneral
meta import VerifiedGarbage.Proof.Ecdsa.AArch64.Abi
meta import VerifiedGarbage.Proof.Ecdsa.Verify.AArch64.P224.Lit
meta import VerifiedGarbage.Impl.Ecdsa.Verify.P224.AArch64
meta import Batteries.Data.List.Lemmas
public import VerifiedGarbage.Proof.Ecdsa.Verify.AArch64.Hash
public import VerifiedGarbage.Impl.Ecdsa.AArch64.VerifyHash
import VerifiedGarbage.Proof.Ecdsa.Verify.Curves
public import VerifiedGarbage.Proof.Framework.AArch64.Taint
meta import VerifiedGarbage.Proof.Ecdsa.Verify.AArch64.Hash
meta import VerifiedGarbage.Impl.Ecdsa.AArch64.VerifyHash
meta import VerifiedGarbage.Proof.Framework.AArch64.Taint
import VerifiedGarbage.Proof.Ecdsa.Verify.AArch64.P224.Contract
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.AArch64.Lit
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.AArch64.Lit
import VerifiedGarbage.Proof.Ecdsa.AArch64.AbiOnce
meta import VerifiedGarbage.Proof.Ecdsa.AArch64.AbiOnce

/-!
# ECDSA verification over P-224 on AArch64: `Verified`

P-224 is a curve the proof supports (`p224_ok`, given the inversions' soundness `InvSounds`, and `Law` for its group
law, which the registration file supplies: `Proof.P224.law` and `invSound_of_toM`), so `verify_ok` gives
the contract's postcondition; `x19`–`x25` are restored, and no instruction
writes the other callee-saved registers, `sp` or a SIMD register
(`abiPreserved_of`). Constant time relative to the contract's public inputs
(`verify_public_ct`): the comb reads the entries of the digits of
`u = e s⁻¹`, from the digest and the signature, directly; around it, by taint
tracking, the only branches are on loop counters and every other address is
an argument plus a constant or a counter.
-/

@[expose] public section

namespace VG.Proof.Ecdsa.Verify.AArch64.P224

open VG VG.AArch64 VG.Impl.Ecdsa.AArch64 VG.Impl.Ecdsa.Verify.AArch64
open VG.Proof.Ecdsa.AArch64 VG.Proof.Ecdsa.AArch64.P224

theorem pre_of {s : State} (h : verifyAArch64.pre s) : VPre p224 s := by
  obtain ⟨h1, h2, h3, h4, h5, h6, held, fit, hdw⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, ⟨by rw [h1]; simp, held, fit, hdw _ (by simp)⟩⟩

private theorem verify_abi : abiK verifyP224 = true := by lit_decide

/-- The verification's `[u]G`, a call of `vg_p224_comb` (`Ecdsa.AArch64.P224.gMulV_ok`). -/
theorem gMulV_ok (hL : Weierstrass.Law Spec.P224.curve) (hI : Weierstrass.AArch64.InvSounds) :
    GMulOk p224 gMulVP224 :=
  VG.Proof.Ecdsa.AArch64.P224.gMulV_ok (p224_ok hI).toBaseCfgOk hL

theorem verify_a64 (hL : Weierstrass.Law Spec.P224.curve) (hI : Weierstrass.AArch64.InvSounds)
    (s : State)
    (hs : verifyAArch64.pre s) :
    ∃ t s', Exec isa verifyP224 s t s' ∧ abiPreserved s s' ∧ verifyAArch64.post s s' := by
  obtain ⟨t, s', he, hsv, hpost⟩ := verifyWithWindow_ok gMulVP224 windowCallP224 (gMulV_ok hL hI)
    Weierstrass.AArch64.windowCallP224_ok (p224_ok hI) hL (pre_of hs)
  exact ⟨t, s', he, abiPreserved_ofK he verify_abi hsv, hpost⟩

/-! The code before and after the public comb, and the comb's iteration after its lookup, as
literals: their checks (`taint_decide`) read the literals of the field's functions
(`P224Literals`) only through these, since those are literals of applications
(`mul p224.MP'`), which a check finds only where its goal names them. -/

private def beforeCode : Prog isa := verifyPrefix p224
private def afterCode : Prog isa := verifySuffixWithWindow p224 windowCallP224

materialize_code beforeCode
materialize_code afterCode

/-- The code before and after `[u]G`, by taint tracking. -/
theorem verify_checks : VerifyChecks p224 windowCallP224 where
  before := VG.Taint.constantTime (A := taint) (Taint.ofRegs [.x0, .x1, .x2, .x3]) (fun _ _ _ _ h => h)
    (by taint_decide)
  after := VG.Taint.constantTime (A := taint) (Taint.ofRegs [.x0]) (fun _ _ _ _ h => h) (by taint_decide)

/-- `[u]G`, by taint tracking: it takes as long whatever `u`. -/
theorem gMulV_taint : ConstantTime isa (fun _ => True)
    (AArch64.Taint.AgreeS [p224.tsym] (Taint.ofRegs [.x0])) gMulVP224 :=
  VG.Taint.constantTime (A := taintS [p224.tsym]) (Taint.ofRegs [.x0]) (fun _ _ _ _ h => h) (by taint_decide)

/-- So `[u]G` takes as long for the same `u` (`GMulCT`). -/
theorem gMulV_ct : GMulCT p224 gMulVP224 :=
  fun _ _ _ _ _ _ ⟨hs₁, hs₂, hsp, _, _, hf₁, hf₂, _⟩ e₁ e₂ =>
    ⟨gMulV_taint _ _ _ _ _ _ trivial trivial ⟨⟨hsp, fun r hr => by
      rw [Taint.mem_ofRegs, List.mem_singleton] at hr; subst hr; rw [hs₁.x0, hs₂.x0]⟩,
      fun n hn => by rw [List.mem_singleton] at hn; subst hn; exact hf₁.tsym.trans hf₂.tsym.symm⟩ e₁ e₂, trivial⟩

/-- The contract's public inputs: the pointers, the table, and the key, digest and signature. -/
theorem verifyPublic_of_spec {s₁ s₂ : State}
    (pub : (Proof.Ecdsa.verifyContract Spec.Ecdsa.P224.inst (AArch64.abi.withConsts p224.combConsts)).pub s₁ s₂) :
    VerifyPublic p224 s₁ s₂ := by
  sig_pub [Spec.Ecdsa.P224.inst, Proof.Ecdsa.verifyContract, Proof.Ecdsa.verifySig,
    Spec.P224.curve, Spec.Ecdsa.scratchWords, AArch64.abi, AArch64.argRegs, p224_combConsts,
    Abi.withConsts] at pub
  obtain ⟨hsp, hsy, inputs, h0, h1, h2, h3⟩ := pub
  have eqBytes := (List.map_inj_right (fun (a b : BitVec 8) h => BitVec.eq_of_toNat_eq h)).mp inputs
  have parts := List.append_inj eqBytes (by simp only [List.length_append, Weierstrass.length_bytesAt])
  have front := List.append_inj parts.1 (by simp only [Weierstrass.length_bytesAt])
  refine ⟨⟨hsp, fun r hr => ?_⟩, hsy, publicU_congr front.2 parts.2⟩
  simp only [Taint.mem_ofRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact h0
  · exact h1
  · exact h2
  · exact h3

theorem verify_ct (hL : Weierstrass.Law Spec.P224.curve) (hI : Weierstrass.AArch64.InvSounds) :
    ConstantTime isa
      (Proof.Ecdsa.verifyContract Spec.Ecdsa.P224.inst (AArch64.abi.withConsts p224.combConsts)).pre
      (Proof.Ecdsa.verifyContract Spec.Ecdsa.P224.inst (AArch64.abi.withConsts p224.combConsts)).pub verifyP224 := by
  intro s₁ s₂ t₁ t₂ s₁' s₂' pre₁ pre₂ pub e₁ e₂
  exact verify_public_ctWithWindow gMulVP224 windowCallP224 (gMulV_ok hL hI) gMulV_ct (p224_ok hI)
    verify_checks _ _ _ _ _ _
    (pre_of (implies.pre _ pre₁)) (pre_of (implies.pre _ pre₂)) (verifyPublic_of_spec pub) e₁ e₂

theorem verify_verified (hL : Weierstrass.Law Spec.P224.curve) (hI : Weierstrass.AArch64.InvSounds) :
    Verified AArch64.target verifyP224
      (Proof.Ecdsa.verifyContract Spec.Ecdsa.P224.inst (AArch64.abi.withConsts p224.combConsts)) := by
  refine ⟨fun s hs => ?_, verify_ct hL hI, implies.sat⟩
  obtain ⟨t, s', he, ha, hp⟩ := verify_a64 hL hI s (implies.pre _ hs)
  exact ⟨t, s', he, ha, implies.post s s' hs hp⟩


/-- `vg_ecdsa_p224_verify`, taking the hash function's output: the
verification above, run on the `len` bytes of the hash
(`Hash.verifyHash_verified_cons`). -/
theorem verifyHash_verified (hL : Weierstrass.Law Spec.P224.curve) (hI : Weierstrass.AArch64.InvSounds) :
    Verified AArch64.target
      (Impl.Ecdsa.AArch64.VerifyHash.verifyHash Spec.Ecdsa.P224.inst.curve.len false verifyP224)
      (Spec.Ecdsa.P224.inst.verifyHashContract (AArch64.abi.withConsts p224.combConsts) 80) :=
  Hash.verifyHash_verified_cons Proof.Ecdsa.Verify.p224_len (by decide) (verify_verified hL hI)
    (by taint_decide) (Hash.hashSat_cons (by decide) sat_spec (by decide) fun r hr => by
      simp only [satState, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;> exact Region.disjoint_of_sep (by decide))

end VG.Proof.Ecdsa.Verify.AArch64.P224
