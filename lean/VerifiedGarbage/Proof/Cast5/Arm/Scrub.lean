module

public import VerifiedGarbage.Impl.Cast5.Arm.FbFinal
public import VerifiedGarbage.Impl.Cast5.Arm.Fn
public import VerifiedGarbage.Proof.Cast5.Arm.EcbVerified
public import VerifiedGarbage.Proof.Cast5.Arm.KeyVerified
public import VerifiedGarbage.Proof.Cast5.Arm.ModesVerified
public import VerifiedGarbage.Proof.Cast5.CfbFinal
public import VerifiedGarbage.Proof.Cast5.Rounds
public import VerifiedGarbage.Proof.Framework.Arm.ScrubProved
public import VerifiedGarbage.Proof.Framework.Arm.StackScratchConsts
public import VerifiedGarbage.Proof.Framework.ConstMem
public import VerifiedGarbage.Proof.Modes.Arm.ScrubCode
public import VerifiedGarbage.Proof.Modes.Arm.SeqFinalCT
public import VerifiedGarbage.Spec.Cast5.Cbc
public import VerifiedGarbage.Spec.Cast5.Cfb
public import VerifiedGarbage.Spec.Cast5.CfbFinal
public import VerifiedGarbage.Spec.Cast5.Contract
public import VerifiedGarbage.Spec.Cast5.Ofb
public import VerifiedGarbage.Spec.Cast5.OfbFinal
import VerifiedGarbage.Proof.Aes.ScrubLocal
import VerifiedGarbage.Proof.Cast5.Arm.Lit
import VerifiedGarbage.Proof.Cast5.ScrubLocal
import VerifiedGarbage.Proof.Framework.Arm.Contract
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Modes.Arm.Cbc
import VerifiedGarbage.Proof.Modes.Arm.OfbCfb
meta import VerifiedGarbage.Impl.Cast5.Arm.FbFinal
meta import VerifiedGarbage.Impl.Cast5.Arm.Fn
meta import VerifiedGarbage.Proof.Aes.ScrubLocal
meta import VerifiedGarbage.Proof.Cast5.Arm.EcbVerified
meta import VerifiedGarbage.Proof.Cast5.Arm.KeyVerified
meta import VerifiedGarbage.Proof.Cast5.Arm.Lit
meta import VerifiedGarbage.Proof.Cast5.Arm.ModesVerified
meta import VerifiedGarbage.Proof.Cast5.CfbFinal
meta import VerifiedGarbage.Proof.Cast5.Rounds
meta import VerifiedGarbage.Proof.Cast5.ScrubLocal
meta import VerifiedGarbage.Proof.Cast5.Table
meta import VerifiedGarbage.Proof.Framework.Arm.Contract
meta import VerifiedGarbage.Proof.Framework.Arm.Lit
meta import VerifiedGarbage.Proof.Framework.Arm.ScrubProved
meta import VerifiedGarbage.Proof.Framework.Arm.StackScratchConsts
meta import VerifiedGarbage.Proof.Framework.ConstMem
meta import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Modes.Arm.Cbc
meta import VerifiedGarbage.Proof.Modes.Arm.OfbCfb
meta import VerifiedGarbage.Proof.Modes.Arm.ScrubCode
meta import VerifiedGarbage.Proof.Modes.Arm.SeqFinalCT
meta import VerifiedGarbage.Spec.Cast5.Cbc
meta import VerifiedGarbage.Spec.Cast5.Cfb
meta import VerifiedGarbage.Spec.Cast5.CfbFinal
meta import VerifiedGarbage.Spec.Cast5.Contract
meta import VerifiedGarbage.Spec.Cast5.Ofb
meta import VerifiedGarbage.Spec.Cast5.OfbFinal

/-!
# CAST5-CFB64 and CAST5-OFB of a message's last piece on ARMv7 meet their contracts

The generic CFB and OFB over a message's last piece (`Proof.Modes.Arm.seqFinal_verified`)
over CAST5's ECB encryption (`ecbSpec true`, a core taking the number of
rounds and its working space as a stack argument, and reading the table
`VG_CAST5_S1234`) meet the contracts on the subkeys at the schedule
(`Proof.Cast5.cfbEncFinalPost`, …) with a scratch buffer of 39 words, as the
whole-block functions do (`ModesVerified.lean`), with the specification's
results (`Proof.Modes.Arm.cfbEncFinal_post`, …,
`Proof.Modes.Arm.ofbFinal_post`); the `_framed` theorems keep
the buffer on the stack, which the functions' cleanup (`scrubAll`) zeroes:
328 bytes more.
-/

@[expose] public section

namespace VG.Proof.Cast5.Arm

open VG VG.Arm VG.Impl.Cast5.Arm VG.Impl.Modes.Arm VG.Proof.Modes.Arm
open VG.Impl.Cast5 (s1234Sym s1234 ecbConsts)

theorem cfbFinal_sat (post : Spec.Cast5.cfbFinalSig.Post Arm.abi.ptrBits) :
    ∃ s, (Proof.Cast5.modeScratchContract (Arm.abi.withConsts ecbConsts) Spec.Cast5.cfbFinalSig 39
      (Spec.Cast5.cfbFinalPre Arm.abi.ptrBits) post 8).pre s := by
  refine ⟨modeSatC true, ?_⟩
  have a0 := modeSatC_arg true (i := 0) (by decide)
  have a1 := modeSatC_arg true (i := 1) (by decide)
  have held := modeSatMem_held
  generalize e : modeSatC true = s at a0 a1
  sig_pre [Proof.Cast5.modeScratchContract, Sig.scratchContract, Sig.withScratch, Curry.withScratch,
    Spec.Cast5.cfbFinalSig, Spec.Cast5.cfbFinalPre, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val, ecbConsts_eq,
    Abi.withConsts, Abi.constRegions, Abi.constsHeld, stackBelow, s1234_length]
  subst e
  rw [a0, a1]
  refine ⟨by decide, by decide, by decide, fun i hi => held i (by rw [s1234_length]; exact hi), by decide, ?_, ?_⟩
  · intro r hr
    change r ∈ ([⟨0x2000, 8⟩, ⟨0x3000, 0⟩, ⟨0, 312⟩] : List Region) at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> exact Region.disjoint_of_sep (by decide)
  · repeat' apply And.intro
    all_goals first | exact Region.disjoint_of_sep (by decide) | decide | rfl | exact Or.inl rfl

theorem cfbFinalFrame_sat (post : Spec.Cast5.cfbFinalSig.Post Arm.abi.ptrBits) :
    ∃ s, (Spec.Cast5.cfbFinalSig.contract (Arm.abi.withConsts ecbConsts) (Spec.Cast5.cfbFinalPre Arm.abi.ptrBits) post
      true (8 + 328)).pre s := by
  refine ⟨frameSatC true, ?_⟩
  have a0 := frameSatC_arg true (i := 0) (by decide)
  have held := modeSatMem_held
  generalize e : frameSatC true = s at a0
  sig_pre [Spec.Cast5.cfbFinalSig, Spec.Cast5.cfbFinalPre, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val,
    ecbConsts_eq, Abi.withConsts, Abi.constRegions, Abi.constsHeld, stackBelow, s1234_length]
  subst e
  rw [a0]
  refine ⟨by decide, by decide, by decide, fun i hi => held i (by rw [s1234_length]; exact hi), by decide, ?_, ?_⟩
  · intro r hr
    change r ∈ ([⟨0x2000, 8⟩, ⟨0x3000, 0⟩] : List Region) at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> exact Region.disjoint_of_sep (by decide)
  · repeat' apply And.intro
    all_goals first | exact Region.disjoint_of_sep (by decide) | decide | rfl | exact Or.inl rfl

theorem cfbEncryptFinalTaint : FinalTaint (ecbCore true) cfbEnc :=
  ⟨cfbEncryptTaint.pro, ⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩, cfbEncryptTaint.epi⟩

theorem cfbEncryptFinal_implies : (seqFinalArm (ecbCore true) (ecbSpec true) cfbEnc).Implies
    (Proof.Cast5.modeScratchContract (Arm.abi.withConsts ecbConsts) Spec.Cast5.cfbFinalSig 39
      (Spec.Cast5.cfbFinalPre Arm.abi.ptrBits) (Proof.Cast5.cfbEncFinalPost Arm.abi.ptrBits) 8) where
  pre s h := by
    unfold Proof.Cast5.modeScratchContract Sig.scratchContract at h
    obtain ⟨h1, hk⟩ := pre_consts.mp h
    refine seqArm_pre_rwR' (M := byteMode) rfl (len := fun n => n) (fun n => (Nat.mul_one n).symm)
      (rd' := (stripConsts ecbConsts s).rd) ?_ (fun r hr => stripConsts_rd_mem hr) (tabsOk_of hk (by decide))
    sig_pre [Proof.Cast5.modeScratchContract, Sig.scratchContract, Sig.withScratch, Curry.withScratch,
      Spec.Cast5.cfbFinalSig, Spec.Cast5.cfbFinalPre, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val] at h1
    exact h1
  post s s' _ h := by
    unfold Proof.Cast5.modeScratchContract Sig.scratchContract
    refine post_consts.mpr ?_
    sig_post [Proof.Cast5.modeScratchContract, Sig.scratchContract, Sig.withScratch, Curry.withScratch,
      Spec.Cast5.cfbFinalSig, Proof.Cast5.cfbEncFinalPost, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val]
    have e := cfbEncFinal_post h
    obtain ⟨e1, e2, e3, -, -⟩ := args_rounds (c := ecbCore true) rfl s
    simp only [show (ecbCore true).bs = 8 from rfl, e1, e2, e3] at e
    simp only [ecbSpec, Proof.Cast5.dirCipher, ↓reduceIte, State.addr] at e
    exact e
  pub s₁ s₂ _ _ h := by
    unfold Proof.Cast5.modeScratchContract Sig.scratchContract at h
    obtain ⟨h, hsy⟩ := pub_consts.mp h
    sig_pub [Proof.Cast5.modeScratchContract, Sig.scratchContract, Sig.withScratch, Curry.withScratch,
      Spec.Cast5.cfbFinalSig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val] at h
    exact seqArm_pubR (M := byteMode) h fun x hx => symAddr_eq_iff.mp (hsy x hx)
  sat := cfbFinal_sat _

theorem cfbEncryptFinal_verified : Verified Arm.target cfbEncryptFinal
    (Proof.Cast5.modeScratchContract (Arm.abi.withConsts ecbConsts) Spec.Cast5.cfbFinalSig 39
      (Spec.Cast5.cfbFinalPre Arm.abi.ptrBits) (Proof.Cast5.cfbEncFinalPost Arm.abi.ptrBits) 8) :=
  seqFinal_verified (ecbSpec true) (cfbEnc_finalOk _ (by decide) (by decide) (by decide)) cfbEncryptFinalTaint
    cfbEncryptFinal_implies

/-- `cfbEncryptFinal`, with its scratch buffer on the stack, which its function's
cleanup (`scrubAll`) zeroes. -/
theorem cfbEncryptFinal_framed :
    Verified Arm.target (Impl.StackScratch.Arm.withStackScratch 328 1 cfbEncryptFinal)
      (Proof.Cast5.cfbEncryptFinalRoundsContract (Arm.abi.withConsts ecbConsts) 336) :=
  Arm.Verified.stackScratchC (c₀ := (s1234Sym, s1234)) (cs := []) (sig := Spec.Cast5.cfbFinalSig)
    (nm := "scratch") (e := .u64) (n := 39) (pre := Spec.Cast5.cfbFinalPre Arm.abi.ptrBits)
    (post := Proof.Cast5.cfbEncFinalPost Arm.abi.ptrBits) (wa := true) (stack := 8) (m := 1) (bytes := 328)
    cfbEncryptFinal_verified (by decide) (by decide) (by decide) (by decide)
    (fun vs m₁ m₂ hl _ h => Proof.Cast5.cfbFinalPre_local _ vs m₁ m₂ hl h) (Proof.Cast5.cfbEncFinalPost_local _)
    (Proof.Cast5.cfbEncFinalPostOut_local _) (cfbFinalFrame_sat _)

theorem cfbDecryptFinalTaint : FinalTaint (ecbCore true) cfbDecF :=
  ⟨cfbDecryptTaint.pro, ⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩, cfbDecryptTaint.epi⟩

theorem cfbDecryptFinal_implies : (seqFinalArm (ecbCore true) (ecbSpec true) cfbDecF).Implies
    (Proof.Cast5.modeScratchContract (Arm.abi.withConsts ecbConsts) Spec.Cast5.cfbFinalSig 39
      (Spec.Cast5.cfbFinalPre Arm.abi.ptrBits) (Proof.Cast5.cfbDecFinalPost Arm.abi.ptrBits) 8) where
  pre s h := by
    unfold Proof.Cast5.modeScratchContract Sig.scratchContract at h
    obtain ⟨h1, hk⟩ := pre_consts.mp h
    refine seqArm_pre_rwR' (M := byteMode) rfl (len := fun n => n) (fun n => (Nat.mul_one n).symm)
      (rd' := (stripConsts ecbConsts s).rd) ?_ (fun r hr => stripConsts_rd_mem hr) (tabsOk_of hk (by decide))
    sig_pre [Proof.Cast5.modeScratchContract, Sig.scratchContract, Sig.withScratch, Curry.withScratch,
      Spec.Cast5.cfbFinalSig, Spec.Cast5.cfbFinalPre, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val] at h1
    exact h1
  post s s' _ h := by
    unfold Proof.Cast5.modeScratchContract Sig.scratchContract
    refine post_consts.mpr ?_
    sig_post [Proof.Cast5.modeScratchContract, Sig.scratchContract, Sig.withScratch, Curry.withScratch,
      Spec.Cast5.cfbFinalSig, Proof.Cast5.cfbDecFinalPost, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val]
    have e := cfbDecFinal_post h
    obtain ⟨e1, e2, e3, -, -⟩ := args_rounds (c := ecbCore true) rfl s
    simp only [show (ecbCore true).bs = 8 from rfl, e1, e2, e3] at e
    simp only [ecbSpec, Proof.Cast5.dirCipher, ↓reduceIte, State.addr] at e
    exact e
  pub s₁ s₂ _ _ h := by
    unfold Proof.Cast5.modeScratchContract Sig.scratchContract at h
    obtain ⟨h, hsy⟩ := pub_consts.mp h
    sig_pub [Proof.Cast5.modeScratchContract, Sig.scratchContract, Sig.withScratch, Curry.withScratch,
      Spec.Cast5.cfbFinalSig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val] at h
    exact seqArm_pubR (M := byteMode) h fun x hx => symAddr_eq_iff.mp (hsy x hx)
  sat := cfbFinal_sat _

theorem cfbDecryptFinal_verified : Verified Arm.target cfbDecryptFinal
    (Proof.Cast5.modeScratchContract (Arm.abi.withConsts ecbConsts) Spec.Cast5.cfbFinalSig 39
      (Spec.Cast5.cfbFinalPre Arm.abi.ptrBits) (Proof.Cast5.cfbDecFinalPost Arm.abi.ptrBits) 8) :=
  seqFinal_verified (ecbSpec true) (cfbDecF_finalOk _ (by decide) (by decide) (by decide)) cfbDecryptFinalTaint
    cfbDecryptFinal_implies

/-- `cfbDecryptFinal`, with its scratch buffer on the stack, which its function's
cleanup (`scrubAll`) zeroes. -/
theorem cfbDecryptFinal_framed :
    Verified Arm.target (Impl.StackScratch.Arm.withStackScratch 328 1 cfbDecryptFinal)
      (Proof.Cast5.cfbDecryptFinalRoundsContract (Arm.abi.withConsts ecbConsts) 336) :=
  Arm.Verified.stackScratchC (c₀ := (s1234Sym, s1234)) (cs := []) (sig := Spec.Cast5.cfbFinalSig)
    (nm := "scratch") (e := .u64) (n := 39) (pre := Spec.Cast5.cfbFinalPre Arm.abi.ptrBits)
    (post := Proof.Cast5.cfbDecFinalPost Arm.abi.ptrBits) (wa := true) (stack := 8) (m := 1) (bytes := 328)
    cfbDecryptFinal_verified (by decide) (by decide) (by decide) (by decide)
    (fun vs m₁ m₂ hl _ h => Proof.Cast5.cfbFinalPre_local _ vs m₁ m₂ hl h) (Proof.Cast5.cfbDecFinalPost_local _)
    (Proof.Cast5.cfbDecFinalPostOut_local _) (cfbFinalFrame_sat _)

/-! ## OFB of a message's last piece -/

theorem ofbFinal_sat (post : Spec.Cast5.ofbFinalSig.Post Arm.abi.ptrBits) :
    ∃ s, (Proof.Cast5.modeScratchContract (Arm.abi.withConsts ecbConsts) Spec.Cast5.ofbFinalSig 39
      (Spec.Cast5.ofbFinalPre Arm.abi.ptrBits) post 8).pre s := by
  refine ⟨modeSatC true, ?_⟩
  have a0 := modeSatC_arg true (i := 0) (by decide)
  have a1 := modeSatC_arg true (i := 1) (by decide)
  have held := modeSatMem_held
  generalize e : modeSatC true = s at a0 a1
  sig_pre [Proof.Cast5.modeScratchContract, Sig.scratchContract, Sig.withScratch, Curry.withScratch,
    Spec.Cast5.ofbFinalSig, Spec.Cast5.ofbFinalPre, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val, ecbConsts_eq,
    Abi.withConsts, Abi.constRegions, Abi.constsHeld, stackBelow, s1234_length]
  subst e
  rw [a0, a1]
  refine ⟨by decide, by decide, by decide, fun i hi => held i (by rw [s1234_length]; exact hi), by decide, ?_, ?_⟩
  · intro r hr
    change r ∈ ([⟨0x2000, 8⟩, ⟨0x3000, 0⟩, ⟨0, 312⟩] : List Region) at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> exact Region.disjoint_of_sep (by decide)
  · repeat' apply And.intro
    all_goals first | exact Region.disjoint_of_sep (by decide) | decide | rfl | exact Or.inl rfl

theorem ofbFinalFrame_sat (post : Spec.Cast5.ofbFinalSig.Post Arm.abi.ptrBits) :
    ∃ s, (Spec.Cast5.ofbFinalSig.contract (Arm.abi.withConsts ecbConsts) (Spec.Cast5.ofbFinalPre Arm.abi.ptrBits) post
      true (8 + 328)).pre s := by
  refine ⟨frameSatC true, ?_⟩
  have a0 := frameSatC_arg true (i := 0) (by decide)
  have held := modeSatMem_held
  generalize e : frameSatC true = s at a0
  sig_pre [Spec.Cast5.ofbFinalSig, Spec.Cast5.ofbFinalPre, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val,
    ecbConsts_eq, Abi.withConsts, Abi.constRegions, Abi.constsHeld, stackBelow, s1234_length]
  subst e
  rw [a0]
  refine ⟨by decide, by decide, by decide, fun i hi => held i (by rw [s1234_length]; exact hi), by decide, ?_, ?_⟩
  · intro r hr
    change r ∈ ([⟨0x2000, 8⟩, ⟨0x3000, 0⟩] : List Region) at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> exact Region.disjoint_of_sep (by decide)
  · repeat' apply And.intro
    all_goals first | exact Region.disjoint_of_sep (by decide) | decide | rfl | exact Or.inl rfl

theorem ofbFinalTaint : FinalTaint (ecbCore true) VG.Impl.Modes.Arm.ofb :=
  ⟨ofbTaint.pro, ⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩, ofbTaint.epi⟩

theorem ofbFinal_implies : (seqFinalArm (ecbCore true) (ecbSpec true) VG.Impl.Modes.Arm.ofb).Implies
    (Proof.Cast5.modeScratchContract (Arm.abi.withConsts ecbConsts) Spec.Cast5.ofbFinalSig 39
      (Spec.Cast5.ofbFinalPre Arm.abi.ptrBits) (Proof.Cast5.ofbFinalPost Arm.abi.ptrBits) 8) where
  pre s h := by
    unfold Proof.Cast5.modeScratchContract Sig.scratchContract at h
    obtain ⟨h1, hk⟩ := pre_consts.mp h
    refine seqArm_pre_rwR' (M := byteMode) rfl (len := fun n => n) (fun n => (Nat.mul_one n).symm)
      (rd' := (stripConsts ecbConsts s).rd) ?_ (fun r hr => stripConsts_rd_mem hr) (tabsOk_of hk (by decide))
    sig_pre [Proof.Cast5.modeScratchContract, Sig.scratchContract, Sig.withScratch, Curry.withScratch,
      Spec.Cast5.ofbFinalSig, Spec.Cast5.ofbFinalPre, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val] at h1
    exact h1
  post s s' _ h := by
    unfold Proof.Cast5.modeScratchContract Sig.scratchContract
    refine post_consts.mpr ?_
    sig_post [Proof.Cast5.modeScratchContract, Sig.scratchContract, Sig.withScratch, Curry.withScratch,
      Spec.Cast5.ofbFinalSig, Proof.Cast5.ofbFinalPost, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val]
    have e := ofbFinal_post h fun b => by
      show _ = 8
      simp [ecbSpec, Proof.Cast5.dirCipher, Spec.Cast5.cipher]
    obtain ⟨e1, e2, e3, -, -⟩ := args_rounds (c := ecbCore true) rfl s
    simp only [show (ecbCore true).bs = 8 from rfl, e1, e2, e3] at e
    simp only [ecbSpec, Proof.Cast5.dirCipher, ↓reduceIte, State.addr] at e
    exact e
  pub s₁ s₂ _ _ h := by
    unfold Proof.Cast5.modeScratchContract Sig.scratchContract at h
    obtain ⟨h, hsy⟩ := pub_consts.mp h
    sig_pub [Proof.Cast5.modeScratchContract, Sig.scratchContract, Sig.withScratch, Curry.withScratch,
      Spec.Cast5.ofbFinalSig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val] at h
    exact seqArm_pubR (M := byteMode) h fun x hx => symAddr_eq_iff.mp (hsy x hx)
  sat := ofbFinal_sat _

theorem ofbFinal_verified : Verified Arm.target ofbFinal
    (Proof.Cast5.modeScratchContract (Arm.abi.withConsts ecbConsts) Spec.Cast5.ofbFinalSig 39
      (Spec.Cast5.ofbFinalPre Arm.abi.ptrBits) (Proof.Cast5.ofbFinalPost Arm.abi.ptrBits) 8) :=
  seqFinal_verified (ecbSpec true) (ofb_finalOk _ (by decide) (by decide) (by decide)) ofbFinalTaint
    ofbFinal_implies

/-- `ofbFinal`, with its scratch buffer on the stack, which its function's
cleanup (`scrubAll`) zeroes. -/
theorem ofbFinal_framed :
    Verified Arm.target (Impl.StackScratch.Arm.withStackScratch 328 1 ofbFinal)
      (Proof.Cast5.ofbFinalRoundsContract (Arm.abi.withConsts ecbConsts) 336) :=
  Arm.Verified.stackScratchC (c₀ := (s1234Sym, s1234)) (cs := []) (sig := Spec.Cast5.ofbFinalSig)
    (nm := "scratch") (e := .u64) (n := 39) (pre := Spec.Cast5.ofbFinalPre Arm.abi.ptrBits)
    (post := Proof.Cast5.ofbFinalPost Arm.abi.ptrBits) (wa := true) (stack := 8) (m := 1) (bytes := 328)
    ofbFinal_verified (by decide) (by decide) (by decide) (by decide)
    (fun vs m₁ m₂ hl _ h => Proof.Cast5.ofbFinalPre_local _ vs m₁ m₂ hl h) (Proof.Cast5.ofbFinalPost_local _)
    (Proof.Cast5.ofbFinalPostOut_local _) (ofbFinalFrame_sat _)

end VG.Proof.Cast5.Arm

end

/-!
# CAST5 on ARMv7, without secret residue

The eleven CAST5 functions with their cleanup (`Impl.Cast5.Arm.Fn`): each
returns with the registers a callee may change set to constants. Key
expansion and ECB keep their working space in their caller's `scratch` and
have no frames (`Arm.Scrub.verifiedScrubbed`, `Code.noFrames` evaluated by
`lit_decide`). The modes keep theirs in a frame of 328 bytes and call ECB's
code, in a frame of 8 more, under a name of its own
(`vg_cast5_ecb_encrypt_entry`, `Impl.Cast5.Arm.ecbCore`), which the emitter
writes as an internal function. They leave their frame as it is, and their
cleanup zeroes the 336 bytes their contracts reserve in a loop
(`Arm.Scrub.verifiedScrubbedAll`, from their frames' size and that they make
no indirect call, `CodeOk`, which the kernel evaluates here: `lit_decide`),
and their postconditions read the memory on return only within the buffers
(`Arm.Scrub.PostOut`): the schedule, the data and the chaining block, as on
x86 (`Proof/Cast5/X86/Scrub.lean`); a length is the low 32 bits of its
argument word.
-/

@[expose] public section

namespace VG.Proof.Cast5.Arm.Scrub

open VG VG.Arm VG.Arm.Scrub VG.Arm.FrameStack VG.Proof.Modes.Arm VG.Proof.Cast5.ScrubLocal
open VG.Proof.Aes.ScrubLocal (bytesAt_of0)

/-- The data's length, under the tables' ABI. -/
theorem lenC (x : BitVec 64) (k : Nat) :
    ((ArgWord.int (Arm.abi.withConsts Impl.Cast5.ecbConsts).ptrBits).ofRaw x).toNat * k ≤ x.toNat * k :=
  Nat.mul_le_mul_right _ (by simp only [ArgWord.ofRaw, BitVec.toNat_setWidth]; exact Nat.mod_le _ _)

theorem len1C (x : BitVec 64) :
    ((ArgWord.int (Arm.abi.withConsts Impl.Cast5.ecbConsts).ptrBits).ofRaw x).toNat ≤ x.toNat * Elem.u8.size := by
  have := lenC x 1
  simpa only [Nat.mul_one, Elem.size] using this

/-! ## The modes' postconditions -/

theorem cbcEncryptOut :
    PostOut (Spec.Cast5.cbcEncryptChainedContract (Arm.abi.withConsts Impl.Cast5.ecbConsts) 336) (Spec.Cast5.cbcChainedSig.retBits 32) :=
  postOut_of_local (leak := none) (ScrubAbi.consts _) fun vs m m₁ m₂ r hlen hb h => by
    match vs, hlen with
    | [sch, rd, iv, dt, ln], _ =>
      simp only [Spec.Cast5.cbcChainedSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq] at hb
      show ∀ key, Spec.Cast5.KeySchedule m sch _ key →
        Spec.Cast5.cbcBlocksAt m₂ dt _ = _ ∧ Spec.Aes.bytesAt m₂ iv 8 = _
      intro key hk
      rw [cbcBlocksAt_of0 hb.2.2 (lenC ln 8), bytesAt_of0 (n := 8) hb.2.1 (Nat.le_refl _)]
      exact h key hk

theorem cbcDecryptOut :
    PostOut (Spec.Cast5.cbcDecryptChainedContract (Arm.abi.withConsts Impl.Cast5.ecbConsts) 336) (Spec.Cast5.cbcChainedSig.retBits 32) :=
  postOut_of_local (leak := none) (ScrubAbi.consts _) fun vs m m₁ m₂ r hlen hb h => by
    match vs, hlen with
    | [sch, rd, iv, dt, ln], _ =>
      simp only [Spec.Cast5.cbcChainedSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq] at hb
      show ∀ key, Spec.Cast5.KeySchedule m sch _ key →
        Spec.Cast5.cbcBlocksAt m₂ dt _ = _ ∧ Spec.Aes.bytesAt m₂ iv 8 = _
      intro key hk
      rw [cbcBlocksAt_of0 hb.2.2 (lenC ln 8), bytesAt_of0 (n := 8) hb.2.1 (Nat.le_refl _)]
      exact h key hk

theorem cfbEncryptOut :
    PostOut (Spec.Cast5.cfbEncryptContract (Arm.abi.withConsts Impl.Cast5.ecbConsts) 336) (Spec.Cast5.cfbSig.retBits 32) :=
  postOut_of_local (leak := none) (ScrubAbi.consts _) fun vs m m₁ m₂ r hlen hb h => by
    match vs, hlen with
    | [sch, rd, iv, dt, ln], _ =>
      simp only [Spec.Cast5.cfbSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq] at hb
      show ∀ key, Spec.Cast5.KeySchedule m sch _ key →
        Spec.Cast5.cbcBlocksAt m₂ dt _ = _ ∧ Spec.Aes.bytesAt m₂ iv 8 = _
      intro key hk
      rw [cbcBlocksAt_of0 hb.2.2 (lenC ln 8), bytesAt_of0 (n := 8) hb.2.1 (Nat.le_refl _)]
      exact h key hk

theorem cfbDecryptOut :
    PostOut (Spec.Cast5.cfbDecryptContract (Arm.abi.withConsts Impl.Cast5.ecbConsts) 336) (Spec.Cast5.cfbSig.retBits 32) :=
  postOut_of_local (leak := none) (ScrubAbi.consts _) fun vs m m₁ m₂ r hlen hb h => by
    match vs, hlen with
    | [sch, rd, iv, dt, ln], _ =>
      simp only [Spec.Cast5.cfbSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq] at hb
      show ∀ key, Spec.Cast5.KeySchedule m sch _ key →
        Spec.Cast5.cbcBlocksAt m₂ dt _ = _ ∧ Spec.Aes.bytesAt m₂ iv 8 = _
      intro key hk
      rw [cbcBlocksAt_of0 hb.2.2 (lenC ln 8), bytesAt_of0 (n := 8) hb.2.1 (Nat.le_refl _)]
      exact h key hk

theorem ofbOut :
    PostOut (Spec.Cast5.ofbContract (Arm.abi.withConsts Impl.Cast5.ecbConsts) 336) (Spec.Cast5.ofbSig.retBits 32) :=
  postOut_of_local (leak := none) (ScrubAbi.consts _) fun vs m m₁ m₂ r hlen hb h => by
    match vs, hlen with
    | [sch, rd, iv, dt, ln], _ =>
      simp only [Spec.Cast5.ofbSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq] at hb
      show ∀ key, Spec.Cast5.KeySchedule m sch _ key →
        Spec.Cast5.cbcBlocksAt m₂ dt _ = _ ∧ Spec.Aes.bytesAt m₂ iv 8 = _
      intro key hk
      rw [cbcBlocksAt_of0 hb.2.2 (lenC ln 8), bytesAt_of0 (n := 8) hb.2.1 (Nat.le_refl _)]
      exact h key hk

theorem cfbEncryptFinalOut :
    PostOut (Spec.Cast5.cfbEncryptFinalContract (Arm.abi.withConsts Impl.Cast5.ecbConsts) 336) (Spec.Cast5.cfbFinalSig.retBits 32) :=
  postOut_of_local (leak := none) (ScrubAbi.consts _) fun vs m m₁ m₂ r hlen hb h => by
    match vs, hlen with
    | [sch, rd, iv, dt, ln], _ =>
      simp only [Spec.Cast5.cfbFinalSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq] at hb
      show ∀ key, Spec.Cast5.KeySchedule m sch _ key →
        Spec.Aes.bytesAt m₂ dt _ = _ ∧ Spec.Aes.bytesAt m₂ iv 8 = _
      intro key hk
      rw [bytesAt_of0 hb.2.2 (len1C ln), bytesAt_of0 (n := 8) hb.2.1 (Nat.le_refl _)]
      exact h key hk

theorem cfbDecryptFinalOut :
    PostOut (Spec.Cast5.cfbDecryptFinalContract (Arm.abi.withConsts Impl.Cast5.ecbConsts) 336) (Spec.Cast5.cfbFinalSig.retBits 32) :=
  postOut_of_local (leak := none) (ScrubAbi.consts _) fun vs m m₁ m₂ r hlen hb h => by
    match vs, hlen with
    | [sch, rd, iv, dt, ln], _ =>
      simp only [Spec.Cast5.cfbFinalSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq] at hb
      show ∀ key, Spec.Cast5.KeySchedule m sch _ key →
        Spec.Aes.bytesAt m₂ dt _ = _ ∧ Spec.Aes.bytesAt m₂ iv 8 = _
      intro key hk
      rw [bytesAt_of0 hb.2.2 (len1C ln), bytesAt_of0 (n := 8) hb.2.1 (Nat.le_refl _)]
      exact h key hk

theorem ofbFinalOut :
    PostOut (Spec.Cast5.ofbFinalContract (Arm.abi.withConsts Impl.Cast5.ecbConsts) 336) (Spec.Cast5.ofbFinalSig.retBits 32) :=
  postOut_of_local (leak := none) (ScrubAbi.consts _) fun vs m m₁ m₂ r hlen hb h => by
    match vs, hlen with
    | [sch, rd, iv, dt, ln], _ =>
      simp only [Spec.Cast5.ofbFinalSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq] at hb
      show ∀ key, Spec.Cast5.KeySchedule m sch _ key →
        Spec.Aes.bytesAt m₂ dt _ = _ ∧ Spec.Aes.bytesAt m₂ iv 8 = _
      intro key hk
      rw [bytesAt_of0 hb.2.2 (len1C ln), bytesAt_of0 (n := 8) hb.2.1 (Nat.le_refl _)]
      exact h key hk

/-! ## The code: frames and indirect calls -/

theorem expandKey_noFrames : Impl.Cast5.Arm.expandKey.noFrames = true := by lit_decide
theorem ecbEncrypt_noFrames : Impl.Cast5.Arm.ecbEncrypt.noFrames = true := by lit_decide
theorem ecbDecrypt_noFrames : Impl.Cast5.Arm.ecbDecrypt.noFrames = true := by lit_decide

/-! ## The stack the modes zeroed in a loop use (`scrubAll`, `Arm.Scrub.CodeOk`) -/

theorem cbcEncryptChained_code : CodeOk (Impl.StackScratch.Arm.withStackScratch 328 1 Impl.Cast5.Arm.cbcEncryptChained) 336 := by
  lit_decide
theorem cbcDecryptChained_code : CodeOk (Impl.StackScratch.Arm.withStackScratch 328 1 Impl.Cast5.Arm.cbcDecryptChained) 336 := by
  lit_decide
theorem cfbEncrypt_code : CodeOk (Impl.StackScratch.Arm.withStackScratch 328 1 Impl.Cast5.Arm.cfbEncrypt) 336 := by
  lit_decide
theorem cfbDecrypt_code : CodeOk (Impl.StackScratch.Arm.withStackScratch 328 1 Impl.Cast5.Arm.cfbDecrypt) 336 := by
  lit_decide
theorem cfbEncryptFinal_code : CodeOk (Impl.StackScratch.Arm.withStackScratch 328 1 Impl.Cast5.Arm.cfbEncryptFinal) 336 := by
  lit_decide
theorem cfbDecryptFinal_code : CodeOk (Impl.StackScratch.Arm.withStackScratch 328 1 Impl.Cast5.Arm.cfbDecryptFinal) 336 := by
  lit_decide
theorem ofb_code : CodeOk (Impl.StackScratch.Arm.withStackScratch 328 1 Impl.Cast5.Arm.ofb) 336 := by
  lit_decide
theorem ofbFinal_code : CodeOk (Impl.StackScratch.Arm.withStackScratch 328 1 Impl.Cast5.Arm.ofbFinal) 336 := by
  lit_decide

end VG.Proof.Cast5.Arm.Scrub

namespace VG.Proof.Cast5.Arm.Fn

open VG VG.Arm VG.Arm.Scrub

/-- `vg_cast5_expand_key`. -/
theorem expandKey :
    VerifiedScrubbed target Impl.Cast5.Arm.Fn.expandKey
      (Spec.Cast5.expandKeyContract (abi.withConsts Impl.Cast5.keyConsts)) 0 :=
  verifiedScrubbed (api := Spec.Cast5.expandKeyApi)
    { code := Impl.Cast5.Arm.expandKey, verified := Proof.Cast5.Arm.expandKey_verified }
    Scrub.expandKey_noFrames

/-- `vg_cast5_ecb_encrypt`. -/
theorem ecbEncrypt :
    VerifiedScrubbed target Impl.Cast5.Arm.Fn.ecbEncrypt
      (Spec.Cast5.ecbEncryptContract (abi.withConsts Impl.Cast5.ecbConsts)) 0 :=
  verifiedScrubbed (api := Spec.Cast5.ecbEncryptApi)
    { code := Impl.Cast5.Arm.ecbEncrypt
      verified := Proof.Cast5.ecbEncrypt_keyed Proof.Cast5.Arm.ecbEncrypt_verified }
    Scrub.ecbEncrypt_noFrames

/-- `vg_cast5_ecb_decrypt`. -/
theorem ecbDecrypt :
    VerifiedScrubbed target Impl.Cast5.Arm.Fn.ecbDecrypt
      (Spec.Cast5.ecbDecryptContract (abi.withConsts Impl.Cast5.ecbConsts)) 0 :=
  verifiedScrubbed (api := Spec.Cast5.ecbDecryptApi)
    { code := Impl.Cast5.Arm.ecbDecrypt
      verified := Proof.Cast5.ecbDecrypt_keyed Proof.Cast5.Arm.ecbDecrypt_verified }
    Scrub.ecbDecrypt_noFrames

/-- `vg_cast5_cbc_encrypt_chained`. -/
theorem cbcEncryptChained :
    VerifiedScrubbed target Impl.Cast5.Arm.Fn.cbcEncryptChained
      (Spec.Cast5.cbcEncryptChainedContract (abi.withConsts Impl.Cast5.ecbConsts) 336) 0 :=
  verifiedScrubbedAll (api := Spec.Cast5.cbcEncryptChainedApi)
    { code := Impl.StackScratch.Arm.withStackScratch 328 1 Impl.Cast5.Arm.cbcEncryptChained
      verified := Proof.Cast5.cbcEncryptChained_keyed Proof.Cast5.Arm.cbcEncryptChained_framed }
    Scrub.cbcEncryptOut
    (scrubSideF_of Scrub.cbcEncryptChained_code (by decide) _)

/-- `vg_cast5_cbc_decrypt_chained`. -/
theorem cbcDecryptChained :
    VerifiedScrubbed target Impl.Cast5.Arm.Fn.cbcDecryptChained
      (Spec.Cast5.cbcDecryptChainedContract (abi.withConsts Impl.Cast5.ecbConsts) 336) 0 :=
  verifiedScrubbedAll (api := Spec.Cast5.cbcDecryptChainedApi)
    { code := Impl.StackScratch.Arm.withStackScratch 328 1 Impl.Cast5.Arm.cbcDecryptChained
      verified := Proof.Cast5.cbcDecryptChained_keyed Proof.Cast5.Arm.cbcDecryptChained_framed }
    Scrub.cbcDecryptOut
    (scrubSideF_of Scrub.cbcDecryptChained_code (by decide) _)

/-- `vg_cast5_cfb64_encrypt`. -/
theorem cfbEncrypt :
    VerifiedScrubbed target Impl.Cast5.Arm.Fn.cfbEncrypt
      (Spec.Cast5.cfbEncryptContract (abi.withConsts Impl.Cast5.ecbConsts) 336) 0 :=
  verifiedScrubbedAll (api := Spec.Cast5.cfbEncryptApi)
    { code := Impl.StackScratch.Arm.withStackScratch 328 1 Impl.Cast5.Arm.cfbEncrypt
      verified := Proof.Cast5.cfbEncrypt_keyed Proof.Cast5.Arm.cfbEncrypt_framed }
    Scrub.cfbEncryptOut
    (scrubSideF_of Scrub.cfbEncrypt_code (by decide) _)

/-- `vg_cast5_cfb64_decrypt`. -/
theorem cfbDecrypt :
    VerifiedScrubbed target Impl.Cast5.Arm.Fn.cfbDecrypt
      (Spec.Cast5.cfbDecryptContract (abi.withConsts Impl.Cast5.ecbConsts) 336) 0 :=
  verifiedScrubbedAll (api := Spec.Cast5.cfbDecryptApi)
    { code := Impl.StackScratch.Arm.withStackScratch 328 1 Impl.Cast5.Arm.cfbDecrypt
      verified := Proof.Cast5.cfbDecrypt_keyed Proof.Cast5.Arm.cfbDecrypt_framed }
    Scrub.cfbDecryptOut
    (scrubSideF_of Scrub.cfbDecrypt_code (by decide) _)

/-- `vg_cast5_cfb64_encrypt_final`. -/
theorem cfbEncryptFinal :
    VerifiedScrubbed target Impl.Cast5.Arm.Fn.cfbEncryptFinal
      (Spec.Cast5.cfbEncryptFinalContract (abi.withConsts Impl.Cast5.ecbConsts) 336) 0 :=
  verifiedScrubbedAll (api := Spec.Cast5.cfbEncryptFinalApi)
    { code := Impl.StackScratch.Arm.withStackScratch 328 1 Impl.Cast5.Arm.cfbEncryptFinal
      verified := Proof.Cast5.cfbEncryptFinal_keyed Proof.Cast5.Arm.cfbEncryptFinal_framed }
    Scrub.cfbEncryptFinalOut
    (scrubSideF_of Scrub.cfbEncryptFinal_code (by decide) _)

/-- `vg_cast5_cfb64_decrypt_final`. -/
theorem cfbDecryptFinal :
    VerifiedScrubbed target Impl.Cast5.Arm.Fn.cfbDecryptFinal
      (Spec.Cast5.cfbDecryptFinalContract (abi.withConsts Impl.Cast5.ecbConsts) 336) 0 :=
  verifiedScrubbedAll (api := Spec.Cast5.cfbDecryptFinalApi)
    { code := Impl.StackScratch.Arm.withStackScratch 328 1 Impl.Cast5.Arm.cfbDecryptFinal
      verified := Proof.Cast5.cfbDecryptFinal_keyed Proof.Cast5.Arm.cfbDecryptFinal_framed }
    Scrub.cfbDecryptFinalOut
    (scrubSideF_of Scrub.cfbDecryptFinal_code (by decide) _)

/-- `vg_cast5_ofb`. -/
theorem ofb :
    VerifiedScrubbed target Impl.Cast5.Arm.Fn.ofb
      (Spec.Cast5.ofbContract (abi.withConsts Impl.Cast5.ecbConsts) 336) 0 :=
  verifiedScrubbedAll (api := Spec.Cast5.ofbApi)
    { code := Impl.StackScratch.Arm.withStackScratch 328 1 Impl.Cast5.Arm.ofb
      verified := Proof.Cast5.ofb_keyed Proof.Cast5.Arm.ofb_framed }
    Scrub.ofbOut
    (scrubSideF_of Scrub.ofb_code (by decide) _)

/-- `vg_cast5_ofb_final`. -/
theorem ofbFinal :
    VerifiedScrubbed target Impl.Cast5.Arm.Fn.ofbFinal
      (Spec.Cast5.ofbFinalContract (abi.withConsts Impl.Cast5.ecbConsts) 336) 0 :=
  verifiedScrubbedAll (api := Spec.Cast5.ofbFinalApi)
    { code := Impl.StackScratch.Arm.withStackScratch 328 1 Impl.Cast5.Arm.ofbFinal
      verified := Proof.Cast5.ofbFinal_keyed Proof.Cast5.Arm.ofbFinal_framed }
    Scrub.ofbFinalOut
    (scrubSideF_of Scrub.ofbFinal_code (by decide) _)

end VG.Proof.Cast5.Arm.Fn
