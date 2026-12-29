module

import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.EraseChecks
import VerifiedGarbage.Proof.Framework.X86_64.Parts
meta import VerifiedGarbage.Proof.Framework.X86_64.Parts
import VerifiedGarbage.Proof.Framework.X86_64.SatOf
public import VerifiedGarbage.Proof.Framework.X86_64.GoFramed
public import VerifiedGarbage.Spec.Ecdsa.Verify.P521
public import VerifiedGarbage.TCB.Registration
import VerifiedGarbage.Proof.EcKey.X86_64.Scrub.Out
import VerifiedGarbage.Proof.Framework.X86_64.ScrubProved
public import VerifiedGarbage.Proof.Ecdsa.Verify.Contract
meta import VerifiedGarbage.Proof.Ecdsa.Verify.Contract
public import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.Hash
import VerifiedGarbage.Proof.Ecdsa.Verify.Curves
meta import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.Hash
meta import VerifiedGarbage.Proof.Ecdsa.Verify.Curves
public import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.P521.JointCT
public import VerifiedGarbage.Impl.Ecdsa.Verify.P521.X86_64
public import VerifiedGarbage.Proof.Weierstrass.X86_64.InvSpec
public import VerifiedGarbage.Proof.Weierstrass.CombW
public import VerifiedGarbage.Proof.Framework.X86_64.CallInline
public import VerifiedGarbage.Proof.Framework.X86_64.CallInlineN
public import VerifiedGarbage.Proof.Framework.X86_64.Abi
public import VerifiedGarbage.Proof.Ecdsa.Verify.Widen
import VerifiedGarbage.Proof.Ecdh.X86_64.Narrows
import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.P521.JointErased
import VerifiedGarbage.Proof.Weierstrass.X86_64.CallVerified
import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.P521.JointLit
import Batteries.Data.List.Lemmas
import VerifiedGarbage.Proof.Framework.LitShare
import VerifiedGarbage.Proof.Weierstrass.X86_64.FieldErase
import VerifiedGarbage.Impl.P521.X86_64.Joint
import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.JointMain
import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.P521.JointChecks
import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.Main
import VerifiedGarbage.Proof.Ecdsa.X86_64.P521.VerifiedAdx
import VerifiedGarbage.Proof.P521.X86_64.JointLayout
import VerifiedGarbage.Proof.Ecdsa.X86_64.P521.Verified
meta import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.P521.JointCT
meta import VerifiedGarbage.Impl.Ecdsa.Verify.P521.X86_64
meta import VerifiedGarbage.Proof.Weierstrass.X86_64.InvSpec
meta import VerifiedGarbage.Proof.Weierstrass.CombW
meta import VerifiedGarbage.Proof.Framework.X86_64.CallInline
meta import VerifiedGarbage.Proof.Framework.X86_64.Abi
meta import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.P521.JointErased
meta import VerifiedGarbage.Proof.Weierstrass.X86_64.CallVerified
meta import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.P521.JointLit
meta import Batteries.Data.List.Lemmas
meta import VerifiedGarbage.Proof.Framework.LitShare
meta import VerifiedGarbage.Proof.Weierstrass.X86_64.FieldErase
meta import VerifiedGarbage.Impl.P521.X86_64.Joint
meta import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.JointMain
meta import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.P521.JointChecks
meta import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.Main
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.P521.VerifiedAdx
meta import VerifiedGarbage.Proof.P521.X86_64.JointLayout
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.P521.Verified

/-!
# ECDSA verification over P-521 on x86-64: `Verified`

P-521 is a curve the proof supports (`p521_ok`, and `Law` for its group
law, its comb's tables and `InvSounds` for its inversions, which the
registration file supplies), so `jointVerify_ok` gives the contract's
postcondition; the callee-saved registers are restored, `rsp` is never
written, and every store is to `scratch`, which the return address is apart
from (`abiPreserved`). The timing depends only on what the shared contract
makes public: the pointers, the key, the digest and the signature
(`jointVerify_ct`).
-/

-- Formerly `VerifiedGarbage/Proof/P521/X86_64/JointFrame.lean`, which only this module imported.
section

/-! The joint multiplication's writes are apart from the final check's fixed inputs. -/

section

namespace VG.Proof.P521.X86_64
open VG VG.Impl.P521.X86_64 VG.Impl.Ecdsa.X86_64 VG.Proof.Ecdsa.Verify.X86_64

theorem joint_frame_layout : JointFrameLayout p521v publicJoint := by
  constructor
  · unfold VG.Proof.Ecdsa.X86_64.FixedOk
    decide +kernel
  · decide +kernel
  · decide +kernel

end VG.Proof.P521.X86_64
end

end

-- Formerly `VerifiedGarbage/Proof/Ecdsa/Verify/X86_64/P521/JointCorrect.lean`, which only this module imported.
section

/-! Baseline joint verification over P-521 satisfies the functional specification. -/

section

namespace VG.Proof.Ecdsa.Verify.X86_64.P521
open VG VG.X86_64 VG.Impl.Ecdsa.X86_64 VG.Impl.P521.X86_64 VG.Impl.Weierstrass.X86_64
open VG.Proof.Ecdsa.X86_64 VG.Proof.P521.X86_64 VG.Proof.Weierstrass VG.Proof.Weierstrass.X86_64

section
variable (hL : Law Spec.P521.curve)
    (hT : CombOkW Spec.P521.curve 9 1 Impl.P521.p521G9 Impl.P521.p521G9Start)
    (hI : InvSounds)

include hL hT hI

theorem jointVerify_p521_ok {s : State} (hs : verifyX86_64.pre s) :
    WP isa (Impl.Ecdsa.Verify.X86_64.Cfg.jointVerifyU p521v
      (Impl.Ecdsa.Verify.X86_64.Cfg.jointPoints p521v publicJoint (Joint.jacDouble publicJoint.K)) true).inline s
      fun t => (∀ r∈Cfg.saved.map Prod.fst,t.gpr r=s.gpr r) ∧ VPost p521v s t := by
  have hc := p521v_ok hI
  refine jointVerify_ok hc.toBaseCfgOk hL rfl (by decide +kernel) (by decide +kernel) (pre_of hs) ?_ true
  intro a g hM Q hQ hRep
  exact jointPointsS_ok hc.toBaseCfgOk hL (.ofGTab rfl hT (by decide) (by decide) rfl rfl rfl rfl) rfl (hc.jdbl hL)
    (by decide +kernel) (by decide) joint_add_layout joint_init_layout joint_prep_layout joint_frame_layout
    (joint_doubler hc hL) (fun h => absurd h (by decide)) (pre_of hs) (wr16 hs) (fit16 hs) hM hQ hRep

end
end VG.Proof.Ecdsa.Verify.X86_64.P521
end

end

@[expose] public section

namespace VG.Proof.Ecdsa.Verify.X86_64.P521
open VG VG.X86_64 VG.Impl.Ecdsa.X86_64 VG.Impl.Ecdsa.Verify.X86_64
open VG.Impl.P521.X86_64 (p521v)
open VG.Proof.Ecdsa.X86_64

theorem verify_abi_of_wp {code : Prog isa} {s : State} (hs : verifyX86_64.pre s)
    (hw : WP isa code s fun t =>
      (∀ r∈Cfg.saved.map Prod.fst,t.gpr r=s.gpr r) ∧ verifyX86_64.post s t)
    (hc : code.allInstrs (fun i => !Taint.clobbers i .rsp && !Taint.clobbers i .rbp && !loadsMxcsr i)=true)
    (hnc : code.noCalls=true) :
    ∃ t s',Exec isa code s t s' ∧ abiPreserved s s' ∧ verifyX86_64.post s s' := by
  obtain ⟨t,s',he,hsv,hpost⟩ := hw
  rw [Code.allInstrs_eq,List.all_eq_true] at hc
  have hsp : ∀ i∈instrs code,Taint.clobbers i .rsp=false := fun i hi => by
    have := hc i hi
    simp only [Bool.and_eq_true,Bool.not_eq_eq_eq_not,Bool.not_true] at this
    exact this.1.1
  have hfp : ∀ i∈instrs code,Taint.clobbers i .rbp=false := fun i hi => by
    have := hc i hi
    simp only [Bool.and_eq_true,Bool.not_eq_eq_eq_not,Bool.not_true] at this
    exact this.1.2
  have hmx : code.allInstrs (fun i => !loadsMxcsr i)=true := by
    rw [Code.allInstrs_eq,List.all_eq_true]
    intro i hi
    have := hc i hi
    simp only [Bool.and_eq_true] at this
    exact this.2
  have F := (Exec.regions he hnc).2.2
  obtain ⟨-,hwr,-,-,-,hrs,-,-⟩ := hs
  refine ⟨t,s',he,abiPreserved_of_exec hmx he ⟨fun r hr => ?_,?_⟩,hpost⟩
  · simp only [calleeSaved,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact hsv _ (by decide)
    · exact Exec.gpr hfp he
    · exact Exec.gpr hsp he
    · exact hsv _ (by decide)
    · exact hsv _ (by decide)
    · exact hsv _ (by decide)
    · exact hsv _ (by decide)
  · rw [hwr] at F
    exact F.readW (r:=⟨s.gpr .rsp,8⟩) (Region.contains_self _ _) (by
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      rintro r (rfl|rfl)
      · exact hrs.sub_right (sub8 _)
      · exact hrs) (by decide)

/-- `vg_ecdsa_p521_verify`'s contract with `st` bytes of stack. -/
abbrev spec (st : Nat) : Contract isa :=
  Proof.Ecdsa.verifyContract Spec.Ecdsa.P521.inst (X86_64.abi.withConsts p521v.combConsts) st
    Spec.Ecdsa.P521.wideScratchWords

/-- The contract's states, widened (`widen`), with `verifyX86_64`'s postcondition:
what the proofs of the code give, run from the widened state. -/
def wideK (st : Nat) : Contract isa :=
  { pre := fun s => ∃ s₀, (spec st).pre s₀ ∧ s = widen s₀
    post := verifyX86_64.post
    pub := verifyX86_64.pub }

/-- The contract's working space is its 16 KiB. -/
theorem wr_spec {s : State} (h : (spec 0).pre s) : s.wr = [⟨s.gpr .rcx, 16384⟩] :=
  (List.cons.inj (pre_widen h).2.1).2

theorem rsp_of_pub {a b : State} (h : verifyX86_64.pub a b) : a.gpr .rsp = b.gpr .rsp := by
  sig_pub [verifyX86_64, Spec.Ecdsa.P521.inst, Proof.Ecdsa.verifyContract, Proof.Ecdsa.verifySig,
    Spec.P521.curve, Spec.Ecdsa.P521.wideScratchWords, X86_64.abi, X86_64.argRegs, p521v_combConsts,
    Abi.withConsts] at h
  exact h.1

/-- The widened state keeps every region apart from `H` that the state does. -/
theorem clear_widen {H : Region} {s : State} (hm : (⟨s.gpr .rcx, 16384⟩ : Region) ∈ s.wr)
    (h : Clear H s) : Clear H (widen s) := by
  intro r hr
  simp only [widen, State.withRegions_rd, State.withRegions_wr] at hr
  rcases List.mem_append.mp hr with hr | hr
  · exact h r (List.mem_append_left _ hr)
  rcases List.mem_cons.mp hr with rfl | hr
  · exact (h _ (List.mem_append_right _ hm)).sub_left (sub8 _)
  · exact h r (List.mem_append_right _ hr)

/-- Regions with the first 8 KiB of the working space added are covered by
those without it. -/
theorem covers_widen {rd ws : List Region} {b : Addr} (hm : (⟨b, 16384⟩ : Region) ∈ ws) :
    Covers (rd ++ ⟨b, 8192⟩ :: ws) (rd ++ ws) := by
  rintro a n ⟨r, hr, hc⟩
  rcases List.mem_append.mp hr with hr | hr
  · exact ⟨r, List.mem_append_left _ hr, hc⟩
  rcases List.mem_cons.mp hr with rfl | hr
  · exact ⟨_, List.mem_append_right _ hm, by simp only [Region.Contains] at hc ⊢; omega_using [hc]⟩
  · exact ⟨r, List.mem_append_right _ hr, hc⟩

theorem wide_implies {st : Nat} (h0 : ∀ s, (spec st).pre s → (spec 0).pre s)
    (hsat : ∃ s, (spec st).pre s) : verifyX86_64.Implies (wideK st) where
  pre s hs := by
    obtain ⟨s₀, h, rfl⟩ := hs
    exact pre_widen (h0 _ h)
  post _ _ _ h := h
  pub _ _ _ _ h := h
  sat := by
    obtain ⟨s, hs⟩ := hsat
    exact ⟨widen s, s, hs, rfl⟩

theorem wide_clear {st : Nat} (h0 : ∀ s, (spec st).pre s → (spec 0).pre s) {H : State → Region}
    (hcl : ∀ s, (spec st).pre s → Clear (H s) s) (hH : ∀ s, H (widen s) = H s) :
    ∀ s, (wideK st).pre s → Clear (H s) s := by
  intro s hs
  obtain ⟨s₀, h, rfl⟩ := hs
  rw [hH]
  exact clear_widen (by rw [wr_spec (h0 _ h)]; simp) (hcl _ h)

/-- A proof from the widened states moves to the contract's states: the
code runs as it does with fewer permissions (`RegionModel.verified_narrowTo`). -/
theorem verified_narrow {c : Prog isa} {st : Nat} (h0 : ∀ s, (spec st).pre s → (spec 0).pre s)
    (hsat : ∃ s, (spec st).pre s) (h : Verified X86_64.target c (wideK st)) :
    Verified X86_64.target c (spec st) :=
  regionModel.verified_narrowTo (T := X86_64.target) (fun _ _ _ _ h => h) h (fun s => s.rd)
    (fun s => ⟨s.gpr .rcx, 8192⟩ :: s.wr) (fun s hs => ⟨s, hs, rfl⟩)
    (fun s hs => covers_widen (by rw [wr_spec (h0 _ hs)]; simp))
    (fun s hs => covers_widen (rd := []) (b := s.gpr .rcx) (ws := s.wr) (by rw [wr_spec (h0 _ hs)]; simp))
    (fun s s' hs hp => post_spec s s' (h0 _ hs) hp) (fun _ _ _ _ hp => hp) hsat

theorem sat_hash32 : (Spec.Ecdsa.P521.inst.verifyHashContract (X86_64.abi.withConsts p521v.combConsts) 120
    Spec.Ecdsa.P521.wideScratchWords).pre (Hash.hashSatState Spec.Ecdsa.P521.inst.curve.len satState) :=
  Hash.hashSat_cons_at (by decide) sat_spec32 (by decide) fun r hr => by
    simp only [satState, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> exact Region.disjoint_of_sep (by decide)

section
variable (hL : Weierstrass.Law Spec.P521.curve)
    (hT : Weierstrass.CombOkW Spec.P521.curve 9 1 Impl.P521.p521G9 Impl.P521.p521G9Start)
    (hI : Weierstrass.X86_64.InvSounds)
include hL hT hI

theorem jointVerify_x86 (s : State) (hs : verifyX86_64.pre s) :
    ∃ t s',Exec isa jointVerifyP521S.inlineAll s t s' ∧ abiPreserved s s' ∧ verifyX86_64.post s s' := by
  exact verify_abi_of_wp hs
    (WP.same jointVerifyP521_same (jointVerify_p521_ok hL hT hI hs))
    (Code.allInstrs_inlineAll jointVerifyP521_rspMxcsr) (Code.noCalls_inlineAll jointVerifyP521_inlineOk)

/-- With 32 bytes of stack, for the return addresses of calls four deep (the points,
the end of the additions, the doubling, the products). -/
theorem jointVerify_verified : Verified X86_64.target jointVerifyP521S (spec 32) :=
  verified_narrow (fun _ h => Sig.pre_stack0_le h) ⟨satState, sat_spec32⟩ <|
    Verified.of_inlineAll (k₀ := verifyX86_64) jointVerifyP521_inlineOk (by decide) (jointVerify_x86 hL hT hI)
      (ConstantTime.of_same jointVerifyP521_same
        (fun s hs => let ⟨t, s', he, _⟩ := jointVerify_p521_ok hL hT hI hs; ⟨t, s', he⟩)
        (jointVerify_ct hL hT hI))
      (wide_implies (fun _ h => Sig.pre_stack0_le h) ⟨satState, sat_spec32⟩)
      (wide_clear (fun _ h => Sig.pre_stack0_le h) (fun _ h => Sig.clearN_of_pre_consts (d := 3) h) fun _ => rfl)
      (fun _ _ _ _ _ hp => hp) fun _ _ _ _ hp => rsp_of_pub hp

/-- `vg_ecdsa_p521_verify`, taking the hash function's output: `jointVerify_verified`,
run on the `len` bytes of the hash (`verifyHash_verified_cons`). -/
theorem verifyHash_verified : Verified X86_64.target
    (Impl.Ecdsa.X86_64.VerifyHash.verifyHash Spec.Ecdsa.P521.inst.curve.len true jointVerifyP521S)
    (Spec.Ecdsa.P521.inst.verifyHashContract (X86_64.abi.withConsts p521v.combConsts) 120
      Spec.Ecdsa.P521.wideScratchWords) :=
  Hash.verifyHash_verified_cons Proof.Ecdsa.Verify.p521_len (by decide) (jointVerify_verified hL hT hI)
    (Code.spSafe_of_checks jointVerifyP521_checks.2) (by lit_decide) (by taint_decide) ⟨_, sat_hash32⟩

omit hL hT hI in
theorem verifyHash_codeSp : (Impl.Ecdsa.X86_64.VerifyHash.verifyHash Spec.Ecdsa.P521.inst.curve.len true Impl.Ecdsa.Verify.X86_64.jointVerifyP521S).all (fun i => !VG.X86_64.isa.writesSp i) = true :=
  Hash.verifyHash_codeSp_of (Code.spSafe_of_checks jointVerifyP521_checks.2)

/-- `vg_ecdsa_p521_verify` as emitted (`Impl.Ecdsa.X86_64.VerifyHash.Fn.verifyHash`), its cleanup included,
meets its contract in constant time and returns without secret residue. -/
theorem verifyHash_scrubbed.body :
    VerifiedScrubbed X86_64.target (Impl.Ecdsa.X86_64.VerifyHash.Fn.verifyHash.body Spec.Ecdsa.P521.inst.curve.len true Impl.Ecdsa.Verify.X86_64.jointVerifyP521S 120) ((Spec.Ecdsa.P521.verifyHashApi Spec.Ecdsa.P521.wideScratchWords).contract (X86_64.abi.withConsts Impl.P521.X86_64.p521v.combConsts) 120) 32 :=
  X86_64.Scrub.verifiedScrubbedAll (api := Spec.Ecdsa.P521.verifyHashApi Spec.Ecdsa.P521.wideScratchWords)
    { code := Impl.Ecdsa.X86_64.VerifyHash.verifyHash Spec.Ecdsa.P521.inst.curve.len true Impl.Ecdsa.Verify.X86_64.jointVerifyP521S
      stack := 120
      verified := verifyHash_verified hL hT hI
      spSafe := verifyHash_codeSp } .sse (VG.Proof.EcKey.X86_64.Scrub.verifyHashOut_consts 120 Spec.Ecdsa.P521.inst Impl.P521.X86_64.p521v.combConsts Spec.Ecdsa.P521.wideScratchWords)

/-- `verifyHash_scrubbed.body` in a frame record of Go's shape. -/
theorem verifyHash_scrubbed :
    VerifiedScrubbed X86_64.target (Impl.Ecdsa.X86_64.VerifyHash.Fn.verifyHash Spec.Ecdsa.P521.inst.curve.len true Impl.Ecdsa.Verify.X86_64.jointVerifyP521S 120)
      ((Spec.Ecdsa.P521.verifyHashApi Spec.Ecdsa.P521.wideScratchWords).contract (X86_64.abi.withConsts Impl.P521.X86_64.p521v.combConsts) (120 + 16)) 32 :=
  VG.X86_64.goFramed_scrubKs (c := Impl.Ecdsa.X86_64.VerifyHash.verifyHash Spec.Ecdsa.P521.inst.curve.len true Impl.Ecdsa.Verify.X86_64.jointVerifyP521S) (n := 120) (verifyHash_scrubbed.body ‹_› ‹_› ‹_›)
    ((VG.Proof.EcKey.X86_64.Scrub.verifyHashOut_consts 120 Spec.Ecdsa.P521.inst Impl.P521.X86_64.p521v.combConsts Spec.Ecdsa.P521.wideScratchWords)) (verifyHash_codeSp) (by lit_decide) (Nat.le_refl _) (by lit_decide)
    (hsat := by exact VG.X86_64.sat_constsOf [] (by decide) (by decide) (by decide +kernel) (by decide +kernel) (VG.X86_64.tablesOk_one p521GW_length (by decide)) (by first | trivial | (rw [Curry.apply_const]; trivial)))

omit hL hT hI in
theorem verifyHash_spSafe : (Impl.Ecdsa.X86_64.VerifyHash.Fn.verifyHash Spec.Ecdsa.P521.inst.curve.len true Impl.Ecdsa.Verify.X86_64.jointVerifyP521S 120).all (fun i => !VG.X86_64.isa.writesSp i) = true := by
  unfold Impl.Ecdsa.X86_64.VerifyHash.Fn.verifyHash
  refine VG.X86_64.goFramed_spSafe ?_
  unfold Impl.Ecdsa.X86_64.VerifyHash.Fn.verifyHash.body
  exact X86_64.Scrub.scrubKs_spSafe verifyHash_codeSp

end
end VG.Proof.Ecdsa.Verify.X86_64.P521
