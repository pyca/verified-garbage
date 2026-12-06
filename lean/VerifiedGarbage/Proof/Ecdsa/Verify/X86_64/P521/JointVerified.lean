module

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

theorem joint_frame_layout : JointFrameLayout p521 publicJoint := by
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

/-! Baseline and ADX joint verification over P-521 satisfy the functional specification. -/

section

namespace VG.Proof.Ecdsa.Verify.X86_64.P521
open VG VG.X86_64 VG.Impl.Ecdsa.X86_64 VG.Impl.P521.X86_64 VG.Impl.Weierstrass.X86_64
open VG.Proof.Ecdsa.X86_64 VG.Proof.P521.X86_64 VG.Proof.Weierstrass VG.Proof.Weierstrass.X86_64
open VG.Proof.Ecdsa.X86_64.P521 (p521_ok p521x_ok p521_tbls p521x_tbls)

section
variable (hL : Law Spec.P521.curve)
    (hT : CombOkW Spec.P521.curve 7 75 Impl.P521.p521Comb75 Impl.P521.p521Comb75Start)
    (hI : InvSounds)

include hL hT hI

theorem jointVerify_p521_ok {s : State} (hp : VPre p521 s) :
    WP isa (Impl.Ecdsa.Verify.X86_64.Cfg.jointVerify p521 publicJoint (Joint.jacDouble publicJoint.K)).inline s
      fun t => (∀ r∈Cfg.saved.map Prod.fst,t.gpr r=s.gpr r) ∧ VPost p521 s t := by
  have hc := p521_ok hI
  refine jointVerify_ok hc.toBaseCfgOk hL rfl (by decide +kernel) (by decide +kernel) hp ?_
  intro a g hM Q hQ hRep
  exact jointPoints_ok hc.toBaseCfgOk hL (.ofComb rfl hT (by decide) (by decide) rfl) rfl (hc.jdbl hL) (by decide +kernel)
    joint_add_layout joint_init_layout joint_prep_layout joint_frame_layout (joint_doubler hc hL)
    (fun h => absurd h (by decide)) hp hM hQ hRep

end
end VG.Proof.Ecdsa.Verify.X86_64.P521
end

end

@[expose] public section

namespace VG.Proof.Ecdsa.Verify.X86_64.P521
open VG VG.X86_64 VG.Impl.Ecdsa.X86_64 VG.Impl.Ecdsa.Verify.X86_64
open VG.Proof.Ecdsa.X86_64
open VG.Proof.Ecdsa.X86_64.P521 (p521W p521_constRegions p521_combConsts satMem_held)

theorem verify_abi_of_wp {code : Prog isa} {s : State} (hs : verifyX86_64.pre s)
    (hw : WP isa code s fun t =>
      (∀ r∈Cfg.saved.map Prod.fst,t.gpr r=s.gpr r) ∧ verifyX86_64.post s t)
    (hc : code.allInstrs (fun i => !Taint.clobbers i .rsp && !loadsMxcsr i)=true)
    (hnc : code.noCalls=true) :
    ∃ t s',Exec isa code s t s' ∧ abiPreserved s s' ∧ verifyX86_64.post s s' := by
  obtain ⟨t,s',he,hsv,hpost⟩ := hw
  rw [Code.allInstrs_eq,List.all_eq_true] at hc
  have hsp : ∀ i∈instrs code,Taint.clobbers i .rsp=false := fun i hi => by
    have := hc i hi
    simp only [Bool.and_eq_true,Bool.not_eq_eq_eq_not,Bool.not_true] at this
    exact this.1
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
    · exact hsv _ (by decide)
    · exact Exec.gpr hsp he
    · exact hsv _ (by decide)
    · exact hsv _ (by decide)
    · exact hsv _ (by decide)
    · exact hsv _ (by decide)
  · rw [hwr] at F
    exact F.readW (r:=⟨s.gpr .rsp,8⟩) (Region.contains_self _ _) (by
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      rintro r rfl
      exact hrs) (by decide)

/-- The shared contract, but with `verifyX86_64`'s postcondition: what the
proofs of the inlined code give. -/
def verifyK₀ : Contract isa :=
  { pre := (Proof.Ecdsa.verifyContract Spec.Ecdsa.P521.inst (X86_64.abi.withConsts p521.combConsts)).pre
    post := verifyX86_64.post
    pub := (Proof.Ecdsa.verifyContract Spec.Ecdsa.P521.inst (X86_64.abi.withConsts p521.combConsts)).pub }

theorem sat_spec8 :
    (Proof.Ecdsa.verifyContract Spec.Ecdsa.P521.inst (X86_64.abi.withConsts p521.combConsts) 8).pre satState := by
  have held : ∀ i < p521W.length, satState.mem.readW (satState.syms "VG_P521_COMB" +
      BitVec.ofNat 64 (8 * i)) 64 = p521W.getD i 0 := satMem_held
  sig_pre [Spec.Ecdsa.P521.inst, Proof.Ecdsa.verifyContract, Proof.Ecdsa.verifySig,
    Spec.P521.curve, Spec.Ecdsa.scratchWords, X86_64.abi, X86_64.argRegs, p521_combConsts,
    Abi.withConsts, p521_constRegions, Abi.constsHeld, stackBelow]
  sig_and_intros
  all_goals first | exact Region.disjoint_of_sep (by decide) | rfl | exact held | decide

/-- The contract with 8 bytes of stack, for the calls' return address. -/
theorem implies8 :
    verifyK₀.Implies (Proof.Ecdsa.verifyContract Spec.Ecdsa.P521.inst (X86_64.abi.withConsts p521.combConsts) 8) :=
  ⟨fun _ hs => Sig.pre_stack0 hs, fun s s' hs hp => implies.post s s' (Sig.pre_stack0 hs) hp,
    fun _ _ _ _ hp => hp, ⟨satState, sat_spec8⟩⟩

theorem sat_spec24 :
    (Proof.Ecdsa.verifyContract Spec.Ecdsa.P521.inst (X86_64.abi.withConsts p521.combConsts) 24).pre satState := by
  have held : ∀ i < p521W.length, satState.mem.readW (satState.syms "VG_P521_COMB" +
      BitVec.ofNat 64 (8 * i)) 64 = p521W.getD i 0 := satMem_held
  sig_pre [Spec.Ecdsa.P521.inst, Proof.Ecdsa.verifyContract, Proof.Ecdsa.verifySig,
    Spec.P521.curve, Spec.Ecdsa.scratchWords, X86_64.abi, X86_64.argRegs, p521_combConsts,
    Abi.withConsts, p521_constRegions, Abi.constsHeld, stackBelow]
  sig_and_intros
  all_goals first | exact Region.disjoint_of_sep (by decide) | rfl | exact held | decide

/-- The contract with 24 bytes of stack, for the calls' return addresses
(the points have a function of their own). -/
theorem implies24 :
    verifyK₀.Implies (Proof.Ecdsa.verifyContract Spec.Ecdsa.P521.inst (X86_64.abi.withConsts p521.combConsts) 24) :=
  ⟨fun _ hs => Sig.pre_stack0_le hs, fun s s' hs hp => implies.post s s' (Sig.pre_stack0_le hs) hp,
    fun _ _ _ _ hp => hp, ⟨satState, sat_spec24⟩⟩

theorem sat_hash8 : (Spec.Ecdsa.P521.inst.verifyHashContract (X86_64.abi.withConsts p521.combConsts) 96).pre
    (Hash.hashSatState Spec.Ecdsa.P521.inst.curve.len satState) :=
  Hash.hashSat_cons_at (by decide) sat_spec8 (by decide) fun r hr => by
    simp only [satState, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> exact Region.disjoint_of_sep (by decide)

theorem sat_hash24 : (Spec.Ecdsa.P521.inst.verifyHashContract (X86_64.abi.withConsts p521.combConsts) 112).pre
    (Hash.hashSatState Spec.Ecdsa.P521.inst.curve.len satState) :=
  Hash.hashSat_cons_at (by decide) sat_spec24 (by decide) fun r hr => by
    simp only [satState, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> exact Region.disjoint_of_sep (by decide)

/-- Code proven with 8 KiB of working space, from the state `Hash.hashSatState` makes of
`satState`, with `vg_ecdsa_p521_verify`'s 16 KiB, of which it writes the first 8 KiB. -/
theorem verified_wide {c : Prog isa} {st : Nat}
    (h : Verified X86_64.target c
      (Spec.Ecdsa.P521.inst.verifyHashContract (X86_64.abi.withConsts p521.combConsts) st))
    (hs : (Spec.Ecdsa.P521.inst.verifyHashContract (X86_64.abi.withConsts p521.combConsts) st).pre
      (Hash.hashSatState Spec.Ecdsa.P521.inst.curve.len satState))
    (hst : st = 96 ∨ st = 112) :
    Verified X86_64.target c (Spec.Ecdsa.P521.inst.verifyHashContract (X86_64.abi.withConsts p521.combConsts) st
      Spec.Ecdsa.P521.scratchWords) :=
  Verified.widen h (fun s => Proof.Ecdsa.Verify.narrowWr Spec.Ecdsa.scratchWords s.wr)
    (fun _ hs => (Proof.Ecdsa.Verify.pre_narrow (Proof.Ecdh.X86_64.narrows.withConsts _) (by decide) hs).2)
    (fun _ hs => (Proof.Ecdsa.Verify.pre_narrow (Proof.Ecdh.X86_64.narrows.withConsts _) (by decide) hs).1)
    (fun _ _ _ h => Proof.Ecdsa.Verify.post_narrow (Proof.Ecdh.X86_64.narrows.withConsts _) h)
    (fun _ _ _ _ h => Proof.Ecdsa.Verify.pub_narrow (Proof.Ecdh.X86_64.narrows.withConsts _) h)
    ⟨_, Proof.Ecdsa.Verify.pre_widen (Proof.Ecdh.X86_64.narrows.withConsts _)
      (fun _ _ h => Proof.Ecdsa.Verify.wf_withConsts Proof.Ecdh.X86_64.narrows (fun _ _ _ _ h => h) _
        (fun f hf t ht r hr => by
          simp only [X86_64.abi, Option.some.injEq] at hf
          subst hf
          change t ∈ Abi.constRegions (fun _ => 0x100000) p521.combConsts at ht
          change r ∈ ([⟨0x8000, 16384⟩] : List Region) at hr
          rw [List.mem_singleton] at hr
          subst hr
          rw [p521_combConsts, p521_constRegions, List.mem_singleton] at ht
          subst ht
          exact Region.disjoint_of_sep (by decide)) h)
      hs
      (fun b hb r hr => by
        change b ∈ some (⟨0x8000, 8192⟩ : Region) at hb
        rw [Option.mem_def, Option.some.injEq] at hb
        subst hb
        change r ∈ List.take (4 - p521.combConsts.length) [⟨0x1000, 133⟩, ⟨0x2000, 66⟩, ⟨0x3000, 132⟩,
          ⟨0x100000, 691200⟩] ++ ([] : List Region) ++ (⟨0x20000, 8⟩ :: stackBelow 0x20000 st) at hr
        rcases hst with rfl | rfl <;>
        · simp only [p521_combConsts, List.length_cons, List.length_nil, List.take, List.append_nil,
            List.cons_append, List.nil_append, stackBelow, List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl | rfl <;> exact Region.disjoint_of_sep (by decide))
      (fun b hb => by
        change b ∈ some (⟨0x8000, 8192⟩ : Region) at hb
        rw [Option.mem_def, Option.some.injEq] at hb
        subst hb
        decide)⟩

section
variable (hL : Weierstrass.Law Spec.P521.curve)
    (hT : Weierstrass.CombOkW Spec.P521.curve 7 75 Impl.P521.p521Comb75 Impl.P521.p521Comb75Start)
    (hI : Weierstrass.X86_64.InvSounds)
include hL hT hI

theorem jointVerify_x86 (s : State) (hs : verifyX86_64.pre s) :
    ∃ t s',Exec isa jointVerifyP521.inline s t s' ∧ abiPreserved s s' ∧ verifyX86_64.post s s' :=
  verify_abi_of_wp hs (jointVerify_p521_ok hL hT hI (pre_of hs))
    (by rw [Code.allInstrs_inline]; exact jointVerifyP521_rspMxcsr) (Code.noCalls_inline jointVerifyP521_inlineOk)

theorem jointVerify_verified : Verified X86_64.target jointVerifyP521
    (Proof.Ecdsa.verifyContract Spec.Ecdsa.P521.inst (X86_64.abi.withConsts p521.combConsts) 8) :=
  Verified.of_inline (k₀ := verifyK₀) jointVerifyP521_inlineOk (fun s hs => jointVerify_x86 hL hT hI s (implies.pre _ hs))
    (jointVerify_ct hL hT hI) implies8 (fun _ h => Sig.clear_of_pre_consts h) (fun _ _ _ _ _ hp => hp)
    fun s₁ s₂ h₁ h₂ hp => (implies.pub s₁ s₂ (Sig.pre_stack0 h₁) (Sig.pre_stack0 h₂) hp).1

/-- `vg_ecdsa_p521_verify`, taking the hash function's output: `jointVerify_verified`,
run on the `len` bytes of the hash (`verifyHash_verified_cons`). -/
theorem verifyHash_verified : Verified X86_64.target
    (Impl.Ecdsa.X86_64.VerifyHash.verifyHash Spec.Ecdsa.P521.inst.curve.len true jointVerifyP521)
    (Spec.Ecdsa.P521.inst.verifyHashContract (X86_64.abi.withConsts p521.combConsts) 96) :=
  Hash.verifyHash_verified_cons Proof.Ecdsa.Verify.p521_len (by decide) (jointVerify_verified hL hT hI)
    (Code.all_of_spTest (by lit_decide)) (by lit_decide) (by taint_decide) ⟨_, sat_hash8⟩

/-- `verifyHash_verified` with `vg_ecdsa_p521_verify`'s 16 KiB of working space. -/
theorem verifyHash_verified_wide : Verified X86_64.target
    (Impl.Ecdsa.X86_64.VerifyHash.verifyHash Spec.Ecdsa.P521.inst.curve.len true jointVerifyP521)
    (Spec.Ecdsa.P521.inst.verifyHashContract (X86_64.abi.withConsts p521.combConsts) 96
      Spec.Ecdsa.P521.scratchWords) :=
  verified_wide (verifyHash_verified hL hT hI) sat_hash8 (.inl rfl)

omit hL hT hI in
theorem verifyHash_codeSp : (Impl.Ecdsa.X86_64.VerifyHash.verifyHash Spec.Ecdsa.P521.inst.curve.len true Impl.Ecdsa.Verify.X86_64.jointVerifyP521).all (fun i => !VG.X86_64.isa.writesSp i) = true := by
  sp_safe

/-- `vg_ecdsa_p521_verify` as emitted (`Impl.Ecdsa.X86_64.VerifyHash.Fn.verifyHash`), its cleanup included,
meets its contract in constant time and returns without secret residue. -/
theorem verifyHash_scrubbed :
    VerifiedScrubbed X86_64.target (Impl.Ecdsa.X86_64.VerifyHash.Fn.verifyHash Spec.Ecdsa.P521.inst.curve.len true Impl.Ecdsa.Verify.X86_64.jointVerifyP521)
      (Spec.Ecdsa.P521.verifyHashApi.contract (X86_64.abi.withConsts Impl.Ecdsa.X86_64.p521.combConsts) 96) 32 :=
  X86_64.Scrub.verifiedScrubbedAll (api := Spec.Ecdsa.P521.verifyHashApi)
    { code := Impl.Ecdsa.X86_64.VerifyHash.verifyHash Spec.Ecdsa.P521.inst.curve.len true Impl.Ecdsa.Verify.X86_64.jointVerifyP521
      stack := 96
      verified := verifyHash_verified_wide hL hT hI
      spSafe := verifyHash_codeSp } .sse (VG.Proof.EcKey.X86_64.Scrub.verifyHashOut_consts 96 Spec.Ecdsa.P521.inst Impl.Ecdsa.X86_64.p521.combConsts Spec.Ecdsa.P521.scratchWords)

omit hL hT hI in
theorem verifyHash_spSafe : (Impl.Ecdsa.X86_64.VerifyHash.Fn.verifyHash Spec.Ecdsa.P521.inst.curve.len true Impl.Ecdsa.Verify.X86_64.jointVerifyP521).all (fun i => !VG.X86_64.isa.writesSp i) = true :=
  X86_64.Scrub.scrubKs_spSafe verifyHash_codeSp

end
end VG.Proof.Ecdsa.Verify.X86_64.P521
