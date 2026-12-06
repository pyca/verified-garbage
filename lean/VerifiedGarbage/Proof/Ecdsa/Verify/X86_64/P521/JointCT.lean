module

public import VerifiedGarbage.Proof.Ecdsa.Verify.Contract
public import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.P521.JointChecks
public import VerifiedGarbage.Impl.Ecdsa.Verify.P521.X86_64
public import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.JointPublic
import VerifiedGarbage.Proof.Ecdsa.X86_64.P521.VerifiedAdx
import VerifiedGarbage.Proof.P521.X86_64.JointLayout
public import VerifiedGarbage.Proof.Ecdsa.X86_64.P521.Verified
import VerifiedGarbage.Proof.Ecdh.X86_64.Main
public import VerifiedGarbage.Impl.P521.X86_64.Joint
public import VerifiedGarbage.TCB.X86_64.Target
public import VerifiedGarbage.Proof.Framework.Contract
public import VerifiedGarbage.Proof.Framework.ConstMem
public import VerifiedGarbage.Proof.Framework.X86_64.Inline
public import VerifiedGarbage.Spec.Ecdsa.P521
public import VerifiedGarbage.Spec.Ecdsa.Verify.P521
public import VerifiedGarbage.Spec.Ecdsa.Verify.Generic
import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.PubVerify
import VerifiedGarbage.Proof.Framework.GetElem
import VerifiedGarbage.Proof.Weierstrass.TCombWords
import VerifiedGarbage.Proof.P521.GTable9Shape
import VerifiedGarbage.Proof.Ecdsa.X86_64.Tables

/-!
# ECDSA verification over P-521 on x86-64: the contract the proof is written against

The facts of `Proof.Ecdsa.verifyContract Spec.Ecdsa.P521.inst` for x86-64, with
16 KiB of working space (`Spec.Ecdsa.P521.scratchWords`), under the calling
convention with the verifier's table of the generator's multiples
(`Abi.withConsts p521v.combConsts`), by name: `vg_ecdsa_p521_verify(public =
rdi, digest = rsi, sig = rdx, scratch = rcx)`, the result in `eax`, and the
table at the address of the static `VG_P521_GTAB`.

The proofs of the parts of the verification that P-521 shares with signing see
the first 8 KiB of the working space, and the joint multiplication all 16 KiB
(its generator digits are past the first 8 KiB). So the proof runs the code
from the state the contract gives, also permitted to write the first 8 KiB as
a region of its own (`widen`), which the 16 KiB cover: `verifyX86_64` states
the facts of that state, and `RegionModel.verified_narrowTo` moves the proof
to the contract's state (`JointVerified.lean`).
-/

-- Formerly `VerifiedGarbage/Proof/Ecdsa/Verify/X86_64/P521/GTables.lean`, which only this module imported.
section

/-!
# ECDSA verification over P-521 on x86-64: the table of the generator's multiples in a static

What the verifier's contract says of its one table, `p521GTab` (`TblHeldG`):
held at the address of the static `VG_P521_GTAB`, not wrapping around, and
apart from the writable regions and the return address; its length
(`p521GW_length`, from the table's shape alone); and a memory holding it, for
the contract's witness (`satMemG`).
-/

@[expose] public section

namespace VG.Proof.Ecdsa.Verify.X86_64.P521

open VG VG.X86_64
open VG.Impl.Ecdsa.X86_64 (Cfg)
open VG.Impl.P521.X86_64 (p521v p521vx p521GTab)

/-- The words of the verifier's table. -/
abbrev p521GW : List (BitVec 64) := p521v.combWords p521GTab

theorem p521v_gtab : p521v.gtab = some p521GTab := rfl

theorem p521vx_gtab : p521vx.gtab = some p521GTab := rfl

/-- The fields of `p521v` and `p521vx` the tables of constants read,
rewritten rather than compared by unfolding (which would evaluate `R`). -/
theorem p521v_comb : p521v.comb = none := rfl

theorem p521vx_comb : p521vx.comb = none := rfl

theorem p521vx_Cv : p521vx.C = p521v.C := rfl

theorem p521vx_nv : p521vx.n = p521v.n := rfl

theorem p521vx_shv : p521vx.sh = p521v.sh := by
  unfold Cfg.sh
  rw [p521vx_Cv]

theorem p521vx_combWords : p521vx.combWords p521GTab = p521GW := by
  unfold p521GW Cfg.combWords Cfg.R
  rw [p521vx_Cv, p521vx_nv]

theorem p521v_combConsts : p521v.combConsts = [("VG_P521_GTAB", p521GW)] := by
  unfold Cfg.combConsts
  rw [p521v_comb, p521v_gtab]
  rfl

theorem p521vx_combConsts : p521vx.combConsts = [("VG_P521_GTAB", p521GW)] := by
  unfold Cfg.combConsts
  rw [p521vx_comb, p521vx_gtab]
  exact congrArg (fun w => [("VG_P521_GTAB", w)]) p521vx_combWords

/-- The table at the static `VG_P521_GTAB`, held, not wrapping around, and
apart from the regions `wr`. -/
def TblHeldG (s : State) (wr : List Region) : Prop :=
  (∀ i < p521GW.length, s.mem.readW (s.syms "VG_P521_GTAB" + BitVec.ofNat 64 (8 * i)) 64 = p521GW.getD i 0) ∧
  (s.syms "VG_P521_GTAB").toNat + 8 * p521GW.length ≤ 2 ^ 64 ∧
  ∀ r ∈ wr, Region.Disjoint ⟨s.syms "VG_P521_GTAB", 8 * p521GW.length⟩ r

/-- `p521GW` has `128 · 18` words, the odd multiples'. -/
theorem p521GW_length : p521GW.length = 2304 :=
  (Proof.Weierstrass.tcombWords_length (n := p521v.n) (R := p521v.R) (p := p521v.C.p)
    (J := 1) (tbl := VG.Impl.Weierstrass.oddRows Impl.P521.p521G9) rfl
    (Proof.Weierstrass.oddRows_rows Proof.P521.p521G9_length Proof.P521.p521G9_rows (by decide))).trans rfl

/-- The table's region, `8 · 2304` bytes at the static's address. -/
theorem p521G_constRegions (f : String → BitVec 64) :
    Abi.constRegions f [("VG_P521_GTAB", p521GW)] = [⟨f "VG_P521_GTAB", 18432⟩] := by
  rw [Proof.Ecdsa.X86_64.constRegions_single, p521GW_length]

/-- The memory of the contract's witness: the table at `0x100000`
(irreducible: unfolding it in a definitional check would evaluate the
table). -/
@[irreducible] def satMemG : Mem := constMem 0x100000 p521GW

theorem satMemG_held : ∀ i < p521GW.length,
    satMemG.readW (0x100000 + BitVec.ofNat 64 (8 * i)) 64 = p521GW.getD i 0 := by
  unfold satMemG
  exact constMem_held _ _ (by rw [p521GW_length]; omega_using [])

end VG.Proof.Ecdsa.Verify.X86_64.P521
end

end

@[expose] public section

namespace VG.Proof.Ecdsa.Verify.X86_64.P521

open VG VG.X86_64 Spec.Weierstrass Spec.Ecdsa
open VG.Impl.P521.X86_64 (p521v)

/-- Whether the signature at `sig` of the hash at `digest` is valid for the
public key at `pk`, as the specification says. -/
abbrev vf (m : Mem) (pk digest sig : Addr) : Bool :=
  verify Spec.P521.curve (bytesAt m pk 133) (hashToInt Spec.P521.curve (bytesAt m digest 66)) (bytesAt m sig 132)

/-- `s`, also permitted to write the first 8 KiB of its working space as a
region of its own. -/
def widen (s : State) : State := s.withRegions s.rd (⟨s.gpr .rcx, 8192⟩ :: s.wr)

/-- The facts of a widened state (`widen`) of the contract's: the working
space of 16 KiB, and its first 8 KiB as a region of its own. -/
def verifyX86_64 : Contract X86_64.isa where
  pre s :=
    let pk : Region := ⟨s.gpr .rdi, 133⟩
    let digest : Region := ⟨s.gpr .rsi, 66⟩
    let sig : Region := ⟨s.gpr .rdx, 132⟩
    let scratch : Region := ⟨s.gpr .rcx, 16384⟩
    let ret : Region := ⟨s.gpr .rsp, 8⟩
    s.rd = [pk, digest, sig, ⟨s.syms "VG_P521_GTAB", 8 * p521GW.length⟩] ∧
      s.wr = [⟨s.gpr .rcx, 8192⟩, scratch] ∧
      pk.Disjoint scratch ∧ digest.Disjoint scratch ∧ sig.Disjoint scratch ∧ ret.Disjoint scratch ∧
      (s.gpr .rcx).toNat + 16384 ≤ 2 ^ 64 ∧ TblHeldG s [scratch, ret]
  post s s' := (s'.gpr .rax).setWidth 32 = if vf s.mem (s.gpr .rdi) (s.gpr .rsi) (s.gpr .rdx) then 1 else 0
  pub s₁ s₂ := (Proof.Ecdsa.verifyContract Spec.Ecdsa.P521.inst (X86_64.abi.withConsts p521v.combConsts) 0
    Spec.Ecdsa.P521.scratchWords).pub s₁ s₂

/-- A state satisfying the contract's precondition. -/
def satState : State where
  gpr r := match r with
    | .rdi => 0x1000 | .rsi => 0x2000 | .rdx => 0x3000 | .rcx => 0x8000
    | .rsp => 0x20000 | _ => 0
  cf := none
  zf := none
  sf := none
  of := none
  mem := satMemG
  rd := [⟨0x1000, 133⟩, ⟨0x2000, 66⟩, ⟨0x3000, 132⟩, ⟨0x100000, 18432⟩]
  wr := [⟨0x8000, 16384⟩]
  syms _ := 0x100000

theorem sat_spec8 :
    (Proof.Ecdsa.verifyContract Spec.Ecdsa.P521.inst (X86_64.abi.withConsts p521v.combConsts) 8
      Spec.Ecdsa.P521.scratchWords).pre satState := by
  have held : ∀ i < p521GW.length, satState.mem.readW (satState.syms "VG_P521_GTAB" +
      BitVec.ofNat 64 (8 * i)) 64 = p521GW.getD i 0 := satMemG_held
  sig_pre [Spec.Ecdsa.P521.inst, Proof.Ecdsa.verifyContract, Proof.Ecdsa.verifySig,
    Spec.P521.curve, Spec.Ecdsa.P521.scratchWords, X86_64.abi, X86_64.argRegs, p521v_combConsts,
    Abi.withConsts, p521G_constRegions, Abi.constsHeld, stackBelow]
  sig_and_intros
  all_goals first | exact Region.disjoint_of_sep (by decide) | rfl | exact held | decide

theorem sat_spec24 :
    (Proof.Ecdsa.verifyContract Spec.Ecdsa.P521.inst (X86_64.abi.withConsts p521v.combConsts) 24
      Spec.Ecdsa.P521.scratchWords).pre satState := by
  have held : ∀ i < p521GW.length, satState.mem.readW (satState.syms "VG_P521_GTAB" +
      BitVec.ofNat 64 (8 * i)) 64 = p521GW.getD i 0 := satMemG_held
  sig_pre [Spec.Ecdsa.P521.inst, Proof.Ecdsa.verifyContract, Proof.Ecdsa.verifySig,
    Spec.P521.curve, Spec.Ecdsa.P521.scratchWords, X86_64.abi, X86_64.argRegs, p521v_combConsts,
    Abi.withConsts, p521G_constRegions, Abi.constsHeld, stackBelow]
  sig_and_intros
  all_goals first | exact Region.disjoint_of_sep (by decide) | rfl | exact held | decide

/-- The facts of the widened state, from the contract's. -/
theorem pre_widen {s : State}
    (h : (Proof.Ecdsa.verifyContract Spec.Ecdsa.P521.inst (X86_64.abi.withConsts p521v.combConsts) 0
      Spec.Ecdsa.P521.scratchWords).pre s) : verifyX86_64.pre (widen s) := by
  sig_pre [Spec.Ecdsa.P521.inst, Proof.Ecdsa.verifyContract, Proof.Ecdsa.verifySig,
    Spec.P521.curve, Spec.Ecdsa.P521.scratchWords, X86_64.abi, X86_64.argRegs, p521v_combConsts,
    Abi.withConsts, p521G_constRegions, Abi.constsHeld, stackBelow] at h
  obtain ⟨hd, hheld, hfit, hdw, hdr, -, ht, hw, h1, h2, h3, -, -, -, r4, -, -, -, f4⟩ := h
  simp only [verifyX86_64, widen, State.withRegions_gpr, State.withRegions_mem, State.withRegions_rd,
    State.withRegions_wr, TblHeldG, p521GW_length]
  rw [p521GW_length] at hheld
  refine ⟨?_, by rw [hw], h1, h2, h3, r4, f4, hheld, hfit, fun r hr => ?_⟩
  · rw [← List.take_append_drop (s.rd.length - 1) s.rd, ht, hd]; rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact hdw _ (by rw [hw]; simp)
    · exact hdr

/-- `verifyX86_64`'s postcondition gives the contract's. -/
theorem post_spec : ∀ s s', (Proof.Ecdsa.verifyContract Spec.Ecdsa.P521.inst
      (X86_64.abi.withConsts p521v.combConsts) 0 Spec.Ecdsa.P521.scratchWords).pre s →
    verifyX86_64.post s s' →
    (Proof.Ecdsa.verifyContract Spec.Ecdsa.P521.inst (X86_64.abi.withConsts p521v.combConsts) 0
      Spec.Ecdsa.P521.scratchWords).post s s' := by
  sig_implies_post [Spec.Ecdsa.P521.inst, Proof.Ecdsa.verifyContract,
    Proof.Ecdsa.verifySig, Spec.P521.curve, Spec.Ecdsa.P521.scratchWords, X86_64.abi,
    X86_64.argRegs, p521v_combConsts, Abi.withConsts, verifyX86_64, vf]

end VG.Proof.Ecdsa.Verify.X86_64.P521

end

/-!
# ECDSA verification over P-521 on x86-64: the joint verifier's curve and contract

`p521v` and `p521vx` are `p521` and `p521x` with the table of the
generator's multiples in place of the comb: the same curve, layout and
multiplications, so the same facts (`p521v_ok`, from `p521_ok`), and the
widened state's facts give theirs (`pre_of`), with the 16 KiB its joint
multiplication sees (`wr16`, `fit16`). The shared contract makes the key,
the digest and the signature public (`jointPublic_of_spec`).
-/

@[expose] public section

namespace VG.Proof.Ecdsa.Verify.X86_64.P521

open VG VG.X86_64 VG.Impl.Ecdsa.X86_64 VG.Impl.P521.X86_64
open VG.Proof.Ecdsa.X86_64 VG.Proof.Ecdsa.X86_64.P521 VG.Proof.Weierstrass VG.Proof.Ecdh.X86_64
open VG.Proof.Weierstrass.X86_64 (InvSounds)

theorem p521v_ok (hI : InvSounds) : CfgOk p521v := cfgOk_gtab (p521_ok hI) _

theorem p521vx_ok (hI : InvSounds) : CfgOk p521vx := cfgOk_gtab (p521x_ok hI) _

/-- The first 8 KiB of the working space are inside its 16 KiB. -/
theorem sub8 (b : Addr) : Region.Sub ⟨b, size⟩ ⟨b, 16384⟩ := Region.sub_of_ble rfl

theorem pre_of {s : State} (h : verifyX86_64.pre s) : VPre p521v s := by
  obtain ⟨h1, h2, h3, h4, h5, -, h7, held, fit, hdw⟩ := h
  refine ⟨by rw [h1, p521v_combConsts, show p521v.C.len = 66 from rfl]; simp only [Abi.constRegions_cons,
    Abi.constRegions_nil, List.cons_append, List.nil_append], (by rw [h2]; simp),
    h3.sub_right (sub8 _), h4.sub_right (sub8 _), h5.sub_right (sub8 _), by unfold size; omega_using [h7], ?_⟩
  rw [TblsHeld, p521v_combConsts, Abi.constRegions_cons, Abi.constRegions_nil, Sig.forall_mem_const_single]
  refine ⟨fun c hc => ?_, fit, fun r hr => ?_⟩
  · simp only [List.mem_singleton] at hc; subst hc; exact held
  · rw [h2] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact (hdw _ (by simp)).sub_right (sub8 _)
    · exact hdw _ (by simp)

theorem pre_of_x {s : State} (h : verifyX86_64.pre s) : VPre p521vx s := by
  obtain ⟨h1, h2, h3, h4, h5, -, h7, held, fit, hdw⟩ := h
  refine ⟨by rw [h1, p521vx_combConsts, show p521vx.C.len = 66 from rfl]; simp only [Abi.constRegions_cons,
    Abi.constRegions_nil, List.cons_append, List.nil_append], (by rw [h2]; simp),
    h3.sub_right (sub8 _), h4.sub_right (sub8 _), h5.sub_right (sub8 _), by unfold size; omega_using [h7], ?_⟩
  rw [TblsHeld, p521vx_combConsts, Abi.constRegions_cons, Abi.constRegions_nil, Sig.forall_mem_const_single]
  refine ⟨fun c hc => ?_, fit, fun r hr => ?_⟩
  · simp only [List.mem_singleton] at hc; subst hc; exact held
  · rw [h2] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact (hdw _ (by simp)).sub_right (sub8 _)
    · exact hdw _ (by simp)

/-- The 16 KiB of working space are writable. -/
theorem wr16 {s : State} (h : verifyX86_64.pre s) : (⟨s.gpr .rcx, 16384⟩ : Region) ∈ s.wr := by
  rw [h.2.1]; simp

theorem fit16 {s : State} (h : verifyX86_64.pre s) : (s.gpr .rcx).toNat + 16384 ≤ 2 ^ 64 :=
  h.2.2.2.2.2.2.1

theorem jointPublic_of_spec {a b : State} (pub : verifyX86_64.pub a b) :
    JointPublic p521v p521GTab a b := by
  sig_pub [verifyX86_64, Spec.Ecdsa.P521.inst,Proof.Ecdsa.verifyContract,Proof.Ecdsa.verifySig,
    Spec.P521.curve,Spec.Ecdsa.P521.scratchWords,X86_64.abi,X86_64.argRegs,p521v_combConsts,
    Abi.withConsts] at pub
  obtain ⟨_,hsy,inputs,h0,h1,h2,h3⟩ := pub
  have eqBytes := (List.map_inj_right (fun (a b : BitVec 8) h => BitVec.eq_of_toNat_eq h)).mp inputs
  have parts := List.append_inj eqBytes (by simp only [List.length_append,length_bytesAt])
  have kd := List.append_inj parts.1 (by simp only [length_bytesAt])
  have key := kd.1
  rw [peer_bytes _ _ 66,peer_bytes _ _ 66] at key
  obtain ⟨tag,xy⟩ := List.cons.inj key
  have coords := List.append_inj xy (by simp only [length_bytesAt])
  have sig := parts.2
  change Spec.Ecdsa.bytesAt a.mem (a.gpr .rdx) (66+66)=
    Spec.Ecdsa.bytesAt b.mem (b.gpr .rdx) (66+66) at sig
  rw [bytesAt_add,bytesAt_add] at sig
  have rs := List.append_inj sig (by simp only [length_bytesAt])
  refine ⟨Taint.agree_ofRegs ?_,hsy,tag,congrArg Spec.Weierstrass.ofBytes coords.1,
    congrArg Spec.Weierstrass.ofBytes coords.2,
    congrArg (fun bs => Spec.Weierstrass.ofBytes bs >>> p521v.sh) kd.2,
    congrArg Spec.Weierstrass.ofBytes rs.1,congrArg Spec.Weierstrass.ofBytes rs.2⟩
  intro r hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl
  · exact h0
  · exact h1
  · exact h2
  · exact h3

/-- `p521vx`'s public inputs are `p521v`'s: the same curve and shift. -/
theorem jointPublic_x {a b : State} (h : JointPublic p521v p521GTab a b) :
    JointPublic p521vx p521GTab a b := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩ := h
  refine ⟨h1,h2,h3,?_,?_,?_,?_,?_⟩
  · simpa only [keyX,p521vx_Cv] using h4
  · simpa only [keyY,p521vx_Cv] using h5
  · simpa only [dig,p521vx_Cv,p521vx_shv] using h6
  · simpa only [sigR,p521vx_Cv] using h7
  · simpa only [sigS,p521vx_Cv] using h8

end VG.Proof.Ecdsa.Verify.X86_64.P521

end

/-! Whole-function timing of P-521's joint verification follows the public-input contract. -/

@[expose] public section

namespace VG.Proof.Ecdsa.Verify.X86_64.P521
open VG VG.X86_64 VG.Impl.Ecdsa.X86_64 VG.Impl.P521.X86_64 VG.Impl.Weierstrass.X86_64
open VG.Proof.Ecdsa.X86_64 VG.Proof.P521.X86_64 VG.Proof.Weierstrass VG.Proof.Weierstrass.X86_64

section
variable (hL : Law Spec.P521.curve)
    (hT : CombOkW Spec.P521.curve 9 1 Impl.P521.p521G9 Impl.P521.p521G9Start)
    (hI : InvSounds)
include hL hT hI

theorem jointVerify_p521_public_ct :
    ConstantTime isa verifyX86_64.pre (JointPublic p521v p521GTab)
      (Impl.Ecdsa.Verify.X86_64.Cfg.jointVerify p521v publicJoint (Joint.jacDouble publicJoint.K)).inline := by
  have hc := p521v_ok hI
  refine jointVerify_ct_of_pointsP pre_of hc.toBaseCfgOk joint_before_ct ?_ joint_after_ct
  intro s₀ t₀ ps pt pub
  exact jointPointsS_relCT hc.toBaseCfgOk hL (hc.jdbl hL) (.ofGTab rfl hT (by decide) (by decide) rfl rfl rfl) rfl
    (by decide +kernel) (by decide) joint_add_layout joint_init_layout joint_prep_layout (joint_doubler hc hL)
    joint_mul_checks (fun h => absurd h (by decide)) (pre_of ps) (pre_of pt) (wr16 ps) (wr16 pt) (fit16 ps) pub

theorem jointVerify_ct :
    ConstantTime isa verifyX86_64.pre verifyX86_64.pub Impl.Ecdsa.Verify.X86_64.jointVerifyP521.inline :=
  fun _ _ _ _ _ _ pre₁ pre₂ pub e₁ e₂ =>
    jointVerify_p521_public_ct hL hT hI _ _ _ _ _ _ pre₁ pre₂ (jointPublic_of_spec pub) e₁ e₂

end
end VG.Proof.Ecdsa.Verify.X86_64.P521
