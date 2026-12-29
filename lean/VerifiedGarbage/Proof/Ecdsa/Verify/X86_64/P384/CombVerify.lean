module

public import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.P384.CombPoints
public import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.P384.JointCT
public import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.P384.JointChecks
public import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.P384.JointIfmaLit
public import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.JointMain
public import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.JointTiming
public import VerifiedGarbage.Proof.Ecdsa.Verify.Contract
import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.Hash
public import VerifiedGarbage.Proof.Framework.ConstMem
public import VerifiedGarbage.Proof.Framework.Contract
public import VerifiedGarbage.Proof.Framework.X86_64.TaintErase
public import VerifiedGarbage.Proof.Framework.X86_64.TaintSym
public import VerifiedGarbage.Proof.Framework.X86_64.CallInlineN
public import VerifiedGarbage.Proof.Weierstrass.PrimeOrder
public import VerifiedGarbage.Spec.Ecdsa.P384
public import VerifiedGarbage.Spec.Ecdsa.Verify.Generic
public import VerifiedGarbage.TCB.X86_64.Target
import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.PubVerify
import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.Main
import VerifiedGarbage.Proof.Ecdsa.X86_64.CombLays
import VerifiedGarbage.Proof.Ecdh.X86_64.Main
import VerifiedGarbage.Proof.Ecdh.X86_64.P384.VerifiedIfma
import VerifiedGarbage.Proof.Fe48.X86_64.P384Win
import VerifiedGarbage.Proof.P384.Prime
import VerifiedGarbage.Proof.Framework.LitShare
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.X86_64.Lit
import VerifiedGarbage.Proof.Framework.Taint
import VerifiedGarbage.Proof.Framework.KernelRfl
meta import VerifiedGarbage.Proof.Ecdsa.Verify.Contract
meta import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.P384.CombPoints
meta import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.P384.JointIfmaLit
meta import VerifiedGarbage.Proof.Framework.X86_64.TaintErase
meta import VerifiedGarbage.Proof.Framework.X86_64.TaintSym
meta import VerifiedGarbage.Proof.Framework.LitShare
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.X86_64.Lit
meta import VerifiedGarbage.Proof.Framework.Taint
meta import VerifiedGarbage.Proof.Framework.KernelRfl
meta import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.JointTiming
meta import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.JointMain

/-!
# ECDSA verification over P-384 on x86-64 with AVX512_IFMA: the points by ECDH's comb

`jointVerifyP384Ifma` computes `[v]Q` with ECDH's six-base comb (`vg_p384_comb6_ifma`) and `[u]G` with
`vg_p384_mul_base_ifma`, so it reads both of their tables of constants (`VG_P384_HCOMB64`, `VG_P384_ECDH_IFMA`):
its contract has them and the constants of the latter's comb (`VG_P384_COMB_IFMA`; `verifyX86_64C`), and only the pointers and the tables' addresses are public in it.
The points' code meets `JointPointsPost` (`pointsC_ok`), and its timing depends only on the scratch's
address and the tables' (`points_ct`, by taint tracking on the code without its displacements).
-/

@[expose] public section

namespace VG.Proof.Ecdsa.Verify.X86_64.P384.Comb

open VG VG.X86_64 Spec.Weierstrass Spec.Ecdsa
open VG.Impl.Ecdsa.X86_64
open VG.Impl.Ecdsa.Verify.X86_64 (p384vxc p384vxi points384Comb points384CombG)
open VG.Proof.Mont VG.Proof.Ecdsa.X86_64 VG.Proof.Weierstrass VG.Proof.Weierstrass.X86_64 VG.Proof.Ecdh.X86_64
open VG.Proof.Ecdsa.Verify.X86_64
open VG.Proof.Ecdsa.X86_64.P384 (p384x8W p384x8W_length p384cW p384cW_length ctab_of p384xs_ok)
open VG.Proof.Fe48.X86_64.P384Half (CTab)
open VG.Proof.Ecdh.X86_64.P384 (ConstsG constsWords_length mulQCZ)
open VG.Impl.Fe48.X86_64.P384EcdhWin (constsName constsWords)

/-! ## The contract -/

theorem p384vxc_combConsts : p384vxc.combConsts = [("VG_P384_HCOMB64", p384x8W), ("VG_P384_ECDH_IFMA", constsWords),
      ("VG_P384_COMB_IFMA", p384cW)] :=
  rfl

/-- The tables at their statics, held, not wrapping around, and apart from the regions `wr`. -/
def TblHeldC (s : State) (wr : List Region) : Prop :=
  (∀ i < p384x8W.length, s.mem.readW (s.syms "VG_P384_HCOMB64" + BitVec.ofNat 64 (8 * i)) 64 = p384x8W.getD i 0) ∧
  (s.syms "VG_P384_HCOMB64").toNat + 8 * p384x8W.length ≤ 2 ^ 64 ∧
  (∀ r ∈ wr, Region.Disjoint ⟨s.syms "VG_P384_HCOMB64", 8 * p384x8W.length⟩ r) ∧
  (∀ i < constsWords.length, s.mem.readW (s.syms "VG_P384_ECDH_IFMA" + BitVec.ofNat 64 (8 * i)) 64 = constsWords.getD i 0) ∧
  (s.syms "VG_P384_ECDH_IFMA").toNat + 8 * constsWords.length ≤ 2 ^ 64 ∧
  (∀ r ∈ wr, Region.Disjoint ⟨s.syms "VG_P384_ECDH_IFMA", 8 * constsWords.length⟩ r) ∧
  (∀ i < p384cW.length, s.mem.readW (s.syms "VG_P384_COMB_IFMA" + BitVec.ofNat 64 (8 * i)) 64 = p384cW.getD i 0) ∧
  (s.syms "VG_P384_COMB_IFMA").toNat + 8 * p384cW.length ≤ 2 ^ 64 ∧
  ∀ r ∈ wr, Region.Disjoint ⟨s.syms "VG_P384_COMB_IFMA", 8 * p384cW.length⟩ r

/-- The words at `0x200000` in `satMemC`: the comb's constants, zeros up to a multiple of 64 bytes, and
`vg_p384_mul_base_ifma`'s constants. -/
def satWords : List (BitVec 64) := constsWords ++ (List.replicate 8 0 ++ p384cW)

theorem satWords_length : satWords.length = 373 := by
  rw [satWords, List.length_append, List.length_append, constsWords_length, p384cW_length, List.length_replicate]

/-- The memory of the contracts' witnesses: `vg_p384_mul_base_ifma`'s table at `0x100000`, the comb's
constants at `0x200000`, `vg_p384_mul_base_ifma`'s at `0x200980`. -/
@[irreducible] def satMemC : Mem := constMem2 0x100000 p384x8W 0x200000 satWords

theorem satMemC_held : ∀ i < p384x8W.length,
    satMemC.readW (0x100000 + BitVec.ofNat 64 (8 * i)) 64 = p384x8W.getD i 0 := by
  unfold satMemC
  exact constMem2_held₁ _ _ _ _ (by rw [p384x8W_length]; decide) (by rw [satWords_length]; decide)

theorem satMemC_words : ∀ i < satWords.length,
    satMemC.readW (0x200000 + BitVec.ofNat 64 (8 * i)) 64 = satWords.getD i 0 := by
  unfold satMemC
  exact constMem2_held₂ _ _ _ _ (by rw [satWords_length]; decide)

theorem satMemC_heldT : ∀ i < constsWords.length,
    satMemC.readW (0x200000 + BitVec.ofNat 64 (8 * i)) 64 = constsWords.getD i 0 := fun i hi => by
  rw [satMemC_words i (by rw [satWords_length]; rw [constsWords_length] at hi; omega), satWords,
    List.getD_eq_getElem?_getD, List.getElem?_append_left hi, ← List.getD_eq_getElem?_getD]

theorem satMemC_heldW : ∀ i < p384cW.length,
    satMemC.readW (0x200980 + BitVec.ofNat 64 (8 * i)) 64 = p384cW.getD i 0 := fun i hi => by
  have h := satMemC_words (296 + (8 + i)) (by rw [satWords_length]; rw [p384cW_length] at hi; omega)
  rw [satWords, List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [constsWords_length]; omega), constsWords_length,
    Nat.add_sub_cancel_left, List.getElem?_append_right (by rw [List.length_replicate]; omega),
    List.length_replicate, Nat.add_sub_cancel_left, ← List.getD_eq_getElem?_getD] at h
  rw [← h, show 8 * (296 + (8 + i)) = 2432 + 8 * i by omega, ← BitVec.ofNat_add_ofNat, ← BitVec.add_assoc]
  rfl

def verifyX86_64C : Contract X86_64.isa where
  pre s :=
    let pk : Region := ⟨s.gpr .rdi, 97⟩
    let digest : Region := ⟨s.gpr .rsi, 48⟩
    let sig : Region := ⟨s.gpr .rdx, 96⟩
    let scratch : Region := ⟨s.gpr .rcx, 8192⟩
    let ret : Region := ⟨s.gpr .rsp, 8⟩
    s.rd = [pk, digest, sig, ⟨s.syms "VG_P384_HCOMB64", 8 * p384x8W.length⟩,
      ⟨s.syms "VG_P384_ECDH_IFMA", 8 * constsWords.length⟩, ⟨s.syms "VG_P384_COMB_IFMA", 8 * p384cW.length⟩] ∧ s.wr = [scratch] ∧
      pk.Disjoint scratch ∧ digest.Disjoint scratch ∧ sig.Disjoint scratch ∧ ret.Disjoint scratch ∧
      (s.gpr .rcx).toNat + 8192 ≤ 2 ^ 64 ∧ TblHeldC s [scratch, ret]
  post := verifyX86_64.post
  pub s₁ s₂ := s₁.gpr .rsp = s₂.gpr .rsp ∧ s₁.gpr .rdi = s₂.gpr .rdi ∧ s₁.gpr .rsi = s₂.gpr .rsi ∧
    s₁.gpr .rdx = s₂.gpr .rdx ∧ s₁.gpr .rcx = s₂.gpr .rcx ∧ s₁.syms "VG_P384_HCOMB64" = s₂.syms "VG_P384_HCOMB64" ∧
    s₁.syms "VG_P384_ECDH_IFMA" = s₂.syms "VG_P384_ECDH_IFMA" ∧ s₁.syms "VG_P384_COMB_IFMA" = s₂.syms "VG_P384_COMB_IFMA"

/-- A state satisfying the precondition. -/
def satStateC : State where
  gpr r := match r with
    | .rdi => 0x1000 | .rsi => 0x2000 | .rdx => 0x3000 | .rcx => 0x8000
    | .rsp => 0x20000 | _ => 0
  cf := none
  zf := none
  sf := none
  of := none
  mem := satMemC
  rd := [⟨0x1000, 97⟩, ⟨0x2000, 48⟩, ⟨0x3000, 96⟩, ⟨0x100000, 49152⟩, ⟨0x200000, 2368⟩, ⟨0x200980, 552⟩]
  wr := [⟨0x8000, 8192⟩]
  syms n := if n = "VG_P384_ECDH_IFMA" then 0x200000 else if n = "VG_P384_COMB_IFMA" then 0x200980 else 0x100000

/-- The shared contract's precondition, from its facts. -/
theorem spec_preC {s : State}
    (hrd : s.rd = [⟨s.gpr .rdi, 97⟩, ⟨s.gpr .rsi, 48⟩, ⟨s.gpr .rdx, 96⟩,
      ⟨s.syms "VG_P384_HCOMB64", 8 * p384x8W.length⟩, ⟨s.syms "VG_P384_ECDH_IFMA", 8 * constsWords.length⟩,
      ⟨s.syms "VG_P384_COMB_IFMA", 8 * p384cW.length⟩])
    (hw : s.wr = [⟨s.gpr .rcx, 8192⟩])
    (h1 : Region.Disjoint ⟨s.gpr .rdi, 97⟩ ⟨s.gpr .rcx, 8192⟩)
    (h2 : Region.Disjoint ⟨s.gpr .rsi, 48⟩ ⟨s.gpr .rcx, 8192⟩)
    (h3 : Region.Disjoint ⟨s.gpr .rdx, 96⟩ ⟨s.gpr .rcx, 8192⟩)
    (r1 : Region.Disjoint ⟨s.gpr .rsp, 8⟩ ⟨s.gpr .rdi, 97⟩) (r2 : Region.Disjoint ⟨s.gpr .rsp, 8⟩ ⟨s.gpr .rsi, 48⟩)
    (r3 : Region.Disjoint ⟨s.gpr .rsp, 8⟩ ⟨s.gpr .rdx, 96⟩) (r4 : Region.Disjoint ⟨s.gpr .rsp, 8⟩ ⟨s.gpr .rcx, 8192⟩)
    (f0 : (s.gpr .rdi).toNat + 97 ≤ 2 ^ 64) (f1 : (s.gpr .rsi).toNat + 48 ≤ 2 ^ 64)
    (f2 : (s.gpr .rdx).toNat + 96 ≤ 2 ^ 64) (f3 : (s.gpr .rcx).toNat + 8192 ≤ 2 ^ 64)
    (ht : TblHeldC s [⟨s.gpr .rcx, 8192⟩, ⟨s.gpr .rsp, 8⟩])
    (hal : (s.syms "VG_P384_HCOMB64").toNat % 64 = 0) (halT : (s.syms "VG_P384_ECDH_IFMA").toNat % 64 = 0)
    (halW : (s.syms "VG_P384_COMB_IFMA").toNat % 64 = 0) :
    (Proof.Ecdsa.verifyContract Spec.Ecdsa.P384.inst (X86_64.abi.withConsts p384vxc.combConsts)).pre s := by
  sig_pre [Spec.Ecdsa.P384.inst, Proof.Ecdsa.verifyContract, Proof.Ecdsa.verifySig,
    Spec.P384.curve, Spec.Ecdsa.scratchWords, X86_64.abi, X86_64.argRegs, p384vxc_combConsts,
    Abi.withConsts, Abi.constRegions, Abi.constsHeld, stackBelow]
  obtain ⟨held, fit, hdw, heldT, fitT, hdwT, heldW, fitW, hdwW⟩ := ht
  exact ⟨by rw [hrd]; rfl, held, heldT, heldW, fit, by rw [hw]; exact fun r hr => hdw r (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; simp [hr]),
    hdw _ (by simp), fitT, by rw [hw]; exact fun r hr => hdwT r (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; simp [hr]),
    hdwT _ (by simp), fitW, by rw [hw]; exact fun r hr => hdwW r (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; simp [hr]),
    hdwW _ (by simp), hal, halT, halW, by rw [hrd]; rfl, hw, h1, h2, h3, r1, r2, r3, r4, f0, f1, f2, f3⟩

theorem sat_specC : (Proof.Ecdsa.verifyContract Spec.Ecdsa.P384.inst (X86_64.abi.withConsts p384vxc.combConsts)).pre
    satStateC := by
  have hl := p384x8W_length
  have hlT := constsWords_length
  have hlW := p384cW_length
  have heldW : ∀ i < p384cW.length, satStateC.mem.readW (satStateC.syms "VG_P384_COMB_IFMA" +
      BitVec.ofNat 64 (8 * i)) 64 = p384cW.getD i 0 := satMemC_heldW
  have held : ∀ i < p384x8W.length, satStateC.mem.readW (satStateC.syms "VG_P384_HCOMB64" +
      BitVec.ofNat 64 (8 * i)) 64 = p384x8W.getD i 0 := satMemC_held
  have heldT : ∀ i < constsWords.length, satStateC.mem.readW (satStateC.syms "VG_P384_ECDH_IFMA" +
      BitVec.ofNat 64 (8 * i)) 64 = constsWords.getD i 0 := satMemC_heldT
  refine spec_preC (by rw [hl, hlT, hlW]; rfl) rfl (Region.disjoint_of_sep (by decide))
    (Region.disjoint_of_sep (by decide)) (Region.disjoint_of_sep (by decide))
    (Region.disjoint_of_sep (by decide)) (Region.disjoint_of_sep (by decide))
    (Region.disjoint_of_sep (by decide)) (Region.disjoint_of_sep (by decide))
    (by decide) (by decide) (by decide) (by decide) ⟨held, ?_, ?_, heldT, ?_, ?_, heldW, ?_, ?_⟩ (by decide)
    (by decide) (by decide)
  all_goals first
    | (rw [hl]; decide)
    | (rw [hlT]; decide)
    | (rw [hlW]; decide)
    | (rw [hl]; simp only [List.mem_cons, List.not_mem_nil, or_false]
       rintro r (rfl | rfl) <;> exact Region.disjoint_of_sep (by decide))
    | (rw [hlT]; simp only [List.mem_cons, List.not_mem_nil, or_false]
       rintro r (rfl | rfl) <;> exact Region.disjoint_of_sep (by decide))
    | (rw [hlW]; simp only [List.mem_cons, List.not_mem_nil, or_false]
       rintro r (rfl | rfl) <;> exact Region.disjoint_of_sep (by decide))

theorem impliesC :
    verifyX86_64C.Implies (Proof.Ecdsa.verifyContract Spec.Ecdsa.P384.inst (X86_64.abi.withConsts p384vxc.combConsts)) where
  pre s h := by
    sig_pre [Spec.Ecdsa.P384.inst, Proof.Ecdsa.verifyContract, Proof.Ecdsa.verifySig,
      Spec.P384.curve, Spec.Ecdsa.scratchWords, X86_64.abi, X86_64.argRegs, p384vxc_combConsts,
      Abi.withConsts, Abi.constRegions, Abi.constsHeld, stackBelow] at h
    obtain ⟨hd, hheld, hheldT, hheldW, hfit, hdw, hdr, hfitT, hdwT, hdrT, hfitW, hdwW, hdrW, -, -, -, ht, hw, h1, h2, h3, -, -, -, r4, -, -, -,
      f4⟩ := h
    refine ⟨?_, hw, h1, h2, h3, r4, f4, hheld, hfit, fun r hr => ?_, hheldT, hfitT, fun r hr => ?_, hheldW, hfitW,
      fun r hr => ?_⟩
    · rw [← List.take_append_drop (s.rd.length - 3) s.rd, ht, hd]; rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact hdw _ (by rw [hw]; simp)
      · exact hdr
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact hdwT _ (by rw [hw]; simp)
      · exact hdrT
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact hdwW _ (by rw [hw]; simp)
      · exact hdrW
  post := by
    sig_implies_post [Spec.Ecdsa.P384.inst, Proof.Ecdsa.verifyContract,
      Proof.Ecdsa.verifySig, Spec.P384.curve, Spec.Ecdsa.scratchWords, X86_64.abi,
      X86_64.argRegs, p384vxc_combConsts, Abi.withConsts, verifyX86_64C, verifyX86_64, vf]
  pub s₁ s₂ _ _ h := by
    sig_pub [Spec.Ecdsa.P384.inst, Proof.Ecdsa.verifyContract, Proof.Ecdsa.verifySig,
      Spec.P384.curve, Spec.Ecdsa.scratchWords, X86_64.abi, X86_64.argRegs, p384vxc_combConsts,
      Abi.withConsts] at h
    obtain ⟨h0, hs, hsT, hsW, -, h1, h2, h3, h4⟩ := h
    exact ⟨h0, h1, h2, h3, h4, hs, hsT, hsW⟩
  sat := ⟨satStateC, sat_specC⟩

theorem sat_specC40 :
    (Proof.Ecdsa.verifyContract Spec.Ecdsa.P384.inst (X86_64.abi.withConsts p384vxc.combConsts) 40).pre satStateC := by
  sig_pre [Spec.Ecdsa.P384.inst, Proof.Ecdsa.verifyContract, Proof.Ecdsa.verifySig,
    Spec.P384.curve, Spec.Ecdsa.scratchWords, X86_64.abi, X86_64.argRegs, p384vxc_combConsts,
    Abi.withConsts, Abi.constRegions_cons, Abi.constRegions_nil, p384x8W_length, constsWords_length, p384cW_length,
    Abi.constsHeld, stackBelow]
  sig_and_intros
  all_goals try simp only [String.reduceEq, ↓reduceIte]
  all_goals first
    | exact Region.disjoint_of_sep (by decide)
    | (intro i hi; rw [← p384x8W_length] at hi; exact satMemC_held i hi)
    | (intro i hi; rw [← constsWords_length] at hi; exact satMemC_heldT i hi)
    | (intro i hi; rw [← p384cW_length] at hi; exact satMemC_heldW i hi)
    | rfl
    | decide

/-- The shared contract, but with `verifyX86_64C`'s postcondition: what the proofs of the inlined code give. -/
def verifyK₀C : Contract isa :=
  { pre := (Proof.Ecdsa.verifyContract Spec.Ecdsa.P384.inst (X86_64.abi.withConsts p384vxc.combConsts)).pre
    post := verifyX86_64C.post
    pub := (Proof.Ecdsa.verifyContract Spec.Ecdsa.P384.inst (X86_64.abi.withConsts p384vxc.combConsts)).pub }

/-- The contract with 40 bytes of stack, for the calls' return addresses (nested five deep in the comb). -/
theorem implies40C :
    verifyK₀C.Implies (Proof.Ecdsa.verifyContract Spec.Ecdsa.P384.inst (X86_64.abi.withConsts p384vxc.combConsts) 40) :=
  ⟨fun _ hs => VG.X86_64.Sig.pre_stack0_le hs, fun s s' hs hp => impliesC.post s s' (VG.X86_64.Sig.pre_stack0_le hs) hp,
    fun _ _ _ _ hp => hp, ⟨satStateC, sat_specC40⟩⟩

theorem verify_abi_of_wpC {code : Prog isa} {s : State} (hs : verifyX86_64C.pre s)
    (hw : WP isa code s fun t =>
      (∀ r ∈ Cfg.saved.map Prod.fst, t.gpr r = s.gpr r) ∧ verifyX86_64C.post s t)
    (hc : code.allInstrs (fun i => !Taint.clobbers i .rsp && !Taint.clobbers i .rbp && !loadsMxcsr i) = true)
    (hnc : code.noCalls = true) :
    ∃ t s', Exec isa code s t s' ∧ abiPreserved s s' ∧ verifyX86_64C.post s s' := by
  obtain ⟨t, s', he, hsv, hpost⟩ := hw
  rw [Code.allInstrs_eq, List.all_eq_true] at hc
  have hsp : ∀ i ∈ instrs code, Taint.clobbers i .rsp = false := fun i hi => by
    have := hc i hi
    simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at this
    exact this.1.1
  have hfp : ∀ i ∈ instrs code, Taint.clobbers i .rbp = false := fun i hi => by
    have := hc i hi
    simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at this
    exact this.1.2
  have hmx : code.allInstrs (fun i => !loadsMxcsr i) = true := by
    rw [Code.allInstrs_eq, List.all_eq_true]
    intro i hi
    have := hc i hi
    simp only [Bool.and_eq_true] at this
    exact this.2
  have F := (Exec.regions he hnc).2.2
  obtain ⟨-, hwr, -, -, -, hrs, -, -⟩ := hs
  refine ⟨t, s', he, abiPreserved_of_exec hmx he ⟨fun r hr => ?_, ?_⟩, hpost⟩
  · simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hsv _ (by decide)
    · exact Exec.gpr hfp he
    · exact Exec.gpr hsp he
    · exact hsv _ (by decide)
    · exact hsv _ (by decide)
    · exact hsv _ (by decide)
    · exact hsv _ (by decide)
  · rw [hwr] at F
    exact F.readW (r := ⟨s.gpr .rsp, 8⟩) (Region.contains_self _ _) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro r rfl
      exact hrs) (by decide)

/-! ## The verifier's configuration -/

/-- `p384vxc` is `p384vxi` but for its tables, which `CfgOk` does not mention. -/
theorem cfgOk_tabs {c : Cfg} (h : CfgOk c) (hc : c.comb = none) (g : Option CombData)
    (x : List (String × List (BitVec 64))) : CfgOk { c with gtab := g, xtabs := x } :=
  { h with comb := fun _ hd => (by rw [hc] at hd; cases hd), comb_am3 := fun _ hd => (by rw [hc] at hd; cases hd) }

theorem p384vxc_ok (hI : InvSounds) (hII : InvSoundsI) : CfgOk p384vxc :=
  have h : CfgOk p384vxi := cfgOk_invIfma (Proof.Ecdsa.Verify.X86_64.P384.p384vx_ok hI) ⟨Or.inl rfl,
    @hII _ _ (by
      show IsPrime Spec.P384.curve.p
      rw [show Spec.P384.curve.p =
        39402006196394479212279040100143613805079739270465446667948293404245721771496870329047266088258938001861606973112319
        by decide +kernel]
      exact Proof.P384.prime_39402006196394479212279040100143613805079739270465446667948293404245721771496870329047266088258938001861606973112319),
    @hII _ p384vxi.C.n_ne_zero Proof.P384.n_prime⟩
  cfgOk_tabs h rfl _ _

theorem pre_ofC {s : State} (h : verifyX86_64C.pre s) : VPre p384vxc s := by
  obtain ⟨h1, h2, h3, h4, h5, -, h7, held, fit, hdw, heldT, fitT, hdwT, heldW, fitW, hdwW⟩ := h
  refine ⟨by rw [h1, p384vxc_combConsts, show p384vxc.C.len = 48 from rfl]; simp only [Abi.constRegions_cons,
    Abi.constRegions_nil, List.cons_append, List.nil_append], (by rw [h2]; simp), h3, h4, h5, h7, ?_⟩
  rw [TblsHeld, p384vxc_combConsts, Abi.constRegions_cons, Abi.constRegions_cons, Abi.constRegions_cons,
    Abi.constRegions_nil]
  refine ⟨fun c hc => ?_, fun t ht => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact held
    · exact heldT
    · exact heldW
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · refine ⟨region_fits fit, fun r hr => hdw r ?_⟩
      rw [h2] at hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
      simp [hr]
    · refine ⟨region_fits fitT, fun r hr => hdwT r ?_⟩
      rw [h2] at hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
      simp [hr]
    · refine ⟨fitW, fun r hr => hdwW r ?_⟩
      rw [h2] at hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
      simp [hr]

/-- The comb's constants, from the precondition. -/
theorem consts_of {s₀ s : State} {g : Reg → BitVec 64} (hp : VPre p384vxc s₀)
    (h : Mid p384vxc s₀ (s₀.gpr .rcx) g s) : ConstsG (s₀.gpr .rcx) s := by
  have hm : (constsName, constsWords) ∈ p384vxc.combConsts := by
    rw [p384vxc_combConsts]; exact .tail _ (.head _)
  have hr : (⟨s₀.syms constsName, 8 * constsWords.length⟩ : Region) ∈
      Abi.constRegions (fun n => s₀.syms n) p384vxc.combConsts := by
    rw [p384vxc_combConsts, Abi.constRegions_cons, Abi.constRegions_cons]; exact .tail _ (.head _)
  obtain ⟨tm, -⟩ := tbl_of_held_mem hm hp.tbls (.of_mem hp.wr)
    (fun r hr => by rw [h.rd, hp.rd]; exact List.mem_append_right _ hr) h.unch
  obtain ⟨hf, hdj⟩ := hp.tbls.2 _ hr
  rw [← h.syms] at tm hf hdj hr
  exact ⟨⟨_, by rw [h.rd, hp.rd, ← h.syms]; exact List.mem_append_right _ hr, Region.contains_self _ _⟩, tm.val, hf,
    hdj _ hp.wr⟩

/-- `vg_p384_mul_base_ifma`'s table, from the precondition, wherever the scratch's bytes change. -/
theorem tbl_of {s₀ s : State} {g : Reg → BitVec 64} (hp : VPre p384vxc s₀)
    (h : Mid p384vxc s₀ (s₀.gpr .rcx) g s) :
    ∀ w : State, w.rd = s.rd → w.syms = s.syms → Unch (s₀.gpr .rcx) [(0, wide)] s.mem w.mem →
      TblMem w (w.syms "VG_P384_HCOMB64") p384x8W ∧ ∀ i < p384x8W.length, ∀ b < 8,
        wide ≤ ofs (s₀.gpr .rcx) (w.syms "VG_P384_HCOMB64" + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 b) := by
  intro w hrd hsy hu
  have hm : ("VG_P384_HCOMB64", p384x8W) ∈ p384vxc.combConsts := by
    rw [p384vxc_combConsts]; exact .head _
  have := tbl_of_held_mem hm hp.tbls (.of_mem hp.wr)
    (fun r hr => by rw [hrd, h.rd, hp.rd]; exact List.mem_append_right _ hr) (fun x hx => (hu x hx).trans (h.unch x hx))
  rw [hsy, h.syms]
  exact this

/-- The constants of `vg_p384_mul_base_ifma`'s comb, from the precondition, wherever the scratch's bytes change. -/
theorem ctabC_of {s₀ s : State} {g : Reg → BitVec 64} (hp : VPre p384vxc s₀)
    (h : Mid p384vxc s₀ (s₀.gpr .rcx) g s) :
    ∀ w : State, w.rd = s.rd → w.syms = s.syms → Unch (s₀.gpr .rcx) [(0, wide)] s.mem w.mem →
      CTab (s₀.gpr .rcx) (w.syms "VG_P384_COMB_IFMA") w := fun w hrd hsy hu =>
  ctab_of (c := p384vxc) (by rw [p384vxc_combConsts]; exact .tail _ (.tail _ (.head _))) (by decide) hp.tbls
    (.of_mem hp.wr) (fun r hr => by rw [hrd, h.rd, hp.rd]; exact List.mem_append_right _ hr)
    (fun x hx => (hu x hx).trans (h.unch x hx)) (hsy.trans h.syms)

/-! ## The points -/

variable (hL : Law Spec.P384.curve) (hI : InvSounds) (hII : InvSoundsI) (hO : PrimeOrder Spec.P384.curve)
    (hK : KilledByN Spec.P384.curve)

/-- The points' code with the comb of 512-bit products in the plane's doublings (`callComb6Z`). -/
abbrev points384CombZ : Prog isa := points384CombG Impl.Ecdh.X86_64.callComb6Z

theorem points_link : points384Comb.inlineAll = pointsC := by kernel_rfl

theorem pointsZ_link : points384CombZ.inlineAll = pointsCG mulQCZ := by kernel_rfl

/-- What the verifier needs of its points' code `core`: `R = [u]G + [v]Q` from the verifier's scalars. -/
def PtsOk (core : Prog isa) : Prop :=
  ∀ {s₀ s : State} {g : Reg → BitVec 64}, VPre p384vxc s₀ → Mid p384vxc s₀ (s₀.gpr .rcx) g s →
    ∀ {Q : Point p384vxc.C}, onCurve p384vxc.C Q = true →
    Rep p384vxc.C (tmv p384vxc.C p384vxc.n (s₀.gpr .rcx) s (p384vxc.sl Impl.Ecdh.X86_64.PX))
      (tmv p384vxc.C p384vxc.n (s₀.gpr .rcx) s (p384vxc.sl Impl.Ecdh.X86_64.PY))
      (tmv p384vxc.C p384vxc.n (s₀.gpr .rcx) s (p384vxc.sl ONEP)) Q →
    WP isa core.inlineAll.inline s (JointPointsPost p384vxc s₀ s g Q)

include hL hI hII hO hK in
/-- `R = [u]G + [v]Q` from the verifier's scalars. -/
theorem points384C_ok : PtsOk points384Comb := by
  intro _ _ _ hp h _ hQ hq
  have hcc := p384vxc_ok hI hII
  rw [Fe48.X86_64.P384.inline_inlineAll, points_link]
  exact pointsCG_ok (mulQC_pok (Ecdh.X86_64.P384.p384xi_ok hI hII) hL hO hK) hcc.toBaseCfgOk
    (p384xs_ok hI hII).toBaseCfgOk hL hcc.am3 h (consts_of hp h) (ctabC_of hp h) (tbl_of hp h) hQ hq

include hL hI hII hO hK in
/-- `points384C_ok` with 512-bit products in the plane's doublings. -/
theorem points384CZ_ok : PtsOk points384CombZ := by
  intro _ _ _ hp h _ hQ hq
  have hcc := p384vxc_ok hI hII
  rw [Fe48.X86_64.P384.inline_inlineAll, pointsZ_link]
  exact pointsCG_ok (mulQCZ_pok (Ecdh.X86_64.P384.p384xi_ok hI hII) hL hO hK) hcc.toBaseCfgOk
    (p384xs_ok hI hII).toBaseCfgOk hL hcc.am3 h (consts_of hp h) (ctabC_of hp h) (tbl_of hp h) hQ hq

/-- `points384Comb` without its displacements, as a literal of shared blocks (`materialize_shared`): what its
constant-time check analyses. -/
def pointsCombErased : Prog isa := Code.erase points384Comb.inlineAll

materialize_shared pointsCombErased

/-- `points384CombZ` without its displacements, as a literal of shared blocks. -/
def pointsCombZErased : Prog isa := Code.erase points384CombZ.inlineAll

materialize_shared pointsCombZErased

/-- What the verifier needs of its points' code's timing: it depends only on the scratch's address and the
tables'. -/
def PtsCT (core : Prog isa) : Prop :=
  ConstantTime isa (fun _ => True)
    (Taint.AgreeS [constsName, "VG_P384_HCOMB64", "VG_P384_COMB_IFMA"] (Taint.ofRegs [.rdi])) core.inlineAll

/-- The points' code is constant time from the scratch's address and the tables'. -/
theorem points_ct : PtsCT points384Comb :=
  VG.Taint.constantTime_mapBlocks (c' := pointsCombErased)
    (taintSym_eraseInv [constsName, "VG_P384_HCOMB64", "VG_P384_COMB_IFMA"])
    (Taint.ofRegs [.rdi]) rfl (fun _ _ _ _ h => h) rfl (by taint_decide)

theorem pointsZ_ct : PtsCT points384CombZ :=
  VG.Taint.constantTime_mapBlocks (c' := pointsCombZErased)
    (taintSym_eraseInv [constsName, "VG_P384_HCOMB64", "VG_P384_COMB_IFMA"])
    (Taint.ofRegs [.rdi]) rfl (fun _ _ _ _ h => h) rfl (by taint_decide)

/-- What the verification's timing may depend on: the pointers and the tables' addresses. -/
def PubC (a b : State) : Prop :=
  X86_64.Taint.Agree (Taint.ofRegs [.rdi, .rsi, .rdx, .rcx]) a b ∧
    a.syms "VG_P384_HCOMB64" = b.syms "VG_P384_HCOMB64" ∧ a.syms constsName = b.syms constsName ∧
    a.syms "VG_P384_COMB_IFMA" = b.syms "VG_P384_COMB_IFMA"

/-- Where the points' code leaves `rdi`: at the scratch. -/
theorem points_rdi {core : Prog isa} (hok : PtsOk core) (hL : Law Spec.P384.curve) (hI : InvSounds)
    (hII : InvSoundsI) {s₀ s s' : State} {g : Reg → BitVec 64} {tr : List Leak} (hp : VPre p384vxc s₀)
    (h : Mid p384vxc s₀ (s₀.gpr .rcx) g s) (e : Exec isa core.inlineAll s tr s') :
    s'.gpr .rdi = s₀.gpr .rcx := by
  have hc := (p384vxc_ok hI hII).toBaseCfgOk
  have one := (consts_tmv hc h.fixed).2.2
  let Q := peerPt p384vxc (s₀.mem (s₀.gpr .rdi) = 4) (keyX p384vxc s₀) (keyY p384vxc s₀)
  have hQ : onCurve p384vxc.C Q = true := peerPt_onCurve hc _ _ _
  have rep : Rep p384vxc.C (tmv p384vxc.C p384vxc.n (s₀.gpr .rcx) s (p384vxc.sl Impl.Ecdh.X86_64.PX))
      (tmv p384vxc.C p384vxc.n (s₀.gpr .rcx) s (p384vxc.sl Impl.Ecdh.X86_64.PY))
      (tmv p384vxc.C p384vxc.n (s₀.gpr .rcx) s (p384vxc.sl ONEP)) Q := by
    rw [one]
    exact peerPt_rep hL _ _ _ h.px h.py
  have w := @hok _ _ _ hp h Q hQ rep
  rw [Fe48.X86_64.P384.inline_inlineAll] at w
  obtain ⟨_, _, e', post⟩ := w
  obtain ⟨-, rfl⟩ := Exec.det e e'
  exact post.input.scr.rdi

/-- The points' code leaks only the scratch's address and the tables'. -/
theorem points_relCT {core : Prog isa} (hok : PtsOk core) (hct : PtsCT core) (hL : Law Spec.P384.curve)
    (hI : InvSounds) (hII : InvSoundsI) {s₀ t₀ : State} (ps : VPre p384vxc s₀) (pt : VPre p384vxc t₀)
    (pub : PubC s₀ t₀) :
    RelCT isa (fun s t => (∃ g, Mid p384vxc s₀ (s₀.gpr .rcx) g s) ∧ (∃ h, Mid p384vxc t₀ (t₀.gpr .rcx) h t))
      core.inlineAll.inline (fun s t => X86_64.Taint.Agree (Taint.ofRegs [.rdi]) s t) := by
  rw [Fe48.X86_64.P384.inline_inlineAll]
  intro s t ls lt s' t' ⟨⟨g, hs⟩, ⟨h, ht⟩⟩ es et
  have base : s₀.gpr .rcx = t₀.gpr .rcx := pub.1.rf.1 .rcx (by decide)
  refine ⟨hct _ _ _ _ _ _ trivial trivial ⟨Taint.agree_ofRegs fun r hr => ?_, fun n hn => ?_⟩ es et,
    Taint.agree_ofRegs fun r hr => ?_⟩
  · rw [List.mem_singleton] at hr; subst hr
    rw [hs.scr.rdi, ht.scr.rdi, base]
  · rw [hs.syms, ht.syms]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl
    · exact pub.2.2.1
    · exact pub.2.1
    · exact pub.2.2.2
  · rw [List.mem_singleton] at hr; subst hr
    rw [points_rdi hok hL hI hII ps hs es, points_rdi hok hL hI hII pt ht et, base]

/-! ## The verifier -/

/-- `jointPrefix p384vxc` without its displacements, as a literal of shared blocks. -/
def jointPrefixCombErased : Prog isa := Code.erase (jointPrefix p384vxc true)

materialize_shared jointPrefixCombErased

/-- The verifier's steps before its points are constant time. -/
theorem joint_comb_before_ct : ConstantTime isa (fun _ => True)
    (X86_64.Taint.Agree (Taint.ofRegs [.rdi, .rsi, .rdx, .rcx])) (jointPrefix p384vxc true) :=
  VG.Taint.constantTime_mapBlocks (c' := jointPrefixCombErased) taint_eraseInv (Taint.ofRegs [.rdi, .rsi, .rdx, .rcx])
    rfl (fun _ _ _ _ h => h) rfl (by taint_decide)

/-- `jointVerifyWith_ct_of_points` for any relation `Pub` between runs under which the pointers agree. -/
theorem jointVerifyWith_ct_of_pointsR {c : Cfg} {pts : Prog isa} {flat : Bool} {Pub : State → State → Prop}
    (hR : ∀ {a b}, Pub a b → X86_64.Taint.Agree (Taint.ofRegs [.rdi, .rsi, .rdx, .rcx]) a b) (hc : BaseCfgOk c)
    (before : ConstantTime isa (fun _ => True)
      (X86_64.Taint.Agree (Taint.ofRegs [.rdi, .rsi, .rdx, .rcx])) (jointPrefix c flat))
    (points : ∀ {s₀ t₀ : State}, VPre c s₀ → VPre c t₀ → Pub s₀ t₀ →
      RelCT isa (fun s t => (∃ g, Mid c s₀ (s₀.gpr .rcx) g s) ∧ (∃ h, Mid c t₀ (t₀.gpr .rcx) h t))
        pts.inline (fun s t => X86_64.Taint.Agree (Taint.ofRegs [.rdi]) s t))
    (after : ScratchCT (Impl.Ecdsa.Verify.X86_64.Cfg.jointTail c).inline)
    (hci : CheckInl c flat := by first | rfl | decide | (cases ‹Bool› <;> decide)) :
    ConstantTime isa (VPre c) Pub (Impl.Ecdsa.Verify.X86_64.Cfg.jointVerifyU c pts flat).inline := by
  intro s₀ t₀ ls lt s' t' ps pt pub es et
  obtain ⟨a, b, lp, lc, lf, ep, ec, ef, he⟩ := jointVerify_cut es
  obtain ⟨a', b', lp', lc', lf', ep', ec', ef', he'⟩ := jointVerify_cut et
  have hp := before _ _ _ _ _ _ trivial trivial (hR pub) ep ep'
  obtain ⟨_, _, wp, pm⟩ := jointPrefix_ok hc ps hci
  obtain ⟨_, _, wp', pm'⟩ := jointPrefix_ok hc pt hci
  obtain ⟨_, rfl⟩ := Exec.det ep wp
  obtain ⟨_, rfl⟩ := Exec.det ep' wp'
  obtain ⟨hct, hpub⟩ := points ps pt pub _ _ _ _ _ _ ⟨pm, pm'⟩ ec ec'
  have hf := after _ _ _ _ _ _ trivial trivial hpub ef ef'
  rw [he, he', hp, hct, hf]

/-- The verifier on the points' code `core` is constant time between runs from the same pointers and tables. -/
theorem jointVerify_comb_public_ct {core : Prog isa} (hok : PtsOk core) (hct : PtsCT core)
    (hL : Law Spec.P384.curve) (hI : InvSounds) (hII : InvSoundsI) :
    ConstantTime isa (VPre p384vxc) PubC
      (Impl.Ecdsa.Verify.X86_64.Cfg.jointVerifyU p384vxc core.inlineAll true).inline :=
  jointVerifyWith_ct_of_pointsR (fun h => h.1) (p384vxc_ok hI hII).toBaseCfgOk joint_comb_before_ct
    (fun ps pt pub => points_relCT hok hct hL hI hII ps pt pub)
    (by exact Proof.Ecdsa.Verify.X86_64.P384.joint_adx_after_ct)

/-- The verifier on the points' code `core` meets the verifier's functional specification. -/
theorem jointVerify_comb_ok {core : Prog isa} (hok : PtsOk core) (hL : Law Spec.P384.curve) (hI : InvSounds)
    (hII : InvSoundsI) {s : State} (hp : VPre p384vxc s) :
    WP isa (Impl.Ecdsa.Verify.X86_64.Cfg.jointVerifyU p384vxc core.inlineAll true).inline s fun t =>
      (∀ r ∈ Cfg.saved.map Prod.fst, t.gpr r = s.gpr r) ∧ VPost p384vxc s t :=
  jointVerifyWith_ok (p384vxc_ok hI hII).toBaseCfgOk hL rfl (by decide +kernel) (by decide +kernel) hp
    (fun hM _ hQ hRep => @hok _ _ _ hp hM _ hQ hRep) true

theorem jointVerify_comb_ct {core : Prog isa} (hok : PtsOk core) (hct : PtsCT core) (hL : Law Spec.P384.curve)
    (hI : InvSounds) (hII : InvSoundsI) :
    ConstantTime isa
      (Proof.Ecdsa.verifyContract Spec.Ecdsa.P384.inst (X86_64.abi.withConsts p384vxc.combConsts)).pre
      (Proof.Ecdsa.verifyContract Spec.Ecdsa.P384.inst (X86_64.abi.withConsts p384vxc.combConsts)).pub
      (Impl.Ecdsa.Verify.X86_64.Cfg.jointVerifyU p384vxc core.inlineAll true).inline := by
  intro s₁ s₂ t₁ t₂ s₁' s₂' pre₁ pre₂ pub e₁ e₂
  obtain ⟨-, h1, h2, h3, h4, hs, hsT, hsW⟩ := impliesC.pub _ _ pre₁ pre₂ pub
  refine jointVerify_comb_public_ct hok hct hL hI hII _ _ _ _ _ _ (pre_ofC (impliesC.pre _ pre₁))
    (pre_ofC (impliesC.pre _ pre₂)) ⟨Taint.agree_ofRegs fun r hr => ?_, hs, hsT, hsW⟩ e₁ e₂
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact h1
  · exact h2
  · exact h3
  · exact h4

end VG.Proof.Ecdsa.Verify.X86_64.P384.Comb
