module

public import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.P521.CombPoints
public import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.P521.JointCT
public import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.P521.JointVerified
public import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.P521.JointChecks
public import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.JointMain
public import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.JointTiming
public import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.JointIfma
public import VerifiedGarbage.Proof.Ecdsa.Verify.Contract
public import VerifiedGarbage.Proof.Ecdh.X86_64.P521.ContractC
public import VerifiedGarbage.Proof.Ecdsa.X86_64.P521.Verified
public import VerifiedGarbage.Proof.Framework.ConstMem
public import VerifiedGarbage.Proof.Framework.Contract
public import VerifiedGarbage.Proof.Framework.X86_64.TaintErase
public import VerifiedGarbage.Proof.Framework.X86_64.TaintSym
public import VerifiedGarbage.Proof.Framework.X86_64.CallInlineN
public import VerifiedGarbage.Proof.Weierstrass.PrimeOrder
public import VerifiedGarbage.Spec.Ecdsa.P521
public import VerifiedGarbage.Spec.Ecdsa.Verify.Generic
public import VerifiedGarbage.TCB.X86_64.Target
import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.Hash
import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.PubVerify
import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.Main
import VerifiedGarbage.Proof.Ecdsa.X86_64.CombLays
import VerifiedGarbage.Proof.Ecdh.X86_64.Main
import VerifiedGarbage.Proof.Ecdh.X86_64.P521.VerifiedIfma
import VerifiedGarbage.Proof.Ecdsa.X86_64.P521.VerifiedAdx
import VerifiedGarbage.Proof.P521.X86_64.JointLayout
import VerifiedGarbage.Proof.Framework.LitShare
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.X86_64.Lit
import VerifiedGarbage.Proof.Framework.Taint
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Bignum.PackedRead
import VerifiedGarbage.Proof.Ecdsa.X86_64.P521.VerifiedIfma
import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.CombSteps
meta import VerifiedGarbage.Proof.Ecdsa.Verify.Contract
meta import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.P521.CombPoints
meta import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.P521.JointCT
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
# ECDSA verification over P-521 on x86-64 with AVX512_IFMA: the points by ECDH's comb

`jointVerifyP521Ifma` computes `[v]Q` with ECDH's six-base comb (`vg_p521_comb6_ifma`) and `[u]G` with
`vg_p521_mul_base_pub_ifma`, which reads `vg_p521_mul_base_ifma`'s table by `u`, a public value, so it reads both
tables of constants (`VG_P521_HCOMB6`, `VG_P521_ECDH_IFMA`): its contract has both (`specC`), and the pointers and the
tables' addresses are public in it, as are the key, the digest and the signature.
As for the other P-521 verifiers, the proofs run from the contract's state widened by the first 8 KiB of its
working space (`widen`, `verifyX86_64C`). The points' code meets `JointPointsPost` (`pointsC_ok`), and its timing
depends only on the scratch's address, the tables' and `u` (`points_relCT`).
-/

@[expose] public section

namespace VG.Proof.Ecdsa.Verify.X86_64.P521.Comb

open VG VG.X86_64 Spec.Weierstrass Spec.Ecdsa
open VG.Impl.Ecdsa.X86_64
open VG.Impl.Ecdsa.Verify.X86_64 (p521vxc p521vxi points521Comb comb521Pre comb521Mid U)
open VG.Proof.Ecdh.X86_64.P521 (mulQC)
open VG.Proof.Mont VG.Proof.Ecdsa.X86_64 VG.Proof.Weierstrass VG.Proof.Weierstrass.X86_64 VG.Proof.Ecdh.X86_64
open VG.Proof.Ecdsa.Verify.X86_64
open VG.Proof.Ecdsa.Verify.X86_64.P521 (widen verifyX86_64 vf sub8 p521vx_ok)
open VG.Proof.Ecdsa.X86_64.P521 (p521sW p521sW_length)
open VG.Proof.Ecdh.X86_64.P521 (ConstsG constsWords_length)
open VG.Impl.Fe48.X86_64.P521C6 (constsName constsWords)

/-! ## The contract -/

theorem p521vxc_combConsts :
    p521vxc.combConsts = [("VG_P521_HCOMB6", p521sW), (constsName, constsWords)] :=
  rfl

/-- `vg_ecdsa_p521_verify_ifma`'s contract with `st` bytes of stack. -/
abbrev specC (st : Nat) : Contract isa :=
  Proof.Ecdsa.verifyContract Spec.Ecdsa.P521.inst (X86_64.abi.withConsts p521vxc.combConsts) st
    Spec.Ecdsa.P521.wideScratchWords

/-- Both tables at their statics, held, not wrapping around, and apart from the regions `wr`. -/
def TblHeldC (s : State) (wr : List Region) : Prop :=
  (∀ i < p521sW.length, s.mem.readW (s.syms "VG_P521_HCOMB6" + BitVec.ofNat 64 (8 * i)) 64 = p521sW.getD i 0) ∧
  (s.syms "VG_P521_HCOMB6").toNat + 8 * p521sW.length ≤ 2 ^ 64 ∧
  (∀ r ∈ wr, Region.Disjoint ⟨s.syms "VG_P521_HCOMB6", 8 * p521sW.length⟩ r) ∧
  (∀ i < constsWords.length, s.mem.readW (s.syms constsName + BitVec.ofNat 64 (8 * i)) 64 = constsWords.getD i 0) ∧
  (s.syms constsName).toNat + 8 * constsWords.length ≤ 2 ^ 64 ∧
  ∀ r ∈ wr, Region.Disjoint ⟨s.syms constsName, 8 * constsWords.length⟩ r

/-- The facts of a widened state (`widen`) of the contract's: the working space of 16 KiB, its first 8 KiB as a
region of its own, and both tables. -/
def verifyX86_64C : Contract X86_64.isa where
  pre s :=
    let pk : Region := ⟨s.gpr .rdi, 133⟩
    let digest : Region := ⟨s.gpr .rsi, 66⟩
    let sig : Region := ⟨s.gpr .rdx, 132⟩
    let scratch : Region := ⟨s.gpr .rcx, 16384⟩
    let ret : Region := ⟨s.gpr .rsp, 8⟩
    s.rd = [pk, digest, sig, ⟨s.syms "VG_P521_HCOMB6", 8 * p521sW.length⟩,
      ⟨s.syms constsName, 8 * constsWords.length⟩] ∧
      s.wr = [⟨s.gpr .rcx, 8192⟩, scratch] ∧
      pk.Disjoint scratch ∧ digest.Disjoint scratch ∧ sig.Disjoint scratch ∧ ret.Disjoint scratch ∧
      (s.gpr .rcx).toNat + 16384 ≤ 2 ^ 64 ∧ TblHeldC s [scratch, ret]
  post := verifyX86_64.post
  pub s₁ s₂ := (specC 0).pub s₁ s₂

/-- The memory of the contract's witness: `vg_p521_mul_base_ifma`'s table at `0x100000`, the comb's constants at
`0x200000`. -/
@[irreducible] def satMemC : Mem := constMem2 0x100000 p521sW 0x200000 constsWords

theorem satMemC_held : ∀ i < p521sW.length,
    satMemC.readW (0x100000 + BitVec.ofNat 64 (8 * i)) 64 = p521sW.getD i 0 := by
  unfold satMemC
  exact constMem2_held₁ _ _ _ _ (by rw [p521sW_length]; decide) (by rw [constsWords_length]; decide)

theorem satMemC_heldT : ∀ i < constsWords.length,
    satMemC.readW (0x200000 + BitVec.ofNat 64 (8 * i)) 64 = constsWords.getD i 0 := by
  unfold satMemC
  exact constMem2_held₂ _ _ _ _ (by rw [constsWords_length]; decide)

/-- A state satisfying the contract's precondition. -/
def satStateC : State where
  gpr r := match r with
    | .rdi => 0x1000 | .rsi => 0x2000 | .rdx => 0x3000 | .rcx => 0x8000
    | .rsp => 0x20000 | _ => 0
  cf := none
  zf := none
  sf := none
  of := none
  mem := satMemC
  rd := [⟨0x1000, 133⟩, ⟨0x2000, 66⟩, ⟨0x3000, 132⟩, ⟨0x100000, 202752⟩, ⟨0x200000, 3200⟩]
  wr := [⟨0x8000, 16384⟩]
  syms n := if n = "VG_P521_ECDH_IFMA" then 0x200000 else 0x100000

theorem sat_specC32 : (specC 32).pre satStateC := by
  sig_pre [Spec.Ecdsa.P521.inst, Proof.Ecdsa.verifyContract, Proof.Ecdsa.verifySig,
    Spec.P521.curve, Spec.Ecdsa.P521.wideScratchWords, X86_64.abi, X86_64.argRegs, p521vxc_combConsts,
    Abi.withConsts, Abi.constRegions_cons, Abi.constRegions_nil, p521sW_length, constsWords_length,
    Abi.constsHeld, stackBelow, constsName]
  sig_and_intros
  all_goals try simp only [String.reduceEq, ↓reduceIte]
  all_goals first
    | exact Region.disjoint_of_sep (by decide)
    | (intro i hi; rw [← p521sW_length] at hi; exact satMemC_held i hi)
    | (intro i hi; rw [← constsWords_length] at hi; exact satMemC_heldT i hi)
    | rfl
    | decide

/-- The facts of the widened state, from the contract's. -/
theorem pre_widenC {s : State} (h : (specC 0).pre s) : verifyX86_64C.pre (widen s) := by
  sig_pre [Spec.Ecdsa.P521.inst, Proof.Ecdsa.verifyContract, Proof.Ecdsa.verifySig,
    Spec.P521.curve, Spec.Ecdsa.P521.wideScratchWords, X86_64.abi, X86_64.argRegs, p521vxc_combConsts,
    Abi.withConsts, Abi.constRegions, Abi.constsHeld, stackBelow] at h
  obtain ⟨hd, hheld, hheldT, hfit, hdw, hdr, hfitT, hdwT, hdrT, -, -, ht, hw, h1, h2, h3, -, -, -, r4, -, -, -,
    f4⟩ := h
  simp only [verifyX86_64C, widen, State.withRegions_gpr, State.withRegions_mem, State.withRegions_rd,
    State.withRegions_wr, TblHeldC]
  refine ⟨?_, by rw [hw], h1, h2, h3, r4, f4, hheld, hfit, fun r hr => ?_, hheldT, hfitT, fun r hr => ?_⟩
  · rw [← List.take_append_drop (s.rd.length - 2) s.rd, ht, hd]; rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact hdw _ (by rw [hw]; simp)
    · exact hdr
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact hdwT _ (by rw [hw]; simp)
    · exact hdrT

/-- `verifyX86_64C`'s postcondition gives the contract's. -/
theorem post_specC : ∀ s s', (specC 0).pre s → verifyX86_64C.post s s' → (specC 0).post s s' := by
  sig_implies_post [Spec.Ecdsa.P521.inst, Proof.Ecdsa.verifyContract,
    Proof.Ecdsa.verifySig, Spec.P521.curve, Spec.Ecdsa.P521.wideScratchWords, X86_64.abi,
    X86_64.argRegs, p521vxc_combConsts, Abi.withConsts, verifyX86_64C, verifyX86_64, vf]

/-- The contract's states, widened, with `verifyX86_64C`'s postcondition. -/
def wideKC (st : Nat) : Contract isa :=
  { pre := fun s => ∃ s₀, (specC st).pre s₀ ∧ s = widen s₀
    post := verifyX86_64C.post
    pub := verifyX86_64C.pub }

theorem wr_specC {s : State} (h : (specC 0).pre s) : s.wr = [⟨s.gpr .rcx, 16384⟩] :=
  (List.cons.inj (pre_widenC h).2.1).2

theorem wide_impliesC {st : Nat} (h0 : ∀ s, (specC st).pre s → (specC 0).pre s)
    (hsat : ∃ s, (specC st).pre s) : verifyX86_64C.Implies (wideKC st) where
  pre s hs := by
    obtain ⟨s₀, h, rfl⟩ := hs
    exact pre_widenC (h0 _ h)
  post _ _ _ h := h
  pub _ _ _ _ h := h
  sat := by
    obtain ⟨s, hs⟩ := hsat
    exact ⟨widen s, s, hs, rfl⟩

theorem wide_clearC {st : Nat} (h0 : ∀ s, (specC st).pre s → (specC 0).pre s) {H : State → Region}
    (hcl : ∀ s, (specC st).pre s → Clear (H s) s) (hH : ∀ s, H (widen s) = H s) :
    ∀ s, (wideKC st).pre s → Clear (H s) s := by
  intro s hs
  obtain ⟨s₀, h, rfl⟩ := hs
  rw [hH]
  exact P521.clear_widen (by rw [wr_specC (h0 _ h)]; simp) (hcl _ h)

/-- A proof from the widened states moves to the contract's states (`RegionModel.verified_narrowTo`). -/
theorem verified_narrowC {c : Prog isa} {st : Nat} (h0 : ∀ s, (specC st).pre s → (specC 0).pre s)
    (hsat : ∃ s, (specC st).pre s) (h : Verified X86_64.target c (wideKC st)) :
    Verified X86_64.target c (specC st) :=
  regionModel.verified_narrowTo (T := X86_64.target) (fun _ _ _ _ h => h) h (fun s => s.rd)
    (fun s => ⟨s.gpr .rcx, 8192⟩ :: s.wr) (fun s hs => ⟨s, hs, rfl⟩)
    (fun s hs => P521.covers_widen (by rw [wr_specC (h0 _ hs)]; simp))
    (fun s hs => P521.covers_widen (rd := []) (b := s.gpr .rcx) (ws := s.wr) (by rw [wr_specC (h0 _ hs)]; simp))
    (fun s s' hs hp => post_specC s s' (h0 _ hs) hp) (fun _ _ _ _ hp => hp) hsat

theorem rsp_of_pubC {a b : State} (h : verifyX86_64C.pub a b) : a.gpr .rsp = b.gpr .rsp := by
  sig_pub [verifyX86_64C, Spec.Ecdsa.P521.inst, Proof.Ecdsa.verifyContract, Proof.Ecdsa.verifySig,
    Spec.P521.curve, Spec.Ecdsa.P521.wideScratchWords, X86_64.abi, X86_64.argRegs, p521vxc_combConsts,
    Abi.withConsts] at h
  exact h.1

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
      rintro r (rfl | rfl)
      · exact hrs.sub_right (sub8 _)
      · exact hrs) (by decide)

/-! ## The verifier's configuration -/

/-- `p521vxi` is `p521vx` but for `invIfma`, whose facts are `p521xi`'s. -/
theorem p521vxi_ok (hI : InvSounds) (hII : InvSoundsI) : CfgOk p521vxi :=
  cfgOk_invIfma (p521vx_ok hI) ((Ecdh.X86_64.P521.p521xi_ok hI hII).invI rfl)

/-- A configuration with other tables, which `CfgOk` does not mention. -/
theorem cfgOk_tabs {c : Cfg} (h : CfgOk c) (hc : c.comb = none) (g : Option CombData)
    (x : List (String × List (BitVec 64))) : CfgOk { c with gtab := g, xtabs := x } :=
  { h with comb := fun _ hd => (by rw [hc] at hd; cases hd), comb_am3 := fun _ hd => (by rw [hc] at hd; cases hd) }

/-- `p521vxc` is `p521vxi` but for its tables. -/
theorem p521vxc_ok (hI : InvSounds) (hII : InvSoundsI) : CfgOk p521vxc :=
  cfgOk_tabs (p521vxi_ok hI hII) rfl _ _

theorem pre_ofC {s : State} (h : verifyX86_64C.pre s) : VPre p521vxc s := by
  obtain ⟨h1, h2, h3, h4, h5, -, h7, held, fit, hdw, heldT, fitT, hdwT⟩ := h
  refine ⟨by rw [h1, p521vxc_combConsts, show p521vxc.C.len = 66 from rfl]; simp only [Abi.constRegions_cons,
    Abi.constRegions_nil, List.cons_append, List.nil_append], (by rw [h2]; simp),
    h3.sub_right (sub8 _), h4.sub_right (sub8 _), h5.sub_right (sub8 _), by unfold wide; omega_using [h7], ?_⟩
  rw [TblsHeld, p521vxc_combConsts, Abi.constRegions_cons, Abi.constRegions_cons, Abi.constRegions_nil]
  refine ⟨fun c hc => ?_, fun t ht => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact held
    · exact heldT
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · refine ⟨region_fits fit, fun r hr => ?_⟩
      rw [h2] at hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact (hdw _ (by simp)).sub_right (sub8 _)
      · exact hdw _ (by simp)
    · refine ⟨region_fits fitT, fun r hr => ?_⟩
      rw [h2] at hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact (hdwT _ (by simp)).sub_right (sub8 _)
      · exact hdwT _ (by simp)

theorem wr16C {s : State} (h : verifyX86_64C.pre s) : (⟨s.gpr .rcx, 16384⟩ : Region) ∈ s.wr := by
  rw [h.2.1]; simp

theorem fit16C {s : State} (h : verifyX86_64C.pre s) : (s.gpr .rcx).toNat + 16384 ≤ 2 ^ 64 :=
  h.2.2.2.2.2.2.1

/-- `tbl_of_held_mem` with a working space of `N ≥ size` bytes. -/
theorem tbl_of_held_memN {c : Cfg} {N : Nat} {sym : String} {ws : List (BitVec 64)}
    (hm : (sym, ws) ∈ c.combConsts) {s₀ s : State} {base : Addr}
    (ht : TblsHeld c s₀ s₀.wr) (hsc : (⟨base, N⟩ : Region) ∈ s₀.wr)
    (hrd : ∀ r ∈ Abi.constRegions (fun n => s₀.syms n) c.combConsts, r ∈ s.rd)
    (hu : Unch base [(0, N)] s₀.mem s.mem) :
    TblMem s (s₀.syms sym) ws ∧ (∀ i < ws.length, ∀ b < 8,
      N ≤ ofs base (s₀.syms sym + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 b)) ∧
      Region.Disjoint ⟨s₀.syms sym, 8 * ws.length⟩ ⟨base, N⟩ := by
  obtain ⟨held, fit⟩ := ht
  have hr : (⟨s₀.syms sym, 8 * ws.length⟩ : Region) ∈ Abi.constRegions (fun n => s₀.syms n) c.combConsts := by
    unfold Abi.constRegions
    exact List.mem_map.mpr ⟨_, hm, rfl⟩
  obtain ⟨hf, hdj⟩ := fit _ hr
  have hsc' : Region.Disjoint ⟨s₀.syms sym, 8 * ws.length⟩ ⟨base, N⟩ := hdj _ hsc
  dsimp only at hf
  have hout : ∀ i < ws.length, ∀ b < 8,
      N ≤ ofs base (s₀.syms sym + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 b) :=
    fun i hi b hb => by
      have hc : (⟨s₀.syms sym, 8 * ws.length⟩ : Region).Contains
          (s₀.syms sym + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 b) 1 := by
        rw [Offset.add_add]; exact Offset.contains_base _ (by omega_using [hi, hb]) (by omega_using [hf, hi, hb])
      have := hsc' _ hc
      simp only [Region.Contains] at this
      unfold ofs; omega_using [this]
  refine ⟨⟨⟨⟨s₀.syms sym, 8 * ws.length⟩,
    List.mem_append_left _ (hrd _ hr),
    by simp [Region.Contains]⟩, fun i hi => ?_⟩, hout, hsc'⟩
  rw [← held _ hm i hi]
  refine Mem.readW_congr fun b hb => (hu _ fun w hw => ?_)
  rw [List.mem_singleton.mp hw]
  exact Or.inr (by have := hout i hi b (by omega_using [hb]); dsimp only; omega_using [this])

/-- The comb's constants, from the precondition. -/
theorem consts_of {s₀ s : State} {g : Reg → BitVec 64} (hp : VPre p521vxc s₀) (hW : (⟨s₀.gpr .rcx, 16384⟩ : Region) ∈ s₀.wr)
    (h : Mid p521vxc s₀ (s₀.gpr .rcx) g s) : ConstsG (s₀.gpr .rcx) s := by
  have hm : (constsName, constsWords) ∈ p521vxc.combConsts := by
    rw [p521vxc_combConsts]; exact .tail _ (.head _)
  have hr : (⟨s₀.syms constsName, 8 * constsWords.length⟩ : Region) ∈
      Abi.constRegions (fun n => s₀.syms n) p521vxc.combConsts := by
    rw [p521vxc_combConsts, Abi.constRegions_cons, Abi.constRegions_cons]; exact .tail _ (.head _)
  obtain ⟨tm, -, hdj⟩ := tbl_of_held_memN (N := 16384) hm hp.tbls hW
    (fun r hr => by rw [h.rd, hp.rd]; exact List.mem_append_right _ hr) (h.unch.cover (by decide))
  obtain ⟨hf, -⟩ := hp.tbls.2 _ hr
  rw [← h.syms] at tm hf hdj hr
  exact ⟨⟨_, by rw [h.rd, hp.rd, ← h.syms]; exact List.mem_append_right _ hr, Region.contains_self _ _⟩, tm.val, hf, hdj⟩

theorem xs_combWords : p521xs.combWords p521h.d = p521sW := by
  unfold p521sW Cfg.combWords Cfg.R
  rw [show p521xs.C = p521s.C from rfl, show p521xs.n = p521s.n from rfl, show p521xs.colsH = p521s.colsH from rfl]

/-- `vg_p521_mul_base_ifma`'s table, from the precondition, wherever the 16 KiB working space's bytes change. -/
theorem tbl_of {s₀ s : State} {g : Reg → BitVec 64} (hp : VPre p521vxc s₀) (hW : (⟨s₀.gpr .rcx, 16384⟩ : Region) ∈ s₀.wr)
    (h : Mid p521vxc s₀ (s₀.gpr .rcx) g s) :
    ∀ w : State, w.rd = s.rd → w.syms = s.syms → Unch (s₀.gpr .rcx) [(0, 16384)] s.mem w.mem →
      TblMem w (w.syms "VG_P521_HCOMB6") (p521xs.combWords p521h.d) ∧
        ∀ i < (p521xs.combWords p521h.d).length, ∀ b < 8,
        wide ≤ ofs (s₀.gpr .rcx) (w.syms "VG_P521_HCOMB6" + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 b) := by
  intro w hrd hsy hu
  have hm : ("VG_P521_HCOMB6", p521xs.combWords p521h.d) ∈ p521vxc.combConsts := by
    rw [xs_combWords, p521vxc_combConsts]; exact .head _
  obtain ⟨tm, ho, -⟩ := tbl_of_held_memN (N := 16384) hm hp.tbls hW
    (fun r hr => by rw [hrd, h.rd, hp.rd]; exact List.mem_append_right _ hr)
    (fun x hx => (hu x hx).trans (h.unch.cover (by decide) x hx))
  rw [hsy, h.syms]
  exact ⟨tm, fun i hi b hb => Nat.le_trans (by decide) (ho i hi b hb)⟩

/-! ## The points -/

/-- Code inlined at every depth has no calls left: inlining it again changes nothing. -/
private theorem inline_inlineAll {I C : Type} : ∀ c : Code I C, c.inlineAll.inline = c.inlineAll
  | .block _ => rfl
  | .seq a b => by simp only [Code.inlineAll, Code.inline, inline_inlineAll a, inline_inlineAll b]
  | .ite _ t e => by simp only [Code.inlineAll, Code.inline, inline_inlineAll t, inline_inlineAll e]
  | .loop b _ => by simp only [Code.inlineAll, Code.inline, inline_inlineAll b]
  | .call _ b => inline_inlineAll b
  | .frame _ b _ => by simp only [Code.inlineAll, Code.inline, inline_inlineAll b]
  | .icall i n b nx => by
    cases nx with
    | block l => cases l with
      | nil => exact inline_inlineAll b
      | cons _ _ => rfl
    | _ => rfl


variable (hL : Law Spec.P521.curve) (hI : InvSounds) (hII : InvSoundsI) (hO : PrimeOrder Spec.P521.curve)
    (hK : KilledByN Spec.P521.curve)

theorem points_link : points521Comb.inlineAll = pointsC := by kernel_rfl

include hL hI hII hO hK in
/-- `R = [u]G + [v]Q` from the verifier's scalars. -/
theorem points521C_ok {s₀ s : State} {g : Reg → BitVec 64} (hp : VPre p521vxc s₀)
    (hW : (⟨s₀.gpr .rcx, 16384⟩ : Region) ∈ s₀.wr) (hf : (s₀.gpr .rcx).toNat + 16384 ≤ 2 ^ 64)
    (h : Mid p521vxc s₀ (s₀.gpr .rcx) g s) {Q : Point p521vxc.C} (hQ : onCurve p521vxc.C Q = true)
    (hq : Rep p521vxc.C (tmv p521vxc.C p521vxc.n (s₀.gpr .rcx) s (p521vxc.sl Impl.Ecdh.X86_64.PX))
      (tmv p521vxc.C p521vxc.n (s₀.gpr .rcx) s (p521vxc.sl Impl.Ecdh.X86_64.PY))
      (tmv p521vxc.C p521vxc.n (s₀.gpr .rcx) s (p521vxc.sl ONEP)) Q) :
    WP isa points521Comb.inlineAll.inline s (JointPointsPost p521vxc s₀ s g Q) := by
  have hcc := p521vxc_ok hI hII
  rw [inline_inlineAll, points_link]
  exact pointsC_ok hI hII hcc.toBaseCfgOk hL hO hK hcc.am3 h ⟨h.scr.rdi, by rw [h.wr]; exact .of_mem hW, hf⟩
    (consts_of hp hW h) (tbl_of hp hW h) hQ hq

/-! ### Timing

The points' code runs in three parts: the comb for `[v]Q` with its setup and the copies after it (`pointsX`),
`vg_p521_mul_base_pub_ifma` for `[u]G` (`pointsMb`), and the sum (`pointsRest`). The first and last are constant
time from the scratch's address and the tables'. The base-point multiplication reads the table at addresses that
depend on `u`, which is public: both runs hold the same `u` at `2296` (`Mid.u`, from the same digest and `s`), so
its check starts from that slot, on states narrowed to the first 8 KiB of the working space (`trace_narrow`), where
the slot's region is the only writable one. -/

/-- The setup, the comb for `[v]Q` and the copies after it. -/
def pointsX : Prog isa :=
  .seq (.seq (.block comb521Pre) mulQC.inline) (.block comb521Mid)

/-- The base-point multiplication of `[u]G`. -/
def pointsMb : Prog isa := mulBasePubP521Ifma.inline

/-- What follows the base-point multiplication: the sum and the result's copies. -/
def pointsRest : Prog isa :=
  match pointsC with
  | .seq _ (.seq _ (.seq _ (.seq _ r))) => r
  | c => c

theorem pointsC_split : pointsC = .seq (.block comb521Pre) (.seq mulQC.inline (.seq (.block comb521Mid)
    (.seq pointsMb pointsRest))) := rfl

materialize_code pointsMb

/-- `pointsX` without its displacements, as a literal of shared blocks. -/
def pointsXErased : Prog isa := Code.erase pointsX

materialize_shared pointsXErased

/-- `pointsRest` without its displacements, as a literal of shared blocks. -/
def pointsRestErased : Prog isa := Code.erase pointsRest

materialize_shared pointsRestErased

/-- The tables whose addresses the points' timing may depend on. -/
abbrev combSyms : List String := [constsName, "VG_P521_HCOMB6"]

theorem pointsX_ct : ConstantTime isa (fun _ => True) (Taint.AgreeS combSyms (Taint.ofRegs [.rdi])) pointsX :=
  VG.Taint.constantTime_mapBlocks (c' := pointsXErased) (taintSym_eraseInv combSyms)
    (Taint.ofRegs [.rdi]) rfl (fun _ _ _ _ h => h) rfl (by taint_decide)

theorem pointsRest_ct : ConstantTime isa (fun _ => True) (Taint.AgreeS combSyms (Taint.ofRegs [.rdi])) pointsRest :=
  VG.Taint.constantTime_mapBlocks (c' := pointsRestErased) (taintSym_eraseInv combSyms)
    (Taint.ofRegs [.rdi]) rfl (fun _ _ _ _ h => h) rfl (by taint_decide)

/-- The base-point multiplication's taint: the scratch's address in `rdi`, its first 8 KiB the one writable region,
and `u`'s 72 bytes at `2296` public. -/
def mbTaint : X86_64.Taint.T :=
  { Taint.ofRegs [.rdi] with lens := [8192], bases := [(.rdi, 0, 0)], slots := [(0, 2296, 72)] }

theorem pointsMb_ct : ConstantTime isa (fun _ => True) (Taint.AgreeS combSyms mbTaint) pointsMb :=
  VG.Taint.constantTime (A := taintSym combSyms) mbTaint (fun _ _ _ _ h => h) (by taint_decide)

/-- Byte `k` of the nine words at `d`, from their value. -/
private theorem byte_of_wordsVal {m m' : Mem} {base : Addr} {d : Nat}
    (h : wordsVal m base d 9 = wordsVal m' base d 9) {k : Nat} (hk : k < 72) :
    m (base + BitVec.ofNat 64 (d + k)) = m' (base + BitVec.ofNat 64 (d + k)) := by
  have hr : m.read (off base d) (8 * 9) = m'.read (off base d) (8 * 9) := by
    apply BitVec.eq_of_toNat_eq
    rw [← VG.Proof.Bignum.wordsVal_read, ← VG.Proof.Bignum.wordsVal_read]; exact h
  have e : base + BitVec.ofNat 64 (d + k) = off base d + BitVec.ofNat 64 k := by
    rw [BitVec.ofNat_add, BitVec.add_assoc]
  rw [e, ← Mem.extractLsb'_read m _ (n := 8 * 9) (by omega), ← Mem.extractLsb'_read m' _ (n := 8 * 9) (by omega), hr]

/-- Two states with the scratch at `base` in `rdi` and the same `u` at `2296`, narrowed to the scratch's first
8 KiB, agree on `mbTaint`. -/
theorem mbTaint_agree {a b : State} {base : Addr} (ha : a.gpr .rdi = base) (hb : b.gpr .rdi = base)
    (hw : wordsVal a.mem base 2296 9 = wordsVal b.mem base 2296 9) (hs : ∀ n ∈ combSyms, a.syms n = b.syms n) :
    Taint.AgreeS combSyms mbTaint (a.withRegions a.rd [⟨base, 8192⟩]) (b.withRegions b.rd [⟨base, 8192⟩]) := by
  refine ⟨⟨⟨fun r hr => ?_, ?_⟩, fun _ => rfl, ?_, ?_, ?_, ?_, X86_64.Taint.noLo, X86_64.Taint.noXr, X86_64.Taint.noKr⟩, hs⟩
  · have := RegSet.mem_ofList.mp hr
    rw [List.mem_singleton] at this; subst this
    simp only [State.withRegions_gpr, ha, hb]
  · intro h; cases h
  · exact ⟨fun _ => ⟨.cons (Nat.le_refl _) .nil, List.pairwise_singleton _ _, fun r hr => by
      rw [List.mem_singleton.mp hr]; show 8192 ≤ 2 ^ 64; decide⟩, fun p hp => by
      rw [List.mem_singleton.mp hp]; simp [X86_64.Taint.region, ha]⟩
  · exact ⟨fun _ => ⟨.cons (Nat.le_refl _) .nil, List.pairwise_singleton _ _, fun r hr => by
      rw [List.mem_singleton.mp hr]; show 8192 ≤ 2 ^ 64; decide⟩, fun p hp => by
      rw [List.mem_singleton.mp hp]; simp [X86_64.Taint.region, hb]⟩
  · intro sl hsl; rw [List.mem_singleton.mp hsl]; decide
  · intro sl hsl k h1 h2
    rw [List.mem_singleton.mp hsl] at h1 h2 ⊢
    simp only [X86_64.Taint.byteAddr, X86_64.Taint.region, State.withRegions_wr, State.withRegions_mem,
      List.getD_cons_zero]
    dsimp only at h1 h2
    obtain ⟨j, rfl⟩ : ∃ j, k = 2296 + j := ⟨k - 2296, by omega⟩
    exact byte_of_wordsVal hw (by omega)

include hL hI hII in
/-- The peer's point, on the curve and represented at the verifier's `PX`, `PY`, `ONEP`. -/
theorem peer_rep {s₀ s : State} {g : Reg → BitVec 64} (h : Mid p521vxc s₀ (s₀.gpr .rcx) g s) :
    ∃ Q : Point p521vxc.C, onCurve p521vxc.C Q = true ∧
      Rep p521vxc.C (tmv p521vxc.C p521vxc.n (s₀.gpr .rcx) s (p521vxc.sl Impl.Ecdh.X86_64.PX))
        (tmv p521vxc.C p521vxc.n (s₀.gpr .rcx) s (p521vxc.sl Impl.Ecdh.X86_64.PY))
        (tmv p521vxc.C p521vxc.n (s₀.gpr .rcx) s (p521vxc.sl ONEP)) Q := by
  have hc := (p521vxc_ok hI hII).toBaseCfgOk
  have one := (consts_tmv hc h.fixed).2.2
  refine ⟨peerPt p521vxc (s₀.mem (s₀.gpr .rdi) = 4) (keyX p521vxc s₀) (keyY p521vxc s₀),
    peerPt_onCurve hc _ _ _, ?_⟩
  have hC : Law p521vxc.C := hL
  rw [one]
  exact peerPt_rep hC _ _ _ h.px h.py

include hL hI hII hO hK in
/-- What `pointsX` leaves: `u` at `2296`, the scratch, the tables and the constants. -/
theorem pointsX_ok {s₀ s : State} {g : Reg → BitVec 64} (hp : VPre p521vxc s₀)
    (hW : (⟨s₀.gpr .rcx, 16384⟩ : Region) ∈ s₀.wr) (hf : (s₀.gpr .rcx).toNat + 16384 ≤ 2 ^ 64)
    (h : Mid p521vxc s₀ (s₀.gpr .rcx) g s) :
    WP isa pointsX s fun u => VG.Proof.Mont.X86_64.Scr u (s₀.gpr .rcx) wide ∧ u.rd = s.rd ∧ u.syms = s.syms ∧
      Fixed p521vxc (s₀.gpr .rcx) g u.mem ∧ Unch (s₀.gpr .rcx) [(0, 16384)] s.mem u.mem ∧
      wordsVal u.mem (s₀.gpr .rcx) 2296 9 = sv p521vxc (s₀.gpr .rcx) s U := by
  have hc := (p521vxc_ok hI hII).toBaseCfgOk
  obtain ⟨Q, hQ, rep⟩ := peer_rep hL hI hII h
  refine WP.seq (WP.mono (stageA_ok hI hII hc hL hO hK h ⟨h.scr.rdi, by rw [h.wr]; exact .of_mem hW, hf⟩ (consts_of hp hW h)
    hQ rep) fun t ⟨hst, rdt, _, syt, Ft, Ut, dt, _⟩ => ?_)
  refine WP.mono_syms (stageMid_ok hst) fun u ⟨hsu, k, syu, V, _, _, _, kv⟩ _ => ?_
  exact ⟨hsu, k.rd.trans rdt, syu.trans syt, Ft.unch hc.n10 hst.nowrap (by unfold FixedOk; decide) V,
    (Ut.trans V).cover (by decide), kv.trans dt⟩

/-- What the verification's timing may depend on: the pointers, both tables' addresses, and the digest and `s`,
from which the verifier computes `u`. -/
def PubC (a b : State) : Prop :=
  X86_64.Taint.Agree (Taint.ofRegs [.rdi, .rsi, .rdx, .rcx]) a b ∧
    a.syms "VG_P521_HCOMB6" = b.syms "VG_P521_HCOMB6" ∧ a.syms constsName = b.syms constsName ∧
    dig p521vxc a = dig p521vxc b ∧ sigS p521vxc a = sigS p521vxc b

include hL hI hII hO hK in
/-- Where the points' code leaves `rdi`: at the scratch. -/
theorem points_rdi {s₀ s s' : State} {g : Reg → BitVec 64} {tr : List Leak} (hp : VPre p521vxc s₀)
    (hW : (⟨s₀.gpr .rcx, 16384⟩ : Region) ∈ s₀.wr) (hf : (s₀.gpr .rcx).toNat + 16384 ≤ 2 ^ 64)
    (h : Mid p521vxc s₀ (s₀.gpr .rcx) g s) (e : Exec isa points521Comb.inlineAll s tr s') :
    s'.gpr .rdi = s₀.gpr .rcx := by
  obtain ⟨Q, hQ, rep⟩ := peer_rep hL hI hII h
  have w := points521C_ok hL hI hII hO hK hp hW hf h hQ rep
  rw [inline_inlineAll] at w
  obtain ⟨_, _, e', post⟩ := w
  obtain ⟨-, rfl⟩ := Exec.det e e'
  exact post.input.scr.rdi

include hL hI hII hO in
/-- The base-point multiplication, from what `pointsX` leaves: its trace is that of the run from the state
narrowed to the scratch's first 8 KiB, and it leaves the scratch's address in `rdi`. -/
theorem pointsMb_narrow {s₀ s u u' : State} {g : Reg → BitVec 64} {l : List Leak} (hp : VPre p521vxc s₀)
    (hW : (⟨s₀.gpr .rcx, 16384⟩ : Region) ∈ s₀.wr)
    (h : Mid p521vxc s₀ (s₀.gpr .rcx) g s) (hu : VG.Proof.Mont.X86_64.Scr u (s₀.gpr .rcx) wide) (rdu : u.rd = s.rd)
    (syu : u.syms = s.syms) (Fu : Fixed p521vxc (s₀.gpr .rcx) g u.mem)
    (Uu : Unch (s₀.gpr .rcx) [(0, 16384)] s.mem u.mem) (e : Exec isa pointsMb u l u') :
    (∃ u'', Exec isa pointsMb (u.withRegions u.rd [⟨s₀.gpr .rcx, 8192⟩]) l u'') ∧
      u'.gpr .rdi = s₀.gpr .rcx ∧ u'.syms = u.syms := by
  have hn := hu.nowrap
  let Pre : State → Prop := fun v => VG.Proof.Mont.X86_64.Scr v (s₀.gpr .rcx) wide ∧ Fixed p521xs (s₀.gpr .rcx) g v.mem ∧
    TblMem v (v.syms "VG_P521_HCOMB6") (p521xs.combWords p521h.d) ∧
    ∀ i < (p521xs.combWords p521h.d).length, ∀ b < 8,
      wide ≤ ofs (s₀.gpr .rcx) (v.syms "VG_P521_HCOMB6" + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 b)
  have hv : ∀ v, Pre v → ∃ t v', Exec isa pointsMb v t v' ∧ VG.Proof.Mont.X86_64.KeepRegs (powClob p521xs.n) v v' := by
    intro v ⟨hs, hF, hT, ho⟩
    obtain ⟨t, v', ev, kv, -⟩ := VG.Proof.Ecdsa.X86_64.P521.mulBasePubIfma_ok hI hII hL hO hs hF hT ho rfl
    exact ⟨t, v', ev, kv⟩
  have pre_of : ∀ v : State, v.rd = s.rd → v.syms = s.syms → v.mem = u.mem → VG.Proof.Mont.X86_64.Scr v (s₀.gpr .rcx) wide → Pre v :=
    fun v hrd hsy hm hs => by
      obtain ⟨hT, ho⟩ := tbl_of hp hW h v hrd hsy (by rw [hm]; exact Uu)
      exact ⟨hs, by rw [hm]; exact VG.Proof.Ecdsa.Verify.X86_64.CombSteps.Fixed.cfg (c := p521vxc) (c' := p521xs) rfl rfl Fu, hT, ho⟩
  refine ⟨regionModel.trace_narrow (r := u.rd) (w := [⟨s₀.gpr .rcx, 8192⟩]) hv (pre_of _ rdu syu rfl ⟨hu.rdi, .of_mem (List.mem_singleton_self _), hn⟩)
    (fun a n ⟨r, hr, hc⟩ => ?_) (fun a n ⟨r, hr, hc⟩ => ?_) e, ?_⟩
  · rcases List.mem_append.mp hr with hr | hr
    · exact ⟨r, List.mem_append_left _ hr, hc⟩
    · rw [List.mem_singleton.mp hr] at hc; exact (hu.wr.append _).inRegions hc
  · rw [List.mem_singleton.mp hr] at hc; exact hu.wr.inRegions hc
  obtain ⟨_, _, e', kv⟩ := hv u (pre_of u rdu syu rfl hu)
  obtain ⟨-, rfl⟩ := Exec.det e e'
  exact ⟨(kv.gpr .rdi (by decide)).trans hu.rdi, Exec.syms e⟩

include hL hI hII hO hK in
/-- The points' code leaks only the scratch's address and the tables'. -/
theorem points_relCT {s₀ t₀ : State} (ps : verifyX86_64C.pre s₀) (pt : verifyX86_64C.pre t₀) (pub : PubC s₀ t₀) :
    RelCT isa (fun s t => (∃ g, Mid p521vxc s₀ (s₀.gpr .rcx) g s) ∧ (∃ h, Mid p521vxc t₀ (t₀.gpr .rcx) h t))
      points521Comb.inlineAll.inline (fun s t => X86_64.Taint.Agree (Taint.ofRegs [.rdi]) s t) := by
  rw [inline_inlineAll]
  intro s t ls lt s' t' ⟨⟨g, hs⟩, ⟨h, ht⟩⟩ es et
  have base : s₀.gpr .rcx = t₀.gpr .rcx := pub.1.rf.1 .rcx (by decide)
  have fin : X86_64.Taint.Agree (Taint.ofRegs [.rdi]) s' t' := Taint.agree_ofRegs fun r hr => by
    rw [List.mem_singleton] at hr; subst hr
    rw [points_rdi hL hI hII hO hK (pre_ofC ps) (wr16C ps) (fit16C ps) hs es,
      points_rdi hL hI hII hO hK (pre_ofC pt) (wr16C pt) (fit16C pt) ht et, base]
  refine ⟨?_, fin⟩
  rw [points_link, pointsC_split] at es et
  obtain _ | ⟨a₁, es⟩ := es
  obtain _ | ⟨b₁, es⟩ := es
  obtain _ | ⟨c₁, es⟩ := es
  obtain _ | ⟨d₁, r₁⟩ := es
  obtain _ | ⟨a₂, et⟩ := et
  obtain _ | ⟨b₂, et⟩ := et
  obtain _ | ⟨c₂, et⟩ := et
  obtain _ | ⟨d₂, r₂⟩ := et
  have sy : ∀ n ∈ combSyms, s.syms n = t.syms n := fun n hn => by
    rw [hs.syms, ht.syms]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl
    · exact pub.2.2.1
    · exact pub.2.1
  -- The comb for `[v]Q`.
  have x₁ : Exec isa pointsX s _ _ := .seq (.seq a₁ b₁) c₁
  have x₂ : Exec isa pointsX t _ _ := .seq (.seq a₂ b₂) c₂
  have lx := pointsX_ct _ _ _ _ _ _ trivial trivial ⟨Taint.agree_ofRegs fun r hr => by
    rw [List.mem_singleton] at hr; subst hr; rw [hs.scr.rdi, ht.scr.rdi, base], sy⟩ x₁ x₂
  obtain ⟨_, _, x₁', hu₁, rd₁, sy₁, F₁, U₁, k₁⟩ := pointsX_ok hL hI hII hO hK (pre_ofC ps) (wr16C ps) (fit16C ps) hs
  obtain ⟨-, rfl⟩ := Exec.det x₁ x₁'
  obtain ⟨_, _, x₂', hu₂, rd₂, sy₂, F₂, U₂, k₂⟩ := pointsX_ok hL hI hII hO hK (pre_ofC pt) (wr16C pt) (fit16C pt) ht
  obtain ⟨-, rfl⟩ := Exec.det x₂ x₂'
  -- The base-point multiplication, from the same `u`.
  have hU : sv p521vxc (s₀.gpr .rcx) s U = sv p521vxc (s₀.gpr .rcx) t U := by
    rw [mid_publicU hs, show sv p521vxc (s₀.gpr .rcx) t U = sv p521vxc (t₀.gpr .rcx) t U by rw [base], mid_publicU ht]
    simp only [publicU, pub.2.2.2.1, pub.2.2.2.2]
  obtain ⟨⟨n₁, en₁⟩, rdi₁, ys₁⟩ := pointsMb_narrow hL hI hII hO (pre_ofC ps) (wr16C ps) hs hu₁ rd₁ sy₁ F₁ U₁ d₁
  obtain ⟨⟨n₂, en₂⟩, rdi₂, ys₂⟩ := pointsMb_narrow hL hI hII hO (pre_ofC pt) (wr16C pt) ht hu₂ rd₂ sy₂ F₂ U₂ d₂
  rw [← base] at en₂
  have lm := pointsMb_ct _ _ _ _ _ _ trivial trivial (mbTaint_agree hu₁.rdi (hu₂.rdi.trans base.symm) (k₁.trans (hU.trans
    (by rw [← base] at k₂; exact k₂.symm))) fun n hn => by rw [sy₁, sy₂]; exact sy n hn) en₁ en₂
  -- The sum.
  have lr := pointsRest_ct _ _ _ _ _ _ trivial trivial ⟨Taint.agree_ofRegs fun r hr => by
    rw [List.mem_singleton] at hr; subst hr; rw [rdi₁, rdi₂, base], fun n hn => by
      rw [ys₁, ys₂, sy₁, sy₂]; exact sy n hn⟩ r₁ r₂
  have key : ∀ {a b c d e a' b' c' d' e' : List Leak}, a ++ b ++ c = a' ++ b' ++ c' → d = d' → e = e' →
      a ++ (b ++ (c ++ (d ++ e))) = a' ++ (b' ++ (c' ++ (d' ++ e'))) := by
    intro _ _ _ _ _ _ _ _ _ _ h1 h2 h3
    subst h2 h3
    simp only [← List.append_assoc]
    rw [h1]
  exact key lx lm lr

/-! ## The verifier -/

/-- `jointPrefix p521vxc` without its displacements, as a literal of shared blocks. -/
def jointPrefixCombErased : Prog isa := Code.erase (jointPrefix p521vxc true)

materialize_shared jointPrefixCombErased

/-- The verifier's steps before its points are constant time. -/
theorem joint_comb_before_ct : ConstantTime isa (fun _ => True)
    (X86_64.Taint.Agree (Taint.ofRegs [.rdi, .rsi, .rdx, .rcx])) (jointPrefix p521vxc true) :=
  VG.Taint.constantTime_mapBlocks (c' := jointPrefixCombErased) taint_eraseInv (Taint.ofRegs [.rdi, .rsi, .rdx, .rcx])
    rfl (fun _ _ _ _ h => h) rfl (by taint_decide)

/-- `(Cfg.jointTail p521vxc).inline` without its displacements, as a literal of shared blocks. -/
def jointTailCombErased : Prog isa := Code.erase (Impl.Ecdsa.Verify.X86_64.Cfg.jointTail p521vxc).inline

materialize_shared jointTailCombErased

theorem joint_comb_after_ct : ScratchCT (Impl.Ecdsa.Verify.X86_64.Cfg.jointTail p521vxc).inline :=
  VG.Taint.constantTime_mapBlocks (c' := jointTailCombErased) taint_eraseInv (Taint.ofRegs [.rdi])
    rfl (fun _ _ _ _ h => h) rfl (by taint_decide)

/-- `jointVerifyWith_ct_of_points` for any relation `Pub` between runs under which the pointers agree, and a
precondition `Pre` that gives `VPre`. -/
theorem jointVerifyWith_ct_of_pointsR {c : Cfg} {pts : Prog isa} {flat : Bool} {Pre : State → Prop}
    {Pub : State → State → Prop} (hP : ∀ {a}, Pre a → VPre c a)
    (hR : ∀ {a b}, Pub a b → X86_64.Taint.Agree (Taint.ofRegs [.rdi, .rsi, .rdx, .rcx]) a b) (hc : BaseCfgOk c)
    (before : ConstantTime isa (fun _ => True)
      (X86_64.Taint.Agree (Taint.ofRegs [.rdi, .rsi, .rdx, .rcx])) (jointPrefix c flat))
    (points : ∀ {s₀ t₀ : State}, Pre s₀ → Pre t₀ → Pub s₀ t₀ →
      RelCT isa (fun s t => (∃ g, Mid c s₀ (s₀.gpr .rcx) g s) ∧ (∃ h, Mid c t₀ (t₀.gpr .rcx) h t))
        pts.inline (fun s t => X86_64.Taint.Agree (Taint.ofRegs [.rdi]) s t))
    (after : ScratchCT (Impl.Ecdsa.Verify.X86_64.Cfg.jointTail c).inline)
    (hci : CheckInl c flat := by first | rfl | decide | (cases ‹Bool› <;> decide)) :
    ConstantTime isa Pre Pub (Impl.Ecdsa.Verify.X86_64.Cfg.jointVerifyU c pts flat).inline := by
  intro s₀ t₀ ls lt s' t' ps pt pub es et
  obtain ⟨a, b, lp, lc, lf, ep, ec, ef, he⟩ := jointVerify_cut es
  obtain ⟨a', b', lp', lc', lf', ep', ec', ef', he'⟩ := jointVerify_cut et
  have hp := before _ _ _ _ _ _ trivial trivial (hR pub) ep ep'
  obtain ⟨_, _, wp, pm⟩ := jointPrefix_ok hc (hP ps) hci
  obtain ⟨_, _, wp', pm'⟩ := jointPrefix_ok hc (hP pt) hci
  obtain ⟨_, rfl⟩ := Exec.det ep wp
  obtain ⟨_, rfl⟩ := Exec.det ep' wp'
  obtain ⟨hct, hpub⟩ := points ps pt pub _ _ _ _ _ _ ⟨pm, pm'⟩ ec ec'
  have hf := after _ _ _ _ _ _ trivial trivial hpub ef ef'
  rw [he, he', hp, hct, hf]

/-- The contract's public inputs give the pointers and the tables' addresses. -/
theorem pubC_of {a b : State} (h : verifyX86_64C.pub a b) : PubC a b := by
  sig_pub [verifyX86_64C, Spec.Ecdsa.P521.inst, Proof.Ecdsa.verifyContract, Proof.Ecdsa.verifySig,
    Spec.P521.curve, Spec.Ecdsa.P521.wideScratchWords, X86_64.abi, X86_64.argRegs, p521vxc_combConsts,
    Abi.withConsts] at h
  obtain ⟨-, hs, hsT, inputs, h1, h2, h3, h4⟩ := h
  have eqBytes := (List.map_inj_right (fun (a b : BitVec 8) h => BitVec.eq_of_toNat_eq h)).mp inputs
  have parts := List.append_inj eqBytes (by simp only [List.length_append, length_bytesAt])
  have kd := List.append_inj parts.1 (by simp only [length_bytesAt])
  have sig := parts.2
  change Spec.Ecdsa.bytesAt a.mem (a.gpr .rdx) (66 + 66) = Spec.Ecdsa.bytesAt b.mem (b.gpr .rdx) (66 + 66) at sig
  rw [bytesAt_add, bytesAt_add] at sig
  have rs := List.append_inj sig (by simp only [length_bytesAt])
  refine ⟨Taint.agree_ofRegs fun r hr => ?_, hs, hsT, congrArg (fun bs => Spec.Weierstrass.ofBytes bs >>> p521vxc.sh) kd.2,
    congrArg Spec.Weierstrass.ofBytes rs.2⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact h1
  · exact h2
  · exact h3
  · exact h4

include hL hI hII hO hK in
/-- The verifier on the comb is constant time between runs from the same pointers and tables. -/
theorem jointVerify_comb_ct :
    ConstantTime isa verifyX86_64C.pre verifyX86_64C.pub
      (Impl.Ecdsa.Verify.X86_64.Cfg.jointVerifyU p521vxc points521Comb.inlineAll true).inline :=
  jointVerifyWith_ct_of_pointsR pre_ofC (fun h => (pubC_of h).1) (p521vxc_ok hI hII).toBaseCfgOk
    joint_comb_before_ct (fun ps pt pub => points_relCT hL hI hII hO hK ps pt (pubC_of pub)) joint_comb_after_ct

include hL hI hII hO hK in
/-- The verifier on the comb meets the verifier's functional specification. -/
theorem jointVerify_comb_ok {s : State} (hs : verifyX86_64C.pre s) :
    WP isa (Impl.Ecdsa.Verify.X86_64.Cfg.jointVerifyU p521vxc points521Comb.inlineAll true).inline s fun t =>
      (∀ r ∈ Cfg.saved.map Prod.fst, t.gpr r = s.gpr r) ∧ VPost p521vxc s t :=
  jointVerifyWith_ok (p521vxc_ok hI hII).toBaseCfgOk hL rfl (by decide +kernel) (by decide +kernel)
    (pre_ofC hs) (fun hM _ hQ hRep => points521C_ok hL hI hII hO hK (pre_ofC hs) (wr16C hs) (fit16C hs) hM hQ hRep)
    true

end VG.Proof.Ecdsa.Verify.X86_64.P521.Comb
