module

public import VerifiedGarbage.Impl.MlDsa.AArch64.Round.Round
import VerifiedGarbage.Proof.MlDsa.AArch64.Arith.Basic
public import VerifiedGarbage.Proof.Framework.AArch64.Taint
public import VerifiedGarbage.Proof.MlDsa.Round.Mem
public import VerifiedGarbage.Proof.MlKem.AArch64.Wp
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.AArch64.Exec

/-!
# ML-DSA on AArch64: what the rounding proofs share

* For each function, a contract with the facts of its shared contract
  (`Proof/MlDsa/Contract.lean`) spelled out for AArch64: the arguments in their
  registers, the permitted regions, their disjointness, and the
  postcondition. `Verified.of_correct` moves a proof to the shared
  contract, which implies it (`mldsa_implies`).
* The functions with `γ₂` first zero-extend it (`zext`): `zext_ok` runs it,
  and `zext_ct` proves constant time from the taint of the rest, where the
  whole register is public. `onGamma_ok` runs the branch on `γ₂`.
-/

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Round

open VG VG.AArch64 VG.Impl.MlDsa.AArch64.Round VG.Proof.MlDsa.Round
open VG.Proof.MlDsa.AArch64.Arith (writesOnly movW_ok wp_countdown Qv)
open VG.Proof.MlKem.AArch64 (Keep)
open VG.Spec.MlDsa (power2Round highBits lowBits normRq makeHint useHint ofInt n)
open VG.Proof.MlDsa (coeffAt polyAt Reduced PolyIs NatPolyIs HintIs hintAt gamma2s hintOnes)

/-! ## The contracts -/

/-- A `u32` argument in `r`. -/
abbrev arg32 (s : State) (r : Reg) : Nat := ((s.gpr r).setWidth 32).toNat

/-- `vg_mldsa_power2round(t = x0, t1 = x1, t0 = x2)`. -/
def power2RoundK : Contract isa where
  pre s :=
    s.rd = [pR (s.gpr .x0)] ∧ s.wr = [pR (s.gpr .x1), pR (s.gpr .x2)] ∧
    (pR (s.gpr .x0)).Disjoint (pR (s.gpr .x1)) ∧ (pR (s.gpr .x0)).Disjoint (pR (s.gpr .x2)) ∧
    (pR (s.gpr .x1)).Disjoint (pR (s.gpr .x2)) ∧ Reduced s.mem (s.gpr .x0)
  post s s' :=
    NatPolyIs s'.mem (s.gpr .x1) ((polyAt s.mem (s.gpr .x0)).map fun c => (power2Round c).1.toNat) ∧
      PolyIs s'.mem (s.gpr .x2) ((polyAt s.mem (s.gpr .x0)).map fun c => ofInt (power2Round c).2)
  pub s₁ s₂ := s₁.gpr .x0 = s₂.gpr .x0 ∧ s₁.gpr .x1 = s₂.gpr .x1 ∧ s₁.gpr .x2 = s₂.gpr .x2 ∧ s₁.sp = s₂.sp

/-- `vg_mldsa_norm_lt(f = x0, bound = w1)`. -/
def normLtK : Contract isa where
  pre s := s.rd = [pR (s.gpr .x0)] ∧ s.wr = [] ∧ Reduced s.mem (s.gpr .x0)
  post s s' := (s'.gpr .x0).setWidth 32 = if normRq [polyAt s.mem (s.gpr .x0)] < arg32 s .x1 then 1 else 0
  pub s₁ s₂ := s₁.gpr .x0 = s₂.gpr .x0 ∧ (s₁.gpr .x1).setWidth 32 = (s₂.gpr .x1).setWidth 32 ∧
    s₁.sp = s₂.sp

/-! ## Zero-extending `γ₂` -/

/-- The state after `zext gr`'s first instruction, which zero-extends `gr`. -/
def zextS (gr : Reg) (s : State) : State := s.write .w gr (s.read .w gr + BitVec.ofNat 32 0)

theorem zextS_exec (gr : Reg) (s : State) : Exec isa (.block [.addImm .w gr gr 0]) s [] (zextS gr s) :=
  .block rfl

theorem zextS_gpr (gr : Reg) (s : State) (r : Reg) :
    (zextS gr s).gpr r = if r = gr then ((s.gpr gr).setWidth 32).setWidth 64 else s.gpr r := by
  simp [zextS, State.write, State.read]

theorem zextS_other {gr : Reg} (s : State) {r : Reg} (h : r ≠ gr) : (zextS gr s).gpr r = s.gpr r := by
  rw [zextS_gpr, ite_eq_right h]

theorem zextS_self (gr : Reg) (s : State) : (zextS gr s).gpr gr = ((s.gpr gr).setWidth 32).setWidth 64 := by
  rw [zextS_gpr, ite_eq_left rfl]

theorem zextS_toNat (gr : Reg) (s : State) : ((zextS gr s).gpr gr).toNat = arg32 s gr := by
  rw [zextS_self, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := ((s.gpr gr).setWidth 32).isLt; omega_using [])]

/-- Running `zext gr main`: `main` from the state with `gr` zero-extended. -/
theorem zext_ok {gr : Reg} {main : Prog isa} {s : State} {Q : State → Prop} (h : WP isa main (zextS gr s) Q) :
    WP isa (zext gr main) s Q := by
  obtain ⟨t, s', he, hq⟩ := h
  exact ⟨[] ++ t, s', .seq (zextS_exec gr s) he, hq⟩

/-- The registers of the initial state that `zext gr` keeps. -/
theorem zextS_keep (gr : Reg) (s : State) : Keep [gr] s (zextS gr s) :=
  ⟨fun r hr => zextS_other s (by simpa using hr), rfl, rfl, rfl, fun _ _ => rfl⟩

theorem zextS_mem (gr : Reg) (s : State) : (zextS gr s).mem = s.mem := rfl

/-- Constant time of `zext gr main` from the taint of `main`, from states
that agree on what is public once `gr` is zero-extended. -/
theorem zext_ct {gr : Reg} {main : Prog isa} {Pre : State → Prop} {Pub : State → State → Prop}
    {τ : VG.AArch64.Taint.T}
    (hτ : ∀ s₁ s₂, Pub s₁ s₂ → VG.AArch64.Taint.Agree τ (zextS gr s₁) (zextS gr s₂))
    {hc : VG.Taint.Hint taint.T} (h : (taint.check τ main hc).isSome = true) :
    ConstantTime isa Pre Pub (zext gr main) := by
  intro s₁ s₂ t₁ t₂ s₁' s₂' _ _ hp e₁ e₂
  obtain ⟨τ', hc'⟩ := Option.isSome_iff_exists.mp h
  unfold zext at e₁ e₂
  cases e₁ with
  | seq a₁ b₁ =>
    cases e₂ with
    | seq a₂ b₂ =>
      obtain ⟨rfl, rfl⟩ := Exec.det a₁ (zextS_exec gr s₁)
      obtain ⟨rfl, rfl⟩ := Exec.det a₂ (zextS_exec gr s₂)
      rw [(VG.Taint.check_sound (A := taint) hc' (hτ _ _ hp) b₁ b₂).1]

/-- The registers `rs` are public, and `gr` once zero-extended. -/
theorem agree_zext {gr : Reg} {rs : List Reg} {s₁ s₂ : State} (hsp : s₁.sp = s₂.sp)
    (hg : (s₁.gpr gr).setWidth 32 = (s₂.gpr gr).setWidth 32) (h : ∀ r ∈ rs, s₁.gpr r = s₂.gpr r) :
    VG.AArch64.Taint.Agree (VG.AArch64.Taint.ofRegs (gr :: rs)) (zextS gr s₁) (zextS gr s₂) := by
  refine ⟨hsp, fun r hr => ?_⟩
  rw [zextS_gpr, zextS_gpr]
  split
  · rw [hg]
  · simp only [VG.AArch64.Taint.mem_ofRegs, List.mem_cons] at hr
    exact h r (hr.resolve_left ‹_›)

/-! ## The branch on `γ₂` -/

theorem g32_setWidth : (BitVec.ofNat 32 g32).setWidth 64 = BitVec.ofNat 64 261888 := by decide

/-- `onGamma gr t arm` runs `arm γ₂`, if `γ₂` is in `gr`. -/
theorem onGamma_ok {gr t : Reg} (ht : t ≠ gr) {arm : Nat → Prog isa} {s : State} {Q : State → Prop}
    (hg : (s.gpr gr).toNat = g32 ∨ (s.gpr gr).toNat = g88)
    (h : ∀ g, (s.gpr gr).toNat = g → ∀ s', Keep [t] s s' → s'.mem = s.mem → WP isa (arm g) s' Q) :
    WP isa (onGamma gr t arm) s Q := by
  unfold onGamma
  refine WP.seq ?_
  rw [WP.block_append_iff]
  refine WP.mono (movW_ok t _ s) fun s₁ ⟨⟨h1, hm₁⟩, k₁⟩ => ?_
  have hgr : s₁.gpr gr = s.gpr gr := k₁.get gr (by simpa using ht.symm)
  refine WP.mono (VG.Proof.MlDsa.AArch64.Arith.WP.keep [t] (Q := fun s' => s'.gpr t = s₁.gpr gr - s₁.gpr t ∧ s'.mem = s₁.mem)
    (by arun) (by simp [writesOnly, Code.allInstrs, dsts, dstOf, Option.toList]) (hv := rfl)) fun s₂ ⟨⟨h2, hm₂⟩, k₂⟩ => ?_
  have k := k₁.trans k₂
  have hk : Keep [t] s s₂ := k.mono (by simp)
  have hm : s₂.mem = s.mem := by rw [hm₂, hm₁]
  have e : s₂.gpr t = s.gpr gr - BitVec.ofNat 64 261888 := by rw [h2, hgr, h1, g32_setWidth]
  have hz : isa.eval (.zero .x t) s₂ = some (decide ((s.gpr gr).toNat = g32)) := by
    rw [VG.Proof.MlKem.AArch64.eval_zero, e, VG.Proof.MlKem.AArch64.eq_zero_iff]
    refine congrArg some (decide_eq_decide.mpr ?_)
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
    have := (s.gpr gr).isLt
    simp only [g32]
    omega_using []
  refine WP.ite _ hz (fun hb => h _ (of_decide_eq_true hb) s₂ hk hm) fun hb => h _ ?_ s₂ hk hm
  have := of_decide_eq_false hb
  omega_using [hg, this]

end VG.Proof.MlDsa.AArch64.Round
