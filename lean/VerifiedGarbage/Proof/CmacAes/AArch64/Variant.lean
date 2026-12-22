module

public import VerifiedGarbage.Proof.Framework.AArch64.CallsFramed
public import VerifiedGarbage.Impl.CmacAes.AArch64.Aese
public import VerifiedGarbage.Impl.CmacAes.AArch64.Callee
public import VerifiedGarbage.Impl.Scrub.AArch64.Scrub
public import VerifiedGarbage.Proof.CmacAes.AArch64.Subkeys
public import VerifiedGarbage.Proof.CmacAes.AArch64.UpdateLoop
public import VerifiedGarbage.Spec.Cmac.Contract
import VerifiedGarbage.Proof.Aes.AArch64.CodeLit
import VerifiedGarbage.Proof.Cmac.Spec
import VerifiedGarbage.Proof.CmacAes.AArch64.FinalizeCorrect
import VerifiedGarbage.Proof.CmacAes.AArch64.UpdateCorrect
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Impl.CmacAes.AArch64.Aese
meta import VerifiedGarbage.Proof.Aes.AArch64.CodeLit
meta import VerifiedGarbage.Proof.Cmac.Spec
meta import VerifiedGarbage.Proof.CmacAes.AArch64.FinalizeCorrect
meta import VerifiedGarbage.Proof.CmacAes.AArch64.Subkeys
meta import VerifiedGarbage.Proof.CmacAes.AArch64.UpdateCorrect
meta import VerifiedGarbage.Proof.CmacAes.AArch64.UpdateLoop
meta import VerifiedGarbage.Proof.Framework.AArch64.Exec
meta import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
meta import VerifiedGarbage.Proof.Framework.AddrArith
meta import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Spec.Cmac.Contract

/-!
# AES-CMAC on AArch64: `vg_cmac_aes_update` is constant time

Two runs from states that agree on the public arguments are related piece by
piece (`RelCT`): the taint analysis covers the code between the calls, from
the registers the correctness proof pins to the public arguments (`LInv`), and
each call of `vg_aes_ctr32` is constant time by its own proof (`ctr_rel`).
-/

@[expose] public section

namespace VG.Proof.CmacAes.AArch64

open VG VG.AArch64 VG.Impl.CmacAes.AArch64
open VG.Proof.Aes.AArch64 (Ctr32Impl)

/-- States agree on the registers `rs` and the stack pointer. -/
theorem agree_of {rs : List Reg} {s₁ s₂ : State} (hsp : s₁.sp = s₂.sp)
    (h : ∀ r ∈ rs, s₁.gpr r = s₂.gpr r) : VG.AArch64.Taint.Agree (Taint.ofRegs rs) s₁ s₂ :=
  ⟨hsp, fun r hr => h r (VG.AArch64.Taint.mem_ofRegs.mp hr)⟩

section
variable {s₀ s₀' : State} (hq : updateAArch64.pub s₀ s₀')
include hq

theorem pub_W : W s₀ = W s₀' := hq.1
theorem pub_x1 : s₀.gpr .x1 = s₀'.gpr .x1 := hq.2.1
theorem pub_R : R s₀ = R s₀' := by rw [R, R, pub_x1 hq]
theorem pub_St : St s₀ = St s₀' := hq.2.2.1
theorem pub_Dp : Dp s₀ = Dp s₀' := hq.2.2.2.1
theorem pub_N : N s₀ = N s₀' := by rw [N, N, hq.2.2.2.2.1]
theorem pub_S : S s₀ = S s₀' := hq.2.2.2.2.2.1
theorem pub_sp : s₀.sp = s₀'.sp := hq.2.2.2.2.2.2

/-- The registers the invariant pins agree in both runs. -/
theorem LInv.agree {k : Nat} {s₁ s₂ : State} (h₁ : LInv s₀ k s₁) (h₂ : LInv s₀' k s₂) :
    VG.AArch64.Taint.Agree (Taint.ofRegs [.x19, .x20, .x21, .x22, .x23, .x24]) s₁ s₂ := by
  refine agree_of (by rw [h₁.sp, h₂.sp, pub_sp hq]) fun r hr => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [h₁.x19, h₂.x19, pub_W hq]
  · rw [h₁.x20, h₂.x20, pub_x1 hq]
  · rw [h₁.x21, h₂.x21, pub_St hq]
  · rw [h₁.x22, h₂.x22, pub_Dp hq]
  · rw [h₁.x23, h₂.x23, pub_N hq]
  · rw [h₁.x24, h₂.x24, pub_S hq]

end

/-! ## One block -/

/-- What is known between the code before the call and the call. -/
structure Mid (s₀ : State) (k : Nat) (s : State) : Prop where
  pre : CallPre s (W s₀) (S s₀ + BitVec.ofNat 64 2048) (St s₀) (S s₀) (R s₀)
  x22 : s.gpr .x22 = Dp s₀ + BitVec.ofNat 64 (16 * k)
  x23 : s.gpr .x23 = BitVec.ofNat 64 (N s₀ - k)
  sp : s.sp = s₀.sp

theorem bodyMid_wp {s₀ : State} (hp : UPre s₀) {k : Nat} (hk : k < N s₀) {s : State} (h : LInv s₀ k s) :
    WP isa (.block (chainIn ++ updArgs)) s (Mid s₀ k) :=
  WP.mono (bodyA_wp hp hk h) fun _ hb =>
    ⟨hb.pre, by rw [hb.saved .x22 (by simp [preserved]), h.x22],
      by rw [hb.saved .x23 (by simp [preserved]), h.x23], by rw [hb.sp, h.sp]⟩

/-- What is known after the call. -/
structure After (s₀ : State) (k : Nat) (s : State) : Prop where
  x22 : s.gpr .x22 = Dp s₀ + BitVec.ofNat 64 (16 * k)
  x23 : s.gpr .x23 = BitVec.ofNat 64 (N s₀ - k)
  sp : s.sp = s₀.sp

theorem body_ct (v : Ctr32Impl) {s₀ s₀' : State} (hp : UPre s₀) (hp' : UPre s₀')
    (hq : updateAArch64.pub s₀ s₀') (k : Nat) :
    RelCT isa (fun s₁ s₂ => k < N s₀ ∧ LInv s₀ k s₁ ∧ LInv s₀' k s₂) (body v.callee) fun _ _ => True := by
  obtain ⟨_, hA⟩ : ∃ h, (taint.check (Taint.ofRegs [.x19, .x20, .x21, .x22, .x23, .x24])
      (.block (chainIn ++ updArgs)) h).isSome = true := ⟨_, by taint_decide⟩
  obtain ⟨_, hB⟩ : ∃ h, (taint.check (Taint.ofRegs [.x22, .x23]) (.block advance) h).isSome = true :=
    ⟨_, by taint_decide⟩
  have a := (RelCT.taint (A := taint) (P := fun s₁ s₂ => k < N s₀ ∧ LInv s₀ k s₁ ∧ LInv s₀' k s₂) _
    (fun _ _ h => LInv.agree hq h.2.1 h.2.2) hA).wp
    (F₁ := Mid s₀ k) (F₂ := Mid s₀' k) fun _ _ h =>
      ⟨bodyMid_wp hp h.1 h.2.1, bodyMid_wp hp' (by rw [← pub_N hq]; exact h.1) h.2.2⟩
  have c := (ctr_rel v (P := fun s₁ s₂ => Mid s₀ k s₁ ∧ Mid s₀' k s₂) fun s₁ s₂ h =>
      ⟨h.1.pre, by rw [pub_W hq, pub_S hq, pub_St hq, pub_R hq]; exact h.2.pre,
        by rw [h.1.sp, h.2.sp, pub_sp hq]⟩).wp
    (F₁ := After s₀ k) (F₂ := After s₀' k) fun s₁ s₂ h =>
      ⟨WP.mono (ctr_call v h.1.pre) fun _ hc =>
        ⟨by rw [hc.saved .x22 (by simp [preserved]) (by decide), h.1.x22],
          by rw [hc.saved .x23 (by simp [preserved]) (by decide), h.1.x23], by rw [hc.sp, h.1.sp]⟩,
       WP.mono (ctr_call v h.2.pre) fun _ hc =>
        ⟨by rw [hc.saved .x22 (by simp [preserved]) (by decide), h.2.x22],
          by rw [hc.saved .x23 (by simp [preserved]) (by decide), h.2.x23], by rw [hc.sp, h.2.sp]⟩⟩
  have b := RelCT.taint (A := taint) (P := fun s₁ s₂ => After s₀ k s₁ ∧ After s₀' k s₂) _
    (fun s₁ s₂ h => agree_of (by rw [h.1.sp, h.2.sp, pub_sp hq]) fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · rw [h.1.x22, h.2.x22, pub_Dp hq]
      · rw [h.1.x23, h.2.x23, pub_N hq]) hB
  exact (a.mono (fun _ _ h => h) fun _ _ h => h.2).seq
    ((c.mono (fun _ _ h => h) fun _ _ h => h.2).seq b)

/-! ## The loop -/

/-- The loop's relation, with the number of iterations left. -/
def LRel (s₀ s₀' : State) (n : Nat) (s₁ s₂ : State) : Prop :=
  ∃ k, n = N s₀ - k ∧ k < N s₀ ∧ LInv s₀ k s₁ ∧ LInv s₀' k s₂

theorem loop_ct (v : Ctr32Impl) {s₀ s₀' : State} (hp : UPre s₀) (hp' : UPre s₀')
    (hq : updateAArch64.pub s₀ s₀') (n : Nat) :
    RelCT isa (LRel s₀ s₀' n) (.loop (body v.callee) (.nonzero .x .x23))
      fun s₁ s₂ => LInv s₀ (N s₀) s₁ ∧ LInv s₀' (N s₀') s₂ := by
  refine RelCT.loop (M := isa) (LRel s₀ s₀') (fun n => ?_) n
  have hN := pub_N hq
  refine (RelCT.exists_ fun k => ?_).mono (fun s₁ s₂ (h : LRel s₀ s₀' n s₁ s₂) => h) fun _ _ h => h
  by_cases hn : n = N s₀ - k
  swap
  · exact RelCT.of_false fun _ _ h => hn h.1
  subst hn
  by_cases hk : k < N s₀
  swap
  · exact RelCT.of_false fun _ _ h => hk h.2.1
  have ct := (body_ct v hp hp' hq k).wp
    (F₁ := LInv s₀ (k + 1)) (F₂ := LInv s₀' (k + 1))
    fun _ _ h => ⟨body_ok v hp h.1 h.2.1, body_ok v hp' (by rw [← hN]; exact h.1) h.2.2⟩
  refine ct.mono (fun _ _ h => h.2) fun s₁ s₂ ⟨_, l₁, l₂⟩ => ?_
  have hb : N s₀ < 2 ^ 64 := (s₀.gpr .x4).isLt
  have e₁ := eval_x23 (x := N s₀ - (k + 1)) (by omega_using [hb]) l₁.x23
  have e₂ := eval_x23 (x := N s₀ - (k + 1)) (by omega_using [hb]) (by rw [l₂.x23, ← hN])
  refine ⟨by rw [e₁, e₂], fun hf => ?_, fun ht => ?_⟩
  · rw [e₁] at hf
    have h0 : N s₀ = k + 1 := by
      have : N s₀ - (k + 1) = 0 := by simpa using hf
      omega_using [hk, this]
    exact ⟨h0 ▸ l₁, by rw [← hN, h0]; exact l₂⟩
  · rw [e₁] at ht
    have h0 : N s₀ - (k + 1) ≠ 0 := by simpa using ht
    exact ⟨N s₀ - (k + 1), by omega_using [hk], k + 1, rfl, by omega_using [h0], l₁, l₂⟩

/-! ## The whole function -/

theorem update_rel (v : Ctr32Impl) {s₀ s₀' : State} (h0 : updateAArch64.pre s₀)
    (h0' : updateAArch64.pre s₀') (hq : updateAArch64.pub s₀ s₀') :
    RelCT isa (fun a b => a = s₀ ∧ b = s₀') (update v.callee) fun _ _ => True := by
  have hp := UPre.of h0
  have hp' := UPre.of h0'
  have hN := pub_N hq
  have hb : N s₀ < 2 ^ 64 := (s₀.gpr .x4).isLt
  obtain ⟨_, hpro⟩ : ∃ h, (taint.check (Taint.ofRegs [.x0, .x1, .x2, .x3, .x4, .x5])
      (.block (save ++ setup)) h).isSome = true := ⟨_, by taint_decide⟩
  obtain ⟨_, hepi⟩ : ∃ h, (taint.check (Taint.ofRegs [.x24]) (.block restore) h).isSome = true :=
    ⟨_, by taint_decide⟩
  obtain ⟨_, hnil⟩ : ∃ h, (taint.check (Taint.ofRegs []) (.block []) h).isSome = true :=
    ⟨_, by taint_decide⟩
  have pro := (RelCT.taint (A := taint) (P := fun a b => a = s₀ ∧ b = s₀') _
    (fun a b h => by
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hq
      refine agree_of h7 fun r hr => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> with_reducible assumption) hpro).wp
    (F₁ := LInv s₀ 0) (F₂ := LInv s₀' 0)
    fun a b h => by obtain ⟨rfl, rfl⟩ := h; exact ⟨prologue_wp hp, prologue_wp hp'⟩
  have ev {k : Nat} {s : State} (h : LInv s₀ 0 s) :
      isa.eval (.zero .x .x23) s = some (decide (N s₀ = 0)) :=
    eval_zero_x23 hb (by rw [h.x23]; rfl)
  have ev' {s : State} (h : LInv s₀' 0 s) : isa.eval (.zero .x .x23) s = some (decide (N s₀ = 0)) :=
    eval_zero_x23 hb (by rw [h.x23, ← hN]; rfl)
  have nil := RelCT.taint (A := taint)
    (P := fun a b => (LInv s₀ 0 a ∧ LInv s₀' 0 b) ∧ isa.eval (.zero .x .x23) a = some true) _
    (fun a b h => agree_of (by rw [h.1.1.sp, h.1.2.sp, pub_sp hq]) fun r hr => by simp at hr) hnil
  have mid : RelCT isa (fun a b => LInv s₀ 0 a ∧ LInv s₀' 0 b)
      (.ite (.zero .x .x23) (.block []) (.loop (body v.callee) (.nonzero .x .x23)))
      (fun a b => LInv s₀ (N s₀) a ∧ LInv s₀' (N s₀') b) := by
    refine RelCT.ite (fun a b h => by rw [ev (k := 0) h.1, ev' h.2]) ?_ ?_
    · refine (nil.wp (F₁ := LInv s₀ (N s₀)) (F₂ := LInv s₀' (N s₀')) fun a b h => ?_).mono
        (fun _ _ h => h) fun _ _ h => h.2
      have h0 : N s₀ = 0 := by
        have := h.2; rw [ev (k := 0) h.1.1] at this; simpa using this
      exact ⟨WP.block_nil (h0 ▸ h.1.1), WP.block_nil (by rw [← hN, h0]; exact h.1.2)⟩
    · refine (loop_ct v hp hp' hq (N s₀ - 0)).mono (fun a b h => ⟨0, rfl, ?_, h.1.1, h.1.2⟩)
        fun _ _ h => h
      have := h.2; rw [ev (k := 0) h.1.1] at this
      have : N s₀ ≠ 0 := by simpa using this
      omega_using [this]
  have epi := RelCT.taint (A := taint) (P := fun a b => LInv s₀ (N s₀) a ∧ LInv s₀' (N s₀') b) _
    (fun a b h => agree_of (by rw [h.1.sp, h.2.sp, pub_sp hq]) fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      subst hr; rw [h.1.x24, h.2.x24, pub_S hq]) hepi
  exact (pro.mono (fun _ _ h => h) fun _ _ h => h.2).seq (mid.seq epi)

theorem update_ct (v : Ctr32Impl) :
    ConstantTime isa updateAArch64.pre updateAArch64.pub (update v.callee) :=
  fun _ _ _ _ _ _ h₁ h₂ hq e₁ e₂ => (update_rel v h₁ h₂ hq _ _ _ _ _ _ ⟨rfl, rfl⟩ e₁ e₂).1

end VG.Proof.CmacAes.AArch64

end

/-! ## CmacAes.AArch64.Verified -/

@[expose] public section

section

/-!
# AES-CMAC on AArch64: `vg_cmac_aes_subkeys` is constant time

The code before the call and after it is checked by the taint analysis, from
the registers the correctness proof pins (the arguments, then `x19` and
`x20`); the call of `vg_aes_ctr32` is constant time by its own proof
(`ctr_rel`).
-/

namespace VG.Proof.CmacAes.AArch64

open VG VG.AArch64 VG.Impl.CmacAes.AArch64
open VG.Proof.Aes.AArch64 (Ctr32Impl)

/-- What is known between the code before the call and the call. -/
structure SMid (n : Nat) (s₀ : State) (W K S : Addr) (R : Nat) (s : State) : Prop where
  pre : CallPre s W S K (S + BitVec.ofNat 64 128) R n
  x19 : s.gpr .x19 = K
  x20 : s.gpr .x20 = S
  sp : s.sp = s₀.sp

theorem smid_wp {n : Nat} {s₀ : State} {W K S : Addr} {R : Nat} (hp : SPre n s₀ W K S R) :
    WP isa (.block subkeysPre) s₀ (SMid n s₀ W K S R) := by
  have sw := hp.scr_wrap
  have kw := hp.k_wrap
  have inS (d : Nat) (h : d + 8 ≤ 128 + n) : InRegions s₀.wr (s₀.gpr .x3 + BitVec.ofNat 64 d) 8 := by
    rw [hp.wr, hp.x3]; exact in_rw (r := ⟨S, 128 + n⟩) (by simp) (Offset.contains_base _ h (by omega_using [h, sw]))
  have inK (d : Nat) (h : d + 8 ≤ 32) : InRegions s₀.wr (s₀.gpr .x2 + BitVec.ofNat 64 d) 8 := by
    rw [hp.wr, hp.x2]; exact in_rw (r := ⟨K, 32⟩) (by simp) (Offset.contains_base _ h (by omega_using [h]))
  obtain ⟨s₁, run₁, x0₁, x1₁, x2₁, x3₁, x4₁, x5₁, x19₁, x20₁, _, sp₁, mem₁, rd₁, wr₁⟩ :=
    subkeysPre_ok s₀ (inS _ (by omega)) (inS _ (by omega)) (inS _ (by omega)) (inS _ (by omega))
      (inS _ (by omega)) (inK _ (by decide)) (inK _ (by decide))
  exact WP.of_runBlock ⟨s₁, run₁,
    callPre_of hp x0₁ x1₁ x2₁ x3₁ x4₁ x5₁ mem₁ rd₁ wr₁, by rw [x19₁, hp.x2], by rw [x20₁, hp.x3], sp₁⟩

theorem subkeys_rel (v : Ctr32Impl) {s₀ s₀' : State} (h0 : (subkeysAArch64With v.scratch).pre s₀)
    (h0' : (subkeysAArch64With v.scratch).pre s₀') (hq : (subkeysAArch64With v.scratch).pub s₀ s₀') :
    RelCT isa (fun a b => a = s₀ ∧ b = s₀') (subkeys v.callee) fun _ _ => True := by
  obtain ⟨q1, q2, q3, q4, q5⟩ := hq
  have hp := SPre.of h0
  have hp' : SPre v.scratch s₀' (s₀.gpr .x0) (s₀.gpr .x2) (s₀.gpr .x3) (s₀.gpr .x1).toNat := by
    rw [q1, q2, q3, q4]; exact SPre.of h0'
  obtain ⟨_, hA⟩ : ∃ h, (taint.check (Taint.ofRegs [.x0, .x1, .x2, .x3]) (.block subkeysPre) h).isSome =
      true := ⟨_, by taint_decide⟩
  obtain ⟨_, hB⟩ : ∃ h, (taint.check (Taint.ofRegs [.x19, .x20]) (.block subkeysPost) h).isSome = true :=
    ⟨_, by taint_decide⟩
  have a := (RelCT.taint (A := taint) (P := fun a b => a = s₀ ∧ b = s₀') _
    (fun a b h => by
      obtain ⟨rfl, rfl⟩ := h
      refine agree_of q5 fun r hr => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl <;> with_reducible assumption) hA).wp
    (F₁ := SMid v.scratch s₀ _ _ _ _) (F₂ := SMid v.scratch s₀' _ _ _ _) fun a b h => by
      obtain ⟨rfl, rfl⟩ := h; exact ⟨smid_wp hp, smid_wp hp'⟩
  have c := (ctr_relW v (P := fun s₁ s₂ =>
      SMid v.scratch s₀ (s₀.gpr .x0) (s₀.gpr .x2) (s₀.gpr .x3) (s₀.gpr .x1).toNat s₁ ∧
      SMid v.scratch s₀' (s₀.gpr .x0) (s₀.gpr .x2) (s₀.gpr .x3) (s₀.gpr .x1).toNat s₂) fun s₁ s₂ h =>
      ⟨h.1.pre, h.2.pre, by rw [h.1.sp, h.2.sp, q5]⟩).wp
    (F₁ := fun (s : State) => s.gpr .x19 = s₀.gpr .x2 ∧ s.gpr .x20 = s₀.gpr .x3 ∧ s.sp = s₀.sp)
    (F₂ := fun (s : State) => s.gpr .x19 = s₀.gpr .x2 ∧ s.gpr .x20 = s₀.gpr .x3 ∧ s.sp = s₀'.sp)
    fun s₁ s₂ h =>
      ⟨WP.mono (ctr_callW v h.1.pre) fun _ hc =>
        ⟨by rw [hc.saved .x19 (by simp [preserved]) (by decide), h.1.x19],
          by rw [hc.saved .x20 (by simp [preserved]) (by decide), h.1.x20], by rw [hc.sp, h.1.sp]⟩,
       WP.mono (ctr_callW v h.2.pre) fun _ hc =>
        ⟨by rw [hc.saved .x19 (by simp [preserved]) (by decide), h.2.x19],
          by rw [hc.saved .x20 (by simp [preserved]) (by decide), h.2.x20], by rw [hc.sp, h.2.sp]⟩⟩
  have b := RelCT.taint (A := taint)
    (P := fun s₁ s₂ => (s₁.gpr .x19 = s₀.gpr .x2 ∧ s₁.gpr .x20 = s₀.gpr .x3 ∧ s₁.sp = s₀.sp) ∧
      (s₂.gpr .x19 = s₀.gpr .x2 ∧ s₂.gpr .x20 = s₀.gpr .x3 ∧ s₂.sp = s₀'.sp)) _
    (fun s₁ s₂ h => agree_of (by rw [h.1.2.2, h.2.2.2, q5]) fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · rw [h.1.1, h.2.1]
      · rw [h.1.2.1, h.2.2.1]) hB
  exact (a.mono (fun _ _ h => h) fun _ _ h => h.2).seq
    ((c.mono (fun _ _ h => h) fun _ _ h => h.2).seq b)

theorem subkeys_ct (v : Ctr32Impl) :
    ConstantTime isa (subkeysAArch64With v.scratch).pre (subkeysAArch64With v.scratch).pub (subkeys v.callee) :=
  fun _ _ _ _ _ _ h₁ h₂ hq e₁ e₂ => (subkeys_rel v h₁ h₂ hq _ _ _ _ _ _ ⟨rfl, rfl⟩ e₁ e₂).1

end VG.Proof.CmacAes.AArch64

end

section

/-!
# AES-CMAC on AArch64: `vg_cmac_aes_finalize` is constant time

The code before the call is checked by the taint analysis (its branches and
the copy loop depend only on `last_len`), the call of `vg_aes_ctr32` is
constant time by its own proof (`ctr_rel`), its arguments pinned by the
correctness proof (`FMid`), and the restore after it by the taint analysis
again, from `x19` (the scratch buffer).
-/

namespace VG.Proof.CmacAes.AArch64

open VG VG.AArch64 VG.Impl.CmacAes.AArch64
open VG.Proof.Aes.AArch64 (Ctr32Impl)

theorem finalize_rel (v : Ctr32Impl) {s₀ s₀' : State} (h0 : (finalizeAArch64With v.scratch).pre s₀)
    (h0' : (finalizeAArch64With v.scratch).pre s₀') (hq : (finalizeAArch64With v.scratch).pub s₀ s₀') :
    RelCT isa (fun a b => a = s₀ ∧ b = s₀') (finalize v.callee) fun _ _ => True := by
  obtain ⟨q1, q2, q3, q4, q5, q6, q7⟩ := hq
  have hp := FPre.of h0
  have hp' : FPre s₀' (s₀.gpr .x0) (s₀.gpr .x2) (s₀.gpr .x3) (s₀.gpr .x5) (s₀.gpr .x4).toNat
      (s₀.gpr .x1).toNat v.scratch := by
    rw [q1, q2, q3, q4, q5, q6]; exact FPre.of h0'
  obtain ⟨_, hA⟩ : ∃ h, (taint.check (Taint.ofRegs [.x0, .x1, .x2, .x3, .x4, .x5]) finPre h).isSome =
      true := ⟨_, by taint_decide⟩
  obtain ⟨_, hB⟩ : ∃ h, (taint.check (Taint.ofRegs [.x19])
      (.block [.ldr .x .x30 .x19 24, .ldr .x .x19 .x19 16]) h).isSome = true := ⟨_, by taint_decide⟩
  have a := (RelCT.taint (A := taint) (P := fun a b => a = s₀ ∧ b = s₀') _
    (fun a b h => by
      obtain ⟨rfl, rfl⟩ := h
      refine agree_of q7 fun r hr => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> with_reducible assumption) hA).wp
    (F₁ := FMid s₀ _ _ _ _ _ _ _) (F₂ := FMid s₀' _ _ _ _ _ _ _) fun a b h => by
      obtain ⟨rfl, rfl⟩ := h; exact ⟨finPre_wp hp, finPre_wp hp'⟩
  have c := (ctr_relW v (P := fun s₁ s₂ =>
      FMid s₀ (s₀.gpr .x0) (s₀.gpr .x2) (s₀.gpr .x3) (s₀.gpr .x5) (s₀.gpr .x4).toNat (s₀.gpr .x1).toNat
        v.scratch s₁ ∧
      FMid s₀' (s₀.gpr .x0) (s₀.gpr .x2) (s₀.gpr .x3) (s₀.gpr .x5) (s₀.gpr .x4).toNat (s₀.gpr .x1).toNat
        v.scratch s₂)
    fun s₁ s₂ h => ⟨h.1.pre, h.2.pre, by rw [h.1.sp, h.2.sp, q7]⟩).wp
    (F₁ := fun (s : State) => s.gpr .x19 = s₀.gpr .x5 ∧ s.sp = s₀.sp)
    (F₂ := fun (s : State) => s.gpr .x19 = s₀.gpr .x5 ∧ s.sp = s₀'.sp) fun s₁ s₂ h =>
      ⟨WP.mono (ctr_callW v h.1.pre) fun _ hc =>
        ⟨by rw [hc.saved .x19 (by simp [preserved]) (by decide), h.1.x19], by rw [hc.sp, h.1.sp]⟩,
       WP.mono (ctr_callW v h.2.pre) fun _ hc =>
        ⟨by rw [hc.saved .x19 (by simp [preserved]) (by decide), h.2.x19], by rw [hc.sp, h.2.sp]⟩⟩
  have b := RelCT.taint (A := taint)
    (P := fun s₁ s₂ => (s₁.gpr .x19 = s₀.gpr .x5 ∧ s₁.sp = s₀.sp) ∧ (s₂.gpr .x19 = s₀.gpr .x5 ∧ s₂.sp = s₀'.sp)) _
    (fun s₁ s₂ h => agree_of (by rw [h.1.2, h.2.2, q7]) fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      subst hr; rw [h.1.1, h.2.1]) hB
  exact (a.mono (fun _ _ h => h) fun _ _ h => h.2).seq
    ((c.mono (fun _ _ h => h) fun _ _ h => h.2).seq b)

theorem finalize_ct (v : Ctr32Impl) :
    ConstantTime isa (finalizeAArch64With v.scratch).pre (finalizeAArch64With v.scratch).pub (finalize v.callee) :=
  fun _ _ _ _ _ _ h₁ h₂ hq e₁ e₂ => (finalize_rel v h₁ h₂ hq _ _ _ _ _ _ ⟨rfl, rfl⟩ e₁ e₂).1

end VG.Proof.CmacAes.AArch64

end

/-!
# AES-CMAC on AArch64: `Verified`

Correctness and constant time (for any implementation `v` of `vg_aes_ctr32`),
a state satisfying each precondition, and the shared contracts of
`Spec/Cmac/Contract.lean` (with no stack: the calls keep the return address in
`x30`, which each function saves in the scratch buffer).
-/

namespace VG.Proof.CmacAes.AArch64

open VG VG.AArch64 VG.Impl.CmacAes.AArch64
open VG.Proof.Aes.AArch64 (Ctr32Impl)

theorem update_keepsV (v : Ctr32Impl) : (update v.callee).allInstrs keepsV = true := by
  simp only [update, body, Code.allInstrs, v.keepsV]; decide +kernel

theorem subkeys_keepsV (v : Ctr32Impl) : (subkeys v.callee).allInstrs keepsV = true := by
  simp only [subkeys, Code.allInstrs, v.keepsV]; decide +kernel

theorem finalize_keepsV (v : Ctr32Impl) : (finalize v.callee).allInstrs keepsV = true := by
  simp only [finalize, finPre, partialBlock, copy, Code.allInstrs, v.keepsV]; decide +kernel

theorem update_correct (v : Ctr32Impl) (s : State) (hs : updateAArch64.pre s) :
    ∃ t s', Exec isa (update v.callee) s t s' ∧ abiPreserved s s' ∧ updateAArch64.post s s' :=
  WP.withPreservedV (update_wp v hs) (update_keepsV v)

theorem subkeys_correct (v : Ctr32Impl) (s : State) (hs : (subkeysAArch64With v.scratch).pre s) :
    ∃ t s', Exec isa (subkeys v.callee) s t s' ∧ abiPreserved s s' ∧ (subkeysAArch64With v.scratch).post s s' :=
  WP.withPreservedV (subkeys_wp v hs) (subkeys_keepsV v)

theorem finalize_correct (v : Ctr32Impl) (s : State) (hs : (finalizeAArch64With v.scratch).pre s) :
    ∃ t s', Exec isa (finalize v.callee) s t s' ∧ abiPreserved s s' ∧ (finalizeAArch64With v.scratch).post s s' :=
  WP.withPreservedV (finalize_wp v hs) (finalize_keepsV v)

end VG.Proof.CmacAes.AArch64

end

/-! The register-resident CMAC loop, proven against the existing shared
contract. Memory is unchanged until the final chaining value is stored. -/

@[expose] public section

namespace VG.Proof.CmacAes.AArch64.Aese
open VG VG.AArch64 VG.AArch64.RegUpd
open VG.Proof.Aes.AArch64.Aese
open VG.Impl.Aes.AArch64.Aese (kreg aes)
open VG.Impl.CmacAes.AArch64.Aese

abbrev schedule (s : State) := Spec.Aes.bytesAt s.mem (W s) (16 * (R s + 1))
def bytes (v : BitVec 128) : List Byte := (st v).toList

theorem bytes_read (m : Mem) (p : Addr) : bytes (m.readW p 128) = Spec.Aes.bytesAt m p 16 := by
  apply List.ext_getElem
  · simp [bytes, Spec.Aes.bytesAt]
  · intro i hi hj
    simpa [bytes, st, Spec.Aes.bytesAt] using vbyte_readW m p (i := i) (by simpa [bytes] using hi)

theorem bytes_xor (a b : BitVec 128) : bytes (a ^^^ b) = Spec.Cmac.xor (bytes a) (bytes b) := by
  apply List.ext_getElem
  · simp [bytes, Spec.Cmac.xor]
  · intro i hi hj
    simpa [bytes, st, Spec.Cmac.xor] using vbyte_xor a b i

theorem state_bytes (v : BitVec 128) : (Vector.ofFn fun i : Fin 16 => (bytes v).getD i 0) = st v := by
  apply st_ext
  intro i hi
  simp [bytes, Vector.getD, hi]

structure PlainInv (s₀ : State) (k : Nat) (s : State) : Prop where
  keys : Keys (R s₀) (schedule s₀) s
  x2 : s.gpr .x2 = St s₀
  x3 : s.gpr .x3 = Dp s₀ + BitVec.ofNat 64 (16 * k)
  x4 : s.gpr .x4 = BitVec.ofNat 64 (N s₀ - k)
  mem : s.mem = s₀.mem
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr
  state : bytes (s.v .v0) = Spec.Cmac.chain (ciph s₀) (Spec.Aes.bytesAt s₀.mem (St s₀) 16) ((blks s₀).take k)

theorem key_in {n : Nat} {s₀ : State} (hp : UPreW n s₀) {o : Nat} (h : o + 16 ≤ 240) :
    InRegions (s₀.rd ++ s₀.wr) (W s₀ + BitVec.ofNat 64 o) 16 :=
  ⟨schR s₀, by rw [hp.rd]; simp, Offset.contains_base _ h (by omega_arith)⟩

theorem setupKeys_ok {n : Nat} {s₀ : State} (hp : UPreW n s₀) : WP isa (.block setupKeys) s₀ (PlainInv s₀ 0) := by
  have hR := hp.rounds
  have hx1 := x1_ofNat s₀
  rw [setupKeys, WP.block_append_iff]
  refine WP.mono (loads_ok s₀ (fun j hj => key_in hp (by omega_arith)) 13 (Nat.le_refl _))
    fun s₁ ⟨e₁, f₁⟩ => ?_
  have g : ∀ r, s₁.gpr r = s₀.gpr r := fun r => f₁.gpr r (by simp)
  have e9 : s₁.gpr .x0 + s₁.gpr .x1 <<< 4 = W s₀ + BitVec.ofNat 64 (16 * R s₀) := by
    rw [g, g, VG.Proof.Aes.AArch64.shl4]
  have e9' : W s₀ + BitVec.ofNat 64 (16 * R s₀) - BitVec.ofNat 64 16 =
      W s₀ + BitVec.ofNat 64 (16 * (R s₀ - 1)) := by
    rw [Offset.add_ofNat_sub _ (by omega_arith), show 16 * R s₀ - 16 = 16 * (R s₀ - 1) by omega_arith]
  have rdwr : s₁.rd ++ s₁.wr = s₀.rd ++ s₀.wr := by rw [f₁.rd, f₁.wr]
  rw [WP.block_cons_iff]; refine ⟨_, exec_lsl_x (sh := 4) (by decide), ?_⟩
  rw [WP.block_cons_iff]; refine ⟨_, exec_add, ?_⟩
  rw [WP.block_cons_iff]; refine ⟨_, exec_ldrq (off := 0) (by decide) (by
    simp only [State.write, State.read, ite_true, reduceCtorEq, ite_false, BitVec.setWidth_eq, e9,
      BitVec.add_zero, rdwr]
    exact key_in hp (by omega_arith)), ?_⟩
  rw [WP.block_cons_iff]; refine ⟨_, exec_subImm_x (imm := 16) (by decide), ?_⟩
  rw [WP.block_cons_iff]; refine ⟨_, exec_ldrq (off := 0) (by decide) (by
    simp only [State.setV, State.write, State.read, ite_true, reduceCtorEq, ite_false,
      BitVec.setWidth_eq, e9, e9', BitVec.add_zero, rdwr]
    exact key_in hp (by omega_arith)), ?_⟩
  rw [WP.block_cons_iff]; refine ⟨_, exec_subImm_x (imm := 10) (by decide), ?_⟩
  rw [WP.block_cons_iff]; refine ⟨_, exec_subImm_x (imm := 12) (by decide), ?_⟩
  rw [WP.block_cons_iff]; refine ⟨_, exec_ldrq (off := 0) (by decide) (by
    simp only [State.setV, State.write, reduceCtorEq, ite_false, BitVec.add_zero, rdwr, g]
    exact ⟨stR s₀, by rw [hp.wr]; simp, Region.contains_self _ _⟩), WP.block_nil ?_⟩
  have hL : ∀ j, j ≤ R s₀ → 16 * j + 16 ≤ 16 * (R s₀ + 1) := fun j hj => by omega_arith
  refine ⟨⟨hR, fun j hj => ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, f₁.rd, f₁.wr, ?_⟩
  · simp only [State.setV, State.write, (kreg_ne j).1, (kreg_ne j).2, ite_false,
      show kreg j ≠ .v0 by unfold kreg; split <;> decide]
    rw [e₁ j (by omega_arith)]
    exact keyIs_readW _ _ (hL j (by omega_arith))
  · simp only [State.setV, State.write, State.read, ite_true, reduceCtorEq, ite_false,
      BitVec.setWidth_eq, e9, e9', BitVec.add_zero, f₁.mem]
    exact keyIs_readW _ _ (hL _ (by omega_arith))
  · simp only [State.setV, State.write, State.read, ite_true, reduceCtorEq, ite_false,
      BitVec.setWidth_eq, e9, BitVec.add_zero, f₁.mem]
    exact keyIs_readW _ _ (hL _ (Nat.le_refl _))
  · simp only [State.setV, State.write, State.read, ite_true, reduceCtorEq, ite_false, BitVec.setWidth_eq, g, hx1]; rfl
  · simp only [State.setV, State.write, State.read, ite_true, reduceCtorEq, ite_false, BitVec.setWidth_eq, g, hx1]; rfl
  · simp [State.setV, State.write, g]
  · simp [State.setV, State.write, g]
  · simp only [State.setV, State.write, reduceCtorEq, ite_false, g]
    exact x4_ofNat s₀
  · exact f₁.mem
  · simp only [State.setV, State.write, ite_true, reduceCtorEq, ite_false, g, BitVec.add_zero, f₁.mem]
    exact bytes_read _ _

structure Inv (s₀ : State) (k : Nat) (s : State) : Prop where
  keys : Keys (R s₀) (schedule s₀) s
  combo : s.v .v31 = s.v .v16 ^^^ s.v .v30
  x2 : s.gpr .x2 = St s₀
  x3 : s.gpr .x3 = Dp s₀ + BitVec.ofNat 64 (16 * k)
  x4 : s.gpr .x4 = BitVec.ofNat 64 (N s₀ - k)
  mem : s.mem = s₀.mem
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr
  state : bytes (s.v .v0 ^^^ s.v .v30) = Spec.Cmac.chain (ciph s₀)
    (Spec.Aes.bytesAt s₀.mem (St s₀) 16) ((blks s₀).take k)

theorem vframe_setV {rs : List VReg} {s t : State} (h : VFrame rs s t) {d : VReg} (hd : d ∈ rs)
    (x : BitVec 128) : VFrame rs s (t.setV d x) :=
  ⟨h.gpr, h.sp, h.mem, h.rd, h.wr, fun r hr => by
    rw [v_setV_of_ne (h := fun e => hr (by rw [e]; exact hd)), h.v r hr]⟩

theorem setup_ok {n : Nat} {s₀ : State} (hp : UPreW n s₀) : WP isa (.block setup) s₀ (Inv s₀ 0) := by
  rw [setup, WP.block_append_iff]
  refine WP.mono (setupKeys_ok hp) fun s h => ?_
  rw [fold, WP.block_cons_iff]
  refine ⟨_, rfl, ?_⟩
  rw [WP.block_cons_iff]
  refine ⟨_, rfl, WP.block_nil ?_⟩
  have vf : VFrame [.v0, .v31] s
      ((s.setV .v31 (s.v .v16 ^^^ s.v .v30)).setV .v0 (s.v .v0 ^^^ s.v .v30)) := by
    exact vframe_setV (vframe_setV (VFrame.refl _ s) (by decide) _) (by decide) _
  refine ⟨h.keys.of_frame vf ⟨by decide, by decide⟩, ?_, h.x2, h.x3, h.x4, h.mem, h.rd, h.wr, ?_⟩
  · simp [State.setV]
  · simpa [State.setV, BitVec.xor_assoc] using h.state

theorem exec_eor16 (s : State) (d n m : VReg) :
    exec (.vop (.logic .eor d n m)) s = some (s.setV d (s.v n ^^^ s.v m)) := rfl

theorem exec_aese (s : State) (d n : VReg) :
    exec (.vop (.aese d n)) s = some (s.setV d (aesMapBytes aesSbox (aesShiftRows (s.v d ^^^ s.v n)))) := rfl

theorem exec_aesmc (s : State) (d n : VReg) :
    exec (.vop (.aesmc d n)) s = some (s.setV d (aesMixColumns (s.v n))) := rfl

theorem folded_xor (a m k l : BitVec 128) :
    a ^^^ (m ^^^ (k ^^^ l)) = ((a ^^^ l) ^^^ m) ^^^ k := by
  ac_rfl

/-- The first full round: the input block, first round key and deferred
last round key are XORed before the chaining register is read. -/
theorem absorb_ok {nr : Nat} {w : List Byte} (s : State)
    (hin : InRegions (s.rd ++ s.wr) (s.gpr .x3 + BitVec.ofNat 64 0) 16)
    (hK : Keys nr w s) (hc : s.v .v31 = s.v .v16 ^^^ s.v .v30) :
    WP isa (.block absorb) s fun s' =>
      RInv [.v0] w (fun _ => st ((s.v .v0 ^^^ s.v .v30) ^^^ s.mem.readW (s.gpr .x3) 128)) 1 s' ∧
      VFrame [.v0, .v1] s s' := by
  rw [absorb, WP.block_cons_iff]
  refine ⟨_, exec_ldrq (by decide) hin, ?_⟩
  rw [WP.block_cons_iff]; refine ⟨_, exec_eor16 _ _ _ _, ?_⟩
  rw [WP.block_cons_iff]; refine ⟨_, exec_aese _ _ _, ?_⟩
  rw [WP.block_cons_iff]; refine ⟨_, exec_aesmc _ _ _, WP.block_nil ?_⟩
  refine ⟨?_, vframe_setV (vframe_setV (vframe_setV (vframe_setV (VFrame.refl _ s) (by decide) _)
    (by decide) _) (by decide) _) (by decide) _⟩
  intro b hb
  simp only [List.mem_singleton] at hb; subst hb
  simp only [State.setV, ite_true, reduceCtorEq, ite_false, BitVec.add_zero, hc]
  rw [folded_xor]
  exact round_st (hK.full 0 (by have := hK.rounds; omega_arith)) (rnds_zero w _).symm

theorem rounds_tail_ok {nr : Nat} {w : List Byte} {x : VReg → Spec.Aes.State} {s : State}
    (hK : Keys nr w s) (hI : RInv [.v0] w x 1 s) :
    ∀ k, k + 2 ≤ nr →
    WP isa (.block ((List.range k).flatMap fun j => VG.Impl.Aes.AArch64.Aese.rnd [.v0] (kreg (j + 1)))) s
      fun s' => RInv [.v0] w x (k + 1) s' ∧ VFrame [.v0] s s'
  | 0, _ => WP.block_nil ⟨hI, VFrame.refl _ _⟩
  | k + 1, hk => by
    rw [List.range_succ, List.flatMap_append, WP.block_append_iff]
    refine WP.mono (rounds_tail_ok hK hI k (by omega_arith)) fun s₁ ⟨hI₁, hf₁⟩ => ?_
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have br : BlockRegs [.v0] := ⟨by decide, by decide⟩
    exact WP.mono (round_ok br (j := k + 1) (by omega_arith) (hK.of_frame hf₁ br) hI₁)
      fun s' ⟨hI', hf'⟩ => ⟨hI', hf₁.trans hf'⟩

theorem folded_last_ok {nr : Nat} {w : List Byte} {x : VReg → Spec.Aes.State} {s : State}
    (hK : Keys nr w s) (hI : RInv [.v0] w x (nr - 1) s) :
    WP isa (.block [.vop (.aese .v0 .v29)]) s fun s' =>
      st (s'.v .v0 ^^^ s'.v .v30) = Spec.Aes.cipher nr w (x .v0) ∧ VFrame [.v0] s s' := by
  rw [WP.block_cons_iff]
  refine ⟨_, rfl, WP.block_nil ?_⟩
  refine ⟨?_, ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩⟩
  · simp only [State.setV, ite_true, reduceCtorEq, ite_false]
    exact last_st hK.k29 hK.k30 (hI .v0 (by simp))
  · intro r hr; simp only [List.mem_singleton] at hr
    simp [State.setV, hr]

theorem tail_ok {nr middle : Nat} {w : List Byte} {x : VReg → Spec.Aes.State} {s : State}
    (hK : Keys nr w s) (hI : RInv [.v0] w x 1 s) (hm : middle + 2 = nr) :
    WP isa (tail middle) s fun s' => st (s'.v .v0 ^^^ s'.v .v30) = Spec.Aes.cipher nr w (x .v0) ∧ VFrame [.v0] s s' := by
  have br : BlockRegs [.v0] := ⟨by decide, by decide⟩
  refine WP.seq (WP.mono (rounds_tail_ok hK hI middle (by omega_arith)) fun s₁ ⟨hI₁, hf₁⟩ => ?_)
  have hI' : RInv [.v0] w x (nr - 1) s₁ := by
    rwa [show middle + 1 = nr - 1 by omega_arith] at hI₁
  exact WP.mono (folded_last_ok (hK.of_frame hf₁ br) hI')
    fun s' ⟨hv, hf'⟩ => ⟨hv, hf₁.trans hf'⟩

theorem advance_ok (s : State) : WP isa (.block advance) s fun s' =>
    s'.gpr .x3 = s.gpr .x3 + 16 ∧ s'.gpr .x4 = s.gpr .x4 - 1 ∧
    Fr [.x3, .x4] [] s s' := by
  rw [advance, WP.block_cons_iff]
  refine ⟨_, exec_addImm_x (imm := 16) (by decide), ?_⟩
  rw [WP.block_cons_iff]
  refine ⟨_, exec_subImm_x (imm := 1) (by decide), WP.block_nil ?_⟩
  refine ⟨by simp [State.write, State.read], by simp [State.write, State.read],
    ⟨?_, fun _ _ => rfl, rfl, rfl, rfl, rfl⟩⟩
  intro r hr
  simp only [List.mem_cons, not_or] at hr
  simp [State.write, hr.1, hr.2]

theorem body_ok {n : Nat} {s₀ : State} (hp : UPreW n s₀) {middle : Nat} (hm : middle + 2 = R s₀) {k : Nat} (hk : k < N s₀) {s : State}
    (h : Inv s₀ k s) : WP isa (body middle) s (Inv s₀ (k + 1)) := by
  have hin : InRegions (s.rd ++ s.wr) (s.gpr .x3 + BitVec.ofNat 64 0) 16 := by
    rw [h.rd, h.wr, h.x3, BitVec.add_zero, hp.rd]
    exact ⟨dataR s₀, by simp, Offset.contains_base _ (by omega_arith) (by have := hp.data_wrap; omega_arith)⟩
  refine WP.seq (WP.mono (absorb_ok s hin h.keys h.combo) fun s₁ ⟨e₁, f₁⟩ => ?_)
  have br : BlockRegs [.v0, .v1] := ⟨by decide, by decide⟩
  refine WP.seq (WP.mono (tail_ok (h.keys.of_frame f₁ br) e₁ hm) fun s₂ ⟨e₂, f₂⟩ => ?_)
  refine WP.mono (advance_ok s₂) fun s₃ ⟨e3, e4, f₃⟩ => ?_
  have fv := f₁.trans (f₂.mono (by simp))
  have g : ∀ r, s₂.gpr r = s.gpr r := fun r => by rw [f₂.gpr, f₁.gpr]
  refine ⟨(h.keys.of_frame fv br).of_fr f₃ (by decide) (by decide) ⟨List.nodup_nil, by simp⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [f₃.v _ (by simp), f₃.v _ (by simp), f₃.v _ (by simp), fv.v _ (by decide), fv.v _ (by decide), fv.v _ (by decide)]
    exact h.combo
  · rw [f₃.gpr _ (by decide), g, h.x2]
  · rw [e3, g, h.x3]
    change Dp s₀ + BitVec.ofNat 64 (16 * k) + BitVec.ofNat 64 16 = _
    exact Offset.add_add_eq _ (by omega_arith)
  · rw [e4, g, h.x4]
    change BitVec.ofNat 64 (N s₀ - k) - BitVec.ofNat 64 1 = _
    rw [Offset.ofNat_sub_ofNat (by omega_arith)]
    congr 1
  · rw [f₃.mem, f₂.mem, f₁.mem, h.mem]
  · rw [f₃.rd, f₂.rd, f₁.rd, h.rd]
  · rw [f₃.wr, f₂.wr, f₁.wr, h.wr]
  · rw [show s₃.v .v0 = s₂.v .v0 from f₃.v _ (by simp),
      show s₃.v .v30 = s₂.v .v30 from f₃.v _ (by simp)]
    change (st (s₂.v .v0 ^^^ s₂.v .v30)).toList = _
    rw [e₂]
    rw [← state_bytes, bytes_xor, h.state, h.mem, h.x3, bytes_read,
      take_succ_blks s₀ hk, Proof.Cmac.chain_append, Proof.Cmac.chain_single]
    rfl

theorem eval_count {s : State} {n : Nat} (hn : n < 2 ^ 64)
    (h : s.gpr .x4 = BitVec.ofNat 64 n) :
    isa.eval (.nonzero .x .x4) s = some !decide (n = 0) := by
  show some (s.read .x .x4 != 0) = _
  rw [State.read, h, BitVec.setWidth_eq, ofNat_ne_zero hn]

theorem loop_ok {n : Nat} {s₀ : State} (hp : UPreW n s₀) {middle : Nat} (hm : middle + 2 = R s₀) {k : Nat} (hk : k < N s₀) {s : State}
    (h : Inv s₀ k s) : WP isa (.loop (body middle) (.nonzero .x .x4)) s (Inv s₀ (N s₀)) := by
  refine WP.loop (M := isa) (fun (n : Nat) (t : State) =>
    ∃ j, n = N s₀ - j ∧ j < N s₀ ∧ Inv s₀ j t) ?_ (N s₀ - k) s ⟨k, rfl, hk, h⟩
  rintro n s ⟨k, rfl, hk, h⟩
  refine WP.mono (body_ok hp hm hk h) fun s' h' => ?_
  have hN : N s₀ < 2 ^ 64 := (s₀.gpr .x4).isLt
  have ev := eval_count (n := N s₀ - (k + 1)) (by omega_arith) h'.x4
  by_cases hz : N s₀ - (k + 1) = 0
  · left
    refine ⟨by rw [ev]; simp [hz], ?_⟩
    rwa [show N s₀ = k + 1 by omega_arith]
  · right
    exact ⟨by rw [ev]; simp [hz], N s₀ - (k + 1), by omega_arith, k + 1, rfl, by omega_arith, h'⟩

theorem alignedLoop_ok {n : Nat} {s₀ : State} (hp : UPreW n s₀) {middle : Nat} (hm : middle + 2 = R s₀)
    {s : State} (hn : 0 < N s₀) (h : Inv s₀ 0 s) : WP isa (loop middle) s (Inv s₀ (N s₀)) := by
  refine WP.seq ?_
  rw [WP.block_cons_iff]
  exact ⟨_, rfl, WP.block_nil (loop_ok hp hm hn h)⟩

theorem loops_ok {n : Nat} {s₀ : State} (hp : UPreW n s₀) {s : State}
    (hn : 0 < N s₀) (h : Inv s₀ 0 s) : WP isa loops s (Inv s₀ (N s₀)) := by
  have hx6 := h.keys.x6
  have hx7 := h.keys.x7
  obtain h10 | h12 | h14 := h.keys.rounds
  · rw [h10] at hx6
    exact WP.ite true (by simp only [AArch64.eval, State.read, hx6]; decide)
      (fun _ => alignedLoop_ok hp (by omega_arith) hn h) (fun h => absurd h (by decide))
  · rw [h12] at hx6 hx7
    refine WP.ite false (by simp only [AArch64.eval, State.read, hx6]; decide)
      (fun h => absurd h (by decide)) fun _ => ?_
    exact WP.ite true (by simp only [AArch64.eval, State.read, hx7]; decide)
      (fun _ => alignedLoop_ok hp (by omega_arith) hn h) (fun h => absurd h (by decide))
  · rw [h14] at hx6 hx7
    refine WP.ite false (by simp only [AArch64.eval, State.read, hx6]; decide)
      (fun h => absurd h (by decide)) fun _ => ?_
    exact WP.ite false (by simp only [AArch64.eval, State.read, hx7]; decide)
      (fun h => absurd h (by decide)) (fun _ => alignedLoop_ok hp (by omega_arith) hn h)

theorem store_bytes (m : Mem) (p : Addr) (v : BitVec 128) :
    Spec.Aes.bytesAt (m.write p 16 v) p 16 = bytes v := by
  apply List.ext_getElem
  · simp [Spec.Aes.bytesAt, bytes]
  · intro i hi hj
    have hi' : i < 16 := by simpa [Spec.Aes.bytesAt] using hi
    simp only [Spec.Aes.bytesAt, List.getElem_map, List.getElem_range, bytes, Vector.getElem_toList, st, Vector.getElem_ofFn, vbyte]
    change (if (p + BitVec.ofNat 64 i - p).toNat < 16 then _ else _) = _
    rw [Mem.sub_ofNat_toNat p (by omega_arith), ite_eq_left hi']

theorem correct_wp {n : Nat} {s₀ : State} (hp : UPreW n s₀) : WP isa update s₀ (updateAArch64.post s₀) := by
  have ev : isa.eval (.zero .x .x4) s₀ = some (decide (N s₀ = 0)) := by
    show some (s₀.read .x .x4 == 0) = _
    rw [State.read, BitVec.setWidth_eq, x4_ofNat]
    have e := ofNat_ne_zero ((s₀.gpr .x4).isLt)
    rw [bne] at e
    cases hb : (BitVec.ofNat 64 (N s₀) == 0) <;> cases hd : decide (N s₀ = 0) <;> simp_all
  by_cases hn : N s₀ = 0
  · refine WP.ite true (by rw [ev]; simp [hn]) (fun _ => WP.block_nil ?_) (fun h => by cases h)
    simp [updateAArch64, Spec.Cmac.blocksAt, hn, Spec.Cmac.chain]
  · refine WP.ite false (by rw [ev]; simp [hn]) (fun h => by cases h) fun _ => ?_
    refine WP.seq (WP.mono (setup_ok hp) fun s₁ h₁ => ?_)
    refine WP.seq (WP.mono (loops_ok hp (by omega_arith) h₁) fun s₂ h₂ => ?_)
    rw [WP.block_cons_iff]
    refine ⟨_, rfl, ?_⟩
    rw [WP.block_cons_iff]
    refine ⟨_, exec_strq (off := 0) (by decide) (by
      simp only [State.setV]
      rw [h₂.wr, h₂.x2, BitVec.add_zero, hp.wr]
      exact ⟨stR s₀, by simp, Region.contains_self _ _⟩), WP.block_nil ?_⟩
    change Spec.Aes.bytesAt (s₂.mem.write (s₂.gpr .x2 + 0) 16 (s₂.v .v0 ^^^ s₂.v .v30)) (St s₀) 16 = _
    change Spec.Aes.bytesAt (s₂.mem.write (s₂.gpr .x2 + BitVec.ofNat 64 0) 16 (s₂.v .v0 ^^^ s₂.v .v30)) (St s₀) 16 = _
    rw [h₂.x2, BitVec.add_zero, store_bytes, h₂.state,
      List.take_of_length_le (by simp [Spec.Cmac.blocksAt])]

/-- Correct with any working space: the code uses none. -/
theorem correctW (n : Nat) (s : State) (hs : (updateAArch64With n).pre s) :
    ∃ t s', Exec isa update s t s' ∧ abiPreserved s s' ∧ (updateAArch64With n).post s s' := by
  obtain ⟨t, s', he, hq, hg⟩ := WP.gprs (rs := preserved) (correct_wp (UPreW.of hs))
    (by decide +kernel) (by decide +kernel)
  exact ⟨t, s', he, ⟨hg, Exec.sp he, Exec.preservedV he (by lit_decide)⟩, hq⟩

theorem correct (s : State) (hs : updateAArch64.pre s) :
    ∃ t s', Exec isa update s t s' ∧ abiPreserved s s' ∧ updateAArch64.post s s' := by
  rw [← updateAArch64With_2176] at hs ⊢; exact correctW 2176 s hs

theorem ctW (n : Nat) : ConstantTime isa (updateAArch64With n).pre (updateAArch64With n).pub update := by
  refine VG.Taint.constantTime (A := taint) (Taint.ofRegs [.x0, .x1, .x2, .x3, .x4, .x5])
    ?_ (by taint_decide)
  intro s₁ s₂ _ _ ⟨h1, h2, h3, h4, h5, h6, hsp⟩
  refine ⟨hsp, fun r hr => ?_⟩
  simp only [VG.AArch64.Taint.mem_ofRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> with_reducible assumption

theorem ct : ConstantTime isa updateAArch64.pre updateAArch64.pub update := by
  rw [← updateAArch64With_2176]; exact ctW 2176

end VG.Proof.CmacAes.AArch64.Aese

end

@[expose] public section

namespace VG.Proof.CmacAes.AArch64
open VG VG.AArch64
/-- The whole-block implementation used by streaming absorb. Every variant
has the existing CMAC update contract, so the buffering proof is shared. -/
structure UpdateImpl where
  callee : Impl.CmacAes.AArch64.Update
  noFrames : callee.code.noFrames = true
  ok : ∀ s, updateAArch64.pre s →
    ∃ t s', Exec isa callee.code s t s' ∧ abiPreserved s s' ∧ updateAArch64.post s s'
  ct : ConstantTime isa updateAArch64.pre updateAArch64.pub callee.code
  /-- The bytes of working space it needs: none, or `updateAArch64`'s.
  Streaming absorb allocates only these (`Stream/AArch64`), in a frame whose
  proofs take each size in turn. -/
  scratch : Nat
  scratch_ok : scratch = 0 ∨ scratch = 2176
  /-- `scratch` is what `Impl/` states of `callee`
  (`Impl.CmacAes.AArch64.Update.scratch`), from which the functions that call
  it size their frames. -/
  scratch_eq : callee.scratch = scratch
  okW : ∀ s, (updateAArch64With scratch).pre s →
    ∃ t s', Exec isa callee.code s t s' ∧ abiPreserved s s' ∧ (updateAArch64With scratch).post s s'
  ctW : ConstantTime isa (updateAArch64With scratch).pre (updateAArch64With scratch).pub callee.code
  keepsV : callee.code.allInstrs AArch64.keepsV = true
  suffix : String
  features : List String
  /-- `callee.code` writes, of the registers the calling convention does not
  preserve, only those `Impl/` states (`callee.clear`): what the cleanup of a
  function that calls it needs of it (`Scrub.scrubSide_union`). -/
  scrub : AArch64.Scrub.calleeSide callee.code callee.clear = true
  /-- The implementation of `vg_aes_ctr32` that goes with it, for callers
  that also run counter mode (AES-CCM, AES-SIV): the one it is built on, or
  for the chaining kept in registers, `vg_aes_ctr32_aes`. It needs the same
  CPU features. -/
  ctr : Proof.Aes.AArch64.Ctr32Impl
  ctrFeatures : ctr.features = features
  /-- Its counter-mode implementation needs no more working space than it does. -/
  ctrScratch : ctr.scratch ≤ scratch
  /-- With the frame records `recordCalls` adds, it calls functions only in frames that hold one, and
  so may code that calls it. -/
  calleeF : CallsFramed.Recordable callee.code false 1 := by calls_framed
  calleeFP : ∀ n, CallsFramed.PlainCall n callee.code .rust false := by intro _; calls_framed

attribute [instance] UpdateImpl.calleeF UpdateImpl.calleeFP

/-- `Impl.CmacAes.AArch64.update`'s own instructions write only the registers
`Impl/` states (`Impl.CmacAes.AArch64.updateOwn`): evaluated once, with code
that does nothing in the place of `vg_aes_ctr32`. -/
private theorem update_own :
    AArch64.Scrub.calleeSide (Impl.CmacAes.AArch64.update ⟨"", .block [], ⟨[], [], []⟩, 0⟩)
      Impl.CmacAes.AArch64.updateOwn = true := by
  kernel_rfl

/-- `Impl.CmacAes.AArch64.update` around an implementation of `vg_aes_ctr32`
that writes the registers `cl` writes its own and those. -/
theorem update_scrub {c : Impl.Aes.AArch64.Ctr32} {cl : Impl.Scrub.AArch64.Clear}
    (hc : AArch64.Scrub.calleeSide c.code cl = true) :
    AArch64.Scrub.calleeSide (Impl.CmacAes.AArch64.update c) (Impl.CmacAes.AArch64.updateOwn.union cl) = true := by
  have h0 := AArch64.Scrub.sideAll_union_left (b := cl) update_own
  have h1 := AArch64.Scrub.sideAll_union_right (a := Impl.CmacAes.AArch64.updateOwn) hc
  simp only [AArch64.Scrub.calleeSide, Impl.CmacAes.AArch64.update, Impl.CmacAes.AArch64.body,
    AArch64.Scrub.sideAll, Bool.and_eq_true] at h0 h1 ⊢
  simp only [h0, h1, and_self]

/-- The existing generic CMAC chaining loop, for any CTR implementation: it
writes its own registers and the CTR implementation's. -/
def UpdateImpl.ctr32 (v : Proof.Aes.AArch64.Ctr32Impl) : UpdateImpl where
  callee := ⟨"vg_cmac_aes_update" ++ v.suffix, Impl.CmacAes.AArch64.update v.callee,
    Impl.CmacAes.AArch64.updateOwn.union v.callee.clear, 2176⟩
  noFrames := by
    simp [Impl.CmacAes.AArch64.update, Impl.CmacAes.AArch64.body, Code.noFrames, v.noFrames]
  ok := update_correct v
  ct := update_ct v
  scratch := 2176
  scratch_ok := .inr rfl
  scratch_eq := rfl
  okW := by rw [updateAArch64With_2176]; exact update_correct v
  ctW := by rw [updateAArch64With_2176]; exact update_ct v
  keepsV := update_keepsV v
  suffix := v.suffix
  features := v.features
  scrub := update_scrub v.scrub
  ctr := v
  ctrFeatures := rfl
  ctrScratch := by rcases v.scratch_ok with h | h <;> rw [h] <;> decide

/-- Round keys and chaining value stay in registers across all blocks:
`vg_cmac_aes_update_aes`, faster than the chaining by calls of
`vg_aes_ctr32_aes` for any number of blocks. -/
def UpdateImpl.aese : UpdateImpl where
  callee := ⟨"vg_cmac_aes_update_aes", Impl.CmacAes.AArch64.Aese.update,
    ⟨[.x3, .x4, .x6, .x7, .x9],
      [.v0, .v1, .v16, .v17, .v18, .v19, .v20, .v21, .v22, .v23, .v24, .v25, .v26, .v27, .v28, .v29, .v30,
       .v31],
      []⟩, 0⟩
  noFrames := by decide +kernel
  ok := Aese.correct
  ct := Aese.ct
  scratch := 0
  scratch_ok := .inl rfl
  scratch_eq := rfl
  okW := Aese.correctW 0
  ctW := Aese.ctW 0
  keepsV := by decide +kernel
  suffix := "_aes"
  features := ["aes"]
  scrub := by lit_decide
  ctr := .aese
  ctrFeatures := rfl
  ctrScratch := Nat.le_refl _
end VG.Proof.CmacAes.AArch64
