module

public import VerifiedGarbage.Proof.SlhDsa.X86.Thash4Base
import VerifiedGarbage.Proof.MlKem.X86.Common
import VerifiedGarbage.Proof.MlKem.X86.SampleSetup
import VerifiedGarbage.Proof.Framework.X86.Wp
import VerifiedGarbage.Proof.Framework.Range
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega

/-!
# SLH-DSA on x86 (32-bit), `thash4`: a lane's context

While lane `k` is hashed (`LC`): the body's context, `esi` the lane, memory
changed since the push only in the outputs of the lanes before it and in
`work[0..712)` (the state and the permutation's working space), those
outputs written, and the lane's message intact. A doubleword stored in
`work` keeps it (`LC.store`). Zeroing the state (`zero_ok`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86.Thash4

open VG VG.X86 VG.X86.Wp
open VG.Proof.MlKem.X86 (P0 E0 frameR P0_esp P0_wr)
open VG.Spec.Sha3 (bytesAt stateAt shake256)
open VG.Proof.Sha3 (byteOf)

/-- The output regions of the lanes before `k`. -/
def outsR (n : Nat) (s₀ : State) (k : Nat) : List Region := (List.range k).map fun j => ⟨outAt n s₀ j, n⟩

/-- The state. -/
abbrev stR (s₀ : State) : Region := ⟨WA s₀, 200⟩

/-- While lane `k` is hashed. -/
structure LC (n : Nat) (s₀ : State) (k : Nat) (s : State) : Prop where
  ctx : Ctx s₀ s
  esi : s.gpr .esi = L32 s₀ k
  frame : Frame (outsR n s₀ k ++ [stR s₀, ksR s₀, below (E1 s₀) 12]) (P0 s₀).mem s.mem
  done : ∀ j < k, bytesAt s.mem (outAt n s₀ j) n = shake256 (msg s₀ j) n
  msgOk : ∀ x < msgLen s₀, s.mem (LA s₀ k + BitVec.ofNat 64 x) = (msg s₀ k).getD x 0

theorem k_stride (s₀ : State) {k : Nat} (hk : k < 4) : k * stride s₀ + stride s₀ ≤ 4 * stride s₀ := by
  have := Nat.mul_le_mul_right (stride s₀) (show k + 1 ≤ 4 by omega_using [hk])
  rw [Nat.succ_mul] at this; exact this

/-- Output `j` lies in lane `j`, at `n + 32`. -/
theorem out_eq (n : Nat) (s₀ : State) (j : Nat) : outAt n s₀ j = LA s₀ j + BitVec.ofNat 64 (n + 32) := by
  rw [outAt, LA, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]

theorem st_work (s₀ : State) : Region.Sub (stR s₀) (workR s₀) := Region.sub_prefix (by simp [workLen])

namespace Pre

variable {n : Nat} {s₀ : State} (hp : Pre n s₀)
include hp

/-- `[o, o + m)` of lane `k` is apart from `work`. -/
theorem lane_work {k o m : Nat} (hk : k < 4) (h : o + m ≤ stride s₀) :
    Region.Disjoint ⟨LA s₀ k + BitVec.ofNat 64 o, m⟩ (workR s₀) :=
  hp.lanes_work.sub_left (Proof.MlKem.X86.sub_of_contains (hp.lane_contains hk h))

/-- Bytes of lane `k` are apart from the output of lane `j ≠ k`. -/
theorem lane_out {j k o m : Nat} (hj : j < 4) (hk : k < 4) (hjk : j ≠ k) (h : o + m ≤ stride s₀) :
    Region.Disjoint ⟨LA s₀ k + BitVec.ofNat 64 o, m⟩ ⟨outAt n s₀ j, n⟩ := by
  have hk' := k_stride s₀ hk
  have hj' := k_stride s₀ hj
  have hof := hp.out_fit
  have hfit := hp.lanes_fit
  rw [out_eq n s₀, LA, LA, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
  rcases Nat.lt_or_gt_of_ne hjk with hl | hl
  · have : j * stride s₀ + stride s₀ ≤ k * stride s₀ := by
      have := Nat.mul_le_mul_right (stride s₀) hl; rw [Nat.succ_mul] at this; exact this
    exact Offset.disjoint _ (.inr (by omega_using [this, hof])) (by omega_using [hk', h, hfit])
      (by omega_using [hj', hof, hfit])
  · have : k * stride s₀ + stride s₀ ≤ j * stride s₀ := by
      have := Nat.mul_le_mul_right (stride s₀) hl; rw [Nat.succ_mul] at this; exact this
    exact Offset.disjoint _ (.inl (by omega_using [this, h])) (by omega_using [hk', h, hfit])
      (by omega_using [hj', hof, hfit])

/-- Output `j` is apart from `work` and from the arguments. -/
theorem out_work {j : Nat} (hj : j < 4) : Region.Disjoint ⟨outAt n s₀ j, n⟩ (workR s₀) := by
  rw [out_eq n s₀]; exact hp.lane_work hj (by have := hp.out_fit; omega_using [this])

theorem out_ks {j : Nat} (hj : j < 4) : Region.Disjoint ⟨outAt n s₀ j, n⟩ (ksR s₀) := by
  rw [out_eq n s₀]
  exact hp.lanes_ks.sub_left (Proof.MlKem.X86.sub_of_contains (hp.lane_contains hj (by
    have := hp.out_fit; omega_using [this])))

theorem out_args {j : Nat} (hj : j < 4) : (argsR s₀ 4).Disjoint ⟨outAt n s₀ j, n⟩ := by
  rw [out_eq n s₀]
  exact hp.args_lanes.sub_right (Proof.MlKem.X86.sub_of_contains (hp.lane_contains hj (by
    have := hp.out_fit; omega_using [this])))

theorem st_args : (argsR s₀ 4).Disjoint (stR s₀) := hp.args_work.sub_right (st_work s₀)
theorem st_ks : (stR s₀).Disjoint (ksR s₀) := hp.work_ks.sub_left (st_work s₀)

/-- The 12 bytes below the body's stack pointer, which a call of the
permutation uses, are among the 28 below the entry's. -/
theorem stk_sub : Region.Sub (below (E1 s₀) 12) (below (E0 s₀) 28) :=
  below_inner (by decide) (by have := hp.sp; simp only [E0] at this ⊢; omega_using [this])

theorem stk_args' : (argsR s₀ 4).Disjoint (below (E1 s₀) 12) := (hp.stk_args.sub_left hp.stk_sub).symm
theorem stk_lanes' : (below (E1 s₀) 12).Disjoint (lanesR s₀) := hp.stk_lanes.sub_left hp.stk_sub
theorem stk_work' : (below (E1 s₀) 12).Disjoint (workR s₀) := hp.stk_work.sub_left hp.stk_sub
theorem stk_ks' : (below (E1 s₀) 12).Disjoint (ksR s₀) := hp.stk_ks.sub_left hp.stk_sub

/-- `[o, o + m)` of lane `k` is apart from the state's region. -/
theorem lane_st {k o m : Nat} (hk : k < 4) (h : o + m ≤ stride s₀) :
    Region.Disjoint ⟨LA s₀ k + BitVec.ofNat 64 o, m⟩ (stR s₀) :=
  (hp.lane_work hk h).sub_right (st_work s₀)

theorem out_st {j : Nat} (hj : j < 4) : Region.Disjoint ⟨outAt n s₀ j, n⟩ (stR s₀) :=
  (hp.out_work hj).sub_right (st_work s₀)

/-- `[o, o + m)` of lane `k` is apart from `ks`. -/
theorem lane_ks {k o m : Nat} (hk : k < 4) (h : o + m ≤ stride s₀) :
    Region.Disjoint ⟨LA s₀ k + BitVec.ofNat 64 o, m⟩ (ksR s₀) :=
  hp.lanes_ks.sub_left (Proof.MlKem.X86.sub_of_contains (hp.lane_contains hk h))

theorem ks_args : (argsR s₀ 4).Disjoint (ksR s₀) := hp.args_ks

/-- The message of lane `k` is the push's memory's. -/
theorem msg_P0 {k x : Nat} (hk : k < 4) (hx : x < msgLen s₀) :
    (P0 s₀).mem (LA s₀ k + BitVec.ofNat 64 x) = (msg s₀ k).getD x 0 := by
  have hf := pushed_frame (rs := Impl.MlKem.X86.saveRegs) (s := s₀) (by decide)
    (by rw [Proof.MlKem.X86.saveRegs_len]; exact hp.sp16)
  rw [Proof.MlKem.X86.saveRegs_len] at hf
  have hl := hp.len_le
  rw [msg, Proof.MlKem.bytesAt_getD _ _ hx]
  refine hf _ fun r hr hc => ?_
  simp only [List.mem_singleton] at hr; subst hr
  refine hp.frame_lanes _ hc ?_
  exact hp.lane_contains (o := x) (m := 1) hk (by omega_using [hx, hl])

end Pre

namespace LC

variable {n : Nat} {s₀ s s' : State}

/-- A store of a doubleword into the state's region keeps the context. -/
theorem store (hp : Pre n s₀) {k : Nat} (hk : k < 4) (hc : LC n s₀ k s) {o : Nat} (ho : o + 4 ≤ 200)
    {v : BitVec 32} (hrd : s'.rd = s.rd) (hwr : s'.wr = s.wr)
    (hsp : s'.gpr .esp = s.gpr .esp) (hbx : s'.gpr .ebx = s.gpr .ebx) (hsi : s'.gpr .esi = s.gpr .esi)
    (hm : s'.mem = s.mem.writeW (WA s₀ + BitVec.ofNat 64 o) v) : LC n s₀ k s' := by
  have hf1 : Frame [stR s₀] s.mem s'.mem := by
    rw [hm]; exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _
      (Offset.contains_base _ ho (by omega_using [ho]))
  have hl := hp.len_le
  refine ⟨hc.ctx.mem hp hrd hwr hsp hbx hf1 (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; exact hp.st_args),
    hsi.trans hc.esi, hc.frame.trans (hf1.mono fun r hr => by simp [List.mem_singleton.mp hr]),
    fun j hj => ?_, fun x hx => ?_⟩
  · rw [← hc.done j hj]
    refine Proof.MlKem.bytesAt_congr fun i hi => hf1.bytes (R := ⟨outAt n s₀ j, n⟩)
      (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact hp.out_st (by omega_using [hj, hk]))
      (by show n ≤ 2 ^ 64; have h₁ := hp.out_fit; have h₂ := hp.stride_lt; omega_using [h₁, h₂]) hi
  · rw [← hc.msgOk x hx]
    have e := hf1.bytes (R := ⟨LA s₀ k + BitVec.ofNat 64 x, 1⟩)
      (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact hp.lane_st hk (by omega_using [hx, hl]))
      (show 1 ≤ 2 ^ 64 by decide) (show 0 < 1 by decide)
    simpa using e

/-- Memory changed only within the state's region and the 12 bytes below
`esp` keeps the context. -/
theorem frameStk (hp : Pre n s₀) {k : Nat} (hk : k < 4) (hc : LC n s₀ k s) {rs : List Region}
    (hrs : ∀ r ∈ rs, Region.Sub r (stR s₀) ∨ Region.Sub r (ksR s₀) ∨ Region.Sub r (below (E1 s₀) 12))
    (hf : Frame rs s.mem s'.mem)
    (hrd : s'.rd = s.rd) (hwr : s'.wr = s.wr)
    (hsp : s'.gpr .esp = s.gpr .esp) (hbx : s'.gpr .ebx = s.gpr .ebx) (hsi : s'.gpr .esi = s.gpr .esi) :
    LC n s₀ k s' := by
  have hl := hp.len_le
  have hd : ∀ R : Region, R.Disjoint (stR s₀) → R.Disjoint (ksR s₀) → R.Disjoint (below (E1 s₀) 12) →
      ∀ r ∈ rs, R.Disjoint r :=
    fun R h₁ h₂ h₃ r hr => (hrs r hr).elim (fun h => h₁.sub_right h)
      (fun h => h.elim (fun h => h₂.sub_right h) (fun h => h₃.sub_right h))
  refine ⟨hc.ctx.mem hp hrd hwr hsp hbx hf (fun r hr => hd _ hp.st_args hp.ks_args hp.stk_args' r hr),
    hsi.trans hc.esi, hc.frame.trans (hf.sub fun r hr => ?_), fun j hj => ?_, fun x hx => ?_⟩
  · rcases hrs r hr with h | h | h
    · exact ⟨stR s₀, by simp, h⟩
    · exact ⟨ksR s₀, by simp, h⟩
    · exact ⟨below (E1 s₀) 12, by simp, h⟩
  · rw [← hc.done j hj]
    exact Proof.MlKem.bytesAt_congr fun i hi => hf.bytes (R := ⟨outAt n s₀ j, n⟩)
      (hd _ (hp.out_st (by omega_using [hj, hk])) (hp.out_ks (by omega_using [hj, hk])) (by
        rw [out_eq n s₀]
        exact (hp.stk_lanes'.sub_right (Proof.MlKem.X86.sub_of_contains (hp.lane_contains (o := n + 32) (m := n)
          (by omega_using [hj, hk]) (by have := hp.out_fit; omega_using [this])))).symm))
      (by show n ≤ 2 ^ 64; have h₁ := hp.out_fit; have h₂ := hp.stride_lt; omega_using [h₁, h₂]) hi
  · rw [← hc.msgOk x hx]
    have e := hf.bytes (R := ⟨LA s₀ k + BitVec.ofNat 64 x, 1⟩)
      (hd _ (hp.lane_st hk (by omega_using [hx, hl])) (hp.lane_ks hk (by omega_using [hx, hl]))
        ((hp.stk_lanes'.sub_right (Proof.MlKem.X86.sub_of_contains (hp.lane_contains (o := x) (m := 1) hk
          (by omega_using [hx, hl])))).symm))
      (show 1 ≤ 2 ^ 64 by decide) (show 0 < 1 by decide)
    simpa using e

end LC

/-! ## Zeroing the state -/

/-- The zeroing stores: `[ebx + 4i]` for `i < 50`, with `eax = 0`. -/
theorem zero_ok {n : Nat} {s₀ : State} (hp : Pre n s₀) {k : Nat} (hk : k < 4) {s : State} (hc : LC n s₀ k s) :
    WP isa (.block Impl.SlhDsa.X86.Thash4.zero) s fun s' =>
      LC n s₀ k s' ∧ s'.gpr .esi = s.gpr .esi ∧ SB s'.mem (WA s₀) Spec.Sha3.zero := by
  rw [Impl.SlhDsa.X86.Thash4.zero]
  refine wp_movi fun t1 u1 => ?_
  have c1 : LC n s₀ k t1 := ⟨hc.ctx.regs u1.rd u1.wr u1.mem (u1.other _ (by decide)) (u1.other _ (by decide)),
    by rw [u1.other _ (by decide)]; exact hc.esi, by rw [u1.mem]; exact hc.frame,
    fun j hj => by rw [u1.mem]; exact hc.done j hj, fun x hx => by rw [u1.mem]; exact hc.msgOk x hx⟩
  let Inv : Nat → State → Prop := fun i t => LC n s₀ k t ∧ t.gpr = t1.gpr ∧ t.rd = t1.rd ∧ t.wr = t1.wr ∧
    ∀ j < i, t.mem.readW (WA s₀ + BitVec.ofNat 64 (4 * j)) 32 = 0
  refine WP.mono (wp_range_flatMap (M := isa) Inv (fun i t hi h => ?_) 50 (Nat.le_refl _) t1
    ⟨c1, rfl, rfl, rfl, fun j hj => absurd hj (Nat.not_lt_zero j)⟩) fun t' ⟨c', g, _, _, z⟩ => ?_
  · obtain ⟨ci, gi, rdi, wri, zi⟩ := h
    have hb : t.gpr .ebx = work s₀ := ci.ctx.ebx
    have ea : addr (work s₀) (4 * i) = WA s₀ + BitVec.ofNat 64 (4 * i) := hp.work_addr (by simp [workLen]; omega_using [hi])
    have hin : InRegions t.wr (addr (work s₀) (4 * i)) 4 := by
      rw [ea, ci.ctx.wr, P0_wr, hp.wr]
      exact ⟨workR s₀, by simp, hp.work_contains (by simp [workLen]; omega_using [hi])⟩
    refine wp_stm (o := 4 * i) hb hin fun t' m => WP.block_nil ⟨?_, by rw [m.gpr, gi], by rw [m.rd, rdi],
      by rw [m.wr, wri], fun j hj => ?_⟩
    · exact ci.store hp hk (o := 4 * i) (by omega_using [hi]) m.rd m.wr (by rw [m.gpr]) (by rw [m.gpr])
        (by rw [m.gpr]) (by rw [m.mem, ea])
    · rw [m.mem, ea, gi, u1.gpr]
      by_cases e : j = i
      · subst e; exact Mem.readW_writeW_self32 _ _ _
      · rw [Mem.readW_writeW_sep (Offset.sep _ (by omega_using [e, hj]) (by omega_using [hi, hj])
          (by omega_using [hi])) (by decide)]
        exact zi j (by omega_using [hj, e])
  · refine ⟨c', by rw [congrFun g .esi, u1.other _ (by decide)], fun j hj => ?_⟩
    have e := Mem.readW_byte t'.mem (WA s₀ + BitVec.ofNat 64 (4 * (j / 4))) (i := j % 4) (by omega_using [])
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 4 * (j / 4) + j % 4 = j by omega_using [],
      z (j / 4) (by omega_using [hj])] at e
    rw [e, Proof.Sha3.byteOf_eq' _ hj]
    simp [Spec.Sha3.zero]

end VG.Proof.SlhDsa.X86.Thash4
