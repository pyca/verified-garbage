module

public import VerifiedGarbage.Proof.SlhDsa.X86.Thash4Out
public import VerifiedGarbage.Proof.SlhDsa.X86.NoSp
import VerifiedGarbage.Proof.MlKem.X86.Common
import VerifiedGarbage.Proof.Framework.X86.Wp
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.SlhDsa.X86.Copy

/-!
# SLH-DSA on x86 (32-bit), `thash4`: correct

The leaf's body, from the push of its frame: the first lane, then the lanes
one after the other (`body_wp`), each by `lane_wp`. Its frame around it
(`Piece.leaf`, whose relational half this proof does not use: the code's
constant time is the taint analysis's, `Thash4CT`) gives the contract's
postcondition (`correct`). The code writes `esp` only in its frames and
calls (`thash4_nosp`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86.Thash4

open VG VG.X86 VG.X86.Wp
open VG.Proof.MlKem.X86 (P0 E0 frameR P0_esp P0_wr LeafEnd LeafPost Piece)
open VG.Spec.Sha3 (bytesAt stateAt shake256)
open VG.Impl.SlhDsa.X86.Thash4 (permuteCall absorbRows block pad extract lane thash4)

/-! ## `esp` -/

theorem permuteCall_nosp : NoSp permuteCall :=
  NoSp.seq (NoSp.of_all (by kernel_rfl)) (NoSp.callWith Proof.Sha3.X86.permute_nosp)

theorem permuteCall_fp : noFp permuteCall = true :=
  noFp_seq (by kernel_rfl) (Fp.callWith (show noFp Impl.Sha3.X86.permute = true by lit_decide))

theorem block_nosp : NoSp block :=
  NoSp.seq (NoSp.of_all (by kernel_rfl)) (NoSp.seq (NoSp.of_all (by kernel_rfl))
    (NoSp.ite (NoSp.seq permuteCall_nosp (NoSp.of_all (by kernel_rfl))) (NoSp.of_all (by kernel_rfl))))

theorem block_fp : noFp block = true :=
  noFp_seq (by kernel_rfl) (noFp_seq (by kernel_rfl)
    (noFp_ite (noFp_seq permuteCall_fp (by kernel_rfl)) (by kernel_rfl)))

theorem tail_nosp (n : Nat) : NoSp (.block (extract n ++
    ([.alu .add .esi (.mem Impl.SlhDsa.X86.Thash4.aStride), .mov .eax (.mem Impl.SlhDsa.X86.Thash4.aStride),
      .imul3 .eax .eax 4, .alu .add .eax (.mem Impl.SlhDsa.X86.Thash4.aLanes), .alu .cmp .esi (.reg .eax)] :
      List Instr))) :=
  fun i hi => by
    simp only [VG.instrs, extract, Copy.copyWords_split, List.mem_append, List.mem_flatMap,
      List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with (⟨_, _, rfl | rfl⟩ | ⟨_, _, rfl | rfl⟩) | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem tail_fp (n : Nat) : noFp (.block (extract n ++
    ([.alu .add .esi (.mem Impl.SlhDsa.X86.Thash4.aStride), .mov .eax (.mem Impl.SlhDsa.X86.Thash4.aStride),
      .imul3 .eax .eax 4, .alu .add .eax (.mem Impl.SlhDsa.X86.Thash4.aLanes), .alu .cmp .esi (.reg .eax)] :
      List Instr))) = true :=
  noFp_of_instrs fun i hi => by
    simp only [VG.instrs, extract, Copy.copyWords_split, List.mem_append, List.mem_flatMap,
      List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with (⟨_, _, rfl | rfl⟩ | ⟨_, _, rfl | rfl⟩) | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem lane_nosp (n : Nat) : NoSp (lane n) :=
  NoSp.seq (NoSp.of_all (by kernel_rfl)) (NoSp.seq (NoSp.loop block_nosp)
    (NoSp.seq (NoSp.of_all (by kernel_rfl)) (NoSp.seq permuteCall_nosp (tail_nosp n))))

theorem lane_fp (n : Nat) : noFp (lane n) = true :=
  noFp_seq (by kernel_rfl) (noFp_seq (noFp_loop block_fp)
    (noFp_seq (by kernel_rfl) (noFp_seq permuteCall_fp (tail_fp n))))

theorem body_nosp (n : Nat) :
    NoSp (.seq (.block [.mov .esi (.mem Impl.SlhDsa.X86.Thash4.aLanes)]) (.loop (lane n) .ne)) :=
  NoSp.seq (NoSp.of_all (by kernel_rfl)) (NoSp.loop (lane_nosp n))

theorem body_fp (n : Nat) :
    noFp (.seq (.block [.mov .esi (.mem Impl.SlhDsa.X86.Thash4.aLanes)]) (.loop (lane n) .ne)) = true :=
  noFp_seq (by kernel_rfl) (noFp_loop (lane_fp n))

theorem thash4_nosp (n : Nat) : NoSp (thash4 n) := NoSp.leaf (body_nosp n)

theorem thash4_fp (n : Nat) : noFp (thash4 n) = true := Fp.leaf (body_fp n)

/-! ## The body -/

/-- What the body may change. -/
abbrev W (n : Nat) (s₀ : State) : List Region := outsR n s₀ 4 ++ [stR s₀, ksR s₀, below (E1 s₀) 12]

/-- The outputs. -/
def Done (n : Nat) (s₀ s : State) : Prop := ∀ k < 4, bytesAt s.mem (outAt n s₀ k) n = shake256 (msg s₀ k) n

/-- The body, from the push of the leaf's frame. -/
theorem body_wp {n : Nat} {s₀ : State} (hp : Pre n s₀) (hn : n % 4 = 0) (hn' : n ≤ 136) :
    WP isa (.seq (.block [.mov .esi (.mem Impl.SlhDsa.X86.Thash4.aLanes)]) (.loop (lane n) .ne)) (P0 s₀)
      fun s => LeafEnd s₀ (W n s₀) s ∧ Done n s₀ s := by
  have c₀ := ctx_P0 hp
  refine WP.seq (wp_ldm (b := .esp) rfl (c₀.argIn hp (i := 0) (by decide)) fun s₁ u₁ => WP.block_nil ?_)
  have l₁ : LN n s₀ 0 s₁ := by
    refine ⟨c₀.regs u₁.rd u₁.wr u₁.mem (u₁.other _ (by decide)) (u₁.other _ (by decide)), ?_, ?_,
      fun j hj => absurd hj (Nat.not_lt_zero j)⟩
    · rw [u₁.gpr, c₀.argV 0 (by decide)]; simp [L32]
    · rw [u₁.mem]; exact Frame.refl _ _
  refine WP.mono (WP.loop (M := isa) (Q := LN n s₀ 4) (fun (m : Nat) (t : State) => ∃ k, k < 4 ∧ m = 4 - k ∧ LN n s₀ k t)
    (fun m t hmt => ?_) 4 s₁ ⟨0, by decide, rfl, l₁⟩) fun s h => ?_
  · obtain ⟨k, hk, hm, ht⟩ := hmt
    refine (lane_wp hp hn hn' hk ht).mono fun t' ⟨h', ev⟩ => ?_
    by_cases hl : k + 1 < 4
    · exact .inr ⟨by rw [ev, decide_eq_true hl], 4 - (k + 1), by omega_using [hm, hl], k + 1, hl, rfl, h'⟩
    · refine .inl ⟨by rw [ev, decide_eq_false hl], ?_⟩
      rw [show k + 1 = 4 by omega_using [hk, hl]] at h'
      exact h'
  · exact ⟨⟨h.frame, by rw [h.ctx.esp, P0_esp], h.ctx.rd, h.ctx.wr⟩, h.done⟩

/-! ## The leaf -/

namespace Pre

variable {n : Nat} {s₀ : State} (hp : Pre n s₀)
include hp

theorem frame_stk : (frameR s₀).Disjoint (below (E1 s₀) 12) := by
  have h₁ := hp.sp16; have h₂ := hp.sp
  simp only [E0] at h₁ h₂
  intro a ha hb
  simp only [Region.Contains] at ha hb
  have := (s₀.gpr .esp).isLt
  bv_omega

theorem ret_stk : (Proof.MlKem.X86.retR s₀).Disjoint (below (E1 s₀) 12) := by
  have h₁ := hp.sp16; have h₂ := hp.sp; have h₃ := hp.sp'
  simp only [E0] at h₁ h₂
  intro a ha hb
  simp only [Region.Contains] at ha hb
  have := (s₀.gpr .esp).isLt
  bv_omega

/-- The leaf's frame and the return address are apart from what the body changes. -/
theorem W_ok : ∀ r ∈ W n s₀, (frameR s₀).Disjoint r ∧ (Proof.MlKem.X86.retR s₀).Disjoint r := by
  intro r hr
  simp only [W, outsR, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil,
    or_false] at hr
  rcases hr with ⟨j, hj, rfl⟩ | rfl | rfl | rfl
  · have hs : Region.Sub ⟨outAt n s₀ j, n⟩ (lanesR s₀) := by
      rw [out_eq n s₀]
      exact Proof.MlKem.X86.sub_of_contains (hp.lane_contains hj (by have := hp.out_fit; omega_using [this]))
    exact ⟨hp.frame_lanes.sub_right hs, hp.ret_lanes.sub_right hs⟩
  · exact ⟨hp.frame_work.sub_right (st_work s₀), hp.ret_work.sub_right (st_work s₀)⟩
  · exact ⟨hp.frame_ks, hp.ret_ks⟩
  · exact ⟨hp.frame_stk, hp.ret_stk⟩

end Pre

/-- The leaf's postcondition gives the contract's. -/
theorem post_of {n : Nat} {s₀ s' : State} (hp : Pre n s₀)
    (h : LeafPost (fun s => LeafEnd s₀ (W n s₀) s ∧ Done n s₀ s) s₀ s') :
    abiPreserved s₀ s' ∧ (thash4Contract shakeFam n 28).post s₀ s' := by
  obtain ⟨abi, _, _, s, ⟨le, dn⟩, fl, _⟩ := h
  have hof := hp.out_fit
  have hst := hp.stride_lt
  refine ⟨abi, fun pk _ k hk => ?_, ?_⟩
  · show _ = Spec.Sha3.shake256 (msg s₀ k) n
    rw [← dn k hk]
    refine Proof.MlKem.bytesAt_congr fun i hi => fl.bytes (R := ⟨outAt n s₀ k, n⟩) (fun r hr => ?_)
      (show n ≤ 2 ^ 64 by omega_using [hof, hst]) hi
    simp only [List.mem_singleton] at hr; subst hr
    exact (hp.W_ok _ (by simp [W, outsR]; exact .inl ⟨k, hk, rfl⟩)).1.symm
  · have f₀ := pushed_frame (rs := Impl.MlKem.X86.saveRegs) (s := s₀) (by decide)
      (by rw [Proof.MlKem.X86.saveRegs_len]; exact hp.sp16)
    rw [Proof.MlKem.X86.saveRegs_len] at f₀
    have hfr : Region.Sub (frameR s₀) (below (s₀.gpr .esp) 28) := below_sub (by decide) hp.sp
    refine (f₀.sub fun r hr => ?_).trans ((le.frame.sub fun r hr => ?_).trans (fl.sub fun r hr => ?_))
    · simp only [List.mem_singleton] at hr; subst hr
      exact ⟨below (s₀.gpr .esp) 28, by simp [thash4Changes], hfr⟩
    · simp only [W, outsR, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil,
        or_false] at hr
      rcases hr with ⟨j, hj, rfl⟩ | rfl | rfl | rfl
      · exact ⟨_, by simp only [thash4Changes, List.mem_append, List.mem_map, List.mem_range]; exact .inl ⟨j, hj, rfl⟩,
          fun _ h => h⟩
      · exact ⟨⟨(work s₀).setWidth 64, 1600⟩, by simp [thash4Changes], Region.sub_prefix (by decide)⟩
      · exact ⟨ksR s₀, by simp [thash4Changes], fun _ h => h⟩
      · exact ⟨below (s₀.gpr .esp) 28, by simp [thash4Changes], hp.stk_sub⟩
    · simp only [List.mem_singleton] at hr; subst hr
      exact ⟨below (s₀.gpr .esp) 28, by simp [thash4Changes], hfr⟩

/-- `thash4` meets its contract's postcondition. -/
theorem correct {n : Nat} (hn : n % 4 = 0) (hn' : n ≤ 136) (s₀ : State) (hp : Pre n s₀) :
    WP isa (thash4 n) s₀ fun s' => abiPreserved s₀ s' ∧ (thash4Contract shakeFam n 28).post s₀ s' := by
  have hb : Piece (Pre n) (fun _ _ => False) (fun s₀ s => s = P0 s₀)
      (fun s₀ s => LeafEnd s₀ (W n s₀) s ∧ (LeafEnd s₀ (W n s₀) s ∧ Done n s₀ s))
      (.seq (.block [.mov .esi (.mem Impl.SlhDsa.X86.Thash4.aLanes)]) (.loop (lane n) .ne)) :=
    ⟨fun s₀ s h e => e ▸ (body_wp h hn hn').mono fun _ h => ⟨h.1, h⟩, fun _ _ _ _ hp => hp.elim⟩
  have hl := Piece.leaf (B := fun s₀ s => LeafEnd s₀ (W n s₀) s ∧ Done n s₀ s) (W n) (body_nosp n) (body_fp n)
    (fun s₀ h => ⟨h.sp16, by have := h.sp'; simp only [E0]; omega_using [this]⟩)
    (fun s₀ h => h.W_ok) (fun _ _ _ _ hp => hp.elim) hb
  exact (hl.wp s₀ s₀ hp rfl).mono fun s' h => post_of hp h

end VG.Proof.SlhDsa.X86.Thash4
