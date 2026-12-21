module

public import VerifiedGarbage.Impl.Sha3.AArch64.Hybrid.X3Call
public import VerifiedGarbage.Proof.AesGcm.AArch64.RelBase
public import VerifiedGarbage.Proof.Sha3.AArch64.Neon.X2Call
import VerifiedGarbage.Proof.Framework.AArch64.Call
import VerifiedGarbage.Proof.Sha3.AArch64.Call
import VerifiedGarbage.Proof.Framework.AArch64.Lit
import VerifiedGarbage.Proof.Framework.AArch64.RelCT
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.Offset
public import VerifiedGarbage.Proof.MlKem.AArch64.Wp
public import VerifiedGarbage.Proof.Sha3.AArch64.Hybrid.X3
import VerifiedGarbage.Proof.Sha3.AArch64.Hybrid.Lit
meta import VerifiedGarbage.Impl.Sha3.AArch64.Hybrid.X3Call
meta import VerifiedGarbage.Proof.AesGcm.AArch64.RelBase
meta import VerifiedGarbage.Proof.Framework.AArch64.Lit
meta import VerifiedGarbage.Proof.Sha3.AArch64.Hybrid.Lit

/-! # Calling Keccak-f[1600] on three states -/

-- separate module: each sampler that squeezes three streams calls it

@[expose] public section

namespace VG.Proof.Sha3.AArch64.Hybrid.X3

open VG VG.AArch64
open VG.Impl.Sha3.AArch64.Hybrid.X3
open VG.Proof.Sha3.AArch64.Neon
open VG.Proof.Sha3.AArch64.Neon.X2 (callR volatile volatile_or pairAt_stateX2 stateX2_of_pairAt)
open VG.Proof.MlKem.AArch64 (Keep)
open VG.Proof.AesGcm.AArch64 (Eq2 TT rel_seq rel_taint)
open VG.Spec.Sha3 (keccakF stateAt)

private theorem depth : ∀ sha3, (code sha3).aarch64Depth ≤ 3 := by
  intro sha3; cases sha3 <;> lit_decide

/-- The states at `p` and `st`, and the working space at `q`, in the registers of a call and in memory. -/
structure CallAt (rb : Reg) (o₁ o₂ : Nat) (p st q : Addr) (s : State) : Prop where
  base : s.gpr rb = p
  hst : p + BitVec.ofNat 64 o₁ = st
  hq : p + BitVec.ofNat 64 o₂ = q
  d01 : (pairR p).Disjoint (stR st)
  d02 : (pairR p).Disjoint (callR q)
  d12 : (stR st).Disjoint (callR q)
  cov : Covers [pairR p, stR st, callR q] s.wr
  sp48 : 48 ≤ s.sp.toNat
  d0k : (pairR p).Disjoint ⟨s.sp - 48, 48⟩
  d1k : (stR st).Disjoint ⟨s.sp - 48, 48⟩
  dqk : (callR q).Disjoint ⟨s.sp - 48, 48⟩

/-- Before the call. -/
structure Entry (p st q : Addr) (s t : State) : Prop where
  x0 : t.gpr .x0 = p
  x1 : t.gpr .x1 = st
  x2 : t.gpr .x2 = q
  other : ∀ r, r ≠ .x0 → r ≠ .x1 → r ≠ .x2 → t.gpr r = s.gpr r
  mem : t.mem = s.mem.writeW (q + BitVec.ofNat 64 128) (s.gpr .x30)
  rd : t.rd = s.rd
  wr : t.wr = s.wr
  sp : t.sp = s.sp
  vec : t.v = s.v

variable {rb : Reg} {o₁ o₂ : Nat} {p st q : Addr}

theorem CallAt.slot {s : State} (h : CallAt rb o₁ o₂ p st q s) : InRegions s.wr (q + BitVec.ofNat 64 128) 8 :=
  h.cov _ _ ⟨callR q, by simp, Offset.contains_base q (by decide) (by decide)⟩

theorem entry_ok {s : State} (h : CallAt rb o₁ o₂ p st q s) (hv : rb ∉ volatile) (h₁ : o₁ < 4096) (h₂ : o₂ < 4096) :
    WP isa (.block [.addImm .x .x2 rb o₂, .str .x .x30 .x2 128, .addImm .x .x0 rb 0, .addImm .x .x1 rb o₁]) s
      (Entry p st q s) := by
  obtain ⟨n0, n1, n2⟩ : rb ≠ .x0 ∧ rb ≠ .x1 ∧ rb ≠ .x2 := by
    refine ⟨?_, ?_, ?_⟩ <;> (intro e; subst e; exact hv (by decide))
  refine wp_addImm h₂ fun a ha => ?_
  have e2 : a.gpr .x2 = q := by rw [ha.gpr, h.base, h.hq]
  refine wp_str (a := q + BitVec.ofNat 64 128) ⟨by decide, by decide⟩ (by rw [e2]) (by rw [ha.wr]; exact h.slot)
    fun b hb => wp_addImm (by decide) fun c hc => wp_addImm h₁ fun d hd => WP.block_nil ?_
  refine ⟨?_, ?_, ?_, fun r h0 h1 h2 => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hd.other _ (by decide), hc.gpr, hb.gpr, ha.other _ n2, h.base, BitVec.add_zero]
  · rw [hd.gpr, hc.other _ n0, hb.gpr, ha.other _ n2, h.base, h.hst]
  · rw [hd.other _ (by decide), hc.other _ (by decide), hb.gpr, e2]
  · rw [hd.other _ h1, hc.other _ h0, hb.gpr, ha.other _ h2]
  · rw [hd.mem, hc.mem, hb.mem, ha.mem, ha.other _ (by decide)]
  · rw [hd.rd, hc.rd, hb.rd, ha.rd]
  · rw [hd.wr, hc.wr, hb.wr, ha.wr]
  · rw [hd.sp, hc.sp, hb.sp, ha.sp]
  · rw [hd.vec, hc.vec, hb.vec, ha.vec]

theorem ent_gpr (s : State) (rd wr : List Region) {r : Reg} (h : r ∉ linkRegs) :
    (s.callEntry.withRegions rd wr).gpr r = s.gpr r := by
  simp only [State.withRegions_gpr]; exact State.callEntry_gpr s h

theorem Entry.pre {s t : State} (h : CallAt rb o₁ o₂ p st q s) (e : Entry p st q s t) :
    K.pre (t.callEntry.withRegions [] [pairR p, stR st, Neon.X2.scrR q]) := by
  have hscr : Region.Sub (Neon.X2.scrR q) (callR q) := Region.sub_prefix (by decide : 128 ≤ 136)
  have e0 := ent_gpr t [] [pairR p, stR st, Neon.X2.scrR q] (r := .x0) (by decide)
  have e1 := ent_gpr t [] [pairR p, stR st, Neon.X2.scrR q] (r := .x1) (by decide)
  have e2 := ent_gpr t [] [pairR p, stR st, Neon.X2.scrR q] (r := .x2) (by decide)
  refine ⟨rfl, by simp only [State.withRegions_wr, e0, e1, e2, e.x0, e.x1, e.x2], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e0, e1, e.x0, e.x1]; exact h.d01
  · rw [e0, e2, e.x0, e.x2]; exact h.d02.sub_right hscr
  · rw [e1, e2, e.x1, e.x2]; exact h.d12.sub_right hscr
  · simp only [State.withRegions_sp, State.callEntry_sp, e.sp]; exact h.sp48
  · simp only [State.withRegions_sp, State.callEntry_sp, e.sp]; rw [e0, e.x0]; exact h.d0k
  · simp only [State.withRegions_sp, State.callEntry_sp, e.sp]; rw [e1, e.x1]; exact h.d1k
  · simp only [State.withRegions_sp, State.callEntry_sp, e.sp]; rw [e2, e.x2]; exact h.dqk.sub_left hscr

theorem Entry.covers {s t : State} (h : CallAt rb o₁ o₂ p st q s) (e : Entry p st q s t) :
    Covers [pairR p, stR st, Neon.X2.scrR q] t.wr := by
  rw [e.wr]
  refine Covers.trans (Covers.of_sub fun r hr => ?_) h.cov
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact ⟨pairR p, by simp, 0, (BitVec.add_zero p).symm, Nat.le_of_eq (Nat.zero_add _)⟩
  · exact ⟨stR st, by simp, 0, (BitVec.add_zero st).symm, Nat.le_of_eq (Nat.zero_add _)⟩
  · exact ⟨callR q, by simp, 0, (BitVec.add_zero q).symm, by simp only [Neon.X2.scrR, callR]; decide⟩

/-- After the call, before the return address is read back. -/
structure Exit (p st q : Addr) (s t : State) : Prop where
  keep : ∀ r, r ∉ volatile → r ≠ .x30 → t.gpr r = s.gpr r
  link : t.mem.readW (q + BitVec.ofNat 64 128) 64 = s.gpr .x30
  rd : t.rd = s.rd
  wr : t.wr = s.wr
  sp : t.sp = s.sp
  frame : Frame [pairR p, stR st, callR q, ⟨s.sp - 48, 48⟩] s.mem t.mem
  pair : ∀ A B, PairAt s.mem p A B → PairAt t.mem p (keccakF A) (keccakF B)
  third : stateAt t.mem st = keccakF (stateAt s.mem st)
  vec : ∀ r ∈ preservedV, (t.v r).extractLsb' 0 64 = (s.v r).extractLsb' 0 64

theorem Entry.call {sha3 : Impl.Sha3.AArch64.PairKernel} {s t : State} (h : CallAt rb o₁ o₂ p st q s) (e : Entry p st q s t) :
    WP isa (.call (name sha3) (code sha3)) t (Exit p st q s) := by
  have f : Frame [callR q] s.mem t.mem := by
    rw [e.mem]; exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Offset.contains_base _ (by decide) (by decide))
  have hc := e.covers h
  refine callVD (k := K) (rd := []) (wr := [pairR p, stR st, Neon.X2.scrR q]) (correct sha3) (e.pre h)
    (Covers.right hc) hc (D := 48) (by have := depth sha3; omega) (by decide) (fun u rd wr sp fr g vcs post => ?_)
  rw [e.sp] at fr
  simp only [K, State.withRegions_mem, State.callEntry_mem, ent_gpr t _ _ (show Reg.x0 ∉ linkRegs by decide),
    ent_gpr t _ _ (show Reg.x1 ∉ linkRegs by decide), e.x0, e.x1] at post
  refine ⟨fun r hr h30 => ?_, ?_, rd.trans e.rd, wr.trans e.wr, sp.trans e.sp, ?_, fun A B hP => ?_, ?_,
    fun r hr => by rw [vcs r hr, e.vec]⟩
  · rcases volatile_or r hr with h' | h'
    · exact absurd h' h30
    · rw [g r h'.1 h'.2.1]
      exact e.other r (fun x => hr (by rw [x]; decide)) (fun x => hr (by rw [x]; decide)) (fun x => hr (by rw [x]; decide))
  · rw [fr.readW (r := ⟨q + BitVec.ofNat 64 128, 8⟩) (Region.contains_self _ _) (fun r hr => by
      simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
      have hs : Region.Sub ⟨q + BitVec.ofNat 64 128, 8⟩ (callR q) := Offset.sub_base q (by decide)
      rcases hr with rfl | rfl | rfl | rfl
      · exact (h.d02.sub_right hs).symm
      · exact (h.d12.sub_right hs).symm
      · exact Offset.disjoint_base q (by decide) (by decide)
      · exact h.dqk.sub_left hs) (by decide), e.mem, Mem.readW_writeW_self64]
  · refine (f.sub fun r hr => ?_).trans (fr.sub fun r hr => ?_)
    · rw [List.mem_singleton.mp hr]; exact ⟨_, by simp, fun _ h => h⟩
    · simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact ⟨_, by simp, fun _ h => h⟩
      · exact ⟨stR st, by simp, fun _ h => h⟩
      · exact ⟨callR q, by simp, Region.sub_prefix (by decide)⟩
      · exact ⟨_, by simp, fun _ h => h⟩
  · have hP' := stateX2_of_pairAt (pairAt_frame hP f (by simpa using h.d02))
    rw [hP'.1, hP'.2] at post
    rw [← post.1, ← post.2.1]
    exact pairAt_stateX2 _ _
  · rw [post.2.2, stateAt_frame f (by simpa using h.d12)]

/-- A call permutes the three states. -/
theorem call_keep {sha3 : Impl.Sha3.AArch64.PairKernel} {s : State} {A B : Spec.Sha3.State} (h : CallAt rb o₁ o₂ p st q s) (hv : rb ∉ volatile)
    (h30 : rb ≠ .x30) (h₁ : o₁ < 4096) (h₂ : o₂ < 4096) (h₈ : o₂ % 8 = 0) (hP : PairAt s.mem p A B) :
    WP isa (Impl.Sha3.AArch64.Hybrid.X3.call sha3 rb o₁ o₂) s fun t => Keep volatile s t ∧
      Frame [pairR p, stR st, callR q, ⟨s.sp - 48, 48⟩] s.mem t.mem ∧ PairAt t.mem p (keccakF A) (keccakF B) ∧
      stateAt t.mem st = keccakF (stateAt s.mem st) := by
  refine WP.seq (WP.mono (entry_ok h hv h₁ h₂) fun a ha => WP.seq (WP.mono (ha.call h) fun b hb => ?_))
  refine wp_ldr (a := q + BitVec.ofNat 64 128) ⟨by omega, by omega⟩
    (by rw [hb.keep _ hv h30, h.base, BitVec.ofNat_add, ← BitVec.add_assoc, h.hq])
    (by rw [hb.rd, hb.wr]; obtain ⟨R, hR, hc⟩ := h.slot; exact ⟨R, List.mem_append_right _ hR, hc⟩)
    fun t ht => WP.block_nil ⟨⟨fun r hr => ?_, ht.rd.trans hb.rd, ht.wr.trans hb.wr, ht.sp.trans hb.sp,
      fun r hr => by rw [ht.vec]; exact hb.vec r hr⟩, ?_, ?_, ?_⟩
  · by_cases e : r = .x30
    · subst e; rw [ht.gpr, hb.link]
    · rw [ht.other r e, hb.keep r hr e]
  · rw [ht.mem]; exact hb.frame
  · rw [ht.mem]; exact hb.pair A B hP
  · rw [ht.mem]; exact hb.third

theorem call_ok {sha3 : Impl.Sha3.AArch64.PairKernel} {s : State} {A B : Spec.Sha3.State} (h : CallAt rb o₁ o₂ p st q s) (hv : rb ∉ volatile)
    (h30 : rb ≠ .x30) (h₁ : o₁ < 4096) (h₂ : o₂ < 4096) (h₈ : o₂ % 8 = 0) (hP : PairAt s.mem p A B) :
    WP isa (Impl.Sha3.AArch64.Hybrid.X3.call sha3 rb o₁ o₂) s fun t => RegKeep volatile s t ∧
      Frame [pairR p, stR st, callR q, ⟨s.sp - 48, 48⟩] s.mem t.mem ∧ PairAt t.mem p (keccakF A) (keccakF B) ∧
      stateAt t.mem st = keccakF (stateAt s.mem st) :=
  WP.mono (call_keep h hv h30 h₁ h₂ h₈ hP) fun _ ⟨hk, hr⟩ => ⟨⟨hk.gpr, hk.rd, hk.wr, hk.sp⟩, hr⟩

/-- It leaks only its public pointers. -/
theorem call_relCT {sha3 : Impl.Sha3.AArch64.PairKernel} {σ₁ σ₂ : State} (a₁ : CallAt rb o₁ o₂ p st q σ₁) (a₂ : CallAt rb o₁ o₂ p st q σ₂)
    (hv : rb ∉ volatile) (h30 : rb ≠ .x30) (h₁ : o₁ < 4096) (h₂ : o₂ < 4096) (sp : σ₁.sp = σ₂.sp)
    (check₁ : ∃ h, (VG.AArch64.taint.check (Taint.ofRegs [rb]) (.block [.addImm .x .x2 rb o₂, .str .x .x30 .x2 128,
      .addImm .x .x0 rb 0, .addImm .x .x1 rb o₁]) h).isSome = true)
    (check₂ : ∃ h, (VG.AArch64.taint.check (Taint.ofRegs [rb]) (.block [.ldr .x .x30 rb (o₂ + 128)]) h).isSome = true) :
    RelCT isa (Eq2 σ₁ σ₂) (Impl.Sha3.AArch64.Hybrid.X3.call sha3 rb o₁ o₂) TT := by
  refine rel_seq (rel_taint [rb] sp (fun r hr => by rw [List.mem_singleton.mp hr, a₁.base, a₂.base]) check₁)
    (entry_ok a₁ hv h₁ h₂) (entry_ok a₂ hv h₁ h₂) fun v₁ v₂ e₁ e₂ => ?_
  refine rel_seq ((RelCT.call (k := K) (correct sha3) (ct sha3) [] [pairR p, stR st, Neon.X2.scrR q] fun a b ⟨ha, hb⟩ => by
        subst ha hb
        refine ⟨e₁.pre a₁, e₂.pre a₂, ⟨?_, ?_, ?_, ?_⟩, Covers.right (e₁.covers a₁), e₁.covers a₁,
          Covers.right (e₂.covers a₂), e₂.covers a₂⟩
        · rw [ent_gpr _ _ _ (by decide), ent_gpr _ _ _ (by decide), e₁.x0, e₂.x0]
        · rw [ent_gpr _ _ _ (by decide), ent_gpr _ _ _ (by decide), e₁.x1, e₂.x1]
        · rw [ent_gpr _ _ _ (by decide), ent_gpr _ _ _ (by decide), e₁.x2, e₂.x2]
        · simp only [State.withRegions_sp, State.callEntry_sp, e₁.sp, e₂.sp, sp]).mono (fun _ _ h => h) fun _ _ _ => trivial)
    (e₁.call a₁) (e₂.call a₂) fun w₁ w₂ hw₁ hw₂ => ?_
  exact rel_taint [rb] (by rw [hw₁.sp, hw₂.sp, sp]) (fun r hr => by
    rw [List.mem_singleton.mp hr, hw₁.keep _ hv h30, hw₂.keep _ hv h30, a₁.base, a₂.base]) check₂

end VG.Proof.Sha3.AArch64.Hybrid.X3
