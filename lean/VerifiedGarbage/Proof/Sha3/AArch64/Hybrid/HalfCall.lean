module

public import VerifiedGarbage.Proof.AesGcm.AArch64.RelBase
public import VerifiedGarbage.Proof.Sha3.AArch64.Neon.X2Call
public import VerifiedGarbage.Proof.MlKem.AArch64.Wp
public import VerifiedGarbage.Proof.Sha3.AArch64.Hybrid.Half
import VerifiedGarbage.Proof.Framework.AArch64.Call
import VerifiedGarbage.Proof.Sha3.AArch64.Call
import VerifiedGarbage.Proof.Framework.AArch64.Lit
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Sha3.AArch64.Hybrid.HalfLit
meta import VerifiedGarbage.Proof.AesGcm.AArch64.RelBase
meta import VerifiedGarbage.Proof.Framework.AArch64.Lit
meta import VerifiedGarbage.Proof.Sha3.AArch64.Hybrid.HalfLit

/-! # Calling half of Keccak-f[1600] on two states beside all of it on a third -/

-- separate module: `thash4`'s proofs change more often than this and import more

@[expose] public section

namespace VG.Proof.Sha3.AArch64.Hybrid.Half

open VG VG.AArch64
open VG.Impl.Sha3.AArch64.Hybrid.Half
open VG.Proof.Sha3.AArch64.Neon
open VG.Proof.Sha3.AArch64.Neon.X2 (callR volatile volatile_or pairAt_stateX2 stateX2_of_pairAt)
open VG.Proof.Sha3.AArch64.Hybrid.X3 (pairAt_frame stateAt_frame)
open VG.Proof.MlKem.AArch64 (Keep)
open VG.Proof.AesGcm.AArch64 (Eq2 TT rel_seq rel_taint)
open VG.Spec.Sha3 (keccakF stateAt)

/-- The states at `p` and `st`, and the working space at `q`, in the registers of a call and in memory. -/
structure CallAt (rb : Reg) (o₁ o₂ : Nat) (p st q : Addr) (s : State) : Prop where
  base : s.gpr rb = p
  hst : p + BitVec.ofNat 64 o₁ = st
  hq : p + BitVec.ofNat 64 o₂ = q
  d01 : (pairR p).Disjoint (X3.stR st)
  d02 : (pairR p).Disjoint (callR q)
  d12 : (X3.stR st).Disjoint (callR q)
  cov : Covers [pairR p, X3.stR st, callR q] s.wr

/-- Before the call. -/
structure Entry (h : BitVec 16) (p st q : Addr) (s t : State) : Prop where
  x0 : t.gpr .x0 = p
  x1 : t.gpr .x1 = st
  x2 : t.gpr .x2 = q
  x3 : t.gpr .x3 = h.setWidth 64
  other : ∀ r, r ∉ volatile → t.gpr r = s.gpr r
  mem : t.mem = s.mem.writeW (q + BitVec.ofNat 64 128) (s.gpr .x30)
  rd : t.rd = s.rd
  wr : t.wr = s.wr
  sp : t.sp = s.sp
  vec : t.v = s.v

variable {rb : Reg} {o₁ o₂ : Nat} {h : BitVec 16} {p st q : Addr}

/-- The regions the function is given. -/
abbrev rs (p st q : Addr) : List Region := [pairR p, X3.stR st, Neon.X2.scrR q]

theorem CallAt.slot {s : State} (c : CallAt rb o₁ o₂ p st q s) : InRegions s.wr (q + BitVec.ofNat 64 128) 8 :=
  c.cov _ _ ⟨callR q, by simp, Offset.contains_base q (by decide) (by decide)⟩

theorem entry_ok {s : State} (c : CallAt rb o₁ o₂ p st q s) (hv : rb ∉ volatile) (h₁ : o₁ < 4096) (h₂ : o₂ < 4096) :
    WP isa (.block [.addImm .x .x2 rb o₂, .str .x .x30 .x2 128, .addImm .x .x0 rb 0, .addImm .x .x1 rb o₁, .movz .x .x3 h 0]) s
      (Entry h p st q s) := by
  have nv : ∀ {r d : Reg}, r ∉ volatile → d ∈ volatile → r ≠ d := fun a b e => a (e ▸ b)
  refine wp_addImm h₂ fun a ha => ?_
  have e2 : a.gpr .x2 = q := by rw [ha.gpr, c.base, c.hq]
  refine wp_str (a := q + BitVec.ofNat 64 128) ⟨by decide, by decide⟩ (by rw [e2]) (by rw [ha.wr]; exact c.slot)
    fun b hb => wp_addImm (by decide) fun u hu => wp_addImm h₁ fun d hd => wp_movz fun w hw => wp_nil ?_
  refine ⟨?_, ?_, ?_, ?_, fun r hr => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hw.other _ (by decide), hd.other _ (by decide), hu.gpr, hb.gpr, ha.other _ (nv hv (by decide)), c.base, BitVec.add_zero]
  · rw [hw.other _ (by decide), hd.gpr, hu.other _ (nv hv (by decide)), hb.gpr, ha.other _ (nv hv (by decide)), c.base, c.hst]
  · rw [hw.other _ (by decide), hd.other _ (by decide), hu.other _ (by decide), hb.gpr, e2]
  · rw [hw.gpr]
  · rw [hw.other _ (nv hr (by decide)), hd.other _ (nv hr (by decide)), hu.other _ (nv hr (by decide)), hb.gpr,
      ha.other _ (nv hr (by decide))]
  · rw [hw.mem, hd.mem, hu.mem, hb.mem, ha.mem, ha.other _ (by decide)]
  · rw [hw.rd, hd.rd, hu.rd, hb.rd, ha.rd]
  · rw [hw.wr, hd.wr, hu.wr, hb.wr, ha.wr]
  · rw [hw.sp, hd.sp, hu.sp, hb.sp, ha.sp]
  · rw [hw.vec, hd.vec, hu.vec, hb.vec, ha.vec]

theorem ent_gpr (s : State) (rd wr : List Region) {r : Reg} (h : r ∉ linkRegs) :
    (s.callEntry.withRegions rd wr).gpr r = s.gpr r := by
  simp only [State.withRegions_gpr]; exact State.callEntry_gpr s h

theorem scr_sub (q : Addr) : Region.Sub (Neon.X2.scrR q) (callR q) := Region.sub_prefix (by decide)

theorem Entry.pre {s t : State} (c : CallAt rb o₁ o₂ p st q s) (e : Entry h p st q s t) :
    K.pre (t.callEntry.withRegions [] (rs p st q)) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [State.withRegions_wr, ent_gpr t _ _ (show Reg.x0 ∉ linkRegs by decide), ent_gpr t _ _ (show Reg.x1 ∉ linkRegs by decide),
      ent_gpr t _ _ (show Reg.x2 ∉ linkRegs by decide), e.x0, e.x1, e.x2]
  · exact c.d01
  · exact c.d02.sub_right (scr_sub q)
  · exact c.d12.sub_right (scr_sub q)

theorem Entry.covers {s t : State} (c : CallAt rb o₁ o₂ p st q s) (e : Entry h p st q s t) : Covers (rs p st q) t.wr := by
  rw [e.wr]
  refine Covers.trans (Covers.of_sub fun r hr => ?_) c.cov
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact ⟨pairR p, by simp, 0, (BitVec.add_zero p).symm, Nat.le_of_eq (Nat.zero_add _)⟩
  · exact ⟨X3.stR st, by simp, 0, (BitVec.add_zero st).symm, Nat.le_of_eq (Nat.zero_add _)⟩
  · exact ⟨callR q, by simp, 0, (BitVec.add_zero q).symm, by simp only [Neon.X2.scrR, callR]; decide⟩

/-- After the call, before the return address is read back. -/
structure Exit (h : BitVec 16) (p st q : Addr) (s t : State) : Prop where
  keep : ∀ r, r ∉ volatile → r ≠ .x30 → t.gpr r = s.gpr r
  link : t.mem.readW (q + BitVec.ofNat 64 128) 64 = s.gpr .x30
  rd : t.rd = s.rd
  wr : t.wr = s.wr
  sp : t.sp = s.sp
  frame : Frame [pairR p, X3.stR st, callR q] s.mem t.mem
  pair : ∀ A B, PairAt s.mem p A B → PairAt t.mem p (go (base (h.setWidth 64)) 12 A) (go (base (h.setWidth 64)) 12 B)
  third : stateAt t.mem st = keccakF (stateAt s.mem st)
  vec : ∀ r ∈ preservedV, (t.v r).extractLsb' 0 64 = (s.v r).extractLsb' 0 64

theorem depth : code.aarch64Depth = 0 := by lit_decide

theorem Entry.call {s t : State} (c : CallAt rb o₁ o₂ p st q s) (e : Entry h p st q s t) :
    WP isa (.call "vg_keccak_f1600_x2half_x1_sha3" code) t (Exit h p st q s) := by
  have f : Frame [callR q] s.mem t.mem := by
    rw [e.mem]; exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Offset.contains_base _ (by decide) (by decide))
  have hc := e.covers c
  refine callVD (k := K) (rd := []) (wr := rs p st q) correct (e.pre c)
    (Covers.right hc) hc (D := 0) (by rw [depth]) (by decide) (fun u rd wr sp fr g vcs post => ?_)
  have fr : Frame (rs p st q) t.mem u.mem := fun a ha => fr a fun r hr => by
    rcases List.mem_append.mp hr with hr | hr
    · exact ha r hr
    · rw [List.mem_singleton.mp hr]; intro hx; simp [Region.Contains] at hx
  simp only [K, State.withRegions_mem, State.callEntry_mem, ent_gpr t _ _ (show Reg.x0 ∉ linkRegs by decide),
    ent_gpr t _ _ (show Reg.x1 ∉ linkRegs by decide), ent_gpr t _ _ (show Reg.x3 ∉ linkRegs by decide), e.x0, e.x1, e.x3] at post
  refine ⟨fun r hr h30 => ?_, ?_, rd.trans e.rd, wr.trans e.wr, sp.trans e.sp, ?_, fun A B hP => ?_, ?_,
    fun r hr => by rw [vcs r hr, e.vec]⟩
  · rcases volatile_or r hr with h' | h'
    · exact absurd h' h30
    · rw [g r h'.1 h'.2.1]; exact e.other r hr
  · rw [fr.readW (r := ⟨q + BitVec.ofNat 64 128, 8⟩) (Region.contains_self _ _) (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      have hs : Region.Sub ⟨q + BitVec.ofNat 64 128, 8⟩ (callR q) := Offset.sub_base q (by decide)
      rcases hr with rfl | rfl | rfl
      · exact (c.d02.sub_right hs).symm
      · exact (c.d12.sub_right hs).symm
      · exact Offset.disjoint_base q (by decide) (by decide)) (by decide), e.mem, Mem.readW_writeW_self64]
  · refine (f.sub fun r hr => ?_).trans (fr.sub fun r hr => ?_)
    · rw [List.mem_singleton.mp hr]; exact ⟨_, by simp, fun _ h => h⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact ⟨_, by simp, fun _ h => h⟩
      · exact ⟨X3.stR st, by simp, fun _ h => h⟩
      · exact ⟨callR q, by simp, scr_sub q⟩
  · have hP' := stateX2_of_pairAt (pairAt_frame hP f (by simpa using c.d02))
    rw [hP'.1, hP'.2] at post
    rw [← post.1, ← post.2.1]
    exact pairAt_stateX2 _ _
  · rw [post.2.2, stateAt_frame f (by simpa using c.d12)]

/-- A call permutes the third state and does half of the rounds of the pair. -/
theorem call_keep {s : State} {A B : Spec.Sha3.State} (c : CallAt rb o₁ o₂ p st q s) (hv : rb ∉ volatile)
    (h30 : rb ≠ .x30) (h₁ : o₁ < 4096) (h₂ : o₂ < 4096) (h₈ : o₂ % 8 = 0) (hP : PairAt s.mem p A B) :
    WP isa (Impl.Sha3.AArch64.Hybrid.Half.call rb o₁ o₂ h) s fun t => Keep volatile s t ∧
      Frame [pairR p, X3.stR st, callR q] s.mem t.mem ∧
      PairAt t.mem p (go (base (h.setWidth 64)) 12 A) (go (base (h.setWidth 64)) 12 B) ∧
      stateAt t.mem st = keccakF (stateAt s.mem st) := by
  refine WP.seq (WP.mono (entry_ok c hv h₁ h₂) fun a ha => WP.seq (WP.mono (ha.call c) fun b hb => ?_))
  refine wp_ldr (a := q + BitVec.ofNat 64 128) ⟨by omega, by omega⟩
    (by rw [hb.keep _ hv h30, c.base, BitVec.ofNat_add, ← BitVec.add_assoc, c.hq])
    (by rw [hb.rd, hb.wr]; obtain ⟨R, hR, hc⟩ := c.slot; exact ⟨R, List.mem_append_right _ hR, hc⟩)
    fun t ht => wp_nil ⟨⟨fun r hr => ?_, ht.rd.trans hb.rd, ht.wr.trans hb.wr, ht.sp.trans hb.sp,
      fun r hr => by rw [ht.vec]; exact hb.vec r hr⟩, ?_, ?_, ?_⟩
  · by_cases e : r = .x30
    · subst e; rw [ht.gpr, hb.link]
    · rw [ht.other r e, hb.keep r hr e]
  · rw [ht.mem]; exact hb.frame
  · rw [ht.mem]; exact hb.pair A B hP
  · rw [ht.mem]; exact hb.third

/-- It leaks only its public pointers. -/
theorem call_relCT {σ₁ σ₂ : State} (a₁ : CallAt rb o₁ o₂ p st q σ₁) (a₂ : CallAt rb o₁ o₂ p st q σ₂)
    (hv : rb ∉ volatile) (h30 : rb ≠ .x30) (h₁ : o₁ < 4096) (h₂ : o₂ < 4096) (sp : σ₁.sp = σ₂.sp)
    (check₁ : ∃ hc, (VG.AArch64.taint.check (Taint.ofRegs [rb]) (.block [.addImm .x .x2 rb o₂, .str .x .x30 .x2 128,
      .addImm .x .x0 rb 0, .addImm .x .x1 rb o₁, .movz .x .x3 h 0]) hc).isSome = true)
    (check₂ : ∃ hc, (VG.AArch64.taint.check (Taint.ofRegs [rb]) (.block [.ldr .x .x30 rb (o₂ + 128)]) hc).isSome = true) :
    RelCT isa (Eq2 σ₁ σ₂) (Impl.Sha3.AArch64.Hybrid.Half.call rb o₁ o₂ h) TT := by
  refine rel_seq (rel_taint [rb] sp (fun r hr => by rw [List.mem_singleton.mp hr, a₁.base, a₂.base]) check₁)
    (entry_ok a₁ hv h₁ h₂) (entry_ok a₂ hv h₁ h₂) fun v₁ v₂ e₁ e₂ => ?_
  refine rel_seq ((RelCT.call (k := K) correct ct [] (rs p st q) fun a b ⟨ha, hb⟩ => by
        subst ha hb
        refine ⟨e₁.pre a₁, e₂.pre a₂, ⟨?_, ?_, ?_, ?_, ?_⟩, Covers.right (e₁.covers a₁), e₁.covers a₁,
          Covers.right (e₂.covers a₂), e₂.covers a₂⟩
        · rw [ent_gpr _ _ _ (by decide), ent_gpr _ _ _ (by decide), e₁.x0, e₂.x0]
        · rw [ent_gpr _ _ _ (by decide), ent_gpr _ _ _ (by decide), e₁.x1, e₂.x1]
        · rw [ent_gpr _ _ _ (by decide), ent_gpr _ _ _ (by decide), e₁.x2, e₂.x2]
        · rw [ent_gpr _ _ _ (by decide), ent_gpr _ _ _ (by decide), e₁.x3, e₂.x3]
        · simp only [State.withRegions_sp, State.callEntry_sp, e₁.sp, e₂.sp, sp]).mono (fun _ _ h => h) fun _ _ _ => trivial)
    (e₁.call a₁) (e₂.call a₂) fun w₁ w₂ hw₁ hw₂ => ?_
  exact rel_taint [rb] (by rw [hw₁.sp, hw₂.sp, sp]) (fun r hr => by
    rw [List.mem_singleton.mp hr, hw₁.keep _ hv h30, hw₂.keep _ hv h30, a₁.base, a₂.base]) check₂

end VG.Proof.Sha3.AArch64.Hybrid.Half
