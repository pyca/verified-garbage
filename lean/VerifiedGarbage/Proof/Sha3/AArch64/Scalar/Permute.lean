module

public import VerifiedGarbage.Proof.Sha3.AArch64.Scalar.Core
import VerifiedGarbage.Proof.Framework.AArch64.Simd64
import VerifiedGarbage.Proof.Sha3.AArch64.Link
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.Offset

/-!
# Keccak-f[1600] on AArch64, in general registers: entry and exit, and the permutation

Saving the callee-saved registers in vector registers and restoring them,
and loading and storing the lanes, each pending its rotation.
-/

@[expose] public section

namespace VG.Proof.Sha3.AArch64.Scalar

open VG VG.AArch64 VG.Impl.Sha3.AArch64.Scalar
open VG.Proof.Sha3.AArch64

/-- The permissions and the stack pointer are kept. -/
structure Env (s t : State) : Prop where
  rd : t.rd = s.rd
  wr : t.wr = s.wr
  sp : t.sp = s.sp

theorem Env.refl (s : State) : Env s s := ⟨rfl, rfl, rfl⟩
theorem Env.trans {s t u : State} (h : Env s t) (g : Env t u) : Env s u :=
  ⟨g.rd.trans h.rd, g.wr.trans h.wr, g.sp.trans h.sp⟩
theorem Env.upd {s t : State} {d : Reg} {v : BitVec 64} (u : Upd s t d v) : Env s t := ⟨u.rd, u.wr, u.sp⟩

/-- `v` is `s` with the doublewords of `d` set to `x`. -/
structure Dup (s t : State) (d : VReg) (x : BitVec 64) : Prop where
  v : vdword (t.v d) 0 = x
  other : ∀ r, r ≠ d → t.v r = s.v r
  gpr : t.gpr = s.gpr
  mem : t.mem = s.mem
  env : Env s t

theorem wp_dup {d : VReg} {n : Reg} {is : List Instr} {s : State} {Q : State → Prop}
    (k : ∀ t, Dup s t d (s.gpr n) → WP isa (.block is) t Q) : WP isa (.block (.vop (.dup .d2 d n) :: is)) s Q := by
  refine WP.cons (s' := s.setV d (ofVDwords (s.gpr n) (s.gpr n))) rfl (k _ ⟨?_, fun r hr => ?_, rfl, rfl, rfl, rfl, rfl⟩)
  · rw [RegUpd.v_setV, ite_eq_left rfl, vdword_ofVDwords_0]
  · rw [RegUpd.v_setV, ite_eq_right hr]

theorem wp_umov {d : Reg} {n : VReg} {is : List Instr} {s : State} {Q : State → Prop}
    (k : ∀ t, Upd s t d (vdword (s.v n) 0) → WP isa (.block is) t Q) : WP isa (.block (.umov .x d n 0 :: is)) s Q :=
  WP.cons (s' := s.write .x d (vdword (s.v n) 0)) rfl (k _ (Upd.write64 _ _ _))

/-! ## The callee-saved registers -/

theorem keptVec_inj : ∀ i < 10, ∀ j < 10, keptVec i = keptVec j → i = j := by decide
theorem keptReg_inj : ∀ i < 10, ∀ j < 10, keptReg i = keptReg j → i = j := by decide
theorem keptReg_all : ∀ r ∈ preserved, r ≠ .x28 → ∃ i < 10, keptReg i = r := by decide
theorem keptReg_ne : ∀ i < 10, keptReg i ≠ .x28 := by decide

/-- The registers the code keeps are `o`'s, in vector registers. -/
def Saved (o s : State) : Prop := ∀ i < 10, vdword (s.v (keptVec i)) 0 = o.gpr (keptReg i)

theorem Saved.congr {o s t : State} (h : Saved o s) (hv : ∀ i < 10, t.v (keptVec i) = s.v (keptVec i)) : Saved o t :=
  fun i hi => by rw [hv i hi]; exact h i hi

theorem save_ok (s : State) : WP isa (.block save) s fun t =>
    Saved s t ∧ t.gpr = s.gpr ∧ t.mem = s.mem ∧ Env s t ∧ ∀ r, (∀ i < 10, r ≠ keptVec i) → t.v r = s.v r := by
  suffices h : ∀ k ≤ 10, WP isa (.block ((List.range k).map fun i => .vop (.dup .d2 (keptVec i) (keptReg i)))) s fun t =>
      (∀ i < k, vdword (t.v (keptVec i)) 0 = s.gpr (keptReg i)) ∧ t.gpr = s.gpr ∧ t.mem = s.mem ∧ Env s t ∧
        ∀ r, (∀ i < 10, r ≠ keptVec i) → t.v r = s.v r from h 10 (Nat.le_refl _)
  intro k hk
  induction k with
  | zero => exact wp_nil ⟨fun i hi => absurd hi (Nat.not_lt_zero _), rfl, rfl, .refl s, fun _ _ => rfl⟩
  | succ k ih =>
    rw [List.range_succ, List.map_append, WP.block_append_iff]
    refine WP.mono (ih (by omega)) fun t ⟨h1, h2, h3, h4, h5⟩ => wp_dup fun u d => wp_nil ⟨fun i hi => ?_,
      d.gpr.trans h2, d.mem.trans h3, h4.trans d.env, fun r hr => (d.other r (hr k (by omega))).trans (h5 r hr)⟩
    by_cases hik : i = k
    · subst hik; rw [d.v, h2]
    · rw [d.other _ fun e => hik (keptVec_inj i (by omega) k (by omega) e)]
      exact h1 i (by omega)

theorem restore_ok {o s : State} (hs : Saved o s) : WP isa (.block restore) s fun t =>
    (∀ r ∈ preserved, r ≠ .x28 → t.gpr r = o.gpr r) ∧ (∀ r, (∀ i < 10, r ≠ keptReg i) → t.gpr r = s.gpr r) ∧
      t.mem = s.mem ∧ t.v = s.v ∧ Env s t := by
  suffices h : ∀ k ≤ 10, WP isa (.block ((List.range k).map fun i => .umov .x (keptReg i) (keptVec i) 0)) s fun t =>
      (∀ i < k, t.gpr (keptReg i) = o.gpr (keptReg i)) ∧ (∀ r, (∀ i < 10, r ≠ keptReg i) → t.gpr r = s.gpr r) ∧
        t.mem = s.mem ∧ t.v = s.v ∧ Env s t by
    refine WP.mono (h 10 (Nat.le_refl _)) fun t ⟨h1, h2⟩ => ⟨fun r hr h28 => ?_, h2⟩
    obtain ⟨i, hi, rfl⟩ := keptReg_all r hr h28
    exact h1 i hi
  intro k hk
  induction k with
  | zero => exact wp_nil ⟨fun i hi => absurd hi (Nat.not_lt_zero _), fun _ _ => rfl, rfl, rfl, .refl s⟩
  | succ k ih =>
    rw [List.range_succ, List.map_append, WP.block_append_iff]
    refine WP.mono (ih (by omega)) fun t ⟨h1, h2, h3, h4, h5⟩ => wp_umov fun u d => wp_nil ⟨fun i hi => ?_,
      fun r hr => ?_, d.mem.trans h3, d.vec.trans h4, h5.trans (.upd d)⟩
    · by_cases hik : i = k
      · subst hik; rw [d.gpr, h4]; exact hs i (by omega)
      · rw [d.other _ fun e => hik (keptReg_inj i (by omega) k (by omega) e)]
        exact h1 i (by omega)
    · rw [d.other r fun e => hr k (by omega) e]
      exact h2 r hr

/-! ## The lanes -/

theorem lreg_inj : ∀ i < 25, ∀ j < 25, lreg i = lreg j → i = j := by decide
theorem lreg_ne : ∀ i < 25, lreg i ≠ .x16 ∧ lreg i ≠ .x17 ∧ lreg i ≠ .x30 ∧ lreg i ≠ .x28 := by decide
theorem reg0 (i : Nat) : reg 0 i = lreg i := rfl
theorem pend_lt : ∀ i < 25, pend i < 64 := by decide
theorem pd_eq (i : Nat) : conf.pd i = pend i := rfl

theorem rotr_zero (x : BitVec 64) : x.rotateRight 0 = x := by
  ext j hj; simp [BitVec.getElem_rotateRight, hj]

theorem rotr_back (x : BitVec 64) {k : Nat} (hk : k < 64) (h0 : k ≠ 0) : (x.rotateRight k).rotateRight (64 - k) = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_rotateRight, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt (show 64 - k < 64 by omega)]
  split
  · split
    · rename_i h1 h2; omega
    · rename_i h1 h2
      rw [show 64 - k + i - (64 - k) = i by omega]
      simp [show 64 - k + i < 64 by omega]
  · rename_i h1
    simp only [hi, decide_true, Bool.true_and]
    split
    · congr 1; omega
    · omega

theorem lanes_upd {s t : State} {A : Spec.Sha3.State} (h : Lanes s A) {d : Reg} {x : BitVec 64} (u : Upd s t d x)
    (hd : d ∈ [Reg.x16, .x17, .x30, .x28] := by decide) : Lanes t A := fun i hi => by
  have hn := lreg_ne i hi
  rw [reg0, u.other _ (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    exacts [hn.1, hn.2.1, hn.2.2.1, hn.2.2.2])]
  exact h i hi

/-- Only the lanes' registers differ. -/
structure Loaded (s t : State) : Prop where
  other : ∀ r, (∀ i < 25, r ≠ lreg i) → t.gpr r = s.gpr r
  mem : t.mem = s.mem
  v : t.v = s.v
  env : Env s t

/-- Loading the lanes at `p + stride i + off`. -/
theorem load_ok {s : State} {b : Reg} (hb : ∀ i < 25, b ≠ lreg i) {stride off : Nat} (hd : stride % 8 = 0) (ho : off % 8 = 0)
    (hs : stride ≤ 16) (hoff : off < 16) {A : Spec.Sha3.State}
    (hin : ∀ i < 25, InRegions (s.rd ++ s.wr) (s.gpr b + BitVec.ofNat 64 (stride * i + off)) 8)
    (hA : ∀ i < 25, s.mem.readW (s.gpr b + BitVec.ofNat 64 (stride * i + off)) 64 = A[i]!) :
    WP isa (.block (load b stride off)) s fun t => Lanes t A ∧ Loaded s t := by
  suffices h : ∀ k ≤ 25, WP isa (.block ((List.range k).flatMap fun i => loadLane b i (stride * i + off))) s fun t =>
      (∀ i < k, t.gpr (lreg i) = A[i]!.rotateRight (pend i)) ∧ Loaded s t from
    WP.mono (h 25 (Nat.le_refl _)) fun t ⟨h1, h2⟩ => ⟨fun i hi => h1 i hi, h2⟩
  intro k hk
  induction k with
  | zero => exact wp_nil ⟨fun i hi => absurd hi (Nat.not_lt_zero _), fun _ _ => rfl, rfl, rfl, .refl s⟩
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, WP.block_append_iff]
    refine WP.mono (ih (by omega)) fun t ⟨h1, h2⟩ => ?_
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, loadLane, List.cons_append, List.nil_append]
    have hbt : t.gpr b = s.gpr b := h2.other b hb
    have e8 : (stride * k + off) % 8 = 0 := by
      rw [Nat.add_mod, Nat.mul_mod, hd, ho]; simp
    have eb : stride * k + off < 4096 * 8 := by
      have := Nat.mul_le_mul hs (show k ≤ 24 by omega)
      omega
    refine wp_ldr (a := s.gpr b + BitVec.ofNat 64 (stride * k + off)) ⟨e8, eb⟩ (by rw [hbt])
      (by rw [h2.env.rd, h2.env.wr]; exact hin k (by omega)) fun u d => ?_
    rw [h2.mem, hA k (by omega)] at d
    have fin : ∀ w, w.gpr (lreg k) = A[k]!.rotateRight (pend k) → (∀ r, r ≠ lreg k → w.gpr r = u.gpr r) →
        w.mem = u.mem → w.v = u.v → Env u w →
        (∀ i < k + 1, w.gpr (lreg i) = A[i]!.rotateRight (pend i)) ∧ Loaded s w := fun w e1 e2 e3 e4 e5 => by
      refine ⟨fun i hi => ?_, fun r hr => ?_, ?_, ?_, (h2.env.trans (.upd d)).trans e5⟩
      · by_cases hik : i = k
        · subst hik; exact e1
        · have hne : lreg i ≠ lreg k := fun e => hik (lreg_inj i (by omega) k (by omega) e)
          rw [e2 _ hne, d.other _ hne]; exact h1 i (by omega)
      · rw [e2 r (hr k (by omega)), d.other r (hr k (by omega))]; exact h2.other r hr
      · rw [e3, d.mem, h2.mem]
      · rw [e4, d.vec, h2.v]
    split
    · rename_i h0
      exact wp_nil (fin u (by rw [d.gpr, h0, rotr_zero]) (fun _ _ => rfl) rfl rfl (.refl u))
    · exact wp_ror (pend_lt k (by omega)) fun w d' => wp_nil
        (fin w (by rw [d'.gpr, d.gpr]) d'.other d'.mem d'.vec (.upd d'))

/-- Where the lanes are. -/
def laneRs (p : Addr) (stride off : Nat) : List Region :=
  (List.range 25).map fun i => ⟨p + BitVec.ofNat 64 (stride * i + off), 8⟩

/-- Storing the lanes at `p + stride i + off`. -/
theorem store_ok {s : State} {b : Reg} (hb : ∀ i < 25, b ≠ lreg i) {stride off : Nat} (hd : stride % 8 = 0) (ho : off % 8 = 0)
    (hs : stride ≤ 16) (h8 : 8 ≤ stride) (hoff : off < 16) {A : Spec.Sha3.State} (hl : Lanes s A)
    (hin : ∀ i < 25, InRegions s.wr (s.gpr b + BitVec.ofNat 64 (stride * i + off)) 8) :
    WP isa (.block (store b stride off)) s fun t =>
      (∀ i < 25, t.mem.readW (s.gpr b + BitVec.ofNat 64 (stride * i + off)) 64 = A[i]!) ∧
      Frame (laneRs (s.gpr b) stride off) s.mem t.mem ∧
      (∀ r, (∀ i < 25, r ≠ lreg i) → t.gpr r = s.gpr r) ∧ t.v = s.v ∧ Env s t := by
  suffices h : ∀ k ≤ 25, WP isa (.block ((List.range k).flatMap fun i => storeLane b i (stride * i + off))) s fun t =>
      (∀ i < k, t.mem.readW (s.gpr b + BitVec.ofNat 64 (stride * i + off)) 64 = A[i]!) ∧
      Frame (laneRs (s.gpr b) stride off) s.mem t.mem ∧ (∀ r, (∀ i < 25, r ≠ lreg i) → t.gpr r = s.gpr r) ∧
      t.v = s.v ∧ Env s t ∧ ∀ i < 25, k ≤ i → t.gpr (lreg i) = s.gpr (lreg i) from
    WP.mono (h 25 (Nat.le_refl _)) fun t ⟨h1, h2, h3, h4, h5, _⟩ => ⟨h1, h2, h3, h4, h5⟩
  intro k hk
  induction k with
  | zero =>
    exact wp_nil ⟨fun i hi => absurd hi (Nat.not_lt_zero _), Frame.refl _ _, fun _ _ => rfl, rfl, .refl s, fun _ _ _ => rfl⟩
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, WP.block_append_iff]
    refine WP.mono (ih (by omega)) fun t ⟨h1, h2, h3, h4, h5, h6⟩ => ?_
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, storeLane]
    have e8 : (stride * k + off) % 8 = 0 := by rw [Nat.add_mod, Nat.mul_mod, hd, ho]; simp
    have eb : stride * k + off < 4096 * 8 := by
      have := Nat.mul_le_mul hs (show k ≤ 24 by omega)
      omega
    have hk' : t.gpr (lreg k) = A[k]!.rotateRight (pend k) := by rw [h6 k (by omega) (Nat.le_refl _)]; exact hl k (by omega)
    have str : ∀ u, u.gpr (lreg k) = A[k]! → (∀ r, r ≠ lreg k → u.gpr r = t.gpr r) → u.mem = t.mem → u.v = t.v → Env t u →
        WP isa (.block [.str .x (lreg k) b (stride * k + off)]) u fun t =>
          (∀ i < k + 1, t.mem.readW (s.gpr b + BitVec.ofNat 64 (stride * i + off)) 64 = A[i]!) ∧
          Frame (laneRs (s.gpr b) stride off) s.mem t.mem ∧ (∀ r, (∀ i < 25, r ≠ lreg i) → t.gpr r = s.gpr r) ∧
          t.v = s.v ∧ Env s t ∧ ∀ i < 25, k + 1 ≤ i → t.gpr (lreg i) = s.gpr (lreg i) := fun u e1 e2 e3 e4 e5 => by
      refine wp_str (a := s.gpr b + BitVec.ofNat 64 (stride * k + off)) ⟨e8, eb⟩
        (by rw [e2 b (hb k (by omega)), h3 b hb]) (by rw [e5.wr, h5.wr]; exact hin k (by omega)) fun w d => wp_nil ?_
      have hm : w.mem = t.mem.writeW (s.gpr b + BitVec.ofNat 64 (stride * k + off)) A[k]! := by rw [d.mem, e1, e3]
      refine ⟨fun i hi => ?_, ?_, fun r hr => ?_, ?_, (h5.trans e5).trans ⟨d.rd, d.wr, d.sp⟩, fun i hi hki => ?_⟩
      · rw [hm]
        by_cases hik : i = k
        · subst hik; exact Mem.readW_writeW_self64 _ _ _
        · have hm' : stride * i + off + 8 ≤ stride * k + off := by
            have := Nat.mul_le_mul (Nat.le_refl stride) (show i + 1 ≤ k by omega)
            rw [Nat.mul_add, Nat.mul_one] at this
            omega
          rw [Mem.readW_writeW_sep (Offset.sep _ (.inl hm') (by omega) (by omega)) (by decide)]
          exact h1 i (by omega)
      · rw [hm]
        exact h2.writeW (r := ⟨s.gpr b + BitVec.ofNat 64 (stride * k + off), 8⟩)
          (List.mem_map.mpr ⟨k, List.mem_range.mpr (by omega), rfl⟩) _ (Region.contains_self _ _)
      · rw [d.gpr, e2 r (hr k (by omega))]; exact h3 r hr
      · rw [d.vec, e4, h4]
      · rw [d.gpr, e2 _ fun e => by have := lreg_inj i hi k (by omega) e; omega]
        exact h6 i hi (by omega)
    split
    · rename_i h0
      exact str t (by rw [hk', h0, rotr_zero]) (fun _ _ => rfl) rfl rfl (.refl t)
    · rename_i h0
      simp only [List.cons_append, List.nil_append]
      have hp := pend_lt k (by omega)
      exact wp_ror (by omega) fun u d => str u (by rw [d.gpr, hk', rotr_back _ hp h0]) d.other d.mem d.vec (.upd d)

/-! ## Around the core -/

/-- What holds between the entry from `o` and the exit. -/
structure Ctx (o s : State) : Prop where
  saved : Saved o s
  vp : ∀ r ∈ preservedV, s.v r = o.v r
  env : Env o s
  x28 : s.gpr .x28 = o.gpr .x28

theorem keptVec_ne : ∀ i < 10, keptVec i ≠ .v27 ∧ keptVec i ≠ .v28 ∧ keptVec i ≠ .v29 ∧ keptVec i ≠ .v30 ∧
    keptVec i ≠ .v31 ∧ keptVec i ≠ .v0 ∧ keptVec i ≠ .v1 ∧ keptVec i ≠ .v2 ∧ keptVec i ∉ preservedV := by decide

/-- The vector registers that hold arguments. -/
def argVec : List VReg := [.v0, .v1, .v2, .v29, .v30, .v31]

theorem argVec_ne : ∀ r ∈ argVec, r ∉ preservedV ∧ ∀ i < 10, keptVec i ≠ r := by decide

theorem Ctx.ofV {o s t : State} (h : Ctx o s) (hv : t.v = s.v) (he : Env s t) (hx : t.gpr .x28 = s.gpr .x28) :
    Ctx o t :=
  ⟨h.saved.congr fun _ _ => by rw [hv], fun r hr => by rw [hv]; exact h.vp r hr, h.env.trans he, hx.trans h.x28⟩

theorem Ctx.upd {o s t : State} (h : Ctx o s) {d : Reg} {x : BitVec 64} (u : Upd s t d x)
    (hd : d ≠ .x28 := by decide) : Ctx o t :=
  h.ofV u.vec (.upd u) (u.other _ (Ne.symm hd))

theorem Ctx.dup {o s t : State} (h : Ctx o s) {d : VReg} (hd : d ∈ argVec) {x : BitVec 64} (u : Dup s t d x) : Ctx o t :=
  ⟨h.saved.congr fun i hi => u.other _ ((argVec_ne d hd).2 i hi),
    fun r hr => (u.other r fun e => (argVec_ne d hd).1 (e ▸ hr)).trans (h.vp r hr), h.env.trans u.env,
    by rw [u.gpr]; exact h.x28⟩

theorem Ctx.core {o s t : State} (h : Ctx o s) (k : CoreKeep s t) : Ctx o t :=
  ⟨h.saved.congr fun i hi => k.v _ (keptVec_ne i hi).1 (keptVec_ne i hi).2.1,
    fun r hr => (k.v r (by rintro rfl; exact absurd hr (by decide)) (by rintro rfl; exact absurd hr (by decide))).trans
      (h.vp r hr),
    h.env.trans ⟨k.rd, k.wr, k.sp⟩, k.x28.trans h.x28⟩

/-- Entry: the registers saved. -/
theorem enter_ok (s : State) : WP isa (.block save) s fun t => Ctx s t ∧ t.gpr = s.gpr ∧ t.mem = s.mem :=
  WP.mono (save_ok s) fun _ ⟨h1, h2, h3, h4, h5⟩ =>
    ⟨⟨h1, fun r hr => h5 r fun i hi e => (keptVec_ne i hi).2.2.2.2.2.2.2.2 (e ▸ hr), h4, by rw [h2]⟩, h2, h3⟩

/-- Exit: the registers restored. -/
theorem exit_ok {o s : State} (h : Ctx o s) : WP isa (.block restore) s fun t =>
    abiPreserved o t ∧ t.mem = s.mem ∧ t.v = s.v ∧ Env s t ∧ ∀ r, r ∉ preserved → t.gpr r = s.gpr r :=
  WP.mono (restore_ok h.saved) fun t ⟨h1, h2, h3, h4, h5⟩ =>
    ⟨⟨fun r hr => by
        by_cases h28 : r = .x28
        · subst h28; rw [h2 _ (fun i hi => (keptReg_ne i hi).symm)]; exact h.x28
        · exact h1 r hr h28,
      h5.sp.trans h.env.sp, fun r hr => by rw [h4, h.vp r hr]⟩, h3, h4, h5,
      fun r hr => h2 r fun i hi e => hr (e ▸ (show ∀ i < 10, keptReg i ∈ preserved by decide) i hi)⟩

theorem b16 : ∀ i < 25, Reg.x16 ≠ lreg i := by decide

/-- The state whose lanes are at `p + stride i + off`. -/
def stateFrom (m : Mem) (p : Addr) (stride off : Nat) : Spec.Sha3.State :=
  Vector.ofFn fun i => m.readW (p + BitVec.ofNat 64 (stride * i.val + off)) 64

theorem stateFrom_get (m : Mem) (p : Addr) (stride off : Nat) {i : Nat} (hi : i < 25) :
    (stateFrom m p stride off)[i]! = m.readW (p + BitVec.ofNat 64 (stride * i + off)) 64 := by
  rw [getElem!_eq _ hi]; simp only [stateFrom, Vector.getElem_ofFn]

theorem eq_stateFrom {m : Mem} {p : Addr} {stride off : Nat} {A : Spec.Sha3.State}
    (h : ∀ i < 25, m.readW (p + BitVec.ofNat 64 (stride * i + off)) 64 = A[i]!) : stateFrom m p stride off = A := by
  apply Vector.ext
  intro i hi
  rw [← getElem!_eq _ hi, ← getElem!_eq _ hi, stateFrom_get _ _ _ _ hi, h i hi]

theorem stateFrom_congr {m m' : Mem} {p : Addr} {stride off : Nat}
    (h : ∀ i < 25, m'.readW (p + BitVec.ofNat 64 (stride * i + off)) 64 = m.readW (p + BitVec.ofNat 64 (stride * i + off)) 64) :
    stateFrom m' p stride off = stateFrom m p stride off :=
  eq_stateFrom fun i hi => by rw [h i hi, stateFrom_get _ _ _ _ hi]

theorem stateFrom_stateAt (m : Mem) (p : Addr) : stateFrom m p 8 0 = Spec.Sha3.stateAt m p := rfl

open VG VG.AArch64 VG.Impl.Sha3.AArch64.Scalar
open VG.Proof.Sha3.AArch64
open VG.Spec.Sha3 (keccakF stateAt)

/-- Loading the state at the pointer in `x16`, then the 24 rounds, whose frame is the 32 bytes below
the stack pointer. -/
theorem run_ok {o s : State} (hc : Ctx o s) {stride off : Nat} (hd : stride % 8 = 0) (ho : off % 8 = 0)
    (hs : stride ≤ 16) (hoff : off < 16)
    (hin : ∀ i < 25, InRegions (s.rd ++ s.wr) (s.gpr .x16 + BitVec.ofNat 64 (stride * i + off)) 8)
    (hsp : 32 ≤ s.sp.toNat) {Q : State → Prop}
    (hQ : ∀ t, Ctx o t → Lanes t (keccakF (stateFrom s.mem (s.gpr .x16) stride off)) →
      (∀ r ∈ argVec, t.v r = s.v r) → Env s t → Frame [⟨s.sp - 32, 32⟩] s.mem t.mem → Q t) :
    WP isa (.block (load .x16 stride off)) s fun t => WP isa callCore t Q := by
  refine WP.mono (load_ok (A := stateFrom s.mem (s.gpr .x16) stride off) b16 hd ho hs hoff hin
    fun i hi => (stateFrom_get _ _ _ _ hi).symm) fun t ⟨hl, h⟩ => ?_
  refine callCore_ok hl (by rw [h.env.sp]; exact hsp) fun v hv k => ?_
  refine hQ v ((hc.ofV h.v h.env (h.other _ (by decide))).core k) hv (fun r hr => ?_) (h.env.trans ⟨k.rd, k.wr, k.sp⟩) ?_
  · have : r ≠ .v27 ∧ r ≠ .v28 := by revert r; decide
    rw [k.v r this.1 this.2, h.v]
  · have := k.frame
    rw [h.env.sp, h.mem] at this
    exact this

/-- Storing the lanes the rounds leave, at the pointer in the low doubleword of `n`. -/
theorem put_ok {o t : State} (c : Ctx o t) {A : Spec.Sha3.State} (l : Lanes t A) {n : VReg} {p : Addr}
    (hv : vdword (t.v n) 0 = p) {stride off : Nat} (hd : stride % 8 = 0) (ho : off % 8 = 0) (hs : stride ≤ 16)
    (h8 : 8 ≤ stride) (hoff : off < 16) (hin : ∀ i < 25, InRegions t.wr (p + BitVec.ofNat 64 (stride * i + off)) 8)
    {is : List Instr} {Q : State → Prop}
    (h : ∀ u, Ctx o u → u.v = t.v → u.gpr .x16 = p →
      (∀ i < 25, u.mem.readW (p + BitVec.ofNat 64 (stride * i + off)) 64 = A[i]!) →
      Frame (laneRs p stride off) t.mem u.mem → WP isa (.block is) u Q) :
    WP isa (.block (.umov .x .x16 n 0 :: (store .x16 stride off ++ is))) t Q := by
  refine wp_umov fun u d => ?_
  have hx : u.gpr .x16 = p := by rw [d.gpr, hv]
  have cu := c.upd d
  rw [WP.block_append_iff]
  refine WP.mono (store_ok b16 hd ho hs h8 hoff (lanes_upd l d) fun i hi => by
    rw [hx, d.wr]; exact hin i hi) fun w ⟨r, f, g, vw, e⟩ => ?_
  rw [hx] at r f
  refine h w (cu.ofV vw e (g _ (by decide))) (vw.trans d.vec) ?_ r (by rw [← d.mem]; exact f)
  rw [g _ b16]; exact hx

theorem permuteMain_ok (s : State) (hw : (⟨s.gpr .x0, 200⟩ : Region) ∈ s.wr) (hsp : 32 ≤ s.sp.toNat) :
    WP isa permuteMain s fun t => abiPreserved s t ∧ Proof.Sha3.permuteAArch64.post s t := by
  have inS : ∀ i < 25, InRegions s.wr (s.gpr .x0 + BitVec.ofNat 64 (8 * i + 0)) 8 := fun i hi =>
    ⟨⟨s.gpr .x0, 200⟩, hw, Offset.contains_base _ (by omega) (by omega)⟩
  unfold permuteMain
  refine WP.seq ?_
  simp only [List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (enter_ok s) fun t₁ ⟨c₁, g₁, m₁⟩ => ?_
  refine wp_dup fun t₂ d₂ => wp_umov fun t₄ d₄ => ?_
  have c₄ : Ctx s t₄ := (c₁.dup (by decide) d₂).upd d₄
  have v29 : vdword (t₄.v .v29) 0 = s.gpr .x0 := by rw [d₄.vec, d₂.v, g₁]
  have x16 : t₄.gpr .x16 = s.gpr .x0 := by rw [d₄.gpr, d₂.v, g₁]
  have m₄ : t₄.mem = s.mem := by rw [d₄.mem, d₂.mem, m₁]
  have inr : ∀ a, InRegions s.wr a 8 → InRegions (t₄.rd ++ t₄.wr) a 8 := fun a ⟨R, hR, hc⟩ =>
    ⟨R, List.mem_append_right _ (by rw [c₄.env.wr]; exact hR), hc⟩
  refine WP.mono (run_ok c₄ (by decide) (by decide) (by decide) (by decide)
    (fun i hi => by rw [x16]; exact inr _ (inS i hi)) (by rw [c₄.env.sp]; exact hsp)
    fun t₅ c₅ l₅ a₅ e₅ f₅ => ?_) fun _ h => WP.seq h
  · rw [x16, m₄, stateFrom_stateAt] at l₅
    simp only [List.cons_append, List.nil_append]
    refine wp_umov fun t₆ d₆ => ?_
    rw [WP.block_append_iff]
    have x16' : t₆.gpr .x16 = s.gpr .x0 := by rw [d₆.gpr, a₅ _ (by decide), v29]
    have c₆ := c₅.upd d₆
    have hlt := lanes_upd l₅ d₆
    have hin : ∀ i < 25, InRegions t₆.wr (t₆.gpr .x16 + BitVec.ofNat 64 (8 * i + 0)) 8 := fun i hi => by
      rw [x16', c₆.env.wr]; exact inS i hi
    have st := store_ok (s := t₆) b16 (stride := 8) (off := 0) rfl rfl (by decide) (by decide) (by decide) hlt hin
    refine WP.mono st fun t₇ ⟨r₇, f₇, g₇, v₇, e₇⟩ => ?_
    have hA : stateAt t₇.mem (s.gpr .x0) = keccakF (stateAt s.mem (s.gpr .x0)) := by
      rw [← stateFrom_stateAt]
      rw [x16'] at r₇
      exact eq_stateFrom r₇
    refine WP.mono (exit_ok (c₆.ofV v₇ e₇ (g₇ _ (by decide)))) fun t₈ h => ⟨h.1, ?_⟩
    simp only [Proof.Sha3.permuteAArch64]
    rw [h.2.1, hA]

/-- The scalar implementation needs just the state and its stack frames.
Callers can keep other live states in the space reserved for scratch. -/
theorem permute_state_ok (fr : Impl.Frame.AArch64.Frames) (s : State) (hw : (⟨s.gpr .x0, 200⟩ : Region) ∈ s.wr) (hsp : 48 ≤ s.sp.toNat)
    (hd : ∀ r ∈ s.rd ++ s.wr, r.Disjoint ⟨s.sp - 48, 48⟩) :
    WP isa (permute fr) s fun t => abiPreserved s t ∧ Proof.Sha3.permuteAArch64.post s t := by
  refine link_ok (R := fun m _ => stateAt m (s.gpr .x0) = keccakF (stateAt s.mem (s.gpr .x0))) hsp hd ?_
  have h := permuteMain_ok (linkState fr s) (by cases fr <;> exact hw) (linkState_sp fr hsp)
  refine h.mono fun u ⟨ha, hq⟩ => ⟨ha, fun m hm => ?_⟩
  simp only [Proof.Sha3.permuteAArch64, linkState_mem, linkState_gpr fr s (show Reg.x0 ≠ .x29 by decide)] at hq
  rw [← hq, ← stateFrom_stateAt, ← stateFrom_stateAt]
  exact stateFrom_congr fun i hi => by
    simp only [Mem.readW]
    rw [hm ⟨s.gpr .x0, 200⟩ (hd _ (List.mem_append_right _ hw)) (Offset.contains_base _ (by omega) (by omega)) (by decide)]

theorem permute_ok (fr : Impl.Frame.AArch64.Frames) (s : State) (hp : Proof.Sha3.permuteAArch64.pre s) :
    WP isa (permute fr) s fun t => abiPreserved s t ∧ Proof.Sha3.permuteAArch64.post s t := by
  obtain ⟨hrd, hwr, -, hsp, d1, d2⟩ := hp
  exact permute_state_ok fr s (by simp [hwr]) hsp (by rw [hrd, hwr]; simpa using ⟨d1, d2⟩)

end VG.Proof.Sha3.AArch64.Scalar
