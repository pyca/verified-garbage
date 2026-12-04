module

public import VerifiedGarbage.Impl.MlDsa.AArch64.Optimized.Small
public import VerifiedGarbage.Proof.MlDsa.SmallContract
public import VerifiedGarbage.Proof.MlDsa.AArch64.Arith.Basic
public import VerifiedGarbage.Proof.MlDsa.AArch64.Call.Base
public import VerifiedGarbage.Proof.MlKem.AArch64.Vec
public import VerifiedGarbage.Proof.MlDsa.SmallBits
public import VerifiedGarbage.Proof.MlDsa.Arith.Mem
import VerifiedGarbage.Proof.MlDsa.AArch64.Arith.Neon.Mem
import VerifiedGarbage.Proof.MlKem.AArch64.Ntt16.Halves
import VerifiedGarbage.Proof.MlKem.AArch64.Coeff16
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.AArch64.Const64
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.MlDsa.Round.Mem
import VerifiedGarbage.Proof.Framework.RelSplit
meta import VerifiedGarbage.Impl.MlDsa.AArch64.Optimized.Small
meta import VerifiedGarbage.Proof.MlDsa.SmallContract
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Arith.Basic
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Call.Base
meta import VerifiedGarbage.Proof.MlKem.AArch64.Vec
meta import VerifiedGarbage.Proof.MlDsa.SmallBits
meta import VerifiedGarbage.Proof.MlDsa.Arith.Mem
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Arith.Neon.Mem
meta import VerifiedGarbage.Proof.MlKem.AArch64.Ntt16.Halves
meta import VerifiedGarbage.Proof.MlKem.AArch64.Coeff16
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.AddrArith
meta import VerifiedGarbage.Proof.Framework.Omega
meta import VerifiedGarbage.Proof.Framework.AArch64.Exec
meta import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
meta import VerifiedGarbage.Proof.MlDsa.Round.Mem
meta import VerifiedGarbage.Proof.Framework.RelSplit

/-!
# ML-DSA on AArch64: multiplying by the challenge without the NTT

`vg_mldsa_sum_windows`, `vg_mldsa_windows` and `vg_mldsa_small_table{2,4}`.
-/

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Optimized.Small

open VG VG.AArch64 VG.Impl.MlDsa.AArch64.Optimized.Small
open VG.Proof.MlDsa.Arith
open VG.Proof.MlDsa.AArch64.Arith (pR wp_countdown)
open VG.Proof.MlKem.AArch64 (Keep VChg wp_vop WP.cons vhalf_read_toNat)
open VG.Proof.MlKem.AArch64.Ntt16 (vhalf_map2 vhalf_perm_h8 vword_zip_zero)
open VG.Proof.MlDsa (coeffAt winSum winByte sumNat WinsPre)

/-! ## Code on general-purpose registers -/

/-- Only the registers `rs` change. -/
structure Gp (rs : List Reg) (s s' : State) : Prop where
  gpr : ∀ r, r ∉ rs → s'.gpr r = s.gpr r
  mem : s'.mem = s.mem
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr
  sp : s'.sp = s.sp
  v : s'.v = s.v

theorem Gp.trans {rs rs' : List Reg} {s₁ s₂ s₃ : State} (h₁ : Gp rs s₁ s₂) (h₂ : Gp rs' s₂ s₃) : Gp (rs ++ rs') s₁ s₃ :=
  ⟨fun r hr => by rw [List.mem_append, not_or] at hr; rw [h₂.gpr r hr.2, h₁.gpr r hr.1],
    h₂.mem.trans h₁.mem, h₂.rd.trans h₁.rd, h₂.wr.trans h₁.wr, h₂.sp.trans h₁.sp, h₂.v.trans h₁.v⟩

theorem Gp.mono {rs rs' : List Reg} {s s' : State} (h : Gp rs s s') (hs : ∀ r ∈ rs, r ∈ rs' := by decide) : Gp rs' s s' :=
  ⟨fun r hr => h.gpr r fun h' => hr (hs r h'), h.mem, h.rd, h.wr, h.sp, h.v⟩

theorem Gp.get {rs : List Reg} {s s' : State} (h : Gp rs s s') (r : Reg) (hr : r ∉ rs := by decide) : s'.gpr r = s.gpr r := h.gpr r hr

theorem Gp.write (s : State) (d : Reg) (v : BitVec 64) : Gp [d] s (s.write .x d v) :=
  ⟨fun r hr => by rw [List.mem_singleton] at hr; exact RegUpd.gpr_write_of_ne _ _ _ hr, rfl, rfl, rfl, rfl, rfl⟩

/-- `Gp` of a state that `arun` left. -/
macro "gpd" : tactic => `(tactic| (
  refine ⟨fun r hr => ?_, rfl, rfl, rfl, rfl, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  simp only [RegUpd.gpr_write, hr, ite_false]))

/-! ## Vectors -/

section
variable {is : List Instr} {s : State} {Q : State → Prop}

/-- A load of two vectors. -/
theorem wp_ldpq {t1 t2 : VReg} {n : Reg} {off : Nat} {a : Addr} (ht : t1 ≠ t2 ∧ off % 16 = 0 ∧ off ≤ 1008)
    (ha : s.gpr n + BitVec.ofNat 64 off = a) (h : InRegions (s.rd ++ s.wr) a 16) (h' : InRegions (s.rd ++ s.wr) (a + BitVec.ofNat 64 16) 16)
    (k : ∀ s', VChg [t1, t2] s s' → s'.v t1 = s.mem.read a 16 → s'.v t2 = s.mem.read (a + BitVec.ofNat 64 16) 16 → WP isa (.block is) s' Q) :
    WP isa (.block (.ldpq t1 t2 n off :: is)) s Q := by
  refine WP.cons (s' := (s.setV t1 (s.mem.read a 16)).setV t2 (s.mem.read (a + BitVec.ofNat 64 16) 16))
    (by
      have h' : InRegions (s.rd ++ s.wr) (a + 16) 16 := h'
      simp only [exec, ht, ne_eq, not_false_eq_true, and_self, ite_true, ha, State.load, h, h', Option.map_some, Option.bind_some]; rfl)
    (k _ ⟨fun r hr => ?_, rfl, rfl, rfl, rfl, rfl⟩ ?_ ?_)
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [State.setV, hr, ite_false]
  · simp only [State.setV, ht.1, ite_true, ite_false]
  · simp only [State.setV, ite_true]

/-- A store of two vectors. -/
theorem wp_stpq {t1 t2 : VReg} {n : Reg} {off : Nat} {a : Addr} (ho : off % 16 = 0 ∧ off ≤ 1008)
    (ha : s.gpr n + BitVec.ofNat 64 off = a) (h : InRegions s.wr a 16) (h' : InRegions s.wr (a + BitVec.ofNat 64 16) 16)
    (k : ∀ s', MlKem.AArch64.VMem s s' ((s.mem.write a 16 (s.v t1)).write (a + BitVec.ofNat 64 16) 16 (s.v t2)) → WP isa (.block is) s' Q) :
    WP isa (.block (.stpq t1 t2 n off :: is)) s Q := by
  refine WP.cons (s' := { s with mem := (s.mem.write a 16 (s.v t1)).write (a + BitVec.ofNat 64 16) 16 (s.v t2) })
    (by
      have h' : InRegions s.wr (a + 16) 16 := h'
      simp only [exec, ho, and_self, ite_true, ha, State.store, h, h', Option.bind_some]; rfl)
    (k _ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)

end

/-- Halfword `w` of a sum. -/
theorem vhalf_add (x y : BitVec 128) {w : Nat} (hw : w < 8) : vhalf (VArr.h8.map2 (fun _ a b => a + b) x y) w = vhalf x w + vhalf y w :=
  vhalf_map2 _ _ _ hw

/-- The halfwords of register `k`: the sums `A` of bytes. -/
def Ba (A : Nat → Nat) (c0 k : Nat) (s : State) : Prop := ∀ w < 8,
  (vhalf (s.v (rA k)) w).toNat = A (c0 + (16 * k + 2 * w)) + 256 * A (c0 + (16 * k + 2 * w + 1))

/-- The sums `k` of halfwords, and of their odd bytes. -/
def Wo (X : Nat → Nat) (c0 k : Nat) (s : State) : Prop := ∀ w < 8,
  (vhalf (s.v (rT k)) w).toNat = (X (c0 + (16 * k + 2 * w)) + 256 * X (c0 + (16 * k + 2 * w + 1))) % 65536 ∧
  (vhalf (s.v (rO k)) w).toNat = X (c0 + (16 * k + 2 * w + 1))

theorem Ba.keep {A : Nat → Nat} {c0 k : Nat} {s s' : State} (h : Ba A c0 k s) (hv : s'.v (rA k) = s.v (rA k)) : Ba A c0 k s' :=
  fun w hw => by rw [hv]; exact h w hw

theorem Wo.keep {X : Nat → Nat} {c0 k : Nat} {s s' : State} (h : Wo X c0 k s) (hv : s'.v (rT k) = s.v (rT k) ∧ s'.v (rO k) = s.v (rO k)) :
    Wo X c0 k s' := fun w hw => by rw [hv.1, hv.2]; exact h w hw

theorem cases4 {k : Nat} (h : k < 4) : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega_using [h]

/-- The bytes of a window added. -/
theorem wins_ok {A B : Nat → Nat} {c0 : Nat} {s : State} (hc0 : c0 + 64 ≤ 256) (hA : ∀ i < 256, A i + B i ≤ 255) (hs : ∀ k < 4, Ba A c0 k s)
    (hr : ∀ k < 4, InRegions (s.rd ++ s.wr) (s.gpr .x6 + BitVec.ofNat 64 (16 * k)) 16)
    (hB : ∀ i < 64, (s.mem (s.gpr .x6 + BitVec.ofNat 64 i)).toNat = B (c0 + i)) :
    WP isa (.block (([.ldpq .v4 .v5 .x6 0, .ldpq .v6 .v7 .x6 32] : List Instr) ++ (List.range 4).map (fun k => addH (rA k) (rL k)))) s fun s' =>
      (∀ k < 4, Ba (fun i => A i + B i) c0 k s') ∧ VChg [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7] s s' := by
  have key : ∀ k < 4, ∀ {s' : State}, s'.v (rA k) = VArr.h8.map2 (fun _ a b => a + b) (s.v (rA k)) (s.mem.read (s.gpr .x6 + BitVec.ofNat 64 (16 * k)) 16) →
      Ba (fun i => A i + B i) c0 k s' := fun k hk s' h w hw => by
    rw [h, vhalf_add _ _ hw, BitVec.toNat_add, hs k hk w hw, vhalf_read_toNat _ _ hw, Offset.add_add, Offset.add_add, ← Nat.add_assoc (16 * k),
      hB _ (by omega_using [hk, hw]), hB _ (by omega_using [hk, hw])]
    have h1 := hA (c0 + (16 * k + 2 * w)) (by omega_using [hk, hw, hc0])
    have h2 := hA (c0 + (16 * k + 2 * w + 1)) (by omega_using [hk, hw, hc0])
    dsimp only
    omega_using [h1, h2]
  refine wp_ldpq (by decide) rfl (hr 0 (by decide)) (by have := hr 1 (by decide); rwa [Offset.add_add]) fun s1 h1 a1 b1 => ?_
  refine wp_ldpq (by decide) rfl (by rw [h1.rd, h1.wr, h1.gpr]; exact hr 2 (by decide))
    (by rw [h1.rd, h1.wr, h1.gpr, Offset.add_add]; exact hr 3 (by decide)) fun s2 h2 a2 b2 => ?_
  refine wp_vop rfl fun s3 h3 => wp_vop rfl fun s4 h4 => wp_vop rfl fun s5 h5 => wp_vop rfl fun s6 h6 => WP.block_nil ⟨fun k hk => key k hk ?_, ?_⟩
  have v3 : s3.v .v0 = VArr.h8.map2 (fun _ a b => a + b) (s2.v .v0) (s2.v .v4) := h3.v
  have v4 : s4.v .v1 = VArr.h8.map2 (fun _ a b => a + b) (s3.v .v1) (s3.v .v5) := h4.v
  have v5 : s5.v .v2 = VArr.h8.map2 (fun _ a b => a + b) (s4.v .v2) (s4.v .v6) := h5.v
  have v6 : s6.v .v3 = VArr.h8.map2 (fun _ a b => a + b) (s5.v .v3) (s5.v .v7) := h6.v
  · rcases cases4 hk with rfl | rfl | rfl | rfl
    · show s6.v .v0 = _
      rw [h6.get .v0, h5.get .v0, h4.get .v0, v3, h2.get .v0, h1.get .v0, h2.get .v4, a1]; rfl
    · show s6.v .v1 = _
      rw [h6.get .v1, h5.get .v1, v4, h3.get .v1, h3.get .v5, h2.get .v1, h1.get .v1, h2.get .v5, b1, Offset.add_add]; rfl
    · show s6.v .v2 = _
      rw [h6.get .v2, v5, h4.get .v2, h4.get .v6, h3.get .v2, h3.get .v6, h2.get .v2, h1.get .v2, a2, h1.mem, h1.gpr]; rfl
    · show s6.v .v3 = _
      rw [v6, h5.get .v3, h5.get .v7, h4.get .v3, h4.get .v7, h3.get .v3, h3.get .v7, h2.get .v3, h1.get .v3, b2, h1.mem, h1.gpr, Offset.add_add]; rfl
  · exact (((((h1.trans h2).trans h3.chg).trans h4.chg).trans h5.chg).trans h6.chg).mono

/-- The halfwords of `A` and `B` bytes added to the sums. -/
theorem flush_one {k : Nat} (hk : k < 4) {X A : Nat → Nat} {c0 : Nat} {s : State} (hc0 : c0 + 64 ≤ 256) (hA : ∀ i < 256, A i ≤ 255)
    (hX : ∀ i < 256, X i ≤ 4096) (hb : Ba A c0 k s) (hw : Wo X c0 k s) :
    WP isa (.block (flush k)) s fun s' => Wo (fun i => X i + A i) c0 k s' ∧ VChg [rT k, rA k, rO k] s s' := by
  have hne : ∀ k < 4, rT k ≠ rA k ∧ rT k ≠ rO k ∧ rA k ≠ rT k ∧ rO k ≠ rT k ∧ rO k ≠ rA k ∧ rA k ≠ rO k := by decide
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := hne k hk
  refine wp_vop rfl fun s1 h1 => wp_vop rfl fun s2 h2 => wp_vop rfl fun s3 h3 => WP.block_nil ⟨fun w hw' => ?_, ?_⟩
  · have i0 : c0 + (16 * k + 2 * w) < 256 := by omega_using [hk, hw', hc0]
    have i1 : c0 + (16 * k + 2 * w + 1) < 256 := by omega_using [hk, hw', hc0]
    have eb := hb w hw'
    obtain ⟨et, eo⟩ := hw w hw'
    have a0 := hA _ i0; have a1 := hA _ i1; have x0 := hX _ i0; have x1 := hX _ i1
    rw [h3.get _ n2, h2.get _ n1, h1.v, h3.v, vhalf_add _ _ hw', vhalf_add _ _ hw', h2.get _ n5, h2.v, vhalf_map2 _ _ _ hw', h1.get _ n4, h1.get _ n3,
      BitVec.toNat_add, BitVec.toNat_add, eb, et, eo]
    refine ⟨by dsimp only; omega_using [a0, a1], ?_⟩
    show (_ + (vhalf (s.v (rA k)) w >>> 8).toNat) % _ = _
    rw [BitVec.toNat_ushiftRight, eb, Nat.shiftRight_eq_div_pow]
    dsimp only
    omega_using [a0, a1, x1]
  · refine ((h1.chg.trans h2.chg).trans h3.chg).mono fun r hr => ?_
    simpa using hr

theorem fls_ne (k : Nat) (hk : k < 4) (j : Nat) (hj : j < k) : (rT k ∉ [rT j, rA j, rO j] ∧ rA k ∉ [rT j, rA j, rO j] ∧ rO k ∉ [rT j, rA j, rO j]) ∧
    rT j ∉ [rT k, rA k, rO k] ∧ rO j ∉ [rT k, rA k, rO k] := by
  have h1 : ∀ k < 4, ∀ j < k, rT k ∉ [rT j, rA j, rO j] ∧ rA k ∉ [rT j, rA j, rO j] ∧ rO k ∉ [rT j, rA j, rO j] := by decide
  have h2 : ∀ k < 4, ∀ j < k, rT j ∉ [rT k, rA k, rO k] ∧ rO j ∉ [rT k, rA k, rO k] := by decide
  exact ⟨h1 k hk j hj, h2 k hk j hj⟩

/-- The bytes' sums of the first `m` registers added. -/
theorem fls_ok {X A : Nat → Nat} {c0 : Nat} {s : State} (hc0 : c0 + 64 ≤ 256) (hA : ∀ i < 256, A i ≤ 255) (hX : ∀ i < 256, X i ≤ 4096)
    (hb : ∀ k < 4, Ba A c0 k s) (hw : ∀ k < 4, Wo X c0 k s) : ∀ m ≤ 4,
    WP isa (.block ((List.range m).flatMap flush)) s fun s' => (∀ k < m, Wo (fun i => X i + A i) c0 k s') ∧
      VChg ((List.range m).flatMap fun k => [rT k, rA k, rO k]) s s'
  | 0, _ => WP.block_nil ⟨fun _ h => absurd h (Nat.not_lt_zero _), VChg.refl _ s⟩
  | m + 1, hm => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, WP.block_append_iff]
    refine WP.mono (fls_ok hc0 hA hX hb hw m (by omega_using [hm])) fun s1 ⟨h1, o1⟩ => ?_
    have hm4 : m < 4 := by omega_using [hm]
    have ne := fls_ne
    have hn : ∀ r, (∀ k < m, r ∉ [rT k, rA k, rO k]) → r ∉ (List.range m).flatMap fun k => [rT k, rA k, rO k] := fun r h hr => by
      obtain ⟨k, hk, hr⟩ := List.mem_flatMap.mp hr
      exact h k (List.mem_range.mp hk) hr
    refine WP.mono (flush_one hm4 hc0 hA hX ((hb m hm4).keep (o1.v _ (hn _ fun k hk => (ne m hm4 k hk).1.2.1)))
      ((hw m hm4).keep ⟨o1.v _ (hn _ fun k hk => (ne m hm4 k hk).1.1), o1.v _ (hn _ fun k hk => (ne m hm4 k hk).1.2.2)⟩)) fun s2 ⟨h2, o2⟩ =>
        ⟨fun k hk => ?_, o1.trans o2⟩
    by_cases e : k = m
    · rw [e]; exact h2
    · have hk' : k < m := by omega_using [hk, e]
      exact (h1 k hk').keep ⟨o2.v _ (ne m hm4 k hk').2.1, o2.v _ (ne m hm4 k hk').2.2⟩

/-! ## The sums to the polynomial -/

/-- The constants: the bias, and zero. -/
structure Cn (b : Nat) (s : State) : Prop where
  b : ∀ e < 4, (vword (s.v .v24) e).toNat = b
  z : s.v .v25 = 0

theorem Cn.keep {b : Nat} {s s' : State} (h : Cn b s) (h1 : s'.v .v24 = s.v .v24) (h2 : s'.v .v25 = s.v .v25) : Cn b s' :=
  ⟨fun e he => by rw [h1]; exact h.b e he, by rw [h2]; exact h.z⟩

/-- The registers `fin` uses. -/
abbrev finV : List VReg := [.v0, .v1, .v2, .v3, .v4, .v5, .v6]

/-- What storing coefficients `a` to `z` changes. -/
structure Put (f : Addr) (X : Nat → Nat) (b a z : Nat) (s s' : State) : Prop where
  co : ∀ i < 256, a ≤ i → i < z → (coeffAt s'.mem f i).toInt = (X i : Int) - b
  ne : ∀ i < 256, (i < a ∨ z ≤ i) → coeffAt s'.mem f i = coeffAt s.mem f i
  fr : Frame [pR f] s.mem s'.mem
  gpr : s'.gpr = s.gpr
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr
  sp : s'.sp = s.sp
  v : ∀ r, r ∉ finV → s'.v r = s.v r

theorem Put.refl (f : Addr) (X : Nat → Nat) (b a : Nat) (s : State) : Put f X b a a s s :=
  ⟨fun _ _ h h' => absurd h' (Nat.not_lt.mpr h), fun _ _ _ => rfl, Frame.refl _ _, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩

theorem Put.trans {f : Addr} {X : Nat → Nat} {b a z z' : Nat} {s s' s'' : State} (h : Put f X b a z s s') (h' : Put f X b z z' s' s'')
    (haz : a ≤ z) (hz : z ≤ z') : Put f X b a z' s s'' where
  co i hi h1 h2 := by
    by_cases e : i < z
    · rw [h'.ne i hi (.inl e)]; exact h.co i hi h1 e
    · exact h'.co i hi (by omega_using [e]) h2
  ne i hi h1 := by rw [h'.ne i hi (by omega_using [h1, haz, hz]), h.ne i hi (by omega_using [h1, haz, hz])]
  fr := h.fr.trans h'.fr
  gpr := h'.gpr.trans h.gpr
  rd := h'.rd.trans h.rd
  wr := h'.wr.trans h.wr
  sp := h'.sp.trans h.sp
  v r hr := (h'.v r hr).trans (h.v r hr)

theorem sub_toInt {x b : BitVec 32} (hx : x.toNat ≤ 4096) (hb : b.toNat ≤ 4096) : (x - b).toInt = (x.toNat : Int) - b.toNat := by
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_sub]
  split <;> omega

/-- Eight coefficients stored. -/
theorem put8_ok {t1 t2 : VReg} {off j b : Nat} {f : Addr} {s : State} {X : Nat → Nat} (ho : off % 16 = 0 ∧ off ≤ 1008)
    (ha : s.gpr .x0 + BitVec.ofNat 64 off = coeffAddr f j) (hj : j + 8 ≤ 256) (hw : pR f ∈ s.wr)
    (h1 : ∀ e < 4, (vword (s.v t1) e).toInt = (X (j + e) : Int) - b) (h2 : ∀ e < 4, (vword (s.v t2) e).toInt = (X (j + 4 + e) : Int) - b)
    {is : List Instr} {Q : State → Prop} (k : ∀ s', Put f X b j (j + 8) s s' → s'.v = s.v → WP isa (.block is) s' Q) :
    WP isa (.block (.stpq t1 t2 .x0 off :: is)) s Q := by
  have e4 : coeffAddr f j + BitVec.ofNat 64 16 = coeffAddr f (j + 4) := coeffAddr_add f j 4
  have c1 : (pR f).Contains (coeffAddr f j) 16 := Offset.contains_base f (by omega_using [hj]) (by omega_using [hj])
  have c2 : (pR f).Contains (coeffAddr f (j + 4)) 16 := Offset.contains_base f (by omega_using [hj]) (by omega_using [hj])
  refine wp_stpq ho ha ⟨_, hw, c1⟩ (by rw [e4]; exact ⟨_, hw, c2⟩) fun s' hs => k s' ⟨fun i hi hi1 hi2 => ?_, fun i hi hi' => ?_, ?_, hs.gpr, hs.rd, hs.wr, hs.sp,
    fun r _ => by rw [hs.v]⟩ hs.v
  · rw [hs.mem, e4, Arith.Neon.coeffAt_write16 _ _ (by omega_using [hj]) _ hi]
    split
    · rename_i h
      rw [h2 _ (by omega_using [h]), show j + 4 + (i - (j + 4)) = i by omega_using [h]]
    · rename_i h
      rw [Arith.Neon.coeffAt_write16 _ _ (by omega_using [hj]) _ hi, ite_eq_left (by omega_using [h, hi1, hi2]), h1 _ (by omega_using [h, hi2, hi1]),
        show j + (i - j) = i by omega_using [hi1]]
  · rw [hs.mem, e4, Arith.Neon.coeffAt_write16 _ _ (by omega_using [hj]) _ hi, ite_eq_right (by omega_using [hi']),
      Arith.Neon.coeffAt_write16 _ _ (by omega_using [hj]) _ hi, ite_eq_right (by omega_using [hi'])]
  · rw [hs.mem, e4]
    exact ((Frame.refl _ _).write (List.mem_singleton_self _) _ c1).write (List.mem_singleton_self _) _ c2

theorem vhalf_zero {w : Nat} : vhalf (0 : BitVec 128) w = 0 := by simp [vhalf]

/-- The words of two sums less the bias, from halfwords `v`. -/
theorem words_ok {b : Nat} (hb : b ≤ 4096) {v z c : BitVec 128} (hz : z = 0) (hc : ∀ e < 4, (vword c e).toNat = b) {Y : Nat → Nat}
    (hv : ∀ w < 8, (vhalf v w).toNat = Y w) (hY : ∀ w < 8, Y w ≤ 4096) {e : Nat} (he : e < 4) :
    (vword (VArr.s4.map2 (fun _ a b => a - b) (VPermOp.zip1.eval .h8 v z) c) e).toInt = (Y e : Int) - b ∧
    (vword (VArr.s4.map2 (fun _ a b => a - b) (VPermOp.zip2.eval .h8 v z) c) e).toInt = (Y (4 + e) : Int) - b := by
  obtain ⟨h1, h2⟩ := vword_zip_zero (x := v) (z := z) (fun _ _ => by rw [hz, vhalf_zero]) he
  rw [hv _ (by omega_using [he])] at h1 h2
  have y1 := hY e (by omega_using [he]); have y2 := hY (4 + e) (by omega_using [he])
  rw [MlKem.AArch64.vword_map2 _ _ _ he, MlKem.AArch64.vword_map2 _ _ _ he]
  rw [sub_toInt (by rw [h1]; exact y1) (by rw [hc e he]; exact hb), sub_toInt (by rw [h2]; exact y2) (by rw [hc e he]; exact hb), h1, h2, hc e he]
  exact ⟨rfl, rfl⟩

/-- The sums `k` stored. -/
theorem fin_ok {k : Nat} (hk : k < 4) {f : Addr} {b c0 : Nat} {X : Nat → Nat} (hb : b ≤ 4096) (hX : ∀ i < 256, X i ≤ 4096) (hc0 : c0 + 64 ≤ 256)
    {s : State} (hc : Cn b s) (ha : s.gpr .x0 = coeffAddr f c0) (hw : pR f ∈ s.wr) (hs : Wo X c0 k s) :
    WP isa (.block (fin k)) s (Put f X b (c0 + 16 * k) (c0 + 16 * (k + 1)) s) := by
  have hO : ∀ k < 4, rO k ≠ .v0 ∧ rO k ≠ .v1 ∧ rT k ≠ .v0 := by decide
  obtain ⟨n0, n1, n2⟩ := hO k hk
  let Y (i : Nat) : Nat := X (c0 + 16 * k + i)
  have hY : ∀ i < 16, Y i ≤ 4096 := fun i hi => hX _ (by omega_using [hi, hk, hc0])
  refine wp_vop rfl fun s1 h1 => wp_vop rfl fun s2 h2 => wp_vop rfl fun s3 h3 => wp_vop rfl fun s4 h4 => ?_
  -- the even bytes' sums
  have e2 : ∀ w < 8, (vhalf (s2.v .v0) w).toNat = Y (2 * w) := fun w hw' => by
    obtain ⟨et, eo⟩ := hs w hw'
    have y0 := hY (2 * w) (by omega_using [hw']); have y1 := hY (2 * w + 1) (by omega_using [hw'])
    rw [show c0 + (16 * k + 2 * w) = c0 + 16 * k + 2 * w by omega_using [], show c0 + (16 * k + 2 * w + 1) = c0 + 16 * k + (2 * w + 1) by omega_using []] at et
    rw [show c0 + (16 * k + 2 * w + 1) = c0 + 16 * k + (2 * w + 1) by omega_using []] at eo
    rw [h2.v, vhalf_map2 _ _ _ hw', h1.get _ n2, h1.v, vhalf_map2 _ _ _ hw']
    show (vhalf (s.v (rT k)) w - vhalf (s.v (rO k)) w <<< 8).toNat = _
    rw [BitVec.toNat_sub, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, et, eo]
    change (2 ^ 16 - Y (2 * w + 1) * 2 ^ 8 % 2 ^ 16 + (Y (2 * w) + 256 * Y (2 * w + 1)) % 65536) % 2 ^ 16 = Y (2 * w)
    omega_using [y0, y1]
  have eO : ∀ w < 8, (vhalf (s2.v (rO k)) w).toNat = Y (2 * w + 1) := fun w hw' => by
    rw [h2.get _ n0, h1.get _ n0, (hs w hw').2]
    exact congrArg X (by omega_using [])
  -- in order
  have e3 : ∀ w < 8, (vhalf (s4.v .v1) w).toNat = Y w := fun w hw' => by
    rw [h4.get .v1, h3.v, vhalf_perm_h8 _ _ _ hw']
    dsimp only
    split
    · rename_i h; rw [e2 _ (by omega_using [hw'])]; exact congrArg Y (by omega_using [h])
    · rename_i h; rw [eO _ (by omega_using [hw'])]; exact congrArg Y (by omega_using [h])
  have e4 : ∀ w < 8, (vhalf (s4.v .v2) w).toNat = Y (8 + w) := fun w hw' => by
    rw [h4.v, vhalf_perm_h8 _ _ _ hw', h3.get .v0, h3.get _ n1]
    dsimp only
    split
    · rename_i h; rw [e2 _ (by omega_using [hw'])]; exact congrArg Y (by omega_using [h])
    · rename_i h; rw [eO _ (by omega_using [hw'])]; exact congrArg Y (by omega_using [h])
  have g4 : VChg [.v0, .v1, .v2] s s4 := (((h1.chg.trans h2.chg).trans h3.chg).trans h4.chg).mono
  refine wp_vop rfl fun s5 h5 => wp_vop rfl fun s6 h6 => wp_vop rfl fun s7 h7 => wp_vop rfl fun s8 h8 =>
    wp_vop rfl fun s9 h9 => wp_vop rfl fun s10 h10 => wp_vop rfl fun s11 h11 => wp_vop rfl fun s12 h12 => ?_
  have g12 : VChg finV s s12 := ((((((((g4.trans h5.chg).trans h6.chg).trans h7.chg).trans h8.chg).trans h9.chg).trans h10.chg).trans h11.chg).trans h12.chg).mono
  have z25 : s4.v .v25 = 0 := by rw [g4.get .v25, hc.z]
  have c24 : ∀ e < 4, (vword (s4.v .v24) e).toNat = b := fun e he => by rw [g4.get .v24]; exact hc.b e he
  have l1 := fun e he => words_ok hb z25 c24 e3 (fun w hw => hY w (by omega_using [hw])) (e := e) he
  have l2 := fun e he => words_ok hb z25 c24 (Y := fun i => Y (8 + i)) e4 (fun w hw => hY _ (by omega_using [hw])) (e := e) he
  have r3 : s12.v .v3 = VArr.s4.map2 (fun _ a b => a - b) (VPermOp.zip1.eval .h8 (s4.v .v1) (s4.v .v25)) (s4.v .v24) := by
    rw [h12.get .v3, h11.get .v3, h10.get .v3, h9.v, h8.get .v3, h7.get .v3, h6.get .v3, h5.v, h8.get .v24, h7.get .v24, h6.get .v24, h5.get .v24]
  have r4 : s12.v .v4 = VArr.s4.map2 (fun _ a b => a - b) (VPermOp.zip2.eval .h8 (s4.v .v1) (s4.v .v25)) (s4.v .v24) := by
    rw [h12.get .v4, h11.get .v4, h10.v, h9.get .v4, h8.get .v4, h7.get .v4, h6.v, h9.get .v24, h8.get .v24, h7.get .v24, h6.get .v24, h5.get .v24,
      h5.get .v1, h5.get .v25]
  have r5 : s12.v .v5 = VArr.s4.map2 (fun _ a b => a - b) (VPermOp.zip1.eval .h8 (s4.v .v2) (s4.v .v25)) (s4.v .v24) := by
    rw [h12.get .v5, h11.v, h10.get .v5, h9.get .v5, h8.get .v5, h7.v, h10.get .v24, h9.get .v24, h8.get .v24, h7.get .v24, h6.get .v24, h5.get .v24,
      h6.get .v2, h6.get .v25, h5.get .v2, h5.get .v25]
  have r6 : s12.v .v6 = VArr.s4.map2 (fun _ a b => a - b) (VPermOp.zip2.eval .h8 (s4.v .v2) (s4.v .v25)) (s4.v .v24) := by
    rw [h12.v, h11.get .v6, h10.get .v6, h9.get .v6, h8.v, h11.get .v24, h10.get .v24, h9.get .v24, h8.get .v24, h7.get .v24, h6.get .v24, h5.get .v24,
      h7.get .v2, h7.get .v25, h6.get .v2, h6.get .v25, h5.get .v2, h5.get .v25]
  have hj : c0 + 16 * k + 16 ≤ 256 := by omega_using [hk, hc0]
  have ad (o : Nat) : s.gpr .x0 + BitVec.ofNat 64 (64 * k + 4 * o) = coeffAddr f (c0 + 16 * k + o) := by
    rw [ha, show 64 * k + 4 * o = 4 * (16 * k + o) by omega_using [], coeffAddr_add, Nat.add_assoc]
  refine put8_ok (f := f) (j := c0 + 16 * k) (X := X) (b := b) ⟨by omega_using [], by omega_using [hk]⟩ (by rw [g12.gpr]; exact ad 0) (by omega_using [hj]) (by rw [g12.wr]; exact hw)
    (fun e he => by rw [r3]; exact (l1 e he).1) (fun e he => by rw [r4]; exact (l1 e he).2.trans (congrArg (fun i => (X i : Int) - b) (by omega_using []))) fun s13 p13 v13 => ?_
  refine put8_ok (f := f) (j := c0 + 16 * k + 8) (X := X) (b := b) ⟨by omega_using [], by omega_using [hk]⟩ (by rw [p13.gpr, g12.gpr]; exact ad 8) (by omega_using [hj])
    (by rw [p13.wr, g12.wr]; exact hw)
    (fun e he => by rw [v13, r5]; exact (l2 e he).1.trans (congrArg (fun i => (X i : Int) - b) (by omega_using []))) (fun e he => by
      rw [v13, r6]; exact (l2 e he).2.trans (congrArg (fun i => (X i : Int) - b) (by omega_using []))) fun s14 p14 v14 => WP.block_nil ?_
  have p := p13.trans p14 (by omega_using []) (by omega_using [])
  exact ⟨fun i hi h1 h2 => p.co i hi h1 (by omega_using [h2]), fun i hi h => by rw [p.ne i hi (by omega_using [h]), g12.mem],
    by rw [← g12.mem]; exact p.fr, by rw [p.gpr, g12.gpr], by rw [p.rd, g12.rd], by rw [p.wr, g12.wr], by rw [p.sp, g12.sp],
    fun r hr => by rw [p.v r hr, g12.v r hr]⟩

theorem finV_ne : ∀ k < 4, rT k ∉ finV ∧ rO k ∉ finV := by decide

/-- The sums stored. -/
theorem fins_ok {f : Addr} {b c0 : Nat} {X : Nat → Nat} (hb : b ≤ 4096) (hX : ∀ i < 256, X i ≤ 4096) (hc0 : c0 + 64 ≤ 256)
    {s : State} (hc : Cn b s) (ha : s.gpr .x0 = coeffAddr f c0) (hw : pR f ∈ s.wr) (hs : ∀ k < 4, Wo X c0 k s) : ∀ m ≤ 4,
    WP isa (.block ((List.range m).flatMap fin)) s (Put f X b c0 (c0 + 16 * m) s)
  | 0, _ => WP.block_nil (Put.refl ..)
  | m + 1, hm => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, WP.block_append_iff]
    refine WP.mono (fins_ok hb hX hc0 hc ha hw hs m (by omega_using [hm])) fun s1 h1 => ?_
    exact WP.mono (fin_ok (by omega_using [hm]) hb hX hc0 (hc.keep (h1.v _ (by decide)) (h1.v _ (by decide))) (by rw [h1.gpr, ha]) (by rw [h1.wr]; exact hw)
      ((hs m (by omega_using [hm])).keep ⟨h1.v _ (finV_ne m (by omega_using [hm])).1, h1.v _ (finV_ne m (by omega_using [hm])).2⟩))
      fun s2 h2 => h1.trans h2 (by omega_using []) (by omega_using [])

/-! ## The loops -/

/-- `vg_mldsa_sum_windows(f = x0, w = x1, e = x2, tau = x3, group = x4, bias = x5)`. -/
def swK : Contract isa where
  pre s :=
    s.rd = [⟨s.gpr .x1, 244⟩, ⟨s.gpr .x2, 768⟩] ∧ s.wr = [pR (s.gpr .x0)] ∧
    (pR (s.gpr .x0)).Disjoint ⟨s.gpr .x1, 244⟩ ∧ (pR (s.gpr .x0)).Disjoint ⟨s.gpr .x2, 768⟩ ∧
    WinsPre s.mem (s.gpr .x1) (s.gpr .x2) (s.gpr .x3).toNat (s.gpr .x4).toNat (s.gpr .x5).toNat
  post s s' := ∀ j < 256, (coeffAt s'.mem (s.gpr .x0) j).toInt =
    (winSum s.mem (s.gpr .x1) (s.gpr .x2) (s.gpr .x3).toNat j : Int) - (s.gpr .x5).toNat
  pub s₁ s₂ := s₁.gpr .x0 = s₂.gpr .x0 ∧ s₁.gpr .x1 = s₂.gpr .x1 ∧ s₁.gpr .x2 = s₂.gpr .x2 ∧ s₁.gpr .x3 = s₂.gpr .x3 ∧
    s₁.gpr .x4 = s₂.gpr .x4 ∧ s₁.gpr .x5 = s₂.gpr .x5 ∧ s₁.sp = s₂.sp ∧
    Spec.MlDsa.leakBytes (Spec.Sha3.bytesAt s₁.mem (s₁.gpr .x1) (4 * (s₁.gpr .x3).toNat)) =
      Spec.MlDsa.leakBytes (Spec.Sha3.bytesAt s₂.mem (s₂.gpr .x1) (4 * (s₂.gpr .x3).toNat))

section
variable (σ : State)
abbrev fA : Addr := σ.gpr .x0
abbrev wA : Addr := σ.gpr .x1
abbrev eA : Addr := σ.gpr .x2
abbrev tau : Nat := (σ.gpr .x3).toNat
abbrev grp : Nat := (σ.gpr .x4).toNat
abbrev bia : Nat := (σ.gpr .x5).toNat
/-- The offset of window `i`, its coefficient `j`, and the sum of the first `n`. -/
abbrev off (i : Nat) : Nat := (coeffAt σ.mem (wA σ) i).toNat
@[inherit_doc off] abbrev T (i j : Nat) : Nat := winByte σ.mem (eA σ) (off σ i) j
@[inherit_doc off] abbrev S (n j : Nat) : Nat := winSum σ.mem (wA σ) (eA σ) n j

/-- What holds in pass `t`, with `v` in `x10`. -/
structure Env (t : Nat) (v : BitVec 64) (s : State) : Prop where
  x0 : s.gpr .x0 = coeffAddr (fA σ) (64 * t)
  x2 : s.gpr .x2 = eA σ + BitVec.ofNat 64 (64 * t)
  x3 : s.gpr .x3 = σ.gpr .x3
  x4 : s.gpr .x4 = σ.gpr .x4
  x10 : s.gpr .x10 = v
  cn : Cn (bia σ) s
  co : ∀ i < 64 * t, (coeffAt s.mem (fA σ) i).toInt = (S σ (tau σ) i : Int) - bia σ
  fr : Frame [pR (fA σ)] σ.mem s.mem
  rd : s.rd = σ.rd
  wr : s.wr = σ.wr
  sp : s.sp = σ.sp

/-- After the first `n` windows. -/
structure Gr (t : Nat) (v : BitVec 64) (n : Nat) (s : State) : Prop where
  env : Env σ t v s
  x8 : s.gpr .x8 = BitVec.ofNat 64 (tau σ - n)
  x1 : s.gpr .x1 = coeffAddr (wA σ) n
  sums : ∀ k < 4, Wo (S σ n) (64 * t) k s

/-- After `m` windows of the group of `g` windows from the `n`th. -/
structure Wi (t : Nat) (v : BitVec 64) (n g m : Nat) (s : State) : Prop where
  env : Env σ t v s
  x8 : s.gpr .x8 = BitVec.ofNat 64 (tau σ - (n + g))
  x1 : s.gpr .x1 = coeffAddr (wA σ) (n + m)
  sums : ∀ k < 4, Wo (S σ n) (64 * t) k s
  bytes : ∀ k < 4, Ba (fun j => sumNat (fun i => T σ (n + i) j) m) (64 * t) k s

end

variable {σ : State}

theorem Gp.env {t : Nat} {v : BitVec 64} {rs : List Reg} {s s' : State} (g : Gp rs s s') (h : Env σ t v s)
    (hr : ∀ r ∈ [Reg.x0, .x2, .x3, .x4, .x10], r ∉ rs := by decide) : Env σ t v s' :=
  ⟨by rw [g.get _ (hr _ (by simp)), h.x0], by rw [g.get _ (hr _ (by simp)), h.x2], by rw [g.get _ (hr _ (by simp)), h.x3],
    by rw [g.get _ (hr _ (by simp)), h.x4], by rw [g.get _ (hr _ (by simp)), h.x10], h.cn.keep (by rw [g.v]) (by rw [g.v]),
    by rw [g.mem]; exact h.co, by rw [g.mem]; exact h.fr, g.rd.trans h.rd, g.wr.trans h.wr, g.sp.trans h.sp⟩

theorem chgEnv {t : Nat} {v : BitVec 64} {rs : List VReg} {s s' : State} (g : VChg rs s s') (h : Env σ t v s)
    (h1 : VReg.v24 ∉ rs := by decide) (h2 : VReg.v25 ∉ rs := by decide) : Env σ t v s' :=
  ⟨by rw [g.gpr, h.x0], by rw [g.gpr, h.x2], by rw [g.gpr, h.x3], by rw [g.gpr, h.x4], by rw [g.gpr, h.x10],
    h.cn.keep (g.v _ h1) (g.v _ h2), by rw [g.mem]; exact h.co, by rw [g.mem]; exact h.fr, g.rd.trans h.rd, g.wr.trans h.wr, g.sp.trans h.sp⟩

theorem sub1_ok (r : Reg) (s : State) : WP isa (.block [.subImm .x r r 1]) s fun s' =>
    Gp [r] s s' ∧ s'.gpr r = s.gpr r - BitVec.ofNat 64 1 := by
  arun
  gpd

theorem next_ok (s : State) : WP isa (.block next) s fun s' => Gp [.x6, .x1, .x2, .x0, .x10] s s' ∧ s'.gpr .x1 = s.gpr .x1 - s.gpr .x3 <<< 2 ∧
    s'.gpr .x2 = s.gpr .x2 + BitVec.ofNat 64 64 ∧ s'.gpr .x0 = s.gpr .x0 + BitVec.ofNat 64 256 ∧ s'.gpr .x10 = s.gpr .x10 - BitVec.ofNat 64 1 := by
  unfold next
  arun
  gpd

section
variable (hp : swK.pre σ) {t : Nat} (ht : 64 * t + 64 ≤ 256) {v : BitVec 64}
include hp ht

omit ht in
theorem off_eq {s : State} (h : Env σ t v s) {i : Nat} (hi : i < tau σ) : s.mem.readW (coeffAddr (wA σ) i) 32 = coeffAt σ.mem (wA σ) i := by
  obtain ⟨_, _, d, _, w⟩ := hp
  have h61 : tau σ ≤ 61 := w.tau61
  rw [coeffAt_eq]
  exact h.fr.readW (Offset.contains_base (wA σ) (d := 4 * i) (n := 4) (k := 244) (by omega_using [hi, h61]) (by omega_using [hi, h61]))
    (fun r hr => by rw [List.mem_singleton.mp hr]; exact d.symm) (by decide)

omit ht in
theorem off_le {i : Nat} (hi : i < tau σ) : off σ i ≤ 512 := hp.2.2.2.2.off i hi

omit ht in
/-- The load of an offset. -/
theorem winA_ok {i : Nat} (hi : i < tau σ) {s : State} (h : Env σ t v s) (hs : s.gpr .x1 = coeffAddr (wA σ) i) :
    WP isa (.block winA) s fun s' =>
      s'.gpr .x6 = eA σ + BitVec.ofNat 64 (64 * t + off σ i) ∧ s'.gpr .x1 = coeffAddr (wA σ) (i + 1) ∧ Gp [.x6, .x1] s s' := by
  have h61 : tau σ ≤ 61 := hp.2.2.2.2.tau61
  have hr : InRegions (s.rd ++ s.wr) (coeffAddr (wA σ) i) 4 := ⟨⟨wA σ, 244⟩, by rw [h.rd, hp.1]; simp,
    Offset.contains_base (wA σ) (d := 4 * i) (n := 4) (k := 244) (by omega_using [hi, h61]) (by omega_using [hi, h61])⟩
  have e4 : coeffAddr (wA σ) i + BitVec.ofNat 64 4 = coeffAddr (wA σ) (i + 1) := coeffAddr_add (wA σ) i 1
  unfold winA
  arun [hs, hr]
  refine ⟨?_, e4, ?_⟩
  · rw [off_eq hp h hi, h.x2, BitVec.add_comm, show BitVec.setWidth 64 (coeffAt σ.mem (wA σ) i) = BitVec.ofNat 64 (off σ i) from (BitVec.ofNat_toNat ..).symm,
      Offset.add_add]
  · gpd

/-- A window added. -/
theorem win_ok {n g m : Nat} (hm : m < g) (hn : n + g ≤ tau σ) (hg : g ≤ grp σ) {s : State} (h : Wi σ t v n g m s) :
    WP isa (.block win) s fun s' => Wi σ t v n g (m + 1) s' ∧ s'.gpr .x7 = s.gpr .x7 - BitVec.ofNat 64 1 := by
  have hi : n + m < tau σ := by omega_using [hm, hn]
  have ho := off_le hp hi
  rw [win, ← List.append_assoc ([.ldpq .v4 .v5 .x6 0, .ldpq .v6 .v7 .x6 32] : List Instr), WP.block_append_iff]
  refine WP.mono (winA_ok hp hi h.env h.x1) fun s1 ⟨a1, b1, g1⟩ => ?_
  have e1 := g1.env h.env
  rw [WP.block_append_iff]
  refine WP.mono (wins_ok ht (A := fun j => sumNat (fun i => T σ (n + i) j) m) (B := T σ (n + m))
    (fun j hj => hp.2.2.2.2.group_le (n := n) (g := m + 1) (show n + (m + 1) ≤ tau σ by omega_using [hm, hn]) (show m + 1 ≤ grp σ by omega_using [hm, hg]) j hj)
    (fun k hk => (h.bytes k hk).keep (by rw [g1.v])) (fun k hk => ?_) ?_) fun s2 ⟨h2, o2⟩ => ?_
  · refine ⟨⟨eA σ, 768⟩, by rw [e1.rd, hp.1]; simp, ?_⟩
    rw [a1, Offset.add_add]
    exact Offset.contains_base (eA σ) (by omega_using [ht, ho, hk]) (by omega_using [ht, ho, hk])
  · intro i hi'
    rw [a1, Offset.add_add, show 64 * t + off σ (n + m) + i = off σ (n + m) + (64 * t + i) by omega_using []]
    exact congrArg BitVec.toNat (e1.fr.bytes (R := ⟨eA σ, 768⟩) (fun r hr => by rw [List.mem_singleton.mp hr]; exact hp.2.2.2.1.symm) (show 768 ≤ 2 ^ 64 by decide)
      (by show _ < 768; omega_using [ht, ho, hi']))
  · refine WP.mono (sub1_ok .x7 s2) fun s3 ⟨g3, r3⟩ => ?_
    have hV : ∀ k < 4, rT k ∉ [VReg.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7] ∧ rO k ∉ [VReg.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7] := by decide
    refine ⟨⟨g3.env (chgEnv o2 e1), ?_, ?_, fun k hk => (h.sums k hk).keep ?_, fun k hk => (h2 k hk).keep (by rw [g3.v])⟩, by rw [r3, o2.gpr, g1.get .x7]⟩
    · rw [g3.get .x8, o2.gpr, g1.get .x8, h.x8]
    · rw [g3.get .x1, o2.gpr, b1]; rfl
    · rw [g3.v, o2.v _ (hV k hk).1, o2.v _ (hV k hk).2, g1.v]
      exact ⟨rfl, rfl⟩

omit hp ht in
variable (σ) in
/-- The windows of the group from the `n`th. -/
abbrev gs (n : Nat) : Nat := min (grp σ) (tau σ - n)

omit ht in
theorem gs_ok {n : Nat} (hn : n < tau σ) : 0 < gs σ n ∧ n + gs σ n ≤ tau σ ∧ gs σ n ≤ grp σ := by
  have hg0 : 0 < grp σ := hp.2.2.2.2.group0
  unfold gs
  omega_using [hn, hg0]

omit hp ht in
theorem cnt_ok (s : State) : WP isa (.block [.subs .x .x9 .x8 .x4, .csel .x .x7 .x4 .x8, .sub .x .x8 .x8 .x7]) s fun s' => Gp [.x9, .x7, .x8] s s' ∧
    s'.gpr .x7 = BitVec.ofNat 64 (min (s.gpr .x4).toNat (s.gpr .x8).toNat) ∧ s'.gpr .x8 = s.gpr .x8 - s'.gpr .x7 := by
  have e1 : ∃ s1, exec (.subs .x .x9 .x8 .x4) s = some s1 ∧ Gp [.x9] s s1 ∧ s1.c = decide ((s.gpr .x4).toNat ≤ (s.gpr .x8).toNat) := by
    refine ⟨_, rfl, ⟨fun r h => ?_, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
    · rw [List.mem_singleton] at h
      rw [RegUpd.gpr_addWithCarry]; simp only [h, ite_false]
    · rw [RegUpd.c_addWithCarry]
      simp only [State.read, Size.bits, BitVec.setWidth_eq, Bool.toNat_true, BitVec.toNat_not]
      have := (s.gpr .x4).isLt
      have := (s.gpr .x8).isLt
      exact decide_eq_decide.mpr (by omega)
  obtain ⟨s1, e1, g1, c1⟩ := e1
  refine WP.cons e1 (WP.cons (s' := s1.write .x .x7 (if s1.c then s1.gpr .x4 else s1.gpr .x8)) ?_ ?_)
  · simp only [exec, State.read, Size.bits, BitVec.setWidth_eq]
  have g2 := g1.trans (Gp.write s1 .x7 (if s1.c then s1.gpr .x4 else s1.gpr .x8))
  have r2 := MlKem.AArch64.write_x_gpr s1 .x7 (if s1.c then s1.gpr .x4 else s1.gpr .x8)
  generalize s1.write .x .x7 (if s1.c then s1.gpr .x4 else s1.gpr .x8) = s2 at g2 r2
  have r7 : s2.gpr .x7 = BitVec.ofNat 64 (min (s.gpr .x4).toNat (s.gpr .x8).toNat) := by
    rw [r2, c1, g1.get .x4, g1.get .x8]
    by_cases h : (s.gpr .x4).toNat ≤ (s.gpr .x8).toNat
    · rw [decide_eq_true h, ite_eq_left rfl, Nat.min_eq_left h, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    · rw [decide_eq_false h, ite_eq_right (by decide), Nat.min_eq_right (Nat.le_of_not_le h), BitVec.ofNat_toNat, BitVec.setWidth_eq]
  refine WP.mono (Q := fun (s3 : State) => Gp [.x8] s2 s3 ∧ s3.gpr .x8 = s2.gpr .x8 - s2.gpr .x7) (by arun; gpd) fun s3 ⟨g3, r3⟩ =>
    ⟨(g2.trans g3).mono, by rw [g3.get .x7, r7], by rw [r3, g2.get .x8, g3.get .x7]⟩

omit ht in
theorem count_ok {n : Nat} (hn : n < tau σ) {s : State} (h : Gr σ t v n s) :
    WP isa (.block count) s fun s' => Wi σ t v n (gs σ n) 0 s' ∧ s'.gpr .x7 = BitVec.ofNat 64 (gs σ n) := by
  have ht64 : tau σ ≤ 61 := hp.2.2.2.2.tau61
  have hgs := gs_ok hp hn
  refine wp_vop rfl fun s1 h1 => wp_vop rfl fun s2 h2 => wp_vop rfl fun s3 h3 => wp_vop rfl fun s4 h4 => ?_
  have g4 : VChg [.v0, .v1, .v2, .v3] s s4 := (((h1.chg.trans h2.chg).trans h3.chg).trans h4.chg).mono
  have z : ∀ k < 4, s4.v (rA k) = 0 := fun k hk => by
    rcases cases4 hk with rfl | rfl | rfl | rfl
    · exact (h4.get .v0).trans ((h3.get .v0).trans ((h2.get .v0).trans h1.v))
    · exact (h4.get .v1).trans ((h3.get .v1).trans h2.v)
    · exact (h4.get .v2).trans h3.v
    · exact h4.v
  have e8 : (s4.gpr .x8).toNat = tau σ - n := by rw [g4.gpr, h.x8, BitVec.toNat_ofNat]; omega_using [ht64]
  refine WP.mono (cnt_ok s4) fun s5 ⟨g5, r7, r8⟩ => ?_
  have r7 : s5.gpr .x7 = BitVec.ofNat 64 (gs σ n) := by rw [r7, e8, g4.gpr, h.env.x4]
  have hV : ∀ k < 4, rT k ∉ [VReg.v0, .v1, .v2, .v3] ∧ rO k ∉ [VReg.v0, .v1, .v2, .v3] := by decide
  refine ⟨⟨g5.env (chgEnv g4 h.env), ?_, ?_, fun k hk => (h.sums k hk).keep ?_, fun k hk w hw => ?_⟩, r7⟩
  · apply BitVec.eq_of_toNat_eq
    rw [r8, r7, BitVec.toNat_sub, e8, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega_using [ht64, hgs]
  · rw [g5.get .x1, g4.gpr, h.x1]; rfl
  · rw [g5.v, g4.v _ (hV k hk).1, g4.v _ (hV k hk).2]; exact ⟨rfl, rfl⟩
  · rw [g5.v, z k hk, vhalf_zero]; rfl

theorem flush_ok {n g : Nat} (hng : n + g ≤ tau σ) (hgg : g ≤ grp σ) {s : State} (h : Wi σ t v n g g s) :
    WP isa (.block ((List.range 4).flatMap flush)) s (Gr σ t v (n + g)) := by
  have hV : VReg.v24 ∉ ((List.range 4).flatMap fun k => [rT k, rA k, rO k]) ∧ VReg.v25 ∉ ((List.range 4).flatMap fun k => [rT k, rA k, rO k]) := by decide
  refine WP.mono (fls_ok ht (hp.2.2.2.2.group_le (n := n) (g := g) hng hgg) (hp.2.2.2.2.sum_le (n := n) (show n ≤ tau σ by omega_using [hng])) h.bytes h.sums 4
    (Nat.le_refl 4)) fun s6 ⟨w6, o6⟩ => ⟨chgEnv o6 h.env hV.1 hV.2, by rw [o6.gpr, h.x8], by rw [o6.gpr, h.x1], fun k hk => ?_⟩
  have := w6 k hk
  rwa [show (fun j => S σ n j + sumNat (fun i => T σ (n + i) j) g) = S σ (n + g) from
    funext fun j => (Proof.MlDsa.sumNat_add (fun i => T σ i j) n g).symm] at this

/-- A group of windows added. -/
theorem group_ok {n : Nat} (hn : n < tau σ) {s : State} (h : Gr σ t v n s) : WP isa group s (Gr σ t v (n + gs σ n)) := by
  have h61 : tau σ ≤ 61 := hp.2.2.2.2.tau61
  obtain ⟨hg, hng, hgg⟩ := gs_ok hp hn
  exact WP.seq (WP.mono (count_ok hp hn h) fun s1 ⟨h1, r1⟩ => WP.seq (WP.mono (wp_countdown (cnt := .x7) (by omega_using [h61, hng]) hg
    (fun m s => Wi σ t v n (gs σ n) m s) (fun m hm s h _ => win_ok hp ht hm hng hgg h) h1 r1) fun s2 h2 => flush_ok hp ht hng hgg h2))

omit hp ht in
theorem eval_cnt {s : State} {r : Reg} {k : Nat} (hk : k < 2 ^ 64) (h : s.gpr r = BitVec.ofNat 64 k) : isa.eval (.nonzero .x r) s = some (!decide (k = 0)) := by
  rw [MlKem.AArch64.eval_nonzero, h]
  refine congrArg some ?_
  by_cases e : k = 0
  · subst e; rfl
  · rw [decide_eq_false e]
    exact bne_iff_ne.mpr fun h => e (by have := congrArg BitVec.toNat h; rw [BitVec.toNat_ofNat] at this; simpa [Nat.mod_eq_of_lt hk] using this)

/-- All the windows added. -/
theorem groups_ok {s : State} (h : Gr σ t v 0 s) : WP isa (.loop group (.nonzero .x .x8)) s (Gr σ t v (tau σ)) := by
  have h61 : tau σ ≤ 61 := hp.2.2.2.2.tau61
  refine WP.loop (M := isa) (fun k s => ∃ n, k = tau σ - n ∧ n < tau σ ∧ Gr σ t v n s) ?_ (tau σ) s ⟨0, rfl, hp.2.2.2.2.tau0, h⟩
  rintro k s ⟨n, rfl, hn, hs⟩
  refine WP.mono (group_ok hp ht hn hs) fun s' h' => ?_
  obtain ⟨hg, hng, _⟩ := gs_ok hp hn
  generalize gs σ n = g at h' hg hng
  have hev := eval_cnt (show tau σ - (n + g) < 2 ^ 64 by omega_using [h61]) h'.x8
  by_cases he : n + g = tau σ
  · exact .inl ⟨by rw [hev, he, Nat.sub_self]; rfl, he ▸ h'⟩
  · exact .inr ⟨by rw [hev, decide_eq_false (by omega_using [hng, he])]; rfl, tau σ - (n + g), by omega_using [hg, hn], n + g, rfl, by omega_using [hng, he], h'⟩

omit hp ht in
theorem mov8_ok (s : State) : WP isa (.block [.addImm .x .x8 .x3 0]) s fun s' => Gp [.x8] s s' ∧ s'.gpr .x8 = s.gpr .x3 := by
  arun
  gpd

omit hp ht in
theorem zero_ok {s : State} (h : Env σ t v s) (hs : s.gpr .x1 = wA σ) : WP isa (.block zero) s (Gr σ t v 0) := by
  refine wp_vop rfl fun s1 h1 => wp_vop rfl fun s2 h2 => wp_vop rfl fun s3 h3 => wp_vop rfl fun s4 h4 =>
    wp_vop rfl fun s5 h5 => wp_vop rfl fun s6 h6 => wp_vop rfl fun s7 h7 => wp_vop rfl fun s8 h8 => ?_
  have g8 : VChg [.v16, .v20, .v17, .v21, .v18, .v22, .v19, .v23] s s8 :=
    (((((((h1.chg.trans h2.chg).trans h3.chg).trans h4.chg).trans h5.chg).trans h6.chg).trans h7.chg).trans h8.chg).mono
  have z : ∀ k < 4, s8.v (rT k) = 0 ∧ s8.v (rO k) = 0 := fun k hk => by
    rcases cases4 hk with rfl | rfl | rfl | rfl
    · exact ⟨(h8.get .v16).trans ((h7.get .v16).trans ((h6.get .v16).trans ((h5.get .v16).trans ((h4.get .v16).trans ((h3.get .v16).trans ((h2.get .v16).trans h1.v)))))),
        (h8.get .v20).trans ((h7.get .v20).trans ((h6.get .v20).trans ((h5.get .v20).trans ((h4.get .v20).trans ((h3.get .v20).trans h2.v)))))⟩
    · exact ⟨(h8.get .v17).trans ((h7.get .v17).trans ((h6.get .v17).trans ((h5.get .v17).trans ((h4.get .v17).trans h3.v)))),
        (h8.get .v21).trans ((h7.get .v21).trans ((h6.get .v21).trans ((h5.get .v21).trans h4.v)))⟩
    · exact ⟨(h8.get .v18).trans ((h7.get .v18).trans ((h6.get .v18).trans h5.v)), (h8.get .v22).trans ((h7.get .v22).trans h6.v)⟩
    · exact ⟨(h8.get .v19).trans h7.v, h8.v⟩
  refine WP.mono (mov8_ok s8) fun s9 ⟨g9, r9⟩ => ?_
  refine ⟨g9.env (chgEnv g8 h), ?_, ?_, fun k hk w hw => ?_⟩
  · rw [r9, g8.gpr, h.x3, Nat.sub_zero, tau, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · rw [g9.get .x1, g8.gpr, hs]; exact (BitVec.add_zero _).symm
  · rw [g9.v, (z k hk).1, (z k hk).2, vhalf_zero]; exact ⟨rfl, rfl⟩

theorem store_ok {s : State} (h : Gr σ t v (tau σ) s) :
    WP isa (.block ((List.range 4).flatMap fin ++ next)) s fun s' => Env σ (t + 1) (v - BitVec.ofNat 64 1) s' ∧ s'.gpr .x1 = wA σ := by
  rw [WP.block_append_iff]
  have hb : bia σ ≤ 4096 := hp.2.2.2.2.bias
  refine WP.mono (fins_ok (f := fA σ) hb (hp.2.2.2.2.sum_le (Nat.le_refl _)) ht h.env.cn h.env.x0
    (by rw [h.env.wr, hp.2.1]; exact List.mem_singleton_self _) h.sums 4 (Nat.le_refl 4)) fun s4 p4 => ?_
  refine WP.mono (next_ok s4) fun s5 ⟨g5, i1, i2, i0, i10⟩ => ?_
  have g4 : ∀ r, s4.gpr r = s.gpr r := fun r => by rw [p4.gpr]
  refine ⟨⟨?_, ?_, by rw [g5.get .x3, g4, h.env.x3], by rw [g5.get .x4, g4, h.env.x4], by rw [i10, g4, h.env.x10], ?_, fun i hi => ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [i0, g4, h.env.x0, coeffAddr, coeffAddr, Offset.add_add]
    exact congrArg (fA σ + BitVec.ofNat 64 ·) (by omega_using [])
  · rw [i2, g4, h.env.x2, Offset.add_add, Nat.mul_succ]
  · exact h.env.cn.keep (by rw [g5.v, p4.v _ (by decide)]) (by rw [g5.v, p4.v _ (by decide)])
  · rw [g5.mem]
    by_cases e : i < 64 * t
    · rw [p4.ne i (by omega_using [hi, ht]) (.inl e), h.env.co i e]
    · exact p4.co i (by omega_using [hi, ht]) (by omega_using [e]) (by omega_using [hi])
  · rw [g5.mem]; exact h.env.fr.trans p4.fr
  · exact g5.rd.trans (p4.rd.trans h.env.rd)
  · exact g5.wr.trans (p4.wr.trans h.env.wr)
  · exact g5.sp.trans (p4.sp.trans h.env.sp)
  · rw [i1, g4, g4, h.x1, h.env.x3, coeffAddr]
    have : σ.gpr .x3 <<< 2 = BitVec.ofNat 64 (4 * tau σ) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mul_comm]
    rw [this, BitVec.add_sub_cancel]

/-- A pass. -/
theorem pass_ok {s : State} (h : Env σ t v s) (hs : s.gpr .x1 = wA σ) :
    WP isa pass s fun s' => Env σ (t + 1) (v - BitVec.ofNat 64 1) s' ∧ s'.gpr .x1 = wA σ :=
  WP.seq (WP.mono (zero_ok h hs) fun _ h2 => WP.seq (WP.mono (groups_ok hp ht h2) fun _ h3 => store_ok hp ht h3))

end

/-- Before pass `i`. -/
abbrev Ps (i : Nat) (σ s : State) : Prop := Env σ i (s.gpr .x10) s ∧ s.gpr .x1 = wA σ

theorem movz10_ok (s : State) : WP isa (.block [.movz .x .x10 4 0]) s fun s' => Gp [.x10] s s' ∧ s'.gpr .x10 = BitVec.ofNat 64 4 := by
  arun
  gpd

theorem init_ok {s : State} (hs : swK.pre s) :
    WP isa (.block [.vop (.dup .s4 .v24 .x5), .vop (.movi0 .v25), .movz .x .x10 4 0]) s fun s' => Ps 0 s s' ∧ s'.gpr .x10 = BitVec.ofNat 64 4 := by
  refine wp_vop rfl fun s1 h1 => wp_vop rfl fun s2 h2 => WP.mono (movz10_ok s2) fun s3 ⟨g3, r3⟩ => ?_
  have hb : bia s ≤ 4096 := hs.2.2.2.2.bias
  have g (r : Reg) (hr : r ∉ [Reg.x10] := by decide) : s3.gpr r = s.gpr r := by rw [g3.get r hr, h2.gpr, h1.gpr]
  have hm : s3.mem = s.mem := by rw [g3.mem, h2.mem, h1.mem]
  refine ⟨⟨⟨?_, ?_, g .x3, g .x4, rfl, ⟨fun e he => ?_, by rw [g3.v, h2.v]⟩, fun i hi => absurd hi (by omega_using []), ?_, ?_, ?_, ?_⟩, g .x1⟩, r3⟩
  · rw [g .x0]; exact (BitVec.add_zero _).symm
  · rw [g .x2]; exact (BitVec.add_zero _).symm
  · rw [g3.v, h2.get .v24, h1.v, MlKem.AArch64.vword_dup_s4 _ he, BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (show bia s < _ by omega_using [hb])
  · rw [hm]; exact Frame.refl _ _
  · rw [g3.rd, h2.rd, h1.rd]
  · rw [g3.wr, h2.wr, h1.wr]
  · rw [g3.sp, h2.sp, h1.sp]

theorem passI_ok {σ : State} (hs : swK.pre σ) {i : Nat} (hi : i < 4) {u : State} (hu : Ps i σ u) :
    WP isa pass u fun u' => Ps (i + 1) σ u' ∧ u'.gpr .x10 = u.gpr .x10 - BitVec.ofNat 64 1 :=
  WP.mono (pass_ok hs (by omega_using [hi]) hu.1 hu.2) fun u' ⟨h', i'⟩ => ⟨⟨by rw [h'.x10]; exact h', i'⟩, h'.x10⟩

theorem correct (s : State) (hs : swK.pre s) : ∃ t s', Exec isa sumWindows s t s' ∧ abiPreserved s s' ∧ swK.post s s' := by
  have hW : WP isa sumWindows s (Ps 4 s) := WP.seq (WP.mono (init_ok hs) fun s1 ⟨h1, r1⟩ =>
    wp_countdown (cnt := .x10) (by decide) (by decide) (fun i u => Ps i s u) (fun i hi u hu _ => passI_ok hs hi hu) h1 r1)
  obtain ⟨t, s', he, h⟩ := hW
  exact ⟨t, s', he, VG.Proof.MlKem.AArch64.abi_of rfl (by decide +kernel) he (by decide +kernel), fun j hj => h.1.co j hj⟩

/-! ## Constant time -/

theorem relStart {Pre : State → Prop} {Pub Q : State → State → Prop} {c : Prog isa} (h : RelCT isa (Rel2 Pre Pub fun σ s => s = σ) c Q) :
    ConstantTime isa Pre Pub c :=
  RelCT.constantTime (RelCT.mono h (fun s₁ s₂ ⟨p₁, p₂, hp⟩ => ⟨s₁, s₂, p₁, p₂, hp, rfl, rfl⟩) fun _ _ h => h)

/-- A loop that counts down, from related runs: correctness gives the next invariant. -/
theorem relCount {Pre : State → Prop} {Pub : State → State → Prop} {body : Prog isa} {cnt : Reg} {N : Nat} (hN : N < 2 ^ 64) (hN0 : 0 < N)
    (Inv : Nat → State → State → Prop)
    (hw : ∀ i < N, ∀ σ s, Pre σ → Inv i σ s → WP isa body s fun s' => Inv (i + 1) σ s' ∧ s'.gpr cnt = s.gpr cnt - BitVec.ofNat 64 1)
    (ht : ∀ i < N, RelCT isa (Rel2 Pre Pub fun σ s => Inv i σ s ∧ s.gpr cnt = BitVec.ofNat 64 (N - i)) body fun _ _ => True) :
    RelCT isa (Rel2 Pre Pub fun σ s => Inv 0 σ s ∧ s.gpr cnt = BitVec.ofNat 64 N) (.loop body (.nonzero .x cnt)) (Rel2 Pre Pub (Inv N)) := by
  refine RelCT.mono (RelCT.loop (fun k s₁ s₂ => ∃ i, (k = N - i ∧ i < N) ∧ Rel2 Pre Pub (fun σ s => Inv i σ s ∧ s.gpr cnt = BitVec.ofNat 64 (N - i)) s₁ s₂)
    (fun k => RelCT.exists_ fun i => ?_) N) (fun s₁ s₂ h => ⟨0, ⟨rfl, hN0⟩, h⟩) fun _ _ h => h
  by_cases hi : k = N - i ∧ i < N
  swap
  · exact RelCT.of_false fun _ _ h => hi h.1
  obtain ⟨rfl, hi⟩ := hi
  refine RelCT.mono (relInv (I := fun σ s => Inv i σ s ∧ s.gpr cnt = BitVec.ofNat 64 (N - i))
    (I' := fun σ s => Inv (i + 1) σ s ∧ s.gpr cnt = BitVec.ofNat 64 (N - (i + 1)))
    (fun σ s hp h => WP.mono (hw i hi σ s hp h.1) fun s' ⟨h', hc⟩ => ⟨h', ?_⟩)
    (ht i hi)) (fun _ _ h => h.2)
    fun s₁ s₂ ⟨σ₁, σ₂, p₁, p₂, q, ⟨h₁, c₁⟩, h₂, c₂⟩ => ?_
  · rw [hc, h.2]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega_using [hi]
  have hk : N - (i + 1) < 2 ^ 64 := by omega_using [hN]
  have ev (s : State) (h : s.gpr cnt = BitVec.ofNat 64 (N - (i + 1))) := eval_cnt hk h
  refine ⟨by rw [ev _ c₁, ev _ c₂], fun hc => ?_, fun hc => ?_⟩
  · rw [ev _ c₁, Option.some.injEq, Bool.not_eq_false', decide_eq_true_eq] at hc
    have : i + 1 = N := by omega_using [hc, hi]
    exact ⟨σ₁, σ₂, p₁, p₂, q, this ▸ h₁, this ▸ h₂⟩
  · rw [ev _ c₁, Option.some.injEq, Bool.not_eq_true', decide_eq_false_iff_not] at hc
    exact ⟨N - (i + 1), by omega_using [hi], i + 1, ⟨rfl, by omega_using [hc]⟩, σ₁, σ₂, p₁, p₂, q, ⟨h₁, c₁⟩, h₂, c₂⟩

/-- The preconditions, with `τ` windows, at most `γ` in a group. -/
def PreN (τ γ : Nat) (σ : State) : Prop := swK.pre σ ∧ tau σ = τ ∧ grp σ = γ

abbrev RW (τ γ : Nat) (I : State → State → Prop) : State → State → Prop := Rel2 (PreN τ γ) swK.pub I

theorem off_pub {σ₁ σ₂ : State} (h : swK.pub σ₁ σ₂) {i : Nat} (hi : i < tau σ₁) : off σ₁ i = off σ₂ i := by
  have hi : i < (σ₁.gpr .x3).toNat := hi
  obtain ⟨_, h2, _, h4, _, _, _, hb⟩ := h
  rw [← h4, ← h2, Spec.MlDsa.leakBytes, Spec.MlDsa.leakBytes, Spec.Sha3.bytesAt, Spec.Sha3.bytesAt, List.map_map, List.map_map] at hb
  have hb := List.map_inj_left.mp hb
  refine congrArg BitVec.toNat ?_
  rw [coeffAt_eq, coeffAt_eq, ← show wA σ₁ = wA σ₂ from h2]
  refine congrArg _ (Mem.read_congr (n := 4) fun k hk => ?_)
  rw [coeffAddr, Offset.add_add]
  exact BitVec.eq_of_toNat_eq (hb (4 * i + k) (List.mem_range.mpr (by omega_using [hi, hk])))

section
variable {τ γ t : Nat} (ht : 64 * t + 64 ≤ 256) {v : BitVec 64}
include ht

omit ht in
theorem win_ct {n m : Nat} (hm : n + m < τ) (g : Nat) : RelCT isa (RW τ γ fun σ s => Wi σ t v n g m s) (.block win) fun _ _ => True := by
  rw [win]
  refine RelCT.block_append (RelCT.seq (relInv (I' := fun σ s => s.gpr .x6 = eA σ + BitVec.ofNat 64 (64 * t + off σ (n + m)) ∧ s.sp = σ.sp)
    (fun σ s hp h => WP.mono (winA_ok hp.1 (by rw [hp.2.1]; exact hm) h.env h.x1) fun _ h' => ⟨h'.1, h'.2.2.sp.trans h.env.sp⟩)
    (taintRel [.x1] (fun x y ⟨σ₁, σ₂, p₁, p₂, q, h₁, h₂⟩ => ⟨by rw [h₁.env.sp, h₂.env.sp, q.2.2.2.2.2.2.1], fun r hr => ?_⟩) (by taint_decide)))
    (taintRel [.x6] (fun x y ⟨σ₁, σ₂, p₁, p₂, q, h₁, h₂⟩ => ⟨by rw [h₁.2, h₂.2, q.2.2.2.2.2.2.1], fun r hr => ?_⟩) (by taint_decide)))
  · rw [List.mem_singleton.mp hr, h₁.x1, h₂.x1, wA, wA, q.2.1]
  · rw [List.mem_singleton.mp hr, h₁.1, h₂.1, off_pub q (by rw [p₁.2.1]; exact hm), eA, eA, q.2.2.1]

theorem group_ct {n : Nat} (hn : n < τ) : RelCT isa (RW τ γ fun σ s => Gr σ t v n s) group
    (RW τ γ fun σ s => Gr σ t v (n + min γ (τ - n)) s) := by
  by_cases h : 0 < min γ (τ - n) ∧ τ ≤ 61
  swap
  · refine RelCT.of_false fun _ _ ⟨σ₁, _, p₁, _⟩ => h ⟨?_, ?_⟩
    · have := (gs_ok p₁.1 (by rw [p₁.2.1]; exact hn)).1
      rwa [gs, p₁.2.1, p₁.2.2] at this
    · rw [← p₁.2.1]; exact p₁.1.2.2.2.2.tau61
  obtain ⟨hg, h61⟩ := h
  generalize hgg : min γ (τ - n) = g at hg
  have hng : n + g ≤ τ ∧ g ≤ γ := by omega_using [hgg, hn]
  refine RelCT.seq (relInv (I' := fun σ s => Wi σ t v n g 0 s ∧ s.gpr .x7 = BitVec.ofNat 64 g)
    (fun σ s hp h => ?_) (taintRel [.x8, .x4] (fun x y ⟨σ₁, σ₂, p₁, p₂, q, h₁, h₂⟩ => ⟨by rw [h₁.env.sp, h₂.env.sp, q.2.2.2.2.2.2.1], fun r hr => ?_⟩) (by taint_decide)))
    (RelCT.seq (relCount (by omega_using [h61, hng]) hg (fun m σ s => Wi σ t v n g m s) (fun m hm σ s hp h => ?_) fun m hm => ?_)
      (relInv (fun σ s hp h => ?_) (taintRel [] (fun x y ⟨σ₁, σ₂, p₁, p₂, q, h₁, h₂⟩ => ⟨by rw [h₁.env.sp, h₂.env.sp, q.2.2.2.2.2.2.1],
        fun _ h => absurd h List.not_mem_nil⟩) (by taint_decide))))
  · have := count_ok hp.1 (by rw [hp.2.1]; exact hn) h
    rwa [gs, hp.2.1, hp.2.2, hgg] at this
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · rw [h₁.x8, h₂.x8, p₁.2.1, p₂.2.1]
    · rw [h₁.env.x4, h₂.env.x4, q.2.2.2.2.1]
  · exact win_ok hp.1 ht hm (by rw [hp.2.1]; exact hng.1) (by rw [hp.2.2]; exact hng.2) h
  · exact RelCT.mono (win_ct (τ := τ) (γ := γ) (by omega_using [hm, hng]) g) (fun _ _ ⟨σ₁, σ₂, p₁, p₂, q, h₁, h₂⟩ => ⟨σ₁, σ₂, p₁, p₂, q, h₁.1, h₂.1⟩) fun _ _ h => h
  · exact flush_ok hp.1 ht (by rw [hp.2.1]; exact hng.1) (by rw [hp.2.2]; exact hng.2) h

theorem groups_ct (h0 : 0 < τ) : RelCT isa (RW τ γ fun σ s => Gr σ t v 0 s) (.loop group (.nonzero .x .x8)) (RW τ γ fun σ s => Gr σ t v τ s) := by
  refine RelCT.mono (RelCT.loop (fun k s₁ s₂ => ∃ n, (k = τ - n ∧ n < τ) ∧ RW τ γ (fun σ s => Gr σ t v n s) s₁ s₂)
    (fun k => RelCT.exists_ fun n => ?_) τ) (fun s₁ s₂ h => ⟨0, ⟨rfl, h0⟩, h⟩) fun _ _ h => h
  by_cases hn : k = τ - n ∧ n < τ
  swap
  · exact RelCT.of_false fun _ _ h => hn h.1
  obtain ⟨rfl, hn⟩ := hn
  refine RelCT.mono (group_ct ht hn) (fun _ _ h => h.2) fun s₁ s₂ ⟨σ₁, σ₂, p₁, p₂, q, h₁, h₂⟩ => ?_
  have hg := (gs_ok p₁.1 (by rw [p₁.2.1]; exact hn)).1
  rw [gs, p₁.2.1, p₁.2.2] at hg
  have h61 : tau σ₁ ≤ 61 := p₁.1.2.2.2.2.tau61
  rw [p₁.2.1] at h61
  generalize hgg : min γ (τ - n) = g at *
  have hng : n + g ≤ τ := by omega_using [hgg, hn]
  have e₁ := h₁.x8
  have e₂ := h₂.x8
  rw [p₁.2.1] at e₁
  rw [p₂.2.1] at e₂
  have hk : τ - (n + g) < 2 ^ 64 := by omega_using [h61]
  refine ⟨by rw [eval_cnt hk e₁, eval_cnt hk e₂], fun hc => ?_, fun hc => ?_⟩
  · rw [eval_cnt hk e₁, Option.some.injEq, Bool.not_eq_false', decide_eq_true_eq] at hc
    have : n + g = τ := by omega_using [hc, hng]
    rw [this] at h₁ h₂
    exact ⟨σ₁, σ₂, p₁, p₂, q, h₁, h₂⟩
  · rw [eval_cnt hk e₁, Option.some.injEq, Bool.not_eq_true', decide_eq_false_iff_not] at hc
    exact ⟨τ - (n + g), by omega_using [hg, hn], n + g, ⟨rfl, by omega_using [hc]⟩, σ₁, σ₂, p₁, p₂, q, h₁, h₂⟩

theorem pass_ct (h0 : 0 < τ) : RelCT isa (RW τ γ fun σ s => Env σ t v s ∧ s.gpr .x1 = wA σ) pass fun _ _ => True := by
  refine RelCT.seq (relInv (fun σ s hp h => zero_ok h.1 h.2) (taintRel [] (fun x y ⟨σ₁, σ₂, p₁, p₂, q, h₁, h₂⟩ =>
      ⟨by rw [h₁.1.sp, h₂.1.sp, q.2.2.2.2.2.2.1], fun _ h => absurd h List.not_mem_nil⟩) (by taint_decide)))
    (RelCT.seq (groups_ct ht h0) (taintRel [.x0] (fun x y ⟨σ₁, σ₂, p₁, p₂, q, h₁, h₂⟩ => ⟨by rw [h₁.env.sp, h₂.env.sp, q.2.2.2.2.2.2.1], fun r hr => ?_⟩)
      (by taint_decide)))
  rw [List.mem_singleton.mp hr, h₁.env.x0, h₂.env.x0, fA, fA, q.1]

end

theorem ct : ConstantTime isa swK.pre swK.pub sumWindows := by
  refine relStart (Q := fun _ _ => True) (RelCT.mono (P := fun s₁ s₂ => ∃ τ, ∃ γ, (0 < τ ∧ RW τ γ (fun σ s => s = σ) s₁ s₂))
    (RelCT.exists_ fun τ => RelCT.exists_ fun γ => ?_) (fun s₁ s₂ ⟨σ₁, σ₂, p₁, p₂, q, h₁, h₂⟩ => ⟨tau σ₁, grp σ₁, p₁.2.2.2.2.tau0,
      σ₁, σ₂, ⟨p₁, rfl, rfl⟩, ⟨p₂, by rw [tau, ← q.2.2.2.1], by rw [grp, ← q.2.2.2.2.1]⟩, q, h₁, h₂⟩) fun _ _ h => h)
  by_cases h0 : 0 < τ
  swap
  · exact RelCT.of_false fun _ _ h => h0 h.1
  refine RelCT.mono (P := RW τ γ fun σ s => s = σ) ?_ (fun _ _ h => h.2) fun _ _ h => h
  refine RelCT.mono (RelCT.seq (relInv (fun σ s hp h => by rw [h]; exact init_ok hp.1) (taintRel [] (fun x y ⟨σ₁, σ₂, p₁, p₂, q, h₁, h₂⟩ =>
      ⟨by rw [h₁, h₂, q.2.2.2.2.2.2.1], fun _ h => absurd h List.not_mem_nil⟩) (by taint_decide)))
    (relCount (by decide) (by decide) Ps (fun i hi σ s hp h => passI_ok hp.1 hi h) fun i hi => ?_)) (fun _ _ h => h) fun _ _ _ => trivial
  exact RelCT.mono (pass_ct (by omega_using [hi]) (v := BitVec.ofNat 64 (4 - i)) h0) (fun _ _ ⟨σ₁, σ₂, p₁, p₂, q, h₁, h₂⟩ =>
    ⟨σ₁, σ₂, p₁, p₂, q, ⟨h₁.2 ▸ h₁.1.1, h₁.1.2⟩, ⟨h₂.2 ▸ h₂.1.1, h₂.1.2⟩⟩) fun _ _ h => h

/-- A state that satisfies the preconditions. -/
def sat : State where
  gpr r := match r with | .x0 => 0x1000 | .x1 => 0x2000 | .x2 => 0x3000 | .x3 => 1 | .x4 => 1 | _ => 0
  sp := 0x10000
  mem _ := 0
  rd := [⟨0x2000, 244⟩, ⟨0x3000, 768⟩]
  wr := [⟨0x1000, 1024⟩]

theorem sumWindows_verified : Verified AArch64.target sumWindows (Proof.MlDsa.sumWindowsContract AArch64.abi) :=
  Verified.of_correct correct ct {
    pre := by sig_implies_pre [Proof.MlDsa.sumWindowsContract, Proof.MlDsa.sumWindowsSig, Proof.MlDsa.addWindowsSig, swK, AArch64.abi, AArch64.argRegs]
    post := by sig_implies_post [Proof.MlDsa.sumWindowsContract, Proof.MlDsa.sumWindowsSig, Proof.MlDsa.addWindowsSig, swK, AArch64.abi, AArch64.argRegs]
    pub := by sig_implies_pub [Proof.MlDsa.sumWindowsContract, Proof.MlDsa.sumWindowsSig, Proof.MlDsa.addWindowsSig, swK, AArch64.abi, AArch64.argRegs]
    sat := by
      refine ⟨sat, ?_⟩
      sig_pre [Proof.MlDsa.sumWindowsContract, Proof.MlDsa.sumWindowsSig, Proof.MlDsa.addWindowsSig, swK, AArch64.abi, AArch64.argRegs]
      and_intros
      all_goals first
        | rfl
        | decide
        | exact Region.disjoint_of_sep (by decide)
        | exact ⟨by decide, by decide, by decide, by decide, fun _ _ => by simp only [coeffAt, Mem.readW, Proof.MlDsa.Round.read_zero]; decide,
            0, by decide, by decide, fun _ _ => Nat.le_refl 0⟩ }

/-! ## `vg_mldsa_windows` -/

open VG.Proof.MlDsa (winOffs ChalAt windowsContract windowsSig TableOf tabB smallTableContract smallTableSig)
open VG.Proof.MlDsa.SmallBits hiding ifp ifn
open VG.Proof.MlDsa.SmallBits (ifp ifn)

/-- `vg_mldsa_windows(c = x0, w = x1)`. -/
def wdK : Contract isa where
  pre s := s.rd = [pR (s.gpr .x0)] ∧ s.wr = [⟨s.gpr .x1, 244⟩] ∧ (pR (s.gpr .x0)).Disjoint ⟨s.gpr .x1, 244⟩ ∧ ChalAt s.mem (s.gpr .x0)
  post s s' := ∀ k < (winOffs (fun i => (coeffAt s.mem (s.gpr .x0) i).toNat) 256).length,
    (coeffAt s'.mem (s.gpr .x1) k).toNat = (winOffs (fun i => (coeffAt s.mem (s.gpr .x0) i).toNat) 256).getD k 0
  pub s₁ s₂ := s₁.gpr .x0 = s₂.gpr .x0 ∧ s₁.gpr .x1 = s₂.gpr .x1 ∧ s₁.sp = s₂.sp ∧
    Spec.MlDsa.leakBytes (Spec.Sha3.bytesAt s₁.mem (s₁.gpr .x0) 1024) = Spec.MlDsa.leakBytes (Spec.Sha3.bytesAt s₂.mem (s₂.gpr .x0) 1024)

/-- The offsets of the first `i` coefficients. -/
abbrev ofs (σ : State) (i : Nat) : List Nat := winOffs (fun i => (coeffAt σ.mem (σ.gpr .x0) i).toNat) i

/-- The constants of `windows`. -/
structure WC (s : State) : Prop where
  x3 : s.gpr .x3 = 0xffffffff
  x4 : s.gpr .x4 = 256
  x5 : s.gpr .x5 = 4

/-- Before coefficient `i`. -/
structure Wd (i : Nat) (σ s : State) : Prop where
  x0 : s.gpr .x0 = coeffAddr (σ.gpr .x0) i
  x1 : s.gpr .x1 = coeffAddr (σ.gpr .x1) (ofs σ i).length
  c : WC s
  x2 : s.gpr .x2 = BitVec.ofNat 64 (256 - i)
  out : ∀ k < (ofs σ i).length, (coeffAt s.mem (σ.gpr .x1) k).toNat = (ofs σ i).getD k 0
  fr : Frame [⟨σ.gpr .x1, 244⟩] σ.mem s.mem
  rd : s.rd = σ.rd
  wr : s.wr = σ.wr
  sp : s.sp = σ.sp

/-- Only the registers `rs` and the memory change. -/
structure Gm (rs : List Reg) (m : Mem) (s s' : State) : Prop where
  gpr : ∀ r, r ∉ rs → s'.gpr r = s.gpr r
  mem : s'.mem = m
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr
  sp : s'.sp = s.sp

/-- `Gm` of a state that `arun` left. -/
macro "gmd" : tactic => `(tactic| (
  refine ⟨fun r hr => ?_, rfl, rfl, rfl, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  simp only [RegUpd.gpr_write, hr, ite_false]))

/-- `offBody`, with `x` the coefficient. -/
theorem offBody_ok {s : State} {x : BitVec 32} (hx : s.mem.readW (s.gpr .x0) 32 = x) (c : WC s)
    (r1 : InRegions (s.rd ++ s.wr) (s.gpr .x0) 4) (r2 : InRegions s.wr (s.gpr .x1) 4) :
    WP isa (.block offBody) s fun s' => Gm [.x6, .x0, .x7, .x1, .x2] (s.mem.writeW (s.gpr .x1) (((x.setWidth 64 >>> 14 &&& 256) + s.gpr .x2).setWidth 32)) s s' ∧
      s'.gpr .x0 = s.gpr .x0 + BitVec.ofNat 64 4 ∧ s'.gpr .x1 = s.gpr .x1 + ((x.setWidth 64 + 0xffffffff) >>> 30 &&& 4) ∧
      s'.gpr .x2 = s.gpr .x2 - BitVec.ofNat 64 1 := by
  unfold offBody
  arun [hx, r1, r2, c.x3, c.x4, c.x5]
  gmd

theorem off_ok {σ : State} (hp : wdK.pre σ) {i : Nat} (hi : i < 256) {s : State} (h : Wd i σ s) :
    WP isa (.block offBody) s fun s' => Wd (i + 1) σ s' ∧ s'.gpr .x2 = s.gpr .x2 - BitVec.ofNat 64 1 := by
  obtain ⟨hrd, hwr, d1, ⟨hc, hl⟩⟩ := hp
  have hL : (ofs σ i).length ≤ 60 := by
    have := ofs_mono (fun i => (coeffAt σ.mem (σ.gpr .x0) i).toNat) i (256 - i)
    rw [Nat.add_sub_cancel' (Nat.le_of_lt hi)] at this
    exact Nat.le_trans this hl
  have r1 : InRegions (s.rd ++ s.wr) (coeffAddr (σ.gpr .x0) i) 4 :=
    ⟨pR (σ.gpr .x0), by rw [h.rd, hrd]; simp, coeff_contains _ (by rw [n_eq]; exact hi)⟩
  have r2 : InRegions s.wr (coeffAddr (σ.gpr .x1) (ofs σ i).length) 4 :=
    ⟨⟨σ.gpr .x1, 244⟩, by rw [h.wr, hwr]; simp, Offset.contains_base _ (by omega_using [hL]) (by omega_using [hL])⟩
  have ex : s.mem.readW (coeffAddr (σ.gpr .x0) i) 32 = coeffAt σ.mem (σ.gpr .x0) i :=
    h.fr.readW (coeff_contains _ (by rw [n_eq]; exact hi)) (fun r hr => by rw [List.mem_singleton.mp hr]; exact d1) (by decide)
  have hv := off_val (hc i hi) hi
  refine WP.mono (offBody_ok (x := coeffAt σ.mem (σ.gpr .x0) i) (by rw [h.x0]; exact ex) h.c (by rw [h.x0]; exact r1) (by rw [h.x1]; exact r2))
    fun s' ⟨k, h1, h2, h4⟩ => ⟨?_, h4⟩
  have h3 := k.mem
  rw [hv.2, h.x1] at h2
  rw [h.x1, h.x2] at h3
  have hL' : ofs σ (i + 1) = ofs σ i ++ if (coeffAt σ.mem (σ.gpr .x0) i).toNat = 0 then [] else
    [256 - i + if (coeffAt σ.mem (σ.gpr .x0) i).toNat = 1 then 0 else 256] := rfl
  have hn : (ofs σ (i + 1)).length = (ofs σ i).length + if (coeffAt σ.mem (σ.gpr .x0) i).toNat = 0 then 0 else 1 := by
    rw [hL', List.length_append]; split <;> rfl
  refine ⟨?_, ?_, ⟨by rw [k.gpr _ (by decide), h.c.x3], by rw [k.gpr _ (by decide), h.c.x4], by rw [k.gpr _ (by decide), h.c.x5]⟩, ?_, fun j hj => ?_, ?_,
    k.rd.trans h.rd, k.wr.trans h.wr, k.sp.trans h.sp⟩
  · rw [h1, h.x0]; exact coeffAddr_add _ i 1
  · rw [h2, hn]
    split
    · exact BitVec.add_zero _
    · exact coeffAddr_add _ _ 1
  · rw [h4, h.x2]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega_using [hi]
  · rw [h3]
    by_cases e : j = (ofs σ i).length
    · subst e
      have hc0 : (coeffAt σ.mem (σ.gpr .x0) i).toNat ≠ 0 := fun e => by rw [hn, ifp e] at hj; omega_using [hj]
      rw [coeffAt_writeW_self, hL', ifn hc0, List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, BitVec.toNat_setWidth, hv.1,
        Nat.mod_eq_of_lt (by split <;> omega_using [hi])]
      exact congrArg (256 - i + ·) (ite_congr (propext ⟨fun h => h.resolve_right hc0, .inl⟩) (fun _ => rfl) fun _ => rfl)
    · have hj' : j < (ofs σ i).length := by rw [hn] at hj; split at hj <;> omega_using [hj, e, hL]
      rw [coeffAt_writeW_ne _ _ (by rw [n_eq]; omega_using [hj', hL]) (by rw [n_eq]; omega_using [hL]) e, h.out j hj', hL',
        List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hj']
  · rw [h3]
    exact h.fr.writeW (List.mem_singleton_self _) _ (Offset.contains_base _ (by omega_using [hL]) (by omega_using [hL]))

theorem wdCts_ok (s : State) : WP isa (.block [.movz .x .x2 256 0, .movz .x .x3 0xffff 0, .movk .x .x3 0xffff 1, .movz .x .x4 256 0, .movz .x .x5 4 0]) s
    fun s' => Gp [.x2, .x3, .x4, .x5] s s' ∧ WC s' ∧ s'.gpr .x2 = BitVec.ofNat 64 256 := by
  arun
  exact ⟨by gpd, rfl, rfl, rfl⟩

theorem wdInit_ok {s : State} : WP isa (.block [.movz .x .x2 256 0, .movz .x .x3 0xffff 0, .movk .x .x3 0xffff 1, .movz .x .x4 256 0, .movz .x .x5 4 0]) s
    fun s' => Wd 0 s s' ∧ s'.gpr .x2 = BitVec.ofNat 64 256 :=
  WP.mono (wdCts_ok s) fun _ ⟨g, hc, h2⟩ =>
    ⟨⟨by rw [g.get .x0]; exact (BitVec.add_zero _).symm, by rw [g.get .x1]; exact (BitVec.add_zero _).symm, hc, h2,
      fun k hk => absurd hk (Nat.not_lt_zero k), by rw [g.mem]; exact Frame.refl _ _, g.rd, g.wr, g.sp⟩, h2⟩

theorem windows_correct (s : State) (hs : wdK.pre s) : ∃ t s', Exec isa windows s t s' ∧ abiPreserved s s' ∧ wdK.post s s' := by
  have hW : WP isa windows s (Wd 256 s) := WP.seq (WP.mono wdInit_ok fun u ⟨h, hc⟩ =>
    wp_countdown (cnt := .x2) (by decide) (by decide) (fun i u => Wd i s u) (fun i hi u hu _ => off_ok hs hi hu) h hc)
  obtain ⟨t, s', he, h⟩ := hW
  exact ⟨t, s', he, VG.Proof.MlKem.AArch64.abi_of rfl (by decide +kernel) he (by decide +kernel), h.out⟩

theorem ofs_pub {σ₁ σ₂ : State} (h : wdK.pub σ₁ σ₂) : ∀ i ≤ 256, ofs σ₁ i = ofs σ₂ i := by
  have hb := h.2.2.2
  rw [Spec.MlDsa.leakBytes, Spec.MlDsa.leakBytes, Spec.Sha3.bytesAt, Spec.Sha3.bytesAt, List.map_map, List.map_map] at hb
  rw [← h.1] at hb
  have hb := List.map_inj_left.mp hb
  have hc : ∀ i < 256, coeffAt σ₁.mem (σ₁.gpr .x0) i = coeffAt σ₂.mem (σ₂.gpr .x0) i := fun i hi => by
    rw [coeffAt_eq, coeffAt_eq, ← h.1]
    refine congrArg _ (Mem.read_congr (n := 4) fun k hk => ?_)
    rw [coeffAddr, Offset.add_add]
    exact BitVec.eq_of_toNat_eq (hb (4 * i + k) (List.mem_range.mpr (by omega_using [hi, hk])))
  intro i
  induction i with
  | zero => exact fun _ => rfl
  | succ i ih => exact fun hi => by rw [ofs, ofs, winOffs, winOffs, hc i hi]; exact congrArg (· ++ _) (ih (Nat.le_of_lt hi))

theorem windows_ct : ConstantTime isa wdK.pre wdK.pub windows := by
  refine relStart (Q := fun _ _ => True) (RelCT.seq (relInv (I' := fun σ s => Wd 0 σ s ∧ s.gpr .x2 = BitVec.ofNat 64 256)
    (fun σ s _ h => by rw [h]; exact wdInit_ok) (taintRel [] (fun x y ⟨σ₁, σ₂, p₁, p₂, q, h₁, h₂⟩ => ⟨by rw [h₁, h₂, q.2.2.1],
      fun _ h => absurd h List.not_mem_nil⟩) (by taint_decide)))
    (RelCT.mono (relCount (by decide) (by decide) Wd (fun i hi σ s hp h => off_ok hp hi h) fun i hi => ?_) (fun _ _ h => h) fun _ _ _ => trivial))
  refine taintRel [.x0, .x1] (fun x y ⟨σ₁, σ₂, p₁, p₂, q, h₁, h₂⟩ => ⟨by rw [h₁.1.sp, h₂.1.sp, q.2.2.1], fun r hr => ?_⟩) (by taint_decide)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · rw [h₁.1.x0, h₂.1.x0, q.1]
  · rw [h₁.1.x1, h₂.1.x1, q.2.1, ofs_pub q i (Nat.le_of_lt hi)]

/-- A state that satisfies the preconditions. -/
def wsat (n : Nat) (m : Nat) : State where
  gpr r := match r with | .x0 => 0x1000 | .x1 => 0x2000 | _ => 0
  sp := 0x10000
  mem _ := 0
  rd := [⟨0x1000, n⟩]
  wr := [⟨0x2000, m⟩]

theorem windows_verified : Verified AArch64.target windows (windowsContract AArch64.abi) :=
  Verified.of_correct windows_correct windows_ct {
    pre := by sig_implies_pre [windowsContract, windowsSig, wdK, AArch64.abi, AArch64.argRegs]
    post := by sig_implies_post [windowsContract, windowsSig, wdK, AArch64.abi, AArch64.argRegs]
    pub := by sig_implies_pub [windowsContract, windowsSig, wdK, AArch64.abi, AArch64.argRegs]
    sat := by
      refine ⟨wsat 1024 244, ?_⟩
      sig_pre [windowsContract, windowsSig, wdK, AArch64.abi, AArch64.argRegs]
      and_intros
      all_goals first
        | rfl
        | exact Region.disjoint_of_sep (by decide)
        | exact ⟨fun i _ => .inl (by rw [coeffAt_zero]; rfl),
            by rw [show (fun i => (coeffAt (fun _ => 0) 0x1000 i).toNat) = fun _ => 0 from funext fun i => by rw [coeffAt_zero]; rfl, winOffs_zero]; decide⟩
        | decide }

/-! ## `vg_mldsa_small_table{2,4}` -/

theorem spr_ok (n : Nat) (hn : n < 64) {m : Reg} (hm : m ≠ .x7 ∧ m ≠ .x8) (s : State) : WP isa (.block (spr n m)) s fun s' =>
    Gp [.x7, .x8] s s' ∧ s'.gpr .x7 = (s.gpr .x7 ||| s.gpr .x7 <<< n) &&& s.gpr m := by
  unfold spr
  arun [hn, hm.1, hm.2]
  gpd

theorem exec_ldrb {s : State} {t n : Reg} {off : Nat} (ho : off < 4096) (h : InRegions (s.rd ++ s.wr) (s.gpr n + BitVec.ofNat 64 off) 1) :
    exec (.ldrb t n off) s = some (s.write .w t ((s.mem (s.gpr n + BitVec.ofNat 64 off)).setWidth 32)) := by
  simp only [exec, addr, Nat.mod_one, ho, and_self, ite_true, Option.bind_some, State.load, h, Option.map_some, VG.Proof.MlKem.AArch64.read_one]

theorem or3 (a b c : BitVec 8) : ((a.setWidth 32).setWidth 64 ||| (b.setWidth 32).setWidth 64 <<< 8 ||| (c.setWidth 32).setWidth 64 <<< 16 : BitVec 64).toNat =
    a.toNat + 2 ^ 8 * b.toNat + 2 ^ 16 * c.toNat := by
  have w (x : BitVec 8) : (x.setWidth 32).setWidth 64 = x.setWidth 64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide : 2 ^ 8 < 2 ^ 32))]
  have e (x : BitVec 8) {n : Nat} (hn : n ≤ 16) : (x.setWidth 64 <<< n).toNat = x.toNat <<< n := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide)), Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right x.isLt (Nat.two_pow_pos _))
      (by rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega_using [hn])))
  have ha := a.isLt; have hb := b.isLt
  rw [w, w, w, BitVec.toNat_or, BitVec.toNat_or, e b (by decide), e c (by decide), BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans ha (by decide)),
    Nat.or_comm a.toNat, ← Nat.shiftLeft_add_eq_or_of_lt ha, Nat.or_comm,
    ← Nat.shiftLeft_add_eq_or_of_lt (by rw [Nat.shiftLeft_eq]; omega_using [ha, hb]), Nat.shiftLeft_eq, Nat.shiftLeft_eq]
  omega_using []

/-- The load of a group of bytes. -/
theorem bits2_ok (s : State) (hr : InRegions (s.rd ++ s.wr) (s.gpr .x0) 3) : WP isa (.block (bits 2)) s fun s' =>
    Gp [.x7, .x8, .x9, .x0] s s' ∧ (s'.gpr .x7).toNat = num s.mem (s.gpr .x0) 3 ∧ s'.gpr .x0 = s.gpr .x0 + BitVec.ofNat 64 3 := by
  have r (k : Nat) (hk : k < 3) : InRegions (s.rd ++ s.wr) (s.gpr .x0 + BitVec.ofNat 64 k) 1 := by
    obtain ⟨r, h, h'⟩ := hr; exact ⟨r, h, contains_off h' hk⟩
  have r0 := r 0 (by decide)
  rw [BitVec.add_zero] at r0
  simp only [bits, beq_self_eq_true, Bool.cond_true]
  arun [exec_ldrb, r0, r 1 (by decide), r 2 (by decide)]
  refine ⟨by gpd, ?_⟩
  rw [or3, num_succ, num_succ, num_succ, show s.gpr .x0 + 1 + 1 = s.gpr .x0 + 2 by rw [BitVec.add_assoc]; rfl]
  show _ + 2 ^ 8 * (s.mem (s.gpr .x0 + 1)).toNat + 2 ^ 16 * (s.mem (s.gpr .x0 + 2)).toNat = _ + 2 ^ 8 * (_ + 2 ^ 8 * (_ + 2 ^ 8 * 0))
  omega_using []

theorem bits4_ok (s : State) (hr : InRegions (s.rd ++ s.wr) (s.gpr .x0) 4) : WP isa (.block (bits 4)) s fun s' =>
    Gp [.x7, .x8, .x9, .x0] s s' ∧ (s'.gpr .x7).toNat = num s.mem (s.gpr .x0) 4 ∧ s'.gpr .x0 = s.gpr .x0 + BitVec.ofNat 64 4 := by
  rw [show bits 4 = [.ldr .w .x7 .x0 0, .addImm .x .x0 .x0 4] from rfl]
  arun [hr]
  refine ⟨by gpd, ?_⟩
  rw [num4, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))]
  rfl

/-- The constants of `smallTable η`. -/
structure Cts (η : Nat) (s : State) : Prop where
  x2 : s.gpr .x2 = bif η == 2 then 0x00000fff00000fff else 0x0000ffff0000ffff
  x3 : s.gpr .x3 = bif η == 2 then 0x003f003f003f003f else 0x00ff00ff00ff00ff
  x4 : s.gpr .x4 = bif η == 2 then 0x0707070707070707 else 0x0f0f0f0f0f0f0f0f
  x5 : s.gpr .x5 = bif η == 2 then 0x0303030303030303 else 0x0707070707070707

theorem Cts.keep {η : Nat} {s s' : State} (h : Cts η s) (hg : ∀ r ∈ [Reg.x2, .x3, .x4, .x5], s'.gpr r = s.gpr r) : Cts η s' :=
  ⟨(hg _ (by simp)).trans h.x2, (hg _ (by simp)).trans h.x3, (hg _ (by simp)).trans h.x4, (hg _ (by simp)).trans h.x5⟩

/-- The bits of eight coefficients, each in a byte. -/
abbrev spread (η : Nat) : List Instr :=
  bits η ++ (bif η == 2 then spr 20 .x2 ++ spr 10 .x3 ++ spr 5 .x4 else spr 16 .x2 ++ spr 8 .x3 ++ spr 4 .x4)

theorem spread_ok {η : Nat} (hη : η = 2 ∨ η = 4) {s : State} (hc : Cts η s) (hr : InRegions (s.rd ++ s.wr) (s.gpr .x0) (dd η)) :
    WP isa (.block (spread η)) s fun s' => Gp [.x7, .x8, .x9, .x0] s s' ∧ s'.gpr .x0 = s.gpr .x0 + BitVec.ofNat 64 (dd η) ∧
      ∀ k < 8, ((s'.gpr .x7).extractLsb' (8 * k) 8).toNat = num s.mem (s.gpr .x0) (dd η) / 2 ^ (dd η * k) % 2 ^ dd η := by
  have step {n : Nat} {m : Reg} {M : BitVec 64} {p p' : Nat → Bool} {f f' : Nat → Nat} (hn : n < 64) (hm : m ∉ [Reg.x7, .x8, .x9, .x0])
      (hM : s.gpr m = M) (hc : sprOk n M p p' f f' = true) {u : State} {x : BitVec 64} (g : Gp [.x7, .x8, .x9, .x0] s u)
      (hb : Bits p f (u.gpr .x7) x) : WP isa (.block (spr n m)) u fun v => Gp [.x7, .x8, .x9, .x0] s v ∧ v.gpr .x0 = u.gpr .x0 ∧ Bits p' f' (v.gpr .x7) x :=
    WP.mono (spr_ok n hn ⟨fun e => hm (by simp [e]), fun e => hm (by simp [e])⟩ u) fun v ⟨k, h⟩ => ⟨(g.trans k).mono, k.get .x0, by
      rw [h, g.gpr _ hm, hM]; exact spr_bits hb hc⟩
  rcases hη with rfl | rfl
  · rw [show spread 2 = bits 2 ++ (spr 20 .x2 ++ (spr 10 .x3 ++ spr 5 .x4)) from rfl, WP.block_append_iff]
    refine WP.mono (bits2_ok s hr) fun u ⟨g, h1, h2⟩ => ?_
    rw [WP.block_append_iff]
    refine WP.mono (step (by decide) (by decide) hc.x2 (p' := fp 3 32) (f' := ff 3 32) (by decide) g (bits_start (d := 3) (by rw [h1]; exact num_lt _ _ _))) fun v ⟨g, h3, b⟩ => ?_
    rw [WP.block_append_iff]
    refine WP.mono (step (by decide) (by decide) hc.x3 (p' := fp 3 16) (f' := ff 3 16) (by decide) g b) fun w ⟨g, h4, b⟩ => ?_
    refine WP.mono (step (by decide) (by decide) hc.x4 (p' := fp 3 8) (f' := ff 3 8) (by decide) g b) fun x ⟨g, h5, b⟩ => ⟨g, by rw [h5, h4, h3, h2]; rfl, fun k hk => ?_⟩
    rw [fp_byte (by decide) b hk, h1]; rfl
  · rw [show spread 4 = bits 4 ++ (spr 16 .x2 ++ (spr 8 .x3 ++ spr 4 .x4)) from rfl, WP.block_append_iff]
    refine WP.mono (bits4_ok s hr) fun u ⟨g, h1, h2⟩ => ?_
    rw [WP.block_append_iff]
    refine WP.mono (step (by decide) (by decide) hc.x2 (p' := fp 4 32) (f' := ff 4 32) (by decide) g (bits_start (d := 4) (by rw [h1]; exact num_lt _ _ _))) fun v ⟨g, h3, b⟩ => ?_
    rw [WP.block_append_iff]
    refine WP.mono (step (by decide) (by decide) hc.x3 (p' := fp 4 16) (f' := ff 4 16) (by decide) g b) fun w ⟨g, h4, b⟩ => ?_
    refine WP.mono (step (by decide) (by decide) hc.x4 (p' := fp 4 8) (f' := ff 4 8) (by decide) g b) fun x ⟨g, h5, b⟩ => ⟨g, by rw [h5, h4, h3, h2]; rfl, fun k hk => ?_⟩
    rw [fp_byte (by decide) b hk, h1]; rfl

/-- The rest of `tabBody`. -/
abbrev tabEnd : List Instr :=
  [.sub .x .x8 .x4 .x7, .add .x .x7 .x7 .x5, .str .x .x7 .x1 0, .str .x .x8 .x1 256,
    .str .x .x7 .x1 512, .str .x .x8 .x1 768, .addImm .x .x1 .x1 8, .subImm .x .x6 .x6 1]

theorem tabEnd_ok {s : State} (hr : ∀ o ∈ [0, 256, 512, 768], InRegions s.wr (s.gpr .x1 + BitVec.ofNat 64 o) 8) :
    WP isa (.block tabEnd) s fun s' => Gm [.x8, .x7, .x1, .x6] (put4 s.mem (s.gpr .x1) (s.gpr .x7 + s.gpr .x5) (s.gpr .x4 - s.gpr .x7)) s s' ∧
      s'.gpr .x1 = s.gpr .x1 + BitVec.ofNat 64 8 ∧ s'.gpr .x6 = s.gpr .x6 - BitVec.ofNat 64 1 := by
  have h0 := hr 0 (by decide); have h1 := hr 256 (by decide); have h2 := hr 512 (by decide); have h3 := hr 768 (by decide)
  rw [BitVec.add_zero] at h0
  arun [exec_str_x, h0, h1, h2, h3]
  gmd

/-- `smallTable η`. -/
def stK (η : Nat) : Contract isa where
  pre s := s.rd = [⟨s.gpr .x0, 32 * dd η⟩] ∧ s.wr = [⟨s.gpr .x1, 1024⟩] ∧ Region.Disjoint ⟨s.gpr .x0, 32 * dd η⟩ ⟨s.gpr .x1, 1024⟩
  post s s' := TableOf 1024 s'.mem (s.gpr .x1) (tabB η) fun i => (Spec.MlDsa.bitUnpack (Spec.Sha3.bytesAt s.mem (s.gpr .x0) (32 * dd η)) η η)[i]!
  pub s₁ s₂ := s₁.gpr .x0 = s₂.gpr .x0 ∧ s₁.gpr .x1 = s₂.gpr .x1 ∧ s₁.sp = s₂.sp

/-- Before group `g`. -/
structure St (η : Nat) (g : Nat) (σ s : State) : Prop where
  x0 : s.gpr .x0 = σ.gpr .x0 + BitVec.ofNat 64 (dd η * g)
  x1 : s.gpr .x1 = σ.gpr .x1 + BitVec.ofNat 64 (8 * g)
  cts : Cts η s
  out : ∀ i < 1024, i % 256 < 8 * g → ((s.mem (σ.gpr .x1 + BitVec.ofNat 64 i)).toNat : Int) = tv η σ.mem (σ.gpr .x0) i
  fr : Frame [⟨σ.gpr .x1, 1024⟩] σ.mem s.mem
  rd : s.rd = σ.rd
  wr : s.wr = σ.wr

theorem st_ok {η : Nat} (hη : η = 2 ∨ η = 4) {σ : State} (hp : (stK η).pre σ) {g : Nat} (hg : g < 32) {s : State} (h : St η g σ s) :
    WP isa (.block (tabBody η)) s fun s' => St η (g + 1) σ s' ∧ s'.gpr .x6 = s.gpr .x6 - BitVec.ofNat 64 1 := by
  obtain ⟨hrd, hwr, d1⟩ := hp
  have hdg : dd η * g + dd η ≤ 32 * dd η := by rw [← Nat.mul_succ, Nat.mul_comm]; exact Nat.mul_le_mul_right _ hg
  have hd := tabB_cases hη
  have hd4 : dd η ≤ 4 := by omega_using [hd]
  have hc1 : Region.Contains ⟨σ.gpr .x0, 32 * dd η⟩ (s.gpr .x0) (dd η) := by
    rw [h.x0]; exact Offset.contains_base _ hdg (by omega_using [hdg, hd4])
  have hx : num s.mem (s.gpr .x0) (dd η) = num σ.mem (s.gpr .x0) (dd η) := by
    rw [num_read, num_read, h.fr.read hc1 (fun r hr => by rw [List.mem_singleton.mp hr]; exact d1) (by omega_using [hd4])]
  rw [show tabBody η = spread η ++ tabEnd from rfl, WP.block_append_iff]
  refine WP.mono (spread_ok hη h.cts ⟨_, by rw [h.rd, hrd]; simp, hc1⟩) fun u ⟨k1, i1, b1⟩ => ?_
  have es : u.gpr .x1 = σ.gpr .x1 + BitVec.ofNat 64 (8 * g) := by rw [k1.get .x1, h.x1]
  have hct : Cts η u := h.cts.keep fun r hr => k1.gpr r (fun h => by revert r; decide)
  refine WP.mono (tabEnd_ok fun o ho => ⟨⟨σ.gpr .x1, 1024⟩, by rw [k1.wr, h.wr, hwr]; simp, by
    have : o ≤ 768 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ho; omega_using [ho]
    rw [es, Offset.add_add]; exact Offset.contains_base _ (by omega_using [this, hg]) (by omega_using [this, hg])⟩) fun w ⟨k2, j1, j6⟩ => ?_
  have hm := k2.mem
  rw [k1.mem, es] at hm
  refine ⟨⟨?_, ?_, hct.keep fun r hr => k2.gpr r (fun h => by revert r; decide), ?_, ?_, k2.rd.trans (k1.rd.trans h.rd), k2.wr.trans (k1.wr.trans h.wr)⟩,
    by rw [j6, k1.get .x6]⟩
  · rw [k2.gpr _ (by decide), i1, h.x0, Offset.add_add, Nat.mul_succ]
  · rw [j1, es, Offset.add_add, Nat.mul_succ]
  · rw [hm]; exact table_next hη hg hct.x5 hct.x4 (by rw [← h.x0, ← hx]; exact b1) h.out
  · rw [hm]; exact put4_frame hg h.fr _ _

theorem cts_ok {η : Nat} (hη : η = 2 ∨ η = 4) (s : State) : WP isa (.block (cts η)) s fun s' => Gp [.x2, .x3, .x4, .x5] s s' ∧ Cts η s' := by
  have c (s : State) (r : Reg) (v : BitVec 64) : WP isa (.block (Impl.Mont.AArch64.const64 r v)) s fun s' => Gp [r] s s' ∧ s'.gpr r = v :=
    WP.mono (Proof.Mont.AArch64.const64_run s r v) fun t e => by
      subst e
      exact ⟨⟨fun g hg => RegUpd.gpr_write_of_ne _ _ _ (fun e => hg (by simp [e])), rfl, rfl, rfl, rfl, rfl⟩, RegUpd.gpr_write_self _ _ _ _⟩
  have all (a b d e : BitVec 64) : WP isa (.block (Impl.Mont.AArch64.const64 .x2 a ++ Impl.Mont.AArch64.const64 .x3 b ++ Impl.Mont.AArch64.const64 .x4 d ++
      Impl.Mont.AArch64.const64 .x5 e)) s fun s' => Gp [.x2, .x3, .x4, .x5] s s' ∧ s'.gpr .x2 = a ∧ s'.gpr .x3 = b ∧ s'.gpr .x4 = d ∧ s'.gpr .x5 = e := by
    rw [WP.block_append_iff, WP.block_append_iff, WP.block_append_iff]
    refine WP.mono (c s .x2 a) fun s1 ⟨g1, h1⟩ => WP.mono (c s1 .x3 b) fun s2 ⟨g2, h2⟩ => WP.mono (c s2 .x4 d) fun s3 ⟨g3, h3⟩ =>
      WP.mono (c s3 .x5 e) fun s4 ⟨g4, h4⟩ => ⟨(((g1.trans g2).trans g3).trans g4).mono, ?_, ?_, ?_, h4⟩
    · rw [g4.get .x2, g3.get .x2, g2.get .x2, h1]
    · rw [g4.get .x3, g3.get .x3, h2]
    · rw [g4.get .x4, h3]
  rcases hη with rfl | rfl
  · exact WP.mono (all _ _ _ _) fun _ ⟨g, h⟩ => ⟨g, h.1, h.2.1, h.2.2.1, h.2.2.2⟩
  · exact WP.mono (all _ _ _ _) fun _ ⟨g, h⟩ => ⟨g, h.1, h.2.1, h.2.2.1, h.2.2.2⟩

theorem movz6_ok (s : State) : WP isa (.block [.movz .x .x6 32 0]) s fun s' => Gp [.x6] s s' ∧ s'.gpr .x6 = BitVec.ofNat 64 32 := by
  arun
  gpd

theorem stInit_ok {η : Nat} (hη : η = 2 ∨ η = 4) {s : State} :
    WP isa (.block (cts η ++ ([.movz .x .x6 32 0] : List Instr))) s fun s' => St η 0 s s' ∧ s'.gpr .x6 = BitVec.ofNat 64 32 := by
  rw [WP.block_append_iff]
  refine WP.mono (cts_ok hη s) fun u ⟨g1, h⟩ => WP.mono (movz6_ok u) fun w ⟨g2, h6⟩ => ?_
  have g := g1.trans g2
  exact ⟨⟨by rw [g.get .x0]; exact (BitVec.add_zero _).symm, by rw [g.get .x1]; exact (BitVec.add_zero _).symm,
    h.keep fun r hr => g2.gpr r (fun h => by revert r; decide), fun i _ h => absurd h (Nat.not_lt_zero _), by rw [g.mem]; exact Frame.refl _ _, g.rd, g.wr⟩, h6⟩

theorem smallTable_correct {η : Nat} (hη : η = 2 ∨ η = 4) (s : State) (hs : (stK η).pre s) :
    ∃ t s', Exec isa (smallTable η) s t s' ∧ abiPreserved s s' ∧ (stK η).post s s' := by
  have hW : WP isa (smallTable η) s (St η 32 s) :=
    WP.seq (WP.mono (stInit_ok hη) fun u ⟨h, hc⟩ => wp_countdown (cnt := .x6) (by decide) (by decide) (fun i u => St η i s u)
      (fun i hi u hu _ => st_ok hη hs hi hu) h hc)
  obtain ⟨t, s', he, h⟩ := hW
  exact ⟨t, s', he, VG.Proof.MlKem.AArch64.abi_of (by rcases hη with rfl | rfl <;> decide +kernel) (by rcases hη with rfl | rfl <;> decide +kernel) he
    (by rcases hη with rfl | rfl <;> decide +kernel), fun i hi => h.out i hi (Nat.mod_lt _ (by decide))⟩

theorem st_agree (η : Nat) (s₁ s₂ : State) (_ : (stK η).pre s₁) (_ : (stK η).pre s₂) (hp : (stK η).pub s₁ s₂) :
    VG.AArch64.Taint.Agree (VG.AArch64.Taint.ofRegs [.x0, .x1]) s₁ s₂ :=
  Arith.agree_regs hp.2.2 fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact hp.1
    · exact hp.2.1

theorem smallTable_ct {η : Nat} (hη : η = 2 ∨ η = 4) : ConstantTime isa (stK η).pre (stK η).pub (smallTable η) := by
  rcases hη with rfl | rfl
  · exact VG.Taint.constantTime (A := taint) (VG.AArch64.Taint.ofRegs [.x0, .x1]) (st_agree 2) (by taint_decide)
  · exact VG.Taint.constantTime (A := taint) (VG.AArch64.Taint.ofRegs [.x0, .x1]) (st_agree 4) (by taint_decide)

theorem smallTable_verified {η : Nat} (hη : η = 2 ∨ η = 4) : Verified AArch64.target (smallTable η) (smallTableContract η AArch64.abi) :=
  Verified.of_correct (smallTable_correct hη) (smallTable_ct hη) {
    pre := by sig_implies_pre [smallTableContract, smallTableSig, stK, AArch64.abi, AArch64.argRegs]
    post := by sig_implies_post [smallTableContract, smallTableSig, stK, AArch64.abi, AArch64.argRegs]
    pub := by sig_implies_pub [smallTableContract, smallTableSig, stK, AArch64.abi, AArch64.argRegs]
    sat := by
      refine ⟨wsat (32 * dd η) 1024, ?_⟩
      sig_pre [smallTableContract, smallTableSig, stK, AArch64.abi, AArch64.argRegs]
      rcases hη with rfl | rfl
      all_goals
        and_intros
        all_goals first
          | rfl
          | exact Region.disjoint_of_sep (by decide)
          | decide }

end VG.Proof.MlDsa.AArch64.Optimized.Small
