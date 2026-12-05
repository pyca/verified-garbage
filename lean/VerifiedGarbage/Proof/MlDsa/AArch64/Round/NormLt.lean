module
public import VerifiedGarbage.Proof.MlDsa.AArch64.Arith.Basic
public import VerifiedGarbage.Proof.MlDsa.AArch64.Round.Basic
public import VerifiedGarbage.Proof.MlKem.AArch64.Vec

import VerifiedGarbage.Proof.MlDsa.AArch64.Arith.Neon.Mem
import VerifiedGarbage.Proof.MlDsa.Round.Decompose
import VerifiedGarbage.Proof.MlKem.AArch64.Common
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Arith.Basic
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Round.Basic
meta import VerifiedGarbage.Proof.MlDsa.Round.Decompose
meta import VerifiedGarbage.Proof.MlKem.AArch64.Common
meta import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
meta import VerifiedGarbage.Proof.Framework.AArch64.Exec
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.RegionsSub

/-!
# ML-DSA on AArch64: `vg_mldsa_norm_lt`

A coefficient `a < q` has `a < B` or `q - a < B` if and only if
`q < (a - B) mod 2³² + 2 B` (`ok_iff`). All lanes of two vectors have this if and
only if all lanes of their minimum do (`good_umin`), so the minima that the
loop keeps have it if and only if every coefficient so far is within the bound
(`NL`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Round

open VG VG.AArch64 VG.Impl.MlDsa.AArch64.Round VG.Proof.MlDsa.Round
open VG.Proof.MlDsa.AArch64.Arith (Qv toNat_setWidth64 q32 movW_ok)
open VG.Impl.MlDsa.AArch64.Arith (movW)
open VG.Proof.MlKem.AArch64
open VG.Proof.MlDsa.AArch64.Arith (wp_countdown)
open VG.Spec.MlDsa

/-- The result: `q - 2 b - m` is negative. -/
theorem res_ok (b m : BitVec 32) : ((Qv - b.setWidth 64 - b.setWidth 64 - m.setWidth 64) >>> 63).setWidth 32 =
    if q < m.toNat + 2 * b.toNat then 1#32 else 0#32 := by
  have hq : q = 8380417 := rfl
  have hQ : Qv.toNat = 8380417 := rfl
  have hb := b.isLt
  have hm := m.isLt
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_sub, BitVec.toNat_sub,
    BitVec.toNat_sub, hQ, toNat_setWidth64, toNat_setWidth64]
  split <;> simp only [BitVec.toNat_ofNat] <;> omega

/-- Whether coefficient `k` of `f` is within the bound. -/
def OkN (m : Mem) (f : Addr) (B k : Nat) : Prop := (coeffAt m f k).toNat < B ∨ q - (coeffAt m f k).toNat < B

theorem ok_iff {a b : BitVec 32} (ha : a.toNat < q) :
    q < (a - b).toNat + 2 * b.toNat ↔ a.toNat < b.toNat ∨ q - a.toNat < b.toNat := by
  have hq : q = 8380417 := rfl
  have := b.isLt
  rw [BitVec.toNat_sub]
  by_cases h : b.toNat ≤ a.toNat
  · rw [show 2 ^ 32 - b.toNat + a.toNat = (a.toNat - b.toNat) + 2 ^ 32 by omega_using [h, this], Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega_using [ha, hq])]
    omega_using [h, ha, hq]
  · rw [Nat.mod_eq_of_lt (by omega_using [h, this])]
    omega_using [h, ha, hq, this]

/-- Every lane is above `q - 2 B`. -/
def Good (B : Nat) (x : BitVec 128) : Prop := ∀ e < 4, q < (vword x e).toNat + 2 * B

theorem min_iff (B : Nat) (x y : BitVec 32) : q < (if x.toNat ≤ y.toNat then x else y).toNat + 2 * B ↔
    q < x.toNat + 2 * B ∧ q < y.toNat + 2 * B := by
  split <;> omega

/-- The minima of two vectors' lanes. -/
abbrev vmin (x y : BitVec 128) : BitVec 128 := VArr.s4.map2 (fun _ a b => if a.toNat ≤ b.toNat then a else b) x y

theorem good_umin (B : Nat) (x y : BitVec 128) : Good B (vmin x y) ↔ Good B x ∧ Good B y := by
  refine ⟨fun h => ⟨fun e he => ?_, fun e he => ?_⟩, fun h e he => ?_⟩
  · have := h e he
    rw [vword_map2 _ _ _ he, min_iff] at this; exact this.1
  · have := h e he
    rw [vword_map2 _ _ _ he, min_iff] at this; exact this.2
  · rw [vword_map2 _ _ _ he, min_iff]; exact ⟨h.1 e he, h.2 e he⟩

/-- The minima of the even and the odd lanes. -/
abbrev fold (x : BitVec 128) : BitVec 128 := vmin (VPermOp.eval .uzp1 .s4 x x) (VPermOp.eval .uzp2 .s4 x x)

theorem good_fold (B : Nat) (x : BitVec 128) : q < (vword (fold (fold x)) 0).toNat + 2 * B ↔ Good B x := by
  simp only [fold, vmin]
  rw [vword_map2 _ _ _ (by decide), min_iff, vword_uzp1_s4 _ _ (by decide), vword_uzp2_s4 _ _ (by decide)]
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceLT, ite_true]
  rw [vword_map2 _ _ _ (by decide), min_iff, vword_uzp1_s4 _ _ (by decide), vword_uzp2_s4 _ _ (by decide),
    vword_map2 _ _ _ (by decide), min_iff, vword_uzp1_s4 _ _ (by decide), vword_uzp2_s4 _ _ (by decide)]
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceLT, ite_true]
  refine ⟨fun h e he => ?_, fun h => ⟨⟨h 0 (by decide), h 1 (by decide)⟩, h 2 (by decide), h 3 (by decide)⟩⟩
  rcases (show e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 by omega_using [he]) with rfl | rfl | rfl | rfl
  exacts [h.1.1, h.1.2, h.2.1, h.2.2]

/-- The minima. -/
abbrev mins : List VReg := [.v2, .v3, .v4, .v5]

/-- After `j` iterations and `i` groups. -/
structure NL (s₀ : State) (p : Addr) (b : BitVec 32) (j i : Nat) (s : State) : Prop where
  x0 : s.gpr .x0 = p + BitVec.ofNat 64 (64 * j)
  v1 : ∀ e < 4, vword (s.v .v1) e = b
  acc : (∀ r ∈ mins, Good b.toNat (s.v r)) ↔ ∀ k < 16 * j + 4 * i, OkN s₀.mem p b.toNat k
  keep : Keep [.x0, .x1, .x9, .x10, .x11] s₀ s
  mem : s.mem = s₀.mem
  x1 : s.gpr .x1 = b.setWidth 64
  x9 : s.gpr .x9 = Qv

theorem nlGroup_ok {s₀ s : State} {p : Addr} {b : BitVec 32} {j i : Nat} {r : VReg} (hj : j < 16) (hi : i < 4)
    (hr : pR p ∈ s₀.rd ++ s₀.wr) (hp : Reduced s₀.mem p) (hm : r ∈ mins) (h : NL s₀ p b j i s) :
    WP isa (.block (nlGroup i r)) s fun s' => NL s₀ p b j (i + 1) s' ∧ s'.gpr .x11 = s.gpr .x11 := by
  have e : s.gpr .x0 + BitVec.ofNat 64 (16 * i) = coeffAddr p (16 * j + 4 * i) := by
    rw [h.x0, Offset.add_add, coeffAddr]; congr 2; omega_using []
  refine wp_ldrq ⟨by omega_using [], by omega_using [hi]⟩ e (by
    rw [h.keep.rd, h.keep.wr]; exact ⟨_, hr, Arith.Neon.vector_contains p (by omega_using [hj, hi])⟩) fun s1 u1 => ?_
  refine wp_vop (d := .v0) rfl fun s2 u2 => wp_vop (d := r) rfl fun s3 u3 => wp_nil ?_
  have r0 : r ≠ .v0 := by rintro rfl; exact absurd hm (by decide)
  have r1 : .v1 ≠ r := by rintro rfl; exact absurd hm (by decide)
  have er : s3.v r = vmin (s.v r) (s2.v .v0) := by rw [u3.v, u2.other _ r0, u1.other _ r0]
  have eo (t : VReg) (ht : t ≠ r) (ht0 : t ≠ .v0) : s3.v t = s.v t := by rw [u3.other _ ht, u2.other _ ht0, u1.other _ ht0]
  have g : s3.gpr = s.gpr := by rw [u3.gpr, u2.gpr, u1.gpr]
  have m : s3.mem = s.mem := by rw [u3.mem, u2.mem, u1.mem]
  have hg : Good b.toNat (s2.v .v0) ↔ ∀ e < 4, OkN s₀.mem p b.toNat (16 * j + 4 * i + e) := by
    refine forall_congr' fun e => forall_congr' fun he => ?_
    rw [u2.v, vword_map2 _ _ _ he, u1.v, u1.other _ (by decide), h.v1 e he, h.mem, Arith.Neon.vword_read16 _ _ he,
      show coeffAddr p (16 * j + 4 * i) + BitVec.ofNat 64 (4 * e) = coeffAddr p (16 * j + 4 * i + e) by
        rw [coeffAddr, coeffAddr, Offset.add_add]; congr 2; omega_using [],
      ← coeffAt_eq]
    exact ok_iff (hp _ (show _ < 256 by omega_using [hj, hi, he]))
  refine ⟨⟨by rw [g, h.x0], by rw [eo _ r1 (by decide)]; exact h.v1, ?_,
    h.keep.trans (((u1.keep).trans u2.keep).trans (u3.keep ((by decide : ∀ r ∈ mins, r ∉ preservedV) r hm))) |>.mono,
    m.trans h.mem, by rw [g, h.x1], by rw [g, h.x9]⟩, by rw [g]⟩
  have ha : (∀ t ∈ mins, Good b.toNat (s3.v t)) ↔ (∀ t ∈ mins, Good b.toNat (s.v t)) ∧ Good b.toNat (s2.v .v0) := by
    have t0 {t : VReg} (ht : t ∈ mins) : t ≠ .v0 := by rintro rfl; exact absurd ht (by decide)
    refine ⟨fun h => ⟨fun t ht => ?_, ?_⟩, fun h t ht => ?_⟩
    · by_cases e : t = r
      · have := h r hm
        rw [er, good_umin] at this; rw [e]; exact this.1
      · rw [← eo t e (t0 ht)]; exact h t ht
    · have := h r hm
      rw [er, good_umin] at this; exact this.2
    · by_cases e : t = r
      · rw [e, er, good_umin]; exact ⟨h.1 r hm, h.2⟩
      · rw [eo t e (t0 ht)]; exact h.1 t ht
  rw [ha, h.acc, hg]
  refine ⟨fun ⟨h1, h2⟩ k hk => ?_, fun h => ⟨fun k hk => h k (by omega_using [hk]), fun e he => h _ (by omega_using [he])⟩⟩
  by_cases hk' : k < 16 * j + 4 * i
  · exact h1 k hk'
  · have := h2 (k - (16 * j + 4 * i)) (by omega_using [hk, hk'])
    rwa [show 16 * j + 4 * i + (k - (16 * j + 4 * i)) = k by omega_using [hk']] at this

theorem nlBody_ok {s₀ s : State} {p : Addr} {b : BitVec 32} {j : Nat} (hj : j < 16)
    (hr : pR p ∈ s₀.rd ++ s₀.wr) (hp : Reduced s₀.mem p) (h : NL s₀ p b j 0 s) :
    WP isa (.block nlBody) s fun s' => NL s₀ p b (j + 1) 0 s' ∧ s'.gpr .x11 = s.gpr .x11 - BitVec.ofNat 64 1 := by
  unfold nlBody
  simp only [List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (nlGroup_ok hj (i := 0) (by decide) hr hp (by decide) h) fun s1 ⟨h, c1⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (nlGroup_ok hj (i := 1) (by decide) hr hp (by decide) h) fun s2 ⟨h, c2⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (nlGroup_ok hj (i := 2) (by decide) hr hp (by decide) h) fun s3 ⟨h, c3⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (nlGroup_ok hj (i := 3) (by decide) hr hp (by decide) h) fun s4 ⟨h, c4⟩ => ?_
  refine WP.mono (WP.keepV (by decide) (wp_addImm (by decide) fun t o e => wp_subImm (by decide) fun u o' e' =>
    wp_nil (Q := fun u => Only [.x0, .x11] s4 u ∧ u.gpr .x0 = s4.gpr .x0 + BitVec.ofNat 64 64 ∧
      u.gpr .x11 = s4.gpr .x11 - BitVec.ofNat 64 1) ⟨(o.trans o').mono, by rw [o'.get .x0, e], by rw [e', o.get .x11]⟩))
    fun u ⟨⟨o, e0, e11⟩, v⟩ => ⟨⟨?_, by rw [v]; exact h.v1, by rw [v]; exact h.acc, (h.keep.trans o.keep).mono,
      o.mem.trans h.mem, by rw [o.get .x1, h.x1], by rw [o.get .x9, h.x9]⟩, by rw [e11, c4, c3, c2, c1]⟩
  rw [e0, h.x0, Offset.add_add, Nat.mul_succ]

theorem normLt_correct (s₀ : State) (hp : normLtK.pre s₀) :
    ∃ t s', Exec isa normLt s₀ t s' ∧ abiPreserved s₀ s' ∧ normLtK.post s₀ s' := by
  obtain ⟨hrd, hwr, hr⟩ := hp
  have hp' : pR (s₀.gpr .x0) ∈ s₀.rd ++ s₀.wr := by rw [hrd]; exact List.mem_append_left _ (List.mem_singleton_self _)
  let b := (s₀.gpr .x1).setWidth 32
  have hW : WP isa normLt s₀ fun s' =>
      (s'.gpr .x0).setWidth 32 = if normRq [polyAt s₀.mem (s₀.gpr .x0)] < b.toNat then 1 else 0 := by
    refine WP.seq (WP.mono (Q := fun (s : State) => NL s₀ (s₀.gpr .x0) b 0 0 s ∧ s.gpr .x11 = BitVec.ofNat 64 16) ?_ fun s ⟨h, h11⟩ => ?_)
    · simp only [List.append_assoc]
      rw [WP.block_append_iff]
      refine WP.mono (movW_ok .x9 _ s₀) fun s1 ⟨⟨h9, m1⟩, k1⟩ => ?_
      rw [WP.block_append_iff]
      refine WP.mono (VG.Proof.MlDsa.AArch64.Arith.WP.keep [.x1, .x11] (Q := fun s => s.gpr .x1 =
        ((s1.gpr .x1).setWidth 32).setWidth 64 ∧ s.gpr .x11 = BitVec.ofNat 64 16 ∧ s.mem = s1.mem) (by arun) (by rfl))
        fun s2 ⟨⟨h1, h11, m2⟩, k2⟩ => ?_
      refine wp_vop rfl fun s3 u3 => wp_vop rfl fun s4 u4 => wp_vop rfl fun s5 u5 => wp_vop rfl fun s6 u6 =>
        wp_vop rfl fun s7 u7 => wp_vop rfl fun s8 u8 => wp_nil ?_
      have g : s8.gpr = s2.gpr := by rw [u8.gpr, u7.gpr, u6.gpr, u5.gpr, u4.gpr, u3.gpr]
      have e1 : s2.gpr .x1 = b.setWidth 64 := by rw [h1, k1.get .x1]
      have hk := ((((((k1.trans k2).trans u3.keep).trans u4.keep).trans u5.keep).trans u6.keep).trans u7.keep).trans u8.keep
      refine ⟨⟨by rw [g, k2.get .x0, k1.get .x0]; exact (BitVec.add_zero _).symm, fun e he => ?_, ?_, hk.mono,
        by rw [u8.mem, u7.mem, u6.mem, u5.mem, u4.mem, u3.mem, m2, m1], by rw [g, e1], by rw [g, k2.get .x9, h9]; exact q32⟩, by rw [g, h11]⟩
      · rw [u8.get .v1, u7.get .v1, u6.get .v1, u5.get .v1, u4.get .v1, u3.v, vword_dup_s4 _ he, e1]
        exact BitVec.setWidth_setWidth_of_le _ (by decide)
      · refine ⟨fun _ k hk => absurd hk (Nat.not_lt_zero _), fun _ r hr e he => ?_⟩
        have : s8.v r = ~~~(0 : BitVec 128) := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl
          · rw [u8.get .v2, u7.get .v2, u6.get .v2, u5.v, u4.v]
          · rw [u8.get .v3, u7.get .v3, u6.v, u5.get .v0, u4.v]
          · rw [u8.get .v4, u7.v, u6.get .v0, u5.get .v0, u4.v]
          · rw [u8.v, u7.get .v0, u6.get .v0, u5.get .v0, u4.v]
        rw [this]
        have : ∀ e < 4, (vword (~~~(0 : BitVec 128)) e).toNat = 4294967295 := by decide +kernel
        rw [this e he]; exact Nat.lt_add_right _ (by decide)
    · refine WP.seq (WP.mono (wp_countdown (cnt := .x11) (N := 16) (by decide) (by decide) (fun j s => NL s₀ (s₀.gpr .x0) b j 0 s)
        (fun j hj s h _ => nlBody_ok hj hp' hr h) h h11) fun s h => ?_)
      simp only [nlFold, List.cons_append, List.nil_append]
      refine wp_vop rfl fun s1 u1 => wp_vop rfl fun s2 u2 => wp_vop rfl fun s3 u3 => wp_vop rfl fun s4 u4 =>
        wp_vop rfl fun s5 u5 => wp_vop rfl fun s6 u6 => wp_vop rfl fun s7 u7 => wp_vop rfl fun s8 u8 => wp_vop rfl fun s9 u9 => ?_
      refine WP.cons (s' := s9.write .w .x10 (vword (s9.v .v2) 0)) rfl (wp_sub fun t1 o1 e1 => wp_sub fun t2 o2 e2 =>
        wp_sub fun t3 o3 e3 => wp_lsr (by decide) fun t4 o4 e4 => wp_nil ?_)
      have e : t4.gpr .x0 = (s9.gpr .x9 - s9.gpr .x1 - s9.gpr .x1 - (vword (s9.v .v2) 0).setWidth 64) >>> 63 := by
        rw [e4, e3, e2, e1, o2.get .x10, o1.get .x1, o1.get .x10, (only_write _ _ _ _).get .x9,
          (only_write _ _ _ _).get .x1]
        simp [State.write]
      have g : s9.gpr = s.gpr := by
        rw [u9.gpr, u8.gpr, u7.gpr, u6.gpr, u5.gpr, u4.gpr, u3.gpr, u2.gpr, u1.gpr]
      have v : s9.v .v2 = fold (fold (vmin (vmin (s.v .v2) (s.v .v3)) (vmin (s.v .v4) (s.v .v5)))) := by
        rw [u9.v, u8.v, u8.get .v0, u7.v, u7.get .v2, u6.v, u5.v, u5.get .v0, u4.v, u4.get .v2, u3.v, u2.v, u2.get .v2, u1.v,
          u1.get .v4, u1.get .v5]
      rw [e, g, h.x1, h.x9, res_ok]
      refine ite_congr ?_ (fun _ => rfl) fun _ => rfl
      rw [v, good_fold, good_umin, good_umin, good_umin, normRq_lt, eq_iff_iff]
      have hm : (∀ r ∈ mins, Good b.toNat (s.v r)) ↔ (Good b.toNat (s.v .v2) ∧ Good b.toNat (s.v .v3)) ∧
          Good b.toNat (s.v .v4) ∧ Good b.toNat (s.v .v5) := by
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, and_assoc]
      rw [← hm, h.acc]
      refine forall_congr' fun k => forall_congr' fun hk => ?_
      rw [normZq_lt, polyAt_val hr hk, OkN]
  obtain ⟨t, s', he, hpost⟩ := hW
  exact ⟨t, s', he, VG.Proof.MlKem.AArch64.abi_of rfl (by decide +kernel) he, hpost⟩

theorem normLt_ct : ConstantTime isa normLtK.pre normLtK.pub normLt :=
  VG.Taint.constantTime (A := taint) (VG.AArch64.Taint.ofRegs [.x0])
    (fun _ _ _ _ hp => VG.Proof.MlDsa.AArch64.Arith.agree_regs hp.2.2 fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; exact hp.1)
    (by taint_decide)

/-- A state satisfying the precondition. -/
def normLtSat : State where
  gpr r := match r with
    | .x0 => 0x1000 | _ => 0
  sp := 0x10000
  mem _ := 0
  rd := [⟨0x1000, 1024⟩]
  wr := []

theorem normLt_verified : Verified AArch64.target normLt (normLtContract AArch64.abi) :=
  Verified.of_correct normLt_correct normLt_ct (by
    mldsa_implies [normLtContract, normLtSig, normLtK, AArch64.abi, AArch64.argRegs] [normLtSat]
      using normLtSat)

end VG.Proof.MlDsa.AArch64.Round
