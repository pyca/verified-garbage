module

public import VerifiedGarbage.Impl.MlDsa.AArch64.Optimized.MaskThree
public import VerifiedGarbage.Proof.MlDsa.AArch64.Call.Call
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ResidentAbsorb
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ResidentMemory
public import VerifiedGarbage.Proof.Sha3.AArch64.Hybrid.X3Call
public import VerifiedGarbage.Proof.Sha3.AArch64.Link
import VerifiedGarbage.Proof.Framework.AArch64.InterleavePairs
import VerifiedGarbage.Proof.Framework.AArch64.Simd64
import VerifiedGarbage.Proof.Framework.AArch64.SimdMem64
import VerifiedGarbage.Proof.Framework.AArch64.VecPreserved
import VerifiedGarbage.Proof.Framework.AArch64.Lit
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Range
import VerifiedGarbage.Proof.MlDsa.AArch64.Call.Entry
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ResidentMaskBytes
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.Sha3.Arith
meta import VerifiedGarbage.Impl.MlDsa.AArch64.Optimized.MaskThree
meta import VerifiedGarbage.Proof.Framework.AArch64.Lit
meta import VerifiedGarbage.Proof.AesGcm.AArch64.RelBase

/-! # ML-DSA on AArch64: up to five blocks of three SHAKE256 states at a time are correct -/

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Optimized.MaskThree

open VG VG.AArch64
open VG.Proof.MlKem.AArch64
open VG.Impl.MlDsa.AArch64.Optimized.MaskThree
open VG.Proof.Sha3.AArch64.Neon (pairR PairAt wordAddr)
open VG.Proof.Sha3.AArch64.Hybrid.X3 (stR)
open VG.Spec.Sha3 (stateAt bytesAt keccakF xorBytes)

/-! ## Pairs of words -/

section
variable {is : List Instr} {s : State} {Q : State → Prop}

theorem wp_ldpx {a b n : Reg} {o : Nat} {p : Addr} (h : a ≠ b ∧ a ≠ n ∧ o % 8 = 0 ∧ o ≤ 504) (hn : s.gpr n = p)
    (h₁ : InRegions (s.rd ++ s.wr) (p + BitVec.ofNat 64 o) 8) (h₂ : InRegions (s.rd ++ s.wr) (p + BitVec.ofNat 64 (o + 8)) 8)
    (k : ∀ t, Only [a, b] s t → t.gpr a = s.mem.readW (p + BitVec.ofNat 64 o) 64 →
      t.gpr b = s.mem.readW (p + BitVec.ofNat 64 (o + 8)) 64 → WP isa (.block is) t Q) :
    WP isa (.block (.ldp a b n o :: is)) s Q := by
  have w : WP isa (.block (.ldr .x a n o :: .ldr .x b n (o + 8) :: is)) s Q := by
    refine wp_ldrx (a := p + BitVec.ofNat 64 o) ⟨h.2.2.1, by omega⟩ (by rw [hn]) h₁ fun u hu eu => ?_
    refine wp_ldrx (a := p + BitVec.ofNat 64 (o + 8)) ⟨by omega, by omega⟩
      (by rw [hu.gpr n (by simpa using Ne.symm h.2.1), hn]) (by rw [hu.rd, hu.wr]; exact h₂) fun t ht et => ?_
    exact k t ((hu.trans ht).mono (by simp)) (by rw [ht.gpr a (by simpa using h.1), eu]) (by rw [et, hu.mem])
  obtain ⟨t, h1, w⟩ := WP.block_cons_iff.mp w
  obtain ⟨u, h2, w⟩ := WP.block_cons_iff.mp w
  exact WP.block_cons_iff.mpr ⟨u, (Interleave.exec_ldp_two h s).symm.trans
    ((congrArg (fun r : Option State => r.bind (exec (.ldr .x b n (o + 8)))) h1).trans h2), w⟩

theorem wp_stpx {a b n : Reg} {o : Nat} {p : Addr} (h : o % 8 = 0 ∧ o ≤ 504) (hn : s.gpr n = p)
    (h₁ : InRegions s.wr (p + BitVec.ofNat 64 o) 8) (h₂ : InRegions s.wr (p + BitVec.ofNat 64 (o + 8)) 8)
    (k : ∀ t, MemTo s t ((s.mem.writeW (p + BitVec.ofNat 64 o) (s.gpr a)).writeW (p + BitVec.ofNat 64 (o + 8)) (s.gpr b)) →
      WP isa (.block is) t Q) :
    WP isa (.block (.stp a b n o :: is)) s Q := by
  have w : WP isa (.block (.str .x a n o :: .str .x b n (o + 8) :: is)) s Q := by
    refine wp_strx (a := p + BitVec.ofNat 64 o) ⟨h.1, by omega⟩ (by rw [hn]) h₁ fun u hu => ?_
    refine wp_strx (a := p + BitVec.ofNat 64 (o + 8)) ⟨by omega, by omega⟩
      (by rw [hu.gpr, hn]) (by rw [hu.wr]; exact h₂) fun t ht => ?_
    exact k t ⟨ht.gpr.trans hu.gpr, by rw [ht.mem, hu.mem, hu.gpr], ht.rd.trans hu.rd, ht.wr.trans hu.wr,
      ht.sp.trans hu.sp, fun r hr => (ht.vcs r hr).trans (hu.vcs r hr)⟩
  obtain ⟨t, h1, w⟩ := WP.block_cons_iff.mp w
  obtain ⟨u, h2, w⟩ := WP.block_cons_iff.mp w
  exact WP.block_cons_iff.mpr ⟨u, (Interleave.exec_stp_two h s).symm.trans
    ((congrArg (fun r : Option State => r.bind (exec (.str .x b n (o + 8)))) h1).trans h2), w⟩

end

/-! ## Words -/

/-- The first `n` words at `a` are `f`'s. -/
def Words (m : Mem) (a : Addr) (n : Nat) (f : Nat → BitVec 64) : Prop :=
  ∀ i < n, m.readW (a + BitVec.ofNat 64 (8 * i)) 64 = f i

theorem Words.keep {m m' : Mem} {a : Addr} {n k : Nat} {f : Nat → BitVec 64} {rs : List Region} (h : Words m a n f)
    (hn : 8 * n ≤ k) (hk : k ≤ 4096) (hf : Frame rs m m') (hd : ∀ r ∈ rs, (Region.mk a k).Disjoint r) : Words m' a n f :=
  fun i hi => by rw [hf.readW (Offset.contains_base a (by omega) (by omega)) hd (by decide)]; exact h i hi

theorem Words.two {m : Mem} {a : Addr} {n : Nat} {f : Nat → BitVec 64} {v w : BitVec 64} (h : Words m a n f)
    (hn : n ≤ 500) (hv : v = f n) (hw : w = f (n + 1)) :
    Words ((m.writeW (a + BitVec.ofNat 64 (8 * n)) v).writeW (a + BitVec.ofNat 64 (8 * n + 8)) w) a (n + 2) f := by
  intro i hi
  by_cases h1 : i = n + 1
  · subst h1; rw [show 8 * (n + 1) = 8 * n + 8 by omega, Mem.readW_writeW_self64, hw]
  rw [Mem.readW_writeW_sep (Offset.sep a (by omega) (by omega) (by omega)) (by decide)]
  by_cases h0 : i = n
  · subst h0; rw [Mem.readW_writeW_self64, hv]
  · rw [Mem.readW_writeW_sep (Offset.sep a (by omega) (by omega) (by omega)) (by decide)]; exact h i (by omega)

theorem Words.one {m : Mem} {a : Addr} {n : Nat} {f : Nat → BitVec 64} {v : BitVec 64} (h : Words m a n f)
    (hn : n ≤ 500) (hv : v = f n) : Words (m.writeW (a + BitVec.ofNat 64 (8 * n)) v) a (n + 1) f := by
  intro i hi
  by_cases h0 : i = n
  · subst h0; rw [Mem.readW_writeW_self64, hv]
  · rw [Mem.readW_writeW_sep (Offset.sep a (by omega) (by omega) (by omega)) (by decide)]; exact h i (by omega)

theorem read16 {m : Mem} {a : Addr} {x y : BitVec 64} (hx : m.readW a 64 = x) (hy : m.readW (a + BitVec.ofNat 64 8) 64 = y) :
    m.read a 16 = ofVDwords x y := by
  rw [VG.Proof.Sha3.AArch64.Sha3.Vector.dwords (m.read a 16), vdword_read16 _ _ (by decide), vdword_read16 _ _ (by decide),
    ← hx, ← hy]
  exact congrArg (fun p => ofVDwords (m.readW p 64) _) (BitVec.add_zero a)

theorem Words.rate {m : Mem} {a : Addr} {A : Spec.Sha3.State} (h : Words m a 17 fun i => A[i]!) :
    Resident.RateBlock m a 8 A :=
  ⟨fun i hi => read16 ((congrArg (fun d => m.readW (a + BitVec.ofNat 64 d) 64) (by omega)).trans (h (2 * i) (by omega)))
    (by rw [Offset.add_add]
        exact (congrArg (fun d => m.readW (a + BitVec.ofNat 64 d) 64) (by omega)).trans (h (2 * i + 1) (by omega))),
    h 16 (by decide)⟩

theorem words_state {m : Mem} {q : Addr} {n : Nat} (hn : n ≤ 25) : Words m q n fun i => (stateAt m q)[i]! := fun i hi => by
  show _ = (stateAt m q)[i]!
  rw [Proof.Sha3.getElem!_eq _ (by omega)]; unfold stateAt; rw [Vector.getElem_ofFn]

theorem state_ext {m : Mem} {q : Addr} {A : Spec.Sha3.State} (h : Words m q 25 fun i => A[i]!) : stateAt m q = A :=
  Vector.ext fun i hi => by unfold stateAt; rw [Vector.getElem_ofFn, ← Proof.Sha3.getElem!_eq A hi]; exact h i hi

/-- The words of two states. -/
theorem pair_words {m : Mem} {p : Addr} {A B : Spec.Sha3.State} (h : PairAt m p A B) {i : Nat} (hi : i < 25) :
    m.readW (p + BitVec.ofNat 64 (16 * i)) 64 = A[i]! ∧ m.readW (p + BitVec.ofNat 64 (16 * i + 8)) 64 = B[i]! := by
  have e := h i hi
  have e0 := congrArg (fun v => vdword v 0) e
  have e1 := congrArg (fun v => vdword v 1) e
  rw [vdword_read16 _ _ (by decide), vdword_ofVDwords_0] at e0
  rw [vdword_read16 _ _ (by decide), vdword_ofVDwords_1] at e1
  unfold wordAddr at e0 e1
  rw [Offset.add_add] at e0 e1
  exact ⟨e0, e1⟩

/-- A block XORed into a state. -/
theorem xor_state {m m' src : Mem} {q a : Addr} (h : Words m' q 25 fun i =>
      if i < 17 then (stateAt m q)[i]! ^^^ src.readW (a + BitVec.ofNat 64 (8 * i)) 64 else (stateAt m q)[i]!) :
    stateAt m' q = xorBytes (stateAt m q) (bytesAt src a 136) := by
  refine Proof.Sha3.ext_bytes fun j hj => ?_
  have hb : (stateAt m' q)[j / 8]! = if j / 8 < 17 then (stateAt m q)[j / 8]! ^^^ src.readW (a + BitVec.ofNat 64 (8 * (j / 8))) 64
      else (stateAt m q)[j / 8]! := (words_state (m := m') (q := q) (Nat.le_refl 25) (j / 8) (by omega)).symm.trans
    (h (j / 8) (by omega))
  rw [Proof.Sha3.byteOf_xorBytes _ _ hj, Proof.Sha3.byteOf, hb]
  by_cases hl : j < 136
  · rw [ite_eq_left (by omega), BitVec.extractLsb'_xor]
    refine congrArg (_ ^^^ ·) ?_
    rw [Proof.MlKem.bytesAt_getD _ _ hl]
    change (src.read (a + BitVec.ofNat 64 (8 * (j / 8))) 8).extractLsb' _ 8 = _
    rw [Mem.extractLsb'_read _ _ (by omega), Offset.add_add, show 8 * (j / 8) + j % 8 = j by omega]
  · rw [ite_eq_right (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_none (by
      rw [Proof.MlKem.bytesAt_length]; omega)]
    exact BitVec.xor_zero.symm

/-! ## The blocks -/

/-- `n` bytes at `p` are accessible. -/
abbrev In (rs : List Region) (p : Addr) (n : Nat) : Prop := ∀ d k, d + k ≤ n → InRegions rs (p + BitVec.ofNat 64 d) k

theorem In.right {rs ws : List Region} {p : Addr} {n : Nat} (h : In ws p n) : In (rs ++ ws) p n := fun d k hk => by
  obtain ⟨r, hr, hc⟩ := h d k hk; exact ⟨r, List.mem_append_right _ hr, hc⟩

theorem write2 {m m' : Mem} {rs : List Region} {R : Region} {a : Addr} {o : Nat} {v w : BitVec 64} (hf : Frame rs m m')
    (hR : R ∈ rs) (hb : R.base = a) (ho : o + 16 ≤ R.len) (hl : R.len ≤ 4096) :
    Frame rs m ((m'.writeW (a + BitVec.ofNat 64 o) v).writeW (a + BitVec.ofNat 64 (o + 8)) w) := by
  subst hb
  exact (hf.writeW hR _ (Offset.contains_base _ (by omega) (by omega))).writeW hR _
    (Offset.contains_base _ (by omega) (by omega))

/-- The first block of the two states' outputs. -/
theorem squeezePair_ok {s : State} {p a b : Addr} {A B : Spec.Sha3.State} (h19 : s.gpr .x19 = p) (h22 : s.gpr .x22 = a)
    (h3 : s.gpr .x3 = b) (hP : PairAt s.mem p A B) (hin : In (s.rd ++ s.wr) p 400) (ha : In s.wr a 136) (hb : In s.wr b 136)
    (dab : (Region.mk a 136).Disjoint ⟨b, 136⟩) (dpa : (pairR p).Disjoint ⟨a, 136⟩) (dpb : (pairR p).Disjoint ⟨b, 136⟩) :
    WP isa (.block squeezePair) s fun t => Keep [.x6, .x7, .x8, .x9] s t ∧ Frame [⟨a, 136⟩, ⟨b, 136⟩] s.mem t.mem ∧
      Resident.RateBlock t.mem a 8 A ∧ Resident.RateBlock t.mem b 8 B := by
  have hd : ∀ r ∈ [Region.mk a 136, ⟨b, 136⟩], (pairR p).Disjoint r := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨dpa, dpb⟩
  have rd {m : Mem} (hf : Frame [⟨a, 136⟩, ⟨b, 136⟩] s.mem m) {i : Nat} (hi : i < 25) := pair_words (i := i)
    (VG.Proof.Sha3.AArch64.Hybrid.X3.pairAt_frame hP hf hd) hi
  unfold squeezePair
  rw [WP.block_append_iff]
  refine WP.mono (wp_range_flatMap (M := isa) (fun k t => Keep [.x6, .x7, .x8, .x9] s t ∧
    Frame [⟨a, 136⟩, ⟨b, 136⟩] s.mem t.mem ∧ Words t.mem a (2 * k) (fun i => A[i]!) ∧ Words t.mem b (2 * k) fun i => B[i]!)
    (fun k t hk ⟨ht, hf, wa, wb⟩ => ?_) 8 (Nat.le_refl _) s
    ⟨Keep.refl _ _, Frame.refl _ _, fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _)⟩)
    fun t ⟨ht, hf, wa, wb⟩ => ?_
  · refine wp_ldpx (p := p) (o := 32 * k) ⟨by decide, by decide, by omega, by omega⟩ (by rw [ht.get .x19, h19])
      (by rw [ht.rd, ht.wr]; exact hin _ _ (by omega)) (by rw [ht.rd, ht.wr]; exact hin _ _ (by omega)) fun u hu e6 e7 => ?_
    refine wp_ldpx (p := p) (o := 32 * k + 16) ⟨by decide, by decide, by omega, by omega⟩
      (by rw [hu.get .x19, ht.get .x19, h19]) (by rw [hu.rd, hu.wr, ht.rd, ht.wr]; exact hin _ _ (by omega))
      (by rw [hu.rd, hu.wr, ht.rd, ht.wr]; exact hin _ _ (by omega)) fun v hv e8 e9 => ?_
    refine wp_stpx (p := a) (o := 16 * k) ⟨by omega, by omega⟩ (by rw [hv.get .x22, hu.get .x22, ht.get .x22, h22])
      (by rw [hv.wr, hu.wr, ht.wr]; exact ha _ _ (by omega)) (by rw [hv.wr, hu.wr, ht.wr]; exact ha _ _ (by omega))
      fun w hw => ?_
    refine wp_stpx (p := b) (o := 16 * k) ⟨by omega, by omega⟩ (by rw [hw.gpr, hv.get .x3, hu.get .x3, ht.get .x3, h3])
      (by rw [hw.wr, hv.wr, hu.wr, ht.wr]; exact hb _ _ (by omega))
      (by rw [hw.wr, hv.wr, hu.wr, ht.wr]; exact hb _ _ (by omega)) fun x hx => wp_nil ?_
    have r0 := rd hf (i := 2 * k) (by omega)
    have r1 := rd hf (i := 2 * k + 1) (by omega)
    rw [show 16 * (2 * k) = 32 * k by omega] at r0
    rw [show 16 * (2 * k + 1) = 32 * k + 16 by omega] at r1
    have mw : w.mem = (t.mem.writeW (a + BitVec.ofNat 64 (16 * k)) A[2 * k]!).writeW (a + BitVec.ofNat 64 (16 * k + 8)) A[2 * k + 1]! := by
      rw [hw.mem, hv.mem, hu.mem, hv.get .x6, e6, e8, hu.mem, r0.1, r1.1]
    have mx : x.mem = (w.mem.writeW (b + BitVec.ofNat 64 (16 * k)) B[2 * k]!).writeW (b + BitVec.ofNat 64 (16 * k + 8)) B[2 * k + 1]! := by
      rw [hx.mem, hw.gpr, hv.get .x7, e7, e9, hu.mem, r0.2, r1.2]
    have fa : Frame [⟨a, 136⟩] t.mem w.mem := by
      rw [mw]; exact write2 (R := ⟨a, 136⟩) (Frame.refl _ _) (by simp) rfl (by change _ ≤ 136; omega) (by change 136 ≤ 4096; decide)
    have fb : Frame [⟨b, 136⟩] w.mem x.mem := by
      rw [mx]; exact write2 (R := ⟨b, 136⟩) (Frame.refl _ _) (by simp) rfl (by change _ ≤ 136; omega) (by change 136 ≤ 4096; decide)
    refine ⟨((((ht.trans hu.keep).trans hv.keep).trans hw.keep).trans hx.keep).mono (by simp),
      (hf.trans (fa.mono (by simp))).trans (fb.mono (by simp)), ?_, ?_⟩
    · refine Words.keep (k := 136) ?_ (by omega) (by decide) fb (by simpa using dab)
      rw [mw, show 16 * k = 8 * (2 * k) by omega]
      exact wa.two (by omega) rfl rfl
    · rw [mx, show 16 * k = 8 * (2 * k) by omega]
      exact (wb.keep (k := 136) (by omega) (by decide) fa (by simpa using dab.symm)).two (by omega) rfl rfl
  · refine wp_ldpx (p := p) (o := 256) (by decide) (by rw [ht.get .x19, h19])
      (by rw [ht.rd, ht.wr]; exact hin _ _ (by decide)) (by rw [ht.rd, ht.wr]; exact hin _ _ (by decide)) fun u hu e6 e7 => ?_
    refine wp_strx (a := a + BitVec.ofNat 64 128) (by decide) (by rw [hu.get .x22, ht.get .x22, h22])
      (by rw [hu.wr, ht.wr]; exact ha _ _ (by decide)) fun w hw => ?_
    refine wp_strx (a := b + BitVec.ofNat 64 128) (by decide) (by rw [hw.gpr, hu.get .x3, ht.get .x3, h3])
      (by rw [hw.wr, hu.wr, ht.wr]; exact hb _ _ (by decide)) fun x hx => wp_nil ?_
    have r0 := rd hf (i := 16) (by decide)
    have mw : w.mem = t.mem.writeW (a + BitVec.ofNat 64 128) A[16]! := by
      rw [hw.mem, hu.mem, e6]; exact congrArg _ r0.1
    have mx : x.mem = w.mem.writeW (b + BitVec.ofNat 64 128) B[16]! := by
      rw [hx.mem, hw.gpr, e7]; exact congrArg _ r0.2
    have fa : Frame [⟨a, 136⟩] t.mem w.mem := by
      rw [mw]; exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Offset.contains_base _ (by decide) (by decide))
    have fb : Frame [⟨b, 136⟩] w.mem x.mem := by
      rw [mx]; exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Offset.contains_base _ (by decide) (by decide))
    refine ⟨(((ht.trans hu.keep).trans hw.keep).trans hx.keep).mono (by simp),
      (hf.trans (fa.mono (by simp))).trans (fb.mono (by simp)), Words.rate ?_, Words.rate ?_⟩
    · refine Words.keep (k := 136) ?_ (by decide) (by decide) fb (by simpa using dab)
      rw [mw]; exact wa.one (by decide) rfl
    · rw [mx]; exact (wb.keep (k := 136) (by decide) (by decide) fa (by simpa using dab.symm)).one (by decide) rfl

/-- The first block of the third state's output. -/
theorem copyThird_ok {s : State} {q a : Addr} (h5 : s.gpr .x5 = q) (h4 : s.gpr .x4 = a)
    (hin : In (s.rd ++ s.wr) q 200) (ha : In s.wr a 136) (dqa : (stR q).Disjoint ⟨a, 136⟩) :
    WP isa (.block copyThird) s fun t => Keep [.x6, .x7] s t ∧ Frame [⟨a, 136⟩] s.mem t.mem ∧
      Resident.RateBlock t.mem a 8 (stateAt s.mem q) := by
  have rd {m : Mem} (hf : Frame [⟨a, 136⟩] s.mem m) {i : Nat} (hi : i < 25) :
      m.readW (q + BitVec.ofNat 64 (8 * i)) 64 = (stateAt s.mem q)[i]! := by
    rw [hf.readW (r := stR q) (Offset.contains_base _ (by omega) (by omega)) (by simpa using dqa) (by decide)]
    exact words_state (Nat.le_refl _) i hi
  unfold copyThird
  rw [WP.block_append_iff]
  refine WP.mono (wp_range_flatMap (M := isa) (fun k t => Keep [.x6, .x7] s t ∧
    Frame [⟨a, 136⟩] s.mem t.mem ∧ Words t.mem a (2 * k) fun i => (stateAt s.mem q)[i]!)
    (fun k t hk ⟨ht, hf, wa⟩ => ?_) 8 (Nat.le_refl _) s
    ⟨Keep.refl _ _, Frame.refl _ _, fun _ h => absurd h (Nat.not_lt_zero _)⟩) fun t ⟨ht, hf, wa⟩ => ?_
  · refine wp_ldpx (p := q) (o := 16 * k) ⟨by decide, by decide, by omega, by omega⟩ (by rw [ht.get .x5, h5])
      (by rw [ht.rd, ht.wr]; exact hin _ _ (by omega)) (by rw [ht.rd, ht.wr]; exact hin _ _ (by omega)) fun u hu e6 e7 => ?_
    refine wp_stpx (p := a) (o := 16 * k) ⟨by omega, by omega⟩ (by rw [hu.get .x4, ht.get .x4, h4])
      (by rw [hu.wr, ht.wr]; exact ha _ _ (by omega)) (by rw [hu.wr, ht.wr]; exact ha _ _ (by omega)) fun w hw => wp_nil ?_
    have r0 := rd hf (i := 2 * k) (by omega)
    have r1 := rd hf (i := 2 * k + 1) (by omega)
    rw [show 8 * (2 * k) = 16 * k by omega] at r0
    rw [show 8 * (2 * k + 1) = 16 * k + 8 by omega] at r1
    have mw := hw.mem
    rw [hu.mem, e6, e7, r0, r1] at mw
    refine ⟨((ht.trans hu.keep).trans hw.keep).mono (by simp), ?_, ?_⟩
    · rw [mw]; exact write2 (R := ⟨a, 136⟩) hf (by simp) rfl (by change _ ≤ 136; omega) (by change 136 ≤ 4096; decide)
    · rw [mw, show 16 * k = 8 * (2 * k) by omega]; exact wa.two (by omega) rfl rfl
  · refine wp_ldrx (a := q + BitVec.ofNat 64 128) (by decide) (by rw [ht.get .x5, h5])
      (by rw [ht.rd, ht.wr]; exact hin _ _ (by decide)) fun u hu e6 => ?_
    refine wp_strx (a := a + BitVec.ofNat 64 128) (by decide) (by rw [hu.get .x4, ht.get .x4, h4])
      (by rw [hu.wr, ht.wr]; exact ha _ _ (by decide)) fun w hw => wp_nil ?_
    have r0 := rd hf (i := 16) (by decide)
    have mw : w.mem = t.mem.writeW (a + BitVec.ofNat 64 128) (stateAt s.mem q)[16]! := by
      rw [hw.mem, hu.mem, e6]; exact congrArg _ r0
    refine ⟨((ht.trans hu.keep).trans hw.keep).mono (by simp), ?_, Words.rate ?_⟩
    · rw [mw]; exact hf.writeW (List.mem_singleton_self _) _ (Offset.contains_base _ (by decide) (by decide))
    · rw [mw]; exact wa.one (by decide) rfl

/-- The third state's words after `n` words of the message. -/
abbrev xored (m : Mem) (q a : Addr) (n : Nat) (i : Nat) : BitVec 64 :=
  if i < n then (stateAt m q)[i]! ^^^ m.readW (a + BitVec.ofNat 64 (8 * i)) 64 else (stateAt m q)[i]!

/-- The next block of the message into the third state. -/
theorem absorbThird_ok {s : State} {p q a : Addr} (h19 : s.gpr .x19 = p) (hq : p + BitVec.ofNat 64 400 = q)
    (h21 : s.gpr .x21 = a) (hin : In (s.rd ++ s.wr) a 136) (hw : In s.wr q 200) (d : (Region.mk a 136).Disjoint (stR q)) :
    WP isa (.block absorbThird) s fun t => Keep [.x5, .x6, .x7, .x8, .x9] s t ∧ Frame [stR q] s.mem t.mem ∧
      stateAt t.mem q = xorBytes (stateAt s.mem q) (bytesAt s.mem a 136) := by
  have msg {m : Mem} (hf : Frame [stR q] s.mem m) {o : Nat} (hi : o + 8 ≤ 136) :
      m.readW (a + BitVec.ofNat 64 o) 64 = s.mem.readW (a + BitVec.ofNat 64 o) 64 :=
    hf.readW (r := ⟨a, 136⟩) (Offset.contains_base _ (by omega) (by omega)) (by simpa using d) (by decide)
  have upd {m : Mem} {k : Nat} (hk : k < 17) (h : Words m q 25 (xored s.mem q a k)) :
      Words (m.writeW (q + BitVec.ofNat 64 (8 * k)) (s.mem.readW (a + BitVec.ofNat 64 (8 * k)) 64 ^^^ xored s.mem q a k k))
        q 25 (xored s.mem q a (k + 1)) := fun i hi => by
    unfold xored
    by_cases e : i = k
    · subst e; rw [Mem.readW_writeW_self64, ite_eq_right (Nat.lt_irrefl _), ite_eq_left (Nat.lt_succ_self _), BitVec.xor_comm]
    · rw [Mem.readW_writeW_sep (Offset.sep q (by omega) (by omega) (by omega)) (by decide), h i hi]
      unfold xored
      by_cases hl : i < k
      · rw [ite_eq_left hl, ite_eq_left (by omega)]
      · rw [ite_eq_right hl, ite_eq_right (by omega)]
  unfold absorbThird
  rw [List.append_assoc, WP.block_append_iff]
  refine wp_addImm (by decide) fun s1 h1 e5 => wp_nil ?_
  rw [h19, hq] at e5
  rw [WP.block_append_iff]
  refine WP.mono (wp_range_flatMap (M := isa) (fun k t => Keep [.x5, .x6, .x7, .x8, .x9] s t ∧ t.gpr .x5 = q ∧
    Frame [stR q] s.mem t.mem ∧ Words t.mem q 25 (xored s.mem q a (2 * k)))
    (fun k t hk ⟨ht, h5, hf, hx⟩ => ?_) 8 (Nat.le_refl _) s1
    ⟨h1.keep.mono (by simp), e5, by rw [h1.mem]; exact Frame.refl _ _, fun i hi => by
      unfold xored; rw [h1.mem, ite_eq_right (by omega)]; exact words_state (Nat.le_refl _) i hi⟩) fun t ⟨ht, h5, hf, hx⟩ => ?_
  · refine wp_ldpx (p := a) (o := 16 * k) ⟨by decide, by decide, by omega, by omega⟩ (by rw [ht.get .x21, h21])
      (by rw [ht.rd, ht.wr]; exact hin _ _ (by omega)) (by rw [ht.rd, ht.wr]; exact hin _ _ (by omega)) fun u hu e6 e7 => ?_
    refine wp_ldpx (p := q) (o := 16 * k) ⟨by decide, by decide, by omega, by omega⟩ (by rw [hu.get .x5, h5])
      (by rw [hu.rd, hu.wr, ht.rd, ht.wr]; exact In.right hw _ _ (by omega))
      (by rw [hu.rd, hu.wr, ht.rd, ht.wr]; exact In.right hw _ _ (by omega)) fun v hv e8 e9 => ?_
    refine wp_eor fun w hw' ew => wp_eor fun x hx' ex => ?_
    refine wp_stpx (p := q) (o := 16 * k) ⟨by omega, by omega⟩
      (by rw [hx'.get .x5, hw'.get .x5, hv.get .x5, hu.get .x5, h5])
      (by rw [hx'.wr, hw'.wr, hv.wr, hu.wr, ht.wr]; exact hw _ _ (by omega))
      (by rw [hx'.wr, hw'.wr, hv.wr, hu.wr, ht.wr]; exact hw _ _ (by omega)) fun y hy => wp_nil ?_
    have r0 := hx (2 * k) (by omega)
    have r1 := hx (2 * k + 1) (by omega)
    have r1' : xored s.mem q a (2 * k) (2 * k + 1) = xored s.mem q a (2 * k + 1) (2 * k + 1) := by
      unfold xored; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    have my : y.mem = (t.mem.writeW (q + BitVec.ofNat 64 (8 * (2 * k)))
          (s.mem.readW (a + BitVec.ofNat 64 (8 * (2 * k))) 64 ^^^ xored s.mem q a (2 * k) (2 * k))).writeW
        (q + BitVec.ofNat 64 (8 * (2 * k + 1)))
          (s.mem.readW (a + BitVec.ofNat 64 (8 * (2 * k + 1))) 64 ^^^ xored s.mem q a (2 * k + 1) (2 * k + 1)) := by
      rw [← r1', ← r0, ← r1, hy.mem, hx'.mem, hw'.mem, hv.mem, hu.mem, hx'.get .x6, ew, ex, hw'.get .x7, hw'.get .x9,
        hv.get .x6, hv.get .x7, e6, e7, e8, e9, hu.mem, msg hf (by omega), msg hf (by omega),
        show 8 * (2 * k) = 16 * k by omega, show 8 * (2 * k + 1) = 16 * k + 8 by omega]
    refine ⟨((((((ht.trans hu.keep).trans hv.keep).trans hw'.keep).trans hx'.keep).trans hy.keep)).mono (by simp), ?_, ?_, ?_⟩
    · rw [hy.gpr, hx'.get .x5, hw'.get .x5, hv.get .x5, hu.get .x5, h5]
    · rw [hy.mem, hx'.mem, hw'.mem, hv.mem, hu.mem]
      exact write2 (R := stR q) hf (by simp) rfl (by change _ ≤ 200; omega) (by change 200 ≤ 4096; decide)
    · rw [my]; exact upd (by omega) (upd (by omega) hx)
  · refine wp_ldrx (a := a + BitVec.ofNat 64 128) (by decide) (by rw [ht.get .x21, h21])
      (by rw [ht.rd, ht.wr]; exact hin _ _ (by decide)) fun u hu e6 => ?_
    refine wp_ldrx (a := q + BitVec.ofNat 64 128) (by decide) (by rw [hu.get .x5, h5])
      (by rw [hu.rd, hu.wr, ht.rd, ht.wr]; exact In.right hw _ _ (by decide)) fun v hv e8 => ?_
    refine wp_eor fun w hw' ew => ?_
    refine wp_strx (a := q + BitVec.ofNat 64 128) (by decide) (by rw [hw'.get .x5, hv.get .x5, hu.get .x5, h5])
      (by rw [hw'.wr, hv.wr, hu.wr, ht.wr]; exact hw _ _ (by decide)) fun y hy => wp_nil ?_
    have my : y.mem = t.mem.writeW (q + BitVec.ofNat 64 (8 * 16))
        (s.mem.readW (a + BitVec.ofNat 64 (8 * 16)) 64 ^^^ xored s.mem q a 16 16) := by
      rw [← hx 16 (by decide), hy.mem, hw'.mem, hv.mem, hu.mem, ew, hv.get .x6, e6, e8, hu.mem, msg hf (by decide)]
    refine ⟨(((((ht.trans hu.keep).trans hv.keep).trans hw'.keep).trans hy.keep)).mono (by simp), ?_, xor_state ?_⟩
    · rw [hy.mem, hw'.mem, hv.mem, hu.mem]
      exact hf.writeW (List.mem_singleton_self _) _ (Offset.contains_base q (by decide) (by decide))
    · rw [my]; exact upd (by decide) hx

/-! ## The regions -/

abbrev sd (σ : State) : Addr := σ.gpr .x0
abbrev mg (σ : State) : Addr := σ.gpr .x1
abbrev ou (σ : State) : Addr := σ.gpr .x2
abbrev sr (σ : State) : Addr := σ.gpr .x3
/-- The third state. -/
abbrev th (σ : State) : Addr := sr σ + BitVec.ofNat 64 400
/-- How many blocks. -/
abbrev nb (σ : State) : Nat := (σ.gpr .x4).toNat

/-- The output and the working space may not overlap each other or the inputs. -/
structure PreN (N : Nat) (σ : State) : Prop where
  rd : σ.rd = [⟨sd σ, 132⟩, ⟨mg σ, 680⟩]
  wr : σ.wr = [⟨ou σ, 2040⟩, ⟨sr σ, 776⟩]
  so : (Region.mk (sd σ) 132).Disjoint ⟨ou σ, 2040⟩
  ss : (Region.mk (sd σ) 132).Disjoint ⟨sr σ, 776⟩
  mo : (Region.mk (mg σ) 680).Disjoint ⟨ou σ, 2040⟩
  ms : (Region.mk (mg σ) 680).Disjoint ⟨sr σ, 776⟩
  os : (Region.mk (ou σ) 2040).Disjoint ⟨sr σ, 776⟩
  n1 : 1 ≤ nb σ
  n5 : nb σ ≤ 5
  /-- The `N` bytes below the stack pointer, for the frames, are apart from the buffers. -/
  room : N ≤ σ.sp.toNat
  ks : (Region.mk (sd σ) 132).Disjoint (below σ.sp N)
  km : (Region.mk (mg σ) 680).Disjoint (below σ.sp N)
  ko : (Region.mk (ou σ) 2040).Disjoint (below σ.sp N)
  kr : (Region.mk (sr σ) 776).Disjoint (below σ.sp N)

/-- For the code, whose permutation takes 48 bytes. -/
abbrev Pre := PreN 48

/-- What the function leaves as its caller had it, or can restore. -/
structure Env (σ s : State) : Prop where
  x19 : s.gpr .x19 = sr σ
  keep : ∀ r ∈ preserved, r ∉ saved → s.gpr r = σ.gpr r
  saved : Words s.mem (sr σ + BitVec.ofNat 64 736) 5 fun i => σ.gpr (saved[i]!)
  frame : Frame [⟨ou σ, 2040⟩, ⟨sr σ, 776⟩, ⟨σ.sp - 48, 48⟩] σ.mem s.mem
  rd : s.rd = σ.rd
  wr : s.wr = σ.wr
  sp : s.sp = σ.sp
  vcs : ∀ r ∈ preservedV, (s.v r).extractLsb' 0 64 = (σ.v r).extractLsb' 0 64

variable {σ s : State}

theorem Env.low (h : Env σ s) (hp : Pre σ) {rs : List Reg} {W : List Region} {t : State} (hk : Keep rs s t)
    (hr : ∀ r ∈ preserved, r ∉ Impl.MlDsa.AArch64.Optimized.MaskThree.saved → r ∉ rs) (h19 : Reg.x19 ∉ rs)
    (hf : Frame W s.mem t.mem) (hW : ∀ r ∈ W, Region.Sub r ⟨ou σ, 2040⟩ ∨ Region.Sub r ⟨sr σ, 736⟩) : Env σ t where
  x19 := (hk.gpr _ h19).trans h.x19
  keep r h1 h2 := (hk.gpr r (hr r h1 h2)).trans (h.keep r h1 h2)
  saved := h.saved.keep (k := 40) (by decide) (by decide) hf fun r hr => by
    rcases hW r hr with hs | hs
    · exact ((hp.os.symm.sub_left (Offset.sub_base _ (by decide))).sub_right hs)
    · exact (Offset.disjoint_base _ (by decide) (by decide)).sub_right hs
  frame := h.frame.trans (hf.sub fun r hr => by
    rcases hW r hr with hs | hs
    · exact ⟨_, by simp, hs⟩
    · exact ⟨⟨sr σ, 776⟩, by simp, fun _ h => Region.sub_prefix (by decide) _ (hs _ h)⟩)
  rd := hk.rd.trans h.rd
  wr := hk.wr.trans h.wr
  sp := hk.sp.trans h.sp
  vcs r hr := (hk.vcs r hr).trans (h.vcs r hr)

/-- `Env.low` for writes that may also reach the permutation's frame. -/
theorem Env.lowK (h : Env σ s) (hp : Pre σ) {rs : List Reg} {W : List Region} {t : State} (hk : Keep rs s t)
    (hr : ∀ r ∈ preserved, r ∉ Impl.MlDsa.AArch64.Optimized.MaskThree.saved → r ∉ rs) (h19 : Reg.x19 ∉ rs)
    (hf : Frame W s.mem t.mem)
    (hW : ∀ r ∈ W, Region.Sub r ⟨ou σ, 2040⟩ ∨ Region.Sub r ⟨sr σ, 736⟩ ∨ Region.Sub r ⟨σ.sp - 48, 48⟩) :
    Env σ t where
  x19 := (hk.gpr _ h19).trans h.x19
  keep r h1 h2 := (hk.gpr r (hr r h1 h2)).trans (h.keep r h1 h2)
  saved := h.saved.keep (k := 40) (by decide) (by decide) hf fun r hr => by
    rcases hW r hr with hs | hs | hs
    · exact ((hp.os.symm.sub_left (Offset.sub_base _ (by decide))).sub_right hs)
    · exact (Offset.disjoint_base _ (by decide) (by decide)).sub_right hs
    · exact (hp.kr.sub_left (Offset.sub_base _ (by decide))).sub_right hs
  frame := h.frame.trans (hf.sub fun r hr => by
    rcases hW r hr with hs | hs | hs
    · exact ⟨_, by simp, hs⟩
    · exact ⟨⟨sr σ, 776⟩, by simp, fun _ h => Region.sub_prefix (by decide) _ (hs _ h)⟩
    · exact ⟨_, by simp, hs⟩)
  rd := hk.rd.trans h.rd
  wr := hk.wr.trans h.wr
  sp := hk.sp.trans h.sp
  vcs r hr := (hk.vcs r hr).trans (h.vcs r hr)

theorem Pre.outW (hp : Pre σ) (h : s.wr = σ.wr) {d n : Nat} (hd : d + n ≤ 2040) :
    In s.wr (ou σ + BitVec.ofNat 64 d) n := fun e k hk => by
  rw [h, hp.wr, Offset.add_add]
  exact ⟨⟨ou σ, 2040⟩, by simp, Offset.contains_base _ (by change _ ≤ 2040; omega) (by omega)⟩

theorem Pre.scrW (hp : Pre σ) (h : s.wr = σ.wr) {d n : Nat} (hd : d + n ≤ 776) :
    In s.wr (sr σ + BitVec.ofNat 64 d) n := fun e k hk => by
  rw [h, hp.wr, Offset.add_add]
  exact ⟨⟨sr σ, 776⟩, by simp, Offset.contains_base _ (by change _ ≤ 776; omega) (by omega)⟩

/-- The output of `n` permutations, `f 1`, …, `f n`. -/
def Blocks (m : Mem) (a : Addr) (n : Nat) (f : Nat → Spec.Sha3.State) : Prop :=
  ∀ i < n, Resident.RateBlock m (a + BitVec.ofNat 64 (136 * i)) 8 (f (i + 1))

theorem Blocks.snoc {m m' : Mem} {a : Addr} {n : Nat} {f : Nat → Spec.Sha3.State} {rs : List Region} (h : Blocks m a n f)
    (hn : n ≤ 5) (hf : Frame rs m m') (hd : ∀ r ∈ rs, (Region.mk a (136 * n)).Disjoint r)
    (hl : Resident.RateBlock m' (a + BitVec.ofNat 64 (136 * n)) 8 (f (n + 1))) : Blocks m' a (n + 1) f := fun i hi => by
  by_cases e : i = n
  · subst e; exact hl
  · exact (h i (by omega)).keep (by decide) hf fun r hr => (hd r hr).sub_left (Offset.sub_base _ (by omega))

/-- The message of the third state. -/
abbrev msg (σ : State) : List Byte := bytesAt σ.mem (mg σ) 680

/-- After `b` blocks. -/
structure Inv (σ : State) (b : Nat) (s : State) : Prop where
  env : Env σ s
  x21 : s.gpr .x21 = mg σ + BitVec.ofNat 64 (136 * b)
  x22 : s.gpr .x22 = ou σ + BitVec.ofNat 64 (136 * b)
  x23 : s.gpr .x23 = BitVec.ofNat 64 (nb σ - b)
  pair : PairAt s.mem (sr σ) (Resident.permuted (ResidentMask.seedState σ.mem (sd σ)) b)
    (Resident.permuted (ResidentMask.seedState σ.mem (sd σ + 66)) b)
  third : stateAt s.mem (th σ) = Proof.Sha3.absorbN 136 (msg σ) b
  out0 : Blocks s.mem (ou σ) b (Resident.permuted (ResidentMask.seedState σ.mem (sd σ)))
  out1 : Blocks s.mem (ou σ + BitVec.ofNat 64 680) b (Resident.permuted (ResidentMask.seedState σ.mem (sd σ + 66)))
  out2 : Blocks s.mem (ou σ + BitVec.ofNat 64 1360) b (Proof.Sha3.absorbN 136 (msg σ))

/-! ## A step -/

theorem callAt (hp : Pre σ) (h : Env σ s) :
    Sha3.AArch64.Hybrid.X3.CallAt .x19 400 600 (sr σ) (th σ) (sr σ + BitVec.ofNat 64 600) s where
  base := h.x19
  hst := rfl
  hq := rfl
  d01 := Offset.base_disjoint _ (by decide) (by decide)
  d02 := Offset.base_disjoint _ (by decide) (by decide)
  d12 := Offset.disjoint _ (by decide) (by decide) (by decide)
  cov := by
    rw [h.wr.trans hp.wr]
    refine Covers.of_sub fun r hr => ⟨⟨sr σ, 776⟩, by simp, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨0, (BitVec.add_zero _).symm, by change 0 + 400 ≤ 776; decide⟩
    · exact ⟨400, rfl, by change 400 + 200 ≤ 776; decide⟩
    · exact ⟨600, rfl, by change 600 + 136 ≤ 776; decide⟩
  sp48 := by rw [h.sp]; exact hp.room
  d0k := by rw [h.sp]; exact hp.kr.sub_left (Region.sub_prefix (by decide : 400 ≤ 776))
  d1k := by rw [h.sp]; exact hp.kr.sub_left (Offset.sub_base _ (d := 400) (n := 200) (k := 776) (by decide))
  dqk := by rw [h.sp]; exact hp.kr.sub_left (Offset.sub_base _ (d := 600) (n := 136) (k := 776) (by decide))

/-- What a step writes. -/
abbrev outs (σ : State) (b : Nat) : List Region :=
  [⟨ou σ + BitVec.ofNat 64 (136 * b), 136⟩, ⟨ou σ + BitVec.ofNat 64 (680 + 136 * b), 136⟩,
    ⟨ou σ + BitVec.ofNat 64 (1360 + 136 * b), 136⟩]

theorem serialize_ok {b : Nat} {A B : Spec.Sha3.State} (hp : Pre σ) (h : Env σ s) (hb : b < 5)
    (h22 : s.gpr .x22 = ou σ + BitVec.ofNat 64 (136 * b)) (hP : PairAt s.mem (sr σ) A B) :
    WP isa (.block serialize) s fun t => Keep [.x3, .x4, .x5, .x6, .x7, .x8, .x9, .x21, .x22, .x23] s t ∧
      Frame (outs σ b) s.mem t.mem ∧
      (Resident.RateBlock t.mem (ou σ + BitVec.ofNat 64 (136 * b)) 8 A ∧
        Resident.RateBlock t.mem (ou σ + BitVec.ofNat 64 (680 + 136 * b)) 8 B ∧
        Resident.RateBlock t.mem (ou σ + BitVec.ofNat 64 (1360 + 136 * b)) 8 (stateAt s.mem (th σ))) ∧
      t.gpr .x21 = s.gpr .x21 + BitVec.ofNat 64 136 ∧ t.gpr .x22 = s.gpr .x22 + BitVec.ofNat 64 136 ∧
      t.gpr .x23 = s.gpr .x23 - BitVec.ofNat 64 1 := by
  have os {d n e k : Nat} (h1 : d + n ≤ 776) (h2 : e + k ≤ 2040) :
      (Region.mk (sr σ + BitVec.ofNat 64 d) n).Disjoint ⟨ou σ + BitVec.ofNat 64 e, k⟩ :=
    (hp.os.symm.sub_left (Offset.sub_base _ h1)).sub_right (Offset.sub_base _ h2)
  have os0 {e k : Nat} (h2 : e + k ≤ 2040) : (pairR (sr σ)).Disjoint ⟨ou σ + BitVec.ofNat 64 e, k⟩ :=
    (hp.os.symm.sub_left (Region.sub_prefix (by decide))).sub_right (Offset.sub_base _ h2)
  unfold serialize
  rw [List.append_assoc, List.append_assoc, WP.block_append_iff]
  refine wp_addImm (by decide) fun a ha e3 => wp_addImm (by decide) fun c hc e4 => wp_addImm (by decide) fun d hd e5 => wp_nil ?_
  have hk : Keep [.x3, .x4, .x5] s d := ((ha.keep.trans hc.keep).trans hd.keep).mono (by simp)
  have hm : d.mem = s.mem := by rw [hd.mem, hc.mem, ha.mem]
  have g3 : d.gpr .x3 = ou σ + BitVec.ofNat 64 (680 + 136 * b) := by
    rw [hd.get .x3, hc.get .x3, e3, h22, Offset.add_add, Nat.add_comm]
  have g4 : d.gpr .x4 = ou σ + BitVec.ofNat 64 (1360 + 136 * b) := by
    rw [hd.get .x4, e4, ha.get .x22, h22, Offset.add_add, Nat.add_comm]
  have g5 : d.gpr .x5 = th σ := by rw [e5, hc.get .x19, ha.get .x19, h.x19]
  have hwr := hk.wr.trans h.wr
  rw [WP.block_append_iff]
  refine WP.mono (squeezePair_ok (p := sr σ) (A := A) (B := B) (by rw [hk.get .x19, h.x19]) (by rw [hk.get .x22, h22])
    g3 (by rw [hm]; exact hP)
    (In.right fun e k he => by
      have := hp.scrW (d := 0) hwr (by decide : 0 + 400 ≤ 776) e k he
      rwa [BitVec.add_zero] at this)
    (hp.outW (d := 136 * b) hwr (by omega)) (hp.outW hwr (by omega))
    (Offset.disjoint (d := 136 * b) _ (by omega) (by omega) (by omega)) (os0 (by omega)) (os0 (by omega))) fun u ⟨hu, hfu, ra, rb⟩ => ?_
  rw [hm] at hfu
  have hth : stateAt u.mem (th σ) = stateAt s.mem (th σ) :=
    VG.Proof.Sha3.AArch64.Hybrid.X3.stateAt_frame hfu fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> exact os (by decide) (by omega)
  rw [WP.block_append_iff]
  refine WP.mono (copyThird_ok (q := th σ) (by rw [hu.get .x5, g5]) (by rw [hu.get .x4, g4])
    (In.right (hp.scrW (hu.wr.trans hwr) (by decide))) (hp.outW (d := 1360 + 136 * b) (hu.wr.trans hwr) (by omega))
    (os (by decide) (by omega))) fun v ⟨hv, hfv, rc⟩ => ?_
  refine wp_addImm (by decide) fun w hw ew => wp_addImm (by decide) fun x hx ex => wp_subImm (by decide) fun t ht et => wp_nil ?_
  have hmt : t.mem = v.mem := by rw [ht.mem, hx.mem, hw.mem]
  rw [hth] at rc
  refine ⟨(((((hk.trans hu).trans hv).trans hw.keep).trans hx.keep).trans ht.keep).mono (by simp), ?_, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [hmt]; exact (hfu.mono (by simp)).trans (hfv.mono (by simp))
  · rw [hmt]; exact ra.keep (by decide) hfv (by
      simp only [List.mem_singleton, forall_eq]; exact Offset.disjoint _ (by omega) (by omega) (by omega))
  · rw [hmt]; exact rb.keep (by decide) hfv (by
      simp only [List.mem_singleton, forall_eq]; exact Offset.disjoint _ (by omega) (by omega) (by omega))
  · rw [hmt]; exact rc
  · rw [ht.get .x21, hx.get .x21, ew, hv.get .x21, hu.get .x21, hk.get .x21]
  · rw [ht.get .x22, ex, hw.get .x22, hv.get .x22, hu.get .x22, hk.get .x22]
  · rw [et, hx.get .x23, hw.get .x23, hv.get .x23, hu.get .x23, hk.get .x23]

theorem sub3 (σ : State) : ∀ r ∈ [pairR (sr σ), stR (th σ), VG.Proof.Sha3.AArch64.Neon.X2.callR (sr σ + BitVec.ofNat 64 600)],
    Region.Sub r ⟨ou σ, 2040⟩ ∨ Region.Sub r ⟨sr σ, 736⟩ := fun r hr => by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact .inr (Region.sub_prefix (by decide))
  · exact .inr (Offset.sub_base _ (by decide))
  · exact .inr (Offset.sub_base _ (by decide))

/-- The states before a permutation. -/
theorem absorbStep_ok {b : Nat} (hp : Pre σ) (h : Inv σ b s) (hb : b < 5) :
    WP isa (.block absorbThird) s fun a => Keep [.x5, .x6, .x7, .x8, .x9] s a ∧ Frame [stR (th σ)] s.mem a.mem ∧ Env σ a ∧
      keccakF (stateAt a.mem (th σ)) = Proof.Sha3.absorbN 136 (msg σ) (b + 1) ∧
      PairAt a.mem (sr σ) (Resident.permuted (ResidentMask.seedState σ.mem (sd σ)) b)
        (Resident.permuted (ResidentMask.seedState σ.mem (sd σ + 66)) b) := by
  have hwr := h.env.wr
  have ms : (Region.mk (mg σ + BitVec.ofNat 64 (136 * b)) 136).Disjoint (stR (th σ)) :=
    (hp.ms.sub_left (Offset.sub_base _ (by omega))).sub_right (Offset.sub_base _ (by decide))
  have hmsg : bytesAt s.mem (mg σ + BitVec.ofNat 64 (136 * b)) 136 = Spec.Sha3.block 136 (msg σ) b := by
    rw [Proof.MlKem.bytesAt_frame h.env.frame (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact hp.mo.sub_left (Offset.sub_base _ (by omega))
      · exact hp.ms.sub_left (Offset.sub_base _ (by omega))
      · exact hp.km.sub_left (Offset.sub_base _ (by omega))) (by decide)]
    refine List.ext_getElem (by
      simp only [Spec.Sha3.block, List.length_take, List.length_drop, Proof.MlKem.bytesAt_length]; omega) fun i h1 h2 => ?_
    simp only [Spec.Sha3.block, List.getElem_take, List.getElem_drop, Proof.MlKem.bytesAt_getElem, Offset.add_add]
  refine WP.mono (absorbThird_ok (p := sr σ) (q := th σ) h.env.x19 rfl h.x21 (fun d n hd => by
      rw [h.env.rd, hp.rd, Offset.add_add]
      exact ⟨⟨mg σ, 680⟩, by simp, Offset.contains_base _ (by change _ ≤ 680; omega) (by omega)⟩)
    (hp.scrW hwr (by decide)) ms) fun a ⟨ha, hfa, sa⟩ => ⟨ha, hfa, ?_, ?_, ?_⟩
  · exact h.env.low hp ha (by decide) (by decide) hfa fun r hr => sub3 σ r (by rw [List.mem_singleton.mp hr]; simp)
  · rw [sa, h.third, hmsg, ← Proof.Sha3.absorbN_succ]
  · exact VG.Proof.Sha3.AArch64.Hybrid.X3.pairAt_frame h.pair hfa (by
      simp only [List.mem_singleton, forall_eq]; exact Offset.base_disjoint _ (by decide) (by decide))

theorem step_ok {sha3 : Impl.Sha3.AArch64.PairKernel} {b : Nat} (hp : Pre σ) (h : Inv σ b s) (hn : b < nb σ) : WP isa (step sha3) s (Inv σ (b + 1)) := by
  have hb : b < 5 := by have := hp.n5; omega
  refine WP.seq (WP.mono (absorbStep_ok hp h hb) fun a ⟨ha, hfa, hea, sa, hPa⟩ => WP.seq ?_)
  refine WP.mono (Sha3.AArch64.Hybrid.X3.call_keep (callAt hp hea) (by decide) (by decide) (by decide) (by decide) (by decide) hPa)
    fun c ⟨hc, hfc, hPc, htc⟩ => ?_
  rw [hea.sp] at hfc
  have hec : Env σ c := hea.lowK hp hc (by decide) (by decide) hfc fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h
    · exact (sub3 σ r (by rw [h]; simp)).elim .inl (.inr ∘ .inl)
    · exact (sub3 σ r (by rw [h]; simp)).elim .inl (.inr ∘ .inl)
    · exact (sub3 σ r (by rw [h]; simp)).elim .inl (.inr ∘ .inl)
    · subst h; exact .inr (.inr fun _ h => h)
  rw [sa] at htc
  refine WP.mono (serialize_ok hp hec hb (by rw [hc.get .x22 (by decide), ha.get .x22, h.x22]) hPc)
    fun t ⟨ht, hft, ⟨r0, r1, r2⟩, e21, e22, e23⟩ => ?_
  have hfs : Frame (stR (th σ) :: pairR (sr σ) :: VG.Proof.Sha3.AArch64.Neon.X2.callR (sr σ + BitVec.ofNat 64 600) ::
      ⟨σ.sp - 48, 48⟩ :: outs σ b) s.mem t.mem :=
    ((hfa.mono (by simp)).trans (hfc.mono (by simp))).trans (hft.mono (by simp))
  have dis {o : Nat} (ho : o + 136 * b ≤ 2040) (h0 : o + 136 * b ≤ 136 * b ∨ 136 * b + 136 ≤ o)
      (h1 : o + 136 * b ≤ 680 + 136 * b ∨ 816 + 136 * b ≤ o) (h2 : o + 136 * b ≤ 1360 + 136 * b ∨ 1496 + 136 * b ≤ o) :
      ∀ r ∈ stR (th σ) :: pairR (sr σ) :: VG.Proof.Sha3.AArch64.Neon.X2.callR (sr σ + BitVec.ofNat 64 600) ::
          ⟨σ.sp - 48, 48⟩ :: outs σ b,
        (Region.mk (ou σ + BitVec.ofNat 64 o) (136 * b)).Disjoint r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    have hs := hp.os.sub_left (Offset.sub_base (ou σ) ho)
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs.sub_right (Offset.sub_base _ (by decide))
    · exact hs.sub_right (Region.sub_prefix (by decide))
    · exact hs.sub_right (Offset.sub_base _ (by decide))
    · exact hp.ko.sub_left (Offset.sub_base (ou σ) ho)
    all_goals exact Offset.disjoint _ (by omega) (by omega) (by omega)
  have osub : ∀ r ∈ outs σ b, Region.Sub r ⟨ou σ, 2040⟩ ∨ Region.Sub r ⟨sr σ, 736⟩ := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> exact .inl (Offset.sub_base _ (by omega))
  have oout {d n : Nat} (hd : d + n ≤ 776) : ∀ r ∈ outs σ b, (Region.mk (sr σ + BitVec.ofNat 64 d) n).Disjoint r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    have hs := hp.os.symm.sub_left (Offset.sub_base (sr σ) hd)
    rcases hr with rfl | rfl | rfl <;> exact hs.sub_right (Offset.sub_base _ (by omega))
  refine ⟨hec.low hp ht (by decide) (by decide) hft osub, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e21, hc.get .x21 (by decide), ha.get .x21, h.x21, Offset.add_add, Nat.mul_succ]
  · rw [e22, hc.get .x22 (by decide), ha.get .x22, h.x22, Offset.add_add, Nat.mul_succ]
  · rw [e23, hc.get .x23 (by decide), ha.get .x23, h.x23, show nb σ - b = (nb σ - (b + 1)) + 1 by omega, BitVec.ofNat_add]
    exact BitVec.add_sub_cancel _ _
  · refine VG.Proof.Sha3.AArch64.Hybrid.X3.pairAt_frame hPc hft fun r hr => ?_
    have := oout (d := 0) (n := 400) (by decide) r hr
    rwa [BitVec.add_zero] at this
  · rw [VG.Proof.Sha3.AArch64.Hybrid.X3.stateAt_frame hft (oout (by decide)), htc]
  · refine h.out0.snoc (by omega) hfs ?_ r0
    have := dis (o := 0) (by omega) (by omega) (by omega) (by omega)
    rwa [BitVec.add_zero] at this
  · exact h.out1.snoc (by omega) hfs (dis (by omega) (by omega) (by omega) (by omega)) (by rw [Offset.add_add]; exact r1)
  · refine h.out2.snoc (by omega) hfs (dis (by omega) (by omega) (by omega) (by omega)) ?_
    rw [htc] at r2; rw [Offset.add_add]; exact r2

/-! ## The whole function -/

theorem pro_ok (hp : Pre σ) : WP isa (.block pro) σ fun t => Env σ t ∧ t.gpr .x20 = sd σ ∧ t.gpr .x21 = mg σ ∧
    t.gpr .x22 = ou σ ∧ t.gpr .x23 = σ.gpr .x4 ∧ Keep [.x19, .x20, .x21, .x22, .x23] σ t := by
  unfold pro
  rw [WP.block_append_iff, List.map_eq_flatMap]
  refine WP.mono (wp_range_flatMap (M := isa) (fun k t => t.gpr = σ.gpr ∧ Keep [] σ t ∧
    Frame [⟨sr σ, 776⟩] σ.mem t.mem ∧ Words t.mem (sr σ + BitVec.ofNat 64 736) k fun i => σ.gpr (saved[i]!))
    (fun k t hk ⟨hg, ht, hf, hw⟩ => ?_) 5 (Nat.le_refl _) σ
    ⟨rfl, Keep.refl _ _, Frame.refl _ _, fun _ h => absurd h (Nat.not_lt_zero _)⟩) fun t ⟨hg, ht, hf, hw⟩ => ?_
  · refine wp_strx (a := sr σ + BitVec.ofNat 64 (736 + 8 * k)) ⟨by omega, by omega⟩ (by rw [hg])
      (by rw [ht.wr, hp.wr]
          exact ⟨⟨sr σ, 776⟩, by simp, Offset.contains_base _ (by change _ ≤ 776; omega) (by omega)⟩) fun u hu => wp_nil ?_
    refine ⟨hu.gpr.trans hg, (ht.trans hu.keep).mono (by simp), ?_, ?_⟩
    · rw [hu.mem]
      exact hf.writeW (List.mem_singleton_self _) _ (Offset.contains_base _ (by change _ ≤ 776; omega) (by omega))
    · rw [hu.mem, ← Offset.add_add]; exact hw.one (by omega) (by rw [hg])
  · refine wp_mov fun a ha e19 => wp_mov fun b hb e20 => wp_mov fun c hc e21 => wp_mov fun d' hd' e22 => wp_mov fun d hd e23 => wp_nil ?_
    have hk : Keep [.x19, .x20, .x21, .x22, .x23] σ d :=
      (((((ht.trans ha.keep).trans hb.keep).trans hc.keep).trans hd'.keep).trans hd.keep).mono (by simp)
    have hm : d.mem = t.mem := by rw [hd.mem, hd'.mem, hc.mem, hb.mem, ha.mem]
    refine ⟨⟨?_, fun r h1 h2 => hk.gpr r ?_, by rw [hm]; exact hw, by rw [hm]; exact hf.mono (by simp), hk.rd, hk.wr, hk.sp,
      hk.vcs⟩, ?_, ?_, ?_, ?_, hk⟩
    · rw [hd.get .x19, hd'.get .x19, hc.get .x19, hb.get .x19, e19, hg]
    · intro h; exact h2 ((by decide : ∀ r ∈ [Reg.x19, .x20, .x21, .x22, .x23], r ∈ saved) r h)
    · rw [hd.get .x20, hd'.get .x20, hc.get .x20, e20, ha.get .x0, hg]
    · rw [hd.get .x21, hd'.get .x21, e21, hb.get .x1, ha.get .x1, hg]
    · rw [hd.get .x22, e22, hc.get .x2, hb.get .x2, ha.get .x2, hg]
    · rw [e23, hd'.get .x4, hc.get .x4, hb.get .x4, ha.get .x4, hg]

theorem zero_ok (hp : Pre σ) (h : Env σ s) : WP isa (.block zero) s fun t => Keep [.x6] s t ∧
    Frame [⟨sr σ, 600⟩] s.mem t.mem ∧ Words t.mem (sr σ) 75 fun _ => 0 := by
  unfold zero
  rw [WP.block_append_iff, List.map_eq_flatMap]
  refine wp_movz fun a ha e6 => wp_nil ?_
  refine WP.mono (wp_range_flatMap (M := isa) (fun k t => t.gpr .x6 = 0 ∧ Keep [.x6] s t ∧
    Frame [⟨sr σ, 600⟩] s.mem t.mem ∧ Words t.mem (sr σ) k fun _ => 0)
    (fun k t hk ⟨h6, ht, hf, hw⟩ => ?_) 75 (Nat.le_refl _) a
    ⟨e6, ha.keep, by rw [ha.mem]; exact Frame.refl _ _, fun _ h => absurd h (Nat.not_lt_zero _)⟩) fun t ht => ht.2
  refine wp_strx (a := sr σ + BitVec.ofNat 64 (8 * k)) ⟨by omega, by omega⟩ (by rw [ht.get .x19, h.x19])
    (by rw [ht.wr, h.wr, hp.wr]
        exact ⟨⟨sr σ, 776⟩, by simp, Offset.contains_base _ (by change _ ≤ 776; omega) (by omega)⟩) fun u hu => wp_nil ?_
  refine ⟨by rw [hu.gpr, h6], (ht.trans hu.keep).mono (by simp), ?_, ?_⟩
  · rw [hu.mem]
    exact hf.writeW (List.mem_singleton_self _) _ (Offset.contains_base _ (by change _ ≤ 600; omega) (by omega))
  · rw [hu.mem]; exact hw.one (by omega) h6

theorem absorb_ok (hp : Pre σ) (h : Env σ s) (h20 : s.gpr .x20 = sd σ) (hz : Words s.mem (sr σ) 75 fun _ => 0) :
    WP isa (.block (Impl.MlDsa.AArch64.Optimized.ResidentMask.absorb 0)) s fun t =>
      Keep [.x2, .x3, .x4, .x6, .x7, .x8, .x9] s t ∧ Frame [pairR (sr σ)] s.mem t.mem ∧
      PairAt t.mem (sr σ) (ResidentMask.seedState σ.mem (sd σ)) (ResidentMask.seedState σ.mem (sd σ + 66)) := by
  have hb {o : Nat} (ho : o + 66 ≤ 132) : ResidentMask.seedState s.mem (sd σ + BitVec.ofNat 64 o) =
      ResidentMask.seedState σ.mem (sd σ + BitVec.ofNat 64 o) := by
    rw [ResidentMask.seedState_eq, ResidentMask.seedState_eq, Proof.MlKem.bytesAt_frame h.frame (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact hp.so.sub_left (Offset.sub_base _ ho)
      · exact hp.ss.sub_left (Offset.sub_base _ ho)
      · exact hp.ks.sub_left (Offset.sub_base _ ho)) (by decide)]
  have hb0 := hb (o := 0) (by decide)
  rw [BitVec.add_zero] at hb0
  have hin {t : State} (hk : t.rd = s.rd) {o n : Nat} (ho : o + n ≤ 132) :
      InRegions (t.rd ++ t.wr) (sd σ + BitVec.ofNat 64 o) n := by
    rw [hk, h.rd, hp.rd]
    exact ⟨⟨sd σ, 132⟩, by simp, Offset.contains_base _ ho (by omega)⟩
  have main : WP isa (.block (Impl.MlDsa.AArch64.Optimized.ResidentMask.absorb 0)) s fun t =>
      VG.Proof.Sha3.AArch64.Neon.RegKeep [.x2, .x3, .x4, .x6, .x7, .x8, .x9] s t ∧ Frame [pairR (sr σ)] s.mem t.mem ∧
      PairAt t.mem (sr σ) (ResidentMask.seedState σ.mem (sd σ)) (ResidentMask.seedState σ.mem (sd σ + 66)) := by
    unfold Impl.MlDsa.AArch64.Optimized.ResidentMask.absorb
    rw [WP.block_append_iff]
    refine wp_addImm (by decide) fun a ha e2 => wp_addImm (by decide) fun b hb' e3 => wp_addImm (by decide) fun c hc e4 => wp_nil ?_
    have hO : Only [.x2, .x3, .x4] s c := ((ha.trans hb').trans hc).mono (by simp)
    have g3 : b.gpr .x3 = sd σ := by rw [e3, ha.get .x20, h20]; exact BitVec.add_zero _
    refine WP.mono (ResidentMask.absorbBody_ok (p := sr σ) (a := sd σ) (b := sd σ + BitVec.ofNat 64 66)
      (by rw [hc.get .x2, hb'.get .x2, e2, h.x19]; exact BitVec.add_zero _) (by rw [hc.get .x3, g3]) (by rw [e4, g3])
      (fun j hj => hin hO.rd (o := 8 * j) (by omega))
      (fun j hj => by
        change InRegions _ (sd σ + BitVec.ofNat 64 66 + BitVec.ofNat 64 (8 * j)) 8
        rw [Offset.add_add]; exact hin hO.rd (by omega))
      (hin hO.rd (o := 64) (by decide)) (hin hO.rd (o := 65) (by decide))
      (by change InRegions _ (sd σ + BitVec.ofNat 64 66 + BitVec.ofNat 64 64) 1
          rw [Offset.add_add]; exact hin hO.rd (by decide))
      (by change InRegions _ (sd σ + BitVec.ofNat 64 66 + BitVec.ofNat 64 65) 1
          rw [Offset.add_add]; exact hin hO.rd (by decide))
      (fun j hj => by
        rw [hO.wr, h.wr, hp.wr]
        exact ⟨⟨sr σ, 776⟩, by simp, Offset.contains_base _ (by change _ ≤ 776; omega) (by omega)⟩)
      ((hp.ss.sub_left (Region.sub_prefix (by decide))).sub_right (Region.sub_prefix (by decide)))
      ((hp.ss.sub_left (Offset.sub_base _ (by decide))).sub_right (Region.sub_prefix (by decide)))
      (fun i hi => by
        rw [hO.mem]
        refine (read16 (x := 0) (y := 0) ?_ ?_).trans (by decide)
        · exact (congrArg (fun d => s.mem.readW (sr σ + BitVec.ofNat 64 d) 64) (by omega)).trans (hz (2 * i) (by omega))
        · unfold wordAddr
          rw [Offset.add_add]
          exact (congrArg (fun d => s.mem.readW (sr σ + BitVec.ofNat 64 d) 64) (by omega)).trans (hz (2 * i + 1) (by omega))))
      fun t ⟨ht, hf, hpr⟩ => ⟨((VG.Proof.Sha3.AArch64.Neon.RegKeep.only hO).trans ht).mono (by simp), by rw [← hO.mem]; exact hf, ?_⟩
    rw [hO.mem, hb0, hb (by decide)] at hpr
    exact hpr
  exact WP.mono (WP.preservedV main (hc := by lit_decide)) fun t ⟨⟨ht, hr⟩, hv⟩ => ⟨⟨ht.gpr, ht.rd, ht.wr, ht.sp, hv⟩, hr⟩

theorem start_ok (hp : Pre σ) : WP isa (.block start) σ (Inv σ 0) := by
  unfold start
  rw [List.append_assoc, WP.block_append_iff]
  refine WP.mono (pro_ok hp) fun a ⟨ha, a20, a21, a22, a23, _⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (zero_ok hp ha) fun b ⟨hb, hfb, hz⟩ => ?_
  have eb : Env σ b := ha.low hp hb (by decide) (by decide) hfb fun r hr => by
    rw [List.mem_singleton.mp hr]; exact .inr (Region.sub_prefix (by decide))
  refine WP.mono (absorb_ok hp eb (by rw [hb.get .x20, a20]) hz) fun t ⟨hk, hf, hPc⟩ => ?_
  refine ⟨eb.low hp hk (by decide) (by decide) hf fun r hr => by
      rw [List.mem_singleton.mp hr]; exact .inr (Region.sub_prefix (by decide)),
    ?_, ?_, ?_, hPc, ?_, fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _),
    fun _ h => absurd h (Nat.not_lt_zero _)⟩
  · rw [hk.get .x21, hb.get .x21, a21]; exact (BitVec.add_zero _).symm
  · rw [hk.get .x22, hb.get .x22, a22]; exact (BitVec.add_zero _).symm
  · rw [hk.get .x23, hb.get .x23, a23, Nat.sub_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · rw [VG.Proof.Sha3.AArch64.Hybrid.X3.stateAt_frame hf (by
      simp only [List.mem_singleton, forall_eq]; exact Offset.disjoint_base _ (by decide) (by decide))]
    refine state_ext fun i hi => ?_
    have e : Spec.Sha3.zero[i]! = 0 := by
      rw [Proof.Sha3.getElem!_eq _ hi]; exact Vector.getElem_replicate ..
    rw [Offset.add_add, show 400 + 8 * i = 8 * (50 + i) by omega]
    exact (hz (50 + i) (by omega)).trans e.symm

theorem loop_eval {b : Nat} (hp : Pre σ) (h : Inv σ b s) : isa.eval (.nonzero .x .x23) s = some (decide (nb σ - b ≠ 0)) := by
  have e : nb σ - b < 6 := by have := hp.n5; omega
  change some (s.gpr .x23 != 0) = _
  rw [h.x23]
  exact congrArg some ((by decide : ∀ n < 6, (BitVec.ofNat 64 n != 0) = decide (n ≠ 0)) _ e)

theorem loop_ok {sha3 : Impl.Sha3.AArch64.PairKernel} (hp : Pre σ) (h : Inv σ 0 s) : WP isa (.loop (step sha3) (.nonzero .x .x23)) s (Inv σ (nb σ)) := by
  refine WP.loop (M := isa) (fun m t => ∃ j, j < nb σ ∧ m = nb σ - j ∧ Inv σ j t) (fun m t ⟨j, hj, hm, hi⟩ => ?_) (nb σ) s
    ⟨0, hp.n1, rfl, h⟩
  subst hm
  refine WP.mono (step_ok hp hi hj) fun u hu => ?_
  rw [loop_eval hp hu]
  by_cases hl : j + 1 = nb σ
  · left; rw [hl] at hu ⊢; exact ⟨by rw [Nat.sub_self]; rfl, hu⟩
  · right; exact ⟨by simp; omega, nb σ - (j + 1), by omega, j + 1, by omega, rfl, hu⟩

/-- What the function leaves. -/
structure Result (σ t : State) : Prop where
  out0 : Resident.StreamOutput t.mem (ou σ) 8 (nb σ) (ResidentMask.seedState σ.mem (sd σ))
  out1 : Resident.StreamOutput t.mem (ou σ + BitVec.ofNat 64 680) 8 (nb σ) (ResidentMask.seedState σ.mem (sd σ + 66))
  out2 : Blocks t.mem (ou σ + BitVec.ofNat 64 1360) (nb σ) (Proof.Sha3.absorbN 136 (msg σ))
  third : stateAt t.mem (th σ) = Proof.Sha3.absorbN 136 (msg σ) (nb σ)

theorem epi_ok (hp : Pre σ) (h : Inv σ (nb σ) s) : WP isa (.block epi) s fun t => abiPreserved σ t ∧ Result σ t := by
  have hin {t : State} (hk : t.wr = s.wr) {i : Nat} (hi : i < 5) :
      InRegions (t.rd ++ t.wr) (sr σ + BitVec.ofNat 64 (736 + 8 * i)) 8 := by
    rw [hk, h.env.wr, hp.wr]
    exact ⟨⟨sr σ, 776⟩, by simp, Offset.contains_base _ (by change _ ≤ 776; omega) (by omega)⟩
  have sv {i : Nat} (hi : i < 5) : s.mem.readW (sr σ + BitVec.ofNat 64 (736 + 8 * i)) 64 = σ.gpr (saved[i]!) := by
    rw [← Offset.add_add]; exact h.env.saved i hi
  unfold epi
  change WP isa (.block [.ldr .x .x20 .x19 744, .ldr .x .x21 .x19 752, .ldr .x .x22 .x19 760, .ldr .x .x23 .x19 768,
    .ldr .x .x19 .x19 736]) s _
  refine wp_ldrx (a := sr σ + BitVec.ofNat 64 744) (by decide) (by rw [h.env.x19]) (hin rfl (i := 1) (by decide)) fun a ha e20 => ?_
  refine wp_ldrx (a := sr σ + BitVec.ofNat 64 752) (by decide) (by rw [ha.get .x19, h.env.x19])
    (hin ha.wr (i := 2) (by decide)) fun b hb e21 => ?_
  refine wp_ldrx (a := sr σ + BitVec.ofNat 64 760) (by decide) (by rw [hb.get .x19, ha.get .x19, h.env.x19])
    (hin (hb.wr.trans ha.wr) (i := 3) (by decide)) fun c hc e22 => ?_
  refine wp_ldrx (a := sr σ + BitVec.ofNat 64 768) (by decide) (by rw [hc.get .x19, hb.get .x19, ha.get .x19, h.env.x19])
    (hin (hc.wr.trans (hb.wr.trans ha.wr)) (i := 4) (by decide)) fun d hd e23 => ?_
  refine wp_ldrx (a := sr σ + BitVec.ofNat 64 736) (by decide)
    (by rw [hd.get .x19, hc.get .x19, hb.get .x19, ha.get .x19, h.env.x19])
    (hin (hd.wr.trans (hc.wr.trans (hb.wr.trans ha.wr))) (i := 0) (by decide)) fun t ht e19 => wp_nil ?_
  have hk : Keep [.x19, .x20, .x21, .x22, .x23] s t :=
    ((((ha.keep.trans hb.keep).trans hc.keep).trans hd.keep).trans ht.keep).mono (by simp)
  have hm : t.mem = s.mem := by rw [ht.mem, hd.mem, hc.mem, hb.mem, ha.mem]
  refine ⟨⟨fun r hr => ?_, hk.sp.trans h.env.sp, fun r hr => (hk.vcs r hr).trans (h.env.vcs r hr)⟩, ?_⟩
  · by_cases hs : r ∈ saved
    · simp only [saved, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl
      · rw [e19, hd.mem, hc.mem, hb.mem, ha.mem]; exact sv (i := 0) (by decide)
      · rw [ht.get .x20, hd.get .x20, hc.get .x20, hb.get .x20, e20]; exact sv (i := 1) (by decide)
      · rw [ht.get .x21, hd.get .x21, hc.get .x21, e21, ha.mem]; exact sv (i := 2) (by decide)
      · rw [ht.get .x22, hd.get .x22, e22, hb.mem, ha.mem]; exact sv (i := 3) (by decide)
      · rw [ht.get .x23, e23, hc.mem, hb.mem, ha.mem]; exact sv (i := 4) (by decide)
    · rw [hk.gpr r hs]; exact h.env.keep r hr hs
  · refine ⟨by rw [hm]; exact h.out0, by rw [hm]; exact h.out1, by rw [hm]; exact h.out2, ?_⟩
    rw [hm, h.third]

theorem main_ok {sha3 : Impl.Sha3.AArch64.PairKernel} (hp : Pre σ) : WP isa (main sha3) σ fun t => abiPreserved σ t ∧ Result σ t :=
  WP.seq (WP.mono (start_ok hp) fun _ ha => WP.seq (WP.mono (loop_ok hp ha) fun _ hb => epi_ok hp hb))

/-! ## Constant time -/

open VG.Proof.AesGcm.AArch64 (Eq2 TT rel_seq rel_taint ct_of)

/-- The pointers are public. -/
def Pub (σ τ : State) : Prop := sd σ = sd τ ∧ mg σ = mg τ ∧ ou σ = ou τ ∧ sr σ = sr τ ∧ σ.gpr .x4 = τ.gpr .x4 ∧ σ.sp = τ.sp

variable {τ t : State}

theorem step_relCT {sha3 : Impl.Sha3.AArch64.PairKernel} {b : Nat} (hp : Pre σ) (hq : Pre τ) (pub : Pub σ τ) (hn : b < nb σ) (hs : Inv σ b s) (ht : Inv τ b t) :
    RelCT isa (Eq2 s t) (step sha3) TT := by
  have hb : b < 5 := by have := hp.n5; omega
  obtain ⟨_, e1, e2, e3, _, e4⟩ := pub
  have hsp {u v : State} (hu : Env σ u) (hv : Env τ v) : u.sp = v.sp := hu.sp.trans (e4.trans hv.sp.symm)
  have h19 {u v : State} (hu : Env σ u) (hv : Env τ v) : u.gpr .x19 = v.gpr .x19 := hu.x19.trans (e3.trans hv.x19.symm)
  have h21 : s.gpr .x21 = t.gpr .x21 := by rw [hs.x21, ht.x21, e1]
  have h22 : s.gpr .x22 = t.gpr .x22 := by rw [hs.x22, ht.x22, e2]
  have check : ∃ h, (taint.check (Taint.ofRegs [.x19, .x21, .x22]) (.block serialize) h).isSome = true := ⟨_, by taint_decide⟩
  refine rel_seq (rel_taint [.x19, .x21] (hsp hs.env ht.env) (fun r hr => ?_) ⟨_, by taint_decide⟩)
    (absorbStep_ok hp hs hb) (absorbStep_ok hq ht hb) fun u v ⟨ku, _, eu, _, pu⟩ ⟨kv, _, ev, _, pv⟩ => ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact h19 hs.env ht.env
    · exact h21
  have ca := callAt hp eu
  have cb := callAt hq ev
  have cb' : Sha3.AArch64.Hybrid.X3.CallAt .x19 400 600 (sr σ) (th σ) (sr σ + BitVec.ofNat 64 600) v := by
    have h : th τ = th σ := congrArg (· + BitVec.ofNat 64 400) e3.symm
    rw [h, ← e3] at cb; exact cb
  rw [← e3] at pv
  refine rel_seq (Sha3.AArch64.Hybrid.X3.call_relCT ca cb' (by decide) (by decide) (by decide) (by decide) (hsp eu ev)
      ⟨_, by taint_decide⟩ ⟨_, by taint_decide⟩)
    (Sha3.AArch64.Hybrid.X3.call_keep ca (by decide) (by decide) (by decide) (by decide) (by decide) pu)
    (Sha3.AArch64.Hybrid.X3.call_keep cb' (by decide) (by decide) (by decide) (by decide) (by decide) pv)
    fun x y hx hy => rel_taint [.x19, .x21, .x22] (hx.1.sp.trans ((hsp eu ev).trans hy.1.sp.symm)) (fun r hr => ?_)
      check
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · rw [hx.1.get .x19 (by decide), hy.1.get .x19 (by decide)]; exact h19 eu ev
  · rw [hx.1.get .x21 (by decide), hy.1.get .x21 (by decide), ku.get .x21, kv.get .x21, h21]
  · rw [hx.1.get .x22 (by decide), hy.1.get .x22 (by decide), ku.get .x22, kv.get .x22, h22]

theorem loop_relCT {sha3 : Impl.Sha3.AArch64.PairKernel} (hp : Pre σ) (hq : Pre τ) (pub : Pub σ τ) (hs : Inv σ 0 s) (ht : Inv τ 0 t) :
    RelCT isa (Eq2 s t) (.loop (step sha3) (.nonzero .x .x23)) TT := by
  have en : nb σ = nb τ := congrArg BitVec.toNat pub.2.2.2.2.1
  refine (RelCT.loop (M := isa) (Q := TT) (fun m s t => ∃ j, j < nb σ ∧ m = nb σ - j ∧ Inv σ j s ∧ Inv τ j t) (fun m => ?_) (nb σ)).mono
    (fun _ _ h => ⟨0, hp.n1, rfl, by rw [h.1]; exact hs, by rw [h.2]; exact ht⟩) (fun _ _ _ => trivial)
  rintro s t tr ur s' t' ⟨j, hj, hm, hs, ht⟩ es et
  have hl := (step_relCT hp hq pub hj hs ht _ _ _ _ _ _ ⟨rfl, rfl⟩ es et).1
  obtain ⟨_, u, eu, hu⟩ := step_ok hp hs hj
  obtain ⟨_, v, ev, hv⟩ := step_ok hq ht (en ▸ hj)
  obtain ⟨_, rfl⟩ := Exec.det es eu
  obtain ⟨_, rfl⟩ := Exec.det et ev
  refine ⟨hl, (loop_eval hp hu).trans (en ▸ (loop_eval hq hv).symm), fun _ => trivial, fun he => ?_⟩
  have hne : j + 1 < nb σ := by
    rw [loop_eval hp hu] at he
    by_contra hc
    rw [show nb σ - (j + 1) = 0 by omega] at he
    exact absurd he (by decide)
  exact ⟨nb σ - (j + 1), by omega, j + 1, hne, rfl, hu, hv⟩

theorem main_ct {sha3 : Impl.Sha3.AArch64.PairKernel} : ConstantTime isa Pre Pub (main sha3) := ct_of fun σ τ hp hq pub => by
  refine rel_seq (rel_taint [.x0, .x1, .x2, .x3, .x4] pub.2.2.2.2.2 (fun r hr => ?_) ⟨_, by taint_decide⟩)
    (start_ok hp) (start_ok hq) fun a b ha hb => ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    exacts [pub.1, pub.2.1, pub.2.2.1, pub.2.2.2.1, pub.2.2.2.2.1]
  refine rel_seq (loop_relCT hp hq pub ha hb) (loop_ok hp ha) (loop_ok hq hb) fun c d hc hd => ?_
  refine rel_taint [.x19] (hc.env.sp.trans (pub.2.2.2.2.2.trans hd.env.sp.symm)) (fun r hr => ?_) ⟨_, by taint_decide⟩
  rw [List.mem_singleton.mp hr, hc.env.x19, hd.env.x19, pub.2.2.2.1]

/-! ## As a callee -/

/-- With the frame record. -/
theorem PreN.less {n N : Nat} (hn : n ≤ N) (h : PreN N σ) : PreN n σ :=
  have hs : Region.Sub (below σ.sp n) (below σ.sp N) := below_sub hn (Nat.lt_of_le_of_lt h.room σ.sp.isLt)
  ⟨h.rd, h.wr, h.so, h.ss, h.mo, h.ms, h.os, h.n1, h.n5, Nat.le_trans hn h.room, h.ks.sub_right hs, h.km.sub_right hs,
    h.ko.sub_right hs, h.kr.sub_right hs⟩

open VG.Proof.Sha3.AArch64 (linkState link_wp link_ct noDit_link depth_link)

theorem PreN.link {N : Nat} (h : PreN (N + 16) σ) (fr : Impl.Frame.AArch64.Frames) : PreN N (linkState fr σ) := by
  cases fr
  · have hs : Region.Sub (below (σ.sp - BitVec.ofNat 64 16) N) (below σ.sp (N + 16)) := by
      exact below_below σ.sp 16 N
    exact ⟨h.rd, h.wr, h.so, h.ss, h.mo, h.ms, h.os, h.n1, h.n5, by
        show N ≤ (σ.sp - BitVec.ofNat 64 16).toNat
        have := h.room; rw [toNat_sub_ofNat' (by omega_using [this])]; omega_using [this],
      h.ks.sub_right hs, h.km.sub_right hs, h.ko.sub_right hs, h.kr.sub_right hs⟩
  · exact h.less (Nat.le_add_right _ _)

theorem PreN.record {N : Nat} (h : PreN (N + 16) σ) :
    16 ≤ σ.sp.toNat ∧ ∀ r ∈ σ.rd ++ σ.wr, (record σ).Disjoint r := by
  have h' := h.less (Nat.le_add_left 16 N)
  refine ⟨h'.room, fun r hr => ?_⟩
  rw [h.rd, h.wr] at hr
  simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  exacts [h'.ks.symm, h'.km.symm, h'.ko.symm, h'.kr.symm]

/-- The outputs are apart from the frame record. -/
theorem Result.keep {t : State} {m : Mem} {r : Region} (h : Result σ t) (h5 : nb σ ≤ 5) (hf : Frame [r] t.mem m)
    (ho : (Region.mk (ou σ) 2040).Disjoint r) (hs : (Region.mk (sr σ) 776).Disjoint r) : Result σ (t.withMem m) := by
  have k {o i : Nat} {A : Spec.Sha3.State} (hi : i < nb σ) (hk : o ≤ 1360)
      (hb : Resident.RateBlock t.mem (ou σ + BitVec.ofNat 64 o + BitVec.ofNat 64 (136 * i)) 8 A) :
      Resident.RateBlock m (ou σ + BitVec.ofNat 64 o + BitVec.ofNat 64 (136 * i)) 8 A :=
    hb.keep (by decide) hf fun q hq => by
      rw [List.mem_singleton.mp hq, Offset.add_add]
      exact ho.sub_left (Offset.sub_base _ (by omega_using [hi, h5, hk]))
  have k0 {i : Nat} {A : Spec.Sha3.State} (hi : i < nb σ) (hb : Resident.RateBlock t.mem (ou σ + BitVec.ofNat 64 (136 * i)) 8 A) :
      Resident.RateBlock m (ou σ + BitVec.ofNat 64 (136 * i)) 8 A := by
    have := k (o := 0) hi (by decide) (by rwa [BitVec.add_zero])
    rwa [BitVec.add_zero] at this
  exact ⟨fun i hi => k0 hi (h.out0 i hi), fun i hi => k hi (by decide) (h.out1 i hi), fun i hi => k hi (by decide) (h.out2 i hi),
    (Proof.Sha3.stateAt_congr fun _ hi => hf.bytes (R := ⟨th σ, 200⟩) (fun q hq => by
      rw [List.mem_singleton.mp hq]; exact hs.sub_left (Offset.sub_base _ (by decide)))
      (by show 200 ≤ 2 ^ 64; decide) hi).trans h.third⟩

theorem linked_eq (fr : Impl.Frame.AArch64.Frames) (σ : State) {t : State} (h : Result (linkState fr σ) t) : Result σ t := by
  have e (r : Reg) (hr : r ≠ .x29) := VG.Proof.Sha3.AArch64.linkState_gpr fr σ hr
  obtain ⟨h0, h1, h2, h3⟩ := h
  simp only [ou, sr, sd, nb, th, msg, mg, e _ (by decide : Reg.x0 ≠ .x29), e _ (by decide : Reg.x1 ≠ .x29),
    e _ (by decide : Reg.x2 ≠ .x29), e _ (by decide : Reg.x3 ≠ .x29), e _ (by decide : Reg.x4 ≠ .x29),
    VG.Proof.Sha3.AArch64.linkState_mem] at h0 h1 h2 h3
  exact ⟨h0, h1, h2, h3⟩

/-- Its contract: the first two states' outputs, the third's, and the third state. -/
def K : Contract isa where
  pre := PreN 64
  post := Result
  pub := Pub

theorem code_ok {sha3 : Bool} {fr : Impl.Frame.AArch64.Frames} (hp : PreN 64 σ) : WP isa (code sha3 fr) σ fun t => abiPreserved σ t ∧ Result σ t := by
  have hr := hp.record
  have h' := hp.less (n := 16) (by decide)
  refine WP.mono (link_wp (R := fun m => Result σ (σ.withMem m)) hr.1 hr.2
    ((main_ok (hp.link fr)).mono fun u ⟨ha, hu⟩ => ⟨ha, fun m hm => ?_⟩)) fun t ⟨ha, hu⟩ => ⟨ha, hu.1, hu.2, hu.3, hu.4⟩
  have := (linked_eq fr σ hu).keep hp.n5 hm h'.ko h'.kr
  exact ⟨this.1, this.2, this.3, this.4⟩

theorem code_ct {sha3 : Bool} {fr : Impl.Frame.AArch64.Frames} : ConstantTime isa (PreN 64) Pub (code sha3 fr) :=
  RelCT.constantTime (Q := fun _ _ => True) (link_ct (R := fun _ _ => True) (fun _ _ h => h.2.2.2.2.2.2.2)
    (fun a b ⟨pa, pb, _⟩ s hs => by
      have hp : PreN 64 s := by rcases hs with rfl | rfl <;> with_reducible assumption
      exact ⟨hp.record.1, hp.record.2, (main_ok (hp.link fr)).mono fun _ _ => trivial⟩)
    (RelCT.mono (P := fun x y => Pre x ∧ Pre y ∧ Pub x y) (Q := fun _ _ => True)
      (fun _ _ _ _ _ _ h es et => ⟨main_ct _ _ _ _ _ _ h.1 h.2.1 h.2.2 es et, trivial⟩) (fun _ _ ⟨a, b, ⟨pa, pb, q⟩, ea, eb⟩ => by
      subst ea eb
      refine ⟨pa.link fr, pb.link fr, ?_⟩
      cases fr
      · exact ⟨q.1, q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2.1, congrArg (· - BitVec.ofNat 64 16) q.2.2.2.2.2⟩
      · exact q) fun _ _ _ => trivial))

theorem code_depth (sha3 : Bool) (fr : Impl.Frame.AArch64.Frames) : (code sha3 fr).aarch64Depth ≤ 4 := by
  have h : (main (.of sha3 fr)).aarch64Depth ≤ 3 := by cases sha3 <;> cases fr <;> lit_decide
  rw [code, depth_link]; split <;> omega_using [h]

theorem callee (S : Nat) (hstk : 64 ≤ S) (sha3 : Bool) (fr : Impl.Frame.AArch64.Frames) : CalleeOk S (code sha3 fr) K :=
  CalleeOk.of_ct (fun _ h => by obtain ⟨t, s', he, ha, hr⟩ := code_ok h; exact ⟨t, s', he, ha, hr⟩) code_ct
    ((noDit_link fr _).trans (by cases sha3 <;> cases fr <;> lit_decide))
    (fun _ _ h => ⟨h.rd, h.wr, h.so, h.ss, h.mo, h.ms, h.os, h.n1, h.n5, h.room, h.ks, h.km, h.ko, h.kr⟩)
    (by have := code_depth sha3 fr; omega)

/-! ## A seed and blocks of zeros -/

/-- The message of the third state when it expands a mask. -/
abbrev seedMessage (Bs : List Byte) : List Byte := Spec.Sha3.pad 136 Spec.Sha3.shakeSuffix Bs ++ List.replicate 544 0

theorem pad_length {Bs : List Byte} (h : Bs.length=66) : (Spec.Sha3.pad 136 Spec.Sha3.shakeSuffix Bs).length=136 := by
  simp [Spec.Sha3.pad,Spec.Sha3.padding,h]

theorem zero_block {Bs : List Byte} (h : Bs.length=66) {b : Nat} (hb : b+1<5) :
    Spec.Sha3.block 136 (seedMessage Bs) (b+1)=List.replicate 136 0 := by
  have hl := pad_length h
  rw [Spec.Sha3.block,seedMessage,List.drop_append,List.drop_of_length_le (by omega_using [hl]),List.nil_append,hl,
    List.drop_replicate,List.take_replicate,Nat.min_eq_left (by omega_using [hb])]

theorem permuted_one (A : Spec.Sha3.State) : Resident.permuted A (0+1)=keccakF A := rfl

/-- Absorbing a seed, then zeros, gives the states SHAKE256 squeezes. -/
theorem absorb_seed {Bs : List Byte} (h : Bs.length=66) : ∀{b : Nat},b<5 →
    VG.Proof.Sha3.absorbN 136 (seedMessage Bs) (b+1)=Resident.permuted (ResidentSeed66.A0 Bs) (b+1)
  | 0,_ => by
    have hl := pad_length h
    have e := ResidentSeed66.padded_A0 h
    unfold VG.Proof.MlKem.padded at e
    rw [VG.Proof.Sha3.absorb_eq,hl] at e
    rw [VG.Proof.Sha3.absorbN_append _ (by omega_using [hl]),permuted_one]
    exact e
  | b+1,hb => by
    rw [VG.Proof.Sha3.absorbN_succ,zero_block h hb,absorb_seed h (by omega_using [hb])]
    exact congrArg keccakF (by simpa only [List.nil_append,VG.Proof.Sha3.xorBytes_nil] using
      VG.Proof.Sha3.xorBytes_append_replicate (Resident.permuted (ResidentSeed66.A0 Bs) (b+1)) [] 136)

/-! ## Zeros in memory -/

def Zeros (m : Mem) (a : Addr) (n : Nat) : Prop := ∀i<n,m (a+BitVec.ofNat 64 i)=0

theorem Zeros.write {m : Mem} {a : Addr} {n k : Nat} (h : Zeros m a n) (hk : n+k≤2^64) :
    Zeros (m.write (a+BitVec.ofNat 64 n) k 0) a (n+k) := by
  intro i hi
  simp only [Mem.write]
  split
  · exact BitVec.extractLsb'_zero ..
  · rename_i hn
    refine h i (Classical.byContradiction fun hc => hn ?_)
    rw [show i=n+(i-n) by omega_using [hc],BitVec.ofNat_add,← BitVec.add_assoc,Mem.sub_ofNat_toNat _ (by omega_using [hi, hk])]
    omega_using [hi, hc]

theorem Zeros.bytes {m : Mem} {a : Addr} {n : Nat} (h : Zeros m a n) {d k : Nat} (hd : d+k≤n) :
    bytesAt m (a+BitVec.ofNat 64 d) k=List.replicate k 0 := by
  refine List.eq_replicate_iff.mpr ⟨VG.Proof.Sha3.bytesAt_length _ _ _,fun x hx => ?_⟩
  simp only [bytesAt,List.mem_map,List.mem_range] at hx
  obtain ⟨i,hi,rfl⟩ := hx
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact h _ (by omega_using [hd, hi])

theorem seedMessage_eq {Bs : List Byte} (h : Bs.length=66) :
    ((Bs++List.replicate 614 0).set 66 0x1f).set 135 0x80=seedMessage Bs := by
  have e : ((List.replicate 614 (0 : Byte)).set 0 0x1f).set 69 0x80=
      Spec.Sha3.padding 136 Spec.Sha3.shakeSuffix 66++List.replicate 544 0 := by decide +kernel
  rw [List.set_append_right _ _ (by omega_using [h]),List.set_append_right _ _ (by omega_using [h]),h,e,← List.append_assoc]
  rw [seedMessage,Spec.Sha3.pad,h]

/-- The bytes SHAKE256 gives of `Bs`, from the states of the padded seed and zeros. -/
theorem third_bytes {m : Mem} {a : Addr} {Bs : List Byte} {n b : Nat} (hb : (n+136-1)/136=b) (h5 : b≤5) (h : Bs.length=66)
    (hm : Blocks m a b (VG.Proof.Sha3.absorbN 136 (seedMessage Bs))) : bytesAt m a n=Spec.MlDsa.H Bs n :=
  ResidentMask.stream_bytes hb h fun i hi => by
    have := hm i hi
    rw [absorb_seed h (Nat.lt_of_lt_of_le hi h5)] at this
    exact this

section
open VG.Impl.MlDsa.AArch64.Call (Ptr sc)
open VG.Proof.MlKem.AArch64 (Keep wp_movz wp_strx wp_strb wp_nil wp_strq wp_vop)

theorem pa_sc (s : State) (a b : Nat) : pa s (sc a) + BitVec.ofNat 64 b = pa s (sc (a + b)) := by
  rw [pa, pa, BitVec.add_assoc, ← BitVec.ofNat_add]

variable {S : Nat} {rbs wbs : List (Reg × Nat)} {s : State} (L : Lay S rbs wbs s) {o : Nat} (ho : o%16=0 ∧ o≤3000)
  (hc : inB wbs (sc o) 680=true)
include L ho hc

theorem zeroMessage_ok : WP isa (.block (zeroMessage o)) s fun t =>
      PPostB S s t [(sc o,680)] ∧ Zeros t.mem (pa s (sc o)) 680 ∧ Keep [.x9] s t := by
  have hw := L.inW hc
  have hin {d k : Nat} (hd : d+k≤680) : InRegions s.wr (pa s (sc o)+BitVec.ofNat 64 d) k :=
    inRegions_sub hw hd (by omega_using [hd])
  have hf {m m' : Mem} {d k : Nat} {v : BitVec (8*k)} (hd : d+k≤680) (hf : Frame [⟨pa s (sc o),680⟩] m m') :
      Frame [⟨pa s (sc o),680⟩] m (m'.write (pa s (sc o)+BitVec.ofNat 64 d) k v) :=
    hf.write (List.mem_singleton_self _) _ (Offset.contains_base _ hd (by omega_using [hd]))
  unfold zeroMessage
  rw [WP.block_append_iff,List.map_eq_flatMap]
  refine wp_vop (d:=.v0) (x:=0) rfl fun a ha => ?_
  refine WP.mono (wp_range_flatMap (M:=isa) (fun k t => t.v .v0=0 ∧ Keep [] s t ∧
    Frame [⟨pa s (sc o),680⟩] s.mem t.mem ∧ Zeros t.mem (pa s (sc o)) (16*k))
    (fun k t hk ⟨hv,ht,hm,hz⟩ => ?_) 42 (Nat.le_refl _) a
    ⟨ha.v,ha.keep,by rw [ha.mem]; exact Frame.refl _ _,fun _ h => absurd h (Nat.not_lt_zero _)⟩) fun t ⟨_,ht,hm,hz⟩ => ?_
  · refine wp_strq (a:=pa s (sc o)+BitVec.ofNat 64 (16*k)) ⟨by omega_using [ho],by omega_using [ho,hk]⟩
      (by rw [ht.gpr .x26 (by simp),pa_sc]) (by rw [ht.wr]; exact hin (by omega_using [hk])) fun u hu => wp_nil ?_
    refine ⟨by rw [hu.v,hv],(ht.trans hu.keep).mono (by simp),?_,?_⟩
    · rw [hu.mem]; exact hf (by omega_using [hk]) hm
    · rw [hu.mem,hv,Nat.mul_succ]; exact hz.write (by omega_using [hk])
  · refine wp_movz fun b hb e9 => wp_strx (a:=pa s (sc o)+BitVec.ofNat 64 672) ⟨by omega_using [ho],by omega_using [ho]⟩
      (by rw [hb.get .x26,ht.gpr .x26 (by simp),pa_sc]) (by rw [hb.wr,ht.wr]; exact hin (by decide)) fun u hu => wp_nil ?_
    have k := ((ht.trans hb.keep).trans hu.keep).mono (rs':=[.x9]) (by simp)
    refine ⟨postB_of_keep k (by decide) ?_,?_,k⟩
    · rw [hu.mem,hb.mem]; exact hf (k:=8) (by decide) hm
    · rw [hu.mem,hb.mem,e9]; exact hz.write (k:=8) (by decide)

theorem padSeed_ok : WP isa (.block (padSeed o)) s fun u => PPostB S s u [(sc o,680)] ∧
      u.mem=(s.mem.writeW (pa s (sc o)+BitVec.ofNat 64 66) (0x1f : Byte)).writeW
        (pa s (sc o)+BitVec.ofNat 64 135) (0x80 : Byte) ∧ Keep [.x9] s u := by
  have hin {d : Nat} (hd : d+1≤680) : InRegions s.wr (pa s (sc o)+BitVec.ofNat 64 d) 1 :=
    inRegions_sub (L.inW hc) hd (by omega_using [hd])
  have hf {m m' : Mem} {d : Nat} {v : Byte} (hd : d+1≤680) (hf : Frame [⟨pa s (sc o),680⟩] m m') :
      Frame [⟨pa s (sc o),680⟩] m (m'.writeW (pa s (sc o)+BitVec.ofNat 64 d) v) :=
    hf.writeW (List.mem_singleton_self _) _ (Offset.contains_base _ hd (by omega_using [hd]))
  unfold padSeed
  refine wp_movz fun c hc e => wp_strb (a:=pa s (sc o)+BitVec.ofNat 64 66) (by omega_using [ho])
    (by rw [hc.get .x26,pa_sc]) (by rw [hc.wr]; exact hin (by decide)) fun d hd => ?_
  refine wp_movz fun c' hc' e' => wp_strb (a:=pa s (sc o)+BitVec.ofNat 64 135) (by omega_using [ho])
    (by rw [hc'.get .x26,hd.gpr,hc.get .x26,pa_sc]) (by rw [hc'.wr,hd.wr,hc.wr]; exact hin (by decide)) fun u hu => wp_nil ?_
  have hm : u.mem=(s.mem.writeW (pa s (sc o)+BitVec.ofNat 64 66) (0x1f : Byte)).writeW
      (pa s (sc o)+BitVec.ofNat 64 135) (0x80 : Byte) := by
    rw [hu.mem,e',hc'.mem,hd.mem,e,hc.mem]; rfl
  have k := (((hc.keep.trans hd.keep).trans hc'.keep).trans hu.keep).mono (rs':=[.x9]) (by simp)
  refine ⟨postB_of_keep k (by decide) ?_,hm,k⟩
  rw [hm]; exact hf (by decide) (hf (by decide) (Frame.refl _ _))
end

/-! ## Calls, with everything at offsets from `x26` -/

section
open VG.Impl.MlDsa.AArch64.Call (Ptr Arg sc)

/-- The seeds at `a`, the message at `b`, the output at `o` and the working space at `w`. -/
def callChk (rbs wbs : List (Reg × Nat)) (a b o w : Nat) : Bool :=
  inB (rbs++wbs) (sc a) 132 && inB (rbs++wbs) (sc b) 680 && inB wbs (sc o) 2040 && inB wbs (sc w) 776 &&
  sepB rbs wbs (sc a) 132 (sc o) 2040 && sepB rbs wbs (sc a) 132 (sc w) 776 &&
  sepB rbs wbs (sc b) 680 (sc o) 2040 && sepB rbs wbs (sc b) 680 (sc w) 776 &&
  sepB rbs wbs (sc o) 2040 (sc w) 776

abbrev callArgs (a b o w n : Nat) : List (Reg × Arg) :=
  [(.x0,.ptr (sc a)),(.x1,.ptr (sc b)),(.x2,.ptr (sc o)),(.x3,.ptr (sc w)),(.x4,.imm n)]

abbrev callReads (s : State) (a b : Nat) : List Region := [⟨pa s (sc a),132⟩,⟨pa s (sc b),680⟩]
abbrev callOuts (s : State) (o w : Nat) : List Region := [⟨pa s (sc o),2040⟩,⟨pa s (sc w),776⟩]

variable {a b o w n : Nat}

theorem callArgs_ok : ∀x∈callArgs a b o w n,x.2.Ok ∧ x.1∈argRegs := by
  have h (o : Nat) : (Arg.ptr (sc o)).Ok := by show Reg.x26∉argRegs; decide
  simp only [callArgs,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  exact ⟨⟨h _,by decide⟩,⟨h _,by decide⟩,⟨h _,by decide⟩,⟨h _,by decide⟩,trivial,by decide⟩

/-- The arguments' values, and the memory. -/
structure CallIn (s σ : State) (a b o w n : Nat) : Prop where
  sd : sd σ=pa s (sc a)
  mg : mg σ=pa s (sc b)
  ou : ou σ=pa s (sc o)
  sr : sr σ=pa s (sc w)
  nb : nb σ=n
  sp : σ.sp=s.sp
  mem : σ.mem=s.mem

variable {S : Nat} {rbs wbs : List (Reg × Nat)} {s s1 : State}

theorem callIn (hn : n≤5) (h : Args (callArgs a b o w n) s s1) (rd wr : List Region) :
    CallIn s (s1.callEntry.withRegions rd wr) a b o w n :=
  ⟨h.1.1 (.x0,.ptr (sc a)) (by simp),h.1.1 (.x1,.ptr (sc b)) (by simp),h.1.1 (.x2,.ptr (sc o)) (by simp),
    h.1.1 (.x3,.ptr (sc w)) (by simp),
    (congrArg BitVec.toNat (h.1.1 (.x4,.imm n) (by simp))).trans (Nat.mod_eq_of_lt (by omega_using [hn] : n<2^64)),
    show s1.sp=s.sp from Args.sp h,show s1.mem=s.mem from Args.mem h⟩

variable (L : Lay S rbs wbs s) (hc : callChk rbs wbs a b o w=true) (h1n : 1≤n) (hn : n≤5)
include L hc

theorem call_pre (hstk : 64 ≤ S) (h1n : 1≤n) (hn : n≤5) (h : Args (callArgs a b o w n) s s1) :
    PreN 64 (s1.callEntry.withRegions (callReads s a b) (callOuts s o w)) := by
  simp only [callChk,Bool.and_eq_true,and_assoc] at hc
  obtain ⟨i1,i2,_,_,d1,d2,d3,d4,d5⟩ := hc
  have I := callIn hn h (callReads s a b) (callOuts s o w)
  have sub : Region.Sub (below s.sp 64) (below s.sp S) := below_sub hstk L.s64
  have stk {p : Ptr} {l : Nat} (hi : inB (rbs ++ wbs) p l = true) :
      (Region.mk (pa s p) l).Disjoint (below s.sp 64) := ((L.stkD hi).sub_left sub).symm
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [I.sd,I.mg]; rfl
  · rw [I.ou,I.sr]; rfl
  · rw [I.sd,I.ou]; exact L.disj d1
  · rw [I.sd,I.sr]; exact L.disj d2
  · rw [I.mg,I.ou]; exact L.disj d3
  · rw [I.mg,I.sr]; exact L.disj d4
  · rw [I.ou,I.sr]; exact L.disj d5
  · rw [I.nb]; exact h1n
  · rw [I.nb]; exact hn
  · rw [I.sp]; have := L.spS; omega
  · rw [I.sd,I.sp]; exact stk i1
  · rw [I.mg,I.sp]; exact stk i2
  · rw [I.ou,I.sp]; exact stk (sepB_spec d1).2.1
  · rw [I.sr,I.sp]; exact stk (sepB_spec d2).2.1

theorem call_cov : Covers (callReads s a b++callOuts s o w) (s.rd++s.wr) ∧ Covers (callOuts s o w) s.wr := by
  simp only [callChk,Bool.and_eq_true,and_assoc] at hc
  obtain ⟨i1,i2,w1,w2,_⟩ := hc
  have hW : Covers (callOuts s o w) s.wr := Covers.cons (L.cW w1) (L.cW w2)
  exact ⟨Covers.append_left (Covers.cons (L.cR i1) (L.cR i2)) (Covers.right hW),hW⟩

/-- What the streams of the two seeds and of the message give. -/
theorem call_ok (sha3 : Bool) (fr : Impl.Frame.AArch64.Frames) (hstk : 64 ≤ S) (h1n : 1≤n) (hn : n≤5) :
    WP isa (Impl.MlDsa.AArch64.Call.callAt (name sha3) (code sha3 fr) (callArgs a b o w n)) s fun u =>
      PPostB S s u [(sc o,2040),(sc w,776)] ∧
      (∀j<2,Resident.StreamOutput u.mem (pa u (sc (o+680*j))) 8 n (ResidentSeed66.A0 (bytesAt s.mem (pa s (sc (a+66*j))) 66))) ∧
      Blocks u.mem (pa u (sc (o+1360))) n (VG.Proof.Sha3.absorbN 136 (bytesAt s.mem (pa s (sc b)) 680)) ∧
      stateAt u.mem (pa u (sc (w+400)))=VG.Proof.Sha3.absorbN 136 (bytesAt s.mem (pa s (sc b)) 680) n ∧
      u.gpr .x24=s.gpr .x24 := by
  have cv := call_cov L hc
  refine WP.mono (callAt_ok L.s64 (callee S hstk sha3 fr) callArgs_ok (by simp [callArgs])
    (fun s1 h1 => call_pre L hc hstk h1n hn h1) cv.1 cv.2) fun u ⟨hP,s1,h1,hq⟩ => ?_
  have hu : PPostB S s u [(sc o,2040),(sc w,776)] := hP.b
  have I := callIn hn h1 (callReads s a b) (callOuts s o w)
  obtain ⟨o0,o1,o2,o3⟩ := hq
  rw [I.nb,I.ou,I.sd,I.mem,ResidentMask.seedState_eq] at o0
  rw [I.nb,I.ou,I.sd,I.mem,ResidentMask.seedState_eq] at o1
  rw [I.nb,I.ou,msg,I.mg,I.mem] at o2
  rw [I.nb,th,I.sr,msg,I.mg,I.mem] at o3
  have k (o : Nat) : pa u (sc o)=pa s (sc o) := hu.pa (by simp [keptRegs])
  refine ⟨hu,fun j hj => ?_,?_,?_,hP.cs .x24 (by decide) (by decide)⟩
  · rw [k,← pa_sc,← pa_sc]
    rcases (by omega_using [hj] : j=0∨j=1) with rfl|rfl
    · rw [BitVec.add_zero,BitVec.add_zero]; exact o0
    · exact o1
  · rw [k,← pa_sc]; exact o2
  · rw [k,← pa_sc]; exact o3

omit L in
theorem call_tr (sha3 : Bool) (fr : Impl.Frame.AArch64.Frames) (hstk : 64 ≤ S) (h1n : 1≤n) (hn : n≤5) {Q : State → State → Prop}
    (hQ : ∀x y,Q x y → Lay S rbs wbs x ∧ Lay S rbs wbs y ∧ x.gpr .x26=y.gpr .x26 ∧ x.sp=y.sp) :
    RelCT isa Q (Impl.MlDsa.AArch64.Call.callAt (name sha3) (code sha3 fr) (callArgs a b o w n)) fun _ _ => True := by
  refine callAt_tr (callee S hstk sha3 fr) callArgs_ok (by simp [callArgs]) fun x y x1 y1 q h1 h2 => ?_
  obtain ⟨Lx,Ly,e28,esp⟩ := hQ x y q
  have k (o : Nat) : pa x (sc o)=pa y (sc o) := congrArg (·+_) e28
  have er : callReads x a b=callReads y a b := by simp only [callReads,k]
  have ew : callOuts x o w=callOuts y o w := by simp only [callOuts,k]
  refine ⟨callReads x a b,callOuts x o w,call_pre Lx hc hstk h1n hn h1,by rw [er,ew]; exact call_pre Ly hc hstk h1n hn h2,?_,
    (call_cov Lx hc).1,(call_cov Lx hc).2,by rw [er,ew]; exact (call_cov Ly hc).1,by rw [ew]; exact (call_cov Ly hc).2⟩
  exact ⟨(Args.r0 h1).trans ((k _).trans (Args.r0 h2).symm),(Args.r1 h1).trans ((k _).trans (Args.r1 h2).symm),
    (Args.r2 h1).trans ((k _).trans (Args.r2 h2).symm),(Args.r3 h1).trans ((k _).trans (Args.r3 h2).symm),
    (Args.r4 h1).trans (Args.r4 h2).symm,(Args.sp h1).trans (esp.trans (Args.sp h2).symm)⟩

end

end VG.Proof.MlDsa.AArch64.Optimized.MaskThree
