module

public import VerifiedGarbage.Proof.Bignum.PPC64LE.Run
public meta import VerifiedGarbage.Proof.Bignum.PPC64LE.Run
public import VerifiedGarbage.Proof.Bignum.PPC64LE.MontFios
public meta import VerifiedGarbage.Proof.Bignum.PPC64LE.MontFios
public import VerifiedGarbage.Impl.Bignum.PPC64LE.MontMul
import VerifiedGarbage.Proof.Framework.PPC64LE.Carry
import VerifiedGarbage.Proof.Framework.PPC64LE.CallOf
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Bignum.PPC64LE.MontFinish
public import VerifiedGarbage.Proof.Mont.Words
public import VerifiedGarbage.Proof.Mont.Words32
import VerifiedGarbage.Proof.Framework.Omega
public import VerifiedGarbage.Proof.Framework.PowLit

/-!
# Montgomery multiplication on PPC64LE: zeroing, and the final subtraction in words

`zeroAcc_ok`: the accumulator's first `w + 1` words := 0, and the rounds'
count. `subMod64_ok`: `T - m` into the temporary, word by word with the
borrow in CA, and the borrow out of the top word as a mask; `subMod_ok`: the
same by a call, with a top digit.
`selectAcc64_ok`: the result, `T` or `T - m` by the mask.
-/

@[expose] public section

namespace VG.Proof.Bignum.PPC64LE

open VG VG.PPC64LE VG.PPC64LE.RegUpd VG.Proof.Mont VG.Impl.Bignum.PPC64LE

/-! ## Zeroing the accumulator -/

theorem ofNat_shl2' (a : Nat) : BitVec.ofNat 64 a <<< 2 = BitVec.ofNat 64 (4 * a) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega_arith

/-- `mPrime`: `m' = (m₀ y + 2) y` (`y` in `r12`) into `r22` and the
accumulator's word `w + 1`. -/
theorem mPrime_ok {s : State} {B : Addr} {Z dA dM w : Nat} (hs : Scr s B Z) (h8 : s.gpr .r8 = off B dA)
    (h10 : s.gpr .r10 = off B dM) (h11 : s.gpr .r11 = BitVec.ofNat 64 (2 * w)) (_hw' : w < 2 ^ 31)
    (hA : dA + 8 * (w + 2) ≤ Z) (hM : dM + 8 ≤ Z) :
    WP isa (.block mPrime) s fun t =>
      (t.gpr .r22 = (Mont.word s.mem B dM * s.gpr .r12 + BitVec.ofNat 64 2) * s.gpr .r12 ∧
        t.mem = s.mem.writeW (off B (dA + 8 * (w + 1))) ((Mont.word s.mem B dM * s.gpr .r12 + BitVec.ofNat 64 2) *
          s.gpr .r12)) ∧ Keep [.r3, .r14, .r22] s t := by
  have hnw := hs.nowrap
  refine WP.keep _ ?_ (by decide)
  have a1 : BitVec.ofNat 64 (4 * (2 * w)) + off B dA = off B (dA + 4 * (2 * w)) := by
    rw [BitVec.add_comm, off_add]
  have a2 : Mont.off B (dA + 4 * (2 * w) + 8) = off B (dA + 8 * (w + 1)) := by
    simp only [Mont.off, off]; congr 2; omega_arith
  unfold mPrime
  prun [h8, h10, h11, ofNat_shl2', BitVec.add_zero, a1, a2, hs.ld hM,
    hs.st (show dA + 8 * (w + 1) + 8 ≤ Z by omega_arith)]

/-- The zeroing in `zeroAcc`, with `n = 2 w` in `r11` and the accumulator at
`dA`: its first `w + 1` words 0 and `w` in `r4`. -/
theorem zeroLoop_ok {s : State} {B : Addr} {Z dA w : Nat} (hs : Scr s B Z)
    (h8 : s.gpr .r8 = off B dA) (h11 : s.gpr .r11 = BitVec.ofNat 64 (2 * w))
    (hw : w < 2 ^ 31) (hA : dA + 8 * (w + 1) ≤ Z) :
    WP isa (.seq (.block zeroAccPre) (countLoop .r17 [.store .d .r3 .r14 0, .addi .r14 .r14 8])) s fun s' =>
      wordsVal s'.mem B dA (w + 1) = 0 ∧ Outside B dA (8 * (w + 1)) s.mem s'.mem ∧
        s'.gpr .r4 = BitVec.ofNat 64 w ∧ Keep [.r3, .r4, .r14, .r17] s s' := by
  have hnw := hs.nowrap
  refine WP.seq ?_
  have hpre : WP isa (.block zeroAccPre) s
      fun s₁ => (s₁.gpr .r4 = BitVec.ofNat 64 w ∧ s₁.gpr .r14 = off B dA ∧
        s₁.gpr .r17 = BitVec.ofNat 64 (w + 1) ∧ s₁.gpr .r3 = 0 ∧ s₁.mem = s.mem) ∧
        Keep [.r3, .r4, .r14, .r17] s s₁ := by
    refine WP.keep _ ?_ (by decide)
    unfold zeroAccPre
    prun [h8, h11, BitVec.add_zero, mont_ofNat_shr1 (show w < 2 ^ 63 by omega_arith)]
    exact ⟨(BitVec.ofNat_add _ _).symm, rfl⟩
  refine WP.mono hpre fun s₁ ⟨⟨i4, i14, i17, i22, im⟩, k₁⟩ => ?_
  let Inv : Nat → State → Prop := fun i t =>
    t.gpr .r14 = off B (dA + 8 * i) ∧ t.gpr .r3 = 0 ∧ Outside B dA (8 * i) s.mem t.mem ∧
      wordsVal t.mem B dA i = 0 ∧ Keep [.r14, .r17] s₁ t
  refine WP.mono (wp_countdown (body := .block ([.store .d .r3 .r14 0, .addi .r14 .r14 8] ++
      ([.subi .r17 .r17 1] : List Instr))) (cnt := .r17) (N := w + 1) (by omega_arith) (by omega_arith) Inv
    (fun i hi t ⟨j14, j0, jout, jz, jk⟩ hc => ?_)
    ⟨by rw [i14]; rfl, i22, by rw [← im]; exact Outside.refl _ _ _ _, rfl, Keep.refl _ _⟩ i17)
    fun t ⟨_, _, tout, tz, tk⟩ => ⟨tz, tout, by rw [tk.gpr _ (by decide)]; exact i4, (k₁.trans tk).mono⟩
  have hst : WP isa (.block [.store .d .r3 .r14 0, .addi .r14 .r14 8, .subi .r17 .r17 1]) t
      fun t' => t' = ((({ t with mem := t.mem.writeW (off B (dA + 8 * i)) (0 : BitVec 64) } : State).write
        .r14 (off B (dA + 8 * i + 8))).write .r17 (t.gpr .r17 - BitVec.ofNat 64 1)) := by
    prun [j14, j0, (hs.congr (k₁.trans jk).wr).st (show dA + 8 * i + 8 ≤ Z by omega_arith)]
  refine WP.mono hst fun t' e => ?_
  subst e
  refine ⟨⟨by gsimp; rw [show dA + 8 * i + 8 = dA + 8 * (i + 1) by omega_arith], by gsimp; exact j0, ?_, ?_, ?_⟩,
    by gsimp⟩
  · gsimp
    exact (jout.mono (Nat.le_refl _) (by omega_arith)).trans
      ((writeW_outside t.mem B (d := dA + 8 * i) 0 (by omega_arith)).mono (by omega_arith) (by omega_arith))
  · gsimp
    rw [fios_wordsVal_write_top _ _ _ _ _ (by omega_arith), jz]
    rfl
  · exact jk.trans' ((((Keep.mem _ _).trans (Keep.write _ _ _)).trans (Keep.write _ _ _)).mono)

/-- `zeroAcc`: `mPrime` (`m' = (m₀ y + 2) y` for `y` in `r12`, into `r22` and
the accumulator's word `w + 1`), then its first `w + 1` words 0 and `w` in
`r4`. -/
theorem zeroAcc_ok {s : State} {B : Addr} {Z dA dM w : Nat} (hs : Scr s B Z)
    (h8 : s.gpr .r8 = off B dA) (h10 : s.gpr .r10 = off B dM) (h11 : s.gpr .r11 = BitVec.ofNat 64 (2 * w))
    (hw : w < 2 ^ 31) (hA : dA + 8 * (w + 2) ≤ Z) (hM : dM + 8 ≤ Z) :
    WP isa zeroAcc s fun s' =>
      wordsVal s'.mem B dA (w + 1) = 0 ∧ Outside B dA (8 * (w + 2)) s.mem s'.mem ∧
        s'.gpr .r4 = BitVec.ofNat 64 w ∧
        s'.gpr .r22 = (Mont.word s.mem B dM * s.gpr .r12 + BitVec.ofNat 64 2) * s.gpr .r12 ∧
        Mont.word s'.mem B (dA + 8 * (w + 1)) = s'.gpr .r22 ∧ Keep [.r3, .r4, .r14, .r17, .r22] s s' := by
  have hnw := hs.nowrap
  unfold zeroAcc
  rw [WP.seq_iff, WP.block_append_iff]
  refine WP.mono (mPrime_ok hs h8 h10 h11 hw hA hM) fun s₀ ⟨⟨a22, m0⟩, k0⟩ => ?_
  rw [← WP.seq_iff]
  have wo := writeW_outside s.mem B (d := dA + 8 * (w + 1))
    ((Mont.word s.mem B dM * s.gpr .r12 + BitVec.ofNat 64 2) * s.gpr .r12) (by omega_arith)
  rw [← m0] at wo
  refine WP.mono (zeroLoop_ok (hs.congr k0.wr) ((k0.gpr .r8 (by decide)).trans h8)
    ((k0.gpr .r11 (by decide)).trans h11) hw (by omega_arith)) fun t ⟨tz, tout, t4, tk⟩ => ?_
  have t22 : t.gpr .r22 = s₀.gpr .r22 := tk.gpr .r22 (by decide)
  refine ⟨tz, (wo.mono (by omega_arith) (by omega_arith)).trans (tout.mono (Nat.le_refl _) (by omega_arith)),
    t4, by rw [t22, a22], ?_, (k0.trans tk).mono⟩
  rw [Mont.Outside.word tout (by omega_arith) (by omega_arith), m0, Mont.word_writeW_self, t22, a22]

/-! ## The subtraction of `m` -/

/-- A word of a subtraction: `n - m - b` (`b` the borrow, CA clear) is its
low word and its borrow out. -/
theorem sub64_arith (n m : BitVec 64) (ca : Bool) :
    (BitVec.ofNat 64 (n.toNat + (2 ^ 64 - 1 - m.toNat) + ca.toNat)).toNat + m.toNat + (!ca).toNat =
      n.toNat + 2 ^ 64 * (!decide (2 ^ 64 ≤ n.toNat + (2 ^ 64 - 1 - m.toNat) + ca.toNat)).toNat := by
  have hn := n.isLt
  have hm := m.isLt
  have hc := Bool.toNat_le ca
  have hnc : (!ca).toNat = 1 - ca.toNat := by cases ca <;> rfl
  rw [BitVec.toNat_ofNat, hnc]
  by_cases h : 2 ^ 64 ≤ n.toNat + (2 ^ 64 - 1 - m.toNat) + ca.toNat <;>
    simp only [h, decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.toNat_true,
      Bool.toNat_false] <;> omega_arith

/-- `subMod64`, the accumulator `T` (`w + 1` words) at `dA`, the temporary at
`dT` and `m` at `dM`: the temporary's first `w` words are `D` with `D + m =
T_L + 2^(64 w) c` (`T_L` the low `w` words of `T`, `c` the borrow), and
`r20` the mask of `t_w < c`, all ones or 0. -/
theorem subMod64_ok {s : State} {B : Addr} {Z dA dT dM w : Nat} (hs : Scr s B Z)
    (h8 : s.gpr .r8 = off B dA) (h9 : s.gpr .r9 = off B dT) (h10 : s.gpr .r10 = off B dM)
    (h11 : s.gpr .r11 = BitVec.ofNat 64 (2 * w)) (hw : 1 ≤ w) (hw' : w < 2 ^ 31)
    (hA : dA + 8 * (w + 1) ≤ Z) (hT : dT + 8 * w ≤ Z) (hM : dM + 8 * w ≤ Z)
    (dTA : dT + 8 * w ≤ dA ∨ dA + 8 * (w + 1) ≤ dT) (dTM : dT + 8 * w ≤ dM ∨ dM + 8 * w ≤ dT) :
    WP isa subMod64 s fun s' =>
      (∃ c ≤ 1, wordsVal s'.mem B dT w + wordsVal s.mem B dM w = wordsVal s.mem B dA w + 2 ^ (64 * w) * c ∧
        s'.gpr .r20 = if (word s.mem B (dA + 8 * w)).toNat < c then BitVec.allOnes 64 else 0) ∧
      Outside B dT (8 * w) s.mem s'.mem ∧ Keep [.r0, .r3, .r14, .r15, .r16, .r17, .r20] s s' := by
  have hnw := hs.nowrap
  unfold subMod64
  refine WP.seq ?_
  have hpre : WP isa (.block [.addi .r14 .r8 0, .addi .r15 .r9 0, .addi .r16 .r10 0, .lsr .d .r17 .r11 1,
      .subc .r0 .r0 .r0]) s fun s₁ => (s₁.gpr .r14 = off B dA ∧ s₁.gpr .r15 = off B dT ∧
        s₁.gpr .r16 = off B dM ∧ s₁.gpr .r17 = BitVec.ofNat 64 w ∧ s₁.ca = true ∧ s₁.mem = s.mem) ∧
        Keep [.r0, .r3, .r14, .r15, .r16, .r17, .r20] s s₁ := by
    refine WP.keep _ ?_ (by decide)
    mcrun [h8, h9, h10, h11, BitVec.add_zero, mont_ofNat_shr1 (show w < 2 ^ 63 by omega_arith)]
    have := (s.gpr .r0).isLt
    simp only [decide_eq_true_eq]
    omega_arith
  refine WP.mono hpre fun s₁ ⟨⟨i14, i15, i16, i17, ica, im⟩, k₁⟩ => ?_
  let Inv : Nat → State → Prop := fun i t =>
    t.gpr .r14 = off B (dA + 8 * i) ∧ t.gpr .r15 = off B (dT + 8 * i) ∧ t.gpr .r16 = off B (dM + 8 * i) ∧
      Outside B dT (8 * i) s.mem t.mem ∧
      wordsVal t.mem B dT i + wordsVal s.mem B dM i = wordsVal s.mem B dA i + 2 ^ (64 * i) * (!t.ca).toNat ∧
      Keep [.r0, .r3, .r14, .r15, .r16, .r17, .r20] s t
  refine WP.seq (WP.mono (wp_countdown (body := .block ([.load .d .r0 .r14 0, .load .d .r3 .r16 0,
      .sube .r0 .r0 .r3, .store .d .r0 .r15 0, .addi .r14 .r14 8, .addi .r15 .r15 8, .addi .r16 .r16 8] ++
      ([.subi .r17 .r17 1] : List Instr)))
    (cnt := .r17) (N := w) (by omega_arith) (by omega_arith) Inv (fun i hi t ⟨j14, j15, j16, jout, jeq, jk⟩ hc => ?_)
    ⟨by rw [i14]; rfl, by rw [i15]; rfl, by rw [i16]; rfl, by rw [← im]; exact Outside.refl _ _ _ _,
      by simp [wordsVal, ica], k₁⟩ i17)
    fun t ⟨j14, _, _, jout, jeq, jk⟩ => ?_)
  · have hst : WP isa (.block [.load .d .r0 .r14 0, .load .d .r3 .r16 0, .sube .r0 .r0 .r3, .store .d .r0 .r15 0,
        .addi .r14 .r14 8, .addi .r15 .r15 8, .addi .r16 .r16 8, .subi .r17 .r17 1]) t fun t' =>
        (t'.gpr .r14 = off B (dA + 8 * i + 8) ∧ t'.gpr .r15 = off B (dT + 8 * i + 8) ∧
          t'.gpr .r16 = off B (dM + 8 * i + 8) ∧ t'.gpr .r17 = t.gpr .r17 - BitVec.ofNat 64 1 ∧
          t'.mem = t.mem.writeW (off B (dT + 8 * i)) (BitVec.ofNat 64 ((word t.mem B (dA + 8 * i)).toNat +
            (2 ^ 64 - 1 - (word t.mem B (dM + 8 * i)).toNat) + t.ca.toNat)) ∧
          t'.ca = decide (2 ^ 64 ≤ (word t.mem B (dA + 8 * i)).toNat +
            (2 ^ 64 - 1 - (word t.mem B (dM + 8 * i)).toNat) + t.ca.toNat)) ∧
        Keep [.r0, .r3, .r14, .r15, .r16, .r17, .r20] t t' := by
      refine WP.keep _ ?_ (by decide)
      mcrun [j14, j15, j16, (hs.congr jk.wr).ld (show dA + 8 * i + 8 ≤ Z by omega_arith),
        (hs.congr jk.wr).ld (show dM + 8 * i + 8 ≤ Z by omega_arith),
        (hs.congr jk.wr).st (show dT + 8 * i + 8 ≤ Z by omega_arith)]
    refine WP.mono hst fun t' ⟨⟨l14, l15, l16, l17, lm, lca⟩, lk⟩ => ⟨⟨?_, ?_, ?_, ?_, ?_, jk.trans' lk⟩, l17⟩
    · rw [l14, show dA + 8 * i + 8 = dA + 8 * (i + 1) by omega_arith]
    · rw [l15, show dT + 8 * i + 8 = dT + 8 * (i + 1) by omega_arith]
    · rw [l16, show dM + 8 * i + 8 = dM + 8 * (i + 1) by omega_arith]
    · rw [lm]
      exact (jout.mono (Nat.le_refl _) (by omega_arith)).trans
        ((writeW_outside _ B (d := dT + 8 * i) _ (by omega_arith)).mono (by omega_arith) (by omega_arith))
    · have wa : word t.mem B (dA + 8 * i) = word s.mem B (dA + 8 * i) := jout.word (by omega_arith) (by omega_arith)
      have wm : word t.mem B (dM + 8 * i) = word s.mem B (dM + 8 * i) := jout.word (by omega_arith) (by omega_arith)
      have k := sub64_arith (word t.mem B (dA + 8 * i)) (word t.mem B (dM + 8 * i)) t.ca
      rw [← lca, wa, wm] at k
      rw [lm, fios_wordsVal_write_top _ _ _ _ _ (by omega_arith), wordsVal_succ_top s.mem B dM i,
        wordsVal_succ_top s.mem B dA i, Nat.mul_succ, Nat.pow_add, wa, wm]
      have e : 2 ^ (64 * i) * (BitVec.ofNat 64 ((word s.mem B (dA + 8 * i)).toNat +
          (2 ^ 64 - 1 - (word s.mem B (dM + 8 * i)).toNat) + t.ca.toNat)).toNat +
          2 ^ (64 * i) * (word s.mem B (dM + 8 * i)).toNat + 2 ^ (64 * i) * (!t.ca).toNat =
          2 ^ (64 * i) * (word s.mem B (dA + 8 * i)).toNat + 2 ^ (64 * i) * 2 ^ 64 * (!t'.ca).toNat := by
        rw [← Nat.mul_add, ← Nat.mul_add, Nat.mul_assoc, ← Nat.mul_add, k]
      grind
  · have hfin : WP isa (.block [.load .d .r0 .r14 0, .li .r3 0, .sube .r0 .r0 .r3, .sube .r20 .r20 .r20]) t
        fun t' => (t'.gpr .r20 = BitVec.ofNat 64 ((t.gpr .r20).toNat + (2 ^ 64 - 1 - (t.gpr .r20).toNat) +
          (decide (2 ^ 64 ≤ (word t.mem B (dA + 8 * w)).toNat + (2 ^ 64 - 1 - 0) + t.ca.toNat)).toNat) ∧
          t'.mem = t.mem) ∧ Keep [.r0, .r3, .r20] t t' := by
      refine WP.keep _ ?_ (by decide)
      mcrun [j14, (hs.congr jk.wr).ld (show dA + 8 * w + 8 ≤ Z by omega_arith)]
      rfl
    refine WP.mono hfin fun t' ⟨⟨l20, lm⟩, lk⟩ => ⟨⟨(!t.ca).toNat, Bool.toNat_le _, by rw [lm]; exact jeq, ?_⟩,
      by rw [lm]; exact jout, jk.trans' (lk.mono (by decide))⟩
    have wa : word t.mem B (dA + 8 * w) = word s.mem B (dA + 8 * w) := jout.word (by omega_arith) (by omega_arith)
    rw [l20, ← wa]
    have := (t.gpr .r20).isLt
    rw [show (t.gpr .r20).toNat + (2 ^ 64 - 1 - (t.gpr .r20).toNat) = 2 ^ 64 - 1 by omega_arith]
    cases t.ca <;> by_cases h : (word t.mem B (dA + 8 * w)).toNat = 0 <;> simp [h]
    rw [decide_eq_true (by omega_arith : 1 ≤ (word t.mem B (dA + 8 * w)).toNat)]
    rfl

/-- `subModFn`, in words: as `subMod_ok`, for `n = 2 w` in `r15`. -/
theorem subModFn_ok {s : State} {B : Addr} {Z dA dT dM w : Nat} (hs : Scr s B Z)
    (h8 : s.gpr .r8 = off B dA) (h9 : s.gpr .r9 = off B dT) (h10 : s.gpr .r10 = off B dM)
    (h15 : s.gpr .r15 = BitVec.ofNat 64 (2 * w)) (hw : 1 ≤ w) (hw' : w < 2 ^ 31)
    (hA : dA + 8 * w + 4 ≤ Z) (hT : dT + 8 * w ≤ Z) (hM : dM + 8 * w ≤ Z)
    (dTA : dT + 8 * w ≤ dA ∨ dA + 8 * w + 4 ≤ dT) (dTM : dT + 8 * w ≤ dM ∨ dM + 8 * w ≤ dT) :
    WP isa subModFn s fun s' =>
      (∃ c ≤ 1, wordsVal s'.mem B dT w + wordsVal s.mem B dM w = wordsVal s.mem B dA w + 2 ^ (64 * w) * c ∧
        s'.gpr .r20 = BitVec.ofNat 64 0 - BitVec.ofNat 64 (if w32 s.mem B (dA + 8 * w) < c then 1 else 0)) ∧
      Outside B dT (8 * w) s.mem s'.mem ∧ s'.gpr .r11 = BitVec.ofNat 64 (2 * w) ∧ s'.gpr .r12 = s.gpr .r16 ∧
      Keep [.r0, .r3, .r11, .r12, .r17, .r20] s s' := by
  have hnw := hs.nowrap
  unfold subModFn
  refine WP.seq ?_
  have hpre : WP isa (.block [.addi .r11 .r8 0, .addi .r12 .r9 0, .addi .r17 .r10 0, .lsr .d .r20 .r15 1,
      .subc .r0 .r0 .r0]) s fun s₁ => (s₁.gpr .r11 = off B dA ∧ s₁.gpr .r12 = off B dT ∧
        s₁.gpr .r17 = off B dM ∧ s₁.gpr .r20 = BitVec.ofNat 64 w ∧ s₁.ca = true ∧ s₁.mem = s.mem) ∧
        Keep [.r0, .r3, .r11, .r12, .r17, .r20] s s₁ := by
    refine WP.keep _ ?_ (by decide)
    mcrun [h8, h9, h10, h15, BitVec.add_zero, mont_ofNat_shr1 (show w < 2 ^ 63 by omega_arith)]
    have := (s.gpr .r0).isLt
    simp only [decide_eq_true_eq]
    omega_arith
  refine WP.mono hpre fun s₁ ⟨⟨i14, i15, i16, i17, ica, im⟩, k₁⟩ => ?_
  let Inv : Nat → State → Prop := fun i t =>
    t.gpr .r11 = off B (dA + 8 * i) ∧ t.gpr .r12 = off B (dT + 8 * i) ∧ t.gpr .r17 = off B (dM + 8 * i) ∧
      Outside B dT (8 * i) s.mem t.mem ∧
      wordsVal t.mem B dT i + wordsVal s.mem B dM i = wordsVal s.mem B dA i + 2 ^ (64 * i) * (!t.ca).toNat ∧
      Keep [.r0, .r3, .r11, .r12, .r17, .r20] s t
  refine WP.seq (WP.mono (wp_countdown (body := .block ([.load .d .r0 .r11 0, .load .d .r3 .r17 0,
      .sube .r0 .r0 .r3, .store .d .r0 .r12 0, .addi .r11 .r11 8, .addi .r12 .r12 8, .addi .r17 .r17 8] ++
      ([.subi .r20 .r20 1] : List Instr)))
    (cnt := .r20) (N := w) (by omega_arith) (by omega_arith) Inv (fun i hi t ⟨j14, j15, j16, jout, jeq, jk⟩ hc => ?_)
    ⟨by rw [i14]; rfl, by rw [i15]; rfl, by rw [i16]; rfl, by rw [← im]; exact Outside.refl _ _ _ _,
      by simp [wordsVal, ica], k₁⟩ i17)
    fun t ⟨j14, _, _, jout, jeq, jk⟩ => ?_)
  · have hst : WP isa (.block [.load .d .r0 .r11 0, .load .d .r3 .r17 0, .sube .r0 .r0 .r3, .store .d .r0 .r12 0,
        .addi .r11 .r11 8, .addi .r12 .r12 8, .addi .r17 .r17 8, .subi .r20 .r20 1]) t fun t' =>
        (t'.gpr .r11 = off B (dA + 8 * i + 8) ∧ t'.gpr .r12 = off B (dT + 8 * i + 8) ∧
          t'.gpr .r17 = off B (dM + 8 * i + 8) ∧ t'.gpr .r20 = t.gpr .r20 - BitVec.ofNat 64 1 ∧
          t'.mem = t.mem.writeW (off B (dT + 8 * i)) (BitVec.ofNat 64 ((word t.mem B (dA + 8 * i)).toNat +
            (2 ^ 64 - 1 - (word t.mem B (dM + 8 * i)).toNat) + t.ca.toNat)) ∧
          t'.ca = decide (2 ^ 64 ≤ (word t.mem B (dA + 8 * i)).toNat +
            (2 ^ 64 - 1 - (word t.mem B (dM + 8 * i)).toNat) + t.ca.toNat)) ∧
        Keep [.r0, .r3, .r11, .r12, .r17, .r20] t t' := by
      refine WP.keep _ ?_ (by decide)
      mcrun [j14, j15, j16, (hs.congr jk.wr).ld (show dA + 8 * i + 8 ≤ Z by omega_arith),
        (hs.congr jk.wr).ld (show dM + 8 * i + 8 ≤ Z by omega_arith),
        (hs.congr jk.wr).st (show dT + 8 * i + 8 ≤ Z by omega_arith)]
    refine WP.mono hst fun t' ⟨⟨l14, l15, l16, l17, lm, lca⟩, lk⟩ => ⟨⟨?_, ?_, ?_, ?_, ?_, jk.trans' lk⟩, l17⟩
    · rw [l14, show dA + 8 * i + 8 = dA + 8 * (i + 1) by omega_arith]
    · rw [l15, show dT + 8 * i + 8 = dT + 8 * (i + 1) by omega_arith]
    · rw [l16, show dM + 8 * i + 8 = dM + 8 * (i + 1) by omega_arith]
    · rw [lm]
      exact (jout.mono (Nat.le_refl _) (by omega_arith)).trans
        ((writeW_outside _ B (d := dT + 8 * i) _ (by omega_arith)).mono (by omega_arith) (by omega_arith))
    · have wa : word t.mem B (dA + 8 * i) = word s.mem B (dA + 8 * i) := jout.word (by omega_arith) (by omega_arith)
      have wm : word t.mem B (dM + 8 * i) = word s.mem B (dM + 8 * i) := jout.word (by omega_arith) (by omega_arith)
      have k := sub64_arith (word t.mem B (dA + 8 * i)) (word t.mem B (dM + 8 * i)) t.ca
      rw [← lca, wa, wm] at k
      rw [lm, fios_wordsVal_write_top _ _ _ _ _ (by omega_arith), wordsVal_succ_top s.mem B dM i,
        wordsVal_succ_top s.mem B dA i, Nat.mul_succ, Nat.pow_add, wa, wm]
      have e : 2 ^ (64 * i) * (BitVec.ofNat 64 ((word s.mem B (dA + 8 * i)).toNat +
          (2 ^ 64 - 1 - (word s.mem B (dM + 8 * i)).toNat) + t.ca.toNat)).toNat +
          2 ^ (64 * i) * (word s.mem B (dM + 8 * i)).toNat + 2 ^ (64 * i) * (!t.ca).toNat =
          2 ^ (64 * i) * (word s.mem B (dA + 8 * i)).toNat + 2 ^ (64 * i) * 2 ^ 64 * (!t'.ca).toNat := by
        rw [← Nat.mul_add, ← Nat.mul_add, Nat.mul_assoc, ← Nat.mul_add, k]
      grind
  · have hfin : WP isa (.block [.load .w .r0 .r11 0, .li .r3 0, .sube .r0 .r0 .r3, .sube .r20 .r20 .r20,
        .addi .r11 .r15 0, .addi .r12 .r16 0]) t
        fun t' => (t'.gpr .r20 = BitVec.ofNat 64 ((t.gpr .r20).toNat + (2 ^ 64 - 1 - (t.gpr .r20).toNat) +
          (decide (2 ^ 64 ≤ ((t.mem.readW (off B (dA + 8 * w)) 32).setWidth 64).toNat + (2 ^ 64 - 1 - 0) +
            t.ca.toNat)).toNat) ∧
          t'.gpr .r11 = BitVec.ofNat 64 (2 * w) ∧ t'.gpr .r12 = s.gpr .r16 ∧
          t'.mem = t.mem) ∧ Keep [.r0, .r3, .r11, .r12, .r20] t t' := by
      refine WP.keep _ ?_ (by decide)
      mcrun [j14, (hs.congr jk.wr).ld (show dA + 8 * w + 4 ≤ Z by omega_arith), jk.gpr .r15 (by decide),
        jk.gpr .r16 (by decide), h15, BitVec.add_zero]
      rfl
    refine WP.mono hfin fun t' ⟨⟨l20, l11, l12, lm⟩, lk⟩ => ⟨⟨(!t.ca).toNat, Bool.toNat_le _, by rw [lm]; exact jeq, ?_⟩,
      by rw [lm]; exact jout, l11, l12, jk.trans' (lk.mono (by decide))⟩
    have wa : w32 t.mem B (dA + 8 * w) = w32 s.mem B (dA + 8 * w) := jout.w32 (by omega_arith) (by omega_arith)
    rw [l20, ← wa, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))]
    change BitVec.ofNat 64 (_ + (decide (2 ^ 64 ≤ w32 t.mem B (dA + 8 * w) + (2 ^ 64 - 1 - 0) + t.ca.toNat)).toNat) = _
    have := (t.gpr .r20).isLt
    rw [show (t.gpr .r20).toNat + (2 ^ 64 - 1 - (t.gpr .r20).toNat) = 2 ^ 64 - 1 by omega_arith]
    cases t.ca <;> by_cases h : w32 t.mem B (dA + 8 * w) = 0 <;> simp [h]
    rw [decide_eq_true (by omega_arith : 1 ≤ w32 t.mem B (dA + 8 * w))]
    rfl

/-- `subMod`, the accumulator `T` (`n + 1` digits) at `dA`, the temporary at
`dT` and `m` at `dM`, for an even `n`: the temporary's first `n` digits are `D` with `D + m =
T_L + 2^(32 n) c` (`T_L` the low `n` digits of `T`, `c` the borrow), and
`r20` the mask of `tₙ < c`, all ones or 0. -/
theorem subMod_ok {s : State} {B : Addr} {Z dA dT dM n : Nat} (hs : Scr s B Z)
    (h8 : s.gpr .r8 = off B dA) (h9 : s.gpr .r9 = off B dT) (h10 : s.gpr .r10 = off B dM)
    (h11 : s.gpr .r11 = BitVec.ofNat 64 n) (hn : 1 ≤ n) (hn' : n < 2 ^ 32)
    (hA : dA + 4 * (n + 1) ≤ Z) (hT : dT + 4 * n ≤ Z) (hM : dM + 4 * n ≤ Z)
    (dTA : dT + 4 * n ≤ dA ∨ dA + 4 * (n + 1) ≤ dT) (dTM : dT + 4 * n ≤ dM ∨ dM + 4 * n ≤ dT)
    (he : n % 2 = 0 := by omega_using []) :
    WP isa subMod s fun s' =>
      (∃ c ≤ 1, val32 s'.mem B dT n + val32 s.mem B dM n = val32 s.mem B dA n + 2 ^ (32 * n) * c ∧
        s'.gpr .r20 = BitVec.ofNat 64 0 - BitVec.ofNat 64 (if w32 s.mem B (dA + 4 * n) < c then 1 else 0)) ∧
      Outside B dT (4 * n) s.mem s'.mem ∧ Keep [.r0, .r3, .r14, .r15, .r16, .r17, .r20] s s' := by
  obtain ⟨w, rfl⟩ : ∃ w, n = 2 * w := ⟨n / 2, by omega_using [he]⟩
  unfold subMod
  refine WP.seq (WP.mono (WP.keep [.r14, .r15, .r16] (Q := fun t => t.gpr .r14 = s.lr ∧
      t.gpr .r15 = BitVec.ofNat 64 (2 * w) ∧ t.gpr .r16 = s.gpr .r12 ∧ t.mem = s.mem)
    (by prun [exec_mflr, h11, BitVec.add_zero]) (by rfl)) fun t₁ ⟨⟨g14, g15, g16, hm⟩, k₁⟩ => ?_)
  have ce : ∀ r, r ∉ linkRegs → t₁.callEntry.gpr r = t₁.gpr r := fun r hr => State.callEntry_gpr t₁ hr
  refine WP.seq (WP.callSafe (by rfl) (WP.mono (subModFn_ok (w := w) (dA := dA) (dT := dT) (dM := dM) (hs.congr ((State.callEntry_wr t₁).trans k₁.wr))
    (by rw [ce _ (by decide), k₁.gpr _ (by decide)]; exact h8) (by rw [ce _ (by decide), k₁.gpr _ (by decide)]; exact h9)
    (by rw [ce _ (by decide), k₁.gpr _ (by decide)]; exact h10) ((ce _ (by decide)).trans g15)
    (by omega_arith) (by omega_arith) (by omega_arith) (by omega_arith) (by omega_arith)
    (by omega_arith) (by omega_arith)) fun t₃ ⟨⟨c, hc, heq, h20⟩, hout, e11, e12, k₃⟩ => ?_))
  rw [State.callEntry_mem, hm] at heq h20 hout
  apply WP.of_runBlock
  simp only [runBlock_cons, exec_mtlr, runStep_some, runBlock_nil]
  refine ⟨_, rfl, ⟨c, hc, ?_, ?_⟩, ?_, ⟨fun r hr => ?_, k₃.rd.trans ((State.callEntry_rd t₁).trans k₁.rd),
    k₃.wr.trans ((State.callEntry_wr t₁).trans k₁.wr), k₃.sp.trans ((State.callEntry_sp t₁).trans k₁.sp), ?_⟩⟩
  · rw [← wordsVal_eq_val32, ← wordsVal_eq_val32, ← wordsVal_eq_val32, show 32 * (2 * w) = 64 * w by omega_arith]
    exact heq
  · rw [show 4 * (2 * w) = 8 * w by omega_arith]; exact h20
  · rw [show 4 * (2 * w) = 8 * w by omega_arith]; exact hout
  · show t₃.gpr r = s.gpr r
    by_cases e : r = .r11
    · subst e; rw [e11, h11]
    by_cases e : r = .r12
    · subst e; rw [e12, ce _ (by decide), g16]
    rw [k₃.gpr r (by revert hr; cases r <;> simp_all), ce r (by revert hr; cases r <;> simp_all [linkRegs]),
      k₁.gpr r (by revert hr; cases r <;> decide)]
  · show t₃.gpr .r14 = s.lr
    rw [k₃.gpr _ (by decide), ce _ (by decide), g14]

/-! ## The selection -/

/-- A word of the selection. -/
theorem select64_arith (x y : BitVec 64) (b : Bool) :
    ((y ^^^ x) &&& (if b then BitVec.allOnes 64 else 0)) ^^^ x = if b then y else x := by
  cases b
  · simp only [Bool.false_eq_true, ite_false]
    rw [show (0 : BitVec 64) = 0#64 from rfl, BitVec.and_zero, BitVec.zero_xor]
  · simp only [ite_true, BitVec.and_allOnes, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

/-- `selectAcc64`, the mask of `b` in `r20`: the `w` words at `o` (`dO`) are
those of the accumulator (`dA`) if `b`, else the temporary's (`dT`). -/
theorem selectAcc64_ok {s : State} {B : Addr} {Z dA dT dO w : Nat} (hs : Scr s B Z) {b : Bool}
    (h8 : s.gpr .r8 = off B dA) (h9 : s.gpr .r9 = off B dT) (h5 : s.gpr .r5 = off B dO)
    (h11 : s.gpr .r11 = BitVec.ofNat 64 (2 * w))
    (h20 : s.gpr .r20 = if b then BitVec.allOnes 64 else 0) (hw : 1 ≤ w)
    (hw' : w < 2 ^ 31) (hA : dA + 8 * w ≤ Z) (hT : dT + 8 * w ≤ Z) (hO : dO + 8 * w ≤ Z)
    (dOA : dO + 8 * w ≤ dA ∨ dA + 8 * w ≤ dO) (dOT : dO + 8 * w ≤ dT ∨ dT + 8 * w ≤ dO) :
    WP isa selectAcc64 s fun s' =>
      wordsVal s'.mem B dO w = (if b then wordsVal s.mem B dA w else wordsVal s.mem B dT w) ∧
      Outside B dO (8 * w) s.mem s'.mem ∧ Keep [.r0, .r3, .r14, .r15, .r16, .r17] s s' := by
  have hnw := hs.nowrap
  unfold selectAcc64
  refine WP.seq ?_
  have hpre : WP isa (.block [.addi .r14 .r8 0, .addi .r15 .r9 0, .addi .r16 .r5 0, .lsr .d .r17 .r11 1]) s
      fun s₁ => (s₁.gpr .r14 = off B dA ∧ s₁.gpr .r15 = off B dT ∧ s₁.gpr .r16 = off B dO ∧
        s₁.gpr .r17 = BitVec.ofNat 64 w ∧ s₁.mem = s.mem) ∧ Keep [.r0, .r3, .r14, .r15, .r16, .r17] s s₁ := by
    refine WP.keep _ ?_ (by decide)
    prun [h8, h9, h5, h11, BitVec.add_zero, mont_ofNat_shr1 (show w < 2 ^ 63 by omega_arith)]
  refine WP.mono hpre fun s₁ ⟨⟨i14, i15, i16, i17, im⟩, k₁⟩ => ?_
  let Inv : Nat → State → Prop := fun i t =>
    t.gpr .r14 = off B (dA + 8 * i) ∧ t.gpr .r15 = off B (dT + 8 * i) ∧ t.gpr .r16 = off B (dO + 8 * i) ∧
      Outside B dO (8 * i) s.mem t.mem ∧
      wordsVal t.mem B dO i = (if b then wordsVal s.mem B dA i else wordsVal s.mem B dT i) ∧
      Keep [.r0, .r3, .r14, .r15, .r16, .r17] s t
  refine WP.mono (wp_countdown (body := .block ([.load .d .r0 .r15 0, .load .d .r3 .r14 0,
      .logic .xor .r3 .r3 .r0, .logic .and .r3 .r3 .r20, .logic .xor .r3 .r3 .r0, .store .d .r3 .r16 0,
      .addi .r14 .r14 8, .addi .r15 .r15 8, .addi .r16 .r16 8] ++ ([.subi .r17 .r17 1] : List Instr)))
    (cnt := .r17) (N := w) (by omega_arith) (by omega_arith) Inv (fun i hi t ⟨j14, j15, j16, jout, jeq, jk⟩ hc => ?_)
    ⟨by rw [i14]; rfl, by rw [i15]; rfl, by rw [i16]; rfl, by rw [← im]; exact Outside.refl _ _ _ _,
      by simp only [wordsVal]; split <;> rfl, k₁⟩ i17)
    fun t ⟨_, _, _, jout, jeq, jk⟩ => ⟨jeq, jout, jk⟩
  have r20 : t.gpr .r20 = s.gpr .r20 := jk.gpr _ (by decide)
  have hst : WP isa (.block [.load .d .r0 .r15 0, .load .d .r3 .r14 0, .logic .xor .r3 .r3 .r0,
      .logic .and .r3 .r3 .r20, .logic .xor .r3 .r3 .r0, .store .d .r3 .r16 0, .addi .r14 .r14 8,
      .addi .r15 .r15 8, .addi .r16 .r16 8, .subi .r17 .r17 1]) t fun t' =>
      (t'.gpr .r14 = off B (dA + 8 * i + 8) ∧ t'.gpr .r15 = off B (dT + 8 * i + 8) ∧
        t'.gpr .r16 = off B (dO + 8 * i + 8) ∧ t'.gpr .r17 = t.gpr .r17 - BitVec.ofNat 64 1 ∧
        t'.mem = t.mem.writeW (off B (dO + 8 * i))
          (if b then word t.mem B (dA + 8 * i) else word t.mem B (dT + 8 * i))) ∧
      Keep [.r0, .r3, .r14, .r15, .r16, .r17] t t' := by
    refine WP.keep _ ?_ (by decide)
    prun [j14, j15, j16, r20, h20, (hs.congr jk.wr).ld (show dA + 8 * i + 8 ≤ Z by omega_arith),
      (hs.congr jk.wr).ld (show dT + 8 * i + 8 ≤ Z by omega_arith),
      (hs.congr jk.wr).st (show dO + 8 * i + 8 ≤ Z by omega_arith), select64_arith]
  refine WP.mono hst fun t' ⟨⟨l14, l15, l16, l17, lm⟩, lk⟩ => ⟨⟨?_, ?_, ?_, ?_, ?_, jk.trans' lk⟩, l17⟩
  · rw [l14, show dA + 8 * i + 8 = dA + 8 * (i + 1) by omega_arith]
  · rw [l15, show dT + 8 * i + 8 = dT + 8 * (i + 1) by omega_arith]
  · rw [l16, show dO + 8 * i + 8 = dO + 8 * (i + 1) by omega_arith]
  · rw [lm]
    exact (jout.mono (Nat.le_refl _) (by omega_arith)).trans
      ((writeW_outside _ B (d := dO + 8 * i) _ (by omega_arith)).mono (by omega_arith) (by omega_arith))
  · have wa : word t.mem B (dA + 8 * i) = word s.mem B (dA + 8 * i) := jout.word (by omega_arith) (by omega_arith)
    have wt : word t.mem B (dT + 8 * i) = word s.mem B (dT + 8 * i) := jout.word (by omega_arith) (by omega_arith)
    rw [lm, fios_wordsVal_write_top _ _ _ _ _ (by omega_arith), jeq, wordsVal_succ_top s.mem B dA i,
      wordsVal_succ_top s.mem B dT i]
    cases b
    · simp only [Bool.false_eq_true, ite_false]; rw [wt]
    · simp only [ite_true]; rw [wa]

/-- `selectAcc64_ok` in `selectAcc_ok`'s terms (`MontFinish.lean`): the `2 w`
digits, and the mask `0 − b`. -/
theorem selectAcc64_ok32 {s : State} {B : Addr} {Z dA dT dO w : Nat} (hs : Scr s B Z) {b : Bool}
    (h8 : s.gpr .r8 = off B dA) (h9 : s.gpr .r9 = off B dT) (h5 : s.gpr .r5 = off B dO)
    (h11 : s.gpr .r11 = BitVec.ofNat 64 (2 * w))
    (h20 : s.gpr .r20 = BitVec.ofNat 64 0 - BitVec.ofNat 64 (if b then 1 else 0)) (hn : 1 ≤ 2 * w)
    (hn' : 2 * w < 2 ^ 32) (hA : dA + 4 * (2 * w) ≤ Z) (hT : dT + 4 * (2 * w) ≤ Z) (hO : dO + 4 * (2 * w) ≤ Z)
    (dOA : dO + 4 * (2 * w) ≤ dA ∨ dA + 4 * (2 * w) ≤ dO) (dOT : dO + 4 * (2 * w) ≤ dT ∨ dT + 4 * (2 * w) ≤ dO) :
    WP isa selectAcc64 s fun s' =>
      val32 s'.mem B dO (2 * w) = (if b then val32 s.mem B dA (2 * w) else val32 s.mem B dT (2 * w)) ∧
      Outside B dO (4 * (2 * w)) s.mem s'.mem ∧ Keep [.r0, .r3, .r14, .r15, .r16, .r17] s s' := by
  have hm : BitVec.ofNat 64 0 - BitVec.ofNat 64 (if b then 1 else 0) = if b then BitVec.allOnes 64 else 0 := by
    cases b <;> rfl
  refine WP.mono (selectAcc64_ok (w := w) hs h8 h9 h5 h11 (h20.trans hm) (by omega_using [hn]) (by omega_using [hn']) (by omega_using [hA])
    (by omega_using [hT]) (by omega_using [hO]) (by omega_using [dOA]) (by omega_using [dOT])) fun s' ⟨hv, hout, k⟩ => ⟨?_, hout.mono (Nat.le_refl _) (by omega_using []), k⟩
  rw [← wordsVal_eq_val32, ← wordsVal_eq_val32, ← wordsVal_eq_val32, hv]

end VG.Proof.Bignum.PPC64LE
