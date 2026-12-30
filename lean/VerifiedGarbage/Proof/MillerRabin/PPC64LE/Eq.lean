module

public import VerifiedGarbage.Proof.MillerRabin.PPC64LE.Sel
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Bignum.PPC64LE.MontFios
import VerifiedGarbage.Proof.Bignum.PPC64LE.MontFinish
import VerifiedGarbage.Proof.Framework.PPC64LE.Carry
import VerifiedGarbage.Proof.Framework.PPC64LE.CallOf

/-!
# The Miller–Rabin round on PPC64LE: comparisons

`eqMask_ok`: `eqMask d a b` leaves in `d` the mask of the `w` words of
arrays `a` and `b` being equal: the `or` of their `xor`s is zero exactly
when every word is equal (`wordsVal_eq_iff`), and `0 −` it does not borrow
exactly when it is zero.
-/

@[expose] public section

namespace VG.Proof.MillerRabin.PPC64LE

open VG VG.PPC64LE VG.PPC64LE.RegUpd VG.Proof.Mont VG.Proof.Bignum.PPC64LE
open VG.Impl.Bignum VG.Impl.Bignum.PPC64LE VG.Impl.MillerRabin.PPC64LE
open VG.Proof.Bignum (slot slot_sep)

/-- The mask of `b`: all ones if `b`, else 0. -/
abbrev mask (b : Bool) : BitVec 64 := BitVec.ofNat 64 0 - BitVec.ofNat 64 (if b then 1 else 0)

/-- Two numbers of 64-bit words are equal exactly when their words are. -/
theorem wordsVal_eq_iff (m : Mem) (B : Addr) (da db : Nat) :
    ∀ n, wordsVal m B da n = wordsVal m B db n ↔ ∀ k < n, word m B (da + 8 * k) = word m B (db + 8 * k)
  | 0 => ⟨fun _ _ h => absurd h (by omega_arith), fun _ => rfl⟩
  | n + 1 => by
    rw [wordsVal_succ_top, wordsVal_succ_top]
    have ha := wordsVal_lt m B da n
    have hb := wordsVal_lt m B db n
    constructor
    · intro h
      have hd : (word m B (da + 8 * n)).toNat = (word m B (db + 8 * n)).toNat := by
        have := congrArg (· / 2 ^ (64 * n)) h
        rwa [Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
          Nat.div_eq_of_lt ha, Nat.div_eq_of_lt hb, Nat.zero_add, Nat.zero_add] at this
      rw [hd, Nat.add_right_cancel_iff] at h
      intro k hk
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
      · exact (wordsVal_eq_iff m B da db n).mp h k hk
      · exact BitVec.eq_of_toNat_eq hd
    · intro h
      rw [(wordsVal_eq_iff m B da db n).mpr fun k hk => h k (by omega_arith), h n (by omega_arith)]

/-- `(x | (a ⊕ b))` is zero exactly when `x` is and `a = b`. -/
theorem or_xor_zero (x a b : BitVec 64) : (x ||| (b ^^^ a) = 0) ↔ (x = 0 ∧ a = b) := by
  rw [show (0 : BitVec 64) = 0#64 from rfl, BitVec.or_eq_zero_iff, BitVec.xor_eq_zero_iff]
  exact and_congr Iff.rfl eq_comm

/-- `0 − x` borrows exactly when `x ≠ 0`: the mask of `x = 0`. -/
theorem zero_mask (x : BitVec 64) :
    0#64 - BitVec.ofNat 64 ((0#64).toNat + (decide (18446744073709551615 ≤ (0#64).toNat +
      (18446744073709551616 - 1 - x.toNat))).toNat) = mask (decide (x = 0)) := by
  have e : x = 0 ↔ x.toNat = 0 := ⟨fun h => by rw [h]; rfl, fun h => BitVec.eq_of_toNat_eq h⟩
  have hx := x.isLt
  have hd : decide (18446744073709551615 ≤ (0#64).toNat + (18446744073709551616 - 1 - x.toNat)) =
      decide (x = 0) := by
    simp only [BitVec.toNat_zero, decide_eq_decide, e]; omega_arith
  rw [hd]
  cases decide (x = 0) <;> rfl

/-- The registers `eqMask d` writes. -/
def eqRegs (d : Reg) : List Reg := [.r0, .r3, .r4, .r14, .r15, .r17, d]

theorem sub1_sign {x : BitVec 64} (hx : x.toNat < 2 ^ 32) :
    (x - BitVec.ofNat 64 1) >>> 63 = BitVec.ofNat 64 (if x = 0 then 1 else 0) := by
  apply BitVec.eq_of_toNat_eq
  have : x = 0 ↔ x.toNat = 0 := ⟨fun h => by rw [h]; rfl, fun h => BitVec.eq_of_toNat_eq h⟩
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
    this]
  split <;> omega_arith

/-- `eqMaskFn` on arrays `a` and `b`, whose numbers are in `r3` and `r4`. -/
theorem eqMaskFn_ok {s : State} {B : Addr} {Z w a b : Nat} (hs : Scr s B Z) (h10 : s.gpr .r10 = off B (slot w 0))
    (h29 : s.gpr .r29 = BitVec.ofNat 64 (8 * (w + 2))) (hw : 1 ≤ w) (hw' : w < 2 ^ 31)
    (h3 : s.gpr .r3 = BitVec.ofNat 64 a) (h4 : s.gpr .r4 = BitVec.ofNat 64 b)
    (hA : slot w a + 8 * (w + 2) ≤ Z) (hB : slot w b + 8 * (w + 2) ≤ Z) :
    WP isa eqMaskFn s fun t =>
      (t.gpr .r3 = mask (decide (val32 s.mem B (slot w a) (2 * w) = val32 s.mem B (slot w b) (2 * w))) ∧
        t.gpr .r11 = BitVec.ofNat 64 (2 * w) ∧ t.gpr .r12 = s.gpr .r17 ∧ t.mem = s.mem) ∧
      Keep [.r0, .r3, .r4, .r11, .r12, .r15] s t := by
  have hnw := hs.nowrap
  have sl : ∀ j, slot w 0 + j * (8 * (w + 2)) = slot w j := fun j => by
    unfold slot; rw [Nat.zero_mul, Nat.add_zero]
  have e3 : (BitVec.ofNat 64 (8 * (w + 2)) >>> 3) - BitVec.ofNat 64 2 = BitVec.ofNat 64 w := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    omega_arith
  have e2 : (BitVec.ofNat 64 (8 * (w + 2)) >>> 2) - BitVec.ofNat 64 4 = BitVec.ofNat 64 (2 * w) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    omega_arith
  unfold eqMaskFn
  have hpre : WP isa (.block [.mul .r3 .r3 .r29, .add .r3 .r10 .r3, .mul .r4 .r4 .r29, .add .r4 .r10 .r4,
      .lsr .d .r11 .r29 3, .subi .r11 .r11 2, .li .r12 0]) s fun t₃ =>
      (t₃.gpr .r3 = off B (slot w a) ∧ t₃.gpr .r4 = off B (slot w b) ∧ t₃.gpr .r11 = BitVec.ofNat 64 w ∧
        t₃.gpr .r12 = 0 ∧ t₃.mem = s.mem) ∧ Keep [.r0, .r3, .r4, .r11, .r12, .r15] s t₃ := by
    refine WP.keep _ ?_ (by decide)
    prun [h10, h29, h3, h4, e3, ← BitVec.ofNat_mul, off_add, sl]
    rfl
  refine WP.seq (WP.mono hpre fun t₃ ⟨⟨a14, a15, a17, a3, hm3⟩, k13⟩ => ?_)
  let Inv : Nat → State → Prop := fun i t =>
    t.gpr .r3 = off B (slot w a + 8 * i) ∧ t.gpr .r4 = off B (slot w b + 8 * i) ∧
      (t.gpr .r12 = 0 ↔ ∀ k < i, word s.mem B (slot w a + 8 * k) = word s.mem B (slot w b + 8 * k)) ∧
      t.mem = s.mem ∧ Keep [.r0, .r3, .r4, .r11, .r12, .r15] s t
  refine WP.seq (WP.mono (wp_countdown (body := .block ([.load .d .r0 .r3 0, .load .d .r15 .r4 0,
      .logic .xor .r0 .r0 .r15, .logic .or .r12 .r12 .r0, .addi .r3 .r3 8, .addi .r4 .r4 8] ++
      ([.subi .r11 .r11 1] : List Instr))) (cnt := .r11) (N := w) (by omega_arith) (by omega_arith) Inv
    (fun i hi t ⟨j14, j15, j3, jm, jk⟩ _ => ?_)
    ⟨a14, a15, ⟨fun _ _ hk => absurd hk (by omega_arith), fun _ => a3⟩, hm3, k13⟩ a17)
    fun t hI => ?_)
  · have hs := hs.congr jk.wr
    have hst : WP isa (.block [.load .d .r0 .r3 0, .load .d .r15 .r4 0, .logic .xor .r0 .r0 .r15,
        .logic .or .r12 .r12 .r0, .addi .r3 .r3 8, .addi .r4 .r4 8, .subi .r11 .r11 1]) t fun t' =>
        (t'.gpr .r3 = off B (slot w a + 8 * i + 8) ∧ t'.gpr .r4 = off B (slot w b + 8 * i + 8) ∧
          t'.gpr .r12 = t.gpr .r12 ||| (word t.mem B (slot w b + 8 * i) ^^^ word t.mem B (slot w a + 8 * i)) ∧
          t'.gpr .r11 = t.gpr .r11 - BitVec.ofNat 64 1 ∧ t'.mem = t.mem) ∧
        Keep [.r0, .r3, .r4, .r11, .r12, .r15] t t' := by
      refine WP.keep _ ?_ (by decide)
      prun [j14, j15, hs.ld (show slot w a + 8 * i + 8 ≤ Z by omega_arith),
        hs.ld (show slot w b + 8 * i + 8 ≤ Z by omega_arith)]
      rw [BitVec.xor_comm]
    refine WP.mono hst fun t' ⟨⟨l14, l15, l3, l17, lm⟩, lk⟩ => ⟨⟨?_, ?_, ?_, lm.trans jm, (jk.trans lk).mono
      (by decide)⟩, l17⟩
    · rw [l14, show slot w a + 8 * i + 8 = slot w a + 8 * (i + 1) by omega_arith]
    · rw [l15, show slot w b + 8 * i + 8 = slot w b + 8 * (i + 1) by omega_arith]
    · rw [l3, or_xor_zero, j3, jm]
      constructor
      · rintro ⟨hk, he⟩ k hk'
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk' with hk' | rfl
        · exact hk k hk'
        · exact he
      · intro hk
        exact ⟨fun k hk' => hk k (by omega_arith), hk i (by omega_arith)⟩
  · obtain ⟨_, _, j3, jm, jk⟩ := hI
    have hv : (val32 s.mem B (slot w a) (2 * w) = val32 s.mem B (slot w b) (2 * w)) ↔ t.gpr .r12 = 0 := by
      rw [← wordsVal_eq_val32, ← wordsVal_eq_val32, wordsVal_eq_iff, j3]
    refine WP.mono (WP.keep [.r0, .r3, .r11, .r12] (Q := fun t' => t'.gpr .r3 = mask (decide (t.gpr .r12 = 0)) ∧
        t'.gpr .r11 = BitVec.ofNat 64 (2 * w) ∧ t'.gpr .r12 = s.gpr .r17 ∧ t'.mem = t.mem) ?_ (by decide))
      fun t' ⟨⟨hd', h11', h12', hm'⟩, k'⟩ => ⟨⟨?_, h11', h12', hm'.trans jm⟩, (jk.trans k').mono (by decide)⟩
    · mcrun [(jk.gpr .r29 (by decide)).trans h29, jk.gpr .r17 (by decide), BitVec.add_zero, e2]
      rw [zero_mask]
    · rw [hd']; simp only [hv]

/-- `eqMask d a b`: `d` the mask of arrays `a` and `b` being equal. -/
theorem eqMask_ok {s : State} {B : Addr} {Z w : Nat} (h : Env s B Z w) (d : Reg) {a b : Nat} (ha : a < 28) (hb : b < 28) :
    WP isa (eqMask d a b) s fun t =>
      (t.gpr d = mask (decide (val32 s.mem B (slot w a) (2 * w) = val32 s.mem B (slot w b) (2 * w))) ∧
        t.mem = s.mem) ∧ Keep (eqRegs d) s t := by
  have hnw := h.hs.nowrap
  have hA := h.arr ha
  have hB := h.arr hb
  have hw := h.hw
  have hw' := h.hw'
  unfold eqMask
  refine WP.seq (WP.mono (WP.keep [.r14, .r17, .r3, .r4] (Q := fun t => t.gpr .r14 = s.lr ∧
      t.gpr .r17 = s.gpr .r12 ∧ t.gpr .r3 = BitVec.ofNat 64 a ∧ t.gpr .r4 = BitVec.ofNat 64 b ∧ t.mem = s.mem)
    (by prun [exec_mflr, exec_li (show a < 2 ^ 15 by omega_using [ha]), exec_li (show b < 2 ^ 15 by omega_using [hb]),
      BitVec.add_zero]) (by rfl)) fun t₁ ⟨⟨g14, g17, g3, g4, hm⟩, k₁⟩ => ?_)
  have ce : ∀ r, r ∉ linkRegs → t₁.callEntry.gpr r = t₁.gpr r := fun r hr => State.callEntry_gpr t₁ hr
  refine WP.seq (WP.callSafe (by rfl) (WP.mono (eqMaskFn_ok (w := w) (a := a) (b := b)
    (h.hs.congr ((State.callEntry_wr t₁).trans k₁.wr))
    (by rw [ce _ (by decide), k₁.gpr _ (by decide)]; exact h.h10)
    (by rw [ce _ (by decide), k₁.gpr _ (by decide)]; exact h.h29) (by omega_arith) (by omega_arith)
    ((ce _ (by decide)).trans g3) ((ce _ (by decide)).trans g4) (by omega_arith) (by omega_arith))
    fun t₃ ⟨⟨e3, e11, e12, em⟩, k₃⟩ => ?_))
  rw [State.callEntry_mem, hm] at e3 em
  apply WP.of_runBlock
  simp only [runBlock_cons, exec_mtlr, runStep_some, exec_addi (d := d) (n := .r3) (imm := 0) (by decide) (by decide),
    runBlock_nil, BitVec.add_zero]
  refine ⟨_, rfl, ⟨?_, em⟩, ⟨fun r hr => ?_, k₃.rd.trans ((State.callEntry_rd t₁).trans k₁.rd),
    k₃.wr.trans ((State.callEntry_wr t₁).trans k₁.wr), k₃.sp.trans ((State.callEntry_sp t₁).trans k₁.sp), ?_⟩⟩
  · rw [RegUpd.gpr_write, ite_eq_left_iff.mpr fun e => absurd rfl e]; exact e3
  · simp only [eqRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨r0, r3, r4, r14, r15, r17, rd⟩ := hr
    rw [RegUpd.gpr_write, ite_eq_right_iff.mpr fun e => absurd e rd]
    show t₃.gpr r = s.gpr r
    by_cases e : r = .r11
    · subst e; rw [e11, h.h11]
    by_cases e : r = .r12
    · subst e; rw [e12, ce _ (by decide), g17]
    rw [k₃.gpr r (by simp [*]), ce r (by simp [linkRegs, *]), k₁.gpr r (by simp [*])]
  · show t₃.gpr .r14 = s.lr
    rw [k₃.gpr _ (by decide), ce _ (by decide), g14]

end VG.Proof.MillerRabin.PPC64LE
