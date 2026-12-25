module

public import VerifiedGarbage.Proof.Weierstrass.PPC64LE.InvPacked
public import VerifiedGarbage.Proof.Weierstrass.InvMask
import VerifiedGarbage.Proof.Divstep.Tc
import VerifiedGarbage.Proof.Bignum.PPC64LE.Run
import VerifiedGarbage.Proof.Framework.PPC64LE.Exec
import VerifiedGarbage.Proof.Framework.PPC64LE.Carry
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Block
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Inversion by divsteps on PPC64LE: numbers of several words

The operations of a batch on words of the working space, as numbers: the
signed linear combination `[w] [x] + [w'] [y]` (`linR_ok`, column by column in
registers, the masks of the coefficients' signs in registers too).
-/

@[expose] public section

namespace VG.Proof.Weierstrass.PPC64LE

open VG VG.PPC64LE VG.Impl.Weierstrass.PPC64LE VG.Impl.Weierstrass.PPC64LE.Inv VG.Proof.Mont.PPC64LE
open VG.Proof.Bignum.PPC64LE (Keep WP.keep)
open VG.Proof.Mont (word off Outside wordsVal)
open VG.Proof.Weierstrass (IsMask masked sgnW and_mask masked_le)

/-! ## Masks and absolute values -/

/-- The mask of a word's sign. -/
def smask (x : BitVec 64) : BitVec 64 := 0 - x >>> 63

theorem smask_toNat (x : BitVec 64) : (smask x).toNat = sgnW x := by
  rw [smask, BitVec.toNat_sub, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have := x.isLt
  unfold sgnW; split <;> simp <;> omega

theorem smask_isMask (x : BitVec 64) : IsMask (smask x) := by
  obtain hv := smask_toNat x
  unfold sgnW at hv; split at hv
  · exact Or.inr (BitVec.eq_of_toNat_eq (by rw [hv, BitVec.toNat_allOnes]))
  · exact Or.inl (BitVec.eq_of_toNat_eq (by rw [hv]; rfl))

/-- `|x|` of a signed word: `(x ⊕ mask) - mask`. -/
def absW (x : BitVec 64) : BitVec 64 := (x ^^^ smask x) - smask x

theorem absW_toNat (x : BitVec 64) : (absW x).toNat = x.toInt.natAbs := by
  have hx := x.isLt
  obtain ht := Divstep.toInt_sgn x
  obtain hv := smask_toNat x
  unfold sgnW at hv
  unfold absW
  by_cases h : 2 ^ 63 ≤ x.toNat
  · have e : smask x = BitVec.allOnes 64 :=
      BitVec.eq_of_toNat_eq (by rw [hv, BitVec.toNat_allOnes, ite_eq_left_of_eq_true _ _ (eq_true h)])
    rw [e, BitVec.xor_allOnes, BitVec.toNat_sub, BitVec.toNat_not, BitVec.toNat_allOnes]
    simp only [h, ↓reduceIte] at ht
    omega
  · have e : smask x = 0 := BitVec.eq_of_toNat_eq (by rw [hv, ite_eq_right_of_eq_false _ _ (eq_false h)]; rfl)
    rw [e]
    simp only [BitVec.ofNat_eq_ofNat, BitVec.xor_zero, BitVec.sub_zero]
    simp only [h, ↓reduceIte] at ht
    omega

/-- `a = |[w]|` and `mk` the mask of its sign. -/
theorem absMask_ok {s : State} {base : Addr} {size : Nat} (hs : Ws s base size) (h3 : s.gpr .r3 = off base 0)
    {w : Nat} (hw4 : w % 4 = 0) (hw : w + 8 ≤ size) {a mk : Reg}
    (ham : a = .r5 ∧ mk = .r6 ∨ a = .r7 ∧ mk = .r8) :
    WP isa (.block (absMask w a mk)) s fun t =>
      (t.gpr a = absW (word s.mem base w) ∧ t.gpr mk = smask (word s.mem base w) ∧ t.mem = s.mem) ∧
        Keep [.r0, a, mk] s t := by
  rcases ham with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine WP.keep [.r0, .r5, .r6] ?_ rfl
    wsrun [absMask, ldw (base := base) (size := size), hs, h3, hw4, hw]
    first | exact ⟨rfl, rfl⟩ | rfl | exact ⟨rfl, rfl, rfl⟩
  · refine WP.keep [.r0, .r7, .r8] ?_ rfl
    wsrun [absMask, ldw (base := base) (size := size), hs, h3, hw4, hw]
    first | exact ⟨rfl, rfl⟩ | rfl | exact ⟨rfl, rfl, rfl⟩

/-! ## The accumulator -/

/-- The accumulator's start: `r9 = (|w| & M) + (|w'| & M')`, `r10 = 0`. -/
theorem linInit_ok (s : State) (hm : IsMask (s.gpr .r6)) (hm' : IsMask (s.gpr .r8))
    (ha : (s.gpr .r5).toNat ≤ 2 ^ 62) (hb : (s.gpr .r7).toNat ≤ 2 ^ 62) :
    WP isa (.block linInit) s fun t =>
      ((t.gpr .r9).toNat = masked (s.gpr .r6) (s.gpr .r5).toNat + masked (s.gpr .r8) (s.gpr .r7).toNat ∧
        t.gpr .r10 = 0 ∧ t.mem = s.mem) ∧ Keep [.r0, .r9, .r10] s t := by
  refine WP.keep [.r0, .r9, .r10] ?_ rfl
  prun [linInit]
  refine ⟨?_, rfl⟩
  have m1 := masked_le (s.gpr .r6) (s.gpr .r5).toNat
  have m2 := masked_le (s.gpr .r8) (s.gpr .r7).toNat
  rw [BitVec.toNat_add, and_mask hm, and_mask hm']
  exact Nat.mod_eq_of_lt (by omega)

/-- The arithmetic of `r9, r10 += P` by `addc`, `adde` of `P`'s low and high
words, which does not overflow. -/
theorem acc_arith (lo hi a c : BitVec 64) {P : Nat} (hlo : lo.toNat = P % 2 ^ 64) (hhi : hi.toNat = P / 2 ^ 64)
    (hb : a.toNat + 2 ^ 64 * c.toNat + P < 2 ^ 128) :
    (BitVec.ofNat 64 (a.toNat + lo.toNat)).toNat + 2 ^ 64 *
        (BitVec.ofNat 64 (c.toNat + hi.toNat + (decide (2 ^ 64 ≤ a.toNat + lo.toNat)).toNat)).toNat =
      a.toNat + 2 ^ 64 * c.toNat + P := by
  obtain ha := a.isLt; have hc := c.isLt
  simp only [BitVec.toNat_ofNat, hlo, hhi]
  by_cases h : 2 ^ 64 ≤ a.toNat + P % 2 ^ 64 <;>
    simp only [h, decide_true, decide_false, Bool.toNat_true, Bool.toNat_false] <;> omega

/-- `([x] ⊕ M)`, as a number. -/
abbrev xorV (m : Mem) (base : Addr) (x : Nat) (M : BitVec 64) : Nat := (word m base x ^^^ M).toNat

/-- `r9, r10 += a · ([x] ⊕ M)`. -/
theorem linTerm_ok {s : State} {base : Addr} {size : Nat} (hs : Ws s base size) (h3 : s.gpr .r3 = off base 0)
    {a mk : Reg} (ham : a = .r5 ∧ mk = .r6 ∨ a = .r7 ∧ mk = .r8) {x : Nat} (hx4 : x % 4 = 0) (hx : x + 8 ≤ size)
    (hb : (s.gpr .r9).toNat + 2 ^ 64 * (s.gpr .r10).toNat + 2 ^ 64 * (s.gpr a).toNat ≤ 2 ^ 128) :
    WP isa (.block (linTerm a mk x)) s fun t =>
      ((t.gpr .r9).toNat + 2 ^ 64 * (t.gpr .r10).toNat =
        (s.gpr .r9).toNat + 2 ^ 64 * (s.gpr .r10).toNat + (s.gpr a).toNat * xorV s.mem base x (s.gpr mk) ∧
        t.mem = s.mem) ∧ Keep [.r0, .r4, .r9, .r10] s t := by
  obtain hwl := (word s.mem base x ^^^ s.gpr mk).isLt
  obtain hml : (s.gpr a).toNat * (word s.mem base x ^^^ s.gpr mk).toNat ≤ (s.gpr a).toNat * (2 ^ 64 - 1) :=
    Nat.mul_le_mul_left _ (by omega)
  rw [Nat.mul_sub, Nat.mul_one] at hml
  obtain hp := Nat.mul_lt_mul'' (s.gpr a).isLt hwl
  rcases ham with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine WP.keep [.r0, .r4, .r9, .r10] ?_ rfl
    wsrun [linTerm, ldw (base := base) (size := size), hs, h3, hx4, hx, RegUpd.gpr_writeCarry, RegUpd.ca_writeCarry,
      RegUpd.ca_write, RegUpd.mem_writeCarry, exec_mulhu, exec_addc, exec_adde, xorV]
    exact acc_arith _ _ _ _ (BitVec.toNat_mul _ _) (by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega))
      (by omega)
  · refine WP.keep [.r0, .r4, .r9, .r10] ?_ rfl
    wsrun [linTerm, ldw (base := base) (size := size), hs, h3, hx4, hx, RegUpd.gpr_writeCarry, RegUpd.ca_writeCarry,
      RegUpd.ca_write, RegUpd.mem_writeCarry, exec_mulhu, exec_addc, exec_adde, xorV]
    exact acc_arith _ _ _ _ (BitVec.toNat_mul _ _) (by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega))
      (by omega)

/-- `r9, r10 += a · M`. -/
theorem linTermTop_ok (s : State) {a mk : Reg} (ham : a = .r5 ∧ mk = .r6 ∨ a = .r7 ∧ mk = .r8)
    (hb : (s.gpr .r9).toNat + 2 ^ 64 * (s.gpr .r10).toNat + 2 ^ 64 * (s.gpr a).toNat ≤ 2 ^ 128) :
    WP isa (.block (linTermTop a mk)) s fun t =>
      ((t.gpr .r9).toNat + 2 ^ 64 * (t.gpr .r10).toNat =
        (s.gpr .r9).toNat + 2 ^ 64 * (s.gpr .r10).toNat + (s.gpr a).toNat * (s.gpr mk).toNat ∧
        t.mem = s.mem) ∧ Keep [.r0, .r4, .r9, .r10] s t := by
  obtain hwl := (s.gpr mk).isLt
  obtain hml : (s.gpr a).toNat * (s.gpr mk).toNat ≤ (s.gpr a).toNat * (2 ^ 64 - 1) :=
    Nat.mul_le_mul_left _ (by omega)
  rw [Nat.mul_sub, Nat.mul_one] at hml
  obtain hp := Nat.mul_lt_mul'' (s.gpr a).isLt hwl
  rcases ham with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine WP.keep [.r0, .r4, .r9, .r10] ?_ rfl
    prun [linTermTop, RegUpd.gpr_writeCarry, RegUpd.ca_writeCarry, RegUpd.ca_write, RegUpd.mem_writeCarry,
      exec_mulhu, exec_addc, exec_adde]
    exact acc_arith _ _ _ _ (BitVec.toNat_mul _ _) (by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega))
      (by omega)
  · refine WP.keep [.r0, .r4, .r9, .r10] ?_ rfl
    prun [linTermTop, RegUpd.gpr_writeCarry, RegUpd.ca_writeCarry, RegUpd.ca_write, RegUpd.mem_writeCarry,
      exec_mulhu, exec_addc, exec_adde]
    exact acc_arith _ _ _ _ (BitVec.toNat_mul _ _) (by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega))
      (by omega)

/-- `[T] = r9`, `r9 = r10`, `r10 = 0`. -/
theorem linOut_ok {s : State} {base : Addr} {size : Nat} (hs : Ws s base size) (h3 : s.gpr .r3 = off base 0)
    {T : Nat} (hT4 : T % 4 = 0) (hT : T + 8 ≤ size) :
    WP isa (.block (linOut T)) s fun t =>
      (t.mem = s.mem.writeW (off base T) (s.gpr .r9) ∧ t.gpr .r9 = s.gpr .r10 ∧ t.gpr .r10 = 0) ∧
        Keep [.r9, .r10] s t := by
  refine WP.keep [.r9, .r10] ?_ rfl
  wsrun [linOut, stw (base := base) (size := size), hs, h3, hT4, hT, mov, BitVec.or_self]
  rfl

/-! ## Columns -/

/-- A column: `[T'] + 2^64 r9' = r9 + |w| X + |w'| Y` for `X`, `Y` the terms'
words `⊕` the masks; `r10` stays zero. -/
theorem linCol_ok {s : State} {base : Addr} {size : Nat} (hs : Ws s base size) (h3 : s.gpr .r3 = off base 0)
    {T x y i : Nat} (hT4 : T % 4 = 0) (hx4 : x % 4 = 0) (hy4 : y % 4 = 0) (hx : x + 8 * i + 8 ≤ size)
    (hy : y + 8 * i + 8 ≤ size) (hT : T + 8 * i + 8 ≤ size) (h10 : s.gpr .r10 = 0)
    (ha : (s.gpr .r5).toNat ≤ 2 ^ 62) (hb : (s.gpr .r7).toNat ≤ 2 ^ 62) :
    WP isa (.block (linCol T x y i)) s fun t =>
      ((word t.mem base (T + 8 * i)).toNat + 2 ^ 64 * (t.gpr .r9).toNat =
        (s.gpr .r9).toNat + (s.gpr .r5).toNat * xorV s.mem base (x + 8 * i) (s.gpr .r6) +
          (s.gpr .r7).toNat * xorV s.mem base (y + 8 * i) (s.gpr .r8) ∧
        t.gpr .r10 = 0 ∧ Outside base (T + 8 * i) 8 s.mem t.mem) ∧ Keep [.r0, .r4, .r9, .r10] s t := by
  have hsm := hs.small
  rw [linCol, List.append_assoc, WP.block_append_iff]
  obtain hr9 := (s.gpr .r9).isLt
  obtain z : (s.gpr .r10).toNat = 0 := by rw [h10]; rfl
  refine WP.mono (linTerm_ok hs h3 (Or.inl ⟨rfl, rfl⟩) (x := x + 8 * i) (by omega) hx (by rw [z]; omega))
    fun s₁ ⟨⟨e₁, m₁⟩, k₁⟩ => ?_
  rw [z, Nat.mul_zero, Nat.add_zero] at e₁
  obtain hXl : xorV s.mem base (x + 8 * i) (s.gpr .r6) < 2 ^ 64 := BitVec.isLt _
  obtain hYl : xorV s.mem base (y + 8 * i) (s.gpr .r8) < 2 ^ 64 := BitVec.isLt _
  obtain hmX : (s.gpr .r5).toNat * xorV s.mem base (x + 8 * i) (s.gpr .r6) ≤ 2 ^ 62 * (2 ^ 64 - 1) :=
    Nat.mul_le_mul ha (by omega)
  obtain hmY : (s.gpr .r7).toNat * xorV s.mem base (y + 8 * i) (s.gpr .r8) ≤ 2 ^ 62 * (2 ^ 64 - 1) :=
    Nat.mul_le_mul hb (by omega)
  obtain g7 : s₁.gpr .r7 = s.gpr .r7 := k₁.gpr _ (by decide)
  obtain g8 : s₁.gpr .r8 = s.gpr .r8 := k₁.gpr _ (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (linTerm_ok (k₁.kp.ws hs) (by rw [k₁.gpr .r3 (by decide), h3]) (Or.inr ⟨rfl, rfl⟩)
    (x := y + 8 * i) (by omega) hy (by rw [e₁, g7]; omega)) fun s₂ ⟨⟨e₂, m₂⟩, k₂⟩ => ?_
  refine WP.mono (linOut_ok ((k₁.kp.ws hs).of_wr k₂.wr) (by rw [k₂.gpr .r3 (by decide), k₁.gpr .r3 (by decide), h3])
    (T := T + 8 * i) (by omega) hT) fun t ⟨⟨mt, e9, e10⟩, kt⟩ => ⟨⟨?_, e10, ?_⟩, ?_⟩
  · have hsum : (s₂.gpr .r9).toNat + 2 ^ 64 * (s₂.gpr .r10).toNat =
        (s.gpr .r9).toNat + (s.gpr .r5).toNat * xorV s.mem base (x + 8 * i) (s.gpr .r6) +
          (s.gpr .r7).toNat * xorV s.mem base (y + 8 * i) (s.gpr .r8) := by
      rw [e₂, e₁, g7, g8, m₁]
    rw [mt, Proof.Mont.word_writeW_self, e9, hsum]
  · rw [mt, m₂, m₁]; exact Proof.Mont.writeW_outside _ _ _ (by omega)
  · exact (k₁.trans' (k₂.mono (by decide))).trans' (kt.mono (by decide))

/-- The column past the numbers' words: `[T'] + 2^64 r9' = r9 + |w| M + |w'| M'`. -/
theorem linColTop_ok {s : State} {base : Addr} {size : Nat} (hs : Ws s base size) (h3 : s.gpr .r3 = off base 0)
    {T k : Nat} (hT4 : T % 4 = 0) (hT : T + 8 * k + 8 ≤ size) (h10 : s.gpr .r10 = 0)
    (ha : (s.gpr .r5).toNat ≤ 2 ^ 62) (hb : (s.gpr .r7).toNat ≤ 2 ^ 62) :
    WP isa (.block (linColTop T k)) s fun t =>
      ((word t.mem base (T + 8 * k)).toNat + 2 ^ 64 * (t.gpr .r9).toNat =
        (s.gpr .r9).toNat + (s.gpr .r5).toNat * (s.gpr .r6).toNat + (s.gpr .r7).toNat * (s.gpr .r8).toNat ∧
        t.gpr .r10 = 0 ∧ Outside base (T + 8 * k) 8 s.mem t.mem) ∧ Keep [.r0, .r4, .r9, .r10] s t := by
  have hsm := hs.small
  rw [linColTop, List.append_assoc, WP.block_append_iff]
  obtain hr9 := (s.gpr .r9).isLt
  obtain z : (s.gpr .r10).toNat = 0 := by rw [h10]; rfl
  refine WP.mono (linTermTop_ok s (Or.inl ⟨rfl, rfl⟩) (by rw [z]; omega)) fun s₁ ⟨⟨e₁, m₁⟩, k₁⟩ => ?_
  rw [z, Nat.mul_zero, Nat.add_zero] at e₁
  obtain hXl := (s.gpr .r6).isLt
  obtain hYl := (s.gpr .r8).isLt
  obtain hmX : (s.gpr .r5).toNat * (s.gpr .r6).toNat ≤ 2 ^ 62 * (2 ^ 64 - 1) := Nat.mul_le_mul ha (by omega)
  obtain hmY : (s.gpr .r7).toNat * (s.gpr .r8).toNat ≤ 2 ^ 62 * (2 ^ 64 - 1) := Nat.mul_le_mul hb (by omega)
  obtain g7 : s₁.gpr .r7 = s.gpr .r7 := k₁.gpr _ (by decide)
  obtain g8 : s₁.gpr .r8 = s.gpr .r8 := k₁.gpr _ (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (linTermTop_ok s₁ (Or.inr ⟨rfl, rfl⟩) (by rw [e₁, g7]; omega)) fun s₂ ⟨⟨e₂, m₂⟩, k₂⟩ => ?_
  refine WP.mono (linOut_ok ((k₁.kp.ws hs).of_wr k₂.wr) (by rw [k₂.gpr .r3 (by decide), k₁.gpr .r3 (by decide), h3])
    (T := T + 8 * k) (by omega) hT) fun t ⟨⟨mt, e9, e10⟩, kt⟩ => ⟨⟨?_, e10, ?_⟩, ?_⟩
  · rw [mt, Proof.Mont.word_writeW_self, e9, e₂, e₁, g7, g8]
  · rw [mt, m₂, m₁]; exact Proof.Mont.writeW_outside _ _ _ (by omega)
  · exact (k₁.trans' (k₂.mono (by decide))).trans' (kt.mono (by decide))

/-- `[x …] ⊕ M` over `i` words, as a number. -/
def xorSum (m : Mem) (base : Addr) (x : Nat) (M : BitVec 64) : Nat → Nat
  | 0 => 0
  | i + 1 => xorSum m base x M i + 2 ^ (64 * i) * xorV m base (x + 8 * i) M

/-- Columns `0 … i - 1`: `[T …] + 2^(64 i) r9' = r9 + |w| (X ⊕ M) + |w'| (Y ⊕ M')`. -/
theorem linCols_ok {base : Addr} {size T x y : Nat} (hT4 : T % 4 = 0) (hx4 : x % 4 = 0) (hy4 : y % 4 = 0) :
    ∀ (i : Nat) {s : State}, Ws s base size → s.gpr .r3 = off base 0 → x + 8 * i ≤ size → y + 8 * i ≤ size →
      T + 8 * i ≤ size → (T + 8 * i ≤ x ∨ x + 8 * i ≤ T) → (T + 8 * i ≤ y ∨ y + 8 * i ≤ T) →
      s.gpr .r10 = 0 → (s.gpr .r5).toNat ≤ 2 ^ 62 → (s.gpr .r7).toNat ≤ 2 ^ 62 →
      WP isa (.block (linCols T x y i)) s fun t =>
        (wordsVal t.mem base T i + 2 ^ (64 * i) * (t.gpr .r9).toNat =
          (s.gpr .r9).toNat + (s.gpr .r5).toNat * xorSum s.mem base x (s.gpr .r6) i +
            (s.gpr .r7).toNat * xorSum s.mem base y (s.gpr .r8) i ∧
          t.gpr .r10 = 0 ∧ Outside base T (8 * i) s.mem t.mem) ∧ Keep [.r0, .r4, .r9, .r10] s t
  | 0, s, _, _, _, _, _, _, _, h10, _, _ => WP.block_nil ⟨⟨by simp [wordsVal, xorSum], h10,
      Outside.refl _ _ _ _⟩, Keep.refl _ _⟩
  | i + 1, s, hs, h3, hx, hy, hT, hTx, hTy, h10, ha, hb => by
    have hsm := hs.small
    rw [linCols, WP.block_append_iff]
    refine WP.mono (linCols_ok hT4 hx4 hy4 i hs h3 (by omega) (by omega) (by omega) (by omega) (by omega)
      h10 ha hb) fun s₁ ⟨⟨e₁, z₁, O₁⟩, k₁⟩ => ?_
    obtain g5 : s₁.gpr .r5 = s.gpr .r5 := k₁.gpr _ (by decide)
    obtain g6 : s₁.gpr .r6 = s.gpr .r6 := k₁.gpr _ (by decide)
    obtain g7 : s₁.gpr .r7 = s.gpr .r7 := k₁.gpr _ (by decide)
    obtain g8 : s₁.gpr .r8 = s.gpr .r8 := k₁.gpr _ (by decide)
    refine WP.mono (linCol_ok (k₁.kp.ws hs) (by rw [k₁.gpr .r3 (by decide), h3]) (T := T) (x := x) (y := y) (i := i)
      hT4 hx4 hy4 (by omega) (by omega) (by omega) z₁ (by rw [g5]; exact ha) (by rw [g7]; exact hb))
      fun t ⟨⟨e₂, z₂, O₂⟩, k₂⟩ => ⟨⟨?_, z₂, fun a ha' => by
          rw [O₂ a (by omega), O₁ a (by omega)]⟩, k₁.trans' k₂⟩
    obtain wx : xorV s₁.mem base (x + 8 * i) (s.gpr .r6) = xorV s.mem base (x + 8 * i) (s.gpr .r6) := by
      simp only [xorV]; rw [O₁.word (by omega) (by omega)]
    obtain wy : xorV s₁.mem base (y + 8 * i) (s.gpr .r8) = xorV s.mem base (y + 8 * i) (s.gpr .r8) := by
      simp only [xorV]; rw [O₁.word (by omega) (by omega)]
    obtain wT : wordsVal t.mem base T i = wordsVal s₁.mem base T i := O₂.wordsVal (by omega) (by omega)
    rw [g5, g6, g7, g8, wx, wy] at e₂
    rw [Proof.Mont.wordsVal_succ_top, wT, Proof.Mont.pow64_succ]
    simp only [xorSum]
    generalize 2 ^ (64 * i) = P at *
    generalize (word t.mem base (T + 8 * i)).toNat = W at *
    generalize (s.gpr .r5).toNat = A at *
    generalize (s.gpr .r7).toNat = B at *
    grind

/-- With a zero mask, `X ⊕ M = X`. -/
theorem xorSum_zero (m : Mem) (base : Addr) (x : Nat) : ∀ k, xorSum m base x 0 k = wordsVal m base x k
  | 0 => rfl
  | k + 1 => by
    rw [xorSum, xorSum_zero m base x k, Proof.Mont.wordsVal_succ_top, xorV, xz64]

/-- With an all-ones mask, `X ⊕ M = 2^(64 k) - 1 - X`. -/
theorem xorSum_ones (m : Mem) (base : Addr) (x : Nat) :
    ∀ k, xorSum m base x (BitVec.allOnes 64) k + wordsVal m base x k + 1 = 2 ^ (64 * k)
  | 0 => rfl
  | k + 1 => by
    obtain ih := xorSum_ones m base x k
    obtain hw : xorV m base (x + 8 * k) (BitVec.allOnes 64) + (word m base (x + 8 * k)).toNat = 2 ^ 64 - 1 := by
      rw [xorV, BitVec.xor_allOnes, BitVec.toNat_not]
      have := (word m base (x + 8 * k)).isLt; omega
    rw [xorSum, Proof.Mont.wordsVal_succ_top, Proof.Mont.pow64_succ]
    generalize 2 ^ (64 * k) = P at *
    generalize xorV m base (x + 8 * k) (BitVec.allOnes 64) = A at *
    generalize (word m base (x + 8 * k)).toNat = B at *
    have : P * A + P * B = P * (2 ^ 64 - 1) := by rw [← Nat.mul_add, hw]
    rw [Nat.mul_sub, Nat.mul_one] at this
    obtain hP : P ≤ P * 2 ^ 64 := Nat.le_mul_of_pos_right _ (by decide)
    have : 2 ^ 64 * P = P * 2 ^ 64 := Nat.mul_comm _ _
    omega

/-- One side of the sum: `(|w| & M) + |w| (X ⊕ M) ≡ w X` modulo `Q`, for
`X ⊕ M = X` with `M = 0` and `Q - 1 - X` with `M` all ones. -/
theorem side_cong {w : BitVec 64} {X S Q : Nat} (h0 : smask w = 0 → S = X)
    (h1 : smask w = BitVec.allOnes 64 → S + X + 1 = Q) :
    ∃ j : Int, ((masked (smask w) (absW w).toNat + (absW w).toNat * S : Nat) : Int) =
      w.toInt * X + j * Q := by
  obtain ht := Divstep.toInt_sgn w
  obtain hv := smask_toNat w
  obtain ha := absW_toNat w
  unfold sgnW at hv
  have hw := w.isLt
  by_cases h : 2 ^ 63 ≤ w.toNat
  · have e : smask w = BitVec.allOnes 64 :=
      BitVec.eq_of_toNat_eq (by rw [hv, BitVec.toNat_allOnes, ite_eq_left_of_eq_true _ _ (eq_true h)])
    obtain hS := h1 e
    simp only [h, ↓reduceIte] at ht
    refine ⟨(absW w).toNat, ?_⟩
    simp only [masked, e, ↓reduceIte]
    obtain hA : ((absW w).toNat : Int) = -w.toInt := by rw [ha]; omega
    obtain hS' : (S : Int) = Q - 1 - X := by omega
    push_cast
    rw [hS', hA]
    ring
  · have e : smask w = 0 := BitVec.eq_of_toNat_eq (by rw [hv, ite_eq_right_of_eq_false _ _ (eq_false h)]; rfl)
    obtain hS := h0 e
    simp only [h, ↓reduceIte] at ht
    refine ⟨0, ?_⟩
    simp only [masked, e, show (0 : BitVec 64) ≠ BitVec.allOnes 64 by decide, ↓reduceIte]
    obtain hA : ((absW w).toNat : Int) = w.toInt := by rw [ha]; omega
    push_cast
    rw [hS, hA]
    ring

/-! ## The combination -/

/-- `[T] = [w] [x] + [w'] [y]` modulo `2^(64 K)` (`k ≤ K ≤ k + 1`), for `|[w]|`, `|[w']| ≤ 2^62`. -/
theorem linR_ok {s : State} {base : Addr} {size : Nat} (hs : Ws s base size) (h3 : s.gpr .r3 = off base 0)
    {w w' T x y k K : Nat} (hkK : k ≤ K) (hk' : K ≤ k + 1) (hw4 : w % 4 = 0) (hw'4 : w' % 4 = 0)
    (hT4 : T % 4 = 0) (hx4 : x % 4 = 0) (hy4 : y % 4 = 0) (hw : w + 8 ≤ size) (hw' : w' + 8 ≤ size)
    (hx : x + 8 * k ≤ size) (hy : y + 8 * k ≤ size) (hT : T + 8 * K ≤ size)
    (hTx : T + 8 * K ≤ x ∨ x + 8 * k ≤ T) (hTy : T + 8 * K ≤ y ∨ y + 8 * k ≤ T)
    (hu : (word s.mem base w).toInt.natAbs ≤ 2 ^ 62) (hv : (word s.mem base w').toInt.natAbs ≤ 2 ^ 62) :
    WP isa (.block (linR w w' T x y k K)) s fun t =>
      ((wordsVal t.mem base T K : Int) % ((2 ^ (64 * K) : Nat) : Int) =
        ((word s.mem base w).toInt * wordsVal s.mem base x k + (word s.mem base w').toInt * wordsVal s.mem base y k) %
          ((2 ^ (64 * K) : Nat) : Int) ∧ Outside base T (8 * K) s.mem t.mem) ∧
        Keep [.r0, .r4, .r5, .r6, .r7, .r8, .r9, .r10] s t := by
  have hsm := hs.small
  rw [linR, List.append_assoc, List.append_assoc, List.append_assoc, WP.block_append_iff]
  refine WP.mono (absMask_ok hs h3 hw4 hw (Or.inl ⟨rfl, rfl⟩)) fun s₁ ⟨⟨a₁, m₁, me₁⟩, k₁⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (absMask_ok (k₁.kp.ws hs) (by rw [k₁.gpr .r3 (by decide), h3]) hw'4 hw'
    (Or.inr ⟨rfl, rfl⟩)) fun s₂ ⟨⟨a₂, m₂, me₂⟩, k₂⟩ => ?_
  rw [me₁] at a₂ m₂
  obtain c₂ : s₂.gpr .r5 = absW (word s.mem base w) := by rw [k₂.gpr _ (by decide), a₁]
  obtain d₂ : s₂.gpr .r6 = smask (word s.mem base w) := by rw [k₂.gpr _ (by decide), m₁]
  obtain mem₂ : s₂.mem = s.mem := by rw [me₂, me₁]
  obtain bA : (absW (word s.mem base w)).toNat ≤ 2 ^ 62 := by rw [absW_toNat]; exact hu
  obtain bB : (absW (word s.mem base w')).toNat ≤ 2 ^ 62 := by rw [absW_toNat]; exact hv
  obtain hs₂ : Ws s₂ base size := k₂.kp.ws (k₁.kp.ws hs)
  obtain h3₂ : s₂.gpr .r3 = off base 0 := by rw [k₂.gpr .r3 (by decide), k₁.gpr .r3 (by decide), h3]
  rw [WP.block_append_iff]
  refine WP.mono (linInit_ok s₂ (by rw [d₂]; exact smask_isMask _) (by rw [m₂]; exact smask_isMask _)
    (by rw [c₂]; exact bA) (by rw [a₂]; exact bB)) fun s₃ ⟨⟨e₃, z₃, mem₃⟩, k₃⟩ => ?_
  obtain c₃ : s₃.gpr .r5 = absW (word s.mem base w) := by rw [k₃.gpr _ (by decide), c₂]
  obtain d₃ : s₃.gpr .r6 = smask (word s.mem base w) := by rw [k₃.gpr _ (by decide), d₂]
  obtain b₃ : s₃.gpr .r7 = absW (word s.mem base w') := by rw [k₃.gpr _ (by decide), a₂]
  obtain f₃ : s₃.gpr .r8 = smask (word s.mem base w') := by rw [k₃.gpr _ (by decide), m₂]
  rw [c₂, a₂, d₂, m₂] at e₃
  rw [WP.block_append_iff]
  refine WP.mono (linCols_ok (T := T) (x := x) (y := y) hT4 hx4 hy4 k (k₃.kp.ws hs₂)
    (by rw [k₃.gpr .r3 (by decide), h3₂]) hx hy (by omega) (by omega) (by omega) z₃ (by rw [c₃]; exact bA)
    (by rw [b₃]; exact bB)) fun s₄ ⟨⟨e₄, z₄, O₄⟩, k₄⟩ => ?_
  rw [c₃, b₃, d₃, f₃, mem₃, mem₂, e₃] at e₄
  have zx : smask (word s.mem base w) = 0 →
      xorSum s.mem base x (smask (word s.mem base w)) k = wordsVal s.mem base x k := fun h => by
    rw [h]; exact xorSum_zero s.mem base x k
  have zy : smask (word s.mem base w') = 0 →
      xorSum s.mem base y (smask (word s.mem base w')) k = wordsVal s.mem base y k := fun h => by
    rw [h]; exact xorSum_zero s.mem base y k
  obtain hallv : (BitVec.allOnes 64 : BitVec 64).toNat = 2 ^ 64 - 1 := BitVec.toNat_allOnes
  -- The result, from the sum and the carry out `R`.
  obtain fin : ∀ {t : State} {R : Nat} (Sx Sy : Nat),
      wordsVal t.mem base T K + 2 ^ (64 * K) * R =
        masked (smask (word s.mem base w)) (absW (word s.mem base w)).toNat +
          masked (smask (word s.mem base w')) (absW (word s.mem base w')).toNat +
          (absW (word s.mem base w)).toNat * Sx + (absW (word s.mem base w')).toNat * Sy →
      (smask (word s.mem base w) = 0 → Sx = wordsVal s.mem base x k) →
      (smask (word s.mem base w) = BitVec.allOnes 64 → Sx + wordsVal s.mem base x k + 1 = 2 ^ (64 * K)) →
      (smask (word s.mem base w') = 0 → Sy = wordsVal s.mem base y k) →
      (smask (word s.mem base w') = BitVec.allOnes 64 → Sy + wordsVal s.mem base y k + 1 = 2 ^ (64 * K)) →
      (wordsVal t.mem base T K : Int) % ((2 ^ (64 * K) : Nat) : Int) =
        ((word s.mem base w).toInt * wordsVal s.mem base x k + (word s.mem base w').toInt * wordsVal s.mem base y k) %
          ((2 ^ (64 * K) : Nat) : Int) := by
    intro t R Sx Sy hsum h0 h1 h0' h1'
    obtain ⟨j₁, e₁⟩ := side_cong h0 h1
    obtain ⟨j₂, e₂⟩ := side_cong h0' h1'
    obtain hI := congrArg (Nat.cast : Nat → Int) hsum
    push_cast at hI e₁ e₂
    have : (wordsVal t.mem base T K : Int) = (word s.mem base w).toInt * wordsVal s.mem base x k +
        (word s.mem base w').toInt * wordsVal s.mem base y k + (j₁ + j₂ - R) * ((2 ^ (64 * K) : Nat) : Int) := by
      push_cast; linear_combination hI + e₁ + e₂
    rw [this, Int.add_mul_emod_self_right]
  obtain kk : Keep [.r0, .r4, .r5, .r6, .r7, .r8, .r9, .r10] s s₄ :=
    (((k₁.mono (by decide)).trans' (k₂.mono (by decide))).trans' (k₃.mono (by decide))).trans' (k₄.mono (by decide))
  by_cases hk : k < K
  · obtain eK : K = k + 1 := by omega
    simp only [hk, ↓reduceIte]
    refine WP.mono (linColTop_ok (k₄.kp.ws (k₃.kp.ws hs₂)) (by rw [k₄.gpr .r3 (by decide), k₃.gpr .r3 (by decide), h3₂])
      (T := T) (k := k) hT4 (by omega) z₄ (by rw [k₄.gpr _ (by decide), c₃]; exact bA)
      (by rw [k₄.gpr _ (by decide), b₃]; exact bB)) fun t ⟨⟨e₅, _, O₅⟩, k₅⟩ => ⟨⟨?_, ?_⟩, kk.trans' (k₅.mono (by decide))⟩
    · rw [k₄.gpr .r5 (by decide), k₄.gpr .r6 (by decide), k₄.gpr .r7 (by decide), k₄.gpr .r8 (by decide),
        c₃, d₃, b₃, f₃] at e₅
      obtain wT : wordsVal t.mem base T k = wordsVal s₄.mem base T k := O₅.wordsVal (by omega) (by omega)
      refine fin (R := (t.gpr .r9).toNat)
        (xorSum s.mem base x (smask (word s.mem base w)) k + 2 ^ (64 * k) * (smask (word s.mem base w)).toNat)
        (xorSum s.mem base y (smask (word s.mem base w')) k + 2 ^ (64 * k) * (smask (word s.mem base w')).toNat)
        ?_ ?_ ?_ ?_ ?_
      · rw [eK, Proof.Mont.wordsVal_succ_top, wT, Proof.Mont.pow64_succ]
        generalize 2 ^ (64 * k) = P at e₄ e₅ ⊢
        grind
      · intro h; rw [zx h, h]; simp
      · intro h; rw [h, hallv, eK, Proof.Mont.pow64_succ]; have := xorSum_ones s.mem base x k
        generalize 2 ^ (64 * k) = P at this ⊢
        rw [Nat.mul_sub, Nat.mul_one]
        obtain hP : P ≤ P * 2 ^ 64 := Nat.le_mul_of_pos_right _ (by decide)
        have : 2 ^ 64 * P = P * 2 ^ 64 := Nat.mul_comm _ _
        omega
      · intro h; rw [zy h, h]; simp
      · intro h; rw [h, hallv, eK, Proof.Mont.pow64_succ]; have := xorSum_ones s.mem base y k
        generalize 2 ^ (64 * k) = P at this ⊢
        rw [Nat.mul_sub, Nat.mul_one]
        obtain hP : P ≤ P * 2 ^ 64 := Nat.le_mul_of_pos_right _ (by decide)
        have : 2 ^ 64 * P = P * 2 ^ 64 := Nat.mul_comm _ _
        omega
    · rw [← mem₂, ← mem₃]
      exact (O₄.mono (le_refl _) (by omega)).trans (O₅.mono (by omega) (by omega))
  · have eK : K = k := by omega
    simp only [hk, ↓reduceIte]
    refine WP.block_nil ⟨⟨?_, ?_⟩, kk⟩
    · subst eK
      refine fin (R := (s₄.gpr .r9).toNat) (xorSum s.mem base x (smask (word s.mem base w)) K)
        (xorSum s.mem base y (smask (word s.mem base w')) K) (by rw [e₄]) zx ?_ zy ?_
      · intro h; rw [h]; exact xorSum_ones s.mem base x K
      · intro h; rw [h]; exact xorSum_ones s.mem base y K
    · rw [← mem₂, ← mem₃, eK]; exact O₄

end VG.Proof.Weierstrass.PPC64LE
