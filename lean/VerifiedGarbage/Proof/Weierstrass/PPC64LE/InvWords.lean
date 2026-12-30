module
-- separate module: the inverse's proof is split in a chain of modules, so that a change rebuilds only the modules after it

public import VerifiedGarbage.Proof.Weierstrass.PPC64LE.InvPacked
public import VerifiedGarbage.Proof.Weierstrass.InvMask
public import VerifiedGarbage.Proof.Weierstrass.Unch
public import VerifiedGarbage.Proof.Divstep.Tc
public import VerifiedGarbage.Proof.Divstep.BatchS
import VerifiedGarbage.Proof.Divstep.TcS
import VerifiedGarbage.Proof.Weierstrass.PPC64LE.Copy
import VerifiedGarbage.Proof.Mont.PPC64LE.Step
import VerifiedGarbage.Proof.Bignum.PPC64LE.Run
import VerifiedGarbage.Proof.Framework.PPC64LE.Exec
import VerifiedGarbage.Proof.Framework.PPC64LE.Carry
import VerifiedGarbage.Proof.Framework.PPC64LE.MovImm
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

/-- `ld t, d(r)`, with `r` at `Y` bytes into the working space, for `wsrun`. -/
theorem ldwAt {base : Addr} {size : Nat} {s : State} {t r : Reg} {Y d : Nat} (hs : Ws s base size)
    (hr : s.gpr r = off base Y) (hr0 : r ≠ .r0) (hd4 : d % 4 = 0) (hd : Y + d + 8 ≤ size) :
    exec (.load .d t r d) s = some (s.write t (word s.mem base (Y + d))) :=
  ld_ok hs hr hr0 hd4 hd

/-- `a = |[w]|` and `mk` the mask of its sign, for `w` at `r11`, `W` bytes into the working space. -/
theorem absMask_ok {s : State} {base : Addr} {size : Nat} (hs : Ws s base size) {W : Nat}
    (h11 : s.gpr .r11 = off base W) {w : Nat} (hw4 : w % 4 = 0) (hw : W + w + 8 ≤ size) {a mk : Reg}
    (ham : a = .r5 ∧ mk = .r6 ∨ a = .r7 ∧ mk = .r8) :
    WP isa (.block (absMask .r11 w a mk)) s fun t =>
      (t.gpr a = absW (word s.mem base (W + w)) ∧ t.gpr mk = smask (word s.mem base (W + w)) ∧ t.mem = s.mem) ∧
        Keep [.r0, a, mk] s t := by
  have n0 : Reg.r11 ≠ .r0 := by decide
  rcases ham with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine WP.keep [.r0, .r5, .r6] ?_ rfl
    wsrun [absMask, ldwAt (base := base) (size := size) (Y := W), hs, h11, hw4, hw, n0]
    first | exact ⟨rfl, rfl⟩ | rfl | exact ⟨rfl, rfl, rfl⟩
  · refine WP.keep [.r0, .r7, .r8] ?_ rfl
    wsrun [absMask, ldwAt (base := base) (size := size) (Y := W), hs, h11, hw4, hw, n0]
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

/-- `r9, r10 += a · ([x] ⊕ M)`, for `x` at `r12`, `Y` bytes into the working space. -/
theorem linTerm_ok {s : State} {base : Addr} {size : Nat} (hs : Ws s base size) {Y : Nat}
    (h12 : s.gpr .r12 = off base Y)
    {a mk : Reg} (ham : a = .r5 ∧ mk = .r6 ∨ a = .r7 ∧ mk = .r8) {x : Nat} (hx4 : x % 4 = 0) (hx : Y + x + 8 ≤ size)
    (hb : (s.gpr .r9).toNat + 2 ^ 64 * (s.gpr .r10).toNat + 2 ^ 64 * (s.gpr a).toNat ≤ 2 ^ 128) :
    WP isa (.block (linTerm a mk x)) s fun t =>
      ((t.gpr .r9).toNat + 2 ^ 64 * (t.gpr .r10).toNat =
        (s.gpr .r9).toNat + 2 ^ 64 * (s.gpr .r10).toNat + (s.gpr a).toNat * xorV s.mem base (Y + x) (s.gpr mk) ∧
        t.mem = s.mem) ∧ Keep [.r0, .r4, .r9, .r10] s t := by
  have n0 : Reg.r12 ≠ .r0 := by decide
  obtain hwl := (word s.mem base (Y + x) ^^^ s.gpr mk).isLt
  obtain hml : (s.gpr a).toNat * (word s.mem base (Y + x) ^^^ s.gpr mk).toNat ≤ (s.gpr a).toNat * (2 ^ 64 - 1) :=
    Nat.mul_le_mul_left _ (by omega)
  rw [Nat.mul_sub, Nat.mul_one] at hml
  obtain hp := Nat.mul_lt_mul'' (s.gpr a).isLt hwl
  rcases ham with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine WP.keep [.r0, .r4, .r9, .r10] ?_ rfl
    wsrun [linTerm, ldwAt (base := base) (size := size) (Y := Y), hs, h12, hx4, hx, n0, RegUpd.gpr_writeCarry, RegUpd.ca_writeCarry,
      RegUpd.ca_write, RegUpd.mem_writeCarry, exec_mulhu, exec_addc, exec_adde, xorV]
    exact acc_arith _ _ _ _ (BitVec.toNat_mul _ _) (by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega))
      (by omega)
  · refine WP.keep [.r0, .r4, .r9, .r10] ?_ rfl
    wsrun [linTerm, ldwAt (base := base) (size := size) (Y := Y), hs, h12, hx4, hx, n0, RegUpd.gpr_writeCarry, RegUpd.ca_writeCarry,
      RegUpd.ca_write, RegUpd.mem_writeCarry, exec_mulhu, exec_addc, exec_adde, xorV]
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
    {Y : Nat} (h12 : s.gpr .r12 = off base Y)
    {T x y i : Nat} (hT4 : T % 4 = 0) (hx4 : x % 4 = 0) (hy4 : y % 4 = 0) (hx : Y + (x + 8 * i) + 8 ≤ size)
    (hy : Y + (y + 8 * i) + 8 ≤ size) (hT : T + 8 * i + 8 ≤ size) (h10 : s.gpr .r10 = 0)
    (ha : (s.gpr .r5).toNat ≤ 2 ^ 62) (hb : (s.gpr .r7).toNat ≤ 2 ^ 62) :
    WP isa (.block (linCol T x y i)) s fun t =>
      ((word t.mem base (T + 8 * i)).toNat + 2 ^ 64 * (t.gpr .r9).toNat =
        (s.gpr .r9).toNat + (s.gpr .r5).toNat * xorV s.mem base (Y + (x + 8 * i)) (s.gpr .r6) +
          (s.gpr .r7).toNat * xorV s.mem base (Y + (y + 8 * i)) (s.gpr .r8) ∧
        t.gpr .r10 = 0 ∧ Outside base (T + 8 * i) 8 s.mem t.mem) ∧ Keep [.r0, .r4, .r9, .r10] s t := by
  have hsm := hs.small
  rw [linCol, List.append_assoc, WP.block_append_iff]
  obtain hr9 := (s.gpr .r9).isLt
  obtain z : (s.gpr .r10).toNat = 0 := by rw [h10]; rfl
  refine WP.mono (linTerm_ok hs h12 (Or.inl ⟨rfl, rfl⟩) (x := x + 8 * i) (by omega) hx (by rw [z]; omega))
    fun s₁ ⟨⟨e₁, m₁⟩, k₁⟩ => ?_
  rw [z, Nat.mul_zero, Nat.add_zero] at e₁
  obtain hXl : xorV s.mem base (Y + (x + 8 * i)) (s.gpr .r6) < 2 ^ 64 := BitVec.isLt _
  obtain hYl : xorV s.mem base (Y + (y + 8 * i)) (s.gpr .r8) < 2 ^ 64 := BitVec.isLt _
  obtain hmX : (s.gpr .r5).toNat * xorV s.mem base (Y + (x + 8 * i)) (s.gpr .r6) ≤ 2 ^ 62 * (2 ^ 64 - 1) :=
    Nat.mul_le_mul ha (by omega)
  obtain hmY : (s.gpr .r7).toNat * xorV s.mem base (Y + (y + 8 * i)) (s.gpr .r8) ≤ 2 ^ 62 * (2 ^ 64 - 1) :=
    Nat.mul_le_mul hb (by omega)
  obtain g7 : s₁.gpr .r7 = s.gpr .r7 := k₁.gpr _ (by decide)
  obtain g8 : s₁.gpr .r8 = s.gpr .r8 := k₁.gpr _ (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (linTerm_ok (k₁.kp.ws hs) (by rw [k₁.gpr .r12 (by decide), h12]) (Or.inr ⟨rfl, rfl⟩)
    (x := y + 8 * i) (by omega) hy (by rw [e₁, g7]; omega)) fun s₂ ⟨⟨e₂, m₂⟩, k₂⟩ => ?_
  refine WP.mono (linOut_ok ((k₁.kp.ws hs).of_wr k₂.wr) (by rw [k₂.gpr .r3 (by decide), k₁.gpr .r3 (by decide), h3])
    (T := T + 8 * i) (by omega) hT) fun t ⟨⟨mt, e9, e10⟩, kt⟩ => ⟨⟨?_, e10, ?_⟩, ?_⟩
  · have hsum : (s₂.gpr .r9).toNat + 2 ^ 64 * (s₂.gpr .r10).toNat =
        (s.gpr .r9).toNat + (s.gpr .r5).toNat * xorV s.mem base (Y + (x + 8 * i)) (s.gpr .r6) +
          (s.gpr .r7).toNat * xorV s.mem base (Y + (y + 8 * i)) (s.gpr .r8) := by
      rw [e₂, e₁, g7, g8, m₁]
    rw [mt, Proof.Mont.word_writeW_self, e9, hsum]
  · rw [mt, m₂, m₁]; exact Proof.Mont.writeW_outside _ _ _ (by omega)
  · exact (k₁.trans' (k₂.mono (by decide))).trans' (kt.mono (by decide))

/-- `[x …] ⊕ M` over `i` words, as a number. -/
def xorSum (m : Mem) (base : Addr) (x : Nat) (M : BitVec 64) : Nat → Nat
  | 0 => 0
  | i + 1 => xorSum m base x M i + 2 ^ (64 * i) * xorV m base (x + 8 * i) M

/-- Columns `0 … i - 1`: `[T …] + 2^(64 i) r9' = r9 + |w| (X ⊕ M) + |w'| (Y ⊕ M')`. -/
theorem linCols_ok {base : Addr} {size Y T x y : Nat} (hT4 : T % 4 = 0) (hx4 : x % 4 = 0) (hy4 : y % 4 = 0) :
    ∀ (i : Nat) {s : State}, Ws s base size → s.gpr .r3 = off base 0 → s.gpr .r12 = off base Y →
      Y + x + 8 * i ≤ size → Y + y + 8 * i ≤ size →
      T + 8 * i ≤ size → (T + 8 * i ≤ Y + x ∨ Y + x + 8 * i ≤ T) → (T + 8 * i ≤ Y + y ∨ Y + y + 8 * i ≤ T) →
      s.gpr .r10 = 0 → (s.gpr .r5).toNat ≤ 2 ^ 62 → (s.gpr .r7).toNat ≤ 2 ^ 62 →
      WP isa (.block (linCols T x y i)) s fun t =>
        (wordsVal t.mem base T i + 2 ^ (64 * i) * (t.gpr .r9).toNat =
          (s.gpr .r9).toNat + (s.gpr .r5).toNat * xorSum s.mem base (Y + x) (s.gpr .r6) i +
            (s.gpr .r7).toNat * xorSum s.mem base (Y + y) (s.gpr .r8) i ∧
          t.gpr .r10 = 0 ∧ Outside base T (8 * i) s.mem t.mem) ∧ Keep [.r0, .r4, .r9, .r10] s t
  | 0, s, _, _, _, _, _, _, _, _, h10, _, _ => WP.block_nil ⟨⟨by simp [wordsVal, xorSum], h10,
      Outside.refl _ _ _ _⟩, Keep.refl _ _⟩
  | i + 1, s, hs, h3, h12, hx, hy, hT, hTx, hTy, h10, ha, hb => by
    have hsm := hs.small
    rw [linCols, WP.block_append_iff]
    refine WP.mono (linCols_ok hT4 hx4 hy4 i hs h3 h12 (by omega) (by omega) (by omega) (by omega) (by omega)
      h10 ha hb) fun s₁ ⟨⟨e₁, z₁, O₁⟩, k₁⟩ => ?_
    obtain g5 : s₁.gpr .r5 = s.gpr .r5 := k₁.gpr _ (by decide)
    obtain g6 : s₁.gpr .r6 = s.gpr .r6 := k₁.gpr _ (by decide)
    obtain g7 : s₁.gpr .r7 = s.gpr .r7 := k₁.gpr _ (by decide)
    obtain g8 : s₁.gpr .r8 = s.gpr .r8 := k₁.gpr _ (by decide)
    refine WP.mono (linCol_ok (k₁.kp.ws hs) (by rw [k₁.gpr .r3 (by decide), h3])
      (Y := Y) (by rw [k₁.gpr .r12 (by decide), h12]) (T := T) (x := x) (y := y) (i := i)
      hT4 hx4 hy4 (by omega) (by omega) (by omega) z₁ (by rw [g5]; exact ha) (by rw [g7]; exact hb))
      fun t ⟨⟨e₂, z₂, O₂⟩, k₂⟩ => ⟨⟨?_, z₂, fun a ha' => by
          rw [O₂ a (by omega), O₁ a (by omega)]⟩, k₁.trans' k₂⟩
    obtain wx : xorV s₁.mem base (Y + (x + 8 * i)) (s.gpr .r6) = xorV s.mem base (Y + (x + 8 * i)) (s.gpr .r6) := by
      simp only [xorV]; rw [O₁.word (by omega) (by omega)]
    obtain wy : xorV s₁.mem base (Y + (y + 8 * i)) (s.gpr .r8) = xorV s.mem base (Y + (y + 8 * i)) (s.gpr .r8) := by
      simp only [xorV]; rw [O₁.word (by omega) (by omega)]
    obtain wT : wordsVal t.mem base T i = wordsVal s₁.mem base T i := O₂.wordsVal (by omega) (by omega)
    rw [g5, g6, g7, g8, wx, wy] at e₂
    rw [Proof.Mont.wordsVal_succ_top, wT, Proof.Mont.pow64_succ]
    simp only [xorSum, Nat.add_assoc Y]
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

/-- `[T] = [w] [x] + [w'] [y]` modulo `2^(64 k)`, for `|[w]|`, `|[w']| ≤ 2^62`, the
coefficients at `r11` (`W` bytes into the working space) and the numbers at `r12` (`Y`). -/
theorem linR_ok {s : State} {base : Addr} {size : Nat} (hs : Ws s base size) (h3 : s.gpr .r3 = off base 0)
    {W Y : Nat} (h11 : s.gpr .r11 = off base W) (h12 : s.gpr .r12 = off base Y)
    {w w' T x y k : Nat} (hw4 : w % 4 = 0) (hw'4 : w' % 4 = 0)
    (hT4 : T % 4 = 0) (hx4 : x % 4 = 0) (hy4 : y % 4 = 0) (hw : W + w + 8 ≤ size) (hw' : W + w' + 8 ≤ size)
    (hx : Y + x + 8 * k ≤ size) (hy : Y + y + 8 * k ≤ size) (hT : T + 8 * k ≤ size)
    (hTx : T + 8 * k ≤ Y + x ∨ Y + x + 8 * k ≤ T) (hTy : T + 8 * k ≤ Y + y ∨ Y + y + 8 * k ≤ T)
    (hu : (word s.mem base (W + w)).toInt.natAbs ≤ 2 ^ 62) (hv : (word s.mem base (W + w')).toInt.natAbs ≤ 2 ^ 62) :
    WP isa (.block (linR w w' T x y k)) s fun t =>
      ((wordsVal t.mem base T k : Int) % ((2 ^ (64 * k) : Nat) : Int) =
        ((word s.mem base (W + w)).toInt * wordsVal s.mem base (Y + x) k + (word s.mem base (W + w')).toInt * wordsVal s.mem base (Y + y) k) %
          ((2 ^ (64 * k) : Nat) : Int) ∧ Outside base T (8 * k) s.mem t.mem) ∧
        Keep [.r0, .r4, .r5, .r6, .r7, .r8, .r9, .r10] s t := by
  have hsm := hs.small
  rw [linR, List.append_assoc, List.append_assoc, WP.block_append_iff]
  refine WP.mono (absMask_ok hs h11 hw4 hw (Or.inl ⟨rfl, rfl⟩)) fun s₁ ⟨⟨a₁, m₁, me₁⟩, k₁⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (absMask_ok (k₁.kp.ws hs) (by rw [k₁.gpr .r11 (by decide), h11]) hw'4 hw'
    (Or.inr ⟨rfl, rfl⟩)) fun s₂ ⟨⟨a₂, m₂, me₂⟩, k₂⟩ => ?_
  rw [me₁] at a₂ m₂
  obtain c₂ : s₂.gpr .r5 = absW (word s.mem base (W + w)) := by rw [k₂.gpr _ (by decide), a₁]
  obtain d₂ : s₂.gpr .r6 = smask (word s.mem base (W + w)) := by rw [k₂.gpr _ (by decide), m₁]
  obtain mem₂ : s₂.mem = s.mem := by rw [me₂, me₁]
  obtain bA : (absW (word s.mem base (W + w))).toNat ≤ 2 ^ 62 := by rw [absW_toNat]; exact hu
  obtain bB : (absW (word s.mem base (W + w'))).toNat ≤ 2 ^ 62 := by rw [absW_toNat]; exact hv
  obtain hs₂ : Ws s₂ base size := k₂.kp.ws (k₁.kp.ws hs)
  obtain h3₂ : s₂.gpr .r3 = off base 0 := by rw [k₂.gpr .r3 (by decide), k₁.gpr .r3 (by decide), h3]
  rw [WP.block_append_iff]
  refine WP.mono (linInit_ok s₂ (by rw [d₂]; exact smask_isMask _) (by rw [m₂]; exact smask_isMask _)
    (by rw [c₂]; exact bA) (by rw [a₂]; exact bB)) fun s₃ ⟨⟨e₃, z₃, mem₃⟩, k₃⟩ => ?_
  obtain c₃ : s₃.gpr .r5 = absW (word s.mem base (W + w)) := by rw [k₃.gpr _ (by decide), c₂]
  obtain d₃ : s₃.gpr .r6 = smask (word s.mem base (W + w)) := by rw [k₃.gpr _ (by decide), d₂]
  obtain b₃ : s₃.gpr .r7 = absW (word s.mem base (W + w')) := by rw [k₃.gpr _ (by decide), a₂]
  obtain f₃ : s₃.gpr .r8 = smask (word s.mem base (W + w')) := by rw [k₃.gpr _ (by decide), m₂]
  rw [c₂, a₂, d₂, m₂] at e₃
  refine WP.mono (linCols_ok (T := T) (x := x) (y := y) hT4 hx4 hy4 k (k₃.kp.ws hs₂)
    (by rw [k₃.gpr .r3 (by decide), h3₂])
    (by rw [k₃.gpr .r12 (by decide), k₂.gpr .r12 (by decide), k₁.gpr .r12 (by decide), h12]) hx hy (by omega) (by omega) (by omega) z₃ (by rw [c₃]; exact bA)
    (by rw [b₃]; exact bB)) fun s₄ ⟨⟨e₄, z₄, O₄⟩, k₄⟩ => ?_
  rw [c₃, b₃, d₃, f₃, mem₃, mem₂, e₃] at e₄
  have zx : smask (word s.mem base (W + w)) = 0 →
      xorSum s.mem base (Y + x) (smask (word s.mem base (W + w))) k = wordsVal s.mem base (Y + x) k := fun h => by
    rw [h]; exact xorSum_zero s.mem base (Y + x) k
  have zy : smask (word s.mem base (W + w')) = 0 →
      xorSum s.mem base (Y + y) (smask (word s.mem base (W + w'))) k = wordsVal s.mem base (Y + y) k := fun h => by
    rw [h]; exact xorSum_zero s.mem base (Y + y) k
  obtain hallv : (BitVec.allOnes 64 : BitVec 64).toNat = 2 ^ 64 - 1 := BitVec.toNat_allOnes
  -- The result, from the sum and the carry out `R`.
  obtain fin : ∀ {t : State} {R : Nat} (Sx Sy : Nat),
      wordsVal t.mem base T k + 2 ^ (64 * k) * R =
        masked (smask (word s.mem base (W + w))) (absW (word s.mem base (W + w))).toNat +
          masked (smask (word s.mem base (W + w'))) (absW (word s.mem base (W + w'))).toNat +
          (absW (word s.mem base (W + w))).toNat * Sx + (absW (word s.mem base (W + w'))).toNat * Sy →
      (smask (word s.mem base (W + w)) = 0 → Sx = wordsVal s.mem base (Y + x) k) →
      (smask (word s.mem base (W + w)) = BitVec.allOnes 64 → Sx + wordsVal s.mem base (Y + x) k + 1 = 2 ^ (64 * k)) →
      (smask (word s.mem base (W + w')) = 0 → Sy = wordsVal s.mem base (Y + y) k) →
      (smask (word s.mem base (W + w')) = BitVec.allOnes 64 → Sy + wordsVal s.mem base (Y + y) k + 1 = 2 ^ (64 * k)) →
      (wordsVal t.mem base T k : Int) % ((2 ^ (64 * k) : Nat) : Int) =
        ((word s.mem base (W + w)).toInt * wordsVal s.mem base (Y + x) k + (word s.mem base (W + w')).toInt * wordsVal s.mem base (Y + y) k) %
          ((2 ^ (64 * k) : Nat) : Int) := by
    intro t R Sx Sy hsum h0 h1 h0' h1'
    obtain ⟨j₁, e₁⟩ := side_cong h0 h1
    obtain ⟨j₂, e₂⟩ := side_cong h0' h1'
    obtain hI := congrArg (Nat.cast : Nat → Int) hsum
    push_cast at hI e₁ e₂
    have : (wordsVal t.mem base T k : Int) = (word s.mem base (W + w)).toInt * wordsVal s.mem base (Y + x) k +
        (word s.mem base (W + w')).toInt * wordsVal s.mem base (Y + y) k + (j₁ + j₂ - R) * ((2 ^ (64 * k) : Nat) : Int) := by
      push_cast; linear_combination hI + e₁ + e₂
    rw [this, Int.add_mul_emod_self_right]
  obtain kk : Keep [.r0, .r4, .r5, .r6, .r7, .r8, .r9, .r10] s s₄ :=
    (((k₁.mono (by decide)).trans' (k₂.mono (by decide))).trans' (k₃.mono (by decide))).trans' (k₄.mono (by decide))
  refine ⟨⟨?_, by rw [← mem₂, ← mem₃]; exact O₄⟩, kk⟩
  refine fin (R := (s₄.gpr .r9).toNat) (xorSum s.mem base (Y + x) (smask (word s.mem base (W + w))) k)
    (xorSum s.mem base (Y + y) (smask (word s.mem base (W + w'))) k) (by rw [e₄]) zx ?_ zy ?_
  · intro h; rw [h]; exact xorSum_ones s.mem base (Y + x) k
  · intro h; rw [h]; exact xorSum_ones s.mem base (Y + y) k

/-! ## The shift by 60 -/

/-- Words `0 … j` of `X / 2^60`: from word `j` of `X`, and the next. -/
theorem shr_arith60 (j V s t : Nat) (hV : V < 2 ^ (64 * j)) :
    ((V + 2 ^ (64 * j) * s + 2 ^ (64 * j) * 2 ^ 64 * t) / 2 ^ 60) % (2 ^ (64 * j) * 2 ^ 64) =
      ((V + 2 ^ (64 * j) * s) / 2 ^ 60) % 2 ^ (64 * j) + 2 ^ (64 * j) * ((s / 2 ^ 60 + 2 ^ 4 * t) % 2 ^ 64) := by
  generalize 2 ^ (64 * j) = A at *
  have hA0 : 0 < A := by omega
  have e1 : A * 2 ^ 64 * t = 2 ^ 60 * (A * (2 ^ 4 * t)) := by
    rw [show (2 : Nat) ^ 64 = 2 ^ 60 * 2 ^ 4 from rfl, Nat.mul_comm A, Nat.mul_assoc, Nat.mul_assoc,
      Nat.mul_left_comm A]
  have e2 : (V + A * s) / A = s := by
    rw [Nat.add_mul_div_left _ _ hA0, Nat.div_eq_of_lt hV, Nat.zero_add]
  rw [e1, Nat.add_mul_div_left _ _ (by decide), Nat.mod_mul, Nat.add_mul_mod_self_left,
    Nat.add_mul_div_left _ _ hA0, Nat.div_div_eq_div_mul, Nat.mul_comm (2 ^ 60), ← Nat.div_div_eq_div_mul, e2]


/-- A word of the shift: `(lo >> 60) + (hi << 4)` does not wrap. -/
theorem shr_word (lo hi : BitVec 64) :
    (lo >>> 60 + hi <<< 4).toNat = (lo.toNat / 2 ^ 60 + 2 ^ 4 * hi.toNat) % 2 ^ 64 := by
  rw [BitVec.toNat_add, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_shiftLeft,
    Nat.shiftLeft_eq]
  have := lo.isLt
  omega

/-- Word `i` of `[src] >> 60`, from words `i` and `i + 1`. -/
theorem shr60Step_ok {s : State} {base : Addr} {size : Nat} (hs : Ws s base size) (h3 : s.gpr .r3 = off base 0)
    {dst src i : Nat} (hd4 : dst % 4 = 0) (hs4 : src % 4 = 0) (hd : dst + 8 * i + 8 ≤ size)
    (hsr : src + 8 * (i + 1) + 8 ≤ size) :
    WP isa (.block (shrStep dst src i)) s fun t =>
      (t.mem = s.mem.writeW (off base (dst + 8 * i)) (word s.mem base (src + 8 * i) >>> 60 +
        word s.mem base (src + 8 * (i + 1)) <<< 4)) ∧ Keep [.r0, .r4] s t := by
  refine WP.keep [.r0, .r4] ?_ rfl
  have a1 : (src + 8 * i) % 4 = 0 := by omega
  have a2 : (src + 8 * (i + 1)) % 4 = 0 := by omega
  have a3 : (dst + 8 * i) % 4 = 0 := by omega
  have b1 : src + 8 * i + 8 ≤ size := by omega
  wsrun [shrStep, shrTail, ldw (base := base) (size := size), stw (base := base) (size := size), hs, h3, a1, a2,
    a3, b1, hsr, hd]

/-- Words `0 … j - 1` of `[src] >> 60` (`j + 1 ≤ L` words of `[src]`). -/
theorem shrRows_ok {s : State} {base : Addr} {size : Nat} (hs : Ws s base size) (h3 : s.gpr .r3 = off base 0)
    {dst src L : Nat} (hd4 : dst % 4 = 0) (hs4 : src % 4 = 0)
    (hsrc : src + 8 * L ≤ size) (hdst : dst + 8 * L ≤ size) (hsep : dst + 8 * L ≤ src ∨ src + 8 * L ≤ dst) :
    ∀ j, j + 1 ≤ L → WP isa (.block ((List.range j).flatMap (shrStep dst src))) s fun t =>
      (wordsVal t.mem base dst j = (wordsVal s.mem base src (j + 1) / 2 ^ 60) % 2 ^ (64 * j) ∧
        Outside base dst (8 * j) s.mem t.mem) ∧ Keep [.r0, .r4] s t
  | 0, _ => WP.block_nil ⟨⟨by simp only [wordsVal, Nat.mul_zero, Nat.pow_zero, Nat.mod_one],
    Outside.refl _ _ _ _⟩, Keep.refl _ _⟩
  | j + 1, hj => by
    have hsm := hs.small
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, WP.block_append_iff]
    refine WP.mono (shrRows_ok hs h3 hd4 hs4 hsrc hdst hsep j (by omega)) fun s₁ ⟨⟨e₁, O₁⟩, k₁⟩ => ?_
    refine WP.mono (shr60Step_ok (k₁.kp.ws hs) (by rw [k₁.gpr .r3 (by decide), h3]) (i := j) hd4 hs4 (by omega)
      (by omega)) fun t ⟨mt, kt⟩ => ⟨⟨?_, ?_⟩, k₁.trans' kt⟩
    · obtain w₂ : word s₁.mem base (src + 8 * j) = word s.mem base (src + 8 * j) := O₁.word (by omega) (by omega)
      obtain w₃ : word s₁.mem base (src + 8 * (j + 1)) = word s.mem base (src + 8 * (j + 1)) :=
        O₁.word (by omega) (by omega)
      have Ot : Outside base (dst + 8 * j) 8 s₁.mem t.mem := by rw [mt]; exact Proof.Mont.writeW_outside _ _ _ (by omega)
      rw [Proof.Mont.wordsVal_succ_top, Ot.wordsVal (by omega) (by omega), e₁, mt, Proof.Mont.word_writeW_self,
        w₂, w₃, shr_word, Proof.Mont.wordsVal_succ_top s.mem base src (j + 1),
        Proof.Mont.wordsVal_succ_top s.mem base src j, Proof.Mont.pow64_succ, Nat.mul_comm (2 ^ 64) (2 ^ (64 * j))]
      exact (shr_arith60 j _ _ _ (Proof.Mont.wordsVal_lt _ _ _ _)).symm
    · rw [mt]
      exact (O₁.mono (le_refl _) (by omega)).trans ((Proof.Mont.writeW_outside _ _ _ (by omega)).mono (by omega)
        (by omega))

/-- `[dst] = [src] >> 60`, arithmetic (`L ≥ 1` words). -/
theorem shr60_ok {s : State} {base : Addr} {size : Nat} (hs : Ws s base size) (h3 : s.gpr .r3 = off base 0)
    {dst src L : Nat} (hd4 : dst % 4 = 0) (hs4 : src % 4 = 0) (hL : 1 ≤ L)
    (hsrc : src + 8 * L ≤ size) (hdst : dst + 8 * L ≤ size) (hsep : dst + 8 * L ≤ src ∨ src + 8 * L ≤ dst) :
    WP isa (.block (shr60 dst src L)) s fun t =>
      (wordsVal t.mem base dst L = (VG.Proof.Weierstrass.sext s.mem base src L / 2 ^ 60) % 2 ^ (64 * L) ∧
        Outside base dst (8 * L) s.mem t.mem) ∧ Keep [.r0, .r4, .r5] s t := by
  have hsm := hs.small
  obtain ⟨j, rfl⟩ : ∃ j, L = j + 1 := ⟨L - 1, by omega⟩
  simp only [shr60, Nat.add_sub_cancel, List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (shrRows_ok hs h3 hd4 hs4 hsrc hdst hsep j (Nat.le_refl _)) fun s₁ ⟨⟨e₁, O₁⟩, k₁⟩ => ?_
  obtain hs₁ : Ws s₁ base size := k₁.kp.ws hs
  obtain h3₁ : s₁.gpr .r3 = off base 0 := by rw [k₁.gpr .r3 (by decide), h3]
  have a1 : (src + 8 * j) % 4 = 0 := by omega
  have a3 : (dst + 8 * j) % 4 = 0 := by omega
  have b1 : src + 8 * j + 8 ≤ size := by omega
  have b3 : dst + 8 * j + 8 ≤ size := by omega
  obtain h2 : WP isa (.block ([.load .d .r4 wb (src + 8 * j)] ++ (maskOf .r0 .r4 .r5 ++ shrTail (dst + 8 * j)))) s₁
      fun t => (t.mem = s₁.mem.writeW (off base (dst + 8 * j)) (word s₁.mem base (src + 8 * j) >>> 60 +
        smask (word s₁.mem base (src + 8 * j)) <<< 4)) ∧ Keep [.r0, .r4, .r5] s₁ t := by
    refine WP.keep [.r0, .r4, .r5] ?_ rfl
    wsrun [maskOf, shrTail, ldw (base := base) (size := size), stw (base := base) (size := size), hs₁, h3₁, a1, a3,
      b1, b3]
    rfl
  refine WP.mono h2 fun t ⟨mt, kt⟩ => ⟨⟨?_, ?_⟩, (k₁.mono (by decide)).trans' kt⟩
  · obtain w₂ : word s₁.mem base (src + 8 * j) = word s.mem base (src + 8 * j) := O₁.word (by omega) (by omega)
    have Ot : Outside base (dst + 8 * j) 8 s₁.mem t.mem := by rw [mt]; exact Proof.Mont.writeW_outside _ _ _ (by omega)
    rw [Proof.Mont.wordsVal_succ_top, Ot.wordsVal (by omega) (by omega), e₁, mt, Proof.Mont.word_writeW_self, w₂,
      shr_word, smask_toNat, VG.Proof.Weierstrass.sext, Nat.add_sub_cancel,
      Proof.Mont.wordsVal_succ_top s.mem base src j, Proof.Mont.pow64_succ, Nat.mul_comm (2 ^ 64) (2 ^ (64 * j))]
    exact (shr_arith60 j _ _ _ (Proof.Mont.wordsVal_lt _ _ _ _)).symm
  · rw [mt]
    exact (O₁.mono (le_refl _) (by omega)).trans ((Proof.Mont.writeW_outside _ _ _ (by omega)).mono (by omega)
      (by omega))

/-! ## Montgomery reduction by a word -/

/-- A step of the row: `[t_i] + 2^64 c' = [t_i] + k [mo_i] + c`, `k` in `r5`, `c` in `r7`. -/
theorem memRowStep_ok {s : State} {base : Addr} {size : Nat} (hs : Ws s base size) (h3 : s.gpr .r3 = off base 0)
    {t mo : Nat} (i : Nat) (ht4 : t % 4 = 0) (hm4 : mo % 4 = 0) (ht : t + 8 * i + 8 ≤ size)
    (hm : mo + 8 * i + 8 ≤ size) :
    WP isa (.block [.load .d .r4 wb (mo + 8 * i), .mul .r0 .r5 .r4, .mulhu .r4 .r5 .r4, .load .d .r6 wb (t + 8 * i),
      .addc .r0 .r0 .r6, .addze .r4 .r4, .addc .r0 .r0 .r7, .addze .r7 .r4, .store .d .r0 wb (t + 8 * i)]) s fun u =>
      ((word u.mem base (t + 8 * i)).toNat + 2 ^ 64 * (u.gpr .r7).toNat =
        (word s.mem base (t + 8 * i)).toNat + (s.gpr .r5).toNat * (word s.mem base (mo + 8 * i)).toNat +
          (s.gpr .r7).toNat ∧
        u.mem = s.mem.writeW (off base (t + 8 * i)) (u.gpr .r0)) ∧ Keep [.r0, .r4, .r6, .r7] s u := by
  refine WP.keep [.r0, .r4, .r6, .r7] ?_ rfl
  have a1 : (t + 8 * i) % 4 = 0 := by omega
  have a2 : (mo + 8 * i) % 4 = 0 := by omega
  obtain hP : (s.gpr .r5).toNat * (word s.mem base (mo + 8 * i)).toNat ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) :=
    Nat.mul_le_mul (by have := (s.gpr .r5).isLt; omega) (by have := (word s.mem base (mo + 8 * i)).isLt; omega)
  wsrun [ldw (base := base) (size := size), stw (base := base) (size := size), hs, h3, a1, a2, ht, hm,
    RegUpd.gpr_writeCarry, RegUpd.ca_writeCarry, RegUpd.ca_write, RegUpd.mem_writeCarry, exec_mulhu, exec_addc,
    exec_addze, BitVec.toNat_ofNat, BitVec.toNat_mul, Proof.Mont.word_writeW_self]
  have := mac_arith hP (word s.mem base (t + 8 * i)).isLt (s.gpr .r7).isLt
  simp only [Nat.reducePow] at this
  omega

/-- `[t] += k [mo]` over `i` words, the carry in `r7`. -/
theorem memRowW_ok {base : Addr} {size t mo : Nat} (ht4 : t % 4 = 0) (hm4 : mo % 4 = 0) :
    ∀ (i : Nat) {s : State}, Ws s base size → s.gpr .r3 = off base 0 → t + 8 * i ≤ size → mo + 8 * i ≤ size →
      (t + 8 * i ≤ mo ∨ mo + 8 * i ≤ t) →
      WP isa (.block (memRowW t mo i)) s fun u =>
        (wordsVal u.mem base t i + 2 ^ (64 * i) * (u.gpr .r7).toNat =
          wordsVal s.mem base t i + (s.gpr .r5).toNat * wordsVal s.mem base mo i + (s.gpr .r7).toNat ∧
          Outside base t (8 * i) s.mem u.mem) ∧ Keep [.r0, .r4, .r6, .r7] s u
  | 0, s, _, _, _, _, _ => WP.block_nil ⟨⟨by simp [wordsVal], Outside.refl _ _ _ _⟩, Keep.refl _ _⟩
  | i + 1, s, hs, h3, ht, hm, hsep => by
    have hsm := hs.small
    rw [memRowW, WP.block_append_iff]
    refine WP.mono (memRowW_ok ht4 hm4 i hs h3 (by omega) (by omega) (by omega)) fun s₁ ⟨⟨e₁, O₁⟩, k₁⟩ => ?_
    refine WP.mono (memRowStep_ok (k₁.kp.ws hs) (by rw [k₁.gpr .r3 (by decide), h3]) i ht4 hm4 (by omega) (by omega))
      fun u ⟨⟨e₂, m₂⟩, k₂⟩ => ⟨⟨?_, ?_⟩, k₁.trans' k₂⟩
    · have Ou : Outside base (t + 8 * i) 8 s₁.mem u.mem := by rw [m₂]; exact Proof.Mont.writeW_outside _ _ _ (by omega)
      obtain w1 : word s₁.mem base (t + 8 * i) = word s.mem base (t + 8 * i) := O₁.word (by omega) (by omega)
      obtain w2 : word s₁.mem base (mo + 8 * i) = word s.mem base (mo + 8 * i) := O₁.word (by omega) (by omega)
      obtain g5 : s₁.gpr .r5 = s.gpr .r5 := k₁.gpr _ (by decide)
      rw [w1, w2, g5] at e₂
      rw [Proof.Mont.wordsVal_succ_top, Ou.wordsVal (by omega) (by omega), Proof.Mont.wordsVal_succ_top,
        Proof.Mont.wordsVal_succ_top s.mem base mo i, Proof.Mont.pow64_succ]
      generalize 2 ^ (64 * i) = P at e₁ ⊢
      generalize (s.gpr .r5).toNat = K at e₁ e₂ ⊢
      generalize (s₁.gpr .r7).toNat = C at e₁ e₂ ⊢
      grind
    · rw [m₂]
      exact (O₁.mono (o' := t) (n' := 8 * (i + 1)) (le_refl _) (by omega)).trans
        ((Proof.Mont.writeW_outside (d := t + 8 * i) _ _ _ (by omega)).mono (by omega) (by omega))

theorem pow64_succR (n : Nat) : 2 ^ (64 * (n + 1)) = 2 ^ (64 * n) * 2 ^ 64 := by
  rw [Nat.mul_succ, Nat.pow_add]

theorem low_high_mod {L A y Q : Nat} (hL : L < A) (hQ : 0 < Q) : L + A * (y % Q) = (L + A * y) % (A * Q) := by
  obtain h1 : L + A * (y % Q) < A * Q := by
    obtain h2 : A * (y % Q + 1) ≤ A * Q := Nat.mul_le_mul_left A (Nat.mod_lt y hQ)
    rw [Nat.mul_succ] at h2
    omega
  conv => rhs; rw [← Nat.mod_add_div y Q, Nat.mul_add, ← Nat.add_assoc, ← Nat.mul_assoc, Nat.add_mul_mod_self_left]
  exact (Nat.mod_eq_of_lt h1).symm

/-- `r5 = k = t₀ [mi] mod 2^64`. -/
theorem kOf_ok {s : State} {base : Addr} {size : Nat} (hs : Ws s base size) (h3 : s.gpr .r3 = off base 0)
    {t mi : Nat} (ht4 : t % 4 = 0) (hi4 : mi % 4 = 0) (ht : t + 8 ≤ size) (hi : mi + 8 ≤ size) :
    WP isa (.block [.load .d .r4 wb t, .load .d .r5 wb mi, .mul .r5 .r4 .r5]) s fun u =>
      ((u.gpr .r5).toNat = (word s.mem base t).toNat * (word s.mem base mi).toNat % 2 ^ 64 ∧ u.mem = s.mem) ∧
        Keep [.r4, .r5] s u := by
  refine WP.keep [.r4, .r5] ?_ rfl
  wsrun [ldw (base := base) (size := size), hs, h3, ht4, ht, hi4, hi, BitVec.toNat_mul]

/-- Word `n + 1` of `[t]`: word `n`'s sign; and `r7 = 0`. -/
theorem sextTop_ok {s : State} {base : Addr} {size : Nat} (hs : Ws s base size) (h3 : s.gpr .r3 = off base 0)
    (n : Nat) {t : Nat} (ht4 : t % 4 = 0) (ht : t + 8 * (n + 2) ≤ size) :
    WP isa (.block (([.load .d .r4 wb (t + 8 * n)] : List Instr) ++ maskOf .r0 .r4 .r6 ++
      ([.store .d .r0 wb (t + 8 * (n + 1)), .li .r7 0] : List Instr))) s fun u =>
      (wordsVal u.mem base t (n + 2) =
        wordsVal s.mem base t (n + 1) + 2 ^ (64 * (n + 1)) * sgnW (word s.mem base (t + 8 * n)) ∧
        u.gpr .r7 = 0 ∧ Outside base (t + 8 * (n + 1)) 8 s.mem u.mem) ∧ Keep [.r0, .r4, .r6, .r7] s u := by
  have hsm := hs.small
  refine WP.keep [.r0, .r4, .r6, .r7] ?_ rfl
  have a1 : (t + 8 * n) % 4 = 0 := by omega
  have a2 : (t + 8 * (n + 1)) % 4 = 0 := by omega
  have b1 : t + 8 * n + 8 ≤ size := by omega
  have b2 : t + 8 * (n + 1) + 8 ≤ size := by omega
  wsrun [maskOf, ldw (base := base) (size := size), stw (base := base) (size := size), hs, h3, a1, a2, b1, b2]
  obtain O := Proof.Mont.writeW_outside s.mem base (d := t + 8 * (n + 1)) (0#64 - word s.mem base (t + 8 * n) >>> 63)
    (by omega)
  refine ⟨?_, rfl, O⟩
  rw [show n + 2 = n + 1 + 1 from rfl, Proof.Mont.wordsVal_succ_top, Proof.Mont.word_writeW_self,
    O.wordsVal (by omega) (by omega), ← smask_toNat]
  rfl

/-- `[d] += r7` (two words), modulo `2^128`. -/
theorem carry2_ok {s : State} {base : Addr} {size : Nat} (hs : Ws s base size) (h3 : s.gpr .r3 = off base 0)
    {d : Nat} (hd4 : d % 4 = 0) (hd : d + 16 ≤ size) :
    WP isa (.block [.load .d .r4 wb d, .addc .r4 .r4 .r7, .store .d .r4 wb d,
      .load .d .r4 wb (d + 8), .addze .r4 .r4, .store .d .r4 wb (d + 8)]) s fun u =>
      (wordsVal u.mem base d 2 = (wordsVal s.mem base d 2 + (s.gpr .r7).toNat) % 2 ^ 128 ∧
        Outside base d 16 s.mem u.mem) ∧ Keep [.r4] s u := by
  have hsm := hs.small
  refine WP.keep [.r4] ?_ rfl
  have a1 : (d + 8) % 4 = 0 := by omega
  have b0 : d + 8 ≤ size := by omega
  have b1 : d + 8 + 8 ≤ size := by omega
  wsrun [ldw (base := base) (size := size), stw (base := base) (size := size), hs, h3, hd4, a1, b0, b1,
    RegUpd.gpr_writeCarry, RegUpd.ca_writeCarry, RegUpd.ca_write, RegUpd.mem_writeCarry, exec_addc, exec_addze]
  obtain O0 := Proof.Mont.writeW_outside s.mem base (d := d)
    (BitVec.ofNat 64 ((word s.mem base d).toNat + (s.gpr .r7).toNat)) (by omega)
  refine ⟨?_, ?_⟩
  · simp only [wordsVal, Nat.add_zero, Nat.mul_zero]
    rw [Proof.Mont.word_writeW_self, word_apart _ _ _ (by omega) (by omega) (by omega),
      Proof.Mont.word_writeW_self, O0.word (by omega) (by omega), BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    have := (word s.mem base d).isLt
    have := (word s.mem base (d + 8)).isLt
    have := (s.gpr .r7).isLt
    by_cases h : 18446744073709551616 ≤ (word s.mem base d).toNat + (s.gpr .r7).toNat <;>
      simp only [h, decide_true, decide_false, Bool.toNat_true, Bool.toNat_false] <;> omega
  · exact (O0.mono (le_refl _) (by omega)).trans ((Proof.Mont.writeW_outside (d := d + 8) _ _ _ (by omega)).mono
      (by omega) (by omega))

/-- `[t + 8] = mredRaw p m T` (`n + 1` words, signed), for `[t]` (`n + 1` words) holding `T`,
`|T| ≤ 2^63 p`, and `[mi] = m`. -/
theorem mredS_ok {s : State} {base : Addr} {size : Nat} (hs : Ws s base size) (h3 : s.gpr .r3 = off base 0)
    {M : Impl.Mont.Mod} {p : Nat} (hM : Proof.Mont.ModOkW M size p s.mem base) {mi t : Nat}
    (hmi : word s.mem base mi = M.minv)
    (hi4 : mi % 4 = 0) (ht4 : t % 4 = 0) (hm4 : M.mo % 4 = 0)
    (ht : t + 8 * (M.n + 2) ≤ size) (hi : mi + 8 ≤ size)
    (htm : t + 8 * (M.n + 2) ≤ M.mo ∨ M.mo + 8 * M.n ≤ t)
    {T : Int} (hT : |T| ≤ 2 ^ 63 * p)
    (hW : (wordsVal s.mem base t (M.n + 1) : Int) % ((2 ^ (64 * (M.n + 1)) : Nat) : Int) =
      T % ((2 ^ (64 * (M.n + 1)) : Nat) : Int)) :
    WP isa (.block (mredS M.n M.mo mi t)) s fun u =>
      ((wordsVal u.mem base (t + 8) (M.n + 1) : Int) % ((2 ^ (64 * (M.n + 1)) : Nat) : Int) =
        Divstep.mredRaw p M.minv.toNat T % ((2 ^ (64 * (M.n + 1)) : Nat) : Int) ∧
        Outside base t (8 * (M.n + 2)) s.mem u.mem) ∧
        Keep [.r0, .r4, .r5, .r6, .r7] s u := by
  have hsm := hs.small
  have hP : wordsVal s.mem base M.mo M.n = p := hM.val
  have hmo := hM.mo
  rw [show mredS M.n M.mo mi t = [.load .d .r4 wb t, .load .d .r5 wb mi, .mul .r5 .r4 .r5] ++
      (([.load .d .r4 wb (t + 8 * M.n)] ++ maskOf .r0 .r4 .r6 ++ [.store .d .r0 wb (t + 8 * (M.n + 1)), .li .r7 0]) ++
      (memRowW t M.mo M.n ++ [.load .d .r4 wb (t + 8 * M.n), .addc .r4 .r4 .r7, .store .d .r4 wb (t + 8 * M.n),
        .load .d .r4 wb (t + 8 * M.n + 8), .addze .r4 .r4, .store .d .r4 wb (t + 8 * M.n + 8)]))
      by simp only [mredS, List.append_assoc]; rfl]
  rw [WP.block_append_iff]
  refine WP.mono (kOf_ok hs h3 (t := t) (mi := mi) ht4 hi4 (by omega) hi) fun s₁ ⟨⟨x₁, mem₁⟩, k₁⟩ => ?_
  rw [hmi] at x₁
  obtain hs₁ : Ws s₁ base size := k₁.kp.ws hs
  obtain h3₁ : s₁.gpr .r3 = off base 0 := by rw [k₁.gpr .r3 (by decide), h3]
  rw [WP.block_append_iff]
  refine WP.mono (sextTop_ok hs₁ h3₁ M.n ht4 ht) fun s₂ ⟨⟨e₂, z₂, O₂⟩, k₂⟩ => ?_
  obtain hs₂ : Ws s₂ base size := k₂.kp.ws hs₁
  obtain h3₂ : s₂.gpr .r3 = off base 0 := by rw [k₂.gpr .r3 (by decide), h3₁]
  rw [WP.block_append_iff]
  refine WP.mono (memRowW_ok (t := t) (mo := M.mo) ht4 hm4 M.n hs₂ h3₂ (by omega) (by omega) (by omega))
    fun s₃ ⟨⟨e₃, O₃⟩, k₃⟩ => ?_
  obtain hs₃ : Ws s₃ base size := k₃.kp.ws hs₂
  obtain h3₃ : s₃.gpr .r3 = off base 0 := by rw [k₃.gpr .r3 (by decide), h3₂]
  refine WP.mono (carry2_ok hs₃ h3₃ (d := t + 8 * M.n) (by omega) (by omega)) fun s₄ ⟨⟨e₄, O₄⟩, k₄⟩ => ⟨⟨?_, ?_⟩, ?_⟩
  rotate_left
  · rw [mem₁] at O₂
    intro x hx
    rw [O₄ x (by omega), O₃ x (by omega), O₂ x (by omega)]
  · exact ((k₁.mono (by decide)).trans' (k₂.mono (by decide))).trans' ((k₃.mono (by decide)).trans'
      (k₄.mono (by decide)))
  -- The arithmetic.
  obtain hp0 : 0 < p := by
    have := hM.inv
    rcases Nat.eq_zero_or_pos p with h | h
    · rw [h, Nat.zero_mul] at this; exact absurd this (by decide)
    · exact h
  obtain hpA : p < 2 ^ (64 * M.n) := hP ▸ Proof.Mont.wordsVal_lt _ _ _ _
  obtain hr5 : s₂.gpr .r5 = s₁.gpr .r5 := k₂.gpr .r5 (by decide)
  obtain P₂ : wordsVal s₂.mem base M.mo M.n = p := by
    rw [O₂.wordsVal (by omega) (by omega), mem₁, hP]
  rw [hr5, P₂, z₂, show (0 : BitVec 64).toNat = 0 from rfl, Nat.add_zero] at e₃
  rw [mem₁, pow64_succR, VG.Proof.Weierstrass.sgnW_top] at e₂
  obtain eL : wordsVal s₄.mem base t M.n = wordsVal s₃.mem base t M.n := O₄.wordsVal (by omega) (by omega)
  obtain eH : wordsVal s₃.mem base (t + 8 * M.n) 2 = wordsVal s₂.mem base (t + 8 * M.n) 2 :=
    O₃.wordsVal (by omega) (by omega)
  obtain sp₂ := VG.Proof.Weierstrass.wordsVal_split s₂.mem base t M.n 2
  obtain sp₄ := VG.Proof.Weierstrass.wordsVal_split s₄.mem base t M.n 2
  rw [e₄, eH, eL] at sp₄
  obtain hL₃ := Proof.Mont.wordsVal_lt s₃.mem base t M.n
  obtain hE : wordsVal s₄.mem base t (M.n + 2) =
      (wordsVal s.mem base t (M.n + 1) + 2 ^ (64 * M.n) * 2 ^ 64 *
        (if 2 ^ (64 * M.n) * 2 ^ 63 ≤ wordsVal s.mem base t (M.n + 1) then 2 ^ 64 - 1 else 0) +
        (s₁.gpr .r5).toNat * p) % (2 ^ (64 * M.n) * 2 ^ 64 * 2 ^ 64) := by
    rw [sp₄, low_high_mod hL₃ (by decide), Nat.mul_assoc (2 ^ (64 * M.n)) (2 ^ 64) (2 ^ 64),
      show (2 : Nat) ^ 64 * 2 ^ 64 = 2 ^ 128 by rw [← Nat.pow_add], ← e₂, sp₂]
    generalize (2 : Nat) ^ (64 * M.n) * 2 ^ 128 = Q
    generalize (s₃.gpr .r7).toNat = r at *
    generalize (s₁.gpr .r5).toNat * p = kp at *
    generalize (2 : Nat) ^ (64 * M.n) = A at *
    rw [Nat.mul_add, show wordsVal s₃.mem base t M.n + (A * wordsVal s₂.mem base (t + 8 * M.n) 2 + A * r) =
      wordsVal s₂.mem base t M.n + A * wordsVal s₂.mem base (t + 8 * M.n) 2 + kp by omega]
  have eR : wordsVal s₄.mem base t (M.n + 2) =
      (word s₄.mem base t).toNat + 2 ^ 64 * wordsVal s₄.mem base (t + 8) (M.n + 1) := rfl
  obtain hR : wordsVal s₄.mem base (t + 8) (M.n + 1) = wordsVal s₄.mem base t (M.n + 2) / 2 ^ 64 := by
    rw [eR, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt (BitVec.isLt _), Nat.zero_add]
  obtain hk : (s₁.gpr .r5).toNat = wordsVal s.mem base t (M.n + 1) % 2 ^ 64 * M.minv.toNat % 2 ^ 64 := by
    rw [x₁, wordsVal, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (BitVec.isLt _)]
  obtain hW1 : wordsVal s.mem base t (M.n + 1) < 2 ^ (64 * M.n) * 2 ^ 64 := by
    rw [← pow64_succR]; exact Proof.Mont.wordsVal_lt _ _ _ _
  obtain key := Divstep.mredRaw_nat (A := 2 ^ (64 * M.n)) (B := 2 ^ 64) (H := 2 ^ 63) (p := p) (m := M.minv.toNat)
    (t := T) (W := wordsVal s.mem base t (M.n + 1)) (k := (s₁.gpr .r5).toNat)
    (E := wordsVal s₄.mem base t (M.n + 2)) (R := wordsVal s₄.mem base (t + 8) (M.n + 1))
    rfl rfl (Nat.two_pow_pos _) hp0 hpA hM.inv hT hW1 (by rw [← pow64_succR]; exact hW) hk hE hR
  rw [pow64_succR]
  exact key

/-! ## Into `[0, m)`: carry chains under a mask -/

/-- A word of `[x] += [mo] & r8`, with the carry in (`CA`, or none for the first). -/
theorem addMaskStep_ok {s : State} {base : Addr} {size : Nat} (hs : Ws s base size) (h3 : s.gpr .r3 = off base 0)
    {x mo : Nat} (i : Nat) (hx4 : x % 4 = 0) (hm4 : mo % 4 = 0) (hx : x + 8 * i + 8 ≤ size)
    (hm : mo + 8 * i + 8 ≤ size) :
    WP isa (.block [.load .d .r4 wb (mo + 8 * i), .logic .and .r4 .r4 .r8, .load .d .r5 wb (x + 8 * i),
      if i = 0 then .addc .r5 .r5 .r4 else .adde .r5 .r5 .r4, .store .d .r5 wb (x + 8 * i)]) s fun u =>
      ((word u.mem base (x + 8 * i)).toNat + 2 ^ 64 * u.ca.toNat =
        (word s.mem base (x + 8 * i)).toNat + (word s.mem base (mo + 8 * i) &&& s.gpr .r8).toNat +
          (if i = 0 then 0 else s.ca.toNat) ∧
        u.mem = s.mem.writeW (off base (x + 8 * i)) (u.gpr .r5)) ∧ Keep [.r4, .r5] s u := by
  refine WP.keep [.r4, .r5] ?_ (by by_cases h : i = 0 <;> simp [h] <;> rfl)
  have a1 : (x + 8 * i) % 4 = 0 := by omega
  have a2 : (mo + 8 * i) % 4 = 0 := by omega
  have ca : ∀ v : Nat, v < 2 ^ 65 →
      v % 18446744073709551616 + 18446744073709551616 * (decide (18446744073709551616 ≤ v)).toNat = v := by
    intro v hv; have := (ca_split (v := v) hv).1; simpa only [Nat.reducePow] using this
  by_cases hi : i = 0
  · subst hi
    simp only [↓reduceIte, Nat.mul_zero, Nat.add_zero] at hx hm ⊢
    wsrun [ldw (base := base) (size := size), stw (base := base) (size := size), hs, h3, hx4, hm4, hx, hm,
      RegUpd.gpr_writeCarry, RegUpd.ca_writeCarry, RegUpd.ca_write, RegUpd.mem_writeCarry, exec_addc, exec_logic,
      Proof.Mont.word_writeW_self, BitVec.toNat_ofNat]
    exact ca _ (by have := (word s.mem base x).isLt; have := (word s.mem base mo &&& s.gpr .r8).isLt; omega)
  · simp only [hi, ↓reduceIte]
    wsrun [ldw (base := base) (size := size), stw (base := base) (size := size), hs, h3, a1, a2, hx, hm,
      RegUpd.gpr_writeCarry, RegUpd.ca_writeCarry, RegUpd.ca_write, RegUpd.mem_writeCarry, exec_adde, exec_logic,
      Proof.Mont.word_writeW_self, BitVec.toNat_ofNat]
    exact ca _ (by have := (word s.mem base (x + 8 * i)).isLt; have := (word s.mem base (mo + 8 * i) &&& s.gpr .r8).isLt
                   have := Bool.toNat_le s.ca; omega)

/-- `[x] += [mo] & r8` over `i + 1` words, the carry out in `CA`. -/
theorem addMaskW_ok {base : Addr} {size x mo : Nat} (hx4 : x % 4 = 0) (hm4 : mo % 4 = 0) :
    ∀ (i : Nat) {s : State}, Ws s base size → s.gpr .r3 = off base 0 → x + 8 * (i + 1) ≤ size →
      mo + 8 * (i + 1) ≤ size → (x + 8 * (i + 1) ≤ mo ∨ mo + 8 * (i + 1) ≤ x) → IsMask (s.gpr .r8) →
      WP isa (.block (addMaskW x mo (i + 1))) s fun u =>
        (wordsVal u.mem base x (i + 1) + 2 ^ (64 * (i + 1)) * u.ca.toNat =
          wordsVal s.mem base x (i + 1) + masked (s.gpr .r8) (wordsVal s.mem base mo (i + 1)) ∧
          Outside base x (8 * (i + 1)) s.mem u.mem) ∧ Keep [.r4, .r5] s u
  | 0, s, hs, h3, hx, hm, _, hmask => by
    have hsm := hs.small
    rw [addMaskW, addMaskW, List.nil_append]
    refine WP.mono (addMaskStep_ok hs h3 0 hx4 hm4 (by omega) (by omega)) fun u ⟨⟨e, mu⟩, k⟩ => ⟨⟨?_, ?_⟩, k⟩
    · simp only [Nat.mul_zero, Nat.add_zero, ↓reduceIte] at e
      simp only [wordsVal, Nat.mul_zero, Nat.add_zero]
      rw [e, and_mask hmask]
    · rw [mu]; exact Proof.Mont.writeW_outside _ _ _ (by omega)
  | i + 1, s, hs, h3, hx, hm, hsep, hmask => by
    have hsm := hs.small
    rw [addMaskW, WP.block_append_iff]
    refine WP.mono (addMaskW_ok hx4 hm4 i hs h3 (by omega) (by omega) (by omega) hmask) fun s₁ ⟨⟨e₁, O₁⟩, k₁⟩ => ?_
    refine WP.mono (addMaskStep_ok (k₁.kp.ws hs) (by rw [k₁.gpr .r3 (by decide), h3]) (i + 1) hx4 hm4 (by omega)
      (by omega)) fun u ⟨⟨e₂, m₂⟩, k₂⟩ => ⟨⟨?_, ?_⟩, k₁.trans' k₂⟩
    · simp only [Nat.add_one_ne_zero, ↓reduceIte] at e₂
      obtain w1 : word s₁.mem base (x + 8 * (i + 1)) = word s.mem base (x + 8 * (i + 1)) := O₁.word (by omega) (by omega)
      obtain w2 : word s₁.mem base (mo + 8 * (i + 1)) = word s.mem base (mo + 8 * (i + 1)) :=
        O₁.word (by omega) (by omega)
      obtain g8 : s₁.gpr .r8 = s.gpr .r8 := k₁.gpr _ (by decide)
      rw [w1, w2, g8, and_mask hmask] at e₂
      have Ou : Outside base (x + 8 * (i + 1)) 8 s₁.mem u.mem := by
        rw [m₂]; exact Proof.Mont.writeW_outside _ _ _ (by omega)
      rw [Proof.Mont.wordsVal_succ_top, Ou.wordsVal (by omega) (by omega), Proof.Mont.wordsVal_succ_top s.mem base x,
        Proof.Mont.wordsVal_succ_top s.mem base mo, Proof.Weierstrass.masked_add, Proof.Mont.pow64_succ]
      generalize 2 ^ (64 * (i + 1)) = P at e₁ ⊢
      grind
    · rw [m₂]
      exact (O₁.mono (o' := x) (n' := 8 * (i + 1 + 1)) (le_refl _) (by omega)).trans
        ((Proof.Mont.writeW_outside (d := x + 8 * (i + 1)) _ _ _ (by omega)).mono (by omega) (by omega))

/-- `[x] += m` (`n + 1` words, modulo `2^(64 (n + 1))`) if it is negative. -/
theorem addIfNeg_ok {s : State} {base : Addr} {size : Nat} (hs : Ws s base size) (h3 : s.gpr .r3 = off base 0)
    (M : Impl.Mont.Mod) (hn : 1 ≤ M.n) {x : Nat} (hx4 : x % 4 = 0) (hm4 : M.mo % 4 = 0)
    (hx : x + 8 * (M.n + 1) ≤ size) (hm : M.mo + 8 * M.n ≤ size)
    (hsep : x + 8 * (M.n + 1) ≤ M.mo ∨ M.mo + 8 * M.n ≤ x) :
    WP isa (.block (addIfNeg M x)) s fun u =>
      (wordsVal u.mem base x (M.n + 1) =
        (wordsVal s.mem base x (M.n + 1) + if 2 ^ (64 * M.n) * 2 ^ 63 ≤ wordsVal s.mem base x (M.n + 1)
          then wordsVal s.mem base M.mo M.n else 0) % (2 ^ (64 * M.n) * 2 ^ 64) ∧
        Outside base x (8 * (M.n + 1)) s.mem u.mem) ∧ Keep [.r4, .r5, .r8] s u := by
  have hsm := hs.small
  obtain ⟨i, hi⟩ : ∃ i, M.n = i + 1 := ⟨M.n - 1, by omega⟩
  rw [show addIfNeg M x = ([.load .d .r4 wb (x + 8 * M.n)] ++ maskOf .r8 .r4 .r5) ++ (addMaskW x M.mo M.n ++
    [.load .d .r5 wb (x + 8 * M.n), .addze .r5 .r5, .store .d .r5 wb (x + 8 * M.n)]) by
      simp only [addIfNeg, List.append_assoc], WP.block_append_iff]
  have a1 : (x + 8 * M.n) % 4 = 0 := by omega
  have b1 : x + 8 * M.n + 8 ≤ size := by omega
  obtain h1 : WP isa (.block ([.load .d .r4 wb (x + 8 * M.n)] ++ maskOf .r8 .r4 .r5)) s fun u =>
      (u.gpr .r8 = smask (word s.mem base (x + 8 * M.n)) ∧ u.mem = s.mem) ∧ Keep [.r4, .r5, .r8] s u := by
    refine WP.keep [.r4, .r5, .r8] ?_ rfl
    wsrun [maskOf, ldw (base := base) (size := size), hs, h3, a1, b1]
    rfl
  refine WP.mono h1 fun s₁ ⟨⟨m₁, me₁⟩, k₁⟩ => ?_
  rw [WP.block_append_iff]
  rw [hi] at hx hm hsep a1 b1 ⊢
  refine WP.mono (addMaskW_ok (x := x) (mo := M.mo) hx4 hm4 i (k₁.kp.ws hs) (by rw [k₁.gpr .r3 (by decide), h3])
    (by omega) (by omega) (by omega) (by rw [m₁]; exact smask_isMask _)) fun s₂ ⟨⟨e₂, O₂⟩, k₂⟩ => ?_
  have a2 : (x + 8 * (i + 1)) % 4 = 0 := a1
  obtain h3₂ : s₂.gpr .r3 = off base 0 := by rw [k₂.gpr .r3 (by decide), k₁.gpr .r3 (by decide), h3]
  obtain hs₂ : Ws s₂ base size := k₂.kp.ws (k₁.kp.ws hs)
  obtain h4 : WP isa (.block [.load .d .r5 wb (x + 8 * (i + 1)), .addze .r5 .r5, .store .d .r5 wb (x + 8 * (i + 1))])
      s₂ fun u => (u.mem = s₂.mem.writeW (off base (x + 8 * (i + 1)))
        (BitVec.ofNat 64 ((word s₂.mem base (x + 8 * (i + 1))).toNat + s₂.ca.toNat))) ∧ Keep [.r5] s₂ u := by
    refine WP.keep [.r5] ?_ rfl
    wsrun [ldw (base := base) (size := size), stw (base := base) (size := size), hs₂, h3₂, a2, b1,
      RegUpd.gpr_writeCarry, RegUpd.mem_writeCarry, RegUpd.ca_write, exec_addze]
  refine WP.mono h4 fun u ⟨mu, ku⟩ => ⟨⟨?_, ?_⟩, (k₁.trans' (k₂.mono (by decide))).trans' (ku.mono (by decide))⟩
  · obtain wt : word s₂.mem base (x + 8 * (i + 1)) = word s.mem base (x + 8 * (i + 1)) := by
      rw [O₂.word (by omega) (by omega), me₁]
    rw [hi] at m₁
    rw [me₁, m₁, Proof.Weierstrass.masked_top (m := s.mem) (base := base) (n := i + 1) (d := x)
      (by rw [smask_toNat]) (wordsVal s.mem base M.mo (i + 1))] at e₂
    have Ou : Outside base (x + 8 * (i + 1)) 8 s₂.mem u.mem := by
      rw [mu]; exact Proof.Mont.writeW_outside _ _ _ (by omega)
    generalize hI : (if 2 ^ (64 * (i + 1)) * 2 ^ 63 ≤ wordsVal s.mem base x (i + 1 + 1)
      then wordsVal s.mem base M.mo (i + 1) else 0) = I at e₂ ⊢
    rw [Proof.Mont.wordsVal_succ_top, Ou.wordsVal (by omega) (by omega), mu, Proof.Mont.word_writeW_self, wt,
      BitVec.toNat_ofNat, Proof.Mont.wordsVal_succ_top s.mem base x (i + 1)]
    obtain hL := Proof.Mont.wordsVal_lt s₂.mem base x (i + 1)
    rw [low_high_mod hL (by decide)]
    have hc := Bool.toNat_le s₂.ca
    generalize 2 ^ (64 * (i + 1)) = A at e₂ hL ⊢
    rw [show wordsVal s₂.mem base x (i + 1) + A * ((word s.mem base (x + 8 * (i + 1))).toNat + s₂.ca.toNat) =
      wordsVal s.mem base x (i + 1) + A * (word s.mem base (x + 8 * (i + 1))).toNat + I by rw [Nat.mul_add]; omega]
  · rw [mu, ← me₁]
    exact (O₂.mono (o' := x) (n' := 8 * (i + 1 + 1)) (le_refl _) (by omega)).trans
      ((Proof.Mont.writeW_outside (d := x + 8 * (i + 1)) _ _ _ (by omega)).mono (by omega) (by omega))

/-- A word of `[x] -= [mo]`, with the borrow in (`CA`, or none for the first). -/
theorem subStep_ok {s : State} {base : Addr} {size : Nat} (hs : Ws s base size) (h3 : s.gpr .r3 = off base 0)
    {x mo : Nat} (i : Nat) (hx4 : x % 4 = 0) (hm4 : mo % 4 = 0) (hx : x + 8 * i + 8 ≤ size)
    (hm : mo + 8 * i + 8 ≤ size) :
    WP isa (.block [.load .d .r4 wb (mo + 8 * i), .load .d .r5 wb (x + 8 * i),
      if i = 0 then .subc .r5 .r5 .r4 else .sube .r5 .r5 .r4, .store .d .r5 wb (x + 8 * i)]) s fun u =>
      ((word u.mem base (x + 8 * i)).toNat + 2 ^ 64 * u.ca.toNat =
        (word s.mem base (x + 8 * i)).toNat + (2 ^ 64 - 1 - (word s.mem base (mo + 8 * i)).toNat) +
          (if i = 0 then 1 else s.ca.toNat) ∧
        u.mem = s.mem.writeW (off base (x + 8 * i)) (u.gpr .r5)) ∧ Keep [.r4, .r5] s u := by
  refine WP.keep [.r4, .r5] ?_ (by by_cases h : i = 0 <;> simp [h] <;> rfl)
  have a1 : (x + 8 * i) % 4 = 0 := by omega
  have a2 : (mo + 8 * i) % 4 = 0 := by omega
  have ca : ∀ v : Nat, v < 2 ^ 65 →
      v % 18446744073709551616 + 18446744073709551616 * (decide (18446744073709551616 ≤ v)).toNat = v := by
    intro v hv; have := (ca_split (v := v) hv).1; simpa only [Nat.reducePow] using this
  by_cases hi : i = 0
  · subst hi
    simp only [↓reduceIte, Nat.mul_zero, Nat.add_zero] at hx hm ⊢
    wsrun [ldw (base := base) (size := size), stw (base := base) (size := size), hs, h3, hx4, hm4, hx, hm,
      RegUpd.gpr_writeCarry, RegUpd.ca_writeCarry, RegUpd.ca_write, RegUpd.mem_writeCarry, exec_subc,
      Proof.Mont.word_writeW_self, BitVec.toNat_ofNat]
    exact ca _ (by have := (word s.mem base x).isLt; omega)
  · simp only [hi, ↓reduceIte]
    wsrun [ldw (base := base) (size := size), stw (base := base) (size := size), hs, h3, a1, a2, hx, hm,
      RegUpd.gpr_writeCarry, RegUpd.ca_writeCarry, RegUpd.ca_write, RegUpd.mem_writeCarry, exec_sube,
      Proof.Mont.word_writeW_self, BitVec.toNat_ofNat]
    exact ca _ (by have := (word s.mem base (x + 8 * i)).isLt; have := Bool.toNat_le s.ca; omega)

/-- `[x] -= [mo]` over `i + 1` words: `[x'] + 2^(64 (i+1)) CA = [x] + 2^(64 (i+1)) - [mo]`. -/
theorem subW_ok {base : Addr} {size x mo : Nat} (hx4 : x % 4 = 0) (hm4 : mo % 4 = 0) :
    ∀ (i : Nat) {s : State}, Ws s base size → s.gpr .r3 = off base 0 → x + 8 * (i + 1) ≤ size →
      mo + 8 * (i + 1) ≤ size → (x + 8 * (i + 1) ≤ mo ∨ mo + 8 * (i + 1) ≤ x) →
      WP isa (.block (subW x mo (i + 1))) s fun u =>
        (wordsVal u.mem base x (i + 1) + 2 ^ (64 * (i + 1)) * u.ca.toNat + wordsVal s.mem base mo (i + 1) =
          wordsVal s.mem base x (i + 1) + 2 ^ (64 * (i + 1)) ∧
          Outside base x (8 * (i + 1)) s.mem u.mem) ∧ Keep [.r4, .r5] s u
  | 0, s, hs, h3, hx, hm, _ => by
    have hsm := hs.small
    rw [subW, subW, List.nil_append]
    refine WP.mono (subStep_ok hs h3 0 hx4 hm4 (by omega) (by omega)) fun u ⟨⟨e, mu⟩, k⟩ => ⟨⟨?_, ?_⟩, k⟩
    · simp only [Nat.mul_zero, Nat.add_zero, ↓reduceIte] at e
      simp only [wordsVal, Nat.mul_zero, Nat.add_zero]
      have := (word s.mem base mo).isLt
      omega
    · rw [mu]; exact Proof.Mont.writeW_outside _ _ _ (by omega)
  | i + 1, s, hs, h3, hx, hm, hsep => by
    have hsm := hs.small
    rw [subW, WP.block_append_iff]
    refine WP.mono (subW_ok hx4 hm4 i hs h3 (by omega) (by omega) (by omega)) fun s₁ ⟨⟨e₁, O₁⟩, k₁⟩ => ?_
    refine WP.mono (subStep_ok (k₁.kp.ws hs) (by rw [k₁.gpr .r3 (by decide), h3]) (i + 1) hx4 hm4 (by omega)
      (by omega)) fun u ⟨⟨e₂, m₂⟩, k₂⟩ => ⟨⟨?_, ?_⟩, k₁.trans' k₂⟩
    · simp only [Nat.add_one_ne_zero, ↓reduceIte] at e₂
      obtain w1 : word s₁.mem base (x + 8 * (i + 1)) = word s.mem base (x + 8 * (i + 1)) := O₁.word (by omega) (by omega)
      obtain w2 : word s₁.mem base (mo + 8 * (i + 1)) = word s.mem base (mo + 8 * (i + 1)) :=
        O₁.word (by omega) (by omega)
      rw [w1, w2] at e₂
      have Ou : Outside base (x + 8 * (i + 1)) 8 s₁.mem u.mem := by
        rw [m₂]; exact Proof.Mont.writeW_outside _ _ _ (by omega)
      have hw := (word s.mem base (mo + 8 * (i + 1))).isLt
      rw [Proof.Mont.wordsVal_succ_top, Ou.wordsVal (by omega) (by omega), Proof.Mont.wordsVal_succ_top s.mem base x,
        Proof.Mont.wordsVal_succ_top s.mem base mo, Proof.Mont.pow64_succ]
      have hc := Bool.toNat_le s₁.ca
      generalize (word s.mem base (mo + 8 * (i + 1))).toNat = Mw at e₂ hw ⊢
      generalize (word u.mem base (x + 8 * (i + 1))).toNat = Uw at e₂ ⊢
      generalize s₁.ca.toNat = c at e₁ e₂ hc ⊢
      generalize u.ca.toNat = c' at e₂ ⊢
      generalize (word s.mem base (x + 8 * (i + 1))).toNat = Xw at e₂ ⊢
      have e₂' : Uw + 2 ^ 64 * c' + Mw + 1 = Xw + 2 ^ 64 + c := by omega
      have h : 2 ^ (64 * (i + 1)) * (Uw + 2 ^ 64 * c' + Mw + 1) = 2 ^ (64 * (i + 1)) * (Xw + 2 ^ 64 + c) := by
        rw [e₂']
      ring_nf at h e₁ ⊢
      omega
    · rw [m₂]
      exact (O₁.mono (o' := x) (n' := 8 * (i + 1 + 1)) (le_refl _) (by omega)).trans
        ((Proof.Mont.writeW_outside (d := x + 8 * (i + 1)) _ _ _ (by omega)).mono (by omega) (by omega))

/-- `[x] -= m` (`n + 1` words, modulo `2^(64 (n + 1))`): `([x'] + m) mod 2^(64 (n + 1)) = [x]`. -/
theorem subP_ok {s : State} {base : Addr} {size : Nat} (hs : Ws s base size) (h3 : s.gpr .r3 = off base 0)
    (M : Impl.Mont.Mod) (hn : 1 ≤ M.n) {x : Nat} (hx4 : x % 4 = 0) (hm4 : M.mo % 4 = 0)
    (hx : x + 8 * (M.n + 1) ≤ size) (hm : M.mo + 8 * M.n ≤ size)
    (hsep : x + 8 * (M.n + 1) ≤ M.mo ∨ M.mo + 8 * M.n ≤ x) :
    WP isa (.block (subP M x)) s fun u =>
      ((wordsVal u.mem base x (M.n + 1) + wordsVal s.mem base M.mo M.n) % (2 ^ (64 * M.n) * 2 ^ 64) =
        wordsVal s.mem base x (M.n + 1) ∧ Outside base x (8 * (M.n + 1)) s.mem u.mem) ∧
        Keep [.r4, .r5, .r12] s u := by
  have hsm := hs.small
  obtain ⟨i, hi⟩ : ∃ i, M.n = i + 1 := ⟨M.n - 1, by omega⟩
  rw [show subP M x = [.li .r12 0] ++ (subW x M.mo M.n ++
    [.load .d .r5 wb (x + 8 * M.n), .sube .r5 .r5 .r12, .store .d .r5 wb (x + 8 * M.n)]) by
      simp only [subP, List.append_assoc], WP.block_append_iff]
  refine wp_step (exec_li (show 0 < 2 ^ 15 by decide)) (WP.block_nil ?_)
  obtain hs₀ : Ws (s.write .r12 (BitVec.ofNat 64 0)) base size := hs.write _ _
  rw [WP.block_append_iff]
  rw [hi] at hx hm hsep ⊢
  refine WP.mono (subW_ok (x := x) (mo := M.mo) hx4 hm4 i hs₀ (by rw [write_gpr]; exact h3) (by omega) (by omega)
    (by omega)) fun s₂ ⟨⟨e₂, O₂⟩, k₂⟩ => ?_
  have a2 : (x + 8 * (i + 1)) % 4 = 0 := by omega
  have b1 : x + 8 * (i + 1) + 8 ≤ size := by omega
  obtain h3₂ : s₂.gpr .r3 = off base 0 := by rw [k₂.gpr .r3 (by decide), write_gpr]; exact h3
  obtain hs₂ : Ws s₂ base size := k₂.kp.ws hs₀
  obtain z₂ : s₂.gpr .r12 = 0 := by rw [k₂.gpr .r12 (by decide), write_gpr]; rfl
  obtain h4 : WP isa (.block [.load .d .r5 wb (x + 8 * (i + 1)), .sube .r5 .r5 .r12, .store .d .r5 wb (x + 8 * (i + 1))])
      s₂ fun u => (u.mem = s₂.mem.writeW (off base (x + 8 * (i + 1)))
        (BitVec.ofNat 64 ((word s₂.mem base (x + 8 * (i + 1))).toNat + (2 ^ 64 - 1) + s₂.ca.toNat))) ∧
        Keep [.r5] s₂ u := by
    refine WP.keep [.r5] ?_ rfl
    wsrun [ldw (base := base) (size := size), stw (base := base) (size := size), hs₂, h3₂, a2, b1, z₂,
      RegUpd.gpr_writeCarry, RegUpd.mem_writeCarry, RegUpd.ca_write, exec_sube, z64, Nat.sub_zero]
  refine WP.mono h4 fun u ⟨mu, ku⟩ => ⟨⟨?_, ?_⟩, ((Keep.write _ _ _).mono (by decide)).trans'
    ((k₂.mono (by decide)).trans' (ku.mono (by decide)))⟩
  · obtain wt : word s₂.mem base (x + 8 * (i + 1)) = word s.mem base (x + 8 * (i + 1)) := O₂.word (by omega) (by omega)
    have Ou : Outside base (x + 8 * (i + 1)) 8 s₂.mem u.mem := by
      rw [mu]; exact Proof.Mont.writeW_outside _ _ _ (by omega)
    rw [Proof.Mont.wordsVal_succ_top, Ou.wordsVal (by omega) (by omega), mu, Proof.Mont.word_writeW_self, wt,
      BitVec.toNat_ofNat, Proof.Mont.wordsVal_succ_top s.mem base x (i + 1)]
    simp only [write_mem] at e₂
    obtain hL := Proof.Mont.wordsVal_lt s₂.mem base x (i + 1)
    rw [low_high_mod hL (by decide), Nat.mod_add_mod]
    have hc := Bool.toNat_le s₂.ca
    have hR := Proof.Mont.wordsVal_lt s.mem base x (i + 1)
    have hX := (word s.mem base (x + 8 * (i + 1))).isLt
    generalize 2 ^ (64 * (i + 1)) = A at e₂ hL hR ⊢
    generalize (word s.mem base (x + 8 * (i + 1))).toNat = Xw at hX ⊢
    generalize s₂.ca.toNat = c at e₂ hc ⊢
    have key : wordsVal s₂.mem base x (i + 1) + A * (Xw + (2 ^ 64 - 1) + c) + wordsVal s.mem base M.mo (i + 1) =
        wordsVal s.mem base x (i + 1) + A * Xw + A * 2 ^ 64 := by
      have e3 : A * (Xw + (2 ^ 64 - 1) + c) + A = A * Xw + A * 2 ^ 64 + A * c := by
        rw [← Nat.mul_add_one, ← Nat.mul_add, ← Nat.mul_add]; congr 1; omega
      omega
    rw [key, Nat.add_mod_right, Nat.mod_eq_of_lt]
    have h1 := Nat.mul_le_mul_left A (show Xw ≤ 2 ^ 64 - 1 by omega)
    have h2 : A * (2 ^ 64 - 1) + A = A * 2 ^ 64 := by rw [← Nat.mul_add_one]; rfl
    omega
  · rw [mu]
    simp only [write_mem] at O₂
    exact (O₂.mono (o' := x) (n' := 8 * (i + 1 + 1)) (le_refl _) (by omega)).trans
      ((Proof.Mont.writeW_outside (d := x + 8 * (i + 1)) _ _ _ (by omega)).mono (by omega) (by omega))

/-- `[x]` (`n + 1` words) holding `r ∈ (-p, 2p)` brought to `norm p r` (its low `n` words). -/
theorem normC_ok {s : State} {base : Addr} {size : Nat} (hs : Ws s base size) (h3 : s.gpr .r3 = off base 0)
    {M : Impl.Mont.Mod} {p : Nat} (hM : Proof.Mont.ModOkW M size p s.mem base) {x : Nat} (hx4 : x % 4 = 0)
    (hm4 : M.mo % 4 = 0) (hx : x + 8 * (M.n + 1) ≤ size)
    (hsep : x + 8 * (M.n + 1) ≤ M.mo ∨ M.mo + 8 * M.n ≤ x)
    {r : Int} (hr0 : -(p : Int) < r) (hr1 : r < 2 * p)
    (hR : (wordsVal s.mem base x (M.n + 1) : Int) % ((2 ^ (64 * (M.n + 1)) : Nat) : Int) =
      r % ((2 ^ (64 * (M.n + 1)) : Nat) : Int)) :
    WP isa (.block (normC M x)) s fun u =>
      ((wordsVal u.mem base x M.n : Int) = Divstep.norm p r ∧ Outside base x (8 * (M.n + 1)) s.mem u.mem) ∧
        Keep [.r4, .r5, .r8, .r12] s u := by
  have hsm := hs.small
  have hP : wordsVal s.mem base M.mo M.n = p := hM.val
  have hmo := hM.mo
  have hn := hM.n0
  simp only [normC, List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (addIfNeg_ok hs h3 M hn hx4 hm4 hx hmo hsep) fun s₁ ⟨⟨e₁, O₁⟩, k₁⟩ => ?_
  obtain hs₁ : Ws s₁ base size := k₁.kp.ws hs
  obtain h3₁ : s₁.gpr .r3 = off base 0 := by rw [k₁.gpr .r3 (by decide), h3]
  obtain P₁ : wordsVal s₁.mem base M.mo M.n = p := by rw [O₁.wordsVal (by omega) (by omega), hP]
  rw [WP.block_append_iff]
  refine WP.mono (subP_ok hs₁ h3₁ M hn hx4 hm4 hx hmo hsep) fun s₂ ⟨⟨e₂, O₂⟩, k₂⟩ => ?_
  obtain hs₂ : Ws s₂ base size := k₂.kp.ws hs₁
  obtain h3₂ : s₂.gpr .r3 = off base 0 := by rw [k₂.gpr .r3 (by decide), h3₁]
  obtain P₂ : wordsVal s₂.mem base M.mo M.n = p := by rw [O₂.wordsVal (by omega) (by omega), P₁]
  refine WP.mono (addIfNeg_ok hs₂ h3₂ M hn hx4 hm4 hx hmo hsep) fun u ⟨⟨e₃, O₃⟩, k₃⟩ =>
    ⟨⟨?_, (O₁.trans O₂).trans O₃⟩, (k₁.mono (by decide)).trans' ((k₂.mono (by decide)).trans' (k₃.mono (by decide)))⟩
  rw [hP] at e₁
  rw [P₁] at e₂
  rw [P₂] at e₃
  obtain hpA : p < 2 ^ (64 * M.n) := hP ▸ Proof.Mont.wordsVal_lt _ _ _ _
  obtain hR₂1 : wordsVal s₂.mem base x (M.n + 1) < 2 ^ (64 * M.n) * 2 ^ 64 := by
    rw [← pow64_succR]; exact Proof.Mont.wordsVal_lt _ _ _ _
  obtain hR1 : wordsVal s.mem base x (M.n + 1) < 2 ^ (64 * M.n) * 2 ^ 64 := by
    rw [← pow64_succR]; exact Proof.Mont.wordsVal_lt _ _ _ _
  obtain key := Divstep.norm_nat (A := 2 ^ (64 * M.n)) (B := 2 ^ 64) (H := 2 ^ 63) (p := p) (r := r)
    (R := wordsVal s.mem base x (M.n + 1)) (R₁ := wordsVal s₁.mem base x (M.n + 1))
    (R₂ := wordsVal s₂.mem base x (M.n + 1)) (R₃ := wordsVal u.mem base x (M.n + 1))
    rfl rfl (Nat.two_pow_pos _) hpA hr0 hr1 hR1 (by rw [← pow64_succR]; exact hR) e₁ hR₂1 e₂ e₃
  obtain ⟨r0, r1⟩ := Divstep.norm_range hr0 hr1
  obtain hR₃ : wordsVal u.mem base x (M.n + 1) < 2 ^ (64 * M.n) := by
    have : (wordsVal u.mem base x (M.n + 1) : Int) < 2 ^ (64 * M.n) := by
      rw [key]; have : (p : Int) < 2 ^ (64 * M.n) := by exact_mod_cast hpA
      omega
    exact_mod_cast this
  obtain hlow : wordsVal u.mem base x M.n = wordsVal u.mem base x (M.n + 1) := by
    obtain h := congrArg (· % 2 ^ (64 * M.n)) (Proof.Mont.wordsVal_succ_top u.mem base x M.n)
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Proof.Mont.wordsVal_lt _ _ _ _),
      Nat.mod_eq_of_lt hR₃] at h
    exact h.symm
  rw [hlow, key]

/-! ## The negation under a mask -/

/-- `([mo] or [x]) - ([x] or 0)` over `i + 1` words, by the mask `r6`:
`[x'] + 2^(64 (i+1)) CA + ([x] or 0) = ([mo] or [x]) + 2^(64 (i+1))`. -/
theorem cnegW_ok {base : Addr} {size x mo : Nat} (hx4 : x % 4 = 0) (hm4 : mo % 4 = 0) :
    ∀ (i : Nat) {s : State}, Ws s base size → s.gpr .r3 = off base 0 → x + 8 * (i + 1) ≤ size →
      mo + 8 * (i + 1) ≤ size → (x + 8 * (i + 1) ≤ mo ∨ mo + 8 * (i + 1) ≤ x) → IsMask (s.gpr .r6) →
      WP isa (.block (cneg x mo (i + 1))) s fun u =>
        (wordsVal u.mem base x (i + 1) + 2 ^ (64 * (i + 1)) * u.ca.toNat +
            (if s.gpr .r6 = BitVec.allOnes 64 then wordsVal s.mem base x (i + 1) else 0) =
          (if s.gpr .r6 = BitVec.allOnes 64 then wordsVal s.mem base mo (i + 1) else wordsVal s.mem base x (i + 1)) +
            2 ^ (64 * (i + 1)) ∧
          Outside base x (8 * (i + 1)) s.mem u.mem) ∧ Keep [.r4, .r5] s u := by
  have ca : ∀ v : Nat, v < 2 ^ 65 →
      v % 18446744073709551616 + 18446744073709551616 * (decide (18446744073709551616 ≤ v)).toNat = v := by
    intro v hv; have := (ca_split (v := v) hv).1; simpa only [Nat.reducePow] using this
  -- A word, with the borrow in.
  have step : ∀ (i : Nat) {s : State}, Ws s base size → s.gpr .r3 = off base 0 → x + 8 * i + 8 ≤ size →
      mo + 8 * i + 8 ≤ size → IsMask (s.gpr .r6) →
      WP isa (.block [.load .d .r4 wb (x + 8 * i), .load .d .r5 wb (mo + 8 * i),
        .logic .xor .r5 .r5 .r4, .logic .and .r5 .r5 .r6, .logic .xor .r5 .r5 .r4, .logic .and .r4 .r4 .r6,
        if i = 0 then .subc .r4 .r5 .r4 else .sube .r4 .r5 .r4, .store .d .r4 wb (x + 8 * i)]) s fun u =>
        ((word u.mem base (x + 8 * i)).toNat + 2 ^ 64 * u.ca.toNat +
            (if s.gpr .r6 = BitVec.allOnes 64 then (word s.mem base (x + 8 * i)).toNat else 0) + 1 =
          (if s.gpr .r6 = BitVec.allOnes 64 then (word s.mem base (mo + 8 * i)).toNat
            else (word s.mem base (x + 8 * i)).toNat) + 2 ^ 64 + (if i = 0 then 1 else s.ca.toNat) ∧
          u.mem = s.mem.writeW (off base (x + 8 * i)) (u.gpr .r4)) ∧ Keep [.r4, .r5] s u := by
    intro i s hs h3 hx hm hmask
    have hc := Bool.toNat_le s.ca
    -- The terms of the difference, by the mask.
    obtain ⟨A, hA⟩ : ∃ A, ((word s.mem base (mo + 8 * i) ^^^ word s.mem base (x + 8 * i)) &&& s.gpr .r6) ^^^
        word s.mem base (x + 8 * i) = A := ⟨_, rfl⟩
    obtain ⟨B, hB⟩ : ∃ B, word s.mem base (x + 8 * i) &&& s.gpr .r6 = B := ⟨_, rfl⟩
    have eA : A.toNat = if s.gpr .r6 = BitVec.allOnes 64 then (word s.mem base (mo + 8 * i)).toNat
        else (word s.mem base (x + 8 * i)).toNat := by
      rcases hmask with h6 | h6 <;> rw [← hA, h6]
      · simp
      · rw [BitVec.and_allOnes, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]; rfl
    have eB : B.toNat = if s.gpr .r6 = BitVec.allOnes 64 then (word s.mem base (x + 8 * i)).toNat else 0 := by
      rcases hmask with h6 | h6 <;> rw [← hB, h6]
      · simp
      · rw [BitVec.and_allOnes]; rfl
    rw [← eA, ← eB]
    have lA := A.isLt
    have lB := B.isLt
    clear eA eB
    refine WP.keep [.r4, .r5] ?_ (by by_cases h : i = 0 <;> simp [h] <;> rfl)
    have a1 : (x + 8 * i) % 4 = 0 := by omega
    have a2 : (mo + 8 * i) % 4 = 0 := by omega
    by_cases hi : i = 0
    · subst hi
      simp only [↓reduceIte, Nat.mul_zero, Nat.add_zero] at hx hm hA hB ⊢
      wsrun [ldw (base := base) (size := size), stw (base := base) (size := size), hs, h3, hx4, hm4, hx, hm, hA, hB,
        RegUpd.gpr_writeCarry, RegUpd.ca_writeCarry, RegUpd.ca_write, RegUpd.mem_writeCarry, exec_subc,
        exec_logic, Proof.Mont.word_writeW_self, BitVec.toNat_ofNat]
      by_cases hq : 18446744073709551615 ≤ A.toNat + (18446744073709551616 - 1 - B.toNat) <;>
        simp only [hq, decide_true, decide_false, Bool.toNat_true, Bool.toNat_false] <;> omega
    · simp only [hi, ↓reduceIte]
      wsrun [ldw (base := base) (size := size), stw (base := base) (size := size), hs, h3, a1, a2, hx, hm, hA, hB,
        RegUpd.gpr_writeCarry, RegUpd.ca_writeCarry, RegUpd.ca_write, RegUpd.mem_writeCarry, exec_sube,
        exec_logic, Proof.Mont.word_writeW_self, BitVec.toNat_ofNat]
      have := ca (A.toNat + (18446744073709551616 - 1 - B.toNat) + s.ca.toNat) (by omega)
      omega
  intro i
  induction i with
  | zero =>
    intro s hs h3 hx hm _ hmask
    have hsm := hs.small
    rw [cneg, cneg, List.nil_append]
    refine WP.mono (step 0 hs h3 (by omega) (by omega) hmask) fun u ⟨⟨e, mu⟩, k⟩ => ⟨⟨?_, ?_⟩, k⟩
    · simp only [Nat.mul_zero, Nat.add_zero, ↓reduceIte] at e
      simp only [wordsVal, Nat.mul_zero, Nat.add_zero]
      omega
    · rw [mu]; exact Proof.Mont.writeW_outside _ _ _ (by omega)
  | succ i ih =>
    intro s hs h3 hx hm hsep hmask
    have hsm := hs.small
    rw [cneg, WP.block_append_iff]
    refine WP.mono (ih hs h3 (by omega) (by omega) (by omega) hmask) fun s₁ ⟨⟨e₁, O₁⟩, k₁⟩ => ?_
    obtain g6 : s₁.gpr .r6 = s.gpr .r6 := k₁.gpr _ (by decide)
    refine WP.mono (step (i + 1) (k₁.kp.ws hs) (by rw [k₁.gpr .r3 (by decide), h3]) (by omega) (by omega)
      (by rw [g6]; exact hmask)) fun u ⟨⟨e₂, m₂⟩, k₂⟩ => ⟨⟨?_, ?_⟩, k₁.trans' k₂⟩
    · simp only [Nat.add_one_ne_zero, ↓reduceIte] at e₂
      obtain w1 : word s₁.mem base (x + 8 * (i + 1)) = word s.mem base (x + 8 * (i + 1)) := O₁.word (by omega) (by omega)
      obtain w2 : word s₁.mem base (mo + 8 * (i + 1)) = word s.mem base (mo + 8 * (i + 1)) :=
        O₁.word (by omega) (by omega)
      rw [w1, w2, g6] at e₂
      have Ou : Outside base (x + 8 * (i + 1)) 8 s₁.mem u.mem := by
        rw [m₂]; exact Proof.Mont.writeW_outside _ _ _ (by omega)
      rw [Proof.Mont.wordsVal_succ_top, Ou.wordsVal (by omega) (by omega), Proof.Mont.wordsVal_succ_top s.mem base x,
        Proof.Mont.wordsVal_succ_top s.mem base mo, Proof.Mont.pow64_succ]
      generalize (word s.mem base (mo + 8 * (i + 1))).toNat = Mw at e₂ ⊢
      generalize (word u.mem base (x + 8 * (i + 1))).toNat = Uw at e₂ ⊢
      generalize s₁.ca.toNat = c at e₁ e₂ ⊢
      generalize u.ca.toNat = c' at e₂ ⊢
      generalize (word s.mem base (x + 8 * (i + 1))).toNat = Xw at e₂ ⊢
      have h := congrArg (fun z => 2 ^ (64 * (i + 1)) * z) e₂
      beta_reduce at h
      split at e₁ <;> rename_i hq <;> simp only [hq, ↓reduceIte] at h ⊢ <;> ring_nf at h e₁ ⊢ <;> omega
    · rw [m₂]
      exact (O₁.mono (o' := x) (n' := 8 * (i + 1 + 1)) (le_refl _) (by omega)).trans
        ((Proof.Mont.writeW_outside (d := x + 8 * (i + 1)) _ _ _ (by omega)).mono (by omega) (by omega))

/-! ## Batches of `60` divsteps

`Proof/Divstep/Tc.lean`'s facts about a batch's matrix and the shift of its
products, for `60` steps (`|u| + |v| ≤ 2^60`) rather than `59`. -/

/-- The arithmetic shift by 60 of `y = 2^60 z` held in `[0, 2H)` (two's
complement), its sign word appended: `z`, modulo `2H`. -/
theorem shr_words60 {H V y z D : Int} (hH : 0 < H) (hV0 : 0 ≤ V)
    (hV1 : V < 2 * H) (hVy : V % (2 * H) = y % (2 * H)) (hy1 : -H ≤ y) (hy2 : y < H) (hz : y = 2 ^ 60 * z)
    (hD : D = ((V + 2 * H * (if H ≤ V then 2 ^ 64 - 1 else 0)) / 2 ^ 60) % (2 * H)) :
    D % (2 * H) = z % (2 * H) := by
  have eV := Divstep.tc_eq hH hy1 hy2 hV0 hV1 hVy
  have sV := Divstep.tc_neg hy1 hy2 eV
  have e : V + 2 * H * (if H ≤ V then 2 ^ 64 - 1 else 0) = 2 ^ 60 * (z + (if y < 0 then 2 * H * 2 ^ 4 else 0)) := by
    have hc : (if H ≤ V then (2 : Int) ^ 64 - 1 else 0) = if y < 0 then 2 ^ 64 - 1 else 0 := by simp only [sV]
    rw [hc, eV, hz]
    split <;> ring
  rw [hD, e, Int.mul_ediv_cancel_left _ (by decide), Int.emod_emod_of_dvd _ (dvd_refl _)]
  split
  · rw [Int.add_mul_emod_self_left]
  · rw [Int.add_zero]

/-- `shr_words60` on natural numbers, as words hold them. -/
theorem shr_nat60 {H V D : Nat} {y z : Int} (hH : 0 < H) (hV1 : V < 2 * H)
    (hVy : (V : Int) % ((2 * H : Nat) : Int) = y % ((2 * H : Nat) : Int)) (hy1 : -(H : Int) ≤ y) (hy2 : y < H)
    (hz : y = 2 ^ 60 * z) (hD : D = (V + 2 * H * (if H ≤ V then 2 ^ 64 - 1 else 0)) / 2 ^ 60 % (2 * H)) :
    (D : Int) % ((2 * H : Nat) : Int) = z % ((2 * H : Nat) : Int) := by
  have hD' := congrArg (Nat.cast : Nat → Int) hD
  push_cast [Nat.cast_sub (Nat.one_le_two_pow : 1 ≤ 2 ^ 64)] at hD' hVy ⊢
  rw [← Divstep.ite_natCast_le] at hD'
  exact shr_words60 (by exact_mod_cast hH) (by omega) (by exact_mod_cast hV1) hVy hy1 hy2 hz hD'

/-- A coefficient of a batch's matrix, as a signed word. -/
theorem toInt_small60 {u : Int} (h : |u| ≤ 2 ^ 60) : (BitVec.ofInt 64 u).toInt = u := by
  rw [abs_le] at h
  have : (2 : Int) ^ 60 < 2 ^ 63 := by decide
  exact BitVec.toInt_ofInt_eq_self (by decide) (by push_cast; omega) (by push_cast; omega)

/-- A batch's combination of numbers at most `p`. -/
theorem comb_le60 {u v f g p : Int} (huv : |u| + |v| ≤ 2 ^ 60) (hf : |f| ≤ p) (hg : |g| ≤ p) :
    |u * f + v * g| ≤ 2 ^ 60 * p := by
  have hp : 0 ≤ p := le_trans (abs_nonneg _) hf
  calc |u * f + v * g| ≤ |u| * |f| + |v| * |g| := by
        rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
    _ ≤ |u| * p + |v| * p := add_le_add (mul_le_mul_of_nonneg_left hf (abs_nonneg _))
        (mul_le_mul_of_nonneg_left hg (abs_nonneg _))
    _ = (|u| + |v|) * p := by ring
    _ ≤ 2 ^ 60 * p := mul_le_mul_of_nonneg_right huv hp

/-- Within the half range of `L` words, for `p < 2^(64 (L - 1))`. -/
theorem comb_range60 {u v f g : Int} {p A : Nat} (huv : |u| + |v| ≤ 2 ^ 60) (hf : |f| ≤ p) (hg : |g| ≤ p)
    (hpA : p < A) : -((A * 2 ^ 63 : Nat) : Int) ≤ u * f + v * g ∧ u * f + v * g < ((A * 2 ^ 63 : Nat) : Int) := by
  have h := comb_le60 huv hf hg
  rw [abs_le] at h
  have hpA' : (p : Int) < A := by exact_mod_cast hpA
  have hp0 : (0 : Int) ≤ p := Int.natCast_nonneg _
  push_cast
  constructor <;> linarith

end VG.Proof.Weierstrass.PPC64LE
