module

public import VerifiedGarbage.Impl.MlKem.X86_64.Vec
public import VerifiedGarbage.Proof.Framework.AddrArith
public import VerifiedGarbage.Proof.Framework.Lit
public import VerifiedGarbage.Proof.Framework.PowLit
public import VerifiedGarbage.Proof.Framework.RegSetOrder
public import VerifiedGarbage.Proof.Framework.RegionsSub
public import VerifiedGarbage.Proof.Framework.Semantics
public import VerifiedGarbage.Proof.Framework.Sig
public import VerifiedGarbage.Proof.Framework.TacticTemplate
public import VerifiedGarbage.Proof.Framework.X86_64.Masked
public import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
public import VerifiedGarbage.Proof.Framework.X86_64.Sse
public import VerifiedGarbage.Proof.Framework.X86_64.Words
public import VerifiedGarbage.Proof.MlKem.X86_64.Wp
public import VerifiedGarbage.Spec.MlKem
public import VerifiedGarbage.TCB.X86_64.Sse
import Batteries.Tactic.SeqFocus
import VerifiedGarbage.Proof.Framework.GetElem
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.MlKem.Arith
public meta import VerifiedGarbage.Proof.Framework.TacticTemplate

/-!
# ML-KEM on x86-64: arithmetic modulo `q` in 16-bit words

What `vmont`, `vcadd` and `vcsub` (`Impl/MlKem/X86_64/Vec.lean`) compute in
each word (`montW`, `caddW`, `csubW`), on the words' signed values
(`BitVec.toInt`):

* `montW_spec`: `montW d z` is in `(-q, q)` and congruent to
  `d · z · 2⁻¹⁶` modulo `q`, if `|d · z| < q · 2¹⁵`;
* `caddW_spec`, `csubW_spec`: the value modulo `q`, in `[0, q)`, of a word in
  `(-q, q)` or `[0, 2q)`.
-/

@[expose] public section

namespace VG.Proof.MlKem.X86_64.W

open VG VG.X86_64 VG.Proof.MlKem

/-- `q` as a word. -/
def qW : BitVec 16 := 3329

/-- `q⁻¹ mod 2¹⁶` as a word. -/
def qinvW : BitVec 16 := 62209

/-- The word `vmont` leaves of the words `d` and `z`. -/
def montW (d z : BitVec 16) : BitVec 16 :=
  (mulWordsSigned d z).extractLsb' 16 16 -
    (mulWordsSigned ((mulWordsSigned ((mulWordsSigned d z).extractLsb' 0 16) qinvW).extractLsb' 0 16)
      qW).extractLsb' 16 16

/-- The word `vcadd` leaves of `d`. -/
def caddW (d : BitVec 16) : BitVec 16 := d + ((d.sshiftRight (min 15 16)) &&& qW)

/-- The word `vcsub` leaves of `d`. -/
def csubW (d : BitVec 16) : BitVec 16 := caddW (d - qW)

/-! ## Words as integers -/

theorem toInt16 (x : BitVec 16) :
    x.toInt = if x.toNat < 32768 then (x.toNat : Int) else (x.toNat : Int) - 65536 := by
  rw [BitVec.toInt_eq_toNat_cond]
  have := x.isLt
  split <;> split <;> first | rfl | omega_arith

theorem toInt32 (x : BitVec 32) :
    x.toInt = if x.toNat < 2147483648 then (x.toNat : Int) else (x.toNat : Int) - 4294967296 := by
  rw [BitVec.toInt_eq_toNat_cond]
  have := x.isLt
  split <;> split <;> first | rfl | omega_arith

theorem toInt16_bounds (x : BitVec 16) : -32768 ≤ x.toInt ∧ x.toInt < 32768 := by
  rw [toInt16]; have := x.isLt; split <;> omega_arith

/-- The product of two words is at most `2³⁰` in magnitude. -/
theorem mul_bounds (a b : BitVec 16) : -(2 ^ 30 : Int) ≤ a.toInt * b.toInt ∧ a.toInt * b.toInt ≤ 2 ^ 30 := by
  have ha := toInt16_bounds a
  have hb := toInt16_bounds b
  have hn : (a.toInt * b.toInt).natAbs ≤ 32768 * 32768 := by
    rw [Int.natAbs_mul]; exact Nat.mul_le_mul (by omega_arith) (by omega_arith)
  have h1 := Int.le_natAbs (a := a.toInt * b.toInt)
  have h2 := Int.le_natAbs (a := -(a.toInt * b.toInt))
  rw [Int.natAbs_neg] at h2
  omega_arith

theorem toInt_mulWordsSigned (a b : BitVec 16) : (mulWordsSigned a b).toInt = a.toInt * b.toInt := by
  rw [mulWordsSigned, BitVec.toInt_mul, BitVec.toInt_signExtend_of_le (by decide),
    BitVec.toInt_signExtend_of_le (by decide)]
  have := mul_bounds a b
  apply Int.bmod_eq_of_le
  · rw [show (((2 ^ 32 : Nat) : Int) / 2) = 2147483648 from rfl]; omega_arith
  · rw [show ((((2 ^ 32 : Nat) : Int) + 1) / 2) = 2147483648 from rfl]; omega_arith

/-- The high word of a doubleword: its value divided by `2¹⁶`, rounded down. -/
theorem toInt_hi (x : BitVec 32) : (x.extractLsb' 16 16).toInt = x.toInt / 65536 := by
  rw [toInt16, toInt32, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  have := x.isLt
  simp only [Nat.reducePow]
  split <;> split <;> omega_arith

/-- The low word of a doubleword: its value modulo `2¹⁶`. -/
theorem toInt_lo (x : BitVec 32) : ((x.extractLsb' 0 16).toInt - x.toInt) % 65536 = 0 := by
  rw [toInt16, toInt32, BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
  have := x.isLt
  simp only [Nat.reducePow]
  split <;> split <;> omega_arith

theorem toInt_sub16 {a b : BitVec 16} (h1 : -32768 ≤ a.toInt - b.toInt) (h2 : a.toInt - b.toInt < 32768) :
    (a - b).toInt = a.toInt - b.toInt := by
  rw [BitVec.toInt_sub]; exact Int.bmod_eq_of_le (by simpa using h1) (by simpa using h2)

theorem toInt_add16 {a b : BitVec 16} (h1 : -32768 ≤ a.toInt + b.toInt) (h2 : a.toInt + b.toInt < 32768) :
    (a + b).toInt = a.toInt + b.toInt := by
  rw [BitVec.toInt_add]; exact Int.bmod_eq_of_le (by simpa using h1) (by simpa using h2)

theorem qW_toInt : qW.toInt = 3329 := by decide
theorem qinvW_toInt : qinvW.toInt = -3327 := by decide

/-! ## Montgomery reduction -/

/-- `montW d z` is in `(-q, q)` and `2¹⁶ · montW d z ≡ d · z (mod q)`. -/
theorem montW_spec {d z : BitVec 16} (h1 : -(3329 * 32768) < d.toInt * z.toInt)
    (h2 : d.toInt * z.toInt < 3329 * 32768) :
    -3329 < (montW d z).toInt ∧ (montW d z).toInt < 3329 ∧
      ((montW d z).toInt * 65536 - d.toInt * z.toInt) % 3329 = 0 := by
  generalize hP : d.toInt * z.toInt = P at h1 h2
  have eP : (mulWordsSigned d z).toInt = P := by rw [toInt_mulWordsSigned, hP]
  generalize hL : (mulWordsSigned d z).extractLsb' 0 16 = L
  have hL' := toInt_lo (mulWordsSigned d z)
  rw [hL, eP] at hL'
  have bL := toInt16_bounds L
  generalize hT : (mulWordsSigned L qinvW).extractLsb' 0 16 = T
  have hT' := toInt_lo (mulWordsSigned L qinvW)
  rw [hT, toInt_mulWordsSigned, qinvW_toInt] at hT'
  have bT := toInt16_bounds T
  have hH := toInt_hi (mulWordsSigned d z)
  rw [eP] at hH
  have hM := toInt_hi (mulWordsSigned T qW)
  rw [toInt_mulWordsSigned, qW_toInt] at hM
  have e : montW d z = (mulWordsSigned d z).extractLsb' 16 16 - (mulWordsSigned T qW).extractLsb' 16 16 := by
    rw [montW, hL, hT]
  have hc : (P - T.toInt * 3329) % 65536 = 0 := by omega_arith
  have hd : P / 65536 - T.toInt * 3329 / 65536 = (P - T.toInt * 3329) / 65536 := by omega_arith
  rw [e, toInt_sub16 (by omega_arith) (by omega_arith), hH, hM, hd]
  omega_arith

/-! ## Conditional additions of `q` -/

theorem sshiftRight15 (d : BitVec 16) :
    d.sshiftRight (min 15 16) = if d.toInt < 0 then -1 else 0 := by
  rw [show min 15 16 = 15 from rfl]
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_sshiftRight]
  have := toInt16_bounds d
  split
  · rw [show (-1 : BitVec 16).toInt = -1 by decide, Int.shiftRight_eq_div_pow]; omega_arith
  · rw [show (0 : BitVec 16).toInt = 0 by decide, Int.shiftRight_eq_div_pow]; omega_arith

/-- `caddW d` is the value of `d ∈ [-q, q)` modulo `q`. -/
theorem caddW_spec {d : BitVec 16} (h1 : -3329 ≤ d.toInt) (h2 : d.toInt < 3329) :
    (caddW d).toInt = d.toInt % 3329 := by
  rw [caddW, sshiftRight15]
  split
  · rw [show (-1 : BitVec 16) &&& qW = qW by decide, toInt_add16 (by rw [qW_toInt]; omega_arith)
      (by rw [qW_toInt]; omega_arith), qW_toInt]
    omega_arith
  · rw [show d + ((0 : BitVec 16) &&& qW) = d by rw [show (0 : BitVec 16) &&& qW = 0 by decide]; simp]
    omega_arith

/-- `csubW d` is the value of `d ∈ [0, 2q)` modulo `q`. -/
theorem csubW_spec {d : BitVec 16} (h1 : 0 ≤ d.toInt) (h2 : d.toInt < 2 * 3329) :
    (csubW d).toInt = d.toInt % 3329 := by
  have e := toInt_sub16 (a := d) (b := qW) (by rw [qW_toInt]; omega_arith) (by rw [qW_toInt]; omega_arith)
  rw [qW_toInt] at e
  rw [csubW, caddW_spec (d := d - qW) (by rw [e]; omega_arith) (by rw [e]; omega_arith), e]
  omega_arith

/-! ## Coefficients -/

open VG.Spec.MlKem (Zq)

theorem toInt_of_lt {a : BitVec 16} (h : a.toNat < 3329) : a.toInt = a.toNat := by
  rw [toInt16, ite_eq_left_of_eq_true _ _ (by simp; omega_arith)]

theorem toNat_of_toInt {a : BitVec 16} (h : 0 ≤ a.toInt) : (a.toNat : Int) = a.toInt := by
  rw [toInt16] at h ⊢; have := a.isLt; split at h <;> [rw [ite_eq_left_of_eq_true _ _ (by simp; omega_arith)]; omega_arith]

/-- Cancelling `2¹⁶` modulo `q`: `2¹⁶ · 169 ≡ 1 (mod q)`. -/
theorem cancel_R {r P Y : Int} (h1 : (r * 65536 - P) % 3329 = 0) (h2 : (P - Y * 65536) % 3329 = 0) :
    r % 3329 = Y % 3329 := by
  omega_arith

/-- `b · (ζ · 2¹⁶ mod q) ≡ y · ζ · 2¹⁶ (mod q)` for `b ≡ y (mod q)`. -/
theorem mul_zm {b y ζ z : Int} (hby : (b - y) % 3329 = 0) (hz : z = ζ * 65536 % 3329) :
    (b * z - y * ζ * 65536) % 3329 = 0 := by
  have e : b * z - y * ζ * 65536 = (b - y) * z + y * (z - ζ * 65536) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_assoc y ζ]; omega_arith
  rw [e]
  apply Int.emod_eq_zero_of_dvd
  refine Int.dvd_add (Int.dvd_mul_of_dvd_left (Int.dvd_of_emod_eq_zero hby))
    (Int.dvd_mul_of_dvd_right (Int.dvd_of_emod_eq_zero ?_))
  rw [hz]; omega_arith

/-- `ζ · y mod q`, from a word `b ≡ y (mod q)` in `(-q, q)` and the word
`ζ · 2¹⁶ mod q`. -/
theorem mulZ_spec {b z : BitVec 16} {y ζ : Zq} (hb1 : -3329 < b.toInt) (hb2 : b.toInt < 3329)
    (hby : (b.toInt - (y.val : Int)) % 3329 = 0) (hz : z.toNat = ζ.val * 65536 % 3329) :
    (caddW (montW b z)).toInt = (ζ * y).val := by
  have hzl : z.toNat < 3329 := by rw [hz]; exact Nat.mod_lt _ (by decide)
  have hzi := toInt_of_lt hzl
  have hn : (b.toInt * z.toInt).natAbs ≤ 3328 * 3328 := by
    rw [Int.natAbs_mul]; exact Nat.mul_le_mul (by omega_arith) (by omega_arith)
  have h1 := Int.le_natAbs (a := b.toInt * z.toInt)
  have h2 := Int.le_natAbs (a := -(b.toInt * z.toInt))
  rw [Int.natAbs_neg] at h2
  obtain ⟨m1, m2, m3⟩ := montW_spec (d := b) (z := z) (by omega_arith) (by omega_arith)
  have hzI : z.toInt = (ζ.val : Int) * 65536 % 3329 := by rw [hzi]; omega_arith
  have hm := mul_zm (ζ := (ζ.val : Int)) hby hzI
  rw [caddW_spec (Int.le_of_lt m1) m2, val_mul, cancel_R m3 hm, Int.natCast_emod, Int.natCast_mul,
    Int.mul_comm (ζ.val : Int)]
  rfl

/-- The value modulo `q` of a sum or a difference of two words less than `q`. -/
theorem addsub_int {A T : Int} (hA : 0 ≤ A ∧ A < 3329) (hT : 0 ≤ T ∧ T < 3329) :
    (-32768 ≤ A + T ∧ A + T < 32768 ∧ 0 ≤ A + T ∧ A + T < 2 * 3329) ∧
      (-32768 ≤ A - T ∧ A - T < 32768 ∧ -3329 ≤ A - T ∧ A - T < 3329) := by
  omega_arith

/-- The two words of a butterfly of Algorithm 9 (`vbfly`): `x + ζ y` and
`x - ζ y`, from the words `x`, `y` and `ζ · 2¹⁶ mod q`. -/
theorem bflyW {a b z : BitVec 16} {x y ζ : Zq} (ha : a.toNat = x.val) (hb : b.toNat = y.val)
    (hz : z.toNat = ζ.val * 65536 % 3329) :
    (csubW (a + caddW (montW b z))).toNat = (x + ζ * y).val ∧
      (caddW (a - caddW (montW b z))).toNat = (x - ζ * y).val := by
  have hx := val_lt x
  have hy := val_lt y
  have ai := toInt_of_lt (a := a) (by rw [ha]; exact hx)
  have bi := toInt_of_lt (a := b) (by rw [hb]; exact hy)
  rw [ha] at ai
  rw [hb] at bi
  have ht := mulZ_spec (b := b) (y := y) (ζ := ζ) (by rw [bi]; omega_arith) (by rw [bi]; omega_arith)
    (by rw [bi, Int.sub_self]; rfl) hz
  have hzy := val_lt (ζ * y)
  generalize caddW (montW b z) = t at ht
  obtain ⟨⟨p1, p2, p3, p4⟩, ⟨m1, m2, m3, m4⟩⟩ :=
    addsub_int (A := a.toInt) (T := t.toInt) (by rw [ai]; omega_arith)
      (by rw [ht]; exact ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr hzy⟩)
  rw [← toInt_add16 p1 p2] at p3 p4
  rw [← toInt_sub16 m1 m2] at m3 m4
  have c1 := csubW_spec p3 p4
  have c2 := caddW_spec m3 m4
  rw [toInt_add16 p1 p2] at c1
  rw [toInt_sub16 m1 m2] at c2
  have n1 := toNat_of_toInt (a := csubW (a + t)) (by rw [c1]; exact Int.emod_nonneg _ (by decide))
  have n2 := toNat_of_toInt (a := caddW (a - t)) (by rw [c2]; exact Int.emod_nonneg _ (by decide))
  have v1 : (x + ζ * y).val = (x.val + (ζ * y).val) % 3329 := val_add' _ _
  have v2 : (x - ζ * y).val = (x.val + (3329 - (ζ * y).val)) % 3329 := val_sub' _ _
  rw [v1, v2]
  rw [c1, ai, ht] at n1
  rw [c2, ai, ht] at n2
  generalize (ζ * y).val = Z at *
  generalize x.val = X at *
  constructor <;> omega_using [n1, n2, hx, hzy]

/-- The two words of a butterfly of Algorithm 10 (`vibfly`): `x + y` and
`ζ (y - x)`. -/
theorem ibflyW {a b z : BitVec 16} {x y ζ : Zq} (ha : a.toNat = x.val) (hb : b.toNat = y.val)
    (hz : z.toNat = ζ.val * 65536 % 3329) :
    (csubW (a + b)).toNat = (x + y).val ∧ (caddW (montW (b - a) z)).toNat = (ζ * (y - x)).val := by
  have hx := val_lt x
  have hy := val_lt y
  have ai := toInt_of_lt (a := a) (by rw [ha]; exact hx)
  have bi := toInt_of_lt (a := b) (by rw [hb]; exact hy)
  rw [ha] at ai
  rw [hb] at bi
  have p1 : -32768 ≤ a.toInt + b.toInt := by rw [ai, bi]; omega_arith
  have p2 : a.toInt + b.toInt < 32768 := by rw [ai, bi]; omega_arith
  have m1 : -32768 ≤ b.toInt - a.toInt := by rw [ai, bi]; omega_arith
  have m2 : b.toInt - a.toInt < 32768 := by rw [ai, bi]; omega_arith
  have c1 := csubW_spec (d := a + b) (by rw [toInt_add16 p1 p2, ai, bi]; omega_arith)
    (by rw [toInt_add16 p1 p2, ai, bi]; omega_arith)
  rw [toInt_add16 p1 p2, ai, bi] at c1
  have n1 := toNat_of_toInt (a := csubW (a + b)) (by rw [c1]; exact Int.emod_nonneg _ (by decide))
  rw [c1] at n1
  have hm := mulZ_spec (b := b - a) (y := y - x) (ζ := ζ) (by rw [toInt_sub16 m1 m2, ai, bi]; omega_arith)
    (by rw [toInt_sub16 m1 m2, ai, bi]; omega_arith)
    (by
      have v : (y - x).val = (y.val + (3329 - x.val)) % 3329 := val_sub' _ _
      rw [toInt_sub16 m1 m2, ai, bi, v]; omega_arith) hz
  have hzy := val_lt (ζ * (y - x))
  have n2 := toNat_of_toInt (a := caddW (montW (b - a) z)) (by rw [hm]; exact Int.natCast_nonneg _)
  rw [hm] at n2
  have v1 : (x + y).val = (x.val + y.val) % 3329 := val_add' _ _
  rw [v1]
  generalize (ζ * (y - x)).val = Z at *
  generalize x.val = X at *
  generalize y.val = Y at *
  constructor <;> omega_using [n1, n2, hx, hy]

end VG.Proof.MlKem.X86_64.W

end

/-!
# ML-KEM on x86-64: coefficients in the words of SSE registers

A register holds eight coefficients (`Lanes`), and the butterflies `vbfly` and
`vibfly` compute eight butterflies of the specification at once (`vbfly_ok`,
`vibfly_ok`), from `q` and `q⁻¹` in `xmm15` and `xmm14` (`VConsts`), which
`vconsts` leaves there (`vconsts_ok`).

Blocks of SSE instructions only are run with `vrun`, which keeps the state a
chain of `setXmm`, whose registers the words' lemmas (`word_paddw`, …) read
lane by lane.
-/

@[expose] public section

namespace VG.Proof.MlKem.X86_64

open VG VG.X86_64 VG.Impl.MlKem.X86_64
open VG.Spec.MlKem
open W (qW qinvW)

/-- The words of `x` are the values of the coefficients `f 0, …, f 7`. -/
def Lanes (x : BitVec 128) (f : Nat → Zq) : Prop := ∀ i < 8, (word x i).toNat = (f i).val

/-- The words of `x` are related by `R` to `f 0, …, f 7`: `Lanes` is
`LanesR canW`, and lazy reduction keeps other values in words. -/
def LanesR {α : Type} (R : BitVec 16 → α → Prop) (x : BitVec 128) (f : Nat → α) : Prop :=
  ∀ i < 8, R (word x i) (f i)

/-- Transports a relation along an equality of its second argument. -/
theorem rel_of_eq {α β : Type} {R : α → β → Prop} {a : α} {u v : β} (h : R a u) (e : u = v) : R a v := e ▸ h

/-- The word holds the canonical value of the coefficient. -/
def canW (w : BitVec 16) (v : Zq) : Prop := w.toNat = v.val

/-- The words of `x` are the zetas `ζ i · 2¹⁶ mod q` (Montgomery form). -/
def ZLanes (x : BitVec 128) (ζ : Nat → Zq) : Prop :=
  ∀ i < 8, (word x i).toNat = (ζ i).val * 65536 % 3329

/-- `q` in every word. -/
def qV : BitVec 128 := 0x0D010D010D010D010D010D010D010D01#128

/-- `q⁻¹ mod 2¹⁶` in every word. -/
def qinvV : BitVec 128 := 0xF301F301F301F301F301F301F301F301#128

theorem word_qV {i : Nat} (hi : i < 8) : word qV i = qW := by
  rcases (by omega_using [hi] : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem word_qinvV {i : Nat} (hi : i < 8) : word qinvV i = qinvW := by
  rcases (by omega_using [hi] : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- The constants of the vector code are in place. -/
structure VConsts (s : State) : Prop where
  q : s.xmm .xmm15 = qV
  qinv : s.xmm .xmm14 = qinvV

/-- Everything but the SSE registers is as it was. -/
structure XKeep (s s' : State) : Prop where
  gpr : s'.gpr = s.gpr
  mem : s'.mem = s.mem
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr
  mxcsr : s'.mxcsr = s.mxcsr

theorem XKeep.refl (s : State) : XKeep s s := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem XKeep.trans {s₁ s₂ s₃ : State} (h₁ : XKeep s₁ s₂) (h₂ : XKeep s₂ s₃) : XKeep s₁ s₃ :=
  ⟨h₂.gpr.trans h₁.gpr, h₂.mem.trans h₁.mem, h₂.rd.trans h₁.rd, h₂.wr.trans h₁.wr,
    h₂.mxcsr.trans h₁.mxcsr⟩

theorem xmm_setXmm (s : State) (d : XReg) (v : BitVec 128) (r : XReg) :
    (s.setXmm d v).xmm r = if r = d then v else s.xmm r := rfl
theorem mxcsr_setXmm (s : State) (d : XReg) (v : BitVec 128) : (s.setXmm d v).mxcsr = s.mxcsr := rfl

/-- Runs a block of SSE instructions. -/
tactic_template "vrun" " [" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
                       apply WP.of_runBlock
                       set_option linter.unusedSimpArgs false in
                       simp (config := { decide := true }) only [runBlock_cons, runStep_some, runBlock_nil, exec, XOp.exec,
                         Option.some.injEq, exists_eq_left', RegUpd.gpr_setXmm, RegUpd.mem_setXmm, RegUpd.rd_setXmm,
                         RegUpd.wr_setXmm, mxcsr_setXmm, xmm_setXmm, ite_true, ite_false, reduceCtorEq, $ls,*]))

tactic_template "vrun" : tactic => `(tactic| vrun [])

/-! ## Montgomery products and conditional additions, word by word -/

/-- The words of `x` are `f 0, …, f 7`. -/
def WLanes (x : BitVec 128) (f : Nat → BitVec 16) : Prop := ∀ i < 8, word x i = f i

/-- Only the SSE registers `rs` changed. -/
structure XOnly (rs : List XReg) (s s' : State) : Prop extends XKeep s s' where
  xmm : ∀ r ∉ rs, s'.xmm r = s.xmm r

theorem XOnly.trans {rs rs' : List XReg} {s₁ s₂ s₃ : State} (h₁ : XOnly rs s₁ s₂) (h₂ : XOnly rs' s₂ s₃) :
    XOnly (rs ++ rs') s₁ s₃ :=
  { toXKeep := h₁.toXKeep.trans h₂.toXKeep
    xmm := fun r hr => by
      rw [List.mem_append, not_or] at hr
      rw [h₂.xmm r hr.2, h₁.xmm r hr.1] }

theorem XOnly.mono {rs rs' : List XReg} {s s' : State} (h : XOnly rs s s') (hs : ∀ r ∈ rs, r ∈ rs') :
    XOnly rs' s s' := { toXKeep := h.toXKeep, xmm := fun r hr => h.xmm r fun h' => hr (hs r h') }

theorem XOnly.refl (rs : List XReg) (s : State) : XOnly rs s s :=
  { toXKeep := XKeep.refl s, xmm := fun _ _ => rfl }

theorem XOnly.setXmm {rs : List XReg} {s s' : State} {d : XReg} (hd : d ∈ rs) (h : XOnly rs s s')
    (v : BitVec 128) : XOnly rs s (s'.setXmm d v) :=
  { gpr := h.gpr, mem := h.mem, rd := h.rd, wr := h.wr, mxcsr := h.mxcsr
    xmm := fun r hr => by
      rw [xmm_setXmm, ifn (fun (e : r = d) => hr (e ▸ hd))]; exact h.xmm r hr }

/-- `XOnly` of a chain of `setXmm` of the registers `rs`. -/
tactic_template "xonly" : tactic => `(tactic| (repeat (refine XOnly.setXmm (by simp) ?_ _)) <;> exact XOnly.refl _ _)

theorem VConsts.setXmm {s : State} (hc : VConsts s) {d : XReg} (h14 : XReg.xmm14 ≠ d)
    (h15 : XReg.xmm15 ≠ d) (v : BitVec 128) : VConsts (s.setXmm d v) :=
  ⟨by rw [xmm_setXmm, ifn h15]; exact hc.q, by rw [xmm_setXmm, ifn h14]; exact hc.qinv⟩

theorem XOnly.consts {rs : List XReg} {s s' : State} (h : XOnly rs s s') (hc : VConsts s)
    (h14 : XReg.xmm14 ∉ rs) (h15 : XReg.xmm15 ∉ rs) : VConsts s' :=
  ⟨by rw [h.xmm _ h15, hc.q], by rw [h.xmm _ h14, hc.qinv]⟩

theorem vmont_ok {d z t : XReg} (h2 : t ≠ d) (h3 : z ≠ t) (h5 : XReg.xmm15 ≠ d) (h6 : XReg.xmm14 ≠ t)
    (h7 : XReg.xmm15 ≠ t) {s : State} (hc : VConsts s) :
    WP isa (.block (vmont d z t)) s fun s' =>
      WLanes (s'.xmm d) (fun i => W.montW (word (s.xmm d) i) (word (s.xmm z) i)) ∧ XOnly [d, t] s s' := by
  simp only [vmont, xmov, xb]
  vrun [h2, h3, h5, h6, h7, h2.symm, h3.symm, h5.symm, h6.symm, h7.symm]
  refine ⟨fun i hi => ?_, ?_⟩
  swap
  · xonly
  rw [hc.q, hc.qinv]
  simp only [word_psubw _ _ hi, word_pmulhw _ _ hi, word_pmullw _ _ hi, word_movdqa, word_qV hi,
    word_qinvV hi]
  rfl

theorem vcadd_ok {d t : XReg} (h1 : t ≠ d) (h5 : XReg.xmm15 ≠ t) {s : State} (hc : VConsts s) :
    WP isa (.block (vcadd d t)) s fun s' =>
      WLanes (s'.xmm d) (fun i => W.caddW (word (s.xmm d) i)) ∧ XOnly [d, t] s s' := by
  simp only [vcadd, xmov, xb]
  vrun [h1, h5, h1.symm, h5.symm]
  refine ⟨fun i hi => ?_, ?_⟩
  swap
  · xonly
  rw [hc.q]
  simp only [word_paddw _ _ hi, word_pand _ _, word_psraw _ _ hi, word_movdqa, word_qV hi]
  rfl

theorem vcsub_ok {d t : XReg} (h1 : t ≠ d) (h4 : XReg.xmm15 ≠ d) (h5 : XReg.xmm15 ≠ t)
    (h6 : XReg.xmm14 ≠ d) {s : State} (hc : VConsts s) :
    WP isa (.block (vcsub d t)) s fun s' =>
      WLanes (s'.xmm d) (fun i => W.csubW (word (s.xmm d) i)) ∧ XOnly [d, t] s s' := by
  rw [vcsub, show (xb .psubw d .xmm15 :: vcadd d t) = [xb .psubw d .xmm15] ++ vcadd d t from rfl,
    WP.block_append_iff]
  simp only [xb]
  vrun [h4, h4.symm]
  refine WP.mono (vcadd_ok h1 h5 ⟨by rw [xmm_setXmm, ifn h4]; exact hc.q,
    by rw [xmm_setXmm, ifn h6]; exact hc.qinv⟩) fun s' ⟨hl, ho⟩ => ⟨fun i hi => ?_, ?_⟩
  · rw [hl i hi, xmm_setXmm, ifp rfl]; dsimp only; rw [word_psubw _ _ hi, hc.q, word_qV hi]; rfl
  · exact (XOnly.setXmm (by simp) (XOnly.refl [d] s) _ |>.trans ho).mono (by simp)

/-! ## Butterflies -/

theorem vbfly_ok {s : State} (hc : VConsts s) {x y ζ : Nat → Zq} (hx : Lanes (s.xmm .xmm0) x)
    (hy : Lanes (s.xmm .xmm1) y) (hz : ZLanes (s.xmm .xmm13) ζ) :
    WP isa (.block vbfly) s fun s' => Lanes (s'.xmm .xmm0) (fun i => x i + ζ i * y i) ∧
      Lanes (s'.xmm .xmm3) (fun i => x i - ζ i * y i) ∧ XOnly [.xmm1, .xmm2, .xmm0, .xmm3] s s' := by
  rw [vbfly, List.append_assoc, List.append_assoc, WP.block_append_iff]
  refine WP.mono (vmont_ok (d := .xmm1) (z := .xmm13) (t := .xmm2) (by decide) (by decide) (by decide)
    (by decide) (by decide) hc) fun s1 ⟨l1, o1⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (vcadd_ok (d := .xmm1) (t := .xmm2) (by decide) (by decide)
    (o1.consts hc (by decide) (by decide))) fun s2 ⟨l2, o2⟩ => ?_
  have o12 := o1.trans o2
  rw [show (xmov .xmm3 .xmm0 :: xb .paddw .xmm0 .xmm1 :: vcsub .xmm0 .xmm2) ++
      (xb .psubw .xmm3 .xmm1 :: vcadd .xmm3 .xmm2) =
      [xmov .xmm3 .xmm0, xb .paddw .xmm0 .xmm1] ++ (vcsub .xmm0 .xmm2 ++
        ([xb .psubw .xmm3 .xmm1] ++ vcadd .xmm3 .xmm2)) from rfl, WP.block_append_iff]
  simp only [xmov, xb]
  vrun
  have c2 := o12.consts hc (by decide) (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (vcsub_ok (d := .xmm0) (t := .xmm2) (by decide) (by decide) (by decide) (by decide)
    ((c2.setXmm (d := .xmm3) (by decide) (by decide) _).setXmm (d := .xmm0) (by decide) (by decide) _))
    fun s3 ⟨l3, o3⟩ => ?_
  rw [WP.block_append_iff]
  vrun
  have c3 := o3.consts ((c2.setXmm (d := .xmm3) (by decide) (by decide) _).setXmm (d := .xmm0) (by decide)
    (by decide) _) (by decide) (by decide)
  refine WP.mono (vcadd_ok (d := .xmm3) (t := .xmm2) (by decide) (by decide)
    (c3.setXmm (d := .xmm3) (by decide) (by decide) _)) fun s4 ⟨l4, o4⟩ => ?_
  -- the words of the registers along the way
  have w0 : s2.xmm .xmm0 = s.xmm .xmm0 := o12.xmm _ (by decide)
  have w13 : s1.xmm .xmm13 = s.xmm .xmm13 := o1.xmm _ (by decide)
  have w31 : s3.xmm .xmm1 = s2.xmm .xmm1 := by rw [o3.xmm _ (by decide), xmm_setXmm, xmm_setXmm]; rfl
  have w33 : s3.xmm .xmm3 = s2.xmm .xmm0 := by rw [o3.xmm _ (by decide), xmm_setXmm, xmm_setXmm]; rfl
  have w40 : s4.xmm .xmm0 = s3.xmm .xmm0 := by rw [o4.xmm _ (by decide), xmm_setXmm]; rfl
  have t : ∀ i < 8, word (s2.xmm .xmm1) i = W.caddW (W.montW (word (s.xmm .xmm1) i) (word (s.xmm .xmm13) i)) :=
    fun i hi => by rw [l2 i hi]; dsimp only; rw [l1 i hi]
  refine ⟨fun i hi => ?_, fun i hi => ?_, ?_⟩
  · rw [w40, l3 i hi, xmm_setXmm]; dsimp only
    rw [ifp rfl, word_paddw _ _ hi, t i hi, w0]
    exact (W.bflyW (hx i hi) (hy i hi) (hz i hi)).1
  · rw [l4 i hi, xmm_setXmm, ifp rfl]; dsimp only
    rw [word_psubw _ _ hi, w31, w33, t i hi, w0]
    exact (W.bflyW (hx i hi) (hy i hi) (hz i hi)).2
  · refine ((o12.trans ((XOnly.setXmm (by simp) (XOnly.setXmm (by simp) (XOnly.refl [.xmm3, .xmm0] s2) _) _).trans
      (o3.trans ((XOnly.setXmm (by simp) (XOnly.refl [.xmm3] s3) _).trans o4)))).mono ?_)
    simp

theorem vibfly_ok {s : State} (hc : VConsts s) {x y ζ : Nat → Zq} (hx : Lanes (s.xmm .xmm0) x)
    (hy : Lanes (s.xmm .xmm1) y) (hz : ZLanes (s.xmm .xmm13) ζ) :
    WP isa (.block vibfly) s fun s' => Lanes (s'.xmm .xmm0) (fun i => x i + y i) ∧
      Lanes (s'.xmm .xmm3) (fun i => ζ i * (y i - x i)) ∧ XOnly [.xmm1, .xmm2, .xmm0, .xmm3] s s' := by
  rw [vibfly, show (xmov .xmm3 .xmm1 :: xb .psubw .xmm3 .xmm0 :: xb .paddw .xmm0 .xmm1 :: vcsub .xmm0 .xmm2) =
      [xmov .xmm3 .xmm1, xb .psubw .xmm3 .xmm0, xb .paddw .xmm0 .xmm1] ++ vcsub .xmm0 .xmm2 from rfl,
    List.append_assoc, List.append_assoc, WP.block_append_iff]
  simp only [xmov, xb]
  vrun
  rw [WP.block_append_iff]
  refine WP.mono (vcsub_ok (d := .xmm0) (t := .xmm2) (by decide) (by decide) (by decide) (by decide)
    (((hc.setXmm (d := .xmm3) (by decide) (by decide) _).setXmm (d := .xmm3) (by decide) (by decide)
      _).setXmm (d := .xmm0) (by decide) (by decide) _)) fun s1 ⟨l1, o1⟩ => ?_
  have c1 := o1.consts (((hc.setXmm (d := .xmm3) (by decide) (by decide) _).setXmm (d := .xmm3) (by decide)
    (by decide) _).setXmm (d := .xmm0) (by decide) (by decide) _) (by decide) (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (vmont_ok (d := .xmm3) (z := .xmm13) (t := .xmm2) (by decide) (by decide) (by decide)
    (by decide) (by decide) c1) fun s2 ⟨l2, o2⟩ => ?_
  refine WP.mono (vcadd_ok (d := .xmm3) (t := .xmm2) (by decide) (by decide)
    (o2.consts c1 (by decide) (by decide))) fun s3 ⟨l3, o3⟩ => ?_
  have w0 : s3.xmm .xmm0 = s1.xmm .xmm0 := (o2.trans o3).xmm _ (by decide)
  have w3 : s1.xmm .xmm3 = XBinOp.eval .psubw (s.xmm .xmm1) (s.xmm .xmm0) := by
    rw [o1.xmm _ (by decide), xmm_setXmm, xmm_setXmm, xmm_setXmm]; rfl
  have w13 : s1.xmm .xmm13 = s.xmm .xmm13 := by rw [o1.xmm _ (by decide), xmm_setXmm, xmm_setXmm, xmm_setXmm]; rfl
  refine ⟨fun i hi => ?_, fun i hi => ?_, ?_⟩
  · rw [w0, l1 i hi, xmm_setXmm]; dsimp only
    rw [ifp rfl, word_paddw _ _ hi]
    exact (W.ibflyW (hx i hi) (hy i hi) (hz i hi)).1
  · rw [l3 i hi]; dsimp only; rw [l2 i hi]; dsimp only; rw [w3, w13, word_psubw _ _ hi]
    exact (W.ibflyW (hx i hi) (hy i hi) (hz i hi)).2
  · refine ((((XOnly.setXmm (by simp) (XOnly.setXmm (by simp) (XOnly.setXmm (by simp)
      (XOnly.refl [.xmm3, .xmm0] s) _) _) _).trans o1).trans (o2.trans o3)).mono ?_)
    simp

end VG.Proof.MlKem.X86_64
