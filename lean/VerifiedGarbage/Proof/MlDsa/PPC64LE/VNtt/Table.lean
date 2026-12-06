module

public import VerifiedGarbage.Proof.Framework.Semantics
public import VerifiedGarbage.Impl.MlDsa.PPC64LE.VNtt
import VerifiedGarbage.Proof.Framework.Range
import VerifiedGarbage.Proof.Framework.PPC64LE.Step
import VerifiedGarbage.Proof.Framework.PPC64LE.Exec
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.PPC64LE.Vector
import VerifiedGarbage.Proof.Framework.PPC64LE.Run
import VerifiedGarbage.Proof.Framework.PPC64LE.Reduce
meta import VerifiedGarbage.Proof.Framework.PPC64LE.Run
public import VerifiedGarbage.Proof.Framework.Mem
public import VerifiedGarbage.Proof.MlDsa.Arith.Mem
import VerifiedGarbage.Proof.Framework.AddrArith
public import VerifiedGarbage.Proof.Framework.PPC64LE.VWords
public import VerifiedGarbage.Proof.MlDsa.Arith.Zq

/-! ### `MlDsa.PPC64LE.VNtt.Mem`, which this module and modules that import it used -/

section

/-! ### `MlDsa.PPC64LE.VNtt.Lanes`, which this module and modules that import it used -/

section

/-!
# ML-DSA's vector NTT on PPC64LE: lanes

The arithmetic of one lane of the butterfly (`bfly_lane`), on the words of
vectors of `Proof/Framework/PPC64LE/VWords.lean`: Shoup's product
(`shoup_lane`) and the reductions by `vminuw` (`minu_sub`, `minu_add_lane`,
`minu_sub_lane`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.PPC64LE.VNtt

open VG VG.PPC64LE

/-! ## Shoup's product -/

/-- Shoup: `hi = ⌊b·⌊z·2³²/q⌋/2³²⌋` gives `0 ≤ b·z − hi·q < 2q`. -/
theorem shoup_bounds {q b z : Nat} (hq : 0 < q) (hb : b < 2^32) :
    (b * (z * 2^32 / q) / 2^32) * q ≤ b * z ∧
    b * z < (b * (z * 2^32 / q) / 2^32) * q + 2 * q := by
  have e1 : z * 2^32 / q * q ≤ z * 2^32 := Nat.div_mul_le_self _ _
  have e2 : z * 2^32 < z * 2^32 / q * q + q := Nat.lt_div_mul_add hq
  have h1 : b * (z * 2^32 / q) / 2^32 * 2^32 ≤ b * (z * 2^32 / q) := Nat.div_mul_le_self _ _
  have h2 : b * (z * 2^32 / q) < b * (z * 2^32 / q) / 2^32 * 2^32 + 2^32 := Nat.lt_div_mul_add (by decide)
  generalize z * 2^32 / q = z' at *
  generalize b * z' / 2^32 = hi at *
  constructor
  · apply Nat.le_of_mul_le_mul_right (c := 2^32) _ (by decide)
    calc hi * q * 2^32 = hi * 2^32 * q := Nat.mul_right_comm _ _ _
      _ ≤ b * z' * q := Nat.mul_le_mul_right _ h1
      _ = b * (z' * q) := Nat.mul_assoc _ _ _
      _ ≤ b * (z * 2^32) := Nat.mul_le_mul_left _ e1
      _ = b * z * 2^32 := (Nat.mul_assoc _ _ _).symm
  · apply Nat.lt_of_mul_lt_mul_right (a := 2^32)
    have m1 : b * z' * q < (hi * 2^32 + 2^32) * q := Nat.mul_lt_mul_of_pos_right h2 hq
    have m2 : b * q < 2^32 * q := Nat.mul_lt_mul_of_pos_right hb hq
    calc b * z * 2^32 = b * (z * 2^32) := Nat.mul_assoc _ _ _
      _ ≤ b * (z' * q + q) := Nat.mul_le_mul_left _ (Nat.le_of_lt e2)
      _ = b * z' * q + b * q := by rw [Nat.mul_add, Nat.mul_assoc]
      _ < (hi * 2^32 + 2^32) * q + 2^32 * q := Nat.add_lt_add m1 m2
      _ = (hi * q + 2 * q) * 2^32 := by
        rw [Nat.add_mul, Nat.add_mul, Nat.mul_right_comm hi (2^32) q, Nat.mul_assoc 2 q,
          Nat.mul_comm q (2^32)]; omega_using []

/-- Reduce `r < 2q` to `r mod q`: `min(r, r − q)`. -/
theorem minu_sub {r qv : BitVec 32} (hq : 0 < qv.toNat) (hr : r.toNat < 2 * qv.toNat) (h2 : 2 * qv.toNat ≤ 2^32) :
    (minu32 r (r - qv)).toNat = r.toNat % qv.toNat := by
  unfold minu32
  have := r.isLt
  have hs := BitVec.toNat_sub r qv
  by_cases h : r.toNat < qv.toNat
  · rw [Nat.mod_eq_of_lt h, ite_eq_left (by omega)]
  · rw [ite_eq_right (by omega_using [hs, h]), hs, show r.toNat % qv.toNat = r.toNat - qv.toNat from by
      rw [Nat.mod_eq_sub_mod (by omega_using [h]), Nat.mod_eq_of_lt (by omega_using [hr])]]
    omega_using [h]

/-- Shoup's product of one word lane, unreduced: with `hi` the high word of
`b·z'`, `b·z − hi·q` modulo 2³² is below `2q` and congruent to `b·z`. -/
theorem shoupR_lane (b hi qv zv zpv : BitVec 32) (hq : 0 < qv.toNat) (hq2 : 2 * qv.toNat ≤ 2^32)
    (hzp : zpv.toNat = zv.toNat * 2^32 / qv.toNat) (hhi : hi.toNat = b.toNat * zpv.toNat / 2^32) :
    (b * zv - hi * qv).toNat < 2 * qv.toNat ∧
      (b * zv - hi * qv).toNat % qv.toNat = b.toNat * zv.toNat % qv.toNat := by
  obtain ⟨l, u⟩ := shoup_bounds (q := qv.toNat) (z := zv.toNat) hq b.isLt
  rw [hzp] at hhi
  generalize b.toNat * (zv.toNat * 2^32 / qv.toNat) / 2^32 = h0 at l u hhi
  have hr : (b * zv - hi * qv).toNat = b.toNat * zv.toNat - h0 * qv.toNat := by
    rw [BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_mul, hhi]
    generalize b.toNat * zv.toNat = x at l u ⊢
    generalize h0 * qv.toNat = y at l u ⊢
    omega_using [hq2, l, u]
  refine ⟨by omega_using [hq, u, hr], ?_⟩
  rw [hr, show b.toNat * zv.toNat = (b.toNat * zv.toNat - h0 * qv.toNat) + h0 * qv.toNat by omega_using [l],
    Nat.add_mul_mod_self_right, Nat.add_sub_cancel]

/-- The Shoup product of one word lane: with `hi` the high word of `b·z'`,
`b·z − hi·q` modulo 2³², then `min` with that minus `q`. -/
theorem shoup_lane (b hi qv zv zpv : BitVec 32) (hq : 0 < qv.toNat) (hq2 : 2 * qv.toNat ≤ 2^32)
    (hzp : zpv.toNat = zv.toNat * 2^32 / qv.toNat) (hhi : hi.toNat = b.toNat * zpv.toNat / 2^32) :
    (minu32 (b * zv - hi * qv) (b * zv - hi * qv - qv)).toNat = b.toNat * zv.toNat % qv.toNat := by
  obtain ⟨l, m⟩ := shoupR_lane b hi qv zv zpv hq hq2 hzp hhi
  rw [minu_sub hq l hq2, m]

/-- `a + t` reduced: `min(s, s − q)`. -/
theorem minu_add_lane {a t qv : BitVec 32} (hq : 0 < qv.toNat) (hq2 : 2 * qv.toNat ≤ 2^32)
    (ha : a.toNat < qv.toNat) (ht : t.toNat < qv.toNat) :
    (minu32 (a + t) (a + t - qv)).toNat = (a.toNat + t.toNat) % qv.toNat := by
  have hs : (a + t).toNat = a.toNat + t.toNat := by rw [BitVec.toNat_add]; omega_using [hq2, ha, ht]
  rw [minu_sub hq (by omega_using [ha, ht, hs]) hq2, hs]

/-- `a − t` reduced: `min(d, d + q)`. -/
theorem minu_sub_lane {a t qv : BitVec 32} (hq2 : 2 * qv.toNat ≤ 2^32)
    (ha : a.toNat < qv.toNat) (ht : t.toNat < qv.toNat) :
    (minu32 (a - t) (a - t + qv)).toNat = (a.toNat + (qv.toNat - t.toNat)) % qv.toNat := by
  unfold minu32
  have hd := BitVec.toNat_sub a t
  have hd2 := BitVec.toNat_add (a - t) qv
  by_cases h : t.toNat ≤ a.toNat
  · rw [ite_eq_left (by omega_using [hq2, ha, hd, hd2, h]), hd]
    rw [show (a.toNat + (qv.toNat - t.toNat)) % qv.toNat = a.toNat - t.toNat from by
      rw [Nat.mod_eq_sub_mod (by omega_using [h]), Nat.mod_eq_of_lt (by omega_using [ha])]; omega_using [ha]]
    omega_using [h]
  · rw [ite_eq_right (by omega_using [ht, hd, hd2, h]), hd2, hd, Nat.mod_eq_of_lt (by omega_using [ha, h] : a.toNat + (qv.toNat - t.toNat) < qv.toNat)]
    omega_using [hq2, ha, ht]

open VG.Spec.MlDsa (q Zq)
open VG.Proof.MlDsa.Arith (val_add' val_sub' val_mul val_lt)

/-- One lane of the butterfly: `(a + z·b, a − z·b)`, with `hi` the high word
of `b·z'`. -/
theorem bfly_lane (a b hi qv zv zpv : BitVec 32) (x y z : Zq) (hqv : qv.toNat = q)
    (hzv : zv.toNat = z.val) (hzp : zpv.toNat = z.val * 2^32 / q) (ha : a.toNat = x.val) (hb : b.toNat % q = y.val)
    (hhi : hi.toNat = b.toNat * zpv.toNat / 2^32) :
    let t := minu32 (b * zv - hi * qv) (b * zv - hi * qv - qv)
    (minu32 (a + t) (a + t - qv)).toNat = (x + z * y).val ∧
    (minu32 (a - t) (a - t + qv)).toNat = (x - z * y).val := by
  intro t
  have hq : 0 < qv.toNat := by rw [hqv]; decide
  have hq2 : 2 * qv.toNat ≤ 2^32 := by rw [hqv]; decide
  have ht : t.toNat = (z * y).val := by
    rw [shoup_lane b hi qv zv zpv hq hq2 (by rw [hzp, hzv, hqv]) hhi, val_mul, hzv, hqv, ← hb, Nat.mul_mod_mod,
      Nat.mul_comm]
  have hax : a.toNat < qv.toNat := by rw [ha, hqv]; exact x.isLt
  have htx : t.toNat < qv.toNat := by rw [ht, hqv]; exact (z * y).isLt
  constructor
  · rw [minu_add_lane hq hq2 hax htx, val_add', ha, ht, hqv]
  · rw [minu_sub_lane hq2 hax htx, val_sub', ha, ht, hqv]

/-- One lane of the butterfly that does not reduce: `(a + r, a + 2q − r)`, with
`r = b·z − hi·q` below `2q` and congruent to `b·z`. With `a` below `B`, both
are below `B + 2q`. -/
theorem wbfly_lane (a b hi qv q2 zv zpv : BitVec 32) (x y z : Zq) {B : Nat} (hqv : qv.toNat = q)
    (hq2v : q2.toNat = 2 * q) (hzv : zv.toNat = z.val) (hzp : zpv.toNat = z.val * 2^32 / q)
    (ha : a.toNat % q = x.val) (haB : a.toNat < B) (hB : B + 2 * q ≤ 2^32) (hb : b.toNat % q = y.val)
    (hhi : hi.toNat = b.toNat * zpv.toNat / 2^32) :
    let r := b * zv - hi * qv
    (a + r).toNat % q = (x + z * y).val ∧ (a + r).toNat < B + 2 * q ∧
    (a + q2 - r).toNat % q = (x - z * y).val ∧ (a + q2 - r).toNat < B + 2 * q := by
  dsimp only
  have hq : 0 < qv.toNat := by rw [hqv]; decide
  have hq2 : 2 * qv.toNat ≤ 2^32 := by rw [hqv]; decide
  obtain ⟨rl, rm⟩ := shoupR_lane b hi qv zv zpv hq hq2 (by rw [hzp, hzv, hqv]) hhi
  generalize b * zv - hi * qv = r at rl rm ⊢
  rw [hqv] at rl rm
  have ht : r.toNat % q = (z * y).val := by
    rw [rm, val_mul, hzv, ← hb, Nat.mul_mod_mod, Nat.mul_comm]
  have e1 : (a + r).toNat = a.toNat + r.toNat := by rw [BitVec.toNat_add]; omega_using [haB, hB, rl]
  have e2 : (a + q2).toNat = a.toNat + 2 * q := by rw [BitVec.toNat_add, hq2v]; omega_using [haB, hB]
  have e3 : (a + q2 - r).toNat = a.toNat + 2 * q - r.toNat := by
    rw [BitVec.toNat_sub, e2]; omega_using [haB, hB, rl]
  rw [e1, e3, val_add', val_sub', ← ha, ← ht]
  have key : ∀ A R : Nat, R < 2 * 8380417 →
      (A + 2 * 8380417 - R) % 8380417 = (A % 8380417 + (8380417 - R % 8380417)) % 8380417 := by
    intro A R h; omega
  exact ⟨Nat.add_mod _ _ _, by omega_using [haB, rl], key _ _ rl, by omega_using [haB, rl]⟩

/-- One lane of a reduction: Shoup's product by 1, with `512 = ⌊2³² / q⌋`. -/
theorem red_lane (x hi qv : BitVec 32) (hqv : qv.toNat = q) (hhi : hi.toNat = x.toNat * 512 / 2^32) :
    (minu32 (x - hi * qv) (x - hi * qv - qv)).toNat = x.toNat % q := by
  have := shoup_lane x hi qv 1#32 512#32 (by rw [hqv]; decide) (by rw [hqv]; decide) (by rw [hqv]; rfl)
    (by rw [hhi]; rfl)
  rwa [BitVec.mul_one, show (1#32).toNat = 1 from rfl, Nat.mul_one, hqv] at this

/-- `b + 2q − a` modulo `q`, for `a` below `2q`. -/
theorem sub2q_mod {A B : Nat} (hA : A < 2 * q) : (B + 2 * q - A) % q = (B % q + (q - A % q)) % q := by
  have qq : q = 8380417 := rfl
  rw [qq] at hA ⊢; omega

/-- One lane of the inverse butterfly: `a + b` reduced by `min(s, s − 2q)`,
and `z·(b − a)` as Shoup's product of `d = b + 2q − a`, unreduced; from `a`
and `b` below `2q`, both below `2q`. -/
theorem ibfly_lane (a b hi qv q2 zv zpv : BitVec 32) (x y z : Zq) (hqv : qv.toNat = q)
    (hq2v : q2.toNat = 2 * q) (hzv : zv.toNat = z.val) (hzp : zpv.toNat = z.val * 2^32 / q)
    (ha : a.toNat % q = x.val) (haB : a.toNat < 2 * q) (hb : b.toNat % q = y.val) (hbB : b.toNat < 2 * q)
    (hhi : hi.toNat = (b + q2 - a).toNat * zpv.toNat / 2^32) :
    (minu32 (a + b) (a + b - q2)).toNat % q = (x + y).val ∧ (minu32 (a + b) (a + b - q2)).toNat < 2 * q ∧
    ((b + q2 - a) * zv - hi * qv).toNat % q = (z * (y - x)).val ∧ ((b + q2 - a) * zv - hi * qv).toNat < 2 * q := by
  have hq : 0 < qv.toNat := by rw [hqv]; decide
  have hq2 : 2 * qv.toNat ≤ 2^32 := by rw [hqv]; decide
  have qq : q = 8380417 := rfl
  -- `a + b` reduced.
  have es : (a + b).toNat = a.toNat + b.toNat := by rw [BitVec.toNat_add]; rw [qq] at haB hbB; omega
  have es2 : (a + b - q2).toNat = (a.toNat + b.toNat + (2 ^ 32 - 2 * q)) % 2 ^ 32 := by
    rw [BitVec.toNat_sub, es, hq2v]; rw [qq] at haB hbB ⊢; omega
  have hs : (minu32 (a + b) (a + b - q2)).toNat =
      if a.toNat + b.toNat < 2 * q then a.toNat + b.toNat else a.toNat + b.toNat - 2 * q := by
    unfold minu32
    rw [es2, es]
    rw [qq] at haB hbB ⊢
    by_cases h : a.toNat + b.toNat < 2 * 8380417
    · rw [ite_eq_left (by omega), es, ite_eq_left h]
    · rw [ite_eq_right (by omega), es2, ite_eq_right h, qq]; omega
  -- `d = b + 2q − a`.
  have ed : (b + q2 - a).toNat = b.toNat + 2 * q - a.toNat := by
    rw [BitVec.toNat_sub, BitVec.toNat_add, hq2v]; rw [qq] at haB hbB ⊢; omega
  obtain ⟨rl, rm⟩ := shoupR_lane (b + q2 - a) hi qv zv zpv hq hq2 (by rw [hzp, hzv, hqv]) hhi
  rw [hqv] at rl rm
  refine ⟨?_, ?_, ?_, rl⟩
  · rw [hs, val_add', ← ha, ← hb]
    split
    · exact Nat.add_mod _ _ _
    · rw [qq] at haB hbB ⊢; omega
  · rw [hs]; split <;> omega
  · rw [rm, val_mul, val_sub', hzv, ← Nat.mod_mul_mod, ed, ← ha, ← hb, sub2q_mod haB, Nat.mul_comm]

/-- One lane of a product by `z`: Shoup's, reduced, from any `a`. -/
theorem smul_lane (a hi qv zv zpv : BitVec 32) (x z : Zq) (hqv : qv.toNat = q)
    (hzv : zv.toNat = z.val) (hzp : zpv.toNat = z.val * 2^32 / q) (ha : a.toNat % q = x.val)
    (hhi : hi.toNat = a.toNat * zpv.toNat / 2^32) :
    (minu32 (a * zv - hi * qv) (a * zv - hi * qv - qv)).toNat = (z * x).val := by
  have hq : 0 < qv.toNat := by rw [hqv]; decide
  have hq2 : 2 * qv.toNat ≤ 2^32 := by rw [hqv]; decide
  rw [shoup_lane _ hi qv zv zpv hq hq2 (by rw [hzp, hzv, hqv]) hhi, val_mul, hzv, hqv, ← ha, Nat.mul_mod_mod,
    Nat.mul_comm]

end VG.Proof.MlDsa.PPC64LE.VNtt

end

end

/-! # ML-DSA's vector NTT on PPC64LE: vectors of coefficients in memory

Coefficients `j … j+3` loaded by `lxvd2x` (`vword_loadC`) and stored by
`stxvd2x` (`coeffAt_store`), from the order of `vword_load` and
`readW_store` (`Proof/Framework/PPC64LE/VWords.lean`). -/

@[expose] public section

namespace VG.Proof.MlDsa.PPC64LE.VNtt

open VG VG.PPC64LE

/-! ## Coefficients -/

open VG.Proof.MlDsa (coeffAt PolyIs)
open VG.Proof.MlDsa.Arith (coeffAddr coeffAddr_add coeffAt_eq polyRegion polyIs_of_toNat polyIs_toNat)
open VG.Spec.MlDsa (Poly n)

/-- Lane `e` of a load of coefficients `j … j+3`. -/
theorem vword_loadC (m : Mem) (p : Addr) (j : Nat) {e : Nat} (he : e < 4) :
    vword (swapDwords (m.read (coeffAddr p j) 16)) e = coeffAt m p (j + (e ^^^ 1)) := by
  rw [vword_load _ _ he, coeffAddr_add, ← coeffAt_eq]

/-- Coefficient `i` after a store of `v` to coefficients `j … j+3`. -/
theorem coeffAt_store (m : Mem) (p : Addr) {j : Nat} (hj : j + 4 ≤ 256) (v : BitVec 128) {i : Nat}
    (hi : i < 256) :
    coeffAt (m.write (coeffAddr p j) 16 (swapDwords v)) p i =
      if j ≤ i ∧ i < j + 4 then vword v ((i - j) ^^^ 1) else coeffAt m p i := by
  split
  · rename_i h
    rw [coeffAt_eq, show coeffAddr p i = coeffAddr p j + BitVec.ofNat 64 (4 * (i - j)) by
      rw [coeffAddr_add, show j + (i - j) = i by omega_using [h]]]
    exact readW_store _ _ _ (by omega_using [h])
  · have hw : m.write (coeffAddr p j) 16 (swapDwords v) = m.writeW (coeffAddr p j) (swapDwords v) := by
      simp only [Mem.writeW, BitVec.setWidth_eq]
    rw [hw]
    exact Mem.readW_writeW_sep (Offset.sep p (by omega_arith) (by omega_using [hi]) (by omega_using [hj])) (by decide)

theorem vector_contains (p : Addr) {j : Nat} (hj : j + 4 ≤ 256) :
    (polyRegion p).Contains (coeffAddr p j) 16 := Offset.contains_base p (by omega_using [hj]) (by omega_using [hj])

/-- Two stores of vectors of coefficients, at `j` and at `j'`. -/
theorem polyIs_store2 {m : Mem} {p : Addr} {P R : Poly} (hP : PolyIs m p P)
    {j j' : Nat} (hj : j + 4 ≤ 256) (hj' : j' + 4 ≤ 256)
    {x y : BitVec 128} (hx : ∀ e < 4, (vword x e).toNat = (R[j + (e ^^^ 1)]!).val)
    (hy : ∀ e < 4, (vword y e).toNat = (R[j' + (e ^^^ 1)]!).val)
    (hR : ∀ i < 256, ¬(j ≤ i ∧ i < j + 4) → ¬(j' ≤ i ∧ i < j' + 4) → R[i]! = P[i]!) :
    PolyIs ((m.write (coeffAddr p j) 16 (swapDwords x)).write (coeffAddr p j') 16 (swapDwords y)) p R :=
  polyIs_of_toNat fun i hi => by
    have hi' : i < 256 := hi
    rw [coeffAt_store _ _ hj' _ hi', coeffAt_store _ _ hj _ hi']
    by_cases h1 : j' ≤ i ∧ i < j' + 4
    · rw [ite_eq_left h1, hy _ (xor1_lt (by omega_using [h1])), xor1_xor1, show j' + (i - j') = i by omega_using [h1]]
    · rw [ite_eq_right h1]
      by_cases h2 : j ≤ i ∧ i < j + 4
      · rw [ite_eq_left h2, hx _ (xor1_lt (by omega_using [h2])), xor1_xor1, show j + (i - j) = i by omega_using [h2]]
      · rw [ite_eq_right h2, hR i hi' h2 h1, polyIs_toNat hP hi]

end VG.Proof.MlDsa.PPC64LE.VNtt

end

end

/-! # ML-DSA's vector NTT on PPC64LE: the butterfly and the zetas

`bfly` run one instruction at a time (`wp_vop`), each result named by the
lane operation it is (`subV`, `minV`, …), then the lanes of its two results
from `bfly_lane` (`bfly_lanes`).

`z'` of each zeta, stored in `scratch` at the positions `scrK` says
(`scrK_wide`, `scrK_two`, …), and `z` from it (`zrec`): no zeta is 0
modulo `q` (`zeta_nz`). -/

@[expose] public section

namespace VG.Proof.MlDsa.PPC64LE.VNtt

open VG VG.PPC64LE VG.Impl.MlDsa.PPC64LE.VNtt

/-! ## The butterfly's results -/

/-- `t = z·b mod q`, as `bfly` computes it in `v7`. -/
def bflyT (b z zp qv c : BitVec 128) : BitVec 128 :=
  minV (subV (loV b z) (loV (permV (mulEV b zp) (mulOV b zp) c) qv))
    (subV (subV (loV b z) (loV (permV (mulEV b zp) (mulOV b zp) c) qv)) qv)

def bflyA (a b z zp qv c : BitVec 128) : BitVec 128 :=
  minV (addV a (bflyT b z zp qv c)) (subV (addV a (bflyT b z zp qv c)) qv)

def bflyB (a b z zp qv c : BitVec 128) : BitVec 128 :=
  minV (subV a (bflyT b z zp qv c)) (addV (subV a (bflyT b z zp qv c)) qv)

/-- The pairs of registers `bfly` runs on. -/
def Pair (a b : VReg) : Prop :=
  (a = .v0 ∧ b = .v1) ∨ (a = .v9 ∧ b = .v11) ∨ (a = .v8 ∧ b = .v10) ∨ (a = .v9 ∧ b = .v8) ∨
    (a = .v11 ∧ b = .v10)

set_option linter.unusedSimpArgs false in
theorem bfly_exec (s : State) {a b : VReg} (hp : Pair a b) :
    WP isa (.block (bfly a b .v2 .v3)) s fun t =>
      t.vpr a = bflyA (s.vpr a) (s.vpr b) (s.vpr .v2) (s.vpr .v3) (s.vpr .v4) (s.vpr .v5) ∧
      t.vpr b = bflyB (s.vpr a) (s.vpr b) (s.vpr .v2) (s.vpr .v3) (s.vpr .v4) (s.vpr .v5) ∧
      VOnly [a, b, .v6, .v7] s t ∧ t.syms = s.syms := by
  unfold bfly
  rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  · refine wp_vop (eval_mulE _ _ _ _) ?_; simp only [vpr_writeV, reduceCtorEq, ite_true, ite_false]
    refine wp_vop (eval_mulO _ _ _ _) ?_; simp only [vpr_writeV, reduceCtorEq, ite_true, ite_false]
    refine wp_vop (eval_perm _ _ _ _ _) ?_; simp only [vpr_writeV, reduceCtorEq, ite_true, ite_false]
    refine wp_vop (eval_lo _ _ _ _) ?_; simp only [vpr_writeV, reduceCtorEq, ite_true, ite_false]
    refine wp_vop (eval_lo _ _ _ _) ?_; simp only [vpr_writeV, reduceCtorEq, ite_true, ite_false]
    refine wp_vop (eval_sub _ _ _ _) ?_; simp only [vpr_writeV, reduceCtorEq, ite_true, ite_false]
    refine wp_vop (eval_sub _ _ _ _) ?_; simp only [vpr_writeV, reduceCtorEq, ite_true, ite_false]
    refine wp_vop (eval_min _ _ _ _) ?_; simp only [vpr_writeV, reduceCtorEq, ite_true, ite_false]
    refine wp_vop (eval_add _ _ _ _) ?_; simp only [vpr_writeV, reduceCtorEq, ite_true, ite_false]
    refine wp_vop (eval_sub _ _ _ _) ?_; simp only [vpr_writeV, reduceCtorEq, ite_true, ite_false]
    refine wp_vop (eval_sub _ _ _ _) ?_; simp only [vpr_writeV, reduceCtorEq, ite_true, ite_false]
    refine wp_vop (eval_min _ _ _ _) ?_; simp only [vpr_writeV, reduceCtorEq, ite_true, ite_false]
    refine wp_vop (eval_add _ _ _ _) ?_; simp only [vpr_writeV, reduceCtorEq, ite_true, ite_false]
    refine wp_vop (eval_min _ _ _ _) ?_; simp only [vpr_writeV, reduceCtorEq, ite_true, ite_false]
    refine WP.block_nil ?_
    refine ⟨rfl, rfl, ⟨fun r hr => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    rotate_left
    all_goals try simp only [gpr_writeV, mem_writeV, rd_writeV, wr_writeV, sp_writeV, lr_writeV, syms_writeV]
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨r1, r2, r3, r4⟩ := hr
    simp only [vpr_writeV, r1, r2, r3, r4, ite_false]

/-! ## The butterfly's lanes -/

open VG.Spec.MlDsa (Zq)

/-- Lane `i` of the butterfly's results, from its operands' lanes. -/
theorem bfly_lanes {A B Z ZP Q : BitVec 128} {x y z : Zq} {i : Nat} (hi : i < 4)
    (hA : (vword A i).toNat = x.val) (hB : (vword B i).toNat % Spec.MlDsa.q = y.val) (hZ : (vword Z i).toNat = z.val)
    (hZP : (vword ZP i).toNat = z.val * 2 ^ 32 / Spec.MlDsa.q) (hQ : (vword Q i).toNat = Spec.MlDsa.q) :
    (vword (bflyA A B Z ZP Q hiC) i).toNat = (x + z * y).val ∧
    (vword (bflyB A B Z ZP Q hiC) i).toNat = (x - z * y).val := by
  simp only [bflyA, bflyB, bflyT, vword_minV _ _ hi, vword_addV _ _ hi, vword_subV _ _ hi, vword_loV _ _ hi]
  exact bfly_lane (vword A i) (vword B i) _ (vword Q i) (vword Z i) (vword ZP i) x y z hQ hZ hZP hA hB
    (vword_hi B ZP hi)

/-! ## The butterfly that does not reduce, and the reduction -/

/-- `r ≡ z·b`, below `2q`, as `wbfly` computes it in `v7`. -/
def wbflyR (b z zp qv c : BitVec 128) : BitVec 128 :=
  subV (loV b z) (loV (permV (mulEV b zp) (mulOV b zp) c) qv)

set_option linter.unusedSimpArgs false in
theorem wbfly_exec (s : State) :
    WP isa (.block wbfly) s fun t =>
      t.vpr .v0 = addV (s.vpr .v0) (wbflyR (s.vpr .v1) (s.vpr .v2) (s.vpr .v3) (s.vpr .v4) (s.vpr .v5)) ∧
      t.vpr .v1 = subV (addV (s.vpr .v0) (s.vpr .v8)) (wbflyR (s.vpr .v1) (s.vpr .v2) (s.vpr .v3) (s.vpr .v4) (s.vpr .v5)) ∧
      VOnly [.v0, .v1, .v6, .v7] s t ∧ t.syms = s.syms := by
  unfold wbfly
  refine wp_vop (eval_mulE _ _ _ _) ?_; simp only [vpr_writeV, reduceCtorEq, ite_true, ite_false]
  refine wp_vop (eval_mulO _ _ _ _) ?_; simp only [vpr_writeV, reduceCtorEq, ite_true, ite_false]
  refine wp_vop (eval_perm _ _ _ _ _) ?_; simp only [vpr_writeV, reduceCtorEq, ite_true, ite_false]
  refine wp_vop (eval_lo _ _ _ _) ?_; simp only [vpr_writeV, reduceCtorEq, ite_true, ite_false]
  refine wp_vop (eval_lo _ _ _ _) ?_; simp only [vpr_writeV, reduceCtorEq, ite_true, ite_false]
  refine wp_vop (eval_sub _ _ _ _) ?_; simp only [vpr_writeV, reduceCtorEq, ite_true, ite_false]
  refine wp_vop (eval_add _ _ _ _) ?_; simp only [vpr_writeV, reduceCtorEq, ite_true, ite_false]
  refine wp_vop (eval_sub _ _ _ _) ?_; simp only [vpr_writeV, reduceCtorEq, ite_true, ite_false]
  refine wp_vop (eval_add _ _ _ _) ?_; simp only [vpr_writeV, reduceCtorEq, ite_true, ite_false]
  refine WP.block_nil ?_
  refine ⟨rfl, rfl, ⟨fun r hr => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  rotate_left
  all_goals try simp only [gpr_writeV, mem_writeV, rd_writeV, wr_writeV, sp_writeV, lr_writeV, syms_writeV]
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  obtain ⟨r1, r2, r3, r4⟩ := hr
  simp only [vpr_writeV, r1, r2, r3, r4, ite_false]

/-- Lane `i` of `wbfly`'s results, from its operands' lanes. -/
theorem wbfly_lanes {A B Z ZP Q Q2 : BitVec 128} {x y z : Zq} {Bd i : Nat} (hi : i < 4)
    (hA : (vword A i).toNat % Spec.MlDsa.q = x.val) (hAB : (vword A i).toNat < Bd) (hBd : Bd + 2 * Spec.MlDsa.q ≤ 2 ^ 32)
    (hB : (vword B i).toNat % Spec.MlDsa.q = y.val) (hZ : (vword Z i).toNat = z.val)
    (hZP : (vword ZP i).toNat = z.val * 2 ^ 32 / Spec.MlDsa.q) (hQ : (vword Q i).toNat = Spec.MlDsa.q)
    (hQ2 : (vword Q2 i).toNat = 2 * Spec.MlDsa.q) :
    (vword (addV A (wbflyR B Z ZP Q hiC)) i).toNat % Spec.MlDsa.q = (x + z * y).val ∧
    (vword (addV A (wbflyR B Z ZP Q hiC)) i).toNat < Bd + 2 * Spec.MlDsa.q ∧
    (vword (subV (addV A Q2) (wbflyR B Z ZP Q hiC)) i).toNat % Spec.MlDsa.q = (x - z * y).val ∧
    (vword (subV (addV A Q2) (wbflyR B Z ZP Q hiC)) i).toNat < Bd + 2 * Spec.MlDsa.q := by
  simp only [wbflyR, vword_addV _ _ hi, vword_subV _ _ hi, vword_loV _ _ hi]
  exact wbfly_lane (vword A i) (vword B i) _ (vword Q i) (vword Q2 i) (vword Z i) (vword ZP i) x y z hQ hQ2 hZ hZP
    hA hAB hBd hB (vword_hi B ZP hi)

/-- `x mod q`, as `red` computes it, with `512` in each lane of `zp`. -/
def redV (x zp qv c : BitVec 128) : BitVec 128 :=
  minV (subV x (loV (permV (mulEV x zp) (mulOV x zp) c) qv))
    (subV (subV x (loV (permV (mulEV x zp) (mulOV x zp) c) qv)) qv)

set_option linter.unusedSimpArgs false in
theorem red_exec (s : State) {x : VReg} (hx : x = .v9 ∨ x = .v8) :
    WP isa (.block (red x)) s fun t =>
      t.vpr x = redV (s.vpr x) (s.vpr .v0) (s.vpr .v4) (s.vpr .v5) ∧ VOnly [x, .v6, .v7] s t ∧ t.syms = s.syms := by
  unfold red
  rcases hx with rfl | rfl <;>
  · refine wp_vop (eval_mulE _ _ _ _) ?_; simp only [vpr_writeV, reduceCtorEq, ite_true, ite_false]
    refine wp_vop (eval_mulO _ _ _ _) ?_; simp only [vpr_writeV, reduceCtorEq, ite_true, ite_false]
    refine wp_vop (eval_perm _ _ _ _ _) ?_; simp only [vpr_writeV, reduceCtorEq, ite_true, ite_false]
    refine wp_vop (eval_lo _ _ _ _) ?_; simp only [vpr_writeV, reduceCtorEq, ite_true, ite_false]
    refine wp_vop (eval_sub _ _ _ _) ?_; simp only [vpr_writeV, reduceCtorEq, ite_true, ite_false]
    refine wp_vop (eval_sub _ _ _ _) ?_; simp only [vpr_writeV, reduceCtorEq, ite_true, ite_false]
    refine wp_vop (eval_min _ _ _ _) ?_; simp only [vpr_writeV, reduceCtorEq, ite_true, ite_false]
    refine WP.block_nil ?_
    refine ⟨rfl, ⟨fun r hr => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    rotate_left
    all_goals try simp only [gpr_writeV, mem_writeV, rd_writeV, wr_writeV, sp_writeV, lr_writeV, syms_writeV]
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨r1, r2, r3⟩ := hr
    simp only [vpr_writeV, r1, r2, r3, ite_false]

theorem red_lanes {X ZP Q : BitVec 128} {i : Nat} (hi : i < 4) (hZP : (vword ZP i).toNat = 512)
    (hQ : (vword Q i).toNat = Spec.MlDsa.q) :
    (vword (redV X ZP Q hiC) i).toNat = (vword X i).toNat % Spec.MlDsa.q := by
  simp only [redV, vword_minV _ _ hi, vword_subV _ _ hi, vword_loV _ _ hi]
  exact red_lane (vword X i) _ (vword Q i) hQ (by rw [vword_hi X ZP hi, hZP])

/-! ## Zetas -/

theorem zeta_lt (m : Nat) : zeta m < Spec.MlDsa.q := Nat.mod_lt _ (by decide)

theorem shoup_lt {z : Nat} (hz : z < Spec.MlDsa.q) : shoup z < 2 ^ 32 := by
  unfold shoup q
  have : z * 2 ^ 32 < 8380417 * 2 ^ 32 := Nat.mul_lt_mul_of_pos_right hz (by decide)
  omega_using [this]

/-! ## Positions -/

theorem flip_eq {e : Nat} (he : e < 4) : swap1 e = e ^^^ 1 := by
  rcases (by omega_using [he] : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3) with rfl | rfl | rfl | rfl <;> rfl

theorem flip_lt {e : Nat} (he : e < 4) : swap1 e < 4 := by unfold swap1; split <;> omega_arith

theorem scrK_wide {k : Nat} (h : k < 64) : scrK k = k := by
  unfold scrK; rw [ite_eq_left h]

theorem scrK_two {g r : Nat} (hg : g < 16) (hr : r < 4) : scrK (64 + 4 * g + swap1 r) = 64 + 4 * g + r := by
  unfold scrK swap1
  rw [ite_eq_right (by split <;> omega_using []), ite_eq_left (by split <;> omega_arith)]
  split <;> split <;> omega_arith

theorem scrK_even {g r : Nat} (hg : g < 16) (hr : r < 4) :
    scrK (128 + 8 * g + swap1 r) = 128 + 8 * g + 2 * r := by
  unfold scrK swap1
  rw [ite_eq_right (by split <;> omega_using []), ite_eq_right (by split <;> omega_using []), ite_eq_left (by split <;> omega_arith)]
  split <;> split <;> omega_arith

theorem scrK_odd {g r : Nat} (hg : g < 16) (hr : r < 4) :
    scrK (132 + 8 * g + swap1 r) = 128 + 8 * g + 2 * r + 1 := by
  unfold scrK swap1
  rw [ite_eq_right (by split <;> omega_using []), ite_eq_right (by split <;> omega_using []), ite_eq_right (by split <;> omega_arith)]
  split <;> split <;> omega_arith

/-! ## Immediates -/

theorem loadImm_lo_bits (a b : BitVec 16) :
    ((a ++ (0 : BitVec 16)).signExtend 64 ||| b.setWidth 64).setWidth 32 = a ++ b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_signExtend, BitVec.getLsbD_append, hi,
    decide_true, Bool.true_and, show i < 64 by omega_using [hi]]
  by_cases h : i < 16
  · simp [h]
  · simp [h, BitVec.getLsbD_of_ge b i (by omega_using [h])]

theorem loadImm_lo {v : Nat} (hv : v < 2 ^ 32) :
    ((BitVec.ofNat 16 (v / 65536) ++ (0 : BitVec 16)).signExtend 64 |||
      (BitVec.ofNat 16 (v % 65536)).setWidth 64).setWidth 32 = BitVec.ofNat 32 v := by
  rw [loadImm_lo_bits]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_append, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    ← Nat.shiftLeft_add_eq_or_of_lt (Nat.mod_lt _ (by decide)), Nat.shiftLeft_eq]
  omega

/-! ## The constants -/

theorem hi64_append (a b : BitVec 64) : (a ++ b).extractLsb' 64 64 = a := BitVec.extractLsb'_append_eq_left
theorem lo64_append (a b : BitVec 64) : (a ++ b).extractLsb' 0 64 = b := BitVec.extractLsb'_append_eq_right

set_option linter.unusedSimpArgs false in
theorem vconst_run (u : State) {d : VReg} (h6 : d ≠ .v6) (h7 : d ≠ .v7) (hi lo : Nat) :
    WP isa (.block (vconst d hi lo)) u fun t =>
      t.vpr d = BitVec.ofNat 64 hi ++ BitVec.ofNat 64 lo ∧ (∀ r, r ≠ d → r ≠ .v6 → r ≠ .v7 → t.vpr r = u.vpr r) ∧
      (∀ r, r ≠ .r11 → r ≠ .r12 → t.gpr r = u.gpr r) ∧ t.mem = u.mem ∧ t.rd = u.rd ∧ t.wr = u.wr ∧
      t.sp = u.sp ∧ t.lr = u.lr ∧ t.syms = u.syms := by
  unfold vconst
  rw [List.append_assoc, WP.block_append_iff]
  refine WP.mono (const64_ok .r12 _ u) fun u₁ e₁ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (const64_ok .r11 _ u₁) fun u₂ e₂ => ?_
  subst e₁ e₂
  refine WP.cons rfl (WP.cons rfl (WP.cons (exec_sldoi8 _ _ _ _) (WP.cons (exec_sldoi8 _ _ _ _) (wp_nil ?_))))
  simp only [vpr_writeV, h6, h7, ite_true, ite_false, reduceCtorEq, Ne.symm h6, Ne.symm h7]
  refine ⟨?_, fun r h1 h2 h3 => ?_, fun r h1 h2 => ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · simp only [State.writeV, State.write, ite_true, reduceCtorEq, ite_false, lo64_append, hi64_append]
  · simp only [State.writeV, State.write, h1, h2, h3, ite_false]
  · simp only [State.writeV, State.write, h1, h2, ite_false]

def caC : BitVec 128 := 0x00010203101112130405060714151617#128
def cbC : BitVec 128 := 0x08090a0b18191a1b0c0d0e0f1c1d1e1f#128
def ccC : BitVec 128 := 0x00010203040506071011121314151617#128
def cdC : BitVec 128 := 0x08090a0b0c0d0e0f18191a1b1c1d1e1f#128

theorem vword_append (x y : BitVec 64) :
    vword (x ++ y) 0 = x.extractLsb' 32 32 ∧ vword (x ++ y) 1 = x.extractLsb' 0 32 ∧
    vword (x ++ y) 2 = y.extractLsb' 32 32 ∧ vword (x ++ y) 3 = y.extractLsb' 0 32 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · apply BitVec.eq_of_getLsbD_eq
    intro r hr
    simp only [vword, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hr, decide_true, Bool.true_and]
    split <;> first | omega | exact congrArg _ (by omega_using [])

/-- The state the constants leave. -/
structure ConstsOut (u t : State) : Prop where
  q : ∀ i < 4, (vword (t.vpr .v4) i).toNat = Spec.MlDsa.q
  v5 : t.vpr .v5 = hiC
  v16 : t.vpr .v16 = caC
  v17 : t.vpr .v17 = cbC
  v18 : t.vpr .v18 = ccC
  v19 : t.vpr .v19 = cdC
  vpr : ∀ r, r ∉ [.v4, .v5, .v6, .v7, .v16, .v17, .v18, .v19] → t.vpr r = u.vpr r
  gpr : ∀ r, r ≠ .r11 → r ≠ .r12 → t.gpr r = u.gpr r
  mem : t.mem = u.mem
  rd : t.rd = u.rd
  wr : t.wr = u.wr
  sp : t.sp = u.sp
  lr : t.lr = u.lr
  syms : t.syms = u.syms

set_option linter.unusedSimpArgs false in
theorem consts_run (u : State) : WP isa (.block consts) u (ConstsOut u) := by
  unfold consts ctl
  simp only [List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.cons exec_lis (WP.cons exec_ori (wp_nil ?_))
  rw [WP.block_append_iff]
  refine WP.cons rfl (WP.cons rfl (wp_nil ?_))
  rw [WP.block_append_iff]
  refine WP.mono (vconst_run _ (d := .v5) (by decide) (by decide) _ _) fun t₅ ⟨d₅, v₅, g₅, m₅, rd₅, wr₅, sp₅, lr₅, sy₅⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (vconst_run _ (d := .v16) (by decide) (by decide) _ _)
    fun t₁₆ ⟨d₁₆, v₁₆, g₁₆, m₁₆, rd₁₆, wr₁₆, sp₁₆, lr₁₆, sy₁₆⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (vconst_run _ (d := .v17) (by decide) (by decide) _ _)
    fun t₁₇ ⟨d₁₇, v₁₇, g₁₇, m₁₇, rd₁₇, wr₁₇, sp₁₇, lr₁₇, sy₁₇⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (vconst_run _ (d := .v18) (by decide) (by decide) _ _)
    fun t₁₈ ⟨d₁₈, v₁₈, g₁₈, m₁₈, rd₁₈, wr₁₈, sp₁₈, lr₁₈, sy₁₈⟩ => ?_
  refine WP.mono (vconst_run _ (d := .v19) (by decide) (by decide) _ _)
    fun t ⟨d₁₉, v₁₉, g₁₉, m₁₉, rd₁₉, wr₁₉, sp₁₉, lr₁₉, sy₁₉⟩ => ?_
  have q4 : ∀ i < 4, (vword (t.vpr .v4) i).toNat = Spec.MlDsa.q := fun i hi => by
    rw [v₁₉ _ (by decide) (by decide) (by decide), v₁₈ _ (by decide) (by decide) (by decide),
      v₁₇ _ (by decide) (by decide) (by decide), v₁₆ _ (by decide) (by decide) (by decide),
      v₅ _ (by decide) (by decide) (by decide)]
    simp only [State.writeV, State.write, ite_true]
    have e32 : ∀ x : BitVec 64, x.extractLsb' 0 32 = x.setWidth 32 := fun x => by
      apply BitVec.eq_of_getLsbD_eq; intro j hj; simp [hj]
    rw [vword_ofVWords _ hi, (vword_append _ _).2.1, e32, loadImm_lo (by decide)]
    rfl
  have nv : ∀ r, r ∉ [.v4, .v5, .v6, .v7, .v16, .v17, .v18, .v19] → t.vpr r = u.vpr r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨h4, h5, h6, h7, h16, h17, h18, h19⟩ := hr
    rw [v₁₉ _ h19 h6 h7, v₁₈ _ h18 h6 h7, v₁₇ _ h17 h6 h7, v₁₆ _ h16 h6 h7, v₅ _ h5 h6 h7]
    simp only [State.writeV, State.write, h4, ite_false]
  refine ⟨q4, ?_, ?_, ?_, ?_, ?_, nv, fun r h1 h2 => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [v₁₉ _ (by decide) (by decide) (by decide), v₁₈ _ (by decide) (by decide) (by decide),
      v₁₇ _ (by decide) (by decide) (by decide), v₁₆ _ (by decide) (by decide) (by decide), d₅]; decide
  · rw [v₁₉ _ (by decide) (by decide) (by decide), v₁₈ _ (by decide) (by decide) (by decide),
      v₁₇ _ (by decide) (by decide) (by decide), d₁₆]; decide
  · rw [v₁₉ _ (by decide) (by decide) (by decide), v₁₈ _ (by decide) (by decide) (by decide), d₁₇]; decide
  · rw [v₁₉ _ (by decide) (by decide) (by decide), d₁₈]; decide
  · rw [d₁₉]; decide
  · rw [g₁₉ r h1 h2, g₁₈ r h1 h2, g₁₇ r h1 h2, g₁₆ r h1 h2, g₅ r h1 h2]
    simp only [State.writeV, State.write, h1, h2, ite_false]
  · rw [m₁₉, m₁₈, m₁₇, m₁₆, m₅]; rfl
  · rw [rd₁₉, rd₁₈, rd₁₇, rd₁₆, rd₅]; rfl
  · rw [wr₁₉, wr₁₈, wr₁₇, wr₁₆, wr₅]; rfl
  · rw [sp₁₉, sp₁₈, sp₁₇, sp₁₆, sp₅]; rfl
  · rw [lr₁₉, lr₁₈, lr₁₇, lr₁₆, lr₅]; rfl
  · rw [sy₁₉, sy₁₈, sy₁₇, sy₁₆, sy₅]; rfl

/-! ## The table -/

theorem tbl_length (K : Nat → Nat) (pos : Nat → Nat → Nat) : (tbl K pos).length = 256 := by
  simp only [tbl, List.length_map, List.length_range]

theorem tbl_getD (K : Nat → Nat) (pos : Nat → Nat → Nat) {i : Nat} (hi : i < 256) : (tbl K pos).getD i 0 = tw K pos i := by
  simp only [tbl, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi, Option.map_some,
    Option.getD_some]

theorem dw_hi {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) : ((dw a b).extractLsb' 32 32).toNat = a := by
  rw [BitVec.extractLsb'_toNat, dw, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega_using [ha, hb]

theorem dw_lo {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) : ((dw a b).extractLsb' 0 32).toNat = b := by
  rw [BitVec.extractLsb'_toNat, dw, BitVec.toNat_ofNat, Nat.shiftRight_zero]
  omega_using [ha, hb]

/-- Lane `e` of the vector of the values `f` at positions `P … P + 3`. -/
theorem vword_dw2 (f : Nat → Nat) (hf : ∀ p, f p < 2 ^ 32) (P : Nat) {e : Nat} (he : e < 4) :
    (vword (dw (f (P + 1)) (f P) ++ dw (f (P + 3)) (f (P + 2))) e).toNat = f (P + swap1 e) := by
  obtain ⟨v0, v1, v2, v3⟩ := vword_append (dw (f (P + 1)) (f P)) (dw (f (P + 3)) (f (P + 2)))
  rcases (by omega_using [he] : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3) with rfl | rfl | rfl | rfl
  · rw [v0, dw_hi (hf _) (hf _)]; rfl
  · rw [v1, dw_lo (hf _) (hf _)]; rfl
  · rw [v2, dw_hi (hf _) (hf _)]; rfl
  · rw [v3, dw_lo (hf _) (hf _)]; rfl

theorem zeta_lt32 (m : Nat) : zeta m < 2 ^ 32 := Nat.lt_trans (zeta_lt m) (by decide)

/-- The doubleword of block `k` of `len ≥ 4`. -/
theorem tw_wide (K : Nat → Nat) (pos : Nat → Nat → Nat) {k : Nat} (hk1 : 1 ≤ k) (hk : k ≤ 64) :
    tw K pos (k - 1) = dw (shoup (zeta (K k))) (zeta (K k)) := by
  rw [tw, ite_eq_left (by omega_using [hk1, hk] : k - 1 < 64), Nat.sub_add_cancel hk1]

/-- `z'` and `z` of block `k`, in lanes 0 and 1 of its load. -/
theorem vword_wide (K : Nat → Nat) (pos : Nat → Nat → Nat) {k : Nat} (hk1 : 1 ≤ k) (hk : k ≤ 64) (y : BitVec 64) :
    (vword (tw K pos (k - 1) ++ y) 0).toNat = shoup (zeta (K k)) ∧ (vword (tw K pos (k - 1) ++ y) 1).toNat = zeta (K k) := by
  rw [(vword_append _ _).1, (vword_append _ _).2.1, tw_wide K pos hk1 hk]
  exact ⟨dw_hi (shoup_lt (zeta_lt _)) (zeta_lt32 _), dw_lo (shoup_lt (zeta_lt _)) (zeta_lt32 _)⟩

/-- A doubleword of group `g`'s vector `k`, its zetas (`pr = 0`) or their `z'`. -/
theorem tw_narrow (K : Nat → Nat) (pos : Nat → Nat → Nat) {g k pr h : Nat} (hk : k < 3) (hpr : pr < 2) (hh : h < 2) :
    tw K pos (64 + 12 * g + 4 * k + 2 * pr + h) =
      if pr = 0 then dw (zeta (K (pos g k + 2 * h + 1))) (zeta (K (pos g k + 2 * h)))
      else dw (shoup (zeta (K (pos g k + 2 * h + 1)))) (shoup (zeta (K (pos g k + 2 * h)))) := by
  rw [tw, ite_eq_right (by omega_using [] : ¬ 64 + 12 * g + 4 * k + 2 * pr + h < 64)]
  dsimp only
  rw [show 64 + 12 * g + 4 * k + 2 * pr + h - 64 = 12 * g + 4 * k + 2 * pr + h by omega_using [],
    show (12 * g + 4 * k + 2 * pr + h) / 12 = g by omega_using [hk, hpr, hh],
    show (12 * g + 4 * k + 2 * pr + h) % 12 / 4 = k by omega_using [hk, hpr, hh],
    show (12 * g + 4 * k + 2 * pr + h) % 2 = h by omega_using [hh]]
  by_cases e : pr = 0
  · rw [ite_eq_left e, ite_eq_left (by omega_using [e, hh] : (12 * g + 4 * k + 2 * pr + h) % 4 < 2)]
  · rw [ite_eq_right e, ite_eq_right (by omega_using [e, hpr, hh] : ¬ (12 * g + 4 * k + 2 * pr + h) % 4 < 2)]

/-- The lanes of group `g`'s vector `k` of zetas, and of their `z'`. -/
theorem vword_narrow (K : Nat → Nat) (pos : Nat → Nat → Nat) {g k e : Nat} (hk : k < 3) (he : e < 4) :
    (vword (tw K pos (64 + 12 * g + 4 * k) ++ tw K pos (64 + 12 * g + 4 * k + 1)) e).toNat = zeta (K (pos g k + swap1 e)) ∧
    (vword (tw K pos (64 + 12 * g + 4 * k + 2) ++ tw K pos (64 + 12 * g + 4 * k + 3)) e).toNat =
      shoup (zeta (K (pos g k + swap1 e))) := by
  have a0 := tw_narrow K pos (g := g) hk (pr := 0) (h := 0) (by decide) (by decide)
  have a1 := tw_narrow K pos (g := g) hk (pr := 0) (h := 1) (by decide) (by decide)
  have b0 := tw_narrow K pos (g := g) hk (pr := 1) (h := 0) (by decide) (by decide)
  have b1 := tw_narrow K pos (g := g) hk (pr := 1) (h := 1) (by decide) (by decide)
  simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one, ↓reduceIte, Nat.one_ne_zero] at a0 a1 b0 b1
  rw [show 64 + 12 * g + 4 * k + 2 + 1 = 64 + 12 * g + 4 * k + 2 + 1 from rfl] at b1
  rw [a0, a1, b0, show 64 + 12 * g + 4 * k + 3 = 64 + 12 * g + 4 * k + 2 + 1 from rfl, b1,
    show pos g k + 2 + 1 = pos g k + 3 from rfl]
  exact ⟨vword_dw2 (fun p => zeta (K p)) (fun _ => zeta_lt32 _) _ he,
    vword_dw2 (fun p => shoup (zeta (K p))) (fun _ => shoup_lt (zeta_lt _)) _ he⟩

/-- A load from the table `nm` of `K`, doubleword `i` on. -/
theorem exec_tbl (s : State) (d : VReg) (nm : String) (K : Nat → Nat) (pos : Nat → Nat → Nat) {a b : Reg} (ha : a ≠ .r0)
    (hs : s.gpr a = s.syms nm) {i : Nat} (hi : i + 2 ≤ 256) (hb : s.gpr b = BitVec.ofNat 64 (8 * i)) :
    exec (.lxvd2xTbl d a b nm (tbl K pos)) s = some (s.writeV d (tw K pos i ++ tw K pos (i + 1))) := by
  have ho : (s.gpr b).toNat = 8 * i := by
    rw [hb, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [hi])]
  simp only [reduceExec, ho, hs, tbl_length K pos, show 8 * i % 8 = 0 by omega_using [],
    show 8 * i / 8 = i by omega_using [], hi, ne_eq, ha, not_false_eq_true, and_self, ite_true,
    tbl_getD K pos (show i < 256 by omega_using [hi]), tbl_getD K pos (show i + 1 < 256 by omega_using [hi])]

/-! ## The table's address -/

theorem exec_adrSym4 (s : State) (nm : String) :
    exec (.adrSym .r4 nm) s = some { s.write .r4 (s.syms nm) with
      lr := s.unknowns 0, unknowns := fun n => s.unknowns (n + 1) } := by
  simp only [reduceExec, ne_eq, reduceCtorEq, not_false_eq_true, ite_true]

/-- The state `symHead` leaves: the table's address in `r4`, `r0` written. -/
structure HeadOut (nm : String) (s₀ t : State) : Prop where
  r4 : t.gpr .r4 = s₀.syms nm
  gpr : ∀ r, r ≠ .r0 → r ≠ .r4 → t.gpr r = s₀.gpr r
  vpr : t.vpr = s₀.vpr
  mem : t.mem = s₀.mem
  rd : t.rd = s₀.rd
  wr : t.wr = s₀.wr
  sp : t.sp = s₀.sp
  lr : t.lr = s₀.lr
  syms : t.syms = s₀.syms

theorem symHead_run (nm : String) (s₀ : State) : WP isa (.block (symHead nm)) s₀ (HeadOut nm s₀) := by
  unfold symHead
  refine WP.block_cons_iff.2 ⟨_, rfl, ?_⟩
  refine WP.block_cons_iff.2 ⟨_, exec_adrSym4 _ nm, ?_⟩
  refine WP.block_cons_iff.2 ⟨_, rfl, WP.block_nil ?_⟩
  refine ⟨?_, fun r h0 h4 => ?_, rfl, rfl, rfl, rfl, rfl, ?_, rfl⟩
  · simp only [State.write, ite_true]
  · simp only [State.write, h0, h4, ite_false]
  · simp only [State.write, reduceCtorEq, ite_false, ite_true]

end VG.Proof.MlDsa.PPC64LE.VNtt
