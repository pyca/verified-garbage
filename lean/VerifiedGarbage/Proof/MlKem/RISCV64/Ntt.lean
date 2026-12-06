module

public import VerifiedGarbage.Proof.MlKem.RISCV64.Reduce
public import VerifiedGarbage.Proof.MlKem.NttLayer
public import VerifiedGarbage.Proof.Framework.RISCV64.Taint
import VerifiedGarbage.Proof.MlKem.RISCV64.Add
import VerifiedGarbage.Proof.Framework.RISCV64.Run
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Offset
import all Init.Data.Nat.Bitwise.Basic
meta import VerifiedGarbage.Proof.MlKem.RISCV64.Reduce
meta import VerifiedGarbage.Proof.MlKem.NttLayer
meta import VerifiedGarbage.Proof.Framework.RISCV64.Taint
meta import VerifiedGarbage.Proof.MlKem.RISCV64.Add
meta import VerifiedGarbage.Proof.Framework.RISCV64.Run
meta import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.Framework.Offset
meta import Init.Data.Nat.Bitwise.Basic
public import VerifiedGarbage.Proof.MlKem.Blocks
public import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.RISCV64.Steps
import VerifiedGarbage.Proof.Framework.RISCV64.Exec
meta import VerifiedGarbage.Proof.Framework.RISCV64.Exec
meta import VerifiedGarbage.Proof.Framework.RISCV64.Steps
meta import VerifiedGarbage.Proof.MlKem.Blocks
meta import VerifiedGarbage.Proof.MlKem.Mem
meta import VerifiedGarbage.Proof.Framework.Omega

/-! ### `MlKem.RISCV64.Lazy`, which this module and modules that import it used -/

section

/-!
# ML-KEM on RISC-V: the lazy butterflies' values

As ML-DSA's on RISC-V (`Proof/MlDsa/RISCV64/Arith/Ntt.lean`), for
`q = 3329`: `barrettM` leaves `barM x = x - ⌊x · m / 2⁶⁴⌋ · q` for
`m = ⌊2⁶⁴ / q⌋`, less than `2q` and congruent to `x` for every `x` (`barM_lt`,
`barM_mod`), and `reduceM` leaves `x mod q` (`redM_toNat`).

* `opB` is what the forward butterfly stores, `(x + t, x − t + 2q)` for the
  reduced product `t` of `y` and the zeta, computed on 64 bits and stored as
  the low word; for `x < 13 q` it is that sum and difference, less than `2q`
  more than `x` and congruent to the specification's butterfly, so a layer
  takes `Rel b` to `Rel (b + 2)` (`layerB_rel`), and seven layers from
  `Rel 1` end at `Rel 15`.
* `opIB` is the inverse butterfly's, `(x + y, t)` for the reduced product
  `t` of the zeta and `y − x + 64 q`: for `x, y < b q` with `b ≤ 64`, a layer
  takes `Rel b` to `Rel 2b` (`layerIB_rel`), and seven layers from `Rel 1`
  end at `Rel 128`.
-/

@[expose] public section

namespace VG.Proof.MlKem.RISCV64.Lazy

open VG VG.RISCV64
open VG.Spec.MlKem
open VG.Proof.MlKem (wbfly wBlockN wBlk_ok layF layF_get n_eq q_eq)

/-! ## Barrett reduction on 64 bits -/

/-- `m = ⌊2⁶⁴ / q⌋`, and `m q + 2988 = 2⁶⁴`. -/
theorem m_q : 5541226816974932 * q + 2988 = 2 ^ 64 := by rw [q_eq]

/-- The quotient's estimate, `⌊x · m / 2⁶⁴⌋`, as `mulhu` computes it. -/
def barQ (x : BitVec 64) : BitVec 64 := BitVec.ofNat 64 (x.toNat * 5541226816974932 / 2 ^ 64)

theorem bar_spec (x : Nat) (hx : x < 2 ^ 64) :
    x * 5541226816974932 / 2 ^ 64 * q ≤ x ∧ x < x * 5541226816974932 / 2 ^ 64 * q + 2 * q := by
  have hd := Nat.div_add_mod (x * 5541226816974932) (2 ^ 64)
  have hr := Nat.mod_lt (x * 5541226816974932) (show 0 < 2 ^ 64 by decide)
  generalize x * 5541226816974932 / 2 ^ 64 = T at *
  generalize x * 5541226816974932 % 2 ^ 64 = R at *
  have key : x * 2 ^ 64 = T * q * 2 ^ 64 + (R * q + 2988 * x) := by
    have := m_q
    calc x * 2 ^ 64 = x * (5541226816974932 * q + 2988) := by rw [this]
      _ = (x * 5541226816974932) * q + 2988 * x := by rw [Nat.mul_add, Nat.mul_assoc, Nat.mul_comm 2988 x]
      _ = (2 ^ 64 * T + R) * q + 2988 * x := by rw [hd]
      _ = T * q * 2 ^ 64 + (R * q + 2988 * x) := by
        rw [Nat.add_mul, Nat.add_assoc, Nat.mul_comm (2 ^ 64) T, Nat.mul_right_comm T (2 ^ 64) q]
  have hq : 2988 < q := by rw [q_eq]; decide
  generalize q = Q at *
  have e1 : R * Q < 2 ^ 64 * Q := Nat.mul_lt_mul_of_pos_right hr (by omega_using [hq])
  have e2 : 2988 * x < Q * 2 ^ 64 := Nat.mul_lt_mul_of_le_of_lt (by omega_using [hq]) hx (by omega_using [hq])
  have hle : T * Q ≤ x :=
    Nat.le_of_mul_le_mul_right (show T * Q * 2 ^ 64 ≤ x * 2 ^ 64 by omega_using [key]) (Nat.two_pow_pos 64)
  have h2 : x * 2 ^ 64 < T * Q * 2 ^ 64 + 2 * Q * 2 ^ 64 := by omega_using [hx, key, hq, e1]
  rw [← Nat.add_mul] at h2
  exact ⟨hle, Nat.lt_of_mul_lt_mul_right h2⟩

/-- What `barrettM d t` leaves in `d`. -/
def barM (x : BitVec 64) : BitVec 64 := x - barQ x * 3329

theorem barM_toNat (x : BitVec 64) :
    (barM x).toNat = x.toNat - x.toNat * 5541226816974932 / 2 ^ 64 * q := by
  obtain ⟨hle, -⟩ := bar_spec x.toNat x.isLt
  have hx := x.isLt
  have hT : (barQ x).toNat = x.toNat * 5541226816974932 / 2 ^ 64 := by
    unfold barQ; rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by rw [q_eq] at hle; omega_using [])
  unfold barM
  generalize barQ x = B at hT ⊢
  generalize x.toNat * 5541226816974932 / 2 ^ 64 = T at hle hT ⊢
  subst hT
  rw [q_eq] at hle ⊢
  have hm : (B * 3329).toNat = B.toNat * 3329 := by
    rw [BitVec.toNat_mul, show (3329 : BitVec 64).toNat = 3329 from rfl]
    exact Nat.mod_eq_of_lt (by omega_using [hle])
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hm]; omega_using [hle]), hm]

theorem barM_lt (x : BitVec 64) : (barM x).toNat < 2 * q := by
  obtain ⟨hle, hlt⟩ := bar_spec x.toNat x.isLt
  rw [barM_toNat]; omega_using [hle, hlt]

theorem barM_mod (x : BitVec 64) : (barM x).toNat % q = x.toNat % q := by
  obtain ⟨hle, -⟩ := bar_spec x.toNat x.isLt
  rw [barM_toNat]
  generalize x.toNat * 5541226816974932 / 2 ^ 64 = T at hle ⊢
  have e : x.toNat = (x.toNat - T * q) + q * T := by rw [Nat.mul_comm q T]; omega_using [hle]
  conv => rhs; rw [e]
  rw [Nat.add_mul_mod_self_left]

/-- What `reduceM d t` leaves in `d`. -/
def redM (x : BitVec 64) : BitVec 64 := fixq (barM x - 3329)

theorem redM_toNat (x : BitVec 64) : (redM x).toNat = x.toNat % q := by
  unfold redM
  rw [fixq_subq (barM_lt x), barM_mod]

/-! ## Words -/

/-- A coefficient as the code stores it. -/
abbrev Word := Fin 4294967296

/-- Words of a polynomial. -/
abbrev WPoly := Vector Word n

/-- A word on 64 bits. -/
abbrev w64 (x : Word) : BitVec 64 := BitVec.ofNat 64 x.val

/-- The low word of a value on 64 bits. -/
abbrev toW (v : BitVec 64) : Word := Fin.ofNat _ v.toNat

/-- A zeta on 64 bits. -/
abbrev z64 (z : Zq) : BitVec 64 := BitVec.ofNat 64 z.val

/-- The residue of a word. -/
abbrev residue (x : Word) : Zq := Fin.ofNat q x.val

theorem w64_toNat (x : Word) : (w64 x).toNat = x.val := by
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by have := x.isLt; omega_using [])

/-! ## The forward butterfly -/

/-- The reduced product of `y` and the zeta. -/
def prod (y : Word) (z : Zq) : Nat := (barM (z64 z * w64 y)).toNat

theorem z64_mul (y : Word) (z : Zq) : (z64 z * w64 y).toNat = z.val * y.val := by
  have hz : z.val < 3329 := z.isLt
  have hy : y.val < 4294967296 := y.isLt
  have e1 : z.val % 2 ^ 64 = z.val := Nat.mod_eq_of_lt (by omega_using [hz])
  rw [BitVec.toNat_mul, w64_toNat, BitVec.toNat_ofNat, e1]
  have := Nat.mul_lt_mul_of_lt_of_le hz (Nat.le_of_lt hy) (by omega_using [])
  exact Nat.mod_eq_of_lt (by omega_using [this])

theorem prod_lt (y : Word) (z : Zq) : prod y z < 2 * q := barM_lt _

theorem prod_mod (y : Word) (z : Zq) : prod y z % q = z.val * y.val % q := by
  rw [prod, barM_mod, z64_mul]

/-- What the forward butterfly stores: `x + t` and `x − t + 2q`, on 64 bits,
as words. -/
def opB (x y : Word) (z : Zq) : Word × Word :=
  (toW (w64 x + barM (z64 z * w64 y)), toW (w64 x - barM (z64 z * w64 y) + 6658))

theorem opB_values (x y : Word) (z : Zq) (hx : x.val < 13 * q) :
    (opB x y z).1.val = x.val + prod y z ∧ (opB x y z).2.val = x.val + 2 * q - prod y z := by
  have ht := prod_lt y z
  have hx' := w64_toNat x
  simp only [opB, toW, Fin.val_ofNat]
  unfold prod at ht ⊢
  generalize barM (z64 z * w64 y) = T at ht ⊢
  rw [q_eq] at hx ht ⊢
  constructor
  · rw [BitVec.toNat_add, hx', Nat.mod_eq_of_lt (by omega_using [hx, ht]), Nat.mod_eq_of_lt (by omega_using [ht])]
  · have e : (w64 x - T + 6658).toNat = x.val + 6658 - T.toNat := by
      generalize w64 x = X at hx' ⊢
      bv_omega
    rw [e, Nat.mod_eq_of_lt (by omega_using [hx])]

theorem opB_bound (x y : Word) (z : Zq) {b : Nat} (hb : b ≤ 13) (hx : x.val < b * q) :
    (opB x y z).1.val < (b + 2) * q ∧ (opB x y z).2.val < (b + 2) * q := by
  have hv := opB_values x y z (Nat.lt_of_lt_of_le hx (Nat.mul_le_mul_right q hb))
  have ht := prod_lt y z
  rw [hv.1, hv.2, Nat.add_mul]
  omega_using [hx, ht]

theorem opB_residue (x y : Word) (z : Zq) (hx : x.val < 13 * q) :
    residue (opB x y z).1 = residue x + z * residue y ∧
    residue (opB x y z).2 = residue x - z * residue y := by
  have hv := opB_values x y z hx
  have ht := prod_lt y z
  have hm' : (z * residue y).val = prod y z % q := by
    rw [Fin.val_mul, residue, Fin.val_ofNat, Nat.mul_mod_mod, prod_mod]
  constructor
  · apply Fin.ext
    rw [Fin.val_add, hm']
    change (opB x y z).1.val % q = (x.val % q + prod y z % q) % q
    rw [hv.1, Nat.add_mod]
  · apply Fin.ext
    rw [Fin.val_sub, hm']
    change (opB x y z).2.val % q = (q - prod y z % q + x.val % q) % q
    rw [hv.2]
    have ht' : prod y z < 2 * 3329 := ht
    change (x.val + 2 * 3329 - prod y z) % 3329 = (3329 - prod y z % 3329 + x.val % 3329) % 3329
    omega_using [ht']

/-! ## The inverse butterfly -/

/-- The reduced product of the zeta and `y − x + 64 q`, on 64 bits. -/
def prodI (x y : Word) (z : Zq) : Nat := (barM (z64 z * (w64 y - w64 x + 213056))).toNat

/-- What the inverse butterfly stores: `x + y`, and the reduced product of
the zeta and `y − x + 64 q`, as words. -/
def opIB (x y : Word) (z : Zq) : Word × Word :=
  (toW (w64 x + w64 y), toW (barM (z64 z * (w64 y - w64 x + 213056))))

theorem opIB_values (x y : Word) (z : Zq) (hx : x.val < 64 * q) (hy : y.val < 64 * q) :
    (opIB x y z).1.val = x.val + y.val ∧ (opIB x y z).2.val = prodI x y z ∧
      prodI x y z < 2 * q ∧ prodI x y z % q = z.val * (y.val + 64 * q - x.val) % q := by
  have hx' := w64_toNat x
  have hy' := w64_toNat y
  have hz : z.val < 3329 := z.isLt
  rw [q_eq] at hx hy
  have hd : (w64 y - w64 x + 213056).toNat = y.val + 213056 - x.val := by
    generalize w64 x = X at hx' ⊢
    generalize w64 y = Y at hy' ⊢
    bv_omega
  have hp : (z64 z * (w64 y - w64 x + 213056)).toNat = z.val * (y.val + 213056 - x.val) := by
    have e1 : z.val % 2 ^ 64 = z.val := Nat.mod_eq_of_lt (by omega_using [hz])
    rw [BitVec.toNat_mul, hd, BitVec.toNat_ofNat, e1]
    have := Nat.mul_lt_mul_of_lt_of_le hz (show y.val + 213056 - x.val ≤ 2 ^ 19 by omega_using [hy]) (by omega_using [])
    exact Nat.mod_eq_of_lt (by omega_using [this])
  have hl := barM_lt (z64 z * (w64 y - w64 x + 213056))
  rw [q_eq] at hl
  refine ⟨?_, ?_, by rw [q_eq]; exact hl, ?_⟩
  · simp only [opIB, toW, Fin.val_ofNat]
    rw [BitVec.toNat_add, hx', hy', Nat.mod_eq_of_lt (by omega_using [hx, hy]), Nat.mod_eq_of_lt (by omega_using [])]
  · simp only [opIB, toW, Fin.val_ofNat, prodI]
    exact Nat.mod_eq_of_lt (by omega_using [hl])
  · have := barM_mod (z64 z * (w64 y - w64 x + 213056))
    rw [hp] at this
    exact this

theorem opIB_bound (x y : Word) (z : Zq) {b : Nat} (hb : 1 ≤ b) (hb' : b ≤ 64) (hx : x.val < b * q)
    (hy : y.val < b * q) : (opIB x y z).1.val < 2 * b * q ∧ (opIB x y z).2.val < 2 * b * q := by
  have hv := opIB_values x y z (Nat.lt_of_lt_of_le hx (Nat.mul_le_mul_right q hb'))
    (Nat.lt_of_lt_of_le hy (Nat.mul_le_mul_right q hb'))
  rw [hv.1, hv.2.1, Nat.mul_assoc]
  constructor
  · omega_using [hx, hy]
  · exact Nat.lt_of_lt_of_le hv.2.2.1 (Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_left q hb))

theorem opIB_residue (x y : Word) (z : Zq) (hx : x.val < 64 * q) (hy : y.val < 64 * q) :
    residue (opIB x y z).1 = residue x + residue y ∧
    residue (opIB x y z).2 = z * (residue y - residue x) := by
  have hv := opIB_values x y z hx hy
  constructor
  · apply Fin.ext
    rw [Fin.val_add]
    change (opIB x y z).1.val % q = (x.val % q + y.val % q) % q
    rw [hv.1, Nat.add_mod]
  · apply Fin.ext
    change (opIB x y z).2.val % q = (z * (residue y - residue x)).val
    rw [hv.2.1, hv.2.2.2, Fin.val_mul, Fin.val_sub, residue, residue, Fin.val_ofNat, Fin.val_ofNat]
    have hl : (y.val + 64 * q - x.val) % q = (q - x.val % q + y.val % q) % q := by
      rw [q_eq] at hx hy ⊢; omega_using [hx]
    rw [Nat.mul_mod, hl, Nat.mul_mod z.val ((q - x.val % q + y.val % q) % q), Nat.mod_mod]

/-! ## Layers -/

/-- Words bounded by `b q` whose residues are `f`'s. -/
def Rel (b : Nat) (F : WPoly) (f : Poly) : Prop :=
  ∀ i < 256, F[i]!.val < b * q ∧ residue F[i]! = f[i]!

/-- A polynomial's coefficients as words. -/
def lift (f : Poly) : WPoly := f.map fun x => ⟨x.val, Nat.lt_trans x.isLt (by decide)⟩

theorem lift_get (f : Poly) {i : Nat} (hi : i < 256) : ((lift f)[i]!).val = (f[i]!).val := by
  rw [getElem!_pos (lift f) i hi, lift, Vector.getElem_map, getElem!_pos f i hi]

theorem lift_rel (f : Poly) : Rel 1 (lift f) f := by
  intro i hi
  have he := lift_get f hi
  refine ⟨by rw [he, Nat.one_mul]; exact f[i]!.isLt, Fin.ext ?_⟩
  rw [Fin.val_ofNat, he]; exact Nat.mod_eq_of_lt f[i]!.isLt

/-- A layer of the forward butterflies on words. -/
def layerB (F : WPoly) (len : Nat) : WPoly := layF (wBlockN opB) F len (fun c => 128 / len + c) (128 / len)

/-- A layer of the inverse butterflies on words. -/
def layerIB (F : WPoly) (len : Nat) : WPoly :=
  layF (wBlockN opIB) F len (fun c => 256 / len - 1 - c) (128 / len)

theorem len_facts {len : Nat} (hlen : len ∈ [2, 4, 8, 16, 32, 64, 128]) :
    0 < len ∧ 2 * len * (128 / len) = 256 ∧
      ∀ i < 256, (i % (2 * len) < len → i + len < 256) ∧ (¬ i % (2 * len) < len → len ≤ i) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlen
  rcases hlen with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨by decide, by decide, ?_⟩
  all_goals intro i hi; omega_using [hi]

theorem layerB_rel {b : Nat} (hb : b ≤ 13) {F : WPoly} {f : Poly} (hF : Rel b F f)
    {len : Nat} (hlen : len ∈ [2, 4, 8, 16, 32, 64, 128]) :
    Rel (b + 2) (layerB F len) (nttLayer f len) := by
  have hl := len_facts hlen
  intro i hi
  rw [layerB, layF_get (wBlk_ok opB) F hl.1 _ (by omega) hi, nttLayer_get f hl.1 hl.2.1 hi]
  simp only [ite_eq_left (show i < 2 * len * (128 / len) by omega)]
  by_cases h : i % (2 * len) < len
  · simp only [ite_eq_left h]
    have h0 := hF i hi
    have h1 := hF (i + len) ((hl.2.2 i hi).1 h)
    exact ⟨(opB_bound _ _ _ hb h0.1).1, by
      rw [(opB_residue _ _ _ (Nat.lt_of_lt_of_le h0.1 (Nat.mul_le_mul_right q hb))).1, h0.2, h1.2]⟩
  · simp only [ite_eq_right h]
    have h0 := hF (i - len) (by omega_using [hi])
    have h1 := hF i hi
    exact ⟨(opB_bound _ _ _ hb h0.1).2, by
      rw [(opB_residue _ _ _ (Nat.lt_of_lt_of_le h0.1 (Nat.mul_le_mul_right q hb))).2, h0.2, h1.2]⟩

theorem layerIB_rel {b : Nat} (hb : 1 ≤ b) (hb' : b ≤ 64) {F : WPoly} {f : Poly}
    (hF : Rel b F f) {len : Nat} (hlen : len ∈ [2, 4, 8, 16, 32, 64, 128]) :
    Rel (2 * b) (layerIB F len) (nttInvLayer f len) := by
  have hl := len_facts hlen
  have lt : ∀ {x : Word}, x.val < b * q → x.val < 64 * q := fun h =>
    Nat.lt_of_lt_of_le h (Nat.mul_le_mul_right q hb')
  intro i hi
  rw [layerIB, layF_get (wBlk_ok opIB) F hl.1 _ (by omega) hi, nttInvLayer_get f hl.1 hl.2.1 hi]
  simp only [ite_eq_left (show i < 2 * len * (128 / len) by omega)]
  by_cases h : i % (2 * len) < len
  · simp only [ite_eq_left h]
    have h0 := hF i hi
    have h1 := hF (i + len) ((hl.2.2 i hi).1 h)
    exact ⟨(opIB_bound _ _ _ hb hb' h0.1 h1.1).1, by
      rw [(opIB_residue _ _ _ (lt h0.1) (lt h1.1)).1, h0.2, h1.2]⟩
  · simp only [ite_eq_right h]
    have h0 := hF (i - len) (by omega_using [hi])
    have h1 := hF i hi
    exact ⟨(opIB_bound _ _ _ hb hb' h0.1 h1.1).2, by
      rw [(opIB_residue _ _ _ (lt h0.1) (lt h1.1)).2, h0.2, h1.2]⟩

/-! ## Words in memory -/

/-- The words of `W` stored at `p`. -/
def LP (m : Mem) (p : Addr) (W : WPoly) : Prop := ∀ i < n, (coeffAt m p i).toNat = W[i]!.val

theorem lp_writeW {m : Mem} {p : Addr} {W : WPoly} (h : LP m p W) {j : Nat} (hj : j < n) (x : Word)
    {v : BitVec 32} (hv : v.toNat = x.val) : LP (m.writeW (coeffAddr p j) v) p (W.set! j x) := by
  intro i hi
  rw [coeffAt_writeW m p hi hj]
  split
  · subst j; rw [VG.Proof.MlKem.vget_set_self _ hi, hv]
  · rw [VG.Proof.MlKem.vget_set_ne _ hi ‹_›, h i hi]

theorem lp_lift {m : Mem} {p : Addr} {f : Poly} (h : PolyIs m p f) : LP m p (lift f) := fun i hi => by
  rw [polyIs_toNat h hi, lift_get f (by rw [n_eq] at hi; exact hi)]

theorem w64_load {v : BitVec 32} {x : Word} (h : v.toNat = x.val) : v.setWidth 64 = w64 x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := x.isLt; omega_using [])]

theorem toW_store (v : BitVec 64) : (v.setWidth 32).toNat = (toW v).val := by
  rw [BitVec.toNat_setWidth, Fin.val_ofNat]

end VG.Proof.MlKem.RISCV64.Lazy

end

end

/-!
# ML-KEM on RISC-V: `vg_mlkem_ntt`

As on PPC64LE (`Proof/MlKem/PPC64LE/Ntt.lean`), with no registers to save:
the table of the zetas stored (`setup_ok`); then the three nested loops of
`layerB`, `layF` and `wBlockN` on words (`Lazy.lean`, `Proof/MlKem/Blocks.lean`),
with an invariant each (`LInv`, `BInv`, `FInv`) saying which words `f` holds
(`LP`); the lazy butterfly is symbolically executed once for any (aligned)
pointers (`bfly_ok`), and stores the words `opB` gives (`lp_bfly`). Layer `ℓ`
has `len = 128 / 2^ℓ` and `2^ℓ` blocks. The seven layers leave words less
than `15 q` congruent to `NTT f` (`nttLB_rel`), which the last loop reduces,
coefficient by coefficient (`CInv`, `cstep`).
-/

@[expose] public section

namespace VG.Proof.MlKem.RISCV64.Ntt

open VG VG.RISCV64 VG.Impl.MlKem.RISCV64
open VG.Spec.MlKem
open VG.Proof.MlKem.RISCV64.Lazy (Word WPoly LP lp_writeW lp_lift w64 w64_load toW toW_store z64 opB layerB Rel
  lift residue layerB_rel barM redM redM_toNat barQ)
open VG.Proof.MlKem (wbfly wBlockN wbfly_get layF)

/-- The forward butterflies of a block, on words. -/
abbrev fblk : WPoly → Nat → Nat → Nat → Nat → WPoly := wBlockN opB

/-! ## Values -/

/-- A butterfly writes `f[j + len]`, then `f[j]`. -/
theorem lp_bfly {op : Word → Word → Zq → Word × Word} {m : Mem} {F : Addr} {W : WPoly} (h : LP m F W)
    {j len : Nat} (hj : j + len < n) (z : Zq) {v₁ v₂ : BitVec 32} (h₁ : v₁.toNat = (op W[j]! W[j + len]! z).2.val)
    (h₂ : v₂.toNat = (op W[j]! W[j + len]! z).1.val) :
    LP ((m.writeW (coeffAddr F (j + len)) v₁).writeW (coeffAddr F j) v₂) F (wbfly op W j len z) :=
  lp_writeW (lp_writeW h hj _ h₁) (by omega_arith) _ h₂

/-! ## Loops on two pointers -/

/-- A `do … while (a ≠ b)` loop whose body runs `N` times: iteration `i`
keeps the invariant, and leaves `a ≠ b` exactly when it is not the last. -/
theorem wp_loop_ne {body : Prog isa} {a b : Reg} {Q : State → Prop} (Inv : Nat → State → Prop) {N : Nat}
    (hN : 0 < N)
    (hstep : ∀ i < N, ∀ s, Inv i s →
      WP isa body s (fun s' => Inv (i + 1) s' ∧ (s'.gpr a != s'.gpr b) = decide (i + 1 ≠ N)))
    (hQ : ∀ s, Inv N s → Q s) {s₀ : State} (h0 : Inv 0 s₀) : WP isa (.loop body (.ne a b)) s₀ Q := by
  let I : Nat → State → Prop := fun n s => ∃ i, i < N ∧ n = N - i ∧ Inv i s
  have hI : I N s₀ := ⟨0, hN, (Nat.sub_zero N).symm, h0⟩
  refine WP.loop (M := isa) (body := body) (c := .ne a b) (Q := Q) I ?_ N s₀ hI
  rintro n s ⟨i, hi, rfl, hs⟩
  refine WP.mono (hstep i hi s hs) fun s' ⟨hs', hz⟩ => ?_
  have ev : isa.eval (.ne a b) s' = some (decide (i + 1 ≠ N)) := by
    show (some (s'.gpr a != s'.gpr b) : Option Bool) = _
    rw [hz]
  by_cases h : i + 1 = N
  · refine .inl ⟨by rw [ev]; simp [h], hQ s' (h ▸ hs')⟩
  · exact .inr ⟨by rw [ev]; simp [h], N - (i + 1), by omega_using [hi], i + 1, by omega_using [hi, h], rfl, hs'⟩

/-- Two pointers into the same buffer differ exactly when their offsets do. -/
theorem ptr_bne (p : BitVec 64) {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (p + BitVec.ofNat 64 a != p + BitVec.ofNat 64 b) = decide (a ≠ b) := by
  by_cases h : a = b
  · subst h; simp
  · have h2 : BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := fun e => h (by
      have := congrArg BitVec.toNat e
      rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this)
    have h3 : p + BitVec.ofNat 64 a ≠ p + BitVec.ofNat 64 b := fun e => h2 (by
      have := congrArg (· - p) e
      simpa using this)
    simp [h3, h]

/-! ## The butterfly -/

section
variable {s : State} {x z : BitVec 64} {o : Nat}

theorem bfly_ok (ho : o < 2048) (h5 : s.gpr .a2 = x) (h7 : s.gpr .a4 = z)
    (h8 : s.gpr .a5 = 5541226816974932) (h9 : s.gpr .a6 = 3329) (h12 : s.gpr .t5 = 6658)
    (ia : InRegions (s.rd ++ s.wr) x 4) (ib : InRegions (s.rd ++ s.wr) (x + BitVec.ofNat 64 o) 4)
    (oa : InRegions s.wr x 4) (ob : InRegions s.wr (x + BitVec.ofNat 64 o) 4) (ax : x.toNat % 4 = 0)
    (ay : (x + BitVec.ofNat 64 o).toNat % 4 = 0) :
    WP isa (.block (bflyBody o)) s fun s' =>
      s'.gpr .a2 = x + 4 ∧ s'.gpr .a3 = s.gpr .a3 ∧ s'.gpr .a0 = s.gpr .a0 ∧
      s'.gpr .a1 = s.gpr .a1 ∧ s'.gpr .a4 = z ∧ s'.gpr .a5 = 5541226816974932 ∧ s'.gpr .a6 = 3329 ∧
      s'.gpr .t5 = 6658 ∧ (∀ r ∈ kept, s'.gpr r = s.gpr r) ∧
      s'.rd = s.rd ∧ s'.wr = s.wr ∧ s'.sp = s.sp ∧
      s'.mem = (s.mem.writeW (x + BitVec.ofNat 64 o) (((s.mem.readW x 32).setWidth 64 -
            barM (z * (s.mem.readW (x + BitVec.ofNat 64 o) 32).setWidth 64) + 6658).setWidth 32)).writeW x
          (((s.mem.readW x 32).setWidth 64 +
            barM (z * (s.mem.readW (x + BitVec.ofNat 64 o) 32).setWidth 64)).setWidth 32) := by
  crun [bflyBody, barrettM, barM, barQ, kept, ho, h5, h7, h8, h9, h12, ia, ib, oa, ob, ax, ay,
    List.forall_mem_cons, List.not_mem_nil, false_imp_iff, List.cons_append, List.nil_append]
  simp [Mem.writeW, Mem.readW, Mem.read]

end

/-! ## Loops -/

section
variable (s₀ : State)

abbrev F : Addr := s₀.gpr .a0
abbrev S : Addr := s₀.gpr .a1
abbrev P : Poly := polyAt s₀.mem (F s₀)

end

structure Pre (s₀ : State) : Prop where
  rd : s₀.rd = []
  wr : s₀.wr = [polyRegion (F s₀), polyRegion (S s₀)]
  disj : (polyRegion (F s₀)).Disjoint (polyRegion (S s₀))
  fitF : (F s₀).toNat + 1024 ≤ 2 ^ 64
  fitS : (S s₀).toNat + 1024 ≤ 2 ^ 64
  red : Reduced s₀.mem (F s₀)
  alF : (F s₀).toNat % 4 = 0
  alS : (S s₀).toNat % 8 = 0

/-- What the setup leaves in memory `m₁`. -/
structure Setup (s₀ : State) (m₁ : Mem) : Prop where
  tab : ∀ j < 128, m₁.readW (S s₀ + BitVec.ofNat 64 (4 * j)) 32 = BitVec.ofNat 32 (zetaTable.getD j 0)
  poly : PolyIs m₁ (F s₀) (P s₀)

/-- What every loop keeps, with the constant `k5` in `t5`. -/
structure Env (k5 : BitVec 64) (s₀ : State) (m₁ : Mem) (s : State) : Prop where
  a0 : s.gpr .a0 = F s₀ + BitVec.ofNat 64 1024
  a5 : s.gpr .a5 = 5541226816974932
  a6 : s.gpr .a6 = 3329
  t5 : s.gpr .t5 = k5
  kept : ∀ r ∈ kept, s.gpr r = s₀.gpr r
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr
  sp : s.sp = s₀.sp
  frame : Frame [polyRegion (F s₀)] m₁ s.mem

theorem Env.inW {s₀ : State} (hp : Pre s₀) {m₁ : Mem} {s : State} {k5 : BitVec 64} (h : Env k5 s₀ m₁ s) {a : Addr} {k : Nat}
    (hc : (polyRegion (F s₀)).Contains a k) : InRegions s.wr a k := by
  rw [h.wr, hp.wr]; exact ⟨_, by simp, hc⟩

theorem Env.inR {s₀ : State} (hp : Pre s₀) {m₁ : Mem} {s : State} {k5 : BitVec 64} (h : Env k5 s₀ m₁ s) {a : Addr} {k : Nat}
    (hc : (polyRegion (F s₀)).Contains a k) : InRegions (s.rd ++ s.wr) a k := by
  rw [h.rd, h.wr, hp.rd, hp.wr]; exact ⟨_, by simp, hc⟩

theorem Env.inRS {s₀ : State} (hp : Pre s₀) {m₁ : Mem} {s : State} {k5 : BitVec 64} (h : Env k5 s₀ m₁ s) {a : Addr} {k : Nat}
    (hc : (polyRegion (S s₀)).Contains a k) : InRegions (s.rd ++ s.wr) a k := by
  rw [h.rd, h.wr, hp.rd, hp.wr]; exact ⟨_, by simp, hc⟩

/-- After `t` butterflies of the block from `st` with the zeta `zeta k` of
the layer with `len`, from `Q`: the zeta pointer is at `k + 1`, and `a3` at
the end of the block's first half. -/
structure FInv (s₀ : State) (m₁ : Mem) (Q : WPoly) (len k st : Nat) (t : Nat) (s : State) : Prop where
  env : Env 6658 s₀ m₁ s
  a1 : s.gpr .a1 = S s₀ + BitVec.ofNat 64 (4 * (k + 1))
  a2 : s.gpr .a2 = F s₀ + BitVec.ofNat 64 (4 * (st + t))
  a3 : s.gpr .a3 = F s₀ + BitVec.ofNat 64 (4 * (st + len))
  a4 : s.gpr .a4 = BitVec.ofNat 64 (zeta k).val
  poly : LP s.mem (F s₀) (fblk Q len k st t)

theorem fstep {s₀ : State} (hp : Pre s₀) {m₁ : Mem} {Q : WPoly} {len k st t : Nat} (hl : 4 * len < 2048)
    (hs : st + 2 * len ≤ 256) (ht : t < len) {s : State} (h : FInv s₀ m₁ Q len k st t s) :
    WP isa (.block (bflyBody (4 * len))) s fun s' =>
      FInv s₀ m₁ Q len k st (t + 1) s' ∧ (s'.gpr .a2 != s'.gpr .a3) = decide (t + 1 ≠ len) := by
  have ea : F s₀ + BitVec.ofNat 64 (4 * (st + t)) = coeffAddr (F s₀) (st + t) := rfl
  have eb : F s₀ + BitVec.ofNat 64 (4 * (st + t)) + BitVec.ofNat 64 (4 * len) =
      coeffAddr (F s₀) (st + t + len) := by
    rw [ptr_add, show 4 * (st + t) + 4 * len = 4 * (st + t + len) by omega_arith]
  have ca := coeff_contains (F s₀) (i := st + t) (by rw [n_eq]; omega_arith)
  have cb := coeff_contains (F s₀) (i := st + t + len) (by rw [n_eq]; omega_arith)
  have va := h.poly (st + t) (by rw [n_eq]; omega_arith)
  have vb := h.poly (st + t + len) (by rw [n_eq]; omega_arith)
  refine WP.mono (bfly_ok hl h.a2 h.a4 h.env.a5 h.env.a6 h.env.t5
    (by rw [ea]; exact h.env.inR hp ca) (by rw [eb]; exact h.env.inR hp cb)
    (by rw [ea]; exact h.env.inW hp ca) (by rw [eb]; exact h.env.inW hp cb)
    (align4_add hp.alF _) (by rw [eb]; exact align4_add hp.alF _))
    fun s' ⟨r5, r6, r3, r4, r7, r8, r9, r12, kp, rd, wr, sp, m⟩ =>
      ⟨⟨⟨r3.trans h.env.a0, r8, r9, r12, fun r hr => (kp r hr).trans (h.env.kept r hr), rd.trans h.env.rd,
        wr.trans h.env.wr, sp.trans h.env.sp, ?_⟩, r4.trans h.a1, ?_, r6.trans h.a3, r7, ?_⟩, ?_⟩
  · rw [m, eb, ea]
    exact (h.env.frame.writeW (List.mem_singleton_self _) _ cb).writeW (List.mem_singleton_self _) _ ca
  · rw [r5, ← Nat.add_assoc]; exact ptr_succ _ 4 _
  · rw [m, eb, ea, ← coeffAt_eq, ← coeffAt_eq, w64_load va, w64_load vb,
      show fblk Q len k st (t + 1) = wbfly opB (fblk Q len k st t) (st + t) len (zeta k)
        from foldl_range'_succ _ _ _ _]
    exact lp_bfly h.poly (by rw [n_eq]; omega_arith) _ (toW_store _) (toW_store _)
  · have e2 : s'.gpr .a2 = F s₀ + BitVec.ofNat 64 (4 * (st + t + 1)) := by rw [r5]; exact ptr_succ _ 4 _
    rw [e2, r6, h.a3, ptr_bne _ (by omega_arith) (by omega_arith)]
    exact decide_eq_decide.mpr ⟨fun e e' => e (by omega_arith), fun e e' => e (by omega_arith)⟩

/-! ## Blocks -/

section
variable {s : State} {x4 x5 y : BitVec 64} {o : Nat}

/-- The start of a block: its zeta, and the end of its first half. -/
theorem bpre_ok (ho : o < 2048) (h4 : s.gpr .a1 = x4) (h5 : s.gpr .a2 = x5)
    (i4 : InRegions (s.rd ++ s.wr) x4 4) (a4 : x4.toNat % 4 = 0) :
    WP isa (.block [.load .w .a4 .a1 0, .addi .a1 .a1 4, .addi .a3 .a2 o]) s
      fun s' => s'.gpr .a4 = (s.mem.readW x4 32).setWidth 64 ∧ s'.gpr .a1 = x4 + 4 ∧
        s'.gpr .a3 = x5 + BitVec.ofNat 64 o ∧ s'.gpr .a2 = x5 ∧
        s'.gpr .a0 = s.gpr .a0 ∧ s'.gpr .a5 = s.gpr .a5 ∧ s'.gpr .a6 = s.gpr .a6 ∧ s'.gpr .t5 = s.gpr .t5 ∧
        (∀ r ∈ kept, s'.gpr r = s.gpr r) ∧ s'.mem = s.mem ∧ s'.rd = s.rd ∧
        s'.wr = s.wr ∧ s'.sp = s.sp := by
  refine Steps.wp_lwu (a := x4) (by decide) (by rw [h4]; simp) a4 i4 fun s₁ u₁ =>
    Steps.wp_addi (by decide) fun s₂ u₂ => Steps.wp_addi ho fun s₃ u₃ => WP.block_nil ?_
  have g : ∀ r, r ≠ .a4 → r ≠ .a1 → r ≠ .a3 → s₃.gpr r = s.gpr r := fun r h1 h2 h3 => by
    rw [u₃.other r h3, u₂.other r h2, u₁.other r h1]
  refine ⟨by rw [u₃.other _ (by decide), u₂.other _ (by decide), u₁.gpr],
    by rw [u₃.other _ (by decide), u₂.gpr, u₁.other _ (by decide), h4]; rfl,
    by rw [u₃.gpr, u₂.other _ (by decide), u₁.other _ (by decide), h5],
    by rw [g _ (by decide) (by decide) (by decide), h5],
    g _ (by decide) (by decide) (by decide), g _ (by decide) (by decide) (by decide),
    g _ (by decide) (by decide) (by decide), g _ (by decide) (by decide) (by decide),
    fun r hr => g r (by revert r; decide) (by revert r; decide) (by revert r; decide),
    by rw [u₃.mem, u₂.mem, u₁.mem], by rw [u₃.rd, u₂.rd, u₁.rd], by rw [u₃.wr, u₂.wr, u₁.wr],
    by rw [u₃.sp, u₂.sp, u₁.sp]⟩

/-- The end of a block: the next block's start. -/
theorem bpost_ok (ho : o < 2048) (h5 : s.gpr .a2 = y) :
    WP isa (.block [.addi .a2 .a2 o]) s fun s' =>
      s'.gpr .a2 = y + BitVec.ofNat 64 o ∧ s'.gpr .a0 = s.gpr .a0 ∧ s'.gpr .a1 = s.gpr .a1 ∧
        s'.gpr .a5 = s.gpr .a5 ∧ s'.gpr .a6 = s.gpr .a6 ∧ s'.gpr .t5 = s.gpr .t5 ∧
        (∀ r ∈ kept, s'.gpr r = s.gpr r) ∧ s'.mem = s.mem ∧ s'.rd = s.rd ∧
        s'.wr = s.wr ∧ s'.sp = s.sp := by
  refine Steps.wp_addi ho fun s₁ u₁ => WP.block_nil ⟨by rw [u₁.gpr, h5], u₁.other _ (by decide),
    u₁.other _ (by decide), u₁.other _ (by decide), u₁.other _ (by decide), u₁.other _ (by decide),
    fun r hr => u₁.other r (by revert r; decide), u₁.mem, u₁.rd, u₁.wr, u₁.sp⟩

end

/-- After `c` blocks of the layer with `len` and `nb` blocks, from `Q`. -/
structure BInv (s₀ : State) (m₁ : Mem) (Q : WPoly) (len nb : Nat) (c : Nat) (s : State) : Prop where
  env : Env 6658 s₀ m₁ s
  a1 : s.gpr .a1 = S s₀ + BitVec.ofNat 64 (4 * (nb + c))
  a2 : s.gpr .a2 = F s₀ + BitVec.ofNat 64 (4 * (2 * len * c))
  poly : LP s.mem (F s₀) (layF fblk Q len (fun c => 128 / len + c) c)

theorem bstep {s₀ : State} (hp : Pre s₀) {m₁ : Mem} (hm : Setup s₀ m₁) {Q : WPoly} {len nb c : Nat}
    (hl2 : 2 ≤ len) (ho : 4 * len < 2048) (hnb : len * nb = 128) (hc : c < nb) {s : State}
    (h : BInv s₀ m₁ Q len nb c s) :
    WP isa (nttBlockCode (4 * len)) s fun s' =>
      BInv s₀ m₁ Q len nb (c + 1) s' ∧ (s'.gpr .a2 != s'.gpr .a0) = decide (c + 1 ≠ nb) := by
  have hl : 0 < len := by omega_arith
  have hdiv : 128 / len = nb := by rw [← hnb, Nat.mul_div_cancel_left _ hl]
  have hlc : len * (c + 1) ≤ len * nb := Nat.mul_le_mul_left _ hc
  rw [Nat.mul_add, Nat.mul_one] at hlc
  have e2 : 2 * len * c = 2 * (len * c) := Nat.mul_assoc _ _ _
  have hk : nb + c < 128 := by
    have : 2 * nb ≤ len * nb := Nat.mul_le_mul_right nb hl2
    omega_arith
  have cS : (polyRegion (S s₀)).Contains (S s₀ + BitVec.ofNat 64 (4 * (nb + c))) 4 :=
    Offset.contains_base _ (by omega_arith) (by omega_arith)
  have vz : (s.mem.readW (S s₀ + BitVec.ofNat 64 (4 * (nb + c))) 32).setWidth 64 =
      BitVec.ofNat 64 (zeta (128 / len + c)).val := by
    rw [h.env.frame.readW cS (fun r hr => by rw [List.mem_singleton] at hr; subst hr; exact hp.disj.symm)
      (by decide), hm.tab _ hk, zetaTable_eq, zetas_getD hk, hdiv,
      setWidth64_ofNat (by have := val_lt (zeta (nb + c)); omega_arith)]
  refine WP.seq (WP.mono (bpre_ok ho h.a1 h.a2 (h.env.inRS hp cS) (align4_add (by have := hp.alS; omega_using [this]) _))
    fun s₁ ⟨r7, r4, r6, r5, r3, r8, r9, r12, kp, m, rd, wr, sp⟩ => WP.seq ?_)
  have h₁ : FInv s₀ m₁ (layF fblk Q len (fun c => 128 / len + c) c) len
      (128 / len + c) (2 * len * c) 0 s₁ := by
    refine ⟨⟨r3.trans h.env.a0, r8.trans h.env.a5, r9.trans h.env.a6, r12.trans h.env.t5,
      fun r hr => (kp r hr).trans (h.env.kept r hr), rd.trans h.env.rd,
      wr.trans h.env.wr, sp.trans h.env.sp, m ▸ h.env.frame⟩, ?_, ?_, ?_, ?_, m ▸ h.poly⟩
    · rw [r4, hdiv]
      exact (ptr_add _ _ 4).trans (by rw [show 4 * (nb + c) + 4 = 4 * (nb + c + 1) by omega_arith])
    · rw [r5, Nat.add_zero]
    · rw [r6, ptr_add, show 4 * (2 * len * c) + 4 * len = 4 * (2 * len * c + len) by omega_arith]
    · rw [r7, vz]
  refine wp_loop_ne (FInv s₀ m₁ (layF fblk Q len (fun c => 128 / len + c) c) len
    (128 / len + c) (2 * len * c)) hl (fun t ht s h => fstep hp ho (by omega_arith) ht h) (fun s₂ h₂ => ?_) h₁
  refine WP.mono (bpost_ok ho h₂.a2) fun s' ⟨r5, r3, r4, r8, r9, r12, kp, m, rd, wr, sp⟩ =>
    ⟨⟨⟨r3.trans h₂.env.a0, r8.trans h₂.env.a5, r9.trans h₂.env.a6, r12.trans h₂.env.t5,
      fun r hr => (kp r hr).trans (h₂.env.kept r hr), rd.trans h₂.env.rd,
      wr.trans h₂.env.wr, sp.trans h₂.env.sp, m ▸ h₂.env.frame⟩, ?_, ?_, ?_⟩, ?_⟩
  · rw [r4, h₂.a1, hdiv, Nat.add_assoc]
  · rw [r5, ptr_add]; congr 2; rw [Nat.mul_succ]; omega_arith
  · rw [m, layF, foldl_range_succ, ← layF]
    exact h₂.poly
  · rw [r5, r3, h₂.env.a0, ptr_add, show (1024 : Nat) = 4 * 256 from rfl,
      ptr_bne _ (by omega_arith) (by omega_arith)]
    refine decide_eq_decide.mpr ⟨fun e e' => e ?_, fun e e' => e ?_⟩
    · subst e'; rw [Nat.mul_add, Nat.mul_one] at *; omega_arith
    · have : len * (c + 1) = len * nb := by rw [Nat.mul_add, Nat.mul_one]; omega_arith
      exact Nat.eq_of_mul_eq_mul_left hl this

/-! ## Layers -/

/-- What the layers' loops count: layer `ℓ` has `len = 128 >>> ℓ` and `2^ℓ`
blocks. -/
theorem layer_facts : ∀ ℓ < 6, 2 ≤ 128 >>> ℓ ∧ (128 >>> ℓ) * 2 ^ ℓ = 128 ∧ 0 < 2 ^ ℓ ∧
    2 ^ ℓ + 2 ^ ℓ = 2 ^ (ℓ + 1) ∧ 128 / (128 >>> ℓ) = 2 ^ ℓ ∧ 4 * (128 >>> ℓ) < 2048 := by
  decide

/-- The code of layer `ℓ` but the last is the `ℓ`-th of `nttOffs`. -/
theorem offs_facts : ∀ ℓ < 6, nttOffs.drop ℓ = 4 * (128 >>> ℓ) :: nttOffs.drop (ℓ + 1) := by
  decide

section
variable {s : State} {x3 : BitVec 64}

theorem lpre_ok (h3 : s.gpr .a0 = x3) :
    WP isa (.block [.addi .a2 .a0 (-1024)]) s fun s' =>
      s'.gpr .a2 = x3 - 1024 ∧ s'.gpr .a0 = x3 ∧ s'.gpr .a1 = s.gpr .a1 ∧ s'.gpr .a5 = s.gpr .a5 ∧
        s'.gpr .a6 = s.gpr .a6 ∧ s'.gpr .t5 = s.gpr .t5 ∧ (∀ r ∈ kept, s'.gpr r = s.gpr r) ∧
        s'.mem = s.mem ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧ s'.sp = s.sp := by
  crun [kept, h3, List.forall_mem_cons, List.not_mem_nil, false_imp_iff]

end

/-- The first `ℓ` layers of the butterflies on words. -/
def nttLB (ℓ : Nat) (W : WPoly) : WPoly := (nttLens.take ℓ).foldl layerB W

theorem nttLB_succ (W : WPoly) {ℓ : Nat} (hℓ : ℓ < 7) : nttLB (ℓ + 1) W = layerB (nttLB ℓ W) (128 >>> ℓ) := by
  have e : nttLens[ℓ]'(by simp [nttLens]; omega_arith) = 128 >>> ℓ := by
    revert ℓ; decide
  unfold nttLB
  rw [List.take_add_one, List.foldl_append, List.getElem?_eq_getElem (by simp [nttLens]; omega_arith), e]
  rfl

theorem len_mem : ∀ ℓ < 7, 128 >>> ℓ ∈ [2, 4, 8, 16, 32, 64, 128] := by decide

/-- After `ℓ` layers, words less than `(2ℓ + 1) q` congruent to the
specification's. -/
theorem nttLB_rel (f : Poly) : ∀ ℓ ≤ 7, Rel (2 * ℓ + 1) (nttLB ℓ (lift f)) (nttL ℓ f)
  | 0, _ => Lazy.lift_rel f
  | ℓ + 1, h => by
    rw [nttLB_succ _ (by omega_arith), nttL_succ _ (by omega_arith)]
    exact layerB_rel (by omega_arith) (nttLB_rel f ℓ (by omega_arith)) (len_mem ℓ (by omega_arith))

/-- After `ℓ` layers. -/
structure LInv (s₀ : State) (m₁ : Mem) (ℓ : Nat) (s : State) : Prop where
  env : Env 6658 s₀ m₁ s
  a1 : s.gpr .a1 = S s₀ + BitVec.ofNat 64 (4 * 2 ^ ℓ)
  poly : LP s.mem (F s₀) (nttLB ℓ (lift (P s₀)))

theorem lstep {s₀ : State} (hp : Pre s₀) {m₁ : Mem} (hm : Setup s₀ m₁) {ℓ : Nat} (hℓ : ℓ < 6) {s : State}
    (h : LInv s₀ m₁ ℓ s) :
    WP isa (nttLayerCode (4 * (128 >>> ℓ))) s (LInv s₀ m₁ (ℓ + 1)) := by
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := layer_facts ℓ hℓ
  refine WP.seq (WP.mono (lpre_ok h.env.a0)
    fun s₁ ⟨r5, r3, r4, r8, r9, r12, kp, m, rd, wr, sp⟩ => ?_)
  have h₁ : BInv s₀ m₁ (nttLB ℓ (lift (P s₀))) (128 >>> ℓ) (2 ^ ℓ) 0 s₁ := by
    refine ⟨⟨r3, r8.trans h.env.a5, r9.trans h.env.a6, r12.trans h.env.t5, fun r hr => (kp r hr).trans (h.env.kept r hr),
      rd.trans h.env.rd, wr.trans h.env.wr, sp.trans h.env.sp, m ▸ h.env.frame⟩,
      by rw [r4, h.a1, Nat.add_zero], ?_, ?_⟩
    · rw [r5, show (1024 : BitVec 64) = BitVec.ofNat 64 1024 from rfl, BitVec.add_sub_cancel]; simp
    · rw [m]; exact h.poly
  refine wp_loop_ne (BInv s₀ m₁ (nttLB ℓ (lift (P s₀))) (128 >>> ℓ) (2 ^ ℓ)) f3
    (fun c hc s h => bstep hp hm f1 f6 f2 hc h) (fun s₂ h₂ => ⟨h₂.env, ?_, ?_⟩) h₁
  · rw [h₂.a1, f4]
  · rw [nttLB_succ _ (by omega_arith), layerB]
    exact (congrArg (fun b => LP s₂.mem (F s₀) (layF fblk (nttLB ℓ (lift (P s₀)))
      (128 >>> ℓ) (fun c => 128 / (128 >>> ℓ) + c) b)) f5).mpr h₂.poly

/-- The layers from `ℓ` on, but the last. -/
theorem layers_ok {s₀ : State} (hp : Pre s₀) {m₁ : Mem} (hm : Setup s₀ m₁) :
    ∀ j ℓ, ℓ + j = 6 → ∀ s, LInv s₀ m₁ ℓ s → WP isa (layers nttLayerCode (nttOffs.drop ℓ)) s (LInv s₀ m₁ 6)
  | 0, ℓ, h, s, hs => by
    obtain rfl : ℓ = 6 := by omega_using [h]
    exact WP.block_nil hs
  | j + 1, ℓ, h, s, hs => by
    have hℓ : ℓ < 6 := by omega_using [h]
    rw [offs_facts ℓ hℓ]
    exact WP.seq (WP.mono (lstep hp hm hℓ hs) fun s' h' =>
      layers_ok hp hm j (ℓ + 1) (by omega_using [h]) s' h')

/-! ## Setup and the end -/

theorem sub_low (p : Addr) {k L : Nat} (h : k ≤ L) : Region.Sub ⟨p, k⟩ ⟨p, L⟩ := fun a ha => by
  simp only [Region.Contains] at ha ⊢; omega_arith

/-- The table stored in `scratch`. -/
theorem setup_base {s₀ : State} (hp : Pre s₀) :
    WP isa (.block (table zetaTable .a1)) s₀ fun s =>
      Setup s₀ s.mem ∧ (∀ r, r ≠ .t0 → r ≠ .t2 → s.gpr r = s₀.gpr r) ∧ s.rd = s₀.rd ∧ s.wr = s₀.wr ∧
        s.sp = s₀.sp := by
  have fS := hp.fitS
  have wS : ∀ {o k : Nat}, o + k ≤ 1024 → InRegions s₀.wr (S s₀ + BitVec.ofNat 64 o) k := fun h => by
    rw [hp.wr]; exact ⟨_, by simp, Offset.contains_base _ h (by omega_arith)⟩
  have a8 : (s₀.gpr .a1).toNat % 8 = 0 := hp.alS
  refine WP.mono (table_ok zetaTable (by decide) (b := .a1) (by decide) (by decide) rfl
    (by omega_using [a8]) fun k hk => wS (by omega_arith)) fun s₂ h₂ => ?_
  have fr : Frame [polyRegion (S s₀)] s₀.mem s₂.mem := by
    refine h₂.frame.sub fun r hr => ⟨_, List.mem_singleton_self _, ?_⟩
    rw [List.mem_singleton] at hr; subst hr
    exact sub_low _ (by omega_arith)
  exact ⟨⟨fun j hj => h₂.tab j hj, polyIs_frame fr (fun r hr => by
      rw [List.mem_singleton] at hr; subst hr; exact hp.disj) ⟨hp.red, rfl⟩⟩,
    h₂.gpr, h₂.rd, h₂.wr, h₂.sp⟩

theorem tail_ok {s : State} :
    WP isa (.block (constsM ++ ([.add .t5 .a6 .a6, .addi .a0 .a0 1024, .addi .a1 .a1 4] : List Instr))) s
      fun s' => s'.gpr .a0 = s.gpr .a0 + BitVec.ofNat 64 1024 ∧ s'.gpr .a1 = s.gpr .a1 + 4 ∧
        s'.gpr .a5 = 5541226816974932 ∧ s'.gpr .a6 = 3329 ∧ s'.gpr .t5 = 6658 ∧
        (∀ r ∈ kept, s'.gpr r = s.gpr r) ∧ s'.mem = s.mem ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧ s'.sp = s.sp := by
  simp only [constsM, loadM, liq, Nat.reduceLT, ite_false, List.cons_append, List.nil_append,
    Int.reduceSub, Int.reduceNeg, Int.cast_ofNat_Int]
  crun [kept, List.forall_mem_cons, List.not_mem_nil, false_imp_iff]
  all_goals decide

theorem setup_ok {s₀ : State} (hp : Pre s₀) :
    WP isa (.block (table zetaTable .a1 ++ constsM ++
      ([.add .t5 .a6 .a6, .addi .a0 .a0 1024, .addi .a1 .a1 4] : List Instr))) s₀
      fun s => Setup s₀ s.mem ∧ LInv s₀ s.mem 0 s := by
  rw [List.append_assoc, WP.block_append_iff]
  refine WP.mono (setup_base hp) fun s₂ ⟨hm, e, rd, wr, sp⟩ => ?_
  refine WP.mono tail_ok fun s ⟨r3, r4, r8, r9, r12, kp, m, rd', wr', sp'⟩ => ?_
  rw [m]
  refine ⟨hm, ⟨⟨by rw [r3, e .a0 (by decide) (by decide)], r8, r9, r12, fun r hr => ?_, rd'.trans rd,
    wr'.trans wr, sp'.trans sp, by rw [m]; exact Frame.refl _ _⟩,
    by rw [r4, e .a1 (by decide) (by decide)]; rfl, m ▸ lp_lift hm.poly⟩⟩
  rw [kp r hr, e r (by revert r hr; decide) (by revert r hr; decide)]

/-! ## Steps through a reduction -/

open VG.RISCV64.Steps (Upd)

section
variable {s : State} {is : List Instr} {Q : State → Prop}

private theorem wp_mulK {d n m : Reg} (k : ∀ s', Upd s s' d (s.gpr n * s.gpr m) → WP isa (.block is) s' Q) :
    WP isa (.block (.mul d n m :: is)) s Q :=
  Steps.WP.cons exec_mul (k _ (Steps.Upd.write _ _ _))

private theorem wp_andK {d n m : Reg} (k : ∀ s', Upd s s' d (s.gpr n &&& s.gpr m) → WP isa (.block is) s' Q) :
    WP isa (.block (.logic .and d n m :: is)) s Q :=
  Steps.WP.cons exec_logic (k _ (Steps.Upd.write _ _ _))

private theorem wp_sraK {d n : Reg} {sh : Nat} (h : sh < 64)
    (k : ∀ s', Upd s s' d ((s.gpr n).sshiftRight sh) → WP isa (.block is) s' Q) :
    WP isa (.block (.shift .sra .d d n sh :: is)) s Q :=
  Steps.WP.cons (exec_shift_d h) (k _ (Steps.Upd.write _ _ _))

/-- What a piece leaves: `d` set, the registers but `d` and `t` kept, and
the memory and permissions. -/
structure Kept2 (s s' : State) (d t : Reg) (v : BitVec 64) : Prop where
  gpr : s'.gpr d = v
  other : ∀ r, r ≠ d → r ≠ t → s'.gpr r = s.gpr r
  mem : s'.mem = s.mem
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr
  sp : s'.sp = s.sp

/-- `fixup d t a6`, with `q` in `a6`: `fixq` of `d`. -/
theorem fixupK_ok {d t : Reg} (hdt : d ≠ t) (h6t : t ≠ .a6) (h6 : s.gpr .a6 = 3329)
    (k : ∀ s', Kept2 s s' d t (fixq (s.gpr d)) → WP isa (.block is) s' Q) :
    WP isa (.block (fixup d t .a6 ++ is)) s Q := by
  simp only [fixup, List.cons_append, List.nil_append]
  refine wp_sraK (by decide) fun s₁ u₁ => wp_andK fun s₂ u₂ => Steps.wp_add fun s₃ u₃ =>
    k s₃ ⟨?_, fun r h1 h2 => ?_, ?_, ?_, ?_, ?_⟩
  · rw [u₃.gpr, u₂.gpr, u₂.other _ hdt, u₁.gpr, u₁.other _ hdt, u₁.other _ h6t.symm, h6]; rfl
  · rw [u₃.other _ h1, u₂.other _ h2, u₁.other _ h2]
  · rw [u₃.mem, u₂.mem, u₁.mem]
  · rw [u₃.rd, u₂.rd, u₁.rd]
  · rw [u₃.wr, u₂.wr, u₁.wr]
  · rw [u₃.sp, u₂.sp, u₁.sp]

/-- `barrettM d t`: `barM` of `d`. -/
theorem barrettM_ok {d t : Reg} (hdt : d ≠ t) (h6t : t ≠ .a6)
    (h5 : s.gpr .a5 = 5541226816974932) (h6 : s.gpr .a6 = 3329)
    (k : ∀ s', Kept2 s s' d t (barM (s.gpr d)) → WP isa (.block is) s' Q) :
    WP isa (.block (barrettM d t ++ is)) s Q := by
  simp only [barrettM, List.cons_append, List.nil_append]
  refine Steps.WP.cons exec_mulhu (wp_mulK fun s₂ u₂ => Steps.wp_sub fun s₃ u₃ =>
    k s₃ ⟨?_, fun r h1 h2 => ?_, ?_, ?_, ?_, ?_⟩)
  · let s₁ := s.write t (BitVec.ofNat 64 ((s.gpr d).toNat * (s.gpr .a5).toNat / 2 ^ 64))
    have e1t : s₁.gpr t = barQ (s.gpr d) := by
      simp only [s₁, State.write, ite_true, h5, barQ]; rfl
    have e1d : s₁.gpr d = s.gpr d := by simp only [s₁, State.write, hdt, ite_false]
    have e16 : s₁.gpr .a6 = 3329 := by simp only [s₁, State.write, h6t.symm, ite_false, h6]
    rw [u₃.gpr, u₂.other _ hdt, u₂.gpr, e1d, e1t, e16]
    rfl
  · rw [u₃.other _ h1, u₂.other _ h2]
    simp only [State.write, h2, ite_false]
  · rw [u₃.mem, u₂.mem]; rfl
  · rw [u₃.rd, u₂.rd]; rfl
  · rw [u₃.wr, u₂.wr]; rfl
  · rw [u₃.sp, u₂.sp]; rfl

/-- `reduceM d t`: `redM` of `d`. -/
theorem reduceM_ok {d t : Reg} (hdt : d ≠ t) (h6d : d ≠ .a6) (h6t : t ≠ .a6)
    (h5 : s.gpr .a5 = 5541226816974932) (h6 : s.gpr .a6 = 3329)
    (k : ∀ s', Kept2 s s' d t (redM (s.gpr d)) → WP isa (.block is) s' Q) :
    WP isa (.block (reduceM d t ++ is)) s Q := by
  simp only [reduceM, List.append_assoc]
  refine barrettM_ok hdt h6t h5 h6 fun s₁ k₁ => ?_
  simp only [List.cons_append, List.nil_append]
  have e16 : s₁.gpr .a6 = 3329 := by rw [k₁.other _ h6d.symm h6t.symm, h6]
  refine Steps.wp_sub fun s₂ u₂ => fixupK_ok hdt h6t (by rw [u₂.other _ h6d.symm, e16]) fun s₃ k₃ =>
    k s₃ ⟨?_, fun r h1 h2 => ?_, ?_, ?_, ?_, ?_⟩
  · rw [k₃.gpr, u₂.gpr, k₁.gpr, e16]
    rfl
  · rw [k₃.other _ h1 h2, u₂.other _ h1, k₁.other _ h1 h2]
  · rw [k₃.mem, u₂.mem, k₁.mem]
  · rw [k₃.rd, u₂.rd, k₁.rd]
  · rw [k₃.wr, u₂.wr, k₁.wr]
  · rw [k₃.sp, u₂.sp, k₁.sp]

end

/-! ## The last layer -/

/-- What the last layer's butterfly stores: `opB`'s values, reduced modulo `q`. -/
def opBC (x y : Word) (z : Zq) : Word × Word :=
  (toW (redM (w64 x + barM (z64 z * w64 y))), toW (redM (w64 x - barM (z64 z * w64 y) + 6658)))

/-- The last layer's butterflies of a block, on words. -/
abbrev fblkC : WPoly → Nat → Nat → Nat → Nat → WPoly := wBlockN opBC

/-- `opBC` is `opB` reduced: for `x < 13 q`, its values are `opB`'s modulo `q`. -/
theorem opBC_values (x y : Word) (z : Zq) (hx : x.val < 13 * q) :
    (opBC x y z).1.val = (opB x y z).1.val % q ∧ (opBC x y z).2.val = (opB x y z).2.val % q := by
  have hx' := Lazy.w64_toNat x
  have hx2 : x.val < 13 * 3329 := hx
  have ht2 : (barM (z64 z * w64 y)).toNat < 2 * 3329 := Lazy.barM_lt _
  have e1 : (w64 x + barM (z64 z * w64 y)).toNat < 4294967296 := by
    rw [BitVec.toNat_add, hx']; exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by omega_using [hx2, ht2])
  have e2 : (w64 x - barM (z64 z * w64 y) + 6658).toNat < 4294967296 := by
    have e : (w64 x - barM (z64 z * w64 y) + 6658).toNat = x.val + 6658 - (barM (z64 z * w64 y)).toNat := by
      generalize w64 x = X at hx' ⊢
      generalize barM (z64 z * w64 y) = T at ht2 ⊢
      bv_omega
    rw [e]; omega_using [hx2]
  have lt : ∀ v : Nat, v % q < 4294967296 := fun v =>
    Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide)
  have r1 : (opBC x y z).1.val = (w64 x + barM (z64 z * w64 y)).toNat % q := by
    show (redM _).toNat % 4294967296 = _
    rw [redM_toNat]; exact Nat.mod_eq_of_lt (lt _)
  have r2 : (opBC x y z).2.val = (w64 x - barM (z64 z * w64 y) + 6658).toNat % q := by
    show (redM _).toNat % 4294967296 = _
    rw [redM_toNat]; exact Nat.mod_eq_of_lt (lt _)
  have o1 : (opB x y z).1.val = (w64 x + barM (z64 z * w64 y)).toNat := by
    show _ % 4294967296 = _
    exact Nat.mod_eq_of_lt e1
  have o2 : (opB x y z).2.val = (w64 x - barM (z64 z * w64 y) + 6658).toNat := by
    show _ % 4294967296 = _
    exact Nat.mod_eq_of_lt e2
  rw [r1, r2, o1, o2]
  exact ⟨rfl, rfl⟩

theorem opBC_residue (x y : Word) (z : Zq) (hx : x.val < 13 * q) :
    (opBC x y z).1.val = (residue x + z * residue y).val ∧
    (opBC x y z).2.val = (residue x - z * residue y).val := by
  have hv := opBC_values x y z hx
  have hr := Lazy.opB_residue x y z hx
  rw [← hr.1, ← hr.2, hv.1, hv.2]
  exact ⟨rfl, rfl⟩

/-- After six layers, words less than `13 q` congruent to the
specification's; the last layer reduced: the specification's NTT. -/
theorem last_full {m : Mem} {p : Addr} {W : WPoly} {f : Poly} (hr : Rel 13 W f)
    (h : LP m p (layF fblkC W 2 (fun c => 64 + c) 64)) :
    PolyIs m p (nttLayer f 2) := polyIs_of_toNat fun i hi => by
  have hi' : i < 256 := by rw [n_eq] at hi; exact hi
  rw [h i hi, layF_get (wBlk_ok opBC) W (by decide) _ (by decide) hi',
    nttLayer_get f (by decide) (by decide) hi']
  simp only [ite_eq_left (show i < 2 * 2 * 64 by omega_arith), show 128 / 2 = 64 from rfl]
  by_cases e : i % (2 * 2) < 2
  · simp only [ite_eq_left e]
    have h0 := hr i hi'
    have h1 := hr (i + 2) (by omega_arith)
    rw [(opBC_residue _ _ _ h0.1).1, h0.2, h1.2]
  · simp only [ite_eq_right e]
    have h0 := hr (i - 2) (by omega_arith)
    have h1 := hr i hi'
    rw [(opBC_residue _ _ _ h0.1).2, h0.2, h1.2]

section
variable {s : State} {x z x4 : BitVec 64} {d : Nat}

/-- The start of a block of the last layer: its zeta. -/
theorem zpre_ok (h4 : s.gpr .a1 = x4) (i4 : InRegions (s.rd ++ s.wr) x4 4) (a4 : x4.toNat % 4 = 0) :
    WP isa (.block [.load .w .a4 .a1 0, .addi .a1 .a1 4]) s
      fun s' => s'.gpr .a4 = (s.mem.readW x4 32).setWidth 64 ∧ s'.gpr .a1 = x4 + 4 ∧
        s'.gpr .a2 = s.gpr .a2 ∧ s'.gpr .a0 = s.gpr .a0 ∧ s'.gpr .a5 = s.gpr .a5 ∧ s'.gpr .a6 = s.gpr .a6 ∧
        s'.gpr .t5 = s.gpr .t5 ∧ (∀ r ∈ kept, s'.gpr r = s.gpr r) ∧ s'.mem = s.mem ∧ s'.rd = s.rd ∧
        s'.wr = s.wr ∧ s'.sp = s.sp := by
  refine Steps.wp_lwu (a := x4) (by decide) (by rw [h4]; simp) a4 i4 fun s₁ u₁ =>
    Steps.wp_addi (by decide) fun s₂ u₂ => WP.block_nil ?_
  have g : ∀ r, r ≠ .a4 → r ≠ .a1 → s₂.gpr r = s.gpr r := fun r h1 h2 => by
    rw [u₂.other r h2, u₁.other r h1]
  refine ⟨by rw [u₂.other _ (by decide), u₁.gpr],
    by rw [u₂.gpr, u₁.other _ (by decide), h4]; rfl,
    g _ (by decide) (by decide), g _ (by decide) (by decide), g _ (by decide) (by decide),
    g _ (by decide) (by decide), g _ (by decide) (by decide),
    fun r hr => g r (by revert r; decide) (by revert r; decide),
    by rw [u₂.mem, u₁.mem], by rw [u₂.rd, u₁.rd], by rw [u₂.wr, u₁.wr], by rw [u₂.sp, u₁.sp]⟩

/-- A butterfly of the last layer, on `[a2 + d]` and `[a2 + d + 8]`. -/
theorem lastB_ok (hd : d + 8 < 2048) (h5 : s.gpr .a2 = x) (h7 : s.gpr .a4 = z)
    (h8 : s.gpr .a5 = 5541226816974932) (h9 : s.gpr .a6 = 3329) (h12 : s.gpr .t5 = 6658)
    (ia : InRegions (s.rd ++ s.wr) (x + BitVec.ofNat 64 d) 4)
    (ib : InRegions (s.rd ++ s.wr) (x + BitVec.ofNat 64 (d + 8)) 4)
    (oa : InRegions s.wr (x + BitVec.ofNat 64 d) 4) (ob : InRegions s.wr (x + BitVec.ofNat 64 (d + 8)) 4)
    (ax : (x + BitVec.ofNat 64 d).toNat % 4 = 0) (ay : (x + BitVec.ofNat 64 (d + 8)).toNat % 4 = 0) :
    WP isa (.block (lastBfly d)) s fun s' =>
      s'.gpr .a2 = x ∧ s'.gpr .a0 = s.gpr .a0 ∧ s'.gpr .a1 = s.gpr .a1 ∧ s'.gpr .a4 = z ∧
      s'.gpr .a5 = 5541226816974932 ∧ s'.gpr .a6 = 3329 ∧ s'.gpr .t5 = 6658 ∧
      (∀ r ∈ kept, s'.gpr r = s.gpr r) ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧ s'.sp = s.sp ∧
      s'.mem = (s.mem.writeW (x + BitVec.ofNat 64 (d + 8))
            ((redM ((s.mem.readW (x + BitVec.ofNat 64 d) 32).setWidth 64 -
              barM (z * (s.mem.readW (x + BitVec.ofNat 64 (d + 8)) 32).setWidth 64) + 6658)).setWidth 32)).writeW
          (x + BitVec.ofNat 64 d)
          ((redM ((s.mem.readW (x + BitVec.ofNat 64 d) 32).setWidth 64 +
            barM (z * (s.mem.readW (x + BitVec.ofNat 64 (d + 8)) 32).setWidth 64))).setWidth 32) := by
  have hd' : d < 2048 := by omega_arith
  rw [show lastBfly d = ([.load .w .t2 .a2 d, .load .w .t0 .a2 (d + 8), .mul .t0 .a4 .t0] : List Instr) ++
      (barrettM .t0 .t3 ++ (([.sub .t3 .t2 .t0, .add .t3 .t3 .t5] : List Instr) ++
      (reduceM .t3 .t4 ++ (([.store .w .t3 .a2 (d + 8), .add .t2 .t2 .t0] : List Instr) ++ (reduceM .t2 .t4 ++
      ([.store .w .t2 .a2 d] : List Instr)))))) by
    simp only [lastBfly, List.append_assoc, List.cons_append, List.nil_append]]
  refine WP.block_append ?_
  crun [hd, hd', h5, h7, ia, ib, ax, ay]
  refine barrettM_ok (by decide) (by decide) (by simp [h8]) (by simp [h9]) fun s₁ k₁ => ?_
  have g₁ := k₁.other
  refine WP.block_append ?_
  crun [k₁.gpr, g₁, h12]
  refine reduceM_ok (by decide) (by decide) (by decide) (by simp [g₁, h8]) (by simp [g₁, h9]) fun s₂ k₂ => ?_
  have g₂ := k₂.other
  refine WP.block_append ?_
  crun [hd, hd', k₂.gpr, g₂, k₂.mem, k₂.rd, k₂.wr, k₁.mem, k₁.rd, k₁.wr, k₁.gpr, g₁, h5, ob, ay]
  refine reduceM_ok (by decide) (by decide) (by decide) (by simp [g₂, g₁, h8]) (by simp [g₂, g₁, h9])
    fun s₃ k₃ => ?_
  have g₃ := k₃.other
  crun [hd, hd', kept, k₃.gpr, g₃, k₃.mem, k₃.rd, k₃.wr, k₃.sp, k₂.gpr, g₂, k₂.mem, k₂.rd, k₂.wr, k₂.sp,
    k₁.gpr, g₁, k₁.mem, k₁.rd, k₁.wr, k₁.sp, h5, h7, h8, h9, h12, oa, ob, ax, ay,
    List.forall_mem_cons, List.not_mem_nil, false_imp_iff, List.cons_append, List.nil_append]
  all_goals simp [Mem.writeW, Mem.readW, Mem.read]

end

/-- A butterfly of the last layer's block `c`, on `4c + e` and `4c + e + 2`. -/
theorem lhalf {s₀ : State} (hp : Pre s₀) {m₁ : Mem} {W : WPoly} {c e k : Nat} (hc : c < 64) (he : e < 2)
    {s : State} (henv : Env 6658 s₀ m₁ s) (h2 : s.gpr .a2 = F s₀ + BitVec.ofNat 64 (4 * (4 * c)))
    (h4 : s.gpr .a4 = BitVec.ofNat 64 (zeta k).val) (hW : LP s.mem (F s₀) W) :
    WP isa (.block (lastBfly (4 * e))) s fun s' => Env 6658 s₀ m₁ s' ∧ s'.gpr .a2 = s.gpr .a2 ∧
      s'.gpr .a1 = s.gpr .a1 ∧ s'.gpr .a4 = s.gpr .a4 ∧
      LP s'.mem (F s₀) (wbfly opBC W (4 * c + e) 2 (zeta k)) := by
  have ea : F s₀ + BitVec.ofNat 64 (4 * (4 * c)) + BitVec.ofNat 64 (4 * e) = coeffAddr (F s₀) (4 * c + e) := by
    rw [ptr_add, show 4 * (4 * c) + 4 * e = 4 * (4 * c + e) by omega_arith]
  have eb : F s₀ + BitVec.ofNat 64 (4 * (4 * c)) + BitVec.ofNat 64 (4 * e + 8) =
      coeffAddr (F s₀) (4 * c + e + 2) := by
    rw [ptr_add, show 4 * (4 * c) + (4 * e + 8) = 4 * (4 * c + e + 2) by omega_arith]
  have ca := coeff_contains (F s₀) (i := 4 * c + e) (by rw [n_eq]; omega_arith)
  have cb := coeff_contains (F s₀) (i := 4 * c + e + 2) (by rw [n_eq]; omega_arith)
  have va := hW (4 * c + e) (by rw [n_eq]; omega_arith)
  have vb := hW (4 * c + e + 2) (by rw [n_eq]; omega_arith)
  refine WP.mono (lastB_ok (d := 4 * e) (by omega_arith) h2 h4 henv.a5 henv.a6 henv.t5
    (by rw [ea]; exact henv.inR hp ca) (by rw [eb]; exact henv.inR hp cb)
    (by rw [ea]; exact henv.inW hp ca) (by rw [eb]; exact henv.inW hp cb)
    (by rw [ea]; exact align4_add hp.alF _) (by rw [eb]; exact align4_add hp.alF _))
    fun s' ⟨r5, r3, r4, r7, r8, r9, r12, kp, rd, wr, sp, m⟩ =>
      ⟨⟨r3.trans henv.a0, r8, r9, r12, fun r hr => (kp r hr).trans (henv.kept r hr), rd.trans henv.rd,
        wr.trans henv.wr, sp.trans henv.sp, ?_⟩, r5.trans h2.symm, r4, r7.trans h4.symm, ?_⟩
  · rw [m, eb, ea]
    exact (henv.frame.writeW (List.mem_singleton_self _) _ cb).writeW (List.mem_singleton_self _) _ ca
  · rw [m, eb, ea, ← coeffAt_eq, ← coeffAt_eq, w64_load va, w64_load vb]
    exact lp_bfly hW (by rw [n_eq]; omega_arith) _ (toW_store _) (toW_store _)

theorem layF_zero (blk : WPoly → Nat → Nat → Nat → Nat → WPoly) (Q : WPoly) (len : Nat) (zi : Nat → Nat) :
    layF blk Q len zi 0 = Q := rfl

/-- After `c` blocks of the last layer, from `Q`. -/
structure LastInv (s₀ : State) (m₁ : Mem) (Q : WPoly) (c : Nat) (s : State) : Prop where
  env : Env 6658 s₀ m₁ s
  a1 : s.gpr .a1 = S s₀ + BitVec.ofNat 64 (4 * (64 + c))
  a2 : s.gpr .a2 = F s₀ + BitVec.ofNat 64 (4 * (4 * c))
  poly : LP s.mem (F s₀) (layF fblkC Q 2 (fun c => 64 + c) c)

theorem laststep {s₀ : State} (hp : Pre s₀) {m₁ : Mem} (hm : Setup s₀ m₁) {Q : WPoly} {c : Nat}
    (hc : c < 64) {s : State} (h : LastInv s₀ m₁ Q c s) :
    WP isa (.block lastBody) s fun s' =>
      LastInv s₀ m₁ Q (c + 1) s' ∧ (s'.gpr .a2 != s'.gpr .a0) = decide (c + 1 ≠ 64) := by
  have cS : (polyRegion (S s₀)).Contains (S s₀ + BitVec.ofNat 64 (4 * (64 + c))) 4 :=
    Offset.contains_base _ (by omega_arith) (by omega_arith)
  have vz : (s.mem.readW (S s₀ + BitVec.ofNat 64 (4 * (64 + c))) 32).setWidth 64 =
      BitVec.ofNat 64 (zeta (64 + c)).val := by
    rw [h.env.frame.readW cS (fun r hr => by rw [List.mem_singleton] at hr; subst hr; exact hp.disj.symm)
      (by decide), hm.tab _ (by omega_arith), zetaTable_eq, zetas_getD (by omega_arith),
      setWidth64_ofNat (by have := val_lt (zeta (64 + c)); omega_arith)]
  have hL : layF fblkC Q 2 (fun c => 64 + c) (c + 1) =
      wbfly opBC (wbfly opBC (layF fblkC Q 2 (fun c => 64 + c) c) (4 * c + 0) 2 (zeta (64 + c)))
        (4 * c + 1) 2 (zeta (64 + c)) := by
    rw [layF, foldl_range_succ, ← layF, show 2 * 2 * c = 4 * c by omega_arith]
    rfl
  simp only [lastBody, List.append_assoc]
  refine WP.block_append (WP.mono (zpre_ok h.a1 (h.env.inRS hp cS)
    (align4_add (by have := hp.alS; omega_using [this]) _))
    fun s₁ ⟨r4, r1, r2, r3, r8, r9, r12, kp, m, rd, wr, sp⟩ => ?_)
  have e₁ : Env 6658 s₀ m₁ s₁ := ⟨r3.trans h.env.a0, r8.trans h.env.a5, r9.trans h.env.a6,
    r12.trans h.env.t5, fun r hr => (kp r hr).trans (h.env.kept r hr), rd.trans h.env.rd,
    wr.trans h.env.wr, sp.trans h.env.sp, m ▸ h.env.frame⟩
  have z₁ : s₁.gpr .a4 = BitVec.ofNat 64 (zeta (64 + c)).val := by rw [r4, vz]
  refine WP.block_append (WP.mono (lhalf hp (e := 0) hc (by decide) e₁ (r2.trans h.a2) z₁ (m ▸ h.poly))
    fun s₂ ⟨e₂, r2', r1', r4', p₂⟩ => ?_)
  refine WP.block_append (WP.mono (lhalf hp (e := 1) hc (by decide) e₂ (r2'.trans (r2.trans h.a2))
    (r4'.trans z₁) p₂) fun s₃ ⟨e₃, r2'', r1'', r4'', p₃⟩ => ?_)
  refine WP.mono (bpost_ok (o := 16) (by decide) (r2''.trans (r2'.trans (r2.trans h.a2))))
    fun s' ⟨r5, r3', r4', r8', r9', r12', kp', m', rd', wr', sp'⟩ =>
    ⟨⟨⟨r3'.trans e₃.a0, r8'.trans e₃.a5, r9'.trans e₃.a6, r12'.trans e₃.t5,
      fun r hr => (kp' r hr).trans (e₃.kept r hr), rd'.trans e₃.rd, wr'.trans e₃.wr, sp'.trans e₃.sp,
      m' ▸ e₃.frame⟩, ?_, ?_, ?_⟩, ?_⟩
  · rw [r4', r1'', r1', r1, show 4 * (64 + (c + 1)) = 4 * (64 + c) + 4 by omega_arith]
    exact ptr_add _ _ 4
  · rw [r5, ptr_add, show 4 * (4 * c) + 16 = 4 * (4 * (c + 1)) by omega_arith]
  · rw [m', hL]; exact p₃
  · rw [r5, r3', e₃.a0, ptr_add, ptr_bne _ (by omega_arith) (by omega_arith)]
    exact decide_eq_decide.mpr ⟨fun e e' => e (by omega_arith), fun e e' => e (by omega_arith)⟩

theorem correct {s₀ : State} (hp : Pre s₀) :
    WP isa ntt s₀ fun s => (∀ r ∈ preserved, s.gpr r = s₀.gpr r) ∧ s.sp = s₀.sp ∧
      s.gpr .ra = s₀.gpr .ra ∧ PolyIs s.mem (F s₀) (Spec.MlKem.ntt (P s₀)) := by
  refine WP.seq (WP.mono (setup_ok hp) fun s₁ ⟨hm, h₁⟩ => ?_)
  refine WP.seq (WP.mono (layers_ok hp hm 6 0 rfl s₁ h₁) fun s h => ?_)
  refine WP.seq (WP.mono (lpre_ok h.env.a0) fun s₂ ⟨r5, r3, r4, r8, r9, r12, kp, m, rd, wr, sp⟩ => ?_)
  refine wp_loop_ne (LastInv s₀ s₁.mem (nttLB 6 (lift (P s₀)))) (N := 64) (by decide)
    (fun c hc s h => laststep hp hm hc h) (fun s' h' => ⟨fun r hr => h'.env.kept r (preserved_sub r hr), h'.env.sp,
      h'.env.kept .ra (by decide), by
        rw [ntt_eq_nttL, show nttL 7 (P s₀) = nttLayer (nttL 6 (P s₀)) 2 from nttL_succ _ (by decide)]
        exact last_full (nttLB_rel (P s₀) 6 (by decide)) h'.poly⟩) ?_
  refine ⟨⟨r3, r8.trans h.env.a5, r9.trans h.env.a6, r12.trans h.env.t5,
    fun r hr => (kp r hr).trans (h.env.kept r hr), rd.trans h.env.rd,
    wr.trans h.env.wr, sp.trans h.env.sp, m ▸ h.env.frame⟩, ?_, ?_, ?_⟩
  · rw [r4, h.a1]
  · rw [r5, show (1024 : BitVec 64) = BitVec.ofNat 64 1024 from rfl, BitVec.add_sub_cancel]; simp
  · rw [m, layF_zero]; exact h.poly

/-! ## Verified -/

/-- A state satisfying the precondition. -/
def satState : State where
  gpr r := match r with
    | .a0 => 0x1000 | .a1 => 0x2000 | _ => 0
  sp := 0x8000
  mem _ := 0
  rd := []
  wr := [⟨0x1000, 1024⟩, ⟨0x2000, 1024⟩]

end VG.Proof.MlKem.RISCV64.Ntt
