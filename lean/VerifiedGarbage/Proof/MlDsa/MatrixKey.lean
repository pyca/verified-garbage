module

public import VerifiedGarbage.Spec.MlDsa.MatrixKey
public import VerifiedGarbage.Proof.MlDsa.Contract
public import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.MlDsa.Arith.Mem
import VerifiedGarbage.Proof.MlDsa.PreparedKey.Values
import VerifiedGarbage.Proof.MlDsa.Verify.Final
import VerifiedGarbage.Proof.MlDsa.Verify.Bounds
import VerifiedGarbage.Proof.MlDsa.Verify.Mem
public import VerifiedGarbage.Proof.MlDsa.Verify.Spec
public import VerifiedGarbage.Proof.MlDsa.Sign.Setup
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega

/-!
# ML-DSA's matrix keys

Untrusted: everything here is checked by Lean. What the rows of a matrix key
(`Spec.MlDsa.MatrixRows`) are entry by entry (`MRows`): from them, as the
functions that take a key use them (`rows_of`), and to them, as the functions
that prepare one write them (`rows_to`). Whether bytes are a matrix key depends
on them alone (`matrixKey_congr`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.MatrixKey

open VG.Spec.MlDsa
open VG.Spec.Sha3 (bytesAt)

/-- The spec's stored polynomial (`PolyStored`) is `PolyIs`. -/
theorem polyStored_iff {m : Mem} {p : Addr} {f : Poly} : PolyStored m p f ↔ PolyIs m p f := by
  constructor
  · intro h
    apply Arith.polyIs_of_toNat
    intro i hi
    rw [show f[i]! = f[i]'hi from getElem!_pos f i hi]
    exact h i hi
  · intro h i hi
    have := Arith.polyIs_toNat h hi
    rw [show f[i]! = f[i]'hi from getElem!_pos f i hi] at this
    exact this

/-- The seed of `Â[r, s]`. -/
def seedOf (ρ : List Byte) (r s : Nat) : List Byte := ρ ++ integerToBytes s 1 ++ integerToBytes r 1

/-- The rows at `rows` hold `T r`, then `A r 0, …, A r (ℓ - 1)`. -/
def MRows (p : Params) (T : Nat → Poly) (A : Nat → Nat → Poly) (m : Mem) (rows : Addr) : Prop :=
  ∀ r < p.k, PolyIs m (rows + BitVec.ofNat 64 (1024 * ((p.ℓ + 1) * r))) (T r) ∧
    ∀ s < p.ℓ, PolyIs m (rows + BitVec.ofNat 64 (1024 * ((p.ℓ + 1) * r + 1 + s))) (A r s)

theorem mapM_length {α β : Type} {f : α → Option β} : ∀ {l : List α} {l' : List β}, l.mapM f = some l' →
    l'.length = l.length
  | [], l', h => by obtain rfl : l' = [] := (Option.some.inj h).symm; rfl
  | x :: l, l', h => by
    rw [List.mapM_cons] at h
    obtain ⟨y, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ys, hs, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := (Option.some.inj h).symm
    rw [List.length_cons, List.length_cons, mapM_length hs]

/-- Each element of a list that `mapM` over a range gives. -/
theorem mapM_getElem {β : Type} [Inhabited β] {f : Nat → Option β} : ∀ {k : Nat} {l : List β},
    (List.range k).mapM f = some l → ∀ i < k, f i = some l[i]!
  | 0, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | k + 1, l, h, i, hi => by
    rw [List.range_succ, List.mapM_append] at h
    obtain ⟨l₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨l₂, h₂, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := (Option.some.inj h).symm
    have hl : l₁.length = k := by rw [mapM_length h₁, List.length_range]
    rw [List.mapM_cons] at h₂
    obtain ⟨y, hy, h₂⟩ := Option.bind_eq_some_iff.mp h₂
    obtain rfl := (Option.some.inj h₂).symm
    rcases (by omega_using [hi] : i < k ∨ i = k) with hi | rfl
    · rw [mapM_getElem h₁ i hi, List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD,
        List.getElem?_append_left (by omega_using [hl, hi])]
    · rw [hy, List.getElem!_eq_getElem?_getD, List.getElem?_append_right (by omega_using [hl]), hl, Nat.sub_self]
      rfl

/-- The rows of a matrix key, entry by entry. -/
theorem rows_of {p : Params} {ρ : List Byte} {ts : List Poly} {m : Mem} {rows : Addr}
    (h : MatrixRows p ρ ts m rows) :
    ∃ A : Nat → Nat → Poly, (∀ r < p.k, ∀ s < p.ℓ, rejNTTPoly maxBounds.rejNTT (seedOf ρ r s) = some (A r s)) ∧
      MRows p (fun r => ts[r]!) A m rows := by
  obtain ⟨Â, hA, hr⟩ := h
  refine ⟨fun r s => Â[r]![s]!, fun r hr s hs => ?_, fun r hr' => ⟨polyStored_iff.mp (hr r hr').1,
    fun s hs => polyStored_iff.mp ((hr r hr').2 s hs)⟩⟩
  exact mapM_getElem (mapM_getElem hA r hr) s hs

/-- Rows whose entries are those of `Â` are the rows of a matrix key. -/
theorem rows_to {p : Params} {ρ : List Byte} {ts : List Poly} {m : Mem} {rows : Addr} {A : Nat → Nat → Poly}
    (hA : ∀ r < p.k, ∀ s < p.ℓ, rejNTTPoly maxBounds.rejNTT (seedOf ρ r s) = some (A r s))
    (h : MRows p (fun r => ts[r]!) A m rows) : MatrixRows p ρ ts m rows := by
  refine ⟨(List.range p.k).map fun r => (List.range p.ℓ).map (A r),
    Verify.mapM_range fun r hr => Verify.mapM_range fun s hs => hA r hr s hs, fun r hr => ?_⟩
  refine ⟨polyStored_iff.mpr (h r hr).1, fun s hs => polyStored_iff.mpr ?_⟩
  have e : ((List.range p.k).map fun r => (List.range p.ℓ).map (A r))[r]![s]! = A r s := by
    simp [hr, hs]
  rw [e]
  exact (h r hr).2 s hs

/-! ## The polynomials of the keys -/

theorem rho_public (p : Params) (pk : List Byte) : (pkDecode p pk).1 = pk.take 32 := by
  rw [Verify.pkDecode_eq]; rfl

theorem rho_secret (p : Params) (sk : List Byte) : (skDecode p sk).1 = sk.take 32 := rfl

theorem public_poly (p : Params) (pk : List Byte) {r : Nat} (hr : r < p.k) :
    (preparedPublicPolys p pk)[r]! = Verify.t1Hat pk r := PreparedKey.public_poly p pk hr

theorem secret_poly (p : Params) (sk : List Byte) {r : Nat} (hr : r < p.k) :
    (secretT0Polys p sk)[r]! = Sign.t0F p sk r := by
  have e : secretT0Polys p sk = (skDecode p sk).2.2.2.2.2.map fun s => ntt (toRq s) := rfl
  rw [e, Sign.skT0_eq]
  simp [hr]

/-! ## The bytes of a matrix key -/

theorem rows_ge (len : Nat) : len + 8 ≤ matrixKeyRows len := by unfold matrixKeyRows; omega_using []

theorem len_le (p : Params) (len : Nat) : len + 8 ≤ matrixKeyBytes p len := by
  have := rows_ge len
  unfold matrixKeyBytes; omega_using [this]

/-- Polynomial `i` of row `r` ends within the key. -/
theorem poly_le (p : Params) (len : Nat) {r i : Nat} (hr : r < p.k) (hi : i < p.ℓ + 1) :
    matrixKeyRows len + 1024 * ((p.ℓ + 1) * r + i) + 1024 ≤ matrixKeyBytes p len := by
  have h : (p.ℓ + 1) * (r + 1) ≤ (p.ℓ + 1) * p.k := Nat.mul_le_mul_left _ hr
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm (p.ℓ + 1) p.k] at h
  unfold matrixKeyBytes
  rw [show 4 * n = 1024 from rfl]
  omega_using [h, hi]

theorem mrows_congr {p : Params} {len : Nat} {T : Nat → Poly} {A : Nat → Nat → Poly} {m m' : Mem} {key : Addr}
    (hb : ∀ i < matrixKeyBytes p len, m' (key + BitVec.ofNat 64 i) = m (key + BitVec.ofNat 64 i))
    (h : MRows p T A m (key + BitVec.ofNat 64 (matrixKeyRows len))) :
    MRows p T A m' (key + BitVec.ofNat 64 (matrixKeyRows len)) := by
  have poly : ∀ {r i : Nat} {f : Poly}, r < p.k → i < p.ℓ + 1 →
      PolyIs m (key + BitVec.ofNat 64 (matrixKeyRows len) + BitVec.ofNat 64 (1024 * ((p.ℓ + 1) * r + i))) f →
      PolyIs m' (key + BitVec.ofNat 64 (matrixKeyRows len) + BitVec.ofNat 64 (1024 * ((p.ℓ + 1) * r + i))) f :=
    fun {r i f} hr hi h => Verify.polyIs_congr (fun j hj => by
      have := poly_le p len hr hi
      rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.ofNat_add_ofNat, BitVec.ofNat_add_ofNat]
      exact hb _ (by omega_using [this, hj])) h
  exact fun r hr => ⟨poly (i := 0) hr (by omega_using []) (h r hr).1, fun s hs => by
    have := (h r hr).2 s hs
    rw [Nat.add_assoc] at this ⊢
    exact poly hr (by omega_using [hs]) this⟩

theorem flag_congr {p : Params} {len : Nat} {m m' : Mem} {key : Addr}
    (hb : ∀ i < matrixKeyBytes p len, m' (key + BitVec.ofNat 64 i) = m (key + BitVec.ofNat 64 i)) :
    matrixKeyFlag len m' key = matrixKeyFlag len m key := by
  have := len_le p len
  refine Mem.readW_congr fun i hi => ?_
  have hi8 : i < 8 := hi
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  exact hb _ (by omega_using [this, hi8])

/-- Whether bytes are the rows of a matrix key depends on them alone. -/
theorem matrixRows_congr {p : Params} {len : Nat} {ρ : List Byte} {ts : List Poly} {m m' : Mem} {key : Addr}
    (hb : ∀ i < matrixKeyBytes p len, m' (key + BitVec.ofNat 64 i) = m (key + BitVec.ofNat 64 i))
    (h : MatrixRows p ρ ts m (key + BitVec.ofNat 64 (matrixKeyRows len))) :
    MatrixRows p ρ ts m' (key + BitVec.ofNat 64 (matrixKeyRows len)) := by
  obtain ⟨A, hA, hR⟩ := rows_of h
  exact rows_to hA (mrows_congr hb hR)

/-- Whether bytes are a matrix key depends on them alone. -/
theorem matrixKey_congr {p : Params} {len : Nat} {ρ : List Byte} {ts : List Poly} {m m' : Mem} {key : Addr}
    (hb : ∀ i < matrixKeyBytes p len, m' (key + BitVec.ofNat 64 i) = m (key + BitVec.ofNat 64 i))
    (h : MatrixKey p len ρ ts m key) : MatrixKey p len ρ ts m' key := by
  unfold MatrixKey at h ⊢
  rw [flag_congr hb]
  exact h.imp id fun ⟨hf, hr⟩ => ⟨hf, matrixRows_congr hb hr⟩

/-- The bytes that two memories agree on. -/
theorem bytes_ptwise {len : Nat} {m m' : Mem} {key : Addr} (hb : bytesAt m' key len = bytesAt m key len) :
    ∀ i < len, m' (key + BitVec.ofNat 64 i) = m (key + BitVec.ofNat 64 i) := fun i hi => by
  rw [← MlKem.bytesAt_getElem! m' key hi, hb, MlKem.bytesAt_getElem! m key hi]

end VG.Proof.MlDsa.MatrixKey
