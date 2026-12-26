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

theorem bytes_eq (p : Params) (len : Nat) : matrixKeyBytes p len = matrixKeyRows len + 1024 * (p.k * (p.ℓ + 1)) := by
  unfold matrixKeyBytes matrixKeyWords matrixKeyRows
  rw [show 4 * n = 1024 from rfl]
  omega_using []

theorem len_le (p : Params) (len : Nat) : len + 8 ≤ matrixKeyBytes p len := by
  have := rows_ge len
  rw [bytes_eq]; omega_using [this]

/-- Polynomial `i` of row `r` ends within the key. -/
theorem poly_le (p : Params) (len : Nat) {r i : Nat} (hr : r < p.k) (hi : i < p.ℓ + 1) :
    matrixKeyRows len + 1024 * ((p.ℓ + 1) * r + i) + 1024 ≤ matrixKeyBytes p len := by
  have h : (p.ℓ + 1) * (r + 1) ≤ (p.ℓ + 1) * p.k := Nat.mul_le_mul_left _ hr
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm (p.ℓ + 1) p.k] at h
  rw [bytes_eq]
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

/-! ## A memory that holds a matrix key

For the states that show that the contracts' preconditions can hold. -/

/-- `m`, but with the `N` polynomials `F` at `rows`. -/
def storePolys (F : Nat → Poly) (N : Nat) (rows : Addr) (m : Mem) : Mem := fun a =>
  if (a - rows).toNat < 1024 * N then
    (BitVec.ofNat 32 ((F ((a - rows).toNat / 1024))[(a - rows).toNat % 1024 / 4]!).val).extractLsb'
      (8 * ((a - rows).toNat % 4)) 8
  else m a

theorem storePolys_is {F : Nat → Poly} {N : Nat} {rows : Addr} {m : Mem} (hN : 1024 * N ≤ 2 ^ 64) {j : Nat} (hj : j < N) :
    PolyIs (storePolys F N rows m) (rows + BitVec.ofNat 64 (1024 * j)) (F j) := by
  apply Arith.polyIs_of_toNat
  intro i hi
  have hi' : i < 256 := hi
  have hv : ((F j)[i]!).val < 2 ^ 32 := Nat.lt_trans ((F j)[i]!).isLt (by decide)
  have e : coeffAt (storePolys F N rows m) (rows + BitVec.ofNat 64 (1024 * j)) i =
      (m.writeW (rows + BitVec.ofNat 64 (1024 * j) + BitVec.ofNat 64 (4 * i)) (BitVec.ofNat 32 ((F j)[i]!).val)).readW
        (rows + BitVec.ofNat 64 (1024 * j) + BitVec.ofNat 64 (4 * i)) 32 := by
    refine Mem.readW_congr fun b hb => ?_
    have hb4 : b < 4 := hb
    have e1 : (rows + BitVec.ofNat 64 (1024 * j) + BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 b - rows).toNat =
        1024 * j + 4 * i + b := by
      rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.ofNat_add_ofNat, BitVec.ofNat_add_ofNat, BitVec.add_comm,
        BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [hN, hj, hi', hb4])]
      omega_using []
    have e2 : (rows + BitVec.ofNat 64 (1024 * j) + BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 b -
        (rows + BitVec.ofNat 64 (1024 * j) + BitVec.ofNat 64 (4 * i))).toNat = b := by
      rw [BitVec.add_comm (rows + _ + _), BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [hb4])]
    unfold storePolys Mem.writeW Mem.write
    rw [e1, e2, ite_eq_left (by omega_using [hj, hi', hb4]), ite_eq_left hb,
      show (1024 * j + 4 * i + b) / 1024 = j by omega_using [hi', hb4],
      show (1024 * j + 4 * i + b) % 1024 / 4 = i by omega_using [hi', hb4],
      show (1024 * j + 4 * i + b) % 4 = b by omega_using [hb4]]
    exact congrArg (fun v : BitVec 32 => v.extractLsb' (8 * b) 8) (BitVec.setWidth_eq _).symm
  rw [e, Mem.readW_writeW_self32, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv]

theorem sub_split (a b c : Addr) : a - b = a - (b + c) + c := by
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.add_assoc, BitVec.add_left_neg, BitVec.add_zero]

/-- Whatever memory is elsewhere, it can hold a matrix key of any encoded key. -/
theorem exists_matrixKey (p : Params) (len : Nat) (ρ : List Byte) (ts : List Poly) (m₀ : Mem) (key : Addr)
    (hs : matrixKeyBytes p len < 2 ^ 64) :
    ∃ m : Mem, MatrixKey p len ρ ts m key ∧
      ∀ a, ((a - key).toNat < len ∨ matrixKeyBytes p len ≤ (a - key).toNat) → m a = m₀ a := by
  have hr := rows_ge len
  have hb : matrixKeyBytes p len = matrixKeyRows len + 1024 * (p.k * (p.ℓ + 1)) := bytes_eq p len
  have out : ∀ {w : Nat} (m : Mem) (v : BitVec w) (a : Addr), w = 64 →
      ((a - key).toNat < len ∨ len + 8 ≤ (a - key).toNat) → m.writeW (key + BitVec.ofNat 64 len) v a = m a := by
    intro w m v a hw h
    subst hw
    unfold Mem.writeW Mem.write
    refine ite_eq_right fun h' => ?_
    have h8 : (a - (key + BitVec.ofNat 64 len)).toNat < 8 := h'
    have e : a - key = a - (key + BitVec.ofNat 64 len) + BitVec.ofNat 64 len := by
      exact sub_split ..
    rw [e, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := len) (by omega_using [hs, hb, hr]),
      Nat.mod_eq_of_lt (by omega_using [hs, hb, hr, h8])] at h
    omega_using [h, h8]
  cases hA : expandA p minBounds ρ with
  | none =>
    exact ⟨m₀.writeW (key + BitVec.ofNat 64 len) (0 : BitVec 64), .inl ⟨Mem.readW_writeW_self64 _ _ _, hA⟩,
      fun a ha => out _ _ _ rfl (ha.imp id fun h => by omega_using [h, hb, hr])⟩
  | some B =>
    have hB := Verify.expandA_mono (b' := maxBounds) (by decide) hA
    let A : Nat → Nat → Poly := fun r s => B[r]![s]!
    have hA' : ∀ r < p.k, ∀ s < p.ℓ, rejNTTPoly maxBounds.rejNTT (seedOf ρ r s) = some (A r s) :=
      fun r hr s hs => mapM_getElem (mapM_getElem hB r hr) s hs
    let F : Nat → Poly := fun j => if j % (p.ℓ + 1) = 0 then ts[j / (p.ℓ + 1)]! else A (j / (p.ℓ + 1)) (j % (p.ℓ + 1) - 1)
    have hF : ∀ r c, c < p.ℓ + 1 → F ((p.ℓ + 1) * r + c) = if c = 0 then ts[r]! else A r (c - 1) := fun r c hc => by
      have e1 : ((p.ℓ + 1) * r + c) / (p.ℓ + 1) = r := by
        rw [Nat.mul_add_div (Nat.succ_pos _), Nat.div_eq_of_lt hc, Nat.add_zero]
      have e2 : ((p.ℓ + 1) * r + c) % (p.ℓ + 1) = c := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hc]
      simp only [F, e1, e2]
    let m₁ := storePolys F (p.k * (p.ℓ + 1)) (key + BitVec.ofNat 64 (matrixKeyRows len))
      (m₀.writeW (key + BitVec.ofNat 64 len) (1 : BitVec 64))
    have hlt : ∀ a : Addr, (a - key).toNat < matrixKeyRows len ∨ matrixKeyBytes p len ≤ (a - key).toNat →
        m₁ a = m₀.writeW (key + BitVec.ofNat 64 len) (1 : BitVec 64) a := fun a ha => by
      refine ite_eq_right fun h' => ?_
      have e : a - key = a - (key + BitVec.ofNat 64 (matrixKeyRows len)) + BitVec.ofNat 64 (matrixKeyRows len) := by
        exact sub_split ..
      rw [e, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := matrixKeyRows len) (by omega_using [hs, hb]),
        Nat.mod_eq_of_lt (by omega_using [hs, hb, h'])] at ha
      omega_using [ha, h', hb]
    have hf : matrixKeyFlag len m₁ key = 1 := by
      refine (Mem.readW_congr fun i hi => hlt _ (.inl ?_)).trans (Mem.readW_writeW_self64 _ _ _)
      have hi8 : i < 8 := hi
      rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega_using [hs, hb, hr, hi8])]
      omega_using [hr, hi8]
    refine ⟨m₁, .inr ⟨hf, rows_to hA' fun r hr' => ?_⟩, fun a ha => (hlt a (ha.imp (fun h => by omega_using [h, hr]) id)).trans
      (out _ _ _ rfl (ha.imp id fun h => by omega_using [h, hb, hr]))⟩
    have hle : ∀ c < p.ℓ + 1, (p.ℓ + 1) * r + c < p.k * (p.ℓ + 1) := fun c hc => by
      have h : (p.ℓ + 1) * (r + 1) ≤ (p.ℓ + 1) * p.k := Nat.mul_le_mul_left _ hr'
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm (p.ℓ + 1) p.k] at h
      omega_using [h, hc]
    have is : ∀ c < p.ℓ + 1, PolyIs m₁ (key + BitVec.ofNat 64 (matrixKeyRows len) +
        BitVec.ofNat 64 (1024 * ((p.ℓ + 1) * r + c))) (if c = 0 then ts[r]! else A r (c - 1)) := fun c hc => by
      rw [← hF r c hc]
      exact storePolys_is (by omega_using [hs, hb]) (hle c hc)
    refine ⟨is 0 (Nat.succ_pos _), fun s hs' => ?_⟩
    have h := is (s + 1) (Nat.succ_lt_succ hs')
    rw [ite_eq_right (Nat.succ_ne_zero _), Nat.add_sub_cancel] at h
    rw [Nat.add_right_comm, Nat.add_assoc]
    exact h

end VG.Proof.MlDsa.MatrixKey
