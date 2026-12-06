module

public import VerifiedGarbage.Spec.MlKem.Matrix
public import VerifiedGarbage.Proof.MlKem.KPke
public import VerifiedGarbage.Proof.MlKem.Mem16Bytes
import VerifiedGarbage.Proof.MlKem.Arith
import VerifiedGarbage.Proof.Framework.Omega

/-!
# ML-KEM: the matrix `Â` given after the key

`MatrixOf p ρ B` (`Spec/MlKem/Matrix.lean`): the bytes `B` after a key hold
`Â` sampled from `ρ` within some bound on `SampleNTT`'s loop, and the flag 1.
Each entry `e = k i + j` of `Â` is then a polynomial stored with 16-bit
coefficients in its 512 bytes from `512 e`, `a i j` for an `a` with
`SampleNTT(ρ ‖ j ‖ i) = a i j` within that bound (`matrixOf_mem`), as
`KPke.kpkeEncrypt_some` needs.
-/

-- separate module: every target's decapsulation with the matrix given reads it

@[expose] public section

namespace VG.Proof.MlKem

open VG VG.Spec.MlKem
open VG.Spec.Sha3 (bytesAt)

/-- A list of pieces of `n` elements each has `n` elements for each. -/
private theorem length_flatMap_const {α β : Type} {f : α → List β} {n : Nat} (hf : ∀ x, (f x).length = n) :
    ∀ l : List α, (l.flatMap f).length = n * l.length
  | [] => rfl
  | x :: l => by
    rw [List.flatMap_cons, List.length_append, hf, length_flatMap_const hf l, List.length_cons, Nat.mul_succ,
      Nat.add_comm]

/-- Element `n e + t` of a list of pieces of `n` elements each: element `t`
of piece `e`. -/
private theorem getElem?_flatMap_const {α β : Type} {f : α → List β} {n : Nat} (hf : ∀ x, (f x).length = n) :
    ∀ (l : List α) (e t : Nat), t < n → (l.flatMap f)[n * e + t]? = l[e]?.bind fun x => (f x)[t]?
  | [], _, _, _ => rfl
  | x :: l, 0, t, ht => by
    rw [List.flatMap_cons, Nat.mul_zero, Nat.zero_add, List.getElem?_append_left (by rw [hf]; exact ht)]
    rfl
  | x :: l, e + 1, t, ht => by
    rw [List.flatMap_cons, List.getElem?_append_right (by rw [hf, Nat.mul_succ]; omega_using []), hf,
      show n * (e + 1) + t - n = n * e + t by rw [Nat.mul_succ]; omega_using [],
      getElem?_flatMap_const hf l e t ht, List.getElem?_cons_succ]

/-- The rows of `r` rows of `k` entries, one after the other: entry `e` is
`a (e / k) (e % k)`. -/
theorem flatten_rows (k : Nat) (a : Nat → Nat → Poly) :
    ∀ r, ((List.range r).map fun i => (List.range k).map fun j => a i j).flatten =
      (List.range (r * k)).map fun e => a (e / k) (e % k)
  | 0 => by rw [Nat.zero_mul]; rfl
  | r + 1 => by
    rw [List.range_succ, List.map_append, List.flatten_append, flatten_rows k a r, Nat.succ_mul, List.range_add,
      List.map_append, List.map_map]
    congr 1
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
    refine List.map_congr_left fun j hj => ?_
    have hj : j < k := List.mem_range.mp hj
    have hk : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) hj
    simp only [Function.comp]
    rw [Nat.mul_comm r k, Nat.mul_add_div hk, Nat.div_eq_of_lt hj, Nat.add_zero, Nat.mul_add_mod,
      Nat.mod_eq_of_lt hj]

/-- The 512 bytes of a polynomial in `matrixBytes`. -/
abbrev polyBytes (f : Poly) : List Byte :=
  f.toList.flatMap fun x => [BitVec.ofNat 8 (x.val % 256), BitVec.ofNat 8 (x.val / 256)]

theorem polyBytes_length (f : Poly) : (polyBytes f).length = 512 := by
  rw [length_flatMap_const (n := 2) (fun _ => rfl), Vector.length_toList]
  rfl

/-- Byte `t` of a polynomial in `matrixBytes`: as it is stored with 16 bits. -/
theorem polyBytes_getElem? (f : Poly) {t : Nat} (ht : t < 512) :
    (polyBytes f)[t]? = some (bytesW16 (fun c => (f[c]!).val) t) := by
  have e := getElem?_flatMap_const (f := fun x : Zq => [BitVec.ofNat 8 (x.val % 256), BitVec.ofNat 8 (x.val / 256)])
    (n := 2) (fun _ => rfl) f.toList (t / 2) (t % 2) (Nat.mod_lt _ (by decide))
  rw [Nat.div_add_mod] at e
  have hc : t / 2 < n := show t / 2 < 256 by omega_using [ht]
  rw [polyBytes, e, Vector.getElem?_toList, Vector.getElem?_eq_getElem hc, Option.bind_some, bytesW16,
    getElem!_eq f hc]
  rcases Nat.mod_two_eq_zero_or_one t with h | h
  · rw [h, Nat.pow_zero, Nat.div_one]
    refine congrArg some (BitVec.eq_of_toNat_eq ?_)
    simp only [BitVec.toNat_ofNat]
    show _ % 256 % 256 = _ % 256
    omega_using []
  · rw [h, Nat.pow_one]
    rfl

/-- The bytes `B` after a key that hold `Â`, entry by entry: entry `e` of
`Â[i, j] = a i j` (`e = k i + j`), where `SampleNTT(ρ ‖ j ‖ i)` is `a i j`
within the same bound for every entry, in its 512 bytes from `512 e`, as it
is stored with 16 bits. -/
theorem matrixOf_entries {p : Params} {ρ B : List Byte} (h : MatrixOf p ρ B) :
    ∃ iters, ∃ a : Nat → Nat → Poly, (∀ i < p.k, ∀ j < p.k, sampleNTT iters (matSeed ρ i j) = some (a i j)) ∧
      ∀ e < p.k * p.k, ∀ t < 512,
        B[512 * e + t]? = some (bytesW16 (fun c => ((a (e / p.k) (e % p.k))[c]!).val) t) := by
  obtain ⟨iters, A, hA, rfl⟩ := h
  have hs : ∀ i < p.k, ∀ j < p.k, sampleNTT iters (matSeed ρ i j) =
      some ((sampleNTT iters (matSeed ρ i j)).getD zero) := by
    intro i hi j hj
    cases e : sampleNTT iters (matSeed ρ i j) with
    | none => rw [sampleMatrix_none hi hj e] at hA; cases hA
    | some f => rfl
  refine ⟨iters, fun i j => (sampleNTT iters (matSeed ρ i j)).getD zero, hs, fun e he t ht => ?_⟩
  obtain rfl : A = matrix p.k (fun i j => (sampleNTT iters (matSeed ρ i j)).getD zero) :=
    Option.some.inj (hA.symm.trans (sampleMatrix_some hs))
  have hb : (matrixBytes (matrix p.k fun i j => (sampleNTT iters (matSeed ρ i j)).getD zero))[512 * e + t]? =
      some (bytesW16 (fun c => (((sampleNTT iters (matSeed ρ (e / p.k) (e % p.k))).getD zero)[c]!).val) t) := by
    rw [matrixBytes, matrix, flatten_rows, getElem?_flatMap_const polyBytes_length _ e t ht, List.getElem?_map,
      List.getElem?_range he, Option.map_some, Option.bind_some, polyBytes_getElem? _ ht]
  obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.mp hb
  rw [List.getElem?_append_left hlt, hb]

/-- `matrixOf_entries` of the bytes at `P`: entry `e` of `Â` is stored with
16 bits at `P + 512 e`. -/
theorem matrixOf_mem {p : Params} {ρ : List Byte} {m : Mem} {P : Addr} {len : Nat}
    (h : MatrixOf p ρ (bytesAt m P len)) :
    ∃ iters, ∃ a : Nat → Nat → Poly, (∀ i < p.k, ∀ j < p.k, sampleNTT iters (matSeed ρ i j) = some (a i j)) ∧
      ∀ e < p.k * p.k, PolyIsW 16 m (P + BitVec.ofNat 64 (512 * e)) (a (e / p.k) (e % p.k)) := by
  obtain ⟨iters, a, hs, hb⟩ := matrixOf_entries h
  refine ⟨iters, a, hs, fun e he => polyIsW16_of_bytes fun t ht => ?_⟩
  have h' := hb e he t ht
  obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.mp h'
  rw [bytesAt, List.length_map, List.length_range] at hlt
  rw [bytesAt, List.getElem?_map, List.getElem?_range hlt, Option.map_some, Option.some.injEq] at h'
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h'

/-- The bytes of `Â` as `matrixBytes` lays it out: `512 k²`. -/
theorem matrixBytes_matrix_length (k : Nat) (a : Nat → Nat → Poly) : (matrixBytes (matrix k a)).length = 512 * k * k := by
  rw [matrixBytes, matrix, flatten_rows, length_flatMap_const polyBytes_length, List.length_map, List.length_range,
    Nat.mul_assoc]

/-- Where entry `e` of `a` (`e = k i + j`) is stored with 16 bits at
`P + 512 e`, the bytes from `P` are `Â` as `matrixBytes` lays it out. -/
theorem bytesAt_matrixBytes {k : Nat} {m : Mem} {P : Addr} {a : Nat → Nat → Poly}
    (hm : ∀ e < k * k, PolyIsW 16 m (P + BitVec.ofNat 64 (512 * e)) (a (e / k) (e % k))) :
    bytesAt m P (512 * k * k) = matrixBytes (matrix k a) := by
  have hl : (bytesAt m P (512 * k * k)).length = 512 * k * k := by
    rw [bytesAt, List.length_map, List.length_range]
  refine List.ext_getElem? fun x => ?_
  by_cases hx : x < 512 * k * k
  · have he : x / 512 < k * k := Nat.div_lt_of_lt_mul (by rw [← Nat.mul_assoc]; exact hx)
    have ht : x % 512 < 512 := Nat.mod_lt _ (by decide)
    have hx' : x = 512 * (x / 512) + x % 512 := (Nat.div_add_mod x 512).symm
    rw [bytesAt, List.getElem?_map, List.getElem?_range hx, Option.map_some, hx', matrixBytes, matrix, flatten_rows,
      getElem?_flatMap_const polyBytes_length _ _ _ ht, List.getElem?_map, List.getElem?_range he, Option.map_some,
      Option.bind_some, polyBytes_getElem? _ ht, BitVec.ofNat_add, ← BitVec.add_assoc,
      bytes_of_polyIsW16 (hm _ he) ht]
  · rw [List.getElem?_eq_none (by rw [hl]; omega_using [hx]),
      List.getElem?_eq_none (by rw [matrixBytes_matrix_length]; omega_using [hx])]

/-- The converse of `matrixOf_mem`: where entry `e` of `Â`, sampled from `ρ`
within `iters` iterations, is stored with 16 bits at `P + 512 e`, the bytes
from `P`, then the flag 1, hold `Â` (`MatrixOf`). -/
theorem matrixOf_of_mem {p : Params} {ρ : List Byte} {m : Mem} {P : Addr} {iters : Nat} {a : Nat → Nat → Poly}
    (hs : ∀ i < p.k, ∀ j < p.k, sampleNTT iters (matSeed ρ i j) = some (a i j))
    (hm : ∀ e < p.k * p.k, PolyIsW 16 m (P + BitVec.ofNat 64 (512 * e)) (a (e / p.k) (e % p.k))) :
    MatrixOf p ρ (bytesAt m P (512 * p.k * p.k) ++ matrixFlag) :=
  ⟨iters, matrix p.k a, sampleMatrix_some hs, congrArg (· ++ matrixFlag) (bytesAt_matrixBytes hm)⟩

/-! ## The bytes after the key that key generation leaves -/

/-- Every entry of the `k × k` matrix `Â` sampled from `ρ` within 280 iterations. -/
def matOk (k : Nat) (ρ : List Byte) : Prop :=
  ∀ e < k * k, (sampleNTT 280 (matSeed ρ (e / k) (e % k))).isSome

instance (k : Nat) (ρ : List Byte) : Decidable (matOk k ρ) := by unfold matOk; infer_instance

/-- `Â` sampled from `ρ` within 280 iterations, as `matrixBytes` lays it out,
and the flag 1. -/
def matKept (k : Nat) (ρ : List Byte) : List Byte :=
  matrixBytes (matrix k fun i j => (sampleNTT 280 (matSeed ρ i j)).getD zero) ++ matrixFlag

/-- The bytes after the key that key generation keeping `Â` leaves, of `ρ`
and of those there on entry `B`: `Â` and the flag where every `SampleNTT`
succeeds within 280 iterations, `B` where one does not. -/
def matKeptF (k : Nat) (ρ B : List Byte) : List Byte := if matOk k ρ then matKept k ρ else B

/-- Entry `(i, j)` of `Â`, where every `SampleNTT` succeeds. -/
theorem matOk_entry {k : Nat} {ρ : List Byte} (h : matOk k ρ) {i j : Nat} (hi : i < k) (hj : j < k) :
    sampleNTT 280 (matSeed ρ i j) = some ((sampleNTT 280 (matSeed ρ i j)).getD zero) := by
  have hl : k * i + j < k * k :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _) (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hi)
  have := h (k * i + j) hl
  rw [Nat.mul_add_div (by omega_using [hj]), Nat.div_eq_of_lt hj, Nat.add_zero, Nat.mul_add_mod,
    Nat.mod_eq_of_lt hj] at this
  cases e : sampleNTT 280 (matSeed ρ i j) with
  | none => rw [e] at this; cases this
  | some f => rfl

/-- `matKeptF` leaves what `MatrixLeft` allows. -/
theorem matrixLeft_matKeptF (p : Params) (ρ B : List Byte) : MatrixLeft p ρ B (matKeptF p.k ρ B) := by
  unfold matKeptF
  by_cases ho : matOk p.k ρ
  · rw [ite_eq_left ho]
    exact .inr ⟨280, _, sampleMatrix_some fun i hi j hj => matOk_entry ho hi hj, rfl⟩
  · rw [ite_eq_right ho]
    exact .inl rfl

/-- A polynomial stored with 16 bits, copied: the same polynomial where its
512 bytes are. -/
theorem polyIsW16_of_bytesAt {m m' : Mem} {p q : Addr} {f : Poly} (h : PolyIsW 16 m p f)
    (hb : bytesAt m' q 512 = bytesAt m p 512) : PolyIsW 16 m' q f :=
  polyIsW16_of_bytes fun j hj => by
    have e := congrArg (·[j]?) hb
    simp only [bytesAt, List.getElem?_map, List.getElem?_range hj, Option.map_some, Option.some.injEq] at e
    rw [e]
    exact bytes_of_polyIsW16 h hj

/-- The flag, as a 64-bit word 1. -/
theorem bytesAt_writeW_flag (m : Mem) (a : Addr) :
    bytesAt (m.writeW a (BitVec.ofNat 64 1)) a 8 = matrixFlag := by
  refine List.ext_getElem? fun i => ?_
  by_cases hi : i < 8
  · rw [bytesAt, List.getElem?_map, List.getElem?_range hi, Option.map_some, Mem.writeW, Mem.write,
      BitVec.add_comm a, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [hi]), ite_eq_left hi]
    exact (by decide : ∀ i < 8, some ((BitVec.setWidth (8 * (64 / 8)) (BitVec.ofNat 64 1)).extractLsb' (8 * i) 8) =
      matrixFlag[i]?) i hi
  · rw [List.getElem?_eq_none (by simp only [bytesAt, List.length_map, List.length_range]; omega_using [hi]),
      List.getElem?_eq_none (by simp only [matrixFlag, List.length_cons, List.length_nil]; omega_using [hi])]

end VG.Proof.MlKem
