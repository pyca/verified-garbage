module

public import VerifiedGarbage.Proof.MlDsa.Contract
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.InstancePriority
import VerifiedGarbage.Proof.Framework.GetElem

/-!
# ML-DSA: the bytes of stored polynomials, for every target

A polynomial stored reduced (`PolyIs`) is stored as bytes that depend on the
polynomial alone (`polyBytes`), as are polynomials stored one after another
(`polysBytes`): what a function leaves of such polynomials in its working
space is then a function of them.
-/

@[expose] public section

namespace VG.Proof.MlDsa

open VG.Spec VG.Spec.MlDsa
open VG.Spec.Sha3 (bytesAt)

/-- The four bytes of the little-endian `u32` `v`. -/
def le32 (v : Nat) : List Byte := (List.range 4).map fun i => (BitVec.ofNat 32 v).extractLsb' (8 * i) 8

/-- The first `k` coefficients of `f`, each as the bytes of its `u32`. -/
def coeffsBytes (f : Poly) (k : Nat) : List Byte := (List.range k).flatMap fun i => le32 (f[i]?.getD 0).val

/-- The bytes of `f` stored as `[u32; 256]`, reduced. -/
def polyBytes (f : Poly) : List Byte := coeffsBytes f n

/-- The bytes of the polynomials `f 0, …, f (m - 1)`, stored one after another. -/
def polysBytes (f : Nat → Poly) (m : Nat) : List Byte := (List.range m).flatMap fun j => polyBytes (f j)

theorem bytes4_readW (m : Mem) (a : Addr) : bytesAt m a 4 = le32 (m.readW a 32).toNat := by
  simp only [bytesAt, le32, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  refine List.map_congr_left fun i hi => ?_
  exact Mem.readW_byte m a (List.mem_range.mp hi)

theorem coeffsBytes_succ (f : Poly) (k : Nat) :
    coeffsBytes f (k + 1) = coeffsBytes f k ++ le32 (f[k]?.getD 0).val := by
  simp only [coeffsBytes, List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
    List.append_nil]

theorem polyIs_coeff {m : Mem} {a : Addr} {f : Poly} (h : PolyIs m a f) {i : Nat} (hi : i < n) :
    (f[i]?.getD 0).val = (coeffAt m a i).toNat := by
  obtain ⟨hr, hp⟩ := h
  subst hp
  rw [Vector.getElem?_eq_getElem hi, Option.getD_some]
  simp only [polyAt, Vector.getElem_ofFn, Fin.val_ofNat]
  exact Nat.mod_eq_of_lt (hr i hi)

theorem polyIs_coeffsBytes {m : Mem} {a : Addr} {f : Poly} (h : PolyIs m a f) :
    ∀ k ≤ n, bytesAt m a (4 * k) = coeffsBytes f k
  | 0, _ => rfl
  | k + 1, hk => by
    rw [show 4 * (k + 1) = 4 * k + 4 by omega_using [], VG.Proof.MlKem.bytesAt_add,
      polyIs_coeffsBytes h k (by omega_using [hk]), coeffsBytes_succ, bytes4_readW,
      polyIs_coeff h (by omega_using [hk])]
    rfl

/-- A polynomial stored reduced is stored as `polyBytes` of it. -/
theorem polyIs_polyBytes {m : Mem} {a : Addr} {f : Poly} (h : PolyIs m a f) : bytesAt m a 1024 = polyBytes f :=
  polyIs_coeffsBytes h n (Nat.le_refl _)

theorem polysBytes_succ (f : Nat → Poly) (k : Nat) :
    polysBytes f (k + 1) = polysBytes f k ++ polyBytes (f k) := by
  simp only [polysBytes, List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
    List.append_nil]

/-- Polynomials stored reduced, one after another, are stored as `polysBytes` of them. -/
theorem polysIs_bytes {m : Mem} {a : Addr} {f : Nat → Poly} :
    ∀ k, (∀ j < k, PolyIs m (a + BitVec.ofNat 64 (1024 * j)) (f j)) → bytesAt m a (1024 * k) = polysBytes f k
  | 0, _ => rfl
  | k + 1, h => by
    rw [show 1024 * (k + 1) = 1024 * k + 1024 by omega_using [], VG.Proof.MlKem.bytesAt_add,
      polysIs_bytes k fun j hj => h j (by omega_using [hj]), polysBytes_succ,
      polyIs_polyBytes (h k (by omega_using []))]

theorem length_coeffsBytes (f : Poly) : ∀ k, (coeffsBytes f k).length = 4 * k
  | 0 => rfl
  | k + 1 => by
    rw [coeffsBytes_succ, List.length_append, length_coeffsBytes f k]
    simp only [le32, List.length_map, List.length_range]
    omega_using []

theorem length_polysBytes (f : Nat → Poly) : ∀ m, (polysBytes f m).length = 1024 * m
  | 0 => rfl
  | m + 1 => by
    rw [polysBytes_succ, List.length_append, length_polysBytes f m, polyBytes, length_coeffsBytes]
    have e : n = 256 := rfl
    omega_using [e]

end VG.Proof.MlDsa
