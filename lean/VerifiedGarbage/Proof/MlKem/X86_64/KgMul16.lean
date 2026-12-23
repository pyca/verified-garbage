module

import VerifiedGarbage.Proof.MlKem.PolyW
public import VerifiedGarbage.Proof.MlKem.X86_64.KpkeBodiesY
public import VerifiedGarbage.Impl.MlKem.X86_64.Ntt
public import VerifiedGarbage.Impl.MlKem.X86_64.Avx
public import VerifiedGarbage.Proof.Framework.X86_64.Lit
public meta import VerifiedGarbage.Proof.Framework.X86_64.Lit
public import VerifiedGarbage.Impl.MlKem.X86_64.NttAvx2
public import VerifiedGarbage.Impl.MlKem.X86_64.Mul
public import VerifiedGarbage.Impl.MlKem.X86_64.Arith
public import VerifiedGarbage.Proof.Framework.PowLit
public import VerifiedGarbage.Proof.MlKem.X86_64.EncMul
public import VerifiedGarbage.Proof.MlKem.X86_64.DecMul
public import VerifiedGarbage.Proof.MlKem.X86_64.KpkeAcc
public import VerifiedGarbage.Proof.MlKem.Kpke16Contract
public import VerifiedGarbage.Proof.MlKem.X86_64.RowY

/-!
# ML-KEM on x86-64: rows and columns of the matrix, for the products of K-PKE

The columns of a matrix of `u16`s and the entries of `Âᵀ ∘ ŷ`, as the row
loops of `vg_mlkem*_kpke_encrypt` and of key generation read them.
-/

@[expose] public section

namespace VG.Proof.MlKem.X86_64

open VG VG.X86_64 VG.Impl.MlKem.X86_64
open VG.Spec.MlKem

namespace EncMulY

open DecMul (sub_c sub_c0 sub_v in_c in_c0 in_v cov_one sx1024 saved_keep slots_bound slot_dis_c0 slot_dis_tab)
open EncMul (uP aP tP yP cP yv tv colE colE_get colE_length Base hiR hi_dis_c0 hi_dis_tab sub_hi in_vec dUC dAC
  dTC dYC rU rC a_frame t_frame y_frame dUU dUhi mulMatTVec_getD mulMatTVec_length saveE_eq)

theorem mmtv_length (k : Nat) (M : List (List Poly)) (v : List Poly) :
    ((mulMatTVec k M v).map nttInv).length = k := by
  simp [mulMatTVec]

theorem mmtv_getD (M : List (List Poly)) (v : List Poly) {k i : Nat} (hi : i < k) :
    ((mulMatTVec k M v).map nttInv).getD i zero = nttInv (dot (M.map fun row => row.getD i zero) v) := by
  simp [mulMatTVec, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]

/-- Column `i` of the matrix of `u16`s at `p`. -/
abbrev colW (m : Mem) (p : Addr) (k i : Nat) : List Poly := (matAtW 16 m p k).map fun row => row.getD i zero

theorem colW_length (m : Mem) (p : Addr) (k i : Nat) : (colW m p k i).length = k := by
  simp [colW, matAtW]

theorem colW_get (m : Mem) (p : Addr) {k i j : Nat} (hi : i < k) (hj : j < k) :
    (colW m p k i)[j]! = polyAtW 16 m (p + BitVec.ofNat 64 (512 * (k * j + i))) := by
  rw [getElem!_pos _ j (by rw [colW_length]; exact hj)]
  simp only [colW, matAtW, List.getElem_map, List.getElem_range, vecAtW, List.getD_eq_getElem?_getD,
    List.getElem?_map, List.getElem?_range hi, Option.map_some, Option.getD_some]
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact congrArg (fun x => polyAtW 16 m (p + BitVec.ofNat 64 x)) (by omega_arith)

theorem a16_addr (p : Addr) (k i j : Nat) :
    p + BitVec.ofNat 64 (512 * i) + BitVec.ofNat 64 (512 * k * j) = p + BitVec.ofNat 64 (512 * (k * j + i)) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact congrArg (p + BitVec.ofNat 64 ·) (by rw [Nat.mul_assoc]; omega_arith)

theorem vecAtW16_map_get (m : Mem) (p : Addr) {k j : Nat} (hj : j < k) :
    ((vecAtW 16 m p k).map ntt)[j]! = ntt (polyAtW 16 m (p + BitVec.ofNat 64 (512 * j))) := by
  rw [getElem!_pos _ j (by rw [List.length_map, vecAtW_length]; exact hj), List.getElem_map,
    ← getElem!_pos _ j (by rw [vecAtW_length]; exact hj), vecAtW16_get _ _ hj]

end EncMulY

end VG.Proof.MlKem.X86_64
