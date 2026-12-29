module

public import VerifiedGarbage.Proof.SlhDsa.Tweak
public import VerifiedGarbage.Proof.Sha256.Md
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.SlhDsa.Lemmas

/-!
# SLH-DSA: SHA2's tweakable hash, block by block

What each target's `Thash4Sha2.thash4` computes of a lane's message
`X = PK.seed′ ‖ ADRS ‖ M` for the key `pk` (`sha2Th pk X 16`,
`Proof/SlhDsa/Tweak.lean`): the hash value after the key's block, updated
with the blocks of `tail X`,
`ADRSᶜ ‖ M` padded as the end of a message of `64 + 22 + |M|` bytes, of
which there are `(|X| + 46) / 64` (`sha2Th_blocks`); and the bytes of `tail X`
one at a time (`tail_getD`), as the code stores them, read from `X`.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.Thash4Sha2

open VG
open VG.Proof.Sha256 (md)
open VG.Spec.SlhDsa (toByte)

/-- `ADRSᶜ ‖ M` of the lane's message `X`. -/
def rest (X : List Byte) : List Byte := Spec.SlhDsa.compress ((X.drop 16).take 32) ++ X.drop 48

/-- The zeros of SHA-256's padding of a message of `64 + r` bytes. -/
def zeros (r : Nat) : Nat := (2 * 64 - 8 - 1 - (64 + r) % 64) % 64

/-- The bytes hashed after the key's block: `rest X` and its padding. -/
def tail (X : List Byte) : List Byte :=
  rest X ++ [0x80] ++ List.replicate (zeros (rest X).length) 0 ++ md.lenBytes (64 + (rest X).length)

/-- The number of blocks of `tail X`. -/
def nbOf (len : Nat) : Nat := (len + 46) / 64

theorem length_rest {X : List Byte} (h : 48 ≤ X.length) : (rest X).length = X.length - 26 := by
  simp only [rest, Spec.SlhDsa.compress, List.length_append, List.length_take, List.length_drop]
  omega

theorem length_tail {X : List Byte} (h : 48 ≤ X.length) : (tail X).length = 64 * nbOf X.length := by
  simp only [tail, zeros, nbOf, List.length_append, List.length_replicate, md.lenBytes_length,
    List.length_singleton, length_rest h]
  omega

/-- The hash of a block `P` and the bytes `R`, from the hash value after `P`. -/
theorem hash_split (iv : md.HV) {P : List Byte} (R : List Byte) (hP : P.length = 64) {nb : Nat}
    (hn : R.length + 1 + zeros R.length + 8 = 64 * nb) :
    md.hash iv (P ++ R) = md.digest (md.compressList (md.compressList iv P 1)
      (R ++ [0x80] ++ List.replicate (zeros R.length) 0 ++ md.lenBytes (64 + R.length)) nb) := by
  have hpad : md.pad (P ++ R) = P ++ (R ++ [0x80] ++ List.replicate (zeros R.length) 0 ++
      md.lenBytes (64 + R.length)) := by
    simp only [MdStream.Md.pad, zeros, List.length_append, hP, List.append_assoc]
  have hl : (md.pad (P ++ R)).length / 64 = 1 + nb := by
    rw [hpad]; simp only [List.length_append, List.length_replicate, md.lenBytes_length, List.length_singleton, hP]
    omega
  unfold MdStream.Md.hash
  rw [hl, md.compressList_add, hpad, md.compressList_append (by rw [hP]),
    show 64 * 1 = P.length by rw [hP], List.drop_left]

/-- `sha2Th` from the hash value after the key's block. -/
theorem sha2Th_blocks (pk X : List Byte) (h : 48 ≤ X.length) :
    sha2Th pk X 16 = (md.digest (md.compressList (md.compressList Spec.Sha256.H0
      (pk ++ toByte 0 (64 - pk.length)) 1) (tail X) (nbOf X.length))).take 16 := by
  have hP : ((pk ++ toByte 0 (64 - pk.length)).take 64).length = 64 := by
    simp only [List.length_take, List.length_append, Proof.SlhDsa.length_toByte]; omega
  have e : sha2Th pk X 16 = (md.hash Spec.Sha256.H0 ((pk ++ toByte 0 (64 - pk.length)).take 64 ++ rest X)).take 16 := by
    rw [sha2Th, Proof.Sha256.hash_eq, List.append_assoc]; rfl
  have hr := length_rest h
  have hc : md.compressList Spec.Sha256.H0 ((pk ++ toByte 0 (64 - pk.length)).take 64) 1 =
      md.compressList Spec.Sha256.H0 (pk ++ toByte 0 (64 - pk.length)) 1 :=
    md.compressList_congr fun j hj => by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega)]
  exact e.trans ((congrArg (List.take 16) (hash_split (Spec.Sha256.H0 : md.HV) (rest X) hP
    (nb := nbOf X.length) (by rw [hr]; simp only [zeros, nbOf]; omega))).trans
    (congrArg (fun h => (md.digest (md.compressList h (tail X) (nbOf X.length))).take 16) hc))

/-- The index in the lane's message of byte `j < 22` of `ADRSᶜ`. -/
def adrsIdx (j : Nat) : Nat := if j = 0 then 19 else if j < 9 then 23 + j else if j = 9 then 35 else 26 + j

theorem compress_getElem? {X : List Byte} (h : 48 ≤ X.length) {j : Nat} (c : j < 22) :
    (Spec.SlhDsa.compress ((X.drop 16).take 32))[j]? = X[adrsIdx j]? := by
  have e : min 32 (X.length - 16) = 32 := by omega
  simp only [Spec.SlhDsa.compress, adrsIdx, List.append_assoc, List.getElem?_append, List.length_take,
    List.length_drop, List.getElem?_take, List.getElem?_drop, e]
  simp only [Nat.reduceSub, show min 1 29 = 1 from rfl, show min 8 24 = 8 from rfl, show min 1 13 = 1 from rfl]
  repeat' split
  all_goals first | rfl | (congr 1; omega) | omega

theorem length_compress {X : List Byte} (h : 48 ≤ X.length) :
    (Spec.SlhDsa.compress ((X.drop 16).take 32)).length = 22 := by
  simp only [Spec.SlhDsa.compress, List.length_append, List.length_take, List.length_drop]; omega

/-- Byte `j` of `tail X`, as the code stores it: `ADRSᶜ` and `M` from the
lane's message, `0x80`, zeros and the big-endian bit length. -/
def tb (X : List Byte) (j : Nat) : Byte :=
  if j < 22 then X.getD (adrsIdx j) 0
  else if j < X.length - 26 then X.getD (26 + j) 0
  else if j = X.length - 26 then 0x80
  else if j < 64 * nbOf X.length - 8 then 0
  else (BitVec.ofNat 64 (8 * (X.length + 38))).extractLsb' (8 * (64 * nbOf X.length - 1 - j)) 8

theorem tail_getD {X : List Byte} (h : 48 ≤ X.length) {j : Nat}
    (hj : j < 64 * nbOf X.length) : (tail X).getD j 0 = tb X j := by
  have hr := length_rest h
  have hz : (rest X).length + 1 + zeros (rest X).length + 8 = 64 * nbOf X.length := by
    rw [hr]; simp only [zeros, nbOf]; omega
  simp only [tb, tail, List.append_assoc, List.getD_eq_getElem?_getD]
  by_cases c : j < X.length - 26
  · rw [List.getElem?_append_left (by omega)]
    simp only [rest]
    by_cases c' : j < 22
    · rw [ite_eq_left c', List.getElem?_append_left (by rw [length_compress h]; omega), compress_getElem? h c']
    · rw [ite_eq_right c', ite_eq_left c, List.getElem?_append_right (by rw [length_compress h]; omega),
        List.getElem?_drop, length_compress h]
      congr 2; omega
  · rw [ite_eq_right (by omega), ite_eq_right c, List.getElem?_append_right (by omega)]
    by_cases c₁ : j = X.length - 26
    · rw [ite_eq_left c₁, show j - (rest X).length = 0 by omega]; rfl
    · rw [ite_eq_right c₁, List.singleton_append, List.getElem?_cons, ite_eq_right (by omega), List.getElem?_append]
      by_cases c₂ : j < 64 * nbOf X.length - 8
      · rw [ite_eq_left c₂, ite_eq_left (by rw [List.length_replicate]; omega), List.getElem?_replicate,
          ite_eq_left (by omega)]; rfl
      · rw [ite_eq_right c₂, ite_eq_right (by rw [List.length_replicate]; omega), List.length_replicate]
        have hi : j - (rest X).length - 1 - zeros (rest X).length < 8 := by omega
        simp only [md, Proof.Sha256.lenField, List.getElem?_map]
        rw [List.getElem?_reverse (by rw [List.length_range]; exact hi), List.length_range,
          List.getElem?_range (by omega)]
        simp only [Option.map_some, Option.getD_some]
        rw [hr] at hz hi ⊢; rw [show 8 * (64 + (X.length - 26)) = 8 * (X.length + 38) by omega]
        congr 2; omega

/-- The first 16 bytes of the digest of the hash value at `p`. -/
theorem digest_take16 (m : Mem) (p : Addr) :
    (md.digest (md.stateAt m p)).take 16 =
      (List.range 16).map fun j => (m.readW (p + BitVec.ofNat 64 (4 * (j / 4))) 32).extractLsb' (8 * (3 - j % 4)) 8 := by
  rw [Proof.Sha256.digest_eq]
  simp only [List.range_succ, List.range_zero, List.nil_append, List.flatMap_cons,
    List.flatMap_nil, List.map_cons, List.map_nil, VG.Proof.MdStream.bytes32, List.append_nil,
    ite_true, Nat.reduceDiv, Nat.reduceMod, Nat.reduceMul, Nat.reduceSub, List.cons_append, List.take_succ_cons,
    List.take_zero]

end VG.Proof.SlhDsa.Thash4Sha2
