module

-- separate module: the families' tweakable hashes, which depend on no target's code

public import VerifiedGarbage.Spec.SlhDsa
import VerifiedGarbage.Proof.SlhDsa.Lemmas

/-!
# SLH-DSA: the tweakable hash functions, as `thash4` computes them

Each lane of `thash4` holds a message `PK.seed ‖ ADRS ‖ M`: the key, the
32-byte address and the message of an `F`, `H`, `T_ℓ` or `PRF`, which are
the same function of them for each family of parameter sets (§11). `th pk X n`
is what a family's `thash4` writes for the lane's message `X`, given the key
`pk` (which SHA2's code reads from a hash value it was given, not from the
lane): `SHAKE256(X, 8n)` (`shakeTh`, §11.1), or
`Trunc_n(SHA-256(pk ‖ toByte(0, 64 − n) ‖ ADRSᶜ ‖ M))` (`sha2Th`, §11.2.1).
`TweakOk th p` says that `th` computes `p`'s `F`, `H`, `T_ℓ` and `PRF` from
the lane's message, which is what the code above `thash4` needs of it.
-/

@[expose] public section

namespace VG.Proof.SlhDsa

open VG.Spec.SlhDsa

/-- SHAKE's: `SHAKE256(X, 8n)` of the lane's message `X`. -/
def shakeTh (_pk X : List Byte) (n : Nat) : List Byte := Spec.Sha3.shake256 X n

/-- SHA2's in security category 1: of the lane's message
`X = PK.seed′ ‖ ADRS ‖ M`, `Trunc_n(SHA-256(pk ‖ toByte(0, 64 − |pk|) ‖ ADRSᶜ ‖ M))`
for the key `pk` (the lane's own first `n` bytes are not read); of a key
longer than a block, its first block. -/
def sha2Th (pk X : List Byte) (n : Nat) : List Byte :=
  (Spec.Sha256.hash ((pk ++ toByte 0 (64 - pk.length)).take 64 ++ compress ((X.drop n).take 32) ++
    X.drop (n + 32))).take n

/-- `th` computes `p`'s tweakable hash functions from a lane's message
`PK.seed ‖ ADRS ‖ M` (with the key `PK.seed`), and its outputs are of `n`
bytes. -/
structure TweakOk (th : List Byte → List Byte → Nat → List Byte) (p : Params) : Prop where
  F : ∀ pk a M, pk.length = p.n → a.length = 32 → th pk (pk ++ a ++ M) p.n = Spec.SlhDsa.F p pk a M
  H : ∀ pk a M, pk.length = p.n → a.length = 32 → th pk (pk ++ a ++ M) p.n = Spec.SlhDsa.H p pk a M
  T : ∀ pk a M, pk.length = p.n → a.length = 32 → th pk (pk ++ a ++ M) p.n = Spec.SlhDsa.T p pk a M
  prf : ∀ pk a sk, pk.length = p.n → a.length = 32 → th pk (pk ++ a ++ sk) p.n = Spec.SlhDsa.prf p pk sk a
  length : ∀ pk X, (th pk X p.n).length = p.n

theorem shakeTh_ok {p : Params} (hf : p.family = .shake) : TweakOk shakeTh p where
  F _ _ _ _ _ := by simp only [shakeTh, Spec.SlhDsa.F, hf, shakeAdrs]
  H _ _ _ _ _ := by simp only [shakeTh, Spec.SlhDsa.H, hf, shakeAdrs]
  T _ _ _ _ _ := by simp only [shakeTh, Spec.SlhDsa.T, hf, shakeAdrs]
  prf _ _ _ _ _ := by simp only [shakeTh, Spec.SlhDsa.prf, hf, shakeAdrs]
  length _ _ := shake256_length _ _

/-- The lane's message, split. -/
theorem sha2Th_lane (pk a M : List Byte) (n : Nat) (hpk : pk.length = n) (hn : n ≤ 64) (ha : a.length = 32) :
    sha2Th pk (pk ++ a ++ M) n = (Spec.Sha256.hash (pk ++ toByte 0 (64 - n) ++ compress a ++ M)).take n := by
  subst hpk
  have ht : (pk ++ toByte 0 (64 - pk.length)).take 64 = pk ++ toByte 0 (64 - pk.length) :=
    List.take_of_length_le (by simp only [List.length_append, length_toByte]; omega)
  simp only [sha2Th, ht, List.append_assoc, List.drop_left, List.take_left' ha]
  rw [show pk.length + 32 = pk.length + a.length by rw [ha], ← List.drop_drop, List.drop_left,
    List.drop_left]

theorem sha2Th_ok {p : Params} (hf : p.family = .sha2) (hc : p.category = 1) (hn : p.n ≤ 32) :
    TweakOk sha2Th p where
  F pk a M hpk ha := by rw [sha2Th_lane pk a M p.n hpk (by omega) ha]; simp only [Spec.SlhDsa.F, hf, sha256Adrs]
  H pk a M hpk ha := by rw [sha2Th_lane pk a M p.n hpk (by omega) ha]; simp only [Spec.SlhDsa.H, hf, hc, sha256Adrs, ite_true]
  T pk a M hpk ha := by rw [sha2Th_lane pk a M p.n hpk (by omega) ha]; simp only [Spec.SlhDsa.T, hf, hc, sha256Adrs, ite_true]
  prf pk a sk hpk ha := by rw [sha2Th_lane pk a sk p.n hpk (by omega) ha]; simp only [Spec.SlhDsa.prf, hf, sha256Adrs]
  length _ _ := by rw [sha2Th, List.length_take, sha256_length]; omega

/-- The family of a parameter set whose proofs are over its family: SHAKE's,
or SLH-DSA-SHA2-128s's. Each target derives from it what its own tweakable
hashes need. -/
def Fam7 (p : Params) : Prop := p.family = .shake ∨ p = sha2_128s

end VG.Proof.SlhDsa
