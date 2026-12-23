module

public import VerifiedGarbage.Impl.MlDsa.KeyForm
public import VerifiedGarbage.Spec.MlDsa.MatrixKey
import VerifiedGarbage.Proof.MlDsa.MatrixKey
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.MlDsa.Round.Mem

/-!
# ML-DSA: the forms of a key

What a key of a form (`Impl.MlDsa.KeyForm`) is in memory: its size (`keySize`),
its flag (`keyFlag`), and what follows its encoding (`KeyHolds`); and that a
function which is given its flag and uses its rows only if the flag is not 0
may read them (`keyUse_le`, `KeyHolds.rows`).
-/

@[expose] public section

namespace VG.Proof.MlDsa

open VG
open VG.Impl.MlDsa (KeyForm)
open VG.Spec.MlDsa
open VG.Spec.Sha3 (bytesAt)

/-- The size of a key of the form `k` whose encoding has `len` bytes. -/
def keySize (p : Params) (len : Nat) : KeyForm → Nat
  | .encoded => len
  | .matrix => matrixKeyBytes p len

/-- The flag of the key at `key`: whether it has rows. -/
def keyFlag (len : Nat) (k : KeyForm) (m : Mem) (key : Addr) : BitVec 64 :=
  match k with
  | .encoded => 0
  | .matrix => matrixKeyFlag len m key

/-- What a key of the form `k` holds after its encoding. -/
def KeyHolds (p : Params) (len : Nat) (ρ : List Byte) (ts : List Poly) (k : KeyForm) (m : Mem) (key : Addr) : Prop :=
  match k with
  | .encoded => True
  | .matrix => MatrixKey p len ρ ts m key

/-- The bytes of a key with the flag `f` that a function given `f` uses. -/
abbrev keyUse (p : Params) (len : Nat) (f : BitVec 64) : Nat := if f = 0 then len else matrixKeyBytes p len

theorem len_le_size (p : Params) (len : Nat) (k : KeyForm) : len ≤ keySize p len k := by
  have := MatrixKey.len_le p len
  cases k
  · exact Nat.le_refl _
  · show len ≤ matrixKeyBytes p len
    omega_using [this]

theorem keyUse_le (p : Params) (len : Nat) (k : KeyForm) (m : Mem) (key : Addr) :
    keyUse p len (keyFlag len k m key) ≤ keySize p len k := by
  cases k
  · exact Nat.le_of_eq (ite_eq_left rfl)
  · unfold keyUse
    split
    · exact len_le_size p len .matrix
    · exact Nat.le_refl _

theorem KeyHolds.rows {p : Params} {len : Nat} {ρ : List Byte} {ts : List Poly} {k : KeyForm} {m : Mem} {key : Addr}
    (h : KeyHolds p len ρ ts k m key) (hf : keyFlag len k m key ≠ 0) :
    MatrixRows p ρ ts m (key + BitVec.ofNat 64 (matrixKeyRows len)) := by
  cases k
  · exact absurd rfl hf
  · rcases h with h | h
    · exact absurd h hf
    · exact h.2

theorem keyFlag_congr {p : Params} {len : Nat} {k : KeyForm} {m m' : Mem} {key : Addr}
    (hb : bytesAt m' key (keySize p len k) = bytesAt m key (keySize p len k)) :
    keyFlag len k m' key = keyFlag len k m key := by
  cases k
  · rfl
  · exact MatrixKey.flag_congr (MatrixKey.bytes_ptwise hb)

theorem KeyHolds.congr {p : Params} {len : Nat} {ρ : List Byte} {ts : List Poly} {k : KeyForm} {m m' : Mem} {key : Addr}
    (hb : bytesAt m' key (keySize p len k) = bytesAt m key (keySize p len k)) (h : KeyHolds p len ρ ts k m key) :
    KeyHolds p len ρ ts k m' key := by
  cases k
  · trivial
  · exact MatrixKey.matrixKey_congr (MatrixKey.bytes_ptwise hb) h

/-- The encoding, of a key whose bytes two memories agree on. -/
theorem encoding_congr {p : Params} {len : Nat} {k : KeyForm} {m m' : Mem} {key : Addr}
    (hb : bytesAt m' key (keySize p len k) = bytesAt m key (keySize p len k)) : bytesAt m' key len = bytesAt m key len := by
  rw [← VG.Proof.MlKem.bytesAt_take m' key (len_le_size p len k), hb, VG.Proof.MlKem.bytesAt_take m key (len_le_size p len k)]

/-- A public key of the form `k`. -/
abbrev PublicHolds (p : Params) (k : KeyForm) (m : Mem) (key : Addr) : Prop :=
  KeyHolds p p.pkLen (pkDecode p (bytesAt m key p.pkLen)).1 (preparedPublicPolys p (bytesAt m key p.pkLen)) k m key

/-- A private key of the form `k`. -/
abbrev SecretHolds (p : Params) (k : KeyForm) (m : Mem) (key : Addr) : Prop :=
  KeyHolds p p.skLen (skDecode p (bytesAt m key p.skLen)).1 (secretT0Polys p (bytesAt m key p.skLen)) k m key

theorem PublicHolds.congr {p : Params} {k : KeyForm} {m m' : Mem} {key : Addr}
    (hb : bytesAt m' key (keySize p p.pkLen k) = bytesAt m key (keySize p p.pkLen k)) (h : PublicHolds p k m key) :
    PublicHolds p k m' key := by
  unfold PublicHolds
  rw [encoding_congr hb]
  exact KeyHolds.congr hb h

theorem SecretHolds.congr {p : Params} {k : KeyForm} {m m' : Mem} {key : Addr}
    (hb : bytesAt m' key (keySize p p.skLen k) = bytesAt m key (keySize p p.skLen k)) (h : SecretHolds p k m key) :
    SecretHolds p k m' key := by
  unfold SecretHolds
  rw [encoding_congr hb]
  exact KeyHolds.congr hb h

/-- The flag of a key in zeroed memory. -/
theorem keyFlag_zero (len : Nat) (key : Addr) : matrixKeyFlag len (fun _ => 0) key = 0 := by
  unfold matrixKeyFlag Mem.readW
  exact congrArg (BitVec.setWidth 64) (Round.read_zero _ _)

/-- Two matrix keys whose functions may leak the same have the same flag. -/
theorem matrixLeak_inj {len : Nat} {m₁ m₂ : Mem} {a₁ a₂ : Addr} {l₁ l₂ : List Nat}
    (h : matrixKeyLeak len m₁ a₁ ++ l₁ = matrixKeyLeak len m₂ a₂ ++ l₂) :
    matrixKeyFlag len m₁ a₁ = matrixKeyFlag len m₂ a₂ ∧ l₁ = l₂ := by
  simp only [matrixKeyLeak, List.cons_append, List.nil_append, List.cons.injEq] at h
  exact ⟨BitVec.eq_of_toNat_eq h.1, h.2⟩

/-- The leakage of a function of a matrix key depends on the key's bytes alone. -/
theorem matrixLeak_congr {p : Params} {len : Nat} {m m' : Mem} {key : Addr} {l l' : List Nat}
    (hb : bytesAt m' key (matrixKeyBytes p len) = bytesAt m key (matrixKeyBytes p len)) (h : l = l') :
    matrixKeyLeak len m key ++ l = matrixKeyLeak len m' key ++ l' := by
  subst h
  exact congrArg (fun f : BitVec 64 => [f.toNat] ++ l) (keyFlag_congr (p := p) (k := .matrix) hb).symm

/-- The flag of a matrix key is in it. -/
theorem flag_contains {p : Params} {len : Nat} {key : Addr} (h : key.toNat + matrixKeyBytes p len ≤ 2 ^ 64) :
    (⟨key, matrixKeyBytes p len⟩ : Region).Contains (key + BitVec.ofNat 64 len) 8 := by
  have hl := MatrixKey.len_le p len
  show (key + BitVec.ofNat 64 len - key).toNat + 8 ≤ matrixKeyBytes p len
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [hl, h])]
  exact hl

end VG.Proof.MlDsa
