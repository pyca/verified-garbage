module

public import VerifiedGarbage.Impl.MlDsa.PPC64LE.Copy
public import VerifiedGarbage.Impl.MlDsa.KeyForm
public import VerifiedGarbage.Impl.MlDsa.PPC64LE.Verify.Verify
public import VerifiedGarbage.Spec.MlDsa.MatrixKey

/-!
# ML-DSA on PPC64LE: preparing keys

`vg_mldsa*_prepare_verifying_key_matrix(pk = r3, prepared = r4, scratch = r5)`
and `vg_mldsa*_prepare_signing_key_matrix(sk = r3, prepared = r4, scratch = r5)`
write the matrix key (`Spec/MlDsa/MatrixKey.lean`) of the encoded key to
`prepared`: the key (its whole doublewords: every encoded key's length is a
multiple of 8); then, from `matrixKeyRows`, the rows, each the NTT of its
polynomial of the key (`t₁[r] · 2ᵈ` or `t₀[r]`) and row `r` of `Â`, each
polynomial made in its place, the entries of `Â` two at a time
(`vg_mldsa_rej_ntt_x2`); and the flag, 1 if every entry of `Â` was sampled
within its bound and 0 if not.

The working space is laid out as in verification (`Verify/Verify.lean`): our
caller's registers at 840, the primitives' working space at `oSS`, and the
sampler's at polynomial 0. The code keeps `scratch` in `r31`, the key in `r30`
(and `r28`), `prepared` in `r29` and the AND of the samplers' results in `r24`.

Every address and branch depends only on the pointers and `ρ`.
-/

@[expose] public section

namespace VG.Impl.MlDsa.PPC64LE.PreparedKey

open VG.PPC64LE
open VG.Impl.MlDsa (KeyKind)
open VG.Impl.MlKem.PPC64LE (topSave topEnd)
open VG.Impl.MlDsa.PPC64LE.KeyGen (Ptr seqR and2 pairAt)
open VG.Impl.MlDsa.PPC64LE.Verify (Prims pS nttAt bitUnpackAt unpackT1At)
open VG.Impl.Sha3.PPC64LE.Stream (mov)
open VG.Spec.MlDsa (Params bitlen matrixKeyRows)

section
variable (P : Prims) (p : Params) (k : KeyKind)

/-- Polynomial `j` of the rows. -/
abbrev slot (j : Nat) : Ptr := (.r29, matrixKeyRows (k.len p) + 1024 * j)

/-- The place of entry `e` of `Â`, `Â[e / ℓ, e % ℓ]`, in the rows. -/
abbrev entrySlot (e : Nat) : Nat := (p.ℓ + 1) * (e / p.ℓ) + (e % p.ℓ + 1)

/-- Our caller's registers saved, the arguments moved to theirs, and `r24 ← 1`. -/
def pro : List Instr :=
  topSave .r5 ++ ([mov .r30 .r3, mov .r29 .r4, mov .r28 .r3, mov .r31 .r5, .li .r24 1] : List Instr)

/-- The polynomial of the key that row `r` begins with, before its NTT, in its place: `t₁[r] · 2ᵈ` or `t₀[r]`. -/
def unpack : KeyKind → Nat → Prog isa
  | .verifying, r => unpackT1At P (.r30, 32 + 320 * r) (slot p k ((p.ℓ + 1) * r))
  | .signing, r => bitUnpackAt P (.r30, 128 + 32 * bitlen (2 * p.η) * (p.ℓ + p.k) + 416 * r) 416 4095 4096
      (slot p k ((p.ℓ + 1) * r))

/-- The polynomial that row `r` begins with. -/
def rowKey (r : Nat) : Prog isa := .seq (unpack P p k k r) (nttAt P (slot p k ((p.ℓ + 1) * r)))

/-- Entries `2i` and `2i + 1` of `Â`, sampled from `ρ`, with which the key begins, to their places. -/
def sample (i : Nat) : Prog isa :=
  .seq (pairAt (.r30, 0) (slot p k (entrySlot p (2 * i))) (slot p k (entrySlot p (2 * i + 1))) (pS 0)
      (2 * i % p.ℓ) (2 * i / p.ℓ) ((2 * i + 1) % p.ℓ) ((2 * i + 1) / p.ℓ))
    (.block and2)

/-- `vg_mldsa{44,65,87}_prepare_verifying_key_matrix` and `vg_mldsa{44,65,87}_prepare_signing_key_matrix`,
with the primitives `P`: `kℓ` is even, and the flag is stored after the key. -/
def prepare : Prog isa :=
  .seq (.block pro) <| .seq (copyW (.r30, 0) (.r29, 0) (k.len p / 8)) <| .seq (seqR (rowKey P p k) 0 p.k) <|
  .seq (seqR (sample p k) 0 (p.k * p.ℓ / 2)) <| .seq (.block [.store .d .r24 .r29 (k.len p)]) (.block topEnd)

end

end VG.Impl.MlDsa.PPC64LE.PreparedKey
