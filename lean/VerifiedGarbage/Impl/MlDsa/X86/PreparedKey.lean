module

public import VerifiedGarbage.Impl.MlDsa.X86.Verify.Verify
public import VerifiedGarbage.Impl.MlDsa.X86.Sign.Frag
public import VerifiedGarbage.Impl.MlDsa.KeyForm
public import VerifiedGarbage.Spec.MlDsa.MatrixKey

/-!
# ML-DSA on x86 (32-bit): preparing keys

`vg_mldsa*_prepare_verifying_key_matrix(pk, prepared, scratch)` and
`vg_mldsa*_prepare_signing_key_matrix(sk, prepared, scratch)`: leaves, with
`scratch` in `esi`, that copy the encoded key to `prepared`, and write its
rows after it: for each row `r`, `NTT(t₁[r] · 2ᵈ)` of a public key or
`NTT(t₀[r])` of a private key, and `Â[r, 0], …, Â[r, ℓ - 1]`, each made in
its place. The flag starts as 1 in `scratch`, is ANDed with each sampler's
result, and is copied after the key at the end.

`scratch` holds the flag at `oACC`, the seed of the sampler at `oSB` and the
working space of the NTT and the sampler at `oSS`, as in verification
(`Verify/Verify.lean`).

Every address and branch depends only on the pointers and `ρ`.
-/

@[expose] public section

namespace VG.Impl.MlDsa.X86.PreparedKey

open VG.X86
open VG.Impl.MlDsa (KeyKind)
open VG.Impl.MlKem.X86 (Buf leaf copyW at_ st8)
open VG.Impl.MlDsa.X86.KeyGen (callP callPR seqR)
open VG.Impl.MlDsa.X86.Verify (Prims oACC oSB oSS accAnd)
open VG.Impl.MlDsa.X86.Sign (st32)
open VG.Spec.MlDsa (Params bitlen matrixKeyRows)

section
variable (P : Prims) (p : Params) (k : KeyKind)

/-- A buffer of `scratch`, argument 2. -/
abbrev sP (o l : Nat) : Buf := ⟨2, o, l⟩

/-- Polynomial `j` of the rows. -/
abbrev slot (j : Nat) : Buf := ⟨1, matrixKeyRows (k.len p) + 1024 * j, 1024⟩

/-- `esi ← scratch`, then the key copied to `prepared` and `ρ` to the seed, and the flag 1. -/
def start : Prog isa :=
  .seq (.block [.mov .esi (.mem (at_ .esp (20 + 4 * 2)))]) <|
  .seq (copyW 2 ⟨0, 0, 4 * (k.len p / 4)⟩ ⟨1, 0, 4 * (k.len p / 4)⟩ (k.len p / 4)) <|
  .seq (copyW 2 ⟨0, 0, 4 * 8⟩ (sP oSB (4 * 8)) 8) <|
  .seq (.block (st32 oACC 1)) (.block (st32 (oACC + 4) 0))

/-- The polynomial of the key that row `r` begins with, before its NTT: `t₁[r] · 2ᵈ` or `t₀[r]`. -/
def unpack : KeyKind → Nat → Prog isa
  | .verifying, r => callP 2 "vg_mldsa_unpack_t1" P.unpackT1
      [.buf ⟨0, 32 + 320 * r, 320⟩, .buf (slot p .verifying ((p.ℓ + 1) * r))]
  | .signing, r => callP 2 "vg_mldsa_bit_unpack" P.bitUnpack
      [.buf ⟨0, 128 + 32 * bitlen (2 * p.η) * (p.ℓ + p.k) + 416 * r, 416⟩, .imm 416, .imm 4095, .imm 4096,
        .buf (slot p .signing ((p.ℓ + 1) * r))]

/-- Entry `e` of `Â`, `Â[e / ℓ, e % ℓ]`, sampled from the seed, which begins with `ρ`. -/
def sample (e : Nat) : Prog isa :=
  .seq (.seq (.block (st8 (oSB + 32) (e % p.ℓ))) (.block (st8 (oSB + 33) (e / p.ℓ)))) <|
  .seq (callPR 2 "vg_mldsa_rej_ntt_poly" P.rejNtt
      [.buf (sP oSB 34), .buf (slot p k ((p.ℓ + 1) * (e / p.ℓ) + (e % p.ℓ + 1))), .buf (sP oSS 2048)])
    (.block accAnd)

/-- Row `r`. -/
def row (r : Nat) : Prog isa :=
  .seq (unpack P p k r) <|
  .seq (callP 2 "vg_mldsa_ntt" P.ntt [.buf (slot p k ((p.ℓ + 1) * r)), .buf (sP oSS 1024)])
    (seqR (sample P p k) (p.ℓ * r) p.ℓ)

/-- The matrix key. -/
def body : Prog isa :=
  .seq (start p k) <| .seq (seqR (row P p k) 0 p.k)
    (copyW 2 (sP oACC (4 * 2)) ⟨1, k.len p, 4 * 2⟩ 2)

/-- `vg_mldsa{44,65,87}_prepare_verifying_key_matrix` and `vg_mldsa{44,65,87}_prepare_signing_key_matrix`,
with the primitives `P`. -/
def prepare : Prog isa := leaf (body P p k)

end

end VG.Impl.MlDsa.X86.PreparedKey
