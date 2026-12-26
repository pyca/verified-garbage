module

public import VerifiedGarbage.Impl.MlDsa.AArch64.PreparedKey.Copy
public import VerifiedGarbage.Impl.MlDsa.AArch64.Verify.Verify
public import VerifiedGarbage.Impl.MlDsa.AArch64.Arith.Neon.Ntt

/-!
# ML-DSA on AArch64: `vg_mldsa*_prepare_verifying_key_matrix`, `vg_mldsa*_prepare_signing_key_matrix`

`prepare(key = x0, prepared = x1, scratch = x2)` writes the matrix key of the
encoded key to `prepared` (`Spec/MlDsa/MatrixKey.lean`). It works in `scratch`
as verification does (`Verify/Verify.lean`): it keeps `scratch` in `x26`, `key`
in `x25` and `prepared` in `x27`.

1. `Â` to `scratch`, from the first 32 bytes of the key, `ρ` (`matrix`); `x24` is 1 if every `RejNTTPoly` finished, and
   0 otherwise.
2. For each row `r`: the polynomial of the key that belongs to the row,
   `t₁[r] · 2ᵈ` or `t₀[r]`, decoded to just before row `r` of `Â` (over the last
   entry of the row before, which is copied already), its NTT, and then the
   `ℓ + 1` polynomials from there to the row's place in `prepared`.
3. The encoded key to `prepared`, and `x24` to the key's flag.

Every address and branch depends only on the pointers and on `ρ`.
-/

@[expose] public section

namespace VG.Impl.MlDsa.AArch64.PreparedKey
open VG VG.AArch64 VG.Spec.MlDsa VG.Impl.MlDsa.AArch64.Call
open VG.Impl.MlDsa.AArch64.KeyGen (Prims unpackT1At bitUnpackAt oP oSA oSS oT0 expAll pro epi)
open VG.Impl.MlKem.AArch64 (copy32)

section
variable (P : Prims) (p : Params) (k : KeyKind)

/-- The polynomial just before row `r` of `Â`. -/
abbrev tP (r : Nat) : Ptr := sc (3072 + 1024 * (p.ℓ * r))

/-- The 8 KiB of working space of the matrix's sampler. -/
def oRV : Nat := oP (p.k * p.ℓ + 2 + p.k + p.ℓ)

/-- `ρ` to the seed, and `Â`. -/
def matrix : Prog isa :=
  .seq (.block (copy32 .x25 0 .x26 oSA)) (expAll P p (oRV p))

/-- `t₁[r] · 2ᵈ` or `t₀[r]`, to just before row `r` of `Â`. -/
def unpack (r : Nat) : Prog isa :=
  match k with
  | .verifying => unpackT1At P (.x25, 32 + 320 * r) (tP p r)
  | .signing => bitUnpackAt P (.x25, oT0 p + 416 * r) 416 4095 4096 (tP p r)

/-- Its NTT, in canonical form. -/
def transform (r : Nat) : Prog isa :=
  callAt "vg_mldsa_ntt" Arith.Neon.ntt [(.x0, .ptr (tP p r)), (.x1, .ptr (sc oSS))]

/-- Where row `r` of the matrix key is. -/
abbrev outP (r : Nat) : Ptr := (.x27, matrixKeyRows (k.len p) + 1024 * ((p.ℓ + 1) * r))

/-- Row `r` of the matrix key. -/
def row (r : Nat) : Prog isa :=
  .seq (.seq (unpack P p k r) (transform p r)) (copy (outP p k r) (tP p r) (1024 * (p.ℓ + 1)))

/-- `scratch` to `x3` and `prepared` to `x2`, where the prologue takes them, and the prologue. -/
def enter : List Instr := .addImm .x .x3 .x2 0 :: .addImm .x .x2 .x1 0 :: pro

/-- The flag of the matrix key. -/
def setFlag : List Instr := [.str .x .x24 .x27 (k.len p)]

/-- `vg_mldsa*_prepare_verifying_key_matrix` or `vg_mldsa*_prepare_signing_key_matrix`. -/
def prepare : Prog isa :=
  .seq (.block enter) (.seq (matrix P p) (.seq (seqR (row P p k) 0 p.k)
    (.seq (copy (.x27, 0) (.x25, 0) (k.len p)) (.seq (.block (setFlag p k)) (.block epi)))))

end

end VG.Impl.MlDsa.AArch64.PreparedKey
