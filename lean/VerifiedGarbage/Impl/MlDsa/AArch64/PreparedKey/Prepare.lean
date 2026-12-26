module

public import VerifiedGarbage.Impl.MlDsa.AArch64.PreparedKey.Copy
public import VerifiedGarbage.Impl.MlDsa.AArch64.Verify.Verify
public import VerifiedGarbage.Impl.MlDsa.AArch64.Arith.Neon.Ntt

/-!
# ML-DSA on AArch64: `vg_mldsa*_prepare_verifying_key_matrix`, `vg_mldsa*_prepare_signing_key_matrix`

`prepare(key = x0, prepared = x1, scratch = x2)` writes the matrix key of the
encoded key to `prepared` (`Spec/MlDsa/MatrixKey.lean`). It keeps `scratch` in
`x26`, `key` in `x25` and `prepared` in `x27`, and makes every polynomial in
`prepared`: `scratch` holds only the seeds and the samplers' working space
(12 KiB in all).

1. `Â` to its place, from the first 32 bytes of the key, `ρ` (`matrix`), three
   entries at a time; `x24` is 1 if every `RejNTTPoly` finished, and 0
   otherwise. The sampler writes three polynomials next to each other, but the
   place before each row is that of the key's polynomial, so those that belong
   to the next row then move on by one (`move`).
2. For each row `r`, before its entries of `Â`: the polynomial of the key that
   belongs to the row, `t₁[r] · 2ᵈ` or `t₀[r]`, decoded, and its NTT.
3. The encoded key to `prepared`, and `x24` to the key's flag.

Every address and branch depends only on the pointers and on `ρ`.
-/

@[expose] public section

namespace VG.Impl.MlDsa.AArch64.PreparedKey
open VG VG.AArch64 VG.Spec.MlDsa VG.Impl.MlDsa.AArch64.Call
open VG.Impl.MlDsa.AArch64.KeyGen (Prims unpackT1At bitUnpackAt rejNttAt rej3At sampled mask3 copySeed oSA oSA4 oSS oT0 pro epi)
open VG.Impl.MlKem.AArch64 (copy32)

section
variable (P : Prims) (p : Params) (k : KeyKind)

/-- Where row `r` of the matrix key is. -/
abbrev outP (r : Nat) : Ptr := (.x27, matrixKeyRows (k.len p) + 1024 * ((p.ℓ + 1) * r))

/-- Where entry `e` of `Â`, `Â[e / ℓ, e % ℓ]`, is in the matrix key. -/
abbrev eP (e : Nat) : Ptr :=
  (.x27, matrixKeyRows (k.len p) + 1024 * ((p.ℓ + 1) * (e / p.ℓ) + (e % p.ℓ + 1)))

/-- The polynomial `j` polynomials after entry `e`, in memory. -/
abbrev nP (e j : Nat) : Ptr := (.x27, (eP p k e).2 + 1024 * j)

/-- The 8 KiB of working space of the matrix's sampler. -/
def oRV : Nat := 4096

/-- Entry `e + j` to its place, from where it is right after entry `e`: they differ if it
is in the next row. -/
def move (e j : Nat) : Prog isa :=
  if (e + j) / p.ℓ = e / p.ℓ then .block [] else copy (eP p k (e + j)) (nP p k e j) 1024

/-- Entries `e`, `e + 1` and `e + 2` of `Â`. -/
def sample3 (e : Nat) : Prog isa :=
  .seq (setIdx3 p.ℓ e)
    (.seq (.seq (rej3At P (sc oRV) (sc oSA4) (eP p k e)) (.seq (.block and24) (mask3 (eP p k e))))
      (.seq (move p k e 2) (move p k e 1)))

/-- Entry `e` of `Â`. -/
def sample1 (e : Nat) : Prog isa :=
  .seq (.block (setB (sc (oSA + 32)) (e % p.ℓ) ++ setB (sc (oSA + 33)) (e / p.ℓ)))
    (sampled (rejNttAt P (sc oSS) (sc oSA) (eP p k e)) (eP p k e))

/-- `ρ` to the seeds, and `Â`. -/
def matrix : Prog isa :=
  .seq (.block (copy32 .x25 0 .x26 oSA))
    (.seq (.block ((List.range 3).flatMap copySeed))
      (.seq (seqR (fun g => sample3 P p k (3 * g)) 0 (p.k * p.ℓ / 3))
        (seqR (sample1 P p k) (3 * (p.k * p.ℓ / 3)) (p.k * p.ℓ % 3))))

/-- `t₁[r] · 2ᵈ` or `t₀[r]`. -/
def unpack (r : Nat) : Prog isa :=
  match k with
  | .verifying => unpackT1At P (.x25, 32 + 320 * r) (outP p .verifying r)
  | .signing => bitUnpackAt P (.x25, oT0 p + 416 * r) 416 4095 4096 (outP p .signing r)

/-- Its NTT, in canonical form. -/
def transform (r : Nat) : Prog isa :=
  callAt "vg_mldsa_ntt" Arith.Neon.ntt [(.x0, .ptr (outP p k r)), (.x1, .ptr (sc oSS))]

/-- The polynomial of the key of row `r` of the matrix key. -/
def row (r : Nat) : Prog isa := .seq (unpack P p k r) (transform p k r)

/-- `scratch` to `x3` and `prepared` to `x2`, where the prologue takes them, and the prologue. -/
def enter : List Instr := .addImm .x .x3 .x2 0 :: .addImm .x .x2 .x1 0 :: pro

/-- The flag of the matrix key. -/
def setFlag : List Instr := [.str .x .x24 .x27 (k.len p)]

/-- `vg_mldsa*_prepare_verifying_key_matrix` or `vg_mldsa*_prepare_signing_key_matrix`. -/
def prepare : Prog isa :=
  .seq (.block enter) (.seq (matrix P p k) (.seq (seqR (row P p k) 0 p.k)
    (.seq (copy (.x27, 0) (.x25, 0) (k.len p)) (.seq (.block (setFlag p k)) (.block epi)))))

end

end VG.Impl.MlDsa.AArch64.PreparedKey
