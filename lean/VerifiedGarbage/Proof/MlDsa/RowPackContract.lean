module

public import VerifiedGarbage.Proof.MlDsa.Contract

/-!
# ML-DSA: the contract of rounding and packing a row of key generation

Not trusted: the contract that the proofs of the internal function
`vg_mldsa_row_pack` (`Rust.Internal`), which only verified code calls, are of,
and that the proofs of its callers compose. Only the callers' contracts, in
`Spec/`, are trusted.
-/

@[expose] public section

namespace VG.Proof.MlDsa

open VG.Spec VG.Spec.MlDsa

/-- `vg_mldsa_row_pack(t: *const [u32; 256], s: *const [u32; 256], pk: *mut [u8; 320], sk: *mut [u8; 416])`. -/
def rowPackSig : Sig where
  params := [("t", .array false .u32 256), ("s", .array false .u32 256), ("pk", .array true .u8 320),
    ("sk", .array true .u8 416)]

/-- If the polynomials at `t` and `s` are reduced: of their sum, writes
`SimpleBitPack` of the `r₁` of `Power2Round` (Algorithm 35) of its
coefficients to `pk`, and `BitPack` of their `r₀` to `sk`: a row's `t₁` and
`t₀` in key generation (Algorithm 6). -/
def rowPackContract {M : ISA} (A : Abi M) (stack : Nat := 0) : Contract M :=
  rowPackSig.contract A
    (pre := fun t s _pk _sk m => Reduced m t ∧ Reduced m s)
    (post := fun t s pk sk m m' _ =>
      Spec.Sha3.bytesAt m' pk 320 = simpleBitPack ((add (polyAt m t) (polyAt m s)).map fun c => (power2Round c).1.toNat) 1023 ∧
        Spec.Sha3.bytesAt m' sk 416 = bitPack ((add (polyAt m t) (polyAt m s)).map fun c => (power2Round c).2) 4095 4096)
    (writeArgs := true)
    (stack := stack)

end VG.Proof.MlDsa
