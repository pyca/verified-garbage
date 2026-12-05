module

public import VerifiedGarbage.Proof.MlDsa.Contract

/-!
# ML-DSA: the contracts of computing and packing `w₁`

Not trusted: the contracts that the proofs of internal functions (`Rust.Internal`),
which only verified code calls, are of, and that the proofs of their callers
compose. Only the callers' contracts, in `Spec/`, are trusted.
-/

@[expose] public section

namespace VG.Proof.MlDsa

open VG.Spec VG.Spec.MlDsa

/-- The greatest `HighBits`, `(q - 1)/(2γ₂) - 1`. -/
def highMax (gamma2 : Nat) : Nat := (q - 1) / (2 * gamma2) - 1

/-- `vg_mldsa_high_pack(r: *const [u32; 256], gamma2: u32, out: *mut u8, len: usize)`. -/
def w1HighSig : Sig where
  params := [("r", .array false .u32 256), ("gamma2", .int .u32 true), ("out", .slice true .u8 "len")]

/-- If `γ₂` = `gamma2` is in `gamma2s`, the polynomial at `r` is reduced and `len`
is the length of its encoding: writes `SimpleBitPack(HighBits(r), (q - 1)/(2γ₂) - 1)`
(Algorithms 37 and 16) to `out`. -/
def w1HighContract {M : ISA} (A : Abi M) (stack : Nat := 0) : Contract M :=
  w1HighSig.contract A
    (pre := fun r gamma2 _out len m => gamma2.toNat ∈ gamma2s ∧ len.toNat = 32 * bitlen (highMax gamma2.toNat) ∧ Reduced m r)
    (post := fun r gamma2 out len m m' _ =>
      Spec.Sha3.bytesAt m' out len.toNat =
        simpleBitPack ((polyAt m r).map fun c => (highBits gamma2.toNat c).toNat) (highMax gamma2.toNat))
    (writeArgs := true)
    (stack := stack)

/-- `vg_mldsa_use_hint_pack(h: *const [u32; 256], r: *const [u32; 256], gamma2: u32, out: *mut u8, len: usize)`. -/
def w1HintSig : Sig where
  params := [("h", .array false .u32 256), ("r", .array false .u32 256), ("gamma2", .int .u32 true), ("out", .slice true .u8 "len")]

/-- As `w1HighContract`, for `UseHint(h, r)` (Algorithm 40), if each coefficient at `h` is 0 or 1. -/
def w1HintContract {M : ISA} (A : Abi M) (stack : Nat := 0) : Contract M :=
  w1HintSig.contract A
    (pre := fun h r gamma2 _out len m => gamma2.toNat ∈ gamma2s ∧ len.toNat = 32 * bitlen (highMax gamma2.toNat) ∧ Reduced m r ∧
      ∀ i < n, (coeffAt m h i).toNat ≤ 1)
    (post := fun h r gamma2 out len m m' _ =>
      Spec.Sha3.bytesAt m' out len.toNat =
        simpleBitPack (Vector.zipWith (fun hj rj => (useHint gamma2.toNat hj rj).toNat)
          ((hintAt m h 1).headD (Vector.replicate n false)) (polyAt m r)) (highMax gamma2.toNat))
    (writeArgs := true)
    (stack := stack)

end VG.Proof.MlDsa
