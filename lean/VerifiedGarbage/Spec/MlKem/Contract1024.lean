module

public import VerifiedGarbage.Spec.MlKem.Contract
public import VerifiedGarbage.Spec.Zeroize

/-!
# ML-KEM-1024: the contracts, on every target

**Trusted** (as every file in `Spec/`). The contracts of ML-KEM-1024's
encapsulation key check and encapsulation, in terms of `Spec/MlKem.lean`,
for any target: `A` is the target's calling convention (key generation and
decapsulation: `Matrix.lean`).

They are those of ML-KEM-768 (`Spec/MlKem/Contract.lean`, whose notes all
apply here) for the parameter set `mlKem1024` (FIPS 203 Table 2: `k = 4`,
`η₁ = η₂ = 2`, `d_u = 11`, `d_v = 5`), with its sizes (Table 3): an
encapsulation key of 1568 bytes, a decapsulation key of 3168 bytes, and a
ciphertext of 1568 bytes. The same outcome (`Outcome`: 1, or 0 only if some
`SampleNTT` does not finish within `minIterations` iterations), the same leak
(`ρ`, the seed of `Â`, public in the encapsulation key, and nothing else: in
particular, not whether decapsulation rejected the ciphertext implicitly),
and the same keys: a decapsulation key is kept as the seed `d ‖ z` and
expanded by `vg_mlkem1024_keygen_matrix`, so there is no decapsulation key check.
Their documentation is that of `Contract.lean` (`Params.encapsApi`, …), for
`mlKem1024`.

The working space `scratch` is 35.5 KiB, for the 16 entries of `Â` (the
matrix is 4 × 4) besides what ML-KEM-768 needs, and on return each of its
bytes is unchanged or zero; which of them it zeroes reveals nothing
(`Zeroize.left`; `encapsOut`, …).
-/

@[expose] public section

namespace VG.Spec.MlKem1024

open Spec.MlKem
open Sha3 (bytesAt)

/-- `vg_mlkem1024_check_ek(ek: *const [u8; 1568]) -> u32`. -/
def checkEkSig : Sig where
  params := [("ek", .array false .u8 1568)]
  ret := some .u32

/-- Returns 1 if the 1568 bytes at `ek` pass the encapsulation key check of
§7.2 for ML-KEM-1024 (the modulus check: every integer they encode is less
than `q`), and 0 otherwise. Constant time. -/
def checkEkContract {M : ISA} (A : Abi M) (stack : Nat := 0) : Contract M :=
  checkEkSig.contract A
    (post := fun ek m _m' r => r = if ekCheck mlKem1024 (bytesAt m ek 1568) then 1 else 0)
    (stack := stack)

/-- `vg_mlkem1024_encaps(ek: *const [u8; 1568], m: *const [u8; 32], key: *mut [u8; 32], ct: *mut [u8; 1568], scratch: *mut [u64; 4544]) -> u32`.
`m` is the randomness; `scratch` is working space. -/
def encapsSig : Sig where
  params := [("ek", .array false .u8 1568), ("m", .array false .u8 32),
    ("key", .array true .u8 32), ("ct", .array true .u8 1568),
    ("scratch", .array true .u64 4544)]
  ret := some .u32

/-- With the encapsulation key at `ek` and the 32 bytes of randomness at
`m`: writes the shared secret key and the ciphertext of
`ML-KEM.Encaps_internal(ek, m)` (Algorithm 17) of ML-KEM-1024 to `key` and
`ct`, and returns 1; or returns 0 (see `Outcome`); and leaves each byte of
`scratch` unchanged or zero. May leak `ρ`, the seed of `Â` in `ek`. (The
contract holds for any `ek`; the standard requires it to have passed the
check of §7.2.) -/
def encapsContract {M : ISA} (A : Abi M) (stack : Nat := 0) : Contract M :=
  encapsSig.contract A
    (post := fun ek msg key ct scratch m m' r =>
      Outcome (fun iters => encapsInternal mlKem1024 iters (bytesAt m ek 1568) (bytesAt m msg 32))
        r (bytesAt m' key 32, bytesAt m' ct 1568) ∧
      Zeroize.scrubbed m m' scratch 36352)
    (writeArgs := true)
    (stack := stack)
    (leak := some fun ek _msg _key _ct _scratch m => leakRho (ekRho mlKem1024 (bytesAt m ek 1568)))

/-- Two runs of `vg_mlkem1024_encaps` that agree on what is public and on the bytes
of `scratch` on entry leave the same bytes in it. -/
def encapsOut : PublicOut encapsSig where
  given _ := fun _ek _msg _key _ct scratch m => Zeroize.left m scratch 36352
  out _ := fun _ek _msg _key _ct scratch _m m' _r => Zeroize.left m' scratch 36352

/-! ## The functions on every target -/

/-- `vg_mlkem1024_check_ek` on every target. -/
def checkEkApi : Api :=
  mlKem1024.checkEkApi "VG.Spec.MlKem1024" checkEkSig fun A stack => checkEkContract A stack

/-- `vg_mlkem1024_encaps` on every target. -/
def encapsApi : Api :=
  mlKem1024.encapsApi "VG.Spec.MlKem1024" encapsSig (fun A stack => encapsContract A stack) encapsOut

end VG.Spec.MlKem1024
