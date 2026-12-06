module

public import VerifiedGarbage.Spec.MlKem.Contract
public import VerifiedGarbage.Spec.MlKem.Contract1024
public import VerifiedGarbage.Spec.Zeroize

/-!
# ML-KEM: a decapsulation key that keeps its matrix `Â`, on every target

**Trusted** (as every file in `Spec/`). `ML-KEM.Decaps_internal(dk, c)`
(FIPS 203 Algorithm 18) re-encrypts the message it decrypts, and so samples
the matrix `Â` of the encapsulation key in `dk` again (Algorithm 14, lines
4–8), which `ML-KEM.KeyGen_internal(d, z)` sampled when it generated the key
(Algorithm 13, lines 3–7). `Â` depends on the public seed `ρ` alone. A key
that is generated and then used to decapsulate can keep it, from key
generation to decapsulation, rather than sample it twice:

* `vg_mlkem768_keygen_matrix` and `vg_mlkem1024_keygen_matrix` are
  `vg_mlkem768_keygen` and `vg_mlkem1024_keygen` with one more buffer,
  `matrix`, whose last 8 bytes, the flag, must be zero on entry. On success
  they leave it as it was, or write `Â` to it and set its flag to 1
  (`MatrixLeft`): an implementation chooses which, the same way every time
  (`keyGenMatrixOut` makes the bytes it leaves public).
* `vg_mlkem768_decaps_matrix` and `vg_mlkem1024_decaps_matrix` are
  `vg_mlkem768_decaps` and `vg_mlkem1024_decaps` with that buffer given:
  its flag zero, or 1 with `Â` before it (`MatrixGiven`, the
  precondition). The postcondition is that of `decaps`, the outputs of
  `ML-KEM.Decaps_internal(dk, c)`, which samples `Â` itself: so an
  implementation may use the matrix it is given in place of sampling it, and
  nothing else changes.

`Â` is written as its `k²` entries, row by row (`Â[0, 0]`, `Â[0, 1]`, …),
each as its 256 coefficients in order, each as 2 bytes, little-endian, of
its value (less than `q`): `512 k²` bytes (`matrixBytes`), then the 8 bytes
of the flag. The buffer is an array of `64 k² + 1` 64-bit words, so that its
entries are aligned as the working space's are.

`Â` is public, as `ρ` is: a function of it alone (Algorithm 7). The
functions may leak `ρ`, as `keygen` and `decaps` do, and `decaps_matrix`
also the bytes of `matrix` it is given (`Â`, and the flag: which of the two
it was given), and nothing else.
-/

@[expose] public section

namespace VG.Spec.MlKem

open Sha3 (bytesAt)

/-- The bytes of the matrix `Â` (its rows): its entries row by row, each as
its 256 coefficients, each as 2 bytes, little-endian, of its value. -/
def matrixBytes (A : List (List Poly)) : List Byte :=
  A.flatten.flatMap fun f => f.toList.flatMap fun x =>
    [BitVec.ofNat 8 (x.val % 256), BitVec.ofNat 8 (x.val / 256)]

/-- The number of bytes of `Â` for the parameter set `p`: `512 k²`. -/
def Params.matrixLen (p : Params) : Nat := 512 * p.k * p.k

/-- The 8 bytes of the flag that says the matrix is given: 1, as a 64-bit
little-endian word. -/
def matrixFlag : List Byte := [1, 0, 0, 0, 0, 0, 0, 0]

/-- The `512 k² + 8` bytes `B` of a `matrix` buffer hold `Â` sampled from
`ρ` (for some bound on `SampleNTT`'s loop), and the flag 1. -/
def MatrixOf (p : Params) (ρ B : List Byte) : Prop :=
  ∃ iters A, sampleMatrix p.k iters ρ = some A ∧ B = matrixBytes A ++ matrixFlag

/-- The flag of the bytes `B` of a `matrix` buffer, its last 8 bytes, is
zero. -/
def MatrixFlagZero (p : Params) (B : List Byte) : Prop :=
  B.drop p.matrixLen = List.replicate 8 0

/-- What `decaps_matrix` requires of its `matrix` buffer, whose bytes are
`B`, for the key of seed `ρ`: its flag is zero, or it holds `Â` and the flag
1 (`MatrixOf`). -/
def MatrixGiven (p : Params) (ρ B : List Byte) : Prop :=
  MatrixFlagZero p B ∨ MatrixOf p ρ B

/-- What `keygen_matrix` leaves in its `matrix` buffer on success, whose bytes
were `B` on entry and are `B'` on return, for the key of seed `ρ`: `B`, or
`Â` and the flag 1. -/
def MatrixLeft (p : Params) (ρ B B' : List Byte) : Prop :=
  B' = B ∨ MatrixOf p ρ B'

/-- `vg_mlkem*_keygen_matrix`'s signature, for the sizes of the parameter
set `p` and `scratchWords` words of working space: `keygen`'s with `matrix`
after `scratch`. -/
def keyGenMatrixSigOf (p : Params) (scratchWords : Nat) : Sig where
  params := [("seed", .array false .u8 64), ("ek", .array true .u8 p.ekLen),
    ("dk", .array true .u8 p.dkLen), ("scratch", .array true .u64 scratchWords),
    ("matrix", .array true .u64 (64 * p.k * p.k + 1))]
  ret := some .u32

/-- `vg_mlkem*_decaps_matrix`'s signature, for the sizes of the parameter set
`p` and `scratchWords` words of working space: `decaps`'s with `matrix`
after `scratch`. -/
def decapsMatrixSigOf (p : Params) (scratchWords : Nat) : Sig where
  params := [("dk", .array false .u8 p.dkLen), ("ct", .array false .u8 p.ctLen),
    ("key", .array true .u8 32), ("scratch", .array true .u64 scratchWords),
    ("matrix", .array false .u64 (64 * p.k * p.k + 1))]
  ret := some .u32

/-- `vg_mlkem768_keygen_matrix(seed: *const [u8; 64], ek: *mut [u8; 1184], dk: *mut [u8; 2400], scratch: *mut [u64; 4096], matrix: *mut [u64; 577]) -> u32`. -/
def keyGenMatrixSig : Sig := keyGenMatrixSigOf mlKem768 4096

/-- `keyGenContract`, with the 4616 bytes at `matrix`, whose flag (its last 8
bytes) must be zero on entry: on success, also leaves them as they were or
writes `Â` and the flag 1 there (`MatrixLeft`). -/
def keyGenMatrixContract {M : ISA} (A : Abi M) (stack : Nat := 0) : Contract M :=
  keyGenMatrixSig.contract A
    (pre := fun _seed _ek _dk _scratch matrix m => MatrixFlagZero mlKem768 (bytesAt m matrix 4616))
    (post := fun seed ek dk scratch matrix m m' r =>
      Outcome (fun iters => keyGenInternal mlKem768 iters (bytesAt m seed 32)
          (bytesAt m (seed + 32) 32)) r
        (bytesAt m' ek 1184, bytesAt m' dk 2400) ∧
      Zeroize.scrubbed m m' scratch 32768 ∧
      (r = 1 → MatrixLeft mlKem768 (keyGenRho mlKem768 (bytesAt m seed 32))
        (bytesAt m matrix 4616) (bytesAt m' matrix 4616)))
    (writeArgs := true)
    (stack := stack)
    (leak := some fun seed _ek _dk _scratch _matrix m =>
      leakRho (keyGenRho mlKem768 (bytesAt m seed 32)))

/-- Two runs of `vg_mlkem768_keygen_matrix` that agree on what is public and
on the bytes of `scratch` and `matrix` on entry leave the same bytes in
them. -/
def keyGenMatrixOut : PublicOut keyGenMatrixSig where
  given _ := fun _seed _ek _dk scratch matrix m =>
    Zeroize.left m scratch 32768 ++ Zeroize.left m matrix 4616
  out _ := fun _seed _ek _dk scratch matrix _m m' _r =>
    Zeroize.left m' scratch 32768 ++ Zeroize.left m' matrix 4616

/-- `vg_mlkem768_decaps_matrix(dk: *const [u8; 2400], ct: *const [u8; 1088], key: *mut [u8; 32], scratch: *mut [u64; 4096], matrix: *const [u64; 577]) -> u32`. -/
def decapsMatrixSig : Sig := decapsMatrixSigOf mlKem768 4096

/-- `decapsContract`, with the 4616 bytes at `matrix` given, which must hold
the flag zero, or `Â` of the key in `dk` and the flag 1 (`MatrixGiven`).
May also leak the bytes of `matrix` (`Â` and the flag, public). -/
def decapsMatrixContract {M : ISA} (A : Abi M) (stack : Nat := 0) : Contract M :=
  decapsMatrixSig.contract A
    (pre := fun dk _ct _key _scratch matrix m =>
      MatrixGiven mlKem768 (dkRho mlKem768 (bytesAt m dk 2400)) (bytesAt m matrix 4616))
    (post := fun dk ct key scratch _matrix m m' r =>
      Outcome (fun iters => decapsInternal mlKem768 iters (bytesAt m dk 2400) (bytesAt m ct 1088))
        r (bytesAt m' key 32) ∧
      Zeroize.scrubbed m m' scratch 32768)
    (writeArgs := true)
    (stack := stack)
    (leak := some fun dk _ct _key _scratch matrix m =>
      leakRho (dkRho mlKem768 (bytesAt m dk 2400)) ++ leakRho (bytesAt m matrix 4616))

/-- Two runs of `vg_mlkem768_decaps_matrix` that agree on what is public and
on the bytes of `scratch` on entry leave the same bytes in it. -/
def decapsMatrixOut : PublicOut decapsMatrixSig where
  given _ := fun _dk _ct _key scratch _matrix m => Zeroize.left m scratch 32768
  out _ := fun _dk _ct _key scratch _matrix _m m' _r => Zeroize.left m' scratch 32768

/-- What the documentation of `keygen_matrix` and `decaps_matrix` says of the
buffer `matrix`. -/
def matrixDoc (p : Params) : String :=
  s!"`*matrix` is `Â` (its {p.k * p.k} entries row by row, each as 256 coefficients of 2 bytes, \
    little-endian), then 8 bytes of flag, 1 if `Â` is there."

/-- `vg_mlkem*_keygen_matrix` of the parameter set `p` on every target, with
the signature `sig`, the contracts `contracts`, `keyGenMatrixContract` of
the namespace `ns`, and the public outputs `publicOut`. -/
def Params.keyGenMatrixApi (p : Params) (ns : String) (sig : Sig) (contracts : Contracts)
    (publicOut : PublicOut sig) : Api where
  module := p.module
  name := p.fn "keygen_matrix"
  sig := sig
  writeArgs := true
  contracts := some contracts
  publicOut := some publicOut
  summary := s!"{p.name} key generation from a seed, `ML-KEM.KeyGen_internal(d, z)` (FIPS 203 \
    Algorithm 16), as `{p.fn "keygen"}`, which may also keep the matrix `Â` it samples for \
    `{p.fn "decaps_matrix"}`: with `d` in bytes 0–31 of `*seed` and `z` in bytes 32–63, writes \
    the encapsulation key to `*ek` and the decapsulation key to `*dk`, and on success leaves \
    `*matrix` as it was or writes `Â` and the flag 1 to it. " ++ matrixDoc p ++ " " ++
    outcomeDoc ++ s!"\n\n\
    Contract: `{ns}.keyGenMatrixContract`. Constant time but for `ρ`: timing may depend on the \
    pointers and on `ρ` (the last 32 bytes of the encapsulation key), but not on anything else \
    of the seed or the keys."
  safety := [
    "`seed` must be random bytes from an approved RBG (FIPS 203 §3.3), or a seed so generated \
      before.",
    "The last 8 bytes of `*matrix` (its flag) must be zero.",
    scratchSafetyDoc]

/-- `vg_mlkem*_decaps_matrix` of the parameter set `p` on every target, with
the signature `sig`, the contracts `contracts`, `decapsMatrixContract` of
the namespace `ns`, and the public outputs `publicOut`. -/
def Params.decapsMatrixApi (p : Params) (ns : String) (sig : Sig) (contracts : Contracts)
    (publicOut : PublicOut sig) : Api where
  module := p.module
  name := p.fn "decaps_matrix"
  sig := sig
  writeArgs := true
  contracts := some contracts
  publicOut := some publicOut
  summary := s!"{p.name} decapsulation, `ML-KEM.Decaps_internal(dk, c)` (FIPS 203 Algorithm \
    18), as `{p.fn "decaps"}`, with the matrix `Â` of the key, if `{p.fn "keygen_matrix"}` \
    kept it, in `*matrix`: with the decapsulation key `*dk` and the ciphertext `*ct`, writes the \
    shared secret key to `*key`, which is the implicit rejection key `J(z ‖ c)` if the \
    ciphertext does not re-encrypt to itself. " ++ matrixDoc p ++ " " ++ outcomeDoc ++ s!"\n\n\
    Contract: `{ns}.decapsMatrixContract`. Constant time but for `ρ` and `*matrix`: timing may \
    depend on the pointers, on `ρ` (bytes {768 * p.k}–{768 * p.k + 31} of `*dk`) and on \
    `*matrix` (a function of `ρ`, and the flag), but not on anything else of the key, on the ciphertext, or on whether it \
    was rejected."
  safety := [
    s!"`dk` must have been written by `{p.fn "keygen_matrix"}` (so that it passes the checks of \
      FIPS 203 §7.3), and `*matrix` must be what it left there.",
    scratchSafetyDoc]

/-- `vg_mlkem768_keygen_matrix` on every target. -/
def keyGenMatrixApi : Api :=
  mlKem768.keyGenMatrixApi "VG.Spec.MlKem" keyGenMatrixSig (fun A stack => keyGenMatrixContract A stack)
    keyGenMatrixOut

/-- `vg_mlkem768_decaps_matrix` on every target. -/
def decapsMatrixApi : Api :=
  mlKem768.decapsMatrixApi "VG.Spec.MlKem" decapsMatrixSig (fun A stack => decapsMatrixContract A stack)
    decapsMatrixOut

end VG.Spec.MlKem

namespace VG.Spec.MlKem1024

open VG.Spec.MlKem
open Sha3 (bytesAt)

/-- `vg_mlkem1024_keygen_matrix(seed: *const [u8; 64], ek: *mut [u8; 1568], dk: *mut [u8; 3168], scratch: *mut [u64; 6144], matrix: *mut [u64; 1025]) -> u32`. -/
def keyGenMatrixSig : Sig := keyGenMatrixSigOf mlKem1024 6144

/-- `VG.Spec.MlKem.keyGenMatrixContract` for ML-KEM-1024: `keyGenContract`,
with the 8200 bytes at `matrix`, whose flag must be zero on entry: on
success, also leaves them as they were or writes `Â` and the flag 1 there. -/
def keyGenMatrixContract {M : ISA} (A : Abi M) (stack : Nat := 0) : Contract M :=
  keyGenMatrixSig.contract A
    (pre := fun _seed _ek _dk _scratch matrix m => MatrixFlagZero mlKem1024 (bytesAt m matrix 8200))
    (post := fun seed ek dk scratch matrix m m' r =>
      Outcome (fun iters => keyGenInternal mlKem1024 iters (bytesAt m seed 32)
          (bytesAt m (seed + 32) 32)) r
        (bytesAt m' ek 1568, bytesAt m' dk 3168) ∧
      Zeroize.scrubbed m m' scratch 49152 ∧
      (r = 1 → MatrixLeft mlKem1024 (keyGenRho mlKem1024 (bytesAt m seed 32))
        (bytesAt m matrix 8200) (bytesAt m' matrix 8200)))
    (writeArgs := true)
    (stack := stack)
    (leak := some fun seed _ek _dk _scratch _matrix m =>
      leakRho (keyGenRho mlKem1024 (bytesAt m seed 32)))

/-- Two runs of `vg_mlkem1024_keygen_matrix` that agree on what is public and
on the bytes of `scratch` and `matrix` on entry leave the same bytes in
them. -/
def keyGenMatrixOut : PublicOut keyGenMatrixSig where
  given _ := fun _seed _ek _dk scratch matrix m =>
    Zeroize.left m scratch 49152 ++ Zeroize.left m matrix 8200
  out _ := fun _seed _ek _dk scratch matrix _m m' _r =>
    Zeroize.left m' scratch 49152 ++ Zeroize.left m' matrix 8200

/-- `vg_mlkem1024_decaps_matrix(dk: *const [u8; 3168], ct: *const [u8; 1568], key: *mut [u8; 32], scratch: *mut [u64; 6144], matrix: *const [u64; 1025]) -> u32`. -/
def decapsMatrixSig : Sig := decapsMatrixSigOf mlKem1024 6144

/-- `VG.Spec.MlKem.decapsMatrixContract` for ML-KEM-1024: `decapsContract`,
with the 8200 bytes at `matrix` given, which must hold the flag zero, or `Â`
of the key in `dk` and the flag 1. May also leak the bytes of `matrix`. -/
def decapsMatrixContract {M : ISA} (A : Abi M) (stack : Nat := 0) : Contract M :=
  decapsMatrixSig.contract A
    (pre := fun dk _ct _key _scratch matrix m =>
      MatrixGiven mlKem1024 (dkRho mlKem1024 (bytesAt m dk 3168)) (bytesAt m matrix 8200))
    (post := fun dk ct key scratch _matrix m m' r =>
      Outcome (fun iters => decapsInternal mlKem1024 iters (bytesAt m dk 3168) (bytesAt m ct 1568))
        r (bytesAt m' key 32) ∧
      Zeroize.scrubbed m m' scratch 49152)
    (writeArgs := true)
    (stack := stack)
    (leak := some fun dk _ct _key _scratch matrix m =>
      leakRho (dkRho mlKem1024 (bytesAt m dk 3168)) ++ leakRho (bytesAt m matrix 8200))

/-- Two runs of `vg_mlkem1024_decaps_matrix` that agree on what is public and
on the bytes of `scratch` on entry leave the same bytes in it. -/
def decapsMatrixOut : PublicOut decapsMatrixSig where
  given _ := fun _dk _ct _key scratch _matrix m => Zeroize.left m scratch 49152
  out _ := fun _dk _ct _key scratch _matrix _m m' _r => Zeroize.left m' scratch 49152

/-- `vg_mlkem1024_keygen_matrix` on every target. -/
def keyGenMatrixApi : Api :=
  mlKem1024.keyGenMatrixApi "VG.Spec.MlKem1024" keyGenMatrixSig
    (fun A stack => keyGenMatrixContract A stack) keyGenMatrixOut

/-- `vg_mlkem1024_decaps_matrix` on every target. -/
def decapsMatrixApi : Api :=
  mlKem1024.decapsMatrixApi "VG.Spec.MlKem1024" decapsMatrixSig
    (fun A stack => decapsMatrixContract A stack) decapsMatrixOut

end VG.Spec.MlKem1024
