module

public import VerifiedGarbage.Spec.MlKem.Contract
public import VerifiedGarbage.Spec.MlKem.Contract1024
public import VerifiedGarbage.Spec.Zeroize

/-!
# ML-KEM: key generation and decapsulation, with a key that keeps its matrix `Â`, on every target

**Trusted** (as every file in `Spec/`). The contracts of ML-KEM-768's and
ML-KEM-1024's key generation and decapsulation, for any target, in terms
of `Spec/MlKem.lean`; the notes of `Contract.lean` (the outcome, the leak
of `ρ`, the working space) apply to them. `ML-KEM.Decaps_internal(dk, c)`
(FIPS 203 Algorithm 18) re-encrypts the message it decrypts, and so samples
the matrix `Â` of the encapsulation key in `dk` again (Algorithm 14, lines
4–8), which `ML-KEM.KeyGen_internal(d, z)` sampled when it generated the key
(Algorithm 13, lines 3–7). `Â` depends on the public seed `ρ` alone. A key
that is generated and then used to decapsulate can keep it, from key
generation to decapsulation, rather than sample it twice. It keeps it after
the key, in the same buffer: `dk` is followed by the matrix (`512 k²`
bytes) and 8 bytes of flag, `dkLen + 512 k² + 8` bytes in all
(`Params.dkMatrixLen`).

* `vg_mlkem768_keygen_matrix` and `vg_mlkem1024_keygen_matrix`, with the
  64 bytes `d ‖ z` at `seed`, write `ML-KEM.KeyGen_internal(d, z)`
  (Algorithm 16) to `ek` and to the first `dkLen` bytes of `dk`, whose flag
  must be zero on entry, and return 1, or return 0 (`Outcome`). On success
  they leave the rest of `dk` as it was, or write `Â` to it and set its flag
  to 1 (`MatrixLeft`): an implementation chooses which, the same way every
  time (`keyGenMatrixOut` makes the bytes it leaves public).
* `vg_mlkem768_decaps_matrix` and `vg_mlkem1024_decaps_matrix`, with the
  decapsulation key in the first `dkLen` bytes of `dk` and the ciphertext
  at `ct`, write the shared secret key `ML-KEM.Decaps_internal(dk, c)`
  (Algorithm 18) to `key` and return 1, or return 0 (`Outcome`). The matrix
  and flag after the key must be as key generation left them: the flag
  zero, or 1 with `Â` before it (`MatrixGiven`, the precondition). The
  postcondition is of the key alone, and `ML-KEM.Decaps_internal(dk, c)`
  samples `Â` itself: so an implementation may use the matrix it is given
  in place of sampling it, and nothing else changes.

Both leave each byte of `scratch` unchanged or zero (`Zeroize.scrubbed`).

`Â` is written as its `k²` entries, row by row (`Â[0, 0]`, `Â[0, 1]`, …),
each as its 256 coefficients in order, each as 2 bytes, little-endian, of
its value (less than `q`): `512 k²` bytes (`matrixBytes`), then the 8 bytes
of the flag.

`Â` is public, as `ρ` is: a function of it alone (Algorithm 7). The
functions may leak `ρ` (`Contract.lean`), and the bytes after
the key in `dk` on entry: `keygen_matrix`'s, which hold no secret (`Â`, or
what the caller left there), and `decaps_matrix`'s (`Â`, and which of the two
it was given); and nothing else.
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

/-- The number of bytes of the decapsulation key followed by its matrix and
flag, for the parameter set `p`: `dkLen + 512 k² + 8`. -/
def Params.dkMatrixLen (p : Params) : Nat := p.dkLen + p.matrixLen + 8

/-- The 8 bytes of the flag that says the matrix is given: 1, as a 64-bit
little-endian word. -/
def matrixFlag : List Byte := [1, 0, 0, 0, 0, 0, 0, 0]

/-- The `512 k² + 8` bytes `B` after a key hold `Â` sampled from
`ρ` (for some bound on `SampleNTT`'s loop), and the flag 1. -/
def MatrixOf (p : Params) (ρ B : List Byte) : Prop :=
  ∃ iters A, sampleMatrix p.k iters ρ = some A ∧ B = matrixBytes A ++ matrixFlag

/-- The flag of the `512 k² + 8` bytes `B` after a key, their last 8 bytes,
is zero. -/
def MatrixFlagZero (p : Params) (B : List Byte) : Prop :=
  B.drop p.matrixLen = List.replicate 8 0

/-- What `decaps_matrix` requires of the `512 k² + 8` bytes `B` after the
key of seed `ρ`: its flag is zero, or it holds `Â` and the flag
1 (`MatrixOf`). -/
def MatrixGiven (p : Params) (ρ B : List Byte) : Prop :=
  MatrixFlagZero p B ∨ MatrixOf p ρ B

/-- What `keygen_matrix` leaves in the `512 k² + 8` bytes after the key of
seed `ρ` on success, which were `B` on entry and are `B'` on return: `B`,
or `Â` and the flag 1. -/
def MatrixLeft (p : Params) (ρ B B' : List Byte) : Prop :=
  B' = B ∨ MatrixOf p ρ B'

/-- `vg_mlkem*_keygen_matrix`'s signature, for the sizes of the parameter
set `p` and `scratchWords` words of working space. `seed` holds `d ‖ z`;
`dk` is the key followed by the matrix and flag. -/
def keyGenMatrixSigOf (p : Params) (scratchWords : Nat) : Sig where
  params := [("seed", .array false .u8 64), ("ek", .array true .u8 p.ekLen),
    ("dk", .array true .u8 p.dkMatrixLen), ("scratch", .array true .u64 scratchWords)]
  ret := some .u32

/-- `vg_mlkem*_decaps_matrix`'s signature, for the sizes of the parameter set
`p` and `scratchWords` words of working space. `dk` is the key followed by
the matrix and flag. -/
def decapsMatrixSigOf (p : Params) (scratchWords : Nat) : Sig where
  params := [("dk", .array false .u8 p.dkMatrixLen), ("ct", .array false .u8 p.ctLen),
    ("key", .array true .u8 32), ("scratch", .array true .u64 scratchWords)]
  ret := some .u32

/-- `vg_mlkem768_keygen_matrix(seed: *const [u8; 64], ek: *mut [u8; 1184], dk: *mut [u8; 7016], scratch: *mut [u64; 4096]) -> u32`. -/
def keyGenMatrixSig : Sig := keyGenMatrixSigOf mlKem768 4096

/-- With the 64 bytes `d ‖ z` at `seed`, and the flag after the key in
`dk` (the last 8 of the 4616 bytes after its first 2400) zero: writes
`ML-KEM.KeyGen_internal(d, z)` (Algorithm 16) of ML-KEM-768 to `ek` and the
first 2400 bytes of `dk`, and returns 1; or returns 0 (see `Outcome`); on
success, also leaves the bytes after the key as they were or writes `Â`
and the flag 1 there (`MatrixLeft`); and leaves each byte of `scratch`
unchanged or zero. May leak `ρ`, the seed of `Â` in the encapsulation key,
and the bytes after the key as they were on entry. -/
def keyGenMatrixContract {M : ISA} (A : Abi M) (stack : Nat := 0) : Contract M :=
  keyGenMatrixSig.contract A
    (pre := fun _seed _ek dk _scratch m => MatrixFlagZero mlKem768 (bytesAt m (dk + 2400) 4616))
    (post := fun seed ek dk scratch m m' r =>
      Outcome (fun iters => keyGenInternal mlKem768 iters (bytesAt m seed 32)
          (bytesAt m (seed + 32) 32)) r
        (bytesAt m' ek 1184, bytesAt m' dk 2400) ∧
      Zeroize.scrubbed m m' scratch 32768 ∧
      (r = 1 → MatrixLeft mlKem768 (keyGenRho mlKem768 (bytesAt m seed 32))
        (bytesAt m (dk + 2400) 4616) (bytesAt m' (dk + 2400) 4616)))
    (writeArgs := true)
    (stack := stack)
    (leak := some fun seed _ek dk _scratch m =>
      leakRho (keyGenRho mlKem768 (bytesAt m seed 32)) ++ leakRho (bytesAt m (dk + 2400) 4616))

/-- Two runs of `vg_mlkem768_keygen_matrix` that agree on what is public and
on the bytes of `scratch` and those after the key in `dk` on entry leave the
same bytes in them. -/
def keyGenMatrixOut : PublicOut keyGenMatrixSig where
  given _ := fun _seed _ek dk scratch m =>
    Zeroize.left m scratch 32768 ++ Zeroize.left m (dk + 2400) 4616
  out _ := fun _seed _ek dk scratch _m m' _r =>
    Zeroize.left m' scratch 32768 ++ Zeroize.left m' (dk + 2400) 4616

/-- `vg_mlkem768_decaps_matrix(dk: *const [u8; 7016], ct: *const [u8; 1088], key: *mut [u8; 32], scratch: *mut [u64; 4096]) -> u32`. -/
def decapsMatrixSig : Sig := decapsMatrixSigOf mlKem768 4096

/-- With the decapsulation key in the first 2400 bytes of `dk`, the 4616
bytes after it holding the flag zero, or `Â` of the key and the flag 1
(`MatrixGiven`), and the ciphertext at `ct`: writes the shared secret key
`ML-KEM.Decaps_internal(dk, c)` (Algorithm 18) of ML-KEM-768 to `key`, and
returns 1; or returns 0 (see `Outcome`); and leaves each byte of `scratch`
unchanged or zero. May leak `ρ`, the seed of `Â` in the encapsulation key
in `dk`, and the bytes after the key (`Â` and the flag, public), and
nothing else: in particular, not whether the ciphertext was rejected
implicitly. -/
def decapsMatrixContract {M : ISA} (A : Abi M) (stack : Nat := 0) : Contract M :=
  decapsMatrixSig.contract A
    (pre := fun dk _ct _key _scratch m =>
      MatrixGiven mlKem768 (dkRho mlKem768 (bytesAt m dk 2400)) (bytesAt m (dk + 2400) 4616))
    (post := fun dk ct key scratch m m' r =>
      Outcome (fun iters => decapsInternal mlKem768 iters (bytesAt m dk 2400) (bytesAt m ct 1088))
        r (bytesAt m' key 32) ∧
      Zeroize.scrubbed m m' scratch 32768)
    (writeArgs := true)
    (stack := stack)
    (leak := some fun dk _ct _key _scratch m =>
      leakRho (dkRho mlKem768 (bytesAt m dk 2400)) ++ leakRho (bytesAt m (dk + 2400) 4616))

/-- Two runs of `vg_mlkem768_decaps_matrix` that agree on what is public and
on the bytes of `scratch` on entry leave the same bytes in it. -/
def decapsMatrixOut : PublicOut decapsMatrixSig where
  given _ := fun _dk _ct _key scratch m => Zeroize.left m scratch 32768
  out _ := fun _dk _ct _key scratch _m m' _r => Zeroize.left m' scratch 32768

/-- What the documentation of `keygen_matrix` and `decaps_matrix` says of the
bytes of `*dk` after the key. -/
def matrixDoc (p : Params) : String :=
  s!"`*dk` is the decapsulation key ({p.dkLen} bytes), then `Â` (its {p.k * p.k} entries row \
    by row, each as 256 coefficients of 2 bytes, little-endian), then 8 bytes of flag, 1 if `Â` \
    is there."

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
    Algorithm 16), which may also keep the matrix `Â` it samples for \
    `{p.fn "decaps_matrix"}`: with `d` in bytes 0–31 of `*seed` and `z` in bytes 32–63, writes \
    the encapsulation key to `*ek` and the decapsulation key to the first {p.dkLen} bytes of \
    `*dk`, and on success leaves the rest of `*dk` as it was or writes `Â` and the flag 1 to it. " ++ matrixDoc p ++ " " ++
    outcomeDoc ++ s!"\n\n\
    Contract: `{ns}.keyGenMatrixContract`. Constant time but for `ρ`: timing may depend on the \
    pointers and on `ρ` (the last 32 bytes of the encapsulation key), but not on anything else \
    of the seed or the keys."
  safety := [
    "`seed` must be random bytes from an approved RBG (FIPS 203 §3.3), or a seed so generated \
      before.",
    "The last 8 bytes of `*dk` (its flag) must be zero.",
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
    18), with the matrix `Â` of the key, if `{p.fn "keygen_matrix"}` \
    kept it, after the key in `*dk`: with the decapsulation key in the first {p.dkLen} bytes of \
    `*dk` and the ciphertext `*ct`, writes the \
    shared secret key to `*key`, which is the implicit rejection key `J(z ‖ c)` if the \
    ciphertext does not re-encrypt to itself. " ++ matrixDoc p ++ " " ++ outcomeDoc ++ s!"\n\n\
    Contract: `{ns}.decapsMatrixContract`. Constant time but for `ρ` and the matrix: timing \
    may depend on the pointers, on `ρ` (bytes {768 * p.k}–{768 * p.k + 31} of `*dk`) and on the \
    bytes of `*dk` after the key (`Â`, a function of `ρ`, and the flag), but not on anything \
    else of the key, on the ciphertext, or on whether it was rejected."
  safety := [
    s!"`dk` must have been written by `{p.fn "keygen_matrix"}` (so that it passes the checks of \
      FIPS 203 §7.3).",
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

/-- `vg_mlkem1024_keygen_matrix(seed: *const [u8; 64], ek: *mut [u8; 1568], dk: *mut [u8; 11368], scratch: *mut [u64; 6144]) -> u32`. -/
def keyGenMatrixSig : Sig := keyGenMatrixSigOf mlKem1024 6144

/-- With the 64 bytes `d ‖ z` at `seed`, and the flag after the key in
`dk` (the last 8 of the 8200 bytes after its first 3168) zero: writes
`ML-KEM.KeyGen_internal(d, z)` (Algorithm 16) of ML-KEM-1024 to `ek` and the
first 3168 bytes of `dk`, and returns 1; or returns 0 (see `Outcome`); on
success, also leaves the bytes after the key as they were or writes `Â`
and the flag 1 there (`MatrixLeft`); and leaves each byte of `scratch`
unchanged or zero. May leak `ρ`, the seed of `Â` in the encapsulation key,
and the bytes after the key as they were on entry. -/
def keyGenMatrixContract {M : ISA} (A : Abi M) (stack : Nat := 0) : Contract M :=
  keyGenMatrixSig.contract A
    (pre := fun _seed _ek dk _scratch m => MatrixFlagZero mlKem1024 (bytesAt m (dk + 3168) 8200))
    (post := fun seed ek dk scratch m m' r =>
      Outcome (fun iters => keyGenInternal mlKem1024 iters (bytesAt m seed 32)
          (bytesAt m (seed + 32) 32)) r
        (bytesAt m' ek 1568, bytesAt m' dk 3168) ∧
      Zeroize.scrubbed m m' scratch 49152 ∧
      (r = 1 → MatrixLeft mlKem1024 (keyGenRho mlKem1024 (bytesAt m seed 32))
        (bytesAt m (dk + 3168) 8200) (bytesAt m' (dk + 3168) 8200)))
    (writeArgs := true)
    (stack := stack)
    (leak := some fun seed _ek dk _scratch m =>
      leakRho (keyGenRho mlKem1024 (bytesAt m seed 32)) ++ leakRho (bytesAt m (dk + 3168) 8200))

/-- Two runs of `vg_mlkem1024_keygen_matrix` that agree on what is public and
on the bytes of `scratch` and those after the key in `dk` on entry leave the
same bytes in them. -/
def keyGenMatrixOut : PublicOut keyGenMatrixSig where
  given _ := fun _seed _ek dk scratch m =>
    Zeroize.left m scratch 49152 ++ Zeroize.left m (dk + 3168) 8200
  out _ := fun _seed _ek dk scratch _m m' _r =>
    Zeroize.left m' scratch 49152 ++ Zeroize.left m' (dk + 3168) 8200

/-- `vg_mlkem1024_decaps_matrix(dk: *const [u8; 11368], ct: *const [u8; 1568], key: *mut [u8; 32], scratch: *mut [u64; 6144]) -> u32`. -/
def decapsMatrixSig : Sig := decapsMatrixSigOf mlKem1024 6144

/-- With the decapsulation key in the first 3168 bytes of `dk`, the 8200
bytes after it holding the flag zero, or `Â` of the key and the flag 1
(`MatrixGiven`), and the ciphertext at `ct`: writes the shared secret key
`ML-KEM.Decaps_internal(dk, c)` (Algorithm 18) of ML-KEM-1024 to `key`, and
returns 1; or returns 0 (see `Outcome`); and leaves each byte of `scratch`
unchanged or zero. May leak `ρ`, the seed of `Â` in the encapsulation key
in `dk`, and the bytes after the key (`Â` and the flag, public), and
nothing else: in particular, not whether the ciphertext was rejected
implicitly. -/
def decapsMatrixContract {M : ISA} (A : Abi M) (stack : Nat := 0) : Contract M :=
  decapsMatrixSig.contract A
    (pre := fun dk _ct _key _scratch m =>
      MatrixGiven mlKem1024 (dkRho mlKem1024 (bytesAt m dk 3168)) (bytesAt m (dk + 3168) 8200))
    (post := fun dk ct key scratch m m' r =>
      Outcome (fun iters => decapsInternal mlKem1024 iters (bytesAt m dk 3168) (bytesAt m ct 1568))
        r (bytesAt m' key 32) ∧
      Zeroize.scrubbed m m' scratch 49152)
    (writeArgs := true)
    (stack := stack)
    (leak := some fun dk _ct _key _scratch m =>
      leakRho (dkRho mlKem1024 (bytesAt m dk 3168)) ++ leakRho (bytesAt m (dk + 3168) 8200))

/-- Two runs of `vg_mlkem1024_decaps_matrix` that agree on what is public and
on the bytes of `scratch` on entry leave the same bytes in it. -/
def decapsMatrixOut : PublicOut decapsMatrixSig where
  given _ := fun _dk _ct _key scratch m => Zeroize.left m scratch 49152
  out _ := fun _dk _ct _key scratch _m m' _r => Zeroize.left m' scratch 49152

/-- `vg_mlkem1024_keygen_matrix` on every target. -/
def keyGenMatrixApi : Api :=
  mlKem1024.keyGenMatrixApi "VG.Spec.MlKem1024" keyGenMatrixSig
    (fun A stack => keyGenMatrixContract A stack) keyGenMatrixOut

/-- `vg_mlkem1024_decaps_matrix` on every target. -/
def decapsMatrixApi : Api :=
  mlKem1024.decapsMatrixApi "VG.Spec.MlKem1024" decapsMatrixSig
    (fun A stack => decapsMatrixContract A stack) decapsMatrixOut

end VG.Spec.MlKem1024
