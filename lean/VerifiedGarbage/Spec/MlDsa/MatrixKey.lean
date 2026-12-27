module

public import VerifiedGarbage.Spec.MlDsa.CachedVerify
public import VerifiedGarbage.Spec.MlDsa.Deterministic

/-!
# ML-DSA with prepared keys that keep the matrix `Â`

**Trusted** (as every file in `Spec/`). For keys that sign or verify many
messages: the functions of `Contract.lean`, `CachedVerify.lean` and
`Deterministic.lean` with a prepared key in place of the encoded key, which
may also hold what they otherwise compute from the key on every call: the
matrix `Â = ExpandA(ρ)` (FIPS 204 Algorithm 7, line 5, and Algorithm 8, line
5), which is most of the time of a verification and depends on the public seed
`ρ` alone, and polynomials of the key in NTT form.

A matrix key (`MatrixKey`) is the encoded key, 8 bytes of flag, and room for
`k` rows, each of `ℓ + 1` polynomials: polynomial `r` of the key in NTT form
(`NTT(t₁[r] · 2^d)` for a public key, `preparedPublicPolys`; `NTT(t₀[r])` for a
private key, `secretT0Polys`), then row `r` of `Â`. The flag is 1 if the rows are there,
and 0 if they are not, their bytes then unspecified: only a key whose `Â` could not
be sampled within the least bounds that Appendix C allows (`minBounds`) has the flag 0,
and for such a key signing and verifying may fail. The rows begin at the
first multiple of 64 bytes after the flag (`matrixKeyRows`), so that in a key
aligned to 64 bytes each polynomial is too. A matrix key is an array of `u64`,
of which the encoded key is the first bytes: on a target whose loads fault
unless aligned (RISC-V, `Abi.alignsBufs`), it is then aligned to 8 bytes, and
an implementation can read the polynomials where they are.

`vg_mldsa*_prepare_verifying_key_matrix` and
`vg_mldsa*_prepare_signing_key_matrix` write such a key. They write the flag 0
only if a `RejNTTPoly` does not finish within `minBounds`, so that the functions
that take a key with the flag 0 need not sample `Â` again: they may fail at once,
as the functions on the encoded key may. Their contracts are those of
the functions on the encoded key: the same results, failures and permitted
leakage, and the flag, which is public (`prepareSecretKeyMatrixOut`), so that
an implementation may branch on it. The postconditions are of the encoded key
alone, and the algorithms they state sample `Â` themselves: so an
implementation may use the rows it is given, and nothing else changes.

The preparing functions take little working space (`prepareScratchWords`): the
matrix is made in the matrix key. Signing takes less than with the encoded key
(`matrixScratchWords`): with rows, it reads `Â` there, and without them, no
signature is asked of it.
-/

@[expose] public section

namespace VG.Spec.MlDsa
open VG.Spec.Sha3 (bytesAt)

/-! ## Matrix keys -/

/-- Where the rows of a matrix key begin, for an encoded key of `len` bytes: the
first multiple of 64 that leaves 8 bytes for the flag after the encoded key. -/
def matrixKeyRows (len : Nat) : Nat := (len + 8 + 63) / 64 * 64

/-- The size of a matrix key, in 8-byte words, for an encoded key of `len` bytes: up to
its rows, and `k` rows of `ℓ + 1` polynomials of `256` `u32` coefficients. -/
def matrixKeyWords (p : Params) (len : Nat) : Nat := matrixKeyRows len / 8 + 4 * n * (p.k * (p.ℓ + 1)) / 8

/-- The size of a matrix key, in bytes, for an encoded key of `len` bytes. -/
def matrixKeyBytes (p : Params) (len : Nat) : Nat := matrixKeyWords p len * 8

/-- The flag of the matrix key at `key`, whose encoded key has `len` bytes: the
native (little-endian) `u64` after the encoded key. -/
def matrixKeyFlag (len : Nat) (m : Mem) (key : Addr) : BitVec 64 :=
  m.readW (key + BitVec.ofNat 64 len) 64

/-- The polynomial `f` of `T_q` is stored at `p` as `[u32; 256]`:
coefficient `i` is the native (little-endian) `u32` at `p + 4i`, its
representative in `[0, q)`. -/
def PolyStored (m : Mem) (p : Addr) (f : Poly) : Prop :=
  ∀ i (h : i < n), (m.readW (p + BitVec.ofNat 64 (4 * i)) 32).toNat = (f[i]'h).val

/-- The rows at `rows` hold the polynomials `ts` (`k` of them) and the matrix `Â`
of the seed `ρ`: row `r` is `ts[r]`, then `Â[r, 0], …, Â[r, ℓ - 1]`. `RejNTTPoly`'s
loops finish within `maxBounds`, the bounds that the leakage of signing is stated
for (`signLeak`): where they do not, signing may leak `ρ` only, and so could not
use the rows. -/
def MatrixRows (p : Params) (ρ : List Byte) (ts : List Poly) (m : Mem) (rows : Addr) : Prop :=
  ∃ Â, expandA p maxBounds ρ = some Â ∧ ∀ r < p.k,
    PolyStored m (rows + BitVec.ofNat 64 (4 * n * ((p.ℓ + 1) * r))) ts[r]! ∧
    ∀ s < p.ℓ, PolyStored m (rows + BitVec.ofNat 64 (4 * n * ((p.ℓ + 1) * r + 1 + s))) Â[r]![s]!

/-- What a matrix key at `key` has after its encoded key of `len` bytes, with the
seed `ρ`, for the polynomials `ts`: the flag 1 and the rows, or the flag 0, if
`ExpandA(ρ)` does not finish within `minBounds`. -/
def MatrixKey (p : Params) (len : Nat) (ρ : List Byte) (ts : List Poly) (m : Mem) (key : Addr) : Prop :=
  matrixKeyFlag len m key = 0 ∧ expandA p minBounds ρ = none ∨
    matrixKeyFlag len m key = 1 ∧ MatrixRows p ρ ts m (key + BitVec.ofNat 64 (matrixKeyRows len))

/-- The size of a public matrix key, in 8-byte words. -/
def matrixPublicKeyWords (p : Params) : Nat := matrixKeyWords p p.pkLen

/-- The size of a private matrix key, in 8-byte words. -/
def matrixSecretKeyWords (p : Params) : Nat := matrixKeyWords p p.skLen

/-- The size of a public matrix key, in bytes. -/
def matrixPublicKeyBytes (p : Params) : Nat := matrixKeyBytes p p.pkLen

/-- The size of a private matrix key, in bytes. -/
def matrixSecretKeyBytes (p : Params) : Nat := matrixKeyBytes p p.skLen

/-- The polynomials a public matrix key holds: `NTT(t₁ · 2^d)` (FIPS 204
Algorithm 8, line 9), for the `k` polynomials `t₁` of the public key `pk`. -/
def preparedPublicPolys (p : Params) (pk : List Byte) : List Poly :=
  (pkDecode p pk).2.map fun t => ntt (t.map fun c => ofInt (c * 2 ^ d : Nat))

/-- The `matrixPublicKeyBytes p` bytes at `key` are a public matrix key: the
encoded public key `pk`, then the flag and rows of its `ρ` (FIPS 204 Algorithm
8, line 1) and of the polynomials `NTT(t₁ · 2^d)` (`preparedPublicPolys`). -/
def MatrixPublicKey (p : Params) (m : Mem) (key : Addr) : Prop :=
  let pk := bytesAt m key p.pkLen
  MatrixKey p p.pkLen (pkDecode p pk).1 (preparedPublicPolys p pk) m key

/-- The polynomials `t̂₀ = NTT(t₀)` (FIPS 204 Algorithm 7, line 4) of the private
key `sk`. -/
def secretT0Polys (p : Params) (sk : List Byte) : List Poly :=
  let (_, _, _, _, _, t0) := skDecode p sk
  t0.map fun t => ntt (toRq t)

/-- The `matrixSecretKeyBytes p` bytes at `key` are a private matrix key: the
encoded private key `sk`, then the flag and rows of its `ρ` (FIPS 204 Algorithm
7, line 1) and of the polynomials `NTT(t₀)` (`secretT0Polys`). -/
def MatrixSecretKey (p : Params) (m : Mem) (key : Addr) : Prop :=
  let sk := bytesAt m key p.skLen
  MatrixKey p p.skLen (skDecode p sk).1 (secretT0Polys p sk) m key

/-- What the flag of the matrix key at `key`, whose encoded key has `len` bytes,
leaks. -/
def matrixKeyLeak (len : Nat) (m : Mem) (key : Addr) : List Nat := [(matrixKeyFlag len m key).toNat]

/-! ## Preparing keys -/

/-- `vg_mldsa*_prepare_verifying_key_matrix(pk: *const [u8; pkLen],
prepared: *mut [u64; matrixPublicKeyWords], scratch: *mut [u64; prepareScratchWords])`.
`scratch` is working space. -/
def preparePublicKeyMatrixSig (p : Params) : Sig where
  params := [("pk", .array false .u8 p.pkLen),
    ("prepared", .array true .u64 (matrixPublicKeyWords p)),
    ("scratch", .array true .u64 prepareScratchWords)]

/-- With the public key at `pk`, writes a matrix key of it to `prepared`: the
encoded key, then its flag and rows (`MatrixPublicKey`). May leak the public
key. -/
def preparePublicKeyMatrixContract (p : Params) {M : ISA} (A : Abi M)
    (stack : Nat := 0) : Contract M :=
  (preparePublicKeyMatrixSig p).contract A
    (post := fun pk prepared _scratch m m' _ =>
      bytesAt m' prepared p.pkLen = bytesAt m pk p.pkLen ∧ MatrixPublicKey p m' prepared)
    (writeArgs := true) (stack := stack)
    (leak := some fun pk _prepared _scratch m => leakBytes (bytesAt m pk p.pkLen))

/-- `vg_mldsa*_prepare_signing_key_matrix(sk: *const [u8; skLen],
prepared: *mut [u64; matrixSecretKeyWords], scratch: *mut [u64; prepareScratchWords])`.
`scratch` is working space. -/
def prepareSecretKeyMatrixSig (p : Params) : Sig where
  params := [("sk", .array false .u8 p.skLen),
    ("prepared", .array true .u64 (matrixSecretKeyWords p)),
    ("scratch", .array true .u64 prepareScratchWords)]

/-- With the private key at `sk`, writes a matrix key of it to `prepared`: the
encoded key, then its flag and rows (`MatrixSecretKey`). May leak `ρ`, the seed
of `Â` in the public key, for any bytes at `sk`. -/
def prepareSecretKeyMatrixContract (p : Params) {M : ISA} (A : Abi M)
    (stack : Nat := 0) : Contract M :=
  (prepareSecretKeyMatrixSig p).contract A
    (post := fun sk prepared _scratch m m' _ =>
      bytesAt m' prepared p.skLen = bytesAt m sk p.skLen ∧ MatrixSecretKey p m' prepared)
    (writeArgs := true) (stack := stack)
    (leak := some fun sk _prepared _scratch m =>
      leakBytes (skDecode p (bytesAt m sk p.skLen)).1)

/-- Two runs of `vg_mldsa*_prepare_signing_key_matrix` that agree on what is
public write the same flag. -/
def prepareSecretKeyMatrixOut (p : Params) : PublicOut (prepareSecretKeyMatrixSig p) where
  out _ := fun _sk prepared _scratch _m m' _r => matrixKeyLeak p.skLen m' prepared

/-- The size of the working space of verification with a matrix key, in `u64`s: 27 KiB, for every parameter
set. -/
def matrixVerifyScratchWords : Nat := 128 * 27

/-- The size of the working space of the external verification functions with a matrix key, in `u64`s:
`matrixVerifyScratchWords` and 1 KiB (`128` of them) more. -/
def matrixVerifyMessageScratchWords : Nat := matrixVerifyScratchWords + 128

/-! ## Signing and verifying with matrix keys -/

/-- Signing an external 64-byte `μ` with a private matrix key, explicit
32-byte randomness and `matrixScratchWords p` words of working space. -/
def matrixSignSig (p : Params) : Sig where
  params := [("sk", .array false .u64 (matrixSecretKeyWords p)), ("mu", .array false .u8 64),
    ("rnd", .array false .u8 32), ("sig", .array true .u8 p.sigLen),
    ("scratch", .array true .u64 (matrixScratchWords p))]
  ret := some .u32

/-- `signContract` of the encoded key a private matrix key begins with. -/
def matrixSignContract (p : Params) {M : ISA} (A : Abi M)
    (stack : Nat := 0) : Contract M :=
  (matrixSignSig p).contract A
    (pre := fun sk _mu _rnd _sig _scratch m => MatrixSecretKey p m sk)
    (post := fun sk mu rnd sig _scratch m m' r =>
      Outcome (fun b => signMu p b (bytesAt m sk p.skLen) (bytesAt m mu 64) (bytesAt m rnd 32)) r
        (bytesAt m' sig p.sigLen))
    (writeArgs := true) (stack := stack)
    (leak := some fun sk mu rnd _sig _scratch m =>
      matrixKeyLeak p.skLen m sk ++ signLeak p (bytesAt m sk p.skLen) (bytesAt m mu 64) (bytesAt m rnd 32))

/-- Two runs of `vg_mldsa*_sign_prepared_matrix` that agree on what is public
and on the bytes of `scratch` on entry leave the same bytes in it: what
signing leaves there is public. -/
def matrixSignScratchOut (p : Params) : PublicOut (matrixSignSig p) where
  given _ := fun _sk _mu _rnd _sig scratch m => Zeroize.left m scratch (8 * matrixScratchWords p)
  out _ := fun _sk _mu _rnd _sig scratch _m m' _r => Zeroize.left m' scratch (8 * matrixScratchWords p)

/-- Verifying an external 64-byte `μ` with a public matrix key and
`matrixVerifyScratchWords` words of working space. -/
def matrixVerifySig (p : Params) : Sig where
  params := [("pk", .array false .u64 (matrixPublicKeyWords p)), ("mu", .array false .u8 64),
    ("sig", .array false .u8 p.sigLen), ("scratch", .array true .u64 matrixVerifyScratchWords)]
  ret := some .u32

/-- `verifyContract` of the encoded key a public matrix key begins with. -/
def matrixVerifyContract (p : Params) {M : ISA} (A : Abi M)
    (stack : Nat := 0) : Contract M :=
  (matrixVerifySig p).contract A
    (pre := fun pk _mu _sig _scratch m => MatrixPublicKey p m pk)
    (post := fun pk mu sig _scratch m _m' r =>
      let v := fun b => verifyMu p b (bytesAt m pk p.pkLen) (bytesAt m mu 64) (bytesAt m sig p.sigLen)
      (r = 1 ∧ ∃ b, v b = some true) ∨ (r = 0 ∧ v minBounds ≠ some true))
    (writeArgs := true) (stack := stack)
    (leak := some fun pk mu sig _scratch m =>
      matrixKeyLeak p.pkLen m pk ++
        leakBytes (bytesAt m pk p.pkLen ++ bytesAt m mu 64 ++ bytesAt m sig p.sigLen))

/-- `vg_mldsa*_sign_message_prepared_matrix(sk: *const [u64; matrixSecretKeyWords],
msg: *const u8, msg_len: usize, ctx: *const u8, ctx_len: usize,
rnd: *const [u8; 32], sig: *mut [u8; sigLen],
scratch: *mut [u64; matrixMessageScratchWords]) -> u32`: `signMessageSig` with a
private matrix key. -/
def matrixSignMessageSig (p : Params) : Sig where
  params := [("sk", .array false .u64 (matrixSecretKeyWords p)), ("msg", .slice false .u8 "msg_len"),
    ("ctx", .slice false .u8 "ctx_len"), ("rnd", .array false .u8 32),
    ("sig", .array true .u8 p.sigLen), ("scratch", .array true .u64 (matrixMessageScratchWords p))]
  ret := some .u32

/-- With a private matrix key at `sk` (a precondition), `signMessageContract`
of its encoded key: the same result, signature and permitted
leakage, and the flag. -/
def matrixSignMessageContract (p : Params) {M : ISA} (A : Abi M)
    (stack : Nat := 0) : Contract M :=
  (matrixSignMessageSig p).contract A
    (pre := fun sk _msg _msgLen _ctx _ctxLen _rnd _sig _scratch m => MatrixSecretKey p m sk)
    (post := fun sk msg msgLen ctx ctxLen rnd sig _scratch m m' r =>
      match formatMessage (bytesAt m ctx ctxLen.toNat) (bytesAt m msg msgLen.toNat) with
      | none => r = 2 ∧ bytesAt m' sig p.sigLen = bytesAt m sig p.sigLen
      | some M' =>
        Outcome (fun b => signInternal p b (bytesAt m sk p.skLen) M' (bytesAt m rnd 32)) r
          (bytesAt m' sig p.sigLen))
    (writeArgs := true) (stack := stack)
    (leak := some fun sk msg msgLen ctx ctxLen rnd _sig _scratch m =>
      matrixKeyLeak p.skLen m sk ++ signMessageLeak p (bytesAt m sk p.skLen) (bytesAt m msg msgLen.toNat)
        (bytesAt m ctx ctxLen.toNat) (bytesAt m rnd 32))

/-- Two runs of `vg_mldsa*_sign_message_prepared_matrix` that agree on what is
public and on the bytes of `scratch` on entry leave the same bytes in it: what
signing leaves there is public. -/
def matrixSignMessageScratchOut (p : Params) : PublicOut (matrixSignMessageSig p) where
  given _ := fun _sk _msg _msgLen _ctx _ctxLen _rnd _sig scratch m =>
    Zeroize.left m scratch (8 * matrixMessageScratchWords p)
  out _ := fun _sk _msg _msgLen _ctx _ctxLen _rnd _sig scratch _m m' _r =>
    Zeroize.left m' scratch (8 * matrixMessageScratchWords p)

/-- `vg_mldsa*_verify_message_prepared_matrix(pk: *const [u64; matrixPublicKeyWords],
msg: *const u8, msg_len: usize, ctx: *const u8, ctx_len: usize,
sig: *const [u8; sigLen], scratch: *mut [u64; matrixVerifyMessageScratchWords],
tr: *const [u8; 64]) -> u32`: `verifyMessageCachedSig` with a public matrix
key. -/
def matrixVerifyMessageSig (p : Params) : Sig where
  params := [("pk", .array false .u64 (matrixPublicKeyWords p)), ("msg", .slice false .u8 "msg_len"),
    ("ctx", .slice false .u8 "ctx_len"), ("sig", .array false .u8 p.sigLen),
    ("scratch", .array true .u64 matrixVerifyMessageScratchWords), ("tr", .array false .u8 64)]
  ret := some .u32

/-- With a public matrix key at `pk` and `tr = H(pk, 64)` of its encoded key
at `tr` (preconditions), `verifyMessageCachedContract` of its encoded key: the
same result and permitted leakage, and the flag. -/
def matrixVerifyMessageContract (p : Params) {M : ISA} (A : Abi M)
    (stack : Nat := 0) : Contract M :=
  (matrixVerifyMessageSig p).contract A
    (pre := fun pk _msg _msgLen _ctx _ctxLen _sig _scratch tr m =>
      MatrixPublicKey p m pk ∧ bytesAt m tr 64 = pkTr (bytesAt m pk p.pkLen))
    (post := fun pk msg msgLen ctx ctxLen sig _scratch _tr m _m' r =>
      match formatMessage (bytesAt m ctx ctxLen.toNat) (bytesAt m msg msgLen.toNat) with
      | none => r = 2
      | some M' =>
        let v := fun b => verifyInternal p b (bytesAt m pk p.pkLen) M' (bytesAt m sig p.sigLen)
        (r = 1 ∧ ∃ b, v b = some true) ∨ (r = 0 ∧ v minBounds ≠ some true))
    (writeArgs := true) (stack := stack)
    (leak := some fun pk msg msgLen ctx ctxLen sig _scratch _tr m =>
      matrixKeyLeak p.pkLen m pk ++ leakBytes (bytesAt m pk p.pkLen ++ bytesAt m msg msgLen.toNat ++
        bytesAt m ctx ctxLen.toNat ++ bytesAt m sig p.sigLen))

/-- `vg_mldsa*_sign_message_prepared_deterministic_matrix(sk: *const [u64; matrixSecretKeyWords],
msg: *const u8, msg_len: usize, ctx: *const u8, ctx_len: usize, sig: *mut [u8; sigLen],
scratch: *mut [u64; matrixMessageScratchWords]) -> u32`:
`matrixSignMessageSig` without `rnd`. `scratch` is working space. -/
def matrixSignMessageDeterministicSig (p : Params) : Sig where
  params := [("sk", .array false .u64 (matrixSecretKeyWords p)), ("msg", .slice false .u8 "msg_len"),
    ("ctx", .slice false .u8 "ctx_len"), ("sig", .array true .u8 p.sigLen),
    ("scratch", .array true .u64 (matrixMessageScratchWords p))]
  ret := some .u32

/-- `matrixSignMessageContract` with `rnd` the 32 zero bytes
(`deterministicRnd`): with a private matrix key at `sk` (a precondition),
`signMessageDeterministicContract` of its encoded key: the same result,
signature and permitted leakage, and the flag. -/
def matrixSignMessageDeterministicContract (p : Params) {M : ISA} (A : Abi M)
    (stack : Nat := 0) : Contract M :=
  (matrixSignMessageDeterministicSig p).contract A
    (pre := fun sk _msg _msgLen _ctx _ctxLen _sig _scratch m => MatrixSecretKey p m sk)
    (post := fun sk msg msgLen ctx ctxLen sig _scratch m m' r =>
      match formatMessage (bytesAt m ctx ctxLen.toNat) (bytesAt m msg msgLen.toNat) with
      | none => r = 2 ∧ bytesAt m' sig p.sigLen = bytesAt m sig p.sigLen
      | some M' =>
        Outcome (fun b => signInternal p b (bytesAt m sk p.skLen) M' deterministicRnd) r
          (bytesAt m' sig p.sigLen))
    (writeArgs := true) (stack := stack)
    (leak := some fun sk msg msgLen ctx ctxLen _sig _scratch m =>
      matrixKeyLeak p.skLen m sk ++ signMessageLeak p (bytesAt m sk p.skLen) (bytesAt m msg msgLen.toNat)
        (bytesAt m ctx ctxLen.toNat) deterministicRnd)

/-- Two runs of `vg_mldsa*_sign_message_deterministic_prepared_matrix` that
agree on what is public and on the bytes of `scratch` on entry leave the same
bytes in it: what signing leaves there is public. -/
def matrixSignMessageDeterministicScratchOut (p : Params) : PublicOut (matrixSignMessageDeterministicSig p) where
  given _ := fun _sk _msg _msgLen _ctx _ctxLen _sig scratch m =>
    Zeroize.left m scratch (8 * matrixMessageScratchWords p)
  out _ := fun _sk _msg _msgLen _ctx _ctxLen _sig scratch _m m' _r =>
    Zeroize.left m' scratch (8 * matrixMessageScratchWords p)

/-! ## The functions -/

/-- What the documentation says of a matrix key whose encoded key has `len` bytes. -/
def matrixKeyDoc (p : Params) (len : Nat) (poly : String) : String :=
  s!"the key ({len} bytes), 8 bytes of flag, and from byte {matrixKeyRows len}, if the flag is 1, \
    {p.k} rows of {p.ℓ + 1} polynomials of 256 `u32` coefficients: `{poly}`, then row `r` of the \
    matrix `Â` (FIPS 204 Algorithm 32). The flag is 0 if `Â` could not be sampled within the bounds \
    of FIPS 204 Appendix C"

/-- `vg_<module>_prepare_verifying_key_matrix` for the parameter set `p` named `name`. -/
def preparePublicKeyMatrixApi (p : Params) (module name : String) : Api where
  module := module
  name := s!"vg_{module}_prepare_verifying_key_matrix"
  sig := preparePublicKeyMatrixSig p
  writeArgs := true
  contracts := some fun A stack => preparePublicKeyMatrixContract p A stack
  summary := s!"{name} public-key preparation, with the matrix: with the public key `*pk`, writes \
    to `*prepared`, for `vg_{module}_verify_prepared_matrix` and \
    `vg_{module}_verify_message_prepared_matrix`, " ++
    matrixKeyDoc p p.pkLen "NTT(t₁[r] · 2^d)" ++ s!".\n\n\
    Contract: `VG.Spec.MlDsa.preparePublicKeyMatrixContract`. Timing may depend on the pointers \
    and the public key."
  safety := [keyScratchSafety]

/-- `vg_<module>_prepare_signing_key_matrix` for the parameter set `p` named `name`. -/
def prepareSecretKeyMatrixApi (p : Params) (module name : String) : Api where
  module := module
  name := s!"vg_{module}_prepare_signing_key_matrix"
  sig := prepareSecretKeyMatrixSig p
  writeArgs := true
  contracts := some fun A stack => prepareSecretKeyMatrixContract p A stack
  publicOut := some (prepareSecretKeyMatrixOut p)
  summary := s!"{name} private-key preparation, with the matrix: with the private key `*sk`, \
    writes to `*prepared`, for `vg_{module}_sign_prepared_matrix`, \
    `vg_{module}_sign_message_prepared_matrix` and \
    `vg_{module}_sign_message_prepared_deterministic_matrix`, " ++
    matrixKeyDoc p p.skLen "NTT(t₀[r])" ++ s!".\n\n\
    Contract: `VG.Spec.MlDsa.prepareSecretKeyMatrixContract`. Constant time but for `ρ`: timing \
    may depend on the pointers and on `ρ` (the first 32 bytes of `*sk`), but not on anything else \
    of the key."
  safety := [
    "`*prepared` holds private key material, which the caller must destroy (FIPS 204 §3.6.3).",
    keyScratchSafety]

/-- `vg_<module>_sign_message_prepared_matrix` for the parameter set `p` named `name`. -/
def matrixSignMessageApi (p : Params) (module name : String) : Api where
  module := module
  name := s!"vg_{module}_sign_message_prepared_matrix"
  sig := matrixSignMessageSig p
  writeArgs := true
  contracts := some fun A stack => matrixSignMessageContract p A stack
  publicOut := some (matrixSignMessageScratchOut p)
  summary := s!"{name} signing with a private matrix key: `vg_{module}_sign_message` (with \
    its results and leakage, and the flag's) of the private key that `*sk` begins with.\n\n\
    Contract: `VG.Spec.MlDsa.matrixSignMessageContract`."
  safety := [
    "`sk` must have been written by `" ++ s!"vg_{module}_prepare_signing_key_matrix" ++ "` from a \
      private key written by `" ++ s!"vg_{module}_keygen" ++ "`, and not changed since.",
    "`*sk` holds private key material, which the caller must destroy (FIPS 204 §3.6.3).",
    "`rnd` must be fresh random bytes (FIPS 204 §3.6.1), or 32 zero bytes for deterministic \
      signing.",
    signScratchSafety]

/-- `vg_<module>_verify_message_prepared_matrix` for the parameter set `p` named `name`. -/
def matrixVerifyMessageApi (p : Params) (module name : String) : Api where
  module := module
  name := s!"vg_{module}_verify_message_prepared_matrix"
  sig := matrixVerifyMessageSig p
  writeArgs := true
  contracts := some fun A stack => matrixVerifyMessageContract p A stack
  summary := s!"{name} verification with a public matrix key: \
    `vg_{module}_verify_message_cached` (with its results and leakage, and the flag's) of the public \
    key that `*pk` begins with.\n\n\
    Contract: `VG.Spec.MlDsa.matrixVerifyMessageContract`."
  safety := [
    "`pk` must have been written by `" ++ s!"vg_{module}_prepare_verifying_key_matrix" ++ "`, and not \
      changed since.",
    "`*tr` must equal SHAKE256 of the public key that `*pk` begins with, 64 bytes.",
    keyScratchSafety]

/-- `vg_<module>_sign_prepared_matrix` for the parameter set `p` named `name`. -/
def matrixSignApi (p : Params) (module name : String) : Api where
  module := module
  name := s!"vg_{module}_sign_prepared_matrix"
  sig := matrixSignSig p
  writeArgs := true
  contracts := some fun A stack => matrixSignContract p A stack
  publicOut := some (matrixSignScratchOut p)
  summary := s!"{name} signing of an external 64-byte message representative `*mu` \
    with a private matrix key: `vg_{module}_sign` (with its results and leakage, and the flag's) \
    of the private key that `*sk` begins with.\n\n\
    Contract: `VG.Spec.MlDsa.matrixSignContract`."
  safety := [
    "`sk` must have been written by `" ++ s!"vg_{module}_prepare_signing_key_matrix" ++ "` from a \
      private key written by `" ++ s!"vg_{module}_keygen" ++ "`, and not changed since.",
    "`*sk` holds private key material, which the caller must destroy (FIPS 204 §3.6.3).",
    "`rnd` must be fresh random bytes (FIPS 204 §3.6.1), or 32 zero bytes for deterministic \
      signing.",
    signScratchSafety]

/-- `vg_<module>_verify_prepared_matrix` for the parameter set `p` named `name`. -/
def matrixVerifyApi (p : Params) (module name : String) : Api where
  module := module
  name := s!"vg_{module}_verify_prepared_matrix"
  sig := matrixVerifySig p
  writeArgs := true
  contracts := some fun A stack => matrixVerifyContract p A stack
  summary := s!"{name} verification of an external 64-byte message representative \
    `*mu` with a public matrix key: `vg_{module}_verify` (with its results and leakage, and the \
    flag's) of the public key that `*pk` begins with.\n\n\
    Contract: `VG.Spec.MlDsa.matrixVerifyContract`."
  safety := [
    "`pk` must have been written by `" ++ s!"vg_{module}_prepare_verifying_key_matrix" ++ "`, and not \
      changed since.",
    keyScratchSafety]

/-- `vg_<module>_sign_message_prepared_deterministic_matrix` for the parameter set `p` named `name`. -/
def matrixSignMessageDeterministicApi (p : Params) (module name : String) : Api where
  module := module
  name := s!"vg_{module}_sign_message_prepared_deterministic_matrix"
  sig := matrixSignMessageDeterministicSig p
  writeArgs := true
  contracts := some fun A stack => matrixSignMessageDeterministicContract p A stack
  publicOut := some (matrixSignMessageDeterministicScratchOut p)
  summary := s!"{name} deterministic signing with a private matrix key: \
    `vg_{module}_sign_message_deterministic` (with its results and leakage, and the flag's) of the \
    private key that `*sk` begins with.\n\n\
    Contract: `VG.Spec.MlDsa.matrixSignMessageDeterministicContract`."
  safety := [
    "`sk` must have been written by `" ++ s!"vg_{module}_prepare_signing_key_matrix" ++ "` from a \
      private key written by `" ++ s!"vg_{module}_keygen" ++ "`, and not changed since.",
    "`*sk` holds private key material, which the caller must destroy (FIPS 204 §3.6.3).",
    signScratchSafety]

/-- `vg_mldsa44_prepare_verifying_key_matrix` on every target. -/
def preparePublicKeyMatrix44Api : Api := preparePublicKeyMatrixApi mlDsa44 "mldsa44" "ML-DSA-44"
/-- `vg_mldsa65_prepare_verifying_key_matrix` on every target. -/
def preparePublicKeyMatrix65Api : Api := preparePublicKeyMatrixApi mlDsa65 "mldsa65" "ML-DSA-65"
/-- `vg_mldsa87_prepare_verifying_key_matrix` on every target. -/
def preparePublicKeyMatrix87Api : Api := preparePublicKeyMatrixApi mlDsa87 "mldsa87" "ML-DSA-87"
/-- `vg_mldsa44_prepare_signing_key_matrix` on every target. -/
def prepareSecretKeyMatrix44Api : Api := prepareSecretKeyMatrixApi mlDsa44 "mldsa44" "ML-DSA-44"
/-- `vg_mldsa65_prepare_signing_key_matrix` on every target. -/
def prepareSecretKeyMatrix65Api : Api := prepareSecretKeyMatrixApi mlDsa65 "mldsa65" "ML-DSA-65"
/-- `vg_mldsa87_prepare_signing_key_matrix` on every target. -/
def prepareSecretKeyMatrix87Api : Api := prepareSecretKeyMatrixApi mlDsa87 "mldsa87" "ML-DSA-87"
/-- `vg_mldsa44_sign_prepared_matrix` on every target. -/
def matrixSign44Api : Api := matrixSignApi mlDsa44 "mldsa44" "ML-DSA-44"
/-- `vg_mldsa65_sign_prepared_matrix` on every target. -/
def matrixSign65Api : Api := matrixSignApi mlDsa65 "mldsa65" "ML-DSA-65"
/-- `vg_mldsa87_sign_prepared_matrix` on every target. -/
def matrixSign87Api : Api := matrixSignApi mlDsa87 "mldsa87" "ML-DSA-87"
/-- `vg_mldsa44_verify_prepared_matrix` on every target. -/
def matrixVerify44Api : Api := matrixVerifyApi mlDsa44 "mldsa44" "ML-DSA-44"
/-- `vg_mldsa65_verify_prepared_matrix` on every target. -/
def matrixVerify65Api : Api := matrixVerifyApi mlDsa65 "mldsa65" "ML-DSA-65"
/-- `vg_mldsa87_verify_prepared_matrix` on every target. -/
def matrixVerify87Api : Api := matrixVerifyApi mlDsa87 "mldsa87" "ML-DSA-87"
/-- `vg_mldsa44_sign_message_prepared_matrix` on every target. -/
def matrixSignMessage44Api : Api := matrixSignMessageApi mlDsa44 "mldsa44" "ML-DSA-44"
/-- `vg_mldsa65_sign_message_prepared_matrix` on every target. -/
def matrixSignMessage65Api : Api := matrixSignMessageApi mlDsa65 "mldsa65" "ML-DSA-65"
/-- `vg_mldsa87_sign_message_prepared_matrix` on every target. -/
def matrixSignMessage87Api : Api := matrixSignMessageApi mlDsa87 "mldsa87" "ML-DSA-87"
/-- `vg_mldsa44_sign_message_prepared_deterministic_matrix` on every target. -/
def matrixSignMessageDeterministic44Api : Api :=
  matrixSignMessageDeterministicApi mlDsa44 "mldsa44" "ML-DSA-44"
/-- `vg_mldsa65_sign_message_prepared_deterministic_matrix` on every target. -/
def matrixSignMessageDeterministic65Api : Api :=
  matrixSignMessageDeterministicApi mlDsa65 "mldsa65" "ML-DSA-65"
/-- `vg_mldsa87_sign_message_prepared_deterministic_matrix` on every target. -/
def matrixSignMessageDeterministic87Api : Api :=
  matrixSignMessageDeterministicApi mlDsa87 "mldsa87" "ML-DSA-87"
/-- `vg_mldsa44_verify_message_prepared_matrix` on every target. -/
def matrixVerifyMessage44Api : Api := matrixVerifyMessageApi mlDsa44 "mldsa44" "ML-DSA-44"
/-- `vg_mldsa65_verify_message_prepared_matrix` on every target. -/
def matrixVerifyMessage65Api : Api := matrixVerifyMessageApi mlDsa65 "mldsa65" "ML-DSA-65"
/-- `vg_mldsa87_verify_message_prepared_matrix` on every target. -/
def matrixVerifyMessage87Api : Api := matrixVerifyMessageApi mlDsa87 "mldsa87" "ML-DSA-87"

end VG.Spec.MlDsa
