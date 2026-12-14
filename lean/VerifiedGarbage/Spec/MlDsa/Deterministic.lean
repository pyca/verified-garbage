module

public import VerifiedGarbage.Spec.MlDsa.Contract
public import VerifiedGarbage.Spec.MlDsa.PreparedKey

/-!
# ML-DSA deterministic signing of messages

**Trusted** (as every file in `Spec/`). `vg_mldsa*_sign_message_deterministic`
and `vg_mldsa*_sign_message_prepared_deterministic` are the deterministic
variant of `ML-DSA.Sign(sk, M, ctx)` (FIPS 204 Algorithm 2, line 5: "for the
optional deterministic variant, substitute `rnd ← {0}³²`"; §3.4): they are
`vg_mldsa*_sign_message` and `vg_mldsa*_sign_message_prepared` with the
randomness `rnd` fixed to 32 zero bytes (`deterministicRnd`), which the
verified code supplies itself, so that the caller does not choose it. The
results, the failures (a context string longer than 255 bytes returns 2
with `sig` unchanged; a loop that does not finish within `minBounds`
returns 0, see `Outcome`), the working space and what they may leak are
those of the hedged functions for that `rnd`. Nothing here changes the
existing contracts.
-/

@[expose] public section

namespace VG.Spec.MlDsa
open VG.Spec.Sha3 (bytesAt)

/-- The randomness of the deterministic variant of `ML-DSA.Sign`: the 32 zero
bytes `{0}³²` (FIPS 204 Algorithm 2, line 5). -/
def deterministicRnd : List Byte := List.replicate 32 0

/-! ## With an encoded private key -/

/-- `vg_mldsa*_sign_message_deterministic(sk: *const [u8; skLen], msg: *const u8, msg_len: usize, ctx: *const u8, ctx_len: usize, sig: *mut [u8; sigLen], scratch: *mut [u64; messageScratchWords]) -> u32`:
`signMessageSig` without `rnd`. `scratch` is working space. -/
def signMessageDeterministicSig (p : Params) : Sig where
  params := [("sk", .array false .u8 p.skLen), ("msg", .slice false .u8 "msg_len"),
    ("ctx", .slice false .u8 "ctx_len"), ("sig", .array true .u8 p.sigLen),
    ("scratch", .array true .u64 (messageScratchWords p))]
  ret := some .u32

/-- `signMessageContract` with `rnd` the 32 zero bytes (`deterministicRnd`):
with the private key at `sk`, the message `M` of `msg_len` bytes at `msg` and
the context string `ctx` of `ctx_len` bytes at `ctx`, returns 2 if `ctx` is
longer than 255 bytes (Algorithm 2, lines 1–3, return `⊥`), and leaves `sig`
as it was; otherwise writes the signature
`ML-DSA.Sign_internal(sk, M′, {0}³²)` (Algorithm 7) of the parameter set
`p`, for the formatted message `M′ = 0 ‖ |ctx| ‖ ctx ‖ M` (`formatMessage`,
Algorithm 2, line 10), to `sig`, and returns 1; or returns 0 (see
`Outcome`). May leak what `signMessageLeak` says for that `rnd`. -/
def signMessageDeterministicContract (p : Params) {M : ISA} (A : Abi M) (stack : Nat := 0) :
    Contract M :=
  (signMessageDeterministicSig p).contract A
    (post := fun sk msg msgLen ctx ctxLen sig _scratch m m' r =>
      match formatMessage (bytesAt m ctx ctxLen.toNat) (bytesAt m msg msgLen.toNat) with
      | none => r = 2 ∧ bytesAt m' sig p.sigLen = bytesAt m sig p.sigLen
      | some M' =>
        Outcome (fun b => signInternal p b (bytesAt m sk p.skLen) M' deterministicRnd) r
          (bytesAt m' sig p.sigLen))
    (writeArgs := true)
    (stack := stack)
    (leak := some fun sk msg msgLen ctx ctxLen _sig _scratch m =>
      signMessageLeak p (bytesAt m sk p.skLen) (bytesAt m msg msgLen.toNat)
        (bytesAt m ctx ctxLen.toNat) deterministicRnd)

/-! ## With a prepared private key -/

/-- `vg_mldsa*_sign_message_prepared_deterministic(sk: *const [u8; preparedSecretKeyBytes], msg: *const u8, msg_len: usize, ctx: *const u8, ctx_len: usize, sig: *mut [u8; sigLen], scratch: *mut [u64; messageScratchWords]) -> u32`:
`preparedSignMessageSig` without `rnd`. `scratch` is working space. -/
def preparedSignMessageDeterministicSig (p : Params) : Sig where
  params := [("sk", .array false .u8 (preparedSecretKeyBytes p)), ("msg", .slice false .u8 "msg_len"),
    ("ctx", .slice false .u8 "ctx_len"), ("sig", .array true .u8 p.sigLen),
    ("scratch", .array true .u64 (messageScratchWords p))]
  ret := some .u32

/-- `preparedSignMessageContract` with `rnd` the 32 zero bytes
(`deterministicRnd`): with a prepared private key at `sk` (a precondition),
`signMessageDeterministicContract` of its encoded key: the same result,
signature and permitted leakage. -/
def preparedSignMessageDeterministicContract (p : Params) {M : ISA} (A : Abi M)
    (stack : Nat := 0) : Contract M :=
  (preparedSignMessageDeterministicSig p).contract A
    (pre := fun sk _msg _msgLen _ctx _ctxLen _sig _scratch m => PreparedSecretKey p m sk)
    (post := fun sk msg msgLen ctx ctxLen sig _scratch m m' r =>
      match formatMessage (bytesAt m ctx ctxLen.toNat) (bytesAt m msg msgLen.toNat) with
      | none => r = 2 ∧ bytesAt m' sig p.sigLen = bytesAt m sig p.sigLen
      | some M' =>
        Outcome (fun b => signInternal p b (bytesAt m sk p.skLen) M' deterministicRnd) r
          (bytesAt m' sig p.sigLen))
    (writeArgs := true) (stack := stack)
    (leak := some fun sk msg msgLen ctx ctxLen _sig _scratch m =>
      signMessageLeak p (bytesAt m sk p.skLen) (bytesAt m msg msgLen.toNat)
        (bytesAt m ctx ctxLen.toNat) deterministicRnd)

/-! ## The functions -/

/-- `vg_<module>_sign_message_deterministic` for the parameter set `p` named `name`. -/
def signMessageDeterministicApi (p : Params) (module name : String) : Api where
  module := module
  name := s!"vg_{module}_sign_message_deterministic"
  sig := signMessageDeterministicSig p
  writeArgs := true
  contracts := some fun A stack => signMessageDeterministicContract p A stack
  summary := s!"{name} deterministic signing, the deterministic variant of \
    `ML-DSA.Sign(sk, M, ctx)` (FIPS 204 Algorithm 2) with `rnd ← {"{"}0}^32` (line 5): with the \
    private key `*sk`, the `msg_len` bytes of the message at `msg` and the `ctx_len` bytes of \
    the context string at `ctx`, writes the signature of the formatted message \
    `M′ = 0 ‖ ctx_len ‖ ctx ‖ M` (line 10), `ML-DSA.Sign_internal(sk, M′, {"{"}0}^32)` \
    (Algorithm 7), to `*sig`: what `vg_{module}_sign_message` writes with `*rnd` 32 zero \
    bytes. " ++ outcomeDoc ++ " " ++ contextDoc ++ ": `*sig` is then unchanged." ++ "\n\n\
    Contract: `VG.Spec.MlDsa.signMessageDeterministicContract`. Constant time but for `ρ` and \
    the rejection sampling: timing may depend on the pointers, on `msg_len` and `ctx_len`, on \
    `ρ` (the first 32 bytes of `*sk`), on the number of iterations of the signing loop, the \
    commitment hash of each and which validity check rejected it, and on the hint of the \
    signature (`signMessageLeak`), but not on anything else of the key, the message or the \
    context string."
  safety := [
    "`sk` must have been written by `" ++ s!"vg_{module}_keygen" ++ "`.",
    keyScratchSafety]

/-- `vg_<module>_sign_message_prepared_deterministic` for the parameter set `p` named `name`. -/
def preparedSignMessageDeterministicApi (p : Params) (module name : String) : Api where
  module := module
  name := s!"vg_{module}_sign_message_prepared_deterministic"
  sig := preparedSignMessageDeterministicSig p
  writeArgs := true
  contracts := some fun A stack => preparedSignMessageDeterministicContract p A stack
  summary := s!"{name} deterministic signing with a prepared private key: \
    `vg_{module}_sign_message_deterministic` (with its results, timing and leakage) of the \
    private key that `*sk` begins with.\n\n\
    Contract: `VG.Spec.MlDsa.preparedSignMessageDeterministicContract`."
  safety := [
    "`sk` must have been written by `" ++ s!"vg_{module}_prepare_signing_key" ++ "` from a \
      private key written by `" ++ s!"vg_{module}_keygen" ++ "`, and not changed since.",
    "`*sk` holds private key material, which the caller must destroy (FIPS 204 §3.6.3).",
    keyScratchSafety]

/-- `vg_mldsa44_sign_message_deterministic` on every target. -/
def signMessageDeterministic44Api : Api := signMessageDeterministicApi mlDsa44 "mldsa44" "ML-DSA-44"
/-- `vg_mldsa65_sign_message_deterministic` on every target. -/
def signMessageDeterministic65Api : Api := signMessageDeterministicApi mlDsa65 "mldsa65" "ML-DSA-65"
/-- `vg_mldsa87_sign_message_deterministic` on every target. -/
def signMessageDeterministic87Api : Api := signMessageDeterministicApi mlDsa87 "mldsa87" "ML-DSA-87"
/-- `vg_mldsa44_sign_message_prepared_deterministic` on every target. -/
def preparedSignMessageDeterministic44Api : Api :=
  preparedSignMessageDeterministicApi mlDsa44 "mldsa44" "ML-DSA-44"
/-- `vg_mldsa65_sign_message_prepared_deterministic` on every target. -/
def preparedSignMessageDeterministic65Api : Api :=
  preparedSignMessageDeterministicApi mlDsa65 "mldsa65" "ML-DSA-65"
/-- `vg_mldsa87_sign_message_prepared_deterministic` on every target. -/
def preparedSignMessageDeterministic87Api : Api :=
  preparedSignMessageDeterministicApi mlDsa87 "mldsa87" "ML-DSA-87"

end VG.Spec.MlDsa
