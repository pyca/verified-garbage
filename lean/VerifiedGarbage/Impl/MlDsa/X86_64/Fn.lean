module

public import VerifiedGarbage.Impl.Scrub.X86_64.Fn
public import VerifiedGarbage.Impl.Scrub.X86_64.Vclear
public import VerifiedGarbage.Impl.MlDsa.X86_64.KeyGen.Inst
public import VerifiedGarbage.Impl.MlDsa.X86_64.KeyGen.KeyGen
public import VerifiedGarbage.Impl.MlDsa.X86_64.Sign.Sign
public import VerifiedGarbage.Impl.MlDsa.X86_64.Verify.Verify
public import VerifiedGarbage.Impl.MlDsa.X86_64.Message
public import VerifiedGarbage.Impl.MlDsa.X86_64.PkTr
public import VerifiedGarbage.Impl.MlDsa.X86_64.PreparedKey
public import VerifiedGarbage.Impl.ForwardCall.X86_64
public import VerifiedGarbage.Impl.Frame.X86_64

/-! # ML-DSA on x86-64: the functions as emitted

Each function over an implementation of the polynomial arithmetic, then its
cleanup (`Impl.Scrub.X86_64.scrubAll v rb n`) at the level `v` of the
vector instructions of its code and the implementation's: every vector
register at that level and every caller-saved register but the `rb` bits of
the result cleared, and the `n` bytes of stack its frames and calls use
zeroed. The functions that call a body every variant shares clear the
vector registers by a call of one function that clears them
(`scrubAllCall`), which saves 160 bytes of code in each at the level `evex`.
-/

@[expose] public section

namespace VG.Impl.MlDsa.X86_64.Fn

open VG.X86_64
open VG.Impl.Scrub.X86_64 (VecLevel scrubAll scrubAllCall loopMin loopMinCold)
open VG.Impl.Frame.X86_64 (goFramed)

/-- `keyGen`'s code and cleanup, without its frame record. -/
def keyGen.body (n : String) (v : VecLevel) (B : Arith.Backend) (K : Impl.Sha3.X86_64.Stream.Callee)
    (p : Spec.MlDsa.Params) : Prog isa :=
  scrubAllCall v 32 (32 + KeyGen.frame p + 8) (KeyGen.entry n (KeyGen.primsWith B K) p)

/-- `Spec.MlDsa.keyGenApi p`'s function as emitted, over the arithmetic `B`
and the Keccak-f[1600] permutation `K`: it stores the addresses of their
functions and calls the code every variant shares, `n`. Its frame, its
call (8 bytes) and `n` (32) use 128, 136 and 144 bytes of stack for ML-DSA-44, -65 and -87. -/
def keyGen (n : String) (v : VecLevel) (B : Arith.Backend) (K : Impl.Sha3.X86_64.Stream.Callee)
    (p : Spec.MlDsa.Params) : Prog isa :=
  goFramed (keyGen.body n v B K p)

/-- `vg_mldsa*_pk_tr` with the permutation `c` as emitted, at the level of
`c`'s vector instructions. -/
def pkTr.body (c : Impl.Sha3.X86_64.Stream.Callee) (p : Spec.MlDsa.Params) : Prog isa :=
  scrubAllCall c.vec 0 32 (PkTr.pkTr c p)

/-- `pkTr.body` in a frame record of Go's shape (`goFramed`). -/
def pkTr (c : Impl.Sha3.X86_64.Stream.Callee) (p : Spec.MlDsa.Params) : Prog isa :=
  goFramed (pkTr.body c p)

/-- The signing over the functions `P`, called by their addresses
(`Sign.Prims.viaSlots`): a variant's entry (`Sign.signVia`) that stores
them and calls the body every variant shares, `b`. -/
def signShared (b : String) (P : Sign.Prims) (p : Spec.MlDsa.Params) : Prog isa :=
  Sign.signVia (P.aheadBit p.ℓ) (Sign.slotNames P p.ℓ) b (Sign.sign P p)

/-- `vg_mldsa*_sign` or `vg_mldsa*_sign_prepared_matrix` (by the form of the key, `key`) as
emitted, calling the signing over the functions `P` as `n`, whose body is `b`. -/
def signEntry.body (v : VecLevel) (n b : String) (P : Sign.Prims) (p : Spec.MlDsa.Params) (key : KeyForm) :
    Prog isa :=
  scrubAll v 32 200 (Sign.entry n (signShared b P p) key p)

/-- `signEntry.body` in a frame record of Go's shape (`goFramed`). -/
def signEntry (v : VecLevel) (n b : String) (P : Sign.Prims) (p : Spec.MlDsa.Params) (key : KeyForm) : Prog isa :=
  goFramed (signEntry.body v n b P p key)

/-- The fewest granules a loop of `signMessage`'s cleanup zeroes, for the
parameters `p`, the level `v` and the form of the key `key`:
`loopMinCold`, but `loopMin` for the variants that were more than 1% slower
with it (Benchmarks run 49358053940): ML-DSA-44's over AVX2 (level `avx`), `mldsa44_sign`
+1.70% and `mldsa44_sign_prepared` +1.52% on a Xeon Platinum 85xx
(`VG_CPU_FEATURES=avx,avx2,avx512f`); ML-DSA-65's over AVX2, `mldsa65_sign`
+1.01% on a Xeon 6975P (`avx,avx2,bmi1,bmi2,adx`); ML-DSA-87's over AVX-512
(level `evex`), `mldsa87_sign` +1.95% and `mldsa87_sign_prepared` +2.31% on a
Xeon 6973P (`avx,avx2,avx512bw,avx512f,avx512vl`); and ML-DSA-87's baseline
prepared one, `mldsa87_sign_prepared` +1.36% on an EPYC 7763 (`none`). -/
def signLm (p : Spec.MlDsa.Params) (v : VecLevel) (key : KeyForm) : Nat :=
  match p.k, v, key with
  | 4, .avx, _ => loopMin
  | 6, .avx, .encoded => loopMin
  | 8, .evex, _ => loopMin
  | 8, .sse, .matrix => loopMin
  | _, _, _ => loopMinCold

/-- The fewest granules a loop of `verifyMessage`'s cleanup zeroes:
`loopMinCold`, but `loopMin` for the variants that were more than 1% slower
with it (Benchmarks run 49358053940): ML-DSA-44's over AVX2, `mldsa44_verify` +2.08% and
`mldsa44_verify_prepared` +2.21% on a Xeon Platinum 85xx
(`avx,avx2,avx512f`); ML-DSA-87's over AVX-512, `mldsa87_verify` +1.16% and
`mldsa87_verify_prepared` +2.90% on a Xeon 6973P
(`avx,avx2,avx512bw,avx512f,avx512vl`). -/
def verifyLm (p : Spec.MlDsa.Params) (v : VecLevel) : Nat :=
  match p.k, v with
  | 4, .avx => loopMin
  | 8, .evex => loopMin
  | _, _ => loopMinCold

/-- `vg_mldsa*_sign_message` or `vg_mldsa*_sign_message_prepared_matrix` as emitted:
a call, which forwards its two stack arguments (`ForwardCall.X86_64.forwardG`),
of the message signing (`Message.signMessage`) as the internal function `d`,
which the deterministic functions call too (`Deterministic.signMessage`).
Its frame (24 bytes), its call (8) and `d` (272) use 304 bytes of stack. -/
def signMessage.body (v : VecLevel) (d n b : String) (P : Sign.Prims) (p : Spec.MlDsa.Params) (key : KeyForm) :
    Prog isa :=
  scrubAll v 32 304 (ForwardCall.X86_64.forwardG 24 16 2 d (Message.signMessage (.ofPrims P) n (signShared b P p) p key))
    (lm := signLm p v key)

/-- `signMessage.body` in a frame record of Go's shape (`goFramed`), whose 16
bytes put the stack arguments 16 bytes further from `rsp`, where the body's
copies read them (`ForwardCall.X86_64.forwardG 24 16`). -/
def signMessage (v : VecLevel) (d n b : String) (P : Sign.Prims) (p : Spec.MlDsa.Params) (key : KeyForm) :
    Prog isa :=
  goFramed (signMessage.body v d n b P p key)

/-- The verification over the functions `P`, called through slots: 104 bytes
above `rsp` on entry, which is where both the entry on `μ` (`verifyEntry`)
and the entry on messages (`verifyMessage`) leave them. Its code is the same
whatever they are. -/
def verifyShared (P : Verify.Prims) (p : Spec.MlDsa.Params) : Prog isa :=
  Verify.verify P p (Verify.slots 104)

/-- `vg_mldsa*_verify` or `vg_mldsa*_verify_prepared_matrix` as emitted: it calls `e`,
which every variant shares and which calls the verification `n`, with the
addresses of `P`'s functions from word 11 of its frame of 200 bytes. -/
def verifyEntry.body (e n : String) (v : VecLevel) (P : Verify.Prims) (p : Spec.MlDsa.Params) (key : KeyForm) :
    Prog isa :=
  scrubAllCall v 32 248 (ForwardCall.X86_64.forwardAt 200 11 (Verify.slotNames P p) e
    (Verify.entry n (verifyShared P p) key p))

/-- `verifyEntry.body` in a frame record of Go's shape (`goFramed`). -/
def verifyEntry (e n : String) (v : VecLevel) (P : Verify.Prims) (p : Spec.MlDsa.Params) (key : KeyForm) : Prog isa :=
  goFramed (verifyEntry.body e n v P p key)

/-- `vg_mldsa*_verify_message_cached` or `vg_mldsa*_verify_message_prepared_matrix`'s code and
cleanup, without its frame record: it calls `e`, which every variant shares and which calls the
verification `n`, with the addresses of `P`'s functions above its two stack arguments, in a frame of
136 bytes: they are 96 bytes above `rsp` where `e` hashes the message, and 104 in `n`. The stack
arguments sit 16 bytes higher than the ABI has them, above the record. -/
def verifyMessage.body (e n : String) (v : VecLevel) (P : Verify.Prims) (p : Spec.MlDsa.Params) (key : KeyForm) :
    Prog isa :=
  scrubAllCall v 32 384 (ForwardCall.X86_64.forwardSG 136 16 2 (Verify.slotNames P p) e
    (Message.verifyMessageCached (.ofVerify P) n (verifyShared P p) p key (Verify.slots 96))) (lm := verifyLm p v)

/-- `verifyMessage.body` in a frame record of Go's shape (`goFramed`). -/
def verifyMessage (e n : String) (v : VecLevel) (P : Verify.Prims) (p : Spec.MlDsa.Params) (key : KeyForm) :
    Prog isa :=
  goFramed (verifyMessage.body e n v P p key)

/-- `prepare`'s code and cleanup, without its frame record. -/
def prepare.body (n : String) (v : VecLevel) (P : Verify.Prims) (p : Spec.MlDsa.Params) (k : KeyKind) : Prog isa :=
  scrubAllCall v 0 64 (PreparedKey.entry n P p k)

/-- `vg_mldsa*_prepare_verifying_key_matrix` or `vg_mldsa*_prepare_signing_key_matrix` (by the
kind of the key, `k`) as emitted: it calls `n`, which every variant shares, with the addresses of
`P`'s functions in a frame of 24 bytes. The frame, its call (8) and `n` (32) use 64 bytes of stack. -/
def prepare (n : String) (v : VecLevel) (P : Verify.Prims) (p : Spec.MlDsa.Params) (k : KeyKind) : Prog isa :=
  goFramed (prepare.body n v P p k)

end VG.Impl.MlDsa.X86_64.Fn
