module

public import VerifiedGarbage.Impl.Scrub.X86_64.Fn
public import VerifiedGarbage.Impl.Scrub.X86_64.ClearAll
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
cleanup at the level `v` of the vector instructions of its code and the
implementation's: every vector register at that level and every caller-saved
register but the `rb` bits of the result cleared, and the stack its frames
and calls use zeroed. The functions share one copy of the cleanup for each
level and size (`Impl.Scrub.X86_64.scrubAllShared v rb n`), which zeroes as
much as the function that uses the most needs: 216 bytes, shared with ML-KEM
and SLH-DSA, or 384 for verification and for signing messages.
-/

@[expose] public section

namespace VG.Impl.MlDsa.X86_64.Fn

open VG.X86_64
open VG.Impl.Scrub.X86_64 (VecLevel scrubAllShared)
open VG.Impl.Frame.X86_64 (goFramed)

/-- `Spec.MlDsa.keyGenApi p`'s function as emitted, over the arithmetic `B`
and the Keccak-f[1600] permutation `K`: it stores the addresses of their
functions and calls the code every variant shares, `n`. Its frame, its
call (8 bytes) and `n` (32) use 128, 136 and 144 bytes of stack for ML-DSA-44, -65 and -87. -/
def keyGen (n : String) (v : VecLevel) (B : Arith.Backend) (K : Impl.Sha3.X86_64.Stream.Callee)
    (p : Spec.MlDsa.Params) : Prog isa :=
  goFramed (scrubAllShared v 32 216 (KeyGen.entry n (KeyGen.primsWith B K) p))

/-- `vg_mldsa*_pk_tr` with the permutation `c` as emitted, at the level of
`c`'s vector instructions. -/
def pkTr (c : Impl.Sha3.X86_64.Stream.Callee) (p : Spec.MlDsa.Params) : Prog isa :=
  goFramed (scrubAllShared c.vec 0 216 (PkTr.pkTr c p))

/-- The signing over the functions `P`, called by their addresses
(`Sign.Prims.viaSlots`): a variant's entry (`Sign.signVia`) that stores
them and calls the body every variant shares, `b`. -/
def signShared (b : String) (P : Sign.Prims) (p : Spec.MlDsa.Params) : Prog isa :=
  Sign.signVia (P.aheadBit p.ℓ) (Sign.slotNames P p.ℓ) b (Sign.sign P p)

/-- `vg_mldsa*_sign` or `vg_mldsa*_sign_prepared_matrix` (by the form of the key, `key`) as
emitted, calling the signing over the functions `P` as `n`, whose body is `b`. -/
def signEntry (v : VecLevel) (n b : String) (P : Sign.Prims) (p : Spec.MlDsa.Params) (key : KeyForm) : Prog isa :=
  goFramed (scrubAllShared v 32 216 (Sign.entry n (signShared b P p) key p))

/-- `vg_mldsa*_sign_message` or `vg_mldsa*_sign_message_prepared_matrix` as emitted:
a call, which forwards its two stack arguments (`ForwardCall.X86_64.forwardG`),
of the message signing (`Message.signMessage`) as the internal function `d`,
which the deterministic functions call too (`Deterministic.signMessage`).
Its frame (24 bytes), its call (8) and `d` (272) use 304 bytes of stack. The
frame record's 16 bytes (`goFramed`) put the stack arguments 16 bytes further
from `rsp`, where the call's copies read them. -/
def signMessage (v : VecLevel) (d n b : String) (P : Sign.Prims) (p : Spec.MlDsa.Params) (key : KeyForm) :
    Prog isa :=
  goFramed (scrubAllShared v 32 384
    (ForwardCall.X86_64.forwardG 24 16 2 d (Message.signMessage (.ofPrims P) n (signShared b P p) p key)))

/-- The verification over the functions `P`, called through slots: 104 bytes
above `rsp` on entry, which is where both the entry on `μ` (`verifyEntry`)
and the entry on messages (`verifyMessage`) leave them. Its code is the same
whatever they are. -/
def verifyShared (P : Verify.Prims) (p : Spec.MlDsa.Params) : Prog isa :=
  Verify.verify P p (Verify.slots 104)

/-- `vg_mldsa*_verify` or `vg_mldsa*_verify_prepared_matrix` as emitted: it calls `e`,
which every variant shares and which calls the verification `n`, with the
addresses of `P`'s functions from word 11 of its frame of 200 bytes. All use
248 bytes of stack. -/
def verifyEntry (e n : String) (v : VecLevel) (P : Verify.Prims) (p : Spec.MlDsa.Params) (key : KeyForm) : Prog isa :=
  goFramed (scrubAllShared v 32 384 (ForwardCall.X86_64.forwardAt 200 11 (Verify.slotNames P p) e
    (Verify.entry n (verifyShared P p) key p)))

/-- `vg_mldsa*_verify_message_cached` or `vg_mldsa*_verify_message_prepared_matrix` as
emitted: it calls `e`, which every variant shares and which calls the
verification `n`, with the addresses of `P`'s functions above its two stack arguments, in a frame of
136 bytes: they are 96 bytes above `rsp` where `e` hashes the message, and 104 in `n`. The stack
arguments sit 16 bytes higher than the ABI has them, above the record. -/
def verifyMessage (e n : String) (v : VecLevel) (P : Verify.Prims) (p : Spec.MlDsa.Params) (key : KeyForm) :
    Prog isa :=
  goFramed (scrubAllShared v 32 384 (ForwardCall.X86_64.forwardSG 136 16 2 (Verify.slotNames P p) e
    (Message.verifyMessageCached (.ofVerify P) n (verifyShared P p) p key (Verify.slots 96))))

/-- `vg_mldsa*_prepare_verifying_key_matrix` or `vg_mldsa*_prepare_signing_key_matrix` (by the
kind of the key, `k`) as emitted: it calls `n`, which every variant shares, with the addresses of
`P`'s functions in a frame of 24 bytes. The frame, its call (8) and `n` (32) use 64 bytes of stack. -/
def prepare (n : String) (v : VecLevel) (P : Verify.Prims) (p : Spec.MlDsa.Params) (k : KeyKind) : Prog isa :=
  goFramed (scrubAllShared v 0 216 (PreparedKey.entry n P p k))

end VG.Impl.MlDsa.X86_64.Fn
