module

public import VerifiedGarbage.Impl.Scrub.X86_64.Fn
public import VerifiedGarbage.Impl.MlDsa.X86_64.KeyGen.Inst
public import VerifiedGarbage.Impl.MlDsa.X86_64.KeyGen.KeyGen
public import VerifiedGarbage.Impl.MlDsa.X86_64.Sign.Sign
public import VerifiedGarbage.Impl.MlDsa.X86_64.Verify.Verify
public import VerifiedGarbage.Impl.MlDsa.X86_64.Message
public import VerifiedGarbage.Impl.MlDsa.X86_64.PkTr
public import VerifiedGarbage.Impl.MlDsa.X86_64.PreparedKey
public import VerifiedGarbage.Impl.ForwardCall.X86_64

/-! # ML-DSA on x86-64: the functions as emitted

Each function over an implementation of the polynomial arithmetic, then its
cleanup (`Impl.Scrub.X86_64.scrubAll v rb n`) at the level `v` of the
vector instructions of its code and the implementation's: every vector
register at that level and every caller-saved register but the `rb` bits of
the result cleared, and the `n` bytes of stack its frames and calls use
zeroed.
-/

@[expose] public section

namespace VG.Impl.MlDsa.X86_64.Fn

open VG.X86_64
open VG.Impl.Scrub.X86_64 (VecLevel scrubAll)

/-- `Spec.MlDsa.keyGenApi p`'s function as emitted, over the arithmetic `B`
and the Keccak-f[1600] permutation `K`: it stores the addresses of their
functions and calls the code every variant shares, `n`. Its frame (88
bytes), its call (8) and `n` (32) use 128 bytes of stack. -/
def keyGen (n : String) (v : VecLevel) (B : Arith.Backend) (K : Impl.Sha3.X86_64.Stream.Callee)
    (p : Spec.MlDsa.Params) : Prog isa :=
  scrubAll v 32 128 (KeyGen.entry n (KeyGen.primsWith B K) p)

/-- `vg_mldsa*_pk_tr` with the permutation `c` as emitted, at the level of
`c`'s vector instructions. -/
def pkTr (c : Impl.Sha3.X86_64.Stream.Callee) (p : Spec.MlDsa.Params) : Prog isa :=
  scrubAll c.vec 0 32 (PkTr.pkTr c p)

/-- The signing over the functions `P`, called by their addresses
(`Sign.Prims.viaSlots`): a variant's entry (`Sign.signVia`) that stores
them and calls the body every variant shares, `b`. -/
def signShared (b : String) (P : Sign.Prims) (p : Spec.MlDsa.Params) : Prog isa :=
  Sign.signVia (Sign.slotNames P p.ℓ) b (Sign.sign P p)

/-- `vg_mldsa*_sign` (`flag = 0`) or `vg_mldsa*_sign_prepared` (`flag = 1`) as
emitted, calling the signing over the functions `P` as `n`, whose body is `b`. -/
def signEntry (v : VecLevel) (n b : String) (P : Sign.Prims) (p : Spec.MlDsa.Params) (flag : Nat) : Prog isa :=
  scrubAll v 32 200 (Sign.entry n (signShared b P p) flag)

/-- `vg_mldsa*_sign_message` or `vg_mldsa*_sign_message_prepared` as emitted:
a call, which forwards its two stack arguments (`ForwardCall.X86_64.forward`),
of the message signing (`Message.signMessage`) as the internal function `d`,
which the deterministic functions call too (`Deterministic.signMessage`).
Its frame (24 bytes), its call (8) and `d` (272) use 304 bytes of stack. -/
def signMessage (v : VecLevel) (d n b : String) (P : Sign.Prims) (p : Spec.MlDsa.Params) (flag : Nat) :
    Prog isa :=
  scrubAll v 32 304 (ForwardCall.X86_64.forward 24 2 d (Message.signMessage n (signShared b P p) p flag))

/-- The verification over the functions `P`, called through slots: 104 bytes
above `rsp` on entry, which is where both the entry on `μ` (`verifyEntry`)
and the entry on messages (`verifyMessage`) leave them. Its code is the same
whatever they are. -/
def verifyShared (P : Verify.Prims) (p : Spec.MlDsa.Params) : Prog isa :=
  Verify.verify P p (Verify.slots 104)

/-- `vg_mldsa*_verify` or `vg_mldsa*_verify_prepared` as emitted: it calls `e`,
which every variant shares and which calls the verification `n`, with the
addresses of `P`'s functions from word 11 of its frame of 184 bytes. -/
def verifyEntry (e n : String) (v : VecLevel) (P : Verify.Prims) (p : Spec.MlDsa.Params) (flag : Nat) : Prog isa :=
  scrubAll v 32 232 (ForwardCall.X86_64.forwardAt 184 11 (Verify.slotNames P p) e
    (Verify.entry n (verifyShared P p) flag))

/-- `vg_mldsa*_verify_message_cached` or `vg_mldsa*_verify_message_prepared` as emitted:
it calls `e`, which every variant shares and which calls the verification
`n`, with the addresses of `P`'s functions above its two stack arguments, in
a frame of 120 bytes. -/
def verifyMessage (e n : String) (v : VecLevel) (P : Verify.Prims) (p : Spec.MlDsa.Params) (flag : Nat) :
    Prog isa :=
  scrubAll v 32 368 (ForwardCall.X86_64.forwardS 120 2 (Verify.slotNames P p) e
    (Message.verifyMessageCached n (verifyShared P p) p flag))

/-- `vg_mldsa*_prepare_verifying_key` as emitted. -/
def preparePublic (v : VecLevel) (P : Verify.Prims) (p : Spec.MlDsa.Params) : Prog isa :=
  scrubAll v 0 32 (PreparedKey.preparePublic P p)

/-- `vg_mldsa*_prepare_signing_key` as emitted. -/
def prepareSecret (v : VecLevel) (P : Verify.Prims) (p : Spec.MlDsa.Params) : Prog isa :=
  scrubAll v 0 32 (PreparedKey.prepareSecret P p)

end VG.Impl.MlDsa.X86_64.Fn
