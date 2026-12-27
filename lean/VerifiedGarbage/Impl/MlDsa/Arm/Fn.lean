module

public import VerifiedGarbage.Impl.MlDsa.Arm.KeyGen.Inst
public import VerifiedGarbage.Impl.MlDsa.Arm.PkTr
public import VerifiedGarbage.Impl.MlDsa.Arm.PreparedKey
public import VerifiedGarbage.Impl.MlDsa.Arm.Sign.Entry
public import VerifiedGarbage.Impl.MlDsa.Arm.Sign.Inst
public import VerifiedGarbage.Impl.MlDsa.Arm.Verify.Inst
public import VerifiedGarbage.Impl.MlDsa.Arm.Message
public import VerifiedGarbage.Impl.Scrub.Arm
public import VerifiedGarbage.Impl.CallFwd.Arm

/-!
# ML-DSA's functions on ARMv7, as emitted

Each public function of the parameter set `p` is its code, with this
library's primitives, then its cleanup (`Impl.Scrub.Arm.scrubAll`): the
stack its contract reserves zeroed, and the registers a callee may change
set to constants, but the 32 bits of its result (`pk_tr` and the
preparations of keys return none). The wipe is a frame of the
model, of a multiple of 8 bytes:

* `pk_tr`: 8 bytes, which its sponge uses.
* Key generation: 40, and the preparations of keys: 48.
* `sign` and `sign_prepared_matrix`: 48, and `verify` and `verify_prepared_matrix`: 56.
* `sign_message` and `sign_message_prepared_matrix`: 88, a call of their code (56) as
  an internal function that the deterministic functions call too
  (`messageCoreName`); the other message functions: 56.

The message functions call the functions on `μ` (`vg_<module>_sign`, …) as
they are verified, without the wipe, under names of their own
(`signEntryName`, …), which the emitter writes as internal functions: their
own wipe covers the frames of those calls.
-/

@[expose] public section

namespace VG.Impl.MlDsa.Arm.Fn

open VG.Arm VG.Impl.Scrub.Arm
open VG.Spec.MlDsa (Params)
open VG.Impl.MlDsa (KeyKind)
open VG.Impl.CallFwd.Arm (callFwd)

/-- The names the message functions call `vg_<module>_sign`,
`vg_<module>_sign_prepared_matrix`, `vg_<module>_verify` and
`vg_<module>_verify_prepared_matrix` by, as they are verified, without the wipe. -/
def signEntryName (module : String) : String := s!"vg_{module}_sign_entry"
def signPreparedEntryName (module : String) : String := s!"vg_{module}_sign_prepared_matrix_entry"
def verifyEntryName (module : String) : String := s!"vg_{module}_verify_entry"
def verifyPreparedEntryName (module : String) : String := s!"vg_{module}_verify_prepared_matrix_entry"

/-- `vg_<module>_keygen`. -/
def keyGen (p : Params) : Prog isa := scrubAll 32 40 (KeyGen.keyGen KeyGen.prims p)

/-- `vg_<module>_pk_tr`. -/
def pkTr (p : Params) : Prog isa := scrubAll 0 8 (PkTr.pkTr p)

/-- `vg_<module>_prepare_verifying_key_matrix` or `vg_<module>_prepare_signing_key_matrix`. -/
def prepare (p : Params) (kind : KeyKind) : Prog isa := scrubAll 0 48 (PreparedKey.prepare Sign.prims p kind)

/-- `vg_<module>_sign`. -/
def sign (p : Params) : Prog isa := scrubAll 32 48 (Sign.sign Sign.prims p)

/-- `vg_<module>_sign_prepared_matrix`. -/
def signPrepared (p : Params) : Prog isa := scrubAll 32 48 (Sign.signPrepared Sign.prims p)

/-- `vg_<module>_verify`. -/
def verify (p : Params) : Prog isa := scrubAll 32 56 (Verify.verify Verify.prims p)

/-- `vg_<module>_verify_prepared_matrix`. -/
def verifyPrepared (p : Params) : Prog isa := scrubAll 32 56 (Verify.verifyPrepared Verify.prims p)

/-- The internal function the hedged and the deterministic `sign_message`
call (`callFwd`, `Deterministic.signMessage`): `sign_message`'s code, calling
`sign` as `signEntryName module`. -/
def messageCoreName (module : String) : String := s!"vg_{module}_sign_message_core"

/-- `messageCoreName`, with a matrix key. -/
def preparedMessageCoreName (module : String) : String := s!"vg_{module}_sign_message_prepared_matrix_core"

/-- `vg_<module>_sign_message`: a call of `messageCoreName module` (56 bytes
of stack) with its arguments (`callFwd`, frames of 32 bytes). -/
def signMessage (p : Params) (module : String) : Prog isa :=
  scrubAll 32 88 (callFwd 4 (messageCoreName module) (Message.signMessage (signEntryName module) (Sign.sign Sign.prims p) p))

/-- `vg_<module>_sign_message_prepared_matrix`, calling `sign_prepared_matrix` as
`signPreparedEntryName module`. -/
def preparedSignMessage (p : Params) (module : String) : Prog isa :=
  scrubAll 32 88 (callFwd 4 (preparedMessageCoreName module)
    (Message.signMessage (signPreparedEntryName module) (Sign.signPrepared Sign.prims p) p .matrix))

/-- `vg_<module>_verify_message_cached`, calling `verify` as
`verifyEntryName module`. -/
def verifyMessageCached (p : Params) (module : String) : Prog isa :=
  scrubAll 32 56 (Message.verifyMessageCached (verifyEntryName module) (Verify.verify Verify.prims p) p)

/-- `vg_<module>_verify_message_prepared_matrix`, calling `verify_prepared_matrix` as
`verifyPreparedEntryName module`. -/
def preparedVerifyMessage (p : Params) (module : String) : Prog isa :=
  scrubAll 32 56 (Message.verifyMessageCached (verifyPreparedEntryName module)
    (Verify.verifyPrepared Verify.prims p) p .matrix)

end VG.Impl.MlDsa.Arm.Fn
