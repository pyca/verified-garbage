module

public import VerifiedGarbage.Impl.MlDsa.X86.KeyGen.Inst
public import VerifiedGarbage.Impl.MlDsa.X86.PkTr
public import VerifiedGarbage.Impl.MlDsa.X86.PreparedKey
public import VerifiedGarbage.Impl.MlDsa.KeyForm
public import VerifiedGarbage.Impl.MlDsa.X86.Sign.Inst
public import VerifiedGarbage.Impl.MlDsa.X86.Verify.Inst
public import VerifiedGarbage.Impl.MlDsa.X86.Message
public import VerifiedGarbage.Impl.Scrub.X86
public import VerifiedGarbage.Impl.CallFwd.X86

/-!
# ML-DSA's functions on x86 (32-bit), as emitted

Each public function of the parameter set `p` (in the module `module`, which
names the functions it calls) is its code, with this library's primitives,
then its cleanup (`Impl.Scrub.X86.scrubAll`): the stack its contract reserves
below `esp` zeroed, then the registers a callee may change cleared, but the
32 bits of its result (`pk_tr` and the preparations of keys return none):

* key generation and the preparation of a verifying key: 96 bytes;
* the preparation of a signing key: 128;
* `pk_tr`: 56;
* `sign`, `sign_prepared_matrix`, `verify` and `verify_prepared_matrix`: 136;
* `sign_message` and `sign_message_prepared_matrix`: 224;
* `verify_message_cached` and `verify_message_prepared_matrix`: 172.

The message functions call the functions on `μ` (`vg_<module>_sign`, …) as
they are verified, without the cleanup, under names of their own
(`Sign.entryName`, …), which the emitter writes as internal functions: their
own cleanup covers the frames of those calls. `sign_message` and
`sign_message_prepared_matrix` are such a call too, of their code (176 bytes of
stack) as an internal function (`messageCoreName`) that the deterministic
functions call as well (`Deterministic.signMessage`). The preparation of a
signing key is such a call of the function that `sign` prepares its key with
(`Sign.prepareName`, 96 bytes of stack).
-/

@[expose] public section

namespace VG.Impl.MlDsa.X86.Fn

open VG.X86 VG.Impl.Scrub.X86
open VG.Spec.MlDsa (Params)
open VG.Impl.CallFwd.X86 (callFwd)

/-- `vg_<module>_keygen`. -/
def keyGen (p : Params) : Prog isa := scrubAll 32 96 (KeyGen.keyGen KeyGen.prims p)

/-- `vg_<module>_pk_tr`. -/
def pkTr (p : Params) : Prog isa := scrubAll 0 56 (PkTr.pkTr p)

/-- `vg_<module>_prepare_verifying_key_matrix`. -/
def prepareVerifying (p : Params) : Prog isa := scrubAll 0 96 (PreparedKey.prepare Verify.prims p .verifying)

/-- `vg_<module>_prepare_signing_key_matrix`: a call of `Sign.prepareName module` (96 bytes
of stack) with its arguments (`callFwd`, a frame of 28 bytes and the return address). -/
def prepareSigning (p : Params) (module : String) : Prog isa :=
  scrubAll 0 128 (callFwd 3 (Sign.prepareName module) (PreparedKey.prepare Verify.prims p .signing))

/-- `vg_<module>_sign`. -/
def sign (p : Params) (module : String) : Prog isa := scrubAll 32 136 (Sign.signOf p module)

/-- `vg_<module>_sign_prepared_matrix`. -/
def signPrepared (p : Params) (module : String) : Prog isa := scrubAll 32 136 (Sign.signPreparedOf p module)

/-- `vg_<module>_verify`. -/
def verify (p : Params) (module : String) : Prog isa := scrubAll 32 136 (Verify.verifyOf p module)

/-- `vg_<module>_verify_prepared_matrix`. -/
def verifyPrepared (p : Params) (module : String) : Prog isa := scrubAll 32 136 (Verify.verifyPreparedOf p module)

/-- The internal function the hedged and the deterministic `sign_message`
call (`callFwd`, `Deterministic.signMessage`): `sign_message`'s code,
calling `sign` as `Sign.entryName module`. -/
def messageCoreName (module : String) : String := s!"vg_{module}_sign_message_core"

/-- `messageCoreName`, with a matrix key. -/
def preparedMessageCoreName (module : String) : String := s!"vg_{module}_sign_message_prepared_matrix_core"

/-- `vg_<module>_sign_message`: a call of `messageCoreName module` (176 bytes
of stack) with its arguments (`callFwd`, a frame of 44 bytes and the return
address). -/
def signMessage (p : Params) (module : String) : Prog isa :=
  scrubAll 32 224 (callFwd 8 (messageCoreName module)
    (Message.signMessage (Sign.entryName module) (Sign.signOf p module) p))

/-- `vg_<module>_sign_message_prepared_matrix`, calling `sign_prepared_matrix` as
`Sign.preparedEntryName module`. -/
def preparedSignMessage (p : Params) (module : String) : Prog isa :=
  scrubAll 32 224 (callFwd 8 (preparedMessageCoreName module)
    (Message.signMessage (Sign.preparedEntryName module) (Sign.signPreparedOf p module) p .matrix))

/-- `vg_<module>_verify_message_cached`, calling `verify` as
`Verify.entryName module`. -/
def verifyMessageCached (p : Params) (module : String) : Prog isa :=
  scrubAll 32 172 (Message.verifyMessageCached (Verify.entryName module) (Verify.verifyOf p module) p)

/-- `vg_<module>_verify_message_prepared_matrix`, calling `verify_prepared_matrix` as
`Verify.preparedEntryName module`. -/
def preparedVerifyMessage (p : Params) (module : String) : Prog isa :=
  scrubAll 32 172 (Message.verifyMessageCached (Verify.preparedEntryName module) (Verify.verifyPreparedOf p module) p .matrix)

end VG.Impl.MlDsa.X86.Fn
