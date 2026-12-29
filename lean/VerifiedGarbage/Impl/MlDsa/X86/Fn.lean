module

public import VerifiedGarbage.Impl.Frame.X86
public import VerifiedGarbage.Impl.MlDsa.X86.KeyGen.Inst
public import VerifiedGarbage.Impl.MlDsa.X86.PkTr
public import VerifiedGarbage.Impl.MlDsa.X86.PreparedKey
public import VerifiedGarbage.Impl.MlDsa.KeyForm
public import VerifiedGarbage.Impl.MlDsa.X86.Sign.Inst
public import VerifiedGarbage.Impl.MlDsa.X86.Verify.Inst
public import VerifiedGarbage.Impl.MlDsa.X86.Message
public import VerifiedGarbage.Impl.Scrub.X86
public import VerifiedGarbage.Impl.CallFwd.X86
public import VerifiedGarbage.Impl.CallWipe.X86
public import VerifiedGarbage.Impl.Zeroize.X86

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
* `verify` and `verify_prepared_matrix`: 136;
* `sign` and `sign_prepared_matrix`: 168;
* `sign_message` and `sign_message_prepared_matrix`: 224;
* `verify_message_cached` and `verify_message_prepared_matrix`: 172.

The message functions call the functions on `μ` (`vg_<module>_sign`, …) as
they are verified, without the cleanup, under names of their own
(`Sign.entryName`, …), which the emitter writes as internal functions: their
own cleanup covers the frames of those calls. `sign_message` and
`sign_message_prepared_matrix` are such a call too, of their code (176 bytes of
stack) as an internal function (`messageCoreName`).

Each signing function then zeroes all of `scratch` (`wiped`): it calls its
code (`sign`'s and `sign_prepared_matrix`'s as the functions on `μ` the
message functions call, `Sign.entryName`, …), then `vg_zeroize`'s code on the
whole of `scratch`. The
deterministic functions call the hedged ones' code, wiping included, as an
internal function (`messageWipedName`, `Deterministic.signMessage`). The preparation of a
signing key is such a call of the function that `sign` prepares its key with
(`Sign.prepareName`, 96 bytes of stack).
-/

@[expose] public section

namespace VG.Impl.MlDsa.X86.Fn

open VG.X86 VG.Impl.Scrub.X86
open VG.Spec.MlDsa (Params)
open VG.Impl.CallFwd.X86 (callFwd)

/-- `keyGen` without its frame record. -/
def keyGenBody (p : Params) : Prog isa := scrubAll 32 96 (KeyGen.keyGen KeyGen.prims p)

/-- `vg_<module>_keygen`. -/
def keyGen (p : Params) : Prog isa := Impl.Frame.X86.framedWiped 4 (keyGenBody p)

/-- `pkTr` without its frame record. -/
def pkTrBody (p : Params) : Prog isa := scrubAll 0 56 (PkTr.pkTr p)

/-- `vg_<module>_pk_tr`. -/
def pkTr (p : Params) : Prog isa := Impl.Frame.X86.framedWiped 3 (pkTrBody p)

/-- `prepareVerifying` without its frame record. -/
def prepareVerifyingBody (p : Params) : Prog isa := scrubAll 0 96 (PreparedKey.prepare Verify.prims p .verifying)

/-- `vg_<module>_prepare_verifying_key_matrix`. -/
def prepareVerifying (p : Params) : Prog isa := Impl.Frame.X86.framedWiped 3 (prepareVerifyingBody p)

/-- `prepareSigning` without its frame record. -/
def prepareSigningBody (p : Params) (module : String) : Prog isa :=
  scrubAll 0 128 (callFwd 3 (Sign.prepareName module) (PreparedKey.prepare Verify.prims p .signing))

/-- `vg_<module>_prepare_signing_key_matrix`: a call of `Sign.prepareName module` (96 bytes
of stack) with its arguments (`callFwd`, a frame of 28 bytes and the return address). -/
def prepareSigning (p : Params) (module : String) : Prog isa := Impl.Frame.X86.framedWiped 3 (prepareSigningBody p module)

/-- A call of `name`, whose code is `body`, a function whose arguments take
`m` slots of stack, then of `vg_zeroize`'s code (the internal `vg_zeroize_core`)
on the first `n` bytes of the buffer whose address is in slot `j`. -/
def wiped (m j n : Nat) (name : String) (body : Prog isa) : Prog isa :=
  Impl.CallWipe.X86.callWipe m j n name body "vg_zeroize_core" Impl.Zeroize.X86.zeroize

/-- `sign` without its frame record. -/
def signBody (p : Params) (module : String) : Prog isa :=
  scrubAll 32 168 (wiped 5 4 (8 * Spec.MlDsa.scratchWords p) (Sign.entryName module) (Sign.signOf p module))

/-- `vg_<module>_sign`: a call of its code (136 bytes of stack), then of
`vg_zeroize`'s on `scratch` (`wiped`, a frame of 28 bytes and the return
address). -/
def sign (p : Params) (module : String) : Prog isa := Impl.Frame.X86.framedWiped 5 (signBody p module)

/-- `signPrepared` without its frame record. -/
def signPreparedBody (p : Params) (module : String) : Prog isa :=
  scrubAll 32 168
    (wiped 5 4 (8 * Spec.MlDsa.matrixScratchWords p) (Sign.preparedEntryName module) (Sign.signPreparedOf p module))

/-- `vg_<module>_sign_prepared_matrix`. -/
def signPrepared (p : Params) (module : String) : Prog isa := Impl.Frame.X86.framedWiped 5 (signPreparedBody p module)

/-- `verify` without its frame record. -/
def verifyBody (p : Params) (module : String) : Prog isa := scrubAll 32 136 (Verify.verifyOf p module)

/-- `vg_<module>_verify`. -/
def verify (p : Params) (module : String) : Prog isa := Impl.Frame.X86.framedWiped 4 (verifyBody p module)

/-- `verifyPrepared` without its frame record. -/
def verifyPreparedBody (p : Params) (module : String) : Prog isa := scrubAll 32 136 (Verify.verifyPreparedOf p module)

/-- `vg_<module>_verify_prepared_matrix`. -/
def verifyPrepared (p : Params) (module : String) : Prog isa := Impl.Frame.X86.framedWiped 4 (verifyPreparedBody p module)

/-- The internal function the hedged and the deterministic `sign_message`
call (`callFwd`, `Deterministic.signMessage`): `sign_message`'s code,
calling `sign` as `Sign.entryName module`. -/
def messageCoreName (module : String) : String := s!"vg_{module}_sign_message_core"

/-- `messageCoreName`, with a matrix key. -/
def preparedMessageCoreName (module : String) : String := s!"vg_{module}_sign_message_prepared_matrix_core"

/-- The internal function the deterministic `sign_message` calls
(`Deterministic.signMessage`): the hedged one's code, `messageWiped`. -/
def messageWipedName (module : String) : String := s!"vg_{module}_sign_message_wiped"

/-- `messageWipedName`, with a matrix key. -/
def preparedMessageWipedName (module : String) : String := s!"vg_{module}_sign_message_prepared_matrix_wiped"

/-- A call of `messageCoreName module` (176 bytes of stack) with its
arguments, then of `vg_zeroize`'s code on `scratch` (`wiped`, a frame of 44
bytes and the return address). -/
def messageWiped (p : Params) (module : String) : Prog isa :=
  wiped 8 7 (8 * Spec.MlDsa.messageScratchWords p) (messageCoreName module)
    (Message.signMessage (Sign.entryName module) (Sign.signOf p module) p)

/-- `messageWiped`, with a matrix key, calling `sign_prepared_matrix` as
`Sign.preparedEntryName module`. -/
def preparedMessageWiped (p : Params) (module : String) : Prog isa :=
  wiped 8 7 (8 * Spec.MlDsa.matrixMessageScratchWords p) (preparedMessageCoreName module)
    (Message.signMessage (Sign.preparedEntryName module) (Sign.signPreparedOf p module) p .matrix)

/-- `signMessage` without its frame record. -/
def signMessageBody (p : Params) (module : String) : Prog isa := scrubAll 32 224 (messageWiped p module)

/-- `vg_<module>_sign_message`. -/
def signMessage (p : Params) (module : String) : Prog isa := Impl.Frame.X86.framedWiped 8 (signMessageBody p module)

/-- `preparedSignMessage` without its frame record. -/
def preparedSignMessageBody (p : Params) (module : String) : Prog isa := scrubAll 32 224 (preparedMessageWiped p module)

/-- `vg_<module>_sign_message_prepared_matrix`. -/
def preparedSignMessage (p : Params) (module : String) : Prog isa := Impl.Frame.X86.framedWiped 8 (preparedSignMessageBody p module)

/-- `verifyMessageCached` without its frame record. -/
def verifyMessageCachedBody (p : Params) (module : String) : Prog isa :=
  scrubAll 32 172 (Message.verifyMessageCached (Verify.entryName module) (Verify.verifyOf p module) p)

/-- `vg_<module>_verify_message_cached`, calling `verify` as
`Verify.entryName module`. -/
def verifyMessageCached (p : Params) (module : String) : Prog isa := Impl.Frame.X86.framedWiped 8 (verifyMessageCachedBody p module)

/-- `preparedVerifyMessage` without its frame record. -/
def preparedVerifyMessageBody (p : Params) (module : String) : Prog isa :=
  scrubAll 32 172 (Message.verifyMessageCached (Verify.preparedEntryName module) (Verify.verifyPreparedOf p module) p .matrix)

/-- `vg_<module>_verify_message_prepared_matrix`, calling `verify_prepared_matrix` as
`Verify.preparedEntryName module`. -/
def preparedVerifyMessage (p : Params) (module : String) : Prog isa := Impl.Frame.X86.framedWiped 8 (preparedVerifyMessageBody p module)

end VG.Impl.MlDsa.X86.Fn
