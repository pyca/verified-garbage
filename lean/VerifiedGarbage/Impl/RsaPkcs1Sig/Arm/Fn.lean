module

public import VerifiedGarbage.Impl.Frame.Arm
public import VerifiedGarbage.Impl.ICall.ArmWrap
public import VerifiedGarbage.Impl.Rsa.Arm.WipeTwo
public import VerifiedGarbage.Impl.RsaPkcs1Sig.Arm.Precomputed
public import VerifiedGarbage.Impl.RsaPkcs1Sig.Arm.RecoverPrecomputed
public import VerifiedGarbage.Impl.RsaPkcs1Sig.Arm.Sign
public import VerifiedGarbage.Impl.Scrub.Arm

/-!
# RSASSA-PKCS1-v1_5 on ARMv7, as emitted

Each function is a wrapper (`Impl.Arm.sigWrap`) around a body that is the
same code for every implementation of the operation it calls, which it
calls by the address the wrapper leaves it; then its cleanup
(`Impl.Scrub.Arm.scrubAll`): the 2288 bytes of stack its contract reserves
zeroed, then the registers a callee may change set to constants, but the 32
bits of the result, and the flags. Each takes the precomputed public
operation it calls (`pd`, by its name `pdName`), as its registration maps
over its implementations.

Signing with the key's precomputed values keeps 4752 bytes below the stack
pointer (the wrapper's 88 bytes, the body's frames, 1176 bytes, and the
private operation's 3488), more than one frame of the model holds (fewer
than 4096), so its cleanup zeroes them in two frames, of 4080 and 672 bytes
(`Impl.Rsa.Arm.WipeTwo.scrubAll2`).
Each exported function that makes a call runs in a frame that holds its frame
record and copies of its stack arguments (`Impl.Frame.Arm.framed`).
-/

@[expose] public section

namespace VG.Impl.RsaPkcs1Sig.Arm.Fn

open VG.Arm VG.Impl.Scrub.Arm

/-- `vg_rsa_pkcs1_verify_precomputed`: the body shared by every `pd`,
called with `pd`'s address and its nine stack arguments again. -/
def verifyPrecomputed (pdName : String) (pd : Prog isa) : Prog isa :=
  Impl.Frame.Arm.framed 9 (scrubAll 32 2288 (Impl.Arm.sigWrap 9 pdName Precomputed.bodyName (Precomputed.code pdName pd)))

/-- `vg_rsa_pkcs1_recover_precomputed`. -/
def recoverPrecomputed (pdName : String) (pd : Prog isa) : Prog isa :=
  Impl.Frame.Arm.framed 9 (scrubAll 32 2288 (Impl.Arm.sigWrap 9 pdName RecoverPrecomputed.bodyName (RecoverPrecomputed.code pdName pd)))

/-- `vg_rsa_pkcs1_sign_precomputed`, calling `vg_rsa_private_checked_precomputed`
(`priv`, by its name `privN`). -/
def signPrecomputed (privN : String) (priv : Prog isa) : Prog isa :=
  Impl.Frame.Arm.framed 19 (Impl.Rsa.Arm.WipeTwo.scrubAll2 32 4080 672 (Impl.Arm.sigWrap 19 privN Sign.bodyName (Sign.code true privN priv)))

end VG.Impl.RsaPkcs1Sig.Arm.Fn
