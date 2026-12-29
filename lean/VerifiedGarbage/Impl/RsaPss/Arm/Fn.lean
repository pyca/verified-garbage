module

public import VerifiedGarbage.Impl.Frame.Arm
public import VerifiedGarbage.Impl.ICall.ArmWrap
public import VerifiedGarbage.Impl.RsaPss.Arm.Table
public import VerifiedGarbage.Impl.Scrub.Arm

/-!
# RSASSA-PSS on ARMv7, as emitted

Each function is its code, then its cleanup (`Impl.Scrub.Arm.scrubAll`):
the stack its contract reserves zeroed, where its frames and those of the
functions it calls (the private or public operation, and the hash functions
of its tables) kept the key's values, the encoded message and the hash
functions' states, then the registers a callee may change set to constants,
but the 32 bits of the result, and the flags. Each takes the functions it
calls: those of every table of `MdHash` (`f`, the hash function's; `g`,
MGF1's) and the RSA operation, as its registration maps over their
implementations. Each is a wrapper (`Impl.Arm.sigWrap`) around a body
that is the same code for every RSA operation, which it calls by the
address the wrapper leaves it. Signing's frames and the wrapper's use 3768
bytes, which is no frame size of the model, so its contract reserves the
next one, 3776; verification's use 344. Their cleanups zero what their
contracts reserve.
Each exported function that makes a call runs in a frame that holds its frame
record and copies of its stack arguments (`Impl.Frame.Arm.framed`).
-/

@[expose] public section

namespace VG.Impl.RsaPss.Arm.Fn

open VG.Arm VG.Impl.Scrub.Arm

/-- `vg_rsa_pss_sign_precomputed`, calling `vg_rsa_private_checked_precomputed`
(`privC`, by its name `privN`): the body shared by every `privC`, called with
`privC`'s address and its 22 stack arguments again. -/
def signPrecomputed (f : MdFns) (g : Impl.RsaOaep.Arm.Fns) (privN : String) (privC : Prog isa) : Prog isa :=
  Impl.Frame.Arm.framed 22 (scrubAll 32 3776 (Impl.Arm.sigWrap 22 privN signBodyName (signP f g privN privC)))

/-- `vg_rsa_pss_verify_precomputed`, calling a precomputed public operation
(`pubC`, by its name `pubN`): the body shared by every `pubC`, called with
`pubC`'s address and its twelve stack arguments again. -/
def verifyPrecomputed (f : MdFns) (g : Impl.RsaOaep.Arm.Fns) (pubN : String) (pubC : Prog isa) : Prog isa :=
  Impl.Frame.Arm.framed 12 (scrubAll 32 344 (Impl.Arm.sigWrap 12 pubN verifyBodyName (Impl.RsaPss.Arm.verifyPrecomputed f g pubN pubC)))

end VG.Impl.RsaPss.Arm.Fn
