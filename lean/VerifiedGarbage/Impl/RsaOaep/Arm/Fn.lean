module

public import VerifiedGarbage.Impl.Frame.Arm
public import VerifiedGarbage.Impl.ICall.ArmWrap
public import VerifiedGarbage.Impl.RsaOaep.Arm
public import VerifiedGarbage.Impl.Scrub.Arm

/-!
# RSAES-OAEP on ARMv7, as emitted

Each function is its code, then its cleanup (`Impl.Scrub.Arm.scrubAll`):
the stack its contract reserves zeroed, where its frames and those of the
functions it calls (the private or public operation, and the hash functions
of its tables) kept the key's values, the encoded message and the hash
functions' states, then the registers a callee may change set to constants,
but the 32 bits of the result, and the flags. Each takes the functions it
calls: those of every table (`f`) and the RSA operation, as its
registration maps over their implementations. Each is a wrapper
(`Impl.Arm.sigWrap`) around a body that is the same code for every RSA
operation, which it calls by the address the wrapper leaves it.
Decryption's frames and the wrapper's use 3776 bytes, encryption's 352,
which their contracts reserve and their cleanups zero.
Each exported function that makes a call runs in a frame that holds its frame
record and copies of its stack arguments (`Impl.Frame.Arm.framed`).
-/

@[expose] public section

namespace VG.Impl.RsaOaep.Arm.Fn

open VG.Arm VG.Impl.Scrub.Arm

/-- `vg_rsa_oaep_decrypt_precomputed`, calling `vg_rsa_private_checked_precomputed`
(`privC`, by its name `privN`): the body shared by every `privC`, called with
`privC`'s address and its 23 stack arguments again. -/
def decryptPrecomputed (f : Fns) (privN : String) (privC : Prog isa) : Prog isa :=
  Impl.Frame.Arm.framed 23 (scrubAll 32 3776 (Impl.Arm.sigWrap 23 privN decBodyName (decryptP f privN privC)))

/-- `vg_rsa_oaep_encrypt_precomputed`, calling a precomputed public
operation (`pubC`, by its name `pubN`): the body shared by every `pubC`,
called with `pubC`'s address and its 14 stack arguments again. -/
def encryptPrecomputed (f : Fns) (pubN : String) (pubC : Prog isa) : Prog isa :=
  Impl.Frame.Arm.framed 14 (scrubAll 32 352 (Impl.Arm.sigWrap 14 pubN encBodyName (Impl.RsaOaep.Arm.encryptPrecomputed f pubN pubC)))

end VG.Impl.RsaOaep.Arm.Fn
