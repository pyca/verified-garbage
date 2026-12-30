module

public import VerifiedGarbage.Impl.Frame.Arm
public import VerifiedGarbage.Impl.ICall.ArmFrame
public import VerifiedGarbage.Impl.RsaKeyGen.Arm.Generate
public import VerifiedGarbage.Impl.RsaKeyGen.Arm.KeyInit
public import VerifiedGarbage.Impl.Scrub.Arm

/-!
# RSA key generation on ARMv7, as emitted

Each function is its code, then its cleanup (`Impl.Scrub.Arm`): the
registers a callee may change set to constants, but the 32 bits of the
result, and the flags. `vg_rsa_generate_init` has no frame (`scrub`);
`vg_rsa_generate` first zeroes the 344 bytes of stack below its frame record's,
where its frames and those of the prime search, the candidate test and the
key's assembly kept the candidates and the key (`scrubAll`). It takes the code
it calls, the prime search over an implementation of the Miller–Rabin round,
as its registration maps over them. Its code but for the arithmetic, `vg_rsa_generate_core` and what it calls, is
the same for every implementation: it calls the functions `fns` that differ by their addresses (`Impl.Arm.shared`).
Each exported function that makes a call runs in a frame that holds its frame
record and copies of its stack arguments (`Impl.Frame.Arm.framed`).
-/

@[expose] public section

namespace VG.Impl.RsaKeyGen.Arm.Fn

open VG.Arm VG.Impl.Scrub.Arm

/-- `vg_rsa_generate_init`. -/
def generateInit : Prog isa := scrub 32 KeyInit.init

/-- `vg_rsa_generate`, calling the prime search `search` and the key's
assembly `key`, which call the functions `fns` by their addresses. -/
def generate (fns : List String) (search key : Prog isa) : Prog isa :=
  Impl.Frame.Arm.framed 4 (scrubAll 32 (304 + 40)
    (Impl.Arm.shared 40 4 fns "vg_rsa_generate_core" (Generate.code search key)))

end VG.Impl.RsaKeyGen.Arm.Fn
