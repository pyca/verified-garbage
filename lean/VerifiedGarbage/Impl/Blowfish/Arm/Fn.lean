module

public import VerifiedGarbage.Impl.Blowfish.Arm.FbFinal
public import VerifiedGarbage.Impl.StackScratch.Arm
public import VerifiedGarbage.Impl.Scrub.Arm
public import VerifiedGarbage.Impl.Modes.Arm.Wrap

/-!
# Blowfish's functions on ARMv7, as emitted

Each is its code, then its cleanup (`Impl/Scrub/Arm.lean`): the stack its
contract reserves zeroed in a loop and the registers a callee may change set
to constants (`scrubAll`). Key expansion and ECB's code keep their working
space in a frame of 96 and 256 bytes (`withRegScratch`); the ECB functions
are a call of that code, `vg_blowfish_ecb_encrypt_entry` or
`vg_blowfish_ecb_decrypt_entry` (`Core.wrap`), so that it is in the crate
once, whose 8 bytes make their contracts reserve 264; the modes keep their
working space in a frame of 64 bytes (`withStackScratch`) and call ECB's
code, so their contracts reserve 320 bytes. Each leaves its frames as they are, for that
cleanup to zero. None returns a value.
-/

@[expose] public section

namespace VG.Impl.Blowfish.Arm.Fn

open VG.Arm VG.Impl.Scrub.Arm VG.Impl.StackScratch.Arm

/-- `vg_blowfish_expand_key`. -/
def expandKey : Prog isa := scrubAll 0 96 (withRegScratch 96 .r3 Arm.expandKey)

/-- `vg_blowfish_ecb_encrypt`. -/
def ecbEncrypt : Prog isa := scrubAll 0 264 (Arm.ecbCore true).wrap

/-- `vg_blowfish_ecb_decrypt`. -/
def ecbDecrypt : Prog isa := scrubAll 0 264 (Arm.ecbCore false).wrap

/-- `vg_blowfish_cbc_encrypt_chained`. -/
def cbcEncryptChained : Prog isa := scrubAll 0 320 (withStackScratch 64 0 Arm.cbcEncryptChained)

/-- `vg_blowfish_cbc_decrypt_chained`. -/
def cbcDecryptChained : Prog isa := scrubAll 0 320 (withStackScratch 64 0 Arm.cbcDecryptChained)

/-- `vg_blowfish_cfb64_encrypt`. -/
def cfbEncrypt : Prog isa := scrubAll 0 320 (withStackScratch 64 0 Arm.cfbEncrypt)

/-- `vg_blowfish_cfb64_decrypt`. -/
def cfbDecrypt : Prog isa := scrubAll 0 320 (withStackScratch 64 0 Arm.cfbDecrypt)

/-- `vg_blowfish_cfb64_encrypt_final`. -/
def cfbEncryptFinal : Prog isa := scrubAll 0 320 (withStackScratch 64 0 Arm.cfbEncryptFinal)

/-- `vg_blowfish_cfb64_decrypt_final`. -/
def cfbDecryptFinal : Prog isa := scrubAll 0 320 (withStackScratch 64 0 Arm.cfbDecryptFinal)

/-- `vg_blowfish_ofb`. -/
def ofb : Prog isa := scrubAll 0 320 (withStackScratch 64 0 Arm.ofb)

/-- `vg_blowfish_ofb_final`. -/
def ofbFinal : Prog isa := scrubAll 0 320 (withStackScratch 64 0 Arm.ofbFinal)

end VG.Impl.Blowfish.Arm.Fn
