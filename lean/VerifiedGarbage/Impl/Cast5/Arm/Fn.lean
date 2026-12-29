module

public import VerifiedGarbage.Impl.Frame.Arm
public import VerifiedGarbage.Impl.Cast5.Arm.FbFinal
public import VerifiedGarbage.Impl.StackScratch.Arm
public import VerifiedGarbage.Impl.Scrub.Arm
public import VerifiedGarbage.Impl.Modes.Arm.WrapS

/-!
# CAST5's functions on ARMv7, as emitted

Each is its code, then its cleanup (`Impl/Scrub/Arm.lean`): the registers
a callee may change set to constants. Key expansion and ECB's code keep
their working space in their caller's `scratch` and have no frames; key
expansion is its code (`scrub`), and the ECB functions a call of their
code, `vg_cast5_ecb_encrypt_entry` or `vg_cast5_ecb_decrypt_entry`, which
the modes call too, with `scratch` pushed (`Core.wrapS`), whose 8 bytes
their cleanup zeroes (`scrubAll`), so that the code is in the crate once; the
modes keep theirs, with ECB's, in a frame of 328 bytes, which they leave as
it is (`withStackScratch`), and call ECB's code in a frame of 8 more: the
336 bytes their contracts reserve are zeroed first, in a loop (`scrubAll`).
None returns a value.
Each that makes a call runs in a frame that holds its frame record and
copies of its stack arguments (`Impl.Frame.Arm.framed`).
-/

@[expose] public section

namespace VG.Impl.Cast5.Arm.Fn

open VG.Arm VG.Impl.Frame.Arm VG.Impl.Scrub.Arm VG.Impl.StackScratch.Arm

/-- `vg_cast5_expand_key`. -/
def expandKey : Prog isa := scrub 0 Arm.expandKey

/-- `vg_cast5_ecb_encrypt`. -/
def ecbEncrypt : Prog isa := framed 1 (scrubAll 0 8 (Arm.ecbCore true).wrapS)

/-- `vg_cast5_ecb_decrypt`. -/
def ecbDecrypt : Prog isa := framed 1 (scrubAll 0 8 (Arm.ecbCore false).wrapS)

/-- `vg_cast5_cbc_encrypt_chained`. -/
def cbcEncryptChained : Prog isa := framed 1 (scrubAll 0 336 (withStackScratch 328 1 Arm.cbcEncryptChained))

/-- `vg_cast5_cbc_decrypt_chained`. -/
def cbcDecryptChained : Prog isa := framed 1 (scrubAll 0 336 (withStackScratch 328 1 Arm.cbcDecryptChained))

/-- `vg_cast5_cfb64_encrypt`. -/
def cfbEncrypt : Prog isa := framed 1 (scrubAll 0 336 (withStackScratch 328 1 Arm.cfbEncrypt))

/-- `vg_cast5_cfb64_decrypt`. -/
def cfbDecrypt : Prog isa := framed 1 (scrubAll 0 336 (withStackScratch 328 1 Arm.cfbDecrypt))

/-- `vg_cast5_cfb64_encrypt_final`. -/
def cfbEncryptFinal : Prog isa := framed 1 (scrubAll 0 336 (withStackScratch 328 1 Arm.cfbEncryptFinal))

/-- `vg_cast5_cfb64_decrypt_final`. -/
def cfbDecryptFinal : Prog isa := framed 1 (scrubAll 0 336 (withStackScratch 328 1 Arm.cfbDecryptFinal))

/-- `vg_cast5_ofb`. -/
def ofb : Prog isa := framed 1 (scrubAll 0 336 (withStackScratch 328 1 Arm.ofb))

/-- `vg_cast5_ofb_final`. -/
def ofbFinal : Prog isa := framed 1 (scrubAll 0 336 (withStackScratch 328 1 Arm.ofbFinal))

end VG.Impl.Cast5.Arm.Fn
