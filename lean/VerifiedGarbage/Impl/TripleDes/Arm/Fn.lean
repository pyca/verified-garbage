module

public import VerifiedGarbage.Impl.Frame.Arm
public import VerifiedGarbage.Impl.TripleDes.Arm.ExpandKey
public import VerifiedGarbage.Impl.TripleDes.Arm.Cbc
public import VerifiedGarbage.Impl.TripleDes.Arm.Wide
public import VerifiedGarbage.Impl.TripleDes.Arm.Fb
public import VerifiedGarbage.Impl.TripleDes.Arm.FbFinal
public import VerifiedGarbage.Impl.StackScratch.Arm
public import VerifiedGarbage.Impl.Scrub.Arm

/-!
# Triple DES on ARMv7, as emitted

Each function's code, with its working space in a frame on the stack left as
it is (`withStackScratch`, `withRegScratch`), and the ECB core it calls
(`Cbc.lean`, `ecbCore`) its own, followed by its cleanup (`scrubAll`,
`Impl/Scrub/Arm.lean`): the stack its contract reserves, where its frames and
those of the code it calls were, zeroed in a loop, and the registers a
callee may change set to constants. `Proof/TripleDes/Arm/Scrub.lean` states
that each returns without secret residue.
Each that makes a call runs in a frame that holds its frame record and
copies of its stack arguments (`Impl.Frame.Arm.framed`).
-/

@[expose] public section

namespace VG.Impl.TripleDes.Arm.Fn

open VG.Arm VG.Impl.Frame.Arm VG.Impl.Scrub.Arm

/-- `vg_triple_des_expand_key`. -/
def expandKey : Prog isa := scrubAll 0 512 (Impl.StackScratch.Arm.withRegScratch 512 .r3 Impl.TripleDes.Arm.Key.expandKey)

-- `vg_triple_des_ecb_encrypt` and `vg_triple_des_ecb_decrypt` (`ecbEncrypt`,
-- `ecbDecrypt`, calls of the ECB cores) are in `Cbc.lean`, with the cores.

/-- `vg_triple_des_cbc_encrypt_chained`. -/
def cbcEncrypt : Prog isa := framed 0 (scrubAll 0 1088 (Impl.StackScratch.Arm.withStackScratch 64 0 Impl.TripleDes.Arm.cbcEncryptChained))

/-- `vg_triple_des_cbc_decrypt_chained`. -/
def cbcDecrypt : Prog isa := framed 0 (scrubAll 0 1040 (Impl.StackScratch.Arm.withStackScratch 1040 0 Impl.TripleDes.Arm.Wide.cbcDecrypt))

/-- `vg_triple_des_cfb64_encrypt`. -/
def cfbEncrypt : Prog isa := framed 0 (scrubAll 0 1088 (Impl.StackScratch.Arm.withStackScratch 64 0 Impl.TripleDes.Arm.cfbEncrypt))

/-- `vg_triple_des_cfb64_decrypt`. -/
def cfbDecrypt : Prog isa := framed 0 (scrubAll 0 1040 (Impl.StackScratch.Arm.withStackScratch 1040 0 Impl.TripleDes.Arm.Wide.cfbDecrypt))

/-- `vg_triple_des_cfb64_encrypt_final`. -/
def cfbEncryptFinal : Prog isa := framed 0 (scrubAll 0 1088 (Impl.StackScratch.Arm.withStackScratch 64 0 Impl.TripleDes.Arm.cfbEncryptFinal))

/-- `vg_triple_des_cfb64_decrypt_final`. -/
def cfbDecryptFinal : Prog isa := framed 0 (scrubAll 0 1088 (Impl.StackScratch.Arm.withStackScratch 64 0 Impl.TripleDes.Arm.cfbDecryptFinal))

/-- `vg_triple_des_cfb8_encrypt`. -/
def cfb8Encrypt : Prog isa := framed 0 (scrubAll 0 1088 (Impl.StackScratch.Arm.withStackScratch 64 0 Impl.TripleDes.Arm.cfb8Encrypt))

/-- `vg_triple_des_cfb8_decrypt`. -/
def cfb8Decrypt : Prog isa := framed 0 (scrubAll 0 1088 (Impl.StackScratch.Arm.withStackScratch 64 0 Impl.TripleDes.Arm.cfb8Decrypt))

/-- `vg_triple_des_ofb`. -/
def ofb : Prog isa := framed 0 (scrubAll 0 1088 (Impl.StackScratch.Arm.withStackScratch 64 0 Impl.TripleDes.Arm.ofb))

/-- `vg_triple_des_ofb_final`. -/
def ofbFinal : Prog isa := framed 0 (scrubAll 0 1088 (Impl.StackScratch.Arm.withStackScratch 64 0 Impl.TripleDes.Arm.ofbFinal))

end VG.Impl.TripleDes.Arm.Fn
