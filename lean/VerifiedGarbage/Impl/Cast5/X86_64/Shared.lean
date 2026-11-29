module

public import VerifiedGarbage.Impl.Cast5.X86_64.FbFinal
public import VerifiedGarbage.Impl.Cast5.X86_64.Modes

/-!
# CAST5's modes on x86-64, sharing the core's code

The modes of `Modes.lean` and `FbFinal.lean` as emitted: each calls the
core's parts, functions that all of them share, where the functions there,
which the proofs run, hold them inline.
-/

@[expose] public section

namespace VG.Impl.Cast5.X86_64.Shared

open VG.X86_64

/-- The name of the core's block code, encrypting (`up`) or decrypting. -/
def cryptName (up : Bool) : String := if up then "vg_cast5_mode_encrypt" else "vg_cast5_mode_decrypt"

/-- CAST5's core, calling its parts. -/
def core (up : Bool) : Impl.Modes.X86_64.Core :=
  { dirCore up with
    prepare := .call "vg_cast5_mode_prepare" (dirCore up).prepare
    crypt := .call (cryptName up) (dirCore up).crypt }

/-- `vg_cast5_cbc_encrypt_chained`. -/
def cbcEncryptChained : Prog isa := (core true).cbcEncryptChained modeRegs

/-- `vg_cast5_cbc_decrypt_chained`. -/
def cbcDecryptChained : Prog isa := (core false).cbcDecryptChained modeRegs

/-- `vg_cast5_ofb`. -/
def ofb : Prog isa := (core true).fb .ofb modeRegs

/-- `vg_cast5_cfb64_encrypt`. -/
def cfbEncrypt : Prog isa := (core true).fb .cfbEnc modeRegs

/-- `vg_cast5_cfb64_decrypt`. -/
def cfbDecrypt : Prog isa := (core true).fb .cfbDec modeRegs

/-- `vg_cast5_cfb64_encrypt_final`. -/
def cfbEncryptFinal : Prog isa := (core true).fbFinal .cfbEnc modeRegs

/-- `vg_cast5_cfb64_decrypt_final`. -/
def cfbDecryptFinal : Prog isa := (core true).fbFinal .cfbDec modeRegs

/-- `vg_cast5_ofb_final`. -/
def ofbFinal : Prog isa := (core true).fbFinal .ofb modeRegs

end VG.Impl.Cast5.X86_64.Shared
