module

public import VerifiedGarbage.Impl.Blowfish.X86_64.FbFinal
public import VerifiedGarbage.Impl.Blowfish.X86_64.Modes

/-!
# Blowfish's modes on x86-64, sharing the core's code

The modes of `Modes.lean` and `FbFinal.lean` as emitted: each calls the
core's parts, functions that all of them share, where the functions there,
which the proofs run, hold them inline.
-/

@[expose] public section

namespace VG.Impl.Blowfish.X86_64.Shared

open VG.X86_64

/-- The name of the core's block code in the direction `up`. -/
def cryptName (up : Bool) : String := if up then "vg_blowfish_mode_encrypt" else "vg_blowfish_mode_decrypt"

/-- Blowfish's core in the direction `up`, calling its block code. -/
def core (up : Bool) : Impl.Modes.X86_64.Core :=
  { dirCore up with crypt := .call (cryptName up) (dirCore up).crypt }

/-- `vg_blowfish_cbc_encrypt_chained`. -/
def cbcEncryptChained : Prog isa := (core true).cbcEncryptChained modeRegs

/-- `vg_blowfish_cbc_decrypt_chained`. -/
def cbcDecryptChained : Prog isa := (core false).cbcDecryptChained modeRegs

/-- `vg_blowfish_ofb`. -/
def ofb : Prog isa := (core true).fb .ofb modeRegs

/-- `vg_blowfish_cfb64_encrypt`. -/
def cfbEncrypt : Prog isa := (core true).fb .cfbEnc modeRegs

/-- `vg_blowfish_cfb64_decrypt`. -/
def cfbDecrypt : Prog isa := (core true).fb .cfbDec modeRegs

/-- `vg_blowfish_cfb64_encrypt_final`. -/
def cfbEncryptFinal : Prog isa := (core true).fbFinal .cfbEnc modeRegs

/-- `vg_blowfish_cfb64_decrypt_final`. -/
def cfbDecryptFinal : Prog isa := (core true).fbFinal .cfbDec modeRegs

/-- `vg_blowfish_ofb_final`. -/
def ofbFinal : Prog isa := (core true).fbFinal .ofb modeRegs

end VG.Impl.Blowfish.X86_64.Shared
