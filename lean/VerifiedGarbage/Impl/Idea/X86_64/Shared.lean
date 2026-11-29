module

public import VerifiedGarbage.Impl.Idea.X86_64.FbFinal
public import VerifiedGarbage.Impl.Idea.X86_64.Modes

/-!
# IDEA's modes on x86-64, sharing the core's code

The modes of `Modes.lean` and `FbFinal.lean` as emitted: each calls the
core's parts, functions that all of them share, where the functions there,
which the proofs run, hold them inline.
-/

@[expose] public section

namespace VG.Impl.Idea.X86_64.Shared

open VG.X86_64

/-- IDEA's core, calling its parts. -/
def core : Impl.Modes.X86_64.Core :=
  { modeCore with
    prepare := .call "vg_idea_mode_prepare" modeCore.prepare
    crypt := .call "vg_idea_mode_crypt" modeCore.crypt }

/-- `vg_idea_cbc_encrypt_chained`. -/
def cbcEncryptChained : Prog isa := core.cbcEncryptChained modeRegs

/-- `vg_idea_cbc_decrypt_chained`. -/
def cbcDecryptChained : Prog isa := core.cbcDecryptChained modeRegs

/-- `vg_idea_ofb`. -/
def ofb : Prog isa := core.fb .ofb modeRegs

/-- `vg_idea_cfb64_encrypt`. -/
def cfbEncrypt : Prog isa := core.fb .cfbEnc modeRegs

/-- `vg_idea_cfb64_decrypt`. -/
def cfbDecrypt : Prog isa := core.fb .cfbDec modeRegs

/-- `vg_idea_cfb64_encrypt_final`. -/
def cfbEncryptFinal : Prog isa := core.fbFinal .cfbEnc modeRegs

/-- `vg_idea_cfb64_decrypt_final`. -/
def cfbDecryptFinal : Prog isa := core.fbFinal .cfbDec modeRegs

/-- `vg_idea_ofb_final`. -/
def ofbFinal : Prog isa := core.fbFinal .ofb modeRegs

end VG.Impl.Idea.X86_64.Shared
