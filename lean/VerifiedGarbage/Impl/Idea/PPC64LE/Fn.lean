module

public import VerifiedGarbage.Impl.Frame.PPC64LE
public import VerifiedGarbage.Impl.Idea.PPC64LE
public import VerifiedGarbage.Impl.Idea.PPC64LE.FbFinal
public import VerifiedGarbage.Impl.Idea.PPC64LE.Modes
public import VerifiedGarbage.Impl.Scrub.PPC64LE.ClearAll
public import VerifiedGarbage.Impl.StackScratch.PPC64LE

/-!
# Idea on PPC64LE: the functions as emitted

Each function followed by its cleanup (`Impl.Scrub.PPC64LE.scrubAllShared`, or
`scrubAll` where a call would save little): the result's bits, and the bytes
of stack its frames use or a few more, which the cleanup zeroes (none for a
function that wipes its own frame before it releases it). The cleanup also
clears the volatile registers, so that the function returns without secret
residue (`Proof/Idea/PPC64LE/Scrub.lean`). All but key
expansion call internal functions, and are in a frame with a frame record
(`framed`).
-/

@[expose] public section

namespace VG.Impl.Idea.PPC64LE.Fn

open VG.Impl.Frame.PPC64LE (framed)

open VG.PPC64LE
open VG.Impl.Scrub.PPC64LE (scrubAll scrubAllShared)

/-- `vg_idea_expand_key`, as emitted. -/
def expandKey : Prog isa :=
  scrubAll 0 0 ⟨false, false, [.r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [], []⟩
    (Impl.Idea.PPC64LE.expandKey)

/-- `vg_idea_invert_key`, as emitted. -/
def invertKey : Prog isa :=
  framed (scrubAll 0 0 ⟨true, false, [.r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [], []⟩
    (Impl.Idea.PPC64LE.invertKey))

/-- `vg_idea_ecb`, as emitted. -/
def ecb : Prog isa :=
  framed (scrubAllShared 0 112
    (Impl.Idea.PPC64LE.ecb))

/-- `vg_idea_cbc_encrypt_chained`, as emitted. -/
def cbcEncryptChained : Prog isa :=
  framed (scrubAllShared 0 0
    (Impl.StackScratch.PPC64LE.withStackScratchWiped 96 .r7 8 Impl.Idea.PPC64LE.cbcEncryptChained))

/-- `vg_idea_cbc_decrypt_chained`, as emitted. -/
def cbcDecryptChained : Prog isa :=
  framed (scrubAllShared 0 0
    (Impl.StackScratch.PPC64LE.withStackScratchWiped 96 .r7 8 Impl.Idea.PPC64LE.cbcDecryptChained))

/-- `vg_idea_cfb64_encrypt`, as emitted. -/
def cfbEncrypt : Prog isa :=
  framed (scrubAllShared 0 0
    (Impl.StackScratch.PPC64LE.withStackScratchWiped 96 .r7 8 Impl.Idea.PPC64LE.cfbEncrypt))

/-- `vg_idea_cfb64_decrypt`, as emitted. -/
def cfbDecrypt : Prog isa :=
  framed (scrubAllShared 0 0
    (Impl.StackScratch.PPC64LE.withStackScratchWiped 96 .r7 8 Impl.Idea.PPC64LE.cfbDecrypt))

/-- `vg_idea_cfb64_encrypt_final`, as emitted. -/
def cfbEncryptFinal : Prog isa :=
  framed (scrubAllShared 0 0
    (Impl.StackScratch.PPC64LE.withStackScratchWiped 96 .r7 8 Impl.Idea.PPC64LE.cfbEncryptFinal))

/-- `vg_idea_cfb64_decrypt_final`, as emitted. -/
def cfbDecryptFinal : Prog isa :=
  framed (scrubAllShared 0 0
    (Impl.StackScratch.PPC64LE.withStackScratchWiped 96 .r7 8 Impl.Idea.PPC64LE.cfbDecryptFinal))

/-- `vg_idea_ofb`, as emitted. -/
def ofb : Prog isa :=
  framed (scrubAllShared 0 0
    (Impl.StackScratch.PPC64LE.withStackScratchWiped 96 .r7 8 Impl.Idea.PPC64LE.ofb))

/-- `vg_idea_ofb_final`, as emitted. -/
def ofbFinal : Prog isa :=
  framed (scrubAllShared 0 0
    (Impl.StackScratch.PPC64LE.withStackScratchWiped 96 .r7 8 Impl.Idea.PPC64LE.ofbFinal))

end VG.Impl.Idea.PPC64LE.Fn
