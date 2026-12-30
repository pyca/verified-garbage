module

public import VerifiedGarbage.Impl.Frame.PPC64LE
public import VerifiedGarbage.Impl.Blowfish.PPC64LE
public import VerifiedGarbage.Impl.Blowfish.PPC64LE.FbFinal
public import VerifiedGarbage.Impl.Blowfish.PPC64LE.Modes
public import VerifiedGarbage.Impl.Scrub.PPC64LE.ClearAll
public import VerifiedGarbage.Impl.StackScratch.PPC64LE

/-!
# Blowfish on PPC64LE: the functions as emitted

Each function followed by its cleanup (`Impl.Scrub.PPC64LE.scrubAllShared`):
the result's bits, and the bytes of stack its frames use or a few more, which
the cleanup zeroes (none for a function that wipes its own frame before it
releases it). The cleanup also clears the volatile registers, so that the
function returns without secret residue (`Proof/Blowfish/PPC64LE/Scrub.lean`).
-/

@[expose] public section

namespace VG.Impl.Blowfish.PPC64LE.Fn

open VG.Impl.Frame.PPC64LE (framed)

open VG.PPC64LE
open VG.Impl.Scrub.PPC64LE (scrubAllShared)

/-- `vg_blowfish_expand_key`, as emitted. -/
def expandKey : Prog isa :=
  framed (scrubAllShared 0 0
    (Impl.StackScratch.PPC64LE.withStackScratchWiped 80 .r6 6 Impl.Blowfish.PPC64LE.expandKey))

/-- `vg_blowfish_ecb_encrypt`, as emitted. -/
def ecbEncrypt : Prog isa :=
  framed (scrubAllShared 0 384
    (Impl.StackScratch.PPC64LE.withStackScratchWiped 288 .r6 4 Impl.Blowfish.PPC64LE.encrypt))

/-- `vg_blowfish_ecb_decrypt`, as emitted. -/
def ecbDecrypt : Prog isa :=
  framed (scrubAllShared 0 384
    (Impl.StackScratch.PPC64LE.withStackScratchWiped 288 .r6 4 Impl.Blowfish.PPC64LE.decrypt))

/-- `vg_blowfish_cbc_encrypt_chained`, as emitted. -/
def cbcEncryptChained : Prog isa :=
  framed (scrubAllShared 0 0
    (Impl.StackScratch.PPC64LE.withStackScratchWiped 128 .r7 12 Impl.Blowfish.PPC64LE.cbcEncryptChained))

/-- `vg_blowfish_cbc_decrypt_chained`, as emitted. -/
def cbcDecryptChained : Prog isa :=
  framed (scrubAllShared 0 0
    (Impl.StackScratch.PPC64LE.withStackScratchWiped 128 .r7 12 Impl.Blowfish.PPC64LE.cbcDecryptChained))

/-- `vg_blowfish_cfb64_encrypt`, as emitted. -/
def cfbEncrypt : Prog isa :=
  framed (scrubAllShared 0 0
    (Impl.StackScratch.PPC64LE.withStackScratchWiped 128 .r7 12 Impl.Blowfish.PPC64LE.cfbEncrypt))

/-- `vg_blowfish_cfb64_decrypt`, as emitted. -/
def cfbDecrypt : Prog isa :=
  framed (scrubAllShared 0 0
    (Impl.StackScratch.PPC64LE.withStackScratchWiped 128 .r7 12 Impl.Blowfish.PPC64LE.cfbDecrypt))

/-- `vg_blowfish_cfb64_encrypt_final`, as emitted. -/
def cfbEncryptFinal : Prog isa :=
  framed (scrubAllShared 0 0
    (Impl.StackScratch.PPC64LE.withStackScratchWiped 128 .r7 12 Impl.Blowfish.PPC64LE.cfbEncryptFinal))

/-- `vg_blowfish_cfb64_decrypt_final`, as emitted. -/
def cfbDecryptFinal : Prog isa :=
  framed (scrubAllShared 0 0
    (Impl.StackScratch.PPC64LE.withStackScratchWiped 128 .r7 12 Impl.Blowfish.PPC64LE.cfbDecryptFinal))

/-- `vg_blowfish_ofb`, as emitted. -/
def ofb : Prog isa :=
  framed (scrubAllShared 0 0
    (Impl.StackScratch.PPC64LE.withStackScratchWiped 128 .r7 12 Impl.Blowfish.PPC64LE.ofb))

/-- `vg_blowfish_ofb_final`, as emitted. -/
def ofbFinal : Prog isa :=
  framed (scrubAllShared 0 0
    (Impl.StackScratch.PPC64LE.withStackScratchWiped 128 .r7 12 Impl.Blowfish.PPC64LE.ofbFinal))

end VG.Impl.Blowfish.PPC64LE.Fn
