module

public import VerifiedGarbage.Impl.Frame.PPC64LE
public import VerifiedGarbage.Impl.CallLr.PPC64LE
public import VerifiedGarbage.Impl.Camellia.PPC64LE.CtrFinal
public import VerifiedGarbage.Impl.Camellia.PPC64LE.Ecb
public import VerifiedGarbage.Impl.Camellia.PPC64LE.ExpandKey
public import VerifiedGarbage.Impl.Camellia.PPC64LE.FbFinal
public import VerifiedGarbage.Impl.Camellia.PPC64LE.Modes
public import VerifiedGarbage.Impl.Scrub.PPC64LE.ClearAll
public import VerifiedGarbage.Impl.StackScratch.PPC64LE

/-!
# Camellia on PPC64LE: the functions as emitted

Each function followed by its cleanup (`Impl.Scrub.PPC64LE.scrubAllShared`, or
`scrubAll` where a call would save little): the result's bits, and the bytes
of stack its frames use or a few more, which the cleanup zeroes (none for a
function that wipes its own frame before it releases it). The cleanup also
clears the volatile registers, so that the function returns without secret
residue (`Proof/Camellia/PPC64LE/Scrub.lean`).
-/

@[expose] public section

namespace VG.Impl.Camellia.PPC64LE.Fn

open VG.Impl.Frame.PPC64LE (framed)

open VG.PPC64LE
open VG.Impl.Scrub.PPC64LE (scrubAll scrubAllShared Clear)
open VG.Impl.CallLr.PPC64LE (callLr)

/-- The registers wiped after the key schedule. -/
def keyClear : Clear :=
  ⟨true, true, [.r4, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
   [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17, .v18, .v19],
   [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs10, .vs11, .vs12]⟩

/-- `vg_camellia_cbc_encrypt_chained`, as emitted. -/
def cbcEnc : Prog isa :=
  framed (scrubAllShared 0 0
    (Impl.StackScratch.PPC64LE.withStackScratchWiped 224 .r8 24 Impl.Camellia.PPC64LE.cbcEncryptChained))

/-- `vg_camellia_cbc_decrypt_chained`, as emitted. -/
def cbcDec : Prog isa :=
  framed (scrubAllShared 0 0
    (Impl.StackScratch.PPC64LE.withStackScratchWiped 224 .r8 24 Impl.Camellia.PPC64LE.cbcDecryptChained))

/-- `vg_camellia_expand_key`, as emitted. -/
def expandKey : Prog isa :=
  scrubAll 0 0 keyClear
    Impl.Camellia.PPC64LE.expandKey

/-- `vg_camellia_ecb_encrypt`, as emitted. -/
def ecbEnc : Prog isa :=
  framed (scrubAllShared 0 0
    (Impl.StackScratch.PPC64LE.withStackScratchWiped 64 .r7 4 (Impl.Camellia.PPC64LE.ecb .encrypt)))

/-- `vg_camellia_ecb_decrypt`, as emitted. -/
def ecbDec : Prog isa :=
  framed (scrubAllShared 0 0
    (Impl.StackScratch.PPC64LE.withStackScratchWiped 64 .r7 4 (Impl.Camellia.PPC64LE.ecb .decrypt)))

/-- `vg_camellia_cfb128_encrypt`, as emitted. -/
def cfbEnc : Prog isa :=
  framed (scrubAllShared 0 0
    (Impl.StackScratch.PPC64LE.withStackScratchWiped 224 .r8 24 Impl.Camellia.PPC64LE.cfbEncrypt))

/-- `vg_camellia_cfb128_decrypt`, as emitted. -/
def cfbDec : Prog isa :=
  framed (scrubAllShared 0 0
    (Impl.StackScratch.PPC64LE.withStackScratchWiped 224 .r8 24 Impl.Camellia.PPC64LE.cfbDecrypt))

/-- `vg_camellia_cfb128_encrypt_final`, as emitted. -/
def cfbEncFinal : Prog isa :=
  framed (scrubAllShared 0 0
    (Impl.StackScratch.PPC64LE.withStackScratchWiped 224 .r8 24 Impl.Camellia.PPC64LE.cfbEncryptFinal))

/-- `vg_camellia_cfb128_decrypt_final`, as emitted. -/
def cfbDecFinal : Prog isa :=
  framed (scrubAllShared 0 0
    (Impl.StackScratch.PPC64LE.withStackScratchWiped 224 .r8 24 Impl.Camellia.PPC64LE.cfbDecryptFinal))

/-- `vg_camellia_ofb`, as emitted. -/
def ofb : Prog isa :=
  framed (scrubAllShared 0 0
    (Impl.StackScratch.PPC64LE.withStackScratchWiped 224 .r8 24 Impl.Camellia.PPC64LE.ofb))

/-- `vg_camellia_ofb_final`, as emitted. -/
def ofbFinal : Prog isa :=
  framed (scrubAllShared 0 0
    (Impl.StackScratch.PPC64LE.withStackScratchWiped 224 .r8 24 Impl.Camellia.PPC64LE.ofbFinal))

/-- `vg_camellia_ctr`, as emitted: a call of its code, the internal function
`vg_camellia_ctr_entry` that `vg_camellia_ctr_final` also calls, in a frame
that keeps the link register (`callLr`). -/
def ctr : Prog isa :=
  framed (scrubAllShared 0 384
    (callLr "vg_camellia_ctr_entry" Impl.Camellia.PPC64LE.ctrFn))

/-- `vg_camellia_ctr_final`, as emitted. -/
def ctrFinal : Prog isa :=
  framed (scrubAllShared 0 384
    (Impl.StackScratch.PPC64LE.withStackScratchWiped 112 .r8 10 Impl.Camellia.PPC64LE.ctrFinal))

end VG.Impl.Camellia.PPC64LE.Fn
