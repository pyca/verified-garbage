module

public import VerifiedGarbage.Impl.Frame.PPC64LE
public import VerifiedGarbage.Impl.Scrub.PPC64LE.ClearAll
public import VerifiedGarbage.Impl.Seed.PPC64LE.ExpandKey
public import VerifiedGarbage.Impl.Seed.PPC64LE.FbFinal
public import VerifiedGarbage.Impl.Seed.PPC64LE.Modes
public import VerifiedGarbage.Impl.StackScratch.PPC64LE
public import VerifiedGarbage.Spec.Seed

/-!
# Seed on PPC64LE: the functions as emitted

Each function followed by its cleanup (`Impl.Scrub.PPC64LE.scrubAllShared`, or
`scrubAll` where a call would save little): the result's bits, and the bytes
of stack its frames use or a few more, which the cleanup zeroes (none for a
function that wipes its own frame before it releases it). The cleanup also
clears the volatile registers, so that the function returns without secret
residue (`Proof/Seed/PPC64LE/Scrub.lean`).
-/

@[expose] public section

namespace VG.Impl.Seed.PPC64LE.Fn

open VG.Impl.Frame.PPC64LE (framed)

open VG.PPC64LE
open VG.Impl.Scrub.PPC64LE (scrubAll scrubAllShared Clear)

/-- The registers wiped after the key schedule. -/
def keyClear : Clear :=
  ⟨false, false, [.r4, .r6, .r7, .r8, .r9, .r10, .r11], false,
   [.v0, .v1, .v2, .v5, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17], []⟩

/-- The registers wiped after one block at a time. -/
def oneClear : Clear :=
  ⟨true, true, [.r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
   [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17],
   [.vs0, .vs1, .vs2, .vs3]⟩

/-- The registers wiped after sixteen blocks at a time. -/
def wideClear : Clear :=
  ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
   [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17, .v18, .v19],
   [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12, .vs13]⟩

/-- `vg_seed_expand_key`, as emitted. -/
def expandKey : Prog isa :=
  scrubAll 0 0 keyClear
    Impl.Seed.PPC64LE.expandKey

/-- `vg_seed_ecb_encrypt`, as emitted. -/
def ecbEncrypt : Prog isa :=
  framed (scrubAllShared 0 384
    (Impl.StackScratch.PPC64LE.withStackScratchWiped 288 .r6 32 (Impl.Seed.PPC64LE.ecbCall .encrypt)))

/-- `vg_seed_ecb_decrypt`, as emitted. -/
def ecbDecrypt : Prog isa :=
  framed (scrubAllShared 0 384
    (Impl.StackScratch.PPC64LE.withStackScratchWiped 288 .r6 32 (Impl.Seed.PPC64LE.ecbCall .decrypt)))

/-- `vg_seed_cbc_encrypt_chained`, as emitted. -/
def cbcEncryptChained : Prog isa :=
  framed (scrubAllShared 0 0
    (Impl.StackScratch.PPC64LE.withStackScratchWiped 352 .r7 40 Impl.Seed.PPC64LE.cbcEncryptChained))

/-- `vg_seed_cbc_decrypt_chained`, as emitted. -/
def cbcDecryptChained : Prog isa :=
  framed (scrubAllShared 0 0
    (Impl.StackScratch.PPC64LE.withStackScratchWiped 592 .r7 70 Impl.Seed.PPC64LE.cbcDecryptChained))

/-- `vg_seed_cfb128_encrypt`, as emitted. -/
def cfbEncrypt : Prog isa :=
  framed (scrubAllShared 0 0
    (Impl.StackScratch.PPC64LE.withStackScratchWiped 352 .r7 40 Impl.Seed.PPC64LE.cfbEncrypt))

/-- `vg_seed_cfb128_decrypt`, as emitted. -/
def cfbDecrypt : Prog isa :=
  framed (scrubAllShared 0 0
    (Impl.StackScratch.PPC64LE.withStackScratchWiped 592 .r7 70 Impl.Seed.PPC64LE.cfbDecrypt))

/-- `vg_seed_cfb128_encrypt_final`, as emitted. -/
def cfbEncryptFinal : Prog isa :=
  framed (scrubAllShared 0 0
    (Impl.StackScratch.PPC64LE.withStackScratchWiped 352 .r7 40 Impl.Seed.PPC64LE.cfbEncryptFinal))

/-- `vg_seed_cfb128_decrypt_final`, as emitted. -/
def cfbDecryptFinal : Prog isa :=
  framed (scrubAllShared 0 0
    (Impl.StackScratch.PPC64LE.withStackScratchWiped 352 .r7 40 Impl.Seed.PPC64LE.cfbDecryptFinal))

/-- `vg_seed_ofb`, as emitted. -/
def ofb : Prog isa :=
  framed (scrubAllShared 0 0
    (Impl.StackScratch.PPC64LE.withStackScratchWiped 352 .r7 40 Impl.Seed.PPC64LE.ofb))

/-- `vg_seed_ofb_final`, as emitted. -/
def ofbFinal : Prog isa :=
  framed (scrubAllShared 0 0
    (Impl.StackScratch.PPC64LE.withStackScratchWiped 352 .r7 40 Impl.Seed.PPC64LE.ofbFinal))

end VG.Impl.Seed.PPC64LE.Fn
