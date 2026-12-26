module

public import VerifiedGarbage.Impl.CallLr.PPC64LE
public import VerifiedGarbage.Impl.Frame.PPC64LE
public import VerifiedGarbage.Impl.Scrub.PPC64LE
public import VerifiedGarbage.Impl.Sm4.PPC64LE.Ctr
public import VerifiedGarbage.Impl.Sm4.PPC64LE.CtrFinal
public import VerifiedGarbage.Impl.Sm4.PPC64LE.Ecb
public import VerifiedGarbage.Impl.Sm4.PPC64LE.ExpandKey
public import VerifiedGarbage.Impl.Sm4.PPC64LE.FbFinal
public import VerifiedGarbage.Impl.Sm4.PPC64LE.Modes
public import VerifiedGarbage.Impl.StackScratch.PPC64LE

/-!
# Sm4 on PPC64LE: the functions as emitted

Each function followed by its cleanup (`Impl.Scrub.PPC64LE.scrubAll`): the
result's bits, the bytes of stack its frames use, which the cleanup zeroes
(none for a function that wipes its own frame before it releases it), and the
volatile registers it writes, which the cleanup clears, so that it returns
without secret residue (`Proof/Sm4/PPC64LE/Scrub.lean`).
-/

@[expose] public section

namespace VG.Impl.Sm4.PPC64LE.Fn

open VG.Impl.Frame.PPC64LE (framed)

open VG.PPC64LE
open VG.Impl.Scrub.PPC64LE (scrubAll)
open VG.Impl.CallLr.PPC64LE (callLr)

/-- `vg_sm4_expand_key`, as emitted. -/
def expandKey : Prog isa :=
  framed (scrubAll 0 0 ⟨true, false, [.r4, .r5, .r8, .r9, .r10, .r11, .r12], false, [], []⟩
    (Impl.StackScratch.PPC64LE.withStackScratchWiped 3264 .r5 404 Impl.Sm4.PPC64LE.expandKeyCall))

/-- `vg_sm4_ecb_encrypt`, as emitted. -/
def ecbEncrypt : Prog isa :=
  framed (scrubAll 0 0 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [], []⟩
    (Impl.StackScratch.PPC64LE.withStackScratchWiped 3280 .r6 406 (Impl.Sm4.PPC64LE.ecb .encrypt)))

/-- `vg_sm4_ecb_decrypt`, as emitted. -/
def ecbDecrypt : Prog isa :=
  framed (scrubAll 0 0 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [], []⟩
    (Impl.StackScratch.PPC64LE.withStackScratchWiped 3280 .r6 406 (Impl.Sm4.PPC64LE.ecb .decrypt)))

/-- `vg_sm4_cbc_encrypt_chained`, as emitted. -/
def cbcEncrypt : Prog isa :=
  framed (scrubAll 0 0 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [.v0, .v1, .v12, .v13, .v14, .v15], []⟩
    (Impl.StackScratch.PPC64LE.withStackScratchWiped 3296 .r7 408 Impl.Sm4.PPC64LE.cbcEncryptChained))

/-- `vg_sm4_cbc_decrypt_chained`, as emitted. -/
def cbcDecrypt : Prog isa :=
  framed (scrubAll 0 0 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [.v0, .v1, .v12, .v13, .v14, .v15], []⟩
    (Impl.StackScratch.PPC64LE.withStackScratchWiped 3296 .r7 408 Impl.Sm4.PPC64LE.cbcDecryptChained))

/-- `vg_sm4_cfb128_encrypt`, as emitted. -/
def cfbEncrypt : Prog isa :=
  framed (scrubAll 0 0 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [.v0, .v1, .v12, .v13, .v14, .v15], []⟩
    (Impl.StackScratch.PPC64LE.withStackScratchWiped 3296 .r7 408 Impl.Sm4.PPC64LE.cfbEncrypt))

/-- `vg_sm4_cfb128_decrypt`, as emitted. -/
def cfbDecrypt : Prog isa :=
  framed (scrubAll 0 0 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [.v0, .v1, .v12, .v13, .v14, .v15], []⟩
    (Impl.StackScratch.PPC64LE.withStackScratchWiped 3296 .r7 408 Impl.Sm4.PPC64LE.cfbDecrypt))

/-- `vg_sm4_cfb128_encrypt_final`, as emitted. -/
def cfbEncryptFinal : Prog isa :=
  framed (scrubAll 0 0 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [.v0, .v1, .v12, .v13, .v14, .v15], []⟩
    (Impl.StackScratch.PPC64LE.withStackScratchWiped 3296 .r7 408 Impl.Sm4.PPC64LE.cfbEncryptFinal))

/-- `vg_sm4_cfb128_decrypt_final`, as emitted. -/
def cfbDecryptFinal : Prog isa :=
  framed (scrubAll 0 0 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [.v0, .v1, .v12, .v13, .v14, .v15], []⟩
    (Impl.StackScratch.PPC64LE.withStackScratchWiped 3296 .r7 408 Impl.Sm4.PPC64LE.cfbDecryptFinal))

/-- `vg_sm4_ofb`, as emitted. -/
def ofb : Prog isa :=
  framed (scrubAll 0 0 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [.v0, .v1, .v12, .v13, .v14, .v15], []⟩
    (Impl.StackScratch.PPC64LE.withStackScratchWiped 3296 .r7 408 Impl.Sm4.PPC64LE.ofb))

/-- `vg_sm4_ofb_final`, as emitted. -/
def ofbFinal : Prog isa :=
  framed (scrubAll 0 0 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [.v0, .v1, .v12, .v13, .v14, .v15], []⟩
    (Impl.StackScratch.PPC64LE.withStackScratchWiped 3296 .r7 408 Impl.Sm4.PPC64LE.ofbFinal))

/-- `vg_sm4_ctr`, as emitted: a call of its code, the internal function
`vg_sm4_ctr_entry` that `vg_sm4_ctr_final` also calls, in a frame that keeps
the link register (`callLr`). -/
def ctr : Prog isa :=
  framed (scrubAll 0 3344 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [.v0, .v1, .v12, .v13, .v14, .v15], []⟩
    (callLr "vg_sm4_ctr_entry" Impl.Sm4.PPC64LE.ctrFn))

/-- `vg_sm4_ctr_final`, as emitted. -/
def ctrFinal : Prog isa :=
  framed (scrubAll 0 3408 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [.v0, .v1, .v12, .v13, .v14, .v15], []⟩
    (Impl.StackScratch.PPC64LE.withStackScratchWiped 112 .r7 10 Impl.Sm4.PPC64LE.ctrFinal))

end VG.Impl.Sm4.PPC64LE.Fn
