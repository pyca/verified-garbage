module

public import VerifiedGarbage.Impl.Frame.X86_64
public import VerifiedGarbage.Impl.Scrub.X86_64.Fn
public import VerifiedGarbage.Impl.StackScratch.X86_64
public import VerifiedGarbage.Impl.TripleDes.X86_64.Batch
public import VerifiedGarbage.Impl.TripleDes.X86_64.Cbc
public import VerifiedGarbage.Impl.TripleDes.X86_64.EcbCall
public import VerifiedGarbage.Impl.TripleDes.X86_64.ExpandKey
public import VerifiedGarbage.Impl.TripleDes.X86_64.Fb
public import VerifiedGarbage.Impl.TripleDes.X86_64.FbFinal

/-! # TripleDes on x86-64: the functions as emitted

Each function, then its cleanup (`Impl.Scrub.X86_64.scrubSel v rb n rs`, or
`scrubAll v rb n` where the residue analysis does not follow the code): every
vector register at the level `v` and every caller-saved register but the `rb`
bits of the result cleared, and of the `n` bytes of stack its frames use, the
runs of granules `rs` that the residue analysis (`X86_64.RTaint`) finds may
differ between two runs, or all of them, zeroed.
-/

@[expose] public section

namespace VG.Impl.TripleDes.X86_64.Fn

open VG.X86_64
open VG.Impl.Scrub.X86_64 (scrubSel scrubAll)

/-- `Spec.TripleDes.expandKeyApi`'s function as emitted. -/
def expandKey.body : Prog isa :=
  scrubSel .sse 0 528 [(8, 1)]
    (Impl.StackScratch.X86_64.withStackScratchWiped 520 .rcx 64 Impl.TripleDes.X86_64.Key.expandKeyCall)

/-- `expandKey.body` in a frame with a record (`Impl.Frame.X86_64.framed`). -/
def expandKey : Prog isa := Impl.Frame.X86_64.framed expandKey.body

/-- `Spec.TripleDes.cbcEncryptChainedApi`'s function as emitted. -/
def cbcEncrypt.body : Prog isa :=
  scrubSel .sse 0 984 [(0, 1)]
    (Impl.StackScratch.X86_64.withStackScratchWiped 976 .r8 121 Impl.TripleDes.X86_64.cbcEncryptChained)

/-- `cbcEncrypt.body` in a frame with a record (`Impl.Frame.X86_64.framed`). -/
def cbcEncrypt : Prog isa := Impl.Frame.X86_64.framed cbcEncrypt.body

/-- `Spec.TripleDes.cfbEncryptApi`'s function as emitted. -/
def cfbEncrypt.body : Prog isa :=
  scrubSel .sse 0 984 [(0, 1)]
    (Impl.StackScratch.X86_64.withStackScratchWiped 976 .r8 121 Impl.TripleDes.X86_64.cfbEncrypt)

/-- `cfbEncrypt.body` in a frame with a record (`Impl.Frame.X86_64.framed`). -/
def cfbEncrypt : Prog isa := Impl.Frame.X86_64.framed cfbEncrypt.body

/-- `Spec.TripleDes.cfbEncryptFinalApi`'s function as emitted. -/
def cfbEncryptFinal.body : Prog isa :=
  scrubSel .sse 0 984 [(0, 1)]
    (Impl.StackScratch.X86_64.withStackScratchWiped 976 .r8 121 Impl.TripleDes.X86_64.cfbEncryptFinal)

/-- `cfbEncryptFinal.body` in a frame with a record (`Impl.Frame.X86_64.framed`). -/
def cfbEncryptFinal : Prog isa := Impl.Frame.X86_64.framed cfbEncryptFinal.body

/-- `Spec.TripleDes.cfbDecryptFinalApi`'s function as emitted. -/
def cfbDecryptFinal.body : Prog isa :=
  scrubSel .sse 0 984 [(0, 1)]
    (Impl.StackScratch.X86_64.withStackScratchWiped 976 .r8 121 Impl.TripleDes.X86_64.cfbDecryptFinal)

/-- `cfbDecryptFinal.body` in a frame with a record (`Impl.Frame.X86_64.framed`). -/
def cfbDecryptFinal : Prog isa := Impl.Frame.X86_64.framed cfbDecryptFinal.body

/-- `Spec.TripleDes.cfb8EncryptApi`'s function as emitted. -/
def cfb8Encrypt.body : Prog isa :=
  scrubSel .sse 0 984 [(0, 1)]
    (Impl.StackScratch.X86_64.withStackScratchWiped 976 .r8 121 Impl.TripleDes.X86_64.cfb8Encrypt)

/-- `cfb8Encrypt.body` in a frame with a record (`Impl.Frame.X86_64.framed`). -/
def cfb8Encrypt : Prog isa := Impl.Frame.X86_64.framed cfb8Encrypt.body

/-- `Spec.TripleDes.cfb8DecryptApi`'s function as emitted. -/
def cfb8Decrypt.body : Prog isa :=
  scrubSel .sse 0 984 [(0, 1)]
    (Impl.StackScratch.X86_64.withStackScratchWiped 976 .r8 121 Impl.TripleDes.X86_64.cfb8Decrypt)

/-- `cfb8Decrypt.body` in a frame with a record (`Impl.Frame.X86_64.framed`). -/
def cfb8Decrypt : Prog isa := Impl.Frame.X86_64.framed cfb8Decrypt.body

/-- `Spec.TripleDes.ofbApi`'s function as emitted. -/
def ofb.body : Prog isa :=
  scrubSel .sse 0 984 [(0, 1)]
    (Impl.StackScratch.X86_64.withStackScratchWiped 976 .r8 121 Impl.TripleDes.X86_64.ofb)

/-- `ofb.body` in a frame with a record (`Impl.Frame.X86_64.framed`). -/
def ofb : Prog isa := Impl.Frame.X86_64.framed ofb.body

/-- `Spec.TripleDes.ofbFinalApi`'s function as emitted. -/
def ofbFinal.body : Prog isa :=
  scrubSel .sse 0 984 [(0, 1)]
    (Impl.StackScratch.X86_64.withStackScratchWiped 976 .r8 121 Impl.TripleDes.X86_64.ofbFinal)

/-- `ofbFinal.body` in a frame with a record (`Impl.Frame.X86_64.framed`). -/
def ofbFinal : Prog isa := Impl.Frame.X86_64.framed ofbFinal.body

/-- `Spec.TripleDes.ecbEncryptApi`'s function (`_avx512`) as emitted. -/
def ecbEncryptAvx512.body : Prog isa :=
  scrubSel .avx 0 1048 [(16, 40), (672, 24)]
    (Impl.StackScratch.X86_64.withStackScratch 1032 .rcx (Impl.TripleDes.X86_64.EcbCall.avx512 .encrypt))

/-- `ecbEncryptAvx512.body` in a frame with a record (`Impl.Frame.X86_64.framed`), with
records in the functions it calls that call others (`recordCalls`). -/
def ecbEncryptAvx512 : Prog isa := Impl.Frame.X86_64.framed (Impl.Frame.X86_64.recordCalls 2 ecbEncryptAvx512.body)

/-- `Spec.TripleDes.ecbEncryptApi`'s function (`_avx2`) as emitted. -/
def ecbEncryptAvx2.body : Prog isa :=
  scrubSel .avx 0 1048 [(16, 40), (672, 24)]
    (Impl.StackScratch.X86_64.withStackScratch 1032 .rcx (Impl.TripleDes.X86_64.EcbCall.avx2 .encrypt))

/-- `ecbEncryptAvx2.body` in a frame with a record (`Impl.Frame.X86_64.framed`), with
records in the functions it calls that call others (`recordCalls`). -/
def ecbEncryptAvx2 : Prog isa := Impl.Frame.X86_64.framed (Impl.Frame.X86_64.recordCalls 2 ecbEncryptAvx2.body)

/-- `Spec.TripleDes.ecbEncryptApi`'s function as emitted. -/
def ecbEncryptSse.body : Prog isa :=
  scrubSel .sse 0 1048 [(16, 40), (672, 24)]
    (Impl.StackScratch.X86_64.withStackScratch 1032 .rcx (Impl.TripleDes.X86_64.EcbCall.sse .encrypt))

/-- `ecbEncryptSse.body` in a frame with a record (`Impl.Frame.X86_64.framed`), with
records in the functions it calls that call others (`recordCalls`). -/
def ecbEncryptSse : Prog isa := Impl.Frame.X86_64.framed (Impl.Frame.X86_64.recordCalls 2 ecbEncryptSse.body)

/-- `Spec.TripleDes.ecbDecryptApi`'s function (`_avx512`) as emitted. -/
def ecbDecryptAvx512.body : Prog isa :=
  scrubSel .avx 0 1048 [(16, 40), (672, 24)]
    (Impl.StackScratch.X86_64.withStackScratch 1032 .rcx (Impl.TripleDes.X86_64.EcbCall.avx512 .decrypt))

/-- `ecbDecryptAvx512.body` in a frame with a record (`Impl.Frame.X86_64.framed`), with
records in the functions it calls that call others (`recordCalls`). -/
def ecbDecryptAvx512 : Prog isa := Impl.Frame.X86_64.framed (Impl.Frame.X86_64.recordCalls 2 ecbDecryptAvx512.body)

/-- `Spec.TripleDes.ecbDecryptApi`'s function (`_avx2`) as emitted. -/
def ecbDecryptAvx2.body : Prog isa :=
  scrubSel .avx 0 1048 [(16, 40), (672, 24)]
    (Impl.StackScratch.X86_64.withStackScratch 1032 .rcx (Impl.TripleDes.X86_64.EcbCall.avx2 .decrypt))

/-- `ecbDecryptAvx2.body` in a frame with a record (`Impl.Frame.X86_64.framed`), with
records in the functions it calls that call others (`recordCalls`). -/
def ecbDecryptAvx2 : Prog isa := Impl.Frame.X86_64.framed (Impl.Frame.X86_64.recordCalls 2 ecbDecryptAvx2.body)

/-- `Spec.TripleDes.ecbDecryptApi`'s function as emitted. -/
def ecbDecryptSse.body : Prog isa :=
  scrubSel .sse 0 1048 [(16, 40), (672, 24)]
    (Impl.StackScratch.X86_64.withStackScratch 1032 .rcx (Impl.TripleDes.X86_64.EcbCall.sse .decrypt))

/-- `ecbDecryptSse.body` in a frame with a record (`Impl.Frame.X86_64.framed`), with
records in the functions it calls that call others (`recordCalls`). -/
def ecbDecryptSse : Prog isa := Impl.Frame.X86_64.framed (Impl.Frame.X86_64.recordCalls 2 ecbDecryptSse.body)

/-- `Spec.TripleDes.cbcDecryptChainedApi`'s function as emitted, over the
ECB function `code` of the name `name`, at the level `v` of its vector
instructions: its whole frame wiped. -/
def cbcDecrypt.body (v : Impl.Scrub.X86_64.VecLevel) (name : String) (code : Prog isa) : Prog isa :=
  scrubAll v 0 3184
    (Impl.StackScratch.X86_64.withStackScratch 2128 .r8 (Impl.TripleDes.X86_64.Batch.decrypt false name code))

/-- `cbcDecrypt.body` in a frame with a record (`Impl.Frame.X86_64.framed`). -/
def cbcDecrypt (v : Impl.Scrub.X86_64.VecLevel) (name : String) (code : Prog isa) : Prog isa :=
  Impl.Frame.X86_64.framed (Impl.Frame.X86_64.recordCalls 2 (cbcDecrypt.body v name code))

/-- `Spec.TripleDes.cfbDecryptApi`'s function as emitted, over the ECB
function `code` of the name `name`, at the level `v`: its whole frame
wiped. -/
def cfbDecrypt.body (v : Impl.Scrub.X86_64.VecLevel) (name : String) (code : Prog isa) : Prog isa :=
  scrubAll v 0 3184
    (Impl.StackScratch.X86_64.withStackScratch 2128 .r8 (Impl.TripleDes.X86_64.Batch.decrypt true name code))

/-- `cfbDecrypt.body` in a frame with a record (`Impl.Frame.X86_64.framed`). -/
def cfbDecrypt (v : Impl.Scrub.X86_64.VecLevel) (name : String) (code : Prog isa) : Prog isa :=
  Impl.Frame.X86_64.framed (Impl.Frame.X86_64.recordCalls 2 (cfbDecrypt.body v name code))

end VG.Impl.TripleDes.X86_64.Fn
