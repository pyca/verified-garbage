module

public import VerifiedGarbage.Impl.Frame.X86_64
public import VerifiedGarbage.Impl.StackScratch.X86_64
public import VerifiedGarbage.Impl.AesCfb.X86_64.Final
public import VerifiedGarbage.Impl.Aes.X86_64.Callee
public import VerifiedGarbage.Impl.AesCfb.X86_64

public import VerifiedGarbage.Impl.Scrub.X86_64.Fn

/-! # AesCfb on x86-64: the functions as emitted

Each function, generic over the implementations it calls, then its cleanup
(`Impl.Scrub.X86_64.scrubAll v rb n`): every vector register at the level
`v` and every caller-saved register but the `rb` bits of the result
cleared, and the `n` bytes of stack its frames and calls use wiped.
-/

@[expose] public section

namespace VG.Impl.AesCfb.X86_64.Fn

open VG.X86_64
open VG.Impl.Scrub.X86_64 (VecLevel scrubAll)

/-- `Spec.Cfb.aesEncryptApi`'s function as emitted, its cleanup at the level `v`. -/
def cfbEncrypt.body (v : VecLevel) (enc : Impl.Aes.X86_64.Blocks) : Prog isa :=
  scrubAll v 0 8 (Impl.AesCfb.X86_64.encrypt enc)

/-- `cfbEncrypt.body` in a frame with a record (`Impl.Frame.X86_64.framed`). -/
def cfbEncrypt (v : VecLevel) (enc : Impl.Aes.X86_64.Blocks) : Prog isa :=
  Impl.Frame.X86_64.framed (cfbEncrypt.body v enc)

/-- `Spec.Cfb.aesDecryptApi`'s function as emitted, its cleanup at the level `v`. -/
def cfbDecrypt.body (v : VecLevel) (enc : Impl.Aes.X86_64.Blocks) : Prog isa :=
  scrubAll v 0 8 (Impl.AesCfb.X86_64.decrypt enc)

/-- `cfbDecrypt.body` in a frame with a record (`Impl.Frame.X86_64.framed`). -/
def cfbDecrypt (v : VecLevel) (enc : Impl.Aes.X86_64.Blocks) : Prog isa :=
  Impl.Frame.X86_64.framed (cfbDecrypt.body v enc)

/-- `Spec.Cfb.aesEncryptFinalApi`'s function as emitted, its cleanup at the level `v`. -/
def cfbEncryptFinal.body (v : VecLevel) (enc : Impl.Aes.X86_64.Blocks) (suffix : String) : Prog isa :=
  scrubAll v 0 80 (Impl.StackScratch.X86_64.withStackArgScratch 64 0 (Impl.AesCfb.X86_64.encryptFinal enc suffix))

/-- `cfbEncryptFinal.body` in a frame with a record (`Impl.Frame.X86_64.framed`), with
a record in the function it calls that calls others (`recordCalls`). -/
def cfbEncryptFinal (v : VecLevel) (enc : Impl.Aes.X86_64.Blocks) (suffix : String) : Prog isa :=
  Impl.Frame.X86_64.framed (Impl.Frame.X86_64.recordCalls 1 (cfbEncryptFinal.body v enc suffix))

/-- `Spec.Cfb.aesDecryptFinalApi`'s function as emitted, its cleanup at the level `v`. -/
def cfbDecryptFinal.body (v : VecLevel) (enc : Impl.Aes.X86_64.Blocks) (suffix : String) : Prog isa :=
  scrubAll v 0 80 (Impl.StackScratch.X86_64.withStackArgScratch 64 0 (Impl.AesCfb.X86_64.decryptFinal enc suffix))

/-- `cfbDecryptFinal.body` in a frame with a record (`Impl.Frame.X86_64.framed`), with
a record in the function it calls that calls others (`recordCalls`). -/
def cfbDecryptFinal (v : VecLevel) (enc : Impl.Aes.X86_64.Blocks) (suffix : String) : Prog isa :=
  Impl.Frame.X86_64.framed (Impl.Frame.X86_64.recordCalls 1 (cfbDecryptFinal.body v enc suffix))

end VG.Impl.AesCfb.X86_64.Fn
