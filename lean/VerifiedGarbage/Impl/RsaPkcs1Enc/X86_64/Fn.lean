module

public import VerifiedGarbage.Impl.Scrub.X86_64.Fn
public import VerifiedGarbage.Impl.Scrub.X86_64.InRecord
public import VerifiedGarbage.Impl.Frame.X86_64
public import VerifiedGarbage.Impl.ForwardCall.X86_64
public import VerifiedGarbage.Impl.RsaPkcs1Enc.X86_64.Random

/-! # RSAES-PKCS1-v1_5 on x86-64: the functions as emitted

Each function over the implementations it calls, then its cleanup
(`Impl.Scrub.X86_64.scrubAll v rb n`) at the level `v` of the vector
instructions of its code and theirs: every vector register at that level and
every caller-saved register but the `rb` bits of the result cleared, and the
`n` bytes of stack its frames and calls use zeroed.
-/

@[expose] public section

namespace VG.Impl.RsaPkcs1Enc.X86_64.Fn

open VG.X86_64
open VG.Impl.Scrub.X86_64 (VecLevel scrubAll)

/-- `Spec.RsaPkcs1Enc.encryptRandomApi`'s function as emitted, over the
encryption `enc` named `encName`: a frame record in Go's shape, and in it a
forwarding call that copies the nine stack arguments to the code,
`vg_rsa_pkcs1_encrypt_random_body` with the variant's `suffix`, then the
cleanup of the whole stack (`scrubAllRec`, which keeps its 32-byte stores
where they were without the record). -/
def encryptRandom (v : VecLevel) (suffix encName : String) (enc : Prog isa) : Prog isa :=
  Impl.Frame.X86_64.goFramed <| Impl.Scrub.X86_64.scrubAllRec v 32 (2296 + 104 + 8) <|
    ForwardCall.X86_64.forwardG 104 16 9 ("vg_rsa_pkcs1_encrypt_random_body" ++ suffix) (Random.code encName enc)

end VG.Impl.RsaPkcs1Enc.X86_64.Fn
