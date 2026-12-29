module

public import VerifiedGarbage.Impl.Frame.X86
public import VerifiedGarbage.Impl.AesCbc.X86
public import VerifiedGarbage.Impl.AesCbc.X86.Groups
public import VerifiedGarbage.Impl.CallWipe.X86
public import VerifiedGarbage.Impl.Zeroize.X86
public import VerifiedGarbage.Impl.Scrub.X86

/-!
# AES-CBC on x86, zeroing its scratch

`vg_aes_cbc_encrypt` and `vg_aes_cbc_decrypt` for a blocks implementation
`b` that writes only the first `w` bytes of its working space: the CBC code
around `b` that zeroes what it saves in `scratch` (`encryptZ` in
`Impl/AesCbc/X86.lean`), or saves nothing there (`Groups.framed` in
`Impl/AesCbc/X86/Groups.lean`), which leaves of `scratch` only those `w` bytes
changed; where `w = 0`, that code itself, and otherwise a call of it (the
internal functions `vg_aes_cbc_encrypt_unwiped` and
`vg_aes_cbc_decrypt_unwiped`, with the variant's suffix), then of
`vg_zeroize`'s code (the internal `vg_zeroize_core`) on the first `w` bytes
of `scratch` (the sixth argument).
With AES-NI the CBC decryption code is not around `b`: it is that of
`Impl/AesCbc/X86/Decrypt.lean`, which writes only the first 240 bytes of
`scratch`, wrapped the same way. Encryption's, where `b` has a chain, is
`encryptChain`, which writes only what the chain does: with AES-NI none, and
it is not wrapped.
-/

@[expose] public section

namespace VG.Impl.AesCbc.X86.Wiped

open VG.X86
open VG.Impl.Aes.X86 (Blocks)

/-- A call of `name`, whose code is `body`, with the six stack arguments,
then of `vg_zeroize`'s code (the internal `vg_zeroize_core`) on the first
`n` bytes of `scratch`. -/
def wiped (name : String) (body : Prog isa) (n : Nat) : Prog isa :=
  Impl.CallWipe.X86.callWipe 6 5 n name body "vg_zeroize_core" Impl.Zeroize.X86.zeroize

/-- `vg_aes_cbc_encrypt` with the CBC code `body` (`encryptZ` around a blocks
implementation, or `encryptChain`), whose variant's suffix is `suffix`,
zeroing the first `w` bytes of `scratch`. -/
def encrypt (body : Prog isa) (suffix : String) (w : Nat) : Prog isa :=
  wiped ("vg_aes_cbc_encrypt_unwiped" ++ suffix) body w

/-- `vg_aes_cbc_decrypt` with the CBC code `body` (`Groups.framed` around a blocks
implementation, or the code of `Impl/AesCbc/X86/Decrypt.lean`), whose
variant's suffix is `suffix`, zeroing the first `w` bytes of `scratch`. -/
def decrypt (body : Prog isa) (suffix : String) (w : Nat) : Prog isa :=
  wiped ("vg_aes_cbc_decrypt_unwiped" ++ suffix) body w

end VG.Impl.AesCbc.X86.Wiped

/-! ## The functions as emitted

`vg_aes_cbc_encrypt` and `vg_aes_cbc_decrypt` with the CBC code `body`,
which writes the first `w` bytes of `scratch`, then their cleanup
(`Impl.Scrub.X86.scrubAll 0 W`): where `w = 0`, `body` itself with `W` its
stack (24 bytes in encryption, `k` in decryption); otherwise the call of it,
then of `vg_zeroize` on those bytes, with `W` 48 bytes more. The cleanup zeroes those `W` bytes of stack below `esp` and clears
the registers a callee may change, so that it returns without secret
residue. A function that calls others keeps a frame record. -/

namespace VG.Impl.AesCbc.X86.Fn

open VG.X86

/-- `vg_aes_cbc_encrypt` with the CBC code `body` of the variant `suffix`,
which writes the first `w` bytes of `scratch`, as emitted. -/
def encrypt (body : Prog isa) (suffix : String) (w : Nat) : Prog isa :=
  if w = 0 then Impl.Scrub.X86.scrubAll 0 24 body
  else Impl.Frame.X86.framed 6 (Impl.Scrub.X86.scrubAll 0 72 (Impl.AesCbc.X86.Wiped.encrypt body suffix w))

/-- `decrypt` without its frame record. -/
def decryptBody (body : Prog isa) (suffix : String) (w k : Nat) : Prog isa :=
  if w = 0 then Impl.Scrub.X86.scrubAll 0 k body
  else Impl.Scrub.X86.scrubAll 0 (k + 48) (Impl.AesCbc.X86.Wiped.decrypt body suffix w)

/-- `vg_aes_cbc_decrypt` with the CBC code `body` of the variant `suffix`,
which writes the first `w` bytes of `scratch` and uses `k` bytes of stack, as
emitted. -/
def decrypt (body : Prog isa) (suffix : String) (w k : Nat) : Prog isa :=
  Impl.Frame.X86.framed 6 (decryptBody body suffix w k)

end VG.Impl.AesCbc.X86.Fn
