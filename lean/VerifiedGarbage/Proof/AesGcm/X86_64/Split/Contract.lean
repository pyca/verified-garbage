module
public import VerifiedGarbage.Proof.AesGcm.X86_64.Contract
public import VerifiedGarbage.Proof.Gcm.X86_64.Stitch.SpecP
import VerifiedGarbage.Proof.Aes.X86_64.CodeLit
import VerifiedGarbage.Proof.Aes.X86_64.Lit
import VerifiedGarbage.Proof.Framework.Contract


/-!
# AES-GCM `seal_split` on x86-64: the contract the proof is written against

Untrusted: everything here is checked by Lean. `vg_aes_gcm_seal_split`
`(ctx = rdi, rounds = rsi, nonce = rdx, nonce_len = rcx, aad = r8,
aad_len = r9, src = [rsp + 8], src_len = [rsp + 16], dst = [rsp + 24],
len = [rsp + 32], tag = [rsp + 40], work = [rsp + 48])`, for a key context
of kind `M`; the shared contracts of `Spec/Gcm/OutOfPlace.lean` and
`Spec/Gcm/Prepared.lean` imply it. Its calls take the 56 bytes below the
stack pointer: the call of `vg_aes_gcm_encrypt_blocks_to`, its three
arguments on the stack, its return address and the 24 bytes its stack may
take (`BlkToFn.xd`).
-/

@[expose] public section

namespace VG.Proof.AesGcm

open VG VG.X86_64
open VG.Spec.Aes (bytesAt)
open VG.Spec.Gcm (ctxCiph ctxH encryptWith)
open VG.Proof.Gcm.X86_64.Stitch (CtxMode)

/-- The stack `seal_split` uses: three arguments, the return address and
the stack of a call. -/
abbrev stk56 (s : State) : Region := below (s.gpr .rsp) 56

end VG.Proof.AesGcm
