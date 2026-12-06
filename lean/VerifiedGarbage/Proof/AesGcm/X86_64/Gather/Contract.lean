module
public import VerifiedGarbage.Proof.Gcm.PrecomputedContract
public import VerifiedGarbage.Proof.AesGcm.X86_64.Contract
public import VerifiedGarbage.Proof.AesGcm.Rounds
public import VerifiedGarbage.Proof.Gcm.X86_64.Stitch.SpecP
public import VerifiedGarbage.Spec.Gcm.OutOfPlace
import VerifiedGarbage.Proof.Aes.X86_64.CodeLit
import VerifiedGarbage.Proof.Aes.X86_64.Lit
import VerifiedGarbage.Proof.Framework.Contract


/-!
# AES-GCM one-shot encryption out of place, from a list of slices, x86-64: the contract's parts

Untrusted: everything here is checked by Lean. For `vg_aes_gcm_seal_gather`,
`(ctx = rdi, rounds = rsi, nonce = rdx, nonce_len = rcx, aad = r8,
aad_len = r9, src = [rsp + 8], src_count = [rsp + 16], dst = [rsp + 24],
len = [rsp + 32], tag = [rsp + 40], work = [rsp + 48])`: what two runs agree
on (`sealGatherPub`) and what it leaves (`sealGatherPostG`).
-/

@[expose] public section

namespace VG.Proof.AesGcm

open VG VG.X86_64
open VG.Spec.Aes (bytesAt)
open VG.Spec.Gcm (ctxCiph ctxH encryptWith gathered gatheredLen)
open VG.Proof.Gcm.X86_64.Stitch (CtxMode)

/-- What two runs agree on: the arguments but the scratch's contents, and the
descriptors. -/
def sealGatherPub (s₁ s₂ : State) : Prop :=
  s₁.gpr .rdi = s₂.gpr .rdi ∧ s₁.gpr .rsi = s₂.gpr .rsi ∧ s₁.gpr .rdx = s₂.gpr .rdx ∧
    s₁.gpr .rcx = s₂.gpr .rcx ∧ s₁.gpr .r8 = s₂.gpr .r8 ∧ s₁.gpr .r9 = s₂.gpr .r9 ∧
    s₁.gpr .rsp = s₂.gpr .rsp ∧ arg s₁ 0 = arg s₂ 0 ∧ arg s₁ 1 = arg s₂ 1 ∧ arg s₁ 2 = arg s₂ 2 ∧
    arg s₁ 3 = arg s₂ 3 ∧ arg s₁ 4 = arg s₂ 4 ∧ arg s₁ 5 = arg s₂ 5 ∧
    (∀ i < (arg s₁ 1).toNat * 16, s₁.mem (arg s₁ 0 + BitVec.ofNat 64 i) = s₂.mem (arg s₁ 0 + BitVec.ofNat 64 i)) ∧
    s₁.mxcsr = s₂.mxcsr

/-- What `vg_aes_gcm_seal_gather` leaves: `sealGatherPost`. -/
def sealGatherPostG (s s' : State) : Prop :=
  encryptWith (ctxCiph s.mem (s.gpr .rdi) (s.gpr .rsi).toNat) (ctxH s.mem (s.gpr .rdi)) 16
      (bytesAt s.mem (s.gpr .rdx) (s.gpr .rcx).toNat) (gathered 64 s.mem (arg s 0) (arg s 1).toNat)
      (bytesAt s.mem (s.gpr .r8) (s.gpr .r9).toNat) =
    (bytesAt s'.mem (arg s 2) (arg s 3).toNat, bytesAt s'.mem (arg s 4) 16)

end VG.Proof.AesGcm
