module

public import VerifiedGarbage.Proof.ChaCha20Poly1305.X86_64.Gather.Copy
import VerifiedGarbage.Proof.AesGcm.X86_64.Mask
public import VerifiedGarbage.Impl.AesGcm.X86_64.SealGather
import VerifiedGarbage.Proof.AesGcm.X86_64.Run
import VerifiedGarbage.Proof.AesGcm.X86_64.Arith
import VerifiedGarbage.Proof.AesGcm.X86_64.Env
import VerifiedGarbage.Proof.AesGcm.X86_64.Loops
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.TaintBatch
import VerifiedGarbage.Proof.AesGcm.X86_64.Callee

/-!
# AES-GCM on x86-64: rounding a length down to whole blocks

Untrusted: everything here is checked by Lean. `16 ⌊n / 16⌋`, computed by
shifting right and then left by 4, for any `n` that fits in 64 bits
(`round16`).
-/

@[expose] public section

set_option linter.unusedSimpArgs false

namespace VG.Proof.AesGcm.X86_64.Gather

open VG VG.X86_64 VG.X86_64.RegUpd VG.Impl.AesGcm.X86_64 VG.Impl.AesGcm.X86_64.SealGather VG.WriteBytes
open VG.Proof.AesGcm.X86_64 (ea_idx succ_ofNat in_of_covers length_bytesAt bytesAt_add ofNat_add_ofNat bytesAt_frame
  imm_eq offset_nat sub_beq src_kept bytesAt_succ toNat_ofNat_of_lt)
open VG.Proof.ChaCha20Poly1305.X86_64.Gather (CopyPost)
open VG.Proof.AesGcm.X86_64.Short (writeW_readW128 CopyPre in_of_covers16 shl_ofNat)
open VG.Spec.Aes (bytesAt)

/-- `16 ⌊n / 16⌋`, by shifts, for any `n` that fits. -/
theorem round16 {n : Nat} (hn : n < 2 ^ 64) : BitVec.ofNat 64 n >>> 4 <<< 4 = BitVec.ofNat 64 (16 * (n / 16)) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, toNat_ofNat_of_lt hn, toNat_ofNat_of_lt (by omega_arith),
    Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega_arith)]
  omega_arith

end VG.Proof.AesGcm.X86_64.Gather
