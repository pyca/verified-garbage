module

public import VerifiedGarbage.Proof.AesGcm.RISCV64.Seal
public import VerifiedGarbage.Proof.AesGcm.RISCV64.Contract
public import VerifiedGarbage.Impl.AesGcm.RISCV64
import VerifiedGarbage.Proof.AesGcm.RISCV64.OneEntry
import VerifiedGarbage.Proof.AesGcm.RISCV64.CryptOk
import VerifiedGarbage.Proof.AesGcm.RISCV64.StreamCrypt
import VerifiedGarbage.Proof.AesGcm.RISCV64.StreamFinish
import VerifiedGarbage.Proof.AesGcm.RISCV64.Fn
import VerifiedGarbage.Proof.AesGcm.RISCV64.InitCT
public import VerifiedGarbage.Proof.AesGcm.RISCV64.CTSeal
public import VerifiedGarbage.Proof.AesGcm.RISCV64.CTBase
import VerifiedGarbage.Proof.Framework.RelCTAssoc
import VerifiedGarbage.Proof.Framework.RISCV64.Taint
import VerifiedGarbage.Proof.AesGcm.RISCV64.TextAbsorb
import VerifiedGarbage.Proof.AesGcm.RISCV64.J0
import VerifiedGarbage.Proof.AesGcm.RISCV64.Tag
import VerifiedGarbage.Proof.Gcm.Compose
import VerifiedGarbage.Proof.Cmac.Spec
import VerifiedGarbage.Proof.Framework.RISCV64.Steps
import VerifiedGarbage.Proof.Framework.RISCV64.Spill
import VerifiedGarbage.Proof.Framework.RISCV64.Exec
import VerifiedGarbage.Proof.Framework.Offset
public import VerifiedGarbage.Proof.AesGcm.RISCV64.Verified
public import VerifiedGarbage.Proof.AesGcm.Bitsliced
public import VerifiedGarbage.Proof.Framework.RISCV64.Scrub
public import VerifiedGarbage.Proof.Framework.RISCV64.ScrubSel
public import VerifiedGarbage.Proof.Framework.RISCV64.ScrubProved
public import VerifiedGarbage.Proof.Framework.Registration
public import VerifiedGarbage.Impl.AesGcm.RISCV64.Fn
import VerifiedGarbage.Proof.Aes.RISCV64.CodeLit
import VerifiedGarbage.Proof.Gcm.RISCV64.Lit
import VerifiedGarbage.Proof.Framework.SigEval
import VerifiedGarbage.Proof.Framework.RISCV64.StackScratchArgs
import all Init.Data.Nat.Bitwise.Basic
meta import VerifiedGarbage.Proof.AesGcm.RISCV64.Seal
meta import VerifiedGarbage.Proof.AesGcm.RISCV64.Contract
meta import VerifiedGarbage.Impl.AesGcm.RISCV64
meta import VerifiedGarbage.Proof.AesGcm.RISCV64.OneEntry
meta import VerifiedGarbage.Proof.AesGcm.RISCV64.CryptOk
meta import VerifiedGarbage.Proof.AesGcm.RISCV64.StreamCrypt
meta import VerifiedGarbage.Proof.AesGcm.RISCV64.StreamFinish
meta import VerifiedGarbage.Proof.AesGcm.RISCV64.Fn
meta import VerifiedGarbage.Proof.AesGcm.RISCV64.InitCT
meta import VerifiedGarbage.Proof.AesGcm.RISCV64.CTSeal
meta import VerifiedGarbage.Proof.AesGcm.RISCV64.CTBase
meta import VerifiedGarbage.Proof.Framework.RelCTAssoc
meta import VerifiedGarbage.Proof.Framework.RISCV64.Taint
meta import VerifiedGarbage.Proof.AesGcm.RISCV64.TextAbsorb
meta import VerifiedGarbage.Proof.AesGcm.RISCV64.J0
meta import VerifiedGarbage.Proof.AesGcm.RISCV64.Tag
meta import VerifiedGarbage.Proof.Gcm.Compose
meta import VerifiedGarbage.Proof.Cmac.Spec
meta import VerifiedGarbage.Proof.Framework.RISCV64.Steps
meta import VerifiedGarbage.Proof.Framework.RISCV64.Spill
meta import VerifiedGarbage.Proof.Framework.RISCV64.Exec
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.AesGcm.RISCV64.Verified
meta import VerifiedGarbage.Proof.AesGcm.Bitsliced
meta import VerifiedGarbage.Proof.Framework.RISCV64.Scrub
meta import VerifiedGarbage.Proof.Framework.RISCV64.ScrubSel
meta import VerifiedGarbage.Proof.Framework.RISCV64.ScrubProved
meta import VerifiedGarbage.Proof.Framework.Registration
meta import VerifiedGarbage.Proof.Aes.RISCV64.CodeLit
meta import VerifiedGarbage.Proof.Gcm.RISCV64.Lit
meta import VerifiedGarbage.Proof.Framework.SigEval
meta import VerifiedGarbage.Proof.Framework.RISCV64.StackScratchArgs
meta import VerifiedGarbage.Impl.StackScratch.RISCV64
meta import VerifiedGarbage.Impl.StackScratch.RISCV64.Args

/-!
# AES-GCM on RISC-V: the one-shot functions with the round keys bitsliced

Untrusted: everything here is checked by Lean. `vg_aes_gcm_seal_bitsliced`
is the one-shot `seal` of `Impl/AesGcm/RISCV64.lean` with `bk` as its second
stack argument, loaded into `s7`
once `J₀` (which reads the nonce's length there) is done (`bkLoad`), and
`vg_aes_ctr32_bs` on it for `vg_aes_ctr32` (`oneCryptB`, `oneTagB`). The
buffer's round keys reach those calls through the frames of what runs
before them (`BkIn`, from `CtxSlicedRepr` by `keysAt_of_sliced`).
-/

@[expose] public section

namespace VG.Proof.AesGcm.RISCV64

open VG VG.RISCV64 VG.Impl.AesGcm.RISCV64
open VG.Spec.Aes (bytesAt)
open VG.Spec.Gcm (Block blockAt ctxH ctxCiph ghashInput fullTag zeros padLen j0 inc32 gctr encryptWith toBytes)
open VG.Proof.Gcm (Absorbed)

/-- `bkLoad off`: `s7 := [sp + off]`. -/
theorem bkLoad_ok {s : State} {off : Nat} (ho : off < 2048) (hsa : s.sp.toNat % 16 = 0) (hd : off % 8 = 0)
    (hi : InRegions (s.rd ++ s.wr) (s.sp + BitVec.ofNat 64 off) 8) :
    WP isa (.block (bkLoad off)) s fun s' => s'.gpr .s7 = s.mem.readW (s.sp + BitVec.ofNat 64 off) 64 ∧
      (∀ r, r ≠ .t2 → r ≠ .s7 → s'.gpr r = s.gpr r) ∧ Keeps s s' :=
  Steps.wp_addSp (imm := 0) (by decide) fun sA uA =>
    Steps.wp_ld (off := off) (a := s.sp + BitVec.ofNat 64 off) ho (by rw [uA.gpr, add_ofNat_zero])
      (Spill.al8 (B := s.sp) (by omega_using [hsa]) hd) (by rw [uA.rd, uA.wr]; exact hi) fun sB uB =>
      WP.block_nil ⟨by rw [uB.gpr, uA.mem], fun r h2 h7 => by rw [uB.other r h7, uA.other r h2],
        ⟨by rw [uB.mem, uA.mem], by rw [uB.rd, uA.rd], by rw [uB.wr, uA.wr], by rw [uB.sp, uA.sp]⟩⟩

section
variable {c W sp : Addr} {R : Nat} {Np : Addr} {n : Nat} {Ad A D Ln T : BitVec 64} {kb : Addr}

variable (L : Lay c (W + BitVec.ofNat 64 16) W) (hR : R = 10 ∨ R = 12 ∨ R = 14)
  (hTW : (⟨T, 16⟩ : Region).Disjoint ⟨W, 16⟩) (hsa : sp.toNat % 16 = 0)
  (h8 : ∀ r ∈ RISCV64.j0Frame (W + BitVec.ofNat 64 16) W sp, (⟨sp + BitVec.ofNat 64 8, 8⟩ : Region).Disjoint r)
include L hR hTW hsa h8

end

/-! ## The contracts -/

/-! ## With the working space on the stack

As the plain `seal`'s (`Verified.lean`): its arguments fill `a0`–`a7`, and
`tag` and `bk` arrive on the stack, which the frame copies, followed by the
working space's address (`Verified.stackScratchArgs`). -/

/-! ## Without secret residue

As the streaming functions' (`StreamBs.lean`): followed by the clearing of
the caller-saved registers and of the doublewords of its stack that the
residue analysis finds may differ between two runs. -/

open VG.RISCV64.Scrub

end VG.Proof.AesGcm.RISCV64
