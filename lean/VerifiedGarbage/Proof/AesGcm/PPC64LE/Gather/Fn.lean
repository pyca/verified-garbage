module

public import VerifiedGarbage.Proof.AesGcm.Rounds
public import VerifiedGarbage.Proof.Gather.PPC64LE.Loop
public import VerifiedGarbage.Spec.Gcm.Contract
public import VerifiedGarbage.TCB.PPC64LE.Target
public import VerifiedGarbage.Proof.Framework.PPC64LE.CallAny
public import VerifiedGarbage.Impl.AesGcm.PPC64LE.SealGather
import VerifiedGarbage.Proof.Framework.Sig
public import VerifiedGarbage.Proof.Framework.PowLit
import VerifiedGarbage.Proof.Framework.Contract
public import VerifiedGarbage.Proof.Framework.PPC64LE.Alloc
public import VerifiedGarbage.TCB.Artifact
import VerifiedGarbage.Proof.AesGcm.CtxFrame
import VerifiedGarbage.Proof.AesGcm.ScratchGather
import VerifiedGarbage.Proof.Cmac.Frame
import VerifiedGarbage.Proof.Gcm.SealGather
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
public import VerifiedGarbage.Spec.Gcm.OutOfPlace
import VerifiedGarbage.Proof.Framework.PPC64LE.Reduce

/-! ### `AesGcm.PPC64LE.Gather.Contract`, which this module and modules that import it used -/

section

/-!
# AES-GCM encryption out of place, from a list of slices, PPC64LE: the contract

Untrusted: everything here is checked by Lean. The contract the proof of
`vg_aes_gcm_seal_gather` is written against, which the shared one
(`Proof.AesGcm.sealGatherRoundsContract`, with the 1424 bytes of stack below the stack
pointer that its frame and its call use) implies (`Gather/Verified.lean`):
`(ctx = r3, rounds = r4, nonce = r5, nonce_len = r6, aad = r7, aad_len = r8,
src = r9, src_count = r10, dst, len, tag)`, the last three in memory
(`stackArg s 0` to `stackArg s 2`). As for ChaCha20-Poly1305
(`Proof/ChaCha20Poly1305/PPC64LE/Gather/Fn.lean`).
-/

@[expose] public section

namespace VG.Proof.AesGcm.PPC64LE.Gather

open VG VG.PPC64LE
open VG.Spec.Aes (bytesAt)
open VG.Spec.Gcm (ctxCiph ctxH encryptWith gathered gatheredLen)

section
variable (s : State)

/-- The arguments. -/
abbrev C : Addr := s.gpr .r3
abbrev Rn : Nat := (s.gpr .r4).toNat
abbrev Nn : Addr := s.gpr .r5
abbrev NL : Nat := (s.gpr .r6).toNat
abbrev Ad : Addr := s.gpr .r7
abbrev AL : Nat := (s.gpr .r8).toNat
abbrev Src : Addr := s.gpr .r9
abbrev Cnt : Nat := (s.gpr .r10).toNat
abbrev Dst : Addr := stackArg s 0
abbrev L : Nat := (stackArg s 1).toNat
abbrev Tg : Addr := stackArg s 2

/-- The regions: the key context, the nonce, the additional data, the
descriptors, the slices they list, the output, the tag, the stack arguments
and the stack below the stack pointer. -/
abbrev cR : Region := ⟨C s, 256⟩
abbrev nR : Region := ⟨Nn s, NL s⟩
abbrev aR : Region := ⟨Ad s, AL s⟩
abbrev dsR : Region := ⟨Src s, Cnt s * 16⟩
abbrev lsR : List Region := Sig.listed 64 s.mem .u8 (Src s) (Cnt s)
abbrev dR : Region := ⟨Dst s, L s⟩
abbrev tgR : Region := ⟨Tg s, 16⟩
abbrev argR : Region := ⟨stackArgAddr s 0, 24⟩
abbrev stkR : Region := ⟨s.sp - BitVec.ofNat 64 1424, 1424⟩

/-- The total length of the first `i` slices, and their bytes. -/
abbrev gl (i : Nat) : Nat := gatheredLen 64 s.mem (Src s) i
abbrev pt (i : Nat) : List Byte := gathered 64 s.mem (Src s) i

end

/-- What the code of `vg_aes_gcm_seal_gather` needs. -/
def gatherPre (s : State) : Prop :=
  s.rd = [cR s, nR s, aR s, dsR s] ++ lsR s ++ [argR s] ∧ s.wr = [dR s, tgR s] ∧
    (cR s).Disjoint (dR s) ∧ (cR s).Disjoint (tgR s) ∧ (nR s).Disjoint (dR s) ∧
    (nR s).Disjoint (tgR s) ∧ (aR s).Disjoint (dR s) ∧ (aR s).Disjoint (tgR s) ∧
    (dsR s).Disjoint (dR s) ∧ (dsR s).Disjoint (tgR s) ∧
    (∀ r ∈ lsR s, r.Disjoint (dR s) ∧ r.Disjoint (tgR s)) ∧
    (dR s).Disjoint (tgR s) ∧ (dR s).Disjoint (argR s) ∧ (tgR s).Disjoint (argR s) ∧
    (stkR s).Disjoint (cR s) ∧ (stkR s).Disjoint (nR s) ∧ (stkR s).Disjoint (aR s) ∧
    (stkR s).Disjoint (dsR s) ∧ (∀ r ∈ lsR s, (stkR s).Disjoint r) ∧ (stkR s).Disjoint (argR s) ∧
    (stkR s).Disjoint (dR s) ∧ (stkR s).Disjoint (tgR s) ∧
    (C s).toNat + 256 ≤ 2 ^ 64 ∧ (Nn s).toNat + NL s ≤ 2 ^ 64 ∧ (Ad s).toNat + AL s ≤ 2 ^ 64 ∧
    (Src s).toNat + Cnt s * 16 ≤ 2 ^ 64 ∧ (∀ r ∈ lsR s, r.base.toNat + r.len ≤ 2 ^ 64) ∧
    (Dst s).toNat + L s ≤ 2 ^ 64 ∧ (Tg s).toNat + 16 ≤ 2 ^ 64 ∧
    1424 ≤ s.sp.toNat ∧ s.sp.toNat + 120 ≤ 2 ^ 64 ∧ (Rn s = 10 ∨ Rn s = 12 ∨ Rn s = 14) ∧ gl s (Cnt s) = L s

/-- What two runs agree on: the arguments and the descriptors. -/
def gatherPub (s₁ s₂ : State) : Prop :=
  s₁.gpr .r3 = s₂.gpr .r3 ∧ s₁.gpr .r4 = s₂.gpr .r4 ∧ s₁.gpr .r5 = s₂.gpr .r5 ∧
    s₁.gpr .r6 = s₂.gpr .r6 ∧ s₁.gpr .r7 = s₂.gpr .r7 ∧ s₁.gpr .r8 = s₂.gpr .r8 ∧
    s₁.gpr .r9 = s₂.gpr .r9 ∧ s₁.gpr .r10 = s₂.gpr .r10 ∧ s₁.sp = s₂.sp ∧ stackArg s₁ 0 = stackArg s₂ 0 ∧
    stackArg s₁ 1 = stackArg s₂ 1 ∧ stackArg s₁ 2 = stackArg s₂ 2 ∧
    ∀ i < Cnt s₁ * 16, s₁.mem (Src s₁ + BitVec.ofNat 64 i) = s₂.mem (Src s₁ + BitVec.ofNat 64 i)

/-- What `vg_aes_gcm_seal_gather` leaves: `sealGatherPost`. -/
def gatherPost (s s' : State) : Prop :=
  encryptWith (ctxCiph s.mem (C s) (Rn s)) (ctxH s.mem (C s)) 16 (bytesAt s.mem (Nn s) (NL s)) (pt s (Cnt s))
      (bytesAt s.mem (Ad s) (AL s)) =
    (bytesAt s'.mem (Dst s) (L s), bytesAt s'.mem (Tg s) 16)

end VG.Proof.AesGcm.PPC64LE.Gather

end

end

/-! ### `AesGcm.PPC64LE.Gather.Callee`, which only this module used -/

section

/-!
# AES-GCM encryption out of place, from a list of slices, PPC64LE: a call's stack argument

Untrusted: everything here is checked by Lean. The one stack argument of a
call (`stackArgs_one`).
-/

@[expose] public section

namespace VG.Proof.AesGcm.PPC64LE.Gather

open VG VG.PPC64LE
open VG.Spec.Aes (bytesAt)
open VG.Spec.Gcm (ctxCiph ctxH encryptWith)

theorem stackArgs_one (s : State) : List.map (stackArg s) (List.range 1) = [stackArg s 0] := rfl

end VG.Proof.AesGcm.PPC64LE.Gather

end

end


/-!
# AES-GCM encryption out of place, from a list of slices, PPC64LE: the layout

Untrusted: everything here is checked by Lean. What `gatherPre` gives
(`lay`): the 1424 bytes of stack below the stack pointer, from `Bs`, apart
from every buffer, with our frame at `Pf = Bs + 1264` and the stack
arguments at `Pf + 256` (`Lay`).
-/

@[expose] public section

namespace VG.Proof.AesGcm.PPC64LE.Gather

open VG VG.PPC64LE VG.Impl.AesGcm.PPC64LE.SealGather VG.WriteBytes
open VG.Spec.Aes (bytesAt)
open VG.Spec.Gcm (ctxCiph ctxH encryptWith gathered gatheredLen)
open VG.Proof.Gather.PPC64LE (GatherPre gather_wp gatherRegs)
open VG.Proof.ChaCha20Poly1305.PPC64LE (Upd Mupd LrUpd wp_std wp_ld wp_or wp_mflr wp_mtlr)

theorem covers_mem {rs rs' : List Region} (h : ∀ r ∈ rs, r ∈ rs') : Covers rs rs' :=
  Covers.of_sub fun r hr => ⟨r, h r hr, 0, (BitVec.add_zero _).symm, by omega_arith⟩

theorem wp_addSp {is : List Instr} {s : State} {Q : State → Prop} {d : Reg} {imm : Nat} (h : imm < 2 ^ 15)
    (k : ∀ s', Upd s s' d (s.sp + BitVec.ofNat 64 imm) → WP isa (.block is) s' Q) :
    WP isa (.block (.addSp d imm :: is)) s Q :=
  VG.Proof.ChaCha20Poly1305.PPC64LE.WP.cons (by simp [reduceExec, show imm < 32768 from h]) (k _ (Upd.write _ _ _))

/-! ## The layout -/

section
variable (s : State)

/-- The base of the 1424 bytes of stack below the stack pointer. -/
abbrev Bs : Addr := s.sp - BitVec.ofNat 64 1424

/-- Our frame: the stack pointer in it. -/
abbrev Pf : Addr := Bs s + BitVec.ofNat 64 1264

end

/-- What `gatherPre` gives, with the stack below the stack pointer at `Bs s`. -/
structure Lay (s : State) : Prop where
  pre : gatherPre s
  hB : s.sp = Bs s + BitVec.ofNat 64 1424
  hBn : (Bs s).toNat + 1544 ≤ 2 ^ 64
  bc : (⟨Bs s, 1424⟩ : Region).Disjoint (cR s)
  bn : (⟨Bs s, 1424⟩ : Region).Disjoint (nR s)
  ba : (⟨Bs s, 1424⟩ : Region).Disjoint (aR s)
  bds : (⟨Bs s, 1424⟩ : Region).Disjoint (dsR s)
  bl : ∀ r ∈ lsR s, (⟨Bs s, 1424⟩ : Region).Disjoint r
  bd : (⟨Bs s, 1424⟩ : Region).Disjoint (dR s)
  bt : (⟨Bs s, 1424⟩ : Region).Disjoint (tgR s)
  hargR : argR s = ⟨Pf s + BitVec.ofNat 64 256, 24⟩
  w₁ : 1424 ≤ s.sp.toNat
  hgl : gl s (Cnt s) = L s
  ods : (Src s).toNat + Cnt s * 16 ≤ 2 ^ 64
  hR : Rn s = 10 ∨ Rn s = 12 ∨ Rn s = 14

theorem lay {s : State} (hs : gatherPre s) : Lay s := by
  obtain ⟨rd, wr, cd, ct, nd, nt, ad, at_, dsd, dst, lsdt, dt, darg, targ, bc, bn, ba, bds, bl, barg, bd, bt,
    oc, on, oa, ods, ol, od, ot, w₁, w₂, hR, hgl⟩ := hs
  obtain hB : s.sp = Bs s + BitVec.ofNat 64 1424 := (BitVec.sub_add_cancel s.sp _).symm
  obtain hBn : (Bs s).toNat + 1544 ≤ 2 ^ 64 := by
    obtain e := congrArg BitVec.toNat hB
    rw [BitVec.toNat_add, BitVec.toNat_ofNat] at e
    have := (Bs s).isLt
    omega_arith
  refine ⟨⟨rd, wr, cd, ct, nd, nt, ad, at_, dsd, dst, lsdt, dt, darg, targ, bc, bn, ba, bds, bl, barg, bd, bt,
    oc, on, oa, ods, ol, od, ot, w₁, w₂, hR, hgl⟩, hB, hBn, bc, bn, ba, bds, bl, bd, bt, ?_, w₁, hgl, ods, hR⟩
  show (⟨s.sp + BitVec.ofNat 64 (32 + 8 * (8 + 0)), 24⟩ : Region) =
    ⟨Bs s + BitVec.ofNat 64 1264 + BitVec.ofNat 64 256, 24⟩
  rw [hB, Offset.add_ofNat_add_ofNat, Offset.add_ofNat_add_ofNat]

namespace Lay

variable {s : State} (h : Lay s)
include h

theorem argIn : argR s ∈ s.rd := by rw [h.pre.1]; simp

end Lay

end VG.Proof.AesGcm.PPC64LE.Gather
