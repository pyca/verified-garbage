module

public import VerifiedGarbage.Proof.AesGcm.PPC64LE.SealSplit.Input
public import VerifiedGarbage.Proof.AesGcm.PPC64LE.SealFused
public import VerifiedGarbage.Proof.AesGcm.PPC64LE.SplitBlocks.Verified
public import VerifiedGarbage.Proof.AesGcm.PPC64LE.SplitBlocks.Contract
import VerifiedGarbage.Proof.Framework.PPC64LE.RegUpd
import VerifiedGarbage.Proof.Framework.PPC64LE.Run
import VerifiedGarbage.Proof.Framework.Sig
import VerifiedGarbage.Proof.Framework.SigEval
import VerifiedGarbage.Proof.Framework.Offset

-- separate module: the split-seal caller's outgoing block-helper argument.
/-! # Calling the verified source-prefix block helper -/

@[expose] public section
namespace VG.Proof.AesGcm.PPC64LE.SealSplit.Call
open VG VG.PPC64LE


def reads (s : State) : List Region :=
  [⟨s.gpr .r3,256⟩,⟨s.gpr .r7,(s.gpr .r8).toNat*16⟩,⟨s.sp+96,8⟩]
def writes (s : State) : List Region :=
  [⟨s.gpr .r5,16⟩,⟨s.gpr .r6,16⟩,⟨s.gpr .r9,(s.gpr .r10).toNat*16⟩,
    ⟨s.mem.readW (s.sp+96) 64,704⟩]

structure Config (s : State) : Prop where
  pre : (Proof.Gcm.encryptBlocksSplitContract PPC64LE.abi).pre (s.callEntry.withRegions (reads s) (writes s))
  reads : Covers (Call.reads s++writes s) (s.rd++s.wr)
  writes : Covers (Call.writes s) s.wr

structure Result (s t : State) : Prop where
  rd : t.rd=s.rd
  wr : t.wr=s.wr
  sp : t.sp=s.sp
  saved : ∀ r ∈ preserved, t.gpr r=s.gpr r
  frame : Frame (writes s) s.mem t.mem
  ciphertext : Spec.Gcm.blocksAt t.mem (s.gpr .r9) (s.gpr .r10).toNat=
    Spec.Gcm.ctr32 (Spec.Gcm.ctxCiph s.mem (s.gpr .r3) (s.gpr .r4).toNat)
      (Spec.Gcm.blockAt s.mem (s.gpr .r5))
      (Spec.Gcm.blocksAt s.mem (s.gpr .r7) (s.gpr .r8).toNat++
        (Spec.Gcm.blocksAt s.mem (s.gpr .r9) (s.gpr .r10).toNat).drop (s.gpr .r8).toNat)
  counter : Spec.Gcm.blockAt t.mem (s.gpr .r5)=Nat.repeat Spec.Gcm.inc32 (s.gpr .r10).toNat
    (Spec.Gcm.blockAt s.mem (s.gpr .r5))
  hash : Spec.Gcm.blockAt t.mem (s.gpr .r6)=Spec.Gcm.ghashFrom (Spec.Gcm.ctxH s.mem (s.gpr .r3))
    (Spec.Gcm.blockAt s.mem (s.gpr .r6)) (Spec.Gcm.blocksAt t.mem (s.gpr .r9) (s.gpr .r10).toNat)


end VG.Proof.AesGcm.PPC64LE.SealSplit.Call
