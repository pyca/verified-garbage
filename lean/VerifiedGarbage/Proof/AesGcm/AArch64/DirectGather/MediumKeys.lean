module

public import VerifiedGarbage.Proof.AesGcm.AArch64.Callee
public import VerifiedGarbage.Proof.Gcm.Ctr
public import VerifiedGarbage.Proof.AesGcm.AArch64.DirectGather.LeafCT
public import VerifiedGarbage.Impl.AesGcm.AArch64.DirectGather.Medium
public import VerifiedGarbage.Proof.AesGcm.AArch64.Crypt

/-! Entry and exit conditions for the medium gather keystream. -/
@[expose] public section
namespace VG.Proof.AesGcm.AArch64.DirectGather
open VG VG.AArch64
open VG.Spec.Gcm (Block blockAt inc32)
open VG.Proof.Gcm (ksByte)

structure MediumKeysPre (W K : Addr) (R blocks : Nat) (s : State) : Prop where
  x19 : s.gpr .x19 = W
  x21 : s.gpr .x21 = K
  x22 : s.gpr .x22 = BitVec.ofNat 64 R
  x25 : s.gpr .x25 = BitVec.ofNat 64 (16*blocks)
  rounds : R=10 ∨ R=12 ∨ R=14
  bound : blocks ≤ 15
  wrap : W.toNat + 752 ≤ 2^64
  work : Covers [⟨W,752⟩] s.wr
  key : Covers [⟨K,240⟩] (s.rd++s.wr)
  apart : (⟨K,240⟩ : Region).Disjoint ⟨W,752⟩
  nonce0 : InRegions (s.rd++s.wr) (s.gpr .x23+BitVec.ofNat 64 0) 8
  nonce8 : InRegions (s.rd++s.wr) (s.gpr .x23+BitVec.ofNat 64 8) 4
  zero : ∀ i < blocks+1, blockAt s.mem (W+224+BitVec.ofNat 64 (16*i)) = 0

abbrev medD (W : Addr) := W+BitVec.ofNat 64 224
abbrev medS (W : Addr) := W+BitVec.ofNat 64 736
abbrev medKept := [Reg.x19,.x21,.x22,.x23,.x24,.x25,.x26]

structure MediumKeysPost (W K : Addr) (R blocks : Nat) (s t : State) : Prop where
  mask : blockAt t.mem (medD W) = ciphOf s.mem K R (Counters.jZero s)
  stream : ∀ k < 16*blocks, t.mem (W+240+BitVec.ofNat 64 k) = ksByte (ciphOf s.mem K R) (inc32 (Counters.jZero s)) k
  frame : Frame [⟨W,16⟩,⟨medD W,256⟩] s.mem t.mem
  kept : ∀ r ∈ medKept, t.gpr r = s.gpr r
  desc : t.gpr .x27 = s.gpr .x6
  count : t.gpr .x28 = s.gpr .x7
  sp : t.sp = s.sp
  rd : t.rd = s.rd
  wr : t.wr = s.wr

end VG.Proof.AesGcm.AArch64.DirectGather
