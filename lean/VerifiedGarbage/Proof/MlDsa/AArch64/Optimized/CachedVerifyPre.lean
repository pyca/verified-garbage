module

public import VerifiedGarbage.Proof.MlDsa.AArch64.Message.Pre
public import VerifiedGarbage.Spec.MlDsa.CachedVerify
import VerifiedGarbage.Proof.Framework.Sig
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.TaintSumGeneric
import VerifiedGarbage.Proof.Sha3.AArch64.Sums

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Optimized.CachedVerify
open VG VG.AArch64 VG.Impl.MlDsa.AArch64.Message
open VG.Proof.MlDsa.Message
open VG.Proof.MlDsa.AArch64.Message
open VG.Spec.MlDsa
open VG.Impl.MlDsa (KeyForm)
open VG.Spec.Sha3 (bytesAt)

/-- The cached verifier layout: the cached digest pointer occupies the otherwise unused randomness slot. -/
def cachedLay (p : Params) (s : State) : Lay where
  SP := s.sp
  key := s.gpr .x0
  keyLen := p.pkLen
  msg := s.gpr .x1
  len := s.gpr .x2
  ctx := s.gpr .x3
  ctxLen := s.gpr .x4
  rnd := s.gpr .x7
  sig := s.gpr .x5
  scr := s.gpr .x6
  E := 0
  rd := s.rd
  wr := s.wr

theorem cachedLay_X (p : Params) (key : KeyForm) (s : State) :
    Within (cachedLay p s).XS ⟨s.gpr .x6, vScrLen p key⟩ :=
  ⟨0, rfl, by show 0 + 1024 ≤ vScrLen p key; simp only [vScrLen]; omega_arith⟩

end VG.Proof.MlDsa.AArch64.Optimized.CachedVerify
