module

public import VerifiedGarbage.Impl.Bignum.X86_64.AdxHeader
public import VerifiedGarbage.Proof.Bignum.Layout
public import VerifiedGarbage.Proof.Bignum.X86_64.Words
public import VerifiedGarbage.Proof.MlKem.X86_64.Wp
import VerifiedGarbage.Proof.Bignum.X86_64.MontMul
import VerifiedGarbage.Proof.Bignum.X86_64.AdxRotate8ProductStep
import VerifiedGarbage.Proof.Bignum.X86_64.AdxBlock
import VerifiedGarbage.Proof.Bignum.X86_64.AdxRotate8Memory

/-! ### `Bignum.X86_64.AdxHeaderCopy`, which this module and modules that import it used -/

section

/-! Scalar copies preserve every byte outside their destination. -/

@[expose] public section

namespace VG.Proof.Bignum.X86_64.AdxHeader
open VG VG.X86_64 VG.Impl.Bignum.X86_64
open VG.Proof.Bignum.X86_64
open VG.Proof.Bignum.X86_64.AdxRotate8
open VG.Impl.Bignum.X86_64.AdxRotate8 (at_)
open VG.Proof.MlKem.X86_64 (Keep)

end VG.Proof.Bignum.X86_64.AdxHeader

end

end

@[expose] public section

namespace VG.Proof.Bignum.X86_64.AdxHeader
open VG VG.X86_64 VG.Impl.Bignum.X86_64 VG.Impl.Bignum.X86_64.Public
open VG.Proof.Bignum.X86_64
open VG.Proof.MlKem.X86_64 (Keep WP.keep)

def highPad (w : Nat) := slot w aAcc+16+16*w

theorem pads_bound {w Z : Nat} (hZ : slot w 8 ≤ Z) :
    slot w aAcc+16 ≤ highPad w ∧ highPad w+16 ≤ Z := by
  have := slot_le (w := w) (show aTmp < 8 by decide)
  unfold highPad slot aAcc aTmp at *; omega_using [hZ]

theorem bases_ok {s : State} {B : Addr} {Z w : Nat} {mi : BitVec 64}
    (hs : Scr s B Z) (hd : s.gpr .rdi = B) (hh : Hdr s.mem B w mi) (hZ : slot w 8 ≤ Z) :
    WP isa (.block AdxHeader.bases) s fun t =>
      t.gpr .r8 = off B (slot w aAcc) ∧ t.gpr .r9 = off B (highPad w) ∧
      t.mem = s.mem ∧ Keep [.r8,.r9] s t := by
  have hl : ∀ k < 32, InRegions (s.rd ++ s.wr) (off B (8*k)) 8 := fun k hk =>
    hs.ld (by have := hdr_lt_slot w 8 hk; omega_using [hZ, this])
  have sh : BitVec.ofNat 64 w <<< (4 : Nat) = BitVec.ofNat 64 (16*w) := by
    rw [BitVec.shiftLeft_eq_mul_twoPow]
    change BitVec.ofNat 64 w * BitVec.ofNat 64 16 = BitVec.ofNat 64 (16*w)
    rw [← BitVec.ofNat_mul,Nat.mul_comm]
  refine WP.mono (WP.keep [.r8,.r9] (Q := fun t =>
    t.gpr .r8 = off B (slot w aAcc) ∧ t.gpr .r9 = off B (highPad w) ∧ t.mem = s.mem) ?_ rfl)
    fun t ⟨⟨a,b,c⟩,k⟩ => ⟨a,b,c,k⟩
  unfold AdxHeader.bases
  xrun [State.ea,hdr,hd,hdrOff,hl (sArr aAcc) (by decide),hl sW (by decide),
    hh.harr aAcc (by decide),hh.hw,sh,show (16 : BitVec 32).signExtend 64 = 16 from rfl]
  simp only [highPad,off,BitVec.ofNat_add]
  rw [BitVec.add_comm (BitVec.ofNat 64 (16*w)),BitVec.add_assoc,BitVec.add_assoc]
  refine congrArg (fun x : BitVec 64 => B + x) ?_
  rw [BitVec.add_comm (BitVec.ofNat 64 (16*w))]
  simp only [BitVec.add_assoc]
  rfl

end VG.Proof.Bignum.X86_64.AdxHeader
