module

public import VerifiedGarbage.Proof.RsaPkcs1Sig.Arm.Entry
public import VerifiedGarbage.Proof.Framework.Arm.ViaSlot
import VerifiedGarbage.Proof.Bignum.Arm.PcPush
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.Arm.CallF
import VerifiedGarbage.Proof.Rsa.Arm.ScrubOut
public import VerifiedGarbage.Spec.Rsa.Contract

/-! # The slot of `r10` in the push of the RSA bodies on ARMv7

A body that its wrapper (`Impl/ICall/ArmWrap.lean`) calls with a function's
address in `r10` saves it with every register in its push
(`Impl.RsaPkcs1Sig.Arm.wrap`), at `B + F + 40`, which nothing the body
writes overlaps: at every stage of the body (`Lay.St`), that slot still
holds what the push wrote (`St.slot`), the start's `r10`
(`entered_slot`), so that the body calls the function by it
(`Impl.Arm.callSlot`).
-/

@[expose] public section

namespace VG.Proof.RsaPkcs1Sig.Arm

open VG VG.Arm VG.Proof.Arm

namespace Lay

variable {L : Lay}

/-- At a stage of the body, the push's slot of `r10` holds what it held when
the body started. -/
theorem St.slot {σ s : State} (h : L.St σ s) :
    s.load32 (slotAddr (L.F + 40) s) = some (σ.mem.readW (L.fr (L.F + 40)) 32) := by
  have ok := h.ok
  have := ok.fit
  have ha : slotAddr (L.F + 40) s = L.fr (L.F + 40) := by
    simp only [slotAddr, h.sp]
    exact ok.addrB (by omega_using [])
  have hc : L.PUSH.Contains (L.fr (L.F + 40)) 4 :=
    Offset.contains _ (by omega_using []) (by omega_using []) (by omega_using [this])
  unfold State.load32
  rw [ha, ite_eq_left ⟨L.PUSH, List.mem_append_right _ (by rw [h.wr, ok.wr]; simp), hc⟩]
  refine congrArg some (h.frame.readW (r := ⟨L.fr (L.F + 40), 4⟩) (Region.contains_self _ _)
    (fun r hr => (ok.push_apart r hr).sub_left ?_) (by decide))
  exact Offset.sub _ (by omega_using []) (by omega_using [])

end Lay

/-- The body's start (`entered`) holds its caller's `r10` in the push's slot. -/
theorem entered_slot {F A C : Nat} {argv : List (BitVec 32)} {ro rw : List Region} {s : State}
    (hsp : 56 + F ≤ s.sp.toNat) :
    (entered F s).mem.readW ((layOf F A argv ro rw s C).fr (F + 40)) 32 = s.gpr .r10 := by
  have e := VG.Proof.Bignum.Arm.pc_push_saved s (by omega_using [hsp]) (.r10, 40) (by simp [VG.Proof.Bignum.Arm.pcAllSaved])
  rw [entered_mem, show (layOf F A argv ro rw s C).fr (F + 40) = State.addr (s.sp - 56) + BitVec.ofNat 64 40 from ?_]
  · exact e
  rw [show F + 40 = 56 + F - 16 by omega_using [], layOf_down hsp (by omega_using []),
    show (56 : BitVec 32) = BitVec.ofNat 32 56 from rfl, FrameStack.addr_sub' (by omega_using [hsp]),
    BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

/-- A slice's bytes, of a length the contract reads at 32 bits, where two
memories agree on its buffer. -/
theorem agree_bytes {m m' : Mem} {o : Addr} {x : BitVec 64}
    (h : ∀ a, Region.Contains ⟨o, x.toNat * 1⟩ a 1 → m a = m' a) :
    Spec.Rsa.bytesAt m' o (x.setWidth 32).toNat = Spec.Rsa.bytesAt m o (x.setWidth 32).toNat :=
  Proof.Rsa.Arm.Scrub.bytesAt_of h (by rw [BitVec.toNat_setWidth]; exact Nat.mod_le _ _)

/-- And its words. -/
theorem agree_words {m m' : Mem} {o : Addr} {x : BitVec 64}
    (h : ∀ a, Region.Contains ⟨o, x.toNat * 8⟩ a 1 → m a = m' a) :
    Spec.Rsa.wordsAt m' o (x.setWidth 32).toNat = Spec.Rsa.wordsAt m o (x.setWidth 32).toNat :=
  Proof.Rsa.Arm.Scrub.wordsAt_of h (by rw [BitVec.toNat_setWidth]; exact Nat.mul_le_mul_right _ (Nat.mod_le _ _))

end VG.Proof.RsaPkcs1Sig.Arm
