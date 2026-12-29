module

public import VerifiedGarbage.Proof.Framework.Arm.FramedScrub
import VerifiedGarbage.Proof.Framework.Arm.ScrubProved
meta import VerifiedGarbage.Proof.Framework.Arm.FramedScrub

/-!
# Functions without frames of their own, in a frame with a frame record, on 32-bit ARM

Untrusted: everything here is checked by Lean. `framedFlat` is `framedAll` for code that saves
registers in its working space instead of on the stack: its cleanup is `scrub`, with no stack to zero. What
both the cleanup and the frame need of the code is one walk of it (`flat`).
-/

@[expose] public section

namespace VG.Arm.Rec

open VG.Impl.Scrub.Arm VG.Impl.Frame.Arm
open VG.Arm.FrameStack (armStack)

/-- `c` has no frames and calls no function by its address. -/
def flat : Prog isa → Bool
  | .block _ => true
  | .seq a b => flat a && flat b
  | .ite _ t e => flat t && flat e
  | .loop b _ => flat b
  | .call _ b => flat b
  | .frame .. => false
  | .icall .. => false

theorem flat_facts {c : Prog isa} (h : flat c = true) :
    c.noFrames = true ∧ armStack c = 0 ∧ inames c = [] := by
  induction c with
  | block _ => exact ⟨rfl, rfl, rfl⟩
  | seq a b iha ihb | ite _ a b iha ihb =>
    simp only [flat, Bool.and_eq_true] at h
    obtain ⟨a1, a2, a3⟩ := iha h.1
    obtain ⟨b1, b2, b3⟩ := ihb h.2
    simp only [Code.noFrames, armStack, inames, a1, a2, a3, b1, b2, b3, Bool.and_self, Nat.max_self,
      List.append_nil, and_self]
  | loop b _ ih => exact ih h
  | call _ b ih => exact ih h
  | frame => cases h
  | icall => cases h

/-- `Scrub.verifiedScrubbed` in a frame with a frame record: `r`'s code, which has no frames, with its cleanup
(`scrub`) meets the contract `K` of `argDrop m` bytes of stack. -/
theorem framedFlat {api : Api} (r : Unscrubbed api target) {rb m N : Nat} {K : Nat → Contract isa} {A : Abi isa}
    (hs : flat r.code = true) (hl : LocalContract A api.sig K) (hsat : ∃ s, (K N).pre s := by arm_frame_sat)
    (hA : A = (abi.withConsts r.consts).withTables api.sig r.tables := by rfl) (hK : r.contract = K 0 := by rfl)
    (hN : N = 0 + argDrop m := by decide) (hm : slotsOk api.sig m = true := by decide) (hM : argFrame m < 256 := by decide)
    (hp : slotsPublic api.sig m = true := by decide) (ht : tablesFit api.sig.params r.tables = true := by first | rfl | decide)
    (hb : api.sig.retBits target.abi.ptrBits = rb := by rfl) :
    VerifiedScrubbed target (framed m (scrub rb r.code)) (K N) rb := by
  subst hA
  obtain ⟨h1, h2, h3⟩ := flat_facts hs
  exact framedOf hl hsat (hK ▸ Scrub.verifiedScrubbed r h1 hb) (FrameAbi.tables (FrameAbi.consts _ _ hm) _ ht)
    (Frameable.scrub ⟨Nat.le_of_eq h2, by rw [h3]; exact fun _ h => nomatch h⟩ rb) hN hM hp

end VG.Arm.Rec
