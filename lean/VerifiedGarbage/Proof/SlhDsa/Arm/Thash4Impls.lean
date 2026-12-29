module

public import VerifiedGarbage.Proof.SlhDsa.Arm.Thash4Impl
public import VerifiedGarbage.Impl.SlhDsa.Arm.Thash4
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.SlhDsa.Arm.Thash4Correct
import VerifiedGarbage.Proof.SlhDsa.Arm.Thash4CT
import VerifiedGarbage.Proof.SlhDsa.Arm.Thash4Lit
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.Family
meta import VerifiedGarbage.Proof.SlhDsa.Arm.Thash4Lit
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.Arm.Lit

/-!
# SLH-DSA on ARMv7: SHAKE's implementation of `thash4`

`Thash4.thash4 n` meets `thash4Contract shakeFam n` for `n` 16, 24 and 32
(`thash4_verified`): its correctness (`Thash4.correct`), its constant time
(`Thash4.ct`) and a state its precondition holds in. With its code's
properties that its callers' cleanup needs, it is SHAKE's `Thash4Impl`
(`shakeImpl`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.Arm

open VG VG.Arm

/-- A state `thash4`'s precondition holds in, for outputs of `n` bytes. -/
def thash4Sat : State where
  gpr r := match r with
    | .r0 => 0x10000 | .r1 => 128 | .r2 => 8 | .r3 => 1 | .r4 => 0x20000
    | _ => 0
  sp := 0x40000
  n := false
  z := false
  c := false
  v := false
  mem _ := 0
  rd := []
  wr := [⟨0x10000, 512⟩, ⟨0x20000, 1024⟩]

theorem thash4Sat_pre (n : Nat) (hn : n = 16 ∨ n = 24 ∨ n = 32) : Thash4Pre shakeFam n thash4Sat := by
  rcases hn with rfl | rfl | rfl <;>
    exact ⟨rfl, rfl, Region.disjoint_of_sep (by decide), by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, trivial⟩

/-- `thash4` for outputs of `n` bytes meets its contract. -/
theorem thash4_verified (n : Nat) (hn : n = 16 ∨ n = 24 ∨ n = 32) :
    Verified Arm.target (Impl.SlhDsa.Arm.Thash4.thash4 n) (thash4Contract shakeFam n) :=
  ⟨fun _ hs => Thash4.correct hs hn,
    Thash4.ct n hn, ⟨_, thash4Sat_pre n hn⟩⟩

theorem thash4_noFrames (n : Nat) (hn : n = 16 ∨ n = 24 ∨ n = 32) :
    (Impl.SlhDsa.Arm.Thash4.thash4 n).noFrames = true := by
  rcases hn with rfl | rfl | rfl <;> lit_decide

theorem thash4_codeOk (n : Nat) (hn : n = 16 ∨ n = 24 ∨ n = 32) :
    Arm.Scrub.CodeOk (Impl.SlhDsa.Arm.Thash4.thash4 n) 0 := by
  family_decide (rcases hn with rfl | rfl | rfl) => lit_decide

/-- SHAKE's `thash4` for outputs of `n` bytes. -/
def shakeImpl (n : Nat) (hn : n = 16 ∨ n = 24 ∨ n = 32) : Thash4Impl .shake n where
  code := Impl.SlhDsa.Arm.Thash4.thash4 n
  verified := thash4_verified n hn
  noFrames := thash4_noFrames n hn
  fp := by family_decide (rcases hn with rfl | rfl | rfl) => lit_decide
  codeOk := thash4_codeOk n hn

end VG.Proof.SlhDsa.Arm
