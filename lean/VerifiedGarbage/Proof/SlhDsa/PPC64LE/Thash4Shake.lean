module

public import VerifiedGarbage.Proof.SlhDsa.PPC64LE.Thash4Impl
import VerifiedGarbage.Proof.SlhDsa.PPC64LE.Thash4Correct
import VerifiedGarbage.Proof.SlhDsa.PPC64LE.Thash2Correct
import VerifiedGarbage.Proof.SlhDsa.PPC64LE.Thash4CT
import VerifiedGarbage.Proof.SlhDsa.PPC64LE.Thash4Lit
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.SlhDsa.PPC64LE.Thash4Lit
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.PPC64LE.Lit

/-!
# SLH-DSA on PPC64LE: SHAKE's implementation of `thash4`

`Thash4.thash4 n` meets `thash4Contract shakeFam n` for `n` 16, 24 and 32
(`thash4_verified`): its correctness (`Thash4.correct`), its constant time
(`Thash4.ct`) and a state its precondition holds in. It makes no frame
(`thash4_noFrames`), so it is `Thash4Impl.shake`, with `Thash4.thash2 n`,
lanes 0 and 1 alone, its `thash1` (`thash2_verified`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.PPC64LE

open VG VG.PPC64LE

/-- A state `thash4`'s precondition holds in, for outputs of `n` bytes. -/
def thash4Sat (n : Nat) : State where
  gpr r := match r with
    | .r3 => 0x10000 | .r4 => 128 | .r5 => 8 | .r6 => BitVec.ofNat 64 (0x10000 + n + 32) | .r7 => 0x20000
    | _ => 0
  lr := 0
  sp := 0x40000
  mem _ := 0
  rd := []
  wr := [⟨0x10000, 512⟩, ⟨0x20000, 1024⟩]

theorem thash4Sat_pre (n : Nat) (hn : n = 16 ∨ n = 24 ∨ n = 32) : Thash4Pre shakeFam n (thash4Sat n) := by
  rcases hn with rfl | rfl | rfl <;>
    exact ⟨rfl, rfl, Region.disjoint_of_sep (by decide), by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, Region.disjoint_of_sep (by decide), Region.disjoint_of_sep (by decide), trivial,
      by decide⟩

/-- `thash4` for outputs of `n` bytes meets its contract. -/
theorem thash4_verified (n : Nat) (hn : n = 16 ∨ n = 24 ∨ n = 32) :
    Verified PPC64LE.target (Impl.SlhDsa.PPC64LE.Thash4.thash4 n) (thash4Contract shakeFam n) :=
  ⟨fun _ hs => Thash4.correct hs (by rcases hn with rfl | rfl | rfl <;> decide)
      (by rcases hn with rfl | rfl | rfl <;> decide),
    Thash4.ct n hn, ⟨_, thash4Sat_pre n hn⟩⟩

theorem thash4_noFrames (n : Nat) (hn : n = 16 ∨ n = 24 ∨ n = 32) :
    (Impl.SlhDsa.PPC64LE.Thash4.thash4 n).noFrames = true := by
  rcases hn with rfl | rfl | rfl <;> lit_decide

/-- `thash2`, lanes 0 and 1 alone, meets `thash1Contract`. -/
theorem thash2_verified (n : Nat) (hn : n = 16 ∨ n = 24 ∨ n = 32) :
    Verified PPC64LE.target (Impl.SlhDsa.PPC64LE.Thash4.thash2 n) (thash1Contract shakeFam n) :=
  ⟨fun _ hs => Thash2.correct hs (by rcases hn with rfl | rfl | rfl <;> decide)
      (by rcases hn with rfl | rfl | rfl <;> decide),
    Thash4.ct2 n hn, ⟨_, thash4Sat_pre n hn⟩⟩

theorem thash2_noFrames (n : Nat) (hn : n = 16 ∨ n = 24 ∨ n = 32) :
    (Impl.SlhDsa.PPC64LE.Thash4.thash2 n).noFrames = true := by
  rcases hn with rfl | rfl | rfl <;> lit_decide

/-- SHAKE's `thash4` for outputs of `n` bytes. -/
def Thash4Impl.shake (n : Nat) (hn : n = 16 ∨ n = 24 ∨ n = 32) : Thash4Impl .shake n where
  code := Impl.SlhDsa.PPC64LE.Thash4.thash4 n
  code_eq _ := rfl
  verified := thash4_verified n hn
  noFrames := thash4_noFrames n hn
  t1 := Impl.SlhDsa.PPC64LE.Thash4.thash2 n
  t1_eq _ := rfl
  t1_verified := thash2_verified n hn
  t1_noFrames := thash2_noFrames n hn

end VG.Proof.SlhDsa.PPC64LE
