module

public import VerifiedGarbage.Proof.SlhDsa.RISCV64.Thash4Contract
public import VerifiedGarbage.Impl.SlhDsa.RISCV64.Thash4
public import VerifiedGarbage.Proof.Framework.RISCV64.CallAny
import VerifiedGarbage.Proof.SlhDsa.RISCV64.Thash4Correct
import VerifiedGarbage.Proof.SlhDsa.RISCV64.Thash4CT
import VerifiedGarbage.Proof.SlhDsa.RISCV64.Thash4Lit
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.SlhDsa.RISCV64.Thash4Lit
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.RISCV64.Lit

/-!
# SLH-DSA on RISC-V: the SHAKE `thash` meets its contract

`Thash4.thash L n` of one or four lanes, for outputs of 16, 24 or 32 bytes:
correct (`Thash4.correct`), constant time (`Thash4.ct`), and with a state
satisfying its precondition (`thashSat`): `Verified` against
`thash4Contract shakeFam L n`. Its frames and those of the permutation it
calls take 608 bytes below the stack pointer (`thash_sdepth`), `t4Stack`.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.RISCV64

open VG VG.RISCV64

/-- A state `thash`'s precondition holds in, for `L` lanes and outputs of `n`
bytes. -/
def thashSat (L n : Nat) : State where
  gpr r := match r with
    | .a0 => 0x10000 | .a1 => 128 | .a2 => 8 | .a3 => BitVec.ofNat 64 (0x10000 + n + 32) | .a4 => 0x20000
    | _ => 0
  sp := 0x40000
  mem _ := 0
  rd := []
  wr := [⟨0x10000, L * 128⟩, ⟨0x20000, 1440⟩]

theorem thashSat_pre (L n : Nat) (hL : L = 1 ∨ L = 4) (hn : n = 16 ∨ n = 24 ∨ n = 32) :
    Thash4Pre shakeFam L n (thashSat L n) := by
  rcases hL with rfl | rfl <;> rcases hn with rfl | rfl | rfl <;>
    exact ⟨rfl, rfl, Region.disjoint_of_sep (by decide), by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      Region.disjoint_of_sep (by decide), Region.disjoint_of_sep (by decide), trivial, trivial⟩

/-- The SHAKE `thash` of `L` lanes (1 or 4) for outputs of `n` bytes meets
its contract. -/
theorem thash_verified (L n : Nat) (hL : L = 1 ∨ L = 4) (hn : n = 16 ∨ n = 24 ∨ n = 32) :
    Verified RISCV64.target (Impl.SlhDsa.RISCV64.Thash4.thash L n) (thash4Contract shakeFam L n) :=
  ⟨fun _ hs => Thash4.correct hs hL (by rcases hn with rfl | rfl | rfl <;> decide)
      (by rcases hn with rfl | rfl | rfl <;> decide),
    Thash4.ct shakeFam L n hL hn, ⟨_, thashSat_pre L n hL hn⟩⟩

/-- The stack its frames and its callee's take. -/
theorem thash_sdepth (L n : Nat) (hL : L = 1 ∨ L = 4) (hn : n = 16 ∨ n = 24 ∨ n = 32) :
    sdepth (Impl.SlhDsa.RISCV64.Thash4.thash L n) = 608 := by
  rcases hL with rfl | rfl <;> rcases hn with rfl | rfl | rfl <;> lit_decide

end VG.Proof.SlhDsa.RISCV64
