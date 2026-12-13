module

public import VerifiedGarbage.Impl.X448.AArch64.Base
public import VerifiedGarbage.Proof.X448.Ladder
public import VerifiedGarbage.Proof.X448.AArch64.Swap

/-!
# X448 of the base point on AArch64: the scalar's bits

Untrusted: everything here is checked by Lean. The scalar's bits, one per byte at `BITS`, as the
base-point multiplications expand them (`Bits`), and a bit as a quotient (`bit_eq`).
-/

@[expose] public section

namespace VG.Proof.X448.AArch64.Base

open VG VG.AArch64 VG.Impl.X448.AArch64 VG.Impl.X448.AArch64.Base
open VG.Proof.X448.AArch64 (off)

/-- The `8n` bits of the scalar `k` (`n` bytes of it), one per byte at `BITS`, as `bits_ok` leaves
them. -/
def Bits (n : Nat) (base : Addr) (k : Nat) (m : Mem) : Prop :=
  ∀ t < 8 * n, m (off base (BITS + t)) = BitVec.ofNat 8 (VG.Proof.X448.bit k t)

theorem bit_eq (k t : Nat) : VG.Proof.X448.bit k t = (k / 2 ^ t) % 2 := by
  simp only [VG.Proof.X448.bit, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]

end VG.Proof.X448.AArch64.Base
