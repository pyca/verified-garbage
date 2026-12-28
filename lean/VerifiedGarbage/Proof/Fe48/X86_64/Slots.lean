module

public import VerifiedGarbage.Proof.Fe48.X86_64.Pts
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.X86_64.Avx
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd

/-!
# Vectors of field elements in slots and registers

The quadwords that `pl` reads: of a slot of the working space, and of a register.
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64

open VG VG.X86_64
open VG.Proof.P256.X86_64.Ifma
open VG.Proof.Bignum.X86_64.Ifma (qv qv_setVy gpr_setVy)
open VG.Impl.Rsa.X86_64.CrtIfma (vreg at_)

theorem ea_at (s : State) (b : Reg) (d : Nat) : s.ea (at_ b d) = s.gpr b + BitVec.ofNat 64 d :=
  VG.Proof.Bignum.X86_64.AmmSym.baseOff_ok (m := at_ b d) rfl s

theorem qword256_readW (m : Mem) (a : Addr) {k : Nat} (hk : k < 4) :
    qword256 (m.readW a 256) k = m.readW (a + BitVec.ofNat 64 (8 * k)) 64 := by
  rw [qword256, show 64 * k = 8 * (8 * k) by omega_using []]
  exact VG.X86_64.readW_extract _ _ (k := 8 * k) (n := 8) (by omega_using [hk])

/-! ## Places -/

theorem pl_slotA (al : Nat) (s : State) {p : Nat} (hp : 32 ≤ p) (k : Nat) :
    pl al s p k = (s.mem.readW (s.gpr .rdi + BitVec.ofNat 64 (al + 32 * (p - 32) + 8 * k)) 64).toInt := by
  unfold pl leafP
  rw [show Nat.blt p 32 = false from Bool.eq_false_iff.2 fun h => absurd (Nat.blt_eq.mp h) (by omega)]
  rfl

theorem pl_reg' (al : Nat) (s : State) {p : Nat} (hp : p < 32) (k : Nat) : pl al s p k = (qv s (vreg p) k).toInt := by
  unfold pl leafP
  rw [Nat.blt_eq.mpr hp]
  rfl

end VG.Proof.Fe48.X86_64
