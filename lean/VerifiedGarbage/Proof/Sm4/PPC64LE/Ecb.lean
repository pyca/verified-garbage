module

public import VerifiedGarbage.Impl.Aes.PPC64LE.Linear
public import VerifiedGarbage.Impl.Sm4.PPC64LE.Ecb
public import VerifiedGarbage.Proof.Framework.Block
public import VerifiedGarbage.Proof.Framework.Mem
public import VerifiedGarbage.Proof.Sm4.Common
public import VerifiedGarbage.Proof.VBlocks.PPC64LE.Copy
public import VerifiedGarbage.Proof.Sm4.Contract
public import VerifiedGarbage.Spec.Sm4.Contract
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Interleave
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.PPC64LE.Exec
import VerifiedGarbage.Proof.Framework.PPC64LE.RegUpd
import VerifiedGarbage.Proof.Framework.PPC64LE.Step
import VerifiedGarbage.Proof.Sm4.Layout

/-!
# SM4 ECB on PPC64LE: the instructions around the batches

The addresses, branches and directions of `Impl/Sm4/PPC64LE/Prepared.lean`.
-/

@[expose] public section

namespace VG.Proof.Sm4

open VG VG.PPC64LE VG.Impl.Sm4.PPC64LE

/-- The specification's direction. -/
def specDirPPC64LE : Dir → Spec.Sm4.Direction
  | .encrypt => .encrypt
  | .decrypt => .decrypt

end VG.Proof.Sm4

namespace VG.Proof.Sm4.PPC64LE

open VG.Impl.VBlocks.PPC64LE VG.Proof.VBlocks.PPC64LE

open VG VG.PPC64LE VG.Impl.Sm4.PPC64LE
open VG.Impl.Aes.PPC64LE (sb movR shrI)
open VG.Proof.Sm4 (specDirPPC64LE)

theorem slots_eq : slots = 48 := rfl
theorem tableSlot_eq : tableSlot = 32 := rfl
theorem tailSlot_eq : tailSlot = 0 := rfl

theorem entry_beq (b : Addr) {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (b + BitVec.ofNat 64 x - (b + BitVec.ofNat 64 y) == 0) = decide (x = y) := by
  rw [VG.Offset.add_sub_add_left, VG.Offset.ofNat_sub_ofNat_beq hx hy]

/-- `addi r, sb, 8 k`. -/
theorem slotAddr_ok (s : State) (r : Reg) (k : Nat) (hk : 8 * k < 2 ^ 15) :
    ∃ s', runBlock isa (slotAddr r k) s = some s' ∧
      s'.gpr r = s.gpr sb + BitVec.ofNat 64 (8 * k) ∧ (∀ r', r' ≠ r → s'.gpr r' = s.gpr r') ∧
      s'.mem = s.mem ∧ s'.rd = s.rd ∧ s'.wr = s.wr :=
  have u := Upd.write s r (s.gpr sb + BitVec.ofNat 64 (8 * k))
  ⟨_, by simp only [slotAddr, runBlock_cons, exec_addi (show sb ≠ .r0 by decide) hk, runStep_some,
      runBlock_nil], u.gpr, u.other, u.mem, u.rd, u.wr⟩

/-- The direction `vg_sm4_prepare_keys`'s `decrypt` selects. -/
def dirOf (decrypt : BitVec 64) : Dir := if decrypt = 0 then .encrypt else .decrypt

theorem specDirA_dirOf (decrypt : BitVec 64) :
    specDirPPC64LE (dirOf decrypt) = Proof.Sm4.directionOf decrypt.toNat := by
  unfold dirOf Proof.Sm4.directionOf
  by_cases h : decrypt = 0
  · subst h; rfl
  · have h' : decrypt.toNat ≠ 0 := fun h' => h (BitVec.eq_of_toNat_eq h')
    simp only [h, h', ite_false]; rfl

end VG.Proof.Sm4.PPC64LE
