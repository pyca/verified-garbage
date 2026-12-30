module

public import VerifiedGarbage.TCB.Mem

/-! # Affine maps on bytes by tables of their nibbles -/

@[expose] public section

namespace VG.Proof.VBlocks.PPC64LE

open VG

/-- An affine map on bytes, by the tables of its low and high nibbles. -/
def aff (lo hi : Vector Byte 16) (b : Byte) : Byte := lo.getD (b &&& 0x0f).toNat 0 ^^^ hi.getD (b >>> 4).toNat 0

end VG.Proof.VBlocks.PPC64LE
