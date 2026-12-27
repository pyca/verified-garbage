module
public import VerifiedGarbage.Spec.Blowfish

import VerifiedGarbage.Proof.Blowfish.Schedule
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.InstancePriority
import VerifiedGarbage.Proof.Framework.GetElem
import VerifiedGarbage.Proof.Framework.PlainSimp

/-!
# A lookup that scans an S-box's planes a word at a time

What the 32-bit implementations hold while scanning S-box `j` for the index
`x` a row (four entries, a word of each plane) at a time: the words of the
row that holds `x`, masked to `x`'s byte lane `L = x mod 4` and plane `b`'s
rotated left by `8b`, ORed together; and, rotated right by
`8L`, the entry.
-/

@[expose] public section

namespace VG.Proof.Blowfish

open VG VG.Spec.Blowfish

/-- Plane `b`'s word of row `k` of S-box `j`, in the schedule at `p`. -/
def planeWord (m : Mem) (p : Addr) (j b k : Nat) : BitVec 32 :=
  m.readW (p + BitVec.ofNat 64 (1024 * j + 256 * b + 4 * k)) 32

end VG.Proof.Blowfish
