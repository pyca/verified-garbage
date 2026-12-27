module

public import VerifiedGarbage.Impl.Fe48.X86_64.P521Window
public import VerifiedGarbage.Impl.Weierstrass.X86_64.Joint

/-!
# P-521 on x86-64 with AVX512_IFMA: the generator's entries of the joint multiplication

The parts of the joint multiplication that the AVX2 loop (`P521JointAvx2.lean`) shares: the
generator's entries, in Montgomery's form (`x 2^55` for an entry `x`: the limbs are the bits of
that, from bit 55), and where the digits are.
-/

@[expose] public section

namespace VG.Impl.Fe48.X86_64.P521

open VG.Impl.Rsa.X86_64.CrtIfma (at_)
open VG VG.X86_64 VG.Impl.Mont VG.Impl.Mont.X86_64 VG.Impl.Weierstrass VG.Impl.Weierstrass.X86_64

/-- The first bit, in an entry of the generator's table, of limb `i`. -/
def ge (i : Nat) : Nat := (e i + 55) % 521

/-- Limb `i` of the entry at `rdx` of the generator's table into `ymm i`, with its `x` in lane 0 and its `y` in lane 1. -/
def gLimb (i : Nat) : List Instr :=
  [.evBroadcastLoad (v i) (at_ .rdx (ge i / 8)), .evBroadcastLoad (v 17) (at_ .rdx (72 + ge i / 8)), bl i 17 29,
    .eop (.shift .vpsrlq (v i) (v i) (BitVec.ofNat 8 (ge i % 8)))] ++
  (if i = 9 then [.evBroadcastLoad (v 18) (at_ .rdx 0), .evBroadcastLoad (v 17) (at_ .rdx 72), bl 18 17 29, psl 18 18 39, pad 9 9 18] else []) ++
  [pan i i (if w i = 47 then 27 else 28)]

/-- Its limbs. -/
def gEnt : List Instr :=
  [mk 29 2, mk 26 3, .evLoad (v 27) (at_ .r10 64), .evLoad (v 28) (at_ .r10 96), pan 27 27 26, pan 28 28 26] ++
  (List.range 11).flatMap gLimb

/-- The `y` of the entry in `ymm0`–`ymm10` with the sign in `r9`. -/
def signE : List Instr :=
  [.eop (.vmovq (v 30) .r9), prm 30 30 1 0 1 1] ++ ((List.range 11).flatMap fun i => [.eop (.bin .vpxorq (v i) (v i) (v 30)), psb i i 30])

/-- `c` with its digits where they last as long as the loop. -/
def digitsAt (c : Joint.Cfg) : Joint.Cfg := { c with gBits := 8192, K := { c.K with bits := 1656 } }

end VG.Impl.Fe48.X86_64.P521
