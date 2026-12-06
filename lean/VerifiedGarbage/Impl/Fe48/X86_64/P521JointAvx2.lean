module

public import VerifiedGarbage.Impl.Fe48.X86_64.P521WindowAvx2
public import VerifiedGarbage.Impl.Fe48.X86_64.P521Joint

/-!
# P-521 on x86-64 with AVX2: the joint multiplication

The method of `P521Joint.lean`, with elements of nine limbs of 58 bits.
-/

@[expose] public section

namespace VG.Impl.Fe48.X86_64.P521.Avx2

open VG.Impl.Rsa.X86_64.CrtIfma (at_)
open VG VG.X86_64 VG.Impl.Mont VG.Impl.Mont.X86_64 VG.Impl.Weierstrass VG.Impl.Weierstrass.X86_64
open VG.Impl.Fe48.X86_64.P384.Avx2 (bin sub shl shr ld)

/-- The accumulator set to the entry in its slot. -/
def jset : Prog isa :=
  .seq (.block ([.alu32 .xor .rax (.reg .rax)] ++ ((List.range 8).map fun i => .store (sc (SLOTS + 32 * (i + 1) + 24)) .rax) ++
    [.mov32 .rax (.imm 1), .store (sc (SLOTS + 24)) .rax] ++ getE)) <|
  .seq sqr4 (.block (set1 9 SLOTS .avx2 ++ [.mov32 .r15 (.imm 1)] ++ load 9 SLOTS))

/-- The entry in its slot added to the accumulator, or the accumulator set to it if it is the first (`r15` zero). -/
def addOrSet (f : String → Prog isa → Prog isa := fun _ c => c) : Prog isa :=
  .seq (.block [.alu .test .r15 (.reg .r15)]) <| .ite .e jset (f "add" addE)

/-- `rdx` at the entry of the odd multiple of `Q` whose magnitude is in `r8`. -/
def qAddr : List Instr :=
  [.mov .rax (.reg .r8), .shift .shr .rax 1, .mov32 .rcx (.imm 288), .mul .rcx, .mov .rdx (.reg .rax), .alu .add .rdx (.reg .rdi),
    .alu .add .rdx (.imm (BitVec.ofNat 32 TB))]

/-- Its limbs in `ymm0`–`ymm8`. -/
def qEnt : List Instr := (List.range 9).map fun i => ld i (at_ .rdx (32 * i))

/-- The quadwords `o` bytes from the start of `x` and `y` of the entry at `rdx` of the generator's table, into lanes 0 and 1 of `ymm d`, with
zeros, shifted left by `a` and then right by `b`. -/
def gPart (d o a b : Nat) : List Instr :=
  [.vmovqLoad (yr d) (at_ .rdx o), .vpbroadcastqLoad (yr 11) (at_ .rdx (72 + o)), .vop (.vpblendd .l256 (yr d) (yr d) (yr 11) 12)] ++
  (if a = 0 then [] else [shl d d a]) ++ [shr d d b]

/-- Limb `i` of that entry into `ymm i`: the bits of the number in the table from `55 + 58 i`, which are of nine bytes if that is seven more than a
multiple of eight. -/
def gLimb (i : Nat) : List Instr :=
  let o := (55 + 58 * i) / 8
  let s := (55 + 58 * i) % 8
  if s = 7 then gPart i o 0 7 ++ (if i = 8 then gPart 10 0 9 7 else gPart 10 (o + 8) 63 6) ++ [pad2 i i 10] else gPart i o (6 - s) 6

/-- Its limbs. -/
def gEnt : List Instr := (List.range 9).flatMap gLimb

/-- The entry in `ymm0`–`ymm8` into its slot, its `y` with the sign in `r9`. -/
def saveE : List Instr := [.vop (.vmovq (yr 10) .r9), prm2 10 10 1 0 1 1] ++
  ((List.range 9).flatMap fun i => [bin .vpxor i i 10, sub i i 10]) ++ (List.range 9).map fun i => Vec.avx2.sts 9 SLOTS SE i i

/-- A digit of `Q`'s scalar: a signed odd magnitude below 16 or zero. -/
def qPass (c : Joint.Cfg) (add : Prog isa) : Prog isa :=
  .seq (.block (Naf.digitRead c.K)) <| .ite .e (.block []) <| .seq (.block (signMag 8 ++ qAddr ++ qEnt ++ saveE)) add

/-- A digit of the generator's scalar, in sixteen bits: a signed odd magnitude below 256 or zero. -/
def gPass (c : Joint.Cfg) (add : Prog isa) : Prog isa :=
  .seq (.block (Joint.fixedRead c)) <| .ite .e (.block []) <|
  .seq (.block (signMag 16 ++ Joint.fixedAddress c.K.M.n c.tsym true ++ gEnt ++ saveE)) add

/-- A digit of each scalar: the accumulator doubled, and their points added. -/
def jstep (c : Joint.Cfg) (add : Prog isa) (f : String → Prog isa → Prog isa := fun _ c => c) : Prog isa :=
  .seq (.block [.alu .sub .rbx (.imm 1)]) <| .seq (f "double" dbl) <|
  .seq (qPass c add) <| .seq (gPass c add) (.block [.alu .test .rbx (.reg .rbx)])

/-- The accumulator's slots zero. -/
def zeroA : List Instr := Vec.avx2.pxr 0 :: [SA, SB, ST].flatMap fun f => (List.range 9).map fun i => Vec.avx2.sts 9 SLOTS f i 0

/-- What the loop starts from: the constants' address, no accumulator yet, and the counter. -/
def jinit : List Instr :=
  [.mov .r10 (.reg .rdi), .alu .add .r10 (.imm (BitVec.ofNat 32 KB))] ++ zeroA ++ load 9 SLOTS ++
    [.alu32 .xor .r15 (.reg .r15), .mov32 .rbx (.imm 522)]

/-- `R = [u]G + [v]Q`, for the scalars at `u` and `v`, copied to `u'` and `v'`: in vectors, or where that leaves `Z` zero by `win`. -/
def jwindow (c : Joint.Cfg) (M : Mod) (inv : Prog isa) (u v u' v' : Nat) (win : Prog isa) (add : Prog isa := addOrSet)
    (f : String → Prog isa → Prog isa := fun _ c => c) : Prog isa :=
  .seq (.block (copy 9 u' u ++ copy 9 v' v)) <|
  .seq (f "table" (vtab M inv 7)) <| .seq (ent0 M) <| .seq (Joint.prep (digitsAt c) u' v') <|
  .seq (.block jinit) <|
  .seq (.loop (jstep (digitsAt c) add f) .ne) <| .seq (.block (out1 9 SLOTS .avx2)) <| .seq (toW M) <|
  .seq (.block (Jacobian.zeroTest c.K.M.n RZ)) (.ite .e (.seq (.block (copy 9 u u' ++ copy 9 v v')) win) (.block []))

end VG.Impl.Fe48.X86_64.P521.Avx2
