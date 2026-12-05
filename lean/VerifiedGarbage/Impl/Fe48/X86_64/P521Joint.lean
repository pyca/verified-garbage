module

public import VerifiedGarbage.Impl.Fe48.X86_64.P521Window
public import VerifiedGarbage.Impl.Weierstrass.X86_64.Joint

/-!
# P-521 on x86-64 with AVX512_IFMA: the joint multiplication

`jwindow` is `Joint.window` with the accumulator in vectors (`P521.lean`), and
the table of `Q`'s odd multiples of the window method (`vtab`), in limbs. The
generator's table is in Montgomery's form, `x 2^55` for an entry `x`: the limbs
are the bits of that, from bit 55.

The additions are those of distinct points: where a digit's point is the
accumulator's or its negative, `Z` becomes zero and stays zero, and then
another method is run instead, from the start.
-/

@[expose] public section

namespace VG.Impl.Fe48.X86_64.P521

open VG.Impl.Rsa.X86_64.CrtIfma (at_)
open VG VG.X86_64 VG.Impl.Mont VG.Impl.Mont.X86_64 VG.Impl.Weierstrass VG.Impl.Weierstrass.X86_64

/-- The accumulator set to the entry in its slot. -/
def jset : Prog isa :=
  .seq (.block ([.alu32 .xor .rax (.reg .rax)] ++ ((List.range 10).map fun i => .store (sc (SLOTS + 32 * (i + 1) + 24)) .rax) ++
    [.mov32 .rax (.imm 1), .store (sc (SLOTS + 24)) .rax] ++ (List.range 11).map fun i => lds 11 SLOTS i SE i)) <|
  .seq sqr4 (.block (set1 11 SLOTS ++ [.mov32 .r15 (.imm 1)]))

/-- The entry in its slot added to the accumulator, or the accumulator set to it if it is the first (`r15` zero). -/
def addOrSet (f : String → Prog isa → Prog isa := fun _ c => c) : Prog isa :=
  .seq (.block [.alu .test .r15 (.reg .r15)]) <| .seq (.ite .e jset (f "add" add)) (.block (load 11 SLOTS))

/-- `rdx` at the entry of the odd multiple of `Q` whose magnitude is in `r8`. -/
def qAddr : List Instr :=
  [.mov .rax (.reg .r8), .shift .shr .rax 1, .mov32 .rcx (.imm 352), .mul .rcx, .mov .rdx (.reg .rax), .alu .add .rdx (.reg .rdi),
    .alu .add .rdx (.imm (BitVec.ofNat 32 TB))]

/-- Its limbs in `ymm0`–`ymm10`. -/
def qEnt : List Instr := (List.range 11).map fun i => .evLoad (v i) (at_ .rdx (32 * i))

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

/-- The entry in `ymm0`–`ymm10` into its slot, its `y` with the sign in `r9`. -/
def saveE : List Instr := signE ++ (List.range 11).map fun i => sts 11 SLOTS SE i i

/-- A digit of `Q`'s scalar: a signed odd magnitude below 16 or zero. -/
def qPass (c : Joint.Cfg) (add : Prog isa) : Prog isa :=
  .seq (.block (Naf.digitRead c.K)) <| .ite .e (.block []) <| .seq (.block (signMag 8 ++ qAddr ++ qEnt ++ saveE)) add

/-- A digit of the generator's scalar: a signed magnitude below 64 or zero. -/
def gPass (c : Joint.Cfg) (add : Prog isa) : Prog isa :=
  .seq (.block (Joint.fixedRead c)) <| .ite .e (.block []) <|
  .seq (.block (signMag 8 ++ Joint.fixedAddress c.K.M.n c.tsym ++ gEnt ++ saveE)) add

/-- A digit of each scalar: the accumulator doubled, and their points added. -/
def jstep (c : Joint.Cfg) (add : Prog isa) (f : String → Prog isa → Prog isa := fun _ c => c) : Prog isa :=
  .seq (.block [.alu .sub .rbx (.imm 1)]) <| .seq (f "double" dbl) <|
  .seq (qPass c add) <| .seq (gPass c add) (.block [.alu .test .rbx (.reg .rbx)])

/-- The accumulator's slots zero. -/
def zeroA : List Instr := pxr 0 :: ((List.range 11).map fun i => sts 11 SLOTS SA i 0) ++ (List.range 11).map fun i => sts 11 SLOTS SB i 0

/-- What the loop starts from: the constants' address, no accumulator yet, and the counter. -/
def jinit : List Instr :=
  [.mov .r10 (.reg .rdi), .alu .add .r10 (.imm (BitVec.ofNat 32 KB))] ++ zeroA ++ load 11 SLOTS ++
    [.alu32 .xor .r15 (.reg .r15), .mov32 .rbx (.imm 522)]

/-- `c` with its digits where they last as long as the loop. -/
def digitsAt (c : Joint.Cfg) : Joint.Cfg := { c with gBits := 1072, K := { c.K with bits := 1656 } }

/-- `R = [u]G + [v]Q`, for the scalars at `u` and `v`, copied to `u'` and `v'`: in vectors, or where that leaves `Z` zero by `win`. -/
def jwindow (c : Joint.Cfg) (M : Mod) (inv : Prog isa) (u v u' v' : Nat) (win : Prog isa) (add : Prog isa := addOrSet)
    (f : String → Prog isa → Prog isa := fun _ c => c) : Prog isa :=
  .seq (.block (copy 9 u' u ++ copy 9 v' v)) <|
  .seq (f "table" (vtab M inv)) <| .seq (ent0 M) <| .seq (Joint.prep (digitsAt c) u' v') <|
  .seq (.block jinit) <|
  .seq (.loop (jstep (digitsAt c) add f) .ne) <| .seq (.block (out1 11 SLOTS)) <| .seq (toW M) <|
  .seq (.block (Jacobian.zeroTest c.K.M.n RZ)) (.ite .e (.seq (.block (copy 9 u u' ++ copy 9 v v')) win) (.block []))

end VG.Impl.Fe48.X86_64.P521
