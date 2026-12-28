module

public import VerifiedGarbage.Impl.Fe48.X86_64.Halves
public import VerifiedGarbage.Impl.Fe48.X86_64.P521HalfCode
public import VerifiedGarbage.Impl.Fe48.X86_64.P521HalfKCode
public import VerifiedGarbage.Impl.Fe48.X86_64.P521TailCode
public import VerifiedGarbage.Impl.Fe48.X86_64.P521TreeComb

/-!
# P-521 on x86-64 with AVX512_IFMA: `[k]G` by a comb of eight lanes

A comb of eight lanes over Hamburg's signed comb's tables (`VG_P521_HCOMB6`, as `P521HComb.lean` reads them): lane
`l` of half `h` of the `zmm` registers adds the entries of combs `l + 4 t` (`t < 11`) of round `h`, by the tree of
`P521Tree8.half`, whose four-lane steps (`P521Half.stepsH0`–`stepsH2`) run on `zmm` registers as `Halves.wideC`
writes them; then the four-lane statements of `P521Tree8.tail` join the halves' results (`P521Tail.stepsT`).

The working space of 24 KiB from `rdi` holds the halves' slots as `Halves.lean` lays them out: offset `v` of half `h`
at `64 (v / 32) + 32 h + v % 32`. Leaf `t` of half `h` has digits `44 h + 4 t` to `44 h + 4 t + 3`, which the signed
comb's lookup (`HComb.point`) leaves in lanes 0 (`x`) and 1 (`y`) of `ymm0`–`ymm10`; `leafCode` stores a leaf's eight
lanes, 64 bytes apart. Leaves 9 and 10 are looked up between the halves' parts, where their slots are free. The halves'
constants are copies of the four-lane ones in each half, and after the halves, the four-lane ones are copied back for
the tail, beside the halves' results.
-/

@[expose] public section

namespace VG.Impl.Fe48.X86_64.P521Comb8

open VG VG.X86_64
open VG.Impl.Rsa.X86_64.CrtIfma (at_ vreg)
open VG.Impl.Mont (Mod)
open VG.Impl.Weierstrass.X86_64 (setConst)
open VG.Impl.Fe48.X86_64.Comb (xr)
open VG.Impl.Fe48.X86_64.P521.Comb (KC)
open VG.Impl.Fe48.X86_64.P521Tree (setR10)

/-- Limb `i` of the entry in the registers to lane `l` (of eight) of the leaf at `r15`: `x` from lane 0, then `y`
from lane 1. -/
def storeI (l i : Nat) : List Instr :=
  [.vmovqStore (at_ .r15 (64 * i + 8 * l)) (xr i), .vop (.vshift .psrldq .l128 (xr i) (xr i) 8),
    .vmovqStore (at_ .r15 (704 + 64 * i + 8 * l)) (xr i)]

/-- The next lane's digit: one on, or from lane 3 (half 0's last) to half 1's first, or from lane 7 to the next
leaf's first. -/
def nextD (l : Nat) : List Instr :=
  if l = 3 then [.alu .add .rbx (.imm 41)] else if l = 7 then [.alu .sub .rbx (.imm 43)] else [.alu .add .rbx (.imm 1)]

/-- The entry in the registers to lane `l` of the leaf at `r15`, and the next digit. -/
def storeL (l : Nat) : List Instr := (List.range 11).flatMap (storeI l) ++ nextD l

/-- The lanes from `l` on, each a lookup and its store. -/
def lanes : Nat → Nat → Prog isa
  | _, 0 => .block []
  | l, 1 => .seq P521.HComb.point (.block (storeL l))
  | l, n + 2 => .seq P521.HComb.point (.seq (.block (storeL l)) (lanes (l + 1) (n + 1)))

/-- A leaf's eight lanes: the digits `rbx` to `rbx + 3` and `rbx + 44` to `rbx + 47`; then `rbx + 4`. -/
def leafCode : Prog isa := .call "vg_p521_leaf8_ifma" (lanes 0 8)

/-- Leaves from the one at `r15` and the digit `rbx`, `r13` of them, `1408` bytes apart. -/
def leaves : Prog isa := .loop (.seq leafCode (.block [.alu .add .r15 (.imm 1408), .alu .sub .r13 (.imm 1)])) .ne

/-- The four-lane constants: the sums' bias and `1` (`P521C6.constW1`) at `P521C6.SC`, the products' at
`P521Tree.KT`. -/
def CS4 : Nat := P521C6.SC
def KT4 : Nat := P521Tree.KT

/-- A copy of 32 bytes from `a` to `b`. -/
def mv (a b : Nat) : List Instr := [.evLoad (vreg 0) (at_ .rdi a), .evStore (at_ .rdi b) (vreg 0)]

/-- The four-lane constants, `n` limbs at `a`, to each half's at `v`. -/
def toHalves (n a v : Nat) : List Instr :=
  (List.range n).flatMap fun j => mv (a + 32 * j) (2 * v + 64 * j) ++ mv (a + 32 * j) (2 * v + 64 * j + 32)

/-- Half 0's `n` limbs at `v` to the four-lane ones at `a`. -/
def fromHalf (h n v a : Nat) : List Instr := (List.range n).flatMap fun j => mv (2 * v + 64 * j + 32 * h) (a + 32 * j)

/-- The constants: the signed comb's (`r10` at `KC`, `rbx` zero), the four-lane ones, each half's copies at
`P521Half.CS` and `P521Half.KT`; the first leaf at `r15`, two of them in `r13`. -/
def init : List Instr :=
  P521.HComb.init ++ setConst 44 CS4 (P521C6.wordsNum P521C6.constW1 44) ++
    setConst 60 KT4 (P521C6.wordsNum (fun i => P521K.kwordsK.getD i 0) 60) ++
    toHalves 11 CS4 P521Half.CS ++ toHalves 15 KT4 P521Half.KT ++
    [.mov .r15 (.reg .rdi), .alu .add .r15 (.imm (BitVec.ofNat 32 (2 * 1664))), .mov32 .r13 (.imm 2)]

/-- After leaves 0 and 1: leaves 2 to 8 from `2 · 5568`. -/
def mid : List Instr :=
  [.mov .r15 (.reg .rdi), .alu .add .r15 (.imm (BitVec.ofNat 32 (2 * 5568))), .mov32 .r13 (.imm 7)]

/-- Before the halves' code: pointers zero, `rax` and the masks it may use zero. -/
def reset : List Instr :=
  [.mov32 .rax (.imm 0)] ++ [KReg.k2, .k3, .k4, .k5, .k6, .k7].map (fun k => .kmovwK k .rax) ++
    [Reg.r8, .r9, .rdx, .r10, .r11].map fun r => .mov32 r (.imm 0)

/-- A late leaf at offset `v` of the halves (`rbx` already its digit). -/
def late (v : Nat) : Prog isa :=
  .seq (.block (setR10 KC ++ [.mov .r15 (.reg .rdi), .alu .add .r15 (.imm (BitVec.ofNat 32 (2 * v)))])) leafCode

/-- The 512-bit functions' names. -/
def zName (n : String) : String := (n.dropEnd 5).toString ++ "_zmm_ifma"

/-- A part of the halves' code, as four lanes: its constants' pointer and masks, then its steps. -/
def half (l : List P521C6.Step) : Prog isa :=
  .seq (.block (.lea .r10 (at_ .rdi P521Half.KT) :: LanesK.kInit)) (P521Half.steps P521Half.CS P521Half.mulKLit l)

/-- Its 512-bit code. -/
def halfZ (l : List P521C6.Step) : Prog isa := (Halves.wideC zName (half l)).getD (.block [])

/-- The halves' results (`x`, `n`, the scale) to the tail's inputs; the constants first, since the tail's last input
is where half 0's products' constants were. -/
def out : List Instr :=
  fromHalf 0 11 P521Half.CS CS4 ++ fromHalf 0 15 P521Half.KT KT4 ++
    (List.range 6).flatMap fun e => fromHalf (e / 3) 11 (P521Half.resAt.getD (e % 3) 0) (P521Tail.inAt.getD e 0)

/-- `[k]G` into `R`, twice its coordinates in Montgomery's form, for the `k` at `KS`, below the order: leaves 0 to 8,
the halves' first part, leaf 9, their second part, leaf 10, their last part, the tail. -/
def combCode (M : Mod) : Prog isa :=
  .seq (.block init) <| .seq leaves <| .seq (.block mid) <| .seq leaves <|
  .seq (.block reset) <| .seq (halfZ P521Half.stepsH0) <| .seq (late 5568) <|
  .seq (.block reset) <| .seq (halfZ P521Half.stepsH1) <| .seq (late 11552) <|
  .seq (.block reset) <| .seq (halfZ P521Half.stepsH2) <|
  .seq (.block (out ++ setR10 KT4 ++ LanesK.kInit)) <| .seq (P521C6.steps P521Tail.stepsT) <|
  .seq (.block (setR10 KC)) (P521.toW M)

end VG.Impl.Fe48.X86_64.P521Comb8
