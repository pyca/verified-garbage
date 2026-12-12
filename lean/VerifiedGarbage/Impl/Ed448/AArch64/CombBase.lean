module

public import VerifiedGarbage.Spec.Ed448
public import VerifiedGarbage.Impl.X448.AArch64.Base
public import VerifiedGarbage.Impl.Ed448.AArch64.Point56

/-!
# Ed448's fixed-base comb on AArch64, as a function

`vg_ed448_r56_comb_base(ws = x0, n = x1)`: `[k] B` in slots 0–2, for the scalar `k` whose `8 n`
bits (`n` 56, X448, or 57, Ed448) are bytes at `BITS`, by the signed comb of 2 combs of 5 teeth,
46 bits apart, over `[1/2] B` (`Proof/Ed448/HComb.lean`, the tables of
`Impl/Ed448/HComb52.lean` in the static `Base.combSym`). The 460 bits it reads are the scalar's
and zeros above them (`init`, which also sets the accumulator, slots 3–5, to the start
`HComb52.start`, and slot 20 to 1, which the doubling's reduction needs).

Column `j`, from 45 down to 0 (`rounds`), adds comb `c`'s signed entry for `c` = 1, then 0
(`column`, whose counter `x19` goes from 2 down to 0), and every column but the last is followed
by a doubling (`vg_ed448_r56_point_double`, which changes `x1`, kept in `x19` meanwhile). A step
(`step`): `x1` points at comb `c`'s bits of column `j`, `BITS + j + 230 c`; the index of its entry
is its four low teeth's bits, each compared with the top tooth's (`digit`, 46 bytes apart); the
entry is selected from comb `c`'s 16 (`select`): AdvSIMD compares the index with each entry's
(`cmeq`), and inserts each of its 16 words into the selected entry's under that mask (`bit`), so
every entry of the table is read; its `x` is negated if the top tooth's bit is 0 (`negate`); and
`affFn` adds it to the accumulator. The branches are on `x19` and `x9`, which count the combs and
the columns, and the addresses are pointers plus constants or the counters: none depends on the
scalar.

X448's multiplication of the base point and Ed448's call it (`call`), and find `[k] B` in slots 0–2.

The steps' AdvSIMD products use every vector register and `x21`–`x28` (the products' scalar
halves): so the function keeps `x21`–`x28` in the upper halves of `v8`–`v15`, whose lower halves
are callee-saved, stores those at `CSAVE`, and loads them back at the end; and it keeps `x19` and
the return address, which the steps' calls change, at `XSAVE`. Both are bytes that no field
operation, addition or doubling stores to, below `ACC`.
-/

@[expose] public section

namespace VG.Impl.Ed448.AArch64.CombBase

open VG.AArch64
open VG.Impl.X448.AArch64 (st ld slot BITS)
open VG.Impl.X448.AArch64.Fast (codeOf)
open VG.Impl.X448.AArch64.Base (OX OY ZERO t affCall constSlot combSym)
open VG.Impl.Curve448.AArch64.Neon (V stq)

/-- Where `v8`–`v15` are stored while the steps run: between the callers' saved registers (from
byte 2880) and the bits (from `BITS`), bytes no field operation stores to. -/
def CSAVE : Nat := 2944

/-- Where `x19` and the return address are stored while the steps run: after the 460 bits. -/
def XSAVE : Nat := 3536

/-- `ws` into `x3` and the mask into `x12`, `x21`–`x28` into the upper halves of `v8`–`v15`
(whose lower halves are callee-saved), `v8`–`v15` stored at `CSAVE`, `x19` and `x30` at `XSAVE`,
and `n` into `x19`. -/
def save : List Instr :=
  [.addImm .x .x3 .x0 0, .movz .x .x12 0xffff 0, .movk .x .x12 0x0fff 1] ++
  (List.range 8).map (fun k => .vop (.ins .d2 (Curve448.AArch64.Neon.V (8 + k)) 1
    (Impl.X448.AArch64.Fast.saved k))) ++
  (List.range 8).map (fun k => Curve448.AArch64.Neon.stq (8 + k) (CSAVE + 16 * k)) ++
  [st .x19 XSAVE, st .x30 (XSAVE + 8), .addImm .x .x19 .x1 0]

/-- `v8`–`v15` loaded back, and `x21`–`x28` from their upper halves. -/
def restore : List Instr :=
  (List.range 8).map (fun k => Curve448.AArch64.Neon.ldq (8 + k) (CSAVE + 16 * k)) ++
  (List.range 8).map (fun k => .umov .x (Impl.X448.AArch64.Fast.saved k) (Curve448.AArch64.Neon.V (8 + k)) 1)

/-! ## A step -/

/-- `x2` = the index of the entry from the teeth at `x1`, 46 bytes apart: bit `i < 4` is 1 exactly
if tooth `i`'s bit is the top tooth's (at `x1 + 184`, into `x5`). -/
def digit : List Instr :=
  [.ldrb .x5 .x1 184, .movz .x .x2 0 0, .movz .x .x7 1 0] ++
  (List.range 4).flatMap fun i =>
    [.ldrb .x6 .x1 (46 * i), .logic .eor .x .x6 .x6 .x5, .sub .x .x6 .x7 .x6, .lsl .x .x6 .x6 i,
     .add .x .x2 .x2 .x6]

/-- Word pair `w < 8` (`x` for `w < 4`, `y` from 4) of entry `m` of the table at `x9`, inserted
into `v w` under the mask `v18`. -/
def selPair (m w : Nat) : List Instr :=
  [.ldrq (V (16 + w % 2)) .x9 ((if w < 4 then 0 else 1024) + 64 * m + 16 * (w % 4)),
   .vop (.bsel .bit (V w) (V (16 + w % 2)) .v18)]

/-- Entry `m`: the mask `v18` of its index `v19` being `x2` (broadcast in `v24`), the index moved
on by `v20` (ones), and its words inserted. -/
def selEntry (m : Nat) : List Instr :=
  [.vop (.cmeq .d2 .v18 .v19 .v24), .vop (.add .d2 .v19 .v19 .v20)] ++
    (List.range 8).flatMap (selPair m)

/-- The entry of index `x2` of comb `x19`'s table selected into slots 6–7 (`x` in `v0`–`v3`, `y` in
`v4`–`v7`): every entry's words read, and inserted under the mask of its index being `x2`. -/
def select : List Instr :=
  [.adrSym .x9 combSym, .lsl .x .x6 .x19 11, .add .x .x9 .x9 .x6,
   .vop (.dup .d2 .v24 .x2), .movz .x .x6 1 0, .vop (.dup .d2 .v20 .x6), .vop (.movi0 .v19)] ++
  (List.range 8).map (fun i => .vop (.movi0 (V i))) ++
  (List.range 16).flatMap selEntry ++
  (List.range 4).map (fun i => stq i (OX + 16 * i)) ++
  (List.range 4).map (fun i => stq (4 + i) (OY + 16 * i))

/-- The entry's `x` negated if the top tooth's bit (at `x1 + 184`) is 0, its mask `bit - 1` all
ones (`t 0` holds `-x`); and `x1` moved to the next comb's bits, 230 bytes before. -/
def negate : List Instr :=
  codeOf [.sub (t 0) ZERO OX] ++ [.ldrb .x6 .x1 184, .subImm .x .x6 .x6 1] ++
    Curve448.AArch64.cswap OX (t 0) ++ [.subImm .x .x1 .x1 230]

/-- One step, for comb `c = x19 - 1`, which it leaves in `x19`: its signed entry added to the
accumulator. -/
def step : Prog isa :=
  .seq (.block (.subImm .x .x19 .x19 1 :: digit ++ select)) <| .seq (.block negate) affCall

/-- One column: combs 1 and 0. -/
def column : Prog isa := .seq (.block [.movz .x .x19 2 0]) (.loop step (.nonzero .x .x19))

/-! ## The function -/

/-- The accumulator doubled, `x1` kept in `x19`. -/
def dbl : Prog isa :=
  .seq (.block [.addImm .x .x19 .x1 0]) (.seq Point56.doubleCall (.block [.addImm .x .x1 .x19 0]))

/-- The 46 columns, from `x1 = BITS + 45 + 230`: after a column, `x1` is 460 before the next's,
and `x9 = x1 - (BITS - 230)` is the column's index `j`, a doubling and another column following
while it is not zero. -/
def rounds : Prog isa :=
  .seq (.block [.addImm .x .x1 .x3 (BITS + 45 + 230)]) <|
  .loop (.seq column <| .seq (.block [.sub .x .x9 .x1 .x3, .subImm .x .x9 .x9 (BITS - 230)]) <|
    .ite (.nonzero .x .x9) (.seq dbl (.block [.addImm .x .x1 .x1 459, .movz .x .x9 1 0])) (.block []))
    (.nonzero .x .x9)

/-- Bytes `BITS + a` to `BITS + b - 1` zeroed (from `x4`). -/
def zeros (a b : Nat) : List Instr := (List.range (b - a)).map fun i => .strb .x4 .x3 (BITS + a + i)

/-- The accumulator at the start, slot 20 at 1, and the bits from `8 n` (`n = x19`) to 459 zero. -/
def init : Prog isa :=
  .seq (.block (constSlot (slot 5) 1 ++ constSlot (slot 20) 1 ++
      constSlot (slot 3) HComb52.start.1 ++ constSlot (slot 4) HComb52.start.2 ++
      [.movz .x .x4 0 0, .subImm .x .x9 .x19 56])) <|
  .ite (.nonzero .x .x9) (.block (zeros 456 460)) (.block (zeros 448 460))

/-- `vg_ed448_r56_comb_base`. -/
def combBaseFn : Prog isa :=
  .seq (.block save) <| .seq init <| .seq rounds <|
  .block (Point56.copy3 0 3 ++ restore ++ [ld .x19 XSAVE, ld .x30 (XSAVE + 8)])

/-- A call of `vg_ed448_r56_comb_base` for `n` bytes of scalar (from `ws` in `x3`), the return
address kept in a lane of `v8`, which the function keeps. -/
def call (n : Nat) : Prog isa :=
  .seq (.block [.vop (.ins .d2 .v8 0 .x30), .movz .x .x1 n 0]) <|
  .seq (fnCall "vg_ed448_r56_comb_base" combBaseFn)
    (.block [.umov .x .x30 .v8 0])

end VG.Impl.Ed448.AArch64.CombBase
