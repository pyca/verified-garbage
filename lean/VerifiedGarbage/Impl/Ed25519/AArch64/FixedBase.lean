module

public import VerifiedGarbage.Impl.Ed25519.AArch64.Pairs
public import VerifiedGarbage.Impl.Ed25519.AArch64.FieldMemory
public import VerifiedGarbage.Impl.Ed25519.AArch64.PointEncode
public import VerifiedGarbage.Impl.Ed25519.AArch64.Scalar
public import VerifiedGarbage.Impl.Ed25519.Comb26Table
public import VerifiedGarbage.Impl.Ed25519.AArch64.VerifyWindow
public import VerifiedGarbage.Impl.CallLink.AArch64

/-!
# Ed25519 on AArch64: base-point multiplication

`vg_ed25519_scalar_base(out = x0, scalar = x1, scratch = x2)`, an internal function: `[s]B`,
encoded. The comb is x86-64's (`Impl/Ed25519/Comb26Table.lean`): the scalar's radix-32 digits
`n_i` (`i < 51`, five bits each) and its bit 255 `b` give
`[s]B = [32] ([G']B + Σ_{j < 25} d_{2j+1} [1024^j]B) + Σ_{j < 26} d_{2j} [1024^j]B` for the
digits `d_i = n_i - 16`, from `-16` to `15`, from the start `combStart b`, which holds bit 255's
chunk and the digits' offset. Table `j` of the static `combSym` holds `[k]([1024^j]B)` for
`k = 1 … 16`, each as the twelve words of `[Y - X, Y + X, 2dT]` with `Z = 1`: 1536 bytes a
table. The accumulator (slots 0–3) starts at `combStart b`, adds the odd digits' entries, is
doubled five times, and adds the even digits'.

* The scalar's nibbles are first spread over the 64 bytes at `NIB` of the working space, then its
  bits over the 256 at `BIT` (`bitsBody`), from which a step reads its digit's five.
* The digits are secret. A step loads every word of its table into registers and keeps, by
  conditional selects on a counter from the digit's magnitude down, the words of the one entry
  (`select`); the identity's `[1, 1, 0]` stays for the magnitude 0. A negative digit's entry is
  negated under the sign (`negate`): `Y - X` and `Y + X` exchanged, and `p - 2dT` for `2dT`. The
  addresses depend on the working space's, the static's and the step alone.
* The addition (`addEntry`) is the unified one for an affine second point, with seven products;
  those that share an operand follow each other, and leave it in registers.
* A step is a function, `vg_ed25519_comb_step` (`step`), which both loops call.

`x1` is the address in the static and `x19` the digit's first bit, both public; `x10` is zero.
-/

@[expose] public section

namespace VG.Impl.Ed25519.AArch64

open VG.AArch64
open VG.Impl.Ed25519.AArch64.Pairs

/-! ## The tables -/

/-- The static holding the tables. -/
def combSym : String := "VG_ED25519_COMB"

/-- Coordinate `c` of a cached entry: `Y - X` (`c = 0`), `Y + X` (`c = 1`), `2dT` (`c = 2`). -/
def combCoord (p : Spec.Ed25519.Point) (c : Nat) : Spec.X25519.Fe :=
  if c = 0 then p.X else if c = 1 then p.Y else p.Z

/-- Word `j < 4` of coordinate `c` of entry `m + 1` of table `i`. -/
def combPart (i m c j : Nat) : Nat := (combCoord (Comb26.combCached i (m + 1)) c).val / 2 ^ (64 * j) % 2 ^ 64

/-- Word `q` of the tables: table `i = q / 192` takes 192, entry `m + 1` of it 12
(`m = q % 192 / 12`), coordinate `c` 4 (`c = q % 12 / 4`). -/
def combWord (q : Nat) : BitVec 64 := BitVec.ofNat 64 (combPart (q / 192) (q % 192 / 12) (q % 12 / 4) (q % 4))

/-- The words of the 26 tables, as the static `combSym` holds them. -/
def combWords : List (BitVec 64) := (List.range (26 * 192)).map combWord

/-- The static the comb reads. -/
def combConsts : List (String × List (BitVec 64)) := [(combSym, combWords)]

/-! ## The digits -/

/-- Byte of the working space from which on the 64 nibbles of the scalar are, one to a byte. -/
def NIB : Nat := 768

/-- The nibbles of byte `k` of the scalar, with 15 in `x11`. -/
def nibbleByte (k : Nat) : List Instr :=
  [.ldrb .x8 .x1 k, .lsr .x .x9 .x8 4, .logic .and .x .x8 .x8 .x11,
    .strb .x8 .x0 (NIB + 2 * k), .strb .x9 .x0 (NIB + (2 * k + 1))]

/-- The scalar's nibbles. -/
def scalarNibbles : List Instr := ([.movz .x .x11 15 0] : List Instr) ++ (List.range 32).flatMap nibbleByte

/-- Byte of the working space from which on the 256 bits of the scalar are, one to a byte: past
the slots that the comb's field code writes (0–14), and over the nibbles' first 32, which their
spreading has read before it writes over them. -/
def BIT : Nat := 544

/-- The bits of nibble `x2` (at `NIB + x2`) to bytes `BIT + 4 x2 …`, with 1 in `x11`; `x8`
nonzero while another nibble follows. -/
def bitsBody : List Instr :=
  [.add .x .x4 .x0 .x2, .ldrb .x3 .x4 NIB, .lsl .x .x6 .x2 2, .add .x .x5 .x0 .x6] ++
  (List.range 4).flatMap (fun k =>
    [.lsr .x .x7 .x3 k, .logic .and .x .x7 .x7 .x11, .strb .x7 .x5 (BIT + k)]) ++
  [.addImm .x .x2 .x2 1, .subImm .x .x8 .x2 64]

/-- The scalar's bits, from its nibbles. -/
def combBits : Prog isa :=
  .seq (.block [.movz .w .x11 1 0, .movz .w .x2 0 0]) (.loop (.block bitsBody) (.nonzero .x .x8))

/-- The chunk of five bits from bit `x19` (Horner's rule), as the magnitude of the digit
`n - 16` into `x8`, and its sign's mask (all ones for a negative digit) into `x9`; with zero in
`x10`. -/
def digit : List Instr :=
  [.add .x .x8 .x0 .x19, .ldrb .x9 .x8 (BIT + 4)] ++
  ([3, 2, 1, 0].flatMap fun k => [.ldrb .x2 .x8 (BIT + k), .add .x .x9 .x9 .x9, .add .x .x9 .x9 .x2]) ++
  [mov .x8 .x9, .subImm .x .x8 .x8 16, .lsr .x .x9 .x8 63,
    .sub .x .x9 .x10 .x9, .logic .eor .x .x8 .x8 .x9, .sub .x .x8 .x8 .x9]

/-! ## The entry -/

/-- The registers of the entry's twelve words. -/
def entryReg (q : Nat) : Reg :=
  [Reg.x4, .x5, .x6, .x7, .x12, .x13, .x14, .x15, .x21, .x22, .x23, .x24].getD q .x24

/-- The identity's entry, `[1, 1, 0]`. -/
def selectInit : List Instr :=
  (List.range 12).map fun q => .movz .w (entryReg q) (if q = 0 ∨ q = 4 then 1 else 0) 0

/-- Words `2 j` and `2 j + 1` of the candidate at `x1`, kept if the condition is `eq`. -/
def selectPair (j : Nat) : List Instr :=
  [.ldp .x2 .x3 .x1 (16 * j), .cselc .x (entryReg (2 * j)) .x2 (entryReg (2 * j)) .eq,
    .cselc .x (entryReg (2 * j + 1)) .x3 (entryReg (2 * j + 1)) .eq]

/-- The next candidate: kept if the count in `x8` comes to 0 at it. -/
def selectEntry : List Instr :=
  ([.subImm .x .x8 .x8 1, .tst .x .x8 .x8] : List Instr) ++ (List.range 6).flatMap selectPair ++
    ([.addImm .x .x1 .x1 96] : List Instr)

/-- The entry of the magnitude in `x8` of the table at `x1`, which it moves on to the next table. -/
def select : List Instr := selectInit ++ (List.range 16).flatMap fun _ => selectEntry

/-- `p - 2dT` into `x2, x17, x20, x8`, with zero in `x10`. -/
def negT : List Instr :=
  [.subImm .x .x2 .x10 19, .subImm .x .x3 .x10 1, .lsr .x .x8 .x3 1,
    .subs .x .x2 .x2 .x21, .sbcs .x .x17 .x3 .x22, .sbcs .x .x20 .x3 .x23, .sbc .x .x8 .x8 .x24]

/-- The entry, negated for a negative digit: `Y - X` in `x16, x4, x5, x6`, `Y + X` in `x12`–`x15`,
`2dT` in `x21`–`x24`. -/
def negateRegs : List Instr :=
  ([.tst .x .x9 .x9] : List Instr) ++
    swapWord .x16 .x4 .x12 ++ swapWord .x4 .x5 .x13 ++ swapWord .x5 .x6 .x14 ++
    swapWord .x6 .x7 .x15 ++
    ([.cselc .x .x21 .x2 .x21 .ne, .cselc .x .x22 .x17 .x22 .ne, .cselc .x .x23 .x20 .x23 .ne,
      .cselc .x .x24 .x8 .x24 .ne] : List Instr)

/-- The entry into slots 4–6. -/
def entryStore : List Instr :=
  storePairs (offset 4) .x16 .x4 .x5 .x6 ++ storePairs (offset 5) .x12 .x13 .x14 .x15 ++
    storePairs (offset 6) .x21 .x22 .x23 .x24

/-- Digit `x19`'s entry of the table at `x1` into slots 4–6. -/
def entry : List Instr := digit ++ (select ++ (negT ++ (negateRegs ++ entryStore)))

/-! ## The addition -/

/-- `(Y - X) (Y₂ - X₂)` into slot 8. -/
def addA : List Instr :=
  loadPairs (offset 1) .x4 .x5 .x6 .x7 ++ loadPairs (offset 0) .x21 .x22 .x23 .x24 ++
    diff4 .x12 .x13 .x14 .x15 .x4 .x5 .x6 .x7 .x21 .x22 .x23 .x24 .x2 .x3 ++ mulInto 8 4

/-- `(Y + X) (Y₂ + X₂)` into slot 9. -/
def addB : List Instr :=
  loadPairs (offset 1) .x4 .x5 .x6 .x7 ++ loadPairs (offset 0) .x21 .x22 .x23 .x24 ++
    sum3 .x12 .x13 .x14 .x15 .x4 .x5 .x6 .x7 .x21 .x22 .x23 .x24 .x2 .x3 ++ mulInto 9 5

/-- `e = b - a` into slot 7 and `h = b + a` into slot 11, for `a` in slot 8 and `b` in slot 9. -/
def addEH : List Instr :=
  loadPairs (offset 9) .x4 .x5 .x6 .x7 ++ loadPairs (offset 8) .x21 .x22 .x23 .x24 ++
    diff4 .x12 .x13 .x14 .x15 .x4 .x5 .x6 .x7 .x21 .x22 .x23 .x24 .x2 .x3 ++
    storePairs (offset 7) .x12 .x13 .x14 .x15 ++
    sum3 .x4 .x5 .x6 .x7 .x4 .x5 .x6 .x7 .x21 .x22 .x23 .x24 .x2 .x3 ++
    storePairs (offset 11) .x4 .x5 .x6 .x7

/-- `g = 2 Z + c` into slot 13 and `f = 2 Z - c` into `x12`–`x15`, for `c` in slot 10. -/
def addFG : List Instr :=
  loadPairs (offset 2) .x4 .x5 .x6 .x7 ++
    sum3 .x4 .x5 .x6 .x7 .x4 .x5 .x6 .x7 .x4 .x5 .x6 .x7 .x2 .x3 ++
    loadPairs (offset 10) .x21 .x22 .x23 .x24 ++
    diff4 .x12 .x13 .x14 .x15 .x4 .x5 .x6 .x7 .x21 .x22 .x23 .x24 .x2 .x3 ++
    sum4 .x4 .x5 .x6 .x7 .x4 .x5 .x6 .x7 .x21 .x22 .x23 .x24 .x2 .x3 ++
    storePairs (offset 13) .x4 .x5 .x6 .x7

/-- The point in slots 0–3 plus the entry in slots 4–6, in place. -/
def addEntry : List (List Instr) := [
  addA, addB, mulSlots 10 3 6, addEH, addFG,
  mulInto 2 13, mulInto 0 7,
  mulSlots 1 13 11, mulInto 3 7]

/-! ## The loop -/

/-- A step, `vg_ed25519_comb_step`: the entry of the digit at bit `x19` of the table at `x1`,
which it moves on to the next table, added to the accumulator. -/
def stepFn : Prog isa := .block (entry ++ addEntry.flatten)

/-- A call of the step, with the return address kept in `v1`, which it does not write. -/
def step : Prog isa := CallLink.AArch64.viaVec .v1 "vg_ed25519_comb_step" stepFn

/-- Slot `i` from slot `i + 4` if `x2` is nonzero. -/
def startPick (i : Slot) : List Instr :=
  loadPairs (offset i) .x4 .x5 .x6 .x7 ++ loadPairs (offset (i + 4)) .x12 .x13 .x14 .x15 ++
    [.tst .x .x2 .x2, .cselc .x .x4 .x12 .x4 .ne, .cselc .x .x5 .x13 .x5 .ne, .cselc .x .x6 .x14 .x6 .ne,
      .cselc .x .x7 .x15 .x7 .ne] ++
    storePairs (offset i) .x4 .x5 .x6 .x7

/-- Bit 255 of the scalar (bit 3 of nibble 63) into `x2`. -/
def topBitLoad : List Instr := [.ldrb .x2 .x0 (NIB + 63), .lsr .x .x2 .x2 3]

/-- The start for bit 255 (`Comb26.combStart b`) into slots 0–3, through slots 4–7. -/
def startSel : List Instr :=
  constPoint (Comb26.combStart false) ++ fieldCode [.const 4 (Comb26.combStart true).X,
    .const 5 (Comb26.combStart true).Y, .const 6 (Comb26.combStart true).Z, .const 7 (Comb26.combStart true).T] ++
  topBitLoad ++ startPick 0 ++ startPick 1 ++ startPick 2 ++ startPick 3

/-- The zero, the tables' address and the first digit's bit `b`. -/
def combRegs (b : Nat) : List Instr := [.movz .w .x10 0 0, .adrSym .x1 combSym, .movz .w .x19 (BitVec.ofNat 16 b) 0]

/-- The odd digits, bits `10 j + 5`, `j < 25`. -/
def oddSteps : Prog isa := .loop (.seq step (.block [.addImm .x .x19 .x19 10, .subImm .x .x8 .x19 255])) (.nonzero .x .x8)

/-- Five doublings, with the counter `x19`. -/
def doublings : Prog isa :=
  .seq (.block [.movz .w .x19 5 0]) (.loop (.block (fieldCode (dblOps true) ++ [.subImm .x .x19 .x19 1])) (.nonzero .x .x19))

/-- The even digits, bits `10 j`, `j < 26`. -/
def evenSteps : Prog isa := .loop (.seq step (.block [.addImm .x .x19 .x19 10, .subImm .x .x8 .x19 260])) (.nonzero .x .x8)

/-- `vg_ed25519_comb`: `[s]B` into slots 0–3, from the scalar's nibbles, which X25519's base-point
multiplication calls too. -/
def combFn : Prog isa :=
  .seq (.block startSel) <| .seq combBits <| .seq (.block (combRegs 5)) <| .seq oddSteps <| .seq doublings <|
    .seq (.block (combRegs 0)) evenSteps

/-- A call of `vg_ed25519_comb`, with the return address kept in `v0`, which it does not write. -/
def combMultiply : Prog isa := CallLink.AArch64.viaVec .v0 "vg_ed25519_comb" combFn

/-! ## The function -/

def scalarBaseSetup : List Instr := [.str .x .x0 .x2 48, mov .x0 .x2]

def scalarBaseEngine : Prog isa := .seq (.block scalarNibbles) (.seq combMultiply pointEncode)

def scalarBaseFinishArgs : List Instr := [mov .x2 .x0, .ldr .x .x0 .x0 48]

def scalarBaseFinish : Prog isa := .seq (.block scalarBaseFinishArgs) (.block scalarFinish)

/-- `(out, scalar, scratch) = (x0, x1, x2)`. -/
def scalarBase : Prog isa :=
  .seq (.block (scalarSave ++ scalarBaseSetup)) (.seq scalarBaseEngine scalarBaseFinish)

end VG.Impl.Ed25519.AArch64
