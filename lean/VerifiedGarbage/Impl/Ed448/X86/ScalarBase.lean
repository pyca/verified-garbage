module

public import VerifiedGarbage.Impl.Ed448.HComb53
public import VerifiedGarbage.Impl.Ed448.Formulas
public import VerifiedGarbage.Impl.Ed448.X86.Scalar
public import VerifiedGarbage.Spec.Ed448

/-!
# Ed448 base-point multiplication on x86 (32-bit)

`vg_ed448_scalar_base(out = [esp + 4], scalar = [esp + 8], scratch = [esp + 12])`:
the encoding of `[s]B` for the 456-bit little-endian scalar `s`, without
pruning.

Field elements are X448's on this target (fourteen 32-bit words in the
128-byte slots of the working space, `Impl/X448/X86.lean`), and so is the
field arithmetic: multiplications (and squarings, as multiplications of a
slot by itself), additions and subtractions, which are calls of the field
functions `vg_gf448_r32_*` (their arguments in the 20 bytes of stack below
the return address), the constant-time swap, the inversion, the full
reduction of slot 1 and its output. Points are the
specification's projective coordinates `(X : Y : Z)`. As in X448, `edi`
holds the working space; the callee-saved
registers are saved in the working space's first 16 bytes
(`Impl/Ed448/X86/Scalar.lean`'s `save`).

The scalar's bits are expanded into bytes at `BITS` (byte `t` is bit `t`), as
X448 expands its scalar, and bits 456–464 are zeroed: the comb reads 465. It is
Hamburg's signed comb of 3 combs of 5 teeth, 31 bits apart, over `[1/2] B`
(`Proof/Ed448/HComb.lean`), with one accumulator (slots 0–2), which starts at
the affine point `HComb53.start`; slots 10 and 11 hold 1 and `d`, and the
others zero (`combVal`). Column `j`, from 30 down to 0 (`combRounds`), adds comb
`c`'s signed entry for `c = 2, 1, 0` (`combColumn`, `combStep`): the index of its entry
is its four low teeth's bits, each compared with the top tooth's (`digit`; the
teeth are 31 bytes apart, from `BITS + j + 155 c`); the entry is selected into
slots 8 and 9 from comb `c`'s 16 (`scan`, two loops from entry 15 down to 0, for
`x` and then `y`, read every entry of the table, and OR its words under the mask
of its index being the digit's into SSE2 accumulators; the static
`combSym`, 3 tables of 1792 bytes, `Impl/Ed448/HComb53.lean`); its `x` is negated
if the top tooth's bit is 0 (`negate`); and the affine point is added (`addAff`:
RFC 8032 §5.2.4's addition). Every column but the last is followed by a
doubling (RFC 8032 §5.2.4's formulas, `Impl/Ed448/Formulas.lean`'s `doubleOps`).
So the same instructions run, at the same addresses, whatever the scalar. The
pointers to the current bits and table and the column counter are kept in the
working space (`BP`, `TP`, `JB`, `JC`), as the field operations' calls change the
registers. The result is then encoded (§5.2.2): `Z` inverted with X448's addition
chain, `x = X/Z` (into slot 1) fully reduced and its low bit written as the top
bit of the output's 57th byte, and `y = Y/Z` fully reduced and written as its
first 56 bytes.

The address of the static comes from a balanced frame (`symPush`) and is kept in
the working space, at `TPTR`.

The only branches are on the loop counters, and every address is a pointer
plus a constant or a counter, so only the pointers can affect timing.
-/

@[expose] public section

namespace VG.Impl.Ed448.X86

open VG.X86
open VG.Impl.X448.X86 (at_ sc ld st slot BITS X2 Op ops freeze invert bitsLoop copy)

/-! ## Field programs on the slots -/

/-- A field operation (`Impl/Ed448/Formulas.lean`) as X448's. -/
def toOp : FOp → Impl.X448.X86.Op
  | .mul o a b => .mul (slot o) (slot a) (slot b)
  | .sqr o a => .mul (slot o) (slot a) (slot a)
  | .add o a b => .add (slot o) (slot a) (slot b)
  | .sub o a b => .sub (slot o) (slot a) (slot b)

def field (l : List FOp) : Prog isa := ops (l.map toOp)

/-! ## Initial slots -/

/-- The initial value of slot `i` for verification: `R = (0 : 1 : 1)`, `Q` the base point and
`d`, and zero elsewhere. -/
def initVal (i : Nat) : Nat :=
  if i = 0 then Spec.Ed448.identity.X.val
  else if i = 1 then Spec.Ed448.identity.Y.val
  else if i = 2 then Spec.Ed448.identity.Z.val
  else if i = 8 then Spec.Ed448.basePoint.X.val
  else if i = 9 then Spec.Ed448.basePoint.Y.val
  else if i = 10 then Spec.Ed448.basePoint.Z.val
  else if i = 11 then Spec.Ed448.d.val
  else 0

/-- The initial value of slot `i` for the fixed-base comb: the accumulator (slots 0–2) the affine
start `HComb53.start`, 1 and `d` in slots 10 and 11, and zero elsewhere. -/
def combVal (i : Nat) : Nat :=
  if i = 0 then HComb53.start.1.val
  else if i = 1 then HComb53.start.2.val
  else if i = 2 ∨ i = 10 then 1
  else if i = 11 then Spec.Ed448.d.val
  else 0

/-- Word `k` of the value `v`. -/
def initLimb (v k : Nat) : Nat := v / 2 ^ (32 * k) % 2 ^ 32

/-- Word `k` of slot `i`, whose value is `v`, through `edx = edi + 64`, the address of slot 0,
if it is not zero (the slots are zeroed first). -/
def initStep (v i k : Nat) : List Instr :=
  if initLimb v k = 0 then []
  else [.mov .eax (.imm (BitVec.ofNat 32 (initLimb v k))), .store (at_ .edx (128 * i + 4 * k)) .eax]

def initSlot (v i : Nat) : List Instr := (List.range 14).flatMap (initStep v i)

/-- The 704 words of the slots zeroed, through `edx` from `edi + 64` (`eax`
counts them down). -/
def zeroSlots : Prog isa :=
  .seq (.block [.mov .edx (.reg .edi), .alu .add .edx (.imm 64), .mov .ebx (.imm 0), .mov .eax (.imm 704)])
    (.loop (.block [.store (at_ .edx 0) .ebx, .alu .add .edx (.imm 4), .alu .sub .eax (.imm 1)]) .ne)

/-- Every slot `i` set to its initial value `v i`. The stores are through `edx`, not
`edi`: the taint analysis records public words it stores at known offsets of
the working space, and the constants (the base point and `d`) would stay in
that record through the whole ladder, slowing every check of a store. -/
def initSlots (v : Nat → Nat) : Prog isa :=
  .seq zeroSlots (.block ([.mov .edx (.reg .edi), .alu .add .edx (.imm 64)] ++
    (List.range 22).flatMap fun i => initSlot (v i) i))

/-! ## The scalar's bits -/

/-- All 456 bits of the scalar (the argument at `[esp + 8]`), by `bitsLoop`. -/
def baseBits : Prog isa := .seq (.block [.mov .esi (.mem (at_ .esp 8))]) (bitsLoop BITS 57 .ebx)

/-- The bytes of bits `a` to 464 at `BITS`, zeroed: the comb reads 465. -/
def zeroBits (a : Nat) : List Instr :=
  .mov .edx (.imm 0) :: (List.range (465 - a)).map fun j => .store8 (sc (BITS + a + j)) .dl

/-- The callee-saved registers saved, the slots initialized and the scalar's bits, with zeros
above them. -/
def baseEntry : Prog isa := .seq (.block (save 12)) (.seq (initSlots combVal) (.seq baseBits (.block (zeroBits 456))))

/-! ## Pieces of a selection -/

/-- `ebx = -(ecx = edx)`: the mask of the entry `edx` counts, for `ecx` and `edx` the index and the
entry, each plus one. -/
def selMask : List Instr :=
  [.mov .eax (.reg .ecx), .alu .xor .eax (.reg .edx), .alu .sub .eax (.imm 1),
    .shift .shr .eax 31, .mov .ebx (.imm 0), .alu .sub .ebx (.reg .eax)]

/-- `T` (slots 3–5) into `R` (slots 0–2). -/
def takeOps : List Op := [.copy (slot 0) (slot 3), .copy (slot 1) (slot 4), .copy (slot 2) (slot 5)]

/-! ## The fixed-base comb -/

/-- The word of the working space holding the address of the tables. -/
def TPTR : Nat := 4096

/-- The word holding the address of the current comb `c`'s bits of the current column `j`,
`edi + BITS + j + 155 c`. -/
def BP : Nat := 4100

/-- The word holding the address of the current comb's table, `[TPTR] + 1792 c`. -/
def TP : Nat := 4104

/-- The word holding the address of the current column's bits of comb 0, `edi + BITS + j`. -/
def JB : Nat := 4108

/-- The word holding the number of columns left after the current one, `j`. -/
def JC : Nat := 4112

/-- The static holding the comb's tables. -/
def combSym : String := "VG_X448_COMB"

/-- Word `i` (of 64 bits) of the tables: comb `c = i / 224` takes 1792 bytes, the `x` and then the
`y` of its entries `0 … 15`, seven words each (`Impl/Ed448/HComb53.lean`). -/
def combWord (i : Nat) : BitVec 64 :=
  let e := HComb53.table (i / 224) (i % 112 / 7)
  BitVec.ofNat 64 ((if i % 224 < 112 then e.1 else e.2).val / 2 ^ (64 * (i % 7)))

/-- The words of the 3 combs' tables, as the static `combSym` holds them. -/
def combWords : List (BitVec 64) := (List.range (3 * 224)).map combWord

/-- The static the comb reads. -/
def combConsts : List (String × List (BitVec 64)) := [(combSym, combWords)]

/-- The static's address, obtained in a balanced four-byte CALL frame (`symPush`; the saved
`eip` is popped into `ecx`), to `TPTR`. -/
def tblSetup : Prog isa :=
  .seq (.frame (.symPush .eax combSym) (.block []) (.pop .ecx 1)) (.block [st .eax TPTR])

/-- The index of the entry, from the bits at `esi` (comb `c`'s teeth, 31 bytes apart), into `ecx`:
bit `m` of it is 1 exactly when tooth `m < 4`'s bit is the top tooth's, whose bit is in `ebx`. -/
def digitT : List Instr :=
  [.movzx8 .ebx (at_ .esi 124), .mov .ecx (.imm 0)] ++
  [3, 2, 1, 0].flatMap fun m =>
    [.alu .add .ecx (.reg .ecx), .movzx8 .eax (at_ .esi (31 * m)), .alu .xor .eax (.reg .ebx),
      .alu .xor .eax (.imm 1), .alu .add .ecx (.reg .eax)]

/-- The index from the bits at `[BP]`. -/
def digit : List Instr := ld .esi BP :: digitT

/-- The accumulator of chunk `i` of a coordinate (words `4 i … 4 i + 3`): `xmm0`–`xmm3`. -/
def accX : Nat → XReg
  | 0 => .xmm0
  | 1 => .xmm1
  | 2 => .xmm2
  | _ => .xmm3

/-- The accumulators zeroed. -/
def accZero : List Instr := (List.range 4).map fun i => .xop (.bin .pxor (accX i) (accX i))

/-- Chunk `i` of the coordinate at `esi + c`, under the mask in `xmm7`, ORed into its accumulator:
16 bytes, or the last 8 (`i = 3`). -/
def selChunk (c i : Nat) : List Instr :=
  [if i < 3 then .movdquLoad .xmm4 (at_ .esi (c + 16 * i)) else .movqLoad .xmm4 (at_ .esi (c + 48)),
    .xop (.bin .pand .xmm4 .xmm7), .xop (.bin .por (accX i) .xmm4)]

/-- The index plus one in `ecx`, 16 in `edx` and the last entry's address in `esi`, the accumulators
zeroed. -/
def scanInit : List Instr :=
  accZero ++ [.alu .add .ecx (.imm 1), .mov .edx (.imm 16), .alu .add .esi (.imm (15 * 56))]

/-- Coordinate `c` (0 for `x`, 896 for `y`) of entry `edx - 1`, at `esi`, ORed into the accumulators
if it is the index's entry (the mask in `xmm7`); `esi` and `edx` moved to the entry before it. ZF
is set after entry 0. -/
def scanStep (c : Nat) : List Instr :=
  selMask ++ [.xop (.movd .xmm7 .ebx), .xop (.pshufd .xmm7 .xmm7 0)] ++ (List.range 4).flatMap (selChunk c) ++
    [.alu .sub .esi (.imm 56), .alu .sub .edx (.imm 1)]

/-- The accumulators into the slot at `o`. -/
def accStore (o : Nat) : List Instr :=
  [.movdquStore (sc o) .xmm0, .movdquStore (sc (o + 16)) .xmm1, .movdquStore (sc (o + 32)) .xmm2,
    .movqStore (sc (o + 48)) .xmm3]

/-- `x` into slot 8, the accumulators zeroed, and `edx` and `esi` back at entry 15. -/
def scanMid : List Instr :=
  accStore (slot 8) ++ accZero ++ [.mov .edx (.imm 16), .alu .add .esi (.imm (16 * 56))]

/-- The entry of index `ecx` of the table at `esi` into slots 8 and 9, every entry read, from entry
15 down to 0: its `x` in a loop over the entries, then its `y`, each in SSE2 accumulators. -/
def scan : Prog isa :=
  .seq (.block scanInit) <| .seq (.loop (.block (scanStep 0)) .ne) <| .seq (.block scanMid) <|
    .seq (.loop (.block (scanStep 896)) .ne) (.block (accStore (slot 9)))

/-- The entry's `x` negated if the top tooth's bit (at `esi + 124`) is 0 (`ebx` = the bit less 1), by
swapping slots 8 and 12, which holds `-x` (slot 21 is zero). -/
def negateT : List Instr :=
  [.movzx8 .ebx (at_ .esi 124), .alu .sub .ebx (.imm 1)] ++ Impl.X448.X86.cswap (slot 8) (slot 12)

/-- The negation, from the bits at `[BP]`. -/
def negate : List Instr := [ld .esi BP] ++ negateT

/-- `(X : Y : Z) + (x, y)` (RFC 8032 §5.2.4, for `Z₂ = 1` and `d = -39081`) into slots `x`, `y` and
`z`, for `(X : Y : Z)` there and `(x, y)` in slots 8 and 9, with the temporaries 12–18. -/
def addAff (x y z : Nat) : List Op := [
  .mul (slot 12) (slot z) (slot z), .mul (slot 13) (slot x) (slot 8), .mul (slot 14) (slot y) (slot 9),
  .mul (slot 15) (slot 13) (slot 14), .mulSmall (slot 15) (slot 15), .add (slot 16) (slot x) (slot y),
  .add (slot 17) (slot 8) (slot 9), .mul (slot 16) (slot 16) (slot 17), .sub (slot 16) (slot 16) (slot 13),
  .sub (slot 16) (slot 16) (slot 14), .sub (slot 17) (slot 14) (slot 13), .add (slot 18) (slot 12) (slot 15),
  .sub (slot 12) (slot 12) (slot 15), .mul (slot 13) (slot z) (slot 18), .mul (slot x) (slot 13) (slot 16),
  .mul (slot 13) (slot z) (slot 12), .mul (slot y) (slot 13) (slot 17), .mul (slot z) (slot 18) (slot 12)]

/-- The signed entry of the comb at `[BP]` and `[TP]` added to the accumulator (slots 0–2): `select`,
the negation and the addition, the pointers' loads blocks of their own. -/
def combAdd : Prog isa :=
  .seq (.block [ld .esi BP]) <| .seq (.block digitT) <| .seq (.block [ld .esi TP]) <| .seq scan <|
  .seq (ops [.sub (slot 12) (slot 21) (slot 8)]) <| .seq (.block [ld .esi BP]) <| .seq (.block negateT) <|
    ops (addAff 0 1 2)

/-- Comb `c`'s signed entry of the column added to the accumulator (slots 0–2), and `BP` and `TP`
moved to comb `c - 1`. ZF is clear while another comb follows: it is set by `[TP] - [TPTR] + 1792`,
which is `1792 c`. -/
def combStep : Prog isa :=
  .seq combAdd
    (.block [ld .eax BP, .alu .sub .eax (.imm 155), st .eax BP, ld .eax TP, .alu .sub .eax (.imm 1792),
      st .eax TP, .alu .sub .eax (.mem (sc TPTR)), .alu .add .eax (.imm 1792)])

/-- A column: the 3 combs' signed entries, from comb 2 down to 0, from the bits at `[JB]` and the
tables at `[TPTR]`. -/
def combColumn : Prog isa :=
  .seq (.block [ld .eax JB, .alu .add .eax (.imm 310), st .eax BP, ld .eax TPTR, .alu .add .eax (.imm 3584),
    st .eax TP]) (.loop combStep .ne)

/-- The 31 columns, from 30 down to 0, a doubling between two. -/
def combRounds : Prog isa :=
  .seq (.block [.mov .eax (.reg .edi), .alu .add .eax (.imm (BitVec.ofNat 32 (BITS + 30))), st .eax JB,
    .mov .eax (.imm 30), st .eax JC]) <|
  .seq combColumn <|
  .loop (.seq (field doubleOps) <| .seq (.block [ld .eax JB, .alu .sub .eax (.imm 1), st .eax JB]) <|
    .seq combColumn (.block [ld .eax JC, .alu .sub .eax (.imm 1), st .eax JC])) .ne

/-- `[s] B` into slots 0–2, from the 465 bits of `s` and the initial slots. -/
def combBase : Prog isa := .seq tblSetup combRounds

/-! ## The encoding -/

/-- The output's address into `esi`, and the low bit of the fully reduced
`x` (slot 1) as the top bit of its 57th byte. -/
def signBit : List Instr :=
  [.mov .esi (.mem (at_ .esp 4)), ld .eax X2, .alu .and .eax (.imm 1), .shift .ror .eax 25,
    .store8 (at_ .esi 56) .al]

/-- `1/Z` into slot 21, `y = Y/Z` into slot 4 and `x = X/Z` into slot 1; `x`
fully reduced and its low bit written; `y` copied into slot 1, fully reduced
and written to the output's first 56 bytes; then the callee-saved registers
restored. -/
def baseEncode : Prog isa :=
  .seq invert <| .seq (ops [.mul (slot 4) (slot 1) (slot 21), .mul X2 (slot 0) (slot 21)]) <|
    .block (freeze ++ signBit ++ copy X2 (slot 4) ++ freeze ++
      (List.range 14).flatMap Impl.X448.X86.packWord ++ Impl.X448.X86.restore)

/-- `vg_ed448_scalar_base(out = [esp + 4], scalar = [esp + 8], scratch = [esp + 12])`. -/
def scalarBase : Prog isa := .seq baseEntry (.seq combBase baseEncode)

end VG.Impl.Ed448.X86
