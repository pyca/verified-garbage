module

public import VerifiedGarbage.Impl.Fe58.AArch64.P521Hybrid

/-!
# P-521 on AArch64 in 58-bit limbs: the joint multiplication

`[u]G + [v]Q`, for public scalars, from their signed digits below the area: those of `v` are bytes, of width five, and those
of `u` are words of 16 bits, of width nine. The table of `Q`'s odd multiples is the window method's, and the generator's
(`VG_P521_GTAB`, its odd multiples below 256) is in Montgomery's form. The doublings and additions are the key exchange's
(`Hyb`), each of which changes the accumulator's sign: here digits that are zero make the number of additions depend on the
scalars, so a word keeps the sign, and an entry is added with the sign of what the accumulator holds.

The additions are those of distinct points: where a digit's point is the accumulator's or its negative, `Z` becomes zero and
stays zero, and then another method is run instead, from the start.
-/

@[expose] public section

namespace VG.Impl.Fe58.AArch64

open VG VG.AArch64

/-- Where the digits are, below the area: the byte before digit 0 of `v`, and two bytes before digit 0 of `u`. -/
def QD : Nat := 4096 - 3304 + 1
def GD : Nat := 4096 - 1072 + 2

/-- A word that says whether the accumulator is set. -/
def FL : Nat := 1080

/-- A word that says whether the accumulator holds the sum (8) or its negative (0), as `neg` takes it. -/
def SG : Nat := 1088

/-- The count, whose loop goes over the digits from the top. -/
def count : List Instr := [.umov .x T0 .v8 1]

/-- The digit's byte in `B 0`, for the count in `T0`, and in `B 1` whether the accumulator is set. -/
def byte (d : Nat) : List Instr :=
  [.movz .x T1 (BitVec.ofNat 16 d) 0, .sub .x T1 .x0 T1, .add .x T1 T1 T0, .ldrb (B 0) T1 0, .ldr .x (B 1) .x0 FL]

/-- The low byte of `u`'s digit in `B 0`, its high byte in `T0`, and in `B 1` whether the accumulator is set. -/
def byteG : List Instr :=
  [.movz .x T1 (BitVec.ofNat 16 GD) 0, .sub .x T1 .x0 T1, .add .x T1 T1 T0, .add .x T1 T1 T0, .ldrb (B 0) T1 0, .ldrb T0 T1 1,
    .ldr .x (B 1) .x0 FL]

/-- The entry's number, half the digit's magnitude, in `T1`, and `B 0` as `neg` takes it: 8 for a positive digit, and 0 for a negative one. -/
def mag : List Instr :=
  [.lsr .x T0 (B 0) 7, .lsr .x T1 (B 0) 1, .movz .x AL 0 0, .sub .x AL AL T0, .logic .eor .x T1 T1 AL, .movz .x AL 63 0, .logic .and .x T1 T1 AL,
    .movz .x AL 1 0, .sub .x T0 AL T0, .lsl .x (B 0) T0 3]

/-- The same for a digit of width nine, whose sign is bit 7 of its high byte, in `T0`. -/
def mag9 : List Instr :=
  [.lsr .x T0 T0 7, .lsr .x T1 (B 0) 1, .movz .x AL 0 0, .sub .x AL AL T0, .logic .eor .x T1 T1 AL, .movz .x AL 127 0, .logic .and .x T1 T1 AL,
    .movz .x AL 1 0, .sub .x T0 AL T0, .lsl .x (B 0) T0 3]

/-- `Q`'s entry in slots 13 and 14. -/
def entQ : List Instr :=
  [.movz .x T0 144 0, .mul .x T1 T1 T0, .add .x T1 T1 .x0, .addImm .x T1 T1 2520] ++ ofT 0 13 ++ ofT 1 14

/-- The generator's. -/
def entG : List Instr :=
  [.movz .x T0 144 0, .mul .x T1 T1 T0, .adrSym T0 "VG_P521_GTAB", .add .x T1 T1 T0] ++ ld9 A T1 0 ++ limbsA ++ sto 13 ++ ld9 A T1 72 ++ limbsA ++ sto 14

/-- The word `SG` changed, as a doubling or an addition will change the sign. -/
def turn : List Instr := [.ldr .x T0 .x0 SG, .movz .x T1 8 0, .logic .eor .x T0 T0 T1, .str .x T0 .x0 SG]

/-- `B 0`, the entry's sign, changed if the accumulator holds the sum: an addition is to the accumulator's negative. -/
def sgn : List Instr := [.ldr .x T0 .x0 SG, .logic .eor .x (B 0) (B 0) T0]

/-- The point in slots 13 and 14 added to the accumulator's negative, or the accumulator set to it if it is the first. -/
def addE : Prog isa := .ite (.nonzero .x (B 1)) Hyb.maddF (.seq Hyb.initH (.block [.movz .x T0 1 0, .str .x T0 .x0 FL]))

/-- A digit: its point added, if it is not zero. -/
def digitE (byt mg ent : List Instr) : Prog isa :=
  .seq (.block count) <| .seq (.block byt) <| .ite (.nonzero .x (B 0)) (.seq (.block (mg ++ ent ++ (sgn ++ neg ++ turn))) addE) (.block [])

/-- The accumulator doubled, if it is set. -/
def dblE : Prog isa := .seq (.block (turn ++ [.ldr .x (B 1) .x0 FL])) (.ite (.nonzero .x (B 1)) (.seq (.block Hyb.bases) Hyb.dblF) (.block []))

/-- A digit of each scalar, after a doubling. -/
def jbody : Prog isa :=
  .seq dblE <| .seq (digitE (byte QD) mag entQ) <| .seq (digitE byteG mag9 entG)
    (.block [.umov .x T0 .v8 1, .subImm .x T0 T0 1, .vop (.ins .d2 .v8 1 T0)])

/-- The accumulator's coordinates zero. -/
def zers : List Instr :=
  .vop (.movi0 .v0) :: ((List.range 26).map (fun i => .strq .v0 .x0 (Hyb.pX + 16 * i)) ++ (List.range 5).map (fun i => .strq .v0 .x0 (Hyb.pN + 16 * i)))

/-- An accumulator that is not set. The count and lane 1 of `v30` wait in the high halves of `v8` and `v9` (`Hyb.multH`). -/
def jinit : List Instr :=
  [.movz .x T0 0 0, .str .x T0 .x0 FL, .str .x T0 .x0 SG, .umov .x T0 .v30 1, .vop (.ins .d2 .v9 1 T0)] ++ Hyb.consts ++ zers ++
    [.movz .x T0 522 0, .vop (.ins .d2 .v8 1 T0)]

/-- The accumulator's limbs in slots 4, 14 and 6, `2 Y` with the sum's sign. -/
def jout : List Instr :=
  [.umov .x T0 .v9 1, .vop (.ins .d2 .v30 1 T0)] ++ Hyb.outH Hyb.pX 4 ++ Hyb.outH Hyb.pN 14 ++ Hyb.outH Hyb.pZ 6 ++ .ldr .x (B 0) .x0 SG :: neg ++ one 5

/-- The accumulator in projective coordinates, from `3 X`, `2 Y` and `Z`: `6 X Z`, `6 Y` and `6 Z³`. -/
def proj : List Step :=
  [⟨7, .sc 1 6, none, .no⟩, ⟨4, .sc 1 4, some (.sc 2 6), .no⟩, ⟨5, .sc 1 14, some (.sc 3 5), .no⟩, ⟨6, .sc 2 6, some (.sc 3 7), .no⟩]

/-- `[u]G + [v]Q`, or `Z = 0`: `X`, `Y` and `Z` as the sums of slots 16 and 17, 18 and 19, and 20 and 21. -/
def jmult : Prog isa :=
  .seq (.block jinit) <| .seq (.loop jbody (.nonzero .x T0)) <| .seq (.block jout) <|
    .seq (steps proj) (.block (words 4 16 ++ words 5 18 ++ words 6 20))

end VG.Impl.Fe58.AArch64
