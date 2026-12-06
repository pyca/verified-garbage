module

public import VerifiedGarbage.Impl.Fe58.AArch64.P521

/-!
# P-521 on AArch64 in 58-bit limbs: the joint multiplication

`[u]G + [v]Q`, for public scalars, from their signed digits below the area: those of `v` are bytes, of width five, and those
of `u` are words of 16 bits, of width nine. The table of `Q`'s odd multiples is the window method's, and the generator's
(`VG_P521_GTAB`, its odd multiples below 256) is in Montgomery's form.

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

/-- The count, whose loop goes over the digits from the top. -/
def count : List Instr := [.umov .x T0 .v30 0]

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
  [.movz .x T0 216 0, .mul .x T1 T1 T0, .add .x T1 T1 .x0, .addImm .x T1 T1 1872] ++ ofT 0 13 ++ ofT 1 14

/-- The generator's. -/
def entG : List Instr :=
  [.movz .x T0 144 0, .mul .x T1 T1 T0, .adrSym T0 "VG_P521_GTAB", .add .x T1 T1 T0] ++ ld9 A T1 0 ++ limbsA ++ sto 13 ++ ld9 A T1 72 ++ limbsA ++ sto 14

/-- The mixed addition, as a function. -/
def maddF : Prog isa := stepsFn "vg_p521_madd58" (maddS 13 14)

/-- The point in slots 13 and 14 added to the accumulator by `A`, or the accumulator set to it if it is the first. -/
def addE (A : Prog isa := maddF) : Prog isa :=
  .ite (.nonzero .x (B 1)) A <|
    .seq (.block (cp 13 4 ++ one 6 ++ [.movz .x T0 1 0, .str .x T0 .x0 FL])) (steps [⟨5, .sc 1 14, some (.sc 1 6), .no⟩])

/-- A digit: its point added, if it is not zero. -/
def digitE (byt mg ent : List Instr) (A : Prog isa := maddF) : Prog isa :=
  .seq (.block count) <| .seq (.block byt) <| .ite (.nonzero .x (B 0)) (.seq (.block (mg ++ ent ++ neg)) (addE A)) (.block [])

/-- A digit of each scalar, after the doubling `D`, by the mixed addition `A`. -/
def jbody (D : Prog isa := dbl1) (A : Prog isa := maddF) : Prog isa :=
  .seq D <| .seq (digitE (byte QD) mag entQ A) <| .seq (digitE byteG mag9 entG A) (.block next)

/-- Slots 4 to 6 zero, as the word that says whether the accumulator is set. -/
def jinit : List Instr :=
  [.movz .x T0 0 0, .str .x T0 .x0 FL] ++ (List.range 27).map (fun i => .str .x T0 .x0 (288 + 8 * i)) ++ cnt 522

/-- The accumulator in projective coordinates. -/
def proj : List Step := [⟨7, .sc 1 6, none, .no⟩, ⟨4, .sc 1 4, some (.sc 1 6), .no⟩, ⟨6, .sc 1 6, some (.sc 1 7), .no⟩]

/-- `[u]G + [v]Q`, or `Z = 0`: `X`, `Y` and `Z` as the sums of slots 16 and 17, 18 and 19, and 20 and 21. -/
def jmult (D : Prog isa := dbl1) (A : Prog isa := maddF) : Prog isa :=
  .seq (.block jinit) <| .seq (.loop (jbody D A) (.nonzero .x T0)) <| .seq (steps proj) (.block (words 4 16 ++ words 5 18 ++ words 6 20))

end VG.Impl.Fe58.AArch64
