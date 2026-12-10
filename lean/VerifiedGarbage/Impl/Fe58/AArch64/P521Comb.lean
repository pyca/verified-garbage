module

public import VerifiedGarbage.Impl.Fe58.AArch64.P521
public import VerifiedGarbage.Impl.Weave

/-!
# P-521 on AArch64 in 58-bit limbs: multiples of the generator

`[k]G` for a secret `k`, from the comb's table (`VG_P521_COMB`), by 75 signed digits of seven bits. They are those of `k`, or
for an even one of the order less `k`. Table `l` has the multiples of `2^(14 l) G`, for digits `2 l` and `2 l + 1`: a first pass adds the odd
digits, from the lowest; the sum is doubled seven times; and a second pass adds the even ones. No addition is of a point and itself, or its
negative (`Proof/Weierstrass/OddCombDbl.lean`).

The accumulator is `(X, Y, ZZ, ZZZ)`, the coordinates `X / ZZ` and `Y / ZZZ` with `ZZ^3 = ZZZ^2`, in slots 4 to 7, or the point at infinity,
until the first digit that is not zero: then word 207 is zero, and `ZZ` and `ZZZ` are 1. The next one is made in slots 16 to 19, and taken if
the digit is not zero.
-/

@[expose] public section

namespace VG.Impl.Fe58.AArch64.Comb

open VG VG.AArch64

/-- The scalar in slot `k`, or for an even one the order, in slot `n`, less it, times 2, into slot 20, and whether it is odd into slot 21. -/
def odd (k n : Nat) : List Instr := [.ldr .x T0 .x0 (72 * k), .movz .x T1 1 0, .logic .and .x T0 T0 T1, .str .x T0 .x0 1512] ++ digits k n 1 20

/-- The registers `A` as a number, divided by `2^t`. -/
def shr (t : Nat) : List Instr := (List.range 8).map (fun i => .extr .x (A i) (A (i + 1)) (A i) t) ++ [.lsr .x (A 8) (A 8) t]

/-- The next digit, as a byte, into word 190: the stream in slot 20 has a pass's digits fourteen bits apart. -/
def digit : List Instr :=
  lod A 20 ++ [.movz .x T1 255 0, .logic .and .x (B 0) (A 0) T1, .str .x (B 0) .x0 1520] ++ shr 14 ++ sto 20

/-- The entry's number, the magnitude of the digit in `B 0` less one, in `B 1`. -/
def index : List Instr :=
  [.lsr .x T0 (B 0) 7, .movz .x T1 0 0, .sub .x T1 T1 T0, .logic .eor .x (B 1) (B 0) T1, .movz .x T1 255 0, .logic .and .x (B 1) (B 1) T1, .addImm .x (B 1) (B 1) 1,
    .lsr .x (B 1) (B 1) 1, .subImm .x (B 1) (B 1) 1]

/-- `T0` at the table of the digit that the count in lane 0 of `v30` gives: table `39 - c`, or for the last count any. -/
def table : List Instr :=
  [.umov .x T0 .v30 0, .subImm .x T1 T0 2, .lsr .x T1 T1 63, .add .x T0 T0 T1, .movz .x T1 39 0, .sub .x T0 T1 T0, .movz .x T1 9216 0, .mul .x T0 T0 T1, .adrSym T1 "VG_P521_COMB",
    .add .x T0 T0 T1]

/-- The selection's start, with the first entry: the next one is at `T0`, and where that is also in lane 1 of `v29`. -/
def start : List Instr :=
  [.movz .x T1 1 0, .vop (.dup .d2 .v24 (B 1)), .vop (.dup .d2 .v20 T1), .vop (.movi0 .v19), .vop (.cmeq .d2 .v18 .v19 .v24), .vop (.mov .v19 .v20)] ++
  (List.range 9).flatMap (fun i => [.ldrq (Q i) T0 (16 * i), .vop (.logic .and (Q i) (Q i) .v18)]) ++
  [.addImm .x T0 T0 144, .vop (.ins .d2 .v29 1 T0)]

/-- Nine entries, from where `x30` is. -/
def sel9 : List Instr :=
  (List.range 9).flatMap fun e => ([.vop (.cmeq .d2 .v18 .v19 .v24), .vop (.add .d2 .v19 .v19 .v20)] : List Instr) ++
    (List.range 9).flatMap fun i => [.ldrq .v17 .x30 (144 * e + 16 * i), .vop (.bsel .bit (Q i) .v17 .v18)]

/-- `x30` kept, and at the next entry. -/
def enter : List Instr := [.vop (.ins .d2 .v29 0 .x30), .umov .x .x30 .v29 1]
def leave : List Instr := [.addImm .x .x30 .x30 1296, .vop (.ins .d2 .v29 1 .x30), .umov .x .x30 .v29 0]

/-- A product, and the selection's next nine entries. -/
def mulS : Prog isa := .call "vg_p521_mul58_select" (.block (enter ++ Impl.Weave.weave (mulC false) sel9 ++ leave))

/-- The entry selected, as limbs in slots 13 and 14, negated for a negative digit. -/
def finish : List Instr :=
  [.addImm .x T0 .x0 936] ++ (List.range 9).map (fun i => .strq (Q i) T0 (16 * i)) ++ limbs 13 13 ++ limbs 14 14 ++
  [.ldr .x T0 .x0 1520, .lsr .x T0 T0 7, .movz .x T1 1 0, .sub .x T0 T1 T0, .lsl .x (B 0) T0 3] ++ neg

/-- The digit's point into slots 13 and 14. -/
def point : Prog isa :=
  .call "vg_p521_comb_point" <|
  .seq (.block (digit ++ index ++ table ++ start ++ enter ++ ([.movz .x T1 7 0] : List Instr))) <|
  .seq (.loop (.block (sel9 ++ ([.addImm .x .x30 .x30 1296, .subImm .x T1 T1 1] : List Instr))) (.nonzero .x T1)) <|
  .block (([.umov .x .x30 .v29 0] : List Instr) ++ finish)

/-- A product, with the selection's next entries. -/
def stepS (s : Step) : Prog isa :=
  .seq (.block ((match s.f with | some f => form B f | none => []) ++ form A s.e ++ ([.addImm .x OP .x0 (72 * s.o)] : List Instr))) mulS

/-- Steps, those with the next entries' selection. -/
def stepsS : List (Bool × Step) → Prog isa
  | [] => .block []
  | [(b, s)] => if b then stepS s else step s
  | (b, s) :: ss => .seq (if b then stepS s else step s) (stepsS ss)

/-- The point in slots 13 and 14 added to the accumulator, into slots 16 to 19. -/
def maddS : List (Bool × Step) := [
  (true, ⟨8, .sc 1 13, some (.sc 1 6), .no⟩),               -- u = x ZZ
  (true, ⟨9, .sc 1 14, some (.sc 1 7), .no⟩),               -- s = y ZZZ
  (false, ⟨10, .diff 8 4, none, .no⟩),                      -- c = h² for h = u - X
  (true, ⟨11, .diff 8 4, some (.sc 1 10), .no⟩),            -- d = h³
  (true, ⟨15, .sc 1 4, some (.sc 1 10), .no⟩),              -- q = X h²
  (true, ⟨18, .sc 1 6, some (.sc 1 10), .no⟩),              -- ZZ = ZZ h²
  (true, ⟨19, .sc 1 7, some (.sc 1 11), .no⟩),              -- ZZZ = ZZZ h³
  (true, ⟨10, .sc 1 5, some (.sc 1 11), .no⟩),              -- t = Y h³
  (false, ⟨16, .diff 9 5, none, .two 1 11 2 15⟩),           -- X = r² - d - 2 q for r = s - Y
  (false, ⟨17, .diff 9 5, some (.diff 15 16), .one 1 10⟩)]  -- Y = r (q - X) - t

/-- Whether the next digit is zero, as a mask. -/
def zero : List Instr := [.lsr .x T0 (B 1) 63, .movz .x T1 0 0, .sub .x T0 T1 T0, .str .x T0 .x0 1528]

/-- The `2 n` words from word `d` keep those from word `s` where the mask in word `w` is zero. -/
def selw (w d s n : Nat) : List Instr :=
  [.ldr .x T0 .x0 (8 * w), .vop (.dup .d2 .v18 T0), .addImm .x T0 .x0 (8 * d), .addImm .x T1 .x0 (8 * s)] ++
  (List.range n).flatMap fun i => [.ldrq .v21 T0 (16 * i), .ldrq .v17 T1 (16 * i), .vop (.bsel .bif .v21 .v17 .v18), .strq .v21 T0 (16 * i)]

/-- The sum taken, if the digit is not zero: for the point at infinity, the entry, which slots 8 and 9 have with `ZZ` and `ZZZ` 1. Then
the accumulator is that point only if it was and the digit is zero. -/
def take : List Instr :=
  selw 207 144 72 9 ++ selw 207 162 54 9 ++ selw 191 36 144 18 ++
  [.ldr .x T0 .x0 1528, .movn .x T1 0 0, .logic .eor .x T0 T0 T1, .ldr .x T1 .x0 1656, .logic .orr .x T0 T0 T1, .str .x T0 .x0 1656]

/-- The digit's point added, and the next one's made. -/
def body : Prog isa :=
  .seq (.block (digit ++ index ++ table ++ start)) <| .seq (stepsS maddS) <|
  .block (take ++ ([.ldr .x (B 0) .x0 1520] : List Instr) ++ index ++ zero ++ finish ++ next)

/-- A pass: the digits of the stream in slot 20 added, those of tables `39 - c` to 37 for the count `c` in lane 0 of `v30`. -/
def pass : Prog isa :=
  .call "vg_p521_comb_pass" <|
  .seq (.block [.str .x .x30 .x0 1664]) <| .seq point <|
  .seq (.block (([.ldr .x (B 0) .x0 1520] : List Instr) ++ index ++ zero ++ next)) <|
  .seq (.loop body (.nonzero .x T0)) (.block [.ldr .x .x30 .x0 1664])

/-- Word 207, `inf`'s mask, the complement of word 191's. -/
def inv : List Instr := [.ldr .x T0 .x0 1528, .movn .x T1 0 0, .logic .eor .x T0 T0 T1, .str .x T0 .x0 1656]

/-- The first digit's entry as the accumulator, `(x, y, 1, 1)`: the point at infinity if the digit is zero. Then the count
for the next digit. -/
def init : Prog isa :=
  .seq point <| .seq (.block (cp 13 4 ++ (one 6 ++ one 7))) <| .seq (steps [⟨5, .sc 1 14, some (.sc 1 6), .no⟩]) <|
  .block (([.ldr .x (B 0) .x0 1520] : List Instr) ++ (index ++ (zero ++ (inv ++ next))))

/-- The accumulator doubled, `(X, Y, ZZ, ZZZ)` with `a = -3`. -/
def dblZ : List Step := [
  ⟨8, .sc 2 5, none, .no⟩,                       -- V = (2 Y)²
  ⟨9, .sc 2 5, some (.sc 1 8), .no⟩,             -- W = 2 Y V
  ⟨10, .sc 1 4, some (.sc 1 8), .no⟩,            -- S = X V
  ⟨11, .diff 4 6, some (.sum 4 6), .no⟩,         -- M / 3 = (X - ZZ) (X + ZZ)
  ⟨4, .sc 3 11, none, .one 2 10⟩,                -- X = M² - 2 S
  ⟨6, .sc 1 6, some (.sc 1 8), .no⟩,             -- ZZ = ZZ V
  ⟨7, .sc 1 7, some (.sc 1 9), .no⟩,             -- ZZZ = ZZZ W
  ⟨8, .sc 1 9, some (.sc 1 5), .no⟩,             -- t = W Y
  ⟨5, .sc 3 11, some (.diff 10 4), .one 1 8⟩]    -- Y = M (S - X) - t

/-- The accumulator doubled seven times, with `ZZ` and `ZZZ` 1 again for the point at infinity. -/
def dbl7 : Prog isa :=
  .seq (.block (cnt 7)) <| .seq (.loop (.seq (steps dblZ) (.block next)) (.nonzero .x T0)) <|
  .block (one 10 ++ one 11 ++ selw 207 54 90 9)

/-- The coordinates as projective ones, with the `Y` in slot 14. -/
def proj : List Step := [⟨8, .sc 1 4, some (.sc 1 7), .no⟩, ⟨9, .sc 1 14, some (.sc 1 6), .no⟩, ⟨10, .sc 1 6, some (.sc 1 7), .no⟩]

/-- `k G` for the scalar in slot 18 and the order in slot 19: `X`, `Y` and `Z` as the sums of slots 22 and 23, 24 and 25, and 26 and 27. -/
def mult : Prog isa :=
  .seq (.block (mask ++ odd 18 19 ++ cp 20 22 ++ lod A 20 ++ shr 7 ++ sto 20 ++ cnt 39)) <| .seq init <| .seq pass <| .seq dbl7 <|
  .seq (.block (cp 22 20 ++ cnt 39)) <| .seq pass <|
  .seq (.block (cp 5 14 ++ ([.ldr .x T0 .x0 1512, .lsl .x (B 0) T0 3] : List Instr) ++ neg)) <|
  .seq (steps proj) (.block (words 8 22 ++ words 9 24 ++ words 10 26))

end VG.Impl.Fe58.AArch64.Comb
