module

public import VerifiedGarbage.Impl.Fe58.AArch64.P521
public import VerifiedGarbage.Impl.Weave
public import VerifiedGarbage.Impl.Weierstrass.AArch64.HambDigits
public import VerifiedGarbage.Spec.P521

/-!
# P-521 on AArch64 in 58-bit limbs: multiples of the generator

`[k]G` for a secret `k`, by Hamburg's signed comb (`Proof/Weierstrass/HambOne.lean`) of `15` combs of `7` teeth in `5`
rounds, from its table (`VG_P521_COMB`, `Impl/P521/HComb5Table.lean`), in one accumulator: the digits of
`B = k + c₀` (`Impl/Weierstrass/AArch64/HambDigits.lean`), by rounds from the top, the accumulator doubled before each
round but the first, and in each round the combs in ascending order, which makes every addition exact.

The accumulator is `(X, Y, ZZ, ZZZ)`, the coordinates `X / ZZ` and `Y / ZZZ` with `ZZ^3 = ZZZ^2`, in slots 4 to 7. The
sum is written over it in place, each coordinate once nothing reads its old value, while the next digit's point is
selected.
-/

@[expose] public section

namespace VG.Impl.Fe58.AArch64.Comb

open VG VG.AArch64

/-- Words of the area: the digit's byte and the digits' words. -/
def DG : Nat := 1520
def DW : Nat := 2200

/-- The comb's shape: combs, teeth, rounds, digits. -/
def NC : Nat := 15
def NT : Nat := 7
def NS : Nat := 5
def ND : Nat := NC * NS

/-- The order of the combs in a round. -/
def ord : List Nat := List.range NC

/-- `c₀ = (2^N - 1 - n) / 2`. -/
def c0 : Nat := (2 ^ (NC * NT * NS) - 1 - Spec.P521.curve.n) / 2

/-- `B = k + c₀` for `k` in slot 18, and the digits' words: in ten registers, which hold the sum for every `k`. -/
def digits : Prog isa :=
  Impl.Weierstrass.AArch64.HambDigits.prog ((List.range 9).map A ++ [B 5]) (B 0) (B 1) (B 2) (B 3) (B 4) 9 1296 c0 NC NT NS DW ord

/-- For the count `c` in `T1`, the place in its round of digit `n - c`, `(n - c) mod 15`, in `T0`: the quotient by a
product and a shift, exact below `77`. -/
def dmod (n : Nat) : List Instr :=
  [.movz .x T0 n 0, .sub .x T0 T0 T1, .movz .x (A 0) 137 0, .mul .x (A 0) T0 (A 0), .lsr .x (A 0) (A 0) 11,
   .movz .x T1 NC 0, .mul .x T1 (A 0) T1, .sub .x T0 T0 T1]

/-- The next digit's word, by the count in lane 0 of `v30`: its byte in `B 0` and `DG`, the entry's number in `B 1`,
and its table, the one at its place in the round, in `T0`. -/
def hdig : List Instr :=
  [.umov .x T1 .v30 0, .lsl .x (B 0) T1 3, .sub .x (B 0) .x0 (B 0), .addImm .x (B 0) (B 0) (DW + 8 * (ND + 1)), .ldr .x (B 0) (B 0) 0,
   .andImm (B 1) (B 0) 1 0 5, .andImm (B 0) (B 0) 1 0 7, .str .x (B 0) .x0 DG] ++ dmod (ND + 1) ++
  [.movz .x T1 9216 0, .mul .x T0 T0 T1, .adrSym T1 "VG_P521_COMB", .add .x T0 T0 T1]

/-- The selection's start, with the first entry: the next one is at `T0`, and where that is also in lane 1 of `v29`. -/
def start : List Instr :=
  [.movz .x T1 1 0, .vop (.dup .d2 .v24 (B 1)), .vop (.dup .d2 .v20 T1), .vop (.movi0 .v19), .vop (.cmeq .d2 .v18 .v19 .v24), .vop (.mov .v19 .v20)] ++
  (List.range 9).flatMap (fun i => [.ldrq (Q i) T0 (16 * i), .vop (.logic .and (Q i) (Q i) .v18)]) ++
  [.addImm .x T0 T0 144, .vop (.ins .d2 .v29 1 T0)]

/-- Nine entries, from where `p` is. -/
def sel9 (p : Reg) : List Instr :=
  (List.range 9).flatMap fun e => ([.vop (.cmeq .d2 .v18 .v19 .v24), .vop (.add .d2 .v19 .v19 .v20)] : List Instr) ++
    (List.range 9).flatMap fun i => [.ldrq .v17 p (144 * e + 16 * i), .vop (.bsel .bit (Q i) .v17 .v18)]

/-- Where a product woven with the selection puts its result: slot 16, from which it is copied to `OP`. -/
def PS : Nat := 1152

/-- `OP` kept, and at the next entry: the product, which puts its result at `x0`, uses every other register but `x28`
and `x30`, which holds nothing but the return address. -/
def enter : List Instr := [.vop (.ins .d2 .v29 0 OP), .umov .x OP .v29 1]

/-- The result copied from slot 16 to `OP`. -/
def copy : List Instr :=
  .addImm .x T2 .x0 PS :: ((List.range 4).flatMap (fun j => [.ldp T0 T1 T2 (16 * j), .stp T0 T1 OP (16 * j)]) ++
    [.ldr .x T0 T2 64, .str .x T0 OP 64])

/-- `OP` at the entry after the nine, and back, and the result copied to it. -/
def leave : List Instr := [.addImm .x OP OP 1296, .vop (.ins .d2 .v29 1 OP), .umov .x OP .v29 0] ++ copy

/-- A product, and the selection's next nine entries. -/
def mulS : Prog isa := .call "vg_p521_mul58_select" (.block (enter ++ Impl.Weave.weave (mulC false .x0 PS) (sel9 OP) ++ leave))

/-- The entry selected, whose coordinates the table holds as limbs, into slots 13 and 14, negated for a negative digit.
-/
def finish : List Instr :=
  [.addImm .x T0 .x0 936] ++ (List.range 9).map (fun i => .strq (Q i) T0 (16 * i)) ++
  [.ldr .x T0 .x0 DG, .lsr .x T0 T0 7, .movz .x T1 1 0, .sub .x T0 T1 T0, .lsl .x (B 0) T0 3] ++ neg

/-- The next digit's point into slots 13 and 14. -/
def point : Prog isa :=
  .call "vg_p521_comb_point" <|
  .seq (.block (hdig ++ start ++ ([.movz .x T1 7 0] : List Instr))) <|
  .seq (.loop (.block (sel9 T0 ++ ([.addImm .x T0 T0 1296, .subImm .x T1 T1 1] : List Instr))) (.nonzero .x T1)) <|
  .block finish

/-- A product, with the selection's next entries. -/
def stepS (s : Step) : Prog isa :=
  .seq (.block ((match s.f with | some f => form B f | none => []) ++ form A s.e ++ ([.addImm .x OP .x0 (72 * s.o)] : List Instr))) mulS

/-- Steps, those with the next entries' selection. -/
def stepsS : List (Bool × Step) → Prog isa
  | [] => .block []
  | [(b, s)] => if b then stepS s else step s
  | (b, s) :: ss => .seq (if b then stepS s else step s) (stepsS ss)

/-- The point in slots 13 and 14 added to the accumulator, in place. -/
def maddS : List (Bool × Step) := [
  (true, ⟨8, .sc 1 13, some (.sc 1 6), .no⟩),               -- u = x ZZ
  (true, ⟨9, .sc 1 14, some (.sc 1 7), .no⟩),               -- s = y ZZZ
  (false, ⟨10, .diff 8 4, none, .no⟩),                      -- c = h² for h = u - X
  (true, ⟨11, .diff 8 4, some (.sc 1 10), .no⟩),            -- d = h³
  (true, ⟨15, .sc 1 4, some (.sc 1 10), .no⟩),              -- q = X h²
  (true, ⟨6, .sc 1 6, some (.sc 1 10), .no⟩),               -- ZZ = ZZ h²
  (true, ⟨7, .sc 1 7, some (.sc 1 11), .no⟩),               -- ZZZ = ZZZ h³
  (true, ⟨10, .sc 1 5, some (.sc 1 11), .no⟩),              -- t = Y h³
  (false, ⟨4, .diff 9 5, none, .two 1 11 2 15⟩),            -- X = r² - d - 2 q for r = s - Y
  (false, ⟨5, .diff 9 5, some (.diff 15 4), .one 1 10⟩)]    -- Y = r (q - X) - t

/-- `(X, Y, ZZ, ZZZ)` in slots 4 to 7 doubled, for `a = -3`. -/
def dbl : List Step := [
  ⟨8, .sc 2 5, none, .no⟩,                       -- V = (2 Y)²
  ⟨9, .sc 2 5, some (.sc 1 8), .no⟩,             -- W = 2 Y V
  ⟨10, .sc 1 4, some (.sc 1 8), .no⟩,            -- S = X V
  ⟨11, .diff 4 6, some (.sum 4 6), .no⟩,         -- m = (X - ZZ) (X + ZZ)
  ⟨15, .sc 1 9, some (.sc 1 5), .no⟩,            -- W Y
  ⟨6, .sc 1 6, some (.sc 1 8), .no⟩,             -- ZZ = ZZ V
  ⟨7, .sc 1 7, some (.sc 1 9), .no⟩,             -- ZZZ = ZZZ W
  ⟨4, .sc 3 11, none, .one 2 10⟩,                -- X = (3 m)² - 2 S
  ⟨5, .sc 3 11, some (.diff 10 4), .one 1 15⟩]   -- Y = 3 m (S - X) - W Y

/-- The digit's point added, after a doubling at the first position of a round, and the next one's made. -/
def body : Prog isa :=
  .seq (.block (.umov .x T1 .v30 0 :: dmod ND)) <|
  .seq (.ite (.zero .x T0) (steps dbl) (.block [])) <|
  .seq (.block (hdig ++ start)) <| .seq (stepsS maddS) <|
  .block (finish ++ next)

/-- The coordinates as projective ones. -/
def proj : List Step := [⟨8, .sc 1 4, some (.sc 1 7), .no⟩, ⟨9, .sc 1 5, some (.sc 1 6), .no⟩, ⟨10, .sc 1 6, some (.sc 1 7), .no⟩]

/-- `k G` for the scalar in slot 18: `X`, `Y` and `Z` as the sums of slots 22 and 23, 24 and 25, and 26 and 27. -/
def mult : Prog isa :=
  .seq digits <| .seq (.block (cnt (ND + 1))) <| .seq point <|
  .seq (.block (cp 13 4 ++ one 6 ++ one 7)) <| .seq (steps [⟨5, .sc 1 14, some (.sc 1 6), .no⟩]) <| .seq (.block next) <| .seq point <|
  .seq (.block next) <|
  .seq (.loop body (.nonzero .x T0)) <|
  .seq (steps proj) (.block (words 8 22 ++ words 9 24 ++ words 10 26))

end VG.Impl.Fe58.AArch64.Comb
