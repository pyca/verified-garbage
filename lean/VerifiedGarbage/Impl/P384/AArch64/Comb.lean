module

public import VerifiedGarbage.Impl.P384.AArch64.Window
public import VerifiedGarbage.Impl.Weave
public import VerifiedGarbage.Impl.Weierstrass.AArch64.HambDigits
public import VerifiedGarbage.Spec.P384

/-!
# P-384 on AArch64, not in Montgomery's form: multiples of the generator

`[k]G` for a secret `k`, by Hamburg's signed comb (`Proof/Weierstrass/HambOne.lean`) of `11` combs of `7` teeth in `5`
rounds, from its table (`VG_P384_COMB`, `Impl/P384/HComb5Table.lean`), in one accumulator: the digits of
`B = k + c₀` (`Impl/Weierstrass/AArch64/HambDigits.lean`), by rounds from the top, the accumulator doubled before each
round but the first, and in each round the combs in the order `ord`, which makes every addition exact. Whether to
double, and the table, come from the public count of digits left (`dmod`), the table at place `x` of a round being comb
`ord x`'s (`Impl/Ecdsa/P384/AArch64/Cfg.lean`).

The accumulator is `(X, Y, ZZ, ZZZ)`, the coordinates `X / ZZ` and `Y / ZZZ` with `ZZ^3 = ZZZ^2`, in slots 0 to 3. The
sum is made in slots 4 to 7, while the next digit's point is selected, and copied back.
-/

@[expose] public section

namespace VG.Impl.P384.AArch64.Comb

open VG VG.AArch64
open VG.Impl.Mont.AArch64.P384Field (tl)
open VG.Impl.Fe58.AArch64 (cnt next)

/-- Words of the area: the digit's byte and the digits' words. -/
def DG : Nat := 768
def DW : Nat := 1024

/-- The comb's shape: combs, teeth, rounds, digits. -/
def NC : Nat := 11
def NT : Nat := 7
def NS : Nat := 5
def ND : Nat := NC * NS

/-- The order of the combs in a round. -/
def ord : List Nat := [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 1]

/-- `c₀ = (2^N - 1 - n) / 2`. -/
def c0 : Nat := (2 ^ (NC * NT * NS) - 1 - Spec.P384.curve.n) / 2

/-- `B = k + c₀` for `k` in slot 10, and the digits' words. -/
def digits : Prog isa :=
  Impl.Weierstrass.AArch64.HambDigits.prog [.x1, .x2, .x3, .x4, .x5, .x6, .x7] .x8 .x9 .x10 .x13 .x14 6 480 c0 NC NT NS DW ord

/-- For the count `c` in `x2`, the place in its round of digit `n - c`, `(n - c) mod 11`, in `x16`: the quotient by a
product and a shift, exact below `57`. -/
def dmod (n : Nat) : List Instr :=
  [.movz .x .x16 n 0, .sub .x .x16 .x16 .x2, .movz .x .x17 373 0, .mul .x .x17 .x16 .x17, .lsr .x .x17 .x17 12,
   .movz .x .x2 NC 0, .mul .x .x2 .x17 .x2, .sub .x .x16 .x16 .x2]

/-- The next digit's word, by the count in lane 0 of `v30`: its byte in `x3` and `DG`, the entry's number in `x1`, and
its table, the one at its place in the round, in `x16`. -/
def hdig : List Instr :=
  [.umov .x .x2 .v30 0, .lsl .x .x3 .x2 3, .sub .x .x3 .x0 .x3, .addImm .x .x3 .x3 (DW + 8 * (ND + 1)), .ldr .x .x3 .x3 0,
   .andImm .x1 .x3 1 0 5, .andImm .x3 .x3 1 0 7, .str .x .x3 .x0 DG] ++ dmod (ND + 1) ++
  [.movz .x .x2 6144 0, .mul .x .x16 .x16 .x2, .adrSym .x2 "VG_P384_COMB", .add .x .x16 .x16 .x2]

/-- `n` entries of the selection, from where `p` is. -/
def sel (p : Reg) (n : Nat) : List Instr :=
  (List.range n).flatMap fun e => ([.vop (.cmeq .d2 .v18 .v19 .v24), .vop (.add .d2 .v19 .v19 .v20)] : List Instr) ++
    (List.range 6).flatMap fun i => [.ldrq .v17 p (96 * e + 16 * i), .vop (.bsel .bit (Q i) .v17 .v18)]

/-- The selection's start, with the first four entries: the next one is at `x16`, and where that is also in lane 1 of `v29`. -/
def start : List Instr :=
  [.movz .x .x2 1 0, .vop (.dup .d2 .v24 .x1), .vop (.dup .d2 .v20 .x2), .vop (.movi0 .v19)] ++ (List.range 6).map (fun i => .vop (.movi0 (Q i))) ++
  sel .x16 4 ++ [.addImm .x .x16 .x16 384, .vop (.ins .d2 .v29 1 .x16)]

/-- `x30` kept, and at the next entry. -/
def enter : List Instr := [.vop (.ins .d2 .v29 0 .x30), .umov .x .x30 .v29 1]
def leave : List Instr := [.addImm .x .x30 .x30 960, .vop (.ins .d2 .v29 1 .x30), .umov .x .x30 .v29 0]

/-- A step that is also a part of the selection, ten entries. -/
def stepS (s : Step) : Prog isa :=
  .seq (.block s.ptrs) (.call (s.k.name ++ "_select") (.block (enter ++ Impl.Weave.weave s.k.body (sel .x30 10) ++ s.k.tail ++ leave)))

def stepsS : List (Bool × Step) → Prog isa
  | [] => .block []
  | [(b, s)] => if b then stepS s else step s
  | (b, s) :: ss => .seq (if b then stepS s else step s) (stepsS ss)

/-- The point in slots 10 and 11 added to the accumulator, into slots 4 to 7. -/
def maddS : List (Bool × Step) := [
  (true, ⟨.mul, 12, 10, 2⟩),     -- u = x ZZ
  (true, ⟨.mul, 13, 11, 3⟩),     -- s = y ZZZ
  (false, ⟨.sub, 12, 12, 0⟩),    -- h = u - X
  (false, ⟨.sub, 13, 1, 13⟩),    -- r = Y - s
  (false, ⟨.sqr, 6, 12, 0⟩),     -- k = h²
  (true, ⟨.muln, 12, 12, 6⟩),    -- c = -h k
  (true, ⟨.muln, 5, 0, 6⟩),      -- v = -X k
  (true, ⟨.mul, 6, 2, 6⟩),       -- ZZ = ZZ k
  (true, ⟨.muln, 7, 3, 12⟩),     -- ZZZ = -ZZZ c
  (false, ⟨.sqr2, 4, 13, 5⟩),    -- X = r² + 2 v
  (false, ⟨.add, 4, 4, 12⟩),     -- X = X + c
  (false, ⟨.add, 5, 4, 5⟩),      -- t = X + v
  (false, ⟨.wmul, 8, 1, 12⟩),    -- w = Y c
  (false, ⟨.mulw, 5, 13, 5⟩)]    -- Y = r t + w

/-- The entry selected in slots 10 and 11, negated for a negative digit. -/
def finish : List Instr :=
  [.addImm .x .x16 .x0 480] ++ (List.range 6).map (fun i => .strq (Q i) .x16 (16 * i)) ++ [.ldr .x .x3 .x0 DG, .lsr .x .x3 .x3 7] ++ negY

/-- The next digit's point into slots 10 and 11. -/
def point : Prog isa :=
  .call "vg_p384_comb_point" <|
  .seq (.block (hdig ++ start ++ ([.movz .x .x2 6 0] : List Instr))) <|
  .seq (.loop (.block (sel .x16 10 ++ ([.addImm .x .x16 .x16 960, .subImm .x .x2 .x2 1] : List Instr))) (.nonzero .x .x2)) <|
  .block finish

/-- `(X, Y, ZZ, ZZZ)` in slots 0 to 3 doubled, for `a = -3`: the doubling by `2 Y` with every coordinate divided by the
powers of `2` that make it `Y`. -/
def dbl : List Step := [
  ⟨.sqr, 13, 1, 0⟩,     -- V = Y²
  ⟨.muln, 12, 1, 13⟩,   -- -W = -Y V
  ⟨.muln, 4, 0, 13⟩,    -- -S = -X V
  ⟨.sub, 5, 2, 0⟩,      -- ZZ - X
  ⟨.add, 6, 0, 2⟩,      -- X + ZZ
  ⟨.mul32, 5, 5, 6⟩,    -- -M = 3 (ZZ - X) (X + ZZ) / 2
  ⟨.mul, 2, 2, 13⟩,     -- ZZ = ZZ V
  ⟨.muln, 3, 3, 12⟩,    -- ZZZ = ZZZ W
  ⟨.wmul, 8, 1, 12⟩,    -- w = -W Y
  ⟨.sqr2, 0, 5, 4⟩,     -- X = M² - 2 S
  ⟨.add, 6, 0, 4⟩,      -- X - S
  ⟨.mulw, 1, 5, 6⟩]     -- Y = M (S - X) - W Y

/-- The sum, slots 4 to 7, into slots 0 to 3. -/
def copyAcc : List Instr :=
  [.addImm .x .x1 .x0 192] ++ (List.range 12).flatMap fun i => [.ldrq .v21 .x1 (16 * i), .strq .v21 .x0 (16 * i)]

/-- The digit's point added, after a doubling at the first position of a round, and the next one's made. -/
def body : Prog isa :=
  .seq (.block (.umov .x .x2 .v30 0 :: dmod ND)) <|
  .seq (.ite (.zero .x .x16) (steps dbl) (.block [])) <|
  .seq (.block (hdig ++ start)) <| .seq (stepsS maddS) <|
  .block (copyAcc ++ finish ++ next)

def one : List Instr := [.movz .x .x1 1 0, .movz .x .x2 0 0, at_ PA 2, .stp .x1 .x2 PA 0, .stp .x2 .x2 PA 16, .stp .x2 .x2 PA 32, .stp .x1 .x2 PA 48, .stp .x2 .x2 PA 64, .stp .x2 .x2 PA 80]

/-- `k G` for the scalar `k` in slot 10: projective coordinates in slots 0 to 2. -/
def mult : Prog isa :=
  .seq digits <| .seq (.block (cnt (ND + 1))) <| .seq point <|
  .seq (.block (lod tl 10 ++ sto tl 0 ++ lod tl 11 ++ sto tl 1 ++ one ++ next)) <| .seq point <|
  .seq (.block next) <|
  .seq (.loop body (.nonzero .x .x16)) <|
  steps [⟨.mul, 0, 0, 3⟩, ⟨.mul, 1, 1, 2⟩, ⟨.mul, 2, 2, 3⟩]

end VG.Impl.P384.AArch64.Comb
