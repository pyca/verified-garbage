module

public import VerifiedGarbage.Impl.P384.AArch64.Window
public import VerifiedGarbage.Impl.Weave
public import VerifiedGarbage.Impl.Weierstrass.AArch64.HambDigits
public import VerifiedGarbage.Spec.P384

/-!
# P-384 on AArch64, not in Montgomery's form: multiples of the generator

`[k]G` for a secret `k`, by Hamburg's signed comb (`Proof/Weierstrass/HambOne.lean`) of `7` combs of `7` teeth in `8`
rounds, from its table (`VG_P384_COMB`, `Impl/P384/HComb8Table.lean`), in one accumulator: the digits of
`B = k + c₀` (`Impl/Weierstrass/AArch64/HambDigits.lean`'s `progS`: entries and signs alone), by rounds from the top,
the accumulator doubled before each round but the first, and in each round the combs in the order `ord`, which makes
every addition exact. Whether to double, and the table, come from the public count of digits left (`dmod`), the table
at place `x` of a round being comb `ord x`'s (`Impl/Ecdsa/P384/AArch64/Cfg.lean`).

The accumulator is `(X, Y, ZZ, ZZZ)`, the coordinates `X / ZZ` and `Y / ZZZ` with `ZZ^3 = ZZZ^2`, in slots 0 to 3. Each
mixed addition is one function (`madd`), its operations inline and in place (`maddIP`), their operands and results at
their slots' addresses (`stepAt`), woven with the selection of the next digit's point.
-/

@[expose] public section

namespace VG.Impl.P384.AArch64.Comb

open VG VG.AArch64
open VG.Impl.Mont.AArch64.P384Field (tl th)
open VG.Impl.Fe58.AArch64 (cnt next)

/-- Words of the area: the digit's byte and the digits' words. -/
def DG : Nat := 768
def DW : Nat := 1024

/-- The comb's shape: combs, teeth, rounds, digits. -/
def NC : Nat := 7
def NT : Nat := 7
def NS : Nat := 8
def ND : Nat := NC * NS

/-- The order of the combs in a round. -/
def ord : List Nat := [0, 1, 3, 4, 5, 6, 2]

/-- `c₀ = (2^N - 1 - n) / 2`. -/
def c0 : Nat := (2 ^ (NC * NT * NS) - 1 - Spec.P384.curve.n) / 2

/-- `B = k + c₀` for `k` in slot 10, and the digits' words. -/
def digits : Prog isa :=
  Impl.Weierstrass.AArch64.HambDigits.prog [.x1, .x2, .x3, .x4, .x5, .x6, .x7] .x8 .x9 .x10 .x13 .x14 6 480 c0 NC NT NS DW ord

/-- For the count `c` in `x2`, the place in its round of digit `n - c`, `(n - c) mod 7`, in `x16`: the quotient by a
product and a shift, exact below `59`. -/
def dmod (n : Nat) : List Instr :=
  [.movz .x .x16 n 0, .sub .x .x16 .x16 .x2, .movz .x .x17 37 0, .mul .x .x17 .x16 .x17, .lsr .x .x17 .x17 8,
   .movz .x .x2 NC 0, .mul .x .x2 .x17 .x2, .sub .x .x16 .x16 .x2]

/-- The next digit's word, by the count in lane 0 of `v30`: its byte in `x3` and `DG`, the entry's number in `x1`, and
its table, the one at its place in the round, in `x16`. -/
def hdig : List Instr :=
  [.umov .x .x2 .v30 0, .lsl .x .x3 .x2 3, .sub .x .x3 .x0 .x3, .addImm .x .x3 .x3 (DW + 8 * (ND + 1)), .ldr .x .x3 .x3 0,
   .andImm .x1 .x3 1 0 5, .andImm .x3 .x3 1 0 7, .str .x .x3 .x0 DG] ++ dmod (ND + 1) ++
  [.movz .x .x2 6144 0, .mul .x .x16 .x16 .x2, .adrSym .x2 "VG_P384_COMB", .add .x .x16 .x16 .x2]

/-- `n` entries of the selection, from where `p` is, by pairs of vectors: at most ten, in reach of `ldpq`. -/
def sel (p : Reg) (n : Nat) : List Instr :=
  (List.range n).flatMap fun e => ([.vop (.cmeq .d2 .v18 .v19 .v24), .vop (.add .d2 .v19 .v19 .v20)] : List Instr) ++
    (List.range 3).flatMap fun j => [.ldpq .v17 .v16 p (96 * e + 32 * j), .vop (.bsel .bit (Q (2 * j)) .v17 .v18),
      .vop (.bsel .bit (Q (2 * j + 1)) .v16 .v18)]

/-- The mixed addition's 60 entries from `x19`, ten at a time, `x19` moved on between them. -/
def selM : List Instr :=
  (List.range 5).flatMap (fun _ => sel .x19 10 ++ ([.addImm .x .x19 .x19 960] : List Instr)) ++ sel .x19 10

/-- The selection's start, with the first four entries: the next one is at `x16`, and where that is also in lane 1 of `v29`. -/
def start : List Instr :=
  [.movz .x .x2 1 0, .vop (.dup .d2 .v24 .x1), .vop (.dup .d2 .v20 .x2), .vop (.movi0 .v19)] ++ (List.range 6).map (fun i => .vop (.movi0 (Q i))) ++
  sel .x16 4 ++ [.addImm .x .x16 .x16 384, .vop (.ins .d2 .v29 1 .x16)]

/-- `x19` kept, and at the next entry: the mixed addition writes no other register its caller keeps, and leaves `x30`
the return address. -/
def enter : List Instr := [.vop (.ins .d2 .v29 0 .x19), .umov .x .x19 .v29 1]

/-- Slot `n`'s address: from `x0` for slots below 10, from `x27 = x0 + 480` for the others, so that every pair of its
words is in reach of `ldp` and `stp`. -/
def slotAt (n : Nat) : Reg × Nat := if n < 10 then (.x0, 48 * n) else (.x27, 48 * (n - 10))

/-- A step inline, its operands and its result at their slots' addresses. -/
def stepAt (s : Step) : List Instr :=
  s.k.bodyAt (slotAt s.a).1 (slotAt s.a).2 (slotAt s.b).1 (slotAt s.b).2 ++
    if s.k.wide then st2 .x0 (tl ++ th) WIDE else st2 (slotAt s.o).1 tl (slotAt s.o).2

/-- The point in slots 10 and 11 added to the accumulator, in place. -/
def maddIP : List Step := [
  ⟨.mul, 12, 10, 2⟩,     -- u = x ZZ
  ⟨.mul, 13, 11, 3⟩,     -- s = y ZZZ
  ⟨.sub, 12, 12, 0⟩,     -- h = u - X
  ⟨.sub, 13, 1, 13⟩,     -- r = Y - s
  ⟨.sqr, 6, 12, 0⟩,      -- k = h²
  ⟨.muln, 12, 12, 6⟩,    -- c = -h k
  ⟨.muln, 5, 0, 6⟩,      -- v = -X k
  ⟨.mul, 2, 2, 6⟩,       -- ZZ = ZZ k
  ⟨.muln, 3, 3, 12⟩,     -- ZZZ = -ZZZ c
  ⟨.sqr2, 0, 13, 5⟩,     -- X = r² + 2 v
  ⟨.add, 0, 0, 12⟩,      -- X = X + c
  ⟨.add, 5, 0, 5⟩,       -- t = X + v
  ⟨.wmul, 8, 1, 12⟩,     -- w = Y c
  ⟨.mulw, 1, 13, 5⟩]     -- Y = r t + w

/-- The mixed addition's operations inline. -/
def maddCode : List Instr := maddIP.flatMap stepAt

/-- The mixed addition, a function, woven with the selection's last 60 entries from `x19` (`selM`), `x27` at slot 10. -/
def madd : Prog isa :=
  .call "vg_p384_comb_madd" (.block (enter ++ [.addImm .x .x27 .x0 480] ++ Impl.Weave.weave maddCode selM ++
    [.umov .x .x19 .v29 0]))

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

/-- The digit's point added, after a doubling at the first position of a round, and the next one's made. -/
def body : Prog isa :=
  .seq (.block (.umov .x .x2 .v30 0 :: dmod ND)) <|
  .seq (.ite (.zero .x .x16) (steps dbl) (.block [])) <|
  .seq (.block (hdig ++ start)) <| .seq madd <|
  .block (finish ++ next)

def one : List Instr := [.movz .x .x1 1 0, .movz .x .x2 0 0, at_ PA 2, .stp .x1 .x2 PA 0, .stp .x2 .x2 PA 16, .stp .x2 .x2 PA 32, .stp .x1 .x2 PA 48, .stp .x2 .x2 PA 64, .stp .x2 .x2 PA 80]

/-- `k G` for the scalar `k` in slot 10: projective coordinates in slots 0 to 2. -/
def mult : Prog isa :=
  .seq digits <| .seq (.block (cnt (ND + 1))) <| .seq point <|
  .seq (.block (lod tl 10 ++ sto tl 0 ++ lod tl 11 ++ sto tl 1 ++ one ++ next)) <| .seq point <|
  .seq (.block next) <|
  .seq (.loop body (.nonzero .x .x16)) <|
  steps [⟨.mul, 0, 0, 3⟩, ⟨.mul, 1, 1, 2⟩, ⟨.mul, 2, 2, 3⟩]

end VG.Impl.P384.AArch64.Comb
