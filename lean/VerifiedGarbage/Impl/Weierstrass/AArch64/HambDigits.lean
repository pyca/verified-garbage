module

public import VerifiedGarbage.TCB.AArch64.Isa

/-!
# Hamburg's comb in one accumulator on AArch64: the digits

The comb of `Proof/Weierstrass/HambOne.lean` adds `nc s` digits, by rounds
from `s - 1` down and, in each, the combs in the order `ord`. Its digits are
the bits of `B = k + c₀` (`pre`), and they are written before the comb
runs, one word each, in the order it adds them: the word of position `x` of
round `r` is at `DW + 8 ((s - 1 - r) nc + x)`, and a word of zero follows the
last.

A word holds the entry's number (bits `0` to `t - 2`: comb `ord x`'s low
teeth in round `r`, or their complement for a clear top tooth), whether the
digit is negative (bit `7`: a clear top tooth), whether the accumulator is
doubled first (bit `8`: the first position of every round but the first), and
the comb (bits `16` on).

The words are made by a loop over the rounds from `0` (`body`): `B` is in the
registers `Bs`, shifted right one bit at each round, so that round `r`'s
teeth are at the same bits in every round; `ptr` is at the round's words,
from the last round's down, and `ctr` counts the rounds left. Every round's
first word has bit `8`, which the first round's then loses (`post`).

The combs of P-384 and P-521 read only the entry's number and the sign: they take whether to double, and which comb,
from their public count of digits, so that neither depends on the secret word.
-/

@[expose] public section

namespace VG.Impl.Weierstrass.AArch64.HambDigits

open VG.AArch64

/-- The word of position `x` in its round, from the teeth of comb `ord x` at the bits `(c t + j) s` of `Bs`, stored at
`ptr + 8 x`. -/
def word (Bs : List Reg) (tmp acc t2 ptr : Reg) (t s : Nat) (ord : List Nat) (x : Nat) : List Instr :=
  let c := ord.getD x 0
  [.movz .x acc 0 0] ++
  ((List.range t).flatMap fun j =>
    let q := (c * t + j) * s
    [.andImm tmp (Bs.getD (q / 64) .x0) 1 ((64 - q % 64) % 64) 0, .logicRor .orr .x acc acc tmp ((q % 64 + 64 - j) % 64)]) ++
  [.lsr .x t2 acc (t - 1), .subImm .x t2 t2 1, .logic .eor .x acc acc t2, .andImm acc acc 1 0 (t - 2),
   .andImm t2 t2 1 0 0, .logicRor .orr .x acc acc t2 57] ++
  (if x = 0 then [.movz .x t2 1 0, .logicRor .orr .x acc acc t2 56]
   else [.movz .x t2 (BitVec.ofNat 16 c) 0, .logicRor .orr .x acc acc t2 48]) ++
  [.str .x acc ptr (8 * x)]

/-- The registers `Bs`, as one number from the lowest, shifted right one bit. -/
def shift : List Reg → List Instr
  | [] => []
  | [r] => [.lsr .x r r 1]
  | r :: r' :: rs => .extr .x r r' r 1 :: shift (r' :: rs)

/-- A round: its words, `Bs` shifted, `ptr` at the round above's words and one round fewer left. -/
def body (Bs : List Reg) (tmp acc t2 ptr ctr : Reg) (nc t s : Nat) (ord : List Nat) : List Instr :=
  (List.range nc).flatMap (word Bs tmp acc t2 ptr t s ord) ++ shift Bs ++
  [.subImm .x ptr ptr (8 * nc), .subImm .x ctr ctr 1]

/-- The 64-bit constant `w` into `r`. -/
def cw (r : Reg) (w : Nat) : List Instr :=
  [.movz .x r (BitVec.ofNat 16 w) 0, .movk .x r (BitVec.ofNat 16 (w / 2 ^ 16)) 1, .movk .x r (BitVec.ofNat 16 (w / 2 ^ 32)) 2,
   .movk .x r (BitVec.ofNat 16 (w / 2 ^ 48)) 3]

/-- `c` added to the registers `rs`, from the carry `cf` (none for `adds`), through `tmp`. -/
def addC (tmp : Reg) : List Reg → Nat → Bool → List Instr
  | [], _, _ => []
  | r :: rs, c, cf => cw tmp (c % 2 ^ 64) ++ [if cf then .adcs .x r r tmp else .adds .x r r tmp] ++ addC tmp rs (c / 2 ^ 64) true

/-- The `n` words at `[x0 + o]` into `rs`, and zero into the rest. -/
def loadK : List Reg → Nat → Nat → List Instr
  | [], _, _ => []
  | r :: rs, n, o => (if n = 0 then .movz .x r 0 0 else .ldr .x r .x0 o) :: loadK rs (n - 1) (o + 8)

/-- `B = k + c₀` into `Bs`, `k`'s `n` words from `[x0 + kat]`, `ptr` at the last round's words and `ctr` at `s`. -/
def pre (Bs : List Reg) (tmp ptr ctr : Reg) (n kat c0 nc s DW : Nat) : List Instr :=
  loadK Bs n kat ++ addC tmp Bs c0 false ++ [.addImm .x ptr .x0 (DW + 8 * ((s - 1) * nc)), .movz .x ctr (BitVec.ofNat 16 s) 0]

/-- The first word without bit `8`, and the word of zero after the last. -/
def post (acc t2 : Reg) (nc s DW : Nat) : List Instr :=
  [.ldr .x acc .x0 DW, .movz .x t2 1 0, .logicRor .eor .x acc acc t2 56, .str .x acc .x0 DW,
   .movz .x acc 0 0, .str .x acc .x0 (DW + 8 * (nc * s))]

/-- From `k`'s `n` words at `[x0 + kat]`, the digits' words of `B = k + c₀` at `DW`. -/
def prog (Bs : List Reg) (tmp acc t2 ptr ctr : Reg) (n kat c0 nc t s DW : Nat) (ord : List Nat) : Prog isa :=
  .seq (.block (pre Bs tmp ptr ctr n kat c0 nc s DW)) <|
  .seq (.loop (.block (body Bs tmp acc t2 ptr ctr nc t s ord)) (.nonzero .x ctr)) <|
  .block (post acc t2 nc s DW)

/-! ## Words of the entry and the sign alone

A comb that takes whether to double and which comb from its public count of digits reads only a word's entry and
sign: `wordS` and `progS` write those alone, with neither bit `8` nor the comb. -/

/-- `word` without bit `8` and the comb: the entry's number and the sign. -/
def wordS (Bs : List Reg) (tmp acc t2 ptr : Reg) (t s : Nat) (ord : List Nat) (x : Nat) : List Instr :=
  let c := ord.getD x 0
  [.movz .x acc 0 0] ++
  ((List.range t).flatMap fun j =>
    let q := (c * t + j) * s
    [.andImm tmp (Bs.getD (q / 64) .x0) 1 ((64 - q % 64) % 64) 0, .logicRor .orr .x acc acc tmp ((q % 64 + 64 - j) % 64)]) ++
  [.lsr .x t2 acc (t - 1), .subImm .x t2 t2 1, .logic .eor .x acc acc t2, .andImm acc acc 1 0 (t - 2),
   .andImm t2 t2 1 0 0, .logicRor .orr .x acc acc t2 57, .str .x acc ptr (8 * x)]

/-- `body` of `wordS`. -/
def bodyS (Bs : List Reg) (tmp acc t2 ptr ctr : Reg) (nc t s : Nat) (ord : List Nat) : List Instr :=
  (List.range nc).flatMap (wordS Bs tmp acc t2 ptr t s ord) ++ shift Bs ++
  [.subImm .x ptr ptr (8 * nc), .subImm .x ctr ctr 1]

/-- `prog` of `wordS`: the words of the entries and the signs, and the word of zero after the last. -/
def progS (Bs : List Reg) (tmp acc t2 ptr ctr : Reg) (n kat c0 nc t s DW : Nat) (ord : List Nat) : Prog isa :=
  .seq (.block (pre Bs tmp ptr ctr n kat c0 nc s DW)) <|
  .seq (.loop (.block (bodyS Bs tmp acc t2 ptr ctr nc t s ord)) (.nonzero .x ctr)) <|
  .block [.movz .x acc 0 0, .str .x acc .x0 (DW + 8 * (nc * s))]

end VG.Impl.Weierstrass.AArch64.HambDigits
