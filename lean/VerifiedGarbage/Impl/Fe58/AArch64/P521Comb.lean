module

public import VerifiedGarbage.Impl.Fe58.AArch64.P521
public import VerifiedGarbage.Impl.Weave
public import VerifiedGarbage.Impl.Weierstrass.AArch64.HambDigits
public import VerifiedGarbage.Spec.P521

/-!
# P-521 on AArch64 in 58-bit limbs: multiples of the generator

`[k]G` for a secret `k`, by Hamburg's signed comb (`Proof/Weierstrass/Hamburg.lean`) of `4` combs of `7` teeth in `19`
columns, from its table (`VG_P521_COMB`, `Impl/P521/HTreeTable.lean`, as halves of the coordinates): the digits of
`B = k + c₀` (`Impl/Weierstrass/AArch64/HambDigits.lean`), by columns from the top.

The result so far is kept as the sum of two points `U` and `V` over one scale, never added up until the next column's
entries `T₀` to `T₃` are there. A column then takes `R = U + V`, `A = T₀ + T₁` and `B = T₂ + T₃` over a common scale,
and leaves `U = R + A` and `V = R + B`, whose sum is `2 R + T₀ + ⋯ + T₃` (`Proof/P521/TreeCol.lean`): it has no
doubling, and its seven sums of affine points share their scales' products.

An entry of a table is selected by reading all 64, nine at a time while a product is computed: seven products an entry,
and four entries a column, so that each column selects the next one's entries. The count of entries is in lane 0 of `v30`,
and the selection of one goes on across calls: its number in `v24`, its sum in `Q`, and where it is in lane 1 of `v29`.
-/

@[expose] public section

namespace VG.Impl.Fe58.AArch64.Comb

open VG VG.AArch64

/-- Bytes of the area: the digits' words. -/
def DW : Nat := 1944

/-- The comb's shape: combs, teeth, columns, digits. -/
def NC : Nat := 4
def NT : Nat := 7
def NS : Nat := 19
def ND : Nat := NC * NS

/-- The order of the combs in a column. -/
def ord : List Nat := List.range NC

/-- `c₀ = (2^N - 1 - n) / 2`. -/
def c0 : Nat := (2 ^ (NC * NT * NS) - 1 - Spec.P521.curve.n) / 2

/-- `B = k + c₀` for `k` in slot 18, and the digits' words: in ten registers, which hold the sum for every `k`. -/
def digits : Prog isa :=
  Impl.Weierstrass.AArch64.HambDigits.prog ((List.range 9).map A ++ [B 5]) (B 0) (B 1) (B 2) (B 3) (B 4) 9 1296 c0 NC NT NS DW ord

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

/-- Nine entries without a product. -/
def scan : Prog isa := .call "vg_p521_comb_scan" (.block (enter ++ sel9 ++ leave))

/-- With `c` in lane 0 of `v30`, the words of digit `76 - c`, whose entry has been selected, in `B 0`, and of the next one
in `B 1`; and where the entry goes in `OP`, slots `15 + 2 i` and `16 + 2 i` for the comb `i = -c mod 4`. -/
def pickA : List Instr :=
  [.umov .x T1 .v30 0, .lsl .x (B 0) T1 3, .sub .x (B 0) .x0 (B 0), .addImm .x (B 0) (B 0) (DW + 8 * ND), .ldp (B 0) (B 1) (B 0) 0,
   .movz .x T0 0 0, .sub .x T0 T0 T1, .andImm T0 T0 1 0 1, .lsl .x (B 2) T0 7, .lsl .x (B 3) T0 4, .add .x (B 2) (B 2) (B 3),
   .add .x OP .x0 (B 2), .addImm .x OP OP 1080]

/-- The entry selected, stored at `OP`, its second number `y` negated for a negative digit: `2^522 - 2 - y`, twice the
modulus less `y`, limb by limb. Limb 0 of no `y` in the table is `2^58 - 1`, so that no limb borrows. -/
def pickB : List Instr :=
  (List.range 9).map (fun i => .strq (Q i) OP (16 * i)) ++
  (ld9 A OP 72 ++ (bias 1 10 ++ ([.lsr .x (B 0) (B 0) 7, .movz .x (B 2) 0 0, .subs .x (B 0) (B 2) (B 0)] ++
  ((List.range 9).flatMap (fun i => [.sub .x (B 2) (biasR i) (A i), .csel .x (A i) (A i) (B 2)]) ++ st9 OP 72))))

/-- The count down by one, the next digit's table, that of its comb, in `T0`, and its entry's number in `B 1`. -/
def pickC : List Instr :=
  [.subImm .x T1 T1 1, .vop (.ins .d2 .v30 0 T1), .movz .x T0 0 0, .sub .x T0 T0 T1, .andImm T0 T0 1 0 1, .movz .x T1 9216 0,
   .mul .x T0 T0 T1, .adrSym T1 "VG_P521_COMB", .add .x T0 T0 T1, .andImm (B 1) (B 1) 1 0 5]

/-- The entry selected stored, and the next one's selection started. -/
def pick : Prog isa := .call "vg_p521_comb_point" (.block (pickA ++ (pickB ++ (pickC ++ start))))

/-- A product, with the selection's next entries. -/
def stepS (s : Step) : Prog isa :=
  .seq (.block ((match s.f with | some f => form B f | none => []) ++ form A s.e ++ ([.addImm .x OP .x0 (72 * s.o)] : List Instr))) mulS

/-- A part of a column. -/
inductive Item where
  /-- A step. -/
  | st (s : Step)
  /-- A step that is a product, with the selection's next nine entries. -/
  | sel (s : Step)
  /-- The selection's next nine entries. -/
  | scan
  /-- The end of an entry's selection, and the start of the next one's. -/
  | pick
  /-- A slot copied to another. -/
  | cp (n o : Nat)

def item : Item → Prog isa
  | .st s => step s
  | .sel s => stepS s
  | .scan => scan
  | .pick => pick
  | .cp n o => .block (AArch64.cp n o)

def items : List Item → Prog isa
  | [] => .block []
  | [i] => item i
  | i :: is => .seq (item i) (items is)

/-- The four next entries: a loop, counted in lane 0 of `v28`, with `x30` kept in lane 0 of `v31`. -/
def fill : Prog isa :=
  .call "vg_p521_comb_fill" <|
  .seq (.block [.vop (.ins .d2 .v31 0 .x30), .movz .x T0 4 0, .vop (.ins .d2 .v28 0 T0)]) <|
  .seq (.loop (.seq (items [.scan, .scan, .scan, .scan, .scan, .scan, .scan, .pick])
    (.block [.umov .x T0 .v28 0, .subImm .x T0 T0 1, .vop (.ins .d2 .v28 0 T0)])) (.nonzero .x T0)) <|
  .block [.umov .x .x30 .v31 0]

/-- The first column: `U = T₀ + T₁` in slots 4 and 5, `V = T₂ + T₃` in slots 6 and 7 and `L` in slot 8, from `T₀` in slots
23 and 24 and the others in slots 17 to 22. -/
def firstI : List Item := [
  .cp 15 23,
  .cp 16 24,
  .st ⟨9, .diff 17 23, some (.diff 21 19), .no⟩,     -- W₁ = (x₁ - x₀) (x₃ - x₂)
  .st ⟨10, .sc 1 9, none, .no⟩,                      -- W₁²
  .st ⟨11, .diff 18 24, some (.diff 21 19), .no⟩,    -- A's slope
  .st ⟨25, .sc 1 9, some (.sc 1 10), .no⟩,           -- W₁³
  .st ⟨26, .sc 1 10, some (.sum 23 17), .no⟩,        -- A's h
  .st ⟨24, .sc 1 25, some (.sum 24 18), .no⟩,        -- A's w
  .st ⟨4, .sc 1 11, none, .one 2 26⟩,                -- A
  .st ⟨5, .sc 1 11, some (.diff 26 4), .one 1 24⟩,
  .st ⟨23, .diff 22 20, some (.diff 17 23), .no⟩,    -- B's slope
  .st ⟨24, .sc 1 10, some (.sum 19 21), .no⟩,        -- B's h
  .st ⟨10, .sc 1 25, some (.sum 20 22), .no⟩,        -- B's w
  .st ⟨6, .sc 1 23, none, .one 2 24⟩,                -- B
  .st ⟨7, .sc 1 23, some (.diff 24 6), .one 1 10⟩,
  .st ⟨8, .sc 1 9, some (.diff 6 4), .no⟩]           -- L = W₁ (X_B - X_A)

/-- Another column, with the selection of the next one's entries. -/
def colI : List Item := [
  .cp 15 23,
  .cp 16 24,
  .sel ⟨9, .diff 17 23, some (.diff 21 19), .no⟩,     -- D = (x₁ - x₀) (x₃ - x₂)
  .sel ⟨10, .diff 6 4, some (.sc 1 9), .no⟩,          -- d = (X_V - X_U) D
  .sel ⟨9, .diff 7 5, some (.sc 1 9), .no⟩,           -- k = (Y_V - Y_U) D
  .st ⟨11, .sc 1 10, none, .no⟩,                      -- d²
  .sel ⟨4, .sc 2 11, some (.sum 4 6), .no⟩,           -- R's h
  .sel ⟨6, .sc 2 11, some (.sc 2 10), .no⟩,           -- 4 d³
  .sel ⟨5, .sc 1 6, some (.sum 5 7), .no⟩,            -- R's w
  .st ⟨6, .sc 2 9, none, .one 2 4⟩,                   -- R
  .st ⟨4, .sc 2 9, some (.diff 4 6), .one 1 5⟩,
  .sel ⟨5, .sc 2 8, some (.diff 21 19), .no⟩,         -- 2 L (x₃ - x₂)
  .pick,
  .sel ⟨7, .sc 2 8, some (.diff 17 23), .no⟩,         -- 2 L (x₁ - x₀)
  .sel ⟨8, .diff 17 23, some (.sc 1 5), .no⟩,         -- W₁ = 2 L (x₁ - x₀) (x₃ - x₂)
  .st ⟨9, .sc 1 8, none, .no⟩,                        -- W₁²
  .sel ⟨5, .diff 18 24, some (.sc 1 5), .no⟩,         -- A's slope
  .sel ⟨10, .sc 1 8, some (.sc 1 9), .no⟩,            -- W₁³
  .sel ⟨23, .sc 1 9, some (.sum 23 17), .no⟩,         -- A's h
  .sel ⟨24, .sc 1 10, some (.sum 24 18), .no⟩,        -- A's w
  .st ⟨11, .sc 1 5, none, .one 2 23⟩,                 -- A
  .st ⟨23, .sc 1 5, some (.diff 23 11), .one 1 24⟩,
  .sel ⟨24, .diff 22 20, some (.sc 1 7), .no⟩,        -- B's slope
  .pick,
  .sel ⟨5, .sc 1 9, some (.sum 19 21), .no⟩,          -- B's h
  .sel ⟨7, .sc 1 10, some (.sum 20 22), .no⟩,         -- B's w
  .st ⟨9, .sc 1 24, none, .one 2 5⟩,                  -- B
  .st ⟨24, .sc 1 24, some (.diff 5 9), .one 1 7⟩,
  .sel ⟨5, .diff 11 6, some (.diff 9 6), .no⟩,        -- e = (X_A - X_R) (X_B - X_R)
  .sel ⟨7, .diff 23 4, some (.diff 9 6), .no⟩,        -- k for U = R + A
  .sel ⟨10, .diff 24 4, some (.diff 11 6), .no⟩,      -- k for V = R + B
  .st ⟨25, .sc 1 5, none, .no⟩,                       -- e²
  .sel ⟨26, .sc 2 25, some (.sc 2 5), .no⟩,           -- 4 e³
  .sel ⟨11, .sc 2 25, some (.sum 6 11), .no⟩,         -- U's h
  .pick,
  .sel ⟨23, .sc 1 26, some (.sum 4 23), .no⟩,         -- U's w
  .sel ⟨9, .sc 2 25, some (.sum 6 9), .no⟩,           -- V's h
  .sel ⟨24, .sc 1 26, some (.sum 4 24), .no⟩,         -- V's w
  .sel ⟨8, .sc 1 8, some (.sc 2 5), .no⟩,             -- W₂ = 2 W₁ e
  .st ⟨4, .sc 2 7, none, .one 2 11⟩,                  -- U
  .st ⟨5, .sc 2 7, some (.diff 11 4), .one 1 23⟩,
  .st ⟨6, .sc 2 10, none, .one 2 9⟩,                  -- V
  .st ⟨7, .sc 2 10, some (.diff 9 6), .one 1 24⟩,
  .sel ⟨8, .sc 1 8, some (.diff 6 4), .no⟩,           -- L = W₂ (X_V - X_U)
  .scan,
  .scan,
  .pick]

/-- `U + V` in projective coordinates, in slots 7, 5 and 9. -/
def lastI : List Item := [
  .st ⟨9, .diff 6 4, none, .no⟩,                   -- d² for d = X_V - X_U
  .st ⟨10, .sc 1 4, some (.sc 1 9), .no⟩,          -- a = X_U d²
  .st ⟨11, .sc 1 6, some (.sc 1 9), .no⟩,          -- b = X_V d²
  .st ⟨4, .diff 6 4, some (.sc 1 9), .no⟩,         -- d³
  .st ⟨4, .sc 1 5, some (.sc 1 4), .no⟩,           -- c = Y_U d³
  .st ⟨6, .diff 7 5, none, .two 1 10 1 11⟩,        -- X = k² - a - b for k = Y_V - Y_U
  .st ⟨5, .diff 7 5, some (.diff 10 6), .one 1 4⟩, -- k (a - X) - c
  .st ⟨4, .sc 1 8, none, .no⟩,                     -- L²
  .st ⟨7, .sc 1 6, some (.sc 1 8), .no⟩,           -- X L
  .st ⟨9, .sc 1 8, some (.sc 1 4), .no⟩]           -- L³

/-- `k G` for the scalar in slot 18: `X`, `Y` and `Z` as the sums of slots 22 and 23, 24 and 25, and 19 and 20. The first
`pick` only starts a selection. -/
def mult : Prog isa :=
  .seq digits <| .seq (.block (cnt (ND + 1))) <| .seq pick <| .seq fill <| .seq (items firstI) <| .seq fill <|
  .seq (.loop (.seq (items colI) (.block [.umov .x T0 .v30 0, .addImm .x T0 T0 4])) (.nonzero .x T0)) <|
  .seq (items lastI) (.block (words 7 22 ++ words 5 24 ++ words 9 19))

end VG.Impl.Fe58.AArch64.Comb
