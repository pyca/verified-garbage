module

public import VerifiedGarbage.Impl.Weierstrass.AArch64.TComb

/-! # Fixed-base table comb: Hamburg's signed comb, its entries

The entry is selected by a loop over the table (`selectL`): the accumulators, all `n` pairs of words
of an entry, start as `(0, R)`, the entry of a zero digit, and the entry whose index is the
magnitude replaces them.

The digits and signs are those of Hamburg's signed comb (`TCombLoop.lean`): every tooth is a signed
bit, so that no entry is the point at infinity and a table holds half of its comb's values, the
other half their negatives; the scalar is offset by a constant (the caller's) so that its bits are
the teeth.
-/

@[expose] public section

namespace VG.Impl.Weierstrass.AArch64.TCombCfg

open VG VG.AArch64 VG.Impl.Mont VG.Impl.Mont.AArch64 VG.Impl.Weierstrass

/-- The vector registers of `selectL` for `c ≤ 8` pairs of words. -/
def selL (c : Nat) : SelGroup :=
  ⟨[.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7].take c,
    [.v20, .v21, .v22, .v23, .v24, .v25, .v26, .v27].take c, .v17, .v16⟩

/-- Accumulator `i` set to pair `i` of the words of `v`, through `x6`. -/
def selInit (v c i : Nat) : List Instr :=
  if wordOf v (2 * i) = 0 ∧ wordOf v (2 * i + 1) = 0 then [.vop (.movi0 ((selL c).acc.getD i .v0))]
  else const64 .x6 (wordOf v (2 * i)) ++ ([.vop (.ins .d2 ((selL c).acc.getD i .v0) 0 .x6)] : List Instr) ++
    const64 .x6 (wordOf v (2 * i + 1)) ++ ([.vop (.ins .d2 ((selL c).acc.getD i .v0) 1 .x6)] : List Instr)

/-- What the loop of `selectL` starts from: the index at zero, the
accumulators, and `x17` the pairs of entries to go through. -/
def selHeadL (K : TCombCfg) : List Instr :=
  .vop (.movi0 (selL K.M.n).idx) :: (List.range K.M.n).flatMap (selInit (K.one <<< (64 * K.M.n)) K.M.n) ++
    ([.movz .x .x17 (BitVec.ofNat 16 (K.H / 2)) 0] : List Instr)

/-- The entry at `x16 + o` in the accumulators if its index is the magnitude
(`v19`). -/
def selEntryL (K : TCombCfg) (o : Nat) : List Instr :=
  let G := selL K.M.n
  ([.vop (.add .d2 G.idx G.idx .v28), .vop (.cmeq .d2 G.mask G.idx .v19)] : List Instr) ++
    (List.range K.M.n).map (fun i => .ldrq (G.ld.getD i .v20) .x16 (o + 16 * i)) ++
    (List.range K.M.n).map (fun i => .vop (.bsel .bit (G.acc.getD i .v0) (G.ld.getD i .v20) G.mask))

/-- Two entries, and `x16` at the next. -/
def selBodyL (K : TCombCfg) : List Instr :=
  K.selEntryL 0 ++ (K.selEntryL (16 * K.M.n) ++
    ([.addImm .x .x16 .x16 (32 * K.M.n), .subImm .x .x17 .x17 1] : List Instr))

/-- `select` by a loop over the table's entries, for `E.y = E.x + 8 n` and
`n ≤ 8`. -/
def selectL (K : TCombCfg) : Prog isa :=
  .seq (.block (K.selSetup ++ selBcast ++ K.selHeadL)) <|
  .seq (.loop (.block K.selBodyL) (.nonzero .x .x17)) <|
  .block ((List.range K.M.n).map (fun i => .strq ((selL K.M.n).acc.getD i .v0) .x0 (K.E.x + 16 * i)) ++ K.selZ)

/-! ## Hamburg's signed comb -/

/-- `x2 = Σ_{j<k} b_j 2^j` for the bytes `b_j` (0 or 1) at `x16 + d + j s`,
by Horner's rule from the top, through `x4`. -/
def hornerStride (s : Nat) : Nat → Nat → List Instr
  | _, 0 => [.movz .x .x2 0 0]
  | d, k + 1 => hornerStride s (d + s) k ++ [.add .x .x2 .x2 .x2, .ldrb .x4 .x16 d, .add .x .x2 .x2 .x4]

/-- A comb's entry, from 1, into `x2`: its teeth are the bytes `bits + i + j s` (`j < w`) past
`x16`, the low `w - 1` of them `l` (`hornerStride`), and the entry is `l + 1` if the top tooth is
set, else `H - l` (`l` complemented in `w - 1` bits, by the mask of the top tooth's complement),
through `x3` and `x4`. -/
def hdigitAt (K : TCombCfg) (s i : Nat) : List Instr :=
  hornerStride s (K.bits + i) (K.w - 1) ++
  [.ldrb .x3 .x16 (K.bits + i + (K.w - 1) * s), .subImm .x .x3 .x3 1, .lsr .x .x3 .x3 (65 - K.w),
    .logic .eor .x .x2 .x2 .x3, .addImm .x .x2 .x2 1]

/-- `x3` all ones if the top tooth of `hdigitAt`'s comb is clear (the entry is negated). -/
def hsignAt (K : TCombCfg) (s i : Nat) : List Instr :=
  [.ldrb .x3 .x16 (K.bits + i + (K.w - 1) * s), .subImm .x .x3 .x3 1]

/-- `[y] = -[y]` (through `[neg]`, with zero at `zero`) if `sign` leaves `x3` all ones, not if zero. -/
def negYBy (K : TCombCfg) (sign : List Instr) : List Instr :=
  Mont.AArch64.sub K.M K.neg K.zero K.E.y ++ sign ++ sel K.M.n K.E.y K.E.y K.neg

end VG.Impl.Weierstrass.AArch64.TCombCfg
