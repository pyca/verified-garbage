module

public import VerifiedGarbage.Impl.Weierstrass.AArch64.TComb

/-! # Fixed-base table comb: Hamburg's signed comb, for any `a`

After selecting and conditionally negating the entry, the negation scratch
is available for the Montgomery representation of 3b. The entry is selected
by a loop over the table (`selectL`): the accumulators, all `n` pairs of
words of an entry, start as `(0, R)`, the entry of a zero digit, and the
entry whose index is the magnitude replaces them; for a public scalar, by its
direct load (`selectPublic`).

The comb is Hamburg's signed comb (`combH`): every tooth is a signed bit, so that no entry is the
point at infinity and a table holds half of its comb's values, the other
half their negatives; the scalar is offset by a constant (the caller's) so
that its bits are the teeth. With `s` rounds, each after a doubling (`dblH`),
the tables cover a `1 / s` of the scalar's bits each: `s` times fewer than
the Booth comb of `TComb.lean`'s, for `s - 1` doublings. Its additions are
the caller's: of an entry, affine (`add`, a mixed addition for `a = -3`,
`addPM`, Algorithm 5), and of `A` to itself (`dbl`).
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

/-- The entry at `tb + o` (`x16`) in the accumulators if its index is the magnitude
(`v19`). -/
def selEntryL (K : TCombCfg) (o : Nat) (tb : Reg := .x16) : List Instr :=
  let G := selL K.M.n
  ([.vop (.add .d2 G.idx G.idx .v28), .vop (.cmeq .d2 G.mask G.idx .v19)] : List Instr) ++
    (List.range K.M.n).map (fun i => .ldrq (G.ld.getD i .v20) tb (o + 16 * i)) ++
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

/-- The code of the function `f` as a mixed addition: Algorithm 5 (`rcb3m`, `q`
affine) reading `b` (and `a`, which it does not read) at `f.bAt`. -/
def _root_.VG.Impl.Weierstrass.AArch64.AddFn.codeM (f : AddFn) (M : Mod) (S : RcbSlots) (p q o : Pt) :
    Prog isa :=
  fprogL f.mul M (rcb3m { S with a := f.bAt, b3 := f.bAt } p q o) .v31

/-- `o = p + q` for an affine `q` by Algorithm 5 (`rcb3m`): a call of the function `f`
(`AddFn.codeM`), `x30` kept in lane 0 of `v29` as `addP` keeps it. -/
def _root_.VG.Impl.Weierstrass.AArch64.addPM (M : Mod) (S : RcbSlots) (p q o : Pt) (f : AddFn) : Prog isa :=
  .seq (.block [.vop (.ins .d2 .v29 0 .x30)]) <|
  .seq (.call f.name (f.codeM M S p q o))
    (.block [.umov .x .x30 .v29 0])

/-! ## Hamburg's signed comb -/

/-- `x2 = Σ_{j<k} b_j 2^j` for the bytes `b_j` (0 or 1) at `x16 + d + j s`,
by Horner's rule from the top, through `x4`. -/
def hornerStride (s : Nat) : Nat → Nat → List Instr
  | _, 0 => [.movz .x .x2 0 0]
  | d, k + 1 => hornerStride s (d + s) k ++ [.add .x .x2 .x2 .x2, .ldrb .x4 .x16 d, .add .x .x2 .x2 .x4]

/-- `hdigit` once `x16` points at the comb's bits: the teeth at `bits + i + j s` past it. -/
def hdigitAt (K : TCombCfg) (s i : Nat) : List Instr :=
  hornerStride s (K.bits + i) (K.w - 1) ++
  [.ldrb .x3 .x16 (K.bits + i + (K.w - 1) * s), .subImm .x .x3 .x3 1, .lsr .x .x3 .x3 (65 - K.w),
    .logic .eor .x .x2 .x2 .x3, .addImm .x .x2 .x2 1]

/-- The entry, from 1, of comb `x19` in round `i`, into `x2`: its teeth are
the bits `w s x19 + i + j s` (`j < w`) of the table at `bits`, the low
`w - 1` of them `l` (`x16 = x0 + w s x19`, `hornerStride`), and the entry is
`l + 1` if the top tooth is set, else `H - l` (`l` complemented in `w - 1`
bits, by the mask of the top tooth's complement), through `x3`, `x4` and
`x16`. -/
def hdigit (K : TCombCfg) (s i : Nat) : List Instr :=
  winIndex (K.w * s) ++ K.hdigitAt s i

/-- `hsignMask` once `x16` points at the comb's bits. -/
def hsignAt (K : TCombCfg) (s i : Nat) : List Instr :=
  [.ldrb .x3 .x16 (K.bits + i + (K.w - 1) * s), .subImm .x .x3 .x3 1]

/-- `x3` all ones if the top tooth of comb `x19` in round `i` is clear (the
entry is negated), through `x16`. -/
def hsignMask (K : TCombCfg) (s i : Nat) : List Instr :=
  winIndex (K.w * s) ++ K.hsignAt s i

/-- `[y] = -[y]` (through `[neg]`, with zero at `zero`) if `sign` leaves `x3` all ones, not if zero. -/
def negYBy (K : TCombCfg) (sign : List Instr) : List Instr :=
  Mont.AArch64.sub K.M K.neg K.zero K.E.y ++ sign ++ sel K.M.n K.E.y K.E.y K.neg

/-- `[y] = -[y]` (through `[neg]`, with zero at `zero`) if the top tooth of
comb `x19` in round `i` is clear. -/
def hnegY (K : TCombCfg) (s i : Nat) : List Instr :=
  K.negYBy (K.hsignMask s i)

/-- Comb `x19 - 1` of round `i` (with `x19` counting down): its entry,
selected by `sel` (`selectL`, or for a public scalar the direct `selectPublic`),
negated if its top tooth is clear, added to `A` by `add` (whose `Z` is one,
so that `add` may be a mixed addition). -/
def stepH (K : TCombCfg) (sel : Prog isa) (s i : Nat) (add : Prog isa) : Prog isa :=
  .seq (.block (decCounter :: K.hdigit s i)) <| .seq sel <|
    .seq (.block (K.hnegY s i)) add

/-- `A = 2 A`, by `dbl`, the addition of `A` to itself (copied to `E`). -/
def dblH (K : TCombCfg) (dbl : Prog isa) : Prog isa :=
  .seq (.block (copyPt K.M.n K.E K.A)) dbl

/-- The rounds `i - 1` down to `0`, each after a doubling: the `J / s` combs
of the round from the last down (`stepH`). -/
def roundsH (K : TCombCfg) (sel : Prog isa) (s : Nat) (add dbl : Prog isa) : Nat → Prog isa
  | 0 => .block []
  | i + 1 => .seq (K.dblH dbl) <| .seq (.block [.movz .x .x19 (BitVec.ofNat 16 (K.J / s)) 0]) <|
      .seq (.loop (K.stepH sel s i add) (.nonzero .x .x19)) (roundsH K sel s add dbl i)

/-- Hamburg's signed comb: `[k]G` into `A`, from the bits of `B = k + c₀` at
`bits` (`c₀ = (2^N - 1 - n) / 2` for `N = w J` bits, the caller's), by
`J / s` combs of `w` teeth `s` bits apart in `s` rounds: in round `i`, comb
`c`'s teeth are bits `w s c + i + j s`, each a signed bit `±1`, the top
tooth the sign, and the table of comb `c` holds the `H` points of the top
tooth set. `A` is the entry of the last comb of round `s - 1`, then the
others are added by `add` (`A = A + E`, `E` an entry, affine), from the last
down (`stepH`), and each later round adds its combs' entries to `A` doubled
by `dbl` (`A = A + E` for `E = A`, `roundsH`). -/
def combH (K : TCombCfg) (sel : Prog isa) (s : Nat) (add dbl : Prog isa) : Prog isa :=
  .seq (.block (.movz .x .x19 (BitVec.ofNat 16 (K.J / s - 1)) 0 :: K.hdigit s (s - 1))) <|
  .seq sel <|
  .seq (.block (K.hnegY s (s - 1) ++ copyPt K.M.n K.A K.E)) <|
  .seq (.loop (K.stepH sel s (s - 1) add) (.nonzero .x .x19)) (K.roundsH sel s add dbl (s - 1))

end VG.Impl.Weierstrass.AArch64.TCombCfg
