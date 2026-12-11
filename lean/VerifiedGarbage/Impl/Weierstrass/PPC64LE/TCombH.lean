module

public import VerifiedGarbage.Impl.Weierstrass.PPC64LE.TComb

/-!
# `[k]G` by Hamburg's signed comb, on PPC64LE

The comb of `Impl/Weierstrass/PPC64LE/TComb.lean` (its selection, negation and
addition by a call of `vg_<curve>_point_add`), over the signs of the bits of
`B = k + c₀` (`Proof/Weierstrass/Hamburg.lean`), the caller's, at `hb` from
`r3`: `J` combs of `w` teeth `s` bits apart, in `s` rounds. In round `i`,
comb `c`'s teeth are the bits `w s c + i + j s` (`j < w`), each a sign `±1`;
the top tooth is the digit's sign, and the other `w - 1` (complemented for a
clear top tooth) index the comb's row of `H = 2^(w-1)` entries, which hold
the points of the top tooth set. `R` is the entry of the last comb of round
`s - 1`, then the others are added, from the last down (`stepH`), and each
later round adds its combs' entries to `R` doubled (`dblH`, `R + R` by the
same addition).

The only branches are on counters, and every address is `r3` plus a constant
and a public counter, or the table's address plus one: only the pointers may
affect timing.
-/

@[expose] public section

namespace VG.Impl.Weierstrass.PPC64LE

open VG.PPC64LE VG.Impl.Weierstrass VG.Impl.Mont.PPC64LE
open Point

namespace TCombCfg

variable (K : TCombCfg)

/-- `r4 = r3 + w s r31`: comb `r31`'s teeth are at `hb + i + j s` from it. -/
def hwin (s : Nat) : List Instr := [.li .r4 (K.w * s), .mul .r4 .r4 .r31, .add .r4 wb .r4]

/-- `r9 = Σ_{j<k} 2^j [r4 + d + j s]`, through `r5`. -/
def hhorner (s : Nat) : Nat → Nat → List Instr
  | _, 0 => [.li .r9 0]
  | d, k + 1 => hhorner s (d + s) k ++ [.add .r9 .r9 .r9, .lbz .r5 .r4 d, .add .r9 .r9 .r5]

/-- The entry, from 1, of comb `r31` in round `i`, into `r9`: the low `w - 1`
teeth `l`, then `l + 1` if the top tooth is set, else `H - l` (`l`
complemented in `w - 1` bits, by the mask of the top tooth's complement in
`r10`), through `r4`, `r5` and `r10`. -/
def hdigit (hb s i : Nat) : List Instr :=
  K.hwin s ++ hhorner s (hb + i) (K.w - 1) ++
  [.lbz .r10 .r4 (hb + i + (K.w - 1) * s), .subi .r10 .r10 1, .lsr .d .r10 .r10 (65 - K.w),
    .logic .xor .r9 .r9 .r10, .addi .r9 .r9 1]

/-- `r10` all ones if the top tooth of comb `r31` in round `i` is clear (the
entry is negated), through `r4`. -/
def hsignMask (hb s i : Nat) : List Instr :=
  K.hwin s ++ [.lbz .r4 .r4 (hb + i + (K.w - 1) * s), .subi .r10 .r4 1]

/-- Comb `r31`'s signed entry of round `i` into `Q`: its row's entry
selected, and `y = -y` for a clear top tooth. -/
def hentry (hb s i : Nat) : Prog isa :=
  .seq (.block (K.hdigit hb s i)) <| .seq K.select <|
  .seq (subCall K.F K.neg K.zero K.Q.y) <|
  .seq (.block (K.hsignMask hb s i)) (.block (sel K.L.M.n K.Q.y K.Q.y K.neg))

/-- Comb `r31 - 1` of round `i`: `r31 -= 1`, its signed entry added to `R`. -/
def stepH (hb s i : Nat) : Prog isa := .seq (.block [decCounter]) (.seq (K.hentry hb s i) K.add)

/-- `R = 2 R`: `Q = R`, then `R = R + Q`. -/
def dblH : Prog isa := .seq (.block (copyPt K.L.M.n K.Q K.L.R)) K.add

/-- The rounds `i - 1` down to `0`, each after a doubling: the `J` combs of
the round from the last down (`stepH`). -/
def roundsH (hb s : Nat) : Nat → Prog isa
  | 0 => .block []
  | i + 1 => .seq K.dblH <| .seq (.block [.li .r31 K.J]) <|
      .seq (.loop (K.stepH hb s i) more) (roundsH hb s i)

/-- Hamburg's signed comb: `a` and `3b` to the point functions' slots, `R`
the entry of comb `J - 1` of round `s - 1`, then the other combs of that
round, and the rounds below it. -/
def combH (hb s : Nat) : Prog isa :=
  .seq (.block (ladderSetup K.L ++ [.li .r31 (K.J - 1)])) <|
  .seq (K.hentry hb s (s - 1)) <|
  .seq (.block (copyPt K.L.M.n K.L.R K.Q)) <|
  .seq (.loop (K.stepH hb s (s - 1)) more) (K.roundsH hb s (s - 1))

end TCombCfg

end VG.Impl.Weierstrass.PPC64LE
