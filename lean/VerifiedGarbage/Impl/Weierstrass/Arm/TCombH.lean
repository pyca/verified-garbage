module

public import VerifiedGarbage.Impl.Weierstrass.Arm.TComb

/-!
# `[k]G` by Hamburg's signed comb, on 32-bit ARM

The comb of `Impl/Weierstrass/Arm/TComb.lean` (its selection, negation and
addition by a call of `vg_<curve>_point_add`), over the signs of the bits of
`B = k + c₀` (`Proof/Weierstrass/Hamburg.lean`), the caller's, at `hb` from
`r12`: `J` combs of `w` teeth `s` bits apart, in `s` rounds. In round `i`,
comb `c`'s teeth are the bits `w s c + i + j s` (`j < w`), each a sign `±1`;
the top tooth is the digit's sign, and the other `w - 1` (complemented for a
clear top tooth) index the comb's row of `H = 2^(w-1)` entries, which hold
the points of the top tooth set. `R` is the entry of the last comb of round
`s - 1`, then the others are added, from the last down (`stepH`), and each
later round adds its combs' entries to `R` doubled (`dblH`, `R + R` by the
same addition). One counter, `r11 = c + 2²² i`, holds both the comb and the
round, so that the code of an entry is in the program once.

The only branches are on counters, and every address is `r12` plus a
constant and a public counter, or the table's address plus one: only the
pointers may affect timing.
-/

@[expose] public section

namespace VG.Impl.Weierstrass.Arm

open VG.Arm VG.Impl.Weierstrass VG.Impl.Mont.Arm
open Point

namespace TCombCfg

variable (K : TCombCfg)

/-- The counter `r11` of comb `c` of round `i`: `c + 2²² i`. The table's
row of comb `r11` is at `16 n H r11`, which is `16 n H c` modulo `2³²` (the
selection's, `TComb.lean`). -/
def hctr (c i : Nat) : Nat := c + 4194304 * i

/-- `r4 = r12 + w s c + i`, for `r11 = c + 2²² i` and `c < 256`, through `r10`:
comb `c`'s teeth in round `i` are at `hb + j s` from it. -/
def hwin (s : Nat) : List Instr :=
  [.mov .r4 (.imm (BitVec.ofNat 32 (K.w * s))), .dp .and .r10 .r11 (.imm 255), .mul .r4 .r4 .r10,
    .dp .add .r4 wb (.reg .r4), .dp .add .r4 .r4 (.shifted .r11 .lsr 22)]

/-- `r9 = Σ_{j<k} 2^j [r4 + d + j s]`, through `r5`. -/
def hhorner (s : Nat) : Nat → Nat → List Instr
  | _, 0 => [.mov .r9 (.imm 0)]
  | d, k + 1 => hhorner s (d + s) k ++ [.dp .add .r9 .r9 (.reg .r9), .ldrb .r5 .r4 d, .dp .add .r9 .r9 (.reg .r5)]

/-- The entry, from 1, of comb `c` in round `i` (`r11 = c + 2²² i`), into
`r9`: the low `w - 1` teeth `l`, then `l + 1` if the top tooth is set, else
`H - l` (`l` complemented in `w - 1` bits, by the mask of the top tooth's
complement in `r10`), through `r4`, `r5` and `r10`. -/
def hdigit (hb s : Nat) : List Instr :=
  K.hwin s ++ hhorner s hb (K.w - 1) ++
  [.ldrb .r10 .r4 (hb + (K.w - 1) * s), .dp .sub .r10 .r10 (.imm 1),
    .mov .r10 (.shifted .r10 .lsr (33 - K.w)), .dp .eor .r9 .r9 (.reg .r10), .dp .add .r9 .r9 (.imm 1)]

/-- `r10` all ones if the top tooth of comb `c` in round `i` (`r11 = c + 2²² i`)
is clear (the entry is negated), through `r4`. -/
def hsignMask (hb s : Nat) : List Instr :=
  K.hwin s ++ [.ldrb .r4 .r4 (hb + (K.w - 1) * s), .dp .sub .r10 .r4 (.imm 1)]

/-- The signed entry of comb `c` in round `i` (`r11 = c + 2²² i`) into `Q`:
its row's entry selected, and `y = -y` for a clear top tooth. -/
def hentry (hb s : Nat) : Prog isa :=
  .seq (.block (K.hdigit hb s)) <| .seq K.select <|
  .seq (Mont.subCall K.F K.neg K.zero K.Q.y K.u) <|
  .seq (.block (K.hsignMask hb s)) (.block (sel (2 * K.L.M.n) K.Q.y K.Q.y K.neg))

/-- `Z` for the first entry, comb `J - 1` of round `s - 1`: whether `r11` is its
counter, through `r4`. -/
def hfirst (s : Nat) : List Instr :=
  [.mov .r4 (.imm (BitVec.ofNat 32 (4194304 * (s - 1)))), .dp .add .r4 .r4 (.imm (BitVec.ofNat 32 (K.J - 1))),
    .cmp .r11 (.reg .r4)]

/-- `Z` for the round's last comb: whether `c = 0` in `r11 = c + 2²² i`,
through `r4`. -/
def hlast : List Instr := [.dp .and .r4 .r11 (.imm 255), .cmp .r4 (.imm 0)]

/-- The next comb `c` of round `i`, from `r11 = c + 1 + 2²² i`: `r11 -= 1`, its
signed entry to `R` if it is the first, else added to `R`, and `Z` for `c = 0`. -/
def stepH (hb s : Nat) : Prog isa :=
  .seq (.block [decCounter]) <| .seq (K.hentry hb s) <| .seq (.block (K.hfirst s)) <|
  .seq (.ite .eq (.block (copyPt K.L.M.n K.L.R K.Q)) K.add) (.block hlast)

/-- `R = 2 R`: `Q = R`, then `R = R + Q`. -/
def dblH : Prog isa := .seq (.block (copyPt K.L.M.n K.Q K.L.R)) K.add

/-- Round `i`, from `r11 = J + 2²² i`: its combs from the last down (`stepH`),
then, but for round `0`, `R = 2 R` and `r11 = J + 2²² (i - 1)`, with `Z` for
round `0`. -/
def roundH (hb s : Nat) : Prog isa :=
  .seq (.loop (K.stepH hb s) .ne) <| .seq (.block [testCounter]) <|
  .ite .eq (.block []) <| .seq K.dblH <|
  .block [.dp .sub .r11 .r11 (.imm (BitVec.ofNat 32 4194304)), .dp .add .r11 .r11 (.imm (BitVec.ofNat 32 K.J)),
    testCounter]

/-- Hamburg's signed comb: `a` and `3b` to the point functions' slots, then the
rounds `s - 1` down to `0` (`roundH`), from `r11 = J + 2²² (s - 1)`: `R` the
entry of comb `J - 1` of round `s - 1`, then the others added. The code of an
entry is in the program once. -/
def combH (hb s : Nat) : Prog isa :=
  .seq (.block (ladderSetup K.L ++ [.mov .r11 (.imm (BitVec.ofNat 32 (4194304 * (s - 1)))),
    .dp .add .r11 .r11 (.imm (BitVec.ofNat 32 K.J))])) (.loop (K.roundH hb s) .ne)

end TCombCfg

end VG.Impl.Weierstrass.Arm
