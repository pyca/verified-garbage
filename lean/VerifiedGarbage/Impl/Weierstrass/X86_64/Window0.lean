module

public import VerifiedGarbage.Impl.Weierstrass.X86_64.Window

/-!
# Short Weierstrass curves on x86-64: windows for `a = 0`

The window method for any `a` (`WinCfg.windowA`, `WindowGeneral.lean`) for a curve whose
`a` is zero (secp256k1's): the same recoding, table, selection of entries and
loop, but

* the table's additions and the addition of each entry are the complete
  ones for `a = 0` (`rcb0`, Algorithm 7 of Renes, Costello and Batina), with
  `3 b R mod p` put in the slot of `-y` (`neg`) before each: `D = R + E`,
  the table's with `P` copied to `R`;
* the four doublings of each iteration are the complete doubling for
  `a = 0` (`dbl0`, Algorithm 9), `D = 2 R` copied back to `R`, with
  `3 b R mod p` put in `neg` once before them;
* the products of the doublings and the additions are calls of the
  function `cold`, if any (`coldFB`), so that the code of a product is
  written once.

`window0` computes `[k]P` as `windowA` does, from the table of the bits of
`k + offset J`.
-/

@[expose] public section

namespace VG.Impl.Weierstrass.X86_64

open VG.X86_64 VG.Impl.Mont VG.Impl.Mont.X86_64 VG.Impl.Weierstrass

namespace WinCfg

variable (K : WinCfg)

/-- `D = R + E` by Algorithm 7, `3 b R mod p` in `neg`, its products calls of
`cold`, if any. -/
def add0 (cold : Option String) : Prog isa :=
  coldFB cold K.M (rcb0 { K.S with b3 := K.neg } K.R K.E K.D)

/-- An entry of the table, as `buildStepA`, by `add0`: `D = P + E`, with `P`
copied to `R` (which the table does not use) and `3 b R mod p` (`b3`) put
in `neg` first. -/
def buildStep0 (b3 : Nat) (cold : Option String) : Prog isa :=
  .seq (.block [.alu .sub .rbx (.imm 1)]) <|
  .seq (.block (setConst K.M.n K.neg b3 ++ copyPt K.M.n K.R K.P)) <|
  .seq (add0 K cold) <|
  .seq (.block (copyPt K.M.n K.E K.D)) <| .seq (storeEntry K) (.block [.alu .test .rbx (.reg .rbx)])

/-- The table, as `buildA`, by `buildStep0`. -/
def build0 (b3 : Nat) (cold : Option String) : Prog isa :=
  .seq (.block (copyPt K.M.n (K.tblPt 1) K.P ++ copyPt K.M.n K.E K.P ++ [.mov32 .rbx (.imm 7)]))
    (.loop (buildStep0 K b3 cold) .ne)

/-- `D = 2 R` by Algorithm 9, `3 b R mod p` in `neg`, its products calls of
`cold`, if any. -/
def dbl0D (cold : Option String) : Prog isa :=
  coldFB cold K.M (dbl0 { K.S with b3 := K.neg } K.R K.D)

/-- A doubling of `quad0`'s loop: `R = 2 R` by `dbl` (into `D`, copied back),
then a doubling of the count in the bits of `rbx` above `4096` consumed. -/
def dblStep0 (dbl : Prog isa) : Prog isa :=
  .seq (.seq dbl (.block (copyPt K.M.n K.R K.D))) <|
  .block [.alu .sub .rbx (.imm 4096), .alu .cmp .rbx (.imm 4096)]

/-- `R = 16 R`: `3 b R mod p` (`b3`) in `neg`, then four doublings by `dbl`,
counted in the bits of `rbx` above `4096`. -/
def quad0 (b3 : Nat) (dbl : Prog isa) : Prog isa :=
  .seq (.block (setConst K.M.n K.neg b3)) <|
  .seq (.block [.alu .add .rbx (.imm 16384)]) <|
  .loop (dblStep0 K dbl) .ae

/-- Iteration `j = rbx - 1`, as `stepA`: `R = 16 R + [d_j]P`, the addition
`add0`, with `3 b R mod p` (`b3`) put in `neg` first. -/
def step0 (b3 : Nat) (cold : Option String) : Prog isa :=
  .seq (.block [.alu .sub .rbx (.imm 1)]) <|
  .seq (quad0 K b3 (dbl0D K cold)) <|
  .seq (.block ((tc K).digit ++ select K)) <|
  .seq (.block (tc K).negY) <|
  .seq (.block (setConst K.M.n K.neg b3)) <|
  .seq (.seq (add0 K cold) (.block (copyPt K.M.n K.R K.D))) <|
  .block [.alu .test .rbx (.reg .rbx)]

/-- `[k]P` into `R`, for the table of the bits of `k + offset J` at `K.bits`. -/
def window0 (b3 : Nat) (cold : Option String) : Prog isa :=
  .seq (build0 K b3 cold) (.seq (.block (init K)) (.loop (step0 K b3 cold) .ne))

/-! ## The additions as calls

`window0F` is `window0` with each addition `add0` a call of the function `fn`
and each doubling `dbl0D` a call of the function `dfn` (their products calls
of `cold`), so that their code is written once: the code with its calls
inlined at every depth is `window0`'s with its products inlined. -/

/-- `add0`, a call of `fn`. -/
def add0F (cold : Option String) (fn : String) : Prog isa := .call fn (add0 K cold)

/-- `buildStep0` with `add0F`. -/
def buildStep0F (b3 : Nat) (cold : Option String) (fn : String) : Prog isa :=
  .seq (.block [.alu .sub .rbx (.imm 1)]) <|
  .seq (.block (setConst K.M.n K.neg b3 ++ copyPt K.M.n K.R K.P)) <|
  .seq (add0F K cold fn) <|
  .seq (.block (copyPt K.M.n K.E K.D)) <| .seq (storeEntry K) (.block [.alu .test .rbx (.reg .rbx)])

/-- `build0` with `add0F`. -/
def build0F (b3 : Nat) (cold : Option String) (fn : String) : Prog isa :=
  .seq (.block (copyPt K.M.n (K.tblPt 1) K.P ++ copyPt K.M.n K.E K.P ++ [.mov32 .rbx (.imm 7)]))
    (.loop (buildStep0F K b3 cold fn) .ne)

/-- `step0` with `add0F`, and its doublings calls of `dfn`. -/
def step0F (b3 : Nat) (cold : Option String) (fn dfn : String) : Prog isa :=
  .seq (.block [.alu .sub .rbx (.imm 1)]) <|
  .seq (quad0 K b3 (.call dfn (dbl0D K cold))) <|
  .seq (.block ((tc K).digit ++ select K)) <|
  .seq (.block (tc K).negY) <|
  .seq (.block (setConst K.M.n K.neg b3)) <|
  .seq (.seq (add0F K cold fn) (.block (copyPt K.M.n K.R K.D))) <|
  .block [.alu .test .rbx (.reg .rbx)]

/-- `window0` with `add0F`, and its doublings calls of `dfn`. -/
def window0F (b3 : Nat) (cold : Option String) (fn dfn : String) : Prog isa :=
  .seq (build0F K b3 cold fn) (.seq (.block (init K)) (.loop (step0F K b3 cold fn dfn) .ne))

/-! ## Windows for `a = -3`

`window3` is `window0` for a curve whose `a` is `-3` (P-192's): the additions
are the complete ones for `a = -3` (`rcb3`, Algorithm 4), with `b R mod p` in
`neg`, and each doubling is the same addition of `R` and itself (`R` copied
to `E`, which the doublings do not otherwise use), so that one function
computes both. -/

/-- `D = R + E` by Algorithm 4, `b R mod p` in `neg`, its products calls of
`cold`, if any. -/
def add3 (cold : Option String) : Prog isa :=
  coldFB cold K.M (rcb3 { K.S with b3 := K.neg } K.R K.E K.D)

/-- An entry of the table, as `buildStep0`, by `add3`. -/
def buildStep3 (b : Nat) (cold : Option String) : Prog isa :=
  .seq (.block [.alu .sub .rbx (.imm 1)]) <|
  .seq (.block (setConst K.M.n K.neg b ++ copyPt K.M.n K.R K.P)) <|
  .seq (add3 K cold) <|
  .seq (.block (copyPt K.M.n K.E K.D)) <| .seq (storeEntry K) (.block [.alu .test .rbx (.reg .rbx)])

/-- The table, as `build0`, by `buildStep3`. -/
def build3 (b : Nat) (cold : Option String) : Prog isa :=
  .seq (.block (copyPt K.M.n (K.tblPt 1) K.P ++ copyPt K.M.n K.E K.P ++ [.mov32 .rbx (.imm 7)]))
    (.loop (buildStep3 K b cold) .ne)

/-- `D = 2 R` by `add`: `R` copied to `E`, then `D = R + E`. -/
def dbl3 (add : Prog isa) : Prog isa := .seq (.block (copyPt K.M.n K.E K.R)) add

/-- Iteration `j = rbx - 1`, as `step0`: `R = 16 R + [d_j]P`, the doublings
and the addition by `add3`, with `b R mod p` (`b`) in `neg`. -/
def step3 (b : Nat) (cold : Option String) : Prog isa :=
  .seq (.block [.alu .sub .rbx (.imm 1)]) <|
  .seq (quad0 K b (dbl3 K (add3 K cold))) <|
  .seq (.block ((tc K).digit ++ select K)) <|
  .seq (.block (tc K).negY) <|
  .seq (.block (setConst K.M.n K.neg b)) <|
  .seq (.seq (add3 K cold) (.block (copyPt K.M.n K.R K.D))) <|
  .block [.alu .test .rbx (.reg .rbx)]

/-- `[k]P` into `R`, for the table of the bits of `k + offset J` at `K.bits`. -/
def window3 (b : Nat) (cold : Option String) : Prog isa :=
  .seq (build3 K b cold) (.seq (.block (init K)) (.loop (step3 K b cold) .ne))

/-- `add3`, a call of `fn`. -/
def add3F (cold : Option String) (fn : String) : Prog isa := .call fn (add3 K cold)

/-- `buildStep3` with `add3F`. -/
def buildStep3F (b : Nat) (cold : Option String) (fn : String) : Prog isa :=
  .seq (.block [.alu .sub .rbx (.imm 1)]) <|
  .seq (.block (setConst K.M.n K.neg b ++ copyPt K.M.n K.R K.P)) <|
  .seq (add3F K cold fn) <|
  .seq (.block (copyPt K.M.n K.E K.D)) <| .seq (storeEntry K) (.block [.alu .test .rbx (.reg .rbx)])

/-- `build3` with `add3F`. -/
def build3F (b : Nat) (cold : Option String) (fn : String) : Prog isa :=
  .seq (.block (copyPt K.M.n (K.tblPt 1) K.P ++ copyPt K.M.n K.E K.P ++ [.mov32 .rbx (.imm 7)]))
    (.loop (buildStep3F K b cold fn) .ne)

/-- `step3` with `add3F`, for the doublings too. -/
def step3F (b : Nat) (cold : Option String) (fn : String) : Prog isa :=
  .seq (.block [.alu .sub .rbx (.imm 1)]) <|
  .seq (quad0 K b (dbl3 K (add3F K cold fn))) <|
  .seq (.block ((tc K).digit ++ select K)) <|
  .seq (.block (tc K).negY) <|
  .seq (.block (setConst K.M.n K.neg b)) <|
  .seq (.seq (add3F K cold fn) (.block (copyPt K.M.n K.R K.D))) <|
  .block [.alu .test .rbx (.reg .rbx)]

/-- `window3` with its additions and doublings calls of `fn` (`add3F`). -/
def window3F (b : Nat) (cold : Option String) (fn : String) : Prog isa :=
  .seq (build3F K b cold fn) (.seq (.block (init K)) (.loop (step3F K b cold fn) .ne))

end WinCfg

end VG.Impl.Weierstrass.X86_64
