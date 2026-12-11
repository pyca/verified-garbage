module

public import VerifiedGarbage.Impl.Ecdsa.X86_64

/-!
# Hamburg's signed comb on x86-64: the complete end of a comb of two rounds

A signed comb of two rounds whose additions are incomplete (Booth's comb's) takes, in each round, the entries of every
comb but the last, from the lowest (`Impl/Fe48/X86_64/P521HComb.lean`): their sums are below `n`. The last comb's
entries, the doubling of round 1's sum and the sum of the two rounds are left to complete additions, for `a = -3`, in
Montgomery's form (`Cfg.hTail`):

* the bits of `B = k + c₀` (its `n` words at `src`) to the table of `k`'s bits, which the selection of the last comb's
  entries reads (`TCombCfg.hdigit`), and `b R mod p` in `EM`;
* round 1's sum, at `A` (`RX`, `RY`, `RZ`), plus the last comb's entry of round 1 (`hm3Add`, mixed), then doubled
  (`hm3Dbl`), as a step and a doubling of the comb of Montgomery's form (`TCombCfg.stepH`, `dblH`);
* plus the last comb's entry of round 0 (`hm3Add`), then plus round 0's sum, from `u`, `u + 8 n` and `u + 16 n`
  (`hm3Dbl`, which adds any two points).

`[k]G` is then at `A`.
-/

@[expose] public section

namespace VG.Impl.Ecdsa.X86_64.Cfg

open VG.X86_64 VG.Impl.Weierstrass.X86_64 VG.Impl.Weierstrass

variable (c : Cfg)

/-- The complete end of a signed comb of two rounds, by the addition `add` (`D = A + E`, `E` an entry) and `dbl`
(`D = A + E` for any two points): from round 1's sum at `A` and round 0's at `u`, and `B = k + c₀` at `src`, `[k]G` at
`A`. The last comb (`rbx` from `nc`) is added to round 1's sum (`stepH`), which is doubled (`dblH`), then to that round
0's (`stepH`), and round 0's sum, into `E`, to it all. -/
def hTailB (d : CombData) (src u : Nat) (add dbl : Prog isa) : Prog isa :=
  let K := c.combCfgG d 2
  .seq (bits src (bitsAt c.n 0) (8 * c.n)) <|
  .seq (.block (setConst c.n (c.sl EM) (c.mont c.C.b) ++ [.mov32 .rbx (.imm (BitVec.ofNat 32 (c.hcombNc d 2)))])) <|
  .seq (K.stepH 2 1 add) <| .seq (K.dblH dbl) <|
  .seq (.block [.mov32 .rbx (.imm (BitVec.ofNat 32 (c.hcombNc d 2)))]) <| .seq (K.stepH 2 0 add) <|
  .seq (.block (copy c.n K.E.x u ++ copy c.n K.E.y (u + 8 * c.n) ++ copy c.n K.E.z (u + 16 * c.n))) <|
  .seq dbl (.block (copyPt c.n K.A K.D))

/-- `hTailB` for `a = -3`, its additions `rcb3m` and `rcb3` inline rather than calls (`hm3Add`, `hm3Dbl`), so that
a function that calls the products modulo `p` runs it with calls nested no deeper than theirs. -/
def hTailI (d : CombData) (src u : Nat) : Prog isa :=
  let K := c.combCfgG d 2
  c.hTailB d src u (fprogB K.M (rcb3m K.S K.A K.E K.D)) (fprogB K.M (rcb3 K.S K.A K.E K.D))

end VG.Impl.Ecdsa.X86_64.Cfg
