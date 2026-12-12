module

public import VerifiedGarbage.Impl.Ecdsa.AArch64

/-!
# ECDSA on AArch64: the results a comb's last addition cannot give

A signed comb's last addition is exact unless `k ≡ d (mod n)` for its last digit `d`
(`Proof/Weierstrass/HambShort.lean`'s `gamb_last`). For a curve whose table has scalars
`k < n` that make it fail, `e` and `n - e`, with `[e]G = (x, y)`: after the comb, `R` is set
to `(x : y : 1)` where the scalar at `src` is `e` and to `(x : -y : 1)` where it is `n - e`, in
Montgomery's form, by masks (`fix`), without a branch.
-/

@[expose] public section

namespace VG.Impl.Ecdsa.AArch64.Cfg

open VG.AArch64 VG.Impl.Mont.AArch64 VG.Impl.Weierstrass VG.Impl.Weierstrass.AArch64

variable (c : Cfg)

/-- `d` all ones iff the `n` words at `src`'s slot are `v`, else zero: the `or` of their `xor`s
with `v`'s words, in `x5`, and whether that is zero; through `x2`, `x3`, `x4`, `x7` and `x16`. -/
def eqMask (src v : Nat) (d : Reg) : List Instr :=
  [.movz .x .x5 0 0] ++ (List.range c.n).flatMap (fun j =>
    [ld .x2 (c.sl src + 8 * j)] ++ const64 .x4 (wordOf v j) ++
      [.logic .eor .x .x2 .x2 .x4, .logic .orr .x .x5 .x5 .x2]) ++
  [zero7, .subs .x .x16 .x7 .x5, .sbc .x .x3 .x7 .x7, .subImm .x .x4 .x7 1, .logic .eor .x d .x3 .x4]

/-- The results the comb cannot give, for `[e]G = (x, y)`: the masks of `k = e` (`x8`) and
`k = n - e` (`x9`) for the scalar `k` at `src`; `x`, `y`, `-y` and `1` in Montgomery's form to
`DX`, `DY`, `DZ` and `TX`, `y` replaced by `-y` by `x9`'s mask; then `R = (x : ±y : 1)` by the
mask of either. -/
def fix (src e x y : Nat) : List Instr :=
  c.eqMask src e .x8 ++ c.eqMask src (c.C.n - e) .x9 ++
  setConst c.n (c.sl DX) (c.mont x) ++ setConst c.n (c.sl DY) (c.mont y) ++
  setConst c.n (c.sl DZ) (c.mont (c.C.p - y)) ++ setConst c.n (c.sl TX) (c.mont 1) ++
  [.addImm .x .x3 .x9 0] ++ sel c.n (c.sl DY) (c.sl DY) (c.sl DZ) ++
  [.logic .orr .x .x3 .x8 .x9] ++
  sel c.n (c.sl RX) (c.sl RX) (c.sl DX) ++ sel c.n (c.sl RY) (c.sl RY) (c.sl DY) ++
  sel c.n (c.sl RZ) (c.sl RZ) (c.sl TX)

end VG.Impl.Ecdsa.AArch64.Cfg
