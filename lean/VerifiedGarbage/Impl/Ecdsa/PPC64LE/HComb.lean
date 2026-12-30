module

public import VerifiedGarbage.Impl.Ecdsa.PPC64LE
public import VerifiedGarbage.Impl.Weierstrass.PPC64LE.TCombH
public import VerifiedGarbage.Impl.Weierstrass.CombForm

/-!
# `[k]G` by Hamburg's signed comb, from a slot, on PPC64LE

The generator of the signature, the public key and the verification of a
curve whose coordinates fit the point functions (`Impl/Weierstrass/PPC64LE/TCombH.lean`),
from `k` in the slot `src`: `B = k + c₀` (`n + 1` words, `c₀ = (2^N - 1 - n) / 2`
for the comb's `N` bits) into `ACC` (and `PT`'s first word), by a chain of
additions with `c₀` (at `DX`), and its bits into the ladder's slots from `DX`
(`64 (n + 1)` bytes, apart from `ACC`), which the comb reads. Where `k` may
not leave room below `2^N` (`red`: the curve's scalars are as long as `N`),
`k mod n` (`k < 2n`) is taken first, into `PT`, by the conditional
subtraction of `n`, from a copy of `k` with a zero top word at `DX`.
-/

@[expose] public section

namespace VG.Impl.Ecdsa.PPC64LE

open VG.PPC64LE VG.Impl.Weierstrass VG.Impl.Weierstrass.PPC64LE VG.Impl.Mont.PPC64LE

namespace Cfg

variable (c : Cfg)

/-- `c₀ = (2^N - 1 - n) / 2`. -/
def hC0 (N : Nat) : Nat := (2 ^ N - 1 - c.C.n) / 2

/-- `k mod n` into `PT`, from `k < 2n` at `src`: `k` and a zero top word to
`DX`, `r4 = &PT`, `r7 = &n`, then the conditional subtraction. -/
def hRed (src : Nat) : List Instr :=
  copy c.n (c.sl DX) (c.sl src) ++ [.li .r11 0, .store .d .r11 .r3 (c.sl DX + 8 * c.n),
    .addi .r4 .r3 (c.sl PT), setMo c.MN'] ++ csub c.MN' (c.sl DX)

/-- `c₀ = (2^N - 1 - n) / 2 + r n`: with `r = 0`, `hC0`. -/
def hC0R (N r : Nat) : Nat := (2 ^ N - 1 - c.C.n) / 2 + r * c.C.n

/-- `B = k + c₀` into `ACC` (`n + 1` words), from `k` at `src` (`k mod n`
first, for `red`), and its bits to `DX`. -/
def hPrepC (c0 : Nat) (red : Bool) (src : Nat) : Prog isa :=
  .seq (.block ((if red then c.hRed src else []) ++
    setConst (c.n + 1) (c.sl DX) c0 ++
    chain false .r3 (c.sl (if red then PT else src)) .r3 (c.sl DX) (c.sl ACC) c.n ++
    [.load .d .r11 .r3 (c.sl DX + 8 * c.n), .addze .r11 .r11, .store .d .r11 .r3 (c.sl ACC + 8 * c.n)]))
  (bits (c.sl ACC) (c.sl DX) (8 * (c.n + 1)))

/-- `hPrepC` for `c₀ = hC0 N`. -/
def hPrep (N : Nat) (red : Bool) (src : Nat) : Prog isa := c.hPrepC (c.hC0 N) red src

/-- The formulas of the comb's additions, by the curve's `a`. -/
def hForm : CombForm := CombForm.ofA c.C.p c.C.a

/-- `R = [k]G` by the comb `K` of `s` rounds and `N = w s J` bits, from `k`
at `src`, by the curve's form (with `b`, for `a = -3`). -/
def hGen (K : TCombCfg) (s : Nat) (red : Bool) (src : Nat) : Prog isa :=
  .seq (c.hPrep (K.w * s * K.J) red src) (K.combH (c.sl DX) s c.hForm (c.mont c.C.b))

/-- `R = [k]G` by the comb `K` of `s` rounds and `N = w s J` bits, its
combs in ascending order into one Jacobian accumulator (`TCombCfg.combB`),
from `k` at `src`. -/
def hGenA (K : TCombCfg) (s : Nat) (red : Bool) (src : Nat) : Prog isa :=
  .seq (c.hPrep (K.w * s * K.J) red src) (K.combB (c.sl DX) s c.hForm (c.mont c.C.b))

end Cfg

end VG.Impl.Ecdsa.PPC64LE
