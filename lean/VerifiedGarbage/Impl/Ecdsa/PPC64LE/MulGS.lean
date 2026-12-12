module

public import VerifiedGarbage.Impl.Ecdsa.PPC64LE.MulG
public import VerifiedGarbage.Impl.Weierstrass.PPC64LE.TCombS

/-!
# `vg_<curve>_mul_g` by the comb of one accumulator and a narrower top comb, on PPC64LE

`[k]G` by `TCombCfg.combS` (`Impl/Weierstrass/PPC64LE/TCombS.lean`): `k mod n`
first (`k < 2n`), so that `B = k mod n + c₀` has the comb's `N = 2 (w J + w')`
bits, the bit length of `n`; then the comb, called as `vg_<curve>_mul_g`.
-/

-- separate module: only the generators of the curves on this comb use it.

@[expose] public section

namespace VG.Impl.Ecdsa.PPC64LE

open VG.PPC64LE VG.Impl.Weierstrass VG.Impl.Weierstrass.PPC64LE

namespace Cfg

variable (c : Cfg)

/-- `R = [k]G` by `combS` of `J` combs of `w` teeth and a top comb of `w'`,
from `k < 2n` at `src`, the comb called (`gCall`). -/
def hGenSG (K : TCombCfg) (w' src : Nat) : Prog isa :=
  .seq (c.hPrep (2 * (K.w * K.J + w')) true src) (c.gCall (K.combS (c.sl DX) w' c.hForm (c.mont c.C.b)))

/-- `r10` all ones iff the scalar's `n` words at `src` are not `v`: `v` to
`TMP`, the `or` of the `xor`s of their words (`r9`), and its mask
(`TCombCfg.nzOf`); through `r5`, `r6`, `r9` and `r11`. -/
def neMask (src v : Nat) : List Instr :=
  VG.Impl.Mont.PPC64LE.setConst c.n (c.sl TMP) v ++ [.li .r9 0] ++
  (List.range c.n).flatMap (fun i => [.load .d .r5 wb (c.sl src + 8 * i), .load .d .r6 wb (c.sl TMP + 8 * i),
    .logic .xor .r5 .r5 .r6, .logic .or .r9 .r9 .r5]) ++ TCombCfg.nzOf .r9

/-- The results the comb cannot give, for `[k₁]G = (x, y)`: `R = (x R : y R : R)
mod p` for the scalar at `src` one of `k₁` and `n + k₁`, `(x R : -y R : R)` for
`n - k₁` (the masks of its being neither in `r7`, and not the last in `r8`);
`T` the constant point. -/
def hfixP (src k1 x y : Nat) : List Instr :=
  c.neMask src k1 ++ [.logic .or .r7 .r10 .r10] ++
  c.neMask src (c.C.n + k1) ++ [.logic .and .r7 .r7 .r10] ++
  c.neMask src (c.C.n - k1) ++ [.logic .or .r8 .r10 .r10] ++
  VG.Impl.Mont.PPC64LE.setConst c.n (c.sl TY) (c.mont y) ++
  VG.Impl.Mont.PPC64LE.setConst c.n (c.sl TZ) (c.mont (c.C.p - y)) ++
  [.logic .or .r10 .r8 .r8] ++ sel c.n (c.sl TY) (c.sl TZ) (c.sl TY) ++
  VG.Impl.Mont.PPC64LE.setConst c.n (c.sl TX) (c.mont x) ++
  VG.Impl.Mont.PPC64LE.setConst c.n (c.sl TZ) (c.mont 1) ++
  [.logic .and .r10 .r7 .r8] ++ selPt c.n (c.pt RX RY RZ) (c.pt TX TY TZ) (c.pt RX RY RZ)

/-- `hGenSG`, then the results it cannot give (`hfixP`), for `[k₁]G = (x, y)`. -/
def hGenSF (K : TCombCfg) (w' src k1 x y : Nat) : Prog isa :=
  .seq (c.hGenSG K w' src) (.block (c.hfixP src k1 x y))

end Cfg

end VG.Impl.Ecdsa.PPC64LE
