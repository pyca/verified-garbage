module

public import VerifiedGarbage.Impl.Ecdsa.PPC64LE.MulGS
public import VerifiedGarbage.Impl.Ecdsa.PPC64LE.HCombZ

/-!
# `vg_<curve>_mul_g` by the comb of one accumulator, for a curve whose last addition can fail

`Cfg.hGenSFG`: `k mod n` (`hRedT`, from `k < 2n` in `DX`), kept at `stashAt`;
the comb's scalar `k'`, `k mod n` but `1` where `k mod n` is `e` or `n - e`
(`hSubst`), the scalars its last addition cannot give; the bits of
`B = k' + c₀` in `DX`, free once `hRedT` has read it (`hPrep`), and the comb (`combS`); then `k mod n` back in `PT`
and `R = (x : ±y : 1)` for `k mod n = e` and `n - e`, `[e]G = (x, y)`
(`hfixZ`). All in `vg_<curve>_mul_g`, which the caller enters with `k` in
`DX` (`hGenSFGFrom`).
-/

-- separate module: only P-224's generator uses it, and it brings `HCombZ`'s fix-ups, which the
-- other curves on this comb do not need.

@[expose] public section

namespace VG.Impl.Ecdsa.PPC64LE

open VG.PPC64LE VG.Impl.Weierstrass VG.Impl.Weierstrass.PPC64LE VG.Impl.Mont.PPC64LE

namespace Cfg

variable (c : Cfg)

/-- Where `k mod n` waits out the comb: after the saves at `gAt`, in the
first table of bits, which no comb reads or writes. -/
def stashAt : Nat := c.gAt + 16

/-- `PT = 1` where it is `v` (the mask of `[PT] ≠ v`, then the selection of
`TX`, which holds `1`). -/
def subst1 (v : Nat) : List Instr :=
  c.neMask PT v ++ [mov .r10 .r5] ++ sel c.n (c.sl PT) (c.sl TX) (c.sl PT)

/-- `k mod n` (in `PT`) to `stashAt`, then `PT = 1` where it is `e` or `n - e`. -/
def hSubst (e : Nat) : List Instr :=
  copy c.n c.stashAt (c.sl PT) ++ setConst c.n (c.sl TX) 1 ++ c.subst1 e ++ c.subst1 (c.C.n - e)

/-- `R = [k]G` by `combS` of `J` combs of `w` teeth and a top comb of `w'`,
from `k < 2n` in `DX`, for a curve whose last addition fails only for
`k mod n` one of `f.1` and `n - f.1`, `[f.1]G = (f.2.1, f.2.2)`; all called
(`gCall`). -/
def hGenSFG (K : TCombCfg) (w' : Nat) (f : Nat × Nat × Nat) : Prog isa :=
  c.gCall (.seq (.block (c.hRedT ++ c.hSubst f.1)) <| .seq (c.hPrep (2 * (K.w * K.J + w')) false PT) <|
    .seq (K.combS (c.sl DX) w' c.hForm (c.mont c.C.b))
      (.block (copy c.n (c.sl PT) c.stashAt ++ c.hfixZ PT f ++
        c.hfixZ PT (c.C.n - f.1, f.2.1, c.C.p - f.2.2))))

/-- `hGenSFG` from `k < 2n` at `src`: `k` to `DX`, then the call. -/
def hGenSFGFrom (K : TCombCfg) (w' : Nat) (f : Nat × Nat × Nat) (src : Nat) : Prog isa :=
  .seq (.block (copy c.n (c.sl DX) (c.sl src))) (c.hGenSFG K w' f)

end Cfg

end VG.Impl.Ecdsa.PPC64LE
