module

public import VerifiedGarbage.Impl.Ecdsa.PPC64LE.MulG
public import VerifiedGarbage.Impl.Weierstrass.PPC64LE.TCombS
public import VerifiedGarbage.Impl.Ecdsa.PPC64LE.HCombW

/-!
# `vg_<curve>_mul_g` by the comb of one accumulator and a narrower top comb, on PPC64LE

`[k]G` by `TCombCfg.combS` (`Impl/Weierstrass/PPC64LE/TCombS.lean`): `k mod n`
first (`k < 2n`), so that `B = k mod n + c₀` has the comb's `N = 2 (w J + w')`
bits, the bit length of `n`; then the comb, called as `vg_<curve>_mul_g`.
`Cfg.hGenSWG` calls `TCombCfg.combSI` (one XYZZ accumulator, the formulas
inlined) with `k mod n` and the bits of `B` in the call, from `k` in `DX`,
where each caller copies it (`Cfg.hGenSWGFrom`).
-/

-- separate module: only the generators of the curves on this comb use it.

@[expose] public section

namespace VG.Impl.Ecdsa.PPC64LE

open VG.PPC64LE VG.Impl.Weierstrass VG.Impl.Weierstrass.PPC64LE VG.Impl.Mont.PPC64LE

namespace Cfg

variable (c : Cfg)

/-- `R = [k]G` by `combS` of `J` combs of `w` teeth and a top comb of `w'`,
from `k < 2n` at `src`, the comb called (`gCall`). -/
def hGenSG (K : TCombCfg) (w' src : Nat) : Prog isa :=
  .seq (c.hPrep (2 * (K.w * K.J + w')) true src) (c.gCall (K.combS (c.sl DX) w' c.hForm (c.mont c.C.b)))

/-- `hGenSG` by `combSL`, the rounds one loop over `r30`, which the call
keeps (`gCallR`). -/
def hGenSGL (K : TCombCfg) (w' src : Nat) : Prog isa :=
  .seq (c.hPrep (2 * (K.w * K.J + w')) true src) (c.gCallR (K.combSL (c.sl DX) w' c.hForm (c.mont c.C.b)))

/-- `k mod n` into `PT`, from `k < 2n` in `DX` (`n` words): `hRed` after its
copy, which the caller makes, before the call. -/
def hRedT : List Instr :=
  [.li .r11 0, .store .d .r11 .r3 (c.sl DX + 8 * c.n), .addi .r4 .r3 (c.sl PT), setMo c.MN'] ++
    csub c.MN' (c.sl DX)

/-- `B = k mod n + c₀` into `ACC` (`n + 1` words), from `k < 2n` in `DX`
(`hRedT`, into `PT`), and its bits to `hbW`. -/
def hPrepWR (N : Nat) : Prog isa := .seq (.block c.hRedT) (c.hPrepW N PT)

/-- `R = [k]G` by `combSI` (the formulas inlined, the accumulator in `accW`,
its `ZZZ` in `R`'s `z`) of `J` combs of `w` teeth and a top comb of `w'`,
from `k < 2n` in `DX`, the bits of `B` and the comb called (`gCall`). -/
def hGenSWG (KC : TCombCfg) (w' : Nat) : Prog isa :=
  c.gCall (.seq (c.hPrepWR (2 * (KC.w * KC.J + w'))) (KC.combSI c.hbW w' c.accW KC.L.R.z))

/-- `hGenSWG` from `k < 2n` at `src`: `k` to `DX`, then the call. -/
def hGenSWGFrom (KC : TCombCfg) (w' src : Nat) : Prog isa :=
  .seq (.block (copy c.n (c.sl DX) (c.sl src))) (c.hGenSWG KC w')

end Cfg

end VG.Impl.Ecdsa.PPC64LE
