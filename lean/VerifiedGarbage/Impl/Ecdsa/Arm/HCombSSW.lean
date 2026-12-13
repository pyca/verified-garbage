module

public import VerifiedGarbage.Impl.Ecdsa.Arm.HCombSS
public import VerifiedGarbage.Impl.Ecdsa.Arm.HCombW
public import VerifiedGarbage.Impl.Weierstrass.Arm.TCombSSI

/-! # `[k]G` by the signed comb with a narrower top comb, the formulas inlined, on 32-bit ARM

`Cfg.hGenSSW`: `Cfg.hGenSS` (`HCombSS.lean`) for curves whose coordinates do
not fit the point functions' slots, with the comb of `TCombSSI.lean`: the bits
of `k mod n + c₀` to the windows' table (`hbW`), the accumulator in the slots
past the numbered ones (`accW`), for `a = -3` `b` in `ACC`. -/

@[expose] public section

namespace VG.Impl.Ecdsa.Arm

open VG.Arm VG.Impl.Weierstrass VG.Impl.Weierstrass.Arm VG.Impl.Mont.Arm

namespace Cfg

variable (c : Cfg)

/-- `B = k mod n + c₀` (`hRed`, into `TX`, then `hSum`) into `ACC` and `PT`'s
first word, from `k` at `src`, and its bits to `hbW`. -/
def hPrepWR (N src : Nat) : Prog isa :=
  .seq (.block (c.hRed src ++ c.hSum N TX)) (bits (c.sl ACC) c.hbW (8 * (c.n + 1)))

/-- `R = [k]G` by the comb `K` with a top comb of `w'`, the formulas inlined,
from `k` at `src`, then the fix (`hGenSS`'s). -/
def hGenSSW (K : TCombCfg) (w' src : Nat) (fix : Option (Nat × Nat × Nat)) : Prog isa :=
  .seq (c.hPrepWR (2 * (K.w * K.J + w')) src) <|
  .seq (K.combSSI c.hbW w' c.hForm (c.sl ACC) (c.mont c.C.b) c.accW) <|
  .block (match fix with
    | none => c.hfixZ
    | some f => c.hfixS src f.1 f.2.1 f.2.2)

/-- `B = k mod n + c₀` into `ACC` and `PT`'s first word, from `k` at `src`, for
any `k` the slot holds: `k R mod n` and then `k mod n` into `TX` by two
multiplications modulo `n` (by `R² mod n`, then by `1`), then `hSum`, and its
bits to `hbW`. -/
def hPrepWM (N src : Nat) : Prog isa :=
  .seq (Mont.mulCall c.SN (c.sl TX) (c.sl src) (c.sl R2N) c.umaal) <|
  .seq (Mont.mulCall c.SN (c.sl TX) (c.sl TX) (c.sl ONE) c.umaal) <|
  .seq (.block (c.hSum N TX)) (bits (c.sl ACC) c.hbW (8 * (c.n + 1)))

/-- `R = [k]G` by the comb `K` of `st` rounds whose combs are all as wide, the
formulas inlined, from `k` at `src`, then `Y` where `Z = 0` (`hfixZ`). -/
def hGenUW (K : TCombCfg) (st src : Nat) : Prog isa :=
  .seq (c.hPrepWM (st * (K.w * K.J)) src) <|
  .seq (K.combUI c.hbW st c.hForm (c.sl ACC) (c.mont c.C.b) c.accW) (.block c.hfixZ)

end Cfg

end VG.Impl.Ecdsa.Arm
