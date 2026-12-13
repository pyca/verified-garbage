module

public import VerifiedGarbage.Impl.Ecdsa.Arm.HComb
public import VerifiedGarbage.Impl.Weierstrass.Arm.TCombSS

/-! # `[k]G` by the signed comb with a narrower top comb, on 32-bit ARM

`Cfg.hGenSS`: `Cfg.hGenS` (`HComb.lean`) with the comb of `J` combs of `w`
teeth and a top comb of `w'` per round (`TCombCfg.combSS`), over the
`N = 2 (w J + w')` bits of `k mod n + c₀`, then the results the comb cannot
give (`hfixS`). -/

@[expose] public section

namespace VG.Impl.Ecdsa.Arm

open VG.Arm VG.Impl.Weierstrass VG.Impl.Weierstrass.Arm VG.Impl.Mont.Arm

namespace Cfg

variable (c : Cfg)

/-- `Y = R mod p` where `Z = 0`, as for `O`: `hfixS`'s end, for a comb whose
last addition is exact for every scalar. -/
def hfixZ : List Instr :=
  setConst c.n (c.sl TZ) (c.mont 1) ++ c.nonzero (c.sl RZ) ++ notMask .r5 ++
    sel (2 * c.n) (c.sl RY) (c.sl RY) (c.sl TZ)

/-- `R = [k]G` by the comb `K` with a top comb of `w'` teeth, for `k < 2 n` at
`src`, then the results it cannot give: for `fix = (k₁, x, y)` with
`[k₁]G = (x, y)` those of `k ≡ ±k₁` (`hfixS`), and `O`'s `Y` (`hfixZ` alone
where there are none). -/
def hGenSS (K : TCombCfg) (w' src : Nat) (fix : Option (Nat × Nat × Nat)) : Prog isa :=
  .seq (c.hPrep (2 * (K.w * K.J + w')) true src) <|
  .seq (K.combSS (c.sl DX) w' c.hForm (c.mont c.C.b)) <|
  .block (match fix with
    | none => c.hfixZ
    | some f => c.hfixS src f.1 f.2.1 f.2.2)

/-- `R = [k]G` by the comb `K` of `st` rounds whose combs are all as wide
(`TCombCfg.combS`), for `k < 2 n` at `src`, then the results it cannot give:
for `fix = (k₁, x, y)` with `[k₁]G = (x, y)` those of `k ≡ ±k₁` (`hfixS`), and
`O`'s `Y` (`hfixZ` alone where there are none). -/
def hGenSD (K : TCombCfg) (st src : Nat) (fix : Option (Nat × Nat × Nat)) : Prog isa :=
  .seq (c.hPrep (K.w * st * K.J) true src) <|
  .seq (K.combS (c.sl DX) st c.hForm (c.mont c.C.b)) <|
  .block (match fix with
    | none => c.hfixZ
    | some f => c.hfixS src f.1 f.2.1 f.2.2)

end Cfg

end VG.Impl.Ecdsa.Arm
