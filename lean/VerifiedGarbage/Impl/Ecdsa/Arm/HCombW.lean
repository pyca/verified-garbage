module

public import VerifiedGarbage.Impl.Ecdsa.Arm.HComb
public import VerifiedGarbage.Impl.Weierstrass.Arm.TCombHI

/-!
# `[k]G` by Hamburg's signed comb, from a slot, on 32-bit ARM, for wide curves

`Cfg.hGen` (`Impl/Ecdsa/Arm/HComb.lean`) for a curve whose coordinates do
not fit the point functions (more than 6 words): `B = k + c₀` (`n + 1`
words, `c₀ = (2^N - 1 - n) / 2`) into `ACC` (and `PT`'s first word), as
`hSum` does, but its bits into the windows' table of the point's multiples
(`hbW`, past the three tables of bits, which only the verification's `[v]Q`
fills, after `[u]G`), since the comb with the addition inlined (`combHI`,
`Impl/Weierstrass/Arm/TCombHI.lean`) works in the ladder's slots, and the
comb's `N` bits are more than the `64 n` of the table of `k`'s bits. The
curves this is for have `N` above their scalars' bits, so `k` needs no
reduction.
-/

@[expose] public section

namespace VG.Impl.Ecdsa.Arm

open VG.Arm VG.Impl.Weierstrass VG.Impl.Weierstrass.Arm VG.Impl.Mont.Arm

namespace Cfg

variable (c : Cfg)

/-- Where the bits of `B` go: the windows' table. -/
def hbW : Nat := c.winTbl

/-- `B = k + c₀` into `ACC` and `PT`'s first word, from `k` at `src`, and
its bits to `hbW`. -/
def hPrepW (N src : Nat) : Prog isa :=
  .seq (.block (c.hSum N src)) (bits (c.sl ACC) c.hbW (8 * (c.n + 1)))

/-- `R = [k]G` by the comb `K` of `s` rounds and `N = w s J` bits, with the
addition inlined by the curve's form (for `a = -3`, `b` in `ACC`), from `k`
at `src`. -/
def hGenW (K : TCombCfg) (s src : Nat) : Prog isa :=
  .seq (c.hPrepW (K.w * s * K.J) src) (K.combHI c.hbW s c.hForm (c.sl ACC) (c.mont c.C.b))

/-- The three slots past the numbered ones (`nslots`), where the comb with
one accumulator (`combBI`) keeps it. -/
def accW : Pt := ⟨c.sl nslots, c.sl (nslots + 1), c.sl (nslots + 2)⟩

/-- `hGenW` by the comb with one Jacobian accumulator in `accW` (`combBI`),
for `a = -3`. -/
def hGenWB (K : TCombCfg) (s src : Nat) : Prog isa :=
  .seq (c.hPrepW (K.w * s * K.J) src) (K.combBI c.hbW s c.hForm (c.sl ACC) (c.mont c.C.b) c.accW)

end Cfg

end VG.Impl.Ecdsa.Arm
