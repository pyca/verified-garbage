module

public import VerifiedGarbage.Impl.Ecdsa.P256.X86
public import VerifiedGarbage.Impl.P256.HComb7Table

/-! # P-256's fixed-base comb on 32-bit x86: the comb of `TCombCfg.combSL`, seven teeth -/

@[expose] public section

namespace VG.Impl.Ecdsa.X86
open VG.X86

/-- The comb's table: 18 rows of seven teeth and the top comb's of 2 (`TCombCfg.combSL`). It
keeps `jac`, by which the verification takes `[v]Q` by signed windows (`Verify.X86.Cfg.pointsComb`). -/
def p256d : CombData := ⟨7, Impl.P256.hcomb7, (0, 0), "VG_P256_COMB", true, true⟩

/-- `[2731]G` is set after the comb for `k = 2731` and `n - 2731`, which its last addition cannot
give (`Cfg.sFix`). -/
def p256Comb : Cfg :=
  { p256 with
    comb := some p256d
    short := some (18, 2)
    looped := true
    fix := some (2731, Impl.P256.hcomb7G2731.1, Impl.P256.hcomb7G2731.2) }

def signP256Comb : Prog isa := p256Comb.signComb

end VG.Impl.Ecdsa.X86
