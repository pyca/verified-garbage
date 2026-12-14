module

public import VerifiedGarbage.Impl.Ecdsa.P224.X86
public import VerifiedGarbage.Impl.P224.HComb2Table

/-! # P-224's fixed-base comb on 32-bit x86: the woven comb of `TCombCfg.combSW`, six teeth -/

@[expose] public section

namespace VG.Impl.Ecdsa.X86
open VG.X86

/-- The comb's table: 18 rows of six teeth and the top comb's of 4 (`TCombCfg.combSW`). -/
def p224d : CombData := ⟨6, Impl.P224.hcomb2, (0, 0), "VG_P224_COMB", false, true⟩

/-- `[1235]G` is set after the comb for `k = 1235` and `n - 1235`, which its last addition cannot
give (`Cfg.sFix`); each full addition is woven with the next comb's selection (`woven`). -/
def p224Comb : Cfg :=
  { p224 with
    comb := some p224d
    short := some (18, 4)
    fix := some (1235, Impl.P224.hcomb2G1235.1, Impl.P224.hcomb2G1235.2)
    woven := true
    selFn := true }

/-- `vg_ecdsa_p224_sign_k`. -/
def signP224Comb : Prog isa := p224Comb.signComb

end VG.Impl.Ecdsa.X86
