module

public import VerifiedGarbage.Impl.Ecdsa.X86_64
public import VerifiedGarbage.Impl.P224.HCombTable

/-! # ECDSA over P-224 on x86-64: four-word field elements and scalars -/

@[expose] public section

namespace VG.Impl.Ecdsa.X86_64

open VG.X86_64

/-- The signed comb's tables: for `c < 16`, `m < 64`, the entry `m` of comb `c`
(`hVal 7 2 c m`) times `P = [(n + 1) / 2]G` (`Impl/P224/HCombTable.lean`). -/
def p224HComb : CombData :=
  { w := 7, tbl := Impl.P224.hcomb, start := (0, 0), tsym := "VG_P224_HCOMB" }

/-- P-224 as the code has it. `[k]G` for the signature and the public key is a
call of `vg_p224_mul_base` (`Cfg.mulBase`), by the signed comb of 16 combs of
7 teeth, 2 bits apart, from the tables of `p224HComb` (`gtab`, `hmb`): 31
mixed additions and a doubling, the doubling a call of the window method's
addition `vg_p224_win_add`, which has the same code (`combDblWinAdd`). -/
def p224 : Cfg where
  n := 4
  C := Spec.P224.curve
  gtab := some p224HComb
  hmb := 2
  mulBase := some Impl.Weierstrass.MulBase.p224
  inverse := some Impl.Weierstrass.Inverse.p224
  invShared := true
  affine := true
  decFn := some "vg_p224_mul_p"
  checkPoint := some Impl.Weierstrass.CheckPoint.p224
  combDblWinAdd := true

/-- `vg_ecdsa_p224_sign`. -/
def signP224 : Prog isa := p224.sign

end VG.Impl.Ecdsa.X86_64
