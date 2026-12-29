module

public import VerifiedGarbage.Impl.Ecdsa.X86_64
public import VerifiedGarbage.Impl.P224.HComb2Table
public import VerifiedGarbage.Impl.P224.X86_64.Shared

/-! # ECDSA over P-224 on x86-64: four-word field elements and scalars -/

@[expose] public section

namespace VG.Impl.Ecdsa.X86_64

open VG.X86_64

/-- The signed comb's full combs' tables: for `c < 18`, `m < 32`, the entry `m` of comb
`c` (`hVal 6 2 c m`) times `P = [(n + 1) / 2]G` (`Impl/P224/HComb2Table.lean`). -/
def p224HComb : CombData :=
  { w := 6, tbl := Impl.P224.hcomb2.take 18, start := (0, 0), tsym := "VG_P224_HCOMB" }

/-- The top comb's table, of 4 teeth: for `m < 8`, `[2^216 hVal 4 2 0 m]P`. -/
def p224HTop : String × List (Nat × Nat) := ("VG_P224_HCOMB_TOP", Impl.P224.hcomb2.getD 18 [])

/-- P-224 as the code has it. `[k]G` for the signature and the public key is a
call of `vg_p224_mul_base` (`Cfg.mulBase`), by the signed comb of 18 combs of
6 teeth and a top comb of 4, 2 bits apart, from the tables of `p224HComb` and
`p224HTop` (`gtab`, `gtop`, `hmb`, `Cfg.mulBaseT`): 37 XYZZ mixed additions (calls of
`vg_p224_comb_madd`) and a doubling (`vg_p224_comb_dbl`); its last addition fails for
`k = 1235` and `n - 1235` only, whose `[k]G` it sets after it (`hfix`). -/
def p224 : Cfg where
  n := 4
  C := Spec.P224.curve
  gtab := some p224HComb
  gtop := some p224HTop
  hmb := 2
  hfix := [(1235, Impl.P224.hcomb2G1235.1, Impl.P224.hcomb2G1235.2),
    (Spec.P224.curve.n - 1235, Impl.P224.hcomb2G1235.1, Spec.P224.curve.p - Impl.P224.hcomb2G1235.2)]
  mulBase := some Impl.Weierstrass.MulBase.p224
  inverse := some Impl.Weierstrass.Inverse.p224
  invShared := true
  affine := true
  decFn := some "vg_p224_mul_p"
  checkPoint := some Impl.Weierstrass.CheckPoint.p224

/-- `vg_ecdsa_p224_sign`. -/
def signP224 : Prog isa := p224.sign

/-- `signP224`, its repeated code shared. -/
def signP224S : Prog isa := signP224.shareP224

end VG.Impl.Ecdsa.X86_64
