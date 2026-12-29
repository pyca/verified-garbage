module

public import VerifiedGarbage.Impl.P256.X86_64.Shared
public import VerifiedGarbage.Impl.Ecdsa.X86_64
public import VerifiedGarbage.Impl.P256.HComb6Table

/-! # ECDSA over P-256 on x86-64: four-word field elements and scalars -/

@[expose] public section

namespace VG.Impl.Ecdsa.X86_64

open VG.X86_64

/-- The signed comb's full combs' tables: for `c < 21`, `m < 32`, the entry `m` of comb
`c` (`hVal 6 2 c m`) times `P = [(n + 1) / 2]G` (`Impl/P256/HComb6Table.lean`); the comb
selects each comb's entry during the previous one's addition where it uses AVX2 (`pipe`). -/
def p256HComb : CombData :=
  { w := 6, tbl := Impl.P256.hcomb6.take 21, start := (0, 0), tsym := "VG_P256_COMB", pipe := true }

/-- The top comb's table, of 2 teeth: for `m < 2`, `[2^252 hVal 2 2 0 m]P`. -/
def p256HTop : String × List (Nat × Nat) := ("VG_P256_COMB_TOP", Impl.P256.hcomb6.getD 21 [])

/-- P-256 as the code has it. `[k]G` for the signature and the public key is a
call of `vg_p256_mul_base` (`Cfg.mulBase`), by the signed comb of 21 combs of
6 teeth and a top comb of 2, 2 bits apart, from the tables of `p256HComb` and
`p256HTop` (`gtab`, `gtop`, `hmb`, `Cfg.mulBaseT`): 43 XYZZ mixed additions (calls of
`vg_p256_comb_madd`) and a doubling (`vg_p256_comb_dbl`), none of which fails for
any `k < n` (so no `hfix`). -/
def p256 : Cfg where
  n := 4
  C := Spec.P256.curve
  gtab := some p256HComb
  gtop := some p256HTop
  hmb := 2
  pubVerify := true
  inverse := some Impl.Weierstrass.Inverse.p256
  invShared := true
  checkPoint := some Impl.Weierstrass.CheckPoint.p256
  mulBase := some Impl.Weierstrass.MulBase.p256
  coldFn := some "vg_p256_mul_p"
  decFn := some "vg_p256_mul_p"

/-- P-256, multiplying with BMI2 and ADX: `[k]G` for the signature and the
public key is a call of `vg_p256_mul_base_adx` (`Cfg.mulBase`), as without
them it is of `vg_p256_mul_base`, its full combs pipelined with AVX2 (its additions
calls of `vg_p256_comb_maddp_adx`, `TCombCfg.combHJTP`); ECDH's table of odd multiples is a call of
`vg_p256_ecdh_table_adx` (`ecdhTable`), which its AVX512_IFMA variant calls too. -/
def p256x : Cfg := { p256 with adx := true, avx2 := true, ecdhTable := true }

/-- `vg_ecdsa_p256_sign`. -/
def signP256 : Prog isa := p256.sign

/-- `vg_ecdsa_p256_sign_adx`. -/
def signP256Adx : Prog isa := p256x.sign

/-- `signP256`, its repeated code shared. -/
def signP256S : Prog isa := signP256.shareP256

/-- `signP256Adx`, its repeated code shared. -/
def signP256AdxS : Prog isa := signP256Adx.shareP256

end VG.Impl.Ecdsa.X86_64
