module

public import VerifiedGarbage.Impl.Ecdsa.X86_64
public import VerifiedGarbage.Impl.P384.CombTable7

/-! # ECDSA over P-384 on x86-64: six-word field elements and scalars -/

@[expose] public section

namespace VG.Impl.Ecdsa.X86_64

open VG.X86_64

/-- P-384 as the code has it, the products of its hottest loops written out
(`Cfg.hot`): calls of them there slow it down. `[k]G` for the signature and
the public key is a call of `vg_p384_mul_base` (`Cfg.mulBase`), and `Z^(p-2)`
and `k^(n-2)` calls of `vg_p384_inv_mod_p` and `_n` (`Cfg.inverse`). The comb's
and ECDH's mixed additions share `vg_p384_madd_tail` (`Cfg.maddFn`). -/
def p384 : Cfg where
  n := 6
  C := Spec.P384.curve
  comb := some ⟨7, Impl.P384.p384Comb7, Impl.P384.p384Comb7Start, "VG_P384_COMB", true, true⟩
  fastN := true
  hot := true
  mulBase := some Impl.Weierstrass.MulBase.p384
  inverse := some Impl.Weierstrass.Inverse.p384
  invShared := true
  checkPoint := some Impl.Weierstrass.CheckPoint.p384
  maddFn := some "vg_p384_madd_tail"

/-- `vg_ecdsa_p384_sign`. -/
def signP384 : Prog isa := p384.sign

/-- P-384 multiplying modulo `p` and `n` with BMI2 and ADX (`Mod.adx`), and
selecting the comb's entries with AVX2 (`Cfg.avx2`), during the mixed additions
(`TCombCfg.pipe`), which so share no code with ECDH's. -/
def p384x : Cfg := { p384 with adx := true, avx2 := true, maddFn := none }

/-- `vg_ecdsa_p384_sign_adx`. -/
def signP384Adx : Prog isa := p384x.sign

end VG.Impl.Ecdsa.X86_64
