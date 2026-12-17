module

public import VerifiedGarbage.Impl.Ecdsa.X86_64
public import VerifiedGarbage.Impl.P384.CombTable7
public import VerifiedGarbage.Impl.P384.HComb6Table
public import VerifiedGarbage.Impl.P384.HComb64Table

/-! # ECDSA over P-384 on x86-64: six-word field elements and scalars -/

@[expose] public section

namespace VG.Impl.Ecdsa.X86_64

open VG.X86_64

/-- Hamburg's signed comb of `32` combs of `6` teeth in `2` rounds: its last
addition fails for `k = 717` and `n - 717` only
(`Proof/P384/HComb6.lean`), whose `[k]G` are `[717]G` and its negation. -/
def p384h : HCombData :=
  ⟨⟨6, Impl.P384.hcomb6, (0, 0), "VG_P384_HCOMB6", true, false⟩, 2,
    [(717, Impl.P384.hcomb6G717.1, Impl.P384.hcomb6G717.2), (Spec.P384.curve.n - 717, Impl.P384.hcomb6G717.1, Spec.P384.curve.p - Impl.P384.hcomb6G717.2)], false, false⟩

/-- Hamburg's signed comb of `16` combs of `6` teeth in `4` rounds: its
last addition fails for no `k < n` (`Proof/P384/HComb64.lean`). Its table is
plain and by columns (`HCombData.cols`), and the baseline runs on it the comb
with its products in pairs. -/
def p384h4 : HCombData :=
  ⟨⟨6, Impl.P384.hcomb64, (0, 0), "VG_P384_HCOMB64", true, false⟩, 4, [], false, true⟩

/-- P-384 as the code has it, the products of the joint verifier's loop
written out (`Cfg.hot`): calls of them there slow it down. `[k]G` for the signature and
the public key is a call of `vg_p384_mul_base` (`Cfg.mulBase`), and `Z^(p-2)`
and `k^(n-2)` calls of `vg_p384_inv_mod_p` and `_n` (`Cfg.inverse`). -/
def p384 : Cfg where
  n := 6
  C := Spec.P384.curve
  comb := some ⟨7, Impl.P384.p384Comb7, Impl.P384.p384Comb7Start, "VG_P384_COMB", true, true⟩
  hot := true
  mulBase := some Impl.Weierstrass.MulBase.p384
  inverse := some Impl.Weierstrass.Inverse.p384
  invShared := true
  checkPoint := some Impl.Weierstrass.CheckPoint.p384

/-- `p384` with `vg_p384_mul_base` by the signed comb of `p384h4`
(`Cfg.hcomb`, its tables the `gtab`): the signature's, the public key's and
the deterministic signature's. -/
def p384s : Cfg := { p384 with comb := none, gtab := some p384h4.d, hcomb := some p384h4 }

/-- `vg_ecdsa_p384_sign`. -/
def signP384 : Prog isa := p384s.divs.sign

/-- P-384 multiplying modulo `p` and `n` with BMI2 and ADX (`Mod.adx`), and
selecting the comb's entries with AVX2 (`Cfg.avx2`). -/
def p384x : Cfg := { p384 with adx := true, avx2 := true }

/-- `vg_ecdsa_p384_sign_adx`. -/
def signP384Adx : Prog isa := p384x.divs.sign

end VG.Impl.Ecdsa.X86_64
