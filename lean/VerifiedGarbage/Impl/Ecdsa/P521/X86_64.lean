module

public import VerifiedGarbage.Impl.Ecdsa.X86_64
public import VerifiedGarbage.Impl.P521.CombTable75
public import VerifiedGarbage.Impl.P521.HComb64Table
public import VerifiedGarbage.Impl.P521.X86_64.Shared

/-! # ECDSA over P-521 on x86-64: nine-word field elements and scalars -/

@[expose] public section

namespace VG.Impl.Ecdsa.X86_64

open VG.X86_64 VG.Impl.Mont.X86_64 VG.Impl.Mont VG.Impl.Weierstrass.X86_64 VG.Impl.Weierstrass

/-- P-521 as the code has it. `[k]G` for the signature and the public key is
a call of `vg_p521_mul_base` (`Cfg.mulBase`), which calls the products, and
`Z^(p-2)` and `k^(n-2)` are calls of `vg_p521_inv_mod_p` and `_n`
(`Cfg.inverse`). -/
def p521 : Cfg where
  n := 9
  C := Spec.P521.curve
  comb := some ⟨7, Impl.P521.p521Comb75, Impl.P521.p521Comb75Start, "VG_P521_COMB", true, false⟩
  combBits := 521
  pubVerify := true
  nbits := 521
  mulBase := some Impl.Weierstrass.MulBase.p521
  inverse := some Impl.Weierstrass.Inverse.p521
  invShared := true
  checkPoint := some Impl.Weierstrass.CheckPoint.p521

/-- Hamburg's signed comb of `22` combs of `6` teeth in `4` rounds over the
`528` bits of `k + c₀`: its last addition fails for `k = 986863` and
`n - 986863` only (`Proof/P521/HComb64Safe.lean`), whose `[k]G` are
`[986863]G` and its negation. -/
def p521h : HCombData :=
  ⟨⟨6, Impl.P521.hcomb64, (0, 0), "VG_P521_HCOMB64", true, false⟩, 4,
    [(986863, Impl.P521.hcomb64Gk.1, Impl.P521.hcomb64Gk.2),
      (Spec.P521.curve.n - 986863, Impl.P521.hcomb64Gk.1, Spec.P521.curve.p - Impl.P521.hcomb64Gk.2)], false, false⟩

/-- `p521` with `vg_p521_mul_base` by the signed comb of `p521h` (`Cfg.hcomb`,
its tables the `gtab`): the signature's, the public key's and the
deterministic signature's. -/
def p521s : Cfg := { p521 with comb := none, gtab := some p521h.d, hcomb := some p521h }

/-- `Cfg.middle` for nine words (`affineOn` is false), but its steps modulo `n`
(`r`, `k R`, and the checks), which do not depend on BMI2 and ADX, are a call
of `vg_ecdsa_p521_sign_r`. Inlined, it is `Cfg.middle`. -/
def Cfg.middleP521 (c : Cfg) : Prog isa :=
  progs [c.mulPF (c.sl XM) (c.sl RX) (c.sl ACC),
    c.mulPF (c.sl X) (c.sl XM) (c.sl ONE),
    .call "vg_ecdsa_p521_sign_r" (progs [
      .block (Mont.X86_64.add c.MN' (c.sl RR) (c.sl X) (c.sl ZERO)),
      opProgN c.MN' (.mul (c.sl KM) (c.sl K) (c.sl R2N)),
      .block (c.checkRange (c.sl D) ++ c.checkRange (c.sl K) ++ c.checkNonzero (c.sl RR))])]

/-- `Cfg.sign` for P-521, but its steps modulo `n` (`middleP521`)
and its last steps (`k^(n-2)` and `s`), which do not depend on BMI2 and ADX,
are calls of `vg_ecdsa_p521_sign_r` and `_scalar`, so that both
configurations share them (`_scalar_ifma` where the inversion is the
AVX512_IFMA one, `invIfma`), and `[k]G` is by `P`. Inlined, with `gMulKC`, it is
`Cfg.sign`. -/
def Cfg.signP521By (c : Cfg) (P : Prog isa) : Prog isa :=
  .seq (c.setupC (some E)) <|
  .seq c.kBits <|
  .seq P <|
  .seq c.pPow <|
  .seq c.middleP521 <|
  .call (if c.invIfma then "vg_ecdsa_p521_sign_scalar_ifma" else "vg_ecdsa_p521_sign_scalar")
    (.seq c.nPow c.scalar)

/-- `vg_ecdsa_p521_sign`. -/
def signP521 : Prog isa := p521s.divs.signP521By p521s.gMulKC

/-- `signP521`, its repeated code shared. -/
def signP521S : Prog isa := signP521.shareP521

/-- P-521 multiplying modulo `p` with BMI2 and ADX (`Mod.adx`), and selecting
the comb's entries with AVX2 (`TCombCfg.avx2`), with the parts of the verification that do not
compute the points calls of functions its AVX512_IFMA variant shares (`verifyShared`). -/
def p521x : Cfg := { p521 with adx := true, avx2 := true, verifyShared := true }

/-- `vg_ecdsa_p521_sign_adx`. -/
def signP521Adx : Prog isa := p521x.divs.signP521By p521x.gMulKC

end VG.Impl.Ecdsa.X86_64
