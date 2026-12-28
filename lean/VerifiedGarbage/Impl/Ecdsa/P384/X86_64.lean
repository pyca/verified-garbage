module

public import VerifiedGarbage.Impl.Ecdsa.X86_64
public import VerifiedGarbage.Impl.P384.CombTable7
public import VerifiedGarbage.Impl.P384.HComb6Table
public import VerifiedGarbage.Impl.P384.X86_64.Shared
public import VerifiedGarbage.Impl.P384.HComb64Table

/-! # ECDSA over P-384 on x86-64: six-word field elements and scalars -/

@[expose] public section

namespace VG.Impl.Ecdsa.X86_64

open VG.X86_64 VG.Impl.Weierstrass.X86_64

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

/-- The checks of `Cfg.middle`'s `d`, `k` and `r`, a call: they are the same for every P-384 signature. -/
def signChecksP384 : Prog isa :=
  .call "vg_ecdsa_p384_sign_checks" (.block (p384.checkRange (p384.sl D) ++ p384.checkRange (p384.sl K) ++ p384.checkNonzero (p384.sl RR)))

/-- The check of `s` and the result, the end of `Cfg.scalar`, a call: they are the same for every P-384 signature. -/
def signFinishP384 : Prog isa :=
  .call "vg_ecdsa_p384_sign_finish" (.block (p384.checkNonzero (p384.sl SS) ++ p384.finish))

/-- `Cfg.middle` with its checks a call. -/
def middleP384 (c : Cfg) : Prog isa :=
  progs [c.mulPF (c.sl XM) (c.sl RX) (c.sl ACC),
    c.mulPF (c.sl X) (c.sl XM) (c.sl ONE),
    .block (Mont.X86_64.add c.MN' (c.sl RR) (c.sl X) (c.sl ZERO)),
    opProgN c.MN' (.mul (c.sl KM) (c.sl K) (c.sl R2N)),
    signChecksP384]

/-- `Cfg.scalar` with its end a call. -/
def scalarP384 (c : Cfg) : Prog isa :=
  progs [opProgN c.MN' (.mul (c.sl RM) (c.sl RR) (c.sl R2N)),
    opProgN c.MN' (.mul (c.sl DM) (c.sl D) (c.sl R2N)),
    opProgN c.MN' (.mul (c.sl EM) (c.sl E) (c.sl R2N)),
    opProgN c.MN' (.mul (c.sl TT) (c.sl RM) (c.sl DM)),
    .block (Mont.X86_64.add c.MN' (c.sl TT) (c.sl TT) (c.sl EM)),
    opProgN c.MN' (.mul (c.sl SM) (c.sl ACC) (c.sl TT)),
    opProgN c.MN' (.mul (c.sl SS) (c.sl SM) (c.sl ONE)),
    signFinishP384]

/-- `Cfg.signBy` with `middle` and `scalar` by `M` and `S`. -/
def signByP384 (c : Cfg) (P M S : Prog isa) : Prog isa :=
  .seq (c.setupC (some E)) <|
  .seq c.kBits <|
  .seq P <|
  .seq c.pPow <|
  .seq M <|
  .seq c.nPow S

/-- The baseline's signature with `[k]G` by `P`: what follows the inversions are calls, which the
signatures without BMI2 and ADX share. -/
def signBaseP384 (P : Prog isa) : Prog isa :=
  signByP384 p384s.divs P (.call "vg_ecdsa_p384_sign_middle" (middleP384 p384s)) (.call "vg_ecdsa_p384_sign_scalar" (scalarP384 p384s))

/-- `vg_ecdsa_p384_sign`. -/
def signP384 : Prog isa := signBaseP384 p384s.divs.gMulKC

/-- `signP384`, its repeated code shared. -/
def signP384S : Prog isa := signP384.shareP384 "vg_ecdsa_p384_sign_k"

/-- P-384 multiplying modulo `p` and `n` with BMI2 and ADX (`Mod.adx`), and
selecting the comb's entries with AVX2 (`Cfg.avx2`). -/
def p384x : Cfg := { p384 with adx := true, avx2 := true }

/-- `vg_ecdsa_p384_sign_adx`. -/
def signP384Adx : Prog isa := p384x.divs.sign

end VG.Impl.Ecdsa.X86_64
