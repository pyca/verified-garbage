module

public import VerifiedGarbage.Impl.Ecdsa.X86_64.CombGeneral
public import VerifiedGarbage.Impl.BrainpoolP224r1.HCombTable

/-! # brainpoolP224r1 on x86-64

ECDH and the public key multiply by `vg_brainpoolp224r1_mul`, the ladder of complete
additions (`Cfg.mulFn`). The signature computes `[k]G` by the signed comb of
16 combs of 7 teeth, 2 bits apart, from the tables of
`Impl/BrainpoolP224r1/HCombTable.lean` (`Proof/BrainpoolP224r1/HComb.lean` checks them), its
additions the complete ones for any `a` (`Cfg.signG`): 31 additions and a
doubling rather than the ladder's 224 doublings and additions. -/

@[expose] public section

namespace VG.Impl.Ecdsa.X86_64

open VG.X86_64

def brainpoolp224r1 : Cfg where
  n := 4
  C := Spec.BrainpoolP224r1.curve
  windows := false
  mul := some Impl.Weierstrass.Mul.brainpoolp224r1
  mulAdd := true
  inverse := some Impl.Weierstrass.Inverse.brainpoolp224r1
  affine := true
  checkPoint := some Impl.Weierstrass.CheckPoint.brainpoolp224r1

/-- The signed comb's tables: for `c < 16`, `m < 64`, the entry `m` of comb `c`
(`hVal 7 2 c m`) times `P = [(n + 1) / 2]G`. -/
def brainpoolp224r1Comb : CombData :=
  { w := 7, tbl := Impl.BrainpoolP224r1.hcomb, start := (0, 0), tsym := "VG_BRAINPOOLP224R1_COMB" }

/-- The signature's configuration: `brainpoolp224r1`, with the comb's tables
declared (`gtab`, which `Cfg.combConsts` lists). -/
def brainpoolp224r1S : Cfg := { brainpoolp224r1 with gtab := some brainpoolp224r1Comb }

/-- `brainpoolp224r1` and `brainpoolp224r1S` as emitted, with the products and the
parts that the inversions share in functions. -/
def brainpoolp224r1F : Cfg := { brainpoolp224r1 with fns := some "brainpoolp224r1" }
def brainpoolp224r1SF : Cfg := { brainpoolp224r1S with fns := some "brainpoolp224r1" }

/-- `vg_brainpoolp224r1_comb_g`'s call, its additions' products inline. -/
def brainpoolp224r1CombG : Prog isa := brainpoolp224r1S.gMulGC brainpoolp224r1Comb 2

/-- `vg_ecdsa_brainpoolp224r1_sign`, its `[k]G` by the bits of `k + c₀` (`Cfg.hPrep`) and
the comb (`Cfg.signG`), with its products in functions. -/
def signBrainpoolP224r1 : Prog isa :=
  brainpoolp224r1SF.signGW (.seq (brainpoolp224r1SF.hPrep brainpoolp224r1Comb 2 (brainpoolp224r1SF.sl K)) brainpoolp224r1CombG)

end VG.Impl.Ecdsa.X86_64
