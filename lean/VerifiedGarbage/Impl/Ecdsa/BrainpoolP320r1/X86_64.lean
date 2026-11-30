module

public import VerifiedGarbage.Impl.Ecdsa.X86_64.CombGeneral
public import VerifiedGarbage.Impl.BrainpoolP320r1.CombTable7

/-! # brainpoolP320r1 on x86-64

ECDH, verification and the public key multiply by `vg_brainpoolp320r1_mul`,
the ladder of complete additions (`Cfg.mulFn`). The signature computes `[k]G`
by the fixed-base comb of 7-bit digits from the tables of
`Impl/BrainpoolP320r1/CombTable7.lean` (checked by `Proof/BrainpoolP320r1/Comb7.lean`), its
additions the complete ones for any `a` (`Cfg.signG`): 46 additions rather
than the ladder's 320 doublings and additions. -/

@[expose] public section

namespace VG.Impl.Ecdsa.X86_64

open VG.X86_64

def brainpoolp320r1 : Cfg where
  n := 5
  C := Spec.BrainpoolP320r1.curve
  fastN := true
  windows := false
  mul := some Impl.Weierstrass.Mul.brainpoolp320r1
  mulAdd := true
  inverse := some Impl.Weierstrass.Inverse.brainpoolp320r1
  affine := true
  checkPoint := some Impl.Weierstrass.CheckPoint.brainpoolp320r1

/-- The comb's tables: `[m 2^(7j)]G` for `m = 1 … 64`, `j < 46`. -/
def brainpoolp320r1Comb : CombData :=
  { w := 7, tbl := Impl.BrainpoolP320r1.comb7, start := Impl.BrainpoolP320r1.comb7Start,
    tsym := "VG_BRAINPOOLP320R1_COMB" }

/-- The signature's configuration: `brainpoolp320r1`, with the comb's tables
declared (`gtab`, which `Cfg.combConsts` lists). -/
def brainpoolp320r1S : Cfg := { brainpoolp320r1 with gtab := some brainpoolp320r1Comb }

/-- `brainpoolp320r1` and `brainpoolp320r1S` as emitted, with the products and the
parts that the inversions share in functions. -/
def brainpoolp320r1F : Cfg := { brainpoolp320r1 with fns := some "brainpoolp320r1" }
def brainpoolp320r1SF : Cfg := { brainpoolp320r1S with fns := some "brainpoolp320r1" }

/-- `vg_brainpoolp320r1_comb_g`'s call, its additions inline. -/
def brainpoolp320r1CombG : Prog isa := brainpoolp320r1SF.gMulGIC brainpoolp320r1Comb

/-- `vg_ecdsa_brainpoolp320r1_sign`, its `[k]G` by the comb (`Cfg.signG`), with its
products in functions. -/
def signBrainpoolP320r1 : Prog isa := brainpoolp320r1SF.signGW brainpoolp320r1CombG

end VG.Impl.Ecdsa.X86_64
