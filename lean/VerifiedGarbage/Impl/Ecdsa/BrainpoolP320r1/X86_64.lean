module

public import VerifiedGarbage.Impl.Ecdsa.X86_64.CombGeneral
public import VerifiedGarbage.Impl.BrainpoolP320r1.HCombTable

/-! # brainpoolP320r1 on x86-64

ECDH and the public key multiply by `vg_brainpoolp320r1_mul`, the ladder of complete
additions (`Cfg.mulFn`). The signature computes `[k]G` by the signed comb of
23 combs of 7 teeth, 2 bits apart, from the tables of
`Impl/BrainpoolP320r1/HCombTable.lean` (`Proof/BrainpoolP320r1/HComb.lean` checks them), its
additions the complete ones for any `a` (`Cfg.signG`): 45 additions and a
doubling rather than the ladder's 320 doublings and additions. -/

@[expose] public section

namespace VG.Impl.Ecdsa.X86_64

open VG.X86_64

def brainpoolp320r1 : Cfg where
  n := 5
  C := Spec.BrainpoolP320r1.curve
  windows := false
  mul := some Impl.Weierstrass.Mul.brainpoolp320r1
  mulAdd := true
  inverse := some Impl.Weierstrass.Inverse.brainpoolp320r1
  affine := true
  checkPoint := some Impl.Weierstrass.CheckPoint.brainpoolp320r1

/-- The signed comb's tables: for `c < 23`, `m < 64`, the entry `m` of comb `c`
(`hVal 7 2 c m`) times `P = [(n + 1) / 2]G`. -/
def brainpoolp320r1Comb : CombData :=
  { w := 7, tbl := Impl.BrainpoolP320r1.hcomb, start := (0, 0), tsym := "VG_BRAINPOOLP320R1_COMB" }

/-- The signature's configuration: `brainpoolp320r1`, with the comb's tables
declared (`gtab`, which `Cfg.combConsts` lists). -/
def brainpoolp320r1S : Cfg := { brainpoolp320r1 with gtab := some brainpoolp320r1Comb }

/-- `brainpoolp320r1` and `brainpoolp320r1S` as emitted, with the products and the
parts that the inversions share in functions. -/
def brainpoolp320r1F : Cfg := { brainpoolp320r1 with fns := some "brainpoolp320r1" }
def brainpoolp320r1SF : Cfg := { brainpoolp320r1S with fns := some "brainpoolp320r1" }

/-- `[k]G` by the comb, inline, its additions by calls of
`vg_brainpoolp320r1_add_complete` (a function of the comb would nest calls
three deep). -/
def brainpoolp320r1CombG : Prog isa := brainpoolp320r1SF.gMulG brainpoolp320r1Comb 2

/-- `vg_ecdsa_brainpoolp320r1_sign`, its `[k]G` by the bits of `k + c₀` (`Cfg.hPrep`) and
the comb (`Cfg.signG`), with its products in functions. -/
def signBrainpoolP320r1 : Prog isa :=
  brainpoolp320r1SF.signGW (.seq (brainpoolp320r1SF.hPrep brainpoolp320r1Comb 2 (brainpoolp320r1SF.sl K)) brainpoolp320r1CombG)

end VG.Impl.Ecdsa.X86_64
