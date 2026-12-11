module

public import VerifiedGarbage.Impl.Ecdsa.X86_64.CombGeneral
public import VerifiedGarbage.Impl.BrainpoolP512r1.HCombTable

/-! # brainpoolP512r1 on x86-64

ECDH and the public key multiply by `vg_brainpoolp512r1_mul`, the ladder of complete
additions (`Cfg.mulFn`). The signature computes `[k]G` by the signed comb of
37 combs of 7 teeth, 2 bits apart, from the tables of
`Impl/BrainpoolP512r1/HCombTable.lean` (`Proof/BrainpoolP512r1/HComb.lean` checks them), its
additions the complete ones for any `a` (`Cfg.signG`): 73 additions and a
doubling rather than the ladder's 512 doublings and additions. -/

@[expose] public section

namespace VG.Impl.Ecdsa.X86_64

open VG.X86_64

def brainpoolp512r1 : Cfg where
  n := 8
  C := Spec.BrainpoolP512r1.curve
  windows := false
  mul := some Impl.Weierstrass.Mul.brainpoolp512r1
  mulAdd := true
  inverse := some Impl.Weierstrass.Inverse.brainpoolp512r1
  affine := true
  checkPoint := some Impl.Weierstrass.CheckPoint.brainpoolp512r1

/-- The signed comb's tables: for `c < 37`, `m < 64`, the entry `m` of comb `c`
(`hVal 7 2 c m`) times `P = [(n + 1) / 2]G`. -/
def brainpoolp512r1Comb : CombData :=
  { w := 7, tbl := Impl.BrainpoolP512r1.hcomb, start := (0, 0), tsym := "VG_BRAINPOOLP512R1_COMB" }

/-- The signature's configuration: `brainpoolp512r1`, with the comb's tables
declared (`gtab`, which `Cfg.combConsts` lists). -/
def brainpoolp512r1S : Cfg := { brainpoolp512r1 with gtab := some brainpoolp512r1Comb }

/-- `brainpoolp512r1` and `brainpoolp512r1S` as emitted, with the products and the
parts that the inversions share in functions. -/
def brainpoolp512r1F : Cfg := { brainpoolp512r1 with fns := some "brainpoolp512r1" }
def brainpoolp512r1SF : Cfg := { brainpoolp512r1S with fns := some "brainpoolp512r1" }

/-- `[k]G` by the comb, inline, its additions by calls of
`vg_brainpoolp512r1_add_complete` (a function of the comb would nest calls
three deep). -/
def brainpoolp512r1CombG : Prog isa := brainpoolp512r1SF.gMulG brainpoolp512r1Comb 2

/-- `vg_ecdsa_brainpoolp512r1_sign`, its `[k]G` by the bits of `k + c₀` (`Cfg.hPrep`) and
the comb (`Cfg.signG`), with its products in functions. -/
def signBrainpoolP512r1 : Prog isa :=
  brainpoolp512r1SF.signGW (.seq (brainpoolp512r1SF.hPrep brainpoolp512r1Comb 2 (brainpoolp512r1SF.sl K)) brainpoolp512r1CombG)

end VG.Impl.Ecdsa.X86_64
