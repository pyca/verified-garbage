module

public import VerifiedGarbage.Impl.Ecdsa.X86_64.CombGeneral
public import VerifiedGarbage.Impl.BrainpoolP512r1.HCombTTable
public import VerifiedGarbage.Impl.BrainpoolP512r1.X86_64.Shared

/-! # brainpoolP512r1 on x86-64

ECDH and the public key multiply by `vg_brainpoolp512r1_mul`, the ladder of complete
additions (`Cfg.mulFn`). The signature, the public key and verification compute `[k]G` by the signed comb of
5 combs of 7 teeth and a top comb of 8, 12 bits apart, from the tables of
`Impl/BrainpoolP512r1/HCombTTable.lean` (`Proof/BrainpoolP512r1/HCombT.lean` checks them), its additions
XYZZ mixed ones and its doubling the one for any `a` (`Cfg.gMulGTL`). -/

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

/-- The signed comb's full combs' tables: for `c < 5`, `m < 64`, the entry `m` of comb `c`
(`hVal 7 12 c m`) times `P = [(n + 1) / 2]G`. -/
def brainpoolp512r1Comb : CombData :=
  { w := 7, tbl := Impl.BrainpoolP512r1.hcombT, start := (0, 0), tsym := "VG_BRAINPOOLP512R1_COMB" }

/-- The top comb's table, of 8 teeth: for `m < 128`, `[2^420 hVal 8 12 0 m]P`. -/
def brainpoolp512r1Top : String × List (Nat × Nat) :=
  ("VG_BRAINPOOLP512R1_COMB_TOP", Impl.BrainpoolP512r1.hcombTTop)

/-- The signature's configuration: `brainpoolp512r1`, with the comb's tables
declared (`gtab` and `gtop`, which `Cfg.combConsts` lists). -/
def brainpoolp512r1S : Cfg := { brainpoolp512r1 with gtab := some brainpoolp512r1Comb, gtop := some brainpoolp512r1Top }

/-- `brainpoolp512r1` and `brainpoolp512r1S` as emitted, with the products and the
parts that the inversions share in functions. -/
def brainpoolp512r1F : Cfg := { brainpoolp512r1 with fns := some "brainpoolp512r1" }
def brainpoolp512r1SF : Cfg := { brainpoolp512r1S with fns := some "brainpoolp512r1" }

/-- `vg_brainpoolp512r1_comb_g`'s call, its products calls of `vg_brainpoolp512r1_mul_p`. -/
def brainpoolp512r1CombG : Prog isa := brainpoolp512r1SF.gMulGTC brainpoolp512r1Comb 12 8 brainpoolp512r1Top.1

/-- `vg_ecdsa_brainpoolp512r1_sign`, its `[k]G` by the bits of `k + c₀` (`Cfg.hPrepT`) and
the comb (`Cfg.signGW`), with its products in functions. -/
def signBrainpoolP512r1 : Prog isa :=
  brainpoolp512r1SF.signGW (.seq (brainpoolp512r1SF.hPrepT brainpoolp512r1Comb 12 8 (brainpoolp512r1SF.sl K) 1)
    brainpoolp512r1CombG)

/-- `signBrainpoolP512r1`, its repeated code shared. -/
def signBrainpoolP512r1S : Prog isa := signBrainpoolP512r1.shareBrainpoolP512r1

end VG.Impl.Ecdsa.X86_64
