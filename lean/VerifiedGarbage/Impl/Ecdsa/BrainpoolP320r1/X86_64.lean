module

public import VerifiedGarbage.Impl.Ecdsa.X86_64.CombGeneral
public import VerifiedGarbage.Impl.BrainpoolP320r1.HComb2Table
public import VerifiedGarbage.Impl.BrainpoolP320r1.X86_64.Shared

/-! # brainpoolP320r1 on x86-64

ECDH and the public key multiply by `vg_brainpoolp320r1_mul`, the ladder of complete
additions (`Cfg.mulFn`). The signature, the public key and verification compute `[k]G` by the signed comb of
26 combs of 6 teeth and a top comb of 4, 2 bits apart, from the tables of
`Impl/BrainpoolP320r1/HComb2Table.lean` (`Proof/BrainpoolP320r1/HComb2.lean` checks them), its additions
XYZZ mixed ones and its doubling the one for any `a` (`Cfg.gMulGT`). -/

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

/-- The signed comb's full combs' tables: for `c < 26`, `m < 32`, the entry `m` of comb `c`
(`hVal 6 2 c m`) times `P = [(n + 1) / 2]G`. -/
def brainpoolp320r1Comb : CombData :=
  { w := 6, tbl := Impl.BrainpoolP320r1.hcomb2.take 26, start := (0, 0), tsym := "VG_BRAINPOOLP320R1_COMB" }

/-- The top comb's table, of 4 teeth: for `m < 8`, `[2^312 hVal 4 2 0 m]P`. -/
def brainpoolp320r1Top : String × List (Nat × Nat) :=
  ("VG_BRAINPOOLP320R1_COMB_TOP", Impl.BrainpoolP320r1.hcomb2.getD 26 [])

/-- The signature's configuration: `brainpoolp320r1`, with the comb's tables
declared (`gtab` and `gtop`, which `Cfg.combConsts` lists). -/
def brainpoolp320r1S : Cfg := { brainpoolp320r1 with gtab := some brainpoolp320r1Comb, gtop := some brainpoolp320r1Top }

/-- `brainpoolp320r1` and `brainpoolp320r1S` as emitted, with the products and the
parts that the inversions share in functions. -/
def brainpoolp320r1F : Cfg := { brainpoolp320r1 with fns := some "brainpoolp320r1" }
def brainpoolp320r1SF : Cfg := { brainpoolp320r1S with fns := some "brainpoolp320r1" }

/-- `vg_brainpoolp320r1_comb_g`'s call, its products calls of `vg_brainpoolp320r1_mul_p`. -/
def brainpoolp320r1CombG : Prog isa := brainpoolp320r1SF.gMulGTC brainpoolp320r1Comb 2 4 brainpoolp320r1Top.1

/-- `vg_ecdsa_brainpoolp320r1_sign`, its `[k]G` by the bits of `k + c₀` (`Cfg.hPrepT`) and
the comb (`Cfg.signGW`), with its products in functions. -/
def signBrainpoolP320r1 : Prog isa :=
  brainpoolp320r1SF.signGW (.seq (brainpoolp320r1SF.hPrepT brainpoolp320r1Comb 2 4 (brainpoolp320r1SF.sl K))
    brainpoolp320r1CombG)

/-- `signBrainpoolP320r1`, its repeated code shared. -/
def signBrainpoolP320r1S : Prog isa := signBrainpoolP320r1.shareBrainpoolP320r1

end VG.Impl.Ecdsa.X86_64
