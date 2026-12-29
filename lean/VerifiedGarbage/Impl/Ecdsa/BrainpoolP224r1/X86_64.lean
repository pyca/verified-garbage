module

public import VerifiedGarbage.Impl.Ecdsa.X86_64.CombGeneral
public import VerifiedGarbage.Impl.BrainpoolP224r1.HComb2Table
public import VerifiedGarbage.Impl.BrainpoolP224r1.X86_64.Shared

/-! # brainpoolP224r1 on x86-64

ECDH and the public key multiply by `vg_brainpoolp224r1_mul`, the ladder of complete
additions (`Cfg.mulFn`). The signature, the public key and verification compute `[k]G` by the signed comb of
18 combs of 6 teeth and a top comb of 4, 2 bits apart, from the tables of
`Impl/BrainpoolP224r1/HComb2Table.lean` (`Proof/BrainpoolP224r1/HComb2.lean` checks them), its additions
XYZZ mixed ones and its doubling the one for any `a` (`Cfg.gMulGT`).
The inversions modulo `p` and `n` are calls of `vg_inv4`, which every curve of four
words shares (`invShared`). -/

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
  invShared := true
  affine := true
  checkPoint := some Impl.Weierstrass.CheckPoint.brainpoolp224r1

/-- The signed comb's full combs' tables: for `c < 18`, `m < 32`, the entry `m` of comb `c`
(`hVal 6 2 c m`) times `P = [(n + 1) / 2]G`. -/
def brainpoolp224r1Comb : CombData :=
  { w := 6, tbl := Impl.BrainpoolP224r1.hcomb2.take 18, start := (0, 0), tsym := "VG_BRAINPOOLP224R1_COMB" }

/-- The top comb's table, of 4 teeth: for `m < 8`, `[2^216 hVal 4 2 0 m]P`. -/
def brainpoolp224r1Top : String × List (Nat × Nat) :=
  ("VG_BRAINPOOLP224R1_COMB_TOP", Impl.BrainpoolP224r1.hcomb2.getD 18 [])

/-- The signature's configuration: `brainpoolp224r1`, with the comb's tables
declared (`gtab` and `gtop`, which `Cfg.combConsts` lists). -/
def brainpoolp224r1S : Cfg := { brainpoolp224r1 with gtab := some brainpoolp224r1Comb, gtop := some brainpoolp224r1Top }

/-- `brainpoolp224r1` and `brainpoolp224r1S` as emitted, with the products in
functions. -/
def brainpoolp224r1F : Cfg := { brainpoolp224r1 with fns := some "brainpoolp224r1" }
def brainpoolp224r1SF : Cfg := { brainpoolp224r1S with fns := some "brainpoolp224r1" }

/-- `vg_brainpoolp224r1_comb_g`'s call, its products calls of `vg_brainpoolp224r1_mul_p`. -/
def brainpoolp224r1CombG : Prog isa := brainpoolp224r1SF.gMulGTC brainpoolp224r1Comb 2 4 brainpoolp224r1Top.1

/-- `vg_ecdsa_brainpoolp224r1_sign`, its `[k]G` by the bits of `k + c₀` (`Cfg.hPrepT`) and
the comb (`Cfg.signGW`), with its products in functions. -/
def signBrainpoolP224r1 : Prog isa :=
  brainpoolp224r1SF.signGW (.seq (brainpoolp224r1SF.hPrepT brainpoolp224r1Comb 2 4 (brainpoolp224r1SF.sl K))
    brainpoolp224r1CombG)

/-- `signBrainpoolP224r1`, its repeated code shared. -/
def signBrainpoolP224r1S : Prog isa := signBrainpoolP224r1.shareBrainpoolP224r1

end VG.Impl.Ecdsa.X86_64
