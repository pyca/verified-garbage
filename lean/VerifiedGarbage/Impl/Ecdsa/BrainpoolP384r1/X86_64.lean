module

public import VerifiedGarbage.Impl.Ecdsa.X86_64.CombGeneral
public import VerifiedGarbage.Impl.BrainpoolP384r1.HComb2Table
public import VerifiedGarbage.Impl.BrainpoolP384r1.X86_64.Shared

/-! # brainpoolP384r1 on x86-64

ECDH and the public key multiply by `vg_brainpoolp384r1_mul`, the ladder of complete
additions (`Cfg.mulFn`). The signature, the public key and verification compute `[k]G` by the signed comb of
31 combs of 6 teeth and a top comb of 6, 2 bits apart, from the tables of
`Impl/BrainpoolP384r1/HComb2Table.lean` (`Proof/BrainpoolP384r1/HComb2.lean` checks them), its additions
XYZZ mixed ones and its doubling the one for any `a` (`Cfg.gMulGT`).
The inversions modulo `p` and `n` are calls of `vg_inv6`, which every curve of six
words shares (`invShared`). -/

@[expose] public section

namespace VG.Impl.Ecdsa.X86_64

open VG.X86_64

def brainpoolp384r1 : Cfg where
  n := 6
  C := Spec.BrainpoolP384r1.curve
  windows := false
  mul := some Impl.Weierstrass.Mul.brainpoolp384r1
  mulAdd := true
  inverse := some Impl.Weierstrass.Inverse.brainpoolp384r1
  invShared := true
  affine := true
  checkPoint := some Impl.Weierstrass.CheckPoint.brainpoolp384r1

/-- The signed comb's full combs' tables: for `c < 31`, `m < 32`, the entry `m` of comb `c`
(`hVal 6 2 c m`) times `P = [(n + 1) / 2]G`. -/
def brainpoolp384r1Comb : CombData :=
  { w := 6, tbl := Impl.BrainpoolP384r1.hcomb2.take 31, start := (0, 0), tsym := "VG_BRAINPOOLP384R1_COMB" }

/-- The top comb's table, of 6 teeth: for `m < 32`, `[2^372 hVal 6 2 0 m]P`. -/
def brainpoolp384r1Top : String × List (Nat × Nat) :=
  ("VG_BRAINPOOLP384R1_COMB_TOP", Impl.BrainpoolP384r1.hcomb2.getD 31 [])

/-- The signature's configuration: `brainpoolp384r1`, with the comb's tables
declared (`gtab` and `gtop`, which `Cfg.combConsts` lists). -/
def brainpoolp384r1S : Cfg := { brainpoolp384r1 with gtab := some brainpoolp384r1Comb, gtop := some brainpoolp384r1Top }

/-- `brainpoolp384r1` and `brainpoolp384r1S` as emitted, with the products in
functions. -/
def brainpoolp384r1F : Cfg := { brainpoolp384r1 with fns := some "brainpoolp384r1", divCalls := true }
def brainpoolp384r1SF : Cfg := { brainpoolp384r1S with fns := some "brainpoolp384r1", divCalls := true }

/-- `vg_brainpoolp384r1_comb_g`'s call, its products calls of `vg_brainpoolp384r1_mul_p`. -/
def brainpoolp384r1CombG : Prog isa := brainpoolp384r1SF.gMulGTC brainpoolp384r1Comb 2 6 brainpoolp384r1Top.1

/-- `vg_ecdsa_brainpoolp384r1_sign`, its `[k]G` by the bits of `k + c₀` (`Cfg.hPrepT`) and
the comb (`Cfg.signGW`), with its products in functions. -/
def signBrainpoolP384r1 : Prog isa :=
  brainpoolp384r1SF.signGW (.seq (brainpoolp384r1SF.hPrepT brainpoolp384r1Comb 2 6 (brainpoolp384r1SF.sl K))
    brainpoolp384r1CombG)

/-- `signBrainpoolP384r1`, its repeated code shared. -/
def signBrainpoolP384r1S : Prog isa := signBrainpoolP384r1.shareBrainpoolP384r1

end VG.Impl.Ecdsa.X86_64
