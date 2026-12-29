module

public import VerifiedGarbage.Impl.Ecdsa.X86_64.CombGeneral
public import VerifiedGarbage.Impl.BrainpoolP256r1.HComb2Table
public import VerifiedGarbage.Impl.BrainpoolP256r1.X86_64.Shared

/-! # brainpoolP256r1 on x86-64

ECDH and the public key multiply by `vg_brainpoolp256r1_mul`, the ladder of complete
additions (`Cfg.mulFn`). The signature, the public key and verification compute `[k]G` by
the signed comb of 21 combs of 6 teeth and a top comb of 2, 2 bits apart, from the tables of
`Impl/BrainpoolP256r1/HComb2Table.lean` (`Proof/BrainpoolP256r1/HComb2.lean` checks them),
its additions XYZZ mixed ones and its doubling the one for any `a` (`Cfg.gMulGT`).
The inversions modulo `p` and `n` are calls of `vg_inv4`, which every curve of four
words shares (`invShared`). -/

@[expose] public section

namespace VG.Impl.Ecdsa.X86_64

open VG.X86_64

def brainpoolp256r1 : Cfg where
  n := 4
  C := Spec.BrainpoolP256r1.curve
  windows := false
  mul := some Impl.Weierstrass.Mul.brainpoolp256r1
  mulAdd := true
  inverse := some Impl.Weierstrass.Inverse.brainpoolp256r1
  invShared := true
  affine := true
  checkPoint := some Impl.Weierstrass.CheckPoint.brainpoolp256r1

/-- The signed comb's full combs' tables: for `c < 21`, `m < 32`, the entry `m` of comb `c`
(`hVal 6 2 c m`) times `P = [(n + 1) / 2]G`. -/
def brainpoolp256r1Comb : CombData :=
  { w := 6, tbl := Impl.BrainpoolP256r1.hcomb2.take 21, start := (0, 0), tsym := "VG_BRAINPOOLP256R1_COMB" }

/-- The top comb's table, of 2 teeth: for `m < 2`, `[2^252 hVal 2 2 0 m]P`. -/
def brainpoolp256r1Top : String × List (Nat × Nat) :=
  ("VG_BRAINPOOLP256R1_COMB_TOP", Impl.BrainpoolP256r1.hcomb2.getD 21 [])

/-- The signature's configuration: `brainpoolp256r1`, with the comb's tables
declared (`gtab` and `gtop`, which `Cfg.combConsts` lists). -/
def brainpoolp256r1S : Cfg := { brainpoolp256r1 with gtab := some brainpoolp256r1Comb, gtop := some brainpoolp256r1Top }

/-- `brainpoolp256r1` and `brainpoolp256r1S` as emitted, with the products in
functions. -/
def brainpoolp256r1F : Cfg := { brainpoolp256r1 with fns := some "brainpoolp256r1" }
def brainpoolp256r1SF : Cfg := { brainpoolp256r1S with fns := some "brainpoolp256r1" }

/-- `vg_brainpoolp256r1_comb_g`'s call, its products calls of `vg_brainpoolp256r1_mul_p`. -/
def brainpoolp256r1CombG : Prog isa := brainpoolp256r1SF.gMulGTC brainpoolp256r1Comb 2 2 brainpoolp256r1Top.1

/-- `vg_ecdsa_brainpoolp256r1_sign`, its `[k]G` by the bits of `k + c₀` (`Cfg.hPrepT`) and
the comb (`Cfg.signGW`), with its products in functions. -/
def signBrainpoolP256r1 : Prog isa :=
  brainpoolp256r1SF.signGW (.seq (brainpoolp256r1SF.hPrepT brainpoolp256r1Comb 2 2 (brainpoolp256r1SF.sl K))
    brainpoolp256r1CombG)

/-- `signBrainpoolP256r1`, its repeated code shared. -/
def signBrainpoolP256r1S : Prog isa := signBrainpoolP256r1.shareBrainpoolP256r1

end VG.Impl.Ecdsa.X86_64
