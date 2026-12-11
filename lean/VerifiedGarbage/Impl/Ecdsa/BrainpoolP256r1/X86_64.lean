module

public import VerifiedGarbage.Impl.Ecdsa.X86_64.CombGeneral
public import VerifiedGarbage.Impl.BrainpoolP256r1.HCombTable

/-! # brainpoolP256r1 on x86-64

ECDH and the public key multiply by `vg_brainpoolp256r1_mul`, the ladder of complete
additions (`Cfg.mulFn`). The signature computes `[k]G` by the signed comb of
19 combs of 7 teeth, 2 bits apart, from the tables of
`Impl/BrainpoolP256r1/HCombTable.lean` (`Proof/BrainpoolP256r1/HComb.lean` checks them), its
additions the complete ones for any `a` (`Cfg.signG`): 37 additions and a
doubling rather than the ladder's 256 doublings and additions. -/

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
  affine := true
  checkPoint := some Impl.Weierstrass.CheckPoint.brainpoolp256r1

/-- The signed comb's tables: for `c < 19`, `m < 64`, the entry `m` of comb `c`
(`hVal 7 2 c m`) times `P = [(n + 1) / 2]G`. -/
def brainpoolp256r1Comb : CombData :=
  { w := 7, tbl := Impl.BrainpoolP256r1.hcomb, start := (0, 0), tsym := "VG_BRAINPOOLP256R1_COMB" }

/-- The signature's configuration: `brainpoolp256r1`, with the comb's tables
declared (`gtab`, which `Cfg.combConsts` lists). -/
def brainpoolp256r1S : Cfg := { brainpoolp256r1 with gtab := some brainpoolp256r1Comb }

/-- `brainpoolp256r1` and `brainpoolp256r1S` as emitted, with the products and the
parts that the inversions share in functions. -/
def brainpoolp256r1F : Cfg := { brainpoolp256r1 with fns := some "brainpoolp256r1" }
def brainpoolp256r1SF : Cfg := { brainpoolp256r1S with fns := some "brainpoolp256r1" }

/-- `vg_brainpoolp256r1_comb_g`'s call, its additions' products inline. -/
def brainpoolp256r1CombG : Prog isa := brainpoolp256r1S.gMulGC brainpoolp256r1Comb 2

/-- `vg_ecdsa_brainpoolp256r1_sign`, its `[k]G` by the bits of `k + c₀` (`Cfg.hPrep`) and
the comb (`Cfg.signG`), with its products in functions. -/
def signBrainpoolP256r1 : Prog isa :=
  brainpoolp256r1SF.signGW (.seq (brainpoolp256r1SF.hPrep brainpoolp256r1Comb 2 (brainpoolp256r1SF.sl K)) brainpoolp256r1CombG)

end VG.Impl.Ecdsa.X86_64
