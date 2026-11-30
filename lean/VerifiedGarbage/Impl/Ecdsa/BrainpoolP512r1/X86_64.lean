module

public import VerifiedGarbage.Impl.Ecdsa.X86_64.CombGeneral
public import VerifiedGarbage.Impl.Mont.X86_64.PtrFn
public import VerifiedGarbage.Impl.BrainpoolP512r1.CombTable7

/-! # brainpoolP512r1 on x86-64

ECDH, verification and the public key multiply by `vg_brainpoolp512r1_mul`,
the ladder of complete additions (`Cfg.mulFn`). The signature computes `[k]G`
by the fixed-base comb of 7-bit digits from the tables of
`Impl/BrainpoolP512r1/CombTable7.lean` (`Proof/BrainpoolP512r1/Comb7.lean`
checks them), its additions the complete ones for any `a` (`Cfg.signG`): 74
additions rather than the ladder's 512 doublings and additions. -/

@[expose] public section

namespace VG.Impl.Ecdsa.X86_64

open VG.X86_64

def brainpoolp512r1 : Cfg where
  n := 8
  C := Spec.BrainpoolP512r1.curve
  fastN := true
  windows := false
  mul := some Impl.Weierstrass.Mul.brainpoolp512r1
  mulAdd := true
  inverse := some Impl.Weierstrass.Inverse.brainpoolp512r1
  affine := true
  checkPoint := some Impl.Weierstrass.CheckPoint.brainpoolp512r1

/-- The comb's tables: `[m 2^(7j)]G` for `m = 1 … 64`, `j < 74`. -/
def brainpoolp512r1Comb : CombData :=
  { w := 7, tbl := Impl.BrainpoolP512r1.comb7, start := Impl.BrainpoolP512r1.comb7Start,
    tsym := "VG_BRAINPOOLP512R1_COMB" }

/-- The signature's configuration: `brainpoolp512r1`, with the comb's tables
declared (`gtab`, which `Cfg.combConsts` lists). -/
def brainpoolp512r1S : Cfg := { brainpoolp512r1 with gtab := some brainpoolp512r1Comb }

/-- The functions of the products modulo `p` and `n` (`Code.outline`). -/
def brainpoolp512r1Fns : List OutFn :=
  [Impl.Mont.X86_64.ptrFn "vg_brainpoolp512r1_mul_p" 8 (BitVec.ofNat 64 9483228555485245381),
    Impl.Mont.X86_64.ptrFn "vg_brainpoolp512r1_mul_n" 8 (BitVec.ofNat 64 12486603934235586599)]

/-- `brainpoolp512r1` and `brainpoolp512r1S` as emitted, with the parts that the
inversions share in functions. -/
def brainpoolp512r1F : Cfg := { brainpoolp512r1 with invParts := some "brainpoolp512r1" }
def brainpoolp512r1SF : Cfg := { brainpoolp512r1S with invParts := some "brainpoolp512r1" }

/-- `vg_brainpoolp512r1_comb_g`'s call, its additions inline. -/
def brainpoolp512r1CombG : Prog isa := .call brainpoolp512r1S.combGFn (brainpoolp512r1S.gMulG brainpoolp512r1Comb).flatCalls

/-- `vg_ecdsa_brainpoolp512r1_sign`, its `[k]G` by the comb (`Cfg.signG`), with its
products in functions. -/
def signBrainpoolP512r1 : Prog isa := (brainpoolp512r1SF.signGW brainpoolp512r1CombG).outline brainpoolp512r1Fns

end VG.Impl.Ecdsa.X86_64
