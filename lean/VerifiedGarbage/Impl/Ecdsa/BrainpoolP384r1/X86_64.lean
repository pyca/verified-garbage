module

public import VerifiedGarbage.Impl.Ecdsa.X86_64.CombGeneral
public import VerifiedGarbage.Impl.Mont.X86_64.PtrFn
public import VerifiedGarbage.Impl.BrainpoolP384r1.CombTable7

/-! # brainpoolP384r1 on x86-64

ECDH, verification and the public key multiply by `vg_brainpoolp384r1_mul`,
the ladder of complete additions (`Cfg.mulFn`). The signature computes `[k]G`
by the fixed-base comb of 7-bit digits from the tables of
`Impl/BrainpoolP384r1/CombTable7.lean` (checked by `Proof/BrainpoolP384r1/Comb7.lean`), its
additions the complete ones for any `a` (`Cfg.signG`): 55 additions rather
than the ladder's 384 doublings and additions. -/

@[expose] public section

namespace VG.Impl.Ecdsa.X86_64

open VG.X86_64

def brainpoolp384r1 : Cfg where
  n := 6
  C := Spec.BrainpoolP384r1.curve
  fastN := true
  windows := false
  mul := some Impl.Weierstrass.Mul.brainpoolp384r1
  mulAdd := true
  inverse := some Impl.Weierstrass.Inverse.brainpoolp384r1
  affine := true
  checkPoint := some Impl.Weierstrass.CheckPoint.brainpoolp384r1

/-- The comb's tables: `[m 2^(7j)]G` for `m = 1 … 64`, `j < 55`. -/
def brainpoolp384r1Comb : CombData :=
  { w := 7, tbl := Impl.BrainpoolP384r1.comb7, start := Impl.BrainpoolP384r1.comb7Start,
    tsym := "VG_BRAINPOOLP384R1_COMB" }

/-- The signature's configuration: `brainpoolp384r1`, with the comb's tables
declared (`gtab`, which `Cfg.combConsts` lists). -/
def brainpoolp384r1S : Cfg := { brainpoolp384r1 with gtab := some brainpoolp384r1Comb }

/-- The functions of the products modulo `p` and `n` (`Code.outline`). -/
def brainpoolp384r1Fns : List OutFn :=
  [Impl.Mont.X86_64.ptrFn "vg_brainpoolp384r1_mul_p" 6 (BitVec.ofNat 64 11128018014536910885),
    Impl.Mont.X86_64.ptrFn "vg_brainpoolp384r1_mul_n" 6 (BitVec.ofNat 64 6701036469587655571)]

/-- `brainpoolp384r1` and `brainpoolp384r1S` as emitted, with the parts that the
inversions share in functions. -/
def brainpoolp384r1F : Cfg := { brainpoolp384r1 with invParts := some "brainpoolp384r1" }
def brainpoolp384r1SF : Cfg := { brainpoolp384r1S with invParts := some "brainpoolp384r1" }

/-- `vg_brainpoolp384r1_comb_g`'s call, its additions inline. -/
def brainpoolp384r1CombG : Prog isa := .call brainpoolp384r1S.combGFn (brainpoolp384r1S.gMulG brainpoolp384r1Comb).flatCalls

/-- `vg_ecdsa_brainpoolp384r1_sign`, its `[k]G` by the comb (`Cfg.signG`), with its
products in functions. -/
def signBrainpoolP384r1 : Prog isa := (brainpoolp384r1SF.signGW brainpoolp384r1CombG).outline brainpoolp384r1Fns

end VG.Impl.Ecdsa.X86_64
