module

public import VerifiedGarbage.Impl.Ecdsa.X86_64.CombGeneral
public import VerifiedGarbage.Impl.Mont.X86_64.PtrFn
public import VerifiedGarbage.Impl.BrainpoolP224r1.CombTable7

/-! # brainpoolP224r1 on x86-64

ECDH, verification and the public key multiply by `vg_brainpoolp224r1_mul`,
the ladder of complete additions (`Cfg.mulFn`). The signature computes `[k]G`
by the fixed-base comb of 7-bit digits from the tables of
`Impl/BrainpoolP224r1/CombTable7.lean` (checked by `Proof/BrainpoolP224r1/Comb7.lean`), its
additions the complete ones for any `a` (`Cfg.signG`): 37 additions rather
than the ladder's 224 doublings and additions. -/

@[expose] public section

namespace VG.Impl.Ecdsa.X86_64

open VG.X86_64

def brainpoolp224r1 : Cfg where
  n := 4
  C := Spec.BrainpoolP224r1.curve
  fastN := true
  windows := false
  mul := some Impl.Weierstrass.Mul.brainpoolp224r1
  mulAdd := true
  inverse := some Impl.Weierstrass.Inverse.brainpoolp224r1
  affine := true
  checkPoint := some Impl.Weierstrass.CheckPoint.brainpoolp224r1

/-- The comb's tables: `[m 2^(7j)]G` for `m = 1 … 64`, `j < 37`. -/
def brainpoolp224r1Comb : CombData :=
  { w := 7, tbl := Impl.BrainpoolP224r1.comb7, start := Impl.BrainpoolP224r1.comb7Start,
    tsym := "VG_BRAINPOOLP224R1_COMB" }

/-- The signature's configuration: `brainpoolp224r1`, with the comb's tables
declared (`gtab`, which `Cfg.combConsts` lists). -/
def brainpoolp224r1S : Cfg := { brainpoolp224r1 with gtab := some brainpoolp224r1Comb }

/-- The functions of the products modulo `p` and `n` (`Code.outline`). -/
def brainpoolp224r1Fns : List OutFn :=
  [Impl.Mont.X86_64.ptrFn "vg_brainpoolp224r1_mul_p" 4 (BitVec.ofNat 64 16306726568708391169),
    Impl.Mont.X86_64.ptrFn "vg_brainpoolp224r1_mul_n" 4 (BitVec.ofNat 64 6900790575549331361)]

/-- The function whose products stay inline (`Code.outlineBut`): that of the
additions of the scalar multiplications, which calls would slow. -/
def brainpoolp224r1Keep : List String := ["vg_brainpoolp224r1_add_complete"]

/-- `brainpoolp224r1` and `brainpoolp224r1S` as emitted, with the parts that the
inversions share in functions. -/
def brainpoolp224r1F : Cfg := { brainpoolp224r1 with invParts := some "brainpoolp224r1" }
def brainpoolp224r1SF : Cfg := { brainpoolp224r1S with invParts := some "brainpoolp224r1" }

/-- `vg_brainpoolp224r1_comb_g`'s call. -/
def brainpoolp224r1CombG : Prog isa := brainpoolp224r1S.gMulGC brainpoolp224r1Comb

/-- `vg_ecdsa_brainpoolp224r1_sign`, its `[k]G` by the comb (`Cfg.signG`), with its
products in functions. -/
def signBrainpoolP224r1 : Prog isa := (brainpoolp224r1SF.signGW brainpoolp224r1CombG).outlineBut brainpoolp224r1Keep brainpoolp224r1Fns

end VG.Impl.Ecdsa.X86_64
