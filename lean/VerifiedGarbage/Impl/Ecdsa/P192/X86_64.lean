module

public import VerifiedGarbage.Impl.Ecdsa.X86_64

/-! # p192 signing on x86-64, using the general complete-addition ladder -/

@[expose] public section

namespace VG.Impl.Ecdsa.X86_64

open VG.X86_64

def p192 : Cfg where
  n := 4
  C := Spec.P192.curve
  fastN := true
  windows := false
  mul := some Impl.Weierstrass.Mul.p192
  mulAdd := true
  inverse := some Impl.Weierstrass.Inverse.p192
  invShared := true
  affine := true
  -- `p = -1` modulo `2^64`, as P-256's, whose function reads the modulus.
  decFn := some "vg_p256_mul_p"
  checkPoint := some Impl.Weierstrass.CheckPoint.p192

def signP192 : Prog isa := p192.sign

end VG.Impl.Ecdsa.X86_64
