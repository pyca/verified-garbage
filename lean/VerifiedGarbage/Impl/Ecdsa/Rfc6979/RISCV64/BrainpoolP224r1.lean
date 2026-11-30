module

public import VerifiedGarbage.Impl.Ecdsa.Rfc6979.RISCV64.Fn
public import VerifiedGarbage.Impl.Ecdsa.BrainpoolP224r1.RISCV64
public import VerifiedGarbage.Impl.Ecdsa.BrainpoolP224r1.RISCV64.Ecdsa

/-! # Deterministic ECDSA (RFC 6979) over brainpoolP224r1 on RISC-V: the function as emitted

`vg_ecdsa_brainpoolp224r1_sign`: `Fn.sign` (`Impl/Ecdsa/Rfc6979/RISCV64/Fn.lean`)
of brainpoolP224r1's configuration, in a module of its own so that the
other curves' signatures do not import this curve's code. -/

@[expose] public section

namespace VG.Impl.Ecdsa.Rfc6979.RISCV64.Fn

open VG VG.RISCV64

/-- brainpoolP224r1's configuration, with the functions `f` its table's may be. -/
def brainpoolp224r1Cfg (f : Fns) : Cfg where
  f := f
  FN := Impl.Ecdsa.RISCV64.brainpoolp224r1Order
  coreN := "vg_ecdsa_brainpoolp224r1_sign_k"
  coreC := Impl.Ecdsa.RISCV64.signBrainpoolP224r1
  tries := 128
  nw := 4
  Q := 28
  G := 28

/-- `vg_ecdsa_brainpoolp224r1_sign`, with the functions `f` its table's may be. -/
def brainpoolp224r1 (f : Fns) : Prog isa := sign (brainpoolp224r1Cfg f)

end VG.Impl.Ecdsa.Rfc6979.RISCV64.Fn
