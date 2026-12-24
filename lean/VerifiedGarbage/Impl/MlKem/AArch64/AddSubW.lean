module
public import VerifiedGarbage.TCB.AArch64.Isa
import VerifiedGarbage.Impl.MlKem.AArch64.Ntt


/-!
# Sums of polynomials stored with 16 bits, on AArch64

`addW(f = x0, g = x1)`: `f[i] ← f[i] + g[i]`, sixteen coefficients at a time. The coefficients are
signed representatives, and their sums are not reduced: what reads them (the compression, the encoding)
allows for it.
-/

@[expose] public section

namespace VG.Impl.MlKem.AArch64.AddSubW
open VG VG.AArch64

def addBodyW : List Instr :=
  [.ldrq .v0 .x0 0, .ldrq .v1 .x0 16, .ldrq .v2 .x1 0, .ldrq .v3 .x1 16,
    .vop (.add .h8 .v0 .v0 .v2), .vop (.add .h8 .v1 .v1 .v3), .strq .v0 .x0 0, .strq .v1 .x0 16,
    .addImm .x .x0 .x0 32, .addImm .x .x1 .x1 32, .subImm .x .x11 .x11 1]

def addW : Prog isa :=
  .seq (.block [.movz .x .x11 16 0]) (.loop (.block addBodyW) (.nonzero .x .x11))

end VG.Impl.MlKem.AArch64.AddSubW
