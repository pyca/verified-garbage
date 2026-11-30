module

public import VerifiedGarbage.Impl.Dsa.X86_64.Generate
public import VerifiedGarbage.Impl.Dsa.X86_64.Generation.GeneratorPower
public import VerifiedGarbage.Proof.Bignum.X86_64.MontSq
public import VerifiedGarbage.Proof.Framework.X86_64.CallInline

/-!
# The arithmetic of x86-64's DSA parameter generation

The domain check and the generator's exponentiation as parameter generation
calls them, which call functions of their own, with the arithmetic that they
are proven with once those calls are inlined.
-/

@[expose] public section

namespace VG.Proof.Dsa.X86_64.Generation

open VG VG.X86_64 VG.Proof.Bignum.X86_64

structure SearchArith where
  M : Mont
  Sq : MontS
  check : Prog isa
  checkOk : check.InlineOk = true
  checkIn : check.inline = Impl.Dsa.X86_64.Generate.checkParameters Sq.mm M.mm
  power : Prog isa
  powerOk : power.InlineOk = true
  powerIn : power.inline = Impl.Dsa.X86_64.Generation.generatorPower Sq.mm M.mm

end VG.Proof.Dsa.X86_64.Generation
