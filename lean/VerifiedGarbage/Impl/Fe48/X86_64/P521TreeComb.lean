module

public import VerifiedGarbage.Impl.Fe48.X86_64.P521HComb
public import VerifiedGarbage.Impl.Fe48.X86_64.P384LanesK

/-!
# P-521 on x86-64 with AVX512_IFMA: the four-lane products' constants

Where the comb's four-lane products read their constants (`P521K.kwordsK`) in the 24 KiB working space, and the
pointer to them (`setR10`).
-/

@[expose] public section

namespace VG.Impl.Fe48.X86_64.P521Tree

open VG VG.X86_64
open VG.Impl.Rsa.X86_64.CrtIfma (at_)
open VG.Impl.Mont (Mod)
open VG.Impl.Weierstrass.X86_64 (setConst)
open VG.Impl.Fe48.X86_64.Comb (xr)
open VG.Impl.Fe48.X86_64.P521.Comb (KC)

/-- Where the trees' products read their constants (`P521K.kwordsK`), past their slots. -/
def KT : Nat := 24096

/-- `r10` at the constants at `d`. -/
def setR10 (d : Nat) : List Instr := [.mov .r10 (.reg .rdi), .alu .add .r10 (.imm (BitVec.ofNat 32 d))]

end VG.Impl.Fe48.X86_64.P521Tree
