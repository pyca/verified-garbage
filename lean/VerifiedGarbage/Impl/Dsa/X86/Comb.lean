module

public import VerifiedGarbage.Impl.Dsa.X86.Pow
public import VerifiedGarbage.Impl.Dsa.X86.CombSetup
public import VerifiedGarbage.Impl.Mont.X86.CombPower
public import VerifiedGarbage.Impl.Mont.X86.RepeatSquares
public import VerifiedGarbage.Impl.Dsa.HelperLayout

/-! Per-call DSA comb storage and callable helpers. The table algorithms and
Montgomery arithmetic are shared; only the keygen scratch placement is DSA-specific. -/

@[expose] public section
namespace VG.Impl.Dsa.X86.Comb
open VG VG.X86 VG.Impl.Mont.X86 VG.Impl.Mont.X86.Dynamic

/-- Disjoint from the arithmetic workspace, packed domain and sampled scalar. -/
def context (n : Nat) : Nat := if n == 16 then 9216 else 16384

def layout (n e : Nat) : Impl.Dsa.FixedBaseComb.Layout :=
  { Pow.layout n e with context := context n, size := context n + 34*8*n }

/-- Six Montgomery squares turn `2^(65 n) mod m` (`seed`) into `R² mod m`:
each doubles the exponent above the radix `2^(64 n)`. The loop shares one
call of `vg_rsa_mont_mul_at` (`Pow.mul`). -/
def setupSquares (n : Nat) : Prog isa :=
  .seq (.block [.mov .esi (.imm 6)]) (.loop (squareStepWith (Pow.mul n 4 4 4)) .ne)

def setup (n : Nat) : Prog isa := .seq (seed n) (setupSquares n)

/-- Every Montgomery product of the comb is a call of `vg_rsa_mont_mul_at`
(`Pow.mul`). -/
def core (prepare : Bool) (n e : Nat) : Prog isa :=
  .seq (if prepare then .seq (setup n) (Mont.X86.Comb.combBuild (Pow.mul n) n e (context n))
    else contextStart n)
    (Mont.X86.Comb.combPower (Pow.mul n) n e (context n) prepare)

def body (prepare : Bool) (n e : Nat) : Prog isa :=
  .seq (.block Pow.save) (.seq (core prepare n e) (.block Pow.restore))

def name (prepare : Bool) (n e : Nat) : String :=
  if prepare then s!"vg_dsa_comb_prepare_{(layout n e).n}_{(layout n e).e}"
  else s!"vg_dsa_comb_pow_{(layout n e).n}_{(layout n e).e}"

def call (prepare : Bool) (n e : Nat) : Prog isa :=
  .seq (.block [.mov .eax (.imm (BitVec.ofNat 32 ((layout n e).size / 8)))])
    (.frame (.push [.eax, .edi]) (.call (name prepare n e) (body prepare n e)) (.pop .eax 2))

end VG.Impl.Dsa.X86.Comb
