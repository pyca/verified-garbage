module

public import VerifiedGarbage.Impl.Weierstrass.X86

/-! # Fixed addition chains using the existing exponentiation slots -/

@[expose] public section

namespace VG.Impl.Weierstrass.X86
open VG.X86 VG.Impl.Mont.X86 VG.Impl.Weierstrass

inductive PowerOp where
  | save
  | squares (n : Nat)
  | mulBase
  | mulSaved
  deriving Repr

/-- Repeat squaring with a public counter, retaining the saved power, by calls of the
multiplication, whose code is `mul`. -/
def squareRunOf (P : PowCfg) (F : Impl.Weierstrass.Mont.Modulus) (mul : Prog isa) : Nat → Prog isa
  | 0 => .block []
  | n + 1 => .seq (.block [.mov .esi (.imm (BitVec.ofNat 32 (n + 1)))])
      (.loop (.seq (.block [decCounter])
        (.seq (Mont.callOp (F.fn "mul") mul P.acc P.acc P.acc) (.block [testCounter]))) .ne)

def squareRun (P : PowCfg) (F : Impl.Weierstrass.Mont.Modulus) (n : Nat) : Prog isa :=
  squareRunOf P F (Mont.mulFn F.k F.m) n

def powerOpOf (P : PowCfg) (F : Impl.Weierstrass.Mont.Modulus) (mul : Prog isa) : PowerOp → Prog isa
  | .save => .block (copy (2 * P.M.n) P.tmp P.acc)
  | .squares n => squareRunOf P F mul n
  | .mulBase => Mont.callOp (F.fn "mul") mul P.acc P.acc P.base
  | .mulSaved => Mont.callOp (F.fn "mul") mul P.acc P.acc P.tmp

def powerOp (P : PowCfg) (F : Impl.Weierstrass.Mont.Modulus) (op : PowerOp) : Prog isa :=
  powerOpOf P F (Mont.mulFn F.k F.m) op

def powerChainOf (P : PowCfg) (F : Impl.Weierstrass.Mont.Modulus) (mul : Prog isa) : List PowerOp → Prog isa
  | [] => .block []
  | op :: ops => .seq (powerOpOf P F mul op) (powerChainOf P F mul ops)

/-- The operations, one after the other: the code of the multiplication they call is
computed once. -/
def powerChain (P : PowCfg) (F : Impl.Weierstrass.Mont.Modulus) (ops : List PowerOp) : Prog isa :=
  powerChainOf P F (Mont.mulFn F.k F.m) ops

/-- `[acc] = [base]^e` for the exponent `e` that the chain `ops` reaches from
`(1, 1)`: the accumulator and the saved power start as the base. -/
def chainPower (P : PowCfg) (F : Impl.Weierstrass.Mont.Modulus) (ops : List PowerOp) : Prog isa :=
  .seq (.block (copy (2 * P.M.n) P.acc P.base ++ copy (2 * P.M.n) P.tmp P.base))
    (powerChain P F ops)

end VG.Impl.Weierstrass.X86
