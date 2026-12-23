module

public import VerifiedGarbage.Impl.Fe48.X86_64.Lanes

/-!
# Programs of slots: products, squares and looped sums of field elements in vectors of four

A program here is a list of steps on slots of the working space, each slot a vector of four field elements in 8
limbs (`Step`): the product of two slots into a third, the square of one, or a linear combination of up to three
slots' lanes into a fourth (`Sum`), computed a limb at a time by a loop. `Step.code` is the code; what it computes, and
the checks of a program, are in `Proof/Fe48/X86_64/LinLoop.lean`, whose program steps (`PStep`) are these.

Nothing here is trusted or proved.
-/

@[expose] public section

namespace VG.Impl.Fe48.X86_64.SlotProg

open VG VG.X86_64
open VG.Impl.Rsa.X86_64.CrtIfma (at_ vreg)

/-- A term of a lane's combination: `c` times lane `j` of input `i`, subtracted if `s`. -/
structure Tm where
  i : Nat
  j : Nat
  c : Nat
  s : Bool
  deriving Repr, DecidableEq, Inhabited

/-- A looped sum: the inputs' slots, the output's, the register of a limb's combination, each lane's terms, the code
of a limb's combination, and the inputs' bounds. -/
structure Sum where
  ins : List Nat
  out : Nat
  r : Nat
  spec : List (List Tm)
  is : List Instr
  ub : List Nat
  deriving Inhabited

/-- A step: the product of slots `a` and `b` into `o`, the square of `a` into `o`, or a looped sum. -/
inductive Step where
  | mul (a b o : Nat)
  | sqr (a o : Nat)
  | sum (c : Sum)
  deriving Inhabited

/-- The offset of place `p` (slots from place 32 on). -/
def poff (al p : Nat) : Nat := al + 32 * (p - 32)

/-- `n` limbs loaded through `r` into the registers from `b` on. -/
def ldV (r : Reg) (b n : Nat) : List Instr := (List.range n).map fun j => .evLoad (vreg (b + j)) (at_ r (32 * j))

/-- `n` limbs stored through `r` from the registers from `b` on. -/
def stV (r : Reg) (b n : Nat) : List Instr := (List.range n).map fun j => .evStore (at_ r (32 * j)) (vreg (b + j))

/-- `r := rdi + o` for each `(r, o)`. -/
def ptrs (l : List (Reg × Nat)) : List Instr :=
  l.flatMap fun e => [.mov e.1 (.reg .rdi), .alu .add e.1 (.imm (BitVec.ofNat 32 e.2))]

/-- Each register `r += 32`. -/
def incs (l : List Reg) : List Instr := l.map fun r => .alu .add r (.imm (BitVec.ofNat 32 32))

/-- One pass of the loop: the combination, its store, the pointers advanced, the count decreased. -/
def passCode (ps : List Reg) (o : Reg) (r : Nat) (is : List Instr) : List Instr :=
  is ++ stV o r 1 ++ incs (o :: ps) ++ [.alu .sub .rax (.imm (BitVec.ofNat 32 1))]

/-- The loop over the eight limbs (`rax` counts them down). -/
def loopCode (ps : List Reg) (o : Reg) (r : Nat) (is : List Instr) : Prog isa :=
  .loop (.block (passCode ps o r is)) .ne

/-- The pointers to a sum's inputs, and to a product's factors and result. -/
def sumPs : List Reg := [.rbx, .rdx, .rcx]

def Sum.pi (c : Sum) : List Reg := sumPs.take c.ins.length

def Sum.pts (al pS : Nat) (c : Sum) : List (Reg × Nat) :=
  (c.pi ++ [Reg.r8]).zip ((c.ins ++ [c.out]).map fun a => poff al (pS + 8 * a))

/-- A sum's loop, its count set, from its pointers. -/
def Sum.body (c : Sum) : Prog isa :=
  .seq (.block [.mov32 .rax (.imm (BitVec.ofNat 32 8))]) (loopCode c.pi .r8 c.r c.is)

def Sum.code (al pS : Nat) (c : Sum) : Prog isa :=
  .seq (.block (ptrs (c.pts al pS))) c.body

/-- A step's code, with the squares' and the products' code `sq` and `ml`. -/
def Step.code (al pS : Nat) (sq ml : List Instr) : Step → Prog isa
  | .sum c => c.code al pS
  | .mul a b o =>
    .seq (.block (ptrs (sumPs.zip ([a, b, o].map fun a => poff al (pS + 8 * a)))))
      (.seq (.block (ldV .rbx 0 8)) (.seq (.block (ldV .rdx 8 8)) (.seq (.block ml) (.block (stV .rcx 0 8)))))
  | .sqr a o =>
    .seq (.block (ptrs (sumPs.zip ([a, o].map fun a => poff al (pS + 8 * a)))))
      (.seq (.block (ldV .rbx 0 8)) (.seq (.block sq) (.block (stV .rdx 0 8))))

/-- `Step.code`, with the squares and the products as programs (calls of functions of their own), and each sum's
loop as `sumP` makes it (`Sum.body`, or a call of it). -/
def Step.codeP (al pS : Nat) (sqP mlP : Prog isa) (sumP : Sum → Prog isa) : Step → Prog isa
  | .sum c => .seq (.block (ptrs (c.pts al pS))) (sumP c)
  | .mul a b o =>
    .seq (.block (ptrs (sumPs.zip ([a, b, o].map fun a => poff al (pS + 8 * a)))))
      (.seq (.block (ldV .rbx 0 8)) (.seq (.block (ldV .rdx 8 8)) (.seq mlP (.block (stV .rcx 0 8)))))
  | .sqr a o =>
    .seq (.block (ptrs (sumPs.zip ([a, o].map fun a => poff al (pS + 8 * a)))))
      (.seq (.block (ldV .rbx 0 8)) (.seq sqP (.block (stV .rdx 0 8))))

/-- `n` limbs loaded through `r` into the high halves of the `zmm` registers from `b` on. -/
def insV (r : Reg) (b n : Nat) : List Instr :=
  (List.range n).map fun j => .e5InsertLoad (vreg (b + j)) (vreg (b + j)) (at_ r (32 * j)) 1

/-- `n` limbs stored through `r` from the high halves of the `zmm` registers from `b` on. -/
def extV (r : Reg) (b n : Nat) : List Instr := (List.range n).map fun j => .e5ExtractStore (at_ r (32 * j)) (vreg (b + j)) 1

/-- A product's factors and result (a square's factor twice). -/
def Step.ops : Step → Nat × Nat × Nat
  | .mul a b o => (a, b, o)
  | .sqr a o => (a, a, o)
  | .sum c => (0, 0, c.out)

/-- Two products at once, one in each half of the `zmm` registers, with the code `mz` of a product in each half,
given the pointers to their factors (`rbx`, `rdx` for the first, `rcx`, `r8` for the second) and to their results
(`rax`, `r12`): the factors loaded (the first product's into the low halves, the second's into the high ones), then the
products, then the results stored. The comb calls it as a function of its own. -/
def pairBody (mz : List Instr) : List Instr :=
  ldV .rbx 0 8 ++ ldV .rdx 8 8 ++ insV .rcx 0 8 ++ insV .r8 8 8 ++ mz ++ extV .r12 0 8 ++ stV .rax 0 8

/-- The pointers of `pairBody` to the slots: the first product's factors `a` and `b` and result `o`, the second's `a'`,
`b'` and `o'`. -/
def pairPtrs (al pS : Nat) (a b o a' b' o' : Nat) : List (Reg × Nat) :=
  [Reg.rbx, .rdx, .rcx, .r8, .rax, .r12].zip ([a, b, a', b', o, o'].map fun a => poff al (pS + 8 * a))

/-- Two products at once, of slots `a` and `b` into `o` and of `a'` and `b'` into `o'`, by the code `pz` of
`pairBody` (inline, or a call of it). -/
def pairC (al pS : Nat) (pz : Prog isa) (a b o a' b' o' : Nat) : Prog isa :=
  .seq (.block (ptrs (pairPtrs al pS a b o a' b' o'))) pz

/-- `pairC` of two steps, each a product or a square. -/
def pairCode (al pS : Nat) (mz : Prog isa) (x y : Step) : Prog isa :=
  pairC al pS mz x.ops.1 x.ops.2.1 x.ops.2.2 y.ops.1 y.ops.2.1 y.ops.2.2

def progCode (al pS : Nat) (sq ml : List Instr) : List Step → Prog isa
  | [] => .block []
  | [c] => c.code al pS sq ml
  | c :: l => .seq (c.code al pS sq ml) (progCode al pS sq ml l)

end VG.Impl.Fe48.X86_64.SlotProg
