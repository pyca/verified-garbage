module

public import VerifiedGarbage.Impl.MlDsa.AArch64.Optimized.MaskThree
public import VerifiedGarbage.Impl.MlDsa.AArch64.Optimized.ResidentRejParser
public import VerifiedGarbage.Impl.MlDsa.AArch64.Optimized.Resident
public import VerifiedGarbage.Impl.MlDsa.AArch64.Sample.RejNtt4
public import VerifiedGarbage.Impl.Sha3.AArch64.Hybrid.X3Call

/-!
# ML-DSA on AArch64: two polynomials of the matrix beside a hash

`rejNTT2Absorb (seeds = x0, a = x1, scratch = x2, blocks = x3, n = x4) -> w0` squeezes
five blocks of SHAKE128 of each of two seeds of 34 bytes, and a sixth if they do
not have the 256 coefficients each polynomial needs, while the third state of
the permutation absorbs `n` blocks of 136 bytes, 1 to 5, into the caller's state of
SHAKE256. That state is in `scratch`, at `oSt`, which is otherwise laid out as for
three polynomials (`ResidentRejThree.lean`): the third state is at 400 while blocks
are absorbed, and what is squeezed after them permutes it further, once it is back at `oSt`.
-/

@[expose] public section

namespace VG.Impl.MlDsa.AArch64.Optimized.ResidentRej.Two
open VG VG.AArch64 VG.Impl.MlDsa.AArch64.Sample
open VG.Impl.Frame.AArch64 (framed)
open VG.Impl.MlKem.AArch64 (mov)

/-- Where the caller's state is in `scratch`. -/
def oSt : Nat := 4016

/-- Copies a state from `src` to `dst`. -/
def copy25 (src dst : Reg) : List Instr :=
  (List.range 12).flatMap (fun i => [.ldp .x6 .x7 src (16*i), .stp .x6 .x7 dst (16*i)]) ++
  ([.ldr .x .x6 src 192, .str .x .x6 dst 192] : List Instr)

/-- Copies a state from `a` bytes to `b` bytes into `scratch`. -/
def moveState (a b : Nat) : List Instr :=
  ([.addImm .x .x4 .x19 a, .addImm .x .x5 .x19 b] : List Instr) ++ copy25 .x4 .x5

/-- The blocks to `x23`, their number to `x22`, and how many of five blocks are left after them to `x27`. -/
def keepArgs : List Instr := [mov .x23 .x3, mov .x22 .x4, .movz .x .x27 5 0, .sub .x .x27 .x27 .x4]

def initCounts : List Instr := ([.movz .x .x4 256 0] : List Instr) ++
  (List.range 2).map (fun k => .str .x .x4 .x19 (counts+8*k))

def start : List Instr := Rej4.pro ++ keepArgs ++ Rej4.zeroStates ++ Rej4.absorbPair 0 ++ initCounts ++
  moveState oSt 400 ++ ([.addImm .x .x24 .x19 840] : List Instr)

/-- The next block into the third state. -/
def absorb : List Instr := MaskThree.absorbThird .x23 ++ ([.addImm .x .x23 .x23 136] : List Instr)

/-- A block of the first two states, to `x24` and the same place in the other output. -/
def serialize : List Instr :=
  Impl.Sha3.AArch64.Neon.Pair.load .x19 ++ ([.addImm .x .x25 .x24 1008] : List Instr) ++
  Resident.squeeze 21 .x24 .x25 ++ ([.addImm .x .x24 .x24 168, .subImm .x .x22 .x22 1] : List Instr)

def step (sha3 : Sha3.AArch64.PairKernel) : Prog isa :=
  .seq (Impl.Sha3.AArch64.Hybrid.X3.call sha3 .x19 400 3872) (.block serialize)

/-- 0 in `x27` if neither polynomial misses coefficients. -/
def flags : List Instr := [.ldr .x .x27 .x19 counts, .ldr .x .x6 .x19 (counts+8), .logic .orr .x .x27 .x27 .x6]

def sixth (sha3 : Sha3.AArch64.PairKernel) : Prog isa :=
  .ite (.zero .x .x27) (.block [])
    (.seq (.block [.addImm .x .x24 .x19 (840+840), .movz .x .x22 1 0])
      (.seq (step sha3) (.seq (segments 0 840 56 2) (.block flags))))

/-- The function's code, but for its frame record. -/
def main (sha3 : Sha3.AArch64.PairKernel) : Prog isa :=
  .seq (.block start) (.seq (.loop (.seq (.block absorb) (step sha3)) (.nonzero .x .x22))
    (.seq (.block (moveState 400 oSt ++ ([mov .x22 .x27] : List Instr)))
    (.seq (.ite (.zero .x .x22) (.block []) (.loop (step sha3) (.nonzero .x .x22)))
    (.seq (segments 0 0 280 2) (.seq (.block flags) (.seq (sixth sha3)
    (.block (([.subImm .x .x27 .x27 1, .lsr .x .x27 .x27 63] : List Instr) ++ Rej4.epi))))))))

def rejNTT2Absorb (sha3 : Bool) : Prog isa := framed (main sha3)

end VG.Impl.MlDsa.AArch64.Optimized.ResidentRej.Two
