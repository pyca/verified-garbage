module

public import VerifiedGarbage.Impl.MlDsa.AArch64.Optimized.ResidentRejParser
public import VerifiedGarbage.Impl.MlDsa.AArch64.Optimized.Resident
public import VerifiedGarbage.Impl.MlDsa.AArch64.Sample.RejNtt4
public import VerifiedGarbage.Impl.Sha3.AArch64.Hybrid.X3Call

/-!
# ML-DSA on AArch64: three polynomials of the matrix at a time

`rejNTT3 (seeds = x0, a = x1, scratch = x2) -> w0` squeezes five blocks of
SHAKE128 of each of three seeds of 34 bytes, which nearly always have the
256 coefficients each polynomial needs, and a sixth if they do not. `scratch`
has the first two states, interleaved, the third (at 400), the three outputs
(1008 bytes each, from 840) and the permutation's working space (at 3872).
-/

@[expose] public section

namespace VG.Impl.MlDsa.AArch64.Optimized.ResidentRej
open VG VG.AArch64 VG.Impl.MlDsa.AArch64.Sample
open VG.Impl.Sha3.AArch64 (link)

/-- The third state, absorbed into zeros at 400. -/
def absorbThird : List Instr := ([.addImm .x .x3 .x20 68] : List Instr) ++
  (List.range 4).flatMap (fun j => [.ldr .x .x6 .x3 (8*j), .str .x .x6 .x19 (400+8*j)]) ++
  Rej4.seedLast .x6 .x3 ++ ([.movz .x .x9 31 1, .add .x .x6 .x6 .x9, .str .x .x6 .x19 432,
    .movz .x .x9 0x8000 3, .str .x .x9 .x19 560] : List Instr)

def initCounts : List Instr := ([.movz .x .x4 256 0] : List Instr) ++
  (List.range 3).map (fun k => .str .x .x4 .x19 (counts+8*k))

def start : List Instr := Rej4.pro ++ Rej4.zeroStates ++ Rej4.absorbPair 0 ++ absorbThird ++ initCounts

/-- The third state's block to `x26`. -/
def copyThird : List Instr :=
  (List.range 10).flatMap (fun i => [.ldrq .v0 .x19 (400+16*i), .strq .v0 .x26 (16*i)]) ++
  ([.ldr .x .x6 .x19 560, .str .x .x6 .x26 160] : List Instr)

/-- A block of each state, to `x24` and the same place in the other two outputs. -/
def serialize : List Instr :=
  Impl.Sha3.AArch64.Neon.Pair.load .x19 ++
  ([.addImm .x .x25 .x24 1008, .addImm .x .x26 .x24 2016] : List Instr) ++
  Resident.squeeze 21 .x24 .x25 ++ copyThird ++
  ([.addImm .x .x24 .x24 168, .subImm .x .x22 .x22 1] : List Instr)

def step (sha3 : Sha3.AArch64.PairKernel) : Prog isa := .seq (Impl.Sha3.AArch64.Hybrid.X3.call sha3 .x19 400 3872) (.block serialize)

/-- `n` blocks, from `off` bytes into the outputs. -/
def squeezeN (sha3 : Sha3.AArch64.PairKernel) (off n : Nat) : Prog isa :=
  .seq (.block [.addImm .x .x24 .x19 (840+off), .movz .x .x22 (BitVec.ofNat 16 n) 0])
    (.loop (step sha3) (.nonzero .x .x22))

/-- 0 in `x27` if no polynomial misses coefficients. -/
def flags : List Instr := ([.ldr .x .x27 .x19 counts] : List Instr) ++
  (List.range 2).flatMap (fun k => [.ldr .x .x6 .x19 (counts+8*(k+1)), .logic .orr .x .x27 .x27 .x6])

def sixth (sha3 : Sha3.AArch64.PairKernel) : Prog isa :=
  .ite (.zero .x .x27) (.block [])
    (.seq (squeezeN sha3 840 1) (.seq (segments 0 840 56 3) (.block flags)))

/-- The function's code, but for its frame record. -/
def rejNTT3Main (sha3 : Sha3.AArch64.PairKernel) : Prog isa :=
  .seq (.block start) (.seq (squeezeN sha3 0 5) (.seq (segments 0 0 280 3) (.seq (.block flags) (.seq (sixth sha3)
    (.block (([.subImm .x .x27 .x27 1, .lsr .x .x27 .x27 63] : List Instr) ++ Rej4.epi))))))

def rejNTT3 (sha3 : Bool) (fr : Impl.Frame.AArch64.Frames) : Prog isa := link fr (rejNTT3Main (.of sha3 fr))

end VG.Impl.MlDsa.AArch64.Optimized.ResidentRej
