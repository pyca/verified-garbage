module

public import VerifiedGarbage.Impl.Ecdsa.Verify.AArch64
public import VerifiedGarbage.Impl.Ecdsa.Verify.AArch64.Sum

/-!
# Joint radix-four ECDSA verification on AArch64, with the table built through pointers

The verification scalars are public. A table of the fifteen nonzero digit pairs
`[i]G + [j]Q`, `0 ≤ i,j < 4`, permits one shared chain of `64 n` doublings and
at most `32 n` additions, instead of two complete double-and-add ladders. The
complete general RCB formulas handle equal and opposite points and infinity.
Neither secret-scalar multiplication nor signing uses this public lookup.

These are the programs `Proof/Ecdsa/Verify/AArch64/JointAll.lean` proves for
every configuration with its table built through pointers its counter selects
(`JointKit.build`), stated here for a curve's configuration `c`, so that
a curve's verification is `verify c` (brainpoolP224r1's). The two bit tables
occupy bytes 2944 to `2944 + 128 n`; the fifteen projective triples
`5280` to `5280 + 360 n`. All arithmetic uses the existing low slots, so a
helper call never overlaps the lookup tables.
-/

@[expose] public section

namespace VG.Impl.Ecdsa.Verify.AArch64.JointTable

open VG VG.AArch64 VG.Impl.Mont.AArch64 VG.Impl.Weierstrass VG.Impl.Weierstrass.AArch64
open VG.Impl.Ecdsa.AArch64
open VG.Impl.Ecdh.AArch64 (PX PY)
open VG.Impl.Ecdsa.Verify.AArch64 (U V UX UY UZ)

variable (c : Ecdsa.AArch64.Cfg)

abbrev resultPt : Pt := c.pt RX RY RZ
abbrev entry : Pt := c.pt UX UY UZ
/-- The table of `u`'s bits, a byte each. -/
abbrev bitsU : Nat := 2944
/-- The table of `v`'s bits. -/
abbrev bitsV : Nat := 2944 + 64 * c.n
/-- The fifteen projective triples. -/
abbrev tableAt : Nat := 5280

/-- Digit pair `i + 4j`, numbered from one. There is no stored zero entry. -/
def tablePt (d : Nat) : Pt :=
  ⟨tableAt + 24 * c.n * (d-1),tableAt + 24 * c.n * (d-1) + 8 * c.n,tableAt + 24 * c.n * (d-1) + 16 * c.n⟩

def infinity : List Instr :=
  setConst c.n (resultPt c).x 0 ++ setConst c.n (resultPt c).y (c.mont 1) ++ setConst c.n (resultPt c).z 0

def affineEntry (x y : Nat) : List Instr :=
  copy c.n (entry c).x (c.sl x) ++ copy c.n (entry c).y (c.sl y) ++ copy c.n (entry c).z (c.sl ONEP)

def addPoints : Prog isa := GeneralSum.sum c

def double : Prog isa := .seq (.block (copyPt c.n (entry c) (resultPt c))) (addPoints c)

/-- The digit pair `u[2j:2j+2] + 4 v[2j:2j+2]` in `x2`. -/
def digit : List Instr :=
  [.lsl .x .x16 .x19 1,.add .x .x16 .x0 .x16] ++
  hornerBits bitsU 2 ++ [.addImm .x .x6 .x2 0] ++ hornerBits (bitsV c) 2 ++
  [.lsl .x .x2 .x2 2,.add .x .x2 .x2 .x6]

/-- Copy `n` words from the selected entry pointer into a coordinate. -/
def copyFrom : Nat → Nat → Nat → List Instr
  | 0, _, _ => []
  | n+1, dst, src => [.ldr .x .x4 .x16 src,st .x4 dst] ++ copyFrom n (dst+8) (src+8)

/-- Load a nonzero public digit pair into the addition's three input slots. -/
def fetchHead : List Instr :=
  [.subImm .x .x2 .x2 1,.movz .x .x17 (BitVec.ofNat 16 (24 * c.n)) 0,.mul .x .x2 .x2 .x17,
   .movz .x .x16 tableAt 0,.add .x .x16 .x0 .x16,.add .x .x16 .x16 .x2]

def fetch : List Instr :=
  fetchHead c ++ copyFrom c.n (entry c).x 0 ++ copyFrom c.n (entry c).y (8 * c.n) ++
    copyFrom c.n (entry c).z (16 * c.n)

def digitTail : Prog isa :=
  .ite (.zero .x .x2) (.block []) (.seq (.block (fetch c)) (addPoints c))

def addDigit : Prog isa := .seq (.block (digit c)) (digitTail c)

/-- A round to its digit pair: what the lookup's trace depends on. -/
def stepFront : Prog isa :=
  .seq (.block [decCounter]) (.seq (double c) (.seq (double c) (.block (digit c))))

def step : Prog isa :=
  .seq (.block [decCounter]) (.seq (double c) (.seq (double c) (addDigit c)))

def prepare : Prog isa :=
  .seq (bits (c.sl U) bitsU (8 * c.n)) <|
  .seq (bits (c.sl V) (bitsV c) (8 * c.n))
    (.block (setConst c.n (c.sl EXPP) (c.mont (3 * c.C.b))))

/-- `x2 = k - x19`: the number of a table entry, from the build's counter. -/
def indexFrom (k : Nat) : List Instr := [.movz .x .x2 (BitVec.ofNat 16 k) 0,.sub .x .x2 .x2 .x19]

/-- Copy `n` words of a coordinate to the entry the pointer `x16` selects. -/
def copyTo : Nat → Nat → Nat → List Instr
  | 0, _, _ => []
  | n+1, dst, src => [ld .x4 src,.str .x .x4 .x16 dst] ++ copyTo n (dst+8) (src+8)

/-- The entry numbered `k - x19` into the result, or the point at infinity
for number zero. -/
def previousEntry (k : Nat) : Prog isa :=
  .seq (.block (indexFrom k)) (.ite (.zero .x .x2) (.block (infinity c))
    (.block (fetchHead c ++ copyFrom c.n (resultPt c).x 0 ++ copyFrom c.n (resultPt c).y (8 * c.n) ++ copyFrom c.n (resultPt c).z (16 * c.n))))

/-- `x2 = (x19 & 3) ^ 3`: zero exactly when the entry `15 - x19` starts a row. -/
def rowTest : List Instr :=
  [.movz .x .x5 3 0,.logic .and .x .x2 .x19 .x5,.logic .eor .x .x2 .x2 .x5]

/-- The result into the entry numbered `15 - x19`. -/
def storeEntry : List Instr :=
  indexFrom 15 ++ fetchHead c ++ copyTo c.n 0 (resultPt c).x ++ copyTo c.n (8 * c.n) (resultPt c).y ++ copyTo c.n (16 * c.n) (resultPt c).z

/-- Entry `d = 15 - x19`, with `x19` counting down from fifteen: the previous
entry plus `G`, or the previous row's first entry plus `Q` (the point at
infinity for the first entry of the first two rows), through pointers the
counter selects, so that one complete addition serves all fifteen entries. -/
def buildStep : Prog isa :=
  .seq (.block (decCounter :: rowTest)) <|
  .seq (.ite (.zero .x .x2)
    (.seq (previousEntry c 11) (.block (affineEntry c PX PY)))
    (.seq (previousEntry c 14) (.block (affineEntry c GX GY)))) <|
  .seq (addPoints c) (.block (storeEntry c))

/-- The table's fifteen entries, in order. -/
def build : Prog isa := .seq (.block [.movz .x .x19 15 0]) (.loop (buildStep c) (.nonzero .x .x19))

/-- The bit tables, the table of digit pairs, `R = O`, and the counter:
`32 n` rounds. -/
def setup : Prog isa :=
  .seq (prepare c) <| .seq (build c)
    (.block (infinity c ++ [.movz .x .x19 (BitVec.ofNat 16 (32 * c.n)) 0]))

def points : Prog isa := .seq (setup c) (.loop (step c) (.nonzero .x .x19))

/-- The verification around `pointCode`, which leaves `[u]G + [v]Q` in `R`. -/
def verifyWithPoints (pointCode : Prog isa) : Prog isa :=
  .seq (.block (Cfg.args c)) <|
  .seq (Ecdh.AArch64.Cfg.prefixWith c (some D)) <|
  .seq (.block (Cfg.loadS c)) <|
  .seq (.block (Ecdh.AArch64.Cfg.peer c)) <|
  .seq (Ecdh.AArch64.Cfg.validate c) <|
  .seq (Cfg.scalars c) <| .seq c.nPow <|
  .seq (Cfg.uv c) <| .seq pointCode (Cfg.tail c)

def verify : Prog isa := verifyWithPoints c (points c)

end VG.Impl.Ecdsa.Verify.AArch64.JointTable
