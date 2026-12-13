module

public import VerifiedGarbage.Impl.Weierstrass.Arm.LadderP
import VerifiedGarbage.Impl.Weierstrass.TCombWords

/-! Fixed-base signed comb using the same tables and scalar decomposition as P-256.
The table address depends only on the public row counter. Every row entry is scanned.
-/

@[expose] public section
namespace VG.Impl.Weierstrass.Arm
open VG VG.Arm VG.Impl.Weierstrass VG.Impl.Mont.Arm
open Point

structure TCombCfg where
 L : LadderCfg
 F : Impl.Weierstrass.Mont.Modulus
 w : Nat
 J : Nat
 tsym : String
 start : Nat × Nat
 one : Nat
 zero : Nat
 neg : Nat
 /-- Whether the point functions and the subtraction called are the `_umaal` variants. -/
 u : Bool := false
 /-- Where the entry is selected to: the point functions' `Q`, for curves
 whose coordinates fit them, else three slots of the inlined addition
 (`Impl/Weierstrass/Arm/TCombI.lean`). -/
 qBase : Nat := Impl.Weierstrass.Point.qAt L.M.n
 /-- Whether the one-accumulator combs keep their accumulator in XYZZ
 coordinates (`Impl/Weierstrass/XyzzIP.lean`), its `ZZZ` in a slot of its own,
 rather than in Jacobian ones. -/
 xyzz : Bool := false
 /-- Whether the scan of a row selects the entry into registers (`scan`), six
 words at a time, rather than into `Q` in memory a word at a time (`scanM`). -/
 rsel : Bool := false

namespace TCombCfg
variable (K : TCombCfg)
def H : Nat := 2^(K.w-1)
def P : Pt := ptAt K.L.M.n (Impl.Weierstrass.Point.pAt K.L.M.n)
def Q : Pt := ptAt K.L.M.n K.qBase
def O : Pt := ptAt K.L.M.n (Impl.Weierstrass.Point.oAt K.L.M.n)
/-- The same Horner decoding used by the other comb backends. -/
def hornerAt : Nat → Nat → List Instr
 | _, 0 => [.mov .r9 (.imm 0)]
 | d, k+1 => hornerAt (d+1) k ++ [.dp .add .r9 .r9 (.reg .r9),
      .ldrb .r5 .r4 (K.L.bits%4096+d), .dp .add .r9 .r9 (.reg .r5)]

def horner (k : Nat) : List Instr := K.hornerAt 0 k

def topBits : Nat := K.L.nbits - K.w*(K.J-1)
def lastTest : List Instr := [.cmp .r11 (.imm (BitVec.ofNat 32 (K.J-1)))]
def magnitude : List Instr :=
 [.dp .sub .r9 .r9 (.imm (BitVec.ofNat 32 K.H)),
  .mov .r4 (.shifted .r9 .lsr 31), .mov .r5 (.imm 0),
  .dp .sub .r4 .r5 (.reg .r4), .dp .eor .r9 .r9 (.reg .r4), .dp .sub .r9 .r9 (.reg .r4)]

/-- Public window address, shared by digit and sign decoding. -/
def windowIndex : List Instr :=
 [.mov .r4 (.imm (BitVec.ofNat 32 K.w)), .mul .r4 .r4 .r11,
  .dp .add .r4 wb (.reg .r4)] ++ far .r4 K.L.bits

def digit : Prog isa :=
 .seq (.block K.windowIndex) <|
 .seq (.block K.lastTest) <|
 .seq (.ite .eq (.block (K.horner K.topBits)) (.block (K.horner K.w))) (.block K.magnitude)

def eqMask (index : Op2) : List Instr :=
 [.dp .eor .r10 .r9 index, .dp .sub .r10 .r10 (.imm 1),
  .mov .r10 (.shifted .r10 .lsr 31), .mov .r5 (.imm 0), .dp .sub .r10 .r5 (.reg .r10)]

def selectWord (i : Nat) : List Instr :=
 [.ldr .r4 wb (K.Q.x+4*i), .ldr .r5 .r8 (4*i),
  .dp .eor .r5 .r5 (.reg .r4), .dp .and .r5 .r5 (.reg .r10),
  .dp .eor .r4 .r4 (.reg .r5), .str .r4 wb (K.Q.x+4*i)]
def selectBody : List Instr := eqMask (.reg .r7) ++
 (List.range (4*K.L.M.n)).flatMap (K.selectWord) ++
 [.dp .add .r8 .r8 (.imm (BitVec.ofNat 32 (16*K.L.M.n))),
  .dp .add .r7 .r7 (.imm 1), .cmp .r7 (.imm (BitVec.ofNat 32 (K.H+1)))]

/-- The row at `r8` scanned for entry `r9` into `Q` in memory: `Q.x = Q.y = 0`,
then for each entry each word of `Q` kept or replaced by the entry's under the
mask `[r9 = r7]`. -/
def scanM : Prog isa :=
 .seq (.block (setConst K.L.M.n K.Q.x 0 ++ setConst K.L.M.n K.Q.y 0 ++ [.mov .r7 (.imm 1)]))
  (.loop (.block K.selectBody) .ne)

/-- The registers the scan accumulates a chunk of an entry's words in. -/
def accReg : Nat → Reg
  | 0 => .r0 | 1 => .r1 | 2 => .r2 | 3 => .r3 | 4 => .r4 | _ => .r6

/-- The number of words of chunk `c` of an entry of `W` words: six, the last fewer. -/
def chunkLen (W c : Nat) : Nat := min 6 (W - 6 * c)

/-- The chunks of an entry of `W` words. -/
def nChunks (W : Nat) : Nat := (W + 5) / 6

/-- The `k` accumulators zero, and `r7 = 1`. -/
def chunkInit (k : Nat) : List Instr :=
  (List.range k).map (fun x => .mov (accReg x) (.imm 0)) ++ [.mov .r7 (.imm 1)]

/-- Entry `r7` of the row at `r8`: the mask `r10 = 1` if `r9 = r7`, else `0`,
and accumulator `x` plus `r10` times word `o + x` of the entry, for `x < k`; then
the next entry. -/
def chunkBody (o k : Nat) : List Instr :=
  [.dp .eor .r10 .r9 (.reg .r7), .dp .sub .r10 .r10 (.imm 1), .mov .r10 (.shifted .r10 .lsr 31)] ++
  (List.range k).flatMap (fun x => [.ldr .r5 .r8 (4 * (o + x)), .mla (accReg x) .r5 .r10 (accReg x)]) ++
  [.dp .add .r8 .r8 (.imm (BitVec.ofNat 32 (16 * K.L.M.n))),
   .dp .add .r7 .r7 (.imm 1), .cmp .r7 (.imm (BitVec.ofNat 32 (K.H + 1)))]

/-- `r8` back to the row, and the `k` accumulators to words `o …` of `Q`. -/
def chunkDone (o k : Nat) : List Instr :=
  [.dp .sub .r8 .r8 (.imm (BitVec.ofNat 32 (16 * K.L.M.n * K.H)))] ++
  (List.range k).map (fun x => .str (accReg x) wb (K.Q.x + 4 * (o + x)))

/-- Chunk `c` of the entry's words: the row scanned once. -/
def scanChunk (c : Nat) : Prog isa :=
  let k := chunkLen (4 * K.L.M.n) c
  .seq (.block (chunkInit k)) <|
  .seq (.loop (.block (K.chunkBody (6 * c) k)) .ne) (.block (K.chunkDone (6 * c) k))

/-- Chunks `c, c + 1, …` up to `nChunks`. -/
def scanFrom : Nat → Nat → Prog isa
  | _, 0 => .block []
  | c, m + 1 => .seq (K.scanChunk c) (scanFrom (c + 1) m)

/-- The row at `r8` scanned for entry `r9` (`1 ≤ r9 ≤ H`, else none), its words
to `Q.x` and `Q.y`, in chunks of six registers. Every entry of the row is read
for every chunk, whatever `r9` is. -/
def scan : Prog isa := K.scanFrom 0 (nChunks (4 * K.L.M.n))

/-- The configuration's scan: `scan` with `rsel`, else `scanM`. -/
def scanSel : Prog isa := cond K.rsel K.scan K.scanM

def selectSetup : List Instr :=
 [.adrSym .r8 K.tsym, .mov .r4 (.imm (BitVec.ofNat 32 (16*K.L.M.n*K.H))),
   .mul .r4 .r4 .r11, .dp .add .r8 .r8 (.reg .r4)]

def selectTail : List Instr :=
 setConst K.L.M.n K.Q.z K.one ++ eqMask (.imm 0) ++
 sel (2*K.L.M.n) K.Q.y K.Q.y K.Q.z ++ sel (2*K.L.M.n) K.Q.z K.Q.z K.zero

def select : Prog isa :=
 .seq (.block K.selectSetup) (.seq K.scanSel (.block K.selectTail))

def signRead : List Instr := K.windowIndex ++
 [.ldrb .r4 .r4 (K.L.bits%4096+K.w-1), .dp .sub .r10 .r4 (.imm 1)]

def signMask : Prog isa :=
 if K.topBits<K.w then
  .seq (.block K.lastTest) (.ite .eq (.block [.movw .r10 0xffff,.movt .r10 0xffff]) (.block K.signRead))
 else .block K.signRead

/-- A selected signed table entry; arithmetic is shared with the ladder. -/
def entry : Prog isa :=
 .seq K.digit <| .seq K.select <|
 .seq (Mont.subCall K.F K.neg K.zero K.Q.y K.u) <|
 .seq K.signMask (.block (sel (2*K.L.M.n) K.Q.y K.Q.y K.neg))

/-- Add the selected entry through the existing point function. -/
def add : Prog isa :=
 .seq (.block (copyPt K.L.M.n K.P K.L.R)) <|
 .seq (ptCall K.F false false K.u) (.block (copyPt K.L.M.n K.L.R K.O))

def step : Prog isa :=
 .seq (.block [decCounter]) <| .seq K.entry <| .seq K.add (.block [testCounter])

def comb : Prog isa :=
 .seq (.block (ladderSetup K.L ++
   setConst K.L.M.n K.L.R.x K.start.1 ++ setConst K.L.M.n K.L.R.y K.start.2 ++
   setConst K.L.M.n K.L.R.z K.one ++ [.mov .r11 (.imm (BitVec.ofNat 32 K.J))]))
 (.loop K.step .ne)

end TCombCfg
end VG.Impl.Weierstrass.Arm
