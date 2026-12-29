module

public import VerifiedGarbage.Impl.Rc2.Arm.Lookup
public import VerifiedGarbage.Impl.Rc2.Table

/-! # RC2 key expansion on ARMv7

Public lengths control the loops. `lr` holds public addresses; all
callee-saved registers are saved in the scratch buffer supplied on the stack.

Each PITABLE lookup, a call of one function (`piCall`,
`vg_rc2_pi_lookup`) from the fill, the reduction and the descending loop,
visits the whole static `VG_RC2_PITABLE`
(`Impl/Rc2/Table.lean`), its 64 words of four entries each, as 32 rows of
two words, at addresses that depend on nothing. Each row has a bit that is
1 exactly when the (secret) index is one of its eight entries; each of its
two words times that bit is added to the register of its column (`mla`),
and then the index's word of the two, and its byte of that word, are chosen
with multiplications by bits of the index. The lookups never branch on key
bytes or use them as addresses or shift amounts.
-/

@[expose] public section

namespace VG.Impl.Rc2.Arm

open VG.Arm

def saved : List Reg := [.r8, .r4, .r5, .r6, .r7, .r9, .r10, .r11, .lr]

def save (base : Reg) (offset : Nat) : List Instr :=
  saved.zipIdx |>.map fun (r, i) => .str r base (offset + 4 * i)

def restore (base : Reg) (offset : Nat) : List Instr :=
  saved.zipIdx |>.map fun (r, i) => .ldr r base (offset + 4 * i)

/-- Row `r` of PITABLE, its entries `8 r … 8 r + 7`: `r12` is 1 iff the index
in `r3` (below 256) is one of them (`(r3 ^ 8 r) - 8` is negative exactly
then), and each of the row's two words, at `r2 + 8 r` and `r2 + 8 r + 4`,
times that bit, is added to its column's register, `r9` and `r10`. -/
def piRow (r : Nat) : List Instr :=
  [.dp .eor .r12 .r3 (.imm (BitVec.ofNat 32 (8 * r))), .dp .sub .r12 .r12 (.imm 8),
   .mov .r12 (.shifted .r12 .lsr 31),
   .ldr .r7 .r2 (8 * r), .mla .r9 .r7 .r12 .r9, .ldr .r7 .r2 (8 * r + 4), .mla .r10 .r7 .r12 .r10]

/-- The index's word of the two of its row, by bit 2 of the index, then
byte `r3 & 3` of that word, shifted right by 8 if bit 0 is set and by 16 if
bit 1 is, into `r3`: each choice between `a` and `b` by a bit is
`(b - a) * bit + a`. -/
def piSelect : List Instr :=
  [.mov .r12 (.shifted .r3 .lsl 29), .mov .r12 (.shifted .r12 .lsr 31),
   .dp .sub .r10 .r10 (.reg .r9), .mla .r9 .r10 .r12 .r9,
   .dp .and .r12 .r3 (.imm 1), .mov .r10 (.shifted .r9 .lsr 8),
   .dp .sub .r10 .r10 (.reg .r9), .mla .r9 .r10 .r12 .r9,
   .mov .r12 (.shifted .r3 .lsl 30), .mov .r12 (.shifted .r12 .lsr 31), .mov .r10 (.shifted .r9 .lsr 16),
   .dp .sub .r10 .r10 (.reg .r9), .mla .r9 .r10 .r12 .r9,
   .dp .and .r3 .r9 (.imm 255)]

/-- `r3 := PITABLE[r3 & 255]`, by a visit of the whole table, the table's
address in `r2`, then a choice of the byte among the eight of the index's
row. Clobbers `r2`, `r7`, `r9`, `r10` and `r12`, and keeps `lr`, the return address of the
function it is (`piCall`). -/
def piLookup : Prog isa :=
  .block (mask .r3 8 ++ ([.adrSym .r2 piSym, imm .r9 0, imm .r10 0] : List Instr) ++
    (List.range 32).flatMap piRow ++ piSelect)

/-- A step of `vg_rc2_pi_loop`: `q` (`r0`) moves by the step `s` (`r1`),
`L[q + d]` (`d` in `r4`) into `r12`, and the flags for the choice of the
operation (`piOp`): is `s` 1? -/
def piStep : List Instr :=
  [.dp .add .r0 .r0 (.reg .r1), .dp .add .r12 .r0 (.reg .r4), .ldrb .r12 .r12 0, .cmp .r1 (.imm 1)]

/-- `r3 := prev op L[q + d]`, `prev` the previous step's result (in `r3`):
the sum if `s` is 1 (the fill), else `XOR` (the reduction and the descending
loop), chosen by a branch on the public `s`. The lookup keeps only the low
byte of the sum. -/
def piOp : Prog isa :=
  .ite .eq (.block [.dp .add .r3 .r3 (.reg .r12)]) (.block [.dp .eor .r3 .r3 (.reg .r12)])

/-- One step: `L[q + s] := PITABLE[prev op L[q + s + d]]`, the result kept in
`r3` as the next step's `prev`, and the flags of `q = e` (`e` in `r5`). -/
def piBody : Prog isa :=
  .seq (.block piStep) (.seq piOp (.seq piLookup (.block [.strb .r3 .r0 0, .cmp .r0 (.reg .r5)])))

/-- `vg_rc2_pi_loop`: `prev := L[q]`, then steps until `q = e`. It writes only
`r0`, `r2`, `r3`, `r7`, `r9`, `r10` and `r12`, and keeps `lr`, so it needs no stack. -/
def piLoop : Prog isa := .seq (.block [.ldrb .r3 .r0 0]) (.loop piBody .ne)

/-- The call of the loop, by the fill, the reduction and the descending
loop, so that key expansion holds one copy of the lookup, and makes at most
three calls. A call (`bl`) leaves an unknown value in `r12` (a linker
veneer's), which the loop sets before it reads it; the caller's return
address is in its scratch buffer (`save`). -/
def piCall : Prog isa := .call "vg_rc2_pi_loop" piLoop

def copyKey : List Instr :=
  [.dp .add .lr .r4 (.reg .r0), .ldrb .r12 .lr 0,
   .dp .add .lr .r6 (.reg .r0), .strb .r12 .lr 0,
   .dp .add .r0 .r0 (.imm 1), .cmp .r0 (.reg .r5)]

/-- The fill's arguments, for `L[i] := PITABLE[L[i - 1] + L[i - T]]`,
`i = T, …, 127` (`T` in `r0` and `r5`): `q = L + T - 1`, `d = -T`, `s = 1`
and `e = L + 127`. The loop writes `r7`, so `effective_bits` waits in `r6`:
`L` is `e - 127` (`fillRestore`). -/
def fillArgs : List Instr :=
  [.dp .add .r0 .r6 (.reg .r0), .dp .sub .r4 .r6 (.reg .r0), .dp .sub .r0 .r0 (.imm 1), imm .r1 1,
   .dp .add .r5 .r6 (.imm 127), rr .r6 .r7]

/-- `effective_bits` back in `r7`, and `L` in `r6`. -/
def fillRestore : List Instr := [rr .r7 .r6, .dp .sub .r6 .r5 (.imm 127)]

def fillCall : Prog isa := .seq (.block fillArgs) (.seq piCall (.block fillRestore))

def maskCode : Prog isa :=
  .seq (.block ([rr .r9 .r7] ++ mask .r9 3 ++ [imm .r2 255]))
    ((List.range 7).foldr (fun i rest =>
      .seq (.block [.cmp .r9 (.imm (BitVec.ofNat 32 (i + 1)))])
        (.seq (.ite .eq (.block [imm .r2 (2 ^ (i + 1) - 1)]) (.block [])) rest)) (.block []))

/-- `T8` into `r7` (`effective_bits` is no longer needed once the mask is
chosen), and `p := L + 128 - T8`, the reduced byte's address, into `r0`. -/
def reduceSetup : List Instr :=
  [.dp .add .r7 .r7 (.imm 7), .mov .r7 (.shifted .r7 .lsr 3), .dp .add .r0 .r6 (.imm 128),
   .dp .sub .r0 .r0 (.reg .r7)]

/-- `L[p] := L[p] AND TM` (`TM` in `r2`). -/
def reduceMask : List Instr := [.ldrb .r12 .r0 0, .dp .and .r12 .r12 (.reg .r2), .strb .r12 .r0 0]

/-- The reduction's arguments: one step that writes `L[p]` from itself and
PITABLE's zero byte (`PITABLE[209] = 0`), `q = e = p`, `s = 0` and
`d = PITABLE + 209 - p`. -/
def reduceArgs : List Instr :=
  [rr .r5 .r0, imm .r1 0, .adrSym .r4 Impl.Rc2.piSym, .dp .add .r4 .r4 (.imm 209),
   .dp .sub .r4 .r4 (.reg .r0)]

/-- The descending loop's arguments, for `L[i] := PITABLE[L[i + 1] XOR
L[i + T8]]`, `i = 127 - T8, …, 0`: `q = p` (left by the reduction),
`d = T8` (`L + 128 - p`), `s = -1` and `e = L`. -/
def descendArgs : List Instr := [.dp .add .r4 .r6 (.imm 128), .dp .sub .r4 .r4 (.reg .r0), .mvn .r1 (.imm 0), rr .r5 .r6]

def expandCopyFill : Prog isa :=
  .seq (.loop (.block copyKey) .ne)
    (.seq (.block [.cmp .r0 (.imm 128)])
      (.ite .ne fillCall (.block [])))

def expandReduce : Prog isa :=
  .seq maskCode (.seq (.block (reduceSetup ++ reduceMask ++ reduceArgs))
    (.seq piCall (.seq (.block [.cmp .r0 (.reg .r6)])
      (.ite .ne (.seq (.block descendArgs) piCall) (.block [])))))

def expandKey : Prog isa :=
  .seq (.block [.ldrSp .r12 0])
    (.seq (.block (save .r12 0 ++
        [rr .r8 .r12, rr .r4 .r0, rr .r5 .r1, rr .r6 .r3, rr .r7 .r2, imm .r0 0]))
      (.seq expandCopyFill (.seq expandReduce (.block ([rr .r12 .r8] ++ restore .r12 0)))))

end VG.Impl.Rc2.Arm
