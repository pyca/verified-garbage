module

public import VerifiedGarbage.Impl.SlhDsa.X86_64.Layout

/-!
# SLH-DSA (SHAKE) on x86-64: four WOTS⁺ public keys at once

`wotsLeaves4(scratch = rdi, kp = rsi, idx = rdx, sig = rcx)` computes the
WOTS⁺ public keys (`wots_pkGen`, Algorithm 6) of the key pairs `kp` to
`kp + 3` of an XMSS tree, to the nodes `kp` to `kp + 3` at `oN`, one lane of
`thash4` each. The caller has put `PK.seed` and the tree's layer and tree
addresses in the lanes `A` and `B`, and `SK.seed` at `oSkSeed`. For the key
pair `idx`, if it is one of them, it also writes its WOTS⁺ signature
(`wots_sign`, Algorithm 7) of the message whose `len` base-16 digits are the
bytes at `oDigits` to the `len·n` bytes at `sig`: chain `i` after `digits[i]`
steps, `chain(sk, 0, digits[i])`, is a value the computation of the public
key passes through (`chain_add`). It selects it with masks, never a branch
or an address that depends on `idx` or the digits, so that neither can
affect timing.

For each chain `i`, each lane's address gets the type `WOTS_PRF` and the
chain address `i`, and its message `SK.seed`. Then `thash4` runs 16 times over
the messages: the first computes the private key values
`PRF(PK.seed, SK.seed, skADRS)`, and the others are the steps, one `F` each.
After the call `j` (from 0), each lane's value is XORed into chain `i` of the
signature under the mask of whether its key pair is `idx` and `j` is the
digit (`captureLane`), and its address gets the type `WOTS_HASH` and the hash
address `j` for the next step. The value at the end of the chain goes to the
lane's `B` message at `i·n`; after the last chain, `T_len` of those (the type
`WOTS_PK`) are the public keys.

What is done to each of the four lanes is written once, in a loop (`lanes`).

Registers: `rbx` = `scratch`, `r12` = `kp`, `r13` = `i`, `r14` = `j`,
`r15` = `sig`: the loop counters are in callee-saved registers, which
`thash4` keeps. `idx` is variable 0 of frame 0, after the caller's
registers; `rbp` is not used. In a loop over the lanes, `r9` = the lane's key
pair, and `r10`, `r11`, `r14` or `rdx` point at the lane.
-/

@[expose] public section

namespace VG.Impl.SlhDsa.X86_64.Wots

open VG.X86_64
open VG.Impl.Sha3.X86_64 (at_)

variable (L : Layout) (t4name : String) (t4 : Prog isa)

/-- `r ← r·n` (`n` 16, 24 or 32), through `tmp`. -/
def mulN (n : Nat) (r tmp : Reg) : List Instr :=
  if n = 24 then [.mov tmp (.reg r), .shift .shl r 4, .shift .shl tmp 3, .alu .add r (.reg tmp)]
  else [.shift .shl r (if n = 16 then 4 else 5)]

/-- `idx`, variable 0 of frame 0. -/
def idxOp : MemOp := at_ .rbx (Layout.oVar 0 0)

/-- Save the registers and keep the arguments. -/
def pro : List Instr :=
  saveRegs 0 .rdi ++ [.mov .rbx (.reg .rdi), .mov .r12 (.reg .rsi), .mov .r15 (.reg .rcx), .store idxOp .rdx]

/-- `c` for each of the four lanes, with a lane's number, from a multiple of
4 on, in `r9`, which `c` keeps: the loop ends when the next is a multiple of 4
again. -/
def laneLoop (c : List Instr) : Prog isa :=
  .loop (.block (c ++ [.alu .add .r9 (.imm 1), .mov .rax (.reg .r9), .alu .and .rax (.imm 3)])) .ne

/-- `init`, and `c` for each of the four lanes, with the lane's key pair
`kp + k` in `r9`. `kp` is a multiple of 4. -/
def lanes (init c : List Instr) : Prog isa :=
  .seq (.block (init ++ [.mov .r9 (.reg .r12)])) (laneLoop c)

/-- `r` to the next lane of `A`, and of `B`. -/
def nextA (r : Reg) : Instr := .alu .add r (.imm (BitVec.ofNat 32 Layout.strideA))
def nextB (r : Reg) : Instr := .alu .add r (.imm (BitVec.ofNat 32 Layout.strideB))

/-- A lane's key pair address in `A` (from `r11`) and `B` (from `r10`), and
lane `B`'s type `WOTS_PK` and zero chain and hash addresses. -/
def setupLane : List Instr :=
  setFieldR .r11 (Layout.laneA 0 + L.adrsOff + 20) .r9 ++ setFieldR .r10 (Layout.laneB 0 + L.adrsOff + 20) .r9 ++
    setField .r10 (Layout.laneB 0 + L.adrsOff + 16) 1 ++ setField .r10 (Layout.laneB 0 + L.adrsOff + 24) 0 ++
    setField .r10 (Layout.laneB 0 + L.adrsOff + 28) 0

/-- The lanes' addresses, and `i ← 0`. -/
def setup : Prog isa :=
  lanes [.mov32 .r13 (.imm 0), .mov .r11 (.reg .rbx), .mov .r10 (.reg .rbx)] (setupLane L ++ [nextA .r11, nextB .r10])

/-- The prologue and the setup. -/
def start : Prog isa := .seq (.block pro) (setup L)

/-- A lane's address for `PRF`: the type `WOTS_PRF`, chain address `i`,
hash address 0; and its message `SK.seed`. -/
def prfLane : List Instr :=
  setField .r11 (Layout.laneA 0 + L.adrsOff + 16) 5 ++ setFieldR .r11 (Layout.laneA 0 + L.adrsOff + 24) .r13 ++
    setField .r11 (Layout.laneA 0 + L.adrsOff + 28) 0 ++
    copyWords .r11 (Layout.laneA 0 + L.msgOff) .rbx Layout.oSkSeed (L.n / 8)

/-- The lanes for `PRF`, and `j ← 0`. -/
def prfLanes : Prog isa :=
  lanes [.mov32 .r14 (.imm 0), .mov .r11 (.reg .rbx)] (prfLane L ++ [nextA .r11])

/-- A lane's value, at `b + d`, XORed into chain `i` of the signature (at
`rsi`) under the mask, all ones if `kp + k = idx` and `rdx` is 0 (it holds
`j ⊕ digits[i]`), and zero otherwise: `x = ((kp + k) ⊕ idx) ∨ rdx` is zero
exactly then, and below `2⁶³`, so `-((x - 1) ≫ 63)` is the mask (in `rdi`). -/
def captureLane (b : Reg) (d : Nat) : List Instr :=
  [.mov .rax (.reg .r9), .alu .xor .rax (.mem idxOp), .alu .or .rax (.reg .rdx), .alu .sub .rax (.imm 1),
    .shift .shr .rax 63, .mov32 .rdi (.imm 0), .alu .sub .rdi (.reg .rax)] ++
  (List.range (L.n / 8)).flatMap fun w =>
    [.mov .rax (.mem (at_ .rsi (8 * w))), .mov .rcx (.mem (at_ b (d + 8 * w))),
      .alu .xor .rcx (.reg .rax), .alu .and .rcx (.reg .rdi), .alu .xor .rax (.reg .rcx),
      .store (at_ .rsi (8 * w)) .rax]

/-- `[rbx + r13 + oDigits]`: digit `i`. -/
def digitOp : MemOp := { base := .rbx, index := some .r13, scale := 1, disp := (Layout.oDigits : Int) }

/-- What the capture reads for call `j` of chain `i`: `rdx ← j ⊕ digits[i]`,
`rsi ← sig + i·n`. -/
def capturePre : List Instr :=
  [.movzx8 .rcx digitOp, .mov .rdx (.reg .r14), .alu .xor .rdx (.reg .rcx), .mov .rsi (.reg .r13)] ++
    mulN L.n .rsi .rax ++ [.alu .add .rsi (.reg .r15)]

/-- A lane after call `j`: the capture, and the address for the next step. -/
def stepLane : List Instr :=
  captureLane L .r11 (Layout.laneA 0 + L.msgOff) ++ setFieldR .r11 (Layout.laneA 0 + L.adrsOff + 28) .r14 ++
    setField .r11 (Layout.laneA 0 + L.adrsOff + 16) 0

/-- Call `j` for a chain: `thash4`, what follows for the lanes, and `j + 1`,
setting ZF after the 16th. -/
def stepBody : Prog isa :=
  .seq (thashCall L t4name t4 Layout.oA Layout.strideA (2 * L.n + 32))
    (.seq (lanes (capturePre L ++ [.mov .r11 (.reg .rbx)]) (stepLane L ++ [nextA .r11]))
      (.block [.alu .add .r14 (.imm 1), .alu .cmp .r14 (.imm 16)]))

/-- The end of chain `i` of each lane to its `B` message at `i·n`. -/
def toB : Prog isa :=
  lanes ([.mov .rdx (.reg .r13)] ++ mulN L.n .rdx .rax ++ [.alu .add .rdx (.reg .rbx), .mov .r11 (.reg .rbx)])
    (copyWords .rdx (Layout.laneB 0 + L.msgOff) .r11 (Layout.laneA 0 + L.msgOff) (L.n / 8) ++ [nextB .rdx, nextA .r11])

/-- Chain `i` of the four lanes, and `i + 1`, setting ZF after the last. -/
def chainBody : Prog isa :=
  .seq (prfLanes L)
    (.seq (.loop (stepBody L t4name t4) .ne)
      (.seq (toB L) (.block [.alu .add .r13 (.imm 1), .alu .cmp .r13 (.imm (BitVec.ofNat 32 L.len))])))

/-- `rdx ← scratch + oN + kp·n`, the node of key pair `kp`. -/
def leafPtr : List Instr :=
  [.mov .rdx (.reg .r12)] ++ mulN L.n .rdx .rax ++
    [.alu .add .rdx (.reg .rbx), .alu .add .rdx (.imm (BitVec.ofNat 32 Layout.oN))]

/-- The public keys to the nodes. -/
def leafCopy : Prog isa :=
  lanes (leafPtr L ++ [.mov .r10 (.reg .rbx)])
    (copyWords .rdx 0 .r10 (Layout.laneB 0 + L.msgOff) (L.n / 8) ++
      [.alu .add .rdx (.imm (BitVec.ofNat 32 L.n)), nextB .r10])

/-- The public keys, `T_len` of the lanes `B`, to the nodes. -/
def leaves : Prog isa :=
  .seq (thashCall L t4name t4 Layout.oB Layout.strideB (L.n + 32 + L.len * L.n)) (leafCopy L)

/-- `wotsLeaves4`, calling the `thash4` named `t4name`, whose code is `t4`. -/
def wotsLeaves4 : Prog isa :=
  .seq (start L)
    (.seq (.loop (chainBody L t4name t4) .ne)
      (.seq (leaves L t4name t4) (.block (restoreRegs 0))))

/-! ## The output of the vector code

`WotsShake.lean` and `WotsSha2.lean` compute a chain of the four lanes and the
captured values in rows of their own. -/

/-- Chain `i` of the four lanes, whose digit is taken as reached: `cap`
writes a lane's captured value to its `B` message (from `r14`), whence the
signature takes it; then `fin` writes the end of the chain there, and moves on
to the next lane of its source. -/
def outLanes (cap fin : List Instr) : Prog isa :=
  lanes ([.mov .rsi (.reg .r13)] ++ mulN L.n .rsi .rax ++
      [.mov .r14 (.reg .rsi), .alu .add .r14 (.reg .rbx), .alu .add .rsi (.reg .r15), .mov32 .rdx (.imm 0)])
    (cap ++ captureLane L .r14 (Layout.laneB 0 + L.msgOff) ++ fin ++ [nextB .r14])

end VG.Impl.SlhDsa.X86_64.Wots
