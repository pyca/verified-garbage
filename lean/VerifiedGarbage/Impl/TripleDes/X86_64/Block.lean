module

public import VerifiedGarbage.Impl.TripleDes.X86_64.Common
public import VerifiedGarbage.Impl.TripleDes.X86_64.Sbox
public import VerifiedGarbage.Spec.TripleDes

/-!
# Scalar Triple DES blocks on x86-64

Two 32-bit Feistel halves stay in `r12` and `r13`. S-box input bits are
formed with fixed shifts and XORs with the round key, passed through Boolean
circuits, and XORed directly into their P-permuted destinations. The three
passes share IP and FP, and one loop runs them, with the pass's first key
and its step chosen by the passes left. Round counters and key addresses
are public. Scratch slots 0–5 save callee-saved registers and the data
pointer (`rsi`, a temporary in between), 6 saves the
schedule pointer, 7 holds the round counter, 8–55 are the S-box's fixed
spills, 56 holds the key step (8 or −8) and 57 the passes left.
-/

@[expose] public section

namespace VG.Impl.TripleDes.X86_64

open VG.X86_64
open VG.Spec.TripleDes (Direction)

/-- `rbp` stays the caller's frame pointer throughout. -/
def savedRegs : List Reg := [.rbx, .rsi, .r12, .r13, .r14, .r15]

def blockSave : List Instr :=
  (savedRegs.zipIdx.map fun (r, i) => .store (memOp .rdx (8 * i)) r) ++
    ([.store (memOp .rdx 48) .rdi] : List Instr)

def blockRestore : List Instr :=
  (savedRegs.zipIdx.map fun (r, i) => .mov r (.mem (memOp .rdx (8 * i)))) ++
    ([.mov .rdi (.mem (memOp .rdx 48))] : List Instr)

def blockLoad : List Instr :=
  ([.mov .rax (.mem (memOp .rsi 0)), .bswap .rax] : List Instr) ++
    permuteCode Spec.TripleDes.ip 64 .rbx .rax .r8 ++
    [rr .r12 .rbx, .shift .shr .r12 32, .mov32 .r13 (.reg .rbx)]

/-- Six inputs, least significant first, for public S-box number `i`.
The source R bit comes directly from E; the key's upper sixteen bits are
never read as cipher bits. -/
def sboxInputs (i : Nat) : List Instr :=
  ([.mov .rbx (.mem (memOp .rdi 0))] : List Instr) ++ (List.range 6).flatMap fun j =>
    let k := 6 * i + 5 - j
    [rr (q j) .r13] ++ shr (q j) (32 - Spec.TripleDes.expansion.getD k 1) ++
      [rr .rsi .rbx] ++ shr .rsi (47 - k) ++
      ([.alu .xor (q j) (.reg .rsi), .alu .and (q j) (.imm 1)] : List Instr)

/-- Deposit each output's low bit directly into its destination in L.
The P table contains all 32 positions, so each destination is unique. -/
def sboxOutputs (i : Nat) : List Instr :=
  (List.range 4).flatMap fun j =>
    let position := 4 * i + 4 - j
    let dst := (Spec.TripleDes.p.toList.findIdx? (· == position)).getD 0
    ([.alu .and (q j) (.imm 1)] : List Instr) ++ placeBit (q j) (31 - dst) ++
      ([.alu .xor .r12 (.reg (q j))] : List Instr)

def box (i : Nat) : List Instr := sboxInputs i ++ sboxCode i ++ sboxOutputs i

def swapHalves : List Instr := [rr .rax .r12, rr .r12 .r13, rr .r13 .rax]

def roundBody : List Instr := (List.range 8).flatMap box ++ swapHalves

def roundCountAdvance : List Instr :=
  [.mov .rax (.mem (memOp .rdx 56)), .alu .sub .rax (.imm 1),
   .store (memOp .rdx 56) .rax]

/-- The next round key, `[rdx + 448]` bytes on. -/
def roundAdvance : List Instr :=
  ([.mov .rax (.mem (memOp .rdx 448)), .alu .add .rdi (.reg .rax)] : List Instr) ++
    roundCountAdvance

def passStart (component : Nat) (direction : Direction) : List Instr :=
  [.mov .rdi (.mem (memOp .rdx 48)),
   .alu .add .rdi (.imm (BitVec.ofNat 32 (128 * component +
     if direction = .encrypt then 0 else 120))),
   imm .rax 16, .store (memOp .rdx 56) .rax,
   .mov .rax (.imm (if direction = .encrypt then 8 else BitVec.ofInt 32 (-8))),
   .store (memOp .rdx 448) .rax]

/-- The component and direction of the pass with `left` passes left (3, 2, 1). -/
def passOf (direction : Direction) (left : Nat) : Nat × Direction :=
  match direction, left with
  | .encrypt, 3 => (0, .encrypt)
  | .encrypt, 2 => (1, .decrypt)
  | .encrypt, _ => (2, .encrypt)
  | .decrypt, 3 => (2, .decrypt)
  | .decrypt, 2 => (1, .encrypt)
  | .decrypt, _ => (0, .decrypt)

/-- Choose the pass's first key and step by the passes left. -/
def passSelect (direction : Direction) : Prog isa :=
  .seq (.block [.mov .rax (.mem (memOp .rdx 456)), .alu .cmp .rax (.imm 3)])
    (.ite .e (.block (passStart (passOf direction 3).1 (passOf direction 3).2))
      (.seq (.block [.alu .cmp .rax (.imm 2)])
        (.ite .e (.block (passStart (passOf direction 2).1 (passOf direction 2).2))
          (.block (passStart (passOf direction 1).1 (passOf direction 1).2)))))

def passCountAdvance : List Instr :=
  [.mov .rax (.mem (memOp .rdx 456)), .alu .sub .rax (.imm 1),
   .store (memOp .rdx 456) .rax]

def pass (direction : Direction) : Prog isa :=
  .seq (passSelect direction)
    (.seq (.loop (.block (roundBody ++ roundAdvance)) .ne)
      (.block (swapHalves ++ passCountAdvance)))

def blockStore : List Instr :=
  [rr .rax .r12, .shift .ror .rax 32, .alu .xor .rax (.reg .r13)] ++
    permuteCode Spec.TripleDes.fp 64 .rbx .rax .r8 ++
    ([.bswap .rbx, rr .rax .rbx] : List Instr)

def blockBody (direction : Direction) : Prog isa :=
  .seq (.block [imm .rax 3, .store (memOp .rdx 456) .rax]) (.loop (pass direction) .ne)

def block (direction : Direction) : Prog isa :=
  .seq (.block (blockSave ++ blockLoad))
    (.seq (blockBody direction) (.block (blockStore ++ blockRestore ++
      ([.store (memOp .rsi 0) .rax] : List Instr))))

def encryptBlock : Prog isa := block .encrypt
def decryptBlock : Prog isa := block .decrypt

end VG.Impl.TripleDes.X86_64
