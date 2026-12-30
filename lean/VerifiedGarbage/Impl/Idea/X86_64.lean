module

public import VerifiedGarbage.TCB.X86_64.Isa
public import VerifiedGarbage.Impl.Idea.Key

/-!
# IDEA on baseline x86-64

## ⊙ without branches

`mulCode` computes `rdx := rax ⊙ rdx` on the low 16 bits of each, using
only `rax` and `rdx`: each operand `x` becomes `((x - 1) & 0xffff) + 1`, its
residue in `1 … 2¹⁶` (0 stands for 2¹⁶); `imul` (whose timing does not depend
on its operands) gives the product `p ≤ 2³²`; and since `2¹⁶ ≡ -1`,
`p ≡ lo - hi` modulo 2¹⁶ + 1 for `lo = p & 0xffff`, `hi = p >> 16`, which
the code corrects to `0 … 2¹⁶` by adding `2¹⁶ + 1` times the sign bit of the
64-bit difference: no branch, no division.

## `vg_idea_expand_key` (`key = rdi`, `schedule = rsi`)

Every subkey is a 16-bit window of the key rotated left by a multiple of 25
bits, so each quadword of the schedule (four subkeys) is a fixed bit
permutation of the key's two quadwords: `expandWord q` assembles quadword
`q` from the key in memory, a group of bits with the same rotation at a
time (`mov`, `ror`, `and` with a mask, `xor`), and stores it.

## `vg_idea_invert_key` (`schedule = rdi`, `inverse = rsi`)

Each decryption subkey is a copy, the negation or the ⊙-inverse of an
encryption subkey (`invOp`). The inverses, 18 of them, share one function
(`inverse`), which computes `a ^ (2¹⁶ - 1)` from `a` by 15 squarings and 4
multiplications: `a ^ (2²ⁿ - 1)` is `a ^ (2ⁿ - 1)` squared `n` times, times
`a ^ (2ⁿ - 1)`. It works on residues in `0 … 2¹⁶`, which a product's reduction
gives back (`mulRes`), so only `a` is prepared as `mulCode` prepares its
operands. The loop counts are public.

## `vg_idea_ecb` (`schedule = rdi`, `data = rsi`, `n = rdx`, scratch `rcx`)

Each block is loaded into `r8`–`r11` (one 16-bit word each, a byte at a time), run through
the eight rounds (a loop, which moves `rdi` along the subkeys) and the output
transformation, and stored; `rbx` holds a round's `t₀`, and `r14` counts the
rounds left in all the blocks, so that a block's are done when its low three
bits are zero. `rbx` and
`r14` are saved in the scratch buffer (two quadwords, on the stack) and
restored. Subkeys are read with 64-bit loads at their own offsets, of which
the code uses the low 16 bits (or, for the last three, shifts).

The only branches are on `n` and the loop counts.
-/

@[expose] public section

namespace VG.Impl.Idea.X86_64

open VG.X86_64 VG.Impl.Idea

def at_ (b : Reg) (d : Nat) : MemOp := { base := b, disp := d }

/-! ## ⊙ -/

/-- `rdx := rax ⊙ rdx` (low 16 bits of each; the result zero-extended),
clobbering `rax`. -/
def mulCode : List Instr := [
  .alu .sub .rax (.imm 1), .alu .and .rax (.imm 0xffff), .alu .add .rax (.imm 1),
  .alu .sub .rdx (.imm 1), .alu .and .rdx (.imm 0xffff), .alu .add .rdx (.imm 1),
  .imul .rax .rdx,
  .mov .rdx (.reg .rax), .alu .and .rdx (.imm 0xffff), .shift .shr .rax 16,
  .alu .sub .rdx (.reg .rax),
  .mov .rax (.reg .rdx), .shift .shr .rax 63,
  .alu .add .rdx (.reg .rax), .shift .shl .rax 16, .alu .add .rdx (.reg .rax),
  .alu .and .rdx (.imm 0xffff)]

/-! ## Key expansion -/

/-- One group into `rdx`, masked, then into `rax` (the first by `mov`). -/
def groupCode (first : Bool) (g : Nat × Nat × Nat) : List Instr :=
  ([.mov .rdx (.mem (at_ .rdi (8 * g.1)))] : List Instr) ++
  (if g.2.1 = 0 then [] else [.shift .ror .rdx g.2.1]) ++
  ([.movImm64 .rcx (BitVec.ofNat 64 g.2.2), .alu .and .rdx (.reg .rcx),
   if first then .mov .rax (.reg .rdx) else .alu .xor .rax (.reg .rdx)] : List Instr)

/-- Schedule quadword `q` into `rax`. -/
def expandWord (q : Nat) : List Instr :=
  (expandGroups q).zipIdx.flatMap fun (g, k) => groupCode (k = 0) g

def expandKey : Prog isa :=
  .block ((List.range 13).flatMap fun q => expandWord q ++ ([.store (at_ .rsi (8 * q)) .rax] : List Instr))

/-! ## Inversion -/

/-- Encryption subkey `k` into the low 16 bits of `r` (above them, other
bits): a load at its offset, or, for the last three, at 96 and a shift. -/
def loadKey (r : Reg) (k : Nat) : List Instr :=
  if k ≤ 48 then [.mov r (.mem (at_ .rdi (2 * k)))]
  else [.mov r (.mem (at_ .rdi 96)), .shift .shr r (16 * (k - 48))]

/-- `rdx := rdx * src mod 2¹⁶ + 1`, for `rdx` and `src` at most 2¹⁶, clobbering
`rax`: the product's low 16 bits less the rest of it, plus `2¹⁶ + 1` if that
borrows. -/
def mulRes (src : Reg) : List Instr := [
  .imul .rdx src,
  .mov .rax (.reg .rdx), .alu .and .rdx (.imm 0xffff), .shift .shr .rax 16,
  .alu .sub .rdx (.reg .rax),
  .alu .sbb .rax (.reg .rax), .alu .and .rax (.imm 0x10001), .alu .add .rdx (.reg .rax)]

/-- `rdx := rdx⁻¹` (of its low 16 bits; zero-extended). With `rcx` `n`, `rdx` is
`a ^ (2ⁿ - 1)`; `r9` keeps it while `r11` counts the `n` squarings. -/
def inverse : Prog isa :=
  .seq (.block [.alu .sub .rdx (.imm 1), .alu .and .rdx (.imm 0xffff), .alu .add .rdx (.imm 1),
      .mov32 .rcx (.imm 1)])
    (.seq
      (.loop
        (.seq (.block [.mov .r9 (.reg .rdx), .mov .r11 (.reg .rcx)])
          (.seq (.loop (.block (mulRes .rdx ++ ([.alu .sub .r11 (.imm 1)] : List Instr))) .ne)
            (.block (mulRes .r9 ++ ([.alu .add .rcx (.reg .rcx), .alu .cmp .rcx (.imm 16)] : List Instr)))))
        .ne)
      (.block [.alu .and .rdx (.imm 0xffff)]))

/-- Decryption subkey `n` into `rdx`, zero-extended, with `inv` for `inverse`. -/
def invWord (inv : Prog isa) (n : Nat) : Prog isa :=
  match invOp n with
  | (.copy, k) => .block (loadKey .rdx k ++ ([.alu .and .rdx (.imm 0xffff)] : List Instr))
  | (.neg, k) => .block (loadKey .r11 k ++
      ([.alu32 .xor .rdx (.reg .rdx), .alu .sub .rdx (.reg .r11), .alu .and .rdx (.imm 0xffff)] : List Instr))
  | (.inv, k) => .seq (.block (loadKey .rdx k)) inv

/-- Decryption subkey `n` into its place in `r10`. -/
def invPlace (n : Nat) : List Instr :=
  if n % 4 = 0 then [.mov .r10 (.reg .rdx)]
  else [.shift .shl .rdx (16 * (n % 4)), .alu .or .r10 (.reg .rdx)]

/-- Decryption subkeys `4q … 4q + 3`, stored. -/
def invQuad (inv : Prog isa) (q : Nat) : Prog isa :=
  (List.range 4).foldr (fun i rest => .seq (invWord inv (4 * q + i)) (.seq (.block (invPlace (4 * q + i))) rest))
    (.block [.store (at_ .rsi (8 * q)) .r10])

/-- The decryption subkeys, with `inv` for `inverse`. -/
def invertKeyWith (inv : Prog isa) : Prog isa :=
  (List.range 13).foldr (fun q rest => .seq (invQuad inv q) rest) (.block [])

/-- The decryption subkeys, calling `inverse`. -/
def invertKey : Prog isa := invertKeyWith (.call "vg_idea_inverse" inverse)

/-! ## ECB -/

/-- `r := r ⊙ subkey` (at offset `d` from `rdi`). -/
def mulKey (r : Reg) (d : Nat) : List Instr :=
  ([.mov .rax (.reg r), .mov .rdx (.mem (at_ .rdi d))] : List Instr) ++ mulCode ++ ([.mov r (.reg .rdx)] : List Instr)

/-- `r := r ⊞ subkey` (at offset `d` from `rdi`), zero-extended. -/
def addKey (r : Reg) (d : Nat) : List Instr :=
  [.mov .rdx (.mem (at_ .rdi d)), .alu .add r (.reg .rdx), .alu .and r (.imm 0xffff)]

/-- A round, its subkeys at `rdi`, on `r8`–`r11`. -/
def round : List Instr :=
  mulKey .r8 0 ++ mulKey .r11 6 ++ addKey .r9 2 ++ addKey .r10 4 ++
  ([.mov .rax (.reg .r8), .alu .xor .rax (.reg .r10), .mov .rdx (.mem (at_ .rdi 8))] : List Instr) ++
  mulCode ++
  ([.mov .rbx (.reg .rdx),
   .mov .rax (.reg .r9), .alu .xor .rax (.reg .r11), .alu .add .rax (.reg .rbx),
   .mov .rdx (.mem (at_ .rdi 10))] : List Instr) ++
  mulCode ++
  ([.alu .add .rbx (.reg .rdx), .alu .and .rbx (.imm 0xffff),
   .alu .xor .r8 (.reg .rdx), .alu .xor .r10 (.reg .rdx),
   .alu .xor .r9 (.reg .rbx), .alu .xor .r11 (.reg .rbx),
   .mov .rax (.reg .r9), .mov .r9 (.reg .r10), .mov .r10 (.reg .rax)] : List Instr)

/-- Word `k` of the block at `rsi` into `r`, big-endian (through `rax`). -/
def loadWord (r : Reg) (k : Nat) : List Instr :=
  [.movzx8 r (at_ .rsi (2 * k)), .shift .shl r 8, .movzx8 .rax (at_ .rsi (2 * k + 1)),
   .alu .or r (.reg .rax)]

/-- The block at `rsi` into `r8`–`r11`, one big-endian word each. -/
def load : List Instr :=
  loadWord .r8 0 ++ loadWord .r9 1 ++ loadWord .r10 2 ++ loadWord .r11 3

/-- The output transformation (subkeys 48–51 in the quadword at 96), with
the middle words exchanged back: `r9` gets `X₂ ⊞ Z₅₁`, `r10` `X₃ ⊞ Z₅₀`. -/
def output : List Instr :=
  mulKey .r8 96 ++
  ([.mov .rax (.reg .r11), .mov .rdx (.mem (at_ .rdi 96)), .shift .shr .rdx 48] : List Instr) ++ mulCode ++
  ([.mov .r11 (.reg .rdx),
   .mov .rdx (.mem (at_ .rdi 96)), .shift .shr .rdx 16, .alu .add .r10 (.reg .rdx),
   .alu .and .r10 (.imm 0xffff),
   .mov .rdx (.mem (at_ .rdi 96)), .shift .shr .rdx 32, .alu .add .r9 (.reg .rdx),
   .alu .and .r9 (.imm 0xffff)] : List Instr)

/-- The word in `r` to word `k` of the block at `rsi`, big-endian (through `rax`). -/
def storeWord (r : Reg) (k : Nat) : List Instr :=
  [.store8 (at_ .rsi (2 * k + 1)) r, .mov .rax (.reg r), .shift .shr .rax 8,
   .store8 (at_ .rsi (2 * k)) .rax]

/-- `r8, r10, r9, r11` (Y₁ … Y₄) to the block at `rsi`. -/
def store : List Instr :=
  storeWord .r8 0 ++ storeWord .r10 1 ++ storeWord .r9 2 ++ storeWord .r11 3

/-- To the next round's subkeys; `ZF` is set after a block's eighth round. -/
def advance : List Instr :=
  [.alu .add .rdi (.imm 12), .alu .sub .r14 (.imm 1), .alu .test .r14 (.imm 7)]

/-- The block at `rsi`, with `r14` a multiple of 8, not zero, of which it takes 8. -/
def cryptBlock : Prog isa :=
  .seq (.block load) (.seq (.loop (.block (round ++ advance)) .ne)
    (.block (([.alu .sub .rdi (.imm 96)] : List Instr) ++ output ++ store)))

def ecb : Prog isa :=
  .seq (.block [.alu .test .rdx (.reg .rdx)])
    (.ite .e (.block [])
      (.seq (.block [.store (at_ .rcx 0) .rbx, .store (at_ .rcx 8) .r14, .mov .r14 (.reg .rdx),
        .shift .shl .r14 3])
        (.seq (.loop (.seq cryptBlock (.block [.alu .add .rsi (.imm 8), .alu .test .r14 (.reg .r14)])) .ne)
          (.block [.mov .rbx (.mem (at_ .rcx 0)), .mov .r14 (.mem (at_ .rcx 8))]))))

end VG.Impl.Idea.X86_64
