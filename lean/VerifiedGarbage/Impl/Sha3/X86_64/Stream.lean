module

public import VerifiedGarbage.Impl.Sha3.X86_64
public import VerifiedGarbage.Impl.Scrub.X86_64
public import VerifiedGarbage.Impl.ForwardCall.X86_64Slots

/-!
# The SHA-3 sponge: x86-64 implementation

The streaming state is the Keccak state (`[u64; 25]` at `state`), with the
bytes of a partial block XORed into it as they arrive (see
`VG.Spec.Sha3.Repr`); the position in the block is kept by the caller.

* `absorb(state = rdi, rate = rsi, pos = rdx, data = rcx, len = r8,
  scratch = r9)` XORs the bytes of `data` into the state from byte `pos`, a
  lane at a time where it can (at a multiple of 8, with 8 bytes left) and a
  byte at a time otherwise, permuting the state whenever a block is
  complete, and returns the position after them. After a block is complete, the
  implementation of the permutation may absorb the whole blocks that follow
  (`Callee.blocksCode`).
* `pad(state = rdi, rate = rsi, pos = rdx, suffix = rcx, scratch = r8)` XORs
  the suffix into byte `pos` and `0x80` into byte `rate - 1`, and permutes
  the state.
* `squeeze(state = rdi, rate = rsi, pos = rdx, out = rcx, outlen = r8,
  scratch = r9)` copies the state to `out` from byte `pos`, a lane or a
  byte at a time likewise, permuting it whenever a block has been used up
  and more output is needed, and returns the position after them.

The permutation is called (`Callee`: `vg_keccak_f1600`,
`Impl.Sha3.X86_64.permute`, or another implementation of it, with the same
interface; the functions are named with its suffix) with the first 512 bytes of `scratch` as its scratch space. It preserves
`rsi` and `rbx, r12–r15`, so `absorb` and `squeeze` keep their variables there
across it (`rsi` = `scratch`, `rbx` = `state`), and save their caller's
values of `rbx, r12–r15` in `scratch[512..560)`; `rbp` is left alone, so
that it can hold the caller's frame pointer. The call stores its return
address in the 8 bytes below `rsp`. Every address and branch depends only on
the pointers, `rate`, `pos` and the lengths.
-/

@[expose] public section

namespace VG.Impl.Sha3.X86_64.Stream

open VG.X86_64
open VG.Impl.Sha3.X86_64 (at_ permute)

/-- How a caller calls the sponge's functions of a permutation (`absorbVia`
and the others): directly; directly, with the function's address in `r11`
(`leaCall`), as a call through a slot reaches it, which is what the proofs
of a caller whose code its variants share are about; or through the slots
`[rsp + d]`, `[rsp + d + 8]` and `[rsp + d + 16]` (absorb, pad, squeeze) of
such shared code, by `mov r11, [slot]; call r11`, which Go's
`-spectre=ret` can make a retpoline (a call through memory it cannot). -/
inductive SpongeVia
  | direct
  | lea
  | slots (d : Nat)
  deriving DecidableEq

/-- Whether proofs are about calls by `v`: all but those through slots,
which follow from those by `leaCall` (`Slotted`). -/
def SpongeVia.proven : SpongeVia → Bool
  | .slots _ => false
  | _ => true

/-- The call of the function `n`, whose code is `b`, the `i`th of the
sponge's functions, by `v`. -/
def SpongeVia.call : SpongeVia → Nat → String → Prog isa → Prog isa
  | .direct, _, n, b => .call n b
  | .lea, _, n, b => .call n (VG.Impl.ForwardCall.X86_64.leaCall n b)
  | .slots d, i, n, b =>
    .seq (.block [.mov .r11 (.mem { base := .rsp, disp := ((d + 8 * i : Nat) : Int) })]) (.icall (.callr .r11) n b (.block []))

/-- An implementation of the permutation, `permute(state = rdi, scratch =
rsi)`, which preserves `rdi`, `rsi` and the registers the calling convention
does, and the suffix of the functions that call it. -/
structure Callee where
  name : String
  code : Prog isa
  suffix : String
  /-- The vector registers it writes: what a function that calls it clears
  before returning (`Impl.Scrub.X86_64.VecLevel`). -/
  vec : Impl.Scrub.X86_64.VecLevel
  /-- What `absorb` calls when a block is complete, with the state at `rdi`, scratch space at `rsi`, and the `r14`
  bytes of data left at `r13`: the permutation, or code that also absorbs any of the whole blocks of `r15` bytes at
  the start of that data, and moves `r13` and `r14` past them. It preserves `rdi` and `rsi`, and the calling
  convention's registers but `r13` and `r14`. -/
  blocksName : String := name
  blocksCode : Prog isa := code
  /-- The microarchitectures it is measured slower on than the next
  implementation (`Registration.notWith`), which its callers' registrations pass on. -/
  notWith : List String := []
  /-- How the hashes of ML-KEM's top-level functions call its sponge's
  functions (`absorbVia` and the others). -/
  via : SpongeVia := .direct

/-- `vg_keccak_f1600`, in general registers. -/
def Callee.scalar : Callee where
  name := "vg_keccak_f1600"
  code := permute
  suffix := ""
  vec := .sse

/-- The callee-saved registers, and where they are saved in `scratch`. -/
def saved : List (Reg × Nat) :=
  [(.rbx, 512), (.r12, 528), (.r13, 536), (.r14, 544), (.r15, 552)]

/-- Save them, with `scratch` in `b`. -/
def save (b : Reg) : List Instr := saved.map fun (r, d) => .store (at_ b d) r

/-- Restore them, with `scratch` in `rsi`. -/
def restore : List Instr := saved.map fun (r, d) => .mov r (.mem (at_ .rsi d))

/-- `[rbx + r12]`: byte `r12` of the state. -/
def stByte : MemOp := { base := .rbx, index := some .r12, scale := 1 }

/-- Permute the state at `rbx`, with scratch space `rsi`. (`rbx` is copied
back from `rdi`, which the permutation returns unchanged, only for the
constant-time analysis, which tracks which registers hold the base address
of a region through registers but not through memory.) -/
def permuteAt (c : Callee) : Prog isa :=
  .seq (.block [.mov .rdi (.reg .rbx)])
    (.seq (.call c.name c.code) (.block [.mov .rbx (.reg .rdi)]))

/-- `permuteAt`, and whole blocks of data absorbed if `c` does so. -/
def blocksAt (c : Callee) : Prog isa :=
  .seq (.block [.mov .rdi (.reg .rbx)])
    (.seq (.call c.blocksName c.blocksCode) (.block [.mov .rbx (.reg .rdi)]))

/-! ## `absorb`

Registers: `r15` = `rate`, `r12` = the position in the block, `r13` =
`data`, `r14` = bytes of `data` left. -/

/-- ZF is set exactly when the position is at a lane (`r12 mod 8 = 0`) and at
least 8 bytes are left (of data or of output) (`r14 ≥ 8`, as `r14 - 8` is
then less than 2⁶³): `r10 = (r12 ∧ 7) ∨ ((r14 - 8) >> 63)` is then 0. -/
def wordTest : List Instr :=
  [.mov .r10 (.reg .r12), .mov32 .r11 (.imm 7), .alu .and .r10 (.reg .r11), .mov .r11 (.reg .r14),
    .alu .sub .r11 (.imm 8), .shift .shr .r11 63, .alu .or .r10 (.reg .r11), .alu .test .r10 (.reg .r10)]

/-- A lane of data XORed into the state; ZF is set if that completes the block. -/
def absorbWord : List Instr :=
  [.mov .rax (.mem { base := .r13 }), .alu .xor .rax (.mem stByte), .store stByte .rax,
    .alu .add .r13 (.imm 8), .alu .add .r12 (.imm 8), .alu .sub .r14 (.imm 8), .alu .cmp .r12 (.reg .r15)]

/-- A byte of data XORed into the state; ZF is set if that completes the block. -/
def absorbByte : List Instr :=
  [.movzx8 .rax { base := .r13 }, .movzx8 .rcx stByte, .alu .xor .rax (.reg .rcx),
    .store8 stByte .rax, .alu .add .r13 (.imm 1), .alu .add .r12 (.imm 1),
    .alu .sub .r14 (.imm 1), .alu .cmp .r12 (.reg .r15)]

def absorbBody (c : Callee) : Prog isa :=
  .seq (.block wordTest)
  (.seq (.ite .e (.block absorbWord) (.block absorbByte))
    (.seq (.ite .e (.seq (.block [.alu32 .xor .r12 (.reg .r12)]) (blocksAt c)) (.block []))
      (.block [.alu .test .r14 (.reg .r14)])))

def absorbWith (c : Callee) : Prog isa :=
  .seq (.block (save .r9 ++ ([.mov .rbx (.reg .rdi), .mov .r15 (.reg .rsi), .mov .r12 (.reg .rdx),
      .mov .r13 (.reg .rcx), .mov .r14 (.reg .r8), .mov .rsi (.reg .r9), .alu .test .r14 (.reg .r14)] : List Instr)))
  (.seq (.ite .e (.block []) (.loop (absorbBody c) .ne))
    (.block (.mov .rax (.reg .r12) :: restore)))

/-! ## `pad` -/

def padWith (c : Callee) : Prog isa :=
  .seq (.block [.movzx8 .rax { base := .rdi, index := some .rdx, scale := 1 },
      .alu .xor .rax (.reg .rcx), .store8 { base := .rdi, index := some .rdx, scale := 1 } .rax,
      .movzx8 .rax { base := .rdi, index := some .rsi, scale := 1, disp := -1 },
      .alu .xor .rax (.imm 0x80), .store8 { base := .rdi, index := some .rsi, scale := 1, disp := -1 } .rax,
      .mov .rsi (.reg .r8)])
    (.call c.name c.code)

/-! ## `squeeze`

Registers: `r15` = `rate`, `r12` = the position in the block, `r13` =
`out`, `r14` = bytes of `out` left. -/

/-- A lane of the state to `out`. -/
def squeezeWord : List Instr :=
  [.mov .rax (.mem stByte), .store { base := .r13 } .rax, .alu .add .r13 (.imm 8),
    .alu .add .r12 (.imm 8), .alu .sub .r14 (.imm 8)]

/-- A byte of the state to `out`. -/
def squeezeByte : List Instr :=
  [.movzx8 .rax stByte, .store8 { base := .r13 } .rax, .alu .add .r13 (.imm 1),
    .alu .add .r12 (.imm 1), .alu .sub .r14 (.imm 1)]

def squeezeBody (c : Callee) : Prog isa :=
  .seq (.block [.alu .cmp .r12 (.reg .r15)])
  (.seq (.ite .e (.seq (.block [.alu32 .xor .r12 (.reg .r12)]) (permuteAt c)) (.block []))
    (.seq (.block wordTest) (.ite .e (.block squeezeWord) (.block squeezeByte))))

def squeezeWith (c : Callee) : Prog isa :=
  .seq (.block (save .r9 ++ ([.mov .rbx (.reg .rdi), .mov .r15 (.reg .rsi), .mov .r12 (.reg .rdx),
      .mov .r13 (.reg .rcx), .mov .r14 (.reg .r8), .mov .rsi (.reg .r9), .alu .test .r14 (.reg .r14)] : List Instr)))
  (.seq (.ite .e (.block []) (.loop (squeezeBody c) .ne))
    (.block (.mov .rax (.reg .r12) :: restore)))

/-! ## With `vg_keccak_f1600` -/

abbrev absorb : Prog isa := absorbWith .scalar
abbrev pad : Prog isa := padWith .scalar
abbrev squeeze : Prog isa := squeezeWith .scalar

/-! ## Calls

The calls of the sponge's functions with `c`, named with its suffix. -/

abbrev absorbCall (c : Callee) : Prog isa := .call ("vg_keccak_absorb_scratch" ++ c.suffix) (absorbWith c)
abbrev padCall (c : Callee) : Prog isa := .call ("vg_keccak_pad_scratch" ++ c.suffix) (padWith c)
abbrev squeezeCall (c : Callee) : Prog isa := .call ("vg_keccak_squeeze_scratch" ++ c.suffix) (squeezeWith c)

/-- The calls of the sponge's functions with `c`, by `c.via`. -/
def absorbVia (c : Callee) : Prog isa := c.via.call 0 ("vg_keccak_absorb_scratch" ++ c.suffix) (absorbWith c)
def padVia (c : Callee) : Prog isa := c.via.call 1 ("vg_keccak_pad_scratch" ++ c.suffix) (padWith c)
def squeezeVia (c : Callee) : Prog isa := c.via.call 2 ("vg_keccak_squeeze_scratch" ++ c.suffix) (squeezeWith c)

/-- The names of the sponge's functions with `c`, in the order of their slots. -/
def spongeNames (c : Callee) : List String :=
  ["vg_keccak_absorb_scratch" ++ c.suffix, "vg_keccak_pad_scratch" ++ c.suffix, "vg_keccak_squeeze_scratch" ++ c.suffix]

end VG.Impl.Sha3.X86_64.Stream
