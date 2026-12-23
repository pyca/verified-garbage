module

public import VerifiedGarbage.Impl.Scrypt.X86_64.BlockMixFused
public import VerifiedGarbage.Impl.Scrypt.X86_64.Packed

/-!
# scryptROMix: x86-64 implementation

`romix(b = rdi, r = rsi, v = rdx, vlen = rcx, scratch = r8, slen = r9)`
replaces the `128 * r` bytes at `b` by scryptROMix (RFC 7914 §5) of them,
with `N = vlen / r`, a power of two. `X` stays in `b`.

Step 2 (`RoMixDirect.lean`) fills `V`. Step 3 runs `N` times: `j = Integerify (X) mod N` (the low 8 bytes of
`X`'s last 64-byte block, masked with `N - 1`), then `T = X xor V[j]`, then
`X = scryptBlockMix (T)`. The address of `V[j]` is `v + j * 128 r`, computed
by a scalar unsigned multiply and addition.

`scratch` (`128 (r + 2)` bytes) holds scryptBlockMix's working space
(`[0, 128)`), our caller's `rbx, r12, r14, r15, r13` (`[128, 176)`),
`N` (`[176, 184)`) and `T` (`[192, 192 + 128 r)`). Across the calls, which
preserve them, `rbx` is `b`, `r13` is `scratch`, `r14` is `128 r` and `r15`
counts the iterations left; `r12` is `V[i]` in step 2 and `v` in step 3.
`rbp` is not used.

Every branch and address depends only on the pointers, `r`, `N` and the
indices `j`: the contract declares that the function leaks the `j`.
-/

@[expose] public section

namespace VG.Impl.Scrypt.X86_64

open VG.X86_64

/-- The callee-saved registers we use, and where they are saved in `scratch`.
`r13` is last: the epilogue reads the others through it. -/
def rmSaved : List (Reg × Nat) :=
  [(.rbx, 128), (.r12, 144), (.r14, 152), (.r15, 160), (.r13, 168)]

/-- The 16-byte chunks `[dst] ← [src]`, `rcx` of them. -/
def copyLoop : Prog isa :=
  .loop (.block [.movdquLoad .xmm0 (at_ .rdi 0), .movdquStore (at_ .rsi 0) .xmm0,
    .alu .add .rdi (.imm 16), .alu .add .rsi (.imm 16), .alu .sub .rcx (.imm 1)]) .ne

/-- The 16-byte chunks `[r8] ← [rdi] xor [rsi]`, `rcx` of them. -/
def xorLoop : Prog isa :=
  .loop (.block [.movdquLoad .xmm0 (at_ .rdi 0), .movdquLoad .xmm1 (at_ .rsi 0),
    .xop (.bin .pxor .xmm0 .xmm1), .movdquStore (at_ .r8 0) .xmm0,
    .alu .add .rdi (.imm 16), .alu .add .rsi (.imm 16), .alu .add .r8 (.imm 16), .alu .sub .rcx (.imm 1)]) .ne

/-- `rdx ← rdx + rax * rcx`, using the low half of an unsigned multiply.
`rdi` holds the base address across `mul`, which overwrites `rdx`. -/
def mulLoop : Prog isa :=
  .block [.mov .rdi (.reg .rdx), .mul .rcx, .mov .rdx (.reg .rdi),
    .alu .add .rdx (.reg .rax)]

/-- Saving our caller's registers; `rbx = b`, `r12 = v`, `r13 = scratch`,
`r14 = 128 r`; `rax = 2 r`, `rdx = 2`, `rcx = 2 vlen` for `nLoop`. -/
def rmPrologue : List Instr :=
  rmSaved.map (fun (r, d) => .store (at_ .r8 d) r) ++
    ([.mov .rbx (.reg .rdi), .mov .r12 (.reg .rdx), .mov .r13 (.reg .r8), .mov .r14 (.reg .rsi)] : List Instr) ++
    (List.range 7).map (fun _ => .alu .add .r14 (.reg .r14)) ++
    ([.mov .rax (.reg .rsi), .mov32 .rdx (.imm 1), .alu .add .rcx (.reg .rcx)] : List Instr)

/-- `rdx ← 2 N`: doubling `rax` (from `r`) and `rdx` (from 1) until `rax = 2 vlen`. -/
def nLoop : Prog isa :=
  .loop (.block [.alu .add .rax (.reg .rax), .alu .add .rdx (.reg .rdx),
    .alu .cmp .rax (.reg .rcx)]) .ne

/-- `N` to `scratch` and the count. -/
def rmSetup : List Instr :=
  [.shift .shr .rdx 1, .store (at_ .r13 176) .rdx, .mov .r15 (.reg .rdx)]

/-- `vg_scrypt_blockmix(src, r, dst = b, r, scratch)`, the BlockMix `blockMix` emitted as `n`. -/
def blockMixTo (n : String) (blockMix : Prog isa) (src : List Instr) : Prog isa :=
  .seq (.block (src ++ ([.mov .rsi (.reg .r14), .shift .shr .rsi 7, .mov .rcx (.reg .rsi),
    .mov .rdx (.reg .rbx), .mov .r8 (.reg .r13)] : List Instr))) (.call n blockMix)

/-- Between the steps: the count is `N` again, and `r12 = v` again, from
`V[N] = v + N * 128 r` (`mul` overwrites `rdx`). -/
def rmMid : List Instr :=
  [.mov .r15 (.mem (at_ .r13 176)), .mov .rax (.reg .r15), .mul .r14, .alu .sub .r12 (.reg .rax)]

/-- `rax ← j`: the low 8 bytes of `X`'s last 64-byte block, masked with `N - 1`. -/
def jBlock : List Instr :=
  [.mov .rax (.mem { base := .rbx, index := some .r14, disp := -64 }),
   .mov .rcx (.mem (at_ .r13 176)), .alu .sub .rcx (.imm 1), .alu .and .rax (.reg .rcx)]

/-- Step 3, once: `j`; `rdx = V[j]`; `T = X xor V[j]`; `X = scryptBlockMix (T)`. -/
def step3 (n : String) (blockMix : Prog isa) : Prog isa :=
  .seq (.block jBlock) <|
  .seq (.block [.mov .rdx (.reg .r12), .mov .rcx (.reg .r14)]) <|
  .seq mulLoop <|
  .seq (.block [.mov .rdi (.reg .rbx), .mov .rsi (.reg .rdx), .mov .r8 (.reg .r13),
    .alu .add .r8 (.imm 192), .mov .rcx (.reg .r14), .shift .shr .rcx 4]) <|
  .seq xorLoop <|
  .seq (blockMixTo n blockMix [.mov .rdi (.reg .r13), .alu .add .rdi (.imm 192)])
    (.block [.alu .sub .r15 (.imm 1)])

/-- Restoring our caller's registers. -/
def rmEpilogue : List Instr := rmSaved.map fun (r, d) => .mov r (.mem (at_ .r13 d))

end VG.Impl.Scrypt.X86_64
