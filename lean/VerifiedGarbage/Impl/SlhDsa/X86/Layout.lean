module

public import VerifiedGarbage.TCB.X86.Isa
public import VerifiedGarbage.Impl.MlKem.X86.Basic

/-!
# SLH-DSA (SHAKE) on x86 (32-bit): the working space, and code to build code

Every function of the SHAKE parameter sets works in the caller's `scratch`
(64 KiB, `Spec.SlhDsa.scratchWords`), whose base it keeps in `ebx`, laid out
as on x86-64 (`Impl/SlhDsa/X86_64/Layout.lean`), at the offsets below for the
security parameter `n` (16 or 32 bytes):

* `work`, from 0: `thash4`'s working space (`Impl/SlhDsa/X86/Thash4.lean`):
  the Keccak state, and for SHA2 the hash value after `PK.seed`'s block at
  1600;
* the functions' variables, from `oVars`;
* `SK.seed`, `SK.prf`, `PK.seed` and `PK.root`, from `oKeys`;
* the lanes `A`, from `oA`: four of `strideA` bytes, each
  `PK.seed ‖ ADRS ‖ M` for an `F`, `H` or `PRF`;
* the lanes `B`, from `oB`: four of `strideB` bytes, each
  `PK.seed ‖ ADRS ‖ M` for a `T_ℓ`;
* the nodes of a tree, from `oN`;
* the roots of FORS's subtrees, the digest, the digits, the message of a
  layer, the stream state of `H_msg` and `PRF_msg`, the FORS indices, and
  the permutation's working space for `thash4` (`oKeccak`).

The address in a lane is at `n` (`adrsOff`), its fields big-endian as on
x86-64.

With seven usable registers, the functions keep what the constant-time
analysis must know to be public (pointers, loop counters) only in the
callee-saved registers `ebx`, `esi`, `edi` and `ebp`, which every function
here keeps, and in their own arguments on the stack, which they never write:
`thash4` stores secrets where the analysis cannot place them, after which it
knows nothing of memory. Secret values (indices, the digits, the masks'
inputs) and values that are only data (the fields of an address) are kept in
the variables in `scratch`.

Every internal function is a `leaf` (ML-KEM's, `Impl/MlKem/X86/Basic.lean`,
as is `callWith`): it saves its caller's `ebx`, `esi`,
`edi` and `ebp` in a frame of 16 bytes, so that its arguments are at
`[esp + 20 + 4i]`, and reloads them at the end. A call pushes its arguments
in a frame of its own (`callWith`), popped into `eax` when it returns.
-/

@[expose] public section

namespace VG.Impl.SlhDsa.X86

open VG.X86

export VG.Impl.MlKem.X86 (at_ saveRegs restore leaf callWith)

/-- The layout of the working space for the security parameter `n`. -/
structure Layout where
  n : Nat
  /-- `len` of WOTS⁺ (35 or 67 for `lg_w = 4`). -/
  len : Nat

namespace Layout

variable (L : Layout)

def oVars : Nat := 2400
def oKeys : Nat := 3168
/-- `SK.seed`, `SK.prf`, `PK.seed`, `PK.root`, at 32-byte intervals. -/
def oSkSeed : Nat := oKeys
def oSkPrf : Nat := oKeys + 32
def oPkSeed : Nat := oKeys + 64
def oPkRoot : Nat := oKeys + 96
def oA : Nat := 3296
def strideA : Nat := 128
def oB : Nat := 3808
def strideB : Nat := 2208
def oN : Nat := 12640
/-- Room for the 512 nodes of the largest tree, and 8 more that a last
group of four lanes may write past the nodes of a level. -/
def nodeSlots : Nat := 520
def oRoots : Nat := oN + 32 * nodeSlots
def oDigest : Nat := oRoots + 32 * 32
def oDigits : Nat := oDigest + 64
def oMsg : Nat := oDigits + 128
def oStream : Nat := oMsg + 64
/-- The FORS indices, 8 bytes each. -/
def oFidx : Nat := oStream + 768
/-- The permutation's working space for `thash4`, 512 bytes. -/
def oKeccak : Nat := oFidx + 320
/-- A signature key generation computes and discards, `(len + h′)·n` bytes. -/
def oSigTmp : Nat := oKeccak + 512

/-- Where the address of a lane starts. -/
def adrsOff : Nat := L.n
/-- Where the message of a lane starts. -/
def msgOff : Nat := L.n + 32

/-- Lane `k` of the lanes `A`, and of `B`. -/
def laneA (k : Nat) : Nat := oA + strideA * k
def laneB (k : Nat) : Nat := oB + strideB * k

/-- Each function has 128 bytes of variables from `oVars` (`0`:
`wotsLeaves4`, `1`: `xmssTree` and `xmssPk`, `2`: FORS, `3`: the functions
the Rust code calls, `4`: `levels`, `5`: the table of `xmssPk`), 8 bytes
each. -/
def oFrame (f : Nat) : Nat := oVars + 128 * f
def oVar (f i : Nat) : Nat := oFrame f + 8 * i

end Layout

/-! ## Code to build code -/

/-- `++`, grouping to the right. The kernel evaluates the code, and
`(a ++ b) ++ c` has it copy `a` twice. -/
local infixr:65 " +++ " => HAppend.hAppend

/-- `[esp + 20 + 4i]`: argument `i`, in the body of a leaf. -/
def argAt (i : Nat) : MemOp := at_ .esp (20 + 4 * i)

/-- `mov dword [b + d], bswap(v)`: the 32-bit field at `b + d` set to `v`,
big-endian, through `eax`, whose bytes the code builds (`bswap` of the
constant, an immediate). -/
def setField (b : Reg) (d v : Nat) : List Instr :=
  [.mov .eax (.imm (bswap (BitVec.ofNat 32 v))), .store (at_ b d) .eax]

/-- The 32-bit field at `b + d` set to the register `r`, big-endian, through
`eax`. -/
def setFieldR (b : Reg) (d : Nat) (r : Reg) : List Instr :=
  [.mov .eax (.reg r), .bswap .eax, .store (at_ b d) .eax]

/-- The 32-bit field at `b + d` set to the word at `[s + e]`, big-endian,
through `eax`. -/
def setFieldM (b : Reg) (d : Nat) (s : Reg) (e : Nat) : List Instr :=
  [.mov .eax (.mem (at_ s e)), .bswap .eax, .store (at_ b d) .eax]

/-- Copy `w` 4-byte words from `[s + d₁]` to `[t + d₂]`: 16 bytes at a time
through `xmm1` (SSE2 `movdqu`), then the last `w % 4` words through `eax`. -/
def copyWords (t : Reg) (d₂ : Nat) (s : Reg) (d₁ w : Nat) : List Instr :=
  (List.range (w / 4)).flatMap (fun i =>
    [.movdquLoad .xmm1 (at_ s (d₁ + 16 * i)), .movdquStore (at_ t (d₂ + 16 * i)) .xmm1]) +++
  (List.range (w % 4)).flatMap fun i =>
    [.mov .eax (.mem (at_ s (d₁ + 16 * (w / 4) + 4 * i))), .store (at_ t (d₂ + 16 * (w / 4) + 4 * i)) .eax]

/-- Zero `w` 4-byte words at `[t + d]`: `eax` and `xmm0` zeroed, then 16
bytes at a time from `xmm0` (SSE2 `movdqu`), then the last `w % 4` words from
`eax`, which is left zero. -/
def zeroWords (t : Reg) (d w : Nat) : List Instr :=
  [.mov .eax (.imm 0), .xop (.bin .pxor .xmm0 .xmm0)] +++
  (List.range (w / 4)).map (fun i => .movdquStore (at_ t (d + 16 * i)) .xmm0) +++
  (List.range (w % 4)).map fun i => .store (at_ t (d + 16 * (w / 4) + 4 * i)) .eax

/-- `r ← r·n`. -/
def mulN (n : Nat) (r : Reg) : List Instr := [.imul3 r r (BitVec.ofNat 32 n)]

/-- `d ← ebx + o`. -/
def scr (d : Reg) (o : Nat) : List Instr := [.mov d (.reg .ebx), .alu .add d (.imm (BitVec.ofNat 32 o))]

/-- The arguments of `thash4` on the lanes at `ebx + o`, of `stride` bytes,
for messages of `len` bytes, in `eax`, `ecx` and `edx`. -/
def thashArgs (o stride len : Nat) : List Instr :=
  scr .eax o +++ [.mov .ecx (.imm (BitVec.ofNat 32 stride)), .mov .edx (.imm (BitVec.ofNat 32 len))]

/-- A call of the `thash4` named `name`, whose code is `t4`, on those lanes:
`thash4(lanes, stride, len, ks)`, with `work` in `ebx` and `ks` at
`oKeccak`, pushed in a frame of its own before the other arguments'. -/
def thashCall (name : String) (t4 : Prog isa) (o stride len : Nat) : Prog isa :=
  .seq (.block (scr .eax Layout.oKeccak))
    (.frame (.push [.eax]) (.seq (.block (thashArgs o stride len)) (callWith [.edx, .ecx, .eax] name t4))
      (.pop .eax 1))

end VG.Impl.SlhDsa.X86
