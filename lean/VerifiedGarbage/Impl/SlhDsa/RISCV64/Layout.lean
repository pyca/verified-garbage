module

public import VerifiedGarbage.Impl.SlhDsa.RISCV64.Thash4
public import VerifiedGarbage.Impl.Words.RISCV64
public import VerifiedGarbage.Impl.Words64.RISCV64

/-!
# SLH-DSA on RISC-V: the working space, and code to build code

Every function works in the caller's `scratch` (64 KiB,
`Spec.SlhDsa.scratchWords`), whose base it keeps in `s2`, laid out at the
offsets below for the security parameter `n` (16, 24 or 32 bytes), as on
AArch64 (`Impl/SlhDsa/AArch64/Layout.lean`), but placed for RISC-V's
addressing: a load or store takes a displacement below 2048, so what the
code addresses from `s2` with a displacement (the frames, the keys, the
digest, the digits, the message of a layer, the FORS indices, the lanes `A`)
is below 2048, and every other region (`thash4`'s working space, the lanes
`B`, the nodes) is addressed from a register the code first points into it
(`lea`). Every region is 8-byte aligned, and every doubleword the code moves
within `scratch` is too.

* the frames of the internal functions, from `oVars`;
* the frame of the functions the Rust code calls, `oTop`, which no internal
  function changes, and `M′`'s two header bytes at `oHdr`;
* `SK.seed`, `SK.prf`, `PK.seed` and `PK.root`, from `oKeys`;
* the digest, the digits, the message of a layer;
* the lanes `A`, from `oA`: four of `strideA` bytes, each
  `PK.seed ‖ ADRS ‖ M` for an `F`, `H` or `PRF` (`M` of at most `2n` bytes,
  from `n + 32`);
* the FORS indices and the Keccak state of `H_msg` and `PRF_msg`;
* `thash4`'s working space, from `oW` (`Impl/SlhDsa/RISCV64/Thash4.lean`);
* the lanes `B`, from `oB`: four of `strideB` bytes, each
  `PK.seed ‖ ADRS ‖ M` for a `T_ℓ` (`M` of `len·n` or `k·n` bytes);
* the nodes of a tree, from `oN`, `nodeSlots` of `n` bytes, the roots of
  FORS's subtrees, and the signature key generation computes and discards.

The address in a lane is at `n` (`adrsOff`), as on AArch64.

The buffers of the Rust code (the seeds, the keys, the message, the
signature) may be at any address, and the model faults on a misaligned
access, so the code reads and writes them a byte at a time
(`copyWordsU`, `copyWordsUD`, `zeroBytesL`, and the masked XORs into the
signature).

The code keeps every public value it addresses memory with, or branches on,
in a register (its loop counters and pointers in callee-saved registers
`s2`–`s11`, which its callees keep), never in memory. Temporaries are
`t0`–`t6` and `a4`–`a7`, which no value outlives a call in.
-/

@[expose] public section

namespace VG.Impl.SlhDsa.RISCV64

open VG.RISCV64
open VG.Impl.SlhDsa.RISCV64.Thash4 (mov)
open VG.Impl.Words.RISCV64 (li32 storeBE)
open VG.Impl.Words64.RISCV64 (loadLE64 storeLE64)

/-- The layout of the working space for the security parameter `n`. -/
structure Layout where
  n : Nat
  /-- `len` of WOTS⁺ (35, 51 or 67 for `lg_w = 4`). -/
  len : Nat

namespace Layout

variable (L : Layout)

/-- The frames, `frameLen` bytes each: `0`: `wotsLeaves4`, `1`: `xmssTree`
and `xmssPk`, `2`: `forsSign` and `forsPk`, `3`: `levels`. -/
def oVars : Nat := 0
def frameLen : Nat := 128
/-- The frame of the functions the Rust code calls: the saved registers, and
`M′`'s two header bytes at `oHdr`. -/
def oTop : Nat := 512
def oHdr : Nat := oTop + 96
/-- `SK.seed`, `SK.prf`, `PK.seed`, `PK.root`, `n` bytes each (as the private key). -/
def oKeys : Nat := 640
def oSkSeed : Nat := oKeys
def oSkPrf : Nat := oKeys + 32
def oPkSeed : Nat := oKeys + 64
def oPkRoot : Nat := oKeys + 96
def oDigest : Nat := 768
def oDigits : Nat := 832
def oMsg : Nat := 960
def oA : Nat := 1024
def strideA : Nat := 128
/-- The FORS indices, 8 bytes each. -/
def oFidx : Nat := 1536
/-- The Keccak state of the sponge (200 bytes). -/
def oStream : Nat := 1824
/-- `thash4`'s working space. -/
def oW : Nat := 2048
/-- The size of `thash`'s working space: what the SHAKE `thash` writes
(`Thash4.oSave` and after it), then the SHA2 `thash`'s hash value after
`PK.seed`'s block (`Thash4Sha2.oMid`). -/
def workLen : Nat := 1440
def oB : Nat := oW + workLen
def strideB : Nat := 2208
def oN : Nat := oB + 4 * strideB
/-- Room for the 512 nodes of the largest tree, and 8 more that a last
group of four lanes may write past the nodes of a level. -/
def nodeSlots : Nat := 520
def oRoots : Nat := oN + 32 * nodeSlots
/-- A signature key generation computes and discards, `(len + h′)·n` bytes. -/
def oSigTmp : Nat := oRoots + 32 * 32
/-- The end of what the functions use. -/
def oEnd : Nat := oSigTmp + 2432

/-- Where the address of a lane starts. -/
def adrsOff : Nat := L.n
/-- Where the message of a lane starts. -/
def msgOff : Nat := L.n + 32

/-- Lane `k` of the lanes `A`, and of `B`. -/
def laneA (k : Nat) : Nat := oA + strideA * k
def laneB (k : Nat) : Nat := oB + strideB * k

/-- Frame `f`: the saved registers (slots 0 to 10), then the function's
variables in memory, 8 bytes each, from 88. -/
def oFrame (f : Nat) : Nat := oVars + frameLen * f
def oSave (f i : Nat) : Nat := oFrame f + 8 * i
def oVar (f i : Nat) : Nat := oFrame f + 88 + 8 * i

end Layout

/-! ## Code to build code -/

/-- Save the registers `rs` (callee-saved, or `ra`) in the slots `o`,
`o + 8`, … of `scratch` in `b`. -/
def saveRegsAt (o : Nat) (b : Reg) (rs : List Reg) : List Instr :=
  rs.zipIdx.map fun (r, i) => .store .d r b (o + 8 * i)

/-- Restore them from `scratch` in `s2` (`s2`, the base, last, if it is one
of them). -/
def restoreRegsAt (o : Nat) (rs : List Reg) : List Instr :=
  (rs.zipIdx.filter (·.1 != .s2)).map (fun (r, i) => .load .d r .s2 (o + 8 * i)) ++
    (rs.zipIdx.filter (·.1 == .s2)).map (fun (r, i) => .load .d r .s2 (o + 8 * i))

/-- Save `rs` in frame `f`, with `scratch` in `b`. -/
def saveRegs (f : Nat) (b : Reg) (rs : List Reg) : List Instr := saveRegsAt (Layout.oSave f 0) b rs

/-- Restore them from frame `f`. -/
def restoreRegs (f : Nat) (rs : List Reg) : List Instr := restoreRegsAt (Layout.oSave f 0) rs

/-- `d ← v`, for `v < 2³¹`: an `li` below 2048, else `lui` and `addiw`. -/
def movV (d : Reg) (v : Nat) : List Instr :=
  if v < 2048 then [.li d v] else li32 d (BitVec.ofNat 32 v)

/-- `d ← 2³² - 1`. -/
def movOnes32 (d : Reg) : List Instr := [.li d (-1), .shift .srl .d d d 32]

/-- `d ← b + off` (for `off < 2³¹`, and `d ≠ b` if `off ≥ 2048`). -/
def lea (d b : Reg) (off : Nat) : List Instr :=
  if off < 2048 then [.addi d b off] else movV d off ++ [.add d b d]

/-- The 32-bit value `v` with its bytes reversed: what a big-endian field
holding `v` reads as little-endian. -/
def bswap32 (v : Nat) : Nat :=
  (v % 256) * 2 ^ 24 + (v / 256 % 256) * 2 ^ 16 + (v / 65536 % 256) * 256 + v / 2 ^ 24 % 256

/-- The 32-bit field at `b + d` set to `v` (below `2³²`), big-endian, through
`t0`: its bytes reversed, stored as a word (`d` a multiple of 4). -/
def setField (b : Reg) (d v : Nat) : List Instr :=
  (if bswap32 v < 2048 then [.li .t0 (bswap32 v)] else li32 .t0 (BitVec.ofNat 32 (bswap32 v))) ++
    [.store .w .t0 b d]

/-- The 32-bit field at `b + d` set to the low 32 bits of `r`, big-endian, a
byte at a time through `t0`. -/
def setFieldR (b : Reg) (d : Nat) (r : Reg) : List Instr := storeBE 4 r .t0 b d

/-- Copy `w` doublewords from `[s + d₁]` to `[t + d₂]` through `t6`; both
8-byte aligned. -/
def copyWords (t : Reg) (d₂ : Nat) (s : Reg) (d₁ w : Nat) : List Instr :=
  (List.range w).flatMap fun i => [.load .d .t6 s (d₁ + 8 * i), .store .d .t6 t (d₂ + 8 * i)]

/-- Copy `w` doublewords from `[s + d₁]`, at any address, a byte at a time,
to `[t + d₂]`, 8-byte aligned, through `a5`–`a7`. -/
def copyWordsU (t : Reg) (d₂ : Nat) (s : Reg) (d₁ w : Nat) : List Instr :=
  (List.range w).flatMap fun i =>
    loadLE64 .a5 .a6 .a7 s (d₁ + 8 * i) ++ ([.store .d .a5 t (d₂ + 8 * i)] : List Instr)

/-- Copy `w` doublewords from `[s + d₁]`, 8-byte aligned, to `[t + d₂]`, at
any address, a byte at a time, through `a5`–`a7`. -/
def copyWordsUD (t : Reg) (d₂ : Nat) (s : Reg) (d₁ w : Nat) : List Instr :=
  (List.range w).flatMap fun i =>
    (.load .d .a5 s (d₁ + 8 * i) : Instr) :: storeLE64 .a5 .a6 .a7 t (d₂ + 8 * i)

/-- Zero `w` doublewords at `[t + d]`, 8-byte aligned, with the zeroed `t6`. -/
def zeroWords (t : Reg) (d w : Nat) : List Instr :=
  .li .t6 0 :: (List.range w).map fun i => .store .d .t6 t (d + 8 * i)

/-- Zero the `b` bytes at `t` (at any address, `0 < b < 2048`), a byte at a
time in a loop from the last, with the zeroed `z`, through the address `a`,
which starts past the bytes and ends at `t`. -/
def zeroBytesL (t z a : Reg) (b : Nat) : Prog isa :=
  .seq (.block [.li z 0, .addi a t b]) (.loop (.block [.addi a a (-1), .store .b z a 0]) (.ne a t))

/-- `r ← r·n` (`n` 16, 24 or 32), through `tmp`. -/
def mulN (n : Nat) (r tmp : Reg) : List Instr :=
  if n = 24 then [.shift .sll .d tmp r 3, .shift .sll .d r r 4, .add r r tmp]
  else [.shift .sll .d r r (if n = 16 then 4 else 5)]

/-- `r ← -((r - 1) ≫ 63)`, through `tmp`: all ones if `r` was 0, and zero if
it was positive and below `2⁶³`. -/
def maskZero (r tmp : Reg) : List Instr :=
  [.addi r r (-1), .shift .srl .d r r 63, .li tmp 0, .sub r tmp r]

/-- Copy bytes from `src` to `dst` (each at any address), a byte at a time
through `tmp`, both advanced, until `dst` reaches `e`. -/
def copyLoop (src dst e tmp : Reg) : Prog isa :=
  .loop (.block [.load .b tmp src 0, .store .b tmp dst 0, .addi src src 1, .addi dst dst 1]) (.ne dst e)

/-- The `n` bytes (`0 < n < 2048`) from `src` on (at any address) copied to
`dst + o` (`o < 2048`), a byte at a time in a loop (`copyLoop`, through
`a5`–`a7`, `src` advanced). -/
def copyN (src dst : Reg) (o n : Nat) : Prog isa :=
  .seq (.block [.addi .a6 dst o, .addi .a7 .a6 n]) (copyLoop src .a6 .a7 .a5)

/-- The `K` strings of `n` bytes (`0 < n < 2048`) from `src` on (at any
address) copied to `base + o + 32c` for `c < K`, each by `copyLoop`, with
`dst` and `e` set for it; `src` ends past them. -/
def copyIn (src dst e tmp base : Reg) (o n : Nat) : Nat → Prog isa
  | 0 => .block []
  | K + 1 => .seq (copyIn src dst e tmp base o n K)
      (.seq (.block [.addi dst base (o + 32 * K), .addi e dst n]) (copyLoop src dst e tmp))

/-- The `K` strings of `n` bytes at `base + o + 32c` for `c < K` copied to
`dst` on (at any address), each by `copyLoop`, with `src` and `e` set for
it; `dst` ends past them. -/
def copyOut (src dst e tmp base : Reg) (o n : Nat) : Nat → Prog isa
  | 0 => .block []
  | K + 1 => .seq (copyOut src dst e tmp base o n K)
      (.seq (.block [.addi src base (o + 32 * K), .addi e dst n]) (copyLoop src dst e tmp))

/-- The doubleword at `[b + d]`, at any address, XORed with `v` under the
mask `m` (all ones or zero): `[b + d] ⊕= v ∧ m`, a byte at a time, through
`a5`–`a7`; `v` is clobbered. -/
def xorMaskedU (b : Reg) (d : Nat) (v m : Reg) : List Instr :=
  [.logic .and v v m] ++ loadLE64 .a5 .a6 .a7 b d ++ [.logic .xor .a5 .a5 v] ++ storeLE64 .a5 .a6 .a7 b d

/-- The doubleword at `[b + d]`, at any address, replaced by `v` under the
mask `m` (all ones or zero): `[b + d] ⊕= (v ⊕ [b + d]) ∧ m`, a byte at a time,
through `a5`–`a7`; `v` is clobbered. -/
def selMaskedU (b : Reg) (d : Nat) (v m : Reg) : List Instr :=
  loadLE64 .a5 .a6 .a7 b d ++ [.logic .xor v v .a5, .logic .and v v m, .logic .xor .a5 .a5 v] ++
    storeLE64 .a5 .a6 .a7 b d

/-- The arguments of `thash4` on the lanes at `s2 + o`, of `stride` bytes,
for messages of `len` bytes, each output written over the message from
`msgOff` on, with `work` at `s2 + oW`. -/
def thashArgs (L : Layout) (o stride len : Nat) : List Instr :=
  lea .a0 .s2 o ++ movV .a1 stride ++ movV .a2 len ++ [.addi .a3 .a0 L.msgOff] ++ lea .a4 .s2 Layout.oW

/-- A call of `thash4`, named `name`, on those lanes. -/
def thashCall (L : Layout) (name : String) (t4 : Prog isa) (o stride len : Nat) : Prog isa :=
  .seq (.block (thashArgs L o stride len)) (.call name t4)

end VG.Impl.SlhDsa.RISCV64
