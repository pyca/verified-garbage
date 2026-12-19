module

public import VerifiedGarbage.Impl.SlhDsa.PPC64LE.Thash4

/-!
# SLH-DSA (SHAKE) on PPC64LE: the working space, and code to build code

Every function of the SHAKE parameter sets works in the caller's `scratch`
(64 KiB, `Spec.SlhDsa.scratchWords`), whose base it keeps in `r19`, laid out
as on AArch64 (`Impl/SlhDsa/AArch64/Layout.lean`), at offsets below 32768,
the reach of a D-form load or store's displacement, every region 16-byte
aligned:

* `work`, from 0: `thash4`'s working space (`Impl/SlhDsa/PPC64LE/Thash4.lean`),
  1024 bytes;
* the frames of the internal functions, from `oVars`;
* the frame of the functions the Rust code calls, `oTop`, which no internal
  function changes;
* `SK.seed`, `SK.prf`, `PK.seed` and `PK.root`, from `oKeys`;
* the digest, the digits, the message of a layer, the FORS indices and the
  stream state of `H_msg` and `PRF_msg`;
* the lanes `A`, from `oA`: four of `strideA` bytes, each
  `PK.seed ‖ ADRS ‖ M` for an `F`, `H` or `PRF`;
* the lanes `B`, from `oB`: four of `strideB` bytes, each
  `PK.seed ‖ ADRS ‖ M` for a `T_ℓ`;
* the nodes of a tree, from `oN`, the roots of FORS's subtrees, and the
  signature key generation computes and discards.

The address in a lane is at `n` (`adrsOff`), its fields big-endian, which
the code stores byte-reversed (`stwbrx`, `stdbrx`) or as constants whose
bytes it reverses first (`bswap32`).

The code keeps every public value it addresses memory with, or branches on,
in a register (its loop counters and pointers in callee-saved registers,
which its callees keep), never in memory, so that an analysis that treats
memory as secret can follow them. Temporaries are `r0` and `r6`–`r12`, which
no value outlives a call in (a call may change `r0`, `r11` and `r12`). A
function that calls another saves its return address (`mflr`) with the
callee-saved registers it uses, and restores it (`mtlr`) before it returns.
-/

@[expose] public section

namespace VG.Impl.SlhDsa.PPC64LE

open VG.PPC64LE
open VG.Impl.SlhDsa.PPC64LE.Thash4 (mov)

/-- The layout of the working space for the security parameter `n`. -/
structure Layout where
  n : Nat
  /-- `len` of WOTS⁺ (35, 51 or 67 for `lg_w = 4`). -/
  len : Nat

namespace Layout

variable (L : Layout)

/-- The frames, `frameLen` bytes each: `0`: `wotsLeaves4`, `1`: `xmssTree`
and `xmssPk`, `2`: `forsSign` and `forsPk`, `3`: `levels`. -/
def oVars : Nat := 1024
def frameLen : Nat := 128
/-- The frame of the functions the Rust code calls: the saved registers, and
`M′`'s two header bytes at `oHdr`. -/
def oTop : Nat := 1536
def oHdr : Nat := oTop + 96
/-- `SK.seed`, `SK.prf`, `PK.seed`, `PK.root`, `n` bytes each (as the private key). -/
def oKeys : Nat := 1664
def oSkSeed : Nat := oKeys
def oSkPrf : Nat := oKeys + 32
def oPkSeed : Nat := oKeys + 64
def oPkRoot : Nat := oKeys + 96
def oDigest : Nat := 1792
def oDigits : Nat := 1856
def oMsg : Nat := 1984
/-- The FORS indices, 8 bytes each. -/
def oFidx : Nat := 2048
/-- The Keccak state of the sponge (200 bytes), and its working space (640). -/
def oStream : Nat := 2368
def oA : Nat := 3216
def strideA : Nat := 128
def oB : Nat := 3728
def strideB : Nat := 2208
def oN : Nat := 12560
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

/-- Frame `f`: the saved registers and the return address (slots 0 to
10), then the function's variables in memory, 8 bytes each, from 88. -/
def oFrame (f : Nat) : Nat := oVars + frameLen * f
def oSave (f i : Nat) : Nat := oFrame f + 8 * i
def oVar (f i : Nat) : Nat := oFrame f + 88 + 8 * i

end Layout

/-! ## Code to build code -/

/-- Save the return address, through `r0`, after the slots of the
registers `rs` (callee-saved), and them in the slots `o`, `o + 8`, … of
`scratch` in `b`: the return address first, so that `mflr` reads it as the
function was entered. -/
def saveRegsAt (o : Nat) (b : Reg) (rs : List Reg) : List Instr :=
  [.mflr .r0, .store .d .r0 b (o + 8 * rs.length)] ++ rs.zipIdx.map (fun (r, i) => .store .d r b (o + 8 * i))

/-- Restore the return address and them from `scratch` in `r19` (`r19`,
the base, last, if it is one of them). -/
def restoreRegsAt (o : Nat) (rs : List Reg) : List Instr :=
  [.load .d .r0 .r19 (o + 8 * rs.length), .mtlr .r0] ++
    (rs.zipIdx.filter (·.1 != .r19)).map (fun (r, i) => .load .d r .r19 (o + 8 * i)) ++
    (rs.zipIdx.filter (·.1 == .r19)).map (fun (r, i) => .load .d r .r19 (o + 8 * i))

/-- Save `rs` in frame `f`, with `scratch` in `b`. -/
def saveRegs (f : Nat) (b : Reg) (rs : List Reg) : List Instr := saveRegsAt (Layout.oSave f 0) b rs

/-- Restore them from frame `f`. -/
def restoreRegs (f : Nat) (rs : List Reg) : List Instr := restoreRegsAt (Layout.oSave f 0) rs

/-- `d ← v` (below `2³²`): `li` below `2¹⁵`, else `li`, `oris` and `ori`. -/
def movV (d : Reg) (v : Nat) : List Instr :=
  if v < 2 ^ 15 then [.li d v]
  else [.li d 0, .oris d d (BitVec.ofNat 16 (v / 65536)), .ori d d (BitVec.ofNat 16 v)]

/-- `d ← b + off` (for `d ≠ b` if `off ≥ 2¹⁵`). -/
def lea (d b : Reg) (off : Nat) : List Instr :=
  if off < 2 ^ 15 then [.addi d b off] else movV d off ++ [.add d b d]

/-- The 32-bit value `v` with its bytes reversed: what a big-endian field
holding `v` reads as little-endian. -/
def bswap32 (v : Nat) : Nat :=
  (v % 256) * 2 ^ 24 + (v / 256 % 256) * 2 ^ 16 + (v / 65536 % 256) * 256 + v / 2 ^ 24 % 256

/-- The low 32 bits of `r9` set to `u < 2³²`: `li` below `2¹⁵`, else `lis`
and, unless its low 16 bits are 0, `ori` (whose high 32 bits, which `stw`
does not store, `lis` fills with the sign). -/
def movW9 (u : Nat) : List Instr :=
  if u < 2 ^ 15 then [.li .r9 u]
  else if u % 65536 = 0 then [.lis .r9 (BitVec.ofNat 16 (u / 65536))]
  else [.lis .r9 (BitVec.ofNat 16 (u / 65536)), .ori .r9 .r9 (BitVec.ofNat 16 u)]

/-- The 32-bit field at `b + d` set to `v` (below `2³²`), big-endian, through `r9`. -/
def setField (b : Reg) (d v : Nat) : List Instr := movW9 (bswap32 v) ++ [.store .w .r9 b d]

/-- The 32-bit field at `b + d` set to the low 32 bits of `r`, big-endian
(`stwbrx`), with the offset in `r9`. -/
def setFieldR (b : Reg) (d : Nat) (r : Reg) : List Instr := [.li .r9 d, .storeRev .w r b .r9]

/-- Copy `w` doublewords from `[s + d₁]` to `[t + d₂]` through `r7`. -/
def copyWords (t : Reg) (d₂ : Nat) (s : Reg) (d₁ w : Nat) : List Instr :=
  (List.range w).flatMap fun i => [.load .d .r7 s (d₁ + 8 * i), .store .d .r7 t (d₂ + 8 * i)]

/-- Zero `w ≥ 1` doublewords at `[t]`, in a loop: `r7` = 0, `r9` the
doubleword's address, `r8` the doublewords left. -/
def zeroLoop (t : Reg) (w : Nat) : Prog isa :=
  .seq (.block [.li .r7 0, .li .r8 w, .addi .r9 t 0])
    (.loop (.block [.store .d .r7 .r9 0, .addi .r9 .r9 8, .subi .r8 .r8 1]) (.nonzero .d .r8))

/-- `r ← r·n` (`n` 16, 24 or 32), through `tmp`. -/
def mulN (n : Nat) (r tmp : Reg) : List Instr :=
  if n = 24 then [.lsl tmp r 3, .lsl r r 4, .add r r tmp]
  else [.lsl r r (if n = 16 then 4 else 5)]

/-- `r ← -((r - 1) ≫ 63)`, through `tmp`: all ones if `r` was 0, and zero if
it was positive and below `2⁶³`. -/
def maskZero (r tmp : Reg) : List Instr :=
  [.subi r r 1, .lsr .d r r 63, .li tmp 0, .sub r tmp r]

/-- Word `w` of `dst` replaced by that of `src + d₁` under the mask in
`r12` (all ones or zero), through `r7` and `r8`. -/
def selWord (dst src : Reg) (d₁ w : Nat) : List Instr :=
  [.load .d .r8 dst (8 * w), .load .d .r7 src (d₁ + 8 * w), .logic .xor .r7 .r7 .r8,
    .logic .and .r7 .r7 .r12, .logic .xor .r8 .r8 .r7, .store .d .r8 dst (8 * w)]

/-- The arguments of `thash4` on the lanes at `r19 + o`, of `stride` bytes,
for messages of `len` bytes, each output written over the message from
`msgOff` on, with `work` at `r19`. -/
def thashArgs (L : Layout) (o stride len : Nat) : List Instr :=
  lea .r3 .r19 o ++ [.li .r4 stride, .li .r5 len, .addi .r6 .r3 L.msgOff, mov .r7 .r19]

/-- A call of `thash4`, named `name`, on those lanes. -/
def thashCall (L : Layout) (name : String) (t4 : Prog isa) (o stride len : Nat) : Prog isa :=
  .seq (.block (thashArgs L o stride len)) (.call name t4)

end VG.Impl.SlhDsa.PPC64LE
