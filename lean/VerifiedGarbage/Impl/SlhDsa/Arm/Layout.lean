module

public import VerifiedGarbage.TCB.Arm.Isa

/-!
# SLH-DSA on ARMv7: the working space, and code to build code

Every function of the parameter sets works in the caller's `scratch` (64 KiB,
`Spec.SlhDsa.scratchWords`), whose base it keeps in `r4`, laid out at the
offsets below, as on AArch64 (`Impl/SlhDsa/AArch64/Layout.lean`), but placed
for ARMv7's addressing: a load or store carries an offset below 4096
(`ldr`, `str`, `ldrb`, `strb`), so everything the code addresses from `r4`
with an immediate is below 4096 (the working space of `thash4`, the frames,
the keys, the digest, the digits, the message of a layer, the FORS indices,
the sponge's state and its working space, and the lanes `A`); the lanes `B`,
the nodes, the subtree roots and the signature key generation discards are
addressed from a register the code first points at them (`lea`):

* `work`, from 0: `thash4`'s working space, 1024 bytes, with the SHA2
  parameter sets' hash value after `PK.seed`'s block at `oMid`;
* the frames of the internal functions, from `oVars`, `frameLen` bytes each;
* the frame of the functions the Rust code calls, `oTop`, which no internal
  function changes;
* `SK.seed`, `SK.prf`, `PK.seed` and `PK.root`, from `oKeys`, 32 bytes apart;
* the digest, the digits, the message of a layer, the FORS indices (4 bytes
  each) and the sponge's state (200 bytes) and working space (640 bytes);
* the lanes `A`, from `oA`: four of `strideA` bytes, each
  `PK.seed ‖ ADRS ‖ M` for an `F`, `H` or `PRF` (`M` of at most `2n` bytes,
  from `n + 32`);
* the lanes `B`, from `oB`: four of `strideB` bytes, each
  `PK.seed ‖ ADRS ‖ M` for a `T_ℓ` (`M` of `len·n` or `k·n` bytes);
* the nodes of a tree, from `oN`, `nodeSlots` of `n` bytes, the roots of
  FORS's subtrees, and the signature key generation computes and discards.

The address in a lane is at `n` (`adrsOff`): its layer address in bytes 0–3,
tree address 4–15, type 16–19, key pair address 20–23, chain address or tree
height 24–27, hash address or tree index 28–31, each big-endian.

The code keeps every public value it addresses memory with, or branches on,
in a register (its loop counters and pointers in callee-saved registers,
`r4`–`r11`, which its callees keep), and values in memory (the frames'
parameters, the digest, the digits, the indices) reach only data and masks.
The temporaries are `r0`–`r3` and `r12`, and `lr` once it is saved, which no
value outlives a call in.
-/

@[expose] public section

namespace VG.Impl.SlhDsa.Arm

open VG.Arm

/-- The layout of the working space for the security parameter `n`. -/
structure Layout where
  n : Nat
  /-- `len` of WOTS⁺ (35, 51 or 67 for `lg_w = 4`). -/
  len : Nat

namespace Layout

variable (L : Layout)

/-- The size of `thash4`'s working space, at the start of `scratch`. -/
def workLen : Nat := 1024
/-- In `work`, past what `thash4` writes (904 bytes): the hash value of
SHA-256 after the block `PK.seed ‖ toByte(0, 64 − n)`, its words
little-endian, which the SHA2 parameter sets' functions the Rust code calls
compute once (`Thash4Sha2.midInit`) and SHA2's `thash4` reads. -/
def oMid : Nat := 928
/-- The frames, `frameLen` bytes each: `0`: `wotsLeaves4`, `1`: `xmssTree`
and `xmssPk`, `2`: `forsSign` and `forsPk`, `3`: `levels`. -/
def oVars : Nat := 1024
def frameLen : Nat := 64
/-- The frame of the functions the Rust code calls: the saved registers, and
`M′`'s two header bytes at `oHdr`. -/
def oTop : Nat := 1280
def oHdr : Nat := oTop + 48
/-- `SK.seed`, `SK.prf`, `PK.seed`, `PK.root`, `n` bytes each, 32 apart. -/
def oKeys : Nat := 1344
def oSkSeed : Nat := oKeys
def oSkPrf : Nat := oKeys + 32
def oPkSeed : Nat := oKeys + 64
def oPkRoot : Nat := oKeys + 96
def oDigest : Nat := 1472
def oDigits : Nat := 1536
def oMsg : Nat := 1664
/-- The FORS indices, 4 bytes each. -/
def oFidx : Nat := 1728
/-- The Keccak state of the sponge (200 bytes), and its working space (640). -/
def oStream : Nat := 1888
def oA : Nat := 2752
def strideA : Nat := 128
def oB : Nat := 3264
def strideB : Nat := 2208
def oN : Nat := 12096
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

/-- Frame `f`: the saved registers (slots 0 to 8), then the function's
variables in memory, 4 bytes each, from 40. -/
def oFrame (f : Nat) : Nat := oVars + frameLen * f
def oSave (f i : Nat) : Nat := oFrame f + 4 * i
def oVar (f i : Nat) : Nat := oFrame f + 40 + 4 * i

end Layout

/-! ## Code to build code -/

/-- `mov d, n`. -/
def mov (d n : Reg) : Instr := .mov d (.reg n)

/-- `d ← v` (below `2³²`): a `mov` or `mvn` of an encodable immediate, or a
`movw` and, if the high half is nonzero, a `movt`. -/
def movI (d : Reg) (v : Nat) : List Instr :=
  let b := BitVec.ofNat 32 v
  if encodable b then [.mov d (.imm b)]
  else if encodable (~~~b) then [.mvn d (.imm (~~~b))]
  else .movw d (b.extractLsb' 0 16) :: (if v / 65536 % 65536 = 0 then [] else [.movt d (b.extractLsb' 16 16)])

/-- `d ← b + off` (for `d ≠ b` if `off` is not an encodable immediate). -/
def lea (d b : Reg) (off : Nat) : List Instr :=
  if off = 0 then [mov d b]
  else if encodable (BitVec.ofNat 32 off) then [.dp .add d b (.imm (BitVec.ofNat 32 off))]
  else movI d off ++ [.dp .add d b (.reg d)]

/-- `d ← d + v` for an encodable `v`, or through `tmp`. -/
def addI (d : Reg) (v : Nat) (tmp : Reg) : List Instr :=
  if encodable (BitVec.ofNat 32 v) then [.dp .add d d (.imm (BitVec.ofNat 32 v))]
  else movI tmp v ++ [.dp .add d d (.reg tmp)]

/-- `subs d, n, #v` for an encodable `v`, or through `tmp`: sets Z if
`n = v`. -/
def subsI (d n : Reg) (v : Nat) (tmp : Reg) : List Instr :=
  if encodable (BitVec.ofNat 32 v) then [.subs d n (.imm (BitVec.ofNat 32 v))]
  else movI tmp v ++ [.subs d n (.reg tmp)]

/-- `d ← d - v`, by `sub`s of encodable immediates: the bytes of `v` at even
positions, from the lowest. -/
def subChunks (d : Reg) (v : Nat) : List Instr :=
  go v 0 16
where
  go : Nat → Nat → Nat → List Instr
  | _, _, 0 => []
  | v, sh, fuel + 1 =>
    if v = 0 then []
    else if v % 4 = 0 then go (v / 4) (sh + 2) fuel
    else .dp .sub d d (.imm (BitVec.ofNat 32 ((v % 256) * 2 ^ sh))) :: go (v / 256) (sh + 8) fuel

/-- Save the registers `rs` (callee-saved, or `lr`) in the slots `o`,
`o + 4`, … of `scratch` in `b`. -/
def saveRegsAt (o : Nat) (b : Reg) (rs : List Reg) : List Instr :=
  rs.zipIdx.map fun (r, i) => .str r b (o + 4 * i)

/-- Restore them from `scratch` in `r4` (`r4`, the base, last, if it is one
of them). -/
def restoreRegsAt (o : Nat) (rs : List Reg) : List Instr :=
  (rs.zipIdx.filter (·.1 != .r4)).map (fun (r, i) => .ldr r .r4 (o + 4 * i)) ++
    (rs.zipIdx.filter (·.1 == .r4)).map (fun (r, i) => .ldr r .r4 (o + 4 * i))

/-- Save `rs` in frame `f`, with `scratch` in `b`. -/
def saveRegs (f : Nat) (b : Reg) (rs : List Reg) : List Instr := saveRegsAt (Layout.oSave f 0) b rs

/-- Restore them from frame `f`. -/
def restoreRegs (f : Nat) (rs : List Reg) : List Instr := restoreRegsAt (Layout.oSave f 0) rs

/-- The 32-bit value `v` with its bytes reversed: what a big-endian field
holding `v` reads as little-endian. -/
def bswap32 (v : Nat) : Nat :=
  (v % 256) * 2 ^ 24 + (v / 256 % 256) * 2 ^ 16 + (v / 65536 % 256) * 256 + v / 2 ^ 24 % 256

/-- The 32-bit field at `b + d` set to `v` (below `2³²`), big-endian, through `r12`. -/
def setField (b : Reg) (d v : Nat) : List Instr := movI .r12 (bswap32 v) ++ [.str .r12 b d]

/-- The 32-bit field at `b + d` set to `r`, big-endian, through `r12`. -/
def setFieldR (b : Reg) (d : Nat) (r : Reg) : List Instr := [.rev .r12 r, .str .r12 b d]

/-- Copy `w` 4-byte words from `[s + d₁]` to `[t + d₂]`, through `r12`. -/
def copyWords (t : Reg) (d₂ : Nat) (s : Reg) (d₁ w : Nat) : List Instr :=
  (List.range w).flatMap fun i => [.ldr .r12 s (d₁ + 4 * i), .str .r12 t (d₂ + 4 * i)]

/-- Zero `w` 4-byte words at `[t + d]`, with the zeroed `r12`. -/
def zeroWords (t : Reg) (d w : Nat) : List Instr :=
  .mov .r12 (.imm 0) :: (List.range w).map fun i => .str .r12 t (d + 4 * i)

/-- `r ← r·n` (`n` 16, 24 or 32). -/
def mulN (n : Nat) (r : Reg) : List Instr :=
  if n = 24 then [.dp .add r r (.shifted r .lsl 1), .mov r (.shifted r .lsl 3)]
  else [.mov r (.shifted r .lsl (if n = 16 then 4 else 5))]

/-- `r ← -((r - 1) ≫ 31)`: all ones if `r` was 0, and zero if it was
positive and below `2³¹`. -/
def maskZero (r : Reg) : List Instr :=
  [.dp .sub r r (.imm 1), .mov r (.shifted r .lsr 31), .dp .sub r r (.imm 1), .mvn r (.reg r)]

/-- The arguments of `thash4` on the `count` lanes at `r4 + o`, of `stride`
bytes, for messages of `len` bytes, each output written over the message
from `msgOff` on, with `work` at `r4`. -/
def thashArgs (o stride len count : Nat) : List Instr :=
  lea .r0 .r4 o ++ movI .r1 stride ++ movI .r2 len ++ [.mov .r3 (.imm (BitVec.ofNat 32 count))]

/-- A call of `thash4`, named `name`, on those lanes, four unless `count`
says otherwise. -/
def thashCall (name : String) (t4 : Prog isa) (o stride len : Nat) (count : Nat := 4) : Prog isa :=
  .seq (.block (thashArgs o stride len count)) (.call name t4)

end VG.Impl.SlhDsa.Arm
