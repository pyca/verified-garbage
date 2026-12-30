module

public import VerifiedGarbage.Impl.VBlocks.PPC64LE
public import VerifiedGarbage.Impl.Sm4.Lin

/-!
# SM4 on PPC64LE's vector registers

Four blocks at a time: `X₀ … X₃`, the words of the state, are vectors, whose
word `e` belongs to block `e`. SM4's S-box is affine-equivalent to the AES
S-box (`Impl/Sm4/Circuit.lean`): `S(x) = A_out(S_AES(A_in(x)))` for affine
maps `A_in` and `A_out` on bytes. An affine map on a byte is the XOR of a
table of its low nibble and a table of its high nibble, each of sixteen
bytes, which `vperm` looks up for every byte of a register at once (`inLo`,
`inHi`, `outLo`, `outHi`, the constants folded into the low tables), and
`vsbox` is the AES S-box on every byte. `vperm` reads the low five bits of an
index byte, and with the same table as both its operands the fifth does
nothing: the low nibbles need no mask, and the high ones only a rotation of
the words by four bits (`affine`). No address or branch depends on the key or
the data.

Group `j` of four blocks has its state in the vector-scalar registers `xr (4
j) … xr (4 j + 3)`, of which only `xxlogic` reads and writes: all sixteen
words of four groups fit in `vs0`–`vs13`, `v18` and `v19`. A round replaces
the oldest of its four words (`vround`), so that the words' registers turn in
place, and `rounds1 n` runs a round of the first `n` groups:

* `vg_sm4_crypt_prepared` (`Prepared.lean`) of four, sixteen blocks;
* the single-block core (`Serial.lean`) and the key schedule
  (`ExpandKey.lean`), which loads the one key into every word of group 0.

The tables are in `v12`–`v15`, the `vperm` controls that transpose four
blocks' words in `v3`–`v6` (`tregs`), all loaded from the static `tableSym`,
and the rotations' counts in `v7`–`v11` (`setRots`). A round's key is in
`v17`, in every word; `v0`–`v2` are temporaries, and `v16` holds four round
keys.

The working space the callers give (`slots` 8-byte slots) holds the sixteen
blocks of the tail buffer (`tailSlot`) and the round keys in the order the
rounds use them (`tableSlot`).
-/

@[expose] public section

namespace VG.Impl.Sm4.PPC64LE

open VG.PPC64LE VG.Impl.VBlocks.PPC64LE
open VG.Impl.Sm4 (Lin)

/-! ## Slots -/

/-- The tail buffer: sixteen blocks. -/
def tailSlot : Nat := 0

/-- The table of the 32 round keys, a 32-bit word each. -/
def tableSlot : Nat := 32

/-- The number of slots. -/
def slots : Nat := 48

/-! ## The tables -/

def inLo : Vector (BitVec 8) 16 :=
  #v[0x3e, 0xb2, 0x0e, 0x82, 0xbb, 0x37, 0x8b, 0x07, 0xa1, 0x2d, 0x91, 0x1d, 0x24, 0xa8, 0x14, 0x98]
def inHi : Vector (BitVec 8) 16 :=
  #v[0x00, 0xdc, 0x2e, 0xf2, 0xc5, 0x19, 0xeb, 0x37, 0x08, 0xd4, 0x26, 0xfa, 0xcd, 0x11, 0xe3, 0x3f]
def outLo : Vector (BitVec 8) 16 :=
  #v[0x6c, 0xd4, 0xa6, 0x1e, 0x52, 0xea, 0x98, 0x20, 0x0b, 0xb3, 0xc1, 0x79, 0x35, 0x8d, 0xff, 0x47]
def outHi : Vector (BitVec 8) 16 :=
  #v[0x00, 0xe0, 0x50, 0xb0, 0x9d, 0x7d, 0xcd, 0x2d, 0xc0, 0x20, 0x90, 0x70, 0x5d, 0xbd, 0x0d, 0xed]

/-- The tables and the controls, two doublewords each. -/
def tableWords : List (BitVec 64) :=
  [inLo, inHi, outLo, outHi, ctl0, ctl1, ctlHi, ctlLo].flatMap fun t => [dword t 0, dword t 1]

def tableSym : String := "VG_SM4_PPC64LE_AFFINE"

/-- The registers of the tables. -/
def tregs : List VReg := [.v12, .v13, .v14, .v15, .v3, .v4, .v5, .v6]

/-- The tables' address into `r10`, through `r0`. -/
def tableAddr : List Instr := symAddr .r0 .r10 tableSym

/-- The tables (at `r10`) to their registers. -/
def loadTables : List Instr := loadTbls tableSym tableWords 0 tregs

/-! ## A round -/

/-- The registers of the rotations' counts: 28 in `v7`, then those of `L`, 2,
10, 18 and 24, or of `L'`, 13 and 23. -/
def rots : Lin → List (VReg × Int)
  | .enc => [(.v7, -4), (.v8, 2), (.v9, 10), (.v10, -14), (.v11, -8)]
  | .key => [(.v7, -4), (.v8, 13), (.v9, -9)]

/-- The counts, of which `vrlw` reads the low five bits. -/
def setRots (l : Lin) : List Instr := (rots l).map fun (r, n) => .vop (.splatImm true r n)

/-- SM4's S-box on the bytes of `v0` (`τ`). -/
def tau : List Instr := affine .v12 .v13 ++ [.vop (.sbox .v0 .v0)] ++ affine .v14 .v15

/-- `a := a ⊕ L(v0)`, or `L'(v0)`. -/
def lin : Lin → VSR → List Instr
  | .enc, a =>
    [vrl .v1 .v0 .v8, vrl .v2 .v0 .v9, vxor (.v .v1) (.v .v1) (.v .v2), vrl .v2 .v0 .v10,
     vxor (.v .v2) (.v .v2) a, vxor (.v .v1) (.v .v1) (.v .v2), vrl .v2 .v0 .v11,
     vxor (.v .v0) (.v .v0) (.v .v2), vxor a (.v .v0) (.v .v1)]
  | .key, a =>
    [vrl .v1 .v0 .v8, vrl .v2 .v0 .v9, vxor (.v .v1) (.v .v1) a, vxor (.v .v0) (.v .v0) (.v .v2),
     vxor a (.v .v0) (.v .v1)]

/-- `a := a ⊕ T(b ⊕ c ⊕ d ⊕ v17)`, `d` the newest of the words. -/
def vround (l : Lin) (a b c d : VSR) : List Instr :=
  [vxor (.v .v0) (.v .v17) b, vxor (.v .v0) (.v .v0) c, vxor (.v .v0) (.v .v0) d] ++ tau ++ lin l a

/-- Round `i` of group `j`. -/
def groupRound (l : Lin) (i j : Nat) : List Instr :=
  vround l (xr (4 * j + i % 4)) (xr (4 * j + (i + 1) % 4)) (xr (4 * j + (i + 2) % 4)) (xr (4 * j + (i + 3) % 4))

/-- Round `i` of the first `n` groups. -/
def rounds1 (n : Nat) (l : Lin) (i : Nat) : List Instr := (List.range n).flatMap (groupRound l i)

/-- Four rounds of the first `n` groups with the round keys in `v16`, round
`i`'s in its word `e i`. -/
def rounds4 (n : Nat) (l : Lin) (e : Nat → Nat) : List Instr :=
  (List.range 4).flatMap fun i => [.vop (.splat true .v17 .v16 (e i))] ++ rounds1 n l i

end VG.Impl.Sm4.PPC64LE
