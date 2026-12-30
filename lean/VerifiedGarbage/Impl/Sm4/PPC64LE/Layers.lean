module

public import VerifiedGarbage.TCB.PPC64LE.Isa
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
the words by four bits (`tau`). No address or branch depends on the key or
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
blocks' words in `v3`–`v6` (`treg`), all loaded from the static `tableSym`,
and the rotations' counts in `v7`–`v11` (`setRots`). A round's key is in
`v17`, in every word; `v0`–`v2` are temporaries, and `v16` holds four round
keys.

The working space the callers give (`slots` 8-byte slots) holds the sixteen
blocks of the tail buffer (`tailSlot`) and the round keys in the order the
rounds use them (`tableSlot`).
-/

@[expose] public section

namespace VG.Impl.Sm4.PPC64LE

open VG.PPC64LE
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

/-- `vperm`'s controls, of its operands `a` and `b`: their words `a₀, b₀, a₂,
b₂` with the bytes of each reversed (`ctl0`), `a₁, b₁, a₃, b₃` likewise
(`ctl1`), `a₀, a₁, b₀, b₁` (`ctlHi`) and `a₂, a₃, b₂, b₃` (`ctlLo`). -/
def ctl0 : Vector (BitVec 8) 16 := #v[3, 2, 1, 0, 19, 18, 17, 16, 11, 10, 9, 8, 27, 26, 25, 24]
def ctl1 : Vector (BitVec 8) 16 := #v[7, 6, 5, 4, 23, 22, 21, 20, 15, 14, 13, 12, 31, 30, 29, 28]
def ctlHi : Vector (BitVec 8) 16 := #v[0, 1, 2, 3, 4, 5, 6, 7, 16, 17, 18, 19, 20, 21, 22, 23]
def ctlLo : Vector (BitVec 8) 16 := #v[8, 9, 10, 11, 12, 13, 14, 15, 24, 25, 26, 27, 28, 29, 30, 31]

/-- The doubleword of bytes `t[8 h] … t[8 h + 7]`, the first the most
significant, as `lxvd2xTbl` places a table's words in a register's
doublewords (element 0, the most significant byte, first). -/
def dword (t : Vector (BitVec 8) 16) (h : Nat) : BitVec 64 :=
  BitVec.ofNat 64 ((List.range 8).foldl (fun a j => a + (t.getD (8 * h + j) 0).toNat * 2 ^ (8 * (7 - j))) 0)

/-- The tables and the controls, two doublewords each. -/
def tableWords : List (BitVec 64) :=
  [inLo, inHi, outLo, outHi, ctl0, ctl1, ctlHi, ctlLo].flatMap fun t => [dword t 0, dword t 1]

def tableSym : String := "VG_SM4_PPC64LE_AFFINE"

/-- The vector register of table `k`. -/
def treg (k : Nat) : VReg := [VReg.v12, .v13, .v14, .v15, .v3, .v4, .v5, .v6].getD k .v12

/-- The tables' address into `r10`: `adrSym` writes the link register, which
waits in `r0`. -/
def tableAddr : List Instr := [.mflr .r0, .adrSym .r10 tableSym, .mtlr .r0]

/-- The tables (at `r10`) to their registers. -/
def loadTables : List Instr :=
  (List.range 8).flatMap fun k => [.li .r11 (16 * k), .lxvd2xTbl (treg k) .r10 .r11 tableSym tableWords]

/-! ## A round -/

def vperm (d n m c : VReg) : Instr := .vop (.perm d n m c)
def vrl (d n c : VReg) : Instr := .vop (.rlw d n c)
/-- `d := n ⊕ m`, of any vector-scalar registers. -/
def vxor (d n m : VSR) : Instr := .xxlogic .xor d n m
def vmov (d n : VSR) : Instr := .xxlogic .or d n n

/-- The registers of the rotations' counts: 28 in `v7`, then those of `L`, 2,
10, 18 and 24, or of `L'`, 13 and 23. -/
def rots : Lin → List (VReg × Int)
  | .enc => [(.v7, -4), (.v8, 2), (.v9, 10), (.v10, -14), (.v11, -8)]
  | .key => [(.v7, -4), (.v8, 13), (.v9, -9)]

/-- The counts, of which `vrlw` reads the low five bits. -/
def setRots (l : Lin) : List Instr := (rots l).map fun (r, n) => .vop (.splatImm true r n)

/-- The affine map of the tables `lo` and `hi` on the bytes of `v0`. -/
def affine (lo hi : VReg) : List Instr :=
  [vrl .v1 .v0 .v7, vperm .v0 lo lo .v0, vperm .v1 hi hi .v1, vxor (.v .v0) (.v .v0) (.v .v1)]

/-- SM4's S-box on the bytes of `v0` (`τ`). -/
def tau : List Instr := affine (treg 0) (treg 1) ++ [.vop (.sbox .v0 .v0)] ++ affine (treg 2) (treg 3)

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

/-- The register of word `k mod 4` of group `k / 4`. -/
def xr (k : Nat) : VSR :=
  [VSR.f .vs0, .f .vs1, .f .vs2, .f .vs3, .f .vs4, .f .vs5, .f .vs6, .f .vs7, .f .vs8, .f .vs9,
   .f .vs10, .f .vs11, .f .vs12, .f .vs13, .v .v18, .v .v19].getD k (.f .vs0)

/-- Round `i` of group `j`. -/
def groupRound (l : Lin) (i j : Nat) : List Instr :=
  vround l (xr (4 * j + i % 4)) (xr (4 * j + (i + 1) % 4)) (xr (4 * j + (i + 2) % 4)) (xr (4 * j + (i + 3) % 4))

/-- Round `i` of the first `n` groups. -/
def rounds1 (n : Nat) (l : Lin) (i : Nat) : List Instr := (List.range n).flatMap (groupRound l i)

/-- Four rounds of the first `n` groups with the round keys in `v16`, round
`i`'s in its word `e i`. -/
def rounds4 (n : Nat) (l : Lin) (e : Nat → Nat) : List Instr :=
  (List.range 4).flatMap fun i => [.vop (.splat true .v17 .v16 (e i))] ++ rounds1 n l i

/-! ## Between blocks and words -/

/-- The blocks' registers in the transposes. -/
def breg (k : Nat) : VReg := [VReg.v0, .v1, .v2, .v16].getD k .v0

/-- The words of the four blocks at `base + off k` to group `j`. -/
def loadGroup (base : Reg) (off : Nat → Nat) (j : Nat) : List Instr :=
  (List.range 4).flatMap (fun k => [.li .r11 (off k), .lxvd2x (breg k) base .r11]) ++
  [vperm .v17 .v0 .v1 .v4, vperm .v0 .v0 .v1 .v3, vperm .v1 .v2 .v16 .v4, vperm .v2 .v2 .v16 .v3,
   vperm .v16 .v17 .v1 .v5, vmov (xr (4 * j)) (.v .v16), vperm .v16 .v0 .v2 .v5, vmov (xr (4 * j + 1)) (.v .v16),
   vperm .v16 .v17 .v1 .v6, vmov (xr (4 * j + 2)) (.v .v16), vperm .v16 .v0 .v2 .v6, vmov (xr (4 * j + 3)) (.v .v16)]

/-- The words of group `j`, in reverse order (SM4's final reversal `R`),
half transposed: into `v2, v17` for blocks 0 and 1, `v1, v0` for 2 and 3. -/
def turnGroup (j : Nat) : List Instr :=
  [vmov (.v .v0) (xr (4 * j + 3)), vmov (.v .v1) (xr (4 * j + 2)), vmov (.v .v2) (xr (4 * j + 1)),
   vmov (.v .v16) (xr (4 * j)),
   vperm .v17 .v0 .v2 .v5, vperm .v0 .v0 .v2 .v6, vperm .v2 .v1 .v16 .v5, vperm .v1 .v1 .v16 .v6]

/-- Block `k` of the group `turnGroup` turned, to `base + off`. -/
def storeBlock (base : Reg) (off k : Nat) : List Instr :=
  [if k < 2 then vperm .v16 .v2 .v17 (if k = 0 then .v3 else .v4)
   else vperm .v16 .v1 .v0 (if k = 2 then .v3 else .v4),
   .li .r11 off, .stxvd2x .v16 base .r11]

end VG.Impl.Sm4.PPC64LE
