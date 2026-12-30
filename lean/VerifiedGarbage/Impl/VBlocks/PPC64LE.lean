module

public import VerifiedGarbage.TCB.PPC64LE.Isa

/-!
# Block ciphers of 32-bit words on PPC64LE's vector registers

What ciphers of blocks of four 32-bit words with byte S-boxes that are
affine-equivalent to AES's share (`Impl/Sm4/PPC64LE/`, `Impl/Seed/PPC64LE/`,
`Impl/Camellia/PPC64LE/`).

Four blocks make a group: word `w` of its blocks is one vector, whose word `e`
belongs to block `e`. Group `j` has its words in the vector-scalar registers
`xr (4 j) … xr (4 j + 3)`, of which only `xxlogic` reads and writes: the
sixteen words of four groups fit in `vs0`–`vs13`, `v18` and `v19`.
`loadGroup` transposes four blocks to a group and `turnGroup` and
`storeBlock` a group to four blocks, with `vperm`'s controls `ctl0`, `ctl1`,
`ctlHi` and `ctlLo` in `v3`–`v6`.

An affine map on a byte is the XOR of a table of its low nibble and a table
of its high nibble, each of sixteen bytes, which `vperm` looks up for every
byte of a register at once. `vperm` reads the low five bits of an index byte,
and with the same table as both its operands the fifth does nothing: the low
nibbles need no mask, and the high ones only a rotation of the words by four
bits (`affine`). No address or branch depends on the key or the data.

The tables and the controls are loaded from a static (`symAddr`,
`loadTbls`), and up to sixteen blocks copied to and from a buffer
(`groupCount`, `copyBlocks`).
-/

@[expose] public section

namespace VG.Impl.VBlocks.PPC64LE

open VG.PPC64LE

/-! ## Instructions -/

def movR (d n : Reg) : Instr := .logic .or d n n
def rorI (d n : Reg) (k : Nat) : Instr := .rotr .d d n k
def shrI (d n : Reg) (k : Nat) : Instr := .lsr .d d n k
def vperm (d n m c : VReg) : Instr := .vop (.perm d n m c)
def vrl (d n c : VReg) : Instr := .vop (.rlw d n c)
def vsel (d n m mask : VReg) : Instr := .vop (.sel d n m mask)
/-- `d := n ⊕ m`, of any vector-scalar registers. -/
def vxor (d n m : VSR) : Instr := .xxlogic .xor d n m
def vmov (d n : VSR) : Instr := .xxlogic .or d n n

/-! ## Tables -/

/-- The doubleword of bytes `t[8 h] … t[8 h + 7]`, the first the most
significant, as `lxvd2xTbl` places a table's words in a register's
doublewords (element 0, the most significant byte, first). -/
def dword (t : Vector (BitVec 8) 16) (h : Nat) : BitVec 64 :=
  BitVec.ofNat 64 ((List.range 8).foldl (fun a j => a + (t.getD (8 * h + j) 0).toNat * 2 ^ (8 * (7 - j))) 0)

/-- The address of the static `name` to `d`: `adrSym` writes the link
register, which waits in `save`. -/
def symAddr (save d : Reg) (name : String) : List Instr := [.mflr save, .adrSym d name, .mtlr save]

/-- The tables from number `k` of the static `name` (at `r10`), two
doublewords each, to the registers `rs`. -/
def loadTbls (name : String) (ws : List (BitVec 64)) (k : Nat) : List VReg → List Instr
  | [] => []
  | r :: rs => .li .r11 (16 * k) :: .lxvd2xTbl r .r10 .r11 name ws :: loadTbls name ws (k + 1) rs

/-- The affine map of the tables `lo` and `hi` on the bytes of `v0`,
with the count 28 in every word of `v7`. -/
def affine (lo hi : VReg) : List Instr :=
  [vrl .v1 .v0 .v7, vperm .v0 lo lo .v0, vperm .v1 hi hi .v1, vxor (.v .v0) (.v .v0) (.v .v1)]

/-! ## Between blocks and words -/

/-- The register of word `k mod 4` of group `k / 4`. -/
def xr (k : Nat) : VSR :=
  [VSR.f .vs0, .f .vs1, .f .vs2, .f .vs3, .f .vs4, .f .vs5, .f .vs6, .f .vs7, .f .vs8, .f .vs9,
   .f .vs10, .f .vs11, .f .vs12, .f .vs13, .v .v18, .v .v19].getD k (.f .vs0)

/-- `vperm`'s controls, of its operands `a` and `b`: their words `a₀, b₀, a₂,
b₂` with the bytes of each reversed (`ctl0`), `a₁, b₁, a₃, b₃` likewise
(`ctl1`), `a₀, a₁, b₀, b₁` (`ctlHi`) and `a₂, a₃, b₂, b₃` (`ctlLo`). -/
def ctl0 : Vector (BitVec 8) 16 := #v[3, 2, 1, 0, 19, 18, 17, 16, 11, 10, 9, 8, 27, 26, 25, 24]
def ctl1 : Vector (BitVec 8) 16 := #v[7, 6, 5, 4, 23, 22, 21, 20, 15, 14, 13, 12, 31, 30, 29, 28]
def ctlHi : Vector (BitVec 8) 16 := #v[0, 1, 2, 3, 4, 5, 6, 7, 16, 17, 18, 19, 20, 21, 22, 23]
def ctlLo : Vector (BitVec 8) 16 := #v[8, 9, 10, 11, 12, 13, 14, 15, 24, 25, 26, 27, 28, 29, 30, 31]

/-- The blocks' registers in the transposes. -/
def breg (k : Nat) : VReg := [VReg.v0, .v1, .v2, .v16].getD k .v0

/-- The words of the four blocks at `base + off k` to group `j`. -/
def loadGroup (base : Reg) (off : Nat → Nat) (j : Nat) : List Instr :=
  (List.range 4).flatMap (fun k => [.li .r11 (off k), .lxvd2x (breg k) base .r11]) ++
  [vperm .v17 .v0 .v1 .v4, vperm .v0 .v0 .v1 .v3, vperm .v1 .v2 .v16 .v4, vperm .v2 .v2 .v16 .v3,
   vperm .v16 .v17 .v1 .v5, vmov (xr (4 * j)) (.v .v16), vperm .v16 .v0 .v2 .v5, vmov (xr (4 * j + 1)) (.v .v16),
   vperm .v16 .v17 .v1 .v6, vmov (xr (4 * j + 2)) (.v .v16), vperm .v16 .v0 .v2 .v6, vmov (xr (4 * j + 3)) (.v .v16)]

/-- The words `w 0 … w 3` of group `j`, the first to be the block's first,
half transposed: into `v2, v17` for blocks 0 and 1, `v1, v0` for 2 and 3. -/
def turnGroup (w : Nat → Nat) (j : Nat) : List Instr :=
  [vmov (.v .v0) (xr (4 * j + w 0)), vmov (.v .v1) (xr (4 * j + w 1)), vmov (.v .v2) (xr (4 * j + w 2)),
   vmov (.v .v16) (xr (4 * j + w 3)),
   vperm .v17 .v0 .v2 .v5, vperm .v0 .v0 .v2 .v6, vperm .v2 .v1 .v16 .v5, vperm .v1 .v1 .v16 .v6]

/-- Block `k` of the group `turnGroup` turned, to `base + off`. -/
def storeBlock (base : Reg) (off k : Nat) : List Instr :=
  [if k < 2 then vperm .v16 .v2 .v17 (if k = 0 then .v3 else .v4)
   else vperm .v16 .v1 .v0 (if k = 2 then .v3 else .v4),
   .li .r11 off, .stxvd2x .v16 base .r11]

/-- Block `k` of group `j`, of blocks that begin at offset `o`. -/
def blockOff (o j k : Nat) : Nat := o + 16 * (4 * j + k)

/-- The words of the `4 n` blocks at `base + o` to the first `n` groups. -/
def loadGroups (base : Reg) (o n : Nat) : List Instr := (List.range n).flatMap fun j => loadGroup base (blockOff o j) j

/-- The first `n` groups back to the `4 n` blocks at `base + o`, the words in
the order `w`. -/
def storeGroups (base : Reg) (o : Nat) (w : Nat → Nat) (n : Nat) : List Instr :=
  (List.range n).flatMap fun j => turnGroup w j ++ (List.range 4).flatMap fun k => storeBlock base (blockOff o j k) k

/-! ## Copies -/

/-- Copy `r3` blocks from `r6` to `r10` (through `r9`). -/
def copyBlocks : Prog isa :=
  .loop (.block [.load .d .r9 .r6 0, .store .d .r9 .r10 0, .load .d .r9 .r6 8, .store .d .r9 .r10 8,
      .addi .r6 .r6 16, .addi .r10 .r10 16, .subi .r3 .r3 1]) (.nonzero .d .r3)

/-- `r12 := min(r5, 16)`, the blocks of this group (through `r9`). -/
def groupCount : Prog isa :=
  .seq (.block [shrI .r9 .r5 4])
    (.ite (.nonzero .d .r9) (.block [.li .r12 16]) (.block [movR .r12 .r5]))

end VG.Impl.VBlocks.PPC64LE
