module

public import VerifiedGarbage.Impl.VBlocks.PPC64LE

/-!
# SEED on PPC64LE's vector registers

Four blocks at a time: `L0`, `L1`, `R0`, `R1`, the words of the state, are
vectors, whose word `e` belongs to block `e` (`Impl/VBlocks/PPC64LE.lean`,
the registers of group `j` being `xr (4 j) … xr (4 j + 3)`).

SEED's S-boxes `S1` and `S2` (`Spec.Seed.s0`, `s1`) are `A · x^247 ⊕ c` and
`A' · x^251 ⊕ c'` in their field, and `x^247` and `x^251` are powers of two of
the inverse, which are linear: each is affine-equivalent to the AES S-box,
`S(x) = A_out(S_AES(A_in(x)))`, with the same `A_in` (the fields'
isomorphism) and its own `A_out`. `gV` computes `G` of every word of `v0`:

* `A_in` (`affine`) and `vsbox`, the AES S-box on every byte;
* `A_out`, by the low and the high nibbles of each byte. `vperm` looks up
  thirty-two bytes, the tables of `S2` and then those of `S1`, so bit 4 of an
  index chooses between them. `vsel` puts it there, from `G`'s mask `maskA`,
  whose bytes have it set where `G` has `S1` (`X0`, `X2`) and clear where it
  has `S2` (`X1`, `X3`);
* the masks. Byte `i` of `G` is the XOR over `j` of byte `i + j` and the mask
  `m_{(2 i + j) mod 4}`, so with `y` the S-boxes' outputs, `y₁` and `y₂` those
  rotated right by one byte and by two, it is `(y & maskA) ⊕ (y₁ & maskB)`
  and, rotated right by a byte, `(y₁ & maskA) ⊕ (y₂ & maskB)`.

`groupRound j` is a round of group `j`, whose halves then change places, with
the round key in `v3` and `v4`. All rounds run the same code: `rounds1 n` is a
round of the first `n` groups, and after the sixteenth the halves are
exchanged once too often, so the blocks take `R` first (`outWord`).

`v0`–`v2` are temporaries, `v5` and `v6` keep `a`, `c` and `d`, and `v7`–`v17`
hold constants (`cregs`, and the rotations' counts in `v7` and `v8`), loaded
from the static `tableSym` once the blocks are in their registers. The
controls that transpose the blocks (`loadCtls`) take `v3`–`v6` before the
rounds and after them. No address or branch depends on the key or the data.
-/

@[expose] public section

namespace VG.Impl.Seed.PPC64LE

open VG.PPC64LE VG.Impl.VBlocks.PPC64LE

/-! ## The tables -/

def inLo : Vector (BitVec 8) 16 :=
  #v[0x00, 0x01, 0x19, 0x18, 0x5a, 0x5b, 0x43, 0x42, 0x6b, 0x6a, 0x72, 0x73, 0x31, 0x30, 0x28, 0x29]
def inHi : Vector (BitVec 8) 16 :=
  #v[0x00, 0xf4, 0xcc, 0x38, 0x82, 0x76, 0x4e, 0xba, 0x06, 0xf2, 0xca, 0x3e, 0x84, 0x70, 0x48, 0xbc]
def out0Lo : Vector (BitVec 8) 16 :=
  #v[0xe7, 0x9b, 0x43, 0x3f, 0xfc, 0x80, 0x58, 0x24, 0x57, 0x2b, 0xf3, 0x8f, 0x4c, 0x30, 0xe8, 0x94]
def out0Hi : Vector (BitVec 8) 16 :=
  #v[0x00, 0x5f, 0x69, 0x36, 0xff, 0xa0, 0x96, 0xc9, 0x8a, 0xd5, 0xe3, 0xbc, 0x75, 0x2a, 0x1c, 0x43]
def out1Lo : Vector (BitVec 8) 16 :=
  #v[0x2b, 0x27, 0x60, 0x6c, 0x6f, 0x63, 0x24, 0x28, 0xd6, 0xda, 0x9d, 0x91, 0x92, 0x9e, 0xd9, 0xd5]
def out1Hi : Vector (BitVec 8) 16 :=
  #v[0x00, 0x2e, 0x2a, 0x04, 0x7e, 0x50, 0x54, 0x7a, 0x12, 0x3c, 0x38, 0x16, 0x6c, 0x42, 0x46, 0x68]

/-- `G`'s masks: `m₀, m₂, m₀, m₂` and `m₁, m₃, m₁, m₃`, the first of a word's
least significant byte. -/
def maskA : BitVec 32 := 0xCFFCCFFC
def maskB : BitVec 32 := 0x3FF33FF3
/-- The high nibble of every byte. -/
def nibF : BitVec 32 := 0xF0F0F0F0

/-- The tables, two doublewords each: the transposes' controls, then the
rounds' (`cregs`). -/
def tableWords : List (BitVec 64) :=
  [ctl0, ctl1, ctlHi, ctlLo, inLo, inHi, out0Lo, out1Lo, out0Hi, out1Hi].flatMap (fun t => [dword t 0, dword t 1]) ++
  [nibF, maskA, maskB].flatMap fun w => [w ++ w, w ++ w]

def tableSym : String := "VG_SEED_PPC64LE_AFFINE"

/-- The registers of the rounds' tables. -/
def cregs : List VReg := [.v12, .v13, .v14, .v15, .v16, .v17, .v9, .v10, .v11]

/-- The tables' address into `r10`, through `r6`. -/
def tableAddr : List Instr := symAddr .r6 .r10 tableSym

/-- The transposes' controls (from `r10`). -/
def loadCtls : List Instr := loadTbls tableSym tableWords 0 [.v3, .v4, .v5, .v6]

/-- The rounds' tables (from `r10`), and the counts 28 in `v7` and 24 in `v8`. -/
def loadConsts : List Instr :=
  loadTbls tableSym tableWords 4 cregs ++ [.vop (.splatImm true .v7 (-4)), .vop (.splatImm true .v8 (-8))]

/-! ## G -/

def vand (d n m : VReg) : Instr := .xxlogic .and (.v d) (.v n) (.v m)
def vadd (d n m : VReg) : Instr := .vop (.add false d n m)
def vsel (d n m mask : VReg) : Instr := .vop (.sel d n m mask)

/-- The S-boxes: `S1` on bytes `X0` and `X2` of every word of `v0`, `S2` on
`X1` and `X3`. -/
def sboxes : List Instr :=
  affine .v12 .v13 ++
  [.vop (.sbox .v0 .v0), vrl .v2 .v0 .v7, vsel .v1 .v0 .v10 .v9, vsel .v2 .v2 .v10 .v9,
   vperm .v0 .v15 .v14 .v1, vperm .v1 .v17 .v16 .v2, vxor (.v .v0) (.v .v0) (.v .v1)]

/-- The masks. -/
def mix : List Instr :=
  [vrl .v1 .v0 .v8, vand .v0 .v0 .v10, vand .v2 .v1 .v11, vxor (.v .v0) (.v .v0) (.v .v2),
   vrl .v2 .v1 .v8, vand .v1 .v1 .v10, vand .v2 .v2 .v11, vxor (.v .v1) (.v .v1) (.v .v2),
   vrl .v1 .v1 .v8, vxor (.v .v0) (.v .v0) (.v .v1)]

/-- `v0 := G(v0)`, on every word. -/
def gV : List Instr := sboxes ++ mix

/-! ## A round -/

/-- `L ^= F(K, R)`, then `L` and `R` exchanged, with `K` in `v3` and `v4`. -/
def vround (l0 l1 r0 r1 : VSR) : List Instr :=
  [vxor (.v .v5) r0 (.v .v3), vxor (.v .v0) (.v .v5) r1, vxor (.v .v0) (.v .v0) (.v .v4)] ++ gV ++
  [vmov (.v .v6) (.v .v0), vadd .v0 .v0 .v5] ++ gV ++
  [vmov (.v .v5) (.v .v0), vadd .v0 .v0 .v6] ++ gV ++
  [vadd .v5 .v0 .v5, vxor (.v .v0) (.v .v0) l1, vxor (.v .v5) (.v .v5) l0,
   vmov l0 r0, vmov l1 r1, vmov r0 (.v .v5), vmov r1 (.v .v0)]

/-- A round of group `j`. -/
def groupRound (j : Nat) : List Instr := vround (xr (4 * j)) (xr (4 * j + 1)) (xr (4 * j + 2)) (xr (4 * j + 3))

/-- A round of the first `n` groups. -/
def rounds1 (n : Nat) : List Instr := (List.range n).flatMap groupRound

/-- The round key at `r3` to every word of `v3` and `v4`; `r3` moves on by
the stride in `stride`. -/
def roundKey (stride : Reg) : List Instr :=
  [.load .d .r11 .r3 0, .add .r3 .r3 stride, .mtvsrd .v4 .r11, .vop (.splat true .v3 .v4 1), .vop (.splat true .v4 .v4 0)]

/-- The register of a group's word that is the block's word `i`. -/
def outWord (i : Nat) : Nat := (i + 2) % 4

/-! ## The cipher -/

/-- A round of `n` groups with the round key at `r3`, and the rounds left. -/
def cryptRound (stride : Reg) (n : Nat) : List Instr := roundKey stride ++ rounds1 n ++ [.subi .r6 .r6 1]

/-- The first `n` groups, which `load` loads and `store` stores (from and to
blocks): sixteen rounds, with the round keys from `r3` on, `stride` apart.
`r3` ends sixteen strides on. It writes `r3`, `r6`, `r10`, `r11` and vector
registers, and `r10` is free in `store`. -/
def crypt (stride : Reg) (n : Nat) (load store : List Instr) : Prog isa :=
  .seq (.block tableAddr) (.seq (.block (loadCtls ++ load ++ loadConsts ++ [.li .r6 16]))
    (.seq (.loop (.block (cryptRound stride n)) (.nonzero .d .r6)) (.block (loadCtls ++ store))))

end VG.Impl.Seed.PPC64LE
