module

public import VerifiedGarbage.Impl.Camellia.KeyOrder
public import VerifiedGarbage.Impl.VBlocks.PPC64LE

/-!
# Camellia on PPC64LE's vector registers

Two blocks at a time: a vector holds the half `D1` of two blocks, a doubleword
each, and another their `D2`. Pair `j` of blocks has its halves in `xr (2 j)`
and `xr (2 j + 1)`, so eight blocks take `vs0`–`vs7`.

`fV` is a round of a pair, `D2 ^= F(D1, k)`, and the halves change places:

* Camellia's `SBOX1` is affine-equivalent to the AES S-box,
  `SBOX1(x) = A_out(S_AES(A_in(x)))`, and so are `SBOX2`, `SBOX3` and
  `SBOX4`, whose rotations compose with `A_out` or `A_in`. An affine map on a
  byte is the XOR of a table of its low nibble and one of its high nibble, of
  sixteen bytes each, which `vperm` looks up. `vperm` looks up thirty-two
  bytes, so bit 4 of an index chooses between two tables: `vsel` puts it
  there, from `selIn` for `A_in ∘ rotl 1` (`SBOX4`'s bytes `t4` and `t7`) and
  from `selOut` for `rotl 1 ∘ A_out` (`SBOX2`'s `t2` and `t5`). The bytes of
  `SBOX3` (`t3` and `t6`) take `rotl 7 ∘ A_out`, looked up apart (`mask36`).
* The P-function of the bytes `z₁ … z₈`: with `a = z ⊕ (z <<< 8)` and
  `b = z ⊕ (a <<< 16)` on the 32-bit words, `y₁ … y₄` are `b₁ … b₄` and
  `y₅ … y₈` are `a₁ … a₄`, each XORed with `b₈, b₅, b₆, b₇`.

A few constants do two things, as only some bits of each byte matter: the
words of `nibF` rotate by 16 bits, those of `selOut` by 8, and `selIn` is
also the control that picks `b₈, b₅, b₆, b₇`.

`crypt` is the cipher in either direction (`r4`), on the eight blocks at `sb`
or on one, which goes through the rounds twice, side by side. Decryption is
encryption with the subkeys in reverse (RFC 3713 §2.3.3): `r7` points at the
prewhitening's two, `r8` at the postwhitening's, and `r4` steps through the
others by `r9`, 8 or -8. The number of rounds, in `r28`, gives the groups of
six rounds: `r12` is 64 times those left. It writes only `r0`, `r4`,
`r6`–`r12` and vector registers. Every address and branch depends only on
the pointers, the direction and the number of rounds.
-/

@[expose] public section

namespace VG.Impl.Camellia.PPC64LE

open VG.PPC64LE VG.Impl.Aes.PPC64LE VG.Impl.VBlocks.PPC64LE

/-! ## The tables -/

def inLo : Vector (BitVec 8) 16 :=
  #v[0x45, 0xe8, 0x40, 0xed, 0x2e, 0x83, 0x2b, 0x86, 0x4b, 0xe6, 0x4e, 0xe3, 0x20, 0x8d, 0x25, 0x88]
def in4Lo : Vector (BitVec 8) 16 :=
  #v[0x45, 0x40, 0x2e, 0x2b, 0x4b, 0x4e, 0x20, 0x25, 0x14, 0x11, 0x7f, 0x7a, 0x1a, 0x1f, 0x71, 0x74]
def inHi : Vector (BitVec 8) 16 :=
  #v[0x00, 0x51, 0xf1, 0xa0, 0x8a, 0xdb, 0x7b, 0x2a, 0x09, 0x58, 0xf8, 0xa9, 0x83, 0xd2, 0x72, 0x23]
def in4Hi : Vector (BitVec 8) 16 :=
  #v[0x00, 0xf1, 0x8a, 0x7b, 0x09, 0xf8, 0x83, 0x72, 0xad, 0x5c, 0x27, 0xd6, 0xa4, 0x55, 0x2e, 0xdf]
def outLo : Vector (BitVec 8) 16 :=
  #v[0x3c, 0xcc, 0xcf, 0x3f, 0x32, 0xc2, 0xc1, 0x31, 0xdc, 0x2c, 0x2f, 0xdf, 0xd2, 0x22, 0x21, 0xd1]
def out2Lo : Vector (BitVec 8) 16 :=
  #v[0x78, 0x99, 0x9f, 0x7e, 0x64, 0x85, 0x83, 0x62, 0xb9, 0x58, 0x5e, 0xbf, 0xa5, 0x44, 0x42, 0xa3]
def outHi : Vector (BitVec 8) 16 :=
  #v[0x00, 0xf9, 0x86, 0x7f, 0xd7, 0x2e, 0x51, 0xa8, 0xa4, 0x5d, 0x22, 0xdb, 0x73, 0x8a, 0xf5, 0x0c]
def out2Hi : Vector (BitVec 8) 16 :=
  #v[0x00, 0xf3, 0x0d, 0xfe, 0xaf, 0x5c, 0xa2, 0x51, 0x49, 0xba, 0x44, 0xb7, 0xe6, 0x15, 0xeb, 0x18]
def out3Lo : Vector (BitVec 8) 16 :=
  #v[0x1e, 0x66, 0xe7, 0x9f, 0x19, 0x61, 0xe0, 0x98, 0x6e, 0x16, 0x97, 0xef, 0x69, 0x11, 0x90, 0xe8]
def out3Hi : Vector (BitVec 8) 16 :=
  #v[0x00, 0xfc, 0x43, 0xbf, 0xeb, 0x17, 0xa8, 0x54, 0x52, 0xae, 0x11, 0xed, 0xb9, 0x45, 0xfa, 0x06]

/-- The high nibble of every byte. -/
def nibF : Vector (BitVec 8) 16 := Vector.replicate 16 0xf0
/-- Bit 4 of the index of `SBOX4`'s bytes (`t4`, `t7`); and with `b` as both
operands, `b₈, b₅, b₆, b₇` twice. -/
def selIn : Vector (BitVec 8) 16 := #v[7, 4, 5, 0x16, 7, 4, 0x15, 6, 15, 12, 13, 0x1e, 15, 12, 0x1d, 14]
/-- Bit 4 of the index of `SBOX2`'s bytes (`t2`, `t5`); and every word's low
five bits are 8. -/
def selOut : Vector (BitVec 8) 16 := #v[0, 0x10, 0, 8, 0x10, 0, 0, 8, 0, 0x10, 0, 8, 0x10, 0, 0, 8]
/-- The bytes of `SBOX3` (`t3`, `t6`). -/
def mask36 : Vector (BitVec 8) 16 := #v[0, 0, 0xff, 0, 0, 0xff, 0, 0, 0, 0, 0xff, 0, 0, 0xff, 0, 0]
/-- Of `b` and `a`: `b₁ … b₄, a₁ … a₄` of each doubleword. -/
def permP : Vector (BitVec 8) 16 := #v[0, 1, 2, 3, 16, 17, 18, 19, 8, 9, 10, 11, 24, 25, 26, 27]

/-- Between two blocks, as `lxvd2x` loads them, and their halves: of the
operands `a` and `b`, the first doublewords with their bytes reversed
(`ctlA`), and the second ones (`ctlB`). -/
def ctlA : Vector (BitVec 8) 16 := #v[7, 6, 5, 4, 3, 2, 1, 0, 23, 22, 21, 20, 19, 18, 17, 16]
def ctlB : Vector (BitVec 8) 16 := #v[15, 14, 13, 12, 11, 10, 9, 8, 31, 30, 29, 28, 27, 26, 25, 24]
/-- The low word of each doubleword. -/
def lowW : Vector (BitVec 8) 16 := #v[0, 0, 0, 0, 0xff, 0xff, 0xff, 0xff, 0, 0, 0, 0, 0xff, 0xff, 0xff, 0xff]

/-- The tables, two doublewords each: the blocks' controls, `lowW`, the
rounds' (`cregs`), and the key schedule's constants, twice each. -/
def tableWords : List (BitVec 64) :=
  [ctlA, ctlB, lowW, inLo, in4Lo, inHi, in4Hi, outLo, out2Lo, outHi, out2Hi, out3Lo, out3Hi, nibF, selIn, selOut,
    mask36, permP].flatMap (fun t => [dword t 0, dword t 1]) ++ sigmas.flatMap fun k => [k, k]

def tableSym : String := "VG_CAMELLIA_PPC64LE_AFFINE"

/-- The registers of `lowW`, on its way to `vs10`, and of the rounds' tables. -/
def cregs : List VReg :=
  [.v3, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17, .v18, .v19]

/-- The tables' address into `r10`, through `r0`. -/
def tableAddr : List Instr := symAddr .r0 .r10 tableSym

/-- The blocks' controls (from `r10`). -/
def loadCtls : List Instr := loadTbls tableSym tableWords 0 [.v3, .v4]

/-- `lowW` to `vs10`, the rounds' tables (from `r10`), and the count 28 in `v4`. -/
def loadConsts : List Instr :=
  loadTbls tableSym tableWords 2 cregs ++ [vmov (.f .vs10) (.v .v3), .vop (.splatImm true .v4 (-4))]

/-! ## A round -/

/-- The S-boxes, on every byte of `v0`. -/
def sboxes : List Instr :=
  [vrl .v1 .v0 .v4, vsel .v0 .v0 .v16 .v15, vsel .v1 .v1 .v16 .v15, vperm .v0 .v5 .v6 .v0, vperm .v1 .v7 .v8 .v1,
   vxor (.v .v0) (.v .v0) (.v .v1), .vop (.sbox .v0 .v0),
   vrl .v3 .v0 .v4, vperm .v2 .v13 .v13 .v0, vperm .v1 .v14 .v14 .v3, vxor (.v .v2) (.v .v2) (.v .v1),
   vsel .v0 .v0 .v17 .v15, vsel .v3 .v3 .v17 .v15, vperm .v0 .v9 .v10 .v0, vperm .v3 .v11 .v12 .v3,
   vxor (.v .v0) (.v .v0) (.v .v3), vsel .v0 .v0 .v2 .v18]

/-- The P-function on each doubleword of `v0`, as the XOR of `v0` and `v2`. -/
def pV : List Instr :=
  [vrl .v1 .v0 .v17, vxor (.v .v1) (.v .v1) (.v .v0), vrl .v2 .v1 .v15, vxor (.v .v2) (.v .v2) (.v .v0),
   vperm .v0 .v2 .v1 .v19, vperm .v2 .v2 .v2 .v16]

/-- A round of the pair of halves `a` and `b`, with the subkey in both
doublewords of `vs8`: `(a, b) := (b ⊕ F(a, k), a)`. -/
def fV (a b : VSR) : List Instr :=
  [vxor (.v .v0) a (.f .vs8)] ++ sboxes ++ pV ++
  [vxor (.v .v0) (.v .v0) (.v .v2), vxor (.v .v0) (.v .v0) b, vmov b a, vmov a (.v .v0)]

/-- A round of the first `n` pairs. -/
def rounds1 (n : Nat) : List Instr := (List.range n).flatMap fun j => fV (xr (2 * j)) (xr (2 * j + 1))

/-! ## The subkeys -/

/-- `r11` to both doublewords of `x`. -/
def dup (x : VSR) : List Instr :=
  [.mtvsrd .v0 .r11, .vop (.sldoi .v1 .v0 .v0 8), .vop (.sldoi .v1 .v1 .v0 8), vmov x (.v .v1)]

/-- The subkey after the one at `r4`, in the order of the direction, to `x`. -/
def nextKey (x : VSR) : List Instr := [.loadRev .d .r11 .r4 .r9, .add .r4 .r4 .r9] ++ dup x

/-- The two subkeys at `p` to `vs8` and `vs9`. -/
def whiteKeys (p : Reg) : List Instr :=
  [.li .r6 0, .loadRev .d .r11 p .r6] ++ dup (.f .vs8) ++ [.li .r6 8, .loadRev .d .r11 p .r6] ++ dup (.f .vs9)

/-! ## FL and FLINV -/

def rotW (d n : VReg) (sh : Nat) : Instr := .vop (.sldoi d n n sh)

/-- `x2 ⊕= (x1 & k1) <<< 1` on each doubleword `x1 ‖ x2` of `x`, with the
subkey in `k` and the count 1 in `v3`. -/
def flLo (x k : VSR) : List Instr :=
  [.xxlogic .and (.v .v0) x k, vrl .v0 .v0 .v3, rotW .v0 .v0 12, .xxlogic .and (.v .v0) (.v .v0) (.f .vs10),
   vxor x x (.v .v0)]

/-- `x1 ⊕= x2 | k2` on each doubleword. -/
def flHi (x k : VSR) : List Instr :=
  [.xxlogic .or (.v .v0) x k, rotW .v0 .v0 4, .xxlogic .andc (.v .v0) (.v .v0) (.f .vs10), vxor x x (.v .v0)]

/-- `D1 := FL(D1, ke)`, `D2 := FLINV(D2, ke')` of the first `n` pairs, with the
next two subkeys. -/
def flCode (n : Nat) : List Instr :=
  nextKey (.f .vs8) ++ nextKey (.f .vs9) ++ [.vop (.splatImm true .v3 1)] ++
  (List.range n).flatMap fun j =>
    flLo (xr (2 * j)) (.f .vs8) ++ flHi (xr (2 * j)) (.f .vs8) ++
      (flHi (xr (2 * j + 1)) (.f .vs9) ++ flLo (xr (2 * j + 1)) (.f .vs9))

/-! ## The blocks -/

/-- The blocks at `base + o` and `base + o'` to the halves of pair `j`, with
the prewhitening. -/
def loadPair (base : Reg) (o o' j : Nat) : List Instr :=
  [.li .r11 o, .lxvd2x .v0 base .r11, .li .r11 o', .lxvd2x .v1 base .r11,
   vperm .v2 .v0 .v1 .v3, vxor (xr (2 * j)) (.v .v2) (.f .vs8),
   vperm .v2 .v0 .v1 .v4, vxor (xr (2 * j + 1)) (.v .v2) (.f .vs9)]

/-- The postwhitening of pair `j`: `D2` to `v0` and `D1` to `v1`. -/
def whitenPair (j : Nat) : List Instr :=
  [vxor (.v .v0) (xr (2 * j + 1)) (.f .vs8), vxor (.v .v1) (xr (2 * j)) (.f .vs9)]

/-- A block of the pair, the first with the control `v3` and the second with
`v4`, to `base + o`. -/
def storeOne (base : Reg) (o : Nat) (c : VReg) : List Instr :=
  [vperm .v2 .v0 .v1 c, .li .r11 o, .stxvd2x .v2 base .r11]

/-! ## The cipher -/

/-- What `crypt8` and `crypt1` take in `r4` for the direction. -/
def dirBit : Spec.Camellia.Direction → Nat
  | .encrypt => 0
  | .decrypt => 1

/-- What the direction and the number of rounds give: the subkeys' pointers
and step. -/
def setup : Prog isa :=
  .seq (.block (tableAddr ++ [shrI .r12 .r28 3, .addi .r12 .r12 1, .lsl .r12 .r12 6]))
    (.ite (.zero .d .r4)
      (.block [movR .r7 .r3, .add .r8 .r3 .r12, .addi .r4 .r3 8, .li .r9 8])
      (.block [.add .r7 .r3 .r12, movR .r8 .r3, movR .r4 .r7, .li .r9 0, .subi .r9 .r9 8]))

/-- Six rounds, then FL and FLINV unless they were the last. -/
def group (n : Nat) : Prog isa :=
  .seq (.block [.li .r6 6])
    (.seq (.loop (.block (nextKey (.f .vs8) ++ rounds1 n ++ [.subi .r6 .r6 1])) (.nonzero .d .r6))
      (.seq (.block [.subi .r12 .r12 64]) (.ite (.nonzero .d .r12) (.block (flCode n)) (.block []))))

/-- The first `n` pairs, which `load` loads and `store` stores, enciphered. -/
def cryptWith (n : Nat) (load store : List Instr) : Prog isa :=
  .seq setup (.seq (.block (whiteKeys .r7 ++ loadCtls ++ load ++ loadConsts))
    (.seq (.loop (group n) (.nonzero .d .r12)) (.block (whiteKeys .r8 ++ loadCtls ++ store))))

/-- The eight blocks at `base`. -/
def crypt8 (base : Reg) : Prog isa :=
  cryptWith 4 ((List.range 4).flatMap fun j => loadPair base (32 * j) (32 * j + 16) j)
    ((List.range 4).flatMap fun j => whitenPair j ++ storeOne base (32 * j) .v3 ++ storeOne base (32 * j + 16) .v4)

/-- The block at `base`. -/
def crypt1 (base : Reg) : Prog isa := cryptWith 1 (loadPair base 0 0 0) (whitenPair 0 ++ storeOne base 0 .v3)

end VG.Impl.Camellia.PPC64LE
