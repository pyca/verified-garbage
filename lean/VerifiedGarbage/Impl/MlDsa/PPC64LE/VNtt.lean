module

public import VerifiedGarbage.TCB.PPC64LE.Isa
public import VerifiedGarbage.Impl.Vector.PPC64LE
public import VerifiedGarbage.Spec.MlDsa

/-!
# ML-DSA on PPC64LE: `vg_mldsa_ntt` with VMX

The eight layers of Algorithm 41 four butterflies at a time, on the word
lanes of the vector registers (Power ISA 2.07):

* A butterfly multiplies `b` by its zeta `z` as Shoup does, with
  `z' = ⌊z · 2³² / q⌋`: `hi = ⌊b · z' / 2³²⌋`, the high words of the even
  and odd products (`vmuleuw`, `vmulouw`, then `vperm`), and `r = b·z − hi·q`
  modulo 2³² (`vmuluwm`, `vsubuwm`), which is less than `2q` for any `b`
  below 2³².
* The layers of `len ≥ 4` load the four coefficients `j … j+3` and the four
  `j+len … j+len+3` of a block (`lxvd2x`, whose lanes are the words of
  memory in the order 1, 0, 3, 2), with the block's `z` and `z'` in every
  lane (`wideLayers`). They do not reduce: a block's `a` becomes `a + r` and
  its `b` `a + 2q − r` (`wbfly`), congruent to `a ± b·z` and at most `2q`
  more than `a`, so that the coefficients stay below `(2ℓ + 1)q` after `ℓ`
  of these layers, at most `13q`, well below 2³².
* The layers of `len = 2` and `len = 1` take sixteen coefficients at a time
  and transpose their four vectors (`transpose`, eight `vperm`s), so that
  lane `r` holds the four coefficients of block `r` of `len = 2`; each lane
  then has its own zeta (`narrow`). The first of their butterflies reduce:
  `t = min(r, r − q)` (`vminuw`) is `b·z mod q`, `a + t` reduced by
  `min(s, s − q)` and `a − t` by `min(d, d + q)` (`bfly`). That takes `a`
  below `q`, so the `a` of `len = 2` are reduced first, as a Shoup product
  by 1 (`red`, with `⌊2³² / q⌋ = 512`); `b` may be any word.

The zetas are a static table (`tbl`, read by `lxvd2xTbl` at the address
`adrSym` puts in `r4`), which holds each zeta `z` next to `z'`: for a block
of `len ≥ 4`, one doubleword, `z'` in its high word and `z` in its low one,
which the block splats (`vspltw`); for a group of `len = 2` and `len = 1`,
its three vectors of zetas, each followed by their `z'`, every lane with its
own. The constants (`q`, the controls of the `vperm`s) are built from
immediates (`consts`). Every address is a pointer plus a constant or a
counter, every branch depends on a counter or a pointer, and the
coefficients only reach the vector arithmetic (whose timing does not depend
on its operands, see `TCB/PPC64LE/Isa.lean`). The `scratch` argument is not
used.
-/

@[expose] public section

namespace VG.Impl.MlDsa.PPC64LE.VNtt

open VG.PPC64LE

/-! ## The zetas -/

def q : Nat := 8380417

/-- `ζ^BitRev8(m) mod q`. -/
def zeta (m : Nat) : Nat := 1753 ^ Spec.MlDsa.bitRev8 m % q

/-- Shoup's constant of `z`. -/
def shoup (z : Nat) : Nat := z * 2 ^ 32 / q

/-- `p XOR 1`. -/
def swap1 (p : Nat) : Nat := if p % 2 = 0 then p + 1 else p - 1

/-- The zeta at position `p` of the table's numbering: block `p` of
`len ≥ 4` at `p`; lane `r` of group `g` at `64 + 4g + (r XOR 1)` (`len = 2`),
`128 + 8g + (r XOR 1)` and `132 + 8g + (r XOR 1)` (`len = 1`, even and odd
pairs). -/
def scrK (p : Nat) : Nat :=
  if p < 64 then p else if p < 128 then swap1 p else
    if (p - 128) % 8 < 4 then 128 + 8 * ((p - 128) / 8) + 2 * swap1 ((p - 128) % 8)
    else 128 + 8 * ((p - 128) / 8) + 2 * swap1 ((p - 128) % 8 - 4) + 1

/-- `r ← v`, its low 32 bits, by `lis` and `ori`. -/
def loadImm (r : Reg) (v : Nat) : List Instr :=
  [.lis r (BitVec.ofNat 16 (v / 65536)), .ori r r (BitVec.ofNat 16 (v % 65536))]

/-! ## The table -/

/-- The position of the first lane of vector `k` of group `g` of
`len = 2` and `len = 1`, as `scrK` numbers them. -/
def nPos (g k : Nat) : Nat := if k = 0 then 64 + 4 * g else if k = 1 then 128 + 8 * g else 132 + 8 * g

/-- Two words in a doubleword, `hi` above `lo`. -/
def dw (hi lo : Nat) : BitVec 64 := BitVec.ofNat 64 (hi * 2 ^ 32 + lo)

/-- Doubleword `i` of the table of `K`: below 64, `z'` and `z` of block
`i + 1` of `len ≥ 4`; from 64, twelve for each group `g`, for each of the
vectors `k` it loads, in order, whose first lane is position `pos g k`, two
of its zetas, then two of their `z'`, positions `P` and `P + 1` of a vector
in the second word of the first doubleword and the first word, `P + 2` and
`P + 3` in the second. -/
def tw (K : Nat → Nat) (pos : Nat → Nat → Nat) (i : Nat) : BitVec 64 :=
  if i < 64 then dw (shoup (zeta (K (i + 1)))) (zeta (K (i + 1)))
  else
    let j := i - 64
    let p := pos (j / 12) (j % 12 / 4) + 2 * (j % 2)
    if j % 4 < 2 then dw (zeta (K (p + 1))) (zeta (K p)) else dw (shoup (zeta (K (p + 1)))) (shoup (zeta (K p)))

def tbl (K : Nat → Nat) (pos : Nat → Nat → Nat) : List (BitVec 64) := (List.range 256).map (tw K pos)

/-- The forward transform's table. -/
def fwdSym : String := "VG_MLDSA_NTT_PPC64LE_ZETAS"

def fwdTbl : List (BitVec 64) := tbl scrK nPos

/-- The address of the table `nm` in `r4`, the link register kept in `r0`. -/
def symHead (nm : String) : List Instr := [.mflr .r0, .adrSym .r4 nm, .mtlr .r0]

/-- A group's vector of zetas into `v2`, and of their `z'` into `v3`, from
the table's offset `r6`, which moves past them. -/
def ldz (nm : String) (ws : List (BitVec 64)) : List Instr :=
  [.lxvd2xTbl .v2 .r4 .r6 nm ws, .addi .r6 .r6 16, .lxvd2xTbl .v3 .r4 .r6 nm ws, .addi .r6 .r6 16]

/-- `d ← hi || lo`, through `r11`, `r12`, `v6` and `v7`. -/
def vconst (d : VReg) (hi lo : Nat) : List Instr :=
  Impl.Vector.PPC64LE.const64 .r12 (BitVec.ofNat 64 hi) ++ Impl.Vector.PPC64LE.const64 .r11 (BitVec.ofNat 64 lo) ++
    [.mtvsrd .v6 .r12, .mtvsrd .v7 .r11, .vop (.sldoi d .v6 .v6 8), .vop (.sldoi d d .v7 8)]

/-- The word of a `vperm` control selecting word `k` of `VA || VB`. -/
def ctlW (k : Nat) : Nat := (4 * k) * 2 ^ 24 + (4 * k + 1) * 2 ^ 16 + (4 * k + 2) * 2 ^ 8 + (4 * k + 3)

/-- A control selecting words `k₀ k₁ k₂ k₃`, into `d`. -/
def ctl (d : VReg) (k₀ k₁ k₂ k₃ : Nat) : List Instr :=
  vconst d (ctlW k₀ * 2 ^ 32 + ctlW k₁) (ctlW k₂ * 2 ^ 32 + ctlW k₃)

/-- `q` in each lane of `v4`; the controls: the high words of the even and
odd products (`v5`), the transpose (`v16 … v19`). -/
def consts : List Instr :=
  loadImm .r12 q ++ [.mtvsrd .v4 .r12, .vop (.splat true .v4 .v4 1)] ++
  ctl .v5 0 4 2 6 ++ ctl .v16 0 4 1 5 ++ ctl .v17 2 6 3 7 ++ ctl .v18 0 1 4 5 ++ ctl .v19 2 3 6 7

/-! ## The butterfly -/

/-- `(a, b) ← (a + z·b, a − z·b)`, with `z` and `z' = ⌊z · 2³² / q⌋` in each
lane, `q` in `v4` and the control of the high words in `v5`; through `v6`
and `v7`. -/
def bfly (a b z zp : VReg) : List Instr :=
  [.vop (.mulu false true .v6 b zp), .vop (.mulu true true .v7 b zp), .vop (.perm .v6 .v6 .v7 .v5),
   .vop (.muluwm .v7 b z), .vop (.muluwm .v6 .v6 .v4), .vop (.sub true .v7 .v7 .v6),
   .vop (.sub true .v6 .v7 .v4), .vop (.minu true .v7 .v7 .v6),
   .vop (.add false .v6 a .v7), .vop (.sub true b a .v7), .vop (.sub true a .v6 .v4),
   .vop (.minu true a .v6 a), .vop (.add false .v6 b .v4), .vop (.minu true b b .v6)]

/-- `x ← x mod q`, lane by lane, with `512 = ⌊2³² / q⌋` in each lane of `v0`:
Shoup's product of `x` by 1; through `v6` and `v7`. -/
def red (x : VReg) : List Instr :=
  [.vop (.mulu false true .v6 x .v0), .vop (.mulu true true .v7 x .v0), .vop (.perm .v6 .v6 .v7 .v5),
   .vop (.muluwm .v6 .v6 .v4), .vop (.sub true x x .v6), .vop (.sub true .v7 x .v4), .vop (.minu true x x .v7)]

/-! ## `len ≥ 4` -/

/-- `(v0, v1) ← (a + r, a + 2q − r)`, `r ≡ z·b` and `r < 2q`, with `2q` in
each lane of `v8`; through `v6` and `v7`. -/
def wbfly : List Instr :=
  [.vop (.mulu false true .v6 .v1 .v3), .vop (.mulu true true .v7 .v1 .v3), .vop (.perm .v6 .v6 .v7 .v5),
   .vop (.muluwm .v7 .v1 .v2), .vop (.muluwm .v6 .v6 .v4), .vop (.sub true .v7 .v7 .v6),
   .vop (.add false .v1 .v0 .v8), .vop (.sub true .v1 .v1 .v7), .vop (.add false .v0 .v0 .v7)]

/-- Four butterflies: `[r5 + r9]` (`r9 = 0`) and `[r5 + r8]` (`r8 = 4·len`). -/
def stepBody : List Instr :=
  [.lxvd2x .v0 .r5 .r9, .lxvd2x .v1 .r5 .r8] ++ wbfly ++
  [.stxvd2x .v0 .r5 .r9, .stxvd2x .v1 .r5 .r8, .addi .r5 .r5 16, .subi .r10 .r10 1]

/-- A block's `z` into every lane of `v2` and `z'` of `v3`, from the
doubleword of the table at the offset `r7`, which moves past it. -/
def zw (nm : String) (ws : List (BitVec 64)) : List Instr :=
  [.lxvd2xTbl .v3 .r4 .r7 nm ws, .vop (.splat true .v2 .v3 1), .vop (.splat true .v3 .v3 0), .addi .r7 .r7 8]

/-- A block: its `z` and `z'`, then `len / 4` steps, then past its upper
half. -/
def blockCode : Prog isa :=
  .seq (.block (zw fwdSym fwdTbl ++ [.lsr .d .r10 .r8 4]))
    (.seq (.loop (.block stepBody) (.nonzero .d .r10))
      (.block [.add .r5 .r5 .r8, .sub .r12 .r5 .r11]))

/-- A layer: its blocks, from `f`; then `len` halves. -/
def layerCode : Prog isa :=
  .seq (.block [.addi .r5 .r3 0])
    (.seq (.loop blockCode (.nonzero .d .r12)) (.block [.lsr .d .r8 .r8 1, .subi .r12 .r8 8]))

/-- The six layers of `len = 128 … 4`, with `2q` in `v8`. -/
def wideLayers : Prog isa :=
  .seq (.block [.vop (.add false .v8 .v4 .v4), .li .r8 512, .addi .r11 .r3 1024, .li .r9 0, .li .r7 0])
    (.loop layerCode (.nonzero .d .r12))

/-! ## `len = 2` and `len = 1` -/

/-- Lane `r` of vector `k` from lane `k` of vector `r`, of `v8 … v11`, through
`v12 … v15`, with the controls in `v16 … v19`. -/
def transpose : List Instr :=
  [.vop (.perm .v12 .v8 .v9 .v16), .vop (.perm .v13 .v8 .v9 .v17),
   .vop (.perm .v14 .v10 .v11 .v16), .vop (.perm .v15 .v10 .v11 .v17),
   .vop (.perm .v8 .v12 .v14 .v18), .vop (.perm .v9 .v12 .v14 .v19),
   .vop (.perm .v10 .v13 .v15 .v18), .vop (.perm .v11 .v13 .v15 .v19)]

/-- Sixteen coefficients at `r5`: `[r5 + r9]`, `[r5 + r8]`, `[r5 + r11]`,
`[r5 + r12]` (`0`, `16`, `32`, `48`). Transposed, `v9`, `v8`, `v11`, `v10`
hold coefficients `4r`, `4r+1`, `4r+2`, `4r+3` of the group in lane `r`, of
which the `a` of `len = 2`, `v9` and `v8`, are reduced. The zetas of
`len = 2`, then of `len = 1`'s even and odd pairs, are at the table's offset
`r6`. -/
def groupBody : List Instr :=
  [.lxvd2x .v8 .r5 .r9, .lxvd2x .v9 .r5 .r8, .lxvd2x .v10 .r5 .r11, .lxvd2x .v11 .r5 .r12] ++
  transpose ++ red .v9 ++ red .v8 ++
  ldz fwdSym fwdTbl ++ bfly .v9 .v11 .v2 .v3 ++ bfly .v8 .v10 .v2 .v3 ++
  ldz fwdSym fwdTbl ++ bfly .v9 .v8 .v2 .v3 ++
  ldz fwdSym fwdTbl ++ bfly .v11 .v10 .v2 .v3 ++
  transpose ++
  [.stxvd2x .v8 .r5 .r9, .stxvd2x .v9 .r5 .r8, .stxvd2x .v10 .r5 .r11, .stxvd2x .v11 .r5 .r12,
   .addi .r5 .r5 64, .subi .r10 .r10 1]

/-- The layers of `len = 2` and `len = 1`, with `512` in `v0`. -/
def narrowLayers : Prog isa :=
  .seq (.block [.li .r12 512, .mtvsrd .v0 .r12, .vop (.splat true .v0 .v0 1), .addi .r5 .r3 0, .li .r8 16,
      .li .r11 32, .li .r12 48, .li .r10 16, .li .r6 512])
    (.loop (.block groupBody) (.nonzero .d .r10))

/-! ## `vg_mldsa_ntt` -/

def ntt : Prog isa := .seq (.block (symHead fwdSym ++ consts)) (.seq wideLayers narrowLayers)

end VG.Impl.MlDsa.PPC64LE.VNtt
