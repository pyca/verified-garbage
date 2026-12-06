module

public import VerifiedGarbage.Impl.MlKem.PPC64LE.Poly
public import VerifiedGarbage.Impl.Vector.PPC64LE

/-!
# ML-KEM on PPC64LE: the NTT, its inverse and `MultiplyNTTs`

The coefficients, `u32`s less than `q`, are in vectors of four; the
products are reduced word by word (below).

The table of the `γᵢ` of `MultiplyNTTs` (`gammaTable`) is stored in the
first 512 bytes of `scratch`, as 128 `u32`s (`table`, through `r12`). The
functions make no calls and use no stack.

* `vg_mlkem_ntt(f = r3, scratch = r4)` and
  `vg_mlkem_inv_ntt(f = r3, scratch = r4)`: on vectors of four coefficients,
  with the zetas from a table of constants (`ztbl`; `scratch` is not used)
  (below, "`ntt`, four butterflies at a time" and "`nttInv`, four inverse
  butterflies at a time"); they write no nonvolatile register, and restore
  the link register `adrSym` writes.
* `vg_mlkem_multiply_add_ntts(h = r3, f = r4, g = r5, scratch = r6)`:
  `h ← h + f ∘ g`, on vectors, four pairs at a time (below, "`multiplyNTTs`,
  four pairs at a time, added to `h`"); it writes no nonvolatile register.

Every address and branch depends only on the pointers.
-/

@[expose] public section

namespace VG.Impl.MlKem.PPC64LE

open VG.PPC64LE

/-- `ζ^BitRev7(k) mod q` for `k < 128` (FIPS 203 Appendix A); the proofs check
that it is (`VG.Proof.MlKem.zetas`). -/
def zetaTable : List Nat := [
  1, 1729, 2580, 3289, 2642, 630, 1897, 848, 1062, 1919, 193, 797, 2786, 3260, 569, 1746, 296,
  2447, 1339, 1476, 3046, 56, 2240, 1333, 1426, 2094, 535, 2882, 2393, 2879, 1974, 821, 289, 331,
  3253, 1756, 1197, 2304, 2277, 2055, 650, 1977, 2513, 632, 2865, 33, 1320, 1915, 2319, 1435,
  807, 452, 1438, 2868, 1534, 2402, 2647, 2617, 1481, 648, 2474, 3110, 1227, 910, 17, 2761, 583,
  2649, 1637, 723, 2288, 1100, 1409, 2662, 3281, 233, 756, 2156, 3015, 3050, 1703, 1651, 2789,
  1789, 1847, 952, 1461, 2687, 939, 2308, 2437, 2388, 733, 2337, 268, 641, 1584, 2298, 2037,
  3220, 375, 2549, 2090, 1645, 1063, 319, 2773, 757, 2099, 561, 2466, 2594, 2804, 1092, 403,
  1026, 1143, 2150, 2775, 886, 1722, 1212, 1874, 1029, 2110, 2935, 885, 2154]

/-- `ζ^(2BitRev7(i) + 1) mod q` for `i < 128` (FIPS 203 Appendix A); the proofs
check that it is (`VG.Proof.MlKem.gammas`). -/
def gammaTable : List Nat := [
  17, 3312, 2761, 568, 583, 2746, 2649, 680, 1637, 1692, 723, 2606, 2288, 1041, 1100, 2229, 1409,
  1920, 2662, 667, 3281, 48, 233, 3096, 756, 2573, 2156, 1173, 3015, 314, 3050, 279, 1703, 1626,
  1651, 1678, 2789, 540, 1789, 1540, 1847, 1482, 952, 2377, 1461, 1868, 2687, 642, 939, 2390,
  2308, 1021, 2437, 892, 2388, 941, 733, 2596, 2337, 992, 268, 3061, 641, 2688, 1584, 1745, 2298,
  1031, 2037, 1292, 3220, 109, 375, 2954, 2549, 780, 2090, 1239, 1645, 1684, 1063, 2266, 319,
  3010, 2773, 556, 757, 2572, 2099, 1230, 561, 2768, 2466, 863, 2594, 735, 2804, 525, 1092, 2237,
  403, 2926, 1026, 2303, 1143, 2186, 2150, 1179, 2775, 554, 886, 2443, 1722, 1607, 1212, 2117,
  1874, 1455, 1029, 2300, 2110, 1219, 2935, 394, 885, 2444, 2154, 1175]

/-- The 128 entries of `T` as `u32`s at `[b]`, through `r12`. -/
def table (T : List Nat) (b : Reg) : List Instr :=
  (List.range 128).flatMap fun k => [.li .r12 (T.getD k 0), .store .w .r12 b (4 * k)]

/-- Our caller's `r14` and `r15`, stored at `[b, #off]`. -/
def saveRegs (b : Reg) (off : Nat) : List Instr := [.store .d .r14 b off, .store .d .r15 b (off + 8)]

/-! ## `ntt`, four butterflies at a time

The coefficients, `u32`s, are in vectors of four, as `lxvd2x` loads them:
words `1, 0, 3, 2` of a vector (most significant first) are coefficients
`j, …, j + 3` (`swapDwords`). A product by a zeta `z` is Shoup's
(`mulZL`): with `z' = ⌊z · 2³² / q⌋` (`zetaPrime`), `a·z - ⌊a·z' / 2³²⌋·q`
(the high word of each product from `vmuleuw`/`vmulouw`, gathered by
`vperm`) is less than `2q` for any `a`, congruent to `a·z`, and computed
exactly when `a·z < 2³²`. The butterflies do not reduce: a layer adds less
than `2q` to every coefficient (`v6 + t` and `v6 + 2q - t`), so that the
coefficients of `f`, below `q`, are below `13q` before the last layer, which
reduces its results, below `15q`, by `min(x, x - k)` (`vminuw`) for
`k = 8q, 4q, 2q, q` (`vred`).

The table of constants `VG_MLKEM_NTT_PPC64LE_ZETAS` (`ztbl`) holds, as its
doubleword `k < 128`, `ζ'_k · 2³² + ζ_k`, which `lxvd2xTbl` at offset `8k`
loads as words `ζ'_k, ζ_k, ζ'_{k+1}, ζ_{k+1}`; its address is in `r4`
(`zhead`, which saves the link register in `r0`). The layers with `len ≥ 4` load a block's pair of words
and splat them (`vspltw`); the last layer, `len = 2`, does two blocks of four
coefficients at a time: their halves are regrouped (`vperm`, `LO` and `HI`)
so that the butterflies' operands are in two vectors, with the two blocks'
zetas picked from the table's vector (`PW`, `PWP`), and regrouped back.

The constant vectors: `q` (`v0`), the high-word gathering control (`v1`),
the regrouping controls (`v2`, `v3`) and the zeta picking controls (`v12`,
`v13`), built from GPRs (`pair`, through `v14`, zero), then the multiples
`2q`, `4q`, `8q` and `64q` of `q` (`v14`, `v16`, `v17`, `v18`). `r3` = `f` and
`r4` = the table's address throughout; `r5` and `r6` are the offsets of the two
vectors of a butterfly, `r7` that of the table's next pair, `r9` is `4·len`,
`r10` counts a block's vector butterflies. No nonvolatile register is
written, and the link register is restored. -/

/-- `⌊z · 2³² / q⌋`. -/
def zetaPrime (z : Nat) : Nat := z * 2 ^ 32 / 3329

/-- The table's name. -/
def zSym : String := "VG_MLKEM_NTT_PPC64LE_ZETAS"

/-- Doubleword `k` of the table: `ζ'_k · 2³² + ζ_k`. -/
def zw (k : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (zetaPrime (zetaTable.getD k 0) * 2 ^ 32 + zetaTable.getD k 0)

def ztbl : List (BitVec 64) := (List.range 128).map zw

/-- The table's address in `r4`, the link register saved in `r0` around `adrSym`. -/
def zhead : List Instr := [.mflr .r0, .adrSym .r4 zSym, .mtlr .r0]

/-- The table's entries `k` and `k + 1` into `v11`, at the offset `r7 = 8k`. -/
def zload : Instr := .lxvd2xTbl .v11 .r4 .r7 zSym ztbl

/-- `v8 := t`, Shoup's product of `v7` by the zeta in `v4` (`ζ'` in `v5`),
not reduced: below `2q`. -/
def mulZL : List Instr :=
  [.vop (.mulu false true .v8 .v7 .v5), .vop (.mulu true true .v9 .v7 .v5),
   .vop (.perm .v8 .v8 .v9 .v1), .vop (.muluwm .v9 .v7 .v4), .vop (.muluwm .v8 .v8 .v0),
   .vop (.sub true .v8 .v9 .v8)]

/-- `v8 := t = mulZ(v7)`, reduced below `q`. -/
def mulZ : List Instr := mulZL ++ [.vop (.sub true .v9 .v8 .v0), .vop (.minu true .v8 .v8 .v9)]

/-- The butterflies on `v6` and `v7` with the zeta in `v4` (`ζ'` in `v5`):
`t = ζ·v7` below `2q`, then `v7 = v6 + 2q - t`, `v6 = v6 + t`, not reduced
(`2q` in `v14`). -/
def vbfly : List Instr := mulZL ++
  [.vop (.add false .v9 .v6 .v14), .vop (.sub true .v7 .v9 .v8), .vop (.add false .v6 .v6 .v8)]

/-- `x ← x mod q` for `x < 16q`: `min(x, x - k)` for `k = 8q, 4q, 2q, q` (in
`v17`, `v16`, `v14`, `v0`), through `v10`. -/
def vred (x : VReg) : List Instr :=
  [.vop (.sub true .v10 x .v17), .vop (.minu true x x .v10), .vop (.sub true .v10 x .v16), .vop (.minu true x x .v10),
   .vop (.sub true .v10 x .v14), .vop (.minu true x x .v10), .vop (.sub true .v10 x .v0), .vop (.minu true x x .v10)]

/-- The butterflies, reduced below `q`, for `v6` and `v7` below `13q`. -/
def vbflyR : List Instr := vbfly ++ vred .v6 ++ vred .v7

/-- A vector butterfly of a layer with `len ≥ 4`, on `[r3 + r5]` and `[r3 + r6]`. -/
def vbflyBody : List Instr :=
  [.lxvd2x .v6 .r3 .r5, .lxvd2x .v7 .r3 .r6] ++ vbfly ++
  [.stxvd2x .v6 .r3 .r5, .stxvd2x .v7 .r3 .r6, .addi .r5 .r5 16, .addi .r6 .r6 16, .subi .r10 .r10 1]

/-- A block: its zeta and `ζ'` splatted, then `len / 4` vector butterflies. -/
def vblockCode : Prog isa :=
  .seq (.block [zload, .vop (.splat true .v4 .v11 1), .vop (.splat true .v5 .v11 0),
      .addi .r7 .r7 8, .add .r6 .r5 .r9, .lsr .d .r10 .r9 4])
    (.seq (.loop (.block vbflyBody) (.nonzero .d .r10))
      (.block [.addi .r5 .r6 0, .subi .r0 .r5 1024]))

/-- A layer with `len ≥ 4`: its blocks. -/
def vlayerCode : Prog isa :=
  .seq (.block [.li .r5 0])
    (.seq (.loop vblockCode (.nonzero .d .r0)) (.block [.lsr .d .r9 .r9 1, .subi .r0 .r9 8]))

/-- Two blocks of the layer with `len = 2`, at `[r3 + r5]` and `[r3 + r6]`,
`r6 = r5 + 16`: regrouped, the butterflies, regrouped back. -/
def vbfly2Body : List Instr :=
  [zload, .vop (.perm .v4 .v11 .v11 .v12), .vop (.perm .v5 .v11 .v11 .v13),
   .addi .r6 .r5 16, .lxvd2x .v8 .r3 .r5, .lxvd2x .v9 .r3 .r6,
   .vop (.perm .v6 .v8 .v9 .v2), .vop (.perm .v7 .v8 .v9 .v3)] ++ vbflyR ++
  [.vop (.perm .v8 .v6 .v7 .v2), .vop (.perm .v9 .v6 .v7 .v3),
   .stxvd2x .v8 .r3 .r5, .stxvd2x .v9 .r3 .r6, .addi .r5 .r5 32, .addi .r7 .r7 16, .subi .r10 .r10 1]

/-- The `vperm` controls (most significant byte first): the high words of
two vectors of products (`v1`); the high or the low doublewords of two
vectors (`v2`, `v3`); words `1, 1, 3, 3` and `0, 0, 2, 2` of one (`v12`, `v13`). -/
def ctlHi : BitVec 128 := 0x000102031011121308090a0b18191a1b
def ctlLo : BitVec 128 := 0x00010203040506071011121314151617
def ctlHi2 : BitVec 128 := 0x08090a0b0c0d0e0f18191a1b1c1d1e1f
def ctlPw : BitVec 128 := 0x0405060704050607_0c0d0e0f0c0d0e0f
def ctlPwp : BitVec 128 := 0x0001020300010203_08090a0b08090a0b

/-- `d := v`, through `r11`, `r12` and `v15`, with `z` zero. -/
def vconst (d : VReg) (v : BitVec 128) (z : VReg := .v14) : List Instr :=
  Impl.Vector.PPC64LE.const64 .r11 (v.extractLsb' 64 64) ++ Impl.Vector.PPC64LE.const64 .r12 (v.extractLsb' 0 64) ++
    Impl.Vector.PPC64LE.pair d .v15 z .r11 .r12

/-- `q` in every word. -/
def qVec : BitVec 128 := 0x00000d0100000d0100000d0100000d01

/-- The constants, and `2q`, `4q`, `8q` and `64q` in every word of `v14`, `v16`,
`v17` and `v18`. -/
def vconsts : List Instr :=
  [.vop (.splatImm true .v14 0)] ++ vconst .v0 qVec ++ vconst .v1 ctlHi ++ vconst .v2 ctlLo ++
    vconst .v3 ctlHi2 ++ vconst .v12 ctlPw ++ vconst .v13 ctlPwp ++
    [.vop (.add false .v14 .v0 .v0), .vop (.add false .v16 .v14 .v14), .vop (.add false .v17 .v16 .v16),
     .vop (.add false .v18 .v17 .v17), .vop (.add false .v18 .v18 .v18), .vop (.add false .v18 .v18 .v18)]

def ntt : Prog isa :=
  .seq (.block (zhead ++ vconsts ++ ([.li .r7 8, .li .r9 512] : List Instr)))
    (.seq (.loop vlayerCode (.nonzero .d .r0))
      (.seq (.block [.li .r5 0, .li .r10 32]) (.loop (.block vbfly2Body) (.nonzero .d .r10))))

/-! ## `nttInv`, four inverse butterflies at a time

As `ntt`, on the same table and constant vectors, the zetas from `ζ₁₂₇`
down: the last layer's step first (`len = 2`, two blocks at a time, the
second block's coefficients in words `0, 1` so that the table's vector's
words `1` and `3`, `ζₖ` and `ζₖ₊₁`, are the second and the first block's
zetas), then the layers with `len ≥ 4` (`r9 = 4·len` doubled until it is
1024), then every coefficient times `3303` by the same Shoup product, with
`3303` in `v4` and `⌊3303 · 2³² / q⌋` in `v5`, reduced below `q` (`mulZ`).
An inverse butterfly is `x + y` and `ζ·(y + 64q - x)`, below `2q`
(`mulZL`), not reduced: from coefficients below `q`, those of layer `ℓ`
(from 1) are below `2^(ℓ-1)·q ≤ 64q`, so that `y + 64q - x` does not wrap
around, and the last layer's below `128q`, whose products by `3303` are
below `2³²`. -/

/-- The inverse butterflies on `v6` and `v7` with the zeta in `v4` (`ζ'` in
`v5`), not reduced: `v10 := v6 + v7`, `v8 := ζ·(v7 + 64q - v6)` below `2q`
(`64q` in `v18`). -/
def vibfly : List Instr :=
  [.vop (.add false .v10 .v6 .v7), .vop (.add false .v7 .v7 .v18), .vop (.sub true .v7 .v7 .v6)] ++ mulZL

/-- A vector inverse butterfly of a layer with `len ≥ 4`, on `[r3 + r5]` and `[r3 + r6]`. -/
def vibflyBody : List Instr :=
  [.lxvd2x .v6 .r3 .r5, .lxvd2x .v7 .r3 .r6] ++ vibfly ++
  [.stxvd2x .v10 .r3 .r5, .stxvd2x .v8 .r3 .r6, .addi .r5 .r5 16, .addi .r6 .r6 16, .subi .r10 .r10 1]

/-- A block: its zeta and `ζ'` splatted, then `len / 4` vector inverse butterflies. -/
def viblockCode : Prog isa :=
  .seq (.block [zload, .vop (.splat true .v4 .v11 1), .vop (.splat true .v5 .v11 0),
      .subi .r7 .r7 8, .add .r6 .r5 .r9, .lsr .d .r10 .r9 4])
    (.seq (.loop (.block vibflyBody) (.nonzero .d .r10))
      (.block [.addi .r5 .r6 0, .subi .r0 .r5 1024]))

/-- A layer with `len ≥ 4`: its blocks. -/
def vilayerCode : Prog isa :=
  .seq (.block [.li .r5 0])
    (.seq (.loop viblockCode (.nonzero .d .r0)) (.block [.lsl .r9 .r9 1, .subi .r0 .r9 1024]))

/-- Two blocks of the layer with `len = 2`, at `[r3 + r5]` and `[r3 + r6]`,
with the zetas of the table's entries at `[r4 + r7]`. -/
def vibfly2Body : List Instr :=
  [zload, .vop (.perm .v4 .v11 .v11 .v12), .vop (.perm .v5 .v11 .v11 .v13),
   .addi .r6 .r5 16, .lxvd2x .v8 .r3 .r5, .lxvd2x .v9 .r3 .r6,
   .vop (.perm .v6 .v9 .v8 .v2), .vop (.perm .v7 .v9 .v8 .v3)] ++ vibfly ++
  [.vop (.perm .v9 .v10 .v8 .v2), .vop (.perm .v10 .v10 .v8 .v3),
   .stxvd2x .v9 .r3 .r6, .stxvd2x .v10 .r3 .r5, .addi .r5 .r5 32, .subi .r7 .r7 16, .subi .r10 .r10 1]

/-- `[r3 + r5] ← [r3 + r5] · 3303 mod q`, four coefficients at a time. -/
def vscaleBody : List Instr :=
  [.lxvd2x .v7 .r3 .r5] ++ mulZ ++ [.stxvd2x .v8 .r3 .r5, .addi .r5 .r5 16, .subi .r10 .r10 1]

/-- `3303` in every word, and `⌊3303 · 2³² / q⌋`. -/
def fVec : BitVec 128 := 0x00000ce700000ce700000ce700000ce7
def fpVec : BitVec 128 := 0xfe00275ffe00275ffe00275ffe00275f

def nttInv : Prog isa :=
  .seq (.block (zhead ++ vconsts ++ ([.li .r7 1008, .li .r5 0, .li .r10 32] : List Instr)))
    (.seq (.loop (.block vibfly2Body) (.nonzero .d .r10))
    (.seq (.block [.li .r7 504, .li .r9 16])
    (.seq (.loop vilayerCode (.nonzero .d .r0))
    (.seq (.block ([.vop (.splatImm true .v19 0)] ++ vconst .v4 fVec .v19 ++ vconst .v5 fpVec .v19 ++
        ([.li .r5 0, .li .r10 64] : List Instr)))
      (.loop (.block vscaleBody) (.nonzero .d .r10))))))

/-! ## `multiplyNTTs`, four pairs at a time, added to `h`

Two rows of `f` (coefficients `8i … 8i + 7`, offsets `r7` and `r8 = r7 + 16`)
are split by `vperm` into their even and odd coefficients (`ctlE`, `ctlO`),
lane `l` holding pair `4i + (l XOR 1)`, the order in which `lxvd2x` loads
`γ₄ᵢ … γ₄ᵢ₊₃` (offset `r9`); so are two rows of `g`, and two rows of `h`.
Every product of two coefficients is less than `q² < 2²⁴`. A word `c` is
reduced by Barrett's `c - ⌊c · m / 2³²⌋ · q` with `m = ⌊2³² / q⌋`
(`vbarrett`, the high words of the products gathered as in `mulZ`), less
than `2q` for any 32-bit `c`, and `min(x, x - q)` (`vfix`). The odd
products are reduced before they are multiplied by `γ`, so that the sum,
with `h`'s coefficient, stays below `3q² + q < 2³²`. The results are merged
back into rows by `vperm` (`ctlI0`, `ctlI1`).

`v0 = q`, `v1` gathers high words, `v2 = m`, `v3`–`v6` are the four
controls. -/

def ctlE : BitVec 128 := 0x0c0d0e0f040506071c1d1e1f14151617
def ctlO : BitVec 128 := 0x08090a0b0001020318191a1b10111213
def ctlI0 : BitVec 128 := 0x14151617040506071011121300010203
def ctlI1 : BitVec 128 := 0x1c1d1e1f0c0d0e0f18191a1b08090a0b

/-- `m = ⌊2³² / q⌋` in every word. -/
def mVec : BitVec 128 := 0x0013afb70013afb70013afb70013afb7

/-- `x ← x - ⌊x · m / 2³²⌋ · q`, word by word, with `t` and `u` temporaries. -/
def vbarrett (x t u : VReg) : List Instr :=
  [.vop (.mulu false true t x .v2), .vop (.mulu true true u x .v2), .vop (.perm t t u .v1),
   .vop (.muluwm t t .v0), .vop (.sub true x x t)]

/-- `x ← min(x, x - q)`, with `t` a temporary. -/
def vfix (x t : VReg) : List Instr := [.vop (.sub true t x .v0), .vop (.minu true x x t)]

/-- The rows: `f`'s even and odd coefficients in `v12` and `v13`, `g`'s in
`v7` and `v8`, the `γ`s in `v11`. -/
def mLoad : List Instr :=
  [.lxvd2x .v7 .r4 .r7, .lxvd2x .v8 .r4 .r8, .lxvd2x .v9 .r5 .r7, .lxvd2x .v10 .r5 .r8,
   .lxvd2x .v11 .r6 .r9, .vop (.perm .v12 .v7 .v8 .v3), .vop (.perm .v13 .v7 .v8 .v4),
   .vop (.perm .v7 .v9 .v10 .v3), .vop (.perm .v8 .v9 .v10 .v4)]

/-- The rows of `h`: its even coefficients in `v14`, its odd ones in `v15`. -/
def mAcc : List Instr :=
  [.lxvd2x .v9 .r3 .r7, .lxvd2x .v10 .r3 .r8, .vop (.perm .v14 .v9 .v10 .v3), .vop (.perm .v15 .v9 .v10 .v4)]

/-- The odd results in `v9`: `f₀g₁ + f₁g₀ + h₁`, reduced. -/
def mOdd : List Instr :=
  [.vop (.muluwm .v9 .v12 .v8), .vop (.muluwm .v10 .v13 .v7), .vop (.add false .v9 .v9 .v10),
   .vop (.add false .v9 .v9 .v15)] ++
  vbarrett .v9 .v10 .v15 ++ vfix .v9 .v10

/-- The even results in `v10`: `(f₁g₁ mod q)·γ + f₀g₀ + h₀`, reduced. -/
def mEven : List Instr :=
  [.vop (.muluwm .v10 .v13 .v8)] ++ vbarrett .v10 .v15 .v13 ++
  [.vop (.muluwm .v10 .v10 .v11), .vop (.muluwm .v15 .v12 .v7), .vop (.add false .v10 .v10 .v15),
   .vop (.add false .v10 .v10 .v14)] ++
  vbarrett .v10 .v15 .v14 ++ vfix .v10 .v15

/-- The rows of `h` stored, and the offsets and the count stepped. -/
def mStore : List Instr :=
  [.vop (.perm .v11 .v10 .v9 .v5), .vop (.perm .v12 .v10 .v9 .v6), .stxvd2x .v11 .r3 .r7,
   .stxvd2x .v12 .r3 .r8, .addi .r7 .r7 32, .addi .r8 .r8 32, .addi .r9 .r9 16, .subi .r10 .r10 1]

def mulBody : List Instr := mLoad ++ mAcc ++ mOdd ++ mEven ++ mStore

/-- The constants. -/
def mconsts : List Instr :=
  [.vop (.splatImm true .v14 0)] ++ vconst .v0 qVec ++ vconst .v1 ctlHi ++ vconst .v2 mVec ++
    vconst .v3 ctlE ++ vconst .v4 ctlO ++ vconst .v5 ctlI0 ++ vconst .v6 ctlI1

def multiplyAddNTTs : Prog isa :=
  .seq (.block (table gammaTable .r6 ++ mconsts ++ ([.li .r7 0, .li .r8 16, .li .r9 0, .li .r10 32] : List Instr)))
    (.loop (.block mulBody) (.nonzero .d .r10))

end VG.Impl.MlKem.PPC64LE
