module

public import VerifiedGarbage.Impl.MlKem.RISCV64.Poly

/-!
# ML-KEM on RISC-V: the NTT, its inverse and `MultiplyNTTs`

The butterflies of the NTT and its inverse are lazy, as ML-DSA's on RISC-V
(`Impl/MlDsa/RISCV64/Arith.lean`): each reduces only its product, by
Barrett's method with `mulhu` and `m = ⌊2⁶⁴ / q⌋` in `a5` (`barrettM`, `x -
⌊x · m / 2⁶⁴⌋ · q`, less than `2q` and congruent to `x` for every `x`), and
stores the sum and the difference as they are, the difference plus `2q` (in
`t5`). Each of the first six layers of `ntt` thus adds less than `2q` to the
coefficients, which stay less than `13 q`, and the last layer (`len = 2`,
`lastBody`) reduces both results of its butterflies before it stores them
(`reduceM`). Those of `nttInv` add the two coefficients and reduce the
product of the zeta and their difference plus `64 q` (in `t5`), so each of
the first six layers at most doubles the bound, which stays less than
`64 q`; the last layer (`len = 128`, `lastIBody`) multiplies the sum by
`128⁻¹ = 3303` and its zeta by 3303 too (`zetaInvScaled`), and reduces
both.

`MultiplyNTTs` is added to an accumulator `h` (`h ← h + f ∘ g`, as the
products of the matrix and the vectors are summed) and reduces the same way.
The product `f[2i+1] g[2i+1]` is reduced lazily (`barrettM`, less than `2q`);
its product by `γᵢ` plus `f[2i] g[2i]` and `h[2i]` (less than `3q² + q`),
and the sum of the other two products and `h[2i+1]` (less than `2q² + q`),
are reduced fully (`reduceM`): `barrettM`, then `- q`, fixed up.

The tables of `ζ^BitRev7(k)` (`zetaTable`) and of the `γᵢ` of
`MultiplyNTTs` (`gammaTable`) are stored in the first 512 bytes of
`scratch`, as 128 `u32`s (`table`: each entry an `addi` of `t0 = 2048`,
then a store, through `t2`), and read in order through a pointer. The
functions use only registers the calling convention lets them clobber,
make no calls and use no stack.

* `vg_mlkem_ntt(f = a0, scratch = a1)`: the seven layers of Algorithm 9,
  with `a0 = f + 1024` (the end of `f`) and `a1` the next zeta of the table
  (from `zetas[1]`). Each of the first six is code of its own, with
  `o = 4 len` an immediate (`nttLayerCode o`, `nttOffs`): for each block,
  its zeta in `a4`, the end of its first half in `a3 = a2 + o`, and `len`
  butterflies on `a2 = f + 4j` and `a2 + o`, until `a2 = a3`; the next
  block starts `o` further, until `a2 = a0`. The last layer
  (`lastBody`) does the two butterflies of a block of four coefficients in
  one iteration, reduced.
* `vg_mlkem_inv_ntt(f = a0, scratch = a1)`: the same for Algorithm 10, with
  `len` from 2 (`nttInvOffs`), the zetas from `zetas[127]` down, and the
  inverse butterflies; then the last layer (`lastIBody`), on `a2 = f + 4j`
  and `a2 + 512` until `a2 = a3 = f + 512`, scaled.
* `vg_mlkem_multiply_add_ntts(h = a0, f = a1, g = a2, scratch = a3)`: for
  each pair `i` (counted by `t1`),
  `h[2i] += f[2i] g[2i] + (f[2i+1] g[2i+1] mod q) γᵢ` and
  `h[2i+1] += f[2i] g[2i+1] + f[2i+1] g[2i]`, each reduced, with `γᵢ` read
  through `a3`.

A butterfly stores `f[j + len]` before `f[j]`, and an inverse butterfly
`f[j]` before `f[j + len]`, the order in which Algorithms 9 and 10 write
them. Every address and branch depends only on the pointers.
-/

@[expose] public section

namespace VG.Impl.MlKem.RISCV64

open VG.RISCV64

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

/-- `a5 = m = ⌊2⁶⁴ / q⌋ = ((330282856 · 2¹²) + 187) · 2¹² + 84`, the lazy
butterflies' Barrett constant: `lui` and `addi` of `330282856`, then two
shifts and additions. -/
def loadM : List Instr :=
  [.lui .a5 0x13AFB, .addi .a5 .a5 1896, .shift .sll .d .a5 .a5 12, .addi .a5 .a5 187,
    .shift .sll .d .a5 .a5 12, .addi .a5 .a5 84]

/-- `a5 = m`, `a6 = q`, for the NTT and its inverse. -/
def constsM : List Instr := loadM ++ liq .a6 3329

/-- `d ← d - ⌊d · m / 2⁶⁴⌋ · q`, in `[0, 2q)` for every `d`, with `m` in `a5`,
`q` in `a6` and `t` a temporary. -/
def barrettM (d t : Reg) : List Instr := [.mulhu t d .a5, .mul t t .a6, .sub d d t]

/-- `d ← d mod q`: `barrettM`, then `- q`, fixed up. -/
def reduceM (d t : Reg) : List Instr := barrettM d t ++ [.sub d d .a6] ++ fixup d t .a6

/-- The 128 entries of `T` (each below 3328) as `u32`s at `[b]`, each
`t0 + (T[k] - 2048)` with `t0 = 2048`, through `t2`. -/
def table (T : List Nat) (b : Reg) : List Instr :=
  [.lui .t0 1, .addi .t0 .t0 (-2048)] ++
  (List.range 128).flatMap fun k => [.addi .t2 .t0 ((T.getD k 0 : Int) - 2048), .store .w .t2 b (4 * k)]

/-! ## `ntt` -/

/-- The lazy butterfly on `[a2]` and `[a2 + o]` with the zeta `a4`: `t = ζ·f[j + len]`
less a multiple of `q`, in `[0, 2q)` (`barrettM`), in `t0`, then
`f[j + len] = f[j] - t + 2q` (`2q` in `t5`) and `f[j] = f[j] + t`. -/
def bflyBody (o : Nat) : List Instr :=
  [.load .w .t2 .a2 0, .load .w .t0 .a2 o, .mul .t0 .a4 .t0] ++ barrettM .t0 .t3 ++
  [.sub .t3 .t2 .t0, .add .t3 .t3 .t5, .store .w .t3 .a2 o, .add .t2 .t2 .t0,
    .store .w .t2 .a2 0, .addi .a2 .a2 4]

/-- A block, with `o = 4 len`: its zeta, the end of its first half in `a3`,
then `len` butterflies, and the next block. -/
def nttBlockCode (o : Nat) : Prog isa :=
  .seq (.block [.load .w .a4 .a1 0, .addi .a1 .a1 4, .addi .a3 .a2 o])
    (.seq (.loop (.block (bflyBody o)) (.ne .a2 .a3)) (.block [.addi .a2 .a2 o]))

/-- A layer, with `o = 4 len`: its blocks. -/
def nttLayerCode (o : Nat) : Prog isa :=
  .seq (.block [.addi .a2 .a0 (-1024)]) (.loop (nttBlockCode o) (.ne .a2 .a0))

/-- The offsets `4 len` of the layers of `ntt` but the last. -/
def nttOffs : List Nat := [512, 256, 128, 64, 32, 16]

/-- The offsets `4 len` of the layers of `nttInv` but the last. -/
def nttInvOffs : List Nat := [8, 16, 32, 64, 128, 256]

/-- Layers, one after the other. -/
def layers (code : Nat → Prog isa) : List Nat → Prog isa
  | [] => .block []
  | o :: os => .seq (code o) (layers code os)

/-- A butterfly of the last layer (`len = 2`) on `[a2 + d]` and `[a2 + d + 8]`:
the lazy butterfly, then both coefficients reduced modulo `q` before they are
stored. -/
def lastBfly (d : Nat) : List Instr :=
  [.load .w .t2 .a2 d, .load .w .t0 .a2 (d + 8), .mul .t0 .a4 .t0] ++ barrettM .t0 .t3 ++
  [.sub .t3 .t2 .t0, .add .t3 .t3 .t5] ++ reduceM .t3 .t4 ++
  [.store .w .t3 .a2 (d + 8), .add .t2 .t2 .t0] ++ reduceM .t2 .t4 ++ [.store .w .t2 .a2 d]

/-- A block of the last layer: its zeta, its two butterflies, the next block. -/
def lastBody : List Instr :=
  [.load .w .a4 .a1 0, .addi .a1 .a1 4] ++ lastBfly 0 ++ lastBfly 4 ++ [.addi .a2 .a2 16]

def ntt : Prog isa :=
  .seq (.block (table zetaTable .a1 ++ constsM ++
      ([.add .t5 .a6 .a6, .addi .a0 .a0 1024, .addi .a1 .a1 4] : List Instr)))
    (.seq (layers nttLayerCode nttOffs)
      (.seq (.block [.addi .a2 .a0 (-1024)]) (.loop (.block lastBody) (.ne .a2 .a0))))

/-! ## `nttInv` -/

/-- The lazy inverse butterfly on `[a2]` and `[a2 + o]` with the zeta `a4`:
`f[j] = f[j] + f[j + len]`, then `f[j + len] = ζ·(f[j + len] - f[j] + 64 q)`
less a multiple of `q`, in `[0, 2q)` (`barrettM`; `64 q` in `t5`). -/
def ibflyBody (o : Nat) : List Instr :=
  [.load .w .t2 .a2 0, .load .w .t0 .a2 o, .add .t3 .t2 .t0, .store .w .t3 .a2 0, .sub .t0 .t0 .t2,
    .add .t0 .t0 .t5, .mul .t0 .a4 .t0] ++ barrettM .t0 .t3 ++
  [.store .w .t0 .a2 o, .addi .a2 .a2 4]

/-- A block, with `o = 4 len`: its zeta, the end of its first half in `a3`,
then `len` inverse butterflies, and the next block. -/
def nttInvBlockCode (o : Nat) : Prog isa :=
  .seq (.block [.load .w .a4 .a1 0, .addi .a1 .a1 (-4), .addi .a3 .a2 o])
    (.seq (.loop (.block (ibflyBody o)) (.ne .a2 .a3)) (.block [.addi .a2 .a2 o]))

/-- A layer, with `o = 4 len`: its blocks. -/
def nttInvLayerCode (o : Nat) : Prog isa :=
  .seq (.block [.addi .a2 .a0 (-1024)]) (.loop (nttInvBlockCode o) (.ne .a2 .a0))

/-- `zetaInvScaled = ζ^BitRev7(1) · 3303 mod q`, the zeta of the last layer
times `128⁻¹ = 3303`. -/
def zetaInvScaled : Nat := 1652

/-- The inverse butterfly of the last layer (`len = 128`), with the
multiplication by `128⁻¹` (in `a7`): `f[j] = (f[j] + f[j + 128]) · 3303` and
`f[j + 128] = zetaInvScaled · (f[j + 128] - f[j] + 64 q)` (in `a4`), each
reduced modulo `q`. -/
def lastIBody : List Instr :=
  [.load .w .t2 .a2 0, .load .w .t0 .a2 512, .add .t3 .t2 .t0, .mul .t3 .t3 .a7] ++ reduceM .t3 .t4 ++
  [.store .w .t3 .a2 0, .sub .t0 .t0 .t2, .add .t0 .t0 .t5, .mul .t0 .a4 .t0] ++ reduceM .t0 .t4 ++
  [.store .w .t0 .a2 512, .addi .a2 .a2 4]

def nttInv : Prog isa :=
  .seq (.block (table zetaTable .a1 ++ constsM ++ ([.lui .t5 0x34, .addi .t5 .t5 64] : List Instr) ++
      ([.addi .a0 .a0 1024, .addi .a1 .a1 508] : List Instr)))
    (.seq (layers nttInvLayerCode nttInvOffs)
    (.seq (.block (liq .a4 zetaInvScaled ++ liq .a7 3303 ++ ([.addi .a2 .a0 (-1024), .addi .a3 .a0 (-512)] : List Instr)))
      (.loop (.block lastIBody) (.ne .a2 .a3))))

/-! ## `multiplyNTTs`, added to an accumulator -/

/-- The pair `i`: `a4 = f[2i]`, `t2 = f[2i+1]`, `t3 = g[2i]`,
`t4 = g[2i+1]`, `t5 = h[2i]`, `t6 = h[2i+1]`, the sums in `t0`, `γᵢ` and
the products in `a7`; `h[2i] ← h[2i] + f[2i]·g[2i] + f[2i+1]·g[2i+1]·γᵢ`
and `h[2i+1] ← h[2i+1] + f[2i]·g[2i+1] + f[2i+1]·g[2i]`, reduced. -/
def mulBody : List Instr :=
  [.load .w .a4 .a1 0, .load .w .t2 .a1 4, .load .w .t3 .a2 0, .load .w .t4 .a2 4,
   .load .w .t5 .a0 0, .load .w .t6 .a0 4,
   .mul .t0 .t2 .t4] ++ barrettM .t0 .a7 ++
  [.load .w .a7 .a3 0, .mul .t0 .t0 .a7, .mul .a7 .a4 .t3, .add .t0 .a7 .t0, .add .t0 .t0 .t5] ++
  reduceM .t0 .a7 ++
  [.store .w .t0 .a0 0, .mul .t0 .a4 .t4, .mul .a7 .t2 .t3, .add .t0 .t0 .a7, .add .t0 .t0 .t6] ++
  reduceM .t0 .a7 ++
  [.store .w .t0 .a0 4, .addi .a0 .a0 8, .addi .a1 .a1 8, .addi .a2 .a2 8, .addi .a3 .a3 4,
   .addi .t1 .t1 (-1)]

/-- `h ← h + f ∘ g`, reduced. -/
def multiplyAddNTTs : Prog isa :=
  .seq (.block (table gammaTable .a3 ++ constsM ++ ([.li .t1 128] : List Instr)))
    (.loop (.block mulBody) (.nonzero .t1))

end VG.Impl.MlKem.RISCV64
