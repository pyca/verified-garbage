module

public import VerifiedGarbage.Impl.MlKem.PPC64LE.Poly
public import VerifiedGarbage.Impl.MlDsa.PPC64LE.VNttInv
public import VerifiedGarbage.Spec.MlDsa

/-!
# ML-DSA on PPC64LE: the arithmetic of polynomials

For `q = 8380417 < 2²³`, the coefficients are `u32`s. The scalar code loads
them zero-extended (`lwz`), stores the low word (`stw`) and computes on all
64 bits; the vector code computes on the four word lanes of a vector
register. The timing of the vector multiplications (`vmuleuw`, `vmulouw`,
`vmuluwm`) does not depend on their operands (see `TCB/PPC64LE/Isa.lean`).

`vg_mldsa_ntt` and `vg_mldsa_inv_ntt` are vector code (`VNtt.lean`,
`VNttInv.lean`); `saving` saves `r14` and `r15` for the callers' frames.

* `vg_mldsa_multiply_ntt(h = r3, f = r4, g = r5)`: `h[i] = f[i] · g[i]`
  mod `q`, four coefficients at a time, on the word lanes of the vector
  registers (`r6` the offset of the row of four, `r7` counting the 64 rows).
  Montgomery's reduction of the product `p = a·b < q²` by `2³²` (`mont`):
  its high words (`vmuleuw`, `vmulouw`, then `vperm`), `m = p · q⁻¹ mod 2³²`
  (`vmuluwm` twice), the high words of `m·q`, and `X = ⌊p / 2³²⌋ − ⌊m·q /
  2³²⌋ + q`, which is `(p − m·q) / 2³² + q`, so `X·2³² ≡ p` modulo `q`, and
  is in `(0, 2q)`. Then `X · (2³² mod q)` by Shoup's product, reduced
  (`VNtt.smul`, with `c = 2³² mod q` and `c' = ⌊c · 2³² / q⌋`), is `p mod q`.
  `vg_mldsa_multiply_add_ntt` then adds `h[i]` and reduces by `vminuw`.
* `vg_mldsa_add(f = r3, g = r4)`, `vg_mldsa_sub(f = r3, g = r4)`: ML-KEM's
  loops over rows of four coefficients (`Impl.MlKem.PPC64LE.vloop`,
  `vaddBody`, `vsubBody`), with `q = 8380417` in every word of `v0`.

Every address is a pointer plus a constant, and every branch depends on a
counter or a pointer: only the pointers can affect timing.
-/

@[expose] public section

namespace VG.Impl.MlDsa.PPC64LE.Arith

open VG.PPC64LE
open VG.Impl.MlKem.PPC64LE (vloop vaddBody vsubBody)

/-- `r ← v` for `v < 2³¹`: its high and low halves, by `lis` and `ori`. -/
def loadImm (r : Reg) (v : Nat) : List Instr :=
  [.lis r (BitVec.ofNat 16 (v / 65536)), .ori r r (BitVec.ofNat 16 (v % 65536))]

/-- `r ← q = 0x7FE001`. -/
def loadQ (r : Reg) : List Instr := loadImm r 8380417

/-- Entry `k` of the table `T`, through `r12`, at `[b + 4k]`. -/
def tabStep (T : Nat → Nat) (b : Reg) (k : Nat) : List Instr :=
  loadImm .r12 (T k) ++ [.store .w .r12 b (4 * k)]

/-- The 256 entries of `T` as `u32`s at `[b]`, through `r12`. -/
def table (T : Nat → Nat) (b : Reg) : List Instr := (List.range 256).flatMap (tabStep T b)

/-- `body`, with `r14` and `r15` saved in a frame each around it. -/
def saving (body : Prog isa) : Prog isa :=
  .frame (.push .r14) (.frame (.push .r15) body (.pop .r15)) (.pop .r14)

/-! ## `multiplyNTT` and `multiplyAddNTT` -/

/-- `q⁻¹ mod 2³²`, `c = 2³² mod q` and Shoup's `c' = ⌊c · 2³² / q⌋`. -/
def qInv : Nat := 58728449
def cR : Nat := 4193792
def cRp : Nat := VNtt.shoup cR

/-- `v` in every word of `d`, through `r12`. -/
def splatC (d : VReg) (v : Nat) : List Instr := VNtt.loadImm .r12 v ++ [.mtvsrd d .r12, .vop (.splat true d d 1)]

/-- `v4 = q`, `v1 = q⁻¹ mod 2³²`, `v2 = c` and `v3 = c'` in every word, and the
control of the high words of the even and odd products in `v5`; the offset
`r6` and the count `r7`. -/
def vconsts : List Instr :=
  splatC .v4 VNtt.q ++ (splatC .v1 qInv ++ (splatC .v2 cR ++ (splatC .v3 cRp ++
    (VNtt.ctl .v5 0 4 2 6 ++ [.li .r6 0, .li .r7 64]))))

/-- The rows at offset `r6` of `f` and `g` in `v8` and `v9`. -/
def vrows : List Instr := [.lxvd2x .v8 .r4 .r6, .lxvd2x .v9 .r5 .r6]

/-- `v8 ← X`, Montgomery's reduction of the products of `v8` and `v9`, plus
`q`; through `v6`, `v7` and `v9`. -/
def mont : List Instr :=
  [.vop (.mulu false true .v6 .v8 .v9), .vop (.mulu true true .v7 .v8 .v9), .vop (.perm .v6 .v6 .v7 .v5),
   .vop (.muluwm .v7 .v8 .v9), .vop (.muluwm .v7 .v7 .v1),
   .vop (.mulu false true .v8 .v7 .v4), .vop (.mulu true true .v9 .v7 .v4), .vop (.perm .v8 .v8 .v9 .v5),
   .vop (.sub true .v8 .v6 .v8), .vop (.add false .v8 .v8 .v4)]

/-- The row stored, the offset advances, `r7` counts down. -/
def vtail : List Instr := [.stxvd2x .v8 .r3 .r6, .addi .r6 .r6 16, .subi .r7 .r7 1]

/-- `h[i] + v8`, reduced, through `v9`. -/
def addH : List Instr :=
  [.lxvd2x .v9 .r3 .r6, .vop (.add false .v8 .v8 .v9), .vop (.sub true .v9 .v8 .v4), .vop (.minu true .v8 .v8 .v9)]

def mulBody : List Instr := vrows ++ mont ++ VNtt.smul .v8 ++ vtail

def mulAddBody : List Instr := vrows ++ mont ++ VNtt.smul .v8 ++ addH ++ vtail

def mul : Prog isa := .seq (.block vconsts) (.loop (.block mulBody) (.nonzero .d .r7))

def mulAdd : Prog isa := .seq (.block vconsts) (.loop (.block mulAddBody) (.nonzero .d .r7))

/-! ## `add` and `sub` -/

def add : Prog isa := .seq (.block (splatC .v0 VNtt.q)) (vloop vaddBody)

def sub : Prog isa := .seq (.block (splatC .v0 VNtt.q)) (vloop vsubBody)

end VG.Impl.MlDsa.PPC64LE.Arith
