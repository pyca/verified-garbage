module

public import VerifiedGarbage.Impl.Ecdsa.RISCV64.CombS

/-!
# The comb with a short top comb, for a curve whose last addition can fail

`CombS.Cfg.combFn`'s comb, whose last addition is exact unless `k ≡ d (mod n)`
for the bottom comb's round-0 digit `d` (`gamb_last`). For a curve whose
table has scalars `k < n` that make it fail, `e` and `n - e` (the curve's
proof shows there are no others), with `[e]G = (x, y)`: after the comb, `R`
is set to `(x : y : 1)` for `k = e` and `(x : -y : 1)` for `k = n - e`, in
Montgomery's form, by masks (`fix`), without a branch.
-/

@[expose] public section

namespace VG.Impl.Ecdsa.RISCV64.CombS

open VG.RISCV64 VG.Impl.Weierstrass VG.Impl.Weierstrass.RISCV64 VG.Impl.Ecdsa.RISCV64
open VG.Impl.Ecdsa.RISCV64.Comb (KC)

namespace Cfg

variable (c : Cfg)

/-- `x` in Montgomery's form. -/
def montF (x : Nat) : Nat := x * 2 ^ (64 * c.n) % c.C.p

/-- `d` all ones iff the scalar at `K`'s slot is `v`, else zero: the `or` of
its words' `xor`s with `v`'s, in `t0`, and whether that is zero; through
`t1`, `t2` and `t3`. -/
def eqMask (v : Nat) (d : Reg) : List Instr :=
  [.li .t0 0] ++ (List.range c.n).flatMap (fun j =>
    ldAt .t1 wb (c.sl K + 8 * j) ++ Impl.Words.RISCV64.liW .t2 .t3 (BitVec.ofNat 64 (v >>> (64 * j))) ++
      [.logic .xor .t1 .t1 .t2, .logic .or .t0 .t0 .t1]) ++
  [.li .t1 0, .sltu .t0 .t1 .t0, .addi d .t0 (-1)]

/-- The results the comb cannot give, for `[e]G = (x, y)`: the masks of
`k = e` (`a5`) and `k = n - e` (`a6`); `(x, y)` and `-y` in Montgomery's form
to `D`'s slots, `y` replaced by `-y` by `a6`'s mask; then `R = (x : ±y : 1)`
by the mask of either. -/
def fix (e x y : Nat) : List Instr :=
  eqMask c e .a5 ++ eqMask c (c.C.n - e) .a6 ++
  Ecdh.RISCV64.setConst c.n (c.sl DX) (montF c x) ++ Ecdh.RISCV64.setConst c.n (c.sl DY) (montF c y) ++
  Ecdh.RISCV64.setConst c.n (c.sl DZ) (montF c (c.C.p - y)) ++
  [.addi .a7 .a6 0] ++ sel c.n (c.sl DY) (c.sl DY) (c.sl DZ) ++
  [.logic .or .a7 .a5 .a6] ++
  sel c.n (c.sl RX) (c.sl RX) (c.sl DX) ++ sel c.n (c.sl RY) (c.sl RY) (c.sl DY) ++
  sel c.n (c.sl RZ) (c.sl RZ) (c.sl ONEP)

/-- `combFn`, its body followed by `fix`. -/
def combFnX (sym : String) (w J w' c0 e x y : Nat) : Prog isa :=
  .seq (.block ([.lla .t0 sym] ++ sdAt .s0 .a0 c.mulSave ++ sdAt .s1 .a0 (c.mulSave + 8) ++
    sdAt .ra .a0 (c.mulSave + 16) ++ sdAt .s4 .a0 (c.mulSave + 24) ++ [.addi .s0 .a0 0, .addi .s4 .t0 0])) <|
  .seq (.seq (body c w J w' c0) (.block (fix c e x y))) (.block (ldAt .ra .s0 (c.mulSave + 16) ++
    ldAt .s4 .s0 (c.mulSave + 24) ++ ldAt .s1 .s0 (c.mulSave + 8) ++ ldAt .s0 .s0 c.mulSave))

end Cfg

end VG.Impl.Ecdsa.RISCV64.CombS
