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

/-! ### The rounds one loop, the top comb a full comb

For a top comb as wide as the others (`w' = w`), the top comb of round `i` is comb `J` of the
round: its first bit `2 w J + i` and its row, the table's `J`th, are the full combs'. The two
rounds are then one loop over `s1 = s` from `2 (J + 1)` down: comb `s - (J + 1) i` of round
`i = [s ≥ J + 1]`, loaded into the accumulator at `s = 2 J + 1` (round `1`'s top comb), else
added, and after round `1` (`s = J + 1`) the accumulator doubled: one copy of the entry's code. -/

/-- From `s1 = s`: the round `i = [J < s]` to `t1`, the comb `s - (J + 1) i` to `t2`,
through `t3`. -/
def combOf (J : Nat) : List Instr :=
  [.li .t3 (J : Nat), .sltu .t1 .t3 ctr, .addi .t3 .t3 1, .mul .t2 .t1 .t3, .sub .t2 ctr .t2]

/-- The row of comb `s - (J + 1) [J < s]` for `s1 = s`, `s4 + c rowBytes`, to `a0`, through
`t1` and `t5` alone, as `entry` takes a row. -/
def rowOf (w J : Nat) : List Instr :=
  [.li .t1 (J : Nat), .sltu .t5 .t1 ctr, .addi .t1 .t1 1, .mul .t5 .t5 .t1, .sub .t5 ctr .t5] ++
    liAt .t1 (rowBytes c w) ++ [.mul .t5 .t5 .t1, .add .a0 .s4 .t5]

/-- `R = D`, `ZZZ = 1`: round `1`'s top comb loaded into the accumulator. -/
def load : List Instr :=
  copy c.n (c.sl RX) (c.sl DX) ++ copy c.n (c.sl RY) (c.sl DY) ++ copy c.n (c.sl RZ) (c.sl ONEP) ++
    copy c.n (c.sl TX) (c.sl ONEP)

/-- Comb `s1 - 1` of the loop: `s1 -= 1`, its round and comb, its first bit `2 w c + i` to `t0`,
its row `s4 + c rowBytes` to `a0`, the entry; loaded at `s1 = 2 J + 1`, else added; then the
doubling at `s1 = J + 1`. -/
def stepF (w J : Nat) : Prog isa :=
  .seq (.block (decCounter :: combOf J ++ [.li .t3 ((2 * w : Nat) : Int), .mul .t0 .t2 .t3, .add .t0 .t0 .t1])) <|
  .seq (entry c w (rowOf c w J)) <|
  .seq (.block [.li .t1 ((2 * J + 1 : Nat) : Int)]) <|
  .seq (.ite (.eq ctr .t1) (.block (load c)) (madd c)) <|
  .seq (.block [.li .t1 ((J + 1 : Nat) : Int)]) <|
  .ite (.eq ctr .t1) (fprog c.FP (dblZAIP c.rcbSlots (acc c) (c.sl TX))) (.block [])

/-- `body`, its rounds one loop (`stepF`). -/
def bodyF (w J c0 : Nat) : Prog isa :=
  .seq (.block (CombH.Cfg.prep c c0)) <| .seq (.block [.li ctr ((2 * (J + 1) : Nat) : Int)]) <|
  .seq (.loop (stepF c w J) more) <|
  .seq (fprog c.FP (ztohIP (acc c) (c.sl TX))) (.block (zeroFix c))

/-- `combFnX`, its body `bodyF`. -/
def combFnXF (sym : String) (w J c0 e x y : Nat) : Prog isa :=
  .seq (.block ([.lla .t0 sym] ++ sdAt .s0 .a0 c.mulSave ++ sdAt .s1 .a0 (c.mulSave + 8) ++
    sdAt .ra .a0 (c.mulSave + 16) ++ sdAt .s4 .a0 (c.mulSave + 24) ++ [.addi .s0 .a0 0, .addi .s4 .t0 0])) <|
  .seq (.seq (bodyF c w J c0) (.block (fix c e x y))) (.block (ldAt .ra .s0 (c.mulSave + 16) ++
    ldAt .s4 .s0 (c.mulSave + 24) ++ ldAt .s1 .s0 (c.mulSave + 8) ++ ldAt .s0 .s0 c.mulSave))

/-! ### The rounds one loop, the top comb narrower

For a top comb of `w' < w` teeth, the loop of `stepF` with comb `J` of each round the top comb:
its first bit `2 w J + i` and its row, the table's `J`th, at `J` rows of `w` teeth, are what
`combOf` and `rowOf` give for comb `J`, and its entry is of `w'` teeth (`top`'s). Two copies of the
entry's code, one of each width. -/

/-- `stepF`, comb `J` of a round the top comb's entry of `w'` teeth. -/
def stepG (w J w' : Nat) : Prog isa :=
  .seq (.block (decCounter :: combOf J ++ [.li .t3 ((2 * w : Nat) : Int), .mul .t0 .t2 .t3, .add .t0 .t0 .t1,
    .li .t3 (J : Nat)])) <|
  .seq (.ite (.eq .t2 .t3) (entry c w' (rowOf c w J)) (entry c w (rowOf c w J))) <|
  .seq (.block [.li .t1 ((2 * J + 1 : Nat) : Int)]) <|
  .seq (.ite (.eq ctr .t1) (.block (load c)) (madd c)) <|
  .seq (.block [.li .t1 ((J + 1 : Nat) : Int)]) <|
  .ite (.eq ctr .t1) (fprog c.FP (dblZAIP c.rcbSlots (acc c) (c.sl TX))) (.block [])

/-- `body`, its rounds one loop (`stepG`). -/
def bodyG (w J w' c0 : Nat) : Prog isa :=
  .seq (.block (CombH.Cfg.prep c c0)) <| .seq (.block [.li ctr ((2 * (J + 1) : Nat) : Int)]) <|
  .seq (.loop (stepG c w J w') more) <|
  .seq (fprog c.FP (ztohIP (acc c) (c.sl TX))) (.block (zeroFix c))

/-- `combFn`, its body `bodyG`. -/
def combFnG (sym : String) (w J w' c0 : Nat) : Prog isa :=
  .seq (.block ([.lla .t0 sym] ++ sdAt .s0 .a0 c.mulSave ++ sdAt .s1 .a0 (c.mulSave + 8) ++
    sdAt .ra .a0 (c.mulSave + 16) ++ sdAt .s4 .a0 (c.mulSave + 24) ++ [.addi .s0 .a0 0, .addi .s4 .t0 0])) <|
  .seq (bodyG c w J w' c0) (.block (ldAt .ra .s0 (c.mulSave + 16) ++ ldAt .s4 .s0 (c.mulSave + 24) ++
    ldAt .s1 .s0 (c.mulSave + 8) ++ ldAt .s0 .s0 c.mulSave))

/-- `combFnX`, its body `bodyG`. -/
def combFnXG (sym : String) (w J w' c0 e x y : Nat) : Prog isa :=
  .seq (.block ([.lla .t0 sym] ++ sdAt .s0 .a0 c.mulSave ++ sdAt .s1 .a0 (c.mulSave + 8) ++
    sdAt .ra .a0 (c.mulSave + 16) ++ sdAt .s4 .a0 (c.mulSave + 24) ++ [.addi .s0 .a0 0, .addi .s4 .t0 0])) <|
  .seq (.seq (bodyG c w J w' c0) (.block (fix c e x y))) (.block (ldAt .ra .s0 (c.mulSave + 16) ++
    ldAt .s4 .s0 (c.mulSave + 24) ++ ldAt .s1 .s0 (c.mulSave + 8) ++ ldAt .s0 .s0 c.mulSave))

end Cfg

end VG.Impl.Ecdsa.RISCV64.CombS
