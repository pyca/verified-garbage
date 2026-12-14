module

public import VerifiedGarbage.Impl.Ecdsa.RISCV64.Window
public import VerifiedGarbage.Impl.Ecdsa.RISCV64.Verify
public import VerifiedGarbage.Impl.Weierstrass.JacDblA

/-!
# `[k]Q` by four-bit windows on RISC-V, for any `a`

`vg_<curve>_mul(ws)` as `Impl/Ecdsa/RISCV64/Window.lean` computes it, for a
curve with any `a`, on the layout of `Impl/Ecdsa/RISCV64.lean` (`Q` affine in
`R`'s first two slots, `k` at `K`'s slot, `a` at `AP` and `3 b` at `B3P` in
Montgomery's form, the result in `R`), with the curve's Jacobian doubling
`dbl` (`dblJa` for any `a`, `dblJ0` for `a = 0`, `dblJ` for `a = -3`):

1. the table of `[e]Q` for `e < 16` at `c.jt` (`24 n` bytes each, past the
   slots when they reach it), stored through `a6 = s0 + jt` as verification's
   table is (`Verify.Cfg.storePt`): `O = (0 : 1 : 0)` and `Q = (x : y : 1)`,
   then `[e]Q = [e - 1]Q + Q` by a loop of fourteen complete additions
   (`Verify.Cfg.addPt`, `rcb` or, for `a = -3`, `rcb3`) in the slots `D` and
   `T`, each stored through `a6` at the entry the counter `s1` gives (for
   brainpoolP256r1 and brainpoolP384r1, where the loop measured slower,
   unrolled: `mulFnU`);
2. from `R = O`, for the windows `j` from `16 n - 1` down to `0`,
   `R = 16 R + [k_j]Q`:
   * the nibble `k_j` (`nibble`) and the masks of its four bits, then the
     entry by the comb's tree of selections over the sixteen entries at
     `a0 = s0 + jt` (`scanWord`), into `E`;
   * `R = 16 R` (`quad`): `R` in Jacobian coordinates, four doublings by
     `dbl`, back in projective coordinates, and `Y = 1` where `Z = 0`;
   * `T = R + E` by the complete addition, copied to `R`.

The only branch is on the counter, and every address is `s0` plus a
constant, plus `24 n (15 - s1)` for the entry the table's loop stores and
`8 (j >>> 4)` for the nibble's word: only the pointer and the counter may
affect timing.
-/

@[expose] public section

namespace VG.Impl.Ecdsa.RISCV64.WindowA

open VG.RISCV64 VG.Impl.Weierstrass VG.Impl.Weierstrass.RISCV64 VG.Impl.Ecdsa.RISCV64
open VG.Impl.Ecdsa.RISCV64.Window (windows)

namespace Cfg

variable (c : Cfg) (dbl : RcbSlots → Pt → Pt → List FOp)

/-- Zero, as a point (`toJ` and `fromJ` add zero to copy). -/
def zeroPt : Pt := c.pt ZERO ZERO ZERO

/-- `o = p`. -/
def copyPt (o p : Pt) : List Instr := copy c.n o.x p.x ++ copy c.n o.y p.y ++ copy c.n o.z p.z

/-- One addition, for `s1 = j`: `T = D + Q`, then `s1 = j - 1`, `T` stored
to entry `16 - j` and `D = T`. -/
def addStep : Prog isa :=
  .seq (Verify.Cfg.addPt c (c.pt DX DY DZ) (c.pt RX RY ONEP) (c.pt TX TY TZ))
    (.block (decCounter :: Window.Cfg.entPtr c ++ Window.Cfg.storeAt c (c.pt TX TY TZ) ++ copyPt c (c.pt DX DY DZ) (c.pt TX TY TZ)))

/-- The table: `O`, `Q`, then `[e]Q` for `e = 2 … 15` by a loop of fourteen
additions. -/
def build : Prog isa :=
  .seq (.block (Verify.Cfg.storePt c 0 (c.pt ZERO ONEP ZERO) ++ Verify.Cfg.storePt c 1 (c.pt RX RY ONEP) ++
    copyPt c (c.pt DX DY DZ) (c.pt RX RY ONEP) ++ [.li ctr 14])) (.loop (addStep c) more)

/-- `[e + 2]Q = [e + 1]Q + Q` in `T` from `D`, stored, and `D = T`, for
`e` from 0 up to `e`. -/
def adds : Nat → Prog isa
  | 0 => .block []
  | e + 1 => .seq (adds e) <|
    .seq (Verify.Cfg.addPt c (c.pt DX DY DZ) (c.pt RX RY ONEP) (c.pt TX TY TZ))
      (.block (Verify.Cfg.storePt c (e + 2) (c.pt TX TY TZ) ++ copyPt c (c.pt DX DY DZ) (c.pt TX TY TZ)))

/-- `build` with the fourteen additions unrolled, for a curve where the loop
measured slower (brainpoolP256r1, brainpoolP384r1). -/
def buildU : Prog isa :=
  .seq (.block (Verify.Cfg.storePt c 0 (c.pt ZERO ONEP ZERO) ++ Verify.Cfg.storePt c 1 (c.pt RX RY ONEP) ++
    copyPt c (c.pt DX DY DZ) (c.pt RX RY ONEP))) (adds c 14)

/-- The nibble `k_j` of `k` into `t2`, for `j` in `s1`: the word `j >>> 4`
shifted right by `4 j` (modulo 64), and four bits of it. -/
def nibble : List Instr :=
  [.shift .srl .d .t0 ctr 4, .shift .sll .d .t0 .t0 3, .add .t0 .t0 wb] ++ ldAt .t2 .t0 (c.sl K) ++
    [.shift .sll .d .t1 ctr 2, .shiftReg .srl .d .t2 .t2 .t1, .logicImm .and .t2 .t2 15]

/-- The entry of the nibble to `E`: the nibble, its bits' masks, `a0` at the
table, and its `3 n` quadwords, as verification selects its table's
(`Verify.Cfg.scanWord`). -/
def select : List Instr :=
  nibble c ++ (List.range 4).flatMap Comb.Cfg.maskOfBit ++ addAt .a0 wb c.jt ++
    (List.range (3 * c.n)).flatMap (Verify.Cfg.scanWord c)

/-- `R = 16 R`: to Jacobian coordinates in `D`, four doublings between `D`
and `T`, back to `R`, then `Y = 1` where `Z` is zero. -/
def quad : Prog isa :=
  let S := c.rcbSlots
  let R := c.pt RX RY RZ
  let D := c.pt DX DY DZ
  let T := c.pt TX TY TZ
  progs [fprog c.FP (toJ S R (zeroPt c) D), fprog c.FP (dbl S D T), fprog c.FP (dbl S T D),
    fprog c.FP (dbl S D T), fprog c.FP (dbl S T D), fprog c.FP (fromJ S D (zeroPt c) R),
    .block (Ecdh.RISCV64.zeroMask c.n (c.sl RZ) ++ sel c.n (c.sl RY) (c.sl RY) (c.sl ONEP))]

/-- One window: `s1 -= 1`, the entry `E` of the nibble, `R = 16 R`, and
`R = R + E`. -/
def step : Prog isa :=
  .seq (.block (decCounter :: select c)) <|
  .seq (quad c dbl) <|
  .seq (Verify.Cfg.addPt c (c.pt RX RY RZ) (c.pt c.EX c.EY c.EZ) (c.pt TX TY TZ))
    (.block (copyPt c (c.pt RX RY RZ) (c.pt TX TY TZ)))

/-- The body after the table `bld`: `R = O`, then the windows. -/
def bodyOf (bld : Prog isa) : Prog isa :=
  .seq bld <|
  .seq (.block (copyPt c (c.pt RX RY RZ) (c.pt ZERO ONEP ZERO) ++ [.li ctr (windows c)]))
    (.loop (step c dbl) more)

/-- The body: the table, `R = O`, then the windows. -/
def body : Prog isa := bodyOf c dbl (build c)

/-- `body`, the windows' loop aligned to 64 bytes (`.p2align 6`), which the table's loop moves. -/
def bodyA : Prog isa :=
  .seq (build c) <|
  .seq (.block (copyPt c (c.pt RX RY RZ) (c.pt ZERO ONEP ZERO) ++ [.li ctr (windows c)]))
    (.seq (.block [.align 6]) (.loop (step c dbl) more))

/-- `body` with the table's additions unrolled (`buildU`). -/
def bodyU : Prog isa := bodyOf c dbl (buildU c)

/-- `vg_<curve>_mul(ws = a0)`: `s0`, `s1` and `ra` kept around the body, as
`Cfg.mulFn` does, with the working space's base in `s0`. -/
def mulFn : Prog isa :=
  .seq (.block (sdAt .s0 .a0 c.mulSave ++ sdAt .s1 .a0 (c.mulSave + 8) ++ sdAt .ra .a0 (c.mulSave + 16) ++
    [.addi .s0 .a0 0])) <|
  .seq (body c dbl) (.block (ldAt .ra .s0 (c.mulSave + 16) ++ ldAt .s1 .s0 (c.mulSave + 8) ++
    ldAt .s0 .s0 c.mulSave))

/-- `n4` times `ori t0, t0, 0` (4 bytes) and `n2` times `addi t0, t0, 0` (2 bytes, compressed):
padding that changes nothing, to place the code after it. -/
def pad (n4 n2 : Nat) : List Instr :=
  List.replicate n4 (.logicImm .or .t0 .t0 0) ++ List.replicate n2 (.addi .t0 .t0 0)

/-- `bodyA`, the windows' loop `4 n4 + 2 n2` bytes past the 64-byte boundary (`pad`). -/
def bodyP (n4 n2 : Nat) : Prog isa :=
  .seq (build c) <|
  .seq (.block (copyPt c (c.pt RX RY RZ) (c.pt ZERO ONEP ZERO) ++ [.li ctr (windows c)]))
    (.seq (.block [.align 6]) (.seq (.block (pad n4 n2)) (.loop (step c dbl) more)))

/-- `mulFn` with `bodyP`. -/
def mulFnP (n4 n2 : Nat) : Prog isa :=
  .seq (.block (sdAt .s0 .a0 c.mulSave ++ sdAt .s1 .a0 (c.mulSave + 8) ++ sdAt .ra .a0 (c.mulSave + 16) ++
    [.addi .s0 .a0 0])) <|
  .seq (bodyP c dbl n4 n2) (.block (ldAt .ra .s0 (c.mulSave + 16) ++ ldAt .s1 .s0 (c.mulSave + 8) ++
    ldAt .s0 .s0 c.mulSave))

/-- `mulFn` with the windows' loop aligned (`bodyA`). -/
def mulFnA : Prog isa :=
  .seq (.block (sdAt .s0 .a0 c.mulSave ++ sdAt .s1 .a0 (c.mulSave + 8) ++ sdAt .ra .a0 (c.mulSave + 16) ++
    [.addi .s0 .a0 0])) <|
  .seq (bodyA c dbl) (.block (ldAt .ra .s0 (c.mulSave + 16) ++ ldAt .s1 .s0 (c.mulSave + 8) ++
    ldAt .s0 .s0 c.mulSave))

/-- `mulFn` with the table's additions unrolled (`bodyU`). -/
def mulFnU : Prog isa :=
  .seq (.block (sdAt .s0 .a0 c.mulSave ++ sdAt .s1 .a0 (c.mulSave + 8) ++ sdAt .ra .a0 (c.mulSave + 16) ++
    [.addi .s0 .a0 0])) <|
  .seq (bodyU c dbl) (.block (ldAt .ra .s0 (c.mulSave + 16) ++ ldAt .s1 .s0 (c.mulSave + 8) ++
    ldAt .s0 .s0 c.mulSave))

end Cfg

end VG.Impl.Ecdsa.RISCV64.WindowA
