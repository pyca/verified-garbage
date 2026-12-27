module

public import VerifiedGarbage.Impl.Weierstrass.X86_64.Window
public import VerifiedGarbage.Impl.Weierstrass.X86_64.Window0
public import VerifiedGarbage.Impl.Weierstrass.X86_64.Inv
public import VerifiedGarbage.Impl.Weierstrass.X86_64.Inv52
public import VerifiedGarbage.Impl.Weierstrass.X86_64.Inv30
public import VerifiedGarbage.Impl.Weierstrass.X86_64.TCombJ
public import VerifiedGarbage.Impl.Weierstrass.X86_64.TCombGeneral
public import VerifiedGarbage.Impl.Weierstrass.X86_64.TCombHJ
public import VerifiedGarbage.Impl.P384.X86_64.PairComb
public import VerifiedGarbage.Impl.Weierstrass.TCombWords
public import VerifiedGarbage.Spec.Weierstrass
public import VerifiedGarbage.Spec.Ecdsa
public import VerifiedGarbage.Impl.Weierstrass.Layout.Mul
public import VerifiedGarbage.Impl.Weierstrass.Layout.Inverse
public import VerifiedGarbage.Impl.Weierstrass.Layout.CheckPoint

/-!
# ECDSA signing on x86-64

`vg_ecdsa_<curve>_sign(out = rdi, d = rsi, digest = rdx, k = rcx,
scratch = r8) -> eax`, for a curve whose field elements and scalars are `n`
64-bit words (`n = 4` for the 256-bit curves, at most 6), from the code of
`Impl/Weierstrass/X86_64.lean`:

1. the callee-saved registers are saved in the working space, whose base is
   then `rdi`, and `out` is kept in `xmm10`, which no function the
   signature calls writes (the field code uses every general register but
   `rdi`, `rsp` and `rbp`); `k`, `d` and
   the hash are read big-endian into slots,
   and the constants (the moduli, `a`, `3b`, `G` and Montgomery's ones in
   Montgomery form and `R² mod n`) are stored as immediates;
2. the bits of `k` are expanded into a table;
3. `R = [k]G` by the fixed-base comb from the curve's tables in a `static`
   (`Impl/Weierstrass/X86_64/TComb.lean`, its additions those for `a = -3`,
   with `b R mod p` in `EM`), for a curve that has them, or by Hamburg's
   signed comb (`Impl/Weierstrass/X86_64/TCombGeneral.lean`, `gMulM3`) from
   the bits of `k + c₀` for one whose `vg_<curve>_mul_base` runs it (`hmb`), else
   by the ladder from `R = O = (0 : 1 : 0)`, then
   `x = X Z^(p-2)` (Montgomery's form left by a multiplication by 1) and
   `r = x mod n` (a conditional subtraction, as `x < p < 2n`);
4. `s = k^(n-2) (e + r d) mod n`, in Montgomery form modulo `n`, then left;
   the powers `Z^(p-2)` and `k^(n-2)` (`pPow`, `nPow`) are inverses by divsteps
   (`Impl/Weierstrass/X86_64/Inv.lean`), their working area past the tables of
   bits;
5. the flag: `d` and `k` in `[1, n-1]`, `r ≠ 0` and `s ≠ 0`, as a mask, which
   selects `r ‖ s` or zeros for `out` (big-endian), and is returned as 0 or 1.

`R = O` (impossible for `k` in `[1, n-1]`) gives `Z = 0`, so `x = 0` and
`r = 0`, as the specification says. Everything is computed whatever the
flag, and only the pointers may affect timing.
-/

@[expose] public section

namespace VG.Impl.Ecdsa.X86_64

open VG.X86_64 VG.Impl.Mont.X86_64 VG.Impl.Mont VG.Impl.Weierstrass.X86_64 VG.Impl.Weierstrass

/-- `-m⁻¹ mod 2⁶⁴`, for odd `m`, by Newton's iteration. -/
def minv (m : Nat) : Nat :=
  let inv := (List.range 6).foldl (fun x _ => x * ((2 + 2 ^ 64 - m * x % 2 ^ 64) % 2 ^ 64) % 2 ^ 64) 1
  (2 ^ 64 - inv) % 2 ^ 64

/-- The working space: the saved registers in bytes `[0, 48)`, then
slots of `n` words (`slot n i`), then the tables of bits (`bitsAt`). -/
def slot (n i : Nat) : Nat := 64 + 8 * n * i

/-! Slot numbers. -/
def MP := 0
def MN := 1
def TMP := 2
def ZERO := 3
def ONE := 4
def ONEP := 5
def AP := 6
def B3P := 7
def GX := 8
def GY := 9
def R2N := 10
def ONEN := 11
def EXPP := 12
def EXPN := 13
def RX := 14
def RY := 15
def RZ := 16
def DX := 17
def DY := 18
def DZ := 19
def TX := 20
def TY := 21
def TZ := 22
def T0 := 23
def T1 := 24
def T2 := 25
def T3 := 26
def T4 := 27
def T5 := 28
def ACC := 29
def PT := 30
def K := 31
def D := 32
def E := 33
def XM := 34
def X := 35
def RR := 36
def KM := 37
def RM := 38
def DM := 39
def EM := 40
def TT := 41
def SM := 42
def SS := 43
def FLAG := 44
/-- The number of slots. -/
def nslots := 45

/-- Three tables of bits: that of `k` (`j = 0`), and two that functions use as
working space. `64 n` bytes each, and a word of zeros past them that the
comb's last digit may read. -/
def bitsAt (n j : Nat) : Nat := slot n nslots + (64 * n + 8) * j

/-- The window method's slots, past the tables of bits (over the inversion's
working area, which each inversion initializes): `k + offset J`
(`n + 1` words, two slots), the table of its bits (`64 (n + 1)` bytes, ten
slots) and, past slot `83` (the temporary area for six words, `sl`), the
table of points `[1 … 8]P` (24 slots), below `8192` bytes for up to nine
words. -/
def WK : Nat := 71
def WB : Nat := 73
def WT : Nat := 84

/-- A fixed-base comb for `G`: its digits' width `w`, its tables
(`tbl[j][m - 1]` is `[m 2^(w j)]G`, affine, for `j < combJ` and
`m = 1 … 2^(w-1)`), its starting point `[2^(w-1) Σ_j 2^(wj)]G`, and the
name of the `static` holding the tables (`Artifact.consts`). -/
structure CombData where
  w : Nat
  tbl : List (List (Nat × Nat))
  start : Nat × Nat
  tsym : String
  /-- Whether the comb adds Booth's digits by Jacobian mixed additions
  (`TCombCfg.combJ`), else by the complete ones (`TCombCfg.comb`). -/
  jac : Bool := false
  /-- Whether that comb selects each window's entry during the previous
  window's addition, where it selects with AVX2 (`TCombCfg.pipe`). -/
  pipe : Bool := false

/-- Hamburg's signed comb for `G` with Jacobian additions
(`TCombCfg.combHJ`), for a curve with `a = -3`: its `d.w` teeth and tables
(the `static` `d.tsym`, which the configuration declares as its `gtab`), its
`s` rounds, and the scalars `k` for which its last addition, the mixed one,
would add a point to itself, each with `[k]G` (affine), which the code
selects for them (`Cfg.hfixOne`). -/
structure HCombData where
  d : CombData
  s : Nat
  fix : List (Nat × Nat × Nat)
  /-- Whether the comb doubles by the formulas for any `a` (`TCombCfg.dblA`,
  with `a R mod p` in `EM`), for a curve with `a ≠ -3`. -/
  dblA : Bool := false
  /-- Whether the table is plain and stored by columns (`tcombWordsCols`),
  and `vg_<curve>_mul_base` runs on it the comb with its products in pairs
  (`Impl.P384.X86_64.Pairs.combP`, for P-384) instead. -/
  cols : Bool := false

/-- A curve as the code has it: `n` words, its parameters, and the comb for
`G`, if it has one (else `[k]G` is by the ladder). -/
structure Cfg where
  n : Nat
  C : Spec.Weierstrass.Curve
  comb : Option CombData := none
  /-- Use the variable-base window formulas for `a = -3`; otherwise use
  the general complete-addition ladder. -/
  windows : Bool := true
  /-- Whether to multiply modulo `p` and `n` with BMI2 and ADX (`Mod.adx`). -/
  adx : Bool := false
  /-- Whether the comb selects its entries 32 bytes at a time, with AVX2
  (`TCombCfg.avx2`). -/
  avx2 : Bool := false
  /-- Whether verification reads the comb's entries for `[u]G` by direct,
  public lookups (`u` is public) and compares `x mod n` with `r` in
  projective coordinates, without inverting `Z` (which needs `n < p ≤ 2n`). -/
  pubVerify : Bool := false
  /-- The table of `[m]G`, `m = 1 … 2^(w-1)`, that verification's generator
  digits of width `w = d.w` index, when they do not index the comb's first
  row: a comb of one window (`d.tbl` its one row), in the tables of constants
  (`combConsts`). -/
  gtab : Option CombData := none
  /-- The signed comb that `vg_<curve>_mul_base` runs (`mulBaseH`), if any,
  instead of `comb`. -/
  hcomb : Option HCombData := none
  /-- The table of the top comb of the signed comb of `gtab` with a narrower top comb
  (`Cfg.gMulGT`), if any: its static's name and its row of affine points, in the tables
  of constants (`combConsts`). -/
  gtop : Option (String × List (Nat × Nat)) := none
  /-- Tables of constants that custom point functions read (a `vg_<curve>_mul_base`, a verifier's): their
  statics' names and their words, in the tables of constants (`combConsts`). -/
  xtabs : List (String × List (BitVec 64)) := []
  /-- Whether the joint verifier's loop, which runs the most products modulo
  `p` of verification, writes them out (`Mod.inl`, `MH`) where the others
  call the function computing them. (The comb calls it: written out, its
  products made `vg_p384_mul_base` 17 KB longer, for 4.5% of the public
  key's time on processors without AVX2, the only ones that run it.) -/
  hot : Bool := false
  /-- The curve whose function `vg_<curve>_mul_base`
  (`Proof/Weierstrass/MulBaseContract.lean`) computes `[k]G` (`mulBaseFn`), which the
  signature and public key derivation call, with the table of `k`'s bits it
  makes; else they run them inline. -/
  mulBase : Option Impl.Weierstrass.MulBase.Curve := none
  /-- For a curve without a comb, the curve whose `vg_<curve>_mul`
  (`Proof/Weierstrass/MulContract.lean`) computes `[k]Q` by the ladder (`mulFn`),
  which the signature, the public key, ECDH and verification call, if any. -/
  mul : Option Impl.Weierstrass.Mul.Curve := none
  /-- The curve whose functions `vg_<curve>_inv_mod_p` and
  `vg_<curve>_inv_mod_n` (`Proof/Weierstrass/InverseContract.lean`) compute `Z^(p-2)`
  and `k^(n-2)` (`invFn`), which every function calls (`pPow`, `nPow`);
  else they run them inline. -/
  inverse : Option Impl.Weierstrass.Inverse.Curve := none
  /-- With `inverse`, for four, six or nine words: whether the inversions are calls of
  the one function that every such curve of as many words shares, `vg_inv4`
  (`invSharedName`; `InvCfg.seed`), which reads its modulus, input and constants
  where the call stores them (`invArgs`, `invConsts`), rather than of the curve's own. -/
  invShared : Bool := false
  /-- With `invShared`: whether the shared inversion runs the first 14
  divsteps of each chunk as a call of `vg_divsteps14` (`InvCfg.invD`), as the
  code is emitted, rather than in place (`InvCfg.inv`), as its proofs run it. -/
  divCalls : Bool := false
  /-- With `invShared`, for six or nine words: whether the inversions are calls of
  `vg_inv6_ifma` or `vg_inv9_ifma` (`Inv52.code`), whose updates run in AVX512_IFMA
  lanes, rather than of `vg_inv6` or `vg_inv9`. -/
  invIfma : Bool := false
  /-- With `invShared`, for six words and not `invIfma`: whether the inversions are calls
  of `vg_inv6_avx2` (`Inv30.code`), whose updates run in AVX2 lanes, rather than of
  `vg_inv6`. -/
  invAvx2 : Bool := false
  /-- The curve whose functions the products (`Mod.fn`) and the inversions modulo
  `p` and `n`, for what they share (`InvCfg.invParts`), call, if any. -/
  fns : Option String := none
  /-- The curve whose function `vg_<curve>_check_point`
  (`Proof/Weierstrass/CheckPointContract.lean`) checks the public point and selects
  the point ECDH and verification multiply (`Ecdh.X86_64.Cfg.check`); else
  they run it inline. -/
  checkPoint : Option Impl.Weierstrass.CheckPoint.Curve := none
  /-- The bits the window method's scalars have: `8 len`, but for a curve
  whose `n` has fewer bits than its `len` bytes (P-521's `n < 2⁵²¹`, in 66
  bytes), as many as `n` has. ECDH reduces its `d` below `2^nbits` before
  the window method (`Impl.Ecdh.X86_64.Cfg.maskK`); a `d` it changes is out
  of range, and its result is discarded. -/
  nbits : Nat := 8 * C.len
  /-- The bits of the scalar that the comb reads: all of its words', but for a
  curve whose `n` has fewer bits than its words (P-521), as many as `n` has.
  The comb then computes `[k mod 2^combBits]G`; a `k` that changes is out of
  range, and the result discarded. -/
  combBits : Nat := 64 * n
  /-- For a curve with `vg_<curve>_mul` (`mul`), whether its ladder's
  additions are calls of `vg_<curve>_add_complete` (`addCompleteFn`), the
  complete addition its comb and windows call, and its callers run it inline
  (`mulRun`) rather than calling it, so that it calls only that function. -/
  mulAdd : Bool := false
  /-- For a curve with `vg_<curve>_mul` (`mul`) and `a` zero or `-3`, whether it
  multiplies by windows (`mulFnW`: `WinCfg.window0` or `WinCfg.window3`, `mulWindow`)
  rather than by the ladder, its products calls of `mulPFn`. -/
  mulWin : Bool := false
  /-- Whether ECDH's odd window method builds its table of odd multiples by a
  call of `vg_<curve>_ecdh_table` (with `fnSuffix`, `Ecdh.X86_64.Cfg.tableFn`),
  which the curve's ECDH functions with the same layout share. -/
  ecdhTable : Bool := false
  /-- Whether the parts of joint verification (`Verify.X86_64.Cfg.jointVerifyWith`) that
  are the same for every way of computing the points are calls of
  functions, `vg_ecdsa_<curve>_verify_<part>` (with `fnSuffix`, `Verify.X86_64.Cfg.shareV`),
  which the curve's verification functions with the same configuration share. -/
  verifyShared : Bool := false
  /-- Whether `x = X Z⁻¹` out of Montgomery form, the first two products of
  the public key's, ECDH's and the signature's tails, is a call of one
  function, `vg_<curve>_affine_x` (`affineX`, named after `inverse`'s curve),
  which they share: for a curve whose products are inline (`affineOn`). -/
  affine : Bool := false
  /-- The function of the products modulo `p` of code that runs once after
  ECDH's odd windows (`coldB`) and the comb's loop (`TCombCfg.cold`), if any: in general arithmetic, so that the code
  with BMI2 and ADX calls it too. -/
  coldFn : Option String := none
  /-- The function of the products modulo `p` that decompression runs once
  (`coldFB`), if any, in general arithmetic as `coldFn`. -/
  decFn : Option String := none
  /-- The function of the products modulo `p` that the public joint
  verification's tail runs once (`Verify.X86_64.Cfg.jointTail`), if any, in
  general arithmetic as `coldFn`. -/
  verifyColdFn : Option String := none
  /-- For `vg_<curve>_mul_base` (`mulBase`), if not 0: the rounds of
  Hamburg's signed comb from the tables of `gtab`, whose additions are those
  for `a = -3`, mixed but for the doubling (`gMulM3`), in place of `comb`'s. -/
  hmb : Nat := 0
  /-- For Hamburg's comb with a top comb (`hmb` and `gtop`): the scalars its last addition
  fails for, each with its `[k]G`, affine, which `vg_<curve>_mul_base` sets after it
  (`hfixOne`). -/
  hfix : List (Nat × Nat × Nat) := []

namespace Cfg

variable (c : Cfg)

/-- `R = 2^(64 n)`. -/
def R : Nat := 2 ^ (64 * c.n)

/-- The bits of the hash's `len` bytes that are not `e`'s: `8 len - N`, for
`N` the bits of `n` (0 but for P-521's 7). -/
def sh : Nat := 8 * c.C.len - Spec.Ecdsa.nBits c.C

/-- `x R mod p`. -/
def mont (x : Nat) : Nat := x * c.R % c.C.p

/-- Slot `i`; for nine words (P-521) and six (P-384), whose products modulo
`p` are calls of a function (`Mont.callOf`), the temporary area (`TMP`) is in
that function's own working space, which a call changes: for nine words in
slot `55`'s place (`Mont.fnTmp`), over the second table of bits (`bitsAt 1`);
for six in slot `83`'s (`Mont.fnTmp6`), between the window method's table of bits
and its table of points. Slot `55` or `83` (which nothing uses) is in its
place, so that distinct slots stay apart. -/
def sl (i : Nat) : Nat :=
  slot c.n (if c.n = 9 then (if i = TMP then 55 else if i = 55 then TMP else i)
    else if c.n = 6 then (if i = TMP then 83 else if i = 83 then TMP else i) else i)

def MP' : Mod :=
  { n := c.n, mo := c.sl MP, tmp := c.sl TMP, minv := BitVec.ofNat 64 (minv c.C.p), red := Red.ofModulus c.n c.C.p,
    adx := c.adx, sparse := sparseOk c.n c.C.p, fn := c.fns.map (s!"vg_{·}_mul_p") }
/-- `MP'` for the inversion by divsteps: for nine words (P-521) its last
product is without BMI2 and ADX, the one place their code differs, so that
both configurations call one function (`pSuffix`). -/
def MPI : Mod := { c.MP' with adx := c.adx && c.n != 9 }
/-- `MP'`, but written out in the loops that run the most products (`hot`). -/
def MH : Mod := { c.MP' with inl := c.hot }
/-- The order: for four words, whose products are calls of a function
(`opProgN`), without BMI2 and ADX, so that both configurations call it. -/
def MN' : Mod :=
  { n := c.n, mo := c.sl MN, tmp := c.sl TMP, minv := BitVec.ofNat 64 (minv c.C.n), adx := c.adx && c.n != 4,
    fnN := fnNOk c.n c.C.n, fn := c.fns.map (s!"vg_{·}_mul_n") }


/-- Field products after inversion, inline but for the functions of `mulPtr`. -/
def mulPS (o a b : Nat) : Prog isa := opProgI c.MP' (.mul o a b)

def pt (x y z : Nat) : Pt := ⟨c.sl x, c.sl y, c.sl z⟩

def rcbSlots : RcbSlots := ⟨c.sl AP, c.sl B3P, c.sl T0, c.sl T1, c.sl T2, c.sl T3, c.sl T4, c.sl T5⟩

def ladderCfg : LadderCfg where
  M := c.MP'
  S := c.rcbSlots
  G := c.pt GX GY ONEP
  R := c.pt RX RY RZ
  D := c.pt DX DY DZ
  T := c.pt TX TY TZ
  bits := bitsAt c.n 0
  nbits := 64 * c.n

/-- The comb's digits: `combJ` of `w` bits cover the scalar's `combBits`. -/
def combJ (w : Nat) : Nat := (c.combBits + w - 1) / w

/-- The comb for `[k]G`, into `R`, from the table of the bits of `k` and the
curve's tables of constants, the `static` `d.tsym` (`Artifact.consts`), with
`b R mod p` in `EM` (free until `scalar`). Its addition for `a = -3` does
not read `a`, whose slot is `EM`'s too, so that the comb reads only `p`,
zero and what it writes itself (`vg_<curve>_mul_base`). -/
def combCfg (d : CombData) : TCombCfg where
  M := c.MP'
  S := { c.rcbSlots with a := c.sl EM, b3 := c.sl EM }
  A := c.pt RX RY RZ
  E := c.pt TX TY TZ
  D := c.pt DX DY DZ
  neg := c.sl PT
  zero := c.sl ZERO
  bits := bitsAt c.n 0
  kbytes := c.combBits
  tsym := d.tsym
  w := d.w
  J := c.combJ d.w
  start := (c.mont d.start.1, c.mont d.start.2)
  one := c.mont 1
  avx2 := c.avx2
  pipe := d.pipe && c.avx2
  coldFn := c.coldFn

/-- Whether the signed comb's table is plain and by columns (`HCombData.cols`). -/
def hcols : Bool :=
  match c.hcomb with
  | some h => h.cols
  | none => false

/-- Whether the configuration's tables are plain and by columns (`combWords`): the signed comb's is
(`hcols`), and it has no other comb. -/
def colsH : Bool := c.comb.isNone && c.hcols

/-- The comb's tables, in memory (`Artifact.consts`): Montgomery's rows, or plain columns (`colsH`). -/
def combWords (d : CombData) : List (BitVec 64) :=
  if c.colsH then tcombWordsCols c.n d.tbl else tcombWords c.n c.R c.C.p d.tbl

/-- The tables of constants of the functions that run the comb
(`Artifact.consts`): none without one. -/
def combConsts : List (String × List (BitVec 64)) :=
  (match c.comb, c.gtab with
  | some d, none => [(d.tsym, c.combWords d)]
  | none, none => []
  | some d, some g => [(d.tsym, c.combWords d), (g.tsym, c.combWords g)]
  | none, some g => [(g.tsym, c.combWords g)]) ++
  (match c.gtop with
  | some (n, row) => [(n, tcombWords c.n c.R c.C.p [row])]
  | none => []) ++
  c.xtabs

/-- The combs of the signed comb of `d`'s `w` teeth and `s` rounds: enough
for the window method's `nbits` (at least those of `n`). -/
def hcombNc (d : CombData) (s : Nat) : Nat := (c.nbits + d.w * s - 1) / (d.w * s)

/-- The bits the signed comb reads, `N = w s nc`. -/
def hcombN (d : CombData) (s : Nat) : Nat := d.w * s * c.hcombNc d s

/-- The offset `c₀ = (2^N - 1 - n) / 2` of the scalar whose bits the signed
comb reads. -/
def hcombC0 (d : CombData) (s : Nat) : Nat := (2 ^ c.hcombN d s - 1 - c.C.n) / 2

/-- The signed comb of `h` with Jacobian additions: `combCfg`'s, but its `w J`
bits the `N` the comb reads (`J = s nc`). -/
def combCfgHJ (h : HCombData) : TCombCfg :=
  { c.combCfg h.d with kbytes := c.hcombN h.d h.s, J := h.s * c.hcombNc h.d h.s, dblA := h.dblA }

/-- For `f = (k, x, y)`: `R = (x R : y R : R) mod p` if the scalar is `k`,
else `R` kept: `K - k mod 2^(64 n)` into `DX` (`n + 1` words), the mask of
its being nonzero (`nzMask`), and the point at `T` selected. -/
def hfixOne (f : Nat × Nat × Nat) : List Instr :=
  WinCfg.addConst c.n (c.sl K) (c.sl DX) (2 ^ (64 * c.n) - f.1) ++ nzMask c.n (c.sl DX) ++
    setConst c.n (c.sl TX) (c.mont f.2.1) ++ setConst c.n (c.sl TY) (c.mont f.2.2) ++
    setConst c.n (c.sl TZ) (c.mont 1) ++ selPt c.n (c.pt RX RY RZ) (c.pt TX TY TZ) (c.pt RX RY RZ)

/-- `vg_<curve>_mul_base`'s body with the signed comb of `h`: `k + c₀` into
`DX` (`n + 1` words), the planes of its low `N` bits (`bitsPl`), `b R mod p` (`a R mod p` for
`h.dblA`, which the doubling reads) in `EM`, the comb, and the results for the scalars its last addition fails for
(`hfixOne`); with its table by columns (`h.cols`), the comb of products in pairs on it (`Pairs.combP`), which
reads the integer 1 at `ONE`, in place of `EM` and the comb. -/
def mulBaseH (h : HCombData) : Prog isa :=
  .seq (.block (WinCfg.addConst c.n (c.sl K) (c.sl DX) (c.hcombC0 h.d h.s))) <|
  .seq (bitsPl h.s (c.hcombN h.d h.s) (c.sl DX) (bitsAt c.n 0)) <|
  match h.cols with
  | false =>
    .seq (.block (setConst c.n (c.sl EM) (c.mont (if h.dblA then c.C.a else c.C.b)))) <|
    .seq ((c.combCfgHJ h).combHJ h.s) <|
    .block (h.fix.flatMap c.hfixOne)
  | true =>
    .seq (Impl.P384.X86_64.Pairs.combP (c.combCfgHJ h) h.d.tsym (c.sl ONE)) (.block (h.fix.flatMap c.hfixOne))

/-- `R = [k]G`, from the table of the bits of `k`: by the comb (with `b R mod p`
in `EM` for its complete addition for `a = -3`), or the ladder.
`publicLookup` permits direct table lookup only for public scalars. -/
def gMul (publicLookup : Bool := false) : Prog isa :=
  match c.comb with
  | some d => .seq (.block (setConst c.n (c.sl EM) (c.mont c.C.b))) (TCombCfg.comb (c.combCfg d) publicLookup)
  | none => ladder c.ladderCfg

/-- `R = [k]G` for a secret `k`: as `gMul`, but by the comb with Booth's digits
and Jacobian mixed additions (`TCombCfg.combJ`) for a curve whose comb has
them (`jac`). -/
def gMulK : Prog isa :=
  match c.comb with
  | some d => if d.jac then .seq (.block (setConst c.n (c.sl EM) (c.mont c.C.b))) (TCombCfg.combJ (c.combCfg d))
      else c.gMul
  | none => c.gMul

/-- The inversions by divsteps, their working area past the tables of bits. -/
def invP : InvCfg := .ofMod c.MPI (c.sl ACC) (c.sl RZ) (bitsAt c.n 3) c.C.p
def invN : InvCfg := .ofMod c.MN' (c.sl ACC) (c.sl KM) (bitsAt c.n 3) c.C.n

/-- The inversion that curves of as many words share (`invShared`), for `p` and
for `n`: the modulus in `DX`'s slot, the input in `DY`'s, and its constants,
the seed and `-m⁻¹ mod 2⁶⁴`, in `PT`'s and `TMP`'s slots, which it does not
otherwise use. -/
def invCfgS (M : Mod) (m : Nat) : InvCfg :=
  .ofModS { M with mo := c.sl DX } (c.sl ACC) (c.sl DY) (bitsAt c.n 3) m (c.sl PT) (c.sl TMP)

/-- A shared inversion's modulus and input, from `M`'s and slot `base`. -/
def invArgs (M : Mod) (base : Nat) : List Instr :=
  copy c.n (c.sl DX) M.mo ++ copy c.n (c.sl DY) (c.sl base)

/-- The stores of a shared inversion's constants: `-m⁻¹ mod 2⁶⁴` of `M` in
`TMP`'s slot and the `n` words of `seed` in `PT`'s, through `rax`. -/
def invConsts (M : Mod) (seed : Nat) : List Instr :=
  [wordLoad M.minv.toNat, .store (sc (c.sl TMP)) .rax] ++
  (List.range c.n).flatMap fun i =>
    [wordLoad (BitVec.ofNat 64 (seed >>> (64 * i))).toNat, .store (sc (c.sl PT + 8 * i)) .rax]

/-- The window method's digits, for scalars below `2^nbits` (ECDH's `d`
reduced by `maskK`, or verification's `v < n`): `⌈(nbits + 2) / 4⌉`, enough
for the recoding's carry; `2 len + 1` when `nbits = 8 len`. -/
def winJ : Nat := (c.nbits + 5) / 4

/-- The window method's areas. -/
def winK : Nat := c.sl WK
def winBits : Nat := c.sl WB
def winTbl : Nat := c.sl WT

/-- The window method for `[k]P`, `P` at `px`, `py`, `ONEP`, into `R`, from the
scalar at `k`'s slot, with `b R mod p` at `bm` for the complete addition for
`a = -3`. -/
def winCfg (px py bm : Nat) : WinCfg where
  M := c.MH
  S := { c.rcbSlots with b3 := c.sl bm }
  P := c.pt px py ONEP
  R := c.pt RX RY RZ
  E := c.pt TX TY TZ
  D := c.pt DX DY DZ
  neg := c.sl PT
  zero := c.sl ZERO
  bits := c.winBits
  tbl := c.winTbl
  J := c.winJ
  one := c.mont 1

/-- The suffix of the functions' names: `_adx` with BMI2 and ADX. -/
def fnSuffix : String := if c.adx then "_adx" else ""

/-- The name of the function that `WinCfg.window`'s additions call (the curve named
by `checkPoint`). -/
def winAddFn : String :=
  (match c.checkPoint with
    | some C => s!"vg_{C.curve}_win_add"
    | none => "vg_win_add") ++ c.fnSuffix

/-- The name of the function that `WinCfg.window`'s doublings call, as
`winAddFn`: the joint verifier's (`PointOps.dblCall`). -/
def winDblFn : String :=
  (match c.checkPoint with
    | some C => s!"vg_{C.curve}_jac_double_core"
    | none => "vg_jac_double_core") ++ c.fnSuffix

/-- The signed comb for `[k]G` from `d`'s tables (`nc` tables of `H`
entries), `s` rounds, its addition's `a` the constant `a R mod p`, from the
bits of `k + c₀` at the table of `k`'s bits (`bitsAt n 0`), its `w J` bits the
`N` the comb reads (`J = s nc`). -/
def combCfgG (d : CombData) (s : Nat) : TCombCfg :=
  { c.combCfg d with
    S := { c.rcbSlots with b3 := c.sl EM }
    bits := bitsAt c.n 0
    kbytes := c.hcombN d s
    J := s * c.hcombNc d s }

/-- `k + c₀` from `src` to `T0` (`n + 1` words, into `T1`), and the bits of
its `n` low words to the table of `k`'s bits: what the signed comb of `d`
reads, for `k < n`, whose `k + c₀` is below `2^N ≤ 2^(64 n)`
(`vg_<curve>_mul_base`, which writes neither `winK` nor past the table). -/
def hPrepB (d : CombData) (s src : Nat) : Prog isa :=
  .seq (.block (WinCfg.addConst c.n src (c.sl T0) (c.hcombC0 d s))) (bits (c.sl T0) (bitsAt c.n 0) (8 * c.n))

/-- `R = [k]G`, from the bits of `k + c₀`, by the signed comb of
`combCfgG d s` with the additions `add` and the doubling `dbl`, after `b R
mod p` is put in `EM`. -/
def gMulGW (d : CombData) (s : Nat) (add dbl : Prog isa) : Prog isa :=
  .seq (.block (setConst c.n (c.sl EM) (c.mont c.C.b))) ((c.combCfgG d s).combH s add dbl)

/-- The name of the signed comb's addition for `a = -3`, `vg_<curve>_comb_add`
(the curve of `mulBase`). -/
def hm3AddFn : String :=
  match c.mulBase with
  | some C => s!"vg_{C.curve}_comb_add"
  | none => "vg_comb_add"

/-- The signed comb's addition for `a = -3`: `D = A + E`, mixed (`rcb3m`,
`E`'s `Z` is one), with `b R mod p` in `EM`: a call of `hm3AddFn`, so that
the comb's two loops share its code. -/
def hm3Add (d : CombData) (s : Nat) : Prog isa :=
  let K := c.combCfgG d s
  .call c.hm3AddFn (fprogB K.M (rcb3m K.S K.A K.E K.D))

/-- The signed comb's doubling for `a = -3`: `D = A + E` (`rcb3`, `E` a copy
of `A`), which the comb runs once: a call of the window method's addition
(`winAddFn`), which is the same code. -/
def hm3Dbl (d : CombData) (s : Nat) : Prog isa :=
  let K := c.combCfgG d s
  .call c.winAddFn (fprogB K.M (rcb3 K.S K.A K.E K.D))

/-- `R = [k]G` by the signed comb for `a = -3` (`hm3Add`, `hm3Dbl`). -/
def gMulM3 (d : CombData) (s : Nat) : Prog isa := c.gMulGW d s (c.hm3Add d s) (c.hm3Dbl d s)

/-! ### With XYZZ additions and a narrower top comb

The full combs are `d`'s rows (`d.tbl`, of `d.w` teeth); above them, a top comb of `t`
teeth whose row is the configuration's `gtop` (at its static). The comb adds by the
XYZZ mixed addition and doubles by the formulas for any `a` (`TCombCfg.dblA`), `a` and
`S.b3` (which neither formula reads) `a R mod p` at `ap`: the setup's (`AP`), or one
that `vg_<curve>_mul_base` puts in its own `EM`. -/

/-- The bits the comb with a top comb of `t` teeth reads: `w s` for each full comb, `t s`. -/
def hcombNT (d : CombData) (s t : Nat) : Nat := d.w * s * d.tbl.length + t * s

/-- The offset `c₀ = (2^N - 1 - n) / 2` of the scalar it reads. -/
def hcombC0T (d : CombData) (s t : Nat) : Nat := (2 ^ hcombNT d s t - 1 - c.C.n) / 2

/-- The slots of the comb with XYZZ additions: `rcbSlots`, its `a` and `b3` (not read)
`a R mod p` at `ap`. -/
def rcbSlotsA (ap : Nat := AP) : RcbSlots := { c.rcbSlots with a := c.sl ap, b3 := c.sl ap }

/-- Its full combs' configuration: `combCfgG`'s, `d.tbl.length` combs a round, doubling for
any `a` (read at `ap`), its additions and doubling calls of `fn`'s functions if any. -/
def combCfgGT (d : CombData) (s : Nat) (ap : Nat := AP) (fn : Option String := none) : TCombCfg :=
  { c.combCfgG d s with
    S := c.rcbSlotsA ap
    J := s * d.tbl.length
    kbytes := d.w * (s * d.tbl.length)
    dblA := true
    xyzzFn := fn
    xyzzSfx := c.fnSuffix }

/-- `R = [k]G` by the signed comb with a top comb of `t` teeth, its table at `tsT`: its full
combs pipelined where `d` asks for it (`pipe`) and the comb can (`TCombCfg.combHJTV`). -/
def gMulGT (d : CombData) (s t : Nat) (tsT : String) (ap : Nat := AP) (fn : Option String := none) :
    Prog isa :=
  (c.combCfgGT d s ap fn).combHJTV ((c.combCfgGT d s ap fn).topCfg s t tsT) s

/-- The teeth of a top comb of the row `row`, of `2^(t - 1)` entries. -/
def topTeeth (row : List (Nat × Nat)) : Nat := row.length.log2 + 1

/-- The name of the curve of `vg_<curve>_mul_base` (`mulBase`). -/
def mulBaseCurve : String :=
  match c.mulBase with
  | some C => C.curve
  | none => "curve"

/-- `vg_<curve>_mul_base`'s body with Hamburg's comb with a top comb (`hmb`, `gtop`):
`k + c₀` into `DX` (`n + 1` words), the table of its low `n` words' bits, `a R mod p` in
`EM`, the comb (`gMulGT`, its additions and doubling calls of `vg_<curve>_comb_madd` and
`vg_<curve>_comb_dbl`), and the results for the scalars its last addition fails for
(`hfix`, `hfixOne`). -/
def mulBaseT (d : CombData) (s : Nat) (top : String × List (Nat × Nat)) : Prog isa :=
  .seq (.block (WinCfg.addConst c.n (c.sl K) (c.sl DX) (c.hcombC0T d s (topTeeth top.2)))) <|
  .seq (bits (c.sl DX) (bitsAt c.n 0) (8 * c.n)) <|
  .seq (.block (setConst c.n (c.sl EM) (c.mont c.C.a))) <|
  .seq (c.gMulGT d s (topTeeth top.2) top.1 EM (some c.mulBaseCurve)) <|
  .block (c.hfix.flatMap c.hfixOne)

/-- The tables `vg_<curve>_mul_base` reads: `comb`'s, or `gtab`'s for
a signed comb (`hcomb`, `hmb`). -/
def mulBaseTbl : Option CombData := if c.hmb = 0 ∧ c.hcomb.isNone = true then c.comb else c.gtab

/-- `k + offset J` and its bits, from the slot at `k`. -/
def winPrep (k : Nat) : Prog isa :=
  .seq (.block (WinCfg.addConst c.n k c.winK (WinCfg.offset c.winJ)))
    (bits c.winK c.winBits (8 * (c.n + 1)))

/-- The inversion by divsteps of `P`, in parts with `fns`. -/
def invOf (P : InvCfg) : Prog isa :=
  match c.fns with
  | some curve => InvCfg.invParts P curve
  | none => InvCfg.inv P

/-- `Z^(p-2)` and `k^(n-2)` into `ACC`, inline: by divsteps. -/
def pPowI : Prog isa := c.invOf c.invP
def nPowI : Prog isa := c.invOf c.invN

/-- The callee-saved registers, and where they are saved. -/
def saved : List (Reg × Nat) := [(.rbx, 0), (.r12, 16), (.r13, 24), (.r14, 32), (.r15, 40)]

/-- Where `vg_<curve>_inv_mod_p` and `_n` keep the callee-saved registers,
which they change: `PT`'s slot, part of their own working space. -/
def invSaved : List (Reg × Nat) := saved.map fun (r, d) => (r, c.sl PT + d)

/-- The inversion `body` between saving the callee-saved registers in `PT`'s
slot and restoring them: for six words or more, whose slot holds them. -/
def invFnS (body : Prog isa) : Prog isa :=
  .seq (.block (c.invSaved.map fun p => .store { base := .rdi, disp := p.2 } p.1)) <|
  .seq body <|
  .block (c.invSaved.map fun p => .mov p.1 (.mem { base := .rdi, disp := p.2 }))

/-- The callee-saved registers but `rbp`, which the inversions do not write, and the `xmm`
register each is kept in by the functions of four words, which write no vector register. -/
def invKeptX : List (Reg × XReg) :=
  [(.rbx, .xmm0), (.r12, .xmm2), (.r13, .xmm3), (.r14, .xmm4), (.r15, .xmm5)]

/-- A function's `body` between copying the callee-saved registers into
`xmm0`–`xmm5` and back: for four words. -/
def invFnX (body : Prog isa) : Prog isa :=
  .seq (.block (invKeptX.map fun (r, x) => .xop (.movq x r))) <|
  .seq body <|
  .block (invKeptX.map fun (r, x) => .movqR r x)

/-- `invKeptX`, for `vg_<curve>_mul`, whose body does not write `rbp` either. -/
def mulKeptX : List (Reg × XReg) := invKeptX

/-- `invFnX` with `mulKeptX`: for `vg_<curve>_mul`. -/
def mulFnX (body : Prog isa) : Prog isa :=
  .seq (.block (mulKeptX.map fun (r, x) => .xop (.movq x r))) <|
  .seq body <|
  .block (mulKeptX.map fun (r, x) => .movqR r x)

/-- `vg_<curve>_inv_mod_p` or `_n` (`_adx` with BMI2 and ADX): the inversion
`body`, keeping the callee-saved registers in `PT`'s slot (`invFnS`), or in
`xmm` registers for fewer than six words (`invFnX`). -/
def invFn (body : Prog isa) : Prog isa := if c.n < 6 then invFnX body else c.invFnS body

/-- The suffix of `vg_<curve>_inv_mod_n`'s name: `fnSuffix`, but none for nine
words, whose products modulo `n` use neither BMI2 nor ADX (`Mont.X86_64.mul`),
so that both configurations call the one function. -/
def nSuffix : String := if c.n = 9 then "" else c.fnSuffix

/-- The suffix of `vg_<curve>_inv_mod_p`'s name: `fnSuffix`, but none for nine
words, whose inversion multiplies without BMI2 and ADX (`MPI`), so that both
configurations call the one function. -/
def pSuffix : String := if c.n = 9 then "" else c.fnSuffix

/-- `c` as its code is emitted: the shared inversion's divsteps called (`divCalls`). -/
def divs : Cfg := { c with divCalls := true }

/-- The name of the inversion that curves of as many words share (`invShared`). -/
def invSharedName : String :=
  if c.n = 4 then "vg_inv4" else if c.n = 6 then "vg_inv6" else "vg_inv9"

/-- The IFMA inversion's slots: the modulus at `DX`, the input at `DY`, the result at
`ACC`, the seed at `PT`, `-m⁻¹` at `TMP`, and its working area ending where the
inversions' working area (`bitsAt c.n 3`, `64 n + 64` bytes) ends; its shape, six
words in eight limbs or nine in eleven, and passes enough for the divsteps of
P-384's and P-521's moduli. -/
def inv52Cfg : VG.Impl.Weierstrass.X86_64.Inv52.Cfg :=
  { mo := c.sl DX, x := c.sl DY, out := c.sl ACC, st := c.sl PT, minv := c.sl TMP,
    n := c.n, L := if c.n = 9 then 11 else 8, gap := if c.n = 9 then 2 else 3,
    passes := if c.n = 9 then 24 else 18,
    fb := bitsAt c.n 3 + (64 * c.n + 64) - VG.Impl.Weierstrass.X86_64.Inv52.FRAME }

/-- The IFMA inversion's name. -/
def inv52Name : String := if c.n = 9 then "vg_inv9_ifma" else "vg_inv6_ifma"

/-- The AVX2 inversion's slots: the IFMA inversion's (`inv52Cfg`), with its larger working
area ending where the inversions' working area ends. -/
def inv30Cfg : VG.Impl.Weierstrass.X86_64.Inv52.Cfg :=
  { c.inv52Cfg with fb := bitsAt c.n 3 + (64 * c.n + 64) - VG.Impl.Weierstrass.X86_64.Inv30.FRAME }

/-- `[ACC] = [base]^(m-2)` modulo `M`'s modulus `m`, by a call of the shared inversion
(`vg_inv6_ifma` or `vg_inv9_ifma` with `invIfma`, `vg_inv6_avx2` with `invAvx2`). -/
def invCallS (M : Mod) (m base : Nat) : Prog isa :=
  if c.invIfma then
    .seq (.block (c.invArgs M base ++ c.invConsts M (VG.Impl.Weierstrass.X86_64.Inv52.seed c.inv52Cfg m)))
      (.call c.inv52Name (VG.Impl.Weierstrass.X86_64.Inv52.code c.inv52Cfg))
  else if c.invAvx2 then
    .seq (.block (c.invArgs M base ++ c.invConsts M (VG.Impl.Weierstrass.X86_64.Inv30.seed m)))
      (.call "vg_inv6_avx2" (VG.Impl.Weierstrass.X86_64.Inv30.code c.inv30Cfg))
  else
  .seq (.block (c.invArgs M base ++ c.invConsts M ((c.invCfgS M m).seedOf m)))
    (.call c.invSharedName (invFnX (if c.divCalls then InvCfg.invD (c.invCfgS M m) else InvCfg.inv (c.invCfgS M m))))

/-- `Z^(p-2)` and `k^(n-2)` into `ACC`: calls of `vg_<curve>_inv_mod_p` and
`_n` (`invFn`), else inline (`pPowI`, `nPowI`). -/
def pPow : Prog isa :=
  match c.inverse with
  | some C =>
    if c.invShared then c.invCallS c.MP' c.C.p RZ
    else .call (s!"vg_{C.curve}_inv_mod_p" ++ c.pSuffix) (c.invFn c.pPowI)
  | none => c.pPowI
def nPow : Prog isa :=
  match c.inverse with
  | some C =>
    if c.invShared then c.invCallS c.MN' c.C.n KM
    else .call (s!"vg_{C.curve}_inv_mod_n" ++ c.nSuffix) (c.invFn c.nPowI)
  | none => c.nPowI

/-- The constants, and `R = (0 : 1 : 0)`: slots and values. -/
def consts : List (Nat × Nat) :=
  [(MP, c.C.p), (MN, c.C.n), (ZERO, 0), (ONE, 1), (ONEP, c.mont 1), (AP, c.mont c.C.a),
    (B3P, c.mont (3 * c.C.b)), (GX, c.mont c.C.gx), (GY, c.mont c.C.gy), (R2N, c.R * c.R % c.C.n),
    (ONEN, c.R % c.C.n), (RX, 0), (RY, c.mont 1), (RZ, 0)]

/-- Slot `hs`, if any, shifted right by `sh`. -/
def shiftCode (hs : Option Nat) : List Instr :=
  match hs with
  | some i => if c.sh = 0 then [] else shrWords c.n (c.sl i) c.sh
  | none => []

/-- Saves them, with the working space in `r8`, which then goes to `rdi`
(`out` going to `r14` meanwhile); reads `k`, `d` and the hash, and shifts
the number in slot `hs`, if any, right by `sh`, the bits of a hash that are
not `e`'s; stores the constants; sets `R = (0 : 1 : 0)` and the flag to all
ones; and keeps `out` in `xmm10`, which nothing after it writes: every
general register is some field product's or inversion's, and the vector
registers that the curves' functions write are `xmm0`–`xmm5` and
`xmm11`–`xmm15`, but P-384's and P-521's, which keep `xmm10` meanwhile. -/
def setupWith (hs : Option Nat) : List Instr :=
  saved.map (fun (r, d) => .store { base := .r8, disp := (d : Int) } r) ++
  ([.mov .r14 (.reg .rdi), .mov .rdi (.reg .r8)] : List Instr) ++
  loadBytes c.C.len c.n (c.sl K) .rcx ++ loadBytes c.C.len c.n (c.sl D) .rsi ++
  loadBytes c.C.len c.n (c.sl E) .rdx ++
  c.shiftCode hs ++
  c.consts.flatMap (fun (i, x) => setConst c.n (c.sl i) x) ++
  setConst 1 (c.sl FLAG) (2 ^ 64 - 1) ++ ([.xop (.movq .xmm10 .r14)] : List Instr)

/-- The signature's setup: the hash, `e`, in slot `E`. -/
def setup : List Instr := c.setupWith (some E)

/-- The name of the function of a part, `vg_<curve>_<part>`, that the curve's
functions share whatever their products modulo `p` and `n` (the curve named by
`checkPoint`). -/
def partName (part : String) : String :=
  match c.checkPoint with
  | some C => s!"vg_{C.curve}_{part}"
  | none => s!"vg_ec_{part}"

/-- The function of `setupWith hs`: one for each slot it shifts, where it shifts. -/
def setupName (hs : Option Nat) : String :=
  c.partName (if c.sh = 0 then "setup" else match hs with
    | none => "setup"
    | some i => if i = E then "setup_e" else "setup_d")

/-- `setupWith hs`, as a call of its function. -/
def setupC (hs : Option Nat) : Prog isa := .call (c.setupName hs) (.block (c.setupWith hs))

/-- The mask `rdx` of `[a] ≠ 0` (all ones if it is not zero). -/
def nonzero (a : Nat) : List Instr :=
  ([.mov .rdx (.mem (sc a))] : List Instr) ++ ((List.range (c.n - 1)).map fun j => .alu .or .rdx (.mem (sc (a + 8 * (j + 1))))) ++
  ([.alu32 .xor .rcx (.reg .rcx), .alu .sub .rcx (.reg .rdx), .alu .sbb .rdx (.reg .rdx)] : List Instr)

/-- The mask `rax` of `[a] < n` (all ones if it is), through `rdx`. -/
def ltN (a : Nat) : List Instr :=
  ((List.range c.n).flatMap fun j =>
    [.mov .rdx (.mem (sc (a + 8 * j))), .alu (if j = 0 then .sub else .sbb) .rdx (.mem (sc (c.sl MN + 8 * j)))]) ++
  ([.alu .sbb .rax (.reg .rax)] : List Instr)

/-- The flag `&=` the mask `rdx`. -/
def andFlag : List Instr :=
  [.mov .rax (.mem (sc (c.sl FLAG))), .alu .and .rax (.reg .rdx), .store (sc (c.sl FLAG)) .rax]

/-- `[a]` is in `[1, n-1]`: the flag `&=` both masks (`nonzero` keeps `rax`). -/
def checkRange (a : Nat) : List Instr :=
  c.ltN a ++ c.nonzero a ++ ([.alu .and .rdx (.reg .rax)] : List Instr) ++ c.andFlag

/-- `[a] ≠ 0`: the flag `&=` its mask. -/
def checkNonzero (a : Nat) : List Instr := c.nonzero a ++ c.andFlag

/-- A product modulo `p` of the signature's finish: a call of
`vg_<curve>_mul_mod_p` where `opProg` makes one. -/
def mulPF (o a b : Nat) : Prog isa := opProg c.MP' (.mul o a b)

/-- A product modulo `p` of the public key's finish: a call of `vg_<curve>_mul_mod_p`
where `opProg` makes one, for P-521 too, whose public key runs its four products once. -/
def mulPK (o a b : Nat) : Prog isa := opProg c.MP' (.mul o a b)

/-- Whether `affineX` is a call: `affine`, for a curve with `inverse` (whose
name the function takes) and products inline (`Mont.callOf`), so that the
function calls nothing. -/
def affineOn : Bool := c.affine && c.inverse.isSome && c.n != 9 && (Mont.callOf c.MP').isNone

/-- `vg_<curve>_affine_x`'s name. -/
def affineName : String := s!"vg_{(c.inverse.map (·.curve)).getD ""}_affine_x"

/-- `x = X Z⁻¹` out of Montgomery form, with `Z⁻¹ R` in `ACC`: `XM = X · ACC`
and `X = XM · 1`, a call of `vg_<curve>_affine_x` (`affineOn`). -/
def affineX : Prog isa :=
  .call c.affineName (.seq (c.mulPF (c.sl XM) (c.sl RX) (c.sl ACC)) (c.mulPF (c.sl X) (c.sl XM) (c.sl ONE)))

/-- `x = X Z⁻¹` (a call of `vg_<curve>_affine_x` if `affineOn`), `r = x mod n`,
`k R mod n`, and the checks of `d`, `k`, `r`. -/
def middle : Prog isa :=
  if c.affineOn then
    progs [c.affineX,
      .block (Mont.X86_64.add c.MN' (c.sl RR) (c.sl X) (c.sl ZERO)),
      opProgN c.MN' (.mul (c.sl KM) (c.sl K) (c.sl R2N)),
      .block (c.checkRange (c.sl D) ++ c.checkRange (c.sl K) ++ c.checkNonzero (c.sl RR))]
  else
  progs [c.mulPF (c.sl XM) (c.sl RX) (c.sl ACC),
    c.mulPF (c.sl X) (c.sl XM) (c.sl ONE),
    .block (Mont.X86_64.add c.MN' (c.sl RR) (c.sl X) (c.sl ZERO)),
    opProgN c.MN' (.mul (c.sl KM) (c.sl K) (c.sl R2N)),
    .block (c.checkRange (c.sl D) ++ c.checkRange (c.sl K) ++ c.checkNonzero (c.sl RR))]

/-- `r ‖ s` (or zeros) to `out` (from `xmm10`), the flag's low bit to `rax`, and the
callee-saved registers restored. -/
def finish : List Instr :=
  ([.movqR .rsi .xmm10, .mov .rcx (.mem (sc (c.sl FLAG)))] : List Instr) ++
  storeBytes c.C.len c.n .rsi 0 (c.sl RR) ++ storeBytes c.C.len c.n .rsi c.C.len (c.sl SS) ++
  ([.mov .rax (.reg .rcx), .alu .and .rax (.imm 1)] : List Instr) ++
  saved.map (fun (r, d) => .mov r (.mem (sc d)))

/-- `s = k⁻¹ (e + r d) mod n`, with `k⁻¹ R` in `ACC`, and its check. -/
def scalar : Prog isa :=
  progs [opProgN c.MN' (.mul (c.sl RM) (c.sl RR) (c.sl R2N)),
    opProgN c.MN' (.mul (c.sl DM) (c.sl D) (c.sl R2N)),
    opProgN c.MN' (.mul (c.sl EM) (c.sl E) (c.sl R2N)),
    opProgN c.MN' (.mul (c.sl TT) (c.sl RM) (c.sl DM)),
    .block (Mont.X86_64.add c.MN' (c.sl TT) (c.sl TT) (c.sl EM)),
    opProgN c.MN' (.mul (c.sl SM) (c.sl ACC) (c.sl TT)),
    opProgN c.MN' (.mul (c.sl SS) (c.sl SM) (c.sl ONE)),
    .block (c.checkNonzero (c.sl SS) ++ c.finish)]

/-- `vg_<curve>_mul_base`'s body: the table of `k`'s bits, then `[k]G` into
`R` (`gMulK`); with a signed comb with Jacobian additions (`hcomb`),
`mulBaseH`; for Hamburg's comb with the mixed addition (`hmb`), the bits of
`k + c₀` (`hPrepB`), then `[k]G` into `R` by it (`gMulM3`), or with a top comb
(`gtop`), `mulBaseT`. -/
def mulBaseBody : Prog isa :=
  match c.hcomb with
  | some h => c.mulBaseH h
  | none =>
    match c.hmb, c.gtab, c.gtop with
    | s + 1, some d, some top => c.mulBaseT d (s + 1) top
    | s + 1, some d, none => .seq (c.hPrepB d (s + 1) (c.sl K)) (c.gMulM3 d (s + 1))
    | _, _, _ => .seq (bits (c.sl K) (bitsAt c.n 0) (8 * c.n)) c.gMulK

/-- Where `vg_<curve>_mul_base` keeps the callee-saved registers, which it
changes: `ACC`'s slot, part of its own working space, and for fewer than six
words, which it cannot hold, the rest in `TT`'s, also its own. -/
def mulBaseSaved : List (Reg × Nat) :=
  saved.map fun (r, d) => (r, if d < 8 * c.n then c.sl ACC + d else c.sl TT + (d - 8 * c.n))

/-- The slots `vg_<curve>_mul_base` writes besides `gMulK`'s: where it keeps
the callee-saved registers (`mulBaseSaved`). -/
def mulBaseSlots : List Nat := if c.n < 6 then [ACC, TT] else [ACC]

/-- `vg_<curve>_mul_base` (`_adx` with BMI2 and ADX): its body, between
saving the callee-saved registers in `ACC`'s slot and restoring them. -/
def mulBaseFn : Prog isa :=
  .seq (.block (c.mulBaseSaved.map fun p => .store { base := .rdi, disp := p.2 } p.1)) <|
  .seq c.mulBaseBody <|
  .block (c.mulBaseSaved.map fun p => .mov p.1 (.mem { base := .rdi, disp := p.2 }))

/-- The ladder of `vg_<curve>_mul`: the signature's, with its point at `ACC`,
`PT` (its copy of `Q`), `ONEP`. -/
def mulLadder : LadderCfg := { c.ladderCfg with G := c.pt ACC PT ONEP }

/-- `vg_<curve>_mul`'s body: the table of `k`'s bits, `Q` (in `R`'s first two
slots) copied to `ACC` and `PT`, `R` the point at infinity (from zero and
one), then `R = [k]Q` by the ladder, with the formulas for `a = 0` if the
curve's `a` is zero (`Q` is affine). -/
def mulBody : Prog isa :=
  .seq (bits (c.sl K) (bitsAt c.n 0) (8 * c.n)) <|
  .seq (.block (copy c.n (c.sl ACC) (c.sl RX) ++ copy c.n (c.sl PT) (c.sl RY) ++
    copy c.n (c.sl RX) (c.sl ZERO) ++ copy c.n (c.sl RY) (c.sl ONEP) ++ copy c.n (c.sl RZ) (c.sl ZERO)))
    (ladder c.mulLadder (c.C.a == 0))

/-- The window method of `vg_<curve>_mul` with windows (`mulWin`): `Q` at
`ACC`, `EM`, `ONEP` (`ECDH`'s `winCfg` but for the point). -/
def mulWinCfg : WinCfg := c.winCfg ACC EM B3P

/-- The name of `mulFnW`'s products' function, `vg_<curve>_mul_p`. -/
def mulCurve : String := match c.mul with
  | some C => C.curve
  | none => ""
def mulPFn : String := match c.decFn with
  | some f => f
  | none => s!"vg_{c.mulCurve}_mul_p"

/-- The name of `mulFnW`'s additions' function, `vg_<curve>_add0` (`a = 0`) or
`vg_<curve>_add3`. -/
def mulAddFn : String := if c.C.a == 0 then s!"vg_{c.mulCurve}_add0" else s!"vg_{c.mulCurve}_add3"

/-- The name of `mulFnW`'s doublings' function, `vg_<curve>_dbl0`. -/
def mulDblFn : String := s!"vg_{c.mulCurve}_dbl0"

/-- The window method of `mulBodyW`: `window0` with `3 b R mod p` for `a = 0`,
else `window3` with `b R mod p` (for `a = -3`). -/
def mulWindow : Prog isa :=
  if c.C.a == 0 then WinCfg.window0 c.mulWinCfg (c.mont (3 * c.C.b)) (some c.mulPFn)
  else WinCfg.window3 c.mulWinCfg (c.mont c.C.b) (some c.mulPFn)

/-- `mulWindow` with its additions and doublings calls: of `vg_<curve>_add0`
and `vg_<curve>_dbl0` (`window0F`), else of `vg_<curve>_add3` (`window3F`). -/
def mulWindowF : Prog isa :=
  if c.C.a == 0 then WinCfg.window0F c.mulWinCfg (c.mont (3 * c.C.b)) (some c.mulPFn) c.mulAddFn c.mulDblFn
  else WinCfg.window3F c.mulWinCfg (c.mont c.C.b) (some c.mulPFn) c.mulAddFn

/-- `vg_<curve>_mul`'s body with windows: `Q` (in `R`'s first two slots)
copied to `ACC` and `EM`, `k + offset J` and its bits (`winPrep`), then
`R = [k]Q` by `window0`, with `3 b R mod p` put in `neg` before each
addition and each iteration's doublings. -/
def mulBodyW : Prog isa :=
  .seq (.block (copy c.n (c.sl ACC) (c.sl RX) ++ copy c.n (c.sl EM) (c.sl RY))) <|
  .seq (c.winPrep (c.sl K)) <|
  c.mulWindow

/-- `mulBodyW` with its additions calls of `vg_<curve>_add0` and its
doublings calls of `vg_<curve>_dbl0` (`window0F`): the code `vg_<curve>_mul`
runs. -/
def mulBodyWF : Prog isa :=
  .seq (.block (copy c.n (c.sl ACC) (c.sl RX) ++ copy c.n (c.sl EM) (c.sl RY))) <|
  .seq (c.winPrep (c.sl K)) <|
  c.mulWindowF

/-- Where `mulFnW` keeps the callee-saved registers: the table of `k`'s bits,
which the window method does not use (its selection writes `xmm0`–`xmm5`,
where `invFnX` keeps them). -/
def mulWinSaved : List (Reg × Nat) := saved.map fun (r, d) => (r, bitsAt c.n 0 + d)

/-- `vg_<curve>_mul` with windows as the proofs run it: `mulBodyW` between
saving the callee-saved registers in `mulWinSaved` and restoring them. -/
def mulFnWP : Prog isa :=
  .seq (.block (c.mulWinSaved.map fun p => .store { base := .rdi, disp := p.2 } p.1)) <|
  .seq c.mulBodyW <|
  .block (c.mulWinSaved.map fun p => .mov p.1 (.mem { base := .rdi, disp := p.2 }))

/-- `vg_<curve>_mul` with windows: `mulFnWP` with its additions calls of
`vg_<curve>_add0` and its doublings calls of `vg_<curve>_dbl0`
(`mulBodyWF`); inlined at every depth, it is `mulFnWP` with its products
inlined. -/
def mulFnW : Prog isa :=
  .seq (.block (c.mulWinSaved.map fun p => .store { base := .rdi, disp := p.2 } p.1)) <|
  .seq c.mulBodyWF <|
  .block (c.mulWinSaved.map fun p => .mov p.1 (.mem { base := .rdi, disp := p.2 }))

/-- Whether code calls no function and has no frame (`Code.noCalls`, which
`Proof/` declares). -/
def callsNothing : Prog isa → Bool
  | .block _ => true
  | .seq a b => callsNothing a && callsNothing b
  | .ite _ t e => callsNothing t && callsNothing e
  | .loop b _ => callsNothing b
  | .call _ _ => false
  | .frame .. => false
  | .icall .. => false

/-- `vg_<curve>_mul`: by windows (`mulFnW`, where its products are calls), or
its ladder body, which writes no vector register, between copying the
callee-saved registers but `rbp` to `xmm0`–`xmm5` and back (`mulFnX`). -/
def mulFn : Prog isa := if c.mulWin && !callsNothing c.mulFnW then c.mulFnW else Cfg.mulFnX c.mulBody

/-- The name of the complete addition's function, `vg_<curve>_add_complete`:
`D = R + T` by `rcb` with `a R mod p` at `AP` and `3 b R mod p` at `PT`
(`rcbSlots` but for `b3`), which the comb, the windows (`Cfg.gMulG`,
`Cfg.mulVA`) and the ladder of `mulAdd` (`ladderBodyA`) call. -/
def addCompleteFn : String :=
  match c.mul with
  | some C => s!"vg_{C.curve}_add_complete"
  | none => "vg_add_complete"

/-- The complete addition's code: `D = R + T`, `3 b R mod p` at `PT`. -/
def addComplete : Prog isa := fprogB c.MP' (rcb { c.rcbSlots with b3 := c.sl PT } (c.pt RX RY RZ) (c.pt TX TY TZ) (c.pt DX DY DZ))

/-- The ladder of `mulAdd`: `mulLadder`, but `3 b R mod p` at `PT` (where
`addComplete` reads it) and so `G`'s `y` at `EM`. -/
def mulLadderA : LadderCfg := { c.ladderCfg with S := { c.rcbSlots with b3 := c.sl PT }, G := c.pt ACC EM ONEP }

/-- An iteration of `mulLadderA`, for the bit `t = rbx - 1`: `T = R` and
`D = R + T` (a call of `addComplete`), then `R = D`, `T = G` and `D = R + T`
(another), and `R = D` if bit `t` is set (else it stays the double). -/
def ladderBodyA : Prog isa :=
  let L := c.mulLadderA
  .seq (.block ([.alu .sub .rbx (.imm 1)] ++ copyPt L.M.n L.T L.R)) <|
  .seq (.call c.addCompleteFn c.addComplete) <|
  .seq (.block (copyPt L.M.n L.R L.D ++ copyPt L.M.n L.T L.G)) <|
  .seq (.call c.addCompleteFn c.addComplete) <|
  .block (bitMask L.bits ++ selPt L.M.n L.R L.R L.D ++ [.alu .test .rbx (.reg .rbx)])

/-- `vg_<curve>_mul`'s body for `mulAdd`: as `mulBody`, but `Q`'s `y` to `EM`,
`3 b R mod p` to `PT`, and the ladder by `ladderBodyA`. -/
def mulBodyA : Prog isa :=
  .seq (bits (c.sl K) (bitsAt c.n 0) (8 * c.n)) <|
  .seq (.block (copy c.n (c.sl ACC) (c.sl RX) ++ copy c.n (c.sl EM) (c.sl RY) ++
    copy c.n (c.sl RX) (c.sl ZERO) ++ copy c.n (c.sl RY) (c.sl ONEP) ++ copy c.n (c.sl RZ) (c.sl ZERO) ++
    setConst c.n (c.sl PT) (c.mont (3 * c.C.b)) ++ [.mov32 .rbx (.imm (BitVec.ofNat 32 (64 * c.n)))]))
    (.loop c.ladderBodyA .ne)

/-- `mulBodyA` between copying the callee-saved registers to `xmm0`–`xmm5`
and back, as `mulFn`. -/
def mulFnA : Prog isa := Cfg.mulFnX c.mulBodyA

/-- `R = [k]Q` for `k` at `K` and `Q` in `R`'s first two slots, as the callers
of `vg_<curve>_mul` run it: a call of it, or, for `mulAdd`, its code
(`mulFnA`) inline. -/
def mulRun (C : Impl.Weierstrass.Mul.Curve) : Prog isa :=
  if c.mulAdd then c.mulFnA else .call s!"vg_{C.curve}_mul" c.mulFn

/-- The signature and the public key call a function that makes the table of
`k`'s bits: `vg_<curve>_mul_base` or `vg_<curve>_mul`. -/
def callsMul : Bool := c.mulBase.isSome || c.mul.isSome

/-- The table of `k`'s bits, but nothing if `skip`. -/
def kBitsIf (skip : Bool) : Prog isa :=
  if skip then .block [] else bits (c.sl K) (bitsAt c.n 0) (8 * c.n)

/-- The table of `k`'s bits, unless `vg_<curve>_mul_base` or `vg_<curve>_mul`
makes it. -/
def kBits : Prog isa := c.kBitsIf c.callsMul

/-- `R = [k]G` for a secret `k`, from the table of its bits made by `kBits`:
a call of `vg_<curve>_mul_base` (or `_adx`) or `vg_<curve>_mul` (with `G`
copied to `R`'s slots), which make the table themselves, else inline
(`gMulK`). -/
def gMulKC : Prog isa :=
  match c.mulBase, c.mul with
  | some C, _ => .call (s!"vg_{C.curve}_mul_base" ++ if c.adx then "_adx" else "") c.mulBaseFn
  | none, some C => .seq (.block (copy c.n (c.sl RX) (c.sl GX) ++ copy c.n (c.sl RY) (c.sl GY)))
      (c.mulRun C)
  | none, none => c.gMulK

/-- `vg_ecdsa_<curve>_sign`, with `[k]G` by `P`. -/
def signBy (P : Prog isa) : Prog isa :=
  .seq (c.setupC (some E)) <|
  .seq c.kBits <|
  .seq P <|
  .seq c.pPow <|
  .seq c.middle <|
  .seq c.nPow c.scalar

/-- `vg_ecdsa_<curve>_sign`. -/
def sign : Prog isa := c.signBy c.gMulKC

end Cfg

end VG.Impl.Ecdsa.X86_64
