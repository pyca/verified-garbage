module

public import VerifiedGarbage.Impl.Ecdsa.X86_64
public import VerifiedGarbage.Impl.Weierstrass.X86_64.TCombGeneral
public import VerifiedGarbage.Impl.Weierstrass.X86_64.TCombHJ

/-!
# ECDSA's signature on x86-64 with a comb for any `a`

`Cfg.sign` with `[k]G` by Hamburg's signed comb whose additions are the
complete ones for any `a` (`TCombCfg.combH`), for a curve whose `a` is not
`-3` (so that `Cfg.comb`, whose additions are for `a = -3`, is none):

* `hcombNc d s`, `hcombN d s`, `hcombC0 d s`, `combCfgG d s`, `hPrep d s
  src` and `gMulGW` (`Impl/Ecdsa/X86_64.lean`, which `vg_<curve>_mul_base`'s
  signed comb shares): the combs of `d.w` teeth and `s` rounds that cover
  the scalar's `nbits`, the `N` bits they read and the offset
  `c₀ = (2^N - 1 - n) / 2`, so that the teeth of `k + c₀` are the signed
  digits of `k` (`Proof/Weierstrass/Hamburg.lean`); the comb's
  configuration, `Cfg.combCfg d` but with `a R mod p` (`AP`, a constant of
  the setup) in its addition's `a`, `b R mod p` in `EM` and the bits of
  `k + c₀` at the table of `k`'s bits; `k + c₀` from slot `src` to `winK`
  and its bits; and the comb after `b R mod p` is put in `EM`, with any
  addition and doubling.
* `gMulG d s`: `b R mod p` to `EM`, as `Cfg.gMul` does before its comb, then
  the comb, with `3 b R mod p` for each addition, calls of
  `vg_<curve>_add_complete` (`Cfg.addCompleteFn`).
* `signG d s`: `Cfg.sign` with `hPrep` of `K` inline and `[k]G` by a call of
  `gMulG d s`, `vg_<curve>_comb_g` (`gMulGC`), which verification calls too
  (`signGW` with any code for `[k]G`).

The comb's tables are the static `d.tsym`, which the configuration declares
as its `gtab` (whose tables `Cfg.combConsts` lists).
-/

@[expose] public section

namespace VG.Impl.Ecdsa.X86_64.Cfg

open VG.X86_64 VG.Impl.Weierstrass.X86_64 VG.Impl.Weierstrass

variable (c : Cfg)

/-- `R = [k]G`, from the bits of `k + c₀` (`hPrep`), by the signed comb of
`combCfgG d s`. -/
def gMulG (d : CombData) (s : Nat) : Prog isa :=
  c.gMulGW d s ((c.combCfgG d s).genAdd (c.mont (3 * c.C.b)) (some c.addCompleteFn))
    ((c.combCfgG d s).genAdd (c.mont (3 * c.C.b)) (some c.addCompleteFn))

/-- `gMulG d s`, its additions inline. -/
def gMulGI (d : CombData) (s : Nat) : Prog isa :=
  c.gMulGW d s ((c.combCfgG d s).genAdd (c.mont (3 * c.C.b)) none) ((c.combCfgG d s).genAdd (c.mont (3 * c.C.b)) none)

/-- The name of the comb's function, `vg_<curve>_comb_g`: `R = [k]G` from
the bits of `k + c₀` (`gMulG`), which the signature and the verification
call. -/
def combGFn : String :=
  match c.mul with
  | some C => s!"vg_{C.curve}_comb_g"
  | none => "vg_comb_g"

/-! ### With XYZZ additions and a narrower top comb

The full combs are `d`'s rows (`d.tbl`, of `d.w` teeth); above them, a top comb of `t`
teeth whose row is the configuration's `gtop` (at its static). The comb adds by the
XYZZ mixed addition and doubles by the formulas for any `a` (`TCombCfg.dblA`), `a` and
`S.b3` (which neither formula reads) the setup's `a R mod p` (`AP`). -/

/-- The bits the comb with a top comb of `t` teeth reads: `w s` for each full comb, `t s`. -/
def hcombNT (d : CombData) (s t : Nat) : Nat := d.w * s * d.tbl.length + t * s

/-- The offset `c₀ = (2^N - 1 - n) / 2` of the scalar it reads. -/
def hcombC0T (d : CombData) (s t : Nat) : Nat := (2 ^ hcombNT d s t - 1 - c.C.n) / 2

/-- The slots of the comb with XYZZ additions: `rcbSlots`, its `b3` (not read) `a R mod p`. -/
def rcbSlotsA : RcbSlots := { c.rcbSlots with b3 := c.sl AP }

/-- Its full combs' configuration: `combCfgG`'s, `d.tbl.length` combs a round, doubling for any `a`. -/
def combCfgGT (d : CombData) (s : Nat) : TCombCfg :=
  { c.combCfgG d s with
    S := c.rcbSlotsA
    J := s * d.tbl.length
    kbytes := d.w * (s * d.tbl.length)
    dblA := true }

/-- `k + c₀` from `src` to `winK`, and its bits (`hPrep`, for `hcombC0T`). -/
def hPrepT (d : CombData) (s t src : Nat) : Prog isa :=
  .seq (.block (WinCfg.addConst c.n src c.winK (c.hcombC0T d s t))) (bits c.winK (bitsAt c.n 0) (8 * (c.n + 1)))

/-- `R = [k]G` by the signed comb with a top comb of `t` teeth, its table at `tsT`. -/
def gMulGT (d : CombData) (s t : Nat) (tsT : String) : Prog isa :=
  (c.combCfgGT d s).combHJT ((c.combCfgGT d s).topCfg s t tsT) s

/-- `gMulGT`, as the call of its function (`combGFn`). -/
def gMulGTC (d : CombData) (s t : Nat) (tsT : String) : Prog isa := .call c.combGFn (c.gMulGT d s t tsT)

/-- `gMulG d s`, as the call of its function (`combGFn`). -/
def gMulGC (d : CombData) (s : Nat) : Prog isa := .call c.combGFn (c.gMulG d s)

/-- `gMulGI d s`, as the call of its function (`combGFn`). -/
def gMulGIC (d : CombData) (s : Nat) : Prog isa := .call c.combGFn (c.gMulGI d s)

/-- `vg_ecdsa_<curve>_sign` with `[k]G` by `gm`, from `k` (in `K`). -/
def signGW (gm : Prog isa) : Prog isa :=
  .seq (c.setupC (some E)) <|
  .seq (c.kBitsIf true) <|
  .seq gm <|
  .seq c.pPow <|
  .seq c.middle <|
  .seq c.nPow c.scalar

/-- `vg_ecdsa_<curve>_sign` with `[k]G` by the bits of `k + c₀` (`hPrep`) and
a call of `gMulG d s` (`gMulGC`). -/
def signG (d : CombData) (s : Nat) : Prog isa := c.signGW (.seq (c.hPrep d s (c.sl K)) (c.gMulGC d s))

end VG.Impl.Ecdsa.X86_64.Cfg
