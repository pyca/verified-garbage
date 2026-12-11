module

public import VerifiedGarbage.Impl.Ecdsa.X86_64
public import VerifiedGarbage.Impl.Weierstrass.X86_64.TCombGeneral

/-!
# ECDSA's signature on x86-64 with a comb for any `a`

`Cfg.sign` with `[k]G` by Hamburg's signed comb whose additions are the
complete ones for any `a` (`TCombCfg.combH`), for a curve whose `a` is not
`-3` (so that `Cfg.comb`, whose additions are for `a = -3`, is none):

* `hcombNc d s`, `hcombN d s`, `hcombC0 d s`: the combs of `d.w` teeth and
  `s` rounds that cover the scalar's `nbits`, the `N` bits they read and the
  offset `c₀ = (2^N - 1 - n) / 2`, so that the teeth of `k + c₀` are the
  signed digits of `k` (`Proof/Weierstrass/Hamburg.lean`).
* `combCfgG d s`: `Cfg.combCfg d`, but with `a R mod p` (`AP`, a constant of
  the setup) in its addition's `a`, `b R mod p` in `EM` and the bits of
  `k + c₀` at the table of `k`'s bits.
* `hPrep d s src`: `k + c₀` from slot `src` to `winK`, and its bits to the
  table of `k`'s bits.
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

/-- The combs of the signed comb of `d`'s `w` teeth and `s` rounds: enough
for the window method's `nbits` (at least those of `n`). -/
def hcombNc (d : CombData) (s : Nat) : Nat := (c.nbits + d.w * s - 1) / (d.w * s)

/-- The bits the signed comb reads, `N = w s nc`. -/
def hcombN (d : CombData) (s : Nat) : Nat := d.w * s * c.hcombNc d s

/-- The offset `c₀ = (2^N - 1 - n) / 2` of the scalar whose bits the signed
comb reads. -/
def hcombC0 (d : CombData) (s : Nat) : Nat := (2 ^ c.hcombN d s - 1 - c.C.n) / 2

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

/-- `k + c₀` from `src` to the window method's `winK` (`n + 1` words), and its
bits to the table of `k`'s bits (`bitsAt n 0`, `64 (n + 1)` bytes, into the
next table's): what the signed comb of `d` reads. -/
def hPrep (d : CombData) (s src : Nat) : Prog isa :=
  .seq (.block (WinCfg.addConst c.n src c.winK (c.hcombC0 d s))) (bits c.winK (bitsAt c.n 0) (8 * (c.n + 1)))

/-- `R = [k]G`, from the bits of `k + c₀` (`hPrep`), by the signed comb of
`combCfgG d s`. -/
def gMulG (d : CombData) (s : Nat) : Prog isa :=
  .seq (.block (setConst c.n (c.sl EM) (c.mont c.C.b)))
    ((c.combCfgG d s).combH s (c.mont (3 * c.C.b)) (some c.addCompleteFn))

/-- `gMulG d s`, its additions inline. -/
def gMulGI (d : CombData) (s : Nat) : Prog isa :=
  .seq (.block (setConst c.n (c.sl EM) (c.mont c.C.b)))
    ((c.combCfgG d s).combH s (c.mont (3 * c.C.b)) none)

/-- The name of the comb's function, `vg_<curve>_comb_g`: `R = [k]G` from
the bits of `k + c₀` (`gMulG`), which the signature and the verification
call. -/
def combGFn : String :=
  match c.mul with
  | some C => s!"vg_{C.curve}_comb_g"
  | none => "vg_comb_g"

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
