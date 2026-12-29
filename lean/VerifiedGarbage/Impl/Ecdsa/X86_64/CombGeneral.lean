module

public import VerifiedGarbage.Impl.Ecdsa.X86_64
public import VerifiedGarbage.Impl.Weierstrass.X86_64.TCombGeneral
public import VerifiedGarbage.Impl.Weierstrass.X86_64.TCombHJ
public import VerifiedGarbage.Impl.Weierstrass.X86_64.TCombHJL

/-!
# ECDSA's signature on x86-64 with a comb for any `a`

`Cfg.sign` with `[k]G` by Hamburg's signed comb for a curve whose `a` is not `-3`
(so that `Cfg.comb`, whose additions are for `a = -3`, is none): `d`'s full combs and a
narrower top comb (`gtop`), with XYZZ mixed additions and the doubling for any `a`
(`gMulGT`), from the bits of `k + c₀` (`hPrepT`), as a call of `vg_<curve>_comb_g`
(`gMulGTC`, its rounds one loop: `gMulGTL`), which the public key and verification call too (`signGW` with any code
for `[k]G`). `gMulGT`, `combCfgGT`, `hcombNT` and `hcombC0T` (`Impl/Ecdsa/X86_64.lean`) are
shared with `vg_<curve>_mul_base`'s signed comb with a top comb (`Cfg.mulBaseT`).

The comb's tables are the statics `d.tsym` and the top comb's, which the configuration
declares as its `gtab` and `gtop` (whose tables `Cfg.combConsts` lists).
-/

@[expose] public section

namespace VG.Impl.Ecdsa.X86_64.Cfg

open VG.X86_64 VG.Impl.Weierstrass.X86_64 VG.Impl.Weierstrass

variable (c : Cfg)

/-- The name of the comb's function, `vg_<curve>_comb_g`: `R = [k]G` from
the bits of `k + c₀` (`gMulGT`), which the signature, the public key and the
verification call. -/
def combGFn : String :=
  match c.mul with
  | some C => s!"vg_{C.curve}_comb_g"
  | none => "vg_comb_g"

/-- The offset `c₀` moved by `r n`, which gives the same `[k]G`: the last addition of some combs
meets the same point twice for a scalar with `r = 0`, and for none with another. -/
def hcombC0R (d : CombData) (s t r : Nat) : Nat := c.hcombC0T d s t + r * c.C.n

/-- `k + c₀` from `src` to `winK`, and its bits (`hPrep`, for `hcombC0R`). -/
def hPrepT (d : CombData) (s t src : Nat) (r : Nat := 0) : Prog isa :=
  .seq (.block (WinCfg.addConst c.n src c.winK (c.hcombC0R d s t r))) (bits c.winK (bitsAt c.n 0) (8 * (c.n + 1)))

/-- `gMulGT` with its rounds one loop (`TCombCfg.combHJTL`), so that the code of a comb's entry and
addition, and of the top comb's, is emitted once. -/
def gMulGTL (d : CombData) (s t : Nat) (tsT : String) (ap : Nat := AP) (fn : Option String := none) :
    Prog isa :=
  (c.combCfgGT d s ap fn).combHJTL ((c.combCfgGT d s ap fn).topCfg s t tsT) s

/-- `gMulGTL`, as the call of its function (`combGFn`). -/
def gMulGTC (d : CombData) (s t : Nat) (tsT : String) : Prog isa := .call c.combGFn (c.gMulGTL d s t tsT)


/-- `vg_ecdsa_<curve>_sign` with `[k]G` by `gm`, from `k` (in `K`). -/
def signGW (gm : Prog isa) : Prog isa :=
  .seq (c.setupC (some E)) <|
  .seq (c.kBitsIf true) <|
  .seq gm <|
  .seq c.pPow <|
  .seq c.middle <|
  .seq c.nPow c.scalar

end VG.Impl.Ecdsa.X86_64.Cfg
