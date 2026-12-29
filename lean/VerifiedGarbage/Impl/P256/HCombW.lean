module

public import VerifiedGarbage.Impl.P256.HCombSTable
public import VerifiedGarbage.Impl.Ecdsa.P256.AArch64
public import VerifiedGarbage.Impl.Ecdsa.AArch64.CombL
public import VerifiedGarbage.Impl.Weierstrass.AArch64.Forward
public import VerifiedGarbage.Impl.P256.VerifyArithmetic
public import VerifiedGarbage.Impl.Ecdsa.AArch64.CombCall
public import VerifiedGarbage.Impl.EcKey.AArch64

/-! # P-256's fixed-base comb on AArch64

Signing and public keys share `vg_p256_comb`: Hamburg's signed comb (`CombL.comb`) in 11 rounds of
4 combs of 6 teeth 11 bits apart, over the table `Impl.P256.hcombS`.
-/

@[expose] public section

namespace VG.Impl.P256.HCombW
open VG VG.AArch64 VG.Impl.Mont VG.Impl.Ecdsa.AArch64 VG.Impl.Weierstrass VG.Impl.Weierstrass.AArch64

/-- P-256 with the comb's table. -/
def combCfg : Cfg := { p256 with tbl := VG.Impl.P256.hcombS, start := (0, 0) }

/-- The comb's configuration. -/
abbrev K : TCombCfg := CombL.cfgL combCfg 6 4 11

/-- The comb's field programs that are inline: the mixed addition and the doubling. -/
inductive Kind where
  | madd | dbl
  deriving DecidableEq

def operations : Kind → List FOp
  | .madd => maddZIP K.S K.A K.E K.zzz
  | .dbl => dblZAIP K.S K.A K.zzz

def kinds : List Kind := [.madd, .dbl]
def selected (M : Mod) (ops : List FOp) : Prop := M = K.M ∧ ops ∈ kinds.map operations
instance (M : Mod) (ops : List FOp) : Decidable (selected M ops) := by
  unfold selected; infer_instance

/-- The comb's field programs: the mixed addition and the doubling forwarded (`Forward.optimize`),
the products of any other by calls of `vg_p256_mul4_mod_p`, `x30` kept in lane 0 of `v29`. -/
def arP256 (M : Mod) (ops : List FOp) : Prog isa :=
  if selected M ops then .block (Forward.optimize (fprog M ops)) else
  fprogL (VG.Impl.Weierstrass.AArch64.Mont.regsName combCfg.n combCfg.C.p) M ops .v29 0

/-- The comb: the body of `vg_p256_comb`, `[k]G` for the scalar at `K`'s slot. -/
def combBody : Prog isa := CombL.comb combCfg arP256 Impl.Ecdsa.AArch64.K 6 4 11 2

/-- `[k]G`, by a call of `vg_p256_comb`, which keeps its return address in lane 1 of `v29`. -/
def comb : Prog isa := combCall "vg_p256_comb" (.lane .v29) combBody
def sign : Prog isa := combCfg.signWith comb
def publicKey : Prog isa := Impl.EcKey.AArch64.Cfg.publicKeyWith combCfg comb

end VG.Impl.P256.HCombW
