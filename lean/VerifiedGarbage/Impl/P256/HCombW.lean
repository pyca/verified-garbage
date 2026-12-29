module

public import VerifiedGarbage.Impl.P256.HCombSTable
public import VerifiedGarbage.Impl.Ecdsa.P256.AArch64
public import VerifiedGarbage.Impl.Ecdsa.AArch64.CombLW
public import VerifiedGarbage.Impl.Ecdsa.AArch64.CombCall
public import VerifiedGarbage.Impl.EcKey.AArch64
public import VerifiedGarbage.Impl.Weierstrass.AArch64.Forward
public import VerifiedGarbage.Impl.P256.VerifyArithmetic

/-! # P-256's fixed-base comb on AArch64: the XYZZ comb with woven additions

Signing and public keys share `vg_p256_comb`: Hamburg's signed comb in 4 rounds of 11 combs of 6
teeth (`CombLW.comb`), over the one table `Impl.P256.hcombS`, every mixed addition a call of `vg_p256_comb_madd`, the forwarded addition woven with the
selection of the entry added next (`TCombCfg.maddCallW`). The doubling and the conversion are
forwarded field programs too (`program`).
-/

@[expose] public section

namespace VG.Impl.P256.HCombW
open VG VG.AArch64 VG.Impl.Mont VG.Impl.Ecdsa.AArch64 VG.Impl.Weierstrass VG.Impl.Weierstrass.AArch64

/-- P-256 with the comb's table. -/
def combCfg : Cfg := { p256 with tbl := VG.Impl.P256.hcombS, start := (0, 0) }

/-- The comb's configuration: 4 rounds of 11 combs of 6 teeth. -/
abbrev K : TCombCfg := CombL.cfgL combCfg 6 11 4

/-- The comb's field programs: the mixed addition, the doubling and the conversion. -/
inductive Kind where
  | madd | dbl | ztoh
  deriving DecidableEq

def operations : Kind → List FOp
  | .madd => maddZIP K.S K.A K.E K.zzz
  | .dbl => dblZAIP K.S K.A K.zzz
  | .ztoh => ztohIP K.A K.zzz

def kinds : List Kind := [.madd, .dbl, .ztoh]
def selected (M : Mod) (ops : List FOp) : Prop := M = K.M ∧ ops ∈ kinds.map operations
instance (M : Mod) (ops : List FOp) : Decidable (selected M ops) := by
  unfold selected; infer_instance

/-- The comb's field programs forwarded (`Forward.optimize`), any other by `fprogB`. -/
def program (M : Mod) (ops : List FOp) : Prog isa :=
  if selected M ops then .block (Forward.optimize (fprog M ops)) else fprogB M ops

/-- The mixed addition's forwarded field program. -/
def mixed : List Instr := Forward.optimize (fprog K.M (maddZIP K.S K.A K.E K.zzz))

/-- Every mixed addition: a call of `vg_p256_comb_madd`, the addition woven with a selection. -/
def madd : Prog isa := K.maddCallW "vg_p256_comb_madd" mixed

/-- The comb: the body of `vg_p256_comb`, `[k]G` for the scalar at `K`'s slot. -/
def combBody : Prog isa := CombLW.comb combCfg VG.Impl.Ecdsa.AArch64.K 6 11 4 5 madd program

/-- `[k]G`, by a call of `vg_p256_comb`, which keeps its return address in lane 1 of `v29`. -/
def comb : Prog isa := combCall "vg_p256_comb" (.lane .v29) combBody
def sign : Prog isa := combCfg.signWith comb
def publicKey : Prog isa := Impl.EcKey.AArch64.Cfg.publicKeyWith combCfg comb

end VG.Impl.P256.HCombW
