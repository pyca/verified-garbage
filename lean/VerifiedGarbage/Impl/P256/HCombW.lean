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
selection of the entry added next (`TCombCfg.maddCallW`). The three doublings and the conversion, a
small part of the work, call the shared product (`ar`).
-/

@[expose] public section

namespace VG.Impl.P256.HCombW
open VG VG.AArch64 VG.Impl.Mont VG.Impl.Ecdsa.AArch64 VG.Impl.Weierstrass VG.Impl.Weierstrass.AArch64

/-- P-256 with the comb's table. -/
def combCfg : Cfg := { p256 with tbl := VG.Impl.P256.hcombS, start := (0, 0) }

/-- The comb's configuration: 4 rounds of 11 combs of 6 teeth. -/
abbrev K : TCombCfg := CombL.cfgL combCfg 6 11 4

/-- The mixed addition's field program. -/
def operations : List FOp := maddZIP K.S K.A K.E K.zzz

def selected (M : Mod) (ops : List FOp) : Prop := M = K.M ∧ ops = operations
instance (M : Mod) (ops : List FOp) : Decidable (selected M ops) := by
  unfold selected; infer_instance

/-- The mixed addition's field program forwarded (`Forward.optimize`), any other by `fprogB`. -/
def program (M : Mod) (ops : List FOp) : Prog isa :=
  if selected M ops then .block (Forward.optimize (fprog M ops)) else fprogB M ops

/-- The mixed addition's forwarded field program. -/
def mixed : List Instr := Forward.optimize (fprog K.M (maddZIP K.S K.A K.E K.zzz))

/-- Every mixed addition: a call of `vg_p256_comb_madd`, the addition woven with a selection. -/
def madd : Prog isa := K.maddCallW "vg_p256_comb_madd" mixed

/-- The doubling's and the conversion's field programs: products by calls of `vg_p256_mul4_mod_p`,
`x30` kept in lane 0 of `v29`. -/
def ar (M : Mod) (ops : List FOp) : Prog isa :=
  fprogL (Weierstrass.AArch64.Mont.regsName 4 p256.C.p) M ops .v29 0

/-- The comb: the body of `vg_p256_comb`, `[k]G` for the scalar at `K`'s slot. -/
def combBody : Prog isa := CombLW.comb combCfg VG.Impl.Ecdsa.AArch64.K 6 11 4 5 madd ar

/-- `[k]G`, by a call of `vg_p256_comb`, which keeps its return address in lane 1 of `v29`. -/
def comb : Prog isa := combCall "vg_p256_comb" (.lane .v29) combBody
def sign : Prog isa := combCfg.signWith comb
def publicKey : Prog isa := Impl.EcKey.AArch64.Cfg.publicKeyWith combCfg comb

end VG.Impl.P256.HCombW
