module

public import VerifiedGarbage.Impl.Ecdsa.AArch64
public import VerifiedGarbage.Impl.Ecdsa.AArch64.CombCall
public import VerifiedGarbage.Impl.P224.HComb5Table
public import VerifiedGarbage.Impl.Ecdsa.AArch64.CombW
public import VerifiedGarbage.Impl.Ecdsa.AArch64.CombFix
public import VerifiedGarbage.Impl.Weierstrass.AArch64.Forward
public import VerifiedGarbage.Impl.Ecdsa.Verify.AArch64.Sum

/-! # ECDSA over P-224 on AArch64: four-word field elements and scalars -/

@[expose] public section

namespace VG.Impl.Ecdsa.AArch64

open VG.AArch64 VG.Impl.Weierstrass VG.Impl.Weierstrass.AArch64

/-- P-224 as the code has it, its table that of Hamburg's signed comb of 5 teeth
(`Impl.P224.hcomb5`). -/
def p224 : Cfg := ⟨4, Spec.P224.curve, Impl.P224.hcomb5, (0, 0), "VG_P224_HCOMB", true,
  some Impl.Weierstrass.Inverse.p224, some Impl.Weierstrass.PointOps.p224, none, .whole⟩

/-- The complete additions' function, `vg_p224_proj_add` (`Cfg.padd`). -/
def paddP224 : Weierstrass.AArch64.AddFn :=
  { name := "vg_p224_proj_add", bAt := p224.sl EM, mul := Weierstrass.AArch64.Mont.regsName p224.n p224.C.p }

/-- The comb's 22 full combs of 5 teeth 2 bits apart and its top comb of 2 (`CombW.cfg`). -/
def cfg5P224 : TCombCfg := CombW.cfg p224 5 22

/-- Whether a field program is the comb's mixed addition (by its code: field operations have no equality). -/
def maddSelP224 (M : VG.Impl.Mont.Mod) (ops : List FOp) : Prop :=
  M.n = 4 ∧ fprog M ops = fprog cfg5P224.M (maddZIP cfg5P224.S cfg5P224.A cfg5P224.E cfg5P224.zzz)

instance (M : VG.Impl.Mont.Mod) (ops : List FOp) : Decidable (maddSelP224 M ops) := by
  unfold maddSelP224; infer_instance

/-- The comb's mixed addition forwarded (`Forward.optimize`), any other field program by `fprogB`. -/
def programP224 (M : VG.Impl.Mont.Mod) (ops : List FOp) : Prog isa :=
  if maddSelP224 M ops then .block (Forward.optimize (fprog M ops)) else fprogB M ops

/-- The mixed addition's forwarded field program. -/
def mixedP224 : List Instr :=
  Forward.optimize (fprog cfg5P224.M (maddZIP cfg5P224.S cfg5P224.A cfg5P224.E cfg5P224.zzz))

/-- The woven mixed addition, a call of `vg_p224_comb_madd`: the forwarded `maddZIP`, woven with
the selection pass of a full comb's 16 entries, `x30` kept in lane 0 of `v29`. -/
def maddP224 : Prog isa := cfg5P224.maddCallW "vg_p224_comb_madd" mixedP224

/-- The doubling's and the conversion's field programs: products by calls of
`vg_p224_mul4_mod_p`, `x30` kept in lane 0 of `v29`. -/
def arP224 (M : VG.Impl.Mont.Mod) (ops : List FOp) : Prog isa := fprogL paddP224.mul M ops .v29 0

/-- The comb: the body of `vg_p224_comb`, which signatures, public keys and verifications call,
for `k` at `XM`: Hamburg's signed comb in two rounds of 22 combs of 5 teeth and a top comb of 2,
each mixed addition woven with the next entry's selection (`CombW.comb`), then `[211]G` or
`[n - 211]G` where the comb's last addition cannot give it (`Cfg.fix`). -/
def combP224 : Prog isa :=
  .seq (CombW.comb p224 XM 5 22 2 maddP224 arP224) <|
  .block (p224.fix XM 211 Impl.P224.hcomb5G211.1 Impl.P224.hcomb5G211.2)

/-- `[u]G` for the verification, `u` in `XM` (`Verify.AArch64.U`): a call of `vg_p224_comb`, `x30`
kept in lane 1 of `v29`, whose lane 0 its calls write. -/
def gMulVP224 : Prog isa := combCall "vg_p224_comb" (.lane .v29) combP224

/-- `[k]G`: `k` copied to `XM`, then a call of `vg_p224_comb`. -/
def gMulP224 : Prog isa := .seq (.block (copy p224.n (p224.sl XM) (p224.sl K))) gMulVP224

/-- `vg_ecdsa_p224_sign`. -/
def signP224 : Prog isa := p224.signWith gMulP224

/-- `vg_p224_proj_add`, which P-224's code calls for its complete additions. -/
def projAddP224 : Prog isa := p224.projAddFn

/-- The shared variable-base window body used by ECDH and signature verification. -/
def windowP224 : Prog isa := VG.Impl.Weierstrass.AArch64.WinCfg.window (p224.winCfg RM SS) p224.padd

/-- Call the window body, saving the outer return address above its vector temporaries. -/
def windowCallP224 : Prog isa :=
  .seq (.block [.vop (.ins .d2 .v29 1 .x30)])
    (.seq (.call "vg_p224_window" windowP224) (.block [.umov .x .x30 .v29 1]))

end VG.Impl.Ecdsa.AArch64
