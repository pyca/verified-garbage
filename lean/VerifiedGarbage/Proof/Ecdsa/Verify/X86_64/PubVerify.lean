module

public import VerifiedGarbage.Proof.Ecdsa.X86_64.Layout

/-! A curve's facts hold with any `pubVerify`, which only verification reads
(its final check), so a verification config `{ c with pubVerify := true }`
has those of the signing config `c`. -/

@[expose] public section

namespace VG.Proof.Ecdsa.Verify.X86_64
open VG.Impl.Ecdsa.X86_64 VG.Proof.Ecdsa.X86_64
open VG.Proof.Weierstrass.X86_64 (InvSoundI)

/-- `pubVerify` is none of `CfgOk`'s business. -/
theorem cfgOk_pubVerify {c : Cfg} (h : CfgOk c) (b : Bool) : CfgOk { c with pubVerify := b } :=
  { h with comb := fun d hd => ⟨(h.comb d hd).w,(h.comb d hd).cover,(h.comb d hd).bits,
    (h.comb d hd).n_le,(h.comb d hd).w9⟩ }

/-- A curve's facts hold without its comb, with a table for verification's
generator digits (`Cfg.gtab`) in its place, and with or without
`verifyShared` and `hot`: no fact reads these. -/
theorem cfgOk_gtab {c : Cfg} (h : CfgOk c) (g : Option CombData) (b : Bool := c.verifyShared)
    (hot : Bool := c.hot) : CfgOk { c with hot := hot, comb := none, gtab := g, verifyShared := b } :=
  { h with comb := fun _ hd => (by cases hd), comb_am3 := fun _ hd => (by cases hd) }

/-- `cfgOk_pubVerify` and `cfgOk_gtab` for a curve without a comb, of the
facts that do not need `a = -3` (`BaseCfgOk`), with any function of the
verification's products that run once (`verifyColdFn`): no fact reads it. -/
theorem baseCfgOk_pubVerify_gtab {c : Cfg} (h : BaseCfgOk c) (hc : c.comb = none) (b : Bool)
    (g : Option CombData) (f : Option String) :
    BaseCfgOk { c with pubVerify := b, gtab := g, verifyColdFn := f } :=
  { h with comb := fun d hd => absurd (hc.symm.trans hd) (by simp) }

/-- A curve's facts hold with the IFMA inversion, given its shape and soundness: no other fact reads `invIfma`. -/
theorem cfgOk_invIfma {c : Cfg} (h : CfgOk c)
    (hi : (c.n = 6 ∨ c.n = 9 ∧ c.C.p < 2 ^ 521 ∧ c.C.n < 2 ^ 521) ∧
      InvSoundI c.C.p ∧ InvSoundI c.C.n) : CfgOk { c with invIfma := true } :=
  { h with comb := fun d hd => ⟨(h.comb d hd).w, (h.comb d hd).cover, (h.comb d hd).bits, (h.comb d hd).n_le,
      (h.comb d hd).w9⟩, invI := fun _ => hi }

/-- The window's configuration does not read `invIfma`. -/
theorem winCfg_invIfma (c : Cfg) (b : Bool) (px py bm : Nat) :
    ({ c with invIfma := b } : Cfg).winCfg px py bm = c.winCfg px py bm := rfl

end VG.Proof.Ecdsa.Verify.X86_64
