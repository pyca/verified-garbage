module

public import VerifiedGarbage.Proof.Framework.X86_64.FramedScrub
import VerifiedGarbage.Proof.Framework.X86_64.SatOf
public import VerifiedGarbage.Proof.Framework.X86_64.ScrubSel
public import VerifiedGarbage.Impl.CmacTripleDes.X86_64.Fn
import VerifiedGarbage.Proof.Framework.Lit
public import VerifiedGarbage.Proof.Framework.X86_64.ScrubProved
public import VerifiedGarbage.Spec.Cmac.TripleDesContract
public import VerifiedGarbage.Proof.Framework.X86_64.Scrub
public import VerifiedGarbage.Proof.Framework.X86_64.ResidueScrub
public import VerifiedGarbage.Proof.Framework.Registration
public import VerifiedGarbage.Proof.CmacTripleDes.Stream.X86_64.Frame
import VerifiedGarbage.Proof.CmacTripleDes.Stream
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.CmacTripleDes.X86_64.Lit
import VerifiedGarbage.Proof.CmacTripleDes.X86_64.RoundLit
import VerifiedGarbage.Proof.TripleDes.X86_64.FunctionsLit
meta import VerifiedGarbage.Spec.Cmac.TripleDesContract
meta import VerifiedGarbage.Proof.Framework.X86_64.Scrub
meta import VerifiedGarbage.Proof.Framework.X86_64.ResidueScrub
meta import VerifiedGarbage.Proof.Framework.Registration
meta import VerifiedGarbage.Proof.CmacTripleDes.Stream.X86_64.Frame
meta import VerifiedGarbage.Proof.CmacTripleDes.Stream
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.CmacTripleDes.X86_64.Lit
meta import VerifiedGarbage.Proof.CmacTripleDes.X86_64.RoundLit
meta import VerifiedGarbage.Proof.TripleDes.X86_64.FunctionsLit

/-!
# Streaming TDEA-CMAC on x86-64, without secret residue

`vg_cmac_triple_des_stream_init`, `_absorb` and `_finish`, each followed by
`Impl.Scrub.X86_64.scrubSel` (`X86_64.Scrub.verifiedScrubbedSel`), which clears every
caller-saved register and the granules of its stack that the residue analysis
(`X86_64.RTaint`) finds may hold secrets. Their postconditions read the
memory on return only within the buffers (`X86_64.Scrub.PostOut`): the state
(`Stream.X86_64.repr_congr`) and the MAC.
-/

@[expose] public section

namespace VG.Proof.CmacTripleDes.X86_64.Scrub

open VG.X86_64 VG.X86_64.Scrub

/-! ## Postconditions -/

theorem initOut : PostOut (Spec.Cmac.tdesStreamInitContract X86_64.abi 136) (Spec.Cmac.tdesStreamInitSig.retBits 64) :=
  postOut_of_local (leak := none) ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    obtain ⟨st, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one (n := 2) hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨k, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨kl, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    obtain rfl := List.eq_nil_of_length_eq_zero (Nat.succ.inj hlen)
    simp only [Spec.Cmac.tdesStreamInitSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq] at hb
    show Spec.Cmac.tdesRepr m₂ st _ _
    exact Stream.X86_64.repr_congr (Stream.X86_64.agree_of hb.1 (by decide)) h

theorem absorbOut : PostOut (Spec.Cmac.tdesAbsorbContract X86_64.abi 176) (Spec.Cmac.tdesAbsorbSig.retBits 64) :=
  postOut_of_local (leak := none) ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    obtain ⟨st, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one (n := 3) hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨c, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨d, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨ln, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    obtain rfl := List.eq_nil_of_length_eq_zero (Nat.succ.inj hlen)
    simp only [Spec.Cmac.tdesAbsorbSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq] at hb
    show ∀ key msg, Spec.Cmac.tdesRepr m st key msg → _ → _ → Spec.Cmac.tdesRepr m₂ st key _
    intro key msg hr hc hl
    exact Stream.X86_64.repr_congr (Stream.X86_64.agree_of hb.1 (by decide)) (h key msg hr hc hl)

theorem finishOut : PostOut (Spec.Cmac.tdesFinishContract X86_64.abi 136) (Spec.Cmac.tdesFinishSig.retBits 64) :=
  postOut_of_local (leak := none) ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    obtain ⟨st, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one (n := 2) hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨c, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨o, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    obtain rfl := List.eq_nil_of_length_eq_zero (Nat.succ.inj hlen)
    simp only [Spec.Cmac.tdesFinishSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq] at hb
    show ∀ key msg, Spec.Cmac.tdesRepr m st key msg → _ → _ → Spec.Aes.bytesAt m₂ o 8 = _
    intro key msg hr hc hl
    rw [Stream.bytesAt_congr (Stream.X86_64.agree_of hb.2 (by decide))]
    exact h key msg hr hc hl

/-! ## The registrations -/

/-- `vg_cmac_triple_des_stream_init`'s code. -/
abbrev initCode : Prog isa :=
  Impl.StackScratch.X86_64.withStackScratch 128 .rcx Impl.CmacTripleDes.Stream.X86_64.streamInit

/-- `vg_cmac_triple_des_absorb`'s code. -/
abbrev absorbCode : Prog isa :=
  Impl.StackScratch.X86_64.withStackScratch 168 .r8 Impl.CmacTripleDes.Stream.X86_64.absorb

/-- `vg_cmac_triple_des_finish`'s code. -/
abbrev finishCode : Prog isa :=
  Impl.StackScratch.X86_64.withStackScratch 128 .rcx Impl.CmacTripleDes.Stream.X86_64.finish

/-! ## The functions as emitted -/

theorem init_codeSp : (Impl.StackScratch.X86_64.withStackScratch 128 .rcx Impl.CmacTripleDes.Stream.X86_64.streamInit).all (fun i => !VG.X86_64.isa.writesSp i) = true := by
  sp_safe

/-- `Spec.Cmac.tdesStreamInitApi`'s function as emitted (`Impl.CmacTripleDes.X86_64.Fn.init`) meets its contract in
constant time and returns without secret residue. -/
theorem init_scrubbed.body :
    VerifiedScrubbed target Impl.CmacTripleDes.X86_64.Fn.init.body (Spec.Cmac.tdesStreamInitApi.contract X86_64.abi 136) 0 :=
  verifiedScrubbedSel (api := Spec.Cmac.tdesStreamInitApi)
    { code := initCode
      stack := 136
      verified := Proof.CmacTripleDes.Stream.X86_64.init_framed
      spSafe := init_codeSp }
    .sse [(0, 8), (128, 1)] initOut (RScrub.pubOk_nil _) (by taint_decide)

/-- `init_scrubbed.body` in a frame with a record. -/
theorem init_scrubbed :
    VerifiedScrubbed target Impl.CmacTripleDes.X86_64.Fn.init (Spec.Cmac.tdesStreamInitApi.contract X86_64.abi 152) 0 :=
  VG.X86_64.Scrub.framed_scrubKs (c := initCode) (n := 136) init_scrubbed.body initOut
    init_codeSp (by lit_decide) (Nat.le_refl _) (by lit_decide)
    (hsat := VG.X86_64.sat_regsOf [0, 0, 16] (by decide) (by decide) (by decide +kernel) (by exact Or.inl rfl))

theorem init_spSafe : Impl.CmacTripleDes.X86_64.Fn.init.all (fun i => !VG.X86_64.isa.writesSp i) = true :=
  VG.X86_64.Scrub.framed_spSafe (scrubKs_spSafe init_codeSp)

theorem absorb_codeSp : (Impl.StackScratch.X86_64.withStackScratch 168 .r8 Impl.CmacTripleDes.Stream.X86_64.absorb).all (fun i => !VG.X86_64.isa.writesSp i) = true := by
  sp_safe

/-- `Spec.Cmac.tdesAbsorbApi`'s function as emitted (`Impl.CmacTripleDes.X86_64.Fn.absorb`) meets its contract in
constant time and returns without secret residue. -/
theorem absorb_scrubbed.body :
    VerifiedScrubbed target Impl.CmacTripleDes.X86_64.Fn.absorb.body (Spec.Cmac.tdesAbsorbApi.contract X86_64.abi 176) 0 :=
  verifiedScrubbedSel (api := Spec.Cmac.tdesAbsorbApi)
    { code := absorbCode
      stack := 176
      verified := Proof.CmacTripleDes.Stream.X86_64.absorb_framed
      spSafe := absorb_codeSp }
    .sse [(8, 10), (168, 1)] absorbOut (RScrub.pubOk_nil _) (by taint_decide)

/-- `absorb_scrubbed.body` in a frame with a record. -/
theorem absorb_scrubbed :
    VerifiedScrubbed target Impl.CmacTripleDes.X86_64.Fn.absorb (Spec.Cmac.tdesAbsorbApi.contract X86_64.abi 192) 0 :=
  VG.X86_64.Scrub.framed_scrubKs (c := absorbCode) (n := 176) absorb_scrubbed.body absorbOut
    absorb_codeSp (by lit_decide) (Nat.le_refl _) (by lit_decide)
    (hsat := VG.X86_64.sat_regs (by decide) (by decide) (by decide +kernel) (by first | trivial | (rw [Curry.apply_const]; trivial)))

theorem absorb_spSafe : Impl.CmacTripleDes.X86_64.Fn.absorb.all (fun i => !VG.X86_64.isa.writesSp i) = true :=
  VG.X86_64.Scrub.framed_spSafe (scrubKs_spSafe absorb_codeSp)

theorem finish_codeSp : (Impl.StackScratch.X86_64.withStackScratch 128 .rcx Impl.CmacTripleDes.Stream.X86_64.finish).all (fun i => !VG.X86_64.isa.writesSp i) = true := by
  sp_safe

/-- `Spec.Cmac.tdesFinishApi`'s function as emitted (`Impl.CmacTripleDes.X86_64.Fn.finish`) meets its contract in
constant time and returns without secret residue. -/
theorem finish_scrubbed.body :
    VerifiedScrubbed target Impl.CmacTripleDes.X86_64.Fn.finish.body (Spec.Cmac.tdesFinishApi.contract X86_64.abi 136) 0 :=
  verifiedScrubbedSel (api := Spec.Cmac.tdesFinishApi)
    { code := finishCode
      stack := 136
      verified := Proof.CmacTripleDes.Stream.X86_64.finish_framed
      spSafe := finish_codeSp }
    .sse [(0, 8), (128, 1)] finishOut (RScrub.pubOk_nil _) (by taint_decide)

/-- `finish_scrubbed.body` in a frame with a record. -/
theorem finish_scrubbed :
    VerifiedScrubbed target Impl.CmacTripleDes.X86_64.Fn.finish (Spec.Cmac.tdesFinishApi.contract X86_64.abi 152) 0 :=
  VG.X86_64.Scrub.framed_scrubKs (c := finishCode) (n := 136) finish_scrubbed.body finishOut
    finish_codeSp (by lit_decide) (Nat.le_refl _) (by lit_decide)
    (hsat := VG.X86_64.sat_regs (by decide) (by decide) (by decide +kernel) (by first | trivial | (rw [Curry.apply_const]; trivial)))

theorem finish_spSafe : Impl.CmacTripleDes.X86_64.Fn.finish.all (fun i => !VG.X86_64.isa.writesSp i) = true :=
  VG.X86_64.Scrub.framed_spSafe (scrubKs_spSafe finish_codeSp)
end VG.Proof.CmacTripleDes.X86_64.Scrub
