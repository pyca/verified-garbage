module

-- separate module: SHA2's deterministic signing, which only its registration file uses

public import VerifiedGarbage.Proof.SlhDsa.X86_64.SignDet
public import VerifiedGarbage.Proof.SlhDsa.X86_64.ScrubSignSha2
import VerifiedGarbage.Proof.SlhDsa.X86_64.ScrubSha2Lit
import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.SlhDsa.X86_64.SignDet
meta import VerifiedGarbage.Proof.SlhDsa.X86_64.ScrubSignSha2
meta import VerifiedGarbage.Proof.SlhDsa.X86_64.ScrubSha2Lit
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.X86_64.Lit
meta import VerifiedGarbage.Proof.Framework.X86_64.ScrubCall

/-!
# SLH-DSA-SHA2-128s on x86-64: deterministic signing

`vg_slhdsa_sha2_128s_sign_deterministic` calls SHA2 signing, as emitted,
as SHAKE's calls SHAKE's (`SignDet.lean`, whose proof is over any signing
code that meets `signContract`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86_64.SignDet

open VG VG.X86_64 VG.X86_64.Scrub
open VG.Spec.SlhDsa
open VG.Impl.SlhDsa.X86_64.Fn (signDetBody)
open VG.Impl.Scrub.X86_64 (VecLevel)

/-- SHA2 signing as emitted is what the cleanup of a function that calls it needs. -/
theorem sign2_side (V : Sha2Impl) :
    calleeSide (Impl.SlhDsa.X86_64.Fn.signSha2 V.T.level sha2_128s (V.fns sha2_128s "128s")) V.T.level.level 152 =
      true := by
  have := V.T.side
  have := VG.Proof.SlhDsa.X86_64.calleeSide_mono (n := 16) V.side
  have := SignTop.upd_side V.C.hso (nm := V.C.callee.name) V.side
  have := SignTop.fin_side V.C.hso (nm := V.C.callee.name) V.side
  have := SignTop.init_side V.T.level.level
  have hf : Fill V.T.level.level (fun _ => 16) SignTop.stubS2_128s
      (Impl.SlhDsa.X86_64.Sha2.sign sha2_128s (V.fns sha2_128s "128s")) := by fill_calls
  have hc := calleeSide_of_fill hf (by cases V.T.level <;> decide)
    (show stubCallee SignTop.stubS2_128s VecLevel.sse.level (fun _ => 16) 120 = true by lit_decide)
  exact calleeSide_saveArgs (calleeSide_kSeq (calleeSide_seq' hc (tail_side V.T.level)) _)

theorem detBody2_spSafe (V : Sha2Impl) (name : String) :
    (signDetBody sha2_128s name (Impl.SlhDsa.X86_64.Fn.signSha2 V.T.level sha2_128s (V.fns sha2_128s "128s"))).all
      (fun i => !isa.writesSp i) = true := by
  have hb := SignTop.sign2_spSafeFn V
  unfold signDetBody
  simp only [Code.all, hb]
  rfl

theorem signDetSha2_128s_scrubbed (V : Sha2Impl) :
    VerifiedScrubbed target
      (Impl.SlhDsa.X86_64.Fn.signDeterministicSha2 V.T.level sha2_128s (V.fns sha2_128s "128s") "128s" V.T.sfx)
      (signDeterministicSha2_128sApi.contract X86_64.abi 208) 32 :=
  have hc := sign2_side V
  verifiedScrubbedAllFillA (api := signDeterministicSha2_128sApi)
    { suffix := V.T.sfx
      code := signDetBody sha2_128s s!"vg_slhdsa_sha2_128s_sign{V.T.sfx}"
        (Impl.SlhDsa.X86_64.Fn.signSha2 V.T.level sha2_128s (V.fns sha2_128s "128s"))
      verified := signDet_verified (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))
        (SignTop.sign2_scrubbed V).verified (SpSafe.of_all (SignTop.sign2_spSafeFn V)) (depth_of_side hc)
      spSafe := detBody2_spSafe V _ }
    V.T.level (fun n => signDetOut sha2_128s n) (.frame _ _ (.seq (.block _) (.hole "f" _ hc)))
    (by cases V.T.level <;> decide) (Nat.le_refl _)
    (by exact signDet_saveFacts (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))) _ _)
    (ha := show stubSide (stubDet sha2_128s) VecLevel.sse.level (fun _ => 152) 176 [] = true by lit_decide)

theorem signDetSha2_128s_spSafe (V : Sha2Impl) :
    (Impl.SlhDsa.X86_64.Fn.signDeterministicSha2 V.T.level sha2_128s (V.fns sha2_128s "128s") "128s" V.T.sfx).all
      (fun i => !isa.writesSp i) = true :=
  withSaveArgs_spSafe (scrubKs_spSafe (detBody2_spSafe V _))

end VG.Proof.SlhDsa.X86_64.SignDet
