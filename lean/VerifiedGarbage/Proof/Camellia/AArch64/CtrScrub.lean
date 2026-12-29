module

public import VerifiedGarbage.Proof.Framework.MatchLen
public import VerifiedGarbage.Spec.Camellia.Ctr
public import VerifiedGarbage.Spec.Camellia.CtrFinal
public import VerifiedGarbage.Proof.Framework.AArch64.ScrubAll
public import VerifiedGarbage.Proof.Framework.AArch64.ScrubProved
public import VerifiedGarbage.Proof.Camellia.AArch64.CtrFinal
import VerifiedGarbage.Proof.Framework.AArch64.Recorded
import VerifiedGarbage.Proof.Modes.LocalBlock
import VerifiedGarbage.Proof.Camellia.AArch64.Lit
import VerifiedGarbage.Proof.AesEcb.Wipe
import VerifiedGarbage.Proof.AesCbc.Wipe

/-!
# Camellia-CTR on AArch64, without secret residue

The postconditions of `vg_camellia_ctr` and `vg_camellia_ctr_final` read the
memory on return only within the counter block and the data
(`Scrub.ScrubAllOk`): each returns with every register it may leave
secret cleared, and its whole stack zeroed (`Scrub.verifiedScrubbedAll`), among
which the frame of `vg_camellia_ctr`'s working space, which no longer zeroes
itself.
-/

@[expose] public section

namespace VG.Proof.Camellia.AArch64.CtrScrub

open VG.AArch64 VG.AArch64.Scrub

theorem ctrOk : ScrubAllOk (Spec.Camellia.ctrContract abi 3344) 3344 (Spec.Camellia.ctrSig.retBits abi.ptrBits) :=
  scrubAllOk_regs (sig := Spec.Camellia.ctrSig) (by decide) (W := 3344) (by decide) (Nat.le_refl _)
    fun vs m m₁ m₂ r hlen hb h => by
    match_len vs, hlen with
    | [_, _, _, _, n], _ =>
      simp only [Spec.Camellia.ctrSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      intro key hk
      have h' := h key hk
      dsimp only [ArgWord.ofRaw] at h' ⊢
      have hd := Proof.AesEcb.agree_of hb.2.2
      rw [AesCbc.Wipe.blocksAt_congr fun i hi => hd i (by have := AesEcb.n_le (pb := abi.ptrBits) n; omega_using [hi, this]),
        Proof.AesEcb.bytesAt_congr (Proof.AesEcb.agree_of hb.2.1)]
      exact h'

theorem ctrFinalOk : ScrubAllOk (Spec.Camellia.ctrFinalContract abi 3440) 3440
    (Spec.Camellia.ctrFinalSig.retBits abi.ptrBits) :=
  scrubAllOk_regs (sig := Spec.Camellia.ctrFinalSig) (by decide) (W := 3440) (by decide) (Nat.le_refl _)
    fun vs m m₁ m₂ r hlen hb h => by
    match_len vs, hlen with
    | [_, _, _, _, n], _ =>
      simp only [Spec.Camellia.ctrFinalSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      intro key hk
      have h' := h key hk
      dsimp only [ArgWord.ofRaw, Spec.Ctr.CryptFinal] at h' ⊢
      have hd := Proof.AesEcb.agree_of hb.2.2
      rw [Proof.AesEcb.bytesAt_congr fun i hi => hd i (by have := AesEcb.n_le (pb := abi.ptrBits) n; omega_using [hi, this]),
        Proof.AesEcb.bytesAt_congr (Proof.AesEcb.agree_of hb.2.1)]
      exact h'

end VG.Proof.Camellia.AArch64.CtrScrub

/-! ## The functions

The code that is emitted (`Impl.Camellia.AArch64.Fn`) meets each function's
contract in constant time and returns without secret residue. -/

namespace VG.Proof.Camellia.AArch64.Fn

open VG.AArch64 VG.AArch64.Scrub

/-- `ctr`, before the function is put in its frame. -/
theorem ctr.body : VerifiedScrubbed target Impl.Camellia.AArch64.Fn.ctr.body (Spec.Camellia.ctrContract abi 3344) 0 :=
  verifiedScrubbedAll (api := Spec.Camellia.ctrApi)
    { code := Impl.StackScratch.AArch64.withStackScratch 3344 .x5 Impl.Camellia.AArch64.ctr,
      verified := ctr_framed }
    _ CtrScrub.ctrOk (by dsimp only; lit_decide)

/-- `ctr`, in its frame. -/
theorem ctr : VerifiedScrubbed target Impl.Camellia.AArch64.Fn.ctr (Spec.Camellia.ctrContract abi (3344 + 16 * 1 + 16)) 0 :=
  AArch64.framed_recorded (d := 1) .abi .abi (Proof.Modes.camelliaCtr_local _) ctr.body
    (AArch64.recordable_scrubAll (by lit_decide) (fun h => absurd h (by decide))) (by decide)
    (AArch64.sat_regsOf (List.replicate 8 18) (by decide) (by decide) (by decide +kernel) (.inl rfl))

/-- `ctrFinal`, before the function is put in its frame. -/
theorem ctrFinal.body :
    VerifiedScrubbed target Impl.Camellia.AArch64.Fn.ctrFinal.body (Spec.Camellia.ctrFinalContract abi 3440) 0 :=
  verifiedScrubbedAll (api := Spec.Camellia.ctrFinalApi)
    { code := Impl.StackScratch.AArch64.withStackScratchWiped 80 .x5 10 Impl.Camellia.AArch64.ctrFinal,
      verified := CtrFinal.ctrFinal_framed }
    _ CtrScrub.ctrFinalOk (by dsimp only; lit_decide)

/-- `ctrFinal`, in its frame. -/
theorem ctrFinal :
    VerifiedScrubbed target Impl.Camellia.AArch64.Fn.ctrFinal (Spec.Camellia.ctrFinalContract abi (3440 + 16 * 1 + 16)) 0 :=
  AArch64.framed_recorded (d := 1) .abi .abi (Proof.Modes.camelliaCtrFinal_local _) ctrFinal.body
    (AArch64.recordable_scrubAll (by lit_decide) (fun h => absurd h (by decide))) (by decide)
    (AArch64.sat_regsOf (List.replicate 8 18) (by decide) (by decide) (by decide +kernel) (.inl rfl))

end VG.Proof.Camellia.AArch64.Fn
