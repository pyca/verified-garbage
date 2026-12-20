module

public import VerifiedGarbage.Proof.SlhDsa.X86_64.Shared
public import VerifiedGarbage.Proof.SlhDsa.X86_64.ScrubVerify
import VerifiedGarbage.Proof.SlhDsa.X86_64.ScrubVerifyLit
import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.SlhDsa.X86_64.ScrubVerifyLit
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.X86_64.Lit
meta import VerifiedGarbage.Proof.Framework.X86_64.ScrubCall

/-! # SLH-DSA (SHAKE) on x86-64: verification, shared by the implementations of `thash4`

What is verified of `Verify.verify`, calling `thash4` by name, is verified
of the entry that calls the shared code with `thash4`'s address in its frame
(`verifiedScrubbedSlotted`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86_64.Shared

open VG VG.X86_64 VG.X86_64.Scrub
open VG.Impl.SlhDsa.X86_64.Shared (t4Name)
open VG.Impl.Scrub.X86_64 (VecLevel)
open VG.Spec.SlhDsa

/-- The verification functions of the shared code. -/
abbrev vfns (set : String) : Impl.SlhDsa.X86_64.Verify.VFns := Impl.SlhDsa.X86_64.Verify.VFns.ofVariant set ""

theorem verify_side {p : Params} (T : Thash4Impl p.family p.n) (set : String) {a : Prog isa}
    (ha : stubCallee a VecLevel.sse.level (fun _ => 16) 112 = true)
    (hf : Fill T.level.level (fun _ => 16) a (Impl.SlhDsa.X86_64.Verify.verify p (fnsOf p T set) (vfns set))) :
    calleeSide (Impl.SlhDsa.X86_64.Verify.verify p (fnsOf p T set) (vfns set)) T.level.level 112 = true :=
  calleeSide_of_fill hf (by cases T.level <;> decide) ha

theorem verify_scrubbed_of {p : Params} (hp : VerifyTop.S6 p) (T : Thash4Impl p.family p.n) (module name set : String)
    (hside : calleeSide (Impl.SlhDsa.X86_64.Verify.verify p (fnsOf p T set) (vfns set)) T.level.level 112 = true) :
    VerifiedScrubbed target (Impl.SlhDsa.X86_64.Shared.verify T.level p (fnsOf p T set) set)
      ((verifyApi p module name).contract (X86_64.abi.withFns [t4Name p.n T.sfx]) 176) 32 :=
  verifiedScrubbedSlottedA (sig := verifySig p) (stack := 112) (bytes := 24) (b := 24) T.level
    (VerifyTop.verify_verified hp (f := fnsOf p T set) T rfl (vfns set) (st := 32) (by have := T.stack_le; omega)
      (by decide))
    (slotC_slotted (m := 2) _ 0) (VerifyTop.verify_spSafe hp T rfl _) hside
    (by show 6 ≤ 8; decide) (by show 0 < 2; decide) (by show 8 * (2 + 1) ≤ 24 ∧ 24 < 4096 ∧ 24 % 8 = 0; decide)
    (by show 8 * 2 + 8 ≤ 24 ∧ 24 < 4096 ∧ 24 % 8 = 0; decide) (by decide)
    (fun vs m₁ m₂ hl _ _ h => by
      match vs, hl with
      | [_, _, _, _, _, _, _, _], _ => exact h)
    (fun vs m₁ m₂ m' r hl _ hb _ h => by
      match vs, hl with
      | [pk, msg, ml, ctx, cl, sig, sl, sc], _ =>
        simp only [verifySig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, Elem.size, Nat.mul_one] at hb
        revert h
        show (r = if verify p (Spec.Sha3.bytesAt m₁ msg ml.toNat) (Spec.Sha3.bytesAt m₁ sig sl.toNat)
            (Spec.Sha3.bytesAt m₁ ctx cl.toNat) (Spec.Sha3.bytesAt m₁ pk p.pkLen) then 1 else 0) →
          (r = if verify p (Spec.Sha3.bytesAt m₂ msg ml.toNat) (Spec.Sha3.bytesAt m₂ sig sl.toNat)
            (Spec.Sha3.bytesAt m₂ ctx cl.toNat) (Spec.Sha3.bytesAt m₂ pk p.pkLen) then 1 else 0)
        rw [KeyGen.bytesAt_of (Nat.le_refl _) hb.1, KeyGen.bytesAt_of (Nat.le_refl _) hb.2.1,
          KeyGen.bytesAt_of (Nat.le_refl _) hb.2.2.1, KeyGen.bytesAt_of (Nat.le_refl _) hb.2.2.2.1]
        exact id)
    (fun vs m m₁ m₂ r hl _ _ h => by
      match vs, hl with
      | [_, _, _, _, _, _, _, _], _ => exact h)
    (VerifyTop.verify_verified hp (f := fnsOf p T set) T rfl (vfns set) (st := 96) (by have := T.stack_le; omega)
      (by decide)).2.2
    (fun vs m₁ m₂ hl _ hb _ => by
      match vs, hl with
      | [pk, msg, ml, ctx, cl, sig, sl, sc], _ =>
        simp only [verifySig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, Elem.size, Nat.mul_one] at hb
        show leakBytes (Spec.Sha3.bytesAt m₁ pk p.pkLen ++ Spec.Sha3.bytesAt m₁ msg ml.toNat ++
            Spec.Sha3.bytesAt m₁ ctx cl.toNat ++ Spec.Sha3.bytesAt m₁ sig sl.toNat) =
          leakBytes (Spec.Sha3.bytesAt m₂ pk p.pkLen ++ Spec.Sha3.bytesAt m₂ msg ml.toNat ++
            Spec.Sha3.bytesAt m₂ ctx cl.toNat ++ Spec.Sha3.bytesAt m₂ sig sl.toNat)
        rw [KeyGen.bytesAt_of (Nat.le_refl _) hb.1, KeyGen.bytesAt_of (Nat.le_refl _) hb.2.1,
          KeyGen.bytesAt_of (Nat.le_refl _) hb.2.2.1, KeyGen.bytesAt_of (Nat.le_refl _) hb.2.2.2.1])

theorem verify_scrubbed {p : Params} (hp : VerifyTop.S6 p) (T : Thash4Impl p.family p.n) (module name set : String) :
    VerifiedScrubbed target (Impl.SlhDsa.X86_64.Shared.verify T.level p (fnsOf p T set) set)
      ((verifyApi p module name).contract (X86_64.abi.withFns [t4Name p.n T.sfx]) 176) 32 := by
  have := T.side
  refine verify_scrubbed_of hp T module name set ?_
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact verify_side T set (a := VerifyTop.stubV128s) (by lit_decide) (by fill_calls)
  · exact verify_side T set (a := VerifyTop.stubV128f) (by lit_decide) (by fill_calls)
  · exact verify_side T set (a := VerifyTop.stubV192s) (by lit_decide) (by fill_calls)
  · exact verify_side T set (a := VerifyTop.stubV192f) (by lit_decide) (by fill_calls)
  · exact verify_side T set (a := VerifyTop.stubV256s) (by lit_decide) (by fill_calls)
  · exact verify_side T set (a := VerifyTop.stubV256f) (by lit_decide) (by fill_calls)

theorem verify_spSafe {p : Params} (hp : VerifyTop.S6 p) (T : Thash4Impl p.family p.n) (set : String) :
    (Impl.SlhDsa.X86_64.Shared.verify T.level p (fnsOf p T set) set).all (fun i => !isa.writesSp i) = true :=
  withSaveArgs_spSafe (scrubKs_spSafe (forwardS_spSafe ((slotC_slotted (m := 2) _ 0).all (fun _ => rfl)
    (VerifyTop.verify_spSafe hp T rfl _))))

/-! The parameter sets, as their registrations name them. -/

theorem verify128s_scrubbed (T : Thash4Impl .shake 16) :
    VerifiedScrubbed target (Impl.SlhDsa.X86_64.Shared.verify T.level shake_128s (fnsOf shake_128s T "128s") "128s")
      (verifyShake_128sApi.contract (X86_64.abi.withFns [t4Name 16 T.sfx]) 176) 32 :=
  verify_scrubbed (.inl rfl) T _ _ "128s"

theorem verify128f_scrubbed (T : Thash4Impl .shake 16) :
    VerifiedScrubbed target (Impl.SlhDsa.X86_64.Shared.verify T.level shake_128f (fnsOf shake_128f T "128f") "128f")
      (verifyShake_128fApi.contract (X86_64.abi.withFns [t4Name 16 T.sfx]) 176) 32 :=
  verify_scrubbed (.inr (.inl rfl)) T _ _ "128f"

theorem verify256s_scrubbed (T : Thash4Impl .shake 32) :
    VerifiedScrubbed target (Impl.SlhDsa.X86_64.Shared.verify T.level shake_256s (fnsOf shake_256s T "256s") "256s")
      (verifyShake_256sApi.contract (X86_64.abi.withFns [t4Name 32 T.sfx]) 176) 32 :=
  verify_scrubbed (.inr (.inr (.inr (.inr (.inl rfl))))) T _ _ "256s"

end VG.Proof.SlhDsa.X86_64.Shared
