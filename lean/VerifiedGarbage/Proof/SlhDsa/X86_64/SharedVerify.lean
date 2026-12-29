module

public import VerifiedGarbage.Proof.Framework.MatchLen
public import VerifiedGarbage.Proof.SlhDsa.X86_64.Shared
public import VerifiedGarbage.Proof.SlhDsa.X86_64.ScrubVerify
import VerifiedGarbage.Proof.SlhDsa.X86_64.ScrubVerifyLit
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.X86_64.ScrubClearAll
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
abbrev vfns {p : Params} (V : ShakeImpl p) (set : String) : Impl.SlhDsa.X86_64.Verify.VFns :=
  Impl.SlhDsa.X86_64.Verify.VFns.ofVariant p (fnsOf V set) set ""

/-- They are what `xmssPk`'s proofs need. -/
def vfns_ok {p : Params} (hp : VerifyTop.S6 p) (V : ShakeImpl p) (set : String) {st : Nat} (hst : 40 ≤ st)
    (hs63 : st < 2 ^ 63) : XmssCT.PkFns p st (vfns V set) where
  T := V.T.one
  ht := rfl
  hst := by have := V.T.stack_le; show V.T.stack + 16 ≤ st; omega
  chains := by
    obtain ⟨s, rfl⟩ : ∃ s, st = s + 8 := ⟨st - 8, by omega⟩
    have hl : p.n ≤ 32 ∧ p.len ≤ 128 ∧ p.n + 32 + p.len * p.n ≤ Impl.SlhDsa.X86_64.Layout.strideB := by
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (XmssCT.chains4_ok V.T rfl hp.par.n (len_eq p hp.par.w4 hp.par.n) (FamOk.of_fam7 hp.par.fam)
      (by have := V.T.stack_le; omega) (by omega)).call hl.1 hl.2.1 hl.2.2 (by omega) (XmssCT.wotsChains_depth V.T.depth_le) _

theorem verify_side {p : Params} (V : ShakeImpl p) (set : String) {a : Prog isa}
    (ha : stubCallee a VecLevel.sse.level (fun _ => 16) 184 = true)
    (hf : Fill V.T.level.level (fun _ => 16) a (Impl.SlhDsa.X86_64.Verify.verify p (fnsOf V set) (vfns V set))) :
    calleeSide (Impl.SlhDsa.X86_64.Verify.verify p (fnsOf V set) (vfns V set)) V.T.level.level 184 = true :=
  calleeSide_of_fill hf (by cases V.T.level <;> decide) ha

theorem verify_scrubbed_of {p : Params} (hp : VerifyTop.S6 p) (V : ShakeImpl p) (module name set : String)
    (hside : calleeSide (Impl.SlhDsa.X86_64.Verify.verify p (fnsOf V set) (vfns V set)) V.T.level.level 184 = true) :
    VerifiedScrubbed target (Impl.SlhDsa.X86_64.Shared.verify V.T.level p (fnsOf V set) set)
      ((verifyApi p module name).contract (X86_64.abi.withFns [t4Name p.n V.T.sfx]) 232) 32 :=
  (scrubber_shared V.T.level (rb := 32) (by decide)).goSlottedG (sig := verifySig p) (stack := 184) (bytes := 24)
    (VerifyTop.verify_verified hp (f := fnsOf V set) V.T rfl (hV := vfns_ok hp V set (by decide) (by decide)) (st := 104) (by have := V.T.stack_le; omega)
      (by decide))
    (slotC_slotted (m := 2) _ 0) (VerifyTop.verify_spSafe hp V.T rfl (vfns_ok hp V set (st := 104) (by decide) (by decide))) hside
    (by show 6 ≤ 8; decide) (by show 8 * (2 + 1) ≤ 24 ∧ 24 < 4096 ∧ 24 % 8 = 0; decide)
    (fun vs m₁ m₂ hl _ _ h => by
      match_len vs, hl with
      | [_, _, _, _, _, _, _, _], _ => exact h)
    (fun vs m₁ m₂ m' r hl _ hb _ h => by
      match_len vs, hl with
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
      match_len vs, hl with
      | [_, _, _, _, _, _, _, _], _ => exact h)
    (VerifyTop.verify_verified hp (f := fnsOf V set) V.T rfl (hV := vfns_ok hp V set (by decide) (by decide)) (st := 152) (by have := V.T.stack_le; omega)
      (by decide)).2.2
    (fun f hf vs m₁ m₂ hl _ hb _ => by
      obtain rfl := Option.some.inj hf
      match_len vs, hl with
      | [pk, msg, ml, ctx, cl, sig, sl, sc], _ =>
        simp only [verifySig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, Elem.size, Nat.mul_one] at hb
        show leakBytes (Spec.Sha3.bytesAt m₁ pk p.pkLen ++ Spec.Sha3.bytesAt m₁ msg ml.toNat ++
            Spec.Sha3.bytesAt m₁ ctx cl.toNat ++ Spec.Sha3.bytesAt m₁ sig sl.toNat) =
          leakBytes (Spec.Sha3.bytesAt m₂ pk p.pkLen ++ Spec.Sha3.bytesAt m₂ msg ml.toNat ++
            Spec.Sha3.bytesAt m₂ ctx cl.toNat ++ Spec.Sha3.bytesAt m₂ sig sl.toNat)
        rw [KeyGen.bytesAt_of (Nat.le_refl _) hb.1, KeyGen.bytesAt_of (Nat.le_refl _) hb.2.1,
          KeyGen.bytesAt_of (Nat.le_refl _) hb.2.2.1, KeyGen.bytesAt_of (Nat.le_refl _) hb.2.2.2.1])

theorem verify_scrubbed {p : Params} (hp : VerifyTop.S6 p) (V : ShakeImpl p) (module name set : String) :
    VerifiedScrubbed target (Impl.SlhDsa.X86_64.Shared.verify V.T.level p (fnsOf V set) set)
      ((verifyApi p module name).contract (X86_64.abi.withFns [t4Name p.n V.T.sfx]) 232) 32 := by
  have := V.T.side
  refine verify_scrubbed_of hp V module name set ?_
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact verify_side V set (a := VerifyTop.stubV128s) (by lit_decide) (by fill_calls)
  · exact verify_side V set (a := VerifyTop.stubV128f) (by lit_decide) (by fill_calls)
  · exact verify_side V set (a := VerifyTop.stubV192s) (by lit_decide) (by fill_calls)
  · exact verify_side V set (a := VerifyTop.stubV192f) (by lit_decide) (by fill_calls)
  · exact verify_side V set (a := VerifyTop.stubV256s) (by lit_decide) (by fill_calls)
  · exact verify_side V set (a := VerifyTop.stubV256f) (by lit_decide) (by fill_calls)

theorem verify_spSafe {p : Params} (hp : VerifyTop.S6 p) (V : ShakeImpl p) (set : String) :
    (Impl.SlhDsa.X86_64.Shared.verify V.T.level p (fnsOf V set) set).all (fun i => !isa.writesSp i) = true :=
  goFramed_spSafe <| scrubAllShared_spSafe (forwardS_spSafeG ((slotC_slotted (m := 2) _ 0).all (fun _ => rfl)
    (VerifyTop.verify_spSafe hp V.T rfl (vfns_ok hp V set (st := 104) (by decide) (by decide)))))

/-! The parameter sets, as their registrations name them. -/

theorem verify128s_scrubbed (V : ShakeImpl shake_128s) :
    VerifiedScrubbed target (Impl.SlhDsa.X86_64.Shared.verify V.T.level shake_128s (fnsOf V "128s") "128s")
      (verifyShake_128sApi.contract (X86_64.abi.withFns [t4Name 16 V.T.sfx]) 232) 32 :=
  verify_scrubbed (.inl rfl) V _ _ "128s"

theorem verify128f_scrubbed (V : ShakeImpl shake_128f) :
    VerifiedScrubbed target (Impl.SlhDsa.X86_64.Shared.verify V.T.level shake_128f (fnsOf V "128f") "128f")
      (verifyShake_128fApi.contract (X86_64.abi.withFns [t4Name 16 V.T.sfx]) 232) 32 :=
  verify_scrubbed (.inr (.inl rfl)) V _ _ "128f"

theorem verify256s_scrubbed (V : ShakeImpl shake_256s) :
    VerifiedScrubbed target (Impl.SlhDsa.X86_64.Shared.verify V.T.level shake_256s (fnsOf V "256s") "256s")
      (verifyShake_256sApi.contract (X86_64.abi.withFns [t4Name 32 V.T.sfx]) 232) 32 :=
  verify_scrubbed (.inr (.inr (.inr (.inr (.inl rfl))))) V _ _ "256s"

end VG.Proof.SlhDsa.X86_64.Shared
