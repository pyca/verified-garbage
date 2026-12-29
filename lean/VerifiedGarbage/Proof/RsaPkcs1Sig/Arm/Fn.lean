module

public import VerifiedGarbage.Impl.RsaPkcs1Sig.Arm.Fn
public import VerifiedGarbage.Proof.Framework.Arm.FramedFlat
public import VerifiedGarbage.Proof.Framework.Arm.FramedScrub
public import VerifiedGarbage.Proof.Framework.Arm.ScrubProved
public import VerifiedGarbage.Proof.Framework.Arm.StackRoom
public import VerifiedGarbage.Proof.Rsa.Arm.PublicOfCrt
public import VerifiedGarbage.Proof.Rsa.Arm.ScrubCode
public import VerifiedGarbage.Proof.Rsa.Arm.ScrubOut
public import VerifiedGarbage.Proof.Rsa.Arm.ScrubSlot
public import VerifiedGarbage.Proof.RsaPkcs1Sig.Arm.RcVerified
public import VerifiedGarbage.Proof.RsaPkcs1Sig.Arm.SgPrecomputed
public import VerifiedGarbage.Proof.RsaPkcs1Sig.Arm.VfVerified
public import VerifiedGarbage.Proof.RsaPkcs1Sig.Local
import VerifiedGarbage.Proof.Framework.ForallLength
import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.Arm.FramedFlat
meta import VerifiedGarbage.Proof.Framework.Arm.FramedScrub

/-!
# RSASSA-PKCS1-v1_5 on ARMv7, as emitted

`Impl.RsaPkcs1Sig.Arm.Fn` has each function with its cleanup; `Fn` below
has the theorem of each, for any implementation of the private CRT's
interface, whose precomputed public operation it calls: it
meets its contract in constant time and returns without secret residue
(`VerifiedScrubbed`), which is what its registration binds
(`Arm.Scrub.verifiedScrubbedAll`). What the cleanup needs of the code
(`CodeOk`) is proven once for any public operation, from what it states of
its own code (`CrtImpl.pdOk`), with the code around the call by
`lit_decide`. Their postconditions read the memory on return only within
`out`: verification not at all, recovery the recovered digest, signing the
signature, as on x86 and PPC64LE (`Proof/RsaPkcs1Sig/X86/Scrub.lean`,
`Proof/RsaPkcs1Sig/PPC64LE/Scrub.lean`).

Each is a wrapper around a body shared by every implementation, which calls
the operation by its address (`CodeOkT.sigWrap`, `CodeOkT.callSlot`), so its
contract makes that address public (`Arm.Scrub.verifiedScrubbedAllFns`).
Signing's 4752 bytes of stack are zeroed in two frames
(`Proof.Rsa.Arm.Scrub.verifiedScrubbedAll2Fns`): the wrapper's and the body's
frames' bytes, and the private operation's (`privCodeP_ok`).
-/

@[expose] public section

namespace VG.Proof.RsaPkcs1Sig.Arm.Scrub

open VG.Arm VG.Arm.Scrub VG.Proof.Rsa.Arm.Scrub

/-! ## Postconditions -/

theorem verifyPrecomputedOut (n : String) (stack : Nat) :
    PostOut (Spec.RsaPkcs1Sig.verifyPrecomputedContract (abi.withFns [n]) stack)
      (Spec.RsaPkcs1Sig.verifyPrecomputedSig.retBits 32) :=
  postOut_of_local (leak := some _) (ScrubAbi.plain.withFns [n]) fun
    | [_, _, _, _, _, _, _, _, _, _, _, _, _], _, _, _, _, _, _, h => h

theorem recoverPrecomputedOut (n : String) (stack : Nat) :
    PostOut (Spec.RsaPkcs1Sig.recoverPrecomputedContract (abi.withFns [n]) stack)
      (Spec.RsaPkcs1Sig.recoverPrecomputedSig.retBits 32) :=
  postOut_of_local (leak := some _) (ScrubAbi.plain.withFns [n]) fun
    | [out, outLen, _, _, _, _, _, _, _, _, _, _, _], m, m₁, m₂, r, _, hb, h => by
      simp only [Spec.RsaPkcs1Sig.recoverPrecomputedSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Elem.size] at hb
      change @Curry.apply (Mem → Mem → BitVec _ → Prop) [_, _, _, _, _, _, _, _, _, _, _, _, _] _ _ _ m₁ r at h
      change @Curry.apply (Mem → Mem → BitVec _ → Prop) [_, _, _, _, _, _, _, _, _, _, _, _, _] _ _ _ m₂ r
      dsimp only [Curry.apply, ArgWord.ofRaw] at h ⊢
      exact fun hP H hH => written_of (bytesAt_of hb.1 (toNat_sw_le abi ScrubAbi.plain outLen)) (h hP H hH)

theorem signPrecomputedOut (n : String) (stack : Nat) :
    PostOut (Spec.RsaPkcs1Sig.signPrecomputedContract (abi.withFns [n]) stack)
      (Spec.RsaPkcs1Sig.signPrecomputedSig.retBits 32) :=
  postOut_of_local_pre (leak := some _) (ScrubAbi.plain.withFns [n]) fun vs m m₁ m₂ r hl => by
      revert vs; refine forall_length (n := 23) ?_
      intro out outLen _ nLen _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hb h
      simp only [Spec.RsaPkcs1Sig.signPrecomputedSig, Spec.RsaPkcs1Sig.signSig, List.cons_append,
        List.nil_append, Sig.bufs, List.mem_cons, forall_eq_or_imp, Elem.size] at hb
      change @Curry.apply (Mem → Prop) [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] _ _ m at hp
      change @Curry.apply (Mem → Mem → BitVec _ → Prop)
        [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] _ _ _ m₁ r at h
      change @Curry.apply (Mem → Mem → BitVec _ → Prop)
        [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] _ _ _ m₂ r
      dsimp only [Curry.apply, ArgWord.ofRaw] at hp h ⊢
      have e' := bytesAt_of (n := (nLen.setWidth (abi.withFns [n]).ptrBits).toNat) hb.1
        (Nat.le_trans (Nat.le_of_eq hp.2.1.symm) (toNat_sw_le (abi.withFns [n]) (ScrubAbi.plain.withFns [n]) outLen))
      revert h
      generalize Spec.RsaPkcs1Sig.signId _ _ _ _ _ _ _ _ _ = o
      cases o <;> simp only [Spec.Rsa.writtenOutcome, e'] <;> exact id

/-! ## What the cleanup needs of the code -/

/-- Signing's body, over the private operation `priv`, which it calls by its
address. -/
theorem sign_okT {privN : String} {priv : Prog isa} (h : CodeOk priv 3488) :
    CodeOkT (Impl.RsaPkcs1Sig.Arm.Sign.code true privN priv) 4664 [privN] := by
  refine wrap_codeOkT (n := 3488) (F := 1120) (CodeOkT.seq ?_ (CodeOkT.seq ?_ (CodeOkT.seq ?_ (CodeOkT.ite ?_
    (CodeOkT.seq ?_ (CodeOkT.seq (CodeOkT.callSlot h (List.mem_singleton_self _)) ?_))))))
  all_goals exact CodeOkT.ofOk (by lit_decide)

theorem frameOk_4080 : FrameOk 4080 := by decide

theorem frameOk_672 : FrameOk 672 := by decide

/-- Verification's body, over the public operation `pd`, which it calls by
its address. -/
theorem verify_okT {pdName : String} {pd : Prog isa} (h : CodeOk pd 104) :
    CodeOkT (Impl.RsaPkcs1Sig.Arm.Precomputed.code pdName pd) 2240 [pdName] := by
  refine wrap_codeOkT (n := 104) (F := 2080) (CodeOkT.seq ?_ (CodeOkT.seq ?_ (CodeOkT.ite ?_
    (CodeOkT.seq ?_ (CodeOkT.seq (CodeOkT.callSlot h (List.mem_singleton_self _)) ?_)))))
  all_goals exact CodeOkT.ofOk (by lit_decide)

theorem frameOk_2288 : FrameOk 2288 := by decide

/-- Recovery's body, over the public operation `pd`, which it calls by its
address. -/
theorem recover_okT {pdName : String} {pd : Prog isa} (h : CodeOk pd 104) :
    CodeOkT (Impl.RsaPkcs1Sig.Arm.RecoverPrecomputed.code pdName pd) 2240 [pdName] := by
  refine wrap_codeOkT (n := 104) (F := 2080) (CodeOkT.seq ?_ (CodeOkT.seq ?_ (CodeOkT.ite ?_
    (CodeOkT.seq ?_ (CodeOkT.seq (CodeOkT.callSlot h (List.mem_singleton_self _)) ?_)))))
  all_goals exact CodeOkT.ofOk (by lit_decide)

end VG.Proof.RsaPkcs1Sig.Arm.Scrub

namespace VG.Proof.RsaPkcs1Sig.Arm.Fn

open VG VG.Arm VG.Arm.Scrub VG.Arm.Rec VG.Proof.RsaPkcs1Sig.Arm.Scrub

/-- `vg_rsa_pkcs1_verify_precomputed`, calling `v`'s public operation. -/
theorem verifyPrecomputed (v : Proof.Rsa.Arm.CrtImpl) :
    VerifiedScrubbed target
      (Impl.RsaPkcs1Sig.Arm.Fn.verifyPrecomputed (Proof.Rsa.Arm.pdOfCrt v).name (Proof.Rsa.Arm.pdOfCrt v).code)
      (Spec.RsaPkcs1Sig.verifyPrecomputedContract (abi.withFns [(Proof.Rsa.Arm.pdOfCrt v).name]) (2288 + 48)) 32 :=
  framedOf (K := fun n => Spec.RsaPkcs1Sig.verifyPrecomputedContract (abi.withFns [(Proof.Rsa.Arm.pdOfCrt v).name]) n)
    (Proof.RsaPkcs1Sig.verifyPrecomputed_local _)
    (by change ∃ s, (Spec.RsaPkcs1Sig.verifyPrecomputedContract abi (2288 + 48)).pre s; arm_frame_sat [0, 64, 0, 1, 0, 0, 0, 0, 0, 0, 112, 0, 16] using
      ⟨⟨by decide, by decide⟩, by decide, by decide, by decide, by decide⟩)
    (hA := .fns' (.plain _ (by decide)) _ _) (hc := .scrubAll (by exact (Proof.Rsa.Arm.Scrub.CodeOkT.sigWrap (k := 9) (verify_okT v.pdOk)).frameable) _) <|
    verifiedScrubbedAllFns (A := abi) (ts := []) (fns := [(Proof.Rsa.Arm.pdOfCrt v).name])
      (sig := Spec.RsaPkcs1Sig.verifyPrecomputedSig) ScrubAbi.plain
      (Proof.RsaPkcs1Sig.Arm.Vf.wrapped_verified (Proof.Rsa.Arm.pdOfCrt v) (verify_okT v.pdOk).1)
      (verifyPrecomputedOut _ _) (Proof.Rsa.Arm.Scrub.CodeOkT.sigWrap (k := 9) (verify_okT v.pdOk)).1 frameOk_2288
      (Proof.Rsa.Arm.Scrub.fnsCall_of (ts := []) (Proof.Rsa.Arm.Scrub.CodeOkT.sigWrap (verify_okT v.pdOk)))
      (Proof.Rsa.Arm.Scrub.CodeOkT.sigWrap (T := [(Proof.Rsa.Arm.pdOfCrt v).name]) (verify_okT v.pdOk)).2.2 rfl

/-- `vg_rsa_pkcs1_recover_precomputed`, calling `v`'s public operation. -/
theorem recoverPrecomputed (v : Proof.Rsa.Arm.CrtImpl) :
    VerifiedScrubbed target
      (Impl.RsaPkcs1Sig.Arm.Fn.recoverPrecomputed (Proof.Rsa.Arm.pdOfCrt v).name (Proof.Rsa.Arm.pdOfCrt v).code)
      (Spec.RsaPkcs1Sig.recoverPrecomputedContract (abi.withFns [(Proof.Rsa.Arm.pdOfCrt v).name]) (2288 + 48)) 32 :=
  framedOf (K := fun n => Spec.RsaPkcs1Sig.recoverPrecomputedContract (abi.withFns [(Proof.Rsa.Arm.pdOfCrt v).name]) n)
    (Proof.RsaPkcs1Sig.recoverPrecomputed_local _)
    (by change ∃ s, (Spec.RsaPkcs1Sig.recoverPrecomputedContract abi (2288 + 48)).pre s; arm_frame_sat [0, 20, 0, 64, 0, 1, 1, 0, 0, 0, 112, 0, 16] using
      ⟨⟨by decide, by decide⟩, by decide, by decide, ⟨.sha1, rfl, rfl⟩, by decide, by decide⟩)
    (hA := .fns' (.plain _ (by decide)) _ _) (hc := .scrubAll (by exact (Proof.Rsa.Arm.Scrub.CodeOkT.sigWrap (k := 9) (recover_okT v.pdOk)).frameable) _) <|
    verifiedScrubbedAllFns (A := abi) (ts := []) (fns := [(Proof.Rsa.Arm.pdOfCrt v).name])
      (sig := Spec.RsaPkcs1Sig.recoverPrecomputedSig) ScrubAbi.plain
      (Proof.RsaPkcs1Sig.Arm.Rc.wrapped_verified (Proof.Rsa.Arm.pdOfCrt v) (recover_okT v.pdOk).1)
      (recoverPrecomputedOut _ _) (Proof.Rsa.Arm.Scrub.CodeOkT.sigWrap (k := 9) (recover_okT v.pdOk)).1 frameOk_2288
      (Proof.Rsa.Arm.Scrub.fnsCall_of (ts := []) (Proof.Rsa.Arm.Scrub.CodeOkT.sigWrap (recover_okT v.pdOk)))
      (Proof.Rsa.Arm.Scrub.CodeOkT.sigWrap (T := [(Proof.Rsa.Arm.pdOfCrt v).name]) (recover_okT v.pdOk)).2.2 rfl

/-- `vg_rsa_pkcs1_sign_precomputed`, calling `vg_rsa_private_checked_precomputed`
over `v`. -/
theorem signPrecomputed (v : Proof.Rsa.Arm.CrtImpl) :
    VerifiedScrubbed target
      (Impl.RsaPkcs1Sig.Arm.Fn.signPrecomputed (Proof.Rsa.Arm.privNameP v) (Proof.Rsa.Arm.privCodeP v))
      (Spec.RsaPkcs1Sig.signPrecomputedContract (abi.withFns [Proof.Rsa.Arm.privNameP v]) (4080 + 672 + 88)) 32 :=
  framedOf (K := fun n => Spec.RsaPkcs1Sig.signPrecomputedContract (abi.withFns [Proof.Rsa.Arm.privNameP v]) n)
    (Proof.RsaPkcs1Sig.signPrecomputed_local _)
    (by change ∃ s, (Spec.RsaPkcs1Sig.signPrecomputedContract abi (4080 + 672 + 88)).pre s; exact sat_grow .plain Proof.RsaPkcs1Sig.Arm.Sg.satisfiablePre)
    (hA := .fns' (.plain _ (by decide)) _ _) (hc := Proof.Rsa.Arm.Scrub.frameable2 4080 672
      (by exact Proof.Rsa.Arm.Scrub.CodeOkT.sigWrap (k := 19) (sign_okT (Proof.Rsa.Arm.Scrub.privCodeP_ok v))) _) <|
    Proof.Rsa.Arm.Scrub.verifiedScrubbedAll2Fns (A := abi) (ts := []) (fns := [Proof.Rsa.Arm.privNameP v])
      (sig := Spec.RsaPkcs1Sig.signPrecomputedSig) ScrubAbi.plain
      (Proof.RsaPkcs1Sig.Arm.Sg.wrapped_verified v (sign_okT (Proof.Rsa.Arm.Scrub.privCodeP_ok v)).1)
      (signPrecomputedOut _ _)
      (Proof.Rsa.Arm.Scrub.CodeOkT.sigWrap (k := 19) (sign_okT (Proof.Rsa.Arm.Scrub.privCodeP_ok v))).1
      frameOk_4080 frameOk_672
      (Proof.Rsa.Arm.Scrub.fnsCall_of (ts := []) (Proof.Rsa.Arm.Scrub.CodeOkT.sigWrap
        (sign_okT (Proof.Rsa.Arm.Scrub.privCodeP_ok v))))
      (Proof.Rsa.Arm.Scrub.CodeOkT.sigWrap (T := [Proof.Rsa.Arm.privNameP v])
        (sign_okT (Proof.Rsa.Arm.Scrub.privCodeP_ok v))).2.2 rfl

end VG.Proof.RsaPkcs1Sig.Arm.Fn
