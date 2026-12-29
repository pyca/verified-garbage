module

public import VerifiedGarbage.Proof.Ed448.Arm.PublicKey.Verified
public import VerifiedGarbage.Proof.Ed448.Arm.SignCached.Verified
public import VerifiedGarbage.Proof.Ed448.Arm.Verify.Verified
public import VerifiedGarbage.Proof.Ed448.Arm.VerifyVerified
public import VerifiedGarbage.Proof.Ed448.CombFacts
public import VerifiedGarbage.Proof.Ed448.Facts
public import VerifiedGarbage.Proof.Ed448.Local
public import VerifiedGarbage.Proof.Framework.Arm.FramedScrub
public import VerifiedGarbage.Proof.Framework.Arm.StackRoom
public import VerifiedGarbage.Proof.Framework.Arm.ScrubFns
public import VerifiedGarbage.Proof.Framework.Arm.ScrubProved
public import VerifiedGarbage.Proof.Framework.Registration
import VerifiedGarbage.Proof.Ed448.Arm.BaseLit
import VerifiedGarbage.Proof.Ed448.Arm.ScalarLit
import VerifiedGarbage.Proof.Ed448.Arm.VerifyLit
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Sha3.Arm.Absorb
import VerifiedGarbage.Proof.X448.Arm.Scrub
meta import VerifiedGarbage.Proof.Ed448.Arm.BaseLit
meta import VerifiedGarbage.Proof.Ed448.Arm.PublicKey.Verified
meta import VerifiedGarbage.Proof.Ed448.Arm.ScalarLit
meta import VerifiedGarbage.Proof.Ed448.Arm.SignCached.Verified
meta import VerifiedGarbage.Proof.Ed448.Arm.Verify.Verified
meta import VerifiedGarbage.Proof.Ed448.Arm.VerifyLit
meta import VerifiedGarbage.Proof.Ed448.Arm.VerifyVerified
meta import VerifiedGarbage.Proof.Framework.Arm.FramedScrub
meta import VerifiedGarbage.Proof.Framework.Arm.Scrub
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.Registration
meta import VerifiedGarbage.Proof.X448.Arm.Scrub

/-!
# Ed448 on ARMv7, without secret residue

Ed448's public functions, with either multiplication of the field
(`Proof/Variants/Curve448Field/Arm.lean`), call their callees from frames of
280 bytes, and their postconditions read the memory on return only at `out`,
or not at all (`Arm.Scrub.PostOut`): each is emitted followed by a wipe of
those bytes, and by instructions that set the registers a callee may change,
but the result, and the flags to constants (`Impl.Ed448.Arm.Fn`). The code's
shape is the same with either multiplication but where it is chosen
(`Proof.X448.Arm.Scrub.ops_shape`), so what the cleanup needs of it is proven
once for both, with the Keccak functions' evaluated once (`lit_decide`); `Fn`
has the theorem of each, which its registration binds.
-/

@[expose] public section

namespace VG.Proof.Ed448.Arm.Scrub

open VG VG.Arm VG.Arm.Scrub VG.Arm.FrameStack

/-- The `n` octets at `o` read the memory only within `⟨o, N⟩`, `n ≤ N`. -/
theorem bytesAt_of {m₁ m₂ : Mem} {o : Addr} {n N : Nat}
    (h : ∀ a, Region.Contains ⟨o, N⟩ a 1 → m₁ a = m₂ a) (hN : n ≤ N) :
    Spec.Ed448.bytesAt m₂ o n = Spec.Ed448.bytesAt m₁ o n := by
  simp only [Spec.Ed448.bytesAt]
  refine List.map_congr_left fun i hi => ?_
  have := List.mem_range.mp hi
  exact (h _ (Proof.X448.Arm.Scrub.contains_of (by omega_using [this, hN]))).symm

theorem frameOk_280 : FrameOk 280 := by decide

theorem absorb_codeOk : CodeOk Impl.Sha3.Arm.Stream.absorb 0 := by lit_decide

theorem pad_codeOk : CodeOk Impl.Sha3.Arm.Stream.pad 0 := by lit_decide

theorem squeeze_codeOk : CodeOk Impl.Sha3.Arm.Stream.squeeze 0 := by lit_decide

theorem publicKey_stack (u : Bool) : armStack (Impl.Ed448.Arm.PublicKey.code u) ≤ 280 := by
  obtain ⟨a1, -⟩ := absorb_codeOk
  obtain ⟨p1, -⟩ := pad_codeOk
  obtain ⟨q1, -⟩ := squeeze_codeOk
  rw [Nat.le_zero] at a1 p1 q1
  simp only [
    Impl.Ed448.Arm.PublicKey.zeroState, Impl.Ed448.Arm.PublicKey.hash, Impl.Ed448.Arm.PublicKey.prune,
    Impl.Ed448.Arm.PublicKey.body, Impl.Ed448.Arm.PublicKey.code, Impl.Ed448.Arm.PublicKey.baseCall,
    Impl.Ed448.Arm.scalarBaseSlot, armStack_viaSlotAt, Impl.Ed448.Arm.baseBits,
    Impl.Ed448.Arm.combStep, Impl.Ed448.Arm.combLoop, Impl.Ed448.Arm.baseEncode,
    Impl.Ed448.Arm.scalarBase, Impl.X448.Arm.callFn, Impl.X448.Arm.Op.code, Impl.X448.Arm.ops,
    Impl.X448.Arm.sqn, Impl.X448.Arm.invert, Impl.Ed25519.Arm.Whole.callWith,
    Impl.Ed25519.Arm.Whole.wrap, armStack, a1, p1, q1,
    (Proof.X448.Arm.Scrub.ops_shape _ _).2.1, (Proof.X448.Arm.Scrub.mulFn_shape _).2.1,
    Nat.max_self, List.length_cons, List.length_nil]
  decide

/-- `vg_ed448_public_key` calls indirectly only the field's multiplication,
from `vg_ed448_scalar_base`. -/
theorem publicKey_fns (u : Bool) :
    fnsCall (Impl.Ed448.Arm.PublicKey.code u) [Impl.X448.Arm.mulName u] [] = true := by
  obtain ⟨-, a2⟩ := absorb_codeOk
  obtain ⟨-, p2⟩ := pad_codeOk
  obtain ⟨-, q2⟩ := squeeze_codeOk
  simp only [fnsCall, Impl.Ed448.Arm.PublicKey.code, Impl.Ed448.Arm.PublicKey.body,
    Impl.Ed448.Arm.PublicKey.hash, Impl.Ed448.Arm.PublicKey.zeroState, Impl.Ed448.Arm.PublicKey.prune,
    Impl.Ed448.Arm.PublicKey.baseCall, Impl.Ed448.Arm.scalarBaseSlot, Impl.Ed25519.Arm.Whole.callWith,
    Impl.Ed25519.Arm.Whole.wrap, inames, inames_of_noIcall a2, inames_of_noIcall p2, inames_of_noIcall q2,
    List.nil_append, List.append_nil, List.all_eq_true, decide_eq_true_eq]
  intro m hm
  exact .inl (by
    rw [inames_viaSlotAt (Proof.Ed448.Arm.scalarBase_icallFree (fv := u)) m hm]; exact List.mem_singleton_self _)

theorem signCached_stack (u : Bool) : armStack (Impl.Ed448.Arm.SignCached.code u) ≤ 280 := by
  obtain ⟨a1, -⟩ := absorb_codeOk
  obtain ⟨p1, -⟩ := pad_codeOk
  obtain ⟨q1, -⟩ := squeeze_codeOk
  rw [Nat.le_zero] at a1 p1 q1
  simp only [
    Impl.Ed448.Arm.reduce114, Impl.Ed448.Arm.byteStep, Impl.Ed448.Arm.stepCall, Impl.Ed448.Arm.reduce57, Impl.Ed448.Arm.scalarReduce,
    Impl.Ed448.Arm.reduceArg, Impl.Ed448.Arm.inputs, Impl.Ed448.Arm.product,
    Impl.Ed448.Arm.reduceProduct, Impl.Ed448.Arm.limbStep, Impl.Ed448.Arm.scalarMulAdd, Impl.Ed448.Arm.baseBits,
    Impl.Ed448.Arm.combStep, Impl.Ed448.Arm.combLoop, Impl.Ed448.Arm.baseEncode,
    Impl.Ed448.Arm.scalarBase, Impl.Ed448.Arm.Shake.zeroState, Impl.Ed448.Arm.Shake.absorb,
    Impl.Ed448.Arm.Shake.pad, Impl.Ed448.Arm.Shake.squeeze, Impl.Ed448.Arm.SignCached.seedHash,
    Impl.Ed448.Arm.SignCached.prune, Impl.Ed448.Arm.SignCached.nonceHash,
    Impl.Ed448.Arm.SignCached.chalHash, Impl.Ed448.Arm.SignCached.body, Impl.Ed448.Arm.SignCached.code,
    Impl.Ed448.Arm.SignCached.baseCall, Impl.Ed448.Arm.scalarBaseSlot, armStack_viaSlotAt,
    Impl.X448.Arm.callFn, Impl.X448.Arm.Op.code, Impl.X448.Arm.ops, Impl.X448.Arm.sqn,
    Impl.X448.Arm.invert, Impl.Ed25519.Arm.Whole.callWith, Impl.Ed25519.Arm.Whole.wrap, armStack,
    a1, p1, q1, (Proof.X448.Arm.Scrub.ops_shape _ _).2.1, (Proof.X448.Arm.Scrub.mulFn_shape _).2.1,
    Nat.max_self, List.length_cons, List.length_nil]
  decide

/-- `vg_ed448_sign_cached` calls indirectly only the field's multiplication,
from `vg_ed448_scalar_base`. -/
theorem signCached_fns (u : Bool) :
    fnsCall (Impl.Ed448.Arm.SignCached.code u) [Impl.X448.Arm.mulName u] [] = true := by
  obtain ⟨-, a2⟩ := absorb_codeOk
  obtain ⟨-, p2⟩ := pad_codeOk
  obtain ⟨-, q2⟩ := squeeze_codeOk
  have hr : noIcall Impl.Ed448.Arm.scalarReduce = true := by
    simp only [Impl.Ed448.Arm.scalarReduce, Impl.Ed448.Arm.reduce114, Impl.Ed448.Arm.byteStep, Impl.Ed448.Arm.stepCall, noIcall, Bool.and_self]
  have hm : noIcall Impl.Ed448.Arm.scalarMulAdd = true := by
    simp only [Impl.Ed448.Arm.scalarMulAdd, Impl.Ed448.Arm.reduce57, Impl.Ed448.Arm.reduceProduct, Impl.Ed448.Arm.limbStep,
      Impl.Ed448.Arm.byteStep, Impl.Ed448.Arm.stepCall, Impl.Ed448.Arm.product, Impl.Ed448.Arm.inputs,
      Impl.Ed448.Arm.reduceArg, noIcall, Bool.and_self]
  simp only [fnsCall, Impl.Ed448.Arm.SignCached.code, Impl.Ed448.Arm.SignCached.body,
    Impl.Ed448.Arm.SignCached.seedHash, Impl.Ed448.Arm.SignCached.prune, Impl.Ed448.Arm.SignCached.nonceHash,
    Impl.Ed448.Arm.SignCached.chalHash, Impl.Ed448.Arm.SignCached.baseCall, Impl.Ed448.Arm.scalarBaseSlot,
    Impl.Ed448.Arm.Shake.zeroState, Impl.Ed448.Arm.Shake.absorb, Impl.Ed448.Arm.Shake.pad,
    Impl.Ed448.Arm.Shake.squeeze, Impl.Ed25519.Arm.Whole.callWith, Impl.Ed25519.Arm.Whole.wrap, inames,
    inames_of_noIcall a2, inames_of_noIcall p2, inames_of_noIcall q2, inames_of_noIcall hr,
    inames_of_noIcall hm, List.nil_append, List.append_nil, List.all_eq_true, decide_eq_true_eq]
  intro m hm
  exact .inl (by
    rw [inames_viaSlotAt (Proof.Ed448.Arm.scalarBase_icallFree (fv := u)) m hm]; exact List.mem_singleton_self _)

theorem verify_stack (u : Bool) : armStack (Impl.Ed448.Arm.Verify.code u) ≤ 280 := by
  obtain ⟨a1, -⟩ := absorb_codeOk
  obtain ⟨p1, -⟩ := pad_codeOk
  obtain ⟨q1, -⟩ := squeeze_codeOk
  rw [Nat.le_zero] at a1 p1 q1
  simp only [
    Impl.Ed448.Arm.reduce114, Impl.Ed448.Arm.byteStep, Impl.Ed448.Arm.stepCall, Impl.Ed448.Arm.scalarReduce, Impl.Ed448.Arm.Shake.zeroState,
    Impl.Ed448.Arm.Shake.absorb, Impl.Ed448.Arm.Shake.pad, Impl.Ed448.Arm.Shake.squeeze,
    Impl.Ed448.Arm.Verify.hash, Impl.Ed448.Arm.Verify.body, Impl.Ed448.Arm.Verify.code,
    Impl.Ed448.Arm.Verify.equationCall, Impl.Ed448.Arm.Verify.equation, armStack_viaSlotAt,
    Impl.Ed448.Arm.root, Impl.Ed448.Arm.decode, Impl.Ed448.Arm.recBit, Impl.Ed448.Arm.vrecode,
    Impl.Ed448.Arm.vtableInit, Impl.Ed448.Arm.vtableStep, Impl.Ed448.Arm.vtable, Impl.Ed448.Arm.vaddIf,
    Impl.Ed448.Arm.vcombIf, Impl.Ed448.Arm.vdoubleAdd, Impl.Ed448.Arm.vstep, Impl.Ed448.Arm.vloop,
    Impl.Ed448.Arm.vbits, Impl.Ed448.Arm.vdouble, Impl.Ed448.Arm.vdecodeBody, Impl.Ed448.Arm.vdecode,
    Impl.Ed448.Arm.vcmp, Impl.Ed448.Arm.vfinish, Impl.Ed448.Arm.vbefore, Impl.Ed448.Arm.vafter,
    Impl.Ed448.Arm.verifyEquation, Impl.X448.Arm.fn, Impl.X448.Arm.subFn, Impl.X448.Arm.callFn,
    Impl.X448.Arm.Op.code, Impl.X448.Arm.ops, Impl.X448.Arm.sqn, Impl.Ed25519.Arm.Whole.callWith,
    Impl.Ed25519.Arm.Whole.wrap, armStack, a1, p1, q1,
    (Proof.X448.Arm.Scrub.ops_shape _ _).2.1, (Proof.X448.Arm.Scrub.mulFn_shape _).2.1,
    Nat.max_self, List.length_cons, List.length_nil]
  decide

/-- `vg_ed448_verify` calls indirectly only the field's multiplication, from
`vg_ed448_verify_equation`. -/
theorem verify_fns (u : Bool) :
    fnsCall (Impl.Ed448.Arm.Verify.code u) [Impl.X448.Arm.mulName u] [] = true := by
  obtain ⟨-, a2⟩ := absorb_codeOk
  obtain ⟨-, p2⟩ := pad_codeOk
  obtain ⟨-, q2⟩ := squeeze_codeOk
  have hr : noIcall Impl.Ed448.Arm.scalarReduce = true := by
    simp only [Impl.Ed448.Arm.scalarReduce, Impl.Ed448.Arm.reduce114, Impl.Ed448.Arm.byteStep, Impl.Ed448.Arm.stepCall, noIcall, Bool.and_self]
  simp only [fnsCall, Impl.Ed448.Arm.Verify.code, Impl.Ed448.Arm.Verify.body, Impl.Ed448.Arm.Verify.hash,
    Impl.Ed448.Arm.Verify.equationCall, Impl.Ed448.Arm.Shake.zeroState, Impl.Ed448.Arm.Shake.absorb,
    Impl.Ed448.Arm.Shake.pad, Impl.Ed448.Arm.Shake.squeeze, Impl.Ed25519.Arm.Whole.callWith,
    Impl.Ed25519.Arm.Whole.wrap, inames, inames_of_noIcall a2, inames_of_noIcall p2, inames_of_noIcall q2,
    inames_of_noIcall hr, List.nil_append, List.append_nil, List.all_eq_true, decide_eq_true_eq]
  intro m hm
  exact .inl (by
    rw [inames_viaSlotAt (Proof.Ed448.Arm.Verify.equation_icallFree (fv := u)) m hm]; exact List.mem_singleton_self _)

theorem publicKeyOut (cs : List (String × List (BitVec 64))) (fns : List String) (stack : Nat) :
    PostOut (Spec.Ed448.publicKeyContract ((abi.withConsts cs).withFns fns) stack) (Spec.Ed448.publicKeySig.retBits 32) :=
  postOut_of_local (leak := none) ((ScrubAbi.consts cs).withFns fns) fun
    | [out, _, _], m, m₁, m₂, r, _, hb, h => by
      simp only [Spec.Ed448.publicKeySig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Elem.size] at hb
      change @Curry.apply (Mem → Mem → BitVec _ → Prop) [_, _, _] _ _ _ m₁ r at h
      change @Curry.apply (Mem → Mem → BitVec _ → Prop) [_, _, _] _ _ _ m₂ r
      dsimp only [Curry.apply, ArgWord.ofRaw] at h ⊢
      rw [bytesAt_of hb.1 (Nat.le_refl 57)]
      exact h

theorem signCachedOut (cs : List (String × List (BitVec 64))) (fns : List String) (stack : Nat) :
    PostOut (Spec.Ed448.signCachedContract ((abi.withConsts cs).withFns fns) stack) (Spec.Ed448.signCachedSig.retBits 32) :=
  postOut_of_local (leak := none) ((ScrubAbi.consts cs).withFns fns) fun
    | [out, _, _, _, _, _, _, _], m, m₁, m₂, r, _, hb, h => by
      simp only [Spec.Ed448.signCachedSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Elem.size] at hb
      change @Curry.apply (Mem → Mem → BitVec _ → Prop) [_, _, _, _, _, _, _, _] _ _ _ m₁ r at h
      change @Curry.apply (Mem → Mem → BitVec _ → Prop) [_, _, _, _, _, _, _, _] _ _ _ m₂ r
      dsimp only [Curry.apply, ArgWord.ofRaw] at h ⊢
      rw [bytesAt_of hb.1 (Nat.le_refl 114)]
      exact h

theorem verifyOut (cs : List (String × List (BitVec 64))) (fns : List String) (stack : Nat) :
    PostOut (Spec.Ed448.verifyContract ((abi.withConsts cs).withFns fns) stack) (Spec.Ed448.verifySig.retBits 32) :=
  postOut_of_local (leak := some _) ((ScrubAbi.consts cs).withFns fns) fun
    | [_, _, _, _, _, _, _], m, m₁, m₂, r, _, _, h => by
      change @Curry.apply (Mem → Mem → BitVec _ → Prop) [_, _, _, _, _, _, _] _ _ _ m₁ r at h
      change @Curry.apply (Mem → Mem → BitVec _ → Prop) [_, _, _, _, _, _, _] _ _ _ m₂ r
      dsimp only [Curry.apply, ArgWord.ofRaw] at h ⊢
      exact h

end VG.Proof.Ed448.Arm.Scrub

namespace VG.Proof.Ed448.Arm.Fn

open VG VG.Arm VG.Arm.Scrub VG.Arm.Rec

/-- `vg_ed448_public_key`, with either multiplication of the field, whose address is public. -/
theorem publicKey (u : Bool) :
    VerifiedScrubbed target (Impl.Ed448.Arm.Fn.publicKey u)
      (Spec.Ed448.publicKeyContract ((abi.withConsts Impl.Ed448.Arm.combConsts).withFns [Impl.X448.Arm.mulName u]) (280 + 8)) 0 :=
  framedOf (K := fun n => Spec.Ed448.publicKeyContract ((abi.withConsts Impl.Ed448.Arm.combConsts).withFns [Impl.X448.Arm.mulName u]) n)
    (Proof.Ed448.publicKey_local _)
    (by change ∃ s, (Spec.Ed448.publicKeyContract (abi.withConsts Impl.Ed448.Arm.combConsts) (280 + 8)).pre s; arm_frame_sat)
    (hA := .fns' (.consts _ _ (by decide)) _ _)
    (hc := .of_fnsCall (Scrub.publicKey_stack u) (Scrub.publicKey_fns u) _) <|
  verifiedScrubbedAllFns (ts := []) (ScrubAbi.consts Impl.Ed448.Arm.combConsts) (PublicKey.publicKey_verified Proof.Ed448.baseComb_ok)
    (Scrub.publicKeyOut _ _ _) (Scrub.publicKey_stack u) Scrub.frameOk_280 (Scrub.publicKey_fns u) rfl

/-- `vg_ed448_sign_cached`, with either multiplication of the field, whose address is public. -/
theorem signCached (u : Bool) :
    VerifiedScrubbed target (Impl.Ed448.Arm.Fn.signCached u)
      (Spec.Ed448.signCachedContract ((abi.withConsts Impl.Ed448.Arm.combConsts).withFns [Impl.X448.Arm.mulName u]) (280 + 24)) 0 :=
  framedOf (K := fun n => Spec.Ed448.signCachedContract ((abi.withConsts Impl.Ed448.Arm.combConsts).withFns [Impl.X448.Arm.mulName u]) n)
    (Proof.Ed448.signCached_local _)
    (sat_grow (R := 304) (K := fun n => Spec.Ed448.signCachedContract (abi.withConsts Impl.Ed448.Arm.combConsts) n)
      (.consts _) ⟨_, SignCached.sign_sat, by decide⟩)
    (hA := .fns' (.consts _ _ (by decide)) _ _)
    (hc := .of_fnsCall (Scrub.signCached_stack u) (Scrub.signCached_fns u) _) <|
  verifiedScrubbedAllFns (ts := []) (ScrubAbi.consts Impl.Ed448.Arm.combConsts) (SignCached.signCached_verified Proof.Ed448.baseComb_ok)
    (Scrub.signCachedOut _ _ _) (Scrub.signCached_stack u) Scrub.frameOk_280 (Scrub.signCached_fns u) rfl

/-- `vg_ed448_verify`, with either multiplication of the field, whose address is public. -/
theorem verify (u : Bool) :
    VerifiedScrubbed target (Impl.Ed448.Arm.Fn.verify u)
      (Spec.Ed448.verifyContract ((abi.withConsts Impl.Ed448.Arm.combConsts).withFns [Impl.X448.Arm.mulName u]) (280 + 24)) 32 :=
  framedOf (K := fun n => Spec.Ed448.verifyContract ((abi.withConsts Impl.Ed448.Arm.combConsts).withFns [Impl.X448.Arm.mulName u]) n)
    (Proof.Ed448.verify_local _)
    (by change ∃ s, (Spec.Ed448.verifyContract (abi.withConsts Impl.Ed448.Arm.combConsts) (280 + 24)).pre s; arm_frame_sat)
    (hA := .fns' (.consts _ _ (by decide)) _ _)
    (hc := .of_fnsCall (Scrub.verify_stack u) (Scrub.verify_fns u) _) <|
  verifiedScrubbedAllFns (ts := []) (ScrubAbi.consts Impl.Ed448.Arm.combConsts)
    (Verify.verify_verified
      (Proof.Ed448.Arm.verifyEquation_ok Proof.Ed448.recover_ok Proof.Ed448.verifyEqComb_ok)
      (Proof.Ed448.Arm.verifyEquation_ct Proof.Ed448.recover_ok))
    (Scrub.verifyOut _ _ _) (Scrub.verify_stack u) Scrub.frameOk_280 (Scrub.verify_fns u) rfl

end VG.Proof.Ed448.Arm.Fn
