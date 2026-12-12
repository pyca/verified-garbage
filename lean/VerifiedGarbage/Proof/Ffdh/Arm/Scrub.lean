module

public import VerifiedGarbage.Proof.Ffdh.ParameterPublic
public import VerifiedGarbage.Proof.Framework.Arm.ScrubProved
public import VerifiedGarbage.Proof.Framework.Arm.ScrubFill
public import VerifiedGarbage.Proof.Ffdh.Arm.Backend
public import VerifiedGarbage.Proof.Ffdh.Arm.KeyInitVerified
public import VerifiedGarbage.Proof.Ffdh.Arm.ParameterInitVerified
public import VerifiedGarbage.Impl.Ffdh.Arm.Fn
public import VerifiedGarbage.Proof.Ffdh.Arm.SharedCheckPublicInstances
public import VerifiedGarbage.Proof.Ffdh.Arm.SharedCheckPrivateInstances
public import VerifiedGarbage.Proof.Ffdh.Arm.SharedCheckDomainInstances
public import VerifiedGarbage.Proof.Ffdh.Arm.SharedDeriveInstances
public import VerifiedGarbage.Proof.Ffdh.Arm.SharedExchangeInstances
public import VerifiedGarbage.Proof.Ffdh.Arm.CombPrecomputeVerified
public import VerifiedGarbage.Proof.Ffdh.Arm.CachedKeyInstances
public import VerifiedGarbage.Proof.Ffdh.Arm.KeySearch.Verified
public import VerifiedGarbage.Proof.Ffdh.Arm.ParameterSearch.Verified
public import VerifiedGarbage.Proof.Framework.Arm.SlotWrap
public import VerifiedGarbage.Proof.Framework.Arm.ScrubFns
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.Omega

/-!
# FFDH's functions on ARMv7, without secret residue

Each function as emitted (`Impl.Ffdh.Arm.Fn`) returns with the registers a
callee may change set to constants, and the stack its contract reserves
zeroed if it has frames; `Fn` below has the theorem of each, which its
registration binds.

The initializations have no frames (`Arm.Scrub.verifiedScrubbed`). What the
cleanup of the others needs of their code (`Arm.Scrub.scrubSideF`) is
`CodeOk` of it, and their postconditions read the memory on return only
within their buffers (`Arm.Scrub.PostOut`; `postOut_of_local_pre` where the
length a postcondition reads is one the precondition equates with the
buffer's).

The functions generic over the RSA Montgomery product (`MontBackend`)
prove it once for any implementation: their code with a stub in place of
the product (`holeStub 40`) is evaluated once (`lit_decide`), `fill_holes`
proves that the code with any implementation fills its holes (`FillB`),
from the `CodeOk` the implementation states of its own code
(`MontBackend.mulOk`), and the implementation's rewriting of its callers
keeps it (`MontBackend.callerOk`).

Some of them are a wrapper around a body shared by every product
(`Impl.Ffdh.Arm.Fn.shared`), which calls the product and its doubling by
their addresses in stack slots: its contract makes those addresses public
(`Arm.Scrub.verifiedScrubbedAllFns`), the body's code calls indirectly only
them (`Shared.fnsCall_shared`), and the wrapper's correctness needs its
contract to read memory only within its buffers (`Shared.cpLocal`).
-/

@[expose] public section

namespace VG.Proof.Ffdh.Arm.Scrub

open VG VG.Arm VG.Arm.Scrub VG.Arm.ScrubFill VG.Arm.FrameStack

theorem checkDomainOut :
    PostOut (Spec.Ffdh.checkDomainContract (abi.withConsts Impl.Ffdh.Arm.VettedGroups.tableConsts) 176)
      (Spec.Ffdh.checkDomainSig.retBits 32) :=
  postOut_of_local (ScrubAbi.consts _) fun vs m m₁ m₂ r hlen _ h => by
    iterate 5
      obtain ⟨_, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
      replace hlen := Nat.succ.inj hlen
    obtain rfl := List.eq_nil_of_length_eq_zero hlen
    exact h

theorem checkPrivateOut (fns : List String) (stack : Nat) :
    PostOut (Spec.Ffdh.checkPrivateContract (abi.withFns fns) stack) (Spec.Ffdh.checkPrivateSig.retBits 32) :=
  postOut_of_local (ScrubAbi.plain.withFns fns) fun vs m m₁ m₂ r hlen _ h => by
    iterate 9
      obtain ⟨_, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
      replace hlen := Nat.succ.inj hlen
    obtain rfl := List.eq_nil_of_length_eq_zero hlen
    exact h

/-! ## What the postconditions read -/
/-- `postOut_of_local`, for a postcondition that reads the memory on return
only within the buffers given the precondition (a buffer's length that the
precondition equates with another argument). -/
theorem postOut_of_local_pre {A : Abi isa} (hA : ScrubAbi A) {sig : Sig}
    {pre : Curry (sig.words A.ptrBits) (Mem → Prop)}
    {post : sig.Post A.ptrBits} {wa : Bool} {stack : Nat}
    {leak : Option (Curry (sig.words A.ptrBits) (Mem → List Nat))}
    (hl : ∀ vs m m₁ m₂ r, vs.length = (sig.words A.ptrBits).length →
      Curry.apply (sig.words A.ptrBits) pre vs m →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words A.ptrBits) post vs m m₁ r →
        Curry.apply (sig.words A.ptrBits) post vs m m₂ r) :
    PostOut (sig.contract A pre post wa stack leak) (sig.retBits A.ptrBits) := by
  intro s u u' hs hp hm hr
  simp only [Sig.contract] at hs hp ⊢
  revert hs hp
  cases hargs : A.args ((sig.words A.ptrBits).map (·.bits A.ptrBits)) with
  | none => intro hs; exact hs.elim
  | some vals =>
    intro hs hp
    simp only at hs hp ⊢
    obtain ⟨-, hrd, hwr, -, -, -, hpre⟩ := hs
    have hpre' : Curry.apply (sig.words A.ptrBits) pre (vals s) (A.mem s) := by
      cases hal : A.alignsBufs
      · simpa only [hal, Bool.cond_false] using hpre
      · simp only [hal, Bool.cond_true] at hpre; exact hpre.1
    rw [hA.ret, hA.mem, hA.mem] at hp ⊢
    rw [hA.mem] at hpre'
    rw [hr]
    refine hl (vals s) _ _ _ _ (by rw [hA.argsLen _ _ hargs s, List.length_map]) hpre'
      (fun b hb a ha => ?_) hp
    have hin : b.1 ∈ s.rd ++ s.wr := by
      cases hw : b.2
      · apply List.mem_append_left; apply hA.rdSub; rw [hrd]
        exact List.mem_map.mpr ⟨b, List.mem_filter.mpr ⟨List.mem_append_left _ (List.mem_append_left _ hb),
          by simp [hw]⟩, rfl⟩
      · apply List.mem_append_right; rw [← hA.wr, hwr]
        exact List.mem_map.mpr ⟨b, List.mem_filter.mpr ⟨List.mem_append_left _ (List.mem_append_left _ hb),
          hw⟩, rfl⟩
    exact (hm a ⟨b.1, hin, ha⟩).symm

/-- The byte `k` of a region of more than `k` bytes at `o`. -/
theorem contains_of {o : Addr} {k N : Nat} (hk : k < N) : Region.Contains ⟨o, N⟩ (o + BitVec.ofNat 64 k) 1 := by
  simp only [Region.Contains]
  rw [BitVec.add_comm o, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  have := Nat.mod_le k (2 ^ 64)
  omega_using [hk]

/-- The `n` octets at `o` read the memory only within `⟨o, N * 1⟩`, `n ≤ N`. -/
theorem bytesAt_of {m₁ m₂ : Mem} {o : Addr} {n N : Nat}
    (h : ∀ a, Region.Contains ⟨o, N * 1⟩ a 1 → m₁ a = m₂ a) (hn : n ≤ N) :
    Spec.Rsa.bytesAt m₂ o n = Spec.Rsa.bytesAt m₁ o n := by
  simp only [Spec.Rsa.bytesAt]
  refine List.map_congr_left fun i hi => ?_
  have := List.mem_range.mp hi
  exact (h _ (contains_of (by omega_using [this, hn]))).symm

/-- A 64-bit argument word's value at a narrower width is at most the word's. -/
theorem toNat_sw_le {w : Nat} (x : BitVec 64) : (x.setWidth w).toNat ≤ x.toNat := by
  rw [BitVec.toNat_setWidth]; exact Nat.mod_le _ _

/-- The `n` words at `o` read the memory only within `⟨o, N⟩`, `n * 8 ≤ N`. -/
theorem wordsAt_of {m₁ m₂ : Mem} {o : Addr} {n N : Nat}
    (h : ∀ a, Region.Contains ⟨o, N⟩ a 1 → m₁ a = m₂ a) (hN : n * 8 ≤ N := by omega) :
    Spec.Rsa.wordsAt m₂ o n = Spec.Rsa.wordsAt m₁ o n :=
  List.map_congr_left fun i hi => Mem.readW_congr fun t ht => by
    have := List.mem_range.mp hi
    rw [Offset.add_add]
    exact (h _ (contains_of (by simp only [Nat.reduceDiv] at ht; omega_using [hN, ht, this]))).symm

theorem written_of {m₁ m₂ : Mem} {o : Addr} {n : Nat} {r : BitVec 32} {v : Option (List Byte)}
    (e : Spec.Rsa.bytesAt m₂ o n = Spec.Rsa.bytesAt m₁ o n) (h : Spec.Rsa.written m₁ o n r v) :
    Spec.Rsa.written m₂ o n r v := by
  cases v <;> simpa only [Spec.Rsa.written, e] using h

theorem checkPublicOut (fns : List String) (stack : Nat) :
    PostOut (Spec.Ffdh.checkPublicContract (abi.withFns fns) stack) (Spec.Ffdh.checkPublicSig.retBits 32) :=
  postOut_of_local (ScrubAbi.plain.withFns fns) fun vs m m₁ m₂ r hlen _ h => by
    iterate 7
      obtain ⟨_, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
      replace hlen := Nat.succ.inj hlen
    obtain rfl := List.eq_nil_of_length_eq_zero hlen
    exact h

theorem exchangeOut (fns : List String) (stack : Nat) :
    PostOut (Spec.Ffdh.exchangeContract (abi.withFns fns) stack) (Spec.Ffdh.exchangeSig.retBits 32) :=
  postOut_of_local (ScrubAbi.plain.withFns fns) fun vs m m₁ m₂ r hlen hb h => by
    obtain ⟨out, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one (n := 10) hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨outLen, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    iterate 9
      obtain ⟨_, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
      replace hlen := Nat.succ.inj hlen
    obtain rfl := List.eq_nil_of_length_eq_zero hlen
    simp only [Spec.Ffdh.exchangeSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, Elem.size] at hb
    have e := bytesAt_of hb.1 (toNat_sw_le (w := (abi.withFns fns).ptrBits) outLen)
    change @Curry.apply (Mem → Mem → BitVec (Spec.Ffdh.exchangeSig.retBits 32) → Prop) [_, _, _, _, _, _, _, _, _, _, _] _ _ _ m₁ r at h
    change @Curry.apply (Mem → Mem → BitVec (Spec.Ffdh.exchangeSig.retBits 32) → Prop) [_, _, _, _, _, _, _, _, _, _, _] _ _ _ m₂ r
    dsimp only [Curry.apply, ArgWord.ofRaw] at h ⊢
    exact fun hd hp => written_of e (h hd hp)

theorem derivePublicOut (fns : List String) (stack : Nat) :
    PostOut (Spec.Ffdh.derivePublicContract (abi.withFns fns) stack) (Spec.Ffdh.derivePublicSig.retBits 32) :=
  postOut_of_local_pre (ScrubAbi.plain.withFns fns) fun vs m m₁ m₂ r hlen hp hb h => by
    obtain ⟨y, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one (n := 8) hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨yLen, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    iterate 2
      obtain ⟨_, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
      replace hlen := Nat.succ.inj hlen
    obtain ⟨pLen, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    iterate 4
      obtain ⟨_, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
      replace hlen := Nat.succ.inj hlen
    obtain rfl := List.eq_nil_of_length_eq_zero hlen
    simp only [Spec.Ffdh.derivePublicSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, Elem.size] at hb
    change @Curry.apply (Mem → Prop) [_, _, _, _, _, _, _, _, _] _ _ m at hp
    change @Curry.apply (Mem → Mem → BitVec (Spec.Ffdh.derivePublicSig.retBits 32) → Prop) [_, _, _, _, _, _, _, _, _] _ _ _ m₁ r at h
    change @Curry.apply (Mem → Mem → BitVec (Spec.Ffdh.derivePublicSig.retBits 32) → Prop) [_, _, _, _, _, _, _, _, _] _ _ _ m₂ r
    dsimp only [Curry.apply, ArgWord.ofRaw] at hp h ⊢
    rw [bytesAt_of hb.1 (by rw [← hp.2.2.1]; exact toNat_sw_le yLen)]
    exact h

theorem generationPrecomputeOut :
    PostOut (Spec.Ffdh.generationPrecomputeContract (abi.withConsts Impl.Ffdh.Arm.VettedGroups.tableConsts) 176)
      (Spec.Ffdh.generationPrecomputeSig.retBits 32) :=
  postOut_of_local (ScrubAbi.consts _) fun vs m m₁ m₂ r hlen hb h => by
    obtain ⟨ctx, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one (n := 6) hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨ctxLen, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    iterate 5
      obtain ⟨_, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
      replace hlen := Nat.succ.inj hlen
    obtain rfl := List.eq_nil_of_length_eq_zero hlen
    simp only [Spec.Ffdh.generationPrecomputeSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, Elem.size] at hb
    change @Curry.apply (Mem → Mem → BitVec (Spec.Ffdh.generationPrecomputeSig.retBits 32) → Prop) [_, _, _, _, _, _, _] _ _ _ m₁ r at h
    change @Curry.apply (Mem → Mem → BitVec (Spec.Ffdh.generationPrecomputeSig.retBits 32) → Prop) [_, _, _, _, _, _, _] _ _ _ m₂ r
    dsimp only [Curry.apply, ArgWord.ofRaw] at h ⊢
    rw [wordsAt_of (n := (BitVec.setWidth _ ctxLen).toNat) hb.1 (Nat.mul_le_mul_right 8 (toNat_sw_le ctxLen))]
    exact h

theorem cachedKeySearchOut :
    PostOut (Spec.Ffdh.cachedKeySearchContract abi 240) (Spec.Ffdh.cachedKeySearchSig.retBits 32) :=
  postOut_of_local_pre ScrubAbi.plain fun vs m m₁ m₂ r hlen hp hb h => by
    obtain ⟨x, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one (n := 14) hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨xLen, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨y, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨yLen, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨used, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    iterate 7
      obtain ⟨_, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
      replace hlen := Nat.succ.inj hlen
    obtain ⟨state, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    iterate 2
      obtain ⟨_, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
      replace hlen := Nat.succ.inj hlen
    obtain rfl := List.eq_nil_of_length_eq_zero hlen
    simp only [Spec.Ffdh.cachedKeySearchSig, Spec.Ffdh.keySearchSig, List.cons_append, List.nil_append,
      Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Elem.size] at hb
    change @Curry.apply (Mem → Prop) [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _] _ _ m at hp
    change @Curry.apply (Mem → Mem → BitVec (Spec.Ffdh.cachedKeySearchSig.retBits 32) → Prop) [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _] _ _ _ m₁ r at h
    change @Curry.apply (Mem → Mem → BitVec (Spec.Ffdh.cachedKeySearchSig.retBits 32) → Prop) [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _] _ _ _ m₂ r
    dsimp only [Curry.apply, ArgWord.ofRaw] at hp h ⊢
    rw [bytesAt_of hb.1 (by rw [← hp.2.2.1]; exact toNat_sw_le xLen),
      bytesAt_of hb.2.1 (by rw [← hp.2.2.2.1]; exact toNat_sw_le yLen),
      wordsAt_of hb.2.2.2.2.2.2.1, wordsAt_of hb.2.2.1]
    exact h

theorem sievedParameterSearchOut :
    PostOut ParameterSearch.searchContract (Spec.Ffdh.parameterSearchSig.retBits 32) :=
  postOut_of_local (ScrubAbi.consts _) fun vs m m₁ m₂ r hlen hb h => by
    obtain ⟨out, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one (n := 9) hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨outLen, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    iterate 8
      obtain ⟨_, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
      replace hlen := Nat.succ.inj hlen
    obtain rfl := List.eq_nil_of_length_eq_zero hlen
    simp only [Spec.Ffdh.parameterSearchSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, Elem.size] at hb
    change @Curry.apply (Mem → Mem → BitVec (Spec.Ffdh.parameterSearchSig.retBits 32) → Prop) [_, _, _, _, _, _, _, _, _, _] _ _ _ m₁ r at h
    change @Curry.apply (Mem → Mem → BitVec (Spec.Ffdh.parameterSearchSig.retBits 32) → Prop) [_, _, _, _, _, _, _, _, _, _] _ _ _ m₂ r
    dsimp only [Curry.apply, ArgWord.ofRaw] at h ⊢
    rw [bytesAt_of hb.1 (toNat_sw_le (w := ParameterSearch.searchAbi.ptrBits) outLen), wordsAt_of hb.2.1, wordsAt_of hb.2.2.2.2]
    exact h

/-! ## `CodeOk` of the functions generic over the Montgomery product -/

open VG.Arm.FrameStack VG.Impl.Bignum.Arm VG.Proof.Bignum.Arm

theorem checkPublicStub : CodeOk (Impl.Ffdh.Arm.SharedCheckPublic.code (MontCall.op "" (holeStub 40)) (MontCall.op "" (holeStub 40) 4 7 4)) 176 := by
  lit_decide

theorem checkPublicOk (b : MontBackend) : CodeOk (SharedCheckPublic.calledCode b) 176 :=
  b.callerOk _ _ ((show FillB _ (SharedCheckPublic.code b) by have := b.mulOk; have := b.dblOk; fill_holes).codeOk checkPublicStub)

theorem checkDomainStub :
    CodeOk (Impl.Ffdh.Arm.SharedCheckDomain.code (MontCall.op "" (holeStub 40)) (MontCall.op "" (holeStub 40) 4 7 4)) 176 := by
  lit_decide

theorem checkDomainOk (b : MontBackend) : CodeOk (SharedCheckDomain.calledCode b) 176 :=
  b.callerOk _ _ ((show FillB _ (SharedCheckDomain.code b) by have := b.mulOk; have := b.dblOk; fill_holes).codeOk checkDomainStub)

theorem checkPrivateStub :
    CodeOk (Impl.Ffdh.Arm.SharedCheckPrivate.code (MontCall.op "" (holeStub 40)) (MontCall.op "" (holeStub 40) 4 7 4)) 176 := by
  lit_decide

theorem checkPrivateOk (b : MontBackend) : CodeOk (SharedCheckPrivate.calledCode b) 176 :=
  b.callerOk _ _ ((show FillB _ (SharedCheckPrivate.code b) by have := b.mulOk; have := b.dblOk; fill_holes).codeOk checkPrivateStub)

theorem deriveStub : CodeOk (Impl.Ffdh.Arm.SharedDerive.code (MontCall.op "" (holeStub 40)) (MontCall.op "" (holeStub 40) 4 7 4)) 176 := by
  lit_decide

theorem deriveOk (b : MontBackend) : CodeOk (SharedDerive.calledCode b) 176 :=
  b.callerOk _ _ ((show FillB _ (SharedDerive.code b) by have := b.mulOk; have := b.dblOk; fill_holes).codeOk deriveStub)

theorem exchangeStub : CodeOk (Impl.Ffdh.Arm.SharedExchange.code (MontCall.op "" (holeStub 40)) (MontCall.op "" (holeStub 40) 4 7 4)) 176 := by
  lit_decide

theorem exchangeOk (b : MontBackend) : CodeOk (SharedExchange.calledCode b) 176 :=
  b.callerOk _ _ ((show FillB _ (SharedExchange.code b) by have := b.mulOk; have := b.dblOk; fill_holes).codeOk exchangeStub)

theorem precomputeStub :
    CodeOk (Impl.Ffdh.Arm.CombPrecompute.code (MontCall.op "" (holeStub 40)) (MontCall.op "" (holeStub 40) 4 7 4)
      VettedBound.code) 176 := by
  lit_decide

theorem precomputeOk (b : MontBackend) : CodeOk (combPrecomputeCalledCode b) 176 :=
  b.callerOk _ _ ((show FillB _ (Impl.Ffdh.Arm.CombPrecompute.code (MontCall.op b.name b.mul) b.dbl VettedBound.code)
    by have := b.mulOk; have := b.dblOk; fill_holes).codeOk precomputeStub)

theorem cachedAttemptStub : CodeOk (Impl.Ffdh.Arm.CachedKeyGenerate.code CachedKeyGenerate.prepare
    CachedKeyGenerate.sample
    (Impl.Ffdh.Arm.KeyGenerate.tail (Impl.Ffdh.Arm.CachedPower.code (MontCall.op "" (holeStub 40))))) 176 := by
  lit_decide

/-- The cached key-generation attempt, which `vg_ffdh_generate_key_search_cached` calls. -/
theorem cachedAttemptOk (b : MontBackend) : CodeOk (CachedKeyGenerate.native b) 176 :=
  b.callerOk _ _ ((show FillB _ (CachedKeyGenerate.code b) by have := b.mulOk; fill_holes).codeOk cachedAttemptStub)

theorem cachedSearchStub :
    CodeOk (Impl.Ffdh.Arm.KeySearch.codeFor GenerationPolicy.cached.cachedContext (.call "" (holeStub 176))) 240 := by
  lit_decide

theorem cachedSearchOk (b : MontBackend) : CodeOk (KeySearch.calledCode (CachedKeyGenerate.backend b)) 240 :=
  (show FillB _ (KeySearch.calledCode (CachedKeyGenerate.backend b)) by
    have : CodeOk (CachedKeyGenerate.backend b).generateKey 176 := cachedAttemptOk b
    fill_holes).codeOk cachedSearchStub

/-! ## `CodeOk` of the parameter search, generic over the Miller–Rabin round -/

open VG.Proof.MillerRabin.Arm in
/-- What the cleanup needs of a round: its `stack` and `icallFree`, which
each implementation states of its own code. -/
theorem roundOk (v : RoundImpl) : CodeOk v.code 104 := ⟨v.stack, v.icallFree⟩

theorem candidateStub :
    CodeOk (Impl.Ffdh.Arm.ParameterCandidate.code (MontCall.op "" (holeStub 40)) "" (holeStub 104)) 232 := by
  lit_decide

open VG.Proof.MillerRabin.Arm in
/-- The sieved candidate, which `vg_ffdh_generate_parameters` calls, with the
round `v` and the Montgomery product `b`. -/
theorem candidateOk (v : RoundImpl) (b : MontBackend) : CodeOk (parameterBackend v b).candidate 232 :=
  b.callerOk _ _ ((show FillB _ (Impl.Ffdh.Arm.ParameterCandidate.code (MontCall.op b.name b.mul) v.name v.code) by
    have := roundOk v; have := b.mulOk; fill_holes).codeOk candidateStub)

theorem parameterSearchStub : CodeOk (Impl.Ffdh.Arm.ParameterSearch.code (.call "" (holeStub 232))) 280 := by
  lit_decide

open VG.Proof.MillerRabin.Arm in
theorem parameterSearchOk (v : RoundImpl) (b : MontBackend) :
    CodeOk (Impl.Ffdh.Arm.ParameterSearch.code
      (.call (parameterBackend v b).candidateName (parameterBackend v b).candidate)) 280 :=
  (show FillB _ (Impl.Ffdh.Arm.ParameterSearch.code
      (.call (parameterBackend v b).candidateName (parameterBackend v b).candidate)) by
    have := candidateOk v b; fill_holes).codeOk parameterSearchStub

theorem frameOk_176 : FrameOk 176 := by decide

theorem frameOk_240 : FrameOk 240 := by decide

theorem frameOk_280 : FrameOk 280 := by decide

end VG.Proof.Ffdh.Arm.Scrub

namespace VG.Proof.Ffdh.Arm.Shared

open VG VG.Arm VG.Arm.Scrub VG.Arm.FrameStack
open VG.Proof.Bignum.Arm (MontBackend)
open VG.Spec.Rsa (bytesAt os2ip)

/-- The functions a body shared by every RSA Montgomery product calls by
their slots: the product `b` and its doubling. -/
def fns (b : MontBackend) : List String := [b.name, b.dblName]

theorem wB_fns (k : Nat) (b : MontBackend) : Proof.Arm.SlotWrap.wB k (fns b) = Impl.Arm.wrapBytes k + 8 := by
  simp only [Proof.Arm.SlotWrap.wB, Impl.Arm.slotBytes, fns, List.length_cons, List.length_nil]

theorem icallFree_of_noIcall : ∀ (c : Prog isa), noIcall c = true → VG.Proof.Arm.Code.icallFree c = true
  | .block _, _ => rfl
  | .seq a b, h => by
    simp only [noIcall, Bool.and_eq_true] at h
    simp only [VG.Proof.Arm.Code.icallFree, icallFree_of_noIcall a h.1, icallFree_of_noIcall b h.2, Bool.and_self]
  | .ite _ a b, h => by
    simp only [noIcall, Bool.and_eq_true] at h
    simp only [VG.Proof.Arm.Code.icallFree, icallFree_of_noIcall a h.1, icallFree_of_noIcall b h.2, Bool.and_self]
  | .loop b _, h => icallFree_of_noIcall b h
  | .call _ b, h => icallFree_of_noIcall b h
  | .frame _ b _, h => icallFree_of_noIcall b h
  | .icall .., h => by simp only [noIcall, Bool.false_eq_true] at h

/-- Code without indirect calls, made to call the functions `ns` names by
their slots, calls indirectly only them. -/
theorem inames_viaSlotsAt : ∀ (c : Prog isa) (ns : List (String × Nat)), VG.Proof.Arm.Code.icallFree c = true →
    ∀ m ∈ inames (Impl.Arm.Code.viaSlotsAt ns c), m ∈ ns.map Prod.fst
  | .block _, _, _, m, hm => by cases hm
  | .seq a b, ns, hc, m, hm => by
    simp only [VG.Proof.Arm.Code.icallFree, Bool.and_eq_true] at hc
    simp only [Impl.Arm.Code.viaSlotsAt, inames, List.mem_append] at hm
    exact hm.elim (inames_viaSlotsAt a ns hc.1 m) (inames_viaSlotsAt b ns hc.2 m)
  | .ite _ a b, ns, hc, m, hm => by
    simp only [VG.Proof.Arm.Code.icallFree, Bool.and_eq_true] at hc
    simp only [Impl.Arm.Code.viaSlotsAt, inames, List.mem_append] at hm
    exact hm.elim (inames_viaSlotsAt a ns hc.1 m) (inames_viaSlotsAt b ns hc.2 m)
  | .loop b _, ns, hc, m, hm => inames_viaSlotsAt b ns hc m hm
  | .frame i b _, ns, hc, m, hm => by
    have := inames_viaSlotsAt b (Impl.Arm.shiftSlots (Impl.Arm.frameBytes i) ns) hc m hm
    simpa only [Impl.Arm.shiftSlots, List.map_map, Function.comp_def] using this
  | .call m' b, ns, hc, m, hm => by
    cases hl : ns.lookup m' with
    | some off =>
      rw [VG.Proof.Arm.viaSlotsAt_call_some hl] at hm
      simp only [Impl.Arm.callSlot, Impl.Arm.callReg, Code.icalls, inames, List.append_nil, List.nil_append,
        List.mem_cons] at hm
      rcases hm with rfl | hm
      · exact List.mem_map_of_mem (f := Prod.fst) (VG.Proof.Arm.mem_of_lookup hl)
      · exact inames_viaSlotsAt b ns hc m hm
    | none =>
      rw [VG.Proof.Arm.viaSlotsAt_call_none hl] at hm
      exact inames_viaSlotsAt b ns hc m hm
  | .icall .., _, hc, _, _ => by simp only [VG.Proof.Arm.Code.icallFree, Bool.false_eq_true] at hc

/-- The wrapper around a body made to call the functions `ns` by their
slots calls indirectly only them. -/
theorem fnsCall_shared {k : Nat} {ns : List String} {bodyN : String} {c : Prog isa}
    (hc : VG.Proof.Arm.Code.icallFree c = true) :
    fnsCall (Impl.Ffdh.Arm.Fn.shared k ns bodyN c) ns [] = true := by
  simp only [fnsCall, List.all_eq_true, decide_eq_true_eq]
  intro m hm
  simp only [Impl.Ffdh.Arm.Fn.shared, Impl.Arm.slotWrap, inames, List.nil_append, List.append_nil] at hm
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (inames_viaSlotsAt _ _ hc m hm)
  exact .inl (VG.Proof.Arm.SlotWrap.wrapSlots_fst hp)

theorem armStack_shared (k : Nat) (ns : List String) (bodyN : String) (c : Prog isa) :
    armStack (Impl.Ffdh.Arm.Fn.shared k ns bodyN c) = armStack c + VG.Proof.Arm.SlotWrap.wB k ns + 8 := by
  rw [Impl.Ffdh.Arm.Fn.shared, VG.Proof.Arm.SlotWrap.armStack_slotWrap, VG.Proof.Arm.armStack_viaSlotsAt]

/-- Code verified against a contract is verified against it with the
addresses of functions public. -/
theorem verified_withFns {sig : Sig} {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)}
    {post : sig.Post abi.ptrBits} {wa : Bool} {stack : Nat}
    {leak : Option (Curry (sig.words abi.ptrBits) (Mem → List Nat))} {x : String} {xs : List String}
    {c : Prog isa} (hv : Verified target c (sig.contract abi pre post wa stack leak)) :
    Verified target c (sig.contract (abi.withFns (x :: xs)) pre post wa stack leak) := by
  refine ⟨hv.1, fun s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hp e₁ e₂ => hv.2.1 s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ ?_ e₁ e₂, hv.2.2⟩
  revert hp
  simp only [Sig.contract, Abi.withFns]
  split
  · exact False.elim
  · cases leak with
    | none => exact fun ⟨⟨a, _⟩, b, c⟩ => ⟨a, b, c⟩
    | some f => exact fun ⟨⟨⟨a, _⟩, l⟩, b, c⟩ => ⟨⟨a, l⟩, b, c⟩

/-- A slice's bytes, of a length the contract reads at 32 bits, where two
memories agree on its buffer. -/
theorem agree_bytes {m m' : Mem} {o : Addr} {x : BitVec 64}
    (h : ∀ a, Region.Contains ⟨o, x.toNat * 1⟩ a 1 → m a = m' a) :
    bytesAt m' o (x.setWidth 32).toNat = bytesAt m o (x.setWidth 32).toNat :=
  Scrub.bytesAt_of h (Scrub.toNat_sw_le x)

/-- A body of every product `b`, verified with 176 bytes of stack, in its
wrapper. -/
theorem wrapped {sig : Sig} {pre : Curry (sig.words 32) (Mem → Prop)} {post : sig.Post 32}
    {leak : Option (Curry (sig.words 32) (Mem → List Nat))} {k stack : Nat} {bodyN : String} {c : Prog isa}
    (b : MontBackend)
    (hw : Proof.Arm.SlotWrap.WrapOkS (abi.withFns (fns b)) sig b.name (fns b) pre post leak k 176)
    (hv : Verified target c (sig.contract abi pre post true 176 leak)) (hok : CodeOk c 176)
    (hs : 176 + (8 + (Impl.Arm.wrapBytes k + 8)) = stack) (hfit : stack < 4096)
    (sat : ∃ s, (sig.contract abi pre post true stack leak).pre s) :
    Verified target (Impl.Ffdh.Arm.Fn.shared k (fns b) bodyN c)
      (sig.contract (abi.withFns (fns b)) pre post true stack leak) := by
  have h := Proof.Arm.SlotWrap.slotsWrap_verified (bodyN := bodyN) hw
    (verified_withFns (x := b.name) (xs := [b.dblName]) hv) (icallFree_of_noIcall _ hok.2) hok.1
    (by rw [wB_fns]; omega) (by rw [wB_fns, hs]; exact sat)
  rw [wB_fns, hs] at h
  exact h

/-- A body of every product `b` in its wrapper, with its cleanup. -/
theorem scrubbed {sig : Sig} {pre : Curry (sig.words 32) (Mem → Prop)} {post : sig.Post 32}
    {leak : Option (Curry (sig.words 32) (Mem → List Nat))} {k stack : Nat} {bodyN : String} {c : Prog isa}
    (b : MontBackend)
    (hv : Verified target (Impl.Ffdh.Arm.Fn.shared k (fns b) bodyN c)
      (sig.contract (abi.withFns (fns b)) pre post true stack leak))
    (hpost : PostOut (sig.contract (abi.withFns (fns b)) pre post true stack leak) 32)
    (hok : CodeOk c 176) (hs : 176 + (8 + (Impl.Arm.wrapBytes k + 8)) = stack) (hn : FrameOk stack)
    (e : 32 = sig.retBits 32) :
    VerifiedScrubbed target (VG.Impl.Scrub.Arm.scrubAll 32 stack (Impl.Ffdh.Arm.Fn.shared k (fns b) bodyN c))
      (sig.contract (abi.withFns (fns b)) pre post true stack leak) 32 :=
  verifiedScrubbedAllFns (A := abi) (fns := fns b) (ts := []) ScrubAbi.plain hv hpost
    (by rw [armStack_shared, wB_fns]; have := hok.1; omega) hn (fnsCall_shared (icallFree_of_noIcall _ hok.2)) e

/-- The buffers of `sig`'s arguments agree, each on its own. -/
theorem agree_bufs {sig : Sig} {m m' : Mem} {vs : List (BitVec 64)}
    (h : Proof.Arm.SigWrap.Agree ((Sig.bufs sig.params vs).map (·.1)) m m') {b : Region × Bool}
    (hb : b ∈ Sig.bufs sig.params vs) : ∀ a, b.1.Contains a 1 → m a = m' a :=
  h b.1 (List.mem_map_of_mem hb)

/-! ## `vg_ffdh_check_private` -/

def cpPre (pb : Nat) : Curry (Spec.Ffdh.checkPrivateSig.words pb) (Mem → Prop) :=
  fun _domain domainLen pLen _y yLen _x xLen _scratch scratchLen _ =>
    Spec.Ffdh.pLenValid pLen.toNat ∧ Spec.Ffdh.domainLenValid pLen.toNat domainLen.toNat ∧
      yLen.toNat = pLen.toNat ∧ 1 ≤ xLen.toNat ∧ xLen.toNat ≤ pLen.toNat ∧
      Spec.Rsa.scratchWords pLen.toNat ≤ scratchLen.toNat

def cpPost (pb : Nat) : Spec.Ffdh.checkPrivateSig.Post pb :=
  fun domain domainLen pLen y yLen x xLen _scratch _scratchLen m _m' r =>
    let dom := bytesAt m domain domainLen.toNat
    Spec.Ffdh.domainValid pLen.toNat dom →
      r.toNat = Spec.Ffdh.privateStatus (Spec.Ffdh.domainOf pLen.toNat dom) (os2ip (bytesAt m y yLen.toNat))
        (os2ip (bytesAt m x xLen.toNat))

def cpLeak (pb : Nat) : Curry (Spec.Ffdh.checkPrivateSig.words pb) (Mem → List Nat) :=
  fun domain domainLen pLen y yLen x xLen _scratch _scratchLen m =>
    let dom := bytesAt m domain domainLen.toNat
    let yB := bytesAt m y yLen.toNat
    dom.map (·.toNat) ++ yB.map (·.toNat) ++
      [Spec.Ffdh.privateStatus (Spec.Ffdh.domainOf pLen.toNat dom) (os2ip yB) (os2ip (bytesAt m x xLen.toNat))]

/-- What `vg_ffdh_check_private`'s contract reads of memory, it reads in the buffers. -/
theorem cpLocal : Proof.Arm.SigWrap.SigLocal 32 Spec.Ffdh.checkPrivateSig (cpPre 32) (cpPost 32)
    (some (cpLeak 32)) where
  lists m m' vs := Proof.Arm.SigWrap.lists_indep _ _ _ _ _ rfl
  descs vs := Proof.Arm.SigWrap.descs_nil' _ _ _ rfl
  preIn
    | [_, _, _, _, _, _, _, _, _], _, _, _, _, h => h
  postIn
    | [d, dL, pL, y, yL, x, xL, sc, scL], m, m', _, _, _, ha, _, h => by
      have hb := fun b hb => Proof.Arm.SigWrap.Agree.buf ha (b := b) hb
      simp only [Spec.Ffdh.checkPrivateSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Elem.size] at hb
      obtain ⟨bD, bY, bX, -⟩ := hb
      change @Curry.apply (Mem → Mem → BitVec _ → Prop) [_, _, _, _, _, _, _, _, _] _ _ _ _ _ at h
      change @Curry.apply (Mem → Mem → BitVec _ → Prop) [_, _, _, _, _, _, _, _, _] _ _ _ _ _
      dsimp only [Curry.apply, ArgWord.ofRaw, cpPost] at h ⊢
      simp only [agree_bytes bD, agree_bytes bY, agree_bytes bX]
      exact h
  postOut
    | [_, _, _, _, _, _, _, _, _], _, _, _, _, _, _, _, h => h
  leak f hf
    | [d, dL, pL, y, yL, x, xL, sc, scL], m, m', _, ha, _ => by
      cases hf
      have hb := fun b hb => Proof.Arm.SigWrap.Agree.buf ha (b := b) hb
      simp only [Spec.Ffdh.checkPrivateSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Elem.size] at hb
      obtain ⟨bD, bY, bX, -⟩ := hb
      change @Curry.apply (Mem → List Nat) [_, _, _, _, _, _, _, _, _] _ _ _ = _
      change _ = @Curry.apply (Mem → List Nat) [_, _, _, _, _, _, _, _, _] _ _ _
      dsimp only [Curry.apply, ArgWord.ofRaw, cpLeak]
      simp only [agree_bytes bD, agree_bytes bY, agree_bytes bX]

theorem cpWrapOk (b : MontBackend) :
    Proof.Arm.SlotWrap.WrapOkS (abi.withFns (fns b)) Spec.Ffdh.checkPrivateSig b.name (fns b) (cpPre 32)
      (cpPost 32) (some (cpLeak 32)) 5 176 where
  abi := Proof.Arm.SigWrap.WrapAbi.withFns (List.mem_cons_self ..) _
  loc := cpLocal
  all := (by decide : (Proof.Arm.SigWrap.widthsOf 32 Spec.Ffdh.checkPrivateSig).all (fun w => w = 32 ∨ w = 64) = true)
  tk := (by decide : Proof.Arm.SigWrap.total (Proof.Arm.SigWrap.widthsOf 32 Spec.Ffdh.checkPrivateSig) = 4 * 5)
  k0 := by decide
  kb := by rw [wB_fns]; decide
  enc := by rw [wB_fns]; decide
  st0 := by decide
  core := Proof.Arm.SlotWrap.core_withFns fun _ h => h

private def privateSat : State where
  gpr r := match r with | .r0 => 0x1000 | .r1 => 128 | .r2 => 64 | .r3 => 0x2000 | _ => 0
  sp := 0x8000
  n := false
  z := false
  c := false
  v := false
  mem a := if a = 0x8000 then 64 else if a = 0x8005 then 0x21 else if a = 0x8008 then 1 else
    if a = 0x800d then 0x30 else if a = 0x8010 then 0x20 else if a = 0x8011 then 4 else 0
  rd := [⟨0x1000, 128⟩, ⟨0x2000, 64⟩, ⟨0x2100, 1⟩, ⟨0x8000, 20⟩]
  wr := [⟨0x3000, 8448⟩]

theorem checkPrivate_sat : ∃ s, (Spec.Ffdh.checkPrivateContract abi 216).pre s := by
  sig_implies_sat [Spec.Ffdh.checkPrivateContract, Spec.Ffdh.checkPrivateSig, Spec.Ffdh.pLenValid, Spec.Ffdh.domainLenValid, abi, argRegs, reduceClassify, Loc.val, State.addr]
    [privateSat, stackArg, stackArgAddr, Mem.readW, Mem.read, Spec.Rsa.scratchWords] using privateSat

/-! ## `vg_ffdh_check_public` -/

def pubPre (pb : Nat) : Curry (Spec.Ffdh.checkPublicSig.words pb) (Mem → Prop) :=
  fun _domain domainLen pLen _y yLen _scratch scratchLen _ =>
    Spec.Ffdh.pLenValid pLen.toNat ∧ Spec.Ffdh.domainLenValid pLen.toNat domainLen.toNat ∧
      yLen.toNat = pLen.toNat ∧ Spec.Rsa.scratchWords pLen.toNat ≤ scratchLen.toNat

def pubPost (pb : Nat) : Spec.Ffdh.checkPublicSig.Post pb :=
  fun domain domainLen pLen y yLen _scratch _scratchLen m _m' r =>
    let dom := bytesAt m domain domainLen.toNat
    Spec.Ffdh.domainValid pLen.toNat dom →
      r.toNat = if Spec.Ffdh.publicValid ⟨Spec.Ffdh.domainOf pLen.toNat dom, os2ip (bytesAt m y yLen.toNat)⟩
        then 1 else 0

def pubLeak (pb : Nat) : Curry (Spec.Ffdh.checkPublicSig.words pb) (Mem → List Nat) :=
  fun domain domainLen _pLen y yLen _scratch _scratchLen m =>
    (bytesAt m domain domainLen.toNat).map (·.toNat) ++ (bytesAt m y yLen.toNat).map (·.toNat)

theorem pubLocal : Proof.Arm.SigWrap.SigLocal 32 Spec.Ffdh.checkPublicSig (pubPre 32) (pubPost 32)
    (some (pubLeak 32)) where
  lists m m' vs := Proof.Arm.SigWrap.lists_indep _ _ _ _ _ rfl
  descs vs := Proof.Arm.SigWrap.descs_nil' _ _ _ rfl
  preIn
    | [_, _, _, _, _, _, _], _, _, _, _, h => h
  postIn
    | [d, dL, pL, y, yL, sc, scL], m, m', _, _, _, ha, _, h => by
      have hb := fun b hb => Proof.Arm.SigWrap.Agree.buf ha (b := b) hb
      simp only [Spec.Ffdh.checkPublicSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Elem.size] at hb
      obtain ⟨bD, bY, -⟩ := hb
      change @Curry.apply (Mem → Mem → BitVec _ → Prop) [_, _, _, _, _, _, _] _ _ _ _ _ at h
      change @Curry.apply (Mem → Mem → BitVec _ → Prop) [_, _, _, _, _, _, _] _ _ _ _ _
      dsimp only [Curry.apply, ArgWord.ofRaw, pubPost] at h ⊢
      simp only [agree_bytes bD, agree_bytes bY]
      exact h
  postOut
    | [_, _, _, _, _, _, _], _, _, _, _, _, _, _, h => h
  leak f hf
    | [d, dL, pL, y, yL, sc, scL], m, m', _, ha, _ => by
      cases hf
      have hb := fun b hb => Proof.Arm.SigWrap.Agree.buf ha (b := b) hb
      simp only [Spec.Ffdh.checkPublicSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Elem.size] at hb
      obtain ⟨bD, bY, -⟩ := hb
      change @Curry.apply (Mem → List Nat) [_, _, _, _, _, _, _] _ _ _ = _
      change _ = @Curry.apply (Mem → List Nat) [_, _, _, _, _, _, _] _ _ _
      dsimp only [Curry.apply, ArgWord.ofRaw, pubLeak]
      simp only [agree_bytes bD, agree_bytes bY]

theorem pubWrapOk (b : MontBackend) :
    Proof.Arm.SlotWrap.WrapOkS (abi.withFns (fns b)) Spec.Ffdh.checkPublicSig b.name (fns b) (pubPre 32)
      (pubPost 32) (some (pubLeak 32)) 3 176 where
  abi := Proof.Arm.SigWrap.WrapAbi.withFns (List.mem_cons_self ..) _
  loc := pubLocal
  all := (by decide : (Proof.Arm.SigWrap.widthsOf 32 Spec.Ffdh.checkPublicSig).all (fun w => w = 32 ∨ w = 64) = true)
  tk := (by decide : Proof.Arm.SigWrap.total (Proof.Arm.SigWrap.widthsOf 32 Spec.Ffdh.checkPublicSig) = 4 * 3)
  k0 := by decide
  kb := by rw [wB_fns]; decide
  enc := by rw [wB_fns]; decide
  st0 := by decide
  core := Proof.Arm.SlotWrap.core_withFns fun _ h => h

private def publicSat : State where
  gpr r := match r with | .r0 => 0x1000 | .r1 => 128 | .r2 => 64 | .r3 => 0x2000 | _ => 0
  sp := 0x8000
  n := false
  z := false
  c := false
  v := false
  mem a := if a = 0x8000 then 64 else if a = 0x8005 then 0x30 else
    if a = 0x8008 then 0x20 else if a = 0x8009 then 4 else 0
  rd := [⟨0x1000, 128⟩, ⟨0x2000, 64⟩, ⟨0x8000, 12⟩]
  wr := [⟨0x3000, 8448⟩]

theorem checkPublic_sat : ∃ s, (Spec.Ffdh.checkPublicContract abi 208).pre s := by
  sig_implies_sat [Spec.Ffdh.checkPublicContract, Spec.Ffdh.checkPublicSig, Spec.Ffdh.pLenValid, Spec.Ffdh.domainLenValid, abi, argRegs, reduceClassify, Loc.val, State.addr]
    [publicSat, stackArg, stackArgAddr, Mem.readW, Mem.read, Spec.Rsa.scratchWords] using publicSat

/-! ## `vg_ffdh_derive_public` -/

def dPre (pb : Nat) : Curry (Spec.Ffdh.derivePublicSig.words pb) (Mem → Prop) :=
  fun _y yLen _domain domainLen pLen _x xLen _scratch scratchLen _ =>
    Spec.Ffdh.pLenValid pLen.toNat ∧ Spec.Ffdh.domainLenValid pLen.toNat domainLen.toNat ∧
      yLen.toNat = pLen.toNat ∧ 1 ≤ xLen.toNat ∧ xLen.toNat ≤ pLen.toNat ∧
      Spec.Rsa.scratchWords pLen.toNat ≤ scratchLen.toNat

def dPost (pb : Nat) : Spec.Ffdh.derivePublicSig.Post pb :=
  fun y _yLen domain domainLen pLen x xLen _scratch _scratchLen m m' r =>
    let dom := bytesAt m domain domainLen.toNat
    let a := Spec.Ffdh.domainOf pLen.toNat dom
    let s := os2ip (bytesAt m x xLen.toNat)
    Spec.Ffdh.domainValid pLen.toNat dom →
      r.toNat = Spec.Ffdh.keyStatus a s ∧
        if Spec.Ffdh.keyStatus a s = 1 then
          bytesAt m' y pLen.toNat = Spec.Rsa.i2osp (Spec.Rsa.powMod a.g s a.p) pLen.toNat
        else bytesAt m' y pLen.toNat = List.replicate pLen.toNat 0

def dLeak (pb : Nat) : Curry (Spec.Ffdh.derivePublicSig.words pb) (Mem → List Nat) :=
  fun _y _yLen domain domainLen pLen x xLen _scratch _scratchLen m =>
    let dom := bytesAt m domain domainLen.toNat
    dom.map (·.toNat) ++ [Spec.Ffdh.keyStatus (Spec.Ffdh.domainOf pLen.toNat dom) (os2ip (bytesAt m x xLen.toNat))]

theorem dLocal : Proof.Arm.SigWrap.SigLocal 32 Spec.Ffdh.derivePublicSig (dPre 32) (dPost 32)
    (some (dLeak 32)) where
  lists m m' vs := Proof.Arm.SigWrap.lists_indep _ _ _ _ _ rfl
  descs vs := Proof.Arm.SigWrap.descs_nil' _ _ _ rfl
  preIn
    | [_, _, _, _, _, _, _, _, _], _, _, _, _, h => h
  postIn
    | [y, yL, d, dL, pL, x, xL, sc, scL], m, m', _, _, _, ha, _, h => by
      have hb := fun b hb => Proof.Arm.SigWrap.Agree.buf ha (b := b) hb
      simp only [Spec.Ffdh.derivePublicSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Elem.size] at hb
      obtain ⟨-, bD, bX, -⟩ := hb
      change @Curry.apply (Mem → Mem → BitVec _ → Prop) [_, _, _, _, _, _, _, _, _] _ _ _ _ _ at h
      change @Curry.apply (Mem → Mem → BitVec _ → Prop) [_, _, _, _, _, _, _, _, _] _ _ _ _ _
      dsimp only [Curry.apply, ArgWord.ofRaw, dPost] at h ⊢
      simp only [agree_bytes bD, agree_bytes bX]
      exact h
  postOut
    | [y, yL, d, dL, pL, x, xL, sc, scL], m, m₁, m₂, r, _, hp, ha, h => by
      have hb := fun b hb => agree_bufs ha (b := b) hb
      simp only [Spec.Ffdh.derivePublicSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Elem.size] at hb
      change @Curry.apply (Mem → Prop) [_, _, _, _, _, _, _, _, _] _ _ m at hp
      change @Curry.apply (Mem → Mem → BitVec _ → Prop) [_, _, _, _, _, _, _, _, _] _ _ _ m₁ r at h
      change @Curry.apply (Mem → Mem → BitVec _ → Prop) [_, _, _, _, _, _, _, _, _] _ _ _ m₂ r
      dsimp only [Curry.apply, ArgWord.ofRaw, dPre, dPost] at hp h ⊢
      rw [Scrub.bytesAt_of hb.1 (by rw [← hp.2.2.1]; exact Scrub.toNat_sw_le yL)]
      exact h
  leak f hf
    | [y, yL, d, dL, pL, x, xL, sc, scL], m, m', _, ha, _ => by
      cases hf
      have hb := fun b hb => Proof.Arm.SigWrap.Agree.buf ha (b := b) hb
      simp only [Spec.Ffdh.derivePublicSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Elem.size] at hb
      obtain ⟨-, bD, bX, -⟩ := hb
      change @Curry.apply (Mem → List Nat) [_, _, _, _, _, _, _, _, _] _ _ _ = _
      change _ = @Curry.apply (Mem → List Nat) [_, _, _, _, _, _, _, _, _] _ _ _
      dsimp only [Curry.apply, ArgWord.ofRaw, dLeak]
      simp only [agree_bytes bD, agree_bytes bX]

theorem dWrapOk (b : MontBackend) :
    Proof.Arm.SlotWrap.WrapOkS (abi.withFns (fns b)) Spec.Ffdh.derivePublicSig b.name (fns b) (dPre 32)
      (dPost 32) (some (dLeak 32)) 5 176 where
  abi := Proof.Arm.SigWrap.WrapAbi.withFns (List.mem_cons_self ..) _
  loc := dLocal
  all := (by decide : (Proof.Arm.SigWrap.widthsOf 32 Spec.Ffdh.derivePublicSig).all (fun w => w = 32 ∨ w = 64) = true)
  tk := (by decide : Proof.Arm.SigWrap.total (Proof.Arm.SigWrap.widthsOf 32 Spec.Ffdh.derivePublicSig) = 4 * 5)
  k0 := by decide
  kb := by rw [wB_fns]; decide
  enc := by rw [wB_fns]; decide
  st0 := by decide
  core := Proof.Arm.SlotWrap.core_withFns fun _ h => h

private def deriveSat : State where
  gpr r := match r with | .r0 => 0x1000 | .r1 => 64 | .r2 => 0x2000 | .r3 => 128 | _ => 0
  sp := 0x8000
  n := false
  z := false
  c := false
  v := false
  mem a := if a = 0x8000 then 64 else if a = 0x8005 then 0x30 else if a = 0x8008 then 1 else
    if a = 0x800d then 0x40 else if a = 0x8010 then 0x20 else if a = 0x8011 then 4 else 0
  rd := [⟨0x2000, 128⟩, ⟨0x3000, 1⟩, ⟨0x8000, 20⟩]
  wr := [⟨0x1000, 64⟩, ⟨0x4000, 8448⟩]

theorem derivePublic_sat : ∃ s, (Spec.Ffdh.derivePublicContract abi 216).pre s := by
  sig_implies_sat [Spec.Ffdh.derivePublicContract, Spec.Ffdh.derivePublicSig, Spec.Ffdh.pLenValid,
    Spec.Ffdh.domainLenValid, abi, argRegs, reduceClassify, Loc.val, State.addr]
    [deriveSat, stackArg, stackArgAddr, Mem.readW, Mem.read, Spec.Rsa.scratchWords] using deriveSat

/-! ## `vg_ffdh_exchange` -/

def xPre (pb : Nat) : Curry (Spec.Ffdh.exchangeSig.words pb) (Mem → Prop) :=
  fun _out outLen _domain domainLen pLen _x xLen _peer peerLen _scratch scratchLen _ =>
    Spec.Ffdh.pLenValid pLen.toNat ∧ Spec.Ffdh.domainLenValid pLen.toNat domainLen.toNat ∧
      outLen.toNat = pLen.toNat ∧ peerLen.toNat = pLen.toNat ∧ 1 ≤ xLen.toNat ∧
      xLen.toNat ≤ pLen.toNat ∧ Spec.Rsa.scratchWords pLen.toNat ≤ scratchLen.toNat

def xPost (pb : Nat) : Spec.Ffdh.exchangeSig.Post pb :=
  fun out outLen domain domainLen pLen x xLen peer peerLen _scratch _scratchLen m m' r =>
    let dom := bytesAt m domain domainLen.toNat
    let a := Spec.Ffdh.domainOf pLen.toNat dom
    let y := os2ip (bytesAt m peer peerLen.toNat)
    Spec.Ffdh.domainValid pLen.toNat dom → Spec.Ffdh.publicValid ⟨a, y⟩ →
      Spec.Rsa.written m' out outLen.toNat r (Spec.Ffdh.exchangeOp a (os2ip (bytesAt m x xLen.toNat)) y)

def xLeak (pb : Nat) : Curry (Spec.Ffdh.exchangeSig.words pb) (Mem → List Nat) :=
  fun _out _outLen domain domainLen pLen x xLen peer peerLen _scratch _scratchLen m =>
    let dom := bytesAt m domain domainLen.toNat
    let yB := bytesAt m peer peerLen.toNat
    dom.map (·.toNat) ++ yB.map (·.toNat) ++
      [if (Spec.Ffdh.exchangeOp (Spec.Ffdh.domainOf pLen.toNat dom) (os2ip (bytesAt m x xLen.toNat))
        (os2ip yB)).isSome then 1 else 0]

theorem xLocal : Proof.Arm.SigWrap.SigLocal 32 Spec.Ffdh.exchangeSig (xPre 32) (xPost 32)
    (some (xLeak 32)) where
  lists m m' vs := Proof.Arm.SigWrap.lists_indep _ _ _ _ _ rfl
  descs vs := Proof.Arm.SigWrap.descs_nil' _ _ _ rfl
  preIn
    | [_, _, _, _, _, _, _, _, _, _, _], _, _, _, _, h => h
  postIn
    | [o, oL, d, dL, pL, x, xL, pe, peL, sc, scL], m, m', _, _, _, ha, _, h => by
      have hb := fun b hb => Proof.Arm.SigWrap.Agree.buf ha (b := b) hb
      simp only [Spec.Ffdh.exchangeSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Elem.size] at hb
      obtain ⟨-, bD, bX, bP, -⟩ := hb
      change @Curry.apply (Mem → Mem → BitVec _ → Prop) [_, _, _, _, _, _, _, _, _, _, _] _ _ _ _ _ at h
      change @Curry.apply (Mem → Mem → BitVec _ → Prop) [_, _, _, _, _, _, _, _, _, _, _] _ _ _ _ _
      dsimp only [Curry.apply, ArgWord.ofRaw, xPost] at h ⊢
      simp only [agree_bytes bD, agree_bytes bX, agree_bytes bP]
      exact h
  postOut
    | [o, oL, d, dL, pL, x, xL, pe, peL, sc, scL], m, m₁, m₂, r, _, _, ha, h => by
      have hb := fun b hb => agree_bufs ha (b := b) hb
      simp only [Spec.Ffdh.exchangeSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Elem.size] at hb
      have e := Scrub.bytesAt_of hb.1 (Scrub.toNat_sw_le (w := 32) oL)
      change @Curry.apply (Mem → Mem → BitVec _ → Prop) [_, _, _, _, _, _, _, _, _, _, _] _ _ _ m₁ r at h
      change @Curry.apply (Mem → Mem → BitVec _ → Prop) [_, _, _, _, _, _, _, _, _, _, _] _ _ _ m₂ r
      dsimp only [Curry.apply, ArgWord.ofRaw, xPost] at h ⊢
      exact fun hd hp => Scrub.written_of e (h hd hp)
  leak f hf
    | [o, oL, d, dL, pL, x, xL, pe, peL, sc, scL], m, m', _, ha, _ => by
      cases hf
      have hb := fun b hb => Proof.Arm.SigWrap.Agree.buf ha (b := b) hb
      simp only [Spec.Ffdh.exchangeSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Elem.size] at hb
      obtain ⟨-, bD, bX, bP, -⟩ := hb
      change @Curry.apply (Mem → List Nat) [_, _, _, _, _, _, _, _, _, _, _] _ _ _ = _
      change _ = @Curry.apply (Mem → List Nat) [_, _, _, _, _, _, _, _, _, _, _] _ _ _
      dsimp only [Curry.apply, ArgWord.ofRaw, xLeak]
      simp only [agree_bytes bD, agree_bytes bX, agree_bytes bP]
      -- the `if`'s instance still reads `m'`: any two are equal
      congr

theorem xWrapOk (b : MontBackend) :
    Proof.Arm.SlotWrap.WrapOkS (abi.withFns (fns b)) Spec.Ffdh.exchangeSig b.name (fns b) (xPre 32)
      (xPost 32) (some (xLeak 32)) 7 176 where
  abi := Proof.Arm.SigWrap.WrapAbi.withFns (List.mem_cons_self ..) _
  loc := xLocal
  all := (by decide : (Proof.Arm.SigWrap.widthsOf 32 Spec.Ffdh.exchangeSig).all (fun w => w = 32 ∨ w = 64) = true)
  tk := (by decide : Proof.Arm.SigWrap.total (Proof.Arm.SigWrap.widthsOf 32 Spec.Ffdh.exchangeSig) = 4 * 7)
  k0 := by decide
  kb := by rw [wB_fns]; decide
  enc := by rw [wB_fns]; decide
  st0 := by decide
  core := Proof.Arm.SlotWrap.core_withFns fun _ h => h

private def exchangeSat : State where
  gpr r := match r with | .r0 => 0x1000 | .r1 => 64 | .r2 => 0x2000 | .r3 => 128 | _ => 0
  sp := 0x8000
  n := false
  z := false
  c := false
  v := false
  mem a := if a = 0x8000 then 64 else if a = 0x8005 then 0x30 else if a = 0x8008 then 1 else
    if a = 0x800d then 0x31 else if a = 0x8010 then 64 else if a = 0x8015 then 0x40 else
    if a = 0x8018 then 0x20 else if a = 0x8019 then 4 else 0
  rd := [⟨0x2000, 128⟩, ⟨0x3000, 1⟩, ⟨0x3100, 64⟩, ⟨0x8000, 28⟩]
  wr := [⟨0x1000, 64⟩, ⟨0x4000, 8448⟩]

theorem exchange_sat : ∃ s, (Spec.Ffdh.exchangeContract abi 224).pre s := by
  sig_implies_sat [Spec.Ffdh.exchangeContract, Spec.Ffdh.exchangeSig, Spec.Ffdh.pLenValid,
    Spec.Ffdh.domainLenValid, abi, argRegs, reduceClassify, Loc.val, State.addr]
    [exchangeSat, stackArg, stackArgAddr, Mem.readW, Mem.read, Spec.Rsa.scratchWords] using exchangeSat

theorem frameOk_208 : FrameOk 208 := by decide

theorem frameOk_216 : FrameOk 216 := by decide

theorem frameOk_224 : FrameOk 224 := by decide

end VG.Proof.Ffdh.Arm.Shared

namespace VG.Proof.Ffdh.Arm.Fn

open VG VG.Arm VG.Arm.Scrub

/-- `vg_ffdh_key_generation_init`. -/
theorem keyInit : VerifiedScrubbed target Impl.Ffdh.Arm.Fn.keyInit (Spec.Ffdh.keyInitContract abi) 32 :=
  verifiedScrubbed (api := Spec.Ffdh.keyInitApi)
    { code := Impl.Ffdh.Arm.KeyGeneration.init, verified := Proof.Ffdh.Arm.keyInit_verified } rfl

/-- `vg_ffdh_parameter_generation_init`. -/
theorem parameterInit_asked :
    VerifiedScrubbed target Impl.Ffdh.Arm.Fn.parameterInit (Proof.Ffdh.parameterInitAskedContract abi) 32 :=
  verifiedScrubbed (api := Proof.Ffdh.parameterInitAskedApi)
    { code := Impl.Ffdh.Arm.Generation.init, verified := Proof.Ffdh.Arm.parameterInit_verified } rfl

theorem parameterInit :
    VerifiedScrubbed target Impl.Ffdh.Arm.Fn.parameterInit
      (Spec.Ffdh.parameterInitContract abi) 32 :=
  Proof.Ffdh.parameterInit_imp parameterInit_asked id

theorem parameterInit_public :
    Spec.Ffdh.parameterInitOut.Of abi Impl.Ffdh.Arm.Fn.parameterInit
      (Spec.Ffdh.parameterInitContract abi) :=
  Proof.Ffdh.parameterInit_public parameterInit_asked

open VG.Proof.Bignum.Arm in
/-- `vg_ffdh_check_domain`, with the Montgomery product `b`. -/
theorem checkDomain (b : MontBackend) :
    VerifiedScrubbed target (Impl.Ffdh.Arm.Fn.checkDomain (SharedCheckDomain.calledCode b))
      (Spec.Ffdh.checkDomainContract (abi.withConsts Impl.Ffdh.Arm.VettedGroups.tableConsts) 176) 32 :=
  verifiedScrubbedAll (api := Spec.Ffdh.checkDomainApi)
    { code := SharedCheckDomain.calledCode b, verified := SharedCheckDomain.called_verified b }
    Scrub.checkDomainOut (scrubSideF_of (Scrub.checkDomainOk b) Scrub.frameOk_176 _)

open VG.Proof.Bignum.Arm in
/-- `vg_ffdh_check_private`, with the Montgomery product `b`. -/
theorem checkPrivate (b : MontBackend) :
    VerifiedScrubbed target (Impl.Ffdh.Arm.Fn.checkPrivate (Shared.fns b) (SharedCheckPrivate.calledCode b))
      (Spec.Ffdh.checkPrivateContract (abi.withFns (Shared.fns b)) 216) 32 :=
  Shared.scrubbed b
    (Shared.wrapped b (Shared.cpWrapOk b) (SharedCheckPrivate.called_verified b) (Scrub.checkPrivateOk b) rfl (by decide)
      Shared.checkPrivate_sat)
    (Scrub.checkPrivateOut _ _) (Scrub.checkPrivateOk b) rfl Shared.frameOk_216 rfl

open VG.Proof.Bignum.Arm in
/-- `vg_ffdh_check_public`, with the Montgomery product `b`. -/
theorem checkPublic (b : MontBackend) :
    VerifiedScrubbed target (Impl.Ffdh.Arm.Fn.checkPublic (Shared.fns b) (SharedCheckPublic.calledCode b))
      (Spec.Ffdh.checkPublicContract (abi.withFns (Shared.fns b)) 208) 32 :=
  Shared.scrubbed b
    (Shared.wrapped b (Shared.pubWrapOk b) (SharedCheckPublic.called_verified b) (Scrub.checkPublicOk b) rfl (by decide)
      Shared.checkPublic_sat)
    (Scrub.checkPublicOut _ _) (Scrub.checkPublicOk b) rfl Shared.frameOk_208 rfl

open VG.Proof.Bignum.Arm in
/-- `vg_ffdh_derive_public`, with the Montgomery product `b`. -/
theorem derivePublic (b : MontBackend) :
    VerifiedScrubbed target (Impl.Ffdh.Arm.Fn.derivePublic (Shared.fns b) (SharedDerive.calledCode b))
      (Spec.Ffdh.derivePublicContract (abi.withFns (Shared.fns b)) 216) 32 :=
  Shared.scrubbed b
    (Shared.wrapped b (Shared.dWrapOk b) (SharedDerive.called_verified b) (Scrub.deriveOk b) rfl (by decide)
      Shared.derivePublic_sat)
    (Scrub.derivePublicOut _ _) (Scrub.deriveOk b) rfl Shared.frameOk_216 rfl

open VG.Proof.Bignum.Arm in
/-- `vg_ffdh_exchange`, with the Montgomery product `b`. -/
theorem exchange (b : MontBackend) :
    VerifiedScrubbed target (Impl.Ffdh.Arm.Fn.exchange (Shared.fns b) (SharedExchange.calledCode b))
      (Spec.Ffdh.exchangeContract (abi.withFns (Shared.fns b)) 224) 32 :=
  Shared.scrubbed b
    (Shared.wrapped b (Shared.xWrapOk b) (SharedExchange.called_verified b) (Scrub.exchangeOk b) rfl (by decide)
      Shared.exchange_sat)
    (Scrub.exchangeOut _ _) (Scrub.exchangeOk b) rfl Shared.frameOk_224 rfl

open VG.Proof.Bignum.Arm in
/-- `vg_ffdh_generate_key_precompute`, with the Montgomery product `b`. -/
theorem generationPrecompute (b : MontBackend) :
    VerifiedScrubbed target (Impl.Ffdh.Arm.Fn.generationPrecompute (combPrecomputeCalledCode b))
      (Spec.Ffdh.generationPrecomputeContract (abi.withConsts Impl.Ffdh.Arm.VettedGroups.tableConsts) 176) 32 :=
  verifiedScrubbedAll (api := Spec.Ffdh.generationPrecomputeApi)
    { code := combPrecomputeCalledCode b, verified := combPrecomputeCalled_verified b }
    Scrub.generationPrecomputeOut (scrubSideF_of (Scrub.precomputeOk b) Scrub.frameOk_176 _)

open VG.Proof.Bignum.Arm in
/-- `vg_ffdh_generate_key_search_cached`, with the Montgomery product `b`. -/
theorem cachedKeySearch (b : MontBackend) :
    VerifiedScrubbed target (Impl.Ffdh.Arm.Fn.cachedKeySearch (KeySearch.calledCode (CachedKeyGenerate.backend b)))
      (Spec.Ffdh.cachedKeySearchContract abi 240) 32 :=
  verifiedScrubbedAll (api := Spec.Ffdh.cachedKeySearchApi)
    { code := KeySearch.calledCode (CachedKeyGenerate.backend b)
      verified := KeySearch.verified (CachedKeyGenerate.backend b) }
    Scrub.cachedKeySearchOut (scrubSideF_of (Scrub.cachedSearchOk b) Scrub.frameOk_240 _)

open VG.Proof.MillerRabin.Arm VG.Proof.Bignum.Arm in
/-- `vg_ffdh_generate_parameters`, with the Miller–Rabin round `v` and the
Montgomery product `b`. -/
theorem sievedParameterSearch_asked (v : RoundImpl) (b : MontBackend) :
    VerifiedScrubbed target
      (Impl.Ffdh.Arm.Fn.sievedParameterSearch (Impl.Ffdh.Arm.ParameterSearch.code
        (.call (parameterBackend v b).candidateName (parameterBackend v b).candidate)))
      ParameterSearch.searchContract 32 :=
  verifiedScrubbedAll (api := Proof.Ffdh.sievedParameterSearchAskedApi)
    { code := Impl.Ffdh.Arm.ParameterSearch.code
        (.call (parameterBackend v b).candidateName (parameterBackend v b).candidate)
      consts := Impl.Ffdh.Arm.ParameterCandidate.trialConsts
      verified := ParameterSearch.verified (parameterBackend v b) }
    Scrub.sievedParameterSearchOut (scrubSideF_of (Scrub.parameterSearchOk v b) Scrub.frameOk_280 _)

open VG.Proof.MillerRabin.Arm VG.Proof.Bignum.Arm in
theorem sievedParameterSearch (v : RoundImpl) (b : MontBackend) :
    VerifiedScrubbed target
      (Impl.Ffdh.Arm.Fn.sievedParameterSearch (Impl.Ffdh.Arm.ParameterSearch.code
        (.call (parameterBackend v b).candidateName (parameterBackend v b).candidate)))
      (Spec.Ffdh.sievedParameterSearchContract ParameterSearch.searchAbi 280) 32 :=
  Proof.Ffdh.sievedParameterSearch_imp (sievedParameterSearch_asked v b) id

open VG.Proof.MillerRabin.Arm VG.Proof.Bignum.Arm in
theorem sievedParameterSearch_public (v : RoundImpl) (b : MontBackend) :
    Spec.Ffdh.sievedParameterSearchOut.Of ParameterSearch.searchAbi
      (Impl.Ffdh.Arm.Fn.sievedParameterSearch (Impl.Ffdh.Arm.ParameterSearch.code
        (.call (parameterBackend v b).candidateName (parameterBackend v b).candidate)))
      (Spec.Ffdh.sievedParameterSearchContract ParameterSearch.searchAbi 280) :=
  Proof.Ffdh.sievedParameterSearch_public (sievedParameterSearch_asked v b)

end VG.Proof.Ffdh.Arm.Fn
