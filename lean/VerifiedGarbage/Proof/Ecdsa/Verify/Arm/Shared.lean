module

public import VerifiedGarbage.Impl.Ecdsa.Arm.VerifyHash
public import VerifiedGarbage.Impl.ICall.ArmFrame
public import VerifiedGarbage.Proof.Ecdsa.Verify.Arm.Hash
public import VerifiedGarbage.Proof.Framework.Arm.SlotFrame
import VerifiedGarbage.Proof.EcKey.Local

-- separate module: what any curve's verification needs for one body for its variants, not one curve's proof

/-!
# ECDSA verification on 32-bit ARM with one body for its variants

`framedVerify`: verification of the hash function's output (`Impl.Ecdsa.Arm.VerifyHash.verifyHash`), whose code after
the frame of the hash's buffer, `hashed`, is a function that calls the field operations by their addresses, from a frame
that holds those (`Impl.Arm.slotFrame`). It is what a registration binds, from the theorem of the verification
of the `len` bytes that the curve's code without that frame has.
-/

@[expose] public section

namespace VG.Proof.Ecdsa.Verify.Arm.Hash

open VG VG.Arm VG.Arm.Rec VG.Impl.Ecdsa.Arm.VerifyHash VG.Impl.Arm
open VG.Impl.Frame.Arm VG.Impl.Scrub.Arm VG.Impl.StackScratch.Arm VG.Arm.FrameStack

/-- A contract that reads the memory only within the buffers still does with a scratch buffer as a last argument. -/
theorem entryLocal_withScratch {pb : Nat} {sig : Sig} {pre : Curry (sig.words pb) (Mem → Prop)} {post : sig.Post pb}
    {leak : Option (Curry (sig.words pb) (Mem → List Nat))} (h : EntryLocal pb sig pre post leak) (nm : String)
    (e : Elem) (n : Nat) :
    EntryLocal pb (sig.withScratch nm e n) (Curry.withScratch pb nm e n sig.params pre)
      (Curry.withScratch pb nm e n sig.params post) (leak.map (Curry.withScratch pb nm e n sig.params)) := by
  have key : ∀ vs : List (BitVec 64), vs.length = ((sig.withScratch nm e n).words pb).length →
      ∃ vs' x, vs = vs' ++ [x] ∧ vs'.length = (sig.words pb).length := fun vs hl => by
    rw [Sig.words_withScratch, List.length_append] at hl
    refine ⟨vs.dropLast, vs.getLast (by rintro rfl; simp at hl), (List.dropLast_concat_getLast _).symm, ?_⟩
    rw [List.length_dropLast, hl]; rfl
  have ag : ∀ {m m' : Mem} {vs' : List (BitVec 64)} {x : BitVec 64}, vs'.length = (sig.words pb).length →
      EntryLocal.Agree m m' (sig.withScratch nm e n).params (vs' ++ [x]) → EntryLocal.Agree m m' sig.params vs' :=
    fun hl ha b hb => ha b (by
      rw [Sig.withScratch, Sig.bufs_append_array pb nm e n _ _ _ hl]; exact List.mem_append_left _ hb)
  have aa : ∀ {m m' : Mem} {vs' : List (BitVec 64)} {x : BitVec 64}, vs'.length = (sig.words pb).length →
      EntryLocal.AgreeAll pb m m' (sig.withScratch nm e n).params (vs' ++ [x]) →
        EntryLocal.AgreeAll pb m m' sig.params vs' :=
    fun hl ha => ⟨ag hl ha.1, fun r hr => ha.2 r (by
      rw [Sig.withScratch, Sig.lists_append_array pb _ nm e n _ _ _ hl]; exact hr)⟩
  have ap : ∀ {α : Type} (f : Curry (sig.words pb) α) {vs' : List (BitVec 64)} (x : BitVec 64),
      vs'.length = (sig.words pb).length → Curry.apply ((sig.withScratch nm e n).words pb)
        (Curry.withScratch pb nm e n sig.params f) (vs' ++ [x]) = Curry.apply (sig.words pb) f vs' :=
    fun f _ x hl => Curry.apply_withScratch pb nm e n sig.params f _ x hl
  refine ⟨fun vs m m' hl ha hp => ?_, fun vs m m' m₁ r hl ha hp hp' hq => ?_, fun vs m m₁ m₂ r hl ha hp hq => ?_,
    fun g hg vs m m' hl ha hp => ?_⟩
  · obtain ⟨vs, x, rfl, hk⟩ := key vs hl
    replace hl := hk
    rw [ap _ _ hl] at hp ⊢; exact h.onPre _ _ _ hl (aa hl ha) hp
  · obtain ⟨vs, x, rfl, hk⟩ := key vs hl
    replace hl := hk
    rw [ap _ _ hl] at hp hp'
    have hq := (congrFun (congrFun (congrFun (ap post x hl) _) _) _).mp hq
    exact (congrFun (congrFun (congrFun (ap post x hl) _) _) _).mpr (h.onPost _ _ _ _ _ hl (aa hl ha) hp hp' hq)
  · obtain ⟨vs, x, rfl, hk⟩ := key vs hl
    replace hl := hk
    rw [ap _ _ hl] at hp
    have hq := (congrFun (congrFun (congrFun (ap post x hl) _) _) _).mp hq
    exact (congrFun (congrFun (congrFun (ap post x hl) _) _) _).mpr (h.onExit _ _ _ _ _ hl (ag hl ha) hp hq)
  · obtain ⟨vs, x, rfl, hk⟩ := key vs hl
    replace hl := hk
    cases leak with
    | none => cases hg
    | some g' =>
      cases hg
      rw [ap _ _ hl] at hp ⊢
      exact h.onLeak _ rfl _ _ _ hl (aa hl ha) hp

theorem inner_local (I : Spec.Ecdsa.Instance) :
    EntryLocal abi.ptrBits (I.verifyHashSig.withScratch "buf" .u8 80)
      (Curry.withScratch abi.ptrBits "buf" .u8 80 I.verifyHashSig.params (Curry.const (fun _ => True) _))
      (Curry.withScratch abi.ptrBits "buf" .u8 80 I.verifyHashSig.params (hPost I))
      ((some (hLeak I)).map (Curry.withScratch abi.ptrBits "buf" .u8 80 I.verifyHashSig.params)) := by
  refine entryLocal_withScratch ⟨fun vs m m' hl ha hp => pre_local I vs m m' hl ha.1 ha.2 hp,
    fun vs m m' m₁ r hl ha _ _ hq => post_local I vs m m' m₁ r hl ha.1 hq,
    fun vs m m₁ m₂ r hl _ _ hq => hPost_out I vs m m₁ m₂ r hl hq, fun g hg vs m m' hl ha _ => ?_⟩ _ _ _
  cases hg
  exact leak_local I vs m m' hl ha.1 ha.2

/-- `hashed`'s contract with the addresses of the functions `f :: fs` public, and `stack` bytes of stack. -/
abbrev innerF (I : Spec.Ecdsa.Instance) (c₀ : String × List (BitVec 64)) (cs : List (String × List (BitVec 64)))
    (f : String) (fs : List String) (stack : Nat) :
    Contract isa :=
  (I.verifyHashSig.withScratch "buf" .u8 80).contract ((abi.withConsts (c₀ :: cs)).withFns (f :: fs))
    (Curry.withScratch abi.ptrBits "buf" .u8 80 I.verifyHashSig.params (Curry.const (fun _ => True) _))
    (Curry.withScratch abi.ptrBits "buf" .u8 80 I.verifyHashSig.params (hPost I)) true stack
    ((some (hLeak I)).map (Curry.withScratch abi.ptrBits "buf" .u8 80 I.verifyHashSig.params))

/-- Verification of the hash's output by the shared body `hashed`, called from a frame of `F` bytes that holds the
addresses of `f :: fs`, meets the contract of the function, from what the curve's `core` without that frame meets. -/
theorem verifyHash_verified_slots {I : Spec.Ecdsa.Instance} {wide : Bool} {core : Prog isa}
    {c₀ : String × List (BitVec 64)} {cs : List (String × List (BitVec 64))} {F off : Nat} {f : String}
    {fs : List String} {name : String} (ρ : String → String)
    (hL : 8 * I.curve.len = Spec.Ecdsa.nBits I.curve + if wide then 7 else 0) (h66 : I.curve.len ≤ 66)
    (hcore : Verified target core (Proof.Ecdsa.verifyContract I (abi.withConsts (c₀ :: cs)) 0))
    (htc : ∃ hc, (VG.Taint.check taint (argTaint [.r0, .r1, .r2, .r3] 8) (convert I.curve.len wide) hc).isSome = true)
    (hs : flat (hashed I.curve.len wide core) = true) (hF : slotFrameOk F 2 off (f :: fs) = true)
    (hsat : ∃ s, (I.verifyHashContract (abi.withConsts (c₀ :: cs)) 96).pre s)
    (hsat' : ∃ s, (I.verifyHashContract (abi.withConsts (c₀ :: cs)) (F + 96)).pre s) :
    Verified target (withStackScratch frameBytes 1
        (slotFrame F 2 (slotsFrom off (f :: fs)) name (Code.renameCalls ρ (hashed I.curve.len wide core))))
      (I.verifyHashContract ((abi.withConsts (c₀ :: cs)).withFns (f :: fs)) (F + 96)) := by
  obtain ⟨s₀, h₀⟩ := hsat
  obtain ⟨s₁, h₁⟩ := hsat'
  have hs' := flat_renameCalls ρ hs
  have hv : Verified target _ (innerF I c₀ cs f fs 0) := ((hashed_verified_cons hL h66 hcore htc
    ⟨_, narrowC_pre (hash_scratchOnStack I) (hash_nsaa I) (hash_locs I) hash_fits (pre_local I) h₀⟩).withFns f
        fs).renameCalls ρ
  have hA : FrameAbi ((abi.withConsts (c₀ :: cs)).withFns (f :: fs)) (I.verifyHashSig.withScratch "buf" .u8 80)
      (c₀ :: cs).length 2 (f :: fs) := FrameAbi.fns' (FrameAbi.consts _ _ rfl) _ _
  have hw := narrowC_pre (nm := "buf") (stack := F) (hash_scratchOnStack I) (hash_nsaa I) (hash_locs I) hash_fits
    (pre_local I) h₁
  have hv' : Verified target (slotFrame F 2 (slotsFrom off (f :: fs)) name (Code.renameCalls ρ (hashed I.curve.len
      wide core)))
      (innerF I c₀ cs f fs F) := Verified.slotFrameFlat (A := (abi.withConsts (c₀ :: cs)).withFns (f :: fs))
    (sig := I.verifyHashSig.withScratch "buf" .u8 80) (wa := true) hA (inner_local I) hv (flat_facts hs').1
        (flat_icallFree hs') hF (fun _ h => h)
    ⟨_, hw⟩
  have h₂ : ∃ s, (I.verifyHashSig.contract (abi.withConsts (c₀ :: cs)) (Curry.const (fun _ => True) _) (hPost I) true
      (F + frameBytes)).pre s := ⟨s₁, pre_leak.mp h₁⟩
  have : Verified target _ (I.verifyHashSig.contract ((abi.withConsts (c₀ :: cs)).withFns (f :: fs))
      (Curry.const (fun _ => True) _) (hPost I) true (F + 96) (some (hLeak I))) := Verified.stackScratchFns (sig :=
          I.verifyHashSig) (nm := "buf") (e := .u8) (n := 80) (m := 1)
    (bytes := frameBytes) (pre := Curry.const (fun _ => True) _) (post := hPost I) (wa := true) (stack := F)
    hv' (hash_scratchOnStack I) (hash_nsaa I) (hash_locs I) hash_fits (pre_local I)
    (fun vs m₁ m₂ m' r hl hb => post_local I vs m₁ m₂ m' r hl hb)
    (fun vs mm m₁ m₂ r hl _ _ => hPost_out I vs mm m₁ m₂ r hl) h₂ rfl (leak_local I)
  exact this

/-- `verifyHash_verified_slots`, with its cleanup and in a frame with a frame record. -/
theorem framedVerify {I : Spec.Ecdsa.Instance} {wide : Bool} {core : Prog isa}
    {c₀ : String × List (BitVec 64)} {cs : List (String × List (BitVec 64))} {F off N : Nat} {f : String}
    {fs : List String} {name : String} {ρ : String → String}
    (hL : 8 * I.curve.len = Spec.Ecdsa.nBits I.curve + if wide then 7 else 0) (h66 : I.curve.len ≤ 66)
    (hcore : Verified target core (Proof.Ecdsa.verifyContract I (abi.withConsts (c₀ :: cs)) 0))
    (htc : ∃ hc, (VG.Taint.check taint (argTaint [.r0, .r1, .r2, .r3] 8) (convert I.curve.len wide) hc).isSome = true)
    (hs : flat (hashed I.curve.len wide core) = true)
    (hsat : ∃ s, (I.verifyHashContract (abi.withConsts (c₀ :: cs)) 96).pre s)
    (hsat' : ∃ s, (I.verifyHashContract (abi.withConsts (c₀ :: cs)) (F + 96)).pre s)
    (hsat'' : ∃ s, (I.verifyHashContract (abi.withConsts (c₀ :: cs)) N).pre s)
    (hF : slotFrameOk F 2 off (f :: fs) = true := by decide)
    (hN : N = F + 96 + argDrop 1 := by decide) (hn : Scrub.FrameOk (F + 96) := by decide) :
    VerifiedScrubbed target
      (framed 1 (scrubAll 32 (F + 96) (withStackScratch frameBytes 1
        (slotFrame F 2 (slotsFrom off (f :: fs)) name (Code.renameCalls ρ (hashed I.curve.len wide core))))))
      (I.verifyHashContract ((abi.withConsts (c₀ :: cs)).withFns (f :: fs)) N) 32 := by
  have hv := verifyHash_verified_slots (name := name) ρ hL h66 hcore htc hs hF hsat hsat'
  have hA : FrameAbi ((abi.withConsts (c₀ :: cs)).withFns (f :: fs)) I.verifyHashSig (c₀ :: cs).length 1 (f :: fs) :=
    FrameAbi.fns' (FrameAbi.consts _ _ rfl) _ _
  have hs' := flat_renameCalls ρ hs
  obtain ⟨-, h2, h3⟩ := flat_facts hs'
  generalize hc : slotFrame F 2 (slotsFrom off (f :: fs)) name (Code.renameCalls ρ (hashed I.curve.len wide core)) =
      c at hv ⊢
  have hd : armStack (withStackScratch frameBytes 1 c) ≤ F + 96 := by
    rw [withStackScratch, ← hc]; simp only [armStack]; rw [armStack_slotFrame, h2]
    show _ ≤ _; simp only [Nat.zero_max, Nat.zero_add]; exact Nat.le_refl _
  have hi : ∀ n ∈ inames (withStackScratch frameBytes 1 c), n ∈ f :: fs := by
    rw [withStackScratch, ← hc]; exact inames_slotFrame (m := 2) h3
  have hf : fpOk (withStackScratch frameBytes 1 c) = true := by
    rw [withStackScratch, ← hc, fpOk_frame, fpOk_seq, fpOk_slotFrame (flat_fpOk hs')]; rfl
  have hl := Proof.EcKey.verifyHash_local I Spec.Ecdsa.scratchWords ((abi.withConsts (c₀ :: cs)).withFns (f :: fs))
  refine framedOf (K := fun n => I.verifyHashContract ((abi.withConsts (c₀ :: cs)).withFns (f :: fs)) n) (N := N) hl
      hsat'' (W := F + 96) ?_ hA (Frameable.scrubAll ⟨hd, hi⟩ _) hN (by decide) rfl
  obtain ⟨pre, post, wa, leak, hk, hloc⟩ := hl
  replace hk : I.verifyHashContract ((abi.withConsts (c₀ :: cs)).withFns (f :: fs)) (F + 96) = _ := hk (F + 96)
  show VerifiedScrubbed target _ (I.verifyHashContract ((abi.withConsts (c₀ :: cs)).withFns (f :: fs)) (F + 96)) _
  rw [hk] at hv ⊢
  obtain ⟨r1, r2⟩ := Scrub.Verified.scrubAllS hA.move.scr hv hd
    (fun s₁ s₂ hp n hn => hA.fns _ _ (hA.move.pub_iff.mp hp).1.1 n (hi n hn)) hn rfl (postOut_of_entryLocal hA.move hloc)
  exact ⟨r1, r2, (fun ty _ h => by cases ty <;> cases h),
    fpSafe_of_verified r1 (fpSafe_of_fpOk (Scrub.scrubAll_fpOk _ _ hf))⟩

end VG.Proof.Ecdsa.Verify.Arm.Hash
