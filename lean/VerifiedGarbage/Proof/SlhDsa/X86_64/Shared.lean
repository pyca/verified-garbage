module

public import VerifiedGarbage.Proof.Framework.MatchLen
public import VerifiedGarbage.Impl.SlhDsa.X86_64.Shared
public import VerifiedGarbage.Proof.SlhDsa.X86_64.ScrubKeyGen
public import VerifiedGarbage.Proof.Framework.X86_64.ForwardRegs
public import VerifiedGarbage.Proof.Framework.X86_64.SlotCalls
public import VerifiedGarbage.Proof.Framework.X86_64.FramedScrub
import VerifiedGarbage.Proof.SlhDsa.X86_64.ScrubKeyGenLit
import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.SlhDsa.X86_64.ScrubKeyGenLit
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.X86_64.Lit
meta import VerifiedGarbage.Proof.Framework.X86_64.ScrubCall

/-!
# SLH-DSA (SHAKE) on x86-64: the code shared by the implementations of `thash4`

`slotC t j d c` is `c` with its calls of `t` made through the slot `j` bytes
above the stack pointer on entry to the shared code (`slotC_slotted`), so
what is verified of `c`, which calls `t` by name, is verified of the entry
that calls the shared code with `t`'s address in its frame
(`verifiedScrubbedSlottedR`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86_64.Shared

open VG VG.X86_64 VG.X86_64.Scrub
open VG.Impl.SlhDsa.X86_64.Shared (pushBytes slotC slotCL slotCW slotShake shakeNames wotsSlotted fnsShared t4Name)
open VG.Impl.Scrub.X86_64 (VecLevel)
open VG.Spec.SlhDsa

theorem pushBytes_spec {i : Instr} {e : Nat} (h : pushBytes i = some e) :
    i.frameBytes = e ∧ i.dynFrame = false := by
  unfold pushBytes at h
  split at h <;> simp_all [Instr.frameBytes, Instr.dynFrame]

/-- `slotCW` makes the calls of each function of `ts` and `ws` calls through its slot. -/
theorem slotCW_slotted {slots : List (Nat × String)} {ws : List (String × String × Nat)} {ts : List (String × Nat)}
    {j₀ : Nat} {rn : String → String} (hw : ∀ t t' j, (t, t', j) ∈ ws → (j, t') ∈ slots)
    (hm : ∀ t j, (t, j) ∈ ts → (j, t) ∈ slots) :
    ∀ (c : Prog isa) (d : Nat), Slotted slots d c (slotCW ws ts j₀ rn d c)
  | .block _, _ => .refl _
  | .seq a b, d => .seq (slotCW_slotted hw hm a d) (slotCW_slotted hw hm b d)
  | .ite k a b, d => .ite k (slotCW_slotted hw hm a d) (slotCW_slotted hw hm b d)
  | .loop b k, d => .loop k (slotCW_slotted hw hm b d)
  | .call n b, d => by
    unfold slotCW
    split
    · rename_i t j he
      obtain ⟨hmem, ht⟩ : (t, j) ∈ ts ∧ ((t, j).1 == n) = true :=
        ⟨List.mem_of_find?_eq_some he, List.find?_some (p := fun x : String × Nat => x.fst == n) he⟩
      obtain rfl : t = n := by simpa using ht
      exact .slot b (hm _ _ hmem)
    · split
      · rename_i t t' j he
        exact .nest (hw _ _ _ (List.mem_of_find?_eq_some he)) (slotCW_slotted hw hm b (d + 8))
      · split
        · exact .call n _ (slotCW_slotted hw hm b (d + 8))
        · exact .refl _
  | .frame i b k, d => by
    unfold slotCW
    split
    · rename_i e he
      obtain ⟨h₁, h₂⟩ := pushBytes_spec he
      exact .frame i k (by rw [h₁]; exact slotCW_slotted hw hm b (d + e)) h₂
    · exact .refl _
  | .icall _ _ _ _, _ => .refl _

/-- `slotCL` makes the calls of each function of `ts` calls through its slot. -/
theorem slotCL_slotted {slots : List (Nat × String)} {ts : List (String × Nat)} {j₀ : Nat} {rn : String → String}
    (hm : ∀ t j, (t, j) ∈ ts → (j, t) ∈ slots) (c : Prog isa) (d : Nat) : Slotted slots d c (slotCL ts j₀ rn d c) :=
  slotCW_slotted (fun _ _ _ h => absurd h List.not_mem_nil) hm c d

/-- `slotShake` makes the calls of `thash4` and `wotsLeaves4` calls through
the slots `forwardS` and `forwardAt` put them in, after the functions `xs`. -/
theorem slotShake_slotted (f : Impl.SlhDsa.X86_64.Shake.Fns) (m : Nat) (xs : List String) (c : Prog isa) :
    Slotted (slotOffs m (xs ++ shakeNames f)) 0 c (slotShake f (8 * (m + xs.length + 1)) c) := by
  have e : slotOffs m (xs ++ shakeNames f) =
      slotOffs m xs ++ [(8 * (m + xs.length + 1), f.t4name), (8 * (m + xs.length + 1) + 8, wotsSlotted f.wotsName)] := by
    simp only [slotOffs, shakeNames, List.zipIdx_append, List.map_append, List.zipIdx_cons, List.zipIdx_nil, List.map_cons,
      List.map_nil, List.append_cancel_left_eq, List.cons.injEq, Prod.mk.injEq, and_true]
    omega
  rw [e]
  refine slotCW_slotted (fun t t' j h => ?_) (fun t j h => ?_) c 0
  · simp only [List.mem_singleton, Prod.mk.injEq] at h
    obtain ⟨-, rfl, rfl⟩ := h
    simp
  · simp only [List.mem_singleton, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp

/-- `slotC` makes the calls of `t` calls through `t`'s slot `j`. -/
theorem slotC_slotted' {slots : List (Nat × String)} {t : String} {j : Nat} (hm : (j, t) ∈ slots) (c : Prog isa)
    (d : Nat) : Slotted slots d c (slotC t j d c) :=
  slotCL_slotted (fun t' j' h => by simp only [List.mem_singleton, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact hm) c d

/-- `slotC` makes the calls of `t` calls through the one slot of `t`. -/
theorem slotC_slotted {t : String} {m : Nat} (c : Prog isa) (d : Nat) :
    Slotted (slotOffs m [t]) d c (slotC t (8 * (m + 1)) d c) :=
  slotC_slotted' (by simp [slotOffs]) c d

/-- A frame of `sub rsp` around a block of scalar instructions and a call:
`calleeSide` of the callee's, at a level and with a stack that cover it. -/
theorem frameCall_side {k n N b : Nat} {l : List Instr} {name : String} {body : Prog isa}
    (h : calleeSide body k n = true) (hl : l.all (fun i => (decide (i.vecLevelR ≤ k) && !loadsMxcsr i) && !Taint.clobbers i .rbp) = true)
    (hN : b + 8 + n ≤ N) :
    calleeSide (.frame (.subRsp b) (.seq (.block l) (.call name body)) (.addRsp b)) k N = true := by
  simp only [calleeSide_eq, lvAll_eq, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at h ⊢
  obtain ⟨⟨hd, hi⟩, hn⟩ := h
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simp only [Code.x86_64Depth, Instr.frameBytes, Nat.zero_max]
    exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right hd 8) b)
      (by rw [show n + 8 + b = b + 8 + n by ac_rfl]; exact hN)
  · rw [Code.allInstrs_eq] at hi ⊢
    simp only [instrs, List.all_append, List.all_cons, List.all_nil, hi, hl, Bool.and_true]
    simp [Instr.vecLevelR, Instr.vecLevel, loadsMxcsr, Taint.clobbers]
  · simpa [UpperLock.inames] using hn

/-! ## Key generation -/

/-- The functions of key generation over `T`, for the parameter set named
`set`, by the names of the shared code. -/
abbrev fnsOf {p : Params} (V : ShakeImpl p) (set : String) : Impl.SlhDsa.X86_64.Shake.Fns :=
  fnsShared p (t4Name p.n V.T.sfx) V.T.code V.wotsName V.wots set

/-- `Abi.withFns` changes only what is public, which a frame record keeps. -/
theorem frameAbi_fns (x : String) (xs : List String) : FrameAbi (abi.withFns (x :: xs)) :=
  { scrubAbi_fns x xs with
    wfIn := FrameAbi.plain.wfIn
    pubIn := fun s₁ s₂ h => ⟨FrameAbi.plain.pubIn _ _ h.1, fun f hf => by
      show (VG.X86_64.Framed.inner s₁).syms f = (VG.X86_64.Framed.inner s₂).syms f
      rw [VG.X86_64.Framed.inner_syms, VG.X86_64.Framed.inner_syms]; exact h.2 f hf⟩
    rdIn := FrameAbi.plain.rdIn
    mono := FrameAbi.plain.mono }

/-- `verifiedScrubbedSlottedR`'s function in a frame with a record. -/
theorem framedSlottedR {lm : Nat} {sig : Sig} {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)}
    {post : sig.Post abi.ptrBits} {wa : Bool} {leak : Option (Curry (sig.words abi.ptrBits) (Mem → List Nat))}
    {c c' : Prog isa} {name x : String} {xs : List String} {v : VecLevel} {rb k stack bytes j : Nat}
    (hb : VerifiedScrubbed target
      (Impl.Scrub.X86_64.scrubAll v rb (stack + bytes + 8) (Impl.ForwardCall.X86_64.forwardAt bytes j (x :: xs) name c') (lm := lm))
      (sig.contract (abi.withFns (x :: xs)) pre post wa (stack + bytes + 8) leak) rb)
    (hc : Slotted (slotOffs j (x :: xs)) 0 c c') (hsp : c'.all (fun i => !isa.writesSp i) = true)
    (hside : calleeSide c k stack = true)
    (hpost : PostOut (sig.contract (abi.withFns (x :: xs)) pre post wa (stack + bytes + 8) leak) rb)
    (hsat : ∃ s, (sig.contract abi pre post wa (stack + bytes + 8 + 16) leak).pre s)
    (hk : (sig.words abi.ptrBits).length ≤ 6) (h64 : stack + bytes + 8 + 24 ≤ 2 ^ 64) :
    VerifiedScrubbed target
      (Impl.Frame.X86_64.framed (Impl.Scrub.X86_64.scrubAll v rb (stack + bytes + 8)
        (Impl.ForwardCall.X86_64.forwardAt bytes j (x :: xs) name c') (lm := lm)))
      (sig.contract (abi.withFns (x :: xs)) pre post wa (stack + bytes + 8 + 16) leak) rb := by
  simp only [calleeSide_eq, lvAll_eq, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at hside
  obtain ⟨⟨hd, -⟩, hn⟩ := hside
  refine framed_scrubKsS (A := abi.withFns (x :: xs)) hb hpost (forwardAt_spSafe hsp) ?_ (Nat.le_refl _) ?_
    rfl rfl rfl (frameAbi_fns x xs) hsat hk h64
  · simp only [Impl.ForwardCall.X86_64.forwardAt, Code.x86_64Depth, hc.depth, Instr.frameBytes]
    exact Nat.le_trans (Nat.add_le_add_right (Nat.max_le.mpr ⟨Nat.zero_le _, Nat.add_le_add_right hd 8⟩) bytes)
      (Nat.le_of_eq (Nat.add_right_comm stack 8 bytes))
  · intro _ _ hp f hf
    have := hc.inames hn f (by simpa [Impl.ForwardCall.X86_64.forwardAt, UpperLock.inames] using hf)
    exact (show _ ∧ ∀ g ∈ x :: xs, _ from hp).2 f (by simpa [slotOffs, List.mem_map, Function.comp_def] using this)

theorem keyGen_side {p : Params} (V : ShakeImpl p) (set : String) {a : Prog isa}
    (ha : stubCallee a VecLevel.sse.level ShakeImpl.room 48 = true)
    (hf : Fill V.T.level.level ShakeImpl.room a (Impl.SlhDsa.X86_64.Shake.keyGen p (fnsOf V set))) :
    calleeSide (Impl.SlhDsa.X86_64.Shake.keyGen p (fnsOf V set)) V.T.level.level 48 = true :=
  calleeSide_of_fill hf (by cases V.T.level <;> decide) ha

theorem keyGen_scrubbed_of {p : Params} (hp : KeyGen.Shake6 p) (V : ShakeImpl p) (module name set : String)
    (hside : calleeSide (Impl.SlhDsa.X86_64.Shake.keyGen p (fnsOf V set)) V.T.level.level 48 = true) :
    VerifiedScrubbed target (Impl.SlhDsa.X86_64.Shared.keyGen.body V.T.level p (fnsOf V set) set)
      ((keyGenApi p module name).contract (X86_64.abi.withFns (shakeNames (fnsOf V set))) 184) 0 :=
  verifiedScrubbedSlottedR (sig := keyGenSig p) (stack := 48) (bytes := 128) (j := 14) V.T.level
    (KeyGen.keyGen_verified hp V.T rfl V.W (by have := V.T.stack_le; omega) (by decide))
    (slotShake_slotted _ 14 [] _) (KeyGen.spSafe_of_nosp (KeyGen.keyGen_nosp hp.sz V.T rfl V.W)) hside
    (by show 4 ≤ 6; decide) rfl (by simp only [List.length_cons, List.length_nil]; decide) (by decide)
    (fun vs m₁ m₂ hl _ h => by
      match_len vs, hl with
      | [_, _, _, _], _ => exact h)
    (fun vs m₁ m₂ m' r hl _ hb h => by
      match_len vs, hl with
      | [seeds, sk, pk, sc], _ =>
        simp only [keyGenSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, Elem.size, Nat.mul_one] at hb
        show (Spec.Sha3.bytesAt m' sk p.skLen, Spec.Sha3.bytesAt m' pk p.pkLen) =
          keyGenInternal p (chunk (Spec.Sha3.bytesAt m₂ seeds (3 * p.n)) p.n 0)
            (chunk (Spec.Sha3.bytesAt m₂ seeds (3 * p.n)) p.n 1) (chunk (Spec.Sha3.bytesAt m₂ seeds (3 * p.n)) p.n 2)
        rw [KeyGen.bytesAt_of (Nat.le_refl _) hb.1]
        exact h)
    (fun vs m m₁ m₂ r hl _ hb h => by
      match_len vs, hl with
      | [seeds, sk, pk, sc], _ =>
        simp only [keyGenSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, Elem.size, Nat.mul_one] at hb
        show (Spec.Sha3.bytesAt m₂ sk p.skLen, Spec.Sha3.bytesAt m₂ pk p.pkLen) = _
        rw [KeyGen.bytesAt_of (Nat.le_refl _) hb.2.1, KeyGen.bytesAt_of (Nat.le_refl _) hb.2.2.1]
        exact h)
    (KeyGen.keyGen_verified hp V.T (f := fnsOf V set) rfl V.W (stack := 184) (by have := V.T.stack_le; omega) (by decide)).2.2
    (fun f hf vs m₁ m₂ hl _ hb _ => by
      obtain rfl := Option.some.inj hf
      match_len vs, hl with
      | [seeds, sk, pk, sc], _ =>
        simp only [keyGenSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, Elem.size, Nat.mul_one] at hb
        show leakBytes (keyGenInternal p (chunk (Spec.Sha3.bytesAt m₁ seeds (3 * p.n)) p.n 0)
            (chunk (Spec.Sha3.bytesAt m₁ seeds (3 * p.n)) p.n 1) (chunk (Spec.Sha3.bytesAt m₁ seeds (3 * p.n)) p.n 2)).2 =
          leakBytes (keyGenInternal p (chunk (Spec.Sha3.bytesAt m₂ seeds (3 * p.n)) p.n 0)
            (chunk (Spec.Sha3.bytesAt m₂ seeds (3 * p.n)) p.n 1) (chunk (Spec.Sha3.bytesAt m₂ seeds (3 * p.n)) p.n 2)).2
        rw [KeyGen.bytesAt_of (Nat.le_refl _) hb.1])

theorem keyGen_sideAll {p : Params} (hp : KeyGen.Shake6 p) (V : ShakeImpl p) (set : String) :
    calleeSide (Impl.SlhDsa.X86_64.Shake.keyGen p (fnsOf V set)) V.T.level.level 48 = true := by
  have := V.T.side
  have := V.wside
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact keyGen_side V set (a := KeyGen.stub128s) (by lit_decide) (by fill_calls)
  · exact keyGen_side V set (a := KeyGen.stub128f) (by lit_decide) (by fill_calls)
  · exact keyGen_side V set (a := KeyGen.stub192s) (by lit_decide) (by fill_calls)
  · exact keyGen_side V set (a := KeyGen.stub192f) (by lit_decide) (by fill_calls)
  · exact keyGen_side V set (a := KeyGen.stub256s) (by lit_decide) (by fill_calls)
  · exact keyGen_side V set (a := KeyGen.stub256f) (by lit_decide) (by fill_calls)

/-- Key generation's postcondition reads the memory on return only within the
key buffers. -/
theorem keyGen_postOut (p : Params) (x : String) (xs : List String) (stack : Nat) :
    PostOut (keyGenContract p (abi.withFns (x :: xs)) stack) 0 := by
  unfold keyGenContract
  exact
  PostOut.withFns (postOut_of_local_pre ScrubAbi.plain (fun vs m m₁ m₂ r hl _ hb h => by
      match_len vs, hl with
      | [seeds, sk, pk, sc], _ =>
        simp only [keyGenSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, Elem.size, Nat.mul_one] at hb
        show (Spec.Sha3.bytesAt m₂ sk p.skLen, Spec.Sha3.bytesAt m₂ pk p.pkLen) = _
        rw [KeyGen.bytesAt_of (Nat.le_refl _) hb.2.1, KeyGen.bytesAt_of (Nat.le_refl _) hb.2.2.1]
        exact h))

theorem keyGen_scrubbed {p : Params} (hp : KeyGen.Shake6 p) (V : ShakeImpl p) (module name set : String) :
    VerifiedScrubbed target (Impl.SlhDsa.X86_64.Shared.keyGen V.T.level p (fnsOf V set) set)
      ((keyGenApi p module name).contract (X86_64.abi.withFns (shakeNames (fnsOf V set))) (184 + 16)) 0 := by
  have hb : VerifiedScrubbed target (Impl.SlhDsa.X86_64.Shared.keyGen.body V.T.level p (fnsOf V set) set)
      (keyGenContract p (X86_64.abi.withFns (shakeNames (fnsOf V set))) 184) 0 :=
    keyGen_scrubbed_of hp V module name set (keyGen_sideAll hp V set)
  have ho := keyGen_postOut p (t4Name p.n V.T.sfx) [wotsSlotted V.wotsName] 184
  have hs := (KeyGen.keyGen_verified hp V.T (f := fnsOf V set) rfl V.W (stack := 200) (by have := V.T.stack_le; omega)
    (by decide)).2.2
  show VerifiedScrubbed target _ (keyGenContract p (X86_64.abi.withFns (shakeNames (fnsOf V set))) (184 + 16)) 0
  unfold keyGenContract at hb ho hs ⊢
  unfold Impl.SlhDsa.X86_64.Shared.keyGen.body at hb
  unfold Impl.SlhDsa.X86_64.Shared.keyGen
  exact framedSlottedR (stack := 48) (bytes := 128) hb (slotShake_slotted _ 14 [] _)
    ((slotShake_slotted _ 14 [] _).all (fun _ => rfl) (KeyGen.spSafe_of_nosp (KeyGen.keyGen_nosp hp.sz V.T rfl V.W)))
    (keyGen_sideAll hp V set) ho hs (by show 4 ≤ 6; decide) (by decide)

theorem keyGen_spSafe {p : Params} (hp : KeyGen.Shake6 p) (V : ShakeImpl p) (set : String) :
    (Impl.SlhDsa.X86_64.Shared.keyGen V.T.level p (fnsOf V set) set).all (fun i => !isa.writesSp i) = true := by
  unfold Impl.SlhDsa.X86_64.Shared.keyGen
  exact VG.X86_64.Scrub.framed_spSafe (scrubKs_spSafe (forwardAt_spSafe ((slotShake_slotted _ 14 [] _).all (fun _ => rfl)
    (KeyGen.spSafe_of_nosp (KeyGen.keyGen_nosp hp.sz V.T rfl V.W)))))

theorem keyGen128s_scrubbed (V : ShakeImpl shake_128s) :
    VerifiedScrubbed target (Impl.SlhDsa.X86_64.Shared.keyGen V.T.level shake_128s (fnsOf V "128s") "128s")
      (keyGenShake_128sApi.contract (X86_64.abi.withFns (shakeNames (fnsOf V "128s"))) (184 + 16)) 0 :=
  keyGen_scrubbed (.inl rfl) V _ _ "128s"

theorem keyGen128f_scrubbed (V : ShakeImpl shake_128f) :
    VerifiedScrubbed target (Impl.SlhDsa.X86_64.Shared.keyGen V.T.level shake_128f (fnsOf V "128f") "128f")
      (keyGenShake_128fApi.contract (X86_64.abi.withFns (shakeNames (fnsOf V "128f"))) (184 + 16)) 0 :=
  keyGen_scrubbed (.inr (.inl rfl)) V _ _ "128f"

theorem keyGen256s_scrubbed (V : ShakeImpl shake_256s) :
    VerifiedScrubbed target (Impl.SlhDsa.X86_64.Shared.keyGen V.T.level shake_256s (fnsOf V "256s") "256s")
      (keyGenShake_256sApi.contract (X86_64.abi.withFns (shakeNames (fnsOf V "256s"))) (184 + 16)) 0 :=
  keyGen_scrubbed (.inr (.inr (.inr (.inr (.inl rfl))))) V _ _ "256s"

end VG.Proof.SlhDsa.X86_64.Shared
