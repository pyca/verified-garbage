module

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
open VG.Impl.SlhDsa.X86_64.Shared (pushBytes slotC slotCL fnsShared t4Name)
open VG.Impl.Scrub.X86_64 (VecLevel)
open VG.Spec.SlhDsa

theorem pushBytes_spec {i : Instr} {e : Nat} (h : pushBytes i = some e) :
    i.frameBytes = e ∧ i.dynFrame = false := by
  unfold pushBytes at h
  split at h <;> simp_all [Instr.frameBytes, Instr.dynFrame]

/-- `slotCL` makes the calls of each function of `ts` calls through its slot. -/
theorem slotCL_slotted {slots : List (Nat × String)} {ts : List (String × Nat)} {j₀ : Nat} {rn : String → String}
    (hm : ∀ t j, (t, j) ∈ ts → (j, t) ∈ slots) :
    ∀ (c : Prog isa) (d : Nat), Slotted slots d c (slotCL ts j₀ rn d c)
  | .block _, _ => .refl _
  | .seq a b, d => .seq (slotCL_slotted hm a d) (slotCL_slotted hm b d)
  | .ite k a b, d => .ite k (slotCL_slotted hm a d) (slotCL_slotted hm b d)
  | .loop b k, d => .loop k (slotCL_slotted hm b d)
  | .call n b, d => by
    unfold slotCL
    split
    · rename_i t j he
      obtain ⟨hmem, ht⟩ : (t, j) ∈ ts ∧ ((t, j).1 == n) = true :=
        ⟨List.mem_of_find?_eq_some he, List.find?_some (p := fun x : String × Nat => x.fst == n) he⟩
      obtain rfl : t = n := by simpa using ht
      exact .slot b (hm _ _ hmem)
    · split
      · exact .call n _ (slotCL_slotted hm b (d + 8))
      · exact .refl _
  | .frame i b k, d => by
    unfold slotCL
    split
    · rename_i e he
      obtain ⟨h₁, h₂⟩ := pushBytes_spec he
      exact .frame i k (by rw [h₁]; exact slotCL_slotted hm b (d + e)) h₂
    · exact .refl _
  | .icall _ _ _ _, _ => .refl _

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
abbrev fnsOf {φ : Family} {n : Nat} (p : Params) (T : Thash4Impl φ n) (set : String) : Impl.SlhDsa.X86_64.Shake.Fns :=
  fnsShared p (t4Name p.n T.sfx) T.code set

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

theorem keyGen_side {p : Params} (T : Thash4Impl p.family p.n) (set : String) {a : Prog isa}
    (ha : stubCallee a VecLevel.sse.level (fun _ => 16) 48 = true)
    (hf : Fill T.level.level (fun _ => 16) a (Impl.SlhDsa.X86_64.Shake.keyGen p (fnsOf p T set))) :
    calleeSide (Impl.SlhDsa.X86_64.Shake.keyGen p (fnsOf p T set)) T.level.level 48 = true :=
  calleeSide_of_fill hf (by cases T.level <;> decide) ha

theorem keyGen_scrubbed_of {p : Params} (hp : KeyGen.Shake6 p) (T : Thash4Impl p.family p.n) (module name set : String)
    (hside : calleeSide (Impl.SlhDsa.X86_64.Shake.keyGen p (fnsOf p T set)) T.level.level 48 = true) :
    VerifiedScrubbed target (Impl.SlhDsa.X86_64.Shared.keyGen.body T.level p (fnsOf p T set) set)
      ((keyGenApi p module name).contract (X86_64.abi.withFns [t4Name p.n T.sfx]) 176) 0 :=
  verifiedScrubbedSlottedR (sig := keyGenSig p) (stack := 48) (bytes := 120) (j := 14) T.level
    (KeyGen.keyGen_verified hp T rfl (Wots4.wotsFn hp.sz T _) (by have := T.stack_le; omega) (by decide))
    (slotC_slotted (m := 14) _ 0) (KeyGen.spSafe_of_nosp (KeyGen.keyGen_nosp hp.sz T rfl (Wots4.wotsFn hp.sz T _))) hside
    (by show 4 ≤ 6; decide) rfl (by simp only [List.length_cons, List.length_nil]; decide) (by decide)
    (fun vs m₁ m₂ hl _ h => by
      match vs, hl with
      | [_, _, _, _], _ => exact h)
    (fun vs m₁ m₂ m' r hl _ hb h => by
      match vs, hl with
      | [seeds, sk, pk, sc], _ =>
        simp only [keyGenSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, Elem.size, Nat.mul_one] at hb
        show (Spec.Sha3.bytesAt m' sk p.skLen, Spec.Sha3.bytesAt m' pk p.pkLen) =
          keyGenInternal p (chunk (Spec.Sha3.bytesAt m₂ seeds (3 * p.n)) p.n 0)
            (chunk (Spec.Sha3.bytesAt m₂ seeds (3 * p.n)) p.n 1) (chunk (Spec.Sha3.bytesAt m₂ seeds (3 * p.n)) p.n 2)
        rw [KeyGen.bytesAt_of (Nat.le_refl _) hb.1]
        exact h)
    (fun vs m m₁ m₂ r hl _ hb h => by
      match vs, hl with
      | [seeds, sk, pk, sc], _ =>
        simp only [keyGenSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, Elem.size, Nat.mul_one] at hb
        show (Spec.Sha3.bytesAt m₂ sk p.skLen, Spec.Sha3.bytesAt m₂ pk p.pkLen) = _
        rw [KeyGen.bytesAt_of (Nat.le_refl _) hb.2.1, KeyGen.bytesAt_of (Nat.le_refl _) hb.2.2.1]
        exact h)
    (KeyGen.keyGen_verified hp T (f := fnsOf p T set) rfl (Wots4.wotsFn hp.sz T _) (stack := 176) (by have := T.stack_le; omega) (by decide)).2.2
    (fun f hf vs m₁ m₂ hl _ hb _ => by
      obtain rfl := Option.some.inj hf
      match vs, hl with
      | [seeds, sk, pk, sc], _ =>
        simp only [keyGenSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, Elem.size, Nat.mul_one] at hb
        show leakBytes (keyGenInternal p (chunk (Spec.Sha3.bytesAt m₁ seeds (3 * p.n)) p.n 0)
            (chunk (Spec.Sha3.bytesAt m₁ seeds (3 * p.n)) p.n 1) (chunk (Spec.Sha3.bytesAt m₁ seeds (3 * p.n)) p.n 2)).2 =
          leakBytes (keyGenInternal p (chunk (Spec.Sha3.bytesAt m₂ seeds (3 * p.n)) p.n 0)
            (chunk (Spec.Sha3.bytesAt m₂ seeds (3 * p.n)) p.n 1) (chunk (Spec.Sha3.bytesAt m₂ seeds (3 * p.n)) p.n 2)).2
        rw [KeyGen.bytesAt_of (Nat.le_refl _) hb.1])

theorem keyGen_sideAll {p : Params} (hp : KeyGen.Shake6 p) (T : Thash4Impl p.family p.n) (set : String) :
    calleeSide (Impl.SlhDsa.X86_64.Shake.keyGen p (fnsOf p T set)) T.level.level 48 = true := by
  have := T.side
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact keyGen_side T set (a := KeyGen.stub128s) (by lit_decide) (by fill_calls)
  · exact keyGen_side T set (a := KeyGen.stub128f) (by lit_decide) (by fill_calls)
  · exact keyGen_side T set (a := KeyGen.stub192s) (by lit_decide) (by fill_calls)
  · exact keyGen_side T set (a := KeyGen.stub192f) (by lit_decide) (by fill_calls)
  · exact keyGen_side T set (a := KeyGen.stub256s) (by lit_decide) (by fill_calls)
  · exact keyGen_side T set (a := KeyGen.stub256f) (by lit_decide) (by fill_calls)

/-- Key generation's postcondition reads the memory on return only within the
key buffers. -/
theorem keyGen_postOut (p : Params) (x : String) (stack : Nat) :
    PostOut (keyGenContract p (abi.withFns [x]) stack) 0 := by
  unfold keyGenContract
  exact
  PostOut.withFns (postOut_of_local_pre ScrubAbi.plain (fun vs m m₁ m₂ r hl _ hb h => by
      match vs, hl with
      | [seeds, sk, pk, sc], _ =>
        simp only [keyGenSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, Elem.size, Nat.mul_one] at hb
        show (Spec.Sha3.bytesAt m₂ sk p.skLen, Spec.Sha3.bytesAt m₂ pk p.pkLen) = _
        rw [KeyGen.bytesAt_of (Nat.le_refl _) hb.2.1, KeyGen.bytesAt_of (Nat.le_refl _) hb.2.2.1]
        exact h))

theorem keyGen_scrubbed {p : Params} (hp : KeyGen.Shake6 p) (T : Thash4Impl p.family p.n) (module name set : String) :
    VerifiedScrubbed target (Impl.SlhDsa.X86_64.Shared.keyGen T.level p (fnsOf p T set) set)
      ((keyGenApi p module name).contract (X86_64.abi.withFns [t4Name p.n T.sfx]) (176 + 16)) 0 := by
  have hb : VerifiedScrubbed target (Impl.SlhDsa.X86_64.Shared.keyGen.body T.level p (fnsOf p T set) set)
      (keyGenContract p (X86_64.abi.withFns [t4Name p.n T.sfx]) 176) 0 :=
    keyGen_scrubbed_of hp T module name set (keyGen_sideAll hp T set)
  have ho := keyGen_postOut p (t4Name p.n T.sfx) 176
  have hs := (KeyGen.keyGen_verified hp T (f := fnsOf p T set) rfl (Wots4.wotsFn hp.sz T _) (stack := 192) (by have := T.stack_le; omega)
    (by decide)).2.2
  show VerifiedScrubbed target _ (keyGenContract p (X86_64.abi.withFns [t4Name p.n T.sfx]) (176 + 16)) 0
  unfold keyGenContract at hb ho hs ⊢
  unfold Impl.SlhDsa.X86_64.Shared.keyGen.body at hb
  unfold Impl.SlhDsa.X86_64.Shared.keyGen
  exact framedSlottedR (stack := 48) (bytes := 120) hb (slotC_slotted (m := 14) _ 0)
    ((slotC_slotted (m := 14) _ 0).all (fun _ => rfl) (KeyGen.spSafe_of_nosp (KeyGen.keyGen_nosp hp.sz T rfl (Wots4.wotsFn hp.sz T _))))
    (keyGen_sideAll hp T set) ho hs (by show 4 ≤ 6; decide) (by decide)

theorem keyGen_spSafe {p : Params} (hp : KeyGen.Shake6 p) (T : Thash4Impl p.family p.n) (set : String) :
    (Impl.SlhDsa.X86_64.Shared.keyGen T.level p (fnsOf p T set) set).all (fun i => !isa.writesSp i) = true := by
  unfold Impl.SlhDsa.X86_64.Shared.keyGen
  exact VG.X86_64.Scrub.framed_spSafe (scrubKs_spSafe (forwardAt_spSafe ((slotC_slotted (m := 14) _ 0).all (fun _ => rfl)
    (KeyGen.spSafe_of_nosp (KeyGen.keyGen_nosp hp.sz T rfl (Wots4.wotsFn hp.sz T _))))))

theorem keyGen128s_scrubbed (T : Thash4Impl .shake 16) :
    VerifiedScrubbed target (Impl.SlhDsa.X86_64.Shared.keyGen T.level shake_128s (fnsOf shake_128s T "128s") "128s")
      (keyGenShake_128sApi.contract (X86_64.abi.withFns [t4Name 16 T.sfx]) (176 + 16)) 0 :=
  keyGen_scrubbed (.inl rfl) T _ _ "128s"

theorem keyGen128f_scrubbed (T : Thash4Impl .shake 16) :
    VerifiedScrubbed target (Impl.SlhDsa.X86_64.Shared.keyGen T.level shake_128f (fnsOf shake_128f T "128f") "128f")
      (keyGenShake_128fApi.contract (X86_64.abi.withFns [t4Name 16 T.sfx]) (176 + 16)) 0 :=
  keyGen_scrubbed (.inr (.inl rfl)) T _ _ "128f"

theorem keyGen256s_scrubbed (T : Thash4Impl .shake 32) :
    VerifiedScrubbed target (Impl.SlhDsa.X86_64.Shared.keyGen T.level shake_256s (fnsOf shake_256s T "256s") "256s")
      (keyGenShake_256sApi.contract (X86_64.abi.withFns [t4Name 32 T.sfx]) (176 + 16)) 0 :=
  keyGen_scrubbed (.inr (.inr (.inr (.inr (.inl rfl))))) T _ _ "256s"

end VG.Proof.SlhDsa.X86_64.Shared
