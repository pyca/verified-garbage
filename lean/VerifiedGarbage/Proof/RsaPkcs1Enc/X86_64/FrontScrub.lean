module

public import VerifiedGarbage.Proof.RsaPkcs1Enc.Contract
public import VerifiedGarbage.Impl.RsaPkcs1Enc.X86_64.Front
public import VerifiedGarbage.Proof.RsaPkcs1Enc.X86_64.Front
public import VerifiedGarbage.Proof.RsaPkcs1Enc.X86_64.Scrub
public import VerifiedGarbage.Proof.Framework.X86_64.SlotCalls
import VerifiedGarbage.Proof.Sha256.X86_64.Lit
import VerifiedGarbage.Proof.Framework.Lit

/-!
# `vg_rsa_pkcs1_decrypt_precomputed` on x86-64, without secret residue

The function as emitted (`Impl.RsaPkcs1Enc.X86_64.Fn.decryptPrecomputed`)
over any implementation of SHA-256's compression function and of the private
CRT operation: `Front.code`, calling `vg_rsa_pkcs1_decrypt_precomputed_body`'s
code before its cleanup as an internal function of its own (`bodyName`), then
the cleanup of the 3784 bytes of stack it and its callee use, at the level of
the callee's cleanup. Its code is its code with a stub for the callee
(`frontStub`), evaluated once, and the callee's code meets what the cleanup
needs of a callee (`calleeSide`) by what `Scrub.lean` evaluates of
decryption's code with stubs (`dec_stub0`, `dec_stub112`, `dec_stub560`).
-/

-- separate module: the kernel's evaluation of the cleanup's side condition, which a registration file may not hold

@[expose] public section

namespace VG.Proof.RsaPkcs1Enc.X86_64.Front

open VG VG.X86_64 VG.X86_64.Scrub VG.Impl.Scrub.X86_64 VG.Proof.Rsa.X86_64
open VG.Proof.RsaPkcs1Enc.X86_64.Scrub (decStub decLevel dec_fill dec_stub0 dec_stub112 dec_stub560 init_side)

/-- `vg_rsa_pkcs1_decrypt_precomputed_body`'s code before its cleanup, over `h`
and `c`. -/
abbrev decCode (h : Proof.Sha256.X86_64.Compress) (c : CrtImpl) : Prog isa :=
  Impl.RsaPkcs1Enc.X86_64.Decrypt.codeP (Dec.HH h) (Dec.privNameP c) (Dec.privCodeP c)

/-- The function's code with a stub in its callee's place. -/
def frontStub : Prog isa := Impl.RsaPkcs1Enc.X86_64.Front.code "body" (.block [])

/-- The stack the callee needs. -/
def frontStack : String → Nat := fun _ => 3480

theorem front_stub : stubSide frontStub VecLevel.sse.level frontStack 3784 [] = true := by lit_decide

theorem stubCallee_of_side {a : Prog isa} {k : Nat} {n : String → Nat} {m : Nat}
    (h : stubSide a k n m [] = true) : stubCallee a k n m = true := by
  simp only [stubSide, stubCallee, tablesCall, lvAll_eq, Bool.and_eq_true] at h ⊢
  refine ⟨h.1, ?_⟩
  obtain ⟨-, hi⟩ := h
  rw [List.isEmpty_iff]
  rw [List.all_eq_true] at hi
  match hn : UpperLock.inames a, hi with
  | [], _ => rfl
  | f :: _, hi => exact absurd (of_decide_eq_true (hi f (List.mem_cons_self ..))) (by simp [tableFns])

/-- What the cleanup needs of the callee, at the level of decryption's
cleanup. -/
theorem dec_side (h : Proof.Sha256.X86_64.Compress) (c : CrtImpl) :
    calleeSide (decCode h c) (decLevel h c).level 3480 = true := by
  have hk₁ := level_join_left h.level (c.level.join c.pubOp.level)
  have hk₂ := level_join_right h.level (c.level.join c.pubOp.level)
  have hh := calleeSide_mono hk₁ (Nat.le_refl _) h.side
  have hc := calleeSide_mono (Nat.le_trans (level_join_left _ _) hk₂) (Nat.le_refl _) c.sideP
  have hp := calleeSide_mono (Nat.le_trans (level_join_right _ _) hk₂) (Nat.le_refl _) c.pubOp.side
  have hi : calleeSide Impl.Sha256.X86_64.Stream.init (decLevel h c).level 0 = true :=
    calleeSide_mono (Nat.zero_le _) (Nat.le_refl _) init_side
  rcases h.hso with e | e | e
  · exact calleeSide_of_fill (dec_fill h c e hh hi hc hp) (Nat.zero_le _) (stubCallee_of_side dec_stub0)
  · exact calleeSide_of_fill (dec_fill h c e hh hi hc hp) (Nat.zero_le _) (stubCallee_of_side dec_stub112)
  · exact calleeSide_of_fill (dec_fill h c e hh hi hc hp) (Nat.zero_le _) (stubCallee_of_side dec_stub560)

theorem dec_depth (h : Proof.Sha256.X86_64.Compress) (c : CrtImpl) : (decCode h c).x86_64Depth ≤ 3480 := by
  have := dec_side h c
  simp only [calleeSide_eq, lvAll_eq, Bool.and_eq_true, decide_eq_true_eq] at this
  exact this.1.1

/-- It writes `rsp` only in its frames, and its callee's. -/
theorem front_spSafe {name : String} {callee : Prog isa} (h : callee.all (fun i => !isa.writesSp i) = true) :
    (Impl.RsaPkcs1Enc.X86_64.Front.code name callee).all (fun i => !isa.writesSp i) = true := by
  simp only [Impl.RsaPkcs1Enc.X86_64.Front.code, Impl.RsaPkcs1Enc.X86_64.Front.body,
    Impl.RsaPkcs1Enc.X86_64.Front.tail, Impl.RsaPkcs1Enc.X86_64.Front.toBuf, Impl.Mgf1.X86_64.seqs, Code.all, h,
    Bool.true_and]
  decide

/-! ## The calls through slots -/

section
open VG.Impl.RsaPkcs1Enc.X86_64.Decrypt
open VG.Impl.RsaPkcs1Enc.X86_64.Fn (slotCall shared fns)

/-- The slots of the functions that `shared` calls through them. -/
abbrev slots (h : Proof.Sha256.X86_64.Compress) (c : CrtImpl) : List (Nat × String) :=
  slotOffs 19 (fns (Dec.HH h) (Dec.privNameP c))

/-- The code that `shared` is, with direct calls. -/
abbrev direct (h : Proof.Sha256.X86_64.Compress) (c : CrtImpl) : Prog isa :=
  Impl.RsaPkcs1Enc.X86_64.Front.code "vg_rsa_pkcs1_decrypt_precomputed_body" (decCode h c)

theorem slotted (h : Proof.Sha256.X86_64.Compress) (c : CrtImpl) :
    Slotted (slots h c) 0 (direct h c) (shared (Dec.HH h) (Dec.privNameP c) (Dec.privCodeP c)) := by
  have s0 : ∀ b, Slotted (slots h c) (0 + 296 + 8 + 216) (.call (Dec.privNameP c) b)
      (slotCall 0 (Dec.privNameP c) b) := fun b => .slot b (.head _)
  have s1 : ∀ b, Slotted (slots h c) (0 + 296 + 8 + 216) (.call (Dec.HH h).updN b)
      (slotCall 1 (Dec.HH h).updN b) := fun b => .slot b (.tail _ (.head _))
  have s2 : ∀ b, Slotted (slots h c) (0 + 296 + 8 + 216) (.call (Dec.HH h).finN b)
      (slotCall 2 (Dec.HH h).finN b) := fun b => .slot b (.tail _ (.tail _ (.head _)))
  have s3 : ∀ b, Slotted (slots h c) (0 + 296 + 8 + 216) (.call (Dec.HH h).hmacInitN b)
      (slotCall 3 (Dec.HH h).hmacInitN b) := fun b => .slot b (.tail _ (.tail _ (.tail _ (.head _))))
  have s4 : ∀ b, Slotted (slots h c) (0 + 296 + 8 + 216) (.call (Dec.HH h).hmacFinN b)
      (slotCall 4 (Dec.HH h).hmacFinN b) := fun b => .slot b (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  have hp : ∀ l n d k, Slotted (slots h c) (0 + 296 + 8 + 216) (prfBody (Dec.HH h) l n d k)
      (prfBody (Dec.HH h) l n d k slotCall) := fun _ _ _ _ =>
    .seq (.refl _) (.seq (.refl _) (.seq (.refl _) (.seq (s3 _) (.seq (.refl _) (.seq (s1 _) (.seq (.refl _)
      (.seq (s4 _) (.refl _))))))))
  refine .frame _ _ (.seq (.refl _) (.seq (.call _ _ (.frame _ _ (.seq (.refl _) (.seq (.seq (s0 _) (.refl _)) ?_))))
    (.refl _)))
  refine .seq (.refl _) (.seq ?_ (.seq ?_ (.seq ?_ (.seq ?_ (.refl _)))))
  · exact .seq (.refl _) (.seq (.refl _) (.seq (.refl _) (.seq (s1 _) (.seq (.refl _) (s2 _)))))
  · exact .seq (.refl _) (.seq (s3 _) (.seq (.refl _) (.seq (s1 _) (.seq (.refl _) (s4 _)))))
  · exact .seq (.refl _) (.loop _ (hp _ _ _ _))
  · exact .seq (.refl _) (.loop _ (hp _ _ _ _))

theorem front_fill (h : Proof.Sha256.X86_64.Compress) (c : CrtImpl) :
    Fill (decLevel h c).level frontStack frontStub (direct h c) := by
  refine Fill.frame _ _ (Fill.seq (Fill.block _) (Fill.seq (Fill.hole _ _ (dec_side h c)) (Fill.seq (Fill.block _) ?_)))
  unfold Impl.RsaPkcs1Enc.X86_64.Front.tail Impl.RsaPkcs1Enc.X86_64.Front.toBuf
  fill_calls

/-- What the cleanup needs of `shared`'s code with direct calls. -/
theorem direct_side (h : Proof.Sha256.X86_64.Compress) (c : CrtImpl) :
    calleeSide (direct h c) (decLevel h c).level 3784 = true :=
  calleeSide_of_fill (front_fill h c) (Nat.zero_le _) (stubCallee_of_side front_stub)

end

/-! ## The function -/

/-- Under `preP`, `postFP` reads the memory on return only in `out` and
`msg_len`. -/
theorem postFP_out : ∀ vs m m₁ m₂ r, vs.length = (sig.words abi.ptrBits).length →
    Curry.apply (sig.words abi.ptrBits) preP vs m →
    (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
    Curry.apply (sig.words abi.ptrBits) postFP vs m m₁ r → Curry.apply (sig.words abi.ptrBits) postFP vs m m₂ r := by
  intro vs m m₁ m₂ r hlen hpre hb h
  obtain ⟨o, oL, ml, n, nL, e, eL, d, dL, i, iL, p, pL, q, qL, dp, dpL, dq, dqL, qi, qiL, sc, scL, pre, preL, rfl⟩ :=
    vs25 hlen
  simp only [sig, Proof.RsaPkcs1Enc.decryptPrecomputedBodySig, Proof.RsaPkcs1Enc.decryptSig, Sig.bufs, List.cons_append,
    List.nil_append, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Elem.size,
    Nat.mul_one] at hb
  obtain ⟨bo, bm, -⟩ := hb
  replace hpre : preP o oL ml n nL e eL d dL i iL p pL q qL dp dpL dq dqL qi qiL sc scL pre preL m := hpre
  simp only [preP, toNat_ptr] at hpre
  have hol := hpre.2.1
  replace h : postFP o oL ml n nL e eL d dL i iL p pL q qL dp dpL dq dqL qi qiL sc scL pre preL m m₁ r := h
  show postFP o oL ml n nL e eL d dL i iL p pL q qL dp dpL dq dqL qi qiL sc scL pre preL m m₂ r
  simp only [postFP, toNat_ptr] at h ⊢
  have hby : Spec.Rsa.bytesAt m₂ o nL.toNat = Spec.Rsa.bytesAt m₁ o nL.toNat :=
    bytes_ag (k := nL.toNat) bo (by omega_arith)
  have hw : Spec.Rsa.wordsAt m₂ ml 1 = Spec.Rsa.wordsAt m₁ ml 1 := words_ag (k := 1) bm (by omega_arith)
  revert h
  generalize Spec.RsaPkcs1Enc.decrypt _ _ _ _ _ _ _ _ _ = oc
  cases oc <;> simp only [Spec.RsaPkcs1Enc.writtenMsg, hby, hw] <;> exact id

/-- The postcondition reads the memory on return only in `out` and
`msg_len`. -/
theorem front_postOut (stack : Nat) :
    VG.X86_64.Scrub.PostOut (Spec.RsaPkcs1Enc.decryptPrecomputedContract abi stack)
      (Proof.RsaPkcs1Enc.decryptPrecomputedBodySig.retBits 64) := by
  rw [fK_eq]
  exact VG.X86_64.Scrub.postOut_of_local_pre (leak := some _) VG.X86_64.Scrub.ScrubAbi.plain postFP_out

/-- Under `preP`, `postFP` reads the memory on entry only in the buffers. -/
theorem postFP_in : ∀ vs m₁ m₂ m' r, vs.length = (sig.words abi.ptrBits).length →
    Curry.apply (sig.words abi.ptrBits) preP vs m₂ →
    (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
    Curry.apply (sig.words abi.ptrBits) postFP vs m₁ m' r → Curry.apply (sig.words abi.ptrBits) postFP vs m₂ m' r := by
  intro vs m₁ m₂ m' r hl hp hb h
  obtain ⟨o, oL, ml, n, nL, e, eL, d, dL, i, iL, p, pL, q, qL, dp, dpL, dq, dqL, qi, qiL, sc, scL, pre, preL, rfl⟩ :=
    vs25 hl
  simp only [sig, Proof.RsaPkcs1Enc.decryptPrecomputedBodySig, Proof.RsaPkcs1Enc.decryptSig, Sig.bufs, List.cons_append,
    List.nil_append, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Elem.size,
    Nat.mul_one] at hb
  obtain ⟨-, -, bn, be, bd, bi, bp, bq, bdp, bdq, bqi, -, -⟩ := hb
  replace hp : preP o oL ml n nL e eL d dL i iL p pL q qL dp dpL dq dqL qi qiL sc scL pre preL m₂ := hp
  simp only [preP, toNat_ptr] at hp
  obtain ⟨-, -, hiL, -, -, -, -, -, -, -, -, hdpL, hqiL, hdqL, -⟩ := hp
  replace h : postFP o oL ml n nL e eL d dL i iL p pL q qL dp dpL dq dqL qi qiL sc scL pre preL m₁ m' r := h
  show postFP o oL ml n nL e eL d dL i iL p pL q qL dp dpL dq dqL qi qiL sc scL pre preL m₂ m' r
  simp only [postFP, toNat_ptr] at h ⊢
  rw [bytes_ag (k := nL.toNat) bn (by omega_arith), bytes_ag (k := eL.toNat) be (by omega_arith),
    bytes_ag (k := dL.toNat) bd (by omega_arith), bytes_ag (k := pL.toNat) bp (by omega_arith),
    bytes_ag (k := qL.toNat) bq (by omega_arith), bytes_ag (k := pL.toNat) bdp (by omega_arith),
    bytes_ag (k := qL.toNat) bdq (by omega_arith), bytes_ag (k := pL.toNat) bqi (by omega_arith),
    bytes_ag (k := nL.toNat) bi (by omega_arith)]
  exact h

section
open VG.Impl.RsaPkcs1Enc.X86_64.Fn (shared fns)

/-- `vg_rsa_pkcs1_decrypt_precomputed` over `h` and `c`, before its cleanup. -/
abbrev plain (h : Proof.Sha256.X86_64.Compress) (c : CrtImpl) : Prog isa :=
  Impl.ForwardCall.X86_64.forwardS 200 19 (fns (Dec.HH h) (Dec.privNameP c)) "vg_rsa_pkcs1_decrypt_precomputed_shared"
    (shared (Dec.HH h) (Dec.privNameP c) (Dec.privCodeP c))

theorem plain_spSafe (h : Proof.Sha256.X86_64.Compress) (c : CrtImpl) :
    (plain h c).all (fun i => !isa.writesSp i) = true :=
  forwardS_spSafe ((slotted h c).all (fun _ => rfl) (front_spSafe (Dec.decP_spSafe h c)))

/-- `Spec.RsaPkcs1Enc.decryptPrecomputedApi`'s function as emitted over
`h` and `c` meets its contract in constant time and returns without secret
residue. -/
theorem front_scrubbed (h : Proof.Sha256.X86_64.Compress) (c : CrtImpl) :
    VerifiedScrubbed target
      (Impl.RsaPkcs1Enc.X86_64.Fn.decryptPrecomputed (decLevel h c) (Dec.HH h) (Dec.privNameP c) (Dec.privCodeP c))
      (Spec.RsaPkcs1Enc.decryptPrecomputedApi.contract (X86_64.abi.withFns (fns (Dec.HH h) (Dec.privNameP c))) 3992)
      32 :=
  verifiedScrubbedSlotted (sig := sig) (stack := 3784) (bytes := 200) (decLevel h c)
    (front_verified (Dec.decryptPrecomputed_verified h c) (Dec.decP_spSafe h c) (dec_depth h c)) (slotted h c)
    (front_spSafe (Dec.decP_spSafe h c)) (direct_side h c) hk
    (by simp only [List.length_cons, List.length_nil]; decide) (by decide) preP_local
    (fun vs m₁ m₂ m' r hl hp hb _ => postFP_in vs m₁ m₂ m' r hl hp hb)
    (fun vs m m₁ m₂ r hl hp hb _ => postFP_out vs m m₁ m₂ r hl hp hb) satF'
    (fun f hf vs m₁ m₂ hl hp hb _ => by
      obtain rfl := Option.some.inj hf
      exact (leakP_local hl hp fun b hb' a ha => (hb b hb' a ha).symm).symm)
    (front_postOut _)

theorem front_scrubbed_spSafe (h : Proof.Sha256.X86_64.Compress) (c : CrtImpl) :
    (Impl.RsaPkcs1Enc.X86_64.Fn.decryptPrecomputed (decLevel h c) (Dec.HH h) (Dec.privNameP c) (Dec.privCodeP c)).all
      (fun i => !isa.writesSp i) = true :=
  scrubKs_spSafe (plain_spSafe h c)

end

end VG.Proof.RsaPkcs1Enc.X86_64.Front
