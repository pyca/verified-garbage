module

public import VerifiedGarbage.Impl.Ffdh.X86_64.Cached
public import VerifiedGarbage.Impl.Ffdh.X86_64.Fn
public import VerifiedGarbage.Impl.Ffdh.X86_64.KeyGeneration.Search
public import VerifiedGarbage.Proof.Ffdh.ParameterPublic
public import VerifiedGarbage.Proof.Ffdh.X86_64.Cached.PrecomputeVerified
public import VerifiedGarbage.Proof.Ffdh.X86_64.Cached.SearchProof.Attempt
public import VerifiedGarbage.Proof.Ffdh.X86_64.Cached.SearchProof.AttemptRun
public import VerifiedGarbage.Proof.Ffdh.X86_64.Cached.SearchProof.Branch
public import VerifiedGarbage.Proof.Ffdh.X86_64.Cached.SearchProof.Classify
public import VerifiedGarbage.Proof.Ffdh.X86_64.Cached.SearchProof.Data
public import VerifiedGarbage.Proof.Ffdh.X86_64.Generation.SearchVerified
public import VerifiedGarbage.Proof.Ffdh.X86_64.Scrub
public import VerifiedGarbage.Proof.Framework.Contract
public import VerifiedGarbage.Proof.Framework.X86_64.ScrubFillG
public import VerifiedGarbage.Proof.Framework.X86_64.SlotCalls
public import VerifiedGarbage.Proof.RsaKeyGen.Slots
public import VerifiedGarbage.Proof.RsaKeyGen.Table
public import VerifiedGarbage.Spec.Ffdh.CachedKeyGenerationContract
import Batteries.Logic
import VerifiedGarbage.Proof.Bignum.X86_64.Template
import VerifiedGarbage.Proof.Ffdh.CachedSat
import VerifiedGarbage.Proof.Ffdh.X86_64.Cached.SearchProof.AttemptCT
import VerifiedGarbage.Proof.Ffdh.X86_64.Cached.SearchProof.AttemptStep
import VerifiedGarbage.Proof.Ffdh.X86_64.Cached.SearchProof.Exits
import VerifiedGarbage.Proof.Ffdh.X86_64.Cached.SearchProof.Guards
import VerifiedGarbage.Proof.Ffdh.X86_64.Cached.SearchProof.Layout
import VerifiedGarbage.Proof.Ffdh.X86_64.Cached.SearchProof.Outputs
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.RelCTAssoc
import VerifiedGarbage.Proof.Framework.X86_64.SlottedTac
import VerifiedGarbage.Proof.RsaKeyGen.Hdr
meta import VerifiedGarbage.Impl.Ffdh.X86_64.KeyGeneration.Search
meta import VerifiedGarbage.Proof.Ffdh.X86_64.Cached.SearchProof.Attempt
meta import VerifiedGarbage.Proof.Ffdh.X86_64.Cached.SearchProof.AttemptCT
meta import VerifiedGarbage.Proof.Ffdh.X86_64.Cached.SearchProof.Branch
meta import VerifiedGarbage.Proof.Ffdh.X86_64.Cached.SearchProof.Data
meta import VerifiedGarbage.Proof.Ffdh.X86_64.Cached.SearchProof.Guards
meta import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.Framework.RelCTAssoc
meta import VerifiedGarbage.Proof.RsaKeyGen.Hdr
meta import VerifiedGarbage.TCB.X86_64.Target

/-! ### `Ffdh.X86_64.Cached.SearchProof.Loop`, which this module and modules that import it used -/

section

/-! # Total correctness of the key-generation controller's loop -/

@[expose] public section

namespace VG.Proof.Ffdh.X86_64.Cached.SearchProof

open VG VG.X86_64 VG.Proof.Bignum VG.Proof.Bignum.X86_64 VG.Proof.MlKem.X86_64 VG.Proof.MillerRabin.X86_64
open VG.Proof.Ffdh.GenerationSearch
open VG.Impl.Ffdh.X86_64.KeyGeneration.Search hiding attemptRun attemptOrRequest iteration code
open VG.Impl.Ffdh.X86_64.Cached.Search

/-- A finished search's state depends on its result's outcome and octets
consumed, not on its statuses. -/
theorem KeyDone.congr {p : KeyPublic} {original s : State} {r r' : Spec.Ffdh.KeySearchResult}
    (h : KeyDone p original r s) (ho : r.outcome = r'.outcome) (hu : r.used = r'.used) :
    KeyDone p original r' s := by
  have hs : r.status = r'.status := by unfold Spec.Ffdh.KeySearchResult.status; rw [ho]
  have hr : r.retries = r'.retries := by unfold Spec.Ffdh.KeySearchResult.retries; rw [ho]
  refine ⟨h.input, h.rd, h.wr, h.rsp, h.r12, h.saved, h.savedR12, h.usedPtr,
    by rw [← hu]; exact h.used, by rw [← hs]; exact h.status, ?_, ?_⟩
  · rw [h.policy]; unfold KeyPublic.policy; rw [hs, hr]
  · have ho' := h.output; unfold KeyOutput at ho' ⊢; rw [← ho]; exact ho'

/-- The loop's state: the search from octet `used`, with `keys` and `scalars`
left, leads to the expected result. -/
def KeyInvariant (p : KeyPublic) (original : State) (expected : Spec.Ffdh.KeySearchResult)
    (n : Nat) (s : State) : Prop :=
  ∃ used keys scalars, n = 128 * keys + scalars + 1 ∧ KeyLive p original used keys scalars s ∧
    expected.outcome = (p.tail (keyRand original) used keys scalars).outcome ∧
    expected.used = (p.tail (keyRand original) used keys scalars).used

theorem key_iteration (v : RoundImpl) {p : KeyPublic} {original s : State}
    {expected : Spec.Ffdh.KeySearchResult} {n : Nat}
    (h : KeyInvariant p original expected n s) :
    WP isa (iteration (attemptCall v)) s fun t =>
      (eval .e t = some false ∧ KeyDone p original expected t) ∨
      (eval .e t = some true ∧ ∃ m < n, KeyInvariant p original expected m t) := by
  obtain ⟨used, keys, scalars, hn, h, ho, hu⟩ := h
  have hlen : (keyRand original).length = p.randLen := by
    rw [← h.random]; simp only [Spec.Rsa.bytesAt, List.length_map, List.length_range]
  have done : ∀ (r : Spec.Ffdh.KeySearchResult) t, KeyDone p original r t →
      r.outcome = (p.tail (keyRand original) used keys scalars).outcome →
      r.used = (p.tail (keyRand original) used keys scalars).used →
      WP isa (.block [.mov .rax (.mem (field 14)), .alu .cmp .rax (.imm 4)]) t fun t =>
        (eval .e t = some false ∧ KeyDone p original expected t) ∨
        (eval .e t = some true ∧ ∃ m < n, KeyInvariant p original expected m t) :=
    fun _ _ hd hro hru => WP.mono (done_loop_guard hd) fun _ ⟨hq, hdq⟩ =>
      Or.inl ⟨hq, hdq.congr (hro.trans ho.symm) (hru.trans hu.symm)⟩
  unfold iteration
  change WP isa (.seq _ (.seq _ _)) s _
  refine WP.seq (WP.mono (keys_guard h) fun u ⟨hu1, he⟩ => ?_)
  apply WP.seq
  refine WP.ite (decide (keys = 0)) he ?_ ?_
  · intro hz
    have hz' := of_decide_eq_true hz
    refine WP.mono (key_exhausted hu1) fun t ht => done _ t ht ?_ ?_ <;>
      simp only [KeyPublic.tail, keyTail_exhausted (Or.inl hz')]
  intro hnz
  have hk : keys ≠ 0 := of_decide_eq_false hnz
  refine WP.seq (WP.mono (scalars_guard hu1) fun u ⟨hu2, he2⟩ => ?_)
  refine WP.ite (decide (scalars = 0)) he2 ?_ ?_
  · intro hz
    have hz' := of_decide_eq_true hz
    refine WP.mono (key_exhausted hu2) fun t ht => done _ t ht ?_ ?_ <;>
      simp only [KeyPublic.tail, keyTail_exhausted (Or.inr hz')]
  intro hnz2
  have hs : scalars ≠ 0 := of_decide_eq_false hnz2
  unfold attemptOrRequest
  refine WP.seq (WP.mono (room_guard hu2) fun u ⟨hu3, hb⟩ => ?_)
  refine WP.ite _ hb ?_ ?_
  · intro hshort
    have hr : (keyRand original).length - used < p.len := by
      rw [hlen]; exact of_decide_eq_true hshort
    refine WP.mono (key_request hu3) fun t ht => done _ t ht ?_ ?_ <;>
      simp only [KeyPublic.tail, keyTail_short hk hs hr]
  intro hlong
  have hroom : used + p.len ≤ p.randLen := by
    have := of_decide_eq_false hlong; have := h.used_le; omega_arith
  have hr : p.len ≤ (keyRand original).length - used := by rw [hlen]; omega_using [hroom]
  refine WP.seq (WP.mono (key_attempt_run v hu3 hroom) fun t ⟨ht, hp⟩ => ?_)
  refine WP.mono (key_classify ht hroom (Nat.pos_of_ne_zero hk) (Nat.pos_of_ne_zero hs) hp)
    fun q hq => ?_
  rcases attemptStatus_cases (policy := .cached) p.a p.len ((keyRand original).drop used) with h1 | h2 | h3
  · simp only [KeyClassified, h1, ite_true] at hq
    refine done _ q hq ?_ ?_ <;> simp only [KeyPublic.tail, keyTail_accepted hk hs hr h1] <;> rfl
  · simp only [KeyClassified, h2, Nat.reduceEqDiff, ite_true, ite_false] at hq
    refine WP.mono (live_loop_guard hq.1 hq.2) fun z ⟨hz, hzl⟩ => Or.inr ⟨hz, _, ?_,
      used + p.len, keys, scalars - 1, rfl, hzl, ?_, ?_⟩
    · omega_using [hn, hs]
    · rw [ho]; simp only [KeyPublic.tail, keyTail_scalar hk hs hr h2]
    · rw [hu]; simp only [KeyPublic.tail, keyTail_scalar hk hs hr h2]
  · simp only [KeyClassified, h3, Nat.reduceEqDiff, ite_false] at hq
    refine WP.mono (live_loop_guard hq.1 hq.2) fun z ⟨hz, hzl⟩ => Or.inr ⟨hz, _, ?_,
      used + p.len, keys - 1, 128, rfl, hzl, ?_, ?_⟩
    · omega_using [hn, hk, hs]
    · rw [ho]; simp only [KeyPublic.tail, keyTail_public hk hs hr h3]
    · rw [hu]; simp only [KeyPublic.tail, keyTail_public hk hs hr h3]

theorem key_loop (v : RoundImpl) {p : KeyPublic} {original s : State}
    {expected : Spec.Ffdh.KeySearchResult} {n : Nat}
    (h : KeyInvariant p original expected n s) :
    WP isa (.loop (iteration (attemptCall v)) .e) s (KeyDone p original expected) :=
  WP.loop (M := isa) (body := iteration (attemptCall v)) (c := .e)
    (Q := KeyDone p original expected) (KeyInvariant p original expected)
    (fun _ _ h => key_iteration v h) n s h

end VG.Proof.Ffdh.X86_64.Cached.SearchProof

end

end

/-! ### `Ffdh.X86_64.Cached.SearchProof.Start`, which this module and modules that import it used -/

section

/-! # After its entry, the key-generation controller is at the tape's start -/

@[expose] public section

namespace VG.Proof.Ffdh.X86_64.Cached.SearchProof

open VG VG.X86_64 VG.Proof.Bignum VG.Proof.Bignum.X86_64 VG.Proof.MlKem.X86_64
open VG.Proof.Ffdh.X86_64 (Slots)
open VG.Proof.Ffdh.X86_64.Generation (writeController writeController_frame writeController_word
  controllerValue)
open VG.Impl.Ffdh.X86_64.KeyGeneration.Search

theorem KeyInput.keys_le {p : KeyPublic} {s : State} (h : KeyInput p s) : p.keys ≤ 128 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hk, -, -⟩ := h.1
  rw [← h.2]; exact hk

theorem KeyInput.scalars_le {p : KeyPublic} {s : State} (h : KeyInput p s) : p.scalars ≤ 128 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hs, -⟩ := h.1
  rw [← h.2]; exact hs

theorem KeyInput.width_word {p : KeyPublic} {s : State} (h : KeyInput p s) :
    s.mem.readW (stackArg s 6 + 16) 64 = BitVec.ofNat 64 (keyLen s) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hw, -⟩ := h.1
  exact hw

private theorem word_zero (m : Mem) (B : Addr) : word m B 0 = m.readW B 64 := by
  simp only [Bignum.word, off, BitVec.add_zero]

theorem entry_headers {p : KeyPublic} {s : State} (h : KeyInput p s) :
    Slots (writeController s.mem p.control (entryValues s)) p.control
      (p.headers 0 p.keys p.scalars) := by
  have hw := h.width_word
  cases h.2
  intro e he
  simp only [KeyPublic.headers, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rw [writeController_word _ _ _ (entryValues_bound s) _ (by dsimp only; decide)] <;>
    simp only [keyOfState, controllerValue, entryValues, headValues, tailValues,
      List.foldl_append, List.foldl_cons, List.foldl_nil, Nat.reduceEqDiff, ite_true, ite_false,
      Nat.sub_zero, Nat.mul_zero, BitVec.add_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq,
      Nat.mul_div_cancel _ (by decide : 0 < 8), word_zero]
  · simp only [Bignum.word, off]
    rfl
  · simp only [Bignum.word, off, Nat.reduceMul]
    exact hw.trans (by simp only [keyLen, BitVec.ofNat_toNat, BitVec.setWidth_eq])
  · rfl

theorem key_start {p : KeyPublic} {s : State} (h : KeyInput p s) :
    WP isa (.block entry) s fun t => KeyLive p s 0 p.keys p.scalars t := by
  refine WP.mono (entry_ok h) fun t ⟨hr, hm, k⟩ => ?_
  have hf := writeController_frame s.mem p.control (entryValues s) (entryValues_bound s)
  have hf' : Frame (KeyInput.changes s) s.mem t.mem := by
    rw [hm]
    exact hf.sub fun r hr => by
      obtain rfl := List.mem_singleton.mp hr
      exact ⟨inCtl s, by simp [KeyInput.changes, inWrites], by rw [← h.2]; exact fun _ hi => hi⟩
  refine ⟨h, Nat.zero_le _, h.keys_le, h.scalars_le, k.2.1, k.2.2, ?_, hr, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← h.2]
    exact k.gpr (by decide)
  · intro r hcal hne
    exact k.gpr (by
        simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hcal
        rcases hcal with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact (hne rfl).elim | decide)
  · rw [hm]
    change word (writeController s.mem p.control (entryValues s)) p.control (8 * 4) = _
    rw [writeController_word _ _ _ (entryValues_bound s) 4 (by decide)]
    rfl
  · rw [h.random_frame hf']
    cases h.2
    rfl
  · rw [h.domain_frame hf']
    cases h.2
    rfl
  · exact h.context_frame hf'
  · exact h.args_frame hf'
  · rw [hm]
    exact entry_headers h

end VG.Proof.Ffdh.X86_64.Cached.SearchProof

end

end

/-! ### `Ffdh.X86_64.Cached.SearchProof.LoopCT`, which the modules that import this one used -/

section

/-! # The key search's loop leaks its public points alone -/

@[expose] public section

namespace VG.Proof.Ffdh.X86_64.Cached.SearchProof

open VG VG.X86_64 VG.Proof.Bignum VG.Proof.Bignum.X86_64 VG.Proof.MlKem.X86_64
open VG.Proof.MillerRabin.X86_64
open VG.Impl.Ffdh.X86_64.KeyGeneration.Search hiding attemptRun attemptOrRequest iteration code
open VG.Impl.Ffdh.X86_64.Cached.Search

private theorem leaf {Φ : KeyPoint → State → Prop} {c : Prog isa}
    (hΦ : ∀ q s, Φ q s → KeyAny q.inputs s) (hc : RelCT isa (Two KeyAny) c fun _ _ => True) :
    RelCT isa (Two Φ) c fun _ _ => True :=
  hc.mono (fun _ _ ⟨q, h₁, h₂⟩ => ⟨q.inputs, hΦ q _ h₁, hΦ q _ h₂⟩) fun _ _ h => h

private theorem branch_ct (v : RoundImpl) :
    RelCT isa (Two KeysGuard) (branch (attemptCall v)) (fun _ _ => True) := by
  refine two_ite (fun _ _ _ h₁ h₂ => h₁.2.trans h₂.2.symm)
    (leaf (fun _ _ h => h.1.1.any) key_exhausted_ct) ?_
  refine RelCT.seq (two_piece [.r12, .rsp] (fun q _ _ h₁ h₂ => key_ctl_pins q _ _ h₁.1.1 h₂.1.1)
    (by taint_decide) scalars_ready) ?_
  refine two_ite (fun _ _ _ h₁ h₂ => h₁.2.2.trans h₂.2.2.symm)
    (leaf (fun _ _ h => h.1.1.any) key_exhausted_ct) ?_
  unfold attemptOrRequest
  refine RelCT.seq (two_piece [.r12, .rsp] (fun q _ _ h₁ h₂ => key_ctl_pins q _ _ h₁.1.1 h₂.1.1)
    (by taint_decide) room_ready) ?_
  refine two_ite (fun _ _ _ h₁ h₂ => h₁.2.2.2.trans h₂.2.2.2.symm)
    (leaf (fun _ _ h => h.1.1.any) key_request_ct) ?_
  exact RelCT.seq (two_post ((key_attempt_run_ct v).mono
      (fun _ _ ⟨q, h₁, h₂⟩ => ⟨q, attempt_of_room h₁, attempt_of_room h₂⟩) fun _ _ h => h)
    fun q s h => key_attempt_ready v q s (attempt_of_room h)) key_classify_ct

theorem key_iteration_ct (v : RoundImpl) :
    RelCT isa (Two KeyCTL) (iteration (attemptCall v)) (fun _ _ => True) := by
  unfold iteration
  change RelCT isa _ (.seq _ (.seq _ _)) _
  refine RelCT.seq (two_piece [.r12, .rsp] key_ctl_pins (by taint_decide) keys_ready) ?_
  exact RelCT.seq (two_post (branch_ct v) (key_branch_ready v))
    (two_taint [.r12] (fun _ _ _ h₁ h₂ r hr => by
      simp only [List.mem_singleton] at hr
      subst r
      exact (branch_r12 h₁).trans (branch_r12 h₂).symm) (by taint_decide))

def KeyCTStep (q : KeyPoint) (s : State) : Prop :=
  if keyContinues q then eval .e s = some true ∧ KeyCTL (nextKeyPoint q) s
  else eval .e s = some false

theorem key_ct_step (v : RoundImpl) (q : KeyPoint) (s : State) (h : KeyCTL q s) :
    WP isa (iteration (attemptCall v)) s (KeyCTStep q) := by
  unfold iteration
  change WP isa (.seq _ (.seq _ _)) s _
  refine WP.seq (WP.mono (keys_ready q s h) fun u hu => ?_)
  refine WP.seq (WP.mono (key_branch_ready v q u hu) fun t ht => ?_)
  by_cases hc : keyContinues q
  · simp only [KeyBranchResult, hc, ite_true] at ht
    obtain ⟨⟨original, hl, hst⟩, hw⟩ := ht
    rw [← nextKeyPoint_inputs q] at hw
    refine WP.mono (live_loop_guard hl hw) fun z ⟨hz, hzl⟩ => ?_
    simp only [KeyCTStep, hc, ite_true]
    exact ⟨hz, original, hzl, hst⟩
  · simp only [KeyBranchResult, hc, ite_false] at ht
    obtain ⟨_, _, hd⟩ := ht
    refine WP.mono (done_loop_guard hd) fun z ⟨hz, _⟩ => ?_
    simp only [KeyCTStep, hc, ite_false]
    exact hz

private def LoopPair (n : Nat) (s t : State) : Prop :=
  ∃ q, n = 128 * q.keys + q.scalars + 1 ∧ KeyCTL q s ∧ KeyCTL q t

private theorem iteration_pair (v : RoundImpl) (n : Nat) :
    RelCT isa (LoopPair n) (iteration (attemptCall v)) fun s t =>
      eval .e s = eval .e t ∧ (eval .e s = some false → True) ∧
      (eval .e s = some true → ∃ m < n, LoopPair m s t) := by
  have hw (q : KeyPoint) (s : State) (h : n = 128 * q.keys + q.scalars + 1 ∧ KeyCTL q s) :
      WP isa (iteration (attemptCall v)) s fun t => n = 128 * q.keys + q.scalars + 1 ∧ KeyCTStep q t :=
    WP.mono (key_ct_step v q s h.2) fun _ ht => ⟨h.1, ht⟩
  have hc := two_post ((key_iteration_ct v).mono
    (fun _ _ ⟨q, h₁, h₂⟩ => ⟨q, h₁.2, h₂.2⟩) (fun _ _ h => h)) hw
  refine hc.mono (fun _ _ ⟨q, hn, h₁, h₂⟩ => ⟨q, ⟨hn, h₁⟩, hn, h₂⟩) ?_
  rintro s t ⟨q, ⟨hn, h₁⟩, _, h₂⟩
  by_cases hb : keyContinues q
  · simp only [KeyCTStep, hb, ite_true] at h₁ h₂
    refine ⟨h₁.1.trans h₂.1.symm, fun _ => trivial, fun _ => ?_⟩
    refine ⟨128 * (nextKeyPoint q).keys + (nextKeyPoint q).scalars + 1, ?_, nextKeyPoint q, rfl,
      h₁.2, h₂.2⟩
    have := nextKeyPoint_measure hb
    omega_using [hn, this]
  · simp only [KeyCTStep, hb, ite_false] at h₁ h₂
    refine ⟨h₁.trans h₂.symm, fun _ => trivial, fun ht => ?_⟩
    rw [h₁] at ht
    cases ht

theorem key_loop_ct (v : RoundImpl) :
    RelCT isa (Two KeyCTL) (.loop (iteration (attemptCall v)) .e) (fun _ _ => True) := by
  intro s t tr₁ tr₂ u₁ u₂ ⟨q, hs, ht⟩ he₁ he₂
  exact RelCT.loop (M := isa) (body := iteration (attemptCall v)) (c := .e)
    (Q := fun _ _ => True) LoopPair (iteration_pair v) (128 * q.keys + q.scalars + 1)
    _ _ _ _ _ _ ⟨q, rfl, hs, ht⟩ he₁ he₂

end VG.Proof.Ffdh.X86_64.Cached.SearchProof

end

end

/-! # The key-generation controller's correctness -/

@[expose] public section

/-! # Returning from the key search: the octets consumed, the status and r12 -/

namespace VG.Proof.Ffdh.X86_64.Cached.SearchProof

open VG VG.X86_64 VG.Proof.Bignum VG.Proof.Bignum.X86_64 VG.Proof.MlKem.X86_64
open VG.Impl.Ffdh.X86_64.KeyGeneration.Search

theorem KeyInput.used_scr {p : KeyPublic} {s : State} (h : KeyInput p s) {t : State}
    (hw : t.wr = s.wr) : Scr t p.up 8 := by
  refine Scr.of_mem (by rw [hw, h.1.2.2.2.1, ← h.2]; simp [inWrites, inUsed, keyOfState]) ?_
  rw [← h.2]
  exact h.nowrap (r := inUsed s) (by simp [inWrites])

/-- The word for the octets consumed is apart from the outputs and the
controller's words. -/
theorem KeyInput.used_disjoint {p : KeyPublic} {s : State} (h : KeyInput p s) :
    (⟨p.xp, p.len⟩ : Region).Disjoint ⟨p.up, 8⟩ ∧ (⟨p.yp, p.len⟩ : Region).Disjoint ⟨p.up, 8⟩ ∧
      (⟨p.control, 128⟩ : Region).Disjoint ⟨p.up, 8⟩ := by
  have hpw := h.writes_pairwise
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hrsi, hrcx, -, -, -, -, -⟩ := h.1
  simp only [inWrites, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq] at hpw
  rw [← h.2]
  refine ⟨?_, ?_, ?_⟩
  · simpa only [inX, inUsed, keyOfState, hrsi] using hpw.1.2.1
  · simpa only [inY, inUsed, keyOfState, hrcx] using hpw.2.1.1
  · simpa only [inUsed, inCtl, keyOfState] using hpw.2.2.1.2.symm

theorem key_finish_values {p : KeyPublic} {original s : State} {result : Spec.Ffdh.KeySearchResult}
    (h : KeyDone p original result s) :
    WP isa (.block finish) s fun t =>
      t.gpr .rax = BitVec.ofNat 64 result.status ∧ t.gpr .r12 = original.gpr .r12 ∧
      t.mem = s.mem.writeW p.up (BitVec.ofNat 64 result.used) ∧
      Keep [.rax, .rcx, .rdx, .r12] s t := by
  have scr := h.input.control_scr (t := s) h.wr
  have hl : ∀ d, d + 8 ≤ 128 → InRegions (s.rd ++ s.wr) (p.control + BitVec.ofNat 64 d) 8 :=
    fun _ hd => scr.ld hd
  have hup : InRegions s.wr p.up 8 := by
    simpa only [off, BitVec.add_zero] using (h.input.used_scr h.wr).st (d := 0) (by decide)
  refine WP.mono (WP.keep [.rax, .rcx, .rdx, .r12] (Q := fun t =>
    t.gpr .rax = BitVec.ofNat 64 result.status ∧ t.gpr .r12 = original.gpr .r12 ∧
    t.mem = s.mem.writeW p.up (BitVec.ofNat 64 result.used)) ?_ rfl)
    fun _ ⟨⟨ha, hr, hm⟩, k⟩ => ⟨ha, hr, hm, k⟩
  unfold finish
  xrun [State.ea, field, off, h.r12, h.usedPtr, h.used, h.status, h.savedR12,
    BitVec.ofInt_ofNat, BitVec.ofInt_natCast, Nat.reduceMul, hup,
    hl 120 (by decide), hl 88 (by decide), hl 112 (by decide), hl 32 (by decide)]

/-- What the search returns, for its result. -/
def KeyReturned (p : KeyPublic) (result : Spec.Ffdh.KeySearchResult) (t : State) : Prop :=
  ((t.gpr .rax).setWidth 32).toNat = result.status ∧ KeyOutput p result t.mem ∧
    Spec.Rsa.wordsAt t.mem p.control 4 = p.policy result ∧
    Spec.Rsa.wordsAt t.mem p.up 1 = [BitVec.ofNat 64 result.used]

theorem key_finish {p : KeyPublic} {original s : State} {result : Spec.Ffdh.KeySearchResult}
    (h : KeyDone p original result s) :
    WP isa (.block finish) s fun t => KeyReturned p result t ∧
      (∀ reg ∈ calleeSaved, t.gpr reg = original.gpr reg) ∧ t.rd = original.rd ∧ t.wr = original.wr := by
  refine WP.mono (key_finish_values h) fun t ⟨ha, hr12, hm, k⟩ => ?_
  have hd := h.input.used_disjoint
  have hk := h.input.len_lt
  have hf : Frame [⟨p.up, 8⟩] s.mem t.mem := by
    rw [hm]
    exact Frame.writeW (Frame.refl _ _) (List.mem_singleton_self _) _ (Region.contains_self _ _)
  have hb : ∀ q : Addr, (⟨q, p.len⟩ : Region).Disjoint ⟨p.up, 8⟩ →
      Spec.Rsa.bytesAt t.mem q p.len = Spec.Rsa.bytesAt s.mem q p.len := by
    intro q hq
    simp only [Spec.Rsa.bytesAt]
    refine List.map_congr_left fun i hi => ?_
    exact hf.bytes (fun r hr => by obtain rfl := List.mem_singleton.mp hr; exact hq)
      (show p.len ≤ 2 ^ 64 by omega_using [hk]) (List.mem_range.mp hi)
  have hc (j : Nat) (hj : j < 4) : word t.mem p.control (8 * j) = word s.mem p.control (8 * j) :=
    hf.readW (r := ⟨p.control, 128⟩)
      (Offset.contains_base _ (by omega_using [hj]) (by omega_using [hj]))
      (fun r hr => by obtain rfl := List.mem_singleton.mp hr; exact hd.2.2) (by decide)
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, k.2.1.trans h.rd, k.2.2.trans h.wr⟩
  · rw [ha]
    have : result.status < 4 := by unfold Spec.Ffdh.KeySearchResult.status; split <;> decide
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega_using [this]
  · have ho := h.output
    unfold KeyOutput at ho ⊢
    rw [hb _ hd.1, hb _ hd.2.1]
    exact ho
  · have he : Spec.Rsa.wordsAt t.mem p.control 4 = Spec.Rsa.wordsAt s.mem p.control 4 := by
      change [word t.mem p.control 0, word t.mem p.control 8, word t.mem p.control 16,
        word t.mem p.control 24] = _
      rw [hc 0 (by decide), hc 1 (by decide), hc 2 (by decide), hc 3 (by decide)]
      rfl
    exact he.trans h.policy
  · change [word t.mem p.up 0] = [_]
    rw [hm]
    congr 1
    simpa only [Bignum.word, off, BitVec.add_zero] using
      Mem.readW_writeW_self64 s.mem p.up (BitVec.ofNat 64 result.used)
  · intro reg hreg
    by_cases he : reg = .r12
    · subst he; exact hr12
    · exact (k.gpr (by
        simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hreg
        rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact (he rfl).elim | decide)).trans (h.saved reg hreg he)

end VG.Proof.Ffdh.X86_64.Cached.SearchProof

namespace VG.Proof.Ffdh.X86_64.Cached.SearchProof

open VG VG.X86_64 VG.Proof.Bignum VG.Proof.Bignum.X86_64 VG.Proof.MillerRabin.X86_64
open VG.Proof.Ffdh.GenerationSearch
open VG.Impl.Ffdh.X86_64.KeyGeneration.Search hiding attemptRun attemptOrRequest iteration code
open VG.Impl.Ffdh.X86_64.Cached.Search

theorem initial_key_result {p : KeyPublic} {s : State} (h : KeyInput p s) :
    keyResult s = p.tail (keyRand s) 0 p.keys p.scalars := by
  cases h.2
  simp only [keyResult, KeyPublic.tail, keyTail, after, keyOfState, KeyPublic.a, List.drop_zero, GenerationPolicy.search,
    Nat.zero_add]

theorem returned_post {p : KeyPublic} {s t : State} (h : KeyInput p s)
    (hr : KeyReturned p (keyResult s) t) : keyPost s t := by
  cases h.2
  exact hr

theorem key_correct_ok (v : RoundImpl) {s : State} (h : keyPre s) :
    WP isa (code (attemptCall v)) s fun t => keyPost s t ∧
      (∀ reg ∈ calleeSaved, t.gpr reg = s.gpr reg) ∧ t.rd = s.rd ∧ t.wr = s.wr := by
  let p := keyOfState s
  have hp : KeyInput p s := ⟨h, rfl⟩
  unfold Impl.Ffdh.X86_64.Cached.Search.code
  change WP isa (.seq _ (.seq _ _)) s _
  refine WP.seq (WP.mono (key_start hp) fun u hu => ?_)
  have hinv : KeyInvariant p s (keyResult s) (128 * p.keys + p.scalars + 1) u :=
    ⟨0, p.keys, p.scalars, rfl, hu, by rw [initial_key_result hp], by rw [initial_key_result hp]⟩
  refine WP.seq (WP.mono (key_loop v hinv) fun t ht => ?_)
  refine WP.mono (key_finish ht) fun q ⟨hr, hg, hrd, hwr⟩ => ?_
  exact ⟨returned_post hp hr, hg, hrd, hwr⟩

end VG.Proof.Ffdh.X86_64.Cached.SearchProof

end

/-! # The key search's timing depends on its public descriptor and statuses -/

@[expose] public section

namespace VG.Proof.Ffdh.X86_64.Cached.SearchProof

open VG VG.X86_64 VG.Proof.Bignum VG.Proof.Bignum.X86_64 VG.Proof.MlKem.X86_64
open VG.Proof.MillerRabin.X86_64
open VG.Impl.Ffdh.X86_64.KeyGeneration.Search hiding attemptRun attemptOrRequest iteration code
open VG.Impl.Ffdh.X86_64.Cached.Search

/-! ## Entry and return -/

private theorem entry_pointer (p : KeyPublic) (s : State) (h : KeyInput p s) :
    WP isa (.block (entryHead.take 1)) s fun t => t.gpr .rax = p.control := by
  have hd : s.mem.readW (s.gpr .rsp + BitVec.ofNat 64 56) 64 = p.control :=
    congrArg KeyPublic.control h.2
  have ha : InRegions (s.rd ++ s.wr) (s.gpr .rsp + BitVec.ofNat 64 56) 8 := input_args h 6 (by decide)
  unfold entryHead
  simp only [List.take_succ_cons, List.take_zero]
  xrun [State.ea, BitVec.ofInt_ofNat, hd, ha]

private theorem entry_head_ct : RelCT isa (Two KeyInput) (.block entryHead) (fun _ _ => True) := by
  change RelCT isa (Two KeyInput) (.block (entryHead.take 1 ++ entryHead.drop 1)) _
  refine RelCT.block_append (RelCT.seq (two_piece [.rsp] ?_ (by taint_decide) entry_pointer) ?_)
  · intro p s t h₁ h₂ r hr
    simp only [List.mem_singleton] at hr
    subst r
    exact (congrArg KeyPublic.sp h₁.2).trans (congrArg KeyPublic.sp h₂.2).symm
  · exact two_taint [.rax] (fun _ _ _ h₁ h₂ r hr => by
      simp only [List.mem_singleton] at hr
      subst r
      exact h₁.trans h₂.symm) (by taint_decide)

def KeyEntryPins (p : KeyPublic) (s : State) : Prop := s.gpr .r12 = p.control ∧ s.gpr .rsp = p.sp

private theorem entry_head_pins (p : KeyPublic) (s : State) (h : KeyInput p s) :
    WP isa (.block entryHead) s (KeyEntryPins p) := by
  refine WP.mono (entry_head_ok h) fun t ⟨hr, _, k⟩ => ⟨hr, ?_⟩
  exact (k.gpr (by decide)).trans (congrArg KeyPublic.sp h.2)

theorem key_entry_ct : RelCT isa (Two KeyInput) (.block entry) (fun _ _ => True) := by
  unfold entry
  refine RelCT.block_append (RelCT.seq (two_post entry_head_ct entry_head_pins) ?_)
  exact two_taint [.r12, .rsp] (fun _ _ _ h₁ h₂ r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    exacts [h₁.1.trans h₂.1.symm, h₁.2.trans h₂.2.symm]) (by taint_decide)

def KeyCTDone (p : KeyPublic) (s : State) : Prop := ∃ original r, KeyDone p original r s

private theorem finish_pointer (p : KeyPublic) (s : State) (h : KeyCTDone p s) :
    WP isa (.block (finish.take 4)) s fun t => t.gpr .rdx = p.up := by
  obtain ⟨original, r, h⟩ := h
  have scr := h.input.control_scr (t := s) h.wr
  have hl : ∀ d, d + 8 ≤ 128 → InRegions (s.rd ++ s.wr) (p.control + BitVec.ofNat 64 d) 8 :=
    fun _ hd => scr.ld hd
  unfold finish
  simp only [List.take_succ_cons, List.take_zero]
  xrun [State.ea, field, off, h.r12, h.usedPtr, Nat.reduceMul, BitVec.ofInt_natCast,
    hl 120 (by decide), hl 88 (by decide), hl 112 (by decide), hl 32 (by decide)]

theorem key_finish_ct : RelCT isa (Two KeyCTDone) (.block finish) (fun _ _ => True) := by
  change RelCT isa (Two KeyCTDone) (.block (finish.take 4 ++ finish.drop 4)) _
  refine RelCT.block_append (RelCT.seq (two_piece [.r12] ?_ (by taint_decide) finish_pointer) ?_)
  · intro p s t ⟨_, _, h₁⟩ ⟨_, _, h₂⟩ r hr
    simp only [List.mem_singleton] at hr
    subst r
    exact h₁.r12.trans h₂.r12.symm
  · exact two_taint [.rdx] (fun _ _ _ h₁ h₂ r hr => by
      simp only [List.mem_singleton] at hr
      subst r
      exact h₁.trans h₂.symm) (by taint_decide)

/-! ## The whole search -/

/-- A run's entry, with its public descriptor and its result's statuses. -/
def KeyStart (a : KeyPublic × List Nat) (s : State) : Prop :=
  KeyInput a.1 s ∧ (keyResult s).statuses = a.2

private def initialPoint (a : KeyPublic × List Nat) : KeyPoint := ⟨a.1, 0, a.1.keys, a.1.scalars, a.2⟩

private theorem entry_started (a : KeyPublic × List Nat) (s : State) (h : KeyStart a s) :
    WP isa (.block entry) s (KeyCTL (initialPoint a)) :=
  WP.mono (key_start h.1) fun _ ht => ⟨s, ht, by
    show (a.1.tail (keyRand s) 0 a.1.keys a.1.scalars).statuses = a.2
    rw [← initial_key_result h.1]; exact h.2⟩

private theorem loop_done (v : RoundImpl) (a : KeyPublic × List Nat) (s : State)
    (h : KeyCTL (initialPoint a) s) :
    WP isa (.loop (iteration (attemptCall v)) .e) s (KeyCTDone a.1) := by
  obtain ⟨original, hl, _⟩ := h
  exact WP.mono (key_loop v (expected := a.1.tail (keyRand original) 0 a.1.keys a.1.scalars)
    ⟨0, _, _, rfl, hl, rfl, rfl⟩) fun _ ht => ⟨original, _, ht⟩

theorem key_code_ct (v : RoundImpl) :
    RelCT isa (Two KeyStart) (code (attemptCall v)) (fun _ _ => True) := by
  unfold Impl.Ffdh.X86_64.Cached.Search.code
  change RelCT isa _ (.seq _ (.seq _ _)) _
  exact RelCT.seq (two_post (two_map Prod.fst (fun _ _ h => h.1) key_entry_ct) entry_started)
    (RelCT.seq (two_post (two_map initialPoint (fun _ _ h => h) (key_loop_ct v)) (loop_done v))
      (two_map Prod.fst (fun _ _ h => h) key_finish_ct))

private theorem key_public_descriptor {s t : State} (h : keyPub s t) : keyOfState s = keyOfState t := by
  obtain ⟨hsp, r0, -, r2, -, r4, r5, ha, hdom, hw, -⟩ := h
  change [word s.mem (stackArg s 6) 0, word s.mem (stackArg s 6) 8, word s.mem (stackArg s 6) 16,
    word s.mem (stackArg s 6) 24] = [word t.mem (stackArg t 6) 0, word t.mem (stackArg t 6) 8,
      word t.mem (stackArg t 6) 16, word t.mem (stackArg t 6) 24] at hw
  have h0 : s.mem.readW (stackArg s 6) 64 = t.mem.readW (stackArg t 6) 64 := by
    simpa only [Bignum.word, off, BitVec.add_zero] using (List.cons.inj hw).1
  have h1 : s.mem.readW (stackArg s 6 + 8) 64 = t.mem.readW (stackArg t 6 + 8) 64 := by
    have := (List.cons.inj (List.cons.inj hw).2).1
    simp only [Bignum.word, off] at this
    exact this
  unfold keyOfState
  rw [keyRetries, keyRetries, h0, h1, hdom, hsp, r0, r2, r4, r5, keyLen, keyLen, ha 0 (by decide),
    ha 1 (by decide), ha 2 (by decide), ha 3 (by decide), ha 4 (by decide), ha 5 (by decide),
    ha 6 (by decide), ha 7 (by decide), ha 8 (by decide)]

theorem key_constantTime (v : RoundImpl) :
    ConstantTime isa keyContract.pre keyContract.pub (code (attemptCall v)) := by
  refine RelCT.constantTime ((key_code_ct v).mono ?_ (fun _ _ h => h))
  intro s t ⟨hs, ht, hp⟩
  exact ⟨(keyOfState s, (keyResult s).statuses), ⟨⟨hs, rfl⟩, rfl⟩,
    ⟨ht, (key_public_descriptor hp).symm⟩, hp.2.2.2.2.2.2.2.2.2.2.symm⟩

end VG.Proof.Ffdh.X86_64.Cached.SearchProof

end

/-! ### `Ffdh.X86_64.Cached.SearchProof.Implies`, which only this module used -/

section

/-! # The key search's contract is its shared callable contract -/

@[expose] public section

namespace VG.Proof.Ffdh.X86_64.Cached.SearchProof

open VG VG.X86_64 VG.Spec.Ffdh

theorem stackArgs_nine (s : State) : List.map (stackArg s) (List.range 9) =
    [stackArg s 0, stackArg s 1, stackArg s 2, stackArg s 3, stackArg s 4, stackArg s 5,
      stackArg s 6, stackArg s 7, stackArg s 8] := rfl

private theorem args_nowrap {s : State} (h : (s.gpr .rsp).toNat + 80 ≤ 2 ^ 64) :
    (stackArgAddr s 0).toNat + 72 ≤ 2 ^ 64 := by
  simp only [stackArgAddr, Nat.zero_add, Nat.mul_one]
  rw [BitVec.toNat_add_of_lt (by simp only [BitVec.toNat_ofNat]; omega_using [h])]
  simp only [BitVec.toNat_ofNat]
  omega_using [h]

theorem key_implies_pre (s : State) (h : (cachedKeySearchContract abi 72).pre s) : keyContract.pre s := by
  sig_pre [cachedKeySearchContract, cachedKeySearchSig, keySearchSig, generationContextAt, abi, argRegs, stackBelow, keyContract, keyPre,
    inReads, inContext, inWrites, inX, inY, inUsed, inDom, inRand, inScr, inCtl, inArgs, stackArgs_nine,
    List.append_eq] at h
  sig_pre [cachedKeySearchContract, cachedKeySearchSig, keySearchSig, generationContextAt, abi, argRegs, stackBelow, keyContract, keyPre,
    inReads, inContext, inWrites, inX, inY, inUsed, inDom, inRand, inScr, inCtl, inArgs, stackArgs_nine,
    List.append_eq] at h
  sig_split h
  sig_reduce [cachedKeySearchContract, cachedKeySearchSig, keySearchSig, generationContextAt, abi, argRegs, stackBelow, keyContract, keyPre,
    inReads, inContext, inWrites, inX, inY, inUsed, inDom, inRand, inScr, inCtl, inArgs, stackArgs_nine,
    List.append_eq]
  simp only [List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, List.pairwise_cons, List.Pairwise.nil, and_true, false_implies,
    implies_true]
  sig_and_intros
  sig_close
  all_goals first
    | (intro x hx; cases hx)
    | exact True.intro
    | with_reducible assumption
    | with_reducible rfl
    | omega
    | with_reducible exact Region.Disjoint.symm ‹_›
    | exact args_nowrap ‹_›

theorem key_implies_post : ∀ s t, (cachedKeySearchContract abi 72).pre s →
    keyContract.post s t → (cachedKeySearchContract abi 72).post s t := by
  sig_implies_post [cachedKeySearchContract, cachedKeySearchSig, keySearchSig, generationContextAt, abi, argRegs, keyContract, keyPost, keyResult,
    keyRand, keyA, keyDom, keyLen, keyRetries, stackArgs_nine, List.append_eq, BitVec.ofNat_toNat,
    BitVec.setWidth_eq]

theorem key_implies_pub (s t : State) (_hs : (cachedKeySearchContract abi 72).pre s)
    (_ht : (cachedKeySearchContract abi 72).pre t) (h : (cachedKeySearchContract abi 72).pub s t) :
    keyContract.pub s t := by
  sig_pub [cachedKeySearchContract, cachedKeySearchSig, keySearchSig, generationContextAt, abi, argRegs, stackArgs_nine, List.append_eq] at h
  simp only [List.getD_cons_succ, List.getD_cons_zero] at h
  obtain ⟨hsp, hleak, rdi, rsi, rdx, rcx, r8, r9, a0, a1, a2, a3, a4, a5, a6, a7, a8⟩ := h
  have hl1 : (List.map (fun x => BitVec.toNat x) (Spec.Rsa.bytesAt s.mem (s.gpr .r9) (stackArg s 0).toNat)).length =
      (List.map (fun x => BitVec.toNat x) (Spec.Rsa.bytesAt t.mem (t.gpr .r9) (stackArg t 0).toNat)).length := by
    simp only [List.length_map, Spec.Rsa.bytesAt, List.length_range, a0]
  have hl2 : (List.map (fun x => x.toNat) (Spec.Rsa.wordsAt s.mem (stackArg s 6) 4)).length =
      (List.map (fun x => x.toNat) (Spec.Rsa.wordsAt t.mem (stackArg t 6) 4)).length := by
    simp only [List.length_map, Spec.Rsa.wordsAt, List.length_range]
  obtain ⟨hab, hst⟩ := List.append_inj hleak (by simp only [List.length_append, hl1, hl2])
  obtain ⟨hdom, hw⟩ := List.append_inj hab hl1
  refine ⟨hsp, rdi, rsi, rdx, rcx, r8, r9, fun j hj => ?_,
    (List.map_inj_right (fun _ _ h => BitVec.toNat_inj.1 h)).1 hdom,
    (List.map_inj_right (fun _ _ h => BitVec.toNat_inj.1 h)).1 hw, hst⟩
  match j, hj with
  | 0, _ => exact a0
  | 1, _ => exact a1
  | 2, _ => exact a2
  | 3, _ => exact a3
  | 4, _ => exact a4
  | 5, _ => exact a5
  | 6, _ => exact a6
  | 7, _ => exact a7
  | 8, _ => exact a8
  | _ + 9, h => omega

/-- A valid 64-octet domain (`CachedSat.domain`) and its context, an empty
tape, the controller's words and disjoint buffers. -/
private def keyBase (a : Addr) : Byte :=
  if a = 0x6008 then 0x80 else if a = 0x6010 then 0x40 else if a = 0x6019 then 0x70
  else if a = 0x6029 then 0x80 else if a = 0x6030 then 0x20 else if a = 0x6031 then 0x04
  else if a = 0x6039 then 0x40 else if a = 0x6042 then 0x10 else if a = 0x6048 then 0x13
  else if a = 0x6049 then 0x01 else if a = 0x4010 then 0x40 else CachedSat.domainMem a

private def keySat : State where
  gpr r := match r with
    | .rdi => 0x1000 | .rsi => 64 | .rdx => 0x2000 | .rcx => 64 | .r8 => 0x5000 | .r9 => 0x3000
    | .rsp => 0x6000 | _ => 0
  cf := none
  zf := none
  sf := none
  of := none
  mem := CachedSat.withContext keyBase
  rd := [⟨0x3000, 128⟩, ⟨0x7000, 0⟩, ⟨0x100000, 2200⟩, ⟨0x6008, 72⟩]
  wr := [⟨0x1000, 64⟩, ⟨0x2000, 64⟩, ⟨0x5000, 8⟩, ⟨0x8000, 1056 * 8⟩, ⟨0x4000, 128⟩]
  syms _ := 0

private theorem key_arg (i : Nat) (hi : i < 9) :
    stackArg keySat i = Mem.readW keyBase (0x6000 + BitVec.ofNat 64 (8 * (i + 1))) 64 := by
  unfold stackArg stackArgAddr
  refine CachedSat.readW_outside _ ?_
  have small : ∀ i < 9, (keySat.gpr .rsp + BitVec.ofNat 64 (8 * (i + 1))).toNat + 64 / 8 ≤ 0x100000 := by
    decide
  exact small i hi

private theorem a0 : stackArg keySat 0 = 128 := by rw [key_arg 0 (by decide)]; decide
private theorem a1 : stackArg keySat 1 = 64 := by rw [key_arg 1 (by decide)]; decide
private theorem a2 : stackArg keySat 2 = 0x7000 := by rw [key_arg 2 (by decide)]; decide
private theorem a3 : stackArg keySat 3 = 0 := by rw [key_arg 3 (by decide)]; decide
private theorem a4 : stackArg keySat 4 = 0x8000 := by rw [key_arg 4 (by decide)]; decide
private theorem a5 : stackArg keySat 5 = 1056 := by rw [key_arg 5 (by decide)]; decide
private theorem a6 : stackArg keySat 6 = 0x4000 := by rw [key_arg 6 (by decide)]; decide
private theorem a7 : stackArg keySat 7 = 0x100000 := by rw [key_arg 7 (by decide)]; decide
private theorem a8 : stackArg keySat 8 = 275 := by rw [key_arg 8 (by decide)]; decide

private theorem key_args : List.map (stackArg keySat) (List.range 9) =
    [128, 64, 0x7000, 0, 0x8000, 1056, 0x4000, 0x100000, 275] := by
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil, List.cons_append,
    a0, a1, a2, a3, a4, a5, a6, a7, a8]

private theorem key_domain : Spec.Rsa.bytesAt keySat.mem 0x3000 128 = CachedSat.domain := by
  rw [show keySat.mem = CachedSat.withContext keyBase from rfl, CachedSat.domain_unchanged]
  apply CachedSat.bytesAt_eq
  have : ∀ i < 128, keyBase (0x3000 + BitVec.ofNat 64 i) = CachedSat.domainMem (0x3000 + BitVec.ofNat 64 i) := by
    decide
  exact this

private theorem key_control (i : Nat) (hi : i < 3) : keySat.mem.readW (0x4000 + BitVec.ofNat 64 (8 * i)) 64 =
    Mem.readW keyBase (0x4000 + BitVec.ofNat 64 (8 * i)) 64 := by
  refine CachedSat.readW_outside _ ?_
  have small : ∀ i < 3, ((0x4000 : Addr) + BitVec.ofNat 64 (8 * i)).toNat + 64 / 8 ≤ 0x100000 := by decide
  exact small i hi

private theorem key_satN {n : Nat} (hn : n = 72 ∨ n = 264) : ∃ s, (cachedKeySearchContract abi n).pre s := by
  rcases hn with rfl | rfl
  all_goals
    refine ⟨keySat, ?_⟩
    sig_pre [cachedKeySearchContract, cachedKeySearchSig, keySearchSig, pLenValid, domainLenValid,
      generationContextAt, abi, argRegs, key_args]
    simp only [a0, a1, a2, a3, a4, a5, a6, a7, a8]
    repeat' apply And.intro
    all_goals first
      | rfl
      | decide
      | (apply Region.disjoint_of_sep; decide)
      | (change domainValid 64 (Spec.Rsa.bytesAt keySat.mem 0x3000 128) = true
         rw [key_domain]; exact CachedSat.domain_valid)
      | (change generationPrecompute 64 (Spec.Rsa.bytesAt keySat.mem 0x3000 128) =
            some (Spec.Rsa.wordsAt keySat.mem 0x100000 275)
         rw [key_domain]; exact (CachedSat.canonical keyBase).2)
      | (change (keySat.mem.readW 0x4000 64).toNat ≤ 128
         rw [show (0x4000 : Addr) = 0x4000 + BitVec.ofNat 64 (8 * 0) from rfl, key_control 0 (by decide)]; decide)
      | (change (keySat.mem.readW (0x4000 + 8) 64).toNat ≤ 128
         rw [show (0x4000 + 8 : Addr) = 0x4000 + BitVec.ofNat 64 (8 * 1) from rfl, key_control 1 (by decide)]; decide)
      | (change keySat.mem.readW (0x4000 + 16) 64 = BitVec.ofNat 64 64
         rw [show (0x4000 + 16 : Addr) = 0x4000 + BitVec.ofNat 64 (8 * 2) from rfl, key_control 2 (by decide)]; decide)

private theorem key_sat : ∃ s, (cachedKeySearchContract abi 72).pre s := key_satN (.inl rfl)

/-- With 264 bytes of stack. -/
theorem key_sat264 : ∃ s, (cachedKeySearchContract abi 264).pre s := key_satN (.inr rfl)

theorem key_implies : keyContract.Implies (cachedKeySearchContract abi 72) where
  pre := key_implies_pre
  post := key_implies_post
  pub := key_implies_pub
  sat := key_sat

end VG.Proof.Ffdh.X86_64.Cached.SearchProof

end

end

/-! # The verified key search, for every arithmetic backend -/

section

/-! # The key search's instructions and the stack it uses -/

@[expose] public section

namespace VG.Proof.Ffdh.X86_64.Cached.SearchProof

open VG VG.X86_64 VG.Proof.MillerRabin.X86_64 VG.Impl.Bignum.X86_64
open VG.Proof.Ffdh.X86_64.Cached (attemptCode attemptCode_sp attemptCode_inline attemptInline_mx)
open VG.Proof.Bignum.X86_64 (allInstrs_inline)
open VG.Impl.Ffdh.X86_64.KeyGeneration.Search hiding attemptRun attemptOrRequest iteration code
open VG.Impl.Ffdh.X86_64.Cached.Search

/-- The key search, calling the backend's `vg_ffdh_generate_key_cached`. -/
def keyCode (v : RoundImpl) : Prog isa := code (attemptCall v)

private theorem controller_all (p : Instr → Bool) (c : Prog isa)
    (hp : (code (.block [])).all p = true) (hc : c.all p = true) : (code c).all p = true := by
  unfold Impl.Ffdh.X86_64.Cached.Search.code iteration attemptOrRequest attemptRun at hp ⊢
  simp only [seqs, Code.all, List.all_nil, hc, Bool.and_true] at hp ⊢
  exact hp

private theorem controller_instrs (p : Instr → Bool) (c : Prog isa)
    (hp : (code (.block [])).allInstrs p = true) (hc : c.allInstrs p = true) :
    (code c).allInstrs p = true := by
  unfold Impl.Ffdh.X86_64.Cached.Search.code iteration attemptOrRequest attemptRun at hp ⊢
  simp only [seqs, Code.allInstrs, hc, Bool.and_true] at hp ⊢
  exact hp

theorem keyCode_sp (v : RoundImpl) : (keyCode v).all (fun i => !isa.writesSp i) = true :=
  controller_all _ _ (by decide +kernel) (attemptCode_sp v)

theorem keyCode_mx (v : RoundImpl) : (keyCode v).allInstrs (fun i => !loadsMxcsr i) = true := by
  refine controller_instrs _ _ (by decide +kernel) ?_
  change (attemptCode v).allInstrs _ = true
  rw [← allInstrs_inline, attemptCode_inline]
  exact attemptInline_mx v

theorem keyCode_depth (v : RoundImpl) : (keyCode v).x86_64Depth ≤ stackUse := by
  have he : exhausted.x86_64Depth = 0 := rfl
  have hr : request.x86_64Depth = 0 := rfl
  have hc : classify.x86_64Depth = 0 := rfl
  have ha := attemptCall_depth v
  unfold keyCode Impl.Ffdh.X86_64.Cached.Search.code iteration attemptOrRequest attemptRun
  simp only [seqs, Code.x86_64Depth, Instr.frameBytes, he, hr, hc, Nat.zero_max, Nat.max_zero,
    stackUse]
  exact Nat.add_le_add_right ha 56

end VG.Proof.Ffdh.X86_64.Cached.SearchProof
end

end

@[expose] public section

namespace VG.Proof.Ffdh.X86_64.Cached.SearchProof

open VG VG.X86_64 VG.Proof.MillerRabin.X86_64

private theorem key_return_address (v : RoundImpl) {s t : State} {tr : List Leak}
    (h : keyPre s) (he : Exec isa (keyCode v) s tr t) :
    t.mem.readW (s.gpr .rsp) 64 = s.mem.readW (s.gpr .rsp) 64 := by
  obtain ⟨-, -, -, hwr, -, -, -, hstk, -⟩ := h
  have hd : (keyCode v).x86_64Depth ≤ 72 := keyCode_depth v
  have hf := Exec.stackFrame (SpSafe.of_all (keyCode_sp v)) he (by omega_using [hd])
  refine hf.readW (r := ⟨s.gpr .rsp, 8⟩) (Region.contains_self _ _) (fun r hr => ?_) (by decide)
  rcases List.mem_append.mp hr with hr | hr
  · rw [hwr] at hr
    exact (hstk r (List.mem_append_left _ hr)).1
  · obtain rfl := List.mem_singleton.mp hr
    exact Offset.base_disjoint_below _ (by omega_using [hd])

theorem key_correct (v : RoundImpl) (s : State) (h : keyContract.pre s) :
    ∃ tr t, Exec isa (keyCode v) s tr t ∧ abiPreserved s t ∧ keyContract.post s t := by
  obtain ⟨tr, t, he, hp, hg, _, _⟩ := key_correct_ok v h
  exact ⟨tr, t, he, abiPreserved_of_exec (keyCode_mx v) he ⟨hg, key_return_address v h he⟩, hp⟩

theorem key_verified (v : RoundImpl) :
    Verified target (keyCode v) (Spec.Ffdh.cachedKeySearchContract abi stackUse) :=
  Verified.of_correct (key_correct v) (key_constantTime v) key_implies

end VG.Proof.Ffdh.X86_64.Cached.SearchProof

end

/-!
# FFDH's functions over the Miller–Rabin round on x86-64, without secret residue

`vg_ffdh_generate_key_precompute`, `vg_ffdh_generate_key_search_cached` and
`vg_ffdh_generate_parameters` as emitted (`Impl.Ffdh.X86_64.Fn`), over any
implementation of the Miller–Rabin round and its arithmetic (`RoundImpl`),
each with its whole stack wiped by its cleanup at the implementation's
level. Each one's code is its code over a stub of the multiplication (and
of the round), with the implementation's where it runs them (`FillG`,
`fill_gen`): the kernel evaluates what the cleanup needs of the stub once,
and the implementation what it needs of its own code where it is defined
(`RoundImpl.mmSide`, `RoundImpl.montSide`, `RoundImpl.side`).
-/

-- separate module: the kernel's evaluation of the cleanup's side conditions, which a registration file may not hold

@[expose] public section

namespace VG.Proof.Ffdh.X86_64.RoundScrub

open VG.X86_64 VG.X86_64.Scrub VG.Impl.Scrub.X86_64
open VG.Proof.MillerRabin.X86_64 (RoundImpl)

/-- A stub of the Montgomery multiplication. -/
abbrev stubMM : Nat → Nat → Nat → Prog isa := fun _ _ _ => .call "mm" (.block [])

/-- The stack the multiplication (called) needs. -/
def mmStack : String → Nat := fun _ => 8

theorem precompute_stub :
    stubSideG (Cached.codeWith stubMM .call) VecLevel.sse.level mmStack 8 [] = true := by lit_decide

/-- `Spec.Ffdh.generationPrecomputeApi`'s function as emitted over `v` meets
its contract in constant time and returns without secret residue. -/
theorem precompute_scrubbed (v : RoundImpl) :
    VerifiedScrubbed target (Impl.Ffdh.X86_64.Fn.generationPrecomputeBody v.level v.mm)
      (Spec.Ffdh.generationPrecomputeApi.contract (X86_64.abi.withConsts Impl.Ffdh.X86_64.VettedValidation.tableConsts) 8)
      32 :=
  verifiedScrubbedAllFillG (api := Spec.Ffdh.generationPrecomputeApi)
    { code := Cached.precomputeCode v
      verified := Cached.precomputeCode_verified v
      spSafe := Cached.precomputeCode_sp v } _
    (Proof.Ffdh.X86_64.Scrub.generationPrecomputeOut 8 Impl.Ffdh.X86_64.VettedValidation.tableConsts)
    (by have hm := v.mmSide; unfold Cached.precomputeCode Cached.codeWith; fill_gen)
    (Nat.zero_le _) (Nat.le_refl _) (ha := precompute_stub)

theorem precompute_spSafe (v : RoundImpl) :
    (Impl.Ffdh.X86_64.Fn.generationPrecomputeBody v.level v.mm).all (fun i => !isa.writesSp i) = true :=
  scrubKs_spSafe (Cached.precomputeCode_sp v)

/-- `parameterSearch`'s state: a word of it. -/
theorem state_word {m₁ m₂ : Mem} {o : Addr} (d : Nat) (hd : d + 8 ≤ 128)
    (h : ∀ a, Region.Contains ⟨o, 128⟩ a 1 → m₁ a = m₂ a) :
    m₂.readW (o + BitVec.ofNat 64 d) 64 = m₁.readW (o + BitVec.ofNat 64 d) 64 :=
  Mem.readW_congr fun t ht => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact (h _ (Scrub.contains_of (by omega))).symm

theorem key_stub :
    stubCalleeG (Impl.Ffdh.X86_64.Cached.Search.code (.call "a" (Cached.attemptWith stubMM .call))) VecLevel.sse.level
      mmStack 72 = true := by lit_decide

/-- The search `cachedKeySearchVia` calls is the search over `v`, its
multiplications made through the slot. -/
theorem key_slotted (v : RoundImpl) :
    Slotted (slotOffs 9 [v.mmName]) 0 (Cached.SearchProof.keyCode v)
      (Impl.Ffdh.X86_64.Fn.cachedKeyShared v.mmName v.mmBody) := by
  unfold Cached.SearchProof.keyCode Cached.SearchProof.attemptCall Cached.attemptCode Cached.attemptWith
    Impl.Ffdh.X86_64.Fn.cachedKeyShared
  rw [v.mmEq]
  slotted

/-- `Spec.Ffdh.cachedKeySearchContract`'s postcondition, of what it reads. -/
def KeyPosted (pLen : Nat) (dom : List Byte) (keys scalars : Nat) (tape x y : List Byte)
    (state used : List (BitVec 64)) (r : BitVec 32) : Prop :=
  let result := Spec.Ffdh.vettedKeySearch (Spec.Ffdh.domainOf pLen dom) pLen ⟨keys, scalars⟩ tape
  r.toNat = result.status ∧
  (match result.outcome with
    | .accepted sx sy => x = Spec.Rsa.i2osp sx pLen ∧ y = Spec.Rsa.i2osp sy pLen
    | _ => x = List.replicate pLen 0 ∧ y = List.replicate pLen 0) ∧
  state = [BitVec.ofNat 64 result.retries.keys, BitVec.ofNat 64 result.retries.scalars, BitVec.ofNat 64 pLen,
    BitVec.ofNat 64 (if result.status = 0 then pLen else 0)] ∧
  used = [BitVec.ofNat 64 result.used]

/-- `Spec.Ffdh.cachedKeySearchApi`'s function as emitted over `v` meets its
contract in constant time and returns without secret residue. -/
theorem key_scrubbed (v : RoundImpl) :
    VerifiedScrubbed target (Impl.Ffdh.X86_64.Fn.cachedKeySearchVia v.level v.mmName v.mmBody)
      (Spec.Ffdh.cachedKeySearchApi.contract (X86_64.abi.withFns [v.mmName]) 264) 32 := by
  refine verifiedScrubbedSlottedA (sig := Spec.Ffdh.cachedKeySearchSig) (stack := 72) (bytes := 88) (b := 88) v.level
    (Cached.SearchProof.key_verified v) (key_slotted v) (Cached.SearchProof.keyCode_sp v)
    (calleeSide_of_fillG (by
      have hm := v.mmSide
      unfold Cached.SearchProof.keyCode Cached.SearchProof.attemptCall Cached.attemptCode Cached.attemptWith
      fill_gen) (Nat.zero_le _) key_stub) (by show 6 ≤ 15; decide) (by show 0 < 9; decide)
    (by simp only [List.length_cons, List.length_nil]; show 8 * (9 + 1) ≤ 88 ∧ _; decide)
    (by show 8 * 9 + 8 ≤ 88 ∧ _; decide) (by decide)
    (fun vs m₁ m₂ hl hb _ h => ?_) (fun vs m₁ m₂ m' r hl hp hb _ h => ?_)
    (fun vs m m₁ m₂ r hl hp hb h => ?_) Cached.SearchProof.key_sat264 (fun vs m₁ m₂ hl hp hb _ => ?_)
  · match vs, hl with
    | [x, xLen, y, yLen, used, dom, domLen, pLen, rand, randLen, scr, scrLen, state, ctx, ctxLen], _ =>
      simp only [Spec.Ffdh.cachedKeySearchSig, Spec.Ffdh.keySearchSig, Sig.bufs, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Elem.size] at hb
      obtain ⟨-, -, -, hd, -, -, hs, hc⟩ := hb
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := h
      have ed : Spec.Rsa.bytesAt m₂ dom domLen.toNat = Spec.Rsa.bytesAt m₁ dom domLen.toNat := Scrub.bytesAt_of hd
      have ec : Spec.Rsa.wordsAt m₂ ctx ctxLen.toNat = Spec.Rsa.wordsAt m₁ ctx ctxLen.toNat := Scrub.wordsAt_of hc
      have e0 := state_word 0 (by decide) hs
      rw [show state + BitVec.ofNat 64 0 = state from BitVec.add_zero _] at e0
      have e8 : m₂.readW (state + 8) 64 = m₁.readW (state + 8) 64 := state_word 8 (by decide) hs
      have e16 : m₂.readW (state + 16) 64 = m₁.readW (state + 16) 64 := state_word 16 (by decide) hs
      refine ⟨a1, a2, a3, a4, a5, ?_, ?_, ?_, ?_, ?_⟩
      · show Spec.Ffdh.domainValid _ (Spec.Rsa.bytesAt m₂ dom domLen.toNat) = true
        rw [ed]; exact a6
      · show (m₂.readW state 64).toNat ≤ 128
        rw [e0]; exact a7
      · show (m₂.readW (state + 8) 64).toNat ≤ 128
        rw [e8]; exact a8
      · show m₂.readW (state + 16) 64 = _
        rw [e16]; exact a9
      · show Spec.Ffdh.generationContextAt m₂ ctx ctxLen.toNat pLen.toNat (Spec.Rsa.bytesAt m₂ dom domLen.toNat)
        unfold Spec.Ffdh.generationContextAt at a10 ⊢
        rw [ed, ec]; exact a10
  · match vs, hl with
    | [x, xLen, y, yLen, used, dom, domLen, pLen, rand, randLen, scr, scrLen, state, ctx, ctxLen], _ =>
      simp only [Spec.Ffdh.cachedKeySearchSig, Spec.Ffdh.keySearchSig, Sig.bufs, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Elem.size] at hb
      obtain ⟨-, -, -, hd, hr, -, hs, -⟩ := hb
      have e0 := state_word 0 (by decide) hs
      rw [show state + BitVec.ofNat 64 0 = state from BitVec.add_zero _] at e0
      have e8 : m₂.readW (state + 8) 64 = m₁.readW (state + 8) 64 := state_word 8 (by decide) hs
      have e16 : m₂.readW (state + 16) 64 = m₁.readW (state + 16) 64 := state_word 16 (by decide) hs
      have h' : KeyPosted pLen.toNat (Spec.Rsa.bytesAt m₁ dom domLen.toNat) (m₁.readW state 64).toNat
        (m₁.readW (state + 8) 64).toNat (Spec.Rsa.bytesAt m₁ rand randLen.toNat) (Spec.Rsa.bytesAt m' x pLen.toNat)
        (Spec.Rsa.bytesAt m' y pLen.toNat) (Spec.Rsa.wordsAt m' state 4) (Spec.Rsa.wordsAt m' used 1) r := h
      show KeyPosted pLen.toNat (Spec.Rsa.bytesAt m₂ dom domLen.toNat) (m₂.readW state 64).toNat
        (m₂.readW (state + 8) 64).toNat (Spec.Rsa.bytesAt m₂ rand randLen.toNat) (Spec.Rsa.bytesAt m' x pLen.toNat)
        (Spec.Rsa.bytesAt m' y pLen.toNat) (Spec.Rsa.wordsAt m' state 4) (Spec.Rsa.wordsAt m' used 1) r
      rw [Scrub.bytesAt_of hd, Scrub.bytesAt_of hr, e0, e8]
      exact h'
  · match vs, hl with
    | [x, xLen, y, yLen, used, dom, domLen, pLen, rand, randLen, scr, scrLen, state, ctx, ctxLen], _ =>
      simp only [Spec.Ffdh.cachedKeySearchSig, Spec.Ffdh.keySearchSig, Sig.bufs, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Elem.size] at hb
      obtain ⟨hx, hy, hu, -, -, -, hs, -⟩ := hb
      obtain ⟨-, -, ex, ey, -⟩ := hp
      have ex' : xLen.toNat = pLen.toNat := ex
      have ey' : yLen.toNat = pLen.toNat := ey
      have h' : KeyPosted pLen.toNat (Spec.Rsa.bytesAt m dom domLen.toNat) (m.readW state 64).toNat
        (m.readW (state + 8) 64).toNat (Spec.Rsa.bytesAt m rand randLen.toNat) (Spec.Rsa.bytesAt m₁ x pLen.toNat)
        (Spec.Rsa.bytesAt m₁ y pLen.toNat) (Spec.Rsa.wordsAt m₁ state 4) (Spec.Rsa.wordsAt m₁ used 1) r := h
      show KeyPosted pLen.toNat (Spec.Rsa.bytesAt m dom domLen.toNat) (m.readW state 64).toNat
        (m.readW (state + 8) 64).toNat (Spec.Rsa.bytesAt m rand randLen.toNat) (Spec.Rsa.bytesAt m₂ x pLen.toNat)
        (Spec.Rsa.bytesAt m₂ y pLen.toNat) (Spec.Rsa.wordsAt m₂ state 4) (Spec.Rsa.wordsAt m₂ used 1) r
      rw [ex'] at hx
      rw [ey'] at hy
      rw [Scrub.bytesAt_of hx, Scrub.bytesAt_of hy, Scrub.wordsAt_of hs, Scrub.wordsAt_of hu]
      exact h'
  · match vs, hl with
    | [x, xLen, y, yLen, used, dom, domLen, pLen, rand, randLen, scr, scrLen, state, ctx, ctxLen], _ =>
      simp only [Spec.Ffdh.cachedKeySearchSig, Spec.Ffdh.keySearchSig, Sig.bufs, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Elem.size] at hb
      obtain ⟨-, -, -, hd, hr, -, hs, -⟩ := hb
      have e0 := state_word 0 (by decide) hs
      rw [show state + BitVec.ofNat 64 0 = state from BitVec.add_zero _] at e0
      have e8 : m₂.readW (state + 8) 64 = m₁.readW (state + 8) 64 := state_word 8 (by decide) hs
      have e16 : m₂.readW (state + 16) 64 = m₁.readW (state + 16) 64 := state_word 16 (by decide) hs
      show (Spec.Rsa.bytesAt m₁ dom domLen.toNat).map (·.toNat) ++ (Spec.Rsa.wordsAt m₁ state 4).map (·.toNat) ++
          (Spec.Ffdh.vettedKeySearch (Spec.Ffdh.domainOf pLen.toNat (Spec.Rsa.bytesAt m₁ dom domLen.toNat)) pLen.toNat
            ⟨(m₁.readW state 64).toNat, (m₁.readW (state + 8) 64).toNat⟩ (Spec.Rsa.bytesAt m₁ rand randLen.toNat)).statuses =
        (Spec.Rsa.bytesAt m₂ dom domLen.toNat).map (·.toNat) ++ (Spec.Rsa.wordsAt m₂ state 4).map (·.toNat) ++
          (Spec.Ffdh.vettedKeySearch (Spec.Ffdh.domainOf pLen.toNat (Spec.Rsa.bytesAt m₂ dom domLen.toNat)) pLen.toNat
            ⟨(m₂.readW state 64).toNat, (m₂.readW (state + 8) 64).toNat⟩ (Spec.Rsa.bytesAt m₂ rand randLen.toNat)).statuses
      rw [Scrub.bytesAt_of hd, Scrub.bytesAt_of hr, Scrub.wordsAt_of hs, e0, e8]

theorem key_spSafe (v : RoundImpl) :
    (Impl.Ffdh.X86_64.Fn.cachedKeySearchVia v.level v.mmName v.mmBody).all (fun i => !isa.writesSp i) = true :=
  withSaveArgs_spSafe (scrubKs_spSafe (forwardS_spSafe ((key_slotted v).all (fun _ => rfl) (Cached.SearchProof.keyCode_sp v))))

/-- The stack the round and the multiplication (both called) need. -/
def searchStack : String → Nat := fun s => if s = "r" then 128 else if s = "prep" then 16 else 8

theorem search_stub :
    stubCalleeG (Impl.Ffdh.X86_64.Generation.Search.code (Impl.Ffdh.X86_64.ParameterCandidate.code stubMM
      (Impl.Ffdh.X86_64.ParameterCandidate.prepareCall "prep" stubMM) (Impl.MillerRabin.X86_64.Caller.call "r" (.block []))))
      VecLevel.sse.level searchStack 160 = true := by lit_decide

/-! ## The search's calls through slots -/

/-- The functions the search calls through slots. -/
def searchFns (v : RoundImpl) : List String := [v.mmName, "vg_ffdh_prepare_modulus" ++ v.arithSuffix, v.name]

/-- The search as emitted over `v`. -/
def searchFn (v : RoundImpl) : Prog isa :=
  Impl.Ffdh.X86_64.Fn.sievedParameterSearch v.level v.mmName v.mmBody ("vg_ffdh_prepare_modulus" ++ v.arithSuffix) v.name v.code

/-- The code `v`'s search calls, which is the same for every `v`. -/
def searchShared (v : RoundImpl) : Prog isa :=
  Impl.Ffdh.X86_64.Fn.searchShared v.mmName v.mmBody ("vg_ffdh_prepare_modulus" ++ v.arithSuffix)
    (Impl.Ffdh.X86_64.ParameterCandidate.prepareModulus (Impl.Bignum.X86_64.MontFn.call v.mmName v.mmBody)
      (Impl.Bignum.X86_64.R2Words.choice (Impl.Bignum.X86_64.MontFn.call v.mmName v.mmBody))) v.name v.code

theorem search_slotted (v : RoundImpl) :
    Slotted (slotOffs 4 (searchFns v)) 0 (Generation.searchCode v) (searchShared v) := by
  unfold Generation.searchCode Proof.Ffdh.X86_64.ParameterCandidate.candidateCode
  rw [v.mmEq]
  have h₀ : ∀ o a b, Slotted (slotOffs 4 (searchFns v)) 32 (Impl.Bignum.X86_64.MontFn.call v.mmName v.mmBody o a b)
      (.seq (.block (Impl.Bignum.X86_64.MontFn.args o a b)) (Impl.Ffdh.X86_64.Fn.searchSlot 0 v.mmName v.mmBody)) :=
    fun _ _ _ => .seq (.refl _) (.slot _ (.head _))
  have h₁ : ∀ c, Slotted (slotOffs 4 (searchFns v)) 32 (.call ("vg_ffdh_prepare_modulus" ++ v.arithSuffix) c)
      (Impl.Ffdh.X86_64.Fn.searchSlot 1 ("vg_ffdh_prepare_modulus" ++ v.arithSuffix) c) :=
    fun _ => .slot _ (.tail _ (.head _))
  have h₂ : Slotted (slotOffs 4 (searchFns v)) 32 (Impl.MillerRabin.X86_64.Caller.call v.name v.code)
      (.seq (.block Impl.MillerRabin.X86_64.Caller.save) (.seq (Impl.Ffdh.X86_64.Fn.searchSlot 2 v.name v.code)
        (.block Impl.MillerRabin.X86_64.Caller.restore))) :=
    .seq (.refl _) (.seq (.slot _ (.tail _ (.tail _ (.head _)))) (.refl _))
  refine .seq (.refl _) (.seq (.loop _ (.seq (.refl _) (.seq (.ite _ (.refl _) (.seq (.frame _ _ (.seq (.refl _) ?_))
    (.refl _))) (.refl _)))) (.refl _))
  have phase : ∀ {prep next next' : Prog isa} {q : Bool} {c : Impl.Ffdh.X86_64.ParameterCandidate.Checks},
      Slotted (slotOffs 4 (searchFns v)) 32 next next' → Slotted (slotOffs 4 (searchFns v)) 32
        (Impl.Ffdh.X86_64.ParameterCandidate.phaseTest
        (Impl.Bignum.X86_64.MontFn.call v.mmName v.mmBody)
        (Impl.Ffdh.X86_64.ParameterCandidate.prepareCall ("vg_ffdh_prepare_modulus" ++ v.arithSuffix) (Impl.Bignum.X86_64.MontFn.call v.mmName v.mmBody))
        (Impl.MillerRabin.X86_64.Caller.call v.name v.code) prep q c next)
        (Impl.Ffdh.X86_64.ParameterCandidate.phaseTest
        (fun o a b => .seq (.block (Impl.Bignum.X86_64.MontFn.args o a b)) (Impl.Ffdh.X86_64.Fn.searchSlot 0 v.mmName v.mmBody))
        (Impl.Ffdh.X86_64.Fn.searchSlot 1 ("vg_ffdh_prepare_modulus" ++ v.arithSuffix)
          (Impl.Ffdh.X86_64.ParameterCandidate.prepareModulus (Impl.Bignum.X86_64.MontFn.call v.mmName v.mmBody)
            (Impl.Bignum.X86_64.R2Words.choice (Impl.Bignum.X86_64.MontFn.call v.mmName v.mmBody))))
        (.seq (.block Impl.MillerRabin.X86_64.Caller.save) (.seq (Impl.Ffdh.X86_64.Fn.searchSlot 2 v.name v.code)
          (.block Impl.MillerRabin.X86_64.Caller.restore))) prep q c next') := fun hn =>
    .seq (.refl _) (.seq (.refl _) (.seq (.refl _) (.seq (.seq (h₁ _) (.seq (.refl _) (.loop _ (.seq (.refl _)
      (.seq (.seq (.refl _) (.ite _ (.refl _) (.seq (.seq (h₀ _ _ _) h₂) (.refl _)))) (.refl _))))))
      (.seq (.refl _) (.ite _ hn (.refl _))))))
  exact .seq (.seq (.refl _) (.ite _ (.refl _) (.seq (.refl _) (.seq (.refl _) (.seq (.refl _) (.ite _
    (.seq (.refl _) (.seq (.refl _) (.seq (.refl _) (.ite _ (.seq (.refl _) (.ite _ (.seq (.refl _)
      (.seq (.refl _) (.seq (.refl _) (.seq (.refl _) (.seq (.refl _) (.ite _ (.seq (.refl _)
        (.seq (.refl _) (.seq (.refl _) (.seq (.refl _) (.seq (.refl _) (.ite _ (.seq (.refl _)
          (phase (phase (phase (.refl _))))) (.refl _))))))) (.refl _))))))) (.refl _))) (.refl _))))) (.refl _))))))) (.refl _)

/-- `sievedParameterSearchAskedContract`'s postcondition, of what it reads. -/
def Posted (bits gen outLen attempts : Nat) (tape out : List Byte) (used state : List (BitVec 64)) (r : BitVec 32) : Prop :=
  let result := Spec.Ffdh.sievedParameterSearch bits gen attempts tape
  r.toNat = result.status ∧
  out = (match result with
    | .accepted p _ => Spec.Rsa.i2osp p outLen
    | _ => List.replicate outLen 0) ∧
  used = [BitVec.ofNat 64 result.used] ∧
  ∃ requested, state = [BitVec.ofNat 64 result.remaining, BitVec.ofNat 64 outLen,
    BitVec.ofNat 64 (Spec.Ffdh.parameterEntropy bits), BitVec.ofNat 64 requested] ∧
    Proof.Ffdh.Asked bits result requested

/-- `Proof.Ffdh.sievedParameterSearchAskedApi`'s function as emitted over `v`
meets its contract in constant time and returns without secret residue. -/
theorem search_asked (v : RoundImpl) :
    VerifiedScrubbed target (searchFn v)
      (Proof.Ffdh.sievedParameterSearchAskedContract (X86_64.abi.withFns (searchFns v)) 272) 32 := by
  refine verifiedScrubbedSlottedA (sig := Spec.Ffdh.parameterSearchSig) (stack := 160) (bytes := 56) (b := 40) v.level
    (Generation.search_verified v) (search_slotted v) (Generation.searchCode_sp v)
    (calleeSide_of_fillG (by
      have hm := v.mmSide
      have hr := calleeSide_call v.side
      unfold Generation.searchCode ParameterCandidate.candidateCode
      fill_gen) (Nat.zero_le _) search_stub) (by show 6 ≤ 10; decide) (by show 0 < 4; decide)
    (by simp only [List.length_cons, List.length_nil]; show 8 * (4 + 3) ≤ 56 ∧ _; decide)
    (by show 8 * 4 + 8 ≤ 40 ∧ _; decide) (by decide)
    (fun vs m₁ m₂ hl hb _ h => ?_) (fun vs m₁ m₂ m' r hl hp hb _ h => ?_)
    (fun vs m m₁ m₂ r hl hp hb h => ?_) Generation.search_sat (fun vs m₁ m₂ hl hp hb _ => ?_)
  · match vs, hl with
    | [out, outLen, used, bits, gen, rand, randLen, scr, scrLen, state], _ =>
      simp only [Spec.Ffdh.parameterSearchSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Elem.size] at hb
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := h
      have hs := hb.2.2.2.2
      have e0 := state_word 0 (by decide) hs
      rw [show state + BitVec.ofNat 64 0 = state from BitVec.add_zero _] at e0
      have e6 : (m₂.readW state 64).toNat ≤ Spec.Ffdh.parameterAttempts _ := e0.symm ▸ a6
      have e7 : m₂.readW (state + 8) 64 = _ := (state_word 8 (by decide) hs).trans a7
      have e8 : m₂.readW (state + 16) 64 = _ := (state_word 16 (by decide) hs).trans a8
      exact ⟨a1, a2, a3, a4, a5, e6, e7, e8, a9⟩
  · match vs, hl with
    | [out, outLen, used, bits, gen, rand, randLen, scr, scrLen, state], _ =>
      simp only [Spec.Ffdh.parameterSearchSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Elem.size] at hb
      have e0 := state_word 0 (by decide) hb.2.2.2.2
      rw [show state + BitVec.ofNat 64 0 = state from BitVec.add_zero _] at e0
      have er : Spec.Rsa.bytesAt m₂ rand randLen.toNat = Spec.Rsa.bytesAt m₁ rand randLen.toNat := Scrub.bytesAt_of hb.2.2.1
      have h' : Posted bits.toNat (gen.setWidth 32).toNat outLen.toNat (m₁.readW state 64).toNat (Spec.Rsa.bytesAt m₁ rand randLen.toNat)
        (Spec.Rsa.bytesAt m' out outLen.toNat) (Spec.Rsa.wordsAt m' used 1) (Spec.Rsa.wordsAt m' state 4) r := h
      show Posted bits.toNat (gen.setWidth 32).toNat outLen.toNat (m₂.readW state 64).toNat (Spec.Rsa.bytesAt m₂ rand randLen.toNat)
        (Spec.Rsa.bytesAt m' out outLen.toNat) (Spec.Rsa.wordsAt m' used 1) (Spec.Rsa.wordsAt m' state 4) r
      rw [e0, er]
      exact h'
  · match vs, hl with
    | [out, outLen, used, bits, gen, rand, randLen, scr, scrLen, state], _ =>
      simp only [Spec.Ffdh.parameterSearchSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Elem.size] at hb
      have h' : Posted bits.toNat (gen.setWidth 32).toNat outLen.toNat (m.readW state 64).toNat (Spec.Rsa.bytesAt m rand randLen.toNat)
        (Spec.Rsa.bytesAt m₁ out outLen.toNat) (Spec.Rsa.wordsAt m₁ used 1) (Spec.Rsa.wordsAt m₁ state 4) r := h
      show Posted bits.toNat (gen.setWidth 32).toNat outLen.toNat (m.readW state 64).toNat (Spec.Rsa.bytesAt m rand randLen.toNat)
        (Spec.Rsa.bytesAt m₂ out outLen.toNat) (Spec.Rsa.wordsAt m₂ used 1) (Spec.Rsa.wordsAt m₂ state 4) r
      rw [Scrub.bytesAt_of hb.1, Scrub.wordsAt_of hb.2.1, Scrub.wordsAt_of hb.2.2.2.2]
      exact h'
  · match vs, hl with
    | [out, outLen, used, bits, gen, rand, randLen, scr, scrLen, state], _ =>
      simp only [Spec.Ffdh.parameterSearchSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Elem.size] at hb
      show (Spec.Rsa.bytesAt m₁ rand randLen.toNat).map (·.toNat) ++ (Spec.Rsa.wordsAt m₁ state 4).map (·.toNat) =
        (Spec.Rsa.bytesAt m₂ rand randLen.toNat).map (·.toNat) ++ (Spec.Rsa.wordsAt m₂ state 4).map (·.toNat)
      rw [Scrub.bytesAt_of hb.2.2.1, Scrub.wordsAt_of hb.2.2.2.2]

theorem search_scrubbed (v : RoundImpl) :
    VerifiedScrubbed target (searchFn v)
      (Spec.Ffdh.sievedParameterSearchContract (X86_64.abi.withFns (searchFns v)) 272) 32 :=
  Proof.Ffdh.sievedParameterSearch_imp (search_asked v) id

theorem search_public (v : RoundImpl) :
    Spec.Ffdh.sievedParameterSearchOut.Of (X86_64.abi.withFns (searchFns v)) (searchFn v)
      (Spec.Ffdh.sievedParameterSearchContract (X86_64.abi.withFns (searchFns v)) 272) :=
  Proof.Ffdh.sievedParameterSearch_public (search_asked v)

theorem search_spSafe (v : RoundImpl) : (searchFn v).all (fun i => !isa.writesSp i) = true :=
  withSaveArgs_spSafe (scrubKs_spSafe (forwardS_spSafe ((search_slotted v).all (fun _ => rfl) (Generation.searchCode_sp v))))

/-! ## `vg_ffdh_generate_key_precompute` in the frame that saves `rbp` -/

private theorem toNat_swC (x : BitVec 64) : (x.setWidth abi.ptrBits).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, ScrubAbi.plain.ptrBits]
  exact Nat.mod_eq_of_lt x.isLt

/-- The precomputation's contract reads the memory only within its buffers,
and is met for the stack of the frame that copies its stack argument, for
code that uses `stack` bytes of stack. -/
theorem precompute_saveFactsS {stack : Nat}
    (hsat : ∃ s, (Spec.Ffdh.generationPrecomputeContract
      (abi.withConsts Impl.Ffdh.X86_64.VettedValidation.tableConsts) (stack + 24 + 8)).pre s) :
    SaveArgsFactsC Spec.Ffdh.generationPrecomputeApi Impl.Ffdh.X86_64.VettedValidation.tableConsts stack 24 where
  uniform := by
    refine ⟨_, _, _, fun n => (rfl : Spec.Ffdh.generationPrecomputeContract (abiC _) n = _), ?_, ?_, ?_⟩
    · show PreLocalA Spec.Ffdh.generationPrecomputeSig _
      intro vs m₁ m₂ hl hb _ h
      match vs, hl with
      | [_, _, dom, domLen, _, _, _], _ =>
        simp only [Spec.Ffdh.generationPrecomputeSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq, Elem.size] at hb
        have e : ∀ X, X = domLen.toNat → Spec.Rsa.bytesAt m₂ dom X = Spec.Rsa.bytesAt m₁ dom X :=
          fun X hX => hX ▸ Scrub.bytesAt_of hb.2.1
        change @Curry.apply (Mem → Prop) [_, _, _, _, _, _, _] _ _ m₁ at h
        change @Curry.apply (Mem → Prop) [_, _, _, _, _, _, _] _ _ m₂
        dsimp only [Curry.apply, ArgWord.ofRaw] at h ⊢
        obtain ⟨h1, h2, h3, h4, h5⟩ := h
        exact ⟨h1, h2, h3, h4,
          (congrArg (fun l => Spec.Ffdh.domainValid _ l = true) (e _ (toNat_swC domLen))).mpr h5⟩
    · show PostLocalP Spec.Ffdh.generationPrecomputeSig _ _
      intro vs m₁ m₂ m' r hl _ hb _ h
      match vs, hl with
      | [_, _, dom, domLen, _, _, _], _ =>
        simp only [Spec.Ffdh.generationPrecomputeSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq, Elem.size] at hb
        have e : ∀ X, X = domLen.toNat → Spec.Rsa.bytesAt m₂ dom X = Spec.Rsa.bytesAt m₁ dom X :=
          fun X hX => hX ▸ Scrub.bytesAt_of hb.2.1
        change @Curry.apply (Mem → Mem → BitVec _ → Prop) [_, _, _, _, _, _, _] _ _ m₁ m' r at h
        change @Curry.apply (Mem → Mem → BitVec _ → Prop) [_, _, _, _, _, _, _] _ _ m₂ m' r
        dsimp only [Curry.apply, ArgWord.ofRaw] at h ⊢
        obtain ⟨h1, h2⟩ := h
        exact ⟨h1, (congrArg (fun l => Spec.Ffdh.generationPrecompute _ l = _) (e _ (toNat_swC domLen))).mpr h2⟩
    · refine Sig.LeakLocalL.toP ?_
      show Sig.Local abi.ptrBits Spec.Ffdh.generationPrecomputeSig _
      intro vs m₁ m₂ hl hb _
      match vs, hl with
      | [_, _, dom, domLen, _, _, _], _ =>
        simp only [Spec.Ffdh.generationPrecomputeSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq, Elem.size] at hb
        have e : ∀ X, X = domLen.toNat → Spec.Rsa.bytesAt m₂ dom X = Spec.Rsa.bytesAt m₁ dom X :=
          fun X hX => hX ▸ Scrub.bytesAt_of hb.2.1
        change @Curry.apply (Mem → List Nat) [_, _, _, _, _, _, _] _ _ m₁ =
          @Curry.apply (Mem → List Nat) [_, _, _, _, _, _, _] _ _ m₂
        dsimp only [Curry.apply, ArgWord.ofRaw]
        exact congrArg (fun l => List.map (·.toNat) l) (e _ (toNat_swC domLen)).symm
  args := by decide
  frame := by decide
  sat := hsat

/-- `precompute_saveFactsS` for code that uses 8 bytes of stack. -/
theorem precompute_saveFacts :
    SaveArgsFactsC Spec.Ffdh.generationPrecomputeApi Impl.Ffdh.X86_64.VettedValidation.tableConsts 8 24 :=
  precompute_saveFactsS Cached.precompute_sat40

/-- `verifiedScrubbedAllFillG` of a function with tables of constants, in
a frame that saves `rbp` and copies the stack arguments. -/
theorem verifiedScrubbedAllFillGAC {lm : Nat} {api : Api} (r : Unscrubbed api target) (v : VecLevel) {a : Prog isa}
    {ks k : Nat} {n : String → Nat} {stack rb b : Nat} {cs : List (String × List (BitVec 64))}
    (hpost : ∀ k, PostOut (api.contract (abiC cs) k) (retBitsOf r)) (hf : FillG k n a r.code)
    (hks : ks ≤ k) (hk : k ≤ v.level)
    (hsf : SaveArgsFactsC api cs stack b)
    (hA : r.contract = api.contract (abiC cs) r.stack := by exact rfl)
    (hn : r.stack = stack := by rfl) (hb : retBitsOf r = rb := by rfl) (htb : r.tables = [] := by rfl)
    (ha : stubSideG a ks n stack [] = true := by lit_decide)
    (hl : litSide stack rb = true := by decide) :
    VerifiedScrubbed target (Impl.Save.X86_64.withSaveArgs b (nStack api.sig) (scrubAll v rb stack r.code lm))
      (api.contract (abiC cs) (stack + b + 8)) rb := by
  have hpr : PostOut r.contract (retBitsOf r) := by rw [hA]; exact hpost _
  have h := verifiedScrubbedAllFillG (lm := lm) r v hpr hf hks hk [] hn hb htb ha hl
  have ha' := ha
  simp only [stubSideG, ble_depthGK, lvAll_eq, Bool.and_eq_true, decide_eq_true_eq] at ha'
  obtain ⟨⟨hd, -⟩, ht⟩ := ha'
  have hl' := hl
  simp only [litSide, Bool.and_eq_true, beq_iff_eq] at hl'
  have hin : UpperLock.inames (scrubAll v rb stack r.code lm) = UpperLock.inames r.code := scrubKs_inames_eq ..
  rw [hA, hn] at h
  subst hn hb
  exact VerifiedScrubbed.savedArgsC h (scrubKs_spSafe r.spSafe)
    (scrubKs_depth_of (Nat.le_trans hf.depth_le hd) hl'.1.1.2)
    (by rw [tablesCall, hin, hf.inames_eq]; exact ht) (hpost _) hsf

/-- `precompute_scrubbed` in the frame that saves `rbp` and copies the stack
argument. -/
theorem precompute_scrubbedA (v : RoundImpl) :
    VerifiedScrubbed target (Impl.Ffdh.X86_64.Fn.generationPrecompute v.level v.mm)
      (Spec.Ffdh.generationPrecomputeApi.contract (X86_64.abi.withConsts Impl.Ffdh.X86_64.VettedValidation.tableConsts) 40)
      32 :=
  verifiedScrubbedAllFillGAC (api := Spec.Ffdh.generationPrecomputeApi)
    { code := Cached.precomputeCode v
      verified := Cached.precomputeCode_verified v
      spSafe := Cached.precomputeCode_sp v } _
    (fun k => Proof.Ffdh.X86_64.Scrub.generationPrecomputeOut k Impl.Ffdh.X86_64.VettedValidation.tableConsts)
    (by have hm := v.mmSide; unfold Cached.precomputeCode Cached.codeWith; fill_gen)
    (Nat.zero_le _) (Nat.le_refl _) precompute_saveFacts (ha := precompute_stub)

theorem precompute_spSafeA (v : RoundImpl) :
    (Impl.Ffdh.X86_64.Fn.generationPrecompute v.level v.mm).all
      (fun i => !isa.writesSp i) = true :=
  withSaveArgs_spSafe (precompute_spSafe v)

end VG.Proof.Ffdh.X86_64.RoundScrub
