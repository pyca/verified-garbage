module

public import VerifiedGarbage.Proof.Ffdh.ParameterPublic
public import VerifiedGarbage.Impl.Ffdh.X86_64.Fn
public import VerifiedGarbage.Proof.Ffdh.X86_64.Cached.PrecomputeVerified
public import VerifiedGarbage.Proof.Ffdh.X86_64.Cached.SearchProof.Verified
public import VerifiedGarbage.Proof.Ffdh.X86_64.Generation.SearchVerified
public import VerifiedGarbage.Proof.Ffdh.X86_64.Scrub
public import VerifiedGarbage.Proof.Framework.X86_64.ScrubFillG
public import VerifiedGarbage.Proof.Framework.X86_64.SlotCalls
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.X86_64.SlottedTac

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
    VerifiedScrubbed target (Impl.Ffdh.X86_64.Fn.generationPrecompute v.level v.mm)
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
    (Impl.Ffdh.X86_64.Fn.generationPrecompute v.level v.mm).all (fun i => !isa.writesSp i) = true :=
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
      (Spec.Ffdh.cachedKeySearchApi.contract (X86_64.abi.withFns [v.mmName]) 168) 32 := by
  refine verifiedScrubbedSlotted (sig := Spec.Ffdh.cachedKeySearchSig) (stack := 72) (bytes := 88) v.level
    (Cached.SearchProof.key_verified v) (key_slotted v) (Cached.SearchProof.keyCode_sp v)
    (calleeSide_of_fillG (by
      have hm := v.mmSide
      unfold Cached.SearchProof.keyCode Cached.SearchProof.attemptCall Cached.attemptCode Cached.attemptWith
      fill_gen) (Nat.zero_le _) key_stub) (by show 6 ≤ 15; decide)
    (by simp only [List.length_cons, List.length_nil]; show 8 * (9 + 1) ≤ 88 ∧ _; decide) (by decide)
    (fun vs m₁ m₂ hl hb _ h => ?_) (fun vs m₁ m₂ m' r hl hp hb _ h => ?_)
    (fun vs m m₁ m₂ r hl hp hb h => ?_) Cached.SearchProof.key_sat168 (fun f hf vs m₁ m₂ hl hp hb _ => ?_)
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
  · obtain rfl := Option.some.inj hf
    match vs, hl with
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
  scrubKs_spSafe (forwardS_spSafe ((key_slotted v).all (fun _ => rfl) (Cached.SearchProof.keyCode_sp v)))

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
      (Proof.Ffdh.sievedParameterSearchAskedContract (X86_64.abi.withFns (searchFns v)) 224) 32 := by
  refine verifiedScrubbedSlotted (sig := Spec.Ffdh.parameterSearchSig) (stack := 160) (bytes := 56) v.level
    (Generation.search_verified v) (search_slotted v) (Generation.searchCode_sp v)
    (calleeSide_of_fillG (by
      have hm := v.mmSide
      have hr := calleeSide_call v.side
      unfold Generation.searchCode ParameterCandidate.candidateCode
      fill_gen) (Nat.zero_le _) search_stub) (by show 6 ≤ 10; decide)
    (by simp only [List.length_cons, List.length_nil]; show 8 * (4 + 3) ≤ 56 ∧ _; decide) (by decide)
    (fun vs m₁ m₂ hl hb _ h => ?_) (fun vs m₁ m₂ m' r hl hp hb _ h => ?_)
    (fun vs m m₁ m₂ r hl hp hb h => ?_) Generation.search_sat (fun f hf vs m₁ m₂ hl hp hb _ => ?_)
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
  · obtain rfl := Option.some.inj hf
    match vs, hl with
    | [out, outLen, used, bits, gen, rand, randLen, scr, scrLen, state], _ =>
      simp only [Spec.Ffdh.parameterSearchSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Elem.size] at hb
      show (Spec.Rsa.bytesAt m₁ rand randLen.toNat).map (·.toNat) ++ (Spec.Rsa.wordsAt m₁ state 4).map (·.toNat) =
        (Spec.Rsa.bytesAt m₂ rand randLen.toNat).map (·.toNat) ++ (Spec.Rsa.wordsAt m₂ state 4).map (·.toNat)
      rw [Scrub.bytesAt_of hb.2.2.1, Scrub.wordsAt_of hb.2.2.2.2]

theorem search_scrubbed (v : RoundImpl) :
    VerifiedScrubbed target (searchFn v)
      (Spec.Ffdh.sievedParameterSearchContract (X86_64.abi.withFns (searchFns v)) 224) 32 :=
  Proof.Ffdh.sievedParameterSearch_imp (search_asked v) id

theorem search_public (v : RoundImpl) :
    Spec.Ffdh.sievedParameterSearchOut.Of (X86_64.abi.withFns (searchFns v)) (searchFn v)
      (Spec.Ffdh.sievedParameterSearchContract (X86_64.abi.withFns (searchFns v)) 224) :=
  Proof.Ffdh.sievedParameterSearch_public (search_asked v)

theorem search_spSafe (v : RoundImpl) : (searchFn v).all (fun i => !isa.writesSp i) = true :=
  scrubKs_spSafe (forwardS_spSafe ((search_slotted v).all (fun _ => rfl) (Generation.searchCode_sp v)))

end VG.Proof.Ffdh.X86_64.RoundScrub
