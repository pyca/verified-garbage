module

public import VerifiedGarbage.Proof.Pbkdf2.Md.X86_64.Variant
public import VerifiedGarbage.Impl.Pbkdf2.Md.X86_64.Fn
public import VerifiedGarbage.Proof.Framework.X86_64.ResidueScrub
public import VerifiedGarbage.Proof.Framework.X86_64.Registration
public import VerifiedGarbage.Proof.Framework.Registration
public import VerifiedGarbage.Proof.Framework.X86_64.Framed
public import VerifiedGarbage.Proof.Framework.X86_64.FramedScrub
import VerifiedGarbage.Proof.Framework.X86_64.ScrubSelFramed
import VerifiedGarbage.Proof.Framework.X86_64.StackScratch
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Sha256.Stream
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Hmac.AnyKey
import VerifiedGarbage.Proof.Pbkdf2.Md.X86_64.AnyKeyEntry

-- separate module: generic over the hash functions, of which SHA-256 is the first to use it

/-!
# Streaming functions that return without secret residue (x86-64)

`FinImpl`: HMAC's `finalize` over a variant, followed by its cleanup, with
what the cleanup needs of its code, which the variant evaluates. Its postcondition reads the memory on return only
within `out` (`hmacFinOut`).

`InitImpl`: an implementation of HMAC's `init` for a key of any length, as a
registration file binds it. `MdHash.initSel` is a variant's, with the
cleanup after each of its two branches, every granule of the branch's own
frame wiped (`Impl.Pbkdf2.Md.X86_64.Fn.hmacInit`): no residue analysis is needed, and one cleanup
after both would wipe the larger frame of the branch for long keys for
every key. The frame of the branch for a key of at most a block holds only
the working space its code uses (`initFrame`), so that is all it wipes.
-/

@[expose] public section

namespace VG.Proof.Pbkdf2.Md.X86_64

open VG.X86_64 VG.X86_64.Scrub VG.Impl.Scrub.X86_64

/-- HMAC's `finalize`'s postcondition reads the memory on return only within
`out`, the HMAC's bytes. -/
theorem hmacFinOut (I : Spec.Hmac.Instance) (hD : I.S.digestBytes < 2 ^ 64) (stack : Nat) :
    PostOut (I.finalizeContract abi stack) ((Spec.Hmac.finalizeSig I.S).retBits 64) := by
  unfold Spec.Hmac.Instance.finalizeContract Spec.Hmac.finalizeContract
  exact postOut_of_local (leak := none) ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    obtain ⟨inn, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one (n := 3) hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨otr, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨ct, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨out, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    obtain rfl := List.eq_nil_of_length_eq_zero (Nat.succ.inj hlen)
    simp only [Spec.Hmac.finalizeSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, Elem.size, Nat.mul_one] at hb
    have ho : ∀ i < I.S.digestBytes, m₂ (out + BitVec.ofNat 64 i) = m₁ (out + BitVec.ofNat 64 i) :=
      fun i hi => (hb.2.2 _ (Offset.contains_base _ (by omega_using [hi]) (by omega_using [hD, hi]))).symm
    intro k0 text h1 h2 hri hc hro
    show Spec.Sha256.bytesAt m₂ out I.S.digestBytes = _
    rw [Sha256.Stream.bytesAt_congr ho]
    exact h k0 text h1 h2 hri hc hro

/-- HMAC's `finalize` over the variant `v`: `finalize_scratch` with its
working space in a frame of its own (`MdHash.hmacFinF`), with what its
cleanup (`Impl.Scrub.X86_64.scrubSel`) needs of its code (`sel`), which the
variant evaluates once, where it is defined. -/
structure FinImpl where
  v : MdHash
  hD : v.I.S.digestBytes < 2 ^ 64 := by decide
  sel : SelScrub v.I.finalizeApi.sig (16 + hmacFrame v.H) ((Spec.Hmac.finalizeSig v.I.S).retBits 64)
    (Impl.StackScratch.X86_64.withStackScratch (hmacFrame v.H) .r8 v.H.hmacFin)
  /-- A state that the contract with the frame record's 16 more bytes of
  stack admits. -/
  sat : ∃ s, ((Spec.Hmac.finalizeSig v.I.S).contract abi (post := Spec.Hmac.finalizePost v.I.S abi.ptrBits)
      (writeArgs := true) (stack := 16 + hmacFrame v.H + 16)).pre s := by
    exact VG.X86_64.sat_regs (by decide) (by decide) (by decide +kernel) (by first | trivial | (rw [Curry.apply_const]; trivial))
  /-- The stack with the record fits the address space. -/
  h64 : 16 + hmacFrame v.H + 24 ≤ 2 ^ 64 := by decide

/-- `f`'s function before its cleanup. -/
def FinImpl.plain (f : FinImpl) : Unscrubbed f.v.I.finalizeApi target where
  suffix := f.v.suffix
  code := Impl.StackScratch.X86_64.withStackScratch (hmacFrame f.v.H) .r8 f.v.H.hmacFin
  stack := 16 + hmacFrame f.v.H
  verified := f.v.hmacFinF
  spSafe := X86_64.withStackScratch_spSafe_of f.v.hmacFinSp

/-- `f`'s code as emitted, its code and then its cleanup
(`Impl.Pbkdf2.Md.X86_64.Fn.hmacFinalize`), meets its contract in constant
time and returns without secret residue. -/
theorem FinImpl.scrubbed.body (f : FinImpl) :
    VerifiedScrubbed target (Impl.Pbkdf2.Md.X86_64.Fn.hmacFinalize.body f.sel.level f.sel.runs f.v.H)
      f.plain.contract ((Spec.Hmac.finalizeSig f.v.I.S).retBits 64) :=
  SelScrub.scrubbed f.plain f.sel (hmacFinOut f.v.I f.hD _)

/-- `FinImpl.scrubbed.body` in a frame with a record. -/
theorem FinImpl.scrubbed (f : FinImpl) :
    VerifiedScrubbed target (Impl.Pbkdf2.Md.X86_64.Fn.hmacFinalize f.sel.level f.sel.runs f.v.H)
      (f.v.I.finalizeApi.contract abi (16 + hmacFrame f.v.H + 16)) ((Spec.Hmac.finalizeSig f.v.I.S).retBits 64) :=
  framed_scrubKs (c := f.plain.code) (n := 16 + hmacFrame f.v.H) (FinImpl.scrubbed.body f)
    (hmacFinOut f.v.I f.hD _) f.plain.spSafe f.sel.facts.1 (Nat.le_refl _) f.sel.facts.2
    (hk := Nat.le_of_ble_eq_true rfl) (hsat := by exact f.sat) (h64 := f.h64)

/-- No instruction of `f`'s code as emitted writes `rsp`. -/
theorem FinImpl.spSafeFn (f : FinImpl) :
    (Impl.Pbkdf2.Md.X86_64.Fn.hmacFinalize f.sel.level f.sel.runs f.v.H).all (fun i => !isa.writesSp i) = true :=
  Scrub.framed_spSafe (scrubKs_spSafe f.plain.spSafe)

/-- HMAC's `init`'s postcondition reads the memory on return only within
its two states, for a key of at most a block and of any length. -/
theorem hmacInitOut (I : Spec.Hmac.Instance) (hR : Proof.Hmac.ReprLocal I.S) (hS : I.S.stateBytes < 2 ^ 64)
    (stack : Nat) : PostOut (I.initContract abi stack) ((Spec.Hmac.initSig I.S).retBits 64) := by
  unfold Spec.Hmac.Instance.initContract Spec.Hmac.initContract
  exact postOut_of_local (leak := none) ScrubAbi.plain (Proof.Hmac.initPostOut_local I.S _ hR hS)

theorem hmacInitAnyOut (I : Spec.Hmac.Instance) (hR : Proof.Hmac.ReprLocal I.S) (hS : I.S.stateBytes < 2 ^ 64)
    (stack : Nat) : PostOut (I.initAnyKeyContract abi stack) ((Spec.Hmac.initSig I.S).retBits 64) := by
  unfold Spec.Hmac.Instance.initAnyKeyContract Spec.Hmac.initAnyKeyContract
  exact postOut_of_local (leak := none) ScrubAbi.plain (Proof.Hmac.initPostOut_local I.S _ hR hS)

/-- HMAC's `init` for a key of at most a block (`initCode`'s first branch),
as an `Api` of its own: the branch is verified against a contract of its own
(`MdHash.hmacShortF`), and this is what its proof states it of. It is never
registered. -/
def shortApi (I : Spec.Hmac.Instance) : Api :=
  { I.initAnyKeyApi with contracts := some fun A stack => I.initContract A stack }

/-- `initCode`'s branch for a key of at most a block, before its cleanup. -/
def MdHash.shortPlain (v : MdHash) : Unscrubbed (shortApi v.I) target where
  code := Impl.StackScratch.X86_64.withStackScratch (initFrame v.H) .r8 v.H.hmacInit
  contract := v.I.initContract abi (16 + initFrame v.H)
  stack := 16 + initFrame v.H
  verified := v.hmacShortF
  spSafe := v.hmacShortFSp

/-- `initCode`'s branch for a longer key, before its cleanup. -/
def MdHash.anyPlain (v : MdHash) : Unscrubbed v.I.initAnyKeyApi target where
  code := Impl.StackScratch.X86_64.withStackScratch (anyFrame v.H) .r8 v.H.hmacInitAny
  stack := 24 + anyFrame v.H
  verified := v.hmacAnyF
  spSafe := v.hmacAnyFSp

/-- `vg_hmac_<hash>_init` as emitted over `v` (`Impl.Pbkdf2.Md.X86_64.Fn.hmacInit`),
each of its two branches followed by its cleanup at the level `lv`, with
every granule of the branch's own frame wiped (no residue analysis is
needed, and one cleanup after both would wipe the larger frame of the branch
for long keys for every key), meets its contract in constant time and
returns without secret residue, given what the cleanup of each branch needs
of its code (`h₁`, `h₂`, by `lit_decide`). -/
theorem initFn_scrubbed (v : MdHash) (lv : VecLevel) (hS : v.I.S.stateBytes < 2 ^ 64)
    (hn : 16 + initFrame v.H ≤ 24 + anyFrame v.H)
    (h₁ : scrubSideG v.shortPlain.code (16 + initFrame v.H) ((Spec.Hmac.initSig v.I.S).retBits 64) lv true
      (wipeKs (chunksA (16 + initFrame v.H))) (chunksA (16 + initFrame v.H))
      (gsAll (wipeKs (chunksA (16 + initFrame v.H)))) [] = true)
    (h₂ : scrubSideG v.anyPlain.code (24 + anyFrame v.H) ((Spec.Hmac.initSig v.I.S).retBits 64) lv true
      (wipeKs (chunksA (24 + anyFrame v.H))) (chunksA (24 + anyFrame v.H))
      (gsAll (wipeKs (chunksA (24 + anyFrame v.H)))) [] = true) :
    VerifiedScrubbed target (Impl.Pbkdf2.Md.X86_64.Fn.hmacInit.body lv v.I.S.H.blockSize v.H)
      (v.I.initAnyKeyContract abi (24 + anyFrame v.H))
      ((Spec.Hmac.initSig v.I.S).retBits 64) :=
  have s := verifiedScrubbedAll (lm := Impl.Scrub.X86_64.loopMin) v.shortPlain lv (hmacInitOut v.I v.reprLocal hS _) h₁
  have l := verifiedScrubbedAll (lm := Impl.Scrub.X86_64.loopMin) v.anyPlain lv (hmacInitAnyOut v.I v.reprLocal hS _) h₂
  have hv := initEntry_verified s.verified l.verified (by omega_using []) hn v.hBlock v.hmacInitF.2.2
  ⟨hv, initEntry_noResidue s.noResidue l.noResidue (by omega_using []) hn v.hBlock,
    (fun ty _ h => by cases ty <;> cases h),
    VG.X86_64.fpSafe_of_verified hv ⟨⟨VG.X86_64.keepsFp_of rfl, fun _ h => nomatch h⟩, rfl, ⟨⟨rfl, rfl⟩, l.fpSafe.sets⟩, s.fpSafe.sets⟩⟩

theorem initFn_spSafe (v : MdHash) (lv : VecLevel) :
    (Impl.Pbkdf2.Md.X86_64.Fn.hmacInit.body lv v.I.S.H.blockSize v.H).all (fun i => !isa.writesSp i) = true := by
  have h₁ : (scrubAll lv 0 (16 + (8 + 8 * (v.H.stream.W + 6)))
      (Impl.StackScratch.X86_64.withStackScratch (8 + 8 * (v.H.stream.W + 6)) .r8 v.H.hmacInit)).all
      (fun i => !isa.writesSp i) = true := scrubKs_spSafe v.hmacShortFSp
  have h₂ : (scrubAll lv 0 (24 + (8 + 8 * (v.H.W + v.H.S)))
      (Impl.StackScratch.X86_64.withStackScratch (8 + 8 * (v.H.W + v.H.S)) .r8
        v.H.hmacInitAny)).all (fun i => !isa.writesSp i) = true := scrubKs_spSafe v.hmacAnyFSp
  unfold Impl.Pbkdf2.Md.X86_64.Fn.hmacInit.body
  generalize scrubAll lv 0 (16 + (8 + 8 * (v.H.stream.W + 6))) _ = a at h₁ ⊢
  generalize scrubAll lv 0 (24 + (8 + 8 * (v.H.W + v.H.S))) _ = b at h₂ ⊢
  simp only [Impl.Pbkdf2.Md.X86_64.initEntry, Code.iteCold, Code.all, h₁, h₂, Bool.and_true]
  rfl

/-- The stack of code that meets `scrubSideG`, and that it calls nothing
indirectly, followed by its cleanup. -/
theorem side_depth {c : Prog isa} {n rb rb' : Nat} {lv : VecLevel}
    (h : scrubSideG c n rb lv true (wipeKs (chunksA n)) (chunksA n) (gsAll (wipeKs (chunksA n))) [] = true) :
    (scrubAll lv rb' n c).x86_64Depth ≤ n ∧ UpperLock.inames (scrubAll lv rb' n c) = [] := by
  simp only [scrubSideG, Bool.and_eq_true, Nat.ble_eq, depthK_eq] at h
  obtain ⟨h₁, h₂⟩ := scrubKs_depth (lm := loopMin) (v := lv) (rb := rb') (ks := wipeKs (chunksA n)) h.1.1.1.1.1.1.1.1
  refine ⟨h₁, h₂.trans (List.eq_nil_iff_forall_not_mem.mpr fun f hf => ?_)⟩
  have := List.all_eq_true.mp (of_sidesB (ts := []) h.2).2.2 f hf
  simp [tableFns] at this

theorem initFn_depth {v : MdHash} {lv : VecLevel} {rb : Nat} (hn : 16 + initFrame v.H ≤ 24 + anyFrame v.H)
    (h₁ : scrubSideG v.shortPlain.code (16 + initFrame v.H) rb lv true
      (wipeKs (chunksA (16 + initFrame v.H))) (chunksA (16 + initFrame v.H))
      (gsAll (wipeKs (chunksA (16 + initFrame v.H)))) [] = true)
    (h₂ : scrubSideG v.anyPlain.code (24 + anyFrame v.H) rb lv true
      (wipeKs (chunksA (24 + anyFrame v.H))) (chunksA (24 + anyFrame v.H))
      (gsAll (wipeKs (chunksA (24 + anyFrame v.H)))) [] = true) :
    (Impl.Pbkdf2.Md.X86_64.Fn.hmacInit.body lv v.I.S.H.blockSize v.H).x86_64Depth ≤ 24 + anyFrame v.H ∧
      UpperLock.inames (Impl.Pbkdf2.Md.X86_64.Fn.hmacInit.body lv v.I.S.H.blockSize v.H) = [] := by
  obtain ⟨d₁, i₁⟩ := side_depth (rb' := 0) h₁
  obtain ⟨d₂, i₂⟩ := side_depth (rb' := 0) h₂
  show (Impl.Pbkdf2.Md.X86_64.initEntry _ (scrubAll lv 0 (16 + initFrame v.H) v.shortPlain.code)
    (scrubAll lv 0 (24 + anyFrame v.H) v.anyPlain.code)).x86_64Depth ≤ _ ∧
    UpperLock.inames (Impl.Pbkdf2.Md.X86_64.initEntry _ (scrubAll lv 0 (16 + initFrame v.H) v.shortPlain.code)
      (scrubAll lv 0 (24 + anyFrame v.H) v.anyPlain.code)) = _
  generalize scrubAll lv 0 (16 + initFrame v.H) v.shortPlain.code = a at d₁ i₁ ⊢
  generalize scrubAll lv 0 (24 + anyFrame v.H) v.anyPlain.code = b at d₂ i₂ ⊢
  simp only [Impl.Pbkdf2.Md.X86_64.initEntry, Code.iteCold, Code.x86_64Depth, UpperLock.inames, i₁, i₂,
    List.append_nil, Nat.max_le]
  exact ⟨⟨Nat.zero_le _, ⟨⟨Nat.zero_le _, Nat.zero_le _⟩, d₂⟩, Nat.le_trans d₁ hn⟩, trivial⟩

/-- An implementation of HMAC's `init` for a key of any length, of instance
`I` (`vg_hmac_<hash>_init`): its code as emitted, cleanup included, and the
theorem about that code, which its registration binds. -/
structure InitImpl (I : Spec.Hmac.Instance) where
  /-- What follows the function's name. -/
  suffix : String
  /-- CPU features it is chosen only with, beyond those its code needs
  (`Registration.extra`): for an `init` that is faster only on some of the
  CPUs that can run it, which a feature its code does not use tells apart. -/
  extra : List String := []
  /-- The level of the vector registers its cleanup clears, and the code of
  the hash function it is made with. -/
  level : VecLevel
  H : Impl.Pbkdf2.Md.X86_64.Hash
  /-- The bytes of stack it uses. -/
  stack : Nat
  scrubbed : VerifiedScrubbed target (Impl.Pbkdf2.Md.X86_64.Fn.hmacInit level I.S.H.blockSize H)
    (I.initAnyKeyContract abi stack) ((Spec.Hmac.initSig I.S).retBits 64)
  spSafe : (Impl.Pbkdf2.Md.X86_64.Fn.hmacInit level I.S.H.blockSize H).all (fun i => !isa.writesSp i) = true

/-- HMAC's `init` over the variant `v`, `Fn.hmacInit` at the level `lv`, chosen
only with the features `extra` too, from what the cleanup of each branch
needs of its code, which the variant evaluates (`h₁`, `h₂`). -/
def MdHash.initSel (v : MdHash) (lv : VecLevel) (extra : List String) (hS : v.I.S.stateBytes < 2 ^ 64)
    (hn : 16 + initFrame v.H ≤ 24 + anyFrame v.H)
    (h₁ : scrubSideG v.shortPlain.code (16 + initFrame v.H) ((Spec.Hmac.initSig v.I.S).retBits 64) lv true
      (wipeKs (chunksA (16 + initFrame v.H))) (chunksA (16 + initFrame v.H))
      (gsAll (wipeKs (chunksA (16 + initFrame v.H)))) [] = true)
    (h₂ : scrubSideG v.anyPlain.code (24 + anyFrame v.H) ((Spec.Hmac.initSig v.I.S).retBits 64) lv true
      (wipeKs (chunksA (24 + anyFrame v.H))) (chunksA (24 + anyFrame v.H))
      (gsAll (wipeKs (chunksA (24 + anyFrame v.H)))) [] = true)
    (hsat : ∃ s, ((Spec.Hmac.initSig v.I.S).contract abi (post := Spec.Hmac.initPost v.I.S abi.ptrBits)
      (writeArgs := true) (stack := 24 + anyFrame v.H + 16)).pre s := by
      exact VG.X86_64.sat_regs (by decide) (by decide) (by decide +kernel) (by first | trivial | (rw [Curry.apply_const]; trivial)))
    (h64 : 24 + anyFrame v.H + 24 ≤ 2 ^ 64 := by decide) : InitImpl v.I where
  suffix := v.suffix
  extra := extra
  level := lv
  H := v.H
  stack := 24 + anyFrame v.H + 16
  scrubbed := by
    unfold Spec.Hmac.Instance.initAnyKeyContract Spec.Hmac.initAnyKeyContract
    have h := initFn_scrubbed v lv hS hn h₁ h₂
    have hp := hmacInitAnyOut v.I v.reprLocal hS (24 + anyFrame v.H)
    unfold Spec.Hmac.Instance.initAnyKeyContract Spec.Hmac.initAnyKeyContract at h hp
    obtain ⟨hd, hi⟩ := initFn_depth hn h₁ h₂
    exact framed_scrubbed FrameAbi.plain h hi (Nat.le_of_ble_eq_true rfl)
      (SpSafe.of_all (initFn_spSafe v lv)) hd hp hsat h64
  spSafe := Scrub.framed_spSafe (initFn_spSafe v lv)

/-- What `MdHash.initSel` needs of the code of both branches: their cleanups'
side conditions. One Boolean, so that the kernel evaluates the code once for all of it, and once for
the hash functions of a family whose `initSides` are in one declaration. -/
noncomputable def MdHash.initSides (v : MdHash) (lv : VecLevel) : Bool :=
  scrubSideG v.shortPlain.code (16 + initFrame v.H) ((Spec.Hmac.initSig v.I.S).retBits 64) lv true
      (wipeKs (chunksA (16 + initFrame v.H))) (chunksA (16 + initFrame v.H))
      (gsAll (wipeKs (chunksA (16 + initFrame v.H)))) [] &&
    scrubSideG v.anyPlain.code (24 + anyFrame v.H) ((Spec.Hmac.initSig v.I.S).retBits 64) lv true
      (wipeKs (chunksA (24 + anyFrame v.H))) (chunksA (24 + anyFrame v.H))
      (gsAll (wipeKs (chunksA (24 + anyFrame v.H)))) []

/-- `MdHash.initSel` from `initSides`. -/
def MdHash.initSelB (v : MdHash) (lv : VecLevel) (extra : List String) (hS : v.I.S.stateBytes < 2 ^ 64)
    (hn : 16 + initFrame v.H ≤ 24 + anyFrame v.H) (h : v.initSides lv = true)
    (hsat : ∃ s, ((Spec.Hmac.initSig v.I.S).contract abi (post := Spec.Hmac.initPost v.I.S abi.ptrBits)
      (writeArgs := true) (stack := 24 + anyFrame v.H + 16)).pre s := by
      exact VG.X86_64.sat_regs (by decide) (by decide) (by decide +kernel) (by first | trivial | (rw [Curry.apply_const]; trivial)))
    (h64 : 24 + anyFrame v.H + 24 ≤ 2 ^ 64 := by decide) : InitImpl v.I :=
  have hs := (Bool.and_eq_true _ _).mp h
  v.initSel lv extra hS hn hs.1 hs.2 hsat h64

end VG.Proof.Pbkdf2.Md.X86_64
