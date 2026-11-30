module

public import VerifiedGarbage.Impl.RsaPkcs1Sig.X86_64.Fn
public import VerifiedGarbage.Proof.RsaPkcs1Sig.X86_64.SignPrecomputed
public import VerifiedGarbage.Proof.RsaPkcs1Sig.X86_64.PrecomputedCT
public import VerifiedGarbage.Proof.RsaPkcs1Sig.X86_64.RecPcCT
public import VerifiedGarbage.Proof.Rsa.X86_64.Scrub
public import VerifiedGarbage.Proof.Framework.X86_64.SlotCalls
import VerifiedGarbage.Proof.Framework.ForallLength
import VerifiedGarbage.Proof.Ffdh.X86_64.Scrub
import VerifiedGarbage.Proof.Framework.Registration
import VerifiedGarbage.Proof.Framework.Lit

/-!
# RSASSA-PKCS1-v1_5 on x86-64, without secret residue

Each function as emitted (`Impl.RsaPkcs1Sig.X86_64.Fn`), over any
implementation of the private CRT operation (`CrtImpl`) or of the public
operation (`PublicImpl`), its whole stack wiped by its cleanup at the higher
of its own level and theirs. Its code is its code over a stub, with the
implementations' code where it calls them (`fill_calls`): the kernel
evaluates what the cleanup needs of the stub once, and each implementation
proves what it needs of its own code where it is defined (`CrtImpl.sideP`,
`PublicImpl.side`).

Each is emitted once, calling the operation through a slot
(`Fn.signShared`, `Fn.verifyShared`, `Fn.recoverShared`), and called by each
implementation's function with the operation's address, which its contract
makes public (`verifiedScrubbedSlotted`). As that asks, the contracts read
memory only within their buffers.
-/

-- separate module: the kernel's evaluation of the cleanup's side conditions, which a registration file may not hold

@[expose] public section

namespace VG.Proof.RsaPkcs1Sig.X86_64.Scrub

open VG.X86_64 VG.X86_64.Scrub VG.Impl.Scrub.X86_64 VG.Proof.Rsa.X86_64

/-- The stack the implementations the signing function calls need: 16
bytes for the CRT operation, 8 for the public one. -/
def signStack : String → Nat := fun s => if s = "crt" then 16 else if s = "pub" then 8 else 0

/-- The signing function over stubs of the CRT and public operations. -/
def signStub : Prog isa :=
  Impl.RsaPkcs1Sig.X86_64.Sign.codeP "priv" (Impl.Rsa.X86_64.PrivChecked.codeP "crt" (.block []) "pub" (.block []))

/-- The level of the signing function's cleanup over `v`. -/
def signLevel (v : CrtImpl) : VecLevel := v.level.join v.pubOp.level

theorem sign_fill (v : CrtImpl) {k : Nat} (hc : calleeSide v.codeP k 16 = true)
    (hp : calleeSide v.pubOp.code k 8 = true) :
    Fill k signStack signStub
      (Impl.RsaPkcs1Sig.X86_64.Sign.codeP (Sgn.privNameP v) (Sgn.privCodeP v)) := by
  unfold signStub Sgn.privCodeP Sgn.pdName
  fill_calls

theorem sign_stub : stubCallee signStub VecLevel.sse.level signStack 4456 = true := by lit_decide

theorem sign_slotted (v : CrtImpl) :
    Slotted (slotOffs 17 [Sgn.privNameP v]) 0 (Impl.RsaPkcs1Sig.X86_64.Sign.codeP (Sgn.privNameP v) (Sgn.privCodeP v))
      (Impl.RsaPkcs1Sig.X86_64.Fn.signShared (Sgn.privNameP v) (Sgn.privCodeP v)) := by
  have hs : Slotted (slotOffs 17 [Sgn.privNameP v]) (0 + 1192) (.call (Sgn.privNameP v) (Sgn.privCodeP v))
      (Impl.RsaPkcs1Sig.X86_64.Fn.slotCall (Impl.RsaPkcs1Sig.X86_64.Sign.frameBytes + 8 * 18) (Sgn.privNameP v)
        (Sgn.privCodeP v)) := .slot _ (.head _)
  exact .frame _ _ (.seq (.refl _) (.seq (.refl _) (.seq (.refl _) (.ite _ (.refl _) (.seq (.refl _)
    (.seq hs (.refl _)))))))

/-- What the cleanup needs of it with a direct call. -/
theorem sign_side (v : CrtImpl) :
    calleeSide (Impl.RsaPkcs1Sig.X86_64.Sign.codeP (Sgn.privNameP v) (Sgn.privCodeP v)) (signLevel v).level 4456 =
      true :=
  calleeSide_of_fill (sign_fill v (calleeSide_mono (level_join_left _ _) (Nat.le_refl _) v.sideP)
    (calleeSide_mono (level_join_right _ _) (Nat.le_refl _) v.pubOp.side)) (Nat.zero_le _) sign_stub

/-! ## Signing -/

section
open Spec.Rsa (bytesAt wordsAt)

theorem bytes_in {m₁ m₂ : Mem} {p len : BitVec 64} {k : Nat} (h : ∀ a, Region.Contains ⟨p, len.toNat * 1⟩ a 1 → m₁ a = m₂ a)
    (hk : k = len.toNat) : bytesAt m₂ p k = bytesAt m₁ p k := by
  subst hk
  exact Proof.Ffdh.X86_64.Scrub.bytesAt_of h

theorem words_in {m₁ m₂ : Mem} {p len : BitVec 64} {k : Nat} (h : ∀ a, Region.Contains ⟨p, len.toNat * 8⟩ a 1 → m₁ a = m₂ a)
    (hk : k ≤ len.toNat) : wordsAt m₂ p k = wordsAt m₁ p k :=
  Proof.Ffdh.X86_64.Scrub.wordsAt_of h (by omega)

/-- `signPrecomputedContract`'s precondition, of its arguments' words. -/
def signPre (_out outLen n nLen _e eLen _hash _digest _digestLen p pLen q qLen _dp dpLen _dq dqLen _qinv qinvLen _scratch scratchLen pre preLen : BitVec 64) (m : Mem) : Prop :=
  Spec.Rsa.lenValid nLen.toNat ∧ outLen.toNat = nLen.toNat ∧
      1 ≤ eLen.toNat ∧ eLen.toNat ≤ nLen.toNat ∧
      1 ≤ pLen.toNat ∧ pLen.toNat < nLen.toNat ∧ 1 ≤ qLen.toNat ∧ qLen.toNat < nLen.toNat ∧
      dpLen.toNat = pLen.toNat ∧ qinvLen.toNat = pLen.toNat ∧ dqLen.toNat = qLen.toNat ∧
      Spec.Rsa.scratchWords nLen.toNat ≤ scratchLen.toNat ∧
      preLen.toNat = Spec.Rsa.privatePrecomputedWords nLen.toNat pLen.toNat qLen.toNat ∧
      Spec.Rsa.privatePrecompute (bytesAt m n nLen.toNat) (bytesAt m p pLen.toNat)
        (bytesAt m q qLen.toNat) = some (wordsAt m pre preLen.toNat)

/-- Its postcondition. -/
def signPost (out _outLen n nLen e eLen hash digest digestLen p pLen q qLen dp _dpLen dq _dqLen qinv _qinvLen _scratch _scratchLen _pre _preLen : BitVec 64) (m m' : Mem) (r : BitVec 32) : Prop :=
  Spec.Rsa.writtenOutcome m' out nLen.toNat r
      (Spec.RsaPkcs1Sig.signId (bytesAt m n nLen.toNat) (bytesAt m e eLen.toNat) (bytesAt m p pLen.toNat)
        (bytesAt m q qLen.toNat) (bytesAt m dp pLen.toNat) (bytesAt m dq qLen.toNat)
        (bytesAt m qinv pLen.toNat) (hash.setWidth 32).toNat (bytesAt m digest digestLen.toNat))

/-- What it may leak. -/
def signLeak (_out _outLen n nLen e eLen _hash _digest _digestLen _p _pLen _q _qLen _dp _dpLen _dq _dqLen _qinv _qinvLen _scratch _scratchLen pre _preLen : BitVec 64) (m : Mem) : List Nat :=
  (bytesAt m n nLen.toNat ++ bytesAt m e eLen.toNat).map (·.toNat) ++
      Spec.Rsa.privatePrecomputedLeak m pre nLen.toNat

/-- `signPrecomputedContract`'s signature. -/
abbrev sSig : Sig := Spec.RsaPkcs1Sig.signPrecomputedSig

theorem sign_scrubbed (v : CrtImpl) :
    VerifiedScrubbed target
      (Impl.RsaPkcs1Sig.X86_64.Fn.signPrecomputed (signLevel v) (Sgn.privNameP v) (Sgn.privCodeP v))
      (Spec.RsaPkcs1Sig.signPrecomputedApi.contract (X86_64.abi.withFns [Sgn.privNameP v]) 4616) 32 := by
  refine verifiedScrubbedSlotted (sig := sSig) (stack := 4456) (bytes := 152) (signLevel v)
    (Sgn.signPrecomputed_verified v) (sign_slotted v) (Sgn.codeP_spSafe v) (sign_side v) (by decide)
    (by simp only [List.length_cons, List.length_nil]; decide) (by decide) ?_ ?_ ?_ Sgn.satisfiablePre160 ?_
  · intro vs m₁ m₂ hl hb _
    revert vs
    refine @(forall_length (n := 23) ?_)
    intro out outLen n nLen e eLen hash digest digestLen p pLen q qLen dp dpLen dq dqLen qinv qinvLen scratch scratchLen pre preLen hb _ h
    simp only [Spec.RsaPkcs1Sig.signPrecomputedSig, Spec.RsaPkcs1Sig.signSig, Sig.bufs, List.cons_append,
      List.nil_append, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Elem.size] at hb
    obtain ⟨bo, bn, be, bd, bp, bq, bdp, bdq, bqi, -, br⟩ := hb
    replace h : signPre out outLen n nLen e eLen hash digest digestLen p pLen q qLen dp dpLen dq dqLen qinv qinvLen scratch scratchLen pre preLen m₁ := h
    show signPre out outLen n nLen e eLen hash digest digestLen p pLen q qLen dp dpLen dq dqLen qinv qinvLen scratch scratchLen pre preLen m₂
    unfold signPre at h ⊢
    rw [bytes_in bn rfl, bytes_in bp rfl, bytes_in bq rfl, words_in br (Nat.le_refl _)]
    exact h
  · intro vs m₁ m₂ m' r hl hp hb _ h
    revert vs
    refine @(forall_length (n := 23) ?_)
    intro out outLen n nLen e eLen hash digest digestLen p pLen q qLen dp dpLen dq dqLen qinv qinvLen scratch scratchLen pre preLen hp hb _ h
    simp only [Spec.RsaPkcs1Sig.signPrecomputedSig, Spec.RsaPkcs1Sig.signSig, Sig.bufs, List.cons_append,
      List.nil_append, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Elem.size] at hb
    obtain ⟨bo, bn, be, bd, bp, bq, bdp, bdq, bqi, -, br⟩ := hb
    replace hp : signPre out outLen n nLen e eLen hash digest digestLen p pLen q qLen dp dpLen dq dqLen qinv qinvLen scratch scratchLen pre preLen m₂ := hp
    replace h : signPost out outLen n nLen e eLen hash digest digestLen p pLen q qLen dp dpLen dq dqLen qinv qinvLen scratch scratchLen pre preLen m₁ m' r := h
    show signPost out outLen n nLen e eLen hash digest digestLen p pLen q qLen dp dpLen dq dqLen qinv qinvLen scratch scratchLen pre preLen m₂ m' r
    obtain ⟨-, -, -, -, -, -, -, -, hdp, hqi, hdq, -⟩ := hp
    unfold signPost at h ⊢
    rw [bytes_in bn rfl, bytes_in be rfl, bytes_in bp rfl, bytes_in bq rfl, bytes_in bdp hdp.symm,
      bytes_in bdq hdq.symm, bytes_in bqi hqi.symm, bytes_in bd rfl]
    exact h
  · intro vs m m₁ m₂ r hl hp hb h
    revert vs
    refine @(forall_length (n := 23) ?_)
    intro out outLen n nLen e eLen hash digest digestLen p pLen q qLen dp dpLen dq dqLen qinv qinvLen scratch scratchLen pre preLen hp hb h
    simp only [Spec.RsaPkcs1Sig.signPrecomputedSig, Spec.RsaPkcs1Sig.signSig, Sig.bufs, List.cons_append,
      List.nil_append, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Elem.size] at hb
    obtain ⟨bo, bn, be, bd, bp, bq, bdp, bdq, bqi, -, br⟩ := hb
    replace hp : signPre out outLen n nLen e eLen hash digest digestLen p pLen q qLen dp dpLen dq dqLen qinv qinvLen scratch scratchLen pre preLen m := hp
    replace h : signPost out outLen n nLen e eLen hash digest digestLen p pLen q qLen dp dpLen dq dqLen qinv qinvLen scratch scratchLen pre preLen m m₁ r := h
    show signPost out outLen n nLen e eLen hash digest digestLen p pLen q qLen dp dpLen dq dqLen qinv qinvLen scratch scratchLen pre preLen m m₂ r
    have e := bytes_in bo hp.2.1.symm
    unfold signPost at h ⊢
    revert h
    generalize Spec.RsaPkcs1Sig.signId _ _ _ _ _ _ _ _ _ = o
    cases o <;> simp only [Spec.Rsa.writtenOutcome, e] <;> exact id
  · intro f hf vs m₁ m₂ hl hp hb _
    obtain rfl := Option.some.inj hf
    revert vs
    refine @(forall_length (n := 23) ?_)
    intro out outLen n nLen e eLen hash digest digestLen p pLen q qLen dp dpLen dq dqLen qinv qinvLen scratch scratchLen pre preLen hp hb _
    simp only [Spec.RsaPkcs1Sig.signPrecomputedSig, Spec.RsaPkcs1Sig.signSig, Sig.bufs, List.cons_append,
      List.nil_append, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Elem.size] at hb
    obtain ⟨bo, bn, be, bd, bp, bq, bdp, bdq, bqi, -, br⟩ := hb
    replace hp : signPre out outLen n nLen e eLen hash digest digestLen p pLen q qLen dp dpLen dq dqLen qinv qinvLen scratch scratchLen pre preLen m₂ := hp
    show signLeak out outLen n nLen e eLen hash digest digestLen p pLen q qLen dp dpLen dq dqLen qinv qinvLen scratch scratchLen pre preLen m₁ = signLeak out outLen n nLen e eLen hash digest digestLen p pLen q qLen dp dpLen dq dqLen qinv qinvLen scratch scratchLen pre preLen m₂
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hpl, -⟩ := hp
    unfold signLeak Spec.Rsa.privatePrecomputedLeak
    rw [bytes_in bn rfl, bytes_in be rfl, words_in br (by rw [hpl]; unfold Spec.Rsa.privatePrecomputedWords; omega)]

theorem sign_spSafe (v : CrtImpl) :
    (Impl.RsaPkcs1Sig.X86_64.Fn.signPrecomputed (signLevel v) (Sgn.privNameP v) (Sgn.privCodeP v)).all
      (fun i => !isa.writesSp i) = true :=
  scrubKs_spSafe (forwardS_spSafe ((sign_slotted v).all (fun _ => rfl) (Sgn.codeP_spSafe v)))

end

/-! ## Verification and recovery -/

/-- The stack the public operation needs. -/
def pubStack : String → Nat := fun _ => 8

theorem verify_stub :
    stubCallee (Impl.RsaPkcs1Sig.X86_64.Precomputed.code "pub" (.block [])) VecLevel.sse.level pubStack 2152 =
      true := by lit_decide

section
open Spec.Rsa (bytesAt wordsAt)

/-- `verifyPrecomputedContract`'s postcondition, of its arguments' words. -/
def verPost (n nLen e eLen hash digest digestLen sig sigLen _scratch _scratchLen pre preLen : BitVec 64) (m : Mem) (r : BitVec 32) : Prop :=
  Spec.Rsa.publicPrecompute (bytesAt m n nLen.toNat) = some (wordsAt m pre preLen.toNat) →
    r = if Spec.RsaPkcs1Sig.verifyId (bytesAt m n nLen.toNat) (bytesAt m e eLen.toNat) (hash.setWidth 32).toNat
      (bytesAt m digest digestLen.toNat) (bytesAt m sig sigLen.toNat) then 1 else 0

/-- What it may leak. -/
def verLeak (n nLen e eLen _hash digest digestLen sig sigLen _scratch _scratchLen pre preLen : BitVec 64) (m : Mem) : List Nat :=
  (bytesAt m n nLen.toNat ++ bytesAt m e eLen.toNat ++ bytesAt m digest digestLen.toNat ++
      bytesAt m sig sigLen.toNat).map (·.toNat) ++ (wordsAt m pre preLen.toNat).map (·.toNat)

theorem verify_slotted (v : PublicImpl) :
    Slotted (slotOffs 7 [v.name]) 0 (Impl.RsaPkcs1Sig.X86_64.Precomputed.code v.name v.code)
      (Impl.RsaPkcs1Sig.X86_64.Fn.verifyShared v.name v.code) := by
  have hs : Slotted (slotOffs 7 [v.name]) (0 + 2136) (.call v.name v.code)
      (Impl.RsaPkcs1Sig.X86_64.Fn.slotCall (Impl.RsaPkcs1Sig.X86_64.Verify.frameBytes + 8 * 8) v.name v.code) :=
    .slot _ (.head _)
  exact .seq (.refl _) (.ite _ (.refl _) (.frame _ _ (.seq (.refl _) (.seq hs (.refl _)))))

/-- What the cleanup needs of it with a direct call. -/
theorem verify_side (v : PublicImpl) :
    calleeSide (Impl.RsaPkcs1Sig.X86_64.Precomputed.code v.name v.code) v.level.level 2152 = true :=
  calleeSide_of_fill (by have := v.side; unfold Impl.RsaPkcs1Sig.X86_64.Precomputed.code; fill_calls)
    (Nat.zero_le _) verify_stub

theorem ver_sat : ∃ s, (Spec.RsaPkcs1Sig.verifyPrecomputedContract abi 2232).pre s := by
  sig_implies_sat [Spec.RsaPkcs1Sig.verifyPrecomputedContract, Spec.RsaPkcs1Sig.verifyPrecomputedSig,
    abi, argRegs, stackArgs_seven, List.append_eq]
    [Pc.satState, Ver.verSatState, stackArg, stackArgAddr, Mem.readW, Mem.read] using Pc.satState

/-- `Spec.RsaPkcs1Sig.verifyPrecomputedApi`'s function as emitted over `v`
meets its contract in constant time and returns without secret residue. -/
theorem verify_scrubbed (v : PublicImpl) :
    VerifiedScrubbed target (Impl.RsaPkcs1Sig.X86_64.Fn.verifyPrecomputed v.level v.name v.code)
      (Spec.RsaPkcs1Sig.verifyPrecomputedApi.contract (X86_64.abi.withFns [v.name]) 2232) 32 := by
  refine verifiedScrubbedSlotted (sig := Spec.RsaPkcs1Sig.verifyPrecomputedSig) (stack := 2152) (bytes := 72) v.level
    (PcCT.code_verified v) (verify_slotted v) (PcCT.code_spSafe v) (verify_side v) (by decide)
    (by simp only [List.length_cons, List.length_nil]; decide) (by decide) ?_ ?_ ?_ ver_sat ?_
  · intro vs m₁ m₂ hl _ _
    revert vs
    refine @(forall_length (n := 13) ?_)
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h
    exact h
  · intro vs m₁ m₂ m' r hl _ hb _ h
    revert vs
    refine @(forall_length (n := 13) ?_)
    intro n nLen e eLen hash digest digestLen sig sigLen scratch scratchLen pre preLen _ hb _ h
    simp only [Spec.RsaPkcs1Sig.verifyPrecomputedSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, Elem.size] at hb
    obtain ⟨bn, be, bd, bs, -, br⟩ := hb
    replace h : verPost n nLen e eLen hash digest digestLen sig sigLen scratch scratchLen pre preLen m₁ r := h
    show verPost n nLen e eLen hash digest digestLen sig sigLen scratch scratchLen pre preLen m₂ r
    unfold verPost at h ⊢
    rw [bytes_in bn rfl, bytes_in be rfl, bytes_in bd rfl, bytes_in bs rfl, words_in br (Nat.le_refl _)]
    exact h
  · intro vs m m₁ m₂ r hl _ _ h
    revert vs
    refine @(forall_length (n := 13) ?_)
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h
    exact h
  · intro f hf vs m₁ m₂ hl _ hb _
    obtain rfl := Option.some.inj hf
    revert vs
    refine @(forall_length (n := 13) ?_)
    intro n nLen e eLen hash digest digestLen sig sigLen scratch scratchLen pre preLen _ hb _
    simp only [Spec.RsaPkcs1Sig.verifyPrecomputedSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, Elem.size] at hb
    obtain ⟨bn, be, bd, bs, -, br⟩ := hb
    show verLeak n nLen e eLen hash digest digestLen sig sigLen scratch scratchLen pre preLen m₁ = verLeak n nLen e eLen hash digest digestLen sig sigLen scratch scratchLen pre preLen m₂
    unfold verLeak
    rw [bytes_in bn rfl, bytes_in be rfl, bytes_in bd rfl, bytes_in bs rfl, words_in br (Nat.le_refl _)]

theorem verify_spSafe (v : PublicImpl) :
    (Impl.RsaPkcs1Sig.X86_64.Fn.verifyPrecomputed v.level v.name v.code).all (fun i => !isa.writesSp i) = true :=
  scrubKs_spSafe (forwardS_spSafe ((verify_slotted v).all (fun _ => rfl) (PcCT.code_spSafe v)))

end

theorem recover_stub :
    stubCallee (Impl.RsaPkcs1Sig.X86_64.RecoverPrecomputed.code "pub" (.block [])) VecLevel.sse.level pubStack 2152 =
      true := by lit_decide

section
open Spec.Rsa (bytesAt wordsAt)

/-- `recoverPrecomputedContract`'s postcondition, of its arguments' words. -/
def recPost (out outLen n nLen e eLen hash sig sigLen _scratch _scratchLen pre preLen : BitVec 64) (m m' : Mem) (r : BitVec 32) : Prop :=
  Spec.Rsa.publicPrecompute (bytesAt m n nLen.toNat) = some (wordsAt m pre preLen.toNat) →
    ∀ h, Spec.RsaPkcs1Sig.Hash.ofId (hash.setWidth 32).toNat = some h →
      Spec.Rsa.written m' out outLen.toNat r (Spec.RsaPkcs1Sig.recover (bytesAt m n nLen.toNat)
        (bytesAt m e eLen.toNat) h (bytesAt m sig sigLen.toNat))

/-- What it may leak. -/
def recLeak (_out _outLen n nLen e eLen _hash sig sigLen _scratch _scratchLen pre preLen : BitVec 64) (m : Mem) : List Nat :=
  (bytesAt m n nLen.toNat ++ bytesAt m e eLen.toNat ++ bytesAt m sig sigLen.toNat).map (·.toNat) ++
      (wordsAt m pre preLen.toNat).map (·.toNat)

theorem recover_slotted (v : PublicImpl) :
    Slotted (slotOffs 7 [v.name]) 0 (Impl.RsaPkcs1Sig.X86_64.RecoverPrecomputed.code v.name v.code)
      (Impl.RsaPkcs1Sig.X86_64.Fn.recoverShared v.name v.code) := by
  have hs : Slotted (slotOffs 7 [v.name]) (0 + 2136) (.call v.name v.code)
      (Impl.RsaPkcs1Sig.X86_64.Fn.slotCall (Impl.RsaPkcs1Sig.X86_64.Verify.frameBytes + 8 * 8) v.name v.code) :=
    .slot _ (.head _)
  exact .seq (.refl _) (.ite _ (.refl _) (.frame _ _ (.seq (.refl _) (.seq hs (.refl _)))))

/-- What the cleanup needs of it with a direct call. -/
theorem recover_side (v : PublicImpl) :
    calleeSide (Impl.RsaPkcs1Sig.X86_64.RecoverPrecomputed.code v.name v.code) v.level.level 2152 = true :=
  calleeSide_of_fill (by have := v.side; unfold Impl.RsaPkcs1Sig.X86_64.RecoverPrecomputed.code; fill_calls)
    (Nat.zero_le _) recover_stub

theorem rec_sat : ∃ s, (Spec.RsaPkcs1Sig.recoverPrecomputedContract abi 2232).pre s := by
  sig_implies_sat [Spec.RsaPkcs1Sig.recoverPrecomputedContract, Spec.RsaPkcs1Sig.recoverPrecomputedSig,
    abi, argRegs, stackArgs_seven, List.append_eq]
    [RecPc.satState, Rec.recSatState, stackArg, stackArgAddr, Mem.readW, Mem.read] using RecPc.satState

/-- `Spec.RsaPkcs1Sig.recoverPrecomputedApi`'s function as emitted over `v`
meets its contract in constant time and returns without secret residue. -/
theorem recover_scrubbed (v : PublicImpl) :
    VerifiedScrubbed target (Impl.RsaPkcs1Sig.X86_64.Fn.recoverPrecomputed v.level v.name v.code)
      (Spec.RsaPkcs1Sig.recoverPrecomputedApi.contract (X86_64.abi.withFns [v.name]) 2232) 32 := by
  refine verifiedScrubbedSlotted (sig := Spec.RsaPkcs1Sig.recoverPrecomputedSig) (stack := 2152) (bytes := 72) v.level
    (RecPcCT.code_verified v) (recover_slotted v) (RecPcCT.code_spSafe v) (recover_side v) (by decide)
    (by simp only [List.length_cons, List.length_nil]; decide) (by decide) ?_ ?_ ?_ rec_sat ?_
  · intro vs m₁ m₂ hl _ _
    revert vs
    refine @(forall_length (n := 13) ?_)
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h
    exact h
  · intro vs m₁ m₂ m' r hl _ hb _ h
    revert vs
    refine @(forall_length (n := 13) ?_)
    intro out outLen n nLen e eLen hash sig sigLen scratch scratchLen pre preLen _ hb _ h
    simp only [Spec.RsaPkcs1Sig.recoverPrecomputedSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, Elem.size] at hb
    obtain ⟨-, bn, be, bs, -, br⟩ := hb
    replace h : recPost out outLen n nLen e eLen hash sig sigLen scratch scratchLen pre preLen m₁ m' r := h
    show recPost out outLen n nLen e eLen hash sig sigLen scratch scratchLen pre preLen m₂ m' r
    unfold recPost at h ⊢
    rw [bytes_in bn rfl, bytes_in be rfl, bytes_in bs rfl, words_in br (Nat.le_refl _)]
    exact h
  · intro vs m m₁ m₂ r hl _ hb h
    revert vs
    refine @(forall_length (n := 13) ?_)
    intro out outLen n nLen e eLen hash sig sigLen scratch scratchLen pre preLen _ hb h
    simp only [Spec.RsaPkcs1Sig.recoverPrecomputedSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, Elem.size] at hb
    obtain ⟨bo, -, -, -, -, -⟩ := hb
    replace h : recPost out outLen n nLen e eLen hash sig sigLen scratch scratchLen pre preLen m m₁ r := h
    show recPost out outLen n nLen e eLen hash sig sigLen scratch scratchLen pre preLen m m₂ r
    exact fun hP H hH => Proof.Ffdh.X86_64.Scrub.written_of (bytes_in bo rfl) (h hP H hH)
  · intro f hf vs m₁ m₂ hl _ hb _
    obtain rfl := Option.some.inj hf
    revert vs
    refine @(forall_length (n := 13) ?_)
    intro out outLen n nLen e eLen hash sig sigLen scratch scratchLen pre preLen _ hb _
    simp only [Spec.RsaPkcs1Sig.recoverPrecomputedSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, Elem.size] at hb
    obtain ⟨-, bn, be, bs, -, br⟩ := hb
    show recLeak out outLen n nLen e eLen hash sig sigLen scratch scratchLen pre preLen m₁ = recLeak out outLen n nLen e eLen hash sig sigLen scratch scratchLen pre preLen m₂
    unfold recLeak
    rw [bytes_in bn rfl, bytes_in be rfl, bytes_in bs rfl, words_in br (Nat.le_refl _)]

theorem recover_spSafe (v : PublicImpl) :
    (Impl.RsaPkcs1Sig.X86_64.Fn.recoverPrecomputed v.level v.name v.code).all (fun i => !isa.writesSp i) = true :=
  scrubKs_spSafe (forwardS_spSafe ((recover_slotted v).all (fun _ => rfl) (RecPcCT.code_spSafe v)))

end

end VG.Proof.RsaPkcs1Sig.X86_64.Scrub
