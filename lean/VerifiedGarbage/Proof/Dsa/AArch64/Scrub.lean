module

public import VerifiedGarbage.Spec.Dsa.PrevalidatedSign
public import VerifiedGarbage.Spec.Dsa.Prevalidated
public import VerifiedGarbage.Proof.Dsa.ParameterPublic
public import VerifiedGarbage.Spec.Dsa.Generate
public import VerifiedGarbage.Spec.Dsa.Derive
public import VerifiedGarbage.Proof.Framework.AArch64.ScrubProved
public import VerifiedGarbage.Proof.Dsa.AArch64.RandomSignVerified
public import VerifiedGarbage.Proof.Dsa.AArch64.RandomSignCode
public import VerifiedGarbage.Proof.Dsa.AArch64.GenerateKeyCorrect
public import VerifiedGarbage.Proof.Dsa.AArch64.GenerateKeyVerified
public import VerifiedGarbage.Proof.Dsa.AArch64.Generation.RefillVerified
public import VerifiedGarbage.Impl.Dsa.AArch64.Fn
import VerifiedGarbage.Proof.Framework.AArch64.SideFillN
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.Sha3.AArch64.EntryS
import VerifiedGarbage.Proof.Ffdh.AArch64.Scrub

/-!
# DSA on AArch64, without secret residue

The postconditions of `vg_dsa_validate_public_key` and
`vg_dsa_validate_private_key` do not read the memory on return, and that of
`vg_dsa_parameter_search` reads it only within its outputs
(`Ffdh.AArch64.Scrub.bytesAt_of`, `wordsAt_of`; `Scrub.ScrubAllOk`, as
x86-64's `Proof/Dsa/X86_64/Scrub.lean` proves them): each implementation
returns with every register it may leave secret cleared, and its whole stack
zeroed, if it has one (`Impl.Dsa.AArch64.Fn`, with the registers `Fn.clear`;
the parameter search, whose registers differ with its hash functions, with
those its code may write, `Impl.Scrub.AArch64.scrubOf`).
-/

@[expose] public section

namespace VG.Proof.Dsa.AArch64.Scrub

open VG.AArch64 VG.AArch64.Scrub VG.Proof.Ffdh.AArch64.Scrub

theorem validatePublicKeyOk (stack : Nat) :
    ScrubAllOk (Spec.Dsa.validatePublicKeyContract abi stack) stack
      (Spec.Dsa.validatePublicKeySig.retBits abi.ptrBits) :=
  scrubAllOk_any (sig := Spec.Dsa.validatePublicKeySig) (Nat.le_of_ble_eq_true rfl) fun
    | [_, _, _, _, _, _], _, _, _, _, _, _, h => h

theorem validatePrivateKeyOk (stack : Nat) :
    ScrubAllOk (Spec.Dsa.validatePrivateKeyContract abi stack) stack
      (Spec.Dsa.validatePrivateKeySig.retBits abi.ptrBits) :=
  scrubAllOk_any (sig := Spec.Dsa.validatePrivateKeySig) (Nat.le_of_ble_eq_true rfl) fun
    | [_, _, _, _, _, _], _, _, _, _, _, _, h => h

theorem parameterSearchOk (stack : Nat) :
    ScrubAllOk (Proof.Dsa.parameterSearchAskedContract abi stack) stack
      (Spec.Dsa.parameterSearchSig.retBits abi.ptrBits) :=
  scrubAllOk_any (sig := Spec.Dsa.parameterSearchSig) (Nat.le_of_ble_eq_true rfl) fun
    | [out, outLen, _, _, _, _, _, _], m, m₁, m₂, r, _, hb, h => by
      simp only [Spec.Dsa.parameterSearchSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Elem.size] at hb
      change @Curry.apply (Mem → Mem → BitVec (Spec.Dsa.parameterSearchSig.retBits abi.ptrBits) → Prop) [_, _, _, _, _, _, _, _] _ _ _ m₁ r at h
      change @Curry.apply (Mem → Mem → BitVec (Spec.Dsa.parameterSearchSig.retBits abi.ptrBits) → Prop) [_, _, _, _, _, _, _, _] _ _ _ m₂ r
      dsimp only [Curry.apply, ArgWord.ofRaw] at h ⊢
      have e : ∀ X, X = outLen.toNat → Spec.Rsa.bytesAt m₂ out X = Spec.Rsa.bytesAt m₁ out X :=
        fun X hX => hX ▸ bytesAt_of hb.1
      rw [e _ ?hX, wordsAt_of hb.2.1, wordsAt_of hb.2.2.2.2]
      · exact h
      · exact toNat_sw outLen


/-! ## With arguments on the stack -/

theorem verifyPrevalidatedOk (stack : Nat) :
    ScrubAllOk (Spec.Dsa.verifyPrevalidatedContract abi stack) stack (Spec.Dsa.verifySig.retBits abi.ptrBits) :=
  scrubAllOk_args_any (sig := Spec.Dsa.verifySig) fun
    | [_, _, _, _, _, _, _, _, _, _], _, _, _, _, _, _, h => h

theorem deriveKeyOk (stack : Nat) :
    ScrubAllOk (Spec.Dsa.deriveKeyContract abi stack) stack (Spec.Dsa.deriveKeySig.retBits abi.ptrBits) :=
  scrubAllOk_args_any (sig := Spec.Dsa.deriveKeySig) fun
    | [out, outLen, _, _, _, _, _, _, _], m, m₁, m₂, r, _, hb, h => by
      simp only [Spec.Dsa.deriveKeySig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Elem.size] at hb
      change @Curry.apply (Mem → Mem → BitVec (Spec.Dsa.deriveKeySig.retBits abi.ptrBits) → Prop) [_, _, _, _, _, _, _, _, _] _ _ _ m₁ r at h
      change @Curry.apply (Mem → Mem → BitVec (Spec.Dsa.deriveKeySig.retBits abi.ptrBits) → Prop) [_, _, _, _, _, _, _, _, _] _ _ _ m₂ r
      dsimp only [Curry.apply, ArgWord.ofRaw] at h ⊢
      have e : ∀ X, X = outLen.toNat → Spec.Rsa.bytesAt m₂ out X = Spec.Rsa.bytesAt m₁ out X :=
        fun X hX => hX ▸ bytesAt_of hb.1
      rw [e _ ?hX]
      · exact h
      · exact toNat_sw outLen

theorem generateKeyOk (stack : Nat) :
    ScrubAllOk (Spec.Dsa.generateKeyContract abi stack) stack (Spec.Dsa.generateKeySig.retBits abi.ptrBits) :=
  scrubAllOk_args_any (sig := Spec.Dsa.generateKeySig) fun
    | [out, outLen, _, _, _, _, _, _, _, _, _], m, m₁, m₂, r, _, hb, h => by
      simp only [Spec.Dsa.generateKeySig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Elem.size] at hb
      change @Curry.apply (Mem → Mem → BitVec (Spec.Dsa.generateKeySig.retBits abi.ptrBits) → Prop) [_, _, _, _, _, _, _, _, _, _, _] _ _ _ m₁ r at h
      change @Curry.apply (Mem → Mem → BitVec (Spec.Dsa.generateKeySig.retBits abi.ptrBits) → Prop) [_, _, _, _, _, _, _, _, _, _, _] _ _ _ m₂ r
      dsimp only [Curry.apply, ArgWord.ofRaw] at h ⊢
      have e : ∀ X, X = outLen.toNat → Spec.Rsa.bytesAt m₂ out X = Spec.Rsa.bytesAt m₁ out X :=
        fun X hX => hX ▸ bytesAt_of hb.1
      rw [e _ ?hX, wordsAt_of hb.2.1]
      · exact h
      · exact toNat_sw outLen

theorem randomSignPrevalidatedOk (stack : Nat) :
    ScrubAllOk (Spec.Dsa.randomSignPrevalidatedContract abi stack) stack (Spec.Dsa.randomSignSig.retBits abi.ptrBits) :=
  scrubAllOk_args_any (sig := Spec.Dsa.randomSignSig) fun
    | [out, outLen, _, _, _, _, _, _, _, _, _, _, _], m, m₁, m₂, r, _, hb, h => by
      simp only [Spec.Dsa.randomSignSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Elem.size] at hb
      change @Curry.apply (Mem → Mem → BitVec (Spec.Dsa.randomSignSig.retBits abi.ptrBits) → Prop) [_, _, _, _, _, _, _, _, _, _, _, _, _] _ _ _ m₁ r at h
      change @Curry.apply (Mem → Mem → BitVec (Spec.Dsa.randomSignSig.retBits abi.ptrBits) → Prop) [_, _, _, _, _, _, _, _, _, _, _, _, _] _ _ _ m₂ r
      dsimp only [Curry.apply, ArgWord.ofRaw] at h ⊢
      have e : ∀ X, X = outLen.toNat → Spec.Rsa.bytesAt m₂ out X = Spec.Rsa.bytesAt m₁ out X :=
        fun X hX => hX ▸ bytesAt_of hb.1
      rw [e _ ?hX, wordsAt_of hb.2.1]
      · exact h
      · exact toNat_sw outLen


/-! ## The functions, as emitted

Each function with its cleanup (`Impl.Dsa.AArch64.Fn`), over an arithmetic
backend `v`: it meets its contract in constant time and returns without
secret residue (`VerifiedScrubbed`), which is what its registration binds.
What the cleanup needs of the code (`Scrub.scrubSide`) is the backend's
(`Backend.validateScrub` and the others), proved where it is defined. -/

open VG.Proof.Dsa.AArch64 (Backend prevalidatedSignerName keygenCheckName keygenDeriveName)

/-- `vg_dsa_random_sign_prevalidated`. -/
theorem randomSignPrevalidated (v : Backend) :
    VerifiedScrubbed target (Impl.Dsa.AArch64.Fn.randomSignPrevalidated (prevalidatedSignerName v) v.mul v.stack)
      (Spec.Dsa.randomSignPrevalidatedContract abi (v.stack + 256)) 32 :=
  verifiedScrubbedAll (api := Spec.Dsa.randomSignPrevalidatedApi)
    { code := Impl.Dsa.AArch64.RandomSign.code (prevalidatedSignerName v) (Impl.Dsa.AArch64.PrevalidatedSign.sign v.mul)
      verified := Proof.Dsa.AArch64.random_sign_prevalidated_verified v } _
    (randomSignPrevalidatedOk _) v.randomSignScrub

/-- `vg_dsa_validate_private_key`. -/
theorem validatePrivateKey (v : Backend) :
    VerifiedScrubbed target (Impl.Dsa.AArch64.Fn.validatePrivateKey v.mul v.stack)
      (Spec.Dsa.validatePrivateKeyContract abi v.stack) 32 :=
  verifiedScrubbedAll (api := Spec.Dsa.validatePrivateKeyApi)
    { code := Impl.Dsa.AArch64.PrevalidatedSign.validate v.mul, verified := v.validatePrivateVerified } _
    (validatePrivateKeyOk _) v.validatePrivateScrub

/-- `vg_dsa_validate_public_key`. -/
theorem validatePublicKey (v : Backend) :
    VerifiedScrubbed target (Impl.Dsa.AArch64.Fn.validatePublicKey v.mul v.stack)
      (Spec.Dsa.validatePublicKeyContract abi v.stack) 32 :=
  verifiedScrubbedAll (api := Spec.Dsa.validatePublicKeyApi)
    { code := Impl.Dsa.AArch64.Prevalidated.validate v.mul, verified := v.validateVerified } _
    (validatePublicKeyOk _) v.validateScrub

/-- `vg_dsa_verify_prevalidated`. -/
theorem verifyPrevalidated (v : Backend) :
    VerifiedScrubbed target (Impl.Dsa.AArch64.Fn.verifyPrevalidated v.mul v.stack)
      (Spec.Dsa.verifyPrevalidatedContract abi v.stack) 32 :=
  verifiedScrubbedAll (api := Spec.Dsa.verifyPrevalidatedApi)
    { code := Impl.Dsa.AArch64.Prevalidated.verify v.mul, verified := v.prevalidatedVerified } _
    (verifyPrevalidatedOk _) v.prevalidatedScrub

/-- `vg_dsa_generate_key`. -/
theorem generateKey (v : Backend) :
    VerifiedScrubbed target
      (Impl.Dsa.AArch64.Fn.generateKey (keygenCheckName v) (keygenDeriveName v) v.mul v.stack)
      (Spec.Dsa.generateKeyContract abi (v.stack + 256)) 32 :=
  verifiedScrubbedAll (api := Spec.Dsa.generateKeyApi)
    { code := Impl.Dsa.AArch64.GenerateKey.code (keygenCheckName v) (keygenDeriveName v)
        (Impl.Dsa.AArch64.Generate.checkParameters v.mul) (Impl.Dsa.AArch64.Generate.deriveChecked v.mul)
      verified := Proof.Dsa.AArch64.keygen_verified v } _
    (generateKeyOk _) v.generateKeyScrub

/-- `vg_dsa_derive_key`. -/
theorem deriveKey (v : Backend) :
    VerifiedScrubbed target (Impl.Dsa.AArch64.Fn.deriveKey v.mul v.stack)
      (Spec.Dsa.deriveKeyContract abi v.stack) 32 :=
  verifiedScrubbedAll (api := Spec.Dsa.deriveKeyApi)
    { code := Impl.Dsa.AArch64.Generate.deriveKey v.mul, verified := v.deriveVerified } _
    (deriveKeyOk _) v.deriveScrub

/-! ## `vg_dsa_parameter_search`, as emitted

What the cleanup needs of the search's code, a property of every instruction
and the depth of the stack, is evaluated once, with holes where the hash
functions, the generator stages and the tests are (`Code.fillN`); theirs are
the facts their records carry (`MdHash.side`, `RoundImpl.side`). -/

open VG.Proof.MillerRabin.AArch64 (RoundImpl)

/-- Hole `k` (`Code.holeIx`). -/
def hole : Nat → Prog isa
  | 0 => .block []
  | k + 1 => .seq (.block []) (hole k)

/-- `G` with its streaming functions as the holes `k`, `k + 1` and `k + 2`. -/
def holeHash (G : Impl.Pbkdf2.Md.AArch64.Hash) (k : Nat) : Impl.Pbkdf2.Md.AArch64.Hash :=
  { G with initN := "", initC := hole k, updN := "", updC := hole (k + 1), finN := "", finC := hole (k + 2) }

/-- The generator stages as the holes 6 to 8. -/
def holeGen (pLen : Nat) : Prog isa :=
  .call "" (hole (if pLen = 128 then 6 else if pLen = 256 then 7 else 8))

/-- The tests as the holes 9 to 13. -/
def holePrime (bits : Nat) : Prog isa :=
  .call "" (hole (if bits = 160 then 9 else if bits = 256 then 10 else if bits = 1024 then 11 else
    if bits = 2048 then 12 else 13))

/-- What fills the holes of the search. -/
def fills (G1 G256 : Impl.Pbkdf2.Md.AArch64.Hash) (gen prime : Nat → Prog isa) : List (Prog isa) :=
  [.call G1.initN G1.initC, .call G1.updN G1.updC, .call G1.finN G1.finC,
   .call G256.initN G256.initC, .call G256.updN G256.updC, .call G256.finN G256.finC,
   gen 128, gen 256, gen 384, prime 160, prime 256, prime 1024, prime 2048, prime 3072]

private theorem le17 {d : Nat} (h : 16 * d ≤ 272) : d ≤ 17 := by omega

/-! ## The search, its hash functions called by their addresses -/

section Via
open VG.Proof.Sha3.AArch64 (Via)
open VG.Impl.Dsa.AArch64.Generation
open VG.Impl.Pbkdf2.Md.AArch64 (Hash)

variable {G1 G256 : Hash} {gen prime : Nat → Prog isa}

private abbrev addrsV (G1 G256 : Hash) : List String := Impl.Dsa.AArch64.Fn.searchAddrs G1 G256

private theorem via_call {L : List String} {d : Nat} (k : Nat) {o : Nat} {n : String} {b : Prog isa} (h : L[k]? = some n)
    (ho : o = d + 8 * k) : Via L d (.call n b) (Impl.Sha3.AArch64.callAs true o n b) := by
  subst ho; exact .byAddr h

private theorem via_label1 : Via (addrsV G1 G256) 480 (hashAt G1 false addr1) (hashAt G1 true addr1) :=
  .seq .refl (.seq (via_call 0 rfl rfl) (.seq .refl (.seq (via_call 1 rfl rfl) (.seq .refl (via_call 2 rfl rfl)))))

private theorem via_label256 : Via (addrsV G1 G256) 480 (hashAt G256 false addr256) (hashAt G256 true addr256) :=
  .seq .refl (.seq (via_call 3 rfl rfl) (.seq .refl (.seq (via_call 4 rfl rfl) (.seq .refl (via_call 5 rfl rfl)))))

private theorem via_prefix {G : Hash} {a : Nat} (h : Via (addrsV G1 G256) 480 (hashAt G false 0) (hashAt G true a))
    (len count : Nat) : ∀ k, Via (addrsV G1 G256) 480 (pHashPrefix G len count k) (pHashPrefix G len count k true a)
  | 0 => .refl
  | k + 1 => .seq (via_prefix h len count k) (.seq (.seq .refl (.seq .refl h)) .refl)

private theorem via_hashes {G : Hash} {a : Nat} (h : Via (addrsV G1 G256) 480 (hashAt G false 0) (hashAt G true a))
    (pLen qLen : Nat) : Via (addrsV G1 G256) 480 (pConstruct G pLen qLen) (pConstruct G pLen qLen true a) :=
  .seq (.seq (via_prefix h _ _ _) .refl) .refl

private theorem via_attempt (pLen qLen : Nat) :
    Via (addrsV G1 G256) 480 (pAttempt G1 G256 prime pLen qLen) (pAttempt G1 G256 prime pLen qLen true) := by
  refine .seq .refl (.seq (.seq ?_ .refl) .refl)
  by_cases h : qLen = 20
  · simp only [h, ↓reduceIte]
    exact via_hashes via_label1 _ _
  · simp only [h, ↓reduceIte]
    exact via_hashes via_label256 _ _

private theorem via_search (pLen qLen : Nat) :
    Via (addrsV G1 G256) 480 (Refill.search G1 G256 gen prime pLen qLen) (Refill.search G1 G256 gen prime pLen qLen true) :=
  .seq .refl (.seq (.loop (.seq .refl (.seq (.ite .refl (.seq .refl (.ite .refl (.seq .refl (.seq
    (.seq (.seq .refl (.seq (.seq (.seq .refl (.ite via_label1 via_label256)) .refl) .refl))
      (.seq .refl (.ite (.seq (.seq .refl (.seq .refl (.loop (.seq (via_attempt pLen qLen) .refl)))) .refl) .refl)))
    .refl))))) .refl))) .refl)

private theorem via_code : Via (addrsV G1 G256) 0 (Impl.Dsa.AArch64.Generation.code G1 G256 gen prime)
    (Impl.Dsa.AArch64.Generation.code G1 G256 gen prime true) :=
  .frame (.seq .refl (.seq .refl (.seq (.seq .refl (.ite (via_search _ _) (.seq .refl (.ite (via_search _ _) (via_search _ _)))))
    .refl)))

end Via

/-! ## The contract reads the memory only within the buffers -/

private theorem state_of {m₁ m₂ : Mem} {p : Addr} (h : Spec.Rsa.wordsAt m₂ p 4 = Spec.Rsa.wordsAt m₁ p 4) :
    m₂.readW p 64 = m₁.readW p 64 ∧ m₂.readW (p + 8) 64 = m₁.readW (p + 8) 64 ∧
      m₂.readW (p + 16) 64 = m₁.readW (p + 16) 64 := by
  simp only [Spec.Rsa.wordsAt, List.range, List.range.loop, List.map_cons, List.map_nil, List.cons.injEq,
    Nat.mul_zero, BitVec.add_zero] at h
  exact ⟨by simpa using h.1, h.2.1, h.2.2.1⟩

/-- The contract's parts. -/
private def sPre : Curry (Spec.Dsa.parameterSearchSig.words abi.ptrBits) (Mem → Prop) :=
  fun _out outLen _used _rand randLen _scratch scratchLen state m =>
    let pLen := (m.readW (state + 8) 64).toNat
    Spec.Dsa.generationPLenValid pLen ∧ outLen.toNat = 2 * pLen + Spec.Dsa.generationQLen pLen ∧
      Spec.Dsa.generationScratchWords pLen ≤ scratchLen.toNat ∧ (m.readW state 64).toNat ≤ Spec.Dsa.parameterSeeds ∧
      m.readW (state + 16) 64 = BitVec.ofNat 64 (Spec.Dsa.parameterEntropy pLen) ∧
      randLen.toNat ≤ Spec.Dsa.parameterEntropy pLen

private def sPost : Spec.Dsa.parameterSearchSig.Post abi.ptrBits :=
  fun out outLen used rand randLen _scratch _scratchLen state m m' r =>
    let pLen := (m.readW (state + 8) 64).toNat
    let result := Spec.Dsa.parameterSearch pLen (m.readW state 64).toNat (Spec.Rsa.bytesAt m rand randLen.toNat)
    r.toNat = result.status ∧
    Spec.Rsa.bytesAt m' out outLen.toNat =
      (match result.outcome with
        | .accepted a => Spec.Dsa.encodeParams pLen (Spec.Dsa.generationQLen pLen) a
        | _ => List.replicate outLen.toNat 0) ∧
    Spec.Rsa.wordsAt m' used 1 = [BitVec.ofNat 64 result.used] ∧
    ∃ requested, Spec.Rsa.wordsAt m' state 4 = [BitVec.ofNat 64 result.remaining, BitVec.ofNat 64 pLen,
      BitVec.ofNat 64 (Spec.Dsa.parameterEntropy pLen), BitVec.ofNat 64 requested] ∧
      VG.Proof.Dsa.Generation.Asked pLen result requested

private def sLeak : Curry (Spec.Dsa.parameterSearchSig.words abi.ptrBits) (Mem → List Nat) :=
  fun _out _outLen _used rand randLen _scratch _scratchLen state m =>
    (Spec.Rsa.wordsAt m state 4).map (·.toNat) ++ (Spec.Rsa.bytesAt m rand randLen.toNat).map (·.toNat)

private theorem asked_eq (stack : Nat) : Proof.Dsa.parameterSearchAskedContract abi stack =
    Spec.Dsa.parameterSearchSig.contract abi sPre sPost true stack (some sLeak) := rfl

private theorem asked_eqF (f : String) (fs : List String) (stack : Nat) :
    Proof.Dsa.parameterSearchAskedContract (abi.withFns (f :: fs)) stack =
      Spec.Dsa.parameterSearchSig.contract (abi.withFns (f :: fs)) sPre sPost true stack (some sLeak) := rfl

private theorem searchSat : ∃ s, (Spec.Dsa.parameterSearchSig.contract abi sPre sPost true
    (768 + Impl.Sha3.AArch64.frameDS 6 0) (some sLeak)).pre s := Generation.Refill.refill_satisfiable (.inr rfl)

private theorem searchPre_local : ∀ (vs : List (BitVec 64)) (m₁ m₂ : Mem), vs.length = (Spec.Dsa.parameterSearchSig.words abi.ptrBits).length →
    (∀ b ∈ Sig.bufs Spec.Dsa.parameterSearchSig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) → Curry.apply (Spec.Dsa.parameterSearchSig.words abi.ptrBits) sPre vs m₁ → Curry.apply (Spec.Dsa.parameterSearchSig.words abi.ptrBits) sPre vs m₂
  | [_, _, _, _, _, _, _, _], m₁, m₂, _, hb, h => by
    simp only [Spec.Dsa.parameterSearchSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, Elem.size] at hb
    obtain ⟨e₁, e₂, e₃⟩ := state_of (wordsAt_of (n := 4) hb.2.2.2.2)
    change @Curry.apply (Mem → Prop) [_, _, _, _, _, _, _, _] sPre _ m₁ at h
    change @Curry.apply (Mem → Prop) [_, _, _, _, _, _, _, _] sPre _ m₂
    dsimp only [Curry.apply, ArgWord.ofRaw, sPre] at h ⊢
    rw [e₁, e₂, e₃]
    exact h

private theorem searchPost_local : ∀ (vs : List (BitVec 64)) (m₁ m₂ m' : Mem) x, vs.length = (Spec.Dsa.parameterSearchSig.words abi.ptrBits).length →
    (∀ b ∈ Sig.bufs Spec.Dsa.parameterSearchSig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) → Curry.apply (Spec.Dsa.parameterSearchSig.words abi.ptrBits) sPost vs m₁ m' x → Curry.apply (Spec.Dsa.parameterSearchSig.words abi.ptrBits) sPost vs m₂ m' x
  | [_, _, _, rand, randLen, _, _, _], m₁, m₂, _, _, _, hb, h => by
    simp only [Spec.Dsa.parameterSearchSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, Elem.size] at hb
    obtain ⟨e₁, e₂, -⟩ := state_of (wordsAt_of (n := 4) hb.2.2.2.2)
    have e : ∀ X, X = randLen.toNat → Spec.Rsa.bytesAt m₂ rand X = Spec.Rsa.bytesAt m₁ rand X :=
      fun X hX => hX ▸ bytesAt_of hb.2.2.1
    change @Curry.apply (Mem → Mem → BitVec (Spec.Dsa.parameterSearchSig.retBits abi.ptrBits) → Prop) [_, _, _, _, _, _, _, _] sPost _ m₁ _ _ at h
    change @Curry.apply (Mem → Mem → BitVec (Spec.Dsa.parameterSearchSig.retBits abi.ptrBits) → Prop) [_, _, _, _, _, _, _, _] sPost _ m₂ _ _
    dsimp only [Curry.apply, ArgWord.ofRaw, sPost] at h ⊢
    rw [e₁, e₂, e _ (toNat_sw randLen)]
    exact h

private theorem searchPostOut_local : ∀ (vs : List (BitVec 64)) (m m₁ m₂ : Mem) x, vs.length = (Spec.Dsa.parameterSearchSig.words abi.ptrBits).length →
    (Sig.bufs Spec.Dsa.parameterSearchSig.params vs).Pairwise (fun a b => (a.2 || b.2) → a.1.Disjoint b.1) →
    (∀ b ∈ Sig.bufs Spec.Dsa.parameterSearchSig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) → Curry.apply (Spec.Dsa.parameterSearchSig.words abi.ptrBits) sPost vs m m₁ x → Curry.apply (Spec.Dsa.parameterSearchSig.words abi.ptrBits) sPost vs m m₂ x
  | [out, outLen, _, _, _, _, _, _], m, m₁, m₂, _, _, _, hb, h => by
    simp only [Spec.Dsa.parameterSearchSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, Elem.size] at hb
    have e : ∀ X, X = outLen.toNat → Spec.Rsa.bytesAt m₂ out X = Spec.Rsa.bytesAt m₁ out X :=
      fun X hX => hX ▸ bytesAt_of hb.1
    change @Curry.apply (Mem → Mem → BitVec (Spec.Dsa.parameterSearchSig.retBits abi.ptrBits) → Prop) [_, _, _, _, _, _, _, _] sPost _ _ m₁ _ at h
    change @Curry.apply (Mem → Mem → BitVec (Spec.Dsa.parameterSearchSig.retBits abi.ptrBits) → Prop) [_, _, _, _, _, _, _, _] sPost _ _ m₂ _
    dsimp only [Curry.apply, ArgWord.ofRaw, sPost] at h ⊢
    rw [e _ (toNat_sw outLen), wordsAt_of hb.2.1, wordsAt_of hb.2.2.2.2]
    exact h

private theorem searchLeak_local : Sig.LeakLocal abi.ptrBits Spec.Dsa.parameterSearchSig (some sLeak)
  | [_, _, _, rand, randLen, _, _, _], m₁, m₂, _, hb => by
    simp only [Spec.Dsa.parameterSearchSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, Elem.size] at hb
    have e : ∀ X, X = randLen.toNat → Spec.Rsa.bytesAt m₂ rand X = Spec.Rsa.bytesAt m₁ rand X :=
      fun X hX => hX ▸ bytesAt_of hb.2.2.1
    change @Curry.apply (Mem → List Nat) [_, _, _, _, _, _, _, _] sLeak _ m₁ = @Curry.apply (Mem → List Nat) [_, _, _, _, _, _, _, _] sLeak _ m₂
    dsimp only [Curry.apply, ArgWord.ofRaw, sLeak]
    rw [e _ (toNat_sw randLen), wordsAt_of (n := 4) hb.2.2.2.2]

/-- `vg_dsa_parameter_search` as emitted, with the hash functions `p` and the
arithmetic of the round's implementation `v`, cleanup included. -/
theorem parameterSearch_asked (p : Generation.Refill.Hashes) (v : RoundImpl) :
    VerifiedScrubbed target
      (Impl.Dsa.AArch64.Fn.parameterSearch p.sha1.H p.sha256.H v.suffix v.mont.mm v.roundMont.mm)
      (Proof.Dsa.parameterSearchAskedContract (abi.withFns (Impl.Dsa.AArch64.Fn.searchAddrs p.sha1.H p.sha256.H)) 832) 32 := by
  obtain ⟨hs, hd⟩ := side_depth_of_fillN (p := fun i => !i.writesDit)
    (c := Impl.Dsa.AArch64.Generation.code p.sha1.H p.sha256.H (Impl.Dsa.AArch64.Fn.generator v.suffix v.mont.mm)
      (Impl.Dsa.AArch64.Fn.probablePrime v.suffix v.mont.mm v.roundMont.mm))
    (e := Impl.Dsa.AArch64.Generation.code (holeHash p.sha1.H 0) (holeHash p.sha256.H 3) holeGen holePrime)
    (bs := fills p.sha1.H p.sha256.H (Impl.Dsa.AArch64.Fn.generator v.suffix v.mont.mm)
      (Impl.Dsa.AArch64.Fn.probablePrime v.suffix v.mont.mm v.roundMont.mm))
    (ds := [1, 1, 1, 1, 1, 1, 17, 17, 17, 17, 17, 17, 17, 17]) (d := 47)
    (by kernel_rfl)
    (by
      intro b hb
      simp only [fills, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [p.sha1.side.init, p.sha1.side.upd, p.sha1.side.fin, p.sha256.side.init, p.sha256.side.upd,
        p.sha256.side.fin, Generator.code_side v (.inl rfl), Generator.code_side v (.inr (.inl rfl)),
        Generator.code_side v (.inr (.inr rfl)), ProbablePrime.testCode_side v (.inl rfl),
        ProbablePrime.testCode_side v (.inr (.inl rfl)), ProbablePrime.testCode_side v (.inr (.inr (.inl rfl))),
        ProbablePrime.testCode_side v (.inr (.inr (.inr (.inl rfl)))),
        ProbablePrime.testCode_side v (.inr (.inr (.inr (.inr rfl))))])
    (.cons p.sha1.ok.stream.initDepth (.cons p.sha1.ok.stream.updDepth (.cons p.sha1.ok.stream.finDepth
      (.cons p.sha256.ok.stream.initDepth (.cons p.sha256.ok.stream.updDepth (.cons p.sha256.ok.stream.finDepth
      (.cons (le17 (Generator.code_depth v 128)) (.cons (le17 (Generator.code_depth v 256))
      (.cons (le17 (Generator.code_depth v 384)) (.cons (le17 (ProbablePrime.testCode_depth v 160))
      (.cons (le17 (ProbablePrime.testCode_depth v 256)) (.cons (le17 (ProbablePrime.testCode_depth v 1024))
      (.cons (le17 (ProbablePrime.testCode_depth v 2048)) (.cons (le17 (ProbablePrime.testCode_depth v 3072))
      .nil))))))))))))))
    (by kernel_rfl) (Nat.le_of_ble_eq_true (by kernel_rfl))
  have hv : Verified target (Impl.Dsa.AArch64.Generation.code p.sha1.H p.sha256.H
      (Impl.Dsa.AArch64.Fn.generator v.suffix v.mont.mm) (Impl.Dsa.AArch64.Fn.probablePrime v.suffix v.mont.mm v.roundMont.mm))
      (Spec.Dsa.parameterSearchSig.contract abi sPre sPost true 768 (some sLeak)) :=
    Generation.Refill.backend_verified p.sha1 p.sha256 v p.h1 p.h256
  have hvia := via_code (G1 := p.sha1.H) (G256 := p.sha256.H)
    (gen := Impl.Dsa.AArch64.Fn.generator v.suffix v.mont.mm)
    (prime := Impl.Dsa.AArch64.Fn.probablePrime v.suffix v.mont.mm v.roundMont.mm)
  have hd' : 16 * (Impl.Dsa.AArch64.Generation.code p.sha1.H p.sha256.H (Impl.Dsa.AArch64.Fn.generator v.suffix v.mont.mm)
      (Impl.Dsa.AArch64.Fn.probablePrime v.suffix v.mont.mm v.roundMont.mm)).aarch64Depth ≤ 768 :=
    Nat.le_trans (Nat.mul_le_mul_left 16 hd) (by decide)
  have hr := Proof.Sha3.AArch64.Verified.via (Proof.Sha3.AArch64.Verified.dL_nil hv) hvia
    (Proof.Sha3.AArch64.okI_of_sideAll hs) (by show _ + 8 * 6 ≤ _; omega)
    (let ⟨s, h⟩ := searchSat
     ⟨_, Proof.Sha3.AArch64.f_bodyPre0 (S := Impl.Dsa.AArch64.Fn.searchAddrs p.sha1.H p.sha256.H) (R := []) (stack := 768)
       (by simp) (by decide) rfl (by show Impl.Sha3.AArch64.frameDS 6 0 < 4096; decide) searchPre_local (s := s) h⟩)
  have he := Proof.Sha3.AArch64.Verified.entry0 (name := "vg_dsa_parameter_search_core" ++ v.suffix)
    (R := []) (S := Impl.Dsa.AArch64.Fn.searchAddrs p.sha1.H p.sha256.H) (stack := 768) rfl (by simp) hr (by decide) rfl
    (by show Impl.Sha3.AArch64.frameDS 6 0 < 4096; decide)
    (by rw [hvia.depth]; exact hd') searchPre_local searchPost_local searchPostOut_local
    (Proof.Sha3.AArch64.sat_fnsA searchSat) searchLeak_local
  have hpub : ∀ s₁ s₂, (Proof.Dsa.parameterSearchAskedContract
        (abi.withFns (Impl.Dsa.AArch64.Fn.searchAddrs p.sha1.H p.sha256.H)) 832).pub s₁ s₂ →
      (Proof.Dsa.parameterSearchAskedContract abi 832).pub s₁ s₂ ∧
        ∀ g ∈ Impl.Dsa.AArch64.Fn.searchAddrs p.sha1.H p.sha256.H, s₁.syms g = s₂.syms g := fun _ _ h =>
    Proof.Sha3.AArch64.pub_fnsA (sig := Spec.Dsa.parameterSearchSig) (A := abi)
      (f := p.sha1.H.initN) (fs := [p.sha1.H.updN, p.sha1.H.finN, p.sha256.H.initN, p.sha256.H.updN, p.sha256.H.finN]) h
  have hok := parameterSearchOk 832
  rw [show 768 + Impl.Sha3.AArch64.frameDS (Impl.Dsa.AArch64.Fn.searchAddrs p.sha1.H p.sha256.H).length
    ([] : List (String × VReg)).length = 832 from by
      rw [show (Impl.Dsa.AArch64.Fn.searchAddrs p.sha1.H p.sha256.H).length = 6 from rfl]; decide] at he
  replace he : Verified target
      (Impl.Sha3.AArch64.entryS (Impl.Dsa.AArch64.Fn.searchAddrs p.sha1.H p.sha256.H) []
        ("vg_dsa_parameter_search_core" ++ v.suffix)
        (Impl.Dsa.AArch64.Generation.code p.sha1.H p.sha256.H (Impl.Dsa.AArch64.Fn.generator v.suffix v.mont.mm)
          (Impl.Dsa.AArch64.Fn.probablePrime v.suffix v.mont.mm v.roundMont.mm) true))
      (Proof.Dsa.parameterSearchAskedContract
        (abi.withFns (Impl.Dsa.AArch64.Fn.searchAddrs p.sha1.H p.sha256.H)) 832) := by
    rw [show abi.withFns (Impl.Dsa.AArch64.Fn.searchAddrs p.sha1.H p.sha256.H) = abi.withFns [p.sha1.H.initN,
      p.sha1.H.updN, p.sha1.H.finN, p.sha256.H.initN, p.sha256.H.updN, p.sha256.H.finN] from rfl, asked_eqF]
    exact he
  exact Proof.Sha3.AArch64.verifiedScrubbedEntryS (Impl.Scrub.AArch64.Clear.of_wf _) (Impl.Scrub.AArch64.Clear.of_keeps _)
    hvia he ⟨hok.sp, hok.post, fun _ _ hp => hok.pub _ _ (hpub _ _ hp).1⟩ (by decide)
    (by show _ + Impl.Sha3.AArch64.frameDS 6 0 ≤ _; exact Nat.add_le_add_right hd' _) hs (.inr (.inl rfl))
    (fun s₁ s₂ hp => (hpub s₁ s₂ hp).2)

theorem parameterSearch (p : Generation.Refill.Hashes) (v : RoundImpl) :
    VerifiedScrubbed target
      (Impl.Dsa.AArch64.Fn.parameterSearch p.sha1.H p.sha256.H v.suffix v.mont.mm v.roundMont.mm)
      (Spec.Dsa.parameterSearchContract (abi.withFns (Impl.Dsa.AArch64.Fn.searchAddrs p.sha1.H p.sha256.H)) 832) 32 :=
  Proof.Dsa.parameterSearch_imp (parameterSearch_asked p v) id

theorem parameterSearch_public (p : Generation.Refill.Hashes) (v : RoundImpl) :
    Spec.Dsa.parameterSearchOut.Of (abi.withFns (Impl.Dsa.AArch64.Fn.searchAddrs p.sha1.H p.sha256.H))
      (Impl.Dsa.AArch64.Fn.parameterSearch p.sha1.H p.sha256.H v.suffix v.mont.mm v.roundMont.mm)
      (Spec.Dsa.parameterSearchContract (abi.withFns (Impl.Dsa.AArch64.Fn.searchAddrs p.sha1.H p.sha256.H)) 832) :=
  Proof.Dsa.parameterSearch_public (parameterSearch_asked p v)

end VG.Proof.Dsa.AArch64.Scrub
