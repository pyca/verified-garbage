module

public import VerifiedGarbage.Impl.Dsa.RISCV64.Derive
public import VerifiedGarbage.Impl.Dsa.RISCV64.Fn
public import VerifiedGarbage.Impl.Dsa.RISCV64.Prevalidated
public import VerifiedGarbage.Proof.Dsa.ParameterPublic
public import VerifiedGarbage.Proof.Dsa.RISCV64.GKVerified
public import VerifiedGarbage.Proof.Dsa.RISCV64.PSearch.Instances
public import VerifiedGarbage.Proof.Dsa.RISCV64.ParameterSearchInit
public import VerifiedGarbage.Proof.Dsa.RISCV64.RSVerified
public import VerifiedGarbage.Proof.Dsa.RISCV64.ValidatePrivateVerified
public import VerifiedGarbage.Proof.Dsa.RISCV64.ValidateVerified
public import VerifiedGarbage.Proof.Framework.Contract
public import VerifiedGarbage.Proof.Framework.RISCV64.Scrub
public import VerifiedGarbage.Proof.Framework.RISCV64.ScrubCall
public import VerifiedGarbage.Proof.Framework.RISCV64.ScrubProved
public import VerifiedGarbage.Proof.Variants.MillerRabin.RISCV64
public import VerifiedGarbage.Spec.Dsa.Derive
public import VerifiedGarbage.Spec.Dsa.Generate
public import VerifiedGarbage.Spec.Dsa.Prevalidated
public import VerifiedGarbage.Spec.Dsa.PrevalidatedSign
public import VerifiedGarbage.TCB.RISCV64.Target
import VerifiedGarbage.Proof.Dsa.RISCV64.DeriveCTB
import VerifiedGarbage.Proof.Dsa.RISCV64.DeriveFn
import VerifiedGarbage.Proof.Dsa.RISCV64.DeriveImplies
import VerifiedGarbage.Proof.Dsa.RISCV64.PrevalidatedCT
import VerifiedGarbage.Proof.Dsa.RISCV64.PrevalidatedFn
import VerifiedGarbage.Proof.Dsa.RISCV64.PrevalidatedImplies
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.Offset

/-!
# `vg_dsa_derive_key` on RISC-V: verified against the shared contract

`dContract` states the shared contract on the registers and the stack
(`deriveKey_implies`, `DeriveImplies.lean`); with correctness
(`deriveKey_correct`, `DeriveFn.lean`) and constant time (`derive_ct`,
`DeriveCTB.lean`), `Derive.derive` is verified (`deriveKey_verified`).
-/

@[expose] public section

namespace VG.Proof.Dsa.RISCV64

open VG VG.RISCV64 VG.Impl.Dsa.RISCV64

/-- `vg_dsa_derive_key`. -/
theorem deriveKey_verified :
    Verified RISCV64.target Derive.derive (Spec.Dsa.deriveKeyContract RISCV64.abi) :=
  Verified.of_correct deriveKey_correct CT.derive_ct deriveKey_implies

end VG.Proof.Dsa.RISCV64

end

/-!
# `vg_dsa_verify_prevalidated` on RISC-V: verified against the shared contract

`vpContract` states the shared contract on the registers and the stack
(`prevalidated_implies`); with correctness (`prevalidated_correct`) and
constant time (`prevalidated_ct`), `Prevalidated.verify` is verified.
-/

@[expose] public section

namespace VG.Proof.Dsa.RISCV64

open VG VG.RISCV64 VG.Impl.Dsa.RISCV64

/-- `vg_dsa_verify_prevalidated`. -/
theorem prevalidated_verified :
    Verified RISCV64.target Prevalidated.verify (Spec.Dsa.verifyPrevalidatedContract RISCV64.abi) :=
  Verified.of_correct prevalidated_correct CT.prevalidated_ct prevalidated_implies

end VG.Proof.Dsa.RISCV64

end

/-!
# DSA on RISC-V, without secret residue

The postconditions of `vg_dsa_validate_public_key`,
`vg_dsa_validate_private_key` and `vg_dsa_verify_prevalidated` do not read
the memory on return, and those of the other functions read it only within
their outputs (`bytesAt_of`, `wordsAt_of`; `RISCV64.Scrub.PostOut`), as
AArch64's `Proof/Dsa/AArch64/Scrub.lean` proves them: each implementation,
followed by `Impl.Scrub.RISCV64.scrubTail` (`Impl.Dsa.RISCV64.Fn`,
`Proof/Dsa/RISCV64/Fn.lean`), returns with the caller-saved registers cleared and the stack its frames used
zeroed. Each lemma takes the tables of constants `cs` the code reads, which
may be none.
-/

@[expose] public section

namespace VG.Proof.Dsa.RISCV64.Scrub

open VG.RISCV64 VG.RISCV64.Scrub

/-- The byte `k` of a region of more than `k` bytes at `o`. -/
theorem contains_of {o : Addr} {k N : Nat} (hk : k < N) : Region.Contains ⟨o, N⟩ (o + BitVec.ofNat 64 k) 1 := by
  simp only [Region.Contains]
  rw [BitVec.add_comm o, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  have := Nat.mod_le k (2 ^ 64)
  omega_using [hk]

/-- The `n` octets at `o` read the memory only within `⟨o, n * 1⟩`. -/
theorem bytesAt_of {m₁ m₂ : Mem} {o : Addr} {n : Nat}
    (h : ∀ a, Region.Contains ⟨o, n * 1⟩ a 1 → m₁ a = m₂ a) :
    Spec.Rsa.bytesAt m₂ o n = Spec.Rsa.bytesAt m₁ o n := by
  simp only [Spec.Rsa.bytesAt]
  refine List.map_congr_left fun i hi => ?_
  have := List.mem_range.mp hi
  exact (h _ (contains_of (by omega_using [this]))).symm

/-- The `n` words at `o` read the memory only within `⟨o, N⟩`, `n * 8 ≤ N`. -/
theorem wordsAt_of {m₁ m₂ : Mem} {o : Addr} {n N : Nat}
    (h : ∀ a, Region.Contains ⟨o, N⟩ a 1 → m₁ a = m₂ a) (hN : n * 8 ≤ N := by omega) :
    Spec.Rsa.wordsAt m₂ o n = Spec.Rsa.wordsAt m₁ o n :=
  List.map_congr_left fun i hi => Mem.readW_congr fun t ht => by
    have := List.mem_range.mp hi
    rw [Offset.add_add]
    exact (h _ (contains_of (by simp only [Nat.reduceDiv] at ht; omega_using [hN, ht, this]))).symm

variable (stack : Nat) (cs : List (String × List (BitVec 64)))

theorem toNat_sw (x : BitVec 64) : (x.setWidth (RISCV64.abi.withConsts cs).ptrBits).toNat = x.toNat := by
  rw [(ScrubAbi.consts cs).ptrBits]
  exact congrArg BitVec.toNat (BitVec.setWidth_eq x)

theorem validatePublicKeyOut :
    PostOut (Spec.Dsa.validatePublicKeyContract (RISCV64.abi.withConsts cs) stack)
      (Spec.Dsa.validatePublicKeySig.retBits 64) :=
  postOut_of_local (ScrubAbi.consts cs) fun
    | [_, _, _, _, _, _], _, _, _, _, _, _, h => h

theorem validatePrivateKeyOut :
    PostOut (Spec.Dsa.validatePrivateKeyContract (RISCV64.abi.withConsts cs) stack)
      (Spec.Dsa.validatePrivateKeySig.retBits 64) :=
  postOut_of_local (ScrubAbi.consts cs) fun
    | [_, _, _, _, _, _], _, _, _, _, _, _, h => h

theorem verifyPrevalidatedOut :
    PostOut (Spec.Dsa.verifyPrevalidatedContract (RISCV64.abi.withConsts cs) stack)
      (Spec.Dsa.verifySig.retBits 64) :=
  postOut_of_local (ScrubAbi.consts cs) fun
    | [_, _, _, _, _, _, _, _, _, _], _, _, _, _, _, _, h => h

theorem parameterInitOut :
    PostOut (Proof.Dsa.parameterInitAskedContract (RISCV64.abi.withConsts cs))
      (Spec.Dsa.parameterInitSig.retBits 64) :=
  postOut_of_local (ScrubAbi.consts cs) fun
    | [state, _], m, m₁, m₂, r, _, hb, h => by
      simp only [Spec.Dsa.parameterInitSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq, Elem.size] at hb
      change @Curry.apply (Mem → Mem → BitVec (Spec.Dsa.parameterInitSig.retBits 64) → Prop) [_, _] _ _ _ m₁ r at h
      change @Curry.apply (Mem → Mem → BitVec (Spec.Dsa.parameterInitSig.retBits 64) → Prop) [_, _] _ _ _ m₂ r
      dsimp only [Curry.apply, ArgWord.ofRaw] at h ⊢
      rw [wordsAt_of hb]
      exact h

theorem parameterSearchOut :
    PostOut (Proof.Dsa.parameterSearchAskedContract (RISCV64.abi.withConsts cs) stack)
      (Spec.Dsa.parameterSearchSig.retBits 64) :=
  postOut_of_local (ScrubAbi.consts cs) fun
    | [out, outLen, _, _, _, _, _, _], m, m₁, m₂, r, _, hb, h => by
      simp only [Spec.Dsa.parameterSearchSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Elem.size] at hb
      change @Curry.apply (Mem → Mem → BitVec (Spec.Dsa.parameterSearchSig.retBits 64) → Prop) [_, _, _, _, _, _, _, _] _ _ _ m₁ r at h
      change @Curry.apply (Mem → Mem → BitVec (Spec.Dsa.parameterSearchSig.retBits 64) → Prop) [_, _, _, _, _, _, _, _] _ _ _ m₂ r
      dsimp only [Curry.apply, ArgWord.ofRaw] at h ⊢
      have e : ∀ X, X = outLen.toNat → Spec.Rsa.bytesAt m₂ out X = Spec.Rsa.bytesAt m₁ out X :=
        fun X hX => hX ▸ bytesAt_of hb.1
      rw [e _ ?hX, wordsAt_of hb.2.1, wordsAt_of hb.2.2.2.2]
      · exact h
      · exact toNat_sw cs outLen

theorem deriveKeyOut :
    PostOut (Spec.Dsa.deriveKeyContract (RISCV64.abi.withConsts cs) stack)
      (Spec.Dsa.deriveKeySig.retBits 64) :=
  postOut_of_local (ScrubAbi.consts cs) fun
    | [out, outLen, _, _, _, _, _, _, _], m, m₁, m₂, r, _, hb, h => by
      simp only [Spec.Dsa.deriveKeySig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Elem.size] at hb
      change @Curry.apply (Mem → Mem → BitVec (Spec.Dsa.deriveKeySig.retBits 64) → Prop) [_, _, _, _, _, _, _, _, _] _ _ _ m₁ r at h
      change @Curry.apply (Mem → Mem → BitVec (Spec.Dsa.deriveKeySig.retBits 64) → Prop) [_, _, _, _, _, _, _, _, _] _ _ _ m₂ r
      dsimp only [Curry.apply, ArgWord.ofRaw] at h ⊢
      have e : ∀ X, X = outLen.toNat → Spec.Rsa.bytesAt m₂ out X = Spec.Rsa.bytesAt m₁ out X :=
        fun X hX => hX ▸ bytesAt_of hb.1
      rw [e _ ?hX]
      · exact h
      · exact toNat_sw cs outLen

theorem generateKeyOut :
    PostOut (Spec.Dsa.generateKeyContract (RISCV64.abi.withConsts cs) stack)
      (Spec.Dsa.generateKeySig.retBits 64) :=
  postOut_of_local (ScrubAbi.consts cs) fun
    | [out, outLen, _, _, _, _, _, _, _, _, _], m, m₁, m₂, r, _, hb, h => by
      simp only [Spec.Dsa.generateKeySig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Elem.size] at hb
      change @Curry.apply (Mem → Mem → BitVec (Spec.Dsa.generateKeySig.retBits 64) → Prop) [_, _, _, _, _, _, _, _, _, _, _] _ _ _ m₁ r at h
      change @Curry.apply (Mem → Mem → BitVec (Spec.Dsa.generateKeySig.retBits 64) → Prop) [_, _, _, _, _, _, _, _, _, _, _] _ _ _ m₂ r
      dsimp only [Curry.apply, ArgWord.ofRaw] at h ⊢
      have e : ∀ X, X = outLen.toNat → Spec.Rsa.bytesAt m₂ out X = Spec.Rsa.bytesAt m₁ out X :=
        fun X hX => hX ▸ bytesAt_of hb.1
      rw [e _ ?hX, wordsAt_of hb.2.1]
      · exact h
      · exact toNat_sw cs outLen

theorem randomSignPrevalidatedOut :
    PostOut (Spec.Dsa.randomSignPrevalidatedContract (RISCV64.abi.withConsts cs) stack)
      (Spec.Dsa.randomSignSig.retBits 64) :=
  postOut_of_local (ScrubAbi.consts cs) fun
    | [out, outLen, _, _, _, _, _, _, _, _, _, _, _], m, m₁, m₂, r, _, hb, h => by
      simp only [Spec.Dsa.randomSignSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Elem.size] at hb
      change @Curry.apply (Mem → Mem → BitVec (Spec.Dsa.randomSignSig.retBits 64) → Prop) [_, _, _, _, _, _, _, _, _, _, _, _, _] _ _ _ m₁ r at h
      change @Curry.apply (Mem → Mem → BitVec (Spec.Dsa.randomSignSig.retBits 64) → Prop) [_, _, _, _, _, _, _, _, _, _, _, _, _] _ _ _ m₂ r
      dsimp only [Curry.apply, ArgWord.ofRaw] at h ⊢
      have e : ∀ X, X = outLen.toNat → Spec.Rsa.bytesAt m₂ out X = Spec.Rsa.bytesAt m₁ out X :=
        fun X hX => hX ▸ bytesAt_of hb.1
      rw [e _ ?hX, wordsAt_of hb.2.1]
      · exact h
      · exact toNat_sw cs outLen

end VG.Proof.Dsa.RISCV64.Scrub

end

/-!
# DSA on RISC-V, as emitted

Key derivation and generation, the validation of keys, signing and
verification, and the parameter search's start, with their cleanup
(`Impl.Dsa.RISCV64.Fn`): each meets its contract in constant time and
returns without secret residue (`VerifiedScrubbed`, by
`RISCV64.Scrub.verifiedScrubbedAll`), which is what its registration binds. What
the cleanup needs of each function's code (`Scrub.scrubSide`) is evaluated
here, by the kernel.

The parameter search, `vg_dsa_parameter_search`, is generic over the
Miller-Rabin round (`Proof.Variants.MillerRabin.RISCV64`): as emitted
(`Impl.Dsa.RISCV64.Fn.parameterSearch`), for every round, it meets its
contract and returns without secret residue (`parameterSearch`). What its
cleanup needs of its code (`Scrub.scrubSide`) is evaluated once, with a stub
of 96 bytes of stack in the place of the round (`parameterSearch_stub_side`);
the code with a round is that code filled (`Scrub.Fill`), from what each round
proves of its own code where it is defined (`RoundImpl.stack`,
`RoundImpl.icalls`).
-/

@[expose] public section

namespace VG.Proof.Dsa.RISCV64.Fn

open VG.RISCV64 VG.RISCV64.Scrub VG.Proof.Dsa.RISCV64.Scrub
open VG.Proof.MillerRabin.RISCV64 (RoundImpl)

theorem deriveKey :
    VerifiedScrubbed target Impl.Dsa.RISCV64.Fn.deriveKey (Spec.Dsa.deriveKeyContract abi) 32 :=
  verifiedScrubbedAll (api := Spec.Dsa.deriveKeyApi) (W := 0)
    { code := Impl.Dsa.RISCV64.Derive.derive, verified := deriveKey_verified }
    (deriveKeyOut _ []) (by lit_decide)

theorem validatePrivateKey :
    VerifiedScrubbed target Impl.Dsa.RISCV64.Fn.validatePrivateKey
      (Spec.Dsa.validatePrivateKeyContract abi) 32 :=
  verifiedScrubbedAll (api := Spec.Dsa.validatePrivateKeyApi) (W := 0)
    { code := Impl.Dsa.RISCV64.PrevalidatedSign.validate, verified := validatePrivate_verified }
    (validatePrivateKeyOut _ []) (by lit_decide)

theorem randomSignPrevalidated :
    VerifiedScrubbed target Impl.Dsa.RISCV64.Fn.randomSignPrevalidated
      (Spec.Dsa.randomSignPrevalidatedContract abi 192) 32 :=
  verifiedScrubbedAll (api := Spec.Dsa.randomSignPrevalidatedApi) (W := 192)
    { code := Impl.Dsa.RISCV64.PrevalidatedSign.randomSign, verified := randomSignPre_verified }
    (randomSignPrevalidatedOut _ []) (by lit_decide)

theorem generateKey :
    VerifiedScrubbed target Impl.Dsa.RISCV64.Fn.generateKey (Spec.Dsa.generateKeyContract abi 192) 32 :=
  verifiedScrubbedAll (api := Spec.Dsa.generateKeyApi) (W := 192)
    { code := Impl.Dsa.RISCV64.Generate.code, verified := generateKey_verified }
    (generateKeyOut _ []) (by lit_decide)

theorem validatePublicKey :
    VerifiedScrubbed target Impl.Dsa.RISCV64.Fn.validatePublicKey
      (Spec.Dsa.validatePublicKeyContract abi) 32 :=
  verifiedScrubbedAll (api := Spec.Dsa.validatePublicKeyApi) (W := 0)
    { code := Impl.Dsa.RISCV64.Prevalidated.validate, verified := validate_verified }
    (validatePublicKeyOut _ []) (by lit_decide)

theorem verifyPrevalidated :
    VerifiedScrubbed target Impl.Dsa.RISCV64.Fn.verifyPrevalidated
      (Spec.Dsa.verifyPrevalidatedContract abi) 32 :=
  verifiedScrubbedAll (api := Spec.Dsa.verifyPrevalidatedApi) (W := 0)
    { code := Impl.Dsa.RISCV64.Prevalidated.verify, verified := prevalidated_verified }
    (verifyPrevalidatedOut _ []) (by lit_decide)

theorem parameterInit_asked :
    VerifiedScrubbed target Impl.Dsa.RISCV64.Fn.parameterInit (Proof.Dsa.parameterInitAskedContract abi) 32 :=
  verifiedScrubbedAll (api := Proof.Dsa.parameterInitAskedApi) (W := 0)
    { code := Impl.Dsa.RISCV64.ParameterSearch.init, verified := init_verified }
    (parameterInitOut []) (by lit_decide)

theorem parameterInit :
    VerifiedScrubbed target Impl.Dsa.RISCV64.Fn.parameterInit
      (Spec.Dsa.parameterInitContract abi) 32 :=
  Proof.Dsa.parameterInit_imp parameterInit_asked id

theorem parameterInit_public :
    Spec.Dsa.parameterInitOut.Of abi Impl.Dsa.RISCV64.Fn.parameterInit
      (Spec.Dsa.parameterInitContract abi) :=
  Proof.Dsa.parameterInit_public parameterInit_asked

/-- What the cleanup needs of the parameter search, with a stub of 96 bytes
of stack in the place of the round. -/
theorem parameterSearch_stub_side :
    scrubSide (Impl.Dsa.RISCV64.Fn.parameterSearchBody "" (holeStub 96)) 512 32 [] = true := by
  lit_decide

open Impl.Dsa.RISCV64.ParameterSearch (Geo) in
/-- A width of the search, with its probable-prime tests filled: whatever
the width, so that the code it shares (its hash function's) is one term. -/
theorem generate_fill (g : Geo) {qn pn : String} {qc pc : Prog isa} (hq : Fill 0 [] g.qCode qc)
    (hp : Fill 0 [] g.pCode pc) :
    Fill 0 [] g.generate { g with qName := qn, qCode := qc, pName := pn, pCode := pc }.generate := by
  fill_calls

/-- A probable-prime test with the round `round` is its code with the stub,
filled. -/
theorem prime_fill {round : Prog isa} (bits : Nat) (suffix : String) (h : calleeSide round 96 = true) :
    Fill 0 [] (Impl.Dsa.RISCV64.ProbablePrime.code bits "vg_dsa_probable_prime" "vg_miller_rabin_round" (holeStub 96))
      (Impl.Dsa.RISCV64.ProbablePrime.code bits ("vg_dsa_probable_prime" ++ suffix) ("vg_miller_rabin_round" ++ suffix)
        round) := by
  fill_calls

/-- The parameter search with the round `round` is its code with the stub,
filled. -/
theorem parameterSearch_fill {round : Prog isa} (suffix : String) (h : calleeSide round 96 = true) :
    Fill 0 [] (Impl.Dsa.RISCV64.Fn.parameterSearchBody "" (holeStub 96))
      (Impl.Dsa.RISCV64.Fn.parameterSearchBody suffix round) := by
  have h1 := generate_fill (Impl.Dsa.RISCV64.Fn.geo 128 20 Impl.Dsa.RISCV64.ParameterSearch.sha1 "" (holeStub 96))
    (qn := s!"vg_dsa_probable_prime_{8 * 20}" ++ suffix) (pn := s!"vg_dsa_probable_prime_{8 * 128}" ++ suffix)
    (prime_fill _ suffix h) (prime_fill _ suffix h)
  have h2 := generate_fill (Impl.Dsa.RISCV64.Fn.geo 256 32 Impl.Dsa.RISCV64.ParameterSearch.sha256 "" (holeStub 96))
    (qn := s!"vg_dsa_probable_prime_{8 * 32}" ++ suffix) (pn := s!"vg_dsa_probable_prime_{8 * 256}" ++ suffix)
    (prime_fill _ suffix h) (prime_fill _ suffix h)
  have h3 := generate_fill (Impl.Dsa.RISCV64.Fn.geo 384 32 Impl.Dsa.RISCV64.ParameterSearch.sha256 "" (holeStub 96))
    (qn := s!"vg_dsa_probable_prime_{8 * 32}" ++ suffix) (pn := s!"vg_dsa_probable_prime_{8 * 384}" ++ suffix)
    (prime_fill _ suffix h) (prime_fill _ suffix h)
  exact .seq (.refl _) (.seq (.seq (.refl _) (.seq (.refl _) (.ite _ h1 (.seq (.refl _) (.ite _ h2 h3)))))
    (.refl _))

/-- `vg_dsa_parameter_search` as emitted, with the Miller-Rabin round `v`: it
meets its contract in constant time and returns without secret residue. -/
theorem parameterSearch_asked (v : RoundImpl) :
    VerifiedScrubbed target (Impl.Dsa.RISCV64.Fn.parameterSearch v.suffix v.code)
      (Proof.Dsa.parameterSearchAskedContract (abi.withConsts PSearch.kT) 512) 32 :=
  verifiedScrubbedAll (api := Proof.Dsa.parameterSearchAskedApi)
    { suffix := v.suffix
      code := Impl.Dsa.RISCV64.Fn.parameterSearchBody v.suffix v.code
      verified := PSearch.params_verified v }
    (parameterSearchOut 512 PSearch.kT)
    (scrubSide_of_fill (parameterSearch_fill v.suffix (calleeSide_of (depth_le_of_sdepth v.stack) v.icalls))
      parameterSearch_stub_side (fun _ h => h) (fun _ h => absurd h List.not_mem_nil))

theorem parameterSearch (v : RoundImpl) :
    VerifiedScrubbed target (Impl.Dsa.RISCV64.Fn.parameterSearch v.suffix v.code)
      (Spec.Dsa.parameterSearchContract (abi.withConsts PSearch.kT) 512) 32 :=
  Proof.Dsa.parameterSearch_imp (parameterSearch_asked v) id

theorem parameterSearch_public (v : RoundImpl) :
    Spec.Dsa.parameterSearchOut.Of abi (Impl.Dsa.RISCV64.Fn.parameterSearch v.suffix v.code)
      (Spec.Dsa.parameterSearchContract (abi.withConsts PSearch.kT) 512) :=
  Proof.Dsa.parameterSearch_public (parameterSearch_asked v)

end VG.Proof.Dsa.RISCV64.Fn
