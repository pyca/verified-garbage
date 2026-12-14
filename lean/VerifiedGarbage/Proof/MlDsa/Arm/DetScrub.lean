module

-- separate module: the deterministic functions' scrub theorems, which only their registration imports
public import VerifiedGarbage.Proof.MlDsa.Arm.Scrub
public import VerifiedGarbage.Impl.MlDsa.Arm.Deterministic
public import VerifiedGarbage.Spec.MlDsa.Deterministic
import VerifiedGarbage.Proof.MlDsa.Arm.Deterministic
import VerifiedGarbage.Proof.MlDsa.Deterministic
import VerifiedGarbage.Proof.MlDsa.PreparedKey.Values
import VerifiedGarbage.Proof.Framework.Arm.CallF
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Sig
meta import VerifiedGarbage.Proof.Framework.Arm.ScrubProved
meta import VerifiedGarbage.Proof.MlDsa.Arm.Message.Verified
meta import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.Framework.Sig
meta import VerifiedGarbage.Impl.MlDsa.Arm.Deterministic

/-!
# ML-DSA on ARMv7: deterministic message signing, without secret residue

`vg_mldsa*_sign_message_deterministic` and
`vg_mldsa*_sign_message_prepared_deterministic` (`Impl/MlDsa/Arm/Deterministic.lean`):
the hedged `sign_message`'s code in `wrap`'s frame, which passes 32 zero
bytes of it as `rnd` (`Proof/MlDsa/Arm/Deterministic.lean`), meets the
deterministic contract with 112 bytes of stack (`detVerified`,
`detPreparedVerified`); with the cleanup, without secret residue
(`Fn.signMessageDeterministic`, `Fn.preparedSignMessageDeterministic`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.Arm.Scrub

open VG VG.Arm VG.Arm.Scrub VG.Spec.MlDsa
open VG.Proof.MlDsa.Det (hedSig detSig ins bytesAt_zero)

/-- The postcondition of signing a message, of the bytes it reads. -/
private def SignPostD (p : Params) (sk msg ctx rnd sg sg' : List Byte) (r : BitVec 32) : Prop :=
  match formatMessage ctx msg with
  | none => r = 2 ∧ sg' = sg
  | some M' => Outcome (fun b => signInternal p b sk M' rnd) r sg'

theorem ofRaw_le (x : BitVec 64) : ((ArgWord.int Arm.abi.ptrBits).ofRaw x).toNat ≤ x.toNat := by
  simp only [ArgWord.ofRaw, BitVec.toNat_setWidth]
  exact Nat.mod_le _ _

section
variable (p : Params) (stack : Nat)

theorem detOut :
    PostOut (signMessageDeterministicContract p Arm.abi stack) ((signMessageDeterministicSig p).retBits 32) :=
  postOut_of_local ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    match vs, hlen with
    | [sk, msg, ml, ctx, cl, sig, sc], _ =>
      simp only [signMessageDeterministicSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Elem.size, Nat.mul_one] at hb
      have h' : SignPostD p (Spec.Sha3.bytesAt m sk p.skLen)
          (Spec.Sha3.bytesAt m msg ((ArgWord.int Arm.abi.ptrBits).ofRaw ml).toNat)
          (Spec.Sha3.bytesAt m ctx ((ArgWord.int Arm.abi.ptrBits).ofRaw cl).toNat) deterministicRnd
          (Spec.Sha3.bytesAt m sig p.sigLen) (Spec.Sha3.bytesAt m₁ sig p.sigLen) r := h
      rw [← bytesAt_of (n := p.sigLen) (Nat.le_refl _) hb.2.2.2.1] at h'
      exact h'

theorem detPreparedOut :
    PostOut (preparedSignMessageDeterministicContract p Arm.abi stack)
      ((preparedSignMessageDeterministicSig p).retBits 32) :=
  postOut_of_local ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    match vs, hlen with
    | [sk, msg, ml, ctx, cl, sig, sc], _ =>
      simp only [preparedSignMessageDeterministicSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Elem.size, Nat.mul_one] at hb
      have h' : SignPostD p (Spec.Sha3.bytesAt m sk p.skLen)
          (Spec.Sha3.bytesAt m msg ((ArgWord.int Arm.abi.ptrBits).ofRaw ml).toNat)
          (Spec.Sha3.bytesAt m ctx ((ArgWord.int Arm.abi.ptrBits).ofRaw cl).toNat) deterministicRnd
          (Spec.Sha3.bytesAt m sig p.sigLen) (Spec.Sha3.bytesAt m₁ sig p.sigLen) r := h
      rw [← bytesAt_of (n := p.sigLen) (Nat.le_refl _) hb.2.2.2.1] at h'
      exact h'

end

/-! ## The deterministic contracts can be met -/

/-- The bytes of the arguments on the stack of `detSatA`: `ctx_len` 0, `sig`
at `0x4000`, `scratch` at `0x10000`. -/
def detArgBytes (a : Addr) : BitVec 8 := if a = 0x80005 then 0x40 else if a = 0x8000A then 1 else 0

/-- A state satisfying the deterministic contract, with the memory `m` but for
the stack arguments. -/
def detSatA (p : Params) (k : Nat) (key : BitVec 32) (m : Mem) : State where
  gpr r := match r with
    | .r0 => key | .r1 => 0x3000 | .r3 => 0x3100
    | _ => 0
  sp := 0x80000
  n := false
  z := false
  c := false
  v := false
  mem a := if 0x80000 ≤ a.toNat ∧ a.toNat < 0x80010 then detArgBytes a else m a
  rd := [⟨key.setWidth 64, k⟩, ⟨0x3000, 0⟩, ⟨0x3100, 0⟩, ⟨0x80000, 12⟩]
  wr := [⟨0x4000, p.sigLen⟩, ⟨0x10000, Message.mScrLen p⟩]

theorem detSatA_arg {p : Params} {k : Nat} {key : BitVec 32} {m : Mem} {i : Nat} (hi : i < 4) :
    stackArg (detSatA p k key m) i = stackArg (detSatA p k key (fun _ => 0)) i :=
  Message.stackArg_eq_of rfl rfl hi fun a h₁ h₂ => by simp only [detSatA, h₁, h₂, and_self, ite_true]

theorem detSat {p : Params} (hp : p ∈ Message.params) :
    ∃ s, (signMessageDeterministicContract p Arm.abi 112).pre s := by
  refine ⟨detSatA p p.skLen 0x1000 (fun _ => 0), ?_⟩
  have a0 := detSatA_arg (p := p) (k := p.skLen) (key := 0x1000) (m := fun _ => 0) (i := 0) (by decide)
  have a1 := detSatA_arg (p := p) (k := p.skLen) (key := 0x1000) (m := fun _ => 0) (i := 1) (by decide)
  have a2 := detSatA_arg (p := p) (k := p.skLen) (key := 0x1000) (m := fun _ => 0) (i := 2) (by decide)
  simp only [Message.params, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;>
    sig_pre [signMessageDeterministicContract, signMessageDeterministicSig, Arm.abi, Arm.argRegs,
      Arm.reduceClassify, Arm.Loc.val] <;> sig_and_intros
  all_goals first
    | rfl
    | decide
    | exact Region.disjoint_of_sep (by decide)

theorem detPreparedSat {p : Params} (hp : p ∈ Message.params) :
    ∃ s, (preparedSignMessageDeterministicContract p Arm.abi 112).pre s := by
  have h3 : PreparedKey.Ok3 p := by
    simp only [Message.params, List.mem_cons, List.not_mem_nil, or_false] at hp; exact hp
  obtain ⟨m, hk⟩ := PreparedKey.prepared_secret_mem h3
  have hk' : PreparedSecretKey p (detSatA p (preparedSecretKeyBytes p) 0x200000 m).mem 0x200000 :=
    VG.Proof.MlDsa.PreparedKey.preparedSecretKey_of_bytes (Message.key_bytes (by
      simp only [Message.params, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;> decide)) hk
  refine ⟨detSatA p (preparedSecretKeyBytes p) 0x200000 m, ?_⟩
  have a0 := detSatA_arg (p := p) (k := preparedSecretKeyBytes p) (key := 0x200000) (m := m) (i := 0) (by decide)
  have a1 := detSatA_arg (p := p) (k := preparedSecretKeyBytes p) (key := 0x200000) (m := m) (i := 1) (by decide)
  have a2 := detSatA_arg (p := p) (k := preparedSecretKeyBytes p) (key := 0x200000) (m := m) (i := 2) (by decide)
  have sa : stackArgAddr (detSatA p (preparedSecretKeyBytes p) 0x200000 m) 0 =
    stackArgAddr (detSatA p (preparedSecretKeyBytes p) 0x200000 (fun _ => 0)) 0 := rfl
  simp only [Message.params, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;>
    sig_pre [preparedSignMessageDeterministicContract, preparedSignMessageDeterministicSig, Arm.abi, Arm.argRegs,
      Arm.reduceClassify, Arm.Loc.val] <;> simp only [a0, a1, a2, sa] <;> sig_and_intros
  all_goals first
    | exact hk'
    | rfl
    | decide
    | exact Region.disjoint_of_sep (by decide)

/-! ## The deterministic functions are verified -/

/-- The deterministic `sign_message`, of code verified against the hedged one. -/
theorem detVerified {p : Params} {c : Prog isa} (hp : p ∈ Message.params)
    (hv : Verified Arm.target c (signMessageContract p Arm.abi 56)) :
    Verified Arm.target (Impl.MlDsa.Arm.Deterministic.wrap c) (signMessageDeterministicContract p Arm.abi 112) := by
  refine Proof.MlDsa.Arm.Det.verified (k := p.skLen) (L := p.sigLen) (W := messageScratchWords p) (st := 56) hv
    (fun vs _ _ _ hl _ _ _ => by match vs, hl with | [_, _, _, _, _, _, _], _ => trivial) ?_ ?_ (detSat hp)
  · intro vs z m m' m₁ m₂ r hl hb' hz hb₁ hq
    match vs, hl with
    | [sk, msg, ml, ctx, cl, sg, sc], _ =>
      simp only [detSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb' hb₁
      have h' : SignPostD p (Spec.Sha3.bytesAt m' sk p.skLen)
          (Spec.Sha3.bytesAt m' msg ((ArgWord.int Arm.abi.ptrBits).ofRaw ml).toNat)
          (Spec.Sha3.bytesAt m' ctx ((ArgWord.int Arm.abi.ptrBits).ofRaw cl).toNat) (Spec.Sha3.bytesAt m' z 32)
          (Spec.Sha3.bytesAt m' sg p.sigLen) (Spec.Sha3.bytesAt m₁ sg p.sigLen) r := hq
      rw [bytesAt_zero hz, bytesAt_of (Nat.le_refl _) hb'.1, bytesAt_of (ofRaw_le ml) hb'.2.1,
        bytesAt_of (ofRaw_le cl) hb'.2.2.1, bytesAt_of (Nat.le_refl _) hb'.2.2.2.1,
        ← bytesAt_of (Nat.le_refl _) hb₁.2.2.2.1] at h'
      exact h'
  · intro vs z m m' hl hb' hz
    match vs, hl with
    | [sk, msg, ml, ctx, cl, sg, sc], _ =>
      simp only [detSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb'
      show signMessageLeak p (Spec.Sha3.bytesAt m' sk p.skLen)
          (Spec.Sha3.bytesAt m' msg ((ArgWord.int Arm.abi.ptrBits).ofRaw ml).toNat)
          (Spec.Sha3.bytesAt m' ctx ((ArgWord.int Arm.abi.ptrBits).ofRaw cl).toNat) (Spec.Sha3.bytesAt m' z 32) =
        signMessageLeak p (Spec.Sha3.bytesAt m sk p.skLen)
          (Spec.Sha3.bytesAt m msg ((ArgWord.int Arm.abi.ptrBits).ofRaw ml).toNat)
          (Spec.Sha3.bytesAt m ctx ((ArgWord.int Arm.abi.ptrBits).ofRaw cl).toNat) deterministicRnd
      rw [bytesAt_zero hz, bytesAt_of (Nat.le_refl _) hb'.1, bytesAt_of (ofRaw_le ml) hb'.2.1,
        bytesAt_of (ofRaw_le cl) hb'.2.2.1]

/-- The deterministic `sign_message_prepared`, of code verified against the hedged one. -/
theorem detPreparedVerified {p : Params} {c : Prog isa} (hp : p ∈ Message.params)
    (hv : Verified Arm.target c (preparedSignMessageContract p Arm.abi 56)) :
    Verified Arm.target (Impl.MlDsa.Arm.Deterministic.wrap c) (preparedSignMessageDeterministicContract p Arm.abi 112) := by
  have hkl : p.skLen ≤ preparedSecretKeyBytes p := by simp only [preparedSecretKeyBytes]; omega_using []
  refine Proof.MlDsa.Arm.Det.verified (k := preparedSecretKeyBytes p) (L := p.sigLen) (W := messageScratchWords p) (st := 56) hv
    (fun vs _ _ _ hl hb' _ h => by
      match vs, hl with
      | [_, _, _, _, _, _, _], _ =>
        simp only [detSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, Elem.size, Nat.mul_one] at hb'
        exact VG.Proof.MlDsa.PreparedKey.preparedSecretKey_of_bytes (bytesAt_of (Nat.le_refl _) hb'.1) h)
    ?_ ?_ (detPreparedSat hp)
  · intro vs z m m' m₁ m₂ r hl hb' hz hb₁ hq
    match vs, hl with
    | [sk, msg, ml, ctx, cl, sg, sc], _ =>
      simp only [detSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb' hb₁
      have h' : SignPostD p (Spec.Sha3.bytesAt m' sk p.skLen)
          (Spec.Sha3.bytesAt m' msg ((ArgWord.int Arm.abi.ptrBits).ofRaw ml).toNat)
          (Spec.Sha3.bytesAt m' ctx ((ArgWord.int Arm.abi.ptrBits).ofRaw cl).toNat) (Spec.Sha3.bytesAt m' z 32)
          (Spec.Sha3.bytesAt m' sg p.sigLen) (Spec.Sha3.bytesAt m₁ sg p.sigLen) r := hq
      rw [bytesAt_zero hz, bytesAt_of hkl hb'.1, bytesAt_of (ofRaw_le ml) hb'.2.1,
        bytesAt_of (ofRaw_le cl) hb'.2.2.1, bytesAt_of (Nat.le_refl _) hb'.2.2.2.1,
        ← bytesAt_of (Nat.le_refl _) hb₁.2.2.2.1] at h'
      exact h'
  · intro vs z m m' hl hb' hz
    match vs, hl with
    | [sk, msg, ml, ctx, cl, sg, sc], _ =>
      simp only [detSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb'
      show signMessageLeak p (Spec.Sha3.bytesAt m' sk p.skLen)
          (Spec.Sha3.bytesAt m' msg ((ArgWord.int Arm.abi.ptrBits).ofRaw ml).toNat)
          (Spec.Sha3.bytesAt m' ctx ((ArgWord.int Arm.abi.ptrBits).ofRaw cl).toNat) (Spec.Sha3.bytesAt m' z 32) =
        signMessageLeak p (Spec.Sha3.bytesAt m sk p.skLen)
          (Spec.Sha3.bytesAt m msg ((ArgWord.int Arm.abi.ptrBits).ofRaw ml).toNat)
          (Spec.Sha3.bytesAt m ctx ((ArgWord.int Arm.abi.ptrBits).ofRaw cl).toNat) deterministicRnd
      rw [bytesAt_zero hz, bytesAt_of hkl hb'.1, bytesAt_of (ofRaw_le ml) hb'.2.1,
        bytesAt_of (ofRaw_le cl) hb'.2.2.1]

/-- `wrap`'s frame and its body's: what the cleanup needs of its code. -/
theorem wrap_code {c : Prog isa} (h : CodeOk c 56) : CodeOk (Impl.MlDsa.Arm.Deterministic.wrap c) 112 := by
  simp only [CodeOk, Impl.MlDsa.Arm.Deterministic.wrap, FrameStack.armStack, noIcall, h.2, Bool.and_true] at h ⊢
  exact ⟨by omega_using [h.1], trivial⟩

theorem frameOk_112 : FrameOk 112 := by decide

end VG.Proof.MlDsa.Arm.Scrub

namespace VG.Proof.MlDsa.Arm.Fn

open VG VG.Arm VG.Arm.Scrub VG.Spec.MlDsa VG.Proof.MlDsa.Arm.Scrub

variable {p : Params} (module name : String) (h3 : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87)
include module name h3

/-- `vg_<module>_sign_message_deterministic`. -/
theorem signMessageDeterministic :
    VerifiedScrubbed Arm.target (Impl.MlDsa.Arm.Deterministic.signMessage p module)
      (signMessageDeterministicContract p Arm.abi 112) 32 :=
  verifiedScrubbedAll (api := signMessageDeterministicApi p module name)
    { code := Impl.MlDsa.Arm.Deterministic.wrap (Impl.MlDsa.Arm.Message.signMessage
        (Impl.MlDsa.Arm.Fn.signEntryName module) (Impl.MlDsa.Arm.Sign.sign Sign.prims p) p)
      verified := detVerified (mem_params h3) (signMessage_verified h3 _) }
    (detOut p _) (scrubSideF_of (wrap_code (signMessage_code p (signEntry_code h3 false))) frameOk_112 _)

/-- `vg_<module>_sign_message_prepared_deterministic`. -/
theorem preparedSignMessageDeterministic :
    VerifiedScrubbed Arm.target (Impl.MlDsa.Arm.Deterministic.preparedSignMessage p module)
      (preparedSignMessageDeterministicContract p Arm.abi 112) 32 :=
  verifiedScrubbedAll (api := preparedSignMessageDeterministicApi p module name)
    { code := Impl.MlDsa.Arm.Deterministic.wrap (Impl.MlDsa.Arm.Message.signMessage
        (Impl.MlDsa.Arm.Fn.signPreparedEntryName module) (Impl.MlDsa.Arm.Sign.signPrepared Sign.prims p) p)
      verified := detPreparedVerified (mem_params h3) (preparedSignMessage_verified h3 _) }
    (detPreparedOut p _) (scrubSideF_of (wrap_code (signMessage_code p (signEntry_code h3 true))) frameOk_112 _)

end VG.Proof.MlDsa.Arm.Fn
