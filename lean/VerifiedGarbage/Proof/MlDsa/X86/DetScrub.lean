module

-- separate module: the deterministic functions' scrub theorems, which only their registration imports
public import VerifiedGarbage.Proof.MlDsa.X86.Scrub
public import VerifiedGarbage.Impl.MlDsa.X86.Deterministic
public import VerifiedGarbage.Spec.MlDsa.Deterministic
import VerifiedGarbage.Proof.MlDsa.X86.Deterministic
import VerifiedGarbage.Proof.MlDsa.Deterministic
import VerifiedGarbage.Proof.Framework.X86.StackScratch
import VerifiedGarbage.Proof.Framework.X86.ScrubCall
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.Sig
import VerifiedGarbage.Proof.Framework.X86.Lit
import VerifiedGarbage.Proof.Sha3.X86.Lit
meta import VerifiedGarbage.Impl.MlDsa.X86.Fn
meta import VerifiedGarbage.Impl.MlDsa.X86.PkTr
meta import VerifiedGarbage.Proof.Framework.AddrArith
meta import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.Framework.KernelRfl
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.NativeTaintCore
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.Sig
meta import VerifiedGarbage.Proof.Framework.X86.Lit
meta import VerifiedGarbage.Proof.Framework.X86.NativeHintData
meta import VerifiedGarbage.Proof.Framework.X86.ScrubCall
meta import VerifiedGarbage.Proof.Framework.X86.ScrubProved
meta import VerifiedGarbage.Proof.MlDsa.X86.KeyGen.Inst
meta import VerifiedGarbage.Proof.MlDsa.X86.KeyGen.Seeds
meta import VerifiedGarbage.Proof.MlDsa.X86.Message.Verified
meta import VerifiedGarbage.Proof.MlDsa.X86.PreparedKey
meta import VerifiedGarbage.Proof.MlDsa.X86.Verify.Inst
meta import VerifiedGarbage.Proof.MlKem.X86.TopKeep
meta import VerifiedGarbage.Proof.MlKem.X86.TopLocal
meta import VerifiedGarbage.Proof.Sha3.X86.Lit
meta import VerifiedGarbage.Spec.MlDsa.PkTr
meta import VerifiedGarbage.Impl.MlDsa.X86.Deterministic

/-!
# ML-DSA on x86 (32-bit): deterministic message signing, without secret residue

`vg_mldsa*_sign_message_deterministic` and
`vg_mldsa*_sign_message_prepared_deterministic` (`Impl/MlDsa/X86/Deterministic.lean`):
the hedged `sign_message`'s code after `fix`, which passes 32 zeroed bytes of
the frame as `rnd` (`Proof/MlDsa/X86/Deterministic.lean`), in the frame of
`withStackScratch` (`X86.Verified.stackScratch`), which meets the
deterministic contract with 244 bytes of stack (`detVerified`,
`detPreparedVerified`); with the cleanup, without secret residue
(`signMessageDeterministic_scrubbed`, `preparedSignMessageDeterministic_scrubbed`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86.Scrub

open VG VG.X86 VG.X86.Scrub VG.Spec.MlDsa
open VG.Proof.MlDsa.Det (hedSig detSig ins bytesAt_zero)
open VG.Proof.MlDsa.X86.KeyGen (NoSp.spSafe)
open VG.Impl.StackScratch.X86 (withStackScratch)

/-- The postcondition of signing a message, of the bytes it reads. -/
private def SignPostD (p : Params) (sk msg ctx rnd sg sg' : List Byte) (r : BitVec 32) : Prop :=
  match formatMessage ctx msg with
  | none => r = 2 ∧ sg' = sg
  | some M' => Outcome (fun b => signInternal p b sk M' rnd) r sg'

section
variable (p : Params) (stack : Nat)

theorem detOut :
    PostOut (signMessageDeterministicContract p X86.abi stack) ((signMessageDeterministicSig p).retBits 32) :=
  postOut_of_local ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    match vs, hlen with
    | [sk, msg, ml, ctx, cl, sig, sc], _ =>
      simp only [signMessageDeterministicSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Elem.size, Nat.mul_one] at hb
      have h' : SignPostD p (Spec.Sha3.bytesAt m sk p.skLen)
          (Spec.Sha3.bytesAt m msg ((ArgWord.int X86.abi.ptrBits).ofRaw ml).toNat)
          (Spec.Sha3.bytesAt m ctx ((ArgWord.int X86.abi.ptrBits).ofRaw cl).toNat) deterministicRnd
          (Spec.Sha3.bytesAt m sig p.sigLen) (Spec.Sha3.bytesAt m₁ sig p.sigLen) r := h
      rw [← bytesAt_of (n := p.sigLen) (Nat.le_refl _) hb.2.2.2.1] at h'
      exact h'

theorem detPreparedOut :
    PostOut (preparedSignMessageDeterministicContract p X86.abi stack)
      ((preparedSignMessageDeterministicSig p).retBits 32) :=
  postOut_of_local ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    match vs, hlen with
    | [sk, msg, ml, ctx, cl, sig, sc], _ =>
      simp only [preparedSignMessageDeterministicSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Elem.size, Nat.mul_one] at hb
      have h' : SignPostD p (Spec.Sha3.bytesAt m sk p.skLen)
          (Spec.Sha3.bytesAt m msg ((ArgWord.int X86.abi.ptrBits).ofRaw ml).toNat)
          (Spec.Sha3.bytesAt m ctx ((ArgWord.int X86.abi.ptrBits).ofRaw cl).toNat) deterministicRnd
          (Spec.Sha3.bytesAt m sig p.sigLen) (Spec.Sha3.bytesAt m₁ sig p.sigLen) r := h
      rw [← bytesAt_of (n := p.sigLen) (Nat.le_refl _) hb.2.2.2.1] at h'
      exact h'

end

/-! ## The deterministic contracts can be met -/

/-- The memory of `detSatSt`: the arguments at `0x5004` (`msg` and `ctx` at
`0x2000`, `sig` at `0x6000`, `scratch` at `0x10000`). -/
def detMemS : Mem := fun a =>
  if a = 0x5009 then 0x20 else if a = 0x5011 then 0x20 else if a = 0x5019 then 0x60 else
  if a = 0x501e then 1 else 0

/-- A state satisfying the deterministic contract. -/
def detSatSt (p : Params) : State :=
  Proof.MlKem.X86.satState detMemS [⟨0, p.skLen⟩, ⟨0x2000, 0⟩, ⟨0x2000, 0⟩]
    [⟨0x6000, p.sigLen⟩, ⟨0x10000, Message.mScrLen p⟩, ⟨0x5004, 28⟩]

theorem detSat {p : Params} (hp : p ∈ Message.params) :
    ∃ s, (signMessageDeterministicContract p X86.abi 244).pre s := by
  simp only [Message.params, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact ⟨detSatSt mlDsa44, by sig_sat_check [signMessageDeterministicContract, signMessageDeterministicSig,
      X86.abi, X86.argSlots, X86.argVal, X86.argBytes, detSatSt, Proof.MlKem.X86.satState, detMemS]⟩
  · exact ⟨detSatSt mlDsa65, by sig_sat_check [signMessageDeterministicContract, signMessageDeterministicSig,
      X86.abi, X86.argSlots, X86.argVal, X86.argBytes, detSatSt, Proof.MlKem.X86.satState, detMemS]⟩
  · exact ⟨detSatSt mlDsa87, by sig_sat_check [signMessageDeterministicContract, signMessageDeterministicSig,
      X86.abi, X86.argSlots, X86.argVal, X86.argBytes, detSatSt, Proof.MlKem.X86.satState, detMemS]⟩

/-- `detMemS`, with `sk` at `0x8000`. -/
def detMemSP : Mem := fun a => if a = 0x5005 then 0x80 else detMemS a

open VG.Proof.MlDsa.X86.PreparedKey (above above_eq above_readW) in
theorem detPreparedSat {p : Params} (hp3 : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) :
    ∃ s, (preparedSignMessageDeterministicContract p X86.abi 244).pre s := by
  obtain ⟨m, hm⟩ := PreparedKey.secret_at Verify.prims_ok hp3
  have hk : PreparedSecretKey p (above detMemSP m) 0x8000 := PreparedKey.secret_congr hm fun i hi => above_eq
    (Nat.lt_of_lt_of_le hi (by rcases hp3 with rfl | rfl | rfl <;> decide))
  refine ⟨Proof.MlKem.X86.satState (above detMemSP m) [⟨0x8000, preparedSecretKeyBytes p⟩, ⟨0x2000, 0⟩,
    ⟨0x2000, 0⟩] [⟨0x6000, p.sigLen⟩, ⟨0x10000, Message.mScrLen p⟩, ⟨0x5004, 28⟩], ?_⟩
  have a0 : ∀ τ : State, τ.mem = above detMemSP m → τ.gpr .esp = 0x5000 →
      arg τ 0 = 0x8000 ∧ arg τ 1 = 0x2000 ∧ arg τ 2 = 0 ∧ arg τ 3 = 0x2000 ∧ arg τ 4 = 0 ∧ arg τ 5 = 0x6000 ∧
        arg τ 6 = 0x10000 := by
    intro τ e he
    simp only [arg, argAddr, e, he]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [above_readW]
    all_goals first | decide | kernel_rfl
  obtain ⟨b0, b1, b2, b3, b4, b5, b6⟩ := a0 (Proof.MlKem.X86.satState (above detMemSP m)
    [⟨0x8000, preparedSecretKeyBytes p⟩, ⟨0x2000, 0⟩, ⟨0x2000, 0⟩]
    [⟨0x6000, p.sigLen⟩, ⟨0x10000, Message.mScrLen p⟩, ⟨0x5004, 28⟩]) rfl rfl
  have ag : argAddr (Proof.MlKem.X86.satState (above detMemSP m) [⟨0x8000, preparedSecretKeyBytes p⟩,
    ⟨0x2000, 0⟩, ⟨0x2000, 0⟩] [⟨0x6000, p.sigLen⟩, ⟨0x10000, Message.mScrLen p⟩, ⟨0x5004, 28⟩]) 0 = 0x5004 := rfl
  sig_pre [preparedSignMessageDeterministicContract, preparedSignMessageDeterministicSig, X86.abi, X86.argSlots,
    X86.argVal, X86.argBytes]
  simp only [b0, b1, b2, b3, b4, b5, b6, ag]
  rcases hp3 with rfl | rfl | rfl
  all_goals
    and_intros
    all_goals first
      | exact hk
      | exact Region.disjoint_of_sep (by decide +kernel)
      | decide +kernel

/-! ## The deterministic functions are verified -/

theorem noEsp {c : Prog isa} (h : NoSp c) : c.allInstrs (fun i => !Taint.clobbers i .esp) = true := by
  rw [Code.allInstrs_eq]
  exact List.all_eq_true.mpr fun i hi => by simp [h i hi]

/-- `wrap`'s code writes `esp` only in its frame, if its body does not. -/
theorem wrap_nosp {c : Prog isa} (hc : NoSp c) : NoSp (Impl.MlDsa.X86.Deterministic.wrap c) :=
  NoSp.of_all (by
    simp only [Impl.MlDsa.X86.Deterministic.wrap, withStackScratch, Code.allInstrs, noEsp hc, Bool.and_true]
    decide)

/-- What `verifiedScrubbedAll` needs of `wrap`'s code, from its body's. -/
theorem wrap_side {c : Prog isa} (h : scrubFSide c [] 176 = true) :
    scrubFSide (Impl.MlDsa.X86.Deterministic.wrap c) [] 244 = true := by
  obtain ⟨hs, ht, hm, -, -⟩ := of_scrubFSide h
  refine scrubFSide_iff.mpr ⟨?_, ?_, ?_, by decide, by decide⟩
  · simp only [Impl.MlDsa.X86.Deterministic.wrap, withStackScratch, stackUse, frameBytes, Nat.zero_max]
    exact Nat.add_le_add_right hs 68
  · simpa [tablesCall, Impl.MlDsa.X86.Deterministic.wrap, withStackScratch, inames] using ht
  · simp only [Impl.MlDsa.X86.Deterministic.wrap, withStackScratch, Code.allInstrs, hm, Bool.and_true]
    decide

theorem ofRaw_le (x : BitVec 64) : ((ArgWord.int X86.abi.ptrBits).ofRaw x).toNat ≤ x.toNat := by
  simp only [ArgWord.ofRaw, BitVec.toNat_setWidth]
  exact Nat.mod_le _ _

/-- The deterministic `sign_message`, of code verified against the hedged one. -/
theorem detVerified {p : Params} {c : Prog isa} (hp : p ∈ Message.params)
    (hv : Verified X86.target c (signMessageContract p X86.abi 176)) (hc : NoSp c) (hd : stackUse c ≤ 176) :
    Verified X86.target (Impl.MlDsa.X86.Deterministic.wrap c) (signMessageDeterministicContract p X86.abi 244) := by
  obtain ⟨s, hs⟩ := detSat hp
  have hb : 8 + 4 * slots (detSig p.skLen p.sigLen (messageScratchWords p)) + 32 * Elem.size .u8 ≤ 68 ∧
      68 < 4096 ∧ 68 % 4 = 0 := ⟨by rw [Det.det_slots]; decide, by decide, by decide⟩
  refine Verified.stackScratch (sig := detSig p.skLen p.sigLen (messageScratchWords p)) (nm := "z") (e := .u8)
    (n := 32) (wa := true) (stack := 176) (bytes := 68) ?_ hb ?_ ?_ ?_ ?_ ?_ ⟨s, hs⟩ ?_
  · refine Det.verified (k := p.skLen) (L := p.sigLen) (W := messageScratchWords p) hv
      (fun vs _ _ _ hl _ _ _ => by match vs, hl with | [_, _, _, _, _, _, _], _ => trivial) ?_ ?_ ?_
    rotate_left 2
    · exact ⟨_, narrow_pre hb.1 (fun vs _ _ hl _ _ _ => by match vs, hl with | [_, _, _, _, _, _, _], _ => trivial)
        hs⟩
    · intro vs z m m' m₁ r hl hb' hz hq
      match vs, hl with
      | [sk, msg, ml, ctx, cl, sg, sc], _ =>
        simp only [detSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, Elem.size, Nat.mul_one] at hb'
        have h' : SignPostD p (Spec.Sha3.bytesAt m' sk p.skLen)
            (Spec.Sha3.bytesAt m' msg ((ArgWord.int X86.abi.ptrBits).ofRaw ml).toNat)
            (Spec.Sha3.bytesAt m' ctx ((ArgWord.int X86.abi.ptrBits).ofRaw cl).toNat) (Spec.Sha3.bytesAt m' z 32)
            (Spec.Sha3.bytesAt m' sg p.sigLen) (Spec.Sha3.bytesAt m₁ sg p.sigLen) r := hq
        rw [bytesAt_zero hz, bytesAt_of (Nat.le_refl _) hb'.1, bytesAt_of (ofRaw_le ml) hb'.2.1,
          bytesAt_of (ofRaw_le cl) hb'.2.2.1, bytesAt_of (Nat.le_refl _) hb'.2.2.2.1] at h'
        exact h'
    · intro vs z m m' hl hb' hz
      match vs, hl with
      | [sk, msg, ml, ctx, cl, sg, sc], _ =>
        simp only [detSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, Elem.size, Nat.mul_one] at hb'
        show signMessageLeak p (Spec.Sha3.bytesAt m' sk p.skLen)
            (Spec.Sha3.bytesAt m' msg ((ArgWord.int X86.abi.ptrBits).ofRaw ml).toNat)
            (Spec.Sha3.bytesAt m' ctx ((ArgWord.int X86.abi.ptrBits).ofRaw cl).toNat) (Spec.Sha3.bytesAt m' z 32) =
          signMessageLeak p (Spec.Sha3.bytesAt m sk p.skLen)
            (Spec.Sha3.bytesAt m msg ((ArgWord.int X86.abi.ptrBits).ofRaw ml).toNat)
            (Spec.Sha3.bytesAt m ctx ((ArgWord.int X86.abi.ptrBits).ofRaw cl).toNat) deterministicRnd
        rw [bytesAt_zero hz, bytesAt_of (Nat.le_refl _) hb'.1, bytesAt_of (ofRaw_le ml) hb'.2.1,
          bytesAt_of (ofRaw_le cl) hb'.2.2.1]
  · simp only [Code.allInstrs, noEsp hc, Bool.and_true]
    decide
  · simp only [stackUse, Nat.zero_max]
    exact hd
  · exact fun vs _ _ hl _ _ => by match vs, hl with | [_, _, _, _, _, _, _], _ => trivial
  · intro vs m₁ m₂ m' r hl hb' hq
    match vs, hl with
    | [sk, msg, ml, ctx, cl, sg, sc], _ =>
      simp only [detSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb'
      have h' : SignPostD p (Spec.Sha3.bytesAt m₁ sk p.skLen)
          (Spec.Sha3.bytesAt m₁ msg ((ArgWord.int X86.abi.ptrBits).ofRaw ml).toNat)
          (Spec.Sha3.bytesAt m₁ ctx ((ArgWord.int X86.abi.ptrBits).ofRaw cl).toNat) deterministicRnd
          (Spec.Sha3.bytesAt m₁ sg p.sigLen) (Spec.Sha3.bytesAt m' sg p.sigLen) r := hq
      rw [← bytesAt_of (Nat.le_refl _) hb'.1, ← bytesAt_of (ofRaw_le ml) hb'.2.1,
        ← bytesAt_of (ofRaw_le cl) hb'.2.2.1, ← bytesAt_of (Nat.le_refl _) hb'.2.2.2.1] at h'
      exact h'
  · intro vs m m₁ m₂ r hl _ hb' hq
    match vs, hl with
    | [sk, msg, ml, ctx, cl, sg, sc], _ =>
      simp only [detSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb'
      have h' : SignPostD p (Spec.Sha3.bytesAt m sk p.skLen)
          (Spec.Sha3.bytesAt m msg ((ArgWord.int X86.abi.ptrBits).ofRaw ml).toNat)
          (Spec.Sha3.bytesAt m ctx ((ArgWord.int X86.abi.ptrBits).ofRaw cl).toNat) deterministicRnd
          (Spec.Sha3.bytesAt m sg p.sigLen) (Spec.Sha3.bytesAt m₁ sg p.sigLen) r := hq
      rw [← bytesAt_of (Nat.le_refl _) hb'.2.2.2.1] at h'
      exact h'
  · intro vs m₁ m₂ hl hb'
    match vs, hl with
    | [sk, msg, ml, ctx, cl, sg, sc], _ =>
      simp only [detSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb'
      show signMessageLeak p (Spec.Sha3.bytesAt m₁ sk p.skLen)
          (Spec.Sha3.bytesAt m₁ msg ((ArgWord.int X86.abi.ptrBits).ofRaw ml).toNat)
          (Spec.Sha3.bytesAt m₁ ctx ((ArgWord.int X86.abi.ptrBits).ofRaw cl).toNat) deterministicRnd =
        signMessageLeak p (Spec.Sha3.bytesAt m₂ sk p.skLen)
          (Spec.Sha3.bytesAt m₂ msg ((ArgWord.int X86.abi.ptrBits).ofRaw ml).toNat)
          (Spec.Sha3.bytesAt m₂ ctx ((ArgWord.int X86.abi.ptrBits).ofRaw cl).toNat) deterministicRnd
      rw [bytesAt_of (Nat.le_refl _) hb'.1, bytesAt_of (ofRaw_le ml) hb'.2.1, bytesAt_of (ofRaw_le cl) hb'.2.2.1]

theorem skLen_le (p : Params) : p.skLen ≤ preparedSecretKeyBytes p := by
  simp only [preparedSecretKeyBytes]; omega_using []

/-- A prepared private key, in memory that agrees on its bytes. -/
theorem key_congr {p : Params} (hp3 : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) {m m' : Mem} {q : Addr}
    (hb : ∀ a, Region.Contains ⟨q, preparedSecretKeyBytes p⟩ a 1 → m a = m' a) (h : PreparedSecretKey p m q) :
    PreparedSecretKey p m' q := by
  have hN : preparedSecretKeyBytes p < 2 ^ 32 := by rcases hp3 with rfl | rfl | rfl <;> decide
  exact PreparedKey.secret_congr h fun i hi =>
    (hb _ (Offset.contains_base _ (by omega_using [hi]) (by omega_using [hi, hN]))).symm

/-- The deterministic `sign_message_prepared`, of code verified against the hedged one. -/
theorem detPreparedVerified {p : Params} {c : Prog isa} (hp3 : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87)
    (hv : Verified X86.target c (preparedSignMessageContract p X86.abi 176)) (hc : NoSp c) (hd : stackUse c ≤ 176) :
    Verified X86.target (Impl.MlDsa.X86.Deterministic.wrap c) (preparedSignMessageDeterministicContract p X86.abi 244) := by
  obtain ⟨s, hs⟩ := detPreparedSat hp3
  have hkl := skLen_le p
  have hcg := @key_congr p hp3
  have hb : 8 + 4 * slots (detSig (preparedSecretKeyBytes p) p.sigLen (messageScratchWords p)) + 32 * Elem.size .u8 ≤ 68 ∧
      68 < 4096 ∧ 68 % 4 = 0 := ⟨by rw [Det.det_slots]; decide, by decide, by decide⟩
  refine Verified.stackScratch (sig := detSig (preparedSecretKeyBytes p) p.sigLen (messageScratchWords p)) (nm := "z") (e := .u8)
    (n := 32) (wa := true) (stack := 176) (bytes := 68) ?_ hb ?_ ?_ ?_ ?_ ?_ ⟨s, hs⟩ ?_
  · refine Det.verified (k := preparedSecretKeyBytes p) (L := p.sigLen) (W := messageScratchWords p) hv
      (fun vs _ _ _ hl hb' _ h => by
        match vs, hl with
        | [_, _, _, _, _, _, _], _ =>
          simp only [detSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
            forall_eq, Elem.size, Nat.mul_one] at hb'
          exact hcg hb'.1 h) ?_ ?_ ?_
    rotate_left 2
    · exact ⟨_, narrow_pre hb.1 (fun vs _ _ hl hb' _ h => by
        match vs, hl with
        | [_, _, _, _, _, _, _], _ =>
          simp only [detSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
            forall_eq, Elem.size, Nat.mul_one] at hb'
          exact hcg hb'.1 h) hs⟩
    · intro vs z m m' m₁ r hl hb' hz hq
      match vs, hl with
      | [sk, msg, ml, ctx, cl, sg, sc], _ =>
        simp only [detSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, Elem.size, Nat.mul_one] at hb'
        have h' : SignPostD p (Spec.Sha3.bytesAt m' sk p.skLen)
            (Spec.Sha3.bytesAt m' msg ((ArgWord.int X86.abi.ptrBits).ofRaw ml).toNat)
            (Spec.Sha3.bytesAt m' ctx ((ArgWord.int X86.abi.ptrBits).ofRaw cl).toNat) (Spec.Sha3.bytesAt m' z 32)
            (Spec.Sha3.bytesAt m' sg p.sigLen) (Spec.Sha3.bytesAt m₁ sg p.sigLen) r := hq
        rw [bytesAt_zero hz, bytesAt_of hkl hb'.1, bytesAt_of (ofRaw_le ml) hb'.2.1,
          bytesAt_of (ofRaw_le cl) hb'.2.2.1, bytesAt_of (Nat.le_refl _) hb'.2.2.2.1] at h'
        exact h'
    · intro vs z m m' hl hb' hz
      match vs, hl with
      | [sk, msg, ml, ctx, cl, sg, sc], _ =>
        simp only [detSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, Elem.size, Nat.mul_one] at hb'
        show signMessageLeak p (Spec.Sha3.bytesAt m' sk p.skLen)
            (Spec.Sha3.bytesAt m' msg ((ArgWord.int X86.abi.ptrBits).ofRaw ml).toNat)
            (Spec.Sha3.bytesAt m' ctx ((ArgWord.int X86.abi.ptrBits).ofRaw cl).toNat) (Spec.Sha3.bytesAt m' z 32) =
          signMessageLeak p (Spec.Sha3.bytesAt m sk p.skLen)
            (Spec.Sha3.bytesAt m msg ((ArgWord.int X86.abi.ptrBits).ofRaw ml).toNat)
            (Spec.Sha3.bytesAt m ctx ((ArgWord.int X86.abi.ptrBits).ofRaw cl).toNat) deterministicRnd
        rw [bytesAt_zero hz, bytesAt_of hkl hb'.1, bytesAt_of (ofRaw_le ml) hb'.2.1,
          bytesAt_of (ofRaw_le cl) hb'.2.2.1]
  · simp only [Code.allInstrs, noEsp hc, Bool.and_true]
    decide
  · simp only [stackUse, Nat.zero_max]
    exact hd
  · exact fun vs _ _ hl hb' h => by
      match vs, hl with
      | [_, _, _, _, _, _, _], _ =>
        simp only [detSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, Elem.size, Nat.mul_one] at hb'
        exact hcg hb'.1 h
  · intro vs m₁ m₂ m' r hl hb' hq
    match vs, hl with
    | [sk, msg, ml, ctx, cl, sg, sc], _ =>
      simp only [detSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb'
      have h' : SignPostD p (Spec.Sha3.bytesAt m₁ sk p.skLen)
          (Spec.Sha3.bytesAt m₁ msg ((ArgWord.int X86.abi.ptrBits).ofRaw ml).toNat)
          (Spec.Sha3.bytesAt m₁ ctx ((ArgWord.int X86.abi.ptrBits).ofRaw cl).toNat) deterministicRnd
          (Spec.Sha3.bytesAt m₁ sg p.sigLen) (Spec.Sha3.bytesAt m' sg p.sigLen) r := hq
      rw [← bytesAt_of hkl hb'.1, ← bytesAt_of (ofRaw_le ml) hb'.2.1,
        ← bytesAt_of (ofRaw_le cl) hb'.2.2.1, ← bytesAt_of (Nat.le_refl _) hb'.2.2.2.1] at h'
      exact h'
  · intro vs m m₁ m₂ r hl _ hb' hq
    match vs, hl with
    | [sk, msg, ml, ctx, cl, sg, sc], _ =>
      simp only [detSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb'
      have h' : SignPostD p (Spec.Sha3.bytesAt m sk p.skLen)
          (Spec.Sha3.bytesAt m msg ((ArgWord.int X86.abi.ptrBits).ofRaw ml).toNat)
          (Spec.Sha3.bytesAt m ctx ((ArgWord.int X86.abi.ptrBits).ofRaw cl).toNat) deterministicRnd
          (Spec.Sha3.bytesAt m sg p.sigLen) (Spec.Sha3.bytesAt m₁ sg p.sigLen) r := hq
      rw [← bytesAt_of (Nat.le_refl _) hb'.2.2.2.1] at h'
      exact h'
  · intro vs m₁ m₂ hl hb'
    match vs, hl with
    | [sk, msg, ml, ctx, cl, sg, sc], _ =>
      simp only [detSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb'
      show signMessageLeak p (Spec.Sha3.bytesAt m₁ sk p.skLen)
          (Spec.Sha3.bytesAt m₁ msg ((ArgWord.int X86.abi.ptrBits).ofRaw ml).toNat)
          (Spec.Sha3.bytesAt m₁ ctx ((ArgWord.int X86.abi.ptrBits).ofRaw cl).toNat) deterministicRnd =
        signMessageLeak p (Spec.Sha3.bytesAt m₂ sk p.skLen)
          (Spec.Sha3.bytesAt m₂ msg ((ArgWord.int X86.abi.ptrBits).ofRaw ml).toNat)
          (Spec.Sha3.bytesAt m₂ ctx ((ArgWord.int X86.abi.ptrBits).ofRaw cl).toNat) deterministicRnd
      rw [bytesAt_of hkl hb'.1, bytesAt_of (ofRaw_le ml) hb'.2.1, bytesAt_of (ofRaw_le cl) hb'.2.2.1]

/-! ## Without secret residue -/

section
variable {p : Params} {module : String} (h : Inst p module)
include h

/-- `vg_<module>_sign_message_deterministic`. -/
theorem signMessageDeterministic_scrubbed (name : String) :
    VerifiedScrubbed X86.target (Impl.MlDsa.X86.Deterministic.signMessage p module)
      (signMessageDeterministicContract p X86.abi 244) 32 :=
  verifiedScrubbedAll (api := signMessageDeterministicApi p module name)
    { code := Impl.MlDsa.X86.Deterministic.wrap (Impl.MlDsa.X86.Message.signMessage
        (Impl.MlDsa.X86.Sign.entryName module) (Impl.MlDsa.X86.Sign.signOf p module) p)
      verified := detVerified (Inst.mem h) (signMessage_verified h) (Message.signMessage_nosp p (signFn h).nosp)
        (of_scrubFSide (signMessage_side h)).1
      spSafe := NoSp.spSafe (wrap_nosp (Message.signMessage_nosp p (signFn h).nosp)) }
    (by exact detOut p _) (wrap_side (signMessage_side h))

/-- `vg_<module>_sign_message_prepared_deterministic`. -/
theorem preparedSignMessageDeterministic_scrubbed (name : String) :
    VerifiedScrubbed X86.target (Impl.MlDsa.X86.Deterministic.preparedSignMessage p module)
      (preparedSignMessageDeterministicContract p X86.abi 244) 32 :=
  verifiedScrubbedAll (api := preparedSignMessageDeterministicApi p module name)
    { code := Impl.MlDsa.X86.Deterministic.wrap (Impl.MlDsa.X86.Message.signMessage
        (Impl.MlDsa.X86.Sign.preparedEntryName module) (Impl.MlDsa.X86.Sign.signPreparedOf p module) p)
      verified := detPreparedVerified h.params (preparedSignMessage_verified h)
        (Message.signMessage_nosp p (signPreparedFn h).nosp) (of_scrubFSide (preparedSignMessage_side h)).1
      spSafe := NoSp.spSafe (wrap_nosp (Message.signMessage_nosp p (signPreparedFn h).nosp)) }
    (by exact detPreparedOut p _) (wrap_side (preparedSignMessage_side h))

theorem signMessageDeterministic_spSafe :
    (Impl.MlDsa.X86.Deterministic.signMessage p module).all (fun i => !isa.writesSp i) = true :=
  scrubAll_spSafe (NoSp.spSafe (wrap_nosp (Message.signMessage_nosp p (signFn h).nosp)))

theorem preparedSignMessageDeterministic_spSafe :
    (Impl.MlDsa.X86.Deterministic.preparedSignMessage p module).all (fun i => !isa.writesSp i) = true :=
  scrubAll_spSafe (NoSp.spSafe (wrap_nosp (Message.signMessage_nosp p (signPreparedFn h).nosp)))

end

end VG.Proof.MlDsa.X86.Scrub
