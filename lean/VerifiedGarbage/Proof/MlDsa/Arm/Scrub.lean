module

public import VerifiedGarbage.Proof.Framework.Arm.ScrubProved
public import VerifiedGarbage.Impl.MlDsa.Arm.Fn
public import VerifiedGarbage.Proof.MlDsa.Arm.KeyGen.Inst
public import VerifiedGarbage.Proof.MlDsa.Arm.PkTr
public import VerifiedGarbage.Proof.MlDsa.Arm.PreparedKey.Verified
public import VerifiedGarbage.Proof.MlDsa.Arm.Sign.Verified
public import VerifiedGarbage.Proof.MlDsa.Arm.Verify.Verified
public import VerifiedGarbage.Proof.MlDsa.Arm.Message.Verified
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.Arm.CallFwd
import VerifiedGarbage.Proof.MlDsa.MessageLocal
import VerifiedGarbage.Proof.Framework.PublicOut
import VerifiedGarbage.Proof.Framework.Sig
meta import VerifiedGarbage.Proof.Framework.Arm.ScrubProved
meta import VerifiedGarbage.Impl.MlDsa.Arm.Fn
meta import VerifiedGarbage.Proof.MlDsa.Arm.KeyGen.Inst
meta import VerifiedGarbage.Proof.MlDsa.Arm.PkTr
meta import VerifiedGarbage.Proof.MlDsa.Arm.PreparedKey.Verified
meta import VerifiedGarbage.Proof.MlDsa.Arm.Sign.Verified
meta import VerifiedGarbage.Proof.MlDsa.Arm.Verify.Verified
meta import VerifiedGarbage.Proof.MlDsa.Arm.Message.Verified
meta import VerifiedGarbage.Proof.Framework.AddrArith
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.Lit

/-!
# ML-DSA's functions on ARMv7, as emitted

ML-DSA's public functions keep secrets in the frames of the functions they
call, and none makes an indirect call. Each is emitted with its cleanup
(`Impl.MlDsa.Arm.Fn`, `Impl.Scrub.Arm.scrubAll`): a wipe of the stack its
contract reserves, and instructions that set the registers a callee may
change, but the result, and the flags to constants. Their postconditions
read the memory on return only within their outputs, and those of
verification not at all (`Arm.Scrub.PostOut`), and their code uses at most
the stack their contracts reserve and makes no indirect call (`CodeOk`):
`Fn` below has the theorem of each (`Arm.Scrub.verifiedScrubbedAll`), which its
registration binds.

The wipe is a frame of the model, of a multiple of 8 bytes, so each contract
reserves one:

* `pk_tr`: 8 bytes, which its sponge uses.
* Key generation: 40, and the preparations of keys: 48, which their proofs
  are stated with.
* `sign` and `sign_prepared`: 48, and `verify` and `verify_prepared`: 56.
  Their proofs are with the 44 and 52 bytes the message functions call them
  with, and hold with more (`Arm.Scrub.Verified.stack_le`).
* The message functions: 56, for the 52 their proofs are with.

The message functions call the functions on `μ` (`vg_mldsa*_sign`, …) as
they are verified, without the wipe, under names of their own
(`Impl.MlDsa.Arm.Fn.signEntryName`, …), which the emitter writes as internal
functions: their own wipe covers the frames of those calls.
-/

@[expose] public section

namespace VG.Proof.MlDsa.Arm.Scrub

open VG VG.Arm VG.Arm.Scrub VG.Arm.FrameStack VG.Spec.MlDsa
open VG.Impl.MlDsa (KeyForm KeyKind)
open VG.Impl.MlDsa.Arm.Message (signMessage verifyMessageCached muHash)

/-! ## The postconditions -/

/-- The `n` bytes at `q` read the memory only within a region at `q` of at
least `n` bytes. -/
theorem ofRaw_le (x : BitVec 64) : ((ArgWord.int Arm.abi.ptrBits).ofRaw x).toNat ≤ x.toNat := by
  simp only [ArgWord.ofRaw, BitVec.toNat_setWidth]
  exact Nat.mod_le _ _

theorem bytesAt_of {m₁ m₂ : Mem} {q : Addr} {N n : Nat} (hn : n ≤ N)
    (h : ∀ a, Region.Contains ⟨q, N⟩ a 1 → m₁ a = m₂ a) :
    Spec.Sha3.bytesAt m₂ q n = Spec.Sha3.bytesAt m₁ q n := by
  simp only [Spec.Sha3.bytesAt]
  refine List.map_congr_left fun i hi => (h _ ?_).symm
  have hi := List.mem_range.mp hi
  simp only [Region.Contains, Offset.add_sub_cancel_left, BitVec.toNat_ofNat]
  have := Nat.mod_le i (2 ^ 64)
  omega_using [hn, hi]

section
variable (p : Params) (stack : Nat)

theorem keyGenOut : PostOut (keyGenContract p Arm.abi stack) ((keyGenSig p).retBits 32) :=
  postOut_of_local ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    match vs, hlen with
    | [seed, pk, sk, sc], _ =>
      simp only [keyGenSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      show Outcome _ r (Spec.Sha3.bytesAt m₂ pk p.pkLen, Spec.Sha3.bytesAt m₂ sk p.skLen)
      rw [bytesAt_of (Nat.le_refl _) hb.2.1, bytesAt_of (Nat.le_refl _) hb.2.2.1]
      exact h

theorem pkTrOut : PostOut (pkTrContract p Arm.abi stack) ((pkTrSig p).retBits 32) :=
  postOut_of_local ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    match vs, hlen with
    | [pk, tr, sc], _ =>
      simp only [pkTrSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      show Spec.Sha3.bytesAt m₂ tr 64 = _
      rw [bytesAt_of (Nat.le_refl _) hb.2.1]
      exact h

theorem signOut : PostOut (signContract p Arm.abi stack) ((signSig p).retBits 32) :=
  postOut_of_local ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    match vs, hlen with
    | [sk, mu, rnd, sig, sc], _ =>
      simp only [signSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      show Outcome _ r (Spec.Sha3.bytesAt m₂ sig p.sigLen)
      rw [bytesAt_of (Nat.le_refl _) hb.2.2.2.1]
      exact h

theorem preparedSignOut :
    PostOut (Spec.MlDsa.matrixSignContract p Arm.abi stack) ((Spec.MlDsa.matrixSignSig p).retBits 32) :=
  postOut_of_local ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    match vs, hlen with
    | [sk, mu, rnd, sig, sc], _ =>
      simp only [Spec.MlDsa.matrixSignSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      show Outcome _ r (Spec.Sha3.bytesAt m₂ sig p.sigLen)
      rw [bytesAt_of (Nat.le_refl _) hb.2.2.2.1]
      exact h

theorem signMessageOut : PostOut (signMessageContract p Arm.abi stack) ((signMessageSig p).retBits 32) :=
  postOut_of_local ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    match vs, hlen with
    | [sk, msg, ml, ctx, cl, rnd, sig, sc], _ =>
      simp only [signMessageSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      have e := bytesAt_of (n := p.sigLen) (Nat.le_refl _) hb.2.2.2.2.1
      show match formatMessage (Spec.Sha3.bytesAt m ctx ((ArgWord.int Arm.abi.ptrBits).ofRaw cl).toNat)
          (Spec.Sha3.bytesAt m msg ((ArgWord.int Arm.abi.ptrBits).ofRaw ml).toNat) with
        | none => r = 2 ∧ Spec.Sha3.bytesAt m₂ sig p.sigLen = Spec.Sha3.bytesAt m sig p.sigLen
        | some M' => Outcome (fun b => signInternal p b (Spec.Sha3.bytesAt m sk p.skLen) M'
            (Spec.Sha3.bytesAt m rnd 32)) r (Spec.Sha3.bytesAt m₂ sig p.sigLen)
      rw [e]
      exact h

theorem preparedSignMessageOut :
    PostOut (matrixSignMessageContract p Arm.abi stack) ((matrixSignMessageSig p).retBits 32) :=
  postOut_of_local ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    match vs, hlen with
    | [sk, msg, ml, ctx, cl, rnd, sig, sc], _ =>
      simp only [matrixSignMessageSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      have e := bytesAt_of (n := p.sigLen) (Nat.le_refl _) hb.2.2.2.2.1
      show match formatMessage (Spec.Sha3.bytesAt m ctx ((ArgWord.int Arm.abi.ptrBits).ofRaw cl).toNat)
          (Spec.Sha3.bytesAt m msg ((ArgWord.int Arm.abi.ptrBits).ofRaw ml).toNat) with
        | none => r = 2 ∧ Spec.Sha3.bytesAt m₂ sig p.sigLen = Spec.Sha3.bytesAt m sig p.sigLen
        | some M' => Outcome (fun b => signInternal p b (Spec.Sha3.bytesAt m sk p.skLen) M'
            (Spec.Sha3.bytesAt m rnd 32)) r (Spec.Sha3.bytesAt m₂ sig p.sigLen)
      rw [e]
      exact h

theorem verifyOut : PostOut (verifyContract p Arm.abi stack) ((verifySig p).retBits 32) :=
  postOut_of_local ScrubAbi.plain fun vs m m₁ m₂ r hlen _ h => by
    match vs, hlen with
    | [_, _, _, _], _ => exact h

theorem preparedVerifyOut :
    PostOut (Spec.MlDsa.matrixVerifyContract p Arm.abi stack) ((Spec.MlDsa.matrixVerifySig p).retBits 32) :=
  postOut_of_local ScrubAbi.plain fun vs m m₁ m₂ r hlen _ h => by
    match vs, hlen with
    | [_, _, _, _], _ => exact h

theorem verifyMessageCachedOut :
    PostOut (verifyMessageCachedContract p Arm.abi stack) ((verifyMessageCachedSig p).retBits 32) :=
  postOut_of_local ScrubAbi.plain fun vs m m₁ m₂ r hlen _ h => by
    match vs, hlen with
    | [_, _, _, _, _, _, _, _], _ => exact h

theorem preparedVerifyMessageOut :
    PostOut (matrixVerifyMessageContract p Arm.abi stack) ((matrixVerifyMessageSig p).retBits 32) :=
  postOut_of_local ScrubAbi.plain fun vs m m₁ m₂ r hlen _ h => by
    match vs, hlen with
    | [_, _, _, _, _, _, _, _], _ => exact h

end

/-! ### Matrix keys -/

variable {p : Params}

theorem key_lt (h3 : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) (k : KeyKind) : Prepare.keyB p k < 2 ^ 64 := by
  rcases h3 with rfl | rfl | rfl <;> cases k <;> decide

/-- A prepared key, in memories that agree on its bytes. -/
theorem prepared_agree {k : KeyKind} {key : List Byte} {m₁ m₂ : Mem} {q : Addr} (hN : Prepare.keyB p k < 2 ^ 64)
    (h : ∀ a, Region.Contains ⟨q, Prepare.keyB p k⟩ a 1 → m₁ a = m₂ a) (hp : Prepare.Prepared p k key m₁ q) :
    Prepare.Prepared p k key m₂ q :=
  hp.congr fun i hi => (h _ (Offset.contains_base _ (by omega_using [hi]) (by omega_using [hN, hi]))).symm

theorem preparePublicOut (h3 : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) (stack : Nat) :
    PostOut (Prepare.publicContract p Arm.abi stack) ((preparePublicKeyMatrixSig p).retBits 32) :=
  postOut_of_local ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    match vs, hlen with
    | [pk, prep, sc], _ =>
      simp only [preparePublicKeyMatrixSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      exact prepared_agree (key_lt h3 .verifying) hb.2.1 h

theorem prepareSecretOut (h3 : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) (stack : Nat) :
    PostOut (Prepare.secretContract p Arm.abi stack) ((prepareSecretKeyMatrixSig p).retBits 32) :=
  postOut_of_local ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    match vs, hlen with
    | [sk, prep, sc], _ =>
      simp only [prepareSecretKeyMatrixSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      exact prepared_agree (key_lt h3 .signing) hb.2.1 h

/-! ## The code: its frames, and no indirect call -/

theorem frameOk_8 : FrameOk 8 := by decide
theorem frameOk_40 : FrameOk 40 := by decide
theorem frameOk_48 : FrameOk 48 := by decide
theorem frameOk_56 : FrameOk 56 := by decide

section
variable (h3 : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87)
include h3

theorem mem_params : p ∈ Message.params := by
  simp only [Message.params, List.mem_cons, List.not_mem_nil, or_false]; exact h3

theorem prep_params : p ∈ PreparedKey.params := by
  simp only [PreparedKey.params, List.mem_cons, List.not_mem_nil, or_false]; exact h3

theorem keyGen_code : CodeOk (Impl.MlDsa.Arm.KeyGen.keyGen Impl.MlDsa.Arm.KeyGen.prims p) 40 := by
  rcases h3 with rfl | rfl | rfl <;> lit_decide

theorem pkTr_code : CodeOk (Impl.MlDsa.Arm.PkTr.pkTr p) 8 := by
  rcases h3 with rfl | rfl | rfl <;> lit_decide

theorem prepare_code (k : KeyKind) : CodeOk (Impl.MlDsa.Arm.PreparedKey.prepare Sign.prims p k) 48 := by
  rcases h3 with rfl | rfl | rfl <;> cases k <;> lit_decide

theorem signEntry_code : CodeOk (Impl.MlDsa.Arm.Sign.sign Sign.prims p) 44 := by
  rcases h3 with rfl | rfl | rfl <;> lit_decide

theorem signPreparedEntry_code : CodeOk (Impl.MlDsa.Arm.Sign.signPrepared Sign.prims p) 44 := by
  rcases h3 with rfl | rfl | rfl <;> lit_decide

theorem verifyEntry_code (kf : KeyForm) :
    CodeOk (Impl.MlDsa.Arm.Verify.verifyEntry Impl.MlDsa.Arm.Verify.prims p kf) 52 := by
  rcases h3 with rfl | rfl | rfl <;> cases kf <;> lit_decide

end

/-- `sign_message`'s frames are those of its sponge and its callee's below a
frame of 8 bytes, and it makes no indirect call if its callee makes none. -/
theorem signMessage_code {n : String} {c : Prog isa} {kf : Impl.MlDsa.KeyForm} (p : Params) (hc : CodeOk c 44) :
    CodeOk (signMessage n c p kf) 56 := by
  obtain hm : armStack (muHash (.slotOff Impl.MlDsa.Arm.Message.fKey 64)) ≤ 56 ∧
      noIcall (muHash (.slotOff Impl.MlDsa.Arm.Message.fKey 64)) = true := by lit_decide
  simp only [CodeOk, signMessage, Impl.MlDsa.Arm.Message.top, armStack, noIcall, hm.2, hc.2, Bool.and_self,
    List.length_cons, List.length_nil, Nat.zero_max, Nat.max_zero, and_true]
  omega_using [hm.1, hc.1]

/-- `callFwd`'s frames are its own and its callee's. -/
theorem fwd_code {n : String} {c : Prog isa} (hc : CodeOk c 56) : CodeOk (Impl.CallFwd.Arm.callFwd 4 n c) 88 :=
  ⟨by rw [armStack_callFwd]; exact Nat.add_le_add_right (Nat.add_le_add_right hc.1 _) _,
    by simp only [Impl.CallFwd.Arm.callFwd, noIcall, hc.2, Bool.and_self]⟩

/-- `verify_message_cached`'s frames are those of its sponge and its callee's,
and it makes no indirect call if its callee makes none. -/
theorem verifyMessageCached_code {n : String} {c : Prog isa} {kf : Impl.MlDsa.KeyForm} (p : Params) (hc : CodeOk c 52) :
    CodeOk (verifyMessageCached n c p kf) 56 := by
  obtain hm : armStack (muHash (.slot Impl.MlDsa.Arm.Message.fRnd)) ≤ 56 ∧
      noIcall (muHash (.slot Impl.MlDsa.Arm.Message.fRnd)) = true := by lit_decide
  simp only [CodeOk, verifyMessageCached, Impl.MlDsa.Arm.Message.top, armStack, noIcall, hm.2, hc.2, Bool.and_self,
    Nat.zero_max, Nat.max_zero, and_true]
  omega_using [hm.1, hc.1]

section
variable (h3 : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87)
include h3

theorem signFn : Message.SignFn p .encoded (Impl.MlDsa.Arm.Sign.sign Sign.prims p) := by
  rcases h3 with rfl | rfl | rfl
  exacts [Message.sign44Fn, Message.sign65Fn, Message.sign87Fn]

theorem verifyFn : Message.VerifyFn p .encoded (Impl.MlDsa.Arm.Verify.verify Impl.MlDsa.Arm.Verify.prims p) := by
  rcases h3 with rfl | rfl | rfl
  exacts [Message.verify44Fn, Message.verify65Fn, Message.verify87Fn]

/-! ## With a frame size of the model -/

theorem sign_verified :
    Verified Arm.target (Impl.MlDsa.Arm.Sign.sign Sign.prims p) (signContract p Arm.abi 48) :=
  Verified.stack_le (by decide) (Sign.sign_verified h3) (Sign.sign_sat h3)

theorem signPrepared_verified :
    Verified Arm.target (Impl.MlDsa.Arm.Sign.signPrepared Sign.prims p) (Spec.MlDsa.matrixSignContract p Arm.abi 48) :=
  Verified.stack_le (by decide) (Message.externalSign_verified (mem_params h3)) (Message.externalSign_sat (mem_params h3))

theorem verify_verified :
    Verified Arm.target (Impl.MlDsa.Arm.Verify.verify Impl.MlDsa.Arm.Verify.prims p) (verifyContract p Arm.abi 56) :=
  Verified.stack_le (by decide) (Verify.verify_verified h3) (Verify.verify_sat h3)

theorem verifyPrepared_verified :
    Verified Arm.target (Impl.MlDsa.Arm.Verify.verifyPrepared Impl.MlDsa.Arm.Verify.prims p)
      (Spec.MlDsa.matrixVerifyContract p Arm.abi 56) :=
  Verified.stack_le (by decide) (Message.externalVerify_verified (mem_params h3))
    (Message.externalVerify_sat (mem_params h3))

theorem signMessage_verified (n : String) :
    Verified Arm.target (signMessage n (Impl.MlDsa.Arm.Sign.sign Sign.prims p) p) (signMessageContract p Arm.abi 56) :=
  Verified.stack_le (by decide) (Message.signMessage_verified (signFn h3) (mem_params h3))
    (Message.signMessage_sat (mem_params h3))

theorem preparedSignMessage_verified (n : String) :
    Verified Arm.target (signMessage n (Impl.MlDsa.Arm.Sign.signPrepared Sign.prims p) p .matrix)
      (matrixSignMessageContract p Arm.abi 56) :=
  Verified.stack_le (by decide) (Message.preparedSignMessage_verified (Message.signPreparedFn h3) (mem_params h3))
    (Message.preparedSignMessage_sat (mem_params h3))

/-- `signSat` meets `signMessageContract`'s precondition with 88 bytes of stack. -/
theorem signMessage_sat88 : ∃ s, (signMessageContract p Arm.abi 88).pre s := by
  rcases h3 with rfl | rfl | rfl
  · sig_implies_sat [signMessageContract, signMessageSig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val]
      [Message.signSat] using Message.signSat mlDsa44
  · sig_implies_sat [signMessageContract, signMessageSig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val]
      [Message.signSat] using Message.signSat mlDsa65
  · sig_implies_sat [signMessageContract, signMessageSig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val]
      [Message.signSat] using Message.signSat mlDsa87

/-- `preparedSignSat` meets `matrixSignMessageContract`'s precondition with 88 bytes of stack. -/
theorem preparedSignMessage_sat88 : ∃ s, (matrixSignMessageContract p Arm.abi 88).pre s := by
  let m : Mem := Message.secretM p
  have hk' : SecretHolds p .matrix (Message.preparedSignSat p m).mem 0x200000 :=
    SecretHolds.congr (Message.key_bytes (by rcases h3 with rfl | rfl | rfl <;> decide)) 
      (Message.zero_secret (by simpa only [Message.params, List.mem_cons, List.not_mem_nil, or_false] using h3))
  have a0 := Message.preparedSignSat_arg (p := p) (m := m) (i := 0) (by decide)
  have a1 := Message.preparedSignSat_arg (p := p) (m := m) (i := 1) (by decide)
  have a2 := Message.preparedSignSat_arg (p := p) (m := m) (i := 2) (by decide)
  have a3 := Message.preparedSignSat_arg (p := p) (m := m) (i := 3) (by decide)
  have sa : stackArgAddr (Message.preparedSignSat p m) 0 = stackArgAddr (Message.preparedSignSat p (fun _ => 0)) 0 :=
    rfl
  refine ⟨Message.preparedSignSat p m, ?_⟩
  rcases h3 with rfl | rfl | rfl <;>
    sig_pre [matrixSignMessageContract, matrixSignMessageSig, Arm.abi, Arm.argRegs, Arm.reduceClassify,
      Arm.Loc.val] <;> simp only [a0, a1, a2, a3, sa] <;> sig_and_intros
  all_goals first
    | exact hk'
    | rfl
    | decide
    | exact Region.disjoint_of_sep (by decide)

open VG.Proof.MlDsa.MessageLocal (post_entry post_out leak_local) in
/-- The code of signing a message, verified with 56 bytes of stack, called
with its arguments (`callFwd`), as the hedged function calls it: verified
with 88. -/
theorem msgFwd_verified {c : Prog isa} (hv : Verified Arm.target c (signMessageContract p Arm.abi 56))
    (hd : armStack c ≤ 56) (name : String) :
    Verified Arm.target (Impl.CallFwd.Arm.callFwd 4 name c) (signMessageContract p Arm.abi 88) :=
  Verified.callFwd (sig := signMessageSig p) (k := 4) hv rfl rfl rfl (by decide) hd
    (fun vs _ _ hl _ _ => by
      match vs, hl with
      | [_, _, _, _, _, _, _, _], _ => trivial)
    (fun vs m₁ m₂ m' r hl hb h => by
      match vs, hl with
      | [sk, msg, ml, ctx, cl, rnd, sig, sc], _ =>
        simp only [signMessageSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, Elem.size, Nat.mul_one] at hb
        exact post_entry p (bytesAt_of (Nat.le_refl _) hb.1) (bytesAt_of (ofRaw_le ml) hb.2.1)
          (bytesAt_of (ofRaw_le cl) hb.2.2.1) (bytesAt_of (Nat.le_refl _) hb.2.2.2.1)
          (bytesAt_of (Nat.le_refl _) hb.2.2.2.2.1) h)
    (fun vs m m₁ m₂ r hl hb h => by
      match vs, hl with
      | [sk, msg, ml, ctx, cl, rnd, sig, sc], _ =>
        simp only [signMessageSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, Elem.size, Nat.mul_one] at hb
        exact post_out p (bytesAt_of (Nat.le_refl _) hb.2.2.2.2.1) h)
    (signMessage_sat88 h3)
    (fun vs m₁ m₂ hl hb => by
      match vs, hl with
      | [sk, msg, ml, ctx, cl, rnd, sig, sc], _ =>
        simp only [signMessageSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, Elem.size, Nat.mul_one] at hb
        exact leak_local p (bytesAt_of (Nat.le_refl _) hb.1) (bytesAt_of (ofRaw_le ml) hb.2.1)
          (bytesAt_of (ofRaw_le cl) hb.2.2.1) (bytesAt_of (Nat.le_refl _) hb.2.2.2.1))

open VG.Proof.MlDsa.MessageLocal (post_entry post_out leak_local) in
/-- `msgFwd_verified`, with a matrix key. -/
theorem msgFwdPrepared_verified {c : Prog isa}
    (hv : Verified Arm.target c (matrixSignMessageContract p Arm.abi 56)) (hd : armStack c ≤ 56) (name : String) :
    Verified Arm.target (Impl.CallFwd.Arm.callFwd 4 name c) (matrixSignMessageContract p Arm.abi 88) := by
  have hkl : p.skLen ≤ matrixKeyBytes p p.skLen := len_le_size p p.skLen .matrix
  exact Verified.callFwd (sig := matrixSignMessageSig p) (k := 4) hv rfl rfl rfl (by decide) hd
    (fun vs m₁ m₂ hl hb h => by
      match vs, hl with
      | [sk, msg, ml, ctx, cl, rnd, sig, sc], _ =>
        simp only [matrixSignMessageSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, Elem.size, Nat.mul_one] at hb
        exact SecretHolds.congr (p := p) (k := .matrix) (m := m₁) (m' := m₂) (key := sk) (bytesAt_of (Nat.le_refl _) hb.1) h)
    (fun vs m₁ m₂ m' r hl hb h => by
      match vs, hl with
      | [sk, msg, ml, ctx, cl, rnd, sig, sc], _ =>
        simp only [matrixSignMessageSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, Elem.size, Nat.mul_one] at hb
        exact post_entry p (bytesAt_of hkl hb.1) (bytesAt_of (ofRaw_le ml) hb.2.1)
          (bytesAt_of (ofRaw_le cl) hb.2.2.1) (bytesAt_of (Nat.le_refl _) hb.2.2.2.1)
          (bytesAt_of (Nat.le_refl _) hb.2.2.2.2.1) h)
    (fun vs m m₁ m₂ r hl hb h => by
      match vs, hl with
      | [sk, msg, ml, ctx, cl, rnd, sig, sc], _ =>
        simp only [matrixSignMessageSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, Elem.size, Nat.mul_one] at hb
        exact post_out p (bytesAt_of (Nat.le_refl _) hb.2.2.2.2.1) h)
    (preparedSignMessage_sat88 h3)
    (fun vs m₁ m₂ hl hb => by
      match vs, hl with
      | [sk, msg, ml, ctx, cl, rnd, sig, sc], _ =>
        simp only [matrixSignMessageSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, Elem.size, Nat.mul_one] at hb
        exact matrixLeak_congr (p := p) (len := p.skLen) (bytesAt_of (Nat.le_refl _) hb.1)
          (leak_local p (bytesAt_of hkl hb.1) (bytesAt_of (ofRaw_le ml) hb.2.1)
            (bytesAt_of (ofRaw_le cl) hb.2.2.1) (bytesAt_of (Nat.le_refl _) hb.2.2.2.1)))

theorem verifyMessageCached_verified (n : String) :
    Verified Arm.target (verifyMessageCached n (Impl.MlDsa.Arm.Verify.verify Impl.MlDsa.Arm.Verify.prims p) p)
      (verifyMessageCachedContract p Arm.abi 56) :=
  Verified.stack_le (by decide) (Message.verifyMessageCached_verified (verifyFn h3) (mem_params h3))
    (Message.verifyMessageCached_sat (mem_params h3))

theorem preparedVerifyMessage_verified (n : String) :
    Verified Arm.target (verifyMessageCached n (Impl.MlDsa.Arm.Verify.verifyPrepared Impl.MlDsa.Arm.Verify.prims p) p .matrix)
      (matrixVerifyMessageContract p Arm.abi 56) :=
  Verified.stack_le (by decide) (Message.preparedVerifyMessage_verified (Message.verifyPreparedFn h3) (mem_params h3))
    (Message.preparedVerifyMessage_sat (mem_params h3))

end

end VG.Proof.MlDsa.Arm.Scrub

/-! ## The functions, as emitted

Each function with its cleanup (`Impl.MlDsa.Arm.Fn`), of one of the three
parameter sets: it meets its contract in constant time and returns without
secret residue (`VerifiedScrubbed`), which is what its registration binds. -/

namespace VG.Proof.MlDsa.Arm.Fn

open VG VG.Arm VG.Arm.Scrub VG.Spec.MlDsa VG.Proof.MlDsa.Arm.Scrub

variable {p : Params} (module name : String) (h3 : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87)
include module name h3

/-- `vg_<module>_keygen`. -/
theorem keyGen : VerifiedScrubbed Arm.target (Impl.MlDsa.Arm.Fn.keyGen p) (keyGenContract p Arm.abi 40) 32 :=
  verifiedScrubbedAll (api := keyGenApi p module name)
    { code := Impl.MlDsa.Arm.KeyGen.keyGen Impl.MlDsa.Arm.KeyGen.prims p
      verified := KeyGen.keyGen_verified KeyGen.prims_ok p h3 }
    (keyGenOut p _) (scrubSideF_of (keyGen_code h3) frameOk_40 _)

/-- `vg_<module>_pk_tr`. -/
theorem pkTr : VerifiedScrubbed Arm.target (Impl.MlDsa.Arm.Fn.pkTr p) (pkTrContract p Arm.abi 8) 0 :=
  verifiedScrubbedAll (api := pkTrApi p module name)
    { code := Impl.MlDsa.Arm.PkTr.pkTr p
      verified := PkTr.pkTr_verified p h3 }
    (pkTrOut p _) (scrubSideF_of (pkTr_code h3) frameOk_8 _)

/-- `prepare_verifying_key_matrix`, with what the key's flag is. -/
theorem preparePublicV : VerifiedScrubbed Arm.target (Impl.MlDsa.Arm.Fn.prepare p .verifying) (Prepare.publicContract p Arm.abi 48) 0 :=
  verifiedScrubbedAll (api := { preparePublicKeyMatrixApi p module name with contracts := some fun A st => Prepare.publicContract p A st })
    { code := Impl.MlDsa.Arm.PreparedKey.prepare Sign.prims p .verifying
      verified := Verified.stack_le (by decide) (PreparedKey.public_verified (prep_params h3)) ⟨_, PreparedKey.public_sat (prep_params h3)⟩ }
    (preparePublicOut h3 _) (scrubSideF_of (prepare_code h3 .verifying) frameOk_48 _)

/-- `prepare_signing_key_matrix`, with what the key's flag is. -/
theorem prepareSecretV : VerifiedScrubbed Arm.target (Impl.MlDsa.Arm.Fn.prepare p .signing) (Prepare.secretContract p Arm.abi 48) 0 :=
  verifiedScrubbedAll (api := { prepareSecretKeyMatrixApi p module name with contracts := some fun A st => Prepare.secretContract p A st })
    { code := Impl.MlDsa.Arm.PreparedKey.prepare Sign.prims p .signing
      verified := Verified.stack_le (by decide) (PreparedKey.secret_verified (prep_params h3)) ⟨_, PreparedKey.secret_sat (prep_params h3)⟩ }
    (prepareSecretOut h3 _) (scrubSideF_of (prepare_code h3 .signing) frameOk_48 _)

/-- `vg_<module>_prepare_verifying_key_matrix`. -/
theorem preparePublic : VerifiedScrubbed Arm.target (Impl.MlDsa.Arm.Fn.prepare p .verifying) (preparePublicKeyMatrixContract p Arm.abi 48) 0 :=
  VerifiedScrubbed.post_mono (preparePublicV module name h3) id fun _ _ _ _ _ _ h => Prepare.Prepared.public h

/-- `vg_<module>_prepare_signing_key_matrix`. -/
theorem prepareSecret : VerifiedScrubbed Arm.target (Impl.MlDsa.Arm.Fn.prepare p .signing) (prepareSecretKeyMatrixContract p Arm.abi 48) 0 :=
  VerifiedScrubbed.post_mono (prepareSecretV module name h3) id fun _ _ _ _ _ _ h => Prepare.Prepared.secret h

/-- The flag of the private matrix key is public. -/
theorem prepareSecret_public :
    (prepareSecretKeyMatrixOut p).Of Arm.abi (Impl.MlDsa.Arm.Fn.prepare p .signing) (prepareSecretKeyMatrixContract p Arm.abi 48) :=
  Prepare.secret_public (prepareSecretV module name h3).verified

/-- `vg_<module>_sign`. -/
theorem sign : VerifiedScrubbed Arm.target (Impl.MlDsa.Arm.Fn.sign p) (signContract p Arm.abi 48) 32 :=
  verifiedScrubbedAll (api := signApi p module name)
    { code := Impl.MlDsa.Arm.Sign.sign Sign.prims p
      verified := sign_verified h3 }
    (signOut p _) (scrubSideF_of ((signEntry_code h3).mono (by decide)) frameOk_48 _)

/-- `vg_<module>_sign_prepared_matrix`. -/
theorem signPrepared : VerifiedScrubbed Arm.target (Impl.MlDsa.Arm.Fn.signPrepared p) (Spec.MlDsa.matrixSignContract p Arm.abi 48) 32 :=
  verifiedScrubbedAll (api := matrixSignApi p module name)
    { code := Impl.MlDsa.Arm.Sign.signPrepared Sign.prims p
      verified := signPrepared_verified h3 }
    (preparedSignOut p _) (scrubSideF_of ((signPreparedEntry_code h3).mono (by decide)) frameOk_48 _)

/-- `vg_<module>_verify`. -/
theorem verify : VerifiedScrubbed Arm.target (Impl.MlDsa.Arm.Fn.verify p) (verifyContract p Arm.abi 56) 32 :=
  verifiedScrubbedAll (api := verifyApi p module name)
    { code := Impl.MlDsa.Arm.Verify.verify Impl.MlDsa.Arm.Verify.prims p
      verified := verify_verified h3 }
    (verifyOut p _) (scrubSideF_of ((verifyEntry_code h3 .encoded).mono (by decide)) frameOk_56 _)

/-- `vg_<module>_verify_prepared_matrix`. -/
theorem verifyPrepared : VerifiedScrubbed Arm.target (Impl.MlDsa.Arm.Fn.verifyPrepared p) (Spec.MlDsa.matrixVerifyContract p Arm.abi 56) 32 :=
  verifiedScrubbedAll (api := matrixVerifyApi p module name)
    { code := Impl.MlDsa.Arm.Verify.verifyPrepared Impl.MlDsa.Arm.Verify.prims p
      verified := verifyPrepared_verified h3 }
    (preparedVerifyOut p _) (scrubSideF_of ((verifyEntry_code h3 .matrix).mono (by decide)) frameOk_56 _)

/-- `vg_<module>_sign_message`. -/
theorem signMessage : VerifiedScrubbed Arm.target (Impl.MlDsa.Arm.Fn.signMessage p module) (signMessageContract p Arm.abi 88) 32 :=
  verifiedScrubbedAll (api := signMessageApi p module name)
    { code := Impl.CallFwd.Arm.callFwd 4 (Impl.MlDsa.Arm.Fn.messageCoreName module)
        (Impl.MlDsa.Arm.Message.signMessage (Impl.MlDsa.Arm.Fn.signEntryName module) (Impl.MlDsa.Arm.Sign.sign Sign.prims p) p)
      verified := msgFwd_verified h3 (signMessage_verified h3 _) (signMessage_code p (signEntry_code h3)).1 _ }
    (signMessageOut p _) (scrubSideF_of (fwd_code (signMessage_code p (signEntry_code h3))) (by decide) _)

/-- `vg_<module>_sign_message_prepared_matrix`. -/
theorem preparedSignMessage : VerifiedScrubbed Arm.target (Impl.MlDsa.Arm.Fn.preparedSignMessage p module) (matrixSignMessageContract p Arm.abi 88) 32 :=
  verifiedScrubbedAll (api := matrixSignMessageApi p module name)
    { code := Impl.CallFwd.Arm.callFwd 4 (Impl.MlDsa.Arm.Fn.preparedMessageCoreName module)
        (Impl.MlDsa.Arm.Message.signMessage (Impl.MlDsa.Arm.Fn.signPreparedEntryName module) (Impl.MlDsa.Arm.Sign.signPrepared Sign.prims p) p .matrix)
      verified := msgFwdPrepared_verified h3 (preparedSignMessage_verified h3 _) (signMessage_code p (signPreparedEntry_code h3)).1 _ }
    (preparedSignMessageOut p _) (scrubSideF_of (fwd_code (signMessage_code p (signPreparedEntry_code h3))) (by decide) _)

/-- `vg_<module>_verify_message_cached`. -/
theorem verifyMessageCached : VerifiedScrubbed Arm.target (Impl.MlDsa.Arm.Fn.verifyMessageCached p module) (verifyMessageCachedContract p Arm.abi 56) 32 :=
  verifiedScrubbedAll (api := verifyMessageCachedApi p module name)
    { code := Impl.MlDsa.Arm.Message.verifyMessageCached (Impl.MlDsa.Arm.Fn.verifyEntryName module) (Impl.MlDsa.Arm.Verify.verify Impl.MlDsa.Arm.Verify.prims p) p
      verified := verifyMessageCached_verified h3 _ }
    (verifyMessageCachedOut p _) (scrubSideF_of (verifyMessageCached_code p (verifyEntry_code h3 .encoded)) frameOk_56 _)

/-- `vg_<module>_verify_message_prepared_matrix`. -/
theorem preparedVerifyMessage : VerifiedScrubbed Arm.target (Impl.MlDsa.Arm.Fn.preparedVerifyMessage p module) (matrixVerifyMessageContract p Arm.abi 56) 32 :=
  verifiedScrubbedAll (api := matrixVerifyMessageApi p module name)
    { code := Impl.MlDsa.Arm.Message.verifyMessageCached (Impl.MlDsa.Arm.Fn.verifyPreparedEntryName module) (Impl.MlDsa.Arm.Verify.verifyPrepared Impl.MlDsa.Arm.Verify.prims p) p .matrix
      verified := preparedVerifyMessage_verified h3 _ }
    (preparedVerifyMessageOut p _) (scrubSideF_of (verifyMessageCached_code p (verifyEntry_code h3 .matrix)) frameOk_56 _)

end VG.Proof.MlDsa.Arm.Fn
