module

public import VerifiedGarbage.Proof.Framework.MatchLen
public import VerifiedGarbage.Impl.MlDsa.Arm.Fn
public import VerifiedGarbage.Proof.Framework.Arm.FramedFlat
public import VerifiedGarbage.Proof.Framework.Arm.FramedScrub
public import VerifiedGarbage.Proof.Framework.Arm.ScrubProved
public import VerifiedGarbage.Proof.Framework.Arm.StackRoom
public import VerifiedGarbage.Proof.MlDsa.Arm.KeyGen.Inst
public import VerifiedGarbage.Proof.MlDsa.Arm.Message.Verified
public import VerifiedGarbage.Proof.MlDsa.Arm.PkTr
public import VerifiedGarbage.Proof.MlDsa.Arm.PreparedKey.Verified
public import VerifiedGarbage.Proof.MlDsa.Arm.Sign.Verified
public import VerifiedGarbage.Proof.MlDsa.Arm.Verify.Verified
public import VerifiedGarbage.Proof.MlDsa.FnLocal
public import VerifiedGarbage.Proof.MlDsa.Sign.Wiped
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Arm.CallWipeStack
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.LitHidden
meta import VerifiedGarbage.Proof.Framework.LitHidden
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.PublicOut
import VerifiedGarbage.Proof.Framework.Sig
import VerifiedGarbage.Proof.MlDsa.MessageLocal
import VerifiedGarbage.Proof.Zeroize.Arm
meta import VerifiedGarbage.Impl.MlDsa.Arm.Fn
meta import VerifiedGarbage.Proof.Framework.AddrArith
meta import VerifiedGarbage.Proof.Framework.Arm.FramedFlat
meta import VerifiedGarbage.Proof.Framework.Arm.FramedScrub
meta import VerifiedGarbage.Proof.Framework.Arm.ScrubProved
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.MlDsa.Arm.KeyGen.Inst
meta import VerifiedGarbage.Proof.MlDsa.Arm.Message.Verified
meta import VerifiedGarbage.Proof.MlDsa.Arm.PkTr
meta import VerifiedGarbage.Proof.MlDsa.Arm.PreparedKey.Verified
meta import VerifiedGarbage.Proof.MlDsa.Arm.Sign.Verified
meta import VerifiedGarbage.Proof.MlDsa.Arm.Verify.Verified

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
* `sign` and `sign_prepared`: 72, a call of their code, whose proofs are with
  the 44 bytes the message functions call them with, and hold with more
  (`Arm.Scrub.Verified.stack_le`), then of `vg_zeroize` on `scratch`
  (`wipedV`); `verify` and `verify_prepared`: 56, for 52.
* `sign_message` and `sign_message_prepared`: 88, a call of their code (56),
  then of `vg_zeroize` on `scratch`; the other message functions: 56.

The message functions call the functions on `μ` (`vg_mldsa*_sign`, …) as
they are verified, without the wipe, under names of their own
(`Impl.MlDsa.Arm.Fn.signEntryName`, …), which the emitter writes as internal
functions: their own wipe covers the frames of those calls.
-/

@[expose] public section

namespace VG.Proof.MlDsa.Arm.Scrub

open VG VG.Arm VG.Arm.Scrub VG.Arm.FrameStack VG.Spec.MlDsa VG.Proof.MlDsa.FnLocal
open VG.Impl.MlDsa (KeyForm KeyKind)
open VG.Impl.MlDsa.Arm.Message (signMessage verifyMessageCached muHash)

/-! ## The postconditions -/

theorem ofRaw_le (x : BitVec 64) : ((ArgWord.int Arm.abi.ptrBits).ofRaw x).toNat ≤ x.toNat := by
  simp only [ArgWord.ofRaw, BitVec.toNat_setWidth]
  exact Nat.mod_le _ _

section
variable (p : Params) (stack : Nat)

theorem keyGenOut : PostOut (keyGenContract p Arm.abi stack) ((keyGenSig p).retBits 32) :=
  postOut_of_local ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    match_len vs, hlen with
    | [seed, pk, sk, sc], _ =>
      simp only [keyGenSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      show Outcome _ r (Spec.Sha3.bytesAt m₂ pk p.pkLen, Spec.Sha3.bytesAt m₂ sk p.skLen)
      rw [bytesAt_of (Nat.le_refl _) hb.2.1, bytesAt_of (Nat.le_refl _) hb.2.2.1]
      exact h

theorem pkTrOut : PostOut (pkTrContract p Arm.abi stack) ((pkTrSig p).retBits 32) :=
  postOut_of_local ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    match_len vs, hlen with
    | [pk, tr, sc], _ =>
      simp only [pkTrSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      show Spec.Sha3.bytesAt m₂ tr 64 = _
      rw [bytesAt_of (Nat.le_refl _) hb.2.1]
      exact h

theorem verifyOut : PostOut (verifyContract p Arm.abi stack) ((verifySig p).retBits 32) :=
  postOut_of_local ScrubAbi.plain fun vs m m₁ m₂ r hlen _ h => by
    match_len vs, hlen with
    | [_, _, _, _], _ => exact h

theorem preparedVerifyOut :
    PostOut (Spec.MlDsa.matrixVerifyContract p Arm.abi stack) ((Spec.MlDsa.matrixVerifySig p).retBits 32) :=
  postOut_of_local ScrubAbi.plain fun vs m m₁ m₂ r hlen _ h => by
    match_len vs, hlen with
    | [_, _, _, _], _ => exact h

theorem verifyMessageCachedOut :
    PostOut (verifyMessageCachedContract p Arm.abi stack) ((verifyMessageCachedSig p).retBits 32) :=
  postOut_of_local ScrubAbi.plain fun vs m m₁ m₂ r hlen _ h => by
    match_len vs, hlen with
    | [_, _, _, _, _, _, _, _], _ => exact h

theorem preparedVerifyMessageOut :
    PostOut (matrixVerifyMessageContract p Arm.abi stack) ((matrixVerifyMessageSig p).retBits 32) :=
  postOut_of_local ScrubAbi.plain fun vs m m₁ m₂ r hlen _ h => by
    match_len vs, hlen with
    | [_, _, _, _, _, _, _, _], _ => exact h

end

/-! ### Matrix keys -/

variable {p : Params}

theorem preparePublicOut (h3 : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) (stack : Nat) :
    PostOut (Prepare.publicContract p Arm.abi stack) ((preparePublicKeyMatrixSig p).retBits 32) :=
  postOut_of_local ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    match_len vs, hlen with
    | [pk, prep, sc], _ =>
      simp only [preparePublicKeyMatrixSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      exact prepared_agree (key_lt h3 .verifying) hb.2.1 h

theorem prepareSecretOut (h3 : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) (stack : Nat) :
    PostOut (Prepare.secretContract p Arm.abi stack) ((prepareSecretKeyMatrixSig p).retBits 32) :=
  postOut_of_local ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    match_len vs, hlen with
    | [sk, prep, sc], _ =>
      simp only [prepareSecretKeyMatrixSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      exact prepared_agree (key_lt h3 .signing) hb.2.1 h

/-! ## The code: its frames, and no indirect call -/

theorem frameOk_8 : FrameOk 8 := by decide
theorem frameOk_40 : FrameOk 40 := by decide
theorem frameOk_48 : FrameOk 48 := by decide
theorem frameOk_56 : FrameOk 56 := by decide
theorem frameOk_72 : FrameOk 72 := by decide

/-- What the cleanup needs of the code of each entry point of `p` that calls ML-DSA's internal functions. -/
def EntriesOk (p : Params) : Prop :=
  CodeOk (Impl.MlDsa.Arm.KeyGen.keyGen Impl.MlDsa.Arm.KeyGen.prims p) 40 ∧ CodeOk (Impl.MlDsa.Arm.PkTr.pkTr p) 8 ∧
  (CodeOk (Impl.MlDsa.Arm.PreparedKey.prepare Sign.prims p .verifying) 48 ∧
    CodeOk (Impl.MlDsa.Arm.PreparedKey.prepare Sign.prims p .signing) 48) ∧
  CodeOk (Impl.MlDsa.Arm.Sign.sign Sign.prims p) 44 ∧ CodeOk (Impl.MlDsa.Arm.Sign.signPrepared Sign.prims p) 44 ∧
  CodeOk (Impl.MlDsa.Arm.Verify.verifyEntry Impl.MlDsa.Arm.Verify.prims p .encoded) 52 ∧
  CodeOk (Impl.MlDsa.Arm.Verify.verifyEntry Impl.MlDsa.Arm.Verify.prims p .matrix) 52

/-- All in one goal, since the entry points share nearly all of their code: the kernel walks it once. -/
theorem entriesOk : EntriesOk mlDsa44 ∧ EntriesOk mlDsa65 ∧ EntriesOk mlDsa87 := by
  unfold EntriesOk; lit_decide_all

section
variable (h3 : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87)
include h3

theorem entries_code : EntriesOk p := by
  rcases h3 with rfl | rfl | rfl
  · exact entriesOk.1
  · exact entriesOk.2.1
  · exact entriesOk.2.2

theorem mem_params : p ∈ Message.params := by
  simp only [Message.params, List.mem_cons, List.not_mem_nil, or_false]; exact h3

theorem prep_params : p ∈ PreparedKey.params := by
  simp only [PreparedKey.params, List.mem_cons, List.not_mem_nil, or_false]; exact h3

theorem keyGen_code : CodeOk (Impl.MlDsa.Arm.KeyGen.keyGen Impl.MlDsa.Arm.KeyGen.prims p) 40 :=
  (entries_code h3).1

theorem pkTr_code : CodeOk (Impl.MlDsa.Arm.PkTr.pkTr p) 8 :=
  (entries_code h3).2.1

theorem prepare_code (k : KeyKind) : CodeOk (Impl.MlDsa.Arm.PreparedKey.prepare Sign.prims p k) 48 :=
  by cases k; exacts [(entries_code h3).2.2.1.1, (entries_code h3).2.2.1.2]

theorem signEntry_code : CodeOk (Impl.MlDsa.Arm.Sign.sign Sign.prims p) 44 :=
  (entries_code h3).2.2.2.1

theorem signPreparedEntry_code : CodeOk (Impl.MlDsa.Arm.Sign.signPrepared Sign.prims p) 44 :=
  (entries_code h3).2.2.2.2.1

theorem verifyEntry_code (kf : KeyForm) :
    CodeOk (Impl.MlDsa.Arm.Verify.verifyEntry Impl.MlDsa.Arm.Verify.prims p kf) 52 :=
  by cases kf; exacts [(entries_code h3).2.2.2.2.2.1, (entries_code h3).2.2.2.2.2.2]

end

/-- `sign_message`'s frames are those of its sponge and its callee's below a
frame of 8 bytes, and it makes no indirect call if its callee makes none. -/
theorem signMessage_code {n : String} {c : Prog isa} {kf : Impl.MlDsa.KeyForm} (p : Params) (hc : CodeOk c 44) :
    CodeOk (signMessage n c p kf) 56 := by
  obtain hm : armStack (muHash (.slotOff Impl.MlDsa.Arm.Message.fKey 64)) ≤ 56 ∧
      calleeOk (muHash (.slotOff Impl.MlDsa.Arm.Message.fKey 64)) = true := by lit_decide
  refine ⟨?_, by have h₁ := hm.2; have h₂ := hc.2; callee_ok⟩
  simp only [signMessage, Impl.MlDsa.Arm.Message.top, armStack, List.length_cons, List.length_nil, Nat.zero_max,
    Nat.max_zero]
  omega_using [hm.1, hc.1]

/-- `verify_message_cached`'s frames are those of its sponge and its callee's,
and it makes no indirect call if its callee makes none. -/
theorem verifyMessageCached_code {n : String} {c : Prog isa} {kf : Impl.MlDsa.KeyForm} (p : Params) (hc : CodeOk c 52) :
    CodeOk (verifyMessageCached n c p kf) 56 := by
  obtain hm : armStack (muHash (.slot Impl.MlDsa.Arm.Message.fRnd)) ≤ 56 ∧
      calleeOk (muHash (.slot Impl.MlDsa.Arm.Message.fRnd)) = true := by lit_decide
  refine ⟨?_, by have h₁ := hm.2; have h₂ := hc.2; callee_ok⟩
  simp only [verifyMessageCached, Impl.MlDsa.Arm.Message.top, armStack, Nat.zero_max, Nat.max_zero]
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
  Verified.stack_le (by decide) (Verify.verify_verified h3) ((Verify.verify_sat h3).imp fun _ h => h.1)

theorem verifyPrepared_verified :
    Verified Arm.target (Impl.MlDsa.Arm.Verify.verifyPrepared Impl.MlDsa.Arm.Verify.prims p)
      (Spec.MlDsa.matrixVerifyContract p Arm.abi 56) :=
  Verified.stack_le (by decide) (Message.externalVerify_verified (mem_params h3))
    ((Message.externalVerify_sat (mem_params h3)).imp fun _ h => h.1)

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
theorem signMessage_sat88 : ∃ s, (signMessageContract p Arm.abi 88).pre s ∧ Rec.Room 1024 s := by
  refine Exists.imp (p := fun s => (signMessageContract p Arm.abi 88).pre s ∧ s = Message.signSat p)
    (fun _ ⟨h, e⟩ => ⟨h, e ▸ by rcases h3 with rfl | rfl | rfl <;> decide⟩) ?_
  rcases h3 with rfl | rfl | rfl
  · sig_implies_sat [signMessageContract, signMessageSig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val]
      [Message.signSat] using Message.signSat mlDsa44
  · sig_implies_sat [signMessageContract, signMessageSig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val]
      [Message.signSat] using Message.signSat mlDsa65
  · sig_implies_sat [signMessageContract, signMessageSig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val]
      [Message.signSat] using Message.signSat mlDsa87

/-- `preparedSignSat` meets `matrixSignMessageContract`'s precondition with 88 bytes of stack. -/
theorem preparedSignMessage_sat88 : ∃ s, (matrixSignMessageContract p Arm.abi 88).pre s ∧ Rec.Room 1024 s := by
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
  refine ⟨Message.preparedSignSat p m, ?_, ?room⟩
  case room => rcases h3 with rfl | rfl | rfl <;> decide
  rcases h3 with rfl | rfl | rfl <;>
    sig_pre [matrixSignMessageContract, matrixSignMessageSig, Arm.abi, Arm.argRegs, Arm.reduceClassify,
      Arm.Loc.val] <;> simp only [a0, a1, a2, a3, sa] <;> sig_and_intros
  all_goals first
    | exact hk'
    | rfl
    | decide
    | exact Region.disjoint_of_sep (by decide)

theorem verifyMessageCached_verified (n : String) :
    Verified Arm.target (verifyMessageCached n (Impl.MlDsa.Arm.Verify.verify Impl.MlDsa.Arm.Verify.prims p) p)
      (verifyMessageCachedContract p Arm.abi 56) :=
  Verified.stack_le (by decide) (Message.verifyMessageCached_verified (verifyFn h3) (mem_params h3))
    ((Message.verifyMessageCached_sat (mem_params h3)).imp fun _ h => h.1)

theorem preparedVerifyMessage_verified (n : String) :
    Verified Arm.target (verifyMessageCached n (Impl.MlDsa.Arm.Verify.verifyPrepared Impl.MlDsa.Arm.Verify.prims p) p .matrix)
      (matrixVerifyMessageContract p Arm.abi 56) :=
  Verified.stack_le (by decide) (Message.preparedVerifyMessage_verified (Message.verifyPreparedFn h3) (mem_params h3))
    ((Message.preparedVerifyMessage_sat (mem_params h3)).imp fun _ h => h.1)

end

/-! ## Signing, wiping `scratch`

Each signing function calls its code, then zeroes the whole of `scratch` (`Fn.wipedStack`, `wipedV`): it meets the
contract with `scratch` left zero (`Proof.MlDsa.Sign.signContractK` and the like). -/

theorem zeroize_calleeOk : calleeOk Impl.Zeroize.Arm.zeroize = true := by decide

/-- `vg_zeroize` has no frames. -/
theorem zeroize_stack : armStack Impl.Zeroize.Arm.zeroize ≤ 0 := by decide

/-- `wipedStack`'s frames are its own and its callee's. -/
theorem wiped_code {k off n S : Nat} {name : String} {body : Prog isa} (hc : CodeOk body S) :
    CodeOk (Impl.MlDsa.Arm.Fn.wipedStack k off n name body) (S + Impl.CallWipe.ArmStack.allocSize k + 16) :=
  ⟨by
    rw [Impl.MlDsa.Arm.Fn.wipedStack, armStack_callWipeStack]
    have := zeroize_stack
    omega_using [hc.1, this],
   by have h₁ := hc.2; have h₂ := zeroize_calleeOk; callee_ok⟩

open VG.Proof.MlDsa.Sign.Wiped (Reads Wipes) in
/-- Signing's code `body`, verified with `S` bytes of stack, called by `Fn.wipedStack`, which then zeroes the `n`
bytes of `scratch`, the stack argument at byte offset `off` (`hf`, with what the signature's arguments are): verified with `S + 16 + allocSize k`, and with `post'`,
`post` with those bytes zero. -/
private theorem wipedV {sg : Sig} {pre : Curry (sg.words 32) (Mem → Prop)} {post post' : sg.Post 32} {wa : Bool}
    {leak : Option (Curry (sg.words 32) (Mem → List Nat))} {i kk n : Nat} {name : String} {body : Prog isa}
    (k off S : Nat) (h : Verified Arm.target body (sg.contract Arm.abi pre post wa S leak))
    (hr : Reads 32 sg pre post leak) (hw : Wipes 32 sg post post' i kk n) (hd : armStack body ≤ S)
    (hsat : ∃ s, (sg.contract Arm.abi pre post' wa (S + 16 + Impl.CallWipe.ArmStack.allocSize k) leak).pre s)
    (hf : nsaa sg = 4 * k ∧ (locs sg).all (Loc.ok (4 * k)) = true ∧ Sig.noLists sg.params = true ∧
      (locs sg).getD i (.reg .r0) = .stack off 32 ∧ n < 2 ^ 32) (hk : CwsFits k := by decide) :
    Verified Arm.target (Impl.MlDsa.Arm.Fn.wipedStack k off n name body)
      (sg.contract Arm.abi pre post' wa (S + 16 + Impl.CallWipe.ArmStack.allocSize k) leak) := by
  obtain ⟨ps₁, ps₂, nm, hps, hi⟩ := hw.params
  exact Verified.callWipeStack' h Proof.Zeroize.Arm.verified hf.1 hf.2.1 hf.2.2.1 hk hps hi hf.2.2.2.1 hw.le
    hf.2.2.2.2 hd
    zeroize_stack (Nat.zero_le _) hr.onPre hr.onPost hw.out hw.wiped hsat hr.onLeak

section
variable (h3 : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87)
include h3

/-- `signContract`'s precondition with the 72 bytes of stack of signing and wiping `scratch`. -/
theorem sign_sat72 : ∃ s, (signContract p Arm.abi 72).pre s ∧ Rec.Room 1024 s := by
  refine Exists.imp (p := fun s => (signContract p Arm.abi 72).pre s ∧ s = Sign.signSat p)
    (fun _ ⟨h, e⟩ => ⟨h, e ▸ by rcases h3 with rfl | rfl | rfl <;> decide⟩) ?_
  rcases h3 with rfl | rfl | rfl
  · sig_implies_sat [signContract, signSig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val] [Sign.signSat]
      using Sign.signSat mlDsa44
  · sig_implies_sat [signContract, signSig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val] [Sign.signSat]
      using Sign.signSat mlDsa65
  · sig_implies_sat [signContract, signSig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val] [Sign.signSat]
      using Sign.signSat mlDsa87

/-- `matrixSignContract`'s precondition with 72 bytes of stack. -/
theorem signPrepared_sat72 : ∃ s, (matrixSignContract p Arm.abi 72).pre s ∧ Rec.Room 1024 s := by
  let m : Mem := Message.secretM p
  have hk := Message.zero_secret (mem_params h3)
  have hb : Spec.Sha3.bytesAt (Message.externalSignSat p m).mem 0x200000 (matrixKeyBytes p p.skLen) =
      Spec.Sha3.bytesAt m 0x200000 (matrixKeyBytes p p.skLen) :=
    Message.key_bytes (by rcases h3 with rfl | rfl | rfl <;> decide)
  have hk' := SecretHolds.congr hb hk
  have ha : stackArg (Message.externalSignSat p m) 0 = 0x10000 := by
    have e := Message.stackArg_eq_of (s := Message.externalSignSat p m) (s' := Sign.signSat p) rfl rfl
      (by decide : 0 < 4) (fun a h₁ h₂ => by simp only [Message.externalSignSat, h₁, h₂, and_self, ite_true])
    exact e.trans (show stackArg (Sign.signSat mlDsa44) 0 = 0x10000 by decide)
  refine ⟨Message.externalSignSat p m, ?_, ?room⟩
  case room => rcases h3 with rfl | rfl | rfl <;> decide
  rcases h3 with rfl | rfl | rfl <;>
    sig_pre [matrixSignContract, matrixSignSig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val] <;>
    simp only [ha] <;> sig_and_intros <;> (try dsimp only [Message.externalSignSat, Sign.signSat, stackArgAddr])
  all_goals first | exact hk' | rfl | decide | exact Region.disjoint_of_sep (by decide)

open VG.Proof.MlDsa.Sign.Wiped

/-- `sign_message`'s code, then the wipe of `scratch`. -/
theorem messageWiped_verified (module : String) :
    Verified Arm.target (Impl.MlDsa.Arm.Fn.messageWiped p module)
      (Proof.MlDsa.Sign.signMessageContractK p (messageZeros p) Arm.abi 88) :=
  wipedV 4 12 56 (signMessage_verified h3 _) (signMessage_reads _ _) (signMessage_wipes _ _)
    (signMessage_code p (signEntry_code h3)).1 (by exact (signMessage_sat88 h3).imp fun _ h => h.1)
    (by rcases h3 with rfl | rfl | rfl <;> decide)

/-- `messageWiped_verified`, with a matrix key. -/
theorem preparedMessageWiped_verified (module : String) :
    Verified Arm.target (Impl.MlDsa.Arm.Fn.preparedMessageWiped p module)
      (Proof.MlDsa.Sign.matrixSignMessageContractK p (matrixMessageZeros p) Arm.abi 88) :=
  wipedV 4 12 56 (preparedSignMessage_verified h3 _) (matrixSignMessage_reads _ _) (matrixSignMessage_wipes _ _)
    (signMessage_code p (signPreparedEntry_code h3)).1 (by exact (preparedSignMessage_sat88 h3).imp fun _ h => h.1)
    (by rcases h3 with rfl | rfl | rfl <;> decide)

theorem messageWiped_code (module : String) : CodeOk (Impl.MlDsa.Arm.Fn.messageWiped p module) 88 :=
  wiped_code (signMessage_code p (signEntry_code h3))

theorem preparedMessageWiped_code (module : String) : CodeOk (Impl.MlDsa.Arm.Fn.preparedMessageWiped p module) 88 :=
  wiped_code (signMessage_code p (signPreparedEntry_code h3))

end

section
open VG.Proof.MlDsa.Sign.Wiped
variable (p : Params) (stack : Nat)

theorem signOutK :
    PostOut (Proof.MlDsa.Sign.signContractK p (signZeros p) Arm.abi stack) ((signSig p).retBits 32) :=
  postOut_of_local ScrubAbi.plain (sign_readsK p 32).onExit

theorem preparedSignOutK :
    PostOut (Proof.MlDsa.Sign.matrixSignContractK p (matrixSignZeros p) Arm.abi stack)
      ((matrixSignSig p).retBits 32) :=
  postOut_of_local ScrubAbi.plain (matrixSign_readsK p 32).onExit

theorem signMessageOutK :
    PostOut (Proof.MlDsa.Sign.signMessageContractK p (messageZeros p) Arm.abi stack)
      ((signMessageSig p).retBits 32) :=
  postOut_of_local ScrubAbi.plain (signMessage_readsK p 32).onExit

theorem preparedSignMessageOutK :
    PostOut (Proof.MlDsa.Sign.matrixSignMessageContractK p (matrixMessageZeros p) Arm.abi stack)
      ((matrixSignMessageSig p).retBits 32) :=
  postOut_of_local ScrubAbi.plain (matrixSignMessage_readsK p 32).onExit

end

end VG.Proof.MlDsa.Arm.Scrub

/-! ## The functions, as emitted

Each function with its cleanup (`Impl.MlDsa.Arm.Fn`), of one of the three
parameter sets: it meets its contract in constant time and returns without
secret residue (`VerifiedScrubbed`), which is what its registration binds. -/

namespace VG.Proof.MlDsa.Arm.Fn

open VG VG.Arm VG.Arm.Scrub VG.Arm.Rec VG.Spec.MlDsa VG.Proof.MlDsa.Arm.Scrub VG.Proof.MlDsa.FnLocal

variable {p : Params} (module name : String) (h3 : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87)
include module name h3

/-- `vg_<module>_keygen`. -/
theorem keyGen : VerifiedScrubbed Arm.target (Impl.MlDsa.Arm.Fn.keyGen p) (keyGenContract p Arm.abi (40 + 8)) 32 :=
  framedAll (api := keyGenApi p module name)
    { code := Impl.MlDsa.Arm.KeyGen.keyGen Impl.MlDsa.Arm.KeyGen.prims p
      verified := KeyGen.keyGen_verified KeyGen.prims_ok p h3
        (noFp_of_fpOk (fpOk_of_calleeOk (keyGen_code h3).2)) }
    (keyGenOut p _) (scrubSideF_of (keyGen_code h3) frameOk_40 _)
    (keyGen_local _ p)
    (by rcases h3 with rfl | rfl | rfl <;> arm_frame_sat)
    (hm := rfl) (hp := rfl)

/-- `vg_<module>_pk_tr`. -/
theorem pkTr : VerifiedScrubbed Arm.target (Impl.MlDsa.Arm.Fn.pkTr p) (pkTrContract p Arm.abi (8 + 8)) 0 :=
  framedAll (api := pkTrApi p module name)
    { code := Impl.MlDsa.Arm.PkTr.pkTr p
      verified := PkTr.pkTr_verified p h3 }
    (pkTrOut p _) (scrubSideF_of (pkTr_code h3) frameOk_8 _)
    (pkTr_local _ p)
    (by rcases h3 with rfl | rfl | rfl <;> arm_frame_sat)
    (hm := rfl) (hp := rfl)

/-- `prepare_verifying_key_matrix`, with what the key's flag is. -/
theorem preparePublicV : VerifiedScrubbed Arm.target (Impl.MlDsa.Arm.Fn.prepare p .verifying) (Prepare.publicContract p Arm.abi (48 + 8)) 0 :=
  framedAll (api := { preparePublicKeyMatrixApi p module name with contracts := some fun A st => Prepare.publicContract p A st })
    { code := Impl.MlDsa.Arm.PreparedKey.prepare Sign.prims p .verifying
      verified := Verified.stack_le (by decide) (PreparedKey.public_verified (prep_params h3)) ⟨_, PreparedKey.public_sat (prep_params h3)⟩ }
    (preparePublicOut h3 _) (scrubSideF_of (prepare_code h3 .verifying) frameOk_48 _)
    (public_local _ p h3)
    (by rcases h3 with rfl | rfl | rfl <;> arm_frame_sat)
    (hm := rfl) (hp := rfl)

/-- `prepare_signing_key_matrix`, with what the key's flag is. -/
theorem prepareSecretV : VerifiedScrubbed Arm.target (Impl.MlDsa.Arm.Fn.prepare p .signing) (Prepare.secretContract p Arm.abi (48 + 8)) 0 :=
  framedAll (api := { prepareSecretKeyMatrixApi p module name with contracts := some fun A st => Prepare.secretContract p A st })
    { code := Impl.MlDsa.Arm.PreparedKey.prepare Sign.prims p .signing
      verified := Verified.stack_le (by decide) (PreparedKey.secret_verified (prep_params h3)) ⟨_, PreparedKey.secret_sat (prep_params h3)⟩ }
    (prepareSecretOut h3 _) (scrubSideF_of (prepare_code h3 .signing) frameOk_48 _)
    (secret_local _ p h3)
    (by rcases h3 with rfl | rfl | rfl <;> arm_frame_sat)
    (hm := rfl) (hp := rfl)

/-- `vg_<module>_prepare_verifying_key_matrix`. -/
theorem preparePublic : VerifiedScrubbed Arm.target (Impl.MlDsa.Arm.Fn.prepare p .verifying) (preparePublicKeyMatrixContract p Arm.abi (48 + 8)) 0 :=
  VerifiedScrubbed.post_mono (preparePublicV module name h3) id fun _ _ _ _ _ _ h => Prepare.Prepared.public h

/-- `vg_<module>_prepare_signing_key_matrix`. -/
theorem prepareSecret : VerifiedScrubbed Arm.target (Impl.MlDsa.Arm.Fn.prepare p .signing) (prepareSecretKeyMatrixContract p Arm.abi (48 + 8)) 0 :=
  VerifiedScrubbed.post_mono (prepareSecretV module name h3) id fun _ _ _ _ _ _ h => Prepare.Prepared.secret h

/-- The flag of the private matrix key is public. -/
theorem prepareSecret_public :
    (prepareSecretKeyMatrixOut p).Of Arm.abi (Impl.MlDsa.Arm.Fn.prepare p .signing) (prepareSecretKeyMatrixContract p Arm.abi (48 + 8)) :=
  Prepare.secret_public (prepareSecretV module name h3).verified

/-- `vg_<module>_verify`. -/
theorem verify : VerifiedScrubbed Arm.target (Impl.MlDsa.Arm.Fn.verify p) (verifyContract p Arm.abi (56 + 8)) 32 :=
  framedAll (api := verifyApi p module name)
    { code := Impl.MlDsa.Arm.Verify.verify Impl.MlDsa.Arm.Verify.prims p
      verified := verify_verified h3 }
    (verifyOut p _) (scrubSideF_of ((verifyEntry_code h3 .encoded).mono (by decide)) frameOk_56 _)
    (verify_local _ p)
    (sat_grow .plain (Verify.verify_sat h3))
    (hm := rfl) (hp := rfl)

/-- `vg_<module>_verify_prepared_matrix`. -/
theorem verifyPrepared : VerifiedScrubbed Arm.target (Impl.MlDsa.Arm.Fn.verifyPrepared p) (Spec.MlDsa.matrixVerifyContract p Arm.abi (56 + 8)) 32 :=
  framedAll (api := matrixVerifyApi p module name)
    { code := Impl.MlDsa.Arm.Verify.verifyPrepared Impl.MlDsa.Arm.Verify.prims p
      verified := verifyPrepared_verified h3 }
    (preparedVerifyOut p _) (scrubSideF_of ((verifyEntry_code h3 .matrix).mono (by decide)) frameOk_56 _)
    (matrixVerify_local _ p)
    (sat_grow .plain (Message.externalVerify_sat (mem_params h3)))
    (hm := rfl) (hp := rfl)

/-- `vg_<module>_verify_message_cached`. -/
theorem verifyMessageCached : VerifiedScrubbed Arm.target (Impl.MlDsa.Arm.Fn.verifyMessageCached p module) (verifyMessageCachedContract p Arm.abi (56 + 24)) 32 :=
  framedAll (api := verifyMessageCachedApi p module name)
    { code := Impl.MlDsa.Arm.Message.verifyMessageCached (Impl.MlDsa.Arm.Fn.verifyEntryName module) (Impl.MlDsa.Arm.Verify.verify Impl.MlDsa.Arm.Verify.prims p) p
      verified := verifyMessageCached_verified h3 _ }
    (verifyMessageCachedOut p _) (scrubSideF_of (verifyMessageCached_code p (verifyEntry_code h3 .encoded)) frameOk_56 _)
    (verifyMessageCached_local _ p)
    (sat_grow .plain (Message.verifyMessageCached_sat (mem_params h3)))
    (hm := rfl) (hp := rfl)

/-- `vg_<module>_verify_message_prepared_matrix`. -/
theorem preparedVerifyMessage : VerifiedScrubbed Arm.target (Impl.MlDsa.Arm.Fn.preparedVerifyMessage p module) (matrixVerifyMessageContract p Arm.abi (56 + 24)) 32 :=
  framedAll (api := matrixVerifyMessageApi p module name)
    { code := Impl.MlDsa.Arm.Message.verifyMessageCached (Impl.MlDsa.Arm.Fn.verifyPreparedEntryName module) (Impl.MlDsa.Arm.Verify.verifyPrepared Impl.MlDsa.Arm.Verify.prims p) p .matrix
      verified := preparedVerifyMessage_verified h3 _ }
    (preparedVerifyMessageOut p _) (scrubSideF_of (verifyMessageCached_code p (verifyEntry_code h3 .matrix)) frameOk_56 _)
    (matrixVerifyMessage_local _ p)
    (sat_grow .plain (Message.preparedVerifyMessage_sat (mem_params h3)))
    (hm := rfl) (hp := rfl)

open VG.Proof.MlDsa.Sign.Wiped in
/-- `vg_<module>_sign`, which leaves `scratch` zero. -/
theorem signV :
    VerifiedScrubbed Arm.target (Impl.MlDsa.Arm.Fn.sign p module)
      (Proof.MlDsa.Sign.signContractK p (signZeros p) Arm.abi (72 + 16)) 32 :=
  framedAll (K := fun n => Proof.MlDsa.Sign.signContractK p (signZeros p) Arm.abi n)
    (api := Proof.MlDsa.Sign.signApiK (signApi p module name) p (signZeros p))
    { code := Impl.MlDsa.Arm.Fn.wipedStack 1 0 (8 * scratchWords p) (Impl.MlDsa.Arm.Fn.signEntryName module)
        (Impl.MlDsa.Arm.Sign.sign Sign.prims p)
      verified := wipedV 1 0 48 (sign_verified h3) (sign_reads _ _) (sign_wipes _ _)
        ((signEntry_code h3).mono (by decide)).1 (by exact (sign_sat72 h3).imp fun _ h => h.1)
        (by rcases h3 with rfl | rfl | rfl <;> decide) }
    (by exact signOutK p _) (scrubSideF_of (wiped_code ((signEntry_code h3).mono (by decide))) frameOk_72 _)
    (reads_local (sign_readsK p 32))
    (sat_grow (K := fun n => Proof.MlDsa.Sign.signContractK p (signZeros p) Arm.abi n) .plain (sign_sat72 h3) (hN := by decide))
    (hm := rfl) (hp := rfl)

/-- `vg_<module>_sign`. -/
theorem sign : VerifiedScrubbed Arm.target (Impl.MlDsa.Arm.Fn.sign p module) (signContract p Arm.abi (72 + 16)) 32 :=
  VerifiedScrubbed.post_mono (signV module name h3) id fun _ _ _ _ _ _ _ _ h => h.1

/-- What `vg_<module>_sign` leaves in `scratch` is public. -/
theorem sign_public :
    (signScratchOut p).Of Arm.abi (Impl.MlDsa.Arm.Fn.sign p module) (signContract p Arm.abi (72 + 16)) :=
  Proof.MlDsa.Sign.sign_public (signV module name h3).verified

open VG.Proof.MlDsa.Sign.Wiped in
/-- `vg_<module>_sign_prepared_matrix`, which leaves `scratch` zero but for the matrix. -/
theorem signPreparedV :
    VerifiedScrubbed Arm.target (Impl.MlDsa.Arm.Fn.signPrepared p module)
      (Proof.MlDsa.Sign.matrixSignContractK p (matrixSignZeros p) Arm.abi (72 + 16)) 32 :=
  framedAll (K := fun n => Proof.MlDsa.Sign.matrixSignContractK p (matrixSignZeros p) Arm.abi n)
    (api := Proof.MlDsa.Sign.matrixSignApiK (matrixSignApi p module name) p (matrixSignZeros p))
    { code := Impl.MlDsa.Arm.Fn.wipedStack 1 0 (8 * matrixScratchWords p) (Impl.MlDsa.Arm.Fn.signPreparedEntryName module)
        (Impl.MlDsa.Arm.Sign.signPrepared Sign.prims p)
      verified := wipedV 1 0 48 (signPrepared_verified h3) (matrixSign_reads _ _) (matrixSign_wipes _ _)
        ((signPreparedEntry_code h3).mono (by decide)).1 (by exact (signPrepared_sat72 h3).imp fun _ h => h.1)
        (by rcases h3 with rfl | rfl | rfl <;> decide) }
    (by exact preparedSignOutK p _)
    (scrubSideF_of (wiped_code ((signPreparedEntry_code h3).mono (by decide))) frameOk_72 _)
    (reads_local (matrixSign_readsK p 32))
    (sat_grow (K := fun n => Proof.MlDsa.Sign.matrixSignContractK p (matrixSignZeros p) Arm.abi n) .plain (signPrepared_sat72 h3) (hN := by decide))
    (hm := rfl) (hp := rfl)

/-- `vg_<module>_sign_prepared_matrix`. -/
theorem signPrepared :
    VerifiedScrubbed Arm.target (Impl.MlDsa.Arm.Fn.signPrepared p module) (Spec.MlDsa.matrixSignContract p Arm.abi (72 + 16)) 32 :=
  VerifiedScrubbed.post_mono (signPreparedV module name h3) id fun _ _ _ _ _ _ _ _ h => h.1

/-- What `vg_<module>_sign_prepared_matrix` leaves in `scratch` is public. -/
theorem signPrepared_public :
    (matrixSignScratchOut p).Of Arm.abi (Impl.MlDsa.Arm.Fn.signPrepared p module)
      (Spec.MlDsa.matrixSignContract p Arm.abi (72 + 16)) :=
  Proof.MlDsa.Sign.matrixSign_public (signPreparedV module name h3).verified

open VG.Proof.MlDsa.Sign.Wiped in
/-- `vg_<module>_sign_message`, which leaves `scratch` zero. -/
theorem signMessageV :
    VerifiedScrubbed Arm.target (Impl.MlDsa.Arm.Fn.signMessage p module)
      (Proof.MlDsa.Sign.signMessageContractK p (messageZeros p) Arm.abi (88 + 24)) 32 :=
  framedAll (K := fun n => Proof.MlDsa.Sign.signMessageContractK p (messageZeros p) Arm.abi n)
    (api := Proof.MlDsa.Sign.signMessageApiK (signMessageApi p module name) p (messageZeros p))
    { code := Impl.MlDsa.Arm.Fn.messageWiped p module
      verified := messageWiped_verified h3 module }
    (by exact signMessageOutK p _) (scrubSideF_of (messageWiped_code h3 module) (by decide) _)
    (reads_local (signMessage_readsK p 32))
    (sat_grow (K := fun n => Proof.MlDsa.Sign.signMessageContractK p (messageZeros p) Arm.abi n) .plain (signMessage_sat88 h3) (hN := by decide))
    (hm := rfl) (hp := rfl)

/-- `vg_<module>_sign_message`. -/
theorem signMessage : VerifiedScrubbed Arm.target (Impl.MlDsa.Arm.Fn.signMessage p module) (signMessageContract p Arm.abi (88 + 24)) 32 :=
  VerifiedScrubbed.post_mono (signMessageV module name h3) id fun _ _ _ _ _ _ _ _ _ _ _ h => h.1

/-- What `vg_<module>_sign_message` leaves in `scratch` is public. -/
theorem signMessage_public :
    (signMessageScratchOut p).Of Arm.abi (Impl.MlDsa.Arm.Fn.signMessage p module) (signMessageContract p Arm.abi (88 + 24)) :=
  Proof.MlDsa.Sign.signMessage_public (signMessageV module name h3).verified

open VG.Proof.MlDsa.Sign.Wiped in
/-- `vg_<module>_sign_message_prepared_matrix`, which leaves `scratch` zero but for the matrix. -/
theorem preparedSignMessageV :
    VerifiedScrubbed Arm.target (Impl.MlDsa.Arm.Fn.preparedSignMessage p module)
      (Proof.MlDsa.Sign.matrixSignMessageContractK p (matrixMessageZeros p) Arm.abi (88 + 24)) 32 :=
  framedAll (K := fun n => Proof.MlDsa.Sign.matrixSignMessageContractK p (matrixMessageZeros p) Arm.abi n)
    (api := Proof.MlDsa.Sign.matrixSignMessageApiK (matrixSignMessageApi p module name) p
      (matrixMessageZeros p))
    { code := Impl.MlDsa.Arm.Fn.preparedMessageWiped p module
      verified := preparedMessageWiped_verified h3 module }
    (by exact preparedSignMessageOutK p _) (scrubSideF_of (preparedMessageWiped_code h3 module) (by decide) _)
    (reads_local (matrixSignMessage_readsK p 32))
    (sat_grow (K := fun n => Proof.MlDsa.Sign.matrixSignMessageContractK p (matrixMessageZeros p) Arm.abi n) .plain (preparedSignMessage_sat88 h3) (hN := by decide))
    (hm := rfl) (hp := rfl)

/-- `vg_<module>_sign_message_prepared_matrix`. -/
theorem preparedSignMessage :
    VerifiedScrubbed Arm.target (Impl.MlDsa.Arm.Fn.preparedSignMessage p module) (matrixSignMessageContract p Arm.abi (88 + 24)) 32 :=
  VerifiedScrubbed.post_mono (preparedSignMessageV module name h3) id fun _ _ _ _ _ _ _ _ _ _ _ h => h.1

/-- What `vg_<module>_sign_message_prepared_matrix` leaves in `scratch` is public. -/
theorem preparedSignMessage_public :
    (matrixSignMessageScratchOut p).Of Arm.abi (Impl.MlDsa.Arm.Fn.preparedSignMessage p module)
      (matrixSignMessageContract p Arm.abi (88 + 24)) :=
  Proof.MlDsa.Sign.matrixSignMessage_public (preparedSignMessageV module name h3).verified

end VG.Proof.MlDsa.Arm.Fn
