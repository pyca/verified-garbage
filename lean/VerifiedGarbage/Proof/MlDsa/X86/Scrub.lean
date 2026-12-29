module

import VerifiedGarbage.Proof.MlDsa.X86.Verify.Entry
public import VerifiedGarbage.Proof.Framework.MatchLen
public import VerifiedGarbage.Proof.Framework.X86.StackRoom
public import VerifiedGarbage.Proof.Framework.X86.FramedScrub
meta import VerifiedGarbage.Proof.Framework.X86.FramedScrub
public import VerifiedGarbage.Impl.MlDsa.X86.Fn
public import VerifiedGarbage.Impl.MlDsa.X86.PkTr
public import VerifiedGarbage.Proof.Framework.X86.KeepFp
public import VerifiedGarbage.Proof.Framework.X86.ScrubProved
public import VerifiedGarbage.Proof.MlDsa.X86.KeyGen.Inst
public import VerifiedGarbage.Proof.MlDsa.X86.Message.Verified
public import VerifiedGarbage.Proof.MlDsa.X86.PreparedKey
public import VerifiedGarbage.Proof.MlDsa.X86.Verify.Inst
public import VerifiedGarbage.Proof.MlKem.X86.TopKeep
public import VerifiedGarbage.Proof.MlKem.X86.TopLocal
public import VerifiedGarbage.Spec.MlDsa.PkTr
public import VerifiedGarbage.Proof.MlDsa.Sign.Wiped
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.NativeTaintCore
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Sig
import VerifiedGarbage.Proof.Framework.X86.Lit
import VerifiedGarbage.Proof.Framework.X86.ScrubCall
import VerifiedGarbage.Proof.MlDsa.X86.KeyGen.NoSp
import VerifiedGarbage.Proof.MlDsa.X86.KeyGen.Seeds
import VerifiedGarbage.Proof.Sha3.X86.Lit
import VerifiedGarbage.Proof.Framework.X86.CallFwd
import VerifiedGarbage.Proof.Framework.X86.CallWipe
import VerifiedGarbage.Proof.Zeroize.X86
import VerifiedGarbage.Proof.MlDsa.X86.Sign.Entry
import VerifiedGarbage.Proof.MlDsa.KeyForm
import VerifiedGarbage.Proof.Framework.PublicOut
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
meta import VerifiedGarbage.Proof.Zeroize.X86

/-!
# ML-DSA on x86 (32-bit): `vg_mldsa*_pk_tr`

Untrusted: everything here is checked by Lean. The body (`Impl/MlDsa/X86/PkTr.lean`)
as a top-level function of ML-KEM's setting (`Proof/MlKem/X86/Top.lean`): the
layout `YT p` (`pk` read, `tr` and `scratch` written, 56 bytes of stack), the
load of `scratch` (`ldsc_piece`), and the hash (`hash1_piece`), whose sponge
is `H` (`sponge_H`) of the bytes of `pk`, which the body does not write
(`Ctx.roBytes`); as a leaf (`topLeaf`), it meets `pkTrContract p X86.abi 56`
(`pkTr_verified`). Nothing is leaked.
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86.PkTr

open VG VG.X86 VG.Impl.MlKem.X86
open VG.Proof.MlKem.X86 VG.Proof.MlKem.X86.Top
open VG.Impl.MlDsa.X86.PkTr
open VG.Spec.MlDsa (Params pkTrScratchWords mlDsa44 mlDsa65 mlDsa87)
open VG.Spec.Sha3 (bytesAt)

/-- `pk` (read), `tr` and `scratch` (written); 56 bytes of stack. -/
def YT (p : Params) : Lay := ⟨[(p.pkLen, false), (64, true), (pkTrScratchWords * 8, true)], kS, 56⟩

/-- Nothing is leaked. -/
def lk (_ : State) : List Byte := []

/-- What the body establishes: `tr = H(pk, 64)`. -/
def Done (p : Params) (s₀ s : State) : Prop :=
  bytesAt s.mem (Buf.addr s₀ ⟨1, 0, 64⟩) 64 = Spec.MlDsa.H (bytesAt s₀.mem (Buf.addr s₀ ⟨0, 0, p.pkLen⟩) p.pkLen) 64

theorem body_piece {p : Params} (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) :
    Piece (TPre (YT p)) (TPub (YT p) lk) (fun s₀ s => s = P0 s₀) (fun s₀ s => Ctx (YT p) s₀ s ∧ Done p s₀ s)
      (body p) := by
  have hc : ((YT p).okW ⟨(YT p).sc, 0, 200⟩ && (YT p).okW ⟨(YT p).sc, 200, 640⟩ && (YT p).ok ⟨0, 0, p.pkLen⟩ &&
      (YT p).okW ⟨1, 0, 64⟩ && (YT p).sep ⟨(YT p).sc, 0, 200⟩ ⟨(YT p).sc, 200, 640⟩ &&
      (YT p).sep ⟨0, 0, p.pkLen⟩ ⟨(YT p).sc, 0, 200⟩ && (YT p).sep ⟨0, 0, p.pkLen⟩ ⟨(YT p).sc, 200, 640⟩ &&
      (YT p).sep ⟨(YT p).sc, 0, 200⟩ ⟨1, 0, 64⟩ && (YT p).sep ⟨1, 0, 64⟩ ⟨(YT p).sc, 200, 640⟩) = true := by
    rcases hp with rfl | rfl | rfl <;> decide
  have hl : p.pkLen < 2 ^ 32 := by rcases hp with rfl | rfl | rfl <;> decide
  have hro : (YT p).ok ⟨0, 0, p.pkLen⟩ = true := by rcases hp with rfl | rfl | rfl <;> decide
  refine (ldsc_piece (Y := YT p) (lk := lk) (ht := .block []) (by kernel_rfl)).seq ?_
  refine hash1_piece (Y := YT p) 0 200 136 0x1f ⟨0, 0, p.pkLen⟩ ⟨1, 0, 64⟩ (by decide) hc (Nat.le_refl _) hl
    (by decide) (by native_taint_decide) (h₁ := .block []) (by kernel_rfl) (h₃ := .block []) (by kernel_rfl)
    (h₄ := .block []) (by kernel_rfl) (fun _ _ _ h => h) fun s₀ s s' hp' h h' _ out => ⟨h', ?_⟩
  rw [Done, out, Proof.MlDsa.X86.KeyGen.sponge_H, h.roBytes hp' hro (by rfl)]

theorem body_nosp (p : Params) : NoSp (body p) := NoSp.of_all (by kernel_rfl)

theorem body_fp (p : Params) : noFp (body p) = true := by kernel_rfl

/-- `vg_mldsa{44,65,87}_pk_tr` never write `esp`. -/
theorem pkTr_nosp (p : Params) : NoSp (pkTr p) := KeyGen.NoSp.leaf (body_nosp p)

/-! ## The contract -/

theorem pre_of {p : Params} {s₀ : State} (h : (Spec.MlDsa.pkTrContract p X86.abi 56).pre s₀) : TPre (YT p) s₀ := by
  sig_pre [Spec.MlDsa.pkTrContract, Spec.MlDsa.pkTrSig, X86.abi, X86.argSlots, X86.argVal, X86.argBytes] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21⟩ := h
  have hs : (⟨(E0 s₀).setWidth 64 - 56#64, 56⟩ : Region) = below (E0 s₀) 56 := by
    simp only [below]; rw [Taint.sub_setWidth h1]
  rw [hs] at h15 h16 h17 h18
  have c3 : ∀ i, i < (YT p).n → i = 0 ∨ i = 1 ∨ i = 2 := fun i hi => by
    simp only [YT, Lay.n, List.length_cons, List.length_nil] at hi; omega_using [hi]
  refine ⟨h1, by show 16 ≤ 56; decide, by simp only [YT, Lay.n, List.length_cons, List.length_nil]; omega, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, h18, ?_, by show 2 < 3; decide⟩
  · intro i hi hw
    rcases c3 i hi with rfl | rfl | rfl
    · rw [h3]; exact List.mem_singleton_self _
    all_goals simp [YT, Lay.awr] at hw
  · intro i hi hw
    rw [h4]
    rcases c3 i hi with rfl | rfl | rfl
    · simp [YT, Lay.awr] at hw
    all_goals simp [argR, Lay.alen, YT]
  · rw [h4]; simp [gR, Lay.n, YT]
  · intro i hi j hj hne _
    rcases c3 i hi with rfl | rfl | rfl <;> rcases c3 j hj with rfl | rfl | rfl
    all_goals first | exact absurd rfl hne | skip
    all_goals simp only [argR, Lay.alen, YT, List.getD_cons_zero, List.getD_cons_succ]
    exacts [h5, h6, h5.symm, h8, h6.symm, h8.symm]
  · intro i hi
    rcases c3 i hi with rfl | rfl | rfl <;> simp only [argR, gR, Lay.n, Lay.alen, YT, List.getD_cons_zero,
      List.getD_cons_succ, List.length_cons, List.length_nil]
    · exact h7.symm
    · exact h9.symm
    · exact h10.symm
  · intro i hi
    rcases c3 i hi with rfl | rfl | rfl <;> simp only [argR, Lay.alen, YT, List.getD_cons_zero, List.getD_cons_succ]
    · exact h11
    · exact h12
    · exact h13
  · intro i hi
    rcases c3 i hi with rfl | rfl | rfl <;> simp only [argR, Lay.alen, YT, List.getD_cons_zero, List.getD_cons_succ]
    · exact h15
    · exact h16
    · exact h17
  · intro i hi
    rcases c3 i hi with rfl | rfl | rfl <;> simp only [Lay.alen, YT, List.getD_cons_zero, List.getD_cons_succ]
    · exact h19
    · exact h20
    · exact h21

theorem pub_of {p : Params} {s₀ s₀' : State} (h : (Spec.MlDsa.pkTrContract p X86.abi 56).pub s₀ s₀') :
    TPub (YT p) lk s₀ s₀' := by
  sig_pub [Spec.MlDsa.pkTrContract, Spec.MlDsa.pkTrSig, X86.abi, X86.argSlots, X86.argVal, X86.argBytes] at h
  obtain ⟨e₁, e₂, e₃, e₄⟩ := h
  refine ⟨e₁, fun i hi => ?_, rfl⟩
  simp only [YT, Lay.n, List.length_cons, List.length_nil] at hi
  obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega_using [hi]
  exacts [e₂, e₃, e₄]

theorem addr0 (s₀ : State) (i : Nat) (l : Nat) : Buf.addr s₀ ⟨i, 0, l⟩ = (arg s₀ i).setWidth 64 := by
  simp only [Buf.addr, Buf.ptr, BitVec.add_zero]

/-- Memory with the arguments `0`, `0x1000` and `0x10000` at `0x5004`. -/
def satMem : Mem := fun a => if a = 0x5009 then 0x10 else if a = 0x500e then 1 else 0

/-- A state satisfying the precondition. -/
def pkTrSat (p : Params) : State :=
  satState satMem [⟨0, p.pkLen⟩] [⟨0x1000, 64⟩, ⟨0x10000, pkTrScratchWords * 8⟩, ⟨0x5004, 12⟩]

theorem pkTr_verified (p : Params) (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) :
    Verified X86.target (pkTr p) (Spec.MlDsa.pkTrContract p X86.abi 56) := by
  refine Piece.verified (((topLeaf (body_nosp p) (body_fp p) (body_piece hp)).pre_mono (fun _ h => pre_of h)
    fun _ _ _ _ h => pub_of h).mono (fun _ _ _ h => h) fun s₀ s' h₀ hq => ?_) ?_
  · obtain ⟨habi, -, -, s, hd, hm, -⟩ := hq
    refine ⟨habi, ?_⟩
    sig_post [Spec.MlDsa.pkTrContract, Spec.MlDsa.pkTrSig, X86.abi, X86.argSlots, X86.argVal, X86.argBytes]
    rw [argKeep (pre_of h₀) hm (k := 1) (l := 64) (by rcases hp with rfl | rfl | rfl <;> decide)]
    have r : Done p s₀ s := hd
    simp only [Done, addr0] at r
    exact r
  · rcases hp with rfl | rfl | rfl
    · exact ⟨pkTrSat mlDsa44, by sig_sat_check [Spec.MlDsa.pkTrContract, Spec.MlDsa.pkTrSig, X86.abi,
        X86.argSlots, X86.argVal, X86.argBytes, pkTrSat, satState, satMem]⟩
    · exact ⟨pkTrSat mlDsa65, by sig_sat_check [Spec.MlDsa.pkTrContract, Spec.MlDsa.pkTrSig, X86.abi,
        X86.argSlots, X86.argVal, X86.argBytes, pkTrSat, satState, satMem]⟩
    · exact ⟨pkTrSat mlDsa87, by sig_sat_check [Spec.MlDsa.pkTrContract, Spec.MlDsa.pkTrSig, X86.abi,
        X86.argSlots, X86.argVal, X86.argBytes, pkTrSat, satState, satMem]⟩

end VG.Proof.MlDsa.X86.PkTr

end

/-!
# ML-DSA's functions on x86 (32-bit), as emitted

ML-DSA's public functions keep secrets in the frames of the functions they
call, and none makes an indirect call. Each is emitted with its cleanup
(`Impl.MlDsa.X86.Fn`, `Impl.Scrub.X86.scrubAll`): a wipe of the stack its
contract reserves below `esp`, then the registers a callee may change
cleared, but the result's bits. Their postconditions read the memory on
return only within their outputs, and those of verification not at all
(`X86.Scrub.PostOut`, by `postOut_of_local`), stated once for the three
parameter sets. What the cleanup needs of the code (`X86.Scrub.scrubFSide`:
its frames and calls within the wipe, no indirect call, no MMX) is evaluated
once for each parameter set (`lit_decide`) when this module is built. The
theorems about the functions as emitted (`…_scrubbed`, by
`X86.Scrub.verifiedScrubbedAll`) are stated once, for the parameter set `p` of
the module `module` (`Inst`), which the registration binds.

The message functions call the functions on `μ` as they are verified,
without the cleanup, under names of their own (`Impl.MlDsa.X86.Sign.entryName`,
…): their own cleanup covers the frames of those calls.
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86.Scrub

open VG VG.X86 VG.X86.Scrub VG.Spec.MlDsa
open VG.Impl.MlDsa (KeyKind)
open VG.Proof.MlDsa.X86.KeyGen (NoSp.spSafe)

/-! ## The postconditions -/

/-- The `n` bytes at `q` read the memory only within a region at `q` of at
least `n` bytes. -/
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

theorem keyGenOut : PostOut (keyGenContract p X86.abi stack) ((keyGenSig p).retBits 32) :=
  postOut_of_local ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    match_len vs, hlen with
    | [seed, pk, sk, sc], _ =>
      simp only [keyGenSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      show Outcome _ r (Spec.Sha3.bytesAt m₂ pk p.pkLen, Spec.Sha3.bytesAt m₂ sk p.skLen)
      rw [bytesAt_of (Nat.le_refl _) hb.2.1, bytesAt_of (Nat.le_refl _) hb.2.2.1]
      exact h

theorem pkTrOut : PostOut (pkTrContract p X86.abi stack) ((pkTrSig p).retBits 32) :=
  postOut_of_local ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    match_len vs, hlen with
    | [pk, tr, sc], _ =>
      simp only [pkTrSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      show Spec.Sha3.bytesAt m₂ tr 64 = _
      rw [bytesAt_of (Nat.le_refl _) hb.2.1]
      exact h

theorem verifyOut : PostOut (verifyContract p X86.abi stack) ((verifySig p).retBits 32) :=
  postOut_of_local ScrubAbi.plain fun vs m m₁ m₂ r hlen _ h => by
    match_len vs, hlen with
    | [_, _, _, _], _ => exact h

theorem preparedVerifyOut :
    PostOut (Spec.MlDsa.matrixVerifyContract p X86.abi stack) ((Spec.MlDsa.matrixVerifySig p).retBits 32) :=
  postOut_of_local ScrubAbi.plain fun vs m m₁ m₂ r hlen _ h => by
    match_len vs, hlen with
    | [_, _, _, _], _ => exact h

theorem verifyMessageCachedOut :
    PostOut (verifyMessageCachedContract p X86.abi stack) ((verifyMessageCachedSig p).retBits 32) :=
  postOut_of_local ScrubAbi.plain fun vs m m₁ m₂ r hlen _ h => by
    match_len vs, hlen with
    | [_, _, _, _, _, _, _, _], _ => exact h

theorem preparedVerifyMessageOut :
    PostOut (matrixVerifyMessageContract p X86.abi stack) ((matrixVerifyMessageSig p).retBits 32) :=
  postOut_of_local ScrubAbi.plain fun vs m m₁ m₂ r hlen _ h => by
    match_len vs, hlen with
    | [_, _, _, _, _, _, _, _], _ => exact h

end

section
open VG.Proof.MlDsa.Sign.Wiped
variable (p : Params) (stack : Nat)

theorem signOutK :
    PostOut (Proof.MlDsa.Sign.signContractK p (signZeros p) X86.abi stack) ((signSig p).retBits 32) :=
  postOut_of_local ScrubAbi.plain (sign_readsK p 32).onExit

theorem preparedSignOutK :
    PostOut (Proof.MlDsa.Sign.matrixSignContractK p (matrixSignZeros p) X86.abi stack)
      ((matrixSignSig p).retBits 32) :=
  postOut_of_local ScrubAbi.plain (matrixSign_readsK p 32).onExit

theorem signMessageOutK :
    PostOut (Proof.MlDsa.Sign.signMessageContractK p (messageZeros p) X86.abi stack)
      ((signMessageSig p).retBits 32) :=
  postOut_of_local ScrubAbi.plain (signMessage_readsK p 32).onExit

theorem preparedSignMessageOutK :
    PostOut (Proof.MlDsa.Sign.matrixSignMessageContractK p (matrixMessageZeros p) X86.abi stack)
      ((matrixSignMessageSig p).retBits 32) :=
  postOut_of_local ScrubAbi.plain (matrixSignMessage_readsK p 32).onExit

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
    PostOut (Prepare.publicContract p X86.abi stack) ((preparePublicKeyMatrixSig p).retBits 32) :=
  postOut_of_local ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    match_len vs, hlen with
    | [pk, prep, sc], _ =>
      simp only [preparePublicKeyMatrixSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      exact prepared_agree (key_lt h3 .verifying) hb.2.1 h

/-- `secretContract`'s postcondition reads the memory on return only within the buffers. -/
theorem prepareSecret_local (h3 : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) :
    ∀ vs m m₁ m₂ (r : BitVec ((prepareSecretKeyMatrixSig p).retBits 32)),
      vs.length = ((prepareSecretKeyMatrixSig p).words 32).length →
      (∀ b ∈ Sig.bufs (prepareSecretKeyMatrixSig p).params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply ((prepareSecretKeyMatrixSig p).words 32) (α := Mem → Mem → BitVec _ → Prop)
        (fun sk prep _ m m' _ => Prepare.Prepared p .signing (Spec.Sha3.bytesAt m sk p.skLen) m' prep) vs m m₁ r →
      Curry.apply ((prepareSecretKeyMatrixSig p).words 32) (α := Mem → Mem → BitVec _ → Prop)
        (fun sk prep _ m m' _ => Prepare.Prepared p .signing (Spec.Sha3.bytesAt m sk p.skLen) m' prep) vs m m₂ r :=
  fun vs m m₁ m₂ r hlen hb h => by
    match_len vs, hlen with
    | [sk, prep, sc], _ =>
      simp only [prepareSecretKeyMatrixSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      exact prepared_agree (key_lt h3 .signing) hb.2.1 h

theorem prepareSecretOut (h3 : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) (stack : Nat) :
    PostOut (Prepare.secretContract p X86.abi stack) ((prepareSecretKeyMatrixSig p).retBits 32) :=
  postOut_of_local ScrubAbi.plain (prepareSecret_local h3)

theorem ofRaw_le (x : BitVec 64) : ((ArgWord.int X86.abi.ptrBits).ofRaw x).toNat ≤ x.toNat := by
  simp only [ArgWord.ofRaw, BitVec.toNat_setWidth]
  exact Nat.mod_le _ _

/-! ## The parameter sets -/

/-- The parameter set `p` of the module `module`, which names the functions
the code calls. -/
def Inst (p : Params) (module : String) : Prop :=
  (p = mlDsa44 ∧ module = "mldsa44") ∨ (p = mlDsa65 ∧ module = "mldsa65") ∨ (p = mlDsa87 ∧ module = "mldsa87")

theorem Inst.params {module : String} (h : Inst p module) : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87 := by
  rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
  exacts [.inl rfl, .inr (.inl rfl), .inr (.inr rfl)]

theorem Inst.mem {module : String} (h : Inst p module) : p ∈ Message.params := by
  simp only [Message.params, List.mem_cons, List.not_mem_nil, or_false]; exact h.params

/-- The three parameter sets, each of its module, as the registration binds them. -/
theorem inst44 : Inst mlDsa44 "mldsa44" := .inl ⟨rfl, rfl⟩
theorem inst65 : Inst mlDsa65 "mldsa65" := .inr (.inl ⟨rfl, rfl⟩)
theorem inst87 : Inst mlDsa87 "mldsa87" := .inr (.inr ⟨rfl, rfl⟩)

/-! ### Signing a message, a call of the shared code -/

/-- `signSat` meets `signMessageContract`'s precondition with 224 bytes of stack. -/
theorem signMessage_sat224 (hp : p ∈ Message.params) : ∃ s, (signMessageContract p X86.abi 224).pre s ∧ Room 1024 s := by
  simp only [Message.params, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact ⟨Message.signSat mlDsa44, by sig_sat_check [signMessageContract, signMessageSig, X86.abi, X86.argSlots,
      X86.argVal, X86.argBytes, Message.signSat, Proof.MlKem.X86.satState, Message.satMemS], by decide⟩
  · exact ⟨Message.signSat mlDsa65, by sig_sat_check [signMessageContract, signMessageSig, X86.abi, X86.argSlots,
      X86.argVal, X86.argBytes, Message.signSat, Proof.MlKem.X86.satState, Message.satMemS], by decide⟩
  · exact ⟨Message.signSat mlDsa87, by sig_sat_check [signMessageContract, signMessageSig, X86.abi, X86.argSlots,
      X86.argVal, X86.argBytes, Message.signSat, Proof.MlKem.X86.satState, Message.satMemS], by decide⟩

/-- `matrixSignMessageContract`'s precondition can hold with 224 bytes of stack. -/
theorem signPrepared_sat224 (hp3 : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) :
    ∃ s, (matrixSignMessageContract p X86.abi 224).pre s ∧ Room 1024 s := by
  have hk := Message.satMemSM_holds hp3
  refine ⟨Proof.MlKem.X86.satState (Message.satMemSM p) [⟨0x200000, matrixSecretKeyBytes p⟩, ⟨0x2000, 0⟩,
    ⟨0x2000, 0⟩, ⟨0x3000, 32⟩] [⟨0x6000, p.sigLen⟩, ⟨0x10000, Message.mScrLen p .matrix⟩, ⟨0x5004, 32⟩], ?_, ?room⟩
  case room => rcases hp3 with rfl | rfl | rfl <;> decide
  have a0 : ∀ τ : State, τ.mem = Message.satMemSM p → τ.gpr .esp = 0x5000 →
      arg τ 0 = 0x200000 ∧ arg τ 1 = 0x2000 ∧ arg τ 2 = 0 ∧ arg τ 3 = 0x2000 ∧ arg τ 4 = 0 ∧ arg τ 5 = 0x3000 ∧
        arg τ 6 = 0x6000 ∧ arg τ 7 = 0x10000 := by
    intro τ e he
    simp only [arg, argAddr, e, he]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      rw [Mem.readW_congr (m' := Message.satMemSM0) fun j hj => secretMem_low (Message.keys_fit hp3).1 ?_]
    all_goals first | kernel_rfl | (revert hj; revert j; decide)
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩ := a0 (Proof.MlKem.X86.satState (Message.satMemSM p)
    [⟨0x200000, matrixSecretKeyBytes p⟩, ⟨0x2000, 0⟩, ⟨0x2000, 0⟩, ⟨0x3000, 32⟩]
    [⟨0x6000, p.sigLen⟩, ⟨0x10000, Message.mScrLen p .matrix⟩, ⟨0x5004, 32⟩]) rfl rfl
  have ag : argAddr (Proof.MlKem.X86.satState (Message.satMemSM p) [⟨0x200000, matrixSecretKeyBytes p⟩, ⟨0x2000, 0⟩,
    ⟨0x2000, 0⟩, ⟨0x3000, 32⟩] [⟨0x6000, p.sigLen⟩, ⟨0x10000, Message.mScrLen p .matrix⟩, ⟨0x5004, 32⟩]) 0 = 0x5004 := rfl
  sig_pre [matrixSignMessageContract, matrixSignMessageSig, X86.abi, X86.argSlots, X86.argVal, X86.argBytes]
  simp only [b0, b1, b2, b3, b4, b5, b6, b7, ag]
  rcases hp3 with rfl | rfl | rfl
  all_goals
    and_intros
    all_goals first
      | exact hk
      | exact Region.disjoint_of_sep (by decide +kernel)
      | decide +kernel

/-- The code that prepares a signing key, verified with 96 bytes of stack, called
with its arguments (`callFwd`): verified with 128. -/
theorem prepareFwd_verified (h3 : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) {c : Prog isa}
    (hv : Verified X86.target c (Prepare.secretContract p X86.abi 96)) (hc : NoSp c) (hd : stackUse c ≤ 96)
    (name : String) :
    Verified X86.target (Impl.CallFwd.X86.callFwd 3 name c) (Prepare.secretContract p X86.abi 128) := by
  have e : slots (prepareSecretKeyMatrixSig p) = 3 := rfl
  have h := Verified.callFwd (sig := prepareSecretKeyMatrixSig p) (name := name) hv rfl hc hd (by rw [e]; decide)
    (fun vs _ _ hl _ _ => by
      match_len vs, hl with
      | [_, _, _], _ => trivial)
    (fun vs m₁ m₂ m' r hl hb h => by
      match_len vs, hl with
      | [sk, prep, sc], _ =>
        simp only [prepareSecretKeyMatrixSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, Elem.size, Nat.mul_one] at hb
        have hk := bytesAt_of (n := p.skLen) (Nat.le_refl _) hb.1
        exact show Prepare.Prepared p .signing (Spec.Sha3.bytesAt m₂ sk p.skLen) m' prep from hk ▸ h)
    (prepareSecret_local h3)
    (by rw [e]; exact PreparedKey.secret_sat (.inr rfl) h3)
    (fun vs m₁ m₂ hl hb => by
      match_len vs, hl with
      | [sk, prep, sc], _ =>
        simp only [prepareSecretKeyMatrixSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, Elem.size, Nat.mul_one] at hb
        exact congrArg (fun b => leakBytes (skDecode p b).1) (bytesAt_of (n := p.skLen) (Nat.le_refl _) hb.1).symm)
  rw [e] at h
  exact h

/-- What `verifiedScrubbedAll` needs of `callFwd`'s code, from its callee's. -/
theorem fwd_side {c : Prog isa} {name : String} {m W : Nat}
    (hc : (Impl.CallWipe.X86.copyArgs (Impl.CallWipe.X86.frameSize m) m).all (fun i => !i.isMmx) = true)
    (h4 : (W + Impl.CallWipe.X86.frameSize m + 4) % 4 = 0)
    (h : scrubFSide c [] W = true) :
    scrubFSide (Impl.CallFwd.X86.callFwd m name c) [] (W + Impl.CallWipe.X86.frameSize m + 4) = true := by
  obtain ⟨hs, ht, hm, -, hfp⟩ := of_scrubFSide h
  refine scrubFSide_iff.mpr ⟨?_, ?_, ?_, ⟨by omega_using [], h4⟩, ?_⟩
  · rw [stackUse_callFwd]
    rw [Nat.add_right_comm W]
    exact Nat.add_le_add_right (Nat.add_le_add_right hs 4) _
  · simpa [tablesCall, Impl.CallFwd.X86.callFwd, inames] using ht
  · simp only [Impl.CallFwd.X86.callFwd, Code.allInstrs, hm, Bool.and_true]
    have e : ∀ l : List Instr, List.rec true (fun i _ ih => !i.isMmx && ih) l = l.all fun i => !i.isMmx := fun l => by
      induction l with
      | nil => rfl
      | cons _ _ ih => rw [List.all_cons, ← ih]
    exact (Bool.and_true _).trans ((congrArg (true && ·) (e _)).trans hc)
  · exact fpOk_frame (by rw [fpOk_seq, copyArgs_fp, fpOk_call, hfp]; rfl)


/-! ### Wiping `scratch`

Each signing function calls its code, then zeroes the whole of `scratch` (`Fn.wiped`, `wipedV`): it meets the
contract with `scratch` left zero, with the frame and the return address more stack (32 bytes for the functions on
`μ`, 48 for the message functions). -/

private theorem zeroize_noSp : NoSp Impl.Zeroize.X86.zeroize := NoSp.of_all (by lit_decide)

private theorem zeroize_stack : stackUse Impl.Zeroize.X86.zeroize ≤ 0 := by lit_decide

private theorem zeroize_side : Impl.Zeroize.X86.zeroize.allInstrs (fun i => !i.isMmx) = true ∧
    inames Impl.Zeroize.X86.zeroize = [] ∧ fpOk Impl.Zeroize.X86.zeroize = true := by
  refine ⟨?_, ?_, ?_⟩ <;> lit_decide

/-- What `verifiedScrubbedAll` needs of `Fn.wiped`'s code, from its callee's. -/
theorem wipe_side {c : Prog isa} {name : String} {m j n W : Nat}
    (hc : (Impl.CallWipe.X86.copyArgs (Impl.CallWipe.X86.frameSize m) m).all (fun i => !i.isMmx) = true)
    (h4 : (W + Impl.CallWipe.X86.frameSize m + 4) % 4 = 0)
    (h : scrubFSide c [] W = true) :
    scrubFSide (Impl.MlDsa.X86.Fn.wiped m j n name c) [] (W + Impl.CallWipe.X86.frameSize m + 4) = true := by
  obtain ⟨hs, ht, hm, -, hfp⟩ := of_scrubFSide h
  obtain ⟨hzm, hzi, hzf⟩ := zeroize_side
  refine scrubFSide_iff.mpr ⟨?_, ?_, ?_, ⟨by omega_using [], h4⟩, ?_⟩
  · rw [Impl.MlDsa.X86.Fn.wiped, stackUse_callWipe]
    have := zeroize_stack
    rw [Nat.add_right_comm W]
    exact Nat.add_le_add_right (Nat.max_le.mpr ⟨Nat.add_le_add_right hs 4, by omega_using [this]⟩) _
  · simpa [tablesCall, Impl.MlDsa.X86.Fn.wiped, Impl.CallWipe.X86.callWipe, inames, hzi] using ht
  · have e : ∀ l : List Instr, List.rec true (fun i _ ih => !i.isMmx && ih) l = l.all fun i => !i.isMmx := fun l => by
      induction l with
      | nil => rfl
      | cons _ _ ih => rw [List.all_cons, ← ih]
    simp only [Impl.MlDsa.X86.Fn.wiped, Impl.CallWipe.X86.callWipe, Code.allInstrs, hm, hzm, e, hc,
      Bool.true_and]
    rfl
  · exact callWipe_fpOk hfp hzf

open VG.Proof.MlDsa.Sign.Wiped (Reads Wipes) in
/-- Signing's code `body`, verified with `S` bytes of stack, called by `Fn.wiped`, which then zeroes the `n` bytes of
`scratch`, argument `i` in slot `j` of `m`: verified with `S + frameSize m + 4`, and with `post'`, `post` with those
bytes zero. -/
private theorem wipedV {sg : Sig} {pre : Curry (sg.words 32) (Mem → Prop)} {post post' : sg.Post 32} {wa : Bool}
    {leak : Option (Curry (sg.words 32) (Mem → List Nat))} {i kk n m j : Nat} {name : String} {body : Prog isa}
    (S : Nat) (h : Verified X86.target body (sg.contract X86.abi pre post wa S leak))
    (hr : Reads 32 sg pre post leak) (hw : Wipes 32 sg post post' i kk n) (hsp : NoSp body) (hd : stackUse body ≤ S)
    (hsat : ∃ s, (sg.contract X86.abi pre post' wa (S + Impl.CallWipe.X86.frameSize m + 4) leak).pre s)
    (hm : slots sg = m) (hj : j = (argSlots (widths sg) 0).getD i 0) (hl : Sig.noLists sg.params = true)
    (hn : n < 2 ^ 32) (hB : Impl.CallWipe.X86.frameSize m < 4096 := by decide) :
    Verified X86.target (Impl.MlDsa.X86.Fn.wiped m j n name body)
      (sg.contract X86.abi pre post' wa (S + Impl.CallWipe.X86.frameSize m + 4) leak) := by
  subst hm
  obtain ⟨ps₁, ps₂, nm, hps, hi⟩ := hw.params
  exact Verified.callWipe' h Proof.Zeroize.X86.verified hl hps hi hj hw.le hn hB hsp hd zeroize_noSp zeroize_stack
    (Nat.zero_le _) hr.onPre hr.onPost hw.out hw.wiped hsat hr.onLeak

/-- `signContract`'s precondition can hold with 168 bytes of stack. -/
theorem sign_sat168 (h3 : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) : ∃ s, (signContract p X86.abi 168).pre s ∧ Room 1024 s := by
  rcases h3 with rfl | rfl | rfl
  · refine ⟨Proof.MlKem.X86.satState SignEntry.satMem [⟨0, 2560⟩, ⟨0x2000, 64⟩, ⟨0x3000, 32⟩]
      [⟨0x8000, 2420⟩, ⟨0x10000, scratchWords mlDsa44 * 8⟩, ⟨0x5004, 20⟩], ?_, by decide⟩
    sig_sat_check [signContract, signSig, X86.abi, X86.argSlots, X86.argVal, X86.argBytes]
  · refine ⟨Proof.MlKem.X86.satState SignEntry.satMem [⟨0, 4032⟩, ⟨0x2000, 64⟩, ⟨0x3000, 32⟩]
      [⟨0x8000, 3309⟩, ⟨0x10000, scratchWords mlDsa65 * 8⟩, ⟨0x5004, 20⟩], ?_, by decide⟩
    sig_sat_check [signContract, signSig, X86.abi, X86.argSlots, X86.argVal, X86.argBytes]
  · refine ⟨Proof.MlKem.X86.satState SignEntry.satMem [⟨0, 4896⟩, ⟨0x2000, 64⟩, ⟨0x3000, 32⟩]
      [⟨0x8000, 4627⟩, ⟨0x10000, scratchWords mlDsa87 * 8⟩, ⟨0x5004, 20⟩], ?_, by decide⟩
    sig_sat_check [signContract, signSig, X86.abi, X86.argSlots, X86.argVal, X86.argBytes]

/-- `matrixSignContract`'s precondition can hold with 168 bytes of stack. -/
theorem signPrepared_sat168 (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) :
    ∃ s, (matrixSignContract p X86.abi 168).pre s ∧ Room 1024 s := by
  refine ⟨Proof.MlKem.X86.satState (SignEntry.satMemM p) [⟨0x200000, matrixSecretKeyBytes p⟩, ⟨0x2000, 64⟩,
    ⟨0x3000, 32⟩] [⟨0x8000, p.sigLen⟩, ⟨0x10000, matrixScratchWords p * 8⟩, ⟨0x5004, 20⟩], ?_, ?room⟩
  case room => rcases hp with rfl | rfl | rfl <;> decide
  have hk := SignEntry.satMemM_holds hp
  have a0 : ∀ τ : State, τ.mem = (SignEntry.satMemM p) → τ.gpr .esp = 0x5000 →
      arg τ 0 = 0x200000 ∧ arg τ 1 = 0x2000 ∧ arg τ 2 = 0x3000 ∧ arg τ 3 = 0x8000 ∧ arg τ 4 = 0x10000 := by
    intro τ e he
    simp only [arg, argAddr, e, he]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      rw [Mem.readW_congr (m' := SignEntry.satMemM0) fun j hj =>
        VG.Proof.MlDsa.secretMem_low (SignEntry.satMemM_lt hp) ?_]
    all_goals first | kernel_rfl | (revert hj; revert j; decide)
  obtain ⟨b0, b1, b2, b3, b4⟩ := a0 (Proof.MlKem.X86.satState (SignEntry.satMemM p)
    [⟨0x200000, matrixSecretKeyBytes p⟩, ⟨0x2000, 64⟩, ⟨0x3000, 32⟩]
    [⟨0x8000, p.sigLen⟩, ⟨0x10000, matrixScratchWords p * 8⟩, ⟨0x5004, 20⟩]) rfl rfl
  have ag : argAddr (Proof.MlKem.X86.satState (SignEntry.satMemM p) [⟨0x200000, matrixSecretKeyBytes p⟩,
    ⟨0x2000, 64⟩, ⟨0x3000, 32⟩] [⟨0x8000, p.sigLen⟩, ⟨0x10000, matrixScratchWords p * 8⟩, ⟨0x5004, 20⟩]) 0 =
      0x5004 := rfl
  sig_pre [matrixSignContract, matrixSignSig, X86.abi, X86.argSlots, X86.argVal, X86.argBytes]
  simp only [b0, b1, b2, b3, b4, ag]
  rcases hp with rfl | rfl | rfl
  all_goals
    and_intros
    all_goals first
      | exact hk
      | exact Region.disjoint_of_sep (by decide +kernel)
      | decide +kernel

section
variable {module : String} (h : Inst p module)
include h

/-! ### The functions on `μ` and the message functions, as verified -/

theorem signFn : Message.SignFn p (Message.plainKey p.skLen) (Impl.MlDsa.X86.Sign.signOf p module) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [Message.sign44Fn, Message.sign65Fn, Message.sign87Fn]

theorem signPreparedFn : Message.SignFn p (Message.secretKey p) (Impl.MlDsa.X86.Sign.signPreparedOf p module) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [Message.signPrepared44Fn, Message.signPrepared65Fn, Message.signPrepared87Fn]

theorem verifyFn : Message.VerifyFn p (Message.plainKey p.pkLen) (Impl.MlDsa.X86.Verify.verifyOf p module) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [Message.verify44Fn, Message.verify65Fn, Message.verify87Fn]

theorem verifyPreparedFn : Message.VerifyFn p (Message.publicKey p) (Impl.MlDsa.X86.Verify.verifyPreparedOf p module) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [Message.verifyPrepared44Fn, Message.verifyPrepared65Fn, Message.verifyPrepared87Fn]

theorem sign_verified :
    Verified X86.target (Impl.MlDsa.X86.Sign.signOf p module) (signContract p X86.abi 136) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [Message.sign44_verified, Message.sign65_verified, Message.sign87_verified]

theorem signPrepared_verified :
    Verified X86.target (Impl.MlDsa.X86.Sign.signPreparedOf p module) (matrixSignContract p X86.abi 136) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [Message.signPrepared44_verified, Message.signPrepared65_verified, Message.signPrepared87_verified]

theorem verify_verified :
    Verified X86.target (Impl.MlDsa.X86.Verify.verifyOf p module) (verifyContract p X86.abi 136) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [Message.verify44_verified, Message.verify65_verified, Message.verify87_verified]

theorem verifyPrepared_verified :
    Verified X86.target (Impl.MlDsa.X86.Verify.verifyPreparedOf p module) (matrixVerifyContract p X86.abi 136) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [Message.verifyPrepared44_verified, Message.verifyPrepared65_verified, Message.verifyPrepared87_verified]

theorem signMessage_verified :
    Verified X86.target
      (Impl.MlDsa.X86.Message.signMessage (Impl.MlDsa.X86.Sign.entryName module) (Impl.MlDsa.X86.Sign.signOf p module) p)
      (signMessageContract p X86.abi 176) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [Message.signMessage44_verified, Message.signMessage65_verified, Message.signMessage87_verified]

theorem preparedSignMessage_verified :
    Verified X86.target
      (Impl.MlDsa.X86.Message.signMessage (Impl.MlDsa.X86.Sign.preparedEntryName module)
        (Impl.MlDsa.X86.Sign.signPreparedOf p module) p .matrix)
      (matrixSignMessageContract p X86.abi 176) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [Message.signMessagePrepared44_verified, Message.signMessagePrepared65_verified,
    Message.signMessagePrepared87_verified]

theorem verifyMessageCached_verified :
    Verified X86.target
      (Impl.MlDsa.X86.Message.verifyMessageCached (Impl.MlDsa.X86.Verify.entryName module)
        (Impl.MlDsa.X86.Verify.verifyOf p module) p)
      (verifyMessageCachedContract p X86.abi 172) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [Message.verifyMessageCached44_verified, Message.verifyMessageCached65_verified,
    Message.verifyMessageCached87_verified]

theorem preparedVerifyMessage_verified :
    Verified X86.target
      (Impl.MlDsa.X86.Message.verifyMessageCached (Impl.MlDsa.X86.Verify.preparedEntryName module)
        (Impl.MlDsa.X86.Verify.verifyPreparedOf p module) p .matrix)
      (matrixVerifyMessageContract p X86.abi 172) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [Message.verifyMessagePrepared44_verified, Message.verifyMessagePrepared65_verified,
    Message.verifyMessagePrepared87_verified]

/-! ### What the cleanup needs of the code -/

omit h in
private theorem core_side {f : Prog isa} (hf : calleeSide f 136 = true) :
    scrubFSide f [] 136 = true := by
  rw [calleeSide_iff, calleeOk_iff] at hf
  exact scrubFSide_iff.mpr ⟨hf.1, tablesCall_of_noIcall hf.2.1 _, hf.2.2.1, by decide, hf.2.2.2⟩

omit h in
/-- What the cleanups need of the code of the functions of the parameter set `p`. -/
private noncomputable def sideOf (p : Params) (module : String) : Bool :=
  calleeSide (Impl.MlDsa.X86.Sign.signOf p module) 136 &&
  calleeSide (Impl.MlDsa.X86.Sign.signPreparedOf p module) 136 &&
  calleeSide (Impl.MlDsa.X86.Verify.verifyOf p module) 136 &&
  calleeSide (Impl.MlDsa.X86.Verify.verifyPreparedOf p module) 136 &&
  scrubFSide (Impl.MlDsa.X86.KeyGen.keyGen Impl.MlDsa.X86.KeyGen.prims p) [] 96 &&
  scrubFSide (Impl.MlDsa.X86.PkTr.pkTr p) [] 56 &&
  scrubFSide (Impl.MlDsa.X86.PreparedKey.prepare Impl.MlDsa.X86.Verify.prims p .verifying) [] 96 &&
  scrubFSide (Impl.MlDsa.X86.PreparedKey.prepare Impl.MlDsa.X86.Verify.prims p .signing) [] 96

omit h in
/-- The functions of the three parameter sets, in one check: they share code,
which the kernel then evaluates once. -/
private theorem sides : (sideOf mlDsa44 "mldsa44" && sideOf mlDsa65 "mldsa65" && sideOf mlDsa87 "mldsa87") = true := by
  lit_decide

private theorem side : sideOf p module = true := by
  have hs := sides
  rw [Bool.and_eq_true, Bool.and_eq_true] at hs
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [hs.1.1, hs.1.2, hs.2]

private theorem side_parts :
    (((((((calleeSide (Impl.MlDsa.X86.Sign.signOf p module) 136 = true ∧
      calleeSide (Impl.MlDsa.X86.Sign.signPreparedOf p module) 136 = true) ∧
      calleeSide (Impl.MlDsa.X86.Verify.verifyOf p module) 136 = true) ∧
      calleeSide (Impl.MlDsa.X86.Verify.verifyPreparedOf p module) 136 = true) ∧
      scrubFSide (Impl.MlDsa.X86.KeyGen.keyGen Impl.MlDsa.X86.KeyGen.prims p) [] 96 = true) ∧
      scrubFSide (Impl.MlDsa.X86.PkTr.pkTr p) [] 56 = true) ∧
      scrubFSide (Impl.MlDsa.X86.PreparedKey.prepare Impl.MlDsa.X86.Verify.prims p .verifying) [] 96 = true) ∧
      scrubFSide (Impl.MlDsa.X86.PreparedKey.prepare Impl.MlDsa.X86.Verify.prims p .signing) [] 96 = true) := by
  have hs := side h
  simp only [sideOf, Bool.and_eq_true] at hs
  exact hs

private theorem sign_callee : calleeSide (Impl.MlDsa.X86.Sign.signOf p module) 136 = true :=
  (side_parts h).1.1.1.1.1.1.1

theorem sign_side : scrubFSide (Impl.MlDsa.X86.Sign.signOf p module) [] 136 = true :=
  core_side (sign_callee h)

private theorem signPrepared_callee : calleeSide (Impl.MlDsa.X86.Sign.signPreparedOf p module) 136 = true :=
  (side_parts h).1.1.1.1.1.1.2

theorem signPrepared_side : scrubFSide (Impl.MlDsa.X86.Sign.signPreparedOf p module) [] 136 = true :=
  core_side (signPrepared_callee h)

private theorem verify_callee : calleeSide (Impl.MlDsa.X86.Verify.verifyOf p module) 136 = true :=
  (side_parts h).1.1.1.1.1.2

theorem verify_side : scrubFSide (Impl.MlDsa.X86.Verify.verifyOf p module) [] 136 = true :=
  core_side (verify_callee h)

private theorem verifyPrepared_callee : calleeSide (Impl.MlDsa.X86.Verify.verifyPreparedOf p module) 136 = true :=
  (side_parts h).1.1.1.1.2

theorem verifyPrepared_side : scrubFSide (Impl.MlDsa.X86.Verify.verifyPreparedOf p module) [] 136 = true :=
  core_side (verifyPrepared_callee h)

omit h in
private theorem signMessage_of_callee (params : Params) (kf : Impl.MlDsa.KeyForm) (n : String) (f : Prog isa)
    (hf : calleeSide f 136 = true) :
    scrubFSide (Impl.MlDsa.X86.Message.signMessage n f params kf) [] 176 = true := by
  apply scrubFSide_of_fillB (a := Impl.MlDsa.X86.Message.signMessage "" (holeStub 136) params kf)
  · fillB_calls
  · kernel_rfl

omit h in
private theorem verifyMessageCached_of_callee (params : Params) (kf : Impl.MlDsa.KeyForm) (n : String) (f : Prog isa)
    (hf : calleeSide f 136 = true) :
    scrubFSide (Impl.MlDsa.X86.Message.verifyMessageCached n f params kf) [] 172 = true := by
  apply scrubFSide_of_fillB (a := Impl.MlDsa.X86.Message.verifyMessageCached "" (holeStub 136) params kf)
  · fillB_calls
  · kernel_rfl

theorem signMessage_side :
    scrubFSide (Impl.MlDsa.X86.Message.signMessage (Impl.MlDsa.X86.Sign.entryName module)
      (Impl.MlDsa.X86.Sign.signOf p module) p) [] 176 = true :=
  signMessage_of_callee p _ _ _ (sign_callee h)

theorem preparedSignMessage_side :
    scrubFSide (Impl.MlDsa.X86.Message.signMessage (Impl.MlDsa.X86.Sign.preparedEntryName module)
      (Impl.MlDsa.X86.Sign.signPreparedOf p module) p .matrix) [] 176 = true :=
  signMessage_of_callee p _ _ _ (signPrepared_callee h)

open VG.Proof.MlDsa.Sign.Wiped in
/-- `sign_message`'s code, then the wipe of `scratch` (`Fn.messageWiped`): the hedged function and the internal one
the deterministic function calls. -/
theorem messageWiped_verified :
    Verified X86.target (Impl.MlDsa.X86.Fn.messageWiped p module)
      (Proof.MlDsa.Sign.signMessageContractK p (messageZeros p) X86.abi 224) :=
  wipedV 176 (signMessage_verified h) (signMessage_reads _ _) (signMessage_wipes _ _)
    (Message.signMessage_nosp p (signFn h).nosp) (of_scrubFSide (signMessage_side h)).1
    ((signMessage_sat224 (Inst.mem h)).imp fun _ h => h.1) rfl (by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)
    (by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)
    (by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)

open VG.Proof.MlDsa.Sign.Wiped in
/-- `messageWiped_verified`, with a matrix key. -/
theorem preparedMessageWiped_verified :
    Verified X86.target (Impl.MlDsa.X86.Fn.preparedMessageWiped p module)
      (Proof.MlDsa.Sign.matrixSignMessageContractK p (matrixMessageZeros p) X86.abi 224) :=
  wipedV 176 (preparedSignMessage_verified h) (matrixSignMessage_reads _ _) (matrixSignMessage_wipes _ _)
    (Message.signMessage_nosp p (signPreparedFn h).nosp) (of_scrubFSide (preparedSignMessage_side h)).1
    ((signPrepared_sat224 h.params).imp fun _ h => h.1) rfl (by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)
    (by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)
    (by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)

theorem messageWiped_noSp : NoSp (Impl.MlDsa.X86.Fn.messageWiped p module) :=
  callWipe_noSp (Message.signMessage_nosp p (signFn h).nosp) zeroize_noSp

theorem preparedMessageWiped_noSp : NoSp (Impl.MlDsa.X86.Fn.preparedMessageWiped p module) :=
  callWipe_noSp (Message.signMessage_nosp p (signPreparedFn h).nosp) zeroize_noSp

theorem messageWiped_side : scrubFSide (Impl.MlDsa.X86.Fn.messageWiped p module) [] 224 = true :=
  wipe_side (W := 176) (m := 8) (by decide) (by decide) (signMessage_side h)

theorem preparedMessageWiped_side : scrubFSide (Impl.MlDsa.X86.Fn.preparedMessageWiped p module) [] 224 = true :=
  wipe_side (W := 176) (m := 8) (by decide) (by decide) (preparedSignMessage_side h)

theorem signWiped_noSp :
    NoSp (Impl.MlDsa.X86.Fn.wiped 5 4 (8 * scratchWords p) (Impl.MlDsa.X86.Sign.entryName module)
      (Impl.MlDsa.X86.Sign.signOf p module)) :=
  callWipe_noSp (signFn h).nosp zeroize_noSp

theorem signPreparedWiped_noSp :
    NoSp (Impl.MlDsa.X86.Fn.wiped 5 4 (8 * matrixScratchWords p) (Impl.MlDsa.X86.Sign.preparedEntryName module)
      (Impl.MlDsa.X86.Sign.signPreparedOf p module)) :=
  callWipe_noSp (signPreparedFn h).nosp zeroize_noSp

theorem verifyMessageCached_side :
    scrubFSide (Impl.MlDsa.X86.Message.verifyMessageCached (Impl.MlDsa.X86.Verify.entryName module)
      (Impl.MlDsa.X86.Verify.verifyOf p module) p) [] 172 = true :=
  verifyMessageCached_of_callee p _ _ _ (verify_callee h)

theorem preparedVerifyMessage_side :
    scrubFSide (Impl.MlDsa.X86.Message.verifyMessageCached (Impl.MlDsa.X86.Verify.preparedEntryName module)
      (Impl.MlDsa.X86.Verify.verifyPreparedOf p module) p .matrix) [] 172 = true :=
  verifyMessageCached_of_callee p _ _ _ (verifyPrepared_callee h)

end

section
variable (h3 : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87)
include h3

private theorem exists_inst : ∃ module, Inst p module := by
  rcases h3 with rfl | rfl | rfl
  exacts [⟨_, inst44⟩, ⟨_, inst65⟩, ⟨_, inst87⟩]

theorem keyGen_side :
    scrubFSide (Impl.MlDsa.X86.KeyGen.keyGen Impl.MlDsa.X86.KeyGen.prims p) [] 96 = true :=
  (side_parts (exists_inst h3).choose_spec).1.1.1.2

theorem pkTr_side : scrubFSide (Impl.MlDsa.X86.PkTr.pkTr p) [] 56 = true :=
  (side_parts (exists_inst h3).choose_spec).1.1.2

theorem preparePublic_side :
    scrubFSide (Impl.MlDsa.X86.PreparedKey.prepare Impl.MlDsa.X86.Verify.prims p .verifying) [] 96 = true :=
  (side_parts (exists_inst h3).choose_spec).1.2

theorem prepareSecret_side :
    scrubFSide (Impl.MlDsa.X86.PreparedKey.prepare Impl.MlDsa.X86.Verify.prims p .signing) [] 96 = true :=
  (side_parts (exists_inst h3).choose_spec).2

end

/-! ## The functions, as emitted

Each function with its cleanup (`Impl.MlDsa.X86.Fn`), of the parameter set
`p` of the module `module` (`name` is its `Api`'s): it meets its contract in
constant time and returns without secret residue (`VerifiedScrubbed`), which
is what its registration binds. -/

/-! ### The memory the contracts read on entry -/

/-- A contract that reads only the buffers (`Reads`), as `LocalContract`. -/
theorem reads_local {sg : Sig} {A : Abi isa} {pre : Curry (sg.words A.ptrBits) (Mem → Prop)}
    {post : sg.Post A.ptrBits} {leak : Option (Curry (sg.words A.ptrBits) (Mem → List Nat))}
    (h : Proof.MlDsa.Sign.Wiped.Reads A.ptrBits sg pre post leak) {K : Nat → Contract isa}
    (hK : ∃ wa, ∀ n, K n = sg.contract A pre post wa n leak := by exact ⟨_, fun _ => rfl⟩) :
    LocalContract A sg K := by
  obtain ⟨wa, hK⟩ := hK
  refine ⟨pre, post, wa, leak, hK, fun vs m m' hl hb => h.onPre vs m m' hl hb.1,
    fun vs m m' m₁ r hl hb _ _ => h.onPost vs m m' m₁ r hl hb.1,
    fun vs m m₁ m₂ r hl hb _ => h.onExit vs m m₁ m₂ r hl hb, fun g hg vs m m' hl hb _ => ?_⟩
  subst hg
  exact h.onLeak vs m m' hl hb.1

section
variable (p : Params)

private theorem keyGen_local : LocalContract X86.abi (keyGenSig p) fun n => keyGenContract p X86.abi n := by
  x86_entry_local [keyGenSig]

private theorem pkTr_local : LocalContract X86.abi (pkTrSig p) fun n => pkTrContract p X86.abi n := by
  x86_entry_local [pkTrSig]

private theorem verify_local : LocalContract X86.abi (verifySig p) fun n => verifyContract p X86.abi n := by
  x86_entry_local [verifySig]

private theorem matrixVerify_local : LocalContract X86.abi (matrixVerifySig p) fun n => matrixVerifyContract p X86.abi n := by
  entry_local [matrixVerifySig]
  all_goals
    have := VG.Proof.MlDsa.MatrixKey.len_le p p.pkLen
    have he : matrixPublicKeyWords p * 8 = matrixKeyBytes p p.pkLen := rfl
    have hn : Spec.MlDsa.n = 256 := rfl
    first
    | omega
    | (have := VG.Proof.MlDsa.MatrixKey.poly_le p p.pkLen (i := 0) ‹_ < p.k› (Nat.succ_pos _); omega)
    | (have := VG.Proof.MlDsa.MatrixKey.poly_le p p.pkLen ‹_ < p.k› (Nat.succ_lt_succ ‹_ < p.ℓ›); omega)

private theorem verifyMessageCached_local : LocalContract X86.abi (verifyMessageCachedSig p) fun n => verifyMessageCachedContract p X86.abi n := by
  x86_entry_local [verifyMessageCachedSig]

private theorem matrixVerifyMessage_local : LocalContract X86.abi (matrixVerifyMessageSig p) fun n => matrixVerifyMessageContract p X86.abi n := by
  entry_local [matrixVerifyMessageSig]
  all_goals
    have := VG.Proof.MlDsa.MatrixKey.len_le p p.pkLen
    have he : matrixPublicKeyWords p * 8 = matrixKeyBytes p p.pkLen := rfl
    simp only [BitVec.toNat_setWidth] at *
    have hn : Spec.MlDsa.n = 256 := rfl
    first
    | omega
    | (have := VG.Proof.MlDsa.MatrixKey.poly_le p p.pkLen (i := 0) ‹_ < p.k› (Nat.succ_pos _); omega)
    | (have := VG.Proof.MlDsa.MatrixKey.poly_le p p.pkLen ‹_ < p.k› (Nat.succ_lt_succ ‹_ < p.ℓ›); omega)

private theorem public_local (h3 : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) :
    LocalContract X86.abi (preparePublicKeyMatrixSig p) fun n => Prepare.publicContract p X86.abi n := by
  refine ⟨_, _, _, _, fun _ => rfl, fun _ _ _ _ _ h => by erw [Curry.apply_const] at h ⊢; exact h,
    fun vs m m' m₁ r hl hb _ _ h => ?_, fun vs m m₁ m₂ r hl hb _ h => ?_, fun g hg vs m m' hl hb _ => ?_⟩
  all_goals
    match vs, hl with
    | [k, prep, sc], _ => ?_
  · have hb := hb.1
    simp only [EntryLocal.Agree, preparePublicKeyMatrixSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, Elem.size, Nat.mul_one] at hb
    have h : Prepare.Prepared p .verifying (Spec.Sha3.bytesAt m k p.pkLen) m₁ prep := h
    rw [← bytesAt_of (Nat.le_refl _) hb.1] at h
    exact h
  · simp only [EntryLocal.Agree, preparePublicKeyMatrixSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, Elem.size, Nat.mul_one] at hb
    exact prepared_agree (key_lt h3 .verifying) hb.2.1 h
  · cases hg
    have hb := hb.1
    simp only [EntryLocal.Agree, preparePublicKeyMatrixSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, Elem.size, Nat.mul_one] at hb
    exact congrArg (leakBytes) (bytesAt_of (n := p.pkLen) (Nat.le_refl _) hb.1).symm

private theorem secret_local (h3 : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) :
    LocalContract X86.abi (prepareSecretKeyMatrixSig p) fun n => Prepare.secretContract p X86.abi n := by
  refine ⟨_, _, _, _, fun _ => rfl, fun _ _ _ _ _ h => by erw [Curry.apply_const] at h ⊢; exact h,
    fun vs m m' m₁ r hl hb _ _ h => ?_, fun vs m m₁ m₂ r hl hb _ h => ?_, fun g hg vs m m' hl hb _ => ?_⟩
  all_goals
    match vs, hl with
    | [k, prep, sc], _ => ?_
  · have hb := hb.1
    simp only [EntryLocal.Agree, prepareSecretKeyMatrixSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, Elem.size, Nat.mul_one] at hb
    have h : Prepare.Prepared p .signing (Spec.Sha3.bytesAt m k p.skLen) m₁ prep := h
    rw [← bytesAt_of (Nat.le_refl _) hb.1] at h
    exact h
  · simp only [EntryLocal.Agree, prepareSecretKeyMatrixSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, Elem.size, Nat.mul_one] at hb
    exact prepared_agree (key_lt h3 .signing) hb.2.1 h
  · cases hg
    have hb := hb.1
    simp only [EntryLocal.Agree, prepareSecretKeyMatrixSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, Elem.size, Nat.mul_one] at hb
    exact congrArg (fun b => leakBytes (skDecode p b).1) (bytesAt_of (n := p.skLen) (Nat.le_refl _) hb.1).symm

end

section

/-- `vg_<module>_keygen`. -/
theorem keyGen_scrubbed (module name : String) (h3 : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) :
    VerifiedScrubbed X86.target (Impl.MlDsa.X86.Fn.keyGen p) (keyGenContract p X86.abi (96 + 32)) 32 :=
  framedWipedOf (keyGen_local p) (by rcases h3 with rfl | rfl | rfl <;> x86_frame_sat)
    (hc := (Frameable.of_scrub (keyGen_side h3) (NoSp.spSafe (KeyGen.keyGen_nosp p))).scrubAll _) (hm := rfl) (hp := rfl) <|
    verifiedScrubbedAll (api := keyGenApi p module name)
      { code := Impl.MlDsa.X86.KeyGen.keyGen Impl.MlDsa.X86.KeyGen.prims p
        verified := KeyGen.keyGen_verified KeyGen.prims_ok p h3
        spSafe := NoSp.spSafe (KeyGen.keyGen_nosp p) }
      (by exact keyGenOut p _) (keyGen_side h3)

/-- `vg_<module>_pk_tr`. -/
theorem pkTr_scrubbed (module name : String) (h3 : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) :
    VerifiedScrubbed X86.target (Impl.MlDsa.X86.Fn.pkTr p) (pkTrContract p X86.abi (56 + 32)) 0 :=
  framedWipedOf (pkTr_local p) (by rcases h3 with rfl | rfl | rfl <;> x86_frame_sat)
    (hc := (Frameable.of_scrub (pkTr_side h3) (NoSp.spSafe (PkTr.pkTr_nosp p))).scrubAll _) (hm := rfl) (hp := rfl) <|
    verifiedScrubbedAll (api := pkTrApi p module name)
      { code := Impl.MlDsa.X86.PkTr.pkTr p
        verified := PkTr.pkTr_verified p h3
        spSafe := NoSp.spSafe (PkTr.pkTr_nosp p) }
      (by exact pkTrOut p _) (pkTr_side h3)

/-- `prepare_verifying_key_matrix`, with what the key's flag is. -/
theorem preparePublicV (module name : String) (h3 : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) :
    VerifiedScrubbed X86.target (Impl.MlDsa.X86.Fn.prepareVerifying p) (Prepare.publicContract p X86.abi (96 + 32)) 0 :=
  framedWipedOf (public_local p h3) (by rcases h3 with rfl | rfl | rfl <;> x86_frame_sat)
    (hc := (Frameable.of_scrub (preparePublic_side h3) (NoSp.spSafe (PreparedKey.prepare_nosp Verify.prims_ok p .verifying))).scrubAll _) (hm := rfl) (hp := rfl) <|
    verifiedScrubbedAll (api := { preparePublicKeyMatrixApi p module name with
        contracts := some fun A st => Prepare.publicContract p A st })
      { code := Impl.MlDsa.X86.PreparedKey.prepare Impl.MlDsa.X86.Verify.prims p .verifying
        verified := PreparedKey.public_verified Message.prep_ok h3
        spSafe := NoSp.spSafe (PreparedKey.prepare_nosp Verify.prims_ok p .verifying) }
      (by exact preparePublicOut h3 _) (preparePublic_side h3)

/-- `prepare_signing_key_matrix`, with what the key's flag is. -/
theorem prepareSecretV (module name : String) (h3 : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) :
    VerifiedScrubbed X86.target (Impl.MlDsa.X86.Fn.prepareSigning p module) (Prepare.secretContract p X86.abi (128 + 32)) 0 :=
  framedWipedOf (secret_local p h3) (by rcases h3 with rfl | rfl | rfl <;> x86_frame_sat)
    (hc := (Frameable.of_scrub (fwd_side (by decide) (by decide) (prepareSecret_side h3)) (NoSp.spSafe (callFwd_noSp (PreparedKey.prepare_nosp Verify.prims_ok p .signing)))).scrubAll _) (hm := rfl) (hp := rfl) <|
    verifiedScrubbedAll (api := { prepareSecretKeyMatrixApi p module name with
        contracts := some fun A st => Prepare.secretContract p A st })
      { code := Impl.CallFwd.X86.callFwd 3 (Impl.MlDsa.X86.Sign.prepareName module)
          (Impl.MlDsa.X86.PreparedKey.prepare Impl.MlDsa.X86.Verify.prims p .signing)
        verified := prepareFwd_verified h3 (PreparedKey.secret_verified Message.prep_ok h3)
          (PreparedKey.prepare_nosp Verify.prims_ok p .signing) (of_scrubFSide (prepareSecret_side h3)).1 _
        spSafe := NoSp.spSafe (callFwd_noSp (PreparedKey.prepare_nosp Verify.prims_ok p .signing)) }
      (by exact prepareSecretOut h3 _) (fwd_side (by decide) (by decide) (prepareSecret_side h3))

/-- `vg_<module>_prepare_verifying_key_matrix`. -/
theorem preparePublic_scrubbed (module name : String) (h3 : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) :
    VerifiedScrubbed X86.target (Impl.MlDsa.X86.Fn.prepareVerifying p) (preparePublicKeyMatrixContract p X86.abi (96 + 32)) 0 :=
  VerifiedScrubbed.post_mono (preparePublicV module name h3) id fun _ _ _ _ _ _ h => Prepare.Prepared.public h

/-- `vg_<module>_prepare_signing_key_matrix`. -/
theorem prepareSecret_scrubbed (module name : String) (h3 : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) :
    VerifiedScrubbed X86.target (Impl.MlDsa.X86.Fn.prepareSigning p module) (prepareSecretKeyMatrixContract p X86.abi (128 + 32)) 0 :=
  VerifiedScrubbed.post_mono (prepareSecretV module name h3) id fun _ _ _ _ _ _ h => Prepare.Prepared.secret h

/-- The flag of the private matrix key is public. -/
theorem prepareSecret_public (module name : String) (h3 : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) :
    (prepareSecretKeyMatrixOut p).Of X86.abi (Impl.MlDsa.X86.Fn.prepareSigning p module)
      (prepareSecretKeyMatrixContract p X86.abi (128 + 32)) :=
  Prepare.secret_public (prepareSecretV module name h3).verified

theorem keyGen_spSafe (p : Params) : (Impl.MlDsa.X86.Fn.keyGen p).all (fun i => !isa.writesSp i) = true :=
  X86.Scrub.framedWiped_spSafe <|
    scrubAll_spSafe (NoSp.spSafe (KeyGen.keyGen_nosp p))

theorem pkTr_spSafe (p : Params) : (Impl.MlDsa.X86.Fn.pkTr p).all (fun i => !isa.writesSp i) = true :=
  X86.Scrub.framedWiped_spSafe <|
    scrubAll_spSafe (NoSp.spSafe (PkTr.pkTr_nosp p))

theorem preparePublic_spSafe (p : Params) :
    (Impl.MlDsa.X86.Fn.prepareVerifying p).all (fun i => !isa.writesSp i) = true :=
  X86.Scrub.framedWiped_spSafe <|
    scrubAll_spSafe (NoSp.spSafe (PreparedKey.prepare_nosp Verify.prims_ok p .verifying))

theorem prepareSecret_spSafe (p : Params) (module : String) :
    (Impl.MlDsa.X86.Fn.prepareSigning p module).all (fun i => !isa.writesSp i) = true :=
  X86.Scrub.framedWiped_spSafe <|
    scrubAll_spSafe (NoSp.spSafe (callFwd_noSp (PreparedKey.prepare_nosp Verify.prims_ok p .signing)))

variable {module : String} (h : Inst p module)
include h

open VG.Proof.MlDsa.Sign.Wiped in
/-- `vg_<module>_sign`, which leaves `scratch` zero. -/
theorem signV (name : String) :
    VerifiedScrubbed X86.target (Impl.MlDsa.X86.Fn.sign p module)
      (Proof.MlDsa.Sign.signContractK p (signZeros p) X86.abi (168 + 32)) 32 :=
  framedWipedOf (K := fun n => Proof.MlDsa.Sign.signContractK p (signZeros p) X86.abi n) (reads_local (sign_readsK p 32))
    (sat_grow (K := fun n => Proof.MlDsa.Sign.signContractK p (signZeros p) X86.abi n) .plain (sign_sat168 h.params))
    (hc := (Frameable.of_scrub (wipe_side (W := 136) (m := 5) (by decide) (by decide) (sign_side h)) (NoSp.spSafe (signWiped_noSp h))).scrubAll _) (hm := rfl) (hp := rfl) <|
    verifiedScrubbedAll (api := Proof.MlDsa.Sign.signApiK (signApi p module name) p (signZeros p))
      { code := Impl.MlDsa.X86.Fn.wiped 5 4 (8 * scratchWords p) (Impl.MlDsa.X86.Sign.entryName module)
          (Impl.MlDsa.X86.Sign.signOf p module)
        verified := wipedV 136 (sign_verified h) (sign_reads _ _) (sign_wipes _ _) (signFn h).nosp
          (of_scrubFSide (sign_side h)).1 ((sign_sat168 h.params).imp fun _ h => h.1) rfl
          (by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)
          (by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)
          (by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)
        spSafe := NoSp.spSafe (signWiped_noSp h) }
      (by exact signOutK p _) (wipe_side (W := 136) (m := 5) (by decide) (by decide) (sign_side h))

/-- `vg_<module>_sign`. -/
theorem sign_scrubbed (name : String) :
    VerifiedScrubbed X86.target (Impl.MlDsa.X86.Fn.sign p module) (signContract p X86.abi (168 + 32)) 32 :=
  VerifiedScrubbed.post_mono (signV h name) id fun _ _ _ _ _ _ _ _ h => h.1

/-- What `vg_<module>_sign` leaves in `scratch` is public. -/
theorem sign_public (name : String) :
    (signScratchOut p).Of X86.abi (Impl.MlDsa.X86.Fn.sign p module) (signContract p X86.abi (168 + 32)) :=
  Proof.MlDsa.Sign.sign_public (signV h name).verified

open VG.Proof.MlDsa.Sign.Wiped in
/-- `vg_<module>_sign_prepared_matrix`, which leaves `scratch` zero. -/
theorem signPreparedV (name : String) :
    VerifiedScrubbed X86.target (Impl.MlDsa.X86.Fn.signPrepared p module)
      (Proof.MlDsa.Sign.matrixSignContractK p (matrixSignZeros p) X86.abi (168 + 32)) 32 :=
  framedWipedOf (K := fun n => Proof.MlDsa.Sign.matrixSignContractK p (matrixSignZeros p) X86.abi n) (reads_local (matrixSign_readsK p 32))
    (sat_grow (K := fun n => Proof.MlDsa.Sign.matrixSignContractK p (matrixSignZeros p) X86.abi n) .plain (signPrepared_sat168 h.params))
    (hc := (Frameable.of_scrub (wipe_side (W := 136) (m := 5) (by decide) (by decide) (signPrepared_side h)) (NoSp.spSafe (signPreparedWiped_noSp h))).scrubAll _) (hm := rfl) (hp := rfl) <|
    verifiedScrubbedAll (api := Proof.MlDsa.Sign.matrixSignApiK (matrixSignApi p module name) p (matrixSignZeros p))
      { code := Impl.MlDsa.X86.Fn.wiped 5 4 (8 * matrixScratchWords p) (Impl.MlDsa.X86.Sign.preparedEntryName module)
          (Impl.MlDsa.X86.Sign.signPreparedOf p module)
        verified := wipedV 136 (signPrepared_verified h) (matrixSign_reads _ _) (matrixSign_wipes _ _)
          (signPreparedFn h).nosp (of_scrubFSide (signPrepared_side h)).1 ((signPrepared_sat168 h.params).imp fun _ h => h.1) rfl
          (by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)
          (by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)
          (by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)
        spSafe := NoSp.spSafe (signPreparedWiped_noSp h) }
      (by exact preparedSignOutK p _) (wipe_side (W := 136) (m := 5) (by decide) (by decide) (signPrepared_side h))

/-- `vg_<module>_sign_prepared_matrix`. -/
theorem signPrepared_scrubbed (name : String) :
    VerifiedScrubbed X86.target (Impl.MlDsa.X86.Fn.signPrepared p module) (matrixSignContract p X86.abi (168 + 32)) 32 :=
  VerifiedScrubbed.post_mono (signPreparedV h name) id fun _ _ _ _ _ _ _ _ h => h.1

/-- What `vg_<module>_sign_prepared_matrix` leaves in `scratch` is public. -/
theorem signPrepared_public (name : String) :
    (matrixSignScratchOut p).Of X86.abi (Impl.MlDsa.X86.Fn.signPrepared p module) (matrixSignContract p X86.abi (168 + 32)) :=
  Proof.MlDsa.Sign.matrixSign_public (signPreparedV h name).verified

/-- `vg_<module>_verify`. -/
theorem verify_scrubbed (name : String) :
    VerifiedScrubbed X86.target (Impl.MlDsa.X86.Fn.verify p module) (verifyContract p X86.abi (136 + 32)) 32 :=
  framedWipedOf (verify_local p) (by rcases h.params with rfl | rfl | rfl <;> x86_frame_sat)
    (hc := (Frameable.of_scrub (verify_side h) (NoSp.spSafe (verifyFn h).nosp)).scrubAll _) (hm := rfl) (hp := rfl) <|
    verifiedScrubbedAll (api := verifyApi p module name)
      { code := Impl.MlDsa.X86.Verify.verifyOf p module
        verified := verify_verified h
        spSafe := NoSp.spSafe (verifyFn h).nosp }
      (by exact verifyOut p _) (verify_side h)

/-- `vg_<module>_verify_prepared_matrix`. -/
theorem verifyPrepared_scrubbed (name : String) :
    VerifiedScrubbed X86.target (Impl.MlDsa.X86.Fn.verifyPrepared p module) (matrixVerifyContract p X86.abi (136 + 32)) 32 :=
  framedWipedOf (matrixVerify_local p)
    (sat_grow (K := fun n => matrixVerifyContract p X86.abi n) .plain (VerifyEntry.prepared_sat h.params))
    (hc := (Frameable.of_scrub (verifyPrepared_side h) (NoSp.spSafe (verifyPreparedFn h).nosp)).scrubAll _) (hm := rfl) (hp := rfl) <|
    verifiedScrubbedAll (api := matrixVerifyApi p module name)
      { code := Impl.MlDsa.X86.Verify.verifyPreparedOf p module
        verified := verifyPrepared_verified h
        spSafe := NoSp.spSafe (verifyPreparedFn h).nosp }
      (by exact preparedVerifyOut p _) (verifyPrepared_side h)

open VG.Proof.MlDsa.Sign.Wiped in
/-- `vg_<module>_sign_message`, which leaves `scratch` zero. -/
theorem signMessageV (name : String) :
    VerifiedScrubbed X86.target (Impl.MlDsa.X86.Fn.signMessage p module)
      (Proof.MlDsa.Sign.signMessageContractK p (messageZeros p) X86.abi (224 + 48)) 32 :=
  framedWipedOf (K := fun n => Proof.MlDsa.Sign.signMessageContractK p (messageZeros p) X86.abi n) (reads_local (signMessage_readsK p 32))
    (sat_grow (K := fun n => Proof.MlDsa.Sign.signMessageContractK p (messageZeros p) X86.abi n) .plain (signMessage_sat224 (Inst.mem h)))
    (hc := (Frameable.of_scrub (messageWiped_side h) (NoSp.spSafe (messageWiped_noSp h))).scrubAll _) (hm := rfl) (hp := rfl) <|
    verifiedScrubbedAll (api := Proof.MlDsa.Sign.signMessageApiK (signMessageApi p module name) p (messageZeros p))
      { code := Impl.MlDsa.X86.Fn.messageWiped p module
        verified := messageWiped_verified h
        spSafe := NoSp.spSafe (messageWiped_noSp h) }
      (by exact signMessageOutK p _) (messageWiped_side h)

/-- `vg_<module>_sign_message`. -/
theorem signMessage_scrubbed (name : String) :
    VerifiedScrubbed X86.target (Impl.MlDsa.X86.Fn.signMessage p module) (signMessageContract p X86.abi (224 + 48)) 32 :=
  VerifiedScrubbed.post_mono (signMessageV h name) id fun _ _ _ _ _ _ _ _ _ _ _ h => h.1

/-- What `vg_<module>_sign_message` leaves in `scratch` is public. -/
theorem signMessage_public (name : String) :
    (signMessageScratchOut p).Of X86.abi (Impl.MlDsa.X86.Fn.signMessage p module)
      (signMessageContract p X86.abi (224 + 48)) :=
  Proof.MlDsa.Sign.signMessage_public (signMessageV h name).verified

open VG.Proof.MlDsa.Sign.Wiped in
/-- `vg_<module>_sign_message_prepared_matrix`, which leaves `scratch` zero. -/
theorem preparedSignMessageV (name : String) :
    VerifiedScrubbed X86.target (Impl.MlDsa.X86.Fn.preparedSignMessage p module)
      (Proof.MlDsa.Sign.matrixSignMessageContractK p (matrixMessageZeros p) X86.abi (224 + 48)) 32 :=
  framedWipedOf (K := fun n => Proof.MlDsa.Sign.matrixSignMessageContractK p (matrixMessageZeros p) X86.abi n) (reads_local (matrixSignMessage_readsK p 32))
    (sat_grow (K := fun n => Proof.MlDsa.Sign.matrixSignMessageContractK p (matrixMessageZeros p) X86.abi n) .plain (signPrepared_sat224 h.params))
    (hc := (Frameable.of_scrub (preparedMessageWiped_side h) (NoSp.spSafe (preparedMessageWiped_noSp h))).scrubAll _) (hm := rfl) (hp := rfl) <|
    verifiedScrubbedAll (api := Proof.MlDsa.Sign.matrixSignMessageApiK (matrixSignMessageApi p module name) p
        (matrixMessageZeros p))
      { code := Impl.MlDsa.X86.Fn.preparedMessageWiped p module
        verified := preparedMessageWiped_verified h
        spSafe := NoSp.spSafe (preparedMessageWiped_noSp h) }
      (by exact preparedSignMessageOutK p _) (preparedMessageWiped_side h)

/-- `vg_<module>_sign_message_prepared_matrix`. -/
theorem preparedSignMessage_scrubbed (name : String) :
    VerifiedScrubbed X86.target (Impl.MlDsa.X86.Fn.preparedSignMessage p module)
      (matrixSignMessageContract p X86.abi (224 + 48)) 32 :=
  VerifiedScrubbed.post_mono (preparedSignMessageV h name) id fun _ _ _ _ _ _ _ _ _ _ _ h => h.1

/-- What `vg_<module>_sign_message_prepared_matrix` leaves in `scratch` is public. -/
theorem preparedSignMessage_public (name : String) :
    (matrixSignMessageScratchOut p).Of X86.abi (Impl.MlDsa.X86.Fn.preparedSignMessage p module)
      (matrixSignMessageContract p X86.abi (224 + 48)) :=
  Proof.MlDsa.Sign.matrixSignMessage_public (preparedSignMessageV h name).verified

/-- `vg_<module>_verify_message_cached`. -/
theorem verifyMessageCached_scrubbed (name : String) :
    VerifiedScrubbed X86.target (Impl.MlDsa.X86.Fn.verifyMessageCached p module)
      (verifyMessageCachedContract p X86.abi (172 + 48)) 32 :=
  framedWipedOf (verifyMessageCached_local p)
    (sat_grow (K := fun n => verifyMessageCachedContract p X86.abi n) .plain
      (Message.verifyMessageCached_sat (Inst.mem h)))
    (hc := (Frameable.of_scrub (verifyMessageCached_side h) (NoSp.spSafe (Message.verifyMessageCached_nosp p (verifyFn h).nosp))).scrubAll _) (hm := rfl) (hp := rfl) <|
    verifiedScrubbedAll (api := verifyMessageCachedApi p module name)
      { code := Impl.MlDsa.X86.Message.verifyMessageCached (Impl.MlDsa.X86.Verify.entryName module)
          (Impl.MlDsa.X86.Verify.verifyOf p module) p
        verified := verifyMessageCached_verified h
        spSafe := NoSp.spSafe (Message.verifyMessageCached_nosp p (verifyFn h).nosp) }
      (by exact verifyMessageCachedOut p _) (verifyMessageCached_side h)

/-- `vg_<module>_verify_message_prepared_matrix`. -/
theorem preparedVerifyMessage_scrubbed (name : String) :
    VerifiedScrubbed X86.target (Impl.MlDsa.X86.Fn.preparedVerifyMessage p module)
      (matrixVerifyMessageContract p X86.abi (172 + 48)) 32 :=
  framedWipedOf (matrixVerifyMessage_local p)
    (sat_grow (K := fun n => matrixVerifyMessageContract p X86.abi n) .plain (Message.verifyPrepared_sat h.params))
    (hc := (Frameable.of_scrub (preparedVerifyMessage_side h) (NoSp.spSafe (Message.verifyMessageCached_nosp p (verifyPreparedFn h).nosp .matrix))).scrubAll _) (hm := rfl) (hp := rfl) <|
    verifiedScrubbedAll (api := matrixVerifyMessageApi p module name)
      { code := Impl.MlDsa.X86.Message.verifyMessageCached (Impl.MlDsa.X86.Verify.preparedEntryName module)
          (Impl.MlDsa.X86.Verify.verifyPreparedOf p module) p .matrix
        verified := preparedVerifyMessage_verified h
        spSafe := NoSp.spSafe (Message.verifyMessageCached_nosp p (verifyPreparedFn h).nosp .matrix) }
      (by exact preparedVerifyMessageOut p _) (preparedVerifyMessage_side h)

/-! ### That the code writes `esp` only in its frames and calls -/

theorem sign_spSafe : (Impl.MlDsa.X86.Fn.sign p module).all (fun i => !isa.writesSp i) = true :=
  X86.Scrub.framedWiped_spSafe <|
    scrubAll_spSafe (NoSp.spSafe (signWiped_noSp h))

theorem signPrepared_spSafe : (Impl.MlDsa.X86.Fn.signPrepared p module).all (fun i => !isa.writesSp i) = true :=
  X86.Scrub.framedWiped_spSafe <|
    scrubAll_spSafe (NoSp.spSafe (signPreparedWiped_noSp h))

theorem verify_spSafe : (Impl.MlDsa.X86.Fn.verify p module).all (fun i => !isa.writesSp i) = true :=
  X86.Scrub.framedWiped_spSafe <|
    scrubAll_spSafe (NoSp.spSafe (verifyFn h).nosp)

theorem verifyPrepared_spSafe : (Impl.MlDsa.X86.Fn.verifyPrepared p module).all (fun i => !isa.writesSp i) = true :=
  X86.Scrub.framedWiped_spSafe <|
    scrubAll_spSafe (NoSp.spSafe (verifyPreparedFn h).nosp)

theorem signMessage_spSafe : (Impl.MlDsa.X86.Fn.signMessage p module).all (fun i => !isa.writesSp i) = true :=
  X86.Scrub.framedWiped_spSafe <|
    scrubAll_spSafe (NoSp.spSafe (messageWiped_noSp h))

theorem preparedSignMessage_spSafe :
    (Impl.MlDsa.X86.Fn.preparedSignMessage p module).all (fun i => !isa.writesSp i) = true :=
  X86.Scrub.framedWiped_spSafe <|
    scrubAll_spSafe (NoSp.spSafe (preparedMessageWiped_noSp h))

theorem verifyMessageCached_spSafe :
    (Impl.MlDsa.X86.Fn.verifyMessageCached p module).all (fun i => !isa.writesSp i) = true :=
  X86.Scrub.framedWiped_spSafe <|
    scrubAll_spSafe (NoSp.spSafe (Message.verifyMessageCached_nosp p (verifyFn h).nosp))

theorem preparedVerifyMessage_spSafe :
    (Impl.MlDsa.X86.Fn.preparedVerifyMessage p module).all (fun i => !isa.writesSp i) = true :=
  X86.Scrub.framedWiped_spSafe <|
    scrubAll_spSafe (NoSp.spSafe (Message.verifyMessageCached_nosp p (verifyPreparedFn h).nosp .matrix))

end

end VG.Proof.MlDsa.X86.Scrub
