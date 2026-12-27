module

public import VerifiedGarbage.Impl.MlDsa.X86.Fn
public import VerifiedGarbage.Impl.MlDsa.X86.PkTr
public import VerifiedGarbage.Proof.Framework.X86.ScrubProved
public import VerifiedGarbage.Proof.MlDsa.X86.KeyGen.Inst
public import VerifiedGarbage.Proof.MlDsa.X86.Message.Verified
public import VerifiedGarbage.Proof.MlDsa.X86.PreparedKey
public import VerifiedGarbage.Proof.MlDsa.X86.Verify.Inst
public import VerifiedGarbage.Proof.MlKem.X86.TopKeep
public import VerifiedGarbage.Proof.MlKem.X86.TopLocal
public import VerifiedGarbage.Spec.MlDsa.PkTr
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
import VerifiedGarbage.Proof.MlDsa.MessageLocal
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
  refine Piece.verified (((topLeaf (body_nosp p) (body_piece hp)).pre_mono (fun _ h => pre_of h)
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
    match vs, hlen with
    | [seed, pk, sk, sc], _ =>
      simp only [keyGenSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      show Outcome _ r (Spec.Sha3.bytesAt m₂ pk p.pkLen, Spec.Sha3.bytesAt m₂ sk p.skLen)
      rw [bytesAt_of (Nat.le_refl _) hb.2.1, bytesAt_of (Nat.le_refl _) hb.2.2.1]
      exact h

theorem pkTrOut : PostOut (pkTrContract p X86.abi stack) ((pkTrSig p).retBits 32) :=
  postOut_of_local ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    match vs, hlen with
    | [pk, tr, sc], _ =>
      simp only [pkTrSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      show Spec.Sha3.bytesAt m₂ tr 64 = _
      rw [bytesAt_of (Nat.le_refl _) hb.2.1]
      exact h

theorem signOut : PostOut (signContract p X86.abi stack) ((signSig p).retBits 32) :=
  postOut_of_local ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    match vs, hlen with
    | [sk, mu, rnd, sig, sc], _ =>
      simp only [signSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      show Outcome _ r (Spec.Sha3.bytesAt m₂ sig p.sigLen)
      rw [bytesAt_of (Nat.le_refl _) hb.2.2.2.1]
      exact h

theorem preparedSignOut :
    PostOut (Spec.MlDsa.matrixSignContract p X86.abi stack) ((Spec.MlDsa.matrixSignSig p).retBits 32) :=
  postOut_of_local ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    match vs, hlen with
    | [sk, mu, rnd, sig, sc], _ =>
      simp only [Spec.MlDsa.matrixSignSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      show Outcome _ r (Spec.Sha3.bytesAt m₂ sig p.sigLen)
      rw [bytesAt_of (Nat.le_refl _) hb.2.2.2.1]
      exact h

theorem signMessageOut : PostOut (signMessageContract p X86.abi stack) ((signMessageSig p).retBits 32) :=
  postOut_of_local ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    match vs, hlen with
    | [sk, msg, ml, ctx, cl, rnd, sig, sc], _ =>
      simp only [signMessageSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      have e := bytesAt_of (n := p.sigLen) (Nat.le_refl _) hb.2.2.2.2.1
      show match formatMessage (Spec.Sha3.bytesAt m ctx ((ArgWord.int X86.abi.ptrBits).ofRaw cl).toNat)
          (Spec.Sha3.bytesAt m msg ((ArgWord.int X86.abi.ptrBits).ofRaw ml).toNat) with
        | none => r = 2 ∧ Spec.Sha3.bytesAt m₂ sig p.sigLen = Spec.Sha3.bytesAt m sig p.sigLen
        | some M' => Outcome (fun b => signInternal p b (Spec.Sha3.bytesAt m sk p.skLen) M'
            (Spec.Sha3.bytesAt m rnd 32)) r (Spec.Sha3.bytesAt m₂ sig p.sigLen)
      rw [e]
      exact h

theorem preparedSignMessageOut :
    PostOut (matrixSignMessageContract p X86.abi stack) ((matrixSignMessageSig p).retBits 32) :=
  postOut_of_local ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    match vs, hlen with
    | [sk, msg, ml, ctx, cl, rnd, sig, sc], _ =>
      simp only [matrixSignMessageSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      have e := bytesAt_of (n := p.sigLen) (Nat.le_refl _) hb.2.2.2.2.1
      show match formatMessage (Spec.Sha3.bytesAt m ctx ((ArgWord.int X86.abi.ptrBits).ofRaw cl).toNat)
          (Spec.Sha3.bytesAt m msg ((ArgWord.int X86.abi.ptrBits).ofRaw ml).toNat) with
        | none => r = 2 ∧ Spec.Sha3.bytesAt m₂ sig p.sigLen = Spec.Sha3.bytesAt m sig p.sigLen
        | some M' => Outcome (fun b => signInternal p b (Spec.Sha3.bytesAt m sk p.skLen) M'
            (Spec.Sha3.bytesAt m rnd 32)) r (Spec.Sha3.bytesAt m₂ sig p.sigLen)
      rw [e]
      exact h

theorem verifyOut : PostOut (verifyContract p X86.abi stack) ((verifySig p).retBits 32) :=
  postOut_of_local ScrubAbi.plain fun vs m m₁ m₂ r hlen _ h => by
    match vs, hlen with
    | [_, _, _, _], _ => exact h

theorem preparedVerifyOut :
    PostOut (Spec.MlDsa.matrixVerifyContract p X86.abi stack) ((Spec.MlDsa.matrixVerifySig p).retBits 32) :=
  postOut_of_local ScrubAbi.plain fun vs m m₁ m₂ r hlen _ h => by
    match vs, hlen with
    | [_, _, _, _], _ => exact h

theorem verifyMessageCachedOut :
    PostOut (verifyMessageCachedContract p X86.abi stack) ((verifyMessageCachedSig p).retBits 32) :=
  postOut_of_local ScrubAbi.plain fun vs m m₁ m₂ r hlen _ h => by
    match vs, hlen with
    | [_, _, _, _, _, _, _, _], _ => exact h

theorem preparedVerifyMessageOut :
    PostOut (matrixVerifyMessageContract p X86.abi stack) ((matrixVerifyMessageSig p).retBits 32) :=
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
    PostOut (Prepare.publicContract p X86.abi stack) ((preparePublicKeyMatrixSig p).retBits 32) :=
  postOut_of_local ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    match vs, hlen with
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
    match vs, hlen with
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
theorem signMessage_sat224 (hp : p ∈ Message.params) : ∃ s, (signMessageContract p X86.abi 224).pre s := by
  simp only [Message.params, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact ⟨Message.signSat mlDsa44, by sig_sat_check [signMessageContract, signMessageSig, X86.abi, X86.argSlots,
      X86.argVal, X86.argBytes, Message.signSat, Proof.MlKem.X86.satState, Message.satMemS]⟩
  · exact ⟨Message.signSat mlDsa65, by sig_sat_check [signMessageContract, signMessageSig, X86.abi, X86.argSlots,
      X86.argVal, X86.argBytes, Message.signSat, Proof.MlKem.X86.satState, Message.satMemS]⟩
  · exact ⟨Message.signSat mlDsa87, by sig_sat_check [signMessageContract, signMessageSig, X86.abi, X86.argSlots,
      X86.argVal, X86.argBytes, Message.signSat, Proof.MlKem.X86.satState, Message.satMemS]⟩

/-- `matrixSignMessageContract`'s precondition can hold with 224 bytes of stack. -/
theorem signPrepared_sat224 (hp3 : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) :
    ∃ s, (matrixSignMessageContract p X86.abi 224).pre s := by
  have hk := Message.satMemSM_holds hp3
  refine ⟨Proof.MlKem.X86.satState (Message.satMemSM p) [⟨0x200000, matrixSecretKeyBytes p⟩, ⟨0x2000, 0⟩,
    ⟨0x2000, 0⟩, ⟨0x3000, 32⟩] [⟨0x6000, p.sigLen⟩, ⟨0x10000, Message.mScrLen p .matrix⟩, ⟨0x5004, 32⟩], ?_⟩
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

open VG.Proof.MlDsa.MessageLocal (post_entry post_out leak_local) in
/-- The code of signing a message, verified with 176 bytes of stack, called
with its arguments (`callFwd`), as the hedged function calls it: verified
with 224. -/
theorem msgFwd_verified (hp : p ∈ Message.params) {c : Prog isa}
    (hv : Verified X86.target c (signMessageContract p X86.abi 176)) (hc : NoSp c) (hd : stackUse c ≤ 176)
    (name : String) :
    Verified X86.target (Impl.CallFwd.X86.callFwd 8 name c) (signMessageContract p X86.abi 224) := by
  have e : slots (signMessageSig p) = 8 := rfl
  have h := Verified.callFwd (sig := signMessageSig p) (name := name) hv rfl hc hd (by rw [e]; decide)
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
    (by rw [e]; exact signMessage_sat224 hp)
    (fun vs m₁ m₂ hl hb => by
      match vs, hl with
      | [sk, msg, ml, ctx, cl, rnd, sig, sc], _ =>
        simp only [signMessageSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, Elem.size, Nat.mul_one] at hb
        exact leak_local p (bytesAt_of (Nat.le_refl _) hb.1) (bytesAt_of (ofRaw_le ml) hb.2.1)
          (bytesAt_of (ofRaw_le cl) hb.2.2.1) (bytesAt_of (Nat.le_refl _) hb.2.2.2.1))
  rw [e] at h
  exact h

open VG.Proof.MlDsa.MessageLocal (post_entry post_out leak_local) in
/-- `msgFwd_verified`, with a matrix key. -/
theorem msgFwdPrepared_verified (hp3 : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) {c : Prog isa}
    (hv : Verified X86.target c (matrixSignMessageContract p X86.abi 176)) (hc : NoSp c) (hd : stackUse c ≤ 176)
    (name : String) :
    Verified X86.target (Impl.CallFwd.X86.callFwd 8 name c) (matrixSignMessageContract p X86.abi 224) := by
  have hkl : p.skLen ≤ matrixKeyBytes p p.skLen := len_le_size p p.skLen .matrix
  have e : slots (matrixSignMessageSig p) = 8 := rfl
  have h := Verified.callFwd (sig := matrixSignMessageSig p) (name := name) hv rfl hc hd (by rw [e]; decide)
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
    (by rw [e]; exact signPrepared_sat224 hp3)
    (fun vs m₁ m₂ hl hb => by
      match vs, hl with
      | [sk, msg, ml, ctx, cl, rnd, sig, sc], _ =>
        simp only [matrixSignMessageSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, Elem.size, Nat.mul_one] at hb
        exact matrixLeak_congr (p := p) (len := p.skLen) (bytesAt_of (Nat.le_refl _) hb.1)
          (leak_local p (bytesAt_of hkl hb.1) (bytesAt_of (ofRaw_le ml) hb.2.1)
            (bytesAt_of (ofRaw_le cl) hb.2.2.1) (bytesAt_of (Nat.le_refl _) hb.2.2.2.1)))
  rw [e] at h
  exact h

/-- The code that prepares a signing key, verified with 96 bytes of stack, called
with its arguments (`callFwd`): verified with 128. -/
theorem prepareFwd_verified (h3 : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) {c : Prog isa}
    (hv : Verified X86.target c (Prepare.secretContract p X86.abi 96)) (hc : NoSp c) (hd : stackUse c ≤ 96)
    (name : String) :
    Verified X86.target (Impl.CallFwd.X86.callFwd 3 name c) (Prepare.secretContract p X86.abi 128) := by
  have e : slots (prepareSecretKeyMatrixSig p) = 3 := rfl
  have h := Verified.callFwd (sig := prepareSecretKeyMatrixSig p) (name := name) hv rfl hc hd (by rw [e]; decide)
    (fun vs _ _ hl _ _ => by
      match vs, hl with
      | [_, _, _], _ => trivial)
    (fun vs m₁ m₂ m' r hl hb h => by
      match vs, hl with
      | [sk, prep, sc], _ =>
        simp only [prepareSecretKeyMatrixSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, Elem.size, Nat.mul_one] at hb
        have hk := bytesAt_of (n := p.skLen) (Nat.le_refl _) hb.1
        exact show Prepare.Prepared p .signing (Spec.Sha3.bytesAt m₂ sk p.skLen) m' prep from hk ▸ h)
    (prepareSecret_local h3)
    (by rw [e]; exact PreparedKey.secret_sat (.inr rfl) h3)
    (fun vs m₁ m₂ hl hb => by
      match vs, hl with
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
  obtain ⟨hs, ht, hm, -, -⟩ := of_scrubFSide h
  refine scrubFSide_iff.mpr ⟨?_, ?_, ?_, by omega_using [], h4⟩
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
  exact scrubFSide_iff.mpr ⟨hf.1, tablesCall_of_noIcall hf.2.1 _, hf.2.2, by decide, by decide⟩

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

section

/-- `vg_<module>_keygen`. -/
theorem keyGen_scrubbed (module name : String) (h3 : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) :
    VerifiedScrubbed X86.target (Impl.MlDsa.X86.Fn.keyGen p) (keyGenContract p X86.abi 96) 32 :=
  verifiedScrubbedAll (api := keyGenApi p module name)
    { code := Impl.MlDsa.X86.KeyGen.keyGen Impl.MlDsa.X86.KeyGen.prims p
      verified := KeyGen.keyGen_verified KeyGen.prims_ok p h3
      spSafe := NoSp.spSafe (KeyGen.keyGen_nosp p) }
    (by exact keyGenOut p _) (keyGen_side h3)

/-- `vg_<module>_pk_tr`. -/
theorem pkTr_scrubbed (module name : String) (h3 : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) :
    VerifiedScrubbed X86.target (Impl.MlDsa.X86.Fn.pkTr p) (pkTrContract p X86.abi 56) 0 :=
  verifiedScrubbedAll (api := pkTrApi p module name)
    { code := Impl.MlDsa.X86.PkTr.pkTr p
      verified := PkTr.pkTr_verified p h3
      spSafe := NoSp.spSafe (PkTr.pkTr_nosp p) }
    (by exact pkTrOut p _) (pkTr_side h3)

/-- `prepare_verifying_key_matrix`, with what the key's flag is. -/
theorem preparePublicV (module name : String) (h3 : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) :
    VerifiedScrubbed X86.target (Impl.MlDsa.X86.Fn.prepareVerifying p) (Prepare.publicContract p X86.abi 96) 0 :=
  verifiedScrubbedAll (api := { preparePublicKeyMatrixApi p module name with
      contracts := some fun A st => Prepare.publicContract p A st })
    { code := Impl.MlDsa.X86.PreparedKey.prepare Impl.MlDsa.X86.Verify.prims p .verifying
      verified := PreparedKey.public_verified Message.prep_ok h3
      spSafe := NoSp.spSafe (PreparedKey.prepare_nosp Verify.prims_ok p .verifying) }
    (by exact preparePublicOut h3 _) (preparePublic_side h3)

/-- `prepare_signing_key_matrix`, with what the key's flag is. -/
theorem prepareSecretV (module name : String) (h3 : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) :
    VerifiedScrubbed X86.target (Impl.MlDsa.X86.Fn.prepareSigning p module) (Prepare.secretContract p X86.abi 128) 0 :=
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
    VerifiedScrubbed X86.target (Impl.MlDsa.X86.Fn.prepareVerifying p) (preparePublicKeyMatrixContract p X86.abi 96) 0 :=
  VerifiedScrubbed.post_mono (preparePublicV module name h3) id fun _ _ _ _ _ _ h => Prepare.Prepared.public h

/-- `vg_<module>_prepare_signing_key_matrix`. -/
theorem prepareSecret_scrubbed (module name : String) (h3 : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) :
    VerifiedScrubbed X86.target (Impl.MlDsa.X86.Fn.prepareSigning p module) (prepareSecretKeyMatrixContract p X86.abi 128) 0 :=
  VerifiedScrubbed.post_mono (prepareSecretV module name h3) id fun _ _ _ _ _ _ h => Prepare.Prepared.secret h

/-- The flag of the private matrix key is public. -/
theorem prepareSecret_public (module name : String) (h3 : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) :
    (prepareSecretKeyMatrixOut p).Of X86.abi (Impl.MlDsa.X86.Fn.prepareSigning p module)
      (prepareSecretKeyMatrixContract p X86.abi 128) :=
  Prepare.secret_public (prepareSecretV module name h3).verified

theorem keyGen_spSafe (p : Params) : (Impl.MlDsa.X86.Fn.keyGen p).all (fun i => !isa.writesSp i) = true :=
  scrubAll_spSafe (NoSp.spSafe (KeyGen.keyGen_nosp p))

theorem pkTr_spSafe (p : Params) : (Impl.MlDsa.X86.Fn.pkTr p).all (fun i => !isa.writesSp i) = true :=
  scrubAll_spSafe (NoSp.spSafe (PkTr.pkTr_nosp p))

theorem preparePublic_spSafe (p : Params) :
    (Impl.MlDsa.X86.Fn.prepareVerifying p).all (fun i => !isa.writesSp i) = true :=
  scrubAll_spSafe (NoSp.spSafe (PreparedKey.prepare_nosp Verify.prims_ok p .verifying))

theorem prepareSecret_spSafe (p : Params) (module : String) :
    (Impl.MlDsa.X86.Fn.prepareSigning p module).all (fun i => !isa.writesSp i) = true :=
  scrubAll_spSafe (NoSp.spSafe (callFwd_noSp (PreparedKey.prepare_nosp Verify.prims_ok p .signing)))

variable {module : String} (h : Inst p module)
include h

/-- `vg_<module>_sign`. -/
theorem sign_scrubbed (name : String) :
    VerifiedScrubbed X86.target (Impl.MlDsa.X86.Fn.sign p module) (signContract p X86.abi 136) 32 :=
  verifiedScrubbedAll (api := signApi p module name)
    { code := Impl.MlDsa.X86.Sign.signOf p module
      verified := sign_verified h
      spSafe := NoSp.spSafe (signFn h).nosp }
    (by exact signOut p _) (sign_side h)

/-- `vg_<module>_sign_prepared_matrix`. -/
theorem signPrepared_scrubbed (name : String) :
    VerifiedScrubbed X86.target (Impl.MlDsa.X86.Fn.signPrepared p module) (matrixSignContract p X86.abi 136) 32 :=
  verifiedScrubbedAll (api := matrixSignApi p module name)
    { code := Impl.MlDsa.X86.Sign.signPreparedOf p module
      verified := signPrepared_verified h
      spSafe := NoSp.spSafe (signPreparedFn h).nosp }
    (by exact preparedSignOut p _) (signPrepared_side h)

/-- `vg_<module>_verify`. -/
theorem verify_scrubbed (name : String) :
    VerifiedScrubbed X86.target (Impl.MlDsa.X86.Fn.verify p module) (verifyContract p X86.abi 136) 32 :=
  verifiedScrubbedAll (api := verifyApi p module name)
    { code := Impl.MlDsa.X86.Verify.verifyOf p module
      verified := verify_verified h
      spSafe := NoSp.spSafe (verifyFn h).nosp }
    (by exact verifyOut p _) (verify_side h)

/-- `vg_<module>_verify_prepared_matrix`. -/
theorem verifyPrepared_scrubbed (name : String) :
    VerifiedScrubbed X86.target (Impl.MlDsa.X86.Fn.verifyPrepared p module) (matrixVerifyContract p X86.abi 136) 32 :=
  verifiedScrubbedAll (api := matrixVerifyApi p module name)
    { code := Impl.MlDsa.X86.Verify.verifyPreparedOf p module
      verified := verifyPrepared_verified h
      spSafe := NoSp.spSafe (verifyPreparedFn h).nosp }
    (by exact preparedVerifyOut p _) (verifyPrepared_side h)

/-- `vg_<module>_sign_message`. -/
theorem signMessage_scrubbed (name : String) :
    VerifiedScrubbed X86.target (Impl.MlDsa.X86.Fn.signMessage p module) (signMessageContract p X86.abi 224) 32 :=
  verifiedScrubbedAll (api := signMessageApi p module name)
    { code := Impl.CallFwd.X86.callFwd 8 (Impl.MlDsa.X86.Fn.messageCoreName module)
        (Impl.MlDsa.X86.Message.signMessage (Impl.MlDsa.X86.Sign.entryName module)
          (Impl.MlDsa.X86.Sign.signOf p module) p)
      verified := msgFwd_verified (Inst.mem h) (signMessage_verified h) (Message.signMessage_nosp p (signFn h).nosp)
        (of_scrubFSide (signMessage_side h)).1 _
      spSafe := NoSp.spSafe (callFwd_noSp (Message.signMessage_nosp p (signFn h).nosp)) }
    (by exact signMessageOut p _) (fwd_side (by decide) (by decide) (signMessage_side h))

/-- `vg_<module>_sign_message_prepared_matrix`. -/
theorem preparedSignMessage_scrubbed (name : String) :
    VerifiedScrubbed X86.target (Impl.MlDsa.X86.Fn.preparedSignMessage p module)
      (matrixSignMessageContract p X86.abi 224) 32 :=
  verifiedScrubbedAll (api := matrixSignMessageApi p module name)
    { code := Impl.CallFwd.X86.callFwd 8 (Impl.MlDsa.X86.Fn.preparedMessageCoreName module)
        (Impl.MlDsa.X86.Message.signMessage (Impl.MlDsa.X86.Sign.preparedEntryName module)
          (Impl.MlDsa.X86.Sign.signPreparedOf p module) p .matrix)
      verified := msgFwdPrepared_verified h.params (preparedSignMessage_verified h)
        (Message.signMessage_nosp p (signPreparedFn h).nosp) (of_scrubFSide (preparedSignMessage_side h)).1 _
      spSafe := NoSp.spSafe (callFwd_noSp (Message.signMessage_nosp p (signPreparedFn h).nosp)) }
    (by exact preparedSignMessageOut p _) (fwd_side (by decide) (by decide) (preparedSignMessage_side h))

/-- `vg_<module>_verify_message_cached`. -/
theorem verifyMessageCached_scrubbed (name : String) :
    VerifiedScrubbed X86.target (Impl.MlDsa.X86.Fn.verifyMessageCached p module)
      (verifyMessageCachedContract p X86.abi 172) 32 :=
  verifiedScrubbedAll (api := verifyMessageCachedApi p module name)
    { code := Impl.MlDsa.X86.Message.verifyMessageCached (Impl.MlDsa.X86.Verify.entryName module)
        (Impl.MlDsa.X86.Verify.verifyOf p module) p
      verified := verifyMessageCached_verified h
      spSafe := NoSp.spSafe (Message.verifyMessageCached_nosp p (verifyFn h).nosp) }
    (by exact verifyMessageCachedOut p _) (verifyMessageCached_side h)

/-- `vg_<module>_verify_message_prepared_matrix`. -/
theorem preparedVerifyMessage_scrubbed (name : String) :
    VerifiedScrubbed X86.target (Impl.MlDsa.X86.Fn.preparedVerifyMessage p module)
      (matrixVerifyMessageContract p X86.abi 172) 32 :=
  verifiedScrubbedAll (api := matrixVerifyMessageApi p module name)
    { code := Impl.MlDsa.X86.Message.verifyMessageCached (Impl.MlDsa.X86.Verify.preparedEntryName module)
        (Impl.MlDsa.X86.Verify.verifyPreparedOf p module) p .matrix
      verified := preparedVerifyMessage_verified h
      spSafe := NoSp.spSafe (Message.verifyMessageCached_nosp p (verifyPreparedFn h).nosp .matrix) }
    (by exact preparedVerifyMessageOut p _) (preparedVerifyMessage_side h)

/-! ### That the code writes `esp` only in its frames and calls -/

theorem sign_spSafe : (Impl.MlDsa.X86.Fn.sign p module).all (fun i => !isa.writesSp i) = true :=
  scrubAll_spSafe (NoSp.spSafe (signFn h).nosp)

theorem signPrepared_spSafe : (Impl.MlDsa.X86.Fn.signPrepared p module).all (fun i => !isa.writesSp i) = true :=
  scrubAll_spSafe (NoSp.spSafe (signPreparedFn h).nosp)

theorem verify_spSafe : (Impl.MlDsa.X86.Fn.verify p module).all (fun i => !isa.writesSp i) = true :=
  scrubAll_spSafe (NoSp.spSafe (verifyFn h).nosp)

theorem verifyPrepared_spSafe : (Impl.MlDsa.X86.Fn.verifyPrepared p module).all (fun i => !isa.writesSp i) = true :=
  scrubAll_spSafe (NoSp.spSafe (verifyPreparedFn h).nosp)

theorem signMessage_spSafe : (Impl.MlDsa.X86.Fn.signMessage p module).all (fun i => !isa.writesSp i) = true :=
  scrubAll_spSafe (NoSp.spSafe (callFwd_noSp (Message.signMessage_nosp p (signFn h).nosp)))

theorem preparedSignMessage_spSafe :
    (Impl.MlDsa.X86.Fn.preparedSignMessage p module).all (fun i => !isa.writesSp i) = true :=
  scrubAll_spSafe (NoSp.spSafe (callFwd_noSp (Message.signMessage_nosp p (signPreparedFn h).nosp)))

theorem verifyMessageCached_spSafe :
    (Impl.MlDsa.X86.Fn.verifyMessageCached p module).all (fun i => !isa.writesSp i) = true :=
  scrubAll_spSafe (NoSp.spSafe (Message.verifyMessageCached_nosp p (verifyFn h).nosp))

theorem preparedVerifyMessage_spSafe :
    (Impl.MlDsa.X86.Fn.preparedVerifyMessage p module).all (fun i => !isa.writesSp i) = true :=
  scrubAll_spSafe (NoSp.spSafe (Message.verifyMessageCached_nosp p (verifyPreparedFn h).nosp .matrix))

end

end VG.Proof.MlDsa.X86.Scrub
