module

public import VerifiedGarbage.Proof.Framework.MatchLen
public import VerifiedGarbage.Impl.MlDsa.PPC64LE.Fn
public import VerifiedGarbage.Proof.Framework.PPC64LE.ScrubProved
public import VerifiedGarbage.Spec.MlDsa.Contract
public import VerifiedGarbage.Spec.MlDsa.MatrixKey
public import VerifiedGarbage.Spec.MlDsa.CachedVerify
public import VerifiedGarbage.Spec.MlDsa.PkTr
public import VerifiedGarbage.Spec.MlDsa.Deterministic
public import VerifiedGarbage.Impl.MlDsa.PPC64LE.Deterministic
public import VerifiedGarbage.Proof.MlDsa.Deterministic
public import VerifiedGarbage.Proof.Framework.Registration
public import VerifiedGarbage.Proof.MlDsa.PPC64LE.Message.Inst
public import VerifiedGarbage.Proof.MlDsa.PPC64LE.PreparedKey.Prepare
public import VerifiedGarbage.Proof.MlDsa.PPC64LE.PkTr
public import VerifiedGarbage.Proof.MlDsa.PPC64LE.KeyGen.Inst
public import VerifiedGarbage.Proof.MlDsa.PPC64LE.Sign.Inst
public import VerifiedGarbage.Proof.MlDsa.PPC64LE.Verify.Inst
public import VerifiedGarbage.Proof.MlDsa.Sign.Wiped
import VerifiedGarbage.Proof.Framework.PublicOut
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.MlDsa.PPC64LE.Deterministic
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.LitHidden
meta import VerifiedGarbage.Proof.Framework.LitHidden
import VerifiedGarbage.Proof.Sha3.PPC64LE.Stream.Lit
import VerifiedGarbage.Proof.Framework.PPC64LE.CallLr
import VerifiedGarbage.Proof.Framework.Sig
import VerifiedGarbage.Proof.Framework.PPC64LE.FramedScrub
import VerifiedGarbage.Proof.Framework.PPC64LE.CallWipe
import VerifiedGarbage.Proof.Zeroize.PPC64LE

/-!
# ML-DSA on PPC64LE, without secret residue

Key generation, `pk_tr`, the preparation of keys, signing and verification
(of a message representative or of a message, with an encoded key or a matrix key),
followed by `Impl.Scrub.PPC64LE.scrubTail` (`PPC64LE.Scrub.verifiedScrubbedAll`), which
clears the volatile registers and the stack their frames used. The
postconditions of key generation, `pk_tr`, the preparations and signing read
the memory on return only within their outputs, and those of verification
not at all; the proofs are as x86-64's (`Proof/MlDsa/X86_64/Scrub.lean`), for
this target's scrub.

Signing and verifying a message call the signing or verification of a
message representative: here as the internal `vg_mldsa*_sign_core`, … (an
`_core` suffix to each name), whose code is that of the exported functions
without the clearing (`Message.signMessage_verified`, generic in the name).
-/

@[expose] public section

namespace VG.Proof.MlDsa.PPC64LE.Scrub

open VG.PPC64LE VG.PPC64LE.Scrub VG.Spec.MlDsa
open VG.Impl.MlDsa (KeyForm KeyKind)

theorem agreeBuf {m₁ m₂ : Mem} {q : Addr} {N : Nat} (hN : N < 2 ^ 64)
    (h : ∀ a, Region.Contains ⟨q, N⟩ a 1 → m₁ a = m₂ a) :
    ∀ i < N, m₂ (q + BitVec.ofNat 64 i) = m₁ (q + BitVec.ofNat 64 i) := fun i hi =>
  (h _ (Offset.contains_base _ (by omega_using [hi]) (by omega_using [hN, hi]))).symm

theorem key_lt {p : Params} (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) (k : KeyKind) :
    Proof.MlDsa.Prepare.keyB p k < 2 ^ 64 := by
  rcases hp with rfl | rfl | rfl <;> cases k <;> decide

/-- A prepared key, in memories that agree on its bytes. -/
theorem prepared_agree {p : Params} {k : KeyKind} {key : List Byte} {m₁ m₂ : Mem} {q : Addr}
    (hN : Proof.MlDsa.Prepare.keyB p k < 2 ^ 64)
    (h : ∀ a, Region.Contains ⟨q, Proof.MlDsa.Prepare.keyB p k⟩ a 1 → m₁ a = m₂ a)
    (hp : Proof.MlDsa.Prepare.Prepared p k key m₁ q) : Proof.MlDsa.Prepare.Prepared p k key m₂ q :=
  hp.congr (agreeBuf hN h)

theorem pubOut (stack : Nat) {p : Params} (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) :
    PostOut (Proof.MlDsa.Prepare.publicContract p PPC64LE.abi stack) ((preparePublicKeyMatrixSig p).retBits 64) :=
  postOut_of_local ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    match_len vs, hlen with
    | [pk, prep, sc], _ =>
      simp only [preparePublicKeyMatrixSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      exact prepared_agree (key_lt hp .verifying) hb.2.1 h

theorem secOut (stack : Nat) {p : Params} (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) :
    PostOut (Proof.MlDsa.Prepare.secretContract p PPC64LE.abi stack) ((prepareSecretKeyMatrixSig p).retBits 64) :=
  postOut_of_local ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    match_len vs, hlen with
    | [sk, prep, sc], _ =>
      simp only [prepareSecretKeyMatrixSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      exact prepared_agree (key_lt hp .signing) hb.2.1 h

section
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

variable (p : Params) (stack : Nat)

theorem keyGenOut : PostOut (keyGenContract p PPC64LE.abi stack) ((keyGenSig p).retBits 64) :=
  postOut_of_local ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    match_len vs, hlen with
    | [seed, pk, sk, sc], _ =>
      simp only [keyGenSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      show Outcome _ r (Spec.Sha3.bytesAt m₂ pk p.pkLen, Spec.Sha3.bytesAt m₂ sk p.skLen)
      rw [bytesAt_of (Nat.le_refl _) hb.2.1, bytesAt_of (Nat.le_refl _) hb.2.2.1]
      exact h

theorem pkTrOut : PostOut (pkTrContract p PPC64LE.abi stack) ((pkTrSig p).retBits 64) :=
  postOut_of_local ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    match_len vs, hlen with
    | [pk, tr, sc], _ =>
      simp only [pkTrSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      show Spec.Sha3.bytesAt m₂ tr 64 = _
      rw [bytesAt_of (Nat.le_refl _) hb.2.1]
      exact h

theorem verifyOut : PostOut (verifyContract p PPC64LE.abi stack) ((verifySig p).retBits 64) :=
  postOut_of_local ScrubAbi.plain fun vs m m₁ m₂ r hlen _ h => by
    match_len vs, hlen with
    | [_, _, _, _], _ => exact h

theorem preparedVerifyOut : PostOut (Spec.MlDsa.matrixVerifyContract p PPC64LE.abi stack) ((Spec.MlDsa.matrixVerifySig p).retBits 64) :=
  postOut_of_local ScrubAbi.plain fun vs m m₁ m₂ r hlen _ h => by
    match_len vs, hlen with
    | [_, _, _, _], _ => exact h

theorem verifyMessageCachedOut :
    PostOut (verifyMessageCachedContract p PPC64LE.abi stack) ((verifyMessageCachedSig p).retBits 64) :=
  postOut_of_local ScrubAbi.plain fun vs m m₁ m₂ r hlen _ h => by
    match_len vs, hlen with
    | [_, _, _, _, _, _, _, _], _ => exact h

theorem preparedVerifyMessageOut :
    PostOut (matrixVerifyMessageContract p PPC64LE.abi stack) ((matrixVerifyMessageSig p).retBits 64) :=
  postOut_of_local ScrubAbi.plain fun vs m m₁ m₂ r hlen _ h => by
    match_len vs, hlen with
    | [_, _, _, _, _, _, _, _], _ => exact h

end

/-! ## Signing a message, a call of the shared code -/

/-- `msSat` meets `signMessageContract`'s precondition with 288 bytes of stack. -/
theorem msSat_pre288 {p : Params} (hp3 : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) :
    (Message.msgSK p .encoded abi 288).pre (Message.msSat p) := by
  simp only [Message.msgSK]
  rcases hp3 with rfl | rfl | rfl
  all_goals sig_sat_check [signMessageContract, signMessageSig, PPC64LE.abi, PPC64LE.argRegs, Message.msSat]

/-- `pmsSat` meets `matrixSignMessageContract`'s precondition with 288 bytes of stack, and with
the 56 more of a frame record. -/
theorem pmsSat_pre288 {p : Params} (hp3 : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) {stack : Nat}
    (hst : stack = 288 ∨ stack = 288 + 56 := by decide) :
    (Message.msgSK p .matrix abi stack).pre (Message.pmsSat p) := by
  simp only [Message.msgSK]
  rcases hp3 with rfl | rfl | rfl <;> rcases hst with rfl | rfl
  all_goals
    sig_pre [matrixSignMessageContract, matrixSignMessageSig, PPC64LE.abi, PPC64LE.argRegs, Message.pmsSat]
    sig_and_intros
    all_goals first
      | exact secretMem_holds (by decide)
      | rfl
      | decide
      | exact Region.disjoint_of_sep (by decide)

/-- Preparing a private key, called in a frame that keeps the link register (`callLr`). -/
theorem prepareCall_verified {p : Params} (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) {c : Prog isa}
    (hv : Verified target c (Proof.MlDsa.Prepare.secretContract p abi 96)) (hd : sdepth c ≤ 96) (name : String) :
    Verified target (Impl.CallLr.PPC64LE.callLr name c) (Proof.MlDsa.Prepare.secretContract p abi 144) :=
  Verified.callLr (stack := 96) hv (Nat.le_of_ble_eq_true rfl) rfl hd (by decide)
    (fun vs _ _ hl' _ _ => by
      match vs, hl' with
      | [_, _, _], _ => trivial)
    (fun vs m₁ m₂ m' r hl' hb h => by
      match vs, hl' with
      | [sk, prep, sc], _ =>
        simp only [prepareSecretKeyMatrixSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, Elem.size, Nat.mul_one] at hb
        show Proof.MlDsa.Prepare.Prepared p .signing (Spec.Sha3.bytesAt m₂ sk p.skLen) m' prep
        rw [bytesAt_of (Nat.le_refl _) hb.1]
        exact h)
    (fun vs m m₁ m₂ r hl' hb h => by
      match vs, hl' with
      | [sk, prep, sc], _ =>
        simp only [prepareSecretKeyMatrixSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, Elem.size, Nat.mul_one] at hb
        exact prepared_agree (key_lt hp .signing) hb.2.1 h)
    (by
      rcases hp with rfl | rfl | rfl <;> ppc_frame_sat)
    (fun vs m₁ m₂ hl' hb => by
      match vs, hl' with
      | [sk, prep, sc], _ =>
        simp only [prepareSecretKeyMatrixSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, Elem.size, Nat.mul_one] at hb
        show leakBytes (skDecode p (Spec.Sha3.bytesAt m₁ sk p.skLen)).1 =
          leakBytes (skDecode p (Spec.Sha3.bytesAt m₂ sk p.skLen)).1
        rw [bytesAt_of (Nat.le_refl _) hb.1])

/-- What the cleanups of the three parameter sets' functions need of their
code (`verifiedScrubbedAll`), in one check: the functions share code, which
the kernel then evaluates once. -/
theorem sides :
    (scrubSide (Impl.MlDsa.PPC64LE.KeyGen.keyGen44) 48 32 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩ = true ∧
     scrubSide (Impl.MlDsa.PPC64LE.PkTr.pkTr Spec.MlDsa.mlDsa44) 48 0 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [], []⟩ = true ∧
     scrubSide (Impl.MlDsa.PPC64LE.PreparedKey.prepare Impl.MlDsa.PPC64LE.Verify.prims Spec.MlDsa.mlDsa44 .verifying) 48 0 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩ = true ∧
     scrubSide (Impl.CallLr.PPC64LE.callLr "vg_mldsa44_prepare_signing_key_matrix_core" (Impl.MlDsa.PPC64LE.PreparedKey.prepare Impl.MlDsa.PPC64LE.Verify.prims Spec.MlDsa.mlDsa44 .signing)) 96 0 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩ = true ∧
     scrubSide (Impl.MlDsa.PPC64LE.Fn.wiped .r7 (8 * Spec.MlDsa.scratchWords Spec.MlDsa.mlDsa44) (Spec.MlDsa.sign44Api.name ++ "_core") Impl.MlDsa.PPC64LE.Sign.sign44) 96 32 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩ = true ∧
     scrubSide (Impl.MlDsa.PPC64LE.Fn.wiped .r7 (8 * Spec.MlDsa.matrixScratchWords Spec.MlDsa.mlDsa44) "vg_mldsa44_sign_prepared_matrix_core" (Impl.MlDsa.PPC64LE.Sign.sign44E .matrix)) 96 32 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩ = true ∧
     scrubSide (Impl.MlDsa.PPC64LE.Fn.wiped .r10 (8 * Spec.MlDsa.messageScratchWords Spec.MlDsa.mlDsa44) "vg_mldsa44_sign_message_core" (Impl.MlDsa.PPC64LE.Message.signMessage (Spec.MlDsa.sign44Api.name ++ "_core") Impl.MlDsa.PPC64LE.Sign.sign44 Spec.MlDsa.mlDsa44)) 96 32 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩ = true ∧
     scrubSide (Impl.MlDsa.PPC64LE.Fn.wiped .r10 (8 * Spec.MlDsa.matrixMessageScratchWords Spec.MlDsa.mlDsa44) "vg_mldsa44_sign_message_prepared_matrix_core" (Impl.MlDsa.PPC64LE.Message.signMessage (s!"vg_{"mldsa44"}_sign_prepared_matrix" ++ "_core") (Impl.MlDsa.PPC64LE.Sign.sign44E .matrix) Spec.MlDsa.mlDsa44 .matrix)) 96 32 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩ = true ∧
     scrubSide (Impl.MlDsa.PPC64LE.Verify.verify44) 192 32 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩ = true ∧
     scrubSide (Impl.MlDsa.PPC64LE.Verify.verify44E .matrix) 192 32 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩ = true ∧
     scrubSide (Impl.MlDsa.PPC64LE.Message.verifyMessageCached (Spec.MlDsa.verify44Api.name ++ "_core") Impl.MlDsa.PPC64LE.Verify.verify44 Spec.MlDsa.mlDsa44) 192 32 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩ = true ∧
     scrubSide (Impl.MlDsa.PPC64LE.Message.verifyMessageCached (s!"vg_{"mldsa44"}_verify_prepared_matrix" ++ "_core") (Impl.MlDsa.PPC64LE.Verify.verify44E .matrix) Spec.MlDsa.mlDsa44 .matrix) 192 32 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩ = true) ∧
    (scrubSide (Impl.MlDsa.PPC64LE.KeyGen.keyGen65) 48 32 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩ = true ∧
     scrubSide (Impl.MlDsa.PPC64LE.PkTr.pkTr Spec.MlDsa.mlDsa65) 48 0 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [], []⟩ = true ∧
     scrubSide (Impl.MlDsa.PPC64LE.PreparedKey.prepare Impl.MlDsa.PPC64LE.Verify.prims Spec.MlDsa.mlDsa65 .verifying) 48 0 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩ = true ∧
     scrubSide (Impl.CallLr.PPC64LE.callLr "vg_mldsa65_prepare_signing_key_matrix_core" (Impl.MlDsa.PPC64LE.PreparedKey.prepare Impl.MlDsa.PPC64LE.Verify.prims Spec.MlDsa.mlDsa65 .signing)) 96 0 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩ = true ∧
     scrubSide (Impl.MlDsa.PPC64LE.Fn.wiped .r7 (8 * Spec.MlDsa.scratchWords Spec.MlDsa.mlDsa65) (Spec.MlDsa.sign65Api.name ++ "_core") Impl.MlDsa.PPC64LE.Sign.sign65) 96 32 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩ = true ∧
     scrubSide (Impl.MlDsa.PPC64LE.Fn.wiped .r7 (8 * Spec.MlDsa.matrixScratchWords Spec.MlDsa.mlDsa65) "vg_mldsa65_sign_prepared_matrix_core" (Impl.MlDsa.PPC64LE.Sign.sign65E .matrix)) 96 32 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩ = true ∧
     scrubSide (Impl.MlDsa.PPC64LE.Fn.wiped .r10 (8 * Spec.MlDsa.messageScratchWords Spec.MlDsa.mlDsa65) "vg_mldsa65_sign_message_core" (Impl.MlDsa.PPC64LE.Message.signMessage (Spec.MlDsa.sign65Api.name ++ "_core") Impl.MlDsa.PPC64LE.Sign.sign65 Spec.MlDsa.mlDsa65)) 96 32 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩ = true ∧
     scrubSide (Impl.MlDsa.PPC64LE.Fn.wiped .r10 (8 * Spec.MlDsa.matrixMessageScratchWords Spec.MlDsa.mlDsa65) "vg_mldsa65_sign_message_prepared_matrix_core" (Impl.MlDsa.PPC64LE.Message.signMessage (s!"vg_{"mldsa65"}_sign_prepared_matrix" ++ "_core") (Impl.MlDsa.PPC64LE.Sign.sign65E .matrix) Spec.MlDsa.mlDsa65 .matrix)) 96 32 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩ = true ∧
     scrubSide (Impl.MlDsa.PPC64LE.Verify.verify65) 192 32 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩ = true ∧
     scrubSide (Impl.MlDsa.PPC64LE.Verify.verify65E .matrix) 192 32 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩ = true ∧
     scrubSide (Impl.MlDsa.PPC64LE.Message.verifyMessageCached (Spec.MlDsa.verify65Api.name ++ "_core") Impl.MlDsa.PPC64LE.Verify.verify65 Spec.MlDsa.mlDsa65) 192 32 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩ = true ∧
     scrubSide (Impl.MlDsa.PPC64LE.Message.verifyMessageCached (s!"vg_{"mldsa65"}_verify_prepared_matrix" ++ "_core") (Impl.MlDsa.PPC64LE.Verify.verify65E .matrix) Spec.MlDsa.mlDsa65 .matrix) 192 32 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩ = true) ∧
    (scrubSide (Impl.MlDsa.PPC64LE.KeyGen.keyGen87) 48 32 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩ = true ∧
     scrubSide (Impl.MlDsa.PPC64LE.PkTr.pkTr Spec.MlDsa.mlDsa87) 48 0 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [], []⟩ = true ∧
     scrubSide (Impl.MlDsa.PPC64LE.PreparedKey.prepare Impl.MlDsa.PPC64LE.Verify.prims Spec.MlDsa.mlDsa87 .verifying) 48 0 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩ = true ∧
     scrubSide (Impl.CallLr.PPC64LE.callLr "vg_mldsa87_prepare_signing_key_matrix_core" (Impl.MlDsa.PPC64LE.PreparedKey.prepare Impl.MlDsa.PPC64LE.Verify.prims Spec.MlDsa.mlDsa87 .signing)) 96 0 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩ = true ∧
     scrubSide (Impl.MlDsa.PPC64LE.Fn.wiped .r7 (8 * Spec.MlDsa.scratchWords Spec.MlDsa.mlDsa87) (Spec.MlDsa.sign87Api.name ++ "_core") Impl.MlDsa.PPC64LE.Sign.sign87) 96 32 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩ = true ∧
     scrubSide (Impl.MlDsa.PPC64LE.Fn.wiped .r7 (8 * Spec.MlDsa.matrixScratchWords Spec.MlDsa.mlDsa87) "vg_mldsa87_sign_prepared_matrix_core" (Impl.MlDsa.PPC64LE.Sign.sign87E .matrix)) 96 32 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩ = true ∧
     scrubSide (Impl.MlDsa.PPC64LE.Fn.wiped .r10 (8 * Spec.MlDsa.messageScratchWords Spec.MlDsa.mlDsa87) "vg_mldsa87_sign_message_core" (Impl.MlDsa.PPC64LE.Message.signMessage (Spec.MlDsa.sign87Api.name ++ "_core") Impl.MlDsa.PPC64LE.Sign.sign87 Spec.MlDsa.mlDsa87)) 96 32 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩ = true ∧
     scrubSide (Impl.MlDsa.PPC64LE.Fn.wiped .r10 (8 * Spec.MlDsa.matrixMessageScratchWords Spec.MlDsa.mlDsa87) "vg_mldsa87_sign_message_prepared_matrix_core" (Impl.MlDsa.PPC64LE.Message.signMessage (s!"vg_{"mldsa87"}_sign_prepared_matrix" ++ "_core") (Impl.MlDsa.PPC64LE.Sign.sign87E .matrix) Spec.MlDsa.mlDsa87 .matrix)) 96 32 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩ = true ∧
     scrubSide (Impl.MlDsa.PPC64LE.Verify.verify87) 192 32 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩ = true ∧
     scrubSide (Impl.MlDsa.PPC64LE.Verify.verify87E .matrix) 192 32 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩ = true ∧
     scrubSide (Impl.MlDsa.PPC64LE.Message.verifyMessageCached (Spec.MlDsa.verify87Api.name ++ "_core") Impl.MlDsa.PPC64LE.Verify.verify87 Spec.MlDsa.mlDsa87) 192 32 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩ = true ∧
     scrubSide (Impl.MlDsa.PPC64LE.Message.verifyMessageCached (s!"vg_{"mldsa87"}_verify_prepared_matrix" ++ "_core") (Impl.MlDsa.PPC64LE.Verify.verify87E .matrix) Spec.MlDsa.mlDsa87 .matrix) 192 32 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩ = true) := by
  lit_decide_all

/-- `Spec.MlDsa.keyGen44Api`'s function as emitted
(`Impl.MlDsa.PPC64LE.Fn.keyGen44`) meets its contract in constant time and
returns without secret residue. -/
theorem keyGen44_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.MlDsa.PPC64LE.Fn.keyGen44
      (Spec.MlDsa.keyGenContract Spec.MlDsa.mlDsa44 PPC64LE.abi (96 + 56)) 32 :=
  framedScrubbedAll (api := Spec.MlDsa.keyGen44Api) {
      code := Impl.MlDsa.PPC64LE.KeyGen.keyGen44
      verified := Proof.MlDsa.PPC64LE.KeyGen.keyGen44_verified }
    48 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (by exact keyGenOut Spec.MlDsa.mlDsa44 _)
    (by exact sides.1.1)
    (hsat := by ppc_frame_sat)

/-- `Spec.MlDsa.pkTr44Api`'s function as emitted (`Impl.MlDsa.PPC64LE.Fn.pkTr44`)
meets its contract in constant time and returns without secret residue. -/
theorem pkTr44_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.MlDsa.PPC64LE.Fn.pkTr44
      (Spec.MlDsa.pkTrContract Spec.MlDsa.mlDsa44 PPC64LE.abi (48 + 56)) 0 :=
  framedScrubbedAll (api := Spec.MlDsa.pkTr44Api) {
      code := Impl.MlDsa.PPC64LE.PkTr.pkTr Spec.MlDsa.mlDsa44
      verified := Proof.MlDsa.PPC64LE.PkTr.pkTr44_verified }
    48 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [], []⟩
    (by exact pkTrOut Spec.MlDsa.mlDsa44 _)
    (by exact sides.1.2.1)
    (hsat := by ppc_frame_sat)

/-- `vg_mldsa44_prepare_verifying_key_matrix`, with what the key's flag is. -/
theorem preparePublic44V :
    VerifiedScrubbed target Impl.MlDsa.PPC64LE.Fn.preparePublic44
      (Proof.MlDsa.Prepare.publicContract mlDsa44 abi (96 + 56)) 0 :=
  framedScrubbedAll
    (api := { preparePublicKeyMatrix44Api with contracts := some fun A st => Proof.MlDsa.Prepare.publicContract mlDsa44 A st })
    { code := Impl.MlDsa.PPC64LE.PreparedKey.prepare Impl.MlDsa.PPC64LE.Verify.prims mlDsa44 .verifying
      verified := Proof.MlDsa.PPC64LE.Prepare.public_verified Proof.MlDsa.PPC64LE.Verify.prims_ok (.inl rfl) }
    48 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (by exact pubOut _ (.inl rfl))
    (by exact sides.1.2.2.1)
    (hsat := by ppc_frame_sat)

/-- `vg_mldsa44_prepare_verifying_key_matrix` as emitted meets its contract in constant time and
returns without secret residue. -/
theorem preparePublic44_scrubbed :
    VerifiedScrubbed target Impl.MlDsa.PPC64LE.Fn.preparePublic44
      (preparePublicKeyMatrixContract mlDsa44 abi (96 + 56)) 0 :=
  VerifiedScrubbed.post_mono preparePublic44V id fun _ _ _ _ _ _ h => Proof.MlDsa.Prepare.Prepared.public h

/-- `vg_mldsa44_prepare_signing_key_matrix`, with what the key's flag is. -/
theorem prepareSecret44V :
    VerifiedScrubbed target Impl.MlDsa.PPC64LE.Fn.prepareSecret44
      (Proof.MlDsa.Prepare.secretContract mlDsa44 abi (144 + 56)) 0 :=
  framedScrubbedAll
    (api := { prepareSecretKeyMatrix44Api with contracts := some fun A st => Proof.MlDsa.Prepare.secretContract mlDsa44 A st })
    { code := Impl.CallLr.PPC64LE.callLr "vg_mldsa44_prepare_signing_key_matrix_core"
        (Impl.MlDsa.PPC64LE.PreparedKey.prepare Impl.MlDsa.PPC64LE.Verify.prims mlDsa44 .signing)
      verified := prepareCall_verified (.inl rfl)
        (Proof.MlDsa.PPC64LE.Prepare.secret_verified Proof.MlDsa.PPC64LE.Verify.prims_ok (.inl rfl)) (by lit_decide) _ }
    96 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (by exact secOut _ (.inl rfl))
    (by exact sides.1.2.2.2.1)
    (hsat := by ppc_frame_sat)

/-- `vg_mldsa44_prepare_signing_key_matrix` as emitted meets its contract in constant time and
returns without secret residue. -/
theorem prepareSecret44_scrubbed :
    VerifiedScrubbed target Impl.MlDsa.PPC64LE.Fn.prepareSecret44
      (prepareSecretKeyMatrixContract mlDsa44 abi (144 + 56)) 0 :=
  VerifiedScrubbed.post_mono prepareSecret44V id fun _ _ _ _ _ _ h => Proof.MlDsa.Prepare.Prepared.secret h

/-- The flag of the private matrix key is public. -/
theorem prepareSecret44_public :
    (prepareSecretKeyMatrixOut mlDsa44).Of abi Impl.MlDsa.PPC64LE.Fn.prepareSecret44
      (prepareSecretKeyMatrixContract mlDsa44 abi (144 + 56)) :=
  Proof.MlDsa.Prepare.secret_public prepareSecret44V.verified

/-- `Spec.MlDsa.verify44Api`'s function as emitted
(`Impl.MlDsa.PPC64LE.Fn.verify44`) meets its contract in constant time and
returns without secret residue. -/
theorem verify44_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.MlDsa.PPC64LE.Fn.verify44
      (Spec.MlDsa.verifyContract Spec.MlDsa.mlDsa44 PPC64LE.abi (240 + 56)) 32 :=
  framedScrubbedAll (api := Spec.MlDsa.verify44Api) {
      code := Impl.MlDsa.PPC64LE.Verify.verify44
      verified := Proof.MlDsa.PPC64LE.Verify.verify44_verified }
    192 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (by exact verifyOut Spec.MlDsa.mlDsa44 _)
    (by exact sides.1.2.2.2.2.2.2.2.2.1)
    (hsat := by ppc_frame_sat)

/-- `Spec.MlDsa.matrixVerify44Api`'s
function as emitted (`Impl.MlDsa.PPC64LE.Fn.verifyPrepared44`) meets its
contract in constant time and returns without secret residue. -/
theorem verifyPrepared44_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.MlDsa.PPC64LE.Fn.verifyPrepared44
      (Spec.MlDsa.matrixVerifyContract Spec.MlDsa.mlDsa44 PPC64LE.abi (240 + 56)) 32 :=
  framedScrubbedAll (api := Spec.MlDsa.matrixVerify44Api) {
      code := (Impl.MlDsa.PPC64LE.Verify.verify44E .matrix)
      verified := Proof.MlDsa.PPC64LE.Verify.verifyMatrix44_verified }
    192 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (by exact preparedVerifyOut Spec.MlDsa.mlDsa44 _)
    (by exact sides.1.2.2.2.2.2.2.2.2.2.1)
    (hsat := Verify.matrix_sat (.inl rfl))

/-- `(Spec.MlDsa.verifyMessageCachedApi Spec.MlDsa.mlDsa44 "mldsa44"
"ML-DSA-44")`'s function as emitted
(`Impl.MlDsa.PPC64LE.Fn.verifyMessageCached44`) meets its contract in constant
time and returns without secret residue. -/
theorem verifyMessageCached44_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.MlDsa.PPC64LE.Fn.verifyMessageCached44
      (Proof.MlDsa.PPC64LE.Message.msgVK Spec.MlDsa.mlDsa44 .encoded PPC64LE.abi (240 + 56)) 32 :=
  framedScrubbedAll (api := (Spec.MlDsa.verifyMessageCachedApi Spec.MlDsa.mlDsa44 "mldsa44" "ML-DSA-44")) {
      code := Impl.MlDsa.PPC64LE.Message.verifyMessageCached (Spec.MlDsa.verify44Api.name ++ "_core")
        Impl.MlDsa.PPC64LE.Verify.verify44 Spec.MlDsa.mlDsa44
      verified := Message.verifyMessageCached_verified (.inl rfl) (by decide) Message.verify44Fn _
        (Message.verifyMessageCached_sat (.inl rfl)) }
    192 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (by exact verifyMessageCachedOut Spec.MlDsa.mlDsa44 _)
    (by exact sides.1.2.2.2.2.2.2.2.2.2.2.1)
    (hsat := Proof.MlDsa.PPC64LE.Message.verifyMessageCached_sat56 (.inl rfl))

/-- `vg_mldsa44_verify_message_prepared_matrix` as emitted (`Impl.MlDsa.PPC64LE.Fn.preparedVerifyMessage44`) meets its
contract in constant time and returns without secret residue. -/
theorem preparedVerifyMessage44_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.MlDsa.PPC64LE.Fn.preparedVerifyMessage44
      (Message.msgVK mlDsa44 .matrix abi (240 + 56)) 32 :=
  framedScrubbedAll (api := Spec.MlDsa.matrixVerifyMessage44Api) {
      code := Impl.MlDsa.PPC64LE.Message.verifyMessageCached (s!"vg_{"mldsa44"}_verify_prepared_matrix" ++ "_core")
        (Impl.MlDsa.PPC64LE.Verify.verify44E .matrix) Spec.MlDsa.mlDsa44 .matrix
      verified := Message.verifyMessageCached_verified (.inl rfl) (by decide) Message.verifyPrepared44Fn _
        (Message.matrixVerifyMessage_sat (.inl rfl)) }
    192 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (by exact preparedVerifyMessageOut Spec.MlDsa.mlDsa44 _)
    (by exact sides.1.2.2.2.2.2.2.2.2.2.2.2)
    (hsat := Proof.MlDsa.PPC64LE.Message.matrixVerifyMessage_sat56 (.inl rfl))

/-- `Spec.MlDsa.keyGen65Api`'s function as emitted
(`Impl.MlDsa.PPC64LE.Fn.keyGen65`) meets its contract in constant time and
returns without secret residue. -/
theorem keyGen65_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.MlDsa.PPC64LE.Fn.keyGen65
      (Spec.MlDsa.keyGenContract Spec.MlDsa.mlDsa65 PPC64LE.abi (96 + 56)) 32 :=
  framedScrubbedAll (api := Spec.MlDsa.keyGen65Api) {
      code := Impl.MlDsa.PPC64LE.KeyGen.keyGen65
      verified := Proof.MlDsa.PPC64LE.KeyGen.keyGen65_verified }
    48 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (by exact keyGenOut Spec.MlDsa.mlDsa65 _)
    (by exact sides.2.1.1)
    (hsat := by ppc_frame_sat)

/-- `Spec.MlDsa.pkTr65Api`'s function as emitted (`Impl.MlDsa.PPC64LE.Fn.pkTr65`)
meets its contract in constant time and returns without secret residue. -/
theorem pkTr65_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.MlDsa.PPC64LE.Fn.pkTr65
      (Spec.MlDsa.pkTrContract Spec.MlDsa.mlDsa65 PPC64LE.abi (48 + 56)) 0 :=
  framedScrubbedAll (api := Spec.MlDsa.pkTr65Api) {
      code := Impl.MlDsa.PPC64LE.PkTr.pkTr Spec.MlDsa.mlDsa65
      verified := Proof.MlDsa.PPC64LE.PkTr.pkTr65_verified }
    48 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [], []⟩
    (by exact pkTrOut Spec.MlDsa.mlDsa65 _)
    (by exact sides.2.1.2.1)
    (hsat := by ppc_frame_sat)

/-- `vg_mldsa65_prepare_verifying_key_matrix`, with what the key's flag is. -/
theorem preparePublic65V :
    VerifiedScrubbed target Impl.MlDsa.PPC64LE.Fn.preparePublic65
      (Proof.MlDsa.Prepare.publicContract mlDsa65 abi (96 + 56)) 0 :=
  framedScrubbedAll
    (api := { preparePublicKeyMatrix65Api with contracts := some fun A st => Proof.MlDsa.Prepare.publicContract mlDsa65 A st })
    { code := Impl.MlDsa.PPC64LE.PreparedKey.prepare Impl.MlDsa.PPC64LE.Verify.prims mlDsa65 .verifying
      verified := Proof.MlDsa.PPC64LE.Prepare.public_verified Proof.MlDsa.PPC64LE.Verify.prims_ok (.inr (.inl rfl)) }
    48 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (by exact pubOut _ (.inr (.inl rfl)))
    (by exact sides.2.1.2.2.1)
    (hsat := by ppc_frame_sat)

/-- `vg_mldsa65_prepare_verifying_key_matrix` as emitted meets its contract in constant time and
returns without secret residue. -/
theorem preparePublic65_scrubbed :
    VerifiedScrubbed target Impl.MlDsa.PPC64LE.Fn.preparePublic65
      (preparePublicKeyMatrixContract mlDsa65 abi (96 + 56)) 0 :=
  VerifiedScrubbed.post_mono preparePublic65V id fun _ _ _ _ _ _ h => Proof.MlDsa.Prepare.Prepared.public h

/-- `vg_mldsa65_prepare_signing_key_matrix`, with what the key's flag is. -/
theorem prepareSecret65V :
    VerifiedScrubbed target Impl.MlDsa.PPC64LE.Fn.prepareSecret65
      (Proof.MlDsa.Prepare.secretContract mlDsa65 abi (144 + 56)) 0 :=
  framedScrubbedAll
    (api := { prepareSecretKeyMatrix65Api with contracts := some fun A st => Proof.MlDsa.Prepare.secretContract mlDsa65 A st })
    { code := Impl.CallLr.PPC64LE.callLr "vg_mldsa65_prepare_signing_key_matrix_core"
        (Impl.MlDsa.PPC64LE.PreparedKey.prepare Impl.MlDsa.PPC64LE.Verify.prims mlDsa65 .signing)
      verified := prepareCall_verified (.inr (.inl rfl))
        (Proof.MlDsa.PPC64LE.Prepare.secret_verified Proof.MlDsa.PPC64LE.Verify.prims_ok (.inr (.inl rfl))) (by lit_decide) _ }
    96 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (by exact secOut _ (.inr (.inl rfl)))
    (by exact sides.2.1.2.2.2.1)
    (hsat := by ppc_frame_sat)

/-- `vg_mldsa65_prepare_signing_key_matrix` as emitted meets its contract in constant time and
returns without secret residue. -/
theorem prepareSecret65_scrubbed :
    VerifiedScrubbed target Impl.MlDsa.PPC64LE.Fn.prepareSecret65
      (prepareSecretKeyMatrixContract mlDsa65 abi (144 + 56)) 0 :=
  VerifiedScrubbed.post_mono prepareSecret65V id fun _ _ _ _ _ _ h => Proof.MlDsa.Prepare.Prepared.secret h

/-- The flag of the private matrix key is public. -/
theorem prepareSecret65_public :
    (prepareSecretKeyMatrixOut mlDsa65).Of abi Impl.MlDsa.PPC64LE.Fn.prepareSecret65
      (prepareSecretKeyMatrixContract mlDsa65 abi (144 + 56)) :=
  Proof.MlDsa.Prepare.secret_public prepareSecret65V.verified

/-- `Spec.MlDsa.verify65Api`'s function as emitted
(`Impl.MlDsa.PPC64LE.Fn.verify65`) meets its contract in constant time and
returns without secret residue. -/
theorem verify65_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.MlDsa.PPC64LE.Fn.verify65
      (Spec.MlDsa.verifyContract Spec.MlDsa.mlDsa65 PPC64LE.abi (240 + 56)) 32 :=
  framedScrubbedAll (api := Spec.MlDsa.verify65Api) {
      code := Impl.MlDsa.PPC64LE.Verify.verify65
      verified := Proof.MlDsa.PPC64LE.Verify.verify65_verified }
    192 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (by exact verifyOut Spec.MlDsa.mlDsa65 _)
    (by exact sides.2.1.2.2.2.2.2.2.2.2.1)
    (hsat := by ppc_frame_sat)

/-- `Spec.MlDsa.matrixVerify65Api`'s
function as emitted (`Impl.MlDsa.PPC64LE.Fn.verifyPrepared65`) meets its
contract in constant time and returns without secret residue. -/
theorem verifyPrepared65_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.MlDsa.PPC64LE.Fn.verifyPrepared65
      (Spec.MlDsa.matrixVerifyContract Spec.MlDsa.mlDsa65 PPC64LE.abi (240 + 56)) 32 :=
  framedScrubbedAll (api := Spec.MlDsa.matrixVerify65Api) {
      code := (Impl.MlDsa.PPC64LE.Verify.verify65E .matrix)
      verified := Proof.MlDsa.PPC64LE.Verify.verifyMatrix65_verified }
    192 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (by exact preparedVerifyOut Spec.MlDsa.mlDsa65 _)
    (by exact sides.2.1.2.2.2.2.2.2.2.2.2.1)
    (hsat := Verify.matrix_sat (.inr (.inl rfl)))

/-- `(Spec.MlDsa.verifyMessageCachedApi Spec.MlDsa.mlDsa65 "mldsa65"
"ML-DSA-65")`'s function as emitted
(`Impl.MlDsa.PPC64LE.Fn.verifyMessageCached65`) meets its contract in constant
time and returns without secret residue. -/
theorem verifyMessageCached65_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.MlDsa.PPC64LE.Fn.verifyMessageCached65
      (Proof.MlDsa.PPC64LE.Message.msgVK Spec.MlDsa.mlDsa65 .encoded PPC64LE.abi (240 + 56)) 32 :=
  framedScrubbedAll (api := (Spec.MlDsa.verifyMessageCachedApi Spec.MlDsa.mlDsa65 "mldsa65" "ML-DSA-65")) {
      code := Impl.MlDsa.PPC64LE.Message.verifyMessageCached (Spec.MlDsa.verify65Api.name ++ "_core")
        Impl.MlDsa.PPC64LE.Verify.verify65 Spec.MlDsa.mlDsa65
      verified := Message.verifyMessageCached_verified (.inr (.inl rfl)) (by decide) Message.verify65Fn _
        (Message.verifyMessageCached_sat (.inr (.inl rfl))) }
    192 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (by exact verifyMessageCachedOut Spec.MlDsa.mlDsa65 _)
    (by exact sides.2.1.2.2.2.2.2.2.2.2.2.2.1)
    (hsat := Proof.MlDsa.PPC64LE.Message.verifyMessageCached_sat56 (.inr (.inl rfl)))

/-- `vg_mldsa65_verify_message_prepared_matrix` as emitted (`Impl.MlDsa.PPC64LE.Fn.preparedVerifyMessage65`) meets its
contract in constant time and returns without secret residue. -/
theorem preparedVerifyMessage65_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.MlDsa.PPC64LE.Fn.preparedVerifyMessage65
      (Message.msgVK mlDsa65 .matrix abi (240 + 56)) 32 :=
  framedScrubbedAll (api := Spec.MlDsa.matrixVerifyMessage65Api) {
      code := Impl.MlDsa.PPC64LE.Message.verifyMessageCached (s!"vg_{"mldsa65"}_verify_prepared_matrix" ++ "_core")
        (Impl.MlDsa.PPC64LE.Verify.verify65E .matrix) Spec.MlDsa.mlDsa65 .matrix
      verified := Message.verifyMessageCached_verified (.inr (.inl rfl)) (by decide) Message.verifyPrepared65Fn _
        (Message.matrixVerifyMessage_sat (.inr (.inl rfl))) }
    192 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (by exact preparedVerifyMessageOut Spec.MlDsa.mlDsa65 _)
    (by exact sides.2.1.2.2.2.2.2.2.2.2.2.2.2)
    (hsat := Proof.MlDsa.PPC64LE.Message.matrixVerifyMessage_sat56 (.inr (.inl rfl)))

/-- `Spec.MlDsa.keyGen87Api`'s function as emitted
(`Impl.MlDsa.PPC64LE.Fn.keyGen87`) meets its contract in constant time and
returns without secret residue. -/
theorem keyGen87_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.MlDsa.PPC64LE.Fn.keyGen87
      (Spec.MlDsa.keyGenContract Spec.MlDsa.mlDsa87 PPC64LE.abi (96 + 56)) 32 :=
  framedScrubbedAll (api := Spec.MlDsa.keyGen87Api) {
      code := Impl.MlDsa.PPC64LE.KeyGen.keyGen87
      verified := Proof.MlDsa.PPC64LE.KeyGen.keyGen87_verified }
    48 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (by exact keyGenOut Spec.MlDsa.mlDsa87 _)
    (by exact sides.2.2.1)
    (hsat := by ppc_frame_sat)

/-- `Spec.MlDsa.pkTr87Api`'s function as emitted (`Impl.MlDsa.PPC64LE.Fn.pkTr87`)
meets its contract in constant time and returns without secret residue. -/
theorem pkTr87_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.MlDsa.PPC64LE.Fn.pkTr87
      (Spec.MlDsa.pkTrContract Spec.MlDsa.mlDsa87 PPC64LE.abi (48 + 56)) 0 :=
  framedScrubbedAll (api := Spec.MlDsa.pkTr87Api) {
      code := Impl.MlDsa.PPC64LE.PkTr.pkTr Spec.MlDsa.mlDsa87
      verified := Proof.MlDsa.PPC64LE.PkTr.pkTr87_verified }
    48 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [], []⟩
    (by exact pkTrOut Spec.MlDsa.mlDsa87 _)
    (by exact sides.2.2.2.1)
    (hsat := by ppc_frame_sat)

/-- `vg_mldsa87_prepare_verifying_key_matrix`, with what the key's flag is. -/
theorem preparePublic87V :
    VerifiedScrubbed target Impl.MlDsa.PPC64LE.Fn.preparePublic87
      (Proof.MlDsa.Prepare.publicContract mlDsa87 abi (96 + 56)) 0 :=
  framedScrubbedAll
    (api := { preparePublicKeyMatrix87Api with contracts := some fun A st => Proof.MlDsa.Prepare.publicContract mlDsa87 A st })
    { code := Impl.MlDsa.PPC64LE.PreparedKey.prepare Impl.MlDsa.PPC64LE.Verify.prims mlDsa87 .verifying
      verified := Proof.MlDsa.PPC64LE.Prepare.public_verified Proof.MlDsa.PPC64LE.Verify.prims_ok (.inr (.inr rfl)) }
    48 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (by exact pubOut _ (.inr (.inr rfl)))
    (by exact sides.2.2.2.2.1)
    (hsat := by ppc_frame_sat)

/-- `vg_mldsa87_prepare_verifying_key_matrix` as emitted meets its contract in constant time and
returns without secret residue. -/
theorem preparePublic87_scrubbed :
    VerifiedScrubbed target Impl.MlDsa.PPC64LE.Fn.preparePublic87
      (preparePublicKeyMatrixContract mlDsa87 abi (96 + 56)) 0 :=
  VerifiedScrubbed.post_mono preparePublic87V id fun _ _ _ _ _ _ h => Proof.MlDsa.Prepare.Prepared.public h

/-- `vg_mldsa87_prepare_signing_key_matrix`, with what the key's flag is. -/
theorem prepareSecret87V :
    VerifiedScrubbed target Impl.MlDsa.PPC64LE.Fn.prepareSecret87
      (Proof.MlDsa.Prepare.secretContract mlDsa87 abi (144 + 56)) 0 :=
  framedScrubbedAll
    (api := { prepareSecretKeyMatrix87Api with contracts := some fun A st => Proof.MlDsa.Prepare.secretContract mlDsa87 A st })
    { code := Impl.CallLr.PPC64LE.callLr "vg_mldsa87_prepare_signing_key_matrix_core"
        (Impl.MlDsa.PPC64LE.PreparedKey.prepare Impl.MlDsa.PPC64LE.Verify.prims mlDsa87 .signing)
      verified := prepareCall_verified (.inr (.inr rfl))
        (Proof.MlDsa.PPC64LE.Prepare.secret_verified Proof.MlDsa.PPC64LE.Verify.prims_ok (.inr (.inr rfl))) (by lit_decide) _ }
    96 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (by exact secOut _ (.inr (.inr rfl)))
    (by exact sides.2.2.2.2.2.1)
    (hsat := by ppc_frame_sat)

/-- `vg_mldsa87_prepare_signing_key_matrix` as emitted meets its contract in constant time and
returns without secret residue. -/
theorem prepareSecret87_scrubbed :
    VerifiedScrubbed target Impl.MlDsa.PPC64LE.Fn.prepareSecret87
      (prepareSecretKeyMatrixContract mlDsa87 abi (144 + 56)) 0 :=
  VerifiedScrubbed.post_mono prepareSecret87V id fun _ _ _ _ _ _ h => Proof.MlDsa.Prepare.Prepared.secret h

/-- The flag of the private matrix key is public. -/
theorem prepareSecret87_public :
    (prepareSecretKeyMatrixOut mlDsa87).Of abi Impl.MlDsa.PPC64LE.Fn.prepareSecret87
      (prepareSecretKeyMatrixContract mlDsa87 abi (144 + 56)) :=
  Proof.MlDsa.Prepare.secret_public prepareSecret87V.verified

/-- `Spec.MlDsa.verify87Api`'s function as emitted
(`Impl.MlDsa.PPC64LE.Fn.verify87`) meets its contract in constant time and
returns without secret residue. -/
theorem verify87_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.MlDsa.PPC64LE.Fn.verify87
      (Spec.MlDsa.verifyContract Spec.MlDsa.mlDsa87 PPC64LE.abi (240 + 56)) 32 :=
  framedScrubbedAll (api := Spec.MlDsa.verify87Api) {
      code := Impl.MlDsa.PPC64LE.Verify.verify87
      verified := Proof.MlDsa.PPC64LE.Verify.verify87_verified }
    192 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (by exact verifyOut Spec.MlDsa.mlDsa87 _)
    (by exact sides.2.2.2.2.2.2.2.2.2.2.1)
    (hsat := by ppc_frame_sat)

/-- `Spec.MlDsa.matrixVerify87Api`'s
function as emitted (`Impl.MlDsa.PPC64LE.Fn.verifyPrepared87`) meets its
contract in constant time and returns without secret residue. -/
theorem verifyPrepared87_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.MlDsa.PPC64LE.Fn.verifyPrepared87
      (Spec.MlDsa.matrixVerifyContract Spec.MlDsa.mlDsa87 PPC64LE.abi (240 + 56)) 32 :=
  framedScrubbedAll (api := Spec.MlDsa.matrixVerify87Api) {
      code := (Impl.MlDsa.PPC64LE.Verify.verify87E .matrix)
      verified := Proof.MlDsa.PPC64LE.Verify.verifyMatrix87_verified }
    192 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (by exact preparedVerifyOut Spec.MlDsa.mlDsa87 _)
    (by exact sides.2.2.2.2.2.2.2.2.2.2.2.1)
    (hsat := Verify.matrix_sat (.inr (.inr rfl)))

/-- `(Spec.MlDsa.verifyMessageCachedApi Spec.MlDsa.mlDsa87 "mldsa87"
"ML-DSA-87")`'s function as emitted
(`Impl.MlDsa.PPC64LE.Fn.verifyMessageCached87`) meets its contract in constant
time and returns without secret residue. -/
theorem verifyMessageCached87_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.MlDsa.PPC64LE.Fn.verifyMessageCached87
      (Proof.MlDsa.PPC64LE.Message.msgVK Spec.MlDsa.mlDsa87 .encoded PPC64LE.abi (240 + 56)) 32 :=
  framedScrubbedAll (api := (Spec.MlDsa.verifyMessageCachedApi Spec.MlDsa.mlDsa87 "mldsa87" "ML-DSA-87")) {
      code := Impl.MlDsa.PPC64LE.Message.verifyMessageCached (Spec.MlDsa.verify87Api.name ++ "_core")
        Impl.MlDsa.PPC64LE.Verify.verify87 Spec.MlDsa.mlDsa87
      verified := Message.verifyMessageCached_verified (.inr (.inr rfl)) (by decide) Message.verify87Fn _
        (Message.verifyMessageCached_sat (.inr (.inr rfl))) }
    192 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (by exact verifyMessageCachedOut Spec.MlDsa.mlDsa87 _)
    (by exact sides.2.2.2.2.2.2.2.2.2.2.2.2.1)
    (hsat := Proof.MlDsa.PPC64LE.Message.verifyMessageCached_sat56 (.inr (.inr rfl)))

/-- `vg_mldsa87_verify_message_prepared_matrix` as emitted (`Impl.MlDsa.PPC64LE.Fn.preparedVerifyMessage87`) meets its
contract in constant time and returns without secret residue. -/
theorem preparedVerifyMessage87_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.MlDsa.PPC64LE.Fn.preparedVerifyMessage87
      (Message.msgVK mlDsa87 .matrix abi (240 + 56)) 32 :=
  framedScrubbedAll (api := Spec.MlDsa.matrixVerifyMessage87Api) {
      code := Impl.MlDsa.PPC64LE.Message.verifyMessageCached (s!"vg_{"mldsa87"}_verify_prepared_matrix" ++ "_core")
        (Impl.MlDsa.PPC64LE.Verify.verify87E .matrix) Spec.MlDsa.mlDsa87 .matrix
      verified := Message.verifyMessageCached_verified (.inr (.inr rfl)) (by decide) Message.verifyPrepared87Fn _
        (Message.matrixVerifyMessage_sat (.inr (.inr rfl))) }
    192 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (by exact preparedVerifyMessageOut Spec.MlDsa.mlDsa87 _)
    (by exact sides.2.2.2.2.2.2.2.2.2.2.2.2.2)
    (hsat := Proof.MlDsa.PPC64LE.Message.matrixVerifyMessage_sat56 (.inr (.inr rfl)))

/-! ## Deterministic signing

`vg_mldsa*_sign_message_deterministic` and
`vg_mldsa*_sign_message_prepared_deterministic_matrix`: the code of
`vg_mldsa*_sign_message` (or `_prepared_matrix`) with `setup` before its core, which
passes the address of the table of 32 zero bytes (`Det.zeroRnd`) as `rnd`
(`Proof/MlDsa/PPC64LE/Deterministic.lean`). -/

open VG.Proof.MlDsa.Det (zeroRnd bytesAt_zero)

/-- The postcondition of signing a message, of the bytes it reads. -/
private def SignPost (p : Params) (sk msg ctx rnd sg sg' : List Byte) (r : BitVec 32) : Prop :=
  match formatMessage ctx msg with
  | none => r = 2 ∧ sg' = sg
  | some M' => Outcome (fun b => signInternal p b sk M' rnd) r sg'

/-- The deterministic contract can be met. -/
theorem detSat {p : Params} (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) :
    ∃ s, (signMessageDeterministicContract p (abi.withConsts [zeroRnd]) 288).pre s := by
  have hs := msSat_pre288 hp
  simp only [Message.msgSK] at hs
  refine Proof.MlDsa.PPC64LE.Det.sat_of_hed (k := ⟨.u8, p.skLen⟩) (L := p.sigLen) (W := messageScratchWords p) hs
    (by show (0xA000 : BitVec 64).toNat % 64 = 0; decide) ?_ (fun _ _ _ => trivial)
  intro R hR
  simp only [Message.msSat, List.mem_cons, List.not_mem_nil, or_false] at hR
  rcases hp with rfl | rfl | rfl <;>
    rcases hR with rfl | rfl | rfl <;> exact Region.disjoint_of_sep (by decide)

/-- The deterministic contract of matrix keys can be met. -/
theorem detPreparedSat {p : Params} (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) {stack : Nat}
    (hst : stack = 288 ∨ stack = 288 + 56 := by decide) :
    ∃ s, (matrixSignMessageDeterministicContract p (abi.withConsts [zeroRnd]) stack).pre s := by
  have hs := pmsSat_pre288 hp hst
  simp only [Message.msgSK] at hs
  refine Proof.MlDsa.PPC64LE.Det.sat_of_hed (k := ⟨.u64, matrixSecretKeyWords p⟩) (L := p.sigLen)
    (W := matrixMessageScratchWords p) hs (by show (0xA000 : BitVec 64).toNat % 64 = 0; decide) ?_
    (fun m' hm' h => SecretHolds.congr (p := p) (k := .matrix) (bytesAt_of (Nat.le_refl _)
      fun a ha => (hm' _ (List.mem_cons_self ..) a (by exact ha)).symm) h)
  intro R hR
  simp only [Message.pmsSat, List.mem_cons, List.not_mem_nil, or_false] at hR
  rcases hp with rfl | rfl | rfl <;>
    rcases hR with rfl | rfl | rfl <;> exact Region.disjoint_of_sep (by decide)

/-- The scrub checks of the deterministic functions' code. -/
theorem detSides :
    scrubSide (.seq (.block Impl.MlDsa.PPC64LE.Deterministic.setup) (Impl.MlDsa.PPC64LE.Fn.wiped .r10 (8 * Spec.MlDsa.messageScratchWords Spec.MlDsa.mlDsa44) "vg_mldsa44_sign_message_core" (Impl.MlDsa.PPC64LE.Message.signMessage (Spec.MlDsa.sign44Api.name ++ "_core") Impl.MlDsa.PPC64LE.Sign.sign44 Spec.MlDsa.mlDsa44))) 96 32 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩ = true ∧
    scrubSide (.seq (.block Impl.MlDsa.PPC64LE.Deterministic.setup) (Impl.MlDsa.PPC64LE.Fn.wiped .r10 (8 * Spec.MlDsa.matrixMessageScratchWords Spec.MlDsa.mlDsa44) "vg_mldsa44_sign_message_prepared_matrix_core" (Impl.MlDsa.PPC64LE.Message.signMessage (s!"vg_{"mldsa44"}_sign_prepared_matrix" ++ "_core") (Impl.MlDsa.PPC64LE.Sign.sign44E .matrix) Spec.MlDsa.mlDsa44 .matrix))) 96 32 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩ = true ∧
    scrubSide (.seq (.block Impl.MlDsa.PPC64LE.Deterministic.setup) (Impl.MlDsa.PPC64LE.Fn.wiped .r10 (8 * Spec.MlDsa.messageScratchWords Spec.MlDsa.mlDsa65) "vg_mldsa65_sign_message_core" (Impl.MlDsa.PPC64LE.Message.signMessage (Spec.MlDsa.sign65Api.name ++ "_core") Impl.MlDsa.PPC64LE.Sign.sign65 Spec.MlDsa.mlDsa65))) 96 32 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩ = true ∧
    scrubSide (.seq (.block Impl.MlDsa.PPC64LE.Deterministic.setup) (Impl.MlDsa.PPC64LE.Fn.wiped .r10 (8 * Spec.MlDsa.matrixMessageScratchWords Spec.MlDsa.mlDsa65) "vg_mldsa65_sign_message_prepared_matrix_core" (Impl.MlDsa.PPC64LE.Message.signMessage (s!"vg_{"mldsa65"}_sign_prepared_matrix" ++ "_core") (Impl.MlDsa.PPC64LE.Sign.sign65E .matrix) Spec.MlDsa.mlDsa65 .matrix))) 96 32 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩ = true ∧
    scrubSide (.seq (.block Impl.MlDsa.PPC64LE.Deterministic.setup) (Impl.MlDsa.PPC64LE.Fn.wiped .r10 (8 * Spec.MlDsa.messageScratchWords Spec.MlDsa.mlDsa87) "vg_mldsa87_sign_message_core" (Impl.MlDsa.PPC64LE.Message.signMessage (Spec.MlDsa.sign87Api.name ++ "_core") Impl.MlDsa.PPC64LE.Sign.sign87 Spec.MlDsa.mlDsa87))) 96 32 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩ = true ∧
    scrubSide (.seq (.block Impl.MlDsa.PPC64LE.Deterministic.setup) (Impl.MlDsa.PPC64LE.Fn.wiped .r10 (8 * Spec.MlDsa.matrixMessageScratchWords Spec.MlDsa.mlDsa87) "vg_mldsa87_sign_message_prepared_matrix_core" (Impl.MlDsa.PPC64LE.Message.signMessage (s!"vg_{"mldsa87"}_sign_prepared_matrix" ++ "_core") (Impl.MlDsa.PPC64LE.Sign.sign87E .matrix) Spec.MlDsa.mlDsa87 .matrix))) 96 32 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩ = true := by
  lit_decide_all

/-! ## Signing, wiping `scratch`

Each signing function calls its code, then zeroes the whole of `scratch` (`Fn.wiped`, `wipedV`): it meets the contract
with `scratch` left zero (`Proof.MlDsa.Sign.signContractK` and the like, `*V`), and so the registration's contract
(`*_scrubbed`), and what it leaves in `scratch` is public (`*_public`). -/

open VG.Proof.MlDsa.Sign.Wiped (Reads Wipes) in
/-- Signing's code `body`, verified with `S` bytes of stack, called by `Fn.wiped`, which then zeroes the `n` bytes of
`scratch`: verified with `S + 48`, and with `post'`, `post` with those bytes zero. -/
theorem wipedV {sg : Sig} {pre : Curry (sg.words 64) (Mem → Prop)} {post post' : sg.Post 64} {wa : Bool}
    {leak : Option (Curry (sg.words 64) (Mem → List Nat))} {i k n : Nat} {name : String} {body : Prog isa}
    (S : Nat) (h : Verified target body (sg.contract abi pre post wa S leak)) (hr : Reads 64 sg pre post leak)
    (hw : Wipes 64 sg post post' i k n) (hd : sdepth body ≤ S)
    (hsat : ∃ s, (sg.contract abi pre post' wa (S + 48) leak).pre s)
    (hk : (sg.words 64).length ≤ 8 := by decide) (hl : Sig.noLists sg.params = true := by decide)
    (hn : n < 2 ^ 32 := by decide) (hst : S + 48 < 2 ^ 64 := by decide) :
    Verified target (Impl.MlDsa.PPC64LE.Fn.wiped (argRegs.getD i .r3) n name body)
      (sg.contract abi pre post' wa (S + 48) leak) := by
  obtain ⟨ps₁, ps₂, nm, hps, hi⟩ := hw.params
  exact Verified.callWipe' (stack := S) h Proof.Zeroize.PPC64LE.verified hk hl hps hi hw.le hn hst hd
    (by decide) (Nat.zero_le _) hr.onPre hr.onPost hw.out hw.wiped hsat hr.onLeak

theorem encodedV {p : Params} {S : Nat} {c : Prog isa} (h : Verified target c (Message.msgSK p .encoded abi S)) :
    Verified target c (signMessageContract p abi S) := h

theorem matrixV {p : Params} {S : Nat} {c : Prog isa} (h : Verified target c (Message.msgSK p .matrix abi S)) :
    Verified target c (matrixSignMessageContract p abi S) := h

/-- Code verified against `signMessageContractK`, with `setup` before it, is verified against
`signMessageDetContractK`: with `scratch` zeroed on return. -/
theorem detVerifiedK {p : Params} {c : Prog isa}
    (hv : Verified target c (Proof.MlDsa.Sign.signMessageContractK p (Proof.MlDsa.Sign.Wiped.messageZeros p) abi 288))
    (hsat : ∃ s, (Proof.MlDsa.Sign.signMessageDetContractK p (Proof.MlDsa.Sign.Wiped.messageZeros p)
      (abi.withConsts [zeroRnd]) 288).pre s) :
    Verified target (.seq (.block Impl.MlDsa.PPC64LE.Deterministic.setup) c)
      (Proof.MlDsa.Sign.signMessageDetContractK p (Proof.MlDsa.Sign.Wiped.messageZeros p)
        (abi.withConsts [zeroRnd]) 288) :=
  Proof.MlDsa.PPC64LE.Det.verified (k := ⟨.u8, p.skLen⟩) (L := p.sigLen) (W := messageScratchWords p) hv
    (fun vs z m hl _ _ => by
      match_len vs, hl with
      | [_, _, _, _, _, _, _], _ => trivial)
    (fun vs z m m' r hl hz h => by
      match_len vs, hl with
      | [sk, msg, ml, ctx, cl, sg, sc], _ =>
        have h' : SignPost p (Spec.Sha3.bytesAt m sk p.skLen) (Spec.Sha3.bytesAt m msg ((ArgWord.int abi.ptrBits).ofRaw ml).toNat)
          (Spec.Sha3.bytesAt m ctx ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) (Spec.Sha3.bytesAt m z 32)
          (Spec.Sha3.bytesAt m sg p.sigLen) (Spec.Sha3.bytesAt m' sg p.sigLen) r := h.1
        rw [bytesAt_zero hz] at h'
        exact ⟨h', h.2⟩)
    (fun vs z m hl hz => by
      match_len vs, hl with
      | [sk, msg, ml, ctx, cl, sg, sc], _ =>
        show signMessageLeak p (Spec.Sha3.bytesAt m sk p.skLen) (Spec.Sha3.bytesAt m msg ((ArgWord.int abi.ptrBits).ofRaw ml).toNat)
          (Spec.Sha3.bytesAt m ctx ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) (Spec.Sha3.bytesAt m z 32) =
          signMessageLeak p (Spec.Sha3.bytesAt m sk p.skLen) (Spec.Sha3.bytesAt m msg ((ArgWord.int abi.ptrBits).ofRaw ml).toNat)
          (Spec.Sha3.bytesAt m ctx ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) deterministicRnd
        rw [bytesAt_zero hz]) hsat

/-- `detVerifiedK`, with a matrix key. -/
theorem detPreparedVerifiedK {p : Params} {c : Prog isa}
    (hv : Verified target c (Proof.MlDsa.Sign.matrixSignMessageContractK p
      (Proof.MlDsa.Sign.Wiped.matrixMessageZeros p) abi 288))
    (hsat : ∃ s, (Proof.MlDsa.Sign.matrixSignMessageDetContractK p (Proof.MlDsa.Sign.Wiped.matrixMessageZeros p)
      (abi.withConsts [zeroRnd]) 288).pre s) :
    Verified target (.seq (.block Impl.MlDsa.PPC64LE.Deterministic.setup) c)
      (Proof.MlDsa.Sign.matrixSignMessageDetContractK p (Proof.MlDsa.Sign.Wiped.matrixMessageZeros p)
        (abi.withConsts [zeroRnd]) 288) :=
  Proof.MlDsa.PPC64LE.Det.verified (k := ⟨.u64, matrixSecretKeyWords p⟩) (L := p.sigLen)
    (W := matrixMessageScratchWords p) hv
    (fun vs z m hl _ h => by
      match_len vs, hl with
      | [_, _, _, _, _, _, _], _ => exact h)
    (fun vs z m m' r hl hz h => by
      match_len vs, hl with
      | [sk, msg, ml, ctx, cl, sg, sc], _ =>
        have h' : SignPost p (Spec.Sha3.bytesAt m sk p.skLen) (Spec.Sha3.bytesAt m msg ((ArgWord.int abi.ptrBits).ofRaw ml).toNat)
          (Spec.Sha3.bytesAt m ctx ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) (Spec.Sha3.bytesAt m z 32)
          (Spec.Sha3.bytesAt m sg p.sigLen) (Spec.Sha3.bytesAt m' sg p.sigLen) r := h.1
        rw [bytesAt_zero hz] at h'
        exact ⟨h', h.2⟩)
    (fun vs z m hl hz => by
      match_len vs, hl with
      | [sk, msg, ml, ctx, cl, sg, sc], _ =>
        refine congrArg (matrixKeyLeak p.skLen m sk ++ ·) ?_
        show signMessageLeak p (Spec.Sha3.bytesAt m sk p.skLen) (Spec.Sha3.bytesAt m msg ((ArgWord.int abi.ptrBits).ofRaw ml).toNat)
          (Spec.Sha3.bytesAt m ctx ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) (Spec.Sha3.bytesAt m z 32) =
          signMessageLeak p (Spec.Sha3.bytesAt m sk p.skLen) (Spec.Sha3.bytesAt m msg ((ArgWord.int abi.ptrBits).ofRaw ml).toNat)
          (Spec.Sha3.bytesAt m ctx ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) deterministicRnd
        rw [bytesAt_zero hz]) hsat

open VG.Proof.MlDsa.Sign.Wiped

section
variable (p : Params) (stack : Nat)

theorem signOutK :
    PostOut (Proof.MlDsa.Sign.signContractK p (signZeros p) PPC64LE.abi stack) ((signSig p).retBits 64) :=
  postOut_of_local ScrubAbi.plain (sign_readsK p 64).onExit

theorem preparedSignOutK :
    PostOut (Proof.MlDsa.Sign.matrixSignContractK p (matrixSignZeros p) PPC64LE.abi stack)
      ((matrixSignSig p).retBits 64) :=
  postOut_of_local ScrubAbi.plain (matrixSign_readsK p 64).onExit

theorem signMessageOutK :
    PostOut (Proof.MlDsa.Sign.signMessageContractK p (messageZeros p) PPC64LE.abi stack)
      ((signMessageSig p).retBits 64) :=
  postOut_of_local ScrubAbi.plain (signMessage_readsK p 64).onExit

theorem preparedSignMessageOutK :
    PostOut (Proof.MlDsa.Sign.matrixSignMessageContractK p (matrixMessageZeros p) PPC64LE.abi stack)
      ((matrixSignMessageSig p).retBits 64) :=
  postOut_of_local ScrubAbi.plain (matrixSignMessage_readsK p 64).onExit

theorem detSignMessageOutK :
    PostOut (Proof.MlDsa.Sign.signMessageDetContractK p (messageZeros p) (PPC64LE.abi.withConsts [zeroRnd]) stack)
      ((signMessageDeterministicSig p).retBits 64) :=
  postOut_of_local (ScrubAbi.consts _) (signMessageDet_readsK p 64).onExit

theorem detPreparedSignMessageOutK :
    PostOut (Proof.MlDsa.Sign.matrixSignMessageDetContractK p (matrixMessageZeros p)
      (PPC64LE.abi.withConsts [zeroRnd]) stack) ((matrixSignMessageDeterministicSig p).retBits 64) :=
  postOut_of_local (ScrubAbi.consts _) (matrixSignMessageDet_readsK p 64).onExit

end

theorem sign44V :
    VerifiedScrubbed target Impl.MlDsa.PPC64LE.Fn.sign44
      (Proof.MlDsa.Sign.signContractK mlDsa44 (signZeros mlDsa44) abi (288 + 56)) 32 :=
  framedScrubbedAll (api := Proof.MlDsa.Sign.signApiK Spec.MlDsa.sign44Api mlDsa44 (signZeros mlDsa44))
    { code := Impl.MlDsa.PPC64LE.Fn.wiped .r7 (8 * scratchWords mlDsa44) (Spec.MlDsa.sign44Api.name ++ "_core")
        Impl.MlDsa.PPC64LE.Sign.sign44
      verified := wipedV 240 Proof.MlDsa.PPC64LE.Sign.sign44_verified (sign_reads _ _) (sign_wipes _ _)
        (by lit_decide) (by ppc_frame_sat) }
    96 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (by exact signOutK mlDsa44 _) (by exact sides.1.2.2.2.2.1)
    (hsat := by ppc_frame_sat)

theorem sign44_scrubbed :
    VerifiedScrubbed target Impl.MlDsa.PPC64LE.Fn.sign44 (Spec.MlDsa.signContract mlDsa44 abi (288 + 56)) 32 :=
  VerifiedScrubbed.post_mono sign44V id fun _ _ _ _ _ _ _ _ h => h.1

theorem sign44_public :
    (signScratchOut mlDsa44).Of abi Impl.MlDsa.PPC64LE.Fn.sign44 (Spec.MlDsa.signContract mlDsa44 abi (288 + 56)) :=
  Proof.MlDsa.Sign.sign_public sign44V.verified

theorem signPrepared44V :
    VerifiedScrubbed target Impl.MlDsa.PPC64LE.Fn.signPrepared44
      (Proof.MlDsa.Sign.matrixSignContractK mlDsa44 (matrixSignZeros mlDsa44) abi (240 + 56)) 32 :=
  framedScrubbedAll (api := Proof.MlDsa.Sign.matrixSignApiK Spec.MlDsa.matrixSign44Api mlDsa44 (matrixSignZeros mlDsa44))
    { code := Impl.MlDsa.PPC64LE.Fn.wiped .r7 (8 * matrixScratchWords mlDsa44) "vg_mldsa44_sign_prepared_matrix_core"
        (Impl.MlDsa.PPC64LE.Sign.sign44E .matrix)
      verified := wipedV 192 Proof.MlDsa.PPC64LE.Sign.signMatrix44_verified (matrixSign_reads _ _)
        (matrixSign_wipes _ _) (by lit_decide) (Sign.matrix_sat (.inl rfl)) }
    96 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (by exact preparedSignOutK mlDsa44 _) (by exact sides.1.2.2.2.2.2.1)
    (hsat := Sign.matrix_sat (.inl rfl))

theorem signPrepared44_scrubbed :
    VerifiedScrubbed target Impl.MlDsa.PPC64LE.Fn.signPrepared44
      (Spec.MlDsa.matrixSignContract mlDsa44 abi (240 + 56)) 32 :=
  VerifiedScrubbed.post_mono signPrepared44V id fun _ _ _ _ _ _ _ _ h => h.1

theorem signPrepared44_public :
    (matrixSignScratchOut mlDsa44).Of abi Impl.MlDsa.PPC64LE.Fn.signPrepared44
      (Spec.MlDsa.matrixSignContract mlDsa44 abi (240 + 56)) :=
  Proof.MlDsa.Sign.matrixSign_public signPrepared44V.verified

/-- The message signing code, called then wiping `scratch`. -/
theorem signMessageCore44 :
    Verified target
      (Impl.MlDsa.PPC64LE.Fn.wiped .r10 (8 * messageScratchWords mlDsa44) "vg_mldsa44_sign_message_core"
        (Impl.MlDsa.PPC64LE.Message.signMessage (Spec.MlDsa.sign44Api.name ++ "_core")
          Impl.MlDsa.PPC64LE.Sign.sign44 mlDsa44))
      (Proof.MlDsa.Sign.signMessageContractK mlDsa44 (messageZeros mlDsa44) abi 288) :=
  wipedV 240 (encodedV (Message.signMessage_verified (.inl rfl) (by decide) Message.sign44Fn _
      (Message.signMessage_sat (.inl rfl)))) (signMessage_reads _ _) (signMessage_wipes _ _)
    (by lit_decide) (by exact ⟨_, msSat_pre288 (.inl rfl)⟩)

theorem signMessage44V :
    VerifiedScrubbed target Impl.MlDsa.PPC64LE.Fn.signMessage44
      (Proof.MlDsa.Sign.signMessageContractK mlDsa44 (messageZeros mlDsa44) abi (288 + 56)) 32 :=
  framedScrubbedAll (api := Proof.MlDsa.Sign.signMessageApiK Spec.MlDsa.signMessage44Api mlDsa44 (messageZeros mlDsa44))
    { code := Impl.MlDsa.PPC64LE.Fn.wiped .r10 (8 * messageScratchWords mlDsa44) "vg_mldsa44_sign_message_core"
        (Impl.MlDsa.PPC64LE.Message.signMessage (Spec.MlDsa.sign44Api.name ++ "_core")
          Impl.MlDsa.PPC64LE.Sign.sign44 mlDsa44)
      verified := signMessageCore44 }
    96 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (by exact signMessageOutK mlDsa44 _) (by exact sides.1.2.2.2.2.2.2.1)
    (hsat := by ppc_frame_sat)

theorem signMessage44_scrubbed :
    VerifiedScrubbed target Impl.MlDsa.PPC64LE.Fn.signMessage44
      (Spec.MlDsa.signMessageContract mlDsa44 abi (288 + 56)) 32 :=
  VerifiedScrubbed.post_mono signMessage44V id fun _ _ _ _ _ _ _ _ _ _ _ h => h.1

theorem signMessage44_public :
    (signMessageScratchOut mlDsa44).Of abi Impl.MlDsa.PPC64LE.Fn.signMessage44
      (Spec.MlDsa.signMessageContract mlDsa44 abi (288 + 56)) :=
  Proof.MlDsa.Sign.signMessage_public signMessage44V.verified

/-- The message signing code with a matrix key, called then wiping `scratch`. -/
theorem preparedSignMessageCore44 :
    Verified target
      (Impl.MlDsa.PPC64LE.Fn.wiped .r10 (8 * matrixMessageScratchWords mlDsa44)
        "vg_mldsa44_sign_message_prepared_matrix_core"
        (Impl.MlDsa.PPC64LE.Message.signMessage (s!"vg_{"mldsa44"}_sign_prepared_matrix" ++ "_core")
          (Impl.MlDsa.PPC64LE.Sign.sign44E .matrix) mlDsa44 .matrix))
      (Proof.MlDsa.Sign.matrixSignMessageContractK mlDsa44 (matrixMessageZeros mlDsa44) abi 288) :=
  wipedV 240 (matrixV (Message.signMessage_verified (.inl rfl) (by decide) Message.signPrepared44Fn _
      (Message.matrixSignMessage_sat (.inl rfl)))) (matrixSignMessage_reads _ _) (matrixSignMessage_wipes _ _)
    (by lit_decide) (by exact ⟨_, pmsSat_pre288 (.inl rfl)⟩)

theorem preparedSignMessage44V :
    VerifiedScrubbed target Impl.MlDsa.PPC64LE.Fn.preparedSignMessage44
      (Proof.MlDsa.Sign.matrixSignMessageContractK mlDsa44 (matrixMessageZeros mlDsa44) abi (288 + 56)) 32 :=
  framedScrubbedAll (api := Proof.MlDsa.Sign.matrixSignMessageApiK Spec.MlDsa.matrixSignMessage44Api mlDsa44
      (matrixMessageZeros mlDsa44))
    { code := Impl.MlDsa.PPC64LE.Fn.wiped .r10 (8 * matrixMessageScratchWords mlDsa44)
        "vg_mldsa44_sign_message_prepared_matrix_core"
        (Impl.MlDsa.PPC64LE.Message.signMessage (s!"vg_{"mldsa44"}_sign_prepared_matrix" ++ "_core")
          (Impl.MlDsa.PPC64LE.Sign.sign44E .matrix) mlDsa44 .matrix)
      verified := preparedSignMessageCore44 }
    96 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (by exact preparedSignMessageOutK mlDsa44 _) (by exact sides.1.2.2.2.2.2.2.2.1)
    (hsat := by exact ⟨_, pmsSat_pre288 (.inl rfl) (stack := 288 + 56)⟩)

theorem preparedSignMessage44_scrubbed :
    VerifiedScrubbed target Impl.MlDsa.PPC64LE.Fn.preparedSignMessage44
      (Spec.MlDsa.matrixSignMessageContract mlDsa44 abi (288 + 56)) 32 :=
  VerifiedScrubbed.post_mono preparedSignMessage44V id fun _ _ _ _ _ _ _ _ _ _ _ h => h.1

theorem preparedSignMessage44_public :
    (matrixSignMessageScratchOut mlDsa44).Of abi Impl.MlDsa.PPC64LE.Fn.preparedSignMessage44
      (Spec.MlDsa.matrixSignMessageContract mlDsa44 abi (288 + 56)) :=
  Proof.MlDsa.Sign.matrixSignMessage_public preparedSignMessage44V.verified

theorem signMessageDeterministic44V :
    VerifiedScrubbed target Impl.MlDsa.PPC64LE.Deterministic.signMessage44
      (Proof.MlDsa.Sign.signMessageDetContractK mlDsa44 (messageZeros mlDsa44) (abi.withConsts [zeroRnd])
        (288 + 56)) 32 :=
  framedScrubbedAll (api := Proof.MlDsa.Sign.signMessageDetApiK Spec.MlDsa.signMessageDeterministic44Api mlDsa44
      (messageZeros mlDsa44))
    { code := .seq (.block Impl.MlDsa.PPC64LE.Deterministic.setup)
        (Impl.MlDsa.PPC64LE.Fn.wiped .r10 (8 * messageScratchWords mlDsa44) "vg_mldsa44_sign_message_core"
        (Impl.MlDsa.PPC64LE.Message.signMessage (Spec.MlDsa.sign44Api.name ++ "_core")
          Impl.MlDsa.PPC64LE.Sign.sign44 mlDsa44))
      verified := detVerifiedK signMessageCore44 (detSat (.inl rfl)) }
    96 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (by exact detSignMessageOutK mlDsa44 _) (by exact detSides.1)
    (hsat := by ppc_frame_sat)

theorem signMessageDeterministic44_scrubbed :
    VerifiedScrubbed target Impl.MlDsa.PPC64LE.Deterministic.signMessage44
      (Spec.MlDsa.signMessageDeterministicContract mlDsa44 (abi.withConsts [zeroRnd]) (288 + 56)) 32 :=
  VerifiedScrubbed.post_mono signMessageDeterministic44V id fun _ _ _ _ _ _ _ _ _ _ h => h.1

theorem signMessageDeterministic44_public :
    (signMessageDeterministicScratchOut mlDsa44).Of (abi.withConsts [zeroRnd])
      Impl.MlDsa.PPC64LE.Deterministic.signMessage44
      (Spec.MlDsa.signMessageDeterministicContract mlDsa44 (abi.withConsts [zeroRnd]) (288 + 56)) :=
  Proof.MlDsa.Sign.signMessageDet_public signMessageDeterministic44V.verified

theorem preparedSignMessageDeterministic44V :
    VerifiedScrubbed target Impl.MlDsa.PPC64LE.Deterministic.preparedSignMessage44
      (Proof.MlDsa.Sign.matrixSignMessageDetContractK mlDsa44 (matrixMessageZeros mlDsa44)
        (abi.withConsts [zeroRnd]) (288 + 56)) 32 :=
  framedScrubbedAll (api := Proof.MlDsa.Sign.matrixSignMessageDetApiK
      Spec.MlDsa.matrixSignMessageDeterministic44Api mlDsa44 (matrixMessageZeros mlDsa44))
    { code := .seq (.block Impl.MlDsa.PPC64LE.Deterministic.setup)
        (Impl.MlDsa.PPC64LE.Fn.wiped .r10 (8 * matrixMessageScratchWords mlDsa44)
        "vg_mldsa44_sign_message_prepared_matrix_core"
        (Impl.MlDsa.PPC64LE.Message.signMessage (s!"vg_{"mldsa44"}_sign_prepared_matrix" ++ "_core")
          (Impl.MlDsa.PPC64LE.Sign.sign44E .matrix) mlDsa44 .matrix))
      verified := detPreparedVerifiedK preparedSignMessageCore44 (detPreparedSat (.inl rfl)) }
    96 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (by exact detPreparedSignMessageOutK mlDsa44 _) (by exact detSides.2.1)
    (hsat := detPreparedSat (.inl rfl))

theorem preparedSignMessageDeterministic44_scrubbed :
    VerifiedScrubbed target Impl.MlDsa.PPC64LE.Deterministic.preparedSignMessage44
      (Spec.MlDsa.matrixSignMessageDeterministicContract mlDsa44 (abi.withConsts [zeroRnd]) (288 + 56)) 32 :=
  VerifiedScrubbed.post_mono preparedSignMessageDeterministic44V id fun _ _ _ _ _ _ _ _ _ _ h => h.1

theorem preparedSignMessageDeterministic44_public :
    (matrixSignMessageDeterministicScratchOut mlDsa44).Of (abi.withConsts [zeroRnd])
      Impl.MlDsa.PPC64LE.Deterministic.preparedSignMessage44
      (Spec.MlDsa.matrixSignMessageDeterministicContract mlDsa44 (abi.withConsts [zeroRnd]) (288 + 56)) :=
  Proof.MlDsa.Sign.matrixSignMessageDet_public preparedSignMessageDeterministic44V.verified

theorem sign65V :
    VerifiedScrubbed target Impl.MlDsa.PPC64LE.Fn.sign65
      (Proof.MlDsa.Sign.signContractK mlDsa65 (signZeros mlDsa65) abi (288 + 56)) 32 :=
  framedScrubbedAll (api := Proof.MlDsa.Sign.signApiK Spec.MlDsa.sign65Api mlDsa65 (signZeros mlDsa65))
    { code := Impl.MlDsa.PPC64LE.Fn.wiped .r7 (8 * scratchWords mlDsa65) (Spec.MlDsa.sign65Api.name ++ "_core")
        Impl.MlDsa.PPC64LE.Sign.sign65
      verified := wipedV 240 Proof.MlDsa.PPC64LE.Sign.sign65_verified (sign_reads _ _) (sign_wipes _ _)
        (by lit_decide) (by ppc_frame_sat) }
    96 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (by exact signOutK mlDsa65 _) (by exact sides.2.1.2.2.2.2.1)
    (hsat := by ppc_frame_sat)

theorem sign65_scrubbed :
    VerifiedScrubbed target Impl.MlDsa.PPC64LE.Fn.sign65 (Spec.MlDsa.signContract mlDsa65 abi (288 + 56)) 32 :=
  VerifiedScrubbed.post_mono sign65V id fun _ _ _ _ _ _ _ _ h => h.1

theorem sign65_public :
    (signScratchOut mlDsa65).Of abi Impl.MlDsa.PPC64LE.Fn.sign65 (Spec.MlDsa.signContract mlDsa65 abi (288 + 56)) :=
  Proof.MlDsa.Sign.sign_public sign65V.verified

theorem signPrepared65V :
    VerifiedScrubbed target Impl.MlDsa.PPC64LE.Fn.signPrepared65
      (Proof.MlDsa.Sign.matrixSignContractK mlDsa65 (matrixSignZeros mlDsa65) abi (240 + 56)) 32 :=
  framedScrubbedAll (api := Proof.MlDsa.Sign.matrixSignApiK Spec.MlDsa.matrixSign65Api mlDsa65 (matrixSignZeros mlDsa65))
    { code := Impl.MlDsa.PPC64LE.Fn.wiped .r7 (8 * matrixScratchWords mlDsa65) "vg_mldsa65_sign_prepared_matrix_core"
        (Impl.MlDsa.PPC64LE.Sign.sign65E .matrix)
      verified := wipedV 192 Proof.MlDsa.PPC64LE.Sign.signMatrix65_verified (matrixSign_reads _ _)
        (matrixSign_wipes _ _) (by lit_decide) (Sign.matrix_sat (.inr (.inl rfl))) }
    96 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (by exact preparedSignOutK mlDsa65 _) (by exact sides.2.1.2.2.2.2.2.1)
    (hsat := Sign.matrix_sat (.inr (.inl rfl)))

theorem signPrepared65_scrubbed :
    VerifiedScrubbed target Impl.MlDsa.PPC64LE.Fn.signPrepared65
      (Spec.MlDsa.matrixSignContract mlDsa65 abi (240 + 56)) 32 :=
  VerifiedScrubbed.post_mono signPrepared65V id fun _ _ _ _ _ _ _ _ h => h.1

theorem signPrepared65_public :
    (matrixSignScratchOut mlDsa65).Of abi Impl.MlDsa.PPC64LE.Fn.signPrepared65
      (Spec.MlDsa.matrixSignContract mlDsa65 abi (240 + 56)) :=
  Proof.MlDsa.Sign.matrixSign_public signPrepared65V.verified

/-- The message signing code, called then wiping `scratch`. -/
theorem signMessageCore65 :
    Verified target
      (Impl.MlDsa.PPC64LE.Fn.wiped .r10 (8 * messageScratchWords mlDsa65) "vg_mldsa65_sign_message_core"
        (Impl.MlDsa.PPC64LE.Message.signMessage (Spec.MlDsa.sign65Api.name ++ "_core")
          Impl.MlDsa.PPC64LE.Sign.sign65 mlDsa65))
      (Proof.MlDsa.Sign.signMessageContractK mlDsa65 (messageZeros mlDsa65) abi 288) :=
  wipedV 240 (encodedV (Message.signMessage_verified (.inr (.inl rfl)) (by decide) Message.sign65Fn _
      (Message.signMessage_sat (.inr (.inl rfl))))) (signMessage_reads _ _) (signMessage_wipes _ _)
    (by lit_decide) (by exact ⟨_, msSat_pre288 (.inr (.inl rfl))⟩)

theorem signMessage65V :
    VerifiedScrubbed target Impl.MlDsa.PPC64LE.Fn.signMessage65
      (Proof.MlDsa.Sign.signMessageContractK mlDsa65 (messageZeros mlDsa65) abi (288 + 56)) 32 :=
  framedScrubbedAll (api := Proof.MlDsa.Sign.signMessageApiK Spec.MlDsa.signMessage65Api mlDsa65 (messageZeros mlDsa65))
    { code := Impl.MlDsa.PPC64LE.Fn.wiped .r10 (8 * messageScratchWords mlDsa65) "vg_mldsa65_sign_message_core"
        (Impl.MlDsa.PPC64LE.Message.signMessage (Spec.MlDsa.sign65Api.name ++ "_core")
          Impl.MlDsa.PPC64LE.Sign.sign65 mlDsa65)
      verified := signMessageCore65 }
    96 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (by exact signMessageOutK mlDsa65 _) (by exact sides.2.1.2.2.2.2.2.2.1)
    (hsat := by ppc_frame_sat)

theorem signMessage65_scrubbed :
    VerifiedScrubbed target Impl.MlDsa.PPC64LE.Fn.signMessage65
      (Spec.MlDsa.signMessageContract mlDsa65 abi (288 + 56)) 32 :=
  VerifiedScrubbed.post_mono signMessage65V id fun _ _ _ _ _ _ _ _ _ _ _ h => h.1

theorem signMessage65_public :
    (signMessageScratchOut mlDsa65).Of abi Impl.MlDsa.PPC64LE.Fn.signMessage65
      (Spec.MlDsa.signMessageContract mlDsa65 abi (288 + 56)) :=
  Proof.MlDsa.Sign.signMessage_public signMessage65V.verified

/-- The message signing code with a matrix key, called then wiping `scratch`. -/
theorem preparedSignMessageCore65 :
    Verified target
      (Impl.MlDsa.PPC64LE.Fn.wiped .r10 (8 * matrixMessageScratchWords mlDsa65)
        "vg_mldsa65_sign_message_prepared_matrix_core"
        (Impl.MlDsa.PPC64LE.Message.signMessage (s!"vg_{"mldsa65"}_sign_prepared_matrix" ++ "_core")
          (Impl.MlDsa.PPC64LE.Sign.sign65E .matrix) mlDsa65 .matrix))
      (Proof.MlDsa.Sign.matrixSignMessageContractK mlDsa65 (matrixMessageZeros mlDsa65) abi 288) :=
  wipedV 240 (matrixV (Message.signMessage_verified (.inr (.inl rfl)) (by decide) Message.signPrepared65Fn _
      (Message.matrixSignMessage_sat (.inr (.inl rfl))))) (matrixSignMessage_reads _ _) (matrixSignMessage_wipes _ _)
    (by lit_decide) (by exact ⟨_, pmsSat_pre288 (.inr (.inl rfl))⟩)

theorem preparedSignMessage65V :
    VerifiedScrubbed target Impl.MlDsa.PPC64LE.Fn.preparedSignMessage65
      (Proof.MlDsa.Sign.matrixSignMessageContractK mlDsa65 (matrixMessageZeros mlDsa65) abi (288 + 56)) 32 :=
  framedScrubbedAll (api := Proof.MlDsa.Sign.matrixSignMessageApiK Spec.MlDsa.matrixSignMessage65Api mlDsa65
      (matrixMessageZeros mlDsa65))
    { code := Impl.MlDsa.PPC64LE.Fn.wiped .r10 (8 * matrixMessageScratchWords mlDsa65)
        "vg_mldsa65_sign_message_prepared_matrix_core"
        (Impl.MlDsa.PPC64LE.Message.signMessage (s!"vg_{"mldsa65"}_sign_prepared_matrix" ++ "_core")
          (Impl.MlDsa.PPC64LE.Sign.sign65E .matrix) mlDsa65 .matrix)
      verified := preparedSignMessageCore65 }
    96 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (by exact preparedSignMessageOutK mlDsa65 _) (by exact sides.2.1.2.2.2.2.2.2.2.1)
    (hsat := by exact ⟨_, pmsSat_pre288 (.inr (.inl rfl)) (stack := 288 + 56)⟩)

theorem preparedSignMessage65_scrubbed :
    VerifiedScrubbed target Impl.MlDsa.PPC64LE.Fn.preparedSignMessage65
      (Spec.MlDsa.matrixSignMessageContract mlDsa65 abi (288 + 56)) 32 :=
  VerifiedScrubbed.post_mono preparedSignMessage65V id fun _ _ _ _ _ _ _ _ _ _ _ h => h.1

theorem preparedSignMessage65_public :
    (matrixSignMessageScratchOut mlDsa65).Of abi Impl.MlDsa.PPC64LE.Fn.preparedSignMessage65
      (Spec.MlDsa.matrixSignMessageContract mlDsa65 abi (288 + 56)) :=
  Proof.MlDsa.Sign.matrixSignMessage_public preparedSignMessage65V.verified

theorem signMessageDeterministic65V :
    VerifiedScrubbed target Impl.MlDsa.PPC64LE.Deterministic.signMessage65
      (Proof.MlDsa.Sign.signMessageDetContractK mlDsa65 (messageZeros mlDsa65) (abi.withConsts [zeroRnd])
        (288 + 56)) 32 :=
  framedScrubbedAll (api := Proof.MlDsa.Sign.signMessageDetApiK Spec.MlDsa.signMessageDeterministic65Api mlDsa65
      (messageZeros mlDsa65))
    { code := .seq (.block Impl.MlDsa.PPC64LE.Deterministic.setup)
        (Impl.MlDsa.PPC64LE.Fn.wiped .r10 (8 * messageScratchWords mlDsa65) "vg_mldsa65_sign_message_core"
        (Impl.MlDsa.PPC64LE.Message.signMessage (Spec.MlDsa.sign65Api.name ++ "_core")
          Impl.MlDsa.PPC64LE.Sign.sign65 mlDsa65))
      verified := detVerifiedK signMessageCore65 (detSat (.inr (.inl rfl))) }
    96 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (by exact detSignMessageOutK mlDsa65 _) (by exact detSides.2.2.1)
    (hsat := by ppc_frame_sat)

theorem signMessageDeterministic65_scrubbed :
    VerifiedScrubbed target Impl.MlDsa.PPC64LE.Deterministic.signMessage65
      (Spec.MlDsa.signMessageDeterministicContract mlDsa65 (abi.withConsts [zeroRnd]) (288 + 56)) 32 :=
  VerifiedScrubbed.post_mono signMessageDeterministic65V id fun _ _ _ _ _ _ _ _ _ _ h => h.1

theorem signMessageDeterministic65_public :
    (signMessageDeterministicScratchOut mlDsa65).Of (abi.withConsts [zeroRnd])
      Impl.MlDsa.PPC64LE.Deterministic.signMessage65
      (Spec.MlDsa.signMessageDeterministicContract mlDsa65 (abi.withConsts [zeroRnd]) (288 + 56)) :=
  Proof.MlDsa.Sign.signMessageDet_public signMessageDeterministic65V.verified

theorem preparedSignMessageDeterministic65V :
    VerifiedScrubbed target Impl.MlDsa.PPC64LE.Deterministic.preparedSignMessage65
      (Proof.MlDsa.Sign.matrixSignMessageDetContractK mlDsa65 (matrixMessageZeros mlDsa65)
        (abi.withConsts [zeroRnd]) (288 + 56)) 32 :=
  framedScrubbedAll (api := Proof.MlDsa.Sign.matrixSignMessageDetApiK
      Spec.MlDsa.matrixSignMessageDeterministic65Api mlDsa65 (matrixMessageZeros mlDsa65))
    { code := .seq (.block Impl.MlDsa.PPC64LE.Deterministic.setup)
        (Impl.MlDsa.PPC64LE.Fn.wiped .r10 (8 * matrixMessageScratchWords mlDsa65)
        "vg_mldsa65_sign_message_prepared_matrix_core"
        (Impl.MlDsa.PPC64LE.Message.signMessage (s!"vg_{"mldsa65"}_sign_prepared_matrix" ++ "_core")
          (Impl.MlDsa.PPC64LE.Sign.sign65E .matrix) mlDsa65 .matrix))
      verified := detPreparedVerifiedK preparedSignMessageCore65 (detPreparedSat (.inr (.inl rfl))) }
    96 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (by exact detPreparedSignMessageOutK mlDsa65 _) (by exact detSides.2.2.2.1)
    (hsat := detPreparedSat (.inr (.inl rfl)))

theorem preparedSignMessageDeterministic65_scrubbed :
    VerifiedScrubbed target Impl.MlDsa.PPC64LE.Deterministic.preparedSignMessage65
      (Spec.MlDsa.matrixSignMessageDeterministicContract mlDsa65 (abi.withConsts [zeroRnd]) (288 + 56)) 32 :=
  VerifiedScrubbed.post_mono preparedSignMessageDeterministic65V id fun _ _ _ _ _ _ _ _ _ _ h => h.1

theorem preparedSignMessageDeterministic65_public :
    (matrixSignMessageDeterministicScratchOut mlDsa65).Of (abi.withConsts [zeroRnd])
      Impl.MlDsa.PPC64LE.Deterministic.preparedSignMessage65
      (Spec.MlDsa.matrixSignMessageDeterministicContract mlDsa65 (abi.withConsts [zeroRnd]) (288 + 56)) :=
  Proof.MlDsa.Sign.matrixSignMessageDet_public preparedSignMessageDeterministic65V.verified

theorem sign87V :
    VerifiedScrubbed target Impl.MlDsa.PPC64LE.Fn.sign87
      (Proof.MlDsa.Sign.signContractK mlDsa87 (signZeros mlDsa87) abi (288 + 56)) 32 :=
  framedScrubbedAll (api := Proof.MlDsa.Sign.signApiK Spec.MlDsa.sign87Api mlDsa87 (signZeros mlDsa87))
    { code := Impl.MlDsa.PPC64LE.Fn.wiped .r7 (8 * scratchWords mlDsa87) (Spec.MlDsa.sign87Api.name ++ "_core")
        Impl.MlDsa.PPC64LE.Sign.sign87
      verified := wipedV 240 Proof.MlDsa.PPC64LE.Sign.sign87_verified (sign_reads _ _) (sign_wipes _ _)
        (by lit_decide) (by ppc_frame_sat) }
    96 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (by exact signOutK mlDsa87 _) (by exact sides.2.2.2.2.2.2.1)
    (hsat := by ppc_frame_sat)

theorem sign87_scrubbed :
    VerifiedScrubbed target Impl.MlDsa.PPC64LE.Fn.sign87 (Spec.MlDsa.signContract mlDsa87 abi (288 + 56)) 32 :=
  VerifiedScrubbed.post_mono sign87V id fun _ _ _ _ _ _ _ _ h => h.1

theorem sign87_public :
    (signScratchOut mlDsa87).Of abi Impl.MlDsa.PPC64LE.Fn.sign87 (Spec.MlDsa.signContract mlDsa87 abi (288 + 56)) :=
  Proof.MlDsa.Sign.sign_public sign87V.verified

theorem signPrepared87V :
    VerifiedScrubbed target Impl.MlDsa.PPC64LE.Fn.signPrepared87
      (Proof.MlDsa.Sign.matrixSignContractK mlDsa87 (matrixSignZeros mlDsa87) abi (240 + 56)) 32 :=
  framedScrubbedAll (api := Proof.MlDsa.Sign.matrixSignApiK Spec.MlDsa.matrixSign87Api mlDsa87 (matrixSignZeros mlDsa87))
    { code := Impl.MlDsa.PPC64LE.Fn.wiped .r7 (8 * matrixScratchWords mlDsa87) "vg_mldsa87_sign_prepared_matrix_core"
        (Impl.MlDsa.PPC64LE.Sign.sign87E .matrix)
      verified := wipedV 192 Proof.MlDsa.PPC64LE.Sign.signMatrix87_verified (matrixSign_reads _ _)
        (matrixSign_wipes _ _) (by lit_decide) (Sign.matrix_sat (.inr (.inr rfl))) }
    96 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (by exact preparedSignOutK mlDsa87 _) (by exact sides.2.2.2.2.2.2.2.1)
    (hsat := Sign.matrix_sat (.inr (.inr rfl)))

theorem signPrepared87_scrubbed :
    VerifiedScrubbed target Impl.MlDsa.PPC64LE.Fn.signPrepared87
      (Spec.MlDsa.matrixSignContract mlDsa87 abi (240 + 56)) 32 :=
  VerifiedScrubbed.post_mono signPrepared87V id fun _ _ _ _ _ _ _ _ h => h.1

theorem signPrepared87_public :
    (matrixSignScratchOut mlDsa87).Of abi Impl.MlDsa.PPC64LE.Fn.signPrepared87
      (Spec.MlDsa.matrixSignContract mlDsa87 abi (240 + 56)) :=
  Proof.MlDsa.Sign.matrixSign_public signPrepared87V.verified

/-- The message signing code, called then wiping `scratch`. -/
theorem signMessageCore87 :
    Verified target
      (Impl.MlDsa.PPC64LE.Fn.wiped .r10 (8 * messageScratchWords mlDsa87) "vg_mldsa87_sign_message_core"
        (Impl.MlDsa.PPC64LE.Message.signMessage (Spec.MlDsa.sign87Api.name ++ "_core")
          Impl.MlDsa.PPC64LE.Sign.sign87 mlDsa87))
      (Proof.MlDsa.Sign.signMessageContractK mlDsa87 (messageZeros mlDsa87) abi 288) :=
  wipedV 240 (encodedV (Message.signMessage_verified (.inr (.inr rfl)) (by decide) Message.sign87Fn _
      (Message.signMessage_sat (.inr (.inr rfl))))) (signMessage_reads _ _) (signMessage_wipes _ _)
    (by lit_decide) (by exact ⟨_, msSat_pre288 (.inr (.inr rfl))⟩)

theorem signMessage87V :
    VerifiedScrubbed target Impl.MlDsa.PPC64LE.Fn.signMessage87
      (Proof.MlDsa.Sign.signMessageContractK mlDsa87 (messageZeros mlDsa87) abi (288 + 56)) 32 :=
  framedScrubbedAll (api := Proof.MlDsa.Sign.signMessageApiK Spec.MlDsa.signMessage87Api mlDsa87 (messageZeros mlDsa87))
    { code := Impl.MlDsa.PPC64LE.Fn.wiped .r10 (8 * messageScratchWords mlDsa87) "vg_mldsa87_sign_message_core"
        (Impl.MlDsa.PPC64LE.Message.signMessage (Spec.MlDsa.sign87Api.name ++ "_core")
          Impl.MlDsa.PPC64LE.Sign.sign87 mlDsa87)
      verified := signMessageCore87 }
    96 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (by exact signMessageOutK mlDsa87 _) (by exact sides.2.2.2.2.2.2.2.2.1)
    (hsat := by ppc_frame_sat)

theorem signMessage87_scrubbed :
    VerifiedScrubbed target Impl.MlDsa.PPC64LE.Fn.signMessage87
      (Spec.MlDsa.signMessageContract mlDsa87 abi (288 + 56)) 32 :=
  VerifiedScrubbed.post_mono signMessage87V id fun _ _ _ _ _ _ _ _ _ _ _ h => h.1

theorem signMessage87_public :
    (signMessageScratchOut mlDsa87).Of abi Impl.MlDsa.PPC64LE.Fn.signMessage87
      (Spec.MlDsa.signMessageContract mlDsa87 abi (288 + 56)) :=
  Proof.MlDsa.Sign.signMessage_public signMessage87V.verified

/-- The message signing code with a matrix key, called then wiping `scratch`. -/
theorem preparedSignMessageCore87 :
    Verified target
      (Impl.MlDsa.PPC64LE.Fn.wiped .r10 (8 * matrixMessageScratchWords mlDsa87)
        "vg_mldsa87_sign_message_prepared_matrix_core"
        (Impl.MlDsa.PPC64LE.Message.signMessage (s!"vg_{"mldsa87"}_sign_prepared_matrix" ++ "_core")
          (Impl.MlDsa.PPC64LE.Sign.sign87E .matrix) mlDsa87 .matrix))
      (Proof.MlDsa.Sign.matrixSignMessageContractK mlDsa87 (matrixMessageZeros mlDsa87) abi 288) :=
  wipedV 240 (matrixV (Message.signMessage_verified (.inr (.inr rfl)) (by decide) Message.signPrepared87Fn _
      (Message.matrixSignMessage_sat (.inr (.inr rfl))))) (matrixSignMessage_reads _ _) (matrixSignMessage_wipes _ _)
    (by lit_decide) (by exact ⟨_, pmsSat_pre288 (.inr (.inr rfl))⟩)

theorem preparedSignMessage87V :
    VerifiedScrubbed target Impl.MlDsa.PPC64LE.Fn.preparedSignMessage87
      (Proof.MlDsa.Sign.matrixSignMessageContractK mlDsa87 (matrixMessageZeros mlDsa87) abi (288 + 56)) 32 :=
  framedScrubbedAll (api := Proof.MlDsa.Sign.matrixSignMessageApiK Spec.MlDsa.matrixSignMessage87Api mlDsa87
      (matrixMessageZeros mlDsa87))
    { code := Impl.MlDsa.PPC64LE.Fn.wiped .r10 (8 * matrixMessageScratchWords mlDsa87)
        "vg_mldsa87_sign_message_prepared_matrix_core"
        (Impl.MlDsa.PPC64LE.Message.signMessage (s!"vg_{"mldsa87"}_sign_prepared_matrix" ++ "_core")
          (Impl.MlDsa.PPC64LE.Sign.sign87E .matrix) mlDsa87 .matrix)
      verified := preparedSignMessageCore87 }
    96 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (by exact preparedSignMessageOutK mlDsa87 _) (by exact sides.2.2.2.2.2.2.2.2.2.1)
    (hsat := by exact ⟨_, pmsSat_pre288 (.inr (.inr rfl)) (stack := 288 + 56)⟩)

theorem preparedSignMessage87_scrubbed :
    VerifiedScrubbed target Impl.MlDsa.PPC64LE.Fn.preparedSignMessage87
      (Spec.MlDsa.matrixSignMessageContract mlDsa87 abi (288 + 56)) 32 :=
  VerifiedScrubbed.post_mono preparedSignMessage87V id fun _ _ _ _ _ _ _ _ _ _ _ h => h.1

theorem preparedSignMessage87_public :
    (matrixSignMessageScratchOut mlDsa87).Of abi Impl.MlDsa.PPC64LE.Fn.preparedSignMessage87
      (Spec.MlDsa.matrixSignMessageContract mlDsa87 abi (288 + 56)) :=
  Proof.MlDsa.Sign.matrixSignMessage_public preparedSignMessage87V.verified

theorem signMessageDeterministic87V :
    VerifiedScrubbed target Impl.MlDsa.PPC64LE.Deterministic.signMessage87
      (Proof.MlDsa.Sign.signMessageDetContractK mlDsa87 (messageZeros mlDsa87) (abi.withConsts [zeroRnd])
        (288 + 56)) 32 :=
  framedScrubbedAll (api := Proof.MlDsa.Sign.signMessageDetApiK Spec.MlDsa.signMessageDeterministic87Api mlDsa87
      (messageZeros mlDsa87))
    { code := .seq (.block Impl.MlDsa.PPC64LE.Deterministic.setup)
        (Impl.MlDsa.PPC64LE.Fn.wiped .r10 (8 * messageScratchWords mlDsa87) "vg_mldsa87_sign_message_core"
        (Impl.MlDsa.PPC64LE.Message.signMessage (Spec.MlDsa.sign87Api.name ++ "_core")
          Impl.MlDsa.PPC64LE.Sign.sign87 mlDsa87))
      verified := detVerifiedK signMessageCore87 (detSat (.inr (.inr rfl))) }
    96 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (by exact detSignMessageOutK mlDsa87 _) (by exact detSides.2.2.2.2.1)
    (hsat := by ppc_frame_sat)

theorem signMessageDeterministic87_scrubbed :
    VerifiedScrubbed target Impl.MlDsa.PPC64LE.Deterministic.signMessage87
      (Spec.MlDsa.signMessageDeterministicContract mlDsa87 (abi.withConsts [zeroRnd]) (288 + 56)) 32 :=
  VerifiedScrubbed.post_mono signMessageDeterministic87V id fun _ _ _ _ _ _ _ _ _ _ h => h.1

theorem signMessageDeterministic87_public :
    (signMessageDeterministicScratchOut mlDsa87).Of (abi.withConsts [zeroRnd])
      Impl.MlDsa.PPC64LE.Deterministic.signMessage87
      (Spec.MlDsa.signMessageDeterministicContract mlDsa87 (abi.withConsts [zeroRnd]) (288 + 56)) :=
  Proof.MlDsa.Sign.signMessageDet_public signMessageDeterministic87V.verified

theorem preparedSignMessageDeterministic87V :
    VerifiedScrubbed target Impl.MlDsa.PPC64LE.Deterministic.preparedSignMessage87
      (Proof.MlDsa.Sign.matrixSignMessageDetContractK mlDsa87 (matrixMessageZeros mlDsa87)
        (abi.withConsts [zeroRnd]) (288 + 56)) 32 :=
  framedScrubbedAll (api := Proof.MlDsa.Sign.matrixSignMessageDetApiK
      Spec.MlDsa.matrixSignMessageDeterministic87Api mlDsa87 (matrixMessageZeros mlDsa87))
    { code := .seq (.block Impl.MlDsa.PPC64LE.Deterministic.setup)
        (Impl.MlDsa.PPC64LE.Fn.wiped .r10 (8 * matrixMessageScratchWords mlDsa87)
        "vg_mldsa87_sign_message_prepared_matrix_core"
        (Impl.MlDsa.PPC64LE.Message.signMessage (s!"vg_{"mldsa87"}_sign_prepared_matrix" ++ "_core")
          (Impl.MlDsa.PPC64LE.Sign.sign87E .matrix) mlDsa87 .matrix))
      verified := detPreparedVerifiedK preparedSignMessageCore87 (detPreparedSat (.inr (.inr rfl))) }
    96 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
       .v17, .v18, .v19], [.vs0, .vs1, .vs2, .vs3, .vs4, .vs5, .vs6, .vs7, .vs8, .vs9, .vs10, .vs11, .vs12]⟩
    (by exact detPreparedSignMessageOutK mlDsa87 _) (by exact detSides.2.2.2.2.2)
    (hsat := detPreparedSat (.inr (.inr rfl)))

theorem preparedSignMessageDeterministic87_scrubbed :
    VerifiedScrubbed target Impl.MlDsa.PPC64LE.Deterministic.preparedSignMessage87
      (Spec.MlDsa.matrixSignMessageDeterministicContract mlDsa87 (abi.withConsts [zeroRnd]) (288 + 56)) 32 :=
  VerifiedScrubbed.post_mono preparedSignMessageDeterministic87V id fun _ _ _ _ _ _ _ _ _ _ h => h.1

theorem preparedSignMessageDeterministic87_public :
    (matrixSignMessageDeterministicScratchOut mlDsa87).Of (abi.withConsts [zeroRnd])
      Impl.MlDsa.PPC64LE.Deterministic.preparedSignMessage87
      (Spec.MlDsa.matrixSignMessageDeterministicContract mlDsa87 (abi.withConsts [zeroRnd]) (288 + 56)) :=
  Proof.MlDsa.Sign.matrixSignMessageDet_public preparedSignMessageDeterministic87V.verified

end VG.Proof.MlDsa.PPC64LE.Scrub
