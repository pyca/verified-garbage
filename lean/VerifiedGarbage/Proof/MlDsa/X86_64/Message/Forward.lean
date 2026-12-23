module

-- separate module: the call of the shared message signing by the hedged functions, which both `SignScrub` and `DetScrub` build on

public import VerifiedGarbage.Proof.MlDsa.X86_64.Message.Hash
public import VerifiedGarbage.Proof.MlDsa.X86_64.Message.SignVerified
public import VerifiedGarbage.Proof.Framework.X86_64.ForwardCall
public import VerifiedGarbage.Spec.MlDsa.MatrixKey
import VerifiedGarbage.Proof.MlDsa.X86_64.Scrub
public import VerifiedGarbage.Proof.MlDsa.MessageLocal
import VerifiedGarbage.Proof.MlDsa.X86_64.Message.SignCall

/-!
# ML-DSA on x86-64: the hedged message signing as a call of the shared code

`vg_mldsa*_sign_message` and `vg_mldsa*_sign_message_prepared_matrix`
(`Impl.MlDsa.X86_64.Fn.signMessage`) call the message signing
(`Message.signMessage`), as an internal function that the deterministic
functions call too, by `ForwardCall.X86_64.forward 24 2`, which copies their
two stack arguments: so they meet their contracts with `272 + 24 + 8 = 304`
bytes of stack (`signMessageFwd_verifiedF`, `signMessageMatrixFwd_verifiedF`,
from `Verified.forwardFns`). The contracts read the memory on entry only
within the buffers (`MessageLocal`), as `forward` requires, since the copies
and the return address are memory the callee's contract reads.
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86_64.Message

open VG VG.X86_64 VG.Spec.MlDsa VG.Impl.MlDsa.X86_64.Message
open VG.Proof.MlDsa.X86_64.Scrub (bytesAt_of)
open VG.Proof.MlDsa.MessageLocal (post_entry post_out len_le leak_local)

/-- A state satisfying the precondition, with 304 bytes of stack. -/
theorem signMessage_sat304 {p : Params} (hp : p ∈ params) :
    ∃ s, (signMessageContract p X86_64.abi 304).pre s := by
  simp only [params, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · sig_implies_sat [signMessageContract, signMessageSig, X86_64.abi, X86_64.argRegs, List.range,
      List.range.loop] [signSat, stackArg, stackArgAddr, Mem.readW, Mem.read] using signSat mlDsa44
  · sig_implies_sat [signMessageContract, signMessageSig, X86_64.abi, X86_64.argRegs, List.range,
      List.range.loop] [signSat, stackArg, stackArgAddr, Mem.readW, Mem.read] using signSat mlDsa65
  · sig_implies_sat [signMessageContract, signMessageSig, X86_64.abi, X86_64.argRegs, List.range,
      List.range.loop] [signSat, stackArg, stackArgAddr, Mem.readW, Mem.read] using signSat mlDsa87

/-- `sign_message` as a call of the shared code `signMessage S n c p .encoded`, named `d`. -/
theorem signMessageFwd_verifiedF {S : Sponge} (hK : SpOk S) {p : Params} {d n x : String} {xs : List String} {c : Prog isa}
    (hS : SignFn p (x :: xs) c) (hp : p ∈ params)
    (hsp : (signMessage S n c p .encoded).all (fun i => !isa.writesSp i) = true)
    (hd : (signMessage S n c p .encoded).x86_64Depth ≤ 272) :
    Verified X86_64.target (Impl.ForwardCall.X86_64.forward 24 2 d (signMessage S n c p .encoded))
      (signMessageContract p (X86_64.abi.withFns (x :: xs)) 304) := by
  refine Verified.forwardFns (stack := 272) (bytes := 24) (signMessage_verifiedF hK hS hp)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) ⟨Nat.le_of_ble_eq_true rfl, by decide, by decide⟩
    (by decide) hsp hd ?_ ?_ ?_ (signMessage_sat304 hp) ?_
  · intro vs m₁ m₂ hl _ _ _
    match vs, hl with
    | [_, _, _, _, _, _, _, _], _ => trivial
  · intro vs m₁ m₂ m' r hl hb _ h
    match vs, hl with
    | [sk, msg, ml, ctx, cl, rnd, sig, sc], _ =>
      simp only [signMessageSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      exact post_entry p (bytesAt_of (Nat.le_refl _) hb.1) (bytesAt_of (len_le ml) hb.2.1)
        (bytesAt_of (len_le cl) hb.2.2.1) (bytesAt_of (Nat.le_refl _) hb.2.2.2.1)
        (bytesAt_of (Nat.le_refl _) hb.2.2.2.2.1) h
  · intro vs m m₁ m₂ r hl _ hb _ h
    match vs, hl with
    | [sk, msg, ml, ctx, cl, rnd, sig, sc], _ =>
      simp only [signMessageSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      exact post_out p (bytesAt_of (Nat.le_refl _) hb.2.2.2.2.1) h
  · intro vs m₁ m₂ hl hb _
    match vs, hl with
    | [sk, msg, ml, ctx, cl, rnd, sig, sc], _ =>
      simp only [signMessageSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      exact leak_local p (bytesAt_of (Nat.le_refl _) hb.1) (bytesAt_of (len_le ml) hb.2.1)
        (bytesAt_of (len_le cl) hb.2.2.1) (bytesAt_of (Nat.le_refl _) hb.2.2.2.1)

/-- `sign_message_prepared_matrix` as a call of the shared code `signMessage S n c p .matrix`,
named `d`. -/
theorem signMessageMatrixFwd_verifiedF {S : Sponge} (hK : SpOk S) {p : Params} {d n x : String} {xs : List String} {c : Prog isa}
    (hS : SignFn p (x :: xs) c) (hp : p ∈ params)
    (hsp : (signMessage S n c p .matrix).all (fun i => !isa.writesSp i) = true)
    (hd : (signMessage S n c p .matrix).x86_64Depth ≤ 272) :
    Verified X86_64.target (Impl.ForwardCall.X86_64.forward 24 2 d (signMessage S n c p .matrix))
      (matrixSignMessageContract p (X86_64.abi.withFns (x :: xs)) 304) := by
  have hl : p.skLen ≤ matrixSecretKeyBytes p := len_le_size p p.skLen .matrix
  refine Verified.forwardFns (stack := 272) (bytes := 24) (signMessageMatrix_verifiedF hK hS hp)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) ⟨Nat.le_of_ble_eq_true rfl, by decide, by decide⟩
    (by decide) hsp hd ?_ ?_ ?_ (signMessageMatrix_sat hp) ?_
  · intro vs m₁ m₂ hl' hb _ h
    match vs, hl' with
    | [sk, msg, ml, ctx, cl, rnd, sig, sc], _ =>
      simp only [matrixSignMessageSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      exact SecretHolds.congr (k := .matrix) (bytesAt_of (Nat.le_refl _) hb.1) h
  · intro vs m₁ m₂ m' r hl' hb _ h
    match vs, hl' with
    | [sk, msg, ml, ctx, cl, rnd, sig, sc], _ =>
      simp only [matrixSignMessageSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      exact post_entry p (bytesAt_of hl hb.1) (bytesAt_of (len_le ml) hb.2.1)
        (bytesAt_of (len_le cl) hb.2.2.1) (bytesAt_of (Nat.le_refl _) hb.2.2.2.1)
        (bytesAt_of (Nat.le_refl _) hb.2.2.2.2.1) h
  · intro vs m m₁ m₂ r hl' _ hb _ h
    match vs, hl' with
    | [sk, msg, ml, ctx, cl, rnd, sig, sc], _ =>
      simp only [matrixSignMessageSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      exact post_out p (bytesAt_of (Nat.le_refl _) hb.2.2.2.2.1) h
  · intro vs m₁ m₂ hl' hb _
    match vs, hl' with
    | [sk, msg, ml, ctx, cl, rnd, sig, sc], _ =>
      simp only [matrixSignMessageSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      refine matrixLeak_congr (bytesAt_of (Nat.le_refl _) hb.1) ?_
      exact leak_local p (bytesAt_of hl hb.1) (bytesAt_of (len_le ml) hb.2.1)
        (bytesAt_of (len_le cl) hb.2.2.1) (bytesAt_of (Nat.le_refl _) hb.2.2.2.1)

end VG.Proof.MlDsa.X86_64.Message
