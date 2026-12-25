module
public import VerifiedGarbage.Proof.MlDsa.X86_64.Message.Hash
public import VerifiedGarbage.Proof.MlDsa.X86_64.Message.SignCall
public import VerifiedGarbage.TCB.Registration

import VerifiedGarbage.Proof.MlDsa.X86_64.Message.SignCT
import VerifiedGarbage.Proof.MlDsa.X86_64.Message.SignCorrect
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Sig
import VerifiedGarbage.Proof.Framework.X86_64.SlotCalls
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Sha3.X86_64.Round
import VerifiedGarbage.Proof.Framework.X86_64.ScrubFns

/-!
# ML-DSA on x86-64, `sign_message`: verified

Untrusted: everything here is checked by Lean. `signMessage S n c p`, for
any verified sponge functions `S` (`SpOk`) and any signing function on `μ` `c` that `sign_message` can call (`SignFn`), is
verified against `signMessageContract p X86_64.abi 272`.
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86_64.Message

open VG VG.X86_64 VG.Impl.MlDsa.X86_64.Message
open VG.Proof.MlDsa.Message
open VG.Spec.MlDsa
open VG.Impl.MlDsa (KeyForm)
open VG.Spec.Sha3 (bytesAt)

/-- A state satisfying the precondition. -/
def signSat (p : Params) : State where
  gpr r := match r with
    | .rdi => 0x1000 | .rsi => 0x3000 | .rcx => 0x3100 | .r9 => 0x3200 | .rsp => 0x80000
    | _ => 0
  cf := none
  zf := none
  sf := none
  of := none
  mem a := if a = 0x80009 then 0x40 else if a = 0x80012 then 0x01 else 0
  rd := [⟨0x1000, p.skLen⟩, ⟨0x3000, 0⟩, ⟨0x3100, 0⟩, ⟨0x3200, 32⟩, ⟨0x80008, 16⟩]
  wr := [⟨0x4000, p.sigLen⟩, ⟨0x10000, mScrLen p⟩]

theorem signMessage_sat {p : Params} (hp : p ∈ params) : ∃ s, (signMessageContract p X86_64.abi 272).pre s := by
  simp only [params, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · sig_implies_sat [signMessageContract, signMessageSig, X86_64.abi, X86_64.argRegs, List.range,
      List.range.loop] [signSat, stackArg, stackArgAddr, Mem.readW, Mem.read] using signSat mlDsa44
  · sig_implies_sat [signMessageContract, signMessageSig, X86_64.abi, X86_64.argRegs, List.range,
      List.range.loop] [signSat, stackArg, stackArgAddr, Mem.readW, Mem.read] using signSat mlDsa65
  · sig_implies_sat [signMessageContract, signMessageSig, X86_64.abi, X86_64.argRegs, List.range,
      List.range.loop] [signSat, stackArg, stackArgAddr, Mem.readW, Mem.read] using signSat mlDsa87

/-- The memory of `signSat` is zero from `0x100000` on. -/
theorem signSat_high (p : Params) {a : Addr} {len : Nat} (ha : 0x100000 ≤ a.toNat) (hl : a.toNat + len ≤ 2 ^ 64) :
    bytesAt (signSat p).mem a len = bytesAt (fun _ => 0) a len := by
  apply Proof.MlKem.bytesAt_congr
  intro i hi
  have he : (a + BitVec.ofNat 64 i).toNat = a.toNat + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [hl, hi] : i < 2 ^ 64)]
    exact Nat.mod_eq_of_lt (by omega_using [hl, hi])
  have hn : ∀ b : Addr, b.toNat < 0x100000 → a + BitVec.ofNat 64 i ≠ b := fun b hb e => by
    rw [e] at he; omega_using [he, hb, ha]
  simp only [signSat, hn 0x80009 (by decide), hn 0x80012 (by decide), ite_false]

/-- A state satisfying the precondition for a matrix key, at `0x100000`, which has the flag 0. -/
def matrixSignMessageSat (p : Params) : State :=
  { signSat p with
    gpr := fun r => match r with
      | .rdi => 0x100000 | .rsi => 0x3000 | .rcx => 0x3100 | .r9 => 0x3200 | .rsp => 0x80000
      | _ => 0
    rd := [⟨0x100000, matrixSecretKeyBytes p⟩, ⟨0x3000, 0⟩, ⟨0x3100, 0⟩, ⟨0x3200, 32⟩, ⟨0x80008, 16⟩] }

/-- With 304 bytes of stack, for `sign_message` and the calls of it. -/
theorem signMessageMatrix_sat {p : Params} (hp : p ∈ params) :
    ∃ s, (matrixSignMessageContract p X86_64.abi 304).pre s := by
  refine ⟨matrixSignMessageSat p, ?_⟩
  have hsz : matrixSecretKeyBytes p < 0x100000 := by
    simp only [params, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> decide
  have hk : MatrixSecretKey p (signSat p).mem 0x100000 := .inl <| by
    have h := keyFlag_congr (p := p) (len := p.skLen) (k := .matrix)
      (signSat_high p (a := 0x100000) (len := matrixSecretKeyBytes p) (by decide)
        (by simp only [BitVec.reduceToNat]; omega_using [hsz]))
    exact h.trans (keyFlag_zero _ _)
  simp only [params, List.mem_cons, List.not_mem_nil, or_false] at hp
  have a0 : stackArg (matrixSignMessageSat p) 0 = 0x4000 := by
    simp only [stackArg, stackArgAddr, matrixSignMessageSat, signSat, Mem.readW, Mem.read]; decide
  have a1 : stackArg (matrixSignMessageSat p) 1 = 0x10000 := by
    simp only [stackArg, stackArgAddr, matrixSignMessageSat, signSat, Mem.readW, Mem.read]; decide
  have b0 : stackArgAddr (matrixSignMessageSat p) 0 = 0x80008 := rfl
  rcases hp with rfl | rfl | rfl <;>
    sig_pre [matrixSignMessageContract, matrixSignMessageSig, X86_64.abi, X86_64.argRegs,
      List.range, List.range.loop] <;> sig_and_intros <;> (try simp only [a0, a1, b0])
  all_goals first
    | with_reducible exact hk
    | with_reducible rfl
    | decide
    | exact Region.disjoint_of_sep (by decide)
    | rfl
    | exact hk

/-- A state satisfying the precondition for a matrix key, with 320 bytes of stack. -/
theorem signMessageMatrix_sat320 {p : Params} (hp : p ∈ params) :
    ∃ s, (matrixSignMessageContract p X86_64.abi 320).pre s := by
  refine ⟨matrixSignMessageSat p, ?_⟩
  have hsz : matrixSecretKeyBytes p < 0x100000 := by
    simp only [params, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> decide
  have hk : MatrixSecretKey p (signSat p).mem 0x100000 := .inl <| by
    have h := keyFlag_congr (p := p) (len := p.skLen) (k := .matrix)
      (signSat_high p (a := 0x100000) (len := matrixSecretKeyBytes p) (by decide)
        (by simp only [BitVec.reduceToNat]; omega_using [hsz]))
    exact h.trans (keyFlag_zero _ _)
  simp only [params, List.mem_cons, List.not_mem_nil, or_false] at hp
  have a0 : stackArg (matrixSignMessageSat p) 0 = 0x4000 := by
    simp only [stackArg, stackArgAddr, matrixSignMessageSat, signSat, Mem.readW, Mem.read]; decide
  have a1 : stackArg (matrixSignMessageSat p) 1 = 0x10000 := by
    simp only [stackArg, stackArgAddr, matrixSignMessageSat, signSat, Mem.readW, Mem.read]; decide
  have b0 : stackArgAddr (matrixSignMessageSat p) 0 = 0x80008 := rfl
  rcases hp with rfl | rfl | rfl <;>
    sig_pre [matrixSignMessageContract, matrixSignMessageSig, X86_64.abi, X86_64.argRegs,
      List.range, List.range.loop] <;> sig_and_intros <;> (try simp only [a0, a1, b0])
  all_goals first
    | with_reducible exact hk
    | with_reducible rfl
    | decide
    | exact Region.disjoint_of_sep (by decide)
    | rfl
    | exact hk

/-- `sign_message`, calling a signing function on `μ` that calls the functions
`x :: xs` by their addresses. -/
theorem signMessage_verifiedF {S : Sponge} (hK : SpOk S) {p : Params} {n x : String} {xs : List String} {c : Prog isa}
    (hS : SignFn p (x :: xs) c) (hp : p ∈ params) :
    Verified X86_64.target (signMessage S n c p .encoded) (signMessageContract p (X86_64.abi.withFns (x :: xs)) 272) :=
  VG.X86_64.Scrub.verified_withFns (fun _ h => let ⟨t, s', he, ha, hq⟩ := signMessage_wp hK (key := .encoded) hS hp (sPre_of h)
      ⟨t, s', he, ha, sPost_of hq⟩)
    (fun s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hpub e₁ e₂ => signMessage_ct hK (key := .encoded) hS hp s₁ s₂ t₁ t₂ s₁' s₂'
      (sPre_of h₁) (sPre_of h₂) ⟨sPub_of hpub.1, hpub.2⟩ e₁ e₂)
    (signMessage_sat hp)

/-- `sign_message_prepared_matrix`, calling a signing function on `μ` that calls the
functions `x :: xs` by their addresses. -/
theorem signMessageMatrix_verifiedF {S : Sponge} (hK : SpOk S) {p : Params} {n x : String} {xs : List String} {c : Prog isa}
    (hS : SignFn p (x :: xs) c) (hp : p ∈ params) :
    Verified X86_64.target (signMessage S n c p .matrix)
      (matrixSignMessageContract p (X86_64.abi.withFns (x :: xs)) 272) :=
  VG.X86_64.Scrub.verified_withFns (fun _ h => let ⟨t, s', he, ha, hq⟩ := signMessage_wp hK (key := .matrix) hS hp (sPreM_of h)
      ⟨t, s', he, ha, sPostM_of hq⟩)
    (fun s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hpub e₁ e₂ => signMessage_ct hK (key := .matrix) hS hp s₁ s₂ t₁ t₂ s₁' s₂'
      (sPreM_of h₁) (sPreM_of h₂) ⟨sPubM_of hpub.1, hpub.2⟩ e₁ e₂)
    ((signMessageMatrix_sat hp).imp fun _ =>
      Sig.contract_pre_stack (sig := matrixSignMessageSig p) (by show 6 ≤ 8; decide) (by decide))

end VG.Proof.MlDsa.X86_64.Message
