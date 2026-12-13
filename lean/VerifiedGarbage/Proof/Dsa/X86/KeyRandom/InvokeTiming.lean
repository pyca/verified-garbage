module

public import VerifiedGarbage.Proof.Dsa.Contract
public import VerifiedGarbage.Proof.Dsa.X86.KeyRandom.CTDefs
public import VerifiedGarbage.Proof.Dsa.X86.KeyRandom.Call
public import VerifiedGarbage.Proof.Dsa.X86.KeyRandom.CheckCall
public import VerifiedGarbage.Proof.Dsa.X86.KeyRandom.Context
public import VerifiedGarbage.Proof.Dsa.X86.KeyRandom.Result
import Batteries.Logic
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Mont.X86.Instr


/-! # Both calls read the original packed domain -/

@[expose] public section
namespace VG.Proof.Dsa.X86.KeyRandom
open VG VG.X86 VG.Proof.Mont VG.Proof.Mont.X86 VG.Impl.Dsa.X86.KeyRandom

theorem callKey {s₀ t : State} (A : KeyABI s₀) (h : Ready s₀ t) :
    Spec.Rsa.bytesAt t.mem (argumentPointer s₀ 3) (X86.arg s₀ 4).toNat = (rInput s₀).key := by
  refine rBytes_frame h.frame (fun r hr => ?_) (Nat.le_of_lt (Nat.lt_of_lt_of_le (BitVec.isLt _) (by decide)))
  simp only [rWrites, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact A.stackKeyWide.symm
  · exact A.outKey.symm
  · exact A.keyScratch
  · exact A.usedKey.symm

theorem checkResult_eq {s₀ t : State} (A : KeyABI s₀) (h : Ready s₀ t) :
    CheckCall.callResult s₀ t = checked s₀ := by
  unfold CheckCall.callResult
  rw [callKey A h]
  rfl

theorem callResult_eq {s₀ t : State} (A : KeyABI s₀) (h : Ready s₀ t) {k : Nat}
    (hn : Spec.Rsa.bytesAt t.mem (off (rBase s₀) oNonce) (rQBytes s₀).length =
      Spec.Dsa.encodeBE (rQBytes s₀).length k) :
    callResult s₀ t = Spec.Dsa.deriveKeyBytes (rInput s₀).pLen (rInput s₀).qLen (rInput s₀).key
      (Spec.Dsa.encodeBE (rInput s₀).qLen k) := by
  have hqn := rQBytes_length A
  have hnon : Spec.Rsa.bytesAt t.mem (off (rLow s₀) 112) (X86.arg s₀ 6).toNat =
      Spec.Dsa.encodeBE (rInput s₀).qLen k := by
    rw [show off (rLow s₀) 112 = off (rBase s₀) oNonce from (rBase_off s₀ oNonce).symm, ← hqn, hn, hqn]; rfl
  unfold callResult
  rw [callKey A h, hnon]; rfl

end VG.Proof.Dsa.X86.KeyRandom

end

/-! Internal derivation may use a retained invariant established by domain checking.
The sampler's proof consumes the concrete invocation's correctness proof directly. -/

@[expose] public section
namespace VG.Proof.Dsa.X86.KeyRandom
open VG VG.X86 VG.Proof.Mont

/-- Scratch invariants survive writes to the sampler's 120-byte stack frame. -/
def StableScratch (I : State → Mem → Prop) : Prop :=
  ∀ {s₀ : State} {m m' : Mem} {rs : List (Nat × Nat)},
    Outs (rBase s₀) rs m m' → (∀ r∈rs, r.1+r.2≤120) → I s₀ m → I s₀ m'

structure DeriveInvoke (I : State → Mem → Prop) where
  code : Prog isa
  correct : ∀ {s₀ t : State}, KeyABI s₀ → Ready s₀ t → CallSlots s₀ t →
    checked s₀=true → I s₀ t.mem → WP isa code t fun u =>
      Ready s₀ u ∧ Frame (callWrites s₀) t.mem u.mem ∧
      (∀ r∈calleeSaved, u.gpr r=t.gpr r) ∧
      u.gpr .eax=BitVec.ofNat 32 (Spec.Dsa.signStatus (callResult s₀ t)) ∧
      Spec.Rsa.bytesAt u.mem (argumentPointer s₀ 0) (arg s₀ 1).toNat=
        (callResult s₀ t).getD (List.replicate (arg s₀ 1).toNat 0)

end VG.Proof.Dsa.X86.KeyRandom

end

/-! Domain checking establishes the scratch invariant consumed after sampling. -/

@[expose] public section
namespace VG.Proof.Dsa.X86.KeyRandom
open VG VG.X86

structure CheckInvoke (I : State → Mem → Prop) where
  code : Prog isa
  correct : ∀ {s₀ t : State}, KeyABI s₀ → Ready s₀ t → CheckCall.CallSlots s₀ t →
    WP isa code t fun u => Ready s₀ u ∧ Frame (CheckCall.callWrites s₀) t.mem u.mem ∧
      (∀ r∈calleeSaved, u.gpr r=t.gpr r) ∧
      u.gpr .eax=(if CheckCall.callResult s₀ t then 1 else 0) ∧
      (CheckCall.callResult s₀ t=true → I s₀ u.mem)

end VG.Proof.Dsa.X86.KeyRandom

end

/-! ### `Dsa.X86.KeyRandom.CallCT`, which only this module used -/

section

/-!
# The callee's call leaks only what its contract allows (x86)

Two runs call `vg_dsa_derive_key` with the same public arguments, public domain
bytes and derivation status (`call_pub`), which its contract's constant time
covers (`call_ct`).
-/

@[expose] public section

namespace VG.Proof.Dsa.X86.KeyRandom
open VG VG.X86 VG.X86.Wp VG.Proof.Mont VG.Proof.Mont.X86 VG.Impl.Mont.X86
open VG.Impl.Dsa.X86 VG.Impl.Dsa.X86.KeyRandom

/-- The public domain bytes of the entry. -/
abbrev keyLeak (s₀ : State) : List Nat :=
  (rInput s₀).key.map (·.toNat)

end VG.Proof.Dsa.X86.KeyRandom

end

end

/-! Relational timing for an internal derivation under its retained invariant. -/

-- Formerly `VerifiedGarbage/Proof/Dsa/X86/KeyRandom/CheckCallCT.lean`, which only this module imported.
section

/-! # Domain-checking calls share their public parameters and arguments -/

@[expose] public section

namespace VG.Proof.Dsa.X86.KeyRandom.CheckCall
open VG VG.X86 VG.X86.Wp VG.Proof.Mont VG.Proof.Mont.X86 VG.Impl.Mont.X86
open VG.Impl.Dsa.X86 VG.Impl.Dsa.X86.KeyRandom

/-- The public domain bytes of the entry. -/
abbrev keyLeak (s₀ : State) : List Nat :=
  (rInput s₀).key.map (·.toNat)

/-- Two runs about to call the callee alike. -/
def CallRel (t₁ t₂ : State) : Prop :=
  ∃ s₁ s₂, KeyABI s₁ ∧ KeyABI s₂ ∧ pubOf s₁ = pubOf s₂ ∧ keyLeak s₁ = keyLeak s₂ ∧
    Ready s₁ t₁ ∧ Ready s₂ t₂ ∧ CallSlots s₁ t₁ ∧ CallSlots s₂ t₂

end VG.Proof.Dsa.X86.KeyRandom.CheckCall
end

end

@[expose] public section
namespace VG.Proof.Dsa.X86.KeyRandom
open VG VG.X86 VG.X86.Wp VG.Proof.Mont.X86

def InvokeRel (I : State → Mem → Prop) (t₁ t₂ : State) : Prop :=
  ∃ s₁ s₂, KeyABI s₁ ∧ KeyABI s₂ ∧ pubOf s₁=pubOf s₂ ∧ keyLeak s₁=keyLeak s₂ ∧
    Ready s₁ t₁ ∧ Ready s₂ t₂ ∧ CallSlots s₁ t₁ ∧ CallSlots s₂ t₂ ∧
    Spec.Dsa.signStatus (callResult s₁ t₁)=Spec.Dsa.signStatus (callResult s₂ t₂) ∧
    checked s₁=true ∧ checked s₂=true ∧ I s₁ t₁.mem ∧ I s₂ t₂.mem

def DeriveInvokeCT {I : State → Mem → Prop} (F : DeriveInvoke I) : Prop :=
  RelCT isa (InvokeRel I) F.code (fun _ _ => True)

def CheckInvokeCT {I : State → Mem → Prop} (F : CheckInvoke I) : Prop :=
  RelCT isa CheckCall.CallRel F.code (fun _ _ => True)

theorem compare_mem (v : BitVec 32) (s : State) :
    WP isa (.block [.alu .cmp .eax (.imm v)]) s fun t => t.mem=s.mem :=
  wp_cmpS rfl fun _ F _ => WP.block_nil F.mem

end VG.Proof.Dsa.X86.KeyRandom
