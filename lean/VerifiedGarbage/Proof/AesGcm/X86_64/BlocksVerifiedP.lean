module

public import VerifiedGarbage.Proof.AesGcm.X86_64.BlocksVerified
public import VerifiedGarbage.Spec.Gcm.Precomputed
public import VerifiedGarbage.Proof.Gcm.Contract
public import VerifiedGarbage.Proof.Gcm.OutOfPlaceContract

/-!
# AES-GCM on whole blocks, x86-64: the powers of a zero hash subkey

Untrusted: everything here is checked by Lean. A product by zero is zero
(`mul_zero_right`), and so are the powers of a zero hash subkey from the
first on (`hpow_zero_succ`).
-/

@[expose] public section

namespace VG.Proof.AesGcm.X86_64

open VG VG.X86_64
open VG.Spec.Gcm (Block blockAt hpow mul)

theorem foldl_fix {α β : Type} (f : α → β → α) (a : α) (h : ∀ b, f a b = a) : ∀ l : List β, l.foldl f a = a
  | [] => rfl
  | b :: l => by rw [List.foldl_cons, h b]; exact foldl_fix f a h l

theorem mul_zero_right (x : Block) : mul x 0 = 0 := by
  unfold mul
  rw [foldl_fix _ _ fun i => ?_]
  have e : (0 : Block).getLsbD 0 = false := by decide
  simp only [BitVec.xor_self, e, Bool.false_eq_true, ↓reduceIte]
  split <;> decide

theorem hpow_zero_succ (k : Nat) : hpow 0 (k + 1) = 0 := mul_zero_right _

end VG.Proof.AesGcm.X86_64
