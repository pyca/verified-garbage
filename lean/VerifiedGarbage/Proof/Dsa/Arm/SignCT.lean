module

public import VerifiedGarbage.Proof.Dsa.Arm.SignCorrect
public import VerifiedGarbage.Proof.Dsa.Arm.Body
import VerifiedGarbage.Proof.Dsa.Arm.BodyTrace
import VerifiedGarbage.Proof.Dsa.Arm.ShapeTrace
import VerifiedGarbage.Proof.Dsa.Arm.OpTrace
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Dsa.OutputBytes
import VerifiedGarbage.Proof.Dsa.PackedBytes

/-!
# DSA on 32-bit ARM: signing is constant time

Two runs whose public data agree (`signArm.pub`: the arguments, the key's
public bytes and whether signing succeeds) leak the same trace. Each part's
trace follows from registers and pointers that are the same in both runs
(`OpTrace.lean`, `ShapeTrace.lean`, `BodyTrace.lean`); what each run computes
between the parts, by its correctness, keeps them the same.
-/

@[expose] public section

namespace VG.Proof.Dsa.Arm

open VG VG.Arm VG.Impl.Mont.Arm VG.Impl.Mont.Arm.Dynamic VG.Proof.Mont VG.Proof.Mont.Arm VG.Proof.Mont.Arm.Dyn
open VG.Impl.Dsa.Arm VG.Impl.Dsa.Layout
open VG.Proof.X25519.Arm (Rest eval_eq)
open VG.Proof.Ecdsa.Arm (mask32)

variable {umaal : Bool}

/-- The caller's operands of signing. -/
def signIns (pLen qLen c : Nat) : List (Pointer × Nat) :=
  [(.input .p, pLen), (.input .q, qLen), (.input .g, pLen), (.input .y, pLen), (.input .x, qLen),
    (.input .nonce, qLen), (.input .digest, c)]

/-- Their values. -/
def signVal (s : State) (c : Nat) : Pointer → Nat
  | .input .p => Spec.Dsa.decodeBE (Spec.Rsa.bytesAt s.mem (State.addr (s.gpr .r2)) (arg s 0).toNat)
  | .input .q => Spec.Dsa.decodeBE (Spec.Rsa.bytesAt s.mem (State.addr (s.gpr .r2) + BitVec.ofNat 64 (arg s 0).toNat)
      (arg s 2).toNat)
  | .input .g => Spec.Dsa.decodeBE (Spec.Rsa.bytesAt s.mem
      (State.addr (s.gpr .r2) + BitVec.ofNat 64 ((arg s 0).toNat + (arg s 2).toNat)) (arg s 0).toNat)
  | .input .y => Spec.Dsa.decodeBE (Spec.Rsa.bytesAt s.mem
      (State.addr (s.gpr .r2) + BitVec.ofNat 64 (2 * (arg s 0).toNat + (arg s 2).toNat)) (arg s 0).toNat)
  | .input .x => Spec.Dsa.decodeBE (Spec.Rsa.bytesAt s.mem
      (State.addr (s.gpr .r2) + BitVec.ofNat 64 (3 * (arg s 0).toNat + (arg s 2).toNat)) (arg s 2).toNat)
  | .input .nonce => Spec.Dsa.decodeBE (Spec.Rsa.bytesAt s.mem (State.addr (arg s 1)) (arg s 2).toNat)
  | .input .digest => Spec.Dsa.decodeBE (Spec.Rsa.bytesAt s.mem (State.addr (arg s 3)) c)
  | _ => 0

/-- Their pointers. -/
def signPtr (s : State) : Pointer → BitVec 32
  | .input .p => s.gpr .r2
  | .input .q => s.gpr .r2 + arg s 0
  | .input .g => s.gpr .r2 + arg s 0 + arg s 2
  | .input .y => s.gpr .r2 + arg s 0 + arg s 2 + arg s 0
  | .input .x => s.gpr .r2 + arg s 0 + arg s 2 + arg s 0 + arg s 0
  | .input .nonce => arg s 1
  | .input .digest => arg s 3
  | _ => 0

theorem signCtx {s t : State} {base : Addr} {size pLen qLen c : Nat} (h : signPre s)
    (hb : State.addr (arg s 5) = base) (hsz : (arg s 6).toNat * 8 = size)
    (E : Env s base size (signFields s) t) (hpl : (arg s 0).toNat = pLen) (hql : (arg s 2).toNat = qLen)
    (hc : c ≤ (arg s 4).toNat) :
    Ctx base size pLen qLen ((pLen + 7) / 8) ((qLen + 7) / 8) (signIns pLen qLen c) (signVal s c) t := by
  have hv := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hsw := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  subst hpl hql
  obtain ⟨wp, wq, qp, q32, q0, p128⟩ := width_of hv
  have v := hv
  unfold Spec.Dsa.lengthsValid at v
  obtain big : 15712 < size := by rw [← hsz]; unfold Spec.Dsa.scratchWords at hsw; omega_using [hsw, p128]
  obtain ⟨Ip, Iq, Ig, Iy, Ix⟩ := signKeyIn h hb hsz E
  refine ⟨⟨E.ws, big, wp, wq, qp, q32⟩, fun i hi => ?_⟩
  simp only [signIns, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Ip
  · exact Iq
  · exact Ig
  · exact Iy
  · exact Ix
  · exact signNonceIn h hb hsz E
  · exact signDigestIn h hb hsz E hc

theorem signPtrs {s t : State} {base : Addr} {size pLen qLen c : Nat} (E : Env s base size (signFields s) t) :
    ∀ i ∈ signIns pLen qLen c, pointerValue base t i.1 = signPtr s i.1 := by
  intro i hi
  simp only [signIns, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact E.field (d := 64) (v := s.gpr .r2) (by simp)
  · exact E.field (d := 68) (v := s.gpr .r2 + arg s 0) (by simp)
  · exact E.field (d := 72) (v := s.gpr .r2 + arg s 0 + arg s 2) (by simp)
  · exact E.field (d := 76) (v := s.gpr .r2 + arg s 0 + arg s 2 + arg s 0) (by simp)
  · exact E.field (d := 80) (v := s.gpr .r2 + arg s 0 + arg s 2 + arg s 0 + arg s 0) (by simp)
  · exact E.field (d := 88) (v := arg s 1) (by simp)
  · exact E.field (d := 92) (v := arg s 3) (by simp)

/-- The key's public bytes, the same in two runs that leak the same. -/
theorem sign_keyBytes {s₁ s₂ : State} (h₁ : signPre s₁) (hl : signLeak s₁ = signLeak s₂)
    (hr2 : s₁.gpr .r2 = s₂.gpr .r2) (hr3 : s₁.gpr .r3 = s₂.gpr .r3) (a0 : arg s₁ 0 = arg s₂ 0)
    (a2 : arg s₁ 2 = arg s₂ 2) {o l : Nat} (hol : o + l ≤ 3 * (arg s₁ 0).toNat + (arg s₁ 2).toNat) :
    Spec.Rsa.bytesAt s₁.mem (State.addr (s₁.gpr .r2) + BitVec.ofNat 64 o) l =
      Spec.Rsa.bytesAt s₂.mem (State.addr (s₁.gpr .r2) + BitVec.ofNat 64 o) l := by
  have r3 := h₁.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  simp only [signLeak, Spec.Dsa.publicBytesLeak] at hl
  rw [← a0, ← a2, ← hr2, ← hr3] at hl
  obtain E := List.map_inj_right (fun x y h => BitVec.eq_of_toNat_eq h) |>.mp
    (List.append_inj hl (by simp [Spec.Rsa.bytesAt])).1
  rw [← VG.Proof.Dsa.bytesAt_prefix, ← VG.Proof.Dsa.bytesAt_prefix,
    show min (s₁.gpr .r3).toNat (3 * (arg s₁ 0).toNat + (arg s₁ 2).toNat) =
      3 * (arg s₁ 0).toNat + (arg s₁ 2).toNat by omega_using [r3]] at E
  rw [← VG.Proof.Dsa.bytesAt_slice _ _ hol, ← VG.Proof.Dsa.bytesAt_slice _ _ hol, E]

end VG.Proof.Dsa.Arm
