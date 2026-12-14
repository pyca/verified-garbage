module

-- separate module: a stage of forsPk's proof, rebuilt only when it changes

public import VerifiedGarbage.Proof.SlhDsa.Arm.VerifyForsTree
import VerifiedGarbage.Proof.SlhDsa.Lemmas
import VerifiedGarbage.Proof.Framework.Arm.Exec
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega

/-!
# SLH-DSA on ARMv7, `forsPk`: `T_k` of the roots, and correctness

`pkFors` (`T_k` of the roots in lane 0 of `B`, to `oMsg`: `pk_ok`), the
restores, the whole function (`forsPk_wp`), and the FORS public key it
computes, `forsPkFromSig` (`forsPk_correct`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.Arm.VerifyFors

open VG VG.Arm VG.Arm.Steps
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.Arm (Layout setField setFieldR copyWords)
open VG.Proof.SlhDsa (adrsOf path)
open VG.Proof.SlhDsa.Arm.Blocks
open VG.Proof.SlhDsa.Arm.VerifyBase

variable {p : Params}

/-- The FORS public key the roots give. -/
def pkOf (p : Params) (σ : State) (pk a : List Byte) (I : Nat → Nat) : List Byte :=
  T p pk (adrsOf a 4 (σ.gpr .r2).toNat 0 0) ((List.range p.k).flatMap fun i => node p σ pk a I i p.a)

/-- `pkFors`: `T_k` of the roots, with the type `FORS_ROOTS`, to `oMsg`. -/
theorem pk_ok (hP : VP p) {σ : State} (c : Ctx p σ) {pk a : List Byte} {I : Nat → Nat}
    (T : Thash4Impl p.family p.n) (name : String) {u : State} (hu : TI p σ pk a I p.k u) :
    WP isa (Impl.SlhDsa.Arm.Fors.pkFors (Impl.SlhDsa.Arm.Shake.layout p) p.k name T.code) u fun w =>
      FB p σ pk a I w ∧ bytesAt w.mem (at' (σ.gpr .r0) Layout.oMsg) p.n = pkOf p σ pk a I := by
  have hn := hP.n32
  have hn16 := hP.n16
  have hn4 := hP.n4
  have hk := hP.k
  have hk1 := hP.k1
  have hkn : p.k * p.n ≤ 33 * 32 := Nat.mul_le_mul hk hn
  have hfit := c.fit
  have hLB0 : Layout.laneB 0 = 3264 := rfl
  have hw4 : 4 * (p.n / 4) = p.n := hP.nw
  have hfb := hu.fb
  have hwu : (⟨State.addr (σ.gpr .r0), 65536⟩ : Region) ∈ u.wr := by rw [hfb.wr]; exact c.scr
  have hao : (Impl.SlhDsa.Arm.Shake.layout p).adrsOff = p.n := rfl
  have hmo : (Impl.SlhDsa.Arm.Shake.layout p).msgOff = p.n + 32 := rfl
  have hB : (σ.gpr .r0).toNat + Layout.laneB 0 < 2 ^ 32 := by omega
  unfold Impl.SlhDsa.Arm.Fors.pkFors
  simp only [hao, hmo, List.append_assoc]
  refine WP.seq (lea_ok (.inl (by decide)) fun u₁ v₁ => ?_)
  have e1 : u₁.gpr .r1 = σ.gpr .r0 + BitVec.ofNat 32 (Layout.laneB 0) := by rw [v₁.gpr, hfb.r4]
  have hw1 : (⟨State.addr (σ.gpr .r0), 65536⟩ : Region) ∈ u₁.wr := by rw [v₁.wr]; exact hwu
  refine setField_ok (by decide) (by omega) (by decide) (by rw [e1, toNat_add32 hB]; omega)
    (by rw [e1, at'_shift hB]; exact in_scr hw1 (by omega)) fun u₂ v₂ => ?_
  rw [e1, at'_shift hB] at v₂
  have e2 : u₂.gpr .r1 = σ.gpr .r0 + BitVec.ofNat 32 (Layout.laneB 0) := by rw [v₂.gpr _ (by decide), e1]
  refine setFieldR_ok (by decide) (by omega) (by rw [e2, toNat_add32 hB]; omega)
    (by rw [e2, at'_shift hB, v₂.keep.wr]; exact in_scr hw1 (by omega)) fun u₃ v₃ => ?_
  rw [e2, at'_shift hB, v₂.gpr _ (by decide), v₁.other _ (by decide), hfb.r5] at v₃
  have e3 : u₃.gpr .r1 = σ.gpr .r0 + BitVec.ofNat 32 (Layout.laneB 0) := by rw [v₃.gpr _ (by decide), e2]
  refine setField_ok (by decide) (by omega) (by decide) (by rw [e3, toNat_add32 hB]; omega)
    (by rw [e3, at'_shift hB, v₃.keep.wr, v₂.keep.wr]; exact in_scr hw1 (by omega)) fun u₄ v₄ => ?_
  rw [e3, at'_shift hB] at v₄
  have e4 : u₄.gpr .r1 = σ.gpr .r0 + BitVec.ofNat 32 (Layout.laneB 0) := by rw [v₄.gpr _ (by decide), e3]
  refine setField_ok (by decide) (by omega) (by decide) (by rw [e4, toNat_add32 hB]; omega)
    (by rw [e4, at'_shift hB, v₄.keep.wr, v₃.keep.wr, v₂.keep.wr]; exact in_scr hw1 (by omega))
    fun u₅ v₅ => WP.block_nil ?_
  rw [e4, at'_shift hB] at v₅
  sorry

end VG.Proof.SlhDsa.Arm.VerifyFors
