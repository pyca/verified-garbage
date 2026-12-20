module

public import VerifiedGarbage.Proof.Sha3.Arm.Round
public import VerifiedGarbage.Proof.Sha3.Arm.OutLit
import VerifiedGarbage.Proof.Framework.Bitslice.Lanes
import VerifiedGarbage.Proof.Sha3.RcLit
import VerifiedGarbage.Proof.Framework.Arm.Lit
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.Omega
meta import VerifiedGarbage.Proof.Sha3.Arm.Round
meta import VerifiedGarbage.Proof.Sha3.Arm.OutLit
meta import VerifiedGarbage.Proof.Framework.Bitslice.Lanes
meta import VerifiedGarbage.Proof.Sha3.RcLit
meta import VerifiedGarbage.Proof.Framework.Arm.Lit
meta import VerifiedGarbage.Proof.Framework.Lit

-- separate module: its checks by evaluation cost more than its imports, and `Out`'s proofs then do not repeat them

/-!
# Keccak-f[1600] on ARMv7: the blocks of the rounds for a short output, by evaluation

The blocks of `Impl/Sha3/Arm/Out.lean` are checked by evaluating their code
over the lane domain, as `enter` and `leave` are (`Proof/Sha3/Arm/Round.lean`):

* `leaveOut k`: the first `k` lanes of the interleaved state
  (`leaveOut_ok`);
* `rcStores`: the round constants, as `enter` stores them (`rcStores_ok`).
-/

@[expose] public section

namespace VG.Proof.Sha3.Arm

open VG VG.Arm VG.Arm.Straight VG.Bitslice VG.Impl.Sha3.Arm

/-! ## `leaveOut` -/

theorem leaveOut2_check :
    check (lanes 32 11) (cfgC .r0 2) (linExt 0) (instrs leaveOut2Code.lit) envL (postC 0 2) = true := by
  lit_decide

theorem leaveOut3_check :
    check (lanes 32 11) (cfgC .r0 3) (linExt 0) (instrs leaveOut3Code.lit) envL (postC 0 3) = true := by
  lit_decide

theorem leaveOut4_check :
    check (lanes 32 11) (cfgC .r0 4) (linExt 0) (instrs leaveOut4Code.lit) envL (postC 0 4) = true := by
  lit_decide

theorem leaveOut_check {k : Nat} (hk : k = 2 ∨ k = 3 ∨ k = 4) :
    check (lanes 32 11) (cfgC .r0 k) (linExt 0) (leaveOut k) envL (postC 0 k) = true := by
  rcases hk with rfl | rfl | rfl
  · have h := leaveOut2_check; rwa [← leaveOut2Code.lit_eq] at h
  · have h := leaveOut3_check; rwa [← leaveOut3Code.lit_eq] at h
  · have h := leaveOut4_check; rwa [← leaveOut4Code.lit_eq] at h

/-- `leaveOut k`: the first `k` lanes of the state stored at `r1`, at `r0`. -/
theorem leaveOut_ok {k : Nat} (hk : k = 2 ∨ k = 3 ∨ k = 4) {s : State} {K : KState}
    (hok : Ok (cfgC .r0 k) s) (hK : Stored s.mem (s.gpr .r1) K) :
    ∃ s', runBlock isa (leaveOut k) s = some s' ∧
      (∀ j < k, (s'.mem.readW (wordAddr (s.gpr .r0) (2 * j + 1)) 32 ++
        s'.mem.readW (wordAddr (s.gpr .r0) (2 * j)) 32 : BitVec 64) = K[j]!) ∧
      s'.rd = s.rd ∧ s'.wr = s.wr ∧ s'.sp = s.sp ∧ s'.gpr .r0 = s.gpr .r0 ∧ s'.gpr .r1 = s.gpr .r1 ∧
      Frame [⟨State.addr (s.gpr .r0), 4 * (2 * k)⟩] s.mem s'.mem := by
  obtain ⟨s', hs', hl, rd, wr, sp, g0, g1, -, f⟩ := out_ok (leaveOut_check hk)
    (by rcases hk with rfl | rfl | rfl <;> decide) hok hK (fun _ _ h => by cases h) (fun _ => rfl) (fun _ => rfl)
  exact ⟨s', hs', fun j hj => by rw [hl j hj, Nat.zero_add], rd, wr, sp, g0, g1, f⟩

/-! ## `rcStores` -/

/-- The round constants as `enter` stores them, at `r1`. -/
def cfgRC : Cfg := { base := .r1, slots := 98, ext := .r0, exts := 0 }

def postRC (e : Env (Nat × Nat)) : Bool :=
  (List.range 48).all fun i => e.slot (50 + i) == some ((half (i % 2) (Spec.Sha3.RC (i / 2))).toNat, 0)

theorem rcStores_check : check (lanes 32 0) cfgRC (fun _ => none) (instrs rcStoresCode.lit) envL postRC = true := by
  lit_decide

theorem rcStores_code : instrs rcStoresCode.lit = rcStores := by rw [← rcStoresCode.lit_eq]; rfl

/-- `rcStores`: the round constants, at `r1`. -/
theorem rcStores_ok {s : State} (hok : Ok cfgRC s) :
    ∃ s', runBlock isa rcStores s = some s' ∧
      (∀ i < 48, s'.mem.readW (wordAddr (s.gpr .r1) (50 + i)) 32 = half (i % 2) (Spec.Sha3.RC (i / 2))) ∧
      s'.rd = s.rd ∧ s'.wr = s.wr ∧ s'.sp = s.sp ∧
      (∀ r, r ≠ .r12 → s'.gpr r = s.gpr r) ∧
      Frame [⟨State.addr (s.gpr .r1), 392⟩] s.mem s'.mem := by
  obtain ⟨e', he, hpost⟩ := of_check _ _ _ rcStores_check
  rw [rcStores_code] at he
  have hrel : Rel (LaneRel 0 0) cfgRC (fun _ => none) envL s :=
    ⟨(fun _ _ h => by cases h), (fun _ _ _ h => by cases h), (fun _ _ _ h => by cases h),
      (fun _ _ h => by cases h)⟩
  obtain ⟨s', hs', p⟩ := run lanes_sound hok hrel he
  simp only [postRC, List.all_eq_true, List.mem_range, beq_iff_eq] at hpost
  have hcl : ∀ r, r ≠ .r12 → (rcStores.all fun i => !clobbers i r) = true := by
    have h : ([Reg.r0, .r1, .r2, .r3, .r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .lr].all fun r =>
        (instrs rcStoresCode.lit).all fun i => !clobbers i r) = true := by lit_decide
    rw [rcStores_code] at h
    intro r hr
    exact List.all_eq_true.mp h r (by cases r <;> simp_all)
  refine ⟨s', hs', fun i hi => ?_, p.rd, p.wr, p.sp,
    fun r hr => p.other r (by rw [hcl r hr]; exact Bool.noConfusion), p.frame⟩
  have hs : LaneRel 0 0 ((half (i % 2) (Spec.Sha3.RC (i / 2))).toNat, 0)
      (s'.mem.readW (wordAddr (s.gpr .r1) (50 + i)) 32) := by
    have := p.rel.slot (50 + i) _ (show 50 + i < 98 by omega_using [hi]) (hpost i hi)
    rw [p.base] at this
    exact this
  rw [laneRel_const hs, BitVec.ofNat_toNat, BitVec.setWidth_eq]

end VG.Proof.Sha3.Arm
