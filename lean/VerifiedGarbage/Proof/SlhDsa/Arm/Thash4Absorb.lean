module

public import VerifiedGarbage.Proof.Sha3.Arm.Round
public import VerifiedGarbage.Impl.SlhDsa.Arm.Thash4
import VerifiedGarbage.Proof.SlhDsa.Arm.Thash4Lit
import VerifiedGarbage.Proof.Framework.Bitslice.Lanes
import VerifiedGarbage.Proof.Framework.Arm.Lit
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.Omega
meta import VerifiedGarbage.Proof.Sha3.Arm.Round
meta import VerifiedGarbage.Impl.SlhDsa.Arm.Thash4
meta import VerifiedGarbage.Proof.SlhDsa.Arm.Thash4Lit
meta import VerifiedGarbage.Proof.Framework.Bitslice.Lanes
meta import VerifiedGarbage.Proof.Framework.Arm.Lit
meta import VerifiedGarbage.Proof.Framework.Lit

-- separate module: its checks by evaluation cost more than its imports, and build in parallel with `Thash4Lane`

/-!
# SLH-DSA on ARMv7: SHAKE's `thash4`, the absorption of a short message, by evaluation

`absorbIn m` (`Impl/SlhDsa/Arm/Thash4.lean`) is checked by evaluating its
code over the lane domain, as `enter` is (`Proof/Sha3/Arm/Round.lean`), for
each number `m` of lanes of the messages of `F` and `H` (8, 10, 12, 13 and
16, for `n` 16, 24 and 32): it stores at `work + 200` (`r4`) the `m` lanes
of the message at `r5`, interleaved, and the padding's lanes `padLane m j`
for the others (`absorbIn_ok`), and writes no register of `r4`–`r8`.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.Arm.Thash4

open VG VG.Arm VG.Arm.Straight VG.Bitslice
open VG.Proof.Sha3.Arm (stw inBit envL laneRel_const bitOf_lane getLsbD_half)
open VG.Impl.SlhDsa.Arm.Thash4 (absorbIn padLane padWord)

/-- The numbers of lanes of the messages of `F` and `H`. -/
abbrev MLanes (m : Nat) : Prop := m = 8 ∨ m = 10 ∨ m = 12 ∨ m = 13 ∨ m = 16

/-- The interleaved state at `work + 200` (slots 50 to 99 of `r4`), the
message (external words at `r5`). -/
def cfgA (m : Nat) : Cfg := { base := .r4, slots := 100, ext := .r5, exts := 2 * m }

/-- The words of the message's lanes are the bits of the message they are,
and those of the other lanes the padding's. -/
def postA (m : Nat) (e : Env (Nat × Nat)) : Bool :=
  ((List.range (2 * m)).all fun w => e.slot (50 + w) == some (outWord (inBit w))) &&
    (List.range (50 - 2 * m)).all fun i =>
      e.slot (50 + 2 * m + i) == some ((padWord m ((2 * m + i) / 2) ((2 * m + i) % 2)).toNat, 0)

private theorem absorb8_check : check (lanes 32 11) (cfgA 8) (linExt 0) (instrs Thash4Lit.absorb8.lit) envL (postA 8) = true := by
  lit_decide
private theorem absorb10_check : check (lanes 32 11) (cfgA 10) (linExt 0) (instrs Thash4Lit.absorb10.lit) envL (postA 10) = true := by
  lit_decide
private theorem absorb12_check : check (lanes 32 11) (cfgA 12) (linExt 0) (instrs Thash4Lit.absorb12.lit) envL (postA 12) = true := by
  lit_decide
private theorem absorb13_check : check (lanes 32 11) (cfgA 13) (linExt 0) (instrs Thash4Lit.absorb13.lit) envL (postA 13) = true := by
  lit_decide
private theorem absorb16_check : check (lanes 32 11) (cfgA 16) (linExt 0) (instrs Thash4Lit.absorb16.lit) envL (postA 16) = true := by
  lit_decide

/-- The registers it writes. -/
def keptA (m : Nat) : Bool :=
  [Reg.r4, .r5, .r6, .r7, .r8, .lr].all fun r => (absorbIn m).all fun i => !clobbers i r

private theorem absorb8_kept : keptA 8 = true := by
  have h : ([Reg.r4, .r5, .r6, .r7, .r8, .lr].all fun r =>
    (instrs Thash4Lit.absorb8.lit).all fun i => !clobbers i r) = true := by lit_decide
  rwa [← Thash4Lit.absorb8.lit_eq] at h
private theorem absorb10_kept : keptA 10 = true := by
  have h : ([Reg.r4, .r5, .r6, .r7, .r8, .lr].all fun r =>
    (instrs Thash4Lit.absorb10.lit).all fun i => !clobbers i r) = true := by lit_decide
  rwa [← Thash4Lit.absorb10.lit_eq] at h
private theorem absorb12_kept : keptA 12 = true := by
  have h : ([Reg.r4, .r5, .r6, .r7, .r8, .lr].all fun r =>
    (instrs Thash4Lit.absorb12.lit).all fun i => !clobbers i r) = true := by lit_decide
  rwa [← Thash4Lit.absorb12.lit_eq] at h
private theorem absorb13_kept : keptA 13 = true := by
  have h : ([Reg.r4, .r5, .r6, .r7, .r8, .lr].all fun r =>
    (instrs Thash4Lit.absorb13.lit).all fun i => !clobbers i r) = true := by lit_decide
  rwa [← Thash4Lit.absorb13.lit_eq] at h
private theorem absorb16_kept : keptA 16 = true := by
  have h : ([Reg.r4, .r5, .r6, .r7, .r8, .lr].all fun r =>
    (instrs Thash4Lit.absorb16.lit).all fun i => !clobbers i r) = true := by lit_decide
  rwa [← Thash4Lit.absorb16.lit_eq] at h

private theorem absorb_check {m : Nat} (hm : MLanes m) :
    check (lanes 32 11) (cfgA m) (linExt 0) (absorbIn m) envL (postA m) = true ∧ keptA m = true := by
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · have h := absorb8_check; rw [← Thash4Lit.absorb8.lit_eq] at h; exact ⟨h, absorb8_kept⟩
  · have h := absorb10_check; rw [← Thash4Lit.absorb10.lit_eq] at h; exact ⟨h, absorb10_kept⟩
  · have h := absorb12_check; rw [← Thash4Lit.absorb12.lit_eq] at h; exact ⟨h, absorb12_kept⟩
  · have h := absorb13_check; rw [← Thash4Lit.absorb13.lit_eq] at h; exact ⟨h, absorb13_kept⟩
  · have h := absorb16_check; rw [← Thash4Lit.absorb16.lit_eq] at h; exact ⟨h, absorb16_kept⟩

/-- `absorbIn m`: at `work + 200` (`r4`), lanes `j < m` of the message at
`r5`, and the padding's lanes for the others, as stored. -/
theorem absorbIn_ok {m : Nat} (hm : MLanes m) {s : State} (hok : Ok (cfgA m) s) :
    ∃ s', runBlock isa (absorbIn m) s = some s' ∧
      (∀ j < 25, ∀ h < 2, s'.mem.readW (wordAddr (s.gpr .r4) (50 + (2 * j + h))) 32 =
        stw (if j < m then s.mem.readW (wordAddr (s.gpr .r5) (2 * j + 1)) 32 ++
          s.mem.readW (wordAddr (s.gpr .r5) (2 * j)) 32 else padLane m j) j h) ∧
      s'.rd = s.rd ∧ s'.wr = s.wr ∧ s'.sp = s.sp ∧
      (∀ r, r = .r4 ∨ r = .r5 ∨ r = .r6 ∨ r = .r7 ∨ r = .r8 ∨ r = .lr → s'.gpr r = s.gpr r) ∧
      Frame [⟨State.addr (s.gpr .r4), 400⟩] s.mem s'.mem := by
  have hm16 : m ≤ 16 := by rcases hm with rfl | rfl | rfl | rfl | rfl <;> decide
  let W : Nat → BitVec 32 := fun i => s.mem.readW (wordAddr (s.gpr .r5) i) 32
  obtain ⟨hc, hk⟩ := absorb_check hm
  obtain ⟨e', he, hpost⟩ := of_check _ _ _ hc
  have hrel : Rel (LaneRel 11 (assign W (2 ^ 11))) (cfgA m) (linExt 0) envL s := by
    refine ⟨(fun _ _ h => by cases h), (fun _ _ _ h => by cases h), (fun j a hj h => ?_),
      (fun _ _ h => by cases h)⟩
    simp only [linExt, Option.some.injEq, Nat.zero_add] at h
    subst h
    exact inWord_rel W (by have : j < 2 * m := hj; omega_using [this, hm16])
  obtain ⟨s', hs', p⟩ := run lanes_sound hok hrel he
  simp only [postA, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at hpost
  have hkept : ∀ r, r = .r4 ∨ r = .r5 ∨ r = .r6 ∨ r = .r7 ∨ r = .r8 ∨ r = .lr →
      ((absorbIn m).all fun i => !clobbers i r) = true := fun r hr =>
    List.all_eq_true.mp hk r (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
  refine ⟨s', hs', fun j hj h hh => ?_, p.rd, p.wr, p.sp,
    fun r hr => p.other r (by rw [hkept r hr]; exact Bool.noConfusion), p.frame⟩
  by_cases hjm : j < m
  · rw [ite_eq_left hjm]
    have hs : LaneRel 11 (assign W (2 ^ 11)) (outWord (inBit (2 * j + h)))
        (s'.mem.readW (wordAddr (s.gpr .r4) (50 + (2 * j + h))) 32) := by
      have := p.rel.slot (50 + (2 * j + h)) _ (show 50 + (2 * j + h) < 100 by omega_using [hj, hh])
        (hpost.1 _ (by omega_using [hjm, hh]))
      rw [p.base] at this
      exact this
    have bits := outWord_rel (fun q _ a ha => by
      simp only [inBit, List.mem_singleton] at ha; subst ha; omega_using [hjm, hh, hm16]) hs
    apply BitVec.eq_of_getLsbD_eq; intro q hq
    have hq' : (q + Impl.Sha3.Arm.sub32 0 (Impl.Sha3.Arm.rot j h)) % 32 < 32 := Nat.mod_lt _ (by decide)
    rw [bits q hq, stw, getLsbD_rotateRight_lt _ _ _ hq, getLsbD_half]
    simp only [inBit, xorBits_cons, xorBits_nil, Bool.xor_false, hq', decide_true, Bool.true_and,
      show (2 * j + h) / 2 = j by omega_using [hh], show (2 * j + h) % 2 = h by omega_using [hh]]
    exact bitOf_lane W j (by omega_using [hq', hh])
  · rw [ite_eq_right hjm]
    have hs : LaneRel 11 (assign W (2 ^ 11)) ((padWord m j h).toNat, 0)
        (s'.mem.readW (wordAddr (s.gpr .r4) (50 + (2 * j + h))) 32) := by
      have e := hpost.2 (2 * j + h - 2 * m) (by omega_using [hj, hjm, hh, hm16])
      rw [show 50 + 2 * m + (2 * j + h - 2 * m) = 50 + (2 * j + h) by omega_using [hjm],
        show 2 * m + (2 * j + h - 2 * m) = 2 * j + h by omega_using [hjm],
        show (2 * j + h) / 2 = j by omega_using [hh], show (2 * j + h) % 2 = h by omega_using [hh]] at e
      have := p.rel.slot (50 + (2 * j + h)) _ (show 50 + (2 * j + h) < 100 by omega_using [hj, hh]) e
      rw [p.base] at this
      exact this
    rw [laneRel_const hs, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rfl

end VG.Proof.SlhDsa.Arm.Thash4
