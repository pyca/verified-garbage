module

public import VerifiedGarbage.Proof.Fe48.X86_64.LimbLoop

-- separate module: `LimbLoop.lean`'s rule for any number of limbs, apart from the field framework that uses it

/-!
# Loops over any number of limbs

`LimbLoop.lean`'s loop over limbs, `limbLoop`, counted down from `N` in `rcx` instead of 8, by what holds after each number of
passes (`limbLoop_inv`).
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64

open VG VG.X86_64

theorem cntN_step {N j : Nat} (hN : N < 2 ^ 32) (hj : j < N) :
    BitVec.ofNat 64 (N - j) - BitVec.ofNat 64 1 = BitVec.ofNat 64 (N - (j + 1)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show 1 < 2 ^ 64 by decide), Nat.mod_eq_of_lt (show N - j < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show N - (j + 1) < 2 ^ 64 by omega)]
  omega

theorem cntN_zero {N j : Nat} (hN : N < 2 ^ 32) (hj : j < N) :
    (BitVec.ofNat 64 (N - j) - BitVec.ofNat 64 1 == 0#64) = decide (j + 1 = N) := by
  rw [cntN_step hN hj]
  by_cases e : j + 1 = N
  · rw [e, Nat.sub_self]; simp only [decide_true]; rfl
  · simp only [e, decide_false]
    apply Bool.eq_false_iff.mpr
    intro h
    have h := congrArg BitVec.toNat (beq_iff_eq.mp h)
    simp only [BitVec.toNat_ofNat] at h
    rw [Nat.mod_eq_of_lt (show N - (j + 1) < 2 ^ 64 by omega)] at h
    have : (0#64).toNat = 0 := rfl
    omega

/-- A loop over limbs, by what holds after each number of passes. -/
theorem limbLoop_inv {N : Nat} (hN0 : 0 < N) (hN : N < 2 ^ 32) {body : List Instr} {s : State} (J : Nat → State → Prop)
    (h0 : J 0 s) (h11 : s.gpr .r11 = s.gpr .rdi) (hcx : s.gpr .rcx = BitVec.ofNat 64 N) (hdi : ∀ j u, J j u → u.gpr .rdi = s.gpr .rdi)
    (hg : ∀ j v g c z sg o, (∀ r, r ≠ .r11 → r ≠ .rcx → g r = v.gpr r) → J j v → J j (withGpr v g c z sg o))
    (hstep : ∀ j < N, ∀ u, J j u → u.gpr .r11 = u.gpr .rdi + BitVec.ofNat 64 (32 * j) →
      WP isa (.block body) u fun v => Kp u v ∧ J (j + 1) v) :
    WP isa (limbLoop body) s (J N) := by
  let Inv (m : Nat) (u : State) : Prop := ∃ j, m = N - j ∧ j < N ∧ J j u ∧ u.gpr .r11 = s.gpr .rdi + BitVec.ofNat 64 (32 * j) ∧
    u.gpr .rcx = BitVec.ofNat 64 (N - j)
  refine WP.loop (M := isa) Inv ?_ N s ⟨0, rfl, hN0, h0, by rw [h11]; exact (BitVec.add_zero _).symm, hcx⟩
  rintro m u ⟨j, rfl, hj, hJ, g11, gcx⟩
  rw [WP.block_append_iff]
  refine WP.mono (hstep j hj u hJ (by rw [hdi j u hJ]; exact g11)) fun v ⟨kp, hv⟩ => ?_
  have g11 : v.gpr .r11 = s.gpr .rdi + BitVec.ofNat 64 (32 * j) := by rw [kp.1]; exact g11
  have gcx : v.gpr .rcx = BitVec.ofNat 64 (N - j) := by rw [kp.1]; exact gcx
  refine WP.block_cons_iff.2 ⟨_, rfl, WP.block_cons_iff.2 ⟨_, rfl, WP.block_nil ?_⟩⟩
  by_cases e : j + 1 = N
  · refine .inl ⟨?_, ?_⟩
    · show Option.map (!·) (some (v.gpr .rcx - (1 : BitVec 32).signExtend 64 == 0#64)) = some false
      rw [gcx, imm32_1, cntN_zero hN hj, e]; simp
    · subst e
      refine hg _ v _ _ _ _ _ (fun r h1 h2 => ?_) hv
      simp only [gpr_arith, State.setReg, h1, h2, ↓reduceIte]
  · refine .inr ⟨?_, N - (j + 1), by omega, j + 1, rfl, by omega, hg _ v _ _ _ _ _ (fun r h1 h2 => ?_) hv, ?_, ?_⟩
    · show Option.map (!·) (some (v.gpr .rcx - (1 : BitVec 32).signExtend 64 == 0#64)) = some true
      rw [gcx, imm32_1, cntN_zero hN hj]; simp [e]
    · simp only [gpr_arith, State.setReg, h1, h2, ↓reduceIte]
    · simp only [gpr_arith, State.setReg, show Reg.r11 ≠ Reg.rcx by decide, show Reg.rcx ≠ Reg.r11 by decide,
        ↓reduceIte, g11, imm32_32, ptr_step]
    · simp only [gpr_arith, State.setReg, show Reg.rcx ≠ Reg.r11 by decide, ↓reduceIte, gcx, imm32_1, cntN_step hN hj]

end VG.Proof.Fe48.X86_64
