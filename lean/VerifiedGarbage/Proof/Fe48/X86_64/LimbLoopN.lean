module

public import VerifiedGarbage.Proof.Fe48.X86_64.LimbLoop

-- separate module: `LimbLoop.lean`'s rule for any number of limbs, apart from the field framework that uses it

/-!
# Loops over any number of limbs

`LimbLoop.lean`'s loop over limbs, `limbLoop`, counted down from `N` in `rcx` instead of 8: pass `j` does what the body
does with every address through `r11` rebased to `rdi`, 32 `j` bytes on, so the loop does what the `N` rebased bodies
do one after the other (`unrollN`, `limbLoopN_ok`), but for `r11`, `rcx` and the flags.
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64

open VG VG.X86_64

/-- The `N` passes of a body. -/
def unrollN (N : Nat) (body : List Instr) : List Instr :=
  (List.range N).flatMap fun j => body.map (rbI ((32 * j : Nat) : Int))

/-- The passes from `j` on. -/
def unrollFromN (N : Nat) (body : List Instr) (j : Nat) : List Instr :=
  (List.range' j (N - j)).flatMap fun i => body.map (rbI ((32 * i : Nat) : Int))

theorem unrollFromN_succ (N : Nat) (body : List Instr) {j : Nat} (hj : j < N) :
    unrollFromN N body j = body.map (rbI ((32 * j : Nat) : Int)) ++ unrollFromN N body (j + 1) := by
  unfold unrollFromN
  rw [show N - j = (N - (j + 1)) + 1 by omega, List.range'_succ, List.flatMap_cons]

theorem unrollFromN_self (N : Nat) (body : List Instr) : unrollFromN N body N = [] := by
  unfold unrollFromN; rw [Nat.sub_self]; rfl

theorem unrollN_eq (N : Nat) (body : List Instr) : unrollN N body = unrollFromN N body 0 := by
  unfold unrollN unrollFromN
  rw [List.range_eq_range', Nat.sub_zero]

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

/-- What a loop over `N` limbs leaves, from `s`: the passes' state `t`, with `r11` past the last limb, `rcx` zero, and
other flags. -/
def LoopEndN (N : Nat) (s t u : State) : Prop :=
  t.gpr = s.gpr ∧ ∃ g c z sg o, u = withGpr t g c z sg o ∧ g .r11 = s.gpr .rdi + BitVec.ofNat 64 (32 * N) ∧ g .rcx = 0 ∧
    ∀ r, r ≠ .r11 → r ≠ .rcx → g r = s.gpr r

/-- The loop does what its `N` passes written out do, but for `r11`, `rcx` and the flags. -/
theorem limbLoopN_ok {N : Nat} (hN0 : 0 < N) (hN : N < 2 ^ 32) {body : List Instr} (hs : body.all (safeI .r11) = true)
    {s : State} (h11 : s.gpr .r11 = s.gpr .rdi) (hcx : s.gpr .rcx = BitVec.ofNat 64 N) {Q : State → Prop}
    (hU : WP isa (.block (unrollN N body)) s Q) :
    WP isa (limbLoop body) s fun u => ∃ t, Q t ∧ LoopEndN N s t u := by
  let Inv (m : Nat) (u : State) : Prop := ∃ j, m = N - j ∧ j < N ∧ ∃ t g c z sg o, u = withGpr t g c z sg o ∧ t.gpr = s.gpr ∧
    g .r11 = s.gpr .rdi + BitVec.ofNat 64 (32 * j) ∧ g .rcx = BitVec.ofNat 64 (N - j) ∧
    (∀ r, r ≠ .r11 → r ≠ .rcx → g r = s.gpr r) ∧ WP isa (.block (unrollFromN N body j)) t Q
  refine WP.loop (M := isa) Inv ?_ N s ⟨0, rfl, hN0, s, s.gpr, s.cf, s.zf, s.sf, s.of, rfl, rfl,
    by rw [h11]; exact (BitVec.add_zero _).symm, hcx, fun _ _ _ => rfl, by rw [← unrollN_eq]; exact hU⟩
  rintro m u ⟨j, rfl, hj, t, g, c, z, sg, o, rfl, hgt, g11, gcx, gr, hw⟩
  rw [unrollFromN_succ N body hj, WP.block_append_iff] at hw
  rw [WP.block_append_iff]
  have h' : g .r11 = t.gpr .rdi + BitVec.ofInt 64 ((32 * j : Nat) : Int) := by rw [g11, hgt, BitVec.ofInt_natCast]
  refine WP.mono (block_rb body hs h' hw) fun u ⟨t', hq, hg', hu⟩ => ?_
  subst hu
  refine WP.block_cons_iff.2 ⟨_, rfl, WP.block_cons_iff.2 ⟨_, rfl, WP.block_nil ?_⟩⟩
  by_cases e : j + 1 = N
  · refine .inl ⟨?_, t', ?_, ?_⟩
    · show Option.map (!·) (some (g .rcx - (1 : BitVec 32).signExtend 64 == 0#64)) = some false
      rw [gcx, imm32_1, cntN_zero hN hj, e]; simp
    · rw [e] at hq; exact (WP.block_nil_iff.1 (unrollFromN_self N body ▸ hq))
    · refine ⟨hg'.1.trans hgt, _, _, _, _, _, rfl, ?_, ?_, fun r h1 h2 => ?_⟩
      · simp only [gpr_arith, gpr_withGpr, State.setReg, show Reg.r11 ≠ Reg.rcx by decide, show Reg.rcx ≠ Reg.r11 by decide,
          ↓reduceIte, g11, imm32_32, ptr_step]
        rw [e]
      · simp only [gpr_arith, gpr_withGpr, State.setReg, show Reg.rcx ≠ Reg.r11 by decide, ↓reduceIte, gcx, imm32_1,
          cntN_step hN hj]
        rw [e, Nat.sub_self]; rfl
      · simp only [gpr_arith, gpr_withGpr, State.setReg, h1, h2, ↓reduceIte, gr r h1 h2]
  · refine .inr ⟨?_, N - (j + 1), by omega, j + 1, rfl, by omega, t', _, _, _, _, _, rfl, hg'.1.trans hgt, ?_, ?_,
      fun r h1 h2 => ?_, hq⟩
    · show Option.map (!·) (some (g .rcx - (1 : BitVec 32).signExtend 64 == 0#64)) = some true
      rw [gcx, imm32_1, cntN_zero hN hj]; simp [e]
    · simp only [gpr_arith, gpr_withGpr, State.setReg, show Reg.r11 ≠ Reg.rcx by decide, show Reg.rcx ≠ Reg.r11 by decide,
        ↓reduceIte, g11, imm32_32, ptr_step]
    · simp only [gpr_arith, gpr_withGpr, State.setReg, show Reg.rcx ≠ Reg.r11 by decide, ↓reduceIte, gcx, imm32_1,
        cntN_step hN hj]
    · simp only [gpr_arith, gpr_withGpr, State.setReg, h1, h2, ↓reduceIte, gr r h1 h2]

end VG.Proof.Fe48.X86_64
