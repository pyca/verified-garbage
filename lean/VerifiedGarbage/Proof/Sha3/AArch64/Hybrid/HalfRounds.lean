module

public import VerifiedGarbage.Impl.Sha3.AArch64.Hybrid.Half
public import VerifiedGarbage.Proof.Sha3.AArch64.Hybrid.Rounds
import VerifiedGarbage.Proof.Sha3.Lanes
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.AArch64.SimdMem64
import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.Lit

/-! # Half of Keccak-f[1600] on two states beside all of it on a third, on AArch64: the loop's rounds -/

-- separate module: so that the proof of the loop does not check these again

@[expose] public section

namespace VG.Proof.Sha3.AArch64.Hybrid.Half

open VG VG.AArch64
open VG.Impl.Sha3.AArch64.Hybrid.Half
open VG.Proof.Sha3.AArch64 VG.Proof.Sha3.AArch64.Neon VG.Proof.Sha3.AArch64.Rounds
open VG.Proof.Sha3.AArch64.Eval (OnlyV slotR)
open VG.Proof.Sha3.AArch64.Sha3.Vector (runBlock_append pairs_two)
open VG.Proof.Sha3.AArch64.Hybrid.X3 (vecIota_run GKeep mode writes mode_base)
open VG.Proof.Sha3.Forms (core)
open VG.Spec.Sha3 (rnd RC)

/-! ## The vector rounds -/

theorem mixed_ok : ∀ r < 2, Vec.ok (Impl.Sha3.AArch64.Sha3.Vector.round 0 2 r) r = true := by decide +kernel

theorem vecBody_run {n : Nat} {s : State} {A B : Spec.Sha3.State} (hp : Vec.Pairs 0 s A B)
    (hin : InRegions (s.rd ++ s.wr) (s.gpr .x30 + BitVec.ofNat 64 48) 16)
    (hrc : ∀ r < 2, vdword (s.mem.read (s.gpr .x30 + BitVec.ofNat 64 48) 16) r = RC (n + r)) :
    ∃ t, runBlock isa vecBody s = some t ∧ Vec.Pairs 0 t (rnd (rnd A n) (n + 1)) (rnd (rnd B n) (n + 1)) ∧ OnlyV s t := by
  have keep : ∀ {t : State}, OnlyV s t → t.gpr .x30 = s.gpr .x30 ∧ t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr := by
    rintro t ⟨v, rfl⟩; exact ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨s₁, x₁, p₁, o₁⟩ := Vec.round_ok (by decide) (mixed_ok 0 (by decide)) hp
  have k₁ := keep o₁
  obtain ⟨s₂, x₂, p₂, o₂⟩ := vecIota_run (n := n) (r := 0) (by decide) p₁
    (by rw [k₁.1, k₁.2.2.1, k₁.2.2.2]; exact hin) (by rw [k₁.1, k₁.2.1]; exact hrc 0 (by decide))
  obtain ⟨s₃, x₃, p₃, o₃⟩ := Vec.round_ok (r := 1) (by decide) (mixed_ok 1 (by decide)) p₂
  have o := (o₁.trans o₂).trans o₃
  have k := keep o
  obtain ⟨s₄, x₄, p₄, o₄⟩ := vecIota_run (n := n + 1) (r := 1) (by decide) p₃
    (by rw [k.1, k.2.2.1, k.2.2.2]; exact hin) (by rw [k.1, k.2.1]; exact hrc 1 (by decide))
  refine ⟨s₄, ?_, pairs_two.mp p₄, o.trans o₄⟩
  rw [vecBody, List.append_assoc, List.append_assoc, runBlock_append _ _ x₁, runBlock_append _ _ x₂,
    runBlock_append _ _ x₃, x₄]

/-! ## The general rounds -/

/-- The third state's lanes, before round `r`. -/
abbrev Third (r : Nat) (s : State) (A : Spec.Sha3.State) : Prop := Gen.Lanes conf.pd r s A

theorem gen_rounds_ok : ∀ r < 2, Gen.ok conf.pd mode writes (conf.round r) r = true := by decide +kernel

theorem genRound_run {r : Nat} (hr : r < 2) {s : State} {A : Spec.Sha3.State} (hl : Third r s A)
    (hs : ∀ k < 4, InRegions s.wr (s.gpr .x30 + BitVec.ofNat 64 (8 * k)) 8) :
    ∃ t, runBlock isa (conf.round r) s = some t ∧ Third (r + 1) t (core A) ∧ GKeep s t := by
  obtain ⟨t, x, l, k⟩ := Gen.round_ok (Gen.pd_lt conf) (m := mode) (w := writes) (by decide) hr (gen_rounds_ok _ hr) (s := s)
    ⟨by decide, fun k hk _ => by rw [mode_base]; exact hs k hk, by decide, .inl rfl⟩ hl
  refine ⟨t, x, l, ⟨k.gpr _ (by decide), k.gpr _ (by decide), k.v_eq rfl, k.rd, k.wr, k.sp, ?_⟩⟩
  have := k.frame
  rw [slotR, mode_base] at this
  exact this

theorem genIota_run {r q n : Nat} {s : State} {A : Spec.Sha3.State} (hl : Third (r + 1) s (core A)) (hq : q < 4)
    (hin : InRegions (s.rd ++ s.wr) (s.gpr .x30 + BitVec.ofNat 64 (64 + 8 * q)) 8)
    (hrc : s.mem.readW (s.gpr .x30 + BitVec.ofNat 64 (64 + 8 * q)) 64 = RC n) :
    ∃ t, runBlock isa (genIota q) s = some t ∧ Third (r + 1) t (rnd A n) ∧ GKeep s t := by
  refine Interleave.runBlock_of_WP (wp_ldr (a := s.gpr .x30 + BitVec.ofNat 64 (64 + 8 * q)) ⟨by omega, by omega⟩ rfl hin
    fun t d => wp_eor fun u e => wp_nil ⟨?_, ?_⟩)
  · refine Scalar.iota_lanes (pd := conf.pd) (by decide) hl ?_ fun q h0 h16 => ?_
    · rw [e.gpr, d.gpr, d.other _ (by decide), hrc]
    · rw [e.other _ h0, d.other _ h16]
  · exact ⟨by rw [e.other _ (by decide), d.other _ (by decide)], by rw [e.other _ (by decide), d.other _ (by decide)],
      e.vec.trans d.vec, e.rd.trans d.rd, e.wr.trans d.wr,
      e.sp.trans d.sp, by rw [e.mem, d.mem]; exact Frame.refl _ _⟩

theorem third_two {s : State} {A : Spec.Sha3.State} : Third 2 s A ↔ Third 0 s A := by
  simp only [Third, Gen.Lanes, Impl.Sha3.AArch64.Scalar.reg, home_mod 2, home_mod 0]

/-- The memory that the general rounds use: `n` is the first one's number. -/
structure Window (n : Nat) (s : State) : Prop where
  spill : ∀ k < 4, InRegions s.wr (s.gpr .x30 + BitVec.ofNat 64 (8 * k)) 8
  rcIn : ∀ r < 4, InRegions (s.rd ++ s.wr) (s.gpr .x30 + BitVec.ofNat 64 (64 + 8 * r)) 8
  rc : ∀ r < 4, s.mem.readW (s.gpr .x30 + BitVec.ofNat 64 (64 + 8 * r)) 64 = RC (n + r)

theorem Window.keep {n : Nat} {s t : State} (h : Window n s) (k : GKeep s t) : Window n t :=
  ⟨by rw [k.x30, k.wr]; exact h.spill, by rw [k.x30, k.rd, k.wr]; exact h.rcIn, fun r hr => by
    rw [k.x30, k.word (by omega) (by omega)]; exact h.rc r hr⟩

theorem genTwo_run {n k : Nat} (hk : k < 2) {s : State} {A : Spec.Sha3.State} (hl : Third 0 s A) (hw : Window n s) :
    ∃ t, runBlock isa (genTwo k) s = some t ∧ Third 0 t (rnd (rnd A (n + 2 * k)) (n + 2 * k + 1)) ∧ GKeep s t := by
  obtain ⟨s₁, x₁, l₁, k₁⟩ := genRound_run (r := 0) (by decide) hl hw.spill
  have w₁ := hw.keep k₁
  obtain ⟨s₂, x₂, l₂, k₂⟩ := genIota_run (q := 2 * k) l₁ (by omega) (w₁.rcIn _ (by omega)) (w₁.rc _ (by omega))
  have w₂ := w₁.keep k₂
  obtain ⟨s₃, x₃, l₃, k₃⟩ := genRound_run (r := 1) (by decide) l₂ w₂.spill
  have w₃ := w₂.keep k₃
  obtain ⟨s₄, x₄, l₄, k₄⟩ := genIota_run (q := 2 * k + 1) l₃ (by omega) (w₃.rcIn _ (by omega)) (w₃.rc _ (by omega))
  refine ⟨s₄, ?_, third_two.mp l₄, ((k₁.trans k₂).trans k₃).trans k₄⟩
  rw [genTwo, List.append_assoc, List.append_assoc, runBlock_append _ _ x₁, runBlock_append _ _ x₂,
    runBlock_append _ _ x₃, x₄]

/-! ## Both -/

theorem order_ok : Schedule.ok .x30 order plain = true := by lit_decide

/-- Two rounds of the pair, from round `n` on, and four of the third state, from round `m` on. -/
theorem rounds_ok {n m : Nat} {s : State} {A B C : Spec.Sha3.State} (hp : Vec.Pairs 0 s A B) (hl : Third 0 s C)
    (hw : Window m s) (hin : InRegions (s.rd ++ s.wr) (s.gpr .x30 + BitVec.ofNat 64 48) 16)
    (hrc : ∀ r < 2, s.mem.readW (s.gpr .x30 + BitVec.ofNat 64 (48 + 8 * r)) 64 = RC (n + r)) :
    WP isa (.block rounds) s fun t => Vec.Pairs 0 t (rnd (rnd A n) (n + 1)) (rnd (rnd B n) (n + 1)) ∧
      Third 0 t (rnd (rnd (rnd (rnd C m) (m + 1)) (m + 2)) (m + 3)) ∧ t.gpr .x30 = s.gpr .x30 ∧ t.gpr .x28 = s.gpr .x28 ∧
      t.wr = s.wr ∧ t.sp = s.sp ∧ Frame [⟨s.gpr .x30, 32⟩] s.mem t.mem := by
  obtain ⟨t, x, pt, ot⟩ := vecBody_run (n := n) hp hin fun r hr => by
    rw [vdword_read16 _ _ hr, BitVec.add_assoc, ← BitVec.ofNat_add]; exact hrc r hr
  obtain ⟨v, rfl⟩ := ot
  have hw' : Window m { s with v := v } := ⟨hw.spill, hw.rcIn, hw.rc⟩
  obtain ⟨u, y, lu, ku⟩ := genTwo_run (k := 0) (by decide) (s := { s with v := v }) hl hw'
  obtain ⟨w, z, lw, kw⟩ := genTwo_run (k := 1) (by decide) lu (hw'.keep ku)
  have k := ku.trans kw
  refine WP.of_runBlock (M := isa) ⟨w, ?_, fun i hi => by rw [k.v]; exact pt i hi, lw, k.x30, k.x28, k.wr, k.sp, k.frame⟩
  rw [rounds, Schedule.run_eq order order_ok, plain, runBlock_append _ _ x, runBlock_append _ _ y, z]

end VG.Proof.Sha3.AArch64.Hybrid.Half
