module

import VerifiedGarbage.Proof.Framework.Arm.SavedFp
public import VerifiedGarbage.Proof.MlKem.Arm.Keccak
public import VerifiedGarbage.Proof.MlKem.KPke
public import VerifiedGarbage.Proof.MlKem.Arm.Reduce
import VerifiedGarbage.Proof.Framework.Range
import VerifiedGarbage.Proof.Framework.Arm.ZeroLoop
import VerifiedGarbage.Proof.MlKem.Arm.Add
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Arm.Contract
import VerifiedGarbage.Proof.Framework.Contract

/-!
# ML-KEM on 32-bit ARM: `vg_mlkem_sample_ntt`, correctness

The phases of the function, each proved from the state the previous one
leaves: the registers saved and the Keccak state zeroed (`setup_ok`), the seed
absorbed, the padding, 840 bytes squeezed (`absorb_phase`, `pad_phase`,
`squeeze_phase`, from `absorb_ok`, … of `Keccak.lean`), then the loop of
Algorithm 7 over the 280 chunks (`body_ok`, with the invariant `Inv`: the
coefficients sampled from the first `t` chunks, `sampleAfter`), and the
result. What every phase keeps is `SEnv`.
-/

@[expose] public section

namespace VG.Proof.MlKem.Arm.Sample

open VG VG.Arm VG.Impl.MlKem.Arm
open VG.Spec.MlKem
open VG.Spec.Sha3 (Repr stateAt squeezeFrom)
open VG.Proof.MlKem.Arm.Add (ptr_succ)

section
variable (s₀ : State)

abbrev pseed : BitVec 32 := s₀.gpr .r0
abbrev pa : BitVec 32 := s₀.gpr .r1
abbrev pscr : BitVec 32 := s₀.gpr .r2
abbrev SEED : Addr := State.addr (pseed s₀)
abbrev A : Addr := State.addr (pa s₀)
abbrev S : Addr := State.addr (pscr s₀)
/-- The seed. -/
abbrev B : List Byte := Spec.Sha3.bytesAt s₀.mem (SEED s₀) 34

end

structure Pre (s₀ : State) : Prop where
  sp8 : 8 ≤ s₀.sp.toNat
  rd : s₀.rd = [⟨SEED s₀, 34⟩]
  wr : s₀.wr = [polyRegion (A s₀), ⟨S s₀, 2048⟩]
  seed_a : (⟨SEED s₀, 34⟩ : Region).Disjoint (polyRegion (A s₀))
  seed_s : (⟨SEED s₀, 34⟩ : Region).Disjoint ⟨S s₀, 2048⟩
  a_s : (polyRegion (A s₀)).Disjoint ⟨S s₀, 2048⟩
  b_seed : (below s₀ 8).Disjoint ⟨SEED s₀, 34⟩
  b_a : (below s₀ 8).Disjoint (polyRegion (A s₀))
  b_s : (below s₀ 8).Disjoint ⟨S s₀, 2048⟩
  fseed : (pseed s₀).toNat + 34 ≤ 2 ^ 32
  fa : (pa s₀).toNat + 1024 ≤ 2 ^ 32
  fs : (pscr s₀).toNat + 2048 ≤ 2 ^ 32

/-- What every phase after the setup keeps: the pointers in `r4`–`r6`, our
caller's registers in `scratch`, and the seed. -/
structure SEnv (s₀ : State) (s : State) : Prop where
  r4 : s.gpr .r4 = pseed s₀
  r5 : s.gpr .r5 = pa s₀
  r6 : s.gpr .r6 = pscr s₀
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr
  sp : s.sp = s₀.sp
  sav : Saved s.mem (S s₀ + BitVec.ofNat 64 1680) s₀.gpr
  savlr : s.mem.readW (S s₀ + BitVec.ofNat 64 1712) 32 = s₀.gpr .lr
  seed : Spec.Sha3.bytesAt s.mem (SEED s₀) 34 = B s₀

/-! ## Addresses in `scratch` -/

theorem hS {s₀ : State} (hp : Pre s₀) {k : Nat} (hk : k < 2048) :
    State.addr (pscr s₀ + BitVec.ofNat 32 k) = S s₀ + BitVec.ofNat 64 k :=
  addr_add (by have := hp.fs; omega_arith)

theorem sfit {s₀ : State} (_hp : Pre s₀) : (S s₀).toNat + 2048 ≤ 2 ^ 64 := addr_fit _ (by decide)

/-- A part of `scratch`. -/
theorem s_sub {s₀ : State} {o n : Nat} (h : o + n ≤ 2048) :
    Region.Sub ⟨S s₀ + BitVec.ofNat 64 o, n⟩ ⟨S s₀, 2048⟩ := region_sub_off h

/-- Two parts of `scratch`, apart. -/
theorem s_disj {s₀ : State} (hp : Pre s₀) {o₁ n₁ o₂ n₂ : Nat} (h : o₁ + n₁ ≤ o₂ ∨ o₂ + n₂ ≤ o₁)
    (h₁ : o₁ + n₁ ≤ 2048) (h₂ : o₂ + n₂ ≤ 2048) :
    Region.Disjoint ⟨S s₀ + BitVec.ofNat 64 o₁, n₁⟩ ⟨S s₀ + BitVec.ofNat 64 o₂, n₂⟩ :=
  region_disj_off h h₁ h₂ (sfit hp)

theorem s_in {s₀ : State} (hp : Pre s₀) {o n : Nat} (h : o + n ≤ 2048) :
    Covers [⟨S s₀ + BitVec.ofNat 64 o, n⟩] s₀.wr := fun x m ⟨r, hr, hc⟩ => by
  rw [List.mem_singleton] at hr; subst hr
  refine ⟨⟨S s₀, 2048⟩, by rw [hp.wr]; simp, ?_⟩
  simp only [Region.Contains] at hc ⊢
  bv_omega

theorem covers_cons {r : Region} {rs ws : List Region} (h₁ : Covers [r] ws) (h₂ : Covers rs ws) :
    Covers (r :: rs) ws := fun x n ⟨q, hq, hc⟩ => by
  rcases List.mem_cons.mp hq with rfl | hq
  · exact h₁ x n ⟨q, List.mem_singleton_self _, hc⟩
  · exact h₂ x n ⟨q, hq, hc⟩

theorem covers_nil {ws : List Region} : Covers [] ws := fun _ _ ⟨_, h, _⟩ => absurd h List.not_mem_nil

/-! ## `SEnv` through writes in `scratch` below the saved registers, and below the stack pointer -/

theorem SEnv.frame {s₀ s s' : State} (hp : Pre s₀) (h : SEnv s₀ s) {rs : List Region}
    (hf : Frame rs s.mem s'.mem)
    (hrs : ∀ r ∈ rs, (∃ o n, o + n ≤ 1680 ∧ r = ⟨S s₀ + BitVec.ofNat 64 o, n⟩) ∨ r = below s₀ 8)
    (g4 : s'.gpr .r4 = s.gpr .r4) (g5 : s'.gpr .r5 = s.gpr .r5) (g6 : s'.gpr .r6 = s.gpr .r6)
    (rd : s'.rd = s.rd) (wr : s'.wr = s.wr) (sp : s'.sp = s.sp) : SEnv s₀ s' := by
  obtain hsv : ∀ r ∈ rs, (⟨S s₀ + BitVec.ofNat 64 1680, 36⟩ : Region).Disjoint r := by
    intro r hr
    rcases hrs r hr with ⟨o, n, ho, rfl⟩ | rfl
    · exact s_disj hp (by omega_arith) (by omega_arith) (by omega_arith)
    · exact (hp.b_s.sub_right (s_sub (by decide))).symm
  obtain hsd : ∀ r ∈ rs, (⟨SEED s₀, 34⟩ : Region).Disjoint r := by
    intro r hr
    rcases hrs r hr with ⟨o, n, ho, rfl⟩ | rfl
    · exact hp.seed_s.sub_right (s_sub (by omega_arith))
    · exact hp.b_seed.symm
  refine ⟨g4.trans h.r4, g5.trans h.r5, g6.trans h.r6, rd.trans h.rd, wr.trans h.wr, sp.trans h.sp,
    fun i hi => ?_, ?_, ?_⟩
  · rw [hf.readW (r := ⟨S s₀ + BitVec.ofNat 64 1680, 36⟩) ?_ hsv (by decide)]
    · exact h.sav i hi
    · (first | (rw [Offset.add_ofNat_add_ofNat]; exact Offset.contains _ (by omega_arith) (by omega_arith) (by omega_arith)) |
        exact Offset.contains _ (by decide) (by decide) (by decide))
  · rw [hf.readW (r := ⟨S s₀ + BitVec.ofNat 64 1680, 36⟩) ?_ hsv (by decide)]
    · exact h.savlr
    · (first | (rw [Offset.add_ofNat_add_ofNat]; exact Offset.contains _ (by omega_arith) (by omega_arith) (by omega_arith)) |
        exact Offset.contains _ (by decide) (by decide) (by decide))
  · rw [bytesAt_frame hf hsd (by decide)]; exact h.seed

/-! ## The setup -/

/-- After zeroing the first `k` words of the state at `b`. -/
structure ZInv (b : Reg) (s₁ : State) (k : Nat) (s : State) : Prop where
  gpr : s.gpr = s₁.gpr
  rd : s.rd = s₁.rd
  wr : s.wr = s₁.wr
  sp : s.sp = s₁.sp
  frame : Frame [⟨State.addr (s₁.gpr b), 200⟩] s₁.mem s.mem
  zero : ∀ j < k, s.mem.readW (State.addr (s₁.gpr b) + BitVec.ofNat 64 (4 * j)) 32 = 0

theorem zeroWords_ok (b : Reg) {s₁ : State} (h12 : s₁.gpr .r12 = 0) (hfit : (s₁.gpr b).toNat + 200 ≤ 2 ^ 32)
    (hwr : ∀ k < 50, InRegions s₁.wr (State.addr (s₁.gpr b) + BitVec.ofNat 64 (4 * k)) 4) :
    WP isa (.block ((List.range 50).flatMap fun k => [.str .r12 b (4 * k)])) s₁ (ZInv b s₁ 50) := by
  refine wp_range_flatMap (M := isa) (ZInv b s₁) (fun k s hk h => ?_) 50 (Nat.le_refl _) s₁
    ⟨rfl, rfl, rfl, rfl, Frame.refl _ _, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  obtain ea : State.addr (s.gpr b + BitVec.ofNat 32 (4 * k)) = State.addr (s₁.gpr b) + BitVec.ofNat 64 (4 * k) := by
    rw [h.gpr, addr_add (by omega_arith)]
  apply WP.of_runBlock
  rw [runBlock_cons, exec_str (by omega_arith) (by rw [ea, h.wr]; exact hwr k hk), runStep_some, runBlock_nil]
  refine ⟨_, rfl, h.gpr, h.rd, h.wr, h.sp, ?_, fun j hj => ?_⟩
  · rw [ea]
    exact h.frame.writeW (List.mem_singleton_self _) _ (contains_off (by omega_arith) (by omega_arith))
  · show (s.mem.writeW _ _).readW _ _ = _
    rw [ea, h.gpr, h12]
    by_cases e : j = k
    · subst e; exact Mem.readW_writeW_self32 _ _ _
    · rw [Mem.readW_writeW_sep (Offset.sep _ (by omega_arith) (by omega_arith) (by omega_arith)) (by decide)]
      exact h.zero j (by omega_arith)

/-- `zeroStateLoop b`: the 200 bytes of the state at `b` zeroed, nothing
else written, and no register changed but `r0`, `r1` and `r12`. -/
theorem zeroStateLoop_ok {b : Reg} {s : State} (hfit : (s.gpr b).toNat + 200 ≤ 2 ^ 32)
    (hwr : ∀ k < 50, InRegions s.wr (State.addr (s.gpr b) + BitVec.ofNat 64 (4 * k)) 4) :
    WP isa (zeroStateLoop b) s fun t =>
      (∀ r, r ≠ .r0 → r ≠ .r1 → r ≠ .r12 → t.gpr r = s.gpr r) ∧ t.rd = s.rd ∧ t.wr = s.wr ∧ t.sp = s.sp ∧
      Frame [⟨State.addr (s.gpr b), 200⟩] s.mem t.mem ∧
      ∀ j < 50, t.mem.readW (State.addr (s.gpr b) + BitVec.ofNat 64 (4 * j)) 32 = 0 := by
  refine WP.seq ?_
  obtain hmov : WP isa (.block [.mov .r0 (.reg b)]) s fun t => t.gpr = (s.setReg .r0 (s.gpr b)).gpr ∧
      t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr ∧ t.sp = s.sp := by
    run_block []
  refine WP.mono hmov fun t ⟨g, m, rd, wr, sp⟩ => ?_
  obtain e0 : t.gpr .r0 = s.gpr b := by rw [g, RegUpd.gpr_setReg_self]
  refine WP.mono (VG.Arm.ZeroLoop.zeroLoop_ok (z := .r12) (p := .r0) (c := .r1) (w := 5) (n := 10)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by rw [e0]; exact hfit) fun k hk => by rw [e0, wr]; exact hwr k hk)
    fun u ⟨_, ku, rdu, wru, spu, _, fu, zu⟩ => ⟨fun r h0 h1 h12 => ?_, rdu.trans rd, wru.trans wr, spu.trans sp,
      by rw [e0, m] at fu; exact fu, by rw [e0] at zu; exact zu⟩
  rw [ku r h12 h0 h1, g, RegUpd.gpr_setReg_of_ne _ _ h0]

theorem stateAt_zero {m : Mem} {p : Addr} (h : ∀ j < 50, m.readW (p + BitVec.ofNat 64 (4 * j)) 32 = 0) :
    stateAt m p = Spec.Sha3.zero := by
  apply Vector.ext
  intro i hi
  simp only [stateAt, Vector.getElem_ofFn, Spec.Sha3.zero, Vector.getElem_replicate]
  rw [VG.Proof.Sha512.Arm.readW64, show p + BitVec.ofNat 64 (8 * i) + 4 = p + BitVec.ofNat 64 (4 * (2 * i + 1)) by
      rw [show (4 : BitVec 64) = BitVec.ofNat 64 4 from rfl, Offset.add_ofNat_add_ofNat]; congr 2; omega_arith,
    show p + BitVec.ofNat 64 (8 * i) = p + BitVec.ofNat 64 (4 * (2 * i)) by congr 2; omega_arith,
    h _ (by omega_arith), h _ (by omega_arith)]
  rfl

theorem save_ok {s₀ : State} (hp : Pre s₀) : WP isa (.block sampleSave) s₀ (SEnv s₀) := by
  have fs := hp.fs
  obtain wS : ∀ {o n : Nat}, o + n ≤ 2048 → InRegions s₀.wr (S s₀ + BitVec.ofNat 64 o) n := fun h =>
    s_in hp h _ _ ⟨_, List.mem_singleton_self _, Region.contains_self _ _⟩
  rw [sampleSave, WP.block_append_iff]
  refine WP.mono (saveRegs_ok .r2 (off := 1680) (by decide) (fit_le (by decide) fs) fun i hi => by
    rw [add_ofNat_add]; exact wS (by omega_arith)) fun s₁ h₁ => ?_
  obtain g2 : s₁.gpr .r2 = pscr s₀ := by rw [h₁.gpr]
  obtain e1712 : State.addr (s₁.gpr .r2 + BitVec.ofNat 32 1712) = S s₀ + BitVec.ofNat 64 1712 := by
    rw [g2]; exact hS hp (by decide)
  obtain i1712 : InRegions s₁.wr (State.addr (s₁.gpr .r2 + BitVec.ofNat 32 1712)) 4 := by
    rw [e1712, h₁.wr]; exact wS (by decide)
  obtain ho : 1712 < 4096 := by decide
  obtain hm2 : WP isa (.block [.str .lr .r2 1712, .mov .r4 (.reg .r0), .mov .r5 (.reg .r1),
      .mov .r6 (.reg .r2)]) s₁ fun s₂ => s₂.gpr = (((s₁.setReg .r4 (s₁.gpr .r0)).setReg .r5 (s₁.gpr .r1)).setReg .r6
        (s₁.gpr .r2)).gpr ∧ s₂.mem = s₁.mem.writeW (State.addr (s₁.gpr .r2 + BitVec.ofNat 32 1712)) (s₁.gpr .lr) ∧
        s₂.rd = s₁.rd ∧ s₂.wr = s₁.wr ∧ s₂.sp = s₁.sp := by
    run_block [i1712, ho]
  refine WP.mono hm2 fun s₂ ⟨g, m, rd, wr, sp⟩ => ?_
  obtain hsave : ∀ r ∈ [(⟨S s₀ + BitVec.ofNat 64 1680, 32⟩ : Region)], Region.Sub r ⟨S s₀, 2048⟩ := by
    intro r hr; rw [List.mem_singleton] at hr; subst hr; exact s_sub (by decide)
  obtain fr : Frame [⟨S s₀, 2048⟩] s₀.mem s₂.mem := by
    refine (h₁.frame.sub fun r hr => ⟨_, List.mem_singleton_self _, hsave r hr⟩).trans ?_
    rw [m, e1712]
    exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (contains_off (by decide) (by decide))
  refine ⟨?_, ?_, ?_, rd.trans h₁.rd, wr.trans h₁.wr, sp.trans h₁.sp, fun i hi => ?_, ?_, ?_⟩
  · rw [g]; simp [State.setReg, h₁.gpr]
  · rw [g]; simp [State.setReg, h₁.gpr]
  · rw [g]; simp [State.setReg, h₁.gpr]
  · rw [m, e1712, Mem.readW_writeW_sep
        (by rw [Offset.add_ofNat_add_ofNat]; exact Offset.sep _ (by omega_arith) (by omega_arith) (by omega_arith)) (by decide)]
    exact h₁.saved i hi
  · rw [m, e1712, Mem.readW_writeW_self32, h₁.gpr]
  · exact bytesAt_frame fr (fun r hr => by rw [List.mem_singleton] at hr; subst hr; exact hp.seed_s)
      (by decide)

theorem zero_ok {s₀ s : State} (hp : Pre s₀) (h : SEnv s₀ s) :
    WP isa (zeroStateLoop .r6) s fun s' => SEnv s₀ s' ∧ stateAt s'.mem (S s₀) = Spec.Sha3.zero := by
  have fs := hp.fs
  obtain wS : ∀ {o n : Nat}, o + n ≤ 2048 → InRegions s₀.wr (S s₀ + BitVec.ofNat 64 o) n := fun h =>
    s_in hp h _ _ ⟨_, List.mem_singleton_self _, Region.contains_self _ _⟩
  refine WP.mono (zeroStateLoop_ok (b := .r6) (by rw [h.r6]; exact fit_le (by decide) fs)
    fun k hk => by rw [h.r6, h.wr]; exact wS (by omega_arith)) fun s₄ ⟨k4, rd4, wr4, sp4, hf4, hz4⟩ => ?_
  rw [h.r6] at hf4 hz4
  refine ⟨h.frame hp hf4 (fun r hr => ?_) (k4 .r4 (by decide) (by decide) (by decide))
    (k4 .r5 (by decide) (by decide) (by decide)) (k4 .r6 (by decide) (by decide) (by decide)) rd4 wr4 sp4,
    stateAt_zero hz4⟩
  rw [List.mem_singleton] at hr; subst hr
  exact .inl ⟨0, 200, by decide, by rw [add_ofNat_zero]⟩

/-! ## The sponge -/

theorem SEnv.kept {s₀ s s' : State} (hp : Pre s₀) (h : SEnv s₀ s) {rs : List Region} (hk : Kept rs s s')
    (hrs : ∀ r ∈ rs, (∃ o n, o + n ≤ 1680 ∧ r = ⟨S s₀ + BitVec.ofNat 64 o, n⟩) ∨ r = below s₀ 8) :
    SEnv s₀ s' :=
  h.frame hp hk.frame hrs (hk.cs .r4 (by decide) (by decide)) (hk.cs .r5 (by decide) (by decide))
    (hk.cs .r6 (by decide) (by decide)) hk.rd hk.wr hk.sp

theorem regA_S {s₀ : State} (hp : Pre s₀) {k : Nat} (hk : k < 2048) (n : Nat) :
    regA (pscr s₀ + BitVec.ofNat 32 k) n = ⟨S s₀ + BitVec.ofNat 64 k, n⟩ := by
  simp only [regA, hS hp hk]

theorem regA_S0 (s₀ : State) (n : Nat) : regA (pscr s₀) n = ⟨S s₀ + BitVec.ofNat 64 0, n⟩ := by
  simp only [regA, add_ofNat_zero]

theorem fit_add {p : BitVec 32} {k n : Nat} (h : p.toNat + (k + n) ≤ 2 ^ 32) (hk : k < 2 ^ 32) (hn : 0 < n) :
    (p + BitVec.ofNat 32 k).toNat + n ≤ 2 ^ 32 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt (by omega_arith)]; omega_arith

theorem below_eq {s₀ s : State} (h : s.sp = s₀.sp) : below s 8 = below s₀ 8 := by simp only [below, h]

/-- A block that writes none of `r4`–`r11`, and no memory. -/
structure Regs (s s' : State) : Prop where
  cs : ∀ r ∈ preserved, r ≠ .lr → s'.gpr r = s.gpr r
  mem : s'.mem = s.mem
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr
  sp : s'.sp = s.sp

theorem Regs.env {s₀ s s' : State} (h : SEnv s₀ s) (hr : Regs s s') : SEnv s₀ s' := by
  refine ⟨(hr.cs .r4 (by decide) (by decide)).trans h.r4, (hr.cs .r5 (by decide) (by decide)).trans h.r5,
    (hr.cs .r6 (by decide) (by decide)).trans h.r6, hr.rd.trans h.rd, hr.wr.trans h.wr, hr.sp.trans h.sp, ?_, ?_, ?_⟩
  · rw [hr.mem]; exact h.sav
  · rw [hr.mem]; exact h.savlr
  · rw [hr.mem]; exact h.seed

/-- `Regs` of a state that only changes registers other than `r4`–`r11`. -/
theorem regs_cs {s : State} (g : Reg → BitVec 32)
    (h : ∀ r ∈ [Reg.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11], g r = s.gpr r) :
    Regs s { s with gpr := g } :=
  ⟨fun r hr hl => by
    have : r ∈ [Reg.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11] := by
      simp only [preserved, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
      rcases hr with h | h | h | h | h | h | h | h | h <;> simp_all
    exact h r this, rfl, rfl, rfl, rfl⟩

section
variable {s : State} {x4 x6 x0 : BitVec 32}

theorem absorbSeedArgs_ok (h4 : s.gpr .r4 = x4) (h6 : s.gpr .r6 = x6) :
    WP isa (.block absorbSeedArgs) s fun s' => Regs s s' ∧ s'.gpr .r0 = x6 ∧ s'.gpr .r1 = BitVec.ofNat 32 168 ∧
      s'.gpr .r2 = BitVec.ofNat 32 0 ∧ s'.gpr .r3 = x4 ∧ s'.gpr .r12 = BitVec.ofNat 32 34 ∧
      s'.gpr .lr = x6 + BitVec.ofNat 32 200 := by
  run_block [absorbSeedArgs, h4, h6, preserved, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
    implies_true, and_self, and_true]
  refine ⟨regs_cs _ ?_, by simp⟩
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

end

theorem absorb_args {s₀ s₁ : State} (hp : Pre s₀) (h₁ : SEnv s₀ s₁) (g0 : s₁.gpr .r0 = pscr s₀)
    (g1 : s₁.gpr .r1 = BitVec.ofNat 32 168) (g2 : s₁.gpr .r2 = BitVec.ofNat 32 0) (g3 : s₁.gpr .r3 = pseed s₀)
    (g12 : s₁.gpr .r12 = BitVec.ofNat 32 34) (glr : s₁.gpr .lr = pscr s₀ + BitVec.ofNat 32 200) :
    AbsorbArgs s₁ (pscr s₀) (pscr s₀ + BitVec.ofNat 32 200) (pseed s₀) 168 0 34 := by
  have fs := hp.fs
  obtain eb := below_eq (s := s₁) h₁.sp
  obtain hsp8 : 8 ≤ s₁.sp.toNat := by rw [h₁.sp]; exact hp.sp8
  exact {
    r0 := g0, r1 := g1, r2 := g2, r3 := g3, r12 := g12, lr := glr
    hrate := by decide, hpos := by decide, hlen := by decide, sp := hsp8
    fst := fit_le (by decide) fs, fdata := hp.fseed, fscr := fit_add (fit_le (by decide) fs) (by decide) (by decide)
    d_st_scr := by
      rw [regA_S0, regA_S hp (by decide)]; exact s_disj hp (by omega_arith) (by omega_arith) (by omega_arith)
    d_data_st := by rw [regA_S0]; exact hp.seed_s.sub_right (s_sub (by decide))
    d_data_scr := by rw [regA_S hp (by decide)]; exact hp.seed_s.sub_right (s_sub (by decide))
    b_st := by rw [eb, regA_S0]; exact hp.b_s.sub_right (s_sub (by decide))
    b_scr := by rw [eb, regA_S hp (by decide)]; exact hp.b_s.sub_right (s_sub (by decide))
    b_data := by rw [eb]; exact hp.b_seed
    cw := by
      rw [regA_S0, regA_S hp (by decide), h₁.wr]
      exact covers_cons (s_in hp (by decide)) (covers_cons (s_in hp (by decide)) covers_nil)
    cr := fun x n ⟨r, hr, hc⟩ => by
      rw [List.mem_singleton] at hr; subst hr
      exact ⟨_, by rw [h₁.rd, hp.rd]; exact List.mem_append_left _ (List.mem_singleton_self _), hc⟩ }

theorem absorb_phase {s₀ s : State} (hp : Pre s₀) (h : SEnv s₀ s) (hz : stateAt s.mem (S s₀) = Spec.Sha3.zero) :
    WP isa (.seq (.block absorbSeedArgs) absorbCall) s fun s' =>
      SEnv s₀ s' ∧ Repr s'.mem (S s₀) 168 (B s₀) ∧ (s'.gpr .r0).toNat = 34 := by
  refine WP.seq (WP.mono (absorbSeedArgs_ok h.r4 h.r6) fun s₁ ⟨hr, g0, g1, g2, g3, g12, glr⟩ => ?_)
  obtain h₁ := hr.env h
  refine absorb_ok (absorb_args hp h₁ g0 g1 g2 g3 g12 glr) fun s' hk hrep hr0 => ⟨?_, ?_, ?_⟩
  · refine h₁.kept hp hk fun r hr => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact .inl ⟨0, 200, by decide, regA_S0 _ _⟩
    · exact .inl ⟨200, 640, by decide, regA_S hp (by decide) _⟩
    · exact .inr (below_eq h₁.sp)
  · have := hrep [] (VG.Proof.MlKem.repr_nil (by rw [hr.mem]; exact hz)) (by decide)
    rwa [List.nil_append, show Spec.Sha3.bytesAt _ _ 34 = B s₀ from h₁.seed] at this
  · rw [hr0]

section
variable {s : State} {x6 x0 : BitVec 32}

theorem padArgs_ok (h0 : s.gpr .r0 = x0) (h6 : s.gpr .r6 = x6) :
    WP isa (.block padArgs) s fun s' => Regs s s' ∧ s'.gpr .r0 = x6 ∧ s'.gpr .r1 = BitVec.ofNat 32 168 ∧
      s'.gpr .r2 = x0 ∧ s'.gpr .r3 = BitVec.ofNat 32 0x1f ∧ s'.gpr .lr = x6 + BitVec.ofNat 32 200 := by
  run_block [padArgs, h0, h6, and_self, and_true]
  refine ⟨regs_cs _ ?_, by simp⟩
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem squeezeArgs_ok {len : Nat} (he : encodable (BitVec.ofNat 32 len) = true) (h6 : s.gpr .r6 = x6) :
    WP isa (.block (squeezeArgs len)) s fun s' => Regs s s' ∧ s'.gpr .r0 = x6 ∧ s'.gpr .r1 = BitVec.ofNat 32 168 ∧
      s'.gpr .r2 = BitVec.ofNat 32 0 ∧ s'.gpr .r3 = x6 + BitVec.ofNat 32 840 ∧
      s'.gpr .r12 = BitVec.ofNat 32 len ∧ s'.gpr .lr = x6 + BitVec.ofNat 32 200 := by
  run_block [squeezeArgs, he, h6, and_self, and_true]
  refine ⟨regs_cs _ ?_, by simp⟩
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

end

theorem pad_args {s₀ s₁ : State} (hp : Pre s₀) (h₁ : SEnv s₀ s₁) (g0 : s₁.gpr .r0 = pscr s₀)
    (g1 : s₁.gpr .r1 = BitVec.ofNat 32 168) (g2 : s₁.gpr .r2 = BitVec.ofNat 32 34)
    (g3 : s₁.gpr .r3 = BitVec.ofNat 32 0x1f) (glr : s₁.gpr .lr = pscr s₀ + BitVec.ofNat 32 200) :
    PadArgs s₁ (pscr s₀) (pscr s₀ + BitVec.ofNat 32 200) 168 34 (BitVec.ofNat 32 0x1f) := by
  have fs := hp.fs
  obtain eb := below_eq (s := s₁) h₁.sp
  obtain hsp8 : 8 ≤ s₁.sp.toNat := by rw [h₁.sp]; exact hp.sp8
  exact {
    r0 := g0, r1 := g1, r2 := g2, r3 := g3, lr := glr
    hrate := by decide, hpos := by decide, sp := hsp8
    fst := fit_le (by decide) fs, fscr := fit_add (fit_le (by decide) fs) (by decide) (by decide)
    d_st_scr := by
      rw [regA_S0, regA_S hp (by decide)]; exact s_disj hp (by omega_arith) (by omega_arith) (by omega_arith)
    b_st := by rw [eb, regA_S0]; exact hp.b_s.sub_right (s_sub (by decide))
    b_scr := by rw [eb, regA_S hp (by decide)]; exact hp.b_s.sub_right (s_sub (by decide))
    cw := by
      rw [regA_S0, regA_S hp (by decide), h₁.wr]
      exact covers_cons (s_in hp (by decide)) (covers_cons (s_in hp (by decide)) covers_nil) }

theorem pad_phase {s₀ s : State} (hp : Pre s₀) (h : SEnv s₀ s) (hr : Repr s.mem (S s₀) 168 (B s₀))
    (h0 : (s.gpr .r0).toNat = 34) :
    WP isa (.seq (.block padArgs) padCall) s fun s' =>
      SEnv s₀ s' ∧ stateAt s'.mem (S s₀) = VG.Proof.MlKem.padded 168 Spec.Sha3.shakeSuffix (B s₀) := by
  obtain e0 : s.gpr .r0 = BitVec.ofNat 32 34 := BitVec.eq_of_toNat_eq (by rw [h0]; rfl)
  refine WP.seq (WP.mono (padArgs_ok e0 h.r6) fun s₁ ⟨hR, g0, g1, g2, g3, glr⟩ => ?_)
  obtain h₁ := hR.env h
  refine pad_ok (pad_args hp h₁ g0 g1 g2 g3 glr) fun s' hk hpad => ⟨?_, ?_⟩
  · refine h₁.kept hp hk fun r hr => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact .inl ⟨0, 200, by decide, regA_S0 _ _⟩
    · exact .inl ⟨200, 640, by decide, regA_S hp (by decide) _⟩
    · exact .inr (below_eq h₁.sp)
  · have := hpad (B s₀) (by rw [hR.mem]; exact hr) (by simp [B, bytesAt_length])
    rw [this]
    exact congrArg (fun x => Spec.Sha3.absorb 168 (Spec.Sha3.pad 168 x (B s₀))) VG.Proof.MlKem.shakeSuffix32

theorem squeeze_args {s₀ s₁ : State} (hp : Pre s₀) {len : Nat} (hl : 0 < len ∧ len ≤ 840) (h₁ : SEnv s₀ s₁)
    (g0 : s₁.gpr .r0 = pscr s₀)
    (g1 : s₁.gpr .r1 = BitVec.ofNat 32 168) (g2 : s₁.gpr .r2 = BitVec.ofNat 32 0)
    (g3 : s₁.gpr .r3 = pscr s₀ + BitVec.ofNat 32 840) (g12 : s₁.gpr .r12 = BitVec.ofNat 32 len)
    (glr : s₁.gpr .lr = pscr s₀ + BitVec.ofNat 32 200) :
    SqueezeArgs s₁ (pscr s₀) (pscr s₀ + BitVec.ofNat 32 200) (pscr s₀ + BitVec.ofNat 32 840) 168 0 len := by
  obtain ⟨hl0, hl⟩ := hl
  have fs := hp.fs
  obtain eb := below_eq (s := s₁) h₁.sp
  obtain hsp8 : 8 ≤ s₁.sp.toNat := by rw [h₁.sp]; exact hp.sp8
  exact {
    r0 := g0, r1 := g1, r2 := g2, r3 := g3, r12 := g12, lr := glr
    hrate := by decide, hpos := by decide, hlen := by omega_using [hl], sp := hsp8
    fst := fit_le (by decide) fs, fscr := fit_add (fit_le (by decide) fs) (by decide) (by decide)
    fout := fit_add (fit_le (by omega_using [hl]) fs) (by decide) hl0
    d_st_out := by
      rw [regA_S0, regA_S hp (by decide)]; exact s_disj hp (by omega_arith) (by omega_arith) (by omega_arith)
    d_st_scr := by
      rw [regA_S0, regA_S hp (by decide)]; exact s_disj hp (by omega_arith) (by omega_arith) (by omega_arith)
    d_out_scr := by
      rw [regA_S hp (by decide), regA_S hp (by decide)]; exact s_disj hp (by omega_arith) (by omega_arith) (by omega_arith)
    b_st := by rw [eb, regA_S0]; exact hp.b_s.sub_right (s_sub (by decide))
    b_out := by rw [eb, regA_S hp (by decide)]; exact hp.b_s.sub_right (s_sub (by omega_using [hl]))
    b_scr := by rw [eb, regA_S hp (by decide)]; exact hp.b_s.sub_right (s_sub (by decide))
    cw := by
      rw [regA_S0, regA_S hp (by decide), regA_S hp (by decide), h₁.wr]
      exact covers_cons (s_in hp (by decide)) (covers_cons (s_in hp (by omega_using [hl]))
        (covers_cons (s_in hp (by decide)) covers_nil)) }

theorem squeeze_phase {s₀ s : State} (hp : Pre s₀) {len : Nat} (hl : 0 < len ∧ len ≤ 840)
    (he : encodable (BitVec.ofNat 32 len) = true) (h : SEnv s₀ s)
    (hst : stateAt s.mem (S s₀) = VG.Proof.MlKem.padded 168 Spec.Sha3.shakeSuffix (B s₀)) :
    WP isa (.seq (.block (squeezeArgs len)) squeezeCall) s fun s' =>
      SEnv s₀ s' ∧ Spec.Sha3.bytesAt s'.mem (S s₀ + BitVec.ofNat 64 840) len = xof (B s₀) len := by
  refine WP.seq (WP.mono (squeezeArgs_ok he h.r6) fun s₁ ⟨hR, g0, g1, g2, g3, g12, glr⟩ => ?_)
  obtain h₁ := hR.env h
  refine squeeze_ok (squeeze_args hp hl h₁ g0 g1 g2 g3 g12 glr) fun s' hk hout _ _ => ⟨?_, ?_⟩
  · refine h₁.kept hp hk fun r hr => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact .inl ⟨0, 200, by decide, regA_S0 _ _⟩
    · exact .inl ⟨840, len, by omega_using [hl], regA_S hp (by decide) _⟩
    · exact .inl ⟨200, 640, by decide, regA_S hp (by decide) _⟩
    · exact .inr (below_eq h₁.sp)
  · rw [← hS hp (by decide), hout, hR.mem, show State.addr (pscr s₀) = S s₀ from rfl, hst,
      VG.Proof.MlKem.xof_eq]

/-! ## The loop of Algorithm 7 -/

/-- A candidate `d` accepted into `a` if `d < q` and there are fewer than
256 coefficients. -/
def accD (a : List Zq) (d : Nat) : List Zq := if d < q ∧ a.length < 256 then a ++ [ofNat d] else a

theorem stepCap_eq {a : List Zq} (ha : a.length ≤ 256) (c₀ c₁ c₂ : Byte) :
    sampleStepCap a c₀ c₁ c₂ =
      accD (accD a (c₀.toNat + 256 * (c₁.toNat % 16))) (c₁.toNat / 16 + 16 * c₂.toNat) := by
  unfold sampleStepCap sampleStep
  rw [n_eq]
  by_cases h : a.length = 256
  · rw [ite_eq_left h]
    obtain e : ∀ d, accD a d = a := fun d => by unfold accD; rw [ite_eq_right (by omega_arith)]
    rw [e, e]
  · rw [ite_eq_right h]
    obtain hl : a.length < 256 := by omega_arith
    obtain e1 : accD a (c₀.toNat + 256 * (c₁.toNat % 16)) = (if c₀.toNat + 256 * (c₁.toNat % 16) < q then
        a ++ [ofNat (c₀.toNat + 256 * (c₁.toNat % 16))] else a) := by
      unfold accD; simp only [hl, and_true]
    rw [e1]; rfl

/-- The loop's state, with the coefficients `L` sampled so far. -/
structure LS (N : Nat) (s₀ : State) (L : List Zq) (s : State) : Prop where
  hN : N ≤ 280
  env : SEnv s₀ s
  buf : Spec.Sha3.bytesAt s.mem (S s₀ + BitVec.ofNat 64 840) (3 * N) = xof (B s₀) (3 * N)
  r1 : s.gpr .r1 = pa s₀ + BitVec.ofNat 32 (4 * L.length)
  r2 : s.gpr .r2 = BitVec.ofNat 32 L.length
  len : L.length ≤ 256
  coeff : ∀ k < L.length, coeffAt s.mem (A s₀) k = BitVec.ofNat 32 (L.getD k 0).val

/-- `Z` of the test of a candidate `d`, with `j` coefficients. -/
def accZ (d j : BitVec 32) : Bool := ((d - 3328 - 1) >>> 31 &&& (j - 256) >>> 31) - 0 == 0

theorem accZ_eq {d j : BitVec 32} (hd : d.toNat < 4096) (hj : j.toNat ≤ 256) :
    accZ d j = !decide (d.toNat < 3329 ∧ j.toNat < 256) := by
  unfold accZ
  by_cases h1 : d.toNat < 3329 <;> by_cases h2 : j.toNat < 256
  · have e1 : (d - 3328 - 1) >>> 31 = 1 := by bv_omega
    obtain e2 : (j - 256) >>> 31 = 1 := by bv_omega
    rw [e1, e2]; simp [h1, h2]
  · have e2 : (j - 256) >>> 31 = 0 := by bv_omega
    rw [e2]; simp [h1, h2]
  · have e1 : (d - 3328 - 1) >>> 31 = 0 := by bv_omega
    rw [e1]; simp [h1, h2]
  · have e1 : (d - 3328 - 1) >>> 31 = 0 := by bv_omega
    rw [e1]; simp [h1, h2]

/-- What a block of the loop keeps. -/
structure Keep (s s' : State) : Prop where
  r4 : s'.gpr .r4 = s.gpr .r4
  r5 : s'.gpr .r5 = s.gpr .r5
  r6 : s'.gpr .r6 = s.gpr .r6
  mem : s'.mem = s.mem
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr
  sp : s'.sp = s.sp

theorem keep_iff {s s' : State} : Keep s s' ↔ s'.gpr .r4 = s.gpr .r4 ∧ s'.gpr .r5 = s.gpr .r5 ∧
    s'.gpr .r6 = s.gpr .r6 ∧ s'.mem = s.mem ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧ s'.sp = s.sp :=
  ⟨fun h => ⟨h.r4, h.r5, h.r6, h.mem, h.rd, h.wr, h.sp⟩, fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
    h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩⟩

theorem Keep.env {s₀ s s' : State} (h : SEnv s₀ s) (hk : Keep s s') : SEnv s₀ s' := by
  refine ⟨hk.r4.trans h.r4, hk.r5.trans h.r5, hk.r6.trans h.r6, hk.rd.trans h.rd, hk.wr.trans h.wr,
    hk.sp.trans h.sp, ?_, ?_, ?_⟩
  · rw [hk.mem]; exact h.sav
  · rw [hk.mem]; exact h.savlr
  · rw [hk.mem]; exact h.seed

theorem LS.keep {N : Nat} {s₀ s s' : State} {L : List Zq} (h : LS N s₀ L s) (hk : Keep s s')
    (h1 : s'.gpr .r1 = s.gpr .r1) (h2 : s'.gpr .r2 = s.gpr .r2) : LS N s₀ L s' :=
  ⟨h.hN, hk.env h.env, hk.mem ▸ h.buf, h1.trans h.r1, h2.trans h.r2, h.len, fun k hk' => hk.mem ▸ h.coeff k hk'⟩

/-- The first candidate of a chunk. -/
def cand1 (b₀ b₁ : Byte) : BitVec 32 := b₀.setWidth 32 + (b₁.setWidth 32 <<< 28) >>> 20

/-- The second candidate of a chunk. -/
def cand2 (b₁ b₂ : Byte) : BitVec 32 := b₁.setWidth 32 >>> 4 + b₂.setWidth 32 <<< 4

theorem cand1_toNat (b₀ b₁ : Byte) : (cand1 b₀ b₁).toNat = b₀.toNat + 256 * (b₁.toNat % 16) := by
  have := b₀.isLt; have := b₁.isLt
  unfold cand1
  rw [BitVec.toNat_add, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, setWidth32_toNat, setWidth32_toNat,
    Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  omega_arith

theorem cand2_toNat (b₁ b₂ : Byte) : (cand2 b₁ b₂).toNat = b₁.toNat / 16 + 16 * b₂.toNat := by
  have := b₁.isLt; have := b₂.isLt
  unfold cand2
  rw [BitVec.toNat_add, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, setWidth32_toNat, setWidth32_toNat,
    Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  omega_arith

section
variable {s : State} {x j c d : BitVec 32}

theorem blk1_ok (h0 : s.gpr .r0 = x) (h2 : s.gpr .r2 = j)
    (i0 : InRegions (s.rd ++ s.wr) (State.addr (x + BitVec.ofNat 32 0)) 1)
    (i1 : InRegions (s.rd ++ s.wr) (State.addr (x + BitVec.ofNat 32 1)) 1)
    (i2 : InRegions (s.rd ++ s.wr) (State.addr (x + BitVec.ofNat 32 2)) 1) :
    WP isa (.block (candidates ++ acceptTest .r10)) s fun s' =>
      s'.gpr .r10 = cand1 (s.mem (State.addr (x + BitVec.ofNat 32 0))) (s.mem (State.addr (x + BitVec.ofNat 32 1))) ∧
      s'.gpr .lr = cand2 (s.mem (State.addr (x + BitVec.ofNat 32 1))) (s.mem (State.addr (x + BitVec.ofNat 32 2))) ∧
      s'.z = accZ (cand1 (s.mem (State.addr (x + BitVec.ofNat 32 0))) (s.mem (State.addr (x + BitVec.ofNat 32 1)))) j ∧
      s'.gpr .r0 = x ∧ s'.gpr .r1 = s.gpr .r1 ∧ s'.gpr .r2 = j ∧ s'.gpr .r3 = s.gpr .r3 ∧ Keep s s' := by
  run_block [candidates, acceptTest, cand1, cand2, accZ, h0, h2, i0, i1, i2, keep_iff, and_self, and_true]

theorem blk2_ok (h2 : s.gpr .r2 = j) (h11 : s.gpr .lr = d) :
    WP isa (.block (acceptTest .lr)) s fun s' =>
      s'.z = accZ d j ∧ s'.gpr .r0 = s.gpr .r0 ∧ s'.gpr .r1 = s.gpr .r1 ∧ s'.gpr .r2 = j ∧
      s'.gpr .r3 = s.gpr .r3 ∧ s'.gpr .lr = d ∧ Keep s s' := by
  run_block [acceptTest, accZ, h2, h11, keep_iff, and_self, and_true]

theorem tail_ok (h0 : s.gpr .r0 = x) (h3 : s.gpr .r3 = c) :
    WP isa (.block [.dp .add .r0 .r0 (.imm 3), .subs .r3 .r3 (.imm 1)]) s fun s' =>
      s'.gpr .r0 = x + 3 ∧ s'.gpr .r3 = c - 1 ∧ s'.z = (c - 1 == 0) ∧ s'.gpr .r1 = s.gpr .r1 ∧
      s'.gpr .r2 = s.gpr .r2 ∧ Keep s s' := by
  run_block [h0, h3, keep_iff, and_self, and_true]

end

/-! ## Accepting a candidate -/

theorem SEnv.frameA {s₀ s s' : State} (hp : Pre s₀) (h : SEnv s₀ s) (hf : Frame [polyRegion (A s₀)] s.mem s'.mem)
    (g4 : s'.gpr .r4 = s.gpr .r4) (g5 : s'.gpr .r5 = s.gpr .r5) (g6 : s'.gpr .r6 = s.gpr .r6)
    (rd : s'.rd = s.rd) (wr : s'.wr = s.wr) (sp : s'.sp = s.sp) : SEnv s₀ s' := by
  obtain hsv : ∀ r ∈ [polyRegion (A s₀)], (⟨S s₀ + BitVec.ofNat 64 1680, 36⟩ : Region).Disjoint r := by
    intro r hr; rw [List.mem_singleton] at hr; subst hr
    exact (hp.a_s.sub_right (s_sub (by decide))).symm
  refine ⟨g4.trans h.r4, g5.trans h.r5, g6.trans h.r6, rd.trans h.rd, wr.trans h.wr, sp.trans h.sp,
    fun i hi => ?_, ?_, ?_⟩
  · rw [hf.readW (r := ⟨S s₀ + BitVec.ofNat 64 1680, 36⟩) ?_ hsv (by decide)]
    · exact h.sav i hi
    · (first | (rw [Offset.add_ofNat_add_ofNat]; exact Offset.contains _ (by omega_arith) (by omega_arith) (by omega_arith)) |
        exact Offset.contains _ (by decide) (by decide) (by decide))
  · rw [hf.readW (r := ⟨S s₀ + BitVec.ofNat 64 1680, 36⟩) ?_ hsv (by decide)]
    · exact h.savlr
    · (first | (rw [Offset.add_ofNat_add_ofNat]; exact Offset.contains _ (by omega_arith) (by omega_arith) (by omega_arith)) |
        exact Offset.contains _ (by decide) (by decide) (by decide))
  · rw [bytesAt_frame hf (fun r hr => by rw [List.mem_singleton] at hr; subst hr; exact hp.seed_a)
      (by decide)]
    exact h.seed

theorem getD_append_single {L : List Zq} {x : Zq} {k : Nat} (hk : k < L.length + 1) :
    (L ++ [x]).getD k 0 = if k < L.length then L.getD k 0 else x := by
  split
  · rename_i h
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left h, ← List.getD_eq_getElem?_getD]
  · rename_i h
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega_arith), show k - L.length = 0 by omega_arith]; rfl

theorem accept_ok {N : Nat} {s₀ s : State} (hp : Pre s₀) {L : List Zq} (h : LS N s₀ L s) {d : Reg} {v : BitVec 32} (hv : s.gpr d = v) (hv4 : v.toNat < 4096) (hz : s.z = accZ v (s.gpr .r2)) :
    WP isa (accept d) s fun s' => LS N s₀ (accD L v.toNat) s' ∧ ∀ r, r ≠ .r1 → r ≠ .r2 → s'.gpr r = s.gpr r := by
  have hl := h.len
  obtain hj : (s.gpr .r2).toNat = L.length := by rw [h.r2]; exact toNat_ofNat32 (by omega_arith)
  rw [accZ_eq hv4 (by omega_arith), hj] at hz
  refine WP.ite s.z rfl (fun e => ?_) (fun e => ?_)
  · -- rejected
    obtain hn : ¬ (v.toNat < 3329 ∧ L.length < 256) := by
      rw [e] at hz; intro hc; simp [hc] at hz
    obtain ea : accD L v.toNat = L := by unfold accD; rw [ite_eq_right (show ¬ (v.toNat < q ∧ L.length < 256) from hn)]
    rw [ea]
    exact WP.block_nil ⟨h, fun _ _ _ => rfl⟩
  · -- accepted
    obtain hy : v.toNat < 3329 ∧ L.length < 256 := by
      rw [e] at hz; simpa using hz
    obtain ea : accD L v.toNat = L ++ [ofNat v.toNat] := by
      unfold accD; rw [ite_eq_left (show v.toNat < q ∧ L.length < 256 from hy)]
    rw [ea]
    have fa := hp.fa
    obtain eA : State.addr (s.gpr .r1 + BitVec.ofNat 32 0) = coeffAddr (A s₀) L.length := by
      rw [h.r1]; exact addr_coeff fa (by omega_arith) (by omega_arith)
    obtain cA := coeff_contains (A s₀) (i := L.length) (by rw [n_eq]; omega_arith)
    obtain iA : InRegions s.wr (State.addr (s.gpr .r1 + BitVec.ofNat 32 0)) 4 := by
      rw [eA, h.env.wr, hp.wr]; exact inRegions_of (by simp) cA
    obtain ho : (0 : Nat) < 4096 := by decide
    obtain hblk : WP isa (.block [.str d .r1 0, .dp .add .r1 .r1 (.imm 4), .dp .add .r2 .r2 (.imm 1)]) s
        fun s' => s'.mem = s.mem.writeW (State.addr (s.gpr .r1 + BitVec.ofNat 32 0)) v ∧
          s'.gpr .r1 = s.gpr .r1 + 4 ∧ s'.gpr .r2 = s.gpr .r2 + 1 ∧
          (∀ r, r ≠ .r1 → r ≠ .r2 → s'.gpr r = s.gpr r) ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧ s'.sp = s.sp := by
      run_block [iA, ho, hv, and_self, and_true]
      exact ⟨trivial, trivial, trivial, fun r h1 h2 => by simp [h1, h2]⟩
    have hN := h.hN
    refine WP.mono hblk fun s' ⟨m, r1, r2, rr, rd, wr, sp⟩ => ⟨⟨hN, ?_, ?_, ?_, ?_, ?_, ?_⟩, rr⟩
    · refine h.env.frameA hp (by rw [m, eA]; exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ cA)
        (rr _ (by decide) (by decide)) (rr _ (by decide) (by decide)) (rr _ (by decide) (by decide)) rd wr sp
    · rw [m, eA, bytesAt_writeW_sep _ _ _ (fun x h₁ h₂ => ?_) (by omega_using [hN])]
      · exact h.buf
      · exact hp.a_s _ (cA.byte h₂) (s_sub (s₀ := s₀) (o := 840) (n := 3 * N) (by omega_using [hN]) _
          (by simp only [Region.Contains]; omega_arith))
    · rw [r1, h.r1, List.length_append, List.length_singleton]; exact ptr_succ _ 4 _
    · rw [r2, h.r2, List.length_append, List.length_singleton, BitVec.ofNat_add]; rfl
    · simp only [List.length_append, List.length_singleton]; omega_arith
    · intro k hk
      simp only [List.length_append, List.length_singleton] at hk
      rw [m, eA, coeffAt_writeW _ _ (by rw [n_eq]; omega_arith) (by rw [n_eq]; omega_arith), getD_append_single hk]
      by_cases e' : L.length = k
      · subst e'
        rw [ite_eq_left rfl, ite_eq_right (Nat.lt_irrefl _)]
        exact BitVec.eq_of_toNat_eq (by
          rw [BitVec.toNat_ofNat, ofNat_of_lt (show v.toNat < q from hy.1), Nat.mod_eq_of_lt v.isLt])
      · rw [ite_eq_right e', ite_eq_left (by omega_arith)]
        exact h.coeff k (by omega_arith)

/-! ## An iteration -/

/-- The coefficients sampled from the first `t` chunks. -/
abbrev Ls (s₀ : State) (t : Nat) : List Zq := sampleAfter [] (VG.Proof.MlKem.xofByte (B s₀)) t

/-- After `t` iterations. -/
structure Inv (N : Nat) (s₀ : State) (t : Nat) (s : State) : Prop where
  ls : LS N s₀ (Ls s₀ t) s
  r0 : s.gpr .r0 = pscr s₀ + BitVec.ofNat 32 (840 + 3 * t)
  r3 : s.gpr .r3 = BitVec.ofNat 32 (1 * (N - t))

theorem buf_byte {N : Nat} {s₀ s : State} (hp : Pre s₀) {L : List Zq} (h : LS N s₀ L s) {t k : Nat} (ht : t < N)
    (hk : k < 3) :
    State.addr (pscr s₀ + BitVec.ofNat 32 (840 + 3 * t) + BitVec.ofNat 32 k) =
      S s₀ + BitVec.ofNat 64 840 + BitVec.ofNat 64 (3 * t + k) ∧
    InRegions (s.rd ++ s.wr) (S s₀ + BitVec.ofNat 64 840 + BitVec.ofNat 64 (3 * t + k)) 1 ∧
    s.mem (S s₀ + BitVec.ofNat 64 840 + BitVec.ofNat 64 (3 * t + k)) =
      VG.Proof.MlKem.xofByte (B s₀) (3 * t + k) := by
  have fs := hp.fs
  have hN := h.hN
  refine ⟨?_, ?_, ?_⟩
  · rw [ptr_add_add32, hS hp (by omega_arith), add_ofNat_add, Nat.add_assoc]
  · rw [h.env.rd, h.env.wr, add_ofNat_add]
    exact inRegions_of (R := ⟨S s₀, 2048⟩) (List.mem_append_right _ (by rw [hp.wr]; simp))
      (contains_off (by omega_arith) (by omega_arith))
  · rw [← bytesAt_getD s.mem (S s₀ + BitVec.ofNat 64 840) (show 3 * t + k < 3 * N by omega_arith), h.buf,
      VG.Proof.MlKem.xof_getD _ (by omega_arith)]

theorem cand1_lt (b₀ b₁ : Byte) : (cand1 b₀ b₁).toNat < 4096 := by
  rw [cand1_toNat]; have := b₀.isLt; have := b₁.isLt; omega_arith

theorem cand2_lt (b₁ b₂ : Byte) : (cand2 b₁ b₂).toNat < 4096 := by
  rw [cand2_toNat]; have := b₁.isLt; have := b₂.isLt; omega_arith

theorem Ls_succ (s₀ : State) (t : Nat) (hl : (Ls s₀ t).length ≤ 256) :
    Ls s₀ (t + 1) = accD (accD (Ls s₀ t)
      (cand1 (VG.Proof.MlKem.xofByte (B s₀) (3 * t)) (VG.Proof.MlKem.xofByte (B s₀) (3 * t + 1))).toNat)
      (cand2 (VG.Proof.MlKem.xofByte (B s₀) (3 * t + 1)) (VG.Proof.MlKem.xofByte (B s₀) (3 * t + 2))).toNat := by
  rw [Ls, sampleAfter_succ, stepCap_eq hl, cand1_toNat, cand2_toNat]

/-- The candidates of chunk `t`. -/
abbrev D1 (s₀ : State) (t : Nat) : BitVec 32 :=
  cand1 (VG.Proof.MlKem.xofByte (B s₀) (3 * t)) (VG.Proof.MlKem.xofByte (B s₀) (3 * t + 1))
abbrev D2 (s₀ : State) (t : Nat) : BitVec 32 :=
  cand2 (VG.Proof.MlKem.xofByte (B s₀) (3 * t + 1)) (VG.Proof.MlKem.xofByte (B s₀) (3 * t + 2))

/-- After the candidates of chunk `t` and the test of the first. -/
structure P1 (N : Nat) (s₀ : State) (t : Nat) (s : State) : Prop where
  ls : LS N s₀ (Ls s₀ t) s
  r0 : s.gpr .r0 = pscr s₀ + BitVec.ofNat 32 (840 + 3 * t)
  r3 : s.gpr .r3 = BitVec.ofNat 32 (1 * (N - t))
  r10 : s.gpr .r10 = D1 s₀ t
  lr : s.gpr .lr = D2 s₀ t
  z : s.z = accZ (D1 s₀ t) (BitVec.ofNat 32 (Ls s₀ t).length)

/-- After the first candidate. -/
structure P2 (N : Nat) (s₀ : State) (t : Nat) (s : State) : Prop where
  ls : LS N s₀ (accD (Ls s₀ t) (D1 s₀ t).toNat) s
  r0 : s.gpr .r0 = pscr s₀ + BitVec.ofNat 32 (840 + 3 * t)
  r3 : s.gpr .r3 = BitVec.ofNat 32 (1 * (N - t))
  lr : s.gpr .lr = D2 s₀ t

/-- After the test of the second candidate. -/
structure P3 (N : Nat) (s₀ : State) (t : Nat) (s : State) : Prop where
  p2 : P2 N s₀ t s
  z : s.z = accZ (D2 s₀ t) (BitVec.ofNat 32 (accD (Ls s₀ t) (D1 s₀ t).toNat).length)

/-- After the second candidate. -/
structure P4 (N : Nat) (s₀ : State) (t : Nat) (s : State) : Prop where
  ls : LS N s₀ (Ls s₀ (t + 1)) s
  r0 : s.gpr .r0 = pscr s₀ + BitVec.ofNat 32 (840 + 3 * t)
  r3 : s.gpr .r3 = BitVec.ofNat 32 (1 * (N - t))

theorem piece1 {N : Nat} {s₀ s : State} (hp : Pre s₀) {t : Nat} (ht : t < N) (h : Inv N s₀ t s) :
    WP isa (.block (candidates ++ acceptTest .r10)) s (P1 N s₀ t) := by
  obtain ⟨e0, i0, v0⟩ := buf_byte hp h.ls ht (k := 0) (by decide)
  obtain ⟨e1, i1, v1⟩ := buf_byte hp h.ls ht (k := 1) (by decide)
  obtain ⟨e2, i2, v2⟩ := buf_byte hp h.ls ht (k := 2) (by decide)
  rw [Nat.add_zero] at v0 e0
  refine WP.mono (blk1_ok h.r0 h.ls.r2 (by rw [e0]; exact i0) (by rw [e1]; exact i1)
    (by rw [e2]; exact i2)) fun s₁ ⟨r10, lr, z1, r0, r1, r2, r3, k1⟩ => ?_
  simp only [e0, e1, e2, v0, v1, v2] at r10 lr z1
  exact ⟨h.ls.keep k1 r1 (r2.trans h.ls.r2.symm), r0, r3.trans h.r3, r10, lr, z1⟩

theorem piece2 {N : Nat} {s₀ s : State} (hp : Pre s₀) {t : Nat} (h : P1 N s₀ t s) :
    WP isa (accept .r10) s (P2 N s₀ t) :=
  WP.mono (accept_ok hp h.ls (d := .r10) h.r10 (cand1_lt _ _) (by rw [h.z, h.ls.r2]))
    fun _ ⟨ls, rr⟩ => ⟨ls, (rr .r0 (by decide) (by decide)).trans h.r0, (rr .r3 (by decide) (by decide)).trans h.r3,
      (rr .lr (by decide) (by decide)).trans h.lr⟩

theorem piece3 {N : Nat} {s₀ s : State} {t : Nat} (h : P2 N s₀ t s) :
    WP isa (.block (acceptTest .lr)) s (P3 N s₀ t) :=
  WP.mono (blk2_ok h.ls.r2 h.lr) fun _ ⟨z, r0, r1, r2, r3, lr, k⟩ =>
    ⟨⟨h.ls.keep k r1 (r2.trans h.ls.r2.symm), r0.trans h.r0, r3.trans h.r3, lr⟩, z⟩

theorem piece4 {N : Nat} {s₀ s : State} (hp : Pre s₀) {t : Nat} (h : P3 N s₀ t s) :
    WP isa (accept .lr) s (P4 N s₀ t) :=
  WP.mono (accept_ok hp h.p2.ls (d := .lr) h.p2.lr (cand2_lt _ _) (by rw [h.z, h.p2.ls.r2]))
    fun _ ⟨ls, rr⟩ => ⟨by rw [Ls_succ s₀ t (sampleAfter_length_le (by simp) _ t)]; exact ls,
      (rr .r0 (by decide) (by decide)).trans h.p2.r0, (rr .r3 (by decide) (by decide)).trans h.p2.r3⟩

theorem piece5 {N : Nat} {s₀ s : State} {t : Nat} (ht : t < N) (h : P4 N s₀ t s) :
    WP isa (.block [.dp .add .r0 .r0 (.imm 3), .subs .r3 .r3 (.imm 1)]) s
      fun s' => Inv N s₀ (t + 1) s' ∧ s'.z = decide (t + 1 = N) :=
  WP.mono (tail_ok h.r0 h.r3) fun _ ⟨r0, r3, z, r1, r2, k⟩ =>
    ⟨⟨h.ls.keep k r1 r2, by
      rw [r0]; exact (ptr_add_add32 _ _ 3).trans (by rw [show 840 + 3 * t + 3 = 840 + 3 * (t + 1) by omega_arith]),
      by rw [r3]; exact count_sub (k := 1) ht⟩, by
        rw [z]; exact count_z (k := 1) ht (by decide) (by have := h.ls.hN; omega_using [this])⟩

theorem body_ok {N : Nat} {s₀ s : State} (hp : Pre s₀) {t : Nat} (ht : t < N) (h : Inv N s₀ t s) :
    WP isa rejBody s fun s' => Inv N s₀ (t + 1) s' ∧ s'.z = decide (t + 1 = N) :=
  WP.seq (WP.mono (piece1 hp ht h) fun _ h₁ => WP.seq (WP.mono (piece2 hp h₁) fun _ h₂ =>
    WP.seq (WP.mono (piece3 h₂) fun _ h₃ => WP.seq (WP.mono (piece4 hp h₃) fun _ h₄ => piece5 ht h₄))))

/-! ## The whole function -/

theorem init_ok {N : Nat} {s₀ s : State} (hN : N ≤ 280) (he : encodable (BitVec.ofNat 32 N) = true)
    (h : SEnv s₀ s) (hb : Spec.Sha3.bytesAt s.mem (S s₀ + BitVec.ofNat 64 840) (3 * N) = xof (B s₀) (3 * N)) :
    WP isa (.block (loopInit N)) s (Inv N s₀ 0) := by
  have e5 := h.r5
  have e6 := h.r6
  obtain hk : WP isa (.block (loopInit N)) s fun s' => s'.gpr .r0 = pscr s₀ + 840 ∧ s'.gpr .r1 = pa s₀ ∧
        s'.gpr .r2 = 0 ∧ s'.gpr .r3 = BitVec.ofNat 32 N ∧ Keep s s' := by
    run_block [loopInit, he, e5, e6, keep_iff, and_self, and_true]
  refine WP.mono hk fun s' ⟨r0, r1, r2, r3, k⟩ =>
    ⟨⟨hN, k.env h, k.mem ▸ hb, ?_, ?_, by simp [Ls, sampleAfter], fun _ h => ?_⟩, ?_, ?_⟩
  · rw [r1]; simp [Ls, sampleAfter]
  · rw [r2]; simp [Ls, sampleAfter]
  · simp [Ls, sampleAfter] at h
  · rw [r0]; rfl
  · rw [r3]; simp

theorem ret_val {n : Nat} (h : n ≤ 256) :
    BitVec.ofNat 32 n >>> 8 = if n = 256 then 1 else 0 := by
  have : n < 2 ^ 32 := by omega_arith
  split
  · subst n; decide
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt this, Nat.shiftRight_eq_div_pow]
    show n / 256 = 0
    omega_arith

theorem end_ok {N : Nat} {s₀ s : State} (hp : Pre s₀) (h : LS N s₀ (Ls s₀ 280) s) :
    WP isa (.block sampleEnd) s fun s' => (∀ r ∈ preserved, r ≠ .r11 → s'.gpr r = s₀.gpr r) ∧ s'.sp = s₀.sp ∧
      s'.gpr .r0 = (if (Ls s₀ 280).length = 256 then 1 else 0) ∧
      ∀ k < (Ls s₀ 280).length, coeffAt s'.mem (A s₀) k = BitVec.ofNat 32 ((Ls s₀ 280).getD k 0).val := by
  have fs := hp.fs
  have e2 := h.r2
  have e6 := h.env.r6
  rw [sampleEnd, List.append_assoc, WP.block_append_iff]
  obtain hk : WP isa (.block [.mov .r0 (.shifted .r2 .lsr 8), .mov .r3 (.reg .r6)]) s fun s' =>
      s'.gpr .r0 = BitVec.ofNat 32 (Ls s₀ 280).length >>> 8 ∧ s'.gpr .r3 = pscr s₀ ∧
      s'.gpr .lr = s.gpr .lr ∧ Keep s s' := by
    run_block [e2, e6, keep_iff, and_self, and_true]
  refine WP.mono hk fun s₁ ⟨r0, r3, _, k₁⟩ => ?_
  obtain h₁ := k₁.env h.env
  rw [WP.block_append_iff]
  obtain e3 : State.addr (s₁.gpr .r3) + BitVec.ofNat 64 1680 = S s₀ + BitVec.ofNat 64 1680 := by rw [r3]
  refine WP.mono (restoreRegs_ok .r3 (by decide) (off := 1680) (by decide)
    (by rw [r3]; exact fit_le (by decide) fs) (g := s₀.gpr) (by rw [e3]; exact h₁.sav)
    fun i hi => by
      rw [e3, h₁.rd, h₁.wr, hp.wr, add_ofNat_add]
      exact inRegions_of (R := ⟨S s₀, 2048⟩) (List.mem_append_right _ (by simp)) (contains_off (by omega_arith) (by omega_arith)))
    fun s₂ h₂ => ?_
  obtain g3 : s₂.gpr .r3 = pscr s₀ := by rw [h₂.other .r3 (by decide), r3]
  obtain i12 : InRegions (s₂.rd ++ s₂.wr) (State.addr (s₂.gpr .r3 + BitVec.ofNat 32 1712)) 4 := by
    rw [g3, hS hp (by decide), h₂.rd, h₂.wr, h₁.rd, h₁.wr, hp.wr]
    exact inRegions_of (R := ⟨S s₀, 2048⟩) (List.mem_append_right _ (by simp)) (contains_off (by omega_arith) (by omega_arith))
  obtain ho : 1712 < 4096 := by decide
  obtain hl : WP isa (.block [.ldr .lr .r3 1712]) s₂ fun s' =>
      s'.gpr .lr = s₂.mem.readW (State.addr (s₂.gpr .r3 + BitVec.ofNat 32 1712)) 32 ∧
      (∀ r, r ≠ .lr → s'.gpr r = s₂.gpr r) ∧ s'.mem = s₂.mem ∧ s'.sp = s₂.sp := by
    run_block [i12, ho, and_self, and_true]
    exact ⟨trivial, fun r hr => by simp [hr]⟩
  refine WP.mono hl fun s' ⟨lr, rr, m, sp⟩ => ⟨fun r hr hf => ?_, ?_, ?_, fun k hk => ?_⟩
  · by_cases e : r = .lr
    · subst e
      rw [lr, g3, hS hp (by decide), h₂.mem]; exact h₁.savlr
    · have hs : ∀ r ∈ preserved, r ≠ .lr → r ≠ .r11 → ∃ i < 7, savedRegs.getD i .r4 = r := by decide
      obtain ⟨i, hi, rfl⟩ := hs r hr e hf
      rw [rr _ e]; exact h₂.loaded i hi
  · rw [sp, h₂.sp, h₁.sp]
  · rw [rr .r0 (by decide), h₂.other .r0 (by decide), r0, ret_val h.len]
  · rw [m, h₂.mem, k₁.mem]; exact h.coeff k hk

theorem try_ok {N : Nat} {s₀ s : State} (hp : Pre s₀) (hN : N = 168 ∨ N = 280) (h : SEnv s₀ s) :
    WP isa (sampleTry N) s (Inv N s₀ N) := by
  obtain he : encodable (BitVec.ofNat 32 N) = true ∧ encodable (BitVec.ofNat 32 (3 * N)) = true := by
    rcases hN with rfl | rfl <;> decide
  refine WP.seq (WP.mono (zero_ok hp h) fun s₁ ⟨h₁, hz⟩ => WP.seq ?_)
  refine WP.mono (absorb_phase hp h₁ hz) fun s₂ ⟨h₂, hr, h0⟩ => WP.seq ?_
  refine WP.mono (pad_phase hp h₂ hr h0) fun s₃ ⟨h₃, hst⟩ => WP.seq ?_
  refine WP.mono (squeeze_phase hp (by omega_using [hN]) he.2 h₃ hst) fun s₄ ⟨h₄, hb⟩ => WP.seq ?_
  refine WP.mono (init_ok (by omega_using [hN]) he.1 h₄ hb) fun s₅ h₅ => ?_
  exact wp_loop_ne (Inv N s₀) (by omega_using [hN]) (fun t ht s h => body_ok hp ht h) (fun s h => h) h₅

/-- Whether the first try left 256 coefficients: `Z` set if it did. -/
theorem test_ok {N : Nat} {s₀ s : State} (h : Inv N s₀ N s) :
    WP isa (.block [.cmp .r2 (.imm 256)]) s fun s' => Inv N s₀ N s' ∧ s'.z = decide ((Ls s₀ N).length = 256) := by
  have e2 := h.ls.r2
  obtain hk : WP isa (.block [.cmp .r2 (.imm 256)]) s fun s' => s'.z = (s.gpr .r2 - 256 == 0) ∧
      s'.gpr .r0 = s.gpr .r0 ∧ s'.gpr .r1 = s.gpr .r1 ∧ s'.gpr .r2 = s.gpr .r2 ∧ s'.gpr .r3 = s.gpr .r3 ∧
      Keep s s' := by
    run_block [keep_iff, and_self, and_true]
  refine WP.mono hk fun s' ⟨z, r0, r1, r2, r3, k⟩ =>
    ⟨⟨h.ls.keep k r1 r2, r0.trans h.r0, r3.trans h.r3⟩, ?_⟩
  have hl := h.ls.len
  rw [z, e2]
  by_cases e : (Ls s₀ N).length = 256
  · rw [e]; decide
  · rw [decide_eq_false e]
    refine beq_false_of_ne fun c => e ?_
    have h32 : (Ls s₀ N).length < 2 ^ 32 := by omega_using [hl]
    bv_omega

theorem correct {s₀ : State} (hp : Pre s₀) :
    WP isa sampleNTT s₀ fun s => (∀ r ∈ preserved, s.gpr r = s₀.gpr r) ∧ s.sp = s₀.sp ∧
      s.gpr .r0 = (if (Ls s₀ 280).length = 256 then 1 else 0) ∧
      ∀ k < (Ls s₀ 280).length, coeffAt s.mem (A s₀) k = BitVec.ofNat 32 ((Ls s₀ 280).getD k 0).val := by
  refine WP.preserved_fp (show noFp sampleNTT = true by lit_decide) ?_
  refine WP.seq (WP.mono (save_ok hp) fun s₁ h₁ => WP.seq ?_)
  refine WP.mono (try_ok hp (N := 168) (.inl rfl) h₁) fun s₂ h₂ => WP.seq ?_
  refine WP.mono (test_ok h₂) fun s₃ ⟨h₃, z⟩ => WP.seq ?_
  refine WP.ite (!s₃.z) rfl (fun e => ?_) (fun e => ?_)
  · exact WP.mono (try_ok hp (N := 280) (.inr rfl) h₃.ls.env) fun s₄ h₄ => end_ok hp h₄.ls
  · have hl : (Ls s₀ 168).length = 256 := by
      rw [Bool.not_eq_false', z] at e; simpa using e
    refine WP.block_nil (end_ok (N := 168) hp ?_)
    rw [Ls, sampleAfter_full (by rw [n_eq]; exact hl) 280 (by decide)]
    exact h₃.ls

end VG.Proof.MlKem.Arm.Sample
