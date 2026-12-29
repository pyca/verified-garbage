module

public import VerifiedGarbage.Proof.Sha3.AArch64.Hybrid.X3
public import VerifiedGarbage.Proof.Sha3.AArch64.Hybrid.HalfRounds
public import VerifiedGarbage.Proof.Sha3.AArch64.Hybrid.HalfLit
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.AArch64.Lit
import VerifiedGarbage.Proof.Sha3.AArch64.RoundConstants
import VerifiedGarbage.Proof.Sha3.Lanes
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.AArch64.Simd64
import VerifiedGarbage.Proof.Framework.AArch64.SimdMem64
import VerifiedGarbage.Proof.Framework.RelCTAssoc
meta import VerifiedGarbage.Proof.Framework.AArch64.Lit
meta import VerifiedGarbage.Proof.Framework.AArch64.VectorTaint
meta import VerifiedGarbage.Proof.Sha3.AArch64.Hybrid.HalfLit

/-! # Half of Keccak-f[1600] on two states beside all of it on a third, on AArch64 -/

@[expose] public section

namespace VG.Proof.Sha3.AArch64.Hybrid.Half

open VG VG.AArch64
open VG.Impl.Sha3.AArch64.Hybrid.Half
open VG.Impl.Sha3.AArch64.Scalar (lreg keptReg pend loadLane storeLane)
open VG.Proof.Sha3.AArch64 VG.Proof.Sha3.AArch64.Neon VG.Proof.Sha3.AArch64.Rounds
open VG.Proof.Sha3.AArch64.Neon.X2 (pairAt_stateX2 stateX2_of_pairAt)
open VG.Proof.Sha3.AArch64.Hybrid.X3 (pairAt_frame stateAt_frame readable one relBlock)
open VG.Proof.Sha3.AArch64.Sha3.Vector (SavedV pairs_iff)
open VG.Spec.Sha3 (keccakF rnd RC stateAt)
open VG.Proof.Sha3 (stateX2At)
open VG.Impl.Sha3.AArch64.RoundConstants (rcs sym)

/-- `n` rounds, from round `b` on. -/
def go (b n : Nat) (A : Spec.Sha3.State) : Spec.Sha3.State := (List.range n).foldl (fun A i => rnd A (b + i)) A

theorem go_succ (b n : Nat) (A : Spec.Sha3.State) : go b (n + 1) A = rnd (go b n A) (b + n) := by
  simp [go, List.range_succ, List.foldl_append]

theorem go_all (A : Spec.Sha3.State) : go 0 24 A = keccakF A := by
  simp only [go, keccakF, Nat.zero_add]

theorem go_add (m n : Nat) (A : Spec.Sha3.State) : go m n (go 0 m A) = go 0 (m + n) A := by
  induction n with
  | zero => simp [go]
  | succ n ih => rw [go_succ, ih, ← Nat.add_assoc, go_succ, Nat.zero_add]

/-- The two halves are the whole. -/
theorem go_halves (A : Spec.Sha3.State) : go 12 12 (go 0 12 A) = keccakF A := by
  rw [← go_all]
  exact go_add 12 12 A

/-- The pair's first round. -/
def base (x : BitVec 64) : Nat := if x = 0 then 0 else 12

/-- The contract, in registers: two states at `x0`, of which 12 rounds are done, one at `x1`, and working space at `x2`. -/
def K : Contract isa where
  pre s := s.wr = [pairR (s.gpr .x0), X3.stR (s.gpr .x1), Neon.X2.scrR (s.gpr .x2)] ∧
    (pairR (s.gpr .x0)).Disjoint (X3.stR (s.gpr .x1)) ∧ (pairR (s.gpr .x0)).Disjoint (Neon.X2.scrR (s.gpr .x2)) ∧
    (X3.stR (s.gpr .x1)).Disjoint (Neon.X2.scrR (s.gpr .x2))
  post s s' := stateX2At s'.mem (s.gpr .x0) 0 = go (base (s.gpr .x3)) 12 (stateX2At s.mem (s.gpr .x0) 0) ∧
    stateX2At s'.mem (s.gpr .x0) 1 = go (base (s.gpr .x3)) 12 (stateX2At s.mem (s.gpr .x0) 1) ∧
    stateAt s'.mem (s.gpr .x1) = keccakF (stateAt s.mem (s.gpr .x1))
  pub s₁ s₂ := s₁.gpr .x0 = s₂.gpr .x0 ∧ s₁.gpr .x1 = s₂.gpr .x1 ∧ s₁.gpr .x2 = s₂.gpr .x2 ∧
    s₁.gpr .x3 = s₂.gpr .x3 ∧ s₁.sp = s₂.sp

/-! ## What holds between the first instructions and the last

`e` is the state on entry. -/

/-- The windows, and the pointers after them, in the memory of the two states. -/
def win (e : State) : Region := ⟨e.gpr .x0, 336⟩
def slots (e : State) : Region := ⟨e.gpr .x0 + BitVec.ofNat 64 336, 16⟩

theorem win_sub (e : State) : ∀ a, (win e).Contains a 1 → (pairR (e.gpr .x0)).Contains a 1 := Region.sub_prefix (by decide)
theorem slots_sub (e : State) : ∀ a, (slots e).Contains a 1 → (pairR (e.gpr .x0)).Contains a 1 := Offset.sub_base _ (by decide)

section
variable {e : State} (h : K.pre e)
include h

theorem inP {k n : Nat} (hk : k + n ≤ 400) : InRegions e.wr (e.gpr .x0 + BitVec.ofNat 64 k) n :=
  ⟨pairR (e.gpr .x0), by rw [h.1]; simp, Offset.contains_base _ hk (by omega)⟩
theorem inS {k n : Nat} (hk : k + n ≤ 200) : InRegions e.wr (e.gpr .x1 + BitVec.ofNat 64 k) n :=
  ⟨X3.stR (e.gpr .x1), by rw [h.1]; simp, Offset.contains_base _ hk (by omega)⟩
theorem inW {k n : Nat} (hk : k + n ≤ 128) : InRegions e.wr (e.gpr .x2 + BitVec.ofNat 64 k) n :=
  ⟨Neon.X2.scrR (e.gpr .x2), by rw [h.1]; simp, Offset.contains_base _ hk (by omega)⟩

theorem win_scr : (Neon.X2.scrR (e.gpr .x2)).Disjoint (win e) := fun a h1 h2 => h.2.2.1 a (win_sub e a h2) h1
theorem slots_scr : (Neon.X2.scrR (e.gpr .x2)).Disjoint (slots e) := fun a h1 h2 => h.2.2.1 a (slots_sub e a h2) h1
theorem win_state : (X3.stR (e.gpr .x1)).Disjoint (win e) := fun a h1 h2 => h.2.1 a (win_sub e a h2) h1
theorem slots_state : (X3.stR (e.gpr .x1)).Disjoint (slots e) := fun a h1 h2 => h.2.1 a (slots_sub e a h2) h1

end

/-- What the slots and the working space hold. -/
structure Held (e s : State) : Prop where
  sp : s.sp = e.sp
  wr : s.wr = e.wr
  x1 : s.mem.readW (e.gpr .x0 + BitVec.ofNat 64 336) 64 = e.gpr .x1
  x2 : s.mem.readW (e.gpr .x0 + BitVec.ofNat 64 344) 64 = e.gpr .x2
  saved : SavedV e.v s.mem (e.gpr .x2)

theorem Held.frame {e s t : State} (h : Held e s) {R : Region} (hf : Frame [R] s.mem t.mem)
    (hd : (slots e).Disjoint R ∧ (Neon.X2.scrR (e.gpr .x2)).Disjoint R) (hsp : t.sp = s.sp) (hwr : t.wr = s.wr) : Held e t := by
  have rd : ∀ {k : Nat}, 336 ≤ k → k + 8 ≤ 352 →
      t.mem.readW (e.gpr .x0 + BitVec.ofNat 64 k) 64 = s.mem.readW (e.gpr .x0 + BitVec.ofNat 64 k) 64 :=
    fun h1 h2 => hf.readW (r := slots e) (Offset.contains _ h1 (by omega) (by omega)) (one hd.1) (by decide)
  exact ⟨hsp.trans h.sp, hwr.trans h.wr, by rw [rd (by decide) (by decide)]; exact h.x1,
    by rw [rd (by decide) (by decide)]; exact h.x2, h.saved.frame hf (one hd.2)⟩

theorem win_apart {e : State} (h : K.pre e) : (slots e).Disjoint (win e) ∧ (Neon.X2.scrR (e.gpr .x2)).Disjoint (win e) :=
  ⟨(Offset.base_disjoint _ (by decide) (by decide)).symm, win_scr h⟩
theorem state_apart {e : State} (h : K.pre e) :
    (slots e).Disjoint (X3.stR (e.gpr .x1)) ∧ (Neon.X2.scrR (e.gpr .x2)).Disjoint (X3.stR (e.gpr .x1)) :=
  ⟨(slots_state h).symm, h.2.2.2.symm⟩

/-- The callee-saved registers, in the third state's memory. -/
def Kept (e : State) (m : Mem) : Prop := ∀ i < 10, m.readW (e.gpr .x1 + BitVec.ofNat 64 (8 * i)) 64 = e.gpr (keptReg i)

theorem Kept.frame {e : State} {m m' : Mem} (h : Kept e m) {R : Region} (hf : Frame [R] m m')
    (hd : (⟨e.gpr .x1, 80⟩ : Region).Disjoint R) : Kept e m' := fun i hi => by
  rw [hf.readW (r := ⟨e.gpr .x1, 80⟩) (Offset.contains_base _ (by omega) (by omega)) (one hd) (by decide)]; exact h i hi

theorem kept_state {e : State} {R : Region} (h : (X3.stR (e.gpr .x1)).Disjoint R) : (⟨e.gpr .x1, 80⟩ : Region).Disjoint R :=
  h.sub_left (Region.sub_prefix (by decide))

/-! ## The loop -/

/-- The states on entry. -/
abbrev A0 (e : State) (k : Nat) : Spec.Sha3.State := stateX2At e.mem (e.gpr .x0) k
abbrev C0 (e : State) : Spec.Sha3.State := stateAt e.mem (e.gpr .x1)
abbrev b0 (e : State) : Nat := base (e.gpr .x3)

/-- The round constants for the general rounds from iteration `k` on, and for the vector rounds. -/
def TabG (e : State) (k : Nat) (m : Mem) : Prop := ∀ j, k ≤ j → j < 6 → ∀ r < 4,
  m.readW (e.gpr .x0 + BitVec.ofNat 64 (48 * j + (64 + 8 * r))) 64 = RC (4 * j + r)
def TabV (e : State) (b k : Nat) (m : Mem) : Prop := ∀ j, k ≤ j → j < 6 → ∀ r < 2,
  m.readW (e.gpr .x0 + BitVec.ofNat 64 (48 * j + (48 + 8 * r))) 64 = RC (b + 2 * j + r)

/-- Before iteration `k`. -/
structure LInv (e : State) (k : Nat) (s : State) : Prop where
  held : Held e s
  kept : Kept e s.mem
  pairs : Vec.Pairs 0 s (go (b0 e) (2 * k) (A0 e 0)) (go (b0 e) (2 * k) (A0 e 1))
  third : Third 0 s (go 0 (4 * k) (C0 e))
  x30 : s.gpr .x30 = e.gpr .x0 + BitVec.ofNat 64 (48 * k)
  count : s.mem.readW (e.gpr .x0 + BitVec.ofNat 64 (48 * k + 32)) 64 = BitVec.ofNat 64 (6 - k)
  tabV : TabV e (b0 e) k s.mem
  tabG : TabG e k s.mem
  x28 : s.gpr .x28 = e.gpr .x28

theorem step_ok {e s : State} (hp : K.pre e) {k : Nat} (hk : k < 6) (h : LInv e k s) :
    WP isa (.seq (.block rounds) (.block next)) s fun t => LInv e (k + 1) t ∧ t.gpr .x16 = BitVec.ofNat 64 (6 - (k + 1)) := by
  have wr := h.held.wr
  have at' : ∀ o, s.gpr .x30 + BitVec.ofNat 64 o = e.gpr .x0 + BitVec.ofNat 64 (48 * k + o) := fun o => by
    rw [h.x30, BitVec.add_assoc, ← BitVec.ofNat_add]
  refine WP.seq (WP.mono (rounds_ok (n := b0 e + 2 * k) (m := 4 * k) h.pairs h.third ⟨?_, ?_, ?_⟩ ?_ ?_)
    fun t ⟨p, l, x, x28', wr', sp, f⟩ => ?_)
  · intro j hj; rw [at', wr]; exact inP hp (by omega)
  · intro j hj; rw [at']; exact readable (by rw [wr]; exact inP hp (by omega))
  · intro r hr; rw [at']; exact h.tabG k (Nat.le_refl _) hk r hr
  · rw [at']; exact readable (by rw [wr]; exact inP hp (by omega))
  · intro r hr; rw [at']; exact h.tabV k (Nat.le_refl _) hk r hr
  have eV : ∀ A, rnd (rnd (go (b0 e) (2 * k) A) (b0 e + 2 * k)) (b0 e + 2 * k + 1) = go (b0 e) (2 * (k + 1)) A := fun A => by
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, go_succ, go_succ, Nat.add_assoc]
  have eG : ∀ A, rnd (rnd (rnd (rnd (go 0 (4 * k) A) (4 * k)) (4 * k + 1)) (4 * k + 2)) (4 * k + 3) = go 0 (4 * (k + 1)) A := fun A => by
    rw [show 4 * (k + 1) = 4 * k + 1 + 1 + 1 + 1 by omega, go_succ, go_succ, go_succ, go_succ]
    simp only [Nat.zero_add]
  rw [eV, eV] at p
  rw [eG] at l
  rw [h.x30] at f
  have fp : Frame [win e] s.mem t.mem := f.sub fun r hr => by
    rw [List.mem_singleton] at hr; subst hr
    exact ⟨_, List.mem_singleton_self _, Offset.sub_base _ (by omega)⟩
  have ht : Held e t := h.held.frame fp (win_apart hp) sp wr'
  have sep : ∀ o, 48 * k + 32 ≤ o → o + 8 ≤ 400 →
      t.mem.readW (e.gpr .x0 + BitVec.ofNat 64 o) 64 = s.mem.readW (e.gpr .x0 + BitVec.ofNat 64 o) 64 := fun o h1 h2 =>
    f.readW (r := ⟨e.gpr .x0 + BitVec.ofNat 64 o, 8⟩) (Region.contains_self _ _)
      (one (Offset.disjoint _ (by omega) (by omega) (by omega))) (by decide)
  have x30 : t.gpr .x30 = e.gpr .x0 + BitVec.ofNat 64 (48 * k) := x.trans h.x30
  have at'' : ∀ {u : State} o, u.gpr .x30 = t.gpr .x30 → u.gpr .x30 + BitVec.ofNat 64 o = e.gpr .x0 + BitVec.ofNat 64 (48 * k + o) :=
    fun o hu => by rw [hu, x30, BitVec.add_assoc, ← BitVec.ofNat_add]
  unfold next
  refine wp_ldr (a := e.gpr .x0 + BitVec.ofNat 64 (48 * k + 32)) ⟨by decide, by decide⟩ (at'' _ rfl)
    (readable (by rw [ht.wr]; exact inP hp (by omega))) fun t₁ d₁ => wp_subImm (by decide) fun t₂ d₂ =>
    wp_str (a := e.gpr .x0 + BitVec.ofNat 64 (48 * k + 80)) ⟨by decide, by decide⟩
      (at'' _ (by rw [d₂.other _ (by decide), d₁.other _ (by decide)])) (by rw [d₂.wr, d₁.wr, ht.wr]; exact inP hp (by omega))
    fun t₃ d₃ => wp_addImm (by decide) fun t₄ d₄ => wp_nil ?_
  have x16 : t₂.gpr .x16 = BitVec.ofNat 64 (6 - (k + 1)) := by
    rw [d₂.gpr, d₁.gpr, sep _ (by omega) (by omega), h.count]
    have : ∀ k < 6, BitVec.ofNat 64 (6 - k) - BitVec.ofNat 64 1 = BitVec.ofNat 64 (6 - (k + 1)) := by decide
    exact this k hk
  have m₄ : t₄.mem = t.mem.writeW (e.gpr .x0 + BitVec.ofNat 64 (48 * k + 80)) (BitVec.ofNat 64 (6 - (k + 1))) := by
    rw [d₄.mem, d₃.mem, x16, d₂.mem, d₁.mem]
  have f₄ : Frame [win e] t.mem t₄.mem := by
    rw [m₄]; exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Offset.contains_base _ (by omega) (by omega))
  have v₄ : t₄.v = t.v := by rw [d₄.vec, d₃.vec, d₂.vec, d₁.vec]
  have g₄ : ∀ r, r ≠ .x16 → r ≠ .x30 → t₄.gpr r = t.gpr r := fun r h1 h2 => by
    rw [d₄.other r h2, d₃.gpr, d₂.other r h1, d₁.other r h1]
  have far : ∀ o, 48 * k + 88 ≤ o → o + 8 ≤ 400 →
      t₄.mem.readW (e.gpr .x0 + BitVec.ofNat 64 o) 64 = s.mem.readW (e.gpr .x0 + BitVec.ofNat 64 o) 64 := fun o h1 h2 => by
    rw [m₄, Mem.readW_writeW_sep (Offset.sep _ (by omega) (by omega) (by omega)) (by decide), sep _ (by omega) h2]
  refine ⟨⟨?_, ?_, fun i hi => by rw [v₄]; exact p i hi, fun i hi => ?_, ?_, ?_, fun j h1 h2 r hr => ?_, fun j h1 h2 r hr => ?_, ?_⟩, by
    rw [d₄.other _ (by decide), d₃.gpr, x16]⟩
  · exact ht.frame f₄ (win_apart hp) (by rw [d₄.sp, d₃.sp, d₂.sp, d₁.sp]) (by rw [d₄.wr, d₃.wr, d₂.wr, d₁.wr])
  · exact (h.kept.frame fp (kept_state (win_state hp))).frame f₄ (kept_state (win_state hp))
  · have hn := Scalar.reg_ne' 0 hi
    rw [g₄ _ hn.1 hn.2.2.1]; exact l i hi
  · rw [d₄.gpr, d₃.gpr, at'' _ (by rw [d₂.other _ (by decide), d₁.other _ (by decide)]), Nat.mul_add, Nat.mul_one]
  · rw [m₄, show 48 * (k + 1) + 32 = 48 * k + 80 by omega]; exact Mem.readW_writeW_self64 _ _ _
  · rw [far _ (by omega) (by omega)]; exact h.tabV j (by omega) h2 r hr
  · rw [far _ (by omega) (by omega)]; exact h.tabG j (by omega) h2 r hr
  · rw [g₄ _ (by decide) (by decide), x28', h.x28]

theorem count_eval {s : State} {k : Nat} (hk : k < 6) (h : s.gpr .x16 = BitVec.ofNat 64 (6 - (k + 1))) :
    isa.eval (.nonzero .x .x16) s = some (decide (k + 1 ≠ 6)) := by
  show VG.AArch64.eval (.nonzero .x .x16) s = _
  rw [eval_nonzero, h]
  have : ∀ k < 6, (BitVec.ofNat 64 (6 - (k + 1)) != 0) = decide (k + 1 ≠ 6) := by decide
  rw [this k hk]

theorem loop_ok {e s : State} (hp : K.pre e) (h : LInv e 0 s) :
    WP isa (.loop (.seq (.block rounds) (.block next)) (.nonzero .x .x16)) s (LInv e 6) := by
  refine WP.loop (M := isa) (fun n t => ∃ k < 6, n = 6 - k ∧ LInv e k t) ?_ 6 s ⟨0, by decide, rfl, h⟩
  rintro _ t ⟨k, hk, rfl, h⟩
  refine WP.mono (step_ok hp hk h) fun u ⟨hu, x16⟩ => ?_
  rw [count_eval hk x16]
  by_cases h6 : k + 1 = 6
  · refine .inl ⟨by rw [h6]; rfl, ?_⟩
    rw [h6] at hu; exact hu
  · exact .inr ⟨by rw [decide_eq_true h6], 6 - (k + 1), by omega, k + 1, by omega, rfl, hu⟩

/-! ## The round constants -/

/-- What copying the round constants keeps. -/
structure RKeep (s t : State) : Prop where
  gpr : t.gpr = s.gpr
  v : ∀ v, v ≠ .v31 → t.v v = s.v v
  rd : t.rd = s.rd
  wr : t.wr = s.wr
  sp : t.sp = s.sp
  syms : t.syms = s.syms

theorem rcCopy_ok {s : State} {p : Addr} (h0 : s.gpr .x0 = p) (h16 : s.gpr .x16 = s.syms sym) {src dst : Nat → Nat} {n : Nat}
    (hs : ∀ i < n, src i < 12) (hd : ∀ i < n, dst i + 16 ≤ 336 ∧ dst i % 16 = 0) (hi : ∀ i < n, ∀ j < i, dst j + 16 ≤ dst i)
    (hin : ∀ i < n, InRegions s.wr (p + BitVec.ofNat 64 (dst i)) 16) :
    WP isa (.block (rcCopy src dst n)) s fun t => RKeep s t ∧
      Frame ((List.range n).map fun i => ⟨p + BitVec.ofNat 64 (dst i), 16⟩) s.mem t.mem ∧
      ∀ i < n, ∀ r < 2, t.mem.readW (p + BitVec.ofNat 64 (dst i + 8 * r)) 64 = RC (2 * src i + r) := by
  suffices h : ∀ k ≤ n, WP isa (.block (rcCopy src dst k)) s fun t => RKeep s t ∧
      Frame ((List.range n).map fun i => ⟨p + BitVec.ofNat 64 (dst i), 16⟩) s.mem t.mem ∧
      ∀ i < k, ∀ r < 2, t.mem.readW (p + BitVec.ofNat 64 (dst i + 8 * r)) 64 = RC (2 * src i + r) from h n (Nat.le_refl _)
  intro k hk
  induction k with
  | zero => exact wp_nil ⟨⟨rfl, fun _ _ => rfl, rfl, rfl, rfl, rfl⟩, Frame.refl _ _, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ k ih =>
    rw [rcCopy, List.range_succ, List.flatMap_append, WP.block_append_iff]
    refine WP.mono (ih (by omega)) fun t ⟨c, f, h⟩ => ?_
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have hsk := hs k hk
    have hdk := hd k hk
    have hr0 := RoundConstants.rcs_eq (2 * src k) (by omega)
    have hr1 := RoundConstants.rcs_eq (2 * src k + 1) (by omega)
    have hx : exec (.ldrqTbl .v31 .x16 (16 * src k) sym rcs) t =
        some (t.setV .v31 (ofVDwords (RC (2 * src k)) (RC (2 * src k + 1)))) := by
      simp only [exec]
      rw [ite_eq_left ⟨by rw [c.gpr, c.syms]; exact h16, by omega, by omega, by rw [RoundConstants.rcs_length]; omega⟩,
        show 16 * src k / 8 = 2 * src k by omega, hr0, hr1]
      rfl
    refine WP.cons hx ?_
    let m' := t.mem.write (p + BitVec.ofNat 64 (dst k)) 16 (ofVDwords (RC (2 * src k)) (RC (2 * src k + 1)))
    refine WP.cons (s' := { t.setV .v31 (ofVDwords (RC (2 * src k)) (RC (2 * src k + 1))) with mem := m' }) ?_ (wp_nil ?_)
    · simp only [exec, addr, RegUpd.gpr_setV]
      rw [ite_eq_left ⟨by omega, by omega⟩, show t.gpr .x0 = p by rw [c.gpr, h0]]
      simp only [Option.bind_some, State.store]
      rw [ite_eq_left (by rw [RegUpd.wr_setV, c.wr]; exact hin k hk), RegUpd.v_setV, ite_eq_left rfl]; rfl
    have mm : m' = (t.mem.writeW (p + BitVec.ofNat 64 (dst k + 8 * 0)) (RC (2 * src k))).writeW
        (p + BitVec.ofNat 64 (dst k + 8 * 1)) (RC (2 * src k + 1)) := by
      simp only [m']
      rw [write16_dwords, BitVec.add_assoc, ← BitVec.ofNat_add, show dst k + 8 * 0 = dst k from rfl]
    refine ⟨⟨c.gpr, fun v hv => ?_, c.rd, c.wr, c.sp, c.syms⟩, ?_, fun i hik r hr => ?_⟩
    · rw [RegUpd.v_setV, ite_eq_right hv]; exact c.v v hv
    · exact f.write (r := ⟨p + BitVec.ofNat 64 (dst k), 16⟩) (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩) _
        (Region.contains_self _ _)
    · show m'.readW _ 64 = _
      rw [mm]
      by_cases e : i = k
      · subst e
        rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl
        · rw [Mem.readW_writeW_sep (Offset.sep _ (by omega) (by omega) (by omega)) (by decide)]
          exact Mem.readW_writeW_self64 _ _ _
        · exact Mem.readW_writeW_self64 _ _ _
      · have := hi k hk i (by omega)
        rw [Mem.readW_writeW_sep (Offset.sep _ (by omega) (by omega) (by omega)) (by decide),
          Mem.readW_writeW_sep (Offset.sep _ (by omega) (by omega) (by omega)) (by decide)]
        exact h i (by omega) r hr

/-! ## The third state's lanes -/

/-- Loading lanes from `a` on. -/
theorem loadFrom_ok {s : State} {p : Addr} (h16 : s.gpr .x16 = p) {a n : Nat} (hn : a + n ≤ 25) {A : Spec.Sha3.State}
    (hin : ∀ i < 25, InRegions (s.rd ++ s.wr) (p + BitVec.ofNat 64 (8 * i)) 8)
    (hA : ∀ i < n, s.mem.readW (p + BitVec.ofNat 64 (8 * (a + i))) 64 = A[a + i]!) :
    WP isa (.block (loadFrom a n)) s fun t => (∀ i < n, t.gpr (lreg (a + i)) = A[a + i]!.rotateRight (pend (a + i))) ∧
      (∀ r, (∀ i < n, r ≠ lreg (a + i)) → t.gpr r = s.gpr r) ∧ t.mem = s.mem ∧ t.v = s.v ∧ Scalar.Env s t := by
  induction n with
  | zero => exact wp_nil ⟨fun i hi => absurd hi (Nat.not_lt_zero _), fun _ _ => rfl, rfl, rfl, .refl s⟩
  | succ k ih =>
    rw [loadFrom, List.range_succ, List.flatMap_append, WP.block_append_iff]
    refine WP.mono (ih (by omega) fun i hi => hA i (by omega)) fun t ⟨h1, h2, hm, hv, he⟩ => ?_
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, loadLane, List.cons_append, List.nil_append]
    refine wp_ldr (a := p + BitVec.ofNat 64 (8 * (a + k))) ⟨by omega, by omega⟩
      (by rw [h2 _ fun i hi => Scalar.b16 _ (by omega), h16]) (by rw [he.rd, he.wr]; exact hin _ (by omega)) fun u d => ?_
    rw [hm, hA k (by omega)] at d
    have fin : ∀ w, w.gpr (lreg (a + k)) = A[a + k]!.rotateRight (pend (a + k)) → (∀ r, r ≠ lreg (a + k) → w.gpr r = u.gpr r) →
        w.mem = u.mem → w.v = u.v → Scalar.Env u w →
        (∀ i < k + 1, w.gpr (lreg (a + i)) = A[a + i]!.rotateRight (pend (a + i))) ∧
          (∀ r, (∀ i < k + 1, r ≠ lreg (a + i)) → w.gpr r = s.gpr r) ∧ w.mem = s.mem ∧ w.v = s.v ∧ Scalar.Env s w :=
      fun w e1 e2 e3 e4 e5 => by
        refine ⟨fun i hi => ?_, fun r hr => ?_, by rw [e3, d.mem, hm], by rw [e4, d.vec, hv], (he.trans (.upd d)).trans e5⟩
        · by_cases hik : i = k
          · subst hik; exact e1
          · have hne : lreg (a + i) ≠ lreg (a + k) := fun e => by
              have := Scalar.lreg_inj _ (by omega) _ (by omega) e; omega
            rw [e2 _ hne, d.other _ hne]; exact h1 i (by omega)
        · rw [e2 r (hr k (by omega)), d.other r (hr k (by omega))]; exact h2 r fun i hi => hr i (by omega)
    split
    · rename_i h0
      exact wp_nil (fin u (by rw [d.gpr, h0, Scalar.rotr_zero]) (fun _ _ => rfl) rfl rfl (.refl u))
    · exact wp_ror (Scalar.pend_lt _ (by omega)) fun w d' => wp_nil
        (fin w (by rw [d'.gpr, d.gpr]) d'.other d'.mem d'.vec (.upd d'))

/-- Storing lanes from `a` on. -/
theorem storeFrom_ok {s : State} {p : Addr} (h16 : s.gpr .x16 = p) {a n : Nat} (hn : a + n ≤ 25) {A : Spec.Sha3.State}
    (hin : ∀ i < 25, InRegions s.wr (p + BitVec.ofNat 64 (8 * i)) 8)
    (hl : ∀ i < n, s.gpr (lreg (a + i)) = A[a + i]!.rotateRight (pend (a + i))) :
    WP isa (.block (storeFrom a n)) s fun t =>
      (∀ i < n, t.mem.readW (p + BitVec.ofNat 64 (8 * (a + i))) 64 = A[a + i]!) ∧
      Frame [⟨p + BitVec.ofNat 64 (8 * a), 8 * n⟩] s.mem t.mem ∧
      (∀ r, (∀ i < n, r ≠ lreg (a + i)) → t.gpr r = s.gpr r) ∧ t.v = s.v ∧ Scalar.Env s t := by
  suffices h : ∀ k ≤ n, WP isa (.block (storeFrom a k)) s fun t =>
      (∀ i < k, t.mem.readW (p + BitVec.ofNat 64 (8 * (a + i))) 64 = A[a + i]!) ∧
      Frame [⟨p + BitVec.ofNat 64 (8 * a), 8 * n⟩] s.mem t.mem ∧
      (∀ r, (∀ i < k, r ≠ lreg (a + i)) → t.gpr r = s.gpr r) ∧ t.v = s.v ∧ Scalar.Env s t from h n (Nat.le_refl _)
  intro k hk
  induction k with
  | zero => exact wp_nil ⟨fun i hi => absurd hi (Nat.not_lt_zero _), Frame.refl _ _, fun _ _ => rfl, rfl, .refl s⟩
  | succ k ih =>
    rw [storeFrom, List.range_succ, List.flatMap_append, WP.block_append_iff]
    refine WP.mono (ih (by omega)) fun t ⟨h1, h2, h3, h4, h5⟩ => ?_
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, storeLane]
    have hk' : t.gpr (lreg (a + k)) = A[a + k]!.rotateRight (pend (a + k)) := by
      rw [h3 _ fun i hi e => by have := Scalar.lreg_inj _ (by omega) _ (by omega) e; omega]; exact hl k (by omega)
    have str : ∀ u, u.gpr (lreg (a + k)) = A[a + k]! → (∀ r, r ≠ lreg (a + k) → u.gpr r = t.gpr r) → u.mem = t.mem →
        u.v = t.v → Scalar.Env t u →
        WP isa (.block [.str .x (lreg (a + k)) .x16 (8 * (a + k))]) u fun t =>
          (∀ i < k + 1, t.mem.readW (p + BitVec.ofNat 64 (8 * (a + i))) 64 = A[a + i]!) ∧
          Frame [⟨p + BitVec.ofNat 64 (8 * a), 8 * n⟩] s.mem t.mem ∧
          (∀ r, (∀ i < k + 1, r ≠ lreg (a + i)) → t.gpr r = s.gpr r) ∧ t.v = s.v ∧ Scalar.Env s t := fun u e1 e2 e3 e4 e5 => by
      refine wp_str (a := p + BitVec.ofNat 64 (8 * (a + k))) ⟨by omega, by omega⟩
        (by rw [e2 _ (Scalar.b16 _ (by omega)), h3 _ fun i hi => Scalar.b16 _ (by omega), h16])
        (by rw [e5.wr, h5.wr]; exact hin _ (by omega)) fun w d => wp_nil ?_
      have hm : w.mem = t.mem.writeW (p + BitVec.ofNat 64 (8 * (a + k))) A[a + k]! := by rw [d.mem, e1, e3]
      refine ⟨fun i hi => ?_, ?_, fun r hr => ?_, by rw [d.vec, e4, h4], (h5.trans e5).trans ⟨d.rd, d.wr, d.sp⟩⟩
      · rw [hm]
        by_cases hik : i = k
        · subst hik; exact Mem.readW_writeW_self64 _ _ _
        · rw [Mem.readW_writeW_sep (Offset.sep _ (by omega) (by omega) (by omega)) (by decide)]
          exact h1 i (by omega)
      · rw [hm]
        exact h2.writeW (List.mem_singleton_self _) _ (Offset.contains _ (by omega) (by omega) (by omega))
      · rw [d.gpr, e2 r (hr k (by omega))]; exact h3 r fun i hi => hr i (by omega)
    split
    · rename_i h0
      exact str t (by rw [hk', h0, Scalar.rotr_zero]) (fun _ _ => rfl) rfl rfl (.refl t)
    · rename_i h0
      simp only [List.cons_append, List.nil_append]
      have hp := Scalar.pend_lt (a + k) (by omega)
      exact wp_ror (by omega) fun u d => str u (by rw [d.gpr, hk', Scalar.rotr_back _ hp h0]) d.other d.mem d.vec (.upd d)

/-! ## The callee-saved registers -/

theorem keptReg_ne : ∀ i < 10, keptReg i ≠ .x16 ∧ keptReg i ≠ .x17 ∧ keptReg i ≠ .x28 := by decide
theorem keptReg_low : ∀ i < 10, ∀ j < 16, keptReg i ≠ lreg (0 + j) := by decide

theorem saveG_ok {s : State} {p : Addr} (h16 : s.gpr .x16 = p) (hin : ∀ i < 25, InRegions s.wr (p + BitVec.ofNat 64 (8 * i)) 8) :
    WP isa (.block saveG) s fun t => (∀ i < 10, t.mem.readW (p + BitVec.ofNat 64 (8 * i)) 64 = s.gpr (keptReg i)) ∧
      Frame [⟨p, 80⟩] s.mem t.mem ∧ Mupd s t t.mem := by
  suffices h : ∀ k ≤ 10, WP isa (.block ((List.range k).map fun i => .str .x (keptReg i) .x16 (8 * i))) s fun t =>
      (∀ i < k, t.mem.readW (p + BitVec.ofNat 64 (8 * i)) 64 = s.gpr (keptReg i)) ∧ Frame [⟨p, 80⟩] s.mem t.mem ∧
        Mupd s t t.mem from h 10 (Nat.le_refl _)
  intro k hk
  induction k with
  | zero => exact wp_nil ⟨fun i hi => absurd hi (Nat.not_lt_zero _), Frame.refl _ _, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  | succ k ih =>
    rw [List.range_succ, List.map_append, WP.block_append_iff]
    refine WP.mono (ih (by omega)) fun t ⟨h, f, c⟩ =>
      wp_str (a := p + BitVec.ofNat 64 (8 * k)) ⟨by omega, by omega⟩ (by rw [c.gpr, h16])
      (by rw [c.wr]; exact hin k (by omega)) fun u d => wp_nil ⟨fun i hi => ?_, ?_,
        ⟨d.gpr.trans c.gpr, rfl, d.rd.trans c.rd, d.wr.trans c.wr, d.sp.trans c.sp, d.vec.trans c.vec⟩⟩
    · rw [d.mem, c.gpr]
      by_cases hik : i = k
      · subst hik; exact Mem.readW_writeW_self64 _ _ _
      · rw [Mem.readW_writeW_sep (Offset.sep _ (by omega) (by omega) (by omega)) (by decide)]
        exact h i (by omega)
    · rw [d.mem]
      exact f.writeW (List.mem_singleton_self _) _ (Offset.contains_base _ (by omega) (by omega))

theorem restoreG_ok {e s : State} (h16 : s.gpr .x16 = e.gpr .x1)
    (hin : ∀ i < 25, InRegions (s.rd ++ s.wr) (e.gpr .x1 + BitVec.ofNat 64 (8 * i)) 8) (h : Kept e s.mem) :
    WP isa (.block restoreG) s fun t => (∀ i < 10, t.gpr (keptReg i) = e.gpr (keptReg i)) ∧
      (∀ r, (∀ i < 10, r ≠ keptReg i) → t.gpr r = s.gpr r) ∧ t.mem = s.mem ∧ t.v = s.v ∧ Scalar.Env s t := by
  suffices g : ∀ k ≤ 10, WP isa (.block ((List.range k).map fun i => .ldr .x (keptReg i) .x16 (8 * i))) s fun u =>
      (∀ i < k, u.gpr (keptReg i) = e.gpr (keptReg i)) ∧ (∀ r, (∀ i < 10, r ≠ keptReg i) → u.gpr r = s.gpr r) ∧
        u.mem = s.mem ∧ u.v = s.v ∧ Scalar.Env s u from g 10 (Nat.le_refl _)
  intro k hk
  induction k with
  | zero => exact wp_nil ⟨fun i hi => absurd hi (Nat.not_lt_zero _), fun _ _ => rfl, rfl, rfl, .refl s⟩
  | succ k ih =>
    rw [List.range_succ, List.map_append, WP.block_append_iff]
    refine WP.mono (ih (by omega)) fun u ⟨g, o, m, v, c⟩ =>
      wp_ldr (a := e.gpr .x1 + BitVec.ofNat 64 (8 * k)) ⟨by omega, by omega⟩
        (by rw [o _ fun i hi => (keptReg_ne i hi).1.symm, h16]) (by rw [c.rd, c.wr]; exact hin k (by omega)) fun w d =>
        wp_nil ⟨fun i hi => ?_, fun r hr => by rw [d.other r (hr k (by omega))]; exact o r hr, d.mem.trans m, d.vec.trans v,
          c.trans (.upd d)⟩
    by_cases hik : i = k
    · subst hik; rw [d.gpr, m]; exact h i (by omega)
    · rw [d.other _ fun x => hik (Scalar.keptReg_inj i (by omega) k (by omega) x)]
      exact g i (by omega)

/-! ## The entry -/

/-- After `enter`, but for the vector rounds' constants. -/
structure Entered (e s : State) : Prop where
  held : Held e s
  gpr : ∀ r, r ≠ .x16 → s.gpr r = e.gpr r
  x16 : s.gpr .x16 = s.syms sym
  pairs : Pairs s (A0 e 0) (A0 e 1)
  st : stateAt s.mem (e.gpr .x1) = C0 e
  tabG : TabG e 0 s.mem

theorem pairs_keep {s t : State} {A B : Spec.Sha3.State} (h : Pairs s A B) (hv : ∀ v, v ≠ .v31 → t.v v = s.v v) : Pairs t A B :=
  fun i hi => by rw [hv _ fun e => by have := (vreg_inj i (by omega) 31 (by omega)).mp e; omega]; exact h i hi

theorem dst_win {e : State} {m m' : Mem} {dst : Nat → Nat} {n : Nat} (hd : ∀ i < n, dst i + 16 ≤ 336)
    (f : Frame ((List.range n).map fun i => ⟨e.gpr .x0 + BitVec.ofNat 64 (dst i), 16⟩) m m') : Frame [win e] m m' :=
  f.sub fun r hr => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
    have := hd i (List.mem_range.mp hi)
    exact ⟨_, List.mem_singleton_self _, Offset.sub_base _ this⟩

theorem enter_ok {e : State} (hp : K.pre e) : WP isa (.block enter) e (Entered e) := by
  unfold enter
  simp only [List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (Sha3.Vector.save_ok (by decide) (by decide) (q := e.gpr .x2) (by simp) fun i hi => inW hp (by omega))
    fun t₁ ⟨c₁, v₁, f₁⟩ => ?_
  have P₁ : PairAt t₁.mem (e.gpr .x0) (A0 e 0) (A0 e 1) := pairAt_frame (pairAt_stateX2 _ _) f₁ (one hp.2.2.1)
  rw [WP.block_append_iff]
  refine WP.mono (Neon.load_ok (p := e.gpr .x0) (by rw [c₁.gpr]) P₁ fun i hi => readable (by rw [c₁.wr]; exact inP hp (by omega)))
    fun t₂ ⟨c₂, p₂⟩ => ?_
  have wr₂ : t₂.wr = e.wr := c₂.wr.trans c₁.wr
  have g₂ : t₂.gpr = e.gpr := c₂.gpr.trans c₁.gpr
  simp only [List.cons_append, List.nil_append]
  refine wp_str (a := e.gpr .x0 + BitVec.ofNat 64 336) ⟨by decide, by decide⟩ (by rw [g₂]) (by rw [wr₂]; exact inP hp (by decide))
    fun a da => wp_str (a := e.gpr .x0 + BitVec.ofNat 64 344) ⟨by decide, by decide⟩ (by rw [da.gpr, g₂])
      (by rw [da.wr, wr₂]; exact inP hp (by decide)) fun b db => ?_
  have mm : b.mem = (t₂.mem.writeW (e.gpr .x0 + BitVec.ofNat 64 336) (e.gpr .x1)).writeW
      (e.gpr .x0 + BitVec.ofNat 64 344) (e.gpr .x2) := by rw [db.mem, da.mem, da.gpr, g₂]
  have fb : Frame [slots e] t₂.mem b.mem := by
    rw [mm]
    exact ((Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Offset.contains _ (by decide) (by decide) (by decide))).writeW
      (List.mem_singleton_self _) _ (Offset.contains _ (by decide) (by decide) (by decide))
  have gb : b.gpr = e.gpr := by rw [db.gpr, da.gpr, g₂]
  have vb : b.v = t₂.v := by rw [db.vec, da.vec]
  have hb : Held e b := by
    refine ⟨by rw [db.sp, da.sp, c₂.sp, c₁.sp], by rw [db.wr, da.wr, wr₂], ?_, ?_, ?_⟩
    · rw [mm, Mem.readW_writeW_sep (Offset.sep _ (by decide) (by decide) (by decide)) (by decide)]
      exact Mem.readW_writeW_self64 _ _ _
    · rw [mm]; exact Mem.readW_writeW_self64 _ _ _
    · exact (show SavedV e.v t₂.mem _ by rw [c₂.mem]; exact v₁).frame fb (one (slots_scr hp))
  have Sb : stateAt b.mem (e.gpr .x1) = C0 e := by
    rw [stateAt_frame fb (one (slots_state hp)), c₂.mem, stateAt_frame f₁ (one hp.2.2.2)]
  let c := b.write .x .x16 (b.syms sym)
  have gc : ∀ r, r ≠ .x16 → c.gpr r = e.gpr r := fun r hr => by
    show (b.write .x .x16 (b.syms sym)).gpr r = _
    rw [RegUpd.gpr_write, ite_eq_right hr, gb]
  have hc : c.gpr .x16 = c.syms sym := by
    show (b.write .x .x16 (b.syms sym)).gpr .x16 = _
    rw [RegUpd.gpr_write, ite_eq_left rfl, BitVec.setWidth_eq]; rfl
  refine WP.cons (s' := c) rfl ?_
  have wc : c.wr = e.wr := hb.wr
  have hdst : ∀ i < 12, (64 + 48 * (i / 2) + 16 * (i % 2)) + 16 ≤ 336 ∧ (64 + 48 * (i / 2) + 16 * (i % 2)) % 16 = 0 := by decide
  refine WP.mono (rcCopy_ok (gc _ (by decide)) hc (src := id) (dst := fun i => 64 + 48 * (i / 2) + 16 * (i % 2)) (n := 12)
    (fun i hi => hi) hdst (by decide) fun i hi => by rw [wc]; exact inP hp (by have := (hdst i hi).1; omega))
    fun d ⟨k, f, T⟩ => ?_
  have fw := dst_win (fun i hi => (hdst i hi).1) f
  refine ⟨hb.frame fw (win_apart hp) k.sp k.wr, fun r hr => by rw [k.gpr, gc r hr], by rw [k.gpr, k.syms, hc],
    pairs_keep (t := d) p₂ fun v hv => by rw [k.v v hv]; exact congrFun vb v,
    (stateAt_frame fw (one (win_state hp))).trans Sb, fun j _ hj r hr => ?_⟩
  have := T (2 * j + r / 2) (by omega) (r % 2) (by omega)
  simp only [id] at this
  rw [show 64 + 48 * ((2 * j + r / 2) / 2) + 16 * ((2 * j + r / 2) % 2) + 8 * (r % 2) = 48 * j + (64 + 8 * r) by omega,
    show 2 * (2 * j + r / 2) + r % 2 = 4 * j + r by omega] at this
  exact this

theorem rcVec_ok {e s : State} (hp : K.pre e) (h : Entered e s) {b : Nat} (hb : b < 2) :
    WP isa (.block (rcVec b)) s fun t => Entered e t ∧ TabV e (12 * b) 0 t.mem := by
  refine WP.mono (rcCopy_ok (h.gpr _ (by decide)) h.x16 (src := (6 * b + ·)) (dst := (48 + 48 * ·)) (n := 6)
    (fun i hi => by omega) (fun i hi => by constructor <;> omega) (fun i hi j hj => by omega)
    fun i hi => by rw [h.held.wr]; exact inP hp (by omega)) fun d ⟨k, f, T⟩ => ?_
  have fw := dst_win (fun i hi => by omega) f
  refine ⟨⟨h.held.frame fw (win_apart hp) k.sp k.wr, fun r hr => by rw [k.gpr, h.gpr r hr], by rw [k.gpr, k.syms, h.x16],
    pairs_keep h.pairs k.v, (stateAt_frame fw (one (win_state hp))).trans h.st, fun j h0 hj r hr => ?_⟩, fun j _ hj r hr => ?_⟩
  · rw [f.readW (r := ⟨e.gpr .x0 + BitVec.ofNat 64 (48 * j + (64 + 8 * r)), 8⟩) (Region.contains_self _ _) (fun R hR => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hR
      have := List.mem_range.mp hi
      exact Offset.disjoint _ (by omega) (by omega) (by omega)) (by decide)]
    exact h.tabG j h0 hj r hr
  · have := T j hj r hr
    rw [show 48 + 48 * j + 8 * r = 48 * j + (48 + 8 * r) by omega, show 2 * (6 * b + j) + r = 12 * b + 2 * j + r by omega] at this
    exact this

theorem lreg_split {i : Nat} (hi : i < 25) : (∃ j < 16, i = 0 + j) ∨ ∃ j < 9, i = 16 + j := by
  by_cases h : i < 16
  · exact .inl ⟨i, h, by omega⟩
  · exact .inr ⟨i - 16, by omega, by omega⟩

theorem enterThird_ok {e s : State} (hp : K.pre e) (h : Entered e s) (hV : TabV e (b0 e) 0 s.mem) :
    WP isa (.block enterThird) s (LInv e 0) := by
  have lane : ∀ i < 25, s.mem.readW (e.gpr .x1 + BitVec.ofNat 64 (8 * i)) 64 = (C0 e)[i]! := fun i hi => by
    rw [← h.st, Sha3.Vector.state_lane _ _ hi]
  unfold enterThird
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  refine wp_addImm (by decide) fun a da => wp_addImm (by decide) fun b db => ?_
  have x17b : b.gpr .x17 = e.gpr .x0 := by
    rw [db.other _ (by decide), da.gpr, h.gpr _ (by decide)]; exact BitVec.add_zero _
  have x16b : b.gpr .x16 = e.gpr .x1 := by
    rw [db.gpr, da.other _ (by decide), h.gpr _ (by decide)]; exact BitVec.add_zero _
  have gb : ∀ r, r ≠ .x16 → r ≠ .x17 → b.gpr r = e.gpr r := fun r h1 h2 => by rw [db.other r h1, da.other r h2, h.gpr r h1]
  have mb : b.mem = s.mem := by rw [db.mem, da.mem]
  have wb : b.wr = e.wr := by rw [db.wr, da.wr, h.held.wr]
  rw [WP.block_append_iff]
  refine WP.mono (loadFrom_ok (A := C0 e) x16b (by decide) (fun i hi => readable (by rw [wb]; exact inS hp (by omega)))
    fun i hi => by rw [mb]; exact lane _ (by omega)) fun c ⟨lc, gc, mc, vc, ec⟩ => ?_
  have x16c : c.gpr .x16 = e.gpr .x1 := by rw [gc _ (by decide), x16b]
  rw [WP.block_append_iff]
  refine WP.mono (saveG_ok x16c fun i hi => by rw [ec.wr, wb]; exact inS hp (by omega)) fun d ⟨sd, fd, cd⟩ => ?_
  have kd : Kept e d.mem := fun i hi => by
    have n := keptReg_ne i hi
    rw [sd i hi, gc _ (fun j hj => keptReg_low i hi j hj), gb _ n.1 n.2.1]
  rw [WP.block_append_iff]
  refine WP.mono (loadFrom_ok (p := e.gpr .x1) (A := C0 e) (a := 16) (n := 9) (by rw [cd.gpr]; exact x16c) (by decide)
    (fun i hi => readable (by rw [cd.wr, ec.wr, wb]; exact inS hp (by omega))) fun i hi => by
      rw [fd.readW (r := ⟨e.gpr .x1 + BitVec.ofNat 64 (8 * (16 + i)), 8⟩) (Region.contains_self _ _)
        (one (Offset.disjoint_base _ (by omega) (by omega))) (by decide), mc, mb]
      exact lane _ (by omega)) fun g ⟨lg, gg, mg, vg, eg⟩ => ?_
  refine wp_addImm (by decide) fun t₁ d₁ => wp_movz fun t₂ d₂ => ?_
  have x30 : t₂.gpr .x30 = e.gpr .x0 := by
    rw [d₂.other _ (by decide), d₁.gpr, gg _ (by decide), cd.gpr, gc _ (by decide), x17b]; exact BitVec.add_zero _
  have w₂ : t₂.wr = e.wr := by rw [d₂.wr, d₁.wr, eg.wr, cd.wr, ec.wr, wb]
  refine wp_str (a := e.gpr .x0 + BitVec.ofNat 64 32) ⟨by decide, by decide⟩ (by rw [x30]) (by rw [w₂]; exact inP hp (by decide))
    fun t d₃ => wp_nil ?_
  have m₂ : t₂.mem = d.mem := by rw [d₂.mem, d₁.mem, mg]
  have mt : t.mem = d.mem.writeW (e.gpr .x0 + BitVec.ofNat 64 32) (6 : BitVec 64) := by rw [d₃.mem, m₂, d₂.gpr]; rfl
  have ft : Frame [win e] d.mem t.mem := by
    rw [mt]; exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Offset.contains_base _ (by decide) (by decide))
  have fd' : Frame [X3.stR (e.gpr .x1)] s.mem d.mem := by
    rw [← mb, ← mc]
    exact fd.sub fun r hr => by
      rw [List.mem_singleton] at hr; subst hr; exact ⟨_, List.mem_singleton_self _, Region.sub_prefix (by decide)⟩
  have hd : Held e d := h.held.frame fd' (state_apart hp) (by rw [cd.sp, ec.sp, db.sp, da.sp]) (by rw [cd.wr, ec.wr, db.wr, da.wr])
  have far : ∀ o, 40 ≤ o → o + 8 ≤ 400 →
      t.mem.readW (e.gpr .x0 + BitVec.ofNat 64 o) 64 = s.mem.readW (e.gpr .x0 + BitVec.ofNat 64 o) 64 := fun o h1 h2 => by
    rw [mt, Mem.readW_writeW_sep (Offset.sep _ (by omega) (by omega) (by omega)) (by decide)]
    exact fd'.readW (r := pairR (e.gpr .x0)) (Offset.contains_base _ (by omega) (by omega)) (one hp.2.1) (by decide)
  have gt : ∀ r, r ≠ .x16 → r ≠ .x30 → t.gpr r = g.gpr r := fun r h1 h2 => by rw [d₃.gpr, d₂.other r h1, d₁.other r h2]
  have vt : t.v = s.v := by rw [d₃.vec, d₂.vec, d₁.vec, vg, cd.vec, vc, db.vec, da.vec]
  refine ⟨hd.frame ft (win_apart hp) (by rw [d₃.sp, d₂.sp, d₁.sp, eg.sp]) (by rw [d₃.wr, d₂.wr, d₁.wr, eg.wr]),
    kd.frame ft (kept_state (win_state hp)), pairs_iff.mp fun i hi => by rw [vt]; exact h.pairs i hi, fun i hi => ?_, ?_, ?_,
    fun j h0 hj r hr => ?_, fun j h0 hj r hr => ?_, ?_⟩
  · have hn := Scalar.lreg_ne i hi
    show t.gpr (lreg i) = (C0 e)[i]!.rotateRight (pend i)
    rw [gt _ hn.1 hn.2.2.1]
    rcases lreg_split hi with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
    · rw [gg _ fun q hq x => by have := Scalar.lreg_inj _ (by omega) _ (by omega) x; omega, cd.gpr]
      exact lc j hj
    · exact lg j hj
  · rw [d₃.gpr, x30]; exact (BitVec.add_zero _).symm
  · rw [mt]; exact Mem.readW_writeW_self64 _ _ _
  · rw [far _ (by omega) (by omega)]; exact hV j h0 hj r hr
  · rw [far _ (by omega) (by omega)]; exact h.tabG j h0 hj r hr
  · rw [gt _ (by decide) (by decide), gg _ (by decide), cd.gpr, gc _ (by decide), gb _ (by decide) (by decide)]

theorem enterAll_ok {e : State} (hp : K.pre e) : WP isa enterAll e (LInv e 0) := by
  refine WP.seq (WP.mono (enter_ok hp) fun s h => WP.seq (WP.mono ?_ fun t (h : Entered e t ∧ TabV e (b0 e) 0 t.mem) =>
    enterThird_ok hp h.1 h.2))
  have ev : isa.eval (.zero .x .x3) s = some (e.gpr .x3 == 0) := by
    show VG.AArch64.eval (.zero .x .x3) s = _
    rw [eval_zero, h.gpr _ (by decide)]
  refine WP.ite (M := isa) (b := e.gpr .x3 == 0) ev (fun hb => ?_) fun hb => ?_
  · have : b0 e = 12 * 0 := by simp only [b0, base]; rw [ite_eq_left (by simpa using hb)]
    rw [this]; exact rcVec_ok hp h (by decide)
  · have : b0 e = 12 * 1 := by simp only [b0, base]; rw [ite_eq_right (by simpa using hb)]
    rw [this]; exact rcVec_ok hp h (by decide)

/-! ## The exit -/

/-- With the pointers read back. -/
structure P1 (e s : State) : Prop where
  held : Held e s
  kept : Kept e s.mem
  pairs : Pairs s (go (b0 e) 12 (A0 e 0)) (go (b0 e) 12 (A0 e 1))
  third : ∀ i < 25, s.gpr (lreg i) = (keccakF (C0 e))[i]!.rotateRight (pend i)
  x28 : s.gpr .x28 = e.gpr .x28
  x16 : s.gpr .x16 = e.gpr .x1
  x17 : s.gpr .x17 = e.gpr .x0

/-- With the third state stored and the general registers restored. -/
structure P2 (e s : State) : Prop where
  sp : s.sp = e.sp
  wr : s.wr = e.wr
  x0 : s.gpr .x0 = e.gpr .x0
  x2 : s.gpr .x2 = e.gpr .x2
  gpr : ∀ r ∈ preserved, s.gpr r = e.gpr r
  saved : SavedV e.v s.mem (e.gpr .x2)
  pairs : Pairs s (go (b0 e) 12 (A0 e 0)) (go (b0 e) 12 (A0 e 1))
  st : stateAt s.mem (e.gpr .x1) = keccakF (C0 e)

/-- On exit. -/
structure Done (e s : State) : Prop where
  sp : s.sp = e.sp
  gpr : ∀ r ∈ preserved, s.gpr r = e.gpr r
  v : ∀ r ∈ preservedV, s.v r = e.v r
  pair : PairAt s.mem (e.gpr .x0) (go (b0 e) 12 (A0 e 0)) (go (b0 e) 12 (A0 e 1))
  st : stateAt s.mem (e.gpr .x1) = keccakF (C0 e)

/-- The steps of `leave`. -/
def l1 : List Instr := [.subImm .x .x17 .x30 288, .ldr .x .x16 .x17 336]
def l2 : List Instr := storeFrom 16 9 ++ restoreG ++ storeFrom 0 16 ++ ([.addImm .x .x0 .x17 0, .ldr .x .x2 .x0 344] : List Instr)
def l3 : List Instr := Impl.Sha3.AArch64.Neon.Pair.store .x0 ++ Impl.Sha3.AArch64.Sha3.Vector.restore .x2 0

theorem leave_eq : leave = l1 ++ (l2 ++ l3) := rfl

theorem l1_ok {e s : State} (hp : K.pre e) (h : LInv e 6 s) : WP isa (.block l1) s (P1 e) := by
  refine wp_subImm (by decide) fun t d => ?_
  have x17 : t.gpr .x17 = e.gpr .x0 := by rw [d.gpr, h.x30]; exact BitVec.add_sub_cancel _ _
  refine wp_ldr (a := e.gpr .x0 + BitVec.ofNat 64 336) ⟨by decide, by decide⟩ (by rw [x17])
    (readable (by rw [d.wr, h.held.wr]; exact inP hp (by decide))) fun u c => wp_nil ?_
  have m : u.mem = s.mem := by rw [c.mem, d.mem]
  have o : ∀ r, r ≠ .x16 → r ≠ .x17 → u.gpr r = s.gpr r := fun r h1 h2 => by rw [c.other r h1, d.other r h2]
  refine ⟨⟨by rw [c.sp, d.sp, h.held.sp], by rw [c.wr, d.wr, h.held.wr], by rw [m]; exact h.held.x1, by rw [m]; exact h.held.x2,
    by rw [m]; exact h.held.saved⟩, by rw [m]; exact h.kept, fun i hi => by rw [c.vec, d.vec]; exact pairs_iff.mpr h.pairs i hi,
    fun i hi => ?_, by rw [o _ (by decide) (by decide), h.x28], by rw [c.gpr, d.mem, h.held.x1], by rw [c.other _ (by decide), x17]⟩
  have hn := Scalar.lreg_ne i hi
  have := h.third i hi
  rw [show 4 * 6 = 24 from rfl, go_all] at this
  rw [o _ hn.1 hn.2.1]; exact this

theorem l2_ok {e s : State} (hp : K.pre e) (h : P1 e s) : WP isa (.block l2) s (P2 e) := by
  unfold l2
  simp only [List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (storeFrom_ok (A := keccakF (C0 e)) h.x16 (by decide) (fun i hi => by rw [h.held.wr]; exact inS hp (by omega))
    fun i hi => h.third _ (by omega)) fun a ⟨ra, fa, ga, va, ea⟩ => ?_
  have ka : Kept e a.mem := h.kept.frame fa (Offset.base_disjoint _ (by decide) (by decide))
  have x16a : a.gpr .x16 = e.gpr .x1 := by rw [ga _ (by decide), h.x16]
  rw [WP.block_append_iff]
  refine WP.mono (restoreG_ok x16a (fun i hi => readable (by rw [ea.wr, h.held.wr]; exact inS hp (by omega))) ka)
    fun b ⟨rb, gb, mb, vb, eb⟩ => ?_
  have x16b : b.gpr .x16 = e.gpr .x1 := by rw [gb _ (by decide), x16a]
  rw [WP.block_append_iff]
  refine WP.mono (storeFrom_ok (A := keccakF (C0 e)) x16b (by decide)
    (fun i hi => by rw [eb.wr, ea.wr, h.held.wr]; exact inS hp (by omega)) fun i hi => by
      rw [gb _ fun j hj x => keptReg_low j hj i hi x.symm, ga _ fun j hj x => by
        have := Scalar.lreg_inj _ (by omega) _ (by omega) x; omega]
      exact h.third _ (by omega)) fun c ⟨rc, fc, gc, vc, ec⟩ => ?_
  have x17c : c.gpr .x17 = e.gpr .x0 := by rw [gc _ (by decide), gb _ (by decide), ga _ (by decide), h.x17]
  have fs : Frame [X3.stR (e.gpr .x1)] s.mem c.mem := by
    refine (fa.sub ?_).trans ((by rw [← mb]; exact fc : Frame _ a.mem c.mem).sub ?_)
    · intro r hr; rw [List.mem_singleton] at hr; subst hr
      exact ⟨_, List.mem_singleton_self _, Offset.sub_base _ (by decide)⟩
    · intro r hr; rw [List.mem_singleton] at hr; subst hr
      exact ⟨_, List.mem_singleton_self _, Offset.sub_base _ (by decide)⟩
  have hc : Held e c := h.held.frame fs (state_apart hp) (by rw [ec.sp, eb.sp, ea.sp]) (by rw [ec.wr, eb.wr, ea.wr])
  refine wp_addImm (by decide) fun t₁ d₁ => ?_
  have x0 : t₁.gpr .x0 = e.gpr .x0 := by rw [d₁.gpr, x17c]; exact BitVec.add_zero _
  refine wp_ldr (a := e.gpr .x0 + BitVec.ofNat 64 344) ⟨by decide, by decide⟩ (by rw [x0])
    (readable (by rw [d₁.wr, hc.wr]; exact inP hp (by decide))) fun t d => wp_nil ?_
  have mt : t.mem = c.mem := by rw [d.mem, d₁.mem]
  refine ⟨by rw [d.sp, d₁.sp, hc.sp], by rw [d.wr, d₁.wr, hc.wr], by rw [d.other _ (by decide), x0],
    by rw [d.gpr, d₁.mem, hc.x2], fun r hr => ?_, by rw [mt]; exact hc.saved, fun i hi => by
      rw [d.vec, d₁.vec, vc, vb, va]; exact h.pairs i hi, Vector.ext fun i hi => ?_⟩
  · have n : r ≠ .x0 ∧ r ≠ .x2 ∧ ∀ i < 16, r ≠ lreg (0 + i) :=
      (show ∀ r ∈ preserved, r ≠ .x0 ∧ r ≠ .x2 ∧ ∀ i < 16, r ≠ lreg (0 + i) by decide) r hr
    rw [d.other r n.2.1, d₁.other r n.1, gc r n.2.2]
    by_cases h28 : r = .x28
    · subst h28; rw [gb _ (by decide), ga _ (by decide), h.x28]
    · obtain ⟨i, hi, rfl⟩ := Scalar.keptReg_all r hr h28
      exact rb i hi
  · rw [← getElem!_eq _ hi, ← getElem!_eq _ hi, Sha3.Vector.state_lane _ _ hi, mt]
    rcases lreg_split hi with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
    · exact rc j hj
    · rw [fc.readW (r := ⟨e.gpr .x1 + BitVec.ofNat 64 (8 * (16 + j)), 8⟩) (Region.contains_self _ _)
        (one (Offset.disjoint _ (by omega) (by omega) (by omega))) (by decide), mb]
      exact ra j hj

theorem l3_ok {e s : State} (hp : K.pre e) (h : P2 e s) : WP isa (.block l3) s (Done e) := by
  unfold l3
  rw [WP.block_append_iff]
  refine WP.mono (Neon.store_ok h.x0 h.pairs fun i hi => by rw [h.wr]; exact inP hp (by omega)) fun t ⟨c, p, f⟩ => ?_
  exact WP.mono (Sha3.Vector.restore_ok (q := e.gpr .x2) (by decide) (by decide) (by rw [c.gpr, h.x2]; simp)
    (fun i hi => readable (by rw [c.wr, h.wr]; exact inW hp (by omega))) (h.saved.frame f (one hp.2.2.1.symm))) fun u ⟨d, v⟩ =>
    ⟨by rw [d.sp, c.sp, h.sp], fun r hr => by rw [d.gpr, c.gpr]; exact h.gpr r hr, v, by rw [d.mem]; exact p, by
      rw [d.mem, stateAt_frame f (one hp.2.1.symm)]; exact h.st⟩

theorem leave_ok {e s : State} (hp : K.pre e) (h : LInv e 6 s) : WP isa (.block leave) s (Done e) := by
  rw [leave_eq, WP.block_append_iff]
  refine WP.mono (l1_ok hp h) fun s₁ h₁ => ?_
  rw [WP.block_append_iff]
  exact WP.mono (l2_ok hp h₁) fun s₂ h₂ => l3_ok hp h₂

theorem correct (s : State) (hp : K.pre s) : ∃ tr t, Exec isa code s tr t ∧ abiPreserved s t ∧ K.post s t := by
  refine WP.seq (WP.mono (enterAll_ok hp) fun _ h => WP.seq (WP.mono (loop_ok hp h) fun _ h => WP.mono (leave_ok hp h) fun t h => ?_))
  have hA := stateX2_of_pairAt h.pair
  exact ⟨⟨h.gpr, h.sp, fun r hr => by rw [h.v r hr]⟩, hA.1, hA.2, h.st⟩

/-! ## Constant time -/

theorem rel {e₁ e₂ : State} (hp₁ : K.pre e₁) (hp₂ : K.pre e₂) (pub : K.pub e₁ e₂) :
    RelCT isa (fun a b => a = e₁ ∧ b = e₂) code fun _ _ => True := by
  obtain ⟨h0, h1, h2, h3, hsp⟩ := pub
  have sps : ∀ {a b}, Held e₁ a → Held e₂ b → a.sp = b.sp := fun ha hb => by rw [ha.sp, hb.sp, hsp]
  refine RelCT.seq (relBlock (F₁ := LInv e₁ 0) (F₂ := LInv e₂ 0) [.x0, .x1, .x2, .x3] ?_ ⟨_, by taint_decide⟩ ?_)
    (RelCT.seq (R := fun a b => LInv e₁ 6 a ∧ LInv e₂ 6 b) ?_ ?_)
  · rintro a b ⟨rfl, rfl⟩
    exact ⟨hsp, by simp [h0, h1, h2, h3]⟩
  · rintro a b ⟨rfl, rfl⟩
    exact ⟨enterAll_ok hp₁, enterAll_ok hp₂⟩
  · refine RelCT.mono (RelCT.loop (M := isa) (Q := fun a b => LInv e₁ 6 a ∧ LInv e₂ 6 b)
      (fun n a b => ∃ k, n = 6 - k ∧ k < 6 ∧ LInv e₁ k a ∧ LInv e₂ k b) (fun n => RelCT.exists_ fun k => ?_) 6)
      (fun a b h => ⟨0, rfl, by decide, h.1, h.2⟩) fun _ _ h => h
    refine RelCT.mono (relBlock (P := fun a b => n = 6 - k ∧ k < 6 ∧ LInv e₁ k a ∧ LInv e₂ k b)
      (F₁ := fun t => k < 6 ∧ n = 6 - k ∧ LInv e₁ (k + 1) t ∧ t.gpr .x16 = BitVec.ofNat 64 (6 - (k + 1)))
      (F₂ := fun t => LInv e₂ (k + 1) t ∧ t.gpr .x16 = BitVec.ofNat 64 (6 - (k + 1))) [.x30] ?_ ⟨_, by taint_decide⟩ ?_)
      (fun _ _ h => h) ?_
    · rintro a b ⟨_, _, ha, hb⟩
      exact ⟨sps ha.held hb.held, by simp [ha.x30, hb.x30, h0]⟩
    · rintro a b ⟨hn, hk, ha, hb⟩
      exact ⟨WP.mono (step_ok hp₁ hk ha) fun t h => ⟨hk, hn, h⟩, step_ok hp₂ hk hb⟩
    · rintro a b ⟨⟨hk, hn, ha, xa⟩, hb, xb⟩
      rw [count_eval hk xa, count_eval hk xb]
      refine ⟨rfl, fun h => ?_, fun h => ⟨6 - (k + 1), by omega, k + 1, rfl, ?_, ha, hb⟩⟩
      · have h6 : k + 1 = 6 := by simpa using h
        rw [h6] at ha hb
        exact ⟨ha, hb⟩
      · have : ¬ k + 1 = 6 := by simpa using h
        omega
  · rw [leave_eq]
    refine RelCT.block_append (RelCT.seq (relBlock (F₁ := P1 e₁) (F₂ := P1 e₂) [.x30]
      (fun a b h => ⟨sps h.1.held h.2.held, by simp [h.1.x30, h.2.x30, h0]⟩)
      ⟨_, by taint_decide⟩ fun a b h => ⟨l1_ok hp₁ h.1, l1_ok hp₂ h.2⟩) ?_)
    refine RelCT.block_append (RelCT.seq (relBlock (F₁ := P2 e₁) (F₂ := P2 e₂) [.x16, .x17]
      (fun a b h => ⟨sps h.1.held h.2.held, by simp [h.1.x16, h.2.x16, h.1.x17, h.2.x17, h0, h1]⟩)
      ⟨_, by taint_decide⟩ fun a b h => ⟨l2_ok hp₁ h.1, l2_ok hp₂ h.2⟩) ?_)
    exact RelCT.mono (relBlock (F₁ := Done e₁) (F₂ := Done e₂) [.x0, .x2] (fun a b h => ⟨by rw [h.1.sp, h.2.sp, hsp], by
      simp [h.1.x0, h.2.x0, h.1.x2, h.2.x2, h0, h2]⟩) ⟨_, by taint_decide⟩ fun a b h => ⟨l3_ok hp₁ h.1, l3_ok hp₂ h.2⟩)
      (fun _ _ h => h) fun _ _ _ => trivial

theorem ct : ConstantTime isa K.pre K.pub code :=
  RelCT.constantTime (Q := fun _ _ => True) (RelCT.mono
    (RelCT.exists_ (α := {x : State × State // K.pre x.1 ∧ K.pre x.2 ∧ K.pub x.1 x.2}) fun x => rel x.2.1 x.2.2.1 x.2.2.2)
    (fun a b ⟨ps, pt, q⟩ => ⟨⟨(a, b), ps, pt, q⟩, rfl, rfl⟩) fun _ _ _ => trivial)

end VG.Proof.Sha3.AArch64.Hybrid.Half
