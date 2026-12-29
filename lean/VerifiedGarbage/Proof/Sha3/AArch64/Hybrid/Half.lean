module

public import VerifiedGarbage.Proof.Sha3.AArch64.Hybrid.X3
public import VerifiedGarbage.Proof.Sha3.AArch64.Hybrid.HalfRounds
public import VerifiedGarbage.Proof.AesGcm.AArch64.RelBase
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.AArch64.Lit
import VerifiedGarbage.Proof.Sha3.AArch64.RoundConstants
import VerifiedGarbage.Proof.Sha3.Lanes
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.AArch64.Simd64
import VerifiedGarbage.Proof.Framework.AArch64.SimdMem64
import VerifiedGarbage.Proof.Framework.AArch64.Call
import VerifiedGarbage.Proof.Sha3.AArch64.Scalar.Permute
import VerifiedGarbage.Proof.Sha3.AArch64.Hybrid.HalfLit
meta import VerifiedGarbage.Proof.Framework.AArch64.Lit
meta import VerifiedGarbage.Proof.AesGcm.AArch64.RelBase
meta import VerifiedGarbage.Proof.Sha3.AArch64.Hybrid.HalfLit

/-! # Half of Keccak-f[1600] on two states beside all of it on a third, on AArch64

`call_ok` and `call_rel` are what code that calls the rounds needs: what the call computes, and that it
leaks only the window's address and which half it does. -/

@[expose] public section

namespace VG.Proof.Sha3.AArch64.Hybrid.Half

open VG VG.AArch64
open VG.Impl.Sha3.AArch64.Hybrid.Half
open VG.Impl.Sha3.AArch64.Scalar (lreg keptReg)
open VG.Proof.Sha3.AArch64 VG.Proof.Sha3.AArch64.Neon VG.Proof.Sha3.AArch64.Rounds
open VG.Proof.Sha3.AArch64.Hybrid.X3 (readable one)
open VG.Proof.Sha3.AArch64.Scalar (wp_umov)
open VG.Proof.AesGcm.AArch64 (Eq2 TT rel_seq rel_taint rel_ite)
open VG.Spec.Sha3 (keccakF rnd RC)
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

/-! ## The loop -/

/-- The window at `p`, 6 of an iteration's, and that code may use it. -/
def winR (p : Addr) : Region := ⟨p, 336⟩
def Win (p : Addr) (wr : List Region) : Prop := ∀ k n, k + n ≤ 336 → InRegions wr (p + BitVec.ofNat 64 k) n

/-- The round constants for the general rounds from iteration `k` on, and for the vector rounds. -/
def TabG (p : Addr) (k : Nat) (m : Mem) : Prop := ∀ j, k ≤ j → j < 6 → ∀ r < 4,
  m.readW (p + BitVec.ofNat 64 (48 * j + (64 + 8 * r))) 64 = RC (4 * j + r)
def TabV (p : Addr) (b k : Nat) (m : Mem) : Prop := ∀ j, k ≤ j → j < 6 → ∀ r < 2,
  m.readW (p + BitVec.ofNat 64 (48 * j + (48 + 8 * r))) 64 = RC (b + 2 * j + r)

/-- What holds throughout, from the state `e`: the return address is in the window at `p`. -/
structure Base (e : State) (p : Addr) (s : State) : Prop where
  wr : s.wr = e.wr
  sp : s.sp = e.sp
  x28 : s.gpr .x28 = e.gpr .x28
  frame : Frame [winR p] e.mem s.mem
  link : s.mem.readW (p + BitVec.ofNat 64 40) 64 = e.gpr .x30

variable {e : State} {p : Addr} {b : Nat} {A B C : Spec.Sha3.State}

/-- Before iteration `k`. -/
structure LInv (e : State) (p : Addr) (b : Nat) (A B C : Spec.Sha3.State) (k : Nat) (s : State) : Prop where
  base : Base e p s
  pairs : Vec.Pairs 0 s (go b (2 * k) A) (go b (2 * k) B)
  third : Third 0 s (go 0 (4 * k) C)
  x30 : s.gpr .x30 = p + BitVec.ofNat 64 (48 * k)
  count : s.mem.readW (p + BitVec.ofNat 64 (48 * k + 32)) 64 = BitVec.ofNat 64 (6 - k)
  tabV : TabV p b k s.mem
  tabG : TabG p k s.mem

theorem step_ok {s : State} (hp : Win p e.wr) {k : Nat} (hk : k < 6) (h : LInv e p b A B C k s) :
    WP isa (.seq (.block rounds) (.block next)) s fun t =>
      LInv e p b A B C (k + 1) t ∧ t.gpr .x16 = BitVec.ofNat 64 (6 - (k + 1)) := by
  have wr := h.base.wr
  have at' : ∀ o, s.gpr .x30 + BitVec.ofNat 64 o = p + BitVec.ofNat 64 (48 * k + o) := fun o => by
    rw [h.x30, BitVec.add_assoc, ← BitVec.ofNat_add]
  refine WP.seq (WP.mono (rounds_ok (n := b + 2 * k) (m := 4 * k) h.pairs h.third ⟨?_, ?_, ?_⟩ ?_ ?_)
    fun t ⟨q, l, x, x28', wr', sp, f⟩ => ?_)
  · intro j hj; rw [at', wr]; exact hp _ _ (by omega)
  · intro j hj; rw [at']; exact readable (by rw [wr]; exact hp _ _ (by omega))
  · intro r hr; rw [at']; exact h.tabG k (Nat.le_refl _) hk r hr
  · rw [at']; exact readable (by rw [wr]; exact hp _ _ (by omega))
  · intro r hr; rw [at']; exact h.tabV k (Nat.le_refl _) hk r hr
  have eV : ∀ A, rnd (rnd (go b (2 * k) A) (b + 2 * k)) (b + 2 * k + 1) = go b (2 * (k + 1)) A := fun A => by
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, go_succ, go_succ, Nat.add_assoc]
  have eG : ∀ A, rnd (rnd (rnd (rnd (go 0 (4 * k) A) (4 * k)) (4 * k + 1)) (4 * k + 2)) (4 * k + 3) = go 0 (4 * (k + 1)) A := fun A => by
    rw [show 4 * (k + 1) = 4 * k + 1 + 1 + 1 + 1 by omega, go_succ, go_succ, go_succ, go_succ]
    simp only [Nat.zero_add]
  rw [eV, eV] at q
  rw [eG] at l
  rw [h.x30] at f
  have fp : Frame [winR p] s.mem t.mem := f.sub fun r hr => by
    rw [List.mem_singleton] at hr; subst hr
    exact ⟨_, List.mem_singleton_self _, Offset.sub_base _ (by omega)⟩
  have x30 : t.gpr .x30 = p + BitVec.ofNat 64 (48 * k) := x.trans h.x30
  have at'' : ∀ {u : State} o, u.gpr .x30 = t.gpr .x30 → u.gpr .x30 + BitVec.ofNat 64 o = p + BitVec.ofNat 64 (48 * k + o) :=
    fun o hu => by rw [hu, x30, BitVec.add_assoc, ← BitVec.ofNat_add]
  have sep : ∀ o, o + 8 ≤ 400 → o + 8 ≤ 48 * k ∨ 48 * k + 32 ≤ o →
      t.mem.readW (p + BitVec.ofNat 64 o) 64 = s.mem.readW (p + BitVec.ofNat 64 o) 64 := fun o h1 h2 =>
    f.readW (r := ⟨p + BitVec.ofNat 64 o, 8⟩) (Region.contains_self _ _)
      (one (Offset.disjoint _ (by omega) (by omega) (by omega))) (by decide)
  have wt : t.wr = e.wr := wr'.trans wr
  unfold next
  refine wp_ldr (a := p + BitVec.ofNat 64 (48 * k + 32)) ⟨by decide, by decide⟩ (at'' _ rfl)
    (readable (by rw [wt]; exact hp _ _ (by omega))) fun t₁ d₁ => wp_subImm (by decide) fun t₂ d₂ =>
    wp_str (a := p + BitVec.ofNat 64 (48 * k + 80)) ⟨by decide, by decide⟩
      (at'' _ (by rw [d₂.other _ (by decide), d₁.other _ (by decide)])) (by rw [d₂.wr, d₁.wr, wt]; exact hp _ _ (by omega))
    fun t₃ d₃ => wp_addImm (by decide) fun t₄ d₄ => wp_nil ?_
  have x16 : t₂.gpr .x16 = BitVec.ofNat 64 (6 - (k + 1)) := by
    rw [d₂.gpr, d₁.gpr, sep _ (by omega) (by omega), h.count]
    have : ∀ k < 6, BitVec.ofNat 64 (6 - k) - BitVec.ofNat 64 1 = BitVec.ofNat 64 (6 - (k + 1)) := by decide
    exact this k hk
  have m₄ : t₄.mem = t.mem.writeW (p + BitVec.ofNat 64 (48 * k + 80)) (BitVec.ofNat 64 (6 - (k + 1))) := by
    rw [d₄.mem, d₃.mem, x16, d₂.mem, d₁.mem]
  have f₄ : Frame [winR p] t.mem t₄.mem := by
    rw [m₄]; exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Offset.contains_base _ (by omega) (by omega))
  have v₄ : t₄.v = t.v := by rw [d₄.vec, d₃.vec, d₂.vec, d₁.vec]
  have g₄ : ∀ r, r ≠ .x16 → r ≠ .x30 → t₄.gpr r = t.gpr r := fun r h1 h2 => by
    rw [d₄.other r h2, d₃.gpr, d₂.other r h1, d₁.other r h1]
  have keep : ∀ o, o + 8 ≤ 400 → o + 8 ≤ 48 * k ∨ 48 * k + 32 ≤ o → o + 8 ≤ 48 * k + 80 ∨ 48 * k + 88 ≤ o →
      t₄.mem.readW (p + BitVec.ofNat 64 o) 64 = s.mem.readW (p + BitVec.ofNat 64 o) 64 := fun o h1 h2 h3 => by
    rw [m₄, Mem.readW_writeW_sep (Offset.sep _ (by omega) (by omega) (by omega)) (by decide), sep _ h1 h2]
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_⟩, fun i hi => by rw [v₄]; exact q i hi, fun i hi => ?_, ?_, ?_, fun j h1 h2 r hr => ?_,
    fun j h1 h2 r hr => ?_⟩, by rw [d₄.other _ (by decide), d₃.gpr, x16]⟩
  · rw [d₄.wr, d₃.wr, d₂.wr, d₁.wr, wt]
  · rw [d₄.sp, d₃.sp, d₂.sp, d₁.sp, sp, h.base.sp]
  · rw [g₄ _ (by decide) (by decide), x28', h.base.x28]
  · exact (h.base.frame.trans fp).trans f₄
  · rw [keep _ (by omega) (by omega) (by omega)]; exact h.base.link
  · have hn := Scalar.reg_ne' 0 hi
    rw [g₄ _ hn.1 hn.2.2.1]; exact l i hi
  · rw [d₄.gpr, d₃.gpr, at'' _ (by rw [d₂.other _ (by decide), d₁.other _ (by decide)]), Nat.mul_add, Nat.mul_one]
  · rw [m₄, show 48 * (k + 1) + 32 = 48 * k + 80 by omega]; exact Mem.readW_writeW_self64 _ _ _
  · rw [keep _ (by omega) (by omega) (by omega)]; exact h.tabV j (by omega) h2 r hr
  · rw [keep _ (by omega) (by omega) (by omega)]; exact h.tabG j (by omega) h2 r hr

theorem count_eval {s : State} {k : Nat} (hk : k < 6) (h : s.gpr .x16 = BitVec.ofNat 64 (6 - (k + 1))) :
    isa.eval (.nonzero .x .x16) s = some (decide (k + 1 ≠ 6)) := by
  show VG.AArch64.eval (.nonzero .x .x16) s = _
  rw [eval_nonzero, h]
  have : ∀ k < 6, (BitVec.ofNat 64 (6 - (k + 1)) != 0) = decide (k + 1 ≠ 6) := by decide
  rw [this k hk]

theorem loop_ok {s : State} (hp : Win p e.wr) (h : LInv e p b A B C 0 s) :
    WP isa (.loop (.seq (.block rounds) (.block next)) (.nonzero .x .x16)) s (LInv e p b A B C 6) := by
  refine WP.loop (M := isa) (fun n t => ∃ k < 6, n = 6 - k ∧ LInv e p b A B C k t) ?_ 6 s ⟨0, by decide, rfl, h⟩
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

theorem rcCopy_ok {s : State} {p : Addr} (h0 : s.gpr .x17 = p) (h16 : s.gpr .x16 = s.syms sym) {src dst : Nat → Nat} {n : Nat}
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
      rw [ite_eq_left ⟨by omega, by omega⟩, show t.gpr .x17 = p by rw [c.gpr, h0]]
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

/-! ## Before the loop -/

/-- The window's address in `x17`. -/
structure S0 (e : State) (p : Addr) (s : State) : Prop where
  gpr : ∀ r, r ≠ .x17 → s.gpr r = e.gpr r
  x17 : s.gpr .x17 = p
  mem : s.mem = e.mem
  v : s.v = e.v
  wr : s.wr = e.wr
  sp : s.sp = e.sp

/-- The states still in their registers, the return address and the general rounds' constants in the window. -/
structure S1 (e : State) (p : Addr) (s : State) : Prop where
  gpr : ∀ r, r ≠ .x16 → r ≠ .x17 → s.gpr r = e.gpr r
  x17 : s.gpr .x17 = p
  v : ∀ v, v ≠ .v31 → s.v v = e.v v
  wr : s.wr = e.wr
  sp : s.sp = e.sp
  frame : Frame [winR p] e.mem s.mem
  link : s.mem.readW (p + BitVec.ofNat 64 40) 64 = e.gpr .x30
  flag : s.mem.readW (p + BitVec.ofNat 64 32) 64 = e.mem.readW (p + BitVec.ofNat 64 32) 64
  tabG : TabG p 0 s.mem

/-- With which half it is in `x16`. -/
def S2 (e : State) (p : Addr) (s : State) : Prop :=
  S1 e p s ∧ s.gpr .x16 = e.mem.readW (p + BitVec.ofNat 64 32) 64

theorem dst_win {m m' : Mem} {dst : Nat → Nat} {n : Nat} (hd : ∀ i < n, dst i + 16 ≤ 336)
    (f : Frame ((List.range n).map fun i => ⟨p + BitVec.ofNat 64 (dst i), 16⟩) m m') : Frame [winR p] m m' :=
  f.sub fun r hr => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
    exact ⟨_, List.mem_singleton_self _, Offset.sub_base _ (hd i (List.mem_range.mp hi))⟩

/-- A word of the window that copying constants does not write. -/
theorem dst_sep {m m' : Mem} {dst : Nat → Nat} {n o : Nat} (ho : o + 8 ≤ 336)
    (hd : ∀ i < n, dst i + 16 ≤ 336 ∧ (o + 8 ≤ dst i ∨ dst i + 16 ≤ o))
    (f : Frame ((List.range n).map fun i => ⟨p + BitVec.ofNat 64 (dst i), 16⟩) m m') :
    m'.readW (p + BitVec.ofNat 64 o) 64 = m.readW (p + BitVec.ofNat 64 o) 64 :=
  f.readW (r := ⟨p + BitVec.ofNat 64 o, 8⟩) (Region.contains_self _ _) (fun R hR => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hR
    have := hd i (List.mem_range.mp hi)
    exact Offset.disjoint _ (by omega) (by omega) (by omega)) (by decide)

/-- `adrp`/`add` of the table. -/
theorem wp_adr {is : List Instr} {s : State} {Q : State → Prop}
    (k : ∀ t, Upd s t .x16 (s.syms sym) → t.syms = s.syms → WP isa (.block is) t Q) :
    WP isa (.block (.adrSym .x16 sym :: is)) s Q :=
  WP.cons (s' := s.write .x .x16 (s.syms sym)) rfl (k _ (Upd.write64 _ _ _) rfl)

theorem s0_ok (hv : vdword (e.v .v31) 0 = p) : WP isa (.block [.umov .x .x17 .v31 0]) e (S0 e p) :=
  wp_umov fun _ d => wp_nil ⟨d.other, d.gpr.trans hv, d.mem, d.vec, d.wr, d.sp⟩

theorem gen_dst : ∀ i < 12, 64 + 48 * (i / 2) + 16 * (i % 2) + 16 ≤ 336 ∧ (64 + 48 * (i / 2) + 16 * (i % 2)) % 16 = 0 := by
  decide

theorem s1_ok {s : State} (hp : Win p e.wr) (h : S0 e p s) : WP isa (.block entry) s (S1 e p) := by
  unfold entry
  simp only [List.cons_append, List.nil_append]
  refine wp_str (a := p + BitVec.ofNat 64 40) ⟨by decide, by decide⟩ (by rw [h.x17]) (by rw [h.wr]; exact hp _ _ (by decide))
    fun t d => wp_adr fun u c cs => ?_
  have hm : u.mem = e.mem.writeW (p + BitVec.ofNat 64 40) (e.gpr .x30) := by
    rw [c.mem, d.mem, h.mem, h.gpr _ (by decide)]
  have gu : ∀ r, r ≠ .x16 → u.gpr r = s.gpr r := fun r hr => by rw [c.other r hr, d.gpr]
  have wu : u.wr = e.wr := by rw [c.wr, d.wr, h.wr]
  refine WP.mono (rcCopy_ok (p := p) (by rw [gu _ (by decide), h.x17]) (by rw [c.gpr, cs]) (src := id)
    (dst := fun i => 64 + 48 * (i / 2) + 16 * (i % 2)) (n := 12) (fun i hi => hi) gen_dst (by decide)
    fun i hi => by rw [wu]; exact hp _ _ (gen_dst i hi).1) fun w ⟨k, f, T⟩ => ?_
  have fu : Frame [winR p] e.mem u.mem := by
    rw [hm]; exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Offset.contains_base _ (by decide) (by decide))
  have low : ∀ o, o + 8 ≤ 64 → w.mem.readW (p + BitVec.ofNat 64 o) 64 = u.mem.readW (p + BitVec.ofNat 64 o) 64 := fun o ho =>
    dst_sep (by omega) (fun i hi => ⟨(gen_dst i hi).1, by omega⟩) f
  refine ⟨fun r h1 h2 => by rw [k.gpr, gu r h1, h.gpr r h2], by rw [k.gpr, gu _ (by decide), h.x17],
    fun v hv => by rw [k.v v hv, c.vec, d.vec, h.v], by rw [k.wr, wu], by rw [k.sp, c.sp, d.sp, h.sp],
    fu.trans (dst_win (fun i hi => (gen_dst i hi).1) f), ?_, ?_, fun j _ hj r hr => ?_⟩
  · rw [low _ (by decide), hm]; exact Mem.readW_writeW_self64 _ _ _
  · rw [low _ (by decide), hm]
    exact Mem.readW_writeW_sep (Offset.sep _ (by omega) (by omega) (by omega)) (by decide)
  · have := T (2 * j + r / 2) (by omega) (r % 2) (by omega)
    simp only [id] at this
    rw [show 64 + 48 * ((2 * j + r / 2) / 2) + 16 * ((2 * j + r / 2) % 2) + 8 * (r % 2) = 48 * j + (64 + 8 * r) by omega,
      show 2 * (2 * j + r / 2) + r % 2 = 4 * j + r by omega] at this
    exact this

theorem s2_ok {s : State} (hp : Win p e.wr) (h : S1 e p s) : WP isa (.block [.ldr .x .x16 .x17 32]) s (S2 e p) := by
  refine wp_ldr (a := p + BitVec.ofNat 64 32) ⟨by decide, by decide⟩ (by rw [h.x17])
    (readable (by rw [h.wr]; exact hp _ _ (by decide))) fun t d => wp_nil ⟨⟨fun r h1 h2 => by rw [d.other r h1, h.gpr r h1 h2],
      by rw [d.other _ (by decide), h.x17], fun v hv => by rw [d.vec, h.v v hv], by rw [d.wr, h.wr], by rw [d.sp, h.sp],
      by rw [d.mem]; exact h.frame, by rw [d.mem]; exact h.link, by rw [d.mem]; exact h.flag, by rw [d.mem]; exact h.tabG⟩,
      by rw [d.gpr, h.flag]⟩

theorem rcVec_ok {s : State} (hp : Win p e.wr) (h : S1 e p s) {b : Nat} (hb : b < 2) :
    WP isa (.block (([.adrSym .x16 sym] : List Instr) ++ rcVec b)) s fun t => S1 e p t ∧ TabV p (12 * b) 0 t.mem := by
  simp only [List.cons_append, List.nil_append]
  refine wp_adr fun u c cs => ?_
  have gu : ∀ r, r ≠ .x16 → u.gpr r = s.gpr r := c.other
  refine WP.mono (rcCopy_ok (p := p) (by rw [gu _ (by decide), h.x17]) (by rw [c.gpr, cs]) (src := (6 * b + ·))
    (dst := (48 + 48 * ·)) (n := 6) (fun i hi => by omega) (fun i hi => by constructor <;> omega) (fun i hi j hj => by omega)
    fun i hi => by rw [c.wr, h.wr]; exact hp _ _ (by omega)) fun d ⟨k, f, T⟩ => ?_
  rw [c.mem] at f
  have low : ∀ o, o + 8 ≤ 48 → d.mem.readW (p + BitVec.ofNat 64 o) 64 = s.mem.readW (p + BitVec.ofNat 64 o) 64 := fun o ho =>
    dst_sep (by omega) (fun i hi => ⟨by omega, by omega⟩) f
  refine ⟨⟨fun r h1 h2 => by rw [k.gpr, gu r h1, h.gpr r h1 h2], by rw [k.gpr, gu _ (by decide), h.x17],
    fun v hv => by rw [k.v v hv, c.vec, h.v v hv], by rw [k.wr, c.wr, h.wr], by rw [k.sp, c.sp, h.sp],
    h.frame.trans (dst_win (fun i hi => by omega) f), by rw [low _ (by decide)]; exact h.link,
    by rw [low _ (by decide)]; exact h.flag, fun j h0 hj r hr => ?_⟩, fun j _ hj r hr => ?_⟩
  · rw [dst_sep (by omega) (fun i hi => ⟨by omega, by omega⟩) f]
    exact h.tabG j h0 hj r hr
  · have := T j hj r hr
    rw [show 48 + 48 * j + 8 * r = 48 * j + (48 + 8 * r) by omega, show 2 * (6 * b + j) + r = 12 * b + 2 * j + r by omega] at this
    exact this

/-- Which half it is, by the word the caller put into the window. -/
abbrev bOf (e : State) (p : Addr) : Nat := base (e.mem.readW (p + BitVec.ofNat 64 32) 64)

/-- With both tables. -/
def S3 (e : State) (p : Addr) (s : State) : Prop := S1 e p s ∧ TabV p (bOf e p) 0 s.mem

theorem flag_eval {s : State} (h : S2 e p s) :
    isa.eval (.zero .x .x16) s = some (e.mem.readW (p + BitVec.ofNat 64 32) 64 == 0) := by
  show VG.AArch64.eval (.zero .x .x16) s = _
  rw [eval_zero, h.2]

theorem s3_ok {s : State} (hp : Win p e.wr) (h : S2 e p s) :
    WP isa (.ite (.zero .x .x16) (.block (([.adrSym .x16 sym] : List Instr) ++ rcVec 0))
      (.block (([.adrSym .x16 sym] : List Instr) ++ rcVec 1))) s (S3 e p) := by
  refine WP.ite (M := isa) (b := e.mem.readW (p + BitVec.ofNat 64 32) 64 == 0) (flag_eval h) (fun hb => ?_) fun hb => ?_
  · have : bOf e p = 12 * 0 := by simp only [bOf, base]; rw [ite_eq_left (by simpa using hb)]
    unfold S3; rw [this]; exact rcVec_ok hp h.1 (by decide)
  · have : bOf e p = 12 * 1 := by simp only [bOf, base]; rw [ite_eq_right (by simpa using hb)]
    unfold S3; rw [this]; exact rcVec_ok hp h.1 (by decide)

theorem start_ok {s : State} (hp : Win p e.wr) (hP : Vec.Pairs 0 e A B) (hC : Third 0 e C) (h : S3 e p s) :
    WP isa (.block start) s (LInv e p (bOf e p) A B C 0) := by
  obtain ⟨h, hV⟩ := h
  refine wp_addImm (by decide) fun t₁ d₁ => wp_movz fun t₂ d₂ => ?_
  have x30 : t₂.gpr .x30 = p := by
    rw [d₂.other _ (by decide), d₁.gpr, h.x17]; exact BitVec.add_zero _
  have w₂ : t₂.wr = e.wr := by rw [d₂.wr, d₁.wr, h.wr]
  refine wp_str (a := p + BitVec.ofNat 64 32) ⟨by decide, by decide⟩ (by rw [x30]) (by rw [w₂]; exact hp _ _ (by decide))
    fun t d₃ => wp_nil ?_
  have mt : t.mem = s.mem.writeW (p + BitVec.ofNat 64 32) (6 : BitVec 64) := by rw [d₃.mem, d₂.mem, d₁.mem, d₂.gpr]; rfl
  have far : ∀ o, 40 ≤ o → o + 8 ≤ 400 →
      t.mem.readW (p + BitVec.ofNat 64 o) 64 = s.mem.readW (p + BitVec.ofNat 64 o) 64 := fun o h1 h2 => by
    rw [mt, Mem.readW_writeW_sep (Offset.sep _ (by omega) (by omega) (by omega)) (by decide)]
  have gt : ∀ r, r ≠ .x16 → r ≠ .x30 → t.gpr r = s.gpr r := fun r h1 h2 => by rw [d₃.gpr, d₂.other r h1, d₁.other r h2]
  have vt : t.v = s.v := by rw [d₃.vec, d₂.vec, d₁.vec]
  refine ⟨⟨by rw [d₃.wr, w₂], by rw [d₃.sp, d₂.sp, d₁.sp, h.sp], by rw [gt _ (by decide) (by decide), h.gpr _ (by decide) (by decide)],
    h.frame.trans (by rw [mt]; exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Offset.contains_base _ (by decide) (by decide))),
    by rw [far _ (by decide) (by decide)]; exact h.link⟩, fun i hi => ?_, fun i hi => ?_, ?_, ?_, fun j h0 hj r hr => ?_, fun j h0 hj r hr => ?_⟩
  · rw [vt, h.v _ ((show ∀ i < 25, VG.Impl.Sha3.AArch64.Sha3.Vector.reg 0 i ≠ .v31 by decide) i hi)]; exact hP i hi
  · have hn := Scalar.reg_ne' 0 hi
    rw [gt _ hn.1 hn.2.2.1, h.gpr _ hn.1 hn.2.1]; exact hC i hi
  · rw [d₃.gpr, x30]; exact (BitVec.add_zero _).symm
  · rw [mt]; exact Mem.readW_writeW_self64 _ _ _
  · rw [far _ (by omega) (by omega)]; exact hV j h0 hj r hr
  · rw [far _ (by omega) (by omega)]; exact h.tabG j h0 hj r hr

/-! ## All of it -/

/-- What the function leaves, from `e`. -/
structure Out (e : State) (p : Addr) (A B C : Spec.Sha3.State) (s : State) : Prop where
  pairs : Vec.Pairs 0 s (go (bOf e p) 12 A) (go (bOf e p) 12 B)
  third : Third 0 s (keccakF C)
  x17 : s.gpr .x17 = p
  x28 : s.gpr .x28 = e.gpr .x28
  wr : s.wr = e.wr
  sp : s.sp = e.sp
  frame : Frame [winR p] e.mem s.mem

theorem out_ok {s : State} (hp : Win p e.wr) (h : LInv e p (bOf e p) A B C 6 s) :
    WP isa (.block leave) s fun t => Out e p A B C t ∧ t.gpr .x30 = e.gpr .x30 := by
  refine wp_subImm (by decide) fun t d => ?_
  have x17 : t.gpr .x17 = p := by rw [d.gpr, h.x30]; exact BitVec.add_sub_cancel _ _
  refine wp_ldr (a := p + BitVec.ofNat 64 40) ⟨by decide, by decide⟩ (by rw [x17])
    (readable (by rw [d.wr, h.base.wr]; exact hp _ _ (by decide))) fun u c => wp_nil ?_
  have m : u.mem = s.mem := by rw [c.mem, d.mem]
  have o : ∀ r, r ≠ .x30 → r ≠ .x17 → u.gpr r = s.gpr r := fun r h1 h2 => by rw [c.other r h1, d.other r h2]
  refine ⟨⟨fun i hi => by rw [c.vec, d.vec]; exact h.pairs i hi, fun i hi => ?_, by rw [c.other _ (by decide), x17],
    by rw [o _ (by decide) (by decide), h.base.x28], by rw [c.wr, d.wr, h.base.wr], by rw [c.sp, d.sp, h.base.sp],
    by rw [m]; exact h.base.frame⟩, by rw [c.gpr, d.mem, h.base.link]⟩
  have hn := Scalar.reg_ne' 0 hi
  have := h.third i hi
  rw [show 4 * 6 = 24 from rfl, go_all] at this
  rw [o _ hn.2.2.1 hn.2.1]; exact this

theorem code_ok (hv : vdword (e.v .v31) 0 = p) (hp : Win p e.wr) (hP : Vec.Pairs 0 e A B) (hC : Third 0 e C) :
    WP isa code e fun t => Out e p A B C t ∧ t.gpr .x30 = e.gpr .x30 :=
  WP.seq (WP.mono (s0_ok hv) fun _ h => WP.seq (WP.mono (s1_ok hp h) fun _ h => WP.seq (WP.mono (s2_ok hp h) fun _ h =>
    WP.seq (WP.mono (s3_ok hp h) fun _ h => WP.seq (WP.mono (start_ok hp hP hC h) fun _ h =>
      WP.seq (WP.mono (loop_ok hp h) fun _ h => out_ok hp h))))))

/-- What the function needs: the window's address in `v31`, the pair in the vector registers and the third state in the general ones. -/
structure Arg (p : Addr) (A B C : Spec.Sha3.State) (s : State) : Prop where
  v31 : vdword (s.v .v31) 0 = p
  win : Win p s.wr
  pairs : Vec.Pairs 0 s A B
  third : Third 0 s C

/-- What `call` needs: the window's address in `x17`, and the states. -/
structure In (p : Addr) (A B C : Spec.Sha3.State) (s : State) : Prop where
  x17 : s.gpr .x17 = p
  win : Win p s.wr
  pairs : Vec.Pairs 0 s A B
  third : Third 0 s C

theorem Arg.entry {s : State} (h : Arg p A B C s) : Arg p A B C s.callEntry :=
  ⟨h.v31, h.win, h.pairs, fun i hi => by
    have hn := Scalar.reg_ne' 0 hi
    rw [State.callEntry_gpr s (by simp only [linkRegs, List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨hn.1, hn.2.1, hn.2.2.1⟩)]
    exact h.third i hi⟩

/-- The window's address in `v31`. -/
structure Dupped (p : Addr) (A B C : Spec.Sha3.State) (s t : State) : Prop where
  arg : Arg p A B C t
  gpr : t.gpr = s.gpr
  mem : t.mem = s.mem
  wr : t.wr = s.wr
  sp : t.sp = s.sp

theorem dup_ok {s : State} (h : In p A B C s) : WP isa (.block [.vop (.dup .d2 .v31 .x17)]) s (Dupped p A B C s) :=
  Scalar.wp_dup fun t d => wp_nil ⟨⟨by rw [d.v, h.x17], by rw [d.env.wr]; exact h.win, fun i hi => by
    rw [d.other _ ((show ∀ i < 25, VG.Impl.Sha3.AArch64.Sha3.Vector.reg 0 i ≠ .v31 by decide) i hi)]; exact h.pairs i hi,
    fun i hi => by rw [d.gpr]; exact h.third i hi⟩, d.gpr, d.mem, d.env.wr, d.env.sp⟩

theorem call_ok {s : State} (h : In p A B C s) : WP isa call s (Out s p A B C) := by
  refine WP.seq (WP.mono (dup_ok h) fun u d => ?_)
  have g := d.arg.entry
  obtain ⟨tr, w, he, hw, h30⟩ := code_ok g.v31 g.win g.pairs g.third
  have hret : isa.ret u.callEntry w = some w := by
    simp only [isa, ret]
    rw [ite_eq_left h30]
  have hb : bOf u.callEntry p = bOf s p := by
    show base (u.mem.readW _ 64) = _
    rw [d.mem]
  exact ⟨_, w, Exec.call (call_callEntry u) he hret,
    ⟨hb ▸ hw.pairs, hw.third, hw.x17, (hw.x28.trans (State.callEntry_gpr u (by decide))).trans (by rw [d.gpr]), hw.wr.trans d.wr,
      hw.sp.trans d.sp, by rw [← d.mem]; exact hw.frame⟩⟩

/-! ## Constant time -/

theorem rel_call {n : String} {c : Prog isa} {σ₁ σ₂ : State} (h : RelCT isa (Eq2 σ₁.callEntry σ₂.callEntry) c TT) :
    RelCT isa (Eq2 σ₁ σ₂) (.call n c) TT := by
  intro s₁ s₂ t₁ t₂ s₁' s₂' hp e₁ e₂
  obtain ⟨rfl, rfl⟩ := hp
  cases e₁ with
  | call c₁ b₁ r₁ =>
    cases e₂ with
    | call c₂ b₂ r₂ =>
      rw [call_callEntry, Option.some.injEq] at c₁ c₂
      subst c₁ c₂
      exact ⟨by rw [(h _ _ _ _ _ _ ⟨rfl, rfl⟩ b₁ b₂).1], trivial⟩

theorem loop_rel {e₁ e₂ s₁ s₂ : State} {b₁ b₂ : Nat} {A₁ B₁ C₁ A₂ B₂ C₂ : Spec.Sha3.State} (hp₁ : Win p e₁.wr) (hp₂ : Win p e₂.wr)
    (sp : e₁.sp = e₂.sp) (h₁ : LInv e₁ p b₁ A₁ B₁ C₁ 0 s₁) (h₂ : LInv e₂ p b₂ A₂ B₂ C₂ 0 s₂) :
    RelCT isa (Eq2 s₁ s₂) (.loop (.seq (.block rounds) (.block next)) (.nonzero .x .x16)) TT := by
  refine RelCT.mono (RelCT.loop (M := isa) (Q := TT)
    (fun n a b => ∃ k, n = 6 - k ∧ k < 6 ∧ LInv e₁ p b₁ A₁ B₁ C₁ k a ∧ LInv e₂ p b₂ A₂ B₂ C₂ k b)
    (fun n => RelCT.exists_ fun k => ?_) 6)
    (fun a b h => by obtain ⟨rfl, rfl⟩ := h; exact ⟨0, rfl, by decide, h₁, h₂⟩) fun _ _ h => h
  refine RelCT.mono (X3.relBlock (P := fun a b => n = 6 - k ∧ k < 6 ∧ LInv e₁ p b₁ A₁ B₁ C₁ k a ∧ LInv e₂ p b₂ A₂ B₂ C₂ k b)
    (F₁ := fun t => k < 6 ∧ n = 6 - k ∧ LInv e₁ p b₁ A₁ B₁ C₁ (k + 1) t ∧ t.gpr .x16 = BitVec.ofNat 64 (6 - (k + 1)))
    (F₂ := fun t => LInv e₂ p b₂ A₂ B₂ C₂ (k + 1) t ∧ t.gpr .x16 = BitVec.ofNat 64 (6 - (k + 1))) [.x30] ?_ ⟨_, by taint_decide⟩ ?_)
    (fun _ _ h => h) ?_
  · rintro a b ⟨_, _, ha, hb⟩
    exact ⟨by rw [ha.base.sp, hb.base.sp, sp], by simp [ha.x30, hb.x30]⟩
  · rintro a b ⟨hn, hk, ha, hb⟩
    exact ⟨WP.mono (step_ok hp₁ hk ha) fun t h => ⟨hk, hn, h⟩, step_ok hp₂ hk hb⟩
  · rintro a b ⟨⟨hk, hn, ha, xa⟩, hb, xb⟩
    rw [count_eval hk xa, count_eval hk xb]
    refine ⟨rfl, fun _ => trivial, fun h => ⟨6 - (k + 1), by omega, k + 1, rfl, ?_, ha, hb⟩⟩
    have : ¬ k + 1 = 6 := by simpa using h
    omega

/-- The function leaks only the window's address and which half it does. -/
theorem code_rel {e₁ e₂ : State} {A₁ B₁ C₁ A₂ B₂ C₂ : Spec.Sha3.State} (h₁ : Arg p A₁ B₁ C₁ e₁) (h₂ : Arg p A₂ B₂ C₂ e₂)
    (sp : e₁.sp = e₂.sp) (hf : e₁.mem.readW (p + BitVec.ofNat 64 32) 64 = e₂.mem.readW (p + BitVec.ofNat 64 32) 64) :
    RelCT isa (Eq2 e₁ e₂) code TT := by
  refine rel_seq (rel_taint [] sp (by simp) ⟨_, by taint_decide⟩) (s0_ok h₁.v31) (s0_ok h₂.v31) fun a b ha hb => ?_
  refine rel_seq (rel_taint [.x17] (by rw [ha.sp, hb.sp, sp]) (by simp [ha.x17, hb.x17]) ⟨_, by taint_decide⟩)
    (s1_ok h₁.win ha) (s1_ok h₂.win hb) fun a b ha hb => ?_
  refine rel_seq (rel_taint [.x17] (by rw [ha.sp, hb.sp, sp]) (by simp [ha.x17, hb.x17]) ⟨_, by taint_decide⟩)
    (s2_ok h₁.win ha) (s2_ok h₂.win hb) fun a b ha hb => ?_
  have r17 : ∀ r ∈ [Reg.x17], a.gpr r = b.gpr r := by simp [ha.1.x17, hb.1.x17]
  have sab : a.sp = b.sp := by rw [ha.1.sp, hb.1.sp, sp]
  have t₀ : RelCT isa (Eq2 a b) (.block (([.adrSym .x16 sym] : List Instr) ++ rcVec 0)) TT := rel_taint [.x17] sab r17 ⟨_, by taint_decide⟩
  have t₁ : RelCT isa (Eq2 a b) (.block (([.adrSym .x16 sym] : List Instr) ++ rcVec 1)) TT := rel_taint [.x17] sab r17 ⟨_, by taint_decide⟩
  refine rel_seq (rel_ite (flag_eval ha) (by rw [flag_eval hb, hf]) (fun _ => t₀) fun _ => t₁) (s3_ok h₁.win ha) (s3_ok h₂.win hb) fun a b ha hb => ?_
  refine rel_seq (rel_taint [.x17] (by rw [ha.1.sp, hb.1.sp, sp]) (by simp [ha.1.x17, hb.1.x17]) ⟨_, by taint_decide⟩)
    (start_ok h₁.win h₁.pairs h₁.third ha) (start_ok h₂.win h₂.pairs h₂.third hb) fun a b ha hb => ?_
  refine rel_seq (loop_rel h₁.win h₂.win sp ha hb) (loop_ok h₁.win ha) (loop_ok h₂.win hb) fun a b ha hb => ?_
  exact rel_taint [.x30] (by rw [ha.base.sp, hb.base.sp, sp]) (by simp [ha.x30, hb.x30]) ⟨_, by taint_decide⟩

theorem call_rel {s₁ s₂ : State} {A₁ B₁ C₁ A₂ B₂ C₂ : Spec.Sha3.State} (h₁ : In p A₁ B₁ C₁ s₁) (h₂ : In p A₂ B₂ C₂ s₂)
    (sp : s₁.sp = s₂.sp) (hf : s₁.mem.readW (p + BitVec.ofNat 64 32) 64 = s₂.mem.readW (p + BitVec.ofNat 64 32) 64) :
    RelCT isa (Eq2 s₁ s₂) call TT :=
  rel_seq (rel_taint [.x17] sp (by simp [h₁.x17, h₂.x17]) ⟨_, by taint_decide⟩) (dup_ok h₁) (dup_ok h₂) fun u v hu hv =>
    rel_call (code_rel hu.arg.entry hv.arg.entry (by show u.sp = v.sp; rw [hu.sp, hv.sp, sp])
      (by show u.mem.readW _ 64 = v.mem.readW _ 64; rw [hu.mem, hv.mem, hf]))

/-! ## The callee-saved registers -/

theorem keptReg_ne : ∀ i < 10, keptReg i ≠ .x16 ∧ keptReg i ≠ .x17 ∧ keptReg i ≠ .x28 := by decide

theorem saveG_ok {s : State} {p : Addr} (h16 : s.gpr .x16 = p) (hin : ∀ i < 10, InRegions s.wr (p + BitVec.ofNat 64 (8 * i)) 8) :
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

theorem restoreG_ok {e s : State} {p : Addr} (h16 : s.gpr .x16 = p)
    (hin : ∀ i < 10, InRegions (s.rd ++ s.wr) (p + BitVec.ofNat 64 (8 * i)) 8)
    (h : ∀ i < 10, s.mem.readW (p + BitVec.ofNat 64 (8 * i)) 64 = e.gpr (keptReg i)) :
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
      wp_ldr (a := p + BitVec.ofNat 64 (8 * k)) ⟨by omega, by omega⟩
        (by rw [o _ fun i hi => (keptReg_ne i hi).1.symm, h16]) (by rw [c.rd, c.wr]; exact hin k (by omega)) fun w d =>
        wp_nil ⟨fun i hi => ?_, fun r hr => by rw [d.other r (hr k (by omega))]; exact o r hr, d.mem.trans m, d.vec.trans v,
          c.trans (.upd d)⟩
    by_cases hik : i = k
    · subst hik; rw [d.gpr, m]; exact h i (by omega)
    · rw [d.other _ fun x => hik (Scalar.keptReg_inj i (by omega) k (by omega) x)]
      exact g i (by omega)

end VG.Proof.Sha3.AArch64.Hybrid.Half
