module

public import VerifiedGarbage.Proof.Weierstrass.X86_64.Inv30.End
public import VerifiedGarbage.Proof.Weierstrass.X86_64.Inv52.Group
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd

/-!
# The P-384 AVX2 inversion on x86-64: the first group

The first group's 26 steps (`vg_inv6_ifma`'s, `Inv52.step_ok`) with one side item after each
(`Impl.Weierstrass.X86_64.Inv30.side1L`): pieces of the update (`upd_step`), `vg_inv6_ifma`'s
scalar items for `f_0⁻¹` and `γ` (`Inv52.sc1_ok`), and `f_h`, `g_h` from the updated limbs
(`fh_ok`). Each side item is a list of such parts (`ops`), run from a state `T` that counts
the pieces and scalar items done (`run_ops`); `Inv52.group_ok` puts the steps and the items
together (`group1_ok`).
-/

@[expose] public section

namespace VG.Proof.Weierstrass.X86_64.Inv30

open VG VG.X86_64 VG.Impl.Weierstrass.X86_64.Inv30
open VG.Impl.Weierstrass.X86_64.Inv52 (Cfg fr Rot group K60 CNT G0 FH GH FI GAM64 GAM128 G0B FIB U1 Q1 V1 R1 AOLD
  BOLD)
open VG.Proof.Divstep52 (Regs Word)

theorem sl52 : Inv52.sl = sl := rfl

/-- This frame holds `vg_inv6_ifma`'s, which is shorter. -/
theorem FrameOk.ifma {s : State} (h : FrameOk s) : Inv52.FrameOk s := by
  obtain ⟨r, hr, hc, hl⟩ := h
  refine ⟨r, hr, ?_, hl⟩
  unfold Region.Contains at hc ⊢
  simp only [FRAME, VG.Impl.Weierstrass.X86_64.Inv52.FRAME] at hc ⊢
  omega

theorem fq_sl (s : State) (o : Nat) {k : Nat} (hk : k < 4) :
    fq s o k = sl s.mem (s.gpr .rdi) (o + 8 * k) 64 := by
  rw [fq, qword256, show 64 * k = 8 * (8 * k) by omega, sl, sl, ← Offset.add_add]
  exact readW_extract _ _ (k := 8 * k) (n := 8) (by omega)

/-! ## The first group's state -/

/-- The 8-byte slots outside the first group's (`FH` to `GAM128`) and the limbs, as in `m0`. -/
def SlK1 (sp : Addr) (m0 : Mem) (s : State) : Prop :=
  ∀ o, (o + 8 ≤ FH ∨ GAM128 + 8 ≤ o) → (o + 32 ≤ XV ∨ XV + 32 * 13 ≤ o) → o < 2 ^ 32 →
    sl s.mem sp o 64 = sl m0 sp o 64

/-- The first group's side work: the update's inputs, `p` of its pieces done, and `i` of
`vg_inv6_ifma`'s scalar items (`Inv52.sc1`) with `f_h`, `g_h` in their slots. -/
def T (U : UIn) (f g0 fh gh : BitVec 64) (sp : Addr) (m0 : Mem) (p i : Nat) (s : State) : Prop :=
  Base U s ∧ Prog U p s ∧ Inv52.Sc1 f g0 fh gh sp i s ∧ SlK1 sp m0 s

/-- Limb `j` of lane `k` after the update. -/
def limU (U : UIn) (j k : Nat) : BitVec 64 := (U.W k).sum (j + 2) &&& wd (2 ^ 30 - 1)

/-- `f_h` (lane 0) or `g_h` (lane 1) after the update: bits 26 to 89 of its limbs 0–2. -/
def fhU (U : UIn) (k : Nat) : BitVec 64 := fhW (limU U 0 k) (limU U 1 k) (limU U 2 k)

theorem T_piece {U : UIn} {f g0 fh gh : BitVec 64} {sp : Addr} {m0 : Mem} {p i : Nat} {s : State}
    (h : T U f g0 fh gh sp m0 p i s) (hp : p < 14) :
    WP isa (.block (piece p)) s fun s' => T U f g0 fh gh sp m0 (p + 1) i s' ∧ s'.gpr = s.gpr := by
  obtain ⟨hB, hP, hS, hK⟩ := h
  have hsp : s.gpr .rdi = sp := hS.2.1
  refine (upd_step U hB hp hP).mono fun s' ⟨hB', hP', hv⟩ => ⟨⟨hB', hP', ?_, fun o h1 h2 h3 => ?_⟩, hv.1.gpr⟩
  · have g := hv.1.gpr
    refine Inv52.Sc1.of hS hB'.frame.ifma (by rw [g]) (by rw [g]) (by rw [g]) (by rw [g]) (by rw [g])
      fun o h1 h2 => ?_
    have e := hv.sl64 (o := o) (.inl (by simp only [GAM128, XV] at h2 ⊢; omega))
      (by simp only [GAM128] at h2; omega)
    rw [g, hsp] at e
    rw [sl52]; exact e
  · have e := hv.sl64 (o := o) h2 h3
    rw [hv.1.gpr, hsp] at e
    rw [e]; exact hK o h1 h2 h3

theorem T_sc {U : UIn} {f g0 fh gh : BitVec 64} {sp : Addr} {m0 : Mem} {p i : Nat} {s : State}
    (h : T U f g0 fh gh sp m0 p i s) (hi : i < 8) :
    WP isa (.block (Inv52.sc1.getD i [])) s fun s' =>
      T U f g0 fh gh sp m0 p (i + 1) s' ∧ Inv52.GKeep [.r13, .r14, .r15] s s' := by
  obtain ⟨hB, hP, hS, hK⟩ := h
  have hsp : s.gpr .rdi = sp := hS.2.1
  refine (Inv52.sc1_ok hi hS).mono fun s' ⟨hS', hV, hg, hsl⟩ => ?_
  have gdi : s'.gpr .rdi = s.gpr .rdi := hg _ (by decide)
  have sk : SKeep s s' := ⟨hV.1, hV.2.1, fun o k h1 h2 => by
    simp only [fq, gdi]
    rw [← sl52, hsl o 256 (by decide) (by omega) (.inr (by simp only [BIASV, GAM128] at h1 ⊢; omega))],
    gdi, hV.2.2.2.2.2⟩
  refine ⟨⟨hB.of_skeep sk, hP.of_skeep sk, hS', fun o h1 h2 h3 => ?_⟩, hg⟩
  have e := hsl o 64 (by decide) (by omega) (by
    rcases h1 with h | h
    · exact .inl (by simp only [FH, FI] at h ⊢; omega)
    · exact .inr h)
  rw [sl52, hsp] at e
  rw [e]; exact hK o h1 h2 h3

/-- `f_h` (`l = 0`, to `FH`) or `g_h` (`l = 1`, to `GH`) from the updated limbs. -/
theorem T_fh {U : UIn} {f g0 fh gh : BitVec 64} {sp : Addr} {m0 : Mem} {p : Nat} {s : State}
    (h : T U f g0 fh gh sp m0 p 5 s) (hp : 5 ≤ p) {l : Nat} (hl : l < 2) :
    WP isa (.block (fhItem l (if l = 0 then FH else GH))) s fun s' =>
      T U f g0 (if l = 0 then fhU U 0 else fh) (if l = 0 then gh else fhU U 1) sp m0 p 5 s' ∧
        Inv52.GKeep [.r13, .r14, .r15] s s' := by
  obtain ⟨hB, hP, hS, hK⟩ := h
  have hF := hB.frame
  simp only [Inv52.Sc1] at hS
  obtain ⟨-, hsp, h12, hg0, hfh, hgh, h13, hfi⟩ := hS
  have hd : (if l = 0 then FH else GH) + 8 ≤ FRAME := by split <;> decide
  refine (fh_ok hF (l := l) (by omega) hd).mono fun s' ⟨hm, hk⟩ => ?_
  have gdi : s'.gpr .rdi = s.gpr .rdi := hk.1 _ (by decide)
  have g : ∀ r, r ≠ .r14 → r ≠ .r15 → s'.gpr r = s.gpr r := fun r a b => hk.1 r (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨a, b⟩)
  have hdl : (if l = 0 then FH else GH) < 2 ^ 32 := by split <;> decide
  have wo : ∀ o n, n % 8 = 0 → o + n / 8 < 2 ^ 63 →
      (o + n / 8 ≤ (if l = 0 then FH else GH) ∨ (if l = 0 then FH else GH) + 8 ≤ o) →
      sl s'.mem (s.gpr .rdi) o n = sl s.mem (s.gpr .rdi) o n := fun o n hn h1 h2 => by
    rw [hm]; exact sl_write _ _ _ hn (by omega) (by omega) h2
  have hlim : ∀ j, j < 3 → lf s j l = limU U j l := fun j hj => by
    rw [lf, ← fq_sl s _ (by omega)]
    exact (hP l (by omega)).2.2.2.2.2.1 j (by omega) (by omega)
  have val : fhW (lf s 0 l) (lf s 1 l) (lf s 2 l) = fhU U l := by
    rw [hlim 0 (by decide), hlim 1 (by decide), hlim 2 (by decide)]; rfl
  have sk : SKeep s s' := ⟨hk.2.1, hk.2.2.1, fun o k h1 h2 => by
    simp only [fq, gdi]
    rw [wo o 256 (by decide) (by omega) (.inr (by split <;> simp only [BIASV, FH, GH] at h1 ⊢ <;> omega))],
    gdi, hk.2.2.2.2⟩
  have s8 : ∀ o, (o + 8 ≤ (if l = 0 then FH else GH) ∨ (if l = 0 then FH else GH) + 8 ≤ o) → o < 2 ^ 32 →
      sl s'.mem sp o 64 = sl s.mem sp o 64 := fun o h1 h2 => by
    rw [← hsp]; exact wo o 64 (by decide) (by omega) h1
  have hF' : FrameOk s' := hF.of_rdi gdi hk.2.2.2.2
  refine ⟨⟨hB.of_skeep sk, hP.of_skeep sk, ?_, fun o h1 h2 h3 => ?_⟩, fun r hr => g r ?_ ?_⟩
  · simp only [Inv52.Sc1]
    rcases (by omega : l = 0 ∨ l = 1) with rfl | rfl
    · simp only [↓reduceIte, sl52] at s8 hm ⊢
      refine ⟨hF'.ifma, gdi.trans hsp, by rw [g _ (by decide) (by decide)]; exact h12, ?_, ?_, ?_,
        by rw [g _ (by decide) (by decide)]; exact h13, ?_⟩
      · rw [s8 G0 (by decide) (by decide)]; exact hg0
      · rw [hm, hsp, sl, Mem.readW_writeW_self64, val]
      · rw [s8 GH (by decide) (by decide)]; exact hgh
      · rw [s8 FI (by decide) (by decide)]; exact hfi
    · simp only [Nat.one_ne_zero, ↓reduceIte, sl52] at s8 hm ⊢
      refine ⟨hF'.ifma, gdi.trans hsp, by rw [g _ (by decide) (by decide)]; exact h12, ?_, ?_, ?_,
        by rw [g _ (by decide) (by decide)]; exact h13, ?_⟩
      · rw [s8 G0 (by decide) (by decide)]; exact hg0
      · rw [s8 FH (by decide) (by decide)]; exact hfh
      · rw [hm, hsp, sl, Mem.readW_writeW_self64, val]
      · rw [s8 FI (by decide) (by decide)]; exact hfi
  · rw [s8 o (by split <;> simp only [FH, GH, GAM128] at h1 ⊢ <;> omega) h3]; exact hK o h1 h2 h3
  · exact fun e => hr (by simp [e])
  · exact fun e => hr (by simp [e])

/-- A step keeps the side work's state. -/
theorem T_step {U : UIn} {f g0 fh gh : BitVec 64} {sp : Addr} {m0 : Mem} {p i : Nat} {s0 s : State}
    {w : Regs Word} {a : Nat} {r : Rot} (h : T U f g0 fh gh sp m0 p i s) (hC : Inv52.C1 s0 w a r s) :
    WP isa (.block r.step.1) s fun s' => T U f g0 fh gh sp m0 p i s' ∧ Inv52.C1 s0 w (a + 1) r.step.2 s' := by
  refine (Inv52.step_ok hC.1).mono fun s' ⟨hc, hr, hg⟩ => ?_
  simp only [Inv52.rest, Prod.mk.injEq] at hr
  obtain ⟨xm, yh, -, -, -, -, -, me, -, wr, -, -⟩ := hr
  have keep : ∀ y, y ∉ [Reg.rax, .rbx, .rcx, .rdx, .rsi, .r11, .r8] → y ≠ .r9 → s'.gpr y = s.gpr y := by
    intro y hy h9
    refine hg y fun hm => ?_
    rcases List.mem_cons.mp hm with e | e
    · exact h9 e
    · exact hy (hC.2.1 y (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ e)))
  have gdi := keep .rdi (by decide) (by decide)
  have sk : SKeep s s' := SKeep.of_mem xm yh me gdi wr
  obtain ⟨hB, hP, hS, hK⟩ := h
  have hB' := hB.of_skeep sk
  exact ⟨⟨hB', hP.of_skeep sk, Inv52.Sc1.of hS hB'.frame.ifma gdi (keep _ (by decide) (by decide))
      (keep _ (by decide) (by decide)) (keep _ (by decide) (by decide)) (keep _ (by decide) (by decide))
      (fun _ _ _ => by rw [me]), fun o a b c => by rw [me]; exact hK o a b c⟩,
    hc, hC.2.1.step hC.1.1, fun y hy => (keep y (Inv52.notP hy).1 (Inv52.notP hy).2.1).trans (hC.2.2 y hy)⟩

/-! ## The side items as parts -/

/-- A part of a side item: piece `p` of the update, `vg_inv6_ifma`'s scalar item `i`, or `f_h`
(`l = 0`) or `g_h` (`l = 1`). -/
inductive Op where
  | pc (p : Nat)
  | sc (i : Nat)
  | fh (l : Nat)

def Op.code : Op → List Instr
  | .pc p => piece p
  | .sc i => Inv52.sc1.getD i []
  | .fh l => fhItem l (if l = 0 then FH else GH)

/-- Where the side work is: pieces done, scalar items done, and whether `f_h`, `g_h` are written. -/
structure St where
  p : Nat
  i : Nat
  fd : Bool
  gd : Bool
  deriving DecidableEq

def Op.next : Op → St → St
  | .pc _, st => { st with p := st.p + 1 }
  | .sc _, st => { st with i := st.i + 1 }
  | .fh l, st => if l = 0 then { st with fd := true } else { st with gd := true }

/-- The part is the next one: the next piece or scalar item, or `f_h`, `g_h` after the
first five scalar items and five pieces (limbs 0–2 written). -/
def Op.ok : Op → St → Bool
  | .pc q, st => q == st.p && decide (st.p < 14)
  | .sc q, st => q == st.i && decide (st.i < 8)
  | .fh l, st => decide (l < 2) && st.i == 5 && decide (5 ≤ st.p)

def okRun : List Op → St → Bool
  | [], _ => true
  | o :: os, st => o.ok st && okRun os (o.next st)

def runSt : List Op → St → St
  | [], st => st
  | o :: os, st => runSt os (o.next st)

/-- The side work's state at `st`. -/
def TS (U : UIn) (f g0 fh0 gh0 : BitVec 64) (sp : Addr) (m0 : Mem) (st : St) (s : State) : Prop :=
  T U f g0 (if st.fd then fhU U 0 else fh0) (if st.gd then fhU U 1 else gh0) sp m0 st.p st.i s

theorem op_ok {U : UIn} {f g0 fh0 gh0 : BitVec 64} {sp : Addr} {m0 : Mem} (o : Op) (st : St) {s : State}
    (ho : o.ok st = true) (h : TS U f g0 fh0 gh0 sp m0 st s) :
    WP isa (.block o.code) s fun s' => TS U f g0 fh0 gh0 sp m0 (o.next st) s' ∧
      Inv52.GKeep [.r13, .r14, .r15] s s' := by
  match o with
  | .pc q =>
    simp only [Op.ok, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ho
    obtain ⟨rfl, hp⟩ := ho
    exact (T_piece h hp).mono fun s' ⟨h', g⟩ => ⟨h', fun r _ => by rw [g]⟩
  | .sc q =>
    simp only [Op.ok, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ho
    obtain ⟨rfl, hi⟩ := ho
    exact T_sc h hi
  | .fh l =>
    simp only [Op.ok, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ho
    obtain ⟨⟨hl, hi⟩, hp⟩ := ho
    unfold TS at h
    rw [hi] at h
    refine (T_fh h hp hl).mono fun s' ⟨h', g⟩ => ⟨?_, g⟩
    unfold TS
    rcases (by omega : l = 0 ∨ l = 1) with rfl | rfl
    · simpa only [Op.next, ↓reduceIte, hi] using h'
    · simpa only [Op.next, Nat.one_ne_zero, ↓reduceIte, hi] using h'

theorem run_ops {U : UIn} {f g0 fh0 gh0 : BitVec 64} {sp : Addr} {m0 : Mem} :
    ∀ (os : List Op) (st : St) {s : State}, okRun os st = true → TS U f g0 fh0 gh0 sp m0 st s →
      WP isa (.block (os.flatMap Op.code)) s fun s' => TS U f g0 fh0 gh0 sp m0 (runSt os st) s' ∧
        Inv52.GKeep [.r13, .r14, .r15] s s'
  | [], _, _, _, h => WP.block_nil ⟨h, fun _ _ => rfl⟩
  | o :: os, st, _, hv, h => by
    simp only [okRun, Bool.and_eq_true] at hv
    rw [List.flatMap_cons]
    exact WP.block_append ((op_ok o st hv.1 h).mono fun _ ⟨h', g⟩ =>
      (run_ops os (o.next st) hv.2 h').mono fun _ ⟨h'', g'⟩ => ⟨h'', fun r hr => (g' r hr).trans (g r hr)⟩)

/-! ## The first group -/

/-- The parts of the first group's side item after step `k` (`Inv30.side1`). -/
def ops1 (k : Nat) : List Op :=
  (if k ∈ P1 then [.pc (P1.idxOf k)] else []) ++ (if k < 5 then [.sc k] else []) ++
  (if 17 ≤ k ∧ k < 19 then [.fh (k - 17)] else if 19 ≤ k ∧ k < 22 then [.sc (k - 14)] else []) ++
  ((List.range 8).flatMap fun i => if restAt i = k then [.pc (6 + i)] else [])

theorem side1_ops : ∀ k, k < 26 → side1 k = (ops1 k).flatMap Op.code
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl
  | 5, _ => rfl
  | 6, _ => rfl
  | 7, _ => rfl
  | 8, _ => rfl
  | 9, _ => rfl
  | 10, _ => rfl
  | 11, _ => rfl
  | 12, _ => rfl
  | 13, _ => rfl
  | 14, _ => rfl
  | 15, _ => rfl
  | 16, _ => rfl
  | 17, _ => rfl
  | 18, _ => rfl
  | 19, _ => rfl
  | 20, _ => rfl
  | 21, _ => rfl
  | 22, _ => rfl
  | 23, _ => rfl
  | 24, _ => rfl
  | 25, _ => rfl
  | _ + 26, h => absurd h (by omega)

/-- The side work's state after the first `j` items. -/
def st1 (j : Nat) : St := runSt ((List.range j).flatMap ops1) ⟨0, 0, false, false⟩

theorem runSt_append : ∀ (a b : List Op) (st : St), runSt (a ++ b) st = runSt b (runSt a st)
  | [], _, _ => rfl
  | o :: a, b, st => runSt_append a b (o.next st)

theorem st1_succ (j : Nat) : st1 (j + 1) = runSt (ops1 j) (st1 j) := by
  rw [st1, List.range_succ, List.flatMap_append, List.flatMap_singleton, runSt_append]; rfl

theorem ops1_ok : ∀ j, j < 26 → okRun (ops1 j) (st1 j) = true := by decide

theorem st1_end : st1 26 = ⟨8, 8, true, true⟩ := by decide

theorem side1L_get (j : Nat) (h : j < side1L.length) : side1L[j] = side1 j := by
  simp only [side1L, List.getElem_map, List.getElem_range]

theorem rotIn_init : Inv52.RotIn Rot.init := by
  intro x hx
  simp only [VG.Impl.Weierstrass.X86_64.Inv52.Rot.init, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- The first group: 26 steps from `w`, with the update's first eight pieces, `f_0⁻¹`, `f_h`,
`g_h` and `γ` beside them. -/
theorem group1_ok (U : UIn) (f g0 fh0 gh0 : BitVec 64) (w : Regs Word) {s : State}
    (hT : T U f g0 fh0 gh0 (s.gpr .rdi) s.mem 0 0 s) (hC : Inv52.Chain w 0 Rot.init s) :
    WP isa (.block (group 26 26 Rot.init side1L).1) s fun s' =>
      T U f g0 (fhU U 0) (fhU U 1) (s.gpr .rdi) s.mem 8 8 s' ∧
        Inv52.Chain w 26 (group 26 26 Rot.init side1L).2 s' ∧ Inv52.RotIn (group 26 26 Rot.init side1L).2 ∧
        Inv52.GKeep Inv52.PRegs s s' := by
  have hl : side1L.length = 26 := rfl
  have := Inv52.group_ok side1L (fun j => TS U f g0 fh0 gh0 (s.gpr .rdi) s.mem (st1 j)) (Inv52.C1 s w)
    (fun a r j t hS hC => T_step hS hC)
    (fun j a r t h hS hC => by
      rw [side1L_get j h, side1_ops j (by omega)]
      refine (run_ops (ops1 j) (st1 j) (ops1_ok j (by omega)) hS).mono fun t' ⟨h', g⟩ => ⟨?_, ?_⟩
      · rw [st1_succ]; exact h'
      · have nB := Inv52.not7 (hC.2.1 _ (List.mem_cons_self ..))
        have nc := Inv52.not7 (hC.2.1 _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
        have k : ∀ y, y ≠ .r13 → y ≠ .r14 → y ≠ .r15 → t'.gpr y = t.gpr y := fun y a b c =>
          g y (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨a, b, c⟩)
        exact ⟨hC.1.of (k _ (by decide) (by decide) (by decide)) (k _ (by decide) (by decide) (by decide))
          (k _ nB.2.2.2.1 nB.2.2.2.2.1 nB.2.2.2.2.2.1) (k _ nc.2.2.2.1 nc.2.2.2.2.1 nc.2.2.2.2.2.1), hC.2.1,
          fun y hy => (k y (Inv52.notP hy).2.2.2.2.1 (Inv52.notP hy).2.2.2.2.2.1
            (Inv52.notP hy).2.2.2.2.2.2).trans (hC.2.2 y hy)⟩)
    26 26 Rot.init 0 0 s (Nat.zero_le _) hT ⟨hC, rotIn_init, fun _ _ => rfl⟩
  rw [List.drop_zero, hl, st1_end] at this
  exact this.mono fun s' ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩

end VG.Proof.Weierstrass.X86_64.Inv30
