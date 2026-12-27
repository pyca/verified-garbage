module

public import VerifiedGarbage.Proof.Weierstrass.X86_64.Inv30.End
public import VerifiedGarbage.Proof.Weierstrass.X86_64.Inv52.Group
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Weierstrass.X86_64.InvPacked
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.PlainSimp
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

-- separate module: the pass's glue over the pieces' runs, which the integer layer above it does not rebuild.

@[expose] public section

namespace VG.Proof.Weierstrass.X86_64.Inv30

open VG VG.X86_64 VG.Impl.Weierstrass.X86_64.Inv30
open VG.Impl.Weierstrass.X86_64.Inv52 (Cfg fr Rot group K60 CNT G0 FH GH FI GAM64 GAM128 G0B FIB U1 Q1 V1 R1 AOLD
  BOLD)
open VG.Proof.Divstep52 (Regs Word)
open VG.Proof.Poly1305.X86_64.Avx2 (qw)

theorem sl52 : Inv52.sl = sl := rfl

/-- This frame holds `vg_inv6_ifma`'s, which is shorter. -/
theorem FrameOk.ifma {s : State} (h : FrameOk s) : Inv52.FrameOk s := by
  obtain ⟨r, hr, hc, hl⟩ := h
  refine ⟨r, hr, ?_, hl⟩
  unfold Region.Contains at hc ⊢
  rw [show VG.Impl.Weierstrass.X86_64.Inv52.FRAME = 1056 from rfl]
  simp only [FRAME] at hc ⊢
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

/-! ## The rotations -/

/-- The first group leaves the rotation `rotH`. -/
theorem group1_rot : (group 26 26 Rot.init side1L).2 = rotH := by
  rw [Inv52.group_snd]; rfl

/-- The hand-over leaves the second group's start, `firstHalf.2`. -/
theorem firstHalf_rot : firstHalf.2 = (handover rotH).2 := by
  simp only [firstHalf]; rw [group1_rot]

/-- The second group leaves the rotation `rotB`. -/
theorem group2_rot : (group 25 25 firstHalf.2 side2L).2 = rotB := by
  rw [Inv52.group_snd, firstHalf_rot]; rfl

theorem firstHalf_eq : firstHalf.1 = (group 26 26 Rot.init side1L).1 ++ (handover rotH).1 := by
  simp only [firstHalf]; rw [group1_rot]

theorem secondHalf_eq : secondHalf = (group 25 25 firstHalf.2 side2L).1 ++ boundary rotB := by
  simp only [secondHalf]; rw [group2_rot]

/-! ## The second group's side work -/

/-- What the second group's side work starts from: `v₁`, `r₁` (in `r13`, `r14`), the second
group's `f₀` (in `r15`), and in the frame the first group's `A`, `B`, `g₀`, `f₀⁻¹`, the second
group's `g₀`, and `f_h`, `g_h`. -/
structure V2 where
  v1 : BitVec 64
  r1 : BitVec 64
  f : BitVec 64
  A : BitVec 64
  B : BitVec 64
  g0 : BitVec 64
  fi : BitVec 64
  g0b : BitVec 64
  fh : BitVec 64
  gh : BitVec 64

namespace V2
variable (v : V2)
def u1p : BitVec 64 := (v.A &&& BitVec.ofInt 64 (-64)) <<< 20 - v.v1 * v.g0
def u1 : BitVec 64 := sx (v.u1p * v.fi)
def q1p : BitVec 64 := (v.B &&& BitVec.ofInt 64 (-128)) <<< 19 - v.r1 * v.g0
def q1 : BitVec 64 := sx (v.q1p * v.fi)
def ka : BitVec 64 := v.A.sshiftRight 6 - v.v1 <<< 27
def h : BitVec 64 := (v.ka + v.u1 * v.fh + v.v1 * v.gh).sshiftRight 25
def fib : BitVec 64 := Inv52.fiW v.f
def K : BitVec 64 := v.h * v.fib
def kd : BitVec 64 := v.B.sshiftRight 7 - v.r1 <<< 27
def h2 : BitVec 64 := (v.kd + v.q1 * v.fh + v.r1 * v.gh).sshiftRight 25
def J : BitVec 64 := (v.h2 - v.g0b * v.K) <<< 6
end V2

/-- The frame's 8-byte slots the second group's side work has set after `i` items, with their values. -/
def slots2 (v : V2) (i : Nat) : List (Nat × BitVec 64) :=
  [(G0, v.g0), (AOLD, v.A), (BOLD, v.B), (FI, v.fi), (G0B, v.g0b), (FH, v.fh), (GH, v.gh)] ++
  (if 1 ≤ i then [(V1, v.v1)] else []) ++ (if 2 ≤ i then [(R1, v.r1)] else []) ++
  (if 4 ≤ i then [(U1, v.u1)] else []) ++ (if 6 ≤ i then [(Q1, v.q1)] else []) ++
  (if 7 ≤ i then [(CA, v.u1), (CA + 8, v.v1), (CAS, v.v1), (CAS + 8, v.u1)] else []) ++
  (if 8 ≤ i then [(CB, v.q1), (CB + 8, v.r1), (CBS, v.r1), (CBS + 8, v.q1)] else []) ++
  (if 13 ≤ i then [(FIB, v.fib)] else []) ++ (if 16 ≤ i then [(LL, v.K <<< 25 + 1)] else []) ++
  (if 19 ≤ i then [(J64, v.J), (J128, v.J + v.J)] else [])

/-- The registers it holds after `i` items, with their values. -/
def regs2 (v : V2) (i : Nat) : List (Reg × BitVec 64) :=
  (if i ≤ 2 then [(.r13, v.v1)] else []) ++ (if i ≤ 4 then [(.r14, v.r1)] else []) ++
  (if i ≤ 11 then [(.r15, v.f)] else []) ++ (if i = 3 then [(.r12, v.u1p)] else []) ++
  (if i = 5 then [(.r12, v.q1p)] else []) ++
  (if 9 ≤ i ∧ i ≤ 11 then [(.r13, Inv52.xi v.f (i - 9))] else []) ++
  (if 12 ≤ i ∧ i ≤ 15 then [(.r13, v.fib)] else []) ++ (if i = 14 then [(.r12, v.ka)] else []) ++
  (if i = 15 then [(.r12, v.h)] else []) ++ (if 16 ≤ i then [(.r14, v.g0b * v.K)] else []) ++
  (if i = 17 then [(.r15, v.kd)] else []) ++ (if i = 18 then [(.r15, v.h2)] else [])

/-- The 8-byte slots the second group does not write, as in `m0`. -/
def SlK2 (sp : Addr) (m0 : Mem) (s : State) : Prop :=
  ∀ o, o % 8 = 0 → o < 2 ^ 32 → (o + 8 ≤ FIB ∨ R1 + 8 ≤ o) → (o + 8 ≤ LL ∨ J128 + 8 ≤ o) →
    (o + 8 ≤ CA ∨ CBS + 16 ≤ o) → (o + 32 ≤ XV ∨ XV + 32 * 13 ≤ o) → sl s.mem sp o 64 = sl m0 sp o 64

/-- The second group's side work: the update's inputs, `p` of its pieces done, `i` side items. -/
def T2 (U : UIn) (v : V2) (sp : Addr) (m0 : Mem) (p i : Nat) (s : State) : Prop :=
  Base U s ∧ Prog U p s ∧ s.gpr .rdi = sp ∧ (∀ q ∈ slots2 v i, sl s.mem sp q.1 64 = q.2) ∧
    (∀ q ∈ regs2 v i, s.gpr q.1 = q.2) ∧ SlK2 sp m0 s

set_option linter.unusedSimpArgs false in
theorem slots2_lt (v : V2) (i : Nat) : ∀ q ∈ slots2 v i, q.1 ≤ CBS + 8 := by
  simp only [slots2, List.forall_mem_append]
  and_intros <;> (try split) <;>
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true,
      G0, AOLD, BOLD, FI, G0B, FH, GH, V1, R1, U1, Q1, CA, CAS, CB, CBS, FIB, LL, J64, J128] <;> decide

theorem T2_piece {U : UIn} {v : V2} {sp : Addr} {m0 : Mem} {p i : Nat} {s : State}
    (h : T2 U v sp m0 p i s) (hp : p < 14) :
    WP isa (.block (piece p)) s fun s' => T2 U v sp m0 (p + 1) i s' ∧ s'.gpr = s.gpr := by
  obtain ⟨hB, hP, hsp, hsl, hrg, hK⟩ := h
  refine (upd_step U hB hp hP).mono fun s' ⟨hB', hP', hv⟩ => ?_
  have g := hv.1.gpr
  have e : ∀ o, (o + 32 ≤ XV ∨ XV + 32 * 13 ≤ o) → o < 2 ^ 32 → sl s'.mem sp o 64 = sl s.mem sp o 64 :=
    fun o h1 h2 => by have := hv.sl64 h1 h2; rwa [g, hsp] at this
  refine ⟨⟨hB', hP', by rw [g]; exact hsp, fun q hq => ?_, fun q hq => by rw [g]; exact hrg q hq,
    fun o a b c d f x => by rw [e o x b]; exact hK o a b c d f x⟩, g⟩
  have hlt : q.1 + 32 ≤ XV := by have := slots2_lt v i q hq; simp only [CBS, XV] at this ⊢; omega
  rw [e q.1 (.inl hlt) (by simp only [XV] at hlt; omega)]; exact hsl q hq

theorem T2_step {U : UIn} {v : V2} {sp : Addr} {m0 : Mem} {p i : Nat} {s0 s : State}
    {w : Regs Word} {a : Nat} {r : Rot} (h : T2 U v sp m0 p i s) (hC : Inv52.C1 s0 w a r s) :
    WP isa (.block r.step.1) s fun s' => T2 U v sp m0 p i s' ∧ Inv52.C1 s0 w (a + 1) r.step.2 s' := by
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
  obtain ⟨hB, hP, hsp, hsl, hrg, hK⟩ := h
  refine ⟨⟨hB.of_skeep sk, hP.of_skeep sk, gdi.trans hsp, fun q hq => by rw [me]; exact hsl q hq,
      fun q hq => ?_, fun o a b c d e f => by rw [me]; exact hK o a b c d e f⟩,
    hc, hC.2.1.step hC.1.1, fun y hy => (keep y (Inv52.notP hy).1 (Inv52.notP hy).2.1).trans (hC.2.2 y hy)⟩
  have hr : q.1 = .r12 ∨ q.1 = .r13 ∨ q.1 = .r14 ∨ q.1 = .r15 := by
    simp only [regs2, List.mem_append] at hq
    repeat' rcases hq with hq | hq
    all_goals (split at hq <;> simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq <;> subst hq <;> simp)
  rw [keep q.1 (by rcases hr with e | e | e | e <;> rw [e] <;> decide)
    (by rcases hr with e | e | e | e <;> rw [e] <;> decide)]
  exact hrg q hq

/-- From a side item's effects: the next state. -/
theorem T2_next {U : UIn} {v : V2} {sp : Addr} {m0 : Mem} {p i : Nat} {s s' : State} (h : T2 U v sp m0 p i s)
    (sk : SKeep s s') (hsl : ∀ q ∈ slots2 v (i + 1), sl s'.mem sp q.1 64 = q.2)
    (hrg : ∀ q ∈ regs2 v (i + 1), s'.gpr q.1 = q.2)
    (hk : ∀ o, o % 8 = 0 → o < 2 ^ 32 → (o + 8 ≤ FIB ∨ R1 + 8 ≤ o) → (o + 8 ≤ LL ∨ J128 + 8 ≤ o) →
      (o + 8 ≤ CA ∨ CBS + 16 ≤ o) → sl s'.mem sp o 64 = sl s.mem sp o 64) :
    T2 U v sp m0 p (i + 1) s' :=
  ⟨h.1.of_skeep sk, h.2.1.of_skeep sk, sk.rdi.trans h.2.2.1, hsl, hrg,
    fun o a b c d e f => (hk o a b c d e).trans (h.2.2.2.2.2 o a b c d e f)⟩

theorem sl_wself (m : Mem) (sp : Addr) (o : Nat) (x : BitVec 64) :
    sl (m.writeW (sp + BitVec.ofNat 64 o) x) sp o 64 = x := Mem.readW_writeW_self64 m _ x

/-- The tables of the second group's state as conjunctions. -/
macro "tab2" : tactic => `(tactic| (
  simp only [slots2, regs2, Nat.reduceLeDiff, Nat.lt_irrefl, Nat.reduceEqDiff, ↓reduceIte, Nat.le_refl,
    and_self, and_true, true_and, false_and, and_false, List.append_nil, List.nil_append, List.cons_append,
    List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, Nat.reduceSub,
    Nat.zero_le, Nat.reduceLT, Nat.not_lt_zero, Nat.le_zero, Nat.succ_ne_self, Nat.one_ne_zero,
    OfNat.ofNat_ne_zero, reduceCtorEq, decide_eq_true_eq] at *))

/-- Slots after stores to others, through `simp`. -/
theorem sl_write64 (m : Mem) (sp : Addr) (x : BitVec 64) {d e : Nat} (h : d + 8 ≤ e ∨ e + 8 ≤ d)
    (hd : d < 2 ^ 32) (he : e < 2 ^ 32) : sl (m.writeW (sp + BitVec.ofNat 64 e) x) sp d 64 = sl m sp d 64 :=
  sl_write m sp x (by decide) (by omega) (by omega) h

set_option linter.unusedSimpArgs false in
theorem it2_0 {U : UIn} {v : V2} {sp : Addr} {m0 : Mem} {p : Nat} {s : State} (h : T2 U v sp m0 p 0 s) :
    WP isa (.block (side2.getD 0 [])) s fun s' => T2 U v sp m0 p 1 s' ∧ Inv52.GKeep [.r12, .r13, .r14, .r15] s s' := by
  have h0 := h
  obtain ⟨hB, -, hsp, hsl, hrg, -⟩ := h
  refine (st_ok hB.frame (o := V1) (by decide) .r13).mono fun s' ⟨hm, hk⟩ => ?_
  rw [hsp] at hm
  have gdi : s'.gpr .rdi = s.gpr .rdi := hk.1 _ (by decide)
  have sk : SKeep s s' := ⟨hk.2.1, hk.2.2.1, fun o k h1 h2 => by
    simp only [fq, gdi, hsp, hm]; rw [sl_write _ _ _ (by decide) (by omega) (by decide)
      (.inr (by simp only [V1, BIASV] at h1 ⊢; omega))], gdi, hk.2.2.2.2⟩
  refine ⟨T2_next h0 sk ?_ ?_ ?_, fun r _ => hk.1 r (by simp)⟩
  · tab2
    simp (disch := decide) only [hm, sl_wself, sl_write64]
    simp only [hsl, hrg, and_self]
  · have g : ∀ r, s'.gpr r = s.gpr r := fun r => hk.1 r List.not_mem_nil
    tab2
    simp only [g, hrg, and_self]
  · intro o a b c d e; rw [hm]
    exact sl_write64 _ _ _ (by simp only [V1, FIB, R1] at c ⊢; omega) b (by decide)

theorem gk_of {s s' : State} {rs : List Reg} (h : ∀ r, r ∉ rs → s'.gpr r = s.gpr r)
    (hs : ∀ r ∈ rs, r ∈ [Reg.r12, .r13, .r14, .r15]) : Inv52.GKeep [.r12, .r13, .r14, .r15] s s' :=
  fun r hr => h r fun m => hr (hs r m)

theorem sk_same {rs : List Reg} {s s' : State} (k : SFr rs s s') (hr : Reg.rdi ∉ rs) (hm : s'.mem = s.mem) :
    SKeep s s' :=
  SKeep.of_mem k.2.1 k.2.2.1 hm (k.1 _ hr) k.2.2.2.2

theorem sk_w1 {rs : List Reg} {s s' : State} (k : SFr rs s s') (hr : Reg.rdi ∉ rs) {e : Nat} {x : BitVec 64}
    (hm : s'.mem = s.mem.writeW (s.gpr .rdi + BitVec.ofNat 64 e) x) (he : e + 8 ≤ BIASV) : SKeep s s' :=
  ⟨k.2.1, k.2.2.1, fun o j h1 h2 => by
    simp only [fq, k.1 _ hr, hm]
    rw [sl_write _ _ _ (by decide) (by omega) (by simp only [BIASV] at he; omega) (.inr (by omega))],
    k.1 _ hr, k.2.2.2.2⟩

/-- `x := 3 f ⊕ 2` from `f` in `r15`. -/
theorem nwB0_ok (s : State) :
    WP isa (.block [.lea .r13 { base := .r15, index := some .r15, scale := 2 }, .alu .xor .r13 (.imm 2)]) s
      fun s' => s'.gpr .r13 = Inv52.xi (s.gpr .r15) 0 ∧ s'.mem = s.mem ∧ SFr [.r13] s s' := by
  irun [Inv52.ea_idx, Inv52.xi, Inv52.x0, RegUpd.mem_setReg, RegUpd.mem_setFlags, RegUpd.mem_arithFlags]
  sfr

/-- A Newton step, `f` in `r15`. -/
theorem nwB1_ok (s : State) :
    WP isa (.block [.mov .r14 (.reg .r15), .imul .r14 .r13, .neg .r14, .alu .add .r14 (.imm 2), .imul .r13 .r14]) s
      fun s' => s'.gpr .r13 = Inv52.nstep (s.gpr .r15) (s.gpr .r13) ∧ s'.mem = s.mem ∧ SFr [.r13, .r14] s s' := by
  irun [execImul, execNeg, imul_lo, Inv52.nstep, RegUpd.mem_setReg, RegUpd.mem_setFlags, RegUpd.mem_arithFlags]
  sfr


theorem sk_w2 {rs : List Reg} {s s' : State} (k : SFr rs s s') (hr : Reg.rdi ∉ rs) {e e' : Nat} {x x' : BitVec 64}
    (hm : s'.mem = (s.mem.writeW (s.gpr .rdi + BitVec.ofNat 64 e) x).writeW (s.gpr .rdi + BitVec.ofNat 64 e') x')
    (he : e + 8 ≤ BIASV) (he' : e' + 8 ≤ BIASV) : SKeep s s' :=
  ⟨k.2.1, k.2.2.1, fun o j h1 h2 => by
    simp only [fq, k.1 _ hr, hm]
    rw [sl_write _ _ _ (by decide) (by omega) (by simp only [BIASV] at he'; omega) (.inr (by omega)),
      sl_write _ _ _ (by decide) (by omega) (by simp only [BIASV] at he; omega) (.inr (by omega))],
    k.1 _ hr, k.2.2.2.2⟩

set_option linter.unusedSimpArgs false in
theorem it2_1 {U : UIn} {v : V2} {sp : Addr} {m0 : Mem} {p : Nat} {s : State} (h : T2 U v sp m0 p 1 s) :
    WP isa (.block (side2.getD 1 [])) s fun s' =>
      T2 U v sp m0 p 2 s' ∧ Inv52.GKeep [.r12, .r13, .r14, .r15] s s' := by
  have h0 := h
  obtain ⟨hB, hP, hsp, hsl, hrg, -⟩ := h
  have hF := hB.frame
  refine (st_ok hF (o := R1) (by decide) .r14).mono fun s' ⟨hm, hk⟩ => ?_
  have gdi : s'.gpr .rdi = s.gpr .rdi := hk.1 _ (by decide)
  have sk : SKeep s s' := sk_w1 hk (by decide) hm (by decide)
  have g := hk.1
  simp only [fs, hsp] at *
  refine ⟨T2_next h0 sk ?_ ?_ ?_, gk_of hk.1 (by decide)⟩
  · tab2
    simp (disch := decide) only [hm, sl_wself, sl_write64]
    simp only [hsl, hrg, V2.u1, V2.u1p, V2.q1, V2.q1p, V2.ka, V2.h, V2.K, V2.fib, V2.kd, V2.h2, V2.J, and_self]
  · tab2
    simp only [g, hsl, hrg, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, not_false_eq_true, false_or, or_self, V2.u1, V2.u1p, V2.q1, V2.q1p, V2.ka, V2.h, V2.K, V2.fib, V2.kd, V2.h2, V2.J, and_self]
  · intro o a b c d e
    rw [hm]
    exact sl_write64 _ _ _ (by simp only [R1, FIB, R1, LL, J128, CA, CBS] at c d e ⊢; omega) b (by decide)

set_option linter.unusedSimpArgs false in
theorem it2_2 {U : UIn} {v : V2} {sp : Addr} {m0 : Mem} {p : Nat} {s : State} (h : T2 U v sp m0 p 2 s) :
    WP isa (.block (side2.getD 2 [])) s fun s' =>
      T2 U v sp m0 p 3 s' ∧ Inv52.GKeep [.r12, .r13, .r14, .r15] s s' := by
  have h0 := h
  obtain ⟨hB, hP, hsp, hsl, hrg, -⟩ := h
  have hF := hB.frame
  show WP isa (.block [.mov .r12 (.mem (fr G0)), .imul .r13 .r12, .mov .r12 (.mem (fr AOLD)), .alu .and .r12 (.imm (-64)),
    .shift .shl .r12 20, .alu .sub .r12 (.reg .r13)]) s _
  refine (u1a_ok hF).mono fun s' ⟨hr, hm, hk⟩ => ?_
  have gdi : s'.gpr .rdi = s.gpr .rdi := hk.1 _ (by decide)
  have sk : SKeep s s' := sk_same hk (by decide) hm
  have g := hk.1
  simp only [fs, hsp] at *
  refine ⟨T2_next h0 sk ?_ ?_ ?_, gk_of hk.1 (by decide)⟩
  · tab2
    simp only [hm]
    simp only [hsl, hrg, hr, V2.u1, V2.u1p, V2.q1, V2.q1p, V2.ka, V2.h, V2.K, V2.fib, V2.kd, V2.h2, V2.J, and_self]
  · tab2
    simp only [g, hr, hsl, hrg, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, not_false_eq_true, false_or, or_self, V2.u1, V2.u1p, V2.q1, V2.q1p, V2.ka, V2.h, V2.K, V2.fib, V2.kd, V2.h2, V2.J, and_self]
  · intro o a b c d e
    rw [hm]

set_option linter.unusedSimpArgs false in
theorem it2_3 {U : UIn} {v : V2} {sp : Addr} {m0 : Mem} {p : Nat} {s : State} (h : T2 U v sp m0 p 3 s) :
    WP isa (.block (side2.getD 3 [])) s fun s' =>
      T2 U v sp m0 p 4 s' ∧ Inv52.GKeep [.r12, .r13, .r14, .r15] s s' := by
  have h0 := h
  obtain ⟨hB, hP, hsp, hsl, hrg, -⟩ := h
  have hF := hB.frame
  show WP isa (.block ([.mov .r13 (.mem (fr FI)), .imul .r12 .r13, .shift .shl .r12 32, .shift .sar .r12 32,
    .store (fr U1) .r12] : List Instr)) s _
  refine (u1b_ok hF (d := U1) (by decide)).mono fun s' ⟨hr, hm, hk⟩ => ?_
  have gdi : s'.gpr .rdi = s.gpr .rdi := hk.1 _ (by decide)
  have sk : SKeep s s' := sk_w1 hk (by decide) hm (by decide)
  have g := hk.1
  simp only [fs, hsp] at *
  refine ⟨T2_next h0 sk ?_ ?_ ?_, gk_of hk.1 (by decide)⟩
  · tab2
    simp (disch := decide) only [hm, sl_wself, sl_write64]
    simp only [hsl, hrg, hr, V2.u1, V2.u1p, V2.q1, V2.q1p, V2.ka, V2.h, V2.K, V2.fib, V2.kd, V2.h2, V2.J, and_self]
  · tab2
    simp only [g, hr, hsl, hrg, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, not_false_eq_true, false_or, or_self, V2.u1, V2.u1p, V2.q1, V2.q1p, V2.ka, V2.h, V2.K, V2.fib, V2.kd, V2.h2, V2.J, and_self]
  · intro o a b c d e
    rw [hm]
    exact sl_write64 _ _ _ (by simp only [U1, FIB, R1, LL, J128, CA, CBS] at c d e ⊢; omega) b (by decide)

set_option linter.unusedSimpArgs false in
theorem it2_4 {U : UIn} {v : V2} {sp : Addr} {m0 : Mem} {p : Nat} {s : State} (h : T2 U v sp m0 p 4 s) :
    WP isa (.block (side2.getD 4 [])) s fun s' =>
      T2 U v sp m0 p 5 s' ∧ Inv52.GKeep [.r12, .r13, .r14, .r15] s s' := by
  have h0 := h
  obtain ⟨hB, hP, hsp, hsl, hrg, -⟩ := h
  have hF := hB.frame
  show WP isa (.block [.mov .r12 (.mem (fr G0)), .imul .r14 .r12, .mov .r12 (.mem (fr BOLD)), .alu .and .r12 (.imm (-128)),
    .shift .shl .r12 19, .alu .sub .r12 (.reg .r14)]) s _
  refine (q1a_ok hF).mono fun s' ⟨hr, hm, hk⟩ => ?_
  have gdi : s'.gpr .rdi = s.gpr .rdi := hk.1 _ (by decide)
  have sk : SKeep s s' := sk_same hk (by decide) hm
  have g := hk.1
  simp only [fs, hsp] at *
  refine ⟨T2_next h0 sk ?_ ?_ ?_, gk_of hk.1 (by decide)⟩
  · tab2
    simp only [hm]
    simp only [hsl, hrg, hr, V2.u1, V2.u1p, V2.q1, V2.q1p, V2.ka, V2.h, V2.K, V2.fib, V2.kd, V2.h2, V2.J, and_self]
  · tab2
    simp only [g, hr, hsl, hrg, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, not_false_eq_true, false_or, or_self, V2.u1, V2.u1p, V2.q1, V2.q1p, V2.ka, V2.h, V2.K, V2.fib, V2.kd, V2.h2, V2.J, and_self]
  · intro o a b c d e
    rw [hm]

set_option linter.unusedSimpArgs false in
theorem it2_5 {U : UIn} {v : V2} {sp : Addr} {m0 : Mem} {p : Nat} {s : State} (h : T2 U v sp m0 p 5 s) :
    WP isa (.block (side2.getD 5 [])) s fun s' =>
      T2 U v sp m0 p 6 s' ∧ Inv52.GKeep [.r12, .r13, .r14, .r15] s s' := by
  have h0 := h
  obtain ⟨hB, hP, hsp, hsl, hrg, -⟩ := h
  have hF := hB.frame
  show WP isa (.block ([.mov .r13 (.mem (fr FI)), .imul .r12 .r13, .shift .shl .r12 32, .shift .sar .r12 32,
    .store (fr Q1) .r12] : List Instr)) s _
  refine (u1b_ok hF (d := Q1) (by decide)).mono fun s' ⟨hr, hm, hk⟩ => ?_
  have gdi : s'.gpr .rdi = s.gpr .rdi := hk.1 _ (by decide)
  have sk : SKeep s s' := sk_w1 hk (by decide) hm (by decide)
  have g := hk.1
  simp only [fs, hsp] at *
  refine ⟨T2_next h0 sk ?_ ?_ ?_, gk_of hk.1 (by decide)⟩
  · tab2
    simp (disch := decide) only [hm, sl_wself, sl_write64]
    simp only [hsl, hrg, hr, V2.u1, V2.u1p, V2.q1, V2.q1p, V2.ka, V2.h, V2.K, V2.fib, V2.kd, V2.h2, V2.J, and_self]
  · tab2
    simp only [g, hr, hsl, hrg, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, not_false_eq_true, false_or, or_self, V2.u1, V2.u1p, V2.q1, V2.q1p, V2.ka, V2.h, V2.K, V2.fib, V2.kd, V2.h2, V2.J, and_self]
  · intro o a b c d e
    rw [hm]
    exact sl_write64 _ _ _ (by simp only [Q1, FIB, R1, LL, J128, CA, CBS] at c d e ⊢; omega) b (by decide)

set_option linter.unusedSimpArgs false in
theorem it2_8 {U : UIn} {v : V2} {sp : Addr} {m0 : Mem} {p : Nat} {s : State} (h : T2 U v sp m0 p 8 s) :
    WP isa (.block (side2.getD 8 [])) s fun s' =>
      T2 U v sp m0 p 9 s' ∧ Inv52.GKeep [.r12, .r13, .r14, .r15] s s' := by
  have h0 := h
  obtain ⟨hB, hP, hsp, hsl, hrg, -⟩ := h
  have hF := hB.frame
  show WP isa (.block [.lea .r13 { base := .r15, index := some .r15, scale := 2 }, .alu .xor .r13 (.imm 2)]) s _
  refine (nwB0_ok s).mono fun s' ⟨hr, hm, hk⟩ => ?_
  have gdi : s'.gpr .rdi = s.gpr .rdi := hk.1 _ (by decide)
  have sk : SKeep s s' := sk_same hk (by decide) hm
  have g := hk.1
  simp only [fs, hsp] at *
  refine ⟨T2_next h0 sk ?_ ?_ ?_, gk_of hk.1 (by decide)⟩
  · tab2
    simp only [hm]
    simp only [hsl, hrg, hr, V2.u1, V2.u1p, V2.q1, V2.q1p, V2.ka, V2.h, V2.K, V2.fib, V2.kd, V2.h2, V2.J, and_self]
  · tab2
    simp only [g, hr, hsl, hrg, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, not_false_eq_true, false_or, or_self, V2.u1, V2.u1p, V2.q1, V2.q1p, V2.ka, V2.h, V2.K, V2.fib, V2.kd, V2.h2, V2.J, and_self]
  · intro o a b c d e
    rw [hm]

set_option linter.unusedSimpArgs false in
theorem it2_9 {U : UIn} {v : V2} {sp : Addr} {m0 : Mem} {p : Nat} {s : State} (h : T2 U v sp m0 p 9 s) :
    WP isa (.block (side2.getD 9 [])) s fun s' =>
      T2 U v sp m0 p 10 s' ∧ Inv52.GKeep [.r12, .r13, .r14, .r15] s s' := by
  have h0 := h
  obtain ⟨hB, hP, hsp, hsl, hrg, -⟩ := h
  have hF := hB.frame
  show WP isa (.block [.mov .r14 (.reg .r15), .imul .r14 .r13, .neg .r14, .alu .add .r14 (.imm 2), .imul .r13 .r14]) s _
  refine (nwB1_ok s).mono fun s' ⟨hr, hm, hk⟩ => ?_
  have gdi : s'.gpr .rdi = s.gpr .rdi := hk.1 _ (by decide)
  have sk : SKeep s s' := sk_same hk (by decide) hm
  have g := hk.1
  simp only [fs, hsp] at *
  refine ⟨T2_next h0 sk ?_ ?_ ?_, gk_of hk.1 (by decide)⟩
  · tab2
    simp only [hm]
    simp only [hsl, hrg, hr, Inv52.xi, Inv52.fiW, V2.u1, V2.u1p, V2.q1, V2.q1p, V2.ka, V2.h, V2.K, V2.fib, V2.kd, V2.h2, V2.J, and_self]
  · tab2
    simp only [g, hr, Inv52.xi, Inv52.fiW, hsl, hrg, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, not_false_eq_true, false_or, or_self, V2.u1, V2.u1p, V2.q1, V2.q1p, V2.ka, V2.h, V2.K, V2.fib, V2.kd, V2.h2, V2.J, and_self]
  · intro o a b c d e
    rw [hm]

set_option linter.unusedSimpArgs false in
theorem it2_10 {U : UIn} {v : V2} {sp : Addr} {m0 : Mem} {p : Nat} {s : State} (h : T2 U v sp m0 p 10 s) :
    WP isa (.block (side2.getD 10 [])) s fun s' =>
      T2 U v sp m0 p 11 s' ∧ Inv52.GKeep [.r12, .r13, .r14, .r15] s s' := by
  have h0 := h
  obtain ⟨hB, hP, hsp, hsl, hrg, -⟩ := h
  have hF := hB.frame
  show WP isa (.block [.mov .r14 (.reg .r15), .imul .r14 .r13, .neg .r14, .alu .add .r14 (.imm 2), .imul .r13 .r14]) s _
  refine (nwB1_ok s).mono fun s' ⟨hr, hm, hk⟩ => ?_
  have gdi : s'.gpr .rdi = s.gpr .rdi := hk.1 _ (by decide)
  have sk : SKeep s s' := sk_same hk (by decide) hm
  have g := hk.1
  simp only [fs, hsp] at *
  refine ⟨T2_next h0 sk ?_ ?_ ?_, gk_of hk.1 (by decide)⟩
  · tab2
    simp only [hm]
    simp only [hsl, hrg, hr, Inv52.xi, Inv52.fiW, V2.u1, V2.u1p, V2.q1, V2.q1p, V2.ka, V2.h, V2.K, V2.fib, V2.kd, V2.h2, V2.J, and_self]
  · tab2
    simp only [g, hr, Inv52.xi, Inv52.fiW, hsl, hrg, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, not_false_eq_true, false_or, or_self, V2.u1, V2.u1p, V2.q1, V2.q1p, V2.ka, V2.h, V2.K, V2.fib, V2.kd, V2.h2, V2.J, and_self]
  · intro o a b c d e
    rw [hm]

set_option linter.unusedSimpArgs false in
theorem it2_11 {U : UIn} {v : V2} {sp : Addr} {m0 : Mem} {p : Nat} {s : State} (h : T2 U v sp m0 p 11 s) :
    WP isa (.block (side2.getD 11 [])) s fun s' =>
      T2 U v sp m0 p 12 s' ∧ Inv52.GKeep [.r12, .r13, .r14, .r15] s s' := by
  have h0 := h
  obtain ⟨hB, hP, hsp, hsl, hrg, -⟩ := h
  have hF := hB.frame
  show WP isa (.block [.mov .r14 (.reg .r15), .imul .r14 .r13, .neg .r14, .alu .add .r14 (.imm 2), .imul .r13 .r14]) s _
  refine (nwB1_ok s).mono fun s' ⟨hr, hm, hk⟩ => ?_
  have gdi : s'.gpr .rdi = s.gpr .rdi := hk.1 _ (by decide)
  have sk : SKeep s s' := sk_same hk (by decide) hm
  have g := hk.1
  simp only [fs, hsp] at *
  refine ⟨T2_next h0 sk ?_ ?_ ?_, gk_of hk.1 (by decide)⟩
  · tab2
    simp only [hm]
    simp only [hsl, hrg, hr, Inv52.xi, Inv52.fiW, V2.u1, V2.u1p, V2.q1, V2.q1p, V2.ka, V2.h, V2.K, V2.fib, V2.kd, V2.h2, V2.J, and_self]
  · tab2
    simp only [g, hr, Inv52.xi, Inv52.fiW, hsl, hrg, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, not_false_eq_true, false_or, or_self, V2.u1, V2.u1p, V2.q1, V2.q1p, V2.ka, V2.h, V2.K, V2.fib, V2.kd, V2.h2, V2.J, and_self]
  · intro o a b c d e
    rw [hm]

set_option linter.unusedSimpArgs false in
theorem it2_12 {U : UIn} {v : V2} {sp : Addr} {m0 : Mem} {p : Nat} {s : State} (h : T2 U v sp m0 p 12 s) :
    WP isa (.block (side2.getD 12 [])) s fun s' =>
      T2 U v sp m0 p 13 s' ∧ Inv52.GKeep [.r12, .r13, .r14, .r15] s s' := by
  have h0 := h
  obtain ⟨hB, hP, hsp, hsl, hrg, -⟩ := h
  have hF := hB.frame
  refine (st_ok hF (o := FIB) (by decide) .r13).mono fun s' ⟨hm, hk⟩ => ?_
  have gdi : s'.gpr .rdi = s.gpr .rdi := hk.1 _ (by decide)
  have sk : SKeep s s' := sk_w1 hk (by decide) hm (by decide)
  have g := hk.1
  simp only [fs, hsp] at *
  refine ⟨T2_next h0 sk ?_ ?_ ?_, gk_of hk.1 (by decide)⟩
  · tab2
    simp (disch := decide) only [hm, sl_wself, sl_write64]
    simp only [hsl, hrg, V2.u1, V2.u1p, V2.q1, V2.q1p, V2.ka, V2.h, V2.K, V2.fib, V2.kd, V2.h2, V2.J, and_self]
  · tab2
    simp only [g, hsl, hrg, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, not_false_eq_true, false_or, or_self, V2.u1, V2.u1p, V2.q1, V2.q1p, V2.ka, V2.h, V2.K, V2.fib, V2.kd, V2.h2, V2.J, and_self]
  · intro o a b c d e
    rw [hm]
    exact sl_write64 _ _ _ (by simp only [FIB, FIB, R1, LL, J128, CA, CBS] at c d e ⊢; omega) b (by decide)

set_option linter.unusedSimpArgs false in
theorem it2_13 {U : UIn} {v : V2} {sp : Addr} {m0 : Mem} {p : Nat} {s : State} (h : T2 U v sp m0 p 13 s) :
    WP isa (.block (side2.getD 13 [])) s fun s' =>
      T2 U v sp m0 p 14 s' ∧ Inv52.GKeep [.r12, .r13, .r14, .r15] s s' := by
  have h0 := h
  obtain ⟨hB, hP, hsp, hsl, hrg, -⟩ := h
  have hF := hB.frame
  show WP isa (.block [.mov .r12 (.mem (fr AOLD)), .shift .sar .r12 6, .mov .r14 (.mem (fr V1)), .shift .shl .r14 27,
    .alu .sub .r12 (.reg .r14)]) s _
  refine (ka_ok hF).mono fun s' ⟨hr, hm, hk⟩ => ?_
  have gdi : s'.gpr .rdi = s.gpr .rdi := hk.1 _ (by decide)
  have sk : SKeep s s' := sk_same hk (by decide) hm
  have g := hk.1
  simp only [fs, hsp] at *
  refine ⟨T2_next h0 sk ?_ ?_ ?_, gk_of hk.1 (by decide)⟩
  · tab2
    simp only [hm]
    simp only [hsl, hrg, hr, V2.u1, V2.u1p, V2.q1, V2.q1p, V2.ka, V2.h, V2.K, V2.fib, V2.kd, V2.h2, V2.J, and_self]
  · tab2
    simp only [g, hr, hsl, hrg, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, not_false_eq_true, false_or, or_self, V2.u1, V2.u1p, V2.q1, V2.q1p, V2.ka, V2.h, V2.K, V2.fib, V2.kd, V2.h2, V2.J, and_self]
  · intro o a b c d e
    rw [hm]

set_option linter.unusedSimpArgs false in
theorem it2_14 {U : UIn} {v : V2} {sp : Addr} {m0 : Mem} {p : Nat} {s : State} (h : T2 U v sp m0 p 14 s) :
    WP isa (.block (side2.getD 14 [])) s fun s' =>
      T2 U v sp m0 p 15 s' ∧ Inv52.GKeep [.r12, .r13, .r14, .r15] s s' := by
  have h0 := h
  obtain ⟨hB, hP, hsp, hsl, hrg, -⟩ := h
  have hF := hB.frame
  show WP isa (.block [.mov .r14 (.mem (fr U1)), .mov .r15 (.mem (fr FH)), .imul .r14 .r15, .alu .add .r12 (.reg .r14),
    .mov .r14 (.mem (fr V1)), .mov .r15 (.mem (fr GH)), .imul .r14 .r15, .alu .add .r12 (.reg .r14),
    .shift .sar .r12 25]) s _
  refine (kb_ok hF).mono fun s' ⟨hr, hm, hk⟩ => ?_
  have gdi : s'.gpr .rdi = s.gpr .rdi := hk.1 _ (by decide)
  have sk : SKeep s s' := sk_same hk (by decide) hm
  have g := hk.1
  simp only [fs, hsp] at *
  refine ⟨T2_next h0 sk ?_ ?_ ?_, gk_of hk.1 (by decide)⟩
  · tab2
    simp only [hm]
    simp only [hsl, hrg, hr, V2.u1, V2.u1p, V2.q1, V2.q1p, V2.ka, V2.h, V2.K, V2.fib, V2.kd, V2.h2, V2.J, and_self]
  · tab2
    simp only [g, hr, hsl, hrg, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, not_false_eq_true, false_or, or_self, V2.u1, V2.u1p, V2.q1, V2.q1p, V2.ka, V2.h, V2.K, V2.fib, V2.kd, V2.h2, V2.J, and_self]
  · intro o a b c d e
    rw [hm]

set_option linter.unusedSimpArgs false in
theorem it2_16 {U : UIn} {v : V2} {sp : Addr} {m0 : Mem} {p : Nat} {s : State} (h : T2 U v sp m0 p 16 s) :
    WP isa (.block (side2.getD 16 [])) s fun s' =>
      T2 U v sp m0 p 17 s' ∧ Inv52.GKeep [.r12, .r13, .r14, .r15] s s' := by
  have h0 := h
  obtain ⟨hB, hP, hsp, hsl, hrg, -⟩ := h
  have hF := hB.frame
  show WP isa (.block [.mov .r15 (.mem (fr BOLD)), .shift .sar .r15 7, .mov .r13 (.mem (fr R1)), .shift .shl .r13 27,
    .alu .sub .r15 (.reg .r13)]) s _
  refine (kd_ok hF).mono fun s' ⟨hr, hm, hk⟩ => ?_
  have gdi : s'.gpr .rdi = s.gpr .rdi := hk.1 _ (by decide)
  have sk : SKeep s s' := sk_same hk (by decide) hm
  have g := hk.1
  simp only [fs, hsp] at *
  refine ⟨T2_next h0 sk ?_ ?_ ?_, gk_of hk.1 (by decide)⟩
  · tab2
    simp only [hm]
    simp only [hsl, hrg, hr, V2.u1, V2.u1p, V2.q1, V2.q1p, V2.ka, V2.h, V2.K, V2.fib, V2.kd, V2.h2, V2.J, and_self]
  · tab2
    simp only [g, hr, hsl, hrg, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, not_false_eq_true, false_or, or_self, V2.u1, V2.u1p, V2.q1, V2.q1p, V2.ka, V2.h, V2.K, V2.fib, V2.kd, V2.h2, V2.J, and_self]
  · intro o a b c d e
    rw [hm]

set_option linter.unusedSimpArgs false in
theorem it2_17 {U : UIn} {v : V2} {sp : Addr} {m0 : Mem} {p : Nat} {s : State} (h : T2 U v sp m0 p 17 s) :
    WP isa (.block (side2.getD 17 [])) s fun s' =>
      T2 U v sp m0 p 18 s' ∧ Inv52.GKeep [.r12, .r13, .r14, .r15] s s' := by
  have h0 := h
  obtain ⟨hB, hP, hsp, hsl, hrg, -⟩ := h
  have hF := hB.frame
  show WP isa (.block [.mov .r12 (.mem (fr Q1)), .mov .r13 (.mem (fr FH)), .imul .r12 .r13, .alu .add .r15 (.reg .r12),
    .mov .r12 (.mem (fr R1)), .mov .r13 (.mem (fr GH)), .imul .r12 .r13, .alu .add .r15 (.reg .r12),
    .shift .sar .r15 25]) s _
  refine (ke_ok hF).mono fun s' ⟨hr, hm, hk⟩ => ?_
  have gdi : s'.gpr .rdi = s.gpr .rdi := hk.1 _ (by decide)
  have sk : SKeep s s' := sk_same hk (by decide) hm
  have g := hk.1
  simp only [fs, hsp] at *
  refine ⟨T2_next h0 sk ?_ ?_ ?_, gk_of hk.1 (by decide)⟩
  · tab2
    simp only [hm]
    simp only [hsl, hrg, hr, V2.u1, V2.u1p, V2.q1, V2.q1p, V2.ka, V2.h, V2.K, V2.fib, V2.kd, V2.h2, V2.J, and_self]
  · tab2
    simp only [g, hr, hsl, hrg, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, not_false_eq_true, false_or, or_self, V2.u1, V2.u1p, V2.q1, V2.q1p, V2.ka, V2.h, V2.K, V2.fib, V2.kd, V2.h2, V2.J, and_self]
  · intro o a b c d e
    rw [hm]

set_option linter.unusedSimpArgs false in
theorem it2_18 {U : UIn} {v : V2} {sp : Addr} {m0 : Mem} {p : Nat} {s : State} (h : T2 U v sp m0 p 18 s) :
    WP isa (.block (side2.getD 18 [])) s fun s' =>
      T2 U v sp m0 p 19 s' ∧ Inv52.GKeep [.r12, .r13, .r14, .r15] s s' := by
  have h0 := h
  obtain ⟨hB, hP, hsp, hsl, hrg, -⟩ := h
  have hF := hB.frame
  show WP isa (.block [.alu .sub .r15 (.reg .r14), .shift .shl .r15 6, .store (fr J64) .r15, .alu .add .r15 (.reg .r15),
    .store (fr J128) .r15]) s _
  refine (kf_ok hF).mono fun s' ⟨hm, hk⟩ => ?_
  have gdi : s'.gpr .rdi = s.gpr .rdi := hk.1 _ (by decide)
  have sk : SKeep s s' := sk_w2 hk (by decide) hm (by decide) (by decide)
  have g := hk.1
  simp only [fs, hsp] at *
  refine ⟨T2_next h0 sk ?_ ?_ ?_, gk_of hk.1 (by decide)⟩
  · tab2
    simp (disch := decide) only [hm, sl_wself, sl_write64]
    simp only [hsl, hrg, V2.u1, V2.u1p, V2.q1, V2.q1p, V2.ka, V2.h, V2.K, V2.fib, V2.kd, V2.h2, V2.J, and_self]
  · tab2
    simp only [g, hsl, hrg, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, not_false_eq_true, false_or, or_self, V2.u1, V2.u1p, V2.q1, V2.q1p, V2.ka, V2.h, V2.K, V2.fib, V2.kd, V2.h2, V2.J, and_self]
  · intro o a b c d e
    rw [hm, sl_write64 _ _ _ (by simp only [J128, LL] at d ⊢; omega) b (by decide),
      sl_write64 _ _ _ (by simp only [J64, LL, J128] at d ⊢; omega) b (by decide)]

set_option linter.unusedSimpArgs false in
theorem it2_15 {U : UIn} {v : V2} {sp : Addr} {m0 : Mem} {p : Nat} {s : State} (h : T2 U v sp m0 p 15 s) :
    WP isa (.block (side2.getD 15 [])) s fun s' =>
      T2 U v sp m0 p 16 s' ∧ Inv52.GKeep [.r12, .r13, .r14, .r15] s s' := by
  have h0 := h
  obtain ⟨hB, hP, hsp, hsl, hrg, -⟩ := h
  have hF := hB.frame
  show WP isa (.block (([.imul .r12 .r13, .mov .r14 (.reg .r12), .shift .shl .r14 25, .inc .r14, .store (fr LL) .r14] :
    List Instr) ++ [.mov .r14 (.mem (fr G0B)), .imul .r14 .r12])) s _
  refine WP.block_append ((kc1_ok hF).mono fun s1 ⟨hr1, hm1, k1⟩ => ?_)
  have d1 : s1.gpr .rdi = s.gpr .rdi := k1.1 _ (by decide)
  have hF1 : FrameOk s1 := hF.of_rdi d1 k1.2.2.2.2
  refine (kc2_ok hF1).mono fun s' ⟨hr2, hm2, k2⟩ => ?_
  have hk : SFr [.r12, .r14] s s' := k1.trans (k2.mono (by decide))
  have hm : s'.mem = s.mem.writeW (s.gpr .rdi + BitVec.ofNat 64 LL) ((s.gpr .r12 * s.gpr .r13) <<< 25 + 1) := by
    rw [hm2, hm1]
  have hr : s'.gpr .r12 = s.gpr .r12 * s.gpr .r13 := by rw [k2.1 _ (by decide), hr1]
  have hr' : s'.gpr .r14 = sl s.mem sp G0B 64 * (s.gpr .r12 * s.gpr .r13) := by
    rw [hr2, fs, d1, hm1, hsp, sl_write64 _ _ _ (by decide) (by decide) (by decide), hr1]
  have gdi : s'.gpr .rdi = s.gpr .rdi := hk.1 _ (by decide)
  have sk : SKeep s s' := sk_w1 hk (by decide) hm (by decide)
  have g := hk.1
  simp only [hsp] at hm gdi
  refine ⟨T2_next h0 sk ?_ ?_ ?_, gk_of hk.1 (by decide)⟩
  · tab2
    simp (disch := decide) only [hm, sl_wself, sl_write64]
    simp only [hsl, hrg, V2.u1, V2.u1p, V2.q1, V2.q1p, V2.ka, V2.h, V2.K, V2.fib, V2.kd, V2.h2, V2.J, and_self]
  · tab2
    simp only [g, hr, hr', hsl, hrg, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, not_false_eq_true, false_or, or_self, V2.u1, V2.u1p, V2.q1, V2.q1p, V2.ka, V2.h, V2.K, V2.fib, V2.kd, V2.h2, V2.J, and_self]
  · intro o a b c d e
    rw [hm]
    exact sl_write64 _ _ _ (by simp only [LL, J128] at d ⊢; omega) b (by decide)

/-- Base, through a write of `XX`, `YY` and of slots below `BIASV`. -/
theorem Base.of_xy {U : UIn} {s s' : State} (hB : Base U s) (mk : MKeep s s')
    (hq : ∀ r k, k < 4 → r ≠ XX → r ≠ YY → qw s' r k = qw s r k)
    (hf : ∀ o k, BIASV ≤ o → o < 2 ^ 32 → fq s' o k = fq s o k) : Base U s' := by
  obtain ⟨⟨r, hr, hc, hl⟩, hl'⟩ := hB
  refine ⟨⟨r, by rw [mk.wr]; exact hr, by rw [mk.gpr]; exact hc, hl⟩, fun k hk => ?_⟩
  obtain ⟨a, b, c, d, e, f, g, i, j, m⟩ := hl' k hk
  refine ⟨by rw [hq _ _ hk (by decide) (by decide)]; exact a, by rw [hq _ _ hk (by decide) (by decide)]; exact b,
    by rw [hq _ _ hk (by decide) (by decide)]; exact c, by rw [hq _ _ hk (by decide) (by decide)]; exact d,
    by rw [hq _ _ hk (by decide) (by decide)]; exact e, ?_, ?_, ?_, ?_, fun j' hj' => ?_⟩
  · rw [hf _ _ (by decide) (by decide)]; exact f
  · rw [hf _ _ (by decide) (by decide)]; exact g
  · rw [hf _ _ (by decide) (by decide)]; exact i
  · rw [hf _ _ (by decide) (by decide)]; exact j
  · rw [hf _ _ (by simp only [BIASV, MV]; omega) (by simp only [MV]; omega)]; exact m j' hj'

theorem Prog.of_xy {U : UIn} {p : Nat} {s s' : State} (hP : Prog U p s)
    (hq : ∀ r k, k < 4 → r ≠ XX → r ≠ YY → qw s' r k = qw s r k)
    (hf : ∀ o k, BIASV ≤ o → o < 2 ^ 32 → fq s' o k = fq s o k) : Prog U p s' := by
  intro k hk
  obtain ⟨a, b, c, d, e, f, g⟩ := hP k hk
  have hs : ∀ j, j < 13 → fq s' (XV + 32 * j) k = fq s (XV + 32 * j) k := fun j hj =>
    hf _ _ (by simp only [BIASV, XV]; omega) (by simp only [XV]; omega)
  simp only [hq _ _ hk (by decide : T0 ≠ XX) (by decide), hq _ _ hk (by decide : T1 ≠ XX) (by decide),
    hq _ _ hk (by decide : SUM ≠ XX) (by decide), hq _ _ hk (by decide : NXT ≠ XX) (by decide)]
  exact ⟨a, b, c, d, fun j h1 h2 => by rw [hs j h2]; exact e j h1 h2,
    fun j h1 h2 => by rw [hs j (by omega)]; exact f j h1 h2, fun h1 => by rw [hs 12 (by decide)]; exact g h1⟩

set_option linter.unusedSimpArgs false in
theorem it2_6 {U : UIn} {v : V2} {sp : Addr} {m0 : Mem} {p : Nat} {s : State} (h : T2 U v sp m0 p 6 s) :
    WP isa (.block (side2.getD 6 [])) s fun s' =>
      T2 U v sp m0 p 7 s' ∧ Inv52.GKeep [.r12, .r13, .r14, .r15] s s' := by
  obtain ⟨hB, hP, hsp, hsl, hrg, hK⟩ := h
  have hF := hB.frame
  show WP isa (.block [.vmovqLoad XX (fr U1), .vmovqLoad YY (fr V1), vbin128 .vpunpcklqdq XX XX YY,
    .vmovdquStore .l128 (fr CA) XX, .vop (.vpshufd .l128 XX XX 0x4e), .vmovdquStore .l128 (fr CAS) XX]) s _
  refine (col_ok s hF (a := U1) (b := V1) (d := CA) (ds := CAS) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)).mono fun s' ⟨mk, hv, hfr, hq⟩ => ?_
  have g := mk.gpr
  have e0 := hv 0 (by decide)
  have e1 := hv 1 (by decide)
  simp only [g, hsp, Nat.mul_zero, Nat.add_zero, Nat.mul_one, ↓reduceIte, Nat.one_ne_zero] at e0 e1
  have k8 : ∀ o, o < 2 ^ 32 → (o + 8 ≤ CA ∨ CA + 16 ≤ o) → (o + 8 ≤ CAS ∨ CAS + 16 ≤ o) →
      sl s'.mem sp o 64 = sl s.mem sp o 64 := fun o h1 h2 h3 => by
    have := hfr o 64 (by decide) (by omega) h2 h3; rwa [g, hsp] at this
  have hf : ∀ o k, BIASV ≤ o → o < 2 ^ 32 → fq s' o k = fq s o k := fun o k h1 h2 => by
    simp only [fq]; rw [hfr o 256 (by decide) (by omega) (.inr (by simp only [CA, BIASV] at h1 ⊢; omega))
      (.inr (by simp only [CAS, BIASV] at h1 ⊢; omega))]
  refine ⟨⟨hB.of_xy mk hq hf, hP.of_xy hq hf, by rw [g]; exact hsp, ?_, ?_, fun o a b c d e f => ?_⟩,
    fun r _ => by rw [g]⟩
  · tab2
    simp (disch := decide) only [k8, e0.1, e0.2, e1.1, e1.2]
    simp only [hsl, hrg, and_self]
  · tab2
    simp only [g, hrg, and_self]
  · rw [k8 o b (by simp only [CA, CA, CBS] at e ⊢; omega) (by simp only [CAS, CA, CBS] at e ⊢; omega)]
    exact hK o a b c d e f

set_option linter.unusedSimpArgs false in
theorem it2_7 {U : UIn} {v : V2} {sp : Addr} {m0 : Mem} {p : Nat} {s : State} (h : T2 U v sp m0 p 7 s) :
    WP isa (.block (side2.getD 7 [])) s fun s' =>
      T2 U v sp m0 p 8 s' ∧ Inv52.GKeep [.r12, .r13, .r14, .r15] s s' := by
  obtain ⟨hB, hP, hsp, hsl, hrg, hK⟩ := h
  have hF := hB.frame
  show WP isa (.block [.vmovqLoad XX (fr Q1), .vmovqLoad YY (fr R1), vbin128 .vpunpcklqdq XX XX YY,
    .vmovdquStore .l128 (fr CB) XX, .vop (.vpshufd .l128 XX XX 0x4e), .vmovdquStore .l128 (fr CBS) XX]) s _
  refine (col_ok s hF (a := Q1) (b := R1) (d := CB) (ds := CBS) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)).mono fun s' ⟨mk, hv, hfr, hq⟩ => ?_
  have g := mk.gpr
  have e0 := hv 0 (by decide)
  have e1 := hv 1 (by decide)
  simp only [g, hsp, Nat.mul_zero, Nat.add_zero, Nat.mul_one, ↓reduceIte, Nat.one_ne_zero] at e0 e1
  have k8 : ∀ o, o < 2 ^ 32 → (o + 8 ≤ CB ∨ CB + 16 ≤ o) → (o + 8 ≤ CBS ∨ CBS + 16 ≤ o) →
      sl s'.mem sp o 64 = sl s.mem sp o 64 := fun o h1 h2 h3 => by
    have := hfr o 64 (by decide) (by omega) h2 h3; rwa [g, hsp] at this
  have hf : ∀ o k, BIASV ≤ o → o < 2 ^ 32 → fq s' o k = fq s o k := fun o k h1 h2 => by
    simp only [fq]; rw [hfr o 256 (by decide) (by omega) (.inr (by simp only [CB, BIASV] at h1 ⊢; omega))
      (.inr (by simp only [CBS, BIASV] at h1 ⊢; omega))]
  refine ⟨⟨hB.of_xy mk hq hf, hP.of_xy hq hf, by rw [g]; exact hsp, ?_, ?_, fun o a b c d e f => ?_⟩,
    fun r _ => by rw [g]⟩
  · tab2
    simp (disch := decide) only [k8, e0.1, e0.2, e1.1, e1.2]
    simp only [hsl, hrg, and_self]
  · tab2
    simp only [g, hrg, and_self]
  · rw [k8 o b (by simp only [CB, CA, CBS] at e ⊢; omega) (by simp only [CBS, CA, CBS] at e ⊢; omega)]
    exact hK o a b c d e f

set_option linter.unusedSimpArgs false in
theorem slots2_sat (v : V2) (k : Nat) : slots2 v (k + 20) = slots2 v (k + 19) := by
  simp (disch := omega) only [slots2, ite_eq_left, ite_eq_right]

set_option linter.unusedSimpArgs false in
theorem regs2_sat (v : V2) (k : Nat) : regs2 v (k + 20) = regs2 v (k + 19) := by
  simp (disch := omega) only [regs2, ite_eq_left, ite_eq_right]

/-- The second group's side items, each. -/
theorem it2 {U : UIn} {v : V2} {sp : Addr} {m0 : Mem} {p : Nat} {s : State} :
    ∀ k, k < 25 → T2 U v sp m0 p k s → WP isa (.block (side2.getD k [])) s fun s' =>
      T2 U v sp m0 p (k + 1) s' ∧ Inv52.GKeep [.r12, .r13, .r14, .r15] s s'
  | 0, _, h => it2_0 h
  | 1, _, h => it2_1 h
  | 2, _, h => it2_2 h
  | 3, _, h => it2_3 h
  | 4, _, h => it2_4 h
  | 5, _, h => it2_5 h
  | 6, _, h => it2_6 h
  | 7, _, h => it2_7 h
  | 8, _, h => it2_8 h
  | 9, _, h => it2_9 h
  | 10, _, h => it2_10 h
  | 11, _, h => it2_11 h
  | 12, _, h => it2_12 h
  | 13, _, h => it2_13 h
  | 14, _, h => it2_14 h
  | 15, _, h => it2_15 h
  | 16, _, h => it2_16 h
  | 17, _, h => it2_17 h
  | 18, _, h => it2_18 h
  | k + 19, _, h => by
    have hl : side2.length = 19 := rfl
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    obtain ⟨a, b, c, d, e, f⟩ := h
    exact WP.block_nil ⟨⟨a, b, c, by rw [slots2_sat]; exact d, by rw [regs2_sat]; exact e, f⟩, fun _ _ => rfl⟩

theorem side2At_eq : ∀ j, j < 25 → side2At j = (if j % 4 = 0 ∧ j ≤ 20 then piece (8 + j / 4) else []) ++ side2.getD j []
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
  | _ + 25, h => absurd h (by omega)

/-- Pieces of the update done before the second group's item `j`. -/
def pc2 (j : Nat) : Nat := 8 + min 6 ((j + 3) / 4)

theorem side2L_get (j : Nat) (h : j < side2L.length) : side2L[j] = side2At j := by
  simp only [side2L, List.getElem_map, List.getElem_range]

/-- The second group: 25 steps on from `w`, with the update's last six pieces and the side work's
values beside them. -/
theorem group2_ok (U : UIn) (v : V2) (w : Regs Word) {a : Nat} {s : State}
    (hT : T2 U v (s.gpr .rdi) s.mem 8 0 s) (hC : Inv52.Chain w a firstHalf.2 s) (hR : Inv52.RotIn firstHalf.2) :
    WP isa (.block (group 25 25 firstHalf.2 side2L).1) s fun s' =>
      T2 U v (s.gpr .rdi) s.mem 14 25 s' ∧ Inv52.Chain w (a + 25) rotB s' ∧ Inv52.RotIn rotB ∧
        Inv52.GKeep Inv52.PRegs s s' := by
  have hl : side2L.length = 25 := rfl
  have := Inv52.group_ok side2L (fun j => T2 U v (s.gpr .rdi) s.mem (pc2 j) j) (Inv52.C1 s w)
    (fun a r j t hS hC => T2_step hS hC)
    (fun j a r t h hS hC => by
      rw [side2L_get j h, side2At_eq j (by omega), WP.block_append_iff]
      have hp : WP isa (.block (if j % 4 = 0 ∧ j ≤ 20 then piece (8 + j / 4) else [])) t fun t1 =>
          T2 U v (s.gpr .rdi) s.mem (pc2 (j + 1)) j t1 ∧ t1.gpr = t.gpr := by
        split
        · rename_i hc
          have e1 : pc2 j = 8 + j / 4 := by simp only [pc2]; omega
          have e2 : pc2 (j + 1) = 8 + j / 4 + 1 := by simp only [pc2]; omega
          rw [e1] at hS
          rw [e2]
          exact T2_piece hS (by omega)
        · rename_i hc
          have e : pc2 (j + 1) = pc2 j := by simp only [pc2]; omega
          rw [e]
          exact WP.block_nil ⟨hS, rfl⟩
      refine hp.mono fun t1 ⟨h1, g1⟩ => (it2 j (by omega) h1).mono fun t2 ⟨h2, g2⟩ => ⟨h2, ?_⟩
      have k : ∀ y, y ≠ .r12 → y ≠ .r13 → y ≠ .r14 → y ≠ .r15 → t2.gpr y = t.gpr y := fun y a b c d => by
        rw [g2 y (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨a, b, c, d⟩), g1]
      have nB := Inv52.not7 (hC.2.1 _ (List.mem_cons_self ..))
      have nc := Inv52.not7 (hC.2.1 _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
      exact ⟨hC.1.of (k _ (by decide) (by decide) (by decide) (by decide))
          (k _ (by decide) (by decide) (by decide) (by decide))
          (k _ nB.2.2.1 nB.2.2.2.1 nB.2.2.2.2.1 nB.2.2.2.2.2.1) (k _ nc.2.2.1 nc.2.2.2.1 nc.2.2.2.2.1 nc.2.2.2.2.2.1),
        hC.2.1, fun y hy => (k y (Inv52.notP hy).2.2.2.1 (Inv52.notP hy).2.2.2.2.1 (Inv52.notP hy).2.2.2.2.2.1
          (Inv52.notP hy).2.2.2.2.2.2).trans (hC.2.2 y hy)⟩)
    25 25 firstHalf.2 0 a s (Nat.zero_le _) hT ⟨hC, hR, fun _ _ => rfl⟩
  rw [List.drop_zero, hl, group2_rot] at this
  exact this.mono fun s' ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, h4⟩

/-! ## The hand-over -/

/-- The hand-over's `v₁`, `r₁` from the first group's `A`, `B`, and the second group's `A`, `B`
(before its marker) from `γ`. -/
def hoV1 (A : BitVec 64) : BitVec 64 := (A + 0x100000000 * BitVec.ofNat 64 1 + BitVec.ofInt 64 0).sshiftRight 33
def hoR1 (B : BitVec 64) : BitVec 64 := (B + 0x100000000 * BitVec.ofNat 64 2 + BitVec.ofInt 64 0).sshiftRight 34
def hoA (A g : BitVec 64) : BitVec 64 := ((g * hoV1 A + A).setWidth 32 &&& 0x7fffffc0).setWidth 64
def hoB (B g : BitVec 64) : BitVec 64 := (((g + g) * hoR1 B + B).setWidth 32 &&& 0xffffff80).setWidth 64

/-- The second group's side work's start, from the first group's `A`, `B`, `f₀`, `g₀`, `γ₆₄`
and the update. -/
def v2Of (U : UIn) (A B f g0 g : BitVec 64) : V2 :=
  ⟨hoV1 A, hoR1 B, hoA A g >>> 6, A, B, g0, Inv52.fiW f, hoB B g >>> 7, fhU U 0, fhU U 1⟩

theorem fh_rot : firstHalf.2 = ⟨.rcx, .rdx, [.rsi, .rbx, .rax, .r8, .r11]⟩ := by rw [firstHalf_rot]; rfl

theorem rotOk_fh : Inv52.RotOk firstHalf.2 := by rw [fh_rot]; exact ⟨rfl, by decide⟩

theorem rotIn_fh : Inv52.RotIn firstHalf.2 := by
  rw [fh_rot]
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem fh_B : firstHalf.2.B = .rcx := by rw [fh_rot]
theorem fh_c : firstHalf.2.c = .rdx := by rw [fh_rot]

/-- The slots no half of a pass writes: `K60`, the count, `MASK33` and the saved registers. -/
def keepL : List Nat := [K60, CNT, MASK33, SAV, SAV + 8, SAV + 16, SAV + 24]

/-- Those slots as in `m`. -/
def KS (sp : Addr) (m : Mem) (s : State) : Prop := ∀ o ∈ keepL, sl s.mem sp o 64 = sl m sp o 64

theorem keepL_of {o : Nat} (h : o ∈ keepL) : o < 2 ^ 32 ∧ o % 8 = 0 ∧ (o + 8 ≤ FH ∨ GAM128 + 8 ≤ o) ∧
    (o + 32 ≤ XV ∨ XV + 32 * 13 ≤ o) ∧ (o + 8 ≤ FIB ∨ R1 + 8 ≤ o) ∧ (o + 8 ≤ LL ∨ J128 + 8 ≤ o) ∧
    (o + 8 ≤ CA ∨ CBS + 16 ≤ o) ∧ (o + 8 ≤ G0B ∨ G0B + 8 ≤ o) ∧ (o + 8 ≤ BOLD ∨ BOLD + 8 ≤ o) ∧
    (o + 8 ≤ AOLD ∨ AOLD + 8 ≤ o) ∧ (o + 8 ≤ G0 ∨ G0 + 8 ≤ o) := by
  simp only [keepL, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem KS.trans {sp : Addr} {m : Mem} {t u : State} (h : KS sp m t) (h' : KS sp t.mem u) : KS sp m u :=
  fun o ho => (h' o ho).trans (h o ho)

set_option linter.unusedSimpArgs false in
/-- The hand-over: from the first group's end, the second group's start, its steps from the new
words `A'`, `B' ∨ 2^60` and the first group's counter. -/
theorem handover2_ok (U : UIn) (f g0 : BitVec 64) {sp : Addr} {m0 : Mem} {s : State}
    (hT : T U f g0 (fhU U 0) (fhU U 1) sp m0 8 8 s) (h10 : s.gpr .r10 = 0) :
    WP isa (.block (handover rotH).1) s fun s' =>
      T2 U (v2Of U (s.gpr .r9) (s.gpr .r11) f g0 (Inv52.gamW f g0 (fhU U 0) (fhU U 1) <<< 6)) sp s'.mem 8 0 s' ∧
      Inv52.Chain ⟨hoA (s.gpr .r9) (Inv52.gamW f g0 (fhU U 0) (fhU U 1) <<< 6),
        hoB (s.gpr .r11) (Inv52.gamW f g0 (fhU U 0) (fhU U 1) <<< 6) ||| sl s.mem sp K60 64, s.gpr .rdx⟩
        0 firstHalf.2 s' ∧ Inv52.GKeep hoRegs s s' ∧ KS sp s.mem s' := by
  obtain ⟨hB, hP, hS, hK⟩ := hT
  simp only [Inv52.Sc1] at hS
  obtain ⟨-, hsp, -, hg0, hfh, hgh, hfi, hg64, hg128⟩ := hS
  rw [sl52] at hg0 hfh hgh hfi hg64 hg128
  refine (ho_ok hB.frame).mono fun s' ⟨a9, acx, a15, a12, a13, a14, hm, hk⟩ => ?_
  simp only [fs, hsp, hg64, hg128] at a9 acx a15 a12 hm
  have gdi : s'.gpr .rdi = s.gpr .rdi := hk.1 _ (by decide)
  have sk : SKeep s s' := ⟨hk.2.1, hk.2.2.1, fun o j h1 h2 => by
    simp only [fq, gdi, hsp, hm]
    rw [sl_write _ _ _ (by decide) (by omega) (by decide) (.inr (by simp only [G0B, BIASV] at h1 ⊢; omega)),
      sl_write _ _ _ (by decide) (by omega) (by decide) (.inr (by simp only [BOLD, BIASV] at h1 ⊢; omega)),
      sl_write _ _ _ (by decide) (by omega) (by decide) (.inr (by simp only [AOLD, BIASV] at h1 ⊢; omega))],
    gdi, hk.2.2.2.2⟩
  have ks : KS sp s.mem s' := fun o ho => by
    obtain ⟨a, -, -, -, -, -, -, b, c, d, -⟩ := keepL_of ho
    rw [hm, sl_write64 _ _ _ b a (by decide), sl_write64 _ _ _ c a (by decide), sl_write64 _ _ _ d a (by decide)]
  refine ⟨⟨hB.of_skeep sk, hP.of_skeep sk, gdi.trans hsp, ?_, ?_, fun _ _ _ _ _ _ _ => rfl⟩, ⟨rotOk_fh, ?_, ?_⟩,
    fun r hr => hk.1 r hr, ks⟩
  · tab2
    simp (disch := decide) only [hm, sl_wself, sl_write64]
    simp only [v2Of, hg0, hfi, hfh, hgh, hoA, hoB, hoV1, hoR1, and_self]
  · tab2
    simp only [v2Of, a13, a14, a15, hoA, hoV1, hoR1, and_self]
  · rw [hk.1 _ (by decide)]; exact h10
  · rw [fh_B, fh_c, hk.1 .rdx (by decide), a9, acx]
    simp only [hoA, hoB, hoV1, hoR1, Nat.repeat]

/-! ## The boundary -/

/-- The boundary's `v₂`, `r₂`, the next pass's `A`, `B`, and `u₂`, `q₂`, from the second group's
`A`, `B` and its side work's values `v`. -/
def bV2 (A : BitVec 64) : BitVec 64 := (A + 0x200000000 * BitVec.ofNat 64 1 + BitVec.ofInt 64 0).sshiftRight 34
def bR2 (B : BitVec 64) : BitVec 64 := (B + 0x200000000 * BitVec.ofNat 64 2 + BitVec.ofInt 64 0).sshiftRight 35
def bA (v : V2) (A : BitVec 64) : BitVec 64 :=
  (((A &&& BitVec.ofInt 64 (-64)) * (v.K <<< 25 + 1) + v.J * bV2 A).setWidth 32).setWidth 64
def bB (v : V2) (B m33 k60 : BitVec 64) : BitVec 64 :=
  ((B &&& BitVec.ofInt 64 (-128)) * (v.K <<< 25 + 1) + (v.J + v.J) * bR2 B &&& m33) ||| k60
def bU2 (v : V2) (A : BitVec 64) : BitVec 64 :=
  ((((A &&& BitVec.ofInt 64 (-64)) <<< 19 - v.g0b * bV2 A) * v.fib) <<< 32).sshiftRight 32
def bQ2 (v : V2) (B : BitVec 64) : BitVec 64 :=
  ((((B &&& BitVec.ofInt 64 (-128)) <<< 18 - v.g0b * bR2 B) * v.fib) <<< 32).sshiftRight 32
/-- The next pass's `g₀`. -/
def bG0 (B : BitVec 64) : BitVec 64 := ((B >>> 7).setWidth 32 &&& 0x3ffffff).setWidth 64

/-- The pass's matrix entry for the lanes' pair `i` (`M₁₁` for `f`, `M₂₂` for `g`), from the second
group's `u₂, q₂, v₂, r₂` and the first group's columns. -/
def mDiag (v : V2) (u2 q2 v2 r2 : BitVec 64) (i : Nat) : BitVec 64 :=
  mulS (if i = 0 then u2 else q2) (if i = 0 then v.u1 else v.v1) +
    mulS (if i = 0 then v2 else r2) (if i = 0 then v.q1 else v.r1)
/-- The entry across (`M₁₂` for `f`, `M₂₁` for `g`). -/
def mAcr (v : V2) (u2 q2 v2 r2 : BitVec 64) (i : Nat) : BitVec 64 :=
  mulS (if i = 0 then u2 else q2) (if i = 0 then v.v1 else v.u1) +
    mulS (if i = 0 then v2 else r2) (if i = 0 then v.r1 else v.q1)

/-- The next pass's update: the lanes this one leaves, by the pass's matrix scaled to `2^60` and split. -/
def UIn.nxt (U : UIn) (v : V2) (u2 q2 v2 r2 : BitVec 64) : UIn where
  X j k := if j < 12 then (U.W k).sum (j + 2) &&& wd (2 ^ 30 - 1) else (U.W k).sum 13 >>> 30
  M := U.M
  LO k := mDiag v u2 q2 v2 r2 (k % 2) <<< 9 &&& wd (2 ^ 30 - 1)
  LO' k := mAcr v u2 q2 v2 r2 (k % 2) <<< 9 &&& wd (2 ^ 30 - 1)
  HI k := mDiag v u2 q2 v2 r2 (k % 2) >>> 21
  HI' k := mAcr v u2 q2 v2 r2 (k % 2) >>> 21
  inv := U.inv
  mde := U.mde

set_option linter.unusedSimpArgs false in
/-- The boundary: from the second group's end, the next pass's first group's start, its update's
inputs (`UIn.nxt`), its words `A`, `B` and the counter. -/
theorem bndry_ok {U : UIn} {v : V2} {sp : Addr} {m0 : Mem} {s : State} (hT : T2 U v sp m0 14 25 s) :
    WP isa (.block (boundary rotB)) s fun s' =>
      T (U.nxt v (bU2 v (s.gpr .r9)) (bQ2 v (s.gpr .rbx)) (bV2 (s.gpr .r9)) (bR2 (s.gpr .rbx)))
        (bA v (s.gpr .r9) >>> 6) (bG0 (bB v (s.gpr .rbx) (sl s.mem sp MASK33 64) (sl s.mem sp K60 64))) v.fh v.gh
        sp s'.mem 0 0 s' ∧
      s'.gpr .r9 = bA v (s.gpr .r9) ∧ s'.gpr .rbx = bB v (s.gpr .rbx) (sl s.mem sp MASK33 64) (sl s.mem sp K60 64) ∧
      s'.gpr .r11 = s.gpr .r8 ∧ Inv52.GKeep bndRegs s s' ∧ KS sp s.mem s' := by
  obtain ⟨hB, hP, hsp, hsl, hrg, hK⟩ := hT
  have hF := hB.frame
  tab2
  rw [boundary, WP.block_append_iff]
  refine (bnd_ok hF).mono fun s1 ⟨a9, abx, a12, a13, a14, a15, aax, a11, hm, hk⟩ => ?_
  simp only [fs, hsp, hsl] at a9 abx a12 a15 aax hm
  have gdi1 : s1.gpr .rdi = s.gpr .rdi := hk.1 _ (by decide)
  have hF1 : FrameOk s1 := hF.of_rdi gdi1 hk.2.2.2.2
  refine (mat_ok s1 hF1).mono fun s' ⟨vk, hq⟩ => ?_
  have gdi : s'.gpr .rdi = sp := by rw [vk.gpr, gdi1, hsp]
  have hm' : s'.mem = s.mem.writeW (sp + BitVec.ofNat 64 G0)
      (bG0 (bB v (s.gpr .rbx) (sl s.mem sp MASK33 64) (sl s.mem sp K60 64))) := by
    rw [vk.mem, hm]; rfl
  have fqk : ∀ o k, BIASV ≤ o → o < 2 ^ 32 → fq s' o k = fq s o k := fun o k h1 h2 => by
    simp only [fq, gdi, hsp, hm']
    rw [sl_write _ _ _ (by decide) (by omega) (by decide) (.inr (by simp only [G0, BIASV] at h1 ⊢; omega))]
  have s8 : ∀ o, (o + 8 ≤ G0 ∨ G0 + 8 ≤ o) → o < 2 ^ 32 → sl s'.mem sp o 64 = sl s.mem sp o 64 := fun o h1 h2 => by
    rw [hm']; exact sl_write64 _ _ _ h1 h2 (by decide)
  have qs : ∀ r k, k < 4 → r ≠ XX → r ≠ YY → r ≠ PP → r ≠ QQ → r ≠ RR → r ≠ LO0 → r ≠ HI0 → r ≠ LO1 →
      r ≠ HI1 → qw s' r k = qw s r k := fun r k hk4 a b c d e f g i j => by
    rw [(hq k hk4).2.2.2.2 r a b c d e f g i j]; simp only [qw, State.lane, hk.2.1, hk.2.2.1]
  have me : ∀ c d i, i < 2 → c + 8 * i + 8 ≤ CBS + 16 → CA ≤ c → CA ≤ d → d + 8 * i + 8 ≤ CBS + 16 →
      matE s1 c d i = mulS (if i = 0 then s1.gpr .r15 else s1.gpr .rax) (sl s.mem sp (c + 8 * i) 64) +
        mulS (if i = 0 then s1.gpr .r13 else s1.gpr .r14) (sl s.mem sp (d + 8 * i) 64) := by
    intro c d i hi h1 h2 h3 h4
    simp only [matE, gdi1, hsp, hm]
    rw [sl_write64 _ _ _ (by simp only [G0, CA, CBS] at *; omega) (by simp only [CBS] at h1; omega) (by decide),
      sl_write64 _ _ _ (by simp only [G0, CA, CBS] at *; omega) (by simp only [CBS] at h4; omega) (by decide)]
  have ks : KS sp s.mem s' := fun o ho => by
    obtain ⟨a, -, -, -, -, -, -, -, -, -, b⟩ := keepL_of ho
    exact s8 o b a
  refine ⟨⟨⟨hF1.of_rdi (by rw [vk.gpr]) vk.wr, fun k hk4 => ?_⟩, fun k hk4 => ?_, ?_, fun _ _ _ _ => rfl⟩,
    by rw [vk.gpr, a9]; rfl, by rw [vk.gpr, abx]; rfl, by rw [vk.gpr, a11], fun r hr => by rw [vk.gpr]; exact hk.1 r hr,
    ks⟩
  · obtain ⟨-, -, -, -, mk, bi, nb, iv, md, mv⟩ := hB.lanes k hk4
    obtain ⟨l0, h0, l1, h1', -⟩ := hq k hk4
    have mk1 : qw s1 MASK k = wd (2 ^ 30 - 1) := by simp only [qw, State.lane, hk.2.1, hk.2.2.1]; exact mk
    have hk2 : k % 2 < 2 := Nat.mod_lt _ (by decide)
    have eD : matE s1 CA CB (k % 2) = mDiag v (bU2 v (s.gpr .r9)) (bQ2 v (s.gpr .rbx)) (bV2 (s.gpr .r9))
        (bR2 (s.gpr .rbx)) (k % 2) := by
      rw [me _ _ _ hk2 (by simp only [CA, CBS]; omega) (le_refl _) (by decide) (by simp only [CB, CBS]; omega)]
      rcases (by omega : k % 2 = 0 ∨ k % 2 = 1) with e | e <;> rw [e] <;>
        simp only [mDiag, a13, a14, a15, aax, hsl, bU2, bQ2, bV2, bR2, ↓reduceIte, Nat.mul_zero, Nat.add_zero,
          Nat.mul_one, Nat.one_ne_zero]
    have eA : matE s1 CAS CBS (k % 2) = mAcr v (bU2 v (s.gpr .r9)) (bQ2 v (s.gpr .rbx)) (bV2 (s.gpr .r9))
        (bR2 (s.gpr .rbx)) (k % 2) := by
      rw [me _ _ _ hk2 (by simp only [CAS, CBS]; omega) (by decide) (by decide) (by simp only [CBS]; omega)]
      rcases (by omega : k % 2 = 0 ∨ k % 2 = 1) with e | e <;> rw [e] <;>
        simp only [mAcr, a13, a14, a15, aax, hsl, bU2, bQ2, bV2, bR2, ↓reduceIte, Nat.mul_zero, Nat.add_zero,
          Nat.mul_one, Nat.one_ne_zero]
    refine ⟨by rw [l0, eD, mk1]; rfl, by rw [l1, eA, mk1]; rfl, by rw [h0, eD]; rfl, by rw [h1', eA]; rfl,
      by rw [qs _ _ hk4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)]; exact mk, by rw [fqk _ _ (by decide) (by decide)]; exact bi,
      by rw [fqk _ _ (by decide) (by decide)]; exact nb, by rw [fqk _ _ (by decide) (by decide)]; exact iv,
      by rw [fqk _ _ (by decide) (by decide)]; exact md, fun j hj => ?_⟩
    rw [fqk _ _ (by simp only [BIASV, MV]; omega) (by simp only [MV]; omega)]; exact mv j hj
  · obtain ⟨-, -, -, -, -, hx, ht⟩ := hP k hk4
    refine ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
      fun h => absurd h (by decide), fun j _ hj => ?_, fun j h _ => absurd h (by omega), fun h => absurd h (by decide)⟩
    rw [fqk _ _ (by simp only [BIASV, XV]; omega) (by simp only [XV]; omega)]
    show _ = if j < 12 then _ else _
    split
    · exact hx j (by omega) (by omega)
    · rw [show j = 12 by omega]; exact ht rfl
  · simp only [Inv52.Sc1, sl52]
    refine ⟨(hF1.of_rdi (by rw [vk.gpr]) vk.wr).ifma, gdi, by rw [vk.gpr, a12]; rfl, ?_, ?_, ?_, trivial⟩
    · rw [hm', sl_wself]
    · rw [s8 FH (by decide) (by decide)]; exact hsl.2.2.2.2.2.1
    · rw [s8 GH (by decide) (by decide)]; exact hsl.2.2.2.2.2.2.1

/-! ## The halves of a pass -/

/-- `n` steps from `w`. -/
abbrev wN (w : Regs Word) (n : Nat) : Regs Word := Nat.repeat Inv52.doitStep n w

theorem chain_eq {w : Regs Word} {a : Nat} {r : Rot} {s : State} (h : Inv52.Chain w a r s) :
    s.gpr .r9 = (wN w a).a ∧ s.gpr r.B = (wN w a).g ∧ s.gpr r.c = (wN w a).c := by
  obtain ⟨-, -, e⟩ := h
  refine ⟨?_, ?_, ?_⟩ <;> rw [wN, ← e]

theorem rotH_B : rotH.B = .r11 := rfl
theorem rotH_c : rotH.c = .rdx := rfl

/-- The first group and the hand-over: 26 steps from `w`, the update's first eight pieces, and the
second group's start. -/
theorem firstHalf_ok (U : UIn) (f g0 fh0 gh0 : BitVec 64) (w : Regs Word) {s : State}
    (hT : T U f g0 fh0 gh0 (s.gpr .rdi) s.mem 0 0 s) (hC : Inv52.Chain w 0 Rot.init s) :
    WP isa (.block firstHalf.1) s fun s' =>
      T2 U (v2Of U (wN w 26).a (wN w 26).g f g0 (Inv52.gamW f g0 (fhU U 0) (fhU U 1) <<< 6)) (s.gpr .rdi)
        s'.mem 8 0 s' ∧
      Inv52.Chain ⟨hoA (wN w 26).a (Inv52.gamW f g0 (fhU U 0) (fhU U 1) <<< 6),
        hoB (wN w 26).g (Inv52.gamW f g0 (fhU U 0) (fhU U 1) <<< 6) ||| sl s.mem (s.gpr .rdi) K60 64,
        (wN w 26).c⟩ 0 firstHalf.2 s' ∧ Inv52.GKeep Inv52.PRegs s s' ∧ KS (s.gpr .rdi) s.mem s' := by
  rw [firstHalf_eq]
  refine WP.block_append ((group1_ok U f g0 fh0 gh0 w hT hC).mono fun t ⟨hT1, hC1, _, hg1⟩ => ?_)
  rw [group1_rot] at hC1
  obtain ⟨e9, eB, ec⟩ := chain_eq hC1
  rw [rotH_B] at eB
  rw [rotH_c] at ec
  have hk60 : sl t.mem (s.gpr .rdi) K60 64 = sl s.mem (s.gpr .rdi) K60 64 :=
    hT1.2.2.2 K60 (.inl (by decide)) (.inl (by decide)) (by decide)
  refine (handover2_ok U f g0 hT1 hC1.2.1).mono fun s' ⟨h1, h2, h3, h4⟩ => ?_
  rw [e9, eB, ec, hk60] at h2
  rw [e9, eB] at h1
  have ks : KS (s.gpr .rdi) s.mem t := fun o ho => by
    obtain ⟨a, -, b, c, -⟩ := keepL_of ho
    exact hT1.2.2.2 o b c a
  refine ⟨h1, h2, fun r hr => (h3 r fun m => hr ?_).trans (hg1 r hr), ks.trans h4⟩
  simp only [hoRegs, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem rotB_B : rotB.B = .rbx := rfl
theorem rotB_c : rotB.c = .r8 := rfl

/-- The second group and the boundary: 25 steps from `w`, the update's last six pieces, and the next
pass's start. -/
theorem secondHalf_ok (U : UIn) (v : V2) (w : Regs Word) {s : State}
    (hT : T2 U v (s.gpr .rdi) s.mem 8 0 s) (hC : Inv52.Chain w 0 firstHalf.2 s) :
    WP isa (.block secondHalf) s fun s' =>
      T (U.nxt v (bU2 v (wN w 25).a) (bQ2 v (wN w 25).g) (bV2 (wN w 25).a) (bR2 (wN w 25).g))
        (bA v (wN w 25).a >>> 6)
        (bG0 (bB v (wN w 25).g (sl s.mem (s.gpr .rdi) MASK33 64) (sl s.mem (s.gpr .rdi) K60 64))) v.fh v.gh
        (s.gpr .rdi) s'.mem 0 0 s' ∧
      Inv52.Chain ⟨bA v (wN w 25).a, bB v (wN w 25).g (sl s.mem (s.gpr .rdi) MASK33 64)
        (sl s.mem (s.gpr .rdi) K60 64), (wN w 25).c⟩ 0 Rot.init s' ∧ Inv52.GKeep Inv52.PRegs s s' ∧
        KS (s.gpr .rdi) s.mem s' := by
  rw [secondHalf_eq]
  refine WP.block_append ((group2_ok U v w hT hC rotIn_fh).mono fun t ⟨hT2, hC2, _, hg2⟩ => ?_)
  rw [Nat.zero_add] at hC2
  obtain ⟨e9, eB, ec⟩ := chain_eq hC2
  rw [rotB_B] at eB
  rw [rotB_c] at ec
  have hk : ∀ o, o ∈ [MASK33, K60] → sl t.mem (s.gpr .rdi) o 64 = sl s.mem (s.gpr .rdi) o 64 := by
    intro o ho
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl <;>
      exact hT2.2.2.2.2.2 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  refine (bndry_ok hT2).mono fun s' ⟨h1, a9, abx, a11, h3, h4⟩ => ?_
  rw [e9, eB, hk MASK33 (by simp), hk K60 (by simp)] at h1
  rw [eB, hk MASK33 (by simp), hk K60 (by simp)] at abx
  rw [e9] at a9
  rw [ec] at a11
  have ks : KS (s.gpr .rdi) s.mem t := fun o ho => by
    obtain ⟨a, b, -, c, d, e, f, -⟩ := keepL_of ho
    exact hT2.2.2.2.2.2 o b a d e f c
  refine ⟨h1, ⟨⟨rfl, by decide⟩, ?_, ?_⟩, fun r hr => (h3 r fun m => hr ?_).trans (hg2 r hr), ks.trans h4⟩
  · rw [h3 _ (by decide)]; exact hC2.2.1
  · show (⟨s'.gpr .r9, s'.gpr .rbx, s'.gpr .r11⟩ : Regs Word) = _
    rw [a9, abx, a11]; rfl
  · simp only [bndRegs, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

end VG.Proof.Weierstrass.X86_64.Inv30
