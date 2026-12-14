module

public import VerifiedGarbage.Proof.Fe58.AArch64.Neon.Dbl
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Fe58.AArch64.Neon.Lit
import VerifiedGarbage.Proof.Framework.Lit

/-!
# A P-521 mixed addition, two of its products at a time in AdvSIMD

Untrusted: everything here is checked by Lean. `maddN` adds the affine point in slots 13 and 14 to the accumulator as
`maddS 13 14` does (`maddN_mok`): its first and last steps in scalar code (`maddNH`, `maddNT`), and the nine products
between them in four stages (`maddNcode`): two NEON ones, twice, then two NEON ones woven with a scalar one (`hyb`),
twice. Each stage's results are those of steps (`maddN9`), which with the first and last give `maddS`'s result
(`maddN_ev`).
-/

@[expose] public section

namespace VG.Proof.Fe58.AArch64.Neon

open VG VG.AArch64 VG.Impl.Fe58.AArch64 VG.Impl.Fe58.AArch64.Neon VG.Proof.Fe58.AArch64

variable {b : Area}

/-! ## Independence of the woven code -/

theorem indM4 : Interleave.Indeps .x0 (mulC false .x0 (72 * 7)) (mulRest 10 8) := indeps_of_code (by lit_decide)
theorem indM5 : Interleave.Indeps .x0 (sqrC true .x0 (72 * 4)) (mulRest 10 2) := indeps_of_code (by lit_decide)

/-! ## A scalar step in line -/

/-- What a step's product and addend come to, as a number. -/
def stN (l : Nat → Nat → Nat) (s : Step) : Nat :=
  (match s.f with | some f => num (limF l s.e) * num (limF l f) | none => num (limF l s.e) * num (limF l s.e)) +
    num (limA l s.ad)

theorem limA_congr {l l' : Nat → Nat → Nat} {a : Ad} (h : ∀ n ∈ rdA a, ∀ i < 9, l n i = l' n i) :
    ∀ i < 9, limA l a i = limA l' a i := by
  intro i hi
  match a, h with
  | .no, _ => rfl
  | .one c n, h => simp only [limA, h n List.mem_cons_self i hi]
  | .two c n d k, h => simp only [limA, h n List.mem_cons_self i hi, h k (List.mem_cons_of_mem _ List.mem_cons_self) i hi]

theorem stN_congr {l l' : Nat → Nat → Nat} {s : Step} (h : ∀ n ∈ rdS s, ∀ i < 9, l n i = l' n i) : stN l s = stN l' s := by
  obtain ⟨o, e, f, ad⟩ := s
  have he : num (limF l e) = num (limF l' e) :=
    num_congr (limF_congr fun n hn => h n (List.mem_append_left _ (List.mem_append_left _ hn)))
  have ha : num (limA l ad) = num (limA l' ad) := num_congr (limA_congr fun n hn => h n (List.mem_append_right _ hn))
  cases f with
  | none => simp only [stN, he, ha]
  | some f =>
    have hf : num (limF l f) = num (limF l' f) :=
      num_congr (limF_congr fun n hn => h n (List.mem_append_left _ (List.mem_append_right _ hn)))
    simp only [stN, he, hf, ha]

theorem okS_out {s : Step} (h : okS s = true) : okN s.o = true ∧ (s.o != 14) = true := by
  simp only [okS, Bool.and_eq_true] at h
  exact h.1.1.1

theorem stN_el {p : Nat} [NeZero p] {Z : Nat} (hZ : Z + 2 = (2 ^ 58) ^ 9) (hp : Z = 2 * p) {E : Nat → Fin p}
    {V : List Nat} {m : M} (hV : Sv E V m) {s : Step} (hs : okS s = true) (hr : ∀ n ∈ rdS s, n ∈ V) :
    Fin.ofNat p (stN m.sl s) = Step.ev E s := by
  obtain ⟨o, e, f, ad⟩ := s
  simp only [okS, Bool.and_eq_true] at hs
  obtain ⟨⟨⟨_, he⟩, hf⟩, ha⟩ := hs
  have re : ∀ n ∈ rdF e, n ∈ V := fun n hn => hr n (List.mem_append_left _ (List.mem_append_left _ hn))
  have ra : ∀ n ∈ rdA ad, n ∈ V := fun n hn => hr n (List.mem_append_right _ hn)
  have Ee : el p (limF m.sl e) = Fo.ev E e :=
    (el_form hZ hp he fun n hn => hV.lt n (re n hn)).trans (evF hV re)
  have Ea : el p (limA m.sl ad) = Ad.ev E ad :=
    (el_add hZ hp ha fun n hn => hV.lt n (ra n hn)).trans (evA hV ra)
  match f, hf, hr with
  | some f, hf, hr =>
    have rf : ∀ n ∈ rdF f, n ∈ V := fun n hn => hr n (List.mem_append_left _ (List.mem_append_right _ hn))
    have Ef : el p (limF m.sl f) = Fo.ev E f := (el_form hZ hp hf fun n hn => hV.lt n (rf n hn)).trans (evF hV rf)
    show Fin.ofNat p (num (limF m.sl e) * num (limF m.sl f) + num (limA m.sl ad)) = Fo.ev E e * Fo.ev E f + Ad.ev E ad
    rw [fa, fm]
    exact congr (congrArg HAdd.hAdd (congr (congrArg HMul.hMul Ee) Ef)) Ea
  | none, _, _ =>
    show Fin.ofNat p (num (limF m.sl e) * num (limF m.sl e) + num (limA m.sl ad)) = Fo.ev E e * Fo.ev E e + Ad.ev E ad
    rw [fa, fm]
    exact congr (congrArg HAdd.hAdd (congr (congrArg HMul.hMul Ee) Ee)) Ea

/-- A scalar step, in line, its product through `x0`. -/
theorem scalS_ok {m : M} (c : Cx b m) {s : Step} (hs : okS s = true) (h7 : s.o ≤ 7)
    (rd : ∀ n ∈ rdS s, okN n = true ∧ ∀ i < 9, m.sl n i < lm n) {Z : Nat} (hZ : Z + 2 = (2 ^ 58) ^ 9) :
    T b (.block ((scalO s.e s.f s.o s.ad).1 ++ (scalO s.e s.f s.o s.ad).2)) m fun m' =>
      Res Z (9 * s.o) (stN m.sl s) m' ∧ Kp stepR (wrS s.o) m m' := by
  refine T.app (T.mono (pre_ok c.x0 hs rd) fun m₁ h => ?_)
  obtain ⟨o, e, f, ad⟩ := s
  have h7 : o ≤ 7 := h7
  have ho := (okS_out hs).1
  simp only [okS, Bool.and_eq_true] at hs
  obtain ⟨⟨⟨_, he⟩, hf⟩, _⟩ := hs
  have ho' := okN_rng ho
  have le := VG.Proof.Fe58.AArch64.limF_lt he fun n hn => (rd n (List.mem_append_left _ (List.mem_append_left _ hn))).2
  have hx0 : m₁.g .x0 = b.base := (h.kp.g _ (by decide)).trans c.x0
  have k1 : Kp stepR (wrS o) m m₁ :=
    h.kp.mono (fun _ h => List.mem_append_left _ (List.mem_append_left _ h)) fun _ h => .inr (.inl h)
  match f, hf, h.f, rd with
  | some f, hf, hB, rd =>
    have rf : ∀ n ∈ rdF f, okN n = true ∧ ∀ i < 9, m.sl n i < lm n :=
      fun n hn => rd n (List.mem_append_left _ (List.mem_append_right _ hn))
    exact T.mono (mulC_ok (u := 9 * o) (pv := 0) (o := 72 * o) ho' le
      (VG.Proof.Fe58.AArch64.limF_lt hf fun n hn => (rf n hn).2) hZ (ad != .no)
      ⟨h.a, hB f rfl, hx0, x0_atA hx0, .inr rfl⟩ h.ad)
      fun m' ⟨q, k⟩ => ⟨q, k1.trans k (fun _ h => List.mem_append_left _ (List.mem_append_right _ h))
        fun j hj => hj.elim .inl fun h => .inr (.inr h)⟩
  | none, _, _, _ =>
    exact T.mono (sqrC_ok (u := 9 * o) (pv := 0) (o := 72 * o) (c := fun i => (m₁.g (B i)).toNat) ho' le hZ (ad != .no)
      ⟨h.a, fun _ _ => rfl, hx0, x0_atA hx0, .inr rfl⟩ h.ad)
      fun m' ⟨q, k⟩ => ⟨q, k1.trans k (by decide) fun j hj => .inr (.inr hj)⟩

/-! ## The stages -/

theorem rdS_of {m : M} {V : List Nat} (hB : Bd V m) {s : Step} (h : ∀ n ∈ rdS s, n ∈ V ∧ okN n = true) :
    ∀ n ∈ rdS s, okN n = true ∧ ∀ i < 9, m.sl n i < lm n :=
  fun n hn => ⟨(h n hn).2, hB n (h n hn).1⟩

/-- `v = y b`, in scalar code. -/
def s4 : Step := ⟨7, .sc 1 14, some (.sc 1 8), .no⟩
/-- `X = r² - e - 2 w` for `r = v - Y`, in scalar code. -/
def s5 : Step := ⟨4, .diff 7 5, none, .two 1 10 2 8⟩

/-- The words the third stage writes: the scalar product's and the kernel's. -/
abbrev W4 : Nat → Prop := fun j => wrS 7 j ∨ rsW 10 8 j

/-- `e = h c` (slot 10) and `w = X c` (8) in AdvSIMD, and `v = y b` (7). -/
theorem hyb4_ok {m : M} (c : Cx b m) (hC : Cs m) (hn : 234 ≤ b.n) (hB : Bd [4, 8, 10, 12, 14] m) {Z : Nat}
    (hZ : Z + 2 = (2 ^ 58) ^ 9) :
    T b (.block (hyb (mulPrep (.diff 10 4) (.sc 1 12) (.sc 1 4) (.sc 1 12)) (mulRest 10 8)
      (scalO (.sc 1 14) (some (.sc 1 8)) 7))) m fun m' =>
      Res Z (9 * 10) (num (limF m.sl (.diff 10 4)) * num (limF m.sl (.sc 1 12))) m' ∧
        Res Z (9 * 8) (num (limF m.sl (.sc 1 4)) * num (limF m.sl (.sc 1 12))) m' ∧
        Res Z (9 * 7) (stN m.sl s4) m' ∧ Kv stepR loV W4 m m' := by
  have hS : SB / 8 = 216 := rfl
  unfold hyb
  refine T.weaveR indM4 ?_
  rw [show ∀ x y z w : List Instr, (x ++ y) ++ (z ++ w) = x ++ (y ++ z) ++ w by intros; simp only [List.append_assoc]]
  refine mulMid_ok c.x0 hC (by omega) rfl rfl rfl rfl (slotOk_of hB hn (by decide)) (slotOk_of hB hn (by decide))
    (slotOk_of hB hn (by decide)) (slotOk_of hB hn (by decide)) (by decide) (by decide) rfl rfl (by decide) (by omega)
    (by omega) hZ (fun j hj => by simp only [wrS, vadW] at hj; unfold SL; omega) (fun m1 g1 w1 => ?_) (by decide)
  have c1 : Cx b m1 := ⟨by rw [g1]; exact c.x0⟩
  have hB1 : Bd [4, 8, 10, 12, 14] m1 := Bd.of hB (by decide) w1
  refine T.mono (scalS_ok c1 (s := s4) rfl (by decide) (rdS_of hB1 (by decide)) hZ) fun m2 ⟨q, k⟩ => ⟨?_, k⟩
  rwa [stN_congr (l' := m.sl) fun n hn i hi => sl_of w1 (by simp [s4, rdS, rdF, rdA] at hn; omega) i hi] at q

/-- The words the fourth stage writes: the scalar product's and the kernel's. -/
abbrev W5 : Nat → Prop := fun j => wrS 4 j ∨ rsW 10 2 j

/-- `q = Y e` (slot 10, and slot 2) in AdvSIMD, and `X = r² - e - 2 w` (4). -/
theorem hyb5_ok {m : M} (c : Cx b m) (hC : Cs m) (hn : 234 ≤ b.n) (hB : Bd [5, 7, 8, 10] m) {Z : Nat}
    (hZ : Z + 2 = (2 ^ 58) ^ 9) :
    T b (.block (hyb (mulPrep (.sc 1 5) (.sc 1 10) (.sc 1 5) (.sc 1 10)) (mulRest 10 2)
      (scalO (.diff 7 5) none 4 (.two 1 10 2 8)))) m fun m' =>
      Res Z (9 * 10) (num (limF m.sl (.sc 1 5)) * num (limF m.sl (.sc 1 10))) m' ∧
        Res Z (9 * 4) (stN m.sl s5) m' ∧ Kv stepR loV W5 m m' := by
  have hS : SB / 8 = 216 := rfl
  unfold hyb
  refine T.weaveR indM5 ?_
  rw [show ∀ x y z w : List Instr, (x ++ y) ++ (z ++ w) = x ++ (y ++ z) ++ w by intros; simp only [List.append_assoc]]
  refine T.mono (mulMid_ok c.x0 hC (by omega) rfl rfl rfl rfl (slotOk_of hB hn (by decide)) (slotOk_of hB hn (by decide))
    (slotOk_of hB hn (by decide)) (slotOk_of hB hn (by decide)) (by decide) (by decide) rfl rfl (by decide) (by omega)
    (by omega) hZ (fun j hj => by simp only [wrS, vadW] at hj; unfold SL; omega) (fun m1 g1 w1 => ?_) (by decide))
    fun m' ⟨q1, _, q3, k⟩ => ⟨q1, q3, k⟩
  have c1 : Cx b m1 := ⟨by rw [g1]; exact c.x0⟩
  have hB1 : Bd [5, 7, 8, 10] m1 := Bd.of hB (by decide) w1
  refine T.mono (scalS_ok c1 (s := s5) rfl (by decide) (rdS_of hB1 (by decide)) hZ) fun m2 ⟨q, k⟩ => ⟨?_, k⟩
  rwa [stN_congr (l' := m.sl) fun n hn i hi => sl_of w1 (by simp [s5, rdS, rdF, rdA] at hn; omega) i hi] at q

/-! ## The block -/

/-- `maddNcode`'s products as steps, in an order where each reads its slots before another writes them. -/
def maddN9 : List Step := [⟨8, .sc 1 6, some (.sc 1 7), .no⟩, ⟨10, .sc 1 13, some (.sc 1 7), .no⟩,
  ⟨12, .diff 10 4, some (.diff 10 4), .no⟩, ⟨6, .sc 1 6, some (.diff 10 4), .no⟩, s4,
  ⟨8, .sc 1 4, some (.sc 1 12), .no⟩, ⟨10, .diff 10 4, some (.sc 1 12), .no⟩, s5, ⟨10, .sc 1 5, some (.sc 1 10), .no⟩]

section
open Spec.Weierstrass

variable {C : Curve}

theorem ev_step (H : Crv C) {m₀ m : M} {s : Step} (h : Res (2 * C.p) (9 * s.o) (stN m₀.sl s) m) (hs : okS s = true)
    (rd : ∀ n ∈ rdS s, okN n = true ∧ ∀ i < 9, m₀.sl n i < lm n) : ev C.p m s.o = Step.ev (ev C.p m₀) s :=
  (Res.el rfl h).trans (stN_el H.z rfl (V := rdS s) ⟨fun n hn => (rd n hn).1, fun n hn => (rd n hn).2, fun _ _ => rfl⟩ hs
    fun _ h => h)

theorem bdF {m : M} {V : List Nat} (hB : Bd V m) {f : Fo} (h : ∀ n ∈ rdF f, n ∈ V) : ∀ n ∈ rdF f, ∀ i < 9, m.sl n i < lm n :=
  fun n hn => hB n (h n hn)

/-- `mul2` with its core a function of its own (`mul2C`): its link waits in `x9`, and its call changes `x16` and `x17`. -/
theorem mul2C_res {m : M} (h0 : m.g .x0 = b.base) (hC : Cs m) (hn : SB / 8 + 2 ≤ b.n) {f₁ g₁ f₂ g₂ : Fo}
    (hf₁ : okU f₁ = true) (hf₂ : okU f₂ = true) (hg₁ : okU g₁ = true) (hg₂ : okU g₂ = true)
    (hs₁ : SlotOk b m f₁) (hs₂ : SlotOk b m f₂) (ht₁ : SlotOk b m g₁) (ht₂ : SlotOk b m g₂)
    (hl₁ : ∀ n ∈ rdF g₁, 9 * n + 9 ≤ SL / 8) (hl₂ : ∀ n ∈ rdF g₂, 9 * n + 9 ≤ SL / 8) {o₁ o₂ : Nat}
    (he₁ : o₁ % 2 = 0) (he₂ : o₂ % 2 = 0) (hne : o₁ ≠ o₂) (hn₁ : 9 * o₁ + 10 ≤ b.n) (hn₂ : 9 * o₂ + 10 ≤ b.n) {Z : Nat}
    (hZ : Z + 2 = (2 ^ 58) ^ 9) :
    T b (mul2C f₁ g₁ f₂ g₂ o₁ o₂) m fun m' =>
      Res Z (9 * o₁) (num (limF m.sl f₁) * num (limF m.sl g₁)) m' ∧
        Res Z (9 * o₂) (num (limF m.sl f₂) * num (limF m.sl g₂)) m' ∧
        Kv [.x9, .x16, .x17, .x30] loV (rsW o₁ o₂) m m' ∧ m'.g .x30 = m.g .x30 := by
  have hS : SB / 8 = 216 := rfl
  have hSC : SC / 8 = 198 := rfl
  unfold mul2C
  refine T.seq (T.app (T.mono (mulPrep_ok h0 hC hn hf₁ hf₂ hg₁ hg₂ hs₁ hs₂ ht₁ ht₂ hl₁ hl₂) fun m1 ⟨g1, h31, hB1, hA1, f1⟩ => ?_))
  refine T.cons (m' := m1.set .x9 (m1.g .x30 + BitVec.ofNat 64 0)) (by simp only [ex, show 0 < 4096 by decide, ite_true]) (T.nil ?_)
  have ka : Kv [.x9] [] nW m1 (m1.set .x9 (m1.g .x30 + BitVec.ofNat 64 0)) := (kp_set _ _ _).kv []
  have x9a : (m1.set .x9 (m1.g .x30 + BitVec.ofNat 64 0)).g .x9 = m1.g .x30 := by simp only [M.set, ite_true, BitVec.add_zero]
  generalize m1.set .x9 (m1.g .x30 + BitVec.ofNat 64 0) = m1' at ka x9a
  refine T.seq (T.call fun n gn vn wn => ?_)
  have kb : Kv [.x30, .x16, .x17] [] nW m1' n := ⟨fun r hr => gn r (fun e => hr (by rw [e]; decide))
    (fun e => hr (by rw [e]; decide)) fun e => hr (by rw [e]; decide), fun r _ => by rw [vn], fun i _ => by rw [wn]⟩
  have gn0 : n.g .x0 = b.base := (kb.g _ (by decide)).trans ((ka.g _ (by decide)).trans g1)
  refine T.mono (core_ok gn0 (fun e he => by rw [lv_eq ((kb.v _ (by simp)).trans (ka.v _ (by simp)))]; exact h31 e he) (by omega)
    (hB1.of fun r _ => (kb.v _ (by simp)).trans (ka.v _ (by simp))) (hA1.of fun w _ => (kb.w w id).trans (ka.w w id)))
    fun m2 ⟨l2, f2⟩ => ⟨by rw [f2.g], ?_⟩
  refine T.cons (m' := m2.set .x30 (m2.g .x9 + BitVec.ofNat 64 0)) (by simp only [ex, show 0 < 4096 by decide, ite_true]) ?_
  have kd : Kv [.x30] [] nW m2 (m2.set .x30 (m2.g .x9 + BitVec.ofNat 64 0)) := (kp_set _ _ _).kv []
  have x30d : (m2.set .x30 (m2.g .x9 + BitVec.ofNat 64 0)).g .x30 = m.g .x30 := by
    simp only [M.set, ite_true, BitVec.add_zero]
    rw [f2.g, kb.g _ (by decide), x9a, f1.g]
  generalize m2.set .x30 (m2.g .x9 + BitVec.ofNat 64 0) = m2' at kd x30d
  refine T.mono (store_ok ((kd.g _ (by decide)).trans (by rw [f2.g]; exact gn0)) he₁ he₂ hne hn₁ hn₂) fun m3 ⟨c3, f3⟩ => ?_
  have l : ∀ i < 9, (m3.w (9 * o₁ + i)).toNat = fin (fun k => csum (hv (pY m.sl f₁ f₂)) (hv (pY m.sl g₁ g₂)) 0 mulTerms k % 2 ^ 64) i ∧
      (m3.w (9 * o₂ + i)).toNat = fin (fun k => csum (hv (pY m.sl f₁ f₂)) (hv (pY m.sl g₁ g₂)) 1 mulTerms k % 2 ^ 64) i :=
    fun i hi => ⟨(c3 i hi).1.trans ((lv_eq (kd.v _ (by simp)) 0).trans (l2 i hi 0 (by decide))),
      (c3 i hi).2.trans ((lv_eq (kd.v _ (by simp)) 1).trans (l2 i hi 1 (by decide)))⟩
  obtain ⟨r1, r2⟩ := mul2_res_of hf₁ hf₂ hg₁ hg₂ hs₁ hs₂ ht₁ ht₂ hZ l
  refine ⟨r1, r2, ?_, by rw [f3.g]; exact x30d⟩
  have k1 : Kv [.x9, .x16, .x17, .x30] loV (rsW o₁ o₂) m m1 :=
    (f1.kvL (fun _ _ h => by omega) _).mono' (fun _ h => h) fun _ h => .inl h
  have k2 := (k1.trans ka (by decide) (by simp) fun _ h => h.elim).trans kb (by decide) (by simp) fun _ h => h.elim
  have k3 := k2.trans ((f2.kvL (fun _ _ h => by omega) [.x9, .x16, .x17, .x30]).mono' (W' := rsW o₁ o₂) (fun _ h => h) fun _ h => .inl h)
    (fun _ h => h) (fun _ h => h) fun _ h => h
  have k4 := k3.trans kd (by decide) (by simp) fun _ h => h.elim
  exact k4.trans ((f3.kvL (fun _ _ h => by omega) [.x9, .x16, .x17, .x30]).mono' (W' := rsW o₁ o₂) (fun _ h => h) fun _ h => .inr h)
    (fun _ h => h) (fun _ h => h) fun _ h => h

theorem maddCode_ok (H : Crv C) {m : M} (c : Cx b m) (hn : 234 ≤ b.n) (hB : Bd [4, 5, 6, 7, 13, 14] m) :
    T b maddNcode m fun m' => Cx b m' ∧ Bd [4, 5, 6, 7, 8, 10] m' ∧
      (∀ n ∈ [4, 5, 6, 7, 8, 10], ev C.p m' n = evs (ev C.p m) maddN9 n) ∧ Kv stepR dblV mdW m m' ∧ m'.g .x30 = m.g .x30 := by
  have hSV : SV / 8 = 218 := rfl
  have hSB : SB / 8 = 216 := rfl
  have hSL : SL / 8 = 144 := rfl
  have hSC : SC / 8 = 198 := rfl
  unfold maddNcode
  refine T.seq (T.app (T.mono (save_ok c.x0 hn) fun m1 ⟨s1, f1⟩ => ?_))
  have c1 : Cx b m1 := ⟨by rw [f1.g]; exact c.x0⟩
  refine T.mono (consts_ok c1.x0 hn) fun m2 ⟨cs2, k2⟩ => ?_
  have x2 : m2.g .x30 = m.g .x30 := (k2.g _ (by decide)).trans (by rw [f1.g])
  refine T.seq (T.seq ?_)
  have c2 : Cx b m2 := c1.kv k2 (by decide)
  have w2 : ∀ j, j < SL / 8 → m2.w j = m.w j := fun j hj => (k2.w j (by omega)).trans (f1.w j (by omega))
  have B2 : Bd [4, 5, 6, 7, 13, 14] m2 := Bd.of hB (by decide) w2
  have E2 (n : Nat) (hn : n < 16) : ev C.p m2 n = ev C.p m n :=
    congrArg (Fin.ofNat C.p) (num_congr fun i hi => sl_of w2 hn i hi)
  -- `b = Z a` (8) and `u = x a` (10)
  refine T.mono (mul2C_res (o₁ := 8) (o₂ := 10) c2.x0 cs2 (by omega) rfl rfl rfl rfl (slotOk_of B2 hn (by decide))
    (slotOk_of B2 hn (by decide)) (slotOk_of B2 hn (by decide)) (slotOk_of B2 hn (by decide)) (by decide) (by decide)
    rfl rfl (by decide) (by omega) (by omega) H.z) fun m3 ⟨r8, r10, f3, x3⟩ => ?_
  have k3 : Kv stepR loV (rsW 8 10) m2 m3 := f3.mono' (by decide) fun _ h => h
  have c3 : Cx b m3 := c2.kv k3 (by decide)
  have cs3 : Cs m3 := Cs.of cs2 (fun r hr h29 => k3.v _ (notLoV hr h29)) fun e he => k3.w _ (by simp only [rsW, stW]; omega)
  have e38 := ev_prod H r8 rfl rfl (bdF B2 (by decide)) (bdF B2 (by decide))
  have e310 := ev_prod H r10 rfl rfl (bdF B2 (by decide)) (bdF B2 (by decide))
  have sm3 (n : Nat) (h : n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 14) : Sm m3 n m2 n := k3.sm fun i hi => by simp only [rsW, stW]; omega
  have B3 : Bd [4, 6, 10] m3 := fun n hn => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl
    · exact (sm3 4 (by omega)).lt (B2 4 (by decide))
    · exact (sm3 6 (by omega)).lt (B2 6 (by decide))
    · exact bd_res r10 rfl
  -- `c = h²` (12) and `Z = Z h` (6)
  refine T.mono (mul2C_res (o₁ := 12) (o₂ := 6) c3.x0 cs3 (by omega) rfl rfl rfl rfl (slotOk_of B3 hn (by decide))
    (slotOk_of B3 hn (by decide)) (slotOk_of B3 hn (by decide)) (slotOk_of B3 hn (by decide)) (by decide) (by decide)
    rfl rfl (by decide) (by omega) (by omega) H.z) fun m4 ⟨r12, r6, f4, x4⟩ => ?_
  have k4 : Kv stepR loV (rsW 12 6) m3 m4 := f4.mono' (by decide) fun _ h => h
  have c4 : Cx b m4 := c3.kv k4 (by decide)
  have cs4 : Cs m4 := Cs.of cs3 (fun r hr h29 => k4.v _ (notLoV hr h29)) fun e he => k4.w _ (by simp only [rsW, stW]; omega)
  have e412 := ev_prod H r12 rfl rfl (bdF B3 (by decide)) (bdF B3 (by decide))
  have e46 := ev_prod H r6 rfl rfl (bdF B3 (by decide)) (bdF B3 (by decide))
  have sm4 (n : Nat) (h : n = 4 ∨ n = 5 ∨ n = 8 ∨ n = 10 ∨ n = 14) : Sm m4 n m3 n :=
    k4.sm fun i hi => by simp only [rsW, stW]; omega
  have B4 : Bd [4, 8, 10, 12, 14] m4 := fun n hn => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl
    · exact (sm4 4 (by omega)).lt ((sm3 4 (by omega)).lt (B2 4 (by decide)))
    · exact (sm4 8 (by omega)).lt (bd_res r8 rfl)
    · exact (sm4 10 (by omega)).lt (bd_res r10 rfl)
    · exact bd_res r12 rfl
    · exact (sm4 14 (by omega)).lt ((sm3 14 (by omega)).lt (B2 14 (by decide)))
  refine T.mono (T.keepG (r := .x30) (by lit_decide) (Q := fun m' => Cx b m' ∧ Bd [4, 5, 6, 7, 8, 10] m' ∧
      (∀ n ∈ [4, 5, 6, 7, 8, 10], ev C.p m' n = evs (ev C.p m) maddN9 n) ∧ Kv stepR dblV mdW m m') ?_)
    fun m' ⟨⟨q1, q2, q3, q4⟩, x⟩ => ⟨q1, q2, q3, q4, x.trans (x4.trans (x3.trans x2))⟩
  unfold maddNlast
  simp only [List.append_assoc]
  -- `e = h c` (10) and `w = X c` (8), with `v = y b` (7)
  refine T.app (T.mono (hyb4_ok c4 cs4 hn B4 H.z) fun m5 ⟨q10, q8, q7, k5⟩ => ?_)
  have c5 : Cx b m5 := c4.kv k5 (by decide)
  have cs5 : Cs m5 := Cs.of cs4 (fun r hr h29 => k5.v _ (notLoV hr h29)) fun e he => k5.w _ (by simp only [W4, wrS, vadW, rsW, stW]; omega)
  have e510 := ev_prod H q10 rfl rfl (bdF B4 (by decide)) (bdF B4 (by decide))
  have e58 := ev_prod H q8 rfl rfl (bdF B4 (by decide)) (bdF B4 (by decide))
  have e57 : ev C.p m5 7 = Step.ev (ev C.p m4) s4 := ev_step H (s := s4) q7 rfl (rdS_of B4 (by decide))
  have sm5 (n : Nat) (h : n = 4 ∨ n = 5 ∨ n = 6) : Sm m5 n m4 n :=
    k5.sm fun i hi => by simp only [W4, wrS, vadW, rsW, stW]; omega
  have B5 : Bd [5, 7, 8, 10] m5 := fun n hn => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl
    · exact (sm5 5 (by omega)).lt ((sm4 5 (by omega)).lt ((sm3 5 (by omega)).lt (B2 5 (by decide))))
    · exact bd_res q7 rfl
    · exact bd_res q8 rfl
    · exact bd_res q10 rfl
  -- `q = Y e` (10), with `X = r² - e - 2 w` (4)
  refine T.app (T.mono (hyb5_ok c5 cs5 hn B5 H.z) fun m6 ⟨t10, t4, k6⟩ => ?_)
  have c6 : Cx b m6 := c5.kv k6 (by decide)
  have e610 := ev_prod H t10 rfl rfl (bdF B5 (by decide)) (bdF B5 (by decide))
  have e64 : ev C.p m6 4 = Step.ev (ev C.p m5) s5 := ev_step H (s := s5) t4 rfl (rdS_of B5 (by decide))
  have sm6 (n : Nat) (h : n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8) : Sm m6 n m5 n :=
    k6.sm fun i hi => by simp only [W5, wrS, vadW, rsW, stW]; omega
  refine T.mono (restore_ok c6.x0 hn) fun m7 ⟨v7, g7, w7, u7⟩ => ?_
  have hsv (i : Nat) (hi : i < 8) : m7.v (V (svr i)) = m.v (V (svr i)) := by
    rw [v7 i hi, ← s1 i hi]
    have hw (j : Nat) (h1 : SV / 8 ≤ j) (h2 : j < SV / 8 + 16) : m6.w j = m1.w j := by
      rw [k6.w j (by simp only [W5, wrS, vadW, rsW, stW]; omega), k5.w j (by simp only [W4, wrS, vadW, rsW, stW]; omega),
        k4.w j (by simp only [rsW, stW]; omega), k3.w j (by simp only [rsW, stW]; omega), k2.w j (by omega)]
    exact vat_eq (hw _ (by omega) (by omega)) (hw _ (by omega) (by omega))
  have s7 (n : Nat) : Sm m7 n m6 n := fun i _ => by rw [w7]
  refine ⟨⟨by rw [g7]; exact c6.x0⟩, ?_, ?_, ?_⟩
  · intro n hn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (s7 4).lt (bd_res t4 rfl)
    · exact (s7 5).lt ((sm6 5 (by omega)).lt (B5 5 (by decide)))
    · exact (s7 6).lt ((sm6 6 (by omega)).lt ((sm5 6 (by omega)).lt (bd_res r6 rfl)))
    · exact (s7 7).lt ((sm6 7 (by omega)).lt (bd_res q7 rfl))
    · exact (s7 8).lt ((sm6 8 (by omega)).lt (bd_res q8 rfl))
    · exact (s7 10).lt (bd_res t10 rfl)
  · have a65 := (sm6 5 (by omega)).ev (C := C)
    have a66 := (sm6 6 (by omega)).ev (C := C)
    have a67 := (sm6 7 (by omega)).ev (C := C)
    have a68 := (sm6 8 (by omega)).ev (C := C)
    have a55 := (sm5 5 (by omega)).ev (C := C)
    have a56 := (sm5 6 (by omega)).ev (C := C)
    have a44 := (sm4 4 (by omega)).ev (C := C)
    have a45 := (sm4 5 (by omega)).ev (C := C)
    have a48 := (sm4 8 (by omega)).ev (C := C)
    have a410 := (sm4 10 (by omega)).ev (C := C)
    have a414 := (sm4 14 (by omega)).ev (C := C)
    have a34 := (sm3 4 (by omega)).ev (C := C)
    have a35 := (sm3 5 (by omega)).ev (C := C)
    have a36 := (sm3 6 (by omega)).ev (C := C)
    have a314 := (sm3 14 (by omega)).ev (C := C)
    intro n hn
    rw [(s7 n).ev]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [evs, maddN9, s4, s5, upd, Step.ev, VG.Proof.Fe58.AArch64.Fo.ev, Ad.ev, Nat.reduceEqDiff, ite_true,
        ite_false, Fin.add_zero, e64, e610, e57, e58, e510, e412, e46, e38, e310, a65, a66, a67, a68, a55, a56, a44, a45,
        a48, a410, a414, a34, a35, a36, a314, E2 4 (by decide), E2 5 (by decide), E2 6 (by decide), E2 7 (by decide),
        E2 13 (by decide), E2 14 (by decide)]
  · refine ⟨fun r hr => ?_, fun r hr => ?_, fun j hj => ?_⟩
    · rw [g7, k6.g r hr, k5.g r hr, k4.g r hr, k3.g r hr, k2.g r fun h' => hr (by rw [List.mem_singleton.mp h']; decide), f1.g]
    · obtain ⟨a, ha, rfl⟩ := V_all r
      rcases dblV_svr a ha hr with rfl | ⟨i, hi, rfl⟩
      · rw [u7, k6.v _ (notLoV (by decide) (by decide)), k5.v _ (notLoV (by decide) (by decide)),
          k4.v _ (notLoV (by decide) (by decide)), k3.v _ (notLoV (by decide) (by decide)), k2.v _ (by decide),
          f1.v 30 (by decide) id]
      · exact hsv i hi
    · simp only [mdW] at hj
      rw [w7, k6.w j (by simp only [W5, wrS, vadW, rsW, stW]; omega), k5.w j (by simp only [W4, wrS, vadW, rsW, stW]; omega),
        k4.w j (by simp only [rsW, stW]; omega), k3.w j (by simp only [rsW, stW]; omega), k2.w j (by omega), f1.w j (by omega)]

theorem maddN_ev {p : Nat} [NeZero p] (E F G : Nat → Fin p) (hF : ∀ n ∈ [4, 5, 6, 7, 13, 14], F n = evs E maddNH n)
    (hG : ∀ n ∈ [4, 5, 6, 7, 8, 10], G n = evs F maddN9 n) :
    (evs G maddNT 4, evs G maddNT 5, evs G maddNT 6) = VG.Proof.Weierstrass.maddJF (E 4) (E 5) (E 6) (E 13) (E 14) := by
  have o1 : Fin.ofNat p 1 = 1 := rfl
  have o2 : Fin.ofNat p 2 = 2 := rfl
  have h4 := hG 4 (by decide)
  have h5 := hG 5 (by decide)
  have h6 := hG 6 (by decide)
  have h7 := hG 7 (by decide)
  have h8 := hG 8 (by decide)
  have h10 := hG 10 (by decide)
  have f4 := hF 4 (by decide)
  have f5 := hF 5 (by decide)
  have f6 := hF 6 (by decide)
  have f7 := hF 7 (by decide)
  have f13 := hF 13 (by decide)
  have f14 := hF 14 (by decide)
  simp only [evs, maddN9, maddNH, s4, s5, upd, Step.ev, VG.Proof.Fe58.AArch64.Fo.ev, Ad.ev, Nat.reduceEqDiff, ite_true,
    ite_false, o1, o2] at h4 h5 h6 h7 h8 h10 f4 f5 f6 f7 f13 f14
  simp only [evs, maddNT, upd, Step.ev, VG.Proof.Fe58.AArch64.Fo.ev, Ad.ev, VG.Proof.Weierstrass.maddJF, Nat.reduceEqDiff, ite_true, ite_false,
    o1, Prod.mk.injEq, h4, h5, h6, h7, h8, h10, f4, f5, f6, f7, f13, f14]
  refine ⟨?_, ?_, ?_⟩ <;> grind

/-- The mixed addition, its products two at a time in AdvSIMD where they do not wait on each other. -/
theorem maddN_mok (H : Crv C) : MaddOk C b maddN := fun m c hB => by
  have hn : 234 ≤ b.n := Nat.le_trans (by decide) b.le
  refine T.seq (T.mono (stepsFn_ok H maddNH c hB (by decide)) fun m1 ⟨b1, e1, k1⟩ => ?_)
  have c1 : Cx b m1 := c.kv k1 (by decide)
  refine T.seq (T.call fun n gn vn wn => ?_)
  have cn : Cx b n := ⟨(gn _ (by decide) (by decide) (by decide)).trans c1.x0⟩
  have en (i : Nat) : Sm n i m1 i := fun j _ => by rw [wn]
  refine T.mono (maddCode_ok H cn hn fun i hi =>
      (en i).lt (b1 i ((by decide : ∀ i ∈ [4, 5, 6, 7, 13, 14], i ∈ outV [4, 5, 6, 13, 14] maddNH) i hi)))
    fun m2 ⟨c2, b2, e2, k2, x2⟩ => ⟨x2, ?_⟩
  refine T.mono (stepsFn_ok H maddNT c2 b2 (by decide)) fun m3 ⟨b3, e3, k3⟩ =>
    ⟨c2.kv k3 (by decide), fun i hi => b3 i ?_, ?_, ?_⟩
  · simp only [outV, maddNT, List.mem_cons, List.not_mem_nil, or_false] at hi ⊢; omega
  · rw [e3 4 (by decide), e3 5 (by decide), e3 6 (by decide)]
    exact maddN_ev (ev C.p m) (ev C.p n) (ev C.p m2) (fun i hi => (en i).ev.trans
      (e1 i ((by decide : ∀ i ∈ [4, 5, 6, 7, 13, 14], i ∈ outV [4, 5, 6, 13, 14] maddNH) i hi))) e2
  · have k0 : Kv stepR dblV mdW m1 n := ⟨fun r hr => gn r (fun e => hr (by rw [e]; decide))
      (fun e => hr (by rw [e]; decide)) fun e => hr (by rw [e]; decide), fun r _ => by rw [vn], fun i _ => by rw [wn]⟩
    exact ((((Kv.refl stepR dblV mdW m).trans k1 (fun _ h => h) (by decide) fun _ hj => .inl (Nat.lt_trans hj (by decide))).trans
      k0 (fun _ h => h) (fun _ h => h) fun _ h => h).trans k2 (fun _ h => h) (fun _ h => h) fun _ h => h).trans k3
      (fun _ h => h) (by decide) fun _ hj => .inl (Nat.lt_trans hj (by decide))

end

end VG.Proof.Fe58.AArch64.Neon
