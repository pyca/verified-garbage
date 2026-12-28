module

public import VerifiedGarbage.Proof.Fe58.AArch64.Neon.Rest
public import VerifiedGarbage.Proof.Fe58.AArch64.P521
public import VerifiedGarbage.Proof.Framework.AArch64.Interleave
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Fe58.AArch64.Neon.Lit
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.AArch64.VecSave

-- separate module: built in parallel with ECDH's scalar proofs (`Ecdh.AArch64.P521.Verified`), which `VerifiedNeon` also imports

/-!
# A P-521 doubling, two of its products at a time in AdvSIMD

Untrusted: everything here is checked by Lean. `dblN` doubles the accumulator as `dbl1` does, its six products in
two stages (`hyb`, `hybC`), each two NEON products woven with a scalar one, and its last two steps in scalar code
(`dblN_dok`).
-/

@[expose] public section

namespace VG.Proof.Fe58.AArch64.Neon

open VG VG.AArch64 VG.Impl.Fe58.AArch64 VG.Impl.Fe58.AArch64.Neon VG.Proof.Fe58.AArch64

variable {b : Wide}

/-- Independent blocks, interleaved, as the first and then the second. -/
theorem T.weave {a c : List Instr} (hind : Interleave.Indeps .x0 a c) {m : M} {Q : M → Prop}
    (h : T b (.block (a ++ c)) m Q) : T b (.block (Impl.AArch64Weave.weave a c)) m Q :=
  fun s hs hm => Interleave.WP.merge (Interleave.weave_merge a c) hind (h s hs hm)

theorem num_zero : num (fun _ => 0) = 0 := by simp only [num, Nat.zero_mul, sumN_zero]

/-- The operands of a stage's scalar product `e f`, in `A` and `B`. -/
theorem scalPre_ok {m : M} (c : Cx b m) {e f : Fo} {o : Nat} (he : okF e = true) (hf : okF f = true)
    (hre : ∀ n ∈ rdF e, okN n = true ∧ ∀ i < 9, m.sl n i < lm n) (hrf : ∀ n ∈ rdF f, okN n = true ∧ ∀ i < 9, m.sl n i < lm n) :
    T b (.block (scal e (some f) o).1) m fun m' => (∀ i < 9, (m'.g (A i)).toNat = limF m.sl e i) ∧
      (∀ i < 9, (m'.g (B i)).toNat = limF m.sl f i) ∧ m'.g .x0 = b.base ∧ Kp preR nW m m' := by
  show T b (.block (form B f ++ form A e)) m _
  refine T.app (T.mono (form_ok xB c.x0 hf hrf) fun m1 ⟨r1, k1⟩ => ?_)
  have sl1 : ∀ n i, m1.sl n i = m.sl n i := fun n i => congrArg BitVec.toNat (k1.w _ id)
  refine T.mono (form_ok xA ((k1.g _ (by decide)).trans c.x0) he fun n hn => ⟨(hre n hn).1, fun i hi => by
    rw [sl1]; exact (hre n hn).2 i hi⟩) fun m2 ⟨r2, k2⟩ => ⟨fun i hi => ?_, fun i hi => ?_, ?_, ?_⟩
  · rw [r2 i hi]; exact limF_congr (fun n _ i _ => sl1 n i) i hi
  · rw [k2.g _ ((by decide : ∀ i < 9, B i ∉ frmR A) i hi)]; exact r1 i hi
  · exact ((k2.g _ (by decide)).trans (k1.g _ (by decide))).trans c.x0
  · exact (k1.mono (rs' := preR) (by decide) fun _ h => h).trans k2 (by decide) fun _ h => absurd h id

/-- The scalar product of a stage: `e f` into slot `o`. -/
theorem scal_ok {m : M} (c : Cx b m) {e f : Fo} {o : Nat} (he : okF e = true) (hf : okF f = true)
    (hre : ∀ n ∈ rdF e, okN n = true ∧ ∀ i < 9, m.sl n i < lm n) (hrf : ∀ n ∈ rdF f, okN n = true ∧ ∀ i < 9, m.sl n i < lm n)
    (ho : okN o = true) (ho7 : o ≤ 7) {Z : Nat} (hZ : Z + 2 = (2 ^ 58) ^ 9) :
    T b (.block ((scal e (some f) o).1 ++ (scal e (some f) o).2)) m fun m' =>
      Res Z (9 * o) (num (limF m.sl e) * num (limF m.sl f)) m' ∧
        Kp stepR (fun j => j < 36 ∨ 9 * o ≤ j ∧ j < 9 * o + 9) m m' := by
  refine T.app (T.mono (scalPre_ok c he hf hre hrf) fun m2 ⟨hA, hB, g0, k12⟩ => ?_)
  have hr := okN_rng ho
  refine T.mono (mulC_ok (u := 9 * o) (pv := 0) (o := 72 * o) hr (VG.Proof.Fe58.AArch64.limF_lt he fun n hn => (hre n hn).2)
    (VG.Proof.Fe58.AArch64.limF_lt hf fun n hn => (hrf n hn).2) hZ false (e := fun _ => 0) ⟨hA, hB, g0, x0_atA g0, .inr rfl⟩
    (fun _ _ => rfl)) fun m3 ⟨q, k3⟩ => ⟨?_, ?_⟩
  · rw [num_zero, Nat.add_zero] at q; exact q
  · exact (k12.mono (rs' := stepR) (W' := fun j => j < 36 ∨ 9 * o ≤ j ∧ j < 9 * o + 9) (by decide)
      fun _ h => absurd h id).trans k3 (by decide) fun _ h => h

/-- Independent blocks after a prefix, interleaved, as the first and then the second. -/
theorem T.weaveR {p a c : List Instr} (hind : Interleave.Indeps .x0 a c) {m : M} {Q : M → Prop}
    (h : T b (.block (p ++ (a ++ c))) m Q) : T b (.block (p ++ Impl.AArch64Weave.weave a c)) m Q :=
  fun s hs hm => WP.block_append_iff.mpr (WP.mono (WP.block_append_iff.mp (h s hs hm)) fun _ ht =>
    Interleave.WP.merge (Interleave.weave_merge a c) hind ht)

/-! ## Frames -/

/-- The vector registers the kernel writes, `v0`–`v28`. -/
abbrev loV : List VReg := (List.range 29).map V

theorem Fv.kvL {P W : Nat → Prop} {m m' : M} (h : Fv P W m m') (hP : ∀ r < 32, P r → r < 29) (rs : List Reg) :
    Kv rs loV W m m' :=
  ⟨fun r _ => by rw [h.g], fun r hr => by
    obtain ⟨a, ha, rfl⟩ := V_all r
    exact h.v a ha fun p => hr (List.mem_map_of_mem (List.mem_range.mpr (hP a ha p))), h.w⟩

theorem _root_.VG.Proof.Fe58.AArch64.Res.of {Z u N : Nat} {m m' : M} (h : Res Z u N m) (hw : ∀ i < 9, m'.w (u + i) = m.w (u + i)) : Res Z u N m' :=
  ⟨fun i hi => by show (m'.w (u + i)).toNat < _; rw [hw i hi]; exact h.lt i hi,
    by rw [num_congr fun i hi => congrArg BitVec.toNat (hw i hi)]; exact h.eq⟩

/-! ## The NEON results as `Res` -/

theorem limF_fe {l : Nat → Nat → Nat} {f₁ f₂ : Fo} (hf₁ : okU f₁ = true) (hf₂ : okU f₂ = true)
    (h₁ : ∀ n ∈ rdF f₁, ∀ i < 9, l n i < 2 ^ 59) (h₂ : ∀ n ∈ rdF f₂, ∀ i < 9, l n i < 2 ^ 59) {e : Nat} (he : e < 2) :
    ∀ k < 9, limF l (fe f₁ f₂ e) k < 2 ^ 61 := fun k hk => by
  rcases (show e = 0 ∨ e = 1 by omega) with rfl | rfl
  · exact limF_lt hf₁ h₁ hk
  · exact limF_lt hf₂ h₂ hk

theorem res_sq {l : Nat → Nat → Nat} {f₁ f₂ : Fo} (hf₁ : okU f₁ = true) (hf₂ : okU f₂ = true)
    (h₁ : ∀ n ∈ rdF f₁, ∀ i < 9, l n i < 2 ^ 59) (h₂ : ∀ n ∈ rdF f₂, ∀ i < 9, l n i < 2 ^ 59) {e : Nat} (he : e < 2)
    {Z : Nat} (hZ : Z + 2 = (2 ^ 58) ^ 9) {u : Nat} {m' : M}
    (h : ∀ i < 9, (m'.w (u + i)).toNat = fin (fun k => csum (hv (pY l f₁ f₂)) (hv (pY l f₁ f₂)) e sqTerms k % 2 ^ 64) i) :
    Res Z u (num (limF l (fe f₁ f₂ e)) * num (limF l (fe f₁ f₂ e))) m' := by
  obtain ⟨lt, K, K', hh⟩ := sq_res (y := pY l f₁ f₂) (e := e) (limF_fe hf₁ hf₂ h₁ h₂ he) (fun t _ => rfl) hZ
  exact ⟨fun i hi => by show (m'.w (u + i)).toNat < _; rw [h i hi]; exact lt i hi, K, K', by
    rw [num_congr fun i hi => h i hi]; exact hh⟩

theorem res_mul {l : Nat → Nat → Nat} {f₁ f₂ g₁ g₂ : Fo} (hf₁ : okU f₁ = true) (hf₂ : okU f₂ = true)
    (hg₁ : okU g₁ = true) (hg₂ : okU g₂ = true)
    (h₁ : ∀ n ∈ rdF f₁, ∀ i < 9, l n i < 2 ^ 59) (h₂ : ∀ n ∈ rdF f₂, ∀ i < 9, l n i < 2 ^ 59)
    (k₁ : ∀ n ∈ rdF g₁, ∀ i < 9, l n i < 2 ^ 59) (k₂ : ∀ n ∈ rdF g₂, ∀ i < 9, l n i < 2 ^ 59) {e : Nat} (he : e < 2)
    {Z : Nat} (hZ : Z + 2 = (2 ^ 58) ^ 9) {u : Nat} {m' : M}
    (h : ∀ i < 9, (m'.w (u + i)).toNat = fin (fun k => csum (hv (pY l f₁ f₂)) (hv (pY l g₁ g₂)) e mulTerms k % 2 ^ 64) i) :
    Res Z u (num (limF l (fe f₁ f₂ e)) * num (limF l (fe g₁ g₂ e))) m' := by
  obtain ⟨lt, K, K', hh⟩ := mul_res (y := pY l f₁ f₂) (y' := pY l g₁ g₂) (e := e) (limF_fe hf₁ hf₂ h₁ h₂ he)
    (limF_fe hg₁ hg₂ k₁ k₂ he) (fun t _ => rfl) (fun t _ => rfl) hZ
  exact ⟨fun i hi => by show (m'.w (u + i)).toNat < _; rw [h i hi]; exact lt i hi, K, K', by
    rw [num_congr fun i hi => h i hi]; exact hh⟩

/-! ## Code between a kernel's operands and the rest -/

/-- Two squares, with code between their operands and the rest that leaves the vector registers and gives `Res`. -/
theorem sqrMid_ok {m : M} (h0 : m.g .x0 = b.base) (hC : Cs m) (hn : SB / 8 + 2 ≤ b.n) {f₁ f₂ : Fo}
    (hf₁ : okU f₁ = true) (hf₂ : okU f₂ = true) (hs₁ : SlotOk b m f₁) (hs₂ : SlotOk b m f₂) {o₁ o₂ : Nat}
    (he₁ : o₁ % 2 = 0) (he₂ : o₂ % 2 = 0) (hne : o₁ ≠ o₂) (hn₁ : 9 * o₁ + 10 ≤ b.n) (hn₂ : 9 * o₂ + 10 ≤ b.n) {Z : Nat}
    (hZ : Z + 2 = (2 ^ 58) ^ 9) {mid : List Instr} {u N : Nat} {MW : Nat → Prop}
    (hmid : ∀ m1 : M, m1.g = m.g → m1.w = m.w → T b (.block mid) m1 fun m2 => Res Z u N m2 ∧ Kp stepR MW m1 m2)
    (hu : ∀ i < 9, ¬ rsW o₁ o₂ (u + i)) :
    T b (.block (prep f₁ f₂ ++ mid ++ sqrRest o₁ o₂)) m fun m' =>
      Res Z (9 * o₁) (num (limF m.sl f₁) * num (limF m.sl f₁)) m' ∧
        Res Z (9 * o₂) (num (limF m.sl f₂) * num (limF m.sl f₂)) m' ∧ Res Z u N m' ∧
        Kv stepR loV (fun j => MW j ∨ rsW o₁ o₂ j) m m' := by
  have hS : SB / 8 = 216 := rfl
  have hSC : SC / 8 = 198 := rfl
  rw [List.append_assoc]
  refine T.app (T.mono (prep_ok h0 hC (by omega) hf₁ hf₂ hs₁ hs₂) fun m1 ⟨l1, f1⟩ => ?_)
  refine T.app (T.mono (hmid m1 f1.g (funext fun j => f1.w j id)) fun m2 ⟨q2, k2⟩ => ?_)
  have g2 : m2.g .x0 = b.base := (k2.g _ (by decide)).trans (by rw [f1.g]; exact h0)
  have h31 : ∀ e < 2, lv m2 31 e = 2 ^ 29 - 1 := fun e he => by
    rw [lv_eq (congrFun k2.v (V 31)), lv_eq (f1.v 31 (by decide) (by omega))]; exact hC.m31 e he
  refine T.mono (sqrRest_ok g2 h31 (by omega) ((Ops.ofPrep l1).of fun r _ => congrFun k2.v _)
    (hv_le (pY_lt hf₁ hf₂ hs₁.lt hs₂.lt)) he₁ he₂ hne hn₁ hn₂) fun m3 ⟨l3, f3⟩ => ⟨?_, ?_, ?_, ?_⟩
  · exact res_sq (e := 0) hf₁ hf₂ hs₁.lt hs₂.lt (by decide) hZ fun i hi => (l3 i hi).1
  · exact res_sq (e := 1) hf₁ hf₂ hs₁.lt hs₂.lt (by decide) hZ fun i hi => (l3 i hi).2
  · exact q2.of fun i hi => f3.w _ (hu i hi)
  · exact (((Kv.refl stepR loV _ m).trans (f1.kvL (fun _ _ h => by omega) stepR) (fun _ h => h) (fun _ h => h)
      fun _ h => absurd h id).trans (k2.kv loV) (fun _ h => h) (fun _ h => h) fun _ h => .inl h).trans
      (f3.kvL (fun _ _ h => by omega) stepR) (fun _ h => h) (fun _ h => h) fun _ h => .inr h

/-- Two products, with code between their operands and the rest that leaves the vector registers and the left
operands' copies and gives `Res`. -/
theorem mulMid_ok {m : M} (h0 : m.g .x0 = b.base) (hC : Cs m) (hn : SB / 8 + 2 ≤ b.n) {f₁ g₁ f₂ g₂ : Fo}
    (hf₁ : okU f₁ = true) (hf₂ : okU f₂ = true) (hg₁ : okU g₁ = true) (hg₂ : okU g₂ = true)
    (hs₁ : SlotOk b m f₁) (hs₂ : SlotOk b m f₂) (ht₁ : SlotOk b m g₁) (ht₂ : SlotOk b m g₂)
    (hl₁ : ∀ n ∈ rdF g₁, 9 * n + 9 ≤ SL / 8) (hl₂ : ∀ n ∈ rdF g₂, 9 * n + 9 ≤ SL / 8) {o₁ o₂ : Nat}
    (he₁ : o₁ % 2 = 0) (he₂ : o₂ % 2 = 0) (hne : o₁ ≠ o₂) (hn₁ : 9 * o₁ + 10 ≤ b.n) (hn₂ : 9 * o₂ + 10 ≤ b.n) {Z : Nat}
    (hZ : Z + 2 = (2 ^ 58) ^ 9) {mid : List Instr} {u N : Nat} {MW : Nat → Prop} (hMW : ∀ j, MW j → j < SL / 8)
    (hmid : ∀ m1 : M, m1.g = m.g → (∀ j, j < SL / 8 → m1.w j = m.w j) →
      T b (.block mid) m1 fun m2 => Res Z u N m2 ∧ Kp stepR MW m1 m2)
    (hu : ∀ i < 9, ¬ rsW o₁ o₂ (u + i)) :
    T b (.block (mulPrep f₁ g₁ f₂ g₂ ++ mid ++ mulRest o₁ o₂)) m fun m' =>
      Res Z (9 * o₁) (num (limF m.sl f₁) * num (limF m.sl g₁)) m' ∧
        Res Z (9 * o₂) (num (limF m.sl f₂) * num (limF m.sl g₂)) m' ∧ Res Z u N m' ∧
        Kv stepR loV (fun j => MW j ∨ rsW o₁ o₂ j) m m' := by
  have hS : SB / 8 = 216 := rfl
  have hSL : SL / 8 = 144 := rfl
  have hSC : SC / 8 = 198 := rfl
  rw [mulPrep, List.append_assoc, List.append_assoc, List.append_assoc]
  refine T.app (T.mono (prep_ok h0 hC (by omega) hf₁ hf₂ hs₁ hs₂) fun m1 ⟨l1, f1⟩ => ?_)
  have g1 : m1.g .x0 = b.base := by rw [f1.g]; exact h0
  refine T.app (T.mono (mulcopy_ok g1 (by omega) (Ops.ofPrep l1) (hv_le (pY_lt hf₁ hf₂ hs₁.lt hs₂.lt))) fun m2 ⟨c2, f2⟩ => ?_)
  have g2 : m2.g .x0 = b.base := by rw [f2.g]; exact g1
  have hC2 : Cs m2 := hC.of (fun r hr h => by rw [f2.v r hr (by omega), f1.v r hr (by omega)])
    fun e he => by rw [f2.w _ (fun h => by obtain ⟨_, _⟩ := h; omega), f1.w _ id]
  have hsl : ∀ n ∈ rdF g₁ ++ rdF g₂, ∀ i < 9, m2.w (9 * n + i) = m.w (9 * n + i) := fun n hn i hi => by
    have := List.mem_append.mp hn
    rw [f2.w _ (by rcases this with h | h <;> [have := hl₁ n h; have := hl₂ n h] <;> omega), f1.w _ id]
  refine T.app (T.mono (prep_ok g2 hC2 (by omega) hg₁ hg₂ (ht₁.of fun n h => hsl n (List.mem_append_left _ h))
    (ht₂.of fun n h => hsl n (List.mem_append_right _ h))) fun m3 ⟨l3, f3⟩ => ?_)
  have g3 : m3.g = m.g := by rw [f3.g, f2.g, f1.g]
  refine T.app (T.mono (hmid m3 g3 fun j hj => by rw [f3.w j id, f2.w j fun h => by omega, f1.w j id]) fun m4 ⟨q4, k4⟩ => ?_)
  have g4 : m4.g .x0 = b.base := (k4.g _ (by decide)).trans (by rw [g3]; exact h0)
  have h31 : ∀ e < 2, lv m4 31 e = 2 ^ 29 - 1 := fun e he => by
    rw [lv_eq (congrFun k4.v (V 31)), lv_eq (f3.v 31 (by decide) (by omega)), lv_eq (f2.v 31 (by decide) (by omega)),
      lv_eq (f1.v 31 (by decide) (by omega))]
    exact hC.m31 e he
  have eg : ∀ e < 2, ∀ t < 9, pY m2.sl g₁ g₂ e t = pY m.sl g₁ g₂ e t := fun e he t ht => by
    refine cz_congr (fun i hi => limF_congr (fun n hn i hi => ?_) i hi) ht
    have hn' : n ∈ rdF g₁ ++ rdF g₂ := by
      rcases (show e = 0 ∨ e = 1 by omega) with rfl | rfl
      · exact List.mem_append_left _ hn
      · exact List.mem_append_right _ hn
    simp only [M.sl, M.l, hsl n hn' i hi]
  refine T.mono (mulRest_ok g4 h31 (by omega) ((Ops.ofPrep (y := pY m.sl g₁ g₂) fun t ht e he => by
      rw [← eg e he t ht]; exact l3 t ht e he).of fun r _ => congrFun k4.v _)
    (c2.of fun w hw => by rw [k4.w w fun h => by have := hMW w h; omega, f3.w w id]) he₁ he₂ hne hn₁ hn₂)
    fun m5 ⟨l5, f5⟩ => ⟨?_, ?_, ?_, ?_⟩
  · exact res_mul (e := 0) hf₁ hf₂ hg₁ hg₂ hs₁.lt hs₂.lt ht₁.lt ht₂.lt (by decide) hZ fun i hi => (l5 i hi).1
  · exact res_mul (e := 1) hf₁ hf₂ hg₁ hg₂ hs₁.lt hs₂.lt ht₁.lt ht₂.lt (by decide) hZ fun i hi => (l5 i hi).2
  · exact q4.of fun i hi => f5.w _ (hu i hi)
  · exact (((((Kv.refl stepR loV _ m).trans (f1.kvL (fun _ _ h => by omega) stepR) (fun _ h => h) (fun _ h => h)
      fun _ h => absurd h id).trans (f2.kvL (fun _ _ h => by omega) stepR) (fun _ h => h) (fun _ h => h)
      fun _ h => .inr (.inl (by unfold SL SC at *; omega))).trans (f3.kvL (fun _ _ h => by omega) stepR)
      (fun _ h => h) (fun _ h => h) fun _ h => absurd h id).trans (k4.kv loV) (fun _ h => h) (fun _ h => h)
      fun _ h => .inl h).trans (f5.kvL (fun _ _ h => by omega) stepR) (fun _ h => h) (fun _ h => h) fun _ h => .inr h

/-- A block's footprint. -/
def cfp (xb : Reg) : Prog isa → Option Interleave.Fp
  | .block is => Interleave.blockFp xb is
  | _ => none

/-- Independence by evaluating both blocks' footprints, as code (whose literals the check reads). -/
theorem indeps_of_code {a c : List Instr}
    (h : ((cfp .x0 (.block a)).bind fun A => (cfp .x0 (.block c)).map fun B => A.indep .x0 B) = some true) :
    Interleave.Indeps .x0 a c :=
  Interleave.indeps_of_check h

theorem ind1 : Interleave.Indeps .x0 (mulC false .x0 (72 * 6)) (sqrRest 8 10) := indeps_of_code (by lit_decide)
theorem indS : Interleave.Indeps .x0 (mulC false .x0 (72 * 7)) (mulRest 10 8) := indeps_of_code (by lit_decide)

/-! ## The stages -/

/-- A form's slots are of `V`, which are in bounds. -/
theorem rd_of {m : M} {V : List Nat} (hB : Bd V m) {f : Fo} (hf : ∀ n ∈ rdF f, n ∈ V ∧ okN n = true) :
    ∀ n ∈ rdF f, okN n = true ∧ ∀ i < 9, m.sl n i < lm n :=
  fun n hn => ⟨(hf n hn).2, hB n (hf n hn).1⟩

theorem slotOk_of {m : M} {V : List Nat} (hB : Bd V m) (hn : 234 ≤ b.n) {f : Fo}
    (hf : ∀ n ∈ rdF f, n ∈ V ∧ (n != 14) = true ∧ n < 16) : SlotOk b m f :=
  ⟨fun n h i hi => by have := hB n (hf n h).1 i hi; rwa [lm_ne (hf n h).2.1] at this,
    fun n h => by have := (hf n h).2.2; omega⟩

theorem sl_of {m m' : M} (h : ∀ j, j < SL / 8 → m'.w j = m.w j) {n : Nat} (hn : n < 16) (i : Nat) (hi : i < 9) :
    m'.sl n i = m.sl n i := by
  show (m'.w _).toNat = (m.w _).toNat
  rw [h _ (by unfold SL; omega)]

theorem Bd.of {m m' : M} {V : List Nat} (hB : Bd V m) (hV : ∀ n ∈ V, n < 16) (h : ∀ j, j < SL / 8 → m'.w j = m.w j) :
    Bd V m' := fun n hn i hi => by rw [sl_of h (hV n hn) i hi]; exact hB n hn i hi

/-- The words the first stage writes: the scalar product's scratch and slot 6, the kernel's scratch and slots 8 and 10. -/
abbrev W1 : Nat → Prop := fun j => (j < 36 ∨ 9 * 6 ≤ j ∧ j < 9 * 6 + 9) ∨ rsW 8 10 j

/-- `d = Z²` (slot 8) and `g = Y²` (10) in AdvSIMD, and `Z = 2 Y Z` (6). -/
theorem hyb1_ok {m : M} (c : Cx b m) (hC : Cs m) (hn : 234 ≤ b.n) (hB : Bd [5, 6] m) {Z : Nat} (hZ : Z + 2 = (2 ^ 58) ^ 9) :
    T b (.block (hyb (prep (.sc 1 6) (.sc 1 5)) (sqrRest 8 10) (scal (.sc 2 5) (some (.sc 1 6)) 6))) m fun m' =>
      Res Z (9 * 8) (num (limF m.sl (.sc 1 6)) * num (limF m.sl (.sc 1 6))) m' ∧
        Res Z (9 * 10) (num (limF m.sl (.sc 1 5)) * num (limF m.sl (.sc 1 5))) m' ∧
        Res Z (9 * 6) (num (limF m.sl (.sc 2 5)) * num (limF m.sl (.sc 1 6))) m' ∧ Kv stepR loV W1 m m' := by
  have hS : SB / 8 = 216 := rfl
  unfold hyb
  refine T.weaveR ind1 ?_
  rw [show ∀ x y z w : List Instr, (x ++ y) ++ (z ++ w) = x ++ (y ++ z) ++ w by intros; simp only [List.append_assoc]]
  refine sqrMid_ok c.x0 hC (by omega) rfl rfl (slotOk_of hB hn (by decide)) (slotOk_of hB hn (by decide)) rfl rfl
    (by decide) (by omega) (by omega) hZ (fun m1 g1 w1 => ?_) (by decide)
  have c1 : Cx b m1 := ⟨by rw [g1]; exact c.x0⟩
  have e1 : m1.sl = m.sl := funext fun n => funext fun i => by show (m1.w _).toNat = (m.w _).toNat; rw [w1]
  have hB1 : Bd [5, 6] m1 := by rw [Bd, e1]; exact hB
  exact T.mono (scal_ok c1 (by decide) (by decide) (rd_of hB1 (by decide)) (rd_of hB1 (by decide)) (by decide) (by decide) hZ)
    fun m2 ⟨q, k⟩ => ⟨by rw [e1] at q; exact q, k⟩

/-- The words `prodS` writes: the scalar product's scratch and slot 7, the kernel's scratch and slots 10 and 8. -/
abbrev WS : Nat → Prop := fun j => (j < 36 ∨ 9 * 7 ≤ j ∧ j < 9 * 7 + 9) ∨ rsW 10 8 j

/-- After `mulPrep` and the scalar product's operands: the three products. -/
theorem prodS_ok {L R : Nat → Nat → Nat} {m : M} (h0 : m.g .x0 = b.base) (h31 : ∀ e < 2, lv m 31 e = 2 ^ 29 - 1)
    (hn : 234 ≤ b.n) (hB : Ops R m) (hA : LCopy L m) {a c : Nat → Nat} (ha : ∀ i < 9, (m.g (A i)).toNat = a i)
    (hc : ∀ i < 9, (m.g (B i)).toNat = c i) (la : ∀ i < 9, a i < 2 ^ 61) (lc : ∀ i < 9, c i < 2 ^ 61) {Z : Nat}
    (hZ : Z + 2 = (2 ^ 58) ^ 9) :
    T b (.block prodS) m fun m' => Res Z (9 * 7) (num a * num c) m' ∧
      (∀ i < 9, (m'.w (9 * 10 + i)).toNat = fin (fun k => csum L R 0 mulTerms k % 2 ^ 64) i ∧
        (m'.w (9 * 8 + i)).toNat = fin (fun k => csum L R 1 mulTerms k % 2 ^ 64) i) ∧ Kv mulR loV WS m m' := by
  have hSL : SL / 8 = 144 := rfl
  have hSC : SC / 8 = 198 := rfl
  refine T.weave indS (T.app (T.mono (mulC_ok (u := 9 * 7) (pv := 0) (o := 72 * 7) ⟨by omega, by omega, by omega⟩ la lc hZ false
    (e := fun _ => 0) ⟨ha, hc, h0, x0_atA h0, .inr rfl⟩ (fun _ _ => rfl)) fun m1 ⟨q1, k1⟩ => ?_))
  refine T.mono (mulRest_ok ((k1.g _ (by decide)).trans h0) (fun e he => by rw [lv_eq (congrFun k1.v (V 31))]; exact h31 e he)
    (by omega) (hB.of fun r _ => congrFun k1.v _) (hA.of fun w hw => k1.w w fun h => by omega) rfl rfl (by decide) (by omega)
    (by omega)) fun m2 ⟨l2, f2⟩ => ⟨?_, l2, ?_⟩
  · rw [num_zero, Nat.add_zero] at q1
    exact q1.of fun i hi => f2.w _ (by simp only [rsW, stW]; omega)
  · exact ((k1.kv loV).mono' (W' := WS) (fun _ h => h) fun _ h => .inl h).trans (f2.kvL (fun _ _ h => by omega) mulR)
      (fun _ h => h) (fun _ h => h) fun _ h => .inr h

/-- The slots of `V` that `hybC` reads. -/
def okH (V : List Nat) (f : Fo) : Bool := (rdF f).all fun n => V.contains n && n != 14 && decide (n < 16)

theorem okH_slot {m : M} {V : List Nat} (hB : Bd V m) (hn : 234 ≤ b.n) {f : Fo} (h : okH V f = true) : SlotOk b m f :=
  slotOk_of hB hn fun n hf => by
    have := List.all_eq_true.mp h n hf
    simp only [Bool.and_eq_true, List.contains_iff_mem, decide_eq_true_eq] at this
    exact ⟨this.1.1, this.1.2, this.2⟩

theorem okH_lt {V : List Nat} {f : Fo} (h : okH V f = true) : ∀ n ∈ rdF f, 9 * n + 9 ≤ SL / 8 := fun n hf => by
  have := List.all_eq_true.mp h n hf
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  have hSL : SL / 8 = 144 := rfl
  omega

/-- A stage whose products are `prodS`'s: `f₁ g₁` (slot 10) and `f₂ g₂` (8) in AdvSIMD, and `e f` (7). -/
theorem hybC_ok {m : M} (c : Cx b m) (hC : Cs m) (hn : 234 ≤ b.n) {V : List Nat} (hB : Bd V m) {f₁ g₁ f₂ g₂ e f : Fo}
    (hf : (okU f₁ && okU f₂ && okU g₁ && okU g₂ && okF e && okF f) = true)
    (hv : (okH V f₁ && okH V f₂ && okH V g₁ && okH V g₂) = true)
    (he : ∀ n ∈ rdF e ++ rdF f, n ∈ V ∧ okN n = true ∧ n < 16) {Z : Nat} (hZ : Z + 2 = (2 ^ 58) ^ 9) :
    T b (hybC f₁ g₁ f₂ g₂ e f) m fun m' =>
      Res Z (9 * 10) (num (limF m.sl f₁) * num (limF m.sl g₁)) m' ∧
        Res Z (9 * 8) (num (limF m.sl f₂) * num (limF m.sl g₂)) m' ∧
        Res Z (9 * 7) (num (limF m.sl e) * num (limF m.sl f)) m' ∧ Kv stepR loV WS m m' ∧ m'.g .x30 = m.g .x30 := by
  have hS : SB / 8 = 216 := rfl
  have hSL : SL / 8 = 144 := rfl
  have hSC : SC / 8 = 198 := rfl
  simp only [Bool.and_eq_true] at hf hv
  obtain ⟨⟨⟨⟨⟨o1, o2⟩, o3⟩, o4⟩, o5⟩, o6⟩ := hf
  obtain ⟨⟨⟨v1, v2⟩, v3⟩, v4⟩ := hv
  have s1 := okH_slot hB hn v1
  have s2 := okH_slot hB hn v2
  have s3 := okH_slot hB hn v3
  have s4 := okH_slot hB hn v4
  unfold hybC
  refine T.seq (T.app (T.mono (mulPrep_ok c.x0 hC (by omega) o1 o2 o3 o4 s1 s2 s3 s4 (okH_lt v3) (okH_lt v4))
    fun m1 ⟨g1, h31, hB1, hA1, f1⟩ => ?_))
  -- the scalar operands
  have w1 : ∀ n ∈ rdF e ++ rdF f, ∀ i < 9, m1.sl n i = m.sl n i := fun n hn i hi => by
    have := (he n hn).2.2
    exact congrArg BitVec.toNat (f1.w _ fun h => by omega)
  have rd (n : Nat) (hn : n ∈ rdF e ++ rdF f) : okN n = true ∧ ∀ i < 9, m1.sl n i < lm n :=
    ⟨(he n hn).2.1, fun i hi => by rw [w1 n hn i hi]; exact hB n (he n hn).1 i hi⟩
  refine T.app (T.mono (scalPre_ok ⟨g1⟩ o5 o6 (fun n h => rd n (List.mem_append_left _ h))
    fun n h => rd n (List.mem_append_right _ h)) fun m2 ⟨rA, rB, g2, k2⟩ => ?_)
  -- the call, `x30` in `x27`
  refine T.cons (m' := m2.set OP (m2.g .x30 + BitVec.ofNat 64 0)) (by simp only [ex, show 0 < 4096 by decide, ite_true]) (T.nil ?_)
  have ka : Kv [OP] [] nW m2 (m2.set OP (m2.g .x30 + BitVec.ofNat 64 0)) := (kp_set _ _ _).kv []
  have xa : (m2.set OP (m2.g .x30 + BitVec.ofNat 64 0)).g OP = m2.g .x30 := by simp only [M.set, ite_true, BitVec.add_zero]
  generalize m2.set OP (m2.g .x30 + BitVec.ofNat 64 0) = m2' at ka xa
  refine T.seq (T.call fun n gn vn wn => ?_)
  have kb : Kv [.x30, .x16, .x17] [] nW m2' n := ⟨fun r hr => gn r (fun e => hr (by rw [e]; decide))
    (fun e => hr (by rw [e]; decide)) fun e => hr (by rw [e]; decide), fun r _ => by rw [vn], fun i _ => by rw [wn]⟩
  have gg (r : Reg) (h : r ∉ [Reg.x30, .x16, .x17]) (h' : r ∉ [OP]) : n.g r = m2.g r := (kb.g r h).trans (ka.g r h')
  have vv (r : VReg) : n.v r = m1.v r := ((kb.v r (by simp)).trans (ka.v r (by simp))).trans (congrFun k2.v r)
  have ww (j : Nat) : n.w j = m1.w j := ((kb.w j id).trans (ka.w j id)).trans (k2.w j id)
  refine T.mono (prodS_ok ((gg _ (by decide) (by decide)).trans g2) (fun e he => by rw [lv_eq (vv _)]; exact h31 e he) hn
    (hB1.of fun r _ => vv _) (hA1.of fun w _ => ww w)
    (fun i hi => by
      rw [gg _ ((by decide : ∀ i < 9, A i ∉ [Reg.x30, .x16, .x17]) i hi) ((by decide : ∀ i < 9, A i ∉ [OP]) i hi)]
      exact rA i hi)
    (fun i hi => by
      rw [gg _ ((by decide : ∀ i < 9, B i ∉ [Reg.x30, .x16, .x17]) i hi) ((by decide : ∀ i < 9, B i ∉ [OP]) i hi)]
      exact rB i hi)
    (VG.Proof.Fe58.AArch64.limF_lt o5 fun n h => (rd n (List.mem_append_left _ h)).2)
    (VG.Proof.Fe58.AArch64.limF_lt o6 fun n h => (rd n (List.mem_append_right _ h)).2) hZ)
    fun m3 ⟨q3, l3, k3⟩ => ⟨k3.g _ (by decide), ?_⟩
  refine T.cons (m' := m3.set .x30 (m3.g OP + BitVec.ofNat 64 0)) (by simp only [ex, show 0 < 4096 by decide, ite_true]) (T.nil ?_)
  have kd : Kv [.x30] [] nW m3 (m3.set .x30 (m3.g OP + BitVec.ofNat 64 0)) := (kp_set _ _ _).kv []
  have xd : (m3.set .x30 (m3.g OP + BitVec.ofNat 64 0)).g .x30 = m.g .x30 := by
    simp only [M.set, ite_true, BitVec.add_zero]
    rw [k3.g _ (by decide), kb.g _ (by decide), xa, k2.g _ (by decide), f1.g]
  generalize m3.set .x30 (m3.g OP + BitVec.ofNat 64 0) = m3' at kd xd
  obtain ⟨r1, r2⟩ := mul2_res_of (m' := m3') o1 o2 o3 o4 s1 s2 s3 s4 hZ (o₁ := 10) (o₂ := 8)
    fun i hi => ⟨by rw [kd.w _ id]; exact (l3 i hi).1, by rw [kd.w _ id]; exact (l3 i hi).2⟩
  refine ⟨r1, r2, ?_, ?_, xd⟩
  · rw [num_congr (limF_congr fun n h i hi => w1 n (List.mem_append_left _ h) i hi),
      num_congr (limF_congr fun n h i hi => w1 n (List.mem_append_right _ h) i hi)] at q3
    exact q3.of fun i hi => kd.w _ id
  · have k1 : Kv stepR loV WS m m1 := (f1.kvL (fun _ _ h => by omega) stepR).mono' (fun _ h => h) fun _ h => .inr (.inl h)
    exact ((((k1.trans (k2.kv loV) (by decide) (fun _ h => h) fun _ h => h.elim).trans ka (by decide) (by simp) fun _ h =>
      h.elim).trans kb (by decide) (by simp) fun _ h => h.elim).trans k3 (by decide) (fun _ h => h) fun _ h => h).trans kd
      (by decide) (by simp) fun _ h => h.elim

/-! ## Saving and restoring -/

/-- The registers a doubling saves: `v8`–`v15`. -/
def svr (i : Nat) : Nat := 8 + i

theorem svr_lt {i : Nat} (hi : i < 8) : svr i < 32 := by unfold svr; omega

theorem svr_inj {i j : Nat} (h : svr i = svr j) : i = j := by
  unfold svr at h; omega

theorem save_eq : save = (List.range 8).map fun i => stq (svr i) (SV + 16 * i) := rfl
theorem restore_eq : restore = (List.range 8).map fun i => ldq (svr i) (SV + 16 * i) := rfl

/-- The words the saved registers take. -/
abbrev svW : Nat → Prop := fun j => SV / 8 ≤ j ∧ j < SV / 8 + 16

theorem save_ok {m : M} (h0 : m.g .x0 = b.base) (hn : 234 ≤ b.n) :
    T b (.block save) m fun m' => (∀ i < 8, vat m' (SV / 8 + 2 * i) = m.v (V (svr i))) ∧ Fv (fun _ => False) svW m m' := by
  have hSV : SV / 8 = 218 := rfl
  rw [save_eq]
  refine T.rangeMap (I := fun u m' => (∀ i < u, vat m' (SV / 8 + 2 * i) = m.v (V (svr i))) ∧ Fv (fun _ => False) svW m m')
    8 ⟨fun _ h => absurd h (by omega), Fv.refl _ _ _⟩ fun u hu m1 ⟨l1, f1⟩ => ?_
  have g1 : m1.g .x0 = b.base := by rw [f1.g]; exact h0
  refine T.cons (ex_stq g1 (svr u) (w := SV / 8 + 2 * u) (by unfold SV SL; omega) (by omega) (by omega))
    (T.nil ⟨fun i hi => ?_, ?_⟩)
  · by_cases e : i = u
    · subst e; rw [vat_stq]; exact f1.v _ (svr_lt hu) id
    · rw [vat_put2_ne _ _ _ (by omega)]; exact l1 i (by omega)
  · exact (f1.trans (Fv.put (P := fun _ => False) (W := svW) _ ⟨by omega, by omega⟩ _) (fun _ h => h) fun _ h => h).trans
      (Fv.put (P := fun _ => False) (W := svW) _ ⟨by omega, by omega⟩ _) (fun _ h => h) fun _ h => h

theorem restore_ok {m : M} (h0 : m.g .x0 = b.base) (hn : 234 ≤ b.n) :
    T b (.block restore) m fun m' => (∀ i < 8, m'.v (V (svr i)) = vat m (SV / 8 + 2 * i)) ∧ m'.g = m.g ∧ m'.w = m.w ∧
      m'.v (V 30) = m.v (V 30) := by
  have hSV : SV / 8 = 218 := rfl
  rw [restore_eq]
  refine T.rangeMap (I := fun u m' => (∀ i < u, m'.v (V (svr i)) = vat m (SV / 8 + 2 * i)) ∧ m'.g = m.g ∧ m'.w = m.w ∧
      m'.v (V 30) = m.v (V 30))
    8 ⟨fun _ h => absurd h (by omega), rfl, rfl, rfl⟩ fun u hu m1 ⟨l1, g1, w1, v1⟩ => ?_
  have h1 : m1.g .x0 = b.base := by rw [g1]; exact h0
  refine T.cons (ex_ldq h1 (svr u) (w := SV / 8 + 2 * u) (by unfold SV SL; omega) (by omega) (by omega))
    (T.nil ⟨fun i hi => ?_, by rw [setV_g, g1], by rw [setV_w, w1], by
      rw [v_setV_ne _ (svr_lt hu) (by decide) (by unfold svr; omega)]; exact v1⟩)
  by_cases e : i = u
  · subst e; rw [v_setV_self, w1]
  · rw [v_setV_ne _ (svr_lt hu) (svr_lt (by omega : i < 8)) fun c => e (svr_inj c)]; exact l1 i (by omega)

/-! ## The constants -/

/-- All the vector registers. -/
abbrev allV : List VReg := (List.range 32).map V

theorem mem_allV (r : VReg) : r ∈ allV := by
  obtain ⟨a, ha, rfl⟩ := V_all r
  exact List.mem_map_of_mem (List.mem_range.mpr ha)

/-- A step that sets a vector register, its state known only by what it changes. -/
theorem T.exV {i : Instr} {is : List Instr} {m : M} {Q : M → Prop} {d : Nat} (hd : d < 32) {P : BitVec 128 → Prop}
    (h : ∃ z, VG.Proof.Fe58.AArch64.ex b i m = some (m.setV (V d) z) ∧ P z)
    (k : ∀ m' : M, P (m'.v (V d)) → m'.g = m.g → m'.w = m.w → (∀ r < 32, r ≠ d → m'.v (V r) = m.v (V r)) →
      T b (.block is) m' Q) :
    T b (.block (i :: is)) m Q := by
  obtain ⟨z, hz, pz⟩ := h
  exact T.cons hz (k _ (by rw [v_setV_self]; exact pz) rfl rfl fun r hr h => v_setV_ne m hd hr h z)

/-- A step that sets a general-purpose register. -/
theorem T.exG {i : Instr} {is : List Instr} {m : M} {Q : M → Prop} {r : Reg} {x : BitVec 64}
    (h : VG.Proof.Fe58.AArch64.ex b i m = some (m.set r x))
    (k : ∀ m' : M, m'.g r = x → (∀ r', r' ≠ r → m'.g r' = m.g r') → m'.v = m.v → m'.w = m.w → T b (.block is) m' Q) :
    T b (.block (i :: is)) m Q :=
  T.cons h (k _ (by simp [M.set]) (fun r' h => by simp [M.set, h]) rfl rfl)

/-- The vector registers `consts` writes. -/
abbrev csV : List VReg := [V 28, V 29, V 31]

theorem consts_ok {m : M} (h0 : m.g .x0 = b.base) (hn : 234 ≤ b.n) :
    T b (.block consts) m fun m' => Cs m' ∧ Kv [T0] csV (fun j => SB / 8 ≤ j ∧ j < SB / 8 + 2) m m' := by
  have hSB : SB / 8 = 216 := rfl
  unfold consts
  refine T.exV (d := 29) (by decide) (P := fun z => z = 0) ⟨_, rfl, rfl⟩ fun m1 v1 g1 w1 o1 => ?_
  refine T.exV (d := 29) (by decide) (P := fun z => ∀ e < 2, (vdword z e).toNat = 2 ^ 64 - 1) ⟨_, rfl, by
    show ∀ e < 2, (vdword (~~~(m1.v (V 29))) e).toNat = _; rw [v1]; decide⟩ fun m2 v2 g2 w2 o2 => ?_
  refine T.exV (d := 29) (by decide) (ex_ushr _ 29 29 (sh := 6) (by decide)) fun m3 v3 g3 w3 o3 => ?_
  refine T.exV (d := 31) (by decide) (ex_ushr _ 31 29 (sh := 29) (by decide)) fun m4 v4 g4 w4 o4 => ?_
  refine T.exV (d := 29) (by decide) (ex_shl _ 29 29 (sh := 2) (by decide)) fun m5 v5 g5 w5 o5 => ?_
  refine T.exG rfl fun m6 t6 g6 v6 w6 => ?_
  refine T.exV (d := 28) (by decide) (P := fun z => z = 0) ⟨_, rfl, rfl⟩ fun m7 v7 g7 w7 o7 => ?_
  refine T.exV (d := 28) (by decide) (P := fun z => ∀ e < 2, (vdword z e).toNat = if e = 0 then 4 else 0)
    ⟨_, ins_ex (by decide), by
      show ∀ e < 2, (vdword (setLane (m7.v (V 28)) 64 0 (m7.g T0)) e).toNat = _
      rw [v7, g7, t6]; decide⟩ fun m8 v8 g8 w8 o8 => ?_
  refine T.exV (d := 28) (by decide) (ex_sub _ 28 29 28) fun m9 v9 g9 w9 o9 => ?_
  have x9 : m9.g .x0 = b.base := by rw [g9, g8, g7, g6 _ (by decide), g5, g4, g3, g2, g1]; exact h0
  refine T.cons (ex_stq x9 28 (w := SB / 8) (by unfold SB SL; omega) (by omega) (by omega)) (T.nil ⟨?_, ?_⟩)
  have l58 : ∀ e < 2, lv m3 29 e = 2 ^ 58 - 1 := fun e he => by rw [lv, v3 e he, lv, v2 e he]
  have l31 : ∀ e < 2, lv m9 31 e = 2 ^ 29 - 1 := fun e he => by
    rw [lv_eq (o9 31 (by decide) (by decide)), lv_eq (o8 31 (by decide) (by decide)), lv_eq (o7 31 (by decide) (by decide)),
      lv_eq (congrFun v6 _), lv_eq (o5 31 (by decide) (by decide)), lv, v4 e he, l58 e he]
  have l29 : ∀ e < 2, lv m8 29 e = 2 ^ 60 - 4 := fun e he => by
    rw [lv_eq (o8 29 (by decide) (by decide)), lv_eq (o7 29 (by decide) (by decide)), lv_eq (congrFun v6 _), lv, v5 e he,
      lv_eq (o4 29 (by decide) (by decide)), l58 e he]
  have l29' : ∀ e < 2, lv m9 29 e = 2 ^ 60 - 4 := fun e he => by
    rw [lv_eq (o9 29 (by decide) (by decide))]; exact l29 e he
  have l28 : ∀ e < 2, (vdword (m9.v (V 28)) e).toNat = bi 4 e := fun e he => by
    rw [v9 e he, l29 e he, lv, v8 e he]
    rcases (show e = 0 ∨ e = 1 by omega) with rfl | rfl <;> decide
  · refine ⟨fun e he => l29' e he, fun e he => l31 e he, fun e he => ?_⟩
    rcases (show e = 0 ∨ e = 1 by omega) with rfl | rfl
    · rw [put_w_other _ (by omega), put_w_same _ (by omega)]; exact l28 0 (by decide)
    · rw [put_w_same _ rfl]; exact l28 1 (by decide)
  refine ⟨fun r hr => ?_, fun r hr => ?_, fun j hj => ?_⟩
  · rw [put_g, put_g, g9, g8, g7, g6 r fun e => hr (by rw [e]; exact List.mem_singleton_self _), g5, g4, g3, g2, g1]
  · obtain ⟨a, ha, rfl⟩ := V_all r
    have h28 : a ≠ 28 := fun e => hr (by rw [e]; decide)
    have h29 : a ≠ 29 := fun e => hr (by rw [e]; decide)
    have h31 : a ≠ 31 := fun e => hr (by rw [e]; decide)
    show (m9.v (V a)) = m.v (V a)
    rw [o9 a ha h28, o8 a ha h28, o7 a ha h28, v6, o5 a ha h29, o4 a ha h31, o3 a ha h29, o2 a ha h29, o1 a ha h29]
  · rw [put_w_other _ (by omega), put_w_other _ (by omega), w9, w8, w7, w6, w5, w4, w3, w2, w1]

/-! ## The doubling's block -/

/-- A block whose footprint writes neither `x0` nor `r` keeps `r`. -/
theorem T.keepG {is : List Instr} {r : Reg}
    (hc : (match cfp .x0 (.block is) with
      | some F => !F.gw.testBit Reg.x0.ctorIdx && !F.gw.testBit r.ctorIdx
      | none => false) = true) {m : M} {Q : M → Prop}
    (h : T b (.block is) m Q) : T b (.block is) m fun m' => Q m' ∧ m'.g r = m.g r := by
  intro s hs hm
  obtain ⟨t, s', he, hq, hf⟩ := h s hs hm
  refine ⟨t, s', he, ⟨hq, ?_⟩, hf⟩
  cases e : cfp .x0 (.block is) with
  | none => rw [e] at hc; cases hc
  | some F =>
    rw [e] at hc
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
    cases he with
    | block he =>
      rw [← hm]
      exact (frame_block (xb := .x0) e hc.1 (runBlock_of_execBlock he)).gpr r hc.2

/-- `dblNcode`'s six products as steps, in an order where each reads its slots before another writes them. -/
def dblN6 : List Step := [⟨8, .sc 1 6, none, .no⟩, ⟨10, .sc 1 5, none, .no⟩, ⟨6, .sc 2 5, some (.sc 1 6), .no⟩,
  ⟨7, .sc 1 4, some (.sc 4 10), .no⟩, ⟨8, .diff 4 8, some (.sum 4 8), .no⟩, ⟨10, .sc 2 10, some (.sc 2 10), .no⟩]

section
open Spec.Weierstrass

variable {C : Curve}

theorem ev_prod (H : Crv C) {o : Nat} {m₀ m : M} {f g : Fo}
    (h : Res (2 * C.p) (9 * o) (num (limF m₀.sl f) * num (limF m₀.sl g)) m) (hf : okF f = true) (hg : okF g = true)
    (hlf : ∀ n ∈ rdF f, ∀ i < 9, m₀.sl n i < lm n) (hlg : ∀ n ∈ rdF g, ∀ i < 9, m₀.sl n i < lm n) :
    ev C.p m o = VG.Proof.Fe58.AArch64.Fo.ev (ev C.p m₀) f * VG.Proof.Fe58.AArch64.Fo.ev (ev C.p m₀) g := by
  have e := Res.el rfl h
  rw [fm] at e
  exact e.trans (congr (congrArg _ (el_form H.z rfl hf hlf)) (el_form H.z rfl hg hlg))

theorem bd_res {Z n N : Nat} {m : M} (h : Res Z (9 * n) N m) (hn : (n != 14) = true) : ∀ i < 9, m.sl n i < lm n :=
  fun i hi => by rw [lm_ne hn]; exact h.lt i hi

theorem notLoV {r : Nat} (hr : r < 32) (h : 29 ≤ r) : V r ∉ loV := fun hm => by
  obtain ⟨a, ha, e⟩ := List.mem_map.mp hm
  have ha := List.mem_range.mp ha
  have := V_inj (by omega) hr e
  omega

theorem dblV_svr : ∀ a < 32, V a ∉ dblV → a = 30 ∨ ∃ i < 8, svr i = a := by decide

theorem code_ok (H : Crv C) {m : M} (c : Cx b m) (hn : 234 ≤ b.n) (hB : Bd accV m) :
    T b dblNcode m fun m' => Cx b m' ∧ Bd [4, 6, 7, 8, 10] m' ∧
      (∀ n ∈ [4, 6, 7, 8, 10], ev C.p m' n = evs (ev C.p m) dblN6 n) ∧ Kv stepR dblV dblW m m' ∧ m'.g .x30 = m.g .x30 := by
  have hSV : SV / 8 = 218 := rfl
  have hSB : SB / 8 = 216 := rfl
  have hSL : SL / 8 = 144 := rfl
  have hSC : SC / 8 = 198 := rfl
  unfold dblNcode
  simp only [List.append_assoc]
  refine T.seq (T.app (T.mono (save_ok c.x0 hn) fun m1 ⟨s1, f1⟩ => ?_))
  have c1 : Cx b m1 := ⟨by rw [f1.g]; exact c.x0⟩
  refine T.app (T.mono (consts_ok c1.x0 hn) fun m2 ⟨cs2, k2⟩ => ?_)
  have c2 : Cx b m2 := c1.kv k2 (by decide)
  have w2 : ∀ j, j < SL / 8 → m2.w j = m.w j := fun j hj => (k2.w j (by omega)).trans (f1.w j (by omega))
  have B2 : Bd accV m2 := Bd.of hB (by decide) w2
  have E2 (n : Nat) (hn : n < 16) : ev C.p m2 n = ev C.p m n :=
    congrArg (Fin.ofNat C.p) (num_congr fun i hi => sl_of w2 hn i hi)
  refine T.mono (T.keepG (r := .x30) (by lit_decide) (hyb1_ok c2 cs2 hn
    (fun n hn => B2 n (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hn ⊢; omega)) H.z))
    fun m3 ⟨⟨r8, r10, r6, k3⟩, x3⟩ => ?_
  have c3 : Cx b m3 := c2.kv k3 (by decide)
  have cs3 : Cs m3 := Cs.of cs2 (fun r hr h29 => k3.v _ (notLoV hr h29)) fun e he => k3.w _ (by simp only [W1, rsW, stW]; omega)
  have s34 : Sm m3 4 m2 4 := k3.sm fun i hi => by simp only [W1, rsW, stW]; omega
  have B3 : Bd [4, 8, 10] m3 := fun n hn => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl
    · exact s34.lt (B2 4 (by decide))
    · exact bd_res r8 rfl
    · exact bd_res r10 rfl
  have e38 := ev_prod H r8 rfl rfl (fun n hn => B2 n (by simp only [rdF, List.mem_cons, List.not_mem_nil, or_false] at hn ⊢; omega)) (fun n hn => B2 n (by simp only [rdF, List.mem_cons, List.not_mem_nil, or_false] at hn ⊢; omega))
  have e310 := ev_prod H r10 rfl rfl (fun n hn => B2 n (by simp only [rdF, List.mem_cons, List.not_mem_nil, or_false] at hn ⊢; omega)) (fun n hn => B2 n (by simp only [rdF, List.mem_cons, List.not_mem_nil, or_false] at hn ⊢; omega))
  have e36 := ev_prod H r6 rfl rfl (fun n hn => B2 n (by simp only [rdF, List.mem_cons, List.not_mem_nil, or_false] at hn ⊢; omega)) (fun n hn => B2 n (by simp only [rdF, List.mem_cons, List.not_mem_nil, or_false] at hn ⊢; omega))
  refine T.seq (T.mono (hybC_ok c3 cs3 hn B3 (by decide) (by decide) (by decide) H.z) fun m4 ⟨q10, q8, q7, k4, x4⟩ => ?_)
  have c4 : Cx b m4 := c3.kv k4 (by decide)
  have s44 : Sm m4 4 m3 4 := k4.sm fun i hi => by simp only [WS, rsW, stW]; omega
  have s46 : Sm m4 6 m3 6 := k4.sm fun i hi => by simp only [WS, rsW, stW]; omega
  have e48 := ev_prod H q8 rfl rfl (fun n hn => B3 n (by simp only [rdF, List.mem_cons, List.not_mem_nil, or_false] at hn ⊢; omega)) (fun n hn => B3 n (by simp only [rdF, List.mem_cons, List.not_mem_nil, or_false] at hn ⊢; omega))
  have e410 := ev_prod H q10 rfl rfl (fun n hn => B3 n (by simp only [rdF, List.mem_cons, List.not_mem_nil, or_false] at hn ⊢; omega)) (fun n hn => B3 n (by simp only [rdF, List.mem_cons, List.not_mem_nil, or_false] at hn ⊢; omega))
  have e47 := ev_prod H q7 rfl rfl (fun n hn => B3 n (by simp only [rdF, List.mem_cons, List.not_mem_nil, or_false] at hn ⊢; omega)) (fun n hn => B3 n (by simp only [rdF, List.mem_cons, List.not_mem_nil, or_false] at hn ⊢; omega))
  refine T.mono (restore_ok c4.x0 hn) fun m5 ⟨v5, g5, w5, u5⟩ => ?_
  have hsv (i : Nat) (hi : i < 8) : m5.v (V (svr i)) = m.v (V (svr i)) := by
    rw [v5 i hi, ← s1 i hi]
    have hw (j : Nat) (h1 : SV / 8 ≤ j) (h2 : j < SV / 8 + 16) : m4.w j = m1.w j := by
      rw [k4.w j (by simp only [WS, rsW, stW]; omega), k3.w j (by simp only [W1, rsW, stW]; omega), k2.w j (by omega)]
    exact vat_eq (hw _ (by omega) (by omega)) (hw _ (by omega) (by omega))
  refine ⟨⟨by rw [g5]; exact c4.x0⟩, ?_, ?_, ?_, ?_⟩
  · have s5 (n : Nat) : Sm m5 n m4 n := fun i _ => by rw [w5]
    intro n hn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl
    · exact (s5 4).lt (s44.lt (s34.lt (B2 4 (by decide))))
    · exact (s5 6).lt (s46.lt (bd_res r6 rfl))
    · exact (s5 7).lt (bd_res q7 rfl)
    · exact (s5 8).lt (bd_res q8 rfl)
    · exact (s5 10).lt (bd_res q10 rfl)
  · have s5 (n : Nat) : Sm m5 n m4 n := fun i _ => by rw [w5]
    have a4 : ev C.p m4 4 = ev C.p m 4 := s44.ev.trans (s34.ev.trans (E2 4 (by decide)))
    have a6 : ev C.p m4 6 = ev C.p m3 6 := s46.ev
    have a34 : ev C.p m3 4 = ev C.p m 4 := s34.ev.trans (E2 4 (by decide))
    intro n hn
    rw [(s5 n).ev]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl <;>
      simp only [evs, dblN6, upd, Step.ev, VG.Proof.Fe58.AArch64.Fo.ev, Ad.ev, Nat.reduceEqDiff, ite_true, ite_false, Fin.add_zero,
        a4, a6, a34, e48, e410, e47, e36, e38, e310, E2 5 (by decide), E2 6 (by decide)]
  · refine ⟨fun r hr => ?_, fun r hr => ?_, fun j hj => ?_⟩
    · rw [g5, k4.g r hr, k3.g r hr, k2.g r fun h' => hr (by rw [List.mem_singleton.mp h']; decide), f1.g]
    · obtain ⟨a, ha, rfl⟩ := V_all r
      rcases dblV_svr a ha hr with rfl | ⟨i, hi, rfl⟩
      · rw [u5, k4.v _ (notLoV (by decide) (by decide)), k3.v _ (notLoV (by decide) (by decide)), k2.v _ (by decide),
          f1.v 30 (by decide) id]
      · exact hsv i hi
    · simp only [dblW] at hj
      rw [w5, k4.w j (by simp only [WS, rsW, stW]; omega), k3.w j (by simp only [W1, rsW, stW]; omega), k2.w j (by omega),
        f1.w j (by omega)]
  · rw [g5, x4, x3, k2.g _ (by decide), f1.g]

theorem dblN_ev {p : Nat} [NeZero p] (E F : Nat → Fin p) (hF : ∀ n ∈ [4, 6, 7, 8, 10], F n = evs E dblN6 n) :
    (evs F dblNS 4, evs F dblNS 5, evs F dblNS 6) = VG.Proof.Weierstrass.dblJF (E 4) (E 5) (E 6) := by
  have o1 : Fin.ofNat p 1 = 1 := rfl
  have o2 : Fin.ofNat p 2 = 2 := rfl
  have o3 : Fin.ofNat p 3 = 3 := rfl
  have o4 : Fin.ofNat p 4 = 4 := rfl
  have h4 := hF 4 (by decide)
  have h6 := hF 6 (by decide)
  have h7 := hF 7 (by decide)
  have h8 := hF 8 (by decide)
  have h10 := hF 10 (by decide)
  simp only [evs, dblN6, upd, Step.ev, VG.Proof.Fe58.AArch64.Fo.ev, Ad.ev, Nat.reduceEqDiff, ite_true, ite_false, o1, o2, o4]
    at h4 h6 h7 h8 h10
  simp only [evs, dblNS, upd, Step.ev, VG.Proof.Fe58.AArch64.Fo.ev, Ad.ev, VG.Proof.Weierstrass.dblJF, Nat.reduceEqDiff, ite_true,
    ite_false, o2, o3, Prod.mk.injEq, h4, h6, h7, h8, h10]
  refine ⟨?_, ?_, ?_⟩ <;> grind

/-- The doubling, two of its products at a time in AdvSIMD. -/
theorem dblN_dok (H : Crv C) : DblOk C b dblN := fun m c hB => by
  have hn : 234 ≤ b.n := Nat.le_trans (by decide) b.wide
  refine T.seq (T.call fun n gn vn wn => ?_)
  have cn : Cx b n := ⟨(gn _ (by decide) (by decide) (by decide)).trans c.x0⟩
  have en (i : Nat) : Sm n i m i := fun j _ => by rw [wn]
  refine T.mono (code_ok H cn hn fun i hi => (en i).lt (hB i hi)) fun m2 ⟨c2, b2, e2, k2, x2⟩ => ⟨x2, ?_⟩
  refine T.mono (stepsFn_ok H dblNS c2 b2 (by decide)) fun m3 ⟨b3, e3, k3⟩ =>
    ⟨c2.kv k3 (by decide), fun i hi => b3 i ?_, ?_, ?_⟩
  · simp only [outV, dblNS, List.mem_cons, List.not_mem_nil, or_false] at hi ⊢; omega
  · rw [e3 4 (by decide), e3 5 (by decide), e3 6 (by decide), dblN_ev _ _ e2, (en 4).ev, (en 5).ev, (en 6).ev]
  · have k0 : Kv stepR dblV dblW m n := ⟨fun r hr => gn r (fun e => hr (by rw [e]; decide))
      (fun e => hr (by rw [e]; decide)) fun e => hr (by rw [e]; decide), fun r _ => by rw [vn], fun i _ => by rw [wn]⟩
    exact (k0.trans k2 (fun _ h => h) (fun _ h => h) fun _ h => h).trans k3 (fun _ h => h) (by decide) fun _ h => .inl h

end

end VG.Proof.Fe58.AArch64.Neon
