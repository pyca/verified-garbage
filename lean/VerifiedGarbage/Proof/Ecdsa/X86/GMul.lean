module

public import VerifiedGarbage.Proof.Ecdsa.X86.CombLays
public import VerifiedGarbage.Proof.Ecdsa.X86.CombTaint
import VerifiedGarbage.Proof.Weierstrass.X86.Rep
import VerifiedGarbage.Proof.Weierstrass.X86.TCombJ
import VerifiedGarbage.Proof.Weierstrass.X86.TCombRcb
import VerifiedGarbage.Proof.Ecdsa.X86.Stages
import VerifiedGarbage.Proof.Ecdsa.X86.Lays
import VerifiedGarbage.Proof.Weierstrass.X86.Copy
import VerifiedGarbage.Proof.Framework.X86.CallBody
import VerifiedGarbage.Proof.Ecdsa.X86.CallWs
import VerifiedGarbage.Proof.Framework.X86.Call
import VerifiedGarbage.Proof.Framework.X86.RegUpd
import VerifiedGarbage.Proof.Weierstrass.X86.CallOps
import VerifiedGarbage.Proof.Ecdsa.X86.HComb
import VerifiedGarbage.Proof.Ecdsa.X86.SComb

/-!
# ECDSA on x86 (32-bit): `[k]G`

`Cfg.gMul` is the comb for a curve with one (with Booth's digits and
Jacobian additions, or by complete additions), else the ladder; each leaves
`R = [k]G`, from the table of `k`'s bits, changing only the slots and word of
`gW` (`gMul_ok`).
-/

@[expose] public section

namespace VG.Proof.Ecdsa.X86

open VG VG.X86 VG.Impl.Mont.X86 VG.Impl.Mont VG.Impl.Weierstrass.X86 VG.Impl.Weierstrass
open VG.Impl.Ecdsa.X86
open VG.Proof.Mont.X86 VG.Proof.Mont VG.Proof.Weierstrass.X86 VG.Proof.Weierstrass Spec.Weierstrass

variable {c : Cfg}

/-- What `[k]G` may write, by the comb (with `b R mod p` in `EM`) or the
ladder: their slots, the word past the table of `k`'s bits, and the bytes
from the fourth table of bits (Hamburg's comb's bits of `B`). -/
abbrev gW (c : Cfg) : List (Nat × Nat) :=
  slW c [RX, RY, RZ, TX, TY, TZ, PT, T0, T1, T2, T3, T4, T5, DX, DY, DZ, TMP, EM] ++
    (wkW c ++ [(bitsAt c.n 0 + 64 * c.n, 4), (bitsAt c.n 3, 64 * c.n + 72)])

/-- A slot is apart from the word past the table of `k`'s bits and the fourth table. -/
theorem apart_pad {i : Nat} (hi : i < 45) (hn : c.n < 10 := by n10) :
    ∀ w ∈ [(bitsAt c.n 0 + 64 * c.n, 4), (bitsAt c.n 3, 64 * c.n + 72)],
      c.sl i + 8 * c.n ≤ w.1 ∨ w.1 + w.2 ≤ c.sl i := by
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · exact Or.inl (sl_below_bits c hi 0 _)
  · have h3 := sl_below_bits c hi 3 0
    rw [Nat.add_zero] at h3
    exact Or.inl h3

/-- A slot apart from what `[k]G` writes. -/
theorem apart_gW {i : Nat} (hi : i < 45)
    (hl : i ∉ [RX, RY, RZ, TX, TY, TZ, PT, T0, T1, T2, T3, T4, T5, DX, DY, DZ, TMP, EM])
    (hn : c.n < 10 := by n10) :
    ∀ w ∈ gW c, c.sl i + 8 * c.n ≤ w.1 ∨ w.1 + w.2 ≤ c.sl i :=
  apart_append (apart_slW hl) (apart_append (apart_wk hi) (apart_pad hi))

theorem fixedOk_gW (hn : c.n < 10 := by n10) : FixedOk c (gW c) := by
  refine (fixedOk_slW (by decide)).append ((fixedOk_wk (hn := hn)).append ?_)
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · exact Or.inr (Nat.le_trans (Nat.le_add_right _ _) (sl_below_bits c (by decide) 0 _))
  · have h3 := sl_below_bits c (i := 12) (by decide) 3 0
    rw [Nat.add_zero] at h3
    exact Or.inr (Nat.le_trans (Nat.le_add_right _ _) h3)

/-- Tables `1` and `2` are apart from what `[k]G` writes. -/
theorem tbl_apart_gW {j t : Nat} (hj : j = 1 ∨ j = 2) (ht : t < 64 * c.n) (hn : c.n < 10 := by n10) :
    ∀ w ∈ gW c, bitsAt c.n j + t + 1 ≤ w.1 ∨ w.1 + w.2 ≤ bitsAt c.n j + t := by
  refine apart_append (tbl_apart_slW (by decide) j t)
    (apart_append (tbl_apart_wk (by omega_using [hj]) ht) ?_)
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl <;> simp only [bitsAt_eq] <;>
    rcases hj with rfl | rfl
  · exact Or.inr (by omega_using [])
  · exact Or.inr (by omega_using [])
  · exact Or.inl (by omega_using [ht])
  · exact Or.inl (by omega_using [ht])

/-- The flag word apart from what `[k]G` writes. -/
theorem flag_unch_gW {base : Addr} {m m' : Mem} (hu : Unch base (gW c) m m')
    (h7 : c.n < 10) (h0 : 0 < c.n) (hn : base.toNat + size ≤ 2 ^ 32) :
    m'.readW (off base (c.sl FLAG)) 32 = m.readW (off base (c.sl FLAG)) 32 := by
  have hF := sl_le c h7 (i := FLAG) (by decide)
  refine Unch.readW32 hu (fun w hw => ?_) (by omega_using [hn, hF])
  rcases (apart_gW (c := c) (i := FLAG) (by decide) (by decide)) w hw with h | h
  · exact Or.inl (by omega_using [h0, h])
  · exact Or.inr h

/-- Prepare the comb's Montgomery constant (`b`, or `3b`: `x`) and retain its public table
pointer. -/
theorem combPrepare_ok (hc : CfgOk c) {d : CombData} (hcd : c.comb = some d) (x : Nat)
    {base : Addr} {g : Reg → BitVec 32} {s : State} {k : Nat}
    (hs : Scr s base size c.dep) (F : Fixed c base g s.mem) (hkl : k < 2 ^ (64 * c.n))
    (ht₀ : ∀ t < 64 * c.n, s.mem (off base (bitsAt c.n 0 + t)) = if k.testBit t then 1 else 0)
    (hTM : TblMem s ((g .eax).setWidth 64) (c.combWords d))
    (hout : ∀ i < (c.combWords d).length, ∀ b < 8,
      size ≤ ofs base ((g .eax).setWidth 64 + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 b))
    (hap : ∀ r ∈ s.wr ++ [below (s.gpr .esp) (20 + c.dep)],
      Region.Disjoint ⟨(g .eax).setWidth 64, 8 * (c.combWords d).length⟩ r)
    (hsp : (20 + c.dep) ≤ (s.gpr .esp).toNat) :
    WP isa (.block (setConst c.n (c.sl EM) (c.mont x))) s fun s₁ =>
      Keeps [.eax] s s₁ ∧ Scr s₁ base size c.dep ∧ ModOkW c.MP' size c.C.p s₁.mem base ∧
      TCombFixed (c.combCfg d) c.C base size s₁ k ((g .eax).setWidth 64) (c.combWords d) ∧
      Unch base (slW c [EM]) s.mem s₁.mem ∧ sv c base s₁ EM = c.mont x := by
  have h7 := hc.n10
  have hn := hs.nowrap
  have hmont : ∀ x, c.mont x < c.C.p := fun x => Nat.mod_lt _ (by have := hc.p_ge; omega_using [this])
  have hp3 := hc.p_ge
  refine WP.mono (setConst_ok hs (n := c.n) (o := c.sl EM) (x := c.mont x)
    (sl_le c h7 (by decide)) (by have := hc.p_lt; have := hmont x; omega_arith))
    fun s₁ ⟨e₁, k₁, O₁⟩ => ?_
  have hs₁ := hs.of_keeps k₁ (by decide)
  have F₁ := F.unch h7 hn (fixedOk_slW (l := [EM]) (by decide)) O₁.unch
  have ht₁ : ∀ t < 64 * c.n, s₁.mem (off base (bitsAt c.n 0 + t)) = if k.testBit t then 1 else 0 :=
    fun t ht => by
      rw [tbl_unch (W := slW c [EM]) O₁.unch h7 (j := 0) (by decide) ht (tbl_apart_slW (by decide) 0 t)]
      exact ht₀ t ht
  have hTM₁ : TblMem s₁ ((g .eax).setWidth 64) (c.combWords d) :=
    hTM.of_unch (by rw [k₁.2.1, k₁.2.2]) O₁.unch (fun w hw => by
      rw [List.mem_singleton.mp hw]; exact sl_le c h7 (by decide)) hout
  have hF : TCombFixed (c.combCfg d) c.C base size s₁ k ((g .eax).setWidth 64)
      (tcombWords (c.combCfg d).M.n (2 ^ (64 * (c.combCfg d).M.n)) c.C.p d.tbl) := by
    refine ⟨?_, fun y hy => ?_, F₁.zero, ht₁, hkl, ?_, hTM₁, hout,
      by rw [k₁.2.2, k₁.1 _ (by decide)]; exact hap, by rw [k₁.1 _ (by decide)]; exact hsp⟩
    · show toM c.C.p (2 ^ (64 * c.n)) (wordsVal s₁.mem _ (c.sl AP) c.n) = _
      rw [F₁.ap]; exact toM_cmont hc _
    · simp only [combRo, TCombCfg.toComb, Cfg.combCfg, Cfg.rcbSlots, List.mem_cons, List.not_mem_nil,
        or_false] at hy
      rcases hy with rfl | rfl | rfl
      · exact lt_of_eq_of_lt F₁.ap (hmont _)
      · exact lt_of_eq_of_lt e₁ (hmont _)
      · exact lt_of_eq_of_lt F₁.zero (by omega_using [hp3])
    · change (s₁.mem.readW (off base Cfg.combPtr) 32).setWidth 64 = _
      rw [F₁.table (by simp [hcd])]
  exact ⟨k₁, hs₁, modP_of hc F₁.mp, hF, O₁.unch, e₁⟩

/-- The comb's code (`Cfg.combBody`, the body of `vg_<curve>_comb`): `R = [k]G`
from the table of `k`'s bits and the comb's tables. -/
theorem combBody_ok (hc : CfgOk c) (hC : Law c.C) (hT : CombTbls c) {d : CombData}
    (hcd : c.comb = some d) (hd : CombOk c d) {base : Addr} {g : Reg → BitVec 32}
    {s : State} (hs : Scr s base size c.dep) (F : Fixed c base g s.mem) {k : Nat} (hkl : k < 2 ^ (64 * c.n))
    (ht₀ : ∀ t < 64 * c.n, s.mem (off base (bitsAt c.n 0 + t)) = if k.testBit t then 1 else 0)
    (hTM : TblMem s ((g .eax).setWidth 64) (c.combWords d))
    (hout : ∀ i < (c.combWords d).length, ∀ b < 8,
      size ≤ ofs base ((g .eax).setWidth 64 + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 b))
    (hap : ∀ r ∈ s.wr ++ [below (s.gpr .esp) (20 + c.dep)],
      Region.Disjoint ⟨(g .eax).setWidth 64, 8 * (c.combWords d).length⟩ r)
    (hsp20 : 20 + c.dep ≤ (s.gpr .esp).toNat) (hsp : SpOk (c.combBody d) (20 + c.dep)) :
    WP isa (c.combBody d) s fun s' => Keeps (powClob) s s' ∧ Unch base (gW c) s.mem s'.mem ∧
      ModOkW c.MP' size c.C.p s'.mem base ∧
      (∀ x ∈ [c.sl RX, c.sl RY, c.sl RZ], wordsVal s'.mem base x c.n < c.C.p) ∧
      ((c.combShort = true → k < 2 ^ (8 * c.C.len)) →
        Rep c.C (tmv c.C c.n base s' (c.sl RX)) (tmv c.C c.n base s' (c.sl RY))
          (tmv c.C c.n base s' (c.sl RZ)) (mul k (G c.C))) := by
  have h7 := hc.n10
  have hp3 := hc.p_ge
  have hmont : ∀ x, c.mont x < c.C.p := fun x => Nat.mod_lt _ (by omega_using [hp3])
  unfold Cfg.combBody at hsp ⊢
  have hn := hs.nowrap
  -- What the comb and the constant in `EM` write is `[k]G`'s to write.
  have cover : ∀ {m₁ m' : Mem}, Unch base (slW c [EM]) s.mem m₁ →
      Unch base (slW c [RX, RY, RZ, TX, TY, TZ, PT, T0, T1, T2, T3, T4, T5, DX, DY, DZ, TMP] ++
        wkW c ++ [(bitsAt c.n 0 + 64 * c.n, 4), (bitsAt c.n 3, 64 * c.n + 68), (c.sPtr, 8)]) m₁ m' →
      Unch base (gW c) s.mem m' := by
    intro m₁ m' U₁ U'
    refine Unch.cover (U₁.trans U') fun w hw => ?_
    rcases List.mem_append.mp hw with hw | hw
    · rw [List.mem_singleton.mp hw]
      exact ⟨_, List.mem_append_left _ (List.mem_map_of_mem (f := fun i => (c.sl i, 8 * c.n))
        (show EM ∈ [RX, RY, RZ, TX, TY, TZ, PT, T0, T1, T2, T3, T4, T5, DX, DY, DZ, TMP, EM] by decide)),
        Nat.le_refl _, Nat.le_refl _⟩
    rcases List.mem_append.mp hw with hw | hw
    · rcases List.mem_append.mp hw with hw | hw
      · have sub : ∀ i ∈ [RX, RY, RZ, TX, TY, TZ, PT, T0, T1, T2, T3, T4, T5, DX, DY, DZ, TMP],
            i ∈ [RX, RY, RZ, TX, TY, TZ, PT, T0, T1, T2, T3, T4, T5, DX, DY, DZ, TMP, EM] := by decide
        exact ⟨w, List.mem_append_left _ (List.map_subset _ sub hw), Nat.le_refl _, Nat.le_refl _⟩
      · exact ⟨w, List.mem_append_right _ (List.mem_append_left _ hw), Nat.le_refl _, Nat.le_refl _⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl
      · exact ⟨_, List.mem_append_right _ (List.mem_append_right _ (List.mem_cons_self ..)),
          Nat.le_refl _, Nat.le_refl _⟩
      · exact ⟨(bitsAt c.n 3, 64 * c.n + 72), List.mem_append_right _ (by simp), Nat.le_refl _,
          by dsimp only; omega_using []⟩
      · exact ⟨(bitsAt c.n 3, 64 * c.n + 72), List.mem_append_right _ (by simp),
          by show bitsAt c.n 3 ≤ bitsAt c.n 3 + 64 * c.n + 64; omega_using [],
          by show bitsAt c.n 3 + 64 * c.n + 64 + 8 ≤ bitsAt c.n 3 + (64 * c.n + 72); omega_using []⟩
  have hkeep : ∀ {s₁ : State}, Keeps [.eax] s s₁ → Keeps powClob s s₁ := fun k₁ =>
    k₁.mono fun r hr => by rw [List.mem_singleton.mp hr]; simp [powClob, clob]
  by_cases hham : d.ham = true
  · -- Hamburg's signed comb, from the bits of `B = k + c₀`, with its form's `b3 R mod p` in `EM`.
    rw [ite_eq_left hham] at hsp ⊢
    obtain ⟨hTn, hTs⟩ := (hT d hcd).2 hham
    refine WP.seq (WP.mono (combPrepare_ok hc hcd (c.combForm.b3 c.C.b) hs F hkl ht₀ hTM hout hap hsp20)
      fun s₁ ⟨k₁, hs₁, M₁, hF, U₁, e₁⟩ => ?_)
    have hn₁ := hs₁.nowrap
    obtain hsp' := hsp.right
    revert hsp'
    cases hsh : c.short with
    | some p =>
    -- The comb of `TCombCfg.combS`, from the bits of `B = (k mod n) + c₀`.
    obtain ⟨J, w'⟩ := p
    obtain hSF := hTs J w' hsh
    obtain ⟨hn8, hred2⟩ := hSF.red
    obtain hNn : Cfg.sN d.w J w' ≤ 64 * c.n := hSF.bits
    obtain hN1 : 1 ≤ Cfg.sN d.w J w' := by
      unfold Cfg.sN
      have : 1 ≤ d.w * J := Nat.mul_pos (by have := hSF.ww.1; omega_using [this]) hSF.jb.1
      omega_using [this]
    have hnN : c.C.n ≤ 2 ^ Cfg.sN d.w J w' := hSF.nN
    -- `k mod n`, as `sPrep` takes it.
    have hkr : ∀ (hk2 : c.combShort = true → k < 2 ^ (8 * c.C.len)),
        (if c.C.n ≤ k then k - c.C.n else k) < c.C.n ∧
        (if c.C.n ≤ k then k - c.C.n else k) % c.C.n = k % c.C.n ∧
        (if c.C.n ≤ k then k - c.C.n else k) + c.hC0 (Cfg.sN d.w J w') < 2 ^ Cfg.sN d.w J w' := fun hk2 => by
      have hk2n : k < 2 * c.C.n := by
        cases hcs : c.combShort
        · rw [hcs, ite_eq_right (by decide)] at hred2; omega_using [hred2, hkl]
        · rw [hcs, ite_eq_left rfl] at hred2; omega_using [hred2, hk2 hcs]
      have hk' : (if c.C.n ≤ k then k - c.C.n else k) < c.C.n := by
        split <;> rename_i h <;> omega_using [hk2n, h]
      refine ⟨hk', ?_, ?_⟩
      · split
        · rename_i h
          rw [Nat.mod_eq_of_lt (by omega_using [hk2n, h]), Nat.mod_eq_sub_mod h,
            Nat.mod_eq_of_lt (by omega_using [hk2n, h])]
        · rfl
      · unfold Cfg.hC0
        generalize (if c.C.n ≤ k then k - c.C.n else k) = K' at hk'
        generalize 2 ^ Cfg.sN d.w J w' = X at hnN ⊢
        omega_using [hk', hnN]
    have keeps₂ : ∀ {s₂ : State}, Keeps [.eax, .ebx, .ecx, .edx, .esi] s₁ s₂ → Keeps powClob s s₂ →
        Keeps powClob s s₂ := fun _ h => h
    have keepsP : ∀ {s₂ : State}, Keeps [.eax] s s₁ → Keeps [.eax, .ebx, .ecx, .edx, .esi] s₁ s₂ →
        Keeps powClob s s₂ := fun k₁ k₂ => (hkeep k₁).trans (k₂.mono fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl | rfl <;> simp [powClob, clob])
    have coverS : ∀ {m₂ m' : Mem}, Unch base [(c.wk, 64 * c.n), (bitsAt c.n 3, 64 * c.n + 68)] s₁.mem m₂ →
        Unch base ((slW c [RX, RY, RZ, TX, TY, TZ, PT, T0, T1, T2, T3, T4, T5, DX, DY, DZ, TMP] ++
          wkW c) ++ [(c.sPtr, 8)]) m₂ m' → Unch base (gW c) s.mem m' := fun U₂ U' => by
      refine cover U₁ (Unch.cover (U₂.trans U') fun w hw => ?_)
      rcases List.mem_append.mp hw with hw | hw
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl
        · exact ⟨_, List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_self ..)),
            Nat.le_refl _, Nat.le_refl _⟩
        · exact ⟨_, List.mem_append_right _ (by simp), Nat.le_refl _, Nat.le_refl _⟩
      rcases List.mem_append.mp hw with hw | hw
      · exact ⟨w, List.mem_append_left _ hw, Nat.le_refl _, Nat.le_refl _⟩
      · rw [List.mem_singleton.mp hw]
        exact ⟨_, List.mem_append_right _ (by simp), Nat.le_refl _, Nat.le_refl _⟩
    rcases hfx : c.fix with _ | ⟨e, x, y⟩
    · intro hsp'
      change SpOk (.seq (c.sPrep (Cfg.sN d.w J w')) (c.scomb d J w')) (20 + c.dep) at hsp'
      change WP isa (.seq (c.sPrep (Cfg.sN d.w J w')) (c.scomb d J w')) s₁ _
      refine WP.seq (WP.mono (sPrep_ok hc hN1 hNn hn8 hs₁ hkl hF.bits) fun s₂ ⟨hB, k₂, U₂, _⟩ => ?_)
      have hs₂ := hs₁.of_keeps k₂ (by decide)
      have hF₂ := sFixed hc hs₁ hF U₂ k₂ hB
      have M₂ : ModOkW c.MP' size c.C.p s₂.mem base :=
        M₁.unch U₂ (apart_hPrepW hc (i := MP) (by decide)) (by have := sl_le c h7 (i := MP) (by decide); omega_using [hn₁, this])
      refine WP.mono (scomb_ok hc hC hSF hSF.n4 hSF.ev hs₂ M₂ hF₂ hB hsp'.right)
        fun s' ⟨K', U', M', L', R'⟩ => ⟨(keepsP k₁ k₂).trans K', coverS U₂ U', M', L', fun hk2 => ?_⟩
      obtain ⟨hk', hkk, hB'⟩ := hkr hk2
      exact R' k _ hk' hkk (Nat.mod_eq_of_lt hB') (fun e x y h => by rw [hfx] at h; cases h)
    · intro hsp'
      change SpOk (.seq (c.sPrep (Cfg.sN d.w J w')) (.seq (c.scomb d J w')
        (.block (c.sFix (Cfg.sN d.w J w') e x y)))) (20 + c.dep) at hsp'
      change WP isa (.seq (c.sPrep (Cfg.sN d.w J w')) (.seq (c.scomb d J w')
        (.block (c.sFix (Cfg.sN d.w J w') e x y)))) s₁ _
      obtain hfo := hSF.fix e x y hfx
      have he0 := hfo.e0
      have hen := hfo.en
      have hc0 : c.hC0 (Cfg.sN d.w J w') + c.C.n ≤ 2 ^ Cfg.sN d.w J w' := by
        unfold Cfg.hC0
        have : 0 < 2 ^ Cfg.sN d.w J w' := Nat.two_pow_pos _
        generalize 2 ^ Cfg.sN d.w J w' = X at hnN this ⊢
        omega_using [hnN, this]
      refine WP.seq (WP.mono (sPrep_ok hc hN1 hNn hn8 hs₁ hkl hF.bits) fun s₂ ⟨hB, k₂, U₂, _⟩ => ?_)
      have hs₂ := hs₁.of_keeps k₂ (by decide)
      have hF₂ := sFixed hc hs₁ hF U₂ k₂ hB
      have M₂ : ModOkW c.MP' size c.C.p s₂.mem base :=
        M₁.unch U₂ (apart_hPrepW hc (i := MP) (by decide)) (by have := sl_le c h7 (i := MP) (by decide); omega_using [hn₁, this])
      refine WP.seq (WP.mono (scomb_ok hc hC hSF hSF.n4 hSF.ev hs₂ M₂ hF₂ hB hsp'.right.left)
        fun s₃ ⟨K₃, U₃, M₃, L₃, R₃⟩ => ?_)
      have hs₃ := hs₂.of_keeps K₃ (by decide)
      -- The bits of `B` are where they were.
      have hB₃ : ∀ t < Cfg.sN d.w J w', s₃.mem (off base (c.sBits (Cfg.sN d.w J w') + t)) =
          if (((if c.C.n ≤ k then k - c.C.n else k) + c.hC0 (Cfg.sN d.w J w')) % 2 ^ Cfg.sN d.w J w').testBit t
          then 1 else 0 := fun t ht => by
        have hw := sBw (d := d) (J := J) (w' := w') hc hNn hSF.n4
        have hs := sBs (d := d) (J := J) (w' := w') (c := c) hNn hSF.n4
        have eb : (c.scombCfg d J w').bits = c.sBits (Cfg.sN d.w J w') := rfl
        have eN : 2 * ((c.scombCfg d J w').w * J + w') = Cfg.sN d.w J w' := rfl
        rw [eb, eN] at hw hs
        rw [U₃.byte (fun w hw' => by
          rcases List.mem_append.mp hw' with hw' | hw'
          · have := hw w hw'; omega_using [this, ht]
          · rw [List.mem_singleton.mp hw']; dsimp only; omega_using [hs, ht])
          (by have eB : c.sBits (Cfg.sN d.w J w') = 4096 + (64 * c.n + 4) * 3 := by rw [sBits_eq c (show Cfg.sN d.w J w' % 4 = 0 from hSF.n4), bitsAt_eq]
              omega_using [eB, ht, hNn, h7])]
        exact hB t (by omega_using [ht])
      obtain hd : e ≠ c.C.n - e := by omega_using [hen]
      refine WP.mono (sFix_ok hc hs₃ hSF.n4 hNn hB₃ (Nat.mod_lt _ (Nat.two_pow_pos _))
        (by omega_using [hc0, hen, he0]) (by omega_using [hc0, hen, he0]) hd)
        fun s' ⟨Kf, Uf, keepF, sXZ, sY, sYn⟩ => ⟨((keepsP k₁ k₂).trans K₃).trans (Kf.mono fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl <;> simp [powClob, clob]), ?_, ?_, ?_, fun hk2 => ?_⟩
      · refine coverS U₂ ((U₃.trans Uf).cover fun w hw => ?_)
        rcases List.mem_append.mp hw with hw | hw
        · exact ⟨w, hw, Nat.le_refl _, Nat.le_refl _⟩
        · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
          have sub : ∀ i ∈ [RX, RY, RZ, DX, DY, DZ],
              i ∈ [RX, RY, RZ, TX, TY, TZ, PT, T0, T1, T2, T3, T4, T5, DX, DY, DZ, TMP] := by decide
          exact ⟨_, List.mem_append_left _ (List.mem_append_left _
            (List.mem_map_of_mem (f := fun i => (c.sl i, 8 * c.n)) (sub i hi))), Nat.le_refl _, Nat.le_refl _⟩
      · exact M₃.unch Uf (apart_slW (by decide)) (by have := sl_le c h7 (i := MP) (by decide); omega_using [hn₁, this])
      · intro z hz
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        by_cases h1 : ((if c.C.n ≤ k then k - c.C.n else k) + c.hC0 (Cfg.sN d.w J w')) % 2 ^ Cfg.sN d.w J w' =
            e + c.hC0 (Cfg.sN d.w J w')
        · obtain ⟨ex, ez⟩ := sXZ (.inl h1)
          rcases hz with rfl | rfl | rfl
          · rw [ex]; exact mont_lt hc _
          · rw [sY h1]; exact mont_lt hc _
          · rw [ez]; exact mont_lt hc _
        by_cases h2 : ((if c.C.n ≤ k then k - c.C.n else k) + c.hC0 (Cfg.sN d.w J w')) % 2 ^ Cfg.sN d.w J w' =
            c.C.n - e + c.hC0 (Cfg.sN d.w J w')
        · obtain ⟨ex, ez⟩ := sXZ (.inr h2)
          rcases hz with rfl | rfl | rfl
          · rw [ex]; exact mont_lt hc _
          · rw [sYn h2]; exact mont_lt hc _
          · rw [ez]; exact mont_lt hc _
        obtain kp := keepF h1 h2
        rcases hz with rfl | rfl | rfl
        · rw [kp RX (by decide)]; exact L₃ _ (by simp)
        · rw [kp RY (by decide)]; exact L₃ _ (by simp)
        · rw [kp RZ (by decide)]; exact L₃ _ (by simp)
      · obtain ⟨hk', hkk, hB'⟩ := hkr hk2
        obtain ⟨P, hR⟩ := hSF.rows
        rw [Nat.mod_eq_of_lt hB'] at keepF sXZ sY sYn
        have hmk := mul_mod_eq hC hR.onP hR.dbl hR.ord (by unfold Cfg.hC0 at hB'; exact hB') hnN hN1 hc.n_odd hkk
        have t1 : toM c.C.p (2 ^ (64 * c.n)) (c.mont 1) = 1 := by rw [toM_cmont hc]; rfl
        by_cases h1 : (if c.C.n ≤ k then k - c.C.n else k) = e
        · obtain ⟨ex, ez⟩ := sXZ (.inl (by rw [h1]))
          simp only [tmv]
          rw [ex, sY (by rw [h1]), ez, toM_cmont hc, toM_cmont hc, t1, hmk, h1, hfo.mul]
          exact rep_affine' hC _ _
        by_cases h2 : (if c.C.n ≤ k then k - c.C.n else k) = c.C.n - e
        · obtain ⟨ex, ez⟩ := sXZ (.inr (by rw [h2]))
          simp only [tmv]
          rw [ex, sYn (by rw [h2]), ez, toM_cmont hc, toM_cmont hc, t1, hmk, h2, hfo.mulN]
          exact rep_affine' hC _ _
        obtain kp := keepF (fun h => h1 (by omega_using [h])) (fun h => h2 (by omega_using [h]))
        have R := R₃ k _ hk' hkk (Nat.mod_eq_of_lt hB') (fun e' x' y' h => by
          rw [hfx] at h; cases h; exact ⟨h1, h2⟩)
        simp only [tmv] at R ⊢
        rw [kp RX (by decide), kp RY (by decide), kp RZ (by decide)]
        exact R
    | none =>
    intro hsp'
    obtain ⟨hw7, hHF⟩ := hTn hsh
    change SpOk (.seq (c.hPrep d.w) (c.hcomb d)) (20 + c.dep) at hsp'
    change WP isa (.seq (c.hPrep d.w) (c.hcomb d)) s₁ _
    have hred : c.combShort = true → c.C.n < 2 ^ (8 * c.C.len) := fun h => (hd.shortOf hcd h).2
    refine WP.seq (WP.mono (hPrep_ok hc hd.w (fun h => (hd.shortOf hcd h).1) (fun h => (hd.redOf hcd h).1) hs₁ hkl
      hF.bits) fun s₂ ⟨hB, k₂, U₂, _⟩ => ?_)
    have hs₂ := hs₁.of_keeps k₂ (by decide)
    have hBl : (hKv c k + c.hC0 (c.hamN d.w)) % 2 ^ c.hamN d.w < 2 ^ c.hamN d.w :=
      Nat.mod_lt _ (Nat.two_pow_pos _)
    have hB' : ∀ t < c.hamN d.w, s₂.mem (off base (c.hamBits d.w + t)) =
        if ((hKv c k + c.hC0 (c.hamN d.w)) % 2 ^ c.hamN d.w).testBit t then 1 else 0 := fun t ht => by
      rw [hB t ht, Nat.testBit_mod_two_pow, decide_eq_true ht, Bool.true_and]
    have hF₂ := hFixed hc hs₁ hF U₂ k₂ hB' hBl
    have M₂ : ModOkW c.MP' size c.C.p s₂.mem base :=
      M₁.unch U₂ (apart_hPrepW hc (i := MP) (by decide)) (by have := sl_le c h7 (i := MP) (by decide); omega_using [hn₁, this])
    have hb3 : sv c base s₂ EM = c.mont (c.combForm.b3 c.C.b) := by
      show wordsVal s₂.mem base (c.sl EM) c.n = _
      rw [U₂.wordsVal (apart_hPrepW hc (i := EM) (by decide))
        (by have := sl_le c h7 (i := EM) (by decide); omega_using [hn₁, this])]
      exact e₁
    refine WP.mono (hcomb_ok hc hC ⟨hw7, hd.w.2⟩ hHF hs₂ M₂ (hamN_n hc hd.w.1 hred) hF₂ hb3 hsp'.right)
      fun s' ⟨K', U', M', L', R'⟩ => ⟨((hkeep k₁).trans (k₂.mono fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl <;> simp [powClob, clob])).trans K', ?_, M', L',
        fun hk2 => by
          obtain ⟨hkk, hkB⟩ := hKv_ok hc hd.w.1 hred (fun h => (hd.redOf hcd h).2)
            (fun hs hr => hamN_noRed hcd hs hr) hkl hk2
          exact R' k (hKv c k) hkk hkB (Nat.mod_eq_of_lt hkB)⟩
    change Unch base (slW c [RX, RY, RZ, TX, TY, TZ, PT, T0, T1, T2, T3, T4, T5, DX, DY, DZ, TMP] ++
      wkW c) s₂.mem s'.mem at U'
    refine cover U₁ (Unch.cover (U₂.trans U') fun w hw => ?_)
    rcases List.mem_append.mp hw with hw | hw
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact ⟨_, List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_self ..)),
          Nat.le_refl _, Nat.le_refl _⟩
      · exact ⟨_, List.mem_append_right _ (by simp), Nat.le_refl _, Nat.le_refl _⟩
    · exact ⟨w, List.mem_append_left _ hw, Nat.le_refl _, Nat.le_refl _⟩
  have hham' : d.ham = false := Bool.not_eq_true _ ▸ hham
  rw [ite_eq_right hham] at hsp ⊢
  have hT' := (hT d hcd).1 hham'
  by_cases hjac : d.jac = true
  · -- Booth's digits and Jacobian additions, with `b R mod p` in `EM`.
    rw [ite_eq_left hjac] at hsp ⊢
    refine WP.seq (WP.mono (combPrepare_ok hc hcd c.C.b hs F hkl ht₀ hTM hout hap hsp20)
      fun s₁ ⟨k₁, hs₁, M₁, hF, U₁, _⟩ => ?_)
    refine WP.mono (tcombJ_ok (tcombLay hc hd) hC (hT'.2 hjac).2 hc.onG
      (tcombVals hc hC hT'.1) hc.p_lt
      (by show 1 ≤ bitsAt c.n 0; rw [bitsAt_eq]; omega_using []) (hT'.2 hjac).1 hkl hs₁
      M₁ hF hsp.right) fun s' ⟨K', U', M', L', R'⟩ => ⟨(hkeep k₁).trans K', ?_, M', L', fun _ => R'⟩
    change Unch base ((slW c [RX, RY, RZ, TX, TY, TZ, PT, T0, T1, T2, T3, T4, T5, DX, DY, DZ, TMP] ++
      wkW c) ++ [(bitsAt c.n 0 + 64 * c.n, 4 * (c.combCfg d).zw)]) s₁.mem s'.mem at U'
    have hz := zw_le hd hjac
    refine cover U₁ (Unch.cover U' fun w hw => ?_)
    rcases List.mem_append.mp hw with hw | hw
    · exact ⟨w, List.mem_append_left _ hw, Nat.le_refl _, Nat.le_refl _⟩
    · rw [List.mem_singleton.mp hw]
      exact ⟨_, List.mem_append_right _ (List.mem_cons_self ..), Nat.le_refl _,
        by dsimp only; omega_using [hz]⟩
  · -- Complete additions, with `3b R mod p` in `EM`.
    have htop := hd.top hham' (Bool.not_eq_true _ ▸ hjac)
    rw [ite_eq_right hjac] at hsp ⊢
    refine WP.seq (WP.mono (combPrepare_ok hc hcd (3 * c.C.b) hs F hkl ht₀ hTM hout hap hsp20)
      fun s₁ ⟨k₁, hs₁, M₁, hF, U₁, e₁⟩ => ?_)
    refine WP.mono (comb_ok (tcombLay hc hd) ⟨htop.1, htop.2⟩ hC hc.onG
      (tcombVals hc hC hT'.1) hc.p_lt hs₁ M₁ hF (by
        show toM c.C.p (2 ^ (64 * c.n)) (sv c base s₁ EM) = _
        rw [e₁]; exact toM_cmont hc _) hsp.right)
      fun s' ⟨K', U', M', L', R'⟩ => ⟨(hkeep k₁).trans K', ?_, M', L', fun _ => R'⟩
    change Unch base (slW c [RX, RY, RZ, TX, TY, TZ, PT, T0, T1, T2, T3, T4, T5, DX, DY, DZ, TMP] ++
      wkW c) s₁.mem s'.mem at U'
    exact cover U₁ (U'.mono fun w hw => List.mem_append_left _ hw)


/-- What the comb reads, in the state a call of it leaves (`State.callEntry`,
`callEntry_ws`), whose return address is apart from the tables. -/
theorem combEntry (hc : CfgOk c) {d : CombData} {base : Addr} {g : Reg → BitVec 32}
    {s : State} (hs : Scr s base size c.dep) (F : Fixed c base g s.mem) {k : Nat}
    (ht₀ : ∀ t < 64 * c.n, s.mem (off base (bitsAt c.n 0 + t)) = if k.testBit t then 1 else 0)
    (hTM : TblMem s ((g .eax).setWidth 64) (c.combWords d))
    (hap : ∀ r ∈ s.wr ++ [below (s.gpr .esp) (24 + c.dep)],
      Region.Disjoint ⟨(g .eax).setWidth 64, 8 * (c.combWords d).length⟩ r)
    (hst : ∀ r ∈ s.wr, Region.Disjoint (below (s.gpr .esp) (24 + c.dep)) r)
    (hsp24 : 24 + c.dep ≤ (s.gpr .esp).toNat) :
    Scr s.callEntry base size c.dep ∧ Fixed c base g s.callEntry.mem ∧
      (∀ t < 64 * c.n, s.callEntry.mem (off base (bitsAt c.n 0 + t)) = if k.testBit t then 1 else 0) ∧
      TblMem s.callEntry ((g .eax).setWidth 64) (c.combWords d) ∧
      (∀ r ∈ s.callEntry.wr ++ [below (s.callEntry.gpr .esp) (20 + c.dep)],
        Region.Disjoint ⟨(g .eax).setWidth 64, 8 * (c.combWords d).length⟩ r) ∧
      20 + c.dep ≤ (s.callEntry.gpr .esp).toNat ∧ Unch base (wkW c) s.mem s.callEntry.mem := by
  have h7 := hc.n10
  have hn := hs.nowrap
  obtain ⟨hs', h20, fr, U₁, s20, s4⟩ := callEntry_ws hs hst hsp24
  obtain U₀ : Unch base (wkW c) s.mem s.callEntry.mem :=
    U₁.mono fun w hw => by rw [List.mem_singleton.mp hw]; simp [wkW]
  obtain F' : Fixed c base g s.callEntry.mem := F.unch h7 hn fixedOk_wk U₀
  obtain ht' : ∀ t < 64 * c.n, s.callEntry.mem (off base (bitsAt c.n 0 + t)) =
      if k.testBit t then 1 else 0 := fun t ht => by
    rw [tbl_unch U₀ h7 (j := 0) (by decide) ht (tbl_apart_wk (by decide) ht)]; exact ht₀ t ht
  obtain hTM' : TblMem s.callEntry ((g .eax).setWidth 64) (c.combWords d) :=
    hTM.of_frame rfl fr fun r hr => by
      rw [List.mem_singleton.mp hr]
      exact (hap _ (List.mem_append_right _ (List.mem_singleton_self _))).sub_right s4
  obtain hap' : ∀ r ∈ s.callEntry.wr ++ [below (s.callEntry.gpr .esp) (20 + c.dep)],
      Region.Disjoint ⟨(g .eax).setWidth 64, 8 * (c.combWords d).length⟩ r := fun r hr => by
    rw [State.callEntry_wr] at hr
    rcases List.mem_append.mp hr with hr | hr
    · exact hap r (List.mem_append_left _ hr)
    · rw [List.mem_singleton.mp hr]
      exact (hap _ (List.mem_append_right _ (List.mem_singleton_self _))).sub_right s20
  exact ⟨hs', F', ht', hTM', hap', h20, U₀⟩

/-- A call of the comb (`vg_<curve>_comb`, `Cfg.gMul`): `combBody_ok`, from the
state the call leaves (`combEntry`), and back (`WP.callWs`). -/
theorem combCall_ok (hc : CfgOk c) (hC : Law c.C) (hT : CombTbls c) {d : CombData}
    (hcd : c.comb = some d) (hd : CombOk c d) {base : Addr} {g : Reg → BitVec 32}
    {s : State} (hs : Scr s base size c.dep) (F : Fixed c base g s.mem) {k : Nat} (hkl : k < 2 ^ (64 * c.n))
    (ht₀ : ∀ t < 64 * c.n, s.mem (off base (bitsAt c.n 0 + t)) = if k.testBit t then 1 else 0)
    (hTM : TblMem s ((g .eax).setWidth 64) (c.combWords d))
    (hout : ∀ i < (c.combWords d).length, ∀ b < 8,
      size ≤ ofs base ((g .eax).setWidth 64 + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 b))
    (hap : ∀ r ∈ s.wr ++ [below (s.gpr .esp) (24 + c.dep)],
      Region.Disjoint ⟨(g .eax).setWidth 64, 8 * (c.combWords d).length⟩ r)
    (hst : ∀ r ∈ s.wr, Region.Disjoint (below (s.gpr .esp) (24 + c.dep)) r)
    (hsp24 : 24 + c.dep ≤ (s.gpr .esp).toNat) (hsp : SpOk (.call c.combName (c.combBody d)) (24 + c.dep)) :
    WP isa (.call c.combName (c.combBody d)) s fun s' => Keeps (powClob) s s' ∧
      Unch base (gW c) s.mem s'.mem ∧
      ModOkW c.MP' size c.C.p s'.mem base ∧
      (∀ x ∈ [c.sl RX, c.sl RY, c.sl RZ], wordsVal s'.mem base x c.n < c.C.p) ∧
      ((c.combShort = true → k < 2 ^ (8 * c.C.len)) →
        Rep c.C (tmv c.C c.n base s' (c.sl RX)) (tmv c.C c.n base s' (c.sl RY))
          (tmv c.C c.n base s' (c.sl RZ)) (mul k (G c.C))) := by
  obtain ⟨hs', F', ht', hTM', hap', h20, U₀⟩ := combEntry hc hs F ht₀ hTM hap hst hsp24
  obtain hspB : SpOk (c.combBody d) (20 + c.dep) := ⟨fun i hi => hsp.1 i hi,
    Nat.le_of_add_le_add_right (show stackUse (c.combBody d) + 4 ≤ 20 + c.dep + 4 from
      Nat.le_trans hsp.2 (by omega_arith))⟩
  refine WP.callWs hs hst hsp24 hspB (WP.mono
    (combBody_ok hc hC hT hcd hd hs' F' hkl ht' hTM' hout hap' h20 hspB)
    fun u ⟨K, U, M, L, R⟩ => ⟨K, ?_, M, L, R⟩)
  rw [RegUpd.mem_setReg]
  refine Unch.cover (U₀.trans U) fun w hw => ⟨w, ?_, Nat.le_refl _, Nat.le_refl _⟩
  rcases List.mem_append.mp hw with hw | hw
  · exact List.mem_append_right _ (List.mem_append_left _ hw)
  · exact hw

/-- `R = [k]G`, by a call of the comb or by the ladder, from the table of `k`'s
bits, with `R = O` (for the ladder) and the comb's tables (`hTb`) where the
comb reads them, and the stack the call uses apart from the writable regions
(`hst`). -/
theorem gMul_ok' (hc : CfgOk c) (hC : Law c.C) (hT : CombTbls c)
    (hCo : ∀ d, c.comb = some d → CombOk c d) {base : Addr} {g : Reg → BitVec 32}
    {s : State} (hs : Scr s base size c.dep) (F : Fixed c base g s.mem) {k : Nat} (hkl : k < 2 ^ (64 * c.n))
    (hrx : sv c base s RX = 0) (hry : sv c base s RY = c.mont 1) (hrz : sv c base s RZ = 0)
    (ht₀ : ∀ t < 64 * c.n, s.mem (off base (bitsAt c.n 0 + t)) = if k.testBit t then 1 else 0)
    (hTb : ∀ d, c.comb = some d → TblMem s ((g .eax).setWidth 64) (c.combWords d) ∧
      (∀ i < (c.combWords d).length, ∀ b < 8,
        size ≤ ofs base ((g .eax).setWidth 64 + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 b)) ∧
      ∀ r ∈ s.wr ++ [below (s.gpr .esp) c.stk],
        Region.Disjoint ⟨(g .eax).setWidth 64, 8 * (c.combWords d).length⟩ r)
    (hst : ∀ r ∈ s.wr, Region.Disjoint (below (s.gpr .esp) c.stk) r)
    (hspz : c.stk ≤ (s.gpr .esp).toNat) (hsp : SpOk c.gMul c.stk) :
    WP isa c.gMul s fun s' => Keeps (powClob) s s' ∧ Unch base (gW c) s.mem s'.mem ∧
      ModOkW c.MP' size c.C.p s'.mem base ∧
      (∀ x ∈ [c.sl RX, c.sl RY, c.sl RZ], wordsVal s'.mem base x c.n < c.C.p) ∧
      ((c.combShort = true → k < 2 ^ (8 * c.C.len)) →
        Rep c.C (tmv c.C c.n base s' (c.sl RX)) (tmv c.C c.n base s' (c.sl RY))
          (tmv c.C c.n base s' (c.sl RZ)) (mul k (G c.C))) := by
  have h0 := hc.n0
  have h7 := hc.n10
  have hpR := unitMod_pow_two hc.p_odd (64 * c.n)
  have hp3 := hc.p_ge
  have hmont : ∀ x, c.mont x < c.C.p := fun x => Nat.mod_lt _ (by omega_using [hp3])
  unfold Cfg.gMul
  cases hcd : c.comb with
  | none =>
    have hlt : ∀ x ∈ ladR c.ladderCfg, wordsVal s.mem base x c.MP'.n < c.C.p := by
      intro x hx
      have hx' : x ∈ [AP, B3P, GX, GY, ONEP, RX, RY, RZ].map c.sl := hx
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      show sv c _ s i < c.C.p
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact lt_of_eq_of_lt F.ap (hmont _)
      · exact lt_of_eq_of_lt F.b3p (hmont _)
      · exact lt_of_eq_of_lt F.gx (hmont _)
      · exact lt_of_eq_of_lt F.gy (hmont _)
      · exact lt_of_eq_of_lt F.onep (Nat.mod_lt _ (by omega_using [hp3]))
      · exact lt_of_eq_of_lt hrx (by omega_using [hp3])
      · exact lt_of_eq_of_lt hry (hmont _)
      · exact lt_of_eq_of_lt hrz (by omega_using [hp3])
    have hG : Rep c.C (tmv c.C c.n base s (c.sl GX)) (tmv c.C c.n base s (c.sl GY))
        (tmv c.C c.n base s (c.sl ONEP)) (G c.C) := by
      show Rep c.C (toM _ _ (wordsVal s.mem _ (c.sl GX) c.n)) (toM _ _ (wordsVal s.mem _ (c.sl GY) c.n))
        (toM _ _ (wordsVal s.mem _ (c.sl ONEP) c.n)) (G c.C)
      rw [F.gx, F.gy, F.onep, toM_cmont hc, toM_cmont hc, toM_one hpR]
      exact rep_affine' hC _ _
    have hR : Rep c.C (tmv c.C c.n base s (c.sl RX)) (tmv c.C c.n base s (c.sl RY))
        (tmv c.C c.n base s (c.sl RZ)) (mul (k >>> (64 * c.n)) (G c.C)) := by
      show Rep c.C (toM _ _ (sv c _ s RX)) (toM _ _ (sv c _ s RY)) (toM _ _ (sv c _ s RZ)) _
      rw [hrx, hry, hrz, toM_cmont hc, toM_zero, shiftRight_eq_zero hkl, mul_zero_pt]
      exact rep_infinity' hC
    have hstep := step_rep (L := c.ladderCfg) (k := k) hC hc.onG (by
        show toM c.C.p (2 ^ (64 * c.n)) (wordsVal s.mem _ (c.sl AP) c.n) = _
        rw [F.ap]; exact toM_cmont hc _)
      (by
        show toM c.C.p (2 ^ (64 * c.n)) (wordsVal s.mem _ (c.sl B3P) c.n) = _
        rw [F.b3p]; exact toM_cmont hc _) hG
    refine WP.mono (ladder_ok (ladLay hc) (ladWk hc) hpR hs (modP_of hc F.mp) hlt hstep hR ht₀)
      fun s' ⟨K', U', M', L', R'⟩ => ⟨K', ?_, M', L', fun _ => by rw [Nat.shiftRight_zero] at R'; exact R'⟩
    rw [ladWx_eq] at U'
    have hsub : slW c [RX, RY, RZ, T0, T1, T2, T3, T4, T5, DX, DY, DZ, T0, T1, T2, T3, T4, T5, TX, TY, TZ,
        TMP] ⊆ slW c [RX, RY, RZ, TX, TY, TZ, PT, T0, T1, T2, T3, T4, T5, DX, DY, DZ, TMP, EM] :=
      List.map_subset _ (by decide)
    exact Unch.cover U' fun w hw => ⟨w, by
      rcases List.mem_append.mp hw with hw | hw
      · exact List.mem_append_left _ (hsub hw)
      · exact List.mem_append_right _ (List.mem_append_left _ hw), Nat.le_refl _, Nat.le_refl _⟩
  | some d =>
    obtain ⟨hTM, hout, hap⟩ := hTb d hcd
    obtain e24 : c.stk = 24 + c.dep := Cfg.stk_comb hcd
    rw [e24] at hap hst hspz hsp
    unfold Cfg.gMul at hsp
    rw [hcd] at hsp
    exact combCall_ok hc hC hT hcd (hCo d hcd) hs F hkl ht₀ hTM hout hap hst hspz hsp

/-- `n` is below `2^(8 len)` where Hamburg's comb covers short scalars
(`CombOk.short`). -/
theorem combShort_n (hCo : ∀ d, c.comb = some d → CombOk c d) (h : c.combShort = true) :
    c.C.n < 2 ^ (8 * c.C.len) := by
  cases hcd : c.comb with
  | none => unfold Cfg.combShort at h; rw [hcd] at h; cases h
  | some d => exact ((hCo d hcd).shortOf hcd h).2

/-- The constant time of a call of the comb, from its code's. -/
theorem GMulRel.of_body (hc : CfgOk c) {d : CombData} {ss : Bool} (hcd : c.comb = some d)
    (h : GMulRelB c d ss) : GMulRel c d ss := by
  intro base g₁ g₂ s₀ t₀ k₁ k₂ hs₁ hs₂ F₁ F₂ hk₁ hk₂ hb₁ hb₂ hTM₁ hTM₂ hout hap₁ hap₂ hst₁ hst₂
    hsp₁ hsp₂ hg wf₁ wf₂ hw he
  rw [Cfg.stk_comb hcd] at hap₁ hap₂ hst₁ hst₂ hsp₁ hsp₂
  obtain ⟨S₁, F₁', b₁, T₁, a₁, z₁, -⟩ := combEntry hc hs₁ F₁ hb₁ hTM₁ hap₁ hst₁ hsp₁
  obtain ⟨S₂, F₂', b₂, T₂, a₂, z₂, -⟩ := combEntry hc hs₂ F₂ hb₂ hTM₂ hap₂ hst₂ hsp₂
  unfold Cfg.gMul
  rw [hcd]
  exact RelCT.callBody (h S₁ S₂ F₁' F₂' hk₁ hk₂ b₁ b₂ T₁ T₂ hout a₁ a₂ z₁ z₂ hg
      (combWf_callEntry wf₁ hsp₁ hst₁) (combWf_callEntry wf₂ hsp₂ hst₂)
      (by rw [State.callEntry_wr, State.callEntry_wr, hw])
      (by rw [State.callEntry_esp, State.callEntry_esp, he]))
    (fun _ _ e => ⟨by rw [e.1], by rw [e.2]⟩) (fun _ _ e => by rw [e.1, e.2]; exact he)

end VG.Proof.Ecdsa.X86
