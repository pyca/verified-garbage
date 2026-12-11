module

public import VerifiedGarbage.Proof.Ecdsa.X86_64.CombGeneral
public import VerifiedGarbage.Impl.Ecdsa.X86_64.HambTail
import VerifiedGarbage.Proof.Weierstrass.X86_64.Bits
import VerifiedGarbage.Proof.Weierstrass.X86_64.Copy
import VerifiedGarbage.Proof.Weierstrass.X86_64.TComb
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.X86_64.Syms

-- separate module: generic over the curve and the code of the comb's incomplete part, for each code of it

/-!
# The complete end of Hamburg's signed comb of two rounds, on x86-64

`Cfg.hTailB` (`Impl/Ecdsa/X86_64/HambTail.lean`): from round 1's sum of the combs but the last at `A` and round 0's at
`u`, the last comb's entries and the rounds' sum by complete additions (`stepH_ok`, `dblH_ok`), which give
`A = [hHi 0]P` (`hHi_step`).
-/

@[expose] public section

namespace VG.Proof.Ecdsa.X86_64

open VG VG.X86_64 VG.Impl.Mont.X86_64 VG.Impl.Mont VG.Impl.Weierstrass.X86_64 VG.Impl.Weierstrass
open VG.Impl.Ecdsa.X86_64
open VG.Proof.Mont.X86_64 VG.Proof.Mont VG.Proof.Weierstrass.X86_64 VG.Proof.Weierstrass Spec.Weierstrass

variable {c : Cfg}

/-- The end of the comb: `A = [hHi 0]P` from round 1's sum at `A` and round 0's at `u`, of the combs but the last. -/
theorem htail_ok (hc : BaseCfgOk c) (hC : Law c.C) {d : CombData} {P : Point c.C} (hd : HCombOk c d 2 P)
    (hN : c.hcombN d 2 ≤ 64 * c.n) {base : Addr} {s : State} (hs : Scr s base size)
    (hmp : wordsVal s.mem base (c.sl MP) c.n = c.C.p) (hz : wordsVal s.mem base (c.sl ZERO) c.n = 0)
    {src u : Nat} (hsrc : src + 8 * c.n ≤ bitsAt c.n 0)
    (hu : ∀ w ∈ tcombW (c.combCfgG d 2) ++ [(bitsAt c.n 0, 64 * c.n), (c.sl EM, 8 * c.n)], u + 24 * c.n ≤ w.1 ∨ w.1 + w.2 ≤ u)
    (hu8 : u + 24 * c.n ≤ size) {B : Nat} (hB : wordsVal s.mem base src c.n = B)
    (hTM : TblMem s (s.syms d.tsym) (c.combWords d))
    (hout : ∀ i < (c.combWords d).length, ∀ b < 8,
      size ≤ ofs base (s.syms d.tsym + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 b))
    (hA : Rep c.C (tmv c.C c.n base s (c.sl RX)) (tmv c.C c.n base s (c.sl RY)) (tmv c.C c.n base s (c.sl RZ))
      (zmul (hRound B d.w 2 (c.hcombNc d 2 - 1) 1) P))
    (lA : ∀ x ∈ [c.sl RX, c.sl RY, c.sl RZ], wordsVal s.mem base x c.n < c.C.p)
    (hU : Rep c.C (tmv c.C c.n base s u) (tmv c.C c.n base s (u + 8 * c.n)) (tmv c.C c.n base s (u + 16 * c.n))
      (zmul (hRound B d.w 2 (c.hcombNc d 2 - 1) 0) P))
    (lU : ∀ x ∈ [u, u + 8 * c.n, u + 16 * c.n], wordsVal s.mem base x c.n < c.C.p)
    {add dbl : Prog isa}
    (hadd : ∀ s₃ : State, wordsVal s₃.mem base (c.sl EM) c.n = c.mont c.C.b →
      ∀ t, Unch base (tcombW (c.combCfgG d 2)) s₃.mem t.mem → HAddAt (c.combCfgG d 2) c.C base size true add t)
    (hdbl : ∀ s₃ : State, wordsVal s₃.mem base (c.sl EM) c.n = c.mont c.C.b →
      ∀ t, Unch base (tcombW (c.combCfgG d 2)) s₃.mem t.mem → HAddAt (c.combCfgG d 2) c.C base size false dbl t) :
    WP isa (c.hTailB d src u add dbl).inline s fun s' => KeepRegs (powClob c.n) s s' ∧
      Unch base (tcombW (c.combCfgG d 2) ++ [(bitsAt c.n 0, 64 * c.n), (c.sl EM, 8 * c.n)]) s.mem s'.mem ∧
      ModOkW c.MP' size c.C.p s'.mem base ∧
      (∀ x ∈ [c.sl RX, c.sl RY, c.sl RZ], wordsVal s'.mem base x c.n < c.C.p) ∧
      Rep c.C (tmv c.C c.n base s' (c.sl RX)) (tmv c.C c.n base s' (c.sl RY)) (tmv c.C c.n base s' (c.sl RZ))
        (zmul (hHi B d.w 2 (c.hcombNc d 2) 0) P) := by
  have h7 := hc.n10
  have h0 := hc.n0
  have hp3 := hc.p_ge
  have h9 := hd.n9
  have hnc := hd.nc
  obtain hmont : ∀ x, c.mont x < c.C.p := fun x => Nat.mod_lt _ (by omega_arith)
  have hn := hs.nowrap
  have hsz : size = 8192 := rfl
  obtain hEM : c.sl EM = 64 + 8 * c.n * 40 := sl_eq c EM
  have hb0 := bitsAt_eq c 0
  have hL := tcombLayH hc hd
  have hV := hValsG hc hd
  have hle : ∀ x, x ∈ combSlots (c.combCfgG d 2).toComb → x + 8 * c.n ≤ size := fun x hx => hL.comb.lay.le x hx
  show WP isa (.seq (bits src (bitsAt c.n 0) (8 * c.n))
    (.seq (.block (setConst c.n (c.sl EM) (c.mont c.C.b) ++ [.mov32 .rbx (.imm (BitVec.ofNat 32 (c.hcombNc d 2)))]))
    (.seq ((c.combCfgG d 2).stepH 2 1 add).inline (.seq ((c.combCfgG d 2).dblH dbl).inline
    (.seq (.block [.mov32 .rbx (.imm (BitVec.ofNat 32 (c.hcombNc d 2)))]) (.seq ((c.combCfgG d 2).stepH 2 0 add).inline
    (.seq (.block (copy c.n (c.combCfgG d 2).E.x u ++ copy c.n (c.combCfgG d 2).E.y (u + 8 * c.n) ++ copy c.n (c.combCfgG d 2).E.z (u + 16 * c.n)))
    (.seq dbl.inline (.block (copyPt c.n (c.combCfgG d 2).A (c.combCfgG d 2).D)))))))))) s _
  -- The bits of `B`.
  refine WP.seq (WP.mono_syms (bits_ok hs (n := c.n) (src := src) (dst := bitsAt c.n 0) (by omega_arith) (by omega_arith)
    (by omega_arith) (by omega_arith) (Or.inl hsrc)) fun s₁ ⟨b₁, k₁, O₁⟩ sy₁ => ?_)
  obtain hs₁ := hs.of_keepRegs k₁ (by decide)
  rw [hB] at b₁
  -- `b R mod p` in `EM`, and `rbx = nc`.
  refine WP.seq ?_
  rw [WP.block_append_iff]
  refine WP.mono_syms (setConst_ok hs₁ (n := c.n) (o := c.sl EM) (x := c.mont c.C.b)
    (sl_le c h7 (by decide)) (by have := hc.p_lt; have := hmont c.C.b; omega_arith)) fun s₂ ⟨e₂, k₂, O₂⟩ sy₂ => ?_
  obtain hs₂ := hs₁.of_keepRegs k₂ (by decide)
  refine WP.mono_syms (movRbx_ok s₂ (v := c.hcombNc d 2) hnc.2) fun s₃ ⟨b₃, k₃⟩ sy₃ => ?_
  obtain hs₃ := hs₂.of_keeps k₃ (by decide)
  have hm₃ : s₃.mem = s₂.mem := k₃.2.1
  have U₃ : Unch base [(bitsAt c.n 0, 64 * c.n), (c.sl EM, 8 * c.n)] s.mem s₃.mem := by rw [hm₃]; exact O₁.unch.trans O₂.unch
  have ap (i : Nat) (hi : i < 45) (hT : i ≠ TMP) (hE : i ≠ EM) :
      ∀ w ∈ [(bitsAt c.n 0, 64 * c.n), (c.sl EM, 8 * c.n)], c.sl i + 8 * c.n ≤ w.1 ∨ w.1 + w.2 ≤ c.sl i := by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact Or.inl (by have := sl_below_bits c hi 0 0 (.inl hT); simpa using this)
    · exact apart_slW (l := [EM]) (by simp [hE]) _ (List.mem_singleton_self _)
  have sv (i : Nat) (hi : i < 45) (hT : i ≠ TMP) (hE : i ≠ EM) : wordsVal s₃.mem base (c.sl i) c.n = wordsVal s.mem base (c.sl i) c.n :=
    sv_unch U₃ h7 hn hi (ap i hi hT hE)
  have hmp₃ := (sv MP (by decide) (by decide) (by decide)).trans hmp
  have hz₃ := (sv ZERO (by decide) (by decide) (by decide)).trans hz
  have e₃ : wordsVal s₃.mem base (c.sl EM) c.n = c.mont c.C.b := by rw [hm₃]; exact e₂
  have rd₃ : s₃.rd ++ s₃.wr = s.rd ++ s.wr := by rw [k₃.2.2.1, k₃.2.2.2, k₂.rd, k₂.wr, k₁.rd, k₁.wr]
  have hTM₃ : TblMem s₃ (s.syms d.tsym) (c.combWords d) := hTM.of_unch rd₃ U₃ (fun w hw => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> dsimp only <;> omega_arith) hout
  have hbits₃ : ∀ t < 64 * c.n, s₃.mem (off base (bitsAt c.n 0 + t)) = if B.testBit t then 1 else 0 := fun t ht => by
    rw [hm₃, O₂.unch.byte (fun w hw => by rw [List.mem_singleton.mp hw]; dsimp only; omega_arith) (by omega_arith)]
    exact b₁ t ht
  have sy₃' : s₃.syms d.tsym = s.syms d.tsym := by rw [sy₃, sy₂, sy₁]
  have hF : HCombFixed (c.combCfgG d 2) base size s₃ B (s.syms d.tsym)
      (tcombWords (c.combCfgG d 2).M.n (2 ^ (64 * (c.combCfgG d 2).M.n)) c.C.p d.tbl) :=
    ⟨hz₃, fun t ht => hbits₃ t (by change t < c.hcombN d 2 at ht; omega_arith), sy₃', hTM₃, hout⟩
  have tA (x : Nat) (hx : x = RX ∨ x = RY ∨ x = RZ) : wordsVal s₃.mem base (c.sl x) c.n = wordsVal s.mem base (c.sl x) c.n := by
    rcases hx with rfl | rfl | rfl <;> exact sv _ (by decide) (by decide) (by decide)
  have I₃ : HInv (c.combCfgG d 2) c.C base size B (s.syms d.tsym)
      (tcombWords (c.combCfgG d 2).M.n (2 ^ (64 * (c.combCfgG d 2).M.n)) c.C.p d.tbl) P s₃ s₃
      (hRound B d.w 2 (c.hcombNc d 2 - 1) 1) (c.hcombNc d 2) := by
    refine ⟨hs₃, b₃, ⟨fun _ _ => rfl, rfl, rfl⟩, Unch.refl _ _ _, modP_of hc hmp₃, fun x hx => ?_, ?_,
      fun q hq => hbits₃ q (by rw [← hcombN_eq] at hq; change q < c.hcombN d 2 at hq; omega_arith), hTM₃, sy₃'⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · show wordsVal s₃.mem base (c.sl RX) c.n < c.C.p; rw [tA RX (by simp)]; exact lA _ (by simp)
      · show wordsVal s₃.mem base (c.sl RY) c.n < c.C.p; rw [tA RY (by simp)]; exact lA _ (by simp)
      · show wordsVal s₃.mem base (c.sl RZ) c.n < c.C.p; rw [tA RZ (by simp)]; exact lA _ (by simp)
    · have e (x : Nat) (hx : x = RX ∨ x = RY ∨ x = RZ) : tmv c.C c.n base s₃ (c.sl x) = tmv c.C c.n base s (c.sl x) := by
        show toM _ _ _ = toM _ _ _; rw [tA x hx]
      show Rep c.C (tmv c.C c.n base s₃ (c.sl RX)) (tmv c.C c.n base s₃ (c.sl RY)) (tmv c.C c.n base s₃ (c.sl RZ)) _
      rw [e RX (by simp), e RY (by simp), e RZ (by simp)]
      exact hA
  have hJ : (c.combCfgG d 2).J = 2 * c.hcombNc d 2 := rfl
  refine WP.seq (WP.mono (stepH_ok hL hC hV hc.p_lt hF hJ hd.ws (i := 1) (by decide) (show c.n ≤ 10 by omega_arith) (hadd s₃ e₃)
    (by omega_arith) (Nat.le_refl _) I₃) fun s₄ ⟨I₄, _⟩ => ?_)
  refine WP.seq (WP.mono (dblH_ok hL hC hV hF (hdbl s₃ e₃) I₄) fun s₅ I₅ => ?_)
  refine WP.seq (WP.mono (I₅.movRbx (v := c.hcombNc d 2) hnc.2) fun s₆ I₆ => ?_)
  refine WP.seq (WP.mono (stepH_ok hL hC hV hc.p_lt hF hJ hd.ws (i := 0) (by decide) (show c.n ≤ 10 by omega_arith) (hadd s₃ e₃)
    (by omega_arith) (Nat.le_refl _) I₆) fun s₇ ⟨I₇, _⟩ => ?_)
  -- Round 0's sum into `E`.
  have hnd := hL.comb.nodup
  dsimp only [TCombCfg.toComb] at hnd
  simp only [combWs, rcbW, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons,
    List.not_mem_nil, or_false, not_or] at hnd
  have hEW : ∀ x ∈ [(c.combCfgG d 2).E.x, (c.combCfgG d 2).E.y, (c.combCfgG d 2).E.z], (x, 8 * c.n) ∈ tcombW (c.combCfgG d 2) := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact List.mem_append_left _ (combEntryW_sub (K := (c.combCfgG d 2).toComb) _ (List.mem_cons_self ..))
    · exact List.mem_append_left _ (combEntryW_sub (K := (c.combCfgG d 2).toComb) _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    · exact List.mem_append_left _ (combEntryW_sub (K := (c.combCfgG d 2).toComb) _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
  have uap : ∀ x ∈ [(c.combCfgG d 2).E.x, (c.combCfgG d 2).E.y, (c.combCfgG d 2).E.z], ∀ o ∈ [u, u + 8 * c.n, u + 16 * c.n],
      x + 8 * c.n ≤ o ∨ o + 8 * c.n ≤ x := by
    intro x hx o ho
    have := hu (x, 8 * c.n) (List.mem_append_left _ (hEW x hx))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl <;> dsimp only at this <;> omega_arith
  have hs₇ := I₇.scr
  have hEx := hle _ (show (c.combCfgG d 2).E.x ∈ combSlots (c.combCfgG d 2).toComb by tcomb_mem)
  have hEy := hle _ (show (c.combCfgG d 2).E.y ∈ combSlots (c.combCfgG d 2).toComb by tcomb_mem)
  have hEz := hle _ (show (c.combCfgG d 2).E.z ∈ combSlots (c.combCfgG d 2).toComb by tcomb_mem)
  refine WP.seq ?_
  rw [WP.block_append_iff, WP.block_append_iff]
  refine WP.mono (copy_ok c.n hs₇ (o := (c.combCfgG d 2).E.x) (a := u) hEx (by omega_arith)
    (by have := uap (c.combCfgG d 2).E.x (by simp) u (by simp); omega_arith)) fun s₈ ⟨v₈, k₈, O₈⟩ => ?_
  have hs₈ := hs₇.of_keepRegs k₈ (by decide)
  refine WP.mono (copy_ok c.n hs₈ (o := (c.combCfgG d 2).E.y) (a := u + 8 * c.n) hEy (by omega_arith)
    (by have := uap (c.combCfgG d 2).E.y (by simp) (u + 8 * c.n) (by simp); omega_arith)) fun s₉ ⟨v₉, k₉, O₉⟩ => ?_
  have hs₉ := hs₈.of_keepRegs k₉ (by decide)
  refine WP.mono (copy_ok c.n hs₉ (o := (c.combCfgG d 2).E.z) (a := u + 16 * c.n) hEz (by omega_arith)
    (by have := uap (c.combCfgG d 2).E.z (by simp) (u + 16 * c.n) (by simp); omega_arith)) fun s₁₀ ⟨v₁₀, k₁₀, O₁₀⟩ => ?_
  have hs₁₀ := hs₉.of_keepRegs k₁₀ (by decide)
  have apE (x y : Nat) (hx : x ∈ combWs (c.combCfgG d 2).toComb) (hy : y ∈ combWs (c.combCfgG d 2).toComb) (hxy : x ≠ y) :
      y + 8 * c.n ≤ x ∨ x + 8 * c.n ≤ y := by
    exact (hL.comb.apart₂ hx hy hxy).symm
  -- `u`'s words are those of `s`.
  have Us7 : Unch base ([(bitsAt c.n 0, 64 * c.n), (c.sl EM, 8 * c.n)] ++ tcombW (c.combCfgG d 2)) s.mem s₇.mem := U₃.trans I₇.unch
  have uv (o : Nat) (ho : o = u ∨ o = u + 8 * c.n ∨ o = u + 16 * c.n) : wordsVal s₇.mem base o c.n = wordsVal s.mem base o c.n :=
    Us7.wordsVal (fun w hw => by
      rcases List.mem_append.mp hw with h | h
      · have := hu w (List.mem_append_right _ h); rcases ho with rfl | rfl | rfl <;> omega_arith
      · have := hu w (List.mem_append_left _ h); rcases ho with rfl | rfl | rfl <;> omega_arith) (by rcases ho with rfl | rfl | rfl <;> omega_arith)
  have Exy := apE _ _ (show (c.combCfgG d 2).E.x ∈ combWs _ by tcomb_mem) (show (c.combCfgG d 2).E.y ∈ combWs _ by tcomb_mem) (by nd_ne hnd)
  have Exz := apE _ _ (show (c.combCfgG d 2).E.x ∈ combWs _ by tcomb_mem) (show (c.combCfgG d 2).E.z ∈ combWs _ by tcomb_mem) (by nd_ne hnd)
  have Eyz := apE _ _ (show (c.combCfgG d 2).E.y ∈ combWs _ by tcomb_mem) (show (c.combCfgG d 2).E.z ∈ combWs _ by tcomb_mem) (by nd_ne hnd)
  have ua1 := uap (c.combCfgG d 2).E.x (by simp) (u + 8 * c.n) (by simp)
  have ua2 := uap (c.combCfgG d 2).E.x (by simp) (u + 16 * c.n) (by simp)
  have ub2 := uap (c.combCfgG d 2).E.y (by simp) (u + 16 * c.n) (by simp)
  have vEx : wordsVal s₁₀.mem base (c.combCfgG d 2).E.x c.n = wordsVal s.mem base u c.n := by
    rw [O₁₀.wordsVal (by omega_arith) (by omega_arith), O₉.wordsVal (by omega_arith) (by omega_arith), v₈, uv u (by simp)]
  have vEy : wordsVal s₁₀.mem base (c.combCfgG d 2).E.y c.n = wordsVal s.mem base (u + 8 * c.n) c.n := by
    rw [O₁₀.wordsVal (by omega_arith) (by omega_arith), v₉, O₈.wordsVal (by omega_arith) (by omega_arith), uv _ (by simp)]
  have vEz : wordsVal s₁₀.mem base (c.combCfgG d 2).E.z c.n = wordsVal s.mem base (u + 16 * c.n) c.n := by
    rw [v₁₀, O₉.wordsVal (by omega_arith) (by omega_arith), O₈.wordsVal (by omega_arith) (by omega_arith), uv _ (by simp)]
  -- `A` is unchanged by the copies.
  have K := c.combCfgG d 2
  have O₇ : Unch base [((c.combCfgG d 2).E.x, 8 * c.n), ((c.combCfgG d 2).E.y, 8 * c.n), ((c.combCfgG d 2).E.z, 8 * c.n)] s₇.mem s₁₀.mem :=
    (O₈.unch.trans O₉.unch).trans O₁₀.unch
  have vA (x : Nat) (hx : x ∈ combWs (c.combCfgG d 2).toComb) (hE : x ∉ [(c.combCfgG d 2).E.x, (c.combCfgG d 2).E.y, (c.combCfgG d 2).E.z]) :
      wordsVal s₁₀.mem base x c.n = wordsVal s₇.mem base x c.n := by
    have hxl := hle x (combWs_slots _ x hx)
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hE
    refine O₇.wordsVal (fun w hw => ?_) (by omega_arith)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact (hL.comb.apart₂ hx (show (c.combCfgG d 2).E.x ∈ combWs _ by tcomb_mem) hE.1)
    · exact (hL.comb.apart₂ hx (show (c.combCfgG d 2).E.y ∈ combWs _ by tcomb_mem) hE.2.1)
    · exact (hL.comb.apart₂ hx (show (c.combCfgG d 2).E.z ∈ combWs _ by tcomb_mem) hE.2.2)
  have vAx := vA (c.combCfgG d 2).A.x (by tcomb_mem) (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨by nd_ne hnd, by nd_ne hnd, by nd_ne hnd⟩)
  have vAy := vA (c.combCfgG d 2).A.y (by tcomb_mem) (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨by nd_ne hnd, by nd_ne hnd, by nd_ne hnd⟩)
  have vAz := vA (c.combCfgG d 2).A.z (by tcomb_mem) (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨by nd_ne hnd, by nd_ne hnd, by nd_ne hnd⟩)
  have U₁₀ : Unch base (tcombW (c.combCfgG d 2)) s₃.mem s₁₀.mem :=
    (I₇.unch.trans O₇).mono fun w hw => by
      rcases List.mem_append.mp hw with h | h
      · exact h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl <;> exact hEW _ (by simp)
  have M₁₀ := I₇.mod.unch O₇ (fun w hw => tcombW_mo hL I₇.mod w (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl <;> exact hEW _ (by simp))) hn
  have tv {x y : Nat} {a b : State} (h : wordsVal a.mem base x c.n = wordsVal b.mem base y c.n) :
      tmv c.C c.n base a x = tmv c.C c.n base b y := by show toM _ _ _ = toM _ _ _; rw [h]
  have hP := hV.hamb.onP
  refine WP.seq (WP.mono (hdbl s₃ e₃ s₁₀ U₁₀ (P := zmul (2 * (hRound B d.w 2 (c.hcombNc d 2 - 1) 1 + hDig B d.w 2 (c.hcombNc d 2 - 1) 1) +
      hDig B d.w 2 (c.hcombNc d 2 - 1) 0) P) (Q := zmul (hRound B d.w 2 (c.hcombNc d 2 - 1) 0) P) hs₁₀ M₁₀ (fun x hx => ?_)
      (hC.onCurve_zmul hP _) (hC.onCurve_zmul hP _) ?_ ?_ (fun h => absurd h (by decide))) fun s₁₁ H => ?_)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (show wordsVal s₁₀.mem base _ c.n < c.C.p by rw [vAx]; exact I₇.lt _ (by simp))
    · exact (show wordsVal s₁₀.mem base _ c.n < c.C.p by rw [vAy]; exact I₇.lt _ (by simp))
    · exact (show wordsVal s₁₀.mem base _ c.n < c.C.p by rw [vAz]; exact I₇.lt _ (by simp))
    · exact (show wordsVal s₁₀.mem base _ c.n < c.C.p by rw [vEx]; exact lU _ (by simp))
    · exact (show wordsVal s₁₀.mem base _ c.n < c.C.p by rw [vEy]; exact lU _ (by simp))
    · exact (show wordsVal s₁₀.mem base _ c.n < c.C.p by rw [vEz]; exact lU _ (by simp))
  · show Rep c.C (tmv c.C c.n base s₁₀ _) (tmv c.C c.n base s₁₀ _) (tmv c.C c.n base s₁₀ _) _
    rw [tv vAx, tv vAy, tv vAz]; exact I₇.rep
  · show Rep c.C (tmv c.C c.n base s₁₀ _) (tmv c.C c.n base s₁₀ _) (tmv c.C c.n base s₁₀ _) _
    rw [tv vEx, tv vEy, tv vEz]; exact hU
  refine WP.mono (copyPt_ok H.scr (n := c.n) (o := (c.combCfgG d 2).A) (a := (c.combCfgG d 2).D) (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> exact hle _ (by tcomb_mem))
    (fun x hx y hy hxy => hL.comb.apart₂ (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl <;> tcomb_mem)
      (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;> tcomb_mem) hxy)
    (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
      rcases hx with rfl | rfl | rfl <;> nd_ne hnd)
    ⟨by nd_ne hnd, by nd_ne hnd, by nd_ne hnd⟩) fun t ⟨ex, ey, ez, kt, Ot⟩ => ?_
  have U₁₁ : Unch base (tcombW (c.combCfgG d 2)) s₃.mem t.mem :=
    ((U₁₀.trans H.unch).trans Ot).mono fun w hw => by
      rcases List.mem_append.mp hw with h | h
      · rcases List.mem_append.mp h with h | h
        · exact h
        · exact List.mem_append_left _ h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        exact List.mem_append_left _ (combSelW_A_sub (K := (c.combCfgG d 2).toComb) _ (by
          rcases h with rfl | rfl | rfl <;> simp [combSelW]
          exacts [Or.inl ⟨rfl, rfl⟩, Or.inr (Or.inl ⟨rfl, rfl⟩), Or.inr (Or.inr ⟨rfl, rfl⟩)]))
  refine ⟨?_, ?_, ?_, fun x hx => ?_, ?_⟩
  · have k3 : KeepRegs (powClob c.n) s s₃ :=
      (((k₁.mono fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl <;> simp [powClob, clob]).trans
        (k₂.mono fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> simp [powClob, clob])).trans
        ((Keeps.regs k₃).mono fun r hr => by simp only [List.mem_singleton] at hr; subst hr; simp [powClob]))
    have kc : ∀ r ∈ [Reg.rax], r ∈ powClob c.n := fun r hr => by simp only [List.mem_singleton] at hr; subst hr; simp [powClob, clob]
    exact ((((k3.trans I₇.keep).trans (k₈.mono kc)).trans (k₉.mono kc)).trans ((k₁₀.mono kc).trans (H.keep.mono clob_powClob))).trans (kt.mono kc)
  · exact (U₃.trans U₁₁).mono fun w hw => by
      rcases List.mem_append.mp hw with h | h
      · exact List.mem_append_right _ h
      · exact List.mem_append_left _ h
  · exact H.mod.unch Ot (fun w hw => tcombW_mo hL H.mod w (List.mem_append_left _ (combSelW_A_sub (K := (c.combCfgG d 2).toComb) _ hw))) hn
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact (show wordsVal t.mem base (c.combCfgG d 2).A.x c.n < c.C.p by rw [ex]; exact H.lt _ (by simp))
    · exact (show wordsVal t.mem base (c.combCfgG d 2).A.y c.n < c.C.p by rw [ey]; exact H.lt _ (by simp))
    · exact (show wordsVal t.mem base (c.combCfgG d 2).A.z c.n < c.C.p by rw [ez]; exact H.lt _ (by simp))
  · have R := H.rep
    rw [hC.add_zmul hP] at R
    show Rep c.C (tmv c.C c.n base t (c.combCfgG d 2).A.x) (tmv c.C c.n base t (c.combCfgG d 2).A.y)
      (tmv c.C c.n base t (c.combCfgG d 2).A.z) _
    rw [tv ex, tv ey, tv ez]
    have hnc1 : c.hcombNc d 2 = c.hcombNc d 2 - 1 + 1 := by omega_arith
    have eR (i : Nat) : hRound B d.w 2 (c.hcombNc d 2) i = hRound B d.w 2 (c.hcombNc d 2 - 1) i + hDig B d.w 2 (c.hcombNc d 2 - 1) i := by
      rw [hnc1, hRound, isum, Nat.add_sub_cancel]; rfl
    have eH : hHi B d.w 2 (c.hcombNc d 2) 0 = 2 * (hRound B d.w 2 (c.hcombNc d 2 - 1) 1 + hDig B d.w 2 (c.hcombNc d 2 - 1) 1) +
        hDig B d.w 2 (c.hcombNc d 2 - 1) 0 + hRound B d.w 2 (c.hcombNc d 2 - 1) 0 := by
      rw [hHi_step (by decide), hHi_step (by decide), Nat.zero_add, hHi_top, eR, eR]; omega_using []
    rw [eH]; exact R

end VG.Proof.Ecdsa.X86_64
