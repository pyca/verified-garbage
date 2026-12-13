module

public import VerifiedGarbage.Impl.Weierstrass.PPC64LE.TCombHZ
public import VerifiedGarbage.Proof.Weierstrass.PPC64LE.TCombHI
public import VerifiedGarbage.Proof.Weierstrass.Xyzz
public import VerifiedGarbage.Proof.Weierstrass.HambSafeTwo
public import VerifiedGarbage.Proof.Weierstrass.JacIP
import VerifiedGarbage.Proof.Weierstrass.HambSafe
import VerifiedGarbage.Proof.Weierstrass.PPC64LE.Copy
import VerifiedGarbage.Proof.Weierstrass.WinJacMath
import VerifiedGarbage.Proof.Framework.PPC64LE.Exec
import VerifiedGarbage.Proof.Framework.PPC64LE.Syms
import VerifiedGarbage.Proof.Mont.PPC64LE.Step
import VerifiedGarbage.Proof.Mont.PPC64LE.Loop
import VerifiedGarbage.Proof.Weierstrass.Env

/-!
# Hamburg's signed comb with XYZZ additions on PPC64LE

`TCombCfg.combZ` (`Impl/Weierstrass/PPC64LE/TCombHZ.lean`), on the ladder's
layout (`LayoutI`), over the bits of `B` at `hb`: the entries as
`hentryE_ok` gives them (`[hDig B w st c i]P`, affine, in `Q`), the ladder's
`R` and its `t5` XYZZ coordinates (`InvZ`), each entry added by the mixed
addition and each round but the first starting with a doubling, both
inlined into `D` and `Q.z` and copied back (`formZ_gen`). The mixed addition
needs `R` other than `O` and other than the entry: where the sums before and
after it differ modulo the order `n` of `P` from zero and each other
(`zmul_dvd`), which the caller proves for the scalars it cares about, those
where `g` holds (`HSafeZ`). The invariant (`HInvZ`) holds the point only
where `g` does; `combZ_ok` gives `R, t5` XYZZ coordinates of `[hHi 0]P`
there, and `outZ_ok` projective ones (`outOpsZ`).
-/

-- separate module: the XYZZ comb, generic over the curve and the comb, which each curve's generator imports

@[expose] public section

namespace VG.Proof.Weierstrass.PPC64LE.TCombZ

open VG VG.PPC64LE VG.Impl.Weierstrass VG.Impl.Weierstrass.PPC64LE VG.Impl.Weierstrass.PPC64LE.Point
open VG.Proof.Mont VG.Proof.Mont.PPC64LE VG.Proof.Weierstrass VG.Proof.Weierstrass.PPC64LE
  VG.Proof.Weierstrass.PPC64LE.Point VG.Proof.Weierstrass.PPC64LE.Mont VG.Proof.Weierstrass.PPC64LE.TComb
  VG.Proof.Weierstrass.PPC64LE.TCombH VG.Proof.Weierstrass.PPC64LE.TCombHI
open VG.Impl.Weierstrass.PPC64LE.Mont (own)
open VG.Proof.Weierstrass.Window5 (zmul_dvd zmul_zero' ne_inf_of_dbl)
open Spec.Weierstrass

/-! ## The configuration -/

/-- The side conditions of the XYZZ comb: the entries' (`HConfigE`), zero's
slot (which the formulas read for `a` and `3b`) apart from the ladder's, and
the formulas' slots apart from what they write. -/
structure HConfigZ (K : TCombCfg) (C : Curve) (P : Point C) (tbl : List (List (Nat × Nat))) (st hb : Nat) :
    Prop where
  e : HConfigE K C P tbl st hb
  zSl : ∀ x ∈ ladSlots K.L, K.zero + 8 * K.L.M.n ≤ x ∨ x + 8 * K.L.M.n ≤ K.zero
  zMo : K.zero + 8 * K.L.M.n ≤ K.L.M.mo ∨ K.L.M.mo + 8 * K.L.M.n ≤ K.zero
  zTmp : K.zero + 8 * K.L.M.n ≤ K.L.M.tmp ∨ K.L.M.tmp + 8 * K.L.M.n ≤ K.zero
  apE : RcbApart K.SZ K.L.R K.EZ K.L.D
  apA : RcbApart K.SZ K.L.R K.AZ K.L.D
  t5Q : K.L.S.t5 ∉ [K.Q.x, K.Q.y, K.Q.z]
  t5R : K.L.S.t5 ∉ [K.L.R.x, K.L.R.y, K.L.R.z]
  t5D : K.L.S.t5 ∉ [K.L.D.x, K.L.D.y, K.L.D.z]

variable {K : TCombCfg} {C : Curve} {P : Point C} {tbl : List (List (Nat × Nat))} {st hb : Nat}

/-- The slots the formulas use: zero's and the ladder's. -/
def SlZ (K : TCombCfg) (x : Nat) : Prop := x = K.zero ∨ x ∈ ladSlots K.L

theorem HConfigZ.lay (h : HConfigZ K C P tbl st hb) : Lay K.L.M (own K.L.M.n) (SlZ K) :=
  lay_cons h.e.layout.lad.lay.lay h.e.layout.zeroLe h.zSl h.zMo h.zTmp

theorem t5_slot (K : TCombCfg) : K.L.S.t5 ∈ ladSlots K.L := by simp [ladSlots, rcbW]

theorem t5_ws (K : TCombCfg) : K.L.S.t5 ∈ ladWs K.L := by simp [ladWs, rcbW]

theorem R_slot (K : TCombCfg) : ∀ x ∈ [K.L.R.x, K.L.R.y, K.L.R.z], x ∈ ladSlots K.L := by
  intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl <;> simp [ladSlots]

theorem D_slot (K : TCombCfg) : ∀ x ∈ [K.L.D.x, K.L.D.y, K.L.D.z], x ∈ ladSlots K.L := by
  intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl <;> simp [ladSlots, rcbW]

theorem Qz_slot (h : LayoutI K) : K.Q.z ∈ ladSlots K.L ∧ K.Q.z ∈ ladWs K.L := by
  rw [h.qT]; exact ⟨by simp [ladSlots], by simp [ladWs, rcbW]⟩

theorem Q_slot (h : LayoutI K) : ∀ x ∈ [K.Q.x, K.Q.y, K.Q.z], x ∈ ladSlots K.L := by
  rw [h.qT]; intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl <;> simp [ladSlots]

/-- What the formulas write: the ladder's slots it writes. -/
theorem rcbWZ_ws (h : LayoutI K) : ∀ x ∈ rcbW K.SZ K.L.D, x ∈ ladWs K.L := by
  intro x hx
  simp only [rcbW, TCombCfg.SZ, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact (Qz_slot h).2 | simp [ladWs, rcbW]

/-! ## The formulas -/

/-- A formula on numbered slots (`NumOk`) that also writes slot `5`,
renamed to `D = R + q` and `Q.z` (`SZ`), then `R = D` and `t5 = Q.z`
(`copyZ`): `R, t5` hold what the numbered formula computes at `6, 7, 8, 5`. -/
theorem formZ_gen (h : HConfigZ K C P tbl st hb) {N : List FOp} (hN : NumOk N) (h5 : 5 ∈ N.map FOp.out)
    {q : Pt} (hA : RcbApart K.SZ K.L.R q K.L.D) (hq : ∀ x ∈ [q.x, q.y, q.z], x ∈ ladSlots K.L)
    {s : State} {base : Addr} (hw : WsReg s base)
    (hlt : ∀ x ∈ rcbR K.SZ K.L.R q, wordsVal s.mem base x K.L.M.n < C.p) :
    WP isa (.seq (fprog K.F (ofN N K.SZ K.L.R q K.L.D)) (.block K.copyZ)) s fun t =>
      Rk fnClob s t ∧ Unch base (ladWx K.L) s.mem t.mem ∧
      (∀ x ∈ [K.L.R.x, K.L.R.y, K.L.R.z, K.L.S.t5], wordsVal t.mem base x K.L.M.n < C.p) ∧
      (tmv C K.L.M.n base t K.L.R.x, tmv C K.L.M.n base t K.L.R.y, tmv C K.L.M.n base t K.L.R.z,
          tmv C K.L.M.n base t K.L.S.t5) =
        (runOps N (fun y => tmv C K.L.M.n base s (rcbσ K.SZ K.L.R q K.L.D y)) 6,
          runOps N (fun y => tmv C K.L.M.n base s (rcbσ K.SZ K.L.R q K.L.D y)) 7,
          runOps N (fun y => tmv C K.L.M.n base s (rcbσ K.SZ K.L.R q K.L.D y)) 8,
          runOps N (fun y => tmv C K.L.M.n base s (rcbσ K.SZ K.L.R q K.L.D y)) 5) := by
  obtain hL := h.e.layout.lad
  obtain hp0 : 0 < C.p := Nat.pos_of_ne_zero (NeZero.ne C.p)
  obtain hSl : ∀ x ∈ rcbW K.SZ K.L.D ++ rcbR K.SZ K.L.R q, SlZ K x := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact .inr (ladWs_slots K.L x (rcbWZ_ws h.e.layout x hx))
    · simp only [rcbR, TCombCfg.SZ, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | hx
      · exact .inl rfl
      · exact .inl rfl
      · exact .inr (R_slot K _ (by simp))
      · exact .inr (R_slot K _ (by simp))
      · exact .inr (R_slot K _ (by simp))
      · exact .inr (hq x (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega_using [hx]))
  obtain hM : ModOk K.F.k K.F.m := by rw [h.e.fieldK, h.e.fieldM]; exact h.e.modulus
  rcases hK : K.F with ⟨c, w, m', k', d⟩
  obtain ek : k' = K.L.M.n := by have := h.e.fieldK; rw [hK] at this; exact this
  obtain em : m' = C.p := by have := h.e.fieldM; rw [hK] at this; exact this
  rw [hK] at hM
  subst ek em
  obtain I₀ : Inv K.L.M.n base C.p (SlZ K) (rcbR K.SZ K.L.R q) (tmv C K.L.M.n base s) s :=
    ⟨hw, fun x hx => hSl x (List.mem_append_right _ hx), hlt, fun _ _ => rfl⟩
  refine WP.seq (WP.mono (fprog_ok (S := ⟨c, w, C.p, K.L.M.n, d⟩) hM rfl h.lay h.e.unit _ I₀
    (fun op hop x hx => hSl x (ofN_slots op hop x hx)) (ofN_readsOk hN _ _ _ _)) fun s₂ ⟨k₂', I₂⟩ => ?_)
  obtain k₂ : KeepR K.L.M.n (fun x => x) base (rcbW K.SZ K.L.D) s s₂ := k₂'.mono fun w hw => by
    obtain ⟨op, hop, rfl⟩ := List.mem_map.mp hw
    exact ofN_out hN op hop
  obtain hout : ∀ x ∈ [K.L.D.x, K.L.D.y, K.L.D.z, K.Q.z],
      x ∈ validAfter (ofN N K.SZ K.L.R q K.L.D) (rcbR K.SZ K.L.R q) := by
    intro x hx
    rw [mem_validAfter]
    refine .inr ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact ofN_out_mem hN (by simp)
    · exact ofN_out_mem hN (by simp)
    · exact ofN_out_mem hN (by simp)
    · obtain ⟨op, hop, h'⟩ := List.mem_map.mp h5
      rw [ofN, List.map_map]
      exact List.mem_map.mpr ⟨op, hop, by rw [Function.comp_apply, FOp.out_rename, h']; rfl⟩
  have hn := hw.nowrap
  obtain ho := own_add K.L.M.n (by have := hL.lay.lay.le _ (R_slot K K.L.R.x (by simp)); omega_using [this])
  obtain al : ∀ x, x ∈ ladSlots K.L → x % 4 = 0 := hL.al
  obtain le : ∀ x, x ∈ ladSlots K.L → x + 8 * K.L.M.n ≤ 8192 := fun x hx => by
    have := hL.lay.lay.le x hx; omega_using [this, ho]
  obtain ap : ∀ x y, x ∈ ladSlots K.L → y ∈ ladSlots K.L → x ≠ y → x + 8 * K.L.M.n ≤ y ∨ y + 8 * K.L.M.n ≤ x :=
    fun x y hx hy hxy => hL.lay.lay.apart x y hx hy hxy
  obtain ⟨rxy, rxz, ryz⟩ := hL.lay.rne
  obtain rD : ∀ d ∈ [K.L.R.x, K.L.R.y, K.L.R.z], ∀ e ∈ [K.L.D.x, K.L.D.y, K.L.D.z],
      d + 8 * K.L.M.n ≤ e ∨ e + 8 * K.L.M.n ≤ d :=
    fun d hd e he => ap d e (R_slot K d hd) (D_slot K e he) fun h' => hL.lay.rdt d hd (by
      subst h'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he ⊢
      rcases he with h | h | h <;> simp [h])
  obtain hR3 : ∀ x ∈ [K.L.R.x, K.L.R.y, K.L.R.z], x ∈ ladSlots K.L := R_slot K
  obtain hD3 : ∀ x ∈ [K.L.D.x, K.L.D.y, K.L.D.z], x ∈ ladSlots K.L := D_slot K
  obtain pts := ladPts_slots K.L
  unfold TCombCfg.copyZ
  rw [WP.block_append_iff]
  refine WP.mono_syms (copyPt_ok I₂.ws.ws I₂.ws.at3 (n := K.L.M.n) (o := K.L.R) (a := K.L.D)
    (fun d hd => al d (pts d (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd ⊢
      rcases hd with h | h | h | h | h | h <;> simp [h])))
    (fun d hd => le d (pts d (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd ⊢
      rcases hd with h | h | h | h | h | h <;> simp [h])))
    ⟨ap _ _ (hR3 _ (by simp)) (hR3 _ (by simp)) rxy, ap _ _ (hR3 _ (by simp)) (hR3 _ (by simp)) rxz,
      ap _ _ (hR3 _ (by simp)) (hR3 _ (by simp)) ryz⟩ rD)
    fun s₃ ⟨ex, ey, ez, k₃, o₃⟩ _ => ?_
  obtain ⟨qzS, -⟩ := Qz_slot h.e.layout
  obtain t5S := t5_slot K
  have U₃ : Unch base [(K.L.R.x, 8 * K.L.M.n), (K.L.R.y, 8 * K.L.M.n), (K.L.R.z, 8 * K.L.M.n)] s₂.mem s₃.mem := o₃
  obtain qz₃ : wordsVal s₃.mem base K.Q.z K.L.M.n = wordsVal s₂.mem base K.Q.z K.L.M.n := by
    obtain qR : ∀ x ∈ [K.L.R.x, K.L.R.y, K.L.R.z], x ≠ K.Q.z := fun x hx e =>
      hL.lay.rdt x hx (by rw [e, h.e.layout.qT]; simp)
    refine U₃.wordsVal ?_ (by have := le _ qzS; omega_using [this])
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨ap _ _ qzS (hR3 _ (by simp)) fun e => qR _ (by simp) e.symm,
      ap _ _ qzS (hR3 _ (by simp)) fun e => qR _ (by simp) e.symm,
      ap _ _ qzS (hR3 _ (by simp)) fun e => qR _ (by simp) e.symm⟩
  refine WP.mono (copy_ok K.L.M.n (k₃.ws I₂.ws.ws) (k₃.at I₂.ws.at3) (o := K.L.S.t5) (a := K.Q.z)
    (al _ t5S) (al _ qzS) (le _ t5S) (le _ qzS)
    (by rcases ap _ _ t5S qzS (fun e => h.t5Q (by rw [e]; simp)) with e | e
        · exact .inl (by omega_using [e])
        · exact .inr e)) fun t ⟨e5, k₄, o₄⟩ => ?_
  obtain t5R : ∀ x ∈ [K.L.R.x, K.L.R.y, K.L.R.z], wordsVal t.mem base x K.L.M.n = wordsVal s₃.mem base x K.L.M.n :=
    fun x hx => o₄.wordsVal (ap _ _ (hR3 x hx) t5S (fun e => h.t5R (e ▸ hx)))
      (by have := le _ (hR3 x hx); omega_using [this])
  obtain sub : ∀ r ∈ [Reg.r4], r ∈ fnClob := by decide
  refine ⟨⟨fun r hr => ?_, by rw [k₄.rd, k₃.rd, k₂.rd], by rw [k₄.wr, k₃.wr, k₂.wr], by rw [k₄.sp, k₃.sp, k₂.sp]⟩,
    ?_, ?_, ?_⟩
  · rw [k₄.gpr r (fun h' => hr (sub r h')), k₃.gpr r (fun h' => hr (sub r h')), k₂.gpr r hr]
  · refine ((keep_unch k₂ (rcbWZ_ws h.e.layout)).trans (U₃.trans o₄.unch)).cover fun w hw => ?_
    rcases List.mem_append.mp hw with hw | hw
    · exact ⟨w, hw, Nat.le_refl _, Nat.le_refl _⟩
    · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with (rfl | rfl | rfl) | rfl
      · exact ⟨_, mem_ladWx (by mem_list), Nat.le_refl _, Nat.le_refl _⟩
      · exact ⟨_, mem_ladWx (by mem_list), Nat.le_refl _, Nat.le_refl _⟩
      · exact ⟨_, mem_ladWx (by mem_list), Nat.le_refl _, Nat.le_refl _⟩
      · exact ⟨_, mem_ladWx (t5_ws K), Nat.le_refl _, Nat.le_refl _⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    rw [t5R _ (by simp), t5R _ (by simp), t5R _ (by simp), ex, ey, ez, e5, qz₃]
    exact ⟨I₂.lt _ (hout _ (by simp)), I₂.lt _ (hout _ (by simp)), I₂.lt _ (hout _ (by simp)),
      I₂.lt _ (hout _ (by simp))⟩
  · show (toM _ _ _, toM _ _ _, toM _ _ _, toM _ _ _) = _
    rw [t5R _ (by simp), t5R _ (by simp), t5R _ (by simp), ex, ey, ez, e5, qz₃,
      I₂.val _ (hout _ (by simp)), I₂.val _ (hout _ (by simp)), I₂.val _ (hout _ (by simp)),
      I₂.val _ (hout _ (by simp))]
    exact congr (congrArg Prod.mk (ofN_run hN hA _ 6)) (congr (congrArg Prod.mk (ofN_run hN hA _ 7))
      (congr (congrArg Prod.mk (ofN_run hN hA _ 8)) (ofN_run hN hA _ 5)))

/-! ## The rounds -/

/-- The comb's invariant: `R` and `t5` XYZZ coordinates of `[z]P` where `g`
holds, `r31 = j`, the inputs kept, and only `powClob` and the ladder's writes
changed since `s₀`. -/
structure HInvZ (K : TCombCfg) (C : Curve) (P : Point C) (tbl : List (List (Nat × Nat))) (base T : Addr)
    (B hb st : Nat) (s₀ : State) (g : Prop) (z : Int) (j : Nat) (s : State) : Prop where
  inp : HCurveInputsE K C tbl base T B hb st s
  lt : ∀ x ∈ [K.L.R.x, K.L.R.y, K.L.R.z, K.L.S.t5], wordsVal s.mem base x K.L.M.n < C.p
  rep : g → InvZ C (tmv C K.L.M.n base s K.L.R.x) (tmv C K.L.M.n base s K.L.R.y)
    (tmv C K.L.M.n base s K.L.R.z) (tmv C K.L.M.n base s K.L.S.t5) (zmul z P)
  r31 : s.gpr .r31 = BitVec.ofNat 64 j
  keep : Rk powClob s₀ s
  unch : Unch base (ladWx K.L) s₀.mem s.mem

/-- A state with the memory of the invariant's, the registers but `rs`
(not `r3`) kept: the invariant, with `r31 = j'`. -/
theorem HInvZ.of_mem (h : HConfigZ K C P tbl st hb) {s₀ s u : State} {base T : Addr} {B j j' : Nat} {z : Int}
    {g : Prop} {rs : List Reg} (I : HInvZ K C P tbl base T B hb st s₀ g z j s)
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 8192⟩)
    (ku : Rk rs s u) (r3 : Reg.r3 ∉ rs) (hrs : ∀ r ∈ rs, r ∈ powClob) (mu : u.mem = s.mem) (syu : u.syms = s.syms)
    (gu : u.gpr .r31 = BitVec.ofNat 64 j') : HInvZ K C P tbl base T B hb st s₀ g z j' u := by
  have e : ∀ x, tmv C K.L.M.n base u x = tmv C K.L.M.n base s x := fun x => by
    show toM _ _ _ = toM _ _ _; rw [mu]
  refine ⟨h.e.keep I.inp hd ku r3 (by rw [mu]; exact Unch.refl _ _ _) syu, fun x hx => by rw [mu]; exact I.lt x hx,
    fun hg => by rw [e, e, e, e]; exact I.rep hg, gu, I.keep.trans (ku.mono hrs), by rw [mu]; exact I.unch⟩

/-- `t5` is apart from what the entry writes. -/
theorem t5_entryW (h : HConfigZ K C P tbl st hb) :
    ∀ w ∈ entryW K, K.L.S.t5 + 8 * K.L.M.n ≤ w.1 ∨ w.1 + w.2 ≤ K.L.S.t5 := by
  obtain hL := h.e.layout.lad
  obtain ⟨hown, -, hqy, hqz, -⟩ := h.e.layout.nums
  obtain t5S := t5_slot K
  obtain t5le := hL.lay.lay.le _ t5S
  obtain qS := Q_slot h.e.layout
  obtain ap : ∀ y ∈ [K.Q.x, K.Q.y, K.Q.z, K.L.D.x], K.L.S.t5 + 8 * K.L.M.n ≤ y ∨ y + 8 * K.L.M.n ≤ K.L.S.t5 := by
    intro y hy
    refine hL.lay.lay.apart _ _ t5S ?_ fun e => ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · exact qS _ (by simp)
      · exact qS _ (by simp)
      · exact qS _ (by simp)
      · exact D_slot K _ (by simp)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · exact h.t5Q (by rw [e]; simp)
      · exact h.t5Q (by rw [e]; simp)
      · exact h.t5Q (by rw [e]; simp)
      · exact h.t5D (by rw [e]; simp)
  intro w hw
  simp only [entryW, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with ((rfl | rfl) | rfl) | rfl | rfl | rfl
  · rw [h.e.layout.negD]; exact ap _ (by simp)
  · exact .inl (by dsimp only; omega_using [t5le])
  · exact ap _ (by simp)
  · exact ap _ (by simp)
  · rw [← hqy]; exact ap _ (by simp)
  · rw [← hqz]; exact ap _ (by simp)

/-! ## The rounds, one loop

`combZ` runs its rounds as one loop over `r30`, the round plus one, from `st` down: each round
doubles `R` but the first (`r30 = st`), then runs its `J` combs from the last down (`stepZ`),
each loading its entry into `R` if it is the first of the first round, else adding it. The
invariant states `r30` through its reference state, `s₀` with `r30` written (`at30`): the
registers but `powClob` are those of `at30 s₀ (i + 1)` in round `i`. -/

theorem HConfigZ.st15 (h : HConfigZ K C P tbl st hb) : st < 2 ^ 15 := by
  have a := h.e.ws15
  have b := h.e.w2
  have c : st ≤ K.w * st := Nat.le_mul_of_pos_left st (by omega_using [b])
  omega_using [a, c]

/-- `s₀` with `r30 = r`. -/
abbrev at30 (s₀ : State) (r : Nat) : State := s₀.write .r30 (BitVec.ofNat 64 r)

theorem at30_r30 {s₀ s : State} {r : Nat} (k : Rk powClob (at30 s₀ r) s) : s.gpr .r30 = BitVec.ofNat 64 r := by
  rw [k.g (by decide)]; simp only [write_gpr, ite_true]

/-- `r30 = b`, from the state of `at30 s₀ a`. -/
theorem at30_write {s₀ s : State} {a b : Nat} (k : Rk powClob (at30 s₀ a) s) :
    Rk powClob (at30 s₀ b) (s.write .r30 (BitVec.ofNat 64 b)) :=
  ⟨fun r hr => by
    by_cases e : r = .r30
    · subst e; simp only [write_gpr, ite_true]
    · rw [write_gpr, k.gpr r hr]; simp only [write_gpr, e, ↓reduceIte], k.rd, k.wr, k.sp⟩

theorem at30_final {s₀ s : State} {r : Nat} (k : Rk powClob (at30 s₀ r) s) : Rk (.r30 :: powClob) s₀ s :=
  ⟨fun q hq => by
    obtain e : q ≠ .r30 := fun e => hq (by rw [e]; exact List.mem_cons_self ..)
    rw [k.gpr q (fun h => hq (List.mem_cons_of_mem _ h))]; simp only [write_gpr, e, ↓reduceIte], k.rd, k.wr, k.sp⟩

/-- The comb's state before its first entry: the inputs kept, and only `powClob` and the
ladder's writes changed since `s₀`. -/
structure HInvZ0 (K : TCombCfg) (C : Curve) (tbl : List (List (Nat × Nat))) (base T : Addr) (B hb st : Nat)
    (s₀ s : State) : Prop where
  inp : HCurveInputsE K C tbl base T B hb st s
  keep : Rk powClob s₀ s
  unch : Unch base (ladWx K.L) s₀.mem s.mem

theorem HInvZ0.of_mem (h : HConfigZ K C P tbl st hb) {s₀ s u : State} {base T : Addr} {B : Nat} {rs : List Reg}
    (I : HInvZ0 K C tbl base T B hb st s₀ s)
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 8192⟩)
    (ku : Rk rs s u) (r3 : Reg.r3 ∉ rs) (hrs : ∀ r ∈ rs, r ∈ powClob) (mu : u.mem = s.mem)
    (syu : u.syms = s.syms) : HInvZ0 K C tbl base T B hb st s₀ u :=
  ⟨h.e.keep I.inp hd ku r3 (by rw [mu]; exact Unch.refl _ _ _) syu, I.keep.trans (ku.mono hrs),
    by rw [mu]; exact I.unch⟩

theorem HInvZ0.r30 (h : HConfigZ K C P tbl st hb) {s₀ s : State} {base T : Addr} {B a b : Nat}
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 8192⟩)
    (I : HInvZ0 K C tbl base T B hb st (at30 s₀ a) s) :
    HInvZ0 K C tbl base T B hb st (at30 s₀ b) (s.write .r30 (BitVec.ofNat 64 b)) :=
  ⟨h.e.keep I.inp hd ((Kp.write s (BitVec.ofNat 64 b) (rs := [.r30]) (by decide)).rk (rs' := [.r30]))
    (by decide) (Unch.refl _ _ _) rfl, at30_write I.keep, I.unch⟩

theorem HInvZ.r30 (h : HConfigZ K C P tbl st hb) {s₀ s : State} {base T : Addr} {B j a b : Nat} {z : Int}
    {g : Prop} (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 8192⟩)
    (I : HInvZ K C P tbl base T B hb st (at30 s₀ a) g z j s) :
    HInvZ K C P tbl base T B hb st (at30 s₀ b) g z j (s.write .r30 (BitVec.ofNat 64 b)) :=
  ⟨h.e.keep I.inp hd ((Kp.write s (BitVec.ofNat 64 b) (rs := [.r30]) (by decide)).rk (rs' := [.r30]))
    (by decide) (Unch.refl _ _ _) rfl, I.lt, I.rep, by simp only [write_gpr, reduceCtorEq, ↓reduceIte]; exact I.r31,
    at30_write I.keep, I.unch⟩

private theorem ofNat_sub_zero_iff {c v : Nat} (hc : c < 2 ^ 64) (hv : v < 2 ^ 64) :
    BitVec.ofNat 64 c - BitVec.ofNat 64 v = 0#64 ↔ c = v := by
  constructor
  · intro e
    have e' : BitVec.ofNat 64 c = BitVec.ofNat 64 v := by
      have := congrArg (· + BitVec.ofNat 64 v) e
      simpa only [BitVec.sub_add_cancel, BitVec.zero_add] using this
    have := congrArg BitVec.toNat e'
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hv] at this
  · rintro rfl; exact BitVec.sub_self _

theorem eval_zero_sub1 {s : State} {r : Reg} {c v : Nat} (h : s.gpr r = BitVec.ofNat 64 c - BitVec.ofNat 64 v)
    (hc : c < 2 ^ 64) (hv : v < 2 ^ 64) : isa.eval (.zero .d r) s = some (decide (c = v)) := by
  simp only [eval, State.read, Size.bits, BitVec.setWidth_eq, h, Option.some.injEq]
  by_cases e : c = v
  · rw [decide_eq_true e, (ofNat_sub_zero_iff hc hv).mpr e]; rfl
  · rw [decide_eq_false e]
    exact beq_eq_false_iff_ne.mpr fun e' => e ((ofNat_sub_zero_iff hc hv).mp e')

theorem eval_zero_or {s : State} {a b c d : Nat}
    (h : s.gpr .r6 = (BitVec.ofNat 64 a - BitVec.ofNat 64 b) ||| (BitVec.ofNat 64 c - BitVec.ofNat 64 d))
    (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hc : c < 2 ^ 64) (hd : d < 2 ^ 64) :
    isa.eval (.zero .d .r6) s = some (decide (a = b ∧ c = d)) := by
  simp only [eval, State.read, Size.bits, BitVec.setWidth_eq, h, Option.some.injEq]
  by_cases e : a = b ∧ c = d
  · rw [decide_eq_true e, (ofNat_sub_zero_iff ha hb).mpr e.1, (ofNat_sub_zero_iff hc hd).mpr e.2]; rfl
  · rw [decide_eq_false e]
    exact beq_eq_false_iff_ne.mpr fun e' => e (by
      obtain ⟨e1, e2⟩ := BitVec.or_eq_zero_iff.mp e'
      exact ⟨(ofNat_sub_zero_iff ha hb).mp e1, (ofNat_sub_zero_iff hc hd).mp e2⟩)

/-- `r6 = (r30 - st) | (r31 - J')`: zero at the first comb of the first round. -/
theorem firstIs_ok {s : State} {st J a c : Nat} (hst : st ≤ 2 ^ 15) (hJ : J ≤ 2 ^ 15)
    (g30 : s.gpr .r30 = BitVec.ofNat 64 a) (g31 : s.gpr .r31 = BitVec.ofNat 64 c) :
    WP isa (.block [.subi .r6 .r30 st, .subi .r7 .r31 J, .logic .or .r6 .r6 .r7]) s fun t =>
      t.gpr .r6 = (BitVec.ofNat 64 a - BitVec.ofNat 64 st) ||| (BitVec.ofNat 64 c - BitVec.ofNat 64 J) ∧
      Kp [.r6, .r7] s t ∧ t.mem = s.mem ∧ t.syms = s.syms := by
  refine wp_step (exec_subi (by decide) hst) ?_
  refine wp_step (exec_subi (by decide) hJ) ?_
  refine wp_step exec_logic (WP.block_nil ⟨?_, ?_, rfl, rfl⟩)
  · simp only [write_gpr, ite_true, reduceCtorEq, ite_false, g30, g31]
  · exact ((Kp.write _ _ (by decide)).trans (Kp.write _ _ (by decide))).trans (Kp.write _ _ (by decide))

/-- The first entry of the comb loaded: `R` the entry `[z]P` in `Q` (affine) and `t5 = Q.z = 1`,
from `w`, the state after the entry (from `u`). -/
theorem stepZ_load (h : HConfigZ K C P tbl st hb) {s₀ u w : State} {base T : Addr} {B j : Nat} {z : Int}
    {g : Prop} (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 8192⟩)
    (iu : HCurveInputsE K C tbl base T B hb st u) (keep : Rk powClob s₀ u)
    (unch : Unch base (ladWx K.L) s₀.mem u.mem) (kv : Rk fnClob u w) (ov : Unch base (ladWx K.L) u.mem w.mem)
    (lv : ∀ x ∈ [K.Q.x, K.Q.y, K.Q.z], wordsVal w.mem base x K.L.M.n < C.p)
    (pv : Rep C (tmv C K.L.M.n base w K.Q.x) (tmv C K.L.M.n base w K.Q.y) (tmv C K.L.M.n base w K.Q.z)
      (zmul z P)) (zv : tmv C K.L.M.n base w K.Q.z = 1) (syv : w.syms = u.syms)
    (gw : w.gpr .r31 = BitVec.ofNat 64 j) :
    WP isa (.block (copyPt K.L.M.n K.L.R K.Q ++ copy K.L.M.n K.L.S.t5 K.Q.z)) w
      (HInvZ K C P tbl base T B hb st s₀ g z j) := by
  obtain wv := iu.wsr.of_rk kv
  obtain hL := h.e.layout.lad
  obtain ⟨al, le, rxy, rxz, ryz, -, -, -, rq⟩ := h.e.layout.rq
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at al le
  obtain ⟨qx4, qy4, qz4, rx4, ry4, rz4⟩ := al
  have nowrap := wv.nowrap
  obtain ho := own_add K.L.M.n (by have := hL.lay.lay.le _ (R_slot K K.L.R.x (by simp)); omega_using [this])
  obtain al' : ∀ x, x ∈ ladSlots K.L → x % 4 = 0 := hL.al
  obtain le' : ∀ x, x ∈ ladSlots K.L → x + 8 * K.L.M.n ≤ 8192 := fun x hx => by
    have := hL.lay.lay.le x hx; omega_using [this, ho]
  obtain ap : ∀ x y, x ∈ ladSlots K.L → y ∈ ladSlots K.L → x ≠ y → x + 8 * K.L.M.n ≤ y ∨ y + 8 * K.L.M.n ≤ x :=
    fun x y hx hy hxy => hL.lay.lay.apart x y hx hy hxy
  obtain hR3 : ∀ x ∈ [K.L.R.x, K.L.R.y, K.L.R.z], x ∈ ladSlots K.L := R_slot K
  obtain t5S := t5_slot K
  obtain ⟨qzS, -⟩ := Qz_slot h.e.layout
  rw [WP.block_append_iff]
  refine WP.mono_syms (copyPt_ok wv.ws wv.at3 (n := K.L.M.n) (o := K.L.R) (a := K.Q)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨rx4, ry4, rz4, qx4, qy4, qz4⟩)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨le.2.2.2.1, le.2.2.2.2.1, le.2.2.2.2.2, le.1, le.2.1, le.2.2.1⟩)
    ⟨rxy, rxz, ryz⟩ rq)
    fun x ⟨wx, wy, wz, kw, outs⟩ syw => ?_
  have Uw : Unch base [(K.L.R.x, 8 * K.L.M.n), (K.L.R.y, 8 * K.L.M.n), (K.L.R.z, 8 * K.L.M.n)] w.mem x.mem := outs
  obtain qzw : wordsVal x.mem base K.Q.z K.L.M.n = wordsVal w.mem base K.Q.z K.L.M.n := by
    refine Uw.wordsVal ?_ (by have := le' _ qzS; omega_using [this])
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨(rq _ (by simp) _ (by simp)).symm, (rq _ (by simp) _ (by simp)).symm,
      (rq _ (by simp) _ (by simp)).symm⟩
  refine WP.mono_syms (copy_ok K.L.M.n (kw.ws wv.ws) (kw.at wv.at3) (o := K.L.S.t5) (a := K.Q.z)
    (al' _ t5S) (al' _ qzS) (le' _ t5S) (le' _ qzS)
    (by rcases ap _ _ t5S qzS (fun e => h.t5Q (by rw [e]; simp)) with e | e
        · exact .inl (by omega_using [e])
        · exact .inr e)) fun t ⟨e5, k₄, o₄⟩ syt => ?_
  obtain t5R : ∀ y ∈ [K.L.R.x, K.L.R.y, K.L.R.z], wordsVal t.mem base y K.L.M.n = wordsVal x.mem base y K.L.M.n :=
    fun y hy => o₄.wordsVal (ap _ _ (hR3 y hy) t5S (fun e => h.t5R (e ▸ hy)))
      (by have := le' _ (hR3 y hy); omega_using [this])
  obtain kut : Rk fnClob u t := kv.trans ((kw.rk (by decide)).trans (k₄.rk (by decide)))
  obtain unchL : Unch base (ladWx K.L) u.mem t.mem := (ov.trans (Uw.trans o₄.unch)).cover fun w hw => by
    rcases List.mem_append.mp hw with hw | hw
    · exact ⟨w, hw, Nat.le_refl _, Nat.le_refl _⟩
    · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with (rfl | rfl | rfl) | rfl
      · exact ⟨_, mem_ladWx (by mem_list), Nat.le_refl _, Nat.le_refl _⟩
      · exact ⟨_, mem_ladWx (by mem_list), Nat.le_refl _, Nat.le_refl _⟩
      · exact ⟨_, mem_ladWx (by mem_list), Nat.le_refl _, Nat.le_refl _⟩
      · exact ⟨_, mem_ladWx (t5_ws K), Nat.le_refl _, Nat.le_refl _⟩
  obtain e : ∀ {x' y : Nat}, wordsVal t.mem base x' K.L.M.n = wordsVal w.mem base y K.L.M.n →
      tmv C K.L.M.n base t x' = tmv C K.L.M.n base w y := fun h => by show toM _ _ _ = toM _ _ _; rw [h]
  refine ⟨h.e.keep iu hd kut (by decide) unchL (by rw [syt, syw, syv]), ?_, fun _ => ?_, ?_,
    keep.trans (kut.mono (by decide)), (unch.trans unchL).cover fun w hw' => ⟨w, by
      simpa only [List.mem_append, or_self] using hw', Nat.le_refl _, Nat.le_refl _⟩⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    rw [t5R _ (by simp), t5R _ (by simp), t5R _ (by simp), wx, wy, wz, e5, qzw]
    exact ⟨lv _ (by simp), lv _ (by simp), lv _ (by simp), lv _ (by simp)⟩
  · rw [e (by rw [t5R _ (by simp), wx]), e (by rw [t5R _ (by simp), wy]), e (by rw [t5R _ (by simp), wz]),
      e (by rw [e5, qzw]), zv]
    rw [zv] at pv
    exact InvZ.of_rep1 pv
  · rw [k₄.g, kw.g]; exact gw

/-- An entry `[d]P` (in `Q`, from `u` to `w`) added to `R` by the mixed addition, where `g`
holds the sum before it neither `O` nor the entry. -/
theorem stepZ_add (h : HConfigZ K C P tbl st hb) (hC : Law C) (hM3 : AM3 C) (hO : HSafe C 0 0 0)
    {s₀ u w : State} {base T : Addr} {B j : Nat} {z d : Int} {g : Prop}
    (Iu : HInvZ K C P tbl base T B hb st s₀ g z j u)
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 8192⟩)
    (kv : Rk fnClob u w) (ov : Unch base (ladWx K.L) u.mem w.mem)
    (rv : ∀ x ∈ [K.L.R.x, K.L.R.y, K.L.R.z], wordsVal w.mem base x K.L.M.n = wordsVal u.mem base x K.L.M.n)
    (lv : ∀ x ∈ [K.Q.x, K.Q.y, K.Q.z], wordsVal w.mem base x K.L.M.n < C.p)
    (pv : Rep C (tmv C K.L.M.n base w K.Q.x) (tmv C K.L.M.n base w K.Q.y) (tmv C K.L.M.n base w K.Q.z)
      (zmul d P)) (zv : tmv C K.L.M.n base w K.Q.z = 1) (ev : Unch base (entryW K) u.mem w.mem)
    (syv : w.syms = u.syms) (hsafe : g → ¬ (C.n : Int) ∣ z ∧ ¬ (C.n : Int) ∣ (z - d)) :
    WP isa (.seq (fprog K.F (maddZ K.SZ K.L.R K.EZ K.L.D)) (.block K.copyZ)) w
      (HInvZ K C P tbl base T B hb st s₀ g (z + d) j) := by
  apply WP.of_syms
  obtain hp : 0 < C.p := Nat.pos_of_ne_zero (NeZero.ne C.p)
  obtain iv : HCurveInputsE K C tbl base T B hb st w := h.e.keep Iu.inp hd kv (by decide) ov syv
  have nowrap := Iu.inp.wsr.nowrap
  obtain t5v : wordsVal w.mem base K.L.S.t5 K.L.M.n = wordsVal u.mem base K.L.S.t5 K.L.M.n :=
    ev.wordsVal (t5_entryW h) (by
      have a1 := h.e.layout.lad.lay.lay.le _ (t5_slot K); have a2 := own_lt K.L.M.n; omega_using [a1, a2, nowrap])
  obtain hlt : ∀ x ∈ rcbR K.SZ K.L.R K.EZ, wordsVal w.mem base x K.L.M.n < C.p := by
    simp only [rcbR, TCombCfg.SZ, TCombCfg.EZ, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq]
    exact ⟨by rw [iv.zero]; exact hp, by rw [iv.zero]; exact hp,
      by rw [rv K.L.R.x (by simp)]; exact Iu.lt _ (by simp), by rw [rv K.L.R.y (by simp)]; exact Iu.lt _ (by simp),
      by rw [rv K.L.R.z (by simp)]; exact Iu.lt _ (by simp), lv _ (by simp), lv _ (by simp),
      by rw [t5v]; exact Iu.lt _ (by simp)⟩
  obtain hq : ∀ x ∈ [K.EZ.x, K.EZ.y, K.EZ.z], x ∈ ladSlots K.L := by
    intro x hx
    simp only [TCombCfg.EZ, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact Q_slot h.e.layout _ (by simp)
    · exact Q_slot h.e.layout _ (by simp)
    · exact t5_slot K
  rw [maddZ_eq]
  refine WP.mono_syms (formZ_gen h maddZN_ok maddZN_out5 h.apE hq iv.wsr hlt)
    fun t ⟨kt, ot, lt, et⟩ syt syt' => ?_
  refine ⟨h.e.keep iv hd kt (by decide) ot syt, lt, fun hg => ?_, by rw [kt.g, kv.g]; exact Iu.r31,
    Iu.keep.trans ((kv.mono (by decide)).trans (kt.mono (by decide))),
    (Iu.unch.trans (ov.trans ot)).cover fun w hw' => ⟨w, by
      simpa only [List.mem_append, or_self] using hw', Nat.le_refl _, Nat.le_refl _⟩⟩
  obtain ⟨ex, et'⟩ := Prod.mk.inj (et.trans (maddZN_run _))
  obtain ⟨ey, et'⟩ := Prod.mk.inj et'
  obtain ⟨ez, e5'⟩ := Prod.mk.inj et'
  rw [ex, ey, ez, e5']
  obtain ⟨hn0, hne⟩ := hsafe hg
  obtain hP := h.e.hamb.onP
  have hErep := pv
  rw [zv] at hErep
  obtain hQa := Rep.eq_affine hC hErep
  obtain eR : ∀ x ∈ [K.L.R.x, K.L.R.y, K.L.R.z], tmv C K.L.M.n base w x = tmv C K.L.M.n base u x :=
    fun x hx => by show toM _ _ _ = toM _ _ _; rw [rv x hx]
  obtain e5 : tmv C K.L.M.n base w K.L.S.t5 = tmv C K.L.M.n base u K.L.S.t5 := by
    show toM _ _ _ = toM _ _ _; rw [t5v]
  obtain hrepA : InvZ C (tmv C K.L.M.n base w K.L.R.x) (tmv C K.L.M.n base w K.L.R.y)
      (tmv C K.L.M.n base w K.L.R.z) (tmv C K.L.M.n base w K.L.S.t5) (zmul z P) := by
    rw [eR _ (by simp), eR _ (by simp), eR _ (by simp), e5]; exact Iu.rep hg
  obtain hQ0 : zmul z P ≠ .infinity := fun e => hn0 (by
    have := hC.zmul_dvd_half hP h.e.hamb.dbl hO.nG hO.n0 hO.cop (a := z) (b := 0) (by rw [e, zmul_zero'])
    simpa using this)
  obtain hne' : zmul z P ≠ zmul d P := fun e => hne (hC.zmul_dvd_half hP h.e.hamb.dbl hO.nG hO.n0 hO.cop e)
  obtain hon : onCurve C (zmul d P) = true := hC.onCurve_zmul hP _
  rw [hQa] at hon hne'
  obtain hm := InvZ.madd hC hM3 (hC.onCurve_zmul hP z) hon hrepA hQ0 hne'
  rw [← hQa, hC.add_zmul hP] at hm
  exact hm

/-- `R = 2 R`, in XYZZ coordinates where `g` holds. -/
theorem dblZP_ok (h : HConfigZ K C P tbl st hb) (hC : Law C) (hM3 : AM3 C)
    {s₀ s : State} {base T : Addr} {B j : Nat} {z : Int} {g : Prop}
    (I : HInvZ K C P tbl base T B hb st s₀ g z j s)
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 8192⟩) :
    WP isa K.dblZP s fun t => HInvZ K C P tbl base T B hb st s₀ g (2 * z) j t := by
  apply WP.of_syms
  unfold TCombCfg.dblZP
  obtain hp : 0 < C.p := Nat.pos_of_ne_zero (NeZero.ne C.p)
  obtain hq : ∀ x ∈ [K.AZ.x, K.AZ.y, K.AZ.z], x ∈ ladSlots K.L := by
    intro x hx
    simp only [TCombCfg.AZ, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact R_slot K _ (by simp)
    · exact R_slot K _ (by simp)
    · exact t5_slot K
  obtain hlt : ∀ x ∈ rcbR K.SZ K.L.R K.AZ, wordsVal s.mem base x K.L.M.n < C.p := by
    simp only [rcbR, TCombCfg.SZ, TCombCfg.AZ, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq]
    exact ⟨by rw [I.inp.zero]; exact hp, by rw [I.inp.zero]; exact hp, I.lt _ (by simp), I.lt _ (by simp),
      I.lt _ (by simp), I.lt _ (by simp), I.lt _ (by simp), I.lt _ (by simp)⟩
  rw [dblZ_eq]
  refine WP.mono_syms (formZ_gen h dblZN_ok dblZN_out5 h.apA hq I.inp.wsr hlt)
    fun t ⟨kt, ot, lt, et⟩ syt _ => ?_
  refine ⟨h.e.keep I.inp hd kt (by decide) ot syt, lt, fun hg => ?_, by rw [kt.g]; exact I.r31,
    I.keep.trans (kt.mono (by decide)), (I.unch.trans ot).cover fun w hw' => ⟨w, by
      simpa only [List.mem_append, or_self] using hw', Nat.le_refl _, Nat.le_refl _⟩⟩
  obtain ⟨ex, et'⟩ := Prod.mk.inj (et.trans (dblZN_run _))
  obtain ⟨ey, et'⟩ := Prod.mk.inj et'
  obtain ⟨ez, e5⟩ := Prod.mk.inj et'
  rw [ex, ey, ez, e5]
  obtain hP := h.e.hamb.onP
  have hm := InvZ.dbl hC hM3 (hC.onCurve_zmul hP z) (I.rep hg)
  rw [hC.add_zmul hP, ← Int.two_mul] at hm
  exact hm

/-- The invariant of round `i` before comb `j - 1` (`r31 = j`): before the first comb of the first
round (`i + 1 = st`, `j = J`) only the inputs (`HInvZ0`), else `HInvZ` of the sum so far; the
reference state has `r30 = i + 1`. -/
def SInvZ (K : TCombCfg) (C : Curve) (P : Point C) (tbl : List (List (Nat × Nat))) (base T : Addr)
    (B hb st : Nat) (s₀ : State) (g : Prop) (i j : Nat) (s : State) : Prop :=
  (i + 1 = st ∧ j = K.J ∧ HInvZ0 K C tbl base T B hb st (at30 s₀ (i + 1)) s ∧ s.gpr .r31 = BitVec.ofNat 64 j) ∨
  (¬ (i + 1 = st ∧ j = K.J) ∧
    HInvZ K C P tbl base T B hb st (at30 s₀ (i + 1)) g (2 * hHi B K.w st K.J (i + 1) + hPartT B K.w st K.J i j) j s)

/-- Comb `j - 1` of round `i`: its entry loaded to `R` if it is the comb's first, else added to
`R` by the mixed addition, where `g` holds every addition safe (`HSafeZ`). -/
theorem stepZ_ok (h : HConfigZ K C P tbl st hb) (hC : Law C) (hM3 : AM3 C) (hO : HSafe C 0 0 0)
    {s₀ s : State} {base T : Addr} {B i j : Nat} {g : Prop}
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 8192⟩)
    (hsafe : HSafeZ C B K.w st K.J g) (hi : i < st) (hj : 1 ≤ j) (hJ : j ≤ K.J) (hb1 : 1 ≤ hb)
    (I : SInvZ K C P tbl base T B hb st s₀ g i j s) :
    WP isa (K.stepZ hb st) s fun t => SInvZ K C P tbl base T B hb st s₀ g i (j - 1) t := by
  obtain hJ15 := h.e.J15
  obtain hJ2 := h.e.J2
  obtain hst : st < 2 ^ 15 := h.st15
  obtain ⟨inp, keep, g31⟩ : HCurveInputsE K C tbl base T B hb st s ∧
      Rk powClob (at30 s₀ (i + 1)) s ∧ s.gpr .r31 = BitVec.ofNat 64 j := by
    rcases I with ⟨-, -, I, g⟩ | ⟨-, I⟩
    · exact ⟨I.inp, I.keep, g⟩
    · exact ⟨I.inp, I.keep, I.r31⟩
  obtain g30 := at30_r30 keep
  unfold TCombCfg.stepZ
  refine WP.seq (wp_decCounter hj g31 (WP.block_nil ?_))
  generalize hu : s.write .r31 (BitVec.ofNat 64 (j - 1)) = u
  obtain ku : Kp [.r31] s u := by rw [← hu]; exact Kp.write _ _ (by decide)
  obtain gu : u.gpr .r31 = BitVec.ofNat 64 (j - 1) := by rw [← hu]; simp only [write_gpr, ite_true]
  obtain mu : u.mem = s.mem := by rw [← hu]; rfl
  obtain syu : u.syms = s.syms := by rw [← hu]; rfl
  obtain iu : HCurveInputsE K C tbl base T B hb st u :=
    h.e.keep inp hd (ku.rk (rs' := [.r31])) (by decide) (by rw [mu]; exact Unch.refl _ _ _) syu
  obtain g30u : u.gpr .r30 = BitVec.ofNat 64 (i + 1) := by rw [ku.g]; exact g30
  refine WP.seq (WP.mono_syms (hentryER_ok K h.e hC iu hi (by omega_using [hj, hJ]) gu g30u hb1 hd)
    fun v ⟨kv, ov, rv, lv, pv, zv, ev⟩ syv => ?_)
  refine WP.seq (WP.mono (firstIs_ok (st := st) (J := K.J - 1) (a := i + 1) (c := j - 1) (by omega_using [hst]) (by omega_using [hJ15])
    (by rw [kv.g]; exact g30u) (by rw [kv.g]; exact gu)) fun w ⟨r6w, kw, mw, syw⟩ => ?_)
  obtain kuw : Rk fnClob u w := kv.trans (kw.rk (by decide))
  obtain ouw : Unch base (ladWx K.L) u.mem w.mem := by rw [mw]; exact ov
  obtain luw : ∀ x ∈ [K.Q.x, K.Q.y, K.Q.z], wordsVal w.mem base x K.L.M.n < C.p := by rw [mw]; exact lv
  obtain et : ∀ x, tmv C K.L.M.n base w x = tmv C K.L.M.n base v x := fun x => by
    show toM _ _ _ = toM _ _ _; rw [mw]
  obtain puw : Rep C (tmv C K.L.M.n base w K.Q.x) (tmv C K.L.M.n base w K.Q.y) (tmv C K.L.M.n base w K.Q.z)
      (zmul (hDig B K.w st (j - 1) i) P) := by rw [et, et, et]; exact pv
  obtain zuw : tmv C K.L.M.n base w K.Q.z = 1 := by rw [et]; exact zv
  obtain syuw : w.syms = u.syms := by rw [syw, syv]
  obtain gw : w.gpr .r31 = BitVec.ofNat 64 (j - 1) := by rw [kw.g, kv.g]; exact gu
  apply WP.ite (decide (i + 1 = st ∧ j - 1 = K.J - 1))
    (eval_zero_or r6w (by omega_using [hst, hi]) (by omega_using [hst]) (by omega_using [hJ15, hJ])
      (by omega_using [hJ15]))
  · intro hb'
    obtain ⟨e1, e2⟩ := of_decide_eq_true hb'
    obtain ej : j = K.J := by omega_using [e2, hj, hJ, hJ2]
    rcases I with ⟨-, -, I0, -⟩ | ⟨hn, -⟩
    · obtain ez : 2 * hHi B K.w st K.J (i + 1) + hPartT B K.w st K.J i (j - 1) = hDig B K.w st (j - 1) i := by
        rw [e1, hHi_top, hPartT_step hj hJ, ej, hPartT_top]; omega_using []
      refine WP.mono (stepZ_load (g := g) h hd iu (I0.keep.trans (ku.rk (rs' := [.r31]) |>.mono (by decide)))
        (by rw [mu]; exact I0.unch) kuw ouw luw puw zuw syuw gw) fun t It => .inr ⟨fun ⟨_, e⟩ => ?_, ?_⟩
      · omega_using [e, hj, hJ]
      · rw [ez]; exact It
    · exact absurd ⟨e1, ej⟩ hn
  · intro hb'
    obtain hn := of_decide_eq_false hb'
    rcases I with ⟨e1, ej, -, -⟩ | ⟨-, I⟩
    · exact absurd ⟨e1, by omega_using [ej]⟩ hn
    obtain Iu := I.of_mem h hd (ku.rk (rs' := [.r31])) (by decide) (by decide) mu syu gu
    obtain hn' : j < K.J ∨ i + 1 < st := by
      by_cases e : i + 1 = st
      · exact .inl (by
          have : ¬ j - 1 = K.J - 1 := fun e' => hn ⟨e, e'⟩
          omega_using [this, hJ])
      · exact .inr (by omega_using [e, hi])
    refine WP.mono (stepZ_add h hC hM3 hO Iu hd kuw ouw (by rw [mw]; exact rv) luw puw zuw
      (by rw [mw]; exact ev) syuw (fun hg => hsafe hg i hi j hj hJ hn')) fun t It => .inr ⟨fun ⟨_, e⟩ => ?_, ?_⟩
    · omega_using [e, hj, hJ]
    · obtain e : 2 * hHi B K.w st K.J (i + 1) + hPartT B K.w st K.J i j + hDig B K.w st (j - 1) i =
          2 * hHi B K.w st K.J (i + 1) + hPartT B K.w st K.J i (j - 1) := by
        rw [hPartT_step hj hJ]; omega_using []
      rw [← e]; exact It

/-- Round `i`'s combs, from `r31 = J`: the invariant of round `i` after its last comb. -/
theorem roundLoopZ_ok (h : HConfigZ K C P tbl st hb) (hC : Law C) (hM3 : AM3 C) (hO : HSafe C 0 0 0)
    {s₀ s : State} {base T : Addr} {B i : Nat} {g : Prop}
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 8192⟩)
    (hsafe : HSafeZ C B K.w st K.J g) (hi : i < st) (hb1 : 1 ≤ hb)
    (I : SInvZ K C P tbl base T B hb st s₀ g i K.J s) :
    WP isa (.loop (K.stepZ hb st) more) s fun t =>
      HInvZ K C P tbl base T B hb st (at30 s₀ (i + 1)) g (hHi B K.w st K.J i) 0 t := by
  obtain hJ := h.e.J15
  obtain hJ2 := h.e.J2
  refine countLoop_ok (Inv := SInvZ K C P tbl base T B hb st s₀ g i)
    (fun j t I => ?_) (fun j t h1 h2 I => stepZ_ok h hC hM3 hO hd hsafe hi h1 h2 hb1 I)
    (fun t I => ?_) (by omega_using [hJ2]) (by omega_using [hJ]) I
  · rcases I with ⟨-, -, -, g⟩ | ⟨-, I⟩
    · exact g
    · exact I.r31
  · rcases I with ⟨-, e, -, -⟩ | ⟨-, I⟩
    · exact absurd e (by omega_using [hJ2])
    · rw [hPartT_zero, show 2 * hHi B K.w st K.J (i + 1) + hRound B K.w st K.J i = hHi B K.w st K.J i by
        rw [hHi_step (r := i) hi]; omega_using []] at I
      exact I

/-- The invariant before round `i`, `r30 = k` (its reference state's): before the first round
(`k = st`) only the inputs, else `HInvZ` of the rounds from `k` up. -/
def OInvZ (K : TCombCfg) (C : Curve) (P : Point C) (tbl : List (List (Nat × Nat))) (base T : Addr)
    (B hb st : Nat) (s₀ : State) (g : Prop) (k : Nat) (s : State) : Prop :=
  (k = st ∧ HInvZ0 K C tbl base T B hb st (at30 s₀ k) s) ∨
  (k < st ∧ ∃ j, HInvZ K C P tbl base T B hb st (at30 s₀ k) g (hHi B K.w st K.J k) j s)

/-- Round `i` after its doubling (or before the first round, none): `r31 = J`, its combs,
`r30 = i`. -/
theorem roundTailZ_ok (h : HConfigZ K C P tbl st hb) (hC : Law C) (hM3 : AM3 C) (hO : HSafe C 0 0 0)
    {s₀ s : State} {base T : Addr} {B i : Nat} {g : Prop}
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 8192⟩)
    (hsafe : HSafeZ C B K.w st K.J g) (hi : i < st) (hb1 : 1 ≤ hb)
    (I : (i + 1 = st ∧ HInvZ0 K C tbl base T B hb st (at30 s₀ (i + 1)) s) ∨
      (i + 1 < st ∧ ∃ j, HInvZ K C P tbl base T B hb st (at30 s₀ (i + 1)) g (2 * hHi B K.w st K.J (i + 1)) j s)) :
    WP isa (.seq (.block [.li .r31 K.J]) (.seq (.loop (K.stepZ hb st) more) (.block [.subi .r30 .r30 1]))) s
      (OInvZ K C P tbl base T B hb st s₀ g i) := by
  obtain hJ := h.e.J15
  refine WP.seq (wp_step (exec_li hJ) (WP.block_nil ?_))
  obtain ku : Kp [.r31] s (s.write .r31 (BitVec.ofNat 64 K.J)) := Kp.write _ _ (by decide)
  obtain gu : (s.write .r31 (BitVec.ofNat 64 K.J)).gpr .r31 = BitVec.ofNat 64 K.J := by
    simp only [write_gpr, ite_true]
  obtain Iu : SInvZ K C P tbl base T B hb st s₀ g i K.J (s.write .r31 (BitVec.ofNat 64 K.J)) := by
    rcases I with ⟨e, I⟩ | ⟨e, j, I⟩
    · exact .inl ⟨e, rfl, I.of_mem h hd (ku.rk (rs' := [.r31])) (by decide) (by decide) rfl rfl, gu⟩
    · refine .inr ⟨fun ⟨e', _⟩ => by omega_using [e, e'], ?_⟩
      rw [hPartT_top, Int.add_zero]
      exact I.of_mem h hd (ku.rk (rs' := [.r31])) (by decide) (by decide) rfl rfl gu
  refine WP.seq (WP.mono (roundLoopZ_ok h hC hM3 hO hd hsafe hi hb1 Iu) fun t It => ?_)
  refine wp_step (exec_subi (by decide) (by decide)) (WP.block_nil ?_)
  rw [at30_r30 It.keep, ofNat_pred64 (Nat.le_add_left 1 i), Nat.add_sub_cancel]
  exact .inr ⟨by omega_using [hi], 0, It.r30 h hd⟩

/-- Round `i`: `R` doubled but in the first round (`r30 = st`), then `roundTailZ_ok`. -/
theorem roundZ_ok (h : HConfigZ K C P tbl st hb) (hC : Law C) (hM3 : AM3 C) (hO : HSafe C 0 0 0)
    {s₀ s : State} {base T : Addr} {B i : Nat} {g : Prop}
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 8192⟩)
    (hsafe : HSafeZ C B K.w st K.J g) (hi : i < st) (hb1 : 1 ≤ hb)
    (I : OInvZ K C P tbl base T B hb st s₀ g (i + 1) s) :
    WP isa (K.roundZ hb st) s (OInvZ K C P tbl base T B hb st s₀ g i) := by
  obtain hst : st < 2 ^ 15 := h.st15
  obtain keep : Rk powClob (at30 s₀ (i + 1)) s := by
    rcases I with ⟨-, I⟩ | ⟨-, j, I⟩
    · exact I.keep
    · exact I.keep
  unfold TCombCfg.roundZ
  refine WP.seq (wp_step (exec_subi (by decide) (by omega_using [hst])) (WP.block_nil ?_))
  rw [at30_r30 keep]
  generalize hu : s.write .r6 (BitVec.ofNat 64 (i + 1) - BitVec.ofNat 64 st) = u
  obtain ku : Kp [.r6] s u := by rw [← hu]; exact Kp.write _ _ (by decide)
  obtain r6u : u.gpr .r6 = BitVec.ofNat 64 (i + 1) - BitVec.ofNat 64 st := by
    rw [← hu]; simp only [write_gpr, ite_true]
  obtain mu : u.mem = s.mem := by rw [← hu]; rfl
  obtain syu : u.syms = s.syms := by rw [← hu]; rfl
  refine WP.seq (WP.ite (decide (i + 1 = st)) (eval_zero_sub1 r6u (by omega_using [hst, hi]) (by omega_using [hst]))
    (fun hb' => ?_) (fun hb' => ?_))
  · obtain e := of_decide_eq_true hb'
    refine WP.block_nil (roundTailZ_ok h hC hM3 hO hd hsafe hi hb1 (.inl ⟨e, ?_⟩))
    rcases I with ⟨-, I⟩ | ⟨e', -⟩
    · exact I.of_mem h hd (ku.rk (rs' := [.r6])) (by decide) (by decide) mu syu
    · exact absurd e (by omega_using [e'])
  · obtain e := of_decide_eq_false hb'
    rcases I with ⟨e', -⟩ | ⟨e', j, I⟩
    · exact absurd e' e
    obtain Iu := I.of_mem h hd (ku.rk (rs' := [.r6])) (by decide) (by decide) mu syu (by rw [ku.g]; exact I.r31)
    exact WP.mono (dblZP_ok h hC hM3 Iu hd) fun t It =>
      roundTailZ_ok h hC hM3 hO hd hsafe hi hb1 (.inr ⟨e', j, It⟩)

/-- A loop counted down in `r30`, as `countLoop_ok` in `r31`. -/
theorem countLoop30_ok {body : Prog isa} {Inv : Nat → State → Prop} {Q : State → Prop} {n : Nat}
    (hr : ∀ j s, Inv j s → s.gpr .r30 = BitVec.ofNat 64 j)
    (hstep : ∀ j s, 1 ≤ j → j ≤ n → Inv j s → WP isa body s fun s' => Inv (j - 1) s')
    (hQ : ∀ s, Inv 0 s → Q s) (hn : 1 ≤ n) (hn64 : n < 2 ^ 64) {s : State} (hs : Inv n s) :
    WP isa (.loop body (.nonzero .d .r30)) s Q := by
  refine WP.loop (M := isa) (fun j s => 1 ≤ j ∧ j ≤ n ∧ Inv j s) (fun j s ⟨h1, h2, hi⟩ => ?_) n s
    ⟨hn, Nat.le_refl _, hs⟩
  refine WP.mono (hstep j s h1 h2 hi) fun s' hi' => ?_
  have he := eval_nonzero_ofNat (hr _ _ hi') (x := j - 1) (by omega_using [hn64, h2])
  by_cases hj : j - 1 = 0
  · exact .inl ⟨by rw [he]; simp [hj], hQ s' (by rw [hj] at hi'; exact hi')⟩
  · exact .inr ⟨by rw [he]; simp [hj], j - 1, by omega_using [h1], by omega_using [hj], by omega_using [h2], hi'⟩

/-- The signed comb with XYZZ additions: `R, t5` XYZZ coordinates of
`[hHi 0]P` from the `w st J` bits of `B` at `hb`, where `g` holds every
addition safe (`HSafeZ`), reduced, with only the registers of `powClob`, `r30` and
the ladder's writes changed. -/
theorem combZ_ok (h : HConfigZ K C P tbl st hb) (hC : Law C) (hM3 : AM3 C) (hO : HSafe C 0 0 0)
    {s : State} {base T : Addr} {B : Nat} (inp : HCurveInputsE K C tbl base T B hb st s)
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 8192⟩) (hb1 : 1 ≤ hb)
    {g : Prop} (hsafe : HSafeZ C B K.w st K.J g) :
    WP isa (K.combZ hb st) s fun t =>
      Rk (.r30 :: powClob) s t ∧ Unch base (ladWx K.L) s.mem t.mem ∧
      (∀ x ∈ [K.L.R.x, K.L.R.y, K.L.R.z, K.L.S.t5], wordsVal t.mem base x K.L.M.n < C.p) ∧
      (g → InvZ C (tmv C K.L.M.n base t K.L.R.x) (tmv C K.L.M.n base t K.L.R.y)
        (tmv C K.L.M.n base t K.L.R.z) (tmv C K.L.M.n base t K.L.S.t5) (zmul (hHi B K.w st K.J 0) P)) := by
  unfold TCombCfg.combZ
  obtain hst1 := h.e.st1
  obtain hst : st < 2 ^ 15 := h.st15
  refine WP.seq (wp_step (exec_li hst) (WP.block_nil ?_))
  obtain I0 : OInvZ K C P tbl base T B hb st s g st (at30 s st) :=
    .inl ⟨rfl, h.e.keep inp hd ((Kp.write s (BitVec.ofNat 64 st) (rs := [.r30]) (by decide)).rk (rs' := [.r30]))
      (by decide) (Unch.refl _ _ _) rfl, Rk.refl _ _, Unch.refl _ _ _⟩
  refine countLoop30_ok (Inv := OInvZ K C P tbl base T B hb st s g) (fun k t I => ?_)
    (fun k t h1 h2 I => ?_) (fun t I => ?_) hst1 (by omega_using [hst]) I0
  · rcases I with ⟨-, I⟩ | ⟨-, j, I⟩
    · exact at30_r30 I.keep
    · exact at30_r30 I.keep
  · obtain e : k = k - 1 + 1 := by omega_using [h1]
    rw [e] at I
    exact roundZ_ok h hC hM3 hO hd hsafe (by omega_using [h1, h2]) hb1 I
  · rcases I with ⟨e, -⟩ | ⟨-, j, I⟩
    · exact absurd e (by omega_using [hst1])
    · exact ⟨at30_final I.keep, I.unch, I.lt, I.rep⟩

/-! ## The projective output -/

/-- `outOpsZ`: `R = (X ZZZ : Y ZZ : ZZ ZZZ)` from `R, t5 = X, Y, ZZ, ZZZ`. -/
theorem outZ_ok (h : HConfigZ K C P tbl st hb) {s : State} {base : Addr} (hw : WsReg s base)
    (hlt : ∀ x ∈ [K.L.R.x, K.L.R.y, K.L.R.z, K.L.S.t5], wordsVal s.mem base x K.L.M.n < C.p) :
    WP isa (fprog K.F K.outOpsZ) s fun t =>
      Rk fnClob s t ∧ Unch base (ladWx K.L) s.mem t.mem ∧
      (∀ x ∈ [K.L.R.x, K.L.R.y, K.L.R.z], wordsVal t.mem base x K.L.M.n < C.p) ∧
      tmv C K.L.M.n base t K.L.R.x = tmv C K.L.M.n base s K.L.R.x * tmv C K.L.M.n base s K.L.S.t5 ∧
      tmv C K.L.M.n base t K.L.R.y = tmv C K.L.M.n base s K.L.R.y * tmv C K.L.M.n base s K.L.R.z ∧
      tmv C K.L.M.n base t K.L.R.z = tmv C K.L.M.n base s K.L.R.z * tmv C K.L.M.n base s K.L.S.t5 := by
  obtain hL := h.e.layout.lad
  obtain hp0 : 0 < C.p := Nat.pos_of_ne_zero (NeZero.ne C.p)
  obtain hn1 : 0 < K.L.M.n := by
    refine Nat.pos_of_ne_zero fun e => ?_
    have := h.e.modulus.m_lt
    rw [e] at this
    omega_using [this, hp0]
  obtain ⟨rxy, rxz, ryz⟩ := hL.lay.rne
  obtain nxy : K.L.R.x ≠ K.L.R.y := fun e => by rw [e] at rxy; omega_using [rxy, hn1]
  obtain nxz : K.L.R.x ≠ K.L.R.z := fun e => by rw [e] at rxz; omega_using [rxz, hn1]
  obtain nyz : K.L.R.y ≠ K.L.R.z := fun e => by rw [e] at ryz; omega_using [ryz, hn1]
  obtain n5x : K.L.S.t5 ≠ K.L.R.x := fun e => h.t5R (by rw [e]; simp)
  obtain n5y : K.L.S.t5 ≠ K.L.R.y := fun e => h.t5R (by rw [e]; simp)
  obtain hV : ∀ x ∈ [K.L.R.x, K.L.R.y, K.L.R.z, K.L.S.t5], x ∈ ladSlots K.L := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact R_slot K _ (by simp)
    · exact R_slot K _ (by simp)
    · exact R_slot K _ (by simp)
    · exact t5_slot K
  obtain hM : ModOk K.F.k K.F.m := by rw [h.e.fieldK, h.e.fieldM]; exact h.e.modulus
  rcases hK : K.F with ⟨c, w, m', k', d⟩
  obtain ek : k' = K.L.M.n := by have := h.e.fieldK; rw [hK] at this; exact this
  obtain em : m' = C.p := by have := h.e.fieldM; rw [hK] at this; exact this
  rw [hK] at hM
  subst ek em
  obtain I₀ : Inv K.L.M.n base C.p (SlZ K) [K.L.R.x, K.L.R.y, K.L.R.z, K.L.S.t5] (tmv C K.L.M.n base s) s :=
    ⟨hw, fun x hx => .inr (hV x hx), hlt, fun _ _ => rfl⟩
  obtain hR : readsOk K.outOpsZ [K.L.R.x, K.L.R.y, K.L.R.z, K.L.S.t5] = true := by
    simp [readsOk, TCombCfg.outOpsZ, FOp.ins]
  refine WP.mono (fprog_ok (S := ⟨c, w, C.p, K.L.M.n, d⟩) hM rfl h.lay h.e.unit _ I₀ (fun op hop x hx => .inr (by
      simp only [TCombCfg.outOpsZ, List.mem_cons, List.not_mem_nil, or_false] at hop
      rcases hop with rfl | rfl | rfl <;>
        simp only [FOp.out, FOp.ins, List.mem_cons, List.not_mem_nil, or_false] at hx <;>
        rcases hx with rfl | rfl | rfl <;> exact hV _ (by simp))) hR) fun t ⟨k, I⟩ => ?_
  obtain hout : ∀ x ∈ [K.L.R.x, K.L.R.y, K.L.R.z], x ∈ validAfter K.outOpsZ [K.L.R.x, K.L.R.y, K.L.R.z, K.L.S.t5] :=
    fun x hx => (mem_validAfter _ _).mpr (.inl (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
      rcases hx with rfl | rfl | rfl <;> simp))
  obtain hrun : ∀ x, runOps K.outOpsZ (tmv C K.L.M.n base s) x =
      Fun.update (Fun.update (Fun.update (tmv C K.L.M.n base s) K.L.R.x
        (tmv C K.L.M.n base s K.L.R.x * tmv C K.L.M.n base s K.L.S.t5)) K.L.R.y
        (tmv C K.L.M.n base s K.L.R.y * tmv C K.L.M.n base s K.L.R.z)) K.L.R.z
        (tmv C K.L.M.n base s K.L.R.z * tmv C K.L.M.n base s K.L.S.t5) x := fun x => by
    simp only [TCombCfg.outOpsZ, runOps_cons, runOps_nil, FOp.run,
      Fun.update_of_ne nxy.symm, Fun.update_of_ne nxz.symm, Fun.update_of_ne nyz.symm,
      Fun.update_of_ne n5x, Fun.update_of_ne n5y]
  refine ⟨⟨k.gpr, k.rd, k.wr, k.sp⟩, keep_unch k fun x hx => ?_, fun x hx => I.lt x (hout x hx), ?_, ?_, ?_⟩
  · simp only [TCombCfg.outOpsZ, List.map, FOp.out, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> mem_list
  · rw [show tmv C K.L.M.n base t K.L.R.x = _ from I.val _ (hout _ (by simp)), hrun]
    simp only [Fun.update_of_ne nxz, Fun.update_of_ne nxy, Fun.update_self]
  · rw [show tmv C K.L.M.n base t K.L.R.y = _ from I.val _ (hout _ (by simp)), hrun]
    simp only [Fun.update_of_ne nyz, Fun.update_self]
  · rw [show tmv C K.L.M.n base t K.L.R.z = _ from I.val _ (hout _ (by simp)), hrun]
    simp only [Fun.update_self]

end VG.Proof.Weierstrass.PPC64LE.TCombZ
