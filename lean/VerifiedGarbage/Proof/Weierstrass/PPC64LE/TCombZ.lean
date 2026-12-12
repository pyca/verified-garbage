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

/-- Comb `j - 1` of round `i`: its entry added to `R` by the mixed addition,
where `g` holds the sum before it neither `O` nor the entry. -/
theorem stepZ_ok (h : HConfigZ K C P tbl st hb) (hC : Law C) (hM3 : AM3 C) (hO : HSafe C 0 0 0)
    {s₀ s : State} {base T : Addr} {B i j : Nat} {z : Int} {g : Prop}
    (I : HInvZ K C P tbl base T B hb st s₀ g z j s) (hi : i < st) (hj : 1 ≤ j) (hJ : j ≤ K.J)
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 8192⟩)
    (hsafe : g → ¬ (C.n : Int) ∣ z ∧ ¬ (C.n : Int) ∣ (z - hDig B K.w st (j - 1) i)) :
    WP isa (K.stepZ hb st i) s fun t =>
      HInvZ K C P tbl base T B hb st s₀ g (z + hDig B K.w st (j - 1) i) (j - 1) t := by
  apply WP.of_syms
  unfold TCombCfg.stepZ
  refine WP.seq (wp_decCounter hj I.r31 (WP.block_nil ?_))
  generalize hu : s.write .r31 (BitVec.ofNat 64 (j - 1)) = u
  obtain ku : Kp [.r31] s u := by rw [← hu]; exact Kp.write _ _ (by decide)
  obtain gu : u.gpr .r31 = BitVec.ofNat 64 (j - 1) := by rw [← hu]; simp only [write_gpr, ite_true]
  obtain mu : u.mem = s.mem := by rw [← hu]; rfl
  obtain syu : u.syms = s.syms := by rw [← hu]; rfl
  obtain Iu : HInvZ K C P tbl base T B hb st s₀ g z (j - 1) u :=
    I.of_mem h hd (ku.rk (rs' := [.r31])) (by decide) (by decide) mu syu gu
  obtain hp : 0 < C.p := Nat.pos_of_ne_zero (NeZero.ne C.p)
  refine WP.seq (WP.mono_syms (hentryE_ok K h.e hC Iu.inp hi (by omega_using [hj, hJ]) gu hd)
    fun v ⟨kv, ov, rv, lv, pv, zv, ev⟩ syv => ?_)
  obtain iv : HCurveInputsE K C tbl base T B hb st v := h.e.keep Iu.inp hd kv (by decide) ov syv
  have nowrap := Iu.inp.wsr.nowrap
  obtain t5v : wordsVal v.mem base K.L.S.t5 K.L.M.n = wordsVal u.mem base K.L.S.t5 K.L.M.n :=
    ev.wordsVal (t5_entryW h) (by
      have a1 := h.e.layout.lad.lay.lay.le _ (t5_slot K); have a2 := own_lt K.L.M.n; omega_using [a1, a2, nowrap])
  obtain hlt : ∀ x ∈ rcbR K.SZ K.L.R K.EZ, wordsVal v.mem base x K.L.M.n < C.p := by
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
  refine ⟨h.e.keep iv hd kt (by decide) ot syt, lt, fun hg => ?_, by rw [kt.g, kv.g]; exact gu,
    Iu.keep.trans ((kv.mono (by decide)).trans (kt.mono (by decide))),
    (Iu.unch.trans (ov.trans ot)).cover fun w hw' => ⟨w, by
      simpa only [List.mem_append, or_self] using hw', Nat.le_refl _, Nat.le_refl _⟩⟩
  obtain ⟨ex, et'⟩ := Prod.mk.inj (et.trans (maddZN_run _))
  obtain ⟨ey, et'⟩ := Prod.mk.inj et'
  obtain ⟨ez, e5'⟩ := Prod.mk.inj et'
  rw [ex, ey, ez, e5']
  obtain ⟨hn0, hne⟩ := hsafe hg
  obtain hP := h.e.hamb.onP
  obtain hP0 := ne_inf_of_dbl h.e.hamb.dbl
  have hErep := pv
  rw [zv] at hErep
  obtain hQa := Rep.eq_affine hC hErep
  obtain eR : ∀ x ∈ [K.L.R.x, K.L.R.y, K.L.R.z], tmv C K.L.M.n base v x = tmv C K.L.M.n base u x :=
    fun x hx => by show toM _ _ _ = toM _ _ _; rw [rv x hx]
  obtain e5 : tmv C K.L.M.n base v K.L.S.t5 = tmv C K.L.M.n base u K.L.S.t5 := by
    show toM _ _ _ = toM _ _ _; rw [t5v]
  obtain hrepA : InvZ C (tmv C K.L.M.n base v K.L.R.x) (tmv C K.L.M.n base v K.L.R.y)
      (tmv C K.L.M.n base v K.L.R.z) (tmv C K.L.M.n base v K.L.S.t5) (zmul z P) := by
    rw [eR _ (by simp), eR _ (by simp), eR _ (by simp), e5]; exact Iu.rep hg
  obtain hQ0 : zmul z P ≠ .infinity := fun e => hn0 (by
    have := hC.zmul_dvd_half hP h.e.hamb.dbl hO.nG hO.n0 hO.cop (a := z) (b := 0) (by rw [e, zmul_zero'])
    simpa using this)
  obtain hne' : zmul z P ≠ zmul (hDig B K.w st (j - 1) i) P := fun e =>
    hne (hC.zmul_dvd_half hP h.e.hamb.dbl hO.nG hO.n0 hO.cop e)
  obtain hon : onCurve C (zmul (hDig B K.w st (j - 1) i) P) = true := hC.onCurve_zmul hP _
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

/-- `r31 = v` keeps the invariant. -/
theorem HInvZ.setR31 (h : HConfigZ K C P tbl st hb) {s₀ s : State} {base T : Addr} {B j v : Nat} {z : Int}
    {g : Prop} (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 8192⟩)
    (I : HInvZ K C P tbl base T B hb st s₀ g z j s) (hv : v < 2 ^ 15) :
    WP isa (.block [.li .r31 v]) s fun t => HInvZ K C P tbl base T B hb st s₀ g z v t := by
  refine wp_step (exec_li hv) (WP.block_nil ?_)
  obtain ku : Kp [.r31] s (s.write .r31 (BitVec.ofNat 64 v)) := Kp.write _ _ (by decide)
  exact I.of_mem h hd (ku.rk (rs' := [.r31])) (by decide) (by decide) rfl rfl (by simp only [write_gpr, ite_true])

/-- A round's combs from `n` down: their entries added to `R`, where `g`
holds every addition safe (`HSafeZ`). -/
theorem roundLoopZ_ok (h : HConfigZ K C P tbl st hb) (hC : Law C) (hM3 : AM3 C) (hO : HSafe C 0 0 0)
    {s₀ : State} {base T : Addr} {B i : Nat}
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 8192⟩) (hi : i < st)
    {g : Prop} (hsafe : HSafeZ C B K.w st K.J g) {n : Nat} (hn1 : 1 ≤ n) (hnn : n ≤ K.J)
    (htop : n < K.J ∨ i + 1 < st) {s : State}
    (I : HInvZ K C P tbl base T B hb st s₀ g (2 * hHi B K.w st K.J (i + 1) + hPartT B K.w st K.J i n) n s) :
    WP isa (.loop (K.stepZ hb st i) more) s fun t =>
      HInvZ K C P tbl base T B hb st s₀ g (2 * hHi B K.w st K.J (i + 1) + hRound B K.w st K.J i) 0 t := by
  obtain hJ := h.e.J15
  exact countLoop_ok (Inv := fun j t => HInvZ K C P tbl base T B hb st s₀ g
      (2 * hHi B K.w st K.J (i + 1) + hPartT B K.w st K.J i j) j t)
    (fun j t I => I.r31)
    (fun j t h1 h2 I => WP.mono (stepZ_ok h hC hM3 hO I hi h1 (Nat.le_trans h2 hnn) hd
        (fun hg => hsafe hg i hi j h1 (Nat.le_trans h2 hnn) (by omega_using [h2, htop]))) fun t' I' => by
        have e : 2 * hHi B K.w st K.J (i + 1) + hPartT B K.w st K.J i j + hDig B K.w st (j - 1) i =
            2 * hHi B K.w st K.J (i + 1) + hPartT B K.w st K.J i (j - 1) := by
          rw [hPartT_step h1 (Nat.le_trans h2 hnn)]; omega_using []
        rw [e] at I'; exact I')
    (fun t I => by rw [hPartT_zero] at I; exact I) hn1 (by omega_using [hnn, hJ]) I

/-- The rounds `i - 1` down to `0`, each after a doubling: from `[hHi i]P`,
`[hHi 0]P` (where `g` holds). -/
theorem roundsZ_ok (h : HConfigZ K C P tbl st hb) (hC : Law C) (hM3 : AM3 C) (hO : HSafe C 0 0 0)
    {s₀ : State} {base T : Addr} {B : Nat}
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 8192⟩)
    {g : Prop} (hsafe : HSafeZ C B K.w st K.J g) :
    ∀ i, i < st → ∀ {j : Nat} {s : State}, HInvZ K C P tbl base T B hb st s₀ g (hHi B K.w st K.J i) j s →
      WP isa (K.roundsZ hb st i) s fun t => ∃ j', HInvZ K C P tbl base T B hb st s₀ g (hHi B K.w st K.J 0) j' t
  | 0, _, j, s, I => WP.block_nil ⟨j, I⟩
  | i + 1, hi, j, s, I => by
    rw [TCombCfg.roundsZ]
    refine WP.seq (WP.mono (dblZP_ok h hC hM3 I hd) fun s₁ I₁ => ?_)
    refine WP.seq (WP.mono (I₁.setR31 h hd h.e.J15) fun s₂ I₂ => ?_)
    obtain I₂' : HInvZ K C P tbl base T B hb st s₀ g
        (2 * hHi B K.w st K.J (i + 1) + hPartT B K.w st K.J i K.J) K.J s₂ := by
      rw [hPartT_top, Int.add_zero]; exact I₂
    refine WP.seq (WP.mono (roundLoopZ_ok h hC hM3 hO hd (by omega_using [hi]) hsafe
      (by have := h.e.J2; omega_using [this]) (Nat.le_refl _) (Or.inr hi) I₂') fun s₃ I₃ => ?_)
    rw [show 2 * hHi B K.w st K.J (i + 1) + hRound B K.w st K.J i = hHi B K.w st K.J i by
      rw [hHi_step (r := i) (by omega_using [hi])]; omega_using []] at I₃
    exact roundsZ_ok h hC hM3 hO hd hsafe i (by omega_using [hi]) I₃

/-- The signed comb with XYZZ additions: `R, t5` XYZZ coordinates of
`[hHi 0]P` from the `w st J` bits of `B` at `hb`, where `g` holds every
addition safe (`HSafeZ`), reduced, with only the registers of `powClob` and
the ladder's writes changed. -/
theorem combZ_ok (h : HConfigZ K C P tbl st hb) (hC : Law C) (hM3 : AM3 C) (hO : HSafe C 0 0 0)
    {s : State} {base T : Addr} {B : Nat} (inp : HCurveInputsE K C tbl base T B hb st s)
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 8192⟩)
    {g : Prop} (hsafe : HSafeZ C B K.w st K.J g) :
    WP isa (K.combZ hb st) s fun t =>
      Rk powClob s t ∧ Unch base (ladWx K.L) s.mem t.mem ∧
      (∀ x ∈ [K.L.R.x, K.L.R.y, K.L.R.z, K.L.S.t5], wordsVal t.mem base x K.L.M.n < C.p) ∧
      (g → InvZ C (tmv C K.L.M.n base t K.L.R.x) (tmv C K.L.M.n base t K.L.R.y)
        (tmv C K.L.M.n base t K.L.R.z) (tmv C K.L.M.n base t K.L.S.t5) (zmul (hHi B K.w st K.J 0) P)) := by
  apply WP.of_syms
  unfold TCombCfg.combZ
  obtain hJ := h.e.J15
  obtain hJ2 := h.e.J2
  obtain hst := h.e.st1
  refine WP.seq (wp_step (exec_li (by omega_using [hJ])) (WP.block_nil ?_))
  generalize hu : s.write .r31 (BitVec.ofNat 64 (K.J - 1)) = u
  obtain ku : Kp [.r31] s u := by rw [← hu]; exact Kp.write _ _ (by decide)
  obtain gu : u.gpr .r31 = BitVec.ofNat 64 (K.J - 1) := by rw [← hu]; simp only [write_gpr, ite_true]
  obtain mu : u.mem = s.mem := by rw [← hu]; rfl
  obtain syu : u.syms = s.syms := by rw [← hu]; rfl
  obtain iu : HCurveInputsE K C tbl base T B hb st u :=
    h.e.keep inp hd (ku.rk (rs' := [.r31])) (by decide) (by rw [mu]; exact Unch.refl _ _ _) syu
  -- The first entry, to `R` and its `Z` to `t5`.
  refine WP.seq (WP.mono_syms (hentryE_ok K h.e hC iu (i := st - 1) (c := K.J - 1) (by omega_using [hst])
    (by omega_using [hJ2]) gu hd) fun v ⟨kv, ov, _, lv, pv, zv, _⟩ syv => ?_)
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
  obtain blk : WP isa (.block (copyPt K.L.M.n K.L.R K.Q ++ copy K.L.M.n K.L.S.t5 K.Q.z)) v
      (HInvZ K C P tbl base T B hb st s g
        (2 * hHi B K.w st K.J (st - 1 + 1) + hPartT B K.w st K.J (st - 1) (K.J - 1)) (K.J - 1)) := by
    rw [WP.block_append_iff]
    refine WP.mono_syms (copyPt_ok wv.ws wv.at3 (n := K.L.M.n) (o := K.L.R) (a := K.Q)
      (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
          exact ⟨rx4, ry4, rz4, qx4, qy4, qz4⟩)
      (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
          exact ⟨le.2.2.2.1, le.2.2.2.2.1, le.2.2.2.2.2, le.1, le.2.1, le.2.2.1⟩)
      ⟨rxy, rxz, ryz⟩ rq)
      fun w ⟨wx, wy, wz, kw, outs⟩ syw => ?_
    have Uw : Unch base [(K.L.R.x, 8 * K.L.M.n), (K.L.R.y, 8 * K.L.M.n), (K.L.R.z, 8 * K.L.M.n)] v.mem w.mem := outs
    obtain qzw : wordsVal w.mem base K.Q.z K.L.M.n = wordsVal v.mem base K.Q.z K.L.M.n := by
      refine Uw.wordsVal ?_ (by have := le' _ qzS; omega_using [this])
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨(rq _ (by simp) _ (by simp)).symm, (rq _ (by simp) _ (by simp)).symm,
        (rq _ (by simp) _ (by simp)).symm⟩
    refine WP.mono_syms (copy_ok K.L.M.n (kw.ws wv.ws) (kw.at wv.at3) (o := K.L.S.t5) (a := K.Q.z)
      (al' _ t5S) (al' _ qzS) (le' _ t5S) (le' _ qzS)
      (by rcases ap _ _ t5S qzS (fun e => h.t5Q (by rw [e]; simp)) with e | e
          · exact .inl (by omega_using [e])
          · exact .inr e)) fun t ⟨e5, k₄, o₄⟩ syt => ?_
    obtain t5R : ∀ x ∈ [K.L.R.x, K.L.R.y, K.L.R.z], wordsVal t.mem base x K.L.M.n = wordsVal w.mem base x K.L.M.n :=
      fun x hx => o₄.wordsVal (ap _ _ (hR3 x hx) t5S (fun e => h.t5R (e ▸ hx)))
        (by have := le' _ (hR3 x hx); omega_using [this])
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
    obtain e : ∀ {x y : Nat}, wordsVal t.mem base x K.L.M.n = wordsVal v.mem base y K.L.M.n →
        tmv C K.L.M.n base t x = tmv C K.L.M.n base v y := fun h => by show toM _ _ _ = toM _ _ _; rw [h]
    rw [Nat.sub_add_cancel hst, hHi_top, Int.mul_zero, Int.zero_add,
      hPartT_step (by omega_using [hJ2]) (Nat.le_refl _), hPartT_top, Int.add_zero]
    refine ⟨h.e.keep iu hd kut (by decide) unchL (by rw [syt, syw, syv]), ?_, fun _ => ?_, ?_,
      (ku.rk (rs' := [.r31]) |>.mono (by decide)).trans (kut.mono (by decide)), ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      rw [t5R _ (by simp), t5R _ (by simp), t5R _ (by simp), wx, wy, wz, e5, qzw]
      exact ⟨lv _ (by simp), lv _ (by simp), lv _ (by simp), lv _ (by simp)⟩
    · rw [e (by rw [t5R _ (by simp), wx]), e (by rw [t5R _ (by simp), wy]), e (by rw [t5R _ (by simp), wz]),
        e (by rw [e5, qzw]), zv]
      rw [zv] at pv
      exact InvZ.of_rep1 pv
    · rw [kut.g]; exact gu
    · rw [← mu]; exact unchL
  refine WP.seq (WP.mono blk fun t I₅ => ?_)
  -- The rounds.
  refine WP.seq (WP.mono (roundLoopZ_ok h hC hM3 hO hd (by omega_using [hst]) hsafe (by omega_using [hJ2])
    (by omega_using []) (.inl (by omega_using [hJ2])) I₅) fun s₆ I₆ => ?_)
  rw [show 2 * hHi B K.w st K.J (st - 1 + 1) + hRound B K.w st K.J (st - 1) = hHi B K.w st K.J (st - 1) by
    rw [hHi_step (r := st - 1) (by omega_using [hst])]; omega_using []] at I₆
  exact WP.mono (roundsZ_ok h hC hM3 hO hd hsafe (st - 1) (by omega_using [hst]) I₆)
    fun t ⟨_, I'⟩ _ => ⟨I'.keep, I'.unch, I'.lt, I'.rep⟩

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
