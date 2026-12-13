module

-- separate module: the window method for `a = 0`, which only secp256k1's `vg_secp256k1_mul` uses, kept out of the window proofs every curve imports
public import VerifiedGarbage.Impl.Weierstrass.X86_64.Window0
public import VerifiedGarbage.Proof.Weierstrass.X86_64.WindowGeneral
public import VerifiedGarbage.Proof.Weierstrass.JacDbl0
import VerifiedGarbage.Proof.Weierstrass.Rcb0
import VerifiedGarbage.Proof.Weierstrass.X86_64.WinEntry
import VerifiedGarbage.Proof.Weierstrass.X86_64.TComb
import VerifiedGarbage.Proof.Weierstrass.X86_64.Loop
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Mont.X86_64.Wide
import VerifiedGarbage.Proof.X25519.X86_64.Adx.MulProd
import VerifiedGarbage.Proof.X25519.X86_64.Adx.SqrProd

/-!
# The window method for `a = 0` on x86-64

`WinCfg.window0` (`Impl/Weierstrass/X86_64/Window0.lean`) is
`WinCfg.windowA` with the complete addition for `a = 0` (`rcb0`, Algorithm 7)
in place of `rcb`, the complete doubling for `a = 0` (`dbl0`, Algorithm 9) in
place of `dblJGen`, and its products calls of a function (`coldFB`). Its proof is
`windowA_ok`'s (`WindowGeneral.lean`), with the lemmas that see the formulas
copied here:

* the additions (`rcb0C_ok`, `winAdd0N_ok`, `sumStep0N_ok`, `buildStep0_ok`)
  compute Algorithm 1 for `a = 0` (`rcbAdd0_eq`), which is the curve's
  addition where `a = 0` (`A0`);
* the doublings (`dbl0C_ok`, `dblStep0_ok`, `quad0_ok`) compute Algorithm 1's
  sum of a point and itself (`rcbDbl0_eq`), in projective coordinates
  throughout, with `3 b R mod p` put in `neg` once before the four;
* products that are calls are run inline, as `coldFB_ok` runs them
  (`winNC_ok`, `rcb0C_ok`).

Everything else the window reads or writes is `windowA`'s, with its lemmas
(`WinFixedA`, `WinStR.ro_tmvA`, `EntryPostR.setNeg`, `winRcbApart_N`).
-/

@[expose] public section

namespace VG.Proof.Weierstrass.X86_64

open VG VG.X86_64 VG.Impl.Mont.X86_64 VG.Impl.Mont VG.Impl.Weierstrass.X86_64 VG.Impl.Weierstrass
open VG.Proof.Mont.X86_64 VG.Proof.Mont VG.Proof.Weierstrass
open VG.Proof.X25519.X86_64 (Keeps Keeps.trans Keeps.mono)
open Spec.Weierstrass

/-- What a program reads is in `V`. -/
local macro "rcb_sub" : tactic => `(tactic| plain_simp_names (
                   intro x hx
                   simp only [rcbR, WinCfg.zeroPt, List.cons_append, List.nil_append, List.mem_cons,
                     List.not_mem_nil, or_false] at hx ⊢
                   rcases hx with h | h | h | h | h | h | h | h <;> simp only [h, true_or, or_true]))

/-- `o = p + q` by Algorithm 7 (`a = 0`, with `3b` in `S.b3`), its products
calls of `cold` if any: Algorithm 1 with `a = 0`. -/
theorem rcb0C_ok {M : Mod} {base : Addr} {size m : Nat} [NeZero m] {Sl : Nat → Prop} (hL : Lay M size Sl)
    (hm : UnitMod m (2 ^ (64 * M.n))) (cold : Option String) {S : RcbSlots} {p q o : Pt}
    (hA : RcbApart S p q o) (hSl : ∀ x ∈ rcbW S o ++ rcbR S p q, Sl x) {V : List Nat} {E : Nat → Fin m}
    {s : State} (hI : Inv M base size m Sl V E s) (hV : ∀ x ∈ rcbR S p q, x ∈ V) :
    WP isa (coldFB cold M (rcb0 S p q o)).inline s fun s' => ProgKeep M base (rcbW S o) s s' ∧
      Inv M base size m Sl ([o.x, o.y, o.z] ++ V) (runOps (rcb0 S p q o) E) s' ∧
      (runOps (rcb0 S p q o) E o.x, runOps (rcb0 S p q o) E o.y, runOps (rcb0 S p q o) E o.z) =
        VG.Proof.Weierstrass.rcbAdd 0 (E S.b3) (E p.x) (E p.y) (E p.z) (E q.x) (E q.y) (E q.z) := by
  rw [rcb0_eq]
  cases cold with
  | none =>
    exact WP.mono (ofN_ok hL hm rcb0N_ok hA hSl hI hV) fun s' ⟨k, I, v⟩ =>
      ⟨k, I, v.trans ((rcb0N_run _).trans (rcbAdd0_eq ..))⟩
  | some f =>
    exact WP.mono (ofN_ok (M := coldMod f M) ⟨hL.le, hL.apart, hL.mo, hL.tmp⟩ hm rcb0N_ok hA hSl
      (hI.coldMod f) hV) fun s' ⟨k, I, v⟩ =>
      ⟨⟨k.gpr, k.rd, k.wr, k.mem⟩, I.of_coldMod hI.mod, v.trans ((rcb0N_run _).trans (rcbAdd0_eq ..))⟩

/-- `winN_ok`, its products calls of `cold` if any. -/
theorem winNC_ok {K : WinCfg} {C : Curve} {base : Addr} {size : Nat} (hL : WinLay K size)
    (hp : UnitMod C.p (2 ^ (64 * K.M.n))) (cold : Option String) {N : List FOp} (hN : NumOk N)
    {p q o : Pt} (hAp : RcbApart K.S p q o) (hSl : ∀ x ∈ rcbW K.S o ++ rcbR K.S p q, x ∈ winSlots K)
    (hW : ∀ x ∈ rcbW K.S o, x ∈ winOther K) {V : List Nat} {E : Nat → Fe C} {s : State}
    (hI : Inv K.M base size C.p (· ∈ winSlots K) V E s) (hV : ∀ x ∈ rcbR K.S p q, x ∈ V) :
    WP isa (coldFB cold K.M (ofN N K.S p q o)).inline s fun s' => KeepRegs (clob K.M.n) s s' ∧
      Unch base (loopW K) s.mem s'.mem ∧ ∃ E' : Nat → Fe C,
      Inv K.M base size C.p (· ∈ winSlots K) ([o.x, o.y, o.z] ++ V) E' s' ∧
      (∀ x, x ∉ rcbW K.S o → E' x = E x) ∧
      (E' o.x, E' o.y, E' o.z) = (runOps N (fun y => E (rcbσ K.S p q o y)) 6,
        runOps N (fun y => E (rcbσ K.S p q o y)) 7, runOps N (fun y => E (rcbσ K.S p q o y)) 8) := by
  cases cold with
  | none => exact winN_ok hL hp hN hAp hSl hW hI hV
  | some f =>
    refine WP.mono (ofN_ok (M := coldMod f K.M) ⟨hL.lay.le, hL.lay.apart, hL.lay.mo, hL.lay.tmp⟩ hp hN
      hAp hSl (hI.coldMod f) hV) fun s' ⟨k, I, v⟩ => ⟨⟨k.gpr, k.rd, k.wr⟩, k.unch.mono fun w hw => ?_, _,
        I.of_coldMod hI.mod, fun x hx => runOps_of_not_out _ _ fun op hop h => hx (h ▸ ofN_out hN op hop), v⟩
    simp only [loopW, List.mem_append, List.mem_map, List.mem_singleton] at hw ⊢
    rcases hw with ⟨y, hy, rfl⟩ | rfl
    · exact Or.inl ⟨y, hW y hy, rfl⟩
    · exact Or.inr rfl

/-- `winCopy_ok`, for any program computing the sum into `D`. -/
theorem winCopyG_ok {K : WinCfg} {C : Curve} {base : Addr} {size : Nat} (hL : WinLay K size)
    {prog : Prog isa} {V : List Nat} {E' : Nat → Fe C} {v : Fe C × Fe C × Fe C}
    {s : State} (hs : Scr s base size)
    (W : WP isa prog.inline s fun s' => ProgKeep K.M base (rcbW K.S K.D) s s' ∧
      Inv K.M base size C.p (· ∈ winSlots K) ([K.D.x, K.D.y, K.D.z] ++ V) E' s' ∧
      (E' K.D.x, E' K.D.y, E' K.D.z) = v) :
    WP isa (Code.seq prog (.block (copyPt K.M.n K.R K.D))).inline s (SumPostW K C base size v s) := by
  refine WP.seq ((WP.mono W fun s₁ h₁ => ?_))
  obtain ⟨k₁, I₁, v₁⟩ := h₁
  obtain ⟨hle, hap, hne, ho⟩ := winRD hL
  refine WP.mono (copyPt_ok (k₁.scr hs) hle hap hne ho) fun s₂ ⟨wx, wy, wz, k₂, U₂⟩ => ?_
  obtain hDx : K.D.x ∈ [K.D.x, K.D.y, K.D.z] ++ V := by simp
  obtain hDy : K.D.y ∈ [K.D.x, K.D.y, K.D.z] ++ V := by simp
  obtain hDz : K.D.z ∈ [K.D.x, K.D.y, K.D.z] ++ V := by simp
  refine ⟨(k₁.scr hs).of_keepRegs k₂ (by decide), ?_, ?_, ?_, ?_⟩
  · have c1 : ∀ r ∈ [Reg.rax], r ∈ clob K.M.n := by intro r hr; simp at hr; subst hr; simp [clob]
    exact (⟨k₁.gpr, k₁.rd, k₁.wr⟩ : KeepRegs (clob K.M.n) s s₁).trans (k₂.mono c1)
  · refine (k₁.unch.trans U₂).mono ?_
    intro w hw
    simp only [winOther, rcbW, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false,
      List.cons_append, List.nil_append] at hw ⊢
    grind
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · rw [wx]; exact I₁.lt _ hDx
    · rw [wy]; exact I₁.lt _ hDy
    · rw [wz]; exact I₁.lt _ hDz
  · rw [← v₁]
    show (toM _ _ _, toM _ _ _, toM _ _ _) = _
    rw [wx, wy, wz, I₁.val _ hDx, I₁.val _ hDy, I₁.val _ hDz]

/-- `R = R + E` by Algorithm 7, `3 b R mod p` in `neg`, into `D` (`add0`),
then copied: `winAdd_ok`. -/
theorem winAdd0N_ok {K : WinCfg} {C : Curve} {base : Addr} {size : Nat} {cold : Option String} (hL : WinLay K size)
    (hp : UnitMod C.p (2 ^ (64 * K.M.n))) {s : State} (hs : Scr s base size)
    (hM : ModOkW K.M size C.p s.mem base)
    (hlt : ∀ x ∈ rcbR { K.S with b3 := K.neg } K.R K.E, wordsVal s.mem base x K.M.n < C.p) :
    WP isa (Code.seq (coldFB cold K.M (rcb0 { K.S with b3 := K.neg } K.R K.E K.D)) (.block (copyPt K.M.n K.R K.D))).inline s
      (SumPostW K C base size (VG.Proof.Weierstrass.rcbAdd 0
        (tmv C K.M.n base s K.neg)
        (tmv C K.M.n base s K.R.x) (tmv C K.M.n base s K.R.y) (tmv C K.M.n base s K.R.z)
        (tmv C K.M.n base s K.E.x) (tmv C K.M.n base s K.E.y) (tmv C K.M.n base s K.E.z)) s) := by
  obtain hO : ∀ x ∈ rcbW { K.S with b3 := K.neg } K.D ++ rcbR { K.S with b3 := K.neg } K.R K.E,
      x ∈ winSlots K := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact winOther_mem (List.mem_append_right _ hx)
    simp only [rcbR, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> win_mem
  obtain hI : Inv K.M base size C.p (· ∈ winSlots K) (rcbR { K.S with b3 := K.neg } K.R K.E)
      (tmv C K.M.n base s) s :=
    ⟨hs, hM, fun x hx => hO x (List.mem_append_right _ hx), hlt, fun _ _ => rfl⟩
  exact winCopyG_ok (V := rcbR { K.S with b3 := K.neg } K.R K.E) hL hs
    (rcb0C_ok hL.lay hp cold (winRcbApart_N hL) hO hI (fun x hx => hx))

/-- `R = R + E`, for `R` representing `PR` and `E` `PQ`, with `3 b R mod p` in
`neg`. -/
theorem sumStep0N_ok {K : WinCfg} {C : Curve} {base : Addr} {size k : Nat} {cold : Option String} (hL : WinLay K size)
    (hp : UnitMod C.p (2 ^ (64 * K.M.n))) (hC : Law C) {P : Point C}
    {Rp : Fe C → Fe C → Fe C → Point C → Prop}
    {s₀ s : State} (hF : WinFixedA K C base s₀ P k) (hS : WinStR K C base size Rp P s₀ s)
    {PR PQ : Point C} (hPR : onCurve C PR = true) (hPQ : onCurve C PQ = true)
    (hltR : ∀ x ∈ [K.R.x, K.R.y, K.R.z], wordsVal s.mem base x K.M.n < C.p)
    (hltq : ∀ x ∈ [K.E.x, K.E.y, K.E.z], wordsVal s.mem base x K.M.n < C.p)
    (hR : Rep C (tmv C K.M.n base s K.R.x) (tmv C K.M.n base s K.R.y) (tmv C K.M.n base s K.R.z) PR)
    (hQ : Rep C (tmv C K.M.n base s K.E.x) (tmv C K.M.n base s K.E.y) (tmv C K.M.n base s K.E.z) PQ)
    {b3 : Nat} (hnv : wordsVal s.mem base K.neg K.M.n = b3) (hb : b3 < C.p)
    (hbm : toM C.p (2 ^ (64 * K.M.n)) b3 = Fin.ofNat C.p (3 * C.b)) (ha0 : A0 C) :
    WP isa (Code.seq (coldFB cold K.M (rcb0 { K.S with b3 := K.neg } K.R K.E K.D)) (.block (copyPt K.M.n K.R K.D))).inline s fun s' =>
      WinStR K C base size Rp P s₀ s' ∧ s'.gpr .rbx = s.gpr .rbx ∧
      (∀ x ∈ [K.R.x, K.R.y, K.R.z], wordsVal s'.mem base x K.M.n < C.p) ∧
      Rep C (tmv C K.M.n base s' K.R.x) (tmv C K.M.n base s' K.R.y) (tmv C K.M.n base s' K.R.z)
        (Spec.Weierstrass.add PR PQ) := by
  obtain ⟨-, -, ro_lt, -⟩ := hS.ro_tmvA hL hF
  obtain tb : tmv C K.M.n base s K.neg = Fin.ofNat C.p (3 * C.b) := by
    show toM _ _ _ = _; rw [hnv]; exact hbm
  obtain hlt : ∀ x ∈ rcbR { K.S with b3 := K.neg } K.R K.E, wordsVal s.mem base x K.M.n < C.p := by
    intro x hx
    simp only [rcbR, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ro_lt _ (by simp [winRo])
    · rw [hnv]; exact hb
    · exact hltR _ (by simp)
    · exact hltR _ (by simp)
    · exact hltR _ (by simp)
    · exact hltq _ (by simp)
    · exact hltq _ (by simp)
    · exact hltq _ (by simp)
  refine WP.mono (winAdd0N_ok hL hp hS.scr hS.mod hlt) fun s' S => ?_
  have hV := S.val
  rw [tb, ← ha0] at hV
  exact ⟨hS.next hL S.scr (S.keep.mono clob_powClob) S.unch, S.keep.gpr _ (rbx_not_clob _), S.lt,
    hC.add hPR hPQ hR hQ hV.symm⟩

/-- An entry of the table: `D = E + P` (`[m + 1]P`), `E = D`, and `D` into
entry `m + 1`. -/
theorem buildStep0_ok {K : WinCfg} {cold : Option String} {C : Curve} {base : Addr} {size k : Nat} (hL : WinLay K size)
    (hX : WinX K size) (hp : UnitMod C.p (2 ^ (64 * K.M.n))) (hC : Law C) {P : Point C}
    (hP : onCurve C P = true) (hpn : C.p < 2 ^ (64 * K.M.n)) {s₀ : State}
    (hF : WinFixedA K C base s₀ P k) {m : Nat} (h1 : 1 ≤ m)
    (h7 : m ≤ 7) {s : State} (hI : BuildInvE K C base size P s₀ m s) {b3 : Nat} (hb : b3 < C.p)
    (hbm : toM C.p (2 ^ (64 * K.M.n)) b3 = Fin.ofNat C.p (3 * C.b))
    (ha0 : A0 C) :
    WP isa (WinCfg.buildStep0 K b3 cold).inline s fun s' =>
      BuildInvE K C base size P s₀ (m + 1) s' ∧ s'.zf = some (decide (8 - (m + 1) = 0)) := by
  have hn := hI.inv.scr.nowrap
  rw [WinCfg.buildStep0, WinCfg.add0]
  simp only [Code.inline]
  refine WP.seq (WP.mono (decRbx_ok s (j := 8 - m) (by omega_using [h1, h7]) (by omega_using [h1, h7]) hI.rbx) fun s₁ ⟨x₁, k₁⟩ => ?_)
  obtain hs₁ := hI.inv.scr.of_keeps k₁ (by decide)
  have m₁ : s₁.mem = s.mem := k₁.2.1
  -- `3 b R mod p` in `neg`, and `P` copied to `R`.
  obtain ⟨rxy, rxz, ryz, hRo, -, -, -, hEo, -, -⟩ := hL.other_ne
  obtain wR : ∀ x ∈ [K.R.x, K.R.y, K.R.z, K.neg], x ∈ winOther K := by
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> win_mem
  obtain wP : ∀ x ∈ [K.P.x, K.P.y, K.P.z], x ∈ winRo K := by
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> simp [winRo]
  refine WP.seq ?_
  rw [WP.block_append_iff]
  refine WP.mono (setConst_ok hs₁ (n := K.M.n) (o := K.neg) (x := b3)
    (hL.lay.le K.neg (winOther_mem (wR _ (by simp)))) (Nat.lt_trans hb hpn)) fun s₁a ⟨ea, ka, Oa⟩ => ?_
  obtain hs₁a := hs₁.of_keepRegs ka (by decide)
  refine WP.mono (copyPt_ok hs₁a (o := K.R) (a := K.P) (n := K.M.n)
    (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hL.lay.le _ (winOther_mem (wR _ (by simp)))
      · exact hL.lay.le _ (winOther_mem (wR _ (by simp)))
      · exact hL.lay.le _ (winOther_mem (wR _ (by simp)))
      · exact hL.lay.le _ (winRo_slots K _ (wP _ (by simp)))
      · exact hL.lay.le _ (winRo_slots K _ (wP _ (by simp)))
      · exact hL.lay.le _ (winRo_slots K _ (wP _ (by simp))))
    (fun x hx y hy hxy => hL.lay.apart x y (winOther_mem (wR x (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
        rcases hx with h | h | h <;> simp [h]))) (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl | rfl | rfl | rfl
        · exact winOther_mem (wR _ (by simp))
        · exact winOther_mem (wR _ (by simp))
        · exact winOther_mem (wR _ (by simp))
        · exact winRo_slots K _ (wP _ (by simp))
        · exact winRo_slots K _ (wP _ (by simp))
        · exact winRo_slots K _ (wP _ (by simp))) hxy)
    (fun x hx hxP => hL.ro x (wP x hxP) (wR x (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
        rcases hx with h | h | h <;> simp [h])))
    ⟨rxy, rxz, ryz⟩) fun s₁' ⟨r1, r2, r3, kb, Ub⟩ => ?_
  obtain hs₁' := hs₁a.of_keepRegs kb (by decide)
  obtain Upre : Unch base ([(K.neg, 8 * K.M.n)] ++ [(K.R.x, 8 * K.M.n), (K.R.y, 8 * K.M.n),
      (K.R.z, 8 * K.M.n)]) s₁.mem s₁'.mem := Oa.unch.trans Ub
  obtain hpreW : ∀ w ∈ [(K.neg, 8 * K.M.n)] ++ [(K.R.x, 8 * K.M.n), (K.R.y, 8 * K.M.n),
      (K.R.z, 8 * K.M.n)], w ∈ winW K := by
    intro w hw
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    simp only [winW, List.mem_append, List.mem_map]
    refine Or.inl ⟨w.1, winOther_ws K _ (wR _ ?_), ?_⟩
    · rcases hw with rfl | rfl | rfl | rfl <;> simp
    · rcases hw with rfl | rfl | rfl | rfl <;> rfl
  obtain Ua : Unch base (winW K) s₀.mem s₁a.mem :=
    (hI.inv.unch.trans (by rw [← m₁]; exact Oa.unch)).mono fun w hw => by
      rcases List.mem_append.mp hw with h | h
      · exact h
      · exact hpreW w (List.mem_append_left _ h)
  obtain U₁' : Unch base (winW K) s₀.mem s₁'.mem :=
    (hI.inv.unch.trans (by rw [← m₁]; exact Upre)).mono fun w hw => by
      rcases List.mem_append.mp hw with h | h
      · exact h
      · exact hpreW w h
  obtain tN : tmv C K.M.n base s₁' K.neg = Fin.ofNat C.p (3 * C.b) := by
    show toM _ _ _ = _
    rw [Ub.wordsVal (fun w hw => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        obtain hne : ∀ y ∈ [K.R.x, K.R.y, K.R.z], K.neg ≠ y := fun y hy e =>
          hRo y hy (by rw [← e]; simp)
        rcases hw with rfl | rfl | rfl <;>
          exact hL.lay.apart _ _ (winOther_mem (wR _ (by simp))) (winOther_mem (wR _ (by simp)))
            (hne _ (by simp)))
      (by have := hL.lay.le K.neg (winOther_mem (wR _ (by simp))); omega_using [hn, this]), ea]
    exact hbm
  obtain ro_lt : ∀ x ∈ winRo K, wordsVal s₁'.mem base x K.M.n < C.p := fun x hx => by
    rw [winRo_val hL U₁' hn hx]; exact hF.ro_lt x hx
  obtain vR : ∀ x ∈ [(K.R.x, K.P.x), (K.R.y, K.P.y), (K.R.z, K.P.z)],
      wordsVal s₁'.mem base x.1 K.M.n = wordsVal s₀.mem base x.2 K.M.n := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · rw [r1, winRo_val hL Ua hn (wP _ (by simp))]
    · rw [r2, winRo_val hL Ua hn (wP _ (by simp))]
    · rw [r3, winRo_val hL Ua hn (wP _ (by simp))]
  obtain vE : ∀ x ∈ [K.E.x, K.E.y, K.E.z], wordsVal s₁'.mem base x K.M.n = wordsVal s.mem base x K.M.n := by
    intro x hx
    obtain hxo : x ∈ winOther K := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> win_mem
    rw [← m₁]
    refine Upre.wordsVal (fun w hw => ?_) (by have := hL.lay.le x (winOther_mem hxo); omega_using [hn, this])
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    obtain hxE : x ∈ [K.E.x, K.E.y, K.E.z, K.neg] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
      rcases hx with h' | h' | h' <;> simp [h']
    obtain hne : ∀ y ∈ [K.neg, K.R.x, K.R.y, K.R.z], x ≠ y := by
      intro y hy e
      subst e
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with h | h | h | h
      · exact hEo x hx (by rw [h]; exact List.mem_cons_self ..)
      all_goals exact hRo x (by simp [h]) (List.mem_append_left _ hxE)
    rcases hw with rfl | rfl | rfl | rfl <;>
      exact hL.lay.apart _ _ (winOther_mem hxo) (winOther_mem (wR _ (by simp))) (hne _ (by simp))
  obtain hO : ∀ x ∈ rcbW { K.S with b3 := K.neg } K.D ++ rcbR { K.S with b3 := K.neg } K.R K.E,
      x ∈ winSlots K := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact winOther_mem (List.mem_append_right _ hx)
    simp only [rcbR, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> win_mem
  obtain hlt : ∀ x ∈ rcbR { K.S with b3 := K.neg } K.R K.E, wordsVal s₁'.mem base x K.M.n < C.p := by
    intro x hx
    simp only [rcbR, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ro_lt _ (by simp [winRo])
    · exact lt_of_eq_of_lt (by
        rw [Ub.wordsVal (fun w hw => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
            obtain hne : ∀ y ∈ [K.R.x, K.R.y, K.R.z], K.neg ≠ y := fun y hy e =>
              hRo y hy (by rw [← e]; simp)
            rcases hw with rfl | rfl | rfl <;>
              exact hL.lay.apart _ _ (winOther_mem (wR _ (by simp))) (winOther_mem (wR _ (by simp)))
                (hne _ (by simp)))
          (by have := hL.lay.le K.neg (winOther_mem (wR _ (by simp))); omega_using [hn, this]), ea]) hb
    · rw [vR (K.R.x, K.P.x) (by simp)]; exact hF.ro_lt _ (by simp [winRo])
    · rw [vR (K.R.y, K.P.y) (by simp)]; exact hF.ro_lt _ (by simp [winRo])
    · rw [vR (K.R.z, K.P.z) (by simp)]; exact hF.ro_lt _ (by simp [winRo])
    · rw [vE _ (by simp)]; exact hI.lt _ (by simp)
    · rw [vE _ (by simp)]; exact hI.lt _ (by simp)
    · rw [vE _ (by simp)]; exact hI.lt _ (by simp)
  obtain hI₁ : Inv K.M base size C.p (· ∈ winSlots K) (rcbR { K.S with b3 := K.neg } K.R K.E)
      (tmv C K.M.n base s₁') s₁' :=
    ⟨hs₁', hI.inv.mod.unch ((by rw [← m₁]; exact Upre : Unch base _ s.mem s₁'.mem).mono hpreW)
      (winW_mo hL hI.inv.mod) hn, fun x hx => hO x (List.mem_append_right _ hx),
      hlt, fun _ _ => rfl⟩
  obtain W := rcb0C_ok hL.lay hp cold (winRcbApart_N hL) hO hI₁ (fun x hx => hx)
  refine WP.seq ((WP.mono W fun s₂ ⟨k₂, I₂, v₂⟩ => ?_))
  -- `D` is `[m + 1]P`.
  obtain hox : K.D.x ∈ [K.D.x, K.D.y, K.D.z] ++ rcbR { K.S with b3 := K.neg } K.R K.E := by
    simp
  obtain hoy : K.D.y ∈ [K.D.x, K.D.y, K.D.z] ++ rcbR { K.S with b3 := K.neg } K.R K.E := by
    simp
  obtain hoz : K.D.z ∈ [K.D.x, K.D.y, K.D.z] ++ rcbR { K.S with b3 := K.neg } K.R K.E := by
    simp
  obtain dlt : ∀ x ∈ [K.D.x, K.D.y, K.D.z], wordsVal s₂.mem base x K.M.n < C.p := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact I₂.lt _ hox
    · exact I₂.lt _ hoy
    · exact I₂.lt _ hoz
  obtain dRep : Rep C (tmv C K.M.n base s₂ K.D.x) (tmv C K.M.n base s₂ K.D.y) (tmv C K.M.n base s₂ K.D.z)
      (mul (m + 1) P) := by
    obtain hS : (tmv C K.M.n base s₂ K.D.x, tmv C K.M.n base s₂ K.D.y, tmv C K.M.n base s₂ K.D.z) =
        VG.Proof.Weierstrass.rcbAdd 0 (tmv C K.M.n base s₁' K.neg)
          (tmv C K.M.n base s₁' K.R.x) (tmv C K.M.n base s₁' K.R.y) (tmv C K.M.n base s₁' K.R.z)
          (tmv C K.M.n base s₁' K.E.x) (tmv C K.M.n base s₁' K.E.y) (tmv C K.M.n base s₁' K.E.z) := by
      rw [← v₂]
      show (toM _ _ _, toM _ _ _, toM _ _ _) = _
      rw [I₂.val _ hox, I₂.val _ hoy, I₂.val _ hoz]
    obtain tR : ∀ x ∈ [(K.R.x, K.P.x), (K.R.y, K.P.y), (K.R.z, K.P.z)],
        tmv C K.M.n base s₁' x.1 = tmv C K.M.n base s₀ x.2 := fun x hx => by
      show toM _ _ _ = toM _ _ _; rw [vR x hx]
    obtain tE : ∀ x ∈ [K.E.x, K.E.y, K.E.z], tmv C K.M.n base s₁' x = tmv C K.M.n base s x := fun x hx => by
      show toM _ _ _ = toM _ _ _; rw [vE x hx]
    rw [← ha0, tN, tR (K.R.x, K.P.x) (by simp), tR (K.R.y, K.P.y) (by simp), tR (K.R.z, K.P.z) (by simp), tE _ (by simp),
      tE _ (by simp), tE _ (by simp)] at hS
    obtain hPr : Rep C (tmv C K.M.n base s₀ K.P.x) (tmv C K.M.n base s₀ K.P.y)
        (tmv C K.M.n base s₀ K.P.z) (mul 1 P) := by rw [mul_one_pt]; exact hF.pt
    obtain hR := hC.add (hC.onCurve_mul hP 1) (hC.onCurve_mul hP m) hPr hI.rep hS.symm
    rw [hC.add_mul_mul hP, Nat.add_comm] at hR
    exact hR
  obtain hs₂ := k₂.scr hs₁'
  have U₂ := k₂.unch
  -- `E = D`.
  obtain eO : ∀ y ∈ [K.E.x, K.E.y, K.E.z, K.D.x, K.D.y, K.D.z], y ∈ winOther K := by
    intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;> win_mem
  obtain ⟨-, -, -, -, exy, exz, eyz, hED, -, -⟩ := hL.other_ne
  obtain hEd : ∀ x ∈ [K.E.x, K.E.y, K.E.z], x ∉ [K.D.x, K.D.y, K.D.z] := by
    intro x hx hd
    refine hED x hx (List.mem_cons_of_mem _ ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> simp [rcbW]
  refine WP.seq (WP.mono (copyPt_ok hs₂ (o := K.E) (a := K.D) (n := K.M.n)
    (fun x hx => hL.lay.le x (winOther_mem (eO x hx)))
    (fun x hx y hy hxy => hL.apart₂ (winOther_ws K x (eO x (List.mem_append_left [K.D.x, K.D.y, K.D.z] hx)))
      (winOther_ws K y (eO y hy)) hxy) hEd ⟨exy, exz, eyz⟩) fun s₃ ⟨e1, e2, e3, k₃, U₃⟩ => ?_)
  obtain hs₃ := hs₂.of_keepRegs k₃ (by decide)
  obtain x₃ : s₃.gpr .rbx = BitVec.ofNat 64 (7 - m) := by
    rw [k₃.gpr _ (by decide), k₂.gpr _ (rbx_not_clob _), kb.gpr _ (by decide), ka.gpr _ (by decide), x₁]
    congr 1; omega_using [h1, h7]
  -- `D` into entry `m + 1`.
  refine WP.seq (WP.mono (storeEntry_ok hL hX (i := 7 - m) (by omega_using [h1, h7]) hs₃ x₃)
    fun s₄ ⟨f1, f2, f3, k₄, U₄⟩ => ?_)
  rw [show 8 - (7 - m) = m + 1 by omega_using [h1, h7]] at f1 f2 f3 U₄
  obtain hs₄ := hs₃.of_keepRegs k₄ (by decide)
  obtain x₄ : s₄.gpr .rbx = BitVec.ofNat 64 (7 - m) := by rw [k₄.gpr _ (by decide), x₃]
  refine WP.mono (testRbx_ok s₄ (j := 7 - m) (by omega_using [h1, h7]) x₄) fun s₅ ⟨z₅, k₅⟩ => ?_
  have m₅ : s₅.mem = s₄.mem := k₅.2.1
  obtain b64 : ∀ x ∈ winSlots K, x + 8 * K.M.n ≤ 2 ^ 64 := fun x hx => by
    have := hL.lay.le x hx; omega_using [this, hn]
  obtain sT := tblPt_slots K (m := m + 1) (by omega_using [h1, h7]) (by omega_using [h1, h7])
  -- `D` is kept by the copy into `E`, and `E` by the store.
  obtain dE : ∀ x ∈ [K.D.x, K.D.y, K.D.z], wordsVal s₃.mem base x K.M.n = wordsVal s₂.mem base x K.M.n := by
    intro x hx
    refine U₃.wordsVal (fun w hw => ?_) (b64 x (winOther_mem (eO x (List.mem_append_right [K.E.x, K.E.y, K.E.z] hx))))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    obtain hxE : ∀ y ∈ [K.E.x, K.E.y, K.E.z], x ≠ y := fun y hy hxy => hEd y hy (hxy ▸ hx)
    rcases hw with rfl | rfl | rfl <;> dsimp only <;>
      exact hL.apart₂ (winOther_ws K x (eO x (List.mem_append_right [K.E.x, K.E.y, K.E.z] hx)))
        (winOther_ws K _ (eO _ (by simp))) (hxE _ (by simp))
  obtain tE : ∀ x ∈ [K.E.x, K.E.y, K.E.z], wordsVal s₄.mem base x K.M.n = wordsVal s₃.mem base x K.M.n := by
    intro x hx
    refine U₄.wordsVal (fun w hw => ?_) (b64 x (winOther_mem (eO x (List.mem_append_left [K.D.x, K.D.y, K.D.z] hx))))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    obtain hxo : x ∈ winRo K ++ winOther K := List.mem_append_right _ (eO x (List.mem_append_left [K.D.x, K.D.y, K.D.z] hx))
    rcases hw with rfl | rfl | rfl <;> dsimp only
    · obtain ⟨i, hi, e, -, -⟩ := tblPt_mem K (m := m + 1) (by omega_using [h1, h7]) (by omega_using [h1, h7]) _ (by simp : (K.tblPt (m + 1)).x ∈ _)
      rw [e]; exact hL.tbl_apart hxo hi
    · obtain ⟨i, hi, e, -, -⟩ := tblPt_mem K (m := m + 1) (by omega_using [h1, h7]) (by omega_using [h1, h7]) _ (by simp : (K.tblPt (m + 1)).y ∈ _)
      rw [e]; exact hL.tbl_apart hxo hi
    · obtain ⟨i, hi, e, -, -⟩ := tblPt_mem K (m := m + 1) (by omega_using [h1, h7]) (by omega_using [h1, h7]) _ (by simp : (K.tblPt (m + 1)).z ∈ _)
      rw [e]; exact hL.tbl_apart hxo hi
  obtain vEx : wordsVal s₅.mem base K.E.x K.M.n = wordsVal s₂.mem base K.D.x K.M.n := by
    rw [m₅, tE _ (by simp), e1]
  obtain vEy : wordsVal s₅.mem base K.E.y K.M.n = wordsVal s₂.mem base K.D.y K.M.n := by
    rw [m₅, tE _ (by simp), e2]
  obtain vEz : wordsVal s₅.mem base K.E.z K.M.n = wordsVal s₂.mem base K.D.z K.M.n := by
    rw [m₅, tE _ (by simp), e3]
  obtain vTx : wordsVal s₅.mem base (K.tblPt (m + 1)).x K.M.n = wordsVal s₂.mem base K.D.x K.M.n := by
    rw [m₅, f1, dE _ (by simp)]
  obtain vTy : wordsVal s₅.mem base (K.tblPt (m + 1)).y K.M.n = wordsVal s₂.mem base K.D.y K.M.n := by
    rw [m₅, f2, dE _ (by simp)]
  obtain vTz : wordsVal s₅.mem base (K.tblPt (m + 1)).z K.M.n = wordsVal s₂.mem base K.D.z K.M.n := by
    rw [m₅, f3, dE _ (by simp)]
  -- What the step writes: the addition's slots and temporary area, `E` and the entry.
  obtain UU := Upre.trans (U₂.trans (U₃.trans U₄))
  obtain L2 : ∀ w ∈ (rcbW K.S K.D).map (·, 8 * K.M.n) ++ [(K.M.tmp, 8 * K.M.n)],
      w = (K.M.tmp, 8 * K.M.n) ∨ ∃ y ∈ winOther K, w = (y, 8 * K.M.n) := by
    intro w hw
    rcases List.mem_append.mp hw with h | h
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
      exact Or.inr ⟨y, List.mem_append_right _ hy, rfl⟩
    · exact Or.inl (List.mem_singleton.mp h)
  obtain L3 : ∀ w ∈ [(K.E.x, 8 * K.M.n), (K.E.y, 8 * K.M.n), (K.E.z, 8 * K.M.n)],
      ∃ y ∈ winOther K, w = (y, 8 * K.M.n) := by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact ⟨_, by win_mem, rfl⟩
    · exact ⟨_, by win_mem, rfl⟩
    · exact ⟨_, by win_mem, rfl⟩
  obtain L4 : ∀ w ∈ [((K.tblPt (m + 1)).x, 8 * K.M.n), ((K.tblPt (m + 1)).y, 8 * K.M.n),
      ((K.tblPt (m + 1)).z, 8 * K.M.n)], ∃ y ∈ [(K.tblPt (m + 1)).x, (K.tblPt (m + 1)).y,
        (K.tblPt (m + 1)).z], w = (y, 8 * K.M.n) := by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact ⟨_, by simp, rfl⟩
    · exact ⟨_, by simp, rfl⟩
    · exact ⟨_, by simp, rfl⟩
  obtain split : ∀ {Q : Nat × Nat → Prop}, (w : Nat × Nat) →
      w ∈ ([(K.neg, 8 * K.M.n)] ++ [(K.R.x, 8 * K.M.n), (K.R.y, 8 * K.M.n), (K.R.z, 8 * K.M.n)]) ++
        ((rcbW K.S K.D).map (·, 8 * K.M.n) ++ [(K.M.tmp, 8 * K.M.n)] ++
        ([(K.E.x, 8 * K.M.n), (K.E.y, 8 * K.M.n), (K.E.z, 8 * K.M.n)] ++
          [((K.tblPt (m + 1)).x, 8 * K.M.n), ((K.tblPt (m + 1)).y, 8 * K.M.n),
            ((K.tblPt (m + 1)).z, 8 * K.M.n)])) →
      Q (K.M.tmp, 8 * K.M.n) → (∀ y ∈ winOther K, Q (y, 8 * K.M.n)) →
      (∀ y ∈ [(K.tblPt (m + 1)).x, (K.tblPt (m + 1)).y, (K.tblPt (m + 1)).z], Q (y, 8 * K.M.n)) → Q w := by
    intro Q w hw' qt qo qT
    rcases List.mem_append.mp hw' with hp | hw
    · simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact qo _ (wR _ (by simp))
      · exact qo _ (wR _ (by simp))
      · exact qo _ (wR _ (by simp))
      · exact qo _ (wR _ (by simp))
    rcases List.mem_append.mp hw with h | h
    · rcases L2 w h with rfl | ⟨y, hy, rfl⟩
      · exact qt
      · exact qo y hy
    · rcases List.mem_append.mp h with h | h
      · obtain ⟨y, hy, rfl⟩ := L3 w h; exact qo y hy
      · obtain ⟨y, hy, rfl⟩ := L4 w h; exact qT y hy
  obtain U : Unch base (winW K) s.mem s₅.mem := by
    rw [← m₁, m₅]
    refine UU.mono fun w hw => split w hw (by simp [winW])
      (fun y hy => by simp only [winW, List.mem_append, List.mem_map]; exact Or.inl ⟨y, winOther_ws K y hy, rfl⟩)
      (fun y hy => by simp only [winW, List.mem_append, List.mem_map]; exact Or.inl ⟨y, (sT y hy).2, rfl⟩)
  obtain keep : KeepRegs (powClob K.M.n) s s₅ := by
    obtain c1 : ∀ r ∈ [Reg.rax], r ∈ powClob K.M.n := by intro r hr; simp at hr; subst hr; simp [powClob, clob]
    obtain c3 : ∀ r ∈ [Reg.rax, .rcx, .rdx], r ∈ powClob K.M.n := by
      intro r hr; simp at hr; rcases hr with rfl | rfl | rfl <;> simp [powClob, clob]
    exact (((Keeps.regs k₁).mono fun r hr => by simp at hr; simp [hr, powClob]).trans
      ((ka.mono c1).trans ((kb.mono c1).trans
      ((⟨fun r hr => k₂.gpr r fun h => hr (mem_powClob_of_clob h), k₂.rd, k₂.wr⟩ :
        KeepRegs (powClob K.M.n) s₁' s₂).trans ((k₃.mono c1).trans ((k₄.mono c3).trans
          ((Keeps.regs k₅).mono fun r hr => by simp at hr)))))))
  refine ⟨⟨⟨hs₄.of_keeps k₅ (by decide), hI.inv.keep.trans keep,
    (hI.inv.unch.trans U).mono fun w hw => by rcases List.mem_append.mp hw with h | h <;> exact h,
    hI.inv.mod.unch U (winW_mo hL hI.inv.mod) hn, fun j hj1 hjm => ?_⟩, ?_, ?_, ?_⟩, ?_⟩
  · rcases Nat.lt_or_ge j (m + 1) with hj | hj
    · -- An entry built before keeps its numbers.
      obtain Tj := hI.inv.tbl j hj1 (by omega_using [h1, h7, hj1, hjm, hj])
      obtain sj := tblPt_slots K (m := j) hj1 (by omega_using [h1, h7, hj1, hjm, hj])
      obtain e : ∀ x ∈ [(K.tblPt j).x, (K.tblPt j).y, (K.tblPt j).z],
          wordsVal s₅.mem base x K.M.n = wordsVal s.mem base x K.M.n := by
        intro x hx
        rw [← m₁, m₅]
        obtain ⟨i, hi, hxi, -, -⟩ := tblPt_mem K hj1 (by omega_using [h1, h7, hj1, hjm, hj]) x hx
        refine UU.wordsVal (fun w hw => split (Q := fun w =>
            x + 8 * K.M.n ≤ w.1 ∨ w.1 + w.2 ≤ x) w hw
          (by rw [hxi]; exact hL.lay.tmp _ (by
            simp only [winSlots, List.mem_append]; exact Or.inr (winTbl_mem K hi)))
          (fun y hy => by rw [hxi]; exact (hL.tbl_apart (List.mem_append_right _ hy) hi).symm)
          (fun y hy => tbl_apart_entry (K := K) hj1 (by omega_using [h1, h7, hj1, hjm, hj]) (by omega_using [h1, h7, hj1, hjm, hj]) (by omega_using [h1, h7, hj1, hjm, hj]) (by omega_using [h1, h7, hj1, hjm, hj]) x hx
            y hy)) (b64 _ (sj _ hx).1)
      refine ⟨fun x hx => by rw [e x hx]; exact Tj.1 x hx, ?_⟩
      obtain ex : ∀ x ∈ [(K.tblPt j).x, (K.tblPt j).y, (K.tblPt j).z],
          tmv C K.M.n base s₅ x = tmv C K.M.n base s x := fun x hx => by
        show toM _ _ _ = toM _ _ _; rw [e x hx]
      rw [ex _ (by simp), ex _ (by simp), ex _ (by simp)]
      exact Tj.2
    · obtain rfl : j = m + 1 := by omega_using [hjm, hj]
      refine ⟨fun x hx => ?_, ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl
        · rw [vTx]; exact dlt _ (by simp)
        · rw [vTy]; exact dlt _ (by simp)
        · rw [vTz]; exact dlt _ (by simp)
      · show Rep C (toM _ _ _) (toM _ _ _) (toM _ _ _) _
        rw [vTx, vTy, vTz]; exact dRep
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · rw [vEx]; exact dlt _ (by simp)
    · rw [vEy]; exact dlt _ (by simp)
    · rw [vEz]; exact dlt _ (by simp)
  · show Rep C (toM _ _ _) (toM _ _ _) (toM _ _ _) _
    rw [vEx, vEy, vEz]; exact dRep
  · rw [k₅.1 _ (by decide), x₄]; congr 1; omega_using [h1, h7]
  · rw [z₅]; congr 1; simp only [decide_eq_decide]; omega_using [h1, h7]

/-- The table `[1 … 8]P`. -/
theorem build0_ok {K : WinCfg} {cold : Option String} {C : Curve} {base : Addr} {size k : Nat} (hL : WinLay K size)
    (hX : WinX K size) (hp : UnitMod C.p (2 ^ (64 * K.M.n))) (hC : Law C) {P : Point C}
    (hP : onCurve C P = true) {s : State} (hs : Scr s base size) (hM : ModOkW K.M size C.p s.mem base)
    (hF : WinFixedA K C base s P k) (hpn : C.p < 2 ^ (64 * K.M.n)) {b3 : Nat} (hb : b3 < C.p)
    (hbm : toM C.p (2 ^ (64 * K.M.n)) b3 = Fin.ofNat C.p (3 * C.b))
    (ha0 : A0 C) :
    WP isa (WinCfg.build0 K b3 cold).inline s (BuildInv K C base size P s 8) := by
  have hn := hs.nowrap
  obtain s1 := tblPt_slots K (m := 1) (Nat.le_refl _) (by omega_arith)
  obtain pRo : ∀ x ∈ [K.P.x, K.P.y, K.P.z], x ∈ winRo K := by
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> simp [winRo]
  obtain eO : ∀ x ∈ [K.E.x, K.E.y, K.E.z], x ∈ winOther K := by
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> win_mem
  obtain b64 : ∀ x ∈ winSlots K, x + 8 * K.M.n ≤ 2 ^ 64 := fun x hx => by
    have := hL.lay.le x hx; omega_arith
  -- `[1]P = P`.
  obtain tP : ∀ x ∈ [(K.tblPt 1).x, (K.tblPt 1).y, (K.tblPt 1).z], ∀ y ∈ [K.P.x, K.P.y, K.P.z],
      x + 8 * K.M.n ≤ y ∨ y + 8 * K.M.n ≤ x := by
    intro x hx y hy
    obtain ⟨i, hi, rfl, -, -⟩ := tblPt_mem K (m := 1) (Nat.le_refl _) (by omega_arith) x hx
    exact (hL.tbl_apart (List.mem_append_left _ (pRo y hy)) hi).symm
  obtain ne1 : (K.tblPt 1).x ≠ (K.tblPt 1).y ∧ (K.tblPt 1).x ≠ (K.tblPt 1).z ∧
      (K.tblPt 1).y ≠ (K.tblPt 1).z := by
    rw [tblPt_x, tblPt_y, tblPt_z]
    exact ⟨hL.tbl_ne₂ (by omega_arith), hL.tbl_ne₂ (by omega_arith), hL.tbl_ne₂ (by omega_arith)⟩
  obtain slP : ∀ x ∈ [(K.tblPt 1).x, (K.tblPt 1).y, (K.tblPt 1).z, K.P.x, K.P.y, K.P.z], x ∈ winSlots K := by
    intro x hx
    rcases List.mem_append.mp (show x ∈ [(K.tblPt 1).x, (K.tblPt 1).y, (K.tblPt 1).z] ++
      [K.P.x, K.P.y, K.P.z] by simpa using hx) with h | h
    · exact (s1 x h).1
    · exact winRo_slots K x (pRo x h)
  rw [WinCfg.build0]
  simp only [Code.inline]
  refine WP.seq ?_
  rw [List.append_assoc, WP.block_append_iff]
  refine WP.mono (copyPt_ok hs (o := K.tblPt 1) (a := K.P) (n := K.M.n)
    (fun x hx => hL.lay.le x (slP x hx))
    (fun x hx y hy hxy => by
      rcases List.mem_append.mp (show y ∈ [(K.tblPt 1).x, (K.tblPt 1).y, (K.tblPt 1).z] ++
        [K.P.x, K.P.y, K.P.z] by simpa using hy) with h | h
      · exact hL.apart₂ (s1 x hx).2 (s1 y h).2 hxy
      · exact tP x hx y h)
    (fun x hx h => by have := tP x hx x h; have := hL.n0; omega_arith) ne1) fun s₁ ⟨a1, a2, a3, k₁, U₁⟩ => ?_
  obtain hs₁ := hs.of_keepRegs k₁ (by decide)
  -- `E = P`.
  obtain ⟨-, -, -, -, exy, exz, eyz, -⟩ := hL.other_ne
  obtain eP : ∀ x ∈ [K.E.x, K.E.y, K.E.z], ∀ y ∈ [K.P.x, K.P.y, K.P.z], x ≠ y := fun x hx y hy h =>
    hL.ro y (pRo y hy) (h ▸ eO x hx)
  obtain slE : ∀ x ∈ [K.E.x, K.E.y, K.E.z, K.P.x, K.P.y, K.P.z], x ∈ winSlots K := by
    intro x hx
    rcases List.mem_append.mp (show x ∈ [K.E.x, K.E.y, K.E.z] ++ [K.P.x, K.P.y, K.P.z] from hx) with h | h
    · exact winOther_mem (eO x h)
    · exact winRo_slots K x (pRo x h)
  rw [WP.block_append_iff]
  refine WP.mono (copyPt_ok hs₁ (o := K.E) (a := K.P) (n := K.M.n)
    (fun x hx => hL.lay.le x (slE x hx))
    (fun x hx y hy hxy => hL.lay.apart x y (slE x (List.mem_append_left [K.P.x, K.P.y, K.P.z] hx)) (slE y hy) hxy)
    (fun x hx h => eP x hx x h rfl) ⟨exy, exz, eyz⟩) fun s₂ ⟨c1, c2, c3, k₂, U₂⟩ => ?_
  obtain hs₂ := hs₁.of_keepRegs k₂ (by decide)
  refine WP.mono (mov32Rbx_ok s₂ (j := 7) (by decide)) fun s₃ ⟨x₃, k₃⟩ => ?_
  -- The invariant for `[1]P`.
  obtain U : Unch base (winW K) s.mem s₃.mem := by
    rw [k₃.2.1]
    refine (U₁.trans U₂).mono fun w hw => ?_
    rcases List.mem_append.mp hw with h | h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      simp only [winW, List.mem_append, List.mem_map]
      rcases h with rfl | rfl | rfl
      · exact Or.inl ⟨_, (s1 _ (by simp)).2, rfl⟩
      · exact Or.inl ⟨_, (s1 _ (by simp)).2, rfl⟩
      · exact Or.inl ⟨_, (s1 _ (by simp)).2, rfl⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      simp only [winW, List.mem_append, List.mem_map]
      rcases h with rfl | rfl | rfl
      · exact Or.inl ⟨_, winOther_ws K _ (eO _ (by simp)), rfl⟩
      · exact Or.inl ⟨_, winOther_ws K _ (eO _ (by simp)), rfl⟩
      · exact Or.inl ⟨_, winOther_ws K _ (eO _ (by simp)), rfl⟩
  have m₃ : s₃.mem = s₂.mem := k₃.2.1
  -- `[1]P` is kept by the copy into `E`.
  obtain kT : ∀ x ∈ [(K.tblPt 1).x, (K.tblPt 1).y, (K.tblPt 1).z],
      wordsVal s₃.mem base x K.M.n = wordsVal s₁.mem base x K.M.n := by
    intro x hx
    rw [m₃]
    refine U₂.wordsVal (fun w hw => ?_) (b64 x (s1 x hx).1)
    obtain ⟨i, hi, rfl, -, -⟩ := tblPt_mem K (m := 1) (Nat.le_refl _) (by omega_arith) x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact (hL.tbl_apart (x := K.E.x) (List.mem_append_right _ (by win_mem)) hi).symm
    · exact (hL.tbl_apart (x := K.E.y) (List.mem_append_right _ (by win_mem)) hi).symm
    · exact (hL.tbl_apart (x := K.E.z) (List.mem_append_right _ (by win_mem)) hi).symm
  obtain kP : ∀ x ∈ [K.P.x, K.P.y, K.P.z], wordsVal s₁.mem base x K.M.n = wordsVal s.mem base x K.M.n := by
    intro x hx
    refine U₁.wordsVal (fun w hw => ?_) (b64 x (winRo_slots K x (pRo x hx)))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl <;>
      exact (tP _ (by simp) x hx).symm
  obtain c1' : ∀ r ∈ [Reg.rax], r ∈ powClob K.M.n := by intro r hr; simp at hr; subst hr; simp [powClob, clob]
  obtain I₁ : BuildInvE K C base size P s 1 s₃ := by
    refine ⟨⟨hs₂.of_keeps k₃ (by decide), ((k₁.mono c1').trans (k₂.mono c1')).trans
      ((Keeps.regs k₃).mono fun r hr => by simp at hr; simp [hr, powClob]), U, hM.unch U (winW_mo hL hM) hn,
      fun j hj1 hj => ?_⟩, fun x hx => ?_, ?_, by rw [x₃]⟩
    · obtain rfl : j = 1 := by omega_arith
      refine ⟨fun x hx => ?_, ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl
        · rw [kT _ (by simp), a1]; exact hF.ro_lt _ (by simp [winRo])
        · rw [kT _ (by simp), a2]; exact hF.ro_lt _ (by simp [winRo])
        · rw [kT _ (by simp), a3]; exact hF.ro_lt _ (by simp [winRo])
      · show Rep C (toM _ _ _) (toM _ _ _) (toM _ _ _) _
        rw [kT _ (by simp), kT _ (by simp), kT _ (by simp), a1, a2, a3, mul_one_pt]
        exact hF.pt
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rw [m₃]
      rcases hx with rfl | rfl | rfl
      · rw [c1, kP _ (by simp)]; exact hF.ro_lt _ (by simp [winRo])
      · rw [c2, kP _ (by simp)]; exact hF.ro_lt _ (by simp [winRo])
      · rw [c3, kP _ (by simp)]; exact hF.ro_lt _ (by simp [winRo])
    · show Rep C (toM _ _ _) (toM _ _ _) (toM _ _ _) _
      rw [m₃, c1, c2, c3, kP _ (by simp), kP _ (by simp), kP _ (by simp), mul_one_pt]
      exact hF.pt
  exact countLoop_ok (Inv := fun j t => BuildInvE K C base size P s (8 - j) t) (n := 7)
    (fun j t h1 h2 hi => WP.mono (buildStep0_ok hL hX hp hC hP hpn hF (m := 8 - j) (by omega_arith) (by omega_arith) hi hb hbm ha0)
      fun u ⟨I, z⟩ => ⟨by rw [show 8 - (j - 1) = 8 - j + 1 by omega_arith]; exact I,
        by rw [z]; congr 1; simp only [decide_eq_decide]; omega_arith⟩)
    (fun t hi => hi.inv) (by decide) I₁

/-- `o = 2 p` by Algorithm 9 (`a = 0`, with `3b` in `S.b3`), its products
calls of `cold` if any. -/
theorem dbl0C_ok {M : Mod} {base : Addr} {size m : Nat} [NeZero m] {Sl : Nat → Prop} (hL : Lay M size Sl)
    (hm : UnitMod m (2 ^ (64 * M.n))) (cold : Option String) {S : RcbSlots} {p o : Pt}
    (hA : RcbApart S p p o) (hSl : ∀ x ∈ rcbW S o ++ rcbR S p p, Sl x) {V : List Nat} {E : Nat → Fin m}
    {s : State} (hI : Inv M base size m Sl V E s) (hV : ∀ x ∈ rcbR S p p, x ∈ V) :
    WP isa (coldFB cold M (dbl0 S p o)).inline s fun s' => ProgKeep M base (rcbW S o) s s' ∧
      Inv M base size m Sl ([o.x, o.y, o.z] ++ V) (runOps (dbl0 S p o) E) s' ∧
      (runOps (dbl0 S p o) E o.x, runOps (dbl0 S p o) E o.y, runOps (dbl0 S p o) E o.z) =
        VG.Proof.Weierstrass.rcbDbl0 (E S.b3) (E p.x) (E p.y) (E p.z) := by
  rw [show dbl0 S p o = ofN dbl0N S p p o from rfl]
  cases cold with
  | none =>
    exact WP.mono (ofN_ok hL hm dbl0N_ok hA hSl hI hV) fun s' ⟨k, I, v⟩ =>
      ⟨k, I, v.trans (dbl0N_run _)⟩
  | some f =>
    exact WP.mono (ofN_ok (M := coldMod f M) ⟨hL.le, hL.apart, hL.mo, hL.tmp⟩ hm dbl0N_ok hA hSl
      (hI.coldMod f) hV) fun s' ⟨k, I, v⟩ =>
      ⟨⟨k.gpr, k.rd, k.wr, k.mem⟩, I.of_coldMod hI.mod, v.trans (dbl0N_run _)⟩

/-- A doubling of `quad0`'s loop: `D = 2 R` by Algorithm 9 (`3 b R mod p` in
`neg`), copied to `R`, for `R` representing `PR`; `neg` is kept. -/
theorem dblStep0_ok {K : WinCfg} {C : Curve} {base : Addr} {size k : Nat} {cold : Option String}
    (hL : WinLay K size) (hp : UnitMod C.p (2 ^ (64 * K.M.n))) (hC : Law C) (ha0 : A0 C) {P : Point C}
    {s₀ s : State} (hF : WinFixedA K C base s₀ P k) (hS : WinSt K C base size P s₀ s)
    {PR : Point C} (hPR : onCurve C PR = true)
    (hltR : ∀ x ∈ [K.R.x, K.R.y, K.R.z], wordsVal s.mem base x K.M.n < C.p)
    (hR : Rep C (tmv C K.M.n base s K.R.x) (tmv C K.M.n base s K.R.y) (tmv C K.M.n base s K.R.z) PR)
    {b3 : Nat} (hnv : wordsVal s.mem base K.neg K.M.n = b3) (hb : b3 < C.p)
    (hbm : toM C.p (2 ^ (64 * K.M.n)) b3 = Fin.ofNat C.p (3 * C.b)) :
    WP isa (Code.seq (WinCfg.dbl0D K cold) (.block (copyPt K.M.n K.R K.D))).inline s fun s' =>
      WinSt K C base size P s₀ s' ∧ s'.gpr .rbx = s.gpr .rbx ∧
      (∀ x ∈ [K.R.x, K.R.y, K.R.z], wordsVal s'.mem base x K.M.n < C.p) ∧
      Rep C (tmv C K.M.n base s' K.R.x) (tmv C K.M.n base s' K.R.y) (tmv C K.M.n base s' K.R.z)
        (Spec.Weierstrass.add PR PR) ∧ wordsVal s'.mem base K.neg K.M.n = b3 := by
  obtain ⟨-, -, ro_lt, -⟩ := hS.ro_tmvA hL hF
  obtain hs := hS.scr
  have hn := hs.nowrap
  obtain hA : RcbApart { K.S with b3 := K.neg } K.R K.R K.D := by
    obtain h := winRcbApart_N hL
    refine ⟨h.nodup, fun x hx => h.apart x ?_⟩
    simp only [rcbR, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
    rcases hx with h | h | h | h | h | h | h | h <;> simp [h]
  obtain hO : ∀ x ∈ rcbW { K.S with b3 := K.neg } K.D ++ rcbR { K.S with b3 := K.neg } K.R K.R,
      x ∈ winSlots K := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact winOther_mem (List.mem_append_right _ hx)
    simp only [rcbR, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> win_mem
  obtain hlt : ∀ x ∈ rcbR { K.S with b3 := K.neg } K.R K.R, wordsVal s.mem base x K.M.n < C.p := by
    intro x hx
    simp only [rcbR, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ro_lt _ (by simp [winRo])
    · rw [hnv]; exact hb
    all_goals exact hltR _ (by simp)
  obtain hI : Inv K.M base size C.p (· ∈ winSlots K) (rcbR { K.S with b3 := K.neg } K.R K.R)
      (tmv C K.M.n base s) s :=
    ⟨hs, hS.mod, fun x hx => hO x (List.mem_append_right _ hx), hlt, fun _ _ => rfl⟩
  obtain hnW : K.neg ∉ rcbW { K.S with b3 := K.neg } K.D := hA.apart _ (by simp [rcbR])
  obtain hWs : ∀ x ∈ rcbW { K.S with b3 := K.neg } K.D, x ∈ winSlots K :=
    fun x hx => hO x (List.mem_append_left _ hx)
  obtain hnS : K.neg ∈ winSlots K := by win_mem
  refine WP.seq (WP.mono (dbl0C_ok hL.lay hp cold hA hO hI (fun x hx => hx)) fun s₁ ⟨k₁, I₁, v₁⟩ => ?_)
  obtain n₁ : wordsVal s₁.mem base K.neg K.M.n = b3 := (k₁.slot hL.lay hs hWs hnS hnW).trans hnv
  obtain ⟨hle, hap, hne, ho⟩ := winRD hL
  refine WP.mono (copyPt_ok (k₁.scr hs) hle hap hne ho) fun s₂ ⟨wx, wy, wz, k₂, U₂⟩ => ?_
  obtain hDx : K.D.x ∈ [K.D.x, K.D.y, K.D.z] ++ rcbR { K.S with b3 := K.neg } K.R K.R := by simp
  obtain hDy : K.D.y ∈ [K.D.x, K.D.y, K.D.z] ++ rcbR { K.S with b3 := K.neg } K.R K.R := by simp
  obtain hDz : K.D.z ∈ [K.D.x, K.D.y, K.D.z] ++ rcbR { K.S with b3 := K.neg } K.R K.R := by simp
  obtain S₂ : SumPostW K C base size (VG.Proof.Weierstrass.rcbDbl0 (tmv C K.M.n base s K.neg)
      (tmv C K.M.n base s K.R.x) (tmv C K.M.n base s K.R.y) (tmv C K.M.n base s K.R.z)) s s₂ := by
    refine ⟨(k₁.scr hs).of_keepRegs k₂ (by decide), ?_, ?_, ?_, ?_⟩
    · have c1 : ∀ r ∈ [Reg.rax], r ∈ clob K.M.n := by intro r hr; simp at hr; subst hr; simp [clob]
      exact (⟨k₁.gpr, k₁.rd, k₁.wr⟩ : KeepRegs (clob K.M.n) s s₁).trans (k₂.mono c1)
    · refine (k₁.unch.trans U₂).mono ?_
      intro w hw
      simp only [winOther, rcbW, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false,
        List.cons_append, List.nil_append] at hw ⊢
      grind
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · rw [wx]; exact I₁.lt _ hDx
      · rw [wy]; exact I₁.lt _ hDy
      · rw [wz]; exact I₁.lt _ hDz
    · rw [← v₁]
      show (toM _ _ _, toM _ _ _, toM _ _ _) = _
      rw [wx, wy, wz, I₁.val _ hDx, I₁.val _ hDy, I₁.val _ hDz]
  obtain ⟨-, -, -, hRo, -, -, -, -, -, -⟩ := hL.other_ne
  obtain hRw : ∀ x ∈ [K.R.x, K.R.y, K.R.z], x ∈ winSlots K := by
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> win_mem
  obtain n₂ : wordsVal s₂.mem base K.neg K.M.n = b3 := by
    rw [← n₁]
    refine U₂.wordsVal (fun w hw => ?_) (by have := hL.lay.le K.neg hnS; omega_using [hn, this])
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    obtain hne : ∀ y ∈ [K.R.x, K.R.y, K.R.z], K.neg ≠ y := fun y hy e =>
      hRo y hy (by rw [← e]; simp)
    rcases hw with rfl | rfl | rfl <;>
      exact hL.lay.apart _ _ hnS (hRw _ (by simp)) (hne _ (by simp))
  obtain tb : tmv C K.M.n base s K.neg = Fin.ofNat C.p (3 * C.b) := by
    show toM _ _ _ = _; rw [hnv]; exact hbm
  obtain hE := hR.proj hPR
  rw [ha0] at hE
  have hV := S₂.val
  rw [tb, ofNat_three_mul, rcbDbl0_eq _ _ _ _ (by grind), ← ofNat_three_mul, ← ha0] at hV
  exact ⟨hS.next hL S₂.scr (S₂.keep.mono clob_powClob) S₂.unch, S₂.keep.gpr _ (rbx_not_clob _), S₂.lt,
    hC.add hPR hPR hR hR hV.symm, n₂⟩

/-- Add the four-doubling count to the window index. -/
theorem quad4Start_ok (s : State) {i : Nat} (hb : s.gpr .rbx = BitVec.ofNat 64 i) :
    WP isa (.block [.alu .add .rbx (.imm 16384)]) s fun s' =>
      s'.gpr .rbx = BitVec.ofNat 64 (i + 4096 * 4) ∧ Keeps [.rbx] s s' := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, execAlu, readSrc, Option.bind_some,
    RegUpd.gpr_setReg, ite_true, Option.some.injEq, exists_eq_left', hb]
  refine ⟨?_, fun r hr => ?_, rfl, rfl, rfl⟩
  · have e : (16384 : BitVec 32).signExtend 64 = BitVec.ofNat 64 16384 := by decide
    rw [e, ← BitVec.ofNat_add]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    simp only [RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, hr, ite_false]

/-- Consume one doubling, setting carry when only the window index remains. -/
theorem quad4Count_ok (s : State) {i j : Nat} (hi : i < 4096) (hj : 1 ≤ j) (hj' : j ≤ 4)
    (hb : s.gpr .rbx = BitVec.ofNat 64 (i + 4096 * j)) :
    WP isa (.block [.alu .sub .rbx (.imm 4096), .alu .cmp .rbx (.imm 4096)]) s fun s' =>
      s'.gpr .rbx = BitVec.ofNat 64 (i + 4096 * (j - 1)) ∧
      s'.cf = some (decide (j - 1 = 0)) ∧ Keeps [.rbx] s s' := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, execAlu, readSrc, Option.bind_some,
    RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, RegUpd.cf_arithFlags, ite_true,
    Option.some.injEq, exists_eq_left', hb]
  have e : (4096 : BitVec 32).signExtend 64 = BitVec.ofNat 64 4096 := by decide
  have sub : BitVec.ofNat 64 (i + 4096 * j) - (4096 : BitVec 32).signExtend 64 =
      BitVec.ofNat 64 (i + 4096 * (j - 1)) := by
    rw [e]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega_using [hj, hj', hi]
  refine ⟨sub, ?_, fun r hr => ?_, rfl, rfl, rfl⟩
  · rw [sub]
    rw [e]
    congr 1
    simp only [BitVec.toNat_ofNat]
    apply propext
    omega_using [hi, hj']
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    simp only [RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, hr, ite_false]

/-- Run four doublings, branching while the public inner count remains nonzero. -/
theorem quad4Loop_ok {body : Prog isa} {Inv : Nat → State → Prop} {Q : State → Prop}
    (hstep : ∀ j s, 1 ≤ j → j ≤ 4 → Inv j s →
      WP isa body s fun s' => Inv (j - 1) s' ∧ s'.cf = some (decide (j - 1 = 0)))
    (hQ : ∀ s, Inv 0 s → Q s) {s : State} (hs : Inv 4 s) :
    WP isa (.loop body .ae) s Q := by
  refine WP.loop (M := isa) (fun j s => 1 ≤ j ∧ j ≤ 4 ∧ Inv j s) (fun j s ⟨h1, h2, hi⟩ => ?_) 4 s
    ⟨by decide, by decide, hs⟩
  refine WP.mono (hstep j s h1 h2 hi) fun s' ⟨hi', hc⟩ => ?_
  by_cases hj : j - 1 = 0
  · refine Or.inl ⟨?_, hQ s' (by rw [hj] at hi'; exact hi')⟩
    show s'.cf.map (!·) = some false
    rw [hc, hj]; rfl
  · refine Or.inr ⟨?_, j - 1, by omega_using [h1], by omega_using [hj], by omega_using [h2], hi'⟩
    show s'.cf.map (!·) = some true
    rw [hc]; simp [hj]

/-- `R = 16 R`: `[e]P` to `[16 e]P`, by four doublings by Algorithm 9 with
`3 b R mod p` (`b3`) put in `neg` first. -/
theorem quad0_ok {K : WinCfg} {C : Curve} {base : Addr} {size k : Nat} (hL : WinLay K size)
    (hp : UnitMod C.p (2 ^ (64 * K.M.n))) (hC : Law C) {P : Point C}
    (hP : onCurve C P = true) (hpn : C.p < 2 ^ (64 * K.M.n)) {s₀ s : State} (hF : WinFixedA K C base s₀ P k)
    (hS : WinSt K C base size P s₀ s) {i : Nat} (hi : i < 4096)
    (hb : s.gpr .rbx = BitVec.ofNat 64 i) {e : Nat}
    (hlt : ∀ x ∈ [K.R.x, K.R.y, K.R.z], wordsVal s.mem base x K.M.n < C.p)
    (hR : Rep C (tmv C K.M.n base s K.R.x) (tmv C K.M.n base s K.R.y) (tmv C K.M.n base s K.R.z)
      (mul e P)) (cold : Option String) (ha0 : A0 C) {b3 : Nat} (hb3 : b3 < C.p)
    (hbm : toM C.p (2 ^ (64 * K.M.n)) b3 = Fin.ofNat C.p (3 * C.b)) :
    WP isa (WinCfg.quad0 K b3 (WinCfg.dbl0D K cold)).inline s fun s' =>
      WinSt K C base size P s₀ s' ∧ s'.gpr .rbx = s.gpr .rbx ∧
      (∀ x ∈ [K.R.x, K.R.y, K.R.z], wordsVal s'.mem base x K.M.n < C.p) ∧
      Rep C (tmv C K.M.n base s' K.R.x) (tmv C K.M.n base s' K.R.y) (tmv C K.M.n base s' K.R.z)
        (mul (16 * e) P) := by
  have hn := hS.scr.nowrap
  obtain ⟨-, -, -, hRo, -, -, -, -, -, -⟩ := hL.other_ne
  obtain hnS : K.neg ∈ winOther K := by win_mem
  obtain hRw : ∀ x ∈ [K.R.x, K.R.y, K.R.z], x ∈ winOther K := by
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> win_mem
  rw [WinCfg.quad0]
  -- `3 b R mod p` in `neg`.
  refine WP.seq (WP.mono (setConst_ok hS.scr (n := K.M.n) (o := K.neg) (x := b3)
    (hL.lay.le K.neg (winOther_mem hnS)) (Nat.lt_trans hb3 hpn)) fun s₁ ⟨ea, ka, Oa⟩ => ?_)
  obtain hs₁ := hS.scr.of_keepRegs ka (by decide)
  obtain c₁ : ∀ r ∈ [Reg.rax], r ∈ powClob K.M.n := by
    intro r hr; simp only [List.mem_singleton] at hr; subst hr; simp [powClob, clob]
  obtain S₁ := hS.next hL hs₁ (ka.mono c₁) (Oa.unch.mono fun w hw => by
    rw [List.mem_singleton.mp hw]
    exact List.mem_append_left _ (List.mem_map_of_mem hnS))
  obtain eR : ∀ x ∈ [K.R.x, K.R.y, K.R.z], wordsVal s₁.mem base x K.M.n = wordsVal s.mem base x K.M.n := by
    intro x hx
    refine Oa.unch.wordsVal (fun w hw => ?_) (by have := hL.lay.le x (winOther_mem (hRw x hx)); omega_using [hn, this])
    rw [List.mem_singleton.mp hw]
    exact hL.lay.apart _ _ (winOther_mem (hRw x hx)) (winOther_mem hnS) (fun e => hRo x hx (by rw [e]; simp))
  obtain tm : ∀ x ∈ [K.R.x, K.R.y, K.R.z], tmv C K.M.n base s₁ x = tmv C K.M.n base s x := fun x hx => by
    show toM _ _ _ = toM _ _ _; rw [eR x hx]
  obtain lt₁ : ∀ x ∈ [K.R.x, K.R.y, K.R.z], wordsVal s₁.mem base x K.M.n < C.p := fun x hx => by
    rw [eR x hx]; exact hlt x hx
  obtain R₁ : Rep C (tmv C K.M.n base s₁ K.R.x) (tmv C K.M.n base s₁ K.R.y) (tmv C K.M.n base s₁ K.R.z)
      (mul e P) := by
    rw [tm _ (by simp), tm _ (by simp), tm _ (by simp)]; exact hR
  -- The count of the doublings.
  refine WP.seq (WP.mono (quad4Start_ok s₁ ((ka.gpr _ (by decide)).trans hb)) fun s₂ ⟨b₂, kc₂⟩ => ?_)
  let LI := fun j st => WinSt K C base size P s₀ st ∧
    st.gpr .rbx = BitVec.ofNat 64 (i + 4096 * j) ∧
    (∀ x ∈ [K.R.x, K.R.y, K.R.z], wordsVal st.mem base x K.M.n < C.p) ∧
    Rep C (tmv C K.M.n base st K.R.x) (tmv C K.M.n base st K.R.y) (tmv C K.M.n base st K.R.z)
      (mul (2 ^ (4 - j) * e) P) ∧ wordsVal st.mem base K.neg K.M.n = b3
  obtain start : LI 4 s₂ := by
    refine ⟨S₁.rbxKeeps hL kc₂, b₂, ?_, ?_, ?_⟩
    · rw [kc₂.2.1]; exact lt₁
    · show Rep C (toM _ _ _) (toM _ _ _) (toM _ _ _) _
      rw [kc₂.2.1]; simpa using R₁
    · rw [kc₂.2.1]; exact ea
  obtain body : ∀ j st, 1 ≤ j → j ≤ 4 → LI j st →
      WP isa (WinCfg.dblStep0 K (WinCfg.dbl0D K cold)).inline st fun st' =>
        LI (j - 1) st' ∧ st'.cf = some (decide (j - 1 = 0)) := by
    intro j st hj hj' ⟨S, bj, l, R, nv⟩
    rw [WinCfg.dblStep0]
    refine WP.seq (WP.mono (dblStep0_ok hL hp hC ha0 hF S (hC.onCurve_mul hP _) l R nv hb3 hbm)
      fun st₁ ⟨S', b', l', R', nv'⟩ => ?_)
    refine WP.mono (quad4Count_ok st₁ hi hj hj' (b'.trans bj)) fun st₂ ⟨b₂', c₂, kc⟩ => ?_
    rw [hC.double hP] at R'
    obtain ar : 2 * (2 ^ (4 - j) * e) = 2 ^ (4 - (j - 1)) * e := by
      obtain hj4 : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega_arith
      rcases hj4 with rfl | rfl | rfl | rfl <;> simp <;> omega_arith
    rw [ar] at R'
    refine ⟨⟨S'.rbxKeeps hL kc, b₂', ?_, ?_, ?_⟩, c₂⟩
    · rw [kc.2.1]; exact l'
    · show Rep C (toM _ _ _) (toM _ _ _) (toM _ _ _) _
      rw [kc.2.1]; exact R'
    · rw [kc.2.1]; exact nv'
  refine WP.mono (quad4Loop_ok body (fun _ h => h) start) fun s₅ ⟨S₅, b₅, l₅, R₅, _⟩ => ?_
  refine ⟨S₅, ?_, l₅, by simpa using R₅⟩
  simpa only [Nat.mul_zero, Nat.add_zero, hb] using b₅

/-- An iteration. -/
theorem winStep0_ok {K : WinCfg} {C : Curve} {base : Addr} {size k : Nat} (hL : WinLay K size)
    (hX : WinX K size) (hp : UnitMod C.p (2 ^ (64 * K.M.n))) (hC : Law C) {P : Point C}
    (hP : onCurve C P = true) (hpn : C.p < 2 ^ (64 * K.M.n)) (hone_lt : K.one < C.p)
    (hone : toM C.p (2 ^ (64 * K.M.n)) K.one = 1) {s₀ : State} (hF : WinFixedA K C base s₀ P k)
    (hk8 : 8 * geom K.J ≤ k) {j : Nat} {s : State} (hj : 1 ≤ j) (hjn : j ≤ K.J)
    (hI : WinInv K C base size k P s₀ s j) {b3 : Nat} (hb : b3 < C.p)
    (hbm : toM C.p (2 ^ (64 * K.M.n)) b3 = Fin.ofNat C.p (3 * C.b))
    {cold : Option String} (ha0 : A0 C) :
    WP isa (WinCfg.step0 K b3 cold).inline s fun s' =>
      WinInv K C base size k P s₀ s' (j - 1) ∧ s'.zf = some (decide (j - 1 = 0)) := by
  have hJ := hL.J
  rw [WinCfg.step0, WinCfg.add0]
  simp only [Code.inline]
  refine WP.seq (WP.mono (decRbx_ok s hj (by omega_using [hjn, hJ]) hI.rbx) fun s₁ ⟨b₁, k₁⟩ => ?_)
  obtain hS₁ : WinSt K C base size P s₀ s₁ := hI.st.next hL (hI.st.scr.of_keeps k₁ (by decide))
    ((Keeps.regs k₁).mono (by intro r hr; simp only [List.mem_singleton] at hr; subst hr; simp [powClob]))
    (by rw [k₁.2.1]; exact Unch.refl _ _ _)
  obtain lt₁ : ∀ x ∈ [K.R.x, K.R.y, K.R.z], wordsVal s₁.mem base x K.M.n < C.p := by
    rw [k₁.2.1]; exact hI.lt
  obtain rep₁ : Rep C (tmv C K.M.n base s₁ K.R.x) (tmv C K.M.n base s₁ K.R.y)
      (tmv C K.M.n base s₁ K.R.z) (mul (winE k K.J j) P) := by
    obtain e : ∀ x, tmv C K.M.n base s₁ x = tmv C K.M.n base s x := fun x => by
      show toM _ _ _ = toM _ _ _; rw [k₁.2.1]
    rw [e, e, e]; exact hI.rep
  refine WP.seq (WP.mono (quad0_ok hL hp hC hP hpn hF hS₁ (by omega_using [hjn, hJ]) b₁ lt₁ rep₁ cold ha0 hb hbm)
    fun s₅ ⟨S₅, x₅, l₅, r₅⟩ => ?_)
  obtain hx₅ : s₅.gpr .rbx = BitVec.ofNat 64 (j - 1) := by rw [x₅, b₁]
  obtain ⟨-, -, -, hz₅⟩ := S₅.ro_tmvA hL hF
  obtain hbits₅ : ∀ t < 4 * K.J, s₅.mem (off base (K.bits + t)) = if k.testBit t then 1 else 0 :=
    fun t ht => by
      have := hL.bits
      rw [S₅.unch.byte (fun w hw => by have := hL.bits_w w hw; omega_using [ht, this]) (by have := S₅.scr.nowrap; omega_arith)]
      exact hF.bits t ht
  refine WP.seq (WP.mono (winEntry_ok hL hX hC (P := P) hpn hone_lt hone S₅.scr S₅.mod
    (i := j - 1) (by omega_using [hj, hjn]) hx₅ hbits₅ hz₅ S₅.tbl) fun s₆ h₆ => WP.seq (WP.mono h₆ fun s₇' E₇' => ?_))
  have hn := S₅.scr.nowrap
  refine WP.seq (WP.mono (setConst_ok E₇'.scr (n := K.M.n) (o := K.neg) (x := b3)
    (hL.lay.le K.neg (winOther_mem (winE_mem _ (by simp)))) (Nat.lt_trans hb hpn)) fun s₇ ⟨e₇, k₇, O₇⟩ => ?_)
  obtain E₇ := E₇'.setNeg hL k₇ O₇
  obtain hEW : ∀ w ∈ [(K.E.x, 8 * K.M.n), (K.E.y, 8 * K.M.n), (K.E.z, 8 * K.M.n), (K.neg, 8 * K.M.n),
      (K.M.tmp, 8 * K.M.n)], w ∈ loopW K := by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    simp only [loopW, List.mem_append, List.mem_map, List.mem_singleton]
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl ⟨_, winE_mem _ (by simp), rfl⟩
    · exact Or.inl ⟨_, winE_mem _ (by simp), rfl⟩
    · exact Or.inl ⟨_, winE_mem _ (by simp), rfl⟩
    · exact Or.inl ⟨_, winE_mem _ (by simp), rfl⟩
    · exact Or.inr rfl
  obtain S₇ := S₅.next hL E₇.scr (E₇.keep.mono clob_powClob) (E₇.unch.mono hEW)
  -- `R` is apart from what the entry writes.
  obtain ⟨-, -, -, hRo, -⟩ := hL.other_ne
  obtain eR : ∀ x ∈ [K.R.x, K.R.y, K.R.z], wordsVal s₇.mem base x K.M.n = wordsVal s₅.mem base x K.M.n := by
    intro x hx
    obtain hxw : x ∈ winWs K := winOther_ws K x (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> win_mem)
    refine E₇.unch.wordsVal (fun w hw => ?_) (by
      have := hL.lay.le x (winWs_slots K x hxw); omega_using [hn, this])
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    obtain hne : ∀ y ∈ [K.E.x, K.E.y, K.E.z, K.neg], x ≠ y := fun y hy e => hRo x hx (by
      rw [e]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl <;> simp)
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · exact hL.apart₂ hxw (winOther_ws K _ (winE_mem _ (by simp))) (hne _ (by simp))
    · exact hL.apart₂ hxw (winOther_ws K _ (winE_mem _ (by simp))) (hne _ (by simp))
    · exact hL.apart₂ hxw (winOther_ws K _ (winE_mem _ (by simp))) (hne _ (by simp))
    · exact hL.apart₂ hxw (winOther_ws K _ (winE_mem _ (by simp))) (hne _ (by simp))
    · exact hL.lay.tmp x (winWs_slots K x hxw)
  obtain lt₇ : ∀ x ∈ [K.R.x, K.R.y, K.R.z], wordsVal s₇.mem base x K.M.n < C.p := fun x hx => by
    rw [eR x hx]; exact l₅ x hx
  obtain rep₇ : Rep C (tmv C K.M.n base s₇ K.R.x) (tmv C K.M.n base s₇ K.R.y)
      (tmv C K.M.n base s₇ K.R.z) (mul (16 * winE k K.J j) P) := by
    obtain e : ∀ x ∈ [K.R.x, K.R.y, K.R.z], tmv C K.M.n base s₇ x = tmv C K.M.n base s₅ x := fun x hx => by
      show toM _ _ _ = toM _ _ _; rw [eR x hx]
    rw [e _ (by simp), e _ (by simp), e _ (by simp)]; exact r₅
  refine WP.seq (WP.mono (sumStep0N_ok hL hp hC hF S₇ (hC.onCurve_mul hP _)
    (onCurve_winPt hC hP k (j - 1)) lt₇ E₇.lt rep₇ E₇.rep e₇ hb hbm ha0) fun s₈ ⟨S₈, x₈, l₈, r₈⟩ => ?_)
  obtain hadd := win_add hC hP (k := k) (J := K.J) (j := j - 1) hk8 (by omega_using [hj, hjn])
  rw [Nat.sub_add_cancel hj] at hadd
  rw [hadd] at r₈
  obtain hx₇ : s₇.gpr .rbx = BitVec.ofNat 64 (j - 1) := by rw [E₇.keep.gpr _ (rbx_not_clob _), hx₅]
  obtain hx₈ : s₈.gpr .rbx = BitVec.ofNat 64 (j - 1) := by rw [x₈, hx₇]
  refine WP.mono (testRbx_ok s₈ (by omega_using [hjn, hJ]) hx₈) fun s₉ ⟨z₉, k₉⟩ => ⟨?_, z₉⟩
  obtain S₉ := S₈.next hL (S₈.scr.of_keeps k₉ (by decide)) ((Keeps.regs k₉).mono (by simp))
    (by rw [k₉.2.1]; exact Unch.refl _ _ _)
  refine ⟨S₉, by rw [k₉.1 _ (by simp), hx₈], by rw [k₉.2.1]; exact l₈, ?_⟩
  obtain e : ∀ x, tmv C K.M.n base s₉ x = tmv C K.M.n base s₈ x := fun x => by
    show toM _ _ _ = toM _ _ _; rw [k₉.2.1]
  rw [e, e, e]; exact r₈

/-- `[k - 8 Σ_{i<J} 16^i]P` into `R`, for `8 Σ_{i<J} 16^i ≤ k < 16^J` whose bits
are the table at `K.bits`; only `powClob` and `winW` change. -/
theorem window0_ok {K : WinCfg} {C : Curve} {base : Addr} {size k : Nat} (hL : WinLay K size)
    (hX : WinX K size) (hp : UnitMod C.p (2 ^ (64 * K.M.n))) (hC : Law C) {P : Point C}
    (hP : onCurve C P = true) (hpn : C.p < 2 ^ (64 * K.M.n)) (hone_lt : K.one < C.p)
    (hone : toM C.p (2 ^ (64 * K.M.n)) K.one = 1) {s : State} (hs : Scr s base size)
    (hM : ModOkW K.M size C.p s.mem base) (hF : WinFixedA K C base s P k) (hk : k < 16 ^ K.J)
    (hk8 : 8 * geom K.J ≤ k) {b3 : Nat} (hb : b3 < C.p)
    (hbm : toM C.p (2 ^ (64 * K.M.n)) b3 = Fin.ofNat C.p (3 * C.b))
    {cold : Option String} (ha0 : A0 C) :
    WP isa (WinCfg.window0 K b3 cold).inline s fun s' => KeepRegs (powClob K.M.n) s s' ∧
      Unch base (winW K) s.mem s'.mem ∧ ModOkW K.M size C.p s'.mem base ∧
      (∀ x ∈ [K.R.x, K.R.y, K.R.z], wordsVal s'.mem base x K.M.n < C.p) ∧
      Rep C (tmv C K.M.n base s' K.R.x) (tmv C K.M.n base s' K.R.y) (tmv C K.M.n base s' K.R.z)
        (mul (k - 8 * geom K.J) P) := by
  have hn := hs.nowrap
  have hJ := hL.J
  rw [WinCfg.window0]
  simp only [Code.inline]
  refine WP.seq (WP.mono (build0_ok hL hX hp hC hP hs hM hF hpn hb hbm ha0) fun s₁ B => ?_)
  obtain S₁ : WinSt K C base size P s s₁ :=
    ⟨B.scr, B.keep, B.unch, B.mod, B.tbl⟩
  obtain ⟨rxy, rxz, ryz, -⟩ := hL.other_ne
  obtain wR : ∀ x ∈ [K.R.x, K.R.y, K.R.z], x ∈ winOther K := by
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> win_mem
  obtain le : ∀ x ∈ [K.R.x, K.R.y, K.R.z], x + 8 * K.M.n ≤ size := fun x hx =>
    hL.lay.le x (winOther_mem (wR x hx))
  obtain ap := fun {x y} (hx : x ∈ [K.R.x, K.R.y, K.R.z]) (hy : y ∈ [K.R.x, K.R.y, K.R.z]) (h : x ≠ y) =>
    hL.apart₂ (winOther_ws K x (wR x hx)) (winOther_ws K y (wR y hy)) h
  obtain axy := ap (x := K.R.x) (y := K.R.y) (by simp) (by simp) rxy
  obtain axz := ap (x := K.R.x) (y := K.R.z) (by simp) (by simp) rxz
  obtain ayz := ap (x := K.R.y) (y := K.R.z) (by simp) (by simp) ryz
  obtain hp0 : 0 < C.p := Nat.lt_of_le_of_lt (Nat.zero_le _) hone_lt
  refine WP.seq ?_
  rw [WinCfg.init, List.append_assoc, List.append_assoc, WP.block_append_iff]
  obtain W1 := setConst_ok S₁.scr (n := K.M.n) (o := K.R.x) (x := 0) (le _ (by simp)) (Nat.two_pow_pos _)
  refine WP.mono W1 fun s₂ ⟨e₂, k₂, O₂⟩ => ?_
  obtain hs₂ := S₁.scr.of_keepRegs k₂ (by decide)
  rw [WP.block_append_iff]
  obtain W2 := setConst_ok hs₂ (n := K.M.n) (o := K.R.y) (x := K.one) (le _ (by simp))
    (Nat.lt_trans hone_lt hpn)
  refine WP.mono W2 fun s₃ ⟨e₃, k₃, O₃⟩ => ?_
  obtain hs₃ := hs₂.of_keepRegs k₃ (by decide)
  rw [WP.block_append_iff]
  obtain W3 := setConst_ok hs₃ (n := K.M.n) (o := K.R.z) (x := 0) (le _ (by simp)) (Nat.two_pow_pos _)
  refine WP.mono W3 fun s₄ ⟨e₄, k₄, O₄⟩ => ?_
  obtain hs₄ := hs₃.of_keepRegs k₄ (by decide)
  refine WP.mono (mov32Rbx_ok s₄ (j := K.J) (by omega_using [hJ])) fun s₅ ⟨b₅, k₅⟩ => ?_
  obtain hU : Unch base (loopW K) s₁.mem s₅.mem := by
    rw [k₅.2.1]
    refine (O₂.unch.trans (O₃.unch.trans O₄.unch)).mono fun w hw => ?_
    simp only [List.mem_append, List.mem_singleton] at hw
    simp only [loopW, List.mem_append, List.mem_map, List.mem_singleton]
    refine Or.inl ⟨w.1, ?_, ?_⟩
    · rcases hw with rfl | rfl | rfl
      · exact wR _ (by simp)
      · exact wR _ (by simp)
      · exact wR _ (by simp)
    · rcases hw with rfl | rfl | rfl <;> rfl
  obtain c1 : ∀ r ∈ [Reg.rax], r ∈ powClob K.M.n := by
    intro r hr; simp only [List.mem_singleton] at hr; subst hr; simp [powClob, clob]
  obtain S₅ : WinSt K C base size P s s₅ := S₁.next hL (hs₄.of_keeps k₅ (by decide))
    ((((k₂.mono c1).trans (k₃.mono c1)).trans (k₄.mono c1)).trans
      ((Keeps.regs k₅).mono (by intro r hr; simp only [List.mem_singleton] at hr; subst hr
                                simp [powClob]))) hU
  obtain b64 : ∀ x ∈ [K.R.x, K.R.y, K.R.z], x + 8 * K.M.n ≤ 2 ^ 64 := fun x hx => by
    have := le x hx; omega_using [hn, this]
  obtain vx : wordsVal s₅.mem base K.R.x K.M.n = 0 := by
    rw [k₅.2.1, O₄.wordsVal axz (b64 _ (by simp)), O₃.wordsVal axy (b64 _ (by simp)), e₂]
  obtain vy : wordsVal s₅.mem base K.R.y K.M.n = K.one := by
    rw [k₅.2.1, O₄.wordsVal ayz (b64 _ (by simp)), e₃]
  obtain vz : wordsVal s₅.mem base K.R.z K.M.n = 0 := by rw [k₅.2.1, e₄]
  obtain I₅ : WinInv K C base size k P s s₅ K.J := by
    refine ⟨S₅, b₅, fun x hx => ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · rw [vx]; exact hp0
      · rw [vy]; exact hone_lt
      · rw [vz]; exact hp0
    · show Rep C (toM _ _ _) (toM _ _ _) (toM _ _ _) _
      rw [vx, vy, vz, toM_zero, hone, winE_top hk, mul_zero_pt']
      exact rep_infinity' hC
  exact countLoop_ok (Inv := fun j s' => WinInv K C base size k P s s' j) (n := K.J)
    (fun j s' h1 h2 hi => winStep0_ok hL hX hp hC hP hpn hone_lt hone hF hk8 h1 h2 hi hb hbm ha0)
    (fun s' hi => ⟨hi.st.keep, hi.st.unch, hi.st.mod, hi.lt, by rw [← winE_zero]; exact hi.rep⟩)
    hJ.1 I₅




end VG.Proof.Weierstrass.X86_64
