module

public import VerifiedGarbage.Impl.Ecdsa.PPC64LE.MulG
public import VerifiedGarbage.Proof.Ecdsa.PPC64LE.HCombC
import VerifiedGarbage.Proof.Weierstrass.HambFinal
import VerifiedGarbage.Proof.Weierstrass.PPC64LE.Copy
import VerifiedGarbage.Proof.Framework.PPC64LE.CallOf
import VerifiedGarbage.Proof.Framework.PPC64LE.Exec
import VerifiedGarbage.Proof.Framework.PPC64LE.Syms
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Mont.PPC64LE.Step
import VerifiedGarbage.Proof.Mont.PPC64LE.Row

/-!
# `vg_<curve>_mul_g` on PPC64LE

`Cfg.gCall` (`Impl/Ecdsa/PPC64LE/MulG.lean`) runs the comb as a function,
`r31` and `lr` kept at `gAt` around it (`gCall_of`, as `winCallL_of` for
`Cfg.winFn`), and `Cfg.hGenAG`, `hGenCG` and `hGenWCG` meet
`GeneratorPost` as `hGenA_ok`, `hGenC_ok` and `hGenWC_ok` do
(`hGenAG_ok`, `hGenCG_ok`, `hGenWCG_ok`): the comb's contract, as the
function's, is that of `combB_ok`, `combC_ok` and `combCI_ok` on the state
after the saves.
-/

-- separate module: only the generators of the curves whose comb is a function use it.

@[expose] public section

namespace VG.Proof.Ecdsa.PPC64LE

open VG VG.PPC64LE VG.Impl.Mont VG.Impl.Weierstrass VG.Impl.Weierstrass.PPC64LE
open VG.Impl.Weierstrass.PPC64LE.Mont VG.Impl.Ecdsa.PPC64LE
open VG.Proof.Mont VG.Proof.Mont.PPC64LE VG.Proof.Weierstrass VG.Proof.Weierstrass.PPC64LE
open VG.Proof.Weierstrass.PPC64LE.Mont

variable {c : Cfg}

theorem gAt_eq (c : Cfg) : c.gAt = 4096 := by
  unfold Cfg.gAt bitsAt; omega_arith

/-- `r31` and `lr` saved at `gAt`, through `r0`. -/
theorem savesG_ok {s : State} {base : Addr} (hw : WsReg s base) :
    WP isa (.block [.store .d .r31 wb c.gAt, .mflr .r0, .store .d .r0 wb (c.gAt + 8)]) s fun s' =>
      Kp [.r0] s s' ∧
        s'.mem = (s.mem.writeW (off base c.gAt) (s.gpr .r31)).writeW (off base (c.gAt + 8)) s.lr := by
  obtain hg := gAt_eq c
  have hs := hw.ws
  have ha := hw.at3
  refine wp_step (std0_ok hs ha (d := c.gAt) (by decide) (by omega_arith) (by omega_arith)) ?_
  refine wp_step exec_mflr ?_
  refine wp_step (std0_ok (d := c.gAt + 8) ((hs.store _).write _ _)
    ((show At { s with mem := _ } base .r3 0 from ha).write _)
    (by decide) (by omega_arith) (by omega_arith)) (WP.block_nil ⟨?_, ?_⟩)
  · exact ((Kp.store s _ _).trans (Kp.write _ _ (by decide))).trans (Kp.store _ _ _)
  · simp only [write_mem, write_gpr, ite_true]

/-- `lr` and `r31` reloaded from `gAt`, through `r0`. -/
theorem loadsG_ok {s : State} {base : Addr} (hw : WsReg s base) :
    WP isa (.block [.load .d .r0 wb (c.gAt + 8), .mtlr .r0, .load .d .r31 wb c.gAt]) s fun s' =>
      s'.mem = s.mem ∧ s'.lr = word s.mem base (c.gAt + 8) ∧ s'.gpr .r31 = word s.mem base c.gAt ∧
      Rk [.r0, .r31] s s' := by
  obtain hg := gAt_eq c
  have hs := hw.ws
  have ha := hw.at3
  refine wp_step (ld0_ok hs ha (d := c.gAt + 8) (by decide) (by omega_arith) (by omega_arith)) ?_
  refine wp_step exec_mtlr ?_
  simp only [write_gpr, ite_true]
  obtain hs₂ : Ws { s.write .r0 (word s.mem base (c.gAt + 8)) with lr := word s.mem base (c.gAt + 8) } base 8192 :=
    hs.of_wr rfl
  obtain h3₂ : At { s.write .r0 (word s.mem base (c.gAt + 8)) with lr := word s.mem base (c.gAt + 8) } base .r3 0 :=
    ha.write (d := .r0) (word s.mem base (c.gAt + 8))
  refine wp_step (ld0_ok (t := .r31) (d := c.gAt) hs₂ h3₂ (by decide) (by omega_arith) (by omega_arith))
    (WP.block_nil ⟨rfl, ?_, ?_, ?_⟩)
  · simp only [write_lr, write_mem]
  · simp only [write_gpr, write_mem, ite_true]
  · refine ⟨fun r hr => ?_, rfl, rfl, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [write_gpr, hr.1, hr.2, ite_false]

/-- Code `m` as `vg_<curve>_mul_g` (`Cfg.gCall`), with `r31` and `lr` kept
at `gAt` around it: from `m`'s run on the state after the saves, which keeps
`L`, changes only `W` (apart from the saved words) and ends with `P`, of the
memory alone. -/
theorem gCall_of {L : List Reg} (hL : ∀ r, r ∉ L → r ∉ linkRegs) (h3 : .r3 ∉ L)
    {m : Prog isa} {W : List (Nat × Nat)} {base : Addr} {s : State}
    {P : State → Prop} (hs : WsReg s base)
    (hW : ∀ w ∈ W, c.gAt + 16 ≤ w.1 ∨ w.1 + w.2 ≤ c.gAt)
    (hP : ∀ t t' : State, t'.mem = t.mem → P t → P t')
    (hm : ∀ t : State, WsReg t base → Unch base [(c.gAt, 16)] s.mem t.mem → t.syms = s.syms →
      t.rd = s.rd → t.wr = s.wr →
      WP isa m t fun t' => Rk L t t' ∧ Unch base W t.mem t'.mem ∧ P t') :
    WP isa (c.gCall m) s fun s' => Rk L s s' ∧ Unch base ((c.gAt, 16) :: W) s.mem s'.mem ∧
      P s' := by
  obtain hg := gAt_eq c
  have hn := hs.nowrap
  obtain hu : WsReg s.callEntry base :=
    ⟨by rw [State.callEntry_gpr _ (by decide)]; exact hs.r3, by rw [State.callEntry_wr]; exact hs.wr, hn⟩
  refine WP.callOf ?_
  rw [Cfg.gFn]
  -- `r31` and `lr` saved.
  refine WP.seq (WP.mono_syms (savesG_ok hu) fun s₂ ⟨K₂, m₂⟩ sy₂ => ?_)
  obtain hw₂ := hu.of_kp K₂
  obtain O₂ : Unch base [(c.gAt, 16)] s.mem s₂.mem := by
    rw [m₂, State.callEntry_mem]
    refine ((writeW_outside s.mem base (s.callEntry.gpr .r31) (d := c.gAt) (by omega_arith)).unch.trans
      (writeW_outside _ base s.callEntry.lr (d := c.gAt + 8) (by omega_arith)).unch).cover fun w hw => ?_
    refine ⟨(c.gAt, 16), List.mem_singleton_self _, ?_⟩
    simp only [List.mem_append, List.mem_singleton] at hw
    rcases hw with rfl | rfl <;> exact ⟨by dsimp only; omega_arith, by dsimp only; omega_arith⟩
  -- The body.
  refine WP.seq (WP.mono (hm s₂ hw₂ O₂ (by rw [sy₂]; rfl) (by rw [K₂.rd]; rfl) (by rw [K₂.wr]; rfl)) fun s₃ ⟨K₃, U₃, R₃⟩ => ?_)
  obtain hw₃ := hw₂.of_rk K₃ (hr := h3)
  obtain apS : ∀ {d : Nat}, c.gAt ≤ d → d + 8 ≤ c.gAt + 16 → ∀ w ∈ W, d + 8 ≤ w.1 ∨ w.1 + w.2 ≤ d :=
    fun h1 h2 w hw => (hW w hw).imp (fun h => by omega_arith) (fun h => by omega_arith)
  obtain w31 : word s₃.mem base c.gAt = s.gpr .r31 := by
    rw [U₃.word (apS (Nat.le_refl _) (by omega_arith)) (by omega_arith), m₂,
      word_writeW_ne _ (by omega_arith) (by omega_arith) (by omega_arith), word_writeW_self,
      State.callEntry_gpr _ (by decide)]
  obtain wlr : word s₃.mem base (c.gAt + 8) = s.callEntry.lr := by
    rw [U₃.word (apS (by omega_arith) (by omega_arith)) (by omega_arith), m₂, word_writeW_self]
  -- `lr` and `r31` restored.
  refine WP.mono (loadsG_ok hw₃) fun s₄ ⟨m₄, lr₄, r31₄, K₄⟩ => ⟨by rw [lr₄, wlr], ?_, ?_, hP _ _ m₄ R₃⟩
  · refine ⟨fun r hr => ?_, by rw [K₄.rd, K₃.rd, K₂.rd]; rfl, by rw [K₄.wr, K₃.wr, K₂.wr]; rfl,
      by rw [K₄.sp, K₃.sp, K₂.sp]; rfl⟩
    have hl := hL r hr
    by_cases h31 : r = .r31
    · subst h31; rw [r31₄, w31]
    have h0 : r ∉ [Reg.r0, .r31] := fun h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · exact hl (by decide)
      · exact h31 rfl
    rw [K₄.gpr r h0, K₃.gpr r hr, K₂.gpr r (fun h => h0 (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; exact .inl h)), State.callEntry_gpr _ hl]
  · rw [m₄]
    exact (O₂.trans U₃).mono fun w hw => by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
      exact hw

open VG.Proof.Weierstrass.PPC64LE.Mont VG.Proof.Weierstrass.PPC64LE.TComb VG.Proof.Weierstrass.PPC64LE.TCombH
  VG.Proof.Weierstrass.PPC64LE.Point VG.Spec.Weierstrass in
/-- `[k]G` by `Cfg.hGenAG`: `hGenA_ok`, with the comb called as
`vg_<curve>_mul_g` (`gCall_of`). -/
theorem hGenAG_ok (hc : CfgOk c) (hn4 : 4 ≤ c.n) {K : TCombCfg} {P : Spec.Weierstrass.Point c.C}
    {tbl : List (List (Nat × Nat))} {st : Nat} (h : HConfig K c.C P tbl st (c.sl DX)) (hC : Law c.C)
    (hS : VG.Proof.Weierstrass.HSafe c.C K.J K.w st)
    (hKn : K.L.M.n = c.n) (hRx : K.L.R.x = c.sl RX) (hRy : K.L.R.y = c.sl RY) (hRz : K.L.R.z = c.sl RZ)
    (hapart : ∀ x ∈ [K.zero, K.L.S.a, K.L.S.b3], x + 8 * c.n ≤ 8192 ∧
      ∀ w ∈ hPrepW c, x + 8 * c.n ≤ w.1 ∨ w.1 + w.2 ≤ x)
    (hcover : ∀ w ∈ hPrepWf c ++ (c.gAt, 16) :: writes K, ∃ v ∈ ladWp (ladderAt c GX GY) ++ genX c,
      v.1 ≤ w.1 ∧ w.1 + w.2 ≤ v.1 + v.2)
    (hWg : ∀ w ∈ writes K, c.gAt + 16 ≤ w.1 ∨ w.1 + w.2 ≤ c.gAt)
    (hgA : ∀ x ∈ [K.zero, K.L.S.a, K.L.S.b3], x + 8 * c.n ≤ c.gAt)
    (hbG : c.sl DX + K.w * st * K.J ≤ c.gAt)
    (hNn : K.w * st * K.J ≤ 64 * (c.n + 1)) (hN1 : 1 ≤ K.w * st * K.J) (hlenN : 8 * c.C.len ≤ K.w * st * K.J)
    {s : State} {base T : Addr} (hw : WsReg s base) (ht : TableMem s T (tableWords K c.C tbl))
    (sym : s.syms K.tsym = T) (hd : Region.Disjoint ⟨T, 8 * (tableWords K c.C tbl).length⟩ ⟨base, 8192⟩)
    (zero : wordsVal s.mem base K.zero K.L.M.n = 0)
    (coeffA : wordsVal s.mem base K.L.S.a K.L.M.n = c.C.a * 2 ^ (64 * K.L.M.n) % c.C.p)
    (coeffB : wordsVal s.mem base K.L.S.b3 K.L.M.n = (3 * c.C.b) * 2 ^ (64 * K.L.M.n) % c.C.p)
    {src k : Nat} {red : Bool} (hsrc1 : ACC < src) (hsrc2 : src < 45) (hk : sv c base s src = k)
    (hmn : sv c base s MN = c.C.n) (hk2 : red = true → k < 2 * c.C.n)
    (hk' : (if red then k % c.C.n else k) < c.C.n ∨
      ((if red then k % c.C.n else k) < 2 ^ (8 * c.C.len) ∧ 8 * c.C.len < K.w * st * K.J)) :
    WP isa (c.hGenAG K st red src) s (GeneratorPost c base k (G c.C) s) := by
  have h7 := hc.n10
  have hpw : 2 ^ (K.w * st * K.J) ≤ 2 ^ (64 * (c.n + 1)) := Nat.pow_le_pow_right (by decide) hNn
  have hNC : c.C.n ≤ 2 ^ (K.w * st * K.J) :=
    Nat.le_of_lt (Nat.lt_of_lt_of_le hc.n_enc (Nat.pow_le_pow_right (by decide) hlenN))
  have hB : (if red then k % c.C.n else k) + c.hC0 (K.w * st * K.J) < 2 ^ (K.w * st * K.J) := by
    have hpow : 2 ^ (K.w * st * K.J) = 2 * 2 ^ (K.w * st * K.J - 1) := by
      rw [← Nat.pow_succ']; congr 1; omega_using [hN1]
    have hk'' : (if red then k % c.C.n else k) < c.C.n ∨
        (if red then k % c.C.n else k) < 2 ^ (K.w * st * K.J - 1) :=
      hk'.imp_right fun ⟨a, b⟩ => Nat.lt_of_lt_of_le a (Nat.pow_le_pow_right (by decide) (by omega_using [b]))
    unfold Cfg.hC0
    generalize (if red then k % c.C.n else k) = k' at hk'' ⊢
    omega_using [hk'', hNC, hpow]
  unfold Cfg.hGenAG
  refine WP.seq (WP.mono_syms (hPrep_ok hc (by omega_using [hn4]) hw.ws hw.at3 hsrc1 hsrc2 hk hmn hk2
    (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) (Nat.lt_of_lt_of_le hB hpw)) (Nat.lt_of_lt_of_le hB hpw))
    fun u ⟨bu, ku, ou⟩ syu => ?_)
  have hwu : WsReg u base := hw.of_kp ku
  have rku : Rk powClob s u := (⟨ku.gpr, ku.rd, ku.wr, ku.sp⟩ : Rk _ s u).mono
  have hWb : ∀ w ∈ hPrepW c, w.1 + w.2 ≤ 8192 := by
    obtain eDX : c.sl DX = 64 + 8 * c.n * 17 := sl_eq c DX
    obtain eTMP : c.sl TMP = 64 + 8 * c.n * 2 := sl_eq c TMP
    obtain eACC : c.sl ACC = 64 + 8 * c.n * 29 := sl_eq c ACC
    intro w hw'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl | rfl <;> dsimp only <;> omega_arith
  have keepW : ∀ x ∈ [K.zero, K.L.S.a, K.L.S.b3], wordsVal u.mem base x K.L.M.n = wordsVal s.mem base x K.L.M.n :=
    fun x hx => by
      obtain ⟨hx1, hx2⟩ := hapart x hx
      rw [hKn]; exact ou.wordsVal hx2 (by have := hw.nowrap; omega_using [hx1, this])
  have hkk : (if red then k % c.C.n else k) % c.C.n = k % c.C.n := by
    cases red <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.mod_mod]
  obtain hg := gAt_eq c
  have hnw := hw.nowrap
  obtain keepG : ∀ (t : State), Unch base [(c.gAt, 16)] u.mem t.mem → ∀ x ∈ [K.zero, K.L.S.a, K.L.S.b3],
      wordsVal t.mem base x K.L.M.n = wordsVal u.mem base x K.L.M.n := fun t O x hx => by
    obtain hx1 := hgA x hx
    rw [hKn]
    exact O.wordsVal (fun w hw' => by rw [List.mem_singleton.mp hw']; exact .inl hx1) (by omega_arith)
  obtain hL : ∀ r, r ∉ powClob → r ∉ linkRegs := fun r hr h => hr (by
    simp only [linkRegs, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> decide)
  refine WP.mono (gCall_of hL (by decide) hwu hWg
    (P := fun t => (∀ x ∈ [K.L.R.x, K.L.R.y, K.L.R.z], wordsVal t.mem base x K.L.M.n < c.C.p) ∧
      Rep c.C (tmv c.C K.L.M.n base t K.L.R.x) (tmv c.C K.L.M.n base t K.L.R.y)
        (tmv c.C K.L.M.n base t K.L.R.z) (zmul (hHi ((if red then k % c.C.n else k) + c.hC0 (K.w * st * K.J)) K.w st K.J 0) P))
    (fun t t' e h => by simpa only [tmv, e] using h)
    (fun t hwt O syt trd twr => WP.mono (VG.Proof.Weierstrass.PPC64LE.TCombA.combB_ok K h hC hS hwt ((ht.unch (by rw [ku.rd, ku.wr]) ou hWb hd).unch (by rw [trd, twr]) O
        (fun w hw' => by rw [List.mem_singleton.mp hw']; dsimp only; omega_arith) hd) (by rw [syt, syu]; exact sym) hd
    (by rw [keepG t O _ (by simp), keepW _ (by simp), zero]) (fun q hq => by
        rw [O.byte (fun w hw' => by rw [List.mem_singleton.mp hw']; dsimp only; omega_arith) (by omega_arith)]
        exact bu q (Nat.lt_of_lt_of_le hq hNn))
    (by rw [keepG t O _ (by simp), keepW _ (by simp), coeffA]) (by rw [keepG t O _ (by simp), keepW _ (by simp), coeffB])
    (bm := c.mont c.C.b) (by rw [hKn]; rfl))
      fun t' ⟨rk, ut, lt, rep⟩ => ⟨rk, ut, lt, rep⟩))
    fun t ⟨rk, ut, lt, rep⟩ => ⟨rku.trans rk, ((unch_hPrepWf hn4 ou).trans ut).cover hcover, ?_, ?_⟩
  · rw [hKn, hRx, hRy, hRz] at lt; exact lt
  · rw [hKn, hRx, hRy, hRz, hHi_zero, Nat.mul_assoc K.J, Nat.mul_comm K.J] at rep
    unfold Cfg.hC0 at rep
    rw [hamb_final_mod hC h.hamb.onP h.hamb.dbl h.hamb.ord (by unfold Cfg.hC0 at hB; exact hB) hNC hN1
      hc.n_odd hkk] at rep
    exact rep

open VG.Proof.Weierstrass.PPC64LE.Mont VG.Proof.Weierstrass.PPC64LE.TComb VG.Proof.Weierstrass.PPC64LE.TCombH
  VG.Proof.Weierstrass.PPC64LE.Point VG.Spec.Weierstrass in
/-- `[k]G` by `Cfg.hGenCG`: `hGenC_ok`, with the comb called as
`vg_<curve>_mul_g` (`gCall_of`). -/
theorem hGenCG_ok (hc : CfgOk c) (hn4 : 4 ≤ c.n) {K : TCombCfg} {P : Spec.Weierstrass.Point c.C}
    {tbl S : List (List (Nat × Nat))} {st : Nat} (h : HConfig K c.C P tbl st (c.sl DX)) (hC : Law c.C)
    (hS : VG.Proof.Weierstrass.HSafe c.C K.J K.w st) (hSc : HambS c.C P K.J K.w st S)
    (hJst : K.J + st < 2 ^ 15)
    (hKn : K.L.M.n = c.n) (hRx : K.L.R.x = c.sl RX) (hRy : K.L.R.y = c.sl RY) (hRz : K.L.R.z = c.sl RZ)
    (hapart : ∀ x ∈ [K.zero, K.L.S.a, K.L.S.b3], x + 8 * c.n ≤ 8192 ∧
      ∀ w ∈ hPrepW c, x + 8 * c.n ≤ w.1 ∨ w.1 + w.2 ≤ x)
    (hcover : ∀ w ∈ hPrepWf c ++ (c.gAt, 16) :: writes K, ∃ v ∈ ladWp (ladderAt c GX GY) ++ genX c,
      v.1 ≤ w.1 ∧ w.1 + w.2 ≤ v.1 + v.2)
    (hWg : ∀ w ∈ writes K, c.gAt + 16 ≤ w.1 ∨ w.1 + w.2 ≤ c.gAt)
    (hgA : ∀ x ∈ [K.zero, K.L.S.a, K.L.S.b3], x + 8 * c.n ≤ c.gAt)
    (hbG : c.sl DX + K.w * st * K.J ≤ c.gAt)
    (hNn : K.w * st * K.J ≤ 64 * (c.n + 1)) (hN1 : 1 ≤ K.w * st * K.J) (hlenN : 8 * c.C.len ≤ K.w * st * K.J)
    {s : State} {base T : Addr} (hw : WsReg s base) (ht : TableMem s T (tableWords K c.C (tbl ++ S)))
    (sym : s.syms K.tsym = T)
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K c.C (tbl ++ S)).length⟩ ⟨base, 8192⟩)
    (zero : wordsVal s.mem base K.zero K.L.M.n = 0)
    (coeffA : wordsVal s.mem base K.L.S.a K.L.M.n = c.C.a * 2 ^ (64 * K.L.M.n) % c.C.p)
    (coeffB : wordsVal s.mem base K.L.S.b3 K.L.M.n = (3 * c.C.b) * 2 ^ (64 * K.L.M.n) % c.C.p)
    {src k : Nat} {red : Bool} (hsrc1 : ACC < src) (hsrc2 : src < 45) (hk : sv c base s src = k)
    (hmn : sv c base s MN = c.C.n) (hk2 : red = true → k < 2 * c.C.n)
    (hk' : (if red then k % c.C.n else k) < c.C.n ∨
      ((if red then k % c.C.n else k) < 2 ^ (8 * c.C.len) ∧ 8 * c.C.len < K.w * st * K.J)) :
    WP isa (c.hGenCG K st red src) s (GeneratorPost c base k (G c.C) s) := by
  have h7 := hc.n10
  have hpw : 2 ^ (K.w * st * K.J) ≤ 2 ^ (64 * (c.n + 1)) := Nat.pow_le_pow_right (by decide) hNn
  have hNC : c.C.n ≤ 2 ^ (K.w * st * K.J) :=
    Nat.le_of_lt (Nat.lt_of_lt_of_le hc.n_enc (Nat.pow_le_pow_right (by decide) hlenN))
  have hB : (if red then k % c.C.n else k) + c.hC0 (K.w * st * K.J) < 2 ^ (K.w * st * K.J) := by
    have hpow : 2 ^ (K.w * st * K.J) = 2 * 2 ^ (K.w * st * K.J - 1) := by
      rw [← Nat.pow_succ']; congr 1; omega_using [hN1]
    have hk'' : (if red then k % c.C.n else k) < c.C.n ∨
        (if red then k % c.C.n else k) < 2 ^ (K.w * st * K.J - 1) :=
      hk'.imp_right fun ⟨a, b⟩ => Nat.lt_of_lt_of_le a (Nat.pow_le_pow_right (by decide) (by omega_using [b]))
    unfold Cfg.hC0
    generalize (if red then k % c.C.n else k) = k' at hk'' ⊢
    omega_using [hk'', hNC, hpow]
  unfold Cfg.hGenCG
  refine WP.seq (WP.mono_syms (hPrep_ok hc (by omega_using [hn4]) hw.ws hw.at3 hsrc1 hsrc2 hk hmn hk2
    (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) (Nat.lt_of_lt_of_le hB hpw)) (Nat.lt_of_lt_of_le hB hpw))
    fun u ⟨bu, ku, ou⟩ syu => ?_)
  have hwu : WsReg u base := hw.of_kp ku
  have rku : Rk powClob s u := (⟨ku.gpr, ku.rd, ku.wr, ku.sp⟩ : Rk _ s u).mono
  have hWb : ∀ w ∈ hPrepW c, w.1 + w.2 ≤ 8192 := by
    obtain eDX : c.sl DX = 64 + 8 * c.n * 17 := sl_eq c DX
    obtain eTMP : c.sl TMP = 64 + 8 * c.n * 2 := sl_eq c TMP
    obtain eACC : c.sl ACC = 64 + 8 * c.n * 29 := sl_eq c ACC
    intro w hw'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl | rfl <;> dsimp only <;> omega_arith
  have keepW : ∀ x ∈ [K.zero, K.L.S.a, K.L.S.b3], wordsVal u.mem base x K.L.M.n = wordsVal s.mem base x K.L.M.n :=
    fun x hx => by
      obtain ⟨hx1, hx2⟩ := hapart x hx
      rw [hKn]; exact ou.wordsVal hx2 (by have := hw.nowrap; omega_using [hx1, this])
  have hkk : (if red then k % c.C.n else k) % c.C.n = k % c.C.n := by
    cases red <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.mod_mod]
  obtain hg := gAt_eq c
  have hnw := hw.nowrap
  obtain keepG : ∀ (t : State), Unch base [(c.gAt, 16)] u.mem t.mem → ∀ x ∈ [K.zero, K.L.S.a, K.L.S.b3],
      wordsVal t.mem base x K.L.M.n = wordsVal u.mem base x K.L.M.n := fun t O x hx => by
    obtain hx1 := hgA x hx
    rw [hKn]
    exact O.wordsVal (fun w hw' => by rw [List.mem_singleton.mp hw']; exact .inl hx1) (by omega_arith)
  obtain hL : ∀ r, r ∉ powClob → r ∉ linkRegs := fun r hr h => hr (by
    simp only [linkRegs, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> decide)
  refine WP.mono (gCall_of hL (by decide) hwu hWg
    (P := fun t => (∀ x ∈ [K.L.R.x, K.L.R.y, K.L.R.z], wordsVal t.mem base x K.L.M.n < c.C.p) ∧
      Rep c.C (tmv c.C K.L.M.n base t K.L.R.x) (tmv c.C K.L.M.n base t K.L.R.y)
        (tmv c.C K.L.M.n base t K.L.R.z) (zmul (hHi ((if red then k % c.C.n else k) + c.hC0 (K.w * st * K.J)) K.w st K.J 0) P))
    (fun t t' e h => by simpa only [tmv, e] using h)
    (fun t hwt O syt trd twr => WP.mono (VG.Proof.Weierstrass.PPC64LE.TCombC.combC_ok K h hC hS hSc hJst hwt ((ht.unch (by rw [ku.rd, ku.wr]) ou hWb hd).unch (by rw [trd, twr]) O
        (fun w hw' => by rw [List.mem_singleton.mp hw']; dsimp only; omega_arith) hd) (by rw [syt, syu]; exact sym) hd
    (by rw [keepG t O _ (by simp), keepW _ (by simp), zero]) (fun q hq => by
        rw [O.byte (fun w hw' => by rw [List.mem_singleton.mp hw']; dsimp only; omega_arith) (by omega_arith)]
        exact bu q (Nat.lt_of_lt_of_le hq hNn))
    (by rw [keepG t O _ (by simp), keepW _ (by simp), coeffA]) (by rw [keepG t O _ (by simp), keepW _ (by simp), coeffB])
    (bm := c.mont c.C.b) (by rw [hKn]; rfl))
      fun t' ⟨rk, ut, lt, rep⟩ => ⟨rk, ut, lt, rep⟩))
    fun t ⟨rk, ut, lt, rep⟩ => ⟨rku.trans rk, ((unch_hPrepWf hn4 ou).trans ut).cover hcover, ?_, ?_⟩
  · rw [hKn, hRx, hRy, hRz] at lt; exact lt
  · rw [hKn, hRx, hRy, hRz, hHi_zero, Nat.mul_assoc K.J, Nat.mul_comm K.J] at rep
    unfold Cfg.hC0 at rep
    rw [hamb_final_mod hC h.hamb.onP h.hamb.dbl h.hamb.ord (by unfold Cfg.hC0 at hB; exact hB) hNC hN1
      hc.n_odd hkk] at rep
    exact rep


open VG.Proof.Weierstrass.PPC64LE.Mont VG.Proof.Weierstrass.PPC64LE.TComb VG.Proof.Weierstrass.PPC64LE.TCombHI
  VG.Proof.Weierstrass.PPC64LE.Point VG.Spec.Weierstrass in
/-- `[k]G` by `Cfg.hGenWCG`: `hGenWC_ok`, with the comb called as
`vg_<curve>_mul_g` (`gCall_of`). -/
theorem hGenWCG_ok (hc : CfgOk c) (hn4 : 4 ≤ c.n) {K : TCombCfg} {P : Spec.Weierstrass.Point c.C}
    {tbl S : List (List (Nat × Nat))} {st : Nat} (h : HConfigI K c.C P tbl st c.hbW (c.sl ACC)) (hC : Law c.C)
    (hA : VG.Proof.Weierstrass.PPC64LE.TCombAI.AccOk K (c.sl ACC) c.hbW c.accW)
    (hS : VG.Proof.Weierstrass.HSafe c.C K.J K.w st) (hSc : HambS c.C P K.J K.w st S)
    (hJst : K.J + st < 2 ^ 15)
    (hKn : K.L.M.n = c.n) (hRx : K.L.R.x = c.sl RX) (hRy : K.L.R.y = c.sl RY) (hRz : K.L.R.z = c.sl RZ)
    (hapart : ∀ x ∈ [K.zero, K.L.S.a, K.L.S.b3], x + 8 * c.n ≤ 8192 ∧
      ∀ w ∈ hPrepWW c, x + 8 * c.n ≤ w.1 ∨ w.1 + w.2 ≤ x)
    (hcover : ∀ w ∈ hPrepWf c ++ [(c.hbW, 64 * (c.n + 1))] ++
      (c.gAt, 16) :: (c.sl ACC, 8 * c.n) :: VG.Proof.Weierstrass.PPC64LE.TCombAI.lwA K c.accW,
      ∃ v ∈ ladWp (ladderAt c GX GY) ++ genX c, v.1 ≤ w.1 ∧ w.1 + w.2 ≤ v.1 + v.2)
    (hWg : ∀ w ∈ (c.sl ACC, 8 * K.L.M.n) :: VG.Proof.Weierstrass.PPC64LE.TCombAI.lwA K c.accW,
      c.gAt + 16 ≤ w.1 ∨ w.1 + w.2 ≤ c.gAt)
    (hgA : ∀ x ∈ [K.zero, K.L.S.a, K.L.S.b3], x + 8 * c.n ≤ c.gAt)
    (hbG : c.gAt + 16 ≤ c.hbW)
    (hNn : K.w * st * K.J ≤ 64 * (c.n + 1)) (hN1 : 1 ≤ K.w * st * K.J)
    (hlenN : 8 * c.C.len < K.w * st * K.J)
    {s : State} {base T : Addr} (hw : WsReg s base) (ht : TableMem s T (tableWords K c.C (tbl ++ S)))
    (sym : s.syms K.tsym = T)
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K c.C (tbl ++ S)).length⟩ ⟨base, 8192⟩)
    (zero : wordsVal s.mem base K.zero K.L.M.n = 0)
    (coeffA : wordsVal s.mem base K.L.S.a K.L.M.n = c.C.a * 2 ^ (64 * K.L.M.n) % c.C.p)
    (coeffB : wordsVal s.mem base K.L.S.b3 K.L.M.n = (3 * c.C.b) * 2 ^ (64 * K.L.M.n) % c.C.p)
    {src k : Nat} (hsrc1 : ACC < src) (hsrc2 : src < 45) (hk : sv c base s src = k)
    (hkl : k < 2 ^ (8 * c.C.len)) :
    WP isa (c.hGenWCG K st src) s (GeneratorPost c base k (G c.C) s) := by
  have h7 := hc.n10
  have hpw : 2 ^ (K.w * st * K.J) ≤ 2 ^ (64 * (c.n + 1)) := Nat.pow_le_pow_right (by decide) hNn
  have hNC : c.C.n ≤ 2 ^ (K.w * st * K.J) :=
    Nat.le_of_lt (Nat.lt_of_lt_of_le hc.n_enc (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt hlenN)))
  have hB : k + c.hC0 (K.w * st * K.J) < 2 ^ (K.w * st * K.J) := by
    have hpow : 2 ^ (K.w * st * K.J) = 2 * 2 ^ (K.w * st * K.J - 1) := by
      rw [← Nat.pow_succ']; congr 1; omega_using [hN1]
    have hk' : k < 2 ^ (K.w * st * K.J - 1) :=
      Nat.lt_of_lt_of_le hkl (Nat.pow_le_pow_right (by decide) (by omega_using [hlenN]))
    unfold Cfg.hC0
    omega_using [hk', hNC, hpow]
  unfold Cfg.hGenWCG
  refine WP.seq (WP.mono_syms (hPrepW_ok hc hw.ws hw.at3 hsrc1 hsrc2 hk
    (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) (Nat.lt_of_lt_of_le hB hpw)) (Nat.lt_of_lt_of_le hB hpw))
    fun u ⟨bu, ku, ou⟩ syu => ?_)
  have hwu : WsReg u base := hw.of_kp ku
  have rku : Rk powClob s u := (⟨ku.gpr, ku.rd, ku.wr, ku.sp⟩ : Rk _ s u).mono
  have hWb : ∀ w ∈ hPrepWW c, w.1 + w.2 ≤ 8192 := by
    obtain eDX : c.sl DX = 64 + 8 * c.n * 17 := sl_eq c DX
    obtain eACC : c.sl ACC = 64 + 8 * c.n * 29 := sl_eq c ACC
    obtain eW : c.hbW = 4096 + 64 * c.n * 4 := bitsAt_eq c 4
    intro w hw'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl | rfl <;> dsimp only <;> omega_arith
  have keepW : ∀ x ∈ [K.zero, K.L.S.a, K.L.S.b3], wordsVal u.mem base x K.L.M.n = wordsVal s.mem base x K.L.M.n :=
    fun x hx => by
      obtain ⟨hx1, hx2⟩ := hapart x hx
      rw [hKn]; exact ou.wordsVal hx2 (by have := hw.nowrap; omega_using [hx1, this])
  obtain hg := gAt_eq c
  have hnw := hw.nowrap
  obtain keepG : ∀ (t : State), Unch base [(c.gAt, 16)] u.mem t.mem → ∀ x ∈ [K.zero, K.L.S.a, K.L.S.b3],
      wordsVal t.mem base x K.L.M.n = wordsVal u.mem base x K.L.M.n := fun t O x hx => by
    obtain hx1 := hgA x hx
    rw [hKn]
    exact O.wordsVal (fun w hw' => by rw [List.mem_singleton.mp hw']; exact .inl hx1) (by omega_arith)
  obtain hL : ∀ r, r ∉ powClob → r ∉ linkRegs := fun r hr h => hr (by
    simp only [linkRegs, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> decide)
  refine WP.mono (gCall_of hL (by decide) hwu hWg
    (P := fun t => (∀ x ∈ [K.L.R.x, K.L.R.y, K.L.R.z], wordsVal t.mem base x K.L.M.n < c.C.p) ∧
      Rep c.C (tmv c.C K.L.M.n base t K.L.R.x) (tmv c.C K.L.M.n base t K.L.R.y)
        (tmv c.C K.L.M.n base t K.L.R.z) (zmul (hHi (k + c.hC0 (K.w * st * K.J)) K.w st K.J 0) P))
    (fun t t' e h => by simpa only [tmv, e] using h)
    (fun t hwt O syt trd twr => WP.mono (VG.Proof.Weierstrass.PPC64LE.TCombC.combCI_ok K h hA hC hS hSc hJst hwt ((ht.unch (by rw [ku.rd, ku.wr]) ou hWb hd).unch (by rw [trd, twr]) O
        (fun w hw' => by rw [List.mem_singleton.mp hw']; dsimp only; omega_arith) hd) (by rw [syt, syu]; exact sym) hd
    (by rw [keepG t O _ (by simp), keepW _ (by simp), zero]) (fun q hq => by
        rw [O.byte (fun w hw' => by rw [List.mem_singleton.mp hw']; dsimp only; omega_arith)
          (by have := h.bitsEnd; omega_arith)]
        exact bu q (Nat.lt_of_lt_of_le hq hNn))
    (by rw [keepG t O _ (by simp), keepW _ (by simp), coeffA]) (by rw [keepG t O _ (by simp), keepW _ (by simp), coeffB]) (bm := c.mont c.C.b)
    (by rw [hKn]; rfl))
      fun t' ⟨rk, ut, lt, rep⟩ => ⟨rk, ut, lt, rep⟩))
    fun t ⟨rk, ut, lt, rep⟩ => ⟨rku.trans rk, ((unch_hPrepWf_W hn4 ou).trans (hKn ▸ ut)).cover hcover, ?_, ?_⟩
  · rw [hKn, hRx, hRy, hRz] at lt; exact lt
  · rw [hKn, hRx, hRy, hRz, hHi_zero, Nat.mul_assoc K.J, Nat.mul_comm K.J] at rep
    unfold Cfg.hC0 at rep
    rw [hamb_final_mod hC h.hamb.onP h.hamb.dbl h.hamb.ord (by unfold Cfg.hC0 at hB; exact hB) hNC hN1
      hc.n_odd rfl] at rep
    exact rep

open VG.Proof.Weierstrass.PPC64LE.Mont VG.Proof.Weierstrass.PPC64LE.TComb VG.Proof.Weierstrass.PPC64LE.TCombH
  VG.Proof.Weierstrass.PPC64LE.Point VG.Spec.Weierstrass in
/-- `[k]G` by `Cfg.hGenG`: `hGen_ok`, with the comb called as
`vg_<curve>_mul_g` (`gCall_of`). -/
theorem hGenG_ok (hc : CfgOk c) (hn4 : 4 ≤ c.n) {K : TCombCfg} {P : Spec.Weierstrass.Point c.C}
    {tbl : List (List (Nat × Nat))} {st : Nat} (h : HConfig K c.C P tbl st (c.sl DX)) (hC : Law c.C)
    (hKn : K.L.M.n = c.n) (hRx : K.L.R.x = c.sl RX) (hRy : K.L.R.y = c.sl RY) (hRz : K.L.R.z = c.sl RZ)
    (hapart : ∀ x ∈ [K.zero, K.L.S.a, K.L.S.b3], x + 8 * c.n ≤ 8192 ∧
      ∀ w ∈ hPrepW c, x + 8 * c.n ≤ w.1 ∨ w.1 + w.2 ≤ x)
    (hcover : ∀ w ∈ hPrepWf c ++ (c.gAt, 16) :: writes K, ∃ v ∈ ladWp (ladderAt c GX GY) ++ genX c,
      v.1 ≤ w.1 ∧ w.1 + w.2 ≤ v.1 + v.2)
    (hWg : ∀ w ∈ writes K, c.gAt + 16 ≤ w.1 ∨ w.1 + w.2 ≤ c.gAt)
    (hgA : ∀ x ∈ [K.zero, K.L.S.a, K.L.S.b3], x + 8 * c.n ≤ c.gAt)
    (hbG : c.sl DX + K.w * st * K.J ≤ c.gAt)
    (hNn : K.w * st * K.J ≤ 64 * (c.n + 1)) (hN1 : 1 ≤ K.w * st * K.J) (hlenN : 8 * c.C.len ≤ K.w * st * K.J)
    {s : State} {base T : Addr} (hw : WsReg s base) (ht : TableMem s T (tableWords K c.C tbl))
    (sym : s.syms K.tsym = T) (hd : Region.Disjoint ⟨T, 8 * (tableWords K c.C tbl).length⟩ ⟨base, 8192⟩)
    (zero : wordsVal s.mem base K.zero K.L.M.n = 0)
    (coeffA : wordsVal s.mem base K.L.S.a K.L.M.n = c.C.a * 2 ^ (64 * K.L.M.n) % c.C.p)
    (coeffB : wordsVal s.mem base K.L.S.b3 K.L.M.n = (3 * c.C.b) * 2 ^ (64 * K.L.M.n) % c.C.p)
    {src k : Nat} {red : Bool} (hsrc1 : ACC < src) (hsrc2 : src < 45) (hk : sv c base s src = k)
    (hmn : sv c base s MN = c.C.n) (hk2 : red = true → k < 2 * c.C.n)
    (hk' : (if red then k % c.C.n else k) < c.C.n ∨
      ((if red then k % c.C.n else k) < 2 ^ (8 * c.C.len) ∧ 8 * c.C.len < K.w * st * K.J)) :
    WP isa (c.hGenG K st red src) s (GeneratorPost c base k (G c.C) s) := by
  have h7 := hc.n10
  have hpw : 2 ^ (K.w * st * K.J) ≤ 2 ^ (64 * (c.n + 1)) := Nat.pow_le_pow_right (by decide) hNn
  have hNC : c.C.n ≤ 2 ^ (K.w * st * K.J) :=
    Nat.le_of_lt (Nat.lt_of_lt_of_le hc.n_enc (Nat.pow_le_pow_right (by decide) hlenN))
  have hB : (if red then k % c.C.n else k) + c.hC0 (K.w * st * K.J) < 2 ^ (K.w * st * K.J) := by
    have hpow : 2 ^ (K.w * st * K.J) = 2 * 2 ^ (K.w * st * K.J - 1) := by
      rw [← Nat.pow_succ']; congr 1; omega_using [hN1]
    have hk'' : (if red then k % c.C.n else k) < c.C.n ∨
        (if red then k % c.C.n else k) < 2 ^ (K.w * st * K.J - 1) :=
      hk'.imp_right fun ⟨a, b⟩ => Nat.lt_of_lt_of_le a (Nat.pow_le_pow_right (by decide) (by omega_using [b]))
    unfold Cfg.hC0
    generalize (if red then k % c.C.n else k) = k' at hk'' ⊢
    omega_using [hk'', hNC, hpow]
  unfold Cfg.hGenG
  refine WP.seq (WP.mono_syms (hPrep_ok hc (by omega_using [hn4]) hw.ws hw.at3 hsrc1 hsrc2 hk hmn hk2
    (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) (Nat.lt_of_lt_of_le hB hpw)) (Nat.lt_of_lt_of_le hB hpw))
    fun u ⟨bu, ku, ou⟩ syu => ?_)
  have hwu : WsReg u base := hw.of_kp ku
  have rku : Rk powClob s u := (⟨ku.gpr, ku.rd, ku.wr, ku.sp⟩ : Rk _ s u).mono
  have hWb : ∀ w ∈ hPrepW c, w.1 + w.2 ≤ 8192 := by
    obtain eDX : c.sl DX = 64 + 8 * c.n * 17 := sl_eq c DX
    obtain eTMP : c.sl TMP = 64 + 8 * c.n * 2 := sl_eq c TMP
    obtain eACC : c.sl ACC = 64 + 8 * c.n * 29 := sl_eq c ACC
    intro w hw'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl | rfl <;> dsimp only <;> omega_arith
  have keepW : ∀ x ∈ [K.zero, K.L.S.a, K.L.S.b3], wordsVal u.mem base x K.L.M.n = wordsVal s.mem base x K.L.M.n :=
    fun x hx => by
      obtain ⟨hx1, hx2⟩ := hapart x hx
      rw [hKn]; exact ou.wordsVal hx2 (by have := hw.nowrap; omega_using [hx1, this])
  have hkk : (if red then k % c.C.n else k) % c.C.n = k % c.C.n := by
    cases red <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.mod_mod]
  obtain hg := gAt_eq c
  have hnw := hw.nowrap
  obtain keepG : ∀ (t : State), Unch base [(c.gAt, 16)] u.mem t.mem → ∀ x ∈ [K.zero, K.L.S.a, K.L.S.b3],
      wordsVal t.mem base x K.L.M.n = wordsVal u.mem base x K.L.M.n := fun t O x hx => by
    obtain hx1 := hgA x hx
    rw [hKn]
    exact O.wordsVal (fun w hw' => by rw [List.mem_singleton.mp hw']; exact .inl hx1) (by omega_arith)
  obtain hL : ∀ r, r ∉ powClob → r ∉ linkRegs := fun r hr h => hr (by
    simp only [linkRegs, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> decide)
  refine WP.mono (gCall_of hL (by decide) hwu hWg
    (P := fun t => (∀ x ∈ [K.L.R.x, K.L.R.y, K.L.R.z], wordsVal t.mem base x K.L.M.n < c.C.p) ∧
      Rep c.C (tmv c.C K.L.M.n base t K.L.R.x) (tmv c.C K.L.M.n base t K.L.R.y)
        (tmv c.C K.L.M.n base t K.L.R.z) (zmul (hHi ((if red then k % c.C.n else k) + c.hC0 (K.w * st * K.J)) K.w st K.J 0) P))
    (fun t t' e h => by simpa only [tmv, e] using h)
    (fun t hwt O syt trd twr => WP.mono (combH_ok K h hC hwt ((ht.unch (by rw [ku.rd, ku.wr]) ou hWb hd).unch (by rw [trd, twr]) O
        (fun w hw' => by rw [List.mem_singleton.mp hw']; dsimp only; omega_arith) hd) (by rw [syt, syu]; exact sym) hd
    (by rw [keepG t O _ (by simp), keepW _ (by simp), zero]) (fun q hq => by
        rw [O.byte (fun w hw' => by rw [List.mem_singleton.mp hw']; dsimp only; omega_arith)
          (by have := h.bitsEnd; omega_arith)]
        exact bu q (Nat.lt_of_lt_of_le hq hNn))
    (by rw [keepG t O _ (by simp), keepW _ (by simp), coeffA]) (by rw [keepG t O _ (by simp), keepW _ (by simp), coeffB])
    (bm := c.mont c.C.b) (by rw [hKn]; rfl))
      fun t' ⟨rk, ut, lt, rep⟩ => ⟨rk, ut, lt, rep⟩))
    fun t ⟨rk, ut, lt, rep⟩ => ⟨rku.trans rk, ((unch_hPrepWf hn4 ou).trans ut).cover hcover, ?_, ?_⟩
  · rw [hKn, hRx, hRy, hRz] at lt; exact lt
  · rw [hKn, hRx, hRy, hRz, hHi_zero, Nat.mul_assoc K.J, Nat.mul_comm K.J] at rep
    unfold Cfg.hC0 at rep
    rw [hamb_final_mod hC h.hamb.onP h.hamb.dbl h.hamb.ord (by unfold Cfg.hC0 at hB; exact hB) hNC hN1
      hc.n_odd hkk] at rep
    exact rep


open VG.Proof.Weierstrass.PPC64LE.Mont VG.Proof.Weierstrass.PPC64LE.TComb VG.Proof.Weierstrass.PPC64LE.TCombHI
  VG.Proof.Weierstrass.PPC64LE.Point VG.Spec.Weierstrass in
/-- `[k]G` by `Cfg.hGenWG`: `hGenW_ok`, with the comb called as
`vg_<curve>_mul_g` (`gCall_of`). -/
theorem hGenWG_ok (hc : CfgOk c) (hn4 : 4 ≤ c.n) {K : TCombCfg} {P : Spec.Weierstrass.Point c.C}
    {tbl : List (List (Nat × Nat))} {st : Nat} (h : HConfigI K c.C P tbl st c.hbW (c.sl ACC)) (hC : Law c.C)
    (hKn : K.L.M.n = c.n) (hRx : K.L.R.x = c.sl RX) (hRy : K.L.R.y = c.sl RY) (hRz : K.L.R.z = c.sl RZ)
    (hapart : ∀ x ∈ [K.zero, K.L.S.a, K.L.S.b3], x + 8 * c.n ≤ 8192 ∧
      ∀ w ∈ hPrepWW c, x + 8 * c.n ≤ w.1 ∨ w.1 + w.2 ≤ x)
    (hcover : ∀ w ∈ hPrepWf c ++ [(c.hbW, 64 * (c.n + 1))] ++ (c.gAt, 16) :: (c.sl ACC, 8 * c.n) :: ladWx K.L,
      ∃ v ∈ ladWp (ladderAt c GX GY) ++ genX c, v.1 ≤ w.1 ∧ w.1 + w.2 ≤ v.1 + v.2)
    (hWg : ∀ w ∈ (c.sl ACC, 8 * K.L.M.n) :: ladWx K.L, c.gAt + 16 ≤ w.1 ∨ w.1 + w.2 ≤ c.gAt)
    (hgA : ∀ x ∈ [K.zero, K.L.S.a, K.L.S.b3], x + 8 * c.n ≤ c.gAt)
    (hbG : c.gAt + 16 ≤ c.hbW)
    (hNn : K.w * st * K.J ≤ 64 * (c.n + 1)) (hN1 : 1 ≤ K.w * st * K.J)
    (hlenN : 8 * c.C.len < K.w * st * K.J)
    {s : State} {base T : Addr} (hw : WsReg s base) (ht : TableMem s T (tableWords K c.C tbl))
    (sym : s.syms K.tsym = T) (hd : Region.Disjoint ⟨T, 8 * (tableWords K c.C tbl).length⟩ ⟨base, 8192⟩)
    (zero : wordsVal s.mem base K.zero K.L.M.n = 0)
    (coeffA : wordsVal s.mem base K.L.S.a K.L.M.n = c.C.a * 2 ^ (64 * K.L.M.n) % c.C.p)
    (coeffB : wordsVal s.mem base K.L.S.b3 K.L.M.n = (3 * c.C.b) * 2 ^ (64 * K.L.M.n) % c.C.p)
    {src k : Nat} (hsrc1 : ACC < src) (hsrc2 : src < 45) (hk : sv c base s src = k)
    (hkl : k < 2 ^ (8 * c.C.len)) :
    WP isa (c.hGenWG K st src) s (GeneratorPost c base k (G c.C) s) := by
  have h7 := hc.n10
  have hpw : 2 ^ (K.w * st * K.J) ≤ 2 ^ (64 * (c.n + 1)) := Nat.pow_le_pow_right (by decide) hNn
  have hNC : c.C.n ≤ 2 ^ (K.w * st * K.J) :=
    Nat.le_of_lt (Nat.lt_of_lt_of_le hc.n_enc (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt hlenN)))
  have hB : k + c.hC0 (K.w * st * K.J) < 2 ^ (K.w * st * K.J) := by
    have hpow : 2 ^ (K.w * st * K.J) = 2 * 2 ^ (K.w * st * K.J - 1) := by
      rw [← Nat.pow_succ']; congr 1; omega_using [hN1]
    have hk' : k < 2 ^ (K.w * st * K.J - 1) :=
      Nat.lt_of_lt_of_le hkl (Nat.pow_le_pow_right (by decide) (by omega_using [hlenN]))
    unfold Cfg.hC0
    omega_using [hk', hNC, hpow]
  unfold Cfg.hGenWG
  refine WP.seq (WP.mono_syms (hPrepW_ok hc hw.ws hw.at3 hsrc1 hsrc2 hk
    (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) (Nat.lt_of_lt_of_le hB hpw)) (Nat.lt_of_lt_of_le hB hpw))
    fun u ⟨bu, ku, ou⟩ syu => ?_)
  have hwu : WsReg u base := hw.of_kp ku
  have rku : Rk powClob s u := (⟨ku.gpr, ku.rd, ku.wr, ku.sp⟩ : Rk _ s u).mono
  have hWb : ∀ w ∈ hPrepWW c, w.1 + w.2 ≤ 8192 := by
    obtain eDX : c.sl DX = 64 + 8 * c.n * 17 := sl_eq c DX
    obtain eACC : c.sl ACC = 64 + 8 * c.n * 29 := sl_eq c ACC
    obtain eW : c.hbW = 4096 + 64 * c.n * 4 := bitsAt_eq c 4
    intro w hw'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl | rfl <;> dsimp only <;> omega_arith
  have keepW : ∀ x ∈ [K.zero, K.L.S.a, K.L.S.b3], wordsVal u.mem base x K.L.M.n = wordsVal s.mem base x K.L.M.n :=
    fun x hx => by
      obtain ⟨hx1, hx2⟩ := hapart x hx
      rw [hKn]; exact ou.wordsVal hx2 (by have := hw.nowrap; omega_using [hx1, this])
  obtain hg := gAt_eq c
  have hnw := hw.nowrap
  obtain keepG : ∀ (t : State), Unch base [(c.gAt, 16)] u.mem t.mem → ∀ x ∈ [K.zero, K.L.S.a, K.L.S.b3],
      wordsVal t.mem base x K.L.M.n = wordsVal u.mem base x K.L.M.n := fun t O x hx => by
    obtain hx1 := hgA x hx
    rw [hKn]
    exact O.wordsVal (fun w hw' => by rw [List.mem_singleton.mp hw']; exact .inl hx1) (by omega_arith)
  obtain hL : ∀ r, r ∉ powClob → r ∉ linkRegs := fun r hr h => hr (by
    simp only [linkRegs, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> decide)
  refine WP.mono (gCall_of hL (by decide) hwu hWg
    (P := fun t => (∀ x ∈ [K.L.R.x, K.L.R.y, K.L.R.z], wordsVal t.mem base x K.L.M.n < c.C.p) ∧
      Rep c.C (tmv c.C K.L.M.n base t K.L.R.x) (tmv c.C K.L.M.n base t K.L.R.y)
        (tmv c.C K.L.M.n base t K.L.R.z) (zmul (hHi (k + c.hC0 (K.w * st * K.J)) K.w st K.J 0) P))
    (fun t t' e h => by simpa only [tmv, e] using h)
    (fun t hwt O syt trd twr => WP.mono (combHI_ok K h hC hwt ((ht.unch (by rw [ku.rd, ku.wr]) ou hWb hd).unch (by rw [trd, twr]) O
        (fun w hw' => by rw [List.mem_singleton.mp hw']; dsimp only; omega_arith) hd) (by rw [syt, syu]; exact sym) hd
    (by rw [keepG t O _ (by simp), keepW _ (by simp), zero]) (fun q hq => by
        rw [O.byte (fun w hw' => by rw [List.mem_singleton.mp hw']; dsimp only; omega_arith)
          (by have := h.bitsEnd; omega_arith)]
        exact bu q (Nat.lt_of_lt_of_le hq hNn))
    (by rw [keepG t O _ (by simp), keepW _ (by simp), coeffA]) (by rw [keepG t O _ (by simp), keepW _ (by simp), coeffB]) (bm := c.mont c.C.b)
    (by rw [hKn]; rfl))
      fun t' ⟨rk, ut, lt, rep⟩ => ⟨rk, ut, lt, rep⟩))
    fun t ⟨rk, ut, lt, rep⟩ => ⟨rku.trans rk, ((unch_hPrepWf_W hn4 ou).trans (hKn ▸ ut)).cover hcover, ?_, ?_⟩
  · rw [hKn, hRx, hRy, hRz] at lt; exact lt
  · rw [hKn, hRx, hRy, hRz, hHi_zero, Nat.mul_assoc K.J, Nat.mul_comm K.J] at rep
    unfold Cfg.hC0 at rep
    rw [hamb_final_mod hC h.hamb.onP h.hamb.dbl h.hamb.ord (by unfold Cfg.hC0 at hB; exact hB) hNC hN1
      hc.n_odd rfl] at rep
    exact rep



end VG.Proof.Ecdsa.PPC64LE
