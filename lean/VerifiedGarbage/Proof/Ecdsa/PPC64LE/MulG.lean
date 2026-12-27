module

public import VerifiedGarbage.Impl.Ecdsa.PPC64LE.MulG
public import VerifiedGarbage.Proof.Ecdsa.PPC64LE.HCombW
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
`Cfg.winFn`), and `Cfg.hGenAG`, `hGenG` and `hGenWG` meet `GeneratorPost` on
the state after the saves.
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

end VG.Proof.Ecdsa.PPC64LE
