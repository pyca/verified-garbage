module

public import VerifiedGarbage.Proof.Framework.AArch64.Inline
public import VerifiedGarbage.Impl.KeepCall.AArch64
import VerifiedGarbage.Proof.Framework.AArch64.Call
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.AddrArith

/-!
# Calls that keep the link in `x11`, on AArch64

`Impl.KeepCall.AArch64.keepCall n c` calls the internal function `n`, whose
code is `c`, from a function that saves no link: it keeps it in `x11`, which
`c` does not write. `wp_keepCall` is its run, from `c`'s; `WP.gprsKept` is
`WP.gprs` of code whose only calls are such.
-/

@[expose] public section

namespace VG.AArch64

open VG.Impl.KeepCall.AArch64

theorem exec_mov (s : State) (d n : Reg) : exec (.addImm .x d n 0) s = some (s.write .x d (s.gpr n)) := by
  simpa only [State.read, BitVec.setWidth_eq, BitVec.add_zero] using
    exec_addImm_x (s := s) (d := d) (n := n) (imm := 0) (by decide)

/-- What `keepCall`'s code runs from: the state before, but for `x11` and
the registers a call writes. -/
structure Entered (s t : State) : Prop where
  gpr : ∀ r, r ≠ .x11 → r ∉ linkRegs → t.gpr r = s.gpr r
  mem : t.mem = s.mem
  rd : t.rd = s.rd
  wr : t.wr = s.wr
  sp : t.sp = s.sp
  v : t.v = s.v

/-- The link restored. -/
theorem wp_keepCall {n : String} {c : Prog isa} {s : State} {P : State → State → Prop} {Q : State → Prop}
    (hc : c.allInstrs (fun i => !clobbers i .x30 && !clobbers i .x11) = true) (hn : c.noCalls = true)
    (h : ∀ t, Entered s t → WP isa c t (P t))
    (hQ : ∀ t u, Entered s t → P t u → Q (u.write .x .x30 (s.gpr .x30))) : WP isa (keepCall n c) s Q := by
  let a := s.write .x .x11 (s.gpr .x30)
  have ha : exec (.addImm .x .x11 .x30 0) s = some a := exec_mov ..
  refine WP.seq (WP.block_cons_iff.mpr ⟨a, ha, WP.block_nil ?_⟩)
  have ht : Entered s a.callEntry := by
    refine ⟨fun r h11 hl => ?_, rfl, rfl, rfl, rfl, rfl⟩
    rw [State.callEntry_gpr a hl]
    exact RegUpd.gpr_write_of_ne s .x _ h11
  obtain ⟨tr, u, he, hu⟩ := h _ ht
  rw [Code.allInstrs_eq] at hc
  have hc' := fun i hi => List.all_eq_true.mp hc i hi
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc'
  have lr : u.gpr .x30 = a.callEntry.gpr .x30 := Exec.gpr (fun i hi => (hc' i hi).1) he (.inl hn)
  have x11 : u.gpr .x11 = s.gpr .x30 := by
    rw [Exec.gpr (fun i hi => (hc' i hi).2) he (.inl hn), State.callEntry_gpr a (by decide)]
    exact (show (s.write .x .x11 (s.gpr .x30)).gpr .x11 = _ from RegUpd.gpr_write_self ..).trans (BitVec.setWidth_eq _)
  refine WP.seq ⟨_, u, Exec.call (call_callEntry a) he (by simp only [isa, VG.AArch64.ret, lr, ↓reduceIte]), ?_⟩
  refine WP.block_cons_iff.mpr ⟨u.write .x .x30 (u.gpr .x11), exec_mov .., WP.block_nil ?_⟩
  rw [x11]; exact hQ _ _ ht hu

theorem mov_run {s s' : State} {t : List Leak} {d n : Reg} (e : Exec isa (.block [.addImm .x d n 0]) s t s') :
    s' = s.write .x d (s.gpr n) := by
  cases e with
  | block h =>
    simp only [execBlock, isa, exec_mov, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    exact h.1.symm

/-- Whether code keeps `x30`: no instruction writes it, but after a
`keepCall`. -/
noncomputable def keepsLink : Prog isa → Bool
  | .block is => is.all fun i => !clobbers i .x30
  | .seq a b =>
    (match a, b with
      | .block p, .seq (.call _ c) (.block q) =>
        p == [.addImm .x .x11 .x30 0] && q == [.addImm .x .x30 .x11 0] && c.noCalls &&
          c.allInstrs fun i => !clobbers i .x11
      | _, _ => false) || (keepsLink a && keepsLink b)
  | .ite _ a b => keepsLink a && keepsLink b
  | .loop b _ => keepsLink b
  | _ => false

theorem keepsLink_ok {c : Prog isa} {s s' : State} {t : List Leak} (e : Exec isa c s t s')
    (h : keepsLink c = true) : s'.gpr .x30 = s.gpr .x30 := by
  induction e with
  | block b =>
    exact Exec.gpr (c := .block _) (fun i hi => by simpa using List.all_eq_true.mp h i hi) (Exec.block b) (.inl rfl)
  | @seq c₁ c₂ _ _ _ _ _ e₁ e₂ ih₁ ih₂ =>
    simp only [keepsLink, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | h
    · split at h
      · simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨⟨⟨rfl, rfl⟩, hn⟩, hc⟩ := h
        obtain rfl := mov_run e₁
        cases e₂ with
        | seq ec eb =>
        cases ec with
        | call hca he hr =>
        obtain rfl := mov_run eb
        rw [Code.allInstrs_eq] at hc
        rw [RegUpd.gpr_write_self, BitVec.setWidth_eq, ret_eq hr,
          Exec.gpr (fun i hi => by simpa using List.all_eq_true.mp hc i hi) he (.inl hn),
          (call_eq hca).2.2.2.2 _ (by decide), RegUpd.gpr_write_self, BitVec.setWidth_eq]
      · cases h
    · rw [ih₂ h.2, ih₁ h.1]
  | iteT _ _ ih => simp only [keepsLink, Bool.and_eq_true] at h; exact ih h.1
  | iteF _ _ ih => simp only [keepsLink, Bool.and_eq_true] at h; exact ih h.2
  | loopExit _ _ ih => exact ih h
  | loopNext _ _ _ ih₁ ih₂ => rw [ih₂ h, ih₁ h]
  | call | frame | icall | icallNext => cases h

/-- `WP.gprs` of the callee-saved registers, of code whose only calls are
`keepCall`s. -/
theorem WP.gprsKept {c : Prog isa} {s : State} {Q : State → Prop} (h : WP isa c s Q)
    (hc : c.allInstrs (fun i => (preserved.filter (· != .x30)).all fun r => !clobbers i r) = true)
    (hk : keepsLink c = true) : WP isa c s fun s' => Q s' ∧ ∀ r ∈ preserved, s'.gpr r = s.gpr r := by
  obtain ⟨t, s', e, hq⟩ := h
  refine ⟨t, s', e, hq, fun r hr => ?_⟩
  by_cases h30 : r = .x30
  · subst h30; exact keepsLink_ok e hk
  rw [Code.allInstrs_eq] at hc
  refine Exec.gpr (fun i hi => ?_) e (.inr (preserved_not_link r hr h30))
  have := List.all_eq_true.mp (List.all_eq_true.mp hc i hi) r (List.mem_filter.mpr ⟨hr, by simpa using h30⟩)
  simpa using this

end VG.AArch64
