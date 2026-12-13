module

public import VerifiedGarbage.Proof.Ecdsa.AArch64.EcwCopy
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.AArch64.Exec

/-!
# The window functions' bodies

`vg_ecw_dbl` (`dblB_ok`: `T = R`), `vg_ecw_set_o` (`setOB_ok`: `R` = entry 0),
`vg_ecw_store` (`storeB_ok`: entry `16 - x19` = `R`), `vg_ecw_init` and
`vg_ecw_select`, each from `x0 = base` and `x3 = n`: what they leave, byte by
byte, at the slots (`64 + 8 n i`) and the table (`tbN n`, an entry every
`16 (pcs n)` bytes).
-/

@[expose] public section

namespace VG.Proof.Ecdsa.AArch64.Ecw

open VG VG.AArch64 VG.Impl.Ecdsa.Verify.AArch64.GeneralMul VG.Impl.Ecdsa.AArch64
open VG.Proof.Mont VG.Proof.Mont.AArch64 VG.Proof.Weierstrass VG.Proof.Weierstrass.AArch64

/-- The working space's size. -/
abbrev wsz : Nat := 8192

/-- `n` words, `n` one of the curves'. -/
abbrev NOk (n : Nat) : Prop := n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 8

theorem NOk.le {n : Nat} (h : NOk n) : n ≤ 8 := by rcases h with h | h | h | h <;> omega
theorem NOk.pos {n : Nat} (h : NOk n) : 1 ≤ n := by rcases h with h | h | h | h <;> omega

/-- The registers the functions change. -/
abbrev hClob : List Reg := [.x1, .x2, .x4, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17]

theorem keep_of_vkeep {gs : List Reg} {s t : State} (k : VKeep gs [] s t) (hg : ∀ r ∈ gs, r ∈ hClob) :
    EKeep hClob [.v0] s t :=
  ⟨fun r hr => k.gpr r fun h => hr (hg r h), k.rd, k.wr, k.sp, fun r _ => k.v r List.not_mem_nil⟩

/-- `T = R`: `16 (pcs n)` bytes from `RX`'s slot to `TX`'s. -/
theorem dblB_ok {s : State} {base : Addr} (hs : Scr s base wsz) {n : Nat} (hn : NOk n)
    (h3 : s.gpr .x3 = BitVec.ofNat 64 n) :
    WP isa dblB s fun t => Cpd base (64 + 8 * n * TX) (64 + 8 * n * RX) (16 * pcs n) s.mem t.mem ∧
      Unch base [(64 + 8 * n * TX, 16 * pcs n)] s.mem t.mem ∧ EKeep hClob [.v0] s t := by
  have h8 := hn.le
  have h1 := hn.pos
  rw [dblB]
  refine WP.seq ?_
  rw [WP.block_append_iff, WP.block_append_iff]
  refine WP.mono (nqS_ok h3 h8) fun s₁ ⟨e10, _, k₁⟩ => ?_
  refine WP.mono (slotA_ok (by rw [k₁.gpr _ (by decide)]; exact hs.x0) (by rw [k₁.gpr _ (by decide)]; exact h3) h8
    (base := base) (d := .x5) (i := TX) (by decide) (by decide)) fun s₂ ⟨e5, k₂⟩ => ?_
  refine WP.mono (slotA_ok (by rw [k₂.gpr _ (by decide), k₁.gpr _ (by decide)]; exact hs.x0)
    (by rw [k₂.gpr _ (by decide), k₁.gpr _ (by decide)]; exact h3) h8
    (base := base) (d := .x6) (i := RX) (by decide) (by decide)) fun s₃ ⟨e6, k₃⟩ => ?_
  have m₃ : s₃.mem = s.mem := by rw [k₃.mem, k₂.mem, k₁.mem]
  have K₃ : EKeep hClob [.v0] s s₃ :=
    ((keep_of_vkeep k₁ (by decide)).trans (keep_of_vkeep k₂ (by decide))).trans (keep_of_vkeep k₃ (by decide))
  have hs₃ : Scr s₃ base wsz := K₃.scr hs (by decide)
  refine WP.mono (cp_ok hs₃ (d := 64 + 8 * n * TX) (a := 64 + 8 * n * RX) (cnt := pcs n)
    (by rw [k₃.gpr _ (by decide)]; exact e5) e6
    (by rw [k₃.gpr _ (by decide), k₂.gpr _ (by decide)]; exact e10)
    (by decide) (by decide) (by decide) (by simp only [pcs]; omega)
    (by simp only [pcs, TX, wsz]; omega) (by simp only [pcs, RX, wsz]; omega)
    (by simp only [pcs, TX, RX]; omega)) fun t ⟨C, U, K⟩ => ?_
  rw [m₃] at C U
  exact ⟨C, U, K₃.trans (K.mono (by decide) (fun _ h => h))⟩

end VG.Proof.Ecdsa.AArch64.Ecw
