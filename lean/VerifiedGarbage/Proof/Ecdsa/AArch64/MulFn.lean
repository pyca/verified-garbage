module

public import VerifiedGarbage.Proof.Ecdsa.AArch64.Fixed
import VerifiedGarbage.Proof.Ecdsa.AArch64.Lays
import VerifiedGarbage.Proof.Ecdsa.AArch64.Stages
public import VerifiedGarbage.Proof.Weierstrass.AArch64.Ladder
import VerifiedGarbage.Proof.Weierstrass.Law
import VerifiedGarbage.Proof.Weierstrass.AArch64.Bits
import VerifiedGarbage.Proof.Weierstrass.AArch64.Copy
import VerifiedGarbage.Proof.Weierstrass.AArch64.SetConst
import VerifiedGarbage.Proof.Ecdsa.AArch64.Setup
import VerifiedGarbage.Proof.Weierstrass.Pow
import VerifiedGarbage.Proof.Weierstrass.AArch64.MontCall
import VerifiedGarbage.Proof.Framework.AArch64.Call
import VerifiedGarbage.Proof.Framework.Block

/-!
# `vg_<curve>_mul` on AArch64, and `R = [k]P` by its call

`Cfg.mulBody`: the table of `k`'s bits (`bits_ok`), from the scalar in `K`'s
slot, `Q` (in `R`'s first two slots) copied to `ACC` and `PT`, `R` the point
at infinity (copies of zero and one, `copy_ok`), then `R = [k]Q` by the
ladder (`ladder_ok`, `step_rep'`, with the formulas for `a = 0` if the curve's `a`
is zero), which reads `p`, `a R` and `3 b R` (at
`BM`'s slot, where the contract has it) and writes only its slots, `R`'s,
`ACC`'s, `PT`'s and the table of bits (`mulBody_ok`). `Cfg.mulFn` runs it
between keeping `x19` and `invRegs` (`invKept`) in the words past the table
and restoring them (`mulFn_ok`). `mulAt_ok`: `R = [k]P` by a call of the function, with `P`
copied to `R`'s first two slots and `3 b R` to `BM`'s slot, then `b R` back,
which keeps the signature's constants (`Fixed`).
-/

@[expose] public section

namespace VG.Proof.Ecdsa.AArch64

open VG VG.AArch64 VG.Impl.Mont.AArch64 VG.Impl.Mont VG.Impl.Weierstrass.AArch64 VG.Impl.Weierstrass
open VG.Impl.Ecdsa.AArch64
open VG.Proof.Mont.AArch64 VG.Proof.Mont VG.Proof.Weierstrass.AArch64 VG.Proof.Weierstrass Spec.Weierstrass

variable {c : Cfg}

/-- What `vg_<curve>_mul`'s body writes: `R`'s slots, `ACC`'s and `PT`'s (its
copy of `Q`), the ladder's, its products' temporary area and the table of
`k`'s bits. -/
abbrev mulW (c : Cfg) : List (Nat × Nat) :=
  slW c [RX, RY, RZ, ACC, PT, TX, TY, TZ, T0, T1, T2, T3, T4, T5, DX, DY, DZ] ++
    [(c.invTmp, 8 * c.n), (bitsAt c.n 0, 64 * c.n)]

/-- The point `Q` in `R`'s first two slots, as the proofs decode it. -/
abbrev ptQ (c : Cfg) (base : Addr) (s : State) : Point c.C :=
  .affine (tmv c.C c.n base s (c.sl RX)) (tmv c.C c.n base s (c.sl RY))

/-- What the call of a function that changes only `invClob`'s registers and
the ranges `W` needs and gives, from its caller's memory. -/
def fnK (c : Cfg) (base : Addr) (mem : Mem) (W : List (Nat × Nat)) (R : Mem → Mem → Prop) : Contract isa where
  pre t := Scr t base (size c) ∧ t.mem = mem
  post t t' := KeepRegs (invClob c) t t' ∧ Unch base W t.mem t'.mem ∧ t'.v .v29 = t.v .v29 ∧ R t.mem t'.mem
  pub _ _ := True

/-- A call of the function `name`, whose code `fn` changes only `invClob`'s
registers (none of them callee-saved) and the ranges `W`, preserves the ABI
vector lanes and `v29`, and gives `R`: as `fn` inline, keeping `x30` in `v29`. -/
theorem fnCall_ok {name : String} {fn : Prog isa} {s : State} {base : Addr}
    (hs : Scr s base (size c)) {W : List (Nat × Nat)} {R : Mem → Mem → Prop}
    (hfn : ∀ t, Scr t base (size c) → t.mem = s.mem → WP isa fn t fun t' =>
      KeepRegs (invClob c) t t' ∧ Unch base W t.mem t'.mem ∧ R t.mem t'.mem)
    (hpres : ∀ r ∈ preserved, r ∉ clob c.n ∨ r ∈ c.invKept)
    (hv : fn.allInstrs (fun i => (!vclobbers i .v29) && keepsV i) = true) (hnf : fn.noFrames = true) :
    WP isa (Cfg.invCall name fn) s fun s' => KeepRegs (powClob c.n) s s' ∧
      Unch base W s.mem s'.mem ∧ R s.mem s'.mem := by
  have checked : ∀ i ∈ instrs fn, (!vclobbers i .v29) = true ∧ keepsV i = true := by
    rw [Code.allInstrs_eq] at hv
    intro i hi
    exact Bool.and_eq_true_iff.mp (List.all_eq_true.mp hv i hi)
  have hnv : ∀ i ∈ instrs fn, vclobbers i .v29 = false := fun i hi => by
    simpa using (checked i hi).1
  have hkp : fn.allInstrs keepsV = true := by
    rw [Code.allInstrs_eq]
    exact List.all_eq_true.mpr fun i hi => (checked i hi).2
  rw [Cfg.invCall]
  refine WP.seq (WP.mono (keepLr_ok s) fun s₁ ⟨k₁, m₁, l₁⟩ => ?_)
  obtain hs₁ := hs.of_keepRegs k₁ (by decide)
  obtain hcov : Covers [⟨base, size c⟩] s₁.wr := Covers.one ⟨_, hs₁.wr, by
    have := hs.contains (d := 0) (n := size c) (by omega_arith) (size_pos c)
    simpa [off] using this⟩
  refine WP.seq (WP.callV (k := fnK c base s.mem W R)
    (fun t ⟨ht, hm⟩ => by
      obtain ⟨tr, t', he, K, U, Rr⟩ := hfn t ht hm
      exact ⟨tr, t', he, ⟨fun r hr => K.gpr r fun h => (List.mem_filter.mp h).elim fun h₁ h₂ =>
          (hpres r hr).elim (· h₁) (by simpa using h₂), K.sp, Exec.preservedV he hkp⟩, K, U, Exec.vec hnv he, Rr⟩)
    (rd := []) (wr := [⟨base, size c⟩]) ⟨⟨by
        rw [State.withRegions_gpr, State.callEntry_gpr _ (by decide), hs₁.x0], by simp,
        hs.nowrap, hs.enc⟩, by rw [State.withRegions_mem, State.callEntry_mem, m₁]⟩
      (Covers.right hcov) hcov ?_ hnf)
  intro s₂ r₂ w₂ p₂ _ _ _ _ ⟨K, U, V, Rr⟩
  simp only [State.withRegions_mem, State.callEntry_mem] at U Rr
  rw [m₁] at U Rr
  have V' : s₂.v .v29 = s₁.v .v29 := V
  refine WP.mono (Mont.lr_ok s₂) fun s₃ ⟨l₃, k₃⟩ => ?_
  refine ⟨⟨fun r hr => ?_, by rw [k₃.rd, r₂, k₁.rd], by rw [k₃.wr, w₂, k₁.wr], by rw [k₃.sp, p₂, k₁.sp]⟩,
    by rw [k₃.mem]; exact U, by rw [k₃.mem]; exact Rr⟩
  by_cases h30 : r = .x30
  · subst h30; rw [l₃, V', l₁]
  · simp only [powClob, List.mem_cons, not_or] at hr
    obtain h16 : Reg.x16 ∈ clob c.n := by simp [clob]
    obtain h17 : Reg.x17 ∈ clob c.n := by simp [clob]
    refine (k₃.gpr _ (by simpa using h30)).trans ((K.gpr r fun h => hr.2 (List.mem_filter.mp h).1).trans ?_)
    rw [State.withRegions_gpr, State.callEntry_gpr _ (by
      simp only [linkRegs, List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨fun e => hr.2 (e ▸ h16), fun e => hr.2 (e ▸ h17), h30⟩), k₁.gpr _ (by simp)]

end VG.Proof.Ecdsa.AArch64
