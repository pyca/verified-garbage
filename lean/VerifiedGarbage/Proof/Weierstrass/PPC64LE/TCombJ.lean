module

public import VerifiedGarbage.Impl.Weierstrass.PPC64LE.TCombJ
public import VerifiedGarbage.Proof.Weierstrass.PPC64LE.TComb
public import VerifiedGarbage.Proof.Weierstrass.Booth
public import VerifiedGarbage.Proof.Weierstrass.JacMadd
import VerifiedGarbage.Proof.Weierstrass.CombW
import VerifiedGarbage.Proof.Weierstrass.Env
import VerifiedGarbage.Proof.Weierstrass.CombDigitW
import VerifiedGarbage.Proof.Weierstrass.CombDigitTopW
import VerifiedGarbage.Proof.Framework.PPC64LE.Exec
import VerifiedGarbage.Proof.Mont.PPC64LE.Row
import VerifiedGarbage.Proof.Mont.PPC64LE.Step
import VerifiedGarbage.Proof.Weierstrass.PPC64LE.Pow
import VerifiedGarbage.Proof.Weierstrass.PPC64LE.Copy
import VerifiedGarbage.Proof.Weierstrass.PPC64LE.LadderP
import VerifiedGarbage.Proof.Framework.PPC64LE.Step
import VerifiedGarbage.Proof.Framework.Covers
import VerifiedGarbage.Proof.Framework.PPC64LE.RegUpd
import VerifiedGarbage.Proof.Framework.PPC64LE.Carry
import VerifiedGarbage.Proof.Framework.PPC64LE.Syms

/-!
# The Booth comb with Jacobian mixed additions, on PPC64LE: correctness

Masks for the comb `TCombCfg.combJ` (`Impl/Weierstrass/PPC64LE/TCombJ.lean`),
which the combs of `TCombS.lean` and `TCombSI.lean` use too: `zMask_ok` and
`nzOf_ok`, the masks of `R = O` and of a zero digit, and `selPt_ok'`, the
selection by them.
-/

@[expose] public section

namespace VG.Proof.Weierstrass.PPC64LE.TCombJ

open VG VG.PPC64LE VG.Impl.Weierstrass VG.Impl.Weierstrass.PPC64LE VG.Impl.Weierstrass.PPC64LE.Point
open VG.Proof.Mont VG.Proof.Mont.PPC64LE VG.Proof.Weierstrass VG.Proof.Weierstrass.PPC64LE
  VG.Proof.Weierstrass.PPC64LE.Point VG.Proof.Weierstrass.PPC64LE.Mont
open VG.Proof.Weierstrass.PPC64LE.TComb
open VG.Impl.Weierstrass.Point (elemBytes ownAt aAt b3At oAt pAt qAt)
open VG.Impl.Weierstrass.PPC64LE.Mont (own)
open Spec.Weierstrass

/-! ## The masks -/

/-- `subfc` from zero, then `subfe` of a register from itself: all ones
exactly for a nonzero `v`. -/
theorem nz_val {y : Nat} (hy : y < 2 ^ 64) (v : BitVec 64) :
    BitVec.ofNat 64 (y + (2 ^ 64 - 1 - y) + (decide (2 ^ 64 ≤ 0 + (2 ^ 64 - 1 - v.toNat) + 1)).toNat) =
      if v = 0 then 0 else BitVec.allOnes 64 := by
  have hv := v.isLt
  by_cases hz : v = 0
  · subst hz
    simp only [↓reduceIte]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat]
    have h0 : (0 : BitVec 64).toNat = 0 := rfl
    rw [h0, decide_eq_true (by omega_using [] : 2 ^ 64 ≤ 0 + (2 ^ 64 - 1 - 0) + 1)]
    simp only [Bool.toNat_true]
    omega_using [hy]
  · have hx : v.toNat ≠ 0 := fun h => hz (BitVec.eq_of_toNat_eq (by simpa using h))
    rw [decide_eq_false (by omega_using [hx] : ¬ 2 ^ 64 ≤ 0 + (2 ^ 64 - 1 - v.toNat) + 1)]
    simp only [hz, ↓reduceIte, Bool.toNat_false]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, BitVec.toNat_allOnes]
    omega_using [hy]

/-- `r10` all ones exactly when `r` is nonzero. -/
theorem nzOf_ok {s : State} {r : Reg} (h5 : r ≠ .r5) :
    WP isa (.block (TCombCfg.nzOf r)) s fun t =>
      t.gpr .r10 = (if s.gpr r = 0 then 0 else BitVec.allOnes 64) ∧ Kp [.r5, .r10] s t ∧ t.mem = s.mem := by
  unfold TCombCfg.nzOf
  refine wp_step (exec_li (by decide)) ?_
  refine wp_step exec_subc ?_
  refine wp_step exec_sube (WP.block_nil ?_)
  refine ⟨?_, ?_, rfl⟩
  · simp only [write_gpr, RegUpd.gpr_writeCarry, RegUpd.ca_writeCarry, ite_true, ite_false, h5]
    rw [show (0#64).toNat = 0 from rfl]
    exact nz_val (s.gpr .r10).isLt (s.gpr r)
  · exact ((Kp.write _ _ (by decide)).trans (Kp.writeCarry _ _ (by decide))).trans (Kp.writeCarry _ _ (by decide))

/-- The OR of words `1 … k` of `[z]` into `r4`, through `r5`: `r4` stays zero
exactly when it was and those words are. -/
theorem orWords_ok {s : State} {base : Addr} (hs : Ws s base 8192) (h3 : At s base .r3 0) {z : Nat}
    (hz4 : z % 4 = 0) : ∀ (k : Nat), z + 8 * (k + 1) ≤ 8192 →
    WP isa (.block ((List.range k).flatMap (fun i =>
      [.load .d .r5 wb (z + 8 * (i + 1)), .logic .or .r4 .r4 .r5]))) s fun t =>
      (t.gpr .r4 = 0 ↔ s.gpr .r4 = 0 ∧ ∀ i < k, word s.mem base (z + 8 * (i + 1)) = 0) ∧
        Kp [.r4, .r5] s t ∧ t.mem = s.mem
  | 0, _ => WP.block_nil ⟨by simp, Kp.refl _ _, rfl⟩
  | k + 1, hk => by
    rw [List.range_succ, List.flatMap_append, WP.block_append_iff]
    refine WP.mono (orWords_ok hs h3 hz4 k (by omega_using [hk])) fun s₁ ⟨e₁, k₁, m₁⟩ => ?_
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    refine wp_step (ld0_ok (k₁.ws hs) (k₁.at h3) (by decide) (by omega_using [hz4]) (by omega_using [hk])) ?_
    refine wp_step exec_logic (WP.block_nil ?_)
    refine ⟨?_, (k₁.trans (Kp.write _ _ (by decide))).trans (Kp.write _ _ (by decide)), m₁⟩
    obtain ev : ∀ x y : BitVec 64, (x ||| y = 0) = (x = 0 ∧ y = 0) := fun _ _ => propext BitVec.or_eq_zero_iff
    simp only [write_gpr, ite_true, reduceCtorEq, ite_false]
    rw [ev, e₁, m₁]
    constructor
    · rintro ⟨⟨h0, hi⟩, hl⟩
      exact ⟨h0, fun i hi' => if e : i < k then hi i e else by rw [show i = k by omega_using [hi', e]]; exact hl⟩
    · rintro ⟨h0, hi⟩
      exact ⟨⟨h0, fun i hi' => hi i (by omega_using [hi'])⟩, hi k (by omega_using [])⟩

/-- `r10` is the mask of `R`'s `Z` being nonzero. -/
theorem zMask_ok (K : TCombCfg) {s : State} {base : Addr} (hs : Ws s base 8192) (h3 : At s base .r3 0)
    (hn : 1 ≤ K.L.M.n) (hz4 : K.L.R.z % 4 = 0) (hz : K.L.R.z + 8 * K.L.M.n ≤ 8192) :
    WP isa (.block K.zMask) s fun t =>
      t.gpr .r10 = (if wordsVal s.mem base K.L.R.z K.L.M.n = 0 then 0 else BitVec.allOnes 64) ∧
        Kp [.r4, .r5, .r10] s t ∧ t.mem = s.mem := by
  unfold TCombCfg.zMask
  rw [List.append_assoc, List.singleton_append]
  refine wp_step (ld0_ok hs h3 (by decide) hz4 (by omega_using [hn, hz])) ?_
  rw [WP.block_append_iff]
  refine WP.mono (orWords_ok (hs.write _ _) (h3.write _) hz4 (K.L.M.n - 1) (by omega_using [hn, hz]))
    fun s₁ ⟨e₁, k₁, m₁⟩ => ?_
  refine WP.mono (nzOf_ok (r := .r4) (by decide)) fun s₂ ⟨e₂, k₂, m₂⟩ => ?_
  refine ⟨?_, ((Kp.write _ _ (by decide)).trans k₁ |>.mono (by decide)).trans (k₂.mono (by decide)),
    by rw [m₂, m₁]; rfl⟩
  rw [e₂]
  obtain iff : s₁.gpr .r4 = 0 ↔ wordsVal s.mem base K.L.R.z K.L.M.n = 0 := by
    simp only [write_gpr, ite_true, write_mem] at e₁
    rw [e₁]
    constructor
    · rintro ⟨h0, hi⟩
      refine wordsVal_zero_words fun i hi' => ?_
      cases i with
      | zero => simpa using h0
      | succ i => exact hi i (by omega_using [hi'])
    · intro h
      have := words_zero_of_wordsVal h
      exact ⟨by simpa using this 0 (by omega_using [hn]), fun i hi => this (i + 1) (by omega_using [hi])⟩
  by_cases e : wordsVal s.mem base K.L.R.z K.L.M.n = 0
  · simp only [iff.mpr e, e, ↓reduceIte]
  · simp only [mt iff.mp e, e, ↓reduceIte]

/-! ## The selections of a window -/

/-- `selPt_ok` (`Proof/Weierstrass/PPC64LE/Copy.lean`) for `o` that may be
`a` or `b`: each coordinate of `o` at or below the same coordinate of `a`
and `b`, or apart from it, and apart from their later ones. -/
theorem selPt_ok' {s : State} {base : Addr} {size : Nat} (hs : Ws s base size) (h3 : At s base .r3 0)
    (c : Bool) (hc : s.gpr .r10 = (if c then BitVec.allOnes 64 else 0)) {n : Nat} {o a b : Pt}
    (h4 : ∀ d ∈ [o.x, o.y, o.z, a.x, a.y, a.z, b.x, b.y, b.z], d % 4 = 0)
    (hin : ∀ d ∈ [o.x, o.y, o.z, a.x, a.y, a.z, b.x, b.y, b.z], d + 8 * n ≤ size)
    (hoo : (o.x + 8 * n ≤ o.y ∨ o.y + 8 * n ≤ o.x) ∧ (o.x + 8 * n ≤ o.z ∨ o.z + 8 * n ≤ o.x) ∧
      (o.y + 8 * n ≤ o.z ∨ o.z + 8 * n ≤ o.y))
    (same : (o.x ≤ a.x ∨ a.x + 8 * n ≤ o.x) ∧ (o.x ≤ b.x ∨ b.x + 8 * n ≤ o.x) ∧
      (o.y ≤ a.y ∨ a.y + 8 * n ≤ o.y) ∧ (o.y ≤ b.y ∨ b.y + 8 * n ≤ o.y) ∧
      (o.z ≤ a.z ∨ a.z + 8 * n ≤ o.z) ∧ (o.z ≤ b.z ∨ b.z + 8 * n ≤ o.z))
    (later : (∀ e ∈ [a.y, a.z, b.y, b.z], o.x + 8 * n ≤ e ∨ e + 8 * n ≤ o.x) ∧
      (∀ e ∈ [a.z, b.z], o.y + 8 * n ≤ e ∨ e + 8 * n ≤ o.y)) :
    WP isa (.block (selPt n o a b)) s fun s' =>
      wordsVal s'.mem base o.x n = (if c then wordsVal s.mem base b.x n else wordsVal s.mem base a.x n) ∧
      wordsVal s'.mem base o.y n = (if c then wordsVal s.mem base b.y n else wordsVal s.mem base a.y n) ∧
      wordsVal s'.mem base o.z n = (if c then wordsVal s.mem base b.z n else wordsVal s.mem base a.z n) ∧
      Kp [.r4, .r5] s s' ∧
      Outs base [(o.x, 8 * n), (o.y, 8 * n), (o.z, 8 * n)] s.mem s'.mem := by
  have hn := hs.nowrap
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hin h4 later
  obtain ⟨iox, ioy, ioz, iax, iay, iaz, ibx, iby, ibz⟩ := hin
  obtain ⟨⟨xay, xaz, xby, xbz⟩, ⟨yaz, ybz⟩⟩ := later
  obtain ⟨xax, xbx, yay, yby, zaz, zbz⟩ := same
  obtain ⟨xy, xz, yz⟩ := hoo
  obtain ⟨fox, foy, foz, fax, fay, faz, fbx, fby, fbz⟩ := h4
  rw [selPt, List.append_assoc, WP.block_append_iff]
  refine WP.mono (sel_ok c n hs h3 hc fox fax fbx (by omega_using [iox]) (by omega_using [iax])
    (by omega_using [ibx]) xax xbx) fun s₁ ⟨e₁, k₁, O₁⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (sel_ok c n (k₁.ws hs) (k₁.at h3) (by rw [k₁.g, hc]) foy fay fby (by omega_using [ioy])
    (by omega_using [iay]) (by omega_using [iby]) yay yby) fun s₂ ⟨e₂, k₂, O₂⟩ => ?_
  refine WP.mono (sel_ok c n (k₂.ws (k₁.ws hs)) (k₂.at (k₁.at h3)) (by rw [k₂.g, k₁.g, hc]) foz faz fbz
    (by omega_using [ioz]) (by omega_using [iaz]) (by omega_using [ibz]) zaz zbz) fun s₃ ⟨e₃, k₃, O₃⟩ => ?_
  refine ⟨?_, ?_, ?_, (k₁.trans k₂).trans k₃, ?_⟩
  · rw [O₃.wordsVal (d := o.x) (by omega_using [xz]) (by omega_using [iox, hn]),
      O₂.wordsVal (d := o.x) (by omega_using [xy]) (by omega_using [iox, hn]), e₁]
  · rw [O₃.wordsVal (d := o.y) (by omega_using [yz]) (by omega_using [ioy, hn]), e₂,
      O₁.wordsVal (d := b.y) (by omega_using [xby]) (by omega_using [iby, hn]),
      O₁.wordsVal (d := a.y) (by omega_using [xay]) (by omega_using [iay, hn])]
  · rw [e₃, O₂.wordsVal (d := b.z) (by omega_using [ybz]) (by omega_using [ibz, hn]),
      O₂.wordsVal (d := a.z) (by omega_using [yaz]) (by omega_using [iaz, hn]),
      O₁.wordsVal (d := b.z) (by omega_using [xbz]) (by omega_using [ibz, hn]),
      O₁.wordsVal (d := a.z) (by omega_using [xaz]) (by omega_using [iaz, hn])]
  · exact ((Outs.of_outside O₁ (by simp)).trans (Outs.of_outside O₂ (by simp))).trans
      (Outs.of_outside O₃ (by simp))

/-- The mask of `x ≠ 0`, as a `Bool`. -/
theorem nzMask_eq (x : Nat) :
    (if x = 0 then (0 : BitVec 64) else BitVec.allOnes 64) =
      if decide (x ≠ 0) then BitVec.allOnes 64 else 0 := by
  by_cases e : x = 0 <;> simp [e]

end VG.Proof.Weierstrass.PPC64LE.TCombJ
