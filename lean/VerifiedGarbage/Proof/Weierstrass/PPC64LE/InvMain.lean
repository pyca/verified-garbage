module

public import VerifiedGarbage.Proof.Weierstrass.PPC64LE.InvBatch
public import VerifiedGarbage.Proof.Weierstrass.PPC64LE.Pow
public import VerifiedGarbage.Proof.Weierstrass.InvToM
public import VerifiedGarbage.Proof.Framework.IsPrime
import VerifiedGarbage.Proof.Divstep.TcS
import VerifiedGarbage.Proof.Divstep.Iter
import VerifiedGarbage.Proof.Divstep.Batch
import VerifiedGarbage.Proof.Divstep.Tc
import VerifiedGarbage.Proof.Bignum.PPC64LE.Run
import VerifiedGarbage.Proof.Framework.PPC64LE.Exec
import VerifiedGarbage.Proof.Framework.PPC64LE.MovImm
import VerifiedGarbage.Proof.Framework.PPC64LE.CallOf
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Weierstrass.PPC64LE.Copy
import VerifiedGarbage.Proof.Mont.PPC64LE.Step
import VerifiedGarbage.Proof.Mont.PPC64LE.Row
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Inversion by divsteps on PPC64LE

The start (`init_ok`): `d = 1`, `(f, g, a, b) = (m, x, 0, 1)` and the count
of batches in `r31`; the batches (`loop_ok`, `InvBatch.lean`'s `batch_ok`);
the end (`finish_ok`): `a` into `[0, m)` and the constant `C` or `m - C` by
the sign of `f`; and with the product of the two, `[acc] = [base]^(m - 2)`
in Montgomery form, for a prime `m` (`inv_ok`), as a function of its own
(`call_ok`).
-/

@[expose] public section

namespace VG.Proof.Weierstrass.PPC64LE

open VG VG.PPC64LE VG.Impl.Weierstrass.PPC64LE VG.Impl.Weierstrass.PPC64LE.Inv VG.Proof.Mont.PPC64LE
open VG.Proof.Bignum.PPC64LE (Keep WP.keep)
open VG.Proof.Mont (word off Outside wordsVal writeW_outside word_writeW_self)
open VG.Proof.Weierstrass (Unch)

/-- `[o] = 0`, through `r4`. -/
theorem zeroAt_ok {s : State} {base : Addr} {size : Nat} (hs : Ws s base size) (h3 : At s base .r3 0) {o : Nat}
    (ho4 : o % 4 = 0) (ho : o + 8 ≤ size) :
    WP isa (.block (zeroAt o)) s fun u => u.mem = s.mem.writeW (off base o) (0 : BitVec 64) ∧ Kp [.r4] s u := by
  refine wp_step (exec_li (by decide)) ?_
  refine wp_step (std0_ok (hs.write _ _) (h3.write _) (by decide) ho4 ho) (WP.block_nil ?_)
  exact ⟨by simp only [write_mem, write_gpr, ite_true]; rfl, (Kp.write s _ (by decide)).trans (Kp.store _ _ _)⟩

/-- `k` zero words from `[o]`. -/
theorem zeros_ok {size : Nat} : ∀ (k : Nat) {s : State} {base : Addr} {o : Nat},
    Ws s base size → At s base .r3 0 → o % 4 = 0 → o + 8 * k ≤ size →
    WP isa (.block (zeros k o)) s fun u =>
      wordsVal u.mem base o k = 0 ∧ Kp [.r4] s u ∧ Outside base o (8 * k) s.mem u.mem
  | 0, _, _, _, _, _, _, _ => WP.block_nil ⟨rfl, Kp.refl _ _, Outside.refl _ _ _ _⟩
  | k + 1, s, base, o, hs, h3, ho4, ho => by
    have hn := hs.nowrap
    rw [zeros]
    refine wp_append (WP.mono (zeroAt_ok hs h3 ho4 (by omega_arith)) fun s₁ ⟨m₁, K₁⟩ => ?_)
    have O₁ : Outside base o 8 s.mem s₁.mem := by rw [m₁]; exact writeW_outside _ _ _ (by omega_arith)
    refine WP.mono (zeros_ok k (K₁.ws hs) (K₁.at h3) (o := o + 8) (by omega_arith) (by omega_arith))
      fun s₂ ⟨e₂, K₂, O₂⟩ => ⟨?_, K₁.trans K₂,
        (O₁.mono (Nat.le_refl _) (by omega_arith)).trans (O₂.mono (by omega_arith) (by omega_arith))⟩
    rw [wordsVal, O₂.word (by omega_arith) (by omega_arith), e₂, m₁, word_writeW_self]
    rfl

/-- The start's head: `E = ~1` (`d = 1`) and the count `r31 = B`. -/
theorem initHead_ok {s : State} {base : Addr} {size : Nat} (hs : Ws s base size) (h3 : At s base .r3 0)
    {e B : Nat} (he4 : e % 4 = 0) (he : e + 8 ≤ size) (hB : B < 2 ^ 15) :
    WP isa (.block [.li .r4 0, .subi .r4 .r4 2, .store .d .r4 wb e, .li .r31 B]) s fun u =>
      u.mem = s.mem.writeW (off base e) (~~~BitVec.ofInt 64 1) ∧ u.gpr .r31 = BitVec.ofNat 64 B ∧
        Kp [.r4, .r31] s u := by
  refine wp_step (exec_li (by decide)) ?_
  refine wp_step (exec_subi (by decide) (by decide)) ?_
  refine wp_step (std0_ok ((hs.write _ _).write _ _) ((h3.write _).write _) (by decide) he4 he) ?_
  refine wp_step (exec_li hB) (WP.block_nil ⟨?_, ?_, ?_⟩)
  · simp only [write_mem, write_gpr, ite_true]; rfl
  · simp only [write_gpr, ite_true]
  · exact (((Kp.write s _ (by decide)).trans (Kp.write _ _ (by decide))).trans (Kp.store _ _ _)).trans
      (Kp.write _ _ (by decide))

/-- What the inversion writes but its product: the table and its own working space. -/
abbrev invTW (P : InvCfg) : List (Nat × Nat) := [(P.tbl, 48 * P.L), (P.wk, 8 * (P.M.n + 7))]

/-- The start: `d = 1`, `(f, g, a, b) = (m, x, 0, 1)` and the count `r31 = B`. -/
theorem init_ok {P : InvCfg} {base : Addr} {size m : Nat} (hL : InvLay P size) {s : State} (hs : Ws s base size)
    (h3 : s.gpr .r3 = off base 0) (hM : Proof.Mont.ModOkW P.M size m s.mem base) (hB : P.B < 2 ^ 15) :
    WP isa (.block P.init) s fun t =>
      (IInv P base ⟨1, m, wordsVal s.mem base P.base P.M.n, 0, 1⟩ t ∧ t.gpr .r31 = BitVec.ofNat 64 P.B ∧
        Unch base (invTW P) s.mem t.mem) ∧ Keep [.r4, .r31] s t := by
  have hsm := hs.small
  have hn := hs.nowrap
  obtain ⟨eL, eF, eG, eA, eB, eNF, eNG, eT, eM, eE⟩ := slots P
  have n2 := hL.n2; have htbl := hL.tbl; have hwk := hL.wk; have t4 := hL.tbl4; have w4 := hL.wk4
  have tw := hL.tbl_wk; have mt := hL.mo_tbl; have mw := hL.mo_wk; have m4 := hL.mo4; have hmo := hL.mo
  have bt := hL.base_tbl; have bw := hL.base_wk; have b4 := hL.base4; have hbs := hL.base
  have hm : wordsVal s.mem base P.M.mo P.M.n = m := hM.val
  rw [InvCfg.init]
  simp only [List.append_assoc]
  refine wp_append (WP.mono (initHead_ok hs h3 (e := P.sE) (B := P.B) (by slot_omega) (by slot_omega) hB)
    fun s₁ ⟨m₁, c₁, K₁⟩ => ?_)
  obtain U₁ : Unch base [(P.sE, 8)] s.mem s₁.mem := by rw [m₁]; exact (writeW_outside _ _ _ (by omega)).unch
  refine wp_append (WP.mono (copy_ok P.M.n (K₁.ws hs) (K₁.at h3) (o := P.sF) (a := P.M.mo) (by slot_omega)
    (by slot_omega) (by slot_omega) (by slot_omega) (by slot_omega)) fun s₂ ⟨e₂, K₂, O₂⟩ => ?_)
  refine wp_append (WP.mono (zeroAt_ok (K₂.ws (K₁.ws hs)) (K₂.at (K₁.at h3)) (o := P.sF + 8 * P.M.n)
    (by slot_omega) (by slot_omega)) fun s₃ ⟨m₃, K₃⟩ => ?_)
  obtain O₃ : Outside base (P.sF + 8 * P.M.n) 8 s₂.mem s₃.mem := by rw [m₃]; exact writeW_outside _ _ _ (by omega)
  obtain hs₃ : Ws s₃ base size := K₃.ws (K₂.ws (K₁.ws hs))
  obtain h3₃ : At s₃ base .r3 0 := K₃.at (K₂.at (K₁.at h3))
  refine wp_append (WP.mono (copy_ok P.M.n hs₃ h3₃ (o := P.sG) (a := P.base) (by slot_omega)
    (by slot_omega) (by slot_omega) (by slot_omega) (by slot_omega)) fun s₄ ⟨e₄, K₄, O₄⟩ => ?_)
  refine wp_append (WP.mono (zeroAt_ok (K₄.ws hs₃) (K₄.at h3₃) (o := P.sG + 8 * P.M.n)
    (by slot_omega) (by slot_omega)) fun s₅ ⟨m₅, K₅⟩ => ?_)
  obtain O₅ : Outside base (P.sG + 8 * P.M.n) 8 s₄.mem s₅.mem := by rw [m₅]; exact writeW_outside _ _ _ (by omega)
  obtain hs₅ : Ws s₅ base size := K₅.ws (K₄.ws hs₃)
  obtain h3₅ : At s₅ base .r3 0 := K₅.at (K₄.at h3₃)
  refine wp_append (WP.mono (zeros_ok P.L hs₅ h3₅ (o := P.sA) (by slot_omega) (by slot_omega))
    fun s₆ ⟨e₆, K₆, O₆⟩ => ?_)
  refine wp_append (WP.mono (zeros_ok P.L (K₆.ws hs₅) (K₆.at h3₅) (o := P.sB) (by slot_omega) (by slot_omega))
    fun s₇ ⟨e₇, K₇, O₇⟩ => ?_)
  obtain hs₇ : Ws s₇ base size := K₇.ws (K₆.ws hs₅)
  obtain h3₇ : At s₇ base .r3 0 := K₇.at (K₆.at h3₅)
  refine wp_step (exec_li (by decide)) ?_
  refine wp_step (std0_ok (hs₇.write _ _) (h3₇.write _) (by decide) (by slot_omega) (by slot_omega)) (WP.block_nil ?_)
  obtain K₈ : Kp [.r4] s₇ { s₇.write .r4 (BitVec.ofNat 64 1) with
      mem := (s₇.write .r4 (BitVec.ofNat 64 1)).mem.writeW (off base P.sB)
        ((s₇.write .r4 (BitVec.ofNat 64 1)).gpr .r4) } := (Kp.write s₇ _ (by decide)).trans (Kp.store _ _ _)
  obtain m₈ : ({ s₇.write .r4 (BitVec.ofNat 64 1) with
      mem := (s₇.write .r4 (BitVec.ofNat 64 1)).mem.writeW (off base P.sB)
        ((s₇.write .r4 (BitVec.ofNat 64 1)).gpr .r4) } : State).mem =
      s₇.mem.writeW (off base P.sB) (BitVec.ofNat 64 1) := by
    simp only [write_mem, write_gpr, ite_true]
  generalize { s₇.write .r4 (BitVec.ofNat 64 1) with
      mem := (s₇.write .r4 (BitVec.ofNat 64 1)).mem.writeW (off base P.sB)
        ((s₇.write .r4 (BitVec.ofNat 64 1)).gpr .r4) } = t at K₈ m₈ ⊢
  have mt₈ : t.mem = s₇.mem.writeW (off base P.sB) (BitVec.ofNat 64 1) := m₈
  obtain O₈ : Outside base P.sB 8 s₇.mem t.mem := by rw [mt₈]; exact writeW_outside _ _ _ (by omega)
  -- The frame.
  obtain U₁₈ : Unch base [(P.sF, 8 * P.M.n), (P.sF + 8 * P.M.n, 8), (P.sG, 8 * P.M.n), (P.sG + 8 * P.M.n, 8),
      (P.sA, 8 * P.L), (P.sB, 8 * P.L), (P.sB, 8)] s₁.mem t.mem := by
    have := (((((O₂.unch.trans O₃.unch).trans O₄.unch).trans O₅.unch).trans O₆.unch).trans O₇.unch).trans O₈.unch
    simpa only [List.cons_append, List.nil_append] using this
  obtain U₃ : Unch base [(P.sG, 8 * P.M.n), (P.sG + 8 * P.M.n, 8), (P.sA, 8 * P.L), (P.sB, 8 * P.L), (P.sB, 8)]
      s₃.mem t.mem := by
    have := ((((O₄.unch.trans O₅.unch).trans O₆.unch).trans O₇.unch).trans O₈.unch)
    simpa only [List.cons_append, List.nil_append] using this
  obtain U₅ : Unch base [(P.sA, 8 * P.L), (P.sB, 8 * P.L), (P.sB, 8)] s₅.mem t.mem := by
    have := ((O₆.unch.trans O₇.unch).trans O₈.unch)
    simpa only [List.cons_append, List.nil_append] using this
  obtain U₀₃ : Unch base [(P.sE, 8), (P.sF, 8 * P.M.n), (P.sF + 8 * P.M.n, 8)] s.mem s₃.mem := by
    have := (U₁.trans O₂.unch).trans O₃.unch
    simpa only [List.cons_append, List.nil_append] using this
  have fE : word t.mem base P.sE = ~~~BitVec.ofInt 64 1 := by
    rw [U₁₈.word (d := P.sE) (by cover_omega) (by slot_omega), m₁, word_writeW_self]
  have fF : wordsVal t.mem base P.sF P.L = m := by
    rw [U₃.wordsVal (d := P.sF) (k := P.L) (by cover_omega) (by slot_omega), eL, Proof.Mont.wordsVal_succ_top,
      O₃.wordsVal (d := P.sF) (k := P.M.n) (by slot_omega) (by slot_omega), m₃, word_writeW_self, e₂,
      U₁.wordsVal (d := P.M.mo) (k := P.M.n) (by cover_omega) (by slot_omega), hm]
    simp
  have fG : wordsVal t.mem base P.sG P.L = wordsVal s.mem base P.base P.M.n := by
    rw [U₅.wordsVal (d := P.sG) (k := P.L) (by cover_omega) (by slot_omega), eL, Proof.Mont.wordsVal_succ_top,
      O₅.wordsVal (d := P.sG) (k := P.M.n) (by slot_omega) (by slot_omega), m₅, word_writeW_self, e₄,
      U₀₃.wordsVal (d := P.base) (k := P.M.n) (by cover_omega) (by slot_omega)]
    simp
  have fA : wordsVal t.mem base P.sA P.L = 0 := by
    rw [O₈.wordsVal (d := P.sA) (k := P.L) (by slot_omega) (by slot_omega),
      O₇.wordsVal (d := P.sA) (k := P.L) (by slot_omega) (by slot_omega), e₆]
  have z : wordsVal s₇.mem base (P.sB + 8) P.M.n = 0 := by
    rw [eL, wordsVal] at e₇; omega
  have fB : wordsVal t.mem base P.sB P.L = 1 := by
    rw [eL, wordsVal, mt₈, word_writeW_self,
      (writeW_outside s₇.mem base (d := P.sB) (BitVec.ofNat 64 1) (by omega)).wordsVal (d := P.sB + 8)
        (k := P.M.n) (by omega) (by slot_omega), z]
    rfl
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, Unch.cover (U₁.trans U₁₈) (by cover_omega)⟩, ?_⟩
  · rw [fE]
  · rw [fF]
  · rw [fG]
  · rw [fA]; simp
  · rw [fB]; rfl
  · rw [K₈.gpr _ (by decide), K₇.gpr _ (by decide), K₆.gpr _ (by decide), K₅.gpr _ (by decide),
      K₄.gpr _ (by decide), K₃.gpr _ (by decide), K₂.gpr _ (by decide), c₁]
  · obtain k := K₁.trans (K₂.mono (by decide))
    obtain k := k.trans (K₃.mono (by decide))
    obtain k := k.trans (K₄.mono (by decide))
    obtain k := k.trans (K₅.mono (by decide))
    obtain k := k.trans (K₆.mono (by decide))
    obtain k := k.trans (K₇.mono (by decide))
    exact (k.trans (K₈.mono (by decide))).keep

/-- The batches, counted down in `r31`, from `invRunS 0` to `invRunS B`. -/
theorem loop_ok {P : InvCfg} {base : Addr} {size m : Nat} (hL : InvLay P size) {s : State} (hs : Ws s base size)
    (h3 : s.gpr .r3 = off base 0) (hM : Proof.Mont.ModOkW P.M size m s.mem base) {X : Nat} (hX : X < m)
    (hm2 : m % 2 = 1) (hm1 : 1 < m) (hB1 : 1 ≤ P.B) (hB : P.B < 2 ^ 15)
    (hI : IInv P base (Divstep.invRunS 59 m P.M.minv.toNat X 0) s) (hc : s.gpr .r31 = BitVec.ofNat 64 P.B) :
    WP isa (.loop P.batch more) s fun t =>
      (IInv P base (Divstep.invRunS 59 m P.M.minv.toNat X P.B) t ∧ Unch base (invTW P) s.mem t.mem) ∧
        Keep batchRegs s t := by
  have hn := hs.nowrap
  obtain ⟨eL, eF, eG, eA, eB, eNF, eNG, eT, eM, eE⟩ := slots P
  have n2 := hL.n2; have htbl := hL.tbl; have hwk := hL.wk
  have tw := hL.tbl_wk; have mt := hL.mo_tbl; have mw := hL.mo_wk; have hmo := hL.mo
  obtain hmi : ((m : Int) * (P.M.minv.toNat : Int) + 1) % 2 ^ 64 = 0 := by exact_mod_cast hM.inv
  refine countLoop_ok (n := P.B)
    (Inv := fun j t => IInv P base (Divstep.invRunS 59 m P.M.minv.toNat X (P.B - j)) t ∧
      t.gpr .r31 = BitVec.ofNat 64 j ∧ Ws t base size ∧ t.gpr .r3 = off base 0 ∧
      Proof.Mont.ModOkW P.M size m t.mem base ∧ Keep batchRegs s t ∧ Unch base (invTW P) s.mem t.mem)
    (fun _ _ h => h.2.1) (fun j t hj1 hjB ⟨It, ct, St, a3, Mt, Kt, Ut⟩ => ?_)
    (fun t ⟨It, _, _, _, _, Kt, Ut⟩ => ⟨⟨by simpa using It, Ut⟩, Kt⟩) hB1 (by omega)
    ⟨by rw [Nat.sub_self]; exact hI, hc, hs, h3, hM, Keep.refl _ _, Unch.refl _ _ _⟩
  obtain ⟨bd, bf1, bf, bg, -, -, -, -⟩ := Divstep.invRun_bounds (N := 59) (by decide) (p := m)
    (m := P.M.minv.toNat) (x := X) (by exact_mod_cast hm2) (by exact_mod_cast hm1) hmi (by omega)
    (by exact_mod_cast hX) (P.B - j)
  obtain ⟨rd, rf, rg, -, -⟩ := Divstep.invRunS_rel (N := 59) (x := (X : Int)) (by exact_mod_cast hm2)
    (by omega) hmi (P.B - j)
  obtain ⟨ba0, ba1, bb0, bb1⟩ := Divstep.invRunS_range (N := 59) (x := (X : Int)) (by decide)
    (by exact_mod_cast hm1) hmi (P.B - j)
  rw [← rd] at bd
  rw [← rf] at bf1 bf
  rw [← rg] at bg
  refine WP.mono (batch_ok hL St a3 Mt It (by
      have : (59 * (P.B - j) : Nat) ≤ 59 * 2 ^ 15 := Nat.mul_le_mul_left _ (by omega)
      obtain h2 : ((59 * (P.B - j) : Nat) : Int) ≤ 59 * 2 ^ 15 := by exact_mod_cast this
      omega) bf1 bf bg (abs_le.mpr ⟨by omega, ba1.le⟩) (abs_le.mpr ⟨by omega, bb1.le⟩)
    hj1 (by omega) ct)
    fun u ⟨⟨Iu, cu, Uu⟩, Ku⟩ => ⟨?_, cu, Ku.kp.ws St, by rw [Ku.gpr _ (by decide), a3], ?_, Kt.trans' Ku,
      Unch.cover (Ut.trans Uu) (by cover_omega)⟩
  · rw [show P.B - (j - 1) = P.B - j + 1 by omega]; exact Iu
  · exact Mt.unch Uu (by cover_omega) hn

/-- A word of the constant `c` or `c'` to `[d]`, by the mask `r6`. -/
theorem selRow_ok {s : State} {base : Addr} {size : Nat} (hs : Ws s base size) (h3 : s.gpr .r3 = off base 0)
    (hm : VG.Proof.Weierstrass.IsMask (s.gpr .r6)) (c c' : BitVec 64) {d : Nat} (hd4 : d % 4 = 0) (hd : d + 8 ≤ size) :
    WP isa (.block (imm64 .r4 c ++ imm64 .r5 c' ++ [.logic .xor .r5 .r5 .r4, .logic .and .r5 .r5 .r6,
      .logic .xor .r4 .r4 .r5, .store .d .r4 wb d])) s fun u =>
      u.mem = s.mem.writeW (off base d) (if s.gpr .r6 = BitVec.allOnes 64 then c' else c) ∧ Keep [.r4, .r5] s u := by
  refine WP.keep [.r4, .r5] ?_ rfl
  wsrun [imm64, stw (base := base) (size := size), hs, h3, hd4, hd, exec_lis, exec_ori, exec_oris, movImm64_eq]
  rw [VG.Proof.Weierstrass.sel_eq hm]

/-- Words `0 … j - 1` of the constant `C` or `Cn`, by the mask `r6`. -/
theorem selRows_ok {P : InvCfg} {s : State} {base : Addr} {size : Nat} (hs : Ws s base size)
    (h3 : s.gpr .r3 = off base 0) (hm : VG.Proof.Weierstrass.IsMask (s.gpr .r6)) (hC4 : P.sC % 4 = 0) :
    ∀ j, P.sC + 8 * j ≤ size → WP isa (.block ((List.range j).flatMap fun i =>
      imm64 .r4 (BitVec.ofNat 64 (P.C >>> (64 * i))) ++ imm64 .r5 (BitVec.ofNat 64 (P.Cn >>> (64 * i))) ++
      [.logic .xor .r5 .r5 .r4, .logic .and .r5 .r5 .r6, .logic .xor .r4 .r4 .r5, .store .d .r4 wb (P.sC + 8 * i)]))
      s fun t =>
        (wordsVal t.mem base P.sC j = (if s.gpr .r6 = BitVec.allOnes 64 then P.Cn else P.C) % 2 ^ (64 * j) ∧
          Outside base P.sC (8 * j) s.mem t.mem) ∧ Keep [.r4, .r5] s t
  | 0, _ => WP.block_nil ⟨⟨by simp only [wordsVal, Nat.mul_zero, Nat.pow_zero, Nat.mod_one],
      Outside.refl _ _ _ _⟩, Keep.refl _ _⟩
  | j + 1, hj => by
    have hn := hs.nowrap
    have hsm := hs.small
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, WP.block_append_iff]
    refine WP.mono (selRows_ok hs h3 hm hC4 j (by omega)) fun s₁ ⟨⟨e₁, O₁⟩, k₁⟩ => ?_
    have m₁ : s₁.gpr .r6 = s.gpr .r6 := k₁.gpr _ (by decide)
    refine WP.mono (selRow_ok (k₁.kp.ws hs) (by rw [k₁.gpr _ (by decide), h3]) (by rw [m₁]; exact hm) _ _
      (d := P.sC + 8 * j) (by omega) (by omega)) fun t ⟨mt, kt⟩ => ?_
    have Ot : Outside base (P.sC + 8 * j) 8 s₁.mem t.mem := by rw [mt]; exact writeW_outside _ _ _ (by omega)
    refine ⟨⟨?_, (O₁.mono (Nat.le_refl _) (by omega)).trans (Ot.mono (by omega) (by omega))⟩, k₁.trans' kt⟩
    rw [Proof.Mont.wordsVal_succ_top, Ot.wordsVal (by omega) (by omega), e₁, mt, word_writeW_self, m₁,
      Proof.Mont.pow64_succ, Nat.mul_comm (2 ^ 64), Nat.mod_mul]
    split <;> rw [VG.Proof.Weierstrass.const_word]

/-- `r6` the mask of the sign of `[d]`. -/
theorem signMask_ok {s : State} {base : Addr} {size : Nat} (hs : Ws s base size) (h3 : s.gpr .r3 = off base 0)
    {d : Nat} (hd4 : d % 4 = 0) (hd : d + 8 ≤ size) :
    WP isa (.block ([.load .d .r4 wb d] ++ maskOf .r6 .r4 .r5)) s fun u =>
      (u.gpr .r6 = smask (word s.mem base d) ∧ u.mem = s.mem) ∧ Keep [.r4, .r5, .r6] s u := by
  refine WP.keep [.r4, .r5, .r6] ?_ rfl
  wsrun [maskOf, ldw (base := base) (size := size), hs, h3, hd4, hd]
  rfl

/-- The top word of a number of `n + 1` words congruent to `±1`. -/
theorem top_pm1 {m : Mem} {base : Addr} {d n : Nat} (hn : 1 ≤ n) {f : Int}
    (hF : (wordsVal m base d (n + 1) : Int) % ((2 ^ (64 * (n + 1)) : Nat) : Int) =
      f % ((2 ^ (64 * (n + 1)) : Nat) : Int)) :
    (f = 1 → smask (word m base (d + 8 * n)) ≠ BitVec.allOnes 64) ∧
      (f = -1 → smask (word m base (d + 8 * n)) = BitVec.allOnes 64) := by
  have hlt := Proof.Mont.wordsVal_lt m base d (n + 1)
  have ht := VG.Proof.Weierstrass.top_word m base d n
  have hp : (2 : Nat) ^ (64 * (n + 1)) = 2 ^ (64 * n) * 2 ^ 64 := by rw [Nat.mul_succ, Nat.pow_add]
  have h1n : 1 < 2 ^ (64 * n) := Nat.one_lt_two_pow (by omega)
  generalize hA : 2 ^ (64 * n) = A at hp h1n ht
  generalize hM : 2 ^ (64 * (n + 1)) = M at hp hlt hF
  generalize hW : wordsVal m base d (n + 1) = W at hlt hF ht
  have hM2 : 2 ≤ M := by rw [hp]; have : 1 ≤ 2 ^ 64 := Nat.one_le_two_pow; nlinarith
  have hWi : (W : Int) % (M : Int) = W := Int.emod_eq_of_lt (by omega) (by exact_mod_cast hlt)
  rw [hWi] at hF
  refine ⟨fun h1 => ?_, fun h1 => ?_⟩
  · subst h1
    have hv : W = 1 := by
      rw [Int.emod_eq_of_lt (by decide) (by omega)] at hF; omega
    intro he
    have := smask_toNat (word m base (d + 8 * n))
    rw [he, BitVec.toNat_allOnes, VG.Proof.Weierstrass.sgnW, ht, hv, Nat.div_eq_of_lt h1n] at this
    simp at this
  · subst h1
    have hneg : (-1 : Int) % (M : Int) = (M : Int) - 1 := by
      rw [show (-1 : Int) % M = (-1 + M * 1) % M from (Int.add_mul_emod_self_left _ _ _).symm,
        Int.emod_eq_of_lt (by omega) (by omega)]
      omega
    have hv : W = A * (2 ^ 64 - 1) + (A - 1) := by
      rw [hneg, hp] at hF
      have : (1 : Nat) ≤ A * 2 ^ 64 := by nlinarith
      omega
    have htop : (word m base (d + 8 * n)).toNat = 2 ^ 64 - 1 := by
      rw [ht, hv, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega)]; rfl
    apply BitVec.eq_of_toNat_eq
    rw [smask_toNat, BitVec.toNat_allOnes, VG.Proof.Weierstrass.sgnW, htop]
    rfl

/-- The end but its product: `a` into `[0, m)`, and `[C] = C` or `Cn` by the sign of `f` (`±1`). -/
theorem finishHead_ok {P : InvCfg} {base : Addr} {size m : Nat} (hL : InvLay P size) {s : State}
    (hs : Ws s base size) (h3 : s.gpr .r3 = off base 0) (hM : Proof.Mont.ModOkW P.M size m s.mem base)
    {I : Divstep.IState} (hI : IInv P base I s) (ha0 : -(m : Int) < I.a) (ha1 : I.a < 2 * m)
    (hC : P.C < m) (hCn : P.Cn < m) :
    WP isa (.block P.finishHead) s fun t =>
      ((wordsVal t.mem base P.sA P.M.n : Int) = Divstep.norm m I.a ∧
        (I.f = 1 → wordsVal t.mem base P.sC P.M.n = P.C) ∧ (I.f = -1 → wordsVal t.mem base P.sC P.M.n = P.Cn) ∧
        wordsVal t.mem base P.sC P.M.n < m ∧ Unch base [(P.tbl, 48 * P.L)] s.mem t.mem) ∧
        Keep [.r4, .r5, .r8, .r12, .r6] s t := by
  have hsm := hs.small
  have hn := hs.nowrap
  obtain ⟨eL, eF, eG, eA, eB, eNF, eNG, eT, eM, eE⟩ := slots P
  have n2 := hL.n2; have htbl := hL.tbl; have hwk := hL.wk; have t4 := hL.tbl4; have w4 := hL.wk4
  have tw := hL.tbl_wk; have mt := hL.mo_tbl; have mw := hL.mo_wk; have m4 := hL.mo4; have hmo := hL.mo
  have hsC : P.sC = P.sNF := rfl
  have eC : P.sC = P.tbl + 32 * P.M.n + 32 := by rw [hsC, eNF]
  obtain hmP : m < 2 ^ (64 * P.M.n) := hM.val ▸ Proof.Mont.wordsVal_lt _ _ _ _
  rw [InvCfg.finishHead, show ∀ (a b c d : List Instr), a ++ b ++ c ++ d = a ++ ((b ++ c) ++ d)
    from fun _ _ _ _ => by simp only [List.append_assoc], WP.block_append_iff]
  refine WP.mono (normC_ok hs h3 hM (x := P.sA) (by slot_omega) m4 (by slot_omega) (by slot_omega) ha0 ha1
    (by rw [← eL]; exact hI.a)) fun s₁ ⟨⟨e₁, O₁⟩, k₁⟩ => ?_
  have hs₁ : Ws s₁ base size := k₁.kp.ws hs
  have h3₁ : s₁.gpr .r3 = off base 0 := by rw [k₁.gpr _ (by decide), h3]
  rw [WP.block_append_iff]
  refine WP.mono (signMask_ok hs₁ h3₁ (d := P.sF + 8 * P.M.n) (by slot_omega) (by slot_omega))
    fun s₂ ⟨⟨g₂, m₂⟩, k₂⟩ => ?_
  have hs₂ : Ws s₂ base size := k₂.kp.ws hs₁
  have h3₂ : s₂.gpr .r3 = off base 0 := by rw [k₂.gpr _ (by decide), h3₁]
  refine WP.mono (selRows_ok (P := P) hs₂ h3₂ (by rw [g₂]; exact smask_isMask _) (by slot_omega) P.M.n
    (by slot_omega)) fun t ⟨⟨e₃, O₃⟩, k₃⟩ => ?_
  have hF : (wordsVal s₁.mem base P.sF (P.M.n + 1) : Int) % ((2 ^ (64 * (P.M.n + 1)) : Nat) : Int) =
      I.f % ((2 ^ (64 * (P.M.n + 1)) : Nat) : Int) := by
    rw [O₁.wordsVal (by slot_omega) (by slot_omega), ← eL]; exact hI.f
  obtain ⟨p1, m1⟩ := top_pm1 (by omega) hF
  have hCs : (if s₂.gpr .r6 = BitVec.allOnes 64 then P.Cn else P.C) < m := by split <;> assumption
  have e₃' : wordsVal t.mem base P.sC P.M.n = if s₂.gpr .r6 = BitVec.allOnes 64 then P.Cn else P.C := by
    rw [e₃, Nat.mod_eq_of_lt (by omega)]
  refine ⟨⟨?_, fun h => ?_, fun h => ?_, by rw [e₃']; exact hCs, ?_⟩, ?_⟩
  · rw [O₃.wordsVal (by slot_omega) (by slot_omega), m₂]; exact e₁
  · simp only [e₃', g₂, p1 h, ↓reduceIte]
  · simp only [e₃', g₂, m1 h, ↓reduceIte]
  · have O₃' : Outside base P.sC (8 * P.M.n) s₁.mem t.mem := m₂ ▸ O₃
    exact Unch.cover (O₁.unch.trans O₃'.unch) (by cover_omega)
  · exact ((k₁.mono (by decide)).trans' (k₂.mono (by decide))).trans' (k₃.mono (by decide))

/-- The inversion is the modulus's: batches enough for its divsteps to end
(`Divstep.divsteps_modulus`), counts the loop can take, and the constants
`C = 2^(5 B) R³ mod m` and `Cn = m - C`. -/
structure InvOk (P : InvCfg) (m : Nat) : Prop where
  B1 : 1 ≤ P.B
  B15 : P.B < 2 ^ 15
  C : P.C = 2 ^ (5 * P.B) * (2 ^ (64 * P.M.n)) ^ 3 % m
  Cpos : 0 < P.C
  Cn : P.Cn = m - P.C
  bound : (P.M.n ≤ 4 ∧ 590 ≤ 59 * P.B) ∨ (P.M.n ≤ 5 ∧ 738 ≤ 59 * P.B) ∨ (P.M.n ≤ 6 ∧ 885 ≤ 59 * P.B) ∨
    (P.M.n ≤ 8 ∧ 1180 ≤ 59 * P.B) ∨ (m.log2 < 521 ∧ 1201 ≤ 59 * P.B)

/-- `InvOk` for `InvCfg.ofMod`: its constant nonzero, and its batches for the modulus's words. -/
theorem InvOk.ofMod {M : Impl.Mont.Mod} {acc base tbl wk m : Nat} (hC : 0 < (InvCfg.ofMod M acc base tbl wk m).C)
    (hm : M.n ≤ 8 ∨ m.log2 < 521) : InvOk (InvCfg.ofMod M acc base tbl wk m) m := by
  obtain hB : (M.n ≤ 4 ∧ (InvCfg.ofMod M acc base tbl wk m).B = 10) ∨
      (M.n ≤ 5 ∧ (InvCfg.ofMod M acc base tbl wk m).B = 13) ∨
      (M.n ≤ 6 ∧ (InvCfg.ofMod M acc base tbl wk m).B = 15) ∨
      (M.n ≤ 8 ∧ (InvCfg.ofMod M acc base tbl wk m).B = 20) ∨
      (8 < M.n ∧ (InvCfg.ofMod M acc base tbl wk m).B = 21) := by
    simp only [InvCfg.ofMod]; (repeat' split) <;> omega
  refine ⟨by omega, by omega, rfl, hC, rfl, ?_⟩
  show (M.n ≤ 4 ∧ _) ∨ (M.n ≤ 5 ∧ _) ∨ (M.n ≤ 6 ∧ _) ∨ (M.n ≤ 8 ∧ _) ∨ (_ ∧ _)
  rcases hB with ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ <;> rw [e]
  · exact .inl ⟨h, by decide⟩
  · exact .inr (.inl ⟨h, by decide⟩)
  · exact .inr (.inr (.inl ⟨h, by decide⟩))
  · exact .inr (.inr (.inr (.inl ⟨h, by decide⟩)))
  · exact .inr (.inr (.inr (.inr ⟨hm.resolve_left (Nat.not_le.2 h), by decide⟩)))

/-- What the inversion writes: the result, the table, its own working space
and the functions'. -/
def invW (P : InvCfg) : List (Nat × Nat) :=
  [(P.acc, 8 * P.M.n), (P.tbl, 48 * P.L), (P.wk, 8 * (P.M.n + 7)), (Impl.Weierstrass.PPC64LE.Mont.own P.M.n, 64 * P.M.n)]

/-- `[acc] = [base]^(m - 2)` in Montgomery form, for a prime `m > 2`. -/
theorem invPow_ok {P : InvCfg} {S : Impl.Weierstrass.Mont.Modulus} {m : Nat} [NeZero m] (hpr : IsPrime m)
    (hT : InvToM m) (hkS : S.k = P.M.n) (hmS : S.m = m) (hMk : Mont.ModOk P.M.n m) (hL : InvLay P 8192)
    (hacc : P.acc + 8 * P.M.n ≤ Impl.Weierstrass.PPC64LE.Mont.own P.M.n) (htbl : P.tbl + 48 * P.L ≤ Impl.Weierstrass.PPC64LE.Mont.own P.M.n) (hm2 : 2 < m)
    (hR : UnitMod m (2 ^ (64 * P.M.n))) {base : Addr} {s : State} (hs : Mont.WsReg s base)
    (hM : Proof.Mont.ModOkW P.M 8192 m s.mem base) (hX : wordsVal s.mem base P.base P.M.n < m) (hC : InvOk P m) :
    WP isa (P.inv S) s fun s' => Rk powClob s s' ∧ Unch base (invW P) s.mem s'.mem ∧
      wordsVal s'.mem base P.acc P.M.n < m ∧
      toM m (2 ^ (64 * P.M.n)) (wordsVal s'.mem base P.acc P.M.n) =
        toM m (2 ^ (64 * P.M.n)) (wordsVal s.mem base P.base P.M.n) ^ (m - 2) := by
  have hn := hs.nowrap
  obtain ⟨eL, eF, eG, eA, eB, eNF, eNG, eT, eM, eE⟩ := slots P
  have n2 := hL.n2; have n10 := hL.n10; have htb := hL.tbl; have hwk := hL.wk
  have tw := hL.tbl_wk; have mt := hL.mo_tbl; have mw := hL.mo_wk; have hmo := hL.mo
  have hsC : P.sC = P.sNF := rfl
  have eC : P.sC = P.tbl + 32 * P.M.n + 32 := by rw [hsC, eNF]
  have h3 : s.gpr .r3 = off base 0 := hs.at3
  obtain hm2' : m % 2 = 1 := by
    rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact absurd (hpr.eq_one_or_self_of_dvd 2 ⟨k, by omega⟩) (by omega)
    · omega
  obtain hCm : P.C < m := by rw [hC.C]; exact Nat.mod_lt _ (by omega)
  obtain hCnm : P.Cn < m := by rw [hC.Cn]; have := hC.Cpos; omega
  obtain hmi : ((m : Int) * (P.M.minv.toNat : Int) + 1) % 2 ^ 64 = 0 := by exact_mod_cast hM.inv
  set X := wordsVal s.mem base P.base P.M.n with hXd
  rw [InvCfg.inv]
  refine WP.seq (WP.mono (init_ok hL hs.ws h3 hM hC.B15) fun s₁ ⟨⟨I₁, c₁, U₁⟩, K₁⟩ => ?_)
  have hs₁ : Ws s₁ base 8192 := K₁.kp.ws hs.ws
  have h3₁ : s₁.gpr .r3 = off base 0 := by rw [K₁.gpr _ (by decide), h3]
  have M₁ := hM.unch U₁ (by cover_omega) hn
  refine WP.seq (WP.mono (loop_ok hL hs₁ h3₁ M₁ (X := X) hX hm2' (by omega) hC.B1 hC.B15 I₁ c₁)
    fun s₂ ⟨⟨I₂, U₂⟩, K₂⟩ => ?_)
  have hs₂ : Ws s₂ base 8192 := K₂.kp.ws hs₁
  have h3₂ : s₂.gpr .r3 = off base 0 := by rw [K₂.gpr _ (by decide), h3₁]
  have M₂ := M₁.unch U₂ (by cover_omega) hn
  obtain ⟨rA0, rA1, -, -⟩ := Divstep.invRunS_range (N := 59) (p := m) (m := P.M.minv.toNat)
    (x := (X : Int)) (by decide) (by exact_mod_cast hpr.one_lt) hmi P.B
  refine WP.seq (WP.mono (finishHead_ok hL hs₂ h3₂ M₂ I₂ rA0 rA1 hCm hCnm)
    fun s₃ ⟨⟨eA₃, ef1, efm1, lt₃, U₃⟩, K₃⟩ => ?_)
  have w₃ : Mont.WsReg s₃ base :=
    hs.of_rk ((((K₁.mono (rs' := batchRegs) (by decide)).trans' ((K₂.mono (by decide)).trans'
      (K₃.mono (by decide)))).kp).rk (rs' := powClob) (by decide))
  have hMS : Mont.ModOk S.k S.m := by rw [hkS, hmS]; exact hMk
  refine WP.mono (Mont.mulCall_ok hMS w₃ (o := P.acc) (a := P.sA) (b := P.sC) (by rw [hkS]; exact hacc)
    (by rw [hkS]; omega) (by rw [hkS]; omega) (by rw [hkS, hmS]; exact lt₃)) fun t ⟨Kt, ltt, evt⟩ => ?_
  rw [hkS, hmS] at ltt evt
  have Ut : Unch base [(P.acc, 8 * P.M.n), (Impl.Weierstrass.PPC64LE.Mont.own P.M.n, 64 * P.M.n)] s₃.mem t.mem := by
    have := Kt.mem; rw [hkS] at this; exact this
  refine ⟨?_, Unch.cover (((U₁.trans U₂).trans U₃).trans Ut) (by unfold invW; cover_omega), ltt, ?_⟩
  · exact ((((K₁.mono (rs' := batchRegs) (by decide)).trans' ((K₂.mono (by decide)).trans'
      (K₃.mono (by decide)))).kp).rk (rs' := powClob) (by decide)).trans (Kt.rk (rs := powClob))
  -- The arithmetic.
  set A := wordsVal s₃.mem base P.sA P.M.n with hAd
  set Cs := wordsVal s₃.mem base P.sC P.M.n with hCsd
  set I := Divstep.invRun 59 m P.M.minv.toNat X P.B with hId
  obtain ha : (A : Int) = I.a :=
    eA₃.trans (Divstep.norm_invRunS (by decide) (by exact_mod_cast hm2') (by exact_mod_cast hpr.one_lt) hmi P.B)
  obtain hfS : (Divstep.invRunS 59 m P.M.minv.toNat X P.B).f = I.f :=
    (Divstep.invRunS_rel (N := 59) (x := (X : Int)) (by exact_mod_cast hm2') (by omega) hmi P.B).2.1
  -- The divsteps end.
  obtain done : ∀ x : Int, 0 ≤ x → x < m → (Divstep.divsteps (59 * P.B) (1, m, x)).2.2 = 0 ∧
      (Divstep.divsteps (59 * P.B) (1, m, x)).2.1.natAbs = Int.gcd m x := fun x h0 h1 => by
    obtain hodd : (m : Int) % 2 = 1 := by exact_mod_cast hm2'
    obtain hmP := hM.val ▸ Proof.Mont.wordsVal_lt s.mem base P.M.mo P.M.n
    obtain hfn : (m : Int) < 2 ^ (64 * P.M.n) := by exact_mod_cast hmP
    exact Divstep.divsteps_modulus hodd h0 h1.le hfn hC.bound
  -- `x ≠ 0`: `f = ±1` and `x f a 2^(5 B) ≡ 1`.
  obtain spec : X ≠ 0 → (I.f = 1 ∨ I.f = -1) ∧ (X : Int) * (I.f * I.a) * 2 ^ ((64 - 59) * P.B) ≡ 1 [ZMOD m] :=
    fun hX0 => Divstep.invRun_spec (N := 59) (B := P.B) (by decide) (by exact_mod_cast hm2')
      (by exact_mod_cast hpr.one_lt) hmi (done X (by omega) (by exact_mod_cast hX)) (by
        rw [Int.gcd_natCast_natCast]
        exact hpr.coprime_of_lt (by omega) hX)
  refine hT (K := 2 ^ (5 * P.B)) (f := I.f) (a := A) (Cs := Cs) hm2 hR hX ?_ ?_ ?_ evt
  · intro hX0
    obtain h := (Divstep.invRun_zero (N := 59) (p := m) (m := P.M.minv.toNat) (by omega) P.B).2
    obtain hIa : I.a = 0 := by rw [hId, hX0, Nat.cast_zero]; exact h
    have : (A : Int) = 0 := by rw [ha, hIa]
    exact_mod_cast this
  · intro hX0
    obtain h := (spec hX0).2
    rw [ha, show (64 - 59) * P.B = 5 * P.B by omega] at *
    push_cast
    exact h
  · intro hX0
    rcases (spec hX0).1 with h | h
    · rw [ef1 (hfS.trans h), hC.C, h]; push_cast; rw [Int.emod_emod_of_dvd _ (dvd_refl _)]; ring_nf
    · rw [efm1 (hfS.trans h), hC.Cn, h, Nat.cast_sub hCm.le]
      obtain hc : (P.C : Int) ≡ ((2 ^ (5 * P.B) * (2 ^ (64 * P.M.n)) ^ 3 : Nat) : Int) [ZMOD m] := by
        rw [hC.C]; push_cast; exact Int.emod_emod_of_dvd _ (dvd_refl _)
      obtain hm0 : (m : Int) ≡ 0 [ZMOD m] := Int.emod_self.trans (Int.zero_emod _).symm
      have := hm0.sub hc
      push_cast at this ⊢
      rw [show (-1 : Int) * (2 ^ (5 * P.B) * (2 ^ (64 * P.M.n)) ^ 3) =
        0 - 2 ^ (5 * P.B) * (2 ^ (64 * P.M.n)) ^ 3 by ring]
      exact this

/-- The inversion as a function of its own: its call keeps the link register at `[sv]`. -/
theorem invCall_ok {P : InvCfg} {S : Impl.Weierstrass.Mont.Modulus} {m : Nat} [NeZero m] (hpr : IsPrime m)
    (hT : InvToM m) (hkS : S.k = P.M.n) (hmS : S.m = m) (hMk : Mont.ModOk P.M.n m) (hL : InvLay P 8192)
    (hacc : P.acc + 8 * P.M.n ≤ Impl.Weierstrass.PPC64LE.Mont.own P.M.n)
    (htbl : P.tbl + 48 * P.L ≤ Impl.Weierstrass.PPC64LE.Mont.own P.M.n) (hm2 : 2 < m)
    (hR : UnitMod m (2 ^ (64 * P.M.n))) {base : Addr} {s : State} (hs : Mont.WsReg s base)
    (hM : Proof.Mont.ModOkW P.M 8192 m s.mem base) (hX : wordsVal s.mem base P.base P.M.n < m) (hC : InvOk P m)
    {sv : Nat} (hsv4 : sv % 4 = 0) (hsv : sv + 8 ≤ 8192)
    (hsW : ∀ w ∈ invW P, sv + 8 ≤ w.1 ∨ w.1 + w.2 ≤ sv) (hsb : sv + 8 ≤ P.base ∨ P.base + 8 * P.M.n ≤ sv)
    (hsm : sv + 8 ≤ P.M.mo ∨ P.M.mo + 8 * P.M.n ≤ sv) :
    WP isa (P.call S sv) s fun s' => Rk powClob s s' ∧ Unch base ((sv, 8) :: invW P) s.mem s'.mem ∧
      wordsVal s'.mem base P.acc P.M.n < m ∧
      toM m (2 ^ (64 * P.M.n)) (wordsVal s'.mem base P.acc P.M.n) =
        toM m (2 ^ (64 * P.M.n)) (wordsVal s.mem base P.base P.M.n) ^ (m - 2) := by
  have hn := hs.nowrap
  have hb := hL.base
  have hmo := hL.mo
  obtain hu : Mont.WsReg s.callEntry base :=
    ⟨by rw [State.callEntry_gpr _ (by decide)]; exact hs.r3, by rw [State.callEntry_wr]; exact hs.wr, hs.nowrap⟩
  refine WP.callOf ?_
  rw [InvCfg.fn]
  -- The link register into `r0`, then to `[sv]`.
  have h₁ : WP isa (.block [.mflr .r0, .store .d .r0 wb sv]) s.callEntry fun t => Mont.WsReg t base ∧
      t.mem = s.mem.writeW (off base sv) s.callEntry.lr ∧ Kp [.r0] s.callEntry t := by
    refine wp_step exec_mflr ?_
    refine wp_step (std0_ok ((hu.ws).write _ _) (hu.at3.write _) (by decide) hsv4 hsv) (WP.block_nil ?_)
    have hk : Kp [.r0] s.callEntry { s.callEntry.write .r0 s.callEntry.lr with
        mem := (s.callEntry.write .r0 s.callEntry.lr).mem.writeW (off base sv)
          ((s.callEntry.write .r0 s.callEntry.lr).gpr .r0) } :=
      (Kp.write _ _ (by decide)).trans (Kp.store _ _ _)
    refine ⟨hu.of_kp hk, ?_, hk⟩
    simp only [write_mem, write_gpr, ite_true, State.callEntry_mem]
  refine WP.seq (WP.mono h₁ fun s₁ ⟨hs₁, hm₁, hg₁⟩ => ?_)
  obtain O₁ : Outside base sv 8 s.mem s₁.mem := by rw [hm₁]; exact writeW_outside _ _ _ (by omega_arith)
  obtain hX₁ : wordsVal s₁.mem base P.base P.M.n < m := by
    rw [O₁.wordsVal hsb.symm (by omega_arith)]; exact hX
  obtain hM₁ := hM.unch O₁.unch (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq]; omega) hn
  refine WP.seq (WP.mono (invPow_ok hpr hT hkS hmS hMk hL hacc htbl hm2 hR hs₁ hM₁ hX₁ hC)
    fun s₂ ⟨K₂, U₂, lt₂, v₂⟩ => ?_)
  obtain hw₂ : Mont.WsReg s₂ base := hs₁.of_rk K₂
  have hlr : word s₂.mem base sv = s.callEntry.lr := by
    rw [U₂.word hsW (by omega_arith), hm₁, word_writeW_self]
  refine wp_step (ld0_ok hw₂.ws hw₂.at3 (by decide) hsv4 hsv) ?_
  refine wp_step exec_mtlr (WP.block_nil ⟨?_, ?_, ?_, ?_, ?_⟩)
  · simp only [write_gpr, ite_true, hlr]
  · refine ⟨fun r hr => ?_, ?_, ?_, ?_⟩
    · have h0 : r ≠ .r0 := fun h => hr (by subst h; decide)
      have hl : r ∉ linkRegs := fun h => hr (by
        simp only [linkRegs, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl <;> decide)
      simp only [write_gpr, h0, ite_false]
      rw [K₂.gpr r hr, hg₁.g (r := r) (by simpa using h0), State.callEntry_gpr _ hl]
    · simp only [write_rd]; rw [K₂.rd, hg₁.rd]; rfl
    · simp only [write_wr]; rw [K₂.wr, hg₁.wr]; rfl
    · simp only [write_sp]; rw [K₂.sp, hg₁.sp]; rfl
  · simp only [write_mem]
    exact fun x hx => (U₂ x fun w hw => hx w (List.mem_cons_of_mem _ hw)).trans
      (by rw [hm₁]; exact writeW_outside _ _ _ (by omega_arith) x (hx _ List.mem_cons_self))
  · simp only [write_mem]; exact lt₂
  · simp only [write_mem]; rw [v₂, O₁.wordsVal hsb.symm (by omega_arith)]

end VG.Proof.Weierstrass.PPC64LE
