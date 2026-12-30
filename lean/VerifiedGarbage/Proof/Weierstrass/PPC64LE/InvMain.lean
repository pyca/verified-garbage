module
-- separate module: the inverse's proof is split in a chain of modules, so that a change rebuilds only the modules after it

public import VerifiedGarbage.Proof.Weierstrass.PPC64LE.InvBatch
public import VerifiedGarbage.Proof.Weierstrass.PPC64LE.Pow
import VerifiedGarbage.Proof.Mont.PPC64LE.Const
import VerifiedGarbage.Proof.Mont.Words32
public import VerifiedGarbage.Proof.Weierstrass.InvToM
public import VerifiedGarbage.Proof.Framework.IsPrime
import VerifiedGarbage.Proof.Divstep.TcS
import VerifiedGarbage.Proof.Divstep.Iter
import VerifiedGarbage.Proof.Divstep.Batch
import VerifiedGarbage.Proof.Divstep.Tc
import VerifiedGarbage.Proof.Bignum.PPC64LE.Run
import VerifiedGarbage.Proof.Framework.PPC64LE.Exec
import VerifiedGarbage.Proof.Framework.PPC64LE.Step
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
the end (`finish_ok`): `f a mod m`, for `f = ±1`. That is the function every
modulus of as many words shares (`coreCall_ok`); around it, what it is given
(`head_ok`), and the product with the constant `C`, `[acc] = [base]^(m - 2)`
in Montgomery form, for a prime `m` (`invPow_ok`), as a function of its own
(`invCall_ok`).
-/

@[expose] public section

namespace VG.Proof.Weierstrass.PPC64LE

open VG VG.PPC64LE VG.Impl.Weierstrass.PPC64LE VG.Impl.Weierstrass.PPC64LE.Inv VG.Proof.Mont.PPC64LE
open VG.Proof.Bignum.PPC64LE (Keep WP.keep)
open VG.Proof.Mont (word off Outside wordsVal writeW_outside word_writeW_self)
open VG.Proof.Weierstrass (Unch)
open VG.Proof.Weierstrass.PPC64LE.Mont (fnClob)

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

/-- The start: `d = 1`, `(f, g, a, b) = (m, x, 0, 1)` for `x` at `[sG]`, and the count of
chunks `r31 = 4 B`. -/
theorem init_ok {P : InvCfg} {base : Addr} {size m : Nat} (hL : InvLay P size) {s : State} (hs : Ws s base size)
    (h3 : s.gpr .r3 = off base 0) (hM : ModAt P size m s.mem base) (hB : 4 * P.B < 2 ^ 15) :
    WP isa (.block P.init) s fun t =>
      (IInv P base ⟨1, m, wordsVal s.mem base P.sG P.M.n, 0, 1⟩ t ∧ t.gpr .r31 = BitVec.ofNat 64 (4 * P.B) ∧
        Unch base (batW P) s.mem t.mem) ∧ Kp [.r4, .r31] s t := by
  have hsm := hs.small
  have hn := hs.nowrap
  obtain ⟨eL, eF, eG, eA, eB, eNF, eNG, eT, eM, eE, eW, eO, eI, eR⟩ := slots P
  have n2 := hL.n2; have htbl := hL.tbl; have hwk := hL.wk; have hck := hL.ck; have c4 := hL.ck4; have t4 := hL.tbl4
  have w4 := hL.wk4; have tw := hL.tbl_wk
  have hm : wordsVal s.mem base P.sMo P.M.n = m := hM.ok.val
  rw [InvCfg.init]
  simp only [List.append_assoc]
  refine wp_append (WP.mono (initHead_ok hs h3 (e := P.sE) (B := 4 * P.B) (by slot_omega) (by slot_omega) hB)
    fun s₁ ⟨m₁, c₁, K₁⟩ => ?_)
  obtain O₁ : Outside base P.sE 8 s.mem s₁.mem := by rw [m₁]; exact writeW_outside _ _ _ (by omega)
  refine wp_append (WP.mono (copy_ok P.M.n (K₁.ws hs) (K₁.at h3) (o := P.sF) (a := P.sMo) (by slot_omega)
    (by slot_omega) (by slot_omega) (by slot_omega) (by slot_omega)) fun s₂ ⟨e₂, K₂, O₂⟩ => ?_)
  refine wp_append (WP.mono (zeroAt_ok (K₂.ws (K₁.ws hs)) (K₂.at (K₁.at h3)) (o := P.sF + 8 * P.M.n)
    (by slot_omega) (by slot_omega)) fun s₃ ⟨m₃, K₃⟩ => ?_)
  obtain O₃ : Outside base (P.sF + 8 * P.M.n) 8 s₂.mem s₃.mem := by rw [m₃]; exact writeW_outside _ _ _ (by omega)
  obtain hs₃ : Ws s₃ base size := K₃.ws (K₂.ws (K₁.ws hs))
  obtain h3₃ : At s₃ base .r3 0 := K₃.at (K₂.at (K₁.at h3))
  refine wp_append (WP.mono (zeroAt_ok hs₃ h3₃ (o := P.sG + 8 * P.M.n)
    (by slot_omega) (by slot_omega)) fun s₅ ⟨m₅, K₅⟩ => ?_)
  obtain O₅ : Outside base (P.sG + 8 * P.M.n) 8 s₃.mem s₅.mem := by rw [m₅]; exact writeW_outside _ _ _ (by omega)
  obtain hs₅ : Ws s₅ base size := K₅.ws hs₃
  obtain h3₅ : At s₅ base .r3 0 := K₅.at h3₃
  refine wp_append (WP.mono (zeros_ok P.L hs₅ h3₅ (o := P.sA) (by slot_omega) (by slot_omega))
    fun s₆ ⟨e₆, K₆, O₆⟩ => ?_)
  refine wp_append (WP.mono (zeros_ok P.L (K₆.ws hs₅) (K₆.at h3₅) (o := P.sB) (by slot_omega) (by slot_omega))
    fun s₇ ⟨e₇, K₇, O₇⟩ => ?_)
  obtain hs₇ : Ws s₇ base size := K₇.ws (K₆.ws hs₅)
  obtain h3₇ : At s₇ base .r3 0 := K₇.at (K₆.at h3₅)
  have h₈ : WP isa (.block [.li .r4 1, .store .d .r4 wb P.sB]) s₇ fun t =>
      t.mem = s₇.mem.writeW (off base P.sB) (BitVec.ofNat 64 1) ∧ Kp [.r4] s₇ t := by
    refine wp_step (exec_li (by decide)) ?_
    refine wp_step (std0_ok (hs₇.write _ _) (h3₇.write _) (by decide) (by slot_omega) (by slot_omega)) (WP.block_nil ?_)
    exact ⟨by simp only [write_mem, write_gpr, ite_true], (Kp.write s₇ _ (by decide)).trans (Kp.store _ _ _)⟩
  refine WP.mono h₈ fun t ⟨mt₈, K₈⟩ => ?_
  obtain O₈ : Outside base P.sB 8 s₇.mem t.mem := by rw [mt₈]; exact writeW_outside _ _ _ (by omega)
  -- The frame.
  obtain U₅ : Unch base [(P.sA, 8 * P.L), (P.sB, 8 * P.L), (P.sB, 8)] s₅.mem t.mem := (O₆.unch.trans O₇.unch).trans O₈.unch
  obtain U₃ := O₅.unch.trans U₅
  obtain U₁ := (O₂.unch.trans O₃.unch).trans U₃
  obtain U₀ := (O₁.unch.trans O₂.unch).trans O₃.unch
  have fE : word t.mem base P.sE = ~~~BitVec.ofInt 64 1 := by
    rw [U₁.word (d := P.sE) (by cover_omega) (by slot_omega), m₁, word_writeW_self]
  have fF : wordsVal t.mem base P.sF P.L = m := by
    rw [U₃.wordsVal (d := P.sF) (k := P.L) (by cover_omega) (by slot_omega), eL, Proof.Mont.wordsVal_succ_top,
      O₃.wordsVal (d := P.sF) (k := P.M.n) (by slot_omega) (by slot_omega), m₃, word_writeW_self, e₂,
      O₁.wordsVal (d := P.sMo) (k := P.M.n) (by slot_omega) (by slot_omega), hm]
    simp
  have fG : wordsVal t.mem base P.sG P.L = wordsVal s.mem base P.sG P.M.n := by
    rw [U₅.wordsVal (d := P.sG) (k := P.L) (by cover_omega) (by slot_omega), eL, Proof.Mont.wordsVal_succ_top,
      O₅.wordsVal (d := P.sG) (k := P.M.n) (by slot_omega) (by slot_omega), m₅, word_writeW_self,
      U₀.wordsVal (d := P.sG) (k := P.M.n) (by cover_omega) (by slot_omega)]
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
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, Unch.cover (O₁.unch.trans U₁) (by cover_omega)⟩, ?_⟩
  · rw [fE]
  · rw [fF]
  · rw [fG]
  · rw [fA]; simp
  · rw [fB]; rfl
  · rw [K₈.gpr _ (by decide), K₇.gpr _ (by decide), K₆.gpr _ (by decide), K₅.gpr _ (by decide),
      K₃.gpr _ (by decide), K₂.gpr _ (by decide), c₁]
  · obtain k := K₁.trans (K₂.mono (by decide))
    obtain k := k.trans (K₃.mono (by decide))
    obtain k := k.trans (K₅.mono (by decide))
    obtain k := k.trans (K₆.mono (by decide))
    obtain k := k.trans (K₇.mono (by decide))
    exact k.trans (K₈.mono (by decide))

/-- A loop whose body takes the invariant from `j` to `j - 1`, with `r31 = 4 j`
in the invariant, run from `n ≥ 1`. -/
theorem countLoop4_ok {body : Prog isa} {Inv : Nat → State → Prop} {Q : State → Prop} {n : Nat}
    (hr : ∀ j s, Inv j s → s.gpr .r31 = BitVec.ofNat 64 (4 * j))
    (hstep : ∀ j s, 1 ≤ j → j ≤ n → Inv j s → WP isa body s fun s' => Inv (j - 1) s')
    (hQ : ∀ s, Inv 0 s → Q s) (hn : 1 ≤ n) (hn64 : 4 * n < 2 ^ 64) {s : State} (hs : Inv n s) :
    WP isa (.loop body more) s Q := by
  refine WP.loop (M := isa) (fun j s => 1 ≤ j ∧ j ≤ n ∧ Inv j s) (fun j s ⟨h1, h2, hi⟩ => ?_) n s
    ⟨hn, Nat.le_refl _, hs⟩
  refine WP.mono (hstep j s h1 h2 hi) fun s' hi' => ?_
  have he := eval_nonzero_ofNat' s' .r31 (k := 4 * (j - 1)) (by omega) (hr _ _ hi')
  by_cases hj : j - 1 = 0
  · exact .inl ⟨by rw [he]; simp [hj], hQ s' (by rw [hj] at hi'; exact hi')⟩
  · exact .inr ⟨by rw [he]; simp; omega, j - 1, by omega, by omega, by omega, hi'⟩

/-- The batches, counted down in `r31` by chunks, from `invRunS 0` to `invRunS B`. -/
theorem loop_ok {P : InvCfg} {base : Addr} {size m : Nat} (hL : InvLay P size) {s : State} (hs : Ws s base size)
    (h3 : s.gpr .r3 = off base 0) (hM : ModAt P size m s.mem base) {X : Nat} (hX : X < m)
    (hm2 : m % 2 = 1) (hm1 : 1 < m) (hB1 : 1 ≤ P.B) (hB : 4 * P.B < 2 ^ 15)
    (hI : IInv P base (Divstep.invRunS 60 m P.M.minv.toNat X 0) s) (hc : s.gpr .r31 = BitVec.ofNat 64 (4 * P.B)) :
    WP isa (.loop P.batch more) s fun t =>
      (IInv P base (Divstep.invRunS 60 m P.M.minv.toNat X P.B) t ∧ Unch base (batW P) s.mem t.mem) ∧
        Rk powClob s t := by
  have hn := hs.nowrap
  obtain ⟨eL, eF, eG, eA, eB, eNF, eNG, eT, eM, eE, eW, eO, eI, eR⟩ := slots P
  have n2 := hL.n2; have htbl := hL.tbl; have hwk := hL.wk; have hck := hL.ck; have c4 := hL.ck4
  have tw := hL.tbl_wk
  obtain hmi : ((m : Int) * (P.M.minv.toNat : Int) + 1) % 2 ^ 64 = 0 := by exact_mod_cast hM.ok.inv
  refine countLoop4_ok (n := P.B)
    (Inv := fun j t => IInv P base (Divstep.invRunS 60 m P.M.minv.toNat X (P.B - j)) t ∧
      t.gpr .r31 = BitVec.ofNat 64 (4 * j) ∧ Ws t base size ∧ t.gpr .r3 = off base 0 ∧
      ModAt P size m t.mem base ∧ Rk powClob s t ∧ Unch base (batW P) s.mem t.mem)
    (fun _ _ h => h.2.1) (fun j t hj1 hjB ⟨It, ct, St, a3, Mt, Kt, Ut⟩ => ?_)
    (fun t ⟨It, _, _, _, _, Kt, Ut⟩ => ⟨⟨by simpa using It, Ut⟩, Kt⟩) hB1 (by omega)
    ⟨by rw [Nat.sub_self]; exact hI, hc, hs, h3, hM, Rk.refl _ _, Unch.refl _ _ _⟩
  obtain ⟨bd, bf1, bf, bg, -, -, -, -⟩ := Divstep.invRun_bounds (N := 60) (by decide) (p := m)
    (m := P.M.minv.toNat) (x := X) (by exact_mod_cast hm2) (by exact_mod_cast hm1) hmi (by omega)
    (by exact_mod_cast hX) (P.B - j)
  obtain ⟨rd, rf, rg, -, -⟩ := Divstep.invRunS_rel (N := 60) (x := (X : Int)) (by exact_mod_cast hm2)
    (by omega) hmi (P.B - j)
  obtain ⟨ba0, ba1, bb0, bb1⟩ := Divstep.invRunS_range (N := 60) (x := (X : Int)) (by decide)
    (by exact_mod_cast hm1) hmi (P.B - j)
  rw [← rd] at bd
  rw [← rf] at bf1 bf
  rw [← rg] at bg
  refine WP.mono (batch_ok hL St a3 Mt It (by
      have : (60 * (P.B - j) : Nat) ≤ 60 * 2 ^ 15 := Nat.mul_le_mul_left _ (by omega)
      obtain h2 : ((60 * (P.B - j) : Nat) : Int) ≤ 60 * 2 ^ 15 := by exact_mod_cast this
      omega) bf1 bf bg (abs_le.mpr ⟨by omega, ba1.le⟩) (abs_le.mpr ⟨by omega, bb1.le⟩)
    hj1 (by omega) ct)
    fun u ⟨⟨Iu, cu, Uu⟩, Ku⟩ => ⟨?_, by rw [cu]; congr 1; omega, Ku.wsz St, by rw [Ku.gpr _ (by decide), a3], ?_,
      Kt.trans Ku, Unch.cover (Ut.trans Uu) (by cover_omega)⟩
  · rw [show P.B - (j - 1) = P.B - j + 1 by omega]; exact Iu
  · exact Mt.unch hL Uu hn

/-- `r6` the mask of the sign of `[d]`. -/
theorem signMask_ok {s : State} {base : Addr} {size : Nat} (hs : Ws s base size) (h3 : s.gpr .r3 = off base 0)
    {d : Nat} (hd4 : d % 4 = 0) (hd : d + 8 ≤ size) :
    WP isa (.block (([.load .d .r4 wb d] : List Instr) ++ maskOf .r6 .r4 .r5)) s fun u =>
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

/-- The number at `[sA]` at the end: `f a mod m` for `f = ±1`, zero modulo `m` for `a = 0`. -/
def Fin (P : InvCfg) (m : Nat) (base : Addr) (I : Divstep.IState) (mem : Mem) : Prop :=
  (I.f = 1 → (wordsVal mem base P.sA P.M.n : Int) = Divstep.norm m I.a) ∧
    (I.f = -1 → (wordsVal mem base P.sA P.M.n : Int) = m - Divstep.norm m I.a) ∧
    (Divstep.norm m I.a = 0 → wordsVal mem base P.sA P.M.n % m = 0)

/-- The end but its product: `a` into `[0, m)`, and `m - a` for `f = -1`. -/
theorem finish_ok {P : InvCfg} {base : Addr} {size m : Nat} (hL : InvLay P size) {s : State}
    (hs : Ws s base size) (h3 : s.gpr .r3 = off base 0) (hM : ModAt P size m s.mem base)
    {I : Divstep.IState} (hI : IInv P base I s) (ha0 : -(m : Int) < I.a) (ha1 : I.a < 2 * m) :
    WP isa (.block P.finish) s fun t =>
      (Fin P m base I t.mem ∧ Unch base [(P.sA, 8 * P.L)] s.mem t.mem) ∧ Rk fnClob s t := by
  have hsm := hs.small
  have hn := hs.nowrap
  obtain ⟨eL, eF, eG, eA, eB, eNF, eNG, eT, eM, eE, eW, eO, eI, eR⟩ := slots P
  have n2 := hL.n2; have htbl := hL.tbl; have hwk := hL.wk; have hck := hL.ck; have c4 := hL.ck4; have t4 := hL.tbl4
  have w4 := hL.wk4; have tw := hL.tbl_wk
  obtain hmP : m < 2 ^ (64 * P.M.n) := hM.ok.val ▸ Proof.Mont.wordsVal_lt _ _ _ _
  obtain ⟨r0, r1⟩ := Divstep.norm_range ha0 ha1
  rw [InvCfg.finish, show ∀ (a b c d : List Instr), a ++ b ++ c ++ d = a ++ ((b ++ c) ++ d)
    from fun _ _ _ _ => by simp only [List.append_assoc], WP.block_append_iff]
  refine WP.mono (normC_ok hs h3 hM.ok (x := P.sA) (by slot_omega) (show P.sMo % 4 = 0 by slot_omega)
    (show P.sA + 8 * (P.M.n + 1) ≤ size by slot_omega)
    (show P.sA + 8 * (P.M.n + 1) ≤ P.sMo ∨ P.sMo + 8 * P.M.n ≤ P.sA by slot_omega) ha0 ha1
    (show _ % ((2 ^ (64 * (P.M.n + 1)) : Nat) : Int) = _ by rw [← eL]; exact hI.a)) fun s₁ ⟨⟨e₁, O₁⟩, k₁⟩ => ?_
  change Outside base P.sA (8 * (P.M.n + 1)) s.mem s₁.mem at O₁
  change (wordsVal s₁.mem base P.sA P.M.n : Int) = _ at e₁
  have hs₁ : Ws s₁ base size := k₁.kp.ws hs
  have h3₁ : s₁.gpr .r3 = off base 0 := by rw [k₁.gpr _ (by decide), h3]
  rw [WP.block_append_iff]
  refine WP.mono (signMask_ok hs₁ h3₁ (d := P.sF + 8 * P.M.n) (by slot_omega) (by slot_omega))
    fun s₂ ⟨⟨g₂, m₂⟩, k₂⟩ => ?_
  have hs₂ : Ws s₂ base size := k₂.kp.ws hs₁
  have h3₂ : s₂.gpr .r3 = off base 0 := by rw [k₂.gpr _ (by decide), h3₁]
  obtain ⟨i, hi⟩ : ∃ i, P.M.n = i + 1 := ⟨P.M.n - 1, by omega⟩
  rw [hi]
  refine WP.mono (cnegW_ok (x := P.sA) (mo := P.sMo) (by slot_omega) (by slot_omega) i hs₂ h3₂ (by slot_omega)
    (by slot_omega) (by slot_omega) (by rw [g₂]; exact smask_isMask _)) fun t ⟨⟨e₃, O₃⟩, k₃⟩ => ?_
  rw [← hi] at e₃ O₃
  have hF : (wordsVal s₁.mem base P.sF (P.M.n + 1) : Int) % ((2 ^ (64 * (P.M.n + 1)) : Nat) : Int) =
      I.f % ((2 ^ (64 * (P.M.n + 1)) : Nat) : Int) := by
    rw [O₁.wordsVal (by slot_omega) (by slot_omega), ← eL]; exact hI.f
  obtain ⟨p1, m1⟩ := top_pm1 (by omega) hF
  have hmo : wordsVal s₂.mem base P.sMo P.M.n = m := by
    rw [m₂, O₁.wordsVal (by slot_omega) (by slot_omega)]; exact hM.ok.val
  have hlt := Proof.Mont.wordsVal_lt t.mem base P.sA P.M.n
  rw [hmo, m₂, g₂] at e₃
  -- The result, by the mask.
  have res : (smask (word s₁.mem base (P.sF + 8 * P.M.n)) = BitVec.allOnes 64 →
        (wordsVal t.mem base P.sA P.M.n : Int) = m - Divstep.norm m I.a) ∧
      (smask (word s₁.mem base (P.sF + 8 * P.M.n)) ≠ BitVec.allOnes 64 →
        (wordsVal t.mem base P.sA P.M.n : Int) = Divstep.norm m I.a) := by
    rw [← e₁] at r0 r1 ⊢
    cases hc : t.ca <;> rw [hc] at e₃ <;> simp only [Bool.toNat_true, Bool.toNat_false, Nat.mul_one, Nat.mul_zero] at e₃ <;>
      refine ⟨fun h => ?_, fun h => ?_⟩ <;> simp only [h, ↓reduceIte] at e₃ <;> omega
  refine ⟨⟨⟨fun h => res.2 (p1 h), fun h => res.1 (m1 h), fun h => ?_⟩, ?_⟩,
    (k₁.rk.trans k₂.rk).trans k₃.rk⟩
  · by_cases hk : smask (word s₁.mem base (P.sF + 8 * P.M.n)) = BitVec.allOnes 64
    · have : wordsVal t.mem base P.sA P.M.n = m := by have := res.1 hk; omega
      rw [this, Nat.mod_self]
    · have : wordsVal t.mem base P.sA P.M.n = 0 := by have := res.2 hk; omega
      rw [this, Nat.zero_mod]
  · rw [m₂] at O₃
    exact Unch.cover (O₁.unch.trans O₃.unch) (by cover_omega)

/-! ## Functions that call -/

/-- `keepLr`: code that keeps `[sv]`, where the link register is, keeps it. -/
theorem keepLr_ok {s : State} {base : Addr} {size : Nat} (hs : Ws s base size) (h3 : s.gpr .r3 = off base 0)
    {sv : Nat} (hsv4 : sv % 4 = 0) (hsv : sv + 8 ≤ size) {c : Prog isa} {Q : Mem → Prop}
    (h : ∀ s₁, Rk [.r0] s s₁ → Outside base sv 8 s.mem s₁.mem →
      WP isa c s₁ fun t => word t.mem base sv = word s₁.mem base sv ∧ Q t.mem ∧ Rk powClob s₁ t) :
    WP isa (InvCfg.keepLr sv c) s fun t => t.lr = s.lr ∧ Q t.mem ∧ Rk powClob s t := by
  have hsm := hs.small
  have hn := hs.nowrap
  have h₁ : WP isa (.block [.mflr .r0, .store .d .r0 wb sv]) s fun t =>
      t.mem = s.mem.writeW (off base sv) s.lr ∧ Kp [.r0] s t := by
    refine wp_step exec_mflr ?_
    refine wp_step (std0_ok (hs.write _ _) ((show At s base .r3 0 from h3).write _) (by decide) hsv4 hsv) (WP.block_nil ?_)
    exact ⟨by simp only [write_mem, write_gpr, ite_true], (Kp.write _ _ (by decide)).trans (Kp.store _ _ _)⟩
  refine WP.seq (WP.mono h₁ fun s₁ ⟨m₁, k₁⟩ => ?_)
  refine WP.seq (WP.mono (h s₁ k₁.rk (by rw [m₁]; exact writeW_outside _ _ _ (by omega))) fun s₂ ⟨e₂, q₂, k₂⟩ => ?_)
  have hs₂ : Ws s₂ base size := k₂.wsz (k₁.ws hs)
  have h3₂ : s₂.gpr .r3 = off base 0 := by rw [k₂.gpr _ (by decide), k₁.g, h3]
  rw [m₁, word_writeW_self] at e₂
  refine wp_step (ld0_ok hs₂ h3₂ (by decide) hsv4 hsv) ?_
  refine wp_step exec_mtlr (WP.block_nil ⟨?_, ?_, ?_⟩)
  · simp only [write_gpr, ite_true, e₂]
  · simp only [write_mem]; exact q₂
  · obtain k := (k₁.rk (rs' := powClob)).trans k₂
    refine ⟨fun r hr => ?_, k.rd, k.wr, k.sp⟩
    have h0 : r ≠ .r0 := fun h => hr (by subst h; decide)
    simp only [write_gpr, h0, ite_false]
    exact k.gpr r hr

/-- What the shared function writes: the table and the own working space. -/
abbrev invTW (P : InvCfg) : List (Nat × Nat) := [(P.tbl, 48 * P.L), (P.wk, P.ck + 56 - P.wk)]

/-- The shared function: `[sA] = f a mod m` after its `B` batches from `(m, x)`, for `x` at `[sG]`. -/
theorem coreCall_ok {P : InvCfg} {base : Addr} {size m : Nat} (hL : InvLay P size) {s : State} (hs : Ws s base size)
    (h3 : s.gpr .r3 = off base 0) (hM : ModAt P size m s.mem base) {X : Nat}
    (hXv : wordsVal s.mem base P.sG P.M.n = X) (hX : X < m) (hm2 : m % 2 = 1) (hm1 : 1 < m) (hB1 : 1 ≤ P.B)
    (hB : 4 * P.B < 2 ^ 15) :
    WP isa (.call (P.name "") P.coreFn) s fun t =>
      (Fin P m base (Divstep.invRunS 60 m P.M.minv.toNat X P.B) t.mem ∧ Unch base (invTW P) s.mem t.mem) ∧
        Rk powClob s t := by
  have hsm := hs.small
  have hn := hs.nowrap
  obtain ⟨eL, eF, eG, eA, eB, eNF, eNG, eT, eM, eE, eW, eO, eI, eR⟩ := slots P
  have n2 := hL.n2; have htbl := hL.tbl; have hwk := hL.wk; have hck := hL.ck; have c4 := hL.ck4; have t4 := hL.tbl4
  have w4 := hL.wk4; have tw := hL.tbl_wk
  obtain hmi : ((m : Int) * (P.M.minv.toNat : Int) + 1) % 2 ^ 64 = 0 := by exact_mod_cast hM.ok.inv
  have K₀ := callEntry_rk s
  have hs₀ : Ws s.callEntry base size := K₀.wsz hs
  have h3₀ : s.callEntry.gpr .r3 = off base 0 := by rw [K₀.gpr _ (by decide), h3]
  refine WP.callOf (WP.mono (keepLr_ok hs₀ h3₀ (sv := P.sLr) (by slot_omega) (by slot_omega)
    (Q := fun mem => Fin P m base (Divstep.invRunS 60 m P.M.minv.toNat X P.B) mem ∧ Unch base (invTW P) s.mem mem) ?_)
    fun t ⟨l, q, k⟩ => ⟨l, q, (K₀.mono (by decide)).trans k⟩)
  intro s₁ k₁ O₁
  rw [State.callEntry_mem] at O₁
  have hs₁ : Ws s₁ base size := k₁.wsz hs₀
  have h3₁ : s₁.gpr .r3 = off base 0 := by rw [k₁.gpr _ (by decide), h3₀]
  have M₁ : ModAt P size m s₁.mem base :=
    ⟨hM.ok.unch O₁.unch (show ∀ w ∈ [(P.sLr, 8)], P.sMo + 8 * P.M.n ≤ w.1 ∨ w.1 + w.2 ≤ P.sMo by cover_omega) hn,
      by rw [O₁.word (by slot_omega) (by slot_omega)]; exact hM.inv⟩
  refine WP.seq (WP.mono (init_ok hL hs₁ h3₁ M₁ hB) fun s₂ ⟨⟨I₂, c₂, U₂⟩, k₂⟩ => ?_)
  rw [O₁.wordsVal (d := P.sG) (by slot_omega) (by slot_omega), hXv] at I₂
  have hs₂ : Ws s₂ base size := k₂.ws hs₁
  have h3₂ : s₂.gpr .r3 = off base 0 := by rw [k₂.gpr _ (by decide), h3₁]
  have M₂ := M₁.unch hL U₂ hn
  refine WP.seq (WP.mono (loop_ok hL hs₂ h3₂ M₂ (X := X) hX hm2 hm1 hB1 hB I₂ c₂) fun s₃ ⟨⟨I₃, U₃⟩, k₃⟩ => ?_)
  have hs₃ : Ws s₃ base size := k₃.wsz hs₂
  have h3₃ : s₃.gpr .r3 = off base 0 := by rw [k₃.gpr _ (by decide), h3₂]
  obtain ⟨rA0, rA1, -, -⟩ := Divstep.invRunS_range (N := 60) (p := m) (m := P.M.minv.toNat)
    (x := (X : Int)) (by decide) (by exact_mod_cast hm1) hmi P.B
  refine WP.mono (finish_ok hL hs₃ h3₃ (M₂.unch hL U₃ hn) I₃ rA0 rA1) fun t ⟨⟨F, U₄⟩, k₄⟩ => ?_
  have U := (U₂.trans U₃).trans U₄
  exact ⟨U.word (by cover_omega) (by slot_omega), ⟨F, Unch.cover (O₁.unch.trans U) (by cover_omega)⟩,
    ((k₂.rk (rs' := powClob)).trans k₃).trans (k₄.mono (by decide))⟩

/-- What the shared function is given. -/
theorem head_ok {P : InvCfg} {base : Addr} {size m : Nat} (hL : InvLay P size) {s : State} (hs : Ws s base size)
    (h3 : s.gpr .r3 = off base 0) (hM : Proof.Mont.ModOkW P.M size m s.mem base) :
    WP isa (.block P.head) s fun t =>
      (ModAt P size m t.mem base ∧ wordsVal t.mem base P.sG P.M.n = wordsVal s.mem base P.base P.M.n ∧
        Unch base (invTW P) s.mem t.mem) ∧ Rk [.r4] s t := by
  have hsm := hs.small
  have hn := hs.nowrap
  obtain ⟨eL, eF, eG, eA, eB, eNF, eNG, eT, eM, eE, eW, eO, eI, eR⟩ := slots P
  have n2 := hL.n2; have htbl := hL.tbl; have hwk := hL.wk; have hck := hL.ck; have c4 := hL.ck4; have t4 := hL.tbl4
  have w4 := hL.wk4; have tw := hL.tbl_wk
  have m4 := hL.mo4; have hmo := hL.mo; have mw := hL.mo_wk
  have bt := hL.base_tbl; have bw := hL.base_wk; have b4 := hL.base4; have hbs := hL.base
  rw [InvCfg.head]
  simp only [List.append_assoc]
  refine wp_append (WP.mono (copy_ok P.M.n hs h3 (o := P.sMo) (a := P.M.mo) (by slot_omega) (by slot_omega)
    (by slot_omega) (by slot_omega) (by slot_omega)) fun s₁ ⟨e₁, k₁, O₁⟩ => ?_)
  refine wp_append (WP.mono (copy_ok P.M.n (k₁.ws hs) (k₁.at h3) (o := P.sG) (a := P.base) (by slot_omega)
    (by slot_omega) (by slot_omega) (by slot_omega) (by slot_omega)) fun s₂ ⟨e₂, k₂, O₂⟩ => ?_)
  have hs₂ : Ws s₂ base size := k₂.ws (k₁.ws hs)
  have h3₂ : s₂.gpr .r3 = off base 0 := k₂.at (k₁.at h3)
  have h₃ : WP isa (.block (imm64 .r4 P.M.minv ++ ([.store .d .r4 wb P.sMi] : List Instr))) s₂ fun t =>
      t.mem = s₂.mem.writeW (off base P.sMi) P.M.minv ∧ Keep [.r4] s₂ t := by
    have a1 : P.sMi % 4 = 0 := by slot_omega
    have a2 : P.sMi + 8 ≤ size := by slot_omega
    refine WP.keep [.r4] ?_ rfl
    wsrun [imm64, stw (base := base) (size := size), hs₂, h3₂, a1, a2, exec_lis, exec_ori, exec_oris, movImm64_eq]
  refine WP.mono h₃ fun t ⟨m₃, k₃⟩ => ?_
  have O₃ : Outside base P.sMi 8 s₂.mem t.mem := by rw [m₃]; exact writeW_outside _ _ _ (by omega)
  refine ⟨⟨⟨⟨hM.n0, ?_, ?_, ?_, ?_, hM.inv, hM.red⟩, by rw [m₃, word_writeW_self]⟩, ?_, ?_⟩,
    (k₁.rk.trans k₂.rk).trans k₃.rk⟩
  · show P.sMo + 8 * P.M.n ≤ size; slot_omega
  · show P.sT + 8 * P.M.n ≤ size; slot_omega
  · show P.sMo + 8 * P.M.n ≤ P.sT ∨ P.sT + 8 * P.M.n ≤ P.sMo; slot_omega
  · show wordsVal t.mem base P.sMo P.M.n = m
    rw [O₃.wordsVal (by slot_omega) (by slot_omega), O₂.wordsVal (by slot_omega) (by slot_omega), e₁]; exact hM.val
  · rw [O₃.wordsVal (by slot_omega) (by slot_omega), e₂, O₁.wordsVal (by slot_omega) (by slot_omega)]
  · exact Unch.cover ((O₁.unch.trans O₂.unch).trans O₃.unch) (by cover_omega)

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
  obtain ⟨eL, eF, eG, eA, eB, eNF, eNG, eT, eM, eE, eW, eO, eI, eR⟩ := slots P
  have n2 := hL.n2; have n10 := hL.n10; have htb := hL.tbl; have hwk := hL.wk; have hck := hL.ck; have c4 := hL.ck4
  have tw := hL.tbl_wk
  have hsC : P.sC = P.sNF := rfl
  have eC : P.sC = P.tbl + 32 * P.M.n + 32 := by rw [hsC, eNF]
  have h3 : s.gpr .r3 = off base 0 := hs.at3
  obtain hm2' : m % 2 = 1 := by
    rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact absurd (hpr.eq_one_or_self_of_dvd 2 ⟨k, by omega⟩) (by omega)
    · omega
  obtain hCm : P.C < m := by rw [hC.C]; exact Nat.mod_lt _ (by omega)
  obtain hmP : m < 2 ^ (64 * P.M.n) := hM.val ▸ Proof.Mont.wordsVal_lt _ _ _ _
  obtain hmi : ((m : Int) * (P.M.minv.toNat : Int) + 1) % 2 ^ 64 = 0 := by exact_mod_cast hM.inv
  set X := wordsVal s.mem base P.base P.M.n with hXd
  rw [InvCfg.inv]
  refine WP.seq (WP.mono (head_ok hL hs.ws h3 hM) fun s₁ ⟨⟨M₁, x₁, U₁⟩, K₁⟩ => ?_)
  have hs₁ : Ws s₁ base 8192 := K₁.wsz hs.ws
  have h3₁ : s₁.gpr .r3 = off base 0 := by rw [K₁.gpr _ (by decide), h3]
  refine WP.seq (WP.mono (coreCall_ok hL hs₁ h3₁ M₁ x₁ hX hm2' (by omega) hC.B1 hC.B15)
    fun s₂ ⟨⟨F, U₂⟩, K₂⟩ => ?_)
  have K₁₂ : Rk powClob s s₂ := (K₁.mono (by decide)).trans K₂
  refine WP.seq (WP.mono (setConst_ok (hs.of_rk K₁₂).ws (hs.of_rk K₁₂).at3 (n := P.M.n) (o := P.sC) (x := P.C)
    (by slot_omega) (by omega)) fun s₃ ⟨O₃, eC₃, K₃⟩ => ?_)
  rw [← Proof.Mont.wordsVal_eq_val32] at eC₃
  have K₁₃ : Rk powClob s s₃ := K₁₂.trans K₃.rk
  have w₃ : Mont.WsReg s₃ base := hs.of_rk K₁₃
  have hMS : Mont.ModOk S.k S.m := by rw [hkS, hmS]; exact hMk
  refine WP.mono (Mont.mulCall_ok hMS w₃ (o := P.acc) (a := P.sA) (b := P.sC) (by rw [hkS]; exact hacc)
    (by rw [hkS]; slot_omega) (by rw [hkS]; slot_omega) (by rw [hkS, hmS, eC₃]; exact hCm)) fun t ⟨Kt, ltt, evt⟩ => ?_
  rw [hkS, hmS, eC₃, O₃.wordsVal (by slot_omega) (by slot_omega)] at evt
  rw [hkS, hmS] at ltt
  have Ut : Unch base [(P.acc, 8 * P.M.n), (Impl.Weierstrass.PPC64LE.Mont.own P.M.n, 64 * P.M.n)] s₃.mem t.mem := by
    have := Kt.mem; rw [hkS] at this; exact this
  refine ⟨K₁₃.trans (Kt.rk (rs := powClob)), Unch.cover (((U₁.trans U₂).trans O₃.unch).trans Ut)
    (by unfold invW; cover_omega), ltt, ?_⟩
  -- The arithmetic.
  set A := wordsVal s₂.mem base P.sA P.M.n with hAd
  set I := Divstep.invRun 60 m P.M.minv.toNat X P.B with hId
  obtain ha : Divstep.norm m (Divstep.invRunS 60 m P.M.minv.toNat X P.B).a = I.a :=
    Divstep.norm_invRunS (by decide) (by exact_mod_cast hm2') (by exact_mod_cast hpr.one_lt) hmi P.B
  obtain hfS : (Divstep.invRunS 60 m P.M.minv.toNat X P.B).f = I.f :=
    (Divstep.invRunS_rel (N := 60) (x := (X : Int)) (by exact_mod_cast hm2') (by omega) hmi P.B).2.1
  -- The divsteps end.
  obtain done : ∀ x : Int, 0 ≤ x → x < m → (Divstep.divsteps (60 * P.B) (1, m, x)).2.2 = 0 ∧
      (Divstep.divsteps (60 * P.B) (1, m, x)).2.1.natAbs = Int.gcd m x := fun x h0 h1 => by
    obtain hodd : (m : Int) % 2 = 1 := by exact_mod_cast hm2'
    obtain hmP := hM.val ▸ Proof.Mont.wordsVal_lt s.mem base P.M.mo P.M.n
    obtain hfn : (m : Int) < 2 ^ (64 * P.M.n) := by exact_mod_cast hmP
    exact Divstep.divsteps_modulus hodd h0 h1.le hfn hC.bound
  -- `x ≠ 0`: `f = ±1` and `x f a 2^(5 B) ≡ 1`.
  obtain spec : X ≠ 0 → (I.f = 1 ∨ I.f = -1) ∧ (X : Int) * (I.f * I.a) * 2 ^ ((64 - 60) * P.B) ≡ 1 [ZMOD m] :=
    fun hX0 => Divstep.invRun_spec (N := 60) (B := P.B) (by decide) (by exact_mod_cast hm2')
      (by exact_mod_cast hpr.one_lt) hmi (done X (by omega) (by exact_mod_cast hX)) (by
        rw [Int.gcd_natCast_natCast]
        exact hpr.coprime_of_lt (by omega) hX)
  obtain ⟨ef1, efm1, ez⟩ := F
  rw [ha] at ef1 efm1 ez
  rw [hfS] at ef1 efm1
  have hAm : ((A % m : Nat) : Int) ≡ A [ZMOD m] := by rw [Int.natCast_emod]; exact Int.mod_modEq _ _
  refine hT (K := 2 ^ (4 * P.B)) (f := 1) (a := A % m) (Cs := P.C) hm2 hR hX ?_ ?_ ?_ (by rw [evt, Nat.mod_mul_mod])
  · intro hX0
    obtain h := (Divstep.invRun_zero (N := 60) (p := m) (m := P.M.minv.toNat) (by omega) P.B).2
    exact ez (by rw [hId, hX0, Nat.cast_zero]; exact h)
  · intro hX0
    obtain ⟨hf, h⟩ := spec hX0
    rw [show (64 - 60) * P.B = 4 * P.B by omega] at h
    -- `A ≡ f a`.
    have hA : (A : Int) ≡ I.f * I.a [ZMOD m] := by
      rcases hf with h | h
      · rw [ef1 h, h, one_mul]
      · rw [efm1 h, h]
        exact (Int.modEq_iff_dvd.mpr ⟨-1, by ring⟩)
    have := (((hAm.trans hA).mul_left X).mul_right (2 ^ (4 * P.B))).trans h
    push_cast at this ⊢
    rw [one_mul]
    exact this
  · intro _
    rw [hC.C]; push_cast; rw [Int.emod_emod_of_dvd _ (dvd_refl _)]; ring_nf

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
  have K₀ := callEntry_rk s
  have hs₀ : Mont.WsReg s.callEntry base := hs.of_rk K₀
  refine WP.callOf (WP.mono (keepLr_ok hs₀.ws hs₀.at3 hsv4 hsv (Q := fun mem => Unch base ((sv, 8) :: invW P) s.mem mem ∧
      wordsVal mem base P.acc P.M.n < m ∧
      toM m (2 ^ (64 * P.M.n)) (wordsVal mem base P.acc P.M.n) =
        toM m (2 ^ (64 * P.M.n)) (wordsVal s.mem base P.base P.M.n) ^ (m - 2)) ?_)
    fun t ⟨l, q, k⟩ => ⟨l, (K₀.mono (by decide)).trans k, q⟩)
  intro s₁ k₁ O₁
  rw [State.callEntry_mem] at O₁
  obtain hX₁ : wordsVal s₁.mem base P.base P.M.n < m := by
    rw [O₁.wordsVal hsb.symm (by omega_arith)]; exact hX
  obtain hM₁ := hM.unch O₁.unch (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq]; omega) hn
  refine WP.mono (invPow_ok hpr hT hkS hmS hMk hL hacc htbl hm2 hR (hs₀.of_rk k₁) hM₁ hX₁ hC)
    fun s₂ ⟨K₂, U₂, lt₂, v₂⟩ => ⟨U₂.word hsW (by omega_arith), ⟨O₁.unch.trans U₂, lt₂, ?_⟩, K₂⟩
  rw [v₂, O₁.wordsVal hsb.symm (by omega_arith)]

/-- A prime modulus's inversion is sound. -/
theorem invSound_of_toM {m : Nat} [NeZero m] (hp : IsPrime m) (hT : InvToM m) : InvSound m :=
  fun hkS hmS hMk hL hacc htbl hm2 hR _ _ hs hM hX hC _ hsv4 hsv hsW hsb hsm =>
    invCall_ok hp hT hkS hmS hMk hL hacc htbl hm2 hR hs hM hX hC hsv4 hsv hsW hsb hsm

end VG.Proof.Weierstrass.PPC64LE
