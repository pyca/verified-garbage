module

public import VerifiedGarbage.Proof.Fe48.X86_64.P384C6Sel
public import VerifiedGarbage.Proof.Fe48.X86_64.P384C6Step
import VerifiedGarbage.Proof.Framework.Block

/-!
# P-384 on x86-64 with AVX512_IFMA: the six-base comb's 64 columns

The chain's lookup (`P384C6.lookup`) leaves the column's entry, or its negation, as the elements in lanes 2 and 3 of
the chain's slot `T` (`look_hold`); the loop then runs the 64 columns (`chain_run`).
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.P384C6

open VG VG.X86_64 VG.Impl.Fe48.X86_64.P384C6
open VG.Proof.P256.X86_64.Ifma VG.Proof.Fe48.X86_64.P384N
open VG.Proof.Bignum.X86_64.Ifma (qv)
open Fin.CommRing

/-! ## The table and the digits -/

/-- Entry `i`'s `x`: lane `i % 4` of row `i / 4`'s first slot, limbs in `[0, 5 U]`. -/
def tX (i : Nat) : EntS := ⟨32 + (tab.getD (i / 4) (0, 0)).1 / 32, i % 4, 5, 0⟩

/-- Entry `i`'s `n`: lane `i % 4` of row `i / 4`'s second slot, limbs in `[0, 7 U]`. -/
def tN (i : Nat) : EntS := ⟨32 + (tab.getD (i / 4) (0, 0)).2 / 32, i % 4, 7, 0⟩

/-- The table holds the entries `(X i, N i)`. -/
def Tab (s : State) (X N : Nat → Fin Spec.P384.p) : Prop :=
  ∀ i < 32, HdS U 0 8 s (tX i) (X i) ∧ HdS U 0 8 s (tN i) (N i)

/-- Column `c`'s digit byte. -/
def dg (s : State) (c : Nat) : Nat := (s.mem (s.gpr .rdi + BitVec.ofNat 64 (MK + c))).toNat

/-- The entry a digit `v` chooses: entry `v % 32`, negated below 32. -/
def entOf (X N : Nat → Fin Spec.P384.p) (v : Nat) : Fin Spec.P384.p × Fin Spec.P384.p :=
  (X (v % 32), if v < 32 then -N (v % 32) else N (v % 32))

/-! ## The lookup's index -/

theorem pre_eq : ∀ k < 64, (BitVec.ofNat 64 (64 - k) + BitVec.ofInt 64 (-2)) &&& BitVec.signExtend 64 (63 : BitVec 32) =
    BitVec.ofNat 64 ((126 - k) % 64) := by decide +kernel

theorem vmL_self (s : State) : vmL s s = s := rfl

theorem vmL_setReg {s t : State} (h : vmL s t = t) (r : Reg) (x : BitVec 64) : vmL s (t.setReg r x) = t.setReg r x := by
  rw [← h]; cases r <;> rfl

theorem vmL_setFlags {s t : State} (h : vmL s t = t) (c o z g : Option Bool) :
    vmL s (t.setFlags c o z g) = t.setFlags c o z g := by
  rw [← h]; rfl

/-- The lookup's first two instructions: `rcx` is the column `(126 - k) % 64`. -/
theorem pre_ok {s : State} {k : Nat} (hk : k < 64) (hbx : s.gpr .rbx = BitVec.ofNat 64 (64 - k)) :
    WP isa (.block [.lea .rcx { base := .rbx, disp := -2 }, .alu .and .rcx (.imm 63)]) s fun t =>
      t.gpr .rcx = BitVec.ofNat 64 ((126 - k) % 64) ∧ (∀ r, r ≠ .rcx → t.gpr r = s.gpr r) ∧ t.mem = s.mem ∧
      t.rd = s.rd ∧ t.wr = s.wr ∧ t.syms = s.syms ∧ t.kreg = s.kreg ∧ (∀ d q, qv t d q = qv s d q) ∧ vmL s t = t := by
  xrun [hbx, qv_setReg, qv_setFlags, setReg_kreg, setFlags_kreg, setReg_syms, setFlags_syms]
  refine ⟨?_, ?_, fun _ _ => trivial, ?_⟩
  · simp only [State.ea, hbx]
    exact pre_eq k hk
  · intro r h; simp only [h, ↓reduceIte]
  · exact vmL_setReg (vmL_setFlags (vmL_setReg (vmL_self s) _ _) _ _ _ _) _ _

theorem ea_dg {t : State} {c : Nat} (h : t.gpr .rcx = BitVec.ofNat 64 c) :
    t.ea dgM = t.gpr .rdi + BitVec.ofNat 64 (MK + c) := by
  simp only [State.ea, dgM, h]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofInt, MK]
  omega

/-- The chain's lookup, for the column `(126 - k) % 64`, with `rbx = 64 - k`. -/
theorem look_ok {s : State} {k : Nat} (hk : k < 64) (hbx : s.gpr .rbx = BitVec.ofNat 64 (64 - k))
    (hdr : InRegions (s.rd ++ s.wr) (s.gpr .rdi + BitVec.ofNat 64 (MK + (126 - k) % 64)) 1)
    (hdg : dg s ((126 - k) % 64) < 64) (hSel : SelOk s) (h4 : s.kreg .k4 = 4) (h5 : s.kreg .k5 = 8)
    (hR : LimbRd s 5344) :
    WP isa (lookup [.lea .rcx { base := .rbx, disp := -2 }, .alu .and .rcx (.imm 63)] 5344) s fun u =>
      u.rd = s.rd ∧ u.wr = s.wr ∧ u.syms = s.syms ∧ (∀ kr, kr ≠ .k7 → u.kreg kr = s.kreg kr) ∧
      (∀ r, scr r = false → u.gpr r = s.gpr r) ∧ vmL s u = u ∧ Out (s.gpr .rdi) 5344 8 s.mem u.mem ∧
      ∀ j < 8, ∀ q < 4, u.mem.readW (s.gpr .rdi + BitVec.ofNat 64 (5344 + 32 * j + 8 * q)) 64 =
        limbV s.mem (s.gpr .rdi) 5344 (dg s ((126 - k) % 64) % 32) (decide (dg s ((126 - k) % 64) < 32)) j q := by
  unfold lookup
  rw [List.append_assoc]
  refine WP.seq (WP.block_append_iff.2 (WP.mono (pre_ok hk hbx) fun t ⟨tc, tg, tm, td, tw, ty, tk, _, te⟩ => ?_))
  have hdi : t.gpr .rdi = s.gpr .rdi := tg _ (by decide)
  have hv : t.mem (t.ea dgM) = BitVec.ofNat 8 (dg s ((126 - k) % 64)) := by
    rw [ea_dg tc, tm, hdi, dg, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hsel : SelOk t := by
    obtain ⟨a, b⟩ := hSel
    exact ⟨fun i hi => by rw [ty, td, tw]; exact a i hi, fun i hi => by rw [ty, tm]; exact b i hi⟩
  refine WP.mono (WP.seq_iff.1 (lookup_ok hdg (by rw [ea_dg tc, td, tw, hdi]; exact hdr) hv hsel (by rw [tk]; exact h4)
    (by rw [tk]; exact h5) (by unfold SepOk; decide) (limbRd_congr hdi td tw hR))) fun u hu => WP.mono hu ?_
  rintro w ⟨wd, ww, wy, wk, wg, we, wO, wv⟩
  rw [tm, hdi] at wO wv
  refine ⟨wd.trans td, ww.trans tw, wy.trans ty, fun kr h => by rw [wk kr h, tk], fun r hr => ?_, vmL_trans te we, wO, wv⟩
  have : r ≠ .rax ∧ r ≠ .rcx ∧ r ≠ .rdx ∧ r ≠ .r9 ∧ r ≠ .r11 := by
    revert hr; cases r <;> decide
  rw [wg r this.1 this.2.1 this.2.2.1 this.2.2.2.1 this.2.2.2.2, tg r this.2.1]

/-! ## The lookup's elements -/

theorem numL_eq8 (f : Nat → Int) : numL f 8 =
    f 0 + 2 ^ 48 * (f 1 + 2 ^ 48 * (f 2 + 2 ^ 48 * (f 3 + 2 ^ 48 * (f 4 + 2 ^ 48 * (f 5 + 2 ^ 48 * (f 6 + 2 ^ 48 *
      (f 7 + 2 ^ 48 * 0))))))) := rfl

theorem numL_cg {f g : Nat → Int} (h : ∀ j < 8, f j = g j) : numL f 8 = numL g 8 := by
  rw [numL_eq8, numL_eq8, h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide),
    h 5 (by decide), h 6 (by decide), h 7 (by decide)]

theorem numL_sub8 (f g : Nat → Int) : numL (fun j => f j - g j) 8 = numL f 8 - numL g 8 := by
  rw [numL_eq8, numL_eq8, numL_eq8]; omega

/-- An element moved from `a` (in `s`) to `e` (in `u`), with bounds at least as wide. -/
theorem hdS_mv {s u : State} {a e : EntS} {x : Fin Spec.P384.p}
    (h : ∀ j < 8, pl 0 u (e.b + j) e.k = pl 0 s (a.b + j) a.k) (hhi : a.hi ≤ e.hi) (hlo : a.lo ≤ e.lo)
    (H : HdS U 0 8 s a x) : HdS U 0 8 u e x := by
  have hU : (0 : Int) ≤ U := Int.natCast_nonneg _
  refine ⟨fun j hj => ?_, ?_⟩
  · rw [h j hj]
    obtain ⟨l, r⟩ := H.bd j hj
    exact ⟨Int.le_trans (Int.neg_le_neg (Int.mul_le_mul_of_nonneg_right hlo hU)) l,
      Int.le_trans r (Int.mul_le_mul_of_nonneg_right hhi hU)⟩
  · rw [numL_cg h]; exact H.val

theorem tab_al1 : ∀ t < 8, (tab.getD t (0, 0)).1 % 32 = 0 ∧ 1024 ≤ (tab.getD t (0, 0)).1 ∧
    (tab.getD t (0, 0)).1 + 256 ≤ 8192 := by decide

theorem tab_al2 : ∀ t < 8, (tab.getD t (0, 0)).2 % 32 = 0 ∧ 1024 ≤ (tab.getD t (0, 0)).2 ∧
    (tab.getD t (0, 0)).2 + 256 ≤ 8192 := by decide

/-- Which entries of the chain's elements the lookup keeps: all but `T`'s lanes 2 and 3. -/
def KeptE (e : EntS) : Prop :=
  32 ≤ e.b ∧ e.k < 4 ∧ (e.b = 199 ∧ e.k < 2 ∨ 32 * (e.b + 8 - 32) ≤ 5344 ∨ 5600 ≤ 32 * (e.b - 32)) ∧
    32 * (e.b + 8 - 32) ≤ 8192

instance (e : EntS) : Decidable (KeptE e) := by unfold KeptE; infer_instance

theorem chK_kept : ∀ i < 16, i ≠ 2 → i ≠ 3 → KeptE (chK.getD i .zero) := by decide

theorem toInt_sub_sm {a b : BitVec 64} (ha : -2 ^ 60 ≤ a.toInt ∧ a.toInt ≤ 2 ^ 60)
    (hb : -2 ^ 60 ≤ b.toInt ∧ b.toInt ≤ 2 ^ 60) : (a - b).toInt = a.toInt - b.toInt := by
  rw [BitVec.toInt_sub]
  exact Int.bmod_eq_of_le_mul_two (by omega) (by omega)

theorem fin_zero_sub {m : Nat} [NeZero m] (x : Fin m) : 0 - x = -x := zero_sub x

theorem U_eq : (U : Int) = 2 ^ 48 + 2 ^ 45 := by decide

section Look
variable {s u : State} {v : Nat}
  (hd : u.gpr .rdi = s.gpr .rdi) (hO : Out (s.gpr .rdi) 5344 8 s.mem u.mem)
  (hw : ∀ j < 8, ∀ q < 4, u.mem.readW (s.gpr .rdi + BitVec.ofNat 64 (5344 + 32 * j + 8 * q)) 64 =
    limbV s.mem (s.gpr .rdi) 5344 (v % 32) (decide (v < 32)) j q)
include hd hw

theorem pl_T {j q : Nat} (hj : j < 8) (hq : q < 4) :
    pl 0 u (199 + j) q = (limbV s.mem (s.gpr .rdi) 5344 (v % 32) (decide (v < 32)) j q).toInt := by
  rw [pl_slotA 0 u (by omega), hd, show 0 + 32 * (199 + j - 32) + 8 * q = 5344 + 32 * j + 8 * q by omega, hw j hj q hq]

include hO in
theorem pl_kept {e : EntS} (he : KeptE e) {j : Nat} (hj : j < 8) : pl 0 u (e.b + j) e.k = pl 0 s (e.b + j) e.k := by
  obtain ⟨hb, hk, hc, hz⟩ := he
  rcases hc with ⟨h199, hk2⟩ | hc
  · rw [h199, pl_T hd hw hj hk, pl_slotA 0 s (by omega)]
    simp only [limbV, show e.k ≠ 2 by omega, show e.k ≠ 3 by omega, ↓reduceIte]
    rw [show 0 + 32 * (199 + j - 32) + 8 * e.k = 5344 + 32 * j + 8 * e.k by omega]
  · rw [pl_slotA 0 u (by omega), pl_slotA 0 s (by omega), hd]
    exact congrArg _ (readW_off hO (by decide) (by decide) (by omega) (by omega))

include hO in
/-- After the lookup of the digit `v`, the chain's elements hold its entry in `T`'s lanes 2 and 3. -/
theorem look_hold (hv : v < 64) {I X N : Nat → Fin Spec.P384.p} (hH : HoldsS U 0 8 s chK I) (h13 : I 13 = 0)
    (hT : Tab s X N) :
    HoldsS U 0 8 u chK fun i => if i = 2 then (entOf X N v).1 else if i = 3 then (entOf X N v).2 else I i := by
  intro i hi
  have hi16 : i < 16 := hi
  obtain ⟨tx, tn⟩ := hT (v % 32) (Nat.mod_lt _ (by decide))
  obtain ⟨a1, -, -⟩ := tab_al1 (v % 32 / 4) (by omega)
  obtain ⟨a2, -, -⟩ := tab_al2 (v % 32 / 4) (by omega)
  by_cases e2 : i = 2
  · subst e2
    simp only [↓reduceIte, entOf]
    refine hdS_mv (a := tX (v % 32)) (fun j hj => ?_) (Int.le_refl _) (Int.le_refl _) tx
    show pl 0 u (199 + j) 2 = _
    rw [pl_T hd hw hj (show 2 < 4 by decide), pl_slotA 0 s (by simp only [tX]; omega)]
    simp only [limbV, ↓reduceIte, tX]
    rw [show 0 + 32 * (32 + (tab.getD (v % 32 / 4) (0, 0)).1 / 32 + j - 32) + 8 * (v % 32 % 4) =
      (tab.getD (v % 32 / 4) (0, 0)).1 + 32 * j + 8 * (v % 32 % 4) by omega]
  by_cases e3 : i = 3
  · subst e3
    simp only [show (3 : Nat) ≠ 2 by decide, ↓reduceIte, entOf]
    have pN : ∀ j < 8, pl 0 s ((tN (v % 32)).b + j) (tN (v % 32)).k =
        (s.mem.readW (s.gpr .rdi + BitVec.ofNat 64 ((tab.getD (v % 32 / 4) (0, 0)).2 + 32 * j + 8 * (v % 32 % 4))) 64).toInt :=
      fun j _ => by
        rw [pl_slotA 0 s (by simp only [tN]; omega)]
        simp only [tN]
        rw [show 0 + 32 * (32 + (tab.getD (v % 32 / 4) (0, 0)).2 / 32 + j - 32) + 8 * (v % 32 % 4) =
          (tab.getD (v % 32 / 4) (0, 0)).2 + 32 * j + 8 * (v % 32 % 4) by omega]
    by_cases hn : v < 32
    · simp only [hn, ↓reduceIte]
      have hB := hH 13 (by decide)
      simp only [chK, List.getD_cons_succ, List.getD_cons_zero, h13] at hB
      have hU := U_eq
      have e : ∀ j < 8, pl 0 u (199 + j) 3 = pl 0 s (60 + j) 1 - pl 0 s ((tN (v % 32)).b + j) (tN (v % 32)).k := by
        intro j hj
        rw [pl_T hd hw hj (show 3 < 4 by decide), pN j hj, pl_slotA 0 s (show 32 ≤ 60 + j by omega)]
        simp only [limbV, show (3 : Nat) ≠ 2 by decide, ↓reduceIte, hn, decide_true]
        rw [show 0 + 32 * (60 + j - 32) + 8 * 1 = CS + 8 + 32 * j by simp only [CS]; omega]
        obtain ⟨b1, b2⟩ : -((-7 : Int) * U) ≤ pl 0 s (60 + j) 1 ∧ pl 0 s (60 + j) 1 ≤ 8 * U := hB.bd j hj
        obtain ⟨n1, n2⟩ : -((0 : Int) * U) ≤ pl 0 s ((tN (v % 32)).b + j) (tN (v % 32)).k ∧
          pl 0 s ((tN (v % 32)).b + j) (tN (v % 32)).k ≤ 7 * U := tn.bd j hj
        rw [pN j hj] at n1 n2
        rw [pl_slotA 0 s (show 32 ≤ 60 + j by omega),
          show 0 + 32 * (60 + j - 32) + 8 * 1 = CS + 8 + 32 * j by simp only [CS]; omega] at b1 b2
        refine toInt_sub_sm ?_ ?_ <;> omega
      refine ⟨fun j hj => ?_, ?_⟩
      · show _ ≤ pl 0 u (199 + j) 3 ∧ pl 0 u (199 + j) 3 ≤ _
        rw [e j hj]
        obtain ⟨b1, b2⟩ : -((-7 : Int) * U) ≤ pl 0 s (60 + j) 1 ∧ pl 0 s (60 + j) 1 ≤ 8 * U := hB.bd j hj
        obtain ⟨n1, n2⟩ : -((0 : Int) * U) ≤ pl 0 s ((tN (v % 32)).b + j) (tN (v % 32)).k ∧
          pl 0 s ((tN (v % 32)).b + j) (tN (v % 32)).k ≤ 7 * U := tn.bd j hj
        show -((0 : Int) * U) ≤ _ ∧ _ ≤ 8 * (U : Int)
        constructor <;> omega
      · show ofI _ (numL (fun j => pl 0 u (199 + j) 3) 8) = _
        rw [numL_cg e, numL_sub8, ofI_sub, hB.val, tn.val]
        exact fin_zero_sub _
    · simp only [hn, ↓reduceIte]
      refine hdS_mv (a := tN (v % 32)) (fun j hj => ?_) (show (7 : Int) ≤ 8 by decide) (Int.le_refl _) tn
      show pl 0 u (199 + j) 3 = _
      rw [pl_T hd hw hj (show 3 < 4 by decide), pN j hj]
      simp only [limbV, show (3 : Nat) ≠ 2 by decide, ↓reduceIte, hn, decide_false, Bool.false_eq_true]
  · simp only [e2, e3, ↓reduceIte]
    exact hdS_mv (fun j hj => pl_kept hd hO hw (chK_kept i hi16 e2 e3) hj) (Int.le_refl _) (Int.le_refl _) (hH i hi)

end Look

end VG.Proof.Fe48.X86_64.P384C6
