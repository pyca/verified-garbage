module

public import VerifiedGarbage.Proof.Fe48.X86_64.P521C6Sel
public import VerifiedGarbage.Proof.Fe48.X86_64.P521C6Step
public import VerifiedGarbage.Proof.Fe48.X86_64.P521C6Math
import VerifiedGarbage.Proof.Framework.Block
public import VerifiedGarbage.Proof.Weierstrass.Unch

/-!
# P-521 on x86-64 with AVX512_IFMA: the six-base comb's 87 columns

The chain's lookup (`P384C6.lookup`) leaves the column's entry, or its negation, as the elements in lanes 2 and 3 of
the chain's slot `T` (`look_hold`); the loop then runs the 87 columns (`chain_run`).
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.P521C6

open VG VG.X86_64 VG.Impl.Fe48.X86_64.P521C6
open VG.Proof.P256.X86_64.Ifma VG.Proof.Fe48.X86_64.P521W
open VG.Proof.Bignum.X86_64.Ifma (qv)
open Fin.CommRing
open VG.Proof.Weierstrass (Unch)
open VG.Proof.Mont (ofs)

variable {m : Nat} [NeZero m]

/-! ## The table and the digits -/

/-- Entry `i`'s `x`: lane `i % 4` of row `i / 4`'s first slot, limbs in `[0, Yo UW j]`. -/
def tX (i : Nat) : EntS := ⟨32 + (tab.getD (i / 4) (0, 0)).1 / 32, i % 4, 16777217, 0⟩

/-- Entry `i`'s `n`: lane `i % 4` of row `i / 4`'s second slot, limbs in `[0, Yo UW j]`. -/
def tN (i : Nat) : EntS := ⟨32 + (tab.getD (i / 4) (0, 0)).2 / 32, i % 4, 16777217, 0⟩

/-- The table holds the entries `(X i, N i)`. -/
def Tab (s : State) (X N : Nat → Fin m) : Prop :=
  ∀ i < 32, HdW UW 0 11 s (tX i) (X i) ∧ HdW UW 0 11 s (tN i) (N i)

/-- Column `c`'s digit byte. -/
def dg (s : State) (c : Nat) : Nat := (s.mem (s.gpr .rdi + BitVec.ofNat 64 (MK + c))).toNat

/-- The entry a digit `v` chooses: entry `v % 32`, negated below 32. -/
def entOf (X N : Nat → Fin m) (v : Nat) : Fin m × Fin m :=
  (X (v % 32), if v < 32 then -N (v % 32) else N (v % 32))

/-! ## The lookup's index -/

/-- The lookup's index: column `rbx - 2`, or `86` for `rbx = 1`. -/
def preC : List Instr :=
  [.lea .rcx { base := .rbx, disp := -2 }, .mov .rdx (.reg .rcx), .shift .sar .rdx 63, .alu .and .rdx (.imm 87),
   .alu .add .rcx (.reg .rdx)]

theorem pre_eq : ∀ k < 87, (BitVec.ofNat 64 (87 - k) + BitVec.ofInt 64 (-2)) +
    ((BitVec.ofNat 64 (87 - k) + BitVec.ofInt 64 (-2)).sshiftRight 63 &&& BitVec.signExtend 64 (87 : BitVec 32)) =
    BitVec.ofNat 64 ((172 - k) % 87) := by decide +kernel

theorem vmL_self (s : State) : vmL s s = s := rfl

theorem vmL_setReg {s t : State} (h : vmL s t = t) (r : Reg) (x : BitVec 64) : vmL s (t.setReg r x) = t.setReg r x := by
  rw [← h]; cases r <;> rfl

theorem vmL_setFlags {s t : State} (h : vmL s t = t) (c o z g : Option Bool) :
    vmL s (t.setFlags c o z g) = t.setFlags c o z g := by
  rw [← h]; rfl

/-- The lookup's index: `rcx` is the column `(172 - k) % 87`. -/
theorem pre_ok {s : State} {k : Nat} (hk : k < 87) (hbx : s.gpr .rbx = BitVec.ofNat 64 (87 - k)) :
    WP isa (.block preC) s fun t =>
      t.gpr .rcx = BitVec.ofNat 64 ((172 - k) % 87) ∧ (∀ r, r ≠ .rcx → r ≠ .rdx → t.gpr r = s.gpr r) ∧ t.mem = s.mem ∧
      t.rd = s.rd ∧ t.wr = s.wr ∧ t.syms = s.syms ∧ t.kreg = s.kreg ∧ (∀ d q, qv t d q = qv s d q) ∧ vmL s t = t := by
  unfold preC
  xrun [hbx, qv_setReg, qv_setFlags, setReg_kreg, setFlags_kreg, setReg_syms, setFlags_syms]
  refine ⟨?_, ?_, fun _ _ => trivial, ?_⟩
  · simp only [State.ea, hbx]
    exact pre_eq k hk
  · intro r h1 h2; simp only [h1, h2, ↓reduceIte]
  · exact vmL_setReg (vmL_setFlags (vmL_setReg (vmL_setFlags (vmL_setReg (vmL_setFlags (vmL_setReg
      (vmL_setReg (vmL_self s) _ _) _ _) _ _ _ _) _ _) _ _ _ _) _ _) _ _ _ _) _ _

theorem ea_dg {t : State} {c : Nat} (h : t.gpr .rcx = BitVec.ofNat 64 c) :
    t.ea dgM = t.gpr .rdi + BitVec.ofNat 64 (MK + c) := by
  simp only [State.ea, dgM, h]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofInt, MK]
  omega

/-- The chain's lookup, for the column `(172 - k) % 87`, with `rbx = 87 - k`. -/
theorem look_ok {s : State} {k : Nat} (hk : k < 87) (hbx : s.gpr .rbx = BitVec.ofNat 64 (87 - k))
    (hdr : InRegions (s.rd ++ s.wr) (s.gpr .rdi + BitVec.ofNat 64 (MK + (172 - k) % 87)) 1)
    (hdg : dg s ((172 - k) % 87) < 64) (hSel : SelOk s) (h45 : K45 s)
    (hR : LimbRd s 12224) :
    WP isa (lookup preC 12224) s fun u =>
      u.rd = s.rd ∧ u.wr = s.wr ∧ u.syms = s.syms ∧ (∀ kr, kr ≠ .k7 → u.kreg kr = s.kreg kr) ∧
      (∀ r, scr r = false → u.gpr r = s.gpr r) ∧ vmL s u = u ∧ Out (s.gpr .rdi) 12224 11 s.mem u.mem ∧
      ∀ j < 11, ∀ q < 4, u.mem.readW (s.gpr .rdi + BitVec.ofNat 64 (12224 + 32 * j + 8 * q)) 64 =
        limbV s.mem (s.gpr .rdi) 12224 (dg s ((172 - k) % 87) % 32) (decide (dg s ((172 - k) % 87) < 32)) j q := by
  unfold lookup
  rw [List.append_assoc]
  refine WP.seq (WP.block_append_iff.2 (WP.mono (pre_ok hk hbx) fun t ⟨tc, tg, tm, td, tw, ty, tk, _, te⟩ => ?_))
  have hdi : t.gpr .rdi = s.gpr .rdi := tg _ (by decide) (by decide)
  have hv : t.mem (t.ea dgM) = BitVec.ofNat 8 (dg s ((172 - k) % 87)) := by
    rw [ea_dg tc, tm, hdi, dg, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hsel : SelOk t := by
    obtain ⟨a, b⟩ := hSel
    have t10 : t.gpr .r10 = s.gpr .r10 := tg _ (by decide) (by decide)
    exact ⟨fun i hi => by rw [t10, td, tw]; exact a i hi, fun i hi => by rw [t10, tm]; exact b i hi⟩
  refine WP.mono (WP.seq_iff.1 (lookup_ok hdg (by rw [ea_dg tc, td, tw, hdi]; exact hdr) hv hsel (h45.of_eq (by rw [tk]) (by rw [tk]))
    (by unfold SepOk; decide) (limbRd_congr hdi td tw hR))) fun u hu => WP.mono hu ?_
  rintro w ⟨wd, ww, wy, wk, wg, we, wO, wv⟩
  rw [tm, hdi] at wO wv
  refine ⟨wd.trans td, ww.trans tw, wy.trans ty, fun kr h => by rw [wk kr h, tk], fun r hr => ?_, vmL_trans te we, wO, wv⟩
  have : r ≠ .rax ∧ r ≠ .rcx ∧ r ≠ .rdx ∧ r ≠ .r9 ∧ r ≠ .r11 := by
    revert hr; cases r <;> decide
  rw [wg r this.1 this.2.1 this.2.2.1 this.2.2.2.1 this.2.2.2.2, tg r this.2.1 this.2.2.1]

/-! ## The lookup's elements -/

theorem numL_cg {f g : Nat → Int} {n : Nat} (h : ∀ j < n, f j = g j) : numL f n = numL g n :=
  sumL_congr fun r hr => h r (List.mem_range.1 hr)

theorem numL_sub (f g : Nat → Int) (n : Nat) : numL (fun j => f j - g j) n = numL f n - numL g n := by
  have h := sumL_lin f g (-1) (wds n) (List.range n)
  unfold numL
  rw [show (fun j => f j - g j) = fun r => f r + -1 * g r from funext fun _ => by omega, h]
  omega

/-- An element moved from `a` (in `s`) to `e` (in `u`), with bounds at least as wide. -/
theorem hdW_mv {s u : State} {a e : EntS} {x : Fin m}
    (h : ∀ j < 11, pl 0 u (e.b + j) e.k = pl 0 s (a.b + j) a.k) (hhi : a.hi ≤ e.hi) (hlo : a.lo ≤ e.lo)
    (H : HdW UW 0 11 s a x) : HdW UW 0 11 u e x := by
  refine ⟨fun j hj => ?_, ?_⟩
  · rw [h j hj]
    obtain ⟨l, r⟩ := H.bd j hj
    exact ⟨Int.le_trans (Int.neg_le_neg (Int.mul_le_mul_of_nonneg_right hlo (Int.natCast_nonneg _))) l,
      Int.le_trans r (Int.mul_le_mul_of_nonneg_right hhi (Int.natCast_nonneg _))⟩
  · rw [numL_cg h]; exact H.val

theorem tab_al1 : ∀ t < 8, (tab.getD t (0, 0)).1 % 32 = 0 ∧ 1024 ≤ (tab.getD t (0, 0)).1 ∧
    (tab.getD t (0, 0)).1 + 352 ≤ 16384 := by decide

theorem tab_al2 : ∀ t < 8, (tab.getD t (0, 0)).2 % 32 = 0 ∧ 1024 ≤ (tab.getD t (0, 0)).2 ∧
    (tab.getD t (0, 0)).2 + 352 ≤ 16384 := by decide

/-- Which entries of the chain's elements the lookup keeps: all but `T`'s lanes 2 and 3. -/
def KeptE (e : EntS) : Prop :=
  32 ≤ e.b ∧ e.k < 4 ∧ (e.b = 414 ∧ e.k < 2 ∨ 32 * (e.b + 11 - 32) ≤ 12224 ∨ 12576 ≤ 32 * (e.b - 32)) ∧
    32 * (e.b + 11 - 32) ≤ 16384

instance (e : EntS) : Decidable (KeptE e) := by unfold KeptE; infer_instance

theorem chK_kept : ∀ i < 16, i ≠ 2 → i ≠ 3 → KeptE (chK.getD i .zero) := by decide

theorem toInt_sub_sm {a b : BitVec 64} (ha : -2 ^ 60 ≤ a.toInt ∧ a.toInt ≤ 2 ^ 60)
    (hb : -2 ^ 60 ≤ b.toInt ∧ b.toInt ≤ 2 ^ 60) : (a - b).toInt = a.toInt - b.toInt := by
  rw [BitVec.toInt_sub]
  exact Int.bmod_eq_of_le_mul_two (by omega) (by omega)

theorem fin_zero_sub {m : Nat} [NeZero m] (x : Fin m) : 0 - x = -x := zero_sub x

theorem UW_le : ∀ j < 11, UW j ≤ 2 ^ 24 := by decide

section Look
variable {s u : State} {v : Nat}
  (hd : u.gpr .rdi = s.gpr .rdi) (hO : Out (s.gpr .rdi) 12224 11 s.mem u.mem)
  (hw : ∀ j < 11, ∀ q < 4, u.mem.readW (s.gpr .rdi + BitVec.ofNat 64 (12224 + 32 * j + 8 * q)) 64 =
    limbV s.mem (s.gpr .rdi) 12224 (v % 32) (decide (v < 32)) j q)
include hd hw

theorem pl_T {j q : Nat} (hj : j < 11) (hq : q < 4) :
    pl 0 u (414 + j) q = (limbV s.mem (s.gpr .rdi) 12224 (v % 32) (decide (v < 32)) j q).toInt := by
  rw [pl_slotA 0 u (by omega), hd, show 0 + 32 * (414 + j - 32) + 8 * q = 12224 + 32 * j + 8 * q by omega, hw j hj q hq]

include hO in
theorem pl_kept {e : EntS} (he : KeptE e) {j : Nat} (hj : j < 11) : pl 0 u (e.b + j) e.k = pl 0 s (e.b + j) e.k := by
  obtain ⟨hb, hk, hc, hz⟩ := he
  rcases hc with ⟨h414, hk2⟩ | hc
  · rw [h414, pl_T hd hw hj hk, pl_slotA 0 s (by omega)]
    simp only [limbV, show e.k ≠ 2 by omega, show e.k ≠ 3 by omega, ↓reduceIte]
    rw [show 0 + 32 * (414 + j - 32) + 8 * e.k = 12224 + 32 * j + 8 * e.k by omega]
  · rw [pl_slotA 0 u (by omega), pl_slotA 0 s (by omega), hd]
    exact congrArg _ (readW_off hO (by decide) (by decide) (by omega) (by omega))

include hO in
/-- After the lookup of the digit `v`, the chain's elements hold its entry in `T`'s lanes 2 and 3. -/
theorem look_hold (hv : v < 64) {I X N : Nat → Fin m} (hH : HoldsW UW 0 11 s chK I) (h13 : I 13 = 0)
    (hT : Tab s X N) :
    HoldsW UW 0 11 u chK fun i => if i = 2 then (entOf X N v).1 else if i = 3 then (entOf X N v).2 else I i := by
  intro i hi
  have hi16 : i < 16 := hi
  obtain ⟨tx, tn⟩ := hT (v % 32) (Nat.mod_lt _ (by decide))
  obtain ⟨a1, -, -⟩ := tab_al1 (v % 32 / 4) (by omega)
  obtain ⟨a2, -, -⟩ := tab_al2 (v % 32 / 4) (by omega)
  by_cases e2 : i = 2
  · subst e2
    simp only [↓reduceIte, entOf]
    refine hdW_mv (a := tX (v % 32)) (fun j hj => ?_) (Int.le_refl _) (Int.le_refl _) tx
    show pl 0 u (414 + j) 2 = _
    rw [pl_T hd hw hj (show 2 < 4 by decide), pl_slotA 0 s (by simp only [tX]; omega)]
    simp only [limbV, ↓reduceIte, tX]
    rw [show 0 + 32 * (32 + (tab.getD (v % 32 / 4) (0, 0)).1 / 32 + j - 32) + 8 * (v % 32 % 4) =
      (tab.getD (v % 32 / 4) (0, 0)).1 + 32 * j + 8 * (v % 32 % 4) by omega]
  by_cases e3 : i = 3
  · subst e3
    simp only [show (3 : Nat) ≠ 2 by decide, ↓reduceIte, entOf]
    have pN : ∀ j < 11, pl 0 s ((tN (v % 32)).b + j) (tN (v % 32)).k =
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
      have e : ∀ j < 11, pl 0 u (414 + j) 3 = pl 0 s (147 + j) 1 - pl 0 s ((tN (v % 32)).b + j) (tN (v % 32)).k := by
        intro j hj
        rw [pl_T hd hw hj (show 3 < 4 by decide), pN j hj, pl_slotA 0 s (show 32 ≤ 147 + j by omega)]
        simp only [limbV, show (3 : Nat) ≠ 2 by decide, ↓reduceIte, hn, decide_true]
        rw [show 0 + 32 * (147 + j - 32) + 8 * 1 = CS + 8 + 32 * j by simp only [CS]; omega]
        have hU := UW_le j hj
        obtain ⟨b1, b2⟩ : -((-134217727 : Int) * UW j) ≤ pl 0 s (147 + j) 1 ∧ pl 0 s (147 + j) 1 ≤ 134217728 * UW j :=
          hB.bd j hj
        obtain ⟨n1, n2⟩ : -((0 : Int) * UW j) ≤ pl 0 s ((tN (v % 32)).b + j) (tN (v % 32)).k ∧
          pl 0 s ((tN (v % 32)).b + j) (tN (v % 32)).k ≤ 16777217 * UW j := tn.bd j hj
        rw [pN j hj] at n1 n2
        rw [pl_slotA 0 s (show 32 ≤ 147 + j by omega),
          show 0 + 32 * (147 + j - 32) + 8 * 1 = CS + 8 + 32 * j by simp only [CS]; omega] at b1 b2
        refine toInt_sub_sm ?_ ?_ <;> omega
      refine ⟨fun j hj => ?_, ?_⟩
      · show _ ≤ pl 0 u (414 + j) 3 ∧ pl 0 u (414 + j) 3 ≤ _
        rw [e j hj]
        have hU := UW_le j hj
        obtain ⟨b1, b2⟩ : -((-134217727 : Int) * UW j) ≤ pl 0 s (147 + j) 1 ∧ pl 0 s (147 + j) 1 ≤ 134217728 * UW j :=
          hB.bd j hj
        obtain ⟨n1, n2⟩ : -((0 : Int) * UW j) ≤ pl 0 s ((tN (v % 32)).b + j) (tN (v % 32)).k ∧
          pl 0 s ((tN (v % 32)).b + j) (tN (v % 32)).k ≤ 16777217 * UW j := tn.bd j hj
        show -((0 : Int) * UW j) ≤ _ ∧ _ ≤ 134217728 * (UW j : Int)
        constructor <;> omega
      · show ofI _ (numL (fun j => pl 0 u (414 + j) 3) 11) = _
        rw [numL_cg e, numL_sub, ofI_sub, hB.val, tn.val]
        exact fin_zero_sub _
    · simp only [hn, ↓reduceIte]
      refine hdW_mv (a := tN (v % 32)) (fun j hj => ?_) (show (16777217 : Int) ≤ 134217728 by decide) (Int.le_refl _) tn
      show pl 0 u (414 + j) 3 = _
      rw [pl_T hd hw hj (show 3 < 4 by decide), pN j hj]
      simp only [limbV, show (3 : Nat) ≠ 2 by decide, ↓reduceIte, hn, decide_false, Bool.false_eq_true]
  · simp only [e2, e3, ↓reduceIte]
    exact hdW_mv (fun j hj => pl_kept hd hO hw (chK_kept i hi16 e2 e3) hj) (Int.le_refl _) (Int.le_refl _) (hH i hi)

end Look

/-! ## What the chain keeps -/

/-- From the chain's start `s₀` to `s`, only the vector registers, the scratch registers and `rbx`, the flags, `k6`,
`k7` and the parts `zCh` of the working space changed. -/
structure CF (s₀ s : State) : Prop where
  eq : vmL s₀ s = s
  gpr : ∀ r, scr r = false → r ≠ .rbx → s.gpr r = s₀.gpr r
  kreg : ∀ k, k ≠ .k6 → k ≠ .k7 → s.kreg k = s₀.kreg k
  mem : Unch (s₀.gpr .rdi) zCh s₀.mem s.mem

theorem CF.rd {s₀ s : State} (h : CF s₀ s) : s.rd = s₀.rd := by rw [← h.eq]; rfl
theorem CF.wr {s₀ s : State} (h : CF s₀ s) : s.wr = s₀.wr := by rw [← h.eq]; rfl
theorem CF.syms {s₀ s : State} (h : CF s₀ s) : s.syms = s₀.syms := by rw [← h.eq]; rfl
theorem CF.rdi {s₀ s : State} (h : CF s₀ s) : s.gpr .rdi = s₀.gpr .rdi := h.gpr .rdi rfl (by decide)

theorem CF.refl (s : State) : CF s s := ⟨rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, Unch.refl _ _ _⟩

theorem CF.vsL {s₀ s t : State} (h : CF s₀ s) (h' : VsL parCh s t) : CF s₀ t := by
  refine ⟨vmL_trans h.eq h'.eq, fun r hr hb => (h'.gpr r hr).trans (h.gpr r hr hb),
    fun k h6 h7 => (h'.kreg k h6 h7).trans (h.kreg k h6 h7), fun x hx => ?_⟩
  rw [h'.mem x (by rw [h.rdi]; exact hx), h.mem x hx]

/-- A limb outside the parts `zs` keeps its value. -/
theorem pl_unch {s u : State} {zs : List (Nat × Nat)} (hd : u.gpr .rdi = s.gpr .rdi)
    (hm : Unch (s.gpr .rdi) zs s.mem u.mem) {p k : Nat} (hp : 32 ≤ p)
    (hz : ∀ w ∈ zs, 32 * (p - 32) + 8 * k + 8 ≤ w.1 ∨ w.1 + w.2 ≤ 32 * (p - 32) + 8 * k)
    (hb : 32 * (p - 32) + 8 * k + 8 ≤ 2 ^ 64) : pl 0 u p k = pl 0 s p k := by
  rw [pl_slotA 0 u hp, pl_slotA 0 s hp, hd, Nat.zero_add]
  exact congrArg _ (hm.word (d := 32 * (p - 32) + 8 * k) hz hb)

/-- An element outside the parts `zs`. -/
def OutZ (zs : List (Nat × Nat)) (e : EntS) : Prop :=
  32 ≤ e.b ∧ e.k < 4 ∧ e.b < 2 ^ 20 ∧ ∀ w ∈ zs, 32 * (e.b + 11 - 32) ≤ w.1 ∨ w.1 + w.2 ≤ 32 * (e.b - 32)

instance (zs : List (Nat × Nat)) (e : EntS) : Decidable (OutZ zs e) := by unfold OutZ; infer_instance

theorem hdW_unch {s u : State} {zs : List (Nat × Nat)} (hd : u.gpr .rdi = s.gpr .rdi)
    (hm : Unch (s.gpr .rdi) zs s.mem u.mem) {e : EntS} (he : OutZ zs e) {x : Fin m}
    (H : HdW UW 0 11 s e x) : HdW UW 0 11 u e x := by
  obtain ⟨hb, hk, hl, hz⟩ := he
  refine hdW_mv (fun j hj => pl_unch hd hm (by omega) (fun w hw => ?_) (by omega)) (Int.le_refl _) (Int.le_refl _) H
  have := hz w hw
  omega

theorem tab_out : ∀ i < 32, OutZ zCh (tX i) ∧ OutZ zCh (tN i) := by decide

/-- The static of the lookup's rows lies past the working space. -/
def SelSep (s : State) : Prop :=
  ∀ i < 256, 16384 ≤ ofs (s.gpr .rdi) (s.gpr .r10 + BitVec.ofNat 64 (selOff + i))

/-- What the chain reads and does not change: the lookup's rows, the table, the digits, `k4` and `k5`. -/
structure Fix (s : State) (X N : Nat → Fin m) : Prop where
  sel : SelOk s
  tab : Tab s X N
  rd : LimbRd s 12224
  k45 : K45 s
  dgs : ∀ c < 87, dg s c < 64 ∧ InRegions (s.rd ++ s.wr) (s.gpr .rdi + BitVec.ofNat 64 (MK + c)) 1

theorem CF.dgEq {s₀ s : State} (h : CF s₀ s) {c : Nat} (hc : c < 87) : dg s c = dg s₀ c := by
  unfold dg
  rw [h.rdi, h.mem.byte (d := MK + c) (fun w hw => by
    simp only [zCh, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [MK] <;> omega) (by simp only [MK]; omega)]

theorem CF.fix {s₀ s : State} (h : CF s₀ s) (hs : SelSep s₀) {X N : Nat → Fin m} (hF : Fix s₀ X N) :
    Fix s X N := by
  obtain ⟨⟨sa, sb⟩, ht, hr, h45, hdg⟩ := hF
  have h10 : s.gpr .r10 = s₀.gpr .r10 := h.gpr _ rfl (by decide)
  refine ⟨⟨fun t ht' => ?_, fun i hi => ?_⟩, fun i hi => ?_, limbRd_congr h.rdi h.rd h.wr hr,
    h45.of_eq (h.kreg _ (by decide) (by decide)) (h.kreg _ (by decide) (by decide)),
    fun c hc => ?_⟩
  · rw [h10, h.rd, h.wr]; exact sa t ht'
  · rw [h10, ← sb i hi]
    refine Mem.readW_congr fun b hb => h.mem.far fun w hw => ?_
    have := hs (8 * i + b) (by omega)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, ← Nat.add_assoc] at *
    simp only [zCh, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · obtain ⟨a, b⟩ := ht i hi
    obtain ⟨oa, ob⟩ := tab_out i hi
    exact ⟨hdW_unch h.rdi h.mem oa a, hdW_unch h.rdi h.mem ob b⟩
  · rw [h.dgEq hc, h.rd, h.wr, h.rdi]; exact hdg c hc

/-! ## One column -/

theorem sub_eq : ∀ k < 87, BitVec.ofNat 64 (87 - k) - 1 = BitVec.ofNat 64 (86 - k) ∧
    (BitVec.ofNat 64 (87 - k) - 1 == 0) = decide (k = 86) := by decide +kernel

/-- The column count, down by one. -/
theorem sub_ok {s : State} {k : Nat} (hk : k < 87) (hbx : s.gpr .rbx = BitVec.ofNat 64 (87 - k)) :
    WP isa (.block [.alu .sub .rbx (.imm 1)]) s fun t =>
      t.gpr .rbx = BitVec.ofNat 64 (86 - k) ∧ t.zf = some (decide (k = 86)) ∧ (∀ r, r ≠ .rbx → t.gpr r = s.gpr r) ∧
      t.mem = s.mem ∧ t.kreg = s.kreg ∧ vmL s t = t := by
  xrun [hbx, setReg_kreg, setFlags_kreg]
  exact ⟨(sub_eq k hk).1, (sub_eq k hk).2, fun r h => by simp only [h, ↓reduceIte],
    vmL_setReg (vmL_setFlags (vmL_self s) _ _ _ _) _ _⟩

theorem unch_out {W : Addr} {m m' : Mem} (h : Out W 12224 11 m m') : Unch W zCh m m' := by
  intro x hx
  apply h x
  have h1 : (x - W).toNat < 12224 ∨ 12224 + 352 ≤ (x - W).toNat :=
    hx (12224, 352) (by simp only [zCh, List.mem_cons, true_or, or_true])
  have := W.isLt
  have := x.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat] at h1 ⊢
  omega

theorem chK_b : ∀ i < 16, 32 ≤ (chK.getD i .zero).b := by decide

/-- The elements keep their values when only registers change. -/
theorem holds_regs {s t : State} (hd : t.gpr .rdi = s.gpr .rdi) (hm : t.mem = s.mem) {I : Nat → Fin m}
    (H : HoldsW UW 0 11 s chK I) : HoldsW UW 0 11 t chK I := fun i hi =>
  hdW_mv (fun j _ => by
    have hb := chK_b i hi
    rw [pl_slotA 0 t (by omega), pl_slotA 0 s (by omega), hd, hm]) (Int.le_refl _) (Int.le_refl _) (H i hi)

/-- The elements after the lookup of the entry `E`. -/
def lookI {m : Nat} (E : Fin m × Fin m) (I : Nat → Fin m) : Nat → Fin m :=
  fun i => if i = 2 then E.1 else if i = 3 then E.2 else I i

/-- The elements after a column. -/
def colI {m : Nat} [NeZero m] (I : Nat → Fin m) : Nat → Fin m := fun i => evF (cEnv I) (chS1.getD i [])

/-- The chain after `k` columns, its elements satisfying `Q k`. -/
def LI (s₀ : State) (Q : Nat → (Nat → Fin m) → Prop) (k : Nat) (s : State) : Prop :=
  s.gpr .rbx = BitVec.ofNat 64 (87 - k) ∧ CF s₀ s ∧ Ctx parCh s ∧ KOk kFix s ∧
    ∃ I, HoldsW UW 0 11 s chK I ∧ Q k I

/-- What a column does to the elements' predicate: the lookup's entry, then the column. -/
def QStep (s₀ : State) (X N : Nat → Fin m) (Q : Nat → (Nat → Fin m) → Prop) : Prop :=
  ∀ k < 87, ∀ I, Q k I → I 13 = 0 ∧ Q (k + 1) (colI (lookI (entOf X N (dg s₀ ((172 - k) % 87))) I))

/-- One column: the lookup of the column after it, the column, and the count. -/
theorem col_ok (hm : Spec.P521.p = m) {s₀ s : State} {X N : Nat → Fin m} {Q : Nat → (Nat → Fin m) → Prop}
    (hs : SelSep s₀) (hF : Fix s₀ X N) (hQ : QStep s₀ X N Q) {k : Nat} (hk : k < 87) (h : LI s₀ Q k s) :
    WP isa (.seq (lookup preC 12224)
      (.seq (steps bodySteps).inlineAll (.block [.alu .sub .rbx (.imm 1)]))) s
      fun w => w.zf = some (decide (k = 86)) ∧ LI s₀ Q (k + 1) w := by
  subst hm
  obtain ⟨hbx, hcf, hc, hkk, I, hH, hq⟩ := h
  have hF' := hcf.fix hs hF
  obtain ⟨hI13, hq'⟩ := hQ k hk I hq
  have hc64 : (172 - k) % 87 < 87 := Nat.mod_lt _ (by decide)
  obtain ⟨hdg, hdr⟩ := hF'.dgs _ hc64
  refine WP.seq (WP.mono (look_ok hk hbx hdr hdg hF'.sel hF'.k45 hF'.rd)
    fun u ⟨_, _, _, uk, ug, ue, uO, uv⟩ => ?_)
  have vs1 : VsL parCh s u := ⟨ue, ug, fun kr _ h7 => uk kr h7, unch_out uO⟩
  have hH1 := look_hold (ug .rdi rfl) uO uv hdg hH hI13 hF'.tab
  rw [hcf.dgEq hc64] at hH1
  refine WP.seq ?_
  rw [ch_eq]
  refine WP.mono (col_wp _ (Ctx.vsL parL_Ch hc vs1) (KOk.vsL hkk vs1) hH1) fun t ⟨vs2, c2, k2, H2⟩ => ?_
  have cf2 := (hcf.vsL vs1).vsL vs2
  refine WP.mono (sub_ok hk (by rw [vs2.gpr _ rfl, vs1.gpr _ rfl, hbx])) fun w ⟨wb, wz, wg, wm, wk, we⟩ => ⟨wz, ?_⟩
  have wrd : w.rd = t.rd := by rw [← we]; rfl
  have wwr : w.wr = t.wr := by rw [← we]; rfl
  refine ⟨by rw [wb, show 87 - (k + 1) = 86 - k by omega], ⟨vmL_trans cf2.eq we, fun r hr hb => by rw [wg r hb]; exact cf2.gpr r hr hb,
    fun kr h6 h7 => by rw [wk]; exact cf2.kreg kr h6 h7, by rw [wm]; exact cf2.mem⟩, ?_,
    fun kr m e => by rw [wk]; exact k2 kr m e, _, holds_regs (wg _ (by decide)) wm H2, hq'⟩
  refine ctx_congr c2 wrd wwr wm fun b hb => ?_
  rcases hb with rfl | rfl | hb
  · exact wg _ (by decide)
  · exact wg _ (by decide)
  · exact absurd rfl hb

/-! ## The 87 columns -/

theorem mov_ok (s : State) :
    WP isa (.block [.mov32 .rbx (.imm 87)]) s fun t =>
      t.gpr .rbx = BitVec.ofNat 64 87 ∧ (∀ r, r ≠ .rbx → t.gpr r = s.gpr r) ∧ t.mem = s.mem ∧ t.kreg = s.kreg ∧
        vmL s t = t := by
  xrun [setReg_kreg]
  exact ⟨fun r h => by simp only [h, ↓reduceIte], vmL_setReg (vmL_self s) _ _⟩

/-- The chain: from elements satisfying `Q 0` to elements satisfying `Q 87`, if each column takes `Q k` to
`Q (k + 1)`. -/
theorem chain_run (hm : Spec.P521.p = m) {s₀ : State} {X N : Nat → Fin m} {Q : Nat → (Nat → Fin m) → Prop}
    (hs : SelSep s₀) (hF : Fix s₀ X N) (hQ : QStep s₀ X N Q) (hc : Ctx parCh s₀) (hk : KOk kFix s₀)
    {I : Nat → Fin m} (hH : HoldsW UW 0 11 s₀ chK I) (hq : Q 0 I) :
    WP isa chain.inlineAll s₀ fun w => LI s₀ Q 87 w := by
  show WP isa (.seq (.block [.mov32 .rbx (.imm 87)])
    (.loop (.seq (lookup preC 12224)
      (.seq (steps bodySteps).inlineAll (.block [.alu .sub .rbx (.imm 1)]))) .ne)) s₀ _
  refine WP.seq (WP.mono (mov_ok s₀) fun t ⟨tb, tg, tm, tk, te⟩ => ?_)
  have trd : t.rd = s₀.rd := by rw [← te]; rfl
  have twr : t.wr = s₀.wr := by rw [← te]; rfl
  have h0 : LI s₀ Q 0 t := ⟨tb, ⟨te, fun r _ hb => tg r hb, fun kr _ _ => by rw [tk], by rw [tm]; exact Unch.refl _ _ _⟩,
    ctx_congr hc trd twr tm fun b hb => by
      rcases hb with rfl | rfl | hb
      · exact tg _ (by decide)
      · exact tg _ (by decide)
      · exact absurd rfl hb,
    fun kr m e => by rw [tk]; exact hk kr m e, I, holds_regs (tg _ (by decide)) tm hH, hq⟩
  refine WP.loop (fun n s => 1 ≤ n ∧ n ≤ 87 ∧ LI s₀ Q (87 - n) s) (fun n s ⟨h1, h64, hL⟩ => ?_) 87 t
    ⟨by decide, by decide, h0⟩
  refine WP.mono (col_ok hm hs hF hQ (k := 87 - n) (by omega) hL) fun w ⟨wz, wL⟩ => ?_
  rw [show 87 - n + 1 = 87 - (n - 1) by omega] at wL
  show (w.zf.map (!·) = some false ∧ _) ∨ (w.zf.map (!·) = some true ∧ _)
  rw [wz]
  by_cases hn : n = 1
  · subst hn
    exact .inl ⟨rfl, wL⟩
  · refine .inr ⟨by simp only [Option.map_some, show ¬ 87 - n = 86 by omega, decide_false, Bool.not_false], n - 1,
      by omega, by omega, by omega, wL⟩

/-! ## The columns on points -/

section Pts
open Spec.Weierstrass VG.Proof.Weierstrass VG.Proof.Weierstrass.Step5r4
open VG.Proof.Fe48.X86_64.P384Chain (afx_zmul_ne)

theorem colI_at {m : Nat} [NeZero m] (I : Nat → Fin m) :
    colI I 0 = I 2 ∧ colI I 1 = I 3 ∧ colI I 4 = cEnv I 28 ∧ colI I 5 = I 1 ∧ colI I 7 = cEnv I 31 ∧
      colI I 8 = cEnv I 32 ∧ colI I 9 = cEnv I 33 ∧ colI I 10 = cEnv I 34 ∧ colI I 11 = cEnv I 35 ∧
      colI I 12 = I 12 ∧ colI I 13 = I 13 := by
  refine ⟨?_, ?_, evF_one _ _, ?_, evF_one _ _, evF_one _ _, evF_one _ _, evF_one _ _, evF_one _ _, ?_, ?_⟩ <;>
    (refine (evF_one _ _).trans (cEnv_in I ?_); decide)

variable {C : Curve}

/-- The chain's elements after `k` columns: `T`'s lanes 0 and 1 hold the next column's entry, `R` is `acc e k` times
`P` at some scale. -/
def QC (S : Fe C) (P : Point C) (e : Nat → Nat → Int) (E : Nat → Fe C × Fe C) (k : Nat) (I : Nat → Fe C) : Prop :=
  I 0 = (E ((173 - k) % 87)).1 ∧ I 1 = (E ((173 - k) % 87)).2 ∧ I 11 = I 0 * I 7 ∧ I 12 = 0 ∧ I 13 = 0 ∧
    ∃ t, ColSt S t (I 4) (I 5) (2 * I 8) (I 9) (I 10) (I 7) (zmul (acc e k) P)

/-- A column on points: with the entries `E c` the columns' multiples `col e c` times `P`, it takes the chain from
`acc e k` to `acc e (k + 1)`. -/
theorem qstep_math (hC : Law C) (hO : PrimeOrder C) (h2 : (2 : Fe C) ≠ 0) {P : Point C} (hP : onCurve C P = true)
    (hP0 : P ≠ .infinity) {e : Nat → Nat → Int} (he : SgnOk e) (hno : C.n % 2 = 1) (hn : MM < C.n)
    (hK : ¬ (C.n : Int) ∣ acc e 87) {S : Fe C} (hS : S ≠ 0) {E : Nat → Fe C × Fe C}
    (hE : ∀ c < 87, TEnt S (E c).1 (E c).2 (zmul (col e c) P)) {k : Nat} (hk : k < 87) {I : Nat → Fe C}
    (hq : QC S P e E k I) : I 13 = 0 ∧ QC S P e E (k + 1) (colI (lookI (E ((172 - k) % 87)) I)) := by
  obtain ⟨h0, h1, h11, h12, h13, t, hR⟩ := hq
  refine ⟨h13, ?_⟩
  obtain ⟨x1, x2, x3, x4, x5⟩ := step_exc he hno hn hK hk
  rw [show (173 - k) % 87 = 86 - k by omega] at h0 h1
  have hT : TEnt S (lookI (E ((172 - k) % 87)) I 0) (lookI (E ((172 - k) % 87)) I 1) (zmul (col e (86 - k)) P) := by
    show TEnt S (I 0) (I 1) _
    rw [h0, h1]; exact hE _ (by omega)
  have hRT := afx_zmul_ne hC hO hP hP0 x1 x2 x3 x4
  have hQ : afx (add (zmul (acc e k) P) (zmul (col e (86 - k)) P)) ≠ afx (zmul (acc e k) P) := by
    rw [hC.add_zmul hP]
    exact afx_zmul_ne hC hO hP hP0 x4 x1 (by rwa [show acc e k + col e (86 - k) - acc e k = col e (86 - k) by omega])
      (by rwa [show acc e k + col e (86 - k) + acc e k = 2 * acc e k + col e (86 - k) by omega])
  obtain ⟨hc, hU⟩ := col_math hC h2 (lookI (E ((172 - k) % 87)) I) hS hR hT (hE _ (Nat.mod_lt _ (by decide)))
    h11 h12 hRT hQ
  obtain ⟨c0, c1, c4, c5, c7, c8, c9, c10, c11, c12, c13⟩ := colI_at (lookI (E ((172 - k) % 87)) I)
  rw [hC.add_zmul hP, hC.add_zmul hP, show acc e k + col e (86 - k) + acc e k = acc e (k + 1) by
    simp only [acc]; omega] at hc
  unfold QC
  rw [show 173 - (k + 1) = 172 - k by omega]
  refine ⟨by rw [c0]; rfl, by rw [c1]; rfl, by rw [c11, c0, c7]; exact hU, by rw [c12]; exact h12, by rw [c13]; exact h13,
    ⟨_, by rw [c4, c5, c7, c8, c9, c10]; exact hc⟩⟩

/-- The chain on points: from `R = acc e 0 · P = 2 P` (and the first column's entry) to `acc e 87` times `P`, with
the digits choosing entries that are the columns' multiples of `P`. -/
theorem chain_pts {C : Curve} (hm : Spec.P521.p = C.p) (hC : Law C) (hO : PrimeOrder C) (h2 : (2 : Fe C) ≠ 0)
    {P : Point C} (hP : onCurve C P = true) (hP0 : P ≠ .infinity)
    {e : Nat → Nat → Int} (he : SgnOk e) (hno : C.n % 2 = 1) (hn : MM < C.n)
    (hK : ¬ (C.n : Int) ∣ acc e 87) {S : Fe C} (hS : S ≠ 0) {s₀ : State} {X N : Nat → Fe C}
    (hE : ∀ c < 87, TEnt S (entOf X N (dg s₀ c)).1 (entOf X N (dg s₀ c)).2 (zmul (col e c) P))
    (hs : SelSep s₀) (hF : Fix s₀ X N) (hc : Ctx parCh s₀) (hk : KOk kFix s₀) {I : Nat → Fe C}
    (hH : HoldsW UW 0 11 s₀ chK I) (hq : QC S P e (fun c => entOf X N (dg s₀ c)) 0 I) :
    WP isa chain.inlineAll s₀ fun w => LI s₀ (QC S P e (fun c => entOf X N (dg s₀ c))) 87 w :=
  chain_run hm hs hF (fun _ hk' _ hq' => qstep_math hC hO h2 hP hP0 he hno hn hK hS hE hk' hq') hc hk hH hq

/-- The chain's invariant when the scalar may be exceptional: the zero lane always, the points where it is not. -/
def QK (S : Fe C) (P : Point C) (e : Nat → Nat → Int) (E : Nat → Fe C × Fe C) (k : Nat) (I : Nat → Fe C) : Prop :=
  I 13 = 0 ∧ (¬ (C.n : Int) ∣ acc e 87 → QC S P e E k I)

/-- `chain_pts` for any scalar: the code runs, and gives the points where the scalar is not exceptional. -/
theorem chain_ptsK {C : Curve} (hm : Spec.P521.p = C.p) (hC : Law C) (hO : PrimeOrder C) (h2 : (2 : Fe C) ≠ 0)
    {P : Point C} (hP : onCurve C P = true) (hP0 : P ≠ .infinity)
    {e : Nat → Nat → Int} (he : SgnOk e) (hno : C.n % 2 = 1) (hn : MM < C.n)
    {S : Fe C} (hS : S ≠ 0) {s₀ : State} {X N : Nat → Fe C}
    (hE : ∀ c < 87, TEnt S (entOf X N (dg s₀ c)).1 (entOf X N (dg s₀ c)).2 (zmul (col e c) P))
    (hs : SelSep s₀) (hF : Fix s₀ X N) (hc : Ctx parCh s₀) (hk : KOk kFix s₀) {I : Nat → Fe C}
    (hH : HoldsW UW 0 11 s₀ chK I) (hq : QK S P e (fun c => entOf X N (dg s₀ c)) 0 I) :
    WP isa chain.inlineAll s₀ fun w => LI s₀ (QK S P e (fun c => entOf X N (dg s₀ c))) 87 w :=
  chain_run hm hs hF (fun _ hk' J hq' => ⟨hq'.1, by
      obtain ⟨-, -, -, -, -, -, -, -, -, -, c13⟩ := colI_at (lookI (entOf X N (dg s₀ ((172 - _) % 87))) J)
      rw [c13]; exact hq'.1, fun hK => (qstep_math hC hO h2 hP hP0 he hno hn hK hS hE hk' (hq'.2 hK)).2⟩)
    hc hk hH hq

end Pts

end VG.Proof.Fe48.X86_64.P521C6
