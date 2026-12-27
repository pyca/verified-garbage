module

public import VerifiedGarbage.Proof.Fe48.X86_64.P384C6TRun
public import VerifiedGarbage.Proof.Mont.X86_64.Words
import VerifiedGarbage.Proof.Weierstrass.X86_64.Copy
import VerifiedGarbage.Proof.Fe48.X86_64.P384EcdhConst
import Mathlib.Tactic.Ring
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.Fe48.X86_64.P384C6Chain
import VerifiedGarbage.Proof.Fe48.X86_64.FldFast
import all Init.Data.Nat.Bitwise.Basic

-- separate module: the chain's first lookup and steps, built in parallel with the end's blocks

/-!
# P-384's six-base comb: the chain's start

After the table phase, the slot of constants' lane 3 becomes 1 (`setOne`), the first column's entry is looked up
into place 102, and the start's blocks (`initSteps`, `iL`, checked by `i_run`) set the chain's elements `chK`: the
entry `T`, `R4 = (0, 0, 0, 1)` and `R5 = (y, 1, x, x_T)` for `2 P` at the table's scale.
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.P384C6

open VG VG.X86_64
open VG.Proof.P256.X86_64.Ifma
open VG.Proof.Fe48.X86_64 VG.Proof.Fe48.X86_64.P384N
open VG.Impl.Fe48.X86_64.P384C6 VG.Impl.Fe48.X86_64.P384N VG.Impl.Fe48.X86_64

/-- What the start's blocks write: their slots and the products' spill. -/
def zI : List (Nat × Nat) := [(640, 256), (2752, 256), (3264, 32), (4832, 256), (5344, 256)]

def parI : Par := { parC with zs := zI }

theorem parI_sub : SubZ parI.zs zN := by decide

theorem prodsI : ProdsS parI Spec.P384.p 8 8 U 7 14 0 zN sqrNI mulNI := prodsC parI_sub

theorem parL_I : ParL parI := ⟨by decide +kernel, rfl, fun _ _ => rfl⟩

def iK0 : List EntS := [⟨102, 2, 5, 0⟩, ⟨102, 3, 8, 0⟩, ⟨60, 0, 2, -1⟩, ⟨60, 1, 8, -7⟩, ⟨60, 2, 13, -12⟩, ⟨60, 3, 1, 0⟩, ⟨167, 0, 1, 0⟩, ⟨159, 0, 1, 0⟩]

def iL : List BlkL := [
  lpB ([⟨199, 0, [⟨0, 1, false⟩]⟩, ⟨199, 1, [⟨1, 1, false⟩]⟩, ⟨199, 2, [⟨0, 1, false⟩]⟩, ⟨199, 3, [⟨1, 1, false⟩]⟩, ⟨52, 0, []⟩, ⟨52, 1, []⟩, ⟨52, 2, []⟩, ⟨52, 3, [⟨5, 1, false⟩]⟩] ++ idO4 [(60, 2)] ++ [⟨167, 0, [⟨6, 1, false⟩]⟩, ⟨159, 0, [⟨7, 1, false⟩]⟩]) [102, 60]
    [⟨199, [[⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩]]⟩,
    ⟨52, [[], [], [], [⟨1, 3, 1, false⟩]]⟩],
  lpB ([⟨183, 0, [⟨12, 1, false⟩]⟩, ⟨183, 1, [⟨11, 1, false⟩]⟩, ⟨183, 2, [⟨13, 1, false⟩]⟩, ⟨183, 3, [⟨0, 1, false⟩]⟩, ⟨118, 0, [⟨11, 1, false⟩]⟩, ⟨118, 1, [⟨11, 1, false⟩]⟩, ⟨118, 2, [⟨11, 1, false⟩]⟩, ⟨118, 3, [⟨11, 1, false⟩]⟩] ++ idO4 [(199, 0), (52, 4), (60, 8)]) [167, 60, 159, 199]
    [⟨183, [[⟨0, 0, 1, false⟩], [⟨1, 3, 1, false⟩], [⟨2, 0, 1, false⟩], [⟨3, 0, 1, false⟩]]⟩,
    ⟨118, [[⟨1, 3, 1, false⟩], [⟨1, 3, 1, false⟩], [⟨1, 3, 1, false⟩], [⟨1, 3, 1, false⟩]]⟩],
  .lin (idO4 [(183, 0), (118, 4), (199, 8), (52, 12), (60, 16)]) 16 16 [],
  .prod false 4832 2752 4832]

def iIds : List Nat := [8]

def iS0 : List (List Tm) := [[⟨0, 1, false⟩], [⟨1, 1, false⟩], [⟨2, 1, false⟩], [⟨3, 1, false⟩], [⟨4, 1, false⟩], [⟨5, 1, false⟩], [⟨6, 1, false⟩], [⟨7, 1, false⟩]]

def iO : List (Nat × List Tm × List Tm) := [(32, [⟨6, 1, false⟩], [⟨5, 1, false⟩]),
  (33, [⟨5, 1, false⟩], [⟨5, 1, false⟩]),
  (34, [⟨7, 1, false⟩], [⟨5, 1, false⟩]),
  (35, [⟨0, 1, false⟩], [⟨5, 1, false⟩])]

def iK1 : List EntS := [⟨183, 0, 1, 0⟩, ⟨183, 1, 1, 0⟩, ⟨183, 2, 1, 0⟩, ⟨183, 3, 1, 0⟩, ⟨199, 0, 5, 0⟩, ⟨199, 1, 8, 0⟩, ⟨199, 2, 5, 0⟩, ⟨199, 3, 8, 0⟩, ⟨52, 0, 1, 0⟩, ⟨52, 1, 8, 0⟩, ⟨52, 2, 1, 0⟩, ⟨52, 3, 1, 0⟩, ⟨60, 0, 2, -1⟩, ⟨60, 1, 8, -7⟩, ⟨60, 2, 13, -12⟩, ⟨60, 3, 1, 0⟩]

def iS1 : List (List Tm) := [[⟨32, 1, false⟩], [⟨33, 1, false⟩], [⟨34, 1, false⟩], [⟨35, 1, false⟩], [⟨0, 1, false⟩], [⟨1, 1, false⟩], [⟨0, 1, false⟩], [⟨1, 1, false⟩], [], [], [], [⟨5, 1, false⟩], [⟨2, 1, false⟩], [⟨3, 1, false⟩], [⟨4, 1, false⟩], [⟨5, 1, false⟩]]

theorem i_eq : (steps initSteps).inlineAll = seqCL sqrNI mulNI iL := by kernel_rfl

theorem i_run : RunL parI 8 7 14 0 64 zN iK0 iL iK1 :=
  .of_fast (by decide) (by decide +kernel)

theorem i_num : numbered (iL.map BlkL.blk) iIds = true := by decide +kernel

theorem i_sym : symRun iS0 (iL.map BlkL.blk) iIds = iS1 := by decide +kernel

theorem i_obl : oblig iS0 (iL.map BlkL.blk) iIds = iO := by decide +kernel

theorem iO_ok : OkO 8 iO = true := by decide

/-- The start's blocks, run from their inputs' values. -/
theorem init_wp (I : Nat → Fin Spec.P384.p) {s : State} (hc : Ctx parI s) (hk : KOk kFix s)
    (hH : HoldsS U 0 8 s iK0 I) :
    WP isa (steps initSteps).inlineAll s fun t => VsL parI s t ∧ Ctx parI t ∧ KOk kFix t ∧
      HoldsS U 0 8 t iK1 fun i => evF (envO I iO) (iS1.getD i []) := by
  rw [i_eq]
  refine WP.mono (run_okL parL_I (by decide) (by decide) prodsI i_run hc hk (hH.congr (y := fun i =>
      evF (envO I iO) (iS0.getD i [])) fun i hi => ?_) fun _ _ => by
    rw [seqX_sym (envO I iO) (iL.map BlkL.blk) iS0 iIds i_num (by rw [i_obl]; exact envO_ok iO 8 I iO_ok), i_sym])
    fun _ ⟨v, c, k, H⟩ => ⟨v, c, k, H⟩
  have hi' : i < 8 := hi
  rw [show iS0.getD i [] = [⟨i, 1, false⟩] by revert hi'; decide +revert, evF_one, envO_low iO 8 I iO_ok i hi']

/-! ## The slot of constants -/

section Consts
open VG.Proof.Mont.X86_64 (Scr KeepRegs)
open VG.Proof.Weierstrass.X86_64 (constSteps_ok setConst_eq)
open VG.Proof.Fe48.X86_64.P384Ecdh (hdS_words wi)

/-- The constants' lanes' bounds: `(hi, lo)`. -/
def cBd (k : Nat) : Int × Int := [(2, -1), (8, -7), (13, -12), (1, 0)].getD k (0, 0)

/-- The constants' entry for lane `k`. -/
def cE (k : Nat) : EntS := ⟨60, k, (cBd k).1, (cBd k).2⟩

private theorem c0_lanes : ∀ k < 4, (∀ j < 8, -((cBd k).2 * U) ≤ wi (P384Ecdh.wordsNum constW 32) (0 + 4 * j + k) ∧
    wi (P384Ecdh.wordsNum constW 32) (0 + 4 * j + k) ≤ (cBd k).1 * U) ∧
    ofI Spec.P384.p (numL (fun j => wi (P384Ecdh.wordsNum constW 32) (0 + 4 * j + k)) 8) =
      [0, 0, 0, Fin.ofNat Spec.P384.p inv24].getD k 0 := by decide +kernel

private theorem c1_lanes : ∀ k < 4, (∀ j < 8, -((cBd k).2 * U) ≤ wi (P384Ecdh.wordsNum constW1 32) (0 + 4 * j + k) ∧
    wi (P384Ecdh.wordsNum constW1 32) (0 + 4 * j + k) ≤ (cBd k).1 * U) ∧
    ofI Spec.P384.p (numL (fun j => wi (P384Ecdh.wordsNum constW1 32) (0 + 4 * j + k)) 8) =
      [0, 0, 0, 1].getD k 0 := by decide +kernel

/-- `setC`: the biases in lanes 0 to 2 of the slot of constants, `24⁻¹` in lane 3. -/
theorem setC_ok {base : Addr} {s : State} (hs : Scr s base 8192) :
    WP isa (.block setC) s fun t => (∀ k < 4, HdS U 0 8 t (cE k) ([0, 0, 0, Fin.ofNat Spec.P384.p inv24].getD k 0)) ∧
      KeepRegs [.rax] s t ∧ VG.Proof.Weierstrass.Unch base [(896, 256)] s.mem t.mem := by
  rw [setC, setConst_eq]
  refine WP.mono (constSteps_ok hs 32 (by decide)) fun t ⟨⟨hw, _⟩, k, O⟩ => ?_
  have hdi : t.gpr .rdi = base := (hs.of_keepRegs k (by decide)).rdi
  exact ⟨fun l hl => hdS_words hdi hw (q := 60) (i0 := 0) (by decide) (by decide) hl (by decide)
    (c0_lanes l hl).1 (c0_lanes l hl).2, k, O.unch⟩

/-- `setOne`: lane 3 of the slot of constants becomes 1. -/
theorem setOne_ok {base : Addr} {s : State} (hs : Scr s base 8192) :
    WP isa (.block setOne) s fun t => (∀ k < 4, HdS U 0 8 t (cE k) (([0, 0, 0, 1] : List (Fin Spec.P384.p)).getD k 0)) ∧
      KeepRegs [.rax] s t ∧ VG.Proof.Weierstrass.Unch base [(896, 256)] s.mem t.mem := by
  rw [setOne, setConst_eq]
  refine WP.mono (constSteps_ok hs 32 (by decide)) fun t ⟨⟨hw, _⟩, k, O⟩ => ?_
  have hdi : t.gpr .rdi = base := (hs.of_keepRegs k (by decide)).rdi
  exact ⟨fun l hl => hdS_words hdi hw (q := 60) (i0 := 0) (by decide) (by decide) hl (by decide)
    (c1_lanes l hl).1 (c1_lanes l hl).2, k, O.unch⟩

end Consts

/-! ## The first lookup -/

section Look0
variable {m : Nat} [NeZero m]

/-- The first lookup's index: column 63. -/
theorem pre0_ok (s : State) :
    WP isa (.block [.mov32 .rcx (.imm 63)]) s fun t =>
      t.gpr .rcx = BitVec.ofNat 64 63 ∧ (∀ r, r ≠ .rcx → t.gpr r = s.gpr r) ∧ t.mem = s.mem ∧
      t.rd = s.rd ∧ t.wr = s.wr ∧ t.syms = s.syms ∧ t.kreg = s.kreg ∧ vmL s t = t := by
  xrun [setReg_kreg, setReg_syms]
  exact ⟨fun r h => by simp only [h, ↓reduceIte], vmL_setReg (vmL_self s) _ _⟩

/-- The first lookup, of column 63's entry into lanes 2 and 3 of place 102. -/
theorem look0_ok {s : State}
    (hdr : InRegions (s.rd ++ s.wr) (s.gpr .rdi + BitVec.ofNat 64 (MK + 63)) 1)
    (hdg : dg s 63 < 64) (hSel : SelOk s) (h45 : K45 s)
    (hR : LimbRd s 2240) :
    WP isa (lookup [.mov32 .rcx (.imm 63)] 2240) s fun u =>
      u.rd = s.rd ∧ u.wr = s.wr ∧ u.syms = s.syms ∧ (∀ kr, kr ≠ .k7 → u.kreg kr = s.kreg kr) ∧
      (∀ r, scr r = false → u.gpr r = s.gpr r) ∧ vmL s u = u ∧ Out (s.gpr .rdi) 2240 8 s.mem u.mem ∧
      ∀ j < 8, ∀ q < 4, u.mem.readW (s.gpr .rdi + BitVec.ofNat 64 (2240 + 32 * j + 8 * q)) 64 =
        limbV s.mem (s.gpr .rdi) 2240 (dg s 63 % 32) (decide (dg s 63 < 32)) j q := by
  unfold lookup
  rw [List.append_assoc]
  refine WP.seq (WP.block_append_iff.2 (WP.mono (pre0_ok s) fun t ⟨tc, tg, tm, td, tw, ty, tk, te⟩ => ?_))
  have hdi : t.gpr .rdi = s.gpr .rdi := tg _ (by decide)
  have hv : t.mem (t.ea dgM) = BitVec.ofNat 8 (dg s 63) := by
    rw [ea_dg tc, tm, hdi, dg, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hsel : SelOk t := by
    obtain ⟨a, b⟩ := hSel
    have t10 : t.gpr .r10 = s.gpr .r10 := tg _ (by decide)
    exact ⟨fun i hi => by rw [t10, td, tw]; exact a i hi, fun i hi => by rw [t10, tm]; exact b i hi⟩
  refine WP.mono (WP.seq_iff.1 (lookup_ok hdg (by rw [ea_dg tc, td, tw, hdi]; exact hdr) hv hsel (h45.of_eq (by rw [tk]) (by rw [tk]))
    (by unfold SepOk; decide) (limbRd_congr hdi td tw hR))) fun u hu => WP.mono hu ?_
  rintro w ⟨wd, ww, wy, wk, wg, we, wO, wv⟩
  rw [tm, hdi] at wO wv
  refine ⟨wd.trans td, ww.trans tw, wy.trans ty, fun kr h => by rw [wk kr h, tk], fun r hr => ?_, vmL_trans te we, wO, wv⟩
  have : r ≠ .rax ∧ r ≠ .rcx ∧ r ≠ .rdx ∧ r ≠ .r9 ∧ r ≠ .r11 := by
    revert hr; cases r <;> decide
  rw [wg r this.1 this.2.1 this.2.2.1 this.2.2.2.1 this.2.2.2.2, tg r this.2.1]

/-- The start's elements the first lookup keeps: those outside place 102. -/
def Kept0 (e : EntS) : Prop :=
  32 ≤ e.b ∧ e.k < 4 ∧ (32 * (e.b + 8 - 32) ≤ 2240 ∨ 2496 ≤ 32 * (e.b - 32)) ∧ 32 * (e.b + 8 - 32) ≤ 8192

instance (e : EntS) : Decidable (Kept0 e) := by unfold Kept0; infer_instance

theorem iK0_kept : ∀ i < 8, 2 ≤ i → Kept0 (iK0.getD i .zero) := by decide

variable {s u : State} {v : Nat}
  (hd : u.gpr .rdi = s.gpr .rdi) (hO : Out (s.gpr .rdi) 2240 8 s.mem u.mem)
  (hw : ∀ j < 8, ∀ q < 4, u.mem.readW (s.gpr .rdi + BitVec.ofNat 64 (2240 + 32 * j + 8 * q)) 64 =
    limbV s.mem (s.gpr .rdi) 2240 (v % 32) (decide (v < 32)) j q)
include hd hw

theorem pl_T0 {j q : Nat} (hj : j < 8) (hq : q < 4) :
    pl 0 u (102 + j) q = (limbV s.mem (s.gpr .rdi) 2240 (v % 32) (decide (v < 32)) j q).toInt := by
  rw [pl_slotA 0 u (by omega), hd, show 0 + 32 * (102 + j - 32) + 8 * q = 2240 + 32 * j + 8 * q by omega, hw j hj q hq]

omit hw in
include hO in
theorem pl_kept0 {e : EntS} (he : Kept0 e) {j : Nat} (hj : j < 8) : pl 0 u (e.b + j) e.k = pl 0 s (e.b + j) e.k := by
  obtain ⟨hb, hk, hc, hz⟩ := he
  rw [pl_slotA 0 u (by omega), pl_slotA 0 s (by omega), hd]
  exact congrArg _ (readW_off hO (by decide) (by decide) (by omega) (by omega))

include hO in
/-- After the first lookup of the digit `v`, place 102's lanes 2 and 3 hold its entry. -/
theorem look0_hold (hv : v < 64) {I X N : Nat → Fin m}
    (hH : ∀ i < 8, 2 ≤ i → HdS U 0 8 s (iK0.getD i .zero) (I i)) (h3 : I 3 = 0)
    (hT : Tab s X N) :
    HoldsS U 0 8 u iK0 fun i => if i = 0 then (entOf X N v).1 else if i = 1 then (entOf X N v).2 else I i := by
  intro i hi
  have hi8 : i < 8 := hi
  obtain ⟨tx, tn⟩ := hT (v % 32) (Nat.mod_lt _ (by decide))
  obtain ⟨a1, -, -⟩ := tab_al1 (v % 32 / 4) (by omega)
  obtain ⟨a2, -, -⟩ := tab_al2 (v % 32 / 4) (by omega)
  by_cases e0 : i = 0
  · subst e0
    simp only [↓reduceIte, entOf]
    refine hdS_mv (a := tX (v % 32)) (fun j hj => ?_) (Int.le_refl _) (Int.le_refl _) tx
    show pl 0 u (102 + j) 2 = _
    rw [pl_T0 hd hw hj (show 2 < 4 by decide), pl_slotA 0 s (by simp only [tX]; omega)]
    simp only [limbV, ↓reduceIte, tX]
    rw [show 0 + 32 * (32 + (tab.getD (v % 32 / 4) (0, 0)).1 / 32 + j - 32) + 8 * (v % 32 % 4) =
      (tab.getD (v % 32 / 4) (0, 0)).1 + 32 * j + 8 * (v % 32 % 4) by omega]
  by_cases e1 : i = 1
  · subst e1
    simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte, entOf]
    have pN : ∀ j < 8, pl 0 s ((tN (v % 32)).b + j) (tN (v % 32)).k =
        (s.mem.readW (s.gpr .rdi + BitVec.ofNat 64 ((tab.getD (v % 32 / 4) (0, 0)).2 + 32 * j + 8 * (v % 32 % 4))) 64).toInt :=
      fun j _ => by
        rw [pl_slotA 0 s (by simp only [tN]; omega)]
        simp only [tN]
        rw [show 0 + 32 * (32 + (tab.getD (v % 32 / 4) (0, 0)).2 / 32 + j - 32) + 8 * (v % 32 % 4) =
          (tab.getD (v % 32 / 4) (0, 0)).2 + 32 * j + 8 * (v % 32 % 4) by omega]
    by_cases hn : v < 32
    · simp only [hn, ↓reduceIte]
      have hB := hH 3 (by decide) (by decide)
      simp only [iK0, List.getD_cons_succ, List.getD_cons_zero, h3] at hB
      have hU := U_eq
      have e : ∀ j < 8, pl 0 u (102 + j) 3 = pl 0 s (60 + j) 1 - pl 0 s ((tN (v % 32)).b + j) (tN (v % 32)).k := by
        intro j hj
        rw [pl_T0 hd hw hj (show 3 < 4 by decide), pN j hj, pl_slotA 0 s (show 32 ≤ 60 + j by omega)]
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
      · show _ ≤ pl 0 u (102 + j) 3 ∧ pl 0 u (102 + j) 3 ≤ _
        rw [e j hj]
        obtain ⟨b1, b2⟩ : -((-7 : Int) * U) ≤ pl 0 s (60 + j) 1 ∧ pl 0 s (60 + j) 1 ≤ 8 * U := hB.bd j hj
        obtain ⟨n1, n2⟩ : -((0 : Int) * U) ≤ pl 0 s ((tN (v % 32)).b + j) (tN (v % 32)).k ∧
          pl 0 s ((tN (v % 32)).b + j) (tN (v % 32)).k ≤ 7 * U := tn.bd j hj
        show -((0 : Int) * U) ≤ _ ∧ _ ≤ 8 * (U : Int)
        constructor <;> omega
      · show ofI _ (numL (fun j => pl 0 u (102 + j) 3) 8) = _
        rw [numL_cg e, numL_sub8, ofI_sub, hB.val, tn.val]
        exact fin_zero_sub _
    · simp only [hn, ↓reduceIte]
      refine hdS_mv (a := tN (v % 32)) (fun j hj => ?_) (show (7 : Int) ≤ 8 by decide) (Int.le_refl _) tn
      show pl 0 u (102 + j) 3 = _
      rw [pl_T0 hd hw hj (show 3 < 4 by decide), pN j hj]
      simp only [limbV, show (3 : Nat) ≠ 2 by decide, ↓reduceIte, hn, decide_false, Bool.false_eq_true]
  · simp only [e0, e1, ↓reduceIte]
    exact hdS_mv (fun j hj => pl_kept0 hd hO (iK0_kept i hi8 (by omega)) hj) (Int.le_refl _) (Int.le_refl _)
      (hH i hi8 (by omega))

end Look0

/-! ## The chain's first state -/

section Start
variable {m : Nat} [NeZero m]

/-- Where element `i` of the chain's elements `chK` is among the start's outputs `iK1`. -/
def chMap (i : Nat) : Nat := [4, 5, 6, 7, 8, 9, 10, 11, 0, 1, 2, 3, 12, 13, 14, 15].getD i 0

theorem chMap_ok : ∀ i < 16, chMap i < 16 ∧ chK.getD i .zero = iK1.getD (chMap i) .zero := by
  intro i hi
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨
    i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, rfl⟩

/-- The start's outputs, as the chain's elements. -/
theorem start_holds {s : State} {I : Nat → Fin m} (H : HoldsS U 0 8 s iK1 I) :
    HoldsS U 0 8 s chK fun i => I (chMap i) := fun i hi => by
  obtain ⟨h1, h2⟩ := chMap_ok i hi
  rw [h2]
  exact H _ h1

/-- The start's outputs' values, in the chain's order, from the inputs' `J`. -/
theorem start_vals (J : Nat → Fin m) : ∀ i < 16, evF (envO J iO) (iS1.getD (chMap i) []) =
    [J 0, J 1, J 0, J 1, 0, 0, 0, J 5, J 6 * J 5, J 5 * J 5, J 7 * J 5, J 0 * J 5, J 2, J 3, J 4, J 5].getD i 0 := by
  intro i hi
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨
    i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [chMap, iS1, iO, List.getD_cons_succ, List.getD_cons_zero, evF_one, envO, upd] <;> rfl

open Spec.Weierstrass VG.Proof.Weierstrass VG.Proof.Weierstrass.Step5r4
open Fin.CommRing

/-- The chain's first state: `R = 2 P` at the table's scale (`t = 1`), the first column's entry in `T`. -/
theorem qc0 {C : Curve} {S : Fe C} {P : Point C} {e : Nat → Nat → Int} {E : Nat → Fe C × Fe C} (J : Nat → Fe C)
    (h2 : J 2 = 0) (h3 : J 3 = 0) (h5 : J 5 = 1) (hE0 : J 0 = (E 63).1) (hE1 : J 1 = (E 63).2)
    (hS : Sc S (J 7) (J 6) (zmul 2 P)) :
    QC S P e E 0 fun i => evF (envO J iO) (iS1.getD (chMap i) []) := by
  obtain ⟨hz, x, y, hR, hX, hY⟩ := hS
  have v := start_vals J
  have h1 : (1 : Fe C) ≠ 0 := fun h => hz (by rw [← mul_one S, h, mul_zero])
  refine ⟨?_, ?_, ?_, ?_, ?_, 1, ?_⟩
  · beta_reduce; rw [v 0 (by decide)]; exact hE0
  · beta_reduce; rw [v 1 (by decide)]; exact hE1
  · beta_reduce; rw [v 11 (by decide), v 0 (by decide), v 7 (by decide)]; rfl
  · beta_reduce; rw [v 12 (by decide)]; exact h2
  · beta_reduce; rw [v 13 (by decide)]; exact h3
  · beta_reduce; rw [v 4 (by decide), v 5 (by decide), v 8 (by decide), v 9 (by decide), v 10 (by decide), v 7 (by decide)]
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    refine ⟨h1, by rw [h5]; ring, by rw [h5]; ring, x, y, hR, by rw [h5, hX]; ring, by rw [h5, hY]; ring⟩

end Start

end VG.Proof.Fe48.X86_64.P384C6
