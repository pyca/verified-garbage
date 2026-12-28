module

public import VerifiedGarbage.Proof.Weierstrass.WindowJA
public import VerifiedGarbage.Proof.Weierstrass.X86_64.InvSpec
public import VerifiedGarbage.Proof.Weierstrass.X86_64.Copy
public import VerifiedGarbage.Proof.Mont.X86_64.Wide
import VerifiedGarbage.Proof.X25519.X86_64.Adx.MulProd
public import VerifiedGarbage.Proof.X25519.X86_64.Adx.SqrProd
import VerifiedGarbage.Proof.Weierstrass.JacAdd
public import VerifiedGarbage.Impl.Weierstrass.X86_64.WindowJ
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Mont.X86_64.Round
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.BitByte
public import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RegSetOrder
public import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.X86_64.Abi
public import VerifiedGarbage.Proof.Framework.X86_64.Avx
import VerifiedGarbage.Proof.Framework.X86_64.Bswap
import VerifiedGarbage.Proof.Framework.X86_64.Exec
public import VerifiedGarbage.Proof.Framework.X86_64.Inline
import VerifiedGarbage.Proof.Framework.X86_64.Masked
public import VerifiedGarbage.Proof.Framework.X86_64.Sse
import VerifiedGarbage.Proof.Mont.Words128
import VerifiedGarbage.Proof.Mont.X86_64.Blocks
import VerifiedGarbage.Proof.Mont.X86_64.CsubS
import VerifiedGarbage.Proof.Mont.X86_64.Friendly
import VerifiedGarbage.Proof.Mont.X86_64.Ops
import VerifiedGarbage.Proof.Mont.X86_64.Sparse
import VerifiedGarbage.Proof.Mont.X86_64.SparseX
import VerifiedGarbage.Proof.Mont.X86_64.SqrPX
import VerifiedGarbage.Proof.Mont.X86_64.WideOps
import VerifiedGarbage.Proof.Weierstrass.TCombWords
import VerifiedGarbage.Proof.Weierstrass.WinJacMath
import VerifiedGarbage.Proof.Weierstrass.WindowJ
import VerifiedGarbage.Proof.Weierstrass.X86_64.Loop
import VerifiedGarbage.Proof.Weierstrass.X86_64.MontCall
import VerifiedGarbage.Proof.Weierstrass.X86_64.MontWide8
public import VerifiedGarbage.Proof.Weierstrass.X86_64.TComb
import VerifiedGarbage.Proof.Weierstrass.X86_64.TCombSelectY
public import VerifiedGarbage.Proof.Weierstrass.X86_64.WinLoop
public import VerifiedGarbage.Impl.Weierstrass.X86_64
public import VerifiedGarbage.Proof.Framework.PowLit
public import VerifiedGarbage.Proof.Framework.Semantics
public import VerifiedGarbage.Proof.Framework.X86_64.CallInline
public import VerifiedGarbage.Proof.Mont.Words
public import VerifiedGarbage.Proof.Mont.X86_64.Csub
public import VerifiedGarbage.Proof.Mont.X86_64.MulP
public import VerifiedGarbage.Proof.Mont.X86_64.Words
public import VerifiedGarbage.Proof.Weierstrass.Booth
public import VerifiedGarbage.Proof.Weierstrass.Env
public import VerifiedGarbage.Proof.Weierstrass.Law
public import VerifiedGarbage.Proof.Weierstrass.X86_64.WinEntry
public import VerifiedGarbage.Spec.Weierstrass
public import VerifiedGarbage.TCB.Code
public import VerifiedGarbage.TCB.Mem
public import VerifiedGarbage.TCB.X86_64.Isa
public import VerifiedGarbage.TCB.X86_64.State

/-! ### `Weierstrass.X86_64.WinJBuild`, which this module and modules that import it used -/

section

/-!
# Windows in Jacobian coordinates on x86-64: the slots

The field programs of the Jacobian window method are on slots that are apart
(`WinLay.rcbApart_winJ`).
-/

@[expose] public section

namespace VG.Proof.Weierstrass.X86_64

open VG VG.X86_64 VG.Impl.Mont.X86_64 VG.Impl.Mont VG.Impl.Weierstrass.X86_64 VG.Impl.Weierstrass
open VG.Proof.Mont.X86_64 VG.Proof.Mont VG.Proof.Weierstrass
open VG.Proof.X25519.X86_64 (Keeps Keeps.trans Keeps.mono)
open Spec.Weierstrass

/-- The slots the Jacobian window method's field programs use are apart:
the doublings between `R` and `D`, and `fromJ` from `R` into `D` (`z` the
slots of zero). -/
theorem _root_.VG.Proof.Weierstrass.WinLay.rcbApart_winJ {K : WinCfg} {size : Nat} (hL : WinLay K size) :
    RcbApart K.S K.R K.R K.D ∧ RcbApart K.S K.D K.D K.R ∧
      RcbApart K.S K.R ⟨K.zero, K.zero, K.zero⟩ K.D :=
  ⟨hL.rcbApart_codes (lw := [7, 8, 9, 10, 11, 12, 13, 14, 15]) (lr := [16, 17, 0, 1, 2, 0, 1, 2]) rfl rfl,
    hL.rcbApart_codes (lw := [7, 8, 9, 10, 11, 12, 0, 1, 2]) (lr := [16, 17, 13, 14, 15, 13, 14, 15]) rfl rfl,
    hL.rcbApart_codes (lw := [7, 8, 9, 10, 11, 12, 13, 14, 15]) (lr := [16, 17, 0, 1, 2, 18, 18, 18]) rfl rfl⟩

/-- The slots of a point, written. -/
theorem pt_other {K : WinCfg} {p : Pt} (h : p = K.R ∨ p = K.E ∨ p = K.D) :
    ∀ x ∈ [p.x, p.y, p.z], x ∈ winOther K := by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases h with rfl | rfl | rfl <;> rcases hx with rfl | rfl | rfl <;> win_mem

end VG.Proof.Weierstrass.X86_64

end

end

/-!
# Windows in Jacobian coordinates on x86-64: the table into affine coordinates

`normTbl` (Montgomery's trick) on the table `build` leaves (`TblOk`): the
prefix products `c_m = Z_1 ⋯ Z_m` (`prod_ok`), `c_8^(p-2)` by the inversion,
then back from entry `8` (`back_ok`): `Z_m^(p-2) = c_m^(p-2) c_{m-1}` and
`c_{m-1}^(p-2) = c_m^(p-2) Z_m` (`trick_step`), each entry's `X` and `Y` by its
`Z^(p-2)`, and every `Z` set to one: a table of `RepA` (`normTbl_ok`), for
entries other than `O`. Each product is `slotMul_ok`, on the window's slots.
-/

@[expose] public section

namespace VG.Proof.Weierstrass.X86_64

open VG VG.X86_64 VG.Impl.Mont.X86_64 VG.Impl.Mont VG.Impl.Weierstrass.X86_64 VG.Impl.Weierstrass
open VG.Proof.Mont.X86_64 VG.Proof.Mont VG.Proof.Weierstrass
open VG.Proof.X25519.X86_64 (Keeps Keeps.trans Keeps.mono)
open Spec.Weierstrass

/-- One product on the window's slots, writing a slot written: the other
slots keep their numbers. -/
theorem slotMul_ok {K : WinCfg} {C : Curve} {base : Addr} {size : Nat} (hL : WinLay K size)
    (hp : UnitMod C.p (2 ^ (64 * K.M.n))) {s : State} (hs : Scr s base size)
    (hM : ModOkW K.M size C.p s.mem base) {o a b : Nat} (ho : o ∈ winWs K) (ha : a ∈ winSlots K)
    (hb : b ∈ winSlots K) (hla : wordsVal s.mem base a K.M.n < C.p)
    (hlb : wordsVal s.mem base b K.M.n < C.p) :
    WP isa (opProg K.M (.mul o a b)).inline s fun s' => Scr s' base size ∧
      KeepRegs (clob K.M.n) s s' ∧ Unch base (winW K) s.mem s'.mem ∧
      ModOkW K.M size C.p s'.mem base ∧ wordsVal s'.mem base o K.M.n < C.p ∧
      tmv C K.M.n base s' o = tmv C K.M.n base s a * tmv C K.M.n base s b ∧
      ∀ x ∈ winSlots K, x ≠ o → wordsVal s'.mem base x K.M.n = wordsVal s.mem base x K.M.n := by
  obtain I : Inv K.M base size C.p (· ∈ winSlots K) [a, b] (tmv C K.M.n base s) s := by
    refine ⟨hs, hM, fun x hx => ?_, fun x hx => ?_, fun _ _ => rfl⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact ha
      · exact hb
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact hla
      · exact hlb
  obtain hSo : o ∈ winSlots K := winWs_slots K o ho
  refine WP.mono (opProg_ok hL.lay hp I (op := .mul o a b) (fun x hx => by
      simp only [FOp.out, FOp.ins, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact hSo
      · exact ha
      · exact hb)
    (fun x hx => hx)) fun s' ⟨k, I'⟩ => ?_
  obtain U : Unch base [(o, 8 * K.M.n), (K.M.tmp, 8 * K.M.n)] s.mem s'.mem :=
    fun x hx => k.mem x (hx _ (List.mem_cons_self ..)) (hx (K.M.tmp, 8 * K.M.n) (by simp))
  refine ⟨I'.scr, ⟨k.gpr, k.rd, k.wr⟩, U.mono fun w hw => ?_, I'.mod, I'.lt o (List.mem_cons_self ..),
    ?_, fun x hx hxo => U.wordsVal (fun w hw => ?_) (by have := hL.lay.le x hx; have := hs.nowrap; omega_arith)⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    simp only [winW, List.mem_append, List.mem_map, List.mem_singleton]
    rcases hw with rfl | rfl
    · exact Or.inl ⟨o, ho, rfl⟩
    · exact Or.inr rfl
  · have v := I'.val o (List.mem_cons_self ..)
    simp only [FOp.run, Fun.update_self] at v
    exact v
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact hL.lay.apart x o hx hSo hxo
    · exact hL.lay.tmp x hx

/-- Straight-line code made of `N` pieces, by an invariant of the pieces done. -/
theorem block_range_ok {f : Nat → List Instr} {N : Nat} {Inv : Nat → State → Prop}
    (step : ∀ i < N, ∀ s, Inv i s → WP isa (.block (f i)) s (Inv (i + 1))) :
    ∀ i ≤ N, ∀ s, Inv 0 s → WP isa (.block ((List.range i).flatMap f)) s (Inv i)
  | 0, _, s, h => by simpa using (WP.block_nil h : WP isa (.block []) s (Inv 0))
  | i + 1, hi, s, h => by
    rw [List.range_succ, List.flatMap_append, WP.block_append_iff]
    refine WP.mono (block_range_ok step i (by omega_arith) s h) fun t ht => ?_
    simpa only [List.flatMap_cons, List.flatMap_nil, List.append_nil] using step i (by omega_arith) t ht

/-! ## Code in pieces -/

/-- `seqRange`, by an invariant of the pieces done. -/
theorem seqRange_ok {f : Nat → Prog isa} {N : Nat} {Inv : Nat → State → Prop}
    (step : ∀ i < N, ∀ s, Inv i s → WP isa (f i).inline s (Inv (i + 1))) :
    ∀ i ≤ N, ∀ s, Inv 0 s → WP isa (WinCfg.seqRange f i).inline s (Inv i)
  | 0, _, _, h => WP.block_nil h
  | i + 1, hi, s, h =>
    WP.seq (WP.mono (seqRange_ok step i (by omega_arith) s h) fun t ht => step i (by omega_arith) t ht)

/-! ## The slots of the prefix products -/

/-- The slots holding `c_2 … c_8`, then `D.x`, `E.x`, `D.y` (where the table's
operands are copied) and `D.z` (`c_1`): written, and distinct. -/
def normW (K : WinCfg) : List Nat :=
  [K.S.t0, K.S.t1, K.S.t2, K.S.t3, K.S.t4, K.S.t5, K.R.z, K.D.x, K.E.x, K.D.y, K.D.z]

theorem normW_other (K : WinCfg) : ∀ x ∈ normW K, x ∈ winOther K := by
  intro x hx
  simp only [normW, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> win_mem

theorem normW_nodup {K : WinCfg} {size : Nat} (hL : WinLay K size) : (normW K).Nodup := by
  have hnd := hL.nodup
  simp only [winOther, rcbW, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons,
    List.not_mem_nil, or_false, not_or] at hnd
  simp only [normW, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true]
  grind

/-- The index of `c_j`'s slot in `normW`. -/
def pIdx (j : Nat) : Nat := if j = 1 then 10 else j - 2

theorem prodSl_eq (K : WinCfg) {j : Nat} (h1 : 1 ≤ j) (h8 : j ≤ 8) :
    WinCfg.prodSl K j = (normW K)[pIdx j]'(by simp only [normW, pIdx]; split <;> simp <;> omega_arith) := by
  rcases (show j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 by omega_arith) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem prodSl_one (K : WinCfg) : WinCfg.prodSl K 1 = K.D.z := rfl

theorem prodSl_other {K : WinCfg} {j : Nat} (h1 : 1 ≤ j) (h8 : j ≤ 8) : WinCfg.prodSl K j ∈ winOther K := by
  rw [prodSl_eq K h1 h8]; exact normW_other K _ (List.getElem_mem ..)

theorem normW_ne {K : WinCfg} {size : Nat} (hL : WinLay K size) {i i' : Nat} (hi : i < (normW K).length)
    (hi' : i' < (normW K).length) (h : i ≠ i') : (normW K)[i] ≠ (normW K)[i'] := by
  obtain hp := List.pairwise_iff_getElem.mp (normW_nodup hL)
  rcases Nat.lt_or_gt_of_ne h with h | h
  · exact hp i i' hi hi' h
  · exact fun e => hp i' i hi' hi h e.symm

theorem prodSl_inj {K : WinCfg} {size : Nat} (hL : WinLay K size) {j j' : Nat} (h1 : 1 ≤ j) (h8 : j ≤ 8)
    (h1' : 1 ≤ j') (h8' : j' ≤ 8) (h : WinCfg.prodSl K j = WinCfg.prodSl K j') : j = j' := by
  rw [prodSl_eq K h1 h8, prodSl_eq K h1' h8'] at h
  exact Classical.byContradiction fun hne => normW_ne hL _ _ (by simp only [pIdx]; split <;> split <;> omega_arith) h

/-- `c_j`'s slot is not `D.x`, `E.x` or `D.y`. -/
theorem prodSl_ne_DE {K : WinCfg} {size : Nat} (hL : WinLay K size) {j : Nat} (h1 : 1 ≤ j) (h8 : j ≤ 8) :
    WinCfg.prodSl K j ≠ K.D.x ∧ WinCfg.prodSl K j ≠ K.E.x ∧ WinCfg.prodSl K j ≠ K.D.y := by
  rw [prodSl_eq K h1 h8]
  have hD : K.D.x = (normW K)[7]'(by simp [normW]) := rfl
  have hE : K.E.x = (normW K)[8]'(by simp [normW]) := rfl
  have hY : K.D.y = (normW K)[9]'(by simp [normW]) := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hD]; exact normW_ne hL _ _ (by simp only [pIdx]; split <;> omega_arith)
  · rw [hE]; exact normW_ne hL _ _ (by simp only [pIdx]; split <;> omega_arith)
  · rw [hY]; exact normW_ne hL _ _ (by simp only [pIdx]; split <;> omega_arith)

/-- `D.x`, `E.x` and `D.y` are distinct. -/
theorem DE_ne {K : WinCfg} {size : Nat} (hL : WinLay K size) :
    K.D.x ≠ K.E.x ∧ K.D.y ≠ K.D.x ∧ K.D.y ≠ K.E.x := by
  have hD : K.D.x = (normW K)[7]'(by simp [normW]) := rfl
  have hE : K.E.x = (normW K)[8]'(by simp [normW]) := rfl
  have hY : K.D.y = (normW K)[9]'(by simp [normW]) := rfl
  rw [hD, hE, hY]
  exact ⟨normW_ne hL _ _ (by decide), normW_ne hL _ _ (by decide), normW_ne hL _ _ (by decide)⟩

/-- A slot written but the table's is not a table slot. -/
theorem other_ne_tbl {K : WinCfg} {size : Nat} (hL : WinLay K size) {x : Nat} (hx : x ∈ winOther K)
    {m : Nat} (h1 : 1 ≤ m) (h8 : m ≤ 8) {y : Nat} (hy : y ∈ [(K.tblPt m).x, (K.tblPt m).y, (K.tblPt m).z]) :
    x ≠ y := by
  obtain ⟨i, hi, rfl, -, -⟩ := tblPt_mem K h1 h8 y hy
  exact hL.tbl_ne (List.mem_append_right _ hx) hi

/-- `D.y` is not a table slot. -/
theorem Dy_tbl {K : WinCfg} {size : Nat} (hL : WinLay K size) {m : Nat} (h1 : 1 ≤ m) (h8 : m ≤ 8)
    {y : Nat} (hy : y ∈ [(K.tblPt m).x, (K.tblPt m).y, (K.tblPt m).z]) : y ≠ K.D.y :=
  (other_ne_tbl hL (by win_mem) h1 h8 hy).symm

theorem tmv_congr {C : Curve} {n : Nat} {base : Addr} {s t : State} {x : Nat}
    (h : wordsVal t.mem base x n = wordsVal s.mem base x n) : tmv C n base t x = tmv C n base s x := by
  show toM _ _ _ = toM _ _ _; rw [h]

theorem tmv_eq {C : Curve} {n : Nat} {base : Addr} {s t : State} {x y : Nat}
    (h : wordsVal t.mem base x n = wordsVal s.mem base y n) : tmv C n base t x = tmv C n base s y := by
  show toM _ _ _ = toM _ _ _; rw [h]

/-! ## Products of the table's numbers, through `D.y` -/

theorem winW_append {K : WinCfg} : ∀ w ∈ winW K ++ winW K, w ∈ winW K := fun _ hw =>
  (List.mem_append.mp hw).elim id id

/-- A copy into a slot written: the other slots keep their numbers. -/
theorem slotCopy_ok {K : WinCfg} {C : Curve} {base : Addr} {size : Nat} (hL : WinLay K size)
    {s : State} (hs : Scr s base size) (hM : ModOkW K.M size C.p s.mem base) {o a : Nat}
    (ho : o ∈ winWs K) (ha : a ∈ winSlots K) (hoa : o ≠ a) :
    WP isa (.block (copy K.M.n o a)) s fun s' => Scr s' base size ∧ KeepRegs (clob K.M.n) s s' ∧
      Unch base (winW K) s.mem s'.mem ∧ ModOkW K.M size C.p s'.mem base ∧
      wordsVal s'.mem base o K.M.n = wordsVal s.mem base a K.M.n ∧
      ∀ x ∈ winSlots K, x ≠ o → wordsVal s'.mem base x K.M.n = wordsVal s.mem base x K.M.n := by
  have hn := hs.nowrap
  obtain hoS := winWs_slots K o ho
  obtain sep := hL.lay.apart o a hoS ha hoa
  refine WP.mono (copy_ok (size := size) K.M.n hs (hL.lay.le o hoS) (hL.lay.le a ha) (by omega_arith))
    fun s' ⟨v, k, O⟩ => ?_
  obtain U : Unch base (winW K) s.mem s'.mem := O.unch.mono fun w hw => by
    rw [List.mem_singleton.mp hw]
    simp only [winW, List.mem_append, List.mem_map]
    exact Or.inl ⟨o, ho, rfl⟩
  refine ⟨hs.of_keepRegs k (by decide), k.mono fun r hr => by
      rw [List.mem_singleton.mp hr]; simp [clob], U,
    hM.unch U (winW_mo hL hM) hn, v, fun x hx hxo => ?_⟩
  exact O.unch.wordsVal (fun w hw => by rw [List.mem_singleton.mp hw]; exact hL.lay.apart x o hx hoS hxo)
    (by have := hL.lay.le x hx; omega_arith)

/-- A product as a one-product program. -/
theorem slotMul1_ok {K : WinCfg} {C : Curve} {base : Addr} {size : Nat} (hL : WinLay K size)
    (hp : UnitMod C.p (2 ^ (64 * K.M.n))) {s : State} (hs : Scr s base size)
    (hM : ModOkW K.M size C.p s.mem base) {o a b : Nat} (ho : o ∈ winWs K) (ha : a ∈ winSlots K)
    (hb : b ∈ winSlots K) (hla : wordsVal s.mem base a K.M.n < C.p)
    (hlb : wordsVal s.mem base b K.M.n < C.p) :
    WP isa (fprogB K.M [.mul o a b]).inline s fun s' => Scr s' base size ∧
      KeepRegs (clob K.M.n) s s' ∧ Unch base (winW K) s.mem s'.mem ∧
      ModOkW K.M size C.p s'.mem base ∧ wordsVal s'.mem base o K.M.n < C.p ∧
      tmv C K.M.n base s' o = tmv C K.M.n base s a * tmv C K.M.n base s b ∧
      ∀ x ∈ winSlots K, x ≠ o → wordsVal s'.mem base x K.M.n = wordsVal s.mem base x K.M.n :=
  fprogB_cons_iff.mpr (WP.mono (slotMul_ok hL hp hs hM ho ha hb hla hlb) fun _ h => WP.block_nil h)

/-- `o = a [b]` (`mulTb`): the slots but `o` keep their numbers. -/
theorem mulTb_ok {K : WinCfg} {C : Curve} {base : Addr} {size : Nat} (hL : WinLay K size)
    (hp : UnitMod C.p (2 ^ (64 * K.M.n))) {s : State} (hs : Scr s base size)
    (hM : ModOkW K.M size C.p s.mem base) {o a b : Nat} (ho : o ∈ winWs K) (ha : a ∈ winSlots K)
    (hb : b ∈ winSlots K) (_hay : a ≠ K.D.y) (_hby : b ≠ K.D.y) (hla : wordsVal s.mem base a K.M.n < C.p)
    (hlb : wordsVal s.mem base b K.M.n < C.p) :
    WP isa (WinCfg.mulTb K o a b).inline s fun s' => Scr s' base size ∧
      KeepRegs (clob K.M.n) s s' ∧ Unch base (winW K) s.mem s'.mem ∧
      ModOkW K.M size C.p s'.mem base ∧ wordsVal s'.mem base o K.M.n < C.p ∧
      tmv C K.M.n base s' o = tmv C K.M.n base s a * tmv C K.M.n base s b ∧
      ∀ x ∈ winSlots K, x ≠ o → x ≠ K.D.y → wordsVal s'.mem base x K.M.n = wordsVal s.mem base x K.M.n :=
  WP.mono (slotMul1_ok hL hp hs hM ho ha hb hla hlb) fun _ ⟨a1, a2, a3, a4, a5, a6, a7⟩ =>
    ⟨a1, a2, a3, a4, a5, a6, fun x hx hxo _ => a7 x hx hxo⟩

/-- `[x] = [x] d` (`mulTx`): the slots but `x` keep their numbers. -/
theorem mulTx_ok {K : WinCfg} {C : Curve} {base : Addr} {size : Nat} (hL : WinLay K size)
    (hp : UnitMod C.p (2 ^ (64 * K.M.n))) {s : State} (hs : Scr s base size)
    (hM : ModOkW K.M size C.p s.mem base) {x d : Nat} (hx : x ∈ winWs K) (hd : d ∈ winSlots K)
    (_hxy : x ≠ K.D.y) (_hdy : d ≠ K.D.y) (hlx : wordsVal s.mem base x K.M.n < C.p)
    (hld : wordsVal s.mem base d K.M.n < C.p) :
    WP isa (WinCfg.mulTx K x d).inline s fun s' => Scr s' base size ∧
      KeepRegs (clob K.M.n) s s' ∧ Unch base (winW K) s.mem s'.mem ∧
      ModOkW K.M size C.p s'.mem base ∧ wordsVal s'.mem base x K.M.n < C.p ∧
      tmv C K.M.n base s' x = tmv C K.M.n base s x * tmv C K.M.n base s d ∧
      ∀ y ∈ winSlots K, y ≠ x → y ≠ K.D.y → wordsVal s'.mem base y K.M.n = wordsVal s.mem base y K.M.n :=
  WP.mono (slotMul1_ok hL hp hs hM hx (winWs_slots K _ hx) hd hlx hld) fun _ ⟨a1, a2, a3, a4, a5, a6, a7⟩ =>
    ⟨a1, a2, a3, a4, a5, a6, fun y hy hyx _ => a7 y hy hyx⟩

/-! ## The prefix products -/

/-- The prefix products of `Z`: `c_1 = Z_1`, `c_{j+1} = c_j Z_{j+1}`. -/
def cprod {C : Curve} (Z : Nat → Fe C) : Nat → Fe C
  | 0 => Z 1
  | 1 => Z 1
  | j + 2 => cprod Z (j + 1) * Z (j + 2)

/-- The table's `Z` in a state. -/
abbrev tz (K : WinCfg) (C : Curve) (base : Addr) (s : State) (j : Nat) : Fe C :=
  tmv C K.M.n base s (K.tblPt j).z

/-- After `c_1` and the products `c_2 … c_{i+1}`, from `s₀`: they in their
slots, and the other slots but `D.y` as in `s₀`. -/
structure PreInv (K : WinCfg) (C : Curve) (base : Addr) (size : Nat) (s₀ : State) (i : Nat)
    (t : State) : Prop where
  scr : Scr t base size
  keep : KeepRegs (clob K.M.n) s₀ t
  unch : Unch base (winW K) s₀.mem t.mem
  mod : ModOkW K.M size C.p t.mem base
  lt : ∀ j, 1 ≤ j → j ≤ i + 1 → wordsVal t.mem base (WinCfg.prodSl K j) K.M.n < C.p
  val : ∀ j, 1 ≤ j → j ≤ i + 1 → tmv C K.M.n base t (WinCfg.prodSl K j) = cprod (tz K C base s₀) j
  same : ∀ x ∈ winSlots K, (∀ j, 1 ≤ j → j ≤ i + 1 → x ≠ WinCfg.prodSl K j) → x ≠ K.D.y →
    wordsVal t.mem base x K.M.n = wordsVal s₀.mem base x K.M.n

/-- A table `Z` is not the slot of a prefix product. -/
theorem tz_same {K : WinCfg} {size : Nat} (hL : WinLay K size) {m : Nat} (h1 : 1 ≤ m) (h8 : m ≤ 8) :
    (K.tblPt m).z ∈ winSlots K ∧ (K.tblPt m).z ≠ K.D.y ∧
      ∀ j, 1 ≤ j → j ≤ 8 → (K.tblPt m).z ≠ WinCfg.prodSl K j :=
  ⟨(tblPt_slots K h1 h8 _ (by simp)).1, Dy_tbl hL h1 h8 (by simp), fun j h1' h8' h =>
    other_ne_tbl hL (prodSl_other h1' h8') h1 h8 (y := (K.tblPt m).z) (by simp) h.symm⟩

/-- `c_1`: `Z_1` copied into `D.z`. -/
theorem prod0_ok {K : WinCfg} {C : Curve} {base : Addr} {size : Nat} (hL : WinLay K size)
    {s₀ : State} (hs : Scr s₀ base size) (hM : ModOkW K.M size C.p s₀.mem base)
    (hz : wordsVal s₀.mem base (K.tblPt 1).z K.M.n < C.p) :
    WP isa (.block (copy K.M.n K.D.z (K.tblPt 1).z)) s₀ (PreInv K C base size s₀ 0) := by
  obtain Dz : K.D.z ∈ winWs K := winOther_ws K _ (by win_mem)
  obtain z1 := tz_same hL (m := 1) (Nat.le_refl _) (by omega_arith)
  refine WP.mono (slotCopy_ok hL hs hM Dz z1.1 (z1.2.2 1 (Nat.le_refl _) (by omega_arith)).symm)
    fun s₁ ⟨s₁s, k₁, U₁, M₁, v₁, e₁⟩ => ⟨s₁s, k₁, U₁, M₁, fun j h1 h0 => ?_, fun j h1 h0 => ?_,
      fun x hx hne _ => e₁ x hx (hne 1 (Nat.le_refl _) (Nat.le_refl _))⟩
  · obtain rfl : j = 1 := by omega_arith
    rw [prodSl_one, v₁]; exact hz
  · obtain rfl : j = 1 := by omega_arith
    rw [prodSl_one, tmv_eq v₁]; rfl

/-- `c_2 … c_8`, from the table's `Z`. -/
theorem prod_ok {K : WinCfg} {C : Curve} {base : Addr} {size : Nat} (hL : WinLay K size)
    (hp : UnitMod C.p (2 ^ (64 * K.M.n))) {P : Point C} {s₀ s₁ : State} (hT : TblOk K C base P 8 s₀)
    (I₀ : PreInv K C base size s₀ 0 s₁) :
    WP isa (WinCfg.seqRange (WinCfg.prodStep K) 7).inline s₁ (PreInv K C base size s₀ 7) := by
  refine seqRange_ok (N := 7) (fun i hi t I => ?_) 7 (Nat.le_refl _) s₁ I₀
  obtain hsa := tz_same hL (m := i + 2) (by omega_arith) (by omega_arith)
  obtain ltb : wordsVal t.mem base (K.tblPt (i + 2)).z K.M.n < C.p := by
    rw [I.same _ hsa.1 (fun j h1 hj => hsa.2.2 j h1 (by omega_arith)) hsa.2.1]
    exact (hT (i + 2) (by omega_arith) (by omega_arith)).1 _ (by simp)
  obtain hoW : WinCfg.prodSl K (i + 2) ∈ winWs K := winOther_ws K _ (prodSl_other (by omega_arith) (by omega_arith))
  obtain haS : WinCfg.prodSl K (i + 1) ∈ winSlots K := winOther_mem (prodSl_other (by omega_arith) (by omega_arith))
  refine WP.mono (mulTb_ok hL hp I.scr I.mod hoW haS hsa.1
    (prodSl_ne_DE hL (j := i + 1) (by omega_arith) (by omega_arith)).2.2 hsa.2.1
    (I.lt (i + 1) (by omega_arith) (by omega_arith)) ltb)
    fun u ⟨su, ku, Uu, Mu, lu, vu, eu⟩ => ?_
  obtain ne : ∀ j, 1 ≤ j → j ≤ i + 1 → WinCfg.prodSl K j ≠ WinCfg.prodSl K (i + 2) := fun j h1 hj h =>
    absurd (prodSl_inj hL h1 (by omega_arith) (by omega_arith) (by omega_arith) h) (by omega_arith)
  obtain ny : ∀ j, 1 ≤ j → j ≤ 8 → WinCfg.prodSl K j ≠ K.D.y := fun j h1 h8 =>
    (prodSl_ne_DE hL h1 h8).2.2
  refine ⟨su, I.keep.trans ku, (I.unch.trans Uu).mono winW_append, Mu, fun j h1 hj => ?_,
    fun j h1 hj => ?_, fun x hx hne hxy => ?_⟩
  · rcases Nat.lt_or_ge j (i + 2) with hj' | hj'
    · rw [eu _ (winOther_mem (prodSl_other h1 (by omega_arith))) (ne j h1 (by omega_arith))
        (ny j h1 (by omega_arith))]
      exact I.lt j h1 (by omega_arith)
    · obtain rfl : j = i + 2 := by omega_arith
      exact lu
  · rcases Nat.lt_or_ge j (i + 2) with hj' | hj'
    · rw [tmv_congr (eu _ (winOther_mem (prodSl_other h1 (by omega_arith))) (ne j h1 (by omega_arith))
        (ny j h1 (by omega_arith)))]
      exact I.val j h1 (by omega_arith)
    · obtain rfl : j = i + 2 := by omega_arith
      rw [vu, I.val (i + 1) (by omega_arith) (by omega_arith),
        tmv_congr (I.same _ hsa.1 (fun j h1 hj => hsa.2.2 j h1 (by omega_arith)) hsa.2.1)]
      rfl
  · rw [eu x hx (hne _ (by omega_arith) (by omega_arith)) hxy]
    exact I.same x hx (fun j h1 hj => hne j h1 (by omega_arith)) hxy

/-! ## Back from entry `8` -/

section Coords
variable {K : WinCfg} {size : Nat} (hL : WinLay K size)
include hL

theorem txy {m m' : Nat} : (K.tblPt m).x ≠ (K.tblPt m').y := by
  rw [tblPt_x, tblPt_y]; exact hL.tbl_ne₂ (by omega_arith)

theorem tyx {m m' : Nat} : (K.tblPt m).y ≠ (K.tblPt m').x := fun h => txy hL h.symm

theorem txx {m m' : Nat} (h1 : 1 ≤ m) (h1' : 1 ≤ m') (h : m ≠ m') : (K.tblPt m).x ≠ (K.tblPt m').x := by
  rw [tblPt_x, tblPt_x]; exact hL.tbl_ne₂ (by omega_arith)

theorem tyy {m m' : Nat} (h1 : 1 ≤ m) (h1' : 1 ≤ m') (h : m ≠ m') : (K.tblPt m).y ≠ (K.tblPt m').y := by
  rw [tblPt_y, tblPt_y]; exact hL.tbl_ne₂ (by omega_arith)

theorem tzx {m m' : Nat} : (K.tblPt m).z ≠ (K.tblPt m').x := by
  rw [tblPt_z, tblPt_x]; exact hL.tbl_ne₂ (by omega_arith)

theorem tzy {m m' : Nat} : (K.tblPt m).z ≠ (K.tblPt m').y := by
  rw [tblPt_z, tblPt_y]; exact hL.tbl_ne₂ (by omega_arith)

/-- `D.x`, `E.x` and `D.y` are not table slots. -/
theorem DE_tbl {m : Nat} (h1 : 1 ≤ m) (h8 : m ≤ 8) :
    ∀ y ∈ [(K.tblPt m).x, (K.tblPt m).y, (K.tblPt m).z], K.D.x ≠ y ∧ K.E.x ≠ y ∧ K.D.y ≠ y := fun y hy =>
  ⟨other_ne_tbl hL (by win_mem) h1 h8 hy, other_ne_tbl hL (by win_mem) h1 h8 hy,
    other_ne_tbl hL (by win_mem) h1 h8 hy⟩

/-- The slot of `c_j`: not `D.x`, `E.x`, `D.y` or a table slot. -/
theorem prodSl_ne {j : Nat} (h1 : 1 ≤ j) (h8 : j ≤ 8) {m : Nat} (hm1 : 1 ≤ m) (hm8 : m ≤ 8) :
    WinCfg.prodSl K j ≠ K.D.x ∧ WinCfg.prodSl K j ≠ K.E.x ∧ WinCfg.prodSl K j ≠ K.D.y ∧
      WinCfg.prodSl K j ≠ (K.tblPt m).x ∧ WinCfg.prodSl K j ≠ (K.tblPt m).y ∧
      WinCfg.prodSl K j ≠ (K.tblPt m).z := by
  obtain o := prodSl_other (K := K) h1 h8
  obtain d := prodSl_ne_DE hL h1 h8
  exact ⟨d.1, d.2.1, d.2.2, other_ne_tbl hL o hm1 hm8 (by simp), other_ne_tbl hL o hm1 hm8 (by simp),
    other_ne_tbl hL o hm1 hm8 (by simp)⟩

end Coords

theorem prodSl_slots {K : WinCfg} {j : Nat} (h1 : 1 ≤ j) (h8 : j ≤ 8) : WinCfg.prodSl K j ∈ winSlots K :=
  winOther_mem (prodSl_other h1 h8)

theorem cprod_succ {C : Curve} (Z : Nat → Fe C) {m : Nat} (h : 2 ≤ m) :
    cprod Z m = cprod Z (m - 1) * Z m := by
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 2 := ⟨m - 2, by omega_arith⟩
  rfl

theorem cprod_ne_zero {C : Curve} (hC : Law C) {Z : Nat → Fe C} (hZ : ∀ j, 1 ≤ j → j ≤ 8 → Z j ≠ 0) :
    ∀ m, 1 ≤ m → m ≤ 8 → cprod Z m ≠ 0
  | 0, h, _ => absurd h (by omega_arith)
  | 1, _, _ => hZ 1 (Nat.le_refl _) (by omega_arith)
  | j + 2, _, h8 => hC.mul_ne_zero (cprod_ne_zero hC hZ (j + 1) (by omega_arith) (by omega_arith)) (hZ _ (by omega_arith) h8)

/-- The table and the products as the inversion leaves them: `c_1 … c_7`, and
the entries' `X`, `Y`, `Z` (nonzero). -/
structure BackStart (K : WinCfg) (C : Curve) (base : Addr) (u₀ : State) (X Y Z : Nat → Fe C) : Prop where
  c : ∀ j, 1 ≤ j → j ≤ 7 → wordsVal u₀.mem base (WinCfg.prodSl K j) K.M.n < C.p ∧
    tmv C K.M.n base u₀ (WinCfg.prodSl K j) = cprod Z j
  x : ∀ j, 1 ≤ j → j ≤ 8 → wordsVal u₀.mem base (K.tblPt j).x K.M.n < C.p ∧
    tmv C K.M.n base u₀ (K.tblPt j).x = X j
  y : ∀ j, 1 ≤ j → j ≤ 8 → wordsVal u₀.mem base (K.tblPt j).y K.M.n < C.p ∧
    tmv C K.M.n base u₀ (K.tblPt j).y = Y j
  z : ∀ j, 1 ≤ j → j ≤ 8 → wordsVal u₀.mem base (K.tblPt j).z K.M.n < C.p ∧
    tmv C K.M.n base u₀ (K.tblPt j).z = Z j
  nz : ∀ j, 1 ≤ j → j ≤ 8 → Z j ≠ 0

/-- After entries `8 … 9 - i`: `c_{8-i}^(p-2)` in `E.x`, those entries' `X`,
`Y` by their `Z^(p-2)`, the other slots but `D.x` and `D.y` as at `u₀`, and
the registers but `rs` kept. -/
structure BackInv (K : WinCfg) (C : Curve) (base : Addr) (size : Nat) (rs : List Reg) (u₀ : State)
    (X Y Z : Nat → Fe C) (i : Nat) (t : State) : Prop where
  scr : Scr t base size
  keep : KeepRegs rs u₀ t
  unch : Unch base (winW K) u₀.mem t.mem
  mod : ModOkW K.M size C.p t.mem base
  ex_lt : wordsVal t.mem base K.E.x K.M.n < C.p
  ex : tmv C K.M.n base t K.E.x = cprod Z (8 - i) ^ (C.p - 2)
  done : ∀ j, 8 - i < j → j ≤ 8 →
    wordsVal t.mem base (K.tblPt j).x K.M.n < C.p ∧ wordsVal t.mem base (K.tblPt j).y K.M.n < C.p ∧
    tmv C K.M.n base t (K.tblPt j).x = X j * Z j ^ (C.p - 2) ∧
    tmv C K.M.n base t (K.tblPt j).y = Y j * Z j ^ (C.p - 2)
  same : ∀ x ∈ winSlots K, x ≠ K.D.x → x ≠ K.E.x → x ≠ K.D.y →
    (∀ j, 8 - i < j → j ≤ 8 → x ≠ (K.tblPt j).x ∧ x ≠ (K.tblPt j).y) →
    wordsVal t.mem base x K.M.n = wordsVal u₀.mem base x K.M.n

/-- Entry `m = 8 - i` (`2 ≤ m`). -/
theorem back_step {K : WinCfg} {C : Curve} {base : Addr} {size : Nat} (hL : WinLay K size)
    (hp : UnitMod C.p (2 ^ (64 * K.M.n))) (hC : Law C) {rs : List Reg} (hrs : ∀ r ∈ clob K.M.n, r ∈ rs)
    {u₀ : State} {X Y Z : Nat → Fe C}
    (B : BackStart K C base u₀ X Y Z) {i : Nat} (hi : i < 7) {t : State}
    (I : BackInv K C base size rs u₀ X Y Z i t) :
    WP isa (WinCfg.backStep K (8 - i)).inline t (BackInv K C base size rs u₀ X Y Z (i + 1)) := by
  generalize hm : 8 - i = m
  have hm2 : 2 ≤ m := by omega_arith
  have hm8 : m ≤ 8 := by omega_arith
  have hmi : 8 - (i + 1) = m - 1 := by omega_arith
  have dDE := DE_ne hL
  have tm := DE_tbl hL (m := m) (by omega_arith) hm8
  have pc := prodSl_ne hL (j := m - 1) (by omega_arith) (by omega_arith) (m := m) (by omega_arith) hm8
  have Dw : K.D.x ∈ winWs K := winOther_ws K _ (by win_mem)
  have Ew : K.E.x ∈ winWs K := winOther_ws K _ (by win_mem)
  have st := tblPt_slots K (m := m) (by omega_arith) hm8
  have xw := (st _ (by simp : (K.tblPt m).x ∈ _)).2
  have yw := (st _ (by simp : (K.tblPt m).y ∈ _)).2
  have zS := (st _ (by simp : (K.tblPt m).z ∈ _)).1
  -- What is not done at `t`.
  have nd : ∀ {x}, x ∈ winSlots K → x ≠ K.D.x → x ≠ K.E.x → x ≠ K.D.y → (∀ j, m < j → j ≤ 8 →
      x ≠ (K.tblPt j).x ∧ x ≠ (K.tblPt j).y) → wordsVal t.mem base x K.M.n = wordsVal u₀.mem base x K.M.n :=
    fun hx h1 h2 h3 h4 => I.same _ hx h1 h2 h3 fun j hj hj' => h4 j (by omega_arith) hj'
  have cS := prodSl_slots (K := K) (j := m - 1) (by omega_arith) (by omega_arith)
  have ec : wordsVal t.mem base (WinCfg.prodSl K (m - 1)) K.M.n =
      wordsVal u₀.mem base (WinCfg.prodSl K (m - 1)) K.M.n :=
    nd cS pc.1 pc.2.1 pc.2.2.1 fun j hj hj' =>
      have h := prodSl_ne hL (j := m - 1) (by omega_arith) (by omega_arith) (m := j) (by omega_arith) hj'
      ⟨h.2.2.2.1, h.2.2.2.2.1⟩
  have ez : wordsVal t.mem base (K.tblPt m).z K.M.n = wordsVal u₀.mem base (K.tblPt m).z K.M.n :=
    nd zS (tm _ (by simp)).1.symm (tm _ (by simp)).2.1.symm (tm _ (by simp)).2.2.symm
      fun j _ _ => ⟨tzx hL, tzy hL⟩
  have ex0 : wordsVal t.mem base (K.tblPt m).x K.M.n = wordsVal u₀.mem base (K.tblPt m).x K.M.n :=
    nd (winWs_slots K _ xw) (tm _ (by simp)).1.symm (tm _ (by simp)).2.1.symm (tm _ (by simp)).2.2.symm
      fun j hj _ => ⟨txx hL (by omega_arith) (by omega_arith) (by omega_arith), txy hL⟩
  have ey0 : wordsVal t.mem base (K.tblPt m).y K.M.n = wordsVal u₀.mem base (K.tblPt m).y K.M.n :=
    nd (winWs_slots K _ yw) (tm _ (by simp)).1.symm (tm _ (by simp)).2.1.symm (tm _ (by simp)).2.2.symm
      fun j hj _ => ⟨tyx hL, tyy hL (by omega_arith) (by omega_arith) (by omega_arith)⟩
  have hcm := cprod_succ Z hm2
  have nz := cprod_ne_zero hC B.nz (m - 1) (by omega_arith) (by omega_arith)
  obtain ⟨tr1, tr2⟩ := trick_step hC nz (B.nz m (by omega_arith) hm8)
  rw [← hcm] at tr1 tr2
  rw [WinCfg.backStep]
  -- `D.x = E.x c_{m-1}`.
  refine WP.seq (WP.mono (slotMul1_ok hL hp I.scr I.mod Dw (winWs_slots K _ Ew) cS I.ex_lt
    (by rw [ec]; exact (B.c _ (by omega_arith) (by omega_arith)).1)) fun t₁ ⟨s₁, k₁, U₁, M₁, l₁, v₁, e₁⟩ => ?_)
  have ex₁ := e₁ _ (winWs_slots K _ Ew) (Ne.symm dDE.1)
  -- `E.x = E.x Z_m`.
  refine WP.seq (WP.mono (mulTb_ok hL hp s₁ M₁ Ew (winWs_slots K _ Ew) zS dDE.2.2.symm
    (tm _ (by simp)).2.2.symm (by rw [ex₁]; exact I.ex_lt)
    (by rw [e₁ _ zS (tm _ (by simp)).1.symm, ez]; exact (B.z m (by omega_arith) hm8).1))
    fun t₂ ⟨s₂, k₂, U₂, M₂, l₂, v₂, e₂⟩ => ?_)
  have dx₂ := e₂ _ (winWs_slots K _ Dw) dDE.1 dDE.2.1.symm
  have xx₂ : wordsVal t₂.mem base (K.tblPt m).x K.M.n = wordsVal u₀.mem base (K.tblPt m).x K.M.n := by
    rw [e₂ _ (winWs_slots K _ xw) (tm _ (by simp)).2.1.symm (tm _ (by simp)).2.2.symm,
      e₁ _ (winWs_slots K _ xw) (tm _ (by simp)).1.symm, ex0]
  -- `X_m = X_m D.x`.
  refine WP.seq (WP.mono (mulTx_ok hL hp s₂ M₂ xw (winWs_slots K _ Dw) (tm _ (by simp)).2.2.symm
    dDE.2.1.symm (by rw [xx₂]; exact (B.x m (by omega_arith) hm8).1) (by rw [dx₂]; exact l₁))
    fun t₃ ⟨s₃, k₃, U₃, M₃, l₃, v₃, e₃⟩ => ?_)
  have dx₃ := e₃ _ (winWs_slots K _ Dw) (tm _ (by simp)).1 dDE.2.1.symm
  have yy₃ : wordsVal t₃.mem base (K.tblPt m).y K.M.n = wordsVal u₀.mem base (K.tblPt m).y K.M.n := by
    rw [e₃ _ (winWs_slots K _ yw) (tyx hL) (tm _ (by simp)).2.2.symm,
      e₂ _ (winWs_slots K _ yw) (tm _ (by simp)).2.1.symm (tm _ (by simp)).2.2.symm,
      e₁ _ (winWs_slots K _ yw) (tm _ (by simp)).1.symm, ey0]
  -- `Y_m = Y_m D.x`.
  refine WP.mono (mulTx_ok hL hp s₃ M₃ yw (winWs_slots K _ Dw) (tm _ (by simp)).2.2.symm
    dDE.2.1.symm (by rw [yy₃]; exact (B.y m (by omega_arith) hm8).1)
    (by rw [dx₃, dx₂]; exact l₁)) fun t₄ ⟨s₄, k₄, U₄, M₄, l₄, v₄, e₄⟩ => ?_
  -- Every slot but the five written keeps its number.
  have keep4 : ∀ x ∈ winSlots K, x ≠ K.D.x → x ≠ K.E.x → x ≠ K.D.y → x ≠ (K.tblPt m).x →
      x ≠ (K.tblPt m).y → wordsVal t₄.mem base x K.M.n = wordsVal t.mem base x K.M.n :=
    fun x hx h1 h2 hy h3 h4 => by rw [e₄ x hx h4 hy, e₃ x hx h3 hy, e₂ x hx h2 hy, e₁ x hx h1]
  have vD : tmv C K.M.n base t₁ K.D.x = Z m ^ (C.p - 2) := by
    rw [v₁, I.ex, hm, tmv_congr ec, (B.c _ (by omega_arith) (by omega_arith)).2]; exact tr1
  have vE : tmv C K.M.n base t₂ K.E.x = cprod Z (m - 1) ^ (C.p - 2) := by
    rw [v₂, tmv_congr ex₁, I.ex, hm, tmv_congr (e₁ _ zS (tm _ (by simp)).1.symm), tmv_congr ez,
      (B.z m (by omega_arith) hm8).2]; exact tr2
  have ex₄ : wordsVal t₄.mem base K.E.x K.M.n = wordsVal t₂.mem base K.E.x K.M.n := by
    rw [e₄ _ (winWs_slots K _ Ew) (tm _ (by simp)).2.1 dDE.2.2.symm,
      e₃ _ (winWs_slots K _ Ew) (tm _ (by simp)).2.1 dDE.2.2.symm]
  have xx₄ : wordsVal t₄.mem base (K.tblPt m).x K.M.n = wordsVal t₃.mem base (K.tblPt m).x K.M.n :=
    e₄ _ (winWs_slots K _ xw) (txy hL) (tm _ (by simp)).2.2.symm
  refine ⟨s₄, I.keep.trans ((k₁.trans (k₂.trans (k₃.trans k₄))).mono hrs),
    (I.unch.trans (U₁.trans (U₂.trans (U₃.trans U₄)))).mono fun w hw => ?_, M₄,
    by rw [ex₄]; exact l₂, by rw [hmi, tmv_congr ex₄, vE], fun j hj hj8 => ?_, fun x hx h1 h2 hy h3 => ?_⟩
  · simp only [List.mem_append] at hw; rcases hw with hw | hw | hw | hw | hw <;> exact hw
  · rcases Nat.lt_or_ge m j with hj' | hj'
    · obtain ⟨a1, a2, a3, a4⟩ := I.done j (by omega_arith) hj8
      have tj := DE_tbl hL (m := j) (by omega_arith) hj8
      have ex : wordsVal t₄.mem base (K.tblPt j).x K.M.n = wordsVal t.mem base (K.tblPt j).x K.M.n :=
        keep4 _ (tblPt_slots K (m := j) (by omega_arith) hj8 _ (by simp)).1 (tj _ (by simp)).1.symm
          (tj _ (by simp)).2.1.symm (tj _ (by simp)).2.2.symm
          (txx hL (by omega_arith) (by omega_arith) (by omega_arith)) (txy hL)
      have ey : wordsVal t₄.mem base (K.tblPt j).y K.M.n = wordsVal t.mem base (K.tblPt j).y K.M.n :=
        keep4 _ (tblPt_slots K (m := j) (by omega_arith) hj8 _ (by simp)).1 (tj _ (by simp)).1.symm
          (tj _ (by simp)).2.1.symm (tj _ (by simp)).2.2.symm
          (tyx hL) (tyy hL (by omega_arith) (by omega_arith) (by omega_arith))
      exact ⟨by rw [ex]; exact a1, by rw [ey]; exact a2, by rw [tmv_congr ex]; exact a3,
        by rw [tmv_congr ey]; exact a4⟩
    · obtain rfl : j = m := by omega_arith
      refine ⟨by rw [xx₄]; exact l₃, l₄, ?_, ?_⟩
      · rw [tmv_congr xx₄, v₃, tmv_congr xx₂, (B.x j (by omega_arith) hj8).2, tmv_congr dx₂, vD]
      · rw [v₄, tmv_congr yy₃, (B.y j (by omega_arith) hj8).2, tmv_congr dx₃, tmv_congr dx₂, vD]
  · have hm' := h3 m (by omega_arith) hm8
    rw [keep4 x hx h1 h2 hy hm'.1 hm'.2]
    exact I.same x hx h1 h2 hy fun j hj hj' => h3 j (by omega_arith) hj'

/-- The start of the back substitution: nothing done, `c_8^(p-2)` in `E.x`. -/
theorem BackInv.start {K : WinCfg} {C : Curve} {base : Addr} {size : Nat} {rs : List Reg} {u₀ : State}
    {X Y Z : Nat → Fe C} (hs : Scr u₀ base size) (hM : ModOkW K.M size C.p u₀.mem base)
    (hel : wordsVal u₀.mem base K.E.x K.M.n < C.p)
    (hev : tmv C K.M.n base u₀ K.E.x = cprod Z 8 ^ (C.p - 2)) : BackInv K C base size rs u₀ X Y Z 0 u₀ :=
  ⟨hs, ⟨fun _ _ => rfl, rfl, rfl⟩, Unch.refl _ _ _, hM, hel, hev, fun j hj hj' => absurd hj' (by omega_arith),
    fun _ _ _ _ _ _ => rfl⟩

/-- The entries' `X` and `Y` by their `Z^(p-2)`: entries `8 … 2`, from
`c_8^(p-2)` in `E.x`. -/
theorem back_ok {K : WinCfg} {C : Curve} {base : Addr} {size : Nat} (hL : WinLay K size)
    (hp : UnitMod C.p (2 ^ (64 * K.M.n))) (hC : Law C) {u₀ : State} {X Y Z : Nat → Fe C}
    (B : BackStart K C base u₀ X Y Z) (hs : Scr u₀ base size) (hM : ModOkW K.M size C.p u₀.mem base)
    (hel : wordsVal u₀.mem base K.E.x K.M.n < C.p)
    (hev : tmv C K.M.n base u₀ K.E.x = cprod Z 8 ^ (C.p - 2)) :
    WP isa (WinCfg.seqRange (fun i => WinCfg.backStep K (8 - i)) 7).inline u₀
      (BackInv K C base size (clob K.M.n) u₀ X Y Z 7) :=
  seqRange_ok (N := 7) (fun _ hi _ I => back_step hL hp hC (fun _ h => h) B hi I) 7 (Nat.le_refl _) u₀
    (BackInv.start hs hM hel hev)

/-- Entry `1`, by `E.x = Z_1^(p-2)`: every entry's `X` and `Y` by its `Z^(p-2)`. -/
theorem backOne_ok {K : WinCfg} {C : Curve} {base : Addr} {size : Nat} (hL : WinLay K size)
    (hp : UnitMod C.p (2 ^ (64 * K.M.n))) {rs : List Reg} (hrs : ∀ r ∈ clob K.M.n, r ∈ rs)
    {u₀ : State} {X Y Z : Nat → Fe C}
    (B : BackStart K C base u₀ X Y Z) {t : State} (I : BackInv K C base size rs u₀ X Y Z 7 t) :
    WP isa (WinCfg.backOne K).inline t fun t => Scr t base size ∧
      KeepRegs rs u₀ t ∧ Unch base (winW K) u₀.mem t.mem ∧ ModOkW K.M size C.p t.mem base ∧
      ∀ j, 1 ≤ j → j ≤ 8 →
        wordsVal t.mem base (K.tblPt j).x K.M.n < C.p ∧ wordsVal t.mem base (K.tblPt j).y K.M.n < C.p ∧
        tmv C K.M.n base t (K.tblPt j).x = X j * Z j ^ (C.p - 2) ∧
        tmv C K.M.n base t (K.tblPt j).y = Y j * Z j ^ (C.p - 2) := by
  obtain dDE := DE_ne hL
  obtain Ew : K.E.x ∈ winWs K := winOther_ws K _ (by win_mem)
  obtain st := tblPt_slots K (m := 1) (Nat.le_refl _) (by omega_arith)
  obtain xw := (st _ (by simp : (K.tblPt 1).x ∈ _)).2
  obtain yw := (st _ (by simp : (K.tblPt 1).y ∈ _)).2
  obtain t1 := DE_tbl hL (m := 1) (Nat.le_refl _) (by omega_arith)
  obtain ex1 : wordsVal t.mem base (K.tblPt 1).x K.M.n = wordsVal u₀.mem base (K.tblPt 1).x K.M.n :=
    I.same _ (winWs_slots K _ xw) (t1 _ (by simp)).1.symm (t1 _ (by simp)).2.1.symm (t1 _ (by simp)).2.2.symm
      fun j hj _ => ⟨txx hL (by omega_arith) (by omega_arith) (by omega_arith), txy hL⟩
  obtain ey1 : wordsVal t.mem base (K.tblPt 1).y K.M.n = wordsVal u₀.mem base (K.tblPt 1).y K.M.n :=
    I.same _ (winWs_slots K _ yw) (t1 _ (by simp)).1.symm (t1 _ (by simp)).2.1.symm (t1 _ (by simp)).2.2.symm
      fun j hj _ => ⟨tyx hL, tyy hL (by omega_arith) (by omega_arith) (by omega_arith)⟩
  rw [WinCfg.backOne]
  refine WP.seq (WP.mono (mulTx_ok hL hp I.scr I.mod xw (winWs_slots K _ Ew) (t1 _ (by simp)).2.2.symm
    dDE.2.2.symm (by rw [ex1]; exact (B.x 1 (Nat.le_refl _) (by omega_arith)).1) I.ex_lt)
    fun t₁ ⟨s₁, k₁, U₁, M₁, l₁, v₁, e₁⟩ => ?_)
  obtain ee₁ := e₁ _ (winWs_slots K _ Ew) (t1 _ (by simp)).2.1 dDE.2.2.symm
  refine WP.mono (mulTx_ok hL hp s₁ M₁ yw (winWs_slots K _ Ew) (t1 _ (by simp)).2.2.symm
    dDE.2.2.symm
    (by rw [e₁ _ (winWs_slots K _ yw) (tyx hL) (t1 _ (by simp)).2.2.symm, ey1];
        exact (B.y 1 (Nat.le_refl _) (by omega_arith)).1)
    (by rw [ee₁]; exact I.ex_lt)) fun t₂ ⟨s₂, k₂, U₂, M₂, l₂, v₂, e₂⟩ => ?_
  refine ⟨s₂, I.keep.trans ((k₁.trans k₂).mono hrs), (I.unch.trans (U₁.trans U₂)).mono fun w hw => ?_, M₂,
    fun j hj hj8 => ?_⟩
  · simp only [List.mem_append] at hw; rcases hw with hw | hw | hw <;> exact hw
  · rcases Nat.lt_or_ge 1 j with hj' | hj'
    · obtain ⟨a1, a2, a3, a4⟩ := I.done j (by omega_arith) hj8
      obtain tj := DE_tbl hL (m := j) (by omega_arith) hj8
      obtain ex : wordsVal t₂.mem base (K.tblPt j).x K.M.n = wordsVal t.mem base (K.tblPt j).x K.M.n := by
        obtain h := (tblPt_slots K (m := j) (by omega_arith) hj8 _ (by simp : (K.tblPt j).x ∈ _)).1
        rw [e₂ _ h (txy hL) (tj _ (by simp)).2.2.symm,
          e₁ _ h (txx hL (by omega_arith) (by omega_arith) (by omega_arith)) (tj _ (by simp)).2.2.symm]
      obtain ey : wordsVal t₂.mem base (K.tblPt j).y K.M.n = wordsVal t.mem base (K.tblPt j).y K.M.n := by
        obtain h := (tblPt_slots K (m := j) (by omega_arith) hj8 _ (by simp : (K.tblPt j).y ∈ _)).1
        rw [e₂ _ h (tyy hL (by omega_arith) (by omega_arith) (by omega_arith)) (tj _ (by simp)).2.2.symm,
          e₁ _ h (tyx hL) (tj _ (by simp)).2.2.symm]
      exact ⟨by rw [ex]; exact a1, by rw [ey]; exact a2, by rw [tmv_congr ex]; exact a3,
        by rw [tmv_congr ey]; exact a4⟩
    · obtain rfl : j = 1 := by omega_arith
      obtain xx₂ := e₂ _ (winWs_slots K _ xw) (txy hL) (t1 _ (by simp)).2.2.symm
      refine ⟨by rw [xx₂]; exact l₁, l₂, ?_, ?_⟩
      · rw [tmv_congr xx₂, v₁, tmv_congr ex1, (B.x 1 (Nat.le_refl _) (by omega_arith)).2, I.ex]; rfl
      · rw [v₂, tmv_congr (e₁ _ (winWs_slots K _ yw) (tyx hL) (t1 _ (by simp)).2.2.symm), tmv_congr ey1,
          (B.y 1 (Nat.le_refl _) (by omega_arith)).2, tmv_congr ee₁, I.ex]; rfl

/-! ## The loop of `backL`

Where the products are calls (`WinCfg.callL`), entries `8` down to `3` are a
loop (`backStepL`), the offsets of entry `m`'s products from `rbx`, which
points at `c_{m-1}` and which the calls keep: `c_{m-1}` at `rbx`, entry
`m`'s slots at `3 rbx` plus a constant. Each of its products runs as `opProg`
of the offsets `rbx` gives (`slotMulL_ok`): its arguments' block leaves the
state that the offsets' immediates leave (`argsL_iff`). -/

theorem exec_mov32_immB (r : Reg) (v : BitVec 32) (s : State) :
    isa.exec (.mov32 r (.imm v)) s = some (s.setReg32 r v) := rfl

/-- A product by a call of `M`'s function (`Mont.callOf`), for offsets it takes. -/
theorem opProg_mul_call {f : String} {body : Prog isa} {M : Mod} (hc : Mont.callOf M = some (f, body))
    (hfn : M.fn = none) {o a b : Nat} (hl : Mont.lowArgs M.n o a b = true) :
    opProg M (.mul o a b) = Mont.mulCall f body o a b := by
  simp only [opProg, fnCall?, hfn, Option.bind_none, Option.getD_none, opCall?, callFn?, hc, hl, ↓reduceIte,
    Option.getD_some]

/-- `sub rbx, d` then `cmp rbx, k`, for `rbx = x ≥ d`. -/
theorem subCmpRbx_ok (s : State) {x d k : Nat} (hx : x < 2 ^ 31) (hd : d ≤ x) (hd' : d < 2 ^ 31)
    (hk : k < 2 ^ 31) (hb : s.gpr .rbx = BitVec.ofNat 64 x) :
    WP isa (.block [.alu .sub .rbx (.imm (BitVec.ofNat 32 d)), .alu .cmp .rbx (.imm (BitVec.ofNat 32 k))]) s
      fun s' => s'.gpr .rbx = BitVec.ofNat 64 (x - d) ∧ s'.zf = some (decide (x - d = k)) ∧
        s'.mem = s.mem ∧ KeepRegs [.rbx] s s' := by
  rw [show ([.alu .sub .rbx (.imm (BitVec.ofNat 32 d)), .alu .cmp .rbx (.imm (BitVec.ofNat 32 k))] : List Instr) =
    [.alu .sub .rbx (.imm (BitVec.ofNat 32 d))] ++ [.alu .cmp .rbx (.imm (BitVec.ofNat 32 k))] from rfl,
    WP.block_append_iff]
  have hsub : WP isa (.block [.alu .sub .rbx (.imm (BitVec.ofNat 32 d))]) s fun s' =>
      s'.gpr .rbx = BitVec.ofNat 64 (x - d) ∧ Keeps [.rbx] s s' := by
    apply WP.of_runBlock
    simp only [runBlock_cons, runStep_some, runBlock_nil, exec, execAlu, readSrc, Option.bind_some,
      RegUpd.gpr_setReg, ite_true, Option.some.injEq, exists_eq_left', hb]
    refine ⟨?_, fun r hr => ?_, rfl, rfl, rfl⟩
    · have e : (BitVec.ofNat 32 d).signExtend 64 = BitVec.ofNat 64 d := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_signExtend]
        simp [BitVec.toNat_ofNat, BitVec.msb_eq_decide]
        split <;> omega_arith
      rw [e]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega_arith
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      simp only [RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, hr, ite_false]
  refine WP.mono hsub fun t ⟨bt, kt⟩ => WP.mono (cmpRbxImm_ok t (by omega_arith) hk bt)
    fun t' ⟨zt, kt'⟩ => ⟨by rw [kt'.1 _ (by simp)]; exact bt, zt, by rw [kt'.2.1, kt.2.1],
      ⟨fun r hr => by rw [kt'.1 r (by simp), kt.1 r hr], by rw [kt'.2.2.1, kt.2.2.1], by rw [kt'.2.2.2, kt.2.2.2]⟩⟩

/-- `mov ebx, v`. -/
theorem movRbxB_ok (s : State) {v : Nat} (hv : v < 2 ^ 32) :
    WP isa (.block [.mov32 .rbx (.imm (BitVec.ofNat 32 v))]) s fun s' =>
      s'.gpr .rbx = BitVec.ofNat 64 v ∧ s'.mem = s.mem ∧ KeepRegs [.rbx] s s' := by
  rw [WP.block_cons_iff, exec_mov32_immB]
  refine ⟨_, rfl, WP.block_nil ⟨?_, rfl, fun r hr => ?_, rfl, rfl⟩⟩
  · show (BitVec.ofNat 32 v).setWidth 64 = BitVec.ofNat 64 v
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega_arith
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    exact RegUpd.gpr_setReg_of_ne s _ hr

/-- What an offset of a call (`WinCfg.ArgL`) is in `s`: `o`. -/
def ArgResL (s : State) : WinCfg.ArgL → Nat → Prop
  | .inl o', o => o' = o
  | .inr (false, d), o => s.gpr .rbx + BitVec.ofInt 64 (d : Int) = BitVec.ofNat 64 o ∧ o < 2 ^ 32
  | .inr (true, d), o => s.gpr .rbx + s.gpr .rbx * BitVec.ofNat 64 2 + BitVec.ofInt 64 (d : Int) =
      BitVec.ofNat 64 o ∧ o < 2 ^ 32

theorem ArgResL.setReg32 {s : State} {x : WinCfg.ArgL} {o : Nat} (h : ArgResL s x o) {r : Reg}
    (hr : r ≠ .rbx) (v : BitVec 32) : ArgResL (s.setReg32 r v) x o := by
  have e : (s.setReg32 r v).gpr .rbx = s.gpr .rbx := RegUpd.gpr_setReg_of_ne s _ (fun h => hr h.symm)
  rcases x with o' | ⟨k3, d⟩
  · exact h
  · cases k3
    · show (s.setReg32 r v).gpr .rbx + _ = _ ∧ _; rw [e]; exact h
    · show (s.setReg32 r v).gpr .rbx + (s.setReg32 r v).gpr .rbx * _ + _ = _ ∧ _; rw [e]; exact h

/-- `rbx + d` or `3 rbx + d`, for `rbx = B`. -/
theorem argResL_inr {s : State} {B d o : Nat} (k3 : Bool) (hb : s.gpr .rbx = BitVec.ofNat 64 B)
    (ho : o = (if k3 then 3 * B else B) + d) (hlt : o < 2 ^ 32) : ArgResL s (.inr (k3, d)) o := by
  subst ho
  cases k3
  · refine ⟨?_, hlt⟩
    rw [hb, BitVec.ofInt_natCast]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Bool.false_eq_true, ↓reduceIte]
    omega_arith
  · refine ⟨?_, hlt⟩
    rw [hb, BitVec.ofInt_natCast]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, ↓reduceIte] at hlt ⊢
    omega_arith

theorem argL_exec {r : Reg} {x : WinCfg.ArgL} {s : State} {o : Nat} (h : ArgResL s x o) :
    isa.exec (WinCfg.argL r x) s = some (s.setReg32 r (BitVec.ofNat 32 o)) := by
  have w : ∀ {v : BitVec 64}, v = BitVec.ofNat 64 o → o < 2 ^ 32 →
      some (s.setReg r v) = some (s.setReg32 r (BitVec.ofNat 32 o)) := fun hv hlt => by
    rw [hv]
    show some (s.setReg r _) = some (s.setReg r ((BitVec.ofNat 32 o).setWidth 64))
    congr 2
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega_arith
  rcases x with o' | ⟨k3, d⟩
  · simp only [ArgResL] at h; subst h; rfl
  · cases k3
    · exact w h.1 h.2
    · exact w h.1 h.2

/-- A call's arguments from offsets that may be `rbx` or `3 rbx` plus a
constant leave the state that their immediates leave. -/
theorem argsL_iff {xo xa xb : WinCfg.ArgL} {o a b : Nat} {s : State}
    (ho : ArgResL s xo o) (ha : ArgResL s xa a) (hb : ArgResL s xb b) {Q : State → Prop} :
    WP isa (.block [WinCfg.argL .rsi xo, WinCfg.argL .rdx xa, WinCfg.argL .rcx xb]) s Q ↔
      WP isa (.block [.mov32 .rsi (.imm (BitVec.ofNat 32 o)), .mov32 .rdx (.imm (BitVec.ofNat 32 a)),
        .mov32 .rcx (.imm (BitVec.ofNat 32 b))]) s Q := by
  rw [WP.block_cons_iff, WP.block_cons_iff, argL_exec ho, exec_mov32_immB]
  simp only [Option.some.injEq, exists_eq_left']
  rw [WP.block_cons_iff, WP.block_cons_iff,
    argL_exec (ha.setReg32 (r := .rsi) (by decide) (BitVec.ofNat 32 o)), exec_mov32_immB]
  simp only [Option.some.injEq, exists_eq_left']
  rw [WP.block_cons_iff, WP.block_cons_iff,
    argL_exec ((hb.setReg32 (r := .rsi) (by decide) (BitVec.ofNat 32 o)).setReg32 (r := .rdx) (by decide)
      (BitVec.ofNat 32 a)), exec_mov32_immB]

theorem mulCallL_iff {f : String} {body : Prog isa} {xo xa xb : WinCfg.ArgL} {o a b : Nat} {s : State}
    (ho : ArgResL s xo o) (ha : ArgResL s xa a) (hb : ArgResL s xb b) {Q : State → Prop} :
    WP isa (WinCfg.mulCallL f body xo xa xb).inline s Q ↔ WP isa (Mont.mulCall f body o a b).inline s Q := by
  simp only [WinCfg.mulCallL, Mont.mulCall, Code.inline]
  rw [WP.seq_iff, WP.seq_iff, argsL_iff ho ha hb]

/-- What `callL` says of the products and the slots. -/
theorem callL_some {K : WinCfg} {f : String} {body : Prog isa} (h : WinCfg.callL K = some (f, body)) :
    Mont.callOf K.M = some (f, body) ∧ K.M.fn = none ∧ WinCfg.layoutL K = true ∧
      ∀ i < 6, WinCfg.backLowL K (8 - i) = true := by
  unfold WinCfg.callL at h
  split at h
  · rename_i fb hc
    split at h
    · rename_i hb
      obtain rfl := Option.some.inj h
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, List.all_eq_true, List.mem_range] at hb
      exact ⟨hc, hb.1.1, hb.1.2, fun i hi => hb.2 i hi⟩
    · cases h
  · cases h

/-- The offsets of the nine-word products, below `2^31`. -/
theorem lowArgs9_lt {o a b : Nat} (h : Mont.lowArgs 9 o a b = true) : o < 2 ^ 31 ∧ a < 2 ^ 31 ∧ b < 2 ^ 31 := by
  simp only [Mont.lowArgs, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · rcases h1 with h | h <;> omega_using [h]
  · rcases h2 with h | h <;> omega_using [h]
  · rcases h3 with h | h <;> omega_using [h]

/-- The six-word products' offsets, below `2^31`. -/
theorem lowArgs6_lt {o a b : Nat} (h : Mont.lowArgs 6 o a b = true) : o < 2 ^ 31 ∧ a < 2 ^ 31 ∧ b < 2 ^ 31 := by
  simp only [Mont.lowArgs, show ¬ (6 = 9) by decide, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  simp only [Mont.fnTmp6] at h1 h2 h3
  refine ⟨?_, ?_, ?_⟩
  · rcases h1 with h | h <;> omega_using [h]
  · rcases h2 with h | h <;> omega_using [h]
  · rcases h3 with h | h <;> omega_using [h]

/-- The offsets of a call of the products' function (`Mont.callOf`), below `2^31`. -/
theorem lowArgs_lt {M : Mod} {f : String} {body : Prog isa} (hc : Mont.callOf M = some (f, body))
    {o a b : Nat} (h : Mont.lowArgs M.n o a b = true) : o < 2 ^ 31 ∧ a < 2 ^ 31 ∧ b < 2 ^ 31 := by
  rcases callOf_some hc with ⟨hn, -⟩ | ⟨hn, -⟩ | ⟨hn, -⟩ | ⟨hn, -⟩ <;> rw [hn] at h
  · exact lowArgs9_lt h
  · exact lowArgs6_lt h
  · exact lowArgs9_lt h
  · exact lowArgs6_lt h

/-- No product's code changes `rbx`. -/
theorem rbx_not_clobN (n : Nat) : Reg.rbx ∉ clob n := by
  unfold clob
  intro h
  simp only [List.mem_cons, List.mem_append, reduceCtorEq, false_or] at h
  rcases h with h | h
  · exact absurd (List.mem_of_mem_take h) (by decide)
  · split at h <;> simp at h

/-- `slotMul_ok` for a product by a call whose offsets may be `rbx` or
`3 rbx` plus a constant (`mulCallL`). -/
theorem slotMulL_ok {K : WinCfg} {C : Curve} {base : Addr} {size : Nat} (hL : WinLay K size)
    (hp : UnitMod C.p (2 ^ (64 * K.M.n))) {f : String} {body : Prog isa} (hR : WinCfg.callL K = some (f, body))
    {s : State} (hs : Scr s base size) (hM : ModOkW K.M size C.p s.mem base) {xo xa xb : WinCfg.ArgL}
    {o a b : Nat} (ro : ArgResL s xo o) (ra : ArgResL s xa a) (rb : ArgResL s xb b)
    (hl : Mont.lowArgs K.M.n o a b = true) (ho : o ∈ winWs K) (ha : a ∈ winSlots K)
    (hb : b ∈ winSlots K) (hla : wordsVal s.mem base a K.M.n < C.p)
    (hlb : wordsVal s.mem base b K.M.n < C.p) :
    WP isa (WinCfg.mulCallL f body xo xa xb).inline s fun s' => Scr s' base size ∧
      KeepRegs (clob K.M.n) s s' ∧ Unch base (winW K) s.mem s'.mem ∧
      ModOkW K.M size C.p s'.mem base ∧ wordsVal s'.mem base o K.M.n < C.p ∧
      tmv C K.M.n base s' o = tmv C K.M.n base s a * tmv C K.M.n base s b ∧
      ∀ x ∈ winSlots K, x ≠ o → wordsVal s'.mem base x K.M.n = wordsVal s.mem base x K.M.n := by
  obtain ⟨hc, hfn, -, -⟩ := callL_some hR
  rw [mulCallL_iff ro ra rb, ← opProg_mul_call hc hfn hl]
  exact slotMul_ok hL hp hs hM ho ha hb hla hlb

/-- `c_j` at `t0 + 8 n (j - 2)`, for `2 ≤ j ≤ 7`. -/
theorem prodSl_lin {K : WinCfg} (hl : WinCfg.layoutL K = true) {j : Nat} (h2 : 2 ≤ j) (h7 : j ≤ 7) :
    WinCfg.prodSl K j = K.S.t0 + 8 * K.M.n * (j - 2) := by
  simp only [WinCfg.layoutL, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hl
  obtain ⟨⟨⟨⟨⟨⟨h1, h2'⟩, h3⟩, h4⟩, h5⟩, -⟩, -⟩ := hl
  rcases (show j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega_arith) with
    rfl | rfl | rfl | rfl | rfl | rfl
  · show K.S.t0 = _; omega_arith
  · show K.S.t1 = _; omega_arith
  · show K.S.t2 = _; omega_arith
  · show K.S.t3 = _; omega_arith
  · show K.S.t4 = _; omega_arith
  · show K.S.t5 = _; omega_arith

/-- Entry `m`'s coordinate `c` at `3 c_{m-1} + tblD c`, for `3 ≤ m ≤ 8`. -/
theorem tblPt_lin {K : WinCfg} (hl : WinCfg.layoutL K = true) {m : Nat} (h3 : 3 ≤ m) (h8 : m ≤ 8) (c : Nat) :
    K.tbl + 24 * K.M.n * (m - 1) + 8 * K.M.n * c = 3 * WinCfg.prodSl K (m - 1) + WinCfg.tblD K c := by
  rw [prodSl_lin hl (by omega_arith) (by omega_arith)]
  have hl' := hl
  simp only [WinCfg.layoutL, Bool.and_eq_true, decide_eq_true_eq] at hl'
  obtain ⟨-, h3t⟩ := hl'
  unfold WinCfg.tblD
  rcases (show m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 by omega_arith) with
    rfl | rfl | rfl | rfl | rfl | rfl <;> omega_arith

/-- `BackInv` across code that keeps the memory and the registers but `rs`. -/
theorem BackInv.of_mem {K : WinCfg} {C : Curve} {base : Addr} {size : Nat} {rs : List Reg}
    (hrdi : .rdi ∉ rs) {u₀ t t' : State} {X Y Z : Nat → Fe C} {i : Nat}
    (I : BackInv K C base size rs u₀ X Y Z i t) (hm : t'.mem = t.mem)
    (hk : KeepRegs rs t t') : BackInv K C base size rs u₀ X Y Z i t' :=
  ⟨I.scr.of_keepRegs hk hrdi, I.keep.trans hk, by rw [hm]; exact I.unch, by rw [hm]; exact I.mod,
    by rw [hm]; exact I.ex_lt, (tmv_congr (x := K.E.x) (t := t') (s := t) (by rw [hm])).trans I.ex,
    fun j h1 h2 => by
      obtain ⟨a1, a2, a3, a4⟩ := I.done j h1 h2
      exact ⟨by rw [hm]; exact a1, by rw [hm]; exact a2,
        (tmv_congr (t := t') (s := t) (by rw [hm])).trans a3, (tmv_congr (t := t') (s := t) (by rw [hm])).trans a4⟩,
    fun x hx h1 h2 h3 h4 => by rw [hm]; exact I.same x hx h1 h2 h3 h4⟩

/-- Entry `m = 8 - i` (`3 ≤ m`) by `backStepL`, from `rbx` at `c_{m-1}`; then
`rbx` `8 n` lower, and `ZF` of `m = 3`. -/
theorem backL_step {K : WinCfg} {C : Curve} {base : Addr} {size : Nat} (hL : WinLay K size)
    (hp : UnitMod C.p (2 ^ (64 * K.M.n))) (hC : Law C) {f : String} {body : Prog isa}
    (hR : WinCfg.callL K = some (f, body)) {u₀ : State} {X Y Z : Nat → Fe C}
    (B : BackStart K C base u₀ X Y Z) {i : Nat} (hi : i < 6) {t : State}
    (I : BackInv K C base size (powClob K.M.n) u₀ X Y Z i t)
    (hbx : t.gpr .rbx = BitVec.ofNat 64 (WinCfg.prodSl K (7 - i))) :
    WP isa (WinCfg.backStepL K f body).inline t fun t' => BackInv K C base size (powClob K.M.n) u₀ X Y Z (i + 1) t' ∧
      t'.gpr .rbx = BitVec.ofNat 64 (WinCfg.prodSl K (7 - i) - 8 * K.M.n) ∧
      t'.zf = some (decide (WinCfg.prodSl K (7 - i) - 8 * K.M.n = K.S.t0 - 8 * K.M.n)) := by
  obtain ⟨hc, -, hlay, hlow⟩ := callL_some hR
  obtain hlm := hlow i hi
  obtain nrbx := rbx_not_clobN K.M.n
  obtain hrs : ∀ r ∈ clob K.M.n, r ∈ powClob K.M.n := fun _ h => mem_powClob_of_clob h
  generalize hm : 8 - i = m at hlm
  have hm3 : 3 ≤ m := by omega_arith
  have hm2 : 2 ≤ m := by omega_arith
  have hm8 : m ≤ 8 := by omega_arith
  have hmi : 8 - (i + 1) = m - 1 := by omega_arith
  have h7 : 7 - i = m - 1 := by omega_arith
  rw [h7] at hbx ⊢
  simp only [WinCfg.backLowL, Bool.and_eq_true] at hlm
  obtain ⟨⟨⟨l1, l2⟩, l3⟩, l4⟩ := hlm
  obtain lt1 := lowArgs_lt hc l1
  obtain lt2 := lowArgs_lt hc l2
  obtain lt3 := lowArgs_lt hc l3
  obtain lt4 := lowArgs_lt hc l4
  obtain tl := fun c => tblPt_lin hlay hm3 hm8 c
  have dDE := DE_ne hL
  have tm := DE_tbl hL (m := m) (by omega_arith) hm8
  have pc := prodSl_ne hL (j := m - 1) (by omega_arith) (by omega_arith) (m := m) (by omega_arith) hm8
  have Dw : K.D.x ∈ winWs K := winOther_ws K _ (by win_mem)
  have Ew : K.E.x ∈ winWs K := winOther_ws K _ (by win_mem)
  have st := tblPt_slots K (m := m) (by omega_arith) hm8
  have xw := (st _ (by simp : (K.tblPt m).x ∈ _)).2
  have yw := (st _ (by simp : (K.tblPt m).y ∈ _)).2
  have zS := (st _ (by simp : (K.tblPt m).z ∈ _)).1
  have nd : ∀ {x}, x ∈ winSlots K → x ≠ K.D.x → x ≠ K.E.x → x ≠ K.D.y → (∀ j, m < j → j ≤ 8 →
      x ≠ (K.tblPt j).x ∧ x ≠ (K.tblPt j).y) → wordsVal t.mem base x K.M.n = wordsVal u₀.mem base x K.M.n :=
    fun hx h1 h2 h3 h4 => I.same _ hx h1 h2 h3 fun j hj hj' => h4 j (by omega_arith) hj'
  have cS := prodSl_slots (K := K) (j := m - 1) (by omega_arith) (by omega_arith)
  have ec : wordsVal t.mem base (WinCfg.prodSl K (m - 1)) K.M.n =
      wordsVal u₀.mem base (WinCfg.prodSl K (m - 1)) K.M.n :=
    nd cS pc.1 pc.2.1 pc.2.2.1 fun j hj hj' =>
      have h := prodSl_ne hL (j := m - 1) (by omega_arith) (by omega_arith) (m := j) (by omega_arith) hj'
      ⟨h.2.2.2.1, h.2.2.2.2.1⟩
  have ez : wordsVal t.mem base (K.tblPt m).z K.M.n = wordsVal u₀.mem base (K.tblPt m).z K.M.n :=
    nd zS (tm _ (by simp)).1.symm (tm _ (by simp)).2.1.symm (tm _ (by simp)).2.2.symm
      fun j _ _ => ⟨tzx hL, tzy hL⟩
  have ex0 : wordsVal t.mem base (K.tblPt m).x K.M.n = wordsVal u₀.mem base (K.tblPt m).x K.M.n :=
    nd (winWs_slots K _ xw) (tm _ (by simp)).1.symm (tm _ (by simp)).2.1.symm (tm _ (by simp)).2.2.symm
      fun j hj _ => ⟨txx hL (by omega_arith) (by omega_arith) (by omega_arith), txy hL⟩
  have ey0 : wordsVal t.mem base (K.tblPt m).y K.M.n = wordsVal u₀.mem base (K.tblPt m).y K.M.n :=
    nd (winWs_slots K _ yw) (tm _ (by simp)).1.symm (tm _ (by simp)).2.1.symm (tm _ (by simp)).2.2.symm
      fun j hj _ => ⟨tyx hL, tyy hL (by omega_arith) (by omega_arith) (by omega_arith)⟩
  have hcm := cprod_succ Z hm2
  have nz := cprod_ne_zero hC B.nz (m - 1) (by omega_arith) (by omega_arith)
  obtain ⟨tr1, tr2⟩ := trick_step hC nz (B.nz m (by omega_arith) hm8)
  rw [← hcm] at tr1 tr2
  -- The offsets from `rbx`.
  obtain rx : ∀ {u : State}, u.gpr .rbx = BitVec.ofNat 64 (WinCfg.prodSl K (m - 1)) →
      ArgResL u (.inr (true, WinCfg.tblD K 0)) (K.tblPt m).x :=
    fun hu => argResL_inr true hu (by simp only [↓reduceIte]; rw [← tl 0]; show K.tbl + 24 * K.M.n * (m - 1) = _; omega_arith) (by have := lt3.1; omega_arith)
  obtain ry : ∀ {u : State}, u.gpr .rbx = BitVec.ofNat 64 (WinCfg.prodSl K (m - 1)) →
      ArgResL u (.inr (true, WinCfg.tblD K 1)) (K.tblPt m).y :=
    fun hu => argResL_inr true hu (by simp only [↓reduceIte]; rw [← tl 1]; show K.tbl + 24 * K.M.n * (m - 1) + 8 * K.M.n = _; omega_arith) (by have := lt4.1; omega_arith)
  obtain rz : ∀ {u : State}, u.gpr .rbx = BitVec.ofNat 64 (WinCfg.prodSl K (m - 1)) →
      ArgResL u (.inr (true, WinCfg.tblD K 2)) (K.tblPt m).z :=
    fun hu => argResL_inr true hu (by simp only [↓reduceIte]; rw [← tl 2]; show K.tbl + 24 * K.M.n * (m - 1) + 16 * K.M.n = _; omega_arith) (by have := lt2.2.2; omega_arith)
  simp only [WinCfg.backStepL, progs, Code.inline]
  -- `D.x = E.x c_{m-1}`.
  refine WP.seq (WP.mono (slotMulL_ok hL hp hR I.scr I.mod (rfl : ArgResL t (.inl K.D.x) K.D.x)
    (rfl : ArgResL t (.inl K.E.x) K.E.x) (argResL_inr (o := WinCfg.prodSl K (m - 1)) false hbx (by simp) (by have := lt1.2.2; omega_arith)) l1
    Dw (winWs_slots K _ Ew) cS I.ex_lt (by rw [ec]; exact (B.c _ (by omega_arith) (by omega_arith)).1))
    fun t₁ ⟨s₁, k₁, U₁, M₁, l₁, v₁, e₁⟩ => ?_)
  obtain b₁ : t₁.gpr .rbx = BitVec.ofNat 64 (WinCfg.prodSl K (m - 1)) := by rw [k₁.gpr _ nrbx, hbx]
  have ex₁ := e₁ _ (winWs_slots K _ Ew) (Ne.symm dDE.1)
  -- `E.x = E.x Z_m`.
  refine WP.seq (WP.mono (slotMulL_ok hL hp hR s₁ M₁ (rfl : ArgResL t₁ (.inl K.E.x) K.E.x)
    (rfl : ArgResL t₁ (.inl K.E.x) K.E.x) (rz b₁) l2 Ew (winWs_slots K _ Ew) zS (by rw [ex₁]; exact I.ex_lt)
    (by rw [e₁ _ zS (tm _ (by simp)).1.symm, ez]; exact (B.z m (by omega_arith) hm8).1))
    fun t₂ ⟨s₂, k₂, U₂, M₂, l₂, v₂, e₂'⟩ => ?_)
  obtain b₂ : t₂.gpr .rbx = BitVec.ofNat 64 (WinCfg.prodSl K (m - 1)) := by rw [k₂.gpr _ nrbx, b₁]
  have e₂ : ∀ x ∈ winSlots K, x ≠ K.E.x → x ≠ K.D.y → wordsVal t₂.mem base x K.M.n = wordsVal t₁.mem base x K.M.n :=
    fun x hx h _ => e₂' x hx h
  have dx₂ := e₂ _ (winWs_slots K _ Dw) dDE.1 dDE.2.1.symm
  have xx₂ : wordsVal t₂.mem base (K.tblPt m).x K.M.n = wordsVal u₀.mem base (K.tblPt m).x K.M.n := by
    rw [e₂ _ (winWs_slots K _ xw) (tm _ (by simp)).2.1.symm (tm _ (by simp)).2.2.symm,
      e₁ _ (winWs_slots K _ xw) (tm _ (by simp)).1.symm, ex0]
  -- `X_m = X_m D.x`.
  refine WP.seq (WP.mono (slotMulL_ok hL hp hR s₂ M₂ (rx b₂) (rx b₂) (rfl : ArgResL t₂ (.inl K.D.x) K.D.x) l3
    xw (winWs_slots K _ xw) (winWs_slots K _ Dw) (by rw [xx₂]; exact (B.x m (by omega_arith) hm8).1)
    (by rw [dx₂]; exact l₁))
    fun t₃ ⟨s₃, k₃, U₃, M₃, l₃, v₃, e₃'⟩ => ?_)
  obtain b₃ : t₃.gpr .rbx = BitVec.ofNat 64 (WinCfg.prodSl K (m - 1)) := by rw [k₃.gpr _ nrbx, b₂]
  have e₃ : ∀ x ∈ winSlots K, x ≠ (K.tblPt m).x → x ≠ K.D.y →
      wordsVal t₃.mem base x K.M.n = wordsVal t₂.mem base x K.M.n := fun x hx h _ => e₃' x hx h
  have dx₃ := e₃ _ (winWs_slots K _ Dw) (tm _ (by simp)).1 dDE.2.1.symm
  have yy₃ : wordsVal t₃.mem base (K.tblPt m).y K.M.n = wordsVal u₀.mem base (K.tblPt m).y K.M.n := by
    rw [e₃ _ (winWs_slots K _ yw) (tyx hL) (tm _ (by simp)).2.2.symm,
      e₂ _ (winWs_slots K _ yw) (tm _ (by simp)).2.1.symm (tm _ (by simp)).2.2.symm,
      e₁ _ (winWs_slots K _ yw) (tm _ (by simp)).1.symm, ey0]
  -- `Y_m = Y_m D.x`.
  refine WP.seq (WP.mono (slotMulL_ok hL hp hR s₃ M₃ (ry b₃) (ry b₃) (rfl : ArgResL t₃ (.inl K.D.x) K.D.x) l4
    yw (winWs_slots K _ yw) (winWs_slots K _ Dw) (by rw [yy₃]; exact (B.y m (by omega_arith) hm8).1)
    (by rw [dx₃, dx₂]; exact l₁)) fun t₄ ⟨s₄, k₄, U₄, M₄, l₄, v₄, e₄'⟩ => ?_)
  obtain b₄ : t₄.gpr .rbx = BitVec.ofNat 64 (WinCfg.prodSl K (m - 1)) := by rw [k₄.gpr _ nrbx, b₃]
  have e₄ : ∀ x ∈ winSlots K, x ≠ (K.tblPt m).y → x ≠ K.D.y →
      wordsVal t₄.mem base x K.M.n = wordsVal t₃.mem base x K.M.n := fun x hx h _ => e₄' x hx h
  -- Every slot but the five written keeps its number.
  have keep4 : ∀ x ∈ winSlots K, x ≠ K.D.x → x ≠ K.E.x → x ≠ K.D.y → x ≠ (K.tblPt m).x →
      x ≠ (K.tblPt m).y → wordsVal t₄.mem base x K.M.n = wordsVal t.mem base x K.M.n :=
    fun x hx h1 h2 hy h3 h4 => by rw [e₄ x hx h4 hy, e₃ x hx h3 hy, e₂ x hx h2 hy, e₁ x hx h1]
  have vD : tmv C K.M.n base t₁ K.D.x = Z m ^ (C.p - 2) := by
    rw [v₁, I.ex, hm, tmv_congr ec, (B.c _ (by omega_arith) (by omega_arith)).2]; exact tr1
  have vE : tmv C K.M.n base t₂ K.E.x = cprod Z (m - 1) ^ (C.p - 2) := by
    rw [v₂, tmv_congr ex₁, I.ex, hm, tmv_congr (e₁ _ zS (tm _ (by simp)).1.symm), tmv_congr ez,
      (B.z m (by omega_arith) hm8).2]; exact tr2
  have ex₄ : wordsVal t₄.mem base K.E.x K.M.n = wordsVal t₂.mem base K.E.x K.M.n := by
    rw [e₄ _ (winWs_slots K _ Ew) (tm _ (by simp)).2.1 dDE.2.2.symm,
      e₃ _ (winWs_slots K _ Ew) (tm _ (by simp)).2.1 dDE.2.2.symm]
  have xx₄ : wordsVal t₄.mem base (K.tblPt m).x K.M.n = wordsVal t₃.mem base (K.tblPt m).x K.M.n :=
    e₄ _ (winWs_slots K _ xw) (txy hL) (tm _ (by simp)).2.2.symm
  obtain I₄ : BackInv K C base size (powClob K.M.n) u₀ X Y Z (i + 1) t₄ := by
   refine ⟨s₄, I.keep.trans ((k₁.trans (k₂.trans (k₃.trans k₄))).mono hrs),
    (I.unch.trans (U₁.trans (U₂.trans (U₃.trans U₄)))).mono fun w hw => ?_, M₄,
    by rw [ex₄]; exact l₂, by rw [hmi, tmv_congr ex₄, vE], fun j hj hj8 => ?_, fun x hx h1 h2 hy h3 => ?_⟩
   · simp only [List.mem_append] at hw; rcases hw with hw | hw | hw | hw | hw <;> exact hw
   · rcases Nat.lt_or_ge m j with hj' | hj'
     · obtain ⟨a1, a2, a3, a4⟩ := I.done j (by omega_arith) hj8
       have tj := DE_tbl hL (m := j) (by omega_arith) hj8
       have ex : wordsVal t₄.mem base (K.tblPt j).x K.M.n = wordsVal t.mem base (K.tblPt j).x K.M.n :=
         keep4 _ (tblPt_slots K (m := j) (by omega_arith) hj8 _ (by simp)).1 (tj _ (by simp)).1.symm
           (tj _ (by simp)).2.1.symm (tj _ (by simp)).2.2.symm
           (txx hL (by omega_arith) (by omega_arith) (by omega_arith)) (txy hL)
       have ey : wordsVal t₄.mem base (K.tblPt j).y K.M.n = wordsVal t.mem base (K.tblPt j).y K.M.n :=
         keep4 _ (tblPt_slots K (m := j) (by omega_arith) hj8 _ (by simp)).1 (tj _ (by simp)).1.symm
           (tj _ (by simp)).2.1.symm (tj _ (by simp)).2.2.symm
           (tyx hL) (tyy hL (by omega_arith) (by omega_arith) (by omega_arith))
       exact ⟨by rw [ex]; exact a1, by rw [ey]; exact a2, by rw [tmv_congr ex]; exact a3,
         by rw [tmv_congr ey]; exact a4⟩
     · obtain rfl : j = m := by omega_arith
       refine ⟨by rw [xx₄]; exact l₃, l₄, ?_, ?_⟩
       · rw [tmv_congr xx₄, v₃, tmv_congr xx₂, (B.x j (by omega_arith) hj8).2, tmv_congr dx₂, vD]
       · rw [v₄, tmv_congr yy₃, (B.y j (by omega_arith) hj8).2, tmv_congr dx₃, tmv_congr dx₂, vD]
   · have hm' := h3 m (by omega_arith) hm8
     rw [keep4 x hx h1 h2 hy hm'.1 hm'.2]
     exact I.same x hx h1 h2 hy fun j hj hj' => h3 j (by omega_arith) hj'
  -- `rbx` at `c_{m-2}`, compared with the slot below `c_2`.
  have hlay' := hlay
  simp only [WinCfg.layoutL, Bool.and_eq_true, decide_eq_true_eq] at hlay'
  obtain ⟨⟨-, h8n⟩, -⟩ := hlay'
  obtain hp1 := prodSl_lin hlay (j := m - 1) (by omega_arith) (by omega_arith)
  obtain hsub : 8 * K.M.n ≤ WinCfg.prodSl K (m - 1) := by rw [hp1]; omega_arith
  refine WP.mono (subCmpRbx_ok t₄ lt1.2.2 hsub (by omega_arith) (by omega_arith) b₄) fun t₅ ⟨b₅, z₅, m₅, k₅⟩ =>
    ⟨I₄.of_mem (fun h => not_powClob (by decide) (by decide) (rdi_not_clob _) h) m₅ (k₅.mono fun r h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h; subst h; simp [powClob]), b₅, z₅⟩

theorem BackInv.mono_rs {K : WinCfg} {C : Curve} {base : Addr} {size : Nat} {rs rs' : List Reg} {u₀ t : State}
    {X Y Z : Nat → Fe C} {i : Nat} (I : BackInv K C base size rs u₀ X Y Z i t) (h : ∀ r ∈ rs, r ∈ rs') :
    BackInv K C base size rs' u₀ X Y Z i t :=
  { I with keep := I.keep.mono h }

/-- `backL`: entries `8` down to `2`, from `c_8^(p-2)` in `E.x`, by the loop
where the products are calls, else written out (`back_ok`). -/
theorem backL_ok {K : WinCfg} {C : Curve} {base : Addr} {size : Nat} (hL : WinLay K size)
    (hp : UnitMod C.p (2 ^ (64 * K.M.n))) (hC : Law C) {u₀ : State} {X Y Z : Nat → Fe C}
    (B : BackStart K C base u₀ X Y Z) (hs : Scr u₀ base size) (hM : ModOkW K.M size C.p u₀.mem base)
    (hel : wordsVal u₀.mem base K.E.x K.M.n < C.p)
    (hev : tmv C K.M.n base u₀ K.E.x = cprod Z 8 ^ (C.p - 2)) :
    WP isa (WinCfg.backL K).inline u₀ (BackInv K C base size (powClob K.M.n) u₀ X Y Z 7) := by
  obtain hrs : ∀ r ∈ clob K.M.n, r ∈ powClob K.M.n := fun _ h => mem_powClob_of_clob h
  unfold WinCfg.backL
  split
  · rename_i f body hR
    obtain ⟨hc, -, hlay, hlow⟩ := callL_some hR
    obtain hl0 := hlow 0 (by decide)
    simp only [WinCfg.backLowL, Bool.and_eq_true] at hl0
    obtain ⟨⟨⟨l1, -⟩, -⟩, -⟩ := hl0
    obtain h31 : WinCfg.prodSl K 7 < 2 ^ 31 := (lowArgs_lt hc l1).2.2
    obtain hn0 := hL.n0
    obtain hlin := fun {j : Nat} (h2 : 2 ≤ j) (h7 : j ≤ 7) => prodSl_lin hlay h2 h7
    have hlay' := hlay
    simp only [WinCfg.layoutL, Bool.and_eq_true, decide_eq_true_eq] at hlay'
    obtain ⟨⟨-, h8n⟩, -⟩ := hlay'
    simp only [Code.inline]
    rw [WP.seq_iff]
    refine WP.mono (movRbxB_ok u₀ (by omega_arith)) fun t₀ ⟨b₀, m₀, k₀⟩ => ?_
    rw [WP.seq_iff]
    refine WP.mono (countLoop_ok (n := 6) (Inv := fun j u => BackInv K C base size (powClob K.M.n) u₀ X Y Z (6 - j) u ∧
        (1 ≤ j → u.gpr .rbx = BitVec.ofNat 64 (WinCfg.prodSl K (j + 1))))
      (fun j u hj1 hj ⟨Iu, bu⟩ => ?_) (fun u ⟨Iu, _⟩ => Iu) (by decide)
      ⟨(BackInv.start hs hM hel hev).of_mem (fun h => not_powClob (by decide) (by decide) (rdi_not_clob _) h) m₀
        (k₀.mono fun r h => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h; subst h; simp [powClob]),
        fun _ => b₀⟩) fun t I => ?_
    · refine WP.mono (backL_step hL hp hC hR B (i := 6 - j) (by omega_arith) Iu
        (by rw [show 7 - (6 - j) = j + 1 by omega_arith]; exact bu hj1)) fun u' ⟨Iu', bu', zu'⟩ => ?_
      rw [show 7 - (6 - j) = j + 1 by omega_arith] at bu' zu'
      rw [hlin (by omega_arith) (by omega_arith)] at bu' zu'
      refine ⟨⟨by rw [show 6 - (j - 1) = 6 - j + 1 by omega_arith]; exact Iu', fun hj' => ?_⟩, ?_⟩
      · rw [bu', hlin (by omega_arith) (by omega_arith)]
        congr 1
        rcases (show j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 by omega_arith) with
          rfl | rfl | rfl | rfl | rfl <;> omega_arith
      · rw [zu']
        congr 1
        rw [decide_eq_decide]
        rcases (show j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 by omega_arith) with
          rfl | rfl | rfl | rfl | rfl | rfl <;> omega_arith
    · exact back_step hL hp hC hrs B (i := 6) (by decide) I
  · exact WP.mono (back_ok hL hp hC B hs hM hel hev) fun t I => I.mono_rs hrs

/-! ## Every `Z` one, and the table -/

/-- The entries' `Z` set to one: those of `1 … i`. -/
theorem ones_ok {K : WinCfg} {size : Nat} (hL : WinLay K size) {base : Addr} {x : Nat}
    (hx : x < 2 ^ (64 * K.M.n)) :
    ∀ i ≤ 8, ∀ s : State, Scr s base size →
      WP isa (.block ((List.range i).flatMap fun j => setConst K.M.n (K.tblPt (j + 1)).z x)) s fun t =>
        Scr t base size ∧ KeepRegs [.rax] s t ∧ Unch base (winW K) s.mem t.mem ∧
        (∀ j, 1 ≤ j → j ≤ i → wordsVal t.mem base (K.tblPt j).z K.M.n = x) ∧
        ∀ y ∈ winSlots K, (∀ j, 1 ≤ j → j ≤ i → y ≠ (K.tblPt j).z) →
          wordsVal t.mem base y K.M.n = wordsVal s.mem base y K.M.n := by
  intro i hi s hs
  refine block_range_ok (N := 8) (Inv := fun i t => Scr t base size ∧ KeepRegs [.rax] s t ∧
      Unch base (winW K) s.mem t.mem ∧ (∀ j, 1 ≤ j → j ≤ i → wordsVal t.mem base (K.tblPt j).z K.M.n = x) ∧
      ∀ y ∈ winSlots K, (∀ j, 1 ≤ j → j ≤ i → y ≠ (K.tblPt j).z) →
        wordsVal t.mem base y K.M.n = wordsVal s.mem base y K.M.n)
    (fun i hi t ⟨st, kt, Ut, vt, et⟩ => ?_) i hi s
    ⟨hs, ⟨fun _ _ => rfl, rfl, rfl⟩, Unch.refl _ _ _, fun j h1 h0 => absurd h1 (by omega_arith), fun _ _ _ => rfl⟩
  obtain zs := tblPt_slots K (m := i + 1) (by omega_arith) (by omega_arith) _ (by simp : (K.tblPt (i + 1)).z ∈ _)
  refine WP.mono (setConst_ok st (n := K.M.n) (o := (K.tblPt (i + 1)).z) (hL.lay.le _ zs.1) hx)
    fun u ⟨eu, ku, Ou⟩ => ?_
  have hn := st.nowrap
  obtain same : ∀ y ∈ winSlots K, y ≠ (K.tblPt (i + 1)).z →
      wordsVal u.mem base y K.M.n = wordsVal t.mem base y K.M.n := fun y hy hne =>
    Ou.unch.wordsVal (fun w hw => by
      rw [List.mem_singleton.mp hw]; exact hL.lay.apart y _ hy zs.1 hne) (by have := hL.lay.le y hy; omega_arith)
  refine ⟨st.of_keepRegs ku (by decide), kt.trans ku, (Ut.trans Ou.unch).mono fun w hw => ?_,
    fun j h1 hj => ?_, fun y hy hne => ?_⟩
  · rcases List.mem_append.mp hw with hw | hw
    · exact hw
    · rw [List.mem_singleton.mp hw]
      simp only [winW, List.mem_append, List.mem_map]
      exact Or.inl ⟨_, zs.2, rfl⟩
  · rcases Nat.lt_or_ge j (i + 1) with hj' | hj'
    · rw [same _ (tblPt_slots K (m := j) h1 (by omega_arith) _ (by simp : (K.tblPt j).z ∈ _)).1
        (fun h => by rw [tblPt_z, tblPt_z] at h; exact hL.tbl_ne₂ (by omega_arith) h)]
      exact vt j h1 (by omega_arith)
    · obtain rfl : j = i + 1 := by omega_arith
      exact eu
  · rw [same y hy (hne _ (by omega_arith) (Nat.le_refl _))]
    exact et y hy fun j h1 hj => hne j h1 (by omega_arith)

theorem rdi_not_invClob' (n : Nat) : Reg.rdi ∉ invClob n := by
  intro h
  rcases List.mem_cons.mp h with h | h
  · exact absurd h (by decide)
  · exact not_powClob (by decide) (by decide) (rdi_not_clob n) h

/-- What the inversion `inv` does: `E.x = R.z^(p-2)`, writing `IW`: `E.x`, the
temporary area, `D.x`, `D.y`, and areas apart from the modulus and the window's slots. -/
structure InvSpecW (K : WinCfg) (C : Curve) (base : Addr) (size : Nat) (inv : Prog isa)
    (IW : List (Nat × Nat)) : Prop where
  ok : ∀ t : State, Scr t base size → ModOkW K.M size C.p t.mem base →
    wordsVal t.mem base K.R.z K.M.n < C.p → WP isa inv.inline t fun t' =>
      KeepRegs (invClob K.M.n) t t' ∧ Unch base IW t.mem t'.mem ∧
      wordsVal t'.mem base K.E.x K.M.n < C.p ∧
      tmv C K.M.n base t' K.E.x = tmv C K.M.n base t K.R.z ^ (C.p - 2)
  w : ∀ w ∈ IW, w = (K.E.x, 8 * K.M.n) ∨ w = (K.M.tmp, 8 * K.M.n) ∨
    ((K.M.mo + 8 * K.M.n ≤ w.1 ∨ w.1 + w.2 ≤ K.M.mo) ∧
      ∀ x ∈ winSlots K, x + 8 * K.M.n ≤ w.1 ∨ w.1 + w.2 ≤ x) ∨
    w = (K.D.x, 8 * K.M.n) ∨ w = (K.D.y, 8 * K.M.n)
  bits : ∀ w ∈ IW, K.bits + 4 * K.J ≤ w.1 ∨ w.1 + w.2 ≤ K.bits

theorem InvSpecW.same {K : WinCfg} {C : Curve} {base : Addr} {size : Nat} {inv : Prog isa}
    {IW : List (Nat × Nat)} (h : InvSpecW K C base size inv IW) (hL : WinLay K size) {m m' : Mem}
    (hU : Unch base IW m m') (hn : base.toNat + size ≤ 2 ^ 64) {x : Nat} (hx : x ∈ winSlots K)
    (hne : x ≠ K.D.x ∧ x ≠ K.E.x ∧ x ≠ K.D.y) : wordsVal m' base x K.M.n = wordsVal m base x K.M.n :=
  hU.wordsVal (fun w hw => by
    rcases h.w w hw with rfl | rfl | ⟨-, h⟩ | rfl | rfl
    · exact hL.lay.apart x _ hx (winOther_mem (by win_mem)) hne.2.1
    · exact hL.lay.tmp x hx
    · exact h x hx
    · exact hL.lay.apart x _ hx (winOther_mem (by win_mem)) hne.1
    · exact hL.lay.apart x _ hx (winOther_mem (by win_mem)) hne.2.2) (by have := hL.lay.le x hx; omega_arith)

theorem InvSpecW.mo {K : WinCfg} {C : Curve} {base : Addr} {size : Nat} {inv : Prog isa}
    {IW : List (Nat × Nat)} (h : InvSpecW K C base size inv IW) (hL : WinLay K size) {mem : Mem}
    (hM : ModOkW K.M size C.p mem base) : ∀ w ∈ IW, K.M.mo + 8 * K.M.n ≤ w.1 ∨ w.1 + w.2 ≤ K.M.mo := by
  intro w hw
  rcases h.w w hw with rfl | rfl | ⟨h, -⟩ | rfl | rfl
  · have := hL.lay.mo K.E.x (winOther_mem (by win_mem)); dsimp only; omega_arith
  · have := hM.sep; dsimp only; omega_arith
  · exact h
  · have := hL.lay.mo K.D.x (winOther_mem (by win_mem)); dsimp only; omega_arith
  · have := hL.lay.mo K.D.y (winOther_mem (by win_mem)); dsimp only; omega_arith

/-- The table into affine coordinates, for entries other than `O`. -/
theorem normTbl_ok {K : WinCfg} {C : Curve} {base : Addr} {size : Nat} (hL : WinLay K size)
    (hp : UnitMod C.p (2 ^ (64 * K.M.n))) (hC : Law C) {P : Point C} (hpn : C.p < 2 ^ (64 * K.M.n))
    (hone_lt : K.one < C.p) (hone : toM C.p (2 ^ (64 * K.M.n)) K.one = 1)
    (hne : ∀ m, 1 ≤ m → m ≤ 8 → mul m P ≠ .infinity) {inv : Prog isa} {IW : List (Nat × Nat)}
    (hI : InvSpecW K C base size inv IW) {s : State} (hs : Scr s base size)
    (hM : ModOkW K.M size C.p s.mem base) (hT : TblOk K C base P 8 s) :
    WP isa (WinCfg.normTbl K inv).inline s fun s' => Scr s' base size ∧ KeepRegs (invClob K.M.n) s s' ∧
      Unch base (winW K ++ IW) s.mem s'.mem ∧ ModOkW K.M size C.p s'.mem base ∧
      TblOkR K C base (RepA C) P 8 s' := by
  have hn := hs.nowrap
  rw [WinCfg.normTbl]
  refine WP.seq (WP.mono (prod0_ok hL hs hM ((hT 1 (Nat.le_refl _) (by omega_arith)).1 _ (by simp)))
    fun s₁ I₀ => ?_)
  refine WP.seq (WP.mono (prod_ok hL hp hT I₀) fun t₇ I₇ => ?_)
  refine WP.seq (WP.mono (hI.ok t₇ I₇.scr I₇.mod (I₇.lt 8 (by omega_arith) (by omega_arith)))
    fun u₀ ⟨Ku, Uu, lu, vu⟩ => ?_)
  obtain hsu := I₇.scr.of_keepRegs Ku (rdi_not_invClob' _)
  obtain Mu := I₇.mod.unch Uu (hI.mo hL I₇.mod) hn
  -- The table and the products at `u₀`.
  obtain tsame : ∀ {m}, 1 ≤ m → m ≤ 8 → ∀ y ∈ [(K.tblPt m).x, (K.tblPt m).y, (K.tblPt m).z],
      wordsVal u₀.mem base y K.M.n = wordsVal s.mem base y K.M.n := fun h1 h8 y hy => by
    obtain ys := (tblPt_slots K h1 h8 y hy).1
    obtain ⟨n₁, n₂, n₃⟩ := DE_tbl hL h1 h8 y hy
    rw [hI.same hL Uu hn ys ⟨n₁.symm, n₂.symm, n₃.symm⟩]
    exact I₇.same y ys (fun j h1' hj => (other_ne_tbl hL (prodSl_other h1' (by omega_arith)) h1 h8 hy).symm)
      (DE_tbl hL h1 h8 y hy).2.2.symm
  obtain B : BackStart K C base u₀ (fun j => tmv C K.M.n base s (K.tblPt j).x)
      (fun j => tmv C K.M.n base s (K.tblPt j).y) (tz K C base s) := by
    refine ⟨fun j h1 h7 => ?_, fun j h1 h8 => ?_, fun j h1 h8 => ?_, fun j h1 h8 => ?_, fun j h1 h8 => ?_⟩
    · have e := hI.same hL Uu hn (prodSl_slots h1 (by omega_arith)) (prodSl_ne_DE hL h1 (by omega_arith))
      rw [e, tmv_congr e]
      exact ⟨I₇.lt j h1 (by omega_arith), I₇.val j h1 (by omega_arith)⟩
    · have e := tsame h1 h8 (K.tblPt j).x (by simp)
      rw [e, tmv_congr e]; exact ⟨(hT j h1 h8).1 _ (by simp), rfl⟩
    · have e := tsame h1 h8 (K.tblPt j).y (by simp)
      rw [e, tmv_congr e]; exact ⟨(hT j h1 h8).1 _ (by simp), rfl⟩
    · have e := tsame h1 h8 (K.tblPt j).z (by simp)
      rw [e, tmv_congr e]; exact ⟨(hT j h1 h8).1 _ (by simp), rfl⟩
    · exact fun h0 => hne j h1 h8 (((hT j h1 h8).2.z_eq_zero_iff).mp h0)
  refine WP.seq (WP.mono (backL_ok hL hp hC B hsu Mu lu
    (by rw [vu]; exact congrArg (· ^ (C.p - 2)) (I₇.val 8 (by omega_arith) (Nat.le_refl _)))) fun t' I' => ?_)
  refine WP.seq (WP.mono (backOne_ok hL hp (fun _ h => mem_powClob_of_clob h) B I')
    fun v ⟨sv, kv, Uv, Mv, dv⟩ => ?_)
  refine WP.mono (ones_ok hL (x := K.one) (Nat.lt_trans hone_lt hpn) 8 (Nat.le_refl _) v sv)
    fun w ⟨sw, kw, Uw, ow, ew⟩ => ?_
  obtain c1 : ∀ r ∈ [Reg.rax], r ∈ invClob K.M.n := by
    intro r hr; simp only [List.mem_singleton] at hr; subst hr; simp [invClob, powClob, clob]
  obtain c2 : ∀ r ∈ clob K.M.n, r ∈ invClob K.M.n := fun r h =>
    mem_invClob_of_powClob (mem_powClob_of_clob h)
  obtain U : Unch base (winW K ++ IW) s.mem w.mem :=
    (I₇.unch.trans (Uu.trans (Uv.trans Uw))).mono fun x hx => by
      simp only [List.mem_append] at hx ⊢; rcases hx with hx | hx | hx | hx <;> simp [hx]
  refine ⟨sw, ((I₇.keep.mono c2).trans Ku).trans ((kv.mono fun r h => mem_invClob_of_powClob h).trans
    (kw.mono c1)), U,
    Mv.unch Uw (fun x hx => winW_mo hL Mv x hx) hn, fun j h1 h8 => ?_⟩
  obtain ⟨l1, l2, v1, v2⟩ := dv j h1 h8
  obtain zs := tblPt_slots K (m := j) h1 h8
  obtain ex : wordsVal w.mem base (K.tblPt j).x K.M.n = wordsVal v.mem base (K.tblPt j).x K.M.n :=
    ew _ (zs _ (by simp)).1 fun j' _ _ h => tzx hL h.symm
  obtain ey : wordsVal w.mem base (K.tblPt j).y K.M.n = wordsVal v.mem base (K.tblPt j).y K.M.n :=
    ew _ (zs _ (by simp)).1 fun j' _ _ h => tzy hL h.symm
  refine ⟨fun x hx => ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · rw [ex]; exact l1
    · rw [ey]; exact l2
    · rw [ow j h1 h8]; exact hone_lt
  · have hz : tmv C K.M.n base w (K.tblPt j).z = 1 := by
      show toM _ _ _ = 1; rw [ow j h1 h8]; exact hone
    rw [tmv_congr ex, tmv_congr ey, v1, v2, hz]
    exact RepA.of_rep hC (hT j h1 h8).2 (hne j h1 h8)

end VG.Proof.Weierstrass.X86_64
