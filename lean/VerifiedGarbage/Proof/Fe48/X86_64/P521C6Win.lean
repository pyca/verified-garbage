module

public import VerifiedGarbage.Proof.Fe48.X86_64.P521C6Dig
public import VerifiedGarbage.Proof.Fe48.X86_64.P521C6End
public import VerifiedGarbage.Proof.Fe48.X86_64.P521C6Plane
public import VerifiedGarbage.Proof.Fe48.X86_64.P384EcdhWin
public import VerifiedGarbage.Proof.Fe48.X86_64.P521Win
import VerifiedGarbage.Proof.Framework.CallLay
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import Mathlib.Tactic.Ring

-- separate module: the window's proof imports Mathlib's ring, which the exchange's modules must not import publicly

/-!
# P-521's six-base comb: the window

`combWin` (`Impl/Fe48/X86_64/P521C6.lean`): the point as elements (`point_okL`), the scalar's digits
(`digits_ok`), the constants (`setC_ok`, `setPS_ok`), the entry and the plane's seven states (`entC_ok`,
`planeR_ok`), the table (`tbl_run`, `tbl_pts`), the first lookup and the chain's start (`look0_hold`, `init_wp`,
`qc0`), the 87 columns (`chain_ptsK`), the end (`fin_wp`, `fin_pts`) and the result as Montgomery words (`toW_ok`).
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.P521C6

open VG VG.X86_64
open VG.Proof.P256.X86_64.Ifma
open VG.Proof.Fe48.X86_64 VG.Proof.Fe48.X86_64.P521W
open VG.Impl.Fe48.X86_64.P521C6 VG.Impl.Fe48.X86_64.P521K
open VG.Proof.Mont.X86_64 (Scr KeepRegs)
open VG.Proof.Weierstrass (Unch)
open VG.Proof.Weierstrass.X86_64 (TblMem)
open VG.Proof.Mont (ofs)
open VG.Impl.Rsa.X86_64.CrtIfma (at_)

/-! ## The static of constants and the working space -/

/-- The static of the products' constants and the lookup's rows: in memory, readable, and apart from the working
space. -/
structure ConstsAt (base T : Addr) (s : State) : Prop where
  sym : s.syms constsName = T
  mem : TblMem s T constsWords
  nowrap : T.toNat + 8 * constsWords.length ≤ 2 ^ 64
  far : Region.Disjoint ⟨T, 8 * constsWords.length⟩ ⟨base, 16384⟩

/-- The whole working space, written. -/
noncomputable def parF : Par := { parW with zs := [(0, 16384)] }

theorem kwK_len : kwordsK.length = 60 := by decide +kernel

theorem constsWords_length : constsWords.length = kwordsK.length + 32 := by
  rw [constsWords, List.length_append, List.length_map, selWords, List.length_map, List.length_range]

theorem parF_cst : parF.cst = kwordsK.lit := rfl

theorem constsWords_small : constsWords.length < 2 ^ 32 := by rw [constsWords_length, kwK_len]; decide

theorem constsWords_getD {i : Nat} (hi : i < kwordsK.length) :
    constsWords.getD i 0 = BitVec.ofNat 64 (kwordsK.getD i 0) := by
  rw [constsWords, List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [List.length_map]; exact hi),
    List.getElem?_map, List.getD_eq_getElem?_getD]
  cases kwordsK[i]? <;> rfl

/-- Ranges in two disjoint regions are separate. -/
theorem sep_far {T base : Addr} {L : Nat} (hT : T.toNat + L ≤ 2 ^ 64) (hb : base.toNat + 16384 ≤ 2 ^ 64)
    (hd : Region.Disjoint ⟨T, L⟩ ⟨base, 16384⟩) {d e k : Nat} (hdl : d + 32 ≤ L) (hek : e + k ≤ 16384) :
    Mem.Sep (T + BitVec.ofNat 64 d) 32 (base + BitVec.ofNat 64 e) k := by
  intro x h₁ h₂
  rw [Offset.lt_iff x T (by omega)] at h₁
  rw [Offset.lt_iff x base (by omega)] at h₂
  exact hd x (show (x - T).toNat + 1 ≤ L by omega) (show (x - base).toNat + 1 ≤ 16384 by omega)

/-- The context of every vector phase, from the working space and the static at `r10`. -/
theorem ctxF {base T : Addr} {s : State} (hs : Scr s base 16384) (h10 : s.gpr .r10 = T) (hC : ConstsAt base T s) :
    Ctx parF s where
  win d hd := by
    have hd : d + 32 ≤ 16384 := hd
    rw [hs.rdi]; exact ⟨_, hs.wr, Offset.contains_base _ hd (by have := hs.nowrap; omega)⟩
  small := by decide
  rd b d _ _ h := absurd h (by show ¬ d + 32 ≤ 0; omega)
  sep b d _ _ h := absurd h (by show ¬ d + 32 ≤ 0; omega)
  crd d hd := by
    rw [parF_cst, ← kwordsK.lit_eq] at hd
    replace hd : d + 32 ≤ 8 * constsWords.length := by rw [constsWords_length]; omega
    show InRegions _ (s.gpr .r10 + _) 32
    rw [h10]
    exact CallLay.inRegions_sub hC.mem.rd hd (by have := constsWords_small; omega)
  csep d hd z hz := by
    rw [parF_cst, ← kwordsK.lit_eq] at hd
    replace hd : d + 32 ≤ 8 * constsWords.length := by rw [constsWords_length]; omega
    simp only [parF, List.mem_singleton] at hz
    subst hz
    show Mem.Sep (s.gpr .r10 + _) 32 (s.gpr .rdi + _) 16384
    rw [h10, hs.rdi]
    exact sep_far hC.nowrap hs.nowrap hC.far hd (by decide)
  cst i hi := by
    rw [parF_cst, ← kwordsK.lit_eq] at hi ⊢
    show s.mem.readW (s.gpr .r10 + _) 64 = _
    rw [h10, hC.mem.val i (by rw [constsWords_length]; omega), constsWords_getD hi]
  cb := by decide

/-- The constants survive writes to the working space. -/
theorem ConstsAt.unch {base T : Addr} {s t : State} (h : ConstsAt base T s) (hy : t.syms = s.syms)
    (hrd : t.rd ++ t.wr = s.rd ++ s.wr) {W : List (Nat × Nat)} (hU : Unch base W s.mem t.mem)
    (hW : ∀ w ∈ W, w.1 + w.2 ≤ 16384) : ConstsAt base T t := by
  refine ⟨by rw [hy]; exact h.sym, h.mem.of_unch hrd hU hW fun i hi b hb => ?_, h.nowrap, h.far⟩
  have hn := h.nowrap
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hc := Offset.contains_base T (d := 8 * i + b) (n := 1) (k := 8 * constsWords.length) (by omega) (by omega)
  have := h.far _ hc
  simp only [Region.Contains, Nat.not_le] at this
  simp only [Mont.ofs]
  omega

theorem selOff_eq : selOff = 8 * kwordsK.length := rfl

theorem constsWords_sel {i : Nat} (hi : i < 32) :
    constsWords.getD (kwordsK.length + i) 0 = BitVec.ofNat 64 (2 ^ i) := by
  rw [constsWords, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by rw [List.length_map]; omega), List.length_map,
    Nat.add_sub_cancel_left, selWords, List.getElem?_map, List.getElem?_range hi]
  rfl

/-- The lookup's rows, `selOff` past the constants at `r10`. -/
theorem selOk_of {base T : Addr} {s : State} (h10 : s.gpr .r10 = T) (hC : ConstsAt base T s) : SelOk s := by
  have hL := constsWords_length
  have hs := constsWords_small
  have hk := kwK_len
  refine ⟨fun t ht => ?_, fun i hi => ?_⟩
  · rw [h10]
    exact CallLay.inRegions_sub hC.mem.rd (by rw [selOff_eq]; omega) (by omega)
  · rw [h10, show selOff + 8 * i = 8 * (kwordsK.length + i) by rw [selOff_eq]; omega,
      hC.mem.val _ (by omega), constsWords_sel hi]

/-- The rows are apart from the working space. -/
theorem selSep_of {base T : Addr} {s : State} (hs : Scr s base 16384) (h10 : s.gpr .r10 = T) (hC : ConstsAt base T s) :
    SelSep s := fun i hi => by
  have hL := constsWords_length
  have hk := kwK_len
  have hn := hC.nowrap
  have hso := selOff_eq
  have hc := Offset.contains_base T (d := selOff + i) (n := 1) (k := 8 * constsWords.length)
    (by rw [selOff_eq]; omega) (by omega)
  have := hC.far _ hc
  simp only [Region.Contains, Nat.not_le] at this
  rw [h10, hs.rdi]
  simp only [ofs]
  omega

theorem inW {base : Addr} {s : State} (hs : Scr s base 16384) {o n : Nat} (h : o + n ≤ 16384) :
    InRegions s.wr (s.gpr .rdi + BitVec.ofNat 64 o) n := by
  rw [hs.rdi]; exact ⟨_, hs.wr, Offset.contains_base _ h (by have := hs.nowrap; omega)⟩

theorem inRW {base : Addr} {s : State} (hs : Scr s base 16384) {o n : Nat} (h : o + n ≤ 16384) :
    InRegions (s.rd ++ s.wr) (s.gpr .rdi + BitVec.ofNat 64 o) n := by
  obtain ⟨r, hr, hc⟩ := inW hs h
  exact ⟨r, List.mem_append_right _ hr, hc⟩

/-- The table's slots, the constants and the lookup's slot `d`, all in the working space. -/
theorem limbRd_of {base : Addr} {s : State} (hs : Scr s base 16384) {d : Nat} (hd : d + 352 ≤ 16384) : LimbRd s d :=
  fun j hj => by
    refine ⟨fun t ht => ?_, ?_, ?_, ?_⟩
    · have e : ∀ t < 8, (tab.getD t (0, 0)).1 + 352 ≤ 16384 ∧ (tab.getD t (0, 0)).2 + 352 ≤ 16384 := by decide
      obtain ⟨e1, e2⟩ := e t ht
      rw [ea_rbM, ea_rbM]
      exact ⟨inRW hs (by omega), inRW hs (by omega)⟩
    · rw [ea_rbM]; exact inRW hs (by simp only [CS]; omega)
    · rw [ea_rbM]; exact inRW hs (by omega)
    · rw [ea_rbM]; exact inW hs (by omega)

end VG.Proof.Fe48.X86_64.P521C6
