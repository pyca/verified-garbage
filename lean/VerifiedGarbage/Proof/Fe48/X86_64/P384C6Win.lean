module

public import VerifiedGarbage.Proof.Fe48.X86_64.P384C6Dig
public import VerifiedGarbage.Proof.Fe48.X86_64.P384C6End
public import VerifiedGarbage.Proof.Fe48.X86_64.P384C6Plane
public import VerifiedGarbage.Proof.Fe48.X86_64.P384EcdhWin
import VerifiedGarbage.Proof.Fe48.X86_64.P384EcdhMath
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd

/-!
# P-384's six-base comb: the window

`combWin` (`Impl/Fe48/X86_64/P384C6.lean`) from the window's table of bits and the point: the digits
(`digits_ok`), the constants and the point as elements (`setup6_ok`), the plane's seven states (`c6plane_ok`), the
table (`tbl_run`, `tbl_pts`), the first lookup and the chain's start (`look0_ok`, `init_wp`, `qc0`), the 64 columns
(`chain_pts`), the end (`fin_wp`, `fin_pts`) and the result packed into Montgomery words.
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.P384C6

open VG VG.X86_64
open VG.Proof.P256.X86_64.Ifma
open VG.Proof.Fe48.X86_64 VG.Proof.Fe48.X86_64.P384N
open VG.Impl.Fe48.X86_64.P384C6
open VG.Proof.Mont.X86_64 (Scr KeepRegs)
open VG.Proof.Weierstrass (Unch)
open VG.Proof.Mont (ofs)
open VG.Proof.Fe48.X86_64.P384EcdhWin (ConstsAt constsWords_length constsWords_small)
open VG.Impl.Fe48.X86_64.P384EcdhWin (selOff constsWords selWords)
open VG.Impl.Rsa.X86_64.CrtIfma (at_)

/-! ## The statics and the working space the lookups read -/

theorem kwLitP_len : kwLitP.length = 204 := by decide +kernel

theorem selOff_eq : selOff = 8 * kwLitP.length := by
  rw [selOff, ← congrArg List.length kwLitP_eq]

theorem constsWords_sel {i : Nat} (hi : i < 32) :
    constsWords.getD (kwLitP.length + i) 0 = BitVec.ofNat 64 (2 ^ i) := by
  rw [constsWords, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by rw [List.length_map, ← kwLitP_eq]; omega), List.length_map, ← kwLitP_eq,
    Nat.add_sub_cancel_left, selWords, List.getElem?_map, List.getElem?_range hi]
  rfl

/-- The lookup's rows, `selOff` past the constants at `r10`. -/
theorem selOk_of {base T : Addr} {s : State} (h10 : s.gpr .r10 = T) (hC : ConstsAt base T s) : SelOk s := by
  have hL := constsWords_length
  have hs := constsWords_small
  have hk := kwLitP_len
  refine ⟨fun t ht => ?_, fun i hi => ?_⟩
  · rw [h10]
    exact CallLay.inRegions_sub hC.mem.rd (by rw [selOff_eq]; omega) (by omega)
  · rw [h10, show selOff + 8 * i = 8 * (kwLitP.length + i) by rw [selOff_eq]; omega,
      hC.mem.val _ (by omega), constsWords_sel hi]

/-- The rows are apart from the working space. -/
theorem selSep_of {base T : Addr} {s : State} (hs : Scr s base 8192) (h10 : s.gpr .r10 = T) (hC : ConstsAt base T s) :
    SelSep s := fun i hi => by
  have hL := constsWords_length
  have hk := kwLitP_len
  have hn := hC.nowrap
  have hso := selOff_eq
  have hc := Offset.contains_base T (d := selOff + i) (n := 1) (k := 8 * constsWords.length)
    (by rw [selOff_eq]; omega) (by omega)
  have := hC.far _ hc
  simp only [Region.Contains, Nat.not_le] at this
  rw [h10, hs.rdi]
  simp only [ofs]
  omega

theorem ea_rb (s : State) (o j : Nat) :
    s.ea (rbM ((32 * j : Nat) : Int) (at_ .r11 o)) = s.gpr .rdi + BitVec.ofNat 64 (o + 32 * j) := by
  simp only [State.ea, rbM, at_]
  rw [show ((o : Int) + ((32 * j : Nat) : Int)) = ((o + 32 * j : Nat) : Int) by push_cast; rfl, BitVec.ofInt_natCast]

theorem inW {base : Addr} {s : State} (hs : Scr s base 8192) {o n : Nat} (h : o + n ≤ 8192) :
    InRegions s.wr (s.gpr .rdi + BitVec.ofNat 64 o) n := by
  rw [hs.rdi]; exact ⟨_, hs.wr, Offset.contains_base _ h (by have := hs.nowrap; omega)⟩

theorem inRW {base : Addr} {s : State} (hs : Scr s base 8192) {o n : Nat} (h : o + n ≤ 8192) :
    InRegions (s.rd ++ s.wr) (s.gpr .rdi + BitVec.ofNat 64 o) n := by
  obtain ⟨r, hr, hc⟩ := inW hs h
  exact ⟨r, List.mem_append_right _ hr, hc⟩

/-- The table's slots, the constants and the lookup's slot `d`, all in the working space. -/
theorem limbRd_of {base : Addr} {s : State} (hs : Scr s base 8192) {d : Nat} (hd : d + 256 ≤ 8192) : LimbRd s d :=
  fun j hj => by
    refine ⟨fun t ht => ?_, ?_, ?_, ?_⟩
    · have e : ∀ t < 8, (tab.getD t (0, 0)).1 + 256 ≤ 8192 ∧ (tab.getD t (0, 0)).2 + 256 ≤ 8192 := by decide
      obtain ⟨e1, e2⟩ := e t ht
      rw [ea_rb, ea_rb]
      exact ⟨inRW hs (by omega), inRW hs (by omega)⟩
    · rw [ea_rb]; exact inRW hs (by simp only [CS]; omega)
    · rw [ea_rb]; exact inRW hs (by omega)
    · rw [ea_rb]; exact inW hs (by omega)

/-! ## The plane's states -/

section Pts
open Spec.Weierstrass VG.Proof.Weierstrass
open VG.Proof.Fe48.X86_64.P384Plane (PS entPS psV)

variable {C : Curve}

/-- State `j` of the saved seven: the plane state of `2^(svN j) P`. -/
theorem sv_pts (hC : Law C) (ha : AM3 C) {P : Point C} (hG : Gen P) {j : Nat} (hj : j < 7) :
    ∃ (c : Chain C) (k : Fe C), c.Ok ∧ PlaneSt c (svVal (entPS (ptX P) (ptY P)) (4 * j))
      (svVal (entPS (ptX P) (ptY P)) (4 * j + 1)) (svVal (entPS (ptX P) (ptY P)) (4 * j + 2))
      (svVal (entPS (ptX P) (ptY P)) (4 * j + 3)) k ∧
      zmul ((2 ^ svN.getD j 0 : Nat) : Int) P = .affine c.x0 c.y0 := by
  obtain ⟨k, hk⟩ := P384EcdhWin.plane_part hC ha hG (svN.getD j 0)
  refine ⟨chainAt P (svN.getD j 0), k, hG.chainOk hC _, ?_, ?_⟩
  · simp only [svVal, show 4 * j / 4 = j by omega, show (4 * j + 1) / 4 = j by omega,
      show (4 * j + 2) / 4 = j by omega, show (4 * j + 3) / 4 = j by omega, show 4 * j % 4 = 0 by omega,
      show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 3) % 4 = 3 by omega, psV]
    exact hk
  · rw [zmul_natCast]
    have h := hG.aff (svN.getD j 0) 1 (by decide) (by decide)
    rw [Nat.mul_one] at h
    exact h

end Pts

end VG.Proof.Fe48.X86_64.P384C6
