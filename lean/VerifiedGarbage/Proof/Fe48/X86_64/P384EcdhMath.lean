module

public import VerifiedGarbage.Proof.Fe48.X86_64.P384OddLink
public import VerifiedGarbage.Proof.Fe48.X86_64.P384ChainLoop
public import VerifiedGarbage.Proof.Fe48.X86_64.P384ChainEnd
public import VerifiedGarbage.Proof.Fe48.X86_64.P384Sel
import VerifiedGarbage.Proof.Weierstrass.Comb
import VerifiedGarbage.Proof.Weierstrass.Booth

-- separate module: the window's field and group math, which imports no code and builds apart from the code's proofs

/-! # P-384 by the run-time comb: the window's math

From the point `P`, the plane's entry and doublings give each part's plane state; the odd tables give each part's odd
multiples at a common scale; the digits (`digB` of the table's bits) choose a column group's entries; the chain and its
end give `acc 24` times `P`, which is the odd scalar (`acc_digits`).
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.P384EcdhWin

open VG VG.Proof.Weierstrass Spec.Weierstrass
open VG.Proof.Fe48.X86_64
open VG.Proof.Fe48.X86_64.P384Plane (PS entPS psV)
open VG.Proof.Fe48.X86_64.P384Odd
open VG.Proof.Fe48.X86_64.P384Chain (digB acc colv DigOk N381 W1 W2 W3 acc_digits)
open VG.Proof.Fe48.X86_64.P384ChainLoop (Wj grp_math chain_math chainW grpG)
open VG.Proof.Fe48.X86_64.P384Group (GrpIn)
open VG.Proof.Fe48.X86_64.P384ChainExit (ExitIn xL_Xr xL_Yr xL_Zr end_math)

/-! ## The digits -/

theorem dig_bits (b0 b1 b2 b3 : Bool) :
    ((if b0 then 1 else -1 : Int) + 2 * (if b1 then 1 else -1) + 4 * (if b2 then 1 else -1) + 8 * (if b3 then 1 else -1)) =
      if b3 then ((2 * P384Sel.dIxB b0 b1 b2 b3 + 1 : Nat) : Int) else -((2 * P384Sel.dIxB b0 b1 b2 b3 + 1 : Nat) : Int) := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide

theorem dIxB_lt (b0 b1 b2 b3 : Bool) : P384Sel.dIxB b0 b1 b2 b3 < 8 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide

/-- The entry that lane `l` of part `j` of group `v` chooses. -/
def selF (B v j l : Nat) : Nat :=
  P384Sel.dIxB (B.testBit (96 * j + 16 * v + 4 * l)) (B.testBit (96 * j + 16 * v + 4 * l + 1))
    (B.testBit (96 * j + 16 * v + 4 * l + 2)) (B.testBit (96 * j + 16 * v + 4 * l + 3))

/-- Its sign. -/
def selS (B v j l : Nat) : Bool := B.testBit (96 * j + 16 * v + 4 * l + 3)

/-- Digit `j` of column `4 v + l`: its top bit is the sign, the others the entry. -/
theorem digB_sel (B v j l : Nat) : digB B (4 * v + l) j =
    if selS B v j l then ((2 * selF B v j l + 1 : Nat) : Int) else -((2 * selF B v j l + 1 : Nat) : Int) := by
  rw [digB, show 96 * j + 4 * (4 * v + l) = 96 * j + 16 * v + 4 * l by omega]
  simp only [hEps]
  exact dig_bits _ _ _ _

theorem digOk (B : Nat) : DigOk (digB B) := by
  intro c hc j hj
  rw [show c = 4 * (c / 4) + c % 4 by omega, digB_sel]
  have := dIxB_lt (B.testBit (96 * j + 16 * (c / 4) + 4 * (c % 4))) (B.testBit (96 * j + 16 * (c / 4) + 4 * (c % 4) + 1))
    (B.testBit (96 * j + 16 * (c / 4) + 4 * (c % 4) + 2)) (B.testBit (96 * j + 16 * (c / 4) + 4 * (c % 4) + 3))
  simp only [selF]
  split <;> omega

/-! ## The plane: each part's state -/

section
variable {C : Curve}

/-- A point of the large prime order `n`. -/
theorem gen_of (hO : PrimeOrder C) {P : Point C} (hP : onCurve C P = true) (hP0 : P ≠ .infinity) (hn : N381 ≤ C.n)
    (hno : C.n % 2 = 1) : Gen P where
  on := hP
  ne := hP0
  ord := hO
  small a k h0 hk h := by
    have h' : (C.n : Int) ∣ 2 ^ a * (k : Int) := by
      have := Int.natCast_dvd_natCast.mpr h
      rwa [Int.natCast_mul, Int.natCast_pow] at this
    have h'' : C.n ∣ k := Int.natCast_dvd_natCast.mp (dvd_of_dvd_two_pow hno a h')
    have := Nat.le_of_dvd h0 h''
    have : 24 < N381 := by decide
    omega

theorem psT_entPS (x y : Fe C) : psT (entPS x y) = planeEntry x y := by
  have f3 : (Fin.ofNat C.p 3 : Fe C) = 3 := rfl
  simp only [psT, entPS, planeEntry, fin2, f3, Prod.mk.injEq, true_and]
  grind

/-- Part `p`'s state: the entry's `96 p`-fold double is a plane state of `2^(96 p) P`. -/
theorem plane_part (hC : Law C) (ha : AM3 C) {P : Point C} (hG : Gen P) (n : Nat) :
    ∃ k, PlaneSt (chainAt P n) ((entPS (ptX P) (ptY P)).dbls n).s ((entPS (ptX P) (ptY P)).dbls n).eta
      ((entPS (ptX P) (ptY P)).dbls n).t ((entPS (ptX P) (ptY P)).dbls n).H k := by
  have ex : (chainAt P 0).x0 = ptX P := by show ptX (mul (2 ^ 0) P) = ptX P; rw [Nat.pow_zero, mul_one_pt]
  have ey : (chainAt P 0).y0 = ptY P := by show ptY (mul (2 ^ 0) P) = ptY P; rw [Nat.pow_zero, mul_one_pt]
  have hx : (chainAt P 0).x0 ≠ (chainAt P 0).x1 := by
    have h := (hG.xne hC 0 1 2 (by decide) (by decide) (by decide)).ne (hG.aff 0 1 (by decide) (by decide))
      (hG.aff 0 2 (by decide) (by decide))
    rw [Nat.mul_one] at h
    exact h
  have E := PlaneSt.entry hC ha (hG.chainOk hC 0) hx
  obtain ⟨k', h'⟩ := hG.iter hC (S := planeEntry (chainAt P 0).x0 (chainAt P 0).y0) E n
  rw [Nat.zero_add, ex, ey, ← psT_entPS, ← psT_dbls] at h'
  exact ⟨k', h'⟩

end

/-! ## The odd tables, the groups and the chain -/

section
variable {m : Nat} [NeZero m]

/-- The odd tables' inputs: each part's plane state and its lane of place 0 after the plane. -/
def oddI (Sf : PS m) (x y : Fin m) (j : Nat) : OddIn m := oddIn ((entPS x y).dbls (96 * j)) (psV Sf j)

/-- Entry `e` of part `p` of the odd tables. -/
def tabX (I : Nat → OddIn m) (e p : Nat) : Fin m := evF (oEnv I) (oS10.getD (4 + 4 * e + p) [])

def tabY (I : Nat → OddIn m) (e p : Nat) : Fin m := evF (oEnv I) (oS10.getD (36 + 4 * e + p) [])

/-- Group `v`'s inputs: the tables, the common scale, and the entries the digits of `B` choose. -/
def grpIn (I : Nat → OddIn m) (B v : Nat) : GrpIn m :=
  ⟨tabX I, tabY I, fun _ => oZ I, fun j l => tabX I (selF B v j l) j,
    fun j l => if selS B v j l then tabY I (selF B v j l) j else -tabY I (selF B v j l) j⟩

/-- The chain's end's inputs from the chain's last window. -/
def exitOf (W : P384Chain.WinIn m) (kb kr : Fin m) : ExitIn m :=
  ⟨W.X, W.N, W.H, W.L, W.xc, W.nc, W.zc, W.U0, W.C, W.U2, W.U3, kb, 3, kr⟩

end

theorem wj_nat {j : Nat} (hj : j < 4) : Wj j = ((2 ^ (96 * j) : Nat) : Int) := by
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;> decide +kernel

section
variable {C : Curve}

/-- The odd tables hold `(2 e + 1) 2^(96 j) P` at the common scale. -/
theorem tab_sc (hC : Law C) (ha : AM3 C) (h12 : (12 : Fe C) ≠ 0) {P : Point C} (hG : Gen P) (Sf : PS C.p)
    {e j : Nat} (he : e < 8) (hj : j < 4) :
    Sc (oZ (oddI Sf (ptX P) (ptY P))) (tabX (oddI Sf (ptX P) (ptY P)) e j) (tabY (oddI Sf (ptX P) (ptY P)) e j)
      (zmul (((2 * e + 1 : Nat) : Int) * Wj j) P) := by
  have h := odd_tables hC ha h12 (I := oddI Sf (ptX P) (ptY P)) (R := fun _ => P) (a := fun p => 96 * p)
    (S := fun p => (entPS (ptX P) (ptY P)).dbls (96 * p)) (z := fun p => psV Sf p)
    (kk := fun p => Classical.choose (plane_part hC ha hG (96 * p))) (fun _ _ => hG)
    (fun p _ => Classical.choose_spec (plane_part hC ha hG (96 * p))) (fun _ _ => rfl) he hj
  rw [wj_nat hj, ← Int.natCast_mul, zmul_natCast, Nat.mul_comm]
  exact h

/-- The window's math: the chain over the groups that the digits of `B` choose, and its end, give `acc 24` times
`P`, with `acc 24` the scalar that `B` encodes. -/
theorem win_math (hC : Law C) (hO : PrimeOrder C) (ha : AM3 C) (h2 : (2 : Fe C) ≠ 0) (h12 : (12 : Fe C) ≠ 0)
    {P : Point C} (hP : onCurve C P = true) (hP0 : P ≠ .infinity) (hn : N381 ≤ C.n) (hno : C.n % 2 = 1)
    (B : Nat) (Sf : PS C.p) (u2 u3 kr : Fe C) :
    Rep C (xL_Xr (exitOf (chainW (grpIn (oddI Sf (ptX P) (ptY P)) B) u2 u3) (Fin.ofNat C.p (3 * C.b)) kr))
      (xL_Yr (exitOf (chainW (grpIn (oddI Sf (ptX P) (ptY P)) B) u2 u3) (Fin.ofNat C.p (3 * C.b)) kr))
      (xL_Zr (exitOf (chainW (grpIn (oddI Sf (ptX P) (ptY P)) B) u2 u3) (Fin.ofNat C.p (3 * C.b)) kr))
      (zmul (acc (digB B) 24) P) := by
  have hG := gen_of hO hP hP0 hn hno
  have hd := digOk B
  obtain ⟨hI, hS⟩ := chain_math hC hO ha h2 hP hP0 hn hno hd (grpIn (oddI Sf (ptX P) (ptY P)) B) u2 u3
    fun v hv l hl => grp_math hC hO h2 hP hP0 hn hno hd (grpIn (oddI Sf (ptX P) (ptY P)) B v) (c := 4 * v + l)
      (by omega) hl (F := fun j => selF B v j l) (sg := fun j => selS B v j l)
      (fun j hj => tab_sc hC ha h12 hG Sf (dIxB_lt _ _ _ _) hj) (fun _ _ => rfl) (fun _ _ => rfl)
      fun j _ => digB_sel B v j l
  exact end_math hC hO ha h2 hP hP0 hn hno hd _ hI hS rfl rfl

end

end VG.Proof.Fe48.X86_64.P384EcdhWin
