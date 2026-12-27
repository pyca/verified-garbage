module

public import VerifiedGarbage.Proof.Fe48.X86_64.P521HalfData
public import VerifiedGarbage.Proof.Fe48.X86_64.P521TreeLink
public import VerifiedGarbage.Impl.Fe48.X86_64.P521Tree8
public import VerifiedGarbage.Proof.Fe48.X86_64.FldEnv
public import VerifiedGarbage.Proof.Framework.X86_64.CallInlineN
import VerifiedGarbage.Proof.Fe48.X86_64.P521HalfChk0
import VerifiedGarbage.Proof.Fe48.X86_64.P521HalfChk1
import VerifiedGarbage.Proof.Framework.KernelRfl
import all Init.Data.Nat.Bitwise.Basic

-- separate module: the kernel checks of the products' atoms, which take seconds, apart from the comb's proof that uses them

/-!
# The P-521 comb's tree in a half of eight lanes: its code computes its statements

The code of a half's tree (`P521Half.stepsH`) runs its checked parts one after the other (`runH`), and the atoms of
the parts' products are the statements' products (`fin_eq`): the elements it ends with are the statements' result,
from the leaves' atoms. Partly generated.
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.P521Half

open VG VG.X86_64
open VG.Proof.P256.X86_64.Ifma
open VG.Proof.Fe48.X86_64 VG.Proof.Fe48.X86_64.P521W VG.Proof.Fe48.X86_64.P521HalfW
open VG.Impl.Fe48.X86_64.P521K VG.Impl.Fe48.X86_64 VG.Impl.Fe48.X86_64.P521C6
open VG.Proof.Fe48.X86_64.P521Tree (canon srunL chkL srunL_ok evF_eq_of_canon)
open VG.Spec.P521 (p)

theorem parH_sub : SubZ zH zKH := by decide

theorem prodsH' : ProdsW parH p 11 11 UW Ya Yb Yc Yo zKH (.block carA) mlH := prodsH parH_sub

theorem parL_H : ParL parH := ⟨by decide +kernel, rfl, fun _ _ => rfl⟩

theorem seqCW_app (car : Prog isa) (ml : Bool → Bool → Prog isa) : ∀ (a b : List BlkW) {s : State} {Q : State → Prop}, a ≠ [] →
    WP isa (seqCW car ml a) s (fun t => WP isa (seqCW car ml b) t Q) → WP isa (seqCW car ml (a ++ b)) s Q
  | [], _, _, _, h, _ => absurd rfl h
  | [_], [], _, _, _, h => WP.mono h fun _ h => WP.block_nil_iff.1 h
  | [_], _ :: _, _, _, _, h => WP.seq_iff.2 h
  | _ :: y :: a, b, _, _, _, h =>
    WP.seq_iff.2 (WP.mono (WP.seq_iff.1 h) fun _ h => seqCW_app car ml (y :: a) b (List.cons_ne_nil _ _) h)

/-- The code after its first parts, from `s`: the elements `K` hold the combinations `S` of the atoms `E`. -/
def TI (E : Nat → Fin p) (s : State) (K : List EntS) (S : List (List Tm)) (t : State) : Prop :=
  VsL parH s t ∧ Ctx parH t ∧ KOk kFix t ∧ HoldsW UW 0 11 t K fun i => evF E (S.getD i [])

theorem chainW (E : Nat → Fin p) (s : State) (K : Nat → List EntS) (S : Nat → List (List Tm)) (L : Nat → List BlkW)
    (h0 : L 0 ≠ []) (n : Nat)
    (hc : ∀ i < n + 1, ∀ {t : State}, TI E s (K i) (S i) t →
      WP isa (seqCW (.block carA) mlH (L i)) t (TI E s (K (i + 1)) (S (i + 1))))
    {t : State} (ht : TI E s (K 0) (S 0) t) :
    WP isa (seqCW (.block carA) mlH ((List.range (n + 1)).flatMap L)) t (TI E s (K (n + 1)) (S (n + 1))) := by
  induction n with
  | zero =>
    rw [List.range_one, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact hc 0 (Nat.zero_lt_one) ht
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have ne : (List.range (n + 1)).flatMap L ≠ [] := fun e =>
      h0 (List.flatMap_eq_nil_iff.1 e 0 (List.mem_range.2 (Nat.succ_pos n)))
    exact seqCW_app _ _ _ _ ne (WP.mono (ih fun i hi => hc i (by omega)) fun _ h => hc (n + 1) (by omega) h)

theorem tc0 (E : Nat → Fin p) (hok : ∀ q ∈ hO0, E q.1 = evF E q.2.1 * evF E q.2.2) {s t : State}
    (h : TI E s hK0 hS0 t) : WP isa (seqCW (.block carA) mlH hL0) t (TI E s hK1 hS1) :=
  WP.mono (run_okW parL_H hX39 (by decide) prodsH' h_run0 h.2.1 h.2.2.1 h.2.2.2 fun _ _ => by
    rw [seqX_sym E (hL0.flatMap BlkW.blks) hS0 hI0 h_num0 (by rw [h_obl0]; exact hok), h_sym0])
    fun _ ⟨v, c, k, H⟩ => ⟨h.1.trans v, c, k, H⟩

theorem tc1 (E : Nat → Fin p) (hok : ∀ q ∈ hO1, E q.1 = evF E q.2.1 * evF E q.2.2) {s t : State}
    (h : TI E s hK1 hS1 t) : WP isa (seqCW (.block carA) mlH hL1) t (TI E s hK2 hS2) :=
  WP.mono (run_okW parL_H hX39 (by decide) prodsH' h_run1 h.2.1 h.2.2.1 h.2.2.2 fun _ _ => by
    rw [seqX_sym E (hL1.flatMap BlkW.blks) hS1 hI1 h_num1 (by rw [h_obl1]; exact hok), h_sym1])
    fun _ ⟨v, c, k, H⟩ => ⟨h.1.trans v, c, k, H⟩

theorem tc2 (E : Nat → Fin p) (hok : ∀ q ∈ hO2, E q.1 = evF E q.2.1 * evF E q.2.2) {s t : State}
    (h : TI E s hK2 hS2 t) : WP isa (seqCW (.block carA) mlH hL2) t (TI E s hK3 hS3) :=
  WP.mono (run_okW parL_H hX39 (by decide) prodsH' h_run2 h.2.1 h.2.2.1 h.2.2.2 fun _ _ => by
    rw [seqX_sym E (hL2.flatMap BlkW.blks) hS2 hI2 h_num2 (by rw [h_obl2]; exact hok), h_sym2])
    fun _ ⟨v, c, k, H⟩ => ⟨h.1.trans v, c, k, H⟩

theorem tc3 (E : Nat → Fin p) (hok : ∀ q ∈ hO3, E q.1 = evF E q.2.1 * evF E q.2.2) {s t : State}
    (h : TI E s hK3 hS3 t) : WP isa (seqCW (.block carA) mlH hL3) t (TI E s hK4 hS4) :=
  WP.mono (run_okW parL_H hX39 (by decide) prodsH' h_run3 h.2.1 h.2.2.1 h.2.2.2 fun _ _ => by
    rw [seqX_sym E (hL3.flatMap BlkW.blks) hS3 hI3 h_num3 (by rw [h_obl3]; exact hok), h_sym3])
    fun _ ⟨v, c, k, H⟩ => ⟨h.1.trans v, c, k, H⟩

theorem tc4 (E : Nat → Fin p) (hok : ∀ q ∈ hO4, E q.1 = evF E q.2.1 * evF E q.2.2) {s t : State}
    (h : TI E s hK4 hS4 t) : WP isa (seqCW (.block carA) mlH hL4) t (TI E s hK5 hS5) :=
  WP.mono (run_okW parL_H hX39 (by decide) prodsH' h_run4 h.2.1 h.2.2.1 h.2.2.2 fun _ _ => by
    rw [seqX_sym E (hL4.flatMap BlkW.blks) hS4 hI4 h_num4 (by rw [h_obl4]; exact hok), h_sym4])
    fun _ ⟨v, c, k, H⟩ => ⟨h.1.trans v, c, k, H⟩

theorem tc5 (E : Nat → Fin p) (hok : ∀ q ∈ hO5, E q.1 = evF E q.2.1 * evF E q.2.2) {s t : State}
    (h : TI E s hK5 hS5 t) : WP isa (seqCW (.block carA) mlH hL5) t (TI E s hK6 hS6) :=
  WP.mono (run_okW parL_H hX39 (by decide) prodsH' h_run5 h.2.1 h.2.2.1 h.2.2.2 fun _ _ => by
    rw [seqX_sym E (hL5.flatMap BlkW.blks) hS5 hI5 h_num5 (by rw [h_obl5]; exact hok), h_sym5])
    fun _ ⟨v, c, k, H⟩ => ⟨h.1.trans v, c, k, H⟩

theorem tc6 (E : Nat → Fin p) (hok : ∀ q ∈ hO6, E q.1 = evF E q.2.1 * evF E q.2.2) {s t : State}
    (h : TI E s hK6 hS6 t) : WP isa (seqCW (.block carA) mlH hL6) t (TI E s hK7 hS7) :=
  WP.mono (run_okW parL_H hX39 (by decide) prodsH' h_run6 h.2.1 h.2.2.1 h.2.2.2 fun _ _ => by
    rw [seqX_sym E (hL6.flatMap BlkW.blks) hS6 hI6 h_num6 (by rw [h_obl6]; exact hok), h_sym6])
    fun _ ⟨v, c, k, H⟩ => ⟨h.1.trans v, c, k, H⟩

theorem tc7 (E : Nat → Fin p) (hok : ∀ q ∈ hO7, E q.1 = evF E q.2.1 * evF E q.2.2) {s t : State}
    (h : TI E s hK7 hS7 t) : WP isa (seqCW (.block carA) mlH hL7) t (TI E s hK8 hS8) :=
  WP.mono (run_okW parL_H hX39 (by decide) prodsH' h_run7 h.2.1 h.2.2.1 h.2.2.2 fun _ _ => by
    rw [seqX_sym E (hL7.flatMap BlkW.blks) hS7 hI7 h_num7 (by rw [h_obl7]; exact hok), h_sym7])
    fun _ ⟨v, c, k, H⟩ => ⟨h.1.trans v, c, k, H⟩

theorem tc8 (E : Nat → Fin p) (hok : ∀ q ∈ hO8, E q.1 = evF E q.2.1 * evF E q.2.2) {s t : State}
    (h : TI E s hK8 hS8 t) : WP isa (seqCW (.block carA) mlH hL8) t (TI E s hK9 hS9) :=
  WP.mono (run_okW parL_H hX39 (by decide) prodsH' h_run8 h.2.1 h.2.2.1 h.2.2.2 fun _ _ => by
    rw [seqX_sym E (hL8.flatMap BlkW.blks) hS8 hI8 h_num8 (by rw [h_obl8]; exact hok), h_sym8])
    fun _ ⟨v, c, k, H⟩ => ⟨h.1.trans v, c, k, H⟩

theorem tc9 (E : Nat → Fin p) (hok : ∀ q ∈ hO9, E q.1 = evF E q.2.1 * evF E q.2.2) {s t : State}
    (h : TI E s hK9 hS9 t) : WP isa (seqCW (.block carA) mlH hL9) t (TI E s hK10 hS10) :=
  WP.mono (run_okW parL_H hX39 (by decide) prodsH' h_run9 h.2.1 h.2.2.1 h.2.2.2 fun _ _ => by
    rw [seqX_sym E (hL9.flatMap BlkW.blks) hS9 hI9 h_num9 (by rw [h_obl9]; exact hok), h_sym9])
    fun _ ⟨v, c, k, H⟩ => ⟨h.1.trans v, c, k, H⟩

def hKf (i : Nat) : List EntS := [hK0, hK1, hK2, hK3, hK4, hK5, hK6, hK7, hK8, hK9, hK10].getD i []

def hSf (i : Nat) : List (List Tm) := [hS0, hS1, hS2, hS3, hS4, hS5, hS6, hS7, hS8, hS9, hS10].getD i []

def hLf (i : Nat) : List BlkW := [hL0, hL1, hL2, hL3, hL4, hL5, hL6, hL7, hL8, hL9].getD i []

def hOf (i : Nat) : List (Nat × List Tm × List Tm) := [hO0, hO1, hO2, hO3, hO4, hO5, hO6, hO7, hO8, hO9].getD i []

def hO : List (Nat × List Tm × List Tm) := (List.range 10).flatMap hOf

theorem tcAll (E : Nat → Fin p) (hok : ∀ i < 10, ∀ q ∈ hOf i, E q.1 = evF E q.2.1 * evF E q.2.2) {s : State} :
    ∀ i < 9 + 1, ∀ {t : State}, TI E s (hKf i) (hSf i) t →
      WP isa (seqCW (.block carA) mlH (hLf i)) t (TI E s (hKf (i + 1)) (hSf (i + 1)))
  | 0, _, _, h => tc0 E (hok 0 (by decide)) h
  | 1, _, _, h => tc1 E (hok 1 (by decide)) h
  | 2, _, _, h => tc2 E (hok 2 (by decide)) h
  | 3, _, _, h => tc3 E (hok 3 (by decide)) h
  | 4, _, _, h => tc4 E (hok 4 (by decide)) h
  | 5, _, _, h => tc5 E (hok 5 (by decide)) h
  | 6, _, _, h => tc6 E (hok 6 (by decide)) h
  | 7, _, _, h => tc7 E (hok 7 (by decide)) h
  | 8, _, _, h => tc8 E (hok 8 (by decide)) h
  | 9, _, _, h => tc9 E (hok 9 (by decide)) h
  | n + 10, hn, _, _ => absurd hn (by omega)

theorem h_eq : (P521Half.steps P521Half.CS P521Half.mulKLit P521Half.stepsH).inlineAll =
    seqCW (.block carA) mlH ((List.range 10).flatMap hLf) := by kernel_rfl

theorem runH (E : Nat → Fin p) (hok : ∀ q ∈ hO, E q.1 = evF E q.2.1 * evF E q.2.2) {s t : State}
    (h : TI E s hK0 hS0 t) : WP isa (P521Half.steps P521Half.CS P521Half.mulKLit P521Half.stepsH).inlineAll t (TI E s hK10 hS10) := by
  rw [h_eq]
  exact chainW E s hKf hSf hLf (List.cons_ne_nil _ _) 9
    (tcAll E fun i hi q hq => hok q (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, hq⟩)) h

/-! ## The atoms are the statements' -/

theorem hO_ok : OkO 92 hO = true := by decide +kernel

/-- The statements' products: their variables and the numbers of their atoms. -/
def pvH : List (Nat × Nat) := [(24, 23), (26, 24), (28, 25), (30, 26), (31, 27), (32, 28), (35, 29), (37, 30), (38, 31), (41, 32), (43, 33), (45, 34), (47, 35), (49, 36), (51, 37), (52, 38), (55, 39), (57, 40), (59, 41), (61, 42), (63, 43), (65, 44), (66, 45), (69, 46), (71, 47), (73, 48), (75, 49), (77, 50), (79, 51), (80, 52), (83, 53), (85, 54), (88, 55), (90, 56), (91, 57), (94, 58), (96, 59), (98, 60), (100, 61), (103, 62), (105, 63), (107, 64), (108, 65), (111, 66), (113, 67), (114, 68), (117, 69), (119, 70), (121, 71), (123, 72), (125, 73), (127, 74), (128, 75), (131, 76), (133, 77), (136, 78), (138, 79), (139, 80), (142, 81), (144, 82), (148, 83), (149, 84), (151, 85), (153, 86), (156, 87), (158, 88), (160, 89), (162, 90), (165, 91), (166, 92), (168, 93), (170, 94), (173, 95), (175, 96), (178, 97), (180, 98), (182, 99)]

/-- Where the results' lanes are among the elements the code ends with. -/
def resI : List Nat := [8, 9, 10, 11, 4, 5, 6, 7, 0, 1, 2, 3]

/-- The atom of lane `k` of the product of variable `d`. -/
def atmH (d k : Nat) : Nat := 4 * ((pvH.find? fun q => q.1 == d).map (·.2)).getD 0 + k

/-- The atoms of value zero: the bias's. -/
def zAt (a : Nat) : Bool := a == 88 || a == 89 || a == 90

theorem chk_ok : chkL atmH zAt hO P521Tree8.halfProg.1 = true := by decide +kernel

/-- The statements' results: `x`, `n` and the scale. -/
def resV : List Nat := [P521Tree8.halfProg.2.1.x, P521Tree8.halfProg.2.1.n, P521Tree8.halfProg.2.2]

theorem canon_ok : (List.range 12).all (fun i => canon zAt (hS10.getD (resI.getD i 0) []) ==
    canon zAt (srunL atmH P521Tree8.halfProg.1 (resV.getD (i / 4) 0) (i % 4))) = true := by
  decide +kernel

/-- The code's results are the statements', from the atoms of the leaves. -/
theorem fin_eq {x : Nat → Fin p} (hZ : ∀ a, zAt a = true → x a = 0)
    (hO' : ∀ q ∈ hO, x q.1 = evF x q.2.1 * evF x q.2.2) :
    ∀ i < 12, evF x (hS10.getD (resI.getD i 0) []) =
      P384Tree.run (fun v k => x (4 * v + k)) P521Tree8.halfProg.1 (resV.getD (i / 4) 0) (i % 4) := fun i hi => by
  have h := List.all_eq_true.1 canon_ok i (List.mem_range.2 hi)
  rw [beq_iff_eq] at h
  rw [evF_eq_of_canon hZ h, srunL_ok hZ hO' P521Tree8.halfProg.1 chk_ok _ (i % 4) (by omega)]

end VG.Proof.Fe48.X86_64.P521Half
