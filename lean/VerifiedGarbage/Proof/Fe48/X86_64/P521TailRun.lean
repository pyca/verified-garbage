module

public import VerifiedGarbage.Proof.Fe48.X86_64.P521TailData
public import VerifiedGarbage.Proof.Fe48.X86_64.P521TreeRun
public import VerifiedGarbage.Impl.Fe48.X86_64.P521Tree8
import VerifiedGarbage.Proof.Fe48.X86_64.P521TailChk
import VerifiedGarbage.Proof.Framework.KernelRfl
import all Init.Data.Nat.Bitwise.Basic

-- separate module: the kernel checks of the products' atoms, which take seconds, apart from the comb's proof that uses them

/-!
# The P-521 comb's last four-lane statements: their code computes them

The code of the statements that join the halves' results (`P521Tail.stepsT`) runs its checked parts one after the
other (`runT`) in the four-lane comb's working space, and the atoms of the parts' products are the statements'
products (`fin_eq`): the elements it ends with are the statements' result, from the inputs' atoms. Partly generated.
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.P521Tail

open VG VG.X86_64
open VG.Proof.P256.X86_64.Ifma
open VG.Proof.Fe48.X86_64 VG.Proof.Fe48.X86_64.P521W
open VG.Impl.Fe48.X86_64.P521K VG.Impl.Fe48.X86_64 VG.Impl.Fe48.X86_64.P521C6 VG.Impl.Fe48.X86_64.P521Tail
open VG.Proof.Fe48.X86_64.P521Tree (TI chainW parL_Tr prodsTr canon srunL chkL srunL_ok evF_eq_of_canon)
open VG.Spec.P521 (p)

theorem tc0 (E : Nat → Fin p) (hok : ∀ q ∈ hO0, E q.1 = evF E q.2.1 * evF E q.2.2) {s t : State}
    (h : TI E s hK0 hS0 t) : WP isa (seqCW (.block carA) mlW hL0) t (TI E s hK1 hS1) :=
  WP.mono (run_okW parL_Tr hX39 (by decide) prodsTr h_run0 h.2.1 h.2.2.1 h.2.2.2 fun _ _ => by
    rw [seqX_sym E (hL0.flatMap BlkW.blks) hS0 hI0 h_num0 (by rw [h_obl0]; exact hok), h_sym0])
    fun _ ⟨v, c, k, H⟩ => ⟨h.1.trans v, c, k, H⟩

theorem tc1 (E : Nat → Fin p) (hok : ∀ q ∈ hO1, E q.1 = evF E q.2.1 * evF E q.2.2) {s t : State}
    (h : TI E s hK1 hS1 t) : WP isa (seqCW (.block carA) mlW hL1) t (TI E s hK2 hS2) :=
  WP.mono (run_okW parL_Tr hX39 (by decide) prodsTr h_run1 h.2.1 h.2.2.1 h.2.2.2 fun _ _ => by
    rw [seqX_sym E (hL1.flatMap BlkW.blks) hS1 hI1 h_num1 (by rw [h_obl1]; exact hok), h_sym1])
    fun _ ⟨v, c, k, H⟩ => ⟨h.1.trans v, c, k, H⟩

theorem tc2 (E : Nat → Fin p) (hok : ∀ q ∈ hO2, E q.1 = evF E q.2.1 * evF E q.2.2) {s t : State}
    (h : TI E s hK2 hS2 t) : WP isa (seqCW (.block carA) mlW hL2) t (TI E s hK3 hS3) :=
  WP.mono (run_okW parL_Tr hX39 (by decide) prodsTr h_run2 h.2.1 h.2.2.1 h.2.2.2 fun _ _ => by
    rw [seqX_sym E (hL2.flatMap BlkW.blks) hS2 hI2 h_num2 (by rw [h_obl2]; exact hok), h_sym2])
    fun _ ⟨v, c, k, H⟩ => ⟨h.1.trans v, c, k, H⟩

theorem tc3 (E : Nat → Fin p) (hok : ∀ q ∈ hO3, E q.1 = evF E q.2.1 * evF E q.2.2) {s t : State}
    (h : TI E s hK3 hS3 t) : WP isa (seqCW (.block carA) mlW hL3) t (TI E s hK4 hS4) :=
  WP.mono (run_okW parL_Tr hX39 (by decide) prodsTr h_run3 h.2.1 h.2.2.1 h.2.2.2 fun _ _ => by
    rw [seqX_sym E (hL3.flatMap BlkW.blks) hS3 hI3 h_num3 (by rw [h_obl3]; exact hok), h_sym3])
    fun _ ⟨v, c, k, H⟩ => ⟨h.1.trans v, c, k, H⟩

theorem tc4 (E : Nat → Fin p) (hok : ∀ q ∈ hO4, E q.1 = evF E q.2.1 * evF E q.2.2) {s t : State}
    (h : TI E s hK4 hS4 t) : WP isa (seqCW (.block carA) mlW hL4) t (TI E s hK5 hS5) :=
  WP.mono (run_okW parL_Tr hX39 (by decide) prodsTr h_run4 h.2.1 h.2.2.1 h.2.2.2 fun _ _ => by
    rw [seqX_sym E (hL4.flatMap BlkW.blks) hS4 hI4 h_num4 (by rw [h_obl4]; exact hok), h_sym4])
    fun _ ⟨v, c, k, H⟩ => ⟨h.1.trans v, c, k, H⟩

theorem tc5 (E : Nat → Fin p) (hok : ∀ q ∈ hO5, E q.1 = evF E q.2.1 * evF E q.2.2) {s t : State}
    (h : TI E s hK5 hS5 t) : WP isa (seqCW (.block carA) mlW hL5) t (TI E s hK6 hS6) :=
  WP.mono (run_okW parL_Tr hX39 (by decide) prodsTr h_run5 h.2.1 h.2.2.1 h.2.2.2 fun _ _ => by
    rw [seqX_sym E (hL5.flatMap BlkW.blks) hS5 hI5 h_num5 (by rw [h_obl5]; exact hok), h_sym5])
    fun _ ⟨v, c, k, H⟩ => ⟨h.1.trans v, c, k, H⟩

theorem tc6 (E : Nat → Fin p) (hok : ∀ q ∈ hO6, E q.1 = evF E q.2.1 * evF E q.2.2) {s t : State}
    (h : TI E s hK6 hS6 t) : WP isa (seqCW (.block carA) mlW hL6) t (TI E s hK7 hS7) :=
  WP.mono (run_okW parL_Tr hX39 (by decide) prodsTr h_run6 h.2.1 h.2.2.1 h.2.2.2 fun _ _ => by
    rw [seqX_sym E (hL6.flatMap BlkW.blks) hS6 hI6 h_num6 (by rw [h_obl6]; exact hok), h_sym6])
    fun _ ⟨v, c, k, H⟩ => ⟨h.1.trans v, c, k, H⟩

theorem tc7 (E : Nat → Fin p) (hok : ∀ q ∈ hO7, E q.1 = evF E q.2.1 * evF E q.2.2) {s t : State}
    (h : TI E s hK7 hS7 t) : WP isa (seqCW (.block carA) mlW hL7) t (TI E s hK8 hS8) :=
  WP.mono (run_okW parL_Tr hX39 (by decide) prodsTr h_run7 h.2.1 h.2.2.1 h.2.2.2 fun _ _ => by
    rw [seqX_sym E (hL7.flatMap BlkW.blks) hS7 hI7 h_num7 (by rw [h_obl7]; exact hok), h_sym7])
    fun _ ⟨v, c, k, H⟩ => ⟨h.1.trans v, c, k, H⟩

def hKf (i : Nat) : List EntS := [hK0, hK1, hK2, hK3, hK4, hK5, hK6, hK7, hK8].getD i []

def hSf (i : Nat) : List (List Tm) := [hS0, hS1, hS2, hS3, hS4, hS5, hS6, hS7, hS8].getD i []

def hLf (i : Nat) : List BlkW := [hL0, hL1, hL2, hL3, hL4, hL5, hL6, hL7].getD i []

def hOf (i : Nat) : List (Nat × List Tm × List Tm) := [hO0, hO1, hO2, hO3, hO4, hO5, hO6, hO7].getD i []

def hO : List (Nat × List Tm × List Tm) := (List.range 8).flatMap hOf

theorem tcAll (E : Nat → Fin p) (hok : ∀ i < 8, ∀ q ∈ hOf i, E q.1 = evF E q.2.1 * evF E q.2.2) {s : State} :
    ∀ i < 7 + 1, ∀ {t : State}, TI E s (hKf i) (hSf i) t →
      WP isa (seqCW (.block carA) mlW (hLf i)) t (TI E s (hKf (i + 1)) (hSf (i + 1)))
  | 0, _, _, h => tc0 E (hok 0 (by decide)) h
  | 1, _, _, h => tc1 E (hok 1 (by decide)) h
  | 2, _, _, h => tc2 E (hok 2 (by decide)) h
  | 3, _, _, h => tc3 E (hok 3 (by decide)) h
  | 4, _, _, h => tc4 E (hok 4 (by decide)) h
  | 5, _, _, h => tc5 E (hok 5 (by decide)) h
  | 6, _, _, h => tc6 E (hok 6 (by decide)) h
  | 7, _, _, h => tc7 E (hok 7 (by decide)) h
  | n + 8, hn, _, _ => absurd hn (by omega)

theorem t_eq : (P521C6.steps stepsT).inlineAll =
    seqCW (.block carA) mlW ((List.range 8).flatMap hLf) := by kernel_rfl

theorem runT (E : Nat → Fin p) (hok : ∀ q ∈ hO, E q.1 = evF E q.2.1 * evF E q.2.2) {s t : State}
    (h : TI E s hK0 hS0 t) : WP isa (P521C6.steps stepsT).inlineAll t (TI E s hK8 hS8) := by
  rw [t_eq]
  exact chainW E s hKf hSf hLf (List.cons_ne_nil _ _) 7
    (tcAll E fun i hi q hq => hok q (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, hq⟩)) h

/-! ## The atoms are the statements' -/

theorem hO_ok : OkO 28 hO = true := by decide +kernel

/-- The statements' products: their variables and the numbers of their atoms. -/
def pvT : List (Nat × Nat) := [(6, 7), (8, 8), (11, 9), (12, 10), (13, 11), (14, 12), (15, 13), (16, 14), (17, 15), (18, 16), (19, 17), (20, 18), (21, 19), (22, 20), (29, 21), (32, 22), (33, 23), (35, 24), (36, 25), (38, 26), (40, 27), (41, 28), (44, 29), (46, 30), (54, 31), (56, 32), (57, 33), (59, 34), (61, 35), (62, 36), (65, 37), (67, 38), (70, 39), (72, 40), (73, 41), (78, 42), (80, 43), (81, 44), (82, 45), (84, 46), (87, 47), (89, 48), (90, 49), (91, 50), (92, 51), (93, 52), (96, 53), (97, 54), (99, 55), (101, 56), (104, 57), (106, 58), (109, 59), (110, 60), (111, 61), (112, 62)]

/-- The atom of lane `k` of the product of variable `d`. -/
def atmT (d k : Nat) : Nat := 4 * ((pvT.find? fun q => q.1 == d).map (·.2)).getD 0 + k

/-- The atoms of value zero: the bias's. -/
def zAt (a : Nat) : Bool := a == 24 || a == 25 || a == 26

theorem chk_ok : chkL atmT zAt hO P521Tree8.tailProg.1 = true := by decide +kernel

theorem canon_ok : (List.range 4).all (fun k => canon zAt (hS8.getD k []) ==
    canon zAt (srunL atmT P521Tree8.tailProg.1 P521Tree8.tailProg.2 k)) = true := by
  decide +kernel

/-- The code's result is the statements', from the atoms of the inputs. -/
theorem fin_eq {x : Nat → Fin p} (hZ : ∀ a, zAt a = true → x a = 0)
    (hO' : ∀ q ∈ hO, x q.1 = evF x q.2.1 * evF x q.2.2) :
    ∀ k < 4, evF x (hS8.getD k []) =
      P384Tree.run (fun v k => x (4 * v + k)) P521Tree8.tailProg.1 P521Tree8.tailProg.2 k := fun k hk => by
  have h := List.all_eq_true.1 canon_ok k (List.mem_range.2 hk)
  rw [beq_iff_eq] at h
  rw [evF_eq_of_canon hZ h, srunL_ok hZ hO' P521Tree8.tailProg.1 chk_ok _ k hk]

end VG.Proof.Fe48.X86_64.P521Tail
