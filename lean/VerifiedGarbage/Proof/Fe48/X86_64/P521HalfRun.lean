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

The code of a half's tree, in three parts between lookups (`P521Half.stepsH0` to `stepsH2`), runs its checked parts one
after the other (`run0` to `run2`), and the atoms of the parts' products are the statements' products (`fin_eq`): the
elements it ends with are the statements' result, from the leaves' atoms. Partly generated.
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
    (h : TI E s hK2 hS2 t) : WP isa (seqCW (.block carA) mlH hL2) t (TI E s hE2 hT2) :=
  WP.mono (run_okW parL_H hX39 (by decide) prodsH' h_run2 h.2.1 h.2.2.1 h.2.2.2 fun _ _ => by
    rw [seqX_sym E (hL2.flatMap BlkW.blks) hS2 hI2 h_num2 (by rw [h_obl2]; exact hok), h_sym2])
    fun _ ⟨v, c, k, H⟩ => ⟨h.1.trans v, c, k, H⟩

theorem tc3 (E : Nat → Fin p) (hok : ∀ q ∈ hO3, E q.1 = evF E q.2.1 * evF E q.2.2) {s t : State}
    (h : TI E s hK3 hS3 t) : WP isa (seqCW (.block carA) mlH hL3) t (TI E s hK4 hS4) :=
  WP.mono (run_okW parL_H hX39 (by decide) prodsH' h_run3 h.2.1 h.2.2.1 h.2.2.2 fun _ _ => by
    rw [seqX_sym E (hL3.flatMap BlkW.blks) hS3 hI3 h_num3 (by rw [h_obl3]; exact hok), h_sym3])
    fun _ ⟨v, c, k, H⟩ => ⟨h.1.trans v, c, k, H⟩

theorem tc4 (E : Nat → Fin p) (hok : ∀ q ∈ hO4, E q.1 = evF E q.2.1 * evF E q.2.2) {s t : State}
    (h : TI E s hK4 hS4 t) : WP isa (seqCW (.block carA) mlH hL4) t (TI E s hE4 hT4) :=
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

theorem tc10 (E : Nat → Fin p) (hok : ∀ q ∈ hO10, E q.1 = evF E q.2.1 * evF E q.2.2) {s t : State}
    (h : TI E s hK10 hS10 t) : WP isa (seqCW (.block carA) mlH hL10) t (TI E s hK11 hS11) :=
  WP.mono (run_okW parL_H hX39 (by decide) prodsH' h_run10 h.2.1 h.2.2.1 h.2.2.2 fun _ _ => by
    rw [seqX_sym E (hL10.flatMap BlkW.blks) hS10 hI10 h_num10 (by rw [h_obl10]; exact hok), h_sym10])
    fun _ ⟨v, c, k, H⟩ => ⟨h.1.trans v, c, k, H⟩

theorem tc11 (E : Nat → Fin p) (hok : ∀ q ∈ hO11, E q.1 = evF E q.2.1 * evF E q.2.2) {s t : State}
    (h : TI E s hK11 hS11 t) : WP isa (seqCW (.block carA) mlH hL11) t (TI E s hK12 hS12) :=
  WP.mono (run_okW parL_H hX39 (by decide) prodsH' h_run11 h.2.1 h.2.2.1 h.2.2.2 fun _ _ => by
    rw [seqX_sym E (hL11.flatMap BlkW.blks) hS11 hI11 h_num11 (by rw [h_obl11]; exact hok), h_sym11])
    fun _ ⟨v, c, k, H⟩ => ⟨h.1.trans v, c, k, H⟩

def hOf (i : Nat) : List (Nat × List Tm × List Tm) := [hO0, hO1, hO2, hO3, hO4, hO5, hO6, hO7, hO8, hO9, hO10, hO11].getD i []

def hO : List (Nat × List Tm × List Tm) := (List.range 12).flatMap hOf

def hKf0 (i : Nat) : List EntS := [hK0, hK1, hK2, hE2].getD i []

def hSf0 (i : Nat) : List (List Tm) := [hS0, hS1, hS2, hT2].getD i []

def hLf0 (i : Nat) : List BlkW := [hL0, hL1, hL2].getD i []

theorem tcAll0 (E : Nat → Fin p) (hok : ∀ q ∈ hO, E q.1 = evF E q.2.1 * evF E q.2.2) {s : State} :
    ∀ i < 2 + 1, ∀ {t : State}, TI E s (hKf0 i) (hSf0 i) t →
      WP isa (seqCW (.block carA) mlH (hLf0 i)) t (TI E s (hKf0 (i + 1)) (hSf0 (i + 1)))
  | 0, _, _, h => tc0 E (fun q hq => hok q (List.mem_flatMap.2 ⟨0, List.mem_range.2 (by decide), hq⟩)) h
  | 1, _, _, h => tc1 E (fun q hq => hok q (List.mem_flatMap.2 ⟨1, List.mem_range.2 (by decide), hq⟩)) h
  | 2, _, _, h => tc2 E (fun q hq => hok q (List.mem_flatMap.2 ⟨2, List.mem_range.2 (by decide), hq⟩)) h
  | n + 3, hn, _, _ => absurd hn (by omega)

theorem h_eq0 : (P521Half.steps P521Half.CS P521Half.mulKLit P521Half.stepsH0).inlineAll =
    seqCW (.block carA) mlH ((List.range 3).flatMap hLf0) := by kernel_rfl

/-- Part 0 of the code, between lookups. -/
theorem run0 (E : Nat → Fin p) (hok : ∀ q ∈ hO, E q.1 = evF E q.2.1 * evF E q.2.2) {s t : State}
    (h : TI E s hK0 hS0 t) :
    WP isa (P521Half.steps P521Half.CS P521Half.mulKLit P521Half.stepsH0).inlineAll t (TI E s hE2 hT2) := by
  rw [h_eq0]
  exact chainW E s hKf0 hSf0 hLf0 (List.cons_ne_nil _ _) 2 (tcAll0 E hok) h

def hKf1 (i : Nat) : List EntS := [hK3, hK4, hE4].getD i []

def hSf1 (i : Nat) : List (List Tm) := [hS3, hS4, hT4].getD i []

def hLf1 (i : Nat) : List BlkW := [hL3, hL4].getD i []

theorem tcAll1 (E : Nat → Fin p) (hok : ∀ q ∈ hO, E q.1 = evF E q.2.1 * evF E q.2.2) {s : State} :
    ∀ i < 1 + 1, ∀ {t : State}, TI E s (hKf1 i) (hSf1 i) t →
      WP isa (seqCW (.block carA) mlH (hLf1 i)) t (TI E s (hKf1 (i + 1)) (hSf1 (i + 1)))
  | 0, _, _, h => tc3 E (fun q hq => hok q (List.mem_flatMap.2 ⟨3, List.mem_range.2 (by decide), hq⟩)) h
  | 1, _, _, h => tc4 E (fun q hq => hok q (List.mem_flatMap.2 ⟨4, List.mem_range.2 (by decide), hq⟩)) h
  | n + 2, hn, _, _ => absurd hn (by omega)

theorem h_eq1 : (P521Half.steps P521Half.CS P521Half.mulKLit P521Half.stepsH1).inlineAll =
    seqCW (.block carA) mlH ((List.range 2).flatMap hLf1) := by kernel_rfl

/-- Part 1 of the code, between lookups. -/
theorem run1 (E : Nat → Fin p) (hok : ∀ q ∈ hO, E q.1 = evF E q.2.1 * evF E q.2.2) {s t : State}
    (h : TI E s hK3 hS3 t) :
    WP isa (P521Half.steps P521Half.CS P521Half.mulKLit P521Half.stepsH1).inlineAll t (TI E s hE4 hT4) := by
  rw [h_eq1]
  exact chainW E s hKf1 hSf1 hLf1 (List.cons_ne_nil _ _) 1 (tcAll1 E hok) h

def hKf2 (i : Nat) : List EntS := [hK5, hK6, hK7, hK8, hK9, hK10, hK11, hK12].getD i []

def hSf2 (i : Nat) : List (List Tm) := [hS5, hS6, hS7, hS8, hS9, hS10, hS11, hS12].getD i []

def hLf2 (i : Nat) : List BlkW := [hL5, hL6, hL7, hL8, hL9, hL10, hL11].getD i []

theorem tcAll2 (E : Nat → Fin p) (hok : ∀ q ∈ hO, E q.1 = evF E q.2.1 * evF E q.2.2) {s : State} :
    ∀ i < 6 + 1, ∀ {t : State}, TI E s (hKf2 i) (hSf2 i) t →
      WP isa (seqCW (.block carA) mlH (hLf2 i)) t (TI E s (hKf2 (i + 1)) (hSf2 (i + 1)))
  | 0, _, _, h => tc5 E (fun q hq => hok q (List.mem_flatMap.2 ⟨5, List.mem_range.2 (by decide), hq⟩)) h
  | 1, _, _, h => tc6 E (fun q hq => hok q (List.mem_flatMap.2 ⟨6, List.mem_range.2 (by decide), hq⟩)) h
  | 2, _, _, h => tc7 E (fun q hq => hok q (List.mem_flatMap.2 ⟨7, List.mem_range.2 (by decide), hq⟩)) h
  | 3, _, _, h => tc8 E (fun q hq => hok q (List.mem_flatMap.2 ⟨8, List.mem_range.2 (by decide), hq⟩)) h
  | 4, _, _, h => tc9 E (fun q hq => hok q (List.mem_flatMap.2 ⟨9, List.mem_range.2 (by decide), hq⟩)) h
  | 5, _, _, h => tc10 E (fun q hq => hok q (List.mem_flatMap.2 ⟨10, List.mem_range.2 (by decide), hq⟩)) h
  | 6, _, _, h => tc11 E (fun q hq => hok q (List.mem_flatMap.2 ⟨11, List.mem_range.2 (by decide), hq⟩)) h
  | n + 7, hn, _, _ => absurd hn (by omega)

theorem h_eq2 : (P521Half.steps P521Half.CS P521Half.mulKLit P521Half.stepsH2).inlineAll =
    seqCW (.block carA) mlH ((List.range 7).flatMap hLf2) := by kernel_rfl

/-- Part 2 of the code, between lookups. -/
theorem run2 (E : Nat → Fin p) (hok : ∀ q ∈ hO, E q.1 = evF E q.2.1 * evF E q.2.2) {s t : State}
    (h : TI E s hK5 hS5 t) :
    WP isa (P521Half.steps P521Half.CS P521Half.mulKLit P521Half.stepsH2).inlineAll t (TI E s hK12 hS12) := by
  rw [h_eq2]
  exact chainW E s hKf2 hSf2 hLf2 (List.cons_ne_nil _ _) 6 (tcAll2 E hok) h

/-! ## The atoms are the statements' -/

theorem hO_ok : OkO 92 hO = true := by decide +kernel

/-- The statements' products: their variables and the numbers of their atoms. -/
def pvH : List (Nat × Nat) := [(24, 23), (26, 24), (27, 25), (28, 26), (31, 27), (33, 28), (34, 29), (37, 30), (39, 31), (41, 32), (43, 33), (45, 34), (47, 35), (48, 36), (51, 37), (53, 38), (56, 39), (58, 40), (59, 41), (62, 42), (64, 43), (67, 44), (69, 45), (70, 46), (71, 47), (74, 48), (76, 49), (77, 50), (80, 51), (82, 52), (84, 53), (86, 54), (88, 55), (89, 56), (92, 57), (94, 58), (96, 59), (98, 60), (101, 61), (102, 62), (103, 63), (104, 64), (105, 65), (106, 66), (107, 67), (108, 68), (109, 69), (110, 70), (111, 71), (112, 72), (113, 73), (116, 74), (118, 75), (120, 76), (121, 77), (124, 78), (126, 79), (127, 80), (130, 81), (132, 82), (134, 83), (136, 84), (138, 85), (140, 86), (141, 87), (144, 88), (146, 89), (149, 90), (151, 91), (152, 92), (155, 93), (157, 94), (161, 95), (162, 96), (164, 97), (166, 98), (169, 99), (171, 100), (173, 101), (175, 102), (178, 103), (179, 104), (181, 105), (183, 106), (186, 107), (188, 108), (191, 109), (193, 110), (195, 111)]

/-- Where the results' lanes are among the elements the code ends with. -/
def resI : List Nat := [8, 9, 10, 11, 4, 5, 6, 7, 0, 1, 2, 3]

/-- The atom of lane `k` of the product of variable `d`. -/
def atmH (d k : Nat) : Nat := 4 * ((pvH.find? fun q => q.1 == d).map (·.2)).getD 0 + k

/-- The atoms of value zero: the bias's. -/
def zAt (a : Nat) : Bool := a == 88 || a == 89 || a == 90

theorem chk_ok : chkL atmH zAt hO P521Tree8.halfProg.1 = true := by decide +kernel

/-- The statements' results: `x`, `n` and the scale. -/
def resV : List Nat := [P521Tree8.halfProg.2.1.x, P521Tree8.halfProg.2.1.n, P521Tree8.halfProg.2.2]

theorem canon_ok : (List.range 12).all (fun i => canon zAt (hS12.getD (resI.getD i 0) []) ==
    canon zAt (srunL atmH P521Tree8.halfProg.1 (resV.getD (i / 4) 0) (i % 4))) = true := by
  decide +kernel

/-- The code's results are the statements', from the atoms of the leaves. -/
theorem fin_eq {x : Nat → Fin p} (hZ : ∀ a, zAt a = true → x a = 0)
    (hO' : ∀ q ∈ hO, x q.1 = evF x q.2.1 * evF x q.2.2) :
    ∀ i < 12, evF x (hS12.getD (resI.getD i 0) []) =
      P384Tree.run (fun v k => x (4 * v + k)) P521Tree8.halfProg.1 (resV.getD (i / 4) 0) (i % 4) := fun i hi => by
  have h := List.all_eq_true.1 canon_ok i (List.mem_range.2 hi)
  rw [beq_iff_eq] at h
  rw [evF_eq_of_canon hZ h, srunL_ok hZ hO' P521Tree8.halfProg.1 chk_ok _ (i % 4) (by omega)]

end VG.Proof.Fe48.X86_64.P521Half
