module

public import VerifiedGarbage.Proof.Fe48.X86_64.P521TreeData
public import VerifiedGarbage.Proof.Fe48.X86_64.P521TreeLink
public import VerifiedGarbage.Impl.Fe48.X86_64.P521Tree
public import VerifiedGarbage.Proof.Fe48.X86_64.FldEnv
public import VerifiedGarbage.Proof.Framework.X86_64.CallInlineN
import VerifiedGarbage.Proof.Fe48.X86_64.P521TreeW0
import VerifiedGarbage.Proof.Fe48.X86_64.P521TreeW1
import VerifiedGarbage.Proof.Fe48.X86_64.P521TreeW2
import VerifiedGarbage.Proof.Framework.KernelRfl
import all Init.Data.Nat.Bitwise.Basic

-- separate module: the kernel checks of the products' atoms, which take seconds, apart from the comb's proof that uses them

/-!
# The P-521 comb of four lanes: its code computes its statements

The code of the trees (`stepsA`, then `stepsB` after the late leaves' selection) runs its checked parts one after the
other (`runA`, `runB`), and the atoms of the parts' products are the statements' products (`fin_eq`): the elements it
ends with are the statements' result, from the leaves' atoms. Partly generated.
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.P521Tree

open VG VG.X86_64
open VG.Proof.P256.X86_64.Ifma
open VG.Proof.Fe48.X86_64 VG.Proof.Fe48.X86_64.P521W
open VG.Impl.Fe48.X86_64.P521K VG.Impl.Fe48.X86_64 VG.Impl.Fe48.X86_64.P521C6 VG.Impl.Fe48.X86_64.P521Tree
open VG.Spec.P521 (p)

/-! ## The working space of 24 KiB -/

theorem ctx_winLe {P : Par} {w : Nat} (hw : P.win ≤ w) {s : State} (h : Ctx { P with win := w } s) : Ctx P s :=
  ⟨fun d hd => h.win d (by dsimp only; omega), by have := h.small; dsimp only at this; omega, h.rd, h.sep, h.crd,
    h.csep, h.cst, h.cb⟩

theorem prodsW_win {P : Par} {m n yb : Nat} {U : Nat → Nat} {Ya Yb Yc Yo : Int} [NeZero m] {zs : List (Nat × Nat)}
    {car : Prog isa} {ml : Bool → Bool → Prog isa} (h : ProdsW P m n yb U Ya Yb Yc Yo zs car ml) {w : Nat}
    (hw : P.win ≤ w) : ProdsW { P with win := w } m n yb U Ya Yb Yc Yo zs car ml :=
  ⟨h.cst, fun {_} hc {_ _} hA hH => WP.mono (h.car_ok (ctx_winLe hw hc) hA hH) fun _ ⟨v, H⟩ => ⟨⟨v.eq, v.mem⟩, H⟩,
    fun ca cb {_} hc {_ _} hA hH => WP.mono (h.mul_ok ca cb (ctx_winLe hw hc) hA hH) fun _ ⟨v, H⟩ => ⟨⟨v.eq, v.mem⟩, H⟩⟩

theorem parTr_sub : SubZ zTr zK := by decide

theorem prodsTr : ProdsW parTr p 11 11 UW Ya Yb Yc Yo zK (.block carA) mlW := prodsW_win (prodsW parTr_sub) (by decide)

theorem parL_Tr : ParL parTr := ⟨by decide +kernel, rfl, fun _ _ => rfl⟩

/-! ## The parts, one after the other -/

theorem seqCW_app (car : Prog isa) (ml : Bool → Bool → Prog isa) : ∀ (a b : List BlkW) {s : State} {Q : State → Prop}, a ≠ [] →
    WP isa (seqCW car ml a) s (fun t => WP isa (seqCW car ml b) t Q) → WP isa (seqCW car ml (a ++ b)) s Q
  | [], _, _, _, h, _ => absurd rfl h
  | [_], [], _, _, _, h => WP.mono h fun _ h => WP.block_nil_iff.1 h
  | [_], _ :: _, _, _, _, h => WP.seq_iff.2 h
  | _ :: y :: a, b, _, _, _, h =>
    WP.seq_iff.2 (WP.mono (WP.seq_iff.1 h) fun _ h => seqCW_app car ml (y :: a) b (List.cons_ne_nil _ _) h)

/-- The code after its first parts, from `s`: the elements `K` hold the combinations `S` of the atoms `E`. -/
def TI (E : Nat → Fin p) (s : State) (K : List EntS) (S : List (List Tm)) (t : State) : Prop :=
  VsL parTr s t ∧ Ctx parTr t ∧ KOk kFix t ∧ HoldsW UW 0 11 t K fun i => evF E (S.getD i [])

theorem chainW (E : Nat → Fin p) (s : State) (K : Nat → List EntS) (S : Nat → List (List Tm)) (L : Nat → List BlkW)
    (h0 : L 0 ≠ []) (n : Nat)
    (hc : ∀ i < n + 1, ∀ {t : State}, TI E s (K i) (S i) t →
      WP isa (seqCW (.block carA) mlW (L i)) t (TI E s (K (i + 1)) (S (i + 1))))
    {t : State} (ht : TI E s (K 0) (S 0) t) :
    WP isa (seqCW (.block carA) mlW ((List.range (n + 1)).flatMap L)) t (TI E s (K (n + 1)) (S (n + 1))) := by
  induction n with
  | zero =>
    rw [List.range_one, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact hc 0 (Nat.zero_lt_one) ht
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have ne : (List.range (n + 1)).flatMap L ≠ [] := fun e =>
      h0 (List.flatMap_eq_nil_iff.1 e 0 (List.mem_range.2 (Nat.succ_pos n)))
    exact seqCW_app _ _ _ _ ne (WP.mono (ih fun i hi => hc i (by omega)) fun _ h => hc (n + 1) (by omega) h)

theorem tc_A0 (E : Nat → Fin p) (hok : ∀ q ∈ trOA0, E q.1 = evF E q.2.1 * evF E q.2.2) {s t : State}
    (h : TI E s trKA0 trSA0 t) : WP isa (seqCW (.block carA) mlW trLA0) t (TI E s trKA1 trSA1) :=
  WP.mono (run_okW parL_Tr hX39 (by decide) prodsTr tr_runA0 h.2.1 h.2.2.1 h.2.2.2 fun _ _ => by
    rw [seqX_sym E (trLA0.flatMap BlkW.blks) trSA0 trIA0 tr_numA0 (by rw [tr_oblA0]; exact hok), tr_symA0])
    fun _ ⟨v, c, k, H⟩ => ⟨h.1.trans v, c, k, H⟩

theorem tc_A1 (E : Nat → Fin p) (hok : ∀ q ∈ trOA1, E q.1 = evF E q.2.1 * evF E q.2.2) {s t : State}
    (h : TI E s trKA1 trSA1 t) : WP isa (seqCW (.block carA) mlW trLA1) t (TI E s trKA2 trSA2) :=
  WP.mono (run_okW parL_Tr hX39 (by decide) prodsTr tr_runA1 h.2.1 h.2.2.1 h.2.2.2 fun _ _ => by
    rw [seqX_sym E (trLA1.flatMap BlkW.blks) trSA1 trIA1 tr_numA1 (by rw [tr_oblA1]; exact hok), tr_symA1])
    fun _ ⟨v, c, k, H⟩ => ⟨h.1.trans v, c, k, H⟩

theorem tc_A2 (E : Nat → Fin p) (hok : ∀ q ∈ trOA2, E q.1 = evF E q.2.1 * evF E q.2.2) {s t : State}
    (h : TI E s trKA2 trSA2 t) : WP isa (seqCW (.block carA) mlW trLA2) t (TI E s trKA3 trSA3) :=
  WP.mono (run_okW parL_Tr hX39 (by decide) prodsTr tr_runA2 h.2.1 h.2.2.1 h.2.2.2 fun _ _ => by
    rw [seqX_sym E (trLA2.flatMap BlkW.blks) trSA2 trIA2 tr_numA2 (by rw [tr_oblA2]; exact hok), tr_symA2])
    fun _ ⟨v, c, k, H⟩ => ⟨h.1.trans v, c, k, H⟩

theorem tc_A3 (E : Nat → Fin p) (hok : ∀ q ∈ trOA3, E q.1 = evF E q.2.1 * evF E q.2.2) {s t : State}
    (h : TI E s trKA3 trSA3 t) : WP isa (seqCW (.block carA) mlW trLA3) t (TI E s trKA4 trSA4) :=
  WP.mono (run_okW parL_Tr hX39 (by decide) prodsTr tr_runA3 h.2.1 h.2.2.1 h.2.2.2 fun _ _ => by
    rw [seqX_sym E (trLA3.flatMap BlkW.blks) trSA3 trIA3 tr_numA3 (by rw [tr_oblA3]; exact hok), tr_symA3])
    fun _ ⟨v, c, k, H⟩ => ⟨h.1.trans v, c, k, H⟩

theorem tc_A4 (E : Nat → Fin p) (hok : ∀ q ∈ trOA4, E q.1 = evF E q.2.1 * evF E q.2.2) {s t : State}
    (h : TI E s trKA4 trSA4 t) : WP isa (seqCW (.block carA) mlW trLA4) t (TI E s trKA5 trSA5) :=
  WP.mono (run_okW parL_Tr hX39 (by decide) prodsTr tr_runA4 h.2.1 h.2.2.1 h.2.2.2 fun _ _ => by
    rw [seqX_sym E (trLA4.flatMap BlkW.blks) trSA4 trIA4 tr_numA4 (by rw [tr_oblA4]; exact hok), tr_symA4])
    fun _ ⟨v, c, k, H⟩ => ⟨h.1.trans v, c, k, H⟩

theorem tc_A5 (E : Nat → Fin p) (hok : ∀ q ∈ trOA5, E q.1 = evF E q.2.1 * evF E q.2.2) {s t : State}
    (h : TI E s trKA5 trSA5 t) : WP isa (seqCW (.block carA) mlW trLA5) t (TI E s trKA6 trSA6) :=
  WP.mono (run_okW parL_Tr hX39 (by decide) prodsTr tr_runA5 h.2.1 h.2.2.1 h.2.2.2 fun _ _ => by
    rw [seqX_sym E (trLA5.flatMap BlkW.blks) trSA5 trIA5 tr_numA5 (by rw [tr_oblA5]; exact hok), tr_symA5])
    fun _ ⟨v, c, k, H⟩ => ⟨h.1.trans v, c, k, H⟩

theorem tc_A6 (E : Nat → Fin p) (hok : ∀ q ∈ trOA6, E q.1 = evF E q.2.1 * evF E q.2.2) {s t : State}
    (h : TI E s trKA6 trSA6 t) : WP isa (seqCW (.block carA) mlW trLA6) t (TI E s trKA7 trSA7) :=
  WP.mono (run_okW parL_Tr hX39 (by decide) prodsTr tr_runA6 h.2.1 h.2.2.1 h.2.2.2 fun _ _ => by
    rw [seqX_sym E (trLA6.flatMap BlkW.blks) trSA6 trIA6 tr_numA6 (by rw [tr_oblA6]; exact hok), tr_symA6])
    fun _ ⟨v, c, k, H⟩ => ⟨h.1.trans v, c, k, H⟩

theorem tc_A7 (E : Nat → Fin p) (hok : ∀ q ∈ trOA7, E q.1 = evF E q.2.1 * evF E q.2.2) {s t : State}
    (h : TI E s trKA7 trSA7 t) : WP isa (seqCW (.block carA) mlW trLA7) t (TI E s trKA8 trSA8) :=
  WP.mono (run_okW parL_Tr hX39 (by decide) prodsTr tr_runA7 h.2.1 h.2.2.1 h.2.2.2 fun _ _ => by
    rw [seqX_sym E (trLA7.flatMap BlkW.blks) trSA7 trIA7 tr_numA7 (by rw [tr_oblA7]; exact hok), tr_symA7])
    fun _ ⟨v, c, k, H⟩ => ⟨h.1.trans v, c, k, H⟩

theorem tc_A8 (E : Nat → Fin p) (hok : ∀ q ∈ trOA8, E q.1 = evF E q.2.1 * evF E q.2.2) {s t : State}
    (h : TI E s trKA8 trSA8 t) : WP isa (seqCW (.block carA) mlW trLA8) t (TI E s trKA9 trSA9) :=
  WP.mono (run_okW parL_Tr hX39 (by decide) prodsTr tr_runA8 h.2.1 h.2.2.1 h.2.2.2 fun _ _ => by
    rw [seqX_sym E (trLA8.flatMap BlkW.blks) trSA8 trIA8 tr_numA8 (by rw [tr_oblA8]; exact hok), tr_symA8])
    fun _ ⟨v, c, k, H⟩ => ⟨h.1.trans v, c, k, H⟩

theorem tc_A9 (E : Nat → Fin p) (hok : ∀ q ∈ trOA9, E q.1 = evF E q.2.1 * evF E q.2.2) {s t : State}
    (h : TI E s trKA9 trSA9 t) : WP isa (seqCW (.block carA) mlW trLA9) t (TI E s trKAe trSAe) :=
  WP.mono (run_okW parL_Tr hX39 (by decide) prodsTr tr_runA9 h.2.1 h.2.2.1 h.2.2.2 fun _ _ => by
    rw [seqX_sym E (trLA9.flatMap BlkW.blks) trSA9 trIA9 tr_numA9 (by rw [tr_oblA9]; exact hok), tr_symA9])
    fun _ ⟨v, c, k, H⟩ => ⟨h.1.trans v, c, k, H⟩

def trKAf (i : Nat) : List EntS := [trKA0, trKA1, trKA2, trKA3, trKA4, trKA5, trKA6, trKA7, trKA8, trKA9, trKAe].getD i []

def trSAf (i : Nat) : List (List Tm) := [trSA0, trSA1, trSA2, trSA3, trSA4, trSA5, trSA6, trSA7, trSA8, trSA9, trSAe].getD i []

def trLAf (i : Nat) : List BlkW := [trLA0, trLA1, trLA2, trLA3, trLA4, trLA5, trLA6, trLA7, trLA8, trLA9].getD i []

def trOAf (i : Nat) : List (Nat × List Tm × List Tm) := [trOA0, trOA1, trOA2, trOA3, trOA4, trOA5, trOA6, trOA7, trOA8, trOA9].getD i []

def trOA : List (Nat × List Tm × List Tm) := (List.range 10).flatMap trOAf

theorem tcA (E : Nat → Fin p) (hok : ∀ i < 10, ∀ q ∈ trOAf i, E q.1 = evF E q.2.1 * evF E q.2.2) {s : State} :
    ∀ i < 9 + 1, ∀ {t : State}, TI E s (trKAf i) (trSAf i) t →
      WP isa (seqCW (.block carA) mlW (trLAf i)) t (TI E s (trKAf (i + 1)) (trSAf (i + 1)))
  | 0, _, _, h => tc_A0 E (hok 0 (by decide)) h
  | 1, _, _, h => tc_A1 E (hok 1 (by decide)) h
  | 2, _, _, h => tc_A2 E (hok 2 (by decide)) h
  | 3, _, _, h => tc_A3 E (hok 3 (by decide)) h
  | 4, _, _, h => tc_A4 E (hok 4 (by decide)) h
  | 5, _, _, h => tc_A5 E (hok 5 (by decide)) h
  | 6, _, _, h => tc_A6 E (hok 6 (by decide)) h
  | 7, _, _, h => tc_A7 E (hok 7 (by decide)) h
  | 8, _, _, h => tc_A8 E (hok 8 (by decide)) h
  | 9, _, _, h => tc_A9 E (hok 9 (by decide)) h
  | n + 10, hn, _, _ => absurd hn (by omega)

theorem trA_eq : (steps stepsA).inlineAll = seqCW (.block carA) mlW ((List.range 10).flatMap trLAf) := by kernel_rfl

theorem runA (E : Nat → Fin p) (hok : ∀ q ∈ trOA, E q.1 = evF E q.2.1 * evF E q.2.2) {s t : State}
    (h : TI E s trKA0 trSA0 t) : WP isa (steps stepsA).inlineAll t (TI E s trKAe trSAe) := by
  rw [trA_eq]
  exact chainW E s trKAf trSAf trLAf (List.cons_ne_nil _ _) 9
    (tcA E fun i hi q hq => hok q (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, hq⟩)) h

theorem tc_B0 (E : Nat → Fin p) (hok : ∀ q ∈ trOB0, E q.1 = evF E q.2.1 * evF E q.2.2) {s t : State}
    (h : TI E s trKB0 trSB0 t) : WP isa (seqCW (.block carA) mlW trLB0) t (TI E s trKB1 trSB1) :=
  WP.mono (run_okW parL_Tr hX39 (by decide) prodsTr tr_runB0 h.2.1 h.2.2.1 h.2.2.2 fun _ _ => by
    rw [seqX_sym E (trLB0.flatMap BlkW.blks) trSB0 trIB0 tr_numB0 (by rw [tr_oblB0]; exact hok), tr_symB0])
    fun _ ⟨v, c, k, H⟩ => ⟨h.1.trans v, c, k, H⟩

theorem tc_B1 (E : Nat → Fin p) (hok : ∀ q ∈ trOB1, E q.1 = evF E q.2.1 * evF E q.2.2) {s t : State}
    (h : TI E s trKB1 trSB1 t) : WP isa (seqCW (.block carA) mlW trLB1) t (TI E s trKB2 trSB2) :=
  WP.mono (run_okW parL_Tr hX39 (by decide) prodsTr tr_runB1 h.2.1 h.2.2.1 h.2.2.2 fun _ _ => by
    rw [seqX_sym E (trLB1.flatMap BlkW.blks) trSB1 trIB1 tr_numB1 (by rw [tr_oblB1]; exact hok), tr_symB1])
    fun _ ⟨v, c, k, H⟩ => ⟨h.1.trans v, c, k, H⟩

theorem tc_B2 (E : Nat → Fin p) (hok : ∀ q ∈ trOB2, E q.1 = evF E q.2.1 * evF E q.2.2) {s t : State}
    (h : TI E s trKB2 trSB2 t) : WP isa (seqCW (.block carA) mlW trLB2) t (TI E s trKB3 trSB3) :=
  WP.mono (run_okW parL_Tr hX39 (by decide) prodsTr tr_runB2 h.2.1 h.2.2.1 h.2.2.2 fun _ _ => by
    rw [seqX_sym E (trLB2.flatMap BlkW.blks) trSB2 trIB2 tr_numB2 (by rw [tr_oblB2]; exact hok), tr_symB2])
    fun _ ⟨v, c, k, H⟩ => ⟨h.1.trans v, c, k, H⟩

theorem tc_B3 (E : Nat → Fin p) (hok : ∀ q ∈ trOB3, E q.1 = evF E q.2.1 * evF E q.2.2) {s t : State}
    (h : TI E s trKB3 trSB3 t) : WP isa (seqCW (.block carA) mlW trLB3) t (TI E s trKB4 trSB4) :=
  WP.mono (run_okW parL_Tr hX39 (by decide) prodsTr tr_runB3 h.2.1 h.2.2.1 h.2.2.2 fun _ _ => by
    rw [seqX_sym E (trLB3.flatMap BlkW.blks) trSB3 trIB3 tr_numB3 (by rw [tr_oblB3]; exact hok), tr_symB3])
    fun _ ⟨v, c, k, H⟩ => ⟨h.1.trans v, c, k, H⟩

theorem tc_B4 (E : Nat → Fin p) (hok : ∀ q ∈ trOB4, E q.1 = evF E q.2.1 * evF E q.2.2) {s t : State}
    (h : TI E s trKB4 trSB4 t) : WP isa (seqCW (.block carA) mlW trLB4) t (TI E s trKB5 trSB5) :=
  WP.mono (run_okW parL_Tr hX39 (by decide) prodsTr tr_runB4 h.2.1 h.2.2.1 h.2.2.2 fun _ _ => by
    rw [seqX_sym E (trLB4.flatMap BlkW.blks) trSB4 trIB4 tr_numB4 (by rw [tr_oblB4]; exact hok), tr_symB4])
    fun _ ⟨v, c, k, H⟩ => ⟨h.1.trans v, c, k, H⟩

theorem tc_B5 (E : Nat → Fin p) (hok : ∀ q ∈ trOB5, E q.1 = evF E q.2.1 * evF E q.2.2) {s t : State}
    (h : TI E s trKB5 trSB5 t) : WP isa (seqCW (.block carA) mlW trLB5) t (TI E s trKB6 trSB6) :=
  WP.mono (run_okW parL_Tr hX39 (by decide) prodsTr tr_runB5 h.2.1 h.2.2.1 h.2.2.2 fun _ _ => by
    rw [seqX_sym E (trLB5.flatMap BlkW.blks) trSB5 trIB5 tr_numB5 (by rw [tr_oblB5]; exact hok), tr_symB5])
    fun _ ⟨v, c, k, H⟩ => ⟨h.1.trans v, c, k, H⟩

theorem tc_B6 (E : Nat → Fin p) (hok : ∀ q ∈ trOB6, E q.1 = evF E q.2.1 * evF E q.2.2) {s t : State}
    (h : TI E s trKB6 trSB6 t) : WP isa (seqCW (.block carA) mlW trLB6) t (TI E s trKB7 trSB7) :=
  WP.mono (run_okW parL_Tr hX39 (by decide) prodsTr tr_runB6 h.2.1 h.2.2.1 h.2.2.2 fun _ _ => by
    rw [seqX_sym E (trLB6.flatMap BlkW.blks) trSB6 trIB6 tr_numB6 (by rw [tr_oblB6]; exact hok), tr_symB6])
    fun _ ⟨v, c, k, H⟩ => ⟨h.1.trans v, c, k, H⟩

theorem tc_B7 (E : Nat → Fin p) (hok : ∀ q ∈ trOB7, E q.1 = evF E q.2.1 * evF E q.2.2) {s t : State}
    (h : TI E s trKB7 trSB7 t) : WP isa (seqCW (.block carA) mlW trLB7) t (TI E s trKB8 trSB8) :=
  WP.mono (run_okW parL_Tr hX39 (by decide) prodsTr tr_runB7 h.2.1 h.2.2.1 h.2.2.2 fun _ _ => by
    rw [seqX_sym E (trLB7.flatMap BlkW.blks) trSB7 trIB7 tr_numB7 (by rw [tr_oblB7]; exact hok), tr_symB7])
    fun _ ⟨v, c, k, H⟩ => ⟨h.1.trans v, c, k, H⟩

theorem tc_B8 (E : Nat → Fin p) (hok : ∀ q ∈ trOB8, E q.1 = evF E q.2.1 * evF E q.2.2) {s t : State}
    (h : TI E s trKB8 trSB8 t) : WP isa (seqCW (.block carA) mlW trLB8) t (TI E s trKB9 trSB9) :=
  WP.mono (run_okW parL_Tr hX39 (by decide) prodsTr tr_runB8 h.2.1 h.2.2.1 h.2.2.2 fun _ _ => by
    rw [seqX_sym E (trLB8.flatMap BlkW.blks) trSB8 trIB8 tr_numB8 (by rw [tr_oblB8]; exact hok), tr_symB8])
    fun _ ⟨v, c, k, H⟩ => ⟨h.1.trans v, c, k, H⟩

theorem tc_B9 (E : Nat → Fin p) (hok : ∀ q ∈ trOB9, E q.1 = evF E q.2.1 * evF E q.2.2) {s t : State}
    (h : TI E s trKB9 trSB9 t) : WP isa (seqCW (.block carA) mlW trLB9) t (TI E s trKB10 trSB10) :=
  WP.mono (run_okW parL_Tr hX39 (by decide) prodsTr tr_runB9 h.2.1 h.2.2.1 h.2.2.2 fun _ _ => by
    rw [seqX_sym E (trLB9.flatMap BlkW.blks) trSB9 trIB9 tr_numB9 (by rw [tr_oblB9]; exact hok), tr_symB9])
    fun _ ⟨v, c, k, H⟩ => ⟨h.1.trans v, c, k, H⟩

theorem tc_B10 (E : Nat → Fin p) (hok : ∀ q ∈ trOB10, E q.1 = evF E q.2.1 * evF E q.2.2) {s t : State}
    (h : TI E s trKB10 trSB10 t) : WP isa (seqCW (.block carA) mlW trLB10) t (TI E s trKB11 trSB11) :=
  WP.mono (run_okW parL_Tr hX39 (by decide) prodsTr tr_runB10 h.2.1 h.2.2.1 h.2.2.2 fun _ _ => by
    rw [seqX_sym E (trLB10.flatMap BlkW.blks) trSB10 trIB10 tr_numB10 (by rw [tr_oblB10]; exact hok), tr_symB10])
    fun _ ⟨v, c, k, H⟩ => ⟨h.1.trans v, c, k, H⟩

theorem tc_B11 (E : Nat → Fin p) (hok : ∀ q ∈ trOB11, E q.1 = evF E q.2.1 * evF E q.2.2) {s t : State}
    (h : TI E s trKB11 trSB11 t) : WP isa (seqCW (.block carA) mlW trLB11) t (TI E s trKB12 trSB12) :=
  WP.mono (run_okW parL_Tr hX39 (by decide) prodsTr tr_runB11 h.2.1 h.2.2.1 h.2.2.2 fun _ _ => by
    rw [seqX_sym E (trLB11.flatMap BlkW.blks) trSB11 trIB11 tr_numB11 (by rw [tr_oblB11]; exact hok), tr_symB11])
    fun _ ⟨v, c, k, H⟩ => ⟨h.1.trans v, c, k, H⟩

theorem tc_B12 (E : Nat → Fin p) (hok : ∀ q ∈ trOB12, E q.1 = evF E q.2.1 * evF E q.2.2) {s t : State}
    (h : TI E s trKB12 trSB12 t) : WP isa (seqCW (.block carA) mlW trLB12) t (TI E s trKB13 trSB13) :=
  WP.mono (run_okW parL_Tr hX39 (by decide) prodsTr tr_runB12 h.2.1 h.2.2.1 h.2.2.2 fun _ _ => by
    rw [seqX_sym E (trLB12.flatMap BlkW.blks) trSB12 trIB12 tr_numB12 (by rw [tr_oblB12]; exact hok), tr_symB12])
    fun _ ⟨v, c, k, H⟩ => ⟨h.1.trans v, c, k, H⟩

theorem tc_B13 (E : Nat → Fin p) (hok : ∀ q ∈ trOB13, E q.1 = evF E q.2.1 * evF E q.2.2) {s t : State}
    (h : TI E s trKB13 trSB13 t) : WP isa (seqCW (.block carA) mlW trLB13) t (TI E s trKB14 trSB14) :=
  WP.mono (run_okW parL_Tr hX39 (by decide) prodsTr tr_runB13 h.2.1 h.2.2.1 h.2.2.2 fun _ _ => by
    rw [seqX_sym E (trLB13.flatMap BlkW.blks) trSB13 trIB13 tr_numB13 (by rw [tr_oblB13]; exact hok), tr_symB13])
    fun _ ⟨v, c, k, H⟩ => ⟨h.1.trans v, c, k, H⟩

theorem tc_B14 (E : Nat → Fin p) (hok : ∀ q ∈ trOB14, E q.1 = evF E q.2.1 * evF E q.2.2) {s t : State}
    (h : TI E s trKB14 trSB14 t) : WP isa (seqCW (.block carA) mlW trLB14) t (TI E s trKB15 trSB15) :=
  WP.mono (run_okW parL_Tr hX39 (by decide) prodsTr tr_runB14 h.2.1 h.2.2.1 h.2.2.2 fun _ _ => by
    rw [seqX_sym E (trLB14.flatMap BlkW.blks) trSB14 trIB14 tr_numB14 (by rw [tr_oblB14]; exact hok), tr_symB14])
    fun _ ⟨v, c, k, H⟩ => ⟨h.1.trans v, c, k, H⟩

theorem tc_B15 (E : Nat → Fin p) (hok : ∀ q ∈ trOB15, E q.1 = evF E q.2.1 * evF E q.2.2) {s t : State}
    (h : TI E s trKB15 trSB15 t) : WP isa (seqCW (.block carA) mlW trLB15) t (TI E s trKB16 trSB16) :=
  WP.mono (run_okW parL_Tr hX39 (by decide) prodsTr tr_runB15 h.2.1 h.2.2.1 h.2.2.2 fun _ _ => by
    rw [seqX_sym E (trLB15.flatMap BlkW.blks) trSB15 trIB15 tr_numB15 (by rw [tr_oblB15]; exact hok), tr_symB15])
    fun _ ⟨v, c, k, H⟩ => ⟨h.1.trans v, c, k, H⟩

theorem tc_B16 (E : Nat → Fin p) (hok : ∀ q ∈ trOB16, E q.1 = evF E q.2.1 * evF E q.2.2) {s t : State}
    (h : TI E s trKB16 trSB16 t) : WP isa (seqCW (.block carA) mlW trLB16) t (TI E s trKBe trSBe) :=
  WP.mono (run_okW parL_Tr hX39 (by decide) prodsTr tr_runB16 h.2.1 h.2.2.1 h.2.2.2 fun _ _ => by
    rw [seqX_sym E (trLB16.flatMap BlkW.blks) trSB16 trIB16 tr_numB16 (by rw [tr_oblB16]; exact hok), tr_symB16])
    fun _ ⟨v, c, k, H⟩ => ⟨h.1.trans v, c, k, H⟩

def trKBf (i : Nat) : List EntS := [trKB0, trKB1, trKB2, trKB3, trKB4, trKB5, trKB6, trKB7, trKB8, trKB9, trKB10, trKB11, trKB12, trKB13, trKB14, trKB15, trKB16, trKBe].getD i []

def trSBf (i : Nat) : List (List Tm) := [trSB0, trSB1, trSB2, trSB3, trSB4, trSB5, trSB6, trSB7, trSB8, trSB9, trSB10, trSB11, trSB12, trSB13, trSB14, trSB15, trSB16, trSBe].getD i []

def trLBf (i : Nat) : List BlkW := [trLB0, trLB1, trLB2, trLB3, trLB4, trLB5, trLB6, trLB7, trLB8, trLB9, trLB10, trLB11, trLB12, trLB13, trLB14, trLB15, trLB16].getD i []

def trOBf (i : Nat) : List (Nat × List Tm × List Tm) := [trOB0, trOB1, trOB2, trOB3, trOB4, trOB5, trOB6, trOB7, trOB8, trOB9, trOB10, trOB11, trOB12, trOB13, trOB14, trOB15, trOB16].getD i []

def trOB : List (Nat × List Tm × List Tm) := (List.range 17).flatMap trOBf

theorem tcB (E : Nat → Fin p) (hok : ∀ i < 17, ∀ q ∈ trOBf i, E q.1 = evF E q.2.1 * evF E q.2.2) {s : State} :
    ∀ i < 16 + 1, ∀ {t : State}, TI E s (trKBf i) (trSBf i) t →
      WP isa (seqCW (.block carA) mlW (trLBf i)) t (TI E s (trKBf (i + 1)) (trSBf (i + 1)))
  | 0, _, _, h => tc_B0 E (hok 0 (by decide)) h
  | 1, _, _, h => tc_B1 E (hok 1 (by decide)) h
  | 2, _, _, h => tc_B2 E (hok 2 (by decide)) h
  | 3, _, _, h => tc_B3 E (hok 3 (by decide)) h
  | 4, _, _, h => tc_B4 E (hok 4 (by decide)) h
  | 5, _, _, h => tc_B5 E (hok 5 (by decide)) h
  | 6, _, _, h => tc_B6 E (hok 6 (by decide)) h
  | 7, _, _, h => tc_B7 E (hok 7 (by decide)) h
  | 8, _, _, h => tc_B8 E (hok 8 (by decide)) h
  | 9, _, _, h => tc_B9 E (hok 9 (by decide)) h
  | 10, _, _, h => tc_B10 E (hok 10 (by decide)) h
  | 11, _, _, h => tc_B11 E (hok 11 (by decide)) h
  | 12, _, _, h => tc_B12 E (hok 12 (by decide)) h
  | 13, _, _, h => tc_B13 E (hok 13 (by decide)) h
  | 14, _, _, h => tc_B14 E (hok 14 (by decide)) h
  | 15, _, _, h => tc_B15 E (hok 15 (by decide)) h
  | 16, _, _, h => tc_B16 E (hok 16 (by decide)) h
  | n + 17, hn, _, _ => absurd hn (by omega)

theorem trB_eq : (steps stepsB).inlineAll = seqCW (.block carA) mlW ((List.range 17).flatMap trLBf) := by kernel_rfl

theorem runB (E : Nat → Fin p) (hok : ∀ q ∈ trOB, E q.1 = evF E q.2.1 * evF E q.2.2) {s t : State}
    (h : TI E s trKB0 trSB0 t) : WP isa (steps stepsB).inlineAll t (TI E s trKBe trSBe) := by
  rw [trB_eq]
  exact chainW E s trKBf trSBf trLBf (List.cons_ne_nil _ _) 16
    (tcB E fun i hi q hq => hok q (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, hq⟩)) h

/-! ## The atoms are the statements' -/

/-- All the products' atoms. -/
def trO : List (Nat × List Tm × List Tm) := trOA ++ trOB

theorem trO_ok : OkO 180 trO = true := by decide +kernel

/-- The statements' products: their variables and the numbers of their atoms. -/
def pvT : List (Nat × Nat) := [(46, 45), (48, 46), (50, 47), (52, 48), (54, 49), (56, 50), (58, 51), (60, 52), (62, 53), (63, 54), (64, 55), (67, 56), (69, 57), (70, 58), (73, 59), (75, 60), (77, 61), (79, 62), (81, 63), (83, 64), (84, 65), (87, 66), (89, 67), (91, 68), (93, 69), (95, 70), (97, 71), (98, 72), (101, 73), (103, 74), (105, 75), (107, 76), (109, 77), (111, 78), (112, 79), (115, 80), (117, 81), (119, 82), (121, 83), (123, 84), (125, 85), (126, 86), (129, 87), (131, 88), (133, 89), (135, 90), (137, 91), (139, 92), (140, 93), (143, 94), (145, 95), (147, 96), (149, 97), (151, 98), (153, 99), (154, 100), (157, 101), (159, 102), (161, 103), (163, 104), (165, 105), (167, 106), (168, 107), (171, 108), (173, 109), (175, 110), (177, 111), (179, 112), (181, 113), (182, 114), (185, 115), (187, 116), (190, 117), (192, 118), (193, 119), (196, 120), (198, 121), (200, 122), (202, 123), (203, 124), (205, 125), (208, 126), (210, 127), (212, 128), (214, 129), (216, 130), (218, 131), (219, 132), (222, 133), (224, 134), (225, 135), (228, 136), (230, 137), (232, 138), (234, 139), (236, 140), (238, 141), (239, 142), (242, 143), (244, 144), (246, 145), (248, 146), (250, 147), (252, 148), (253, 149), (256, 150), (258, 151), (260, 152), (262, 153), (264, 154), (266, 155), (267, 156), (270, 157), (272, 158), (274, 159), (276, 160), (278, 161), (280, 162), (281, 163), (284, 164), (286, 165), (289, 166), (291, 167), (292, 168), (295, 169), (297, 170), (301, 171), (303, 172), (304, 173), (307, 174), (309, 175), (310, 176), (313, 177), (315, 178), (318, 179), (320, 180), (321, 181), (324, 182), (326, 183), (328, 184), (330, 185), (331, 186), (333, 187), (336, 188), (338, 189), (339, 190), (342, 191), (344, 192), (345, 193), (348, 194), (350, 195), (353, 196), (355, 197), (356, 198), (359, 199), (361, 200), (364, 201), (366, 202), (368, 203), (370, 204), (373, 205), (374, 206), (375, 207), (376, 208), (377, 209), (378, 210), (379, 211), (380, 212), (381, 213), (382, 214), (389, 215), (392, 216), (393, 217), (395, 218), (396, 219), (398, 220), (400, 221), (401, 222), (404, 223), (406, 224), (414, 225), (416, 226), (417, 227), (419, 228), (421, 229), (422, 230), (425, 231), (427, 232), (430, 233), (432, 234), (433, 235), (438, 236), (440, 237), (441, 238), (442, 239), (444, 240), (447, 241), (449, 242), (450, 243), (451, 244), (452, 245), (453, 246), (456, 247), (457, 248), (459, 249), (461, 250), (464, 251), (466, 252), (469, 253), (470, 254), (471, 255), (472, 256)]

/-- The atom of lane `k` of the product of variable `d`. -/
def atmT (d k : Nat) : Nat := 4 * ((pvT.find? fun q => q.1 == d).map (·.2)).getD 0 + k

/-- The atoms of value zero: the constants' biases. -/
def zAt (a : Nat) : Bool := a == 176 || a == 177 || a == 178

theorem chk_ok : chkL atmT zAt trO prog.1 = true := by decide +kernel

theorem canon_ok : (List.range 3).all (fun k => canon zAt (trSBe.getD k []) == canon zAt (srunL atmT prog.1 prog.2 k)) = true := by
  decide +kernel

/-- The code's result is the statements', from the atoms of the leaves. -/
theorem fin_eq {x : Nat → Fin p} (hZ : ∀ a, zAt a = true → x a = 0)
    (hO : ∀ q ∈ trO, x q.1 = evF x q.2.1 * evF x q.2.2) :
    ∀ k < 3, evF x (trSBe.getD k []) = P384Tree.run (fun v k => x (4 * v + k)) prog.1 prog.2 k := fun k hk => by
  have h := List.all_eq_true.1 canon_ok k (List.mem_range.2 hk)
  rw [beq_iff_eq] at h
  rw [evF_eq_of_canon hZ h, srunL_ok hZ hO prog.1 chk_ok prog.2 k (by omega)]

end VG.Proof.Fe48.X86_64.P521Tree
