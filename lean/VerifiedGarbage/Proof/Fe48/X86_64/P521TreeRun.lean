module

public import VerifiedGarbage.Proof.Fe48.X86_64.P521TreeData
public import VerifiedGarbage.Proof.Fe48.X86_64.P521TreeLink
public import VerifiedGarbage.Impl.Fe48.X86_64.P521Tree
public import VerifiedGarbage.Proof.Fe48.X86_64.FldEnv
public import VerifiedGarbage.Proof.Framework.X86_64.CallInlineN
import VerifiedGarbage.Proof.Framework.KernelRfl
import all Init.Data.Nat.Bitwise.Basic

-- separate module: the kernel checks of the products' atoms, which take seconds, apart from the comb's proof that uses them

/-!
# The P-521 comb's four-lane steps in 24 KiB, part after part

The products' facts in the working space of 24 KiB (`prodsTr`), and a program of checked parts run one after the other
(`chainW`), each from the elements the one before ends with (`TI`).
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

end VG.Proof.Fe48.X86_64.P521Tree
