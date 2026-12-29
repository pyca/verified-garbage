module

public import VerifiedGarbage.Proof.Fe48.X86_64.P521Comb8Mid
public import VerifiedGarbage.Proof.Fe48.X86_64.P521TailRun
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.MlKem.X86_64.Wp
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.X86_64.Syms

-- separate module: the eight-lane comb's proof is a chain of modules (`P521Comb8Seg`, `Front`, `Mid`, `Out`, `Run`), so that a change rebuilds only the modules after it

/-!
# The P-521 comb of eight lanes: from the halves to the tail

The halves' results and half 0's constants copied to the tail's places (`out8_ok`), where the tail's elements hold
them (`tiT`), as atoms `Et` of the halves' atoms.
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.P521Comb8

open VG VG.X86_64 VG.Impl.Fe48.X86_64
open Spec.Weierstrass VG.Proof.Weierstrass VG.Proof.Weierstrass.X86_64
open VG.Proof.Mont VG.Proof.Mont.X86_64
open VG.Proof.Fe48.X86_64 VG.Proof.P256.X86_64.Ifma VG.Proof.Fe48.X86_64.Wide
open VG.Proof.Fe48.X86_64.Halves (At Fr hview hmem hs)
open VG.Proof.Fe48.X86_64.P521.HComb (kwN cwN cB)
open VG.Proof.Fe48.X86_64.P521W (UW)
open VG.Impl.Fe48.X86_64.P521Comb8 (mv fromHalf out CS4 KT4)
open VG.Impl.Rsa.X86_64.CrtIfma (at_)
open VG.Spec.P521 (p)

section Out
variable {base : Addr}

/-- The copies `fromHalf h n v a` makes. -/
def cpF (h n v a : Nat) : List (Nat × Nat) := (List.range n).map fun j => (2 * v + 64 * j + 32 * h, a + 32 * j)

theorem fromHalf_eq (h n v a : Nat) : fromHalf h n v a = (cpF h n v a).flatMap fun x => mv x.1 x.2 := by
  simp only [fromHalf, cpF, List.flatMap_map]

def cpOut : List (Nat × Nat) :=
  cpF 0 11 P521Half.CS CS4 ++ cpF 0 15 P521Half.KT KT4 ++
    (List.range 6).flatMap fun e => cpF (e / 3) 11 (P521Half.resAt.getD (e % 3) 0) (P521Tail.inAt.getD e 0)

theorem out_eq : out = cpOut.flatMap fun x => mv x.1 x.2 := by
  simp only [out, cpOut, fromHalf_eq, List.flatMap_append, List.flatMap_assoc]

/-- What the copies write. -/
def outW : List (Nat × Nat) := [(3328, 1408), (6848, 704), (8192, 352), (24096, 480)]

theorem cpOut_ok : (∀ x ∈ cpOut, x.1 + 32 ≤ 24576 ∧ x.2 + 32 ≤ 24576) ∧
    cpOut.Pairwise (fun x y => (x.2 + 32 ≤ y.2 ∨ y.2 + 32 ≤ x.2) ∧ (x.2 + 32 ≤ y.1 ∨ y.1 + 32 ≤ x.2)) ∧
    ∀ w ∈ cpOut.map (fun x => (x.2, 32)), ∃ w' ∈ outW, w'.1 ≤ w.1 ∧ w.1 + w.2 ≤ w'.1 + w'.2 := by
  decide +kernel

theorem cpF_mem {h n v a j : Nat} (hj : j < n) : (2 * v + 64 * j + 32 * h, a + 32 * j) ∈ cpF h n v a :=
  List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩

theorem cpOut_res {e j : Nat} (he : e < 6) (hj : j < 11) :
    (2 * P521Half.resAt.getD (e % 3) 0 + 64 * j + 32 * (e / 3), P521Tail.inAt.getD e 0 + 32 * j) ∈ cpOut :=
  List.mem_append_right _ (List.mem_flatMap.2 ⟨e, List.mem_range.2 he, cpF_mem hj⟩)

theorem out8_ok {f : State} (hS : Scr f base 24576) :
    WP isa (.block (out ++ P521Tree.setR10 KT4 ++ VG.Impl.Fe48.X86_64.LanesK.kInit)) f fun g =>
      g.gpr .r10 = base + BitVec.ofNat 64 KT4 ∧ KeepRegs [.r10, .rax] f g ∧ KOk kFix g ∧ g.syms = f.syms ∧
      Unch base outW f.mem g.mem ∧
      ∀ x ∈ cpOut, ∀ k < 4, word g.mem base (x.2 + 8 * k) = word f.mem base (x.1 + 8 * k) := by
  obtain ⟨o1, o2, o3⟩ := cpOut_ok
  rw [List.append_assoc, WP.block_append_iff, out_eq]
  refine WP.mono_syms (mvs_ok cpOut f hS o1 o2) fun e ⟨⟨eg, erd, ewr, _, _⟩, Ue, We⟩ se => ?_
  have ke : KeepRegs [] f e := ⟨fun r _ => by rw [eg], erd, ewr⟩
  refine WP.mono (P521.HComb.kblk_ok e KT4 (by decide) (by decide)) fun g ⟨g10, gm, kg, kk, sg, _⟩ => ?_
  refine ⟨by rw [g10, ke.gpr .rdi (by decide), hS.rdi], (ke.mono (by decide)).trans kg, kk, sg.trans se,
    by rw [gm]; exact Ue.cover o3, fun x hx k hk => by rw [gm]; exact We x hx k hk⟩

/-- Places of the tail copied from places of a half. -/
theorem pl_cp {g f : State} (gdi : g.gpr .rdi = base) (fdi : f.gpr .rdi = base) {h q q' l : Nat} (hq : 32 ≤ q)
    (hq' : 32 ≤ q') (hl : l < 4) (hb : 32 * (q' - 32) + 352 ≤ W8)
    (hw : ∀ j < 11, word g.mem base (32 * (q - 32) + 32 * j + 8 * l) =
      word f.mem base (2 * (32 * (q' - 32)) + 64 * j + 32 * h + 8 * l)) :
    ∀ j < 11, pl 0 g (q + j) l = pl 0 (hview base W8 h f) (q' + j) l := fun j hj => by
  rw [pl_slot gdi (by omega), pl_slot (s := hview base W8 h f) fdi (by omega)]
  show _ = (word (hmem base W8 h f.mem) base _).toInt
  rw [hmem_word (by omega) (by unfold W8 at hb ⊢; omega) (by decide),
    show 32 * (q + j - 32) + 8 * l = 32 * (q - 32) + 32 * j + 8 * l by omega, hw j hj]
  congr 2
  unfold hs; omega

/-! ## The tail's elements -/

open VG.Proof.Fe48.X86_64.P521Half (hK12 hS12 resI) in
/-- The element of the halves that the tail's element `e` is copied from. -/
def K12 (e : Nat) : EntS := hK12.getD (resI.getD (4 * (e / 4 % 3) + e % 4) 0) .zero

open VG.Proof.Fe48.X86_64.P521Half (hK12 hS12 resI) in
theorem tail_in : ∀ e < 24, P521Tail.hK0.getD e .zero =
      ⟨P521Tail.inAt.getD (e / 4) 0 / 32 + 32, e % 4, (K12 e).hi, (K12 e).lo⟩ ∧
    (K12 e).b = P521Half.resAt.getD (e / 4 % 3) 0 / 32 + 32 ∧ (K12 e).k = e % 4 ∧
    P521Tail.hS0.getD e [] = [⟨e, 1, false⟩] ∧ resI.getD (4 * (e / 4 % 3) + e % 4) 0 < 16 ∧
    P521Tail.inAt.getD (e / 4) 0 % 32 = 0 ∧ P521Half.resAt.getD (e / 4 % 3) 0 % 32 = 0 ∧
    P521Half.resAt.getD (e / 4 % 3) 0 + 352 ≤ W8 := by
  decide +kernel

open VG.Proof.Fe48.X86_64.P521Half (hK12 hS12) in
theorem tail_const : ∀ k < 4, P521Tail.hK0.getD (24 + k) .zero = ⟨136, k, (cB k).1, (cB k).2⟩ ∧
    P521Tail.hS0.getD (24 + k) [] = [⟨24 + k, 1, false⟩] ∧ hK12.getD (12 + k) .zero = ⟨169, k, (cB k).1, (cB k).2⟩ ∧
    hS12.getD (12 + k) [] = [⟨88 + k, 1, false⟩] := by
  decide +kernel

theorem tail_len : P521Tail.hK0.length = 28 ∧ P521Half.hK12.length = 16 := by decide +kernel

open VG.Proof.Fe48.X86_64.P521Half (hS12 resI) in
/-- The tail's atoms before its products: the halves' results, then the bias's (zero) and `1`. -/
def Et (xy : Nat → Nat → Fin p × Fin p) (B a : Nat) : Fin p :=
  if a < 24 then evF (Eh xy B (a / 12)) (hS12.getD (resI.getD (4 * (a / 4 % 3) + a % 4) 0) [])
  else if a = 27 then 1 else 0

/-- The tail's atoms. -/
def EtO (xy : Nat → Nat → Fin p × Fin p) (B : Nat) : Nat → Fin p := envO (Et xy B) P521Tail.hO

open VG.Proof.Fe48.X86_64.P521Half (hK12 hS12 resI) in
open VG.Proof.Fe48.X86_64.P521Tree (TI) in
/-- The tail's elements, after the copies. -/
theorem tiT {xy : Nat → Nat → Fin p × Fin p} {B : Nat} {f g : State} (fdi : f.gpr .rdi = base)
    (hf : ∀ h < 2, HoldsW UW 0 11 (hview base W8 h f) hK12 fun i => evF (Eh xy B h) (hS12.getD i []))
    (hw : ∀ x ∈ cpOut, ∀ k < 4, word g.mem base (x.2 + 8 * k) = word f.mem base (x.1 + 8 * k))
    (hkw : ∀ h < 2, ∀ j < 60, word (hmem base W8 h f.mem) base (P521Half.KT + 8 * j) = BitVec.ofNat 64 (kwN >>> (64 * j)))
    (Sg : Scr g base 24576) (g10 : g.gpr .r10 = base + BitVec.ofNat 64 KT4) (kk : KOk kFix g) :
    TI (EtO xy B) g P521Tail.hK0 P521Tail.hS0 g := by
  have gdi := Sg.rdi
  have low : ∀ a < 28, EtO xy B a = Et xy B a := envO_low P521Tail.hO 28 _ P521Tail.hO_ok
  refine ⟨VsL.refl _ _, P521.HComb.ctxT Sg g10 (fun j hj => ?_), kk, fun e he => ?_⟩
  · have hx := hw _ (List.mem_append_left _ (List.mem_append_right _ (cpF_mem (h := 0) (v := P521Half.KT) (a := KT4)
      (j := j / 4) (by omega)))) (j % 4) (by omega)
    show word g.mem base (KT4 + 8 * j) = _
    rw [show KT4 + 8 * j = KT4 + 32 * (j / 4) + 8 * (j % 4) by omega, hx, ← hkw 0 (by decide) j hj,
      hmem_word (by unfold P521Half.KT; omega) (by unfold P521Half.KT W8; omega) (by decide)]
    congr 1; unfold hs P521Half.KT; omega
  · rw [tail_len.1] at he
    dsimp only
    by_cases h24 : e < 24
    · obtain ⟨hk, hb, hkk, hs0, hlt, ha, hr, hrb⟩ := tail_in e h24
      rw [hk, hs0, evF_one, low e (by omega)]
      simp only [Et, h24, ↓reduceIte]
      have H := hf (e / 12) (by omega) (resI.getD (4 * (e / 4 % 3) + e % 4) 0) (by rw [tail_len.2]; exact hlt)
      refine hdW_mv (a := K12 e) (fun j hj => ?_) (Int.le_refl _) (Int.le_refl _) H
      show pl 0 g (P521Tail.inAt.getD (e / 4) 0 / 32 + 32 + j) (e % 4) = pl 0 _ ((K12 e).b + j) (K12 e).k
      rw [hb, hkk]
      refine pl_cp gdi fdi (by omega) (by omega) (by omega) (by omega) (fun j hj => ?_) j hj
      have := hw _ (cpOut_res (e := e / 4) (by omega) hj) (e % 4) (by omega)
      rw [show 32 * (P521Tail.inAt.getD (e / 4) 0 / 32 + 32 - 32) = P521Tail.inAt.getD (e / 4) 0 by omega,
        show 32 * (P521Half.resAt.getD (e / 4 % 3) 0 / 32 + 32 - 32) = P521Half.resAt.getD (e / 4 % 3) 0 by omega,
        show e / 4 / 3 = e / 12 by omega] at *
      exact this
    · obtain ⟨k, rfl, hk4⟩ : ∃ k, e = 24 + k ∧ k < 4 := ⟨e - 24, by omega, by omega⟩
      obtain ⟨t1, t2, t3, t4⟩ := tail_const k hk4
      rw [t1, t2, evF_one, low _ (by omega)]
      have H := hf 0 (by decide) (12 + k) (by rw [tail_len.2]; omega)
      rw [t3] at H; dsimp only at H
      rw [t4, evF_one, Eh_low (by omega)] at H
      have ev : Et xy B (24 + k) = E0h xy B 0 (88 + k) := by
        unfold Et E0h
        rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;> rfl
      rw [ev]
      refine hdW_mv (a := ⟨169, k, (cB k).1, (cB k).2⟩) (fun j hj => ?_) (Int.le_refl _) (Int.le_refl _) H
      refine pl_cp gdi fdi (h := 0) (q := 136) (q' := 169) (by decide) (by decide) hk4 (by decide) (fun j hj => ?_) j hj
      have := hw _ (List.mem_append_left _ (List.mem_append_left _ (cpF_mem (h := 0) (v := P521Half.CS) (a := CS4) hj)))
        k hk4
      exact this

/-! ## The tail and the conversion -/

open VG.Proof.Fe48.X86_64.P521Tree (TI zTr) in
open VG.Proof.Fe48.X86_64.P521.Comb (CR) in
open VG.Impl.Fe48.X86_64.P521.Comb (KC) in
open VG.Proof.Weierstrass.X86_64 (powClob) in
open VG.Proof.Fe48.X86_64.P521 (KAt tm) in
theorem tailBack_ok {M : Impl.Mont.Mod} (h : VG.Proof.Fe48.X86_64.P521.MP M)
    (htI : (VG.Impl.Fe48.X86_64.P521.toW M).inlineAll = (VG.Impl.Fe48.X86_64.P521.toW M).inline)
    {E : Nat → Fin p} (hok : ∀ q ∈ P521Tail.hO, E q.1 = evF E q.2.1 * evF E q.2.2) {i : State}
    (hT : TI E i P521Tail.hK0 P521Tail.hS0 i) (s8 : Scr i base 8192) (ka : KAt base 2560 i.mem)
    (hM : ModOkW M 8192 p i.mem base) :
    WP isa (.seq (P521C6.steps P521Tail.stepsT).inlineAll
        (.seq (.block (P521Tree.setR10 KC)) (VG.Impl.Fe48.X86_64.P521.toW M).inlineAll)) i
      fun t => KeepRegs (powClob 9) i t ∧ Unch base (zTr ++ VG.Proof.Fe48.X86_64.P521.wW) i.mem t.mem ∧
        ModOkW M 8192 p t.mem base ∧ (∀ a ∈ [1072, 1144, 1216], wordsVal t.mem base a 9 < p) ∧
        (∀ k < 3, tm base t.mem (1072 + 72 * k) = 2 * evF E (P521Tail.hS10.getD k [])) := by
  have nw := s8.nowrap
  refine WP.seq (WP.mono_syms (P521Tail.runT E hok hT) fun j ⟨Vj, _, _, Hj⟩ yj => ?_)
  have dj : j.gpr .rdi = base := Vj.rdi.trans s8.rdi
  refine WP.seq (WP.mono (vk (by decide) (P521.HComb.setR10_ok j KC (by decide))) fun u ⟨⟨⟨u10, um⟩, ku⟩, vu⟩ => ?_)
  have du : u.gpr .rdi = base := (ku.gpr .rdi (by decide)).trans dj
  have Uj : Unch base zTr i.mem j.mem := by rw [← s8.rdi]; exact Vj.mem
  have Uu : Unch base zTr i.mem u.mem := by rw [um]; exact Uj
  have su : Scr u base 8192 := ⟨du, by rw [ku.wr, Vj.wr]; exact s8.wr, nw⟩
  have cu : CR base u := ⟨su, ka.unch Uu (by decide), by rw [u10, dj]; rfl⟩
  have Hu : HoldsW UW 0 11 u P521Tail.hK10 fun idx => evF E (P521Tail.hS10.getD idx []) :=
    holdsW_vk vu um ((ku.gpr .rdi (by decide))) Hj
  have H4 : ∀ l < 4, HdW UW 0 11 u ⟨0, l, 16777217, 0⟩ (evF E (P521Tail.hS10.getD l [])) :=
    fun l hl => by
      have := Hu l (by simp only [P521Tail.hK10, List.length_cons, List.length_nil]; omega)
      rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3) with rfl | rfl | rfl | rfl <;> exact this
  have hMu : ModOkW M 8192 p u.mem base := hM.unch Uu (by rw [h.n, h.mo]; decide) nw
  rw [htI]
  refine WP.mono (VG.Proof.Fe48.X86_64.P521.toW_ok h su hMu (cu.ctx.zs (by decide) (by decide)) (by decide)
      (VG.Proof.Fe48.X86_64.P521C6.hold4 H4)) fun t ⟨Ft, Mt, lt, ex, ey, ez⟩ => ?_
  have Kiu : KeepRegs (powClob 9) i u :=
    (⟨fun r hr => Vj.gpr r (by revert hr; cases r <;> decide), Vj.rd, Vj.wr⟩ : KeepRegs (powClob 9) i j).trans
      (ku.mono (by decide))
  refine ⟨Kiu.trans (Ft.keep.mono (by decide)), Uu.trans Ft.unch, Mt, lt, fun k hk => ?_⟩
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
  · exact ex
  · exact ey
  · exact ez

end Out

end VG.Proof.Fe48.X86_64.P521Comb8
