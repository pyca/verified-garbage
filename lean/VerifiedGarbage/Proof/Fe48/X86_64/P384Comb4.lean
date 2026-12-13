module

public import VerifiedGarbage.Proof.Fe48.X86_64.P384Step4
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.PowLit

/-!
# P-384 on x86-64 with AVX512_IFMA: the comb of four rounds, composed

`comb4` (`Impl/Fe48/X86_64/P384HComb4.lean`) to the sum: the set-up, the
first points, the next entries, the two passes, and the sum of the first
accumulator and twice the second (`comb4_sum`), as elements of the field
that the steps make (`fin`).
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.P384.HComb4

open VG VG.X86_64
open VG.Proof.Weierstrass VG.Proof.Weierstrass.X86_64 VG.Proof.Weierstrass.OddComb
open VG.Impl.Fe48.X86_64 VG.Impl.Fe48.X86_64.Comb VG.Impl.Fe48.X86_64.P384.HComb4
open VG.Proof.Mont VG.Proof.Mont.X86_64
open VG.Proof.Fe48.X86_64 VG.Proof.Fe48.X86_64.Comb VG.Proof.P256.X86_64.Ifma
open VG.Proof.Fe48.X86_64.Wide (view)
open VG.Proof.Fe48.X86_64.P384.Quad (geo4 sn2 mK0 mKF)
open VG.Proof.Fe48.X86_64.P384.Sum4 (geoS sXk)
open VG.Spec.P384 (p)

attribute [local irreducible] VG.Spec.P384.p

section
variable {base T : Addr}

/-- A half's state at the start of the first pass: the first point, as an accumulator of `Z = 1`, the next point and the one after. -/
def st0 (m : Mem) (T : Addr) (X h : Nat) : J3 p × (Fin p × Fin p) × (Fin p × Fin p) :=
  (⟨(tent m T X (16 * h)).1, (tent m T X (16 * h)).2, 1⟩, tent m T X (1 + 16 * h), tent m T X (2 + 16 * h))

theorem vals_st0 (m : Mem) (T : Addr) (X h : Nat) : ∀ i < 8,
    ext2 (sv (tent m T X (16 * h)).1 (tent m T X (16 * h)).2 (tent m T X (1 + 16 * h)).1 (tent m T X (1 + 16 * h)).2) 6
      (tent m T X (2 + 16 * h)).1 (tent m T X (2 + 16 * h)).2 i = vals (st0 m T X h).1 (st0 m T X h).2.1 (st0 m T X h).2.2 i := by
  intro i hi
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [ext2, sv, vals, st0, List.getD_cons_zero, List.getD_cons_succ, Nat.reduceLT, ↓reduceIte, Nat.lt_irrefl, Nat.reduceEqDiff, Fin.mul_one, Fin.one_mul]

end

section
variable {base T : Addr}

theorem holds_congr {al n : Nat} {s : State} {K : List Ent} {x y : Nat → Fin p} (h : Holds al n s K x) (hx : ∀ i < K.length, x i = y i) :
    Holds al n s K y := fun i hi => by rw [← hx i hi]; exact h i hi

/-- The scalar the comb reads. -/
def Bk (m : Mem) (base : Addr) : Nat := wordsVal m base 1552 6 + P384.HComb.c0

/-- A half's accumulator after the passes. -/
def accF (m : Mem) (T : Addr) (B h : Nat) : J3 p := (fin m T B h (st0 m T (XB B 2) h)).1

/-- What the comb writes, to the sum. -/
def combW : List (Nat × Nat) := [(2240, 1056), (3008, 96), (3136, 96), (3296, 240), (3536, 64), (3600, 96), (3696, 64), (3776, 192), (3968, 56), (4096, 3072),
  (7168, 448), (7680, 64), (7936, 8), (8112, 64)]

theorem iter_congr {m m' : Mem} {X h : Nat} (e : ∀ j, tent m T X j = tent m' T X j) :
    ∀ (k i : Nat) st, iter m T X h k i st = iter m' T X h k i st
  | 0, _, _ => rfl
  | k + 1, i, st => by
    simp only [iter, stp, e]; exact iter_congr e k (i + 1) _

theorem fin_congr {m m' : Mem} (e : ∀ X j, tent m T X j = tent m' T X j) (B h : Nat) (st : J3 p × (Fin p × Fin p) × (Fin p × Fin p)) :
    fin m T B h st = fin m' T B h st := by
  simp only [fin, st2, e, iter_congr (e _)]

theorem bits2_next {B : Nat} {m m' : Mem} (h : Bits2 B base m) {W : List (Nat × Nat)} (hU : Unch base W m m')
    (hW : ∀ w ∈ W, w.1 + w.2 ≤ 7168 ∨ 7616 ≤ w.1) : Bits2 B base m' := fun q hq => by
  rw [hU _ fun w hw => by rw [Wide.ofs_off' base (by omega)]; have := hW w hw; omega]; exact h q hq

theorem rhoM_next {d : Nat} {L : Nat → Nat} {m m' : Mem} (h : Wide.RhoM 8 d L base m) {W : List (Nat × Nat)} (hU : Unch base W m m')
    (hW : ∀ w ∈ W, w.1 + w.2 ≤ d ∨ d + 64 ≤ w.1) (hd : d + 64 ≤ 8192) : Wide.RhoM 8 d L base m' := fun i hi => by
  rw [hU.word (fun w hw => by have := hW w hw; omega) (by omega)]; exact h i hi

/-- What the comb leaves before `toR`. -/
def SumPost (base T : Addr) (s t : State) : Prop :=
  P384.Comb.CR base t ∧ KeepRegs (.r10 :: stepR) s t ∧ Unch base combW s.mem t.mem ∧ t.syms = s.syms ∧
    Holds 0 8 t one4 (sXk P384.Comb.rho ((accF s.mem T (Bk s.mem base) 0).add (accF s.mem T (Bk s.mem base) 1).dbl))

theorem comb4_sum {s : State} (hs : Scr s base 8192) (hT : HTab4 base T s) {c : Prog isa} {Q : State → Prop} (hc : ∀ t, SumPost base T s t → WP isa c t Q) :
    WP isa (.seq init4 (.seq set4.inline (.seq mid.inline (.seq passes.inline (.seq (hsum4 8 VG.Impl.Fe48.X86_64.P384.SLOTS VG.Impl.Fe48.X86_64.P384.mul4 W4 RI4 ONE).inline c))))) s Q := by
  have nw := hs.nowrap
  refine WP.seq (WP.mono_syms (init4_ok hs) fun a ⟨Ra, Ba, B2a, sga, pa, onea, ria, ab, ka, Ua⟩ sa => ?_)
  have Ta : HTab4 base T a := hT.next ka sa
  refine WP.seq (WP.mono_syms (set4_ok Ra Ta Ba sga onea ab) fun b ⟨Ib, bb, kb, Ub, sb, oneb, Hb⟩ sb' => ?_)
  refine WP.seq (WP.mono_syms (mid_ok (X := XB (Bk s.mem base) 2) (T := T) Ib.rd.scr Ib.rd.r10 Ib.tab Ib.bits (j := 1) (by decide) bb (kw_mask Ib.rd) (kw_masks Ib.rd) Ib.sg0)
    fun c ⟨kc, cb, Uc, _, c13, c12, csg, Hc⟩ sc' => ?_)
  have Ic : SInv base T (XB (Bk s.mem base) 2) c :=
    ⟨Ib.rd.next kc (by decide) Uc (by decide), Ib.tab.next kc sc', Ib.bits.next Uc (by decide),
      fun k hk h1 h5 => by rw [csg k hk, ite_eq_right h1, ite_eq_right h5],
      by rw [kc.gpr _ (by decide)]; exact Ib.r15, by rw [kc.gpr _ (by decide)]; exact Ib.r14, c13, c12⟩
  have Usb : Unch base (initW ++ setW) s.mem b.mem := Ua.trans Ub
  have Usc : Unch base (initW ++ setW ++ midW) s.mem c.mem := Usb.trans Uc
  have Uac : Unch base (setW ++ midW) a.mem c.mem := Ub.trans Uc
  have B2c : Bits2 (Bk s.mem base) base c.mem := bits2_next B2a Uac (by decide)
  have pc : Mont.word c.mem base 7936 = BitVec.ofNat 64 0 := by
    rw [Uac.word (fun w hw => by revert w hw; decide) (by omega)]; exact pa
  have Hc' : ∀ h < 2, Holdsu U8 0 8 (view geo4 base h c) mK0 (vals (st0 s.mem T (XB (Bk s.mem base) 2) h).1 (st0 s.mem T (XB (Bk s.mem base) 2) h).2.1
      (st0 s.mem T (XB (Bk s.mem base) 2) h).2.2) := fun h hh => by
    have Uc' : Unch base ((6144, 512) :: [(3008, 96), (3136, 96), (3776, 192), (3696, 64)]) b.mem c.mem :=
      Uc.cover fun w hw => ⟨w, by simp only [midW, List.mem_cons, List.not_mem_nil, or_false] at hw ⊢; rcases hw with h | h | h | h | h <;> simp [h], Nat.le_refl _, Nat.le_refl _⟩
    have H1 := Hc h hh
    rw [tent_unch hT Usb (by decide), show 1 + 1 + 16 * h = 2 + 16 * h by omega] at H1
    have H0 := Hb h hh
    rw [tent_unch hT Ua (by decide), tent_unch hT Ua (by decide)] at H0
    exact holdsu_congr (holdsu_ext2 (K := mKF) (holdsu_keep (s := view geo4 base h b) (t := view geo4 base h c) (show b.gpr .rdi = base from Ib.rd.scr.rdi)
      (show c.gpr .rdi = base from Ic.rd.scr.rdi) (view_unch_sn Uc' (by decide) hh) (lo := 168) (hi := 184) (by decide) (by decide) (by decide) H0) H1)
      (vals_st0 s.mem T _ h)
  refine WP.seq (WP.mono_syms (passes_ok Ic B2c (by rw [cb]; exact bb) pc Hc') fun d ⟨Id, _, kd, Ud, _, Hd⟩ sd => ?_)
  have Usd : Unch base (initW ++ setW ++ midW ++ passW) s.mem d.mem := Usc.trans Ud
  have Uad : Unch base (setW ++ midW ++ passW) a.mem d.mem := Uac.trans Ud
  have ef : ∀ h, fin c.mem T (Bk s.mem base) h (st0 s.mem T (XB (Bk s.mem base) 2) h) = fin s.mem T (Bk s.mem base) h (st0 s.mem T (XB (Bk s.mem base) 2) h) :=
    fun h => fin_congr (fun X j => tent_unch hT Usc (by decide) j) _ h _
  have rd : Wide.Rd par0 geoS base d := ⟨⟨Id.rd.scr, Id.rd.r10⟩, fun i hi => Id.rd.k i hi⟩
  have hH : ∀ h < 2, Holds 0 8 (view geoS base h d) (Sum4.K4 8 102) (cX 1 (accF s.mem T (Bk s.mem base) h) 0 0 0 0) := fun h hh => by
    have := holds_sum Id.rd.scr.rdi (Hd h hh)
    rw [ef h] at this
    refine holds_congr this fun i hi => ?_
    have hi : i < 4 := hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
      simp only [vals, cX, accF, List.getD_cons_zero, List.getD_cons_succ, Fin.mul_one]
  refine WP.seq (WP.mono_syms (Sum4.hsum4_ok Sum4.wokS Sum4.sokS Sum4.dokS (by decide) (mul4 := VG.Impl.Fe48.X86_64.P384.mul4) rfl P384.Comb.ri_l one_l (by rw [Fin.one_mul]; rfl) (d := 7680) (e := 8112)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rd (rhoM_next ria Uad (by decide) (by decide)) (rhoM_next onea Uad (by decide) (by decide)) hH)
    fun t ⟨⟨kt, Ut⟩, Ht⟩ st => hc t ?_)
  have CRd : P384.Comb.CR base d := ⟨Id.rd.scr, fun i hi => Id.rd.k i hi, Id.rd.r10⟩
  refine ⟨CRd.next kt (by decide) Ut (by decide), ?_, (Usd.trans Ut).cover (by decide), by rw [st, sd, sc', sb', sa], Ht⟩
  exact ((((ka.mono (by decide)).trans (kb.mono (by decide))).trans (kc.mono (by decide))).trans (kd.mono (by decide))).trans (kt.mono (by decide))


/-- What the comb writes. -/
def fW4 : List (Nat × Nat) := (736, 192) :: (4048, 48) :: combW

theorem rho_ne : P384.Comb.rho ≠ 0 := fun h0 => P384.Comb.rho9 (by rw [h0, Fin.zero_mul])

theorem out_sXk (hC : Law Cv) {A : J3 p} {Q : Spec.Weierstrass.Point Cv} (hJ : InvJ Cv A.X A.Y A.Z Q) (hQ : Q ≠ .infinity) {x y z : Fin p}
    (ex : x = sXk P384.Comb.rho A 0 * P384.Comb.rho) (ey : y = sXk P384.Comb.rho A 1 * P384.Comb.rho) (ez : z = sXk P384.Comb.rho A 2) : Rep Cv x y z Q :=
  OddComb.out_rep hC rho_ne hJ hQ (ex.trans (Fin.mul_comm _ _)) (ey.trans (Fin.mul_comm _ _)) ez

/-- The comb, as code: its output represents what the sum of the accumulators does. -/
theorem comb4_out {M : Impl.Mont.Mod} (h : P384.Comb.MP M) {s : State} (hs : Scr s base 8192) (hM : ModOkW M 8192 p s.mem base) (hT : HTab4 base T s) :
    WP isa (comb4 M).inline s fun t => KeepRegs (powClob 6) s t ∧ Unch base fW4 s.mem t.mem ∧ ModOkW M 8192 p t.mem base ∧
      (∀ a ∈ [736, 784, 832], wordsVal t.mem base a 6 < p) ∧
      (Law Cv → ∀ Q : Spec.Weierstrass.Point Cv,
        InvJ Cv ((accF s.mem T (Bk s.mem base) 0).add (accF s.mem T (Bk s.mem base) 1).dbl).X ((accF s.mem T (Bk s.mem base) 0).add (accF s.mem T (Bk s.mem base) 1).dbl).Y
          ((accF s.mem T (Bk s.mem base) 0).add (accF s.mem T (Bk s.mem base) 1).dbl).Z Q → Q ≠ .infinity →
        Rep Cv (P384.Comb.tm base t.mem 736) (P384.Comb.tm base t.mem 784) (P384.Comb.tm base t.mem 832) Q) := by
  have nw := hs.nowrap
  refine comb4_sum hs hT fun d ⟨Rd, kd, Ud, _, Hd⟩ => ?_
  have Ud' : Unch base fW4 s.mem d.mem := Ud.cover (by decide)
  refine WP.mono (P384.Comb.toR_ok h Rd (hM.unch Ud' (by rw [h.n, h.mo]; decide) nw) Hd) fun t ⟨Ft, Mt, lt, ex, ey, ez⟩ => ?_
  refine ⟨(kd.mono (by decide)).trans (Ft.keep.mono (by decide)), (Ud'.trans Ft.unch).cover (by decide), Mt, lt, fun hC Q hJ hQ => out_sXk hC hJ hQ ex ey ez⟩

end

end VG.Proof.Fe48.X86_64.P384.HComb4
