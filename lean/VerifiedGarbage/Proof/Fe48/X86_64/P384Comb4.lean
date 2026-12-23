module

public import VerifiedGarbage.Proof.Fe48.X86_64.P384Step4
public import VerifiedGarbage.Proof.Weierstrass.HambTwo
public import VerifiedGarbage.Proof.Weierstrass.HambSafe
public import VerifiedGarbage.Proof.P384.HComb64
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.PowLit

-- separate module: the comb's contract, apart from the ECDSA proof that uses it, which no change to the comb should make rebuild beyond this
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
def combW : List (Nat × Nat) := [(2240, 1056), (3008, 120), (3136, 120), (3296, 240), (3536, 64), (3600, 96), (3696, 64), (3776, 192), (3968, 56), (4096, 3072),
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
    WP isa (.seq init4 (.seq set4.inline (.seq mid.inline (.seq passes.inline (.seq (hsum4 8 VG.Impl.Fe48.X86_64.P384.SLOTS VG.Impl.Fe48.X86_64.P384.mul4 W4 RI4).inline c))))) s Q := by
  have nw := hs.nowrap
  refine WP.seq (WP.mono_syms (init4_ok hs) fun a ⟨Ra, Ba, B2a, sga, pa, onea, ria, ab, ka, Ua⟩ sa => ?_)
  have Ta : HTab4 base T a := hT.next ka sa
  refine WP.seq (WP.keepK7 set4_k7 (WP.mono_syms (set4_ok Ra Ta Ba sga onea ab) fun b ⟨Ib, bb, kb, Ub, sb, oneb, Hb⟩ sb' => ?_))
  intro bk7
  refine WP.seq (WP.keepK7 mid_k7 (WP.mono_syms (mid_ok (X := XB (Bk s.mem base) 2) (T := T) Ib.rd.scr Ib.rd.r10 Ib.tab Ib.bits (j := 1) (by decide) bb (kw_mask Ib.rd) (kw_masks Ib.rd) Ib.sg0)
    fun c ⟨kc, cb, Uc, _, c13, c12, csg, Hc⟩ sc' => ?_))
  intro ck7
  have Ic : SInv base T (XB (Bk s.mem base) 2) c :=
    ⟨Ib.rd.next kc (by decide) Uc (by decide), Ib.tab.next kc sc', Ib.bits.next Uc (by decide),
      fun k hk h1 h5 => by rw [csg k hk, ite_eq_right h1, ite_eq_right h5],
      by rw [kc.gpr _ (by decide)]; exact Ib.r15, by rw [kc.gpr _ (by decide)]; exact Ib.r14, c13, c12⟩
  have Usb : Unch base (initW ++ setW) s.mem b.mem := Ua.trans Ub
  have Usc : Unch base (initW ++ setW ++ midW) s.mem c.mem := Usb.trans Uc
  have Uac : Unch base (setW ++ midW) a.mem c.mem := Ub.trans Uc
  have B2c : Bits2 (Bk s.mem base) base c.mem := bits2_next B2a Uac (by decide)
  have pc : c.kreg .k7 = BitVec.ofNat 64 0 := by rw [ck7, bk7]; exact pa
  have Hc' : ∀ h < 2, Holdsu U8 0 8 (view geo4 base h c) mK0 (vals (st0 s.mem T (XB (Bk s.mem base) 2) h).1 (st0 s.mem T (XB (Bk s.mem base) 2) h).2.1
      (st0 s.mem T (XB (Bk s.mem base) 2) h).2.2) := fun h hh => by
    have Uc' : Unch base ((6144, 512) :: [(3008, 120), (3136, 120), (3776, 192), (3696, 64)]) b.mem c.mem :=
      Uc.cover fun w hw => ⟨w, by simp only [midW, List.mem_cons, List.not_mem_nil, or_false] at hw ⊢; rcases hw with h | h | h | h | h <;> simp [h], Nat.le_refl _, Nat.le_refl _⟩
    have H1 := Hc h hh
    rw [tent_unch hT Usb (by decide), show 1 + 1 + 16 * h = 2 + 16 * h by omega] at H1
    have H0 := Hb h hh
    rw [tent_unch hT Ua (by decide), tent_unch hT Ua (by decide)] at H0
    exact holdsu_congr (holdsu_ext2 (K := mKF) (holdsu_keep (s := view geo4 base h b) (t := view geo4 base h c) (show b.gpr .rdi = base from Ib.rd.scr.rdi)
      (show c.gpr .rdi = base from Ic.rd.scr.rdi) (view_unch_sn Uc' (by decide) hh) (lo := 168) (hi := 184) (by decide) (by decide) (by decide) H0) H1)
      (vals_st0 s.mem T _ h)
  refine WP.seq (WP.mono_syms (passes_ok Ic B2c (by rw [cb]; exact bb) pc Hc') fun d ⟨Rd, kd, Ud, _, Hw, Nd⟩ sd => ?_)
  have Usd : Unch base (initW ++ setW ++ midW ++ passW) s.mem d.mem := Usc.trans Ud
  have Uad : Unch base (setW ++ midW ++ passW) a.mem d.mem := Uac.trans Ud
  have ef : ∀ h, fin c.mem T (Bk s.mem base) h (st0 s.mem T (XB (Bk s.mem base) 2) h) = fin s.mem T (Bk s.mem base) h (st0 s.mem T (XB (Bk s.mem base) 2) h) :=
    fun h => fin_congr (fun X j => tent_unch hT Usc (by decide) j) _ h _
  have rd : Wide.Rd par0 geoS base d := ⟨⟨Rd.scr, Rd.r10⟩, fun i hi => Rd.k i hi⟩
  -- the second accumulator, doubled, into slot `SB`
  have hH : ∀ h < 2, Holds 0 8 (view geoS base h d) (Sum4.K4 8 102) (cX 1 (accF s.mem T (Bk s.mem base) h).dbl 0 0 0 0) := fun h hh i hi => by
    have hi : i < 4 := hi
    have H := holds_sum Rd.scr.rdi (K := VG.Proof.Fe48.X86_64.P384.Quad.dK0s) (fun i hi => by rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> exact ⟨by decide, rfl⟩)
      (Hw h hh) i hi
    rw [ef h] at H
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
      simpa only [dv4, cX, accF, List.getD_cons_zero, List.getD_cons_succ, Fin.mul_one] using H
  refine WP.seq (WP.seq (WP.mono_syms (Sum4.part2b_ok Sum4.wokS Sum4.sokS (by decide) rd hH) fun e ⟨⟨ke, Ue⟩, He⟩ se => ?_))
  have erdi : e.gpr .rdi = base := by rw [ke.gpr _ (by decide)]; exact Rd.scr.rdi
  have Ue' : Unch base [(4096, 2112), (2752, 256)] d.mem e.mem := Ue
  have Ha : Holds 0 8 e (Wide.uK 8 102) (Wide.uX 1 (accF s.mem T (Bk s.mem base) 0) (accF s.mem T (Bk s.mem base) 1).dbl) := fun i hi => by
    have hi : i < 8 := hi
    have lo (k : Nat) (hk : k < 4) : Hd 0 8 e ((Wide.uK 8 102).getD k .zero)
        (Wide.uX 1 (fin c.mem T (Bk s.mem base) 0 (st0 s.mem T (XB (Bk s.mem base) 2) 0)).1 (fin c.mem T (Bk s.mem base) 1 (st0 s.mem T (XB (Bk s.mem base) 2) 1)).1 k) := by
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;>
        exact hd_unch Rd.scr.rdi erdi Ue' (by decide) (fun w hw j hj => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl <;> simp [Wide.uK] <;> omega) (Nd _ (by decide))
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have := lo 0 (by decide); rw [ef 0, ef 1] at this; simpa only [Wide.uX, accF, Nat.reduceLT, ↓reduceIte] using this
    · have := lo 1 (by decide); rw [ef 0, ef 1] at this; simpa only [Wide.uX, accF, Nat.reduceLT, ↓reduceIte] using this
    · have := lo 2 (by decide); rw [ef 0, ef 1] at this; simpa only [Wide.uX, accF, Nat.reduceLT, ↓reduceIte] using this
    · have := lo 3 (by decide); rw [ef 0, ef 1] at this; simpa only [Wide.uX, accF, Nat.reduceLT, ↓reduceIte] using this
    · simpa only [Wide.uX, Nat.reduceLT, ↓reduceIte, Nat.reduceAdd, Nat.reduceSub] using He 0 (by decide)
    · simpa only [Wide.uX, Nat.reduceLT, ↓reduceIte, Nat.reduceAdd, Nat.reduceSub] using He 1 (by decide)
    · simpa only [Wide.uX, Nat.reduceLT, ↓reduceIte, Nat.reduceAdd, Nat.reduceSub] using He 2 (by decide)
    · simpa only [Wide.uX, Nat.reduceLT, ↓reduceIte, Nat.reduceAdd, Nat.reduceSub] using He 3 (by decide)
  have re : Wide.Rd par0 geoS base e := ⟨⟨rd.scr.of_keepRegs ke (by decide), (ke.gpr _ (by decide)).trans rd.r10⟩, fun i hi => by
    rw [Ue'.word (fun w hw => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl <;> (simp only [geoS]; omega))
      (by simp only [geoS]; omega)]; exact rd.k i hi⟩
  have Uae : Unch base (setW ++ midW ++ passW ++ [(4096, 2112), (2752, 256)]) a.mem e.mem := Uad.trans Ue'
  refine WP.mono_syms (Sum4.sumT4_ok Sum4.wokS Sum4.sokS (by decide) (mul4 := VG.Impl.Fe48.X86_64.P384.mul4) rfl P384.Comb.ri_l (d := 7680)
    (by decide) (by decide) (by decide) re (rhoM_next ria Uae (by decide) (by decide)) Ha) fun t ⟨⟨kt, Ut⟩, Ht⟩ st => hc t ?_
  have CRd : P384.Comb.CR base d := ⟨Rd.scr, fun i hi => Rd.k i hi, Rd.r10⟩
  refine ⟨(CRd.next ke (by decide) Ue' (by decide)).next kt (by decide) Ut (by decide), ?_, ((Usd.trans Ue').trans Ut).cover (by decide),
    by rw [st, se, sd, sc', sb', sa], Ht⟩
  exact (((((ka.mono (by decide)).trans (kb.mono (by decide))).trans (kc.mono (by decide))).trans (kd.mono (by decide))).trans (ke.mono (by decide))).trans
    (kt.mono (by decide))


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

/-! ## The points -/

section
open VG.Spec.Weierstrass (onCurve)
variable {base T : Addr} {P : Spec.Weierstrass.Point Cv}

theorem xb_bits {B sh c h : Nat} (hc : c < 16) (hh : h < 2) :
    hLow (XB B sh) 6 4 (c + 16 * h) 0 = hLow B 6 4 c (sh + h) ∧ hTop (XB B sh) 6 4 (c + 16 * h) 0 = hTop B 6 4 c (sh + h) := by
  rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl
  · refine ⟨hornerS_congr fun j hj => ?_, ?_⟩
    · have hj : j < 5 := hj
      unfold hBitN; rw [XB_bit _ _ (by omega), ite_eq_left (by omega)]
      exact congrArg (fun q => (B.testBit q).toNat) (by omega)
    · unfold hTop; rw [XB_bit _ _ (by omega), ite_eq_left (by omega)]
      exact congrArg B.testBit (by omega)
  · refine ⟨hornerS_congr fun j hj => ?_, ?_⟩
    · have hj : j < 5 := hj
      unfold hBitN; rw [XB_bit _ _ (by omega), ite_eq_right (by omega)]
      exact congrArg (fun q => (B.testBit q).toNat) (by omega)
    · unfold hTop; rw [XB_bit _ _ (by omega), ite_eq_right (by omega)]
      exact congrArg B.testBit (by omega)

/-- What the table holds, by columns: entry `e` of comb `c` is `[hVal 6 4 c e]P`. -/
def TabRep (m : Mem) (T : Addr) (P : Spec.Weierstrass.Point Cv) : Prop :=
  ∀ c < 16, ∀ e < 32, Rep Cv (Fin.ofNat p (colsVal m T (3072 * c + 8 * e) 6)) (Fin.ofNat p (colsVal m T (3072 * c + 8 * e + 1536) 6)) 1 (zmul (hVal 6 4 c e) P)

/-- A half's entry of comb `c`: the digit of round `sh + h`. -/
theorem tent_rep {m : Mem} (hent : TabRep m T P) {B sh c h : Nat} (hc : c < 16) (hh : h < 2) :
    Rep Cv (tent m T (XB B sh) (c + 16 * h)).1 (tent m T (XB B sh) (c + 16 * h)).2 1 (zmul (hDig B 6 4 c (sh + h)) P) := by
  obtain ⟨l, t⟩ := xb_bits (B := B) (sh := sh) hc hh
  have hI : hIdx (XB B sh) 6 4 (c + 16 * h) 0 = hIdx B 6 4 c (sh + h) := by unfold hIdx; rw [l, t]
  have hm : (c + 16 * h) % 16 = c := by omega
  have r := hent c hc _ (hIdx_lt B 6 4 c (sh + h))
  unfold tent
  rw [hI, t, hm, hDig_eq (by decide)]
  cases hTop B 6 4 c (sh + h)
  · simp only [sgn, Bool.not_false, Bool.false_eq_true, ↓reduceIte, Int.neg_one_mul]
    rw [zmul_neg]
    exact r.negY
  · simp only [sgn, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Int.one_mul]
    exact r

/-- A step's mixed addition. -/
theorem nxt_inv (hC : Law Cv) (ha : AM3 Cv) (hO : PrimeOrder Cv) (hP : onCurve Cv P = true) (hP0 : P ≠ .infinity) {S d : Int}
    (u0 : ¬ (Cv.n : Int) ∣ S) (u1 : ¬ (Cv.n : Int) ∣ S - d) {A : J3 p} (hA : InvJ Cv A.X A.Y A.Z (zmul S P)) {e : Fin p × Fin p}
    (he : Rep Cv e.1 e.2 1 (zmul d P)) : InvJ Cv (nxt A e).X (nxt A e).Y (nxt A e).Z (zmul (S + d) P) := by
  have r := rep1 hC he
  have ne : zmul S P ≠ .affine e.1 e.2 := fun h => by
    rw [← r] at h
    exact u1 (Window5.zmul_dvd hC hO hP hP0 h)
  have on : onCurve Cv (Spec.Weierstrass.Point.affine e.1 e.2) = true := by rw [← r]; exact hC.onCurve_zmul hP _
  have := InvJ.madd hC ha (hC.onCurve_zmul hP _) on hA (hz_ne hC hO hP hP0 u0 hA) ne
  have e' := J3.next_eq (m := Cv.p) A e.1 e.2
  rw [← e', ← r, hC.add_zmul hP] at this
  exact this

/-- Steps `i` on of a half, each adding the entry its index names. -/
theorem iter_inv (hC : Law Cv) (ha : AM3 Cv) (hO : PrimeOrder Cv) (hP : onCurve Cv P = true) (hP0 : P ≠ .infinity) {m : Mem} {X h i0 : Nat}
    {S dg : Nat → Int} (hS : ∀ j, S (j + 1) = S j + dg j) (hE : ∀ j ≤ 15, Rep Cv (tent m T X (j + 16 * h)).1 (tent m T X (j + 16 * h)).2 1 (zmul (dg j) P))
    (hsafe : ∀ j, i0 ≤ j → j ≤ 15 → ¬ (Cv.n : Int) ∣ S j ∧ ¬ (Cv.n : Int) ∣ S j - dg j) :
    ∀ k i (st : J3 p × (Fin p × Fin p) × (Fin p × Fin p)), i0 ≤ i → i + k ≤ 16 → InvJ Cv st.1.X st.1.Y st.1.Z (zmul (S i) P) →
      (i ≤ 15 → st.2.1 = tent m T X (i + 16 * h)) → (i + 1 ≤ 15 → st.2.2 = tent m T X (i + 1 + 16 * h)) →
      InvJ Cv (iter m T X h k i st).1.X (iter m T X h k i st).1.Y (iter m T X h k i st).1.Z (zmul (S (i + k)) P)
  | 0, i, st, _, _, hA, _, _ => hA
  | k + 1, i, st, hi, hk, hA, h1, h2 => by
    have hn := nxt_inv hC ha hO hP hP0 (hsafe i hi (by omega)).1 (hsafe i hi (by omega)).2 hA (e := st.2.1) (by rw [h1 (by omega)]; exact hE i (by omega))
    rw [← hS] at hn
    have := iter_inv hC ha hO hP hP0 hS hE hsafe k (i + 1) (stp m T X h i st) (by omega) (by omega) hn (fun _ => h2 (by omega))
      (fun hi2 => by show (if i + 1 < 15 then tent m T X (i + 2 + 16 * h) else st.2.2) = _; rw [ite_eq_left (by omega)])
    rw [show i + 1 + k = i + (k + 1) by omega] at this
    exact this

/-- `[a]P` doubled twice. -/
theorem dbl2_inv (hC : Law Cv) (ha : AM3 Cv) (hP : onCurve Cv P = true) {a : Int} {A : J3 p} (hA : InvJ Cv A.X A.Y A.Z (zmul a P)) :
    InvJ Cv A.dbl.dbl.X A.dbl.dbl.Y A.dbl.dbl.Z (zmul (4 * a) P) := by
  have h1 := InvJ.dbl hC ha (hC.onCurve_zmul hP a) hA
  rw [hC.add_zmul hP] at h1
  have h2 := InvJ.dbl hC ha (hC.onCurve_zmul hP _) h1
  rw [hC.add_zmul hP, show a + a + (a + a) = 4 * a by omega] at h2
  exact h2

/-- What the mixed additions of half `h` need: before comb `j` of a round, the sum so far is no multiple of `n`, nor is it less comb `j`'s digit. -/
structure Safe4 (B h : Nat) : Prop where
  up1 : ∀ j, 1 ≤ j → j ≤ 15 → ¬ (Cv.n : Int) ∣ hPre B 6 4 (2 + h) j ∧ ¬ (Cv.n : Int) ∣ hPre B 6 4 (2 + h) j - hDig B 6 4 j (2 + h)
  up2 : ∀ j ≤ 15, ¬ (Cv.n : Int) ∣ 4 * hRound B 6 4 16 (2 + h) + hPre B 6 4 h j ∧
    ¬ (Cv.n : Int) ∣ 4 * hRound B 6 4 16 (2 + h) + hPre B 6 4 h j - hDig B 6 4 j h

/-- A half's accumulator after the passes is `[4 R_{2+h} + R_h]P`. -/
theorem accF_inv (hC : Law Cv) (ha : AM3 Cv) (hO : PrimeOrder Cv) (hP : onCurve Cv P = true) (hP0 : P ≠ .infinity) {m : Mem} (hent : TabRep m T P)
    {B h : Nat} (hh : h < 2) (hs : Safe4 B h) :
    InvJ Cv (accF m T B h).X (accF m T B h).Y (accF m T B h).Z (zmul (hHalf B 6 16 h) P) := by
  -- the first pass, from comb `0`'s entry
  have h0 : InvJ Cv (st0 m T (XB B 2) h).1.X (st0 m T (XB B 2) h).1.Y (st0 m T (XB B 2) h).1.Z (zmul (hPre B 6 4 (2 + h) 1) P) := by
    have r := tent_rep (B := B) (sh := 2) hent (c := 0) (by decide) hh
    rw [Nat.zero_add] at r
    have e : hPre B 6 4 (2 + h) 1 = hDig B 6 4 0 (2 + h) := by rw [hPre_succ]; exact Int.zero_add _
    rw [e, rep1 hC r]
    exact InvJ.affine hC _ _
  have p1 : InvJ Cv (iter m T (XB B 2) h 15 1 (st0 m T (XB B 2) h)).1.X (iter m T (XB B 2) h 15 1 (st0 m T (XB B 2) h)).1.Y
      (iter m T (XB B 2) h 15 1 (st0 m T (XB B 2) h)).1.Z (zmul (hPre B 6 4 (2 + h) (1 + 15)) P) :=
    iter_inv (h := h) (i0 := 1) hC ha hO hP hP0 (S := hPre B 6 4 (2 + h)) (dg := fun j => hDig B 6 4 j (2 + h)) (fun j => hPre_succ _ _ _ _ _)
      (fun j hj => tent_rep hent (by omega) hh) (fun j hj hj' => hs.up1 j hj hj') 15 1 _ (Nat.le_refl _) (by decide) h0 (fun _ => rfl) (fun _ => rfl)
  rw [show (1 : Nat) + 15 = 16 from rfl, show hPre B 6 4 (2 + h) 16 = hRound B 6 4 16 (2 + h) from rfl] at p1
  have q := dbl2_inv hC ha hP p1
  -- the second pass, from four times the first
  have p2 : InvJ Cv (iter m T (XB B 0) h 16 0 (st2 m T B h (st0 m T (XB B 2) h))).1.X (iter m T (XB B 0) h 16 0 (st2 m T B h (st0 m T (XB B 2) h))).1.Y
      (iter m T (XB B 0) h 16 0 (st2 m T B h (st0 m T (XB B 2) h))).1.Z (zmul (4 * hRound B 6 4 16 (2 + h) + hPre B 6 4 h (0 + 16)) P) :=
    iter_inv (h := h) (i0 := 0) hC ha hO hP hP0 (S := fun j => 4 * hRound B 6 4 16 (2 + h) + hPre B 6 4 h j) (dg := fun j => hDig B 6 4 j h)
      (fun j => by show _ + hPre B 6 4 h (j + 1) = _; rw [hPre_succ, Int.add_assoc])
      (fun j hj => by have := tent_rep (B := B) (sh := 0) hent (c := j) (by omega) hh; rw [Nat.zero_add] at this; exact this)
      (fun j _ hj' => hs.up2 j hj') 16 0 (st2 m T B h (st0 m T (XB B 2) h)) (Nat.le_refl _) (by decide)
      (by show InvJ Cv _ _ _ (zmul (4 * hRound B 6 4 16 (2 + h) + hPre B 6 4 h 0) P); rw [show hPre B 6 4 h 0 = 0 from rfl, Int.add_zero]; exact q)
      (fun _ => by show tent m T (XB B 0) (16 * h) = _; rw [Nat.zero_add])
      (fun _ => by show tent m T (XB B 0) (1 + 16 * h) = _; rw [Nat.zero_add])
  rw [show (0 : Nat) + 16 = 16 from rfl, show hPre B 6 4 h 16 = hRound B 6 4 16 h from rfl] at p2
  exact p2


/-! ## The sum -/

theorem n4 : 2 ^ (16 * 6 * 4) < 2 * Cv.n := by decide +kernel
theorem cn4 : 2 * P384.HComb.c0 + 1 + Cv.n = 2 ^ (16 * 6 * 4) := by decide +kernel
theorem n_odd4 : Cv.n % 2 = 1 := by decide +kernel

theorem sum_eq4 {n c k M : Nat} (hc : 2 * c + 1 + n = 2 ^ M) (hk : k < n) :
    2 * (((k + c) % 2 ^ M : Nat) : Int) + 1 - 2 ^ M = 2 * k - n := by
  rw [Nat.mod_eq_of_lt (by omega)]
  have := congrArg (fun x : Nat => (x : Int)) hc
  push_cast at this
  omega

theorem c0_eq : P384.HComb.c0 = VG.Proof.P384.hc64 := by decide +kernel

/-- Every half's additions are safe. -/
theorem safe4 (B : Nat) {h : Nat} : Safe4 B h :=
  ⟨fun j hj1 hj => ⟨(hamb4_up1 (B := B) (by decide) (by decide) n4 (2 + h) hj1 (by omega)).1, (hamb4_up1 (B := B) (by decide) (by decide) n4 (2 + h) hj1 (by omega)).2 (by omega)⟩,
    fun j hj => ⟨(hamb4_up2 (B := B) (by decide) (by decide) n4 (2 + h) h (j := j) (by omega)).1, (hamb4_up2 (B := B) (by decide) (by decide) n4 (2 + h) h (j := j) (by omega)).2 (by omega)⟩⟩

theorem half_ndvd (B h : Nat) : ¬ (Cv.n : Int) ∣ hHalf B 6 16 h := (hamb4_up2 (B := B) (by decide) (by decide) n4 (2 + h) h (j := 16) (Nat.le_refl _)).1

/-- The comb's sum, for `k` but `k₁` and `n - k₁`. -/
theorem sum4_ok (hC : Law Cv) (ha : AM3 Cv) (hO : PrimeOrder Cv) (hP : onCurve Cv P = true) (hP0 : P ≠ .infinity)
    (h2 : Spec.Weierstrass.add P P = Spec.Weierstrass.G Cv) (hn : Spec.Weierstrass.mul Cv.n P = .infinity) {k : Nat} (h0 : 0 < k) (h1 : k < Cv.n)
    (hk1 : k ≠ VG.Proof.P384.hk64) (hk2 : k ≠ Cv.n - VG.Proof.P384.hk64)
    {A0 A1 : J3 p} (hA : InvJ Cv A0.X A0.Y A0.Z (zmul (hHalf (k + P384.HComb.c0) 6 16 0) P)) (hB : InvJ Cv A1.X A1.Y A1.Z (zmul (hHalf (k + P384.HComb.c0) 6 16 1) P)) :
    InvJ Cv (A0.add A1.dbl).X (A0.add A1.dbl).Y (A0.add A1.dbl).Z (Spec.Weierstrass.mul k (Spec.Weierstrass.G Cv)) ∧ Spec.Weierstrass.mul k (Spec.Weierstrass.G Cv) ≠ .infinity := by
  have e2 : hHalf (k + P384.HComb.c0) 6 16 0 + 2 * hHalf (k + P384.HComb.c0) 6 16 1 = 2 * k - Cv.n := by
    rw [hamb4_two, hHi_zero]
    have c := cn4
    generalize 16 * 6 * 4 = M at c ⊢; exact sum_eq4 c h1
  have h4 : ¬ (Cv.n : Int) ∣ hHalf (k + P384.HComb.c0) 6 16 0 + 2 * hHalf (k + P384.HComb.c0) 6 16 1 := fun d => by
    rw [e2] at d
    have d' : (Cv.n : Int) ∣ 2 * k := by
      have := Int.dvd_add d (Int.dvd_refl (Cv.n : Int)); rwa [Int.sub_add_cancel] at this
    obtain ⟨m, hm⟩ := hdvd_two n_odd4 d'
    have : (0 : Int) < m := by
      rcases Int.lt_or_le 0 m with h | h
      · exact h
      · have := Int.mul_le_mul_of_nonneg_left h (Int.natCast_nonneg Cv.n); omega
    have := Int.mul_le_mul_of_nonneg_left (show (1 : Int) ≤ m by omega) (Int.natCast_nonneg Cv.n)
    omega
  have h3 : ¬ (Cv.n : Int) ∣ hHalf (k + P384.HComb.c0) 6 16 0 - 2 * hHalf (k + P384.HComb.c0) 6 16 1 := by
    rw [c0_eq]; exact VG.Proof.P384.hdiff64 h1 hk1 hk2
  have hs := hamb2_sum hC ha hO hP hP0 n_odd4 (half_ndvd _ 0) (half_ndvd _ 1) h3 h4 hA hB
  have hf : zmul (hHalf (k + P384.HComb.c0) 6 16 0 + 2 * hHalf (k + P384.HComb.c0) 6 16 1) P = Spec.Weierstrass.mul k (Spec.Weierstrass.G Cv) := by
    rw [hamb4_two, hHi_zero]
    have c := cn4
    generalize 16 * 6 * 4 = M at c ⊢
    have hM : 1 ≤ M := Nat.pos_of_ne_zero fun h => by subst h; have := n_odd4; rw [Nat.pow_zero] at c; omega
    rw [show P384.HComb.c0 = (2 ^ M - 1 - Cv.n) / 2 by omega]
    exact hamb_final hC hP h2 hn h1 (by omega) hM n_odd4
  refine ⟨hf ▸ hs, fun e => h4 ?_⟩
  have := Window5.zmul_dvd hC hO hP hP0 ((hf.trans e).trans (zmul_zero' P).symm)
  rwa [Int.sub_zero] at this

/-- The comb: `[k]G` for `k` at `KS`, but `k₁` and `n - k₁`. -/
theorem comb4_ok {M : Impl.Mont.Mod} (h : P384.Comb.MP M) {s : State} (hs : Scr s base 8192) (hM : ModOkW M 8192 p s.mem base) (hT : HTab4 base T s)
    (hent : TabRep s.mem T P) (hC : Law Cv) (ha : AM3 Cv) (hO : PrimeOrder Cv) (hP : onCurve Cv P = true) (hP0 : P ≠ .infinity)
    (h2 : Spec.Weierstrass.add P P = Spec.Weierstrass.G Cv) (hn : Spec.Weierstrass.mul Cv.n P = .infinity) {k : Nat} (hk : wordsVal s.mem base 1552 6 = k) :
    WP isa (comb4 M).inline s fun t => KeepRegs (powClob 6) s t ∧ Unch base fW4 s.mem t.mem ∧ ModOkW M 8192 p t.mem base ∧
      (∀ a ∈ [736, 784, 832], wordsVal t.mem base a 6 < p) ∧
      (0 < k → k < Cv.n → k ≠ VG.Proof.P384.hk64 → k ≠ Cv.n - VG.Proof.P384.hk64 →
        Rep Cv (P384.Comb.tm base t.mem 736) (P384.Comb.tm base t.mem 784) (P384.Comb.tm base t.mem 832) (Spec.Weierstrass.mul k (Spec.Weierstrass.G Cv))) := by
  have eB : Bk s.mem base = k + P384.HComb.c0 := by unfold Bk; rw [hk]
  refine WP.mono (comb4_out h hs hM hT) fun t ⟨kt, Ut, Mt, lt, R⟩ => ⟨kt, Ut, Mt, lt, fun h0 h1 hk1 hk2 => ?_⟩
  rw [eB] at R
  obtain ⟨hJ, hne⟩ := sum4_ok hC ha hO hP hP0 h2 hn h0 h1 hk1 hk2 (accF_inv hC ha hO hP hP0 hent (by decide) (safe4 _))
    (accF_inv hC ha hO hP hP0 hent (by decide) (safe4 _))
  exact R hC _ hJ hne

end

end VG.Proof.Fe48.X86_64.P384.HComb4
