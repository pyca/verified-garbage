module

public import VerifiedGarbage.Proof.Fe48.X86_64.P384C6Dig
public import VerifiedGarbage.Proof.Fe48.X86_64.P384C6End
public import VerifiedGarbage.Proof.Fe48.X86_64.P384C6Plane
public import VerifiedGarbage.Proof.Fe48.X86_64.P384EcdhWin
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import Mathlib.Tactic.Ring

-- separate module: the window's proof imports Mathlib's ring, which the exchange's modules must not import publicly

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
  rw [constsWords, List.getD_eq_getElem?_getD, List.getElem?_append_left (by
      rw [List.length_append, List.length_map, ← kwLitP_eq, selWords, List.length_map, List.length_range]; omega),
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
  rw [hs.rdi]; exact hs.wr.inRegions (Offset.contains_base _ h (by have := hs.nowrap; omega))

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

/-! ## The set-up: the static, the constants of the working space, the point and the masks -/

section Setup
open VG.Impl.Fe48.X86_64.P384Ecdh (cLo entryP)
open VG.Proof.Fe48.X86_64.P384Ecdh (entryP_ok eWP)
open VG.Proof.Fe48.X86_64.P384EcdhWin (cLo_ok kInit_ok keepRegs_lt hdS_carry hdS_lane setW ctxF parF)
open VG.Proof.Mont (wordsVal)

theorem setup6_ok {base T : Addr} {s : State} (hs : Scr s base 8192) (hC : ConstsAt base T s) {a b : Nat}
    (ha : a + 48 ≤ 8192) (ha' : 1408 ≤ a) (hb : b + 48 ≤ 8192) (hb' : 1408 ≤ b) :
    WP isa (.block (([.leaSym .r10 VG.Impl.Fe48.X86_64.P384EcdhWin.constsName] : List Instr) ++ cLo ++ entryP a b ++
      VG.Impl.Fe48.X86_64.LanesK.kInit)) s fun t =>
      Ctx parF t ∧ KOk kFix t ∧ t.gpr .r10 = T ∧
      HoldsS U 0 8 t P384Plane.entK (P384Plane.entV (Fin.ofNat Spec.P384.p (wordsVal s.mem base a 6))
        (Fin.ofNat Spec.P384.p (wordsVal s.mem base b 6)) (Fin.ofNat Spec.P384.p VG.Impl.Fe48.X86_64.P384.rInv)) ∧
      KeepRegs [.rax, .rcx, .rdx, .r8, .r9, .r10] s t ∧ t.syms = s.syms ∧ Unch base setW s.mem t.mem := by
  have hn := hs.nowrap
  simp only [List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono_syms (P384EcdhWin.pre_ok s) fun s₁ ⟨⟨t1, m1⟩, k1⟩ y1 => ?_
  have h1 := hs.of_keepRegs k1 (by decide)
  rw [WP.block_append_iff]
  refine WP.mono_syms (cLo_ok h1) fun s₂ ⟨⟨L1, L2, L3⟩, k2, O2⟩ y2 => ?_
  have h2 := h1.of_keepRegs k2 (by decide)
  rw [WP.block_append_iff]
  refine WP.mono_syms (entryP_ok h2 (by decide) ha (Or.inr ha') hb (Or.inr hb')) fun s₃ ⟨⟨E1, E2, O3⟩, k3⟩ y3 => ?_
  have h3 := h2.of_keepRegs k3 (by decide)
  refine WP.mono_syms (kInit_ok s₃) fun t ⟨l4, g4, kk⟩ y4 => ?_
  have k4 := keepRegs_lt l4 g4
  have ht := h3.of_keepRegs k4 (by decide)
  have mt : t.mem = s₃.mem := by obtain ⟨_, _, _, _, _, _, rfl, _⟩ := l4; rfl
  have dt : t.gpr .rdi = s₃.gpr .rdi := by obtain ⟨_, _, _, _, _, _, rfl, e⟩ := l4; exact e
  have K : KeepRegs [.rax, .rcx, .rdx, .r8, .r9, .r10] s t :=
    (((k1.mono (by decide)).trans (k2.mono (by decide))).trans (k3.mono (by decide))).trans (k4.mono (by decide))
  have yt : t.syms = s.syms := by rw [y4, y3, y2, y1]
  have r10 : t.gpr .r10 = T := by
    rw [g4 _ (by decide), k3.gpr _ (by decide), k2.gpr _ (by decide), t1, hC.sym]
  have U3 : Unch base [(640, 768)] s.mem s₂.mem := by rw [← m1]; exact O2
  have Ut : Unch base setW s.mem t.mem := by
    rw [mt]; exact (U3.trans O3).mono (by decide)
  have Ct : ConstsAt base T t := hC.unch yt (by rw [K.rd, K.wr]) Ut (by decide)
  have c2 {e : EntS} {x : Fin Spec.P384.p} (hb : Slot 0 8 eWP e.ent) (H : HdS U 0 8 s₂ e x) : HdS U 0 8 t e x :=
    P384EcdhWin.hdS_slot mt dt (by have := hb.1; exact this) (hdS_carry h2.rdi h3.rdi O3 hb H)
  have wa : wordsVal s₂.mem base a 6 = wordsVal s.mem base a 6 := by
    rw [O2.wordsVal (by intro w hw; simp only [List.mem_singleton] at hw; subst hw; omega) (by omega), m1]
  have wb : wordsVal s₂.mem base b 6 = wordsVal s.mem base b 6 := by
    rw [O2.wordsVal (by intro w hw; simp only [List.mem_singleton] at hw; subst hw; omega) (by omega), m1]
  rw [wa] at E1; rw [wb] at E2
  refine ⟨ctxF ht r10 Ct, kk, r10, ?_, K, yt, Ut⟩
  intro i hi
  match i, hi with
  | 0, _ => exact P384EcdhWin.hdS_slot mt dt (by decide) E1
  | 1, _ => exact P384EcdhWin.hdS_slot mt dt (by decide) E2
  | 2, _ => exact P384EcdhWin.hdS_slot mt dt (by decide) (hdS_lane h2.rdi h3.rdi O3 (by decide) (by decide) L2)
  | 3, _ => exact P384EcdhWin.hdS_slot mt dt (by decide) (hdS_lane h2.rdi h3.rdi O3 (by decide) (by decide) L3)
  | 4, _ => exact c2 (by decide) (L1 0 (by decide))
  | 5, _ => exact c2 (by decide) (L1 1 (by decide))
  | 6, _ => exact c2 (by decide) (L1 2 (by decide))
  | 7, _ => exact c2 (by decide) (L1 3 (by decide))
  | n + 8, h => exact absurd h (by show ¬ n + 8 < 8; omega)

end Setup

/-! ## The result, packed -/

section Final
open VG.Proof.Fe48.X86_64.P384EcdhWin (KW kw_vals hdS_ln)

/-- The last block: lanes 1, 0 and 2 of place 126 packed into `R`'s `x`, `y` and `z`. -/
theorem final6_ok {base : Addr} {s : State} (hs : Scr s base 8192) (hM : Mont.ModOkW KW.M 8192 Spec.P384.p s.mem base)
    {X Y Z : Fin Spec.P384.p} (H : ∀ l < 3, HdS U 0 8 s ⟨126, l, 1, 0⟩ ([Y, X, Z].getD l 0)) :
    WP isa (.block (VG.Impl.Fe48.X86_64.vzOut ++ VG.Impl.Fe48.X86_64.P384.pack KW.M 1 KW.R.x ++
      VG.Impl.Fe48.X86_64.P384.pack KW.M 0 KW.R.y ++ VG.Impl.Fe48.X86_64.P384.pack KW.M 2 KW.R.z)) s fun t =>
      KeepRegs [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14] s t ∧
      Unch base [(736, 48), (784, 48), (832, 48), (4048, 48)] s.mem t.mem ∧
      Mont.ModOkW KW.M 8192 Spec.P384.p t.mem base ∧
      (∀ x ∈ [KW.R.x, KW.R.y, KW.R.z], Mont.wordsVal t.mem base x 6 < Spec.P384.p) ∧
      Fin.ofNat Spec.P384.p (Mont.wordsVal t.mem base KW.R.x 6) = X ∧
      Fin.ofNat Spec.P384.p (Mont.wordsVal t.mem base KW.R.y 6) = Y ∧
      Fin.ofNat Spec.P384.p (Mont.wordsVal t.mem base KW.R.z 6) = Z := by
  obtain ⟨-, -, -, eRx, eRy, eRz, -, eN, eT, eMo, -⟩ := kw_vals
  have hn := hs.nowrap
  have L : ∀ l < 3, P384.ln base s.mem l < 2 * Spec.P384.p ∧
      Fin.ofNat Spec.P384.p (P384.ln base s.mem l) = [Y, X, Z].getD l 0 := fun l hl => hdS_ln hs.rdi (H l hl)
  rw [WP.block_append_iff, WP.block_append_iff, WP.block_append_iff]
  refine WP.mono (vzOut_ok s) fun b ⟨bm, kb⟩ => ?_
  have hb : Scr b base 8192 := hs.of_keepRegs kb (by decide)
  have lnb : ∀ l < 4, P384.ln base b.mem l = P384.ln base s.mem l := fun l _ => by rw [bm]
  have hMb : Mont.ModOkW KW.M 8192 Spec.P384.p b.mem base := by rw [bm]; exact hM
  have sep (o : Nat) (h1 : 112 ≤ o) (h2 : o + 48 ≤ 2240) : ∀ w ∈ [(o, 48), (4048, 48)], KW.M.mo + 8 * KW.M.n ≤ w.1 ∨
      w.1 + w.2 ≤ KW.M.mo := by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rw [eMo, eN]
    rcases hw with rfl | rfl <;> omega
  have hW (o : Nat) (h2 : o + 48 ≤ 2240) : ∀ w ∈ [(o, 48), (4048, 48)], w.1 + w.2 ≤ 2240 ∨ 3536 ≤ w.1 := by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> omega
  refine WP.mono (P384.pack_ok (M := KW.M) (m := Spec.P384.p) hb (by decide) eN hMb (by rw [eT]; decide) (l := 1)
    (o := KW.R.x) (by decide) (by rw [eRx]; decide) (by rw [eRx]; decide) (by rw [eMo, eRx]; decide)
    (by rw [lnb 1 (by decide)]; exact (L 1 (by decide)).1)) fun c ⟨c1, kc, Uc⟩ => ?_
  have hc : Scr c base 8192 := hb.of_keepRegs kc (by decide)
  have hMc := hMb.unch Uc (by rw [eRx]; exact sep 736 (by decide) (by decide)) hn
  refine WP.mono (P384.pack_ok (M := KW.M) (m := Spec.P384.p) hc (by decide) eN hMc (by rw [eT]; decide) (l := 0)
    (o := KW.R.y) (by decide) (by rw [eRy]; decide) (by rw [eRy]; decide) (by rw [eMo, eRy]; decide)
    (by rw [P384.ln_eq Uc (by rw [eRx]; exact hW 736 (by decide)) (by decide), lnb 0 (by decide)]
        exact (L 0 (by decide)).1)) fun d ⟨d1, kd, Ud⟩ => ?_
  have hd : Scr d base 8192 := hc.of_keepRegs kd (by decide)
  have hMd := hMc.unch Ud (by rw [eRy]; exact sep 784 (by decide) (by decide)) hn
  refine WP.mono (P384.pack_ok (M := KW.M) (m := Spec.P384.p) hd (by decide) eN hMd (by rw [eT]; decide) (l := 2)
    (o := KW.R.z) (by decide) (by rw [eRz]; decide) (by rw [eRz]; decide) (by rw [eMo, eRz]; decide)
    (by rw [P384.ln_eq Ud (by rw [eRy]; exact hW 784 (by decide)) (by decide),
          P384.ln_eq Uc (by rw [eRx]; exact hW 736 (by decide)) (by decide), lnb 2 (by decide)]
        exact (L 2 (by decide)).1)) fun e ⟨e1, ke, Ue⟩ => ?_
  have hMe := hMd.unch Ue (by rw [eRz]; exact sep 832 (by decide) (by decide)) hn
  rw [eRx] at Uc c1; rw [eRy] at Ud d1; rw [eRz] at Ue e1
  rw [P384.ln_eq Uc (hW 736 (by decide)) (by decide), lnb 0 (by decide)] at d1
  rw [P384.ln_eq Ud (hW 784 (by decide)) (by decide), P384.ln_eq Uc (hW 736 (by decide)) (by decide),
    lnb 2 (by decide)] at e1
  rw [lnb 1 (by decide)] at c1
  have cx : Mont.wordsVal e.mem base 736 6 = P384.ln base s.mem 1 % Spec.P384.p := by
    rw [Ue.wordsVal (by decide) (by omega), Ud.wordsVal (by decide) (by omega)]; exact c1
  have cy : Mont.wordsVal e.mem base 784 6 = P384.ln base s.mem 0 % Spec.P384.p := by
    rw [Ue.wordsVal (by decide) (by omega)]; exact d1
  have pp0 : 0 < Spec.P384.p := Nat.pos_of_neZero _
  have ofm (n : Nat) : Fin.ofNat Spec.P384.p (n % Spec.P384.p) = Fin.ofNat Spec.P384.p n := by
    apply Fin.ext; simp only [Fin.val_ofNat, Nat.mod_mod]
  refine ⟨(kb.mono (by decide)).trans (kc.trans (kd.trans ke)), ?_, hMe, ?_, ?_⟩
  · have U := Uc.trans (Ud.trans Ue)
    rw [bm] at U
    exact U.mono (by decide)
  · intro x hx
    simp only [eRx, eRy, eRz, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · rw [cx]; exact Nat.mod_lt _ pp0
    · rw [cy]; exact Nat.mod_lt _ pp0
    · rw [e1]; exact Nat.mod_lt _ pp0
  · rw [eRx, eRy, eRz, cx, cy, e1, ofm, ofm, ofm]
    exact ⟨(L 1 (by decide)).2, (L 0 (by decide)).2, (L 2 (by decide)).2⟩

end Final

/-! ## The phases over any `Fin m` equal to P-384's field -/

theorem fin_wpG {m : Nat} [NeZero m] (hm : m = Spec.P384.p) (I : Nat → Fin m) {s : State} (hc : Ctx parE s)
    (hk : KOk kFix s) (hH : HoldsS U 0 8 s fK0 I) :
    WP isa (steps finSteps).inlineAll s fun t => VsL parE s t ∧ Ctx parE t ∧ KOk kFix t ∧
      HoldsS U 0 8 t fK1 fun i => evF (envO I fO) (fS1.getD i []) := by
  cases hm; exact fin_wp I hc hk hH

theorem cp_wpG {m : Nat} [NeZero m] (hm : m = Spec.P384.p) (I : Nat → Fin m) {s : State} (hc : Ctx parCp s)
    (hk : KOk kFix s) (hH : HoldsS U 0 8 s fK1 I) :
    WP isa (steps [.lin [175] [⟨126, VG.Impl.Fe48.X86_64.P384Plane.idLanes 0⟩]]).inlineAll s fun t =>
      VsL parCp s t ∧ Ctx parCp t ∧ KOk kFix t ∧ HoldsS U 0 8 t cK1 I := by
  cases hm; exact cp_wp I hc hk hH

theorem init_wpG {m : Nat} [NeZero m] (hm : m = Spec.P384.p) (I : Nat → Fin m) {s : State} (hc : Ctx parI s)
    (hk : KOk kFix s) (hH : HoldsS U 0 8 s iK0 I) :
    WP isa (steps initSteps).inlineAll s fun t => VsL parI s t ∧ Ctx parI t ∧ KOk kFix t ∧
      HoldsS U 0 8 t iK1 fun i => evF (envO I iO) (iS1.getD i []) := by
  cases hm; exact init_wp I hc hk hH

theorem setOne_okG {m : Nat} [NeZero m] (hm : m = Spec.P384.p) {base : Addr} {s : State} (hs : Scr s base 8192) :
    WP isa (.block setOne) s fun t => (∀ k < 4, HdS U 0 8 t (cE k) (([0, 0, 0, 1] : List (Fin m)).getD k 0)) ∧
      KeepRegs [.rax] s t ∧ VG.Proof.Weierstrass.Unch base [(896, 256)] s.mem t.mem := by
  cases hm; exact setOne_ok hs

theorem final6_okG {m : Nat} [NeZero m] (hm : m = Spec.P384.p) {base : Addr} {s : State} (hs : Scr s base 8192)
    (hM : Mont.ModOkW P384EcdhWin.KW.M 8192 Spec.P384.p s.mem base)
    {X Y Z : Fin m} (H : ∀ l < 3, HdS U 0 8 s ⟨126, l, 1, 0⟩ ([Y, X, Z].getD l 0)) :
    WP isa (.block (VG.Impl.Fe48.X86_64.vzOut ++ VG.Impl.Fe48.X86_64.P384.pack P384EcdhWin.KW.M 1 P384EcdhWin.KW.R.x ++
      VG.Impl.Fe48.X86_64.P384.pack P384EcdhWin.KW.M 0 P384EcdhWin.KW.R.y ++
      VG.Impl.Fe48.X86_64.P384.pack P384EcdhWin.KW.M 2 P384EcdhWin.KW.R.z)) s fun t =>
      KeepRegs [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14] s t ∧
      Unch base [(736, 48), (784, 48), (832, 48), (4048, 48)] s.mem t.mem ∧
      Mont.ModOkW P384EcdhWin.KW.M 8192 Spec.P384.p t.mem base ∧
      (∀ x ∈ [P384EcdhWin.KW.R.x, P384EcdhWin.KW.R.y, P384EcdhWin.KW.R.z], Mont.wordsVal t.mem base x 6 < Spec.P384.p) ∧
      Fin.ofNat m (Mont.wordsVal t.mem base P384EcdhWin.KW.R.x 6) = X ∧
      Fin.ofNat m (Mont.wordsVal t.mem base P384EcdhWin.KW.R.y 6) = Y ∧
      Fin.ofNat m (Mont.wordsVal t.mem base P384EcdhWin.KW.R.z 6) = Z := by
  cases hm; exact final6_ok hs hM H

/-! ## What every phase keeps -/

/-- The registers every phase keeps, and the regions. -/
def kL : List Reg := [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .rbx]

structure Fr (s₀ s : State) : Prop where
  gpr : ∀ r, r ∉ kL → s.gpr r = s₀.gpr r
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr

theorem Fr.trans {s₀ s₁ s₂ : State} (h : Fr s₀ s₁) (h' : Fr s₁ s₂) : Fr s₀ s₂ :=
  ⟨fun r hr => (h'.gpr r hr).trans (h.gpr r hr), h'.rd.trans h.rd, h'.wr.trans h.wr⟩

theorem scr_of {r : Reg} (h : r ∉ kL) : scr r = false ∧ r ≠ .rbx := by
  revert h; cases r <;> decide

theorem Fr.of_vs {P : Par} {s t : State} (h : VsL P s t) : Fr s t :=
  ⟨fun r hr => h.gpr r (scr_of hr).1, h.rd, h.wr⟩

theorem Fr.of_keep {L : List Reg} {s t : State} (h : KeepRegs L s t) (hL : ∀ r ∈ L, r ∈ kL) : Fr s t :=
  ⟨fun r hr => h.gpr r fun m => hr (hL r m), h.rd, h.wr⟩

/-- The working space, the static and its address in `r10`. -/
structure St (base T : Addr) (s : State) : Prop where
  scr : Scr s base 8192
  cs : ConstsAt base T s
  r10 : s.gpr .r10 = T

theorem St.step {base T : Addr} {s t : State} (h : St base T s) (hd : t.gpr .rdi = s.gpr .rdi)
    (h10 : t.gpr .r10 = s.gpr .r10) (hrd : t.rd = s.rd) (hwr : t.wr = s.wr) (hy : t.syms = s.syms)
    {W : List (Nat × Nat)} (hU : Unch base W s.mem t.mem) (hW : ∀ w ∈ W, w.1 + w.2 ≤ 8192) : St base T t :=
  ⟨⟨hd.trans h.scr.rdi, hwr ▸ h.scr.wr, h.scr.nowrap⟩, h.cs.unch hy (by rw [hrd, hwr]) hU hW, h10.trans h.r10⟩

theorem St.ctx {base T : Addr} {s : State} (h : St base T s) : Ctx P384EcdhWin.parF s :=
  P384EcdhWin.ctxF h.scr h.r10 h.cs

/-! ## The chain, its end and the result -/

section Back
open Spec.Weierstrass VG.Proof.Weierstrass VG.Proof.Weierstrass.Step5r4
open VG.Proof.Fe48.X86_64.P384EcdhWin (KW kw_vals hdS_carry combV curve_p)
open VG.Proof.Weierstrass.X86_64 (tmv)
open Fin.CommRing

/-- The chain's elements and the scale's two elements after it, as the end's inputs. -/
def ext2 {m : Nat} (I : Nat → Fin m) (a b : Fin m) (i : Nat) : Fin m := if i < 16 then I i else if i = 16 then a else b

theorem qc_ext {C : Curve} {S : Fe C} {P : Point C} {e : Nat → Nat → Int} {E : Nat → Fe C × Fe C} {k : Nat}
    {I : Nat → Fe C} (a b : Fe C) (h : QC S P e E k I) : QC S P e E k fun i => ext2 I a b i := by
  simpa only [QC, ext2, Nat.reduceLT, ↓reduceIte] using h

theorem fK0_eq : ∀ i < 18, fK0.getD i .zero =
    if i < 16 then chK.getD i .zero else if i = 16 then ⟨92, 0, 1, 0⟩ else ⟨68, 0, 1, 0⟩ := by decide

theorem holds_fK0 {m : Nat} [NeZero m] {s : State} {I : Nat → Fin m} {a b : Fin m} (H : HoldsS U 0 8 s chK I)
    (ha : HdS U 0 8 s ⟨92, 0, 1, 0⟩ a) (hb : HdS U 0 8 s ⟨68, 0, 1, 0⟩ b) : HoldsS U 0 8 s fK0 (ext2 I a b) := by
  intro i hi
  have hi' : i < 18 := hi
  rw [fK0_eq i hi']
  unfold ext2
  by_cases h1 : i < 16
  · simp only [h1, ↓reduceIte]; exact H i h1
  · by_cases h2 : i = 16
    · subst h2; simpa using ha
    · simp only [h1, h2, ↓reduceIte]; exact hb

theorem cK1_eq : ∀ l < 4, cK1.getD l .zero = ⟨126, l, 1, 0⟩ := by decide

theorem fS1_eq {m : Nat} [NeZero m] (E : Nat → Fin m) : ∀ l < 4, evF E (fS1.getD l []) = E (76 + l) := by
  intro l hl
  rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3) with rfl | rfl | rfl | rfl <;> exact evF_one _ _

theorem ri_ne {m R : Nat} [NeZero m] {ri : Fin m} (h : Fin.ofNat m R * ri = 1) {Z : Fin m} (hZ : Z ≠ 0) :
    Z * ri ≠ 0 := fun e => hZ (by
  calc Z = Z * (Fin.ofNat m R * ri) := by rw [h, mul_one]
    _ = (Z * ri) * Fin.ofNat m R := by ring
    _ = 0 := by rw [e, zero_mul])

/-- From the chain's start to the packed result: `acc 64` times `P`, in Montgomery's form. -/
theorem back_ok {base T : Addr} {s : State} {P : Point Spec.P384.curve} {B : Nat → Bool}
    (hL : Law Spec.P384.curve) (hO : PrimeOrder Spec.P384.curve) (hP : onCurve Spec.P384.curve P = true)
    (hP0 : P ≠ .infinity)
    (hT : St base T s) (hM : Mont.ModOkW KW.M 8192 Spec.P384.p s.mem base) (hk : KOk kFix s)
    {X N : Nat → Fe Spec.P384.curve} (hF : Fix s X N) {I : Nat → Fe Spec.P384.curve} (hH : HoldsS U 0 8 s chK I)
    {S : Fe Spec.P384.curve} (hS : S ≠ 0)
    (hq : QK S P (eB B) (fun c => entOf X N (dg s c)) 0 I)
    (hE : ∀ c < 64, TEnt S (entOf X N (dg s c)).1 (entOf X N (dg s c)).2 (zmul (col (eB B) c) P))
    (hFs : HdS U 0 8 s ⟨92, 0, 1, 0⟩ S) (hFc : HdS U 0 8 s ⟨68, 0, 1, 0⟩ (S * S * S)) :
    WP isa (.seq chain.inlineAll (.seq (steps finSteps).inlineAll
      (.seq (steps [.lin [175] [⟨126, VG.Impl.Fe48.X86_64.P384Plane.idLanes 0⟩]]).inlineAll
      (.block (VG.Impl.Fe48.X86_64.vzOut ++ VG.Impl.Fe48.X86_64.P384.pack KW.M 1 KW.R.x ++
        VG.Impl.Fe48.X86_64.P384.pack KW.M 0 KW.R.y ++ VG.Impl.Fe48.X86_64.P384.pack KW.M 2 KW.R.z))))) s
      fun s' => Fr s s' ∧ Unch base combV s.mem s'.mem ∧ Mont.ModOkW KW.M 8192 Spec.P384.p s'.mem base ∧
        (∀ x ∈ [KW.R.x, KW.R.y, KW.R.z], Mont.wordsVal s'.mem base x 6 < Spec.P384.p) ∧
        (¬ (Spec.P384.curve.n : Int) ∣ acc (eB B) 64 →
          Rep Spec.P384.curve (tmv Spec.P384.curve 6 base s' KW.R.x) (tmv Spec.P384.curve 6 base s' KW.R.y)
            (tmv Spec.P384.curve 6 base s' KW.R.z) (zmul (acc (eB B) 64) P)) := by
  obtain ⟨-, -, -, eRx, eRy, eRz, -, eN, -, eMo, -⟩ := kw_vals
  have hn := hT.scr.nowrap
  have h2 : (2 : Fe Spec.P384.curve) ≠ 0 := fun h => absurd (congrArg Fin.val h) (by decide +kernel)
  -- the chain
  refine WP.seq (WP.mono_syms (chain_ptsK curve_p hL hO h2 hP hP0 (sgnOk_eB B) (by decide +kernel) (by decide +kernel)
    hS hE (selSep_of hT.scr hT.r10 hT.cs) hF
    (Ctx.zs (P := P384EcdhWin.parF) (zs := zCh) (by decide) (by decide) hT.ctx) hk hH hq)
    fun w ⟨_, CW, cw, kw, I', HW, QW⟩ yw => ?_)
  have dw : w.gpr .rdi = base := CW.rdi.trans hT.scr.rdi
  have Uw : Unch base zCh s.mem w.mem := by rw [← hT.scr.rdi]; exact CW.mem
  have Tw : St base T w := hT.step CW.rdi (CW.gpr .r10 rfl (by decide)) CW.rd CW.wr yw Uw (by decide)
  have Fw : HdS U 0 8 w ⟨92, 0, 1, 0⟩ S := hdS_carry hT.scr.rdi dw Uw (by decide) hFs
  have Gw : HdS U 0 8 w ⟨68, 0, 1, 0⟩ (S * S * S) := hdS_carry hT.scr.rdi dw Uw (by decide) hFc
  -- the end
  refine WP.seq (WP.mono_syms (fin_wpG curve_p (ext2 I' S (S * S * S))
    (Ctx.zs (P := P384EcdhWin.parF) (zs := zF) (by decide) (by decide) Tw.ctx) kw (holds_fK0 HW Fw Gw))
    fun v ⟨Vv, _, kv, Hv⟩ yv => ?_)
  have Uv : Unch base zF w.mem v.mem := by rw [← dw]; exact Vv.mem
  have Tv : St base T v := Tw.step Vv.rdi (Vv.gpr .r10 rfl) Vv.rd Vv.wr yv Uv (by decide)
  -- the copy
  refine WP.seq (WP.mono_syms (cp_wpG curve_p _ (Ctx.zs (P := P384EcdhWin.parF) (zs := zC) (by decide) (by decide) Tv.ctx)
    kv Hv) fun u ⟨Vu, _, _, Hu⟩ yu => ?_)
  have Uu : Unch base zC v.mem u.mem := by rw [← Tv.scr.rdi]; exact Vu.mem
  have Tu : St base T u := Tv.step Vu.rdi (Vu.gpr .r10 rfl) Vu.rd Vu.wr yu Uu (by decide)
  -- the packing
  have U3 : Unch base (zCh ++ zF ++ zC) s.mem u.mem := (Uw.trans Uv).trans Uu
  have hMu : Mont.ModOkW KW.M 8192 Spec.P384.p u.mem base := hM.unch U3 (by rw [eMo, eN]; decide) hn
  refine WP.mono (final6_okG curve_p (X := envO (ext2 I' S (S * S * S)) fO 77) (Y := envO (ext2 I' S (S * S * S)) fO 76)
    (Z := envO (ext2 I' S (S * S * S)) fO 78) Tu.scr hMu fun l hl => ?_) fun s' ⟨K', U', M', L', ex, ey, ez⟩ => ?_
  · have h := Hu l (by simp only [cK1, List.length_cons, List.length_nil]; omega)
    rw [cK1_eq l (by omega)] at h; beta_reduce at h; rw [fS1_eq _ l (by omega)] at h
    rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2) with rfl | rfl | rfl <;> exact h
  refine ⟨((⟨fun r hr => CW.gpr r (scr_of hr).1 (scr_of hr).2, CW.rd, CW.wr⟩ : Fr s w).trans (Fr.of_vs Vv)).trans ((Fr.of_vs Vu).trans (Fr.of_keep K' (by decide))),
    (U3.trans U').cover (by decide), M', L', fun hK => ?_⟩
  obtain ⟨xR, yR, hR, hZ, hX, hY⟩ := fin_pts hL h2 hS (qc_ext S (S * S * S) (QW.2 hK)) (by simp [ext2])
    (by simp [ext2])
  have hR1 := mul_rinv (m := Spec.P384.curve.p) (unitMod_pow_two (m := Spec.P384.curve.p) (by decide +kernel) (64 * 6))
  rw [hR]
  unfold tmv toM
  rw [ex, ey, ez]
  refine ⟨ri_ne hR1 hZ, ?_, ?_⟩
  · rw [hX]; ring
  · rw [hY]; ring

end Back

/-! ## From the table to the chain -/

section Mid
open Spec.Weierstrass VG.Proof.Weierstrass VG.Proof.Weierstrass.Step5r4
open VG.Proof.Fe48.X86_64.P384EcdhWin (KW kw_vals hdS_carry combV curve_p)
open VG.Proof.Weierstrass.X86_64 (tmv)
open Fin.CommRing

theorem k45_of {s : State} (h : KOk kFix s) : K45 s := fun q hq => by
  obtain ⟨-, a⟩ := h .k4 4 rfl
  obtain ⟨-, b⟩ := h .k5 8 rfl
  rw [a q hq, b q hq]
  rcases (by omega : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3) with rfl | rfl | rfl | rfl <;> decide

theorem unch_out0 {W : Addr} {m m' : Mem} (h : Out W 2240 8 m m') : Unch W [(2240, 256)] m m' := by
  intro x hx
  apply h x
  have h1 : (x - W).toNat < 2240 ∨ 2240 + 256 ≤ (x - W).toNat := hx (2240, 256) (List.mem_singleton_self _)
  have := W.isLt
  have := x.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat] at h1 ⊢
  omega

theorem dg_unch {s t : State} {zs : List (Nat × Nat)} (hd : t.gpr .rdi = s.gpr .rdi)
    (hm : Unch (s.gpr .rdi) zs s.mem t.mem) (hz : ∀ w ∈ zs, MK + 64 ≤ w.1 ∨ w.1 + w.2 ≤ MK) {c : Nat} (hc : c < 64) :
    dg t c = dg s c := by
  unfold dg
  rw [hd, hm.byte (d := MK + c) (fun w hw => by have := hz w hw; omega) (by simp only [MK]; omega)]

theorem tab_unch {m : Nat} [NeZero m] {base : Addr} {s t : State} {zs : List (Nat × Nat)} (hs : s.gpr .rdi = base)
    (ht : t.gpr .rdi = base) (hm : Unch base zs s.mem t.mem)
    (hz : ∀ i < 32, Slot 0 8 zs (tX i).ent ∧ Slot 0 8 zs (tN i).ent)
    {X N : Nat → Fin m} (hT : Tab s X N) : Tab t X N := fun i hi =>
  ⟨hdS_carry hs ht hm (hz i hi).1 (hT i hi).1, hdS_carry hs ht hm (hz i hi).2 (hT i hi).2⟩

/-- The places the middle writes before the chain. -/
def zM : List (Nat × Nat) := [(896, 256), (2240, 256)] ++ zI

theorem zM_tab : ∀ i < 32, Slot 0 8 zM (tX i).ent ∧ Slot 0 8 zM (tN i).ent := by decide

theorem zM_cv : ∀ w ∈ zM, ∃ w' ∈ combV, w'.1 ≤ w.1 ∧ w.1 + w.2 ≤ w'.1 + w'.2 := by decide

theorem zM_mk : ∀ w ∈ zM, MK + 64 ≤ w.1 ∨ w.1 + w.2 ≤ MK := by decide

theorem tK16_q : tK16.getD 64 .zero = ⟨68, 0, 1, 0⟩ ∧ tK16.getD 68 .zero = ⟨92, 0, 1, 0⟩ ∧
    tK16.getD 72 .zero = ⟨167, 0, 1, 0⟩ ∧ tK16.getD 76 .zero = ⟨159, 0, 1, 0⟩ := by decide

theorem iK0_c : ∀ k < 4, iK0.getD (k + 2) .zero = cE k := by decide

theorem post_of {base : Addr} {s s1 s2 s3 s' : State} {A B R : Prop} (F1 : Fr s s1) (F2 : Fr s1 s2) (F3 : Fr s2 s3)
    (UM : Unch base zM s.mem s3.mem) (h : Fr s3 s' ∧ Unch base combV s3.mem s'.mem ∧ A ∧ B ∧ R) :
    Fr s s' ∧ Unch base combV s.mem s'.mem ∧ A ∧ B ∧ R := by
  obtain ⟨F', U', a, b, r⟩ := h
  refine ⟨F1.trans (F2.trans (F3.trans F')), (UM.trans U').cover fun w hw => ?_, a, b, r⟩
  rcases List.mem_append.1 hw with hw | hw
  · exact zM_cv w hw
  · exact ⟨w, hw, Nat.le_refl _, Nat.le_refl _⟩

/-- The first lookup's inputs: the constants' four lanes and `2 P`. -/
def jIn {m : Nat} [NeZero m] (a b : Fin m) (i : Nat) : Fin m := [0, 0, 0, 0, 0, 1, a, b].getD i 0

/-- From the table's results to the packed result: the constants, the first lookup, the chain's start and the rest. -/
theorem mid_ok {base T : Addr} {s : State} {P : Point Spec.P384.curve} {B : Nat → Bool}
    (hL : Law Spec.P384.curve) (hO : PrimeOrder Spec.P384.curve) (hP : onCurve Spec.P384.curve P = true)
    (hP0 : P ≠ .infinity)
    (hT : St base T s) (hM : Mont.ModOkW KW.M 8192 Spec.P384.p s.mem base) (hk : KOk kFix s)
    (hD : ∀ c < 64, dg s c = dgv B c)
    {y : Nat → Fe Spec.P384.curve} (hH : HoldsS U 0 8 s tK16 y) {S : Fe Spec.P384.curve} (hS : S ≠ 0)
    (hE : ∀ i < 32, TEnt S (y (tXq.getD i 0)) (y (tNq.getD i 0)) (zmul (entM i) P))
    (hSc : Sc S (y qSx) (y qSy) (zmul 2 P)) (hFs : y qFsc = S) (hFc : y qFc = S * S * S) :
    WP isa (.seq (.block setOne) (.seq (lookup [.mov32 .rcx (.imm 63)] 2240) (.seq (steps initSteps).inlineAll
      (.seq chain.inlineAll (.seq (steps finSteps).inlineAll
      (.seq (steps [.lin [175] [⟨126, VG.Impl.Fe48.X86_64.P384Plane.idLanes 0⟩]]).inlineAll
      (.block (VG.Impl.Fe48.X86_64.vzOut ++ VG.Impl.Fe48.X86_64.P384.pack KW.M 1 KW.R.x ++
        VG.Impl.Fe48.X86_64.P384.pack KW.M 0 KW.R.y ++ VG.Impl.Fe48.X86_64.P384.pack KW.M 2 KW.R.z)))))))) s
      fun s' => Fr s s' ∧ Unch base combV s.mem s'.mem ∧ Mont.ModOkW KW.M 8192 Spec.P384.p s'.mem base ∧
        (∀ x ∈ [KW.R.x, KW.R.y, KW.R.z], Mont.wordsVal s'.mem base x 6 < Spec.P384.p) ∧
        (¬ (Spec.P384.curve.n : Int) ∣ acc (eB B) 64 →
          Rep Spec.P384.curve (tmv Spec.P384.curve 6 base s' KW.R.x) (tmv Spec.P384.curve 6 base s' KW.R.y)
            (tmv Spec.P384.curve 6 base s' KW.R.z) (zmul (acc (eB B) 64) P)) := by
  obtain ⟨-, -, -, -, -, -, -, eN, -, eMo, -⟩ := kw_vals
  have hn := hT.scr.nowrap
  have hd0 := hT.scr.rdi
  obtain ⟨q64, q68, q72, q76⟩ := tK16_q
  have hX : HdS U 0 8 s ⟨159, 0, 1, 0⟩ (y qSx) := by have h := hH 76 (by decide); rw [q76] at h; exact h
  have hY : HdS U 0 8 s ⟨167, 0, 1, 0⟩ (y qSy) := by have h := hH 72 (by decide); rw [q72] at h; exact h
  have hFs' : HdS U 0 8 s ⟨92, 0, 1, 0⟩ S := by have h := hH 68 (by decide); rw [q68] at h; rw [← hFs]; exact h
  have hFc' : HdS U 0 8 s ⟨68, 0, 1, 0⟩ (S * S * S) := by
    have h := hH 64 (by decide); rw [q64] at h; rw [← hFc]; exact h
  have hTb := tab_of hH
  -- the constant 1
  refine WP.seq (WP.mono_syms (P384EcdhWin.WP.kregC (by decide) (setOne_okG curve_p hT.scr)) fun s1 ⟨⟨H1, K1, U1⟩, k1⟩ y1 => ?_)
  have d1 : s1.gpr .rdi = base := (K1.gpr .rdi (by decide)).trans hd0
  have T1 : St base T s1 := hT.step (K1.gpr .rdi (by decide)) (K1.gpr .r10 (by decide)) K1.rd K1.wr y1 U1 (by decide)
  have kk1 : KOk kFix s1 := fun k m e => by rw [k1]; exact hk k m e
  -- the first lookup
  have dg1 : ∀ c < 64, dg s1 c = dgv B c := fun c hc => by
    rw [dg_unch (K1.gpr .rdi (by decide)) (by rw [hd0]; exact U1) (by decide) hc, hD c hc]
  obtain ⟨dv, -⟩ := col_ent hE B 63
  refine WP.seq (WP.mono (look0_ok (inRW T1.scr (by simp only [MK]; omega)) (by rw [dg1 63 (by decide)]; exact dv)
    (selOk_of T1.r10 T1.cs) (k45_of kk1) (limbRd_of T1.scr (by decide))) fun s2 ⟨r2, w2, y2, k2, g2, e2, O2, v2⟩ => ?_)
  have dd2 : s2.gpr .rdi = s1.gpr .rdi := g2 .rdi rfl
  have U2 : Unch base [(2240, 256)] s1.mem s2.mem := by rw [← d1]; exact unch_out0 O2
  have T2 : St base T s2 := T1.step dd2 (g2 .r10 rfl) r2 w2 y2 U2 (by decide)
  have kk2 : KOk kFix s2 := fun k m e => by
    have h7 : k ≠ .k7 := by rintro rfl; simp only [kFix, kmOf, reduceCtorEq, ↓reduceIte] at e
    rw [k2 k h7]; exact kk1 k m e
  have U01 : Unch (s.gpr .rdi) [(896, 256)] s.mem s1.mem := by rw [hd0]; exact U1
  have dd1 : s1.gpr .rdi = s.gpr .rdi := K1.gpr .rdi (by decide)
  have J1 : ∀ i < 8, 2 ≤ i → HdS U 0 8 s1 (iK0.getD i .zero) (jIn (y qSy) (y qSx) i) := by
    intro i hi h2
    rcases (by omega : i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with rfl | rfl | rfl | rfl | rfl | rfl
    · exact H1 0 (by decide)
    · exact H1 1 (by decide)
    · exact H1 2 (by decide)
    · exact H1 3 (by decide)
    · exact hdS_carry hd0 d1 U1 (by decide) hY
    · exact hdS_carry hd0 d1 U1 (by decide) hX
  have H2 := look0_hold dd2 O2 v2 (by rw [dg1 63 (by decide)]; exact dv) (I := jIn (y qSy) (y qSx))
    J1 rfl (tab_unch hd0 d1 U1 (by decide) hTb)
  have d2 : s2.gpr .rdi = base := dd2.trans d1
  -- the chain's start
  refine WP.seq (WP.mono_syms (init_wpG curve_p _
    (Ctx.zs (P := P384EcdhWin.parF) (zs := zI) (by decide) (by decide) T2.ctx) kk2 H2) fun s3 ⟨V3, _, k3, H3⟩ y3 => ?_)
  have U3 : Unch base zI s2.mem s3.mem := by rw [← d2]; exact V3.mem
  have T3 : St base T s3 := T2.step V3.rdi (V3.gpr .r10 rfl) V3.rd V3.wr y3 U3 (by decide)
  have d3 : s3.gpr .rdi = base := V3.rdi.trans d2
  have UM : Unch base zM s.mem s3.mem := ((U1.trans U2).trans U3).cover (by decide)
  have dg3 : ∀ c < 64, dg s3 c = dgv B c := fun c hc => by
    rw [dg_unch (d3.trans hd0.symm) (by rw [hd0]; exact UM) zM_mk hc, hD c hc]
  have hF : Fix s3 (fun i => y (tXq.getD i 0)) (fun i => y (tNq.getD i 0)) :=
    ⟨selOk_of T3.r10 T3.cs, tab_unch hd0 d3 UM zM_tab hTb, limbRd_of T3.scr (by decide), k45_of k3,
      fun c hc => ⟨by rw [dg3 c hc]; exact (col_ent hE B c).1, inRW T3.scr (by simp only [MK]; omega)⟩⟩
  have hq := qc0 (e := eB B) (E := fun c => entOf (fun i => y (tXq.getD i 0)) (fun i => y (tNq.getD i 0)) (dg s3 c))
    (fun i => if i = 0 then (entOf (fun i => y (tXq.getD i 0)) (fun i => y (tNq.getD i 0)) (dg s1 63)).1
      else if i = 1 then (entOf (fun i => y (tXq.getD i 0)) (fun i => y (tNq.getD i 0)) (dg s1 63)).2
      else jIn (y qSy) (y qSx) i) rfl rfl rfl
    (by simp only [↓reduceIte]; rw [dg1 63 (by decide), dg3 63 (by decide)])
    (by simp only [Nat.one_ne_zero, ↓reduceIte]; rw [dg1 63 (by decide), dg3 63 (by decide)]) hSc
  have BM := hM.unch UM (by rw [eMo, eN]; decide) hn
  have BS := start_holds H3
  have BE : ∀ c < 64, TEnt S (entOf (fun i => y (tXq.getD i 0)) (fun i => y (tNq.getD i 0)) (dg s3 c)).1
      (entOf (fun i => y (tXq.getD i 0)) (fun i => y (tNq.getD i 0)) (dg s3 c)).2 (zmul (col (eB B) c) P) :=
    fun c hc => by rw [dg3 c hc]; exact (col_ent hE B c).2
  have B1 := hdS_carry hd0 d3 UM (by decide) hFs'
  have B2 := hdS_carry hd0 d3 UM (by decide) hFc'
  have BK := back_ok hL hO hP hP0 T3 BM k3 hF BS hS ⟨hq.2.2.2.2.1, fun _ => hq⟩ BE B1 B2
  exact WP.mono BK fun s' h => post_of (Fr.of_keep K1 (by decide)) ⟨fun r hr => g2 r (scr_of hr).1, r2, w2⟩
    (Fr.of_vs V3) UM h

end Mid

/-! ## The front: the digits, the set-up, the plane and the table -/

section Front
open Spec.Weierstrass VG.Proof.Weierstrass VG.Proof.Weierstrass.Step5r4
open VG.Proof.Fe48.X86_64.P384EcdhWin (KW kw_vals hdS_carry combV curve_p ConstsAt setW parF movq_ok)
open VG.Proof.Weierstrass.X86_64 (tmv)
open VG.Proof.Fe48.X86_64.P384Plane (entPS)
open Fin.CommRing

theorem setup6_okG {m : Nat} [NeZero m] (hm : m = Spec.P384.p) {base T : Addr} {s : State} (hs : Scr s base 8192)
    (hC : ConstsAt base T s) {a b : Nat} (ha : a + 48 ≤ 8192) (ha' : 1408 ≤ a) (hb : b + 48 ≤ 8192) (hb' : 1408 ≤ b) :
    WP isa (.block (([.leaSym .r10 VG.Impl.Fe48.X86_64.P384EcdhWin.constsName] : List Instr) ++
      VG.Impl.Fe48.X86_64.P384Ecdh.cLo ++ VG.Impl.Fe48.X86_64.P384Ecdh.entryP a b ++
      VG.Impl.Fe48.X86_64.LanesK.kInit)) s fun t =>
      Ctx parF t ∧ KOk kFix t ∧ t.gpr .r10 = T ∧
      HoldsS U 0 8 t P384Plane.entK (P384Plane.entV (Fin.ofNat m (Mont.wordsVal s.mem base a 6))
        (Fin.ofNat m (Mont.wordsVal s.mem base b 6)) (Fin.ofNat m VG.Impl.Fe48.X86_64.P384.rInv)) ∧
      KeepRegs [.rax, .rcx, .rdx, .r8, .r9, .r10] s t ∧ t.syms = s.syms ∧ Unch base setW s.mem t.mem := by
  cases hm; exact setup6_ok hs hC ha ha' hb hb'

theorem c6plane_okG {m : Nat} [NeZero m] (hm : m = Spec.P384.p) {X Y Ri : Fin m} {s₀ : State} (hc : Ctx parS s₀)
    (hk : KOk kFix s₀) (hE : HoldsS U 0 8 s₀ P384Plane.entK (P384Plane.entV X Y Ri)) :
    WP isa Impl.Fe48.X86_64.P384C6.plane.inlineAll s₀ fun s =>
      PF s₀ s ∧ HoldsS U 0 8 s (svPre 7) (svVal (entPS (X * Ri) (Y * Ri))) := by
  cases hm; exact c6plane_ok hc hk hE

/-- What the window needs of its plane's phase `pl`: `c6plane_ok`'s result, in the window's static. -/
def PlaneOk (pl : Prog isa) : Prop :=
  ∀ {base T : Addr} {X Y Ri : Fin Spec.P384.p} {s₀ : State}, St base T s₀ → Ctx parS s₀ → KOk kFix s₀ →
    HoldsS U 0 8 s₀ P384Plane.entK (P384Plane.entV X Y Ri) → WP isa pl.inlineAll s₀ fun s =>
      PF s₀ s ∧ HoldsS U 0 8 s (svPre 7) (svVal (entPS (X * Ri) (Y * Ri)))

theorem plane_ok : PlaneOk Impl.Fe48.X86_64.P384C6.plane := fun _ hc hk hE => c6plane_ok hc hk hE

theorem PlaneOk.G {pl : Prog isa} (h : PlaneOk pl) {m : Nat} [NeZero m] (hm : m = Spec.P384.p) {base T : Addr}
    {X Y Ri : Fin m} {s₀ : State} (hT : St base T s₀) (hc : Ctx parS s₀) (hk : KOk kFix s₀)
    (hE : HoldsS U 0 8 s₀ P384Plane.entK (P384Plane.entV X Y Ri)) :
    WP isa pl.inlineAll s₀ fun s => PF s₀ s ∧ HoldsS U 0 8 s (svPre 7) (svVal (entPS (X * Ri) (Y * Ri))) := by
  cases hm; exact h hT hc hk hE

theorem setC_okG {m : Nat} [NeZero m] (hm : m = Spec.P384.p) {base : Addr} {s : State} (hs : Scr s base 8192) :
    WP isa (.block setC) s fun t => (∀ k < 4, HdS U 0 8 t (cE k) ([0, 0, 0, Fin.ofNat m inv24].getD k 0)) ∧
      KeepRegs [.rax] s t ∧ VG.Proof.Weierstrass.Unch base [(896, 256)] s.mem t.mem := by
  cases hm; exact setC_ok hs

theorem tbl_runG {m : Nat} [NeZero m] (hm : m = Spec.P384.p) {s : State} (hc : Ctx parT s) (hk : KOk kFix s)
    {I : Nat → Fin m} (hH : HoldsS U 0 8 s tK0 I) :
    WP isa (steps tblSteps).inlineAll s fun t => VsL parT s t ∧ Ctx parT t ∧ KOk kFix t ∧
      HoldsS U 0 8 t tK16 fun i => evF (envO I tO) (tS16.getD i []) :=
  tbl_run hm hc hk hH

/-- The point's coordinates, out of Montgomery's form. -/
theorem pt_xy {C : Curve} {P : Point C} (hP0 : P ≠ .infinity) {R px py pz : Nat} (hR : UnitMod C.p R)
    (hpt : Rep C (toM C.p R px) (toM C.p R py) (toM C.p R pz) P) (hpz : toM C.p R pz = 1) {ri : Fe C}
    (hri : Fin.ofNat C.p R * ri = 1) : Fin.ofNat C.p px * ri = ptX P ∧ Fin.ofNat C.p py * ri = ptY P := by
  have k1 : Fin.ofNat C.p R * rinv C.p R = 1 := mul_rinv hR
  have e : ri = rinv C.p R := by
    generalize Fin.ofNat C.p R = a at k1 hri
    generalize rinv C.p R = b at k1 ⊢
    grind
  subst e
  cases P with
  | infinity => exact absurd rfl hP0
  | affine x y =>
    obtain ⟨_, hx, hy⟩ := hpt
    rw [hpz, Lean.Grind.Semiring.mul_one] at hx hy
    exact ⟨hx, hy⟩

/-- The scalar the digits make: `k - (2^384 - 2^65)`. -/
theorem scal6 {k n : Nat} (hk1 : k % 2 = 1) (hk2 : 2 ^ 384 - 2 ^ 65 < k) (hk3 : k < 2 ^ 384 - 2 ^ 65 + n)
    (hn : n ≤ 2 ^ 384) :
    OddWin.oq 78 k % 2 ^ 384 < 2 ^ (64 * 6) ∧
      2 * ((OddWin.oq 78 k % 2 ^ 384 : Nat) : Int) + 1 - (V5 * 18446744073709551616 - 36893488147419103232) =
        ((k - (2 ^ 384 - 2 ^ 65) : Nat) : Int) := by
  have e32 : (32 : Nat) ^ 78 = 2 ^ 384 * 64 := by
    rw [show (32 : Nat) = 2 ^ 5 from rfl, ← pow_mul, show 5 * 78 = 384 + 6 from rfl, pow_add]
    exact congrArg (2 ^ 384 * ·) (by decide : (2 : Nat) ^ 6 = 64)
  have hV : V5 * 18446744073709551616 = ((2 ^ 384 : Nat) : Int) := by unfold V5; decide +kernel
  have h65 : (2 : Nat) ^ 65 = 36893488147419103232 := by decide
  have h66 : 2 ^ 66 ≤ 2 ^ 384 := pow_le_pow_right₀ (by decide) (by decide)
  have e6 : (2 : Nat) ^ (64 * 6) = 2 ^ 384 := by rw [show 64 * 6 = 384 from rfl]
  rw [hV, VG.Proof.Weierstrass.OddWin.oq, e32, e6, h65]
  rw [h65] at hk2 hk3
  generalize (2 : Nat) ^ 384 = N at hk2 hk3 hn h66 ⊢
  rw [show (k + (N * 64 - 1)) / 2 = (k - 1) / 2 + N * 32 by omega, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (by omega)]
  refine ⟨by omega, by omega⟩

theorem svN_pow : ∀ j < 7, (((2 ^ svN.getD j 0 : Nat)) : Int) = [1, 2, V1, V2, V3, V4, V5].getD j 0 := by
  intro j hj
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6) with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    decide +kernel

theorem tK0_eq : ∀ i < 32, tK0.getD i .zero = if i < 28 then (svPre 7).getD i .zero else cE (i - 28) := by decide

theorem tK0_len : tK0.length = 32 := by decide

theorem svPre_len : (svPre 7).length = 28 := by decide

theorem svPre_c : ∀ i < 28, Slot 0 8 [(896, 256)] ((svPre 7).getD i .zero).ent := by decide

/-- The places the front writes after the digits. -/
def zF6 : List (Nat × Nat) := setW ++ zS ++ [(896, 256)] ++ zT

theorem zF6_mk : ∀ w ∈ zF6, MK + 64 ≤ w.1 ∨ w.1 + w.2 ≤ MK := by decide

theorem zF6_sz : ∀ w ∈ [(MK, 64)] ++ zF6, w.1 + w.2 ≤ 8192 := by decide

theorem zF6_cv : ∀ w ∈ [(MK, 64)] ++ zF6, ∃ w' ∈ combV, w'.1 ≤ w.1 ∧ w.1 + w.2 ≤ w'.1 + w'.2 := by decide

theorem di_unch {ub : Nat} {B : Nat → Bool} {base : Addr} {s₀ s : State} {c : Nat} (h : DI ub B base s₀ s c) :
    Unch base [(MK, c)] s₀.mem s.mem := fun x hx => by
  have hx := hx _ (List.mem_singleton_self _)
  have e : base + BitVec.ofNat 64 (Mont.ofs base x) = x := by
    simp only [Mont.ofs, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [BitVec.add_comm, BitVec.sub_add_cancel]
  rw [← e]
  exact h.unch _ (BitVec.isLt _) (by dsimp only at hx; omega)

theorem post_of6 {base : Addr} {s s1 s' : State} {A B R R' : Prop} (F1 : Fr s s1)
    (UM : Unch base ([(MK, 64)] ++ zF6) s.mem s1.mem) (hR : R → R')
    (h : Fr s1 s' ∧ Unch base combV s1.mem s'.mem ∧ A ∧ B ∧ R) :
    Fr s s' ∧ Unch base combV s.mem s'.mem ∧ A ∧ B ∧ R' := by
  obtain ⟨F', U', a, b, r⟩ := h
  refine ⟨F1.trans F', (UM.trans U').cover fun w hw => ?_, a, b, hR r⟩
  rcases List.mem_append.1 hw with hw | hw
  · exact zF6_cv w hw
  · exact ⟨w, hw, Nat.le_refl _, Nat.le_refl _⟩

theorem dg_lt (B : Nat → Bool) (c : Nat) : dgv B c < 64 := (dg_ent _ _ _ _ _ _).1

theorem keep_pow {s₀ s s' : State} (k₀ : KeepRegs [.rsi] s s₀) (F : Fr s₀ s') :
    KeepRegs (VG.Proof.Weierstrass.X86_64.powClob 6) s s' := by
  refine ⟨fun r hr => ?_, F.rd.trans k₀.rd, F.wr.trans k₀.wr⟩
  have h : r ∉ kL ∧ r ∉ [Reg.rsi] := by
    revert hr; cases r <;> decide
  rw [F.gpr r h.1, k₀.gpr r h.2]

end Front

/-! ## The window -/

section Win
open Spec.Weierstrass VG.Proof.Weierstrass VG.Proof.Weierstrass.Step5r4
open VG.Proof.Fe48.X86_64.P384EcdhWin (KW kw_vals hdS_carry combV curve_p ConstsAt setW parF movq_ok)
open VG.Proof.Weierstrass.X86_64 (tmv JacWinFixedO)
open VG.Proof.Fe48.X86_64.P384Plane (entPS)
open Fin.CommRing

/-- The window's multiple of `P` is `k - (2^384 - 2^65)` for the scalars it is for. -/
theorem scal_rep {C : Curve} {P : Point C} {Q : Point C → Prop} {k : Nat} (hn : C.n ≤ 2 ^ 384)
    (hR : ¬ (C.n : Int) ∣ acc (eB fun t => (OddWin.oq 78 k).testBit t) 64 →
      Q (zmul (acc (eB fun t => (OddWin.oq 78 k).testBit t) 64) P)) :
    k % 2 = 1 ∧ 2 ^ 384 - 2 ^ 65 < k ∧ k < 2 ^ 384 - 2 ^ 65 + C.n → Q (mul (k - (2 ^ 384 - 2 ^ 65)) P) := by
  rintro ⟨hk1, hk2, hk3⟩
  obtain ⟨hu, he⟩ := scal6 hk1 hk2 hk3 hn
  have hacc := acc_bits hu (B := fun t => (OddWin.oq 78 k).testBit t) fun t ht => by
    rw [Nat.testBit_mod_two_pow]; simp only [ht, decide_true, Bool.true_and]
  rw [he] at hacc
  rw [← zmul_natCast, ← hacc]
  refine hR fun hd => ?_
  rw [hacc, Int.natCast_dvd_natCast] at hd
  exact absurd (Nat.le_of_dvd (by omega) hd) (by omega)

/-- The six-base comb with the plane's phase `pl`: `k - (2^384 - 2^65)` times `P`, in Montgomery's Jacobian form
at `KW.R`, for an odd `k` in `(2^384 - 2^65, 2^384 - 2^65 + n)`. -/
theorem c6win_okG {pl : Prog isa} (hpl : PlaneOk pl) {base T : Addr} {s : State} {P : Point Spec.P384.curve} {k : Nat}
    (hL : Law Spec.P384.curve) (hO : PrimeOrder Spec.P384.curve) (hA : AM3 Spec.P384.curve)
    (hs : Scr s base 8192) (hC : ConstsAt base T s) (hM : Mont.ModOkW KW.M 8192 Spec.P384.p s.mem base)
    (hF : JacWinFixedO KW Spec.P384.curve base s P k) (hP : onCurve Spec.P384.curve P = true) :
    WP isa (combWinG pl KW).inlineAll s fun s' => KeepRegs (VG.Proof.Weierstrass.X86_64.powClob 6) s s' ∧
      Unch base combV s.mem s'.mem ∧ Mont.ModOkW KW.M 8192 Spec.P384.p s'.mem base ∧
      (∀ x ∈ [KW.R.x, KW.R.y, KW.R.z], Mont.wordsVal s'.mem base x 6 < Spec.P384.p) ∧
      (k % 2 = 1 ∧ 2 ^ 384 - 2 ^ 65 < k ∧ k < 2 ^ 384 - 2 ^ 65 + Spec.P384.curve.n →
        Rep Spec.P384.curve (tmv Spec.P384.curve 6 base s' KW.R.x) (tmv Spec.P384.curve 6 base s' KW.R.y)
          (tmv Spec.P384.curve 6 base s' KW.R.z) (mul (k - (2 ^ 384 - 2 ^ 65)) P)) := by
  obtain ⟨ePx, ePy, -, -, -, -, eBt, eN, -, eMo, eJ⟩ := kw_vals
  have hn := hs.nowrap
  have hP0 : P ≠ .infinity := hF.ne_infinity hL
  show WP isa (.seq (.block [.movqR .rsi .xmm10]) (.seq (digits KW.bits)
    (.seq (.block ([.leaSym .r10 VG.Impl.Fe48.X86_64.P384EcdhWin.constsName] ++ VG.Impl.Fe48.X86_64.P384Ecdh.cLo ++
      VG.Impl.Fe48.X86_64.P384Ecdh.entryP KW.P.x KW.P.y ++ VG.Impl.Fe48.X86_64.LanesK.kInit))
    (.seq pl.inlineAll (.seq (.block setC) (.seq (steps tblSteps).inlineAll
    (.seq (.block setOne) (.seq (lookup [.mov32 .rcx (.imm 63)] 2240) (.seq (steps initSteps).inlineAll
      (.seq chain.inlineAll (.seq (steps finSteps).inlineAll
      (.seq (steps [.lin [175] [⟨126, VG.Impl.Fe48.X86_64.P384Plane.idLanes 0⟩]]).inlineAll
      (.block (VG.Impl.Fe48.X86_64.vzOut ++ VG.Impl.Fe48.X86_64.P384.pack KW.M 1 KW.R.x ++
        VG.Impl.Fe48.X86_64.P384.pack KW.M 0 KW.R.y ++ VG.Impl.Fe48.X86_64.P384.pack KW.M 2 KW.R.z)))))))))))))) s _
  -- the output's pointer
  refine WP.seq (WP.mono_syms (movq_ok s) fun s₀ ⟨m₀, k₀⟩ y₀ => ?_)
  have hs₀ : Scr s₀ base 8192 := hs.of_keepRegs k₀ (by decide)
  have hC₀ : ConstsAt base T s₀ := hC.unch y₀ (by rw [k₀.rd, k₀.wr]) (W := []) (fun x _ => by rw [m₀]) (by decide)
  have hM₀ : Mont.ModOkW KW.M 8192 Spec.P384.p s₀.mem base := by rw [m₀]; exact hM
  -- the digits
  have hR : ∀ t < 384, InRegions (s₀.rd ++ s₀.wr) (s₀.gpr .rdi + BitVec.ofNat 64 (KW.bits + t)) 1 := fun t ht =>
    inRW hs₀ (by rw [eBt]; omega)
  have hMb : ∀ t < 384, s₀.mem (s₀.gpr .rdi + BitVec.ofNat 64 (KW.bits + t)) =
      if (OddWin.oq 78 k).testBit t then 1 else 0 := fun t ht => by
    have := hF.bits t (by rw [eJ]; omega)
    rw [eJ] at this
    rw [m₀, hs₀.rdi]; exact this
  have hW : ∀ c < 64, InRegions s₀.wr (s₀.gpr .rdi + BitVec.ofNat 64 (MK + c)) 1 := fun c hc =>
    inW hs₀ (by simp only [MK]; omega)
  refine WP.seq (WP.mono_syms (digits_ok (ub := KW.bits) (B := fun t => (OddWin.oq 78 k).testBit t)
    (by rw [eBt]; decide) (by rw [eBt]; decide) hR hMb hW) fun s₁ D₁ y₁ => ?_)
  have U₁ : Unch base [(MK, 64)] s₀.mem s₁.mem := by rw [← hs₀.rdi]; exact di_unch D₁
  have h₁ : Scr s₁ base 8192 := ⟨D₁.rdi.trans hs₀.rdi, D₁.keep.2.2 ▸ hs₀.wr, hn⟩
  have C₁ : ConstsAt base T s₁ := hC₀.unch y₁ (by rw [D₁.keep.2.1, D₁.keep.2.2]) U₁ (by decide)
  have F₁ : Fr s₀ s₁ := ⟨fun r hr => D₁.keep.1 r (by revert hr; cases r <;> decide), D₁.keep.2.1, D₁.keep.2.2⟩
  have dg₁ : ∀ c < 64, dg s₁ c = dgv (fun t => (OddWin.oq 78 k).testBit t) c := fun c hc => by
    unfold dg
    rw [D₁.rdi, D₁.done c hc, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := dg_lt (fun t => (OddWin.oq 78 k).testBit t) c; omega)]
  -- the set-up
  have wx : Mont.wordsVal s₁.mem base KW.P.x 6 = Mont.wordsVal s.mem base KW.P.x 6 := by
    rw [U₁.wordsVal (by rw [ePx]; decide) (by rw [ePx]; omega), m₀]
  have wy : Mont.wordsVal s₁.mem base KW.P.y 6 = Mont.wordsVal s.mem base KW.P.y 6 := by
    rw [U₁.wordsVal (by rw [ePy]; decide) (by rw [ePy]; omega), m₀]
  refine WP.seq (WP.mono_syms (setup6_okG curve_p h₁ C₁ (a := KW.P.x) (b := KW.P.y) (by rw [ePx]; decide)
    (by rw [ePx]; decide) (by rw [ePy]; decide) (by rw [ePy]; decide)) fun s₂ ⟨c₂, k₂, r₂, E₂, K₂, y₂, U₂⟩ _ => ?_)
  have h₂ : Scr s₂ base 8192 := h₁.of_keepRegs K₂ (by decide)
  have C₂ : ConstsAt base T s₂ := C₁.unch y₂ (by rw [K₂.rd, K₂.wr]) U₂ (by decide)
  have T₂ : St base T s₂ := ⟨h₂, C₂, r₂⟩
  -- the plane
  refine WP.seq (WP.mono_syms (hpl.G curve_p T₂ (Ctx.zs (P := parF) (zs := zS) (by decide) (by decide) c₂) k₂ E₂)
    fun s₃ ⟨F₃, H₃⟩ y₃ => ?_)
  have U₃ : Unch base zS s₂.mem s₃.mem := by rw [← h₂.rdi]; exact F₃.mem
  have T₃ : St base T s₃ := T₂.step (F₃.gpr .rdi rfl (by decide)) (F₃.gpr .r10 rfl (by decide)) F₃.rd F₃.wr y₃ U₃
    (by decide)
  -- the constants
  refine WP.seq (WP.mono_syms (P384EcdhWin.WP.kregC (by decide) (setC_okG curve_p T₃.scr))
    fun s₄ ⟨⟨H₄, K₄, U₄⟩, e₄⟩ y₄ => ?_)
  have T₄ : St base T s₄ := T₃.step (K₄.gpr .rdi (by decide)) (K₄.gpr .r10 (by decide)) K₄.rd K₄.wr y₄ U₄ (by decide)
  have kk₄ : KOk kFix s₄ := fun k m e => by rw [e₄]; exact F₃.kk k m e
  -- the point
  have hpt := hF.pt
  have hpz := hF.pz
  rw [eN] at hpt hpz
  obtain ⟨hx, hy⟩ := pt_xy hP0 (R := 2 ^ (64 * 6)) (px := Mont.wordsVal s.mem base KW.P.x 6)
    (py := Mont.wordsVal s.mem base KW.P.y 6) (pz := Mont.wordsVal s.mem base KW.P.z 6)
    (unitMod_pow_two (m := Spec.P384.curve.p) (by decide +kernel) (64 * 6)) hpt hpz
    (ri := Fin.ofNat Spec.P384.curve.p VG.Impl.Fe48.X86_64.P384.rInv) (Fin.ext (by decide +kernel))
  rw [wx, wy, hx, hy] at H₃
  -- the table's inputs
  have HT : HoldsS U 0 8 s₄ tK0 fun i => if i < 28 then svVal (entPS (ptX P) (ptY P)) i
      else ([0, 0, 0, Fin.ofNat Spec.P384.curve.p inv24] : List (Fe Spec.P384.curve)).getD (i - 28) 0 := by
    intro i hi
    rw [tK0_len] at hi
    rw [tK0_eq i hi]
    by_cases h : i < 28
    · simp only [h, ↓reduceIte]
      exact hdS_carry T₃.scr.rdi T₄.scr.rdi U₄ (svPre_c i h) (H₃ i (by rw [svPre_len]; exact h))
    · simp only [h, ↓reduceIte]
      exact H₄ (i - 28) (by omega)
  -- the table
  refine WP.seq (WP.mono_syms (tbl_runG curve_p (Ctx.zs (P := parF) (zs := zT) (by decide) (by decide) T₄.ctx) kk₄ HT)
    fun s₅ ⟨V₅, _, k₅, H₅⟩ y₅ => ?_)
  have U₅ : Unch base zT s₄.mem s₅.mem := by rw [← T₄.scr.rdi]; exact V₅.mem
  have T₅ : St base T s₅ := T₄.step V₅.rdi (V₅.gpr .r10 rfl) V₅.rd V₅.wr y₅ U₅ (by decide)
  have UF : Unch base zF6 s₁.mem s₅.mem := ((U₂.trans U₃).trans U₄).trans U₅
  have U15 : Unch base ([(MK, 64)] ++ zF6) s₀.mem s₅.mem := U₁.trans UF
  have hD : ∀ c < 64, dg s₅ c = dgv (fun t => (OddWin.oq 78 k).testBit t) c := fun c hc => by
    rw [dg_unch (T₅.scr.rdi.trans h₁.rdi.symm) (by rw [h₁.rdi]; exact UF) zF6_mk hc, dg₁ c hc]
  have F₅ : Fr s₀ s₅ := F₁.trans ((Fr.of_keep K₂ (by decide)).trans
    ((⟨fun r hr => F₃.gpr r (scr_of hr).1 (scr_of hr).2, F₃.rd, F₃.wr⟩ : Fr s₂ s₃).trans
    ((Fr.of_keep K₄ (by decide)).trans (Fr.of_vs V₅))))
  -- the table's points
  have hG := VG.Proof.Fe48.X86_64.P384EcdhWin.gen_of hO hP hP0 (by decide +kernel) (by decide +kernel)
  have hSv : ∀ j < 7, ∃ (c : Chain Spec.P384.curve) (kk : Fe Spec.P384.curve), c.Ok ∧
      PlaneSt c (svVal (entPS (ptX P) (ptY P)) (4 * j)) (svVal (entPS (ptX P) (ptY P)) (4 * j + 1))
        (svVal (entPS (ptX P) (ptY P)) (4 * j + 2)) (svVal (entPS (ptX P) (ptY P)) (4 * j + 3)) kk ∧
      zmul ([1, 2, V1, V2, V3, V4, V5].getD j 0) P = .affine c.x0 c.y0 := fun j hj => by
    rw [← svN_pow j hj]; exact sv_pts hL hA hG hj
  obtain ⟨z, hz, hE, hSc, hFs, hFc⟩ := tbl_pts hL hO hP hP0 (by decide +kernel) hA
    (fun h => absurd (congrArg Fin.val h) (by decide +kernel)) (fun h => absurd (congrArg Fin.val h) (by decide +kernel))
    (fun i => if i < 28 then svVal (entPS (ptX P) (ptY P)) i
      else ([0, 0, 0, Fin.ofNat Spec.P384.curve.p inv24] : List (Fe Spec.P384.curve)).getD (i - 28) 0)
    rfl rfl rfl (by show (24 : Fe Spec.P384.curve) * Fin.ofNat Spec.P384.curve.p inv24 = 1
                    exact Fin.ext (by decide +kernel)) (hSv 0 (by decide)) (hSv 1 (by decide)) (hSv 2 (by decide))
    (hSv 3 (by decide)) (hSv 4 (by decide)) (hSv 5 (by decide)) (hSv 6 (by decide))
  -- the rest
  refine WP.mono (mid_ok hL hO hP hP0 T₅ (hM₀.unch U15 (by rw [eMo, eN]; decide) hn) k₅ hD H₅ hz hE hSc hFs hFc)
    fun s' h => ?_
  obtain ⟨F', U', M', L', R'⟩ := post_of6 F₅ U15 (scal_rep (Q := fun X => Rep Spec.P384.curve
    (tmv Spec.P384.curve 6 base s' KW.R.x) (tmv Spec.P384.curve 6 base s' KW.R.y) (tmv Spec.P384.curve 6 base s' KW.R.z) X)
    (by decide +kernel)) h
  exact ⟨keep_pow k₀ F', by rw [← m₀]; exact U', M', L', R'⟩

/-- `c6win_okG` with the 256-bit doublings. -/
theorem c6win_ok {base T : Addr} {s : State} {P : Point Spec.P384.curve} {k : Nat}
    (hL : Law Spec.P384.curve) (hO : PrimeOrder Spec.P384.curve) (hA : AM3 Spec.P384.curve)
    (hs : Scr s base 8192) (hC : ConstsAt base T s) (hM : Mont.ModOkW KW.M 8192 Spec.P384.p s.mem base)
    (hF : JacWinFixedO KW Spec.P384.curve base s P k) (hP : onCurve Spec.P384.curve P = true) :
    WP isa (combWin KW).inlineAll s fun s' => KeepRegs (VG.Proof.Weierstrass.X86_64.powClob 6) s s' ∧
      Unch base combV s.mem s'.mem ∧ Mont.ModOkW KW.M 8192 Spec.P384.p s'.mem base ∧
      (∀ x ∈ [KW.R.x, KW.R.y, KW.R.z], Mont.wordsVal s'.mem base x 6 < Spec.P384.p) ∧
      (k % 2 = 1 ∧ 2 ^ 384 - 2 ^ 65 < k ∧ k < 2 ^ 384 - 2 ^ 65 + Spec.P384.curve.n →
        Rep Spec.P384.curve (tmv Spec.P384.curve 6 base s' KW.R.x) (tmv Spec.P384.curve 6 base s' KW.R.y)
          (tmv Spec.P384.curve 6 base s' KW.R.z) (mul (k - (2 ^ 384 - 2 ^ 65)) P)) :=
  c6win_okG plane_ok hL hO hA hs hC hM hF hP

theorem combE_eq : VG.Impl.Ecdh.X86_64.combE = 2 ^ 384 - 2 ^ 65 := by decide +kernel

/-- `c6win_okG` for any curve equal to P-384's, so that its points keep their type. -/
theorem combWin_okCG {pl : Prog isa} (hpl : PlaneOk pl) {C : Spec.Weierstrass.Curve} (hCe : C = Spec.P384.curve)
    {base T : Addr} {s : State} {P : Spec.Weierstrass.Point C} {k : Nat}
    (hL : Weierstrass.Law C) (hO : Weierstrass.PrimeOrder C) (hA : Weierstrass.AM3 C)
    (hs : Mont.X86_64.Scr s base 8192) (hC : ConstsAt base T s) (hM : Mont.ModOkW KW.M 8192 C.p s.mem base)
    (hF : Weierstrass.X86_64.JacWinFixedO KW C base s P k)
    (hP : Spec.Weierstrass.onCurve C P = true) :
    WP isa (Impl.Fe48.X86_64.P384C6.combWinG pl KW).inlineAll s fun s' =>
      Mont.X86_64.KeepRegs (Weierstrass.X86_64.powClob KW.M.n) s s' ∧
      Weierstrass.Unch base combV s.mem s'.mem ∧ Mont.ModOkW KW.M 8192 C.p s'.mem base ∧
      (∀ x ∈ [KW.R.x, KW.R.y, KW.R.z], Mont.wordsVal s'.mem base x KW.M.n < C.p) ∧
      (k % 2 = 1 ∧ VG.Impl.Ecdh.X86_64.combE < k ∧ k < VG.Impl.Ecdh.X86_64.combE + C.n →
        Weierstrass.Rep C (Weierstrass.X86_64.tmv C KW.M.n base s' KW.R.x)
          (Weierstrass.X86_64.tmv C KW.M.n base s' KW.R.y)
          (Weierstrass.X86_64.tmv C KW.M.n base s' KW.R.z) (Spec.Weierstrass.mul (k - VG.Impl.Ecdh.X86_64.combE) P)) := by
  subst hCe
  have hp := VG.Proof.Fe48.X86_64.P384EcdhWin.curve_p
  have h6 : KW.M.n = 6 := rfl
  rw [hp] at hM ⊢
  rw [h6, combE_eq]
  exact c6win_okG hpl hL hO hA hs hC hM hF hP

/-- `combWin_okCG` with the 256-bit doublings. -/
theorem combWin_okC {C : Spec.Weierstrass.Curve} (hCe : C = Spec.P384.curve) {base T : Addr} {s : State}
    {P : Spec.Weierstrass.Point C} {k : Nat}
    (hL : Weierstrass.Law C) (hO : Weierstrass.PrimeOrder C) (hA : Weierstrass.AM3 C)
    (hs : Mont.X86_64.Scr s base 8192) (hC : ConstsAt base T s) (hM : Mont.ModOkW KW.M 8192 C.p s.mem base)
    (hF : Weierstrass.X86_64.JacWinFixedO KW C base s P k)
    (hP : Spec.Weierstrass.onCurve C P = true) :
    WP isa (Impl.Fe48.X86_64.P384C6.combWin KW).inlineAll s fun s' =>
      Mont.X86_64.KeepRegs (Weierstrass.X86_64.powClob KW.M.n) s s' ∧
      Weierstrass.Unch base combV s.mem s'.mem ∧ Mont.ModOkW KW.M 8192 C.p s'.mem base ∧
      (∀ x ∈ [KW.R.x, KW.R.y, KW.R.z], Mont.wordsVal s'.mem base x KW.M.n < C.p) ∧
      (k % 2 = 1 ∧ VG.Impl.Ecdh.X86_64.combE < k ∧ k < VG.Impl.Ecdh.X86_64.combE + C.n →
        Weierstrass.Rep C (Weierstrass.X86_64.tmv C KW.M.n base s' KW.R.x)
          (Weierstrass.X86_64.tmv C KW.M.n base s' KW.R.y)
          (Weierstrass.X86_64.tmv C KW.M.n base s' KW.R.z) (Spec.Weierstrass.mul (k - VG.Impl.Ecdh.X86_64.combE) P)) :=
  combWin_okCG plane_ok hCe hL hO hA hs hC hM hF hP

end Win

end VG.Proof.Fe48.X86_64.P384C6
