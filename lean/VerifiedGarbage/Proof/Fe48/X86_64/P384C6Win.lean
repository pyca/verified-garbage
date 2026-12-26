module

public import VerifiedGarbage.Proof.Fe48.X86_64.P384C6Dig
public import VerifiedGarbage.Proof.Fe48.X86_64.P384C6End
public import VerifiedGarbage.Proof.Fe48.X86_64.P384C6Plane
public import VerifiedGarbage.Proof.Fe48.X86_64.P384EcdhWin
import VerifiedGarbage.Proof.Fe48.X86_64.P384EcdhMath
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import Mathlib.Tactic.Ring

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
  rw [constsWords, List.getD_eq_getElem?_getD,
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
  rw [hs.rdi]; exact ⟨_, hs.wr, Offset.contains_base _ h (by have := hs.nowrap; omega)⟩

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
    P384Group.hdS_slot mt dt (by have := hb.1; exact this) (hdS_carry h2.rdi h3.rdi O3 hb H)
  have wa : wordsVal s₂.mem base a 6 = wordsVal s.mem base a 6 := by
    rw [O2.wordsVal (by intro w hw; simp only [List.mem_singleton] at hw; subst hw; omega) (by omega), m1]
  have wb : wordsVal s₂.mem base b 6 = wordsVal s.mem base b 6 := by
    rw [O2.wordsVal (by intro w hw; simp only [List.mem_singleton] at hw; subst hw; omega) (by omega), m1]
  rw [wa] at E1; rw [wb] at E2
  refine ⟨ctxF ht r10 Ct, kk, r10, ?_, K, yt, Ut⟩
  intro i hi
  match i, hi with
  | 0, _ => exact P384Group.hdS_slot mt dt (by decide) E1
  | 1, _ => exact P384Group.hdS_slot mt dt (by decide) E2
  | 2, _ => exact P384Group.hdS_slot mt dt (by decide) (hdS_lane h2.rdi h3.rdi O3 (by decide) (by decide) L2)
  | 3, _ => exact P384Group.hdS_slot mt dt (by decide) (hdS_lane h2.rdi h3.rdi O3 (by decide) (by decide) L3)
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
    (hP0 : P ≠ .infinity) (hK : ¬ (Spec.P384.curve.n : Int) ∣ acc (eB B) 64)
    (hT : St base T s) (hM : Mont.ModOkW KW.M 8192 Spec.P384.p s.mem base) (hk : KOk kFix s)
    {X N : Nat → Fe Spec.P384.curve} (hF : Fix s X N) {I : Nat → Fe Spec.P384.curve} (hH : HoldsS U 0 8 s chK I)
    {S : Fe Spec.P384.curve} (hS : S ≠ 0)
    (hq : QC S P (eB B) (fun c => entOf X N (dg s c)) 0 I)
    (hE : ∀ c < 64, TEnt S (entOf X N (dg s c)).1 (entOf X N (dg s c)).2 (zmul (col (eB B) c) P))
    (hFs : HdS U 0 8 s ⟨92, 0, 1, 0⟩ S) (hFc : HdS U 0 8 s ⟨68, 0, 1, 0⟩ (S * S * S)) :
    WP isa (.seq chain.inlineAll (.seq (steps finSteps).inlineAll
      (.seq (steps [.lin [175] [⟨126, VG.Impl.Fe48.X86_64.P384Plane.idLanes 0⟩]]).inlineAll
      (.block (VG.Impl.Fe48.X86_64.vzOut ++ VG.Impl.Fe48.X86_64.P384.pack KW.M 1 KW.R.x ++
        VG.Impl.Fe48.X86_64.P384.pack KW.M 0 KW.R.y ++ VG.Impl.Fe48.X86_64.P384.pack KW.M 2 KW.R.z))))) s
      fun s' => Fr s s' ∧ Unch base combV s.mem s'.mem ∧ Mont.ModOkW KW.M 8192 Spec.P384.p s'.mem base ∧
        (∀ x ∈ [KW.R.x, KW.R.y, KW.R.z], Mont.wordsVal s'.mem base x 6 < Spec.P384.p) ∧
        Rep Spec.P384.curve (tmv Spec.P384.curve 6 base s' KW.R.x) (tmv Spec.P384.curve 6 base s' KW.R.y)
          (tmv Spec.P384.curve 6 base s' KW.R.z) (zmul (acc (eB B) 64) P) := by
  obtain ⟨-, -, -, eRx, eRy, eRz, -, eN, -, eMo, -⟩ := kw_vals
  have hn := hT.scr.nowrap
  have h2 : (2 : Fe Spec.P384.curve) ≠ 0 := fun h => absurd (congrArg Fin.val h) (by decide +kernel)
  -- the chain
  refine WP.seq (WP.mono_syms (chain_pts curve_p hL hO h2 hP hP0 (sgnOk_eB B) (by decide +kernel) (by decide +kernel)
    hK hS hE (selSep_of hT.scr hT.r10 hT.cs) hF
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
  -- the points
  obtain ⟨xR, yR, hR, hZ, hX, hY⟩ := fin_pts hL h2 hS (qc_ext S (S * S * S) QW) (by simp [ext2])
    (by simp [ext2])
  -- the packing
  have U3 : Unch base (zCh ++ zF ++ zC) s.mem u.mem := (Uw.trans Uv).trans Uu
  have hMu : Mont.ModOkW KW.M 8192 Spec.P384.p u.mem base := hM.unch U3 (by rw [eMo, eN]; decide) hn
  refine WP.mono (final6_okG curve_p (X := envO (ext2 I' S (S * S * S)) fO 77) (Y := envO (ext2 I' S (S * S * S)) fO 76)
    (Z := envO (ext2 I' S (S * S * S)) fO 78) Tu.scr hMu fun l hl => ?_) fun s' ⟨K', U', M', L', ex, ey, ez⟩ => ?_
  · have h := Hu l (by simp only [cK1, List.length_cons, List.length_nil]; omega)
    rw [cK1_eq l (by omega)] at h; beta_reduce at h; rw [fS1_eq _ l (by omega)] at h
    rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2) with rfl | rfl | rfl <;> exact h
  refine ⟨((⟨fun r hr => CW.gpr r (scr_of hr).1 (scr_of hr).2, CW.rd, CW.wr⟩ : Fr s w).trans (Fr.of_vs Vv)).trans ((Fr.of_vs Vu).trans (Fr.of_keep K' (by decide))),
    (U3.trans U').cover (by decide), M', L', ?_⟩
  have hR1 := mul_rinv (m := Spec.P384.curve.p) (unitMod_pow_two (m := Spec.P384.curve.p) (by decide +kernel) (64 * 6))
  rw [hR]
  unfold tmv toM
  rw [ex, ey, ez]
  refine ⟨ri_ne hR1 hZ, ?_, ?_⟩
  · rw [hX]; ring
  · rw [hY]; ring

end Back

end VG.Proof.Fe48.X86_64.P384C6
