module

public import VerifiedGarbage.Proof.Ecdsa.X86.Inv
import VerifiedGarbage.Proof.Ecdh.X86.Peer
import VerifiedGarbage.Proof.Ecdsa.X86.Lays
import VerifiedGarbage.Proof.Ecdsa.X86.Middle
public import VerifiedGarbage.Proof.Ecdsa.X86.Main
public import VerifiedGarbage.Impl.Ecdh.X86
public import VerifiedGarbage.Proof.Ecdsa.X86.Window
import VerifiedGarbage.Proof.Ecdsa.X86.PtLays
import VerifiedGarbage.Proof.Ecdsa.X86.SlotOps
import VerifiedGarbage.Proof.Weierstrass.X86.Copy
import VerifiedGarbage.Proof.Mont.X86.Instr
import VerifiedGarbage.Proof.Ecdsa.X86.CallWs
import VerifiedGarbage.Proof.Ecdsa.X86.Scalar
import VerifiedGarbage.Proof.Framework.X86.RegUpd

/-!
# ECDH on x86 (32-bit): the peer's point, `[d]P` and `Z^(p-2)`

As on AArch64 (`Proof/Ecdh/AArch64/Validate.lean`).

## The peer's point

`validate` takes the peer's `x` and `y` into Montgomery's form
(multiplications by `R² mod p`, `mont_ok`), computes `y² - (x³ + a x + b)`
(`curveOps`, a field program, by `fprog_ok`: `curve_ok`), ands the mask of
its being zero into the flag, and selects for the ladder the peer's point if
the flag is set, else `G` (`select_ok`): `validate_ok`.
-/

@[expose] public section

namespace VG.Proof.Ecdh.X86

open VG VG.X86 VG.X86.Wp VG.Impl.Mont.X86 VG.Impl.Mont VG.Impl.Weierstrass.X86 VG.Impl.Weierstrass
open VG.Impl.Ecdsa.X86
open VG.Proof.Mont.X86 VG.Proof.Mont VG.Proof.Weierstrass.X86 VG.Proof.Weierstrass Spec.Weierstrass
open VG.Proof.Ecdsa.X86
open VG.Impl.Ecdh.X86 (QY R2P BP QXM QYM W0 W1 W2 W3 PX PY)

variable {c : Cfg}

/-- The working-space ranges of a stage are in the working space. -/
theorem le_append {W W' : List (Nat × Nat)} (h : ∀ w ∈ W, w.1 + w.2 ≤ size) (h' : ∀ w ∈ W', w.1 + w.2 ≤ size) :
    ∀ w ∈ W ++ W', w.1 + w.2 ≤ size := fun w hw => by
  rcases List.mem_append.mp hw with hw | hw
  · exact h w hw
  · exact h' w hw

/-- `curveOps` on slot numbers. -/
def curveN : List FOp :=
  [.mul W0 QYM QYM, .mul W1 QXM QXM, .mul W2 W1 QXM, .mul W1 AP QXM, .add W3 W2 W1,
    .add W2 W3 BP, .sub W1 W0 W2]

theorem curveOps_eq (c : Cfg) : Impl.Ecdh.X86.Cfg.curveOps c = curveN.map (FOp.rename c.sl) := rfl

theorem curveN_run {F : Type _} [Lean.Grind.CommRing F] (e : Nat → F) :
    runOps curveN e W1 = e QYM * e QYM - ((e QXM * e QXM * e QXM + e AP * e QXM) + e BP) := by
  simp only [curveN, runOps_cons, runOps_nil, FOp.run, Fun.update_apply]
  simp only [W0, W1, W2, W3, QYM, QXM, AP, BP, KM, TT, SM, RM, XM, X, EM, Nat.reduceEqDiff, ↓reduceIte]

theorem curveN_reads : readsOk curveN [QXM, QYM, AP, BP] = true := by decide

/-- The slots of the check. -/
abbrev curveSl : List Nat := [QXM, QYM, AP, BP, W0, W1, W2, W3]

theorem curveN_slots : ∀ op ∈ curveN, ∀ x ∈ op.out :: op.ins, x ∈ curveSl := by decide

theorem curveN_out : ∀ op ∈ curveN, op.out ∈ [W0, W1, W2, W3, TMP] := by decide

/-! ## Montgomery's form -/

/-- What the two multiplications by `R² mod p` leave. -/
structure MontPost (c : Cfg) (base : Addr) (s s' : State) : Prop where
  scr : Scr s' base size c.dep
  gpr : ∀ r, r ∉ clob → s'.gpr r = s.gpr r
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr
  unch : Unch base (slWk c [QXM, QYM, TMP]) s.mem s'.mem
  mod : ModOkW c.MP' size c.C.p s'.mem base
  x_lt : sv c base s' QXM < c.C.p
  x : toM c.C.p (2 ^ (64 * c.n)) (sv c base s' QXM) = Fin.ofNat c.C.p (sv c base s E)
  y_lt : sv c base s' QYM < c.C.p
  y : toM c.C.p (2 ^ (64 * c.n)) (sv c base s' QYM) = Fin.ofNat c.C.p (sv c base s QY)

theorem mont_ok (hc : CfgOk c) {base : Addr} {s : State} (hs : Scr s base size c.dep)
    (hM : ModOkW c.MP' size c.C.p s.mem base) (hr2 : sv c base s R2P = c.R * c.R % c.C.p)
    {rest : Prog isa} {Q : State → Prop} (h : ∀ s', MontPost c base s s' → WP isa rest s' Q) :
    WP isa (.seq (Mont.mulCall c.SP (c.sl QXM) (c.sl E) (c.sl R2P))
      (.seq (Mont.mulCall c.SP (c.sl QYM) (c.sl QY) (c.sl R2P)) rest)) s Q := by
  have h7 := hc.n10
  have hn := hs.nowrap
  obtain hpR := unitMod_pow_two hc.p_odd (64 * c.n)
  have hp3 := hc.p_ge
  have hr2' : sv c base s R2P = 2 ^ (64 * c.n) * 2 ^ (64 * c.n) % c.C.p := hr2
  refine WP.seq (WP.mono (slMul_ok (MP'_n c) hc.fp h7 hs (o := QXM) (a := E) (b := R2P)
    (by decide) (by decide) (by decide) (by rw [hr2']; exact Nat.mod_lt _ (by omega_arith))) fun s₁ ⟨k₁, lt₁, e₁⟩ => ?_)
  obtain hs₁ := k₁.scr hs
  obtain kP₁ := hM.keepX86 (j := MP) (by decide) rfl rfl rfl rfl h7 hn k₁ (by decide) (by decide)
  obtain r2₁ : sv c base s₁ R2P = sv c base s R2P :=
    sv_keep (MP'_n c) rfl h7 hn k₁ (by decide) (by decide) (by decide)
  obtain y₁ : sv c base s₁ QY = sv c base s QY := sv_keep (MP'_n c) rfl h7 hn k₁ (by decide) (by decide) (by decide)
  refine WP.seq (WP.mono (slMul_ok (MP'_n c) hc.fp h7 hs₁ (o := QYM) (a := QY) (b := R2P)
    (by decide) (by decide) (by decide) (by rw [r2₁, hr2']; exact Nat.mod_lt _ (by omega_arith)))
    fun s₂ ⟨k₂, lt₂, e₂⟩ => h s₂ ?_)
  obtain x₂ : sv c base s₂ QXM = sv c base s₁ QXM :=
    sv_keep (MP'_n c) rfl h7 hn k₂ (by decide) (by decide) (by decide)
  refine ⟨k₂.scr hs₁, fun r hr => by rw [k₂.gpr r hr, k₁.gpr r hr], by rw [k₂.rd, k₁.rd],
    by rw [k₂.wr, k₁.wr], ?_, kP₁.keepX86 (j := MP) (by decide) rfl rfl rfl rfl h7 hn k₂ (by decide) (by decide),
    by rw [x₂]; exact lt₁, ?_, lt₂, ?_⟩
  · exact ((unch_slots (MP'_n c) rfl k₁.unch (l := [QXM, QYM, TMP]) (by simp) (by simp)).trans
      (unch_slots (MP'_n c) rfl k₂.unch (l := [QXM, QYM, TMP]) (by simp) (by simp))).mono
      fun w hw => by simpa only [List.mem_append, or_self] using hw
  · rw [x₂]; exact toM_r2 hpR (by rw [e₁, hr2'])
  · exact toM_r2 hpR (by rw [e₂, r2₁, y₁, hr2'])

/-! ## The curve's equation -/

/-- `y² = x³ + a x + b`, in `Fin p`. -/
abbrev OnCurve (c : Cfg) (x y : Fe c.C) : Prop :=
  y * y - ((x * x * x + Fin.ofNat c.C.p c.C.a * x) + Fin.ofNat c.C.p c.C.b) = 0

/-- `y² - (x³ + a x + b)` to `W1`, zero iff the point is on the curve. -/
theorem curve_ok (hc : CfgOk c) {base : Addr} {s : State} (hs : Scr s base size c.dep)
    (hM : ModOkW c.MP' size c.C.p s.mem base) (hx : sv c base s QXM < c.C.p) (hy : sv c base s QYM < c.C.p)
    (hap : sv c base s AP = c.mont c.C.a) (hbp : sv c base s BP = c.mont c.C.b) :
    WP isa (fprog c.SP (Impl.Ecdh.X86.Cfg.curveOps c)) s fun s' =>
      Scr s' base size c.dep ∧ (∀ r, r ∉ clob → s'.gpr r = s.gpr r) ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧
      Unch base (slWk c [W0, W1, W2, W3, TMP]) s.mem s'.mem ∧
      (sv c base s' W1 = 0 ↔ OnCurve c (toM c.C.p (2 ^ (64 * c.n)) (sv c base s QXM))
        (toM c.C.p (2 ^ (64 * c.n)) (sv c base s QYM))) := by
  have h0 := hc.n0
  have h7 := hc.n10
  obtain hpR := unitMod_pow_two hc.p_odd (64 * c.n)
  have hp3 := hc.p_ge
  obtain hL : Lay c.MP' size (· ∈ curveSl.map c.sl) := lay_map hc rfl rfl rfl (by decide)
  obtain hW : WkOk c.SP c.MP' c.C.p size c.wk (· ∈ curveSl.map c.sl) :=
    wkOk_map hc hc.fp rfl (jm := MP) (by decide) rfl rfl (by decide)
  obtain hmont : ∀ x, c.mont x < c.C.p := fun x => Nat.mod_lt _ (by omega_arith)
  obtain I : Inv c.MP' base size c.C.p (· ∈ curveSl.map c.sl) ([QXM, QYM, AP, BP].map c.sl)
      (fun o => toM c.C.p (2 ^ (64 * c.n)) (wordsVal s.mem base o c.n)) s c.dep := by
    refine ⟨hs, hM, fun x hx => ?_, fun x hx => ?_, fun _ _ => rfl⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
      obtain sub : ∀ i ∈ [QXM, QYM, AP, BP], i ∈ curveSl := by decide
      exact List.mem_map_of_mem (sub i hi)
    · simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact hx
      · exact hy
      · show sv c base s AP < _; rw [hap]; exact hmont _
      · show sv c base s BP < _; rw [hbp]; exact hmont _
  refine WP.mono (fprog_ok hL hW hpR (Impl.Ecdh.X86.Cfg.curveOps c) I (fun op hop x hx => ?_)
    (by rw [curveOps_eq]; exact readsOk_rename c.sl curveN_reads)) fun s₃ ⟨PK, I₃⟩ => ?_
  · rw [curveOps_eq] at hop
    obtain ⟨op₀, h₀, rfl⟩ := List.mem_map.mp hop
    obtain hx' : x ∈ (op₀.out :: op₀.ins).map c.sl := by
      cases op₀ <;> simpa [FOp.rename, FOp.out, FOp.ins] using hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx'
    exact List.mem_map_of_mem (curveN_slots op₀ h₀ i hi)
  obtain hW1 : c.sl W1 ∈ validAfter (Impl.Ecdh.X86.Cfg.curveOps c) ([QXM, QYM, AP, BP].map c.sl) :=
    (mem_validAfter _ _).mpr (Or.inr (by simp [Impl.Ecdh.X86.Cfg.curveOps, FOp.out]))
  obtain v₃ : toM c.C.p (2 ^ (64 * c.n)) (wordsVal s₃.mem base (c.sl W1) c.n) = _ := I₃.val _ hW1
  obtain lt₃ : wordsVal s₃.mem base (c.sl W1) c.n < c.C.p := I₃.lt _ hW1
  rw [curveOps_eq, congrFun (runOps_rename c.sl curveN _ fun _ _ y h => sl_inj c h0 h) W1,
    curveN_run] at v₃
  refine ⟨I₃.scr, PK.gpr, PK.rd, PK.wr, (Outs.unch PK.mem).mono fun w hw => ?_, ?_⟩
  · simp only [progW] at hw
    rcases List.mem_append.mp hw with hw | hw
    · obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hw
      rw [curveOps_eq, List.map_map] at ho
      obtain ⟨op₀, h₀, rfl⟩ := List.mem_map.mp ho
      exact List.mem_append_left _ (List.mem_map.mpr ⟨op₀.out, curveN_out op₀ h₀, by
        rw [Function.comp_apply, FOp.out_rename]; rfl⟩)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl
      · exact List.mem_append_left _ (List.mem_map_of_mem (f := fun i => (c.sl i, 8 * c.n))
          (show TMP ∈ [W0, W1, W2, W3, TMP] by decide))
      · exact List.mem_append_right _ (List.mem_cons_self ..)
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))
  · rw [← toM_eq_zero_iff hpR lt₃, v₃]
    show _ * _ - ((_ * _ * _ + toM _ _ (sv c base s AP) * _) + toM _ _ (sv c base s BP)) = 0 ↔ _
    rw [hap, hbp, toM_cmont hc, toM_cmont hc]

/-! ## The point for the ladder -/

theorem select_eq (c : Cfg) : Impl.Ecdh.X86.Cfg.select c =
    ([.mov .ecx (.mem (sc (c.sl FLAG)))] : List Instr) ++
    (sel (2 * c.n) (c.sl PX) (c.sl GX) (c.sl QXM) ++ sel (2 * c.n) (c.sl PY) (c.sl GY) (c.sl QYM)) := by
  simp only [Impl.Ecdh.X86.Cfg.select, List.append_assoc]

theorem select_ok (hc : CfgOk c) {base : Addr} {s : State} (hs : Scr s base size c.dep) {P : Prop} [Decidable P]
    (hf : flagW c base s = mask32 P) :
    WP isa (.block (Impl.Ecdh.X86.Cfg.select c)) s fun s' =>
      Scr s' base size c.dep ∧ Keeps [.eax, .ecx, .edx] s s' ∧ Unch base (slW c [PX, PY]) s.mem s'.mem ∧
      sv c base s' PX = (if P then sv c base s QXM else sv c base s GX) ∧
      sv c base s' PY = (if P then sv c base s QYM else sv c base s GY) := by
  have h0 := hc.n0
  have h7 := hc.n10
  have hn := hs.nowrap
  obtain hap : ∀ {i j}, i ≠ j → c.sl i ≤ c.sl j ∨ c.sl j + 4 * (2 * c.n) ≤ c.sl i := fun h => by
    have := sl_apart c h; omega_arith
  obtain hle : ∀ {i}, i < 45 → c.sl i + 4 * (2 * c.n) ≤ size := fun hi => by
    have := sl_le c h7 hi; omega_arith
  rw [select_eq]
  refine WP.block_append (wp_movS (readSrc_sc hs (d := c.sl FLAG)
    (by have := sl_le c h7 (i := FLAG) (by decide); omega_arith)) fun s₁ u₁ _ => WP.block_nil ?_)
  obtain hs₁ := hs.of_keeps u₁.keeps (by decide)
  obtain hc₁ : s₁.gpr .ecx = if decide P then BitVec.allOnes 32 else 0 := by
    rw [u₁.gpr, ← flagW, hf]; simp only [mask32, decide_eq_true_eq]
  refine WP.block_append (WP.mono (sel_ok (decide P) (2 * c.n) hs₁ hc₁ (hle (i := PX) (by decide))
    (hle (i := GX) (by decide)) (hle (i := QXM) (by decide)) (hap (by decide)) (hap (by decide)))
    fun s₂ ⟨e₂, k₂, O₂⟩ => ?_)
  obtain hs₂ := hs₁.of_keeps k₂ (by decide)
  obtain hc₂ : s₂.gpr .ecx = if decide P then BitVec.allOnes 32 else 0 := by rw [k₂.1 _ (by decide), hc₁]
  refine WP.mono (sel_ok (decide P) (2 * c.n) hs₂ hc₂ (hle (i := PY) (by decide))
    (hle (i := GY) (by decide)) (hle (i := QYM) (by decide)) (hap (by decide)) (hap (by decide)))
    fun s₃ ⟨e₃, k₃, O₃⟩ => ?_
  have hm₁ : s₁.mem = s.mem := u₁.mem
  obtain O₂' : Outside base (c.sl PX) (8 * c.n) s₁.mem s₂.mem := by
    rw [show 8 * c.n = 4 * (2 * c.n) by omega_arith]; exact O₂
  obtain O₃' : Outside base (c.sl PY) (8 * c.n) s₂.mem s₃.mem := by
    rw [show 8 * c.n = 4 * (2 * c.n) by omega_arith]; exact O₃
  refine ⟨hs₂.of_keeps k₃ (by decide), ((u₁.keeps.mono (by decide)).widen k₂).widen k₃, ?_, ?_, ?_⟩
  · have := O₂'.unch.trans O₃'.unch
    rw [hm₁] at this
    exact this.mono fun w hw => by simpa using hw
  · show wordsVal s₃.mem _ _ _ = _
    rw [sv_out O₃' h7 hn (by decide) (by decide), wordsVal_eq_val32, e₂, hm₁, ← wordsVal_eq_val32,
      ← wordsVal_eq_val32]
    by_cases hP : P <;> simp [hP]
  · show wordsVal s₃.mem _ _ _ = _
    rw [wordsVal_eq_val32, e₃, ← wordsVal_eq_val32, ← wordsVal_eq_val32,
      sv_out O₂' h7 hn (by decide) (by decide), sv_out O₂' h7 hn (by decide) (by decide), hm₁]
    by_cases hP : P <;> simp [hP]

/-! ## The whole validation -/

/-- The peer's point is valid as the code checks it: `P₀` (its first byte
and the range of its coordinates) and the curve's equation. -/
abbrev PeerOk (c : Cfg) (base : Addr) (s : State) (P₀ : Prop) : Prop :=
  P₀ ∧ OnCurve c (Fin.ofNat c.C.p (sv c base s E)) (Fin.ofNat c.C.p (sv c base s QY))

theorem validate_eq (c : Cfg) : Impl.Ecdh.X86.Cfg.validate c =
    .seq (Mont.mulCall c.SP (c.sl QXM) (c.sl E) (c.sl R2P)) (.seq (Mont.mulCall c.SP (c.sl QYM) (c.sl QY) (c.sl R2P))
      (.seq (fprog c.SP (Impl.Ecdh.X86.Cfg.curveOps c))
      (.block (Impl.Ecdh.X86.Cfg.checkZero c (c.sl W1) ++ Impl.Ecdh.X86.Cfg.select c)))) := rfl

theorem validate_ok (hc : CfgOk c) {base : Addr} {s : State} (hs : Scr s base size c.dep)
    {g : Reg → BitVec 32} (F : Fixed c base g s.mem) (hr2 : sv c base s R2P = c.R * c.R % c.C.p)
    (hbp : sv c base s BP = c.mont c.C.b) {P₀ : Prop} [Decidable P₀]
    (hf : flagW c base s = mask32 P₀) :
    WP isa (Impl.Ecdh.X86.Cfg.validate c) s fun s' =>
      Scr s' base size c.dep ∧ (∀ r, r ∉ clob → s'.gpr r = s.gpr r) ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧
      Unch base (slWk c [QXM, QYM, TMP, W0, W1, W2, W3, PY] ++ [(c.sl FLAG, 4)]) s.mem s'.mem ∧
      flagW c base s' = mask32 (PeerOk c base s P₀) ∧
      sv c base s' PX < c.C.p ∧ sv c base s' PY < c.C.p ∧
      toM c.C.p (2 ^ (64 * c.n)) (sv c base s' PX) =
        (if PeerOk c base s P₀ then Fin.ofNat c.C.p (sv c base s E) else Fin.ofNat c.C.p c.C.gx) ∧
      toM c.C.p (2 ^ (64 * c.n)) (sv c base s' PY) =
        (if PeerOk c base s P₀ then Fin.ofNat c.C.p (sv c base s QY) else Fin.ofNat c.C.p c.C.gy) := by
  have h0 := hc.n0
  have h7 := hc.n10
  have hn := hs.nowrap
  have hp3 := hc.p_ge
  obtain hmont : ∀ x, c.mont x < c.C.p := fun x => Nat.mod_lt _ (by omega_arith)
  obtain hF : c.sl FLAG + 4 ≤ size := by have := sl_le c h7 (i := FLAG) (by decide); omega_arith
  rw [validate_eq]
  refine mont_ok hc hs (modP_of hc F.mp) hr2 fun s₂ Mp => ?_
  obtain F₂ := F.unch h7 hn (fixedOk_slWk (l := [QXM, QYM, TMP]) (by decide)) Mp.unch
  obtain e₂ : ∀ {i}, i < 45 → i ∉ [QXM, QYM, TMP] → sv c base s₂ i = sv c base s i := fun hi hl =>
    sv_unch Mp.unch h7 hn hi (apart_slWk hi hl)
  refine WP.seq (WP.mono (curve_ok hc Mp.scr Mp.mod Mp.x_lt Mp.y_lt F₂.ap
    (by rw [e₂ (i := BP) (by decide) (by decide)]; exact hbp)) fun s₃ ⟨hs₃, g₃, rd₃, wr₃, U₃, z₃⟩ => ?_)
  rw [Mp.x, Mp.y] at z₃
  refine WP.block_append (WP.mono (checkZero_ok c hs₃ h0 (sl_le c h7 (i := W1) (by decide)) hF)
    fun s₄ ⟨f₄, k₄, O₄⟩ => ?_)
  obtain hs₄ := hs₃.of_keeps k₄ (by decide)
  obtain hf₄ : flagW c base s₄ = mask32 (PeerOk c base s P₀) := by
    rw [f₄, flagW, flag_unch U₃ h7 h0 hn (by decide), flag_unch Mp.unch h7 h0 hn (by decide), ← flagW, hf,
      mask32_and]
    simp only [mask32, z₃]
  obtain U₄ : Unch base (slWk c [W0, W1, W2, W3, TMP] ++ [(c.sl FLAG, 4)]) s₂.mem s₄.mem := U₃.trans O₄.unch
  obtain F₄ := F₂.unch h7 hn ((fixedOk_slWk (l := [W0, W1, W2, W3, TMP]) (by decide)).append fixedOk_flag) U₄
  refine WP.mono (select_ok hc hs₄ hf₄) fun s₆ ⟨hs₆, k₆, U₆, px, py⟩ => ?_
  obtain q₄ : ∀ {i}, i < 45 → i ∉ [W0, W1, W2, W3, TMP] → i ≠ FLAG → sv c base s₄ i = sv c base s₂ i :=
    fun hi hl hf => sv_unch U₄ h7 hn hi (apart_append (apart_slWk hi hl) (apart_flag h0 hf))
  obtain qx : sv c base s₄ QXM = sv c base s₂ QXM := q₄ (by decide) (by decide) (by decide)
  obtain qy : sv c base s₄ QYM = sv c base s₂ QYM := q₄ (by decide) (by decide) (by decide)
  obtain hpR := unitMod_pow_two hc.p_odd (64 * c.n)
  refine ⟨hs₆, fun r hr => ?_, by rw [k₆.2.1, k₄.2.1, rd₃, Mp.rd], by rw [k₆.2.2, k₄.2.2, wr₃, Mp.wr], ?_,
    by rw [flagW, flag_unch (U₆.mono fun w hw => List.mem_append_left _ hw) h7 h0 hn (l := [PX, PY]) (by decide), ← flagW]; exact hf₄, ?_, ?_, ?_, ?_⟩
  · have hc' : ∀ q ∈ [Reg.eax, .ecx, .edx], q ∈ clob := by decide
    rw [k₆.1 r (fun h => hr (hc' r h)), k₄.1 r (fun h => hr (hc' r h)), g₃ r hr, Mp.gpr r hr]
  · have sub : ∀ i ∈ [QXM, QYM, TMP, W0, W1, W2, W3, TMP, PX, PY], i ∈ [QXM, QYM, TMP, W0, W1, W2, W3, PY] := by
      decide
    obtain hsl : ∀ {l : List Nat}, (∀ i ∈ l, i ∈ [QXM, QYM, TMP, W0, W1, W2, W3, TMP, PX, PY]) →
        ∀ w ∈ slW c l, w ∈ slWk c [QXM, QYM, TMP, W0, W1, W2, W3, PY] ++ [(c.sl FLAG, 4)] := fun hl w hw => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem (sub i (hl i hi))))
    obtain hwk : ∀ w ∈ wkW c, w ∈ slWk c [QXM, QYM, TMP, W0, W1, W2, W3, PY] ++ [(c.sl FLAG, 4)] :=
      fun w hw => List.mem_append_left _ (List.mem_append_right _ hw)
    refine ((Mp.unch.trans U₄).trans U₆).mono fun w hw => ?_
    simp only [List.mem_append, List.mem_singleton] at hw
    rcases hw with ((hw | hw) | ((hw | hw) | hw)) | hw
    · exact hsl (by decide) w hw
    · exact hwk w hw
    · exact hsl (by decide) w hw
    · exact hwk w hw
    · rw [hw]; exact List.mem_append_right _ (List.mem_singleton_self _)
    · exact hsl (by decide) w hw
  · rw [px]; split
    · rw [qx]; exact Mp.x_lt
    · exact lt_of_eq_of_lt F₄.gx (hmont _)
  · rw [py]; split
    · rw [qy]; exact Mp.y_lt
    · exact lt_of_eq_of_lt F₄.gy (hmont _)
  · rw [px]; split
    · rw [qx, Mp.x]
    · show toM _ _ (wordsVal s₄.mem base (c.sl GX) c.n) = _
      rw [F₄.gx, toM_cmont hc]
  · rw [py]; split
    · rw [qy, Mp.y]
    · show toM _ _ (wordsVal s₄.mem base (c.sl GY) c.n) = _
      rw [F₄.gy, toM_cmont hc]

/-- What the checks of the key write. -/
abbrev ckW (c : Cfg) : List (Nat × Nat) :=
  slW c [R2P, BP, E, QY] ++ [(c.sl FLAG, 4)] ++ (slWk c [QXM, QYM, TMP, W0, W1, W2, W3, PY] ++ [(c.sl FLAG, 4)])

/-- What the checks of the key leave, from `s`, with the key at `q`. -/
abbrev CkPost (c : Cfg) (base : Addr) (s : State) (q : Addr) (s' : State) : Prop :=
  Scr s' base size c.dep ∧ (∀ r, r ∉ clob → s'.gpr r = s.gpr r) ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧
    Unch base (ckW c) s.mem s'.mem ∧
    sv c base s' E = ofBytes (Spec.Ecdsa.bytesAt s.mem (q + BitVec.ofNat 64 1) c.C.len) ∧
    sv c base s' QY = ofBytes (Spec.Ecdsa.bytesAt s.mem (q + BitVec.ofNat 64 (1 + c.C.len)) c.C.len) ∧
    flagW c base s' = mask32 (PeerOk c base s' ((s.mem q = 4 ∧ sv c base s' E < c.C.p) ∧ sv c base s' QY < c.C.p)) ∧
    sv c base s' PX < c.C.p ∧ sv c base s' PY < c.C.p ∧
    toM c.C.p (2 ^ (64 * c.n)) (sv c base s' PX) =
      (if PeerOk c base s' ((s.mem q = 4 ∧ sv c base s' E < c.C.p) ∧ sv c base s' QY < c.C.p)
        then Fin.ofNat c.C.p (sv c base s' E) else Fin.ofNat c.C.p c.C.gx) ∧
    toM c.C.p (2 ^ (64 * c.n)) (sv c base s' PY) =
      (if PeerOk c base s' ((s.mem q = 4 ∧ sv c base s' E < c.C.p) ∧ sv c base s' QY < c.C.p)
        then Fin.ofNat c.C.p (sv c base s' QY) else Fin.ofNat c.C.p c.C.gy)

/-- `validate`'s result, from a state `t` whose `x` and `y` are `X` and `Y`
and whose flag holds the checks so far, as `CkPost` states it. -/
theorem ck_of_validate (hc : CfgOk c) {base : Addr} {s t u z : State} {q : Addr} {X Y : Nat}
    (hn : base.toNat + size ≤ 2 ^ 32)
    (hX : sv c base t E = X) (hY : sv c base t QY = Y)
    (hzm : z.mem = u.mem)
    (V : flagW c base u = mask32 (PeerOk c base t ((s.mem q = 4 ∧ X < c.C.p) ∧ Y < c.C.p)) ∧
      sv c base u PX < c.C.p ∧ sv c base u PY < c.C.p ∧
      toM c.C.p (2 ^ (64 * c.n)) (sv c base u PX) =
        (if PeerOk c base t ((s.mem q = 4 ∧ X < c.C.p) ∧ Y < c.C.p) then Fin.ofNat c.C.p (sv c base t E)
          else Fin.ofNat c.C.p c.C.gx) ∧
      toM c.C.p (2 ^ (64 * c.n)) (sv c base u PY) =
        (if PeerOk c base t ((s.mem q = 4 ∧ X < c.C.p) ∧ Y < c.C.p) then Fin.ofNat c.C.p (sv c base t QY)
          else Fin.ofNat c.C.p c.C.gy))
    (Uv : Unch base (slWk c [QXM, QYM, TMP, W0, W1, W2, W3, PY] ++ [(c.sl FLAG, 4)]) t.mem u.mem) :
    sv c base z E = X ∧ sv c base z QY = Y ∧
    flagW c base z = mask32 (PeerOk c base z ((s.mem q = 4 ∧ sv c base z E < c.C.p) ∧ sv c base z QY < c.C.p)) ∧
    sv c base z PX < c.C.p ∧ sv c base z PY < c.C.p ∧
    toM c.C.p (2 ^ (64 * c.n)) (sv c base z PX) =
      (if PeerOk c base z ((s.mem q = 4 ∧ sv c base z E < c.C.p) ∧ sv c base z QY < c.C.p)
        then Fin.ofNat c.C.p (sv c base z E) else Fin.ofNat c.C.p c.C.gx) ∧
    toM c.C.p (2 ^ (64 * c.n)) (sv c base z PY) =
      (if PeerOk c base z ((s.mem q = 4 ∧ sv c base z E < c.C.p) ∧ sv c base z QY < c.C.p)
        then Fin.ofNat c.C.p (sv c base z QY) else Fin.ofNat c.C.p c.C.gy) := by
  have h0 := hc.n0
  have h7 := hc.n10
  obtain eE : sv c base z E = sv c base t E := by
    show wordsVal z.mem _ _ _ = _
    rw [hzm]; exact sv_unch Uv h7 hn (by decide) (apart_append (apart_slWk (by decide) (by decide)) (apart_flag h0 (by decide)))
  obtain eQ : sv c base z QY = sv c base t QY := by
    show wordsVal z.mem _ _ _ = _
    rw [hzm]; exact sv_unch Uv h7 hn (by decide) (apart_append (apart_slWk (by decide) (by decide)) (apart_flag h0 (by decide)))
  obtain ⟨f, px, py, ex, ey⟩ := V
  obtain hP : PeerOk c base z ((s.mem q = 4 ∧ sv c base z E < c.C.p) ∧ sv c base z QY < c.C.p) ↔
      PeerOk c base t ((s.mem q = 4 ∧ X < c.C.p) ∧ Y < c.C.p) := by
    simp only [PeerOk]; rw [eE, eQ, hX, hY]
  obtain fw : flagW c base z = flagW c base u := by simp only [flagW]; rw [hzm]
  obtain pxz : sv c base z PX = sv c base u PX := by show wordsVal z.mem _ _ _ = _; rw [hzm]
  obtain pyz : sv c base z PY = sv c base u PY := by show wordsVal z.mem _ _ _ = _; rw [hzm]
  refine ⟨eE.trans hX, eQ.trans hY, ?_, by rw [pxz]; exact px, by rw [pyz]; exact py, ?_, ?_⟩
  · rw [fw, f]
    unfold mask32
    by_cases h : PeerOk c base t ((s.mem q = 4 ∧ X < c.C.p) ∧ Y < c.C.p)
    · rw [ite_eq_left h, ite_eq_left (hP.mpr h)]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (hP.mp h'))]
  · rw [pxz, ex]
    by_cases h : PeerOk c base t ((s.mem q = 4 ∧ X < c.C.p) ∧ Y < c.C.p)
    · rw [ite_eq_left h, ite_eq_left (hP.mpr h), eE]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (hP.mp h'))]
  · rw [pyz, ey]
    by_cases h : PeerOk c base t ((s.mem q = 4 ∧ X < c.C.p) ∧ Y < c.C.p)
    · rw [ite_eq_left h, ite_eq_left (hP.mpr h), eQ]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (hP.mp h'))]

/-- `[outW]` misses the constants and the saved registers. -/
theorem fixedOk_outW (hn : c.n < 10) : FixedOk c [Mont.outW] := fun w hw => by
  rw [List.mem_singleton.mp hw]
  have hsz : size = 8192 := rfl
  exact Or.inr (by have := sl_le c hn (i := 12) (by decide); show _ ≤ 8192; omega_arith)

/-- `peerCall i`: as `peer_ok`, with the checks of `x` and `y` by a call of
`vg_ec<n>_check_peer`, whose return address is below `esp`, past the
working space. -/
theorem peerCall_ok (hc : CfgOk c) {base : Addr} {s : State} (hs : Scr s base size c.dep) {q32 : BitVec 32}
    {i : Nat} (hq : ∀ t : State, t.gpr .esp = s.gpr .esp → t.rd ++ t.wr = s.rd ++ s.wr →
      Outside base 0 size s.mem t.mem → readSrc t (.mem (Cfg.argOp i)) = some q32)
    (hqfit : q32.toNat + (1 + 2 * c.C.len) ≤ 2 ^ 32)
    (hin : (⟨q32.setWidth 64, 1 + 2 * c.C.len⟩ : Region) ∈ s.rd ++ s.wr)
    (hd : Region.Disjoint ⟨q32.setWidth 64, 1 + 2 * c.C.len⟩ ⟨base, size⟩) (hmp : sv c base s MP = c.C.p)
    (hst : ∀ r ∈ s.wr, Region.Disjoint (below (s.gpr .esp) (24 + c.dep)) r)
    (hsp24 : 24 + c.dep ≤ (s.gpr .esp).toNat) (hns : NoSp (.block (Impl.Ecdh.X86.Cfg.peerChecks c))) :
    WP isa (Impl.Ecdh.X86.Cfg.peerCall c i) s fun s' =>
      Scr s' base size c.dep ∧ Keeps [.eax, .ebx, .edx] s s' ∧
      Unch base (slW c [R2P, BP, E, QY] ++ [(c.sl FLAG, 4)] ++ [Mont.outW]) s.mem s'.mem ∧
      sv c base s' R2P = c.R * c.R % c.C.p ∧ sv c base s' BP = c.mont c.C.b ∧
      sv c base s' E = ofBytes (Spec.Ecdsa.bytesAt s.mem (q32.setWidth 64 + BitVec.ofNat 64 1) c.C.len) ∧
      sv c base s' QY =
        ofBytes (Spec.Ecdsa.bytesAt s.mem (q32.setWidth 64 + BitVec.ofNat 64 (1 + c.C.len)) c.C.len) ∧
      flagW c base s' = flagW c base s &&& mask32 (s.mem (q32.setWidth 64) = 4) &&&
        mask32 (sv c base s' E < c.C.p) &&& mask32 (sv c base s' QY < c.C.p) := by
  have h0 := hc.n0
  have h7 := hc.n10
  have hn := hs.nowrap
  have hsz : size = 8192 := rfl
  unfold Impl.Ecdh.X86.Cfg.peerCall
  refine WP.seq (WP.mono (peerFront_ok hc hs hq hqfit hin hd) fun s₈ ⟨hs₈, k₈, U₈, r2, bp, xE, yQ, f₈⟩ => ?_)
  obtain esp₈ : s₈.gpr .esp = s.gpr .esp := k₈.1 _ (by decide)
  obtain hst₈ : ∀ r ∈ s₈.wr, Region.Disjoint (below (s₈.gpr .esp) (24 + c.dep)) r := fun r hr => by
    rw [k₈.2.2] at hr; rw [esp₈]; exact hst r hr
  obtain hsp₈ : 24 + c.dep ≤ (s₈.gpr .esp).toNat := by rw [esp₈]; exact hsp24
  obtain ⟨hsE, -, -, U₀, -, -⟩ := callEntry_ws hs₈ hst₈ hsp₈
  obtain ap0 : ∀ {j}, j < 45 → ∀ w ∈ [Mont.outW], c.sl j + 8 * c.n ≤ w.1 ∨ w.1 + w.2 ≤ c.sl j :=
    fun hj w hw => by rw [List.mem_singleton.mp hw]; exact Or.inl (by have := sl_le c h7 hj; omega_arith)
  obtain sv0 : ∀ {j}, j < 45 → sv c base s₈.callEntry j = sv c base s₈ j := fun hj =>
    U₀.wordsVal (ap0 hj) (by have := sl_le c h7 hj; omega_arith)
  obtain flE : flagW c base s₈.callEntry = flagW c base s₈ := by
    simp only [flagW]
    exact Unch.readW32 U₀ (fun w hw => by
      rw [List.mem_singleton.mp hw]
      exact Or.inl (show c.sl FLAG + 4 ≤ 8192 by have := sl_le c h7 (i := FLAG) (by decide); omega_arith))
      (by have := sl_le c h7 (i := FLAG) (by decide); omega_arith)
  obtain hmpE : sv c base s₈.callEntry MP = c.C.p := by
    rw [sv0 (by decide)]
    exact (sv_unch U₈ h7 hn (i := MP) (by decide)
      (apart_append (apart_slW (by decide)) (apart_flag h0 (by decide)))).trans hmp
  refine WP.mono (WP.callWs hs₈ hst₈ hsp₈ ⟨hns, Nat.zero_le _⟩ ?_) fun s' ⟨_, q⟩ => q
  refine WP.mono (checks_ok hc hsE hmpE) fun u ⟨hsu, k₉, O₉, f₉⟩ => ?_
  obtain e₉ : ∀ {j}, j < 45 → j ≠ FLAG → sv c base u j = sv c base s₈ j := fun hj hf =>
    (sv_flag O₉ h0 h7 hn hj hf).trans (sv0 hj)
  obtain gE : ∀ r, r ∉ [Reg.eax, .edx] → r ≠ .esp → u.gpr r = s₈.gpr r := fun r hr he => by
    rw [k₉.1 r hr, State.callEntry_gpr _ he]
  refine ⟨k₉.mono (by decide), hs₈.of_eq (by rw [RegUpd.gpr_setReg_of_ne _ _ (by decide), gE _ (by decide) (by decide)])
      (by rw [RegUpd.gpr_setReg_self]) (by rw [RegUpd.wr_setReg, k₉.2.2, State.callEntry_wr]),
    ⟨fun r hr => ?_, by rw [RegUpd.rd_setReg, k₉.2.1, State.callEntry_rd, k₈.2.1],
      by rw [RegUpd.wr_setReg, k₉.2.2, State.callEntry_wr, k₈.2.2]⟩,
    ((U₈.trans U₀).trans O₉.unch).mono fun w hw => ?_,
    (e₉ (by decide) (by decide)).trans r2, (e₉ (by decide) (by decide)).trans bp,
    (e₉ (by decide) (by decide)).trans xE, (e₉ (by decide) (by decide)).trans yQ, ?_⟩
  · by_cases he : r = .esp
    · rw [he, RegUpd.gpr_setReg_self, esp₈]
    · rw [RegUpd.gpr_setReg_of_ne _ _ he,
        gE r (fun h => hr ((show ∀ x ∈ [Reg.eax, .edx], x ∈ [Reg.eax, .ebx, .edx] by decide) r h)) he, k₈.1 r hr]
  · rcases List.mem_append.mp hw with hw | hw
    · exact hw
    · exact List.mem_append_left _ (List.mem_append_right _ hw)
  · change flagW c base u = _
    rw [f₉, flE, f₈, sv0 (by decide), sv0 (by decide)]
    change _ = _ &&& _ &&& mask32 (sv c base u E < c.C.p) &&& mask32 (sv c base u QY < c.C.p)
    rw [e₉ (j := E) (by decide) (by decide), e₉ (j := QY) (by decide) (by decide)]

/-- The checks of the key that argument `i` points to, and the point
multiplied (`checkKey`), from a state whose flag is all ones. -/
theorem checkKey_ok (hc : CfgOk c) {base : Addr} {s : State} (hs : Scr s base size c.dep)
    {g : Reg → BitVec 32} (F : Fixed c base g s.mem) {q32 : BitVec 32} {i : Nat}
    (hq : ∀ t : State, t.gpr .esp = s.gpr .esp → t.rd ++ t.wr = s.rd ++ s.wr →
      Outside base 0 size s.mem t.mem → readSrc t (.mem (Cfg.argOp i)) = some q32)
    (hqfit : q32.toNat + (1 + 2 * c.C.len) ≤ 2 ^ 32)
    (hin : (⟨q32.setWidth 64, 1 + 2 * c.C.len⟩ : Region) ∈ s.rd ++ s.wr)
    (hd : Region.Disjoint ⟨q32.setWidth 64, 1 + 2 * c.C.len⟩ ⟨base, size⟩)
    (hfl : flagW c base s = BitVec.allOnes 32)
    (hst : ∀ r ∈ s.wr, Region.Disjoint (below (s.gpr .esp) c.stk) r)
    (hsp24 : c.stk ≤ (s.gpr .esp).toNat)
    (hsp : SpOk (Impl.Ecdh.X86.Cfg.checkKey c i) c.stk) :
    WP isa (Impl.Ecdh.X86.Cfg.checkKey c i) s (CkPost c base s (q32.setWidth 64)) := by
  have h0 := hc.n0
  have h7 := hc.n10
  have hn := hs.nowrap
  have hsz : size = 8192 := rfl
  obtain hmp := F.mp
  unfold Impl.Ecdh.X86.Cfg.checkKey at hsp ⊢
  split
  · rename_i hcall
    rw [ite_eq_left hcall] at hsp
    obtain he : 24 + (c.stk - 24) = c.stk := by have := Cfg.stk_ge24 c; omega_arith
    obtain hde : c.dep ≤ c.stk - 24 := by have := Cfg.stk_ge24d c; omega_arith
    obtain hspB : SpOk (Impl.Ecdh.X86.Cfg.checkBody c) (20 + (c.stk - 24)) :=
      ⟨(SpOk.right hsp).1, by
        have h := (SpOk.right hsp).2; have := Cfg.stk_ge24 c
        change stackUse (Impl.Ecdh.X86.Cfg.checkBody c) + 4 ≤ c.stk at h; omega_arith⟩
    refine WP.seq (WP.mono (peerFront_ok hc hs hq hqfit hin hd) fun s₈ ⟨hs₈, k₈, U₈, r2, bp, xE, yQ, f₈⟩ => ?_)
    obtain esp₈ : s₈.gpr .esp = s.gpr .esp := k₈.1 _ (by decide)
    obtain hst₈ : ∀ r ∈ s₈.wr, Region.Disjoint (below (s₈.gpr .esp) (24 + (c.stk - 24))) r := fun r hr => by
      rw [k₈.2.2] at hr; rw [esp₈, he]; exact hst r hr
    obtain hsp₈ : 24 + (c.stk - 24) ≤ (s₈.gpr .esp).toNat := by rw [esp₈, he]; exact hsp24
    obtain ⟨hsE', -, -, U₀, -, -⟩ := callEntry_ws hs₈ hst₈ hsp₈
    obtain hsE := hsE'.mono hde
    obtain ap0 : ∀ {j}, j < 45 → ∀ w ∈ [Mont.outW], c.sl j + 8 * c.n ≤ w.1 ∨ w.1 + w.2 ≤ c.sl j :=
      fun hj w hw => by rw [List.mem_singleton.mp hw]; exact Or.inl (by have := sl_le c h7 hj; omega_arith)
    obtain sv0 : ∀ {j}, j < 45 → sv c base s₈.callEntry j = sv c base s₈ j := fun hj =>
      U₀.wordsVal (ap0 hj) (by have := sl_le c h7 hj; omega_arith)
    obtain UE : Unch base (slW c [R2P, BP, E, QY] ++ [(c.sl FLAG, 4)] ++ [Mont.outW]) s.mem s₈.callEntry.mem :=
      U₈.trans U₀
    obtain FE : Fixed c base g s₈.callEntry.mem :=
      F.unch h7 hn (((fixedOk_slW (l := [R2P, BP, E, QY]) (by decide)).append fixedOk_flag).append
        (fixedOk_outW h7)) UE
    obtain flE : flagW c base s₈.callEntry = flagW c base s₈ := by
      simp only [flagW]
      exact Unch.readW32 U₀ (fun w hw => by
        rw [List.mem_singleton.mp hw]
        exact Or.inl (show c.sl FLAG + 4 ≤ 8192 by have := sl_le c h7 (i := FLAG) (by decide); omega_arith))
        (by have := sl_le c h7 (i := FLAG) (by decide); omega_arith)
    refine WP.mono (WP.callWs hs₈ hst₈ hsp₈ hspB (Q := CkPost c base s (q32.setWidth 64)) ?_) fun s' ⟨_, q⟩ => q
    unfold Impl.Ecdh.X86.Cfg.checkBody
    refine WP.seq (WP.mono (checks_ok hc hsE FE.mp) fun s₉ ⟨hs₉, k₉, O₉, f₉⟩ => ?_)
    obtain F₉ : Fixed c base g s₉.mem := FE.unch h7 hn fixedOk_flag O₉.unch
    obtain e₉ : ∀ {j}, j < 45 → j ≠ FLAG → sv c base s₉ j = sv c base s₈ j := fun hj hf =>
      (sv_flag O₉ h0 h7 hn hj hf).trans (sv0 hj)
    obtain hf₉ : flagW c base s₉ = mask32 ((s.mem (q32.setWidth 64) = 4 ∧
        sv c base s₉ E < c.C.p) ∧ sv c base s₉ QY < c.C.p) := by
      rw [f₉, flE, f₈, hfl, BitVec.allOnes_and, sv0 (by decide), sv0 (by decide), mask32_and, mask32_and,
        e₉ (j := E) (by decide) (by decide), e₉ (j := QY) (by decide) (by decide)]
    refine WP.mono (validate_ok hc hs₉ F₉ (by rw [e₉ (by decide) (by decide)]; exact r2)
      (by rw [e₉ (by decide) (by decide)]; exact bp) hf₉)
      fun u ⟨hsu, gu, rdu, wru, Uv, V⟩ => ?_
    obtain ⟨eX, eY, rest⟩ := ck_of_validate (z := u.setReg .esp (s₈.gpr .esp)) hc hn rfl rfl rfl V Uv
    obtain gE : ∀ r, r ∉ clob → u.gpr r = s₈.callEntry.gpr r := fun r hr => by
      rw [gu r hr, k₉.1 r (fun h => hr ((show ∀ x ∈ [Reg.eax, .edx], x ∈ clob by decide) r h))]
    refine ⟨⟨fun r hr => gE r (fun h => hr ((show ∀ x ∈ clob, x ∈ powClob by decide) r h)),
      by rw [rdu, k₉.2.1], by rw [wru, k₉.2.2]⟩, ?_⟩
    refine ⟨hs₈.of_eq (by rw [RegUpd.gpr_setReg_of_ne _ _ (by decide), gE _ (by decide),
        State.callEntry_gpr _ (by decide)]) (by rw [RegUpd.gpr_setReg_self])
        (by rw [RegUpd.wr_setReg, wru, k₉.2.2, State.callEntry_wr]),
      fun r hr => ?_, by rw [RegUpd.rd_setReg, rdu, k₉.2.1, State.callEntry_rd, k₈.2.1],
      by rw [RegUpd.wr_setReg, wru, k₉.2.2, State.callEntry_wr, k₈.2.2], ?_,
      eX.trans ((e₉ (j := E) (by decide) (by decide)).trans xE),
      eY.trans ((e₉ (j := QY) (by decide) (by decide)).trans yQ), rest⟩
    · by_cases he : r = .esp
      · rw [he, RegUpd.gpr_setReg_self, esp₈]
      · rw [RegUpd.gpr_setReg_of_ne _ _ he, gE r hr, State.callEntry_gpr _ he,
          k₈.1 r (fun h => hr ((show ∀ x ∈ [Reg.eax, .ebx, .edx], x ∈ clob by decide) r h))]
    · refine ((UE.trans O₉.unch).trans Uv).mono fun w hw => ?_
      rcases List.mem_append.mp hw with hw | hw
      · rcases List.mem_append.mp hw with hw | hw
        · rcases List.mem_append.mp hw with hw | hw
          · exact List.mem_append_left _ hw
          · rw [List.mem_singleton.mp hw]
            exact List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ (by simp [wkW])))
        · exact List.mem_append_right _ (List.mem_append_right _ hw)
      · exact List.mem_append_right _ hw
  · rename_i hcall
    rw [ite_eq_right hcall] at hsp
    obtain hde := Cfg.stk_ge24d c
    refine WP.seq (WP.mono (peerCall_ok hc hs hq hqfit hin hd hmp
      (fun r hr => (hst r hr).sub_left (below_le_sub hde hsp24)) (Nat.le_trans hde hsp24) (SpOk.right (SpOk.left hsp)).1)
      fun s₃ ⟨hs₃, k₃, U₃, r2, bp, xE, yQ, f₃⟩ => ?_)
    obtain F₃ : Fixed c base g s₃.mem :=
      F.unch h7 hn (((fixedOk_slW (l := [R2P, BP, E, QY]) (by decide)).append fixedOk_flag).append
        (fixedOk_outW h7)) U₃
    obtain hf₃ : flagW c base s₃ = mask32 ((s.mem (q32.setWidth 64) = 4 ∧
        sv c base s₃ E < c.C.p) ∧ sv c base s₃ QY < c.C.p) := by
      rw [f₃, hfl, BitVec.allOnes_and, mask32_and, mask32_and]
    refine WP.mono (validate_ok hc hs₃ F₃ r2 bp hf₃) fun u ⟨hsu, gu, rdu, wru, Uv, V⟩ => ?_
    obtain ⟨eX, eY, rest⟩ := ck_of_validate (z := u) hc hn rfl rfl rfl V Uv
    refine ⟨hsu, fun r hr => by rw [gu r hr, k₃.1 r (fun h => hr ((show ∀ x ∈ [Reg.eax, .ebx, .edx], x ∈ clob by decide) r h))],
      by rw [rdu, k₃.2.1], by rw [wru, k₃.2.2], (U₃.trans Uv).mono fun w hw => ?_, eX.trans xE, eY.trans yQ, rest⟩
    rcases List.mem_append.mp hw with hw | hw
    · rcases List.mem_append.mp hw with hw | hw
      · exact List.mem_append_left _ hw
      · rw [List.mem_singleton.mp hw]
        exact List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ (by simp [wkW])))
    · exact List.mem_append_right _ hw

/-!
## `[d]P` and `Z^(p-2)`

The windows of `Cfg.ecdhMul` on the point at `PX`, `PY` (`ecdhMul_ok`,
`Proof/Ecdsa/X86/Window.lean`), then the signature's power (`ladPow_ok`, as
`stage₂`): `R` represents `[k]P`. The signature's ladder with its point at
`PX`, `PY`, `ONEP` (`ladderQ`), whose slots are apart as `ladder_ok` needs
(`ladLayQ`, `ladWkQ`, as `ladLay` and `ladWk`), is verification's `[v]Q`.
-/

theorem ladLayQ (hc : CfgOk c) : LadLay (Impl.Ecdh.X86.Cfg.ladderQ c) size := by
  have hn := hc.n0
  have h7 := hc.n10
  refine ⟨?_, rcbApart_of hn (lw := [T0, T1, T2, T3, T4, T5, DX, DY, DZ])
      (lr := [AP, B3P, RX, RY, RZ, RX, RY, RZ]) rfl rfl (by decide) (by decide),
    rcbApart_of hn (lw := [T0, T1, T2, T3, T4, T5, TX, TY, TZ])
      (lr := [AP, B3P, DX, DY, DZ, PX, PY, ONEP]) rfl rfl (by decide) (by decide), ?_,
    ⟨fun h => by have := sl_inj c hn h; exact absurd this (by decide),
      fun h => by have := sl_inj c hn h; exact absurd this (by decide),
      fun h => by have := sl_inj c hn h; exact absurd this (by decide)⟩, ?_,
    ⟨show 1 ≤ 64 * c.n by omega_arith, show 64 * c.n < 2 ^ 16 by omega_arith⟩,
    bitsAt_le c h7 (j := 0) (by decide), ?_⟩
  · exact lay_map hc rfl rfl rfl (l := [AP, B3P, PX, PY, ONEP, RX, RY, RZ, T0, T1, T2, T3, T4, T5,
      DX, DY, DZ, TX, TY, TZ]) (by decide)
  · exact map_sl_disj hn (l₁ := [AP, B3P, PX, PY, ONEP])
      (l₂ := [RX, RY, RZ, T0, T1, T2, T3, T4, T5, DX, DY, DZ, T0, T1, T2, T3, T4, T5, TX, TY, TZ])
      (by decide)
  · exact map_sl_disj hn (l₁ := [RX, RY, RZ]) (l₂ := [DX, DY, DZ, TX, TY, TZ]) (by decide)
  · intro w hw
    simp only [ladW, List.mem_append, List.mem_map, List.mem_singleton] at hw
    rcases hw with ⟨y, hy, rfl⟩ | rfl
    · have hy' : y ∈ [RX, RY, RZ, T0, T1, T2, T3, T4, T5, DX, DY, DZ, T0, T1, T2, T3, T4, T5, TX,
          TY, TZ].map c.sl := hy
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hy'
      obtain hl : ∀ i ∈ [RX, RY, RZ, T0, T1, T2, T3, T4, T5, DX, DY, DZ, T0, T1, T2, T3, T4, T5, TX,
          TY, TZ], i < 45 := by decide
      exact Or.inr (sl_below_bits c (hl i hi) 0 0)
    · exact Or.inr (sl_below_bits c (i := TMP) (by decide) 0 0)

theorem ladWkQ (hc : CfgOk c) : LadWk (Impl.Ecdh.X86.Cfg.ladderQ c) c.SP c.C.p size c.wk where
  fn := hc.fp.2.2
  k := hc.fp.1
  fm := hc.fp.2.1
  size := rfl
  own := rfl
  sl := by
    have e : ladSlots (Impl.Ecdh.X86.Cfg.ladderQ c) = [AP, B3P, PX, PY, ONEP, RX, RY, RZ, T0, T1, T2, T3,
      T4, T5, DX, DY, DZ, TX, TY, TZ].map c.sl := rfl
    rw [e]
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    have : ∀ i ∈ [AP, B3P, PX, PY, ONEP, RX, RY, RZ, T0, T1, T2, T3, T4, T5, DX, DY, DZ, TX, TY, TZ],
      i < 45 := by decide
    exact sl_below_wk c (this i hi)
  mo := sl_below_wk c (i := MP) (by decide)
  tmp := sl_below_wk c (i := TMP) (by decide)
  bits := wk_below_bits c 0
  bits_top := by have := bitsAt_le c hc.n10 (j := 0) (by decide); exact this

/-- The ladder's slots are below the point functions'. -/
theorem ladPtQ (h : 3 ≤ c.n ∧ c.n ≤ 6) : Point.LadPt (Impl.Ecdh.X86.Cfg.ladderQ c) where
  k3 := h.1
  sl := by
    have e : ladSlots (Impl.Ecdh.X86.Cfg.ladderQ c) = [AP, B3P, PX, PY, ONEP, RX, RY, RZ, T0, T1, T2, T3,
      T4, T5, DX, DY, DZ, TX, TY, TZ].map c.sl := rfl
    rw [e]
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    have : ∀ i ∈ [AP, B3P, PX, PY, ONEP, RX, RY, RZ, T0, T1, T2, T3, T4, T5, DX, DY, DZ, TX, TY, TZ],
      i < 45 := by decide
    exact sl_below_pt h.2 (this i hi)
  mo := sl_below_pt h.2 (i := MP) (by decide)

theorem ladWxQ_eq (c : Cfg) : ladWx (Impl.Ecdh.X86.Cfg.ladderQ c) c.wk = slW c [RX, RY, RZ, T0, T1, T2, T3,
    T4, T5, DX, DY, DZ, T0, T1, T2, T3, T4, T5, TX, TY, TZ, TMP] ++ wkW c := rfl

/-- What the multiplication and the power leave: `R` represents `[k]P`. -/
structure LadPost (c : Cfg) (base : Addr) (k : Nat) (P : Point c.C) (s s' : State) : Prop where
  scr : Scr s' base size c.dep
  gpr : ∀ r, r ∉ powClob → s'.gpr r = s.gpr r
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr
  unch : Unch base (winTW c ++ pwW c) s.mem s'.mem
  q : Rep c.C (tmv c.C c.n base s' (c.sl RX)) (tmv c.C c.n base s' (c.sl RY)) (tmv c.C c.n base s' (c.sl RZ))
    (mul k P)
  acc_lt : sv c base s' ACC < c.C.p
  acc : toM c.C.p (2 ^ (64 * c.n)) (sv c base s' ACC) = tmv c.C c.n base s' (c.sl RZ) ^ (c.C.p - 2)
  rz_lt : sv c base s' RZ < c.C.p

/-- `[k]P` by the windows (`ecdhMul`), for the affine point `P` of the curve
at `PX`, `PY` and `k < 2^(8 len)` in table 0, then `Z^(p-2)`. -/
theorem ladPow_ok (hc : CfgOk c) (hC : Law c.C) {s₀ : State} {base : Addr} {s : State} (K : Keep c s₀ base s)
    (hst : ∀ r ∈ s₀.wr, Region.Disjoint (below (s₀.gpr .esp) c.stk) r)
    (hsp₁ : SpOk (c.ecdhMul PX PY) (24 + c.dep)) (hsp₂ : SpOk c.pPow c.stk) {k : Nat} {P : Point c.C}
    (hP : onCurve c.C P = true) (hk : k < 2 ^ (8 * c.C.len))
    (hpx : sv c base s PX < c.C.p) (hpy : sv c base s PY < c.C.p)
    (hG : Rep c.C (tmv c.C c.n base s (c.sl PX)) (tmv c.C c.n base s (c.sl PY)) 1 P)
    (ht₀ : ∀ t < 64 * c.n, s.mem (off base (bitsAt c.n 0 + t)) = if k.testBit t then 1 else 0)
    (ht₁ : c.readsP = true → ∀ t < 64 * c.n, s.mem (off base (bitsAt c.n 1 + t)) = if (c.C.p - 2).testBit t then 1 else 0)
    {rest : Prog isa} {R : State → Prop}
    (h : ∀ s', LadPost c base k P s s' → Frame (s₀.wr ++ [below (s₀.gpr .esp) c.stk]) s₀.mem s'.mem →
      WP isa rest s' R) :
    WP isa (.seq (c.ecdhMul PX PY) (.seq c.pPow rest)) s R := by
  have hs := K.scr
  have F := K.fixed
  have h7 := hc.n10
  have hn := hs.nowrap
  have hlen := hc.len_hi
  obtain s24 : Region.Sub (below (s₀.gpr .esp) (24 + c.dep)) (below (s₀.gpr .esp) c.stk) :=
    below_le_sub (Cfg.stk_ge24d c) K.sp_lo
  refine WP.seq (K.withSp (hsp₁.le (Cfg.stk_ge24d c)) (WP.mono (ecdhMul_ok hc hC (px := PX) (py := PY)
    (by decide) (by decide) hs F.mp F.ap F.b3p F.zero F.onep hpx hpy hP hG hk
    (fun t ht => ht₀ t (Nat.lt_of_lt_of_le ht (by omega_using [hlen])))
    (fun r hr => by rw [K.wr] at hr; rw [K.esp]; exact (hst r hr).sub_left s24)
    (by rw [K.esp]; exact Nat.le_trans (Cfg.stk_ge24d c) K.sp_lo) hsp₁)
    fun s₅ ⟨K₅, U₅, L₅, R₅⟩ f₅ => ?_))
  obtain hs₅ := hs.of_keeps K₅ (by decide)
  obtain F₅ := F.unch h7 hn ((winW_winTW h7).fixedOk h7) U₅
  obtain M₅ := modP_of hc F₅.mp
  obtain k₅ : Keep c s₀ base s₅ := ⟨hs₅, by rw [K₅.1 _ (by decide), K.esp], by rw [K₅.2.1, K.rd],
    by rw [K₅.2.2, K.wr], F₅, f₅, K.sp_lo⟩
  obtain rz₅ : wordsVal s₅.mem base (c.sl RZ) c.n < c.C.p := L₅ RZ (by decide)
  refine WP.seq (k₅.withSp hsp₂ (WP.mono (pPow_ok hc hs₅ (k₅.stack24 hst) k₅.sp24 hsp₂.1 M₅ rz₅
    F₅.onep (fun hr t ht => by
      show s₅.mem (off base (bitsAt c.n 1 + t)) = _
      rw [tbl_unch U₅ h7 (j := 1) (by decide) ht ((winW_winTW h7).apart_bits h7 (by decide) ht)]
      exact ht₁ hr t ht)
    (show c.C.p - 2 < 2 ^ (64 * c.n) by have := hc.p_lt; omega_arith)) fun s₆ ⟨K₆, U₆, lt₆, v₆⟩ f₆ => h s₆ ?_ f₆))
  obtain r₆ : ∀ {i}, i < 45 → i ∉ [ACC, PT, TMP] → sv c base s₆ i = sv c base s₅ i := fun hi h₁ =>
    sv_unch U₆ h7 hn hi (apart_pwW hi h₁)
  refine ⟨hs₅.of_keeps K₆ (by decide), fun r hr => by rw [K₆.1 r hr, K₅.1 r hr],
    by rw [K₆.2.1, K₅.2.1], by rw [K₆.2.2, K₅.2.2], U₅.trans U₆, ?_, lt₆, ?_, ?_⟩
  · show Rep c.C (toM _ _ (sv c base s₆ RX)) (toM _ _ (sv c base s₆ RY)) (toM _ _ (sv c base s₆ RZ)) _
    rw [r₆ (i := RX) (by decide) (by decide), r₆ (i := RY) (by decide) (by decide),
      r₆ (i := RZ) (by decide) (by decide)]
    exact R₅
  · show _ = toM _ _ (sv c base s₆ RZ) ^ _
    rw [r₆ (i := RZ) (by decide) (by decide)]
    exact v₆
  · rw [r₆ (i := RZ) (by decide) (by decide)]; exact rz₅

end VG.Proof.Ecdh.X86
