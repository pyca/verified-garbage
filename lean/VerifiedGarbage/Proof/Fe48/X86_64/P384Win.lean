module

public import VerifiedGarbage.Proof.Fe48.X86_64.P384Loop
import VerifiedGarbage.Proof.Mont.X86_64.CsubS
import VerifiedGarbage.Proof.Mont.X86_64.MulPX
import VerifiedGarbage.Proof.Mont.X86_64.Chain
import VerifiedGarbage.Proof.Weierstrass.X86_64.Unch
import VerifiedGarbage.Proof.MlKem.X86_64.Wp
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.PowLit
import VerifiedGarbage.Proof.Weierstrass.X86_64.Fprog
import VerifiedGarbage.Proof.Weierstrass.X86_64.Copy
import VerifiedGarbage.Proof.Weierstrass.X86_64.Loop
import VerifiedGarbage.Proof.Weierstrass.WinJacMath

-- separate module: the window method for any working space, proved without the code of ECDH

/-!
# P-384 on x86-64 with AVX512_IFMA: the accumulator out of the vectors
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.P384

open VG VG.X86_64
open VG.Proof.Weierstrass VG.Proof.Weierstrass.X86_64
open VG.Impl.Fe48.X86_64.P384
open VG.Impl.Mont.X86_64 (sc)
open VG.Impl.Mont (Mod)
open VG.Proof.Mont VG.Proof.Mont.X86_64
open VG.Proof.X25519.X86_64 (Keeps)
open VG.Proof.MlKem.X86_64 (WP.keep)

/-- The word of limb `i` of lane `l` of slot `ST`. -/
def lw (base : Addr) (m : Mem) (l i : Nat) : BitVec 64 := word m base (3008 + 32 * i + 8 * l)

theorem packO_val (a b c d : BitVec 64) : (a <<< 48).toNat + 2 ^ 64 * ((a >>> 16).toNat + 2 ^ 64 * ((b <<< 16).toNat + 2 ^ 64 * ((c <<< 48 ||| b >>> 48).toNat +
    2 ^ 64 * ((c >>> 16).toNat + 2 ^ 64 * ((d <<< 16).toNat + 2 ^ 64 * (d >>> 48).toNat))))) =
    2 ^ 48 * a.toNat + 2 ^ 144 * b.toNat + 2 ^ 240 * c.toNat + 2 ^ 336 * d.toNat := by
  have ha := a.isLt; have hb := b.isLt; have hc := c.isLt; have hd := d.isLt
  rw [BitVec.toNat_or, Nat.or_comm]
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  rw [show c.toNat * 2 ^ 48 % 2 ^ 64 = c.toNat % 2 ^ 16 * 2 ^ 48 by omega, shl_or (by omega)]
  omega

theorem packE_val (a b c d : BitVec 64) : a.toNat + 2 ^ 64 * ((b <<< 32).toNat + 2 ^ 64 * ((b >>> 32).toNat + 2 ^ 64 * (c.toNat +
    2 ^ 64 * ((d <<< 32).toNat + 2 ^ 64 * (d >>> 32).toNat)))) =
    a.toNat + 2 ^ 96 * b.toNat + 2 ^ 192 * c.toNat + 2 ^ 288 * d.toNat := by
  have ha := a.isLt; have hb := b.isLt; have hc := c.isLt; have hd := d.isLt
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  omega

theorem la_eq (l i : Nat) : la Impl.Fe48.X86_64.P384.ST l i = 3008 + 32 * i + 8 * l := by unfold la Impl.Fe48.X86_64.P384.ST SLOTS; omega

section
variable {base : Addr} {size : Nat} {s : State}

theorem packO_ok (hs : Scr s base size) (hz : 3536 ≤ size) {l : Nat} (hl : l < 4) :
    WP isa (.block (packO l)) s fun t => (regsVal t [.r8, .rax, .r9, .r10, .rdx, .r11] + 2 ^ 384 * (t.gpr .r14).toNat =
      2 ^ 48 * (lw base s.mem l 1).toNat + 2 ^ 144 * (lw base s.mem l 3).toNat + 2 ^ 240 * (lw base s.mem l 5).toNat + 2 ^ 336 * (lw base s.mem l 7).toNat ∧
      t.mem = s.mem) ∧ KeepRegs [.rax, .rcx, .rdx, .r8, .r9, .r10, .r11, .r14] s t := by
  have hdi := hs.rdi
  have hn := hs.nowrap
  have e (t : State) (i : Nat) : t.ea (sc (la Impl.Fe48.X86_64.P384.ST l i)) = t.gpr .rdi + BitVec.ofNat 64 (3008 + 32 * i + 8 * l) := by rw [la_eq]; exact ea_sc t _
  have r (i : Nat) (hi : i < 8) : InRegions (s.rd ++ s.wr) (base + BitVec.ofNat 64 (3008 + 32 * i + 8 * l)) 8 :=
    ⟨_, List.mem_append_right _ hs.wr, Offset.contains_base base (by omega) (by omega)⟩
  obtain r1 := r 1 (by decide); obtain r3 := r 3 (by decide); obtain r5 := r 5 (by decide); obtain r7 := r 7 (by decide)
  refine wpk _ (WP.mono (Q := fun t : State => (t.gpr .r8 = lw base s.mem l 1 <<< 48 ∧ t.gpr .rax = lw base s.mem l 1 >>> 16 ∧ t.gpr .r9 = lw base s.mem l 3 <<< 16 ∧
    t.gpr .r10 = (lw base s.mem l 5 <<< 48 ||| lw base s.mem l 3 >>> 48) ∧ t.gpr .rdx = lw base s.mem l 5 >>> 16) ∧
    (t.gpr .r11 = lw base s.mem l 7 <<< 16 ∧ t.gpr .r14 = lw base s.mem l 7 >>> 48) ∧ t.mem = s.mem) ?_
    fun t ⟨⟨a1, a2, a3, a4, a5⟩, ⟨a6, a7⟩, hm⟩ => ⟨?_, hm⟩) rfl
  · rw [packO]
    xrun [e, hdi, r1, r3, r5, r7]
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
  · refine Eq.trans ?_ (packO_val (lw base s.mem l 1) (lw base s.mem l 3) (lw base s.mem l 5) (lw base s.mem l 7))
    simp only [regsVal, a1, a2, a3, a4, a5, a6, a7]
    omega

theorem packE_ok (hs : Scr s base size) (hz : 3536 ≤ size) {l : Nat} (hl : l < 4) :
    WP isa (.block (packE l)) s fun t => (regsVal t [.r8, .r9, .r10, .r11, .r12, .r13] =
      (lw base s.mem l 0).toNat + 2 ^ 96 * (lw base s.mem l 2).toNat + 2 ^ 192 * (lw base s.mem l 4).toNat + 2 ^ 288 * (lw base s.mem l 6).toNat ∧
      t.mem = s.mem) ∧ KeepRegs [.r8, .r9, .r10, .r11, .r12, .r13] s t := by
  have hdi := hs.rdi
  have hn := hs.nowrap
  have e (t : State) (i : Nat) : t.ea (sc (la Impl.Fe48.X86_64.P384.ST l i)) = t.gpr .rdi + BitVec.ofNat 64 (3008 + 32 * i + 8 * l) := by rw [la_eq]; exact ea_sc t _
  have r (i : Nat) (hi : i < 8) : InRegions (s.rd ++ s.wr) (base + BitVec.ofNat 64 (3008 + 32 * i + 8 * l)) 8 :=
    ⟨_, List.mem_append_right _ hs.wr, Offset.contains_base base (by omega) (by omega)⟩
  obtain r0 := r 0 (by decide); obtain r2 := r 2 (by decide); obtain r4 := r 4 (by decide); obtain r6 := r 6 (by decide)
  refine wpk _ (WP.mono (Q := fun t : State => (t.gpr .r8 = lw base s.mem l 0 ∧ t.gpr .r9 = lw base s.mem l 2 <<< 32 ∧ t.gpr .r10 = lw base s.mem l 2 >>> 32 ∧
    t.gpr .r11 = lw base s.mem l 4) ∧ (t.gpr .r12 = lw base s.mem l 6 <<< 32 ∧ t.gpr .r13 = lw base s.mem l 6 >>> 32) ∧ t.mem = s.mem) ?_
    fun t ⟨⟨a1, a2, a3, a4⟩, ⟨a5, a6⟩, hm⟩ => ⟨?_, hm⟩) rfl
  · rw [packE]
    xrun [e, hdi, r0, r2, r4, r6]
    exact ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
  · refine Eq.trans ?_ (packE_val (lw base s.mem l 0) (lw base s.mem l 2) (lw base s.mem l 4) (lw base s.mem l 6))
    simp only [regsVal, a1, a2, a3, a4, a5, a6]
    omega

/-- The number of a lane of slot `ST`. -/
def ln (base : Addr) (m : Mem) (l : Nat) : Nat :=
  (lw base m l 0).toNat + 2 ^ 48 * ((lw base m l 1).toNat + 2 ^ 48 * ((lw base m l 2).toNat + 2 ^ 48 * ((lw base m l 3).toNat +
    2 ^ 48 * ((lw base m l 4).toNat + 2 ^ 48 * ((lw base m l 5).toNat + 2 ^ 48 * ((lw base m l 6).toNat + 2 ^ 48 * (lw base m l 7).toNat))))))

theorem ln_unch {W : List (Nat × Nat)} {m m' : Mem} (hU : Unch base W m m') (hW : ∀ w ∈ W, w.1 + w.2 ≤ 2240 ∨ 3536 ≤ w.1) {l : Nat} (hl : l < 4) :
    ∀ i < 8, lw base m' l i = lw base m l i := fun i hi =>
  hU.word (fun w hw => by have := hW w hw; omega) (by omega)

theorem ln_eq {W : List (Nat × Nat)} {m m' : Mem} (hU : Unch base W m m') (hW : ∀ w ∈ W, w.1 + w.2 ≤ 2240 ∨ 3536 ≤ w.1) {l : Nat} (hl : l < 4) :
    ln base m' l = ln base m l := by
  have h := ln_unch hU hW hl
  unfold ln
  rw [h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide), h 5 (by decide), h 6 (by decide), h 7 (by decide)]

theorem pack_ok {M : Mod} {m : Nat} (hs : Scr s base size) (hz : 3536 ≤ size) (h6 : M.n = 6) (hM : ModOkW M size m s.mem base)
    (ht : M.tmp + 48 ≤ 2240 ∨ 3536 ≤ M.tmp) {l o : Nat} (hl : l < 4) (ho : o + 48 ≤ size) (ho' : o + 48 ≤ 2240 ∨ 3536 ≤ o)
    (hmo : M.mo + 48 ≤ o ∨ o + 48 ≤ M.mo) (hb : ln base s.mem l < 2 * m) :
    WP isa (.block (pack M l o)) s fun t => wordsVal t.mem base o 6 = ln base s.mem l % m ∧
      KeepRegs [.rax, .rcx, .rdx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14] s t ∧ Unch base [(o, 48), (M.tmp, 48)] s.mem t.mem := by
  have hn := hs.nowrap
  simp only [pack, List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (packO_ok hs hz hl) fun a ⟨⟨a1, am⟩, ka⟩ => ?_
  have ha := hs.of_keepRegs ka (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (stores_ok [.r8, .rax, .r9, .r10, .rdx, .r11] ha (o := o) (by simp only [List.length]; omega) (by decide)) fun b ⟨b1, kb, Ob⟩ => ?_
  have hb' := ha.of_keepRegs kb (by decide)
  have Ub : Unch base [(o, 48)] s.mem b.mem := by rw [← am]; exact Ob.unch
  have eb := ln_unch Ub (fun w hw => by simp only [List.mem_singleton] at hw; subst hw; exact ho') hl
  rw [WP.block_append_iff]
  refine WP.mono (packE_ok hb' hz hl) fun c ⟨⟨c1, cm⟩, kc⟩ => ?_
  have hc := hb'.of_keepRegs kc (by decide)
  rw [eb 0 (by decide), eb 2 (by decide), eb 4 (by decide), eb 6 (by decide)] at c1
  have c14 : c.gpr .r14 = a.gpr .r14 := by rw [kc.gpr _ (by decide), kb.gpr _ (by decide)]
  rw [WP.block_append_iff]
  refine WP.mono (chainAdd_ok hc (t := .r8) (ts := [.r9, .r10, .r11, .r12, .r13]) (b := o)
    (by simp only [List.length]; omega) (by unfold Fresh; decide)) fun d ⟨cy, dc, d1, kd⟩ => ?_
  have hd := hc.of_keeps kd (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (adcZ_ok d .r14 dc) fun e ⟨cy', _, e1, ke⟩ => ?_
  have he := hd.of_keeps ke (by decide)
  have em : e.mem = b.mem := by rw [ke.2.1, kd.2.1, cm]
  have hmlt : m < 2 ^ 384 := by have := hM.val ▸ wordsVal_lt s.mem base M.mo M.n; rw [h6, show 64 * 6 = 384 from rfl] at this; exact this
  -- the sum
  have hV : regsVal e [.r8, .r9, .r10, .r11, .r12, .r13] + 2 ^ 384 * (e.gpr .r14).toNat = ln base s.mem l := by
    have r : regsVal e [.r8, .r9, .r10, .r11, .r12, .r13] = regsVal d [.r8, .r9, .r10, .r11, .r12, .r13] := by
      simp only [regsVal, ke.1 .r8 (by decide), ke.1 .r9 (by decide), ke.1 .r10 (by decide), ke.1 .r11 (by decide), ke.1 .r12 (by decide), ke.1 .r13 (by decide)]
    have d1' : regsVal d [.r8, .r9, .r10, .r11, .r12, .r13] + 2 ^ 384 * cy.toNat =
      regsVal c [.r8, .r9, .r10, .r11, .r12, .r13] + wordsVal c.mem base o 6 := by
      rw [show 64 * [Reg.r8, .r9, .r10, .r11, .r12, .r13].length = 384 from rfl] at d1; exact d1
    have b1' : wordsVal b.mem base o 6 = regsVal a [.r8, .rax, .r9, .r10, .rdx, .r11] := b1
    rw [cm, b1', c1] at d1'
    rw [kd.1 .r14 (by decide), c14] at e1
    rw [r]
    unfold ln at hb ⊢
    have l0 := regsVal_lt d [.r8, .r9, .r10, .r11, .r12, .r13]
    have l1 : regsVal d [.r8, .r9, .r10, .r11, .r12, .r13] < 2 ^ 384 := by rw [show 64 * [Reg.r8, .r9, .r10, .r11, .r12, .r13].length = 384 from rfl] at l0; exact l0
    clear l0 r d1 b1 b1' c1 eb Ub Ob dc
    have hc1 : cy.toNat ≤ 1 := Bool.toNat_le _
    have hc2 : cy'.toNat ≤ 1 := Bool.toNat_le _
    omega
  have Ube : Unch base [(o, 48)] s.mem e.mem := by rw [em]; exact Ub
  have hmt := hM.mo; have htz := hM.tmp; have hsep := hM.sep; have hval := hM.val
  rw [h6] at hmt htz hsep hval
  rw [WP.block_append_iff]
  refine WP.mono (csub_ok he (M := M) (m := m) (ts := [.r8, .r9, .r10, .r11, .r12, .r13]) (top := .r14) (by rw [h6]; rfl) (by rw [h6]; decide)
    (by unfold Fresh; decide) hM.mo hM.tmp hM.sep (Mod.ok_sparse hM.red)
    (by rw [h6, Ube.wordsVal (fun w hw => by simp only [List.mem_singleton] at hw; subst hw; exact hmo) (by omega)]; exact hval)
    (by rw [h6, show 64 * 6 = 384 from rfl, hV]; exact hb)) fun f ⟨f1, kf, Of⟩ => ?_
  rw [h6, show 64 * 6 = 384 from rfl, hV] at f1
  rw [h6] at Of
  have hf := he.of_keepRegs kf (by decide)
  refine WP.mono (stores_ok [.r8, .r9, .r10, .r11, .r12, .r13] hf (o := o) (by simp only [List.length]; omega) (by decide)) fun t ⟨t1, kt, Ot⟩ => ?_
  refine ⟨?_, ?_, ?_⟩
  · rw [← f1]; exact t1
  · exact ((((((ka.mono (by decide)).trans (kb.mono (by decide))).trans (kc.mono (by decide))).trans ((Keeps.regs kd).mono (by decide))).trans
      ((Keeps.regs ke).mono (by decide))).trans (kf.mono (by decide))).trans (kt.mono (by decide))
  · exact ((Ube.trans Of.unch).trans Ot.unch).mono (by simp)

end

/-! ## Out of the vectors -/

section
open VG.Proof.P256.X86_64.Ifma VG.Proof.Fe48.X86_64
open VG.Spec.P384 (p)

def out1O : List Out := [⟨0, 0, [⟨0, 4, true⟩]⟩, ⟨0, 1, [⟨3, 4, false⟩]⟩, ⟨0, 2, [⟨5, 2, false⟩, ⟨3, 2, true⟩]⟩, ⟨0, 3, [⟨5, 2, false⟩, ⟨3, 2, true⟩]⟩]
theorem out1_chk : linChk par 8 accS out1O (out1 SLOTS) = some () := by decide +kernel

theorem carOut : check par p (bd 8 (-(31 * 2 ^ 57)) (-2 ^ 63)) (bd 8 (31 * 2 ^ 57) (2 ^ 63 - 1)) (linR (p - 1) (rg 0 8)) (rg 0 8)
    ivO (ivO + 2 ^ 48 + 2 ^ 16) carI = some () := by decide +kernel

/-- Each limb of the registers as an element of its own. -/
def saveK : List Ent := (List.range 32).map fun a => ⟨a / 4, a % 4, 1⟩
def saveO : List Out := (List.range 32).map fun a => ⟨126 + a / 4, a % 4, [⟨a, 1, false⟩]⟩
theorem save_chk : linChk par 1 saveK saveO (save Impl.Fe48.X86_64.P384.ST) = some () := by decide +kernel

abbrev mS : Nat := 2 ^ 60
instance : NeZero mS := ⟨by decide⟩

theorem ofI_inj {x y : Int} (h : ofI mS x = ofI mS y) (hx : -(2 ^ 57) ≤ x ∧ x ≤ 2 ^ 57) (hy : -(2 ^ 57) ≤ y ∧ y ≤ 2 ^ 57) : x = y := by
  have h1 : ofI mS (x + 2 ^ 57) = ofI mS (y + 2 ^ 57) := by rw [ofI_add, ofI_add, h]
  obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ x + 2 ^ 57 by omega)
  obtain ⟨b, hb⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ y + 2 ^ 57 by omega)
  rw [ha, hb, ofI_natCast, ofI_natCast] at h1
  have h2 := congrArg Fin.val h1
  rw [Fin.val_ofNat, Fin.val_ofNat, Nat.mod_eq_of_lt (by unfold mS; omega), Nat.mod_eq_of_lt (by unfold mS; omega)] at h2
  omega

theorem getD_range {α : Type} (f : Nat → α) (d : α) {n i : Nat} (hi : i < n) : ((List.range n).map f).getD i d = f i := by
  simp [List.getD_eq_getElem?_getD, hi]

theorem toNat_toInt (x : BitVec 64) (h : 0 ≤ x.toInt) : (x.toNat : Int) = x.toInt := by
  have := x.isLt
  rw [BitVec.toInt_eq_toNat_cond] at h ⊢
  split at h <;> omega

theorem one_term {m : Nat} [NeZero m] (x : Nat → Fin m) (i : Nat) : evF x [⟨i, 1, false⟩] = x i := by
  show 0 + Fin.ofNat m 1 * x i = _
  rw [fin1, Fin.one_mul, Fin.zero_add]

theorem save_ok {s : State} {base : Addr} (hc : Ctx par s) (hdi : s.gpr .rdi = base)
    (hb : ∀ k < 4, ∀ j < 8, 0 ≤ (envOf s).v j k ∧ (envOf s).v j k ≤ 2 ^ 48 + 2 ^ 16) :
    WP isa (.block (save Impl.Fe48.X86_64.P384.ST)) s fun t => Vs par s t ∧
      ∀ l < 4, ∀ i < 8, ((lw base t.mem l i).toNat : Int) = (envOf s).v i l := by
  have one (f : Nat → Int) : num48 f 1 = f 0 := by show f 0 + 2 ^ 48 * 0 = _; omega
  have H : Holds 0 1 s saveK fun a => ofI mS ((envOf s).v (a / 4) (a % 4)) := fun i hi => by
    have hi : i < 32 := by simpa [saveK] using hi
    rw [saveK, getD_range _ _ hi]
    have e := pl_reg 0 s (p := i / 4) (by omega) (i % 4)
    have := hb (i % 4) (by omega) (i / 4) (by omega)
    refine ⟨fun j hj => ?_, ?_⟩
    · obtain rfl : j = 0 := by omega
      show _ ≤ pl 0 s (i / 4 + 0) (i % 4) ∧ pl 0 s (i / 4 + 0) (i % 4) ≤ _
      rw [Nat.add_zero, e]; dsimp only; omega
    · rw [one]
      show ofI mS (pl 0 s (i / 4 + 0) (i % 4)) = _
      rw [Nat.add_zero, e]
  refine WP.mono (lin_ok (by decide) hc H save_chk) fun t ⟨⟨_, r⟩, h⟩ => ?_
  have v := r.vs hc.small
  replace h : Holds 0 1 t _ _ := h
  refine ⟨v, fun l hl i hi => ?_⟩
  have h' := h (4 * i + l) (by simp [outK, saveO]; omega)
  have ek : ∀ a < 32, (outK saveK saveO).getD a .zero = ⟨126 + a / 4, a % 4, 1⟩ := fun a ha => by
    rw [outK, saveO, List.map_map, getD_range _ _ ha]
    show (⟨126 + a / 4, a % 4, 0 + 1 * (saveK.getD a .zero).u⟩ : Ent) = _
    rw [saveK, getD_range _ _ ha]
    rfl
  rw [ek _ (by omega)] at h'
  simp only [show (4 * i + l) / 4 = i by omega, show (4 * i + l) % 4 = l by omega] at h'
  have hb' := h'.bd 0 (by decide)
  have hv := h'.val
  rw [one] at hv
  dsimp only at hb' hv
  rw [Nat.add_zero, pl_slot (s := t) (base := base) (by rw [v.gpr]; exact hdi) (by omega), show 32 * (126 + i - 32) + 8 * l = 3008 + 32 * i + 8 * l by omega] at hb' hv
  have hbb := hb l hl i hi
  have hx : outX (fun a => ofI mS ((envOf s).v (a / 4) (a % 4))) saveO (4 * i + l) = ofI mS ((envOf s).v i l) := by
    rw [outX, saveO, getD_range _ _ (by omega)]
    refine (one_term _ _).trans ?_
    rw [show (4 * i + l) / 4 = i by omega, show (4 * i + l) % 4 = l by omega]
  have := ofI_inj (x := (lw base t.mem l i).toInt) (hv.trans hx) (by unfold lw; omega) (by omega)
  rw [← this]
  exact toNat_toInt _ (by omega)

theorem ln_val {base : Addr} {m : Mem} {l : Nat} {v : Nat → Int} (h : ∀ i < 8, ((lw base m l i).toNat : Int) = v i) :
    ((ln base m l : Nat) : Int) = num48 v 8 := by
  show _ = v 0 + 2 ^ 48 * (v 1 + 2 ^ 48 * (v 2 + 2 ^ 48 * (v 3 + 2 ^ 48 * (v 4 + 2 ^ 48 * (v 5 + 2 ^ 48 * (v 6 + 2 ^ 48 * (v 7 + 2 ^ 48 * 0)))))))
  rw [← h 0 (by decide), ← h 1 (by decide), ← h 2 (by decide), ← h 3 (by decide), ← h 4 (by decide), ← h 5 (by decide), ← h 6 (by decide), ← h 7 (by decide)]
  unfold ln
  omega

theorem p_lt : 2 ^ 384 - 2 ^ 130 < p := by decide +kernel

theorem ln_lt {base : Addr} {m : Mem} {l : Nat} (h : ∀ i < 8, (lw base m l i).toNat ≤ 2 ^ 48 + 2 ^ 16) : ln base m l < 2 * p := by
  have := h 0 (by decide); have := h 1 (by decide); have := h 2 (by decide); have := h 3 (by decide)
  have := h 4 (by decide); have := h 5 (by decide); have := h 6 (by decide); have := h 7 (by decide)
  have := p_lt
  unfold ln
  omega

attribute [local irreducible] VG.Spec.P384.p

theorem out_ok {s : State} {base : Addr} (hc : Ctx par s) (hdi : s.gpr .rdi = base) {X Y Z : Fin p} (h : Holds 0 8 s accS fun i => accX X Y Z (i + 4)) :
    WP isa (.block (out1 SLOTS ++ (carI ++ save Impl.Fe48.X86_64.P384.ST))) s fun t => Vs par s t ∧
      (∀ l < 4, ln base t.mem l < 2 * p) ∧ Fin.ofNat p (ln base t.mem 0) = 4 * X ∧ Fin.ofNat p (ln base t.mem 1) = 8 * Y ∧
        Fin.ofNat p (ln base t.mem 2) = 2 * Z := by
  rw [WP.block_append_iff]
  refine WP.mono (lin_ok (by decide) hc h out1_chk) fun a ⟨⟨_, ra⟩, ha⟩ => ?_
  have va := ra.vs hc.small
  have ca := hc.vs cst4 va
  obtain ⟨wa, xa⟩ := args_reg (N := 1) (n := 8) (sp := 3264) (c := 4) (by decide) rfl (by decide) ha
  rw [WP.block_append_iff]
  refine WP.mono (carry_ok ca wa (o := 0) (by decide) (by decide) (by decide) carOut) fun b ⟨vb, hb⟩ => ?_
  have cb := ca.vs cst4 vb
  have hb' : ∀ k < 4, ∀ j < 8, 0 ≤ (envOf b).v j k ∧ (envOf b).v j k ≤ 2 ^ 48 + 2 ^ 16 := fun k hk j hj => by
    have := (hb k hk).2 j hj
    rw [Nat.zero_add] at this
    unfold ivO at this
    omega
  refine WP.mono (save_ok (base := base) cb (by rw [vb.gpr, va.gpr]; exact hdi) hb') fun t ⟨vt, ht⟩ => ?_
  have key (l : Nat) (hl : l < 4) : Fin.ofNat p (ln base t.mem l) = outX (fun i => accX X Y Z (i + 4)) out1O l := by
    have e := (hb l hl).1
    have e' := xa l hl
    rw [Nat.div_eq_of_lt hl, Nat.mod_eq_of_lt hl, Nat.mul_zero] at e'
    rw [← e', ← e, ← ofI_natCast, ln_val (ht l hl)]
    unfold nR
    simp only [Nat.zero_add]
  refine ⟨(va.trans vb).trans vt, fun l hl => ln_lt fun i hi => ?_, ?_, ?_, ?_⟩
  · have := ht l hl i hi; have := hb' l hl i hi; omega
  · rw [key 0 (by decide)]; simp only [outX, out1O, evF, accX, List.getD_cons_zero, Bool.cond_true, fin4]; grind -lia
  · rw [key 1 (by decide)]; simp only [outX, out1O, evF, accX, List.getD_cons_zero, List.getD_cons_succ, Bool.cond_false, fin4]; grind -lia
  · rw [key 2 (by decide)]; simp only [outX, out1O, evF, accX, List.getD_cons_zero, List.getD_cons_succ, Bool.cond_true, Bool.cond_false, fin2]; grind -lia

end

end VG.Proof.Fe48.X86_64.P384

/-!
# P-384 on x86-64 with AVX512_IFMA: the window method around its loop
-/

namespace VG.Proof.Fe48.X86_64.P384

open VG VG.X86_64
open Spec.Weierstrass VG.Proof.Weierstrass VG.Proof.Weierstrass.X86_64 VG.Impl.Weierstrass.X86_64 VG.Impl.Weierstrass
open VG.Proof.P256.X86_64.Ifma (Ctx)
open VG.Impl.Fe48.X86_64.P384
open VG.Impl.Mont.X86_64 (sc)
open VG.Spec.P384 (p)
open VG.Proof.Mont VG.Proof.Mont.X86_64

attribute [local irreducible] VG.Spec.P384.p

/-! ## The table -/

/-- A product by plain one: out of Montgomery's form. -/
theorem toM_out {m R v : Nat} [NeZero m] {a : Fin m} (hR : UnitMod m R) (h : toM m R v = a * toM m R 1) : Fin.ofNat m v = a := by
  have hu := mul_rinv hR
  have h1 : Fin.ofNat m 1 = 1 := rfl
  unfold toM at h
  rw [h1] at h
  grind

section
variable {K : JacWinCfg} {base : Addr} {size : Nat} {C : Curve}

/-- After `i` of the table's products by plain one, since `s₀`. -/
structure PlInv (K : JacWinCfg) (C : Curve) (base : Addr) (size : Nat) (s₀ : State) (i : Nat) (t : State) : Prop where
  scr : Scr t base size
  keep : KeepRegs (clob K.M.n) s₀ t
  unch : Unch base (jwW K) s₀.mem t.mem
  mod : ModOkW K.M size C.p t.mem base
  one : wordsVal t.mem base K.D.y K.M.n = 1
  done : ∀ j < i, wordsVal t.mem base (K.ent (j / 2 + 1) (j % 2)) K.M.n < C.p ∧
    Fin.ofNat C.p (wordsVal t.mem base (K.ent (j / 2 + 1) (j % 2)) K.M.n) = tmv C K.M.n base s₀ (K.ent (j / 2 + 1) (j % 2))
  todo : ∀ j, i ≤ j → j < 32 → wordsVal t.mem base (K.ent (j / 2 + 1) (j % 2)) K.M.n = wordsVal s₀.mem base (K.ent (j / 2 + 1) (j % 2)) K.M.n

theorem plain_ok (hL : JacWinLay K size) (hp : UnitMod C.p (2 ^ (64 * K.M.n))) (h1p : 1 < C.p) {s : State} (hs : Scr s base size)
    (hM : ModOkW K.M size C.p s.mem base) (h1 : wordsVal s.mem base K.D.y K.M.n = 1)
    (hlt : ∀ j < 32, wordsVal s.mem base (K.ent (j / 2 + 1) (j % 2)) K.M.n < C.p) :
    WP isa (fprogB K.M ((List.range 32).map fun i => .mul (K.ent (i / 2 + 1) (i % 2)) (K.ent (i / 2 + 1) (i % 2)) K.D.y)).inline s
      (PlInv K C base size s 32) := by
  rw [map_eq_flatMapJ]
  have I₀ : PlInv K C base size s 0 s := ⟨hs, ⟨fun _ _ => rfl, rfl, rfl⟩, Unch.refl _ _ _, hM, h1, fun j hj => absurd hj (by omega), fun _ _ _ => rfl⟩
  refine fprogB_range_ok (N := 32) (fun i hi t I => ?_) 32 (Nat.le_refl _) s I₀
  rw [fprogB_single]
  have hw := ent_ws (K := K) (m := i / 2 + 1) (c := i % 2) (by omega) (by omega) (by omega)
  have hD := ws_mem (DE_ws hL).2.1
  have ne : ∀ j < 32, j ≠ i → K.ent (j / 2 + 1) (j % 2) ≠ K.ent (i / 2 + 1) (i % 2) := fun j hj h =>
    ent_ne hL (by omega) (by omega) (by omega) (by omega) (by omega)
  refine WP.mono (slotMulJ_ok hL hp I.scr I.mod hw (ws_mem hw) hD (by rw [I.todo i (Nat.le_refl _) hi]; exact hlt i hi) (by rw [I.one]; exact h1p))
    fun u ⟨su, ku, Uu, Mu, lu, vu, eu⟩ => ?_
  refine ⟨su, I.keep.trans ku, (I.unch.trans Uu).mono jwW_append, Mu, ?_, fun j hj => ?_, fun j hj hj' => ?_⟩
  · rw [eu _ hD (DE_ent hL (by omega) (by omega) (by omega)).2.1]; exact I.one
  · by_cases h : j = i
    · subst h
      refine ⟨lu, toM_out hp ?_⟩
      have e : tmv C K.M.n base t (K.ent (j / 2 + 1) (j % 2)) = tmv C K.M.n base s (K.ent (j / 2 + 1) (j % 2)) :=
        tmv_congr (I.todo j (Nat.le_refl _) hi)
      have e1 : tmv C K.M.n base t K.D.y = toM C.p (2 ^ (64 * K.M.n)) 1 := by unfold tmv; rw [I.one]
      rw [← e, ← e1]; exact vu
    · rw [eu _ (ent_slots (by omega) (by omega) (by omega)) (ne j (by omega) h)]
      exact I.done j (by omega)
  · rw [eu _ (ent_slots (by omega) (by omega) (by omega)) (ne j (by omega) (by omega))]
    exact I.todo j (by omega) hj'

end

section
variable {K : JacWinCfg} {base : Addr} {size : Nat}

/-- What the table's code may write. -/
theorem tab_ok (hL : JacWinLay K size) (h6 : K.M.n = 6) (hp : UnitMod Cv.p (2 ^ (64 * K.M.n))) (hC : Law Cv) {P : Point Cv} {inv : Prog isa}
    {IW : List (Nat × Nat)} (hI : InvSpecJ K Cv base size inv IW) {s : State} (hs : Scr s base size)
    (hM : ModOkW K.M size Cv.p s.mem base) (hT : JTblOkO K Cv base P 16 s) :
    WP isa (tab K inv).inline s fun t => Scr t base size ∧ KeepRegs (invClob 6) s t ∧ Unch base (jwW K ++ IW) s.mem t.mem ∧
      ModOkW K.M size Cv.p t.mem base ∧ TblA K base P t.mem := by
  have h1p : 1 < Cv.p := by decide +kernel
  refine normXY_ok hL hp hC hI hs hM hT (rest := .seq (.block (setConst K.M.n K.D.y 1)) _) fun v sv kv Uv Mv hv => ?_
  have hD := (DE_ws hL).2.1
  have hn := sv.nowrap
  refine WP.seq (WP.mono (setConst_ok sv (hL.le (ws_mem hD)) (x := 1) (by rw [h6]; decide)) fun w ⟨w1, kw, Ow⟩ => ?_)
  have Uw : Unch base (jwW K) v.mem w.mem := Ow.unch.mono fun w hw => by
    simp only [List.mem_singleton] at hw; subst hw; exact mem_jwW_ws hD
  have sw := sv.of_keepRegs kw (by decide)
  have ew (j : Nat) (hj : j < 32) : wordsVal w.mem base (K.ent (j / 2 + 1) (j % 2)) K.M.n = wordsVal v.mem base (K.ent (j / 2 + 1) (j % 2)) K.M.n := by
    have hx := ent_slots (K := K) (m := j / 2 + 1) (c := j % 2) (by omega) (by omega) (by omega)
    refine Ow.wordsVal (hL.lay.apart _ _ hx (ws_mem hD) (DE_ent hL (by omega) (by omega) (by omega)).2.1.symm) ?_
    have := hL.le hx; omega
  have hv' (j : Nat) (hj : j < 32) : wordsVal v.mem base (K.ent (j / 2 + 1) (j % 2)) K.M.n < Cv.p := by
    have := hv (j / 2 + 1) (by omega) (by omega)
    rcases Nat.mod_two_eq_zero_or_one j with h | h <;> rw [h]
    · exact this.1
    · exact this.2.1
  refine WP.mono (plain_ok hL hp h1p sw (Mv.unch Uw (hL.w_mo Mv) hn) w1 fun j hj => by rw [ew j hj]; exact hv' j hj) fun t I => ?_
  refine ⟨I.scr, ?_, ?_, I.mod, fun i h1 h16 => ?_⟩
  · rw [h6] at kv
    exact (kv.trans (kw.mono (by decide))).trans (I.keep.mono (by rw [h6]; decide))
  · refine ((Uv.trans Uw).trans I.unch).mono fun w hw => ?_
    simp only [List.mem_append] at hw ⊢
    rcases hw with (h | h) | h
    · exact h
    · exact Or.inl h
    · exact Or.inl h
  · have d0 := I.done (2 * (i - 1)) (by omega)
    have d1 := I.done (2 * (i - 1) + 1) (by omega)
    have t0 := tmv_congr (C := Cv) (ew (2 * (i - 1)) (by omega))
    have t1 := tmv_congr (C := Cv) (ew (2 * (i - 1) + 1) (by omega))
    rw [t0] at d0; rw [t1] at d1
    rw [show 2 * (i - 1) / 2 + 1 = i by omega, show 2 * (i - 1) % 2 = 0 by omega] at d0
    rw [show (2 * (i - 1) + 1) / 2 + 1 = i by omega, show (2 * (i - 1) + 1) % 2 = 1 by omega] at d1
    obtain ⟨-, -, J⟩ := hv i h1 h16
    rw [← d0.2, ← d1.2] at J
    rw [h6] at d0 d1 J
    exact ⟨d0.1, d1.1, J⟩

end

/-! ## The first entry -/

open VG.Proof.P256.X86_64.Ifma (envOf ofI ofI_natCast)
open VG.Proof.X25519.X86_64 (Keeps)

def zeroO : List Out := [⟨102, 2, []⟩, ⟨102, 3, []⟩]
theorem zero_chk : linChk par0 8 [] zeroO zeroE = some () := by decide +kernel

/-- The first entry in the registers, and in its slot. -/
def fstK : List Ent := [⟨102, 0, 1⟩, ⟨102, 1, 1⟩, ⟨102, 2, 1⟩, ⟨102, 3, 1⟩]
def fstO : List Out := [⟨0, 0, [⟨0, 1, false⟩]⟩, ⟨0, 1, [⟨1, 1, false⟩]⟩, ⟨0, 2, [⟨2, 1, false⟩]⟩, ⟨0, 3, [⟨3, 1, false⟩]⟩,
  ⟨102, 0, [⟨0, 1, false⟩]⟩, ⟨102, 1, [⟨1, 1, false⟩]⟩, ⟨102, 2, [⟨2, 1, false⟩]⟩, ⟨102, 3, [⟨3, 1, false⟩]⟩]
theorem fst_chk : linChk par 8 fstK fstO ((List.range 8).map fun i => lds SLOTS i SE i) = some () := by decide +kernel

def set1O : List Out := [
  ⟨110, 2, [⟨4, 1, true⟩]⟩, ⟨110, 3, [⟨7, 1, false⟩]⟩, ⟨118, 0, [⟨0, 6, false⟩, ⟨7, 6, true⟩]⟩, ⟨118, 1, [⟨5, 2, false⟩]⟩,
  ⟨118, 2, [⟨0, 1, false⟩]⟩, ⟨118, 3, [⟨5, 2, false⟩, ⟨7, 1, false⟩]⟩]
theorem set1_chk : linChk par 8 (one4 ++ fstK) set1O (set1 SLOTS) = some () := by decide +kernel

/-- Lane `l` of the entry's slot: `v` and zeros. -/
def Lane (base : Addr) (l : Nat) (v : BitVec 64) (m : Mem) : Prop :=
  word m base (2240 + 8 * l) = v ∧ ∀ i < 8, 1 ≤ i → word m base (2240 + 8 * l + 32 * i) = 0

theorem Lane.hd {t : State} {base : Addr} (hdi : t.gpr .rdi = base) {l : Nat} (hl : l < 4) {v : Nat} (hv : v ≤ 1) (h : Lane base l (BitVec.ofNat 64 v) t.mem) :
    Hd 0 8 t ⟨102, l, 1⟩ (Fin.ofNat p v) := by
  have e0 : pl 0 t (102 + 0) l = (v : Int) := by
    rw [pl_slot hdi (by omega), show 32 * (102 + 0 - 32) + 8 * l = 2240 + 8 * l by omega, h.1]
    rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;> rfl
  have e1 (j : Nat) (hj : j < 8) (h1 : 1 ≤ j) : pl 0 t (102 + j) l = 0 := by
    rw [pl_slot hdi (by omega), show 32 * (102 + j - 32) + 8 * l = 2240 + 8 * l + 32 * j by omega, h.2 j hj h1]; rfl
  refine ⟨fun j hj => ?_, ?_⟩
  · show _ ≤ pl 0 t (102 + j) l ∧ pl 0 t (102 + j) l ≤ _
    rcases Nat.eq_zero_or_pos j with rfl | h
    · rw [e0]; dsimp only; omega
    · rw [e1 j hj h]; dsimp only; omega
  · have ev : num48 (fun j => pl 0 t (102 + j) l) 8 = (v : Int) := by
      show pl 0 t (102 + 0) l + 2 ^ 48 * (pl 0 t (102 + 1) l + 2 ^ 48 * (pl 0 t (102 + 2) l + 2 ^ 48 * (pl 0 t (102 + 3) l +
        2 ^ 48 * (pl 0 t (102 + 4) l + 2 ^ 48 * (pl 0 t (102 + 5) l + 2 ^ 48 * (pl 0 t (102 + 6) l +
        2 ^ 48 * (pl 0 t (102 + 7) l + 2 ^ 48 * 0))))))) = _
      rw [e0, e1 1 (by decide) (by decide), e1 2 (by decide) (by decide), e1 3 (by decide) (by decide), e1 4 (by decide) (by decide),
        e1 5 (by decide) (by decide), e1 6 (by decide) (by decide), e1 7 (by decide) (by decide)]
      omega
    show ofI p (num48 (fun j => pl 0 t (102 + j) l) 8) = _
    rw [ev, ofI_natCast]

theorem Lane.unch {base : Addr} {l : Nat} (hl : l < 4) {v : BitVec 64} {m m' : Mem} {W : List (Nat × Nat)} (h : Lane base l v m) (hU : Unch base W m m')
    (hW : ∀ w ∈ W, ∀ i < 8, 2240 + 8 * l + 32 * i + 8 ≤ w.1 ∨ w.1 + w.2 ≤ 2240 + 8 * l + 32 * i) : Lane base l v m' := by
  refine ⟨?_, fun i hi h1 => ?_⟩
  · rw [hU.word (fun w hw => by have := hW w hw 0 (by decide); omega) (by omega)]; exact h.1
  · rw [hU.word (fun w hw => hW w hw i hi) (by omega)]; exact h.2 i hi h1

/-- A lane of zeros, from an element that is zero. -/
theorem lane_zero {t : State} {base : Addr} (hdi : t.gpr .rdi = base) {l : Nat} {x : Fin p} (h : Hd 0 8 t ⟨102, l, 0⟩ x) :
    Lane base l (BitVec.ofNat 64 0) t.mem := by
  have e (j : Nat) (hj : j < 8) : word t.mem base (2240 + 8 * l + 32 * j) = 0 := by
    have := h.bd j hj
    rw [Nat.zero_mul] at this
    rw [show ((⟨102, l, 0⟩ : Ent).b + j) = 102 + j from rfl, pl_slot hdi (by omega), show 32 * (102 + j - 32) + 8 * l = 2240 + 8 * l + 32 * j by omega] at this
    exact BitVec.eq_of_toInt_eq (by show _ = (0 : Int); omega)
  exact ⟨e 0 (by decide), fun i hi _ => e i hi⟩

/-- A word of the entry's slot's last lane. -/
theorem st3_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) (hz : 3536 ≤ size) {l : List Instr} {v : Nat}
    (hl : l = [.mov32 .rax (.imm 1), .store (sc (la SE 3 0)) .rax] ∧ v = 1 ∨ l = [.alu32 .xor .rax (.reg .rax), .store (sc (la SE 3 0)) .rax] ∧ v = 0) :
    WP isa (.block l) s fun t => (word t.mem base 2264 = BitVec.ofNat 64 v ∧ Unch base [(2264, 8)] s.mem t.mem) ∧ KeepRegs [.rax] s t := by
  have hn := hs.nowrap
  have e (t : State) : t.ea (sc (la SE 3 0)) = t.gpr .rdi + BitVec.ofNat 64 2264 := ea_sc t _
  have w : InRegions s.wr (base + BitVec.ofNat 64 2264) 8 := ⟨_, hs.wr, Offset.contains_base base (by omega) (by omega)⟩
  have hdi := hs.rdi
  have fin (x : BitVec 64) : word (s.mem.writeW (base + BitVec.ofNat 64 2264) x) base 2264 = x ∧
      Unch base [(2264, 8)] s.mem (s.mem.writeW (base + BitVec.ofNat 64 2264) x) :=
    ⟨word_writeW_self .., (writeW_outside s.mem base x (by omega)).unch⟩
  rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine wpk _ ?_ rfl
    xrun [e, hdi, w]
    exact fin _
  · refine wpk _ ?_ rfl
    xrun [e, hdi, w]
    exact fin _

theorem holds_nil {m : Nat} [NeZero m] {n : Nat} (s : State) (x : Nat → Fin m) : Holds 0 n s [] x := fun i hi => absurd hi (Nat.not_lt_zero i)

theorem eW_lane {l : Nat} (h2 : 2 ≤ l) (hl : l < 4) : ∀ w ∈ eW, ∀ i < 8, 2240 + 8 * l + 32 * i + 8 ≤ w.1 ∨ w.1 + w.2 ≤ 2240 + 8 * l + 32 * i := by
  intro w hw i hi
  simp only [eW, w4, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with (((rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl)) | (rfl | rfl | rfl | rfl)) | (rfl | rfl | rfl | rfl) <;> dsimp only <;> omega

/-- The elements of the first entry. -/
def f4 (x y : Fin p) (i : Nat) : Fin p :=
  match i with
  | 0 => x
  | 1 => y
  | 2 => 0
  | _ => 1

theorem first_ok {K : JacWinCfg} {base : Addr} {size : Nat} {V : List (Nat × Nat)} {P : Point Cv} {k : Nat} {s₀ s : State}
    (hL : VLay K size) (hV : (2240, 1296) ∈ V) (hkJ : k ≤ 2 * 32 ^ (K.J - 1)) (h : VPr K base size V P k s₀ s) :
    WP isa (first K).inline s (VInv K base size V P k s₀ (K.J - 1)) := by
  have hJ := hL.lay
  have hJ4 := hJ.J
  have hz := hL.sz
  have hn := h.scr.nowrap
  have e0 : (first K).inline = .seq (.block (setConst kwords.length KB knum ++ (ptr ++ (zeroE ++ (entry K.tbl ++
      ([.mov32 .rax (.imm 1), .store (sc (la SE 3 0)) .rax] ++ (List.range 8).map fun i => lds SLOTS i SE i))))))
    (.seq (.block (carI ++ sqrI)) (.block (set1 SLOTS ++ ([.alu32 .xor .rax (.reg .rax), .store (sc (la SE 3 0)) .rax] ++
      [.mov32 .rbx (.imm (BitVec.ofNat 32 (K.J - 1)))])))) := by
    simp only [first, Code.inline, List.append_assoc]; rfl
  rw [e0]
  apply WP.seq
  -- the constants
  rw [WP.block_append_iff]
  refine WP.mono (setConst_ok h.scr (n := kwords.length) (o := KB) (x := knum) (by rw [← kwLit_eq]; exact hz) (by rw [← kwLit_eq]; decide +kernel))
    fun a ⟨a1, ka, Oa⟩ => ?_
  have ha := h.next hL hV Oa.unch (ka.mono (by decide)) (by rw [← kwLit_eq]; simp [KB, kwLit])
  have ok : KOk base a.mem := kok_of (by rw [← kwLit_eq] at a1; exact a1)
  refine ptr_ok a _ _ fun b b10 bm kb _ => ?_
  have Fb : VFr K base size V P k s₀ b := ⟨ha.next hL hV (W := []) (by rw [bm]; exact Unch.refl _ _ _) (kb.mono (by decide)) (by simp), by rw [bm]; exact ok⟩
  rw [ha.scr.rdi] at b10
  -- the entry's slot
  rw [WP.block_append_iff]
  refine WP.mono (lin_ok (m := p) (x := fun _ => 0) (by decide) (ctx0_ok Fb.scr hz b10 Fb.kok) (holds_nil _ _) zero_chk) fun c ⟨⟨_, rc⟩, hc⟩ => ?_
  have vc := rc.vs (ctx0_ok Fb.scr hz b10 Fb.kok).small
  have Fc := Fb.next hL hV (t := c) (W := [(2240, 1056)]) (by have := vc.mem; rw [Fb.scr.rdi] at this; exact this)
    ⟨fun r _ => by rw [vc.gpr], vc.rd, vc.wr⟩ (by simp)
  have c2 : Lane base 2 _ c.mem := lane_zero Fc.scr.rdi (hc 0 (by decide))
  have c3 : Lane base 3 _ c.mem := lane_zero Fc.scr.rdi (hc 1 (by decide))
  -- the entry
  have hj0 : jg K 0 = K.tbl := by unfold jg; omega
  have sx := hL.sl _ (jg_mem (K := K) (i := 0) (by decide))
  have sy := hL.sl _ (jg_mem (K := K) (i := 1) (by decide))
  have ly := hJ.le (jg_mem (K := K) (i := 1) (by decide))
  have hj1 : jg K 1 = K.tbl + 48 := by unfold jg; rw [hL.n6]
  rw [hj0] at sx
  rw [hj1] at sy ly
  rw [hL.n6] at ly
  rw [WP.block_append_iff]
  refine WP.mono (entry_ok Fc.scr hz (a := K.tbl) (by omega) (by omega)) fun d ⟨⟨dx, dy, Ud⟩, kd⟩ => ?_
  have Fd := Fc.next hL hV Ud (kd.mono (by decide)) (by simp [eW, w4])
  have d2 := c2.unch (by decide) Ud (eW_lane (by decide) (by decide))
  have d3 := c3.unch (by decide) Ud (eW_lane (by decide) (by decide))
  obtain ⟨l0, l1, I⟩ := Fc.tbl 1 (by decide) (by decide)
  have t0 : entS K 1 0 = K.tbl := hj0
  have t1 : entS K 1 1 = K.tbl + 48 := hj1
  rw [t0, t1, show 2 * 1 - 1 = 1 from rfl, mul_one_pt] at I
  generalize (Fin.ofNat p (wordsVal c.mem base K.tbl 6)) = x at dx I
  generalize (Fin.ofNat p (wordsVal c.mem base (K.tbl + 48) 6)) = y at dy I
  rw [WP.block_append_iff]
  refine WP.mono (st3_ok Fd.scr hz (Or.inl ⟨rfl, rfl⟩)) fun e ⟨⟨e3, Ue⟩, ke⟩ => ?_
  have Fe := Fd.next hL hV Ue (ke.mono (by decide)) (by simp)
  have k3 (l : Nat) (hl : l < 4) (h3 : l ≠ 3) {z : Fin p} (h : Hd 0 8 d ⟨102, l, 1⟩ z) : Hd 0 8 e ⟨102, l, 1⟩ z :=
    hd_unch Fd.scr.rdi Fe.scr.rdi Ue ⟨(by decide : 32 ≤ 102), (by decide : 102 ≤ 126), hl⟩ (fun w hw j hj => by
      simp only [List.mem_singleton] at hw; subst hw; dsimp only; omega) h
  have e3' : Lane base 3 (BitVec.ofNat 64 1) e.mem := ⟨e3, fun i hi h1 => by
    rw [Ue.word (fun w hw => by simp only [List.mem_singleton] at hw; subst hw; dsimp only; omega) (by omega)]; exact d3.2 i hi h1⟩
  have He : Holds 0 8 e fstK (f4 x y) :=
    lt4 (k3 0 (by decide) (by decide) dx) (k3 1 (by decide) (by decide) dy)
      (k3 2 (by decide) (by decide) (d2.hd Fd.scr.rdi (by decide) (by decide))) (e3'.hd Fe.scr.rdi (by decide) (by decide))
  have e10 : e.gpr .r10 = base + BitVec.ofNat 64 3296 := by
    rw [ke.gpr _ (by decide), kd.gpr _ (by decide), vc.gpr]; exact b10
  refine WP.mono (lin_ok (by decide) (Fe.ctx hL e10) He fst_chk) fun f ⟨⟨_, rf⟩, hf⟩ => ?_
  have vf := rf.vs (Fe.ctx hL e10).small
  have Ff := Fe.vs hL hV vf
  have f10 : f.gpr .r10 = base + BitVec.ofNat 64 3296 := by rw [vf.gpr]; exact e10
  -- its square
  apply WP.seq
  refine WP.mono (fld.sqr_ok (Ff.ctx hL f10) (by decide) hf) fun g ⟨vg, hg⟩ => ?_
  have Fg := Ff.vs hL hV vg
  have g10 : g.gpr .r10 = base + BitVec.ofNat 64 3296 := by rw [vg.gpr]; exact f10
  rw [WP.block_append_iff]
  refine WP.mono (lin_ok (by decide) (Fg.ctx hL g10) hg set1_chk) fun i ⟨⟨_, ri⟩, hi⟩ => ?_
  have vi := ri.vs (Fg.ctx hL g10).small
  have Fi := Fg.vs hL hV vi
  have vei := (vf.trans vg).trans vi
  have Uei : Unch base [(2496, 800)] e.mem i.mem := by have := vei.mem; rw [Fe.scr.rdi] at this; exact this
  -- its last lane zero again
  rw [WP.block_append_iff]
  refine WP.mono (vk rfl (st3_ok Fi.scr hz (Or.inr ⟨rfl, rfl⟩))) fun u ⟨⟨⟨u3, Uu⟩, ku⟩, uv⟩ => ?_
  have Fu := Fi.next hL hV Uu (ku.mono (by decide)) (by simp)
  refine WP.mono (vk rfl (mov32Rbx_ok u (j := K.J - 1) (by omega))) fun t ⟨⟨tb, kt⟩, tv⟩ => ?_
  have Ft := Fu.next hL hV (W := []) (t := t) (by rw [kt.2.1]; exact Unch.refl _ _ _) ((Keeps.regs kt).mono (by decide)) (by simp)
  have Uet : Unch base [(2496, 800), (2264, 8)] e.mem t.mem := by rw [kt.2.1]; exact Uei.trans Uu
  have kz (l : Nat) (hl : l < 4) (h3 : l ≠ 3) {z : Fin p} (h : Hd 0 8 e ⟨102, l, 1⟩ z) : Hd 0 8 t ⟨102, l, 1⟩ z :=
    hd_unch Fe.scr.rdi Ft.scr.rdi Uet ⟨(by decide : 32 ≤ 102), (by decide : 102 ≤ 126), hl⟩ (fun w hw j hj => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl <;> dsimp only <;> omega) h
  have t3 : Lane base 3 (BitVec.ofNat 64 0) t.mem := ⟨by rw [kt.2.1]; exact u3, fun j hj h1 => by
    rw [Uet.word (fun w hw => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl <;> dsimp only <;> omega) (by omega)]
    exact e3'.2 j hj h1⟩
  have Et : E4 x y t := lt4 (kz 0 (by decide) (by decide) (He 0 (by decide))) (kz 1 (by decide) (by decide) (He 1 (by decide)))
    (kz 2 (by decide) (by decide) (He 2 (by decide))) (t3.hd Ft.scr.rdi (by decide) (by decide))
  -- the accumulator
  have Ht : Holds 0 8 t accS fun i => accX x y 1 (i + 4) := by
    have hi' := holds_unch Fi.scr.rdi Fu.scr.rdi Uu (by simp) (by decide) hi
    refine holds_vk tv kt.2.1 (kt.1 _ (by decide)) (holds_le hi' (by decide) fun i hi => ?_)
    have hi : i < 6 := hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [outX, set1O, fstO, evF, List.getD_cons_zero, List.getD_cons_succ, accX, f4, Bool.cond_true, Bool.cond_false, Nat.reduceLT,
        ite_true, ite_false, Nat.reduceSub, Nat.reduceAdd, fin1, fin2, fin6] <;> grind -lia
  exact ⟨Ft, ⟨x, y, Et⟩, tb, by rw [kt.1 _ (by decide), ku.gpr _ (by decide), vi.gpr, vg.gpr]; exact f10, x, y, 1, Ht, fun hv => by rw [(OddWin.oe_top hv.1 (by omega) hkJ).2, mul_one_pt]; exact I⟩

/-! ## The result -/

/-- A product by `R²`: into Montgomery's form. -/
theorem toM_in {m R v : Nat} [NeZero m] (hR : UnitMod m R) : toM m R v * toM m R (R * R % m) = Fin.ofNat m v := by
  have hu := mul_rinv hR
  unfold toM
  rw [ofNat_mod, ofNat_mul']
  grind

theorem vz_ok (s : State) : WP isa (.block [.vop .vzeroupper]) s fun t => t.mem = s.mem ∧ KeepRegs [] s t := by
  rw [WP.block_cons_iff]
  exact ⟨_, rfl, WP.block_nil ⟨rfl, fun _ _ => rfl, rfl, rfl⟩⟩

/-- The same point. -/
theorem InvJ2 {C : Curve} (hC : Law C) (h2 : (2 : Fe C) ≠ 0) {X Y Z : Fe C} {Q : Point C} (h : InvJ C X Y Z Q) : InvJ C (4 * X) (8 * Y) (2 * Z) Q := by
  have h8 : (8 : Fe C) ≠ 0 := by
    have := hC.mul_ne_zero (hC.mul_ne_zero h2 h2) h2
    rwa [show (2 : Fe C) * 2 * 2 = 8 by grind] at this
  rcases h with ⟨rfl, hZ⟩ | h
  · exact Or.inl ⟨rfl, by rw [hZ]; grind⟩
  · refine Or.inr ?_
    cases Q with
    | infinity => exact ⟨by have := h.1; grind, hC.mul_ne_zero h8 h.2.1, by have := h.2.2; grind⟩
    | affine x y =>
      obtain ⟨hz, hx, hy⟩ := h
      refine ⟨?_, by grind, by grind⟩
      have := hC.mul_ne_zero h8 hz
      rwa [show 2 * Z * (2 * Z) * (2 * Z) = 8 * (Z * Z * Z) by grind]

theorem outR_ok {K : JacWinCfg} {base : Addr} {size : Nat} {V : List (Nat × Nat)} {P : Point Cv} {k : Nat} {s₀ s : State}
    (hL : VLay K size) (hV : (2240, 1296) ∈ V) (hp : UnitMod Cv.p (2 ^ (64 * K.M.n))) (hC : Law Cv) (h2 : (2 : Fe Cv) ≠ 0)
    (h : VInv K base size V P k s₀ 0 s) :
    WP isa (outR K (2 ^ (64 * K.M.n) * 2 ^ (64 * K.M.n) % Cv.p)).inline s fun t => Scr t base size ∧ ModOkW K.M size Cv.p t.mem base ∧ KeepRegs (powClob 6) s₀ t ∧
      Unch base (jwW K ++ V) s₀.mem t.mem ∧ wordsVal t.mem base K.zero K.M.n = 0 ∧ (∀ x ∈ [K.R.x, K.R.y, K.R.z], wordsVal t.mem base x K.M.n < Cv.p) ∧
      (KIn k → InvJ Cv (tmv Cv K.M.n base t K.R.x) (tmv Cv K.M.n base t K.R.y) (tmv Cv K.M.n base t K.R.z) (mul k P)) := by
  obtain ⟨X, Y, Z, hX, hQ⟩ := h.acc
  have hJ := hL.lay
  have hz := hL.sz
  have hn := h.fr.scr.nowrap
  have rx := hL.sl _ (ws_mem (other_ws (K := K) (x := K.R.x) (by jw_mem)))
  have ry := hL.sl _ (ws_mem (other_ws (K := K) (x := K.R.y) (by jw_mem)))
  have rz := hL.sl _ (ws_mem (other_ws (K := K) (x := K.R.z) (by jw_mem)))
  have e0 : (outR K (2 ^ (64 * K.M.n) * 2 ^ (64 * K.M.n) % Cv.p)).inline = .seq (.block (out1 SLOTS ++ (carI ++ save Impl.Fe48.X86_64.P384.ST) ++ ([.vop .vzeroupper] ++ (pack K.M 0 K.R.x ++ (pack K.M 1 K.R.y ++
      (pack K.M 2 K.R.z ++ setConst K.M.n K.D.y (2 ^ (64 * K.M.n) * 2 ^ (64 * K.M.n) % Cv.p)))))))
      (fprogB K.M [.mul K.R.x K.R.x K.D.y, .mul K.R.y K.R.y K.D.y, .mul K.R.z K.R.z K.D.y]).inline := by
    simp only [outR, Code.inline, List.append_assoc]
  have h6 := hL.n6
  have Rx : K.R.x ∈ jwOther K := by jw_mem
  have Ry : K.R.y ∈ jwOther K := by jw_mem
  have Rz : K.R.z ∈ jwOther K := by jw_mem
  have Dy : K.D.y ∈ jwOther K := by jw_mem
  have lx := hJ.le (other_mem Rx); have ly := hJ.le (other_mem Ry); have lz := hJ.le (other_mem Rz)
  have mo {x : Nat} (hx : x ∈ jwSlots K) := hJ.lay.mo x hx
  have hne := fun i j hi hj h => hJ.oth_ne (K := K) (i := i) (j := j) hi hj h
  have nxy : K.R.x ≠ K.R.y := hne 0 1 (by decide) (by decide) (by decide)
  have nxz : K.R.x ≠ K.R.z := hne 0 2 (by decide) (by decide) (by decide)
  have nyz : K.R.y ≠ K.R.z := hne 1 2 (by decide) (by decide) (by decide)
  have nxd : K.R.x ≠ K.D.y := hne 0 4 (by decide) (by decide) (by decide)
  have nyd : K.R.y ≠ K.D.y := hne 1 4 (by decide) (by decide) (by decide)
  have nzd : K.R.z ≠ K.D.y := hne 2 4 (by decide) (by decide) (by decide)
  have ap {x y : Nat} (hx : x ∈ jwOther K) (hy : y ∈ jwOther K) (h : x ≠ y) := hJ.lay.apart x y (other_mem hx) (other_mem hy) h
  rw [e0]
  apply WP.seq
  rw [WP.block_append_iff]
  refine WP.mono (out_ok (h.fr.ctx hL h.ptr) h.fr.scr.rdi hX) fun a ⟨va, ab, ax, ay, az⟩ => ?_
  have Fa := h.fr.vs hL hV va
  rw [WP.block_append_iff]
  refine WP.mono (vz_ok a) fun b ⟨bm, kb⟩ => ?_
  have Fb := Fa.next hL hV (W := []) (t := b) (by rw [bm]; exact Unch.refl _ _ _) (kb.mono (by decide)) (by simp)
  rw [← bm] at ab ax ay az
  have lo {x : Nat} (hx : x ∈ jwOther K) : ∀ w ∈ [(x, 48), (K.M.tmp, 48)], w ∈ jwLoopW K ∨ 2240 ≤ w.1 ∧ w.1 + w.2 ≤ 3296 := by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    have e : 48 = 8 * K.M.n := by rw [h6]
    rcases hw with rfl | rfl
    · rw [e]; exact Or.inl (other_loopW hx)
    · rw [e]; exact Or.inl tmp_loopW
  have pk {t : State} (Ft : VFr K base size V P k s₀ t) {x : Nat} (hx : x ∈ jwOther K) {l : Nat} (hl : l < 4) (hb : ln base t.mem l < 2 * p) :=
    pack_ok (M := K.M) (m := p) Ft.scr hz h6 Ft.mod hL.tmp hl (o := x) (by have := hJ.le (other_mem hx); rw [h6] at this; exact this)
      (hL.sl _ (other_mem hx)) (by have := mo (other_mem hx); rw [h6] at this; exact this.symm) hb
  have hs {x : Nat} (hx : x ∈ jwOther K) : ∀ w ∈ [(x, 48), (K.M.tmp, 48)], w.1 + w.2 ≤ 2240 ∨ 3536 ≤ w.1 := by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact hL.sl _ (other_mem hx)
    · exact hL.tmp
  have kp {x y : Nat} (hx : x ∈ jwOther K) (hy : y ∈ jwOther K) (hxy : x ≠ y) {m m' : Mem} (hU : Unch base [(x, 48), (K.M.tmp, 48)] m m') :
      wordsVal m' base y 6 = wordsVal m base y 6 := hU.wordsVal (fun w hw => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    have e : 48 = 8 * K.M.n := by rw [h6]
    rcases hw with rfl | rfl
    · have := ap hy hx hxy.symm; rw [h6] at this; exact this
    · have := hJ.lay.tmp y (other_mem hy); rw [h6] at this; exact this) (by have := hJ.le (other_mem hy); omega)
  have kc : ∀ r ∈ [Reg.rax, .rcx, .rdx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14], r ∈ powClob 6 := by decide
  rw [WP.block_append_iff]
  refine WP.mono (pk Fb Rx (by decide) (ab 0 (by decide))) fun c ⟨c1, kc', Uc⟩ => ?_
  have Fc := Fb.next hL hV Uc (kc'.mono kc) (lo Rx)
  rw [WP.block_append_iff]
  refine WP.mono (pk Fc Ry (l := 1) (by decide) (by rw [ln_eq Uc (hs Rx) (by decide)]; exact ab 1 (by decide))) fun d ⟨d1, kd, Ud⟩ => ?_
  have Fd := Fc.next hL hV Ud (kd.mono kc) (lo Ry)
  rw [WP.block_append_iff]
  refine WP.mono (pk Fd Rz (l := 2) (by decide) (by rw [ln_eq Ud (hs Ry) (by decide), ln_eq Uc (hs Rx) (by decide)]; exact ab 2 (by decide))) fun e ⟨e1, ke, Ue⟩ => ?_
  have Fe := Fd.next hL hV Ue (ke.mono kc) (lo Rz)
  rw [ln_eq Uc (hs Rx) (by decide)] at d1
  rw [ln_eq Ud (hs Ry) (by decide), ln_eq Uc (hs Rx) (by decide)] at e1
  have hp0 : 0 < Cv.p := by decide +kernel
  have h2lt : 2 ^ (64 * K.M.n) * 2 ^ (64 * K.M.n) % Cv.p < Cv.p := Nat.mod_lt _ hp0
  refine WP.mono (setConst_ok Fe.scr (hJ.le (other_mem Dy)) (Nat.lt_trans h2lt (by rw [h6]; decide +kernel))) fun f ⟨f1, kf, Of⟩ => ?_
  have kOf {x : Nat} (hx : x ∈ jwOther K) (hne : x ≠ K.D.y) : wordsVal f.mem base x K.M.n = wordsVal e.mem base x K.M.n :=
    Of.wordsVal (ap hx Dy hne) (by have := hJ.le (other_mem hx); omega)
  have fx : wordsVal f.mem base K.R.x K.M.n = ln base b.mem 0 % p := by
    rw [kOf Rx nxd, h6, kp Rz Rx nxz.symm Ue, kp Ry Rx nxy.symm Ud]; exact c1
  have fy : wordsVal f.mem base K.R.y K.M.n = ln base b.mem 1 % p := by
    rw [kOf Ry nyd, h6, kp Rz Ry nyz.symm Ue]; exact d1
  have fz : wordsVal f.mem base K.R.z K.M.n = ln base b.mem 2 % p := by
    rw [kOf Rz nzd, h6]; exact e1
  have Ff := Fe.next hL hV (t := f) Of.unch (kf.mono (by decide)) (fun w hw => by
    simp only [List.mem_singleton] at hw; subst hw; exact Or.inl (other_loopW Dy))
  have f0 : wordsVal f.mem base K.zero K.M.n = 0 := Ff.fix.zero
  have pl (n : Nat) : n % p < Cv.p := Nat.mod_lt _ hp0
  have wR {x : Nat} (hx : x ∈ jwOther K) := other_ws (K := K) hx
  have Zs : K.zero ∈ jwSlots K := by jw_mem
  have Zn {x : Nat} (hx : x ∈ jwOther K) : K.zero ≠ x := fun e => hJ.ro K.zero (by jw_mem) (by rw [e]; exact hx)
  have val {x n : Nat} {t : State} (hx : wordsVal t.mem base x K.M.n = n % p) (hy : wordsVal t.mem base K.D.y K.M.n = 2 ^ (64 * K.M.n) * 2 ^ (64 * K.M.n) % Cv.p) :
      tmv Cv K.M.n base t x * tmv Cv K.M.n base t K.D.y = Fin.ofNat p n := by
    unfold tmv
    rw [hx, hy, toM_in hp]
    exact ofNat_mod n
  rw [fprogB_cons_iff]
  refine WP.mono (slotMulJ_ok hJ hp Ff.scr Ff.mod (wR Rx) (other_mem Rx) (other_mem Dy) (by rw [fx]; exact pl _) (by rw [f1]; exact h2lt))
    fun g ⟨sg, kg, Ug, Mg, lg, vg, eg⟩ => ?_
  rw [fprogB_cons_iff]
  refine WP.mono (slotMulJ_ok hJ hp sg Mg (wR Ry) (other_mem Ry) (other_mem Dy) (by rw [eg _ (other_mem Ry) nxy.symm, fy]; exact pl _)
    (by rw [eg _ (other_mem Dy) nxd.symm, f1]; exact h2lt)) fun i ⟨si, ki, Ui, Mi, li, vi, ei⟩ => ?_
  rw [fprogB_single]
  refine WP.mono (slotMulJ_ok hJ hp si Mi (wR Rz) (other_mem Rz) (other_mem Dy)
    (by rw [ei _ (other_mem Rz) nyz.symm, eg _ (other_mem Rz) nxz.symm, fz]; exact pl _)
    (by rw [ei _ (other_mem Dy) nyd.symm, eg _ (other_mem Dy) nxd.symm, f1]; exact h2lt)) fun t ⟨st, kt, Ut, Mt, lt, vt, et⟩ => ?_
  have ex : tmv Cv K.M.n base t K.R.x = Fin.ofNat p (ln base b.mem 0) :=
    (tmv_congr ((et _ (other_mem Rx) nxz).trans (ei _ (other_mem Rx) nxy))).trans (vg.trans (val fx f1))
  have ey : tmv Cv K.M.n base t K.R.y = Fin.ofNat p (ln base b.mem 1) :=
    (tmv_congr (et _ (other_mem Ry) nyz)).trans (vi.trans (val ((eg _ (other_mem Ry) nxy.symm).trans fy) ((eg _ (other_mem Dy) nxd.symm).trans f1)))
  have ez : tmv Cv K.M.n base t K.R.z = Fin.ofNat p (ln base b.mem 2) :=
    vt.trans (val ((ei _ (other_mem Rz) nyz.symm).trans ((eg _ (other_mem Rz) nxz.symm).trans fz))
      ((ei _ (other_mem Dy) nyd.symm).trans ((eg _ (other_mem Dy) nxd.symm).trans f1)))
  rw [h6] at kg ki kt
  have mc : ∀ r ∈ Mont.X86_64.clob 6, r ∈ powClob 6 := by decide
  refine ⟨st, Mt, ((Ff.keep.trans (kg.mono mc)).trans (ki.mono mc)).trans (kt.mono mc), ?_, ?_, fun x hx => ?_, fun hv => ?_⟩
  · refine (((Ff.unch.trans Ug).trans Ui).trans Ut).mono fun w hw => ?_
    simp only [List.mem_append] at hw ⊢
    rcases hw with (((h | h) | h) | h) | h
    · exact Or.inl h
    · exact Or.inr h
    all_goals exact Or.inl h
  · rw [et _ Zs (Zn Rz), ei _ Zs (Zn Ry), eg _ Zs (Zn Rx)]; exact f0
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · rw [et _ (other_mem Rx) nxz, ei _ (other_mem Rx) nxy]; exact lg
    · rw [et _ (other_mem Ry) nyz]; exact li
    · exact lt
  · have := InvJ2 hC h2 (hQ hv)
    rw [OddWin.oS_zero hv.1 (by have := hJ.J; omega)] at this
    rw [ex, ey, ez, ax, ay, az]
    exact this

/-! ## The method -/

/-- `[k]P` into `R`, in projective coordinates, for an odd `k` between `2 n` and `3 n`. -/
theorem vwindow_ok {K : JacWinCfg} {size : Nat} (hL : VLay K size) (hp : UnitMod Cv.p (2 ^ (64 * K.M.n))) (hC : Law Cv) (hM3 : AM3 Cv) (hO : PrimeOrder Cv)
    (h2 : (2 : Fe Cv) ≠ 0) (hpn : Cv.p < 2 ^ (64 * K.M.n)) (hone_lt : K.one < Cv.p) (hone : toM Cv.p (2 ^ (64 * K.M.n)) K.one = 1)
    (hbo : K.buildOC.inline = K.buildO.inline) {inv : Prog isa} {IW : List (Nat × Nat)}
    {P : Point Cv} (hP : onCurve Cv P = true) {k : Nat} (hkJ : k ≤ 2 * 32 ^ (K.J - 1)) {base : Addr} (hI : InvSpecJ K Cv base size inv IW) {s : State}
    (hs : Scr s base size) (hM : ModOkW K.M size Cv.p s.mem base) (hF : JacWinFixedO K Cv base s P k) :
    WP isa (vwindow K inv (2 ^ (64 * K.M.n) * 2 ^ (64 * K.M.n) % Cv.p)).inline s fun s' => KeepRegs (powClob K.M.n) s s' ∧
      Unch base (jwW K ++ ((2240, 1296) :: IW)) s.mem s'.mem ∧ ModOkW K.M size Cv.p s'.mem base ∧
      (∀ x ∈ [K.R.x, K.R.y, K.R.z], wordsVal s'.mem base x K.M.n < Cv.p) ∧
      (KIn k → Rep Cv (tmv Cv K.M.n base s' K.R.x) (tmv Cv K.M.n base s' K.R.y) (tmv Cv K.M.n base s' K.R.z) (mul k P)) := by
  have hJ := hL.lay
  have h6 := hL.n6
  have hn := hs.nowrap
  have hJ4 := hJ.J
  have hP0 := hF.ne_infinity hC
  rw [vwindow]
  simp only [Code.inline]
  rw [hbo]
  refine WP.seq (WP.mono (jbuildO_ok hJ hp hC hM3 hO hP hP0 (by decide +kernel) hs hM hF.toJacWinPt) fun a ⟨Fa, Ta⟩ => ?_)
  refine WP.seq (WP.mono (tab_ok hJ h6 hp hC hI Fa.scr Fa.mod Ta) fun b ⟨sb, kb, Ub, Mb, Tb⟩ => ?_)
  have Uab : Unch base (jwW K ++ IW) s.mem b.mem := (Fa.unch.trans Ub).mono fun w hw => by
    simp only [List.mem_append] at hw ⊢
    rcases hw with h | h | h
    · exact Or.inl h
    · exact Or.inl h
    · exact Or.inr h
  have Fb : JacWinFixedO K Cv base b P k := fixedO_unch hJ hF Uab hn (fun x hx w hw => by
      rcases List.mem_append.1 hw with h | h
      · exact hJ.ro_w hx w h
      · rcases hI.w w h with h | h | h | h | h
        · exact hJ.ro_w hx w (h ▸ mem_jwW_ws (DE_ws hJ).2.2.2)
        · exact hJ.ro_w hx w (h ▸ mem_jwW_tmp)
        · exact h.2 x (ro_mem hx)
        · exact hJ.ro_w hx w (h ▸ mem_jwW_ws (DE_ws hJ).1)
        · exact hJ.ro_w hx w (h ▸ mem_jwW_ws (DE_ws hJ).2.1))
    (fun w hw => by
      rcases List.mem_append.1 hw with h | h
      · exact hJ.bits_w w h
      · exact hI.bits w h)
  have kab : KeepRegs (powClob 6) s b := by
    have := Fa.keep; rw [h6] at this
    exact this.trans (kb.mono (by decide))
  have hV : (2240, 1296) ∈ ((2240, 1296) :: IW) := List.mem_cons_self
  have pr : VPr K base size ((2240, 1296) :: IW) P k s b := ⟨sb, Mb, Fb, Tb, kab, Uab.mono fun w hw => by
    simp only [List.mem_append, List.mem_cons] at hw ⊢
    exact hw.imp id Or.inr⟩
  refine WP.seq (WP.mono (first_ok hL hV hkJ pr) fun c hc => ?_)
  refine WP.seq (WP.mono (countLoop_ok (Q := fun t => VInv K base size ((2240, 1296) :: IW) P k s 0 t)
    (Inv := fun j t => VInv K base size ((2240, 1296) :: IW) P k s j t) (n := K.J - 1)
    (fun j t h1 hj hi => vstep_ok hL hV hC hM3 hO h2 hP hP0 (Nat.lt_trans hone_lt hpn) h1 (by omega) hi) (fun _ h => h) (by omega) hc) fun d hd => ?_)
  refine WP.seq (WP.mono (outR_ok hL hV hp hC h2 hd) fun e ⟨se, Me, ke, Ue, ez, el, eI⟩ => ?_)
  refine WP.mono (joutO_ok hJ hp hC hpn hone_lt hone (JFrame.refl se Me) ez el) fun t ⟨Ft, tl, tR⟩ => ?_
  refine ⟨by rw [h6]; have := Ft.keep; rw [h6] at this; exact ke.trans this, (Ue.trans Ft.unch).mono fun w hw => ?_, Ft.mod, tl, fun hk => tR _ (eI hk)⟩
  simp only [List.mem_append] at hw ⊢
  rcases hw with h | h
  · exact h
  · exact Or.inl h

end VG.Proof.Fe48.X86_64.P384
