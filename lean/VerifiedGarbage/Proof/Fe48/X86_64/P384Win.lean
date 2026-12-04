module

public import VerifiedGarbage.Proof.Fe48.X86_64.P384Loop
public import VerifiedGarbage.Proof.Weierstrass.CoZTable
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
import VerifiedGarbage.Proof.Framework.X86_64.Avx
import VerifiedGarbage.Proof.Weierstrass.JacCoZ
import VerifiedGarbage.Proof.Weierstrass.X86_64.TCombSelect
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd

-- separate module: the window method for any working space, proved without the code of ECDH

/-!
# P-384 on x86-64 with AVX512_IFMA: the window method around its loop

The accumulator out of the vectors (`out_ok`, `pack_ok`), and the table of odd multiples (`vtab_ok`): co-Z additions of `2 P`
(`cz`) give the multiples in order with their `Z`s' ratios (`tfwd_ok`), and one inversion and the ratios, in the other order,
give their affine coordinates (`tback_ok`). Then the method itself (`vwindow_ok`).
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

def out1O : List Out := [⟨0, 0, [⟨0, 2, true⟩]⟩, ⟨0, 1, [⟨3, 2, false⟩]⟩, ⟨0, 2, [⟨5, 1, false⟩, ⟨3, 1, true⟩]⟩, ⟨0, 3, [⟨5, 1, false⟩, ⟨3, 1, true⟩]⟩]

/-- The accumulator in its slots after an addition or a doubling. -/
abbrev accT : List Ent := accK.drop 4

theorem out1_chk : linChk par 8 accT out1O (out1 SLOTS) = some () := by decide +kernel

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

theorem out_ok {s : State} {base : Addr} (hc : Ctx par s) (hdi : s.gpr .rdi = base) {X Y Z : Fin p} (h : Holds 0 8 s accT fun i => accX X Y Z (i + 4)) :
    WP isa (.block (out1 SLOTS ++ (carI ++ save Impl.Fe48.X86_64.P384.ST))) s fun t => Vs par s t ∧
      (∀ l < 4, ln base t.mem l < 2 * p) ∧ Fin.ofNat p (ln base t.mem 0) = 2 * X ∧ Fin.ofNat p (ln base t.mem 1) = 4 * Y ∧
        Fin.ofNat p (ln base t.mem 2) = Z := by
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
  · rw [key 0 (by decide)]; simp only [outX, out1O, evF, accX, List.getD_cons_zero, Bool.cond_true, fin2]; grind -lia
  · rw [key 1 (by decide)]; simp only [outX, out1O, evF, accX, List.getD_cons_zero, List.getD_cons_succ, Bool.cond_false, fin2]; grind -lia
  · rw [key 2 (by decide)]; simp only [outX, out1O, evF, accX, List.getD_cons_zero, List.getD_cons_succ, Bool.cond_true, Bool.cond_false, fin1]; grind -lia

end

end VG.Proof.Fe48.X86_64.P384

namespace VG.Proof.Fe48.X86_64.P384

open VG VG.X86_64
open VG.Proof.P256.X86_64.Ifma
open VG.Impl.Fe48.X86_64.P384
open VG.Spec.P384 (p)

/-! ## The table of odd multiples: the blocks -/

def tdbl1O : List Out := [
  ⟨0, 0, [⟨4, 1, false⟩]⟩, ⟨0, 1, [⟨1, 1, false⟩]⟩, ⟨0, 2, [⟨0, 3, false⟩, ⟨7, 3, true⟩]⟩, ⟨0, 3, [⟨1, 1, false⟩]⟩,
  ⟨8, 0, [⟨1, 1, false⟩]⟩, ⟨8, 1, [⟨1, 1, false⟩]⟩, ⟨8, 2, [⟨0, 3, false⟩, ⟨7, 3, true⟩]⟩, ⟨8, 3, [⟨1, 1, false⟩]⟩,
  ⟨126, 0, [⟨0, 3, false⟩, ⟨7, 3, true⟩]⟩, ⟨102, 1, [⟨5, 1, false⟩]⟩]
def tdbl2O : List Out := [
  ⟨0, 0, [⟨4, 1, false⟩]⟩, ⟨0, 1, [⟨2, 1, false⟩, ⟨0, 12, true⟩]⟩, ⟨0, 2, [⟨2, 1, false⟩, ⟨0, 12, true⟩]⟩,
  ⟨0, 3, [⟨2, 1, false⟩, ⟨0, 12, true⟩]⟩, ⟨8, 0, [⟨2, 1, false⟩, ⟨0, 12, true⟩]⟩, ⟨8, 1, [⟨2, 1, false⟩, ⟨0, 12, true⟩]⟩,
  ⟨8, 2, [⟨2, 1, false⟩, ⟨0, 12, true⟩]⟩, ⟨8, 3, [⟨2, 1, false⟩, ⟨0, 12, true⟩]⟩, ⟨110, 0, [⟨1, 8, false⟩]⟩,
  ⟨110, 1, [⟨2, 1, false⟩, ⟨0, 8, true⟩]⟩, ⟨110, 2, [⟨2, 1, false⟩, ⟨0, 12, true⟩]⟩, ⟨102, 1, [⟨5, 1, false⟩]⟩]
def tdbl3O : List Out := [
  ⟨0, 0, [⟨0, 1, true⟩, ⟨4, 2, true⟩]⟩, ⟨0, 1, [⟨5, 1, false⟩]⟩, ⟨0, 2, [⟨6, 1, false⟩]⟩, ⟨0, 3, [⟨7, 2, false⟩]⟩,
  ⟨8, 0, [⟨0, 1, true⟩, ⟨4, 2, true⟩]⟩, ⟨8, 1, [⟨1, 1, false⟩]⟩, ⟨8, 2, [⟨1, 1, false⟩]⟩, ⟨8, 3, [⟨6, 1, false⟩]⟩,
  ⟨110, 0, [⟨0, 1, true⟩, ⟨4, 2, true⟩]⟩, ⟨110, 1, [⟨5, 1, false⟩]⟩, ⟨110, 2, [⟨6, 1, false⟩]⟩, ⟨110, 3, [⟨7, 2, false⟩]⟩,
  ⟨118, 0, [⟨0, 1, true⟩, ⟨4, 1, true⟩]⟩]
def tadd1O : List Out := [
  ⟨0, 0, [⟨8, 1, false⟩]⟩, ⟨0, 1, [⟨4, 1, false⟩]⟩, ⟨0, 2, [⟨1, 3, false⟩, ⟨0, 1, true⟩, ⟨2, 1, true⟩]⟩, ⟨0, 3, [⟨4, 1, false⟩]⟩,
  ⟨8, 0, [⟨2, 1, false⟩]⟩, ⟨8, 1, [⟨1, 3, false⟩, ⟨0, 1, true⟩, ⟨2, 1, true⟩]⟩, ⟨8, 2, [⟨1, 3, false⟩, ⟨0, 1, true⟩, ⟨2, 1, true⟩]⟩,
  ⟨8, 3, [⟨1, 3, false⟩, ⟨0, 1, true⟩, ⟨2, 1, true⟩]⟩, ⟨110, 1, [⟨1, 1, false⟩]⟩, ⟨110, 2, [⟨1, 3, false⟩, ⟨0, 1, true⟩, ⟨2, 1, true⟩]⟩,
  ⟨110, 3, [⟨3, 1, false⟩]⟩, ⟨126, 0, [⟨0, 1, false⟩, ⟨1, 2, true⟩, ⟨2, 1, false⟩]⟩, ⟨126, 2, [⟨6, 1, false⟩]⟩, ⟨126, 3, [⟨7, 1, false⟩]⟩]
def tadd2O : List Out := [
  ⟨0, 0, [⟨0, 2, false⟩, ⟨1, 1, true⟩]⟩, ⟨0, 1, [⟨4, 1, false⟩]⟩, ⟨0, 2, [⟨5, 1, false⟩]⟩, ⟨0, 3, [⟨6, 1, false⟩]⟩,
  ⟨8, 0, [⟨0, 2, false⟩, ⟨1, 1, true⟩]⟩, ⟨8, 1, [⟨2, 1, false⟩]⟩, ⟨8, 2, [⟨2, 1, false⟩]⟩, ⟨8, 3, [⟨5, 1, false⟩]⟩,
  ⟨110, 0, [⟨0, 2, false⟩, ⟨1, 1, true⟩]⟩, ⟨110, 1, [⟨4, 1, false⟩]⟩, ⟨110, 2, [⟨5, 1, false⟩]⟩, ⟨110, 3, [⟨6, 1, false⟩]⟩,
  ⟨118, 0, [⟨0, 1, false⟩]⟩, ⟨126, 0, [⟨7, 1, false⟩]⟩, ⟨126, 1, [⟨1, 1, false⟩, ⟨0, 1, true⟩]⟩, ⟨126, 2, [⟨8, 1, false⟩]⟩,
  ⟨126, 3, [⟨9, 1, false⟩]⟩]
def tzO : List Out := [
  ⟨0, 0, [⟨3, 1, false⟩]⟩, ⟨0, 1, [⟨3, 1, false⟩]⟩, ⟨0, 2, [⟨3, 1, false⟩]⟩, ⟨0, 3, [⟨3, 1, false⟩]⟩]
def tback1O : List Out := [
  ⟨0, 0, [⟨0, 1, false⟩]⟩, ⟨0, 1, [⟨0, 1, false⟩]⟩, ⟨0, 2, [⟨0, 1, false⟩]⟩, ⟨0, 3, [⟨0, 1, false⟩]⟩, ⟨8, 0, [⟨0, 1, false⟩]⟩,
  ⟨8, 1, [⟨2, 1, false⟩]⟩, ⟨8, 2, [⟨3, 1, false⟩]⟩, ⟨8, 3, [⟨4, 1, false⟩]⟩, ⟨126, 0, [⟨1, 1, false⟩]⟩, ⟨126, 1, [⟨2, 1, false⟩]⟩,
  ⟨126, 2, [⟨3, 1, false⟩]⟩, ⟨126, 3, [⟨4, 1, false⟩]⟩]
def tback2O : List Out := [
  ⟨0, 0, [⟨4, 1, false⟩]⟩, ⟨0, 1, [⟨1, 1, false⟩]⟩, ⟨0, 2, [⟨2, 1, false⟩]⟩, ⟨0, 3, [⟨3, 1, false⟩]⟩, ⟨8, 0, [⟨0, 1, false⟩]⟩,
  ⟨8, 1, [⟨0, 1, false⟩]⟩, ⟨8, 2, [⟨0, 1, false⟩]⟩, ⟨8, 3, [⟨0, 1, false⟩]⟩, ⟨102, 0, [⟨2, 1, false⟩]⟩]

/-- A step's elements: the factors of the first products, slot `SA` and lane 0 of `SB`; and then the sum in slot `ST`. -/
def stK : List Ent := [⟨0, 0, 17⟩, ⟨0, 1, 9⟩, ⟨0, 2, 13⟩, ⟨0, 3, 2⟩, ⟨8, 0, 17⟩, ⟨8, 1, 1⟩, ⟨8, 2, 1⟩, ⟨8, 3, 13⟩,
  ⟨110, 0, 17⟩, ⟨110, 1, 9⟩, ⟨110, 2, 13⟩, ⟨110, 3, 2⟩, ⟨118, 0, 9⟩]
def sumK : List Ent := [⟨126, 0, 13⟩, ⟨126, 1, 13⟩, ⟨126, 2, 13⟩, ⟨126, 3, 13⟩]
def xyK : List Ent := [⟨102, 0, 1⟩, ⟨102, 1, 1⟩, ⟨102, 2, 1⟩, ⟨102, 3, 1⟩]

theorem tdbl1_chk : linChk par 8 (one4 ++ xyK) tdbl1O (tdbl1 base) = some () := by decide +kernel
def D1 : List Ent := outK (one4 ++ xyK) tdbl1O
theorem tdbl2_chk : linChk par 8 (one4 ++ D1.drop 8) tdbl2O (tdbl2 base) = some () := by decide +kernel
def D2 : List Ent := outK (one4 ++ D1.drop 8) tdbl2O
theorem tdbl3_chk : linChk par 8 (one4 ++ D2.drop 8) tdbl3O (tdbl3 base) = some () := by decide +kernel
theorem tadd1_chk : linChk par 8 (one4 ++ stK.drop 8) tadd1O (tadd1 base) = some () := by decide +kernel
def S1 : List Ent := outK (one4 ++ stK.drop 8) tadd1O
theorem tadd2_chk : linChk par 8 (one4 ++ S1.drop 8) tadd2O (tadd2 base) = some () := by decide +kernel
theorem tz_chk : linChk par 8 (stK.drop 8) tzO (tz base) = some () := by decide +kernel
theorem tback1_chk : linChk par 8 (⟨102, 0, 1⟩ :: sumK) tback1O (tback1 base) = some () := by decide +kernel
theorem tback2_chk : linChk par0 8 (one4 ++ sumK) tback2O (tback2 base) = some () := by decide +kernel

/-! ## What they compute -/

/-- Two points with one `Z`: `(X, Y, Z)` and `(X - u, Y - v, Z)`. -/
structure CoZ (m : Nat) where
  X : Fin m
  Y : Fin m
  u : Fin m
  v : Fin m
  Z : Fin m

section
variable {m : Nat} [NeZero m]

/-- The first point, and the sum, with the sum's `Z`. -/
def CoZ.next (t : CoZ m) : CoZ m :=
  let W := t.X * (t.u * t.u)
  let A := t.Y * (t.u * (t.u * t.u))
  let X := t.v * t.v - 2 * W + t.u * (t.u * t.u)
  let Y := t.v * (W - X) - A
  ⟨W, A, W - X, A - Y, t.Z * t.u⟩

/-- The double of `(x, y)`, and `(x, y)`. -/
def CoZ.dbl (x y : Fin m) : CoZ m :=
  let M := 3 * (x * x - 1)
  let S := x * (y * y)
  let u := M * M - 12 * S
  ⟨M * M - 8 * S, 0 - M * u - 8 * (y * y * (y * y)), u, 0 - M * u - 16 * (y * y * (y * y)), 2 * y⟩

/-- The elements of a step. -/
def stX (t : CoZ m) (i : Nat) : Fin m :=
  match i with
  | 0 | 4 | 8 => t.v
  | 1 | 9 => t.X
  | 2 | 7 | 10 => t.u
  | 3 | 11 => t.Z
  | 5 | 6 => t.u * t.u
  | _ => t.Y

/-- The elements of a sum. -/
def sumX (t : CoZ m) (i : Nat) : Fin m :=
  match i with
  | 0 => t.next.X - t.next.u
  | 1 => t.next.Y - t.next.v
  | 2 => t.u
  | _ => t.Z

theorem fin12 : Fin.ofNat m 12 = 12 := rfl
theorem fin16 : Fin.ofNat m 16 = 16 := rfl

theorem addT (t : CoZ m) : ∀ i < 17, outX (ml4 (outX (ml4 (stX t)) tadd1O)) tadd2O i = if i < 13 then stX t.next i else sumX t (i - 13) := by
  intro i hi
  have key : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 := by omega
  obtain ⟨X, Y, u, v, Z⟩ := t
  rcases key with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [outX, tadd2O, tadd1O, evF, ml4, List.getD_cons_zero, List.getD_cons_succ, stX, sumX, CoZ.next, Bool.cond_true, Bool.cond_false, Nat.reduceLT,
      ite_true, ite_false, Nat.reduceSub, Nat.reduceAdd, fin1, fin2, fin3]
    grind -lia

/-- `(x, y, 0, 1)`. -/
def xyX (x y : Fin m) (i : Nat) : Fin m :=
  match i with
  | 0 => x
  | 1 => y
  | 2 => 0
  | _ => 1

theorem dblT (x y : Fin m) : ∀ i < 13, outX (ml4 (outX (ml4 (outX (sq4 fun i => xyX x y (if i < 4 then i else i - 4)) tdbl1O)) tdbl2O)) tdbl3O i =
    stX (CoZ.dbl x y) i := by
  intro i hi
  have key : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 := by omega
  rcases key with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [outX, tdbl1O, tdbl2O, tdbl3O, evF, ml4, sq4, List.getD_cons_zero, List.getD_cons_succ, stX, xyX, CoZ.dbl, Bool.cond_true, Bool.cond_false, Nat.reduceLT,
      ite_true, ite_false, Nat.reduceSub, Nat.reduceAdd, fin1, fin2, fin3, fin8, fin12]
    grind -lia

end

/-- The double's blocks, with their products in place. -/
def tdblC : Prog isa :=
  .seq (.block (carI ++ sqrI)) <| .seq (.block (tdbl1 base)) <| .seq (.block (car2I ++ mulI)) <| .seq (.block (tdbl2 base)) <|
    .seq (.block (car2I ++ mulI)) (.block (tdbl3 base))

/-- An addition's. -/
def taddC : Prog isa :=
  .seq (.block (car2I ++ mulI)) <| .seq (.block (tadd1 base)) <| .seq (.block (car2I ++ mulI)) (.block (tadd2 base))

theorem tdbl_ok {s₀ : State} (hc : Ctx par s₀) {x y : Fin p}
    (hH : Holds 0 8 s₀ ([⟨0, 0, 1⟩, ⟨0, 1, 1⟩, ⟨0, 2, 1⟩, ⟨0, 3, 1⟩] ++ xyK) fun i => xyX x y (if i < 4 then i else i - 4)) :
    WP isa tdblC s₀ fun s => Vs par s₀ s ∧ Holds 0 8 s stK (stX (CoZ.dbl x y)) := by
  refine WP.seq (WP.mono (fld.sqr_ok hc (by decide) hH) fun s₁ ⟨v1, h1⟩ => ?_)
  have c1 := hc.vs cst4 v1
  refine WP.seq (WP.mono (lin_ok (by decide) c1 h1 tdbl1_chk) fun s₂ ⟨⟨_, r2⟩, h2⟩ => ?_)
  have v2 := r2.vs c1.small
  have c2 := c1.vs cst4 v2
  refine WP.seq (WP.mono (fld.mul_ok c2 (by decide) h2) fun s₃ ⟨v3, h3⟩ => ?_)
  have c3 := c2.vs cst4 v3
  refine WP.seq (WP.mono (lin_ok (by decide) c3 h3 tdbl2_chk) fun s₄ ⟨⟨_, r4⟩, h4⟩ => ?_)
  have v4 := r4.vs c3.small
  have c4 := c3.vs cst4 v4
  refine WP.seq (WP.mono (fld.mul_ok c4 (by decide) h4) fun s₅ ⟨v5, h5⟩ => ?_)
  have c5 := c4.vs cst4 v5
  refine WP.mono (lin_ok (by decide) c5 h5 tdbl3_chk) fun s₆ ⟨⟨_, r6⟩, h6⟩ => ?_
  exact ⟨((((v1.trans v2).trans v3).trans v4).trans v5).trans (r6.vs c5.small), holds_le h6 (by decide) (dblT x y)⟩

theorem tadd_ok {s₀ : State} (hc : Ctx par s₀) {t : CoZ p} (hH : Holds 0 8 s₀ stK (stX t)) :
    WP isa taddC s₀ fun s => Vs par s₀ s ∧ Holds 0 8 s stK (stX t.next) ∧ Holds 0 8 s sumK (sumX t) := by
  refine WP.seq (WP.mono (fld.mul_ok hc (by decide) hH) fun s₁ ⟨v1, h1⟩ => ?_)
  have c1 := hc.vs cst4 v1
  refine WP.seq (WP.mono (lin_ok (by decide) c1 h1 tadd1_chk) fun s₂ ⟨⟨_, r2⟩, h2⟩ => ?_)
  have v2 := r2.vs c1.small
  have c2 := c1.vs cst4 v2
  refine WP.seq (WP.mono (fld.mul_ok c2 (by decide) h2) fun s₃ ⟨v3, h3⟩ => ?_)
  have c3 := c2.vs cst4 v3
  refine WP.mono (lin_ok (by decide) c3 h3 tadd2_chk) fun s₄ ⟨⟨_, r4⟩, h4⟩ => ?_
  have h5 := holds_le (K' := stK ++ sumK) h4 (by decide) (addT t)
  refine ⟨((v1.trans v2).trans v3).trans (r4.vs c3.small), fun i hi => ?_, fun i hi => ?_⟩
  · have h := h5 i (Nat.lt_of_lt_of_le hi (by decide))
    have hi' : i < 13 := hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hi, ← List.getD_eq_getElem?_getD] at h
    have h' : Hd 0 8 s₄ (stK.getD i .zero) (if i < 13 then stX t.next i else sumX t (i - 13)) := h
    rw [ite_eq_left hi'] at h'
    exact h'
  · have hi' : i < 4 := hi
    have h := h5 (13 + i) (by show 13 + i < 17; omega)
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by show 13 ≤ 13 + i; omega), ← List.getD_eq_getElem?_getD, show 13 + i - stK.length = i by show 13 + i - 13 = i; omega] at h
    have h' : Hd 0 8 s₄ (sumK.getD i .zero) (if 13 + i < 13 then stX t.next (13 + i) else sumX t (13 + i - 13)) := h
    rw [ite_eq_right (by omega), show 13 + i - 13 = i by omega] at h'
    exact h'

/-! ## The points -/

section
open Spec.Weierstrass VG.Proof.Weierstrass VG.Proof.Weierstrass.X86_64

variable {C : Curve}

/-- The points before step `k`. -/
def cz {m : Nat} [NeZero m] (x y : Fin m) : Nat → CoZ m
  | 0 => CoZ.dbl x y
  | k + 1 => (cz x y k).next

/-- `2 P` and `[2 k + 1]P`, with one `Z`. -/
structure CzOk (P : Point C) (k : Nat) (t : CoZ C.p) : Prop where
  two : InvJ C t.X t.Y t.Z (mul 2 P)
  odd : InvJ C (t.X - t.u) (t.Y - t.v) t.Z (mul (2 * k + 1) P)
  z : t.Z ≠ 0

variable (hC : Law C) (hO : PrimeOrder C) (ha : AM3 C) (hn : 34 ≤ C.n) {P : Point C} (hP : onCurve C P = true) (hP0 : P ≠ .infinity)
include hC hO ha hn hP hP0

omit hn hO hP0 in
theorem czDbl_jac {x y : Fe C} (hj : InvJ C x y 1 P) :
    InvJ C (CoZ.dbl x y).X (CoZ.dbl x y).Y (CoZ.dbl x y).Z (Spec.Weierstrass.add P P) := by
  refine InvJ.dbl' hC ha hP hj ?_
  simp only [CoZ.dbl, dblJF, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> grind -lia

theorem czDbl_ok {x y : Fe C} (hj : InvJ C x y 1 P) : CzOk P 0 (CoZ.dbl x y) := by
  have j2 := czDbl_jac hC ha hP hj
  rw [show Spec.Weierstrass.add P P = mul 2 P by
    rw [show Spec.Weierstrass.add P P = Spec.Weierstrass.add (mul 1 P) (mul 1 P) by rw [mul_one_pt], hC.add_mul_mul hP]] at j2
  have hz : (CoZ.dbl x y).Z ≠ 0 := fun hh =>
    CoZTable.two_ne_zero_pt hO hP hP0 (by omega) ((j2.z_zero_iff hC).mp hh)
  refine ⟨j2, ?_, hz⟩
  rw [show 2 * 0 + 1 = 1 from rfl, mul_one_pt]
  refine hj.rescale hC hz hC.one_ne_zero ?_ ?_ ?_ <;> simp only [CoZ.dbl] <;> grind -lia

theorem czNext_ok {t : CoZ C.p} {k : Nat} (hk : k ≤ 14) (h : CzOk P k t) : CzOk P (k + 1) t.next ∧ t.u ≠ 0 := by
  obtain ⟨h1, h2, hz⟩ := h
  have hx := zadduO_x hC hO hP hP0 hn (m := k + 1) (by omega) (by omega) h1 (by rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega]; exact h2) hz
  obtain ⟨js, jd⟩ := InvJ.zaddu hC ha (hC.onCurve_mul hP 2) (hC.onCurve_mul hP _) h1 h2 hz hx
  rw [hC.add_mul_mul hP] at js
  have e : zadduF t.X t.Y (t.X - t.u) (t.Y - t.v) t.Z =
      ((t.next.X - t.next.u, t.next.Y - t.next.v, t.next.Z), (t.next.X, t.next.Y)) := by
    simp only [zadduF, CoZ.next, Prod.mk.injEq]
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩ <;> grind -lia
  rw [e] at js jd
  have js' : InvJ C (t.next.X - t.next.u) (t.next.Y - t.next.v) t.next.Z (mul (2 * (k + 1) + 1) P) := by
    rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 2 by omega]; exact js
  refine ⟨⟨jd, js', fun hh => Window5.mul_ne_infinity hO hP hP0 (m := 2 * (k + 1) + 1) (by omega) (by omega) ((js'.z_zero_iff hC).mp hh)⟩, fun hu => hx ?_⟩
  rw [hu]; grind -lia

theorem cz_ok {x y : Fe C} (hj : InvJ C x y 1 P) : ∀ k ≤ 15, CzOk P k (cz x y k)
  | 0, _ => czDbl_ok hC hO ha hn hP hP0 hj
  | k + 1, h => (czNext_ok hC hO ha hn hP hP0 (by omega) (cz_ok hj k (by omega))).1

end

end VG.Proof.Fe48.X86_64.P384

namespace VG.Proof.Fe48.X86_64.P384

open VG VG.X86_64
open Spec.Weierstrass VG.Proof.Weierstrass VG.Proof.Weierstrass.X86_64 VG.Impl.Weierstrass.X86_64 VG.Impl.Weierstrass
open VG.Proof.P256.X86_64.Ifma (Ctx)
open VG.Impl.Fe48.X86_64.P384
open VG.Impl.Mont.X86_64 (sc)
open VG.Spec.P384 (p)
open VG.Proof.Mont VG.Proof.Mont.X86_64
open VG.Proof.P256.X86_64.Ifma (envOf ofI ofI_natCast)
open VG.Proof.X25519.X86_64 (Keeps)

attribute [local irreducible] VG.Spec.P384.p

/-! ## Between words and the vectors -/

/-- A product by plain one: out of Montgomery's form. -/
theorem toM_out {m R v : Nat} [NeZero m] {a : Fin m} (hR : UnitMod m R) (h : toM m R v = a * toM m R 1) : Fin.ofNat m v = a := by
  have hu := mul_rinv hR
  have h1 : Fin.ofNat m 1 = 1 := rfl
  unfold toM at h
  rw [h1] at h
  grind

/-- The number `R⁻¹` stands for `R⁻²`. -/
theorem toM_ri {m R ri : Nat} [NeZero m] (hR : UnitMod m R) (h : ri * R % m = 1 % m) : toM m R ri = toM m R 1 * toM m R 1 := by
  have hu := mul_rinv hR
  have h1 : Fin.ofNat m 1 = 1 := rfl
  have e : Fin.ofNat m ri * Fin.ofNat m R = 1 := by rw [← ofNat_mul', ← h1, ofNat_eq_ofNat]; exact h
  unfold toM
  rw [h1]
  grind

/-- A product by `2 R²`: twice the number, into Montgomery's form. -/
theorem toM_in {m R v : Nat} [NeZero m] (hR : UnitMod m R) : toM m R v * toM m R (2 * (R * R) % m) = 2 * Fin.ofNat m v := by
  have hu := mul_rinv hR
  unfold toM
  rw [ofNat_mod, ofNat_mul', ofNat_mul', show Fin.ofNat m 2 = (2 : Fin m) from rfl]
  grind

theorem vz_ok (s : State) : WP isa (.block [.vop .vzeroupper]) s fun t => t.mem = s.mem ∧ KeepRegs [] s t := by
  rw [WP.block_cons_iff]
  exact ⟨_, rfl, WP.block_nil ⟨rfl, fun _ _ => rfl, rfl, rfl⟩⟩

def zeroO : List Out := [⟨102, 2, []⟩, ⟨102, 3, []⟩]
theorem zero_chk : linChk par0 8 [] zeroO zeroE = some () := by decide +kernel

/-- The first entry in the registers, and in its slot. -/
def fstK : List Ent := [⟨102, 0, 1⟩, ⟨102, 1, 1⟩, ⟨102, 2, 1⟩, ⟨102, 3, 1⟩]
def fstO : List Out := [⟨0, 0, [⟨0, 1, false⟩]⟩, ⟨0, 1, [⟨1, 1, false⟩]⟩, ⟨0, 2, [⟨2, 1, false⟩]⟩, ⟨0, 3, [⟨3, 1, false⟩]⟩,
  ⟨102, 0, [⟨0, 1, false⟩]⟩, ⟨102, 1, [⟨1, 1, false⟩]⟩, ⟨102, 2, [⟨2, 1, false⟩]⟩, ⟨102, 3, [⟨3, 1, false⟩]⟩]
theorem fst_chk : linChk par 8 fstK fstO ((List.range 8).map fun i => lds SLOTS i SE i) = some () := by decide +kernel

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

end VG.Proof.Fe48.X86_64.P384

namespace VG.Proof.Fe48.X86_64.P384

open VG VG.X86_64
open Spec.Weierstrass VG.Proof.Weierstrass VG.Proof.Weierstrass.X86_64 VG.Impl.Weierstrass.X86_64 VG.Impl.Weierstrass
open VG.Proof.P256.X86_64.Ifma (Ctx)
open VG.Impl.Fe48.X86_64.P384
open VG.Impl.Mont.X86_64 (sc)
open VG.Spec.P384 (p)
open VG.Proof.Mont VG.Proof.Mont.X86_64
open VG.Proof.P256.X86_64.Ifma (envOf ofI ofI_natCast)
open VG.Proof.X25519.X86_64 (Keeps)
open VG.Impl.Rsa.X86_64.CrtIfma (at_)

attribute [local irreducible] VG.Spec.P384.p

/-! ## The copies of a sum -/

/-- After a copy through `ymm16`. -/
structure Cp (s t : State) : Prop where
  keep : KeepRegs [] s t
  v : ∀ r < 16, ∀ k, (envOf t).v r k = (envOf s).v r k

theorem Cp.refl (s : State) : Cp s s := ⟨⟨fun _ _ => rfl, rfl, rfl⟩, fun _ _ _ => rfl⟩
theorem Cp.trans {s t u : State} (h : Cp s t) (h' : Cp t u) : Cp s u :=
  ⟨h.keep.trans h'.keep, fun r hr k => (h'.v r hr k).trans (h.v r hr k)⟩

theorem vr_ne {r : Nat} (hr : r < 16) : VG.Impl.Rsa.X86_64.CrtIfma.vreg r ≠ v 16 := by
  intro h
  have := congrArg VG.Proof.Bignum.X86_64.Ifma.vi h
  revert this; revert r; decide

theorem vy_setVy (s : State) (d : VReg) (x : BitVec 256) : (s.setVy d x).vy d = x := by
  refine VG.Proof.X25519.X86_64.Ifma.eq_of_qword256 fun k _ => ?_
  have := VG.Proof.Bignum.X86_64.Ifma.qv_setVy s d d x k
  rwa [ite_eq_left rfl] at this

section
variable {base : Addr} {size : Nat}

/-- 32 bytes. -/
theorem vc1_ok {s : State} (hs : Scr s base size) {a b : Nat} (ha : a + 32 ≤ size) (hb : b + 32 ≤ size) {ms md : MemOp}
    (es : s.ea ms = base + BitVec.ofNat 64 a) (ed : ∀ t : State, t.gpr = s.gpr → t.ea md = base + BitVec.ofNat 64 b) :
    WP isa (.block [.evLoad (v 16) ms, .evStore md (v 16)]) s fun t => Cp s t ∧ Unch base [(b, 32)] s.mem t.mem ∧
      ∀ k < 4, word t.mem base (b + 8 * k) = word s.mem base (a + 8 * k) := by
  have hn := hs.nowrap
  have r1 : InRegions (s.rd ++ s.wr) (base + BitVec.ofNat 64 a) 32 := ⟨_, List.mem_append_right _ hs.wr, Offset.contains_base base ha (by omega)⟩
  have r2 : InRegions s.wr (base + BitVec.ofNat 64 b) 32 := ⟨_, hs.wr, Offset.contains_base base hb (by omega)⟩
  refine WP.block_cons_iff.2 ⟨s.setVy (v 16) (s.mem.readW (base + BitVec.ofNat 64 a) 256), by simp only [exec, State.load256, es, r1, ite_true, Option.map_some], ?_⟩
  generalize hx : s.mem.readW (base + BitVec.ofNat 64 a) 256 = x
  have g : (s.setVy (v 16) x).gpr = s.gpr := by unfold v; rfl
  have m : (s.setVy (v 16) x).mem = s.mem := VG.Proof.P256.X86_64.Ifma.mem_setVy ..
  refine WP.block_cons_iff.2 ⟨{ s.setVy (v 16) x with mem := s.mem.writeW (base + BitVec.ofNat 64 b) x }, ?_, WP.block_nil ⟨⟨⟨fun r _ => congrFun g r, rfl, rfl⟩, fun r hr k => ?_⟩, fun y hy => ?_, fun k hk => ?_⟩⟩
  · have w' : InRegions (s.setVy (v 16) x).wr (base + BitVec.ofNat 64 b) 32 := r2
    simp only [exec, ed _ g, State.store256, w', ite_true, m, vy_setVy]
  · show (VG.Proof.Bignum.X86_64.Ifma.qv (s.setVy (v 16) x) (v r) k).toInt = (VG.Proof.Bignum.X86_64.Ifma.qv s (v r) k).toInt
    rw [VG.Proof.Bignum.X86_64.Ifma.qv_setVy, ite_eq_right (vr_ne hr)]
  · have h1 := hy (b, 32) (List.mem_singleton.2 rfl)
    refine writeW_byte_off _ _ _ _ ?_
    simp only [Offset.sub_add_eq, Offset.toNat_sub_ofNat, Nat.reduceDiv]
    have := (y - base).isLt
    simp only [VG.Proof.Mont.ofs] at h1
    omega
  · have r1 := readW_writeW_inside s.mem (base + BitVec.ofNat 64 b) x (k := 8 * k) (n := 8) (by omega) (by decide)
    have r2 := readW_extract s.mem (base + BitVec.ofNat 64 a) (w := 256) (k := 8 * k) (n := 8) (by omega)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at r1 r2
    exact r1.trans (by rw [← hx]; exact r2)

/-- The eight rows of a slot's or a sum's. -/
theorem vc_ok {s : State} (hs : Scr s base size) {a b : Nat} (ha : a + 256 ≤ size) (hb : b + 256 ≤ size) (hab : a + 256 ≤ b ∨ b + 256 ≤ a)
    (f : Nat → MemOp × MemOp) (hf : ∀ i < 8, ∀ t : State, t.gpr = s.gpr → t.ea (f i).1 = base + BitVec.ofNat 64 (a + 32 * i) ∧
      t.ea (f i).2 = base + BitVec.ofNat 64 (b + 32 * i)) :
    ∀ n ≤ 8, WP isa (.block ((List.range n).flatMap fun i => [.evLoad (v 16) (f i).1, .evStore (f i).2 (v 16)])) s fun t => Cp s t ∧
      Unch base [(b, 256)] s.mem t.mem ∧ ∀ i < n, ∀ k < 4, word t.mem base (b + 32 * i + 8 * k) = word s.mem base (a + 32 * i + 8 * k)
  | 0, _ => WP.block_nil ⟨Cp.refl s, Unch.refl _ _ _, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | n + 1, hn => by
    have hw := hs.nowrap
    rw [List.range_succ, List.flatMap_append, WP.block_append_iff]
    refine WP.mono (vc_ok hs ha hb hab f hf n (by omega)) fun t ⟨ct, Ut, et⟩ => ?_
    have gt : t.gpr = s.gpr := funext fun r => ct.keep.gpr r (by simp)
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    refine WP.mono (vc1_ok (hs.of_keepRegs ct.keep (by simp)) (a := a + 32 * n) (b := b + 32 * n) (by omega) (by omega) (hf n (by omega) t gt).1
      fun u hu => (hf n (by omega) u (hu.trans gt)).2) fun u ⟨cu, Uu, eu⟩ => ⟨ct.trans cu, (Ut.trans Uu).cover (by simp; omega), fun i hi k hk => ?_⟩
    by_cases h : i = n
    · subst h
      rw [eu k hk, Ut.word (by simp; omega) (by omega)]
    · rw [Uu.word (by simp; omega) (by omega), et i (by omega) k hk]

end

/-- An element in the memory: its limbs 32 bytes apart. -/
structure MEnt (base : Addr) (m : Mem) (o u : Nat) (x : Fin p) : Prop where
  bd : ∀ j < 8, -(u * 2 ^ 57 : Nat) ≤ (word m base (o + 32 * j)).toInt ∧ (word m base (o + 32 * j)).toInt ≤ (u * 2 ^ 57 : Nat)
  val : ofI p (VG.Proof.Fe48.X86_64.num48 (fun j => (word m base (o + 32 * j)).toInt) 8) = x

open VG.Proof.Fe48.X86_64 VG.Proof.P256.X86_64.Ifma

theorem MEnt.congr {base : Addr} {m m' : Mem} {o o' u : Nat} {x : Fin p} (h : MEnt base m o u x)
    (e : ∀ j < 8, word m' base (o' + 32 * j) = word m base (o + 32 * j)) : MEnt base m' o' u x :=
  ⟨fun j hj => by rw [e j hj]; exact h.bd j hj, by
    rw [← h.val]; exact congrArg _ (sum48_congr fun j hj => by rw [e j (List.mem_range.1 hj)])⟩

/-- As an element of a slot. -/
theorem ment_hd {s : State} {base : Addr} (hdi : s.gpr .rdi = base) {b k u : Nat} (hb : 32 ≤ b) {x : Fin p} :
    Hd 0 8 s ⟨b, k, u⟩ x ↔ MEnt base s.mem (32 * (b - 32) + 8 * k) u x := by
  have e (j : Nat) : pl 0 s (b + j) k = (word s.mem base (32 * (b - 32) + 8 * k + 32 * j)).toInt := by
    rw [pl_slot hdi (by omega), show 32 * (b + j - 32) + 8 * k = 32 * (b - 32) + 8 * k + 32 * j by omega]
  exact ⟨fun h => ⟨fun j hj => by rw [← e]; exact h.bd j hj, by simp only [← e]; exact h.val⟩,
    fun h => ⟨fun j hj => by dsimp only; rw [e]; exact h.bd j hj, by simp only [e]; exact h.val⟩⟩

/-! ## The sums -/

/-- What code keeps that writes the ranges `W`. -/
structure Fr (base : Addr) (size : Nat) (W : List (Nat × Nat)) (s t : State) : Prop where
  scr : Scr t base size
  keep : KeepRegs (powClob 6) s t
  unch : Unch base W s.mem t.mem

section
variable {base : Addr} {size : Nat} {W : List (Nat × Nat)}

theorem Fr.refl {s : State} (h : Scr s base size) : Fr base size W s s := ⟨h, ⟨fun _ _ => rfl, rfl, rfl⟩, Unch.refl _ _ _⟩

theorem Fr.next {s t u : State} (h : Fr base size W s t) {rs : List Reg} (k : KeepRegs rs t u) (hr : (∀ r ∈ rs, r ∈ powClob 6) ∧ .rdi ∉ rs) {W' : List (Nat × Nat)}
    (hU : Unch base W' t.mem u.mem) (hW : ∀ w ∈ W', ∃ w' ∈ W, w'.1 ≤ w.1 ∧ w.1 + w.2 ≤ w'.1 + w'.2) : Fr base size W s u :=
  ⟨h.scr.of_keepRegs k hr.2, h.keep.trans (k.mono hr.1), (h.unch.trans hU).cover fun w hw => by
    rcases List.mem_append.1 hw with h' | h'
    · exact ⟨w, h', Nat.le_refl _, Nat.le_refl _⟩
    · exact hW w h'⟩

/-- Code that writes no memory. -/
theorem Fr.regs {s t u : State} (h : Fr base size W s t) {rs : List Reg} (k : KeepRegs rs t u) (hr : (∀ r ∈ rs, r ∈ powClob 6) ∧ .rdi ∉ rs)
    (hm : u.mem = t.mem) : Fr base size W s u :=
  h.next k hr (W' := []) (by rw [hm]; exact Unch.refl _ _ _) (by simp)

theorem Fr.vs {s t u : State} (h : Fr base size W s t) (v : Vs par t u) (hW : (2240, 1056) ∈ W) : Fr base size W s u :=
  h.next (rs := []) ⟨fun r _ => by rw [v.gpr], v.rd, v.wr⟩ (by decide) (W' := [(2496, 800)]) (by have := v.mem; rw [h.scr.rdi] at this; exact this)
    fun w hw => ⟨_, hW, by simp at hw; subst hw; decide⟩

/-- `rdx` at sum `i`. -/
theorem tptr_ok (s : State) {i o : Nat} (hi : i < 16) (ho : o < 2 ^ 31) (hb : s.gpr .rbx = BitVec.ofNat 64 i) :
    WP isa (.block (tptr o)) s fun t => (t.gpr .rdx = s.gpr .rdi + BitVec.ofNat 64 (o + 256 * i) ∧ t.mem = s.mem) ∧ KeepRegs [.rdx] s t := by
  refine wpk _ ?_ rfl
  unfold tptr
  have e := VG.Proof.Mont.X86_64.se_imm ho
  have e2 : (BitVec.ofNat 64 i) <<< 8 = BitVec.ofNat 64 (256 * i) := by
    have : ∀ i < 16, (BitVec.ofNat 64 i) <<< 8 = BitVec.ofNat 64 (256 * i) := by decide
    exact this i hi
  xrun [e, hb]
  rw [e2, BitVec.add_comm (BitVec.ofNat 64 (256 * i)), BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm o]

/-- The counter of the sums. -/
theorem cnt_ok (s : State) {i n : Nat} (hi : i < n) (hn : n ≤ 15) (hb : s.gpr .rbx = BitVec.ofNat 64 i) :
    WP isa (.block [.alu .add .rbx (.imm 1), .alu .cmp .rbx (.imm (BitVec.ofNat 32 n))]) s fun t =>
      ((t.gpr .rbx = BitVec.ofNat 64 (i + 1) ∧ t.zf = some (decide (n - (i + 1) = 0))) ∧ t.mem = s.mem) ∧ KeepRegs [.rbx] s t := by
  refine wpk _ ?_ rfl
  have e := VG.Proof.Mont.X86_64.se_imm (c := n) (by omega)
  have e1 : BitVec.ofNat 64 i + 1 = BitVec.ofNat 64 (i + 1) := by rw [BitVec.ofNat_add]; rfl
  have e2 : (BitVec.ofNat 64 (i + 1) - BitVec.ofNat 64 n == 0#64) = decide (n - (i + 1) = 0) := by
    have : ∀ n < 16, ∀ i < n, (BitVec.ofNat 64 (i + 1) - BitVec.ofNat 64 n == 0#64) = decide (n - (i + 1) = 0) := by decide
    exact this n (by omega) i hi
  xrun [e, hb]
  exact ⟨e1, by rw [e1]; exact e2⟩

theorem sl_ea {s t : State} (hs : Scr s base size) (i : Nat) (ht : t.gpr = s.gpr) :
    t.ea (sl SLOTS Impl.Fe48.X86_64.P384.ST i) = base + BitVec.ofNat 64 (3008 + 32 * i) := by
  have e : sl SLOTS Impl.Fe48.X86_64.P384.ST i = sc (3008 + 32 * i) := by
    have : SLOTS + (256 * Impl.Fe48.X86_64.P384.ST + 32 * i) = 3008 + 32 * i := by unfold SLOTS Impl.Fe48.X86_64.P384.ST; omega
    rw [← this]; rfl
  rw [e, ea_sc, congrFun ht, hs.rdi]

/-- Slot `ST` into sum `i`. -/
theorem tput_ok {s : State} (hs : Scr s base size) {o : Nat} (hz : 3264 ≤ size) (ho : o + 256 ≤ size) (ho' : o + 256 ≤ 3008 ∨ 3264 ≤ o)
    (hd : s.gpr .rdx = base + BitVec.ofNat 64 o) :
    WP isa (.block tput) s fun t => Cp s t ∧ Unch base [(o, 256)] s.mem t.mem ∧
      ∀ i < 8, ∀ k < 4, word t.mem base (o + 32 * i + 8 * k) = word s.mem base (3008 + 32 * i + 8 * k) :=
  vc_ok hs (by omega) ho (by omega) (fun i => (sl SLOTS Impl.Fe48.X86_64.P384.ST i, at_ .rdx (32 * i))) (fun i hi t ht => ⟨sl_ea hs i ht, by
    show t.gpr .rdx + BitVec.ofInt 64 ((32 * i : Nat) : Int) = _
    rw [congrFun ht, hd, BitVec.ofInt_natCast, BitVec.add_assoc, ← BitVec.ofNat_add]⟩) 8 (Nat.le_refl _)

/-- Sum `i` into slot `ST`. -/
theorem tget_ok {s : State} (hs : Scr s base size) {o : Nat} (hz : 3264 ≤ size) (ho : o + 256 ≤ size) (ho' : o + 256 ≤ 3008 ∨ 3264 ≤ o)
    (hd : s.gpr .rdx = base + BitVec.ofNat 64 o) :
    WP isa (.block tget) s fun t => Cp s t ∧ Unch base [(3008, 256)] s.mem t.mem ∧
      ∀ i < 8, ∀ k < 4, word t.mem base (3008 + 32 * i + 8 * k) = word s.mem base (o + 32 * i + 8 * k) :=
  vc_ok hs ho (by omega) (by omega) (fun i => (at_ .rdx (32 * i), sl SLOTS Impl.Fe48.X86_64.P384.ST i)) (fun i hi t ht => ⟨by
    show t.gpr .rdx + BitVec.ofInt 64 ((32 * i : Nat) : Int) = _
    rw [congrFun ht, hd, BitVec.ofInt_natCast, BitVec.add_assoc, ← BitVec.ofNat_add], sl_ea hs i ht⟩) 8 (Nat.le_refl _)

/-- The sums `j < i`, as the slot was. -/
def Sums (K : JacWinCfg) (base : Addr) (m : Mem) (t : Nat → CoZ p) (i : Nat) : Prop :=
  ∀ j < i, ∀ c < 4, MEnt base m (K.tbl + 256 * j + 8 * c) 13 (sumX (t j) c)

theorem Sums.unch {K : JacWinCfg} {m m' : Mem} {t : Nat → CoZ p} {i : Nat} (h : Sums K base m t i) (hU : Unch base W m m')
    (hW : ∀ w ∈ W, K.tbl + 256 * i ≤ w.1 ∨ w.1 + w.2 ≤ K.tbl) (hn : K.tbl + 256 * i ≤ 2 ^ 64) : Sums K base m' t i := fun j hj c hc =>
  (h j hj c hc).congr fun k hk => hU.word (fun w hw => by have := hW w hw; omega) (by omega)

/-- Where the table is. -/
structure TPl (K : JacWinCfg) (size : Nat) : Prop where
  sz : 3536 ≤ size
  le : K.tbl + 3840 ≤ size
  imm : K.tbl + 240 < 2 ^ 31
  v : K.tbl + 3840 ≤ 2240 ∨ 3536 ≤ K.tbl

end

open VG.Proof.Fe48.X86_64 VG.Proof.P256.X86_64.Ifma

/-- Elements in the registers of the products and in slots, after a copy. -/
theorem holds_cp {s t : State} {base : Addr} {W : List (Nat × Nat)} (hs : s.gpr .rdi = base) (ht : t.gpr .rdi = base)
    (hv : ∀ r < 16, ∀ k, (envOf t).v r k = (envOf s).v r k) (hU : Unch base W s.mem t.mem) (hW : ∀ w ∈ W, 3264 ≤ w.1 ∨ w.1 + w.2 ≤ 2496)
    {K : List Ent} (hK : ∀ a ∈ K, (a.b ≤ 8 ∨ 110 ≤ a.b ∧ a.b ≤ 118) ∧ a.k < 4) {x : Nat → Fin p} (h : Holds 0 8 s K x) : Holds 0 8 t K x := fun i hi => by
  have ha : K.getD i .zero ∈ K := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem _
  obtain ⟨h1, h3⟩ := hK _ ha
  rcases h1 with h1 | h1
  · have e (j : Nat) (hj : j < 8) : pl 0 t ((K.getD i .zero).b + j) (K.getD i .zero).k = pl 0 s ((K.getD i .zero).b + j) (K.getD i .zero).k := by
      rw [pl_reg 0 t (by omega), pl_reg 0 s (by omega), hv _ (by omega)]
    have h' := h i hi
    exact ⟨fun j hj => by rw [e j hj]; exact h'.bd j hj, by
      rw [← h'.val]; exact congrArg _ (sum48_congr fun j hj => e j (List.mem_range.1 hj))⟩
  · exact hd_unch hs ht hU ⟨by omega, by omega, h3⟩ (fun w hw j hj => by have := hW w hw; omega) (h i hi)

theorem xrbx_ok (s : State) : WP isa (.block [.alu32 .xor .rbx (.reg .rbx)]) s fun t => (t.gpr .rbx = BitVec.ofNat 64 0 ∧ t.mem = s.mem) ∧ KeepRegs [.rbx] s t := by
  refine wpk _ ?_ rfl
  xrun []

/-- What the forward pass writes. -/
def fW (K : JacWinCfg) : List (Nat × Nat) := [(2240, 1056), (K.tbl, 3840)]

/-- After `i` sums. -/
structure FInv (K : JacWinCfg) (base : Addr) (size : Nat) (x y : Fin p) (s₀ : State) (i : Nat) (t : State) : Prop where
  fr : Fr base size (fW K) s₀ t
  rbx : t.gpr .rbx = BitVec.ofNat 64 i
  ptr : t.gpr .r10 = base + BitVec.ofNat 64 3296
  st : Holds 0 8 t stK (stX (cz x y i))
  sums : Sums K base t.mem (cz x y) i

theorem tfwd_ok {K : JacWinCfg} {base : Addr} {size : Nat} (hT : TPl K size) {n : Nat} (h1 : 1 ≤ n) (hn : n ≤ 15) {s : State} (hs : Scr s base size)
    (hk : KOk base s.mem) (h10 : s.gpr .r10 = base + BitVec.ofNat 64 3296) {x y : Fin p} (hH : Holds 0 8 s fstK (xyX x y)) :
    WP isa (tfwd K n).inline s (FInv K base size x y s n) := by
  have hz := hT.sz; have hle := hT.le; have hv := hT.v; have hw := hs.nowrap
  have hk' {t : State} (h : Fr base size (fW K) s t) : KOk base t.mem := hk.unch h.unch (by simp [fW]; omega)
  have hc {t : State} (h : Fr base size (fW K) s t) (h10 : t.gpr .r10 = base + BitVec.ofNat 64 3296) : Ctx par t := ctx_ok h.scr hz h10 (hk' h)
  have e0 : (tfwd K n).inline = .seq (.block ((List.range 8).map fun i => lds SLOTS i SE i)) (.seq tdblC (.seq (.block [.alu32 .xor .rbx (.reg .rbx)])
    (.loop (.seq taddC (.block (tptr K.tbl ++ (tput ++ [.alu .add .rbx (.imm 1), .alu .cmp .rbx (.imm (BitVec.ofNat 32 n))])))) .ne))) := rfl
  rw [e0]
  refine WP.seq (WP.mono (lin_ok (by decide) (hc (Fr.refl hs) h10) hH fst_chk) fun a ⟨⟨_, ra⟩, ha⟩ => ?_)
  have va := ra.vs (hc (Fr.refl hs) h10).small
  have Fa := (Fr.refl (W := fW K) hs).vs va (by simp [fW])
  refine WP.seq (WP.mono (tdbl_ok (x := x) (y := y) (hc Fa (by rw [va.gpr]; exact h10)) (holds_le ha (by decide) ?_)) fun b ⟨vb, hb⟩ => ?_)
  · intro i hi
    have hi : i < 8 := hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact one_term _ _
  have Fb := Fa.vs vb (by simp [fW])
  refine WP.seq (WP.mono (vk rfl (xrbx_ok b)) fun c ⟨⟨⟨c0, cm⟩, kc⟩, cv⟩ => ?_)
  have Fc := Fb.regs kc (by decide) cm
  refine countLoop_ok (Inv := fun j t => FInv K base size x y s (n - j) t) (n := n) (fun j t h1 hj I => ?_) (fun t h => h) h1
    ⟨Fc, by rw [Nat.sub_self]; exact c0, by rw [kc.gpr _ (by decide), vb.gpr, va.gpr]; exact h10,
      by rw [Nat.sub_self]; exact holds_vk cv cm (kc.gpr _ (by decide)) hb, fun j hj => absurd hj (by omega)⟩
  rw [show n - (j - 1) = n - j + 1 by omega]
  generalize hi : n - j = i at I
  have hin : i < n := by omega
  have ez : (decide (j - 1 = 0)) = decide (n - (i + 1) = 0) := decide_eq_decide.2 (by omega)
  rw [ez]
  clear ez hi hj h1
  refine WP.seq (WP.mono (tadd_ok (hc I.fr I.ptr) I.st) fun d ⟨vd, hst, hsum⟩ => ?_)
  have Fd := I.fr.vs vd (by simp [fW])
  rw [WP.block_append_iff]
  refine WP.mono (vk rfl (tptr_ok d (i := i) (o := K.tbl) (by omega) (by have := hT.imm; omega) (by rw [vd.gpr]; exact I.rbx))) fun e ⟨⟨⟨e1, em⟩, ke⟩, ev⟩ => ?_
  have Fe := Fd.regs ke (by decide) em
  rw [Fd.scr.rdi] at e1
  rw [WP.block_append_iff]
  refine WP.mono (tput_ok Fe.scr (o := K.tbl + 256 * i) (by omega) (by omega) (by omega) e1) fun f ⟨cf, Uf, ef⟩ => ?_
  have Ff := Fe.next cf.keep (by simp) Uf (by simp [fW]; omega)
  refine WP.mono (vk rfl (cnt_ok f hin hn (by rw [cf.keep.gpr _ (by simp), ke.gpr _ (by decide), vd.gpr]; exact I.rbx))) fun t ⟨⟨⟨⟨t1, tz⟩, tm⟩, kt⟩, tv⟩ => ?_
  have Ft := Ff.regs kt (by decide) tm
  have hv' : ∀ r < 16, ∀ k, (envOf t).v r k = (envOf d).v r k := fun r hr k => by rw [tv, cf.v r hr, ev]
  have Udt : Unch base [(K.tbl + 256 * i, 256)] d.mem t.mem := by rw [tm, ← em]; exact Uf
  have Uid := vd.mem
  rw [I.fr.scr.rdi] at Uid
  refine ⟨⟨Ft, t1, by rw [kt.gpr _ (by decide), cf.keep.gpr _ (by simp), ke.gpr _ (by decide), vd.gpr]; exact I.ptr,
    holds_cp Fd.scr.rdi Ft.scr.rdi hv' Udt (by simp; omega) (by decide) hst, fun j hj c hc => ?_⟩, tz⟩
  by_cases hji : j = i
  · subst hji
    have h := (ment_hd Fd.scr.rdi (b := 126) (k := c) (u := 13) (by decide)).1 (show Hd 0 8 d ⟨126, c, 13⟩ (sumX (cz x y j) c) by
      have := hsum c hc
      rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3) with rfl | rfl | rfl | rfl <;> exact this)
    refine h.congr fun k hk => ?_
    rw [tm]
    have := ef k hk c hc
    rw [em] at this
    rw [show K.tbl + 256 * j + 8 * c + 32 * k = K.tbl + 256 * j + 32 * k + 8 * c by omega, this]
    exact congrArg _ (by omega)
  · refine (I.sums j (by omega) c hc).congr fun k hk => ?_
    rw [Udt.word (by simp; omega) (by omega)]
    exact Unch.word Uid (by intro w hw; have : w = (2496, 800) := List.mem_singleton.1 hw; subst this; dsimp only; omega) (by omega)

/-! ## Affine coordinates -/

/-- A sum's blocks, with their products in place. -/
def taffC : Prog isa :=
  .seq (.block (tback1 VG.Proof.Fe48.X86_64.P384.base)) <| .seq (.block (car2I ++ mulI)) <| .seq (.block (tback2 VG.Proof.Fe48.X86_64.P384.base)) (.block (car2I ++ mulI))

theorem aff_ok {base : Addr} {size : Nat} {s : State} (hs : Scr s base size) (hz : 3536 ≤ size) (hk : KOk base s.mem)
    (h10 : s.gpr .r10 = base + BitVec.ofNat 64 3296) {w : Fin p} {q : Nat → Fin p} (hw : Hd 0 8 s ⟨102, 0, 1⟩ w) (hS : Holds 0 8 s sumK q) :
    WP isa taffC s fun t => KeepRegs [] s t ∧ Unch base [(2240, 1056)] s.mem t.mem ∧ Hd 0 8 t ⟨102, 0, 1⟩ (w * q 2) ∧
      ∃ r, Holds 0 8 t one4 r ∧ r 0 = q 0 * (w * w) ∧ r 1 = w * q 1 * (w * w) := by
  have c0 := ctx_ok hs hz h10 hk
  have hH : Holds 0 8 s (⟨102, 0, 1⟩ :: sumK) fun i => if i = 0 then w else q (i - 1) := fun i hi => by
    cases i with
    | zero => exact hw
    | succ i => exact hS i (Nat.lt_of_succ_lt_succ hi)
  refine WP.seq (WP.mono (lin_ok (by decide) c0 hH tback1_chk) fun a ⟨⟨_, ra⟩, ha⟩ => ?_)
  have va := ra.vs c0.small
  have c1 := c0.vs cst4 va
  refine WP.seq (WP.mono (fld.mul_ok c1 (by decide) ha) fun b ⟨vb, hb⟩ => ?_)
  have v0 := va.trans vb
  have Ub := v0.mem
  rw [hs.rdi] at Ub
  have kb : KeepRegs [] s b := ⟨fun r _ => by rw [v0.gpr], v0.rd, v0.wr⟩
  have sb := hs.of_keepRegs kb (by simp)
  have kkb : KOk base b.mem := hk.unch Ub (by intro w hw; have : w = (2496, 800) := List.mem_singleton.1 hw; subst this; dsimp only; omega)
  have c2 := ctx0_ok sb hz (by rw [v0.gpr]; exact h10) kkb
  refine WP.seq (WP.mono (lin_ok (by decide) c2 (holds_le (K' := one4 ++ sumK) (y := fun i => if i < 4 then (if i = 0 then w * w else if i = 1 then w * q 1 else if i = 2 then w * q 2 else w * q 3) else q (i - 4)) hb (by decide) ?_) tback2_chk) fun d ⟨⟨_, rd⟩, hd⟩ => ?_)
  · intro i hi
    have hi : i < 8 := hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [outX, tback1O, one_term, List.getD_cons_zero, List.getD_cons_succ, Nat.reduceLT, ite_true, ite_false, Nat.reduceSub, Nat.reduceAdd] <;> rfl
  have Ud := (rd.vs c2.small).mem
  have gd := (rd.vs c2.small).gpr
  rw [sb.rdi] at Ud
  have kd : KeepRegs [] b d := ⟨fun r _ => by rw [gd], (rd.vs c2.small).rd, (rd.vs c2.small).wr⟩
  have sd := sb.of_keepRegs kd (by simp)
  have d10 : d.gpr .r10 = base + BitVec.ofNat 64 3296 := by rw [gd, v0.gpr]; exact h10
  have kkd : KOk base d.mem := kkb.unch Ud (by intro w hw; have : w = (2240, 1056) := List.mem_singleton.1 hw; subst this; dsimp only; omega)
  have c3 := ctx_ok sd hz d10 kkd
  refine WP.mono (fld.mul_ok c3 (by decide) hd) fun t ⟨vt, ht⟩ => ?_
  have Ut := vt.mem
  rw [sd.rdi] at Ut
  refine ⟨(kb.trans kd).trans ⟨fun r _ => by rw [vt.gpr], vt.rd, vt.wr⟩, ((Ub.trans Ud).trans Ut).cover ?_, ?_,
    fun i => if i = 0 then q 0 * (w * w) else if i = 1 then w * q 1 * (w * w) else if i = 2 then w * q 2 * (w * w) else w * q 3 * (w * w), ?_, rfl, rfl⟩
  · have e1 : (par.lo, par.win - par.lo) = (2496, 800) := rfl
    have e2 : (par0.lo, par0.win - par0.lo) = (2240, 1056) := rfl
    rw [e1, e2]; simp
  · exact ⟨(ht 4 (by decide)).bd, (ht 4 (by decide)).val.trans (one_term _ 2)⟩
  · refine holds_le (K' := one4) ht (by decide) fun i hi => ?_
    have hi : i < 4 := hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
      simp only [outX, tback2O, one_term, List.getD_cons_zero, List.getD_cons_succ, Nat.reduceLT, ite_true, ite_false, Nat.reduceSub, Nat.reduceAdd] <;> rfl

/-! ## Out of the vectors -/

/-- The registers' elements, in slot `ST`. -/
theorem ln_ok {s : State} {base : Addr} (hc : Ctx par s) (hdi : s.gpr .rdi = base) {x : Nat → Fin p} {K : List Ent}
    (hK : 4 ≤ K.length ∧ ∀ i < 4, (K.getD i .zero).b = 0 ∧ (K.getD i .zero).k = i ∧ (K.getD i .zero).u ≤ 31) (h : Holds 0 8 s K x) :
    WP isa (.block (carI ++ save Impl.Fe48.X86_64.P384.ST)) s fun t => Vs par s t ∧
      ∀ l < 4, ln base t.mem l < 2 * p ∧ Fin.ofNat p (ln base t.mem l) = x l := by
  have h4 : Holds 0 8 s [⟨0, 0, 31⟩, ⟨0, 1, 31⟩, ⟨0, 2, 31⟩, ⟨0, 3, 31⟩] x := holds_le h ⟨hK.1, fun i hi => by
    have hi : i < 4 := hi
    obtain ⟨a, b, c⟩ := hK.2 i hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> exact ⟨a, b, c⟩⟩ fun _ _ => rfl
  obtain ⟨wa, xa⟩ := args_reg (N := 1) (n := 8) (sp := 3264) (c := 4) (by decide) rfl (by decide) h4
  rw [WP.block_append_iff]
  refine WP.mono (carry_ok hc wa (o := 0) (by decide) (by decide) (by decide) carOut) fun b ⟨vb, hb⟩ => ?_
  have cb := hc.vs cst4 vb
  have hb' : ∀ k < 4, ∀ j < 8, 0 ≤ (envOf b).v j k ∧ (envOf b).v j k ≤ 2 ^ 48 + 2 ^ 16 := fun k hk j hj => by
    have := (hb k hk).2 j hj
    rw [Nat.zero_add] at this
    unfold ivO at this
    omega
  refine WP.mono (save_ok (base := base) cb (by rw [vb.gpr]; exact hdi) hb') fun t ⟨vt, ht⟩ => ⟨vb.trans vt, fun l hl => ⟨ln_lt fun i hi => by
    have := ht l hl i hi; have := hb' l hl i hi; omega, ?_⟩⟩
  have e := (hb l hl).1
  have e' := xa l hl
  rw [Nat.div_eq_of_lt hl, Nat.mod_eq_of_lt hl, Nat.mul_zero] at e'
  rw [← e', ← e, ← ofI_natCast, ln_val (ht l hl)]
  unfold nR
  simp only [Nat.zero_add]

section
variable {base : Addr} {size : Nat}

/-- Words to where `rdx` is. -/
theorem cw_ok {s : State} (hs : Scr s base size) {a b N : Nat} (ha : a + 8 * N ≤ size) (hb : b + 8 * N ≤ size) (hab : a + 8 * N ≤ b ∨ b + 8 * N ≤ a)
    (hd : s.gpr .rdx = base + BitVec.ofNat 64 b) :
    ∀ n ≤ N, WP isa (.block ((List.range n).flatMap fun i => [.mov .rax (.mem (sc (a + 8 * i))), .store (at_ .rdx (8 * i)) .rax])) s fun t =>
      KeepRegs [.rax] s t ∧ Unch base [(b, 8 * N)] s.mem t.mem ∧ ∀ i < n, word t.mem base (b + 8 * i) = word s.mem base (a + 8 * i)
  | 0, _ => WP.block_nil ⟨⟨fun _ _ => rfl, rfl, rfl⟩, Unch.refl _ _ _, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | n + 1, hn => by
    have hw := hs.nowrap
    rw [List.range_succ, List.flatMap_append, WP.block_append_iff]
    refine WP.mono (cw_ok hs ha hb hab hd n (by omega)) fun t ⟨kt, Ut, et⟩ => ?_
    have ht := hs.of_keepRegs kt (by decide)
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have e (u : State) : u.ea (sc (a + 8 * n)) = u.gpr .rdi + BitVec.ofNat 64 (a + 8 * n) := ea_sc u _
    have e' (u : State) : u.ea (at_ .rdx (8 * n)) = u.gpr .rdx + BitVec.ofNat 64 (8 * n) := by
      show u.gpr .rdx + BitVec.ofInt 64 ((8 * n : Nat) : Int) = _
      rw [BitVec.ofInt_natCast]
    have r1 : InRegions (t.rd ++ t.wr) (base + BitVec.ofNat 64 (a + 8 * n)) 8 := ⟨_, List.mem_append_right _ ht.wr, Offset.contains_base base (by omega) (by omega)⟩
    have r2 : InRegions t.wr (base + BitVec.ofNat 64 (b + 8 * n)) 8 := ⟨_, ht.wr, Offset.contains_base base (by omega) (by omega)⟩
    have hdi := ht.rdi
    have hdx : t.gpr .rdx + BitVec.ofNat 64 (8 * n) = base + BitVec.ofNat 64 (b + 8 * n) := by
      rw [kt.gpr _ (by decide), hd, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hw : WP isa (.block [.mov .rax (.mem (sc (a + 8 * n))), .store (at_ .rdx (8 * n)) .rax]) t fun u =>
        u.mem = t.mem.writeW (base + BitVec.ofNat 64 (b + 8 * n)) (word t.mem base (a + 8 * n)) ∧ KeepRegs [.rax] t u := by
      refine wpk _ ?_ rfl
      xrun [e, e', hdi, r1, r2, hdx]
    refine WP.mono hw fun u ⟨um, ku⟩ => ?_
    have Uu : Unch base [(b + 8 * n, 8)] t.mem u.mem := by rw [um]; exact (writeW_outside t.mem base _ (by omega)).unch
    refine ⟨kt.trans ku, (Ut.trans Uu).cover (by simp; omega), fun i hi => ?_⟩
    by_cases h : i = n
    · subst h
      rw [um]
      refine (word_writeW_self ..).trans (Ut.word (by simp; omega) (by omega))
    · rw [Uu.word (by simp; omega) (by omega), et i (by omega)]

end

/-! ## The entries -/

section
variable {base : Addr} {size : Nat}

/-- `rdx` at entry `i + 2`. -/
theorem tentp_ok (s : State) {i o : Nat} (hi : i < 16) (ho : o < 2 ^ 31) (hb : s.gpr .rbx = BitVec.ofNat 64 i) :
    WP isa (.block [.mov .rdx (.reg .rbx), .shift .shl .rdx 8, .mov .rax (.reg .rbx), .shift .shl .rax 4, .alu .sub .rdx (.reg .rax),
      .alu .add .rdx (.reg .rdi), .alu .add .rdx (.imm (BitVec.ofNat 32 o))]) s fun t =>
      (t.gpr .rdx = s.gpr .rdi + BitVec.ofNat 64 (o + 240 * i) ∧ t.mem = s.mem) ∧ KeepRegs [.rax, .rdx] s t := by
  refine wpk _ ?_ rfl
  have e := VG.Proof.Mont.X86_64.se_imm ho
  have e2 : (BitVec.ofNat 64 i) <<< 8 - (BitVec.ofNat 64 i) <<< 4 = BitVec.ofNat 64 (240 * i) := by
    have : ∀ i < 16, (BitVec.ofNat 64 i) <<< 8 - (BitVec.ofNat 64 i) <<< 4 = BitVec.ofNat 64 (240 * i) := by decide
    exact this i hi
  xrun [e, hb]
  rw [e2, BitVec.add_comm (BitVec.ofNat 64 (240 * i)), BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm o]

theorem drbx_ok (s : State) {j : Nat} (h1 : 1 ≤ j) (hb : s.gpr .rbx = BitVec.ofNat 64 j) :
    WP isa (.block [.alu .sub .rbx (.imm 1)]) s fun t => (t.gpr .rbx = BitVec.ofNat 64 (j - 1) ∧ t.mem = s.mem) ∧ KeepRegs [.rbx] s t := by
  refine wpk _ ?_ rfl
  have e : BitVec.ofNat 64 j - 1 = BitVec.ofNat 64 (j - 1) := by
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    rw [BitVec.ofNat_add, Nat.add_sub_cancel]; exact BitVec.add_sub_cancel ..
  xrun [hb]
  exact e

end

/-- Entry `m`, in affine coordinates and not in Montgomery's form, is `[2 m - 1]P`. -/
def EntA (K : JacWinCfg) (base : Addr) (P : Point Cv) (mem : Mem) (m : Nat) : Prop :=
  wordsVal mem base (K.tbl + 240 * (m - 1)) 6 < p ∧ wordsVal mem base (K.tbl + 240 * (m - 1) + 48) 6 < p ∧
    InvJ Cv (Fin.ofNat p (wordsVal mem base (K.tbl + 240 * (m - 1)) 6)) (Fin.ofNat p (wordsVal mem base (K.tbl + 240 * (m - 1) + 48) 6)) 1 (mul (2 * m - 1) P)

theorem EntA.congr {K : JacWinCfg} {base : Addr} {P : Point Cv} {m m' : Mem} {i : Nat} (h : EntA K base P m i)
    (e0 : wordsVal m' base (K.tbl + 240 * (i - 1)) 6 = wordsVal m base (K.tbl + 240 * (i - 1)) 6)
    (e1 : wordsVal m' base (K.tbl + 240 * (i - 1) + 48) 6 = wordsVal m base (K.tbl + 240 * (i - 1) + 48) 6) : EntA K base P m' i := by
  unfold EntA; rw [e0, e1]; exact h

/-- What the backward pass writes. -/
def bW (K : JacWinCfg) : List (Nat × Nat) := [(2240, 1056), (K.tbl, 3840), (K.D.x, 96), (K.M.tmp, 48)]

/-- Where its slots are. -/
structure BPl (K : JacWinCfg) (size : Nat) : Prop extends TPl K size where
  n6 : K.M.n = 6
  dy : K.D.y = K.D.x + 48
  dle : K.D.x + 96 ≤ size
  dv : K.D.x + 96 ≤ 2240 ∨ 3536 ≤ K.D.x
  dt : K.D.x + 96 ≤ K.tbl ∨ K.tbl + 3840 ≤ K.D.x
  dmo : K.M.mo + 48 ≤ K.D.x ∨ K.D.x + 96 ≤ K.M.mo
  tv : K.M.tmp + 48 ≤ 2240 ∨ 3536 ≤ K.M.tmp
  tt : K.M.tmp + 48 ≤ K.tbl ∨ K.tbl + 3840 ≤ K.M.tmp
  td : K.M.tmp + 48 ≤ K.D.x ∨ K.D.x + 96 ≤ K.M.tmp
  mv : K.M.mo + 48 ≤ 2240 ∨ 3536 ≤ K.M.mo
  mt : K.M.mo + 48 ≤ K.tbl ∨ K.tbl + 3840 ≤ K.M.mo

/-- Before the sums `j - 1`, …: the inverse of the `Z` of the last of them, and the entries of the others. -/
structure BInv (K : JacWinCfg) (base : Addr) (size : Nat) (P : Point Cv) (x y : Fin p) (n : Nat) (s₀ : State) (j : Nat) (t : State) : Prop where
  fr : Fr base size (bW K) s₀ t
  rbx : t.gpr .rbx = BitVec.ofNat 64 j
  w : ∃ w : Fin p, Hd 0 8 t ⟨102, 0, 1⟩ w ∧ w * (cz x y j).Z = 1
  sums : Sums K base t.mem (cz x y) j
  ent : ∀ m, j + 2 ≤ m → m ≤ n + 1 → EntA K base P t.mem m

/-- A point, by the inverse of its `Z`. -/
theorem aff_pt {C : Curve} (hC : Law C) {X Y Z w : Fe C} {Q : Point C} (h : InvJ C X Y Z Q) (hw : w * Z = 1) : InvJ C (X * (w * w)) (w * Y * (w * w)) 1 Q :=
  h.rescale hC (l := w) (m := 1) (fun h0 => hC.one_ne_zero (by rw [← hw, h0]; grind)) hC.one_ne_zero (by grind) (by grind) (by rw [← hw]; grind)

theorem tback_ok {K : JacWinCfg} {base : Addr} {size : Nat} (hT : BPl K size) {n : Nat} (h1 : 1 ≤ n) (hn : n ≤ 15) {s : State} (hs : Scr s base size)
    (hk : KOk base s.mem) (hM : ModOkW K.M size Cv.p s.mem base) (hC : Law Cv) {P : Point Cv} {x y : Fin p} (hz : ∀ k ≤ 15, CzOk P k (cz x y k))
    (hwz : ∃ w : Fin p, Hd 0 8 s ⟨102, 0, 1⟩ w ∧ w * (cz x y n).Z = 1) (hS : Sums K base s.mem (cz x y) n) :
    WP isa (tback K n).inline s fun t => Fr base size (bW K) s t ∧ ∀ m, 2 ≤ m → m ≤ n + 1 → EntA K base P t.mem m := by
  have hsz := hT.sz; have hle := hT.le; have hv := hT.v; have hw := hs.nowrap
  have hk' {t : State} (h : Fr base size (bW K) s t) : KOk base t.mem := hk.unch h.unch (by simp [bW]; have := hT.dv; have := hT.tv; omega)
  have e0 : (tback K n).inline = .seq (.block [.mov32 .rbx (.imm (BitVec.ofNat 32 n))]) (.loop (.seq (.block ([.alu .sub .rbx (.imm 1)] ++ ptr ++ tptr K.tbl ++ tget)) (.seq taffC
    (.block (carI ++ save Impl.Fe48.X86_64.P384.ST ++ [.vop .vzeroupper] ++ pack K.M 0 K.D.x ++ pack K.M 1 K.D.y ++ tent K ++ [.alu .test .rbx (.reg .rbx)])))) .ne) := rfl
  have hn6 := hT.n6; have hdy := hT.dy; have hdle := hT.dle; have hdv := hT.dv; have hdt := hT.dt; have hdmo := hT.dmo
  have htv := hT.tv; have htt := hT.tt; have htd := hT.td; have hmv := hT.mv; have hmt := hT.mt
  have hM' {t : State} (h : Fr base size (bW K) s t) : ModOkW K.M size Cv.p t.mem base :=
    hM.unch h.unch (by rw [hn6]; have := hM.sep; rw [hn6] at this; simp [bW]; omega) hw
  rw [e0]
  refine WP.seq (WP.mono (mov32Rbx_ok s (j := n) (by omega)) fun a ⟨a1, ka⟩ => ?_)
  have Fa := (Fr.refl (W := bW K) hs).regs (Keeps.regs ka) (by decide) ka.2.1
  have wa : ∃ w : Fin p, Hd 0 8 a ⟨102, 0, 1⟩ w ∧ w * (cz x y n).Z = 1 := by
    obtain ⟨w, hw, e⟩ := hwz
    exact ⟨w, (ment_hd Fa.scr.rdi (by decide)).2 (by rw [ka.2.1]; exact (ment_hd hs.rdi (by decide)).1 hw), e⟩
  refine countLoop_ok (Inv := BInv K base size P x y n s) (n := n) (fun j t h1 hj I => ?_) (fun t I => ⟨I.fr, fun m h2 hm => I.ent m h2 hm⟩) h1
    ⟨Fa, a1, wa, fun j hj c hc => by rw [ka.2.1]; exact hS j hj c hc, fun m h2 hm => absurd hm (by omega)⟩
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  obtain ⟨w, hw, ew⟩ := I.w
  simp only [List.append_assoc]
  -- the sum into its slot
  apply WP.seq
  rw [WP.block_append_iff]
  refine WP.mono (drbx_ok t (j := i + 1) (by omega) I.rbx) fun b ⟨⟨b1, bm⟩, kb⟩ => ?_
  rw [Nat.add_sub_cancel] at b1
  have Fb := I.fr.regs kb (by decide) bm
  refine ptr_ok b _ _ fun c c10 cm kc _ => ?_
  have Fc := Fb.regs kc (by decide) cm
  rw [Fb.scr.rdi] at c10
  rw [WP.block_append_iff]
  refine WP.mono (tptr_ok c (i := i) (o := K.tbl) (by omega) (by have := hT.imm; omega) (by rw [kc.gpr _ (by decide)]; exact b1)) fun d ⟨⟨d1, dm⟩, kd⟩ => ?_
  have Fd := Fc.regs kd (by decide) dm
  rw [Fc.scr.rdi] at d1
  have tm : d.mem = t.mem := by rw [dm, cm, bm]
  refine WP.mono (tget_ok Fd.scr (o := K.tbl + 256 * i) (by omega) (by omega) (by omega) d1) fun e ⟨ce, Ue, ee⟩ => ?_
  have Fe := Fd.next ce.keep (by simp) Ue (by simp [bW])
  rw [tm] at Ue ee
  have hSe : Holds 0 8 e sumK (sumX (cz x y i)) := fun c hc => by
    have hc : c < 4 := hc
    have h := (ment_hd Fe.scr.rdi (b := 126) (k := c) (u := 13) (by decide)).2 ((I.sums i (Nat.lt_succ_self i) c hc).congr fun k hk => by
      have := ee k hk c hc
      rw [show K.tbl + 256 * i + 8 * c + 32 * k = K.tbl + 256 * i + 32 * k + 8 * c by omega, ← this]
      exact congrArg _ (by omega))
    rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3) with rfl | rfl | rfl | rfl <;> exact h
  have hwe : Hd 0 8 e ⟨102, 0, 1⟩ w := hd_unch I.fr.scr.rdi Fe.scr.rdi Ue (by decide) (by simp; omega) hw
  -- its coordinates
  apply WP.seq
  refine WP.mono (aff_ok Fe.scr hsz (hk' Fe) (by rw [ce.keep.gpr _ (by simp), kd.gpr _ (by decide)]; exact c10) hwe hSe) fun f ⟨kf, Uf, wf, r, hr, r0, r1⟩ => ?_
  have Ff := Fe.next kf (by simp) Uf (by simp [bW])
  have f10 : f.gpr .r10 = base + BitVec.ofNat 64 3296 := by rw [kf.gpr _ (by simp), ce.keep.gpr _ (by simp), kd.gpr _ (by decide)]; exact c10
  rw [← List.append_assoc carI, WP.block_append_iff]
  refine WP.mono (ln_ok (ctx_ok Ff.scr hsz f10 (hk' Ff)) Ff.scr.rdi (by decide) hr) fun g ⟨vg, hg⟩ => ?_
  have Fg := Ff.vs vg (by simp [bW])
  have Ug := vg.mem
  rw [Ff.scr.rdi] at Ug
  rw [WP.block_append_iff]
  refine WP.mono (vz_ok g) fun h ⟨hm, kh⟩ => ?_
  have Fh := Fg.regs kh (by simp) hm
  rw [← hm] at hg
  rw [WP.block_append_iff]
  refine WP.mono (pack_ok (M := K.M) (m := p) Fh.scr hsz hn6 (hM' Fh) htv (l := 0) (o := K.D.x) (by decide) (by omega) (by omega) (by omega) (hg 0 (by decide)).1)
    fun k ⟨k1, kk, Uk⟩ => ?_
  have Fk := Fh.next kk (by decide) Uk (by simp [bW])
  rw [WP.block_append_iff]
  refine WP.mono (pack_ok (M := K.M) (m := p) Fk.scr hsz hn6 (hM' Fk) htv (l := 1) (o := K.D.y) (by decide) (by omega) (by omega) (by omega)
    (by rw [ln_eq Uk (by simp; omega) (by decide)]; exact (hg 1 (by decide)).1)) fun l ⟨l1, kl, Ul⟩ => ?_
  rw [ln_eq Uk (by simp; omega) (by decide)] at l1
  have Fl := Fk.next kl (by decide) Ul (by simp [bW]; omega)
  have l0 : wordsVal l.mem base K.D.x 6 = ln base h.mem 0 % p := by
    rw [← k1]; exact Ul.wordsVal (by simp; omega) (by omega)
  have lb : l.gpr .rbx = BitVec.ofNat 64 i := by
    rw [kl.gpr _ (by decide), kk.gpr _ (by decide), kh.gpr _ (by simp), vg.gpr, kf.gpr _ (by simp), ce.keep.gpr _ (by simp), kd.gpr _ (by decide), kc.gpr _ (by decide)]
    exact b1
  -- the entry
  have et : tent K = [.mov .rdx (.reg .rbx), .shift .shl .rdx 8, .mov .rax (.reg .rbx), .shift .shl .rax 4, .alu .sub .rdx (.reg .rax),
      .alu .add .rdx (.reg .rdi), .alu .add .rdx (.imm (BitVec.ofNat 32 (K.tbl + 240)))] ++
      (List.range 12).flatMap fun i => [.mov .rax (.mem (sc (K.D.x + 8 * i))), .store (at_ .rdx (8 * i)) .rax] := by
    have : K.ent 2 0 = K.tbl + 240 := by rw [ent_eq]; unfold jg; rw [hn6]
    rw [tent, this]
  rw [et, List.append_assoc, WP.block_append_iff]
  have himm := hT.imm
  refine WP.mono (tentp_ok l (i := i) (o := K.tbl + 240) (by omega) (by omega) lb) fun q ⟨⟨q1, qm⟩, kq⟩ => ?_
  have Fq := Fl.regs kq (by decide) qm
  rw [Fl.scr.rdi] at q1
  rw [WP.block_append_iff]
  refine WP.mono (cw_ok Fq.scr (a := K.D.x) (N := 12) (by omega) (by omega) (by omega) q1 12 (Nat.le_refl _)) fun u ⟨ku, Uu, eu⟩ => ?_
  have Fu := Fq.next ku (by decide) Uu (by simp [bW]; omega)
  refine WP.mono (testRbx_ok u (j := i) (by omega) (by rw [ku.gpr _ (by decide), kq.gpr _ (by decide)]; exact lb)) fun v ⟨vz, kv⟩ => ?_
  have Fv := Fu.regs (Keeps.regs kv) (by simp) kv.2.1
  have Ufv : Unch base [(2496, 800), (K.D.x, 96), (K.M.tmp, 48), (K.tbl + 240 + 240 * i, 96)] f.mem v.mem := by
    rw [hm] at Uk
    rw [qm] at Uu
    rw [kv.2.1]
    refine (((Ug.trans Uk).trans Ul).trans Uu).cover ?_
    have e1 : (par.lo, par.win - par.lo) = (2496, 800) := rfl
    rw [e1]; simp; omega
  have Utv : Unch base [(2240, 1056), (K.D.x, 96), (K.M.tmp, 48), (K.tbl + 240 + 240 * i, 96)] t.mem v.mem :=
    ((Ue.trans Uf).trans Ufv).cover (by simp)
  refine ⟨⟨Fv, ?_, ⟨w * (cz x y i).u, hd_unch Ff.scr.rdi Fv.scr.rdi Ufv (by decide) (fun w hw j hj => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl | rfl | rfl <;> dsimp only <;> omega) wf, ?_⟩,
    Sums.unch (fun j hj => I.sums j (by omega)) Utv (by simp; omega) (by omega), fun m h2 hm => ?_⟩, vz⟩
  · rw [kv.1 _ (by simp), ku.gpr _ (by decide), kq.gpr _ (by decide)]; exact lb
  · have e : (cz x y (i + 1)).Z = (cz x y i).Z * (cz x y i).u := rfl
    rw [e] at ew
    rw [← ew]; grind -lia
  · by_cases hmi : m = i + 2
    · subst hmi
      have hp0 : 0 < p := by unfold VG.Spec.P384.p; decide
      have ev (d : Nat) (hd : d + 48 ≤ 96) (h8 : d % 8 = 0) : wordsVal v.mem base (K.tbl + 240 * (i + 2 - 1) + d) 6 = wordsVal l.mem base (K.D.x + d) 6 := by
        refine wordsVal_congr₂ _ _ _ fun k hk => ?_
        have := eu (d / 8 + k) (by omega)
        rw [kv.2.1, ← qm, show K.tbl + 240 * (i + 2 - 1) + d + 8 * k = K.tbl + 240 + 240 * i + 8 * (d / 8 + k) by omega, this]
        exact congrArg _ (by omega)
      have v0 := (ev 0 (by decide) (by decide)).trans l0
      have v1 := (ev 48 (by decide) (by decide)).trans ((congrArg (fun o => wordsVal l.mem base o 6) hdy.symm).trans l1)
      rw [Nat.add_zero] at v0
      refine ⟨by rw [v0]; exact Nat.mod_lt _ hp0, by rw [v1]; exact Nat.mod_lt _ hp0, ?_⟩
      rw [v0, v1, ofNat_mod, ofNat_mod, (hg 0 (by decide)).2, (hg 1 (by decide)).2, r0, r1]
      have J := (hz (i + 1) (by omega)).odd
      rw [show 2 * (i + 2) - 1 = 2 * (i + 1) + 1 by omega]
      exact aff_pt hC J ew
    · exact (I.ent m (by omega) hm).congr (Utv.wordsVal (by simp; omega) (by omega)) (Utv.wordsVal (by simp; omega) (by omega))

/-! ## The table -/

/-- The point `(x, y)` at `a` into the entry's slot, as `(x, y, 0, 1)`. -/
theorem ent1_ok {base : Addr} {size : Nat} {s : State} (hs : Scr s base size) (hz : 3536 ≤ size) (hk : KOk base s.mem) {a : Nat} (ha : a + 96 ≤ size)
    (ha' : a + 96 ≤ 2240 ∨ 3536 ≤ a) :
    WP isa (.block (ptr ++ (zeroE ++ (entry a ++ ([.mov32 .rax (.imm 1), .store (sc (la SE 3 0)) .rax] : List Instr))))) s fun t => Fr base size [(2240, 1056)] s t ∧
      t.gpr .r10 = base + BitVec.ofNat 64 3296 ∧ Lane base 3 (BitVec.ofNat 64 1) t.mem ∧
      Holds 0 8 t fstK (xyX (Fin.ofNat p (wordsVal s.mem base a 6)) (Fin.ofNat p (wordsVal s.mem base (a + 48) 6))) := by
  have hn := hs.nowrap
  refine ptr_ok s _ _ fun b b10 bm kb _ => ?_
  have Fb : Fr base size [(2240, 1056)] s b := (Fr.refl hs).regs kb (by decide) bm
  rw [hs.rdi] at b10
  have kkb : KOk base b.mem := by rw [bm]; exact hk
  rw [WP.block_append_iff]
  refine WP.mono (lin_ok (m := p) (x := fun _ => 0) (by decide) (ctx0_ok Fb.scr hz b10 kkb) (holds_nil _ _) zero_chk) fun c ⟨⟨_, rc⟩, hc⟩ => ?_
  have vc := rc.vs (ctx0_ok Fb.scr hz b10 kkb).small
  have Uc : Unch base [(2240, 1056)] b.mem c.mem := by have := vc.mem; rw [Fb.scr.rdi] at this; exact this
  have Fc := Fb.next (rs := []) ⟨fun r _ => by rw [vc.gpr], vc.rd, vc.wr⟩ (by decide) Uc (fun w hw => ⟨w, hw, Nat.le_refl _, Nat.le_refl _⟩)
  have c2 : Lane base 2 _ c.mem := lane_zero Fc.scr.rdi (hc 0 (by decide))
  have c3 : Lane base 3 _ c.mem := lane_zero Fc.scr.rdi (hc 1 (by decide))
  have e (d : Nat) (hd : d = a ∨ d = a + 48) : wordsVal c.mem base d 6 = wordsVal s.mem base d 6 := Fc.unch.wordsVal (fun w hw => by
    simp only [List.mem_singleton] at hw; subst hw; dsimp only; omega) (by omega)
  rw [WP.block_append_iff]
  refine WP.mono (entry_ok Fc.scr hz (a := a) (by omega) (by omega)) fun d ⟨⟨dx, dy, Ud⟩, kd⟩ => ?_
  rw [e _ (Or.inl rfl)] at dx
  rw [e _ (Or.inr rfl)] at dy
  have Fd := Fc.next kd (by decide) Ud (by simp [eW, w4])
  have d2 := c2.unch (by decide) Ud (eW_lane (by decide) (by decide))
  have d3 := c3.unch (by decide) Ud (eW_lane (by decide) (by decide))
  refine WP.mono (st3_ok Fd.scr hz (Or.inl ⟨rfl, rfl⟩)) fun t ⟨⟨e3, Ue⟩, ke⟩ => ?_
  have Fe := Fd.next ke (by decide) Ue (by simp)
  have k3 (l : Nat) (hl : l < 4) (h3 : l ≠ 3) {z : Fin p} (h : Hd 0 8 d ⟨102, l, 1⟩ z) : Hd 0 8 t ⟨102, l, 1⟩ z :=
    hd_unch Fd.scr.rdi Fe.scr.rdi Ue ⟨(by decide : 32 ≤ 102), (by decide : 102 ≤ 126), hl⟩ (fun w hw j hj => by
      simp only [List.mem_singleton] at hw; subst hw; dsimp only; omega) h
  have e3' : Lane base 3 (BitVec.ofNat 64 1) t.mem := ⟨e3, fun i hi h1 => by
    rw [Ue.word (fun w hw => by simp only [List.mem_singleton] at hw; subst hw; dsimp only; omega) (by omega)]; exact d3.2 i hi h1⟩
  refine ⟨Fe, by rw [ke.gpr _ (by decide), kd.gpr _ (by decide), vc.gpr]; exact b10, e3', ?_⟩
  exact lt4 (k3 0 (by decide) (by decide) dx) (k3 1 (by decide) (by decide) dy)
    (k3 2 (by decide) (by decide) (d2.hd Fd.scr.rdi (by decide) (by decide))) (e3'.hd Fe.scr.rdi (by decide) (by decide))

/-- The number at `a` into the entry's slot. -/
theorem limbs6_ok {base : Addr} {size : Nat} {s : State} (hs : Scr s base size) (hz : 3536 ≤ size) {a : Nat} (ha : a + 48 ≤ size)
    (ha' : a + 48 ≤ 2240 ∨ 3296 ≤ a) :
    WP isa (.block (limbs6 a 0)) s fun t => Fr base size [(2240, 1056)] s t ∧ Hd 0 8 t ⟨102, 0, 1⟩ (Fin.ofNat p (wordsVal s.mem base a 6)) := by
  have hn := hs.nowrap
  have sp {t : State} (ht : Scr t base size) (h9 : t.gpr .r9 = BitVec.ofNat 64 (2 ^ 48 - 1)) (b o : Nat) (hb : b + 24 ≤ size)
      (ho : o + 104 ≤ size) := wpk [.rax, .rcx, .rdx, .r8] (split3_ok ht hb ho h9) rfl
  have e0 : limbs6 a 0 = [.mov .r9 (.imm (-1)), .shift .shr .r9 16] ++ (split3 a 2240 ++ split3 (a + 24) 2368) := rfl
  rw [e0, WP.block_append_iff]
  have hd : WP isa (.block [.mov .r9 (.imm (-1)), .shift .shr .r9 16]) s fun t =>
      (t.gpr .r9 = BitVec.ofNat 64 (2 ^ 48 - 1) ∧ t.mem = s.mem) ∧ KeepRegs [.r9] s t := by
    refine wpk _ ?_ rfl
    xrun []
  refine WP.mono hd fun t₀ ⟨⟨h9, hm⟩, k₀⟩ => ?_
  have F0 := (Fr.refl (W := [(2240, 1056)]) hs).regs k₀ (by decide) hm
  rw [WP.block_append_iff]
  refine WP.mono (sp F0.scr h9 a 2240 (by omega) (by omega)) fun t₁ ⟨⟨l1, u1, h9⟩, k1⟩ => ?_
  have F1 := F0.next k1 (by decide) u1 (by simp [w4])
  refine WP.mono (sp F1.scr h9 (a + 24) 2368 (by omega) (by omega)) fun t₂ ⟨⟨l2, u2, h9⟩, k2⟩ => ?_
  have F2 := F1.next k2 (by decide) u2 (by simp [w4])
  have kw (d : Nat) (hd : a ≤ d ∧ d + 8 ≤ a + 48) : word t₁.mem base d = word s.mem base d := F1.unch.word (fun w hw => by
    simp only [List.mem_singleton] at hw; subst hw; dsimp only; omega) (by omega)
  refine ⟨F2, hd_ent F2.scr.rdi (fun i hi => ?_) (fun i hi => ?_)⟩
  · rw [u2.word (by simp [w4]; omega) (by omega), ← hm]
    exact l1 i hi
  · rw [l2 i hi, kw _ (by omega), kw _ (by omega), kw _ (by omega)]

theorem VLay.bpl {K : JacWinCfg} {size : Nat} (h : VLay K size) : BPl K size := by
  have hJ := h.lay
  have h6 := h.n6
  have Dx : K.D.x ∈ jwOther K := by jw_mem
  have Dy : K.D.y ∈ jwOther K := by jw_mem
  have dy := h.dy
  have a1 := hJ.le (other_mem Dx); have a2 := hJ.le (other_mem Dy)
  have b1 := h.sl _ (other_mem Dx); have b2 := h.sl _ (other_mem Dy)
  have c1 := hJ.tbl _ (List.mem_append_right _ Dx); have c2 := hJ.tbl _ (List.mem_append_right _ Dy)
  have d1 := hJ.lay.mo _ (other_mem Dx); have d2 := hJ.lay.mo _ (other_mem Dy)
  have e1 := hJ.lay.tmp _ (other_mem Dx); have e2 := hJ.lay.tmp _ (other_mem Dy)
  have g := hJ.grid_le
  have := h.sz; have := h.imm; have := h.tv; have := h.tt; have := h.mt; have := h.tmp; have := h.mo
  rw [h6] at a1 a2 c1 c2 d1 d2 e1 e2 g
  constructor <;> first | omega | (constructor <;> omega)

/-- What the table's code writes besides the slots (`V`), and the inversion of it (`IW`). -/
structure VW (K : JacWinCfg) (V IW : List (Nat × Nat)) : Prop where
  v : (2240, 1296) ∈ V
  t : (K.tbl, 3840) ∈ V
  d : (K.D.x, 96) ∈ V
  i : ∀ w ∈ IW, w ∈ V
  mo : ∀ w ∈ V, K.M.mo + 48 ≤ w.1 ∨ w.1 + w.2 ≤ K.M.mo
  ro : ∀ x ∈ jwRo K, ∀ w ∈ V, x + 48 ≤ w.1 ∨ w.1 + w.2 ≤ x
  bits : ∀ w ∈ V, K.bits + 5 * K.J ≤ w.1 ∨ w.1 + w.2 ≤ K.bits
  it : ∀ w ∈ IW, K.tbl + 3840 ≤ w.1 ∨ w.1 + w.2 ≤ K.tbl

/-- What the code writes once it has `P`'s coordinates. -/
def aW (K : JacWinCfg) (IW : List (Nat × Nat)) : List (Nat × Nat) :=
  [(2240, 1296), (K.tbl, 3840), (K.D.x, 96), (K.M.tmp, 48), (K.R.z, 48), (K.E.x, 48)] ++ IW

theorem aW_l {K : JacWinCfg} {IW W : List (Nat × Nat)}
    (h : ∀ w ∈ W, ∃ w' ∈ [(2240, 1296), (K.tbl, 3840), (K.D.x, 96), (K.M.tmp, 48), (K.R.z, 48), (K.E.x, 48)], w'.1 ≤ w.1 ∧ w.1 + w.2 ≤ w'.1 + w'.2) :
    ∀ w ∈ W, ∃ w' ∈ aW K IW, w'.1 ≤ w.1 ∧ w.1 + w.2 ≤ w'.1 + w'.2 := fun w hw => by
  obtain ⟨w', h1, h2⟩ := h w hw
  exact ⟨w', List.mem_append_left _ h1, h2⟩

theorem aW_mo {K : JacWinCfg} {size : Nat} (hL : VLay K size) {base : Addr} {inv : Prog isa} {IW : List (Nat × Nat)} (hI : InvSpecJ K Cv base size inv IW)
    {mem : Mem} (hM : ModOkW K.M size Cv.p mem base) : ∀ w ∈ aW K IW, K.M.mo + 8 * K.M.n ≤ w.1 ∨ w.1 + w.2 ≤ K.M.mo := fun w hw => by
  have hJ := hL.lay
  have hB := hL.bpl
  rcases List.mem_append.1 hw with hw | hw
  · have mz := hJ.lay.mo K.R.z (other_mem (by jw_mem))
    have me := hJ.lay.mo K.E.x (by rw [hJ.Tx]; exact jg_mem (by decide))
    have h1 := hL.mo; have h2 := hB.mt; have h3 := hB.dmo; have h4 := hM.sep
    rw [hL.n6] at mz me h4 ⊢
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega
  · exact hI.mo hJ hM w hw

theorem aW_r {K : JacWinCfg} {size : Nat} (hL : VLay K size) {base : Addr} {inv : Prog isa} {IW : List (Nat × Nat)} (hI : InvSpecJ K Cv base size inv IW) :
    ∀ w ∈ aW K IW, ∀ x ∈ [K.R.x, K.R.y], x + 8 * K.M.n ≤ w.1 ∨ w.1 + w.2 ≤ x := fun w hw x hx => by
  have hJ := hL.lay
  have hne := fun i j hi hj h => hJ.ap_oth (K := K) (i := i) (j := j) hi hj h
  obtain ⟨hx, rz, rx, ry⟩ : x ∈ jwOther K ∧ (x + 8 * K.M.n ≤ K.R.z ∨ K.R.z + 8 * K.M.n ≤ x) ∧ (x + 8 * K.M.n ≤ K.D.x ∨ K.D.x + 8 * K.M.n ≤ x) ∧
      (x + 8 * K.M.n ≤ K.D.y ∨ K.D.y + 8 * K.M.n ≤ x) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact ⟨by jw_mem, hne 0 2 (by decide) (by decide) (by decide), hne 0 3 (by decide) (by decide) (by decide), hne 0 4 (by decide) (by decide) (by decide)⟩
    · exact ⟨by jw_mem, hne 1 2 (by decide) (by decide) (by decide), hne 1 3 (by decide) (by decide) (by decide), hne 1 4 (by decide) (by decide) (by decide)⟩
  have re := hJ.jg_apart (List.mem_append_right _ hx) (i := 80) (by decide)
  rw [← hJ.Tx] at re
  have rt := hJ.lay.tmp x (other_mem hx)
  rcases List.mem_append.1 hw with hw | hw
  · have rg := hJ.tbl x (List.mem_append_right _ hx)
    have rs := hL.sl x (other_mem hx)
    have dy := hL.dy
    rw [hL.n6] at rz rx ry re rt rg ⊢
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega
  · rcases hI.w w hw with rfl | rfl | ⟨-, h⟩ | rfl | rfl
    · exact re
    · exact rt
    · exact h x (other_mem hx)
    · exact rx
    · exact ry

section
variable {K : JacWinCfg} {size : Nat} {V IW : List (Nat × Nat)} (hL : VLay K size) (hV : VW K V IW) (hp : UnitMod Cv.p (2 ^ (64 * K.M.n))) (hC : Law Cv)
  {base : Addr}
include hL hp

/-- `P`'s coordinates out of Montgomery's form. -/
theorem xyP_ok {s : State} (hs : Scr s base size) (hM : ModOkW K.M size Cv.p s.mem base) {P : Point Cv}
    (hF : JacWinPt K Cv base s P) {rest : Prog isa} {Q : State → Prop}
    (hr : ∀ c, Scr c base size → ModOkW K.M size Cv.p c.mem base → KeepRegs (powClob 6) s c → Unch base (jwW K) s.mem c.mem →
      wordsVal c.mem base K.R.x 6 < p → wordsVal c.mem base (K.R.x + 48) 6 < p →
      InvJ Cv (Fin.ofNat p (wordsVal c.mem base K.R.x 6)) (Fin.ofNat p (wordsVal c.mem base (K.R.x + 48) 6)) 1 P → WP isa rest.inline c Q) :
    WP isa (Code.seq (.block (setConst K.M.n K.D.y 1)) (.seq (fprogB K.M [.mul K.R.x K.P.x K.D.y, .mul K.R.y K.P.y K.D.y]) rest)).inline s Q := by
  have hJ := hL.lay
  have h6 := hL.n6
  have hn := hs.nowrap
  have h1p : 1 < Cv.p := by decide +kernel
  have hD := (DE_ws hJ).2.1
  have Rx : K.R.x ∈ jwOther K := by jw_mem
  have Ry : K.R.y ∈ jwOther K := by jw_mem
  have Px : K.P.x ∈ jwRo K := by jw_mem
  have Py : K.P.y ∈ jwRo K := by jw_mem
  have Dy : K.D.y ∈ jwOther K := by jw_mem
  have ro {x y : Nat} (hx : x ∈ jwRo K) (hy : y ∈ jwOther K) : x ≠ y := fun e => hJ.ro x hx (e ▸ hy)
  have nxy : K.R.x ≠ K.R.y := hJ.oth_ne (i := 0) (j := 1) (by decide) (by decide) (by decide)
  have nxd : K.R.x ≠ K.D.y := hJ.oth_ne (i := 0) (j := 4) (by decide) (by decide) (by decide)
  simp only [Code.inline]
  refine WP.seq (WP.mono (setConst_ok hs (hJ.le (ws_mem hD)) (x := 1) (by rw [h6]; decide)) fun a ⟨a1, ka, Oa⟩ => ?_)
  have Ua : Unch base (jwW K) s.mem a.mem := Oa.unch.mono fun w hw => by
    simp only [List.mem_singleton] at hw; subst hw; exact mem_jwW_ws hD
  have sa := hs.of_keepRegs ka (by decide)
  have ea {x : Nat} (hx : x ∈ jwRo K) : wordsVal a.mem base x K.M.n = wordsVal s.mem base x K.M.n :=
    Oa.wordsVal (hJ.lay.apart _ _ (ro_mem hx) (ws_mem hD) (ro hx Dy)) (by have := hJ.le (ro_mem hx); omega)
  have la {x : Nat} (hx : x ∈ jwRo K) (h : x ∈ [K.P.x, K.P.y, K.P.z]) : wordsVal a.mem base x K.M.n < Cv.p := by rw [ea hx]; exact hF.ro_lt x h
  apply WP.seq
  rw [fprogB_cons_iff]
  refine WP.mono (slotMulJ_ok hJ hp sa (hM.unch Ua (hJ.w_mo hM) hn) (other_ws Rx) (ro_mem Px) (ws_mem hD) (la Px (by simp)) (by rw [a1]; exact h1p))
    fun b ⟨sb, kb, Ub, Mb, lb, vb, eb⟩ => ?_
  rw [fprogB_single]
  refine WP.mono (slotMulJ_ok hJ hp sb Mb (other_ws Ry) (ro_mem Py) (ws_mem hD) (by rw [eb _ (ro_mem Py) (ro Py Rx)]; exact la Py (by simp))
    (by rw [eb _ (ws_mem hD) nxd.symm, a1]; exact h1p)) fun c ⟨sc, kc, Uc, Mc, lc, vc, ec⟩ => ?_
  have e1 : tmv Cv K.M.n base a K.D.y = toM Cv.p (2 ^ (64 * K.M.n)) 1 := by unfold tmv; rw [a1]
  rw [tmv_congr (eb _ (ro_mem Py) (ro Py Rx)), tmv_congr (eb _ (ws_mem hD) nxd.symm), e1, tmv_congr (ea Py)] at vc
  rw [e1, tmv_congr (ea Px), ← tmv_congr (ec _ (other_mem Rx) nxy)] at vb
  have px := toM_out hp vb
  have py := toM_out hp vc
  rw [← ec _ (other_mem Rx) nxy] at lb
  have J : InvJ Cv (tmv Cv K.M.n base s K.P.x) (tmv Cv K.M.n base s K.P.y) (tmv Cv K.M.n base s K.P.z) P := InvJ.of_rep01 hF.pt (Or.inl hF.pz)
  rw [hF.pz, ← px, ← py] at J
  rw [h6] at kb kc lb lc J
  rw [hL.ry] at lc J
  exact hr c sc Mc (((ka.mono (by decide)).trans (kb.mono (by decide))).trans (kc.mono (by decide)))
    (((Ua.trans Ub).trans Uc).mono fun w hw => by simpa only [List.mem_append, or_self] using hw) lb lc J

include hC

omit hC in
/-- A product on the slots, and all that it writes. -/
theorem sMul_ok {s : State} (hs : Scr s base size) (hM : ModOkW K.M size Cv.p s.mem base) {o b : Nat} (ho : o ∈ jwSlots K) (hb : b ∈ jwSlots K)
    (hlo : wordsVal s.mem base o K.M.n < Cv.p) (hlb : wordsVal s.mem base b K.M.n < Cv.p) :
    WP isa (opProg K.M (.mul o o b)).inline s fun t => KeepRegs (clob K.M.n) s t ∧ Unch base [(o, 48), (K.M.tmp, 48)] s.mem t.mem ∧
      tmv Cv K.M.n base t o = tmv Cv K.M.n base s o * tmv Cv K.M.n base s b ∧ wordsVal t.mem base o K.M.n < Cv.p := by
  have h2 {x : Nat} {q : Nat → Prop} (h0 : q o) (h1 : q b) (hx : x ∈ [o, b]) : q x := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact h0
    · exact h1
  have I : VG.Proof.Weierstrass.X86_64.Inv K.M base size Cv.p (· ∈ jwSlots K) [o, b] (tmv Cv K.M.n base s) s :=
    ⟨hs, hM, fun x hx => h2 (q := fun x => x ∈ jwSlots K) ho hb hx, fun x hx => h2 (q := fun x => wordsVal s.mem base x K.M.n < Cv.p) hlo hlb hx, fun _ _ => rfl⟩
  refine WP.mono (opProg_ok hL.lay.lay hp I (op := .mul o o b) (fun x hx => by
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ho
    · exact h2 (q := fun x => x ∈ jwSlots K) ho hb hx) fun x hx => hx) fun t ⟨k, I'⟩ => ⟨⟨k.gpr, k.rd, k.wr⟩, fun x hx => ?_, ?_⟩
  · rw [show 48 = 8 * K.M.n by rw [hL.n6]] at hx
    exact k.mem x (hx _ (List.mem_cons_self ..)) (hx (K.M.tmp, 8 * K.M.n) (by simp))
  · have v := I'.val o (List.mem_cons_self ..)
    simp only [FOp.run, Fun.update_self] at v
    exact ⟨v, I'.lt o (List.mem_cons_self ..)⟩

omit hL hp hC in
/-- The inverse of `z`, from that of `z R⁻¹` by `R⁻²`. -/
theorem inv_arith {C : Curve} (hC : Law C) {R v ri : Nat} (hR : UnitMod C.p R) {z u : Fe C} (hz : z ≠ 0)
    (hu : u = (z * toM C.p R 1) ^ (C.p - 2)) (hri : toM C.p R ri = toM C.p R 1 * toM C.p R 1) (h : toM C.p R v = u * toM C.p R ri) :
    (Fin.ofNat C.p v : Fe C) * z = 1 := by
  have r0 : toM C.p R 1 ≠ 0 := fun e => by
    have h1 := mul_rinv hR
    have : Fin.ofNat C.p 1 = (1 : Fe C) := rfl
    unfold toM at e
    rw [this] at e
    refine hC.one_ne_zero ?_
    rw [← h1]
    generalize (Fin.ofNat C.p R : Fe C) = a at e ⊢
    generalize (rinv C.p R : Fe C) = b at e ⊢
    grind
  have hf := hC.fermat (hC.mul_ne_zero hz r0)
  rw [← hu] at hf
  rw [hri] at h
  have e : toM C.p R v = (u * toM C.p R 1) * toM C.p R 1 := by rw [h]; grind
  rw [toM_out hR e]
  generalize (toM C.p R 1 : Fe C) = r at hf ⊢
  grind

omit hL hp hC in
/-- What `tinv_ok` writes. -/
def iW (K : JacWinCfg) (IW : List (Nat × Nat)) : List (Nat × Nat) := [(2240, 1056), (3296, 240), (K.R.z, 48), (K.D.y, 48), (K.E.x, 48), (K.M.tmp, 48)] ++ IW

/-- The inverse of the last sum's `Z`, into the entry's slot. -/
theorem tinv_ok {inv : Prog isa} (hI : InvSpecJ K Cv base size inv IW) {s : State} (hs : Scr s base size) (hM : ModOkW K.M size Cv.p s.mem base)
    (h10 : s.gpr .r10 = base + BitVec.ofNat 64 3296) (hk : KOk base s.mem) {z : CoZ p} (hH : Holds 0 8 s stK (stX z))
    (hZ : z.Z ≠ 0) {ri : Nat} (hri : ri < Cv.p) (hri' : toM Cv.p (2 ^ (64 * K.M.n)) ri = toM Cv.p (2 ^ (64 * K.M.n)) 1 * toM Cv.p (2 ^ (64 * K.M.n)) 1)
    {rest : Prog isa} {Q : State → Prop}
    (hr : ∀ t, Fr base size (iW K IW) s t → KOk base t.mem → (∃ w : Fin p, Hd 0 8 t ⟨102, 0, 1⟩ w ∧ w * z.Z = 1) → WP isa rest.inline t Q) :
    WP isa (Code.seq (.block (tz SLOTS ++ carI ++ save Impl.Fe48.X86_64.P384.ST ++ ([.vop .vzeroupper] : List Instr) ++ pack K.M 0 K.R.z)) <|
      .seq inv <| .seq (.block (setConst K.M.n K.D.y ri)) <| .seq (fprogB K.M [.mul K.E.x K.E.x K.D.y]) <| .seq consts <|
      .seq (.block (limbs6 K.E.x 0)) rest).inline s Q := by
  have hJ := hL.lay
  have h6 := hL.n6
  have hz := hL.sz
  have hn := hs.nowrap
  have Rz : K.R.z ∈ jwSlots K := other_mem (by jw_mem)
  have Dy : K.D.y ∈ jwSlots K := other_mem (by jw_mem)
  have Ex : K.E.x ∈ jwSlots K := by rw [hJ.Tx]; exact jg_mem (by decide)
  have nED : K.E.x ≠ K.D.y := by rw [hJ.Tx]; exact (hJ.jg_ne (List.mem_append_right _ (by jw_mem)) (by decide)).symm
  have hap := hJ.lay.apart _ _ Ex Dy nED
  have et := hJ.lay.tmp _ Ex
  have lz := hJ.le Rz; have ld := hJ.le Dy; have le := hJ.le Ex
  have sz := hL.sl _ Rz; have sd := hL.sl _ Dy; have se := hL.sl _ Ex
  have mz := hJ.lay.mo _ Rz; have md := hJ.lay.mo _ Dy; have me := hJ.lay.mo _ Ex
  have ht := hL.tmp
  have hmv := hL.mo
  have hms := hM.sep
  rw [h6] at lz ld le mz md me hap et hms
  have hWm : ∀ w ∈ iW K IW, K.M.mo + 8 * K.M.n ≤ w.1 ∨ w.1 + w.2 ≤ K.M.mo := fun w hw => by
    rcases List.mem_append.1 hw with hw | hw
    · rw [h6]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega
    · exact hI.mo hJ hM w hw
  have hm {t : State} (F : Fr base size (iW K IW) s t) : ModOkW K.M size Cv.p t.mem base := hM.unch F.unch hWm hn
  simp only [Code.inline]
  apply WP.seq
  simp only [List.append_assoc]
  rw [WP.block_append_iff]
  have hH' : Holds 0 8 s (stK.drop 8) fun i => stX z (i + 8) := fun i hi => hH (i + 8) (by revert hi; simp [stK]; omega)
  refine WP.mono (lin_ok (by decide) (ctx_ok hs hz h10 hk) hH' tz_chk) fun a ⟨⟨_, ra⟩, ha⟩ => ?_
  have va := ra.vs (ctx_ok hs hz h10 hk).small
  have Fa := (Fr.refl (W := iW K IW) hs).vs va (by simp [iW])
  have Ua : Unch base [(2496, 800)] s.mem a.mem := by have := va.mem; rw [hs.rdi] at this; exact this
  rw [← List.append_assoc carI, WP.block_append_iff]
  refine WP.mono (ln_ok (ctx_ok Fa.scr hz (by rw [va.gpr]; exact h10) (hk.unch Ua (by simp))) Fa.scr.rdi (by decide) ha) fun b ⟨vb, hb⟩ => ?_
  have Fb := Fa.vs vb (by simp [iW])
  rw [WP.block_append_iff]
  refine WP.mono (vz_ok b) fun c ⟨cm, kc⟩ => ?_
  have Fc := Fb.regs kc (by simp) cm
  rw [← cm] at hb
  refine WP.mono (pack_ok (M := K.M) (m := p) Fc.scr hz h6 (hm Fc) ht (l := 0) (o := K.R.z) (by decide) (by omega) (by omega) (by omega) (hb 0 (by decide)).1)
    fun d ⟨d1, kd, Ud⟩ => ?_
  have Fd := Fc.next kd (by decide) Ud (by simp [iW])
  have hp0 : 0 < Cv.p := by decide +kernel
  obtain ⟨Z, hZe⟩ : ∃ Z : Fin Cv.p, Z = z.Z := ⟨z.Z, rfl⟩
  have dz : tmv Cv K.M.n base d K.R.z = Z * toM Cv.p (2 ^ (64 * K.M.n)) 1 := by
    have e : Fin.ofNat Cv.p (wordsVal d.mem base K.R.z K.M.n) = Z := by
      rw [h6, d1, hZe]
      exact (ofNat_mod _).trans ((hb 0 (by decide)).2.trans (one_term (fun i => stX z (i + 8)) 3))
    have h1 : Fin.ofNat Cv.p 1 = 1 := rfl
    unfold tmv toM
    rw [e, h1, Lean.Grind.Semiring.one_mul]
  apply WP.seq
  refine WP.mono (hI.ok d Fd.scr (hm Fd) (by rw [h6, d1]; exact Nat.mod_lt _ hp0)) fun e ⟨ke, Ue, le', ve⟩ => ?_
  rw [h6] at ke
  have Fe := Fd.next ke (by decide) Ue fun w hw => ⟨w, List.mem_append_right _ hw, Nat.le_refl _, Nat.le_refl _⟩
  apply WP.seq
  refine WP.mono (setConst_ok Fe.scr (hJ.le Dy) (Nat.lt_trans hri (by rw [h6]; decide +kernel))) fun f ⟨f1, kf, Of⟩ => ?_
  have Ff := Fe.next kf (by decide) Of.unch (by rw [h6]; simp [iW])
  have fe : wordsVal f.mem base K.E.x K.M.n = wordsVal e.mem base K.E.x K.M.n := Of.wordsVal (by rw [h6]; exact hap) (by rw [h6]; omega)
  apply WP.seq
  rw [fprogB_single]
  refine WP.mono (sMul_ok hL hp Ff.scr (hm Ff) Ex Dy (by rw [fe]; exact le') (by rw [f1]; exact hri)) fun g ⟨kg, Ug, vg, _⟩ => ?_
  rw [h6] at kg
  have Fg := Ff.next kg (by decide) Ug (by simp [iW])
  apply WP.seq
  simp only [consts, Code.inline]
  refine WP.mono (setConst_ok Fg.scr (n := kwords.length) (o := KB) (x := knum) (by rw [← kwLit_eq]; exact hz) (by rw [← kwLit_eq]; decide +kernel))
    fun i ⟨i1, ki, Oi⟩ => ?_
  have hi : KOk base i.mem := kok_of (by rw [← kwLit_eq] at i1; exact i1)
  have Ui : Unch base [(3296, 240)] g.mem i.mem := by have := Oi.unch; rw [← kwLit_eq] at this; exact this
  have Fi := Fg.next ki (by decide) Ui (by simp [iW])
  apply WP.seq
  refine WP.mono (limbs6_ok Fi.scr hz (a := K.E.x) (by omega) (by omega)) fun t ⟨Ft, ht⟩ => ?_
  rw [Ui.wordsVal (by simp; omega) (by omega)] at ht
  refine hr t (Fi.next Ft.keep ⟨fun _ h => h, by decide⟩ Ft.unch (by simp [iW])) (hi.unch Ft.unch (by simp)) ⟨_, ht, ?_⟩
  rw [dz] at ve
  rw [tmv_congr fe] at vg
  have e1 : tmv Cv K.M.n base f K.D.y = toM Cv.p (2 ^ (64 * K.M.n)) ri := by unfold tmv; rw [f1]
  rw [e1] at vg
  have := inv_arith hC hp (by rw [hZe]; exact hZ) ve hri' vg
  rw [h6, hZe] at this
  exact this

include hV

/-- The table of `P`, `3 P`, …, in affine coordinates and not in Montgomery's form. -/
theorem vtab_ok (hO : PrimeOrder Cv) (hM3 : AM3 Cv) {P : Point Cv} (hP : onCurve Cv P = true) (hP0 : P ≠ .infinity) {inv : Prog isa}
    (hI : InvSpecJ K Cv base size inv IW) {n : Nat} (h1 : 1 ≤ n) (hn15 : n ≤ 15) {ri : Nat} (hri : ri < Cv.p)
    (hri' : toM Cv.p (2 ^ (64 * K.M.n)) ri = toM Cv.p (2 ^ (64 * K.M.n)) 1 * toM Cv.p (2 ^ (64 * K.M.n)) 1) {s : State} (hs : Scr s base size)
    (hM : ModOkW K.M size Cv.p s.mem base) (hF : JacWinPt K Cv base s P) :
    WP isa (vtab K n inv ri).inline s fun t => Scr t base size ∧ ModOkW K.M size Cv.p t.mem base ∧ KeepRegs (powClob 6) s t ∧
      Unch base (jwW K ++ V) s.mem t.mem ∧ KOk base t.mem ∧ ∀ m, 1 ≤ m → m ≤ n + 1 → EntA K base P t.mem m := by
  have hJ := hL.lay
  have h6 := hL.n6
  have hz := hL.sz
  have hn := hs.nowrap
  have hB := hL.bpl
  have Rx : K.R.x ∈ jwOther K := by jw_mem
  have Ry : K.R.y ∈ jwOther K := by jw_mem
  have Rz : K.R.z ∈ jwOther K := by jw_mem
  have Dx : K.D.x ∈ jwOther K := by jw_mem
  have Dy : K.D.y ∈ jwOther K := by jw_mem
  unfold vtab
  refine xyP_ok hL hp hs hM hF fun c sc Mc kc Uc lx ly J => ?_
  generalize hx : (Fin.ofNat p (wordsVal c.mem base K.R.x 6)) = x at J
  generalize hy : (Fin.ofNat p (wordsVal c.mem base (K.R.x + 48) 6)) = y at J
  have hcz := cz_ok hC hO hM3 (by decide +kernel) hP hP0 J
  simp only [consts, Code.inline]
  apply WP.seq
  refine WP.mono (setConst_ok sc (n := kwords.length) (o := KB) (x := knum) (by rw [← kwLit_eq]; exact hz) (by rw [← kwLit_eq]; decide +kernel))
    fun d ⟨d1, kd, Od⟩ => ?_
  have hkd : KOk base d.mem := kok_of (by rw [← kwLit_eq] at d1; exact d1)
  have Ud : Unch base [(3296, 240)] c.mem d.mem := by have := Od.unch; rw [← kwLit_eq] at this; exact this
  have F0 : Fr base size (aW K IW) c c := Fr.refl sc
  have Fd := F0.next kd (by decide) Ud (aW_l (by simp))
  have hWm := aW_mo hL hI Mc
  have hm {t : State} (F : Fr base size (aW K IW) c t) : ModOkW K.M size Cv.p t.mem base := Mc.unch F.unch hWm hn
  have hR {t : State} (F : Fr base size (aW K IW) c t) : wordsVal t.mem base K.R.x 6 = wordsVal c.mem base K.R.x 6 ∧
      wordsVal t.mem base (K.R.x + 48) 6 = wordsVal c.mem base (K.R.x + 48) 6 := by
    have l1 := hJ.le (other_mem Rx); have l2 := hJ.le (other_mem Ry)
    rw [h6] at l1 l2; rw [hL.ry] at l2
    have r := fun w hw => aW_r hL hI w hw
    rw [h6, hL.ry] at r
    exact ⟨F.unch.wordsVal (fun w hw => r w hw _ (by simp)) (by omega), F.unch.wordsVal (fun w hw => r w hw _ (by simp)) (by omega)⟩
  have ry := hL.ry
  have l1 := hJ.le (other_mem Rx); have l2 := hJ.le (other_mem Ry)
  have s1 := hL.sl _ (other_mem Rx); have s2 := hL.sl _ (other_mem Ry)
  rw [h6] at l1 l2
  apply WP.seq
  simp only [List.append_assoc]
  refine WP.mono (ent1_ok Fd.scr hz hkd (a := K.R.x) (by omega) (by omega)) fun e ⟨Fe, e10, _, He⟩ => ?_
  rw [(hR Fd).1, (hR Fd).2, hx, hy] at He
  have Fe' := Fd.next Fe.keep ⟨fun _ h => h, by decide⟩ Fe.unch (aW_l (by simp))
  have hke := hkd.unch Fe.unch (by simp)
  apply WP.seq
  refine WP.mono (tfwd_ok hB.toTPl h1 hn15 Fe.scr hke e10 He) fun f If => ?_
  have tv := hB.v
  have Ff := Fe'.next If.fr.keep ⟨fun _ h => h, by decide⟩ If.fr.unch (aW_l (by simp [fW]))
  have hkf := hke.unch If.fr.unch (by simp [fW]; omega)
  refine tinv_ok hL hp hC hI Ff.scr (hm Ff) If.ptr hkf If.st (hcz n hn15).z hri hri' (rest := .seq (tback K n) (.block (Impl.Weierstrass.X86_64.copy 12 (K.ent 1 0) K.R.x)))
    fun g Fg hkg hw => ?_
  have rt := hJ.tbl _ (List.mem_append_right _ Rx)
  have rt' := hJ.tbl _ (List.mem_append_right _ Ry)
  have zt := hJ.tbl _ (List.mem_append_right _ Rz)
  have dt := hB.dt; have tt := hB.tt; have dy := hB.dy
  have eT : K.E.x = K.tbl + 3840 := by rw [hJ.Tx]; unfold jg; rw [h6]
  have gl := hJ.grid_le
  rw [h6] at rt rt' zt gl
  have hSg : Sums K base g.mem (cz x y) n := If.sums.unch Fg.unch (fun w hw => by
    rcases List.mem_append.1 hw with hw | hw
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega
    · have := hV.it w hw; omega) (by omega)
  have Fg' := Ff.next Fg.keep ⟨fun _ h => h, by decide⟩ Fg.unch fun w hw => by
    rcases List.mem_append.1 hw with hw | hw
    · exact aW_l (W := [(2240, 1056), (3296, 240), (K.R.z, 48), (K.D.y, 48), (K.E.x, 48), (K.M.tmp, 48)]) (by simp; omega) w hw
    · exact ⟨w, List.mem_append_right _ hw, Nat.le_refl _, Nat.le_refl _⟩
  simp only [Code.inline]
  apply WP.seq
  refine WP.mono (tback_ok hB h1 hn15 Fg'.scr hkg (hm Fg') hC hcz hw hSg) fun h ⟨Fh, eh⟩ => ?_
  have Fh' := Fg'.next Fh.keep ⟨fun _ h => h, by decide⟩ Fh.unch (aW_l (by simp [bW]))
  have hkh := hkg.unch Fh.unch (by have := hB.dv; have := hB.tv; simp [bW]; omega)
  -- the first entry
  have ce : Impl.Weierstrass.X86_64.copy 12 (K.ent 1 0) K.R.x = Impl.Weierstrass.X86_64.copy 6 K.tbl K.R.x ++ Impl.Weierstrass.X86_64.copy 6 (K.tbl + 48) (K.R.x + 48) := by
    have : K.ent 1 0 = K.tbl := by rw [ent_eq]; unfold jg; omega
    rw [this]; rfl
  rw [ce, WP.block_append_iff]
  refine WP.mono (copy_ok 6 Fh'.scr (o := K.tbl) (a := K.R.x) (by omega) (by omega) (by omega)) fun i ⟨i1, ki, Oi⟩ => ?_
  have Fi := Fh'.next ki (by decide) Oi.unch (aW_l (by simp))
  refine WP.mono (copy_ok 6 Fi.scr (o := K.tbl + 48) (a := K.R.x + 48) (by omega) (by omega) (by omega)) fun t ⟨t1, kt, Ot⟩ => ?_
  have Ft := Fi.next kt (by decide) Ot.unch (aW_l (by simp))
  have Uht := Oi.unch.trans Ot.unch
  rw [(hR Fh').1, ← (hR F0).1] at i1
  rw [(hR Fi).2] at t1
  have t0 : wordsVal t.mem base K.tbl 6 = wordsVal c.mem base K.R.x 6 := by
    rw [← i1]; exact Ot.wordsVal (by omega) (by omega)
  refine ⟨Ft.scr, hm Ft, kc.trans Ft.keep, (Uc.trans Ft.unch).cover fun w hw => ?_, hkh.unch Uht (by simp; omega), fun m h1 hm => ?_⟩
  · rcases List.mem_append.1 hw with hw | hw
    · exact ⟨w, List.mem_append_left _ hw, Nat.le_refl _, Nat.le_refl _⟩
    · rcases List.mem_append.1 hw with hw | hw
      · have m1 := mem_jwW_ws (other_ws Rz)
        have m2 := mem_jwW_ws (DE_ws hJ).2.2.2
        have m3 := mem_jwW_tmp (K := K)
        rw [h6] at m1 m2 m3
        refine ⟨w, ?_, Nat.le_refl _, Nat.le_refl _⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
        · exact List.mem_append_right _ hV.v
        · exact List.mem_append_right _ hV.t
        · exact List.mem_append_right _ hV.d
        · exact List.mem_append_left _ m3
        · exact List.mem_append_left _ m1
        · exact List.mem_append_left _ m2
      · exact ⟨w, List.mem_append_right _ (hV.i w hw), Nat.le_refl _, Nat.le_refl _⟩
  · by_cases h2 : m = 1
    · subst h2
      unfold EntA
      rw [show K.tbl + 240 * (1 - 1) = K.tbl by omega, t0, t1, hx, hy, show 2 * 1 - 1 = 1 from rfl, mul_one_pt]
      exact ⟨lx, ly, J⟩
    · exact (eh m (by omega) hm).congr (Uht.wordsVal (by simp; omega) (by omega)) (Uht.wordsVal (by simp; omega) (by omega))

end

end VG.Proof.Fe48.X86_64.P384

namespace VG.Proof.Fe48.X86_64.P384

open VG VG.X86_64
open Spec.Weierstrass VG.Proof.Weierstrass VG.Proof.Weierstrass.X86_64 VG.Impl.Weierstrass.X86_64 VG.Impl.Weierstrass
open VG.Proof.P256.X86_64.Ifma (Ctx)
open VG.Impl.Fe48.X86_64.P384
open VG.Impl.Mont.X86_64 (sc)
open VG.Spec.P384 (p)
open VG.Proof.Mont VG.Proof.Mont.X86_64

attribute [local irreducible] VG.Spec.P384.p

/-! ## The first entry -/

open VG.Proof.P256.X86_64.Ifma (envOf ofI ofI_natCast)
open VG.Proof.X25519.X86_64 (Keeps)

def set1O : List Out := [
  ⟨110, 2, [⟨4, 1, true⟩]⟩, ⟨110, 3, [⟨7, 1, false⟩]⟩, ⟨118, 0, [⟨0, 6, false⟩, ⟨7, 6, true⟩]⟩, ⟨118, 1, [⟨5, 2, false⟩]⟩,
  ⟨118, 2, [⟨0, 1, false⟩]⟩, ⟨118, 3, [⟨5, 2, false⟩, ⟨7, 1, false⟩]⟩]
theorem set1_chk : linChk par 8 (one4 ++ fstK) set1O (set1 SLOTS) = some () := by decide +kernel

theorem first_ok {K : JacWinCfg} {base : Addr} {size : Nat} {V : List (Nat × Nat)} {P : Point Cv} {k : Nat} {s₀ s : State}
    (hL : VLay K size) (hV : (2240, 1296) ∈ V) (hkJ : k ≤ 2 * 32 ^ (K.J - 1)) (h : VFr K base size V P k s₀ s) :
    WP isa (first K).inline s (VInv K base size V P k s₀ (K.J - 1)) := by
  have hJ := hL.lay
  have hJ4 := hJ.J
  have hz := hL.sz
  have hn := h.scr.nowrap
  have e0 : (first K).inline = .seq (.block ((ptr ++ (zeroE ++ (entry K.tbl ++
      [.mov32 .rax (.imm 1), .store (sc (la SE 3 0)) .rax]))) ++ (List.range 8).map fun i => lds SLOTS i SE i))
    (.seq (.block (carI ++ sqrI)) (.block (set1 SLOTS ++ ([.alu32 .xor .rax (.reg .rax), .store (sc (la SE 3 0)) .rax] ++
      [.mov32 .rbx (.imm (BitVec.ofNat 32 (K.J - 1)))])))) := by
    simp only [first, Code.inline, List.append_assoc]; rfl
  rw [e0]
  apply WP.seq
  have hj0 : jg K 0 = K.tbl := by unfold jg; omega
  have gl := hJ.grid_le
  rw [hL.n6] at gl
  have tv := hL.tv
  rw [WP.block_append_iff]
  refine WP.mono (ent1_ok h.scr hz h.kok (a := K.tbl) (by omega) (by omega)) fun e ⟨Fe, e10, e3', He⟩ => ?_
  obtain ⟨l0, l1, I⟩ := h.tbl 1 (by decide) (by decide)
  have t0 : entS K 1 0 = K.tbl := hj0
  have t1 : entS K 1 1 = K.tbl + 48 := by unfold entS jg; rw [hL.n6]
  rw [t0, t1, show 2 * 1 - 1 = 1 from rfl, mul_one_pt] at I
  generalize (Fin.ofNat p (wordsVal s.mem base K.tbl 6)) = x at He I
  generalize (Fin.ofNat p (wordsVal s.mem base (K.tbl + 48) 6)) = y at He I
  replace Fe := h.next hL hV Fe.unch Fe.keep (by simp)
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
      simp only [outX, set1O, fstO, evF, List.getD_cons_zero, List.getD_cons_succ, accX, xyX, Bool.cond_true, Bool.cond_false, Nat.reduceLT,
        ite_true, ite_false, Nat.reduceSub, Nat.reduceAdd, fin1, fin2, fin6] <;> grind -lia
  exact ⟨Ft, ⟨x, y, Et⟩, tb, by rw [kt.1 _ (by decide), ku.gpr _ (by decide), vi.gpr, vg.gpr]; exact f10, x, y, 1, Ht, fun hv => by rw [(OddWin.oe_top hv.1 (by omega) hkJ).2, mul_one_pt]; exact I⟩

/-! ## The result -/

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

/-- What `outR` writes. -/
def oW (K : JacWinCfg) : List (Nat × Nat) := [(K.R.x, 48), (K.R.y, 48), (K.R.z, 48), (K.D.y, 48), (K.M.tmp, 48), (2240, 1056)]

/-- The accumulator out of the vectors: `R = (4 X, 8 Y, 2 Z)`. -/
theorem outR_core {K : JacWinCfg} {base : Addr} {size : Nat} (hL : VLay K size) (hp : UnitMod Cv.p (2 ^ (64 * K.M.n))) {s : State} (hs : Scr s base size)
    (hM : ModOkW K.M size Cv.p s.mem base) (hk : KOk base s.mem) (h10 : s.gpr .r10 = base + BitVec.ofNat 64 3296) {X Y Z : Fin p}
    (hX : Holds 0 8 s accT fun i => accX X Y Z (i + 4)) :
    WP isa (outR K (2 * (2 ^ (64 * K.M.n) * 2 ^ (64 * K.M.n)) % Cv.p)).inline s fun t => Fr base size (oW K) s t ∧ ModOkW K.M size Cv.p t.mem base ∧
      (∀ x ∈ [K.R.x, K.R.y, K.R.z], wordsVal t.mem base x K.M.n < Cv.p) ∧ tmv Cv K.M.n base t K.R.x = (4 * X : Fin p) ∧ tmv Cv K.M.n base t K.R.y = (8 * Y : Fin p) ∧
      tmv Cv K.M.n base t K.R.z = (2 * Z : Fin p) := by
  have hJ := hL.lay
  have hz := hL.sz
  have hn := hs.nowrap
  have e0 : (outR K (2 * (2 ^ (64 * K.M.n) * 2 ^ (64 * K.M.n)) % Cv.p)).inline = .seq (.block (out1 SLOTS ++ (carI ++ save Impl.Fe48.X86_64.P384.ST) ++ ([.vop .vzeroupper] ++ (pack K.M 0 K.R.x ++ (pack K.M 1 K.R.y ++
      (pack K.M 2 K.R.z ++ setConst K.M.n K.D.y (2 * (2 ^ (64 * K.M.n) * 2 ^ (64 * K.M.n)) % Cv.p)))))))
      (fprogB K.M [.mul K.R.x K.R.x K.D.y, .mul K.R.y K.R.y K.D.y, .mul K.R.z K.R.z K.D.y]).inline := by
    simp only [outR, Code.inline, List.append_assoc]
  have h6 := hL.n6
  have Rx : K.R.x ∈ jwOther K := by jw_mem
  have Ry : K.R.y ∈ jwOther K := by jw_mem
  have Rz : K.R.z ∈ jwOther K := by jw_mem
  have Dy : K.D.y ∈ jwOther K := by jw_mem
  have mo {x : Nat} (hx : x ∈ jwSlots K) := hJ.lay.mo x hx
  have hne := fun i j hi hj h => hJ.oth_ne (K := K) (i := i) (j := j) hi hj h
  have nxy : K.R.x ≠ K.R.y := hne 0 1 (by decide) (by decide) (by decide)
  have nxz : K.R.x ≠ K.R.z := hne 0 2 (by decide) (by decide) (by decide)
  have nyz : K.R.y ≠ K.R.z := hne 1 2 (by decide) (by decide) (by decide)
  have nxd : K.R.x ≠ K.D.y := hne 0 4 (by decide) (by decide) (by decide)
  have nyd : K.R.y ≠ K.D.y := hne 1 4 (by decide) (by decide) (by decide)
  have nzd : K.R.z ≠ K.D.y := hne 2 4 (by decide) (by decide) (by decide)
  have ap {x y : Nat} (hx : x ∈ jwOther K) (hy : y ∈ jwOther K) (h : x ≠ y) := hJ.lay.apart x y (other_mem hx) (other_mem hy) h
  have wm : ∀ w ∈ oW K, K.M.mo + 8 * K.M.n ≤ w.1 ∨ w.1 + w.2 ≤ K.M.mo := fun w hw => by
    have f {x : Nat} (hx : x ∈ jwOther K) : K.M.mo + 8 * K.M.n ≤ x ∨ x + 48 ≤ K.M.mo := by
      have := mo (other_mem hx); rw [h6] at this ⊢; omega
    simp only [oW, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    · exact f Rx
    · exact f Ry
    · exact f Rz
    · exact f Dy
    · have := hM.sep; rw [h6] at this ⊢; exact this
    · have := hL.mo; rw [h6]; dsimp only; omega
  have hm {t : State} (F : Fr base size (oW K) s t) : ModOkW K.M size Cv.p t.mem base := hM.unch F.unch wm hn
  have w1 {x : Nat} (hx : x ∈ [K.R.x, K.R.y, K.R.z, K.D.y]) : ∀ w ∈ [(x, 48), (K.M.tmp, 48)], ∃ w' ∈ oW K, w'.1 ≤ w.1 ∧ w.1 + w.2 ≤ w'.1 + w'.2 := by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw hx
    refine ⟨w, ?_, Nat.le_refl _, Nat.le_refl _⟩
    rcases hw with rfl | rfl
    · rcases hx with rfl | rfl | rfl | rfl <;> simp [oW]
    · simp [oW]
  rw [e0]
  apply WP.seq
  rw [WP.block_append_iff]
  refine WP.mono (out_ok (ctx_ok hs hz h10 hk) hs.rdi hX) fun a ⟨va, ab, ax, ay, az⟩ => ?_
  have Fa := (Fr.refl (W := oW K) hs).vs va (by simp [oW])
  rw [WP.block_append_iff]
  refine WP.mono (vz_ok a) fun b ⟨bm, kb⟩ => ?_
  have Fb := Fa.regs kb (by simp) bm
  rw [← bm] at ab ax ay az
  have pk {t : State} (Ft : Fr base size (oW K) s t) {x : Nat} (hx : x ∈ jwOther K) {l : Nat} (hl : l < 4) (hb : ln base t.mem l < 2 * p) :=
    pack_ok (M := K.M) (m := p) Ft.scr hz h6 (hm Ft) hL.tmp hl (o := x) (by have := hJ.le (other_mem hx); rw [h6] at this; exact this)
      (hL.sl _ (other_mem hx)) (by have := mo (other_mem hx); rw [h6] at this; exact this.symm) hb
  have hsl {x : Nat} (hx : x ∈ jwOther K) : ∀ w ∈ [(x, 48), (K.M.tmp, 48)], w.1 + w.2 ≤ 2240 ∨ 3536 ≤ w.1 := by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact hL.sl _ (other_mem hx)
    · exact hL.tmp
  have kp {x y : Nat} (hx : x ∈ jwOther K) (hy : y ∈ jwOther K) (hxy : x ≠ y) {m m' : Mem} (hU : Unch base [(x, 48), (K.M.tmp, 48)] m m') :
      wordsVal m' base y K.M.n = wordsVal m base y K.M.n := hU.wordsVal (fun w hw => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · have := ap hy hx hxy.symm; rw [h6] at this ⊢; exact this
    · have := hJ.lay.tmp y (other_mem hy); rw [h6] at this ⊢; exact this) (by have := hJ.le (other_mem hy); omega)
  have kc : (∀ r ∈ [Reg.rax, .rcx, .rdx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14], r ∈ powClob 6) ∧
    .rdi ∉ [Reg.rax, .rcx, .rdx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14] := by decide
  rw [WP.block_append_iff]
  refine WP.mono (pk Fb Rx (by decide) (ab 0 (by decide))) fun c ⟨c1, kc', Uc⟩ => ?_
  have Fc := Fb.next kc' kc Uc (w1 (by simp))
  rw [WP.block_append_iff]
  refine WP.mono (pk Fc Ry (l := 1) (by decide) (by rw [ln_eq Uc (hsl Rx) (by decide)]; exact ab 1 (by decide))) fun d ⟨d1, kd, Ud⟩ => ?_
  have Fd := Fc.next kd kc Ud (w1 (by simp))
  rw [WP.block_append_iff]
  refine WP.mono (pk Fd Rz (l := 2) (by decide) (by rw [ln_eq Ud (hsl Ry) (by decide), ln_eq Uc (hsl Rx) (by decide)]; exact ab 2 (by decide))) fun e ⟨e1, ke, Ue⟩ => ?_
  have Fe := Fd.next ke kc Ue (w1 (by simp))
  rw [ln_eq Uc (hsl Rx) (by decide)] at d1
  rw [ln_eq Ud (hsl Ry) (by decide), ln_eq Uc (hsl Rx) (by decide)] at e1
  rw [← h6] at c1 d1 e1
  have hp0 : 0 < Cv.p := by decide +kernel
  have h2lt : 2 * (2 ^ (64 * K.M.n) * 2 ^ (64 * K.M.n)) % Cv.p < Cv.p := Nat.mod_lt _ hp0
  refine WP.mono (setConst_ok Fe.scr (hJ.le (other_mem Dy)) (Nat.lt_trans h2lt (by rw [h6]; decide +kernel))) fun f ⟨f1, kf, Of⟩ => ?_
  have kOf {x : Nat} (hx : x ∈ jwOther K) (hne : x ≠ K.D.y) : wordsVal f.mem base x K.M.n = wordsVal e.mem base x K.M.n :=
    Of.wordsVal (ap hx Dy hne) (by have := hJ.le (other_mem hx); omega)
  have fx : wordsVal f.mem base K.R.x K.M.n = ln base b.mem 0 % p := by
    rw [kOf Rx nxd, kp Rz Rx nxz.symm Ue, kp Ry Rx nxy.symm Ud]; exact c1
  have fy : wordsVal f.mem base K.R.y K.M.n = ln base b.mem 1 % p := by
    rw [kOf Ry nyd, kp Rz Ry nyz.symm Ue]; exact d1
  have fz : wordsVal f.mem base K.R.z K.M.n = ln base b.mem 2 % p := by
    rw [kOf Rz nzd]; exact e1
  have Ff := Fe.next kf (by decide) Of.unch (fun w hw => by
    rw [h6] at hw; exact w1 (x := K.D.y) (by simp) w (List.mem_cons.2 (Or.inl (List.mem_singleton.1 hw))))
  have pl (n : Nat) : n % p < Cv.p := Nat.mod_lt _ hp0
  have val {x n : Nat} {t : State} (hx : wordsVal t.mem base x K.M.n = n % p) (hy : wordsVal t.mem base K.D.y K.M.n = 2 * (2 ^ (64 * K.M.n) * 2 ^ (64 * K.M.n)) % Cv.p) :
      tmv Cv K.M.n base t x * tmv Cv K.M.n base t K.D.y = (2 * Fin.ofNat p n : Fin p) := by
    unfold tmv
    rw [hx, hy, toM_in hp]
    exact congrArg (fun z : Fin p => 2 * z) (ofNat_mod n)
  have mc : (∀ r ∈ Mont.X86_64.clob K.M.n, r ∈ powClob 6) ∧ .rdi ∉ Mont.X86_64.clob K.M.n := by rw [h6]; decide
  rw [fprogB_cons_iff]
  refine WP.mono (sMul_ok hL hp Ff.scr (hm Ff) (other_mem Rx) (other_mem Dy) (by rw [fx]; exact pl _) (by rw [f1]; exact h2lt)) fun g ⟨kg, Ug, vg, lg⟩ => ?_
  have Fg := Ff.next kg mc Ug (w1 (by simp))
  rw [fprogB_cons_iff]
  refine WP.mono (sMul_ok hL hp Fg.scr (hm Fg) (other_mem Ry) (other_mem Dy) (by rw [kp Rx Ry nxy Ug, fy]; exact pl _)
    (by rw [kp Rx Dy nxd Ug, f1]; exact h2lt)) fun i ⟨ki, Ui, vi, li⟩ => ?_
  have Fi := Fg.next ki mc Ui (w1 (by simp))
  rw [fprogB_single]
  refine WP.mono (sMul_ok hL hp Fi.scr (hm Fi) (other_mem Rz) (other_mem Dy) (by rw [kp Ry Rz nyz Ui, kp Rx Rz nxz Ug, fz]; exact pl _)
    (by rw [kp Ry Dy nyd Ui, kp Rx Dy nxd Ug, f1]; exact h2lt)) fun t ⟨kt, Ut, vt, lt⟩ => ?_
  have Ft := Fi.next kt mc Ut (w1 (by simp))
  have ex : tmv Cv K.M.n base t K.R.x = (2 * Fin.ofNat p (ln base b.mem 0) : Fin p) :=
    (tmv_congr ((kp Rz Rx nxz.symm Ut).trans (kp Ry Rx nxy.symm Ui))).trans (vg.trans (val fx f1))
  have ey : tmv Cv K.M.n base t K.R.y = (2 * Fin.ofNat p (ln base b.mem 1) : Fin p) :=
    (tmv_congr (kp Rz Ry nyz.symm Ut)).trans (vi.trans (val ((kp Rx Ry nxy Ug).trans fy) ((kp Rx Dy nxd Ug).trans f1)))
  have ez : tmv Cv K.M.n base t K.R.z = (2 * Fin.ofNat p (ln base b.mem 2) : Fin p) :=
    vt.trans (val ((kp Ry Rz nyz Ui).trans ((kp Rx Rz nxz Ug).trans fz)) ((kp Ry Dy nyd Ui).trans ((kp Rx Dy nxd Ug).trans f1)))
  refine ⟨Ft, hm Ft, fun x hx => ?_, ex.trans (by rw [ax]; grind -lia), ey.trans (by rw [ay]; grind -lia), ez.trans (by rw [az])⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · rw [kp Rz Rx nxz.symm Ut, kp Ry Rx nxy.symm Ui]; exact lg
  · rw [kp Rz Ry nyz.symm Ut]; exact li
  · exact lt

theorem outR_ok {K : JacWinCfg} {base : Addr} {size : Nat} {V : List (Nat × Nat)} {P : Point Cv} {k : Nat} {s₀ s : State}
    (hL : VLay K size) (hV : (2240, 1296) ∈ V) (hp : UnitMod Cv.p (2 ^ (64 * K.M.n))) (hC : Law Cv) (h2 : (2 : Fe Cv) ≠ 0)
    (h : VInv K base size V P k s₀ 0 s) :
    WP isa (outR K (2 * (2 ^ (64 * K.M.n) * 2 ^ (64 * K.M.n)) % Cv.p)).inline s fun t => Scr t base size ∧ ModOkW K.M size Cv.p t.mem base ∧ KeepRegs (powClob 6) s₀ t ∧
      Unch base (jwW K ++ V) s₀.mem t.mem ∧ wordsVal t.mem base K.zero K.M.n = 0 ∧ (∀ x ∈ [K.R.x, K.R.y, K.R.z], wordsVal t.mem base x K.M.n < Cv.p) ∧
      (KIn k → InvJ Cv (tmv Cv K.M.n base t K.R.x) (tmv Cv K.M.n base t K.R.y) (tmv Cv K.M.n base t K.R.z) (mul k P)) := by
  obtain ⟨X, Y, Z, hX, hQ⟩ := h.acc
  have hJ := hL.lay
  have h6 := hL.n6
  refine WP.mono (outR_core hL hp h.fr.scr h.fr.mod h.fr.kok h.ptr (holds_le hX (by decide) fun _ _ => rfl)) fun t ⟨F, M, l, ex, ey, ez⟩ => ?_
  have Ft := h.fr.toVPr.next hL hV F.unch F.keep fun w hw => by
    have e : 48 = 8 * K.M.n := by rw [h6]
    simp only [oW, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact Or.inr (by decide) | exact e ▸ Or.inl tmp_loopW | exact e ▸ Or.inl (other_loopW (by jw_mem))
  refine ⟨F.scr, M, Ft.keep, Ft.unch, Ft.fix.zero, l, fun hv => ?_⟩
  have := InvJ2 hC h2 (hQ hv)
  rw [OddWin.oS_zero hv.1 (by have := hJ.J; omega)] at this
  rw [ex, ey, ez]
  exact this

/-! ## The method -/

/-- `[k]P` into `R`, in projective coordinates, for an odd `k` between `2 n` and `3 n`. -/
theorem vwindow_ok {K : JacWinCfg} {size : Nat} {V IW : List (Nat × Nat)} (hL : VLay K size) (hV : VW K V IW) (hp : UnitMod Cv.p (2 ^ (64 * K.M.n)))
    (hC : Law Cv) (hM3 : AM3 Cv) (hO : PrimeOrder Cv)
    (h2 : (2 : Fe Cv) ≠ 0) (hpn : Cv.p < 2 ^ (64 * K.M.n)) (hone_lt : K.one < Cv.p) (hone : toM Cv.p (2 ^ (64 * K.M.n)) K.one = 1)
    {inv : Prog isa} {ri : Nat} (hri : ri < Cv.p) (hri' : toM Cv.p (2 ^ (64 * K.M.n)) ri = toM Cv.p (2 ^ (64 * K.M.n)) 1 * toM Cv.p (2 ^ (64 * K.M.n)) 1)
    {P : Point Cv} (hP : onCurve Cv P = true) {k : Nat} (hkJ : k ≤ 2 * 32 ^ (K.J - 1)) {base : Addr} (hI : InvSpecJ K Cv base size inv IW) {s : State}
    (hs : Scr s base size) (hM : ModOkW K.M size Cv.p s.mem base) (hF : JacWinFixedO K Cv base s P k) :
    WP isa (vwindow K inv (2 * (2 ^ (64 * K.M.n) * 2 ^ (64 * K.M.n)) % Cv.p) ri).inline s fun s' => KeepRegs (powClob K.M.n) s s' ∧
      Unch base (jwW K ++ V) s.mem s'.mem ∧ ModOkW K.M size Cv.p s'.mem base ∧
      (∀ x ∈ [K.R.x, K.R.y, K.R.z], wordsVal s'.mem base x K.M.n < Cv.p) ∧
      (KIn k → Rep Cv (tmv Cv K.M.n base s' K.R.x) (tmv Cv K.M.n base s' K.R.y) (tmv Cv K.M.n base s' K.R.z) (mul k P)) := by
  have hJ := hL.lay
  have h6 := hL.n6
  have hn := hs.nowrap
  have hJ4 := hJ.J
  have hP0 := hF.ne_infinity hC
  rw [vwindow]
  simp only [Code.inline]
  refine WP.seq (WP.mono (vtab_ok hL hV hp hC hO hM3 hP hP0 hI (n := 15) (by decide) (by decide) hri hri' hs hM hF.toJacWinPt)
    fun b ⟨sb, Mb, kb, Ub, kkb, Tb⟩ => ?_)
  have Fb : JacWinFixedO K Cv base b P k := fixedO_unch hJ hF Ub hn (fun x hx w hw => by
      rcases List.mem_append.1 hw with h | h
      · exact hJ.ro_w hx w h
      · rw [h6]; exact hV.ro x hx w h)
    (fun w hw => by
      rcases List.mem_append.1 hw with h | h
      · exact hJ.bits_w w h
      · exact hV.bits w h)
  have pr : VFr K base size V P k s b := ⟨⟨sb, Mb, Fb, fun i h1 h16 => by
    have e0 : entS K i 0 = K.tbl + 240 * (i - 1) := by unfold entS jg; rw [h6]; omega
    have e1 : entS K i 1 = K.tbl + 240 * (i - 1) + 48 := by unfold entS jg; rw [h6]; omega
    rw [e0, e1]; exact Tb i h1 h16, kb, Ub⟩, kkb⟩
  refine WP.seq (WP.mono (first_ok hL hV.v hkJ pr) fun c hc => ?_)
  refine WP.seq (WP.mono (countLoop_ok (Q := fun t => VInv K base size V P k s 0 t)
    (Inv := fun j t => VInv K base size V P k s j t) (n := K.J - 1)
    (fun j t h1 hj hi => vstep_ok hL hV.v hC hM3 hO h2 hP hP0 (Nat.lt_trans hone_lt hpn) h1 (by omega) hi) (fun _ h => h) (by omega) hc) fun d hd => ?_)
  refine WP.seq (WP.mono (outR_ok hL hV.v hp hC h2 hd) fun e ⟨se, Me, ke, Ue, ez, el, eI⟩ => ?_)
  refine WP.mono (joutO_ok hJ hp hC hpn hone_lt hone (JFrame.refl se Me) ez el) fun t ⟨Ft, tl, tR⟩ => ?_
  refine ⟨by rw [h6]; have := Ft.keep; rw [h6] at this; exact ke.trans this, (Ue.trans Ft.unch).mono fun w hw => ?_, Ft.mod, tl, fun hk => tR _ (eI hk)⟩
  simp only [List.mem_append] at hw ⊢
  rcases hw with h | h
  · exact h
  · exact Or.inl h

end VG.Proof.Fe48.X86_64.P384
