module

public import VerifiedGarbage.Proof.Fe48.X86_64.P521TreeLeaf
public import VerifiedGarbage.Proof.Fe48.X86_64.P521TreeData
public import VerifiedGarbage.Proof.Fe48.X86_64.P521Win
public import VerifiedGarbage.Proof.Fe48.X86_64.Pts
public import VerifiedGarbage.Proof.Fe48.X86_64.P521C6Win
public import VerifiedGarbage.Proof.Fe48.X86_64.P521TreeRun
public import VerifiedGarbage.Proof.Fe48.X86_64.P521Digits
public import VerifiedGarbage.Proof.Fe48.X86_64.P521HComb
public import VerifiedGarbage.Proof.Framework.PowLit
public import VerifiedGarbage.Proof.Weierstrass.Unch
public import VerifiedGarbage.Proof.Framework.Block
public import VerifiedGarbage.Proof.Framework.X86_64.CallInlineN
public import VerifiedGarbage.Proof.Framework.X86_64.Exec
public import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
public import VerifiedGarbage.Proof.Framework.X86_64.Avx
public import VerifiedGarbage.Proof.Framework.X86_64.Avx512
public import VerifiedGarbage.Proof.MlKem.X86_64.Wp
public import VerifiedGarbage.Proof.Framework.Offset
public import VerifiedGarbage.Proof.Framework.AddrArith
public import VerifiedGarbage.Proof.Framework.Omega
public import VerifiedGarbage.Proof.Framework.Mem
public import VerifiedGarbage.Proof.Framework.X86_64.Syms

/-!
# The P-521 comb in 24 KiB: its constants, leaves and sequencing

What the eight-lane comb's proof (`P521Comb8*.lean`) shares with any four-lane program of the comb's products in the
24 KiB working space: their constants (`kwN`, `cwN`) and their pointer (`kblk_ok`, `ctxT`), a leaf's limbs as an
element (`leafHd`) and as a point (`leaf_pt`), and the regrouping of a sequence (`wpAssoc`, `wpUnder`).
-/

@[expose] public section
namespace VG.Proof.Fe48.X86_64.P521.HComb
open VG VG.X86_64
open Spec.Weierstrass VG.Proof.Weierstrass VG.Proof.Weierstrass.X86_64
open VG.Impl.Fe48.X86_64 VG.Impl.Fe48.X86_64.Comb VG.Impl.Fe48.X86_64.P521 VG.Impl.Fe48.X86_64.P521.HComb
open VG.Proof.Mont VG.Proof.Mont.X86_64
open VG.Proof.Fe48.X86_64 VG.Proof.Fe48.X86_64.Comb VG.Proof.Fe48.X86_64.P521 VG.Proof.P256.X86_64.Ifma
open VG.Proof.Fe48.X86_64.P521.Comb (CR eW)
open VG.Impl.Fe48.X86_64.P521Tree (KT setR10)
open VG.Spec.P521 (p)
open VG.Impl.Fe48.X86_64.P521.Comb (KC)
open VG.Proof.Weierstrass.X86_64 (constSteps_ok setConst_eq)

variable {base : Addr}

theorem setR10_ok (s : State) (d : Nat) (i1 : (BitVec.ofNat 32 d).signExtend 64 = BitVec.ofNat 64 d) :
    WP isa (.block (setR10 d)) s fun t => (t.gpr .r10 = s.gpr .rdi + BitVec.ofNat 64 d ∧ t.mem = s.mem) ∧
        KeepRegs [.r10] s t := by
  refine wpk _ ?_ rfl
  unfold setR10
  xrun [i1]

/-- The comb's constants' words. -/
def kwN : Nat := P521C6.wordsNum (fun i => P521K.kwordsK.getD i 0) 60
def cwN : Nat := P521C6.wordsNum P521C6.constW1 44

theorem kwN_words : ∀ j < 60, BitVec.ofNat 64 (kwN >>> (64 * j)) = BitVec.ofNat 64 (P521K.kwordsK.getD j 0) := by
  decide +kernel

open VG.Proof.Fe48.X86_64.P521Tree (parTr zTr) in
open VG.Proof.Fe48.X86_64.P521W (parW) in
theorem ctxT {s : State} (hS : Scr s base 24576) (h10 : s.gpr .r10 = base + BitVec.ofNat 64 KT)
    (hk : ∀ j < 60, word s.mem base (KT + 8 * j) = BitVec.ofNat 64 (kwN >>> (64 * j))) : Ctx parTr s := by
  have hn := hS.nowrap
  have hl : parTr.cst.length = 60 := by
    show P521K.kwordsK.lit.length = 60
    rw [← P521K.kwordsK.lit_eq]; exact P521C6.kwK_len
  refine ⟨fun d hd => ?_, (by decide : 24576 < 2 ^ 62), fun b d _ _ hd => absurd (show d + 32 ≤ 0 from hd) (by omega),
    fun b d _ _ hd => absurd (show d + 32 ≤ 0 from hd) (by omega), fun d hd => ?_, fun d hd z hz => ?_, fun i hi => ?_,
    (by decide : Reg.r10 ≠ .rdi)⟩
  · rw [hS.rdi]; exact in_wr hS (by have : d + 32 ≤ 24576 := hd; omega) (by decide)
  · rw [hl] at hd
    show InRegions _ (s.gpr .r10 + _) 32
    rw [h10, Offset.add_add]
    exact in_rd hS (by unfold KT; omega) (by decide)
  · rw [hl] at hd
    show Mem.Sep (s.gpr .r10 + _) 32 (s.gpr .rdi + BitVec.ofNat 64 z.1) z.2
    rw [h10, hS.rdi, Offset.add_add]
    simp only [parTr, zTr, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl <;> exact Offset.sep base (by unfold KT; omega) (by unfold KT; omega) (by omega)
  · rw [hl] at hi
    show s.mem.readW (s.gpr .r10 + _) 64 = _
    rw [h10, Offset.add_add]
    show word s.mem base (KT + 8 * i) = _
    rw [hk i hi, kwN_words i hi]
    show _ = BitVec.ofNat 64 (P521K.kwordsK.lit.getD i 0)
    rw [← P521K.kwordsK.lit_eq]

open VG.Proof.Fe48.X86_64.P521W (UW) in
open VG.Proof.Fe48.X86_64.P521C6 (lim_le) in
/-- A place whose lane holds a number's limbs. -/
theorem hdW_limbs {t : State} (hdi : t.gpr .rdi = base) {q l N : Nat} (hq : 32 ≤ q) (hN : numL (fun i => (P521.lim N i : Int)) 11 = N) (b : Bool)
    (hw : ∀ j < 11, word t.mem base (32 * (q - 32) + 32 * j + 8 * l) =
      (BitVec.ofNat 64 (P521.lim N j) ^^^ sg b) - sg b) :
    HdW UW 0 11 t ⟨q, l, 16777216, if b then 16777216 else 0⟩ (if b then -Fin.ofNat p N else Fin.ofNat p N) := by
  have ti : ∀ j < 11, pl 0 t (q + j) l = if b then -(P521.lim N j : Int) else (P521.lim N j : Int) := fun j hj => by
    rw [pl_slot hdi (by omega), show 32 * (q + j - 32) + 8 * l = 32 * (q - 32) + 32 * j + 8 * l by omega, hw j hj,
      sg_int (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans (P521.lim_lt N hj) (by decide))]; exact P521.lim_lt N hj)]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans (P521.lim_lt N hj) (by decide))]
  refine ⟨fun j hj => ?_, ?_⟩
  · show _ ≤ pl 0 t (q + j) l ∧ pl 0 t (q + j) l ≤ _
    have hlt : P521.lim N j < 16777216 * UW j :=
      Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.pow_pos (by decide))) (lim_le j hj)
    have : ((P521.lim N j : Nat) : Int) ≤ ((16777216 * UW j : Nat) : Int) := Int.ofNat_le.2 (Nat.le_of_lt hlt)
    push_cast at this
    rw [ti j hj]
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  · show ofI p (numL (fun j => pl 0 t (q + j) l) 11) = _
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at ti ⊢
    · exact (congrArg (ofI p) ((numL_cg ti).trans hN)).trans (ofI_natCast N)
    · have z : numL (fun _ => (0 : Int)) 11 = 0 := by
        rw [numL_cg (g := fun j => (P521.lim 0 j : Int)) (fun j _ => by simp only [P521.lim, Nat.zero_div, Nat.zero_mod]; rfl),
          P521.lim_sum (by decide)]; rfl
      rw [numL_cg (fun j hj => (ti j hj).trans (Int.zero_sub _).symm), numL_sub, hN, z, ofI_sub, ofI_zero,
        ofI_natCast, zero_sub]

open VG.Proof.Fe48.X86_64.P521W (UW) in
theorem HdW.wider {t : State} {q k : Nat} {hi lo hi' lo' : Int} {v : Fin p} (h : HdW UW 0 11 t ⟨q, k, hi, lo⟩ v)
    (h1 : hi ≤ hi') (h2 : lo ≤ lo') : HdW UW 0 11 t ⟨q, k, hi', lo'⟩ v := by
  refine ⟨fun j hj => ?_, h.val⟩
  have := h.bd j hj
  have u : (0 : Int) ≤ (UW j : Int) := Int.natCast_nonneg _
  have a1 : hi * (UW j : Int) ≤ hi' * UW j := Int.mul_le_mul_of_nonneg_right h1 u
  have a2 : lo * (UW j : Int) ≤ lo' * UW j := Int.mul_le_mul_of_nonneg_right h2 u
  dsimp only at this ⊢
  omega

/-- The entry of digit `j` and its sign. -/
def entJ (xy : Nat → Nat → Fin p × Fin p) (B j : Nat) : Fin p × Fin p := xy (dC j) (hIdx B 6 4 (dC j) (dR j))
def sgJ (B j : Nat) : Bool := !hTop B 6 4 (dC j) (dR j)

/-- The leafCode's coordinate `c` of digit `j`: the entry, negated by its sign. -/
def lv (xy : Nat → Nat → Fin p × Fin p) (B j c : Nat) : Fin p :=
  if c = 0 then (entJ xy B j).1 else if sgJ B j then -(entJ xy B j).2 else (entJ xy B j).2

theorem sg_false (x : BitVec 64) : (x ^^^ sg false) - sg false = x := by simp [sg]

open VG.Proof.Fe48.X86_64.P521W (UW) in
theorem leafHd {xy : Nat → Nat → Fin p × Fin p} {B : Nat} {t : State} (hdi : t.gpr .rdi = base) {q j : Nat}
    (hq : 32 ≤ q) (h : LeafAt xy B base t.mem (32 * (q - 32)) j) {l : Nat} (hl : l < 4) :
    HdW UW 0 11 t ⟨q, l, 16777216, 0⟩ (lv xy B (j + l) 0) ∧
      HdW UW 0 11 t ⟨q + 11, l, 16777216, 16777216⟩ (lv xy B (j + l) 1) := by
  obtain ⟨G, hG, hw⟩ := h
  obtain ⟨X, Y, hX, hY, ex, ey, hf⟩ := hG l hl
  constructor
  · have := hdW_limbs hdi (q := q) (l := l) (N := X) hq (P521.lim_sum hX) false fun j hj => by
      rw [(hw l hl j hj).1, hf j hj, sg_false]
    simpa only [Bool.false_eq_true, ↓reduceIte, lv, entJ, ex] using this
  · have := hdW_limbs hdi (q := q + 11) (l := l) (N := Y) (by omega) (P521.lim_sum hY) (sgJ B (j + l)) fun i hi => by
      rw [show 32 * (q + 11 - 32) + 32 * i + 8 * l = 32 * (q - 32) + 352 + 32 * i + 8 * l by omega, (hw l hl i hi).2, hf i hi]
      rfl
    refine HdW.wider (by simpa only [lv, entJ, ey, show (1 = 0) = False from by decide, ite_false] using this)
      (Int.le_refl _) (by cases sgJ B (j + l) <;> decide)

/-- The constants' entries' bounds. -/
def cB (k : Nat) : Int × Int :=
  [(16777216, -16777215), (134217728, -134217727), (1073741824, -1073741823), (16777216, 0)].getD k (0, 0)

open VG.Proof.Fe48.X86_64.P384Ecdh (wi) in
open VG.Proof.Fe48.X86_64.P521W (UW) in
theorem cw_lanes : ∀ k < 4, (∀ j < 11, -((cB k).2 * UW j) ≤ wi cwN (0 + 4 * j + k) ∧
    wi cwN (0 + 4 * j + k) ≤ (cB k).1 * UW j) ∧
    ofI p (numL (fun j => wi cwN (0 + 4 * j + k)) 11) = [0, 0, 0, 1].getD k 0 := by
  unfold cwN; decide +kernel

theorem kblk_ok (s : State) (d : Nat) (i1 : (BitVec.ofNat 32 d).signExtend 64 = BitVec.ofNat 64 d)
    (hsc : scalCode (.block (setR10 d)) = true) :
    WP isa (.block (setR10 d ++ VG.Impl.Fe48.X86_64.LanesK.kInit)) s fun t =>
      t.gpr .r10 = s.gpr .rdi + BitVec.ofNat 64 d ∧ t.mem = s.mem ∧ KeepRegs [.r10, .rax] s t ∧
      VG.Proof.P256.X86_64.Ifma.KOk kFix t ∧ t.syms = s.syms ∧ (∀ r k, (envOf t).v r k = (envOf s).v r k) := by
  rw [WP.block_append_iff]
  refine WP.mono_syms (vk hsc (setR10_ok s d i1)) fun a ⟨⟨⟨a10, am⟩, ka⟩, va⟩ sa => ?_
  refine WP.mono (VG.Proof.Fe48.X86_64.P384EcdhWin.kInit_ok a) fun t ⟨⟨g, c, z, sg, o, kk, ht, hd⟩, hg, hk⟩ => ?_
  subst ht
  refine ⟨by rw [hg _ (by decide), a10], am, (ka.mono (by decide)).trans
    (⟨fun r hr => hg r (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr; exact hr.2), rfl, rfl⟩ :
      KeepRegs [.r10, .rax] a _), hk, sa, fun r k => ?_⟩
  rw [← va r k]; rfl

theorem _root_.VG.Proof.Fe48.X86_64.VsL.syms' {P : Par} {s₀ s : State} (h : VsL P s₀ s) : s.syms = s₀.syms := by rw [← h.eq]; rfl

theorem HTab.mv {T : Addr} {xy : Nat → Nat → Fin p × Fin p} {s t : State} (h : HTab base T xy s) (hF : Far24 base T 101376)
    (hrd : t.rd = s.rd) (hwr : t.wr = s.wr) {W : List (Nat × Nat)} (hU : Unch base W s.mem t.mem)
    (hW : ∀ w ∈ W, w.1 + w.2 ≤ 24576) (hs : t.syms = s.syms) : HTab base T xy t :=
  have hw : ∀ {a n : Nat}, a + 8 * n ≤ 101376 → wordsVal t.mem T a n = wordsVal s.mem T a n := fun {a n} ha =>
    VG.Proof.Fe48.X86_64.Comb.words_eq n a a fun _ _ => hF.word hU hW (by omega)
  ⟨by rw [hs]; exact h.sym, by rw [hrd, hwr]; exact h.rd, h.far, fun j hj e he => by
    rw [hw (by omega), hw (by omega)]; exact h.val j hj e he⟩

/-! ## A leaf as a point -/

section Result
attribute [local irreducible] VG.Spec.P521.p

theorem leaf_pt {xy : Nat → Nat → Fin p × Fin p} {P : Point Cv} (hL : Law Cv)
    (hent : ∀ c < 22, ∀ e < 32, Rep Cv (xy c e).1 (xy c e).2 1 (zmul (hVal 6 4 c e) P)) {B r j : Nat} (hj : j < 44) :
    zmul (hDig B 6 4 (j / 2) (r + 2 * (j % 2))) P = @Point.affine Cv (lv xy B (44 * r + j) 0) (lv xy B (44 * r + j) 1) := by
  have h := Rep.eq_affine hL (dig_rep hent B (j := 44 * r + j))
  have e1 : dC (44 * r + j) = j / 2 := by unfold dC; omega
  have e2 : dR (44 * r + j) = r + 2 * (j % 2) := by unfold dR; omega
  rw [e1, e2] at h
  rw [h]
  simp only [lv, entJ, sgJ, ↓reduceIte, Nat.one_ne_zero]
  rfl

/-! ## Sequences -/

theorem WP.unseq {a b : Prog isa} {s : State} {Q : State → Prop} (h : WP isa (.seq a b) s Q) :
    WP isa a s fun t => WP isa b t Q := by
  obtain ⟨t, s', he, hq⟩ := h
  cases he with
  | seq h1 h2 => exact ⟨_, _, h1, _, _, h2, hq⟩

theorem wpAssoc {a b c : Prog isa} {s : State} {Q : State → Prop} (h : WP isa (.seq (.seq a b) c) s Q) :
    WP isa (.seq a (.seq b c)) s Q :=
  WP.seq (WP.mono (WP.unseq (WP.unseq h)) fun _ ht => WP.seq ht)

theorem wpUnder {a x y : Prog isa} {s : State} {Q : State → Prop} (hxy : ∀ t, WP isa x t Q → WP isa y t Q)
    (h : WP isa (.seq a x) s Q) : WP isa (.seq a y) s Q :=
  WP.seq (WP.mono (WP.unseq h) hxy)

end Result

end VG.Proof.Fe48.X86_64.P521.HComb
