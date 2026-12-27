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
# The P-521 comb of four lanes: the whole program

`treeComb_ok` says what `P521Tree.combCode` computes: from the scalar at 2296 and the signed comb's table, `[k]G` in
projective coordinates at 1072, 1144 and 1216, twice in Montgomery's form, as `HComb.combPub` does, in a working space
of 24 KiB. Its parts: the leaves' lookups (`treeFront_ok`), the first products and the late leaves (`treeMid_ok`),
the second products and the conversion (`treeBack_ok`), and the statements' value, `[k]G` (`treeRes_ok`).
-/

@[expose] public section
namespace VG.Proof.Fe48.X86_64.P521.HComb
open VG VG.X86_64
open Spec.Weierstrass VG.Proof.Weierstrass VG.Proof.Weierstrass.X86_64
open VG.Impl.Fe48.X86_64 VG.Impl.Fe48.X86_64.Comb VG.Impl.Fe48.X86_64.P521 VG.Impl.Fe48.X86_64.P521.HComb
open VG.Proof.Mont VG.Proof.Mont.X86_64
open VG.Proof.Fe48.X86_64 VG.Proof.Fe48.X86_64.Comb VG.Proof.Fe48.X86_64.P521 VG.Proof.P256.X86_64.Ifma
open VG.Proof.Fe48.X86_64.P521.Comb (CR eW)
open VG.Impl.Fe48.X86_64.P521Tree (KT LX CS setR10)
open VG.Spec.P521 (p)
open VG.Impl.Fe48.X86_64.P521.Comb (KC)
open VG.Proof.Weierstrass.X86_64 (constSteps_ok setConst_eq)

variable {base : Addr}

theorem movs_ok (s : State) :
    WP isa (.block [.mov .r15 (.reg .rdi), .alu .add .r15 (.imm (BitVec.ofNat 32 LX)), .mov32 .r13 (.imm 10)]) s fun t =>
      (t.gpr .r15 = s.gpr .rdi + BitVec.ofNat 64 LX ∧ t.gpr .r13 = BitVec.ofNat 64 10 ∧ t.mem = s.mem) ∧
        KeepRegs [.r15, .r13] s t := by
  refine wpk _ ?_ rfl
  have i1 : (BitVec.ofNat 32 LX).signExtend 64 = BitVec.ofNat 64 LX := by decide
  xrun [i1]

theorem setR10_ok (s : State) (d : Nat) (i1 : (BitVec.ofNat 32 d).signExtend 64 = BitVec.ofNat 64 d) :
    WP isa (.block (setR10 d)) s fun t => (t.gpr .r10 = s.gpr .rdi + BitVec.ofNat 64 d ∧ t.mem = s.mem) ∧
        KeepRegs [.r10] s t := by
  refine wpk _ ?_ rfl
  unfold setR10
  xrun [i1]

/-- The comb's constants' words. -/
def kwN : Nat := P521C6.wordsNum (fun i => P521K.kwordsK.getD i 0) 60
def cwN : Nat := P521C6.wordsNum P521C6.constW1 44

theorem init_okT {s : State} (hs : Scr s base 8192) (hS : Scr s base 24576) :
    WP isa (.block P521Tree.init) s fun t => CR base t ∧ t.gpr .rbx = 0 ∧ t.gpr .r15 = off base LX ∧
      t.gpr .r13 = BitVec.ofNat 64 10 ∧
      KeepRegs [.rax, .rcx, .rdx, .r8, .r10, .rbx, .r15, .r13] s t ∧
      Unch base (iW ++ [(CS, 352), (KT, 480)]) s.mem t.mem ∧
      wordsVal t.mem base 3024 10 = wordsVal s.mem base 2296 9 + c0 ∧
      (∀ j < 44, word t.mem base (CS + 8 * j) = BitVec.ofNat 64 (cwN >>> (64 * j))) ∧
      (∀ j < 60, word t.mem base (KT + 8 * j) = BitVec.ofNat 64 (kwN >>> (64 * j))) := by
  unfold P521Tree.init
  simp only [List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (init_ok hs) fun a ⟨ca, _, ba, ka, ua, va⟩ => ?_
  rw [WP.block_append_iff, setConst_eq]
  refine WP.mono (constSteps_ok (hs.of_keepRegs ka (by decide)) 44 (by decide)) fun b ⟨⟨wb, _⟩, kb, Ob⟩ => ?_
  rw [WP.block_append_iff, setConst_eq]
  refine WP.mono (constSteps_ok ((hS.of_keepRegs ka (by decide)).of_keepRegs kb (by decide)) 60 (by decide))
    fun c ⟨⟨wc, _⟩, kc, Oc⟩ => ?_
  refine WP.mono (movs_ok c) fun d ⟨⟨d15, d13, dm⟩, kd⟩ => ?_
  have K : KeepRegs [.rax, .rcx, .rdx, .r8, .r10, .rbx, .r15, .r13] s d :=
    (((ka.mono (by decide)).trans (kb.mono (by decide))).trans (kc.mono (by decide))).trans (kd.mono (by decide))
  have Ubc : Unch base [(CS, 352), (KT, 480)] a.mem d.mem := by
    rw [dm]; exact Ob.unch.trans Oc.unch |>.mono fun w hw => by simp at hw ⊢; omega
  refine ⟨?_, ?_, ?_, d13, K, ?_, ?_, ?_, ?_⟩
  · exact ca.next (rs := [.rax, .r15, .r13]) (((kb.mono (by decide)).trans (kc.mono (by decide))).trans (kd.mono (by decide))) (by decide) Ubc (by decide)
  · rw [kd.gpr _ (by decide), kc.gpr _ (by decide), kb.gpr _ (by decide), ba]
  · rw [d15, kc.gpr _ (by decide), kb.gpr _ (by decide), ka.gpr _ (by decide), hs.rdi]
  · exact ua.trans Ubc
  · rw [Ubc.wordsVal (by decide) (by have := hs.nowrap; omega)]; exact va
  · intro j hj
    rw [dm, Oc.unch.word (by intro w hw; simp only [List.mem_singleton] at hw; subst hw; dsimp only; unfold CS KT; omega)
      (by have := hS.nowrap; unfold CS; omega)]
    exact wb j hj
  · intro j hj
    rw [dm]; exact wc j hj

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
def entJ (xy : Nat → Nat → Fin p × Fin p) (B j : Nat) : Fin p × Fin p := xy (j % 44) (hIdx B 6 2 (j % 44) (j / 44))
def sgJ (B j : Nat) : Bool := !hTop B 6 2 (j % 44) (j / 44)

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

open VG.Proof.Fe48.X86_64.P521Tree (trKA0 trSA0) in
theorem trKA0_len : trKA0.length = 164 := by decide +kernel

open VG.Proof.Fe48.X86_64.P521Tree (trKA0 trSA0) in
theorem trKA0_leaf : ∀ e < 160, trKA0.getD e .zero =
    ⟨288 + 11 * (e / 4), e % 4, 16777216, if e / 4 % 2 = 0 then 0 else 16777216⟩ := by decide +kernel

open VG.Proof.Fe48.X86_64.P521Tree (trKA0 trSA0) in
theorem trSA0_leaf : ∀ e < 160, trSA0.getD e [] = [⟨4 * (e / 4 + 2 * (e / 80)) + e % 4, 1, false⟩] := by decide +kernel

/-- The atoms' values before the products: the leaves' coordinates, then the constants (0, 0, 0, 1). -/
def E0 (xy : Nat → Nat → Fin p × Fin p) (B a : Nat) : Fin p :=
  if a < 176 then lv xy B (44 * (a / 4 / 22) + 4 * (a / 4 % 22 / 2) + a % 4) (a / 4 % 2) else if a = 179 then 1 else 0

theorem E0_lt {xy : Nat → Nat → Fin p × Fin p} {B a : Nat} (ha : a < 176) :
    E0 xy B a = lv xy B (44 * (a / 4 / 22) + 4 * (a / 4 % 22 / 2) + a % 4) (a / 4 % 2) := by
  simp only [E0, ha, ↓reduceIte]

open VG.Proof.Fe48.X86_64.P521W (UW) in
open VG.Proof.Fe48.X86_64.P521Tree (trKA0 trSA0) in
theorem leavesHd {xy : Nat → Nat → Fin p × Fin p} {B : Nat} {t : State} (hdi : t.gpr .rdi = base)
    (hL : ∀ q < 20, LeafAt xy B base t.mem (8192 + 704 * q) (4 * q + 4 * (q / 10))) :
    ∀ e < 160, HdW UW 0 11 t (trKA0.getD e .zero) (E0 xy B (4 * (e / 4 + 2 * (e / 80)) + e % 4)) := by
  intro e he
  rw [trKA0_leaf e he]
  have hD : 8192 + 704 * (e / 8) = 32 * (288 + 22 * (e / 8) - 32) := by omega
  have H := leafHd hdi (q := 288 + 22 * (e / 8)) (by omega) (hD ▸ hL (e / 8) (by omega)) (l := e % 4) (Nat.mod_lt _ (by decide))
  have ha : 4 * (e / 4 + 2 * (e / 80)) + e % 4 < 176 := by omega
  have h1 : (4 * (e / 4 + 2 * (e / 80)) + e % 4) / 4 = e / 4 + 2 * (e / 80) := by omega
  have h2 : (4 * (e / 4 + 2 * (e / 80)) + e % 4) % 4 = e % 4 := by omega
  have hdig : 44 * ((e / 4 + 2 * (e / 80)) / 22) + 4 * ((e / 4 + 2 * (e / 80)) % 22 / 2) + e % 4 =
      4 * (e / 8) + 4 * (e / 8 / 10) + e % 4 := by omega
  rw [E0_lt ha, h1, h2, hdig]
  rcases Nat.mod_two_eq_zero_or_one (e / 4) with hc | hc
  · have hv : (e / 4 + 2 * (e / 80)) % 2 = 0 := by omega
    rw [hv, show 288 + 11 * (e / 4) = 288 + 22 * (e / 8) by omega]
    simpa only [hc, ↓reduceIte] using H.1
  · have hv : (e / 4 + 2 * (e / 80)) % 2 = 1 := by omega
    rw [hv, show 288 + 11 * (e / 4) = 288 + 22 * (e / 8) + 11 by omega]
    simpa only [hc, show (1 = 0) = False from by decide, ite_false] using H.2

/-- The constants' entries' bounds. -/
def cB (k : Nat) : Int × Int :=
  [(16777216, -16777215), (134217728, -134217727), (1073741824, -1073741823), (16777216, 0)].getD k (0, 0)

open VG.Proof.Fe48.X86_64.P521Tree (trKA0 trSA0) in
theorem trKA0_const : ∀ k < 4, trKA0.getD (160 + k) .zero = ⟨136, k, (cB k).1, (cB k).2⟩ ∧
    trSA0.getD (160 + k) [] = [⟨176 + k, 1, false⟩] := by decide +kernel

open VG.Proof.Fe48.X86_64.P384Ecdh (wi) in
open VG.Proof.Fe48.X86_64.P521W (UW) in
theorem cw_lanes : ∀ k < 4, (∀ j < 11, -((cB k).2 * UW j) ≤ wi cwN (0 + 4 * j + k) ∧
    wi cwN (0 + 4 * j + k) ≤ (cB k).1 * UW j) ∧
    ofI p (numL (fun j => wi cwN (0 + 4 * j + k)) 11) = [0, 0, 0, 1].getD k 0 := by
  unfold cwN; decide +kernel

open VG.Proof.Fe48.X86_64.P521W (UW) in
open VG.Proof.Fe48.X86_64.P521C6 (hdW_words) in
theorem constHd {xy : Nat → Nat → Fin p × Fin p} {B : Nat} {t : State} (hdi : t.gpr .rdi = base)
    (hw : ∀ j < 44, word t.mem base (CS + 8 * j) = BitVec.ofNat 64 (cwN >>> (64 * j))) :
    ∀ k < 4, HdW UW 0 11 t ⟨136, k, (cB k).1, (cB k).2⟩ (E0 xy B (176 + k)) := by
  intro k hk
  have e : E0 xy B (176 + k) = [0, 0, 0, 1].getD k 0 := by
    unfold E0
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;> rfl
  rw [e]
  exact hdW_words hdi hw (q := 136) (i0 := 0) (by decide) (by decide) hk (by decide) (cw_lanes k hk).1 (cw_lanes k hk).2

open VG.Proof.Fe48.X86_64.P521Tree (trKA0 trSA0 trO trO_ok TI parTr) in
theorem ti0 {xy : Nat → Nat → Fin p × Fin p} {B : Nat} {t : State} (hdi : t.gpr .rdi = base)
    (hL : ∀ q < 20, LeafAt xy B base t.mem (8192 + 704 * q) (4 * q + 4 * (q / 10)))
    (hw : ∀ j < 44, word t.mem base (CS + 8 * j) = BitVec.ofNat 64 (cwN >>> (64 * j)))
    (hc : Ctx parTr t) (hk : VG.Proof.P256.X86_64.Ifma.KOk kFix t) : TI (envO (E0 xy B) trO) t trKA0 trSA0 t := by
  refine ⟨VsL.refl _ _, hc, hk, fun e he => ?_⟩
  rw [trKA0_len] at he
  dsimp only
  have low : ∀ a < 180, envO (E0 xy B) trO a = E0 xy B a := envO_low trO 180 _ trO_ok
  by_cases h : e < 160
  · rw [trSA0_leaf e h, evF_one, low _ (by omega)]
    exact leavesHd hdi hL e h
  · obtain ⟨k, rfl, hk4⟩ : ∃ k, e = 160 + k ∧ k < 4 := ⟨e - 160, by omega, by omega⟩
    rw [(trKA0_const k hk4).1, (trKA0_const k hk4).2, evF_one, low _ (by omega)]
    exact constHd hdi hw k hk4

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

theorem rbx4_ok (s : State) {j : Nat} (hb : s.gpr .rbx = BitVec.ofNat 64 j) :
    WP isa (.block [.alu .add .rbx (.imm 4), .mov32 .r13 (.imm 10)]) s fun t =>
      (t.gpr .rbx = BitVec.ofNat 64 (j + 4) ∧ t.gpr .r13 = BitVec.ofNat 64 10 ∧ t.mem = s.mem) ∧ KeepRegs [.rbx, .r13] s t := by
  refine wpk _ ?_ rfl
  xrun
  rw [hb, BitVec.ofNat_add]; rfl

open VG.Impl.Fe48.X86_64.P521Tree (LY0 LY1) in
theorem lateB_ok (s : State) (r : Nat) (hr : r < 2) :
    WP isa (.block ((if r = 0 then setR10 KC else []) ++ ([.mov32 .rbx (.imm (BitVec.ofNat 32 (44 * r + 40))), .mov .r15 (.reg .rdi),
      .alu .add .r15 (.imm (BitVec.ofNat 32 (if r = 0 then LY0 else LY1)))] : List Instr))) s fun t =>
      (t.gpr .rbx = BitVec.ofNat 64 (44 * r + 40) ∧ t.gpr .r15 = s.gpr .rdi + BitVec.ofNat 64 (if r = 0 then LY0 else LY1) ∧
        (r = 0 → t.gpr .r10 = s.gpr .rdi + BitVec.ofNat 64 KC) ∧ t.mem = s.mem) ∧ KeepRegs [.rbx, .r15, .r10] s t := by
  rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl
  · refine wpk _ ?_ rfl
    have i1 : (BitVec.ofNat 32 KC).signExtend 64 = BitVec.ofNat 64 KC := by decide
    have i2 : (BitVec.ofNat 32 LY0).signExtend 64 = BitVec.ofNat 64 LY0 := by decide
    simp only [↓reduceIte, setR10, List.cons_append, List.nil_append]
    xrun [i1, i2]
  · refine wpk _ ?_ rfl
    have i2 : (BitVec.ofNat 32 LY1).signExtend 64 = BitVec.ofNat 64 LY1 := by decide
    simp only [show (1 = 0) = False from by decide, ↓reduceIte, List.nil_append]
    xrun [i2]
    exact fun h => absurd h (by decide)

open VG.Proof.Fe48.X86_64.P521W (UW) in
/-- Elements in slots that writes elsewhere keep. -/
theorem holdsW_unch {t t' : State} (hdi : t.gpr .rdi = base) (hdi' : t'.gpr .rdi = base) {K : List EntS} {x : Nat → Fin p}
    (h : HoldsW UW 0 11 t K x) {W : List (Nat × Nat)} (hU : Unch base W t.mem t'.mem) (hS : Scr t base 24576)
    (hK : ∀ e ∈ K, 32 ≤ e.b ∧ e.k < 4 ∧ 32 * (e.b - 32) + 352 ≤ 24576 ∧
      ∀ w ∈ W, 32 * (e.b - 32) + 352 ≤ w.1 ∨ w.1 + w.2 ≤ 32 * (e.b - 32)) :
    HoldsW UW 0 11 t' K x := by
  intro i hi
  have hm : K.getD i .zero ∈ K := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]; exact List.getElem_mem hi
  obtain ⟨h1, h2, h3, h4⟩ := hK _ hm
  have e : ∀ j < 11, pl 0 t' ((K.getD i .zero).b + j) (K.getD i .zero).k =
      pl 0 t ((K.getD i .zero).b + j) (K.getD i .zero).k := fun j hj => by
    rw [pl_slot hdi' (by omega), pl_slot hdi (by omega),
      hU.word (fun w hw => by have := h4 w hw; omega) (by have := hS.nowrap; omega)]
  exact hdW_mv (fun j hj => e j hj) (Int.le_refl _) (Int.le_refl _) (h i hi)

/-- What the front writes. -/
def frW : List (Nat × Nat) := [(2560, 272), (2880, 144), (3024, 80), (3104, 88), (3328, 352), (7232, 576), (8192, 14080), (24096, 480)]

open VG.Impl.Fe48.X86_64.P521Tree (leaves) in
theorem treeFront_ok {T : Addr} {xy : Nat → Nat → Fin p × Fin p} {s : State} (hs : Scr s base 8192) (hS : Scr s base 24576)
    (hF : Far24 base T 202752) (hT : HTab base T xy s) {B : Nat} (hB : wordsVal s.mem base 2296 9 + c0 = B) :
    WP isa (.seq (.block P521Tree.init) (.seq leaves.inlineAll (.seq (.block [.alu .add .rbx (.imm 4), .mov32 .r13 (.imm 10)])
      leaves.inlineAll))) s fun d => CR base d ∧ HEnt base T xy B d ∧ Scr d base 24576 ∧
      (∀ q < 20, LeafAt xy B base d.mem (8192 + 704 * q) (4 * q + 4 * (q / 10))) ∧
      (∀ j < 44, word d.mem base (CS + 8 * j) = BitVec.ofNat 64 (cwN >>> (64 * j))) ∧
      (∀ j < 60, word d.mem base (KT + 8 * j) = BitVec.ofNat 64 (kwN >>> (64 * j))) ∧
      KeepRegs (.rbx :: .r15 :: .r13 :: .r10 :: VG.Proof.Fe48.X86_64.Wide.eR) s d ∧ Unch base frW s.mem d.mem ∧
      d.syms = s.syms := by
  have nw := hS.nowrap
  refine WP.seq (WP.mono_syms (init_okT hs hS) fun a ⟨ca, ab, a15, a13, ka, Ua, va, csa, kta⟩ sa => ?_)
  have hta : HEnt base T xy B a :=
    ⟨HTab.next24 hT hF ka Ua (by decide) sa, by rw [va, hB]⟩
  have Sa : Scr a base 24576 := hS.of_keepRegs ka (by decide)
  have I0 : LoopI (base := base) (T := T) xy B 0 8192 a 0 a :=
    ⟨ca, hta, Sa, by rw [ab]; rfl, by rw [a15]; rfl, by rw [a13], ⟨fun _ _ => rfl, rfl, rfl⟩, rfl,
      Unch.refl _ _ _, fun q hq => absurd hq (Nat.not_lt_zero _)⟩
  refine WP.seq (WP.mono (leaves_ok hF (by decide) (by decide) (by decide) I0) fun b hb => ?_)
  refine WP.seq (WP.mono_syms (rbx4_ok b hb.rbx) fun c ⟨⟨cb, c13, cm⟩, kc⟩ sc => ?_)
  have hc15 : c.gpr .r15 = off base (15232 + 704 * 0) := by rw [kc.gpr _ (by decide), hb.r15]
  have I1 : LoopI (base := base) (T := T) xy B 44 15232 c 0 c :=
    ⟨hb.cr.next kc (by decide) (W := []) (by rw [cm]; exact Unch.refl _ _ _) (by intro w hw; simp at hw),
      ⟨HTab.next24 hb.ent.tab hF kc (W := []) (by rw [cm]; exact Unch.refl _ _ _) (by intro w hw; simp at hw) sc,
        by rw [cm]; exact hb.ent.dg⟩,
      hb.scr.of_keepRegs kc (by decide), by rw [cb], hc15, by rw [c13], ⟨fun _ _ => rfl, rfl, rfl⟩, rfl,
      Unch.refl _ _ _, fun q hq => absurd hq (Nat.not_lt_zero _)⟩
  refine WP.mono (leaves_ok hF (by decide) (by decide) (by decide) I1) fun d hd => ?_
  have Ubd : Unch base (eW ++ [(15232, 704 * 10)]) b.mem d.mem := by rw [← cm]; exact hd.unch
  refine ⟨hd.cr, hd.ent, hd.scr, fun q hq => ?_, fun j hj => ?_, fun j hj => ?_, ?_, ?_, ?_⟩
  · by_cases h10 : q < 10
    · have := (hb.leaves q h10).unch Ubd (fun w hw => by
        rcases List.mem_append.1 hw with hw | hw
        · have := eW_le w hw; omega
        · rw [List.mem_singleton.1 hw]; dsimp only; omega) (by omega)
      rwa [show 0 + 4 * q = 4 * q + 4 * (q / 10) by omega] at this
    · have := hd.leaves (q - 10) (by omega)
      rwa [show 15232 + 704 * (q - 10) = 8192 + 704 * q by omega, show 44 + 4 * (q - 10) = 4 * q + 4 * (q / 10) by omega]
        at this
  · have W1 := hb.unch.word (d := CS + 8 * j) (by
      intro w hw; rcases List.mem_append.1 hw with hw | hw
      · simp only [eW, List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl <;> (dsimp only; unfold CS; omega)
      · rw [List.mem_singleton.1 hw]; dsimp only; unfold CS; omega) (by unfold CS; omega)
    have W2 := Ubd.word (d := CS + 8 * j) (by
      intro w hw; rcases List.mem_append.1 hw with hw | hw
      · simp only [eW, List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl <;> (dsimp only; unfold CS; omega)
      · rw [List.mem_singleton.1 hw]; dsimp only; unfold CS; omega) (by unfold CS; omega)
    rw [W2, W1]; exact csa j hj
  · have W1 := hb.unch.word (d := KT + 8 * j) (by
      intro w hw; rcases List.mem_append.1 hw with hw | hw
      · simp only [eW, List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl <;> (dsimp only; unfold KT; omega)
      · rw [List.mem_singleton.1 hw]; dsimp only; unfold KT; omega) (by unfold KT; omega)
    have W2 := Ubd.word (d := KT + 8 * j) (by
      intro w hw; rcases List.mem_append.1 hw with hw | hw
      · simp only [eW, List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl <;> (dsimp only; unfold KT; omega)
      · rw [List.mem_singleton.1 hw]; dsimp only; unfold KT; omega) (by unfold KT; omega)
    rw [W2, W1]; exact kta j hj
  · exact (((ka.mono (by decide)).trans (hb.keep.mono (by decide))).trans (kc.mono (by decide))).trans (hd.keep.mono (by decide))
  · exact ((Ua.trans hb.unch).trans Ubd).cover (by decide)
  · rw [hd.syms, sc, hb.syms, sa]

open VG.Proof.Fe48.X86_64.P521Tree (trKAe trSAe trKB0 trSB0) in
theorem trB0_eq : trKB0 = trKAe ++ trKB0.drop 96 ∧ trSB0 = trSAe ++ trSB0.drop 96 ∧ trKAe.length = 96 ∧
    (trKB0.drop 96).length = 16 ∧ trSAe.length = 96 := by decide +kernel

open VG.Proof.Fe48.X86_64.P521Tree (trKAe trSAe trKB0 trSB0) in
theorem trB0_late : ∀ e < 16, (trKB0.drop 96).getD e .zero =
      ⟨(if e < 8 then 299 else 343) + 11 * (e % 8 / 4), e % 4, 16777216, if e % 8 / 4 = 0 then 0 else 16777216⟩ ∧
    (trSB0.drop 96).getD e [] = [⟨(if e < 8 then 80 else 160) + e, 1, false⟩] := by decide +kernel

open VG.Proof.Fe48.X86_64.P521Tree (trKAe) in
theorem trKAe_frame : ∀ e ∈ trKAe, 32 ≤ e.b ∧ e.k < 4 ∧ 32 * (e.b - 32) + 352 ≤ 24576 ∧
    ∀ w ∈ (eW ++ [(8544, 704)]) ++ (eW ++ [(9952, 704)]), 32 * (e.b - 32) + 352 ≤ w.1 ∨ w.1 + w.2 ≤ 32 * (e.b - 32) := by
  decide +kernel

open VG.Proof.Fe48.X86_64.P521W (UW) in
theorem lateHd {xy : Nat → Nat → Fin p × Fin p} {B : Nat} {t : State} (hdi : t.gpr .rdi = base)
    (h0 : LeafAt xy B base t.mem 8544 40) (h1 : LeafAt xy B base t.mem 9952 84) :
    ∀ e < 16, HdW UW 0 11 t ⟨(if e < 8 then 299 else 343) + 11 * (e % 8 / 4), e % 4, 16777216, if e % 8 / 4 = 0 then 0 else 16777216⟩
      (E0 xy B ((if e < 8 then 80 else 160) + e)) := by
  intro e he
  have hl : e % 4 < 4 := Nat.mod_lt _ (by decide)
  by_cases h8 : e < 8
  · have H := leafHd hdi (q := 299) (by decide) h0 hl
    simp only [h8, ↓reduceIte]
    rw [E0_lt (by omega), show (80 + e) / 4 / 22 = 0 by omega, show (80 + e) / 4 % 22 / 2 = 10 by omega,
      show (80 + e) % 4 = e % 4 by omega, show (80 + e) / 4 % 2 = e % 8 / 4 by omega]
    rcases (by omega : e % 8 / 4 = 0 ∨ e % 8 / 4 = 1) with hc | hc
    · rw [hc]; simpa only [↓reduceIte, Nat.mul_zero, Nat.add_zero] using H.1
    · rw [hc]; simpa only [show (1 = 0) = False from by decide, ite_false, Nat.mul_one] using H.2
  · have H := leafHd hdi (q := 343) (by decide) h1 hl
    simp only [h8, ↓reduceIte]
    rw [E0_lt (by omega), show (160 + e) / 4 / 22 = 1 by omega, show (160 + e) / 4 % 22 / 2 = 10 by omega,
      show (160 + e) % 4 = e % 4 by omega, show (160 + e) / 4 % 2 = e % 8 / 4 by omega]
    rcases (by omega : e % 8 / 4 = 0 ∨ e % 8 / 4 = 1) with hc | hc
    · rw [hc]; simpa only [↓reduceIte, Nat.mul_zero, Nat.add_zero] using H.1
    · rw [hc]; simpa only [show (1 = 0) = False from by decide, ite_false, Nat.mul_one] using H.2

theorem _root_.VG.Proof.Fe48.X86_64.VsL.syms' {P : Par} {s₀ s : State} (h : VsL P s₀ s) : s.syms = s₀.syms := by rw [← h.eq]; rfl

theorem HTab.mv {T : Addr} {xy : Nat → Nat → Fin p × Fin p} {s t : State} (h : HTab base T xy s) (hF : Far24 base T 202752)
    (hrd : t.rd = s.rd) (hwr : t.wr = s.wr) {W : List (Nat × Nat)} (hU : Unch base W s.mem t.mem)
    (hW : ∀ w ∈ W, w.1 + w.2 ≤ 24576) (hs : t.syms = s.syms) : HTab base T xy t :=
  have hw : ∀ {a n : Nat}, a + 8 * n ≤ 202752 → wordsVal t.mem T a n = wordsVal s.mem T a n := fun {a n} ha =>
    VG.Proof.Fe48.X86_64.Comb.words_eq n a a fun _ _ => hF.word hU hW (by omega)
  ⟨by rw [hs]; exact h.sym, by rw [hrd, hwr]; exact h.rd, h.far, fun j hj e he => by
    rw [hw (by omega), hw (by omega)]; exact h.val j hj e he⟩

open VG.Impl.Fe48.X86_64.P521Tree (LY0 LY1) in
theorem late1B_ok (s : State) :
    WP isa (.block ((if 1 = 0 then setR10 KC else []) ++ ([.mov32 .rbx (.imm (BitVec.ofNat 32 (44 * 1 + 40))), .mov .r15 (.reg .rdi),
      .alu .add .r15 (.imm (BitVec.ofNat 32 (if 1 = 0 then LY0 else LY1)))] : List Instr))) s fun t =>
      (t.gpr .rbx = BitVec.ofNat 64 84 ∧ t.gpr .r15 = s.gpr .rdi + BitVec.ofNat 64 LY1 ∧ t.mem = s.mem) ∧
        KeepRegs [.rbx, .r15] s t := by
  refine wpk _ ?_ rfl
  have i2 : (BitVec.ofNat 32 LY1).signExtend 64 = BitVec.ofNat 64 LY1 := by decide
  simp only [show (1 = 0) = False from by decide, ↓reduceIte, List.nil_append]
  xrun [i2]

theorem getD_app_lt {α : Type} (a b : List α) (d : α) {i : Nat} (hi : i < a.length) :
    (a ++ b).getD i d = a.getD i d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

theorem getD_app_ge {α : Type} (a b : List α) (d : α) {i : Nat} (hi : a.length ≤ i) :
    (a ++ b).getD i d = b.getD (i - a.length) d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right hi]

/-- What the middle writes. -/
def miW : List (Nat × Nat) := [(2880, 144), (3328, 4480), (8192, 15904)]

open VG.Proof.Fe48.X86_64.P521Tree (trKA0 trSA0 trKAe trSAe trKB0 trSB0 trO trOA trO_ok TI parTr runA) in
open VG.Impl.Fe48.X86_64.P521Tree (late leafCode stepsA LY0 LY1) in
theorem treeMid_ok {T : Addr} {xy : Nat → Nat → Fin p × Fin p} {B : Nat} {d : State} (hF : Far24 base T 202752)
    (hc : CR base d) (he : HEnt base T xy B d) (hS : Scr d base 24576)
    (hL : ∀ q < 20, LeafAt xy B base d.mem (8192 + 704 * q) (4 * q + 4 * (q / 10)))
    (hcw : ∀ j < 44, word d.mem base (CS + 8 * j) = BitVec.ofNat 64 (cwN >>> (64 * j)))
    (hkw : ∀ j < 60, word d.mem base (KT + 8 * j) = BitVec.ofNat 64 (kwN >>> (64 * j))) :
    WP isa (.seq (.block (setR10 KT ++ VG.Impl.Fe48.X86_64.LanesK.kInit)) (.seq (P521C6.steps stepsA).inlineAll
      (.seq (late 0).inlineAll (.seq (late 1).inlineAll (.block (setR10 KT ++ VG.Impl.Fe48.X86_64.LanesK.kInit)))))) d
      fun i => TI (envO (E0 xy B) trO) i trKB0 trSB0 i ∧ Scr i base 8192 ∧ KAt base 2560 i.mem ∧ Scr i base 24576 ∧
        KeepRegs (.rbx :: .r15 :: .r10 :: VG.Proof.Fe48.X86_64.Wide.eR) d i ∧ Unch base miW d.mem i.mem ∧ i.syms = d.syms := by
  have nw := hS.nowrap
  have hdi : d.gpr .rdi = base := hS.rdi
  refine WP.seq (WP.mono (kblk_ok d KT (by decide) (by decide)) fun e ⟨e10, em, ke, kk, se, _⟩ => ?_)
  have Se : Scr e base 24576 := hS.of_keepRegs ke (by decide)
  have T0 : TI (envO (E0 xy B) trO) e trKA0 trSA0 e :=
    ti0 Se.rdi (by rw [em]; exact hL) (by rw [em]; exact hcw)
      (ctxT Se (by rw [e10, hdi]) (by rw [em]; exact hkw)) kk
  have low : ∀ a < 180, envO (E0 xy B) trO a = E0 xy B a := envO_low trO 180 _ trO_ok
  have hok : ∀ q ∈ trO, envO (E0 xy B) trO q.1 = evF (envO (E0 xy B) trO) q.2.1 * evF (envO (E0 xy B) trO) q.2.2 :=
    envO_ok trO 180 _ trO_ok
  refine WP.seq (WP.mono (runA _ (fun q hq => hok q (List.mem_append_left _ hq)) T0) fun f ⟨Vf, Cf, Kf, Hf⟩ => ?_)
  have fdi : f.gpr .rdi = base := Vf.rdi.trans Se.rdi
  have Sf8 : Scr f base 8192 := ⟨fdi, by rw [Vf.wr, ke.wr]; exact hc.scr.wr, hc.scr.nowrap⟩
  have Sf : Scr f base 24576 := ⟨fdi, by rw [Vf.wr, ke.wr]; exact hS.wr, nw⟩
  have Uef : Unch base VG.Proof.Fe48.X86_64.P521Tree.zTr e.mem f.mem := by
    have := Vf.mem; rw [Se.rdi] at this; exact this
  have Udf : Unch base VG.Proof.Fe48.X86_64.P521Tree.zTr d.mem f.mem := by rw [← em]; exact Uef
  have sf : f.syms = d.syms := Vf.syms'.trans se
  have kaf : KAt base 2560 f.mem := hc.kok.unch Udf (by decide)
  have Tf : HTab base T xy f := HTab.mv he.tab hF (by rw [Vf.rd, ke.rd]) (by rw [Vf.wr, ke.wr]) Udf (by decide) sf
  have dgf : wordsVal f.mem base 3024 10 = B := by rw [Udf.wordsVal (by decide) (by omega)]; exact he.dg
  -- the late leaves of round 0
  refine WP.seq (WP.seq (WP.mono_syms (lateB_ok f 0 (by decide)) fun g0 ⟨⟨gb, g15, g10, gm⟩, kg⟩ sg => ?_))
  have Cg0 : CR base g0 := ⟨Sf8.of_keepRegs kg (by decide), by rw [gm]; exact kaf, by rw [g10 rfl, fdi]; rfl⟩
  have Eg0 : HEnt base T xy B g0 := ⟨HTab.mv Tf hF kg.rd kg.wr (W := []) (by rw [gm]; exact Unch.refl _ _ _)
    (by intro w hw; simp at hw) sg, by rw [gm]; exact dgf⟩
  refine WP.mono (leaf_ok hF Cg0 Eg0 (Sf.of_keepRegs kg (by decide)) (by decide) gb (by rw [g15, fdi]) (by decide)
    (by decide)) fun g hg => ?_
  have gdi : g.gpr .rdi = base := hg.scr.rdi
  -- round 1
  refine WP.seq (WP.seq (WP.mono_syms (late1B_ok g) fun h0 ⟨⟨hb0, h15, hm0⟩, kh0⟩ sh0 => ?_))
  have Ch0 : CR base h0 := hg.cr.next kh0 (by decide) (W := []) (by rw [hm0]; exact Unch.refl _ _ _) (by intro w hw; simp at hw)
  have Eh0 : HEnt base T xy B h0 := ⟨HTab.next24 hg.ent.tab hF kh0 (W := []) (by rw [hm0]; exact Unch.refl _ _ _)
    (by intro w hw; simp at hw) sh0, by rw [hm0]; exact hg.ent.dg⟩
  refine WP.mono (leaf_ok hF Ch0 Eh0 (hg.scr.of_keepRegs kh0 (by decide)) (by decide) hb0 (by rw [h15, gdi]) (by decide)
    (by decide)) fun h hh => ?_
  have hdi' : h.gpr .rdi = base := hh.scr.rdi
  refine WP.mono (kblk_ok h KT (by decide) (by decide)) fun i ⟨i10, im, ki, kki, si, _⟩ => ?_
  have Si : Scr i base 24576 := hh.scr.of_keepRegs ki (by decide)
  have Ugi : Unch base (eW ++ [(8544, 704)]) g0.mem g.mem := hg.unch
  have Uhi : Unch base (eW ++ [(9952, 704)]) h0.mem h.mem := hh.unch
  have Ufi : Unch base ((eW ++ [(8544, 704)]) ++ (eW ++ [(9952, 704)])) f.mem i.mem := by
    rw [im, ← gm]; exact Ugi.trans (by rw [← hm0]; exact Uhi)
  have Udi : Unch base miW d.mem i.mem := (Udf.trans Ufi).cover (by decide)
  -- the products' constants and the late leaves, at `i`
  have hkwi : ∀ j < 60, word i.mem base (KT + 8 * j) = BitVec.ofNat 64 (kwN >>> (64 * j)) := fun j hj => by
    have hw : ∀ w ∈ miW, KT + 8 * j + 8 ≤ w.1 ∨ w.1 + w.2 ≤ KT + 8 * j := by
      intro w hw; simp only [miW, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl <;> (dsimp only; unfold KT; omega)
    rw [Udi.word hw (by unfold KT; omega)]
    exact hkw j hj
  have L0 : LeafAt xy B base i.mem 8544 40 := by
    have : LeafAt xy B base g.mem 8544 40 := hg.leafAt
    rw [im]
    refine this.unch (W := eW ++ [(9952, 704)]) (by rw [← hm0]; exact Uhi) (fun w hw => ?_) (by decide)
    rcases List.mem_append.1 hw with hw | hw
    · have := eW_le w hw; omega
    · rw [List.mem_singleton.1 hw]; decide
  have L1 : LeafAt xy B base i.mem 9952 84 := by rw [im]; exact hh.leafAt
  have Kef : KeepRegs VG.Proof.Fe48.X86_64.Wide.eR e f :=
    ⟨fun r hr => Vf.gpr r (by revert hr; cases r <;> decide), Vf.rd, Vf.wr⟩
  have K : KeepRegs (.rbx :: .r15 :: .r10 :: VG.Proof.Fe48.X86_64.Wide.eR) d i :=
    ((((((ke.mono (by decide)).trans (Kef.mono (by decide))).trans (kg.mono (by decide))).trans (hg.keep.mono (by decide))).trans
      (kh0.mono (by decide))).trans (hh.keep.mono (by decide))).trans (ki.mono (by decide))
  refine ⟨⟨VsL.refl _ _, ctxT Si (by rw [i10, hdi']) hkwi, kki, ?_⟩, hc.scr.of_keepRegs K (by decide),
    hc.kok.unch Udi (by decide), Si, K, Udi, ?_⟩
  · obtain ⟨e1, e2, l1, l2, l3⟩ := trB0_eq
    have hlate := trB0_late
    generalize trKB0.drop 96 = KL at e1 l2 hlate
    generalize trSB0.drop 96 = SL at e2 hlate
    rw [e1, e2]
    have H1 : HoldsW VG.Proof.Fe48.X86_64.P521W.UW 0 11 i trKAe fun i => evF (envO (E0 xy B) trO) (trSAe.getD i []) :=
      holdsW_unch fdi Si.rdi Hf Ufi Sf trKAe_frame
    have H2 : HoldsW VG.Proof.Fe48.X86_64.P521W.UW 0 11 i KL fun e => E0 xy B ((if e < 8 then 80 else 160) + e) := by
      intro e he
      rw [l2] at he
      rw [(hlate e he).1]
      exact lateHd Si.rdi L0 L1 e he
    refine (H1.mk H2).congr fun j hj => ?_
    rw [List.length_append, l1, l2] at hj
    by_cases h96 : j < 96
    · rw [l1]; simp only [h96, ↓reduceIte]
      rw [getD_app_lt _ _ _ (by rw [l3]; exact h96)]
    · rw [l1]; simp only [h96, ↓reduceIte]
      rw [getD_app_ge _ _ _ (by rw [l3]; omega), l3, (hlate (j - 96) (by omega)).2,
        evF_one, low _ (by split <;> omega)]
  · rw [si, hh.syms, sh0, hg.syms, sg, sf]


/-! ## The back: the second products' phase and the conversion -/

open VG.Proof.Fe48.X86_64.P521Tree (trKB0 trSB0 trKBe trSBe trOB TI zTr runB) in
open VG.Impl.Fe48.X86_64.P521Tree (stepsB) in
theorem treeBack_ok {M : Impl.Mont.Mod} (h : VG.Proof.Fe48.X86_64.P521.MP M)
    (htI : (VG.Impl.Fe48.X86_64.P521.toW M).inlineAll = (VG.Impl.Fe48.X86_64.P521.toW M).inline)
    {E : Nat → Fin p} (hok : ∀ q ∈ trOB, E q.1 = evF E q.2.1 * evF E q.2.2) {i : State}
    (hT : TI E i trKB0 trSB0 i) (s8 : Scr i base 8192) (ka : KAt base 2560 i.mem)
    (hM : ModOkW M 8192 p i.mem base) :
    WP isa (.seq (P521C6.steps stepsB).inlineAll (.seq (.block (setR10 KC)) (VG.Impl.Fe48.X86_64.P521.toW M).inlineAll)) i
      fun t => KeepRegs (powClob 9) i t ∧ Unch base (zTr ++ VG.Proof.Fe48.X86_64.P521.wW) i.mem t.mem ∧
        ModOkW M 8192 p t.mem base ∧ (∀ a ∈ [1072, 1144, 1216], wordsVal t.mem base a 9 < p) ∧
        (∀ k < 3, tm base t.mem (1072 + 72 * k) = 2 * evF E (trSBe.getD k [])) := by
  have nw := s8.nowrap
  refine WP.seq (WP.mono_syms (VG.Proof.Fe48.X86_64.P521Tree.runB E hok hT) fun j ⟨Vj, _, _, Hj⟩ yj => ?_)
  have dj : j.gpr .rdi = base := Vj.rdi.trans s8.rdi
  refine WP.seq (WP.mono (vk (by decide) (setR10_ok j KC (by decide))) fun u ⟨⟨⟨u10, um⟩, ku⟩, vu⟩ => ?_)
  have du : u.gpr .rdi = base := (ku.gpr .rdi (by decide)).trans dj
  have Uj : Unch base zTr i.mem j.mem := by rw [← s8.rdi]; exact Vj.mem
  have Uu : Unch base zTr i.mem u.mem := by rw [um]; exact Uj
  have su : Scr u base 8192 := ⟨du, by rw [ku.wr, Vj.wr]; exact s8.wr, nw⟩
  have cu : CR base u := ⟨su, ka.unch Uu (by decide), by rw [u10, dj]; rfl⟩
  have Hu : HoldsW VG.Proof.Fe48.X86_64.P521W.UW 0 11 u trKBe fun idx => evF E (trSBe.getD idx []) :=
    holdsW_vk vu um ((ku.gpr .rdi (by decide))) Hj
  have H4 : ∀ l < 4, HdW VG.Proof.Fe48.X86_64.P521W.UW 0 11 u ⟨0, l, 16777217, 0⟩ (evF E (trSBe.getD l [])) :=
    fun l hl => by
      have := Hu l (by simp only [trKBe, List.length_cons, List.length_nil]; omega)
      rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3) with rfl | rfl | rfl | rfl <;> exact this
  have hMu : ModOkW M 8192 p u.mem base := hM.unch Uu (by rw [h.n, h.mo]; decide) nw
  rw [htI]
  refine WP.mono (VG.Proof.Fe48.X86_64.P521.toW_ok h su hMu (cu.ctx.zs (by decide) (by decide)) (by decide) (VG.Proof.Fe48.X86_64.P521C6.hold4 H4))
    fun t ⟨Ft, Mt, lt, ex, ey, ez⟩ => ?_
  have Kiu : KeepRegs (powClob 9) i u :=
    (⟨fun r hr => Vj.gpr r (by revert hr; cases r <;> decide), Vj.rd, Vj.wr⟩ : KeepRegs (powClob 9) i j).trans
      (ku.mono (by decide))
  refine ⟨Kiu.trans (Ft.keep.mono (by decide)), Uu.trans Ft.unch, Mt, lt, fun k hk => ?_⟩
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
  · exact ex
  · exact ey
  · exact ez


/-! ## The result -/

section Result
attribute [local irreducible] VG.Spec.P521.p

open VG.Proof.Fe48.X86_64.P521Tree (trO trO_ok) in
theorem E_leaf {xy : Nat → Nat → Fin p × Fin p} {B r t l c : Nat} (hr : r < 2) (ht : t < 11) (hl : l < 4) (hc : c < 2) :
    envO (E0 xy B) trO (4 * (22 * r + 2 * t + c) + l) = lv xy B (44 * r + (4 * t + l)) c := by
  rw [envO_low trO 180 _ trO_ok _ (by omega), E0_lt (by omega)]
  have e1 : 44 * ((4 * (22 * r + 2 * t + c) + l) / 4 / 22) + 4 * ((4 * (22 * r + 2 * t + c) + l) / 4 % 22 / 2) +
      (4 * (22 * r + 2 * t + c) + l) % 4 = 44 * r + (4 * t + l) := by omega
  have e2 : (4 * (22 * r + 2 * t + c) + l) / 4 % 2 = c := by omega
  rw [e1, e2]

theorem leaf_pt {xy : Nat → Nat → Fin p × Fin p} {P : Point Cv} (hL : Law Cv)
    (hent : ∀ c < 44, ∀ e < 32, Rep Cv (xy c e).1 (xy c e).2 1 (zmul (hVal 6 2 c e) P)) {B r j : Nat} (hj : j < 44) :
    zmul (hDig B 6 2 j r) P = @Point.affine Cv (lv xy B (44 * r + j) 0) (lv xy B (44 * r + j) 1) := by
  have h := Rep.eq_affine hL (dig_rep (B := B) hent r hj)
  have e1 : (44 * r + j) % 44 = j := by omega
  have e2 : (44 * r + j) / 44 = r := by omega
  rw [h]
  simp only [lv, entJ, sgJ, e1, e2, VG.Proof.Weierstrass.OddComb.sgn, ↓reduceIte, Nat.one_ne_zero]
  rfl

open VG.Proof.Fe48.X86_64.P521Tree (trO) in
/-- The comb's variables' lanes at the start: atom `4 v + j`. -/
def E1 (xy : Nat → Nat → Fin p × Fin p) (B v j : Nat) : Fin p := envO (E0 xy B) trO (4 * v + j)

open VG.Proof.Fe48.X86_64.P521Tree (trO trO_ok trSBe zAt fin_eq) in
open VG.Impl.Fe48.X86_64.P521Tree (prog first comb) in
/-- The comb's statements give `[k]G` at a nonzero scale `W`. -/
theorem treeRes_ok {xy : Nat → Nat → Fin p × Fin p} {P : Point Cv} (h : VG.Proof.Weierstrass.Terms.Half Cv P) (hordP : mul Cv.n P = .infinity)
    (ha : AM3 Cv) (hent : ∀ c < 44, ∀ e < 32, Rep Cv (xy c e).1 (xy c e).2 1 (zmul (hVal 6 2 c e) P))
    {k : Nat} (hk0 : 0 < k) (hk : k < Cv.n) :
    ∃ W : Fe Cv, W ≠ 0 ∧ (∀ i < 3, evF (envO (E0 xy (k + VG.Proof.P521.hc0)) trO) (trSBe.getD i []) =
      [afx (mul k (G Cv)) * W, afy (mul k (G Cv)) * W, W].getD i 0) ∧
      mul k (G Cv) = .affine (afx (mul k (G Cv))) (afy (mul k (G Cv))) := by
  have hZ : ∀ a, zAt a = true → envO (E0 xy (k + VG.Proof.P521.hc0)) trO a = 0 := fun a ha => by
    have : a = 176 ∨ a = 177 ∨ a = 178 := by simp only [zAt, Bool.or_eq_true, beq_iff_eq] at ha; omega
    rw [envO_low trO 180 _ trO_ok _ (by omega)]
    simp only [E0]; split
    · omega
    · simp only [show a ≠ 179 by omega, ↓reduceIte]
  have hO : ∀ q ∈ trO, envO (E0 xy (k + VG.Proof.P521.hc0)) trO q.1 = evF (envO (E0 xy (k + VG.Proof.P521.hc0)) trO) q.2.1 * evF (envO (E0 xy (k + VG.Proof.P521.hc0)) trO) q.2.2 := by exact envO_ok trO 180 _ trO_ok
  have hfin := fin_eq hZ hO
  have hv : ∀ v < 44, VG.Proof.Fe48.X86_64.P384Tree.Val (E1 xy (k + VG.Proof.P521.hc0)) { next := first } v
      (E1 xy (k + VG.Proof.P521.hc0) v) := fun v hv => ⟨hv, fun _ _ => rfl⟩
  have hw := (VG.Proof.Fe48.X86_64.P521Tree.comb_wp hv).2
  have h2 : (2 : Fe Cv) ≠ 0 := fun h => absurd (congrArg Fin.val h) (by decide +kernel)
  have hn : Spec.P521.curve.n = Cv.n := rfl
  have r0 := VG.Proof.Fe48.X86_64.P521Digits.comb_result (C := Cv) h
  have r1 := @r0 hordP ha h2 hn k hk0 hk
  have hT0 : ∀ l < 4, ∀ t < 11, VG.Proof.Fe48.X86_64.P521Tree.LP (VG.Proof.Fe48.X86_64.P521Tree.TV.o0 (E1 xy (k + VG.Proof.P521.hc0))) l t =
      zmul (VG.Proof.Weierstrass.Terms.wsum (k + VG.Proof.P521.hc0) (VG.Proof.Fe48.X86_64.P521Digits.W.leaf l 0 t)) P := by
    intro l hl t ht
    simp only [VG.Proof.Fe48.X86_64.P521Tree.LP, VG.Proof.Fe48.X86_64.P521Tree.TV.o0, E1]
    rw [show 4 * (2 * t) + l = 4 * (22 * 0 + 2 * t + 0) + l by omega,
      show 4 * (2 * t + 1) + l = 4 * (22 * 0 + 2 * t + 1) + l by omega, E_leaf (by decide) ht hl (by decide),
      E_leaf (by decide) ht hl (by decide), VG.Proof.Fe48.X86_64.P521Digits.wsum_leaf, Nat.add_comm l]
    exact (leaf_pt h.law hent (by omega)).symm
  have hT1 : ∀ l < 4, ∀ t < 11, VG.Proof.Fe48.X86_64.P521Tree.LP (VG.Proof.Fe48.X86_64.P521Tree.TV.o1 (E1 xy (k + VG.Proof.P521.hc0))) l t =
      zmul (VG.Proof.Weierstrass.Terms.wsum (k + VG.Proof.P521.hc0) (VG.Proof.Fe48.X86_64.P521Digits.W.leaf l 1 t)) P := by
    intro l hl t ht
    simp only [VG.Proof.Fe48.X86_64.P521Tree.LP, VG.Proof.Fe48.X86_64.P521Tree.TV.o1, E1]
    rw [show 4 * (2 * (11 + t)) + l = 4 * (22 * 1 + 2 * t + 0) + l by omega,
      show 4 * (2 * (11 + t) + 1) + l = 4 * (22 * 1 + 2 * t + 1) + l by omega, E_leaf (by decide) ht hl (by decide),
      E_leaf (by decide) ht hl (by decide), VG.Proof.Fe48.X86_64.P521Digits.wsum_leaf, Nat.add_comm l]
    exact (leaf_pt h.law hent (by omega)).symm
  have r3 := r1 (E₀ := E1 xy (k + VG.Proof.P521.hc0))
  have r4 := r3 hT0
  have r5 := r4 hT1
  refine Exists.elim r5 fun W hWa => ?_
  have hw' : ∀ i < 4, VG.Proof.Fe48.X86_64.P384Tree.run (E1 xy (k + VG.Proof.P521.hc0)) prog.1 prog.2 i =
      VG.Proof.Fe48.X86_64.P521Tree.TV.fin (E1 xy (k + VG.Proof.P521.hc0)) i := by
    unfold prog
    generalize comb.run { next := first } = c at hw
    exact hw.val
  refine ⟨W, hWa.1, fun i hi => ?_, hWa.2.2⟩
  exact (hfin i hi).trans ((hw' i (by omega)).trans (hWa.2.1 i hi))



/-! ## The whole comb -/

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

/-- What the comb writes. -/
def fW24 : List (Nat × Nat) := Comb.fW ++ [(3328, 4480), (8192, 16384)]

open VG.Impl.Fe48.X86_64.P521Tree (combCode late stepsA stepsB) in
theorem treeComb_ok {M : Impl.Mont.Mod} (h : VG.Proof.Fe48.X86_64.P521.MP M)
    (htI : (VG.Impl.Fe48.X86_64.P521.toW M).inlineAll = (VG.Impl.Fe48.X86_64.P521.toW M).inline)
    {T : Addr} {xy : Nat → Nat → Fin p × Fin p} {P : Point Cv} {s : State} (hs : Scr s base 8192)
    (hS : Scr s base 24576) (hF : Far24 base T 202752) (hM : ModOkW M 8192 p s.mem base) (hT : HTab base T xy s)
    (hH : VG.Proof.Weierstrass.Terms.Half Cv P) (hordP : mul Cv.n P = .infinity) (ha : AM3 Cv)
    (hent : ∀ c < 44, ∀ e < 32, Rep Cv (xy c e).1 (xy c e).2 1 (zmul (hVal 6 2 c e) P))
    {k : Nat} (hk : wordsVal s.mem base 2296 9 = k) :
    WP isa (combCode M).inlineAll s fun t => KeepRegs (powClob 9) s t ∧ Unch base fW24 s.mem t.mem ∧
      ModOkW M 8192 p t.mem base ∧ (∀ a ∈ [1072, 1144, 1216], wordsVal t.mem base a 9 < p) ∧
      (0 < k → k < Cv.n → Rep Cv (tm base t.mem 1072) (tm base t.mem 1144) (tm base t.mem 1216) (mul k (G Cv))) := by
  have nw := hS.nowrap
  have hc : c0 = VG.Proof.P521.hc0 := rfl
  have e : (combCode M).inlineAll = .seq (.block P521Tree.init) (.seq P521Tree.leaves.inlineAll
      (.seq (.block [.alu .add .rbx (.imm 4), .mov32 .r13 (.imm 10)]) (.seq P521Tree.leaves.inlineAll
      (.seq (.block (setR10 KT ++ VG.Impl.Fe48.X86_64.LanesK.kInit)) (.seq (P521C6.steps stepsA).inlineAll
      (.seq (late 0).inlineAll (.seq (late 1).inlineAll (.seq (.block (setR10 KT ++ VG.Impl.Fe48.X86_64.LanesK.kInit))
      (.seq (P521C6.steps stepsB).inlineAll (.seq (.block (setR10 KC)) (VG.Impl.Fe48.X86_64.P521.toW M).inlineAll)))))))))) := by
    rfl
  rw [e]
  refine wpUnder (fun _ h => wpUnder (fun _ h => wpAssoc h) (wpAssoc h)) (wpAssoc ?_)
  refine WP.seq (WP.mono (treeFront_ok hs hS hF hT (B := k + VG.Proof.P521.hc0) (by rw [hk, hc])) fun d ⟨cd, hed, Sd, hLd, cwd, kwd, kd, Ud, _⟩ => ?_)
  refine wpUnder (fun _ h => wpUnder (fun _ h => wpUnder (fun _ h => wpAssoc h) (wpAssoc h)) (wpAssoc h)) (wpAssoc ?_)
  refine WP.seq (WP.mono (treeMid_ok hF cd hed Sd hLd cwd kwd) fun i ⟨Ti, si, kai, _, ki, Ui, _⟩ => ?_)
  have Udi : Unch base (frW ++ miW) s.mem i.mem := Ud.trans Ui
  refine WP.mono (treeBack_ok h htI (fun q hq => envO_ok _ 180 _ VG.Proof.Fe48.X86_64.P521Tree.trO_ok q
      (List.mem_append_right _ hq)) Ti si kai (hM.unch Udi (by rw [h.n, h.mo]; decide) hs.nowrap))
    fun t ⟨Kt, Ut, Mt, Lt, Rt⟩ => ?_
  refine ⟨((kd.mono (by decide)).trans (ki.mono (by decide))).trans Kt, (Udi.trans Ut).cover (by decide), Mt, Lt,
    fun hk0 hkn => ?_⟩
  refine Exists.elim (treeRes_ok hH hordP ha hent hk0 hkn) fun W hWa => ?_
  have ex : (tm base t.mem 1072: Fe Cv) = (2 : Fe Cv) * (afx (mul k (G Cv)) * W) :=
    (Rt 0 (by decide)).trans (congrArg (fun x => 2 * x) (hWa.2.1 0 (by decide)))
  have ey : (tm base t.mem 1144: Fe Cv) = (2 : Fe Cv) * (afy (mul k (G Cv)) * W) :=
    (Rt 1 (by decide)).trans (congrArg (fun x => 2 * x) (hWa.2.1 1 (by decide)))
  have ez : (tm base t.mem 1216: Fe Cv) = (2 : Fe Cv) * W :=
    (Rt 2 (by decide)).trans (congrArg (fun x => 2 * x) (hWa.2.1 2 (by decide)))
  have hr := VG.Proof.Fe48.X86_64.P521C6.rep2 hH.law (fun h => absurd (congrArg Fin.val h) (by decide +kernel)) hWa.1
    ex ey ez rfl rfl
  rw [hWa.2.2]
  exact hr

end Result

end VG.Proof.Fe48.X86_64.P521.HComb
