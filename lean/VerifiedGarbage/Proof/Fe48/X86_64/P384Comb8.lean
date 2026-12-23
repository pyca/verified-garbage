module

public import VerifiedGarbage.Proof.Fe48.X86_64.P384CombStep
public import VerifiedGarbage.Proof.Fe48.X86_64.P384Comb
public import VerifiedGarbage.Impl.Fe48.X86_64.P384Comb8
import VerifiedGarbage.Proof.Fe48.X86_64.P384Step4
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.CallLay
import VerifiedGarbage.Proof.Weierstrass.X86_64.Copy
import VerifiedGarbage.Proof.Weierstrass.X86_64.AddConst

/-! # P-384's comb of four lanes on x86-64 with AVX512_IFMA: `[k]G`

`Impl/Fe48/X86_64/P384Comb8.lean`'s `comb`: the set-up (`init8_ok`), the items of the comb step with only its
working space writable (`items_code`, `P384CombStep.lean`), the result into registers (`fin8_ok`), and the
conversion to `R` (`toR8_ok`).
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.P384.Comb8

open VG VG.X86_64
open VG.Proof.Weierstrass VG.Proof.Weierstrass.X86_64
open VG.Impl.Fe48.X86_64 VG.Impl.Fe48.X86_64.P384.Comb8
open VG.Proof.Mont VG.Proof.Mont.X86_64
open VG.Proof.Fe48.X86_64 VG.Proof.P256.X86_64.Ifma
open VG.Spec.P384 (p)

variable {base : Addr}

/-! ## The set-up -/

theorem ptr8_ok (s : State) : WP isa (.block [.mov .r10 (.reg .rdi), .alu .add .r10 (.imm (BitVec.ofNat 32 KI)),
    .leaSym .r9 "VG_P384_COMB8", .mov .r11 (.reg .rdi), .alu .add .r11 (.imm (BitVec.ofNat 32 BOFF)),
    .alu .add .rdi (.imm (BitVec.ofNat 32 WIN))]) s fun t =>
    (t.gpr .r10 = s.gpr .rdi + BitVec.ofNat 64 1760 ∧ t.gpr .r9 = s.syms "VG_P384_COMB8" ∧
      t.gpr .r11 = s.gpr .rdi + BitVec.ofNat 64 1696 ∧ t.gpr .rdi = s.gpr .rdi + BitVec.ofNat 64 2240 ∧ t.mem = s.mem) ∧
      KeepRegs [.r10, .r9, .r11, .rdi] s t := by
  refine wpk _ ?_ rfl
  have i1 : (BitVec.ofNat 32 KI).signExtend 64 = BitVec.ofNat 64 1760 := by decide
  have i2 : (BitVec.ofNat 32 BOFF).signExtend 64 = BitVec.ofNat 64 1696 := by decide
  have i3 : (BitVec.ofNat 32 WIN).signExtend 64 = BitVec.ofNat 64 2240 := by decide
  xrun [i1, i2, i3]
  all_goals rfl

/-- What the set-up writes. -/
def initW : List (Nat × Nat) := [(1696, 56), (1760, 240)]

theorem init8_ok {s : State} (hs : Scr s base 8192) :
    WP isa (.block init) s fun t =>
      wordsVal t.mem base BOFF 7 = wordsVal s.mem base 1552 6 + P384.HComb.c0 ∧ wordsVal t.mem base KI 30 = P384.knum ∧
      t.gpr .rdi = base + BitVec.ofNat 64 2240 ∧ t.gpr .r10 = base + BitVec.ofNat 64 1760 ∧
      t.gpr .r9 = s.syms "VG_P384_COMB8" ∧ t.gpr .r11 = base + BitVec.ofNat 64 1696 ∧ t.syms = s.syms ∧
      KeepRegs [.rax, .r8, .r10, .r9, .r11, .rdi] s t ∧ Unch base initW s.mem t.mem := by
  have hn := hs.nowrap
  unfold init
  simp only [List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono_syms (addConst_ok hs (n := 6) (src := 1552) (dst := BOFF) (c := P384.HComb.c0) (by decide) (by decide)
    (by decide) (Or.inl (by decide)) HComb4.c0_lt7 (HComb4.k_c0 (wordsVal_lt s.mem base 1552 6))) fun a ⟨av, ka, Oa⟩ sa => ?_
  have ha := hs.of_keepRegs ka (by decide)
  rw [WP.block_append_iff]
  refine WP.mono_syms (setConst_ok ha (n := 30) (o := KI) (x := P384.knum) (by decide) (by decide +kernel))
    fun b ⟨bv, kb, Ob⟩ sb => ?_
  have hb := ha.of_keepRegs kb (by decide)
  refine WP.mono_syms (ptr8_ok b) fun t ⟨⟨t10, t9, t11, tdi, tm⟩, kt⟩ sy => ?_
  refine ⟨?_, by rw [tm]; exact bv, by rw [tdi, hb.rdi], by rw [t10, hb.rdi], by rw [t9, sb, sa], by rw [t11, hb.rdi],
    by rw [sy, sb, sa], ((ka.mono (by decide)).trans (kb.mono (by decide))).trans (kt.mono (by decide)),
    by rw [tm]; exact (Oa.unch.trans Ob.unch).cover (by decide)⟩
  rw [tm, Ob.unch.wordsVal (by decide) (by unfold BOFF; omega)]
  exact av

/-! ## The tables -/

theorem flatMap_len {α : Type} (f : Nat → List α) (m : Nat) (hf : ∀ i, (f i).length = m) :
    ∀ n, ((List.range n).flatMap f).length = m * n
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.flatMap_append, List.length_append, flatMap_len f m hf n, List.flatMap_singleton, hf,
      Nat.mul_succ]

theorem flatMap_getD {α : Type} (f : Nat → List α) (m : Nat) (hf : ∀ i, (f i).length = m) (d : α) :
    ∀ n i j, i < n → j < m → ((List.range n).flatMap f).getD (m * i + j) d = (f i).getD j d
  | 0, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, i, j, hi, hj => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    have hl := flatMap_len f m hf n
    by_cases e : i < n
    · have hlt : m * i + j < m * n := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _)
        (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ e)
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hl]; exact hlt), ← List.getD_eq_getElem?_getD]
      exact flatMap_getD f m hf d n i j e hj
    · obtain rfl : i = n := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hl]; exact Nat.le_add_right _ _), hl,
        Nat.add_sub_cancel_left, ← List.getD_eq_getElem?_getD]

/-- The tables' words by columns: table `c`, column `l`, entry `e`. -/
theorem cols_getD (tbl : List (List (Nat × Nat))) {c l e : Nat} (hc : c < 8) (hl : l < 16) (he : e < 32) :
    (cols tbl).getD (512 * c + (32 * l + e)) 0 =
      limb (if l < 8 then (combAt tbl c e).1 else (combAt tbl c e).2) (l % 8) := by
  unfold cols
  rw [flatMap_getD _ 512 (fun _ => by rw [flatMap_len _ 32 (fun _ => by simp) 16]) 0 8 c _ hc (by omega),
    flatMap_getD _ 32 (fun _ => by simp) 0 16 l e hl he, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range he]
  rfl

theorem cols_len : (cols Impl.P384.hcomb68).length = 4096 :=
  flatMap_len _ 512 (fun _ => by rw [flatMap_len _ 32 (fun _ => by simp) 16]) 8

theorem words_len : words.length = 4096 + 112 := by
  unfold words; rw [List.length_map, List.length_append, cols_len]; rfl

theorem words_cols {i : Nat} (hi : i < 4096) : words.getD i 0 = BitVec.ofNat 64 ((cols Impl.P384.hcomb68).getD i 0) := by
  have hl : (cols Impl.P384.hcomb68).length = 4096 :=
    flatMap_len _ 512 (fun _ => by rw [flatMap_len _ 32 (fun _ => by simp) 16]) 8
  unfold words
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_append_left (by rw [hl]; exact hi),
    List.getD_eq_getElem?_getD]
  cases (cols Impl.P384.hcomb68)[i]? <;> rfl

theorem words_consts {i : Nat} (hi : i < 112) :
    words.getD (4096 + i) 0 = BitVec.ofNat 64 ((P384.CombSel.consts Spec.P384.p).getD i 0) := by
  have hl : (cols Impl.P384.hcomb68).length = 4096 :=
    flatMap_len _ 512 (fun _ => by rw [flatMap_len _ 32 (fun _ => by simp) 16]) 8
  unfold words
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_append_right (by rw [hl]; omega), hl,
    Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD]
  cases (P384.CombSel.consts Spec.P384.p)[i]? <;> rfl

/-- `VG_P384_COMB8` in memory, readable and apart from the working space. -/
structure Tab8 (base T : Addr) (s : State) : Prop where
  sym : s.syms "VG_P384_COMB8" = T
  mem : TblMem s T words
  far : ∀ i < words.length, ∀ b < 8, 8192 ≤ ofs base (T + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 b)

theorem tab_ok {m : Mem} {T : Addr} (h : ∀ i < words.length, m.readW (T + BitVec.ofNat 64 (8 * i)) 64 = words.getD i 0) :
    CombStep.TabOk m T Impl.P384.hcomb68 := by
  intro c hc e he j hj
  have hw (i : Nat) (hi : i < 4096) : m.readW (T + BitVec.ofNat 64 (8 * i)) 64 =
      BitVec.ofNat 64 ((cols Impl.P384.hcomb68).getD i 0) := by
    rw [h i (by rw [words_len]; omega), words_cols hi]
  constructor
  · rw [show 4096 * c + (256 * j + 8 * e) = 8 * (512 * c + (32 * j + e)) by omega, hw _ (by omega),
      cols_getD _ hc (by omega) he, Nat.mod_eq_of_lt hj]
    simp only [hj, ↓reduceIte]; rfl
  · rw [show 4096 * c + (256 * (8 + j) + 8 * e) = 8 * (512 * c + (32 * (8 + j) + e)) by omega, hw _ (by omega),
      cols_getD _ hc (by omega) he, show (8 + j) % 8 = j by omega]
    simp only [show ¬ 8 + j < 8 by omega, ↓reduceIte]; rfl

theorem tab_lt : ∀ c < 8, ∀ e < 32, (combAt Impl.P384.hcomb68 c e).1 < p ∧
    (combAt Impl.P384.hcomb68 c e).2 < p := by
  decide +kernel

/-! ## The items, with only their working space writable -/

open VG.Proof.Fe48.X86_64.P384Tree (IStep iCode iCode_eq IInv parI UI itemsC iSlots iVals PStep.code_noCalls)
open VG.Impl.Fe48.X86_64.P384 (carI sqrI car2I mulI car2Z mulZ)

theorem iCode_noCalls (al pS : Nat) (sq ml mz : List Instr) : ∀ l : List IStep, (iCode al pS sq ml mz l).noCalls = true
  | [] => rfl
  | [c] => by cases c <;> first | rfl | exact PStep.code_noCalls _ _ _ _ _
  | c :: c' :: l => by
    rw [iCode, Code.noCalls, iCode_noCalls al pS sq ml mz (c' :: l), Bool.and_true]
    · cases c <;> first | rfl | exact PStep.code_noCalls _ _ _ _ _
    · exact List.cons_ne_nil _ _

theorem items_noCalls : (P384Tree.itemsCode 0 32 (carI ++ sqrI) (car2I ++ mulI) (car2Z ++ mulZ) P384Tree.slotItems.1).noCalls =
    true := by
  rw [← iCode_eq]; exact iCode_noCalls _ _ _ _ _ _

/-- An offset from `base + c`, from the offset from `base`. -/
theorem ofs_shift (x base : Addr) {c : Nat} (hc : c < 2 ^ 64) :
    ofs (base + BitVec.ofNat 64 c) x = (ofs base x + (2 ^ 64 - c)) % 2 ^ 64 := by
  unfold ofs
  rw [Offset.sub_add_eq, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc]
  omega

theorem ofs_off (base : Addr) {a : Nat} (ha : a < 2 ^ 64) : ofs base (base + BitVec.ofNat 64 a) = a := by
  unfold ofs; exact Mem.sub_ofNat_toNat base ha

/-- The working space of the items, from the start of their slots. -/
def winR (base : Addr) : Region := ⟨base + BitVec.ofNat 64 2240, 5920⟩

theorem unch_of_frame {m m' : Mem} (h : Frame [winR base] m m') :
    Unch base [(2240, 5920)] m m' := fun x hx => h x fun r hr => by
  simp only [List.mem_singleton] at hr
  simp only [List.mem_singleton, forall_eq] at hx
  unfold ofs at hx
  subst hr
  simp only [winR, Region.Contains]
  have := ofs_shift x base (c := 2240) (by decide)
  unfold ofs at this
  rw [this]
  have := (x - base).isLt
  omega

theorem ctxI {s : State} (hwr : (⟨base, 8192⟩ : Region) ∈ s.rd)
    (hdi : s.gpr .rdi = base + BitVec.ofNat 64 2240) (h10 : s.gpr .r10 = base + BitVec.ofNat 64 1760)
    (hW : s.wr = [winR base])
    (hk : ∀ i < 30, s.mem.readW (base + BitVec.ofNat 64 1760 + BitVec.ofNat 64 (8 * i)) 64 =
      BitVec.ofNat 64 (VG.Proof.Fe48.X86_64.P384.kwLit.getD i 0)) : Ctx parI s where
  win d hd := by
    have hd : d + 32 ≤ 5920 := hd
    rw [hW, hdi]; exact ⟨_, List.mem_singleton_self _, Offset.contains_base _ hd (by omega)⟩
  small := by decide
  rd b d _ _ h := absurd h (by show ¬ d + 32 ≤ 0; omega)
  sep b d _ _ h := absurd h (by show ¬ d + 32 ≤ 0; omega)
  crd d hd := by
    have hd : d + 32 ≤ 240 := hd
    show InRegions _ (s.gpr .r10 + _) 32
    rw [h10, Offset.add_add]
    exact ⟨_, List.mem_append_left _ hwr, Offset.contains_base _ (by omega) (by omega)⟩
  csep d hd z hz := by
    have hd : d + 32 ≤ 240 := hd
    simp only [parI, List.mem_singleton] at hz
    subst hz
    show Mem.Sep (s.gpr .r10 + _) 32 (s.gpr .rdi + _) 32
    rw [h10, hdi, Offset.add_add, Offset.add_add]
    exact Offset.sep _ (.inl (by omega)) (by omega) (by omega)
  cst i hi := by
    show s.mem.readW (s.gpr .r10 + _) 64 = _
    rw [h10]; exact hk i hi
  cb := by decide

open VG.Proof.Fe48.X86_64.P384.CombStep (xS)

theorem items8_ok {t : State} {T : Addr} (hn : base.toNat + 8192 ≤ 2 ^ 64) (hwr : (⟨base, 8192⟩ : Region) ∈ t.wr)
    (hdi : t.gpr .rdi = base + BitVec.ofNat 64 2240) (h10 : t.gpr .r10 = base + BitVec.ofNat 64 1760)
    (h9 : t.gpr .r9 = T) (h11 : t.gpr .r11 = base + BitVec.ofNat 64 1696)
    (hk : ∀ i < 30, t.mem.readW (base + BitVec.ofNat 64 1760 + BitVec.ofNat 64 (8 * i)) 64 =
      BitVec.ofNat 64 (VG.Proof.Fe48.X86_64.P384.kwLit.getD i 0))
    (hTM : TblMem t T words)
    (hfar : ∀ i < words.length, ∀ b < 8, 8192 ≤ ofs base (T + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 b)) :
    WP isa (P384Tree.itemsCode 0 32 (carI ++ sqrI) (car2I ++ mulI) (car2Z ++ mulZ) P384Tree.slotItems.1) t fun u =>
      u.rd = t.rd ∧ u.wr = t.wr ∧ Unch base [(2240, 5920)] t.mem u.mem ∧ (∀ r, r ∉ pClob → u.gpr r = t.gpr r) ∧
      SHolds 0 8 u 32 (iSlots UI itemsC)
        (iVals (xS t.mem (base + BitVec.ofNat 64 1696) Impl.P384.hcomb68) (fun _ _ => (0 : Fin p)) itemsC) := by
  have hin : InRegions t.wr (base + BitVec.ofNat 64 2240) 5920 :=
    ⟨_, hwr, Offset.contains_base base (by omega) (by omega)⟩
  have hTr : ∀ off l, off + l ≤ 8 * words.length →
      InRegions ((t.rd ++ t.wr) ++ [winR base]) (T + BitVec.ofNat 64 off) l := fun off l hl => by
    obtain ⟨r, hr, hc⟩ := CallLay.inRegions_sub hTM.rd hl (by rw [words_len]; decide)
    exact ⟨r, List.mem_append_left _ hr, hc⟩
  have hcl : parI.cst.length = 30 := by decide
  let s₀ := t.withRegions (t.rd ++ t.wr) [winR base]
  have h0 : IInv parI 32 s₀ s₀ UI (fun _ _ => (0 : Fin p)) := by
    refine ⟨⟨ctxI (List.mem_append_right _ hwr) hdi h10 rfl hk, fun _ _ => rfl, rfl, rfl, ⟨fun i us hi => ?_⟩⟩,
      Unch.refl _ _ _⟩
    simp only [UI, List.getElem?_replicate] at hi
    split at hi <;> cases hi
  refine regionModel.wp_narrow (r := t.rd ++ t.wr) (w := [winR base])
    (CombStep.items_code (s₀ := s₀) (A := base + BitVec.ofNat 64 1696) (T := T) (tbl := Impl.P384.hcomb68)
      (by rw [State.withRegions_wr, State.withRegions_gpr, hdi]; rfl) h11 h9
      ⟨_, List.mem_append_left _ (List.mem_append_right _ hwr), Offset.contains_base base (by omega) (by omega)⟩
      (hTr 32768 896 (by simp [words_len]))
      (fun i hi => by
        rw [Offset.add_add, show P384.CombSel.tablesSize + 8 * i = 8 * (4096 + i) by unfold P384.CombSel.tablesSize; omega]
        exact (hTM.val _ (by rw [words_len]; omega)).trans (words_consts hi))
      (by have := hTr 0 32768 (by simp [words_len]); rwa [show T + BitVec.ofNat 64 0 = T by simp] at this)
      (fun i hi => by
        have := hfar (i / 8) (by rw [words_len]; omega) (i % 8) (Nat.mod_lt _ (by decide))
        rw [Offset.add_add, Nat.div_add_mod] at this
        rw [State.withRegions_gpr, hdi, ofs_shift _ _ (by decide)]
        have := (T + BitVec.ofNat 64 i - base).isLt
        unfold ofs at *
        show 5920 ≤ _
        omega)
      (fun i hi => by
        rw [State.withRegions_gpr, hdi, ofs_shift _ _ (by decide), Offset.add_add, ofs_off _ (by omega)]
        show 5920 ≤ _
        omega)
      (tab_ok hTM.val) tab_lt
      (fun o ho i hi => by
        rw [hcl] at hi
        show Mem.Sep (t.gpr .r10 + _) 8 (t.gpr .rdi + BitVec.ofNat 64 (poff 0 (32 + 8 * o))) (32 * 8)
        rw [h10, hdi, Offset.add_add, Offset.add_add]
        exact Offset.sep _ (.inl (by unfold poff; omega)) (by omega) (by unfold poff; omega))
      h0)
    (Covers.append_left (Covers.refl _) (Covers.right (Covers.one hin))) (Covers.one hin)
    (Code.noFrames_of_noCalls items_noCalls) (.inl items_noCalls) fun _ u _ rdu wru fu hP => ?_
  have hs := hP.1.sl
  have e1 : parI.al = 0 := rfl
  have e2 : s₀.mem = t.mem := rfl
  rw [e1, e2] at hs
  exact ⟨rdu, wru, unch_of_frame fu, fun r hr => hP.1.gpr r hr, SHolds.congr (s := regionModel.withRegions u (t.rd ++ t.wr) [winR base]) (t := u) (fun _ _ _ _ _ _ _ => by rw [pl_slotA _ _ (by omega), pl_slotA _ _ (by omega)]; rfl) hs⟩

end VG.Proof.Fe48.X86_64.P384.Comb8
