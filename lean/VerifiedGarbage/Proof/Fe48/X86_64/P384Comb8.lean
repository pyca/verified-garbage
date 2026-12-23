module

public import VerifiedGarbage.Proof.Fe48.X86_64.P384CombStep
public import VerifiedGarbage.Proof.Fe48.X86_64.P384Comb
public import VerifiedGarbage.Impl.Fe48.X86_64.P384Comb8
import VerifiedGarbage.Proof.Framework.X86_64.Avx512
import VerifiedGarbage.Proof.Framework.X86_64.Reduce
import VerifiedGarbage.Proof.Mont.WordsCanonical
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.CallLay
import VerifiedGarbage.Proof.Weierstrass.X86_64.Copy
import VerifiedGarbage.Proof.Weierstrass.X86_64.AddConst
import VerifiedGarbage.Proof.P384.HComb68
public import VerifiedGarbage.Proof.P384.HComb
import VerifiedGarbage.Proof.Framework.PowLit
import VerifiedGarbage.Proof.P384.Order

-- separate module: the comb's whole proof (several minutes), built in parallel with the signature's other modules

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

theorem c0_lt : P384.HComb.c0 < 2 ^ (64 * 6) := by decide +kernel
theorem pow_c : 2 * 2 ^ (64 * 6) ≤ 2 ^ (64 * (6 + 1)) := by decide +kernel
theorem c0_lt7 : P384.HComb.c0 < 2 ^ (64 * (6 + 1)) := by decide +kernel
theorem k_c0 {w : Nat} (hw : w < 2 ^ (64 * 6)) : w + P384.HComb.c0 < 2 ^ (64 * (6 + 1)) := by
  have h1 := c0_lt
  have h2 := pow_c
  generalize 2 ^ (64 * 6) = P at *
  generalize 2 ^ (64 * (6 + 1)) = Q at *
  omega

theorem ptr4_ok (s : State) : WP isa (.block [.mov .r10 (.reg .rdi), .alu .add .r10 (.imm (BitVec.ofNat 32 P384.Comb.KC))]) s fun t =>
    (t.gpr .r10 = s.gpr .rdi + BitVec.ofNat 64 3296 ∧ t.mem = s.mem) ∧ KeepRegs [.r10] s t := by
  refine wpk _ ?_ rfl
  have i1 : (BitVec.ofNat 32 P384.Comb.KC).signExtend 64 = BitVec.ofNat 64 3296 := by decide
  xrun [i1]

/-- Words from a number. -/
theorem words_of {m : Mem} {o n x : Nat} (h : wordsVal m base o n = x) {i : Nat} (hi : i < n) :
    Mont.word m base (o + 8 * i) = BitVec.ofNat 64 (x / 2 ^ (64 * i) % 2 ^ 64) := by
  apply BitVec.eq_of_toNat_eq
  rw [← wordsVal_word (o := o) hi, h, BitVec.toNat_ofNat, Nat.mod_mod]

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

theorem mov14_ok (s : State) : WP isa (.block [.mov .r14 (.reg .rsi)]) s fun t =>
    (t.gpr .r14 = s.gpr .rsi ∧ t.mem = s.mem ∧ t.syms = s.syms) ∧ KeepRegs [.r14] s t := by
  refine wpk _ ?_ rfl
  xrun []
  all_goals rfl

theorem movsi_ok (s : State) : WP isa (.block [.mov .rsi (.reg .r14)]) s fun t =>
    (t.gpr .rsi = s.gpr .r14 ∧ t.mem = s.mem ∧ t.syms = s.syms) ∧ KeepRegs [.rsi] s t := by
  refine wpk _ ?_ rfl
  xrun []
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
    (by decide) (Or.inl (by decide)) c0_lt7 (k_c0 (wordsVal_lt s.mem base 1552 6))) fun a ⟨av, ka, Oa⟩ sa => ?_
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

/-! ## The result into registers -/

theorem res_ok (s : State) : WP isa (.block [.mov .rdx (.reg .rdi), .alu .add .rdx (.imm (BitVec.ofNat 32 RES))]) s fun t =>
    (t.gpr .rdx = s.gpr .rdi + BitVec.ofNat 64 5376 ∧ t.mem = s.mem) ∧ KeepRegs [.rdx] s t := by
  refine wpk _ ?_ rfl
  have i1 : (BitVec.ofNat 32 RES).signExtend 64 = BitVec.ofNat 64 5376 := by decide
  xrun [i1]

theorem back_ok (s : State) : WP isa (.block [.alu .sub .rdi (.imm (BitVec.ofNat 32 WIN))]) s fun t =>
    (t.gpr .rdi = s.gpr .rdi - BitVec.ofNat 64 2240 ∧ t.mem = s.mem) ∧ KeepRegs [.rdi] s t := by
  refine wpk _ ?_ rfl
  have i1 : (BitVec.ofNat 32 WIN).signExtend 64 = BitVec.ofNat 64 2240 := by decide
  xrun [i1]

theorem fin8_ok {u : State} {X : Nat → Nat → Fin p} {US : List (Option (List Nat))} {us : List Nat}
    (hn : base.toNat + 8192 ≤ 2 ^ 64) (hwr : (⟨base, 8192⟩ : Region) ∈ u.wr) (hdi : u.gpr .rdi = base + BitVec.ofNat 64 2240)
    (hS : SHolds 0 8 u 32 US X) (h21 : US[21]? = some (some us)) :
    WP isa (.block fin) u fun v => P384.Comb.CR base v ∧ (∀ k < 4, Hd 0 8 v ⟨0, k, us.getD k 0⟩ (X 21 k)) ∧
      KeepRegs [.rdx, .rdi, .rax, .r10] u v ∧ Unch base [(3296, 240)] u.mem v.mem := by
  unfold fin
  simp only [List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (res_ok u) fun a ⟨⟨adx, am⟩, ka⟩ => ?_
  rw [WP.block_append_iff]
  have hin : ∀ j < 8, InRegions (a.rd ++ a.wr) (a.gpr .rdx + BitVec.ofNat 64 (32 * j)) 32 := fun j hj => by
    rw [adx, hdi, Offset.add_add, Offset.add_add, ka.rd, ka.wr]
    exact ⟨_, List.mem_append_right _ hwr, Offset.contains_base _ (by omega) (by omega)⟩
  refine WP.mono (VG.Proof.Fe48.X86_64.ldV_ok 8 (by decide) hin) fun b hb => ?_
  have hd : ∀ k < 4, Hd 0 8 b ⟨0, k, us.getD k 0⟩ (X 21 k) := by
    refine VG.Proof.Fe48.X86_64.ldV_hd (pS := 32) (n := 8) (i := 21) (by decide) ?_ h21 (by decide) ?_ hb
    · rw [adx, ka.gpr .rdi (by decide)]; rfl
    · exact SHolds.congr (s := u) (t := a) (fun _ _ _ _ _ _ _ => by
        rw [pl_slotA _ _ (by omega), pl_slotA _ _ (by omega), am, ka.gpr _ (by decide)]) hS
  have bg : b.gpr = a.gpr := by rw [← hb.vm]; rfl
  have brd : b.rd = a.rd ∧ b.wr = a.wr := by rw [← hb.vm]; exact ⟨rfl, rfl⟩
  have kb : KeepRegs [] a b := ⟨fun r _ => by rw [bg], brd.1, brd.2⟩
  have hR : WP isa (.block ([.alu .sub .rdi (.imm (BitVec.ofNat 32 WIN))] ++ (Impl.Weierstrass.X86_64.setConst 30 P384.Comb.KC P384.knum ++
      [.mov .r10 (.reg .rdi), .alu .add .r10 (.imm (BitVec.ofNat 32 P384.Comb.KC))]))) b fun v =>
      P384.Comb.CR base v ∧ KeepRegs [.rdi, .rax, .r10] b v ∧ Unch base [(3296, 240)] b.mem v.mem := by
    rw [WP.block_append_iff]
    refine WP.mono (back_ok b) fun c ⟨⟨cdi, cm⟩, kc⟩ => ?_
    have hc : Scr c base 8192 := ⟨by rw [cdi, bg, ka.gpr _ (by decide), hdi, BitVec.add_sub_cancel], by rw [kc.wr, brd.2, ka.wr]; exact hwr, hn⟩
    rw [WP.block_append_iff]
    refine WP.mono (setConst_ok hc (n := 30) (o := P384.Comb.KC) (x := P384.knum) (by decide) (by decide +kernel))
      fun d ⟨dv, kd, Od⟩ => ?_
    have hd' := hc.of_keepRegs kd (by decide)
    refine WP.mono (ptr4_ok d) fun e ⟨⟨e10, em⟩, ke⟩ => ?_
    refine ⟨⟨hd'.of_keepRegs ke (by decide), by rw [em]; exact P384.kok_of dv, by rw [e10, hd'.rdi]⟩,
      ((kc.mono (by decide)).trans (kd.mono (by decide))).trans (ke.mono (by decide)), ?_⟩
    rw [em, ← cm]; exact Od.unch
  refine WP.mono (vk (by decide) hR) fun v ⟨⟨hcr, kv, Uv⟩, ev⟩ => ?_
  refine ⟨hcr, fun k hk => Hd.congr rfl (fun j hj => ?_) (hd k hk), (ka.mono (by decide)).trans ((kb.mono (by decide)).trans
    (kv.mono (by decide))), by rw [← am, ← hb.mem]; exact Uv⟩
  show pl 0 v (0 + j) k = pl 0 b (0 + j) k
  rw [pl_reg 0 v (by omega), pl_reg 0 b (by omega), ev]

/-! ## The items as the comb calls them -/

theorem item_inline (c : P384Tree.Item) :
    (c.codeP 0 32 (P384.sqr4 .ifma) (P384.mul4 .ifma) P384.Comb.mul8).inline = c.code 0 32 (carI ++ sqrI) (car2I ++ mulI)
      (car2Z ++ mulZ) := by
  cases c with
  | sel => rfl
  | step st => cases st <;> rfl
  | two => rfl

theorem itemsP_inline : ∀ l : List P384Tree.Item,
    (P384Tree.itemsCodeP 0 32 (P384.sqr4 .ifma) (P384.mul4 .ifma) P384.Comb.mul8 l).inline =
      P384Tree.itemsCode 0 32 (carI ++ sqrI) (car2I ++ mulI) (car2Z ++ mulZ) l
  | [] => rfl
  | [c] => item_inline c
  | c :: c' :: l => by
    show Code.seq _ _ = Code.seq _ _
    rw [item_inline, itemsP_inline (c' :: l)]

/-! ## The conversion -/

section
open VG.Impl.Fe48.X86_64.Comb VG.Impl.Fe48.X86_64.P384 VG.Impl.Fe48.X86_64.P384.Comb
open VG.Proof.Fe48.X86_64.Comb VG.Proof.Fe48.X86_64.P384 VG.Proof.Fe48.X86_64.P384.Comb
open VG.Impl.Weierstrass.X86_64 (setConst fprogB)
open VG.Impl.Mont

theorem ops3 (E : Nat → Fin p) : runOps [.mul 736 736 880, .mul 784 784 880, .mul 832 832 880] E 736 = E 736 * E 880 ∧
    runOps [.mul 736 736 880, .mul 784 784 880, .mul 832 832 880] E 784 = E 784 * E 880 ∧
    runOps [.mul 736 736 880, .mul 784 784 880, .mul 832 832 880] E 832 = E 832 * E 880 :=
  ⟨rfl, rfl, rfl⟩

theorem toR8_ok {M : Mod} (h : MP M) {s : State} (hc : CR base s) (hM : ModOkW M 8192 p s.mem base) {K : List Ent}
    (hK : 4 ≤ K.length ∧ ∀ i < 4, (K.getD i .zero).b = 0 ∧ (K.getD i .zero).k = i ∧ (K.getD i .zero).u ≤ 41)
    {x : Nat → Fin p} (hH : Holds 0 8 s K x) :
    WP isa (Comb8.toR M).inline s fun t => Fr base 8192 P384.Comb.oW s t ∧ ModOkW M 8192 p t.mem base ∧
      (∀ a ∈ [736, 784, 832], wordsVal t.mem base a 6 < p) ∧
      tm base t.mem 736 = x 0 ∧ tm base t.mem 784 = x 1 ∧ tm base t.mem 832 = x 2 := by
  have e0 : (Comb8.toR M).inline = Code.seq (.block ((carI ++ save Impl.Fe48.X86_64.ST) ++ (([.vop .vzeroupper] : List Instr) ++
      (pack M 0 736 ++ (pack M 1 784 ++ (pack M 2 832 ++ Impl.Weierstrass.X86_64.setConst 6 880 (2 ^ 768 % Spec.P384.p)))))))
      (fprogB M [.mul 736 736 880, .mul 784 784 880, .mul 832 832 880]).inline := by
    simp only [Comb8.toR, Code.inline, List.append_assoc]; rfl
  have hn := hc.scr.nowrap
  have hp0 : 0 < p := by decide +kernel
  have Cs : Ctx P384.par s := hc.ctx.zs (by decide) (by decide)
  rw [e0]
  refine WP.seq ?_
  rw [WP.block_append_iff]
  refine WP.mono (P384.ln_ok Cs hc.scr.rdi hK hH) fun a ⟨va, ha⟩ => ?_
  have Fa : Fr base 8192 P384.Comb.oW s a := (Fr.refl hc.scr).vs va (by simp [P384.Comb.oW, P384.xz])
  rw [WP.block_append_iff]
  refine WP.mono (vz_ok a) fun b ⟨bm, kb⟩ => ?_
  have Fb := Fa.regs kb (by decide) bm
  rw [← bm] at ha
  rw [WP.block_append_iff]
  refine WP.mono (lane_ok h Fb hM (l := 0) (o := 736) (by decide) (by decide) (ha 0 (by decide)).1) fun c ⟨c1, Fc, Uc⟩ => ?_
  rw [WP.block_append_iff]
  have lc (l : Nat) (hl : l < 4) : ln base c.mem l = ln base b.mem l := ln_eq Uc (by decide) hl
  refine WP.mono (lane_ok h Fc hM (l := 1) (o := 784) (by decide) (by decide) (by rw [lc 1 (by decide)]; exact (ha 1 (by decide)).1))
    fun d ⟨d1, Fd, Ud⟩ => ?_
  rw [lc 1 (by decide)] at d1
  rw [WP.block_append_iff]
  have ld (l : Nat) (hl : l < 4) : ln base d.mem l = ln base b.mem l :=
    (ln_eq Ud (by decide) hl).trans (lc l hl)
  refine WP.mono (lane_ok h Fd hM (l := 2) (o := 832) (by decide) (by decide) (by rw [ld 2 (by decide)]; exact (ha 2 (by decide)).1))
    fun e ⟨e1, Fe, Ue⟩ => ?_
  rw [ld 2 (by decide)] at e1
  obtain ⟨c2, hc2, hl2, hm2⟩ := r2
  refine WP.mono (setConst_ok Fe.scr (n := 6) (o := 880) (x := 2 ^ 768 % Spec.P384.p) (by decide) (by decide +kernel))
    fun f ⟨f1, kf, Of⟩ => ?_
  rw [← hc2] at f1
  have Uf := Of.unch
  have Ff := Fe.next kf (by decide) Uf (by decide)
  have g0 := ((Ud.trans (Ue.trans Uf)).wordsVal (d := 736) (k := 6) (by decide) (by omega)).trans c1
  have g1 := ((Ue.trans Uf).wordsVal (d := 784) (k := 6) (by decide) (by omega)).trans d1
  have g2 := (Uf.wordsVal (d := 832) (k := 6) (by decide) (by omega)).trans e1
  have hM' := hM.unch Ff.unch (by rw [h.n, h.mo]; decide) hn
  have lt (a : Nat) : a % p < p := Nat.mod_lt _ hp0
  refine WP.mono (fprogB_ok (slots6 h) (by rw [h.n]; exact unitR) [.mul 736 736 880, .mul 784 784 880, .mul 832 832 880]
    (V := [736, 784, 832, 880]) (E := tm base f.mem)
    ⟨Ff.scr, hM', fun _ hx => hx, by
      rw [h.n]
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      rw [g0, g1, g2, f1]
      exact ⟨lt _, lt _, lt _, hl2⟩, by rw [h.n]; exact fun _ _ => rfl⟩ (by decide) (by decide)) fun t ⟨k, I⟩ => ?_
  have kr : KeepRegs (clob 6) f t := by rw [← h.n]; exact ⟨k.gpr, k.rd, k.wr⟩
  have hU := k.unch
  rw [h.n, h.tmp] at hU
  have Ft := Ff.next kr (by decide) hU (by decide)
  have V (a : Nat) (ha : a ∈ [736, 784, 832]) := And.intro (I.lt a (by revert a; decide)) (I.val a (by revert a; decide))
  rw [h.n] at V
  have o (l : Nat) : Fin.ofNat p (l % p) = Fin.ofNat p l := ofNat_mod l
  refine ⟨Ft, I.mod, fun a ha => (V a ha).1, (V 736 (by decide)).2.trans ((ops3 _).1.trans ?_),
    (V 784 (by decide)).2.trans ((ops3 _).2.1.trans ?_), (V 832 (by decide)).2.trans ((ops3 _).2.2.trans ?_)⟩
  · unfold tm; rw [g0, f1, hm2, o, (ha 0 (by decide)).2]
  · unfold tm; rw [g1, f1, hm2, o, (ha 1 (by decide)).2]
  · unfold tm; rw [g2, f1, hm2, o, (ha 2 (by decide)).2]

end

/-! ## `[k]G` -/

attribute [local irreducible] VG.Spec.P384.p

section
open VG.Proof.Fe48.X86_64.P384.Comb (MP CR tm)
open Spec.Weierstrass

/-- What the comb writes. -/
def fW8 : List (Nat × Nat) := [(736, 192), (1696, 304), (2240, 5920)]


theorem c0_eq : P384.HComb.c0 = (2 ^ 384 - 1 - Spec.P384.curve.n) / 2 := by unfold P384.HComb.c0; rfl

theorem half8 (hL : Law Spec.P384.curve) : P384Digits.Half Spec.P384.curve (ptN Spec.P384.curve VG.Proof.P384.hcombP) :=
  ⟨hL, (VG.Proof.P384.hcomb68Ok hL).onP, (VG.Proof.P384.hcomb68Ok hL).dbl, VG.Proof.P384.mul_n_of hL, by decide,
    VG.Proof.P384.n_cop, by decide +kernel⟩

theorem res21 : (iSlots UI itemsC)[21]? = some (some [1, 1, 1, 1]) := by decide +kernel

theorem regs8 : ∀ r : Reg, r ∉ VG.Proof.Weierstrass.X86_64.powClob 6 → r ≠ .rdi → r ≠ .rsi →
    r ∉ [.rdx, .rdi, .rax, .r10] ∧ r ∉ [Reg.rsi] ∧ r ∉ pClob ∧ r ∉ [Reg.r14] ∧ r ∉ [.rax, .r8, .r10, .r9, .r11, .rdi] := by
  intro r; cases r <;> simp [VG.Proof.Weierstrass.X86_64.powClob, VG.Proof.Mont.X86_64.clob, Impl.Mont.X86_64.acc, pClob]

theorem comb8_ok {M : Impl.Mont.Mod} (h : MP M) {s : State} (hs : Scr s base 8192) (hM : ModOkW M 8192 p s.mem base)
    {T : Addr} (hT : Tab8 base T s) (hL : Law Spec.P384.curve) {k : Nat} (hk : wordsVal s.mem base 1552 6 = k) :
    WP isa (comb M).inline s fun t => KeepRegs (VG.Proof.Weierstrass.X86_64.powClob 6) s t ∧ Unch base fW8 s.mem t.mem ∧ ModOkW M 8192 p t.mem base ∧
      (∀ a ∈ [736, 784, 832], wordsVal t.mem base a 6 < p) ∧
      (0 < k → k < Spec.P384.curve.n → Rep Spec.P384.curve (tm base t.mem 736) (tm base t.mem 784) (tm base t.mem 832)
        (mul k (G Spec.P384.curve))) := by
  have hn := hs.nowrap
  have e0 : (comb M).inline = Code.seq (.block init) (Code.seq (.block [.mov .r14 (.reg .rsi)])
      (Code.seq (P384Tree.itemsCode 0 32 (carI ++ sqrI) (car2I ++ mulI) (car2Z ++ mulZ) P384Tree.slotItems.1)
      (Code.seq (.block [.mov .rsi (.reg .r14)]) (Code.seq (.block fin) (VG.Impl.Fe48.X86_64.P384.Comb8.toR M).inline)))) := by
    show Code.seq _ (Code.seq _ (Code.seq (P384Tree.itemsCodeP 0 32 (P384.sqr4 .ifma) (P384.mul4 .ifma) P384.Comb.mul8
      P384Tree.slotItems.1).inline _)) = _
    rw [itemsP_inline]; rfl
  rw [e0]
  refine WP.seq (WP.mono (init8_ok hs) fun a ⟨av, kv, adi, a10, a9, a11, asy, ka, Ua⟩ => ?_)
  have hwa : (⟨base, 8192⟩ : Region) ∈ a.wr := by rw [ka.wr]; exact hs.wr
  have hTa : TblMem a T words := hT.mem.of_unch (by rw [ka.rd, ka.wr]) Ua (by decide) hT.far
  have hka : ∀ i < 30, a.mem.readW (base + BitVec.ofNat 64 1760 + BitVec.ofNat 64 (8 * i)) 64 =
      BitVec.ofNat 64 (VG.Proof.Fe48.X86_64.P384.kwLit.getD i 0) := fun i hi => by
    rw [Offset.add_add]
    show Mont.word a.mem base (KI + 8 * i) = _
    rw [words_of kv hi]
    exact congrArg _ ((by decide +kernel : ∀ i < 30, P384.knum / 2 ^ (64 * i) % 2 ^ 64 = VG.Proof.Fe48.X86_64.P384.kwLit.getD i 0) i hi)
  refine WP.seq (WP.mono (mov14_ok a) fun a₁ ⟨⟨a14, am, asy₁⟩, ka₁⟩ => ?_)
  have k1 (r : Reg) (hr : r ≠ .r14) : a₁.gpr r = a.gpr r := ka₁.gpr r (by simp only [List.mem_singleton]; exact hr)
  have hwa₁ : (⟨base, 8192⟩ : Region) ∈ a₁.wr := by rw [ka₁.wr]; exact hwa
  have hTa₁ : TblMem a₁ T words := hTa.of_unch (W := []) (by rw [ka₁.rd, ka₁.wr]) (by rw [am]; exact Unch.refl _ _ _) (by decide) hT.far
  refine WP.seq (WP.mono (items8_ok hn hwa₁ (by rw [k1 _ (by decide), adi]) (by rw [k1 _ (by decide), a10])
    (by rw [k1 _ (by decide), a9, hT.sym]) (by rw [k1 _ (by decide), a11]) (by rw [am]; exact hka) hTa₁ hT.far)
    fun u ⟨rdu, wru, Uu, gu, hSu⟩ => ?_)
  refine WP.seq (WP.mono (movsi_ok u) fun u₁ ⟨⟨usi, um, usy⟩, ku₁⟩ => ?_)
  have hwu : (⟨base, 8192⟩ : Region) ∈ u₁.wr := by rw [ku₁.wr, wru]; exact hwa₁
  have udi : u₁.gpr .rdi = base + BitVec.ofNat 64 2240 := by
    rw [ku₁.gpr _ (by decide), gu _ (by decide), k1 _ (by decide), adi]
  have hSu₁ := SHolds.congr (s := u) (t := u₁) (fun i us _ j _ k _ => by
    rw [pl_slotA _ _ (by omega), pl_slotA _ _ (by omega), um, ku₁.gpr _ (by decide)]) hSu
  rw [am] at hSu₁
  refine WP.seq (WP.mono (fin8_ok hn hwu udi hSu₁ res21) fun v ⟨hcv, hdv, kv', Uv⟩ => ?_)
  have hH : Holds 0 8 v [⟨0, 0, 1⟩, ⟨0, 1, 1⟩, ⟨0, 2, 1⟩, ⟨0, 3, 1⟩]
      (iVals (xS a.mem (base + BitVec.ofNat 64 1696) Impl.P384.hcomb68) (fun _ _ => (0 : Fin p)) itemsC 21) := by
    intro i hi
    obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by simp only [List.length_cons, List.length_nil] at hi; omega
    all_goals exact hdv _ (by decide)
  have Uu' : Unch base [(2240, 5920)] a.mem u₁.mem := by rw [um, ← am]; exact Uu
  have Usv : Unch base fW8 s.mem v.mem := ((Ua.trans Uu').trans Uv).cover (by decide)
  refine WP.mono (toR8_ok h hcv (hM.unch Usv (by rw [h.n, h.mo]; decide) hn)
    (K := [⟨0, 0, 1⟩, ⟨0, 1, 1⟩, ⟨0, 2, 1⟩, ⟨0, 3, 1⟩]) ⟨by decide, by decide⟩ hH) fun t ⟨Ft, Mt, lt, ex, ey, ez⟩ => ?_
  have Ut : Unch base fW8 s.mem t.mem := (((Ua.trans Uu').trans Uv).trans Ft.unch).cover (by decide)
  refine ⟨⟨fun r hr => ?_, by rw [Ft.keep.rd, kv'.rd, ku₁.rd, rdu, ka₁.rd, ka.rd],
    by rw [Ft.keep.wr, kv'.wr, ku₁.wr, wru, ka₁.wr, ka.wr]⟩, Ut, Mt, lt, fun h0 h1 => ?_⟩
  · rw [Ft.keep.gpr r hr]
    by_cases hd : r = .rdi
    · subst hd; rw [hcv.scr.rdi, hs.rdi]
    · by_cases hsi : r = .rsi
      · subst hsi
        rw [kv'.gpr _ (by decide), usi, gu _ (by decide), a14, ka.gpr _ (by decide)]
      · obtain ⟨n1, n2, n3, n4, n5⟩ := regs8 r hr hd hsi
        rw [kv'.gpr r n1, ku₁.gpr r n2, gu r n3, ka₁.gpr r n4, ka.gpr r n5]
  · have hS : CombStep.ScalarOk a.mem (base + BitVec.ofNat 64 1696) (k + (2 ^ 384 - 1 - Spec.P384.curve.n) / 2) :=
      CombStep.scalarOk_of_words (by rw [show (1696 : Nat) = BOFF from rfl, av, hk, c0_eq])
    have hO := VG.Proof.P384.hcomb68Ok hL
    obtain ⟨hv, W, hW, hfin, hmk⟩ := CombStep.items_val (half8 hL) hO.ord (by decide +kernel) (by decide +kernel)
      (by decide +kernel) P384Digits.combOk_p384 hO h0 h1 hS (fun _ _ => (0 : Fin p))
    have hz : tm base t.mem 832 = W := ez.trans ((hv 2 (by decide)).trans ((congrArg (fun l => List.getD l 2 0) hfin).trans rfl))
    rw [hmk]
    refine ⟨hz ▸ hW, ?_, ?_⟩
    · rw [hz]; exact ex.trans ((hv 0 (by decide)).trans ((congrArg (fun l => List.getD l 0 0) hfin).trans rfl))
    · rw [hz]; exact ey.trans ((hv 1 (by decide)).trans ((congrArg (fun l => List.getD l 1 0) hfin).trans rfl))

end

end VG.Proof.Fe48.X86_64.P384.Comb8
