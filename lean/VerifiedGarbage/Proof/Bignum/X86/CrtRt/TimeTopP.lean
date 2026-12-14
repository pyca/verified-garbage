module

public import VerifiedGarbage.Proof.Bignum.X86.CrtRt.TimeTop
public import VerifiedGarbage.Proof.Bignum.X86.CrtRt.TopP
import VerifiedGarbage.Proof.Bignum.X86.CrtInstalled
import VerifiedGarbage.Proof.Dsa.X86.ABIResources
import VerifiedGarbage.Proof.Dsa.X86.TimingBlocks
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
meta import VerifiedGarbage.Proof.Bignum.X86.CrtRt.TimeTop
meta import VerifiedGarbage.Proof.Bignum.X86.CrtRt.TopP

/-! # The trace of `vg_rsa_private_crt_precomputed` on x86

As `vg_rsa_private_crt`'s (`TimeTop.lean`), with the factors' contexts set up
from `pre` (`preparePre`), whose addresses and counts come from arguments 7,
9 and 18: the taint analysis checks it with the arguments up to 18 public
(`τP`, `agreeP`), from what each run keeps of `pre` (`PreC`). Which factor's
value `loadHead` reads is in the header, which the analysis does not know
public: it checks `preparePre` up to `loadHead`, whose registers are then
functions of the arguments in both runs (`MidP`), and the rest with them
public (`τQ`, `agreeQ`).
-/

@[expose] public section

namespace VG.Proof.Bignum.X86.CrtRt

variable {Ex : List Region → List Region → Prop}

open VG VG.X86 VG.X86.Wp VG.Impl.Mont.X86 VG.Impl.Bignum.X86 VG.Impl.Bignum.X86.CrtRt VG.Proof.Mont
open VG.Proof.Mont.X86 VG.Proof.Mont.X86.Rt VG.Proof.Bignum.X86
open VG.Proof.Bignum.X86.PublicRt (Both relCT_narrow)

/-- `τA` with argument 18 public too. -/
def τP : VG.X86.Taint.T := { regs := .ofList [.edi, .esp], flags := false, argLen := 80 }

/-- The return address and the nineteen arguments lie apart from every writable region. -/
def ArgsOkP (s : State) : Prop :=
  (s.gpr .esp).toNat + 80 ≤ 2 ^ 32 ∧ ∀ r ∈ s.wr, Region.Disjoint ⟨(s.gpr .esp).setWidth 64, 80⟩ r

theorem τP_wf {s : State} (A : ArgsOkP s) : VG.X86.Taint.Wf τP s :=
  VG.X86.Taint.Wf.entry rfl rfl ⟨fun h => absurd rfl h, fun _ h => (List.not_mem_nil h).elim,
    fun _ h => (List.not_mem_nil h).elim, fun _ => A, fun _ h => (List.not_mem_nil h).elim⟩

/-- The return address and the first eighteen arguments, and argument 18, make the nineteen. -/
theorem args19_disjoint {s : State} (top : (s.gpr .esp).toNat + 80 ≤ 2 ^ 32) {r : Region}
    (h76 : Region.Disjoint ⟨(s.gpr .esp).setWidth 64, 76⟩ r)
    (h18 : Region.Disjoint ⟨VG.Proof.Dsa.X86.stackAddress s preArg, 4⟩ r) :
    Region.Disjoint ⟨(s.gpr .esp).setWidth 64, 80⟩ r := by
  have sa : VG.Proof.Dsa.X86.stackAddress s preArg = (s.gpr .esp).setWidth 64 + BitVec.ofNat 64 76 :=
    addr_eq (by simp only [preArg]; omega_using [top])
  rw [sa] at h18
  intro a ha hr
  simp only [Region.Contains] at ha
  by_cases h : (a - (s.gpr .esp).setWidth 64).toNat < 76
  · exact h76 a (by simp only [Region.Contains]; omega_using [h]) hr
  · refine h18 a ?_ hr
    simp only [Region.Contains]
    rw [Offset.sub_add_eq, Offset.toNat_sub_ofNat]
    have := (a - (s.gpr .esp).setWidth 64).isLt
    omega_using [ha, h]

section
variable {s t : State} {base : Addr} {bytes len : Nat} {args : Nat → BitVec 32} {sp : BitVec 32}

theorem agreeP {s₁ s₂ : State} (h₁ : In Ex base bytes len args s₁) (h₂ : In Ex base bytes len args s₂)
    {i₁ i₂ p₁ p₂ : Nat} (P₁ : PreR2 s₁ base bytes len args i₁ p₁) (P₂ : PreR2 s₂ base bytes len args i₂ p₂)
    (A₁ : ArgsOkP s₁) (A₂ : ArgsOkP s₂) (sp : s₁.gpr .esp = s₂.gpr .esp) : VG.X86.Taint.Agree τP s₁ s₂ := by
  have f₁ := A₁.1
  have f₂ := A₂.1
  refine ⟨⟨fun r hr => ?_, fun h => nomatch h⟩, fun h => absurd rfl h, τP_wf A₁, τP_wf A₂,
    VG.X86.Taint.slotsOk_empty, VG.X86.Taint.slotsAgree_empty, fun _ => sp, fun k h4 hk => ?_⟩
  · simp only [τP, RegSet.mem_ofList, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact BitVec.eq_of_toNat_eq (h₁.edi.trans h₂.edi.symm)
    · exact sp
  · simp only [τP] at hk
    rw [show VG.X86.Taint.depth τP.stk = 0 from rfl, Nat.zero_add,
      VG.X86.Taint.argByte_eq f₁ h4 hk, VG.X86.Taint.argByte_eq f₂ h4 hk,
      Mem.readW_byte s₁.mem _ (Nat.mod_lt _ (by decide)), Mem.readW_byte s₂.mem _ (Nat.mod_lt _ (by decide))]
    refine congrArg _ (show arg s₁ _ = arg s₂ _ from ?_)
    rcases Nat.lt_or_ge ((k - 4) / 4) 18 with hl | hg
    · exact (h₁.stack _ hl).value.trans (h₂.stack _ hl).value.symm
    · rw [show (k - 4) / 4 = preArg by simp only [preArg]; omega_using [hk, hg]]
      exact P₁.arg.value.trans P₂.arg.value.symm

/-- Argument 18 apart from every writable region. -/
def ArgWr (s : State) : Prop := ∀ r ∈ s.wr, Region.Disjoint ⟨VG.Proof.Dsa.X86.stackAddress s preArg, 4⟩ r

theorem ArgWr.keep (W : ArgWr s) {regs : List Reg} (K : Keeps regs s t) (sp : .esp ∉ regs := by decide) :
    ArgWr t := by
  intro r hr
  rw [show VG.Proof.Dsa.X86.stackAddress t preArg = VG.Proof.Dsa.X86.stackAddress s preArg by
    simp only [VG.Proof.Dsa.X86.stackAddress, K.1 _ sp]]
  exact W r (by rw [← K.2.2]; exact hr)

theorem argsOkP_of (A : ArgsOk s) {i p : Nat} (P : PreR2 s base bytes len args i p) (W : ArgWr s) : ArgsOkP s :=
  ⟨P.top, fun r hr => args19_disjoint P.top (A.1.2 r hr) (W r hr)⟩

/-- What a run of `preparePre c` from factor `i`'s cached value needs: a run, factor `i`'s cached value
of the modulus in slot 0, argument 18 apart from what it writes, and the header words naming it. -/
def PrepP (Ex : List Region → List Region → Prop) (base : Addr) (bytes len : Nat) (args : Nat → BitVec 32)
    (sp : BitVec 32) (c : Ctx) (i : Nat) (s : State) : Prop :=
  Run Ex base bytes len args sp s ∧ PreR2 s base bytes len args i (safeM (sv s.mem base len c 0)) ∧ ArgWr s ∧
    PreHdr s base args i

theorem preparePre_wst {c : Ctx} {i : Nat} (X : PrepP Ex base bytes len args sp c i s)
    (fits : 8 * preW args i ≤ bc len c) :
    WP isa (preparePre c true) s (WSt Ex base bytes len args sp c [3, 4] 0) := by
  obtain ⟨R, P, -, H⟩ := X
  refine WP.mono (preparePre_ok R.1 P H fits) fun u ⟨C, one, R2, _, K⟩ =>
    ⟨_, C, fun j hj => ?_, fun j hj => absurd hj (Nat.not_lt_zero _), R.2.1.keep K, (K.1 _ (by decide)).trans R.2.2⟩
  have hM := safeM_gt (sv s.mem base len c 0)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl
  · rw [one]; exact hM
  · rw [R2]; exact Nat.mod_lt _ (by omega_arith)

/-- `τP` with the registers `loadHead` sets for `loadTail` public too: they are functions of the
public arguments (`MidP`). -/
def τQ : VG.X86.Taint.T :=
  { regs := .ofList [.edi, .esp, .ecx, .edx, .esi, .ebp], flags := false, argLen := 80, room := 4 }

theorem τQ_wf {s : State} (A : ArgsOkP s) (B : ArgsOk s) : VG.X86.Taint.Wf τQ s :=
  VG.X86.Taint.Wf.entryRoom rfl ⟨fun h => absurd rfl h, fun _ h => (List.not_mem_nil h).elim,
    fun _ h => (List.not_mem_nil h).elim, fun _ => A, fun _ h => (List.not_mem_nil h).elim⟩ fun _ => B.2

/-- A run after `loadHead`: a run, factor `i`'s cached value, argument 18 apart, and the registers
`loadHead` set, which the arguments determine. -/
def MidP (Ex : List Region → List Region → Prop) (base : Addr) (bytes len : Nat) (args : Nat → BitVec 32)
    (sp : BitVec 32) (c : Ctx) (i : Nat) (s : State) : Prop :=
  Run Ex base bytes len args sp s ∧ (∃ p, PreR2 s base bytes len args i p) ∧ ArgWr s ∧
    s.gpr .edx = BitVec.ofNat 32 (8 * preW args i) ∧ s.gpr .ecx = BitVec.ofNat 32 (8 * preW args i) ∧
    PtrAt s (byteAddr (args preArg)) .esi (preOff args i) ∧ PtrAt s base .ebp (lo len (.slot c 4))

theorem agreeQ {c : Ctx} {i : Nat} {s₁ s₂ : State} (X₁ : MidP Ex base bytes len args sp c i s₁)
    (X₂ : MidP Ex base bytes len args sp c i s₂) : VG.X86.Taint.Agree τQ s₁ s₂ := by
  obtain ⟨R₁, ⟨p₁, P₁⟩, W₁, d₁, c₁, e₁, b₁⟩ := X₁
  obtain ⟨R₂, ⟨p₂, P₂⟩, W₂, d₂, c₂, e₂, b₂⟩ := X₂
  have A₁ := argsOkP_of R₁.2.1 P₁ W₁
  have A₂ := argsOkP_of R₂.2.1 P₂ W₂
  have sp := R₁.2.2.trans R₂.2.2.symm
  obtain G := agreeP R₁.1 R₂.1 P₁ P₂ A₁ A₂ sp
  refine ⟨⟨fun r hr => ?_, fun h => nomatch h⟩, fun h => absurd rfl h, τQ_wf A₁ R₁.2.1, τQ_wf A₂ R₂.2.1,
    VG.X86.Taint.slotsOk_empty, VG.X86.Taint.slotsAgree_empty, fun _ => sp, G.argMem⟩
  simp only [τQ, RegSet.mem_ofList, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · exact BitVec.eq_of_toNat_eq (R₁.1.edi.trans R₂.1.edi.symm)
  · exact sp
  · exact c₁.trans c₂.symm
  · exact d₁.trans d₂.symm
  · exact BitVec.eq_of_toNat_eq (e₁.trans e₂.symm)
  · exact BitVec.eq_of_toNat_eq (b₁.trans b₂.symm)

theorem prepHead_mid {c : Ctx} {i : Nat} (X : PrepP Ex base bytes len args sp c i s)
    (fits : 8 * preW args i ≤ bc len c) :
    WP isa (.seq (prepBasePre c) (loadHead c)) s (MidP Ex base bytes len args sp c i) := by
  obtain ⟨R, P, W, H⟩ := X
  have h := R.1
  obtain fit := prepR_fit2 h c
  obtain f8 := h.slot_fit c (j := 8) (by decide)
  obtain s48 : lo len (.slot c 4) + st len c ≤ lo len (.slot c 8) := sl_le (len := len) c (by decide)
  have est : st len c = 2 * bc len c + 32 := rfl
  have bl := h.bytes_lt
  refine WP.seq (WP.mono (prepBasePre_ok h c) fun u₈ ⟨h₈, F₈, _, _, _, K₈⟩ => ?_)
  obtain P₈ := P.keepF h.room K₈ (by decide) F₈ fit.2
  obtain H₈ := H.keepF h F₈ fit.2 (baseR_hdr len c)
  refine WP.mono (loadHead_ok h₈ P₈ H₈ fits) fun u ⟨hu, edx, ecx, esi, ebp, _, O, K⟩ => ?_
  obtain K' := K₈.trans (K.mono (by decide) : Keeps [.eax, .ebx, .ecx, .edx, .ebp, .esi] u₈ u)
  exact ⟨⟨hu, R.2.1.keep K', (K'.1 _ (by decide)).trans R.2.2⟩,
    ⟨_, P₈.keepO K (by decide) (O.mono (Nat.zero_le _) (by omega_arith)) (by omega_arith)⟩, W.keep K', edx, ecx,
    esi, ebp⟩

/-- The taint checks of `preparePre`: up to `loadHead` from `τP`, and from there from `τQ`. -/
abbrev PCheck (p : Prog isa) : Prop := (VG.Taint.check sseTaint τP p (VG.Taint.hintOf sseTaint τP p)).isSome = true
abbrev QCheck (p : Prog isa) : Prop := (VG.Taint.check sseTaint τQ p (VG.Taint.hintOf sseTaint τQ p)).isSome = true

/-- The part of `preparePre c` after `loadHead`. -/
abbrev prepTail (c : Ctx) : Prog isa := .seq (loadTail c) (.ite .e (.block []) (.loop (doubleStep c true) .ne))

theorem prepPChecks : PCheck (.seq (prepBasePre .half) (loadHead .half)) ∧
    PCheck (.seq (prepBasePre .wide) (loadHead .wide)) ∧ QCheck (prepTail .half) ∧ QCheck (prepTail .wide) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only [PCheck, QCheck] <;> taint_decide

theorem preparePre_relCT {c : Ctx} {i : Nat} (fits : 8 * preW args i ≤ bc len c) :
    RelCT isa (Both (PrepP Ex base bytes len args sp c i)) (preparePre c true)
      (Both (WSt Ex base bytes len args sp c [3, 4] 0)) := by
  have H := prepPChecks
  obtain ⟨hp, hq⟩ : PCheck (.seq (prepBasePre c) (loadHead c)) ∧ QCheck (prepTail c) := by
    cases c
    exacts [⟨H.2.1, H.2.2.2⟩, ⟨H.1, H.2.2.1⟩]
  have hx : RelCT isa (Both (PrepP Ex base bytes len args sp c i)) (.seq (prepBasePre c) (loadHead c))
      (Both (MidP Ex base bytes len args sp c i)) :=
    PublicRt.relCT_both (VG.RelCT.taint (A := sseTaint) τP (fun _ _ h =>
      agreeP h.1.1.1 h.2.1.1 h.1.2.1 h.2.2.1 (argsOkP_of h.1.1.2.1 h.1.2.1 h.1.2.2.1)
        (argsOkP_of h.2.1.2.1 h.2.2.1 h.2.2.2.1) (h.1.1.2.2.trans h.2.1.2.2.symm)) hp)
      fun _ X => prepHead_mid X fits
  have hy : RelCT isa (Both (MidP Ex base bytes len args sp c i)) (prepTail c) fun _ _ => True :=
    VG.RelCT.taint (A := sseTaint) τQ (fun _ _ h => agreeQ h.1 h.2) hq
  exact PublicRt.relCT_both (VG.RelCT.assoc (VG.RelCT.seq hx hy)) fun _ X => preparePre_wst X fits

end

section
variable {s t : State} {base : Addr} {bytes len : Nat} {args : Nat → BitVec 32} {sp : BitVec 32}

/-- A wide slot from 9 on into the half slot `d`, from a run: what it changes and the value. -/
theorem toHalf_val {j d : Nat} (hj9 : 9 ≤ j) (hj : j ≤ 17) (hd : d ≤ 8) (R : Run Ex base bytes len args sp s) :
    WP isa (copy (.slot .wide j) (.slot .half d) (one .half)) s fun u => Run Ex base bytes len args sp u ∧
      Outside base (lo len (.slot .half d)) (bc len .half) s.mem u.mem ∧
      sv u.mem base len .half d = val32 s.mem base (lo len (.slot .wide j)) (cwc len .half) ∧
      Keeps [.eax, .ebx, .ecx, .edx, .ebp] s u ∧ Outside base 0 bytes s.mem u.mem := by
  have h := R.1
  have bl := h.bytes_lt
  obtain ⟨cwle, cw8, bh, h0, h5, h8, sth, top⟩ := HalfLay.mk' h
  have W18 := h.wide_fit (j := 18) (by decide)
  have bhw := bc_le_wide len .half
  have estw : st len .wide = 2 * bc len .wide + 32 := rfl
  have ej : lo len (.slot .wide j) = numBase + j * st len .wide := rfl
  have e9 : lo len (.slot .wide 9) = numBase + 9 * st len .wide := rfl
  have e18 : lo len (.slot .wide 18) = numBase + 18 * st len .wide := rfl
  have j9 := Nat.mul_le_mul_right (st len .wide) hj9
  have j17 := Nat.mul_le_mul_right (st len .wide) (show j + 1 ≤ 18 by omega_arith)
  rw [Nat.succ_mul] at j17
  have ed : lo len (.slot .half d) = numBase + d * st len .half := rfl
  have d8 := Nat.mul_le_mul_right (st len .half) hd
  have cb1 : cb len (one .half) = bc len .half := by simp [cb, one]
  have cw1 : cw len (one .half) = cwc len .half := by simp [cw, cwc, cb, one]
  refine WP.mono (copy_ok h (x := .slot .wide j) (d := .slot .half d) (one_ok .half) (by rw [cb1]; omega_arith)
    (by rw [cb1]; omega_arith) (by rw [cb1]; exact .inl (by omega_arith))) fun u ⟨O, V, K⟩ => ?_
  rw [cb1] at O
  rw [cw1] at V
  exact ⟨R.keep K (O.mono (Nat.zero_le _) (by omega_arith)), O, V, K, O.mono (Nat.zero_le _) (by omega_arith)⟩

/-- What the copies before a context's setup with `pre` need: a run, factor `i`'s cached value of the
factor in the wide slot `f` (its `k` low words), argument 18 apart from what is written, and the header
words naming the factor. -/
def HeadP (Ex : List Region → List Region → Prop) (base : Addr) (bytes len : Nat) (args : Nat → BitVec 32)
    (sp : BitVec 32) (f k i : Nat) (s : State) : Prop :=
  Run Ex base bytes len args sp s ∧
    PreR2 s base bytes len args i (safeM (val32 s.mem base (lo len (.slot .wide f)) k)) ∧ ArgWr s ∧
    PreHdr s base args i

theorem narrowHeadP_run {f e i : Nat} (hf9 : 9 ≤ f) (hf : f ≤ 15) (he9 : 9 ≤ e) (he : e ≤ 15)
    (X : HeadP Ex base bytes len args sp f (cwc len .half) i s) :
    WP isa (Prog.chain (narrowHead f e) (.block [])) s (PrepP Ex base bytes len args sp .half i) := by
  obtain ⟨R, P, W, H⟩ := X
  have h := R.1
  have bl := h.bytes_lt
  obtain ⟨cwle, cw8, bh, h0, h5, h8, sth, top⟩ := HalfLay.mk' h
  have bw := bc_eq_cwc len .half
  have nb : numBase = 3336 := rfl
  have f8 := h.slot_fit .half (j := 8) (by decide)
  have esth : st len .half = 2 * bc len .half + 32 := rfl
  have h8' : lo len (.slot .half 8) = numBase + 8 * st len .half := rfl
  refine WP.seq (WP.mono (toHalf_val hf9 (by omega_arith) (by decide) R) fun u₁ ⟨R₁, O₁, V₁, K₁, B₁⟩ =>
    WP.seq (WP.mono (toHalf_val he9 (by omega_arith) (by decide) R₁) fun u₂ ⟨R₂, O₂, V₂, K₂, B₂⟩ =>
      WP.block_nil ⟨R₂, ?_, W.keep (K₁.trans K₂), (H.keepO O₁ (by simp only [lo]; omega_arith)).keepO O₂
        (by simp only [lo]; omega_arith)⟩))
  have M : sv u₂.mem base len .half 0 = val32 s.mem base (lo len (.slot .wide f)) (cwc len .half) := by
    simp only [sv] at V₁ ⊢
    rw [h0, VG.Proof.Mont.Outside.val32 O₂ (d := numBase) (k := cwc len .half) (.inl (by omega_arith))
      (by omega_arith), ← h0, V₁]
  rw [M]
  exact (P.keepO K₁ (by decide) B₁ (by omega_arith)).keepO K₂ (by decide) B₂ (by omega_arith)

theorem wideHeadP_run {f e i : Nat} (hf9 : 9 ≤ f) (hf : f ≤ 15) (he9 : 9 ≤ e) (he : e ≤ 15)
    (X : HeadP Ex base bytes len args sp f (cwc len .wide) i s) :
    WP isa (Prog.chain (wideHead f e) (.block [])) s (PrepP Ex base bytes len args sp .wide i) := by
  obtain ⟨R, P, W, H⟩ := X
  have h := R.1
  have bl := h.bytes_lt
  have f8 := h.slot_fit .wide (j := 8) (by decide)
  have est : st len .wide = 2 * bc len .wide + 32 := rfl
  have l0 : lo len (.slot .wide 0) = numBase := sl_zero len .wide
  have l5 : lo len (.slot .wide 5) = numBase + 5 * st len .wide := rfl
  have l8 : lo len (.slot .wide 8) = numBase + 8 * st len .wide := rfl
  have bw := bc_eq_cwc len .wide
  have nb : numBase = 3336 := rfl
  refine WP.seq (WP.mono (copyDown_ok h hf9 (by omega_arith) (d := 0) (by decide)) fun u₁ ⟨O₁, V₁, K₁⟩ => ?_)
  have R₁ := R.keep K₁ (O₁.mono (Nat.zero_le _) (by omega_arith))
  refine WP.seq (WP.mono (copyDown_ok R₁.1 (j := 15) (d := 5) (by decide) (by decide) (by decide))
    fun u₂ ⟨O₂, _, K₂⟩ => ?_)
  have R₂ := R₁.keep K₂ (O₂.mono (Nat.zero_le _) (by omega_arith))
  refine WP.seq (WP.mono (copyDown_ok R₂.1 he9 (by omega_arith) (d := 8) (by decide)) fun u₃ ⟨O₃, _, K₃⟩ => ?_)
  have R₃ := R₂.keep K₃ (O₃.mono (Nat.zero_le _) (by omega_arith))
  refine WP.block_nil ⟨R₃, ?_, ((W.keep K₁).keep K₂).keep K₃,
    ((H.keepO O₁ (by omega_arith)).keepO O₂ (by omega_arith)).keepO O₃ (by omega_arith)⟩
  have M : sv u₃.mem base len .wide 0 = val32 s.mem base (lo len (.slot .wide f)) (cwc len .wide) := by
    simp only [sv] at V₁ ⊢
    rw [O₃.val32 (d := lo len (.slot .wide 0)) (k := cwc len .wide) (.inl (by omega_arith)) (by omega_arith),
      O₂.val32 (d := lo len (.slot .wide 0)) (k := cwc len .wide) (.inl (by omega_arith)) (by omega_arith), V₁]
  rw [M]
  exact ((P.keepO K₁ (by decide) (O₁.mono (Nat.zero_le _) (by omega_arith)) (by omega_arith)).keepO K₂ (by decide)
    (O₂.mono (Nat.zero_le _) (by omega_arith)) (by omega_arith)).keepO K₃ (by decide)
    (O₃.mono (Nat.zero_le _) (by omega_arith)) (by omega_arith)

end

section
variable {s t : State} {base : Addr} {bytes len : Nat} {args : Nat → BitVec 32} {sp : BitVec 32}

theorem narrowPowerP_eq (f e o : Nat) : narrowPower f e o true = Prog.chain (narrowHead f e)
    (.seq (preparePre .half true) (.seq (reduceHalf 15 true) (.seq (windowPower .half) (saveResult .half o)))) := rfl

theorem widePowerP_eq (f e o : Nat) : widePower f e o true = Prog.chain (wideHead f e)
    (.seq (preparePre .wide true) (.seq (windowPower .wide) (saveResult .wide o))) := rfl

theorem narrowPowerP_relCT {f e o i : Nat} (fits : 8 * preW args i ≤ bc len .half)
    (hc : PowChecks f e o) (hr : RHChecks 15 true) (hf9 : 9 ≤ f) (hf : f ≤ 15) (he9 : 9 ≤ e) (he : e ≤ 15)
    (ho16 : 16 ≤ o) (ho : o ≤ 17) :
    RelCT isa (Both (HeadP Ex base bytes len args sp f (cwc len .half) i)) (narrowPower f e o true)
      (Both (Run Ex base bytes len args sp)) := by
  rw [narrowPowerP_eq]
  refine VG.RelCT.chain (VG.RelCT.seq (taint_both (fun _ _ X₁ X₂ => X₁.1.agree X₂.1) _ hc.head
    fun _ X => narrowHeadP_run hf9 hf he9 he X) ?_)
  refine VG.RelCT.seq (preparePre_relCT fits) ?_
  refine VG.RelCT.seq (reduceHalf_relCT hr (by decide) (by decide) (ks := [3, 4]) (by decide) (by decide)
    (by decide)) ?_
  refine VG.RelCT.seq (windowPower_relCT (winChecks .half)) ?_
  exact taint_both (fun _ _ W₁ W₂ => W₁.agree W₂) _ hc.saveH fun _ W => saveResult_run (by omega_arith) (by omega_arith) W

theorem widePowerP_relCT {f e o i : Nat} (fits : 8 * preW args i ≤ bc len .wide)
    (hc : PowChecks f e o) (hf9 : 9 ≤ f) (hf : f ≤ 15) (he9 : 9 ≤ e) (he : e ≤ 15) (ho16 : 16 ≤ o) (ho : o ≤ 17) :
    RelCT isa (Both (HeadP Ex base bytes len args sp f (cwc len .wide) i)) (widePower f e o true)
      (Both (Run Ex base bytes len args sp)) := by
  rw [widePowerP_eq]
  refine VG.RelCT.chain (VG.RelCT.seq (taint_both (fun _ _ X₁ X₂ => X₁.1.agree X₂.1) _ hc.wide
    fun _ X => wideHeadP_run hf9 hf he9 he X) ?_)
  refine VG.RelCT.seq (preparePre_relCT fits) ?_
  refine VG.RelCT.seq (windowPower_relCT (winChecks .wide)) ?_
  exact taint_both (fun _ _ W₁ W₂ => W₁.agree W₂) _ hc.saveW fun _ W => saveResult_run (by omega_arith) (by omega_arith) W

theorem powerTestP_run {W : Nat} (R : Run Ex base bytes len args sp s) (hW : w32 s.mem base lenOff = W) :
    WP isa (.block powerTest) s fun u => Run Ex base bytes len args sp u ∧
      isa.eval .b u = some (decide (W < bc len .half + 1)) ∧ u.mem = s.mem ∧ Keeps [.eax, .edx] s u := by
  have h := R.1
  have hb := bc_le h.upper' .half
  have f0 := h.slot_fit .half (j := 0) (by decide)
  have lo0 : numBase ≤ lo len (.slot .half 0) := by simp [lo]
  simp only [powerTest, List.cons_append]
  refine wp_movS (readSrc_sc h.scratch (d := lenOff) (by simp only [lenOff, numBase] at *; omega_arith))
    fun u₁ a₁ _ => ?_
  have h₁ := h.regs a₁.keeps a₁.mem
  refine widthC_ok (k := 0) (c := .half) (r := .edx) h₁.width h.upper' fun u₂ K₂ m₂ e₂ => ?_
  refine wp_addS rfl fun u₃ a₃ _ => wp_cmpC rfl fun u₄ f₄ c₄ => WP.block_nil ?_
  have K₄ : Keeps [.eax, .edx] s u₄ :=
    (((a₁.keeps.mono (by decide)).trans (K₂.mono (by decide))).trans (a₃.keeps.mono (by decide))).trans
      (f₄.keeps _)
  have m₄ : u₄.mem = s.mem := by rw [f₄.mem, a₃.mem, m₂, a₁.mem]
  have eax : (u₃.gpr .eax).toNat = W := by rw [a₃.other _ (by decide), K₂.1 _ (by decide), a₁.gpr]; exact hW
  have edx : (u₃.gpr .edx).toNat = bc len .half + 1 := by
    rw [a₃.gpr, e₂, BitVec.toNat_add, BitVec.toNat_ofNat, show (1 : BitVec 32).toNat = 1 from rfl]
    omega_arith
  rw [eax, edx] at c₄
  exact ⟨R.keep K₄ (by rw [m₄]; exact Outside.refl _ _ _ _), c₄, m₄, K₄⟩

/-- The cached value holds after a stage that changes no memory. -/
theorem PreR2.keepM {i p : Nat} (P : PreR2 s base bytes len args i p) {regs : List Reg} (K : Keeps regs s t)
    (spn : .esp ∉ regs) (m : t.mem = s.mem) : PreR2 t base bytes len args i p :=
  P.keep K spn (rs := []) (by rw [m]; exact Frame.refl _ _) (fun _ h => nomatch h) (fun _ h => nomatch h)

/-- What a factor's power with `pre` needs of a run: its factor's length `W` at `lenOff`, factor `i`'s
cached value of the factor in the wide slot `f`, whose low half is the factor if `W` fits half the width,
in which case the value fits half the width too. -/
def PowP (Ex : List Region → List Region → Prop) (base : Addr) (bytes len : Nat) (args : Nat → BitVec 32)
    (sp : BitVec 32) (f i W : Nat) (s : State) : Prop :=
  HeadP Ex base bytes len args sp f (cwc len .wide) i s ∧ w32 s.mem base lenOff = W ∧
    (W ≤ bc len .half → val32 s.mem base (lo len (.slot .wide f)) (cwc len .half) =
      val32 s.mem base (lo len (.slot .wide f)) (cwc len .wide) ∧ 8 * preW args i ≤ bc len .half)

/-- After the test of a factor's power: a run, what the test read, and the state it started from. -/
def TestP (Ex : List Region → List Region → Prop) (base : Addr) (bytes len : Nat) (args : Nat → BitVec 32)
    (sp : BitVec 32) (f i W : Nat) (u : State) : Prop :=
  ∃ v, PowP Ex base bytes len args sp f i W v ∧ Run Ex base bytes len args sp u ∧
    isa.eval .b u = some (decide (W < bc len .half + 1)) ∧ u.mem = v.mem ∧ Keeps [.eax, .edx] v u

theorem TestP.head {f i W : Nat} (T : TestP Ex base bytes len args sp f i W s) (k : Nat)
    (hk : val32 s.mem base (lo len (.slot .wide f)) k = val32 s.mem base (lo len (.slot .wide f)) (cwc len .wide)) :
    HeadP Ex base bytes len args sp f k i s := by
  obtain ⟨v, ⟨⟨_, P, A, H⟩, _⟩, R, _, m, K⟩ := T
  refine ⟨R, ?_, A.keep K, ⟨by rw [m]; exact H.len, by rw [m]; exact H.left⟩⟩
  rw [hk, m]
  exact P.keepM K (by decide) m

theorem powerP_relCT_W {f e o i W : Nat} (fitsW : 8 * preW args i ≤ bc len .wide)
    (fitsH : W ≤ bc len .half → 8 * preW args i ≤ bc len .half)
    (hc : PowChecks f e o) (hr : RHChecks 15 true) (hf9 : 9 ≤ f) (hf : f ≤ 15) (he9 : 9 ≤ e) (he : e ≤ 15)
    (ho16 : 16 ≤ o) (ho : o ≤ 17) :
    RelCT isa (Both (PowP Ex base bytes len args sp f i W)) (power f e o true)
      (Both (Run Ex base bytes len args sp)) := by
  unfold power
  refine VG.RelCT.seq (PublicRt.relCT_both (F := TestP Ex base bytes len args sp f i W)
    (VG.RelCT.taint (A := taint) τA (fun _ _ h => h.1.1.1.agree h.2.1.1) hc.test)
    fun x X => WP.mono (powerTestP_run X.1.1 X.2.1) fun u ⟨R, e, m, K⟩ => ⟨x, X, R, e, m, K⟩) ?_
  refine VG.RelCT.ite (fun _ _ h => by
    obtain ⟨_, _, _, e₁, _⟩ := h.1
    obtain ⟨_, _, _, e₂, _⟩ := h.2
    exact e₁.trans e₂.symm) ?_ ?_
  · by_cases hW : W ≤ bc len .half
    · have narrow : ∀ {u}, TestP Ex base bytes len args sp f i W u → HeadP Ex base bytes len args sp f (cwc len .half) i u :=
        fun {u} T => T.head _ (by
          obtain ⟨v, ⟨_, _, N⟩, _, _, m, _⟩ := T
          rw [m]; exact (N hW).1)
      exact (narrowPowerP_relCT (fitsH hW) hc hr hf9 hf he9 he ho16 ho).mono
        (fun _ _ h => ⟨narrow h.1.1, narrow h.1.2⟩) fun _ _ h => h
    · intro s₁ s₂ t₁ t₂ s₁' s₂' h
      obtain ⟨⟨⟨_, _, _, e₁, _⟩, _⟩, b⟩ := h
      have : decide (W < bc len .half + 1) = true := Option.some.inj (e₁.symm.trans b)
      exact absurd (of_decide_eq_true this) (by omega_arith)
  · exact (widePowerP_relCT fitsW hc hf9 hf he9 he ho16 ho).mono
      (fun _ _ h => ⟨h.1.1.head _ rfl, h.1.2.head _ rfl⟩) fun _ _ h => h

/-- A factor's power with `pre`, from runs whose factors' lengths agree. -/
theorem powerP_relCT {f e o i : Nat} (fitsW : 8 * preW args i ≤ bc len .wide)
    (hc : PowChecks f e o) (hr : RHChecks 15 true) (hf9 : 9 ≤ f) (hf : f ≤ 15) (he9 : 9 ≤ e) (he : e ≤ 15)
    (ho16 : 16 ≤ o) (ho : o ≤ 17) :
    RelCT isa (fun s₁ s₂ => ∃ W, Both (PowP Ex base bytes len args sp f i W) s₁ s₂)
      (power f e o true) (Both (Run Ex base bytes len args sp)) := by
  intro s₁ s₂ t₁ t₂ s₁' s₂' ⟨W, h⟩
  exact powerP_relCT_W fitsW (fun hW => ((h.1.2.2 hW).2)) hc hr hf9 hf he9 he ho16 ho _ _ _ _ _ _ h

/-! ## The coefficient with `pre` -/

theorem wideCoefficientP_eq : wideCoefficient true = .seq (copy (.slot .wide 10) (.slot .wide 0) (one .wide))
    (.seq (preparePre .wide true) (Prog.chain coHead (.seq (CrtRt.mul .wide 5 5 4) (.seq (CrtRt.mul .wide 5 5 3)
      (.seq (subMod .wide 7 6 5 true) (.seq (CrtRt.mul .wide 8 8 4) (CrtRt.mul .wide 7 7 8))))))) := rfl

theorem coCopyP_wide (X : HeadP Ex base bytes len args sp 10 (cwc len .wide) 0 s) :
    WP isa (copy (.slot .wide 10) (.slot .wide 0) (one .wide)) s (PrepP Ex base bytes len args sp .wide 0) := by
  obtain ⟨R, P, W, H⟩ := X
  have h := R.1
  have bl := h.bytes_lt
  have f8 := h.slot_fit .wide (j := 8) (by decide)
  have est : st len .wide = 2 * bc len .wide + 32 := rfl
  have bw := bc_eq_cwc len .wide
  have nb : numBase = 3336 := rfl
  have l0 : lo len (.slot .wide 0) = numBase := sl_zero len .wide
  have l8 : lo len (.slot .wide 8) = numBase + 8 * st len .wide := rfl
  refine WP.mono (copyDown_ok h (j := 10) (d := 0) (by decide) (by decide) (by decide)) fun u ⟨O, V, K⟩ =>
    ⟨R.keep K (O.mono (Nat.zero_le _) (by omega_arith)), ?_, W.keep K, H.keepO O (by omega_arith)⟩
  rw [V]
  exact P.keepO K (by decide) (O.mono (Nat.zero_le _) (by omega_arith)) (by omega_arith)

theorem wideCoefficientP_relCT (hc : CoChecks true) (fits : 8 * preW args 0 ≤ bc len .wide) :
    RelCT isa (Both (HeadP Ex base bytes len args sp 10 (cwc len .wide) 0)) (wideCoefficient true)
      (Both (Run Ex base bytes len args sp)) := by
  rw [wideCoefficientP_eq]
  refine VG.RelCT.seq (taint_both (fun _ _ X₁ X₂ => X₁.1.agree X₂.1) _ hc.copy fun _ X => coCopyP_wide X) ?_
  refine VG.RelCT.seq (preparePre_relCT fits) ?_
  refine VG.RelCT.chain (VG.RelCT.seq (taint_both (fun _ _ W₁ W₂ => W₁.agree W₂) _ hc.head
    fun _ W => coHead_wst W) ?_)
  refine VG.RelCT.seq (mul_wst_relCT0 (o := 5) (a := 5) (b := 4) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hc.m554 (ks' := [3, 4, 5]) (by decide) (by decide) (by decide)) ?_
  refine VG.RelCT.seq (mul_wst_relCT0 (o := 5) (a := 5) (b := 3) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hc.m553 (ks' := [3, 4, 5]) (by decide) (by decide) (by decide)) ?_
  refine VG.RelCT.seq (taint_both (fun _ _ W₁ W₂ => W₁.agree W₂) _ hc.sub fun _ W => subMod_wst W) ?_
  refine VG.RelCT.seq (mul_wst_relCT0 (o := 8) (a := 8) (b := 4) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hc.m884 (ks' := [8]) (by decide) (by decide) (by decide)) ?_
  exact (mul_wst_relCT0 (o := 7) (a := 7) (b := 8) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hc.m778 (ks' := []) (by decide) (by decide) (by decide)).mono (fun _ _ h => h)
    fun _ _ h => ⟨h.1.run, h.2.run⟩

theorem coCopyP_half (X : HeadP Ex base bytes len args sp 10 (cwc len .half) 0 s) :
    WP isa (copy (.slot .wide 10) (.slot .half 0) (one .half)) s (PrepP Ex base bytes len args sp .half 0) := by
  obtain ⟨R, P, W, H⟩ := X
  have bl := R.1.bytes_lt
  refine WP.mono (toHalf_val (j := 10) (d := 0) (by decide) (by decide) (by decide) R) fun u ⟨R₁, O, V, K, B⟩ =>
    ⟨R₁, ?_, W.keep K, H.keepO O (by simp only [lo, numBase]; omega_arith)⟩
  rw [V]
  exact P.keepO K (by decide) B (by omega_arith)

theorem narrowCoefficientP_relCT (hc : CoChecks true) (h14 : RHChecks 14 true) (h17 : RHChecks 17 true)
    (fits : 8 * preW args 0 ≤ bc len .half) :
    RelCT isa (Both (HeadP Ex base bytes len args sp 10 (cwc len .half) 0)) (narrowCoefficient true)
      (Both (Run Ex base bytes len args sp)) := by
  unfold narrowCoefficient
  refine VG.RelCT.seq (taint_both (fun _ _ X₁ X₂ => X₁.1.agree X₂.1) _ hc.copyP fun _ X => coCopyP_half X) ?_
  refine VG.RelCT.seq (preparePre_relCT fits) ?_
  refine VG.RelCT.seq (reduceHalf_relCT h14 (by decide) (by decide) (ks := [3, 4]) (by decide) (by decide)
    (by decide)) ?_
  refine VG.RelCT.seq (mul_wst_relCT0 (o := 8) (a := 5) (b := 4) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hc.m854 (ks' := [8, 3, 4]) (by decide) (by decide) (by decide)) ?_
  refine VG.RelCT.seq (reduceHalf_relCT h17 (by decide) (by decide) (ks := [8, 3, 4]) (by decide) (by decide)
    (by decide)) ?_
  refine VG.RelCT.seq (taint_both (fun _ _ W₁ W₂ => W₁.agree W₂) _ hc.copyMp
    fun _ W => toHalf_wst (by decide) (by decide) (by decide) (by decide) (by decide) W) ?_
  refine VG.RelCT.seq (taint_both (fun _ _ W₁ W₂ => W₁.agree W₂) _ hc.subH fun _ W => subModH_wst W) ?_
  refine VG.RelCT.seq (mul_wst_relCT0 (o := 6) (a := 7) (b := 8) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hc.m678 (ks' := []) (by decide) (by decide) (by decide)) ?_
  exact taint_both (fun _ _ W₁ W₂ => W₁.agree W₂) _ hc.saveH fun _ W => saveResult7_run W

/-- After the test of the coefficient: a run, what the test read, and the state it started from. -/
theorem coefficientP_relCT_W {W : Nat} (fitsW : 8 * preW args 0 ≤ bc len .wide)
    (fitsH : W ≤ bc len .half → 8 * preW args 0 ≤ bc len .half)
    (hc : CoChecks true) (h14 : RHChecks 14 true) (h17 : RHChecks 17 true) :
    RelCT isa (Both (PowP Ex base bytes len args sp 10 0 W)) (coefficient true)
      (Both (Run Ex base bytes len args sp)) := by
  unfold coefficient
  refine VG.RelCT.seq (PublicRt.relCT_both (F := TestP Ex base bytes len args sp 10 0 W)
    (VG.RelCT.taint (A := taint) τA (fun _ _ h => h.1.1.1.agree h.2.1.1) hc.test)
    fun x X => WP.mono (powerTestP_run X.1.1 X.2.1) fun u ⟨R, e, m, K⟩ => ⟨x, X, R, e, m, K⟩) ?_
  refine VG.RelCT.ite (fun _ _ h => by
    obtain ⟨_, _, _, e₁, _⟩ := h.1
    obtain ⟨_, _, _, e₂, _⟩ := h.2
    exact e₁.trans e₂.symm) ?_ ?_
  · by_cases hW : W ≤ bc len .half
    · have narrow : ∀ {u}, TestP Ex base bytes len args sp 10 0 W u → HeadP Ex base bytes len args sp 10 (cwc len .half) 0 u :=
        fun {u} T => T.head _ (by
          obtain ⟨v, ⟨_, _, N⟩, _, _, m, _⟩ := T
          rw [m]; exact (N hW).1)
      exact (narrowCoefficientP_relCT hc h14 h17 (fitsH hW)).mono
        (fun _ _ h => ⟨narrow h.1.1, narrow h.1.2⟩) fun _ _ h => h
    · intro s₁ s₂ t₁ t₂ s₁' s₂' h
      obtain ⟨⟨⟨_, _, _, e₁, _⟩, _⟩, b⟩ := h
      have : decide (W < bc len .half + 1) = true := Option.some.inj (e₁.symm.trans b)
      exact absurd (of_decide_eq_true this) (by omega_arith)
  · exact (wideCoefficientP_relCT hc fitsW).mono
      (fun _ _ h => ⟨h.1.1.head _ rfl, h.1.2.head _ rfl⟩) fun _ _ h => h

end

/-! ## `sized true` -/

section
variable {s t : State} {base : Addr} {bytes len : Nat} {args : Nat → BitVec 32} {sp : BitVec 32}
open VG.Proof.Bignum.X86.Crt (componentValue)

/-- Both factors' cached values of the components `m₀` holds, and argument 18 apart. -/
structure PreAll (base : Addr) (bytes len : Nat) (args : Nat → BitVec 32) (m₀ : Mem) (s : State) : Prop where
  p0 : PreR2 s base bytes len args 0 (safeM (componentValue m₀ args 6))
  p1 : PreR2 s base bytes len args 1 (safeM (componentValue m₀ args 8))
  o0 : PreOut s args len 0
  o1 : PreOut s args len 1
  w : ArgWr s

theorem PreAll.keepBody {m₀ : Mem} (h : RIn base bytes len args s) (A : PreAll base bytes len args m₀ s)
    {regs : List Reg} (K : Keeps regs s t) (sp : .esp ∉ regs)
    (F : Frame (rtBody base (byteAddr (args 0)) bytes len (s.gpr .esp)) s.mem t.mem) :
    PreAll base bytes len args m₀ t :=
  ⟨A.p0.keepBody h A.o0 K sp F, A.p1.keepBody h A.o1 K sp F, A.o0.keep K sp, A.o1.keep K sp, A.w.keep K sp⟩

theorem PreAll.get {m₀ : Mem} (A : PreAll base bytes len args m₀ s) {j : Nat} (hj : j < 2) :
    PreR2 s base bytes len args j (safeM (componentValue m₀ args (6 + 2 * j))) ∧ PreOut s args len j := by
  rcases (by omega_using [hj] : j = 0 ∨ j = 1) with rfl | rfl
  exacts [⟨A.p0, A.o0⟩, ⟨A.p1, A.o1⟩]

/-- The factors' steps with `pre` after `j` of them. -/
def StP (base : Addr) (bytes len : Nat) (args : Nat → BitVec 32) (sp : BitVec 32) (j : Nat) (t : State) : Prop :=
  Run (CrtExtra base bytes len args) base bytes len args sp t ∧ ∃ m₀ s₀, RIn base bytes len args s₀ ∧
    Comps base len args m₀ s₀.mem ∧ FacInv base bytes len args m₀ s₀ j t ∧ PreAll base bytes len args m₀ s₀

theorem powP_of {i j k W : Nat} {m₀ : Mem} {s₀ : State} (R : Run (CrtExtra base bytes len args) base bytes len args sp t)
    (h₀ : RIn base bytes len args s₀) (I : FacInv base bytes len args m₀ s₀ j t)
    (P : PreR2 s₀ base bytes len args i (safeM (componentValue m₀ args k))) (O : PreOut s₀ args len i)
    (Aw : ArgWr s₀) (H : PreHdr t base args i)
    (hf : val32 t.mem base (lo len (.slot .wide 10)) (cwc len .wide) = componentValue m₀ args k)
    (hW : w32 t.mem base lenOff = W) (hk : W = (args (k + 1)).toNat)
    (hfit : W ≤ bc len .half → 8 * preW args i ≤ bc len .half) :
    PowP (CrtExtra base bytes len args) base bytes len args sp 10 i W t := by
  refine ⟨⟨R, by rw [hf]; exact P.keepBody h₀ O I.keeps (by decide) I.frame, Aw.keep I.keeps, H⟩, hW,
    fun hle => ⟨?_, hfit hle⟩⟩
  have bhw := bc_le_wide len .half
  have cwh := bc_eq_cwc len .half
  have cww := bc_eq_cwc len .wide
  refine val32_low (b := cwc len .wide - cwc len .half)
    (by rw [show cwc len .half + (cwc len .wide - cwc len .half) = cwc len .wide by omega_arith]) ?_
  rw [hf]
  exact fits_half (i := k) (by rw [← hk]; exact hle)

theorem stepP_relCT {j : Nat} (hj : j < 2) (hc : SizedChecks true) (hlo : 64 ≤ len)
    (hl : (args (7 + 2 * j)).toNat < len) :
    RelCT isa (Both (StP base bytes len args sp j)) (factorStep true)
      (Both fun u => StP base bytes len args sp (j + 1) u ∧ u.zf = some (decide (j + 1 = 2))) := by
  have lb := len_le_bc len
  have fitW : 8 * preW args j ≤ bc len .wide := fitG_of (i := j) (c := .wide) hlo (by omega_using [hl, lb])
  have e6 : (if j = 1 then 8 else 6) = 6 + 2 * j := by rcases (by omega_using [hj] : j = 0 ∨ j = 1) with rfl | rfl <;> rfl
  have e7 : (if j = 1 then 9 else 7) = 7 + 2 * j := by rcases (by omega_using [hj] : j = 0 ∨ j = 1) with rfl | rfl <;> rfl
  have conv : ∀ {t}, StP base bytes len args sp j t →
      PowP (CrtExtra base bytes len args) base bytes len args sp 10 j (args (7 + 2 * j)).toNat t := by
    intro t ⟨R, m₀, s₀, h₀, c, I, A⟩
    have G := A.get hj
    have Q := preStep_of hj h₀ I A.p0 A.o0 A.p1 A.o1
    refine powP_of R h₀ I G.1 G.2 A.w Q.1.2 (k := 6 + 2 * j) ?_ ?_ (by rw [show 6 + 2 * j + 1 = 7 + 2 * j by omega_using []]) ?_
    · rw [I.f₁, e6]
    · rw [I.l₁, e7]
    · exact fun hle => fitG_of (i := j) (c := .half) hlo hle
  have tr : RelCT isa (Both (StP base bytes len args sp j)) (factorStep true) fun _ _ => True := by
    unfold factorStep
    refine VG.RelCT.seq ((powerP_relCT (Ex := CrtExtra base bytes len args) (base := base) (bytes := bytes)
      (len := len) (args := args) (sp := sp) fitW hc.p rhChecksP.1 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)).mono (fun _ _ h => ⟨_, conv h.1, conv h.2⟩) fun _ _ h => h)
      (VG.RelCT.taint (A := taint) τA (fun _ _ h => h.1.agree h.2) hc.swaps)
  have step : ∀ {t}, StP base bytes len args sp j t → WP isa (factorStep true) t
      (fun u => StP base bytes len args sp (j + 1) u ∧ u.zf = some (decide (j + 1 = 2))) := by
    intro t ⟨R, m₀, s₀, h₀, c, I, A⟩
    have Q := preStep_of hj h₀ I A.p0 A.o0 A.p1 A.o1
    refine WP.mono (facStep_ok c I.inp.crt.dpLen I.inp.crt.dqLen hj I (pc := some j) Q.1 Q.2) fun u ⟨I', Z⟩ => ?_
    have K := Keeps.of_common I.keeps I'.keeps
    exact ⟨⟨⟨I'.inp, R.2.1.keep K, (K.1 _ (by decide)).trans R.2.2⟩, m₀, s₀, h₀, c, I', A⟩, Z⟩
  exact (tr.wp (F₁ := fun (u : State) => StP base bytes len args sp (j + 1) u ∧ u.zf = some (decide (j + 1 = 2)))
    (F₂ := fun (u : State) => StP base bytes len args sp (j + 1) u ∧ u.zf = some (decide (j + 1 = 2)))
    fun _ _ h => ⟨step h.1, step h.2⟩).mono (fun _ _ h => h) fun _ _ h => h.2

/-- The factors' loop with `pre`, from runs with `n` factors left. -/
theorem loopP_relCT (hc : SizedChecks true) (hlo : 64 ≤ len) (h7 : (args 7).toNat < len) (h9 : (args 9).toNat < len)
    (n : Nat) :
    RelCT isa (Both fun t => 1 ≤ n ∧ n ≤ 2 ∧ StP base bytes len args sp (2 - n) t) (.loop (factorStep true) .ne)
      (Both (StP base bytes len args sp 2)) := by
  refine VG.RelCT.loop (M := isa) (fun n => Both fun t => 1 ≤ n ∧ n ≤ 2 ∧ StP base bytes len args sp (2 - n) t)
    (fun n => ?_) n
  by_cases hn : 1 ≤ n ∧ n ≤ 2
  swap
  · exact VG.RelCT.of_false fun _ _ h => hn ⟨h.1.1, h.1.2.1⟩
  obtain hl : (args (7 + 2 * (2 - n))).toNat < len := by
    rcases (by omega_arith : n = 1 ∨ n = 2) with rfl | rfl
    exacts [h9, h7]
  refine ((stepP_relCT (j := 2 - n) (by omega_arith) hc hlo hl).mono (fun _ _ h => ⟨h.1.2.2, h.2.2.2⟩) ?_)
  rintro s₁ s₂ ⟨⟨S₁, Z₁⟩, ⟨S₂, Z₂⟩⟩
  refine ⟨?_, fun x => ?_, fun e => ?_⟩
  · show s₁.zf.map (!·) = s₂.zf.map (!·)
    rw [Z₁, Z₂]
  · have n1 : 2 - n + 1 = 2 := by
      by_contra hn
      have : s₁.zf.map (!·) = some false := x
      rw [Z₁, decide_eq_false hn] at this; cases this
    rw [n1] at S₁ S₂
    exact ⟨S₁, S₂⟩
  · have e' : 2 - n + 1 ≠ 2 := fun h => by
      have : s₁.zf.map (!·) = some true := e
      rw [Z₁, h] at this; cases this
    refine ⟨1, by omega_arith, ⟨by decide, by decide, ?_⟩, ⟨by decide, by decide, ?_⟩⟩
    · rw [show 2 - 1 = 2 - n + 1 by omega_arith]; exact S₁
    · rw [show 2 - 1 = 2 - n + 1 by omega_arith]; exact S₂

theorem frontPCheck : ACheck (Prog.chain [importComponents, validatePre] (.block [])) := by
  dsimp only [ACheck]; taint_decide

theorem frontP_run (R : Run (CrtExtra base bytes len args) base bytes len args sp s)
    (A : PreAll base bytes len args s.mem s) :
    WP isa (Prog.chain [importComponents, validatePre] (.block [])) s fun u =>
      Run (CrtExtra base bytes len args) base bytes len args sp u ∧
        ∃ m₀, Comps base len args m₀ u.mem ∧ PreAll base bytes len args m₀ u :=
  frontPre_ok R.1 fun u hu F c _ K => WP.block_nil ⟨⟨hu, R.2.1.keep K, (K.1 _ (by decide)).trans R.2.2⟩, _, c,
    A.keepBody R.1 K (by decide) F⟩

theorem sizedP_relCT' (sp : BitVec 32) (hlo : 64 ≤ len) (h7 : (args 7).toNat < len) (h9 : (args 9).toNat < len) :
    RelCT isa (Both fun s => Run (CrtExtra base bytes len args) base bytes len args sp s ∧
      PreAll base bytes len args s.mem s) (CrtRt.sized true) fun _ _ => True := by
  have hc := sizedChecksP
  have lb := len_le_bc len
  have fitW : 8 * preW args 0 ≤ bc len .wide := fitG_of (i := 0) (c := .wide) hlo (by show (args 7).toNat ≤ _; omega_using [h7, lb])
  have conv2 : ∀ {t}, StP base bytes len args sp 2 t →
      PowP (CrtExtra base bytes len args) base bytes len args sp 10 0 (args 7).toNat t := by
    intro t ⟨R, m₀, s₀, h₀, c, I, A⟩
    exact powP_of R h₀ I A.p0 A.o0 A.w ⟨I.l₁, by rw [I.left]⟩ (k := 6) I.f₁ I.l₁ rfl
      fun hle => fitG_of (i := 0) (c := .half) hlo hle
  show RelCT isa _ (Prog.chain [importComponents, validatePre] (.seq (.block factorsInit)
    (.seq (.loop (factorStep true) .ne) (.seq (coefficient true) (.seq (recombine true) exportResult))))) _
  refine VG.RelCT.chain (VG.RelCT.seq (taint_both (fun _ _ X₁ X₂ => X₁.1.agree X₂.1) _ frontPCheck
    fun _ X => frontP_run X.1 X.2) ?_)
  refine VG.RelCT.seq (taint_both (F := fun u => 1 ≤ 2 ∧ 2 ≤ 2 ∧ StP base bytes len args sp (2 - 2) u)
    (fun _ _ X₁ X₂ => X₁.1.agree X₂.1) _ hc.init
    fun t ⟨R, m₀, c, A⟩ => WP.mono (factorsInit_ok R.1 c) fun u I =>
      ⟨by decide, by decide, ⟨I.inp, R.2.1.keep I.keeps, (I.keeps.1 _ (by decide)).trans R.2.2⟩, m₀, t, R.1, c,
        show FacInv base bytes len args m₀ t (2 - 2) u from I, A⟩) ?_
  refine VG.RelCT.seq (loopP_relCT hc hlo h7 h9 2) ?_
  refine VG.RelCT.seq ((coefficientP_relCT_W (W := (args 7).toNat) fitW
    (fun hle => fitG_of (i := 0) (c := .half) hlo hle) hc.co rhChecksP.2.1 rhChecksP.2.2).mono
    (fun _ _ h => ⟨conv2 h.1, conv2 h.2⟩) fun _ _ h => h) ?_
  exact VG.RelCT.taint (A := taint) τA (fun _ _ h => h.1.agree h.2) hc.back

theorem sizedP_relCT (sp : BitVec 32) :
    RelCT isa (Both fun s => Run (CrtExtra base bytes len args) base bytes len args sp s ∧
      PreAll base bytes len args s.mem s) (CrtRt.sized true) fun _ _ => True := by
  intro s₁ s₂ t₁ t₂ s₁' s₂' H
  have h := H.1.1.1
  exact sizedP_relCT' sp h.lower h.crt.pShort h.crt.qShort s₁ s₂ t₁ t₂ s₁' s₂' H

/-- Factor `i`'s cached value holds in `sized`'s narrowed runs too. -/
theorem PreR2.narrow {i p : Nat} (P : PreR2 s base bytes len args i p) :
    PreR2 (s.withRegions (s.rd ++ s.wr) (narrowW base bytes len args)) base bytes len args i p := by
  obtain ⟨r, hr, hc⟩ := P.arg.stack.read
  obtain ⟨r', hr', hc'⟩ := P.read
  exact ⟨⟨⟨⟨r, List.mem_append_left _ hr, hc⟩, P.arg.stack.apart⟩, P.arg.value⟩, P.hi, P.pos, P.lt, P.lt7, P.pos7,
    ⟨r', List.mem_append_left _ hr', hc'⟩, P.fit, P.apart, P.val, P.top, P.apartSp⟩

theorem PreOut.narrow {i : Nat} (O : PreOut s args len i) {R W : List Region} :
    PreOut (s.withRegions R W) args len i :=
  ⟨O.arg, O.val⟩

/-- What the runs of `sized true` from the states themselves need: `SizedAt`'s, `p q = n`, and both
factors' cached values. -/
def SizedAtP (base : Addr) (bytes len : Nat) (args : Nat → BitVec 32) (sp : BitVec 32) (s : State) : Prop :=
  SizedAt base bytes len args sp s ∧
    componentValue s.mem args 6 * componentValue s.mem args 8 = componentValue s.mem args 2 ∧
    PreR2 s base bytes len args 0 (safeM (componentValue s.mem args 6)) ∧
    PreR2 s base bytes len args 1 (safeM (componentValue s.mem args 8)) ∧
    PreOut s args len 0 ∧ PreOut s args len 1

theorem sizedNarrowP_relCT (sp : BitVec 32) :
    RelCT isa (Both (SizedAtP base bytes len args sp)) (CrtRt.sized true) fun _ _ => True := by
  refine relCT_narrow (Pn := Both fun s => Run (CrtExtra base bytes len args) base bytes len args sp s ∧
      PreAll base bytes len args s.mem s) (fun s => s.rd ++ s.wr)
    (fun _ => narrowW base bytes len args) (fun s₁ s₂ ⟨S₁, S₂⟩ => ?_) (sizedP_relCT sp)
  have cov : ∀ {s : State}, SizedAt base bytes len args sp s → Covers (narrowW base bytes len args) s.wr := by
    intro s S
    rintro a n ⟨r, hr, hc⟩
    simp only [narrowW, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact Covers.one S.1.crt.outWrite a n ⟨_, List.mem_singleton_self _, hc⟩
    · exact ⟨_, S.1.scratch.wr, hc⟩
  have wp : ∀ {s : State}, SizedAtP base bytes len args sp s →
      ∃ F, WP isa (CrtRt.sized true) (s.withRegions (s.rd ++ s.wr) (narrowW base bytes len args)) F :=
    fun S => ⟨_, sizedPre_ok (narrow_in S.1) S.1.2.2.1 S.2.1 S.2.2.1.narrow S.2.2.2.2.1.narrow S.2.2.2.1.narrow
      S.2.2.2.2.2.narrow⟩
  have pre : ∀ {s : State}, SizedAtP base bytes len args sp s →
      PreAll base bytes len args s.mem (s.withRegions (s.rd ++ s.wr) (narrowW base bytes len args)) := by
    intro s S
    refine ⟨S.2.2.1.narrow, S.2.2.2.1.narrow, S.2.2.2.2.1.narrow, S.2.2.2.2.2.narrow, fun r hr => ?_⟩
    simp only [State.withRegions, narrowW, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact S.2.2.2.2.1.arg
    · exact S.2.2.1.arg.stack.apart
  exact ⟨Covers.append_left (Covers.refl _) (Covers.right (cov S₁.1)), cov S₁.1,
    Covers.append_left (Covers.refl _) (Covers.right (cov S₂.1)), cov S₂.1, wp S₁, wp S₂,
    ⟨narrow_run S₁.1, pre S₁⟩, ⟨narrow_run S₂.1, pre S₂⟩⟩

end

end VG.Proof.Bignum.X86.CrtRt

end

/-! # `vg_rsa_private_crt_precomputed` on x86 against its contract

As `vg_rsa_private_crt` (`TimeTop.lean`), with `sized true` related by
`sizedNarrowP_relCT` from what each run keeps (`SideP`): constant time but
for the modulus and the pointer to `pre` (`constantTimeP`), and with
`correctP`, `verifiedP`.
-/

-- separate module: `vg_rsa_private_crt_precomputed`'s constant time builds in parallel with the wrapper's correctness (`PrivP.Fn`).

@[expose] public section

namespace VG.Proof.Bignum.X86.CrtRt

open VG VG.X86 VG.X86.Wp VG.Impl.Mont.X86 VG.Impl.Bignum.X86 VG.Impl.Bignum.X86.CrtRt VG.Proof.Mont
open VG.Proof.Mont.X86 VG.Proof.Mont.X86.Rt VG.Proof.Bignum.X86
open VG.Proof.Bignum.X86.Crt (componentValue Pair)
open VG.Proof.Dsa.X86 (argumentPointer wp_result)
open VG.Proof.Bignum.X86.PublicRt (setWidth_toNat)

section
variable {s t : State} {base : Addr} {bytes len : Nat} {args : Nat → BitVec 32} {sp : BitVec 32}

/-- What each run keeps from the entry on, with `pre`: `Side`'s, `p q = n`, and each factor's cached
value if the factor is above one. -/
def SideP (base : Addr) (bytes len : Nat) (args : Nat → BitVec 32) (sp : BitVec 32) (s : State) : Prop :=
  Side base bytes len args sp s ∧
    componentValue s.mem args 6 * componentValue s.mem args 8 = componentValue s.mem args 2 ∧
    (1 < componentValue s.mem args 6 → PreR2 s base bytes len args 0 (componentValue s.mem args 6)) ∧
    (1 < componentValue s.mem args 8 → PreR2 s base bytes len args 1 (componentValue s.mem args 8)) ∧
    PreOut s args len 0 ∧ PreOut s args len 1

theorem SideP.keep (S : SideP base bytes len args sp s) {regs : List Reg} (K : Keeps regs s t)
    (di : .edi ∉ regs) (sp' : .esp ∉ regs) (m : t.mem = s.mem) : SideP base bytes len args sp t := by
  obtain ⟨S, pq, P0, P1, O0, O1⟩ := S
  refine ⟨S.keep K di sp' (by rw [m]; exact Outside.refl _ _ _ _), by rw [m]; exact pq, ?_, ?_, O0.keep K sp',
    O1.keep K sp'⟩
  · rw [m]; exact fun g => (P0 g).keepM K sp' m
  · rw [m]; exact fun g => (P1 g).keepM K sp' m

theorem sizedAtP_of (S : SideP base bytes len args sp s)
    (valid : Spec.Rsa.modulusValid (componentValue s.mem args 2) len = true) :
    SizedAtP base bytes len args sp s := by
  obtain ⟨S, pq, P0, P1, O0, O1⟩ := S
  obtain ⟨odd, pN, qN⟩ := S.1.crt.factor_bounds valid
  obtain ⟨q1, qo⟩ := VG.Proof.Bignum.factor_facts pq pN odd
  obtain ⟨p1, po⟩ := VG.Proof.Bignum.factor_facts (by rw [Nat.mul_comm]; exact pq) qN odd
  refine ⟨⟨S.1, S.2.1, valid, S.2.2⟩, pq, ?_, ?_, O0, O1⟩
  · rw [safeM_of p1 po]; exact P0 p1
  · rw [safeM_of q1 qo]; exact P1 q1

theorem bodyP_relCT (sp : BitVec 32) :
    RelCT isa (fun s t => SideP base bytes len args sp s ∧ SideP base bytes len args sp t ∧
      Spec.Rsa.bytesAt s.mem (byteAddr (args 2)) len = Spec.Rsa.bytesAt t.mem (byteAddr (args 2)) len)
      (CrtRt.body true) (fun _ _ => True) := by
  let R := fun s t => (SideP base bytes len args sp s ∧ SideP base bytes len args sp t) ∧
    ∃ b : Bool, s.zf = some b ∧ t.zf = some b ∧
      (b = true → Spec.Rsa.modulusValid (componentValue s.mem args 2) len = true ∧
        Spec.Rsa.modulusValid (componentValue t.mem args 2) len = true)
  have Branch : RelCT isa R (.ite .e (CrtRt.sized true) PublicFn.failure) (fun _ _ => True) := by
    apply VG.RelCT.ite (M := isa) (c := .e) (P := R)
    · intro s t ⟨_, b, Zs, Zt, _⟩
      exact Zs.trans Zt.symm
    · intro s t tr ur sf tf ⟨⟨⟨S₁, S₂⟩, b, Zs, _, V⟩, Z⟩ E F
      have B : b = true := by
        change s.zf = some true at Z
        exact Option.some.inj (Zs.symm.trans Z)
      exact sizedNarrowP_relCT sp _ _ _ _ _ _ ⟨sizedAtP_of S₁ (V B).1, sizedAtP_of S₂ (V B).2⟩ E F
    · exact (Crt.failure_relCT base bytes len args).mono (fun _ _ H => H.1.1.1.1.pair H.1.1.2.1) (fun _ _ h => h)
  apply VG.RelCT.assoc
  intro s t tr ur sf tf ⟨S₁, S₂, N⟩ E F
  have modulus : ∀ {m : Mem} {x : State}, SideP base bytes len args sp x →
      componentValue m args 2 = Spec.Rsa.os2ip (Spec.Rsa.bytesAt m (byteAddr (args 2)) len) := by
    intro m x S
    unfold componentValue
    change Spec.Rsa.os2ip (Spec.Rsa.bytesAt m (byteAddr (args 2)) (args 3).toNat) = _
    rw [S.1.1.crt.modulus_length]
  cases E with
  | @seq _ _ _ u _ _ _ E1 E2 =>
    cases F with
    | @seq _ _ _ v _ _ _ F1 F2 =>
      have T1 := (Crt.modulus_relCT base bytes len args _ _ _ _ _ _ (S₁.1.pair S₂.1) E1 F1).1
      obtain ⟨Zs, Ms, Ks⟩ := wp_result (Crt.modulus_ok S₁.1.1.crt) E1
      obtain ⟨Zt, Mt, Kt⟩ := wp_result (Crt.modulus_ok S₂.1.1.crt) F1
      have U₁ := S₁.keep Ks (by decide) (by decide) Ms
      have U₂ := S₂.keep Kt (by decide) (by decide) Mt
      have Relation : R u v := ⟨⟨U₁, U₂⟩, _, Zs, by rw [N]; exact Zt, fun hb => ⟨?_, ?_⟩⟩
      · have T2 := (Branch _ _ _ _ _ _ Relation E2 F2).1
        exact ⟨by rw [T1, T2], trivial⟩
      · rw [modulus U₁, Ms]; exact hb
      · rw [modulus U₂, Mt, ← N]; exact hb

theorem PreR2.congrArgs {i p : Nat} {args' : Nat → BitVec 32} (P : PreR2 s base bytes len args i p)
    (e : ∀ j < 20, args' j = args j) : PreR2 s base bytes len args' i p := by
  have hi := P.hi
  have a7 := e 7 (by decide)
  have ai : args' (7 + 2 * i) = args (7 + 2 * i) := e _ (by omega_using [hi])
  have aw : preW args' i = preW args i := by simp only [preW, ai]
  have ao : preOff args' i = preOff args i := by simp only [preOff, a7]
  have ap : args' preArg = args preArg := e _ (by decide)
  exact ⟨⟨P.arg.stack, by rw [ap]; exact P.arg.value⟩, P.hi, by rw [ai]; exact P.pos, by rw [ai]; exact P.lt,
    by rw [a7]; exact P.lt7, by rw [a7]; exact P.pos7, by rw [ap, ao, aw]; exact P.read,
    by rw [ap, ao, aw]; exact P.fit, by rw [ap, ao, aw]; exact P.apart, by rw [ap, ao, aw]; exact P.val, P.top,
    by rw [ap, ao, aw]; exact P.apartSp⟩

theorem PreOut.congrArgs {i : Nat} {args' : Nat → BitVec 32} (O : PreOut s args len i) (hi : i ≤ 1)
    (e : ∀ j < 20, args' j = args j) : PreOut s args' len i := by
  have a0 := e 0 (by decide)
  have a7 := e 7 (by decide)
  have ai : args' (7 + 2 * i) = args (7 + 2 * i) := e _ (by omega_using [hi])
  have aw : preW args' i = preW args i := by simp only [preW, ai]
  have ao : preOff args' i = preOff args i := by simp only [preOff, a7]
  have ap : args' preArg = args preArg := e _ (by decide)
  exact ⟨by rw [a0]; exact O.arg, by rw [ap, ao, aw, a0]; exact O.val⟩

theorem componentValue_congr {m : Mem} {args' : Nat → BitVec 32} {i : Nat} (e : ∀ j < 20, args' j = args j)
    (hi : i + 1 < 20) : componentValue m args' i = componentValue m args i := by
  unfold componentValue; rw [e i (by omega_using [hi]), e (i + 1) hi]

theorem SideP.congrArgs {args' : Nat → BitVec 32} (S : SideP base bytes len args sp s)
    (e : ∀ j < 20, args' j = args j) : SideP base bytes len args' sp s := by
  obtain ⟨⟨h, esp, d0, d1, d2⟩, pq, P0, P1, O0, O1⟩ := S
  have c : ∀ i, i + 1 < 20 → componentValue s.mem args' i = componentValue s.mem args i :=
    fun i hi => componentValue_congr e hi
  refine ⟨⟨In.ofInputs (h.crt.argsEq fun i hi => (e i (by omega_using [hi])).symm) h.need
      (by rw [e 16 (by decide)]; exact h.hbase) (by rw [e 17 (by decide)]; exact h.hbytes), esp,
      by rw [e 0 (by decide)]; exact d0, d1, by rw [e 0 (by decide)]; exact d2⟩, ?_, ?_, ?_, O0.congrArgs (by decide) e, O1.congrArgs (by decide) e⟩
  · rw [c 6 (by decide), c 8 (by decide), c 2 (by decide)]; exact pq
  · rw [c 6 (by decide)]; exact fun g => (P0 g).congrArgs e
  · rw [c 8 (by decide)]; exact fun g => (P1 g).congrArgs e

end

theorem argumentsP {s t : State} (H : (privateCrtPrecomputedContract abi 96).pub s t) :
    s.gpr .esp = t.gpr .esp ∧ ∀ i < 20, arg s i = arg t i := by
  sig_pub [privateCrtPrecomputedContract, privateCrtPrecomputedSig, Proof.Rsa.privateCrtSig, abi, argSlots, argVal,
    argBytes] at H
  sig_split H
  constructor
  · assumption
  · intro i hi
    have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨
      i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 := by omega_using [hi]
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl <;> with_reducible assumption

theorem modulusBytesP {s t : State} (H : (privateCrtPrecomputedContract abi 96).pub s t) :
    Spec.Rsa.bytesAt s.mem (argumentPointer s 2) (arg s 3).toNat =
      Spec.Rsa.bytesAt t.mem (argumentPointer t 2) (arg t 3).toNat := by
  have Leak : (Spec.Rsa.bytesAt s.mem (argumentPointer s 2) (arg s 3).toNat).map (·.toNat) =
      (Spec.Rsa.bytesAt t.mem (argumentPointer t 2) (arg t 3).toNat).map (·.toNat) := by
    sig_pub [privateCrtPrecomputedContract, privateCrtPrecomputedSig, Proof.Rsa.privateCrtSig, abi, argSlots, argVal,
      argBytes] at H
    exact H.2.1
  exact (List.map_inj_right (fun x y h => BitVec.eq_of_toNat_eq h)).mp Leak

/-- What each run keeps from the entry on, from the contract. -/
theorem sideP_entry {s u : State} (A : CrtABIP s)
    (I : Crt.Inputs (argumentPointer s 16) ((arg s 17).toNat * 8) (arg s 3).toNat (arg s) u)
    (K : Keeps [.eax, .edi] s u) (O : Outside (argumentPointer s 16) 0 ((arg s 17).toNat * 8) s.mem u.mem) :
    SideP (argumentPointer s 16) ((arg s 17).toNat * 8) (arg s 3).toNat (arg s) (s.gpr .esp) u := by
  have R := A.res
  have need := need_le A.lengths.1 A.scratchLength
  have hb : (arg s 16).toNat = (argumentPointer s 16).toNat := (setWidth_toNat _).symm
  have espu : u.gpr .esp = s.gpr .esp := K.1 _ (by decide)
  have high : (arg s 17).toNat * 8 ≤ 2 ^ 64 := by have := A.scratchBound; omega_using []
  have sub72 := pre_sub 72 80 (by decide) (argAddr s 0)
  have bound : (s.gpr .esp).toNat + 4 + 72 ≤ 2 ^ 32 := by have := A.stackBound; omega_using [this]
  have B (i : Nat) (hi : i ∈ Crt.componentArguments) :
      Spec.Rsa.bytesAt u.mem (byteAddr (arg s i)) (arg s (i + 1)).toNat =
        Spec.Rsa.bytesAt s.mem (byteAddr (arg s i)) (arg s (i + 1)).toNat := by
    apply VG.Proof.Bignum.scratch_bytes O (by have := (arg s (i + 1)).isLt; omega_using [])
    simp only [Crt.componentArguments, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact A.nScratch
    · exact A.inScratch
    · exact A.pScratch
    · exact A.qScratch
    · exact A.dpScratch
    · exact A.dqScratch
    · exact A.qiScratch
  have C (i : Nat) (hi : i ∈ Crt.componentArguments) :
      componentValue u.mem (arg s) i = componentValue s.mem (arg s) i := by
    unfold componentValue; rw [B i hi]
  have Fe : Frame [⟨argumentPointer s 16, (arg s 17).toNat * 8⟩] s.mem u.mem := by
    have F := VG.Proof.Bignum.outside_frame O (by omega_using [])
    simpa only [off, BitVec.add_zero] using F
  have keepP : ∀ {i p : Nat}, PreR2 s (argumentPointer s 16) ((arg s 17).toNat * 8) (arg s 3).toNat (arg s) i p →
      PreR2 u (argumentPointer s 16) ((arg s 17).toNat * 8) (arg s 3).toNat (arg s) i p := fun P =>
    P.keep K (by decide) Fe (fun r hr => by rw [List.mem_singleton.mp hr]; exact (P.apart_sub fun _ h => h).1)
      (fun r hr => by rw [List.mem_singleton.mp hr]; exact (P.apart_sub fun _ h => h).2)
  refine ⟨⟨In.ofInputs I need hb rfl, espu, ?_, ?_, ?_⟩, ?_, ?_, ?_, (preOut_of A (i := 0) (by decide)).keep K (by decide),
    (preOut_of A (i := 1) (by decide)).keep K (by decide)⟩
  · rw [espu, ← A.outLength]
    exact VG.X86.Taint.frame_disjoint (n := 72) bound A.retOut (A.outArgs.symm.sub_left sub72)
  · rw [espu]
    exact VG.X86.Taint.frame_disjoint (n := 72) bound A.retScratch (A.scratchArgs.symm.sub_left sub72)
  · rw [espu, ← A.outLength]; exact room4_of_below A.belowOut
  · rw [C 6 (by decide), C 8 (by decide), C 2 (by decide)]; exact A.product
  · intro g; rw [C 6 (by decide)] at g ⊢; exact keepP (preR2_of A (i := 0) (by decide) g)
  · intro g; rw [C 8 (by decide)] at g ⊢; exact keepP (preR2_of A (i := 1) (by decide) g)

theorem operationP_trace {s t : State} (A : CrtABIP s) (B : CrtABIP t)
    (args : ∀ i < 20, arg s i = arg t i) (SP : s.gpr .esp = t.gpr .esp)
    (N : Spec.Rsa.bytesAt s.mem (argumentPointer s 2) (arg s 3).toNat =
      Spec.Rsa.bytesAt t.mem (argumentPointer t 2) (arg t 3).toNat)
    {tr ur : List Leak} {sf tf : State}
    (E : Exec isa (CrtRt.code true) s tr sf) (F : Exec isa (CrtRt.code true) t ur tf) : tr = ur := by
  have A2 := args 2 (by decide)
  have A3 := args 3 (by decide)
  have A8 := args 16 (by decide)
  have A9 := args 17 (by decide)
  cases E with
  | @seq _ _ _ u _ _ _ E1 Erest =>
    cases F with
    | @seq _ _ _ v _ _ _ F1 Frest =>
      have T1 := (Crt.entry_relCT _ _ _ _ _ _
        ⟨SP, A8, (A.res.args 16 (by decide)).readSrc, (B.res.args 16 (by decide)).readSrc⟩ E1 F1).1
      obtain ⟨Is, _, Ks, Os⟩ := wp_result (Crt.installedG_ok A.res) E1
      obtain ⟨It, _, Kt, Ot⟩ := wp_result (Crt.installedG_ok B.res) F1
      have Iv : Crt.Inputs (argumentPointer s 16) ((arg s 17).toNat * 8) (arg s 3).toNat (arg s) v := by
        have J := It.argsEq (fun i hi => (args i (by omega_using [hi])).symm)
        simpa only [argumentPointer, ← A8, ← A9, ← A3] using J
      have Ov : VG.Proof.Mont.Outside (argumentPointer s 16) 0 ((arg s 17).toNat * 8) t.mem v.mem := by
        simpa only [argumentPointer, ← A8, ← A9] using Ot
      have Su := sideP_entry A Is Ks Os
      have Sv : SideP (argumentPointer s 16) ((arg s 17).toNat * 8) (arg s 3).toNat (arg s) (s.gpr .esp) v := by
        have S := (sideP_entry B It Kt Ot).congrArgs (args' := arg s) args
        simpa only [argumentPointer, ← A8, ← A9, ← A3, ← SP] using S
      have Ns := scratch_bytes Os (by have := A.lengths.2; omega_using []) (Is.apart 2 (by decide))
      have Nt := scratch_bytes Ov (by have := A.lengths.2; omega_using []) (Iv.apart 2 (by decide))
      have NN : Spec.Rsa.bytesAt u.mem (byteAddr (arg s 2)) (arg s 3).toNat =
          Spec.Rsa.bytesAt v.mem (byteAddr (arg s 2)) (arg s 3).toNat := by
        rw [Ns, Nt]
        simpa only [argumentPointer, byteAddr, ← A2, ← A3] using N
      cases Erest with
      | @seq _ _ _ w _ _ _ E2 E3 =>
        cases Frest with
        | @seq _ _ _ z _ _ _ F2 F3 =>
          have T2 := (bodyP_relCT (s.gpr .esp) _ _ _ _ _ _ ⟨Su, Sv, NN⟩ E2 F2).1
          obtain ⟨_, Ksu⟩ := wp_result (bodyP_ok Su.1.1 Su.2.1 Su.2.2.1 Su.2.2.2.2.1 Su.2.2.2.1 Su.2.2.2.2.2) E2
          obtain ⟨_, Ktv⟩ := wp_result (bodyP_ok Sv.1.1 Sv.2.1 Sv.2.2.1 Sv.2.2.2.2.1 Sv.2.2.2.1 Sv.2.2.2.2.2) F2
          have Agree : VG.X86.Taint.Agree (VG.Proof.Mont.X86.Dynamic.workspaceTaint false) w z :=
            agree_regs (by
              intro r hr
              obtain rfl := List.mem_singleton.mp hr
              rw [Ksu.1 _ (by decide), Ktv.1 _ (by decide)]
              exact (Su.1.pair Sv.1).agree.rf.1 _ (by decide))
          have T3 := (Crt.restore_relCT _ _ _ _ _ _ Agree E3 F3).1
          rw [T1, T2, T3]

theorem constantTimeP : ConstantTime isa (privateCrtPrecomputedContract abi 96).pre
    (privateCrtPrecomputedContract abi 96).pub (CrtRt.code true) := by
  intro s t tr ur sf tf S T H E F
  have Args := argumentsP H
  exact operationP_trace (crtABIP_of S) (crtABIP_of T) Args.2 Args.1 (modulusBytesP H) E F

/-- `satState` with `pre`'s four zero words, the values of the zero factors. -/
def satStateP : State where
  gpr r := if r = .esp then 0x20000 else 0
  cf := none
  zf := none
  sf := none
  of := none
  mem a := if a = 0x20005 then 16
    else if a = 0x20008 then 64
    else if a = 0x2000d then 32
    else if a = 0x20010 then 64
    else if a = 0x20015 then 48
    else if a = 0x20018 then 64
    else if a = 0x2001d then 64
    else if a = 0x20020 then 1
    else if a = 0x20025 then 80
    else if a = 0x20028 then 1
    else if a = 0x2002d then 96
    else if a = 0x20030 then 1
    else if a = 0x20035 then 112
    else if a = 0x20038 then 1
    else if a = 0x2003d then 128
    else if a = 0x20040 then 1
    else if a = 0x20045 then 144
    else if a = 0x20048 then 32
    else if a = 0x20049 then 4
    else if a = 0x2004d then 0xc0
    else if a = 0x20050 then 4 else 0
  rd := [⟨8192, 64⟩, ⟨12288, 64⟩, ⟨16384, 1⟩, ⟨20480, 1⟩, ⟨24576, 1⟩, ⟨28672, 1⟩, ⟨32768, 1⟩, ⟨49152, 32⟩]
  wr := [⟨4096, 64⟩, ⟨36864, 8448⟩, ⟨0x20004, 80⟩]

/-- The arguments of `satStateP`. -/
def satArgP (j : Nat) : BitVec 32 :=
  if j = 0 then 4096 else if j = 1 then 64 else if j = 2 then 8192 else if j = 3 then 64
  else if j = 4 then 12288 else if j = 5 then 64 else if j = 6 then 16384 else if j = 7 then 1
  else if j = 8 then 20480 else if j = 9 then 1 else if j = 10 then 24576 else if j = 11 then 1
  else if j = 12 then 28672 else if j = 13 then 1 else if j = 14 then 32768 else if j = 15 then 1
  else if j = 16 then 36864 else if j = 17 then 1056 else if j = 18 then 49152 else 4

theorem satP_pre_of {s : State} (hsp : s.gpr .esp = 0x20000) (ha : ∀ j < 20, arg s j = satArgP j)
    (hrd : s.rd = satStateP.rd) (hwr : s.wr = satStateP.wr)
    (hk : Spec.Rsa.wordsAt s.mem 49152 4 =
      Spec.Rsa.primeR2 (Spec.Rsa.bytesAt s.mem 16384 1) ++ Spec.Rsa.primeR2 (Spec.Rsa.bytesAt s.mem 20480 1))
    (hp : Spec.Rsa.os2ip (Spec.Rsa.bytesAt s.mem 16384 1) * Spec.Rsa.os2ip (Spec.Rsa.bytesAt s.mem 20480 1) =
      Spec.Rsa.os2ip (Spec.Rsa.bytesAt s.mem 8192 64)) :
    (privateCrtPrecomputedContract abi 96).pre s := by
  have e : argAddr s 0 = 0x20004 := by simp only [argAddr, hsp]; rfl
  sig_pre [privateCrtPrecomputedContract, privateCrtPrecomputedSig, Proof.Rsa.privateCrtSig, abi, argSlots,
      argVal, argBytes, stackBelow]
  simp only [ha 0 (by decide), ha 1 (by decide), ha 2 (by decide), ha 3 (by decide), ha 4 (by decide),
    ha 5 (by decide), ha 6 (by decide), ha 7 (by decide), ha 8 (by decide), ha 9 (by decide), ha 10 (by decide),
    ha 11 (by decide), ha 12 (by decide), ha 13 (by decide), ha 14 (by decide), ha 15 (by decide),
    ha 16 (by decide), ha 17 (by decide), ha 18 (by decide), ha 19 (by decide), hsp, hrd, hwr, e, satArgP,
    Nat.reduceEqDiff, ↓reduceIte]
  sig_and_intros
  all_goals first
    | rfl
    | decide
    | exact Region.disjoint_of_sep (by decide)
    | exact hk
    | exact hp
    | (simp only [Spec.Rsa.lenValid]; decide)

theorem satP_args : ∀ j < 20, arg satStateP j = satArgP j := by decide

theorem satP_words : Spec.Rsa.wordsAt satStateP.mem 49152 4 =
    Spec.Rsa.primeR2 (Spec.Rsa.bytesAt satStateP.mem 16384 1) ++
      Spec.Rsa.primeR2 (Spec.Rsa.bytesAt satStateP.mem 20480 1) := by
  decide +kernel

theorem satP_product : Spec.Rsa.os2ip (Spec.Rsa.bytesAt satStateP.mem 16384 1) *
    Spec.Rsa.os2ip (Spec.Rsa.bytesAt satStateP.mem 20480 1) = Spec.Rsa.os2ip (Spec.Rsa.bytesAt satStateP.mem 8192 64) := by
  decide +kernel

theorem satisfiableP : ∃ s, (privateCrtPrecomputedContract abi 96).pre s :=
  ⟨satStateP, satP_pre_of rfl satP_args rfl rfl satP_words satP_product⟩

theorem verifiedP : Verified target (CrtRt.code true) (privateCrtPrecomputedContract abi 96) :=
  ⟨correctP, constantTimeP, satisfiableP⟩

end VG.Proof.Bignum.X86.CrtRt
