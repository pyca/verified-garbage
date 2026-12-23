module

public import VerifiedGarbage.Proof.Weierstrass.X86_64.TComb
public import VerifiedGarbage.Proof.Weierstrass.HambTop
public import VerifiedGarbage.Proof.Weierstrass.Hamburg
public import VerifiedGarbage.Impl.Weierstrass.X86_64.TCombGeneral
public import VerifiedGarbage.Proof.Framework.X86_64.XmmKeep
import VerifiedGarbage.Proof.Weierstrass.X86_64.Loop
import VerifiedGarbage.Proof.Weierstrass.X86_64.WinJacOddP
import VerifiedGarbage.Proof.Weierstrass.X86_64.TCombSelectPass
import VerifiedGarbage.Proof.Weierstrass.X86_64.TCombSelectY
import VerifiedGarbage.Proof.Weierstrass.X86_64.TCombSelect
import VerifiedGarbage.Proof.Weierstrass.X86_64.Copy
import VerifiedGarbage.Proof.Weierstrass.X86_64.TCombDigit
import VerifiedGarbage.Proof.Weierstrass.X86_64.Bits
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd

/-!
# Hamburg's signed comb on x86-64: a comb's entry

What `TCombCfg.combH` and `TCombCfg.combHJ` (`Impl/Weierstrass/X86_64/TCombGeneral.lean`,
`TCombHJ.lean`) share: a digit (`hdigit_ok`) is read from the table of bits
by Horner's rule over the teeth `s` bits apart (`hornerStride_ok`), its top
tooth the sign (`hsignMask_ok`); the entry is selected as the unsigned
comb's is (`selectL_ok`) and negated when the top tooth is clear
(`hentry_ok`), so that `E` represents `[hDig B w s c i]P`, affine.
-/

@[expose] public section

namespace VG.Proof.Weierstrass.X86_64

open VG VG.X86_64 VG.Impl.Mont.X86_64 VG.Impl.Mont VG.Impl.Weierstrass.X86_64 VG.Impl.Weierstrass
open VG.Proof.Mont.X86_64 VG.Proof.Mont VG.Proof.Weierstrass
open VG.Proof.X25519.X86_64 (Keeps Keeps.trans Keeps.mono)
open Spec.Weierstrass

/-! ## The selection by a loop -/

theorem simm32_eq {v : Nat} (hv : v < 2 ^ 31) : (BitVec.ofNat 32 v).signExtend 64 = BitVec.ofNat 64 v := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.signExtend_eq_setWidth_of_msb_false (by
    rw [BitVec.msb_eq_false_iff_two_mul_lt, BitVec.toNat_ofNat]; omega_arith), BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat]
  omega_arith

theorem ofNat_sub_one {j : Nat} (h : 1 ≤ j) (hj : j < 2 ^ 64) :
    BitVec.ofNat 64 j - BitVec.ofNat 64 1 = BitVec.ofNat 64 (j - 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega_arith

theorem ofNat_beq_zero {j : Nat} (hj : j < 2 ^ 64) : (BitVec.ofNat 64 j == 0) = decide (j = 0) := by
  by_cases h : j = 0
  · subst h; rfl
  · rw [decide_eq_false h]
    apply beq_false_of_ne
    intro he
    have := congrArg BitVec.toNat he
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hj] at this
    exact h this

/-- What `selInitL` sets up. -/
theorem selInitL_ok (K : TCombCfg) (s : State) {a : Nat} (hn : K.M.n ≤ 10) (ha : a < 2 ^ 31)
    (h8 : s.gpr .r8 = BitVec.ofNat 64 a) (hH : K.H < 2 ^ 31) :
    WP isa (.block K.selInitL) s fun t =>
      t.xmm .xmm13 = bcast32 (BitVec.ofNat 32 a) ∧ t.xmm .xmm12 = bcast32 (BitVec.ofNat 32 1) ∧
      t.xmm .xmm11 = bcast32 (BitVec.ofNat 32 1) ∧ (∀ c < K.M.n, t.xmm (selAcc c) = 0) ∧
      t.gpr .rcx = BitVec.ofNat 64 K.H ∧ XKeep [.rcx] (fun _ => True) s t := by
  rw [TCombCfg.selInitL, WP.block_append_iff, WP.block_append_iff]
  refine WP.mono (selSetX_ok s ha h8) fun s₁ ⟨x13, x12, x11, k₁⟩ => ?_
  refine WP.mono (clearAcc_ok K.M.n (by omega_arith) s₁) fun s₂ ⟨a₂, k₂⟩ => ?_
  have hne : ∀ r, r = XReg.xmm11 ∨ r = .xmm12 ∨ r = .xmm13 → ¬ ∃ c < K.M.n, r = selAcc c := by
    rintro r hr ⟨c, hc, rfl⟩
    obtain ⟨n11, n12, n13, -⟩ := selAcc_neX c (by omega_arith)
    rcases hr with h | h | h
    exacts [n11 h, n12 h, n13 h]
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, readSrc32, Option.map_some, Option.some.injEq,
    exists_eq_left', State.setReg32, RegUpd.gpr_setReg, ite_true]
  refine ⟨?_, ?_, ?_, fun c hc => ?_, ?_, fun r hr => ?_, ?_, ?_, ?_, fun _ h => absurd trivial h⟩
  · rw [RegUpd.xmm_setReg, k₂.xmm _ (hne _ (by simp)), x13]
  · rw [RegUpd.xmm_setReg, k₂.xmm _ (hne _ (by simp)), x12]
  · rw [RegUpd.xmm_setReg, k₂.xmm _ (hne _ (by simp)), x11]
  · rw [RegUpd.xmm_setReg, a₂ c hc]
  · exact imm32_eq hH
  · simp only [List.mem_singleton] at hr
    simp only [RegUpd.gpr_setReg, hr, ite_false]
    rw [k₂.gpr r List.not_mem_nil, k₁.gpr r (by simpa using hr)]
  · show s₂.mem = s.mem; rw [k₂.mem, k₁.mem]
  · show s₂.rd = s.rd; rw [k₂.rd, k₁.rd]
  · show s₂.wr = s.wr; rw [k₂.wr, k₁.wr]

/-- What holds with `j` entries of the table at `X` left. -/
structure SelInvL (K : TCombCfg) (X : Addr) (a : Nat) (s₀ : State) (j : Nat) (s : State) : Prop where
  le : j ≤ K.H
  rdx : s.gpr .rdx = X + BitVec.ofNat 64 (16 * K.M.n * (K.H - j))
  rcx : s.gpr .rcx = BitVec.ofNat 64 j
  x13 : s.xmm .xmm13 = bcast32 (BitVec.ofNat 32 a)
  x12 : s.xmm .xmm12 = bcast32 (BitVec.ofNat 32 1)
  x11 : s.xmm .xmm11 = bcast32 (BitVec.ofNat 32 (K.H - j + 1))
  acc : ∀ c < K.M.n, s.xmm (selAcc c) = accVal s₀.mem X (16 * K.M.n) (16 * ·) a (K.H - j) c
  keep : XKeep [.rcx, .rdx] (fun _ => True) s₀ s

theorem selBodyL_ok (K : TCombCfg) {X : Addr} {a : Nat} {s₀ : State} (hn : K.M.n ≤ 10) (ha : a < 2 ^ 31)
    (hH : K.H < 2 ^ 31) (hnb : 16 * K.M.n < 2 ^ 31)
    (hr : ∀ e < K.H, ∀ c < K.M.n, InRegions (s₀.rd ++ s₀.wr) (X + BitVec.ofNat 64 (16 * K.M.n * e + 16 * c)) 16)
    (j : Nat) (s : State) (h1 : 1 ≤ j) (I : SelInvL K X a s₀ j s) :
    WP isa (.block K.selBodyL) s fun s' => SelInvL K X a s₀ (j - 1) s' ∧ s'.zf = some (decide (j - 1 = 0)) := by
  have hle := I.le
  rw [TCombCfg.selBodyL, selEntryX, List.append_assoc, WP.block_append_iff]
  refine WP.mono (selMaskX_ok s ha (show K.H - j + 1 < 2 ^ 31 by omega_arith) I.x13 I.x12 I.x11)
    fun s₁ ⟨x₁, c₁, k₁⟩ => ?_
  rw [WP.block_append_iff]
  have eA : ∀ c, X + BitVec.ofNat 64 (16 * K.M.n * (K.H - j)) + BitVec.ofNat 64 (16 * K.M.n * (1 - 1) + 16 * c) =
      X + BitVec.ofNat 64 (16 * K.M.n * (K.H - j) + 16 * c) := fun c => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.sub_self, Nat.mul_zero, Nat.zero_add]
  refine WP.mono (selSteps_ok (X := X + BitVec.ofNat 64 (16 * K.M.n * (K.H - j))) (po := (16 * ·)) (st := 16 * K.M.n)
    (m := 1) (by omega_arith) K.M.n (Nat.le_refl _) s₁ (by rw [k₁.gpr _ List.not_mem_nil, I.rdx]) (fun c hc => by
      rw [k₁.rd, k₁.wr, I.keep.rd, I.keep.wr, eA]; exact hr _ (by omega_arith) c hc)) fun s₂ ⟨a₂, k₂⟩ => ?_
  have hne : ∀ r, r = XReg.xmm11 ∨ r = .xmm12 ∨ r = .xmm13 → ¬ ((∃ c < K.M.n, r = selAcc c) ∨ r = .xmm14) := by
    rintro r hr (⟨c, hc, rfl⟩ | h)
    · obtain ⟨n11, n12, n13, -⟩ := selAcc_neX c (by omega_arith)
      rcases hr with h | h | h
      exacts [n11 h, n12 h, n13 h]
    · subst h; revert hr; decide
  have hj : K.H - (j - 1) = K.H - j + 1 := by omega_arith
  have hjn : j < 2 ^ 64 := by omega_arith
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, execAlu, readSrc, Option.bind_some, Option.some.injEq,
    exists_eq_left']
  refine ⟨⟨by omega_arith, ?_, ?_, ?_, ?_, ?_, fun c hc => ?_, fun r hr => ?_, ?_, ?_, ?_, fun _ h => absurd trivial h⟩, ?_⟩
  · simp only [RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, reduceCtorEq, ite_false, ite_true]
    rw [k₂.gpr _ List.not_mem_nil, k₁.gpr _ List.not_mem_nil, I.rdx, BitVec.add_assoc, hj,
      simm32_eq hnb, ← BitVec.ofNat_add, Nat.mul_succ]
  · simp only [RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, reduceCtorEq, ite_false, ite_true]
    rw [k₂.gpr _ List.not_mem_nil, k₁.gpr _ List.not_mem_nil, I.rcx]
    rw [show (1 : BitVec 32).signExtend 64 = BitVec.ofNat 64 1 by decide]
    exact ofNat_sub_one h1 hjn
  · simp only [RegUpd.xmm_setReg, RegUpd.xmm_arithFlags]
    rw [k₂.xmm _ (hne _ (by simp)), k₁.xmm _ (by decide), I.x13]
  · simp only [RegUpd.xmm_setReg, RegUpd.xmm_arithFlags]
    rw [k₂.xmm _ (hne _ (by simp)), k₁.xmm _ (by decide), I.x12]
  · simp only [RegUpd.xmm_setReg, RegUpd.xmm_arithFlags]
    rw [k₂.xmm _ (hne _ (by simp)), c₁, hj]
  · simp only [RegUpd.xmm_setReg, RegUpd.xmm_arithFlags]
    obtain ⟨n11, -, -, -, n15⟩ := selAcc_neX c (by omega_arith)
    rw [a₂ c (by omega_arith), ite_eq_left_of_eq_true _ _ (eq_true hc), x₁, k₁.mem, I.keep.mem,
      k₁.xmm _ (by rintro (h | h); exacts [n11 h, n15 h]), I.acc c hc, eA, hj]
    have := accVal_step s₀.mem X (16 * K.M.n) (16 * ·) a (K.H - j + 1) c (by omega_arith)
    rw [Nat.add_sub_cancel] at this
    exact this
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, hr.1, hr.2, ite_false]
    rw [k₂.gpr _ List.not_mem_nil, k₁.gpr _ List.not_mem_nil, I.keep.gpr r (by simp [hr.1, hr.2])]
  · show s₂.mem = s₀.mem; rw [k₂.mem, k₁.mem, I.keep.mem]
  · show s₂.rd = s₀.rd; rw [k₂.rd, k₁.rd, I.keep.rd]
  · show s₂.wr = s₀.wr; rw [k₂.wr, k₁.wr, I.keep.wr]
  · simp only [RegUpd.zf_setReg, RegUpd.zf_arithFlags, RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, reduceCtorEq,
      ite_false]
    rw [k₂.gpr _ List.not_mem_nil, k₁.gpr _ List.not_mem_nil, I.rcx, show (1 : BitVec 32).signExtend 64 = BitVec.ofNat 64 1 by decide,
      ofNat_sub_one h1 hjn, ofNat_beq_zero (by omega_arith)]

/-- `selectL` does what `select` does. -/
theorem selectL_ok (K : TCombCfg) (h10 : K.M.n ≤ 10) : SelectOk K K.selectL := by
  intro s base size hs hn hH htb hexy hy hz hxz hone j a T hb h8 ha hT hreg
  have hnw := hs.nowrap
  have htbe : K.tblBytes = 16 * K.M.n * K.H := rfl
  obtain hH1 : 1 ≤ K.H := Nat.one_le_two_pow
  rw [TCombCfg.selectL]
  refine WP.seq ?_
  rw [WP.block_append_iff]
  refine WP.mono (selSetup_ok K s hb hT htb) fun s₁ ⟨x₁, k₁, _, _⟩ => ?_
  have h8₁ : s₁.gpr .r8 = BitVec.ofNat 64 a := by rw [k₁.1 _ (by decide), h8]
  have hr : ∀ e < K.H, ∀ c < K.M.n, InRegions (s₁.rd ++ s₁.wr)
      (T + BitVec.ofNat 64 (j * K.tblBytes) + BitVec.ofNat 64 (16 * K.M.n * e + 16 * c)) 16 := by
    intro e he c hc
    rw [k₁.2.2.1, k₁.2.2.2]
    refine VG.CallLay.inRegions_sub hreg ?_ (by omega_arith)
    have := Nat.mul_le_mul_left (16 * K.M.n) (show e + 1 ≤ K.H by omega_arith)
    rw [Nat.mul_succ] at this; omega_arith
  refine WP.mono (selInitL_ok K s₁ h10 (by omega_arith) h8₁ hH) fun s₂ ⟨x13, x12, x11, ac, rc, k₂⟩ => ?_
  refine WP.seq (countLoop_ok (Inv := SelInvL K (T + BitVec.ofNat 64 (j * K.tblBytes)) a s₁) (n := K.H)
    (Q := fun s₃ => WP isa _ s₃ _)
    (fun i s' h1 h2 I => selBodyL_ok K h10 (by omega_arith) hH (by omega_arith) hr i s' h1 I)
    (fun s₃ I => ?_) hH1 ⟨Nat.le_refl _, ?_, rc, x13, x12, ?_, fun c hc => ?_, k₂.mono (by simp) (fun _ h => h)⟩)
  · have hs₁ := hs.of_keeps k₁ (by decide)
    have K₃ : KeepRegs [.rcx, .rdx] s₁ s₃ := ⟨I.keep.gpr, I.keep.rd, I.keep.wr⟩
    have hs₃ := hs₁.of_keepRegs K₃ (by decide)
    rw [WP.block_append_iff]
    refine WP.mono (storeAcc_ok (o := K.E.x) K.M.n s₃ hs₃ (by omega_arith)) fun s₄ ⟨a₄, O₄, g₄, r₄, w₄, _⟩ => ?_
    have K₄ : KeepRegs [.rcx, .rdx] s₁ s₄ :=
      ⟨fun r hr => by rw [g₄, I.keep.gpr r hr], by rw [r₄, I.keep.rd], by rw [w₄, I.keep.wr]⟩
    have hs₄ := hs₁.of_keepRegs K₄ (by decide)
    have h8₄ : s₄.gpr .r8 = BitVec.ofNat 64 a := by rw [K₄.gpr _ (by decide), h8₁]
    have a₄' : ∀ c < K.M.n, s₄.mem.readW (off base (K.E.x + 16 * c)) 128 =
        accVal s.mem (T + BitVec.ofNat 64 (j * K.tblBytes)) (16 * K.M.n) (16 * ·) a K.H c := fun c hc => by
      rw [a₄ c hc, I.acc c hc, k₁.2.1, Nat.sub_zero]
    rw [I.keep.mem, k₁.2.1] at O₄
    refine WP.mono (selFinish_ok K hs₄ hexy hy hz hxz hone h8₄ ha hH a₄') fun t P => ⟨P.x, P.y, P.z, ?_, ?_⟩
    · exact ((Keeps.regs k₁).trans (K₄.mono (by decide))).trans P.keep
    · have U₂ : Unch base [(K.E.x, 8 * K.M.n), (K.E.x + 8 * K.M.n, 8 * K.M.n)] s.mem s₄.mem :=
        Unch.split (by rw [show 2 * (8 * K.M.n) = 16 * K.M.n by omega_arith]; exact O₄.unch)
      rw [← hexy] at U₂
      exact (U₂.trans P.unch).mono fun w hw => by
        simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
        rcases hw with h | h | h | h | h <;> simp [h]
  · rw [k₂.gpr _ (by decide), x₁, Nat.sub_self, Nat.mul_zero]; simp
  · rw [x11, Nat.sub_self]
  · rw [ac c hc, Nat.sub_self, accVal, ite_eq_right_of_eq_false _ _ (eq_false (by omega_arith))]

/-- `selH` does what `select` does: written out (`select_ok`) or a loop (`selectL_ok`). -/
theorem selH_ok (K : TCombCfg) (h10 : K.M.n ≤ 10) : SelectOk K K.selH := by
  unfold TCombCfg.selH
  split
  · intro s base size hs hn hH htb hexy hy hz hxz hone j a T hb h8 ha hT hreg
    exact select_ok K hs hn hH htb hexy hy hz hxz hone hb h8 ha hT hreg
  · exact selectL_ok K h10

/-- The selection calls nothing: inlining leaves it. -/
theorem inline_selH (K : TCombCfg) : K.selH.inline = K.selH := by
  unfold TCombCfg.selH TCombCfg.selectL
  split <;> rfl

/-- What `SelectOk` says, from states of the memory `mem` only, and for the table `j`
and the magnitude `a` only. -/
def SelectOkAt (K : TCombCfg) (sel : Prog isa) (mem : Mem) (base : Addr) (size j a : Nat) (T : Addr) :
    Prop :=
  ∀ {s : State}, s.mem = mem → Scr s base size → 1 ≤ K.M.n ∧ K.M.n ≤ 14 → K.H < 2 ^ 31 →
    K.tblBytes < 2 ^ 31 → K.E.y = K.E.x + 8 * K.M.n → K.E.y + 8 * K.M.n ≤ size → K.E.z + 8 * K.M.n ≤ size →
    (K.E.x + 16 * K.M.n ≤ K.E.z ∨ K.E.z + 8 * K.M.n ≤ K.E.x) → K.one < 2 ^ (64 * K.M.n) →
    s.gpr .rbx = BitVec.ofNat 64 j → s.gpr .r8 = BitVec.ofNat 64 a → a ≤ K.H →
    s.syms K.tsym = T → InRegions (s.rd ++ s.wr) (T + BitVec.ofNat 64 (j * K.tblBytes)) K.tblBytes →
    WP isa sel s (SelPost K base s a (T + BitVec.ofNat 64 (j * K.tblBytes)))

/-- `SelectOkAt` from `rbx = x`, for the table `j`, which `sel` finds from `x`. -/
def SelectOkAtX (K : TCombCfg) (sel : Prog isa) (mem : Mem) (base : Addr) (size x j a : Nat) (T : Addr) :
    Prop :=
  ∀ {s : State}, s.mem = mem → Scr s base size → 1 ≤ K.M.n ∧ K.M.n ≤ 14 → K.H < 2 ^ 31 →
    K.tblBytes < 2 ^ 31 → K.E.y = K.E.x + 8 * K.M.n → K.E.y + 8 * K.M.n ≤ size → K.E.z + 8 * K.M.n ≤ size →
    (K.E.x + 16 * K.M.n ≤ K.E.z ∨ K.E.z + 8 * K.M.n ≤ K.E.x) → K.one < 2 ^ (64 * K.M.n) →
    s.gpr .rbx = BitVec.ofNat 64 x → s.gpr .r8 = BitVec.ofNat 64 a → a ≤ K.H →
    s.syms K.tsym = T → InRegions (s.rd ++ s.wr) (T + BitVec.ofNat 64 (j * K.tblBytes)) K.tblBytes →
    WP isa sel s (SelPost K base s a (T + BitVec.ofNat 64 (j * K.tblBytes)))

theorem SelectOkAt.x {K : TCombCfg} {sel : Prog isa} {mem : Mem} {base : Addr} {size j a : Nat} {T : Addr}
    (h : SelectOkAt K sel mem base size j a T) : SelectOkAtX K sel mem base size j j a T := h

theorem SelectOk.at {K : TCombCfg} {sel : Prog isa} (h : SelectOk K sel) {mem : Mem} {base : Addr}
    {size j a : Nat} {T : Addr} : SelectOkAt K sel mem base size j a T :=
  fun _ hs hn hH htb hexy hy hz hxz hone hb h8 ha hT hreg => h hs hn hH htb hexy hy hz hxz hone hb h8 ha hT hreg

/-! ## The digits -/

/-- `rax = Σ_{j<k} b_j 2^j` for the bytes `b_j` (0 or 1) at `rdi + rcx + d + j st`. -/
theorem hornerStride_ok {v : Nat → Nat} (hv : ∀ i, v i ≤ 1) (st : Nat) :
    ∀ (k d : Nat) {s : State}, k < 64 →
      (∀ j < k, InRegions (s.rd ++ s.wr) (s.ea (winByte (d + j * st))) 1 ∧
        s.mem (s.ea (winByte (d + j * st))) = BitVec.ofNat 8 (v (d + j * st))) →
      WP isa (.block (TCombCfg.hornerStride st d k)) s fun t =>
        t.gpr .rax = BitVec.ofNat 64 (hornerS v st d k) ∧ Keeps [.rax, .rdx] s t
  | 0, d, s, _, _ => by
    apply WP.of_runBlock
    simp only [TCombCfg.hornerStride, runBlock_cons, runStep_some, runBlock_nil, exec, execAlu32_xor_self,
      RegUpd.gpr_setReg_self, Option.some.injEq, exists_eq_left']
    refine ⟨by rfl, fun r hr => ?_, rfl, rfl, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [RegUpd.gpr_setReg_of_ne _ _ hr.1, RegUpd.gpr_arithFlags]
  | k + 1, d, s, hk, hb => by
    rw [TCombCfg.hornerStride, WP.block_append_iff]
    refine WP.mono (hornerStride_ok hv st k (d + st) (by omega_arith) fun j hj => by
      rw [show d + st + j * st = d + (j + 1) * st by rw [Nat.succ_mul]; omega_arith]
      exact hb (j + 1) (by omega_arith)) fun s₁ ⟨e₁, k₁⟩ => ?_
    obtain ⟨hr, hm⟩ := hb 0 (by omega_arith)
    rw [Nat.zero_mul, Nat.add_zero] at hr hm
    have hdi : s₁.gpr .rdi = s.gpr .rdi := k₁.1 .rdi (by decide)
    have hcx : s₁.gpr .rcx = s.gpr .rcx := k₁.1 .rcx (by decide)
    simp only [State.ea, winByte] at hr hm
    have hlt := hornerS_lt hv st (d + st) k
    have hk2 : 2 ^ k < 2 ^ 63 := Nat.pow_lt_pow_right (by decide) (by omega_arith)
    crun [hdi, hcx, k₁.2.1, k₁.2.2.1, k₁.2.2.2, hr, hm, e₁]
    refine ⟨?_, ⟨fun r hr' => ?_, k₁.2.1, k₁.2.2.1, k₁.2.2.2⟩⟩
    · apply BitVec.eq_of_toNat_eq
      have := hv d
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_setWidth, hornerS]
      rw [Nat.mod_eq_of_lt (by omega_arith : v d % 2 ^ 8 < 2 ^ 64), Nat.mod_eq_of_lt (by omega_arith : v d < 2 ^ 8),
        Nat.mod_eq_of_lt (by omega_arith : hornerS v st (d + st) k < 2 ^ 64)]
      omega_arith
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr'
      simp only [RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, hr'.1, hr'.2, ite_false]
      exact k₁.1 r (by simpa using hr')

theorem hidx_fact : ∀ w < 8, ∀ l < 2 ^ w, ∀ b < 2,
    (BitVec.ofNat 64 l ^^^ ((BitVec.ofNat 64 b - (1 : BitVec 32).signExtend 64) &&&
        (BitVec.ofNat 32 (2 ^ w - 1)).signExtend 64)) + (1 : BitVec 32).signExtend 64 =
      BitVec.ofNat 64 ((if b = 1 then l else 2 ^ w - 1 - l) + 1) := by
  decide +kernel

/-- The entry, from 1, of comb `c = rbx` in round `i`: `hIdx + 1`. -/
theorem hdigit_ok (K : TCombCfg) {s : State} {base : Addr} {size : Nat} (hs : Scr s base size)
    {B st i c N : Nat} (hw1 : 1 ≤ K.w) (hw : K.w < 9) (hws : K.w * st < 2 ^ 31) (hi : i < st)
    (hc : K.w * st * c + K.w * st ≤ N) (hN : K.bits + N ≤ size)
    (hx : s.gpr .rbx = BitVec.ofNat 64 c)
    (hbits : ∀ q < N, s.mem (off base (K.bits + q)) = if B.testBit q then 1 else 0) :
    WP isa (.block (K.hdigit st i)) s fun t =>
      t.gpr .rax = BitVec.ofNat 64 (hIdx B K.w st c i + 1) ∧
      t.gpr .r8 = BitVec.ofNat 64 (hIdx B K.w st c i + 1) ∧ Keeps [.rax, .rcx, .rdx, .r8] s t := by
  have hn := hs.nowrap
  have hc64 : c < 2 ^ 64 := by
    have h1 : 1 ≤ K.w * st := Nat.mul_pos (by omega_arith) (by omega_arith)
    have : c ≤ K.w * st * c := Nat.le_mul_of_pos_left c h1
    omega_arith
  rw [TCombCfg.hdigit, List.append_assoc, WP.block_append_iff]
  refine WP.mono (winIndex_ok s hws hc64 hx) fun a ⟨a1, ka⟩ => ?_
  rw [WP.block_append_iff]
  have hea : ∀ d, a.ea (winByte d) = off base (d + K.w * st * c) := fun d =>
    ea_winByte ((ka.1 .rdi (by decide)).trans hs.rdi) a1 d
  have hv : ∀ q, (fun q => hBitN B (q - K.bits + K.w * st * c)) q ≤ 1 := fun _ => hBitN_le _ _
  obtain hjb : ∀ j < K.w - 1, i + j * st + 1 + K.w * st * c ≤ N := fun j hj => by
    have := Nat.mul_le_mul_right st (show j + 1 ≤ K.w - 1 by omega_arith)
    have e : (K.w - 1) * st + st = K.w * st := by
      rw [← Nat.add_one_mul, Nat.sub_add_cancel hw1]
    rw [Nat.add_one_mul] at this; omega_arith
  refine WP.mono (hornerStride_ok hv st (K.w - 1) (K.bits + i) (s := a) (by omega_arith) fun j hj => ?_)
    fun b ⟨b2, kb⟩ => ?_
  · obtain hj' := hjb j hj
    rw [hea]
    refine ⟨⟨_, List.mem_append_right _ (ka.2.2.2 ▸ hs.wr), hs.contains (by omega_arith) (by decide)⟩, ?_⟩
    rw [ka.2.1, show K.bits + i + j * st + K.w * st * c = K.bits + (i + j * st + K.w * st * c) by omega_arith,
      hbits _ (by omega_arith), show K.bits + i + j * st - K.bits + K.w * st * c = i + j * st + K.w * st * c by
        omega_arith, hBitN]
    cases B.testBit (i + j * st + K.w * st * c) <;> rfl
  · have hlow : hornerS (fun q => hBitN B (q - K.bits + K.w * st * c)) st (K.bits + i) (K.w - 1) =
        hLow B K.w st c i := by
      unfold hLow
      refine hornerS_congr fun j _ => ?_
      congr 1
      rw [mul3 c K.w st]
      omega_arith
    rw [hlow] at b2
    have hdi : b.gpr .rdi = base := (kb.1 .rdi (by decide)).trans ((ka.1 .rdi (by decide)).trans hs.rdi)
    have hcx : b.gpr .rcx = BitVec.ofNat 64 (K.w * st * c) := (kb.1 .rcx (by decide)).trans a1
    obtain htop := hjb (K.w - 1 - 1)
    have htq : i + (K.w - 1) * st + K.w * st * c < N := by
      have := Nat.mul_le_mul_right st (show K.w - 1 + 1 ≤ K.w by omega_arith)
      rw [Nat.add_one_mul] at this; omega_arith
    have heb : b.ea (winByte (K.bits + i + (K.w - 1) * st)) = off base (K.bits + (i + (K.w - 1) * st + K.w * st * c)) := by
      rw [ea_winByte hdi hcx]; exact congrArg (off base) (by omega_arith)
    have hrb : InRegions (b.rd ++ b.wr) (off base (K.bits + (i + (K.w - 1) * st + K.w * st * c))) 1 :=
      ⟨_, List.mem_append_right _ (kb.2.2.2 ▸ ka.2.2.2 ▸ hs.wr), hs.contains (by omega_arith) (by decide)⟩
    have hmb : b.mem (off base (K.bits + (i + (K.w - 1) * st + K.w * st * c))) =
        BitVec.ofNat 8 (if hTop B K.w st c i then 1 else 0) := by
      rw [kb.2.1, ka.2.1, hbits _ htq]
      have e : i + (K.w - 1) * st + K.w * st * c = c * K.w * st + i + (K.w - 1) * st := by
        rw [mul3 c K.w st]
        omega_arith
      rw [e, hTop]; cases B.testBit (c * K.w * st + i + (K.w - 1) * st) <;> rfl
    have hH : K.H - 1 = 2 ^ (K.w - 1) - 1 := rfl
    have hl := hLow_lt B K.w st c i
    apply WP.of_runBlock
    set_option linter.unusedSimpArgs false in
    simp only [runBlock_cons, runStep_some, runBlock_nil, exec, readSrc, execAlu, State.load8, heb, hrb,
      hmb, ite_true, Option.map_some, Option.bind_some, RegUpd.gpr_setReg, RegUpd.gpr_arithFlags,
      reduceCtorEq, ite_false, Option.some.injEq, exists_eq_left', b2, hH]
    have hf := hidx_fact (K.w - 1) (by omega_arith) (hLow B K.w st c i) hl
      (if hTop B K.w st c i then 1 else 0) (by split <;> decide)
    have hz : BitVec.setWidth 64 (BitVec.ofNat 8 (if hTop B K.w st c i = true then 1 else 0)) =
        BitVec.ofNat 64 (if hTop B K.w st c i = true then 1 else 0) := by split <;> rfl
    have hidx : (if (if hTop B K.w st c i = true then 1 else 0) = 1 then hLow B K.w st c i
        else 2 ^ (K.w - 1) - 1 - hLow B K.w st c i) = hIdx B K.w st c i := by
      unfold hIdx; split <;> simp_all
    rw [hz, hf, hidx]
    refine ⟨rfl, rfl, fun r hr' => ?_, kb.2.1.trans ka.2.1, kb.2.2.1.trans ka.2.2.1, kb.2.2.2.trans ka.2.2.2⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr'
    simp only [RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, hr'.1, hr'.2.1, hr'.2.2.1, hr'.2.2.2, ite_false]
    rw [kb.1 r (by simp [hr'.1, hr'.2.2.1]), ka.1 r (by simp [hr'.1, hr'.2.1, hr'.2.2.1])]

/-- `rcx` all ones if the top tooth of comb `c = rbx` in round `i` is clear. -/
theorem hsignMask_ok (K : TCombCfg) {s : State} {base : Addr} {size : Nat} (hs : Scr s base size)
    {B st i c N : Nat} (hw1 : 1 ≤ K.w) (hws : K.w * st < 2 ^ 31) (hi : i < st)
    (hc : K.w * st * c + K.w * st ≤ N) (hN : K.bits + N ≤ size)
    (hx : s.gpr .rbx = BitVec.ofNat 64 c)
    (hbits : ∀ q < N, s.mem (off base (K.bits + q)) = if B.testBit q then 1 else 0) :
    WP isa (.block (K.hsignMask st i)) s fun t =>
      t.gpr .rcx = bmask (!hTop B K.w st c i) ∧ Keeps [.rax, .rcx, .rdx] s t := by
  have hn := hs.nowrap
  have hc64 : c < 2 ^ 64 := by
    have h1 : 1 ≤ K.w * st := Nat.mul_pos (by omega_arith) (by omega_arith)
    have : c ≤ K.w * st * c := Nat.le_mul_of_pos_left c h1
    omega_arith
  rw [TCombCfg.hsignMask, WP.block_append_iff]
  refine WP.mono (winIndex_ok s hws hc64 hx) fun a ⟨a1, ka⟩ => ?_
  have htq : i + (K.w - 1) * st + K.w * st * c < N := by
    have := Nat.mul_le_mul_right st (show K.w - 1 + 1 ≤ K.w by omega_arith)
    rw [Nat.add_one_mul] at this; omega_arith
  have hea : a.ea (winByte (K.bits + i + (K.w - 1) * st)) = off base (K.bits + (i + (K.w - 1) * st + K.w * st * c)) := by
    rw [ea_winByte ((ka.1 .rdi (by decide)).trans hs.rdi) a1]
    exact congrArg (off base) (by omega_arith)
  have hr : InRegions (a.rd ++ a.wr) (off base (K.bits + (i + (K.w - 1) * st + K.w * st * c))) 1 :=
    ⟨_, List.mem_append_right _ (ka.2.2.2 ▸ hs.wr), hs.contains (by omega_arith) (by decide)⟩
  have hm : a.mem (off base (K.bits + (i + (K.w - 1) * st + K.w * st * c))) =
      if hTop B K.w st c i then 1 else 0 := by
    rw [ka.2.1, hbits _ htq]
    have e : i + (K.w - 1) * st + K.w * st * c = c * K.w * st + i + (K.w - 1) * st := by
      rw [mul3 c K.w st]
      omega_arith
    rw [e]; rfl
  apply WP.of_runBlock
  set_option linter.unusedSimpArgs false in
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, readSrc, execAlu, State.load8, hea, hr,
    hm, ite_true, Option.map_some, Option.bind_some, RegUpd.gpr_setReg, RegUpd.gpr_arithFlags,
    reduceCtorEq, ite_false, Option.some.injEq, exists_eq_left']
  refine ⟨?_, fun r hr' => ?_, ka.2.1, ka.2.2.1, ka.2.2.2⟩
  · cases hTop B K.w st c i <;> decide
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr'
    simp only [RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, hr'.1, hr'.2.1, ite_false]
    exact ka.1 r (by simp [hr'.1, hr'.2.1, hr'.2.2])


/-! ## The entry -/

/-- What the signed comb needs of its tables `tbl` (affine points, whose
Montgomery forms `tcombWords` are in memory) and constants: `nc` tables of
`H` entries, those of Hamburg's comb of `w` teeth `st` apart from the point
`P` (`HambOk`), and `R mod p` one. -/
structure HVals (K : TCombCfg) (C : Curve) (P : Point C) (nc st : Nat) (tbl : List (List (Nat × Nat))) : Prop where
  hamb : HambOk C P nc K.w st tbl
  unit : UnitMod C.p (2 ^ (64 * K.M.n))
  one_lt : K.one < C.p
  one : toM C.p (2 ^ (64 * K.M.n)) K.one = 1

/-- After the selection and negation: `E` represents `Q`, affine, and only
`E`, `-y` and the temporary area changed. -/
structure HEntryPost (K : TCombCfg) (C : Curve) (base : Addr) (size : Nat) (Q : Point C) (s s' : State) : Prop where
  scr : Scr s' base size
  keep : KeepRegs (clob K.M.n) s s'
  unch : Unch base [(K.E.x, 8 * K.M.n), (K.E.y, 8 * K.M.n), (K.E.z, 8 * K.M.n),
    (K.neg, 8 * K.M.n), (K.M.tmp, 8 * K.M.n)] s.mem s'.mem
  lt : ∀ x ∈ [K.E.x, K.E.y, K.E.z], wordsVal s'.mem base x K.M.n < C.p
  rep : Rep C (tmv C K.M.n base s' K.E.x) (tmv C K.M.n base s' K.E.y) (tmv C K.M.n base s' K.E.z) Q
  z : tmv C K.M.n base s' K.E.z = 1

/-- `HVals` with only the rows (`HRows`) of the tables. -/
structure HValsR (K : TCombCfg) (C : Curve) (P : Point C) (nc st : Nat) (tbl : List (List (Nat × Nat))) : Prop where
  rows : HRows C P nc K.w st tbl
  unit : UnitMod C.p (2 ^ (64 * K.M.n))
  one_lt : K.one < C.p
  one : toM C.p (2 ^ (64 * K.M.n)) K.one = 1

theorem HVals.toR {K : TCombCfg} {C : Curve} {P : Point C} {nc st : Nat} {tbl : List (List (Nat × Nat))}
    (h : HVals K C P nc st tbl) : HValsR K C P nc st tbl := ⟨hRows_of_hamb h.hamb, h.unit, h.one_lt, h.one⟩

/-- The entry of comb `c` (`rbx = c`) in round `i`, selected and negated for a clear top tooth,
by any code `dig` for its digit and `sgn` for its sign that does what `hdigit` and `hsignMask` do
(for the round's offset read from where the entry's slots are not). -/
theorem hentrySel_okGX {K : TCombCfg} {C : Curve} {base : Addr} {size B B' nc st i c : Nat} {T : Addr}
    {P : Point C} {tbl : List (List (Nat × Nat))} (hL : TCombLay K size) (hC : Law C)
    (hV : HValsR K C P nc st tbl) (hpn : C.p < 2 ^ (64 * K.M.n)) {s : State} (hs : Scr s base size)
    (hM : ModOkW K.M size C.p s.mem base) (hi : i < st)
    (hc : c < nc) {x : Nat} (hx : s.gpr .rbx = BitVec.ofNat 64 x)
    (hbits : ∀ q < K.w * K.J, s.mem (off base (K.bits + q)) = if B'.testBit q then 1 else 0)
    (hz : wordsVal s.mem base K.zero K.M.n = 0) (hT : s.syms K.tsym = T)
    (hTM : TblMem s T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl)) {sel : Prog isa}
    (hsel : SelectOkAtX K sel s.mem base size x c (hIdx B K.w st c i + 1) T) {dig sgn : List Instr}
    (hdig : WP isa (.block dig) s fun t =>
      t.gpr .rax = BitVec.ofNat 64 (hIdx B K.w st c i + 1) ∧
      t.gpr .r8 = BitVec.ofNat 64 (hIdx B K.w st c i + 1) ∧ Keeps [.rax, .rcx, .rdx, .r8] s t)
    (hsgn : ∀ {t : State}, Scr t base size → t.gpr .rbx = BitVec.ofNat 64 x →
      (∀ q < K.w * K.J, t.mem (off base (K.bits + q)) = if B'.testBit q then 1 else 0) →
      Unch base [(K.E.x, 8 * K.M.n), (K.E.y, 8 * K.M.n), (K.E.z, 8 * K.M.n), (K.neg, 8 * K.M.n),
        (K.M.tmp, 8 * K.M.n)] s.mem t.mem →
      (∀ y : XReg, keepsXCode y (.block dig) = true → keepsXCode y sel = true →
        keepsXCode y (.block (VG.Impl.Mont.X86_64.sub K.M K.neg K.zero K.E.y)) = true → t.xmm y = s.xmm y) →
      WP isa (.block sgn) t fun t' => t'.gpr .rcx = bmask (!hTop B K.w st c i) ∧ Keeps [.rax, .rcx, .rdx] t t') :
    WP isa (.block dig) s fun s₁ => WP isa sel s₁ fun s₂ =>
      WP isa (.block (VG.Impl.Mont.X86_64.sub K.M K.neg K.zero K.E.y ++ sgn ++
        VG.Impl.Weierstrass.X86_64.sel K.M.n K.E.y K.E.y K.neg)) s₂ fun s₃ =>
        HEntryPost K C base size (zmul (hDig B K.w st c i) P) s s₃ ∧
        ∀ y : XReg, keepsXCode y (.block dig) = true → keepsXCode y sel = true →
          keepsXCode y (.block (VG.Impl.Mont.X86_64.sub K.M K.neg K.zero K.E.y ++ sgn ++
            VG.Impl.Weierstrass.X86_64.sel K.M.n K.E.y K.E.y K.neg)) = true → s₃.xmm y = s.xmm y := by
  have hn := hs.nowrap
  have hw := hL.w
  have hnn := hL.n
  obtain hzw : K.w * K.J ≤ K.kbytes + 8 * K.zw := by unfold TCombCfg.zw; have := hL.kbytes; omega_using []
  have hbits' := hL.bits
  obtain hHle : K.H ≤ 128 := by
    unfold TCombCfg.H; exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (show K.w - 1 ≤ 7 by omega_using [hw]))
      (by decide)
  obtain hH1 : 1 ≤ K.H := Nat.one_le_two_pow
  obtain hle : ∀ x, x ∈ combSlots K.toComb → x + 8 * K.M.n ≤ size := fun x hx => hL.comb.lay.le x hx
  obtain htmp : ∀ x, x ∈ combSlots K.toComb → x + 8 * K.M.n ≤ K.M.tmp ∨ K.M.tmp + 8 * K.M.n ≤ x :=
    fun x hx => hL.comb.lay.tmp x hx
  obtain hmo : ∀ x, x ∈ combSlots K.toComb → x + 8 * K.M.n ≤ K.M.mo ∨ K.M.mo + 8 * K.M.n ≤ x :=
    fun x hx => hL.comb.lay.mo x hx
  have hnd := hL.comb.nodup
  dsimp only [TCombCfg.toComb] at hnd
  simp only [combWs, rcbW, List.cons_append, List.nil_append, List.nodup_cons,
    List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  obtain ap : ∀ {x y : Nat}, x ∈ combWs K.toComb → y ∈ combWs K.toComb → x ≠ y →
      x + 8 * K.M.n ≤ y ∨ y + 8 * K.M.n ≤ x := fun hx hy h => hL.comb.apart₂ hx hy h
  have hexy := hL.exy
  obtain hEx := hle K.E.x (by tcomb_mem)
  obtain hEy := hle K.E.y (by tcomb_mem)
  obtain hEz := hle K.E.z (by tcomb_mem)
  obtain hneg := hle K.neg (by tcomb_mem)
  obtain hzl := hle K.zero (by tcomb_mem)
  have hst : 1 ≤ st := by omega_using [hi]
  refine WP.mono_syms (WP.xKeepAll hdig) fun s₁ ⟨⟨a₁, m₁, k₁⟩, xk₁⟩ sy₁ => ?_
  obtain hs₁ := hs.of_keeps k₁ (by decide)
  obtain hx₁ : s₁.gpr .rbx = BitVec.ofNat 64 x := by rw [k₁.1 _ (by decide), hx]
  obtain hidx := hIdx_lt B K.w st c i
  obtain hHd : K.H = 2 ^ (K.w - 1) := rfl
  obtain hmag : hIdx B K.w st c i + 1 ≤ K.H := by omega_using [hidx, hHd]
  obtain hlen := tcombWords_length (n := K.M.n) (R := 2 ^ (64 * K.M.n)) (p := C.p) hV.rows.len hV.rows.lenH
  obtain hreg : InRegions (s₁.rd ++ s₁.wr) (T + BitVec.ofNat 64 (c * K.tblBytes)) K.tblBytes := by
    obtain ⟨r, hr, hcn⟩ := hTM.rd
    refine ⟨r, by rw [k₁.2.2.1, k₁.2.2.2]; exact hr, Region.contains_off hcn ?_⟩
    rw [hlen, TCombCfg.tblBytes]
    obtain h2 := Nat.mul_le_mul_right (16 * K.M.n * K.H) (show c + 1 ≤ nc from hc)
    rw [Nat.succ_mul] at h2
    obtain e : 16 * K.M.n * K.H = 8 * (K.H * (2 * K.M.n)) := by
      rw [Nat.mul_comm K.H, ← Nat.mul_assoc, ← Nat.mul_assoc]
    rw [← hHd, Nat.mul_left_comm 8 nc, ← e]
    omega_using [h2]
  refine WP.mono (WP.xKeepAll (hsel k₁.2.1 hs₁ hnn (by omega_using [hHle]) hL.tbl hexy hEy hEz (by
      have := ap (x := K.E.x) (y := K.E.z) (by tcomb_mem) (by tcomb_mem) (by nd_ne hnd)
      have := ap (x := K.E.y) (y := K.E.z) (by tcomb_mem) (by tcomb_mem) (by nd_ne hnd); omega_arith)
    (Nat.lt_trans hV.one_lt hpn) hx₁ m₁ hmag (by rw [sy₁]; exact hT) hreg)) fun s₂ ⟨S₂, xk₂⟩ => ?_
  obtain ⟨ex₂, ey₂, ez₂, k₂, U₂⟩ := S₂
  rw [k₁.2.1] at ex₂ ey₂ U₂
  simp only [Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel] at ex₂ ey₂ ez₂
  obtain hp0 : 0 < C.p := Nat.lt_of_le_of_lt (Nat.zero_le _) hV.one_lt
  -- The selected coordinates.
  obtain ⟨hentx, henty⟩ := tbl_entry hTM hV.rows.len hV.rows.lenH hc (m := hIdx B K.w st c i) hidx
    (Nat.lt_trans (Nat.mod_lt _ hp0) hpn) (Nat.lt_trans (Nat.mod_lt _ hp0) hpn)
  rw [← hHd, ← TCombCfg.tblBytes] at hentx henty
  obtain hs₂ := hs₁.of_keepRegs k₂ (by decide)
  obtain hmoE : ∀ w ∈ [(K.E.x, 8 * K.M.n), (K.E.y, 8 * K.M.n), (K.E.z, 8 * K.M.n)],
      K.M.mo + 8 * K.M.n ≤ w.1 ∨ w.1 + w.2 ≤ K.M.mo := fun w hw => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · have := hmo K.E.x (by tcomb_mem); dsimp only; omega_using [this]
    · have := hmo K.E.y (by tcomb_mem); dsimp only; omega_using [this]
    · have := hmo K.E.z (by tcomb_mem); dsimp only; omega_using [this]
  obtain hM₂ : ModOkW K.M size C.p s₂.mem base := hM.unch U₂ hmoE hn
  obtain hz₂ : wordsVal s₂.mem base K.zero K.M.n = 0 := by
    obtain hzW := combW_ro hL.comb (x := K.zero) (by simp [combRo, TCombCfg.toComb])
    rw [U₂.wordsVal (fun w hw => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl <;>
        exact hzW _ (by simp [combW, combWs, TCombCfg.toComb])) (by omega_using [hn, hzl]), hz]
  obtain hEy₂ : wordsVal s₂.mem base K.E.y K.M.n < C.p := by
    rw [ey₂, henty]; exact Nat.mod_lt _ hp0
  rw [List.append_assoc, WP.block_append_iff]
  refine WP.mono (WP.xKeepAll (sub_ok hs₂ hM₂ (o := K.neg) (a := K.zero) (b := K.E.y) hneg hzl hEy
    (htmp _ (by tcomb_mem)) (htmp _ (by tcomb_mem)) (htmp _ (by tcomb_mem)) (hmo _ (by tcomb_mem))
    (by rw [hz₂]; exact hp0) hEy₂)) fun s₃ ⟨⟨k₃, e₃⟩, xk₃⟩ => ?_
  obtain hs₃ : Scr s₃ base size := k₃.scr hs₂
  have U₃ := k₃.unch
  obtain hx₃ : s₃.gpr .rbx = BitVec.ofNat 64 x := by
    rw [k₃.gpr _ (rbx_not_clob _), k₂.gpr _ (by decide), hx₁]
  obtain hbits₃ : ∀ q < K.w * K.J, s₃.mem (off base (K.bits + q)) = if B'.testBit q then 1 else 0 := by
    intro t ht
    have hbw := hL.bits_w
    rw [U₃.byte (fun w hw => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl
        · have := hbw (K.neg, 8 * K.M.n) (by simp [combW, combWs, TCombCfg.toComb]); dsimp only at this ⊢
          omega_using [hzw, ht, this]
        · have := hbw (K.M.tmp, 8 * K.M.n) (by simp [combW, TCombCfg.toComb]); dsimp only at this ⊢
          omega_using [hzw, ht, this]) (by omega_using [hn, hzw, hbits', ht]),
      U₂.byte (fun w hw => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl
        · have := hbw (K.E.x, 8 * K.M.n) (by simp [combW, combWs, TCombCfg.toComb]); dsimp only at this ⊢
          omega_using [hzw, ht, this]
        · have := hbw (K.E.y, 8 * K.M.n) (by simp [combW, combWs, TCombCfg.toComb]); dsimp only at this ⊢
          omega_using [hzw, ht, this]
        · have := hbw (K.E.z, 8 * K.M.n) (by simp [combW, combWs, TCombCfg.toComb]); dsimp only at this ⊢
          omega_using [hzw, ht, this]) (by omega_using [hn, hzw, hbits', ht])]
    exact hbits t ht
  rw [WP.block_append_iff]
  refine WP.mono (WP.xKeepAll (hsgn hs₃ hx₃ hbits₃ ((U₂.trans U₃).mono fun w hw => by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
      rcases hw with (h | h | h) | h | h <;> simp [h])
      fun y h1 h2 h3 => by rw [xk₃ y h3, xk₂ y h2, xk₁ y h1])) fun s₄ ⟨⟨x₄, k₄⟩, xk₄⟩ => ?_
  obtain hs₄ := hs₃.of_keeps k₄ (by decide)
  refine WP.mono (WP.xKeepAll (sel_ok (!hTop B K.w st c i) K.M.n hs₄ x₄ (o := K.E.y)
    (a := K.E.y) (b := K.neg) hEy hEy hneg (Or.inl (Nat.le_refl _))
      (by have := ap (x := K.E.y) (y := K.neg) (by tcomb_mem) (by tcomb_mem) (by nd_ne hnd); omega_using [this])))
    fun s₅ ⟨⟨e₅, k₅, O₅⟩, xk₅⟩ => ?_
  refine ⟨?_, fun y h1 h2 h3 => ?_⟩
  swap
  · simp only [keepsXCode, List.all_append, Bool.and_eq_true] at h3
    rw [xk₅ y h3.2.2, xk₄ y h3.2.1, xk₃ y h3.1, xk₂ y h2, xk₁ y h1]
  -- The values.
  have m₄ : s₄.mem = s₃.mem := k₄.2.1
  obtain vx : wordsVal s₅.mem base K.E.x K.M.n = wordsVal s₂.mem base K.E.x K.M.n := by
    rw [O₅.wordsVal (by omega_using [hexy]) (by omega_using [hn, hEx]), m₄, U₃.wordsVal (fun w hw => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · have := ap (x := K.E.x) (y := K.neg) (by tcomb_mem) (by tcomb_mem) (by nd_ne hnd); dsimp only; omega_using [this]
      · have := htmp K.E.x (by tcomb_mem); dsimp only; omega_using [this]) (by omega_using [hn, hEx])]
  obtain vz : wordsVal s₅.mem base K.E.z K.M.n = wordsVal s₂.mem base K.E.z K.M.n := by
    rw [O₅.wordsVal (ap (x := K.E.z) (y := K.E.y) (by tcomb_mem) (by tcomb_mem) (by nd_ne hnd)) (by omega_using [hn, hEz]), m₄, U₃.wordsVal (fun w hw => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · have := ap (x := K.E.z) (y := K.neg) (by tcomb_mem) (by tcomb_mem) (by nd_ne hnd); dsimp only; omega_using [this]
      · have := htmp K.E.z (by tcomb_mem); dsimp only; omega_using [this]) (by omega_using [hn, hEz])]
  obtain vy₃ : wordsVal s₃.mem base K.E.y K.M.n = wordsVal s₂.mem base K.E.y K.M.n :=
    U₃.wordsVal (fun w hw => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · have := ap (x := K.E.y) (y := K.neg) (by tcomb_mem) (by tcomb_mem) (by nd_ne hnd); dsimp only; omega_using [this]
      · have := htmp K.E.y (by tcomb_mem); dsimp only; omega_using [this]) (by omega_using [hn, hEy])
  obtain vy : wordsVal s₅.mem base K.E.y K.M.n = if (!hTop B K.w st c i) then
      (0 + C.p - wordsVal s₂.mem base K.E.y K.M.n) % C.p else wordsVal s₂.mem base K.E.y K.M.n := by
    rw [e₅, m₄, e₃, hz₂, vy₃]
  -- The point the selected entry represents.
  obtain hR : Rep C (tmv C K.M.n base s₂ K.E.x) (tmv C K.M.n base s₂ K.E.y) (tmv C K.M.n base s₂ K.E.z)
      (ptN C (combAt tbl c (hIdx B K.w st c i))) := by
    show Rep C (toM _ _ _) (toM _ _ _) (toM _ _ _) _
    rw [ex₂, ey₂, ez₂, hentx, henty, toM_mont hV.unit, toM_mont hV.unit, hV.one]
    exact rep_affine' hC _ _
  obtain hcl : ∀ r ∈ [Reg.rax, .rcx, .rdx, .r8], r ∈ clob K.M.n := by
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · simp [clob]
    · simp [clob]
    · simp [clob]
    · exact r8_mem_clob _
  refine ⟨hs₄.of_keepRegs k₅ (by decide), ?_, ?_, ?_, ?_, ?_⟩
  · exact (((((Keeps.regs k₁).mono hcl).trans (k₂.mono fun r hr => hcl r (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; rcases hr with h | h | h <;> simp [h]))).trans
      ⟨k₃.gpr, k₃.rd, k₃.wr⟩).trans ((Keeps.regs k₄).mono fun r hr => hcl r (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; rcases hr with h | h | h <;> simp [h]))).trans
      (k₅.mono fun r hr => hcl r (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; rcases hr with h | h <;> simp [h]))
  · refine ((U₂.trans (U₃.trans (m₄ ▸ O₅.unch))).mono ?_)
    intro w hw
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at hw ⊢
    (repeat' (obtain rfl | hw := hw)) <;> simp only [true_or, or_true]
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · rw [vx, ex₂, hentx]; exact Nat.mod_lt _ hp0
    · rw [vy]; split
      · exact Nat.mod_lt _ hp0
      · exact hEy₂
    · rw [vz, ez₂]; exact hV.one_lt
  · have ex : tmv C K.M.n base s₅ K.E.x = tmv C K.M.n base s₂ K.E.x := by
      show toM _ _ _ = toM _ _ _; rw [vx]
    obtain ez : tmv C K.M.n base s₅ K.E.z = tmv C K.M.n base s₂ K.E.z := by
      show toM _ _ _ = toM _ _ _; rw [vz]
    rw [ex, ez, hDig_ptR hV.rows hw.1 hc]
    cases ht : hTop B K.w st c i
    · have hy : tmv C K.M.n base s₅ K.E.y = -tmv C K.M.n base s₂ K.E.y := by
        show toM _ _ _ = -toM _ _ _
        rw [vy, ht]
        simp only [Bool.not_false, ↓reduceIte]
        rw [toM_sub (by omega_using [hEy₂]), toM_zero]
        grind
      rw [hy]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact Rep.negY hR
    · have hy : tmv C K.M.n base s₅ K.E.y = tmv C K.M.n base s₂ K.E.y := by
        show toM _ _ _ = toM _ _ _
        rw [vy, ht]; rfl
      rw [hy]
      simp only [↓reduceIte]
      exact hR
  · show toM _ _ _ = _
    rw [vz, ez₂]
    exact hV.one




/-- `hentrySel_okGX` without the vector registers. -/
theorem hentrySel_okG {K : TCombCfg} {C : Curve} {base : Addr} {size B B' nc st i c : Nat} {T : Addr}
    {P : Point C} {tbl : List (List (Nat × Nat))} (hL : TCombLay K size) (hC : Law C)
    (hV : HValsR K C P nc st tbl) (hpn : C.p < 2 ^ (64 * K.M.n)) {s : State} (hs : Scr s base size)
    (hM : ModOkW K.M size C.p s.mem base) (hi : i < st)
    (hc : c < nc) {x : Nat} (hx : s.gpr .rbx = BitVec.ofNat 64 x)
    (hbits : ∀ q < K.w * K.J, s.mem (off base (K.bits + q)) = if B'.testBit q then 1 else 0)
    (hz : wordsVal s.mem base K.zero K.M.n = 0) (hT : s.syms K.tsym = T)
    (hTM : TblMem s T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl)) {sel : Prog isa}
    (hsel : SelectOkAtX K sel s.mem base size x c (hIdx B K.w st c i + 1) T) {dig sgn : List Instr}
    (hdig : WP isa (.block dig) s fun t =>
      t.gpr .rax = BitVec.ofNat 64 (hIdx B K.w st c i + 1) ∧
      t.gpr .r8 = BitVec.ofNat 64 (hIdx B K.w st c i + 1) ∧ Keeps [.rax, .rcx, .rdx, .r8] s t)
    (hsgn : ∀ {t : State}, Scr t base size → t.gpr .rbx = BitVec.ofNat 64 x →
      (∀ q < K.w * K.J, t.mem (off base (K.bits + q)) = if B'.testBit q then 1 else 0) →
      Unch base [(K.E.x, 8 * K.M.n), (K.E.y, 8 * K.M.n), (K.E.z, 8 * K.M.n), (K.neg, 8 * K.M.n),
        (K.M.tmp, 8 * K.M.n)] s.mem t.mem →
      (∀ y : XReg, keepsXCode y (.block dig) = true → keepsXCode y sel = true →
        keepsXCode y (.block (VG.Impl.Mont.X86_64.sub K.M K.neg K.zero K.E.y)) = true → t.xmm y = s.xmm y) →
      WP isa (.block sgn) t fun t' => t'.gpr .rcx = bmask (!hTop B K.w st c i) ∧ Keeps [.rax, .rcx, .rdx] t t') :
    WP isa (.block dig) s fun s₁ => WP isa sel s₁ fun s₂ =>
      WP isa (.block (VG.Impl.Mont.X86_64.sub K.M K.neg K.zero K.E.y ++ sgn ++
        VG.Impl.Weierstrass.X86_64.sel K.M.n K.E.y K.E.y K.neg)) s₂
        (HEntryPost K C base size (zmul (hDig B K.w st c i) P) s) :=
  WP.mono (hentrySel_okGX hL hC hV hpn hs hM hi hc hx hbits hz hT hTM hsel hdig hsgn) fun _ h₁ =>
    WP.mono h₁ fun _ h₂ => WP.mono h₂ fun _ h => h.1

/-- The entry of comb `c` (`rbx = c`) in round `i`, selected and negated for
a clear top tooth: `E` represents `[hDig B w st c i]P`. -/
theorem hentrySel_okR {K : TCombCfg} {C : Curve} {base : Addr} {size B nc st i c : Nat} {T : Addr}
    {P : Point C} {tbl : List (List (Nat × Nat))} (hL : TCombLay K size) (hC : Law C)
    (hV : HValsR K C P nc st tbl) (hpn : C.p < 2 ^ (64 * K.M.n)) {s : State} (hs : Scr s base size)
    (hM : ModOkW K.M size C.p s.mem base) (hJ : K.J = st * nc) (hws : K.w * st < 2 ^ 31) (hi : i < st)
    (hc : c < nc) (hx : s.gpr .rbx = BitVec.ofNat 64 c)
    (hbits : ∀ q < K.w * K.J, s.mem (off base (K.bits + q)) = if B.testBit q then 1 else 0)
    (hz : wordsVal s.mem base K.zero K.M.n = 0) (hT : s.syms K.tsym = T)
    (hTM : TblMem s T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl)) {sel : Prog isa}
    (hsel : SelectOkAt K sel s.mem base size c (hIdx B K.w st c i + 1) T) :
    WP isa (.block (K.hdigit st i)) s fun s₁ => WP isa sel s₁ fun s₂ =>
      WP isa (.block (K.hnegY st i)) s₂ (HEntryPost K C base size (zmul (hDig B K.w st c i) P) s) := by
  have hw := hL.w
  obtain hzw : K.w * K.J ≤ K.kbytes + 8 * K.zw := by unfold TCombCfg.zw; have := hL.kbytes; omega_using []
  have hbits' := hL.bits
  obtain hwi : K.w * st * c + K.w * st ≤ K.w * K.J := by
    have := Nat.mul_le_mul_left (K.w * st) (show c + 1 ≤ nc from hc)
    rw [Nat.mul_add_one] at this
    rw [hJ, ← Nat.mul_assoc]; exact this
  exact hentrySel_okG (B' := B) hL hC hV hpn hs hM hi hc hx hbits hz hT hTM hsel.x
    (hdigit_ok K hs (B := B) (c := c) (N := K.w * K.J) hw.1 hw.2 hws hi hwi (by omega_using [hzw, hbits']) hx hbits)
    fun ht hxt hbt _ _ => hsignMask_ok K ht (B := B) (c := c) (N := K.w * K.J) hw.1 hws hi hwi
      (by omega_using [hzw, hbits']) hxt hbt

/-- `hentrySel_okR` for the selection by a loop (`selectL`). -/
theorem hentry_okR {K : TCombCfg} {C : Curve} {base : Addr} {size B nc st i c : Nat} {T : Addr}
    {P : Point C} {tbl : List (List (Nat × Nat))} (hL : TCombLay K size) (hC : Law C)
    (hV : HValsR K C P nc st tbl) (hpn : C.p < 2 ^ (64 * K.M.n)) {s : State} (hs : Scr s base size)
    (hM : ModOkW K.M size C.p s.mem base) (hJ : K.J = st * nc) (hws : K.w * st < 2 ^ 31) (hi : i < st)
    (hc : c < nc) (hx : s.gpr .rbx = BitVec.ofNat 64 c)
    (hbits : ∀ q < K.w * K.J, s.mem (off base (K.bits + q)) = if B.testBit q then 1 else 0)
    (hz : wordsVal s.mem base K.zero K.M.n = 0) (hT : s.syms K.tsym = T)
    (hTM : TblMem s T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl)) (h10 : K.M.n ≤ 10) :
    WP isa (.block (K.hdigit st i)) s fun s₁ => WP isa K.selectL s₁ fun s₂ =>
      WP isa (.block (K.hnegY st i)) s₂ (HEntryPost K C base size (zmul (hDig B K.w st c i) P) s) :=
  hentrySel_okR hL hC hV hpn hs hM hJ hws hi hc hx hbits hz hT hTM (SelectOk.at (selectL_ok K h10))

/-- `hentrySel_okR` for the top comb's selection (`selH`). -/
theorem hentryH_okR {K : TCombCfg} {C : Curve} {base : Addr} {size B nc st i c : Nat} {T : Addr}
    {P : Point C} {tbl : List (List (Nat × Nat))} (hL : TCombLay K size) (hC : Law C)
    (hV : HValsR K C P nc st tbl) (hpn : C.p < 2 ^ (64 * K.M.n)) {s : State} (hs : Scr s base size)
    (hM : ModOkW K.M size C.p s.mem base) (hJ : K.J = st * nc) (hws : K.w * st < 2 ^ 31) (hi : i < st)
    (hc : c < nc) (hx : s.gpr .rbx = BitVec.ofNat 64 c)
    (hbits : ∀ q < K.w * K.J, s.mem (off base (K.bits + q)) = if B.testBit q then 1 else 0)
    (hz : wordsVal s.mem base K.zero K.M.n = 0) (hT : s.syms K.tsym = T)
    (hTM : TblMem s T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl)) (h10 : K.M.n ≤ 10) :
    WP isa (.block (K.hdigit st i)) s fun s₁ => WP isa K.selH s₁ fun s₂ =>
      WP isa (.block (K.hnegY st i)) s₂ (HEntryPost K C base size (zmul (hDig B K.w st c i) P) s) :=
  hentrySel_okR hL hC hV hpn hs hM hJ hws hi hc hx hbits hz hT hTM (SelectOk.at (selH_ok K h10))

/-- The entry of comb `c` (`rbx = c`) in round `i`, selected and negated for
a clear top tooth: `E` represents `[hDig B w st c i]P`. -/
theorem hentry_ok {K : TCombCfg} {C : Curve} {base : Addr} {size B nc st i c : Nat} {T : Addr}
    {P : Point C} {tbl : List (List (Nat × Nat))} (hL : TCombLay K size) (hC : Law C)
    (hV : HVals K C P nc st tbl) (hpn : C.p < 2 ^ (64 * K.M.n)) {s : State} (hs : Scr s base size)
    (hM : ModOkW K.M size C.p s.mem base) (hJ : K.J = st * nc) (hws : K.w * st < 2 ^ 31) (hi : i < st)
    (hc : c < nc) (hx : s.gpr .rbx = BitVec.ofNat 64 c)
    (hbits : ∀ q < K.w * K.J, s.mem (off base (K.bits + q)) = if B.testBit q then 1 else 0)
    (hz : wordsVal s.mem base K.zero K.M.n = 0) (hT : s.syms K.tsym = T)
    (hTM : TblMem s T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl)) (h10 : K.M.n ≤ 10) :
    WP isa (.block (K.hdigit st i)) s fun s₁ => WP isa K.selectL s₁ fun s₂ =>
      WP isa (.block (K.hnegY st i)) s₂ (HEntryPost K C base size (zmul (hDig B K.w st c i) P) s) :=
  hentry_okR hL hC hV.toR hpn hs hM hJ hws hi hc hx hbits hz hT hTM h10

/-- `rbx = v`. -/
theorem movRbx_ok (s : State) {v : Nat} (hv : v < 2 ^ 31) :
    WP isa (.block [.mov32 .rbx (.imm (BitVec.ofNat 32 v))]) s fun t =>
      t.gpr .rbx = BitVec.ofNat 64 v ∧ Keeps [.rbx] s t := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, readSrc32, Option.map_some, State.setReg32,
    RegUpd.gpr_setReg, ite_true, Option.some.injEq, exists_eq_left']
  refine ⟨imm32_eq hv, fun r hr => ?_, rfl, rfl, rfl⟩
  simp only [List.mem_singleton] at hr
  simp only [RegUpd.gpr_setReg, hr, ite_false]


end VG.Proof.Weierstrass.X86_64
