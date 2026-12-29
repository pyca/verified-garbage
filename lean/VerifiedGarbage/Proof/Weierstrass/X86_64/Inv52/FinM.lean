module

-- separate module: it needs neither `Pass` nor the start's composition, so it builds alongside them
public import VerifiedGarbage.Proof.Weierstrass.X86_64.Inv52.Start
public import VerifiedGarbage.Proof.Weierstrass.X86_64.Inv52.PassInt
public import VerifiedGarbage.Proof.Mont.X86_64.WideOps
import VerifiedGarbage.Proof.Mont.X86_64.Wide
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Weierstrass.X86_64.InvPacked
import Mathlib.Data.Int.ModEq

/-!
# The IFMA inversion on x86-64: the end for more than six words

`finishM` after the last update and its stores: `rdi` set back to the working space's base
(`fmA`), `d`'s limbs to `n + 1` words (`fmW`), negated if `f = -1` (`fmN`), `32 m` added
(`fm32`), `q m` added for `q = -m⁻¹ W mod 2^64` (`fmR`), and `W / 2^64 mod m` to `out` with
the registers restored (`fmE`). All but the words of `d` are `Mont.X86_64`'s chains of words
in memory, whose lemmas these pieces call.
-/

@[expose] public section

namespace VG.Proof.Weierstrass.X86_64.Inv52

open VG VG.X86_64 VG.Impl.Weierstrass.X86_64.Inv52
open VG.Impl.Mont.X86_64 (sc zeroWords chainW selectsW memRow csubW)
open VG.Proof.Mont.X86_64 (Scr KeepRegs Near zeroWords_ok chainWAdd_ok chainWSub_ok selectsW_ok memRow_ok
  csubW_ok storeReg_ok movMem_ok ea_sc ld_sc st_sc)

local notation "mword" => VG.Proof.Mont.word
local notation "mval" => VG.Proof.Mont.wordsVal

/-! ## What the end writes -/

/-- Memory kept but in the working area and `out`. -/
def InFr (C : Cfg) (base : Addr) (m m' : Mem) : Prop :=
  ∀ x, (VG.Proof.Mont.ofs base x < C.fb ∨ C.fb + FRAME ≤ VG.Proof.Mont.ofs base x) →
    (VG.Proof.Mont.ofs base x < C.out ∨ C.out + 8 * C.n ≤ VG.Proof.Mont.ofs base x) → m' x = m x

theorem InFr.refl (C : Cfg) (base : Addr) (m : Mem) : InFr C base m m := fun _ _ _ => rfl

theorem InFr.trans {C : Cfg} {base : Addr} {m m' m'' : Mem} (h : InFr C base m m') (h' : InFr C base m' m'') :
    InFr C base m m'' := fun x a b => (h' x a b).trans (h x a b)

theorem InFr.of_area {C : Cfg} {base : Addr} {m m' : Mem} {o k : Nat} (h : VG.Proof.Mont.Outside base o k m m')
    (ho : C.fb ≤ o) (hk : o + k ≤ C.fb + FRAME) : InFr C base m m' := fun x a _ => h x (by omega)

theorem InFr.of_out {C : Cfg} {base : Addr} {m m' : Mem} (h : VG.Proof.Mont.Outside base C.out (8 * C.n) m m') :
    InFr C base m m' := fun x _ b => h x b

theorem InFr.of_eq {C : Cfg} {base : Addr} {m m' : Mem} (h : m' = m) : InFr C base m m' := fun _ _ _ => by rw [h]

/-! ## The mask of `f`'s sign -/

def fmsk (v : BitVec 64) : BitVec 64 := BitVec.setWidth 64 (BitVec.setWidth 32 (v >>> 1) &&& 1) - 1

theorem fmsk_eq (v : BitVec 64) :
    fmsk v = if v.toNat / 2 % 2 = 1 then 0 else BitVec.allOnes 64 := by
  apply BitVec.eq_of_toNat_eq
  have h : (BitVec.setWidth 64 (BitVec.setWidth 32 (v >>> 1) &&& 1)).toNat = v.toNat / 2 % 2 := by
    simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      show (1 : BitVec 32).toNat = 1 from rfl, Nat.and_one_is_mod]
    omega
  rw [fmsk, BitVec.toNat_sub, h]
  split <;> simp only [BitVec.toNat_allOnes, show (0 : BitVec 64).toNat = 0 from rfl,
    show (1 : BitVec 64).toNat = 1 from rfl] <;> omega

theorem fmskc_ok {s : State} {base : Addr} {Z : Nat} (hs : Scr s base Z) {d : Nat} (hd : d + 8 ≤ Z) :
    WP isa (.block [.mov .rax (.mem (sc d)), .shift .shr .rax 1, .alu32 .and .rax (.imm 1), .alu .sub .rax (.imm 1)])
      s fun t => t.gpr .rax = fmsk (mword s.mem base d) ∧ VG.Proof.X25519.X86_64.Keeps [.rax] s t := by
  irun [State.load64, ea_sc, hs.rdi, ld_sc hs hd, execAlu32, readSrc32, execShift]
  refine ⟨rfl, fun r hr => ?_, rfl, rfl, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  simp only [RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, RegUpd.gpr_setFlags, hr, ite_false]

/-! ## Negated if `f = -1` -/

theorem keepRegs_of_keeps {rs rs' : List Reg} {s t : State} (h : VG.Proof.X25519.X86_64.Keeps rs s t)
    (hs : ∀ r ∈ rs, r ∈ rs') : KeepRegs rs' s t :=
  ⟨fun r hr => h.1 r fun h' => hr (hs r h'), h.2.2.1, h.2.2.2⟩

theorem keepRegs_mono {rs rs' : List Reg} {s t : State} (h : KeepRegs rs s t) (hs : ∀ r ∈ rs, r ∈ rs') :
    KeepRegs rs' s t :=
  ⟨fun r hr => h.gpr r fun h' => hr (hs r h'), h.rd, h.wr⟩

/-- `W` (`k` words at `w`) replaced by `-W mod 2^(64 k)` if bit 1 of the word at `f` is set, through `T`
(`k` words at `t`, past `W`). -/
theorem fmN_ok {k : Nat} (hk : 0 < k) {s : State} {base : Addr} {Z : Nat} (hs : Scr s base Z) {w t f : Nat}
    (hwt : w + 8 * k = t) (ht : t + 8 * k ≤ Z) (hf : f + 8 ≤ Z) (hfw : f + 8 ≤ w ∨ t + 8 * k ≤ f) :
    WP isa (.block (zeroWords k t ++ chainW .sub .sbb k t t w ++
        ([.mov .rax (.mem (sc f)), .shift .shr .rax 1, .alu32 .and .rax (.imm 1), .alu .sub .rax (.imm 1)] : List Instr) ++
        selectsW k t w)) s fun s' =>
      (mval s'.mem base w k : Int) % 2 ^ (64 * k) =
        (if (mword s.mem base f).toNat / 2 % 2 = 1 then -(mval s.mem base w k : Int) else mval s.mem base w k) %
          2 ^ (64 * k) ∧
      KeepRegs [.r8, .rax, .rdx] s s' ∧ VG.Proof.Mont.Outside base w (16 * k) s.mem s'.mem := by
  have hn := hs.nowrap
  simp only [List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (zeroWords_ok hs (k := k) (t := t) ht) fun s₁ ⟨z₁, k₁, O₁⟩ => ?_
  have hs₁ := hs.of_keepRegs k₁ (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (chainWSub_ok k hs₁ (op := .sub) (c := false) (.inl ⟨rfl, rfl⟩) (.inl hk) (t := t) (a := t) (b := w)
    ht ht (by omega) (Or.inl rfl) (Or.inr (Or.inl (by omega)))) fun s₂ ⟨c₂, _, e₂, k₂, O₂⟩ => ?_
  have hs₂ := hs₁.of_keepRegs k₂ (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (fmskc_ok hs₂ hf) fun s₃ ⟨r₃, k₃⟩ => ?_
  have hs₃ := hs₂.of_keeps k₃ (by decide)
  have hW₁ : mval s₁.mem base w k = mval s.mem base w k := O₁.wordsVal (by omega) (by omega)
  have hW₂ : mval s₂.mem base w k = mval s.mem base w k := by rw [O₂.wordsVal (by omega) (by omega), hW₁]
  have hF₂ : mword s₂.mem base f = mword s.mem base f := by
    rw [O₂.word (by omega) (by omega), O₁.word (by omega) (by omega)]
  rw [z₁, hW₁, Bool.toNat_false, Nat.add_zero, Nat.zero_add] at e₂
  rw [hF₂, fmsk_eq] at r₃
  refine WP.mono (selectsW_ok k (decide ((mword s.mem base f).toNat / 2 % 2 = 1)) hs₃ (x := t) (o := w) ht (by omega)
    (Or.inr (by omega)) (by rw [r₃]; simp only [decide_eq_true_eq])) fun s₄ ⟨e₄, k₄, O₄⟩ => ?_
  refine ⟨?_, ((keepRegs_mono (k₁.trans k₂) (by decide)).trans (keepRegs_of_keeps k₃ (by decide))).trans
    (keepRegs_mono k₄ (by decide)), fun x hx => ?_⟩
  · rw [e₄, k₃.2.1]
    have hT : mval s₂.mem base t k + mval s.mem base w k = 2 ^ (64 * k) * c₂.toNat := e₂
    by_cases hb : (mword s.mem base f).toNat / 2 % 2 = 1
    · simp only [hb, decide_true, ↓reduceIte]
      have : (mval s₂.mem base t k : Int) = -(mval s.mem base w k) + 2 ^ (64 * k) * c₂.toNat := by
        have : ((mval s₂.mem base t k + mval s.mem base w k : Nat) : Int) = ((2 ^ (64 * k) * c₂.toNat : Nat) : Int) :=
          by rw [hT]
        push_cast at this; linarith
      rw [this, Int.add_mul_emod_self_left]
    · simp only [hb, decide_false, Bool.false_eq_true, ↓reduceIte, hW₂]
  · have a₁ := O₁ x (by omega)
    have a₂ := O₂ x (by omega)
    have a₄ := O₄ x (by omega)
    rw [a₄, k₃.2.1, a₂, a₁]

/-! ## `32 m` added -/

theorem mov32c_ok (s : State) :
    WP isa (.block [.mov32 .rcx (.imm 32)]) s fun t => (t.gpr .rcx).toNat = 32 ∧
      VG.Proof.X25519.X86_64.Keeps [.rcx] s t := by
  irun
  refine ⟨rfl, fun r hr => ?_, rfl, rfl, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  simp only [RegUpd.gpr_setReg, hr, ite_false]

theorem modW_split (B a x : Nat) : (B * (a % 2 ^ 64) + x) % (B * 2 ^ 64) = (B * a + x) % (B * 2 ^ 64) := by
  conv_rhs => rw [← Nat.mod_add_div a (2 ^ 64)]
  rw [Nat.mul_add, Nat.add_right_comm, ← Nat.mul_assoc, Nat.add_mul_mod_self_left]

/-- `W += 32 M`, modulo `2^(64 (n + 1))`, through `T` (`n + 1` words past `W`). -/
theorem fm32_ok {n : Nat} (hn0 : 0 < n) {s : State} {base : Addr} {Z : Nat} (hs : Scr s base Z) {w t mo : Nat}
    (hwt : w + 8 * (n + 1) = t) (ht : t + 8 * (n + 1) ≤ Z) (hmo : mo + 8 * n ≤ Z)
    (hsep : mo + 8 * n ≤ w ∨ t + 8 * (n + 1) ≤ mo) :
    WP isa (.block (zeroWords n t ++ ([.mov32 .rcx (.imm 32)] : List Instr) ++ memRow n t mo ++ ([.store (sc (t + 8 * n)) .rsi] : List Instr) ++
        chainW .add .adc (n + 1) w w t)) s fun s' =>
      mval s'.mem base w (n + 1) % 2 ^ (64 * (n + 1)) =
        (mval s.mem base w (n + 1) + 32 * mval s.mem base mo n) % 2 ^ (64 * (n + 1)) ∧
      KeepRegs [.r8, .rcx, .rsi, .rax, .rdx] s s' ∧ VG.Proof.Mont.Outside base w (16 * (n + 1)) s.mem s'.mem := by
  have hnw := hs.nowrap
  simp only [List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (zeroWords_ok hs (k := n) (t := t) (by omega)) fun s₁ ⟨z₁, k₁, O₁⟩ => ?_
  have hs₁ := hs.of_keepRegs k₁ (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (mov32c_ok s₁) fun s₂ ⟨c₂, k₂⟩ => ?_
  have hs₂ := hs₁.of_keeps k₂ (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (memRow_ok hs₂ (k := n) (t := t) (d := mo) (by omega) hmo (by omega)) fun s₃ ⟨e₃, k₃, O₃⟩ => ?_
  have hs₃ := hs₂.of_keepRegs k₃ (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (storeReg_ok hs₃ .rsi (d := t + 8 * n) (by omega)) fun s₄ ⟨m₄, g₄, cf₄, k₄⟩ => ?_
  have hs₄ := hs₃.of_keepRegs k₄ (by decide)
  refine WP.mono (chainWAdd_ok (n + 1) hs₄ (op := .add) (c := false) (.inl ⟨rfl, rfl⟩) (.inl (by omega)) (t := w)
    (a := w) (b := t) (by omega) (by omega) ht (Or.inl rfl) (Or.inr (Or.inr (by omega)))) fun s₅ ⟨c₅, _, e₅, k₅, O₅⟩ => ?_
  have O₄ : VG.Proof.Mont.Outside base (t + 8 * n) 8 s₃.mem s₄.mem := by
    rw [m₄]; exact VG.Proof.Mont.writeW_outside _ _ _ (by omega)
  have eW : mval s₄.mem base w (n + 1) = mval s.mem base w (n + 1) := by
    rw [O₄.wordsVal (by omega) (by omega), O₃.wordsVal (by omega) (by omega), k₂.2.1,
      O₁.wordsVal (by omega) (by omega)]
  have eM : mval s₂.mem base mo n = mval s.mem base mo n := by
    rw [k₂.2.1, O₁.wordsVal (by omega) (by omega)]
  have e₃' : mval s₃.mem base t n + 2 ^ (64 * n) * (s₃.gpr .rsi).toNat = 32 * mval s.mem base mo n := by
    rw [e₃, k₂.2.1, z₁, c₂, ← eM, k₂.2.1, Nat.zero_add]
  have eT : mval s₄.mem base t (n + 1) = 32 * mval s.mem base mo n := by
    rw [VG.Proof.Mont.wordsVal_succ_top, O₄.wordsVal (by omega) (by omega), m₄, VG.Proof.Mont.word_writeW_self]
    exact e₃'
  rw [eW, eT] at e₅
  simp only [Bool.toNat_false, Nat.add_zero] at e₅
  refine ⟨by rw [← e₅, Nat.add_mul_mod_self_left], ?_, fun x hx => ?_⟩
  · exact (((keepRegs_mono k₁ (by decide)).trans (keepRegs_of_keeps k₂ (by decide))).trans
      ((keepRegs_mono k₃ (by decide)).trans (keepRegs_mono k₄ (by decide)))).trans (keepRegs_mono k₅ (by decide))
  · rw [O₅ x (by omega), O₄ x (by omega), O₃ x (by omega), k₂.2.1, O₁ x (by omega)]

/-! ## `q m` added -/

theorem fmq_ok {s : State} {base : Addr} {Z : Nat} (hs : Scr s base Z) {w mi : Nat} (hw : w + 8 ≤ Z)
    (hmi : mi + 8 ≤ Z) :
    WP isa (.block [.mov .r8 (.mem (sc w)), .mov .rcx (.mem (sc mi)), .imul .rcx .r8]) s fun t =>
      t.gpr .rcx = mword s.mem base mi * mword s.mem base w ∧ VG.Proof.X25519.X86_64.Keeps [.r8, .rcx] s t := by
  irun [State.load64, ea_sc, hs.rdi, ld_sc hs hw, ld_sc hs hmi, execImul, BitVec.ofInt_mul, BitVec.ofInt_toInt]
  refine ⟨fun r hr => ?_, rfl, rfl, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, hr.1, hr.2, ite_false]

theorem fmtop_ok {s : State} {base : Addr} {Z : Nat} (hs : Scr s base Z) {d : Nat} (hd : d + 8 ≤ Z) :
    WP isa (.block [.mov .r8 (.mem (sc d)), .alu .add .r8 (.reg .rsi), .store (sc d) .r8]) s fun t =>
      t.mem = s.mem.writeW (VG.Proof.Mont.off base d) (mword s.mem base d + s.gpr .rsi) ∧
      KeepRegs [.r8] s t := by
  irun [State.load64, State.store64, ea_sc, hs.rdi, ld_sc hs hd, st_sc hs hd]
  refine ⟨fun r hr => ?_, rfl, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  simp only [RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, hr, ite_false]

/-- `W += q M` for `q = m' W₀ mod 2^64` (`m'` at `mi`), modulo `2^(64 (n + 1))`. -/
theorem fmR_ok {n : Nat} {s : State} {base : Addr} {Z : Nat} (hs : Scr s base Z) {w mo mi : Nat}
    (hw : w + 8 * (n + 1) ≤ Z) (hmo : mo + 8 * n ≤ Z) (hmi : mi + 8 ≤ Z)
    (hsep : mo + 8 * n ≤ w ∨ w + 8 * (n + 1) ≤ mo) :
    WP isa (.block (([.mov .r8 (.mem (sc w)), .mov .rcx (.mem (sc mi)), .imul .rcx .r8] : List Instr) ++ memRow n w mo ++
        ([.mov .r8 (.mem (sc (w + 8 * n))), .alu .add .r8 (.reg .rsi), .store (sc (w + 8 * n)) .r8] : List Instr))) s fun s' =>
      mval s'.mem base w (n + 1) % 2 ^ (64 * (n + 1)) =
        (mval s.mem base w (n + 1) + (mword s.mem base mi * mword s.mem base w).toNat * mval s.mem base mo n) %
          2 ^ (64 * (n + 1)) ∧
      KeepRegs [.r8, .rcx, .rsi, .rax, .rdx] s s' ∧ VG.Proof.Mont.Outside base w (8 * (n + 1)) s.mem s'.mem := by
  have hnw := hs.nowrap
  rw [List.append_assoc, WP.block_append_iff]
  refine WP.mono (fmq_ok hs (w := w) (mi := mi) (by omega) hmi) fun s₁ ⟨q₁, k₁⟩ => ?_
  have hs₁ := hs.of_keeps k₁ (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (memRow_ok hs₁ (k := n) (t := w) (d := mo) (by omega) hmo (by omega)) fun s₂ ⟨e₂, k₂, O₂⟩ => ?_
  have hs₂ := hs₁.of_keepRegs k₂ (by decide)
  refine WP.mono (fmtop_ok hs₂ (d := w + 8 * n) (by omega)) fun s₃ ⟨m₃, k₃⟩ => ?_
  have eN : mword s₂.mem base (w + 8 * n) = mword s.mem base (w + 8 * n) := by
    rw [O₂.word (by omega) (by omega), k₁.2.1]
  have eV : mval s₃.mem base w (n + 1) =
      mval s₂.mem base w n + 2 ^ (64 * n) * (((mword s.mem base (w + 8 * n)).toNat + (s₂.gpr .rsi).toNat) % 2 ^ 64) := by
    rw [VG.Proof.Mont.wordsVal_succ_top, m₃,
      (VG.Proof.Mont.writeW_outside s₂.mem base (d := w + 8 * n) _ (by omega)).wordsVal (by omega) (by omega),
      VG.Proof.Mont.word_writeW_self, BitVec.toNat_add, eN]
  have hP : 2 ^ (64 * (n + 1)) = 2 ^ (64 * n) * 2 ^ 64 := by rw [Nat.mul_succ, Nat.pow_add]
  refine ⟨?_, ((keepRegs_of_keeps k₁ (by decide)).trans (keepRegs_mono k₂ (by decide))).trans
    (keepRegs_mono k₃ (by decide)), fun x hx => ?_⟩
  · rw [eV, hP, Nat.add_comm (mval s₂.mem base w n), modW_split, VG.Proof.Mont.wordsVal_succ_top]
    generalize (2 : Nat) ^ (64 * n) = B at e₂ ⊢
    generalize mval s₂.mem base w n = X at e₂ ⊢
    generalize (mword s.mem base (w + 8 * n)).toNat = a
    generalize (s₂.gpr .rsi).toNat = r at e₂ ⊢
    rw [Nat.mul_add]
    generalize B * r = Br at e₂ ⊢
    generalize B * a = Ba
    rw [k₁.2.1, q₁] at e₂
    rw [show Ba + Br + X = mval s.mem base w n + Ba + (mword s.mem base mi * mword s.mem base w).toNat *
      mval s.mem base mo n by omega]
  · rw [m₃, VG.Proof.Mont.writeW_outside s₂.mem base (d := w + 8 * n) _ (by omega) x (by omega), O₂ x (by omega),
      k₁.2.1]

/-! ## The result and the registers restored -/

theorem fmRest_ok {s : State} {base : Addr} {Z : Nat} (hs : Scr s base Z) {a : Nat} (ha : a + 32 ≤ Z) :
    WP isa (.block [.mov .rbx (.mem (sc a)), .mov .r12 (.mem (sc (a + 8))), .mov .r13 (.mem (sc (a + 16))),
      .mov .r15 (.mem (sc (a + 24))), .mov32 .rax (.imm 0), .kmovwK .k1 .rax, .kmovwK .k2 .rax, .vop .vzeroupper]) s
      fun t => t.gpr .rbx = mword s.mem base a ∧ t.gpr .r12 = mword s.mem base (a + 8) ∧
        t.gpr .r13 = mword s.mem base (a + 16) ∧ t.gpr .r15 = mword s.mem base (a + 24) ∧
        GKeep [.rbx, .r12, .r13, .r15, .rax] s t ∧ t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr := by
  irun [State.load64, ea_sc, hs.rdi, ld_sc hs (d := a) (by omega), ld_sc hs (d := a + 8) (by omega),
    ld_sc hs (d := a + 16) (by omega), ld_sc hs (d := a + 24) (by omega), VOp.exec, State.setK]
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  obtain ⟨h1, h2, h3, h4, h5⟩ := hr
  simp only [RegUpd.gpr_setReg, h1, h2, h3, h4, h5, ↓reduceIte]

/-! ## `rdi` back at the working space, and `d`'s top limb unbiased -/

theorem subRdi_ok (C : Cfg) {s : State} {base : Addr} {Z : Nat} (hs : WS C s base Z) (hfb : C.fb < 2 ^ 31) :
    WP isa (.block [.alu .sub .rdi (.imm (BitVec.ofNat 32 C.fb))]) s fun t =>
      Scr t base Z ∧ GKeep [.rdi] s t ∧ t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr := by
  irun
  refine ⟨⟨?_, hs.wr, hs.nowrap⟩, fun r hr => ?_⟩
  · simp only [RegUpd.gpr_setReg, ↓reduceIte]
    rw [sx_fb hfb, hs.rdi, BitVec.add_sub_cancel]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  simp only [RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, hr, ite_false]

theorem unb_ok {s : State} {base : Addr} {Z : Nat} (hs : Scr s base Z) {a b : Nat} (ha : a + 8 ≤ Z) (hb : b + 8 ≤ Z) :
    WP isa (.block [.mov .rax (.mem (sc a)), .alu .sub .rax (.mem (sc b)), .store (sc a) .rax]) s fun t =>
      t.mem = s.mem.writeW (VG.Proof.Mont.off base a) (mword s.mem base a - mword s.mem base b) ∧
      KeepRegs [.rax] s t := by
  irun [State.load64, State.store64, ea_sc, hs.rdi, ld_sc hs ha, ld_sc hs hb, st_sc hs ha]
  refine ⟨fun r hr => ?_, rfl, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  simp only [RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, hr, ite_false]

/-! ## `d`'s limbs to words -/

/-- Limb `j`'s bits in word `i` (`dterm`). -/
def termV (l : BitVec 64) (L i j : Nat) : BitVec 64 :=
  if 52 * j ≤ 64 * i then
    (if 64 * i - 52 * j = 0 then l else if j + 1 = L then l.sshiftRight (min (64 * i - 52 * j) 63)
     else l >>> (64 * i - 52 * j))
  else l <<< (52 * j - 64 * i)

/-- Word `i` of the limbs `l` (`dword`). -/
def dwordV (l : Nat → BitVec 64) (L i : Nat) : BitVec 64 :=
  match dterms L i with
  | [] => 0
  | t :: ts => ts.foldl (fun a j => a ||| termV (l j) L i j) (termV (l t) L i t)

/-- `d`'s limb `j` in the staging area. -/
abbrev dlv (C : Cfg) (m : Mem) (base : Addr) (j : Nat) : BitVec 64 := mword m base (fo C (STG + 32 * j + 16))

theorem dterm_ok (C : Cfg) {s : State} {base : Addr} {Z : Nat} (hs : Scr s base Z) {i j : Nat} (r : Reg)
    (hj : fo C (STG + 32 * j + 16) + 8 ≤ Z) (hc : 52 * j < 64 * i + 64)
    (ht : j + 1 = C.L ∨ 64 * i < 52 * j + 52) :
    WP isa (.block (dterm C i j r)) s fun t => t.gpr r = termV (dlv C s.mem base j) C.L i j ∧
      VG.Proof.X25519.X86_64.Keeps [r] s t := by
  have kp : ∀ {t : State}, (∀ q, q ≠ r → t.gpr q = s.gpr q) → t.mem = s.mem → t.rd = s.rd → t.wr = s.wr →
      VG.Proof.X25519.X86_64.Keeps [r] s t := fun hg hm hrd hw =>
    ⟨fun q hq => hg q (by simpa using hq), hm, hrd, hw⟩
  unfold dterm termV
  by_cases h1 : 52 * j ≤ 64 * i
  · by_cases h2 : 64 * i - 52 * j = 0
    · simp only [h1, h2, ↓reduceIte, List.append_nil]
      irun [State.load64, ea_sc, hs.rdi, ld_sc hs hj, sdl]
      exact kp (fun q hq => by simp only [RegUpd.gpr_setReg, hq, ite_false]) rfl rfl rfl
    · by_cases h3 : j + 1 = C.L
      · have hk : 1 ≤ min (64 * i - 52 * j) 63 ∧ min (64 * i - 52 * j) 63 ≤ 63 := by omega
        simp only [h1, h2, h3, ↓reduceIte, List.cons_append, List.nil_append]
        irun [State.load64, ea_sc, hs.rdi, ld_sc hs hj, sdl, execShift, hk]
        exact kp (fun q hq => by simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, hq, ite_false]) rfl rfl rfl
      · have hk : 1 ≤ 64 * i - 52 * j ∧ 64 * i - 52 * j ≤ 63 := by omega
        simp only [h1, h2, h3, ↓reduceIte, List.cons_append, List.nil_append]
        irun [State.load64, ea_sc, hs.rdi, ld_sc hs hj, sdl, execShift, hk]
        exact kp (fun q hq => by simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, hq, ite_false]) rfl rfl rfl
  · have hk : 1 ≤ 52 * j - 64 * i ∧ 52 * j - 64 * i ≤ 63 := by omega
    simp only [h1, ↓reduceIte, List.cons_append, List.nil_append]
    irun [State.load64, ea_sc, hs.rdi, ld_sc hs hj, sdl, execShift, hk]
    exact kp (fun q hq => by simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, hq, ite_false]) rfl rfl rfl

theorem mem_dterms {L i j : Nat} (h : j ∈ dterms L i) :
    j < L ∧ 52 * j < 64 * i + 64 ∧ (j + 1 = L ∨ 64 * i < 52 * j + 52) := by
  simp only [dterms, List.mem_filter, List.mem_range, decide_eq_true_eq] at h
  exact ⟨h.1, h.2.1, h.2.2⟩

theorem orFold_ok (C : Cfg) {base : Addr} {Z : Nat} (i : Nat) (hj : ∀ j, j < C.L → fo C (STG + 32 * j + 16) + 8 ≤ Z) :
    ∀ (ts : List Nat) {s : State} (acc : BitVec 64), Scr s base Z → (∀ j ∈ ts, j ∈ dterms C.L i) →
    s.gpr .rax = acc →
    WP isa (.block (ts.flatMap fun j => dterm C i j .rdx ++ ([.alu .or .rax (.reg .rdx)] : List Instr))) s fun t =>
      t.gpr .rax = ts.foldl (fun a j => a ||| termV (dlv C s.mem base j) C.L i j) acc ∧
      VG.Proof.X25519.X86_64.Keeps [.rax, .rdx] s t
  | [], s, acc, _, _, ha => WP.block_nil ⟨ha, fun _ _ => rfl, rfl, rfl, rfl⟩
  | j :: ts, s, acc, hs, hts, ha => by
    obtain ⟨m1, m2, m3⟩ := mem_dterms (hts j List.mem_cons_self)
    rw [List.flatMap_cons, List.append_assoc, WP.block_append_iff]
    refine WP.mono (dterm_ok C hs .rdx (hj j m1) m2 m3) fun s₁ ⟨r₁, k₁⟩ => ?_
    rw [WP.block_append_iff]
    refine WP.mono (show WP isa (.block [.alu .or .rax (.reg .rdx)]) s₁ fun s₂ =>
        s₂.gpr .rax = s₁.gpr .rax ||| s₁.gpr .rdx ∧ VG.Proof.X25519.X86_64.Keeps [.rax] s₁ s₂ by
      irun
      refine ⟨fun q hq => ?_, rfl, rfl, rfl⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      simp only [RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, hq, ite_false]) fun s₂ ⟨r₂, k₂⟩ => ?_
    have hs₂ : Scr s₂ base Z := (hs.of_keeps k₁ (by decide)).of_keeps k₂ (by decide)
    refine WP.mono (orFold_ok C i hj ts (acc ||| termV (dlv C s.mem base j) C.L i j) hs₂
      (fun j' h' => hts j' (List.mem_cons_of_mem _ h')) (by rw [r₂, r₁, k₁.1 .rax (by decide), ha]))
      fun t ⟨r₃, k₃⟩ => ⟨?_, ?_⟩
    · rw [r₃, List.foldl_cons, k₂.2.1, k₁.2.1]
    · exact ⟨fun q hq => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
        rw [k₃.1 q (by simp [hq.1, hq.2]), k₂.1 q (by simp [hq.1]), k₁.1 q (by simp [hq.2])],
        by rw [k₃.2.1, k₂.2.1, k₁.2.1], by rw [k₃.2.2.1, k₂.2.2.1, k₁.2.2.1], by rw [k₃.2.2.2, k₂.2.2.2, k₁.2.2.2]⟩

theorem dword_ok (C : Cfg) {s : State} {base : Addr} {Z : Nat} (hs : Scr s base Z) (i : Nat)
    (hj : ∀ j, j < C.L → fo C (STG + 32 * j + 16) + 8 ≤ Z) :
    WP isa (.block (Impl.Weierstrass.X86_64.Inv52.dword C i)) s fun t =>
      t.gpr .rax = dwordV (dlv C s.mem base) C.L i ∧ VG.Proof.X25519.X86_64.Keeps [.rax, .rdx] s t := by
  unfold Impl.Weierstrass.X86_64.Inv52.dword dwordV
  generalize hd : dterms C.L i = ds
  have hsub : ∀ j ∈ ds, j ∈ dterms C.L i := fun _ h => hd ▸ h
  cases ds with
  | nil =>
    irun
    refine ⟨fun q hq => ?_, rfl, rfl, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    simp only [RegUpd.gpr_setReg, hq.1, ite_false]
  | cons t ts =>
    obtain ⟨m1, m2, m3⟩ := mem_dterms (hsub t List.mem_cons_self)
    rw [WP.block_append_iff]
    refine WP.mono (dterm_ok C hs .rax (hj t m1) m2 m3) fun s₁ ⟨r₁, k₁⟩ => ?_
    refine WP.mono (orFold_ok C i hj ts _ (hs.of_keeps k₁ (by decide)) (fun j h => hsub j (List.mem_cons_of_mem _ h))
      r₁) fun u ⟨r₂, k₂⟩ => ⟨by rw [r₂, k₁.2.1], fun q hq => ?_, by rw [k₂.2.1, k₁.2.1], by rw [k₂.2.2.1, k₁.2.2.1],
      by rw [k₂.2.2.2, k₁.2.2.2]⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    rw [k₂.1 q (by simp [hq.1, hq.2]), k₁.1 q (by simp [hq.1])]

/-! ### The words' value -/

theorem or_disj (hi lo : BitVec 64) (k : Nat) (hlo : lo.toNat < 2 ^ k) (hd : 2 ^ k ∣ hi.toNat) :
    (hi ||| lo).toNat = hi.toNat + lo.toNat := by
  rw [BitVec.toNat_or]
  obtain ⟨c, hc⟩ := hd
  rw [hc, ← Nat.two_pow_add_eq_or_of_lt hlo c]

theorem or_disj' (lo hi : BitVec 64) (k : Nat) (hlo : lo.toNat < 2 ^ k) (hd : 2 ^ k ∣ hi.toNat) :
    (lo ||| hi).toNat = hi.toNat + lo.toNat := by
  rw [BitVec.or_comm]; exact or_disj hi lo k hlo hd

theorem shl_toNat (x : BitVec 64) (n : Nat) : (x <<< n).toNat = x.toNat * 2 ^ n % 2 ^ 64 := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]

theorem shr_toNat (x : BitVec 64) (n : Nat) : (x >>> n).toNat = x.toNat / 2 ^ n := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem sar_toNat (x : BitVec 64) (n : Nat) :
    ((x.sshiftRight n).toNat : Int) % 2 ^ 64 = (x.toInt / 2 ^ n) % 2 ^ 64 := by
  have h := BitVec.toInt_sshiftRight (x := x) (n := n)
  rw [Int.shiftRight_eq_div_pow, Nat.cast_pow, Nat.cast_ofNat] at h
  rw [← h, BitVec.toInt_eq_toNat_cond]
  have := (x.sshiftRight n).isLt
  split <;> push_cast <;> omega


theorem foldl_or_congr {l l' : Nat → BitVec 64} {L i : Nat} :
    ∀ (ts : List Nat) (acc : BitVec 64), (∀ j ∈ ts, l j = l' j) →
    ts.foldl (fun a j => a ||| termV (l j) L i j) acc = ts.foldl (fun a j => a ||| termV (l' j) L i j) acc
  | [], _, _ => rfl
  | t :: ts, acc, h => by
    rw [List.foldl_cons, List.foldl_cons, h t List.mem_cons_self]
    exact foldl_or_congr ts _ fun j hj => h j (List.mem_cons_of_mem _ hj)

theorem dwordV_congr {l l' : Nat → BitVec 64} {L i : Nat} (h : ∀ j, j < L → l j = l' j) :
    dwordV l L i = dwordV l' L i := by
  unfold dwordV
  have hm : ∀ j ∈ dterms L i, j < L := fun j hj => (mem_dterms hj).1
  generalize dterms L i = ds at hm ⊢
  cases ds with
  | nil => rfl
  | cons t ts =>
    simp only
    rw [h t (hm t List.mem_cons_self)]
    exact foldl_or_congr ts _ fun j hj => h j (hm j (List.mem_cons_of_mem _ hj))

theorem fmW_ok (C : Cfg) {base : Addr} {Z : Nat} (hj : ∀ j, j < C.L → fo C (STG + 32 * j + 16) + 8 ≤ Z) :
    ∀ k, oW C 0 + 8 * k ≤ fo C STG → fo C STG ≤ Z → ∀ {s : State}, Scr s base Z →
    WP isa (.block ((List.range k).flatMap fun i =>
        Impl.Weierstrass.X86_64.Inv52.dword C i ++ ([.store (sc (oW C i)) .rax] : List Instr))) s fun t =>
      (∀ i, i < k → mword t.mem base (oW C i) = dwordV (dlv C s.mem base) C.L i) ∧
      KeepRegs [.rax, .rdx] s t ∧ VG.Proof.Mont.Outside base (oW C 0) (8 * k) s.mem t.mem
  | 0, _, _, s, _ => WP.block_nil ⟨fun _ h => absurd h (Nat.not_lt_zero _), ⟨fun _ _ => rfl, rfl, rfl⟩,
      VG.Proof.Mont.Outside.refl _ _ _ _⟩
  | k + 1, hk, hZ, s, hs => by
    have hn := hs.nowrap
    have eo : ∀ i, oW C i = oW C 0 + 8 * i := fun i => by simp only [oW, fo]; omega
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      WP.block_append_iff]
    refine WP.mono (fmW_ok C hj k (by omega) hZ hs) fun s₁ ⟨v₁, k₁, O₁⟩ => ?_
    have hs₁ := hs.of_keepRegs k₁ (by decide)
    rw [WP.block_append_iff]
    refine WP.mono (dword_ok C hs₁ k hj) fun s₂ ⟨r₂, k₂⟩ => ?_
    have hs₂ := hs₁.of_keeps k₂ (by decide)
    refine WP.mono (storeReg_ok hs₂ .rax (d := oW C k) (by rw [eo]; omega)) fun t ⟨m₃, g₃, _, k₃⟩ => ?_
    have hl : ∀ j, j < C.L → dlv C s₁.mem base j = dlv C s.mem base j := fun j hjl => by
      simp only [dlv]
      exact O₁.word (by simp only [oW, fo, STG_eq] at hk ⊢; omega) (by have := hj j hjl; omega)
    have O₃ : VG.Proof.Mont.Outside base (oW C k) 8 s₂.mem t.mem := by
      rw [m₃]; exact VG.Proof.Mont.writeW_outside _ _ _ (by rw [eo]; omega)
    refine ⟨fun i hi => ?_, ((keepRegs_mono k₁ (by decide)).trans (keepRegs_of_keeps k₂ (by decide))).trans
      (keepRegs_mono k₃ (by decide)), fun x hx => ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
      · have := eo k
        have := eo i
        rw [O₃.word (by omega) (by omega), k₂.2.1]
        exact v₁ i h
      · rw [m₃, VG.Proof.Mont.word_writeW_self, r₂, dwordV_congr hl]
    · rw [O₃ x (by rw [eo]; omega), k₂.2.1, O₁ x (by omega)]

/-- The words of `d`'s eleven limbs, the top one unbiased (`dwordV` for eleven limbs). -/
def WV9 (l : Nat → BitVec 64) : Nat → BitVec 64
  | 0 => l 0 ||| l 1 <<< 52
  | 1 => l 1 >>> 12 ||| l 2 <<< 40
  | 2 => l 2 >>> 24 ||| l 3 <<< 28
  | 3 => l 3 >>> 36 ||| l 4 <<< 16
  | 4 => (l 4 >>> 48 ||| l 5 <<< 4) ||| l 6 <<< 56
  | 5 => l 6 >>> 8 ||| l 7 <<< 44
  | 6 => l 7 >>> 20 ||| l 8 <<< 32
  | 7 => l 8 >>> 32 ||| l 9 <<< 20
  | 8 => l 9 >>> 44 ||| l 10 <<< 8
  | _ => (l 10).sshiftRight 56

theorem dwordV_eq (l : Nat → BitVec 64) : ∀ i, i < 10 → dwordV l 11 i = WV9 l i := by
  intro i hi
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- Ten words as a number. -/
def val10 (w : Nat → Nat) : Nat :=
  w 0 + 2 ^ 64 * (w 1 + 2 ^ 64 * (w 2 + 2 ^ 64 * (w 3 + 2 ^ 64 * (w 4 + 2 ^ 64 * (w 5 + 2 ^ 64 * (w 6 +
    2 ^ 64 * (w 7 + 2 ^ 64 * (w 8 + 2 ^ 64 * w 9))))))))

theorem val10_congr {v w : Nat → Nat} (h : ∀ i, i < 10 → v i = w i) : val10 v = val10 w := by
  delta val10
  rw [h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide), h 5 (by decide),
    h 6 (by decide), h 7 (by decide), h 8 (by decide), h 9 (by decide)]

/-- Ten 52-bit limbs and a signed top one as a number. -/
def lv11 (l : Nat → BitVec 64) : Int :=
  ((l 0).toNat : Int) + 2 ^ 52 * (((l 1).toNat : Int) + 2 ^ 52 * (((l 2).toNat : Int) + 2 ^ 52 *
    (((l 3).toNat : Int) + 2 ^ 52 * (((l 4).toNat : Int) + 2 ^ 52 * (((l 5).toNat : Int) + 2 ^ 52 *
    (((l 6).toNat : Int) + 2 ^ 52 * (((l 7).toNat : Int) + 2 ^ 52 * (((l 8).toNat : Int) + 2 ^ 52 *
    (((l 9).toNat : Int) + 2 ^ 52 * (l 10).toInt)))))))))

theorem WV9_val (l : Nat → BitVec 64) (hL : ∀ j, j < 10 → (l j).toNat < 2 ^ 52) :
    (val10 fun i => (WV9 l i).toNat : Int) % (2 ^ 64) ^ 10 = lv11 l % (2 ^ 64) ^ 10 := by
  have l0 := hL 0 (by decide); have l1 := hL 1 (by decide); have l2 := hL 2 (by decide)
  have l3 := hL 3 (by decide); have l4 := hL 4 (by decide); have l5 := hL 5 (by decide)
  have l6 := hL 6 (by decide); have l7 := hL 7 (by decide); have l8 := hL 8 (by decide)
  have l9 := hL 9 (by decide)
  have w0 : (WV9 l 0).toNat = (l 0).toNat + (l 1).toNat * 2 ^ 52 % 2 ^ 64 := by
    show (l 0 ||| l 1 <<< 52).toNat = _
    rw [or_disj' _ _ 52 l0 (by rw [shl_toNat]; exact ⟨(l 1).toNat % 2 ^ 12, by omega⟩), shl_toNat]; omega
  have w1 : (WV9 l 1).toNat = (l 1).toNat / 2 ^ 12 + (l 2).toNat * 2 ^ 40 % 2 ^ 64 := by
    show (l 1 >>> 12 ||| l 2 <<< 40).toNat = _
    rw [or_disj' _ _ 40 (by rw [shr_toNat]; omega) (by rw [shl_toNat]; exact ⟨(l 2).toNat % 2 ^ 24, by omega⟩),
      shl_toNat, shr_toNat]; omega
  have w2 : (WV9 l 2).toNat = (l 2).toNat / 2 ^ 24 + (l 3).toNat * 2 ^ 28 % 2 ^ 64 := by
    show (l 2 >>> 24 ||| l 3 <<< 28).toNat = _
    rw [or_disj' _ _ 28 (by rw [shr_toNat]; omega) (by rw [shl_toNat]; exact ⟨(l 3).toNat % 2 ^ 36, by omega⟩),
      shl_toNat, shr_toNat]; omega
  have w3 : (WV9 l 3).toNat = (l 3).toNat / 2 ^ 36 + (l 4).toNat * 2 ^ 16 % 2 ^ 64 := by
    show (l 3 >>> 36 ||| l 4 <<< 16).toNat = _
    rw [or_disj' _ _ 16 (by rw [shr_toNat]; omega) (by rw [shl_toNat]; exact ⟨(l 4).toNat % 2 ^ 48, by omega⟩),
      shl_toNat, shr_toNat]; omega
  have w4 : (WV9 l 4).toNat = (l 4).toNat / 2 ^ 48 + (l 5).toNat * 2 ^ 4 + (l 6).toNat * 2 ^ 56 % 2 ^ 64 := by
    show ((l 4 >>> 48 ||| l 5 <<< 4) ||| l 6 <<< 56).toNat = _
    have i : (l 4 >>> 48 ||| l 5 <<< 4).toNat = (l 4).toNat / 2 ^ 48 + (l 5).toNat * 2 ^ 4 := by
      rw [or_disj' _ _ 4 (by rw [shr_toNat]; omega) (by rw [shl_toNat]; exact ⟨(l 5).toNat % 2 ^ 60, by omega⟩),
        shl_toNat, shr_toNat]; omega
    rw [or_disj' _ _ 56 (by rw [i]; omega) (by rw [shl_toNat]; exact ⟨(l 6).toNat % 2 ^ 8, by omega⟩), i, shl_toNat]
    omega
  have w5 : (WV9 l 5).toNat = (l 6).toNat / 2 ^ 8 + (l 7).toNat * 2 ^ 44 % 2 ^ 64 := by
    show (l 6 >>> 8 ||| l 7 <<< 44).toNat = _
    rw [or_disj' _ _ 44 (by rw [shr_toNat]; omega) (by rw [shl_toNat]; exact ⟨(l 7).toNat % 2 ^ 20, by omega⟩),
      shl_toNat, shr_toNat]; omega
  have w6 : (WV9 l 6).toNat = (l 7).toNat / 2 ^ 20 + (l 8).toNat * 2 ^ 32 % 2 ^ 64 := by
    show (l 7 >>> 20 ||| l 8 <<< 32).toNat = _
    rw [or_disj' _ _ 32 (by rw [shr_toNat]; omega) (by rw [shl_toNat]; exact ⟨(l 8).toNat % 2 ^ 32, by omega⟩),
      shl_toNat, shr_toNat]; omega
  have w7 : (WV9 l 7).toNat = (l 8).toNat / 2 ^ 32 + (l 9).toNat * 2 ^ 20 % 2 ^ 64 := by
    show (l 8 >>> 32 ||| l 9 <<< 20).toNat = _
    rw [or_disj' _ _ 20 (by rw [shr_toNat]; omega) (by rw [shl_toNat]; exact ⟨(l 9).toNat % 2 ^ 44, by omega⟩),
      shl_toNat, shr_toNat]; omega
  have w8 : (WV9 l 8).toNat = (l 9).toNat / 2 ^ 44 + (l 10).toNat * 2 ^ 8 % 2 ^ 64 := by
    show (l 9 >>> 44 ||| l 10 <<< 8).toNat = _
    rw [or_disj' _ _ 8 (by rw [shr_toNat]; omega) (by rw [shl_toNat]; exact ⟨(l 10).toNat % 2 ^ 56, by omega⟩),
      shl_toNat, shr_toNat]; omega
  have w9 : ((WV9 l 9).toNat : Int) % 2 ^ 64 = (l 10).toInt / 2 ^ 56 % 2 ^ 64 := by
    show (((l 10).sshiftRight 56).toNat : Int) % 2 ^ 64 = _
    rw [sar_toNat]
  have i10 := BitVec.toInt_eq_toNat_cond (l 10)
  have := (l 10).isLt
  delta val10 lv11
  have := (WV9 l 9).isLt
  push_cast
  split at i10 <;> omega

/-! ## The words to `W + q m`, `0 mod 2^64` -/

theorem MV_eq : MV = 320 := rfl
theorem BIASC_eq : BIASC = 136 := rfl

theorem val10_wordsVal (m : Mem) (base : Addr) (o : Nat) :
    val10 (fun i => (mword m base (o + 8 * i)).toNat) = mval m base o 10 := by
  have h (k n r : Nat) (hr : r = mval m base (o + 8 * (k + 1)) n) :
      (mword m base (o + 8 * k)).toNat + 2 ^ 64 * r = mval m base (o + 8 * k) (n + 1) := by
    rw [hr]; rfl
  exact h 0 9 _ (h 1 8 _ (h 2 7 _ (h 3 6 _ (h 4 5 _ (h 5 4 _ (h 6 3 _ (h 7 2 _ (h 8 1 _ (h 9 0 0 rfl)))))))))

theorem fm32_eq (C : Cfg) : fm32 C = zeroWords C.n (oT C 0) ++ ([.mov32 .rcx (.imm 32)] : List Instr) ++ memRow C.n (oT C 0) C.mo ++
    ([.store (sc (oT C 0 + 8 * C.n)) .rsi] : List Instr) ++ chainW .add .adc (C.n + 1) (oW C 0) (oW C 0) (oT C 0) := by
  rw [fm32, show oT C C.n = oT C 0 + 8 * C.n by unfold oT fo; omega]

theorem fmR_eq (C : Cfg) : fmR C = ([.mov .r8 (.mem (sc (oW C 0))), .mov .rcx (.mem (sc C.minv)), .imul .rcx .r8] : List Instr) ++
    memRow C.n (oW C 0) C.mo ++
    ([.mov .r8 (.mem (sc (oW C 0 + 8 * C.n))), .alu .add .r8 (.reg .rsi), .store (sc (oW C 0 + 8 * C.n)) .r8] : List Instr) := by
  rw [fmR, show oW C C.n = oW C 0 + 8 * C.n by unfold oW fo; omega]

theorem fmW_eq (C : Cfg) : fmW C = (List.range (C.n + 1)).flatMap fun i =>
    Impl.Weierstrass.X86_64.Inv52.dword C i ++ ([.store (sc (oW C i)) .rax] : List Instr) := rfl

theorem div64 {W M w0 m0 minv : Nat} (hW : W % 2 ^ 64 = w0) (hM : M % 2 ^ 64 = m0)
    (hmi : minv * m0 % 2 ^ 64 = 2 ^ 64 - 1) : (W + minv * w0 % 2 ^ 64 * M) % 2 ^ 64 = 0 := by
  have eW := Nat.mod_add_div W (2 ^ 64)
  have eM := Nat.mod_add_div M (2 ^ 64)
  have eq := Nat.mod_add_div (minv * w0) (2 ^ 64)
  have ek := Nat.mod_add_div (minv * m0) (2 ^ 64)
  rw [hW] at eW
  rw [hM] at eM
  rw [hmi] at ek
  generalize W / 2 ^ 64 = A at eW
  generalize M / 2 ^ 64 = B at eM
  generalize minv * w0 / 2 ^ 64 = C at eq
  generalize minv * m0 / 2 ^ 64 = K at ek
  generalize minv * w0 % 2 ^ 64 = Q at eq ⊢
  have key : ((W + Q * M : Nat) : Int) = 2 ^ 64 * (A + Q * B + (w0 : Int) * (1 + K) - (C : Int) * m0) := by
    have eW' : (W : Int) = w0 + 2 ^ 64 * A := by exact_mod_cast eW.symm
    have eM' : (M : Int) = m0 + 2 ^ 64 * B := by exact_mod_cast eM.symm
    have eq' : (Q : Int) + 2 ^ 64 * C = (minv : Int) * w0 := by exact_mod_cast eq
    have ek' : ((2 ^ 64 - 1 : Nat) : Int) + 2 ^ 64 * K = (minv : Int) * m0 := by exact_mod_cast ek
    rw [show ((2 ^ 64 - 1 : Nat) : Int) = 2 ^ 64 - 1 by norm_num] at ek'
    push_cast
    linear_combination eW' + (Q : Int) * eM' + (m0 : Int) * eq' - (w0 : Int) * ek'
  omega

theorem finW_val {b : Prop} [Decidable b] {Dv : Int} {W1 W2 W3 M : Nat}
    (h1 : (W1 : Int) % (2 ^ 64) ^ 10 = Dv % (2 ^ 64) ^ 10)
    (h2 : (W2 : Int) % (2 ^ 64) ^ 10 = (if b then -(W1 : Int) else W1) % (2 ^ 64) ^ 10)
    (h3 : W3 % (2 ^ 64) ^ 10 = (W2 + 32 * M) % (2 ^ 64) ^ 10) :
    (W3 : Int) % (2 ^ 64) ^ 10 = ((if b then -Dv else Dv) + 32 * M) % (2 ^ 64) ^ 10 := by
  generalize hR : ((2 : Int) ^ 64) ^ 10 = R at h1 h2 ⊢
  have hR' : (((2 ^ 64) ^ 10 : Nat) : Int) = R := by rw [← hR]; push_cast
  generalize (2 ^ 64) ^ 10 = R' at h3 hR'
  subst hR'
  have h3' : Int.ModEq R' W3 (W2 + 32 * M) := by
    show (W3 : Int) % R' = ((W2 + 32 * M : Nat) : Int) % R'
    exact_mod_cast h3
  have h1' : Int.ModEq R' W1 Dv := h1
  have h2' : Int.ModEq R' W2 (if b then -(W1 : Int) else W1) := h2
  have e : Int.ModEq R' ((if b then -(W1 : Int) else W1) + 32 * M) ((if b then -Dv else Dv) + 32 * M) := by
    split
    · exact h1'.neg.add_right _
    · exact h1'.add_right _
  have := (h3'.trans (by push_cast; exact h2'.add_right _)).trans e
  exact this

/-- `fmW`, `fmN`, `fm32` and `fmR`: `W ≡ ±d + 32 m`, then `W + q m` with its low word zero. -/
theorem finW_ok (C : Cfg) (h9 : C.n = 9) (h11 : C.L = 11) {s : State} {base : Addr} {Z : Nat} (hs : Scr s base Z)
    (hZ : C.fb + FRAME ≤ Z) (hmo : C.mo + 72 ≤ Z) (amo : C.mo + 72 ≤ C.fb ∨ C.fb + FRAME ≤ C.mo)
    (hmi8 : C.minv + 8 ≤ Z) (ami : C.minv + 8 ≤ C.fb ∨ C.fb + FRAME ≤ C.minv)
    (hmi : (mword s.mem base C.minv).toNat * (mword s.mem base C.mo).toNat % 2 ^ 64 = 2 ^ 64 - 1)
    (hl : ∀ j, j < 10 → (dlv C s.mem base j).toNat < 2 ^ 52) :
    WP isa (.block (fmW C ++ (fmN C ++ (fm32 C ++ fmR C)))) s fun t =>
      KeepRegs [.r8, .rcx, .rsi, .rax, .rdx] s t ∧ VG.Proof.Mont.Outside base (oW C 0) 160 s.mem t.mem ∧
      ∃ W q : Nat, W < (2 ^ 64) ^ 10 ∧ q < 2 ^ 64 ∧
        (W : Int) % (2 ^ 64) ^ 10 = ((if (mword s.mem base (fo C STG)).toNat / 2 % 2 = 1 then
          -lv11 (dlv C s.mem base) else lv11 (dlv C s.mem base)) + 32 * mval s.mem base C.mo 9) % (2 ^ 64) ^ 10 ∧
        (W + q * mval s.mem base C.mo 9) % 2 ^ 64 = 0 ∧
        mval t.mem base (oW C 0) 10 % (2 ^ 64) ^ 10 = (W + q * mval s.mem base C.mo 9) % (2 ^ 64) ^ 10 := by
  have hn := hs.nowrap
  have e0 : oW C 0 = C.fb + 320 := by simp only [oW, fo, MV_eq]
  have eT : oT C 0 = C.fb + 400 := by simp only [oT, fo, MV_eq, h9]
  have eS : fo C STG = C.fb + 672 := by simp only [fo, STG_eq]
  have eI : ∀ i, oW C i = oW C 0 + 8 * i := fun i => by simp only [oW, fo]; omega
  simp only [FRAME_eq] at hZ amo ami
  have hj : ∀ j, j < C.L → fo C (STG + 32 * j + 16) + 8 ≤ Z := fun j hj => by
    simp only [fo, STG_eq]; omega
  rw [WP.block_append_iff, fmW_eq]
  refine WP.mono (fmW_ok C hj (C.n + 1) (by omega) (by omega) hs)
    fun s₁ ⟨v₁, k₁, O₁⟩ => ?_
  have hs₁ := hs.of_keepRegs k₁ (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (fmN_ok (k := C.n + 1) (by omega) hs₁ (w := oW C 0) (t := oT C 0) (f := fo C STG)
    (by omega) (by omega) (by omega) (by omega)) fun s₂ ⟨v₂, k₂, O₂⟩ => ?_
  have hs₂ := hs₁.of_keepRegs k₂ (by decide)
  rw [WP.block_append_iff, fm32_eq]
  refine WP.mono (fm32_ok (n := C.n) (by omega) hs₂ (w := oW C 0) (t := oT C 0) (mo := C.mo)
    (by omega) (by omega) (by omega) (by omega))
    fun s₃ ⟨v₃, k₃, O₃⟩ => ?_
  have hs₃ := hs₂.of_keepRegs k₃ (by decide)
  rw [fmR_eq]
  refine WP.mono (fmR_ok hs₃ (w := oW C 0) (mo := C.mo) (mi := C.minv) (by omega) (by omega)
    hmi8 (by omega)) fun t ⟨v₄, k₄, O₄⟩ => ?_
  -- memory outside `W` and `T`
  have O : VG.Proof.Mont.Outside base (oW C 0) 160 s.mem s₃.mem :=
    ((O₁.mono (Nat.le_refl _) (by omega_using [h9])).trans (O₂.mono (Nat.le_refl _) (by omega_using [h9]))).trans
      (O₃.mono (Nat.le_refl _) (by omega_using [h9]))
  have eM : mval s₃.mem base C.mo 9 = mval s.mem base C.mo 9 :=
    O.wordsVal (by omega_using [e0, amo]) (by omega_using [hmo, hn])
  have eMi : mword s₃.mem base C.minv = mword s.mem base C.minv :=
    O.word (by omega_using [e0, ami]) (by omega_using [hmi8, hn])
  have eM0 : mword s₃.mem base C.mo = mword s.mem base C.mo :=
    O.word (by omega_using [e0, amo]) (by omega_using [hmo, hn])
  have eF : mword s₁.mem base (fo C STG) = mword s.mem base (fo C STG) :=
    O₁.word (by omega_using [e0, eS, h9]) (by omega_using [eS, hZ, hn])
  rw [O₂.wordsVal (d := C.mo) (k := C.n) (by omega_using [e0, h9, amo]) (by omega_using [hmo, hn, h9]),
    O₁.wordsVal (d := C.mo) (k := C.n) (by omega_using [e0, h9, amo]) (by omega_using [hmo, hn, h9])] at v₃
  rw [eF] at v₂
  have hw : ∀ i, i < 10 → mword s₁.mem base (oW C 0 + 8 * i) = WV9 (dlv C s.mem base) i := fun i hi => by
    rw [← eI, v₁ i (by omega_using [h9, hi]), h11, dwordV_eq _ i hi]
  have hW1 : mval s₁.mem base (oW C 0) 10 = val10 fun i => (WV9 (dlv C s.mem base) i).toNat := by
    rw [← val10_wordsVal]
    exact val10_congr fun i hi => congrArg BitVec.toNat (hw i hi)
  have e10 : ∀ k : Nat, k = 9 → 64 * (k + 1) = 64 * 10 := fun k hk => by rw [hk]
  rw [e10 _ h9, h9, pow_mul] at v₂ v₃ v₄
  rw [eM, eMi] at v₄
  refine ⟨((((keepRegs_mono k₁ (by decide)).trans (keepRegs_mono k₂ (by decide))).trans k₃).trans k₄),
    O.trans (O₄.mono (Nat.le_refl _) (by omega_using [h9])), mval s₃.mem base (oW C 0) 10,
    (mword s.mem base C.minv * mword s₃.mem base (oW C 0)).toNat,
    (VG.Proof.Mont.wordsVal_lt _ _ _ _).trans_eq (Nat.pow_mul 2 64 10), BitVec.isLt _, ?_, ?_, ?_⟩
  · have h1 := WV9_val _ hl
    rw [← hW1] at h1
    exact finW_val h1 v₂ v₃
  · rw [BitVec.toNat_mul]
    exact div64 (by rw [VG.Proof.Mont.wordsVal]; omega_using [BitVec.isLt (mword s₃.mem base (oW C 0))])
      (by rw [VG.Proof.Mont.wordsVal]; omega_using [BitVec.isLt (mword s.mem base C.mo)]) hmi
  · exact v₄

/-! ## `W / 2^64 mod m` to `out`, the registers restored -/

theorem fmE_eq (C : Cfg) : fmE C = ([.alu32 .xor .r9 (.reg .r9)] : List Instr) ++ csubW (fmMod C) C.out ++
    ([.mov .rbx (.mem (sc (fo C SAV))), .mov .r12 (.mem (sc (fo C SAV + 8))), .mov .r13 (.mem (sc (fo C SAV + 16))),
      .mov .r15 (.mem (sc (fo C SAV + 24))), .mov32 .rax (.imm 0), .kmovwK .k1 .rax, .kmovwK .k2 .rax,
      .vop .vzeroupper] : List Instr) := by
  rw [fmE, show fo C (SAV + 8) = fo C SAV + 8 from rfl, show fo C (SAV + 16) = fo C SAV + 16 from rfl,
    show fo C (SAV + 24) = fo C SAV + 24 from rfl]

theorem xor9_ok (s : State) :
    WP isa (.block [.alu32 .xor .r9 (.reg .r9)]) s fun t => t.gpr .r9 = 0 ∧ KeepRegs [.r9] s t ∧ t.mem = s.mem := by
  irun [execAlu32, readSrc32, BitVec.xor_self, BitVec.setWidth_zero]
  refine ⟨rfl, ⟨fun r hr => ?_, rfl, rfl⟩⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  simp only [RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, hr, ite_false]

theorem finE_ok (C : Cfg) (h9 : C.n = 9) {s : State} {base : Addr} {Z : Nat} (hs : Scr s base Z)
    (hZ : C.fb + FRAME ≤ Z) (hmo : C.mo + 72 ≤ Z) (hout : C.out + 72 ≤ Z)
    (aout : C.out + 72 ≤ C.fb ∨ C.fb + FRAME ≤ C.out) (amout : C.out + 72 ≤ C.mo ∨ C.mo + 72 ≤ C.out)
    {M : Nat} (hM : mval s.mem base C.mo 9 = M) (hV : mval s.mem base (oW C 1) 9 < 2 * M) :
    WP isa (.block (fmE C)) s fun t =>
      mval t.mem base C.out 9 = mval s.mem base (oW C 1) 9 % M ∧
      t.gpr .rbx = mword s.mem base (fo C SAV) ∧ t.gpr .r12 = mword s.mem base (fo C SAV + 8) ∧
      t.gpr .r13 = mword s.mem base (fo C SAV + 16) ∧ t.gpr .r15 = mword s.mem base (fo C SAV + 24) ∧
      KeepRegs [.r9, .rax, .rdx, .r8, .rbx, .r12, .r13, .r15] s t ∧
      VG.Proof.Mont.Outside base C.out 72 s.mem t.mem := by
  have hn := hs.nowrap
  simp only [FRAME_eq] at hZ aout
  have e1 : oW C 1 = C.fb + 328 := by simp only [oW, fo, MV_eq]
  have eS : fo C SAV = C.fb + 1024 := by simp only [fo, SAV_eq]
  rw [fmE_eq, List.append_assoc, WP.block_append_iff]
  refine WP.mono (xor9_ok s) fun s₁ ⟨r₁, k₁, m₁⟩ => ?_
  have hs₁ := hs.of_keepRegs k₁ (by decide)
  rw [WP.block_append_iff]
  have fn : (fmMod C).n = 9 := h9
  have fm : (fmMod C).mo = C.mo := rfl
  have ft : (fmMod C).tmp = oW C 1 := rfl
  refine WP.mono (csubW_ok hs₁ (M := fmMod C) (o := C.out) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (m := M) (by rw [fn, fm, m₁]; exact hM)
    (by rw [ft, m₁, r₁, show (0 : BitVec 64).toNat = 0 from rfl, Nat.mul_zero, Nat.add_zero, fn]; exact hV))
    fun s₂ ⟨v₂, k₂, O₂⟩ => ?_
  have hs₂ := hs₁.of_keepRegs k₂ (by decide)
  rw [ft, m₁, r₁, show (0 : BitVec 64).toNat = 0 from rfl, Nat.mul_zero, Nat.add_zero, fn] at v₂
  rw [fn] at O₂
  refine WP.mono (fmRest_ok hs₂ (a := fo C SAV) (by omega)) fun t ⟨b1, b2, b3, b4, g, mt, rdt, wrt⟩ => ?_
  have ew : ∀ d, d + 8 ≤ C.fb + FRAME → C.fb ≤ d → mword s₂.mem base d = mword s.mem base d := fun d h1 h2 => by
    rw [O₂.word (by simp only [FRAME_eq] at h1; omega) (by simp only [FRAME_eq] at h1; omega), m₁]
  refine ⟨by rw [mt, v₂], by rw [b1, ew _ (by simp only [FRAME_eq]; omega) (by omega)],
    by rw [b2, ew _ (by simp only [FRAME_eq]; omega) (by omega)], by rw [b3, ew _ (by simp only [FRAME_eq]; omega) (by omega)],
    by rw [b4, ew _ (by simp only [FRAME_eq]; omega) (by omega)], ⟨fun r hr => ?_, ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [g r (by simp [hr.2.2.2.2.1, hr.2.2.2.2.2.1, hr.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2, hr.2.1]),
      k₂.gpr r (by simp [hr.2.1, hr.2.2.1, hr.2.2.2.1]), k₁.gpr r (by simp [hr.1])]
  · rw [rdt, k₂.rd, k₁.rd]
  · rw [wrt, k₂.wr, k₁.wr]
  · intro x hx; rw [mt, O₂ x hx, m₁]

end VG.Proof.Weierstrass.X86_64.Inv52
