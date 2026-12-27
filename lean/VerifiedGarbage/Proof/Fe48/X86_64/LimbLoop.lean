module

public import VerifiedGarbage.Proof.Framework.Block
public import VerifiedGarbage.TCB.X86_64.Isa
import VerifiedGarbage.Proof.Framework.X86_64.Reduce

-- separate module: the rule for loops over limbs, generic over their bodies, apart from the field framework that uses it

/-!
# Loops over limbs, as their passes written out

A loop over the eight limbs of field elements in the working space walks a pointer `r11` from `rdi` in steps of 32
bytes, counting down in `rcx`:

    lea r11, [rdi]; mov ecx, 8
    loop: body; add r11, 32; sub rcx, 1; jne loop

where the body's vector instructions address memory only through `r11`. Pass `j` does what the body does with
every such address rebased to `rdi`, 32 `j` bytes on (`rbI`): so the loop does what the eight rebased bodies do one
after the other (`unroll`, `limbLoop_ok`), but for `r11`, `rcx` and the flags. A checker of straight-line blocks then
checks the loop's work on `unroll`.
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64

open VG VG.X86_64

/-- `t` with the general registers `g` and the flags `c`, `z`, `sg`, `o`. -/
def withGpr (t : State) (g : Reg → BitVec 64) (c z sg o : Option Bool) : State :=
  { t with gpr := g, cf := c, zf := z, sf := sg, of := o }

/-- An operand through a register, rebased to `rdi`, `δ` bytes on. -/
def rbM (δ : Int) (m : MemOp) : MemOp := { m with base := .rdi, disp := m.disp + δ }

/-- A vector instruction that reads no general register but `b`, as its memory operand's base. -/
def safeI (b : Reg) : Instr → Bool
  | .evLoad _ m | .evStore m _ | .kAddSubBcst _ _ _ _ m | .evBroadcastLoad _ m => m.base == b && m.index == none
  | .kAddSub .. | .vpblendmq .. => true
  | .eop (.vmovq ..) => false
  | .eop _ => true
  | _ => false

/-- An instruction with its memory operand rebased. -/
def rbI (δ : Int) : Instr → Instr
  | .evLoad d m => .evLoad d (rbM δ m)
  | .evStore m r => .evStore (rbM δ m) r
  | .kAddSubBcst sub d k a m => .kAddSubBcst sub d k a (rbM δ m)
  | .evBroadcastLoad d m => .evBroadcastLoad d (rbM δ m)
  | i => i

/-- The eight passes of a body. -/
def unroll (body : List Instr) : List Instr :=
  (List.range 8).flatMap fun j => body.map (rbI ((32 * j : Nat) : Int))

/-- The passes from `j` on. -/
def unrollFrom (body : List Instr) (j : Nat) : List Instr :=
  (List.range' j (8 - j)).flatMap fun i => body.map (rbI ((32 * i : Nat) : Int))

/-- The loop. -/
def limbLoop (body : List Instr) : Prog isa :=
  .loop (.block (body ++ [.alu .add .r11 (.imm 32), .alu .sub .rcx (.imm 1)])) .ne

theorem ea_rb {b : Reg} {t : State} {g : Reg → BitVec 64} {c z sg o : Option Bool} {δ : Int} {m : MemOp} (hb : m.base = b)
    (hi : m.index = none) (h : g b = t.gpr .rdi + BitVec.ofInt 64 δ) :
    (withGpr t g c z sg o).ea m = t.ea (rbM δ m) := by
  simp only [State.ea, rbM, hi, hb, withGpr, h, BitVec.ofInt_add, BitVec.add_assoc, BitVec.add_comm (BitVec.ofInt 64 δ)]

theorem setVy_withGpr (t : State) (g : Reg → BitVec 64) (c z sg o : Option Bool) (d : VReg) (v : BitVec 256) :
    (withGpr t g c z sg o).setVy d v = withGpr (t.setVy d v) g c z sg o := by
  cases d <;> rfl

theorem eop_Sc {b : Reg} (t : State) (g : Reg → BitVec 64) (c z sg o : Option Bool) (op : EOp) (hs : safeI b (.eop op) = true) :
    op.exec (withGpr t g c z sg o) = withGpr (op.exec t) g c z sg o := by
  cases op <;> first | (simp only [EOp.exec]; exact setVy_withGpr _ _ _ _ _ _ _ _) | cases hs

theorem gpr_setVy' (t : State) (d : VReg) (v : BitVec 256) : (t.setVy d v).gpr = t.gpr ∧ (t.setVy d v).cf = t.cf ∧
    (t.setVy d v).zf = t.zf ∧ (t.setVy d v).sf = t.sf ∧ (t.setVy d v).of = t.of := by
  cases d <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- `t'` has `t`'s general registers and flags. -/
def Kp (t t' : State) : Prop := t'.gpr = t.gpr ∧ t'.cf = t.cf ∧ t'.zf = t.zf ∧ t'.sf = t.sf ∧ t'.of = t.of

theorem Kp.refl (t : State) : Kp t t := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem Kp.trans {t t₁ t₂ : State} (h : Kp t t₁) (h' : Kp t₁ t₂) : Kp t t₂ :=
  ⟨h'.1.trans h.1, h'.2.1.trans h.2.1, h'.2.2.1.trans h.2.2.1, h'.2.2.2.1.trans h.2.2.2.1, h'.2.2.2.2.trans h.2.2.2.2⟩

theorem Kp.sc {t t' : State} (h : Kp t t') : withGpr t' t.gpr t.cf t.zf t.sf t.of = t' := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  rw [← h1, ← h2, ← h3, ← h4, ← h5]; rfl

theorem kp_setVy (t : State) (d : VReg) (v : BitVec 256) : Kp t (t.setVy d v) := by
  obtain ⟨a, b, c, d, e⟩ := gpr_setVy' t d v
  exact ⟨a, b, c, d, e⟩

theorem setVz_withGpr (t : State) (g : Reg → BitVec 64) (c z sg o : Option Bool) (d : VReg) (a b e f : BitVec 128) :
    (withGpr t g c z sg o).setVz d a b e f = withGpr (t.setVz d a b e f) g c z sg o := by
  cases d <;> rfl

theorem kp_setVz (t : State) (d : VReg) (a b e f : BitVec 128) : Kp t (t.setVz d a b e f) := by
  cases d <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- A safe instruction, on `t` but for its general registers and flags, does what its rebased form does on `t`. -/
theorem exec_rb {b : Reg} {i : Instr} (hs : safeI b i = true) {δ : Int} {t t' : State} {g : Reg → BitVec 64} {c z sg o : Option Bool}
    (h : g b = t.gpr .rdi + BitVec.ofInt 64 δ) (e : exec (rbI δ i) t = some t') :
    exec i (withGpr t g c z sg o) = some (withGpr t' g c z sg o) ∧ Kp t t' := by
  cases i with
  | evLoad d m =>
    simp only [safeI, Bool.and_eq_true, beq_iff_eq] at hs
    simp only [rbI, reduceExec] at e
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.1 e
    refine ⟨?_, kp_setVy _ _ _⟩
    simp only [reduceExec, ea_rb hs.1 hs.2 h]
    rw [show (withGpr t g c z sg o).load256 (t.ea (rbM δ m)) = t.load256 (t.ea (rbM δ m)) from rfl, hv, Option.map_some, setVy_withGpr]
  | evStore m r =>
    simp only [safeI, Bool.and_eq_true, beq_iff_eq] at hs
    simp only [rbI, reduceExec, State.store256] at e
    split at e
    · rename_i hin
      cases e
      refine ⟨?_, Kp.refl _⟩
      simp only [reduceExec, ea_rb hs.1 hs.2 h, State.store256, show InRegions (withGpr t g c z sg o).wr (t.ea (rbM δ m)) 32 from hin, ↓reduceIte]
      rfl
    · cases e
  | kAddSub sub d k a b =>
    simp only [rbI] at e
    cases k
    · cases e
    all_goals
      simp only [reduceExec, Option.some.injEq] at e
      subst e
      exact ⟨congrArg some (setVy_withGpr _ _ _ _ _ _ _ _), kp_setVy _ _ _⟩
  | kAddSubBcst sub d k a m =>
    simp only [safeI, Bool.and_eq_true, beq_iff_eq] at hs
    simp only [rbI] at e
    cases k
    · cases e
    all_goals
      simp only [reduceExec] at e
      obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.1 e
      refine ⟨?_, kp_setVy _ _ _⟩
      simp only [reduceExec, ea_rb hs.1 hs.2 h]
      rw [show (withGpr t g c z sg o).load64 (t.ea (rbM δ m)) = t.load64 (t.ea (rbM δ m)) from rfl, hv, Option.map_some, setVy_withGpr]
      rfl
  | evBroadcastLoad d m =>
    simp only [safeI, Bool.and_eq_true, beq_iff_eq] at hs
    simp only [rbI, reduceExec] at e
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.1 e
    refine ⟨?_, kp_setVy _ _ _⟩
    simp only [reduceExec, ea_rb hs.1 hs.2 h]
    rw [show (withGpr t g c z sg o).load64 (t.ea (rbM δ m)) = t.load64 (t.ea (rbM δ m)) from rfl, hv, Option.map_some,
      setVy_withGpr]
  | vpblendmq d k a b =>
    simp only [rbI] at e
    cases k
    · cases e
    all_goals
      simp only [reduceExec, Option.some.injEq] at e
      subst e
      exact ⟨congrArg some (setVz_withGpr _ _ _ _ _ _ _ _ _ _ _), kp_setVz _ _ _ _ _ _⟩
  | eop op =>
    simp only [rbI, reduceExec, Option.some.injEq] at e
    subst e
    refine ⟨congrArg some (eop_Sc _ _ _ _ _ _ op hs), ?_⟩
    cases op <;> first | (simp only [EOp.exec]; exact kp_setVy _ _ _) | cases hs
  | _ => cases hs

/-- A safe block, likewise. -/
theorem block_rb {b : Reg} {δ : Int} {g : Reg → BitVec 64} {c z sg o : Option Bool} :
    ∀ (is : List Instr), is.all (safeI b) = true → ∀ {t : State} {Q : State → Prop}, g b = t.gpr .rdi + BitVec.ofInt 64 δ →
      WP isa (.block (is.map (rbI δ))) t Q →
      WP isa (.block is) (withGpr t g c z sg o) fun u => ∃ t', Q t' ∧ Kp t t' ∧ u = withGpr t' g c z sg o
  | [], _, t, _, _, hw => WP.block_nil ⟨t, WP.block_nil_iff.1 hw, Kp.refl _, rfl⟩
  | i :: is, hs, t, Q, h, hw => by
    simp only [List.all_cons, Bool.and_eq_true] at hs
    obtain ⟨t₁, e, hw⟩ := WP.block_cons_iff.1 hw
    obtain ⟨e', hg⟩ := exec_rb hs.1 h e
    refine WP.block_cons_iff.2 ⟨_, e', WP.mono (block_rb is hs.2 (by rw [hg.1]; exact h) hw) fun u ⟨t', hq, hg', hu⟩ =>
      ⟨t', hq, hg.trans hg', hu⟩⟩

/-- A safe block whose base register is `rdi` plus `δ` does what its rebased form does, and keeps the general registers and
flags. -/
theorem block_rb_kp {b : Reg} {δ : Int} {is : List Instr} (hs : is.all (safeI b) = true) {u : State} {Q : State → Prop}
    (h : u.gpr b = u.gpr .rdi + BitVec.ofInt 64 δ) (hw : WP isa (.block (is.map (rbI δ))) u Q) :
    WP isa (.block is) u fun v => Q v ∧ Kp u v :=
  WP.mono (block_rb (c := u.cf) (z := u.zf) (sg := u.sf) (o := u.of) is hs h hw) fun _ ⟨_, hq, hk, hu⟩ => by
    rw [hu, hk.sc]; exact ⟨hq, hk⟩

/-- A safe block whose base register is `rdi` plus `δ` does what its rebased form does. -/
theorem block_rb_self {b : Reg} {δ : Int} {is : List Instr} (hs : is.all (safeI b) = true) {u : State} {Q : State → Prop}
    (h : u.gpr b = u.gpr .rdi + BitVec.ofInt 64 δ) (hw : WP isa (.block (is.map (rbI δ))) u Q) : WP isa (.block is) u Q :=
  WP.mono (block_rb (c := u.cf) (z := u.zf) (sg := u.sf) (o := u.of) is hs h hw) fun _ ⟨_, hq, hk, hu⟩ => by
    rw [hu, hk.sc]; exact hq

theorem unrollFrom_succ (body : List Instr) {j : Nat} (hj : j < 8) :
    unrollFrom body j = body.map (rbI ((32 * j : Nat) : Int)) ++ unrollFrom body (j + 1) := by
  unfold unrollFrom
  rw [show 8 - j = (8 - (j + 1)) + 1 by omega, List.range'_succ, List.flatMap_cons]

theorem unrollFrom_eight (body : List Instr) : unrollFrom body 8 = [] := rfl

theorem unroll_eq (body : List Instr) : unroll body = unrollFrom body 0 := by
  unfold unroll unrollFrom
  rw [List.range_eq_range']

theorem imm32_32 : (32 : BitVec 32).signExtend 64 = BitVec.ofNat 64 32 := by decide
theorem imm32_1 : (1 : BitVec 32).signExtend 64 = BitVec.ofNat 64 1 := by decide
theorem ptr_step (a : BitVec 64) (j : Nat) : a + BitVec.ofNat 64 (32 * j) + BitVec.ofNat 64 32 = a + BitVec.ofNat 64 (32 * (j + 1)) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat, Nat.mul_succ]
theorem cnt_step : ∀ j < 8, BitVec.ofNat 64 (8 - j) - BitVec.ofNat 64 1 = BitVec.ofNat 64 (8 - (j + 1)) := by decide
theorem cnt_zero : ∀ j < 8, (BitVec.ofNat 64 (8 - j) - BitVec.ofNat 64 1 == 0#64) = decide (j + 1 = 8) := by decide

theorem gpr_arith {w : Nat} (s : State) (r : BitVec w) (c o : Bool) : (arithFlags s r c o).gpr = s.gpr := rfl
theorem gpr_withGpr (t : State) (g : Reg → BitVec 64) (c z sg o : Option Bool) : (withGpr t g c z sg o).gpr = g := rfl

/-- What a loop over limbs leaves, from `s`: the eight passes' state `t`, with `r11` past the last limb, `rcx` zero,
and other flags. -/
def LoopEnd (s t u : State) : Prop :=
  t.gpr = s.gpr ∧ ∃ g c z sg o, u = withGpr t g c z sg o ∧ g .r11 = s.gpr .rdi + BitVec.ofNat 64 256 ∧ g .rcx = 0 ∧
    ∀ r, r ≠ .r11 → r ≠ .rcx → g r = s.gpr r

/-- The loop does what its eight passes written out do, but for `r11`, `rcx` and the flags. -/
theorem limbLoop_ok {body : List Instr} (hs : body.all (safeI .r11) = true) {s : State} (h11 : s.gpr .r11 = s.gpr .rdi)
    (hcx : s.gpr .rcx = BitVec.ofNat 64 8) {Q : State → Prop} (hU : WP isa (.block (unroll body)) s Q) :
    WP isa (limbLoop body) s fun u => ∃ t, Q t ∧ LoopEnd s t u := by
  let Inv (m : Nat) (u : State) : Prop := ∃ j, m = 8 - j ∧ j < 8 ∧ ∃ t g c z sg o, u = withGpr t g c z sg o ∧ t.gpr = s.gpr ∧
    g .r11 = s.gpr .rdi + BitVec.ofNat 64 (32 * j) ∧ g .rcx = BitVec.ofNat 64 (8 - j) ∧
    (∀ r, r ≠ .r11 → r ≠ .rcx → g r = s.gpr r) ∧ WP isa (.block (unrollFrom body j)) t Q
  refine WP.loop (M := isa) Inv ?_ 8 s ⟨0, rfl, by decide, s, s.gpr, s.cf, s.zf, s.sf, s.of, rfl, rfl,
    by rw [h11]; exact (BitVec.add_zero _).symm, hcx, fun _ _ _ => rfl, by rw [← unroll_eq]; exact hU⟩
  rintro m u ⟨j, rfl, hj, t, g, c, z, sg, o, rfl, hgt, g11, gcx, gr, hw⟩
  rw [unrollFrom_succ body hj, WP.block_append_iff] at hw
  rw [WP.block_append_iff]
  have h' : g .r11 = t.gpr .rdi + BitVec.ofInt 64 ((32 * j : Nat) : Int) := by rw [g11, hgt, BitVec.ofInt_natCast]
  refine WP.mono (block_rb body hs h' hw) fun u ⟨t', hq, hg', hu⟩ => ?_
  subst hu
  refine WP.block_cons_iff.2 ⟨_, rfl, WP.block_cons_iff.2 ⟨_, rfl, WP.block_nil ?_⟩⟩
  by_cases e : j + 1 = 8
  · refine .inl ⟨?_, t', ?_, ?_⟩
    · show Option.map (!·) (some (g .rcx - (1 : BitVec 32).signExtend 64 == 0#64)) = some false
      rw [gcx, imm32_1, cnt_zero j hj, e]; rfl
    · rw [e] at hq; exact (WP.block_nil_iff.1 (unrollFrom_eight body ▸ hq))
    · refine ⟨hg'.1.trans hgt, _, _, _, _, _, rfl, ?_, ?_, fun r h1 h2 => ?_⟩
      · simp only [gpr_arith, gpr_withGpr, State.setReg, show Reg.r11 ≠ Reg.rcx by decide, show Reg.rcx ≠ Reg.r11 by decide, ↓reduceIte, g11, gcx, imm32_32, imm32_1, ptr_step, cnt_step j hj]
        rw [e]
      · simp only [gpr_arith, gpr_withGpr, State.setReg, show Reg.rcx ≠ Reg.r11 by decide, ↓reduceIte, g11, gcx, imm32_32, imm32_1, ptr_step, cnt_step j hj]
        rw [e]; rfl
      · simp only [gpr_arith, gpr_withGpr, State.setReg, h1, h2, ↓reduceIte, gr r h1 h2]
  · refine .inr ⟨?_, 8 - (j + 1), by omega, j + 1, rfl, by omega, t', _, _, _, _, _, rfl, hg'.1.trans hgt, ?_, ?_,
      fun r h1 h2 => ?_, hq⟩
    · show Option.map (!·) (some (g .rcx - (1 : BitVec 32).signExtend 64 == 0#64)) = some true
      rw [gcx, imm32_1, cnt_zero j hj]; simp [e]
    · simp only [gpr_arith, gpr_withGpr, State.setReg, show Reg.r11 ≠ Reg.rcx by decide, show Reg.rcx ≠ Reg.r11 by decide, ↓reduceIte, g11, gcx, imm32_32, imm32_1, ptr_step, cnt_step j hj]
    · simp only [gpr_arith, gpr_withGpr, State.setReg, show Reg.rcx ≠ Reg.r11 by decide, ↓reduceIte, g11, gcx, imm32_32, imm32_1, ptr_step, cnt_step j hj]
    · simp only [gpr_arith, gpr_withGpr, State.setReg, h1, h2, ↓reduceIte, gr r h1 h2]

end VG.Proof.Fe48.X86_64
