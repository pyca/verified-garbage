module

public import VerifiedGarbage.Proof.X448.X86_64.Inv
import VerifiedGarbage.Proof.Framework.X86_64.Spill
public import VerifiedGarbage.Proof.Framework.X86_64.CallInline
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.X86_64.Reduce
import VerifiedGarbage.Proof.X448.X86_64.Chain

/-!
# X448 on x86-64: the steps of a power, as a function

`sqnMulFn` (`vg_gf448_r64_sqn_mul`) keeps slot 21 in the slot at `rdx`, copies the
slot at `rax` to slot 20, and replaces slot 21 by its `2^rbx`-th power times that
(`sqnMulFn_ok`, `opStep`). It writes the slots 14–21, the product's words and 16 bytes
between, where `r12` and `r13` are saved, and changes only `rbx` and the registers
`clob` but those two. A chain of its calls, inlined, composes these steps
(`powSteps_ok`, `stepsEnv`), and `powCall` starts it from a slot and keeps words
across it (`powCall_ok`).
-/

@[expose] public section

namespace VG.Proof.X448.X86_64

open VG VG.X86_64 VG.Impl.X448.X86_64 VG.Proof.X448

/-! ## The function -/

theorem powSaved_lt : ∀ rd ∈ powSaved, 1472 ≤ rd.2 ∧ rd.2 + 8 ≤ 1520 := by decide

/-- The slots after a step: slot `o` keeps the running power, slot 20 the multiplier (slot `b`
then), and slot 21 becomes its `2^n`-th power times that. -/
def opStep (n : Nat) (b o : Index) (e : Env) : Env :=
  let m := Fun.update e o (e 21) b
  Fun.update (Fun.update (Fun.update e o (e 21)) 20 m) 21 (sqn (e 21) n * m)

/-- What the function keeps: `WKeep`, and `r12` and `r13`. -/
structure SKeep (base : Addr) (s s' : State) : Prop where
  keep : WKeep base s s'
  r12 : s'.gpr .r12 = s.gpr .r12
  r13 : s'.gpr .r13 = s.gpr .r13

theorem SKeep.trans {base : Addr} {s₁ s₂ s₃ : State} (h₁ : SKeep base s₁ s₂) (h₂ : SKeep base s₂ s₃) :
    SKeep base s₁ s₃ :=
  ⟨⟨fun r hr hb => (h₂.keep.gpr r hr hb).trans (h₁.keep.gpr r hr hb), h₂.keep.rd.trans h₁.keep.rd,
    h₂.keep.wr.trans h₁.keep.wr, h₁.keep.mem.trans h₂.keep.mem⟩, h₂.r12.trans h₁.r12, h₂.r13.trans h₁.r13⟩

theorem SKeep.refl (base : Addr) (s : State) : SKeep base s s :=
  ⟨⟨fun _ _ _ => rfl, rfl, rfl, Outside.refl _ _ _ _⟩, rfl, rfl⟩

theorem ea_ix {s : State} {x : Reg} {b : Nat} (hx : s.gpr x = BitVec.ofNat 64 b) (d : Nat) :
    s.ea (ix x d) = off (s.gpr .rdi) (b + d) := by
  simp only [State.ea, ix, BitVec.ofInt_natCast, hx]
  rw [BitVec.mul_one, BitVec.add_assoc, ← BitVec.ofNat_add]

theorem loadsX_ok {s : State} {base : Addr} (hs : Scr s base) {x : Reg} {b : Nat}
    (hx : s.gpr x = BitVec.ofNat 64 b) :
    ∀ (o : Nat) (rs : List Reg), rs.Nodup → .rdi ∉ rs → x ∉ rs → b + o + 8 * rs.length ≤ 8192 →
      WP isa (.block (loadsX x o rs)) s fun s' =>
        rv s' rs = mv s.mem base (b + o) rs.length ∧ Keeps rs s s'
  | _, [], _, _, _, _ => WP.block_nil ⟨rfl, Keeps.refl _ _⟩
  | o, r :: rs, hnd, hr, hxr, ho => by
    have hrs : r ∉ rs := (List.nodup_cons.mp hnd).1
    have hrd : r ≠ .rdi := fun e => hr (e ▸ List.mem_cons_self)
    have hxd : x ≠ r := fun e => hxr (e ▸ List.mem_cons_self)
    have hl : (r :: rs).length = rs.length + 1 := rfl
    rw [loadsX, WP.block_cons_iff]
    have hrs0 : readSrc s (.mem (ix x o)) = some (word s.mem base (b + o)) := by
      have hc := hs.read (d := b + o) (n := 8) (by omega_using [ho, hl])
      simp only [readSrc, ea_ix hx, hs.rdi, State.load64, hc, ite_true]
    refine ⟨s.setReg r (word s.mem base (b + o)), by
      simp only [reduceExec, hrs0, Option.map_some], ?_⟩
    have hs1 : Scr (s.setReg r (word s.mem base (b + o))) base :=
      ⟨by rw [RegUpd.gpr_setReg_of_ne _ _ (Ne.symm hrd)]; exact hs.rdi, hs.wr, hs.nowrap⟩
    refine WP.mono (loadsX_ok hs1 (x := x) (b := b)
      (by rw [RegUpd.gpr_setReg_of_ne _ _ hxd]; exact hx) (o + 8) rs (List.nodup_cons.mp hnd).2
      (fun h => hr (List.mem_cons_of_mem _ h)) (fun h => hxr (List.mem_cons_of_mem _ h))
      (by omega_using [ho, hl])) fun s' ⟨hv, hk⟩ => ?_
    have g : s'.gpr r = word s.mem base (b + o) := by
      rw [hk.1 r hrs]; exact RegUpd.gpr_setReg_self _ _ _
    refine ⟨?_, ?_⟩
    · rw [rv, g, hv, List.length_cons, mv]; rfl
    · refine ⟨fun r' hr' => ?_, hk.2.1, hk.2.2.1, hk.2.2.2⟩
      simp only [List.mem_cons, not_or] at hr'
      rw [hk.1 r' hr'.2, RegUpd.gpr_setReg_of_ne _ _ hr'.1]

theorem storesX_ok {s : State} {base : Addr} (hs : Scr s base) {x : Reg} {b : Nat}
    (hx : s.gpr x = BitVec.ofNat 64 b) :
    ∀ (o : Nat) (rs : List Reg), b + o + 8 * rs.length ≤ 8192 →
      WP isa (.block (storesX x o rs)) s fun s' =>
        mv s'.mem base (b + o) rs.length = rv s rs ∧ Outside base (b + o) (8 * rs.length) s.mem s'.mem ∧
        (∀ r, s'.gpr r = s.gpr r) ∧ s'.rd = s.rd ∧ s'.wr = s.wr
  | _, [], _ => WP.block_nil ⟨rfl, Outside.refl _ _ _ _, fun _ => rfl, rfl, rfl⟩
  | o, r :: rs, ho => by
    rw [storesX, WP.block_cons_iff]
    have hl : (r :: rs).length = rs.length + 1 := rfl
    let s1 : State := { s with mem := s.mem.writeW (off base (b + o)) (s.gpr r) }
    refine ⟨s1, by
      have hw := hs.write (d := b + o) (n := 8) (by omega_using [ho, hl])
      simp only [exec, ea_ix hx, hs.rdi, State.store64, hw, ite_true]; rfl, ?_⟩
    have hs1 : Scr s1 base := ⟨hs.rdi, hs.wr, hs.nowrap⟩
    refine WP.mono (storesX_ok hs1 (x := x) (b := b) hx (o + 8) rs (by omega_using [ho, hl]))
      fun s' ⟨hv, ho', hg, hrd, hwr⟩ => ?_
    have o1 : Outside base (b + o) 8 s.mem s1.mem := writeW_outside _ _ _ (by omega_using [ho, hl])
    refine ⟨?_, ?_, fun r' => hg r', hrd, hwr⟩
    · rw [List.length_cons, mv, show b + o + 8 = b + (o + 8) by omega_using [], hv, rv,
        ho'.word (by omega_using []) (by omega_using [ho, hl])]
      simp only [s1, word_writeW_self]
      rw [rv_congr (s := s) (s' := s1) fun _ _ => rfl]
    · exact (o1.mono (by omega_using []) (by omega_using [hl])).trans (ho'.mono (by omega_using []) (by omega_using [hl]))

theorem F_mv (m : Mem) (base : Addr) (o : Nat) : F m base o = toFe (mv m base o 7) := rfl

theorem islot_outside {base : Addr} {o : Index} (ho : ISlot o) {m m' : Mem}
    (h : Outside base (slot o.val) 56 m m') : Outside base 960 688 m m' :=
  h.mono (by simp only [slot]; omega_using [ho]) (by have := o.isLt; simp only [slot]; omega_using [this])

/-- `vg_gf448_r64_sqn_mul`. -/
theorem sqnMulFn_ok {fld : Field} (hf : FieldOk fld) (hx : SqrKeepsX fld) {s : State} {base : Addr} (hs : Scr s base)
    {n : Nat} (hn : 1 ≤ n) (hn' : n < 2 ^ 32) (b o : Index) (ho : ISlot o)
    (hc : s.gpr .rbx = BitVec.ofNat 64 n) (ha : s.gpr .rax = BitVec.ofNat 64 (slot b.val))
    (hd : s.gpr .rdx = BitVec.ofNat 64 (slot o.val)) :
    WP isa (sqnMulFn fld) s fun s' =>
      SKeep base s s' ∧ E s'.mem base = opStep n b o (E s.mem base) := by
  have hob := slot_lt o
  have hbb := slot_lt b
  simp only [ACC] at hob hbb
  refine WP.seq ?_
  rw [WP.block_append_iff]
  refine WP.mono (loads_ok hs T7 copyRegs (by decide) (by decide) (by decide)) fun s₁ ⟨_, v₁, k₁⟩ => ?_
  have hs₁ := hs.of_keeps k₁ (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (storesX_ok hs₁ (x := .rdx) (b := slot o.val) ((k₁.1 _ (by decide)).trans hd) 0 copyRegs
    (by simp only [copyRegs, List.length_cons, List.length_nil]; omega_using [hob])) fun s₂ ⟨v₂, o₂, g₂, rd₂, wr₂⟩ => ?_
  have hs₂ : Scr s₂ base := ⟨(g₂ _).trans hs₁.rdi, wr₂ ▸ hs₁.wr, hs.nowrap⟩
  rw [WP.block_append_iff]
  refine WP.mono (loadsX_ok hs₂ (x := .rax) (b := slot b.val)
    ((g₂ _).trans ((k₁.1 _ (by decide)).trans ha)) 0 copyRegs (by decide) (by decide) (by decide)
    (by simp only [copyRegs, List.length_cons, List.length_nil]; omega_using [hbb])) fun s₃ ⟨v₃, k₃⟩ => ?_
  have hs₃ := hs₂.of_keeps k₃ (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (stores_ok hs₃ T6 copyRegs (by decide)) fun s₄ ⟨v₄, o₄, g₄, rd₄, wr₄⟩ => ?_
  have hs₄ : Scr s₄ base := ⟨(g₄ _).trans hs₃.rdi, wr₄ ▸ hs₃.wr, hs.nowrap⟩
  rw [Nat.add_zero] at v₂ o₂ v₃
  change mv s₂.mem base (slot o.val) 7 = rv s₁ copyRegs at v₂
  change rv s₃ copyRegs = mv s₂.mem base (slot b.val) 7 at v₃
  change mv s₄.mem base (slot (20 : Index).val) 7 = rv s₃ copyRegs at v₄
  change rv s₁ copyRegs = mv s.mem base (slot (21 : Index).val) 7 at v₁
  change Outside base (slot o.val) 56 s₁.mem s₂.mem at o₂
  change Outside base (slot (20 : Index).val) 56 s₃.mem s₄.mem at o₄
  have e₂ : E s₂.mem base = Fun.update (E s.mem base) o (E s.mem base 21) := by
    rw [E_update (o := o) (o₂.left _ _), F_mv, v₂, v₁, k₁.2.1]; rfl
  have e₄ : E s₄.mem base = Fun.update (E s₂.mem base) 20 (E s₂.mem base b) := by
    rw [E_update (o := 20) (o₄.left _ _), F_mv, v₄, v₃, k₃.2.1]; rfl
  rw [WP.block_append_iff]
  refine WP.mono (Spill.save_ok .rdi powSaved s₄ fun p hp => ?_) fun s₅ ⟨g₅, rd₅, wr₅, m₅⟩ => ?_
  · have := powSaved_lt p hp
    rw [hs₄.rdi]; exact ⟨_, hs₄.wr, contains_sc (by omega_using [this])⟩
  rw [hs₄.rdi] at m₅
  have hs₅ : Scr s₅ base := ⟨by rw [g₅]; exact hs₄.rdi, by rw [wr₅]; exact hs₄.wr, hs.nowrap⟩
  have o₅ : Outside base 1472 48 s₄.mem s₅.mem := by
    rw [m₅]
    intro x hx
    refine Spill.saveMem_frame (r := ⟨base + BitVec.ofNat 64 1472, 48⟩) _ _ _ _
      (fun p hp => Offset.contains base (powSaved_lt p hp).1 (by have := powSaved_lt p hp; omega_using [this])
        (by decide)) x fun r hr hx' => ?_
    rw [List.mem_singleton.mp hr] at hx'
    simp only [Region.Contains] at hx'
    have := (Offset.lt_iff x base (d := 1472) (n := 48) (by decide)).mp (by omega_using [hx'])
    simp only [ofs] at hx
    omega_using [hx, this]
  have sv₅ : Spill.Saved s₅.mem base s₄.gpr powSaved := by
    rw [m₅]; exact Spill.saveMem_saved _ _ _ _ (by decide)
  have e₅ : E s₅.mem base = E s₄.mem base := by
    funext i
    have := i.isLt
    exact E_outside o₅ i (Or.inl (by simp only [slot]; omega_using []))
  have c₅ : s₅.gpr .rbx = BitVec.ofNat 64 n := by
    rw [g₅, g₄, k₃.1 _ (by decide), g₂, k₁.1 _ (by decide), hc]
  refine WP.mono (show WP isa (.block [.xop (.movq .xmm6 .rbx)]) s₅
      (· = s₅.setXmm .xmm6 ((0 : BitVec 64) ++ s₅.gpr .rbx)) from WP.of_runBlock ⟨_, rfl, rfl⟩)
    fun s₅' h₅' => ?_
  subst h₅'
  refine WP.seq (WP.mono (sqLoop_ok hf hs₅ 21 (by decide) hx (E s₅.mem base 21) n hn' n _ hn (Nat.le_refl _)
    ⟨fun _ _ _ => rfl, rfl, rfl, Outside2.refl _ _ _ _ _ _⟩
    (by rw [RegUpd.xmm_setXmm_self, BitVec.extractLsb'_append_eq_right, c₅]) ?_)
    fun s₆ ⟨k₆, e₆⟩ => ?_)
  · rw [Nat.sub_self]
    funext j
    by_cases hj : j = 21
    · subst j; simp only [Fun.update_self]; rfl
    · rw [Fun.update_of_ne hj]; rfl
  replace k₆ : IKeep base s₅ s₆ := k₆
  have hs₆ := k₆.scr hs₅
  rw [WP.block_append_iff]
  refine WP.mono (mulI_ok hf hs₆ 21 21 20 (by decide)) fun s₇ ⟨k₇, e₇⟩ => ?_
  have k := k₆.trans k₇
  have hs₇ := k₇.scr hs₆
  have sv₇ : Spill.Saved s₇.mem base s₄.gpr powSaved := fun p hp => by
    have := powSaved_lt p hp
    exact (k.mem.word (d := p.2) (Or.inr (by omega_using [this])) (Or.inl (by simp only [ACC]; omega_using [this]))
      (by omega_using [this])).trans (sv₅ p hp)
  refine WP.mono (Spill.restore_ok .rdi powSaved s₄.gpr s₇ (by decide) (fun p hp => ?_)
    (by rw [hs₇.rdi]; exact sv₇)) fun s₈ ⟨h₈, h₈', m₈, rd₈, wr₈⟩ => ?_
  · have := powSaved_lt p hp
    rw [hs₇.rdi]; exact ⟨_, List.mem_append_right _ hs₇.wr, contains_sc (by omega_using [this])⟩
  have g04 : ∀ r, r ∉ copyRegs → s₄.gpr r = s.gpr r := fun r hr => by
    rw [g₄, k₃.1 r hr, g₂, k₁.1 r hr]
  refine ⟨⟨⟨fun r hr hb => ?_, ?_, ?_, ?_⟩, ?_, ?_⟩, ?_⟩
  · rw [h₈' r (fun h => hr (by revert h; cases r <;> decide)), k.gpr r hr hb, g₅,
      g04 r (fun h => hr (by revert h; cases r <;> decide))]
  · rw [rd₈, k.rd, rd₅, rd₄, k₃.2.2.1, rd₂, k₁.2.2.1]
  · rw [wr₈, k.wr, wr₅, wr₄, k₃.2.2.2, wr₂, k₁.2.2.2]
  · rw [m₈]
    have a₁ := islot_outside ho o₂
    have a₂ := islot_outside (o := 20) (by decide) o₄
    rw [k₁.2.1] at a₁
    rw [k₃.2.1] at a₂
    exact a₁.trans (a₂.trans ((o₅.mono (by decide) (by decide)).trans k.out))
  · rw [h₈ _ (by decide), g04 _ (by decide)]
  · rw [h₈ _ (by decide), g04 _ (by decide)]
  · have b20 : E s₄.mem base 21 = E s.mem base 21 := by
      rw [e₄, Fun.update_of_ne (by decide), e₂]
      by_cases h : (21 : Index) = o
      · subst h; rw [Fun.update_self]
      · rw [Fun.update_of_ne h]
    rw [m₈, e₇, e₆, e₅, opMul, Fun.update_self, Fun.update_of_ne (by decide), Fun.update_idem, b20, e₄,
      Fun.update_self, e₂]
    rfl

/-! ## Chains of steps -/

theorem powStep_set (s : State) (p : PowStep) (hn : p.n < 2 ^ 32) (hb : p.b < 22) (ho : p.o < 22) :
    WP isa (.block [.mov32 .rbx (.imm (BitVec.ofNat 32 p.n)), .mov32 .rax (.imm (BitVec.ofNat 32 (slot p.b))),
      .mov32 .rdx (.imm (BitVec.ofNat 32 (slot p.o)))]) s fun s' =>
      s'.gpr .rbx = BitVec.ofNat 64 p.n ∧ s'.gpr .rax = BitVec.ofNat 64 (slot p.b) ∧
      s'.gpr .rdx = BitVec.ofNat 64 (slot p.o) ∧
      (∀ r, r ≠ .rbx → r ≠ .rax → r ≠ .rdx → s'.gpr r = s.gpr r) ∧ s'.mem = s.mem ∧ s'.rd = s.rd ∧
      s'.wr = s.wr := by
  have ext : ∀ v : Nat, v < 2 ^ 32 → (BitVec.ofNat 32 v).setWidth 64 = BitVec.ofNat 64 v := fun v hv => by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt (by omega_using [hv])]
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, readSrc32, Option.map_some,
    State.setReg32, Option.some.injEq, exists_eq_left']
  refine ⟨?_, ?_, ?_, fun r h1 h2 h3 => ?_, rfl, rfl, rfl⟩
  · simp only [RegUpd.gpr_setReg, reduceCtorEq, ite_false, ite_true]
    exact ext _ hn
  · simp only [RegUpd.gpr_setReg, reduceCtorEq, ite_false, ite_true]
    exact ext _ (by simp only [slot]; omega_using [hb])
  · simp only [RegUpd.gpr_setReg, ite_true]
    exact ext _ (by simp only [slot]; omega_using [ho])
  · simp only [RegUpd.gpr_setReg, h1, h2, h3, ite_false]

/-- A step whose slots exist, and which writes one of the powers'. -/
def StepOk (p : PowStep) : Prop := 1 ≤ p.n ∧ p.n < 2 ^ 32 ∧ p.b < 22 ∧ 14 ≤ p.o ∧ p.o < 22

instance (p : PowStep) : Decidable (StepOk p) := inferInstanceAs (Decidable (_ ∧ _))

/-- Slot `i` (slot 0 if there is none). -/
def idx (i : Nat) : Index := if h : i < 22 then ⟨i, h⟩ else 0

theorem idx_val {i : Nat} (h : i < 22) : (idx i).val = i := by rw [idx, dite_eq_left h]

/-- The slots after the steps. -/
def stepsEnv : List PowStep → Env → Env
  | [], e => e
  | p :: ps, e => stepsEnv ps (opStep p.n (idx p.b) (idx p.o) e)

theorem stepsEnv_keep {i : Index} (hi : i.val < 14) :
    ∀ (ps : List PowStep), (∀ p ∈ ps, StepOk p) → ∀ e, stepsEnv ps e i = e i
  | [], _, _ => rfl
  | p :: ps, hp, e => by
    obtain ⟨-, -, -, h14, h22⟩ := hp p List.mem_cons_self
    have ho : i ≠ idx p.o := fun h => by rw [h, idx_val h22] at hi; omega_using [hi, h14]
    have h20 : i ≠ 20 := fun h => absurd hi (by rw [h]; decide)
    have h21 : i ≠ 21 := fun h => absurd hi (by rw [h]; decide)
    rw [stepsEnv, stepsEnv_keep hi ps fun q hq => hp q (List.mem_cons_of_mem _ hq)]
    simp only [opStep, Fun.update_of_ne ho, Fun.update_of_ne h20, Fun.update_of_ne h21]

theorem powSteps_inline (F : Field) (name : String) (p : PowStep) (ps : List PowStep) :
    (powSteps F name (p :: ps)).inline = .seq (.seq (.block [.mov32 .rbx (.imm (BitVec.ofNat 32 p.n)),
      .mov32 .rax (.imm (BitVec.ofNat 32 (slot p.b))), .mov32 .rdx (.imm (BitVec.ofNat 32 (slot p.o)))])
      (sqnMulFn F)) (powSteps F name ps).inline := rfl

theorem powSteps_ok {fld : Field} (hf : FieldOk fld) (hx : SqrKeepsX fld) (name : String) {base : Addr} :
    ∀ (ps : List PowStep) (s : State), Scr s base → (∀ p ∈ ps, StepOk p) →
      WP isa (powSteps fld name ps).inline s fun s' =>
        SKeep base s s' ∧ E s'.mem base = stepsEnv ps (E s.mem base)
  | [], s, _, _ => WP.block_nil ⟨SKeep.refl _ _, rfl⟩
  | p :: ps, s, hs, hp => by
    obtain ⟨h1, h2, h3, h4, h5⟩ := hp p List.mem_cons_self
    rw [powSteps_inline]
    refine WP.seq (WP.seq (WP.mono (powStep_set s p h2 h3 h5) fun s₁ ⟨b₁, a₁, d₁, g₁, m₁, rd₁, wr₁⟩ => ?_))
    have hs₁ : Scr s₁ base := ⟨(g₁ _ (by decide) (by decide) (by decide)).trans hs.rdi, wr₁ ▸ hs.wr, hs.nowrap⟩
    refine WP.mono (sqnMulFn_ok hf hx hs₁ h1 h2 (idx p.b) (idx p.o) (by rw [ISlot, idx_val h5]; exact h4) b₁
      (by rw [idx_val h3]; exact a₁) (by rw [idx_val h5]; exact d₁)) fun s₂ ⟨k₂, e₂⟩ => ?_
    have k₁₂ : SKeep base s s₂ := ⟨⟨fun r hr hb => by
        rw [k₂.keep.gpr r hr hb, g₁ r hb (fun h => hr (h ▸ by decide)) (fun h => hr (h ▸ by decide))],
      k₂.keep.rd.trans rd₁, k₂.keep.wr.trans wr₁, m₁ ▸ k₂.keep.mem⟩,
      by rw [k₂.r12, g₁ _ (by decide) (by decide) (by decide)],
      by rw [k₂.r13, g₁ _ (by decide) (by decide) (by decide)]⟩
    refine WP.mono (powSteps_ok hf hx name ps s₂ (k₁₂.keep.scr hs) fun q hq => hp q (List.mem_cons_of_mem _ hq))
      fun s₃ ⟨k₃, e₃⟩ => ⟨k₁₂.trans k₃, ?_⟩
    rw [e₃, e₂, m₁]
    rfl

/-! ## Keeping words across the calls -/

/-- Writing back the 8 bytes just read changes nothing. -/
theorem writeW_readW64 (m : Mem) (a : Addr) : m.writeW a (m.readW a 64) = m := by
  funext x
  by_cases h : (x - a).toNat < 8
  · simp only [Mem.writeW, Mem.write, Mem.readW, show (64 : Nat) / 8 = 8 from rfl, BitVec.setWidth_eq,
      h, ite_true]
    rw [Mem.extractLsb'_read m a h, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  · simp only [Mem.writeW, Mem.write, show (64 : Nat) / 8 = 8 from rfl, h, ite_false]

/-- Loads of the words at the offsets of `l` into its registers (distinct, and not `rdi`). -/
theorem loadsAt_ok {base : Addr} : ∀ (l : List (Reg × Nat)) (s : State), Scr s base →
    (∀ p ∈ l, p.1 ≠ .rdi ∧ p.2 + 8 ≤ 8192) → (l.map Prod.fst).Nodup →
    WP isa (.block (l.map fun (r, d) => .mov r (.mem (sc d)))) s fun s' =>
      s'.mem = s.mem ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧ (∀ r, r ∉ l.map Prod.fst → s'.gpr r = s.gpr r) ∧
      ∀ p ∈ l, s'.gpr p.1 = word s.mem base p.2
  | [], _, _, _, _ => WP.block_nil ⟨rfl, rfl, rfl, fun _ _ => rfl, fun _ h => by cases h⟩
  | (r, d) :: l, s, hs, hl, hnd => by
    obtain ⟨hr, hd⟩ := hl (r, d) List.mem_cons_self
    simp only [List.map_cons, List.nodup_cons] at hnd
    rw [List.map_cons, WP.block_cons_iff]
    refine ⟨s.setReg r (word s.mem base d), by
      simp only [reduceExec, readSrc_sc hs (d := d) hd, Option.map_some], ?_⟩
    have hs1 : Scr (s.setReg r (word s.mem base d)) base :=
      ⟨by rw [RegUpd.gpr_setReg_of_ne _ _ (Ne.symm hr)]; exact hs.rdi, hs.wr, hs.nowrap⟩
    refine WP.mono (loadsAt_ok l _ hs1 (fun p hp => hl p (List.mem_cons_of_mem _ hp)) hnd.2)
      fun s' ⟨m', rd', wr', g', v'⟩ => ⟨m', rd', wr', fun r' hr' => ?_, fun p hp => ?_⟩
    · simp only [List.map_cons, List.mem_cons, not_or] at hr'
      rw [g' r' hr'.2, RegUpd.gpr_setReg_of_ne _ _ hr'.1]
    · rcases List.mem_cons.mp hp with rfl | hp
      · rw [g' _ hnd.1]; exact RegUpd.gpr_setReg_self _ _ _
      · rw [v' p hp]; rfl

/-- Stores, at the offsets of `l`, of its registers, which hold the words there: nothing
changes. -/
theorem storesAt_ok {base : Addr} : ∀ (l : List (Reg × Nat)) (s : State), Scr s base →
    (∀ p ∈ l, p.2 + 8 ≤ 8192 ∧ s.gpr p.1 = word s.mem base p.2) →
    WP isa (.block (l.map fun (r, d) => .store (sc d) r)) s fun s' => s' = s
  | [], s, _, _ => WP.block_nil rfl
  | (r, d) :: l, s, hs, hl => by
    obtain ⟨hd, hv⟩ := hl (r, d) List.mem_cons_self
    rw [List.map_cons, WP.block_cons_iff]
    refine ⟨s, by
      have hw := hs.write (d := d) (n := 8) hd
      simp only [reduceExec, ea_sc, hs.rdi, State.store64, hw, ite_true, hv, word, writeW_readW64], ?_⟩
    exact storesAt_ok l s hs fun p hp => hl p (List.mem_cons_of_mem _ hp)

theorem keepRegs_zip_fst (keep : List Nat) : ∀ p ∈ keepRegs.zip keep, p.1 = .r12 ∨ p.1 = .r13 := by
  intro p hp
  have := List.of_mem_zip hp
  simpa [keepRegs] using this.1

/-- The slots after `powCall`. -/
def powEnv (z : Index) (ps : List PowStep) (e : Env) : Env := stepsEnv ps (Fun.update e 21 (e z))

theorem powCall_inline (F : Field) (name : String) (z : Nat) (ps : List PowStep) (keep : List Nat) :
    (powCall F name z ps keep).inline =
      .seq (.block (copyOut T7 (slot z) ++ (keepRegs.zip keep).map fun (r, d) => .mov r (.mem (sc d))))
        (.seq (powSteps F name ps).inline (.block ((keepRegs.zip keep).map fun (r, d) => .store (sc d) r))) := rfl

/-- A chain, keeping the words at `keep` (outside the bytes it writes). -/
theorem powCall_ok {fld : Field} (hf : FieldOk fld) (hx : SqrKeepsX fld) (name : String) (z : Index) (ps : List PowStep)
    (hps : ∀ p ∈ ps, StepOk p) (keep : List Nat) (hk : ∀ d ∈ keep, d + 8 ≤ 960 ∨ (1648 ≤ d ∧ d + 8 ≤ 8192))
    {s : State} {base : Addr} (hs : Scr s base) :
    WP isa (powCall fld name z.val ps keep).inline s fun s' =>
      WKeep base s s' ∧ E s'.mem base = powEnv z ps (E s.mem base) := by
  have hl : ∀ p ∈ keepRegs.zip keep, p.2 + 8 ≤ 960 ∨ (1648 ≤ p.2 ∧ p.2 + 8 ≤ 8192) :=
    fun p hp => hk p.2 (List.of_mem_zip hp).2
  have hnd : ((keepRegs.zip keep).map Prod.fst).Nodup := by
    rcases keep with _ | ⟨d, _ | ⟨e, _⟩⟩ <;> simp [keepRegs]
  have hz := slot_lt z
  simp only [ACC] at hz
  rw [powCall_inline]
  refine WP.seq ?_
  rw [WP.block_append_iff]
  refine WP.mono (copyOut_ok hs (o := T7) (a := slot z.val) (by decide) (by omega_using [hz]))
    fun s₀ ⟨v₀, o₀, g₀, rd₀, wr₀⟩ => ?_
  have hs₀ : Scr s₀ base := ⟨(g₀ _ (by decide)).trans hs.rdi, wr₀ ▸ hs.wr, hs.nowrap⟩
  change Outside base (slot (21 : Index).val) 56 s.mem s₀.mem at o₀
  have e₀ : E s₀.mem base = Fun.update (E s.mem base) 21 (E s.mem base z) := by
    rw [E_update (o := 21) (o₀.left _ _)]
    exact congrArg (Fun.update (E s.mem base) 21) (congrArg toFe v₀)
  refine WP.mono (loadsAt_ok _ s₀ hs₀ (fun p hp => ⟨by rcases keepRegs_zip_fst keep p hp with h | h <;>
      rw [h] <;> decide, by rcases hl p hp with h | h <;> omega_using [h]⟩) hnd)
    fun s₁ ⟨m₁, rd₁, wr₁, g₁, v₁⟩ => ?_
  have hs₁ : Scr s₁ base := ⟨(g₁ _ (by rcases keep with _ | ⟨d, _ | ⟨e, _⟩⟩ <;> simp [keepRegs])).trans hs₀.rdi,
    wr₁ ▸ hs₀.wr, hs₀.nowrap⟩
  refine WP.seq (WP.mono (powSteps_ok hf hx name ps s₁ hs₁ hps) fun s₂ ⟨k₂, e₂⟩ => ?_)
  have hs₂ := k₂.keep.scr hs₁
  refine WP.mono (storesAt_ok _ s₂ hs₂ fun p hp => ⟨by rcases hl p hp with h | h <;> omega_using [h], ?_⟩)
    fun s₃ e₃ => ?_
  · have h12 : s₂.gpr p.1 = s₁.gpr p.1 := by
      rcases keepRegs_zip_fst keep p hp with h | h <;> rw [h]
      · exact k₂.r12
      · exact k₂.r13
    rw [h12, v₁ p hp, k₂.keep.mem.word (by rcases hl p hp with h | h <;> omega_using [h])
      (by rcases hl p hp with h | h <;> omega_using [h]), m₁]
  · subst e₃
    refine ⟨⟨fun r hr hb => ?_, k₂.keep.rd.trans (rd₁.trans rd₀), k₂.keep.wr.trans (wr₁.trans wr₀), ?_⟩, ?_⟩
    · rw [k₂.keep.gpr r hr hb, g₁ r (fun h => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
        rcases keepRegs_zip_fst keep p hp with h | h <;> rw [h] at hr <;> exact absurd hr (by decide)),
        g₀ r (fun h => hr (by revert h; cases r <;> decide))]
    · exact (islot_outside (o := 21) (by decide) o₀).trans (m₁ ▸ k₂.keep.mem)
    · rw [e₂, m₁, e₀]
      rfl

theorem rootChain_stepOk (z : Index) : ∀ p ∈ rootChain z.val, StepOk p := by
  revert z; decide

theorem invChain_stepOk (z : Index) : ∀ p ∈ invChain z.val, StepOk p := by
  revert z; decide

end VG.Proof.X448.X86_64
