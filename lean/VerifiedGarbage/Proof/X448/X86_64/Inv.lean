module

public import VerifiedGarbage.Proof.X448.X86_64.Env
public import VerifiedGarbage.Proof.X448.Invert
public import VerifiedGarbage.Proof.Framework.X86_64.XmmKeep
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.PlainSimp

/-!
# X448 on x86-64: the field operations of the powers

The powers (`SqnMul.lean`) write only the temporaries `T0`–`T7` (slots 14–21),
the product's words and the bytes between (`[960, 1648)`) and, in their runs of
squarings, `rbx`, which the squarings write, and the counter in `xmm6` (`WKeep`). Here are their multiplications and runs
of squarings (`mulI_ok`, `sqLoop_ok`).
-/

@[expose] public section

namespace VG.Proof.X448.X86_64

open VG VG.X86_64 VG.Impl.X448.X86_64 VG.Proof.X448

/-- What the inversion keeps: the registers but `clob` and `rbx`, the regions,
and the memory outside the slots 14–21 (`[960, 1472)`) and the product's
words (`[1536, 1648)`). -/
structure IKeep (base : Addr) (s s' : State) : Prop where
  gpr : ∀ r, r ∉ clob → r ≠ .rbx → s'.gpr r = s.gpr r
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr
  mem : Outside2 base 960 512 ACC 112 s.mem s'.mem

/-- What code that also writes the bytes between slot 21 and the product's words
keeps: `IKeep`, with the memory outside `[960, 1648)`. -/
structure WKeep (base : Addr) (s s' : State) : Prop where
  gpr : ∀ r, r ∉ clob → r ≠ .rbx → s'.gpr r = s.gpr r
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr
  mem : Outside base 960 688 s.mem s'.mem

theorem WKeep.scr {base : Addr} {s s' : State} (h : WKeep base s s') (hs : Scr s base) :
    Scr s' base :=
  ⟨(h.gpr _ (by decide) (by decide)).trans hs.rdi, h.wr ▸ hs.wr, hs.nowrap⟩

/-- The memory outside `[960, 1648)`. -/
theorem IKeep.out {base : Addr} {s s' : State} (h : IKeep base s s') : Outside base 960 688 s.mem s'.mem :=
  fun p hp => h.mem p (by omega_using [hp]) (by simp only [ACC]; omega_using [hp])

theorem IKeep.trans {base : Addr} {s₁ s₂ s₃ : State} (h₁ : IKeep base s₁ s₂)
    (h₂ : IKeep base s₂ s₃) : IKeep base s₁ s₃ :=
  ⟨fun r hr hb => (h₂.gpr r hr hb).trans (h₁.gpr r hr hb), h₂.rd.trans h₁.rd, h₂.wr.trans h₁.wr,
    h₁.mem.trans h₂.mem⟩

theorem IKeep.scr {base : Addr} {s s' : State} (h : IKeep base s s') (hs : Scr s base) :
    Scr s' base :=
  ⟨(h.gpr _ (by decide) (by decide)).trans hs.rdi, h.wr ▸ hs.wr, hs.nowrap⟩

/-- A slot of the inversion's: 14 to 21. -/
abbrev ISlot (o : Index) : Prop := 14 ≤ o.val

theorem islot_out {base : Addr} {o : Index} (ho : ISlot o) {m m' : Mem}
    (h : Outside2 base (slot o.val) 56 ACC 112 m m') : Outside2 base 960 512 ACC 112 m m' :=
  fun p hp hq => h p (by have := o.isLt; simp only [slot] at ho ⊢; omega) hq

/-- The squarings of the powers keep `xmm6`, which counts them. -/
def SqrKeepsX (fld : Field) : Prop := keepsXCode .xmm6 (.block (fld.sqr T7 T7)) = true

variable {fld : Field} (hf : FieldOk fld)

include hf in
/-- A multiplication into a slot of the inversion's. -/
theorem mulI_ok {s : State} {base : Addr} (hs : Scr s base) (o a b : Index) (ho : ISlot o) :
    WP isa (.block (fld.mul (slot o.val) (slot a.val) (slot b.val))) s fun s' =>
      IKeep base s s' ∧ E s'.mem base = opMul o a b (E s.mem base) :=
  WP.mono (hf.mul hs (slot_lt o) (slot_lt a) (slot_lt b)) fun _ ⟨h, e⟩ =>
    ⟨⟨fun r hr _ => h.gpr r hr, h.rd, h.wr, islot_out ho h.mem⟩, by rw [E_update h.mem, e]; rfl⟩

include hf in
/-- A square into a slot of the inversion's. -/
theorem sqrI_ok {s : State} {base : Addr} (hs : Scr s base) (o a : Index) (ho : ISlot o) :
    WP isa (.block (fld.sqr (slot o.val) (slot a.val))) s fun s' =>
      IKeep base s s' ∧ E s'.mem base = opMul o a a (E s.mem base) :=
  WP.mono (hf.sqr hs (slot_lt o) (slot_lt a)) fun _ ⟨h, e⟩ =>
    ⟨⟨fun r hr _ => h.gpr r hr, h.rd, h.wr, islot_out ho h.mem⟩, by rw [E_update h.mem, e]; rfl⟩

/-! ## Runs of squarings -/

/-- `x = k` (`rbx` unless given). -/
theorem setRbx_ok (s : State) (k : Nat) (hk : k < 2 ^ 32) (x : Reg := .rbx) :
    WP isa (.block [.mov32 x (.imm (BitVec.ofNat 32 k))]) s fun s' =>
      s'.gpr x = BitVec.ofNat 64 k ∧ (∀ r, r ≠ x → s'.gpr r = s.gpr r) ∧ s'.mem = s.mem ∧
        s'.rd = s.rd ∧ s'.wr = s.wr := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, readSrc32, Option.map_some,
    State.setReg32, Option.some.injEq, exists_eq_left', RegUpd.gpr_setReg_self]
  refine ⟨?_, fun r hr => by simp only [RegUpd.gpr_setReg, hr, ite_false], rfl, rfl, rfl⟩
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt (by omega_using [hk])]

/-- `x -= 1`, from `x = k + 1`: the flag `ZF` says whether `k = 0`. -/
theorem decRbx_ok {s : State} {k : Nat} (hk : k < 2 ^ 32) {x : Reg}
    (hb : s.gpr x = BitVec.ofNat 64 (k + 1)) :
    WP isa (.block [.alu .sub x (.imm 1)]) s fun s' =>
      s'.gpr x = BitVec.ofNat 64 k ∧ (∀ r, r ≠ x → s'.gpr r = s.gpr r) ∧ s'.mem = s.mem ∧
        s'.rd = s.rd ∧ s'.wr = s.wr ∧ s'.zf = some (decide (k = 0)) := by
  have hb' : s.gpr x - (1 : BitVec 32).signExtend 64 = BitVec.ofNat 64 k := by
    have e1 : (1 : BitVec 32).signExtend 64 = BitVec.ofNat 64 1 := by decide
    rw [hb, e1, BitVec.ofNat_add, BitVec.add_sub_cancel]
  have zf : (BitVec.ofNat 64 k == 0) = decide (k = 0) := by
    rcases Nat.eq_zero_or_pos k with rfl | h
    · rfl
    · rw [decide_eq_false (by omega_using [h])]
      apply beq_false_of_ne
      intro h'
      have := congrArg BitVec.toNat h'
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [hk])] at this
      exact absurd this (by simp; omega_using [h])
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, execAlu, readSrc, Option.bind_some,
    Option.some.injEq, exists_eq_left', hb', RegUpd.gpr_setReg_self, RegUpd.mem_setReg,
    RegUpd.rd_setReg, RegUpd.wr_setReg, RegUpd.zf_setReg, RegUpd.mem_arithFlags,
    RegUpd.rd_arithFlags, RegUpd.wr_arithFlags, RegUpd.zf_arithFlags, zf]
  exact ⟨trivial, fun r hr => by simp only [RegUpd.gpr_setReg, hr, ite_false,
    RegUpd.gpr_arithFlags], trivial, trivial, trivial, trivial⟩

/-- The counter in `xmm6`, from `k + 1` to `k` (`decCount`): the flag `ZF` says whether `k = 0`. -/
theorem decCount_ok {s : State} {k : Nat} (hk : k < 2 ^ 32)
    (hb : (s.xmm .xmm6).extractLsb' 0 64 = BitVec.ofNat 64 (k + 1)) :
    WP isa (.block decCount) s fun s' =>
      (s'.xmm .xmm6).extractLsb' 0 64 = BitVec.ofNat 64 k ∧ (∀ r, r ≠ .rbx → s'.gpr r = s.gpr r) ∧
        s'.mem = s.mem ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧ s'.zf = some (decide (k = 0)) := by
  rw [decCount, WP.block_cons_iff]
  refine ⟨s.setReg .rbx ((s.xmm .xmm6).extractLsb' 0 64), rfl, ?_⟩
  have hb₁ : (s.setReg .rbx ((s.xmm .xmm6).extractLsb' 0 64)).gpr .rbx = BitVec.ofNat 64 (k + 1) := by
    rw [RegUpd.gpr_setReg_self, hb]
  have h := decRbx_ok hk hb₁
  rw [← List.singleton_append, WP.block_append_iff]
  refine WP.mono h fun t ⟨tb, tg, tm, trd, twr, tz⟩ => ?_
  refine WP.of_runBlock ⟨t.setXmm .xmm6 ((0 : BitVec 64) ++ t.gpr .rbx), rfl, ?_, fun r hr => ?_,
    tm, trd, twr, tz⟩
  · rw [RegUpd.xmm_setXmm_self, BitVec.extractLsb'_append_eq_right, tb]
  · rw [RegUpd.gpr_setXmm, tg r hr, RegUpd.gpr_setReg_of_ne _ _ hr]

theorem opMul_update (o : Index) (e : Env) (v : Spec.X448.Fe) :
    opMul o o o (Fun.update e o v) = Fun.update e o (v * v) := by
  simp only [opMul, Fun.update_self, Fun.update_idem]

include hf in
/-- The loop of squarings, with the counter `rbx = m` and slot `o` squared
`n - m` times since `s₀`. -/
theorem sqLoop_ok {s₀ : State} {base : Addr} (hs₀ : Scr s₀ base) (o : Index) (ho : ISlot o)
    (hx : keepsXCode .xmm6 (.block (fld.sqr (slot o.val) (slot o.val))) = true)
    (x : Spec.X448.Fe) (n : Nat) (hn : n < 2 ^ 32) :
    ∀ m s, 1 ≤ m → m ≤ n → IKeep base s₀ s → (s.xmm .xmm6).extractLsb' 0 64 = BitVec.ofNat 64 m →
      E s.mem base = Fun.update (E s₀.mem base) o (sqn x (n - m)) →
      WP isa (.loop (.block (fld.sqr (slot o.val) (slot o.val) ++ decCount)) .ne) s fun s' =>
        IKeep base s₀ s' ∧ E s'.mem base = Fun.update (E s₀.mem base) o (sqn x n) := by
  intro m s h1 h2 hk hb he
  refine WP.loop (M := isa) (Inv := fun m (s : State) => 1 ≤ m ∧ m ≤ n ∧ IKeep base s₀ s ∧
    (s.xmm .xmm6).extractLsb' 0 64 = BitVec.ofNat 64 m ∧
    E s.mem base = Fun.update (E s₀.mem base) o (sqn x (n - m))) ?_ m s ⟨h1, h2, hk, hb, he⟩
  intro m s ⟨h1, h2, hk, hb, he⟩
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega_using [h1]⟩
  rw [WP.block_append_iff]
  refine WP.mono (WP.xKeep hx (sqrI_ok hf (hk.scr hs₀) o o ho)) fun s1 ⟨⟨k1, e1⟩, b1⟩ => ?_
  refine WP.mono (decCount_ok (k := m) (by omega_using [hn, h2]) (by rw [b1]; exact hb))
    fun s2 ⟨b2, g2, m2, rd2, wr2, z2⟩ => ?_
  have k2 : IKeep base s₀ s2 := hk.trans (k1.trans ⟨fun r _ hr => g2 r hr, rd2, wr2,
    by rw [m2]; exact Outside2.refl _ _ _ _ _ _⟩)
  have e2 : E s2.mem base = Fun.update (E s₀.mem base) o (sqn x (n - m)) := by
    rw [m2, e1, he, opMul_update]
    congr 2
    rw [show n - m = (n - (m + 1)) + 1 by omega_using [h2]]
    rfl
  simp only [eval, z2, Option.map_some]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact .inl ⟨rfl, k2, by rw [e2, Nat.sub_zero]⟩
  · exact .inr ⟨by simp only [decide_eq_false (by omega_using [hm] : ¬m = 0), Bool.not_false], m, by omega_using [],
      by omega_using [hm], by omega_using [h2], k2, b2, e2⟩

end VG.Proof.X448.X86_64
