module

public import VerifiedGarbage.Impl.P384.X86_64.Pairs
public import VerifiedGarbage.Proof.Mont.X86_64.Words
public import VerifiedGarbage.Impl.X86_64Scal
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.X86_64.VecKeep

/-!
# P-384's products two at a time on x86-64: the parts

The parts of `vg_p384_mul2` and `vg_p384_sqr2` (`Impl/P384/X86_64/Pairs.lean`):
operands read through registers holding their offsets (`ea_ix`), a term of a
column (`term_ok`) and a column (`col_ok`).
-/

@[expose] public section

namespace VG.Proof.P384.X86_64.Pairs

open VG VG.X86_64 VG.Impl.Mont.X86_64 VG.Impl.P384.X86_64.Pairs VG.Proof.Mont.X86_64 VG.Proof.Mont
open VG.Proof.X25519.X86_64 (Keeps Keeps.trans Keeps.mono se0 add_carry adc_carry mulx_arith sub_borrow sbb_borrow)

/-! ## Operands through offsets in registers -/

theorem ea_ix {s : State} {base : Addr} {r : Reg} {c : Nat} (hd : s.gpr .rdi = base)
    (hr : s.gpr r = BitVec.ofNat 64 c) (d : Nat) : s.ea (ix r d) = off base (c + d) := by
  simp only [State.ea, ix, hd, hr, BitVec.mul_one, BitVec.ofInt_natCast, off, BitVec.add_assoc,
    BitVec.ofNat_add]

theorem load_ix {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) {r : Reg} {c d : Nat}
    (hr : s.gpr r = BitVec.ofNat 64 c) (h : c + d + 8 ≤ size) :
    s.load64 (s.ea (ix r d)) = some (word s.mem base (c + d)) := by
  rw [ea_ix hs.rdi hr, State.load64, ite_eq_left ⟨_, List.mem_append_right _ hs.wr, hs.contains h (by decide)⟩]

theorem readSrc_ix {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) {r : Reg} {c d : Nat}
    (hr : s.gpr r = BitVec.ofNat 64 c) (h : c + d + 8 ≤ size) :
    readSrc s (.mem (ix r d)) = some (word s.mem base (c + d)) := load_ix hs hr h

theorem store_ix {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) {r : Reg} {c d : Nat}
    (hr : s.gpr r = BitVec.ofNat 64 c) (h : c + d + 8 ≤ size) (v : BitVec 64) :
    s.store64 (s.ea (ix r d)) v = some { s with mem := s.mem.writeW (off base (c + d)) v } := by
  rw [ea_ix hs.rdi hr, State.store64, ite_eq_left ⟨_, hs.wr, hs.contains h (by decide)⟩]

/-! ## The accumulator -/

/-- The accumulator of column `c`, lowest word first. -/
def accs (c : Nat) : List Reg := [cAcc c 0, cAcc c 1, cAcc c 2]

theorem accs_cases (c : Nat) :
    accs c = [.rcx, .r8, .r9] ∨ accs c = [.r8, .r9, .rcx] ∨ accs c = [.r9, .rcx, .r8] := by
  simp only [accs, cAcc]
  rcases (by omega_using [] : c % 3 = 0 ∨ c % 3 = 1 ∨ c % 3 = 2) with h | h | h <;>
  simp only [Nat.add_mod c, h] <;> simp

theorem accs_succ (c : Nat) : accs (c + 1) = [cAcc c 1, cAcc c 2, cAcc c 0] := by
  simp only [accs, cAcc]
  refine List.cons_eq_cons.mpr ⟨by rw [Nat.add_right_comm], List.cons_eq_cons.mpr
    ⟨by rw [Nat.add_assoc], List.cons_eq_cons.mpr ⟨?_, rfl⟩⟩⟩
  rw [show c + 1 + 2 = c + 3 by omega_using [], Nat.add_mod_right, Nat.add_zero]

/-- The registers of every accumulator. -/
abbrev accRegs : List Reg := [.rcx, .r8, .r9]

theorem accs_sub (c : Nat) : ∀ r ∈ accs c, r ∈ accRegs := by
  rcases accs_cases c with h | h | h <;> rw [h] <;> decide

theorem accs_nodup (c : Nat) : [cAcc c 0, cAcc c 1, cAcc c 2, .rax, .rdx, .rdi].Nodup := by
  have := accs_cases c
  simp only [accs, List.cons.injEq, and_true] at this
  rcases this with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;> rw [h0, h1, h2] <;> decide

/-- `r₀ r₁ r₂ += rdx:rax`, if the sum fits. -/
theorem add3_ok (s : State) {r0 r1 r2 : Reg} (hd : [r0, r1, r2, .rax, .rdx].Nodup)
    (hb : regsVal s [r0, r1, r2] + ((s.gpr .rax).toNat + 2 ^ 64 * (s.gpr .rdx).toNat) < 2 ^ 192) :
    WP isa (.block [.alu .add r0 (.reg .rax), .alu .adc r1 (.reg .rdx), .alu .adc r2 (.imm 0)]) s fun s' =>
      regsVal s' [r0, r1, r2] = regsVal s [r0, r1, r2] + ((s.gpr .rax).toNat + 2 ^ 64 * (s.gpr .rdx).toNat) ∧
      Keeps [r0, r1, r2] s s' := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hd
  obtain ⟨⟨h01, h02, h0a, h0d⟩, ⟨h12, h1a, h1d⟩, ⟨h2a, h2d⟩, -⟩ := hd
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, readSrc, execAlu, Option.map_some,
    Option.bind_some, RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, RegUpd.cf_arithFlags, RegUpd.cf_setReg,
    ite_false, Ne.symm h01, Ne.symm h02, Ne.symm h12,
    Option.some.injEq, exists_eq_left', se0]
  refine ⟨?_, ⟨fun r hr => ?_, rfl, rfl, rfl⟩⟩
  · simp only [regsVal, RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, ite_true, ite_false,
      h01, h02, h12, Ne.symm h01, Ne.symm h02, Ne.symm h12, Ne.symm h0d, Nat.mul_zero, Nat.add_zero]
    generalize s.gpr .rax = lo at hb ⊢
    generalize s.gpr .rdx = hi at hb ⊢
    have e0 := add_carry (s.gpr r0) lo
    generalize decide (2 ^ 64 ≤ (s.gpr r0).toNat + lo.toNat) = c0 at e0 ⊢
    have e1 := adc_carry (s.gpr r1) hi c0
    generalize decide (2 ^ 64 ≤ (s.gpr r1).toNat + hi.toNat + c0.toNat) = c1 at e1 ⊢
    have e2 := adc_carry (s.gpr r2) 0 c1
    generalize decide (2 ^ 64 ≤ (s.gpr r2).toNat + (0 : BitVec 64).toNat + c1.toNat) = c2 at e2
    simp only [regsVal, Nat.mul_zero, Nat.add_zero] at hb
    have z : (0 : BitVec 64).toNat = 0 := rfl
    have := Bool.toNat_le c2
    rw [z] at e2
    rcases Nat.lt_or_ge c2.toNat 1 with h | h <;> omega_using [e0, e1, e2, h, hb]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, hr.1, hr.2.1, hr.2.2, ite_false]

theorem accAdd_ok (s : State) (c : Nat)
    (hb : regsVal s (accs c) + ((s.gpr .rax).toNat + 2 ^ 64 * (s.gpr .rdx).toNat) < 2 ^ 192) :
    WP isa (.block (accAdd c)) s fun s' =>
      regsVal s' (accs c) = regsVal s (accs c) + ((s.gpr .rax).toNat + 2 ^ 64 * (s.gpr .rdx).toNat) ∧
      Keeps (accs c) s s' := by
  have hn := accs_nodup c
  exact add3_ok s (by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn ⊢; grind) hb

/-! ## A term -/

/-- `rax = [ra + d]`, `rdx = [rb + e]`, `rdx:rax = rax · rdx`. -/
theorem loadMul_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) {ra rb : Reg} {a b d e : Nat}
    (hra : s.gpr ra = BitVec.ofNat 64 a) (hrb : s.gpr rb = BitVec.ofNat 64 b) (hrb' : rb ≠ .rax)
    (ha : a + d + 8 ≤ size) (hb : b + e + 8 ≤ size) :
    WP isa (.block [.mov .rax (.mem (ix ra d)), .mov .rdx (.mem (ix rb e)), .mul .rdx]) s fun s' =>
      (s'.gpr .rax).toNat + 2 ^ 64 * (s'.gpr .rdx).toNat =
        (word s.mem base (a + d)).toNat * (word s.mem base (b + e)).toNat ∧ Keeps [.rax, .rdx] s s' := by
  have hs₁ : Scr (s.setReg .rax (word s.mem base (a + d))) base size :=
    ⟨by rw [RegUpd.gpr_setReg_of_ne _ _ (by decide)]; exact hs.rdi, hs.wr, hs.nowrap⟩
  have h2 : readSrc (s.setReg .rax (word s.mem base (a + d))) (.mem (ix rb e)) = some (word s.mem base (b + e)) :=
    readSrc_ix hs₁ (by rw [RegUpd.gpr_setReg_of_ne _ _ hrb']; exact hrb) hb
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, readSrc_ix hs hra ha, h2, Option.map_some,
    Option.some.injEq, exists_eq_left', execMul, RegUpd.gpr_setReg, ite_true, ite_false, reduceCtorEq]
  refine ⟨mulx_arith _ _, fun r hr => ?_, rfl, rfl, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, hr.1, hr.2, ite_false]

/-- How many times a term is added. -/
def tw (t : Nat × Nat × Bool) : Nat := if t.2.2 then 2 else 1

/-- A term: `acc += tw t · [ra + 8 i] · [rb + 8 j]`. -/
theorem term_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) (c : Nat) {ra rb : Reg}
    {a b : Nat} (hra : s.gpr ra = BitVec.ofNat 64 a) (hrb : s.gpr rb = BitVec.ofNat 64 b) (hrb' : rb ≠ .rax)
    (t : Nat × Nat × Bool) (ha : a + 8 * t.1 + 8 ≤ size) (hb : b + 8 * t.2.1 + 8 ≤ size)
    (hacc : regsVal s (accs c) +
      tw t * ((word s.mem base (a + 8 * t.1)).toNat * (word s.mem base (b + 8 * t.2.1)).toNat) < 2 ^ 192) :
    WP isa (.block (term ra rb c t)) s fun s' =>
      regsVal s' (accs c) = regsVal s (accs c) +
        tw t * ((word s.mem base (a + 8 * t.1)).toNat * (word s.mem base (b + 8 * t.2.1)).toNat) ∧
      Keeps (.rax :: .rdx :: accs c) s s' := by
  have hn := accs_nodup c
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
  have hax : ∀ r ∈ accs c, r ≠ .rax ∧ r ≠ .rdx := fun r hr => by
    simp only [accs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> grind
  rw [term, List.append_assoc, WP.block_append_iff]
  refine WP.mono (loadMul_ok hs hra hrb hrb' ha hb) fun s₁ ⟨e₁, k₁⟩ => ?_
  have hA : regsVal s₁ (accs c) = regsVal s (accs c) :=
    regsVal_congr fun r hr => k₁.1 r fun h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      exacts [(hax _ hr).1 rfl, (hax _ hr).2 rfl]
  have hm₁ : s₁.mem = s.mem := k₁.2.1
  generalize hP : (word s.mem base (a + 8 * t.1)).toNat * (word s.mem base (b + 8 * t.2.1)).toNat = P at e₁ hacc ⊢
  rw [WP.block_append_iff]
  refine WP.mono (accAdd_ok s₁ c (by rw [hA, e₁]; unfold tw at hacc; split at hacc <;> omega_using [hacc]))
    fun s₂ ⟨e₂, k₂⟩ => ?_
  have hr₂ : (s₂.gpr .rax).toNat + 2 ^ 64 * (s₂.gpr .rdx).toNat = P := by
    rw [k₂.1 .rax (fun h => (hax _ h).1 rfl), k₂.1 .rdx (fun h => (hax _ h).2 rfl), e₁]
  rw [hA, e₁] at e₂
  obtain ⟨i, j, two⟩ := t
  cases two
  · simp only [tw, Bool.false_eq_true, ite_false, Nat.one_mul] at hacc e₂ ⊢
    exact WP.block_nil ⟨by rw [e₂], (k₁.mono (by simp)).trans (k₂.mono (by simp [accs]))⟩
  · simp only [tw, ite_true] at hacc e₂ ⊢
    refine WP.mono (accAdd_ok s₂ c (by rw [e₂, hr₂]; omega_using [hacc])) fun s₃ ⟨e₃, k₃⟩ => ⟨?_, ?_⟩
    · rw [e₃, e₂, hr₂]; omega_using []
    · exact (k₁.mono (by simp)).trans ((k₂.mono (by simp [accs])).trans (k₃.mono (by simp [accs])))

/-! ## Frames -/

/-- What code keeps: the registers but `rs`, the memory but the bytes at
offsets `W`, the regions. -/
structure Fr (rs : List Reg) (base : Addr) (W : Nat → Prop) (s s' : State) : Prop where
  gpr : ∀ r, r ∉ rs → s'.gpr r = s.gpr r
  mem : ∀ x, ¬ W (ofs base x) → s'.mem x = s.mem x
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr

theorem Fr.refl (rs : List Reg) (base : Addr) (W : Nat → Prop) (s : State) : Fr rs base W s s :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩

theorem Fr.trans {rs : List Reg} {base : Addr} {W : Nat → Prop} {s₁ s₂ s₃ : State} (h₁ : Fr rs base W s₁ s₂)
    (h₂ : Fr rs base W s₂ s₃) : Fr rs base W s₁ s₃ :=
  ⟨fun r hr => (h₂.gpr r hr).trans (h₁.gpr r hr), fun x hx => (h₂.mem x hx).trans (h₁.mem x hx),
    h₂.rd.trans h₁.rd, h₂.wr.trans h₁.wr⟩

theorem Fr.mono {rs rs' : List Reg} {base : Addr} {W W' : Nat → Prop} {s s' : State} (h : Fr rs base W s s')
    (hr : ∀ r ∈ rs, r ∈ rs') (hW : ∀ y, W y → W' y) : Fr rs' base W' s s' :=
  ⟨fun r h' => h.gpr r fun hm => h' (hr r hm), fun x hx => h.mem x fun h' => hx (hW _ h'), h.rd, h.wr⟩

theorem Fr.of_keeps {rs : List Reg} {base : Addr} {W : Nat → Prop} {s s' : State} (h : Keeps rs s s') :
    Fr rs base W s s' :=
  ⟨h.1, fun x _ => by rw [h.2.1], h.2.2.1, h.2.2.2⟩

theorem Fr.scr {rs : List Reg} {base : Addr} {W : Nat → Prop} {s s' : State} {size : Nat} (h : Fr rs base W s s')
    (hs : Scr s base size) (hd : .rdi ∉ rs) : Scr s' base size :=
  ⟨(h.gpr _ hd).trans hs.rdi, h.wr ▸ hs.wr, hs.nowrap⟩

/-- A word apart from the bytes that changed. -/
theorem Fr.word {rs : List Reg} {base : Addr} {W : Nat → Prop} {s s' : State} (h : Fr rs base W s s') {d : Nat}
    (hd : ∀ i < 8, ¬ W (d + i)) (hd' : d + 8 ≤ 2 ^ 64) : word s'.mem base d = word s.mem base d :=
  (Mem.readW_congr fun i hi => (h.mem _ (by rw [ofs_off base (by omega_arith)]; exact hd i hi)).symm).symm

/-- The 8 bytes at `d`. -/
def at8 (d y : Nat) : Prop := d ≤ y ∧ y < d + 8

/-! ## A column -/

/-- A column's sum: its terms' products, as many times as each is added. -/
def cs (A B : Nat → Nat) (ts : List (Nat × Nat × Bool)) : Nat := (ts.map fun t => tw t * (A t.1 * B t.2.1)).sum

/-- A column's terms, by induction on them. -/
theorem terms_ok {size : Nat} (c : Nat) {ra rb : Reg} (hrb' : rb ≠ .rax)
    (hra' : ra ∉ accRegs ∧ ra ≠ .rax ∧ ra ≠ .rdx ∧ ra ≠ .rdi)
    (hrb'' : rb ∉ accRegs ∧ rb ≠ .rdx ∧ rb ≠ .rdi) {a b : Nat} {A B : Nat → Nat} :
    ∀ (ts : List (Nat × Nat × Bool)) {s : State} {base : Addr},
      Scr s base size → s.gpr ra = BitVec.ofNat 64 a → s.gpr rb = BitVec.ofNat 64 b →
      (∀ t ∈ ts, a + 8 * t.1 + 8 ≤ size ∧ b + 8 * t.2.1 + 8 ≤ size ∧
        (word s.mem base (a + 8 * t.1)).toNat = A t.1 ∧ (word s.mem base (b + 8 * t.2.1)).toNat = B t.2.1) →
      regsVal s (accs c) + cs A B ts < 2 ^ 192 →
      WP isa (.block (ts.flatMap (term ra rb c))) s fun s' =>
        regsVal s' (accs c) = regsVal s (accs c) + cs A B ts ∧ Keeps (.rax :: .rdx :: accs c) s s'
  | [], s, _, _, _, _, _, _ => WP.block_nil ⟨by simp [cs], fun _ _ => rfl, rfl, rfl, rfl⟩
  | t :: ts, s, base, hs, hra, hrb, hin, hb => by
    rw [List.flatMap_cons, WP.block_append_iff]
    obtain ⟨h1, h2, eA, eB⟩ := hin t List.mem_cons_self
    simp only [cs, List.map_cons, List.sum_cons] at hb
    refine WP.mono (term_ok hs c hra hrb hrb' t h1 h2 (by rw [eA, eB]; omega_using [hb]))
      fun s₁ ⟨e₁, k₁⟩ => ?_
    have hsub := accs_sub c
    have nk : ∀ r, r ∉ accRegs → r ≠ .rax → r ≠ .rdx → r ∉ Reg.rax :: Reg.rdx :: accs c := fun r h0 h1 h2 h => by
      simp only [List.mem_cons] at h
      rcases h with rfl | rfl | h
      exacts [h1 rfl, h2 rfl, h0 (hsub r h)]
    have hs₁ := hs.of_keeps k₁ (nk _ (by decide) (by decide) (by decide))
    have hm₁ : s₁.mem = s.mem := k₁.2.1
    refine WP.mono (terms_ok c hrb' hra' hrb'' (A := A) (B := B) ts hs₁ (by rw [k₁.1 _ (nk _ hra'.1 hra'.2.1 hra'.2.2.1), hra])
      (by rw [k₁.1 _ (nk _ hrb''.1 hrb' hrb''.2.1), hrb]) (fun t' ht' => by rw [hm₁]; exact hin t' (List.mem_cons_of_mem _ ht'))
      (by rw [e₁, eA, eB]; simp only [cs] at hb ⊢; omega_using [hb])) fun s₂ ⟨e₂, k₂⟩ => ⟨?_, k₁.trans k₂⟩
    rw [e₂, e₁, eA, eB]
    simp only [cs, List.map_cons, List.sum_cons]
    omega_using []

/-- A column's end: its low word stored at `t` and cleared. -/
theorem colEnd_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) (c : Nat) {t : Nat}
    (ht : t + 8 ≤ size) :
    WP isa (.block [.store (sc t) (cAcc c 0), .alu32 .xor (cAcc c 0) (.reg (cAcc c 0))]) s fun s' =>
      s'.mem = s.mem.writeW (off base t) (s.gpr (cAcc c 0)) ∧
      regsVal s (accs c) = (s.gpr (cAcc c 0)).toNat + 2 ^ 64 * regsVal s' (accs (c + 1)) ∧
      (∀ r, r ≠ cAcc c 0 → s'.gpr r = s.gpr r) ∧ s'.rd = s.rd ∧ s'.wr = s.wr := by
  have hok := accs_nodup c
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hok
  obtain ⟨⟨h01, h02, -, -, -⟩, ⟨h12, -, -, -⟩, -, -⟩ := hok
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, execAlu32, store_sc hs ht, readSrc32,
    Option.bind_some, State.setReg32, Option.some.injEq, exists_eq_left']
  refine ⟨rfl, ?_, fun r hr => ?_, rfl, rfl⟩
  · rw [accs_succ]
    simp only [accs, regsVal, RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, ite_true, Ne.symm h01,
      Ne.symm h02, ite_false, Nat.mul_zero, Nat.add_zero, BitVec.xor_self]
    rfl
  · simp only [RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, hr, ite_false]

/-- A column's sum is at most `(Σ tw) 2¹²⁸`, for words. -/
theorem cs_le {A B : Nat → Nat} : ∀ (ts : List (Nat × Nat × Bool)),
    (∀ t ∈ ts, A t.1 < 2 ^ 64 ∧ B t.2.1 < 2 ^ 64) → cs A B ts ≤ (ts.map tw).sum * 2 ^ 128
  | [], _ => by simp [cs]
  | t :: ts, h => by
    simp only [cs, List.map_cons, List.sum_cons] at ⊢
    have ih := cs_le ts fun t' ht' => h t' (List.mem_cons_of_mem _ ht')
    simp only [cs] at ih
    obtain ⟨hA, hB⟩ := h t List.mem_cons_self
    have hp : A t.1 * B t.2.1 ≤ 2 ^ 128 :=
      Nat.le_trans (Nat.mul_le_mul (Nat.le_of_lt hA) (Nat.le_of_lt hB)) (by decide)
    have := Nat.mul_le_mul_left (tw t) hp
    rw [Nat.add_mul]
    omega_using [ih, this]

/-- Column `c`: its terms added to the accumulator, its low word stored at
`dst`, the rest the next column's accumulator. -/
theorem col_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) {ra rb : Reg}
    (hrb' : rb ≠ .rax) (hra' : ra ∉ accRegs ∧ ra ≠ .rax ∧ ra ≠ .rdx ∧ ra ≠ .rdi)
    (hrb'' : rb ∉ accRegs ∧ rb ≠ .rdx ∧ rb ≠ .rdi) {a b : Nat} {A B : Nat → Nat}
    (ts : Nat → List (Nat × Nat × Bool)) (dst : Nat → Nat) (c : Nat)
    (hra : s.gpr ra = BitVec.ofNat 64 a) (hrb : s.gpr rb = BitVec.ofNat 64 b)
    (hin : ∀ t ∈ ts c, a + 8 * t.1 + 8 ≤ size ∧ b + 8 * t.2.1 + 8 ≤ size ∧
      (word s.mem base (a + 8 * t.1)).toNat = A t.1 ∧ (word s.mem base (b + 8 * t.2.1)).toNat = B t.2.1)
    (hcnt : ((ts c).map tw).sum ≤ 6) (hd : dst c + 8 ≤ size) (hacc : regsVal s (accs c) < 2 ^ 130) :
    WP isa (.block (col ra rb ts dst c)) s fun s' =>
      (word s'.mem base (dst c)).toNat + 2 ^ 64 * regsVal s' (accs (c + 1)) =
        regsVal s (accs c) + cs A B (ts c) ∧
      regsVal s' (accs (c + 1)) < 2 ^ 130 ∧
      Fr [.rax, .rdx, .rcx, .r8, .r9] base (at8 (dst c)) s s' := by
  have hnw := hs.nowrap
  have hcs : cs A B (ts c) ≤ 6 * 2 ^ 128 :=
    Nat.le_trans (cs_le (ts c) fun t ht => by
      obtain ⟨-, -, eA, eB⟩ := hin t ht
      exact ⟨eA ▸ (word _ _ _).isLt, eB ▸ (word _ _ _).isLt⟩) (Nat.mul_le_mul_right _ hcnt)
  rw [col, WP.block_append_iff]
  refine WP.mono (terms_ok c hrb' hra' hrb'' (ts c) hs hra hrb hin (by omega_using [hacc, hcs]))
    fun s₁ ⟨e₁, k₁⟩ => ?_
  have hs₁ := hs.of_keeps k₁ (by
    have := accs_sub c
    intro h; simp only [List.mem_cons] at h
    rcases h with h | h | h
    · cases h
    · cases h
    · have := this _ h; revert this; decide)
  refine WP.mono (colEnd_ok hs₁ c hd) fun s₂ ⟨m₂, e₂, g₂, rd₂, wr₂⟩ => ⟨?_, ?_, ?_⟩
  · rw [m₂, word_writeW_self, ← e₂, e₁]
  · have := (s₁.gpr (cAcc c 0)).isLt
    omega_using [e₁, e₂, hacc, hcs, this]
  · refine ⟨fun r hr => ?_, fun x hx => ?_, rd₂.trans k₁.2.2.1, wr₂.trans k₁.2.2.2⟩
    · have hr' : r ∉ Reg.rax :: Reg.rdx :: accs c := fun h => hr (by
        simp only [List.mem_cons] at h ⊢
        rcases h with h | h | h
        · exact .inl h
        · exact .inr (.inl h)
        · have := accs_sub c r h
          simp only [List.mem_cons, List.not_mem_nil, or_false] at this
          rcases this with h' | h' | h' <;> simp [h'])
      rw [g₂ r (fun h => hr' (by simp [h, accs])), k₁.1 r hr']
    · rw [m₂, k₁.2.1]
      exact writeW_outside _ _ _ (by omega_using [hd, hnw]) x (by unfold at8 at hx; omega_using [hx])

theorem col_scal (ra rb : Reg) (ts : Nat → List (Nat × Nat × Bool)) (dst : Nat → Nat) (c : Nat) :
    scalCode (.block (col ra rb ts dst c)) = true := by
  simp only [scalCode, col, term, accAdd, List.all_append, List.all_flatMap, List.all_cons, List.all_nil, scalarI,
    Bool.and_true, Bool.and_self, List.all_eq_true]
  intro t _
  split <;> rfl

/-! ## The columns, with other code between them -/

/-- `Σ_{c<n} 2^(64 c) f c`. -/
def hs (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => hs f n + 2 ^ (64 * n) * f n

theorem hs_congr {f g : Nat → Nat} : ∀ {n : Nat}, (∀ c < n, f c = g c) → hs f n = hs g n
  | 0, _ => rfl
  | n + 1, h => by rw [hs, hs, hs_congr fun c hc => h c (by omega_using [hc]), h n (by omega_using [])]

/-- What the steps need of their operands and destinations. -/
structure StepLay (size a b : Nat) (dst : Nat → Nat) (W : Nat → Prop) : Prop where
  la : a + 48 ≤ size
  lb : b + 48 ≤ size
  nw : size ≤ 2 ^ 64
  ldst : ∀ c < 12, dst c + 8 ≤ size
  ldA : ∀ c < 12, ∀ y, at8 (dst c) y → (y < a ∨ a + 48 ≤ y) ∧ (y < b ∨ b + 48 ≤ y)
  ldd : ∀ c < 12, ∀ c' < 12, c ≠ c' → dst c + 8 ≤ dst c' ∨ dst c' + 8 ≤ dst c
  lW : ∀ y, W y → (y < a ∨ a + 48 ≤ y) ∧ (y < b ∨ b + 48 ≤ y) ∧ ∀ c < 12, ¬ at8 (dst c) y

/-- The operands' words, `A` and `B`. -/
def Ops (m : Mem) (base : Addr) (a b : Nat) (A B : Nat → Nat) : Prop :=
  ∀ i < 6, (word m base (a + 8 * i)).toNat = A i ∧ (word m base (b + 8 * i)).toNat = B i

theorem Ops.of_fr {rs : List Reg} {base : Addr} {W : Nat → Prop} {s s' : State} {a b : Nat} {A B : Nat → Nat}
    (h : Ops s.mem base a b A B) (hf : Fr rs base W s s')
    (hW : ∀ y, W y → (y < a ∨ a + 48 ≤ y) ∧ (y < b ∨ b + 48 ≤ y)) (ha : a + 48 ≤ 2 ^ 64) (hb : b + 48 ≤ 2 ^ 64) :
    Ops s'.mem base a b A B := fun i hi => by
  rw [hf.word (d := a + 8 * i) (fun k hk hw => by have := hW _ hw; omega_using [this, hi, hk]) (by omega_using [ha, hi]),
    hf.word (d := b + 8 * i) (fun k hk hw => by have := hW _ hw; omega_using [this, hi, hk]) (by omega_using [hb, hi])]
  exact h i hi

/-- The columns `0 … n - 1`, each followed by `ex c`, which keeps the
accumulator, the operands' registers and words, and the stored words, and
carries an invariant `Q` from step to step (`Q c` through the column). -/
theorem steps_ok {size : Nat} {base : Addr} {ra rb : Reg} (hrb' : rb ≠ .rax)
    (hra' : ra ∉ accRegs ∧ ra ≠ .rax ∧ ra ≠ .rdx ∧ ra ≠ .rdi) (hrb'' : rb ∉ accRegs ∧ rb ≠ .rdx ∧ rb ≠ .rdi)
    {a b : Nat} {A B : Nat → Nat} (ts : Nat → List (Nat × Nat × Bool)) (dst : Nat → Nat) (ex : Nat → List Instr)
    (Q : Nat → State → Prop) (exRegs : List Reg) (W : Nat → Prop)
    (hcnt : ∀ c < 12, ((ts c).map tw).sum ≤ 6) (hts : ∀ c < 12, ∀ t ∈ ts c, t.1 < 6 ∧ t.2.1 < 6)
    (hL : StepLay size a b dst W)
    (hxr : ∀ r ∈ exRegs, r ∉ accRegs ∧ r ≠ ra ∧ r ≠ rb ∧ r ≠ .rdi)
    (hQ : ∀ c < 12, ∀ s s', Q c s → Fr [.rax, .rdx, .rcx, .r8, .r9] base (at8 (dst c)) s s' → s'.xmm = s.xmm →
      Q c s')
    (hex : ∀ c < 12, ∀ s, Scr s base size → Q c s →
      WP isa (.block (ex c)) s fun s' => Q (c + 1) s' ∧ Fr exRegs base W s s') :
    ∀ n ≤ 12, ∀ s, Scr s base size → s.gpr ra = BitVec.ofNat 64 a → s.gpr rb = BitVec.ofNat 64 b →
      Ops s.mem base a b A B → regsVal s (accs 0) = 0 → Q 0 s →
      WP isa (.block ((List.range n).flatMap fun c => col ra rb ts dst c ++ ex c)) s fun s' =>
        Q n s' ∧ Fr ([.rax, .rdx, .rcx, .r8, .r9] ++ exRegs) base (fun y => (∃ c < n, at8 (dst c) y) ∨ W y) s s' ∧
        regsVal s' (accs n) < 2 ^ 130 ∧
        hs (fun c => (word s'.mem base (dst c)).toNat) n + 2 ^ (64 * n) * regsVal s' (accs n) =
          hs (fun c => cs A B (ts c)) n
  | 0, _, s, _, _, _, _, h0, hq => WP.block_nil ⟨hq, Fr.refl _ _ _ _, by rw [h0]; decide, by simp [hs, h0]⟩
  | n + 1, hn, s, hs₀, hra, hrb, hops, h0, hq => by
    have hnw := hL.nw
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, WP.block_append_iff]
    refine WP.mono (steps_ok hrb' hra' hrb'' ts dst ex Q exRegs W hcnt hts hL hxr hQ hex n (by omega_using [hn])
      s hs₀ hra hrb hops h0 hq) fun s₁ ⟨q₁, f₁, acc₁, e₁⟩ => ?_
    have nra : ra ∉ [.rax, .rdx, .rcx, .r8, .r9] ++ exRegs := fun h => by
      rcases List.mem_append.mp h with h | h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with h | h | h | h | h
        exacts [hra'.2.1 h, hra'.2.2.1 h, hra'.1 (by simp [h]), hra'.1 (by simp [h]), hra'.1 (by simp [h])]
      · exact (hxr ra h).2.1 rfl
    have nrb : rb ∉ [.rax, .rdx, .rcx, .r8, .r9] ++ exRegs := fun h => by
      rcases List.mem_append.mp h with h | h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with h | h | h | h | h
        exacts [hrb' h, hrb''.2.1 h, hrb''.1 (by simp [h]), hrb''.1 (by simp [h]), hrb''.1 (by simp [h])]
      · exact (hxr rb h).2.2.1 rfl
    have nrdi : Reg.rdi ∉ [.rax, .rdx, .rcx, .r8, .r9] ++ exRegs := fun h => by
      rcases List.mem_append.mp h with h | h
      · revert h; decide
      · exact (hxr _ h).2.2.2 rfl
    have hs₁ := f₁.scr hs₀ nrdi
    have hWn : ∀ y, ((∃ c < n, at8 (dst c) y) ∨ W y) → (y < a ∨ a + 48 ≤ y) ∧ (y < b ∨ b + 48 ≤ y) :=
      fun y h => by
        rcases h with ⟨c, hc, h⟩ | h
        · exact hL.ldA c (by omega_using [hc, hn]) y h
        · exact ⟨(hL.lW y h).1, (hL.lW y h).2.1⟩
    have hops₁ := hops.of_fr f₁ hWn (by have := hL.la; omega_using [this, hnw]) (by have := hL.lb; omega_using [this, hnw])
    rw [WP.block_append_iff]
    refine WP.vecKeep (col_scal ra rb ts dst n) (col_ok hs₁ hrb' hra' hrb'' (A := A) (B := B) ts dst n
      (by rw [f₁.gpr _ nra, hra]) (by rw [f₁.gpr _ nrb, hrb])
      (fun t ht => by
        have h6 := hts n (by omega_using [hn]) t ht
        exact ⟨by have := hL.la; omega_using [this, h6], by have := hL.lb; omega_using [this, h6],
          (hops₁ t.1 h6.1).1, (hops₁ t.2.1 h6.2).2⟩)
      (hcnt n (by omega_using [hn])) (hL.ldst n (by omega_using [hn])) acc₁) |>.mono
      fun s₂ ⟨⟨e₂, acc₂, f₂⟩, x₂, _⟩ => ?_
    have hs₂ := f₂.scr hs₁ (by decide)
    refine WP.mono (hex n (by omega_using [hn]) s₂ hs₂ (hQ n (by omega_using [hn]) s₁ s₂ q₁ f₂ x₂))
      fun s₃ ⟨q₃, f₃⟩ => ⟨q₃, ?_, ?_, ?_⟩
    · refine ((f₁.mono (fun r hr => hr) fun y hy => ?_).trans (f₂.mono (fun r hr => List.mem_append_left _ hr)
        fun y hy => ?_)).trans (f₃.mono (fun r hr => List.mem_append_right _ hr) fun y hy => ?_)
      · rcases hy with ⟨c, hc, h⟩ | h
        · exact .inl ⟨c, by omega_using [hc], h⟩
        · exact .inr h
      · exact .inl ⟨n, by omega_using [], hy⟩
      · exact .inr hy
    · have hacc : regsVal s₃ (accs (n + 1)) = regsVal s₂ (accs (n + 1)) := regsVal_congr fun r hr =>
        f₃.gpr r fun h => (hxr r h).1 (accs_sub _ r hr)
      rw [hacc]; exact acc₂
    · have hacc : regsVal s₃ (accs (n + 1)) = regsVal s₂ (accs (n + 1)) := regsVal_congr fun r hr =>
        f₃.gpr r fun h => (hxr r h).1 (accs_sub _ r hr)
      have hw3 : ∀ c < n + 1, word s₃.mem base (dst c) = word s₂.mem base (dst c) := fun c hc =>
        f₃.word (fun k hk hw => (hL.lW _ hw).2.2 c (by omega_using [hc, hn]) ⟨by omega_using [], by omega_using [hk]⟩)
          (by have := hL.ldst c (by omega_using [hc, hn]); omega_using [this, hnw])
      have hw2 : ∀ c < n, word s₂.mem base (dst c) = word s₁.mem base (dst c) := fun c hc =>
        f₂.word (fun k hk hw => by
          unfold at8 at hw
          have := hL.ldd c (by omega_using [hc, hn]) n (by omega_using [hn]) (by omega_using [hc])
          omega_using [this, hw, hk]) (by have := hL.ldst c (by omega_using [hc, hn]); omega_using [this, hnw])
      rw [hacc, hs, hs_congr (g := fun c => (word s₁.mem base (dst c)).toNat) (fun c hc => by
        rw [hw3 c (by omega_using [hc]), hw2 c hc]), hw3 n (by omega_using []), hs, ← e₁]
      rw [show 64 * (n + 1) = 64 * n + 64 by omega_using [], Nat.pow_add]
      have : (2 : Nat) ^ (64 * n) * 2 ^ 64 * regsVal s₂ (accs (n + 1)) =
          2 ^ (64 * n) * (2 ^ 64 * regsVal s₂ (accs (n + 1))) := Nat.mul_assoc _ _ _
      rw [this, Nat.add_assoc, ← Nat.mul_add, e₂, Nat.mul_add]
      omega_using []

/-! ## The column sums -/

theorem mulTerms_cnt : ∀ c < 12, ((mulTerms c).map tw).sum ≤ 6 := by decide
theorem sqrTerms_cnt : ∀ c < 12, ((sqrTerms c).map tw).sum ≤ 6 := by decide
theorem mulTerms_lt : ∀ c < 12, ∀ t ∈ mulTerms c, t.1 < 6 ∧ t.2.1 < 6 := by decide
theorem sqrTerms_lt : ∀ c < 12, ∀ t ∈ sqrTerms c, t.1 < 6 ∧ t.2.1 < 6 := by decide

theorem pow64k (k : Nat) : (2 : Nat) ^ (64 * k) = (2 ^ 64) ^ k := Nat.pow_mul 2 64 k

/-- The product's twelve columns: `a b`. -/
theorem hs_mul (A B : Nat → Nat) : hs (fun c => cs A B (mulTerms c)) 12 = hs A 6 * hs B 6 := by
  simp only [hs, cs, mulTerms, tw, List.range, List.range.loop, List.filter_cons, List.filter_nil,
    decide_eq_true_eq, Nat.reduceLeDiff, Nat.reduceLT, Nat.reduceSub, and_true, and_false,
    ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, Nat.zero_add,
    Bool.false_eq_true, Nat.one_mul, pow64k]
  generalize 2 ^ 64 = X
  grind

/-- The square's twelve columns: `a²`. -/
theorem hs_sqr (A : Nat → Nat) : hs (fun c => cs A A (sqrTerms c)) 12 = hs A 6 * hs A 6 := by
  simp only [hs, pow64k]
  simp only [cs, sqrTerms, tw, List.range, List.range.loop, List.filter_cons, List.filter_nil,
    decide_eq_true_eq, Nat.reduceLT, Nat.reduceSub, Nat.reduceMul, Nat.reduceMod,
    Nat.reduceDiv, and_true, and_false, ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append, Nat.add_zero, Nat.zero_add,
    Bool.false_eq_true, Nat.one_mul]
  generalize 2 ^ 64 = X
  grind

/-! ## A round of the reduction -/

/-- `d₆ = u = d₀ (2³² + 1) mod 2⁶⁴`. -/
theorem roundU_ok (s : State) {d0 d6 : Reg} (h : d6 ≠ d0) :
    WP isa (.block [.mov d6 (.reg d0), .shift .shl d6 32, .alu .add d6 (.reg d0)]) s fun s' =>
      (s'.gpr d6).toNat = (s.gpr d0).toNat * (2 ^ 32 + 1) % 2 ^ 64 ∧ Keeps [d6] s s' := by
  have hs : 1 ≤ 32 ∧ 32 ≤ 63 := by decide
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, execShift, execAlu, readSrc, hs, and_self,
    ↓reduceIte, Option.bind_some, Option.map_some, RegUpd.gpr_setReg, RegUpd.gpr_setFlags,
    Ne.symm h, Option.some.injEq, exists_eq_left']
  refine ⟨?_, fun r hr => ?_, rfl, rfl, rfl⟩
  · generalize s.gpr d0 = t
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_add_mod, Nat.mul_add,
      Nat.mul_one]
  · simp only [List.mem_singleton] at hr
    simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, RegUpd.gpr_arithFlags, hr, ite_false]

/-- `d₀ + 2⁶⁴ rdx + 2¹²⁸ rax = ⌊u c / 2⁶⁴⌋` for `u` in `d₆` (kept), with
`u c mod 2⁶⁴` below. -/
theorem roundC_ok (s : State) {d0 d6 : Reg} (h : [d0, d6, .rax, .rdx].Nodup) :
    WP isa (.block [.movImm64 .rax sparseC0, .mul d6, .mov d0 (.reg .rdx),
      .mov32 .rax (.imm sparseC1), .mul d6,
      .alu .add d0 (.reg .rax), .alu .adc .rdx (.reg d6), .mov32 .rax (.imm 0), .alu32 .adc .rax (.reg .rax)]) s
      fun s' =>
      2 ^ 64 * ((s'.gpr d0).toNat + 2 ^ 64 * (s'.gpr .rdx).toNat + 2 ^ 128 * (s'.gpr .rax).toNat) +
          (s.gpr d6).toNat * 0xffffffff00000001 % 2 ^ 64 =
        (s.gpr d6).toNat * 0xffffffff00000001 + 2 ^ 64 * ((s.gpr d6).toNat * 0xffffffff) +
          2 ^ 128 * (s.gpr d6).toNat ∧
      Keeps [.rax, .rdx, d0] s s' := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  obtain ⟨⟨h06, h0a, h0d⟩, ⟨h6a, h6d⟩, -, -⟩ := h
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, execMul, execAlu, execAlu32, readSrc,
    readSrc32, Option.bind_some, Option.map_some, State.setReg32, RegUpd.gpr_setReg, RegUpd.gpr_setFlags,
    RegUpd.gpr_arithFlags, RegUpd.cf_arithFlags, RegUpd.cf_setReg, ↓reduceIte,
    h0a, h0d, h6a, h6d, Ne.symm h06, Ne.symm h0d, reduceCtorEq,
    Option.some.injEq, exists_eq_left']
  refine ⟨?_, fun r hr => ?_, rfl, rfl, rfl⟩
  · generalize s.gpr d6 = u
    have hu := u.isLt
    have hc0 : sparseC0.toNat = 0xffffffff00000001 := rfl
    have hc1 : (BitVec.setWidth 64 sparseC1).toNat = 0xffffffff := rfl
    rw [hc0, hc1]
    have l0 : 0xffffffff00000001 * u.toNat / 2 ^ 64 < 2 ^ 64 := Nat.div_lt_of_lt_mul (by omega_arith)
    have l1 : 0xffffffff * u.toNat / 2 ^ 64 < 2 ^ 64 := Nat.div_lt_of_lt_mul (by omega_arith)
    have e0 : (BitVec.ofNat 64 (0xffffffff00000001 * u.toNat / 2 ^ 64)).toNat =
        0xffffffff00000001 * u.toNat / 2 ^ 64 := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt l0]
    have e1 : (BitVec.ofNat 64 (0xffffffff * u.toNat / 2 ^ 64)).toNat = 0xffffffff * u.toNat / 2 ^ 64 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt l1]
    have e2 : (BitVec.ofNat 64 (0xffffffff * u.toNat)).toNat = 0xffffffff * u.toNat % 2 ^ 64 :=
      BitVec.toNat_ofNat _ _
    have a1 := add_carry (BitVec.ofNat 64 (0xffffffff00000001 * u.toNat / 2 ^ 64))
      (BitVec.ofNat 64 (0xffffffff * u.toNat))
    have a2 := adc_carry (BitVec.ofNat 64 (0xffffffff * u.toNat / 2 ^ 64)) u
      (decide (2 ^ 64 ≤ (BitVec.ofNat 64 (0xffffffff00000001 * u.toNat / 2 ^ 64)).toNat +
        (BitVec.ofNat 64 (0xffffffff * u.toNat)).toNat))
    generalize decide (2 ^ 64 ≤ (BitVec.ofNat 64 (0xffffffff00000001 * u.toNat / 2 ^ 64)).toNat +
      (BitVec.ofNat 64 (0xffffffff * u.toNat)).toNat) = c₁ at a1 a2 ⊢
    generalize decide (2 ^ 64 ≤ (BitVec.ofNat 64 (0xffffffff * u.toNat / 2 ^ 64)).toNat + u.toNat +
      c₁.toNat) = c₂ at a2 ⊢
    have z : ∀ c : Bool, (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64 (0 : BitVec 32)) +
        BitVec.setWidth 32 (BitVec.setWidth 64 (0 : BitVec 32)) +
        BitVec.setWidth 32 (BitVec.ofBool c))).toNat = c.toNat := by
      intro c; cases c <;> rfl
    rw [z]
    rw [e0, e2] at a1
    rw [e1] at a2
    have hc2 := Bool.toNat_le c₂
    omega_arith
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, RegUpd.gpr_arithFlags, hr.1, hr.2.1, hr.2.2, ite_false]

theorem pow128w : (2 : Nat) ^ 128 = 2 ^ 64 * 2 ^ 64 := Nat.pow_add 2 64 64
theorem pow320w : (2 : Nat) ^ 320 = 2 ^ 64 * (2 ^ 64 * (2 ^ 64 * (2 ^ 64 * 2 ^ 64))) := by omega_using []

/-- `d₁ … d₆ = d₁ … d₅, u (in d₆) − (d₀ + 2⁶⁴ rdx + 2¹²⁸ rax)`, if that is at most `2⁶⁶ u`. -/
theorem roundS_ok (s : State) {d0 d1 d2 d3 d4 d5 d6 : Reg}
    (hf : [d0, d1, d2, d3, d4, d5, d6, .rax, .rdx].Nodup)
    (hC : (s.gpr d0).toNat + 2 ^ 64 * (s.gpr .rdx).toNat + 2 ^ 128 * (s.gpr .rax).toNat ≤
      2 ^ 66 * (s.gpr d6).toNat) :
    WP isa (.block [.alu .sub d1 (.reg d0), .alu .sbb d2 (.reg .rdx), .alu .sbb d3 (.reg .rax),
      .alu .sbb d4 (.imm 0), .alu .sbb d5 (.imm 0), .alu .sbb d6 (.imm 0)]) s fun s' =>
      regsVal s' [d1, d2, d3, d4, d5, d6] +
          ((s.gpr d0).toNat + 2 ^ 64 * (s.gpr .rdx).toNat + 2 ^ 128 * (s.gpr .rax).toNat) =
        regsVal s [d1, d2, d3, d4, d5] + 2 ^ 320 * (s.gpr d6).toNat ∧
      Keeps [d1, d2, d3, d4, d5, d6] s s' := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hf
  obtain ⟨⟨n01, n02, n03, n04, n05, n06, a0, x0⟩, ⟨n12, n13, n14, n15, n16, a1, x1⟩, ⟨n23, n24, n25, n26, a2, x2⟩,
    ⟨n34, n35, n36, a3, x3⟩, ⟨n45, n46, a4, x4⟩, ⟨n56, a5, x5⟩, ⟨a6, x6⟩, -, -⟩ := hf
  simp only [regsVal]
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, execAlu, readSrc, Option.bind_some,
    Option.map_some, RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, RegUpd.cf_arithFlags, RegUpd.cf_setReg,
    ↓reduceIte, se0, Option.some.injEq, exists_eq_left', 
    Ne.symm n12, Ne.symm n13, Ne.symm n14, Ne.symm n15, Ne.symm n16, Ne.symm n23,
    Ne.symm n24, Ne.symm n25, Ne.symm n26, Ne.symm n34, Ne.symm n35, Ne.symm n36, Ne.symm n45, Ne.symm n46,
    Ne.symm n56, Ne.symm a1, Ne.symm a2, 
    Ne.symm x1, n12, n13, n14, n15, n16, n23, n24,
    n25, n26, n34, n35, n36, n45, n46, n56]
  refine ⟨?_, fun r hr => ?_, rfl, rfl, rfl⟩
  · generalize s.gpr d1 = x1 at *
    generalize s.gpr d2 = x2 at *
    generalize s.gpr d3 = x3 at *
    generalize s.gpr d4 = x4 at *
    generalize s.gpr d5 = x5 at *
    generalize s.gpr d0 = r at *
    generalize s.gpr .rdx = d at *
    generalize s.gpr .rax = y at *
    generalize s.gpr d6 = u at *
    obtain e1 := sub_borrow x1 r
    generalize decide (x1.toNat < r.toNat) = β1 at e1 ⊢
    obtain e2 := sbb_borrow x2 d β1
    generalize decide (x2.toNat < d.toNat + β1.toNat) = β2 at e2 ⊢
    obtain e3 := sbb_borrow x3 y β2
    generalize decide (x3.toNat < y.toNat + β2.toNat) = β3 at e3 ⊢
    obtain e4 := sbb_borrow x4 0 β3
    generalize decide (x4.toNat < (0 : BitVec 64).toNat + β3.toNat) = β4 at e4 ⊢
    obtain e5 := sbb_borrow x5 0 β4
    generalize decide (x5.toNat < (0 : BitVec 64).toNat + β4.toNat) = β5 at e5 ⊢
    obtain e6 := sbb_borrow u 0 β5
    have z : (0 : BitVec 64).toNat = 0 := rfl
    rw [z] at e4 e5 e6
    obtain k1 := (x1 - r).isLt
    obtain k2 := (x2 - d - BitVec.setWidth 64 (BitVec.ofBool β1)).isLt
    obtain k3 := (x3 - y - BitVec.setWidth 64 (BitVec.ofBool β2)).isLt
    obtain k4 := (x4 - 0 - BitVec.setWidth 64 (BitVec.ofBool β3)).isLt
    obtain k5 := (x5 - 0 - BitVec.setWidth 64 (BitVec.ofBool β4)).isLt
    obtain k6 := (u - 0 - BitVec.setWidth 64 (BitVec.ofBool β5)).isLt
    obtain q5 := Bool.toNat_le β5
    generalize (x1 - r).toNat = R1 at *
    generalize (x2 - d - BitVec.setWidth 64 (BitVec.ofBool β1)).toNat = R2 at *
    generalize (x3 - y - BitVec.setWidth 64 (BitVec.ofBool β2)).toNat = R3 at *
    generalize (x4 - 0 - BitVec.setWidth 64 (BitVec.ofBool β3)).toNat = R4 at *
    generalize (x5 - 0 - BitVec.setWidth 64 (BitVec.ofBool β4)).toNat = R5 at *
    generalize (u - 0 - BitVec.setWidth 64 (BitVec.ofBool β5)).toNat = U at *
    generalize (decide (u.toNat < 0 + β5.toNat)).toNat = D6 at *
    generalize β1.toNat = B1 at *
    generalize β2.toNat = B2 at *
    generalize β3.toNat = B3 at *
    generalize β4.toNat = B4 at *
    generalize β5.toNat = B5 at *
    generalize x1.toNat = X1 at *
    generalize x2.toNat = X2 at *
    generalize x3.toNat = X3 at *
    generalize x4.toNat = X4 at *
    generalize x5.toNat = X5 at *
    generalize r.toNat = Rb at *
    generalize d.toNat = Dd at *
    generalize y.toNat = Y at *
    generalize u.toNat = Uu at *
    obtain h5 : R1 + 2 ^ 64 * (R2 + 2 ^ 64 * (R3 + 2 ^ 64 * (R4 + 2 ^ 64 * R5))) +
        (Rb + 2 ^ 64 * Dd + 2 ^ 128 * Y) =
        X1 + 2 ^ 64 * (X2 + 2 ^ 64 * (X3 + 2 ^ 64 * (X4 + 2 ^ 64 * X5))) + 2 ^ 320 * B5 := by
      omega_using [e1, e2, e3, e4, e5]
    obtain hD6 : D6 = 0 := by omega_using [h5, e6, hC, k1, k2, k3, k4, k5, k6, q5]
    subst hD6
    rw [pow128w, pow320w] at h5 ⊢
    clear hC
    grind only
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1,
      hr.2.2.2.2.2, ite_false]

/-- P-384's prime. -/
abbrev p384 : Nat :=
  39402006196394479212279040100143613805079739270465446667948293404245721771496870329047266088258938001861606973112319

/-- A round of P-384's reduction: `d₁ … d₆` become `(T + u p) / 2⁶⁴` for the
six words `T` in `d₀ … d₅` and some word `u`. -/
theorem round7_ok (s : State) {d0 d1 d2 d3 d4 d5 d6 : Reg}
    (hf : [d0, d1, d2, d3, d4, d5, d6, .rax, .rdx].Nodup) :
    WP isa (.block (round7 d0 d1 d2 d3 d4 d5 d6)) s fun s' =>
      (∃ u, u < 2 ^ 64 ∧ 2 ^ 64 * regsVal s' [d1, d2, d3, d4, d5, d6] =
        regsVal s [d0, d1, d2, d3, d4, d5] + u * p384) ∧
      Keeps [.rax, .rdx, d0, d1, d2, d3, d4, d5, d6] s s' := by
  have hf' := hf
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hf'
  obtain ⟨⟨n01, n02, n03, n04, n05, n06, a0, x0⟩, ⟨n12, n13, n14, n15, n16, a1, x1⟩, ⟨n23, n24, n25, n26, a2, x2⟩,
    ⟨n34, n35, n36, a3, x3⟩, ⟨n45, n46, a4, x4⟩, ⟨n56, a5, x5⟩, ⟨a6, x6⟩, -, -⟩ := hf'
  rw [round7, show ([.mov d6 (.reg d0), .shift .shl d6 32, .alu .add d6 (.reg d0),
    .movImm64 .rax sparseC0, .mul d6, .mov d0 (.reg .rdx),
    .mov32 .rax (.imm sparseC1), .mul d6,
    .alu .add d0 (.reg .rax), .alu .adc .rdx (.reg d6), .mov32 .rax (.imm 0), .alu32 .adc .rax (.reg .rax),
    .alu .sub d1 (.reg d0), .alu .sbb d2 (.reg .rdx), .alu .sbb d3 (.reg .rax), .alu .sbb d4 (.imm 0),
    .alu .sbb d5 (.imm 0), .alu .sbb d6 (.imm 0)] : List Instr) =
    [.mov d6 (.reg d0), .shift .shl d6 32, .alu .add d6 (.reg d0)] ++
    ([.movImm64 .rax sparseC0, .mul d6, .mov d0 (.reg .rdx),
    .mov32 .rax (.imm sparseC1), .mul d6,
    .alu .add d0 (.reg .rax), .alu .adc .rdx (.reg d6), .mov32 .rax (.imm 0), .alu32 .adc .rax (.reg .rax)] ++
    [.alu .sub d1 (.reg d0), .alu .sbb d2 (.reg .rdx), .alu .sbb d3 (.reg .rax), .alu .sbb d4 (.imm 0),
    .alu .sbb d5 (.imm 0), .alu .sbb d6 (.imm 0)]) from rfl, WP.block_append_iff]
  refine WP.mono (roundU_ok s (Ne.symm n06)) fun s₁ ⟨e₁, k₁⟩ => ?_
  rw [WP.block_append_iff]
  have hnd : [d0, d6, Reg.rax, Reg.rdx].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨⟨n06, a0, x0⟩, ⟨a6, x6⟩, by decide⟩
  refine WP.mono (roundC_ok s₁ hnd) fun s₂ ⟨e₂, k₂⟩ => ?_
  have g₁ : ∀ q ∈ [d1, d2, d3, d4, d5], s₂.gpr q = s.gpr q := fun q hq => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals rw [k₂.1 _ (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; grind),
      k₁.1 _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; grind)]
  have hL₂ : regsVal s₂ [d1, d2, d3, d4, d5] = regsVal s [d1, d2, d3, d4, d5] := regsVal_congr g₁
  have hu₂ : s₂.gpr d6 = s₁.gpr d6 := k₂.1 _ (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; grind)
  generalize hU : (s₁.gpr d6).toNat = U at e₁ e₂
  generalize hx : (s.gpr d0).toNat = x at e₁
  have hUlt : U < 2 ^ 64 := hU ▸ (s₁.gpr d6).isLt
  have hx64 : x < 2 ^ 64 := hx ▸ (s.gpr d0).isLt
  have hlow : U * 0xffffffff00000001 % 2 ^ 64 = x := by omega_using [e₁, hx64]
  rw [hlow] at e₂
  generalize hC : (s₂.gpr d0).toNat + 2 ^ 64 * (s₂.gpr .rdx).toNat + 2 ^ 128 * (s₂.gpr .rax).toNat = C at e₂
  have hTv : regsVal s [d0, d1, d2, d3, d4, d5] = x + 2 ^ 64 * regsVal s [d1, d2, d3, d4, d5] := by
    rw [regsVal, hx]
  have hU₂ : (s₂.gpr d6).toNat = U := by rw [hu₂, hU]
  refine WP.mono (roundS_ok s₂ hf (by omega_using [e₂, hC, hU₂])) fun s₃ ⟨e₃, k₃⟩ =>
    ⟨⟨U, hUlt, ?_⟩, ((k₁.mono (by simp)).trans (k₂.mono (by simp))).trans (k₃.mono (by simp))⟩
  rw [hTv]
  unfold p384
  omega_using [e₂, e₃, hL₂, hC, hU₂]

end VG.Proof.P384.X86_64.Pairs
