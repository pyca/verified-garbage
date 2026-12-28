module

public import VerifiedGarbage.Impl.P384.X86_64.Pairs
public import VerifiedGarbage.Proof.Mont.X86_64.Words
public import VerifiedGarbage.Impl.X86_64Scal
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.GetElem
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Mont.X86_64.Row
public import VerifiedGarbage.Proof.Mont.X86_64.Csub
import VerifiedGarbage.Proof.Framework.X86_64.VecKeep

-- separate module: the products' columns and reductions, which build alongside the selection's proofs (`PairSel`)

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
  rw [ea_ix hs.rdi hr, State.load64, ite_eq_left ((hs.wr.append _).inRegions (hs.contains h (by decide)))]

theorem readSrc_ix {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) {r : Reg} {c d : Nat}
    (hr : s.gpr r = BitVec.ofNat 64 c) (h : c + d + 8 ≤ size) :
    readSrc s (.mem (ix r d)) = some (word s.mem base (c + d)) := load_ix hs hr h

theorem store_ix {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) {r : Reg} {c d : Nat}
    (hr : s.gpr r = BitVec.ofNat 64 c) (h : c + d + 8 ≤ size) (v : BitVec 64) :
    s.store64 (s.ea (ix r d)) v = some { s with mem := s.mem.writeW (off base (c + d)) v } := by
  rw [ea_ix hs.rdi hr, State.store64, ite_eq_left (hs.wr.inRegions (hs.contains h (by decide)))]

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
      (∀ r, r ≠ cAcc c 0 → s'.gpr r = s.gpr r) ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧ s'.gpr (cAcc c 0) = 0 := by
  have hok := accs_nodup c
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hok
  obtain ⟨⟨h01, h02, -, -, -⟩, ⟨h12, -, -, -⟩, -, -⟩ := hok
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, execAlu32, store_sc hs ht, readSrc32,
    Option.bind_some, State.setReg32, Option.some.injEq, exists_eq_left']
  refine ⟨rfl, ?_, fun r hr => ?_, rfl, rfl, ?_⟩
  · rw [accs_succ]
    simp only [accs, regsVal, RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, ite_true, Ne.symm h01,
      Ne.symm h02, ite_false, Nat.mul_zero, Nat.add_zero, BitVec.xor_self]
    rfl
  · simp only [RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, hr, ite_false]
  · simp only [RegUpd.gpr_setReg, ite_true, BitVec.xor_self]
    rfl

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
      Fr [.rax, .rdx, .rcx, .r8, .r9] base (at8 (dst c)) s s' ∧ s'.gpr (cAcc c 0) = 0 := by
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
  refine WP.mono (colEnd_ok hs₁ c hd) fun s₂ ⟨m₂, e₂, g₂, rd₂, wr₂, z₂⟩ => ⟨?_, ?_, ?_, z₂⟩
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
def hsm (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => hsm f n + 2 ^ (64 * n) * f n

theorem hsm_congr {f g : Nat → Nat} : ∀ {n : Nat}, (∀ c < n, f c = g c) → hsm f n = hsm g n
  | 0, _ => rfl
  | n + 1, h => by rw [hsm, hsm, hsm_congr fun c hc => h c (by omega_using [hc]), h n (by omega_using [])]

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
    (hxr : ∀ r ∈ exRegs, r ≠ ra ∧ r ≠ rb ∧ r ≠ .rdi)
    (hQ : ∀ c < 12, ∀ s s', Q c s → Fr [.rax, .rdx, .rcx, .r8, .r9] base (at8 (dst c)) s s' → s'.xmm = s.xmm →
      Q c s')
    (hex : ∀ c < 12, ∀ s, Scr s base size → Q c s → s.gpr (cAcc c 0) = 0 →
      WP isa (.block (ex c)) s fun s' => Q (c + 1) s' ∧ Fr exRegs base W s s' ∧
        regsVal s' (accs (c + 1)) = regsVal s (accs (c + 1))) :
    ∀ n ≤ 12, ∀ s, Scr s base size → s.gpr ra = BitVec.ofNat 64 a → s.gpr rb = BitVec.ofNat 64 b →
      Ops s.mem base a b A B → regsVal s (accs 0) = 0 → Q 0 s →
      WP isa (.block ((List.range n).flatMap fun c => col ra rb ts dst c ++ ex c)) s fun s' =>
        Q n s' ∧ Fr (([.rax, .rdx, .rcx, .r8, .r9] : List Reg) ++ exRegs) base (fun y => (∃ c < n, at8 (dst c) y) ∨ W y) s s' ∧
        regsVal s' (accs n) < 2 ^ 130 ∧
        hsm (fun c => (word s'.mem base (dst c)).toNat) n + 2 ^ (64 * n) * regsVal s' (accs n) =
          hsm (fun c => cs A B (ts c)) n
  | 0, _, s, _, _, _, _, h0, hq => WP.block_nil ⟨hq, Fr.refl _ _ _ _, by rw [h0]; decide, by simp [hsm, h0]⟩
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
      · exact (hxr ra h).1 rfl
    have nrb : rb ∉ [.rax, .rdx, .rcx, .r8, .r9] ++ exRegs := fun h => by
      rcases List.mem_append.mp h with h | h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with h | h | h | h | h
        exacts [hrb' h, hrb''.2.1 h, hrb''.1 (by simp [h]), hrb''.1 (by simp [h]), hrb''.1 (by simp [h])]
      · exact (hxr rb h).2.1 rfl
    have nrdi : Reg.rdi ∉ [.rax, .rdx, .rcx, .r8, .r9] ++ exRegs := fun h => by
      rcases List.mem_append.mp h with h | h
      · revert h; decide
      · exact (hxr _ h).2.2 rfl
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
      fun s₂ ⟨⟨e₂, acc₂, f₂, z₂⟩, x₂, _⟩ => ?_
    have hs₂ := f₂.scr hs₁ (by decide)
    refine WP.mono (hex n (by omega_using [hn]) s₂ hs₂ (hQ n (by omega_using [hn]) s₁ s₂ q₁ f₂ x₂) z₂)
      fun s₃ ⟨q₃, f₃, hacc⟩ => ⟨q₃, ?_, ?_, ?_⟩
    · refine ((f₁.mono (fun r hr => hr) fun y hy => ?_).trans (f₂.mono (fun r hr => List.mem_append_left _ hr)
        fun y hy => ?_)).trans (f₃.mono (fun r hr => List.mem_append_right _ hr) fun y hy => ?_)
      · rcases hy with ⟨c, hc, h⟩ | h
        · exact .inl ⟨c, by omega_using [hc], h⟩
        · exact .inr h
      · exact .inl ⟨n, by omega_using [], hy⟩
      · exact .inr hy
    · rw [hacc]; exact acc₂
    · have hw3 : ∀ c < n + 1, word s₃.mem base (dst c) = word s₂.mem base (dst c) := fun c hc =>
        f₃.word (fun k hk hw => (hL.lW _ hw).2.2 c (by omega_using [hc, hn]) ⟨by omega_using [], by omega_using [hk]⟩)
          (by have := hL.ldst c (by omega_using [hc, hn]); omega_using [this, hnw])
      have hw2 : ∀ c < n, word s₂.mem base (dst c) = word s₁.mem base (dst c) := fun c hc =>
        f₂.word (fun k hk hw => by
          unfold at8 at hw
          have := hL.ldd c (by omega_using [hc, hn]) n (by omega_using [hn]) (by omega_using [hc])
          omega_using [this, hw, hk]) (by have := hL.ldst c (by omega_using [hc, hn]); omega_using [this, hnw])
      rw [hacc, hsm, hsm_congr (g := fun c => (word s₁.mem base (dst c)).toNat) (fun c hc => by
        rw [hw3 c (by omega_using [hc]), hw2 c hc]), hw3 n (by omega_using []), hsm, ← e₁]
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
theorem hsm_mul (A B : Nat → Nat) : hsm (fun c => cs A B (mulTerms c)) 12 = hsm A 6 * hsm B 6 := by
  simp only [hsm, cs, mulTerms, tw, List.range, List.range.loop, List.filter_cons, List.filter_nil,
    decide_eq_true_eq, Nat.reduceLeDiff, Nat.reduceLT, Nat.reduceSub, and_true, and_false,
    ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, Nat.zero_add,
    Bool.false_eq_true, Nat.one_mul, pow64k]
  generalize 2 ^ 64 = X
  grind

/-- The square's twelve columns: `a²`. -/
theorem hsm_sqr (A : Nat → Nat) : hsm (fun c => cs A A (sqrTerms c)) 12 = hsm A 6 * hsm A 6 := by
  simp only [hsm, pow64k]
  simp only [cs, sqrTerms, tw, List.range, List.range.loop, List.filter_cons, List.filter_nil,
    decide_eq_true_eq, Nat.reduceLT, Nat.reduceSub, Nat.reduceMul, Nat.reduceMod,
    Nat.reduceDiv, and_true, and_false, ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append, Nat.add_zero, Nat.zero_add,
    Bool.false_eq_true, Nat.one_mul]
  generalize 2 ^ 64 = X
  grind

/-! ## A round of the reduction -/

/-- `d₀ = u = d₀ (2³² + 1) mod 2⁶⁴`, through `t`. -/
theorem roundU6_ok (s : State) {t d0 : Reg} (h : t ≠ d0) :
    WP isa (.block [.mov t (.reg d0), .shift .shl t 32, .alu .add d0 (.reg t)]) s fun s' =>
      (s'.gpr d0).toNat = (s.gpr d0).toNat * (2 ^ 32 + 1) % 2 ^ 64 ∧ Keeps [t, d0] s s' := by
  have hs : 1 ≤ 32 ∧ 32 ≤ 63 := by decide
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, execShift, execAlu, readSrc, hs, and_self,
    ↓reduceIte, Option.bind_some, Option.map_some, RegUpd.gpr_setReg, RegUpd.gpr_setFlags,
    Ne.symm h, Option.some.injEq, exists_eq_left']
  refine ⟨?_, fun r hr => ?_, rfl, rfl, rfl⟩
  · generalize s.gpr d0 = x
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.add_mod_mod, Nat.mul_add, Nat.mul_one,
      Nat.add_comm]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, RegUpd.gpr_arithFlags, hr.1, hr.2, ite_false]

/-- `xor r, r`. -/
theorem xorSelf_ok (s : State) (r : Reg) :
    WP isa (.block [.alu32 .xor r (.reg r)]) s fun s' => s'.gpr r = 0 ∧ Keeps [r] s s' := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, RegUpd.execAlu32_xor_self, State.setReg32,
    Option.some.injEq, exists_eq_left', RegUpd.gpr_setReg_self]
  refine ⟨rfl, fun q hq => ?_, rfl, rfl, rfl⟩
  simp only [List.mem_singleton] at hq
  simp only [RegUpd.gpr_setReg_of_ne _ _ hq, RegUpd.gpr_arithFlags]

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

/-- A round of P-384's reduction through `t`: `d₁ … d₅, d₀` become `(T + u p) / 2⁶⁴` for the
six words `T` in `d₀ … d₅` and some word `u`; `t` is cleared. -/
theorem round6_ok (s : State) {t d0 d1 d2 d3 d4 d5 : Reg}
    (hf : [t, d1, d2, d3, d4, d5, d0, .rax, .rdx].Nodup) :
    WP isa (.block (round6 t d0 d1 d2 d3 d4 d5)) s fun s' =>
      (∃ u, u < 2 ^ 64 ∧ 2 ^ 64 * regsVal s' [d1, d2, d3, d4, d5, d0] =
        regsVal s [d0, d1, d2, d3, d4, d5] + u * p384) ∧ s'.gpr t = 0 ∧
      Keeps [.rax, .rdx, t, d0, d1, d2, d3, d4, d5] s s' := by
  have hf' := hf
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hf'
  obtain ⟨⟨n01, n02, n03, n04, n05, n06, a0, x0⟩, ⟨n12, n13, n14, n15, n16, a1, x1⟩, ⟨n23, n24, n25, n26, a2, x2⟩,
    ⟨n34, n35, n36, a3, x3⟩, ⟨n45, n46, a4, x4⟩, ⟨n56, a5, x5⟩, ⟨a6, x6⟩, -, -⟩ := hf'
  rw [round6, show ([.mov t (.reg d0), .shift .shl t 32, .alu .add d0 (.reg t),
    .movImm64 .rax sparseC0, .mul d0, .mov t (.reg .rdx),
    .mov32 .rax (.imm sparseC1), .mul d0,
    .alu .add t (.reg .rax), .alu .adc .rdx (.reg d0), .mov32 .rax (.imm 0), .alu32 .adc .rax (.reg .rax),
    .alu .sub d1 (.reg t), .alu .sbb d2 (.reg .rdx), .alu .sbb d3 (.reg .rax), .alu .sbb d4 (.imm 0),
    .alu .sbb d5 (.imm 0), .alu .sbb d0 (.imm 0), .alu32 .xor t (.reg t)] : List Instr) =
    [.mov t (.reg d0), .shift .shl t 32, .alu .add d0 (.reg t)] ++
    ([.movImm64 .rax sparseC0, .mul d0, .mov t (.reg .rdx),
    .mov32 .rax (.imm sparseC1), .mul d0,
    .alu .add t (.reg .rax), .alu .adc .rdx (.reg d0), .mov32 .rax (.imm 0), .alu32 .adc .rax (.reg .rax)] ++
    ([.alu .sub d1 (.reg t), .alu .sbb d2 (.reg .rdx), .alu .sbb d3 (.reg .rax), .alu .sbb d4 (.imm 0),
    .alu .sbb d5 (.imm 0), .alu .sbb d0 (.imm 0)] ++ [.alu32 .xor t (.reg t)])) from rfl, WP.block_append_iff]
  refine WP.mono (roundU6_ok s n06) fun s₁ ⟨e₁, k₁⟩ => ?_
  rw [WP.block_append_iff]
  have hnd : [t, d0, Reg.rax, Reg.rdx].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨⟨n06, a0, x0⟩, ⟨a6, x6⟩, by decide⟩
  refine WP.mono (roundC_ok s₁ hnd) fun s₂ ⟨e₂, k₂⟩ => ?_
  have g₁ : ∀ q ∈ [d1, d2, d3, d4, d5], s₂.gpr q = s.gpr q := fun q hq => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals rw [k₂.1 _ (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; grind),
      k₁.1 _ (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; grind)]
  have hL₂ : regsVal s₂ [d1, d2, d3, d4, d5] = regsVal s [d1, d2, d3, d4, d5] := regsVal_congr g₁
  have hu₂ : s₂.gpr d0 = s₁.gpr d0 := k₂.1 _ (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; grind)
  generalize hU : (s₁.gpr d0).toNat = U at e₁ e₂
  generalize hx : (s.gpr d0).toNat = x at e₁
  have hUlt : U < 2 ^ 64 := hU ▸ (s₁.gpr d0).isLt
  have hx64 : x < 2 ^ 64 := hx ▸ (s.gpr d0).isLt
  have hlow : U * 0xffffffff00000001 % 2 ^ 64 = x := by omega_using [e₁, hx64]
  rw [hlow] at e₂
  generalize hC : (s₂.gpr t).toNat + 2 ^ 64 * (s₂.gpr .rdx).toNat + 2 ^ 128 * (s₂.gpr .rax).toNat = C at e₂
  have hTv : regsVal s [d0, d1, d2, d3, d4, d5] = x + 2 ^ 64 * regsVal s [d1, d2, d3, d4, d5] := by
    rw [regsVal, hx]
  have hU₂ : (s₂.gpr d0).toNat = U := by rw [hu₂, hU]
  rw [WP.block_append_iff]
  refine WP.mono (roundS_ok s₂ hf (by omega_using [e₂, hC, hU₂])) fun s₃ ⟨e₃, k₃⟩ => ?_
  refine WP.mono (xorSelf_ok s₃ t) fun s₄ ⟨z₄, k₄⟩ =>
    ⟨⟨U, hUlt, ?_⟩, z₄, (((k₁.mono (by simp)).trans (k₂.mono (by simp))).trans (k₃.mono (by simp))).trans
      (k₄.mono (by simp))⟩
  have h43 : regsVal s₄ [d1, d2, d3, d4, d5, d0] = regsVal s₃ [d1, d2, d3, d4, d5, d0] := regsVal_congr fun q hq =>
    k₄.1 q (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq ⊢
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [Ne.symm n01, Ne.symm n02, Ne.symm n03, Ne.symm n04, Ne.symm n05, Ne.symm n06])
  rw [h43, hTv]
  unfold p384
  omega_using [e₂, e₃, hL₂, hC, hU₂]

/-! ## Loads, stores and carry chains (registers other than `rdi`) -/

/-- Distinct registers, none `rdi`. -/
def Fr6 (ts : List Reg) : Prop := ts.Nodup ∧ Reg.rdi ∉ ts

theorem pLoads_ok {size : Nat} : ∀ (ts : List Reg) {s : State} {base : Addr} {a : Nat},
    Scr s base size → a + 8 * ts.length ≤ size → Fr6 ts →
    WP isa (.block (loads ts a)) s fun s' =>
      regsVal s' ts = wordsVal s.mem base a ts.length ∧ Keeps ts s s'
  | [], s, _, _, _, _, _ => WP.block_nil ⟨rfl, fun _ _ => rfl, rfl, rfl, rfl⟩
  | t :: ts, s, base, a, hs, ha, hf => by
    simp only [List.length_cons] at ha
    rw [loads, ← List.singleton_append, WP.block_append_iff]
    refine WP.mono (show WP isa (.block [.mov t (.mem (sc a))]) s
        (fun s₁ => s₁.gpr t = word s.mem base a ∧ Keeps [t] s s₁) by
      apply WP.of_runBlock
      simp only [runBlock_cons, runStep_some, runBlock_nil, exec, readSrc_sc hs (d := a) (by omega_arith),
        Option.map_some, RegUpd.gpr_setReg, ite_true, Option.some.injEq, exists_eq_left']
      refine ⟨trivial, fun r hr => ?_, rfl, rfl, rfl⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      simp only [RegUpd.gpr_setReg, hr, ite_false]) fun s₁ ⟨e₁, k₁⟩ => ?_
    have hs₁ := hs.of_keeps k₁ (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]; exact fun h => hf.2 (h ▸ List.mem_cons_self ..))
    refine WP.mono (pLoads_ok ts hs₁ (a := a + 8) (by omega_arith) ⟨(List.nodup_cons.mp hf.1).2, fun h => hf.2 (List.mem_cons_of_mem _ h)⟩) fun s₂ ⟨e₂, k₂⟩ => ?_
    have ht : s₂.gpr t = s₁.gpr t := k₂.1 t (List.nodup_cons.mp hf.1).1
    refine ⟨?_, (k₁.mono (by sub_regs)).trans (k₂.mono (by sub_regs))⟩
    rw [List.length_cons, regsVal, wordsVal, ht, e₁, e₂, k₁.2.1]

theorem pStores_ok {size : Nat} : ∀ (ts : List Reg) {s : State} {base : Addr} {o : Nat},
    Scr s base size → o + 8 * ts.length ≤ size → ts.Nodup →
    WP isa (.block (stores ts o)) s fun s' =>
      wordsVal s'.mem base o ts.length = regsVal s ts ∧ KeepRegs [] s s' ∧
      Outside base o (8 * ts.length) s.mem s'.mem
  | [], s, _, _, _, _, _ => WP.block_nil ⟨rfl, ⟨fun _ _ => rfl, rfl, rfl⟩, Outside.refl _ _ _ _⟩
  | t :: ts, s, base, o, hs, ho, hd => by
    have hn := hs.nowrap
    simp only [List.length_cons] at ho
    rw [stores, ← List.singleton_append, WP.block_append_iff]
    refine WP.mono (show WP isa (.block [.store (sc o) t]) s
        (fun s₁ => s₁.mem = s.mem.writeW (off base o) (s.gpr t) ∧ KeepRegs [] s s₁ ∧
          s₁.gpr = s.gpr) by
      apply WP.of_runBlock
      simp only [runBlock_cons, runStep_some, runBlock_nil, exec, store_sc hs (d := o) (by omega_arith),
        Option.some.injEq, exists_eq_left']
      exact ⟨trivial, ⟨fun _ _ => rfl, rfl, rfl⟩, trivial⟩)
      fun s₁ ⟨m₁, k₁, g₁⟩ => ?_
    have hs₁ := hs.of_keepRegs k₁ (by simp)
    have O₁ : Outside base o 8 s.mem s₁.mem := by rw [m₁]; exact writeW_outside _ _ _ (by omega_arith)
    refine WP.mono (pStores_ok ts hs₁ (o := o + 8) (by omega_arith) (List.nodup_cons.mp hd).2)
      fun s₂ ⟨e₂, k₂, O₂⟩ => ?_
    refine ⟨?_, k₁.trans k₂, fun x hx => ?_⟩
    · rw [List.length_cons, wordsVal, O₂.word (by omega_arith) (by omega_arith), m₁, word_writeW_self, e₂, regsVal,
        regsVal_congr (s := s) fun q _ => congrFun g₁ q]
    · simp only [List.length_cons] at hx
      rw [O₂ x (by omega_arith), O₁ x (by omega_arith)]

/-- `ts += [b] + c`, `adc` throughout, with the carry `c` in and out. -/
theorem pChainAdc_ok {size : Nat} : ∀ (ts : List Reg) {s : State} {base : Addr} {b : Nat} {c : Bool},
    Scr s base size → s.cf = some c → b + 8 * ts.length ≤ size → Fr6 ts →
    WP isa (.block (chain .adc .adc ts b)) s fun s' => ∃ c' : Bool, s'.cf = some c' ∧
      regsVal s' ts + 2 ^ (64 * ts.length) * c'.toNat =
        regsVal s ts + wordsVal s.mem base b ts.length + c.toNat ∧ Keeps ts s s'
  | [], s, _, _, c, _, hc, _, _ => WP.block_nil ⟨c, hc, by simp [regsVal, wordsVal],
      fun _ _ => rfl, rfl, rfl, rfl⟩
  | t :: ts, s, base, b, c, hs, hc, hb, hf => by
    simp only [List.length_cons] at hb
    rw [chain, ← List.singleton_append, WP.block_append_iff]
    refine WP.mono (show WP isa (.block [.alu .adc t (.mem (sc b))]) s (fun s₁ =>
        (s₁.gpr t).toNat + 2 ^ 64 * (decide (2 ^ 64 ≤ (s.gpr t).toNat + (word s.mem base b).toNat +
          c.toNat)).toNat = (s.gpr t).toNat + (word s.mem base b).toNat + c.toNat ∧
        s₁.cf = some (decide (2 ^ 64 ≤ (s.gpr t).toNat + (word s.mem base b).toNat + c.toNat)) ∧
        Keeps [t] s s₁) by
      apply WP.of_runBlock
      simp only [runBlock_cons, runStep_some, runBlock_nil, exec, execAlu,
        readSrc_sc hs (d := b) (by omega_arith), Option.bind_some, Option.map_some, hc, RegUpd.gpr_setReg,
        RegUpd.cf_setReg, RegUpd.cf_arithFlags, ite_true, Option.some.injEq, exists_eq_left']
      refine ⟨adc_carry _ _ _, trivial, fun r hr => ?_, rfl, rfl, rfl⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      simp only [RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, hr, ite_false]) fun s₁ ⟨e₁, c₁, k₁⟩ => ?_
    have hs₁ := hs.of_keeps k₁ (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]; exact fun h => hf.2 (h ▸ List.mem_cons_self ..))
    refine WP.mono (pChainAdc_ok ts hs₁ c₁ (b := b + 8) (by omega_arith) ⟨(List.nodup_cons.mp hf.1).2, fun h => hf.2 (List.mem_cons_of_mem _ h)⟩) fun s₂ ⟨c', c₂, e₂, k₂⟩ => ?_
    have ht : s₂.gpr t = s₁.gpr t := k₂.1 t (List.nodup_cons.mp hf.1).1
    have hR : regsVal s₁ ts = regsVal s ts := regsVal_congr fun q hq => k₁.1 q (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]; exact fun h => (List.nodup_cons.mp hf.1).1 (h ▸ hq))
    rw [hR, k₁.2.1] at e₂
    refine ⟨c', c₂, ?_, (k₁.mono (by sub_regs)).trans (k₂.mono (by sub_regs))⟩
    simp only [regsVal, wordsVal, List.length_cons, pow64_succ, ht]
    rw [Nat.mul_assoc]
    omega_arith

/-- `ts += [b]`, with the carry out. -/
theorem pChainAdd_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) {t : Reg}
    {ts : List Reg} {b : Nat} (hb : b + 8 * (t :: ts).length ≤ size) (hf : Fr6 (t :: ts)) :
    WP isa (.block (chain .add .adc (t :: ts) b)) s fun s' => ∃ c' : Bool, s'.cf = some c' ∧
      regsVal s' (t :: ts) + 2 ^ (64 * (t :: ts).length) * c'.toNat =
        regsVal s (t :: ts) + wordsVal s.mem base b (t :: ts).length ∧ Keeps (t :: ts) s s' := by
  simp only [List.length_cons] at hb ⊢
  rw [chain, ← List.singleton_append, WP.block_append_iff]
  refine WP.mono (show WP isa (.block [.alu .add t (.mem (sc b))]) s (fun s₁ =>
      (s₁.gpr t).toNat + 2 ^ 64 * (decide (2 ^ 64 ≤ (s.gpr t).toNat +
        (word s.mem base b).toNat)).toNat = (s.gpr t).toNat + (word s.mem base b).toNat ∧
      s₁.cf = some (decide (2 ^ 64 ≤ (s.gpr t).toNat + (word s.mem base b).toNat)) ∧
      Keeps [t] s s₁) by
    apply WP.of_runBlock
    simp only [runBlock_cons, runStep_some, runBlock_nil, exec, execAlu,
      readSrc_sc hs (d := b) (by omega_arith), Option.bind_some, RegUpd.gpr_setReg,
      RegUpd.cf_setReg, RegUpd.cf_arithFlags, ite_true, Option.some.injEq, exists_eq_left']
    refine ⟨add_carry _ _, trivial, fun r hr => ?_, rfl, rfl, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    simp only [RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, hr, ite_false]) fun s₁ ⟨e₁, c₁, k₁⟩ => ?_
  have hs₁ := hs.of_keeps k₁ (by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; exact fun h => hf.2 (h ▸ List.mem_cons_self ..))
  refine WP.mono (pChainAdc_ok ts hs₁ c₁ (b := b + 8) (by omega_arith) ⟨(List.nodup_cons.mp hf.1).2, fun h => hf.2 (List.mem_cons_of_mem _ h)⟩) fun s₂ ⟨c', c₂, e₂, k₂⟩ => ?_
  have ht : s₂.gpr t = s₁.gpr t := k₂.1 t (List.nodup_cons.mp hf.1).1
  have hR : regsVal s₁ ts = regsVal s ts := regsVal_congr fun q hq => k₁.1 q (by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; exact fun h => (List.nodup_cons.mp hf.1).1 (h ▸ hq))
  rw [hR, k₁.2.1] at e₂
  refine ⟨c', c₂, ?_, (k₁.mono (by sub_regs)).trans (k₂.mono (by sub_regs))⟩
  simp only [regsVal, wordsVal, pow64_succ, ht]
  rw [Nat.mul_assoc]
  omega_arith

/-- `ts -= [b] + c`, `sbb` throughout, with the borrow `c` in and out. -/
theorem pChainSbb_ok {size : Nat} : ∀ (ts : List Reg) {s : State} {base : Addr} {b : Nat} {c : Bool},
    Scr s base size → s.cf = some c → b + 8 * ts.length ≤ size → Fr6 ts →
    WP isa (.block (chain .sbb .sbb ts b)) s fun s' => ∃ c' : Bool, s'.cf = some c' ∧
      regsVal s' ts + wordsVal s.mem base b ts.length + c.toNat =
        regsVal s ts + 2 ^ (64 * ts.length) * c'.toNat ∧ Keeps ts s s'
  | [], s, _, _, c, _, hc, _, _ => WP.block_nil ⟨c, hc, by simp [regsVal, wordsVal],
      fun _ _ => rfl, rfl, rfl, rfl⟩
  | t :: ts, s, base, b, c, hs, hc, hb, hf => by
    simp only [List.length_cons] at hb
    rw [chain, ← List.singleton_append, WP.block_append_iff]
    refine WP.mono (show WP isa (.block [.alu .sbb t (.mem (sc b))]) s (fun s₁ =>
        (s₁.gpr t).toNat + (word s.mem base b).toNat + c.toNat = (s.gpr t).toNat +
          2 ^ 64 * (decide ((s.gpr t).toNat < (word s.mem base b).toNat + c.toNat)).toNat ∧
        s₁.cf = some (decide ((s.gpr t).toNat < (word s.mem base b).toNat + c.toNat)) ∧
        Keeps [t] s s₁) by
      apply WP.of_runBlock
      simp only [runBlock_cons, runStep_some, runBlock_nil, exec, execAlu,
        readSrc_sc hs (d := b) (by omega_arith), Option.bind_some, Option.map_some, hc, RegUpd.gpr_setReg,
        RegUpd.cf_setReg, RegUpd.cf_arithFlags, ite_true, Option.some.injEq, exists_eq_left']
      refine ⟨?_, trivial, fun r hr => ?_, rfl, rfl, rfl⟩
      · have := sbb_borrow (s.gpr t) (word s.mem base b) c
        omega_arith
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        simp only [RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, hr, ite_false]) fun s₁ ⟨e₁, c₁, k₁⟩ => ?_
    have hs₁ := hs.of_keeps k₁ (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]; exact fun h => hf.2 (h ▸ List.mem_cons_self ..))
    refine WP.mono (pChainSbb_ok ts hs₁ c₁ (b := b + 8) (by omega_arith) ⟨(List.nodup_cons.mp hf.1).2, fun h => hf.2 (List.mem_cons_of_mem _ h)⟩) fun s₂ ⟨c', c₂, e₂, k₂⟩ => ?_
    have ht : s₂.gpr t = s₁.gpr t := k₂.1 t (List.nodup_cons.mp hf.1).1
    have hR : regsVal s₁ ts = regsVal s ts := regsVal_congr fun q hq => k₁.1 q (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]; exact fun h => (List.nodup_cons.mp hf.1).1 (h ▸ hq))
    rw [hR, k₁.2.1] at e₂
    refine ⟨c', c₂, ?_, (k₁.mono (by sub_regs)).trans (k₂.mono (by sub_regs))⟩
    simp only [regsVal, wordsVal, List.length_cons, pow64_succ, ht]
    rw [Nat.mul_assoc]
    omega_arith

/-- `ts -= [b]`, with the borrow out. -/
theorem pChainSub_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) {t : Reg}
    {ts : List Reg} {b : Nat} (hb : b + 8 * (t :: ts).length ≤ size) (hf : Fr6 (t :: ts)) :
    WP isa (.block (chain .sub .sbb (t :: ts) b)) s fun s' => ∃ c' : Bool, s'.cf = some c' ∧
      regsVal s' (t :: ts) + wordsVal s.mem base b (t :: ts).length =
        regsVal s (t :: ts) + 2 ^ (64 * (t :: ts).length) * c'.toNat ∧ Keeps (t :: ts) s s' := by
  simp only [List.length_cons] at hb ⊢
  rw [chain, ← List.singleton_append, WP.block_append_iff]
  refine WP.mono (show WP isa (.block [.alu .sub t (.mem (sc b))]) s (fun s₁ =>
      (s₁.gpr t).toNat + (word s.mem base b).toNat = (s.gpr t).toNat +
        2 ^ 64 * (decide ((s.gpr t).toNat < (word s.mem base b).toNat)).toNat ∧
      s₁.cf = some (decide ((s.gpr t).toNat < (word s.mem base b).toNat)) ∧
      Keeps [t] s s₁) by
    apply WP.of_runBlock
    simp only [runBlock_cons, runStep_some, runBlock_nil, exec, execAlu,
      readSrc_sc hs (d := b) (by omega_arith), Option.bind_some, RegUpd.gpr_setReg,
      RegUpd.cf_setReg, RegUpd.cf_arithFlags, ite_true, Option.some.injEq, exists_eq_left']
    refine ⟨sub_borrow _ _, trivial, fun r hr => ?_, rfl, rfl, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    simp only [RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, hr, ite_false]) fun s₁ ⟨e₁, c₁, k₁⟩ => ?_
  have hs₁ := hs.of_keeps k₁ (by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; exact fun h => hf.2 (h ▸ List.mem_cons_self ..))
  refine WP.mono (pChainSbb_ok ts hs₁ c₁ (b := b + 8) (by omega_arith) ⟨(List.nodup_cons.mp hf.1).2, fun h => hf.2 (List.mem_cons_of_mem _ h)⟩) fun s₂ ⟨c', c₂, e₂, k₂⟩ => ?_
  have ht : s₂.gpr t = s₁.gpr t := k₂.1 t (List.nodup_cons.mp hf.1).1
  have hR : regsVal s₁ ts = regsVal s ts := regsVal_congr fun q hq => k₁.1 q (by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; exact fun h => (List.nodup_cons.mp hf.1).1 (h ▸ hq))
  rw [hR, k₁.2.1] at e₂
  refine ⟨c', c₂, ?_, (k₁.mono (by sub_regs)).trans (k₂.mono (by sub_regs))⟩
  simp only [regsVal, wordsVal, pow64_succ, ht]
  rw [Nat.mul_assoc]
  omega_arith

/-! ## The reduction's rounds -/

/-- The six registers of round `k`'s window. -/
def wins (k : Nat) : List Reg := (List.range 6).map fun j => win6 (k + j)

/-- Every register of the windows. -/
abbrev winRegs : List Reg := [.rbx, .rsi, .r10, .r11, .r12, .r13]

theorem wins_eq (k : Nat) : wins k = [win6 k, win6 (k + 1), win6 (k + 2), win6 (k + 3), win6 (k + 4), win6 (k + 5)] := by
  simp only [wins, List.range, List.range.loop, List.map_cons, List.map_nil, Nat.add_zero]

theorem win6_mem (k : Nat) : win6 k ∈ winRegs := by
  unfold win6
  have h : k % 6 < 6 := Nat.mod_lt _ (by decide)
  generalize k % 6 = i at h
  revert i; decide

theorem win6_add6 (k : Nat) : win6 (k + 6) = win6 k := by
  unfold win6; rw [Nat.add_mod_right]

theorem win_nodup : ∀ k < 6, [win6 (k + 1), win6 (k + 2), win6 (k + 3), win6 (k + 4), win6 (k + 5), win6 k,
    .rax, .rdx].Nodup := by decide

theorem wins0 : wins 0 = lowRegs := by decide
theorem wins6 : wins 6 = hiRegs := by decide

/-- After `k` rounds on the low half `T`: `2^(64 k) W = T + U p`. -/
def RedSt (T k : Nat) (s : State) : Prop :=
  ∃ U, U < 2 ^ (64 * k) ∧ 2 ^ (64 * k) * regsVal s (wins k) = T + U * p384

theorem redStep_ok (s : State) {T k : Nat} (hk : k < 6) {t : Reg} (ht : t ∉ winRegs ∧ t ≠ .rax ∧ t ≠ .rdx)
    (h : RedSt T k s) :
    WP isa (.block (roundW t k)) s fun s' => RedSt T (k + 1) s' ∧ s'.gpr t = 0 ∧
      Keeps (.rax :: .rdx :: t :: winRegs) s s' := by
  have hnd : [t, win6 (k + 1), win6 (k + 2), win6 (k + 3), win6 (k + 4), win6 (k + 5), win6 k, .rax, .rdx].Nodup := by
    refine List.nodup_cons.mpr ⟨fun hm => ?_, win_nodup k hk⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h | h | h | h | h | h | h | h
    all_goals first | exact ht.2.1 h | exact ht.2.2 h | exact ht.1 (h ▸ win6_mem _)
  refine WP.mono (round6_ok s hnd) fun s' ⟨⟨u, hu, e⟩, z, kk⟩ => ⟨?_, z, kk.mono fun r hr => ?_⟩
  · obtain ⟨U, hU, eU⟩ := h
    unfold RedSt
    rw [wins_eq] at eU ⊢
    refine ⟨U + 2 ^ (64 * k) * u, ?_, ?_⟩
    · rw [show 64 * (k + 1) = 64 * k + 64 by omega_using [], Nat.pow_add]
      have := Nat.mul_le_mul_left (2 ^ (64 * k)) (show u + 1 ≤ 2 ^ 64 by omega_using [hu])
      rw [Nat.mul_add, Nat.mul_one] at this
      omega_using [this, hU]
    · rw [show 64 * (k + 1) = 64 * k + 64 by omega_using [], Nat.pow_add, Nat.mul_assoc,
        show k + 1 + 1 = k + 2 by omega_using [], show k + 1 + 2 = k + 3 by omega_using [],
        show k + 1 + 3 = k + 4 by omega_using [], show k + 1 + 4 = k + 5 by omega_using [],
        show k + 1 + 5 = k + 6 by omega_using [], win6_add6, e, Nat.mul_add, eU, Nat.add_mul, Nat.mul_assoc]
      omega_using []
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    all_goals exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (win6_mem _)))

theorem le_of_mont {Q W T U p : Nat} (hU : U < Q) (hT : T < Q) (e : Q * W = T + U * p) : W ≤ p := by
  refine Nat.le_of_not_lt fun hW => ?_
  have h1 : U * p + p ≤ Q * p := by
    have := Nat.mul_le_mul_right p (show U + 1 ≤ Q by omega_using [hU]); rwa [Nat.add_mul, Nat.one_mul] at this
  have h2 : Q * (p + 1) ≤ Q * W := Nat.mul_le_mul_left Q hW
  rw [Nat.mul_add, Nat.mul_one] at h2
  omega_using [h1, h2, e, hT]

/-- After six rounds, the window is at most `p`. -/
theorem RedSt.le {T : Nat} {s : State} (h : RedSt T 6 s) (hT : T < 2 ^ (64 * 6)) : regsVal s hiRegs ≤ p384 := by
  obtain ⟨U, hU, e⟩ := h
  rw [wins6] at e
  exact le_of_mont hU hT e

/-! ## The high half and the final subtraction -/

theorem fr6_hi : Fr6 hiRegs := ⟨by decide, by decide⟩

/-- `rcx:hiRegs = hiRegs + [t]`. -/
theorem addHigh_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) {t : Nat} (ht : t + 48 ≤ size) :
    WP isa (.block (addHigh t)) s fun s' =>
      regsVal s' hiRegs + 2 ^ (64 * 6) * (s'.gpr .rcx).toNat = regsVal s hiRegs + wordsVal s.mem base t 6 ∧
      Keeps (.rcx :: hiRegs) s s' := by
  rw [addHigh, List.append_assoc, WP.block_append_iff]
  refine WP.mono (show WP isa (.block [.alu32 .xor .rcx (.reg .rcx)]) s fun s₁ => s₁.gpr .rcx = 0 ∧ Keeps [.rcx] s s₁ by
    apply WP.of_runBlock
    simp only [runBlock_cons, runStep_some, runBlock_nil, exec, RegUpd.execAlu32_xor_self, State.setReg32,
      Option.some.injEq, exists_eq_left', RegUpd.gpr_setReg_self]
    refine ⟨rfl, fun r hr => ?_, rfl, rfl, rfl⟩
    simp only [List.mem_singleton] at hr
    simp only [RegUpd.gpr_setReg_of_ne _ _ hr, RegUpd.gpr_arithFlags]) fun s₁ ⟨z₁, k₁⟩ => ?_
  have hs₁ := hs.of_keeps k₁ (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (pChainAdd_ok hs₁ (t := .rbx) (ts := [.rsi, .r10, .r11, .r12, .r13]) (b := t) (by simp; omega_using [ht])
    fr6_hi) fun s₂ ⟨c', c₂, e₂, k₂⟩ => ?_
  refine WP.mono (show WP isa (.block [.alu .adc .rcx (.imm 0)]) s₂ fun s₃ =>
      (s₃.gpr .rcx).toNat = (s₂.gpr .rcx).toNat + c'.toNat ∧ Keeps [.rcx] s₂ s₃ by
    apply WP.of_runBlock
    simp only [runBlock_cons, runStep_some, runBlock_nil, exec, execAlu, readSrc, c₂, Option.map_some,
      Option.bind_some, RegUpd.gpr_setReg_self, Option.some.injEq, exists_eq_left', se0]
    refine ⟨?_, fun r hr => ?_, rfl, rfl, rfl⟩
    · have z2 : s₂.gpr .rcx = 0 := by rw [k₂.1 _ (by decide), z₁]
      rw [z2]; cases c' <;> rfl
    · simp only [List.mem_singleton] at hr
      simp only [RegUpd.gpr_setReg_of_ne _ _ hr, RegUpd.gpr_arithFlags]) fun s₃ ⟨e₃, k₃⟩ => ⟨?_, ?_⟩
  · have z2 : s₂.gpr .rcx = 0 := by rw [k₂.1 _ (by decide), z₁]
    have hR : regsVal s₃ hiRegs = regsVal s₂ hiRegs := regsVal_congr fun r hr => k₃.1 r (by
      intro h; simp only [List.mem_singleton] at h; subst h; revert hr; decide)
    have hR1 : regsVal s₁ hiRegs = regsVal s hiRegs := regsVal_congr fun r hr => k₁.1 r (by
      intro h; simp only [List.mem_singleton] at h; subst h; revert hr; decide)
    rw [hR, e₃, z2, show (0 : BitVec 64).toNat = 0 from rfl, Nat.zero_add]
    rw [show ([Reg.rbx, .rsi, .r10, .r11, .r12, .r13] : List Reg).length = 6 from rfl] at e₂

    rw [show hiRegs = [Reg.rbx, .rsi, .r10, .r11, .r12, .r13] from rfl] at hR1 ⊢
    rw [hR1, k₁.2.1] at e₂
    exact e₂
  · exact ((k₁.mono (by simp)).trans (k₂.mono (by simp [hiRegs, lowRegs]))).trans (k₃.mono (by simp))

/-- `[rax + d …] = ts`, `rax = o`. -/
theorem storesX_ok {size : Nat} {o : Nat} : ∀ (ts : List Reg) {s : State} {base : Addr} {d : Nat},
    Scr s base size → s.gpr .rax = BitVec.ofNat 64 o → o + d + 8 * ts.length ≤ size →
    WP isa (.block (storesX ts d)) s fun s' =>
      wordsVal s'.mem base (o + d) ts.length = regsVal s ts ∧ s'.gpr = s.gpr ∧ s'.cf = s.cf ∧
      s'.rd = s.rd ∧ s'.wr = s.wr ∧ Outside base (o + d) (8 * ts.length) s.mem s'.mem
  | [], s, _, _, _, _, _ => WP.block_nil ⟨rfl, rfl, rfl, rfl, rfl, Outside.refl _ _ _ _⟩
  | t :: ts, s, base, d, hs, hr, ho => by
    have hn := hs.nowrap
    simp only [List.length_cons] at ho
    rw [storesX, ← List.singleton_append, WP.block_append_iff]
    refine WP.mono (show WP isa (.block [.store (ix .rax d) t]) s
        (fun s₁ => s₁.mem = s.mem.writeW (off base (o + d)) (s.gpr t) ∧ s₁.gpr = s.gpr ∧ s₁.cf = s.cf ∧
          s₁.rd = s.rd ∧ s₁.wr = s.wr) by
      apply WP.of_runBlock
      simp only [runBlock_cons, runStep_some, runBlock_nil, exec, store_ix hs hr (d := d) (by omega_arith),
        Option.some.injEq, exists_eq_left']
      exact ⟨trivial, trivial, trivial, trivial, trivial⟩)
      fun s₁ ⟨m₁, g₁, c₁, rd₁, wr₁⟩ => ?_
    have hs₁ : Scr s₁ base size := ⟨by rw [g₁]; exact hs.rdi, by rw [wr₁]; exact hs.wr, hn⟩
    have O₁ : Outside base (o + d) 8 s.mem s₁.mem := by rw [m₁]; exact writeW_outside _ _ _ (by omega_arith)
    refine WP.mono (storesX_ok (o := o) ts hs₁ (d := d + 8) (by rw [g₁]; exact hr) (by omega_arith))
      fun s₂ ⟨e₂, g₂, c₂, rd₂, wr₂, O₂⟩ => ?_
    refine ⟨?_, g₂.trans g₁, c₂.trans c₁, rd₂.trans rd₁, wr₂.trans wr₁, fun x hx => ?_⟩
    · rw [List.length_cons, wordsVal, show o + d + 8 = o + (d + 8) by omega_arith,
        O₂.word (by omega_arith) (by omega_arith), m₁, word_writeW_self, e₂, regsVal,
        regsVal_congr (s := s) fun q _ => congrFun g₁ q]
    · simp only [List.length_cons] at hx
      rw [O₂ x (by omega_arith), O₁ x (by omega_arith)]

/-- `ts = [rax + d …]` if CF, `rax = o`. -/
theorem cmovsX_ok {size : Nat} {o : Nat} {c : Bool} : ∀ (ts : List Reg) {s : State} {base : Addr} {d : Nat},
    Scr s base size → s.gpr .rax = BitVec.ofNat 64 o → s.cf = some c → o + d + 8 * ts.length ≤ size → Fr6 ts →
    Reg.rax ∉ ts →
    WP isa (.block (cmovsX ts d)) s fun s' =>
      regsVal s' ts = (if c then wordsVal s.mem base (o + d) ts.length else regsVal s ts) ∧ s'.cf = s.cf ∧
      Keeps ts s s'
  | [], s, _, _, _, _, hc, _, _, _ => WP.block_nil ⟨by cases c <;> rfl, rfl, fun _ _ => rfl, rfl, rfl, rfl⟩
  | t :: ts, s, base, d, hs, hr, hc, ho, hf, hra => by
    simp only [List.length_cons] at ho
    have ht : t ≠ .rax := fun h => hra (h ▸ List.mem_cons_self ..)
    rw [cmovsX, ← List.singleton_append, WP.block_append_iff]
    refine WP.mono (show WP isa (.block [.cmov .b t (.mem (ix .rax d))]) s
        (fun s₁ => s₁.gpr t = (if c then word s.mem base (o + d) else s.gpr t) ∧ s₁.cf = s.cf ∧ Keeps [t] s s₁) by
      apply WP.of_runBlock
      cases c
      · simp only [runBlock_cons, runStep_some, runBlock_nil, exec, execCmov, readSrc_ix hs hr (d := d) (by omega_arith),
          Option.bind_some, eval, hc, Option.map_some, Bool.false_eq_true, ite_false, Option.some.injEq, exists_eq_left']
        exact ⟨trivial, trivial, fun _ _ => rfl, rfl, rfl, rfl⟩
      · simp only [runBlock_cons, runStep_some, runBlock_nil, exec, execCmov, readSrc_ix hs hr (d := d) (by omega_arith),
          Option.bind_some, eval, hc, Option.map_some, ite_true, Option.some.injEq, exists_eq_left',
          RegUpd.gpr_setReg_self, RegUpd.cf_setReg]
        refine ⟨trivial, trivial, fun r hr => ?_, rfl, rfl, rfl⟩
        simp only [List.mem_singleton] at hr
        simp only [RegUpd.gpr_setReg_of_ne _ _ hr]) fun s₁ ⟨e₁, c₁, k₁⟩ => ?_
    have hs₁ := hs.of_keeps k₁ (by simp only [List.mem_singleton]; exact fun h => hf.2 (h ▸ List.mem_cons_self ..))
    have hn1 : (t :: ts).Nodup := hf.1
    refine WP.mono (cmovsX_ok (o := o) ts hs₁ (d := d + 8) (by rw [k₁.1 _ (by simpa using Ne.symm ht)]; exact hr) (c₁.trans hc)
      (by omega_arith) ⟨(List.nodup_cons.mp hf.1).2, fun h => hf.2 (List.mem_cons_of_mem _ h)⟩
      (fun h => hra (List.mem_cons_of_mem _ h))) fun s₂ ⟨e₂, c₂, k₂⟩ => ?_
    have htt : s₂.gpr t = s₁.gpr t := k₂.1 t (List.nodup_cons.mp hf.1).1
    have hR : regsVal s₁ ts = regsVal s ts := regsVal_congr fun q hq => k₁.1 q (by
      simp only [List.mem_singleton]; exact fun h => (List.nodup_cons.mp hf.1).1 (h ▸ hq))
    refine ⟨?_, c₂.trans c₁, (k₁.mono (by sub_regs)).trans (k₂.mono (by sub_regs))⟩
    rw [regsVal, regsVal, htt, e₂, e₁, hR, k₁.2.1, List.length_cons, wordsVal,
      show o + d + 8 = o + (d + 8) by omega_arith]
    cases c <;> rfl

/-- `mov r, [d]`. -/
theorem movW_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) (r : Reg) {d : Nat}
    (hd : d + 8 ≤ size) :
    WP isa (.block [.mov r (.mem (sc d))]) s fun s' => s'.gpr r = word s.mem base d ∧ s'.cf = s.cf ∧
      Keeps [r] s s' := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, readSrc_sc hs hd, Option.map_some,
    RegUpd.gpr_setReg_self, RegUpd.cf_setReg, Option.some.injEq, exists_eq_left']
  refine ⟨trivial, trivial, fun q hq => ?_, rfl, rfl, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  simp only [RegUpd.gpr_setReg_of_ne _ _ hq]

/-- `sbb r, 0`: the borrow out is `r < c`. -/
theorem sbbZero_ok (s : State) (r : Reg) {c : Bool} (hc : s.cf = some c) :
    WP isa (.block [.alu .sbb r (.imm 0)]) s fun s' =>
      s'.cf = some (decide ((s.gpr r).toNat < c.toNat)) ∧ Keeps [r] s s' := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, execAlu, readSrc, hc, Option.map_some,
    Option.bind_some, RegUpd.cf_setReg, RegUpd.cf_arithFlags, Option.some.injEq, exists_eq_left', se0]
  refine ⟨by rw [show (0 : BitVec 64).toNat = 0 from rfl, Nat.zero_add], fun q hq => ?_, rfl, rfl, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  simp only [RegUpd.gpr_setReg_of_ne _ _ hq, RegUpd.gpr_arithFlags]

/-- The sum `T + 2³⁸⁴ rcx < 2p` reduced modulo `p` into `[o]`, `o` the word at `ow`. -/
theorem csubO_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) {ow o : Nat}
    (hw : word s.mem base ow = BitVec.ofNat 64 o) (hwo : ow + 8 ≤ size) (ho : o + 48 ≤ size)
    (hmod : wordsVal s.mem base modOff 6 = p384) (hms : modOff + 48 ≤ size) (hmo : modOff + 48 ≤ o ∨ o + 48 ≤ modOff)
    (hV : regsVal s hiRegs + 2 ^ (64 * 6) * (s.gpr .rcx).toNat < 2 * p384) :
    WP isa (.block (csubO ow)) s fun s' =>
      wordsVal s'.mem base o 6 = (regsVal s hiRegs + 2 ^ (64 * 6) * (s.gpr .rcx).toNat) % p384 ∧
      Fr (.rax :: .rcx :: hiRegs) base (fun y => o ≤ y ∧ y < o + 48) s s' := by
  have hn := hs.nowrap
  rw [csubO, List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc, WP.block_append_iff]
  refine WP.mono (movW_ok hs .rax hwo) fun s₁ ⟨e₁, _, k₁⟩ => ?_
  have hs₁ := hs.of_keeps k₁ (by decide)
  have hr₁ : s₁.gpr .rax = BitVec.ofNat 64 o := by rw [e₁, hw]
  rw [WP.block_append_iff]
  refine WP.mono (storesX_ok (o := o) hiRegs hs₁ (d := 0) hr₁ (by simp [hiRegs, lowRegs]; omega_using [ho]))
    fun s₂ ⟨e₂, g₂, _, rd₂, wr₂, O₂⟩ => ?_
  have hs₂ : Scr s₂ base size := ⟨by rw [g₂]; exact hs₁.rdi, by rw [wr₂]; exact hs₁.wr, hn⟩
  have hmod₂ : wordsVal s₂.mem base modOff 6 = p384 := by
    rw [O₂.wordsVal (by simp only [hiRegs, lowRegs, List.length_cons, List.length_nil]; omega_using [hmo]) (by omega_using [hms, hn]),
      k₁.2.1, hmod]
  rw [WP.block_append_iff]
  refine WP.mono (pChainSub_ok hs₂ (t := .rbx) (ts := [.rsi, .r10, .r11, .r12, .r13]) (b := modOff)
    (by simp; omega_using [hms]) fr6_hi) fun s₃ ⟨b₃, c₃, e₃, k₃⟩ => ?_
  have hs₃ := hs₂.of_keeps k₃ (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (sbbZero_ok s₃ .rcx c₃) fun s₄ ⟨c₄, k₄⟩ => ?_
  have hs₄ := hs₃.of_keeps k₄ (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (cmovsX_ok (o := o) hiRegs hs₄ (d := 0) (by rw [k₄.1 _ (by decide), k₃.1 _ (by decide), g₂]; exact hr₁)
    c₄ (by simp [hiRegs, lowRegs]; omega_using [ho]) fr6_hi (by decide)) fun s₅ ⟨e₅, _, k₅⟩ => ?_
  have hs₅ := hs₄.of_keeps k₅ (by decide)
  refine WP.mono (storesX_ok (o := o) hiRegs hs₅ (d := 0)
    (by rw [k₅.1 _ (by decide), k₄.1 _ (by decide), k₃.1 _ (by decide), g₂]; exact hr₁) (by simp [hiRegs, lowRegs]; omega_using [ho]))
    fun s₆ ⟨e₆, g₆, _, rd₆, wr₆, O₆⟩ => ⟨?_, ?_⟩
  · -- the values
    have hT : regsVal s₁ hiRegs = regsVal s hiRegs := regsVal_congr fun r hr => k₁.1 r (by
      intro h; simp only [List.mem_singleton] at h; subst h; revert hr; decide)
    have h12 : s₃.gpr .rcx = s.gpr .rcx := by rw [k₃.1 _ (by decide), g₂, k₁.1 _ (by decide)]
    have hT2 : regsVal s₂ hiRegs = regsVal s hiRegs := by rw [regsVal_congr fun q _ => congrFun g₂ q, hT]
    have hD : regsVal s₄ hiRegs = regsVal s₃ hiRegs := regsVal_congr fun r hr => k₄.1 r (by
      intro h; simp only [List.mem_singleton] at h; subst h; revert hr; decide)
    have hst : wordsVal s₄.mem base o 6 = regsVal s hiRegs := by
      rw [show hiRegs.length = 6 from rfl] at e₂
      rw [k₄.2.1, k₃.2.1, show o = o + 0 from rfl, e₂, hT]
    rw [show hiRegs = [Reg.rbx, .rsi, .r10, .r11, .r12, .r13] from rfl] at hT2 hD hst e₅ e₆ hV ⊢
    rw [show ([Reg.rbx, .rsi, .r10, .r11, .r12, .r13] : List Reg).length = 6 from rfl] at e₃ e₅ e₆
    rw [hT2, hmod₂] at e₃
    rw [show o + 0 = o from rfl] at e₅ e₆
    rw [e₆, e₅, hst, hD, h12]
    have hX : p384 < 2 ^ (64 * 6) := by unfold p384; omega_using []
    have hDl := regsVal_lt s₃ [Reg.rbx, .rsi, .r10, .r11, .r12, .r13]
    rw [show ([Reg.rbx, .rsi, .r10, .r11, .r12, .r13] : List Reg).length = 6 from rfl] at hDl
    generalize (2 : Nat) ^ (64 * 6) = Q at hX hV e₃ hDl ⊢
    rw [← csub_arith hX hDl hV e₃]
    simp only [decide_eq_true_eq]
  · refine ⟨fun r hr => ?_, fun x hx => ?_, by rw [rd₆, k₅.2.2.1, k₄.2.2.1, k₃.2.2.1, rd₂, k₁.2.2.1],
      by rw [wr₆, k₅.2.2.2, k₄.2.2.2, k₃.2.2.2, wr₂, k₁.2.2.2]⟩
    · simp only [List.mem_cons, hiRegs, lowRegs, List.not_mem_nil, or_false, not_or] at hr
      obtain ⟨ha, hc, hb, hsi, h10, h11, h12, h13⟩ := hr
      have n6 : r ∉ [Reg.rbx, .rsi, .r10, .r11, .r12, .r13] := by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨hb, hsi, h10, h11, h12, h13⟩
      rw [g₆, k₅.1 r n6, k₄.1 r (by simpa using hc), k₃.1 r n6, g₂, k₁.1 r (by simpa using ha)]
    · have hx' : ofs base x < o ∨ o + 48 ≤ ofs base x := by omega_using [hx]
      rw [O₆ x (by simp only [hiRegs, lowRegs, List.length_cons, List.length_nil]; omega_using [hx']), k₅.2.1, k₄.2.1, k₃.2.1,
        O₂ x (by simp only [hiRegs, lowRegs, List.length_cons, List.length_nil]; omega_using [hx']), k₁.2.1]

/-! ## A unit of the selection -/

theorem xmm_setXmm' (s : State) (r r' : XReg) (v : BitVec 128) :
    (s.setXmm r v).xmm r' = if r' = r then v else s.xmm r' := rfl

theorem movdqa_eval (a b : BitVec 128) : XBinOp.eval .movdqa a b = b := rfl

theorem writeW128_outside (m : Mem) (base : Addr) {d : Nat} (v : BitVec 128) (h : d + 16 ≤ 2 ^ 64) :
    Outside base d 16 m (m.writeW (off base d) v) := by
  intro x hx
  simp only [Mem.writeW]
  apply Mem.write_apply
  rw [Offset.lt_iff x base (by omega_arith)]
  simp only [ofs] at hx
  omega_arith

/-- A read of `w` bits at `a` past the bytes that changed. -/
theorem outside_readW {base : Addr} {o n : Nat} {m m' : Mem} (h : Outside base o n m m') {a : Addr} {w : Nat}
    (ha : ∀ i < w / 8, ofs base (a + BitVec.ofNat 64 i) < o ∨ o + n ≤ ofs base (a + BitVec.ofNat 64 i)) :
    m'.readW a w = m.readW a w :=
  Mem.readW_congr fun i hi => h _ (ha i hi)

theorem selX_ne : ∀ q : Nat, q < 12 → selX q ≠ .xmm12 ∧ selX q ≠ .xmm13 ∧ selX q ≠ .xmm15 := by
  decide
theorem selX_inj : ∀ q : Nat, q < 12 → ∀ q' : Nat, q' < 12 → selX q = selX q' → q = q' := by decide

/-- The 16 bytes of column `q` (at `P + 256 q`) masked by `xmm13` and or-ed into `xmm_q`. -/
theorem unitCol_ok (s : State) {q : Nat} (hq : q < 12) {P : Addr} (hp : s.gpr .rax = P)
    (hrd : InRegions (s.rd ++ s.wr) (P + BitVec.ofNat 64 (256 * q)) 16) :
    WP isa (.block [.movdquLoad .xmm12 { base := .rax, disp := 256 * q }, .xop (.bin .pand .xmm12 .xmm13),
      .xop (.bin .por (selX q) .xmm12)]) s fun s' =>
      s'.xmm (selX q) = XBinOp.eval .por (s.xmm (selX q))
        (XBinOp.eval .pand (s.mem.readW (P + BitVec.ofNat 64 (256 * q)) 128) (s.xmm .xmm13)) ∧
      (∀ x, x ≠ selX q → x ≠ .xmm12 → s'.xmm x = s.xmm x) ∧ s'.gpr = s.gpr ∧ s'.mem = s.mem ∧
      s'.rd = s.rd ∧ s'.wr = s.wr := by
  obtain ⟨n12, n13, -⟩ := selX_ne q hq
  have hea : s.ea { base := .rax, disp := 256 * (q : Int) } = P + BitVec.ofNat 64 (256 * q) := by
    simp only [State.ea, hp]
    rw [show (256 : Int) * (q : Int) = ((256 * q : Nat) : Int) by omega_using [], BitVec.ofInt_natCast]
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, hea, State.load128, hrd, ite_true, Option.map_some,
    XOp.exec, XOp.exec, Option.some.injEq, exists_eq_left']
  refine ⟨?_, fun x h1 h2 => ?_, rfl, rfl, rfl, rfl⟩
  · simp [State.setXmm, n12]
  · simp [State.setXmm, h1, h2]

/-- Columns `0 … n - 1` of a unit. -/
theorem unitCols_ok {P : Addr} {mk : BitVec 128} {acc : Nat → BitVec 128} {m : Mem} {R : List Region} :
    ∀ n ≤ 12, ∀ s : State, s.gpr .rax = P → s.xmm .xmm13 = mk → s.mem = m → s.rd ++ s.wr = R →
      (∀ q : Nat, q < 12 → InRegions R (P + BitVec.ofNat 64 (256 * q)) 16) →
      (∀ q : Nat, q < 12 → s.xmm (selX q) = acc q) →
      WP isa (.block ((List.range n).flatMap fun (q : Nat) =>
        [.movdquLoad .xmm12 { base := .rax, disp := 256 * q }, .xop (.bin .pand .xmm12 .xmm13),
          .xop (.bin .por (selX q) .xmm12)])) s fun s' =>
        (∀ q : Nat, q < 12 → s'.xmm (selX q) = if q < n then XBinOp.eval .por (acc q)
          (XBinOp.eval .pand (m.readW (P + BitVec.ofNat 64 (256 * q)) 128) mk) else acc q) ∧
        s'.xmm .xmm13 = mk ∧ s'.xmm .xmm15 = s.xmm .xmm15 ∧
        (∀ x, (∀ q : Nat, q < 12 → x ≠ selX q) → x ≠ .xmm12 → s'.xmm x = s.xmm x) ∧
        s'.gpr = s.gpr ∧ s'.mem = s.mem ∧ s'.rd = s.rd ∧ s'.wr = s.wr
  | 0, _, s, _, h13, _, _, _, ha => WP.block_nil ⟨fun q hq => by simp [ha q hq], h13, rfl,
      fun _ _ _ => rfl, rfl, rfl, rfl, rfl⟩
  | n + 1, hn, s, hp, h13, hm, hR, hrd, ha => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, WP.block_append_iff]
    refine WP.mono (unitCols_ok n (by omega_using [hn]) s hp h13 hm hR hrd ha)
      fun s₁ ⟨a₁, x13, x15, xo, g₁, m₁, rd₁, wr₁⟩ => ?_
    refine WP.mono (unitCol_ok s₁ (q := n) (P := P) (by omega_using [hn]) (by rw [g₁]; exact hp)
      (by rw [rd₁, wr₁, hR]; exact hrd n (by omega_using [hn]))) fun s₂ ⟨e₂, k₂, g₂, m₂, rd₂, wr₂⟩ => ?_
    obtain ⟨n12, n13, n15⟩ := selX_ne n (by omega_using [hn])
    refine ⟨fun q hq => ?_, by rw [k₂ _ (Ne.symm n13) (by decide), x13],
      by rw [k₂ _ (Ne.symm n15) (by decide), x15],
      fun x hx h12 => by rw [k₂ x (hx n (by omega_using [hn])) h12, xo x hx h12],
      g₂.trans g₁, m₂.trans m₁, rd₂.trans rd₁, wr₂.trans wr₁⟩
    by_cases h : q = n
    · subst h
      rw [e₂, a₁ q hq, x13, m₁, hm]
      simp
    · have hne : selX q ≠ selX n := fun he => h (selX_inj q hq n (by omega_using [hn]) he)
      rw [k₂ _ hne (selX_ne q hq).1, a₁ q hq]
      by_cases hl : q < n
      · simp [hl, show q < n + 1 by omega_using [hl]]
      · simp [hl, show ¬ q < n + 1 by omega_using [hl, h]]

/-- The selection's state: the accumulators, the counter and the column pointer. -/
structure Sel where
  acc : Nat → BitVec 128
  ctr : BitVec 128
  colp : BitVec 64

/-- The counter's step, which each unit makes from all ones. -/
def stepV : BitVec 128 := ofDwords 2 2 2 2

/-- The state holds the selection `σ` and the index in `xmm15`; the counter's step is `stepV`. -/
structure SelAt (base : Addr) (idx inc : BitVec 128) (σ : Sel) (s : State) : Prop where
  acc : ∀ q : Nat, q < 12 → s.xmm (selX q) = σ.acc q
  ctr : s.mem.readW (off base CTR) 128 = σ.ctr
  colp : word s.mem base COLP = σ.colp
  idx : s.xmm .xmm15 = idx
  inc : inc = stepV

/-- A unit, on the table bytes of `m₀`. -/
def unitStep (m₀ : Mem) (idx inc : BitVec 128) (σ : Sel) : Sel where
  acc q := if q < 12 then XBinOp.eval .por (σ.acc q)
    (XBinOp.eval .pand (m₀.readW (σ.colp + BitVec.ofNat 64 (256 * q)) 128) (XBinOp.eval .pcmpeqd σ.ctr idx))
    else σ.acc q
  ctr := XBinOp.eval .paddd σ.ctr inc
  colp := σ.colp + 16

/-- The bytes a unit reads from `P`: readable, as in `m₀`, and past the working space. -/
def UnitRd (base : Addr) (size : Nat) (m₀ : Mem) (s : State) (P : Addr) : Prop :=
  ∀ q : Nat, q < 12 → InRegions (s.rd ++ s.wr) (P + BitVec.ofNat 64 (256 * q)) 16 ∧
    s.mem.readW (P + BitVec.ofNat 64 (256 * q)) 128 = m₀.readW (P + BitVec.ofNat 64 (256 * q)) 128 ∧
    ∀ i < 16, size ≤ ofs base (P + BitVec.ofNat 64 (256 * q) + BitVec.ofNat 64 i)

/-- The selection's words in the working space: the column pointer and the counter. -/
def selW (y : Nat) : Prop := COLP ≤ y ∧ y < CTR + 16

theorem selW_sz : CTR + 16 = 2024 := rfl

/-- All ones, shifted right by 31 and left by 1 in each doubleword: the counter's step. -/
theorem stepV_eq (x : BitVec 128) :
    XShiftOp.eval .pslld (XShiftOp.eval .psrld (XBinOp.eval .pcmpeqd x x) 31) 1 = stepV := by
  simp only [XBinOp.eval, ↓reduceIte]
  decide

/-- One unit. -/
theorem selUnit_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) (hsz : CTR + 16 ≤ size)
    {m₀ : Mem} {idx inc : BitVec 128} {σ : Sel} (hσ : SelAt base idx inc σ s) (hrd : UnitRd base size m₀ s σ.colp) :
    WP isa (.block selUnit) s fun s' =>
      SelAt base idx inc (unitStep m₀ idx inc σ) s' ∧ Fr [.rax] base selW s s' ∧
      (∀ x, (∀ q : Nat, q < 12 → x ≠ selX q) → x ≠ .xmm12 → x ≠ .xmm13 → s'.xmm x = s.xmm x) := by
  have hn := hs.nowrap
  rw [selW_sz] at hsz
  rw [selUnit, List.append_assoc, WP.block_append_iff]
  have hctr : InRegions (s.rd ++ s.wr) (off base CTR) 16 :=
    (hs.wr.append _).inRegions (hs.contains (d := CTR) (by unfold CTR; omega_using [hsz]) (by decide))
  refine WP.mono (show WP isa (.block [.mov .rax (.mem (sc COLP)), .movdquLoad .xmm13 (sc CTR),
      .xop (.bin .pcmpeqd .xmm13 .xmm15)]) s fun s₁ =>
      s₁.gpr .rax = σ.colp ∧ s₁.xmm .xmm13 = XBinOp.eval .pcmpeqd σ.ctr idx ∧ s₁.mem = s.mem ∧
      (∀ x, x ≠ .xmm13 → s₁.xmm x = s.xmm x) ∧ (∀ r, r ≠ .rax → s₁.gpr r = s.gpr r) ∧
      s₁.rd = s.rd ∧ s₁.wr = s.wr by
    apply WP.of_runBlock
    simp only [runBlock_cons, runStep_some, runBlock_nil, exec, readSrc_sc hs (d := COLP) (by unfold COLP; omega_using [hsz]),
      Option.map_some, ea_sc, RegUpd.gpr_setReg, RegUpd.gpr_setXmm, reduceCtorEq, ↓reduceIte, hs.rdi, State.load128,
      RegUpd.rd_setReg, RegUpd.wr_setReg, RegUpd.mem_setReg, RegUpd.rd_setXmm, RegUpd.wr_setXmm, RegUpd.mem_setXmm,
      hctr, XOp.exec, Option.some.injEq, exists_eq_left', xmm_setXmm', RegUpd.xmm_setReg, hσ.ctr, hσ.idx]
    refine ⟨hσ.colp, trivial, trivial, fun x h1 => ?_, fun r hr => ?_, trivial, trivial⟩
    · simp only [h1, ↓reduceIte]
    · simp only [hr, ↓reduceIte]
  ) fun s₁ ⟨p₁, m13, m₁, x₁, g₁, rd₁, wr₁⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (unitCols_ok (acc := σ.acc) (m := s₁.mem) (R := s₁.rd ++ s₁.wr) 12 (Nat.le_refl _) s₁ p₁ m13 rfl rfl
    (fun q hq => by rw [rd₁, wr₁]; exact (hrd q hq).1) (fun q hq => by
      obtain ⟨-, n13, -⟩ := selX_ne q hq
      rw [x₁ _ n13]; exact hσ.acc q hq)) fun s₂ ⟨a₂, x13, x15, xo, g₂, m₂, rd₂, wr₂⟩ => ?_
  have hs₂ : Scr s₂ base size := ⟨by rw [g₂, g₁ _ (by decide)]; exact hs.rdi, by rw [wr₂, wr₁]; exact hs.wr, hn⟩
  have hctr₂ : InRegions (s₂.rd ++ s₂.wr) (off base CTR) 16 := by rw [rd₂, wr₂, rd₁, wr₁]; exact hctr
  have hctrw : InRegions s₂.wr (off base CTR) 16 :=
    hs₂.wr.inRegions (hs₂.contains (d := CTR) (by unfold CTR; omega_using [hsz]) (by decide))
  have hwr : InRegions s₂.wr (off base COLP) 8 := hs₂.wr.inRegions (hs₂.contains (d := COLP) (by unfold COLP; omega_using [hsz]) (by decide))
  have hc₂ : s₂.mem.readW (off base CTR) 128 = σ.ctr := by rw [m₂, m₁]; exact hσ.ctr
  have hst := stepV_eq (s₂.xmm .xmm13)
  rw [← hσ.inc] at hst
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, execAlu, readSrc, Option.bind_some, ea_sc,
    RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, RegUpd.gpr_setXmm, reduceCtorEq, ↓reduceIte, hs₂.rdi, State.load128,
    State.store128, State.store64, RegUpd.wr_setReg, RegUpd.wr_arithFlags, RegUpd.wr_setXmm, RegUpd.rd_setXmm,
    RegUpd.mem_setXmm, hctr₂, hctrw, hwr, XOp.exec, Option.map_some, Option.some.injEq, exists_eq_left', xmm_setXmm',
    hc₂, hst]
  have O₁ : Outside base CTR 16 s₂.mem (s₂.mem.writeW (off base CTR) (XBinOp.eval .paddd σ.ctr inc)) :=
    writeW128_outside _ _ _ (by unfold CTR; omega_using [hsz, hn])
  have O₃ : Outside base COLP 8 (s₂.mem.writeW (off base CTR) (XBinOp.eval .paddd σ.ctr inc))
      ((s₂.mem.writeW (off base CTR) (XBinOp.eval .paddd σ.ctr inc)).writeW (off base COLP)
        (s₂.gpr .rax + BitVec.signExtend 64 (16 : BitVec 32))) :=
    writeW_outside _ _ _ (by unfold COLP; omega_using [hsz, hn])
  have hrax : s₂.gpr .rax + BitVec.signExtend 64 (16 : BitVec 32) = σ.colp + 16 := by rw [g₂, p₁]; rfl
  refine ⟨⟨fun q hq => ?_, ?_, ?_, ?_, hσ.inc⟩, ⟨fun r hr => ?_, fun x hx => ?_, ?_, ?_⟩, fun x hx h12 h13 => ?_⟩
  · obtain ⟨n12, n13, -⟩ := selX_ne q hq
    simp only [RegUpd.xmm_setReg, RegUpd.xmm_arithFlags, xmm_setXmm', n12, n13, ↓reduceIte]
    rw [a₂ q hq]
    simp only [unitStep, hq, ↓reduceIte]
    rw [m₁, (hrd q hq).2.1]
  · dsimp only
    simp only [RegUpd.mem_setReg, RegUpd.mem_arithFlags]
    rw [outside_readW O₃ (fun i hi => by unfold COLP CTR; rw [ofs_off base (by omega_using [hsz, hn, hi])]; omega_using [hi]),
      Mem.readW_writeW_self _ _ 16 _ (by decide)]
    rfl
  · dsimp only
    simp only [RegUpd.mem_setReg, RegUpd.mem_arithFlags]
    rw [word_writeW_self, hrax]; rfl
  · simp only [RegUpd.xmm_setReg, RegUpd.xmm_arithFlags, xmm_setXmm', reduceCtorEq, ↓reduceIte, x15]
    rw [x₁ _ (by decide)]; exact hσ.idx
  · simp only [List.mem_singleton] at hr
    simp only [RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, hr, ↓reduceIte, g₂, g₁ r hr]
  · unfold selW at hx
    dsimp only
    simp only [RegUpd.mem_setReg, RegUpd.mem_arithFlags]
    simp only [COLP, CTR] at hx
    rw [O₃ x (by unfold COLP; omega_using [hx]), O₁ x (by unfold CTR; omega_using [hx]), m₂, m₁]
  · simp only [RegUpd.rd_setReg, RegUpd.rd_arithFlags, rd₂, rd₁]
  · simp only [wr₂, wr₁]
  · simp only [RegUpd.xmm_setReg, RegUpd.xmm_arithFlags, xmm_setXmm', h12, h13, ↓reduceIte]
    rw [xo x hx h12, x₁ x h13]

/-- The selection `σ` with `n` units to come, each reading the table bytes of `m₀`. -/
structure SelOk (base : Addr) (size : Nat) (m₀ : Mem) (idx inc : BitVec 128) (σ : Sel) (n : Nat) (s : State) :
    Prop where
  at_ : SelAt base idx inc σ s
  rd : ∀ j < n, UnitRd base size m₀ s (σ.colp + BitVec.ofNat 64 (16 * j))

theorem UnitRd.of_fr {rs : List Reg} {base : Addr} {size : Nat} {W : Nat → Prop} {m₀ : Mem} {s s' : State}
    {P : Addr} (h : UnitRd base size m₀ s P) (hf : Fr rs base W s s') (hW : ∀ y, W y → y < size) :
    UnitRd base size m₀ s' P := fun q hq => by
  obtain ⟨h1, h2, h3⟩ := h q hq
  refine ⟨by rw [hf.rd, hf.wr]; exact h1, ?_, h3⟩
  rw [← h2]
  exact Mem.readW_congr fun i hi => hf.mem _ fun hw => by
    have a1 := h3 i (by omega_using [hi]); have a2 := hW _ hw; omega_using [a1, a2]

/-- The selection survives code that writes neither its words nor its registers. -/
theorem SelOk.of_fr {rs : List Reg} {base : Addr} {size : Nat} {W : Nat → Prop} {m₀ : Mem} {idx inc : BitVec 128}
    {σ : Sel} {n : Nat} {s s' : State} (h : SelOk base size m₀ idx inc σ n s) (hf : Fr rs base W s s')
    (hW : ∀ y, W y → y < size ∧ ¬ selW y) (hn : base.toNat + size ≤ 2 ^ 64) (hsz : CTR + 16 ≤ size)
    (hx : ∀ x, (∃ q, q < 12 ∧ x = selX q) ∨ x = .xmm14 ∨ x = .xmm15 → s'.xmm x = s.xmm x) :
    SelOk base size m₀ idx inc σ n s' := by
  rw [selW_sz] at hsz
  refine ⟨⟨fun q hq => by rw [hx _ (.inl ⟨q, hq, rfl⟩)]; exact h.at_.acc q hq, ?_, ?_,
    by rw [hx _ (.inr (.inr rfl))]; exact h.at_.idx, h.at_.inc⟩,
    fun j hj => (h.rd j hj).of_fr hf fun y hy => (hW y hy).1⟩
  · rw [← h.at_.ctr]
    exact Mem.readW_congr fun i hi => hf.mem _ fun hw => (hW _ hw).2 (by
      unfold selW COLP CTR; rw [ofs_off base (by omega_using [hsz, hn, hi])]
      omega_using [hi])
  · rw [← h.at_.colp]
    exact hf.word (fun i hi hw => (hW _ hw).2 (by unfold selW COLP CTR; omega_using [hi]))
      (by unfold COLP; omega_using [hsz, hn])

/-- A unit, with the selection's invariant. -/
theorem selUnitOk_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) (hsz : CTR + 16 ≤ size)
    {m₀ : Mem} {idx inc : BitVec 128} {σ : Sel} {n : Nat} (hσ : SelOk base size m₀ idx inc σ (n + 1) s) :
    WP isa (.block selUnit) s fun s' =>
      SelOk base size m₀ idx inc (unitStep m₀ idx inc σ) n s' ∧ Fr [.rax] base selW s s' ∧
      (∀ x, (∀ q : Nat, q < 12 → x ≠ selX q) → x ≠ .xmm12 → x ≠ .xmm13 → s'.xmm x = s.xmm x) := by
  have hrd0 := hσ.rd 0 (by omega_using [])
  rw [Nat.mul_zero, BitVec.add_zero] at hrd0
  refine WP.mono (selUnit_ok hs hsz hσ.at_ hrd0) fun s' ⟨a', f', x'⟩ => ⟨⟨a', fun j hj => ?_⟩, f', x'⟩
  have := (hσ.rd (j + 1) (by omega_using [hj])).of_fr f' fun y hy => by
    unfold selW at hy; rw [selW_sz] at hsz; unfold CTR at hy; omega_using [hy, hsz]
  simp only [unitStep]
  rw [BitVec.add_assoc, show (16 : BitVec 64) + BitVec.ofNat 64 (16 * j) = BitVec.ofNat 64 (16 * (j + 1)) by
    rw [show 16 * (j + 1) = 16 + 16 * j by omega_using [], BitVec.ofNat_add]; rfl]
  exact this

end VG.Proof.P384.X86_64.Pairs
