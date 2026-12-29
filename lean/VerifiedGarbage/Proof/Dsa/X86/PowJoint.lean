module

import VerifiedGarbage.Proof.Framework.X86.KeepFp

public import VerifiedGarbage.Proof.Dsa.X86.PowCorrect
public import VerifiedGarbage.Proof.Dsa.X86.StackFrame
import VerifiedGarbage.Proof.Dsa.X86.PowCallFrame
import VerifiedGarbage.Proof.Mont.X86.WindowSelect
import VerifiedGarbage.Proof.Mont.X86.WordOps
import VerifiedGarbage.Proof.Dsa.X86.Comb.PowerDigits
import VerifiedGarbage.Proof.Mont.X86.Instr
import VerifiedGarbage.Proof.Mont.X86.ContextLayout
import VerifiedGarbage.Proof.Mont.X86.PowerInit
import VerifiedGarbage.Proof.Mont.X86.ContextMath
import VerifiedGarbage.Proof.Dsa.Arithmetic
import VerifiedGarbage.Proof.Bignum.Math
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.X86.Wp
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.Dsa.X86.Comb.Setup
import VerifiedGarbage.Proof.Mont.X86.PublicPowerTiming
import VerifiedGarbage.Proof.Mont.X86.CombDigitMath
import VerifiedGarbage.Proof.Dsa.X86.TimingBlocks
import VerifiedGarbage.Proof.Dsa.X86.EntryTiming
import VerifiedGarbage.Proof.Framework.RelCTAssoc
import VerifiedGarbage.Proof.Mont.X86.WindowWords
import VerifiedGarbage.Proof.Framework.AddrArith

/-! # The product of two powers of DSA's verification on IA-32

Untrusted: everything here is checked by Lean. `Pow.core2` computes
`g^u · y^v mod m` in one pass over both exponents (`core2_ok`), and two runs
of it from the same stack pointer and working space leak the same trace
(`core2_relCT`); its context's setup branches on the top bit of the
modulus, which the runs share (`CoreIn2`).

The numbers it keeps between its pieces are *cells* of the working space
(`Cell`): the four entries (`R` in `cellR`, `g R` in slot 5, `y R` in slot 4,
`g y R` in `cellGY`), the result (slot 6), the selected entry (slot 7) and
the two exponents. Each piece keeps the state of the exponentiation
(`Pow.St`) and every cell but the one it writes (`Kept`).
-/

@[expose] public section

namespace VG.Proof.Dsa.X86.Pow

open VG VG.X86 VG.X86.Wp VG.Impl.Mont.X86 VG.Impl.Mont.X86.Dynamic VG.Proof.Mont VG.Proof.Mont.X86
open VG.Proof.Mont.X86.Dynamic VG.Impl.Dsa.X86.Pow
open VG.Proof.Rsa.MontMul (scratchBytes)

/-! ## Cells -/

/-- The numbers `core2` keeps between its pieces. -/
inductive Cell where
  | y | g | acc | sel | r | gy | u | v
  deriving DecidableEq

/-- A cell's offset in the working space. -/
def Cell.off (n : Nat) : Cell → Nat
  | .y => slot n 4 | .g => slot n 5 | .acc => slot n 6 | .sel => slot n 7
  | .r => cellR n | .gy => cellGY n | .u => slot n 8 | .v => exp2 n

/-- A cell's 32-bit words: an exponent's `e`, a residue's `2 n`. -/
def Cell.len (n e : Nat) : Cell → Nat
  | .u | .v => e
  | _ => 2 * n

/-- Every cell but `w` has the same value in `m₂` as in `m₁`. -/
def Kept (n e : Nat) (base : Addr) (w : Option Cell) (m₁ m₂ : Mem) : Prop :=
  ∀ c : Cell, some c ≠ w → val32 m₂ base (c.off n) (c.len n e) = val32 m₁ base (c.off n) (c.len n e)

theorem cell_bound {n e : Nat} (he : e ≤ 2 * n) (c : Cell) :
    slot n 3 ≤ c.off n ∧ c.off n + 4 * c.len n e ≤ contextBytes n := by
  cases c <;> simp only [Cell.off, Cell.len, slot_lin, cellR, cellGY, exp2, contextBytes] <;> omega

theorem cell_sep {n e : Nat} (he : e ≤ 2 * n) {c c' : Cell} (h : c ≠ c') :
    c.off n + 4 * c.len n e ≤ c'.off n ∨ c'.off n + 4 * c'.len n e ≤ c.off n := by
  cases c <;> cases c' <;> first
    | exact absurd rfl h
    | (simp only [Cell.off, Cell.len, slot_lin, cellR, cellGY, exp2]; omega)

namespace Kept

variable {n e : Nat} {base : Addr} {w : Option Cell} {m₁ m₂ : Mem}

theorem y (K : Kept n e base w m₁ m₂) (h : w ≠ some .y) :
    wordsVal m₂ base (slot n 4) n = wordsVal m₁ base (slot n 4) n := by
  rw [wordsVal_eq_val32, wordsVal_eq_val32]; exact K .y (Ne.symm h)

theorem g (K : Kept n e base w m₁ m₂) (h : w ≠ some .g) :
    wordsVal m₂ base (slot n 5) n = wordsVal m₁ base (slot n 5) n := by
  rw [wordsVal_eq_val32, wordsVal_eq_val32]; exact K .g (Ne.symm h)

theorem acc (K : Kept n e base w m₁ m₂) (h : w ≠ some .acc) :
    wordsVal m₂ base (slot n 6) n = wordsVal m₁ base (slot n 6) n := by
  rw [wordsVal_eq_val32, wordsVal_eq_val32]; exact K .acc (Ne.symm h)

theorem sel (K : Kept n e base w m₁ m₂) (h : w ≠ some .sel) :
    wordsVal m₂ base (slot n 7) n = wordsVal m₁ base (slot n 7) n := by
  rw [wordsVal_eq_val32, wordsVal_eq_val32]; exact K .sel (Ne.symm h)

theorem r (K : Kept n e base w m₁ m₂) (h : w ≠ some .r) :
    wordsVal m₂ base (cellR n) n = wordsVal m₁ base (cellR n) n := by
  rw [wordsVal_eq_val32, wordsVal_eq_val32]; exact K .r (Ne.symm h)

theorem gy (K : Kept n e base w m₁ m₂) (h : w ≠ some .gy) :
    wordsVal m₂ base (cellGY n) n = wordsVal m₁ base (cellGY n) n := by
  rw [wordsVal_eq_val32, wordsVal_eq_val32]; exact K .gy (Ne.symm h)

theorem u (K : Kept n e base w m₁ m₂) (h : w ≠ some .u) :
    val32 m₂ base (slot n 8) e = val32 m₁ base (slot n 8) e := K .u (Ne.symm h)

theorem v (K : Kept n e base w m₁ m₂) (h : w ≠ some .v) :
    val32 m₂ base (exp2 n) e = val32 m₁ base (exp2 n) e := K .v (Ne.symm h)

end Kept

/-- A write within the cell `w` keeps the others. -/
theorem kept_out {n e len : Nat} {base : Addr} {m₁ m₂ : Mem} (w : Cell)
    (O : Outside base (w.off n) len m₁ m₂) (hl : len ≤ 4 * w.len n e) (he : e ≤ 2 * n)
    (hz : contextBytes n ≤ 2 ^ 64) : Kept n e base (some w) m₁ m₂ := by
  intro c hc
  have hcw : c ≠ w := fun h => hc (congrArg some h)
  have b := (cell_bound he c).2
  rcases cell_sep he hcw with h | h
  · exact O.val32 (.inl h) (by omega)
  · exact O.val32 (.inr (by omega)) (by omega)

/-- A write of the header's window word keeps every cell. -/
theorem kept_hdr {n e : Nat} {base : Addr} {m₁ m₂ : Mem} (O : Outside base 4 4 m₁ m₂) (he : e ≤ 2 * n)
    (hz : contextBytes n ≤ 2 ^ 64) : Kept n e base none m₁ m₂ := by
  intro c _
  have b := cell_bound he c
  have := slot_header n 3
  exact O.val32 (.inr (by omega)) (by omega)

theorem scratch_below {n : Nat} (hn : 6 ≤ n) : calleeScratch n + scratchBytes n ≤ slot n 3 := by
  simp only [calleeScratch, scratchBytes, slot_lin]; omega

/-- A multiplication into the cell `w`, a slot, keeps the others. -/
theorem kept_mul {n e size : Nat} {base : Addr} {sp : BitVec 32} {m₁ m₂ : Mem} (w : Cell)
    (hw : w.len n e = 2 * n)
    (O : OutsS base sp [(w.off n, 8 * n), (calleeScratch n, scratchBytes n)] m₁ m₂)
    (R : CallRoom sp base size) (nw : base.toNat + size ≤ 2 ^ 32) (cb : contextBytes n ≤ size)
    (hn : 6 ≤ n) (he : e ≤ 2 * n) : Kept n e base (some w) m₁ m₂ := by
  intro c hc
  have hcw : c ≠ w := fun h => hc (congrArg some h)
  have b := cell_bound he c
  have sb := scratch_below hn
  refine O.val32 R nw (fun r hr => ?_) (by omega)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · dsimp only
    rcases cell_sep he hcw with h | h
    · exact .inl h
    · exact .inr (by omega)
  · dsimp only; omega

/-! ## The pieces -/

theorem shr31_nat (x : BitVec 32) : (x >>> 31).toNat = x.toNat / 2 ^ 31 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

/-- The top bit of `j + 1` words: the bit their double carries out. -/
theorem top_bit32 (m : Mem) (base : Addr) (d j : Nat) :
    val32 m base d (j + 1) * 2 / 2 ^ (32 * (j + 1)) = w32 m base (d + 4 * j) / 2 ^ 31 := by
  have hP : 0 < 2 ^ (32 * j) := Nat.two_pow_pos _
  have hV := val32_lt m base d j
  have hq : val32 m base d j * 2 / 2 ^ (32 * j) < 2 := (Nat.div_lt_iff_lt_mul hP).2 (by omega)
  rw [val32_succ, pow32_succ, Nat.mul_comm (2 ^ 32), ← Nat.div_div_eq_div_mul, Nat.add_mul,
    Nat.mul_assoc, Nat.add_mul_div_left _ _ hP]
  generalize val32 m base d j * 2 / 2 ^ (32 * j) = q at hq
  omega

/-- Slot 7 = the entry at `o` where the window is `j`. -/
theorem pick_ok {s : State} {base : Addr} {size n j o : Nat} (hs : Scr s base size) (hn : 0 < n)
    (h7 : slot n 7 + 8 * n ≤ size) (ho : o + 8 * n ≤ size)
    (sep : slot n 7 + 8 * n ≤ o ∨ o + 8 * n ≤ slot n 7) (hw : w32 s.mem base 4 < 32) (hj : j < 32) :
    WP isa (pick n j o) s fun t => Outside base (slot n 7) (8 * n) s.mem t.mem ∧
      wordsVal t.mem base (slot n 7) n = wordsVal s.mem base (if w32 s.mem base 4 = j then o else slot n 7) n ∧
      Keeps [.eax, .ecx, .edx, .ebp] s t := by
  have h7' := slot_header n 7
  unfold pick
  refine WP.seq (WP.mono (windowMask_ok hs (by omega) hw hj) fun u ⟨M, C, K⟩ => ?_)
  refine WP.mono (selectsW_ok (hs.of_keeps K (by decide)) (decide (w32 s.mem base 4 = j))
    (by rw [C]; simp only [decide_eq_true_eq]) (by omega) (by omega) (by omega) (by omega) (.inl rfl)
    (.inr (by omega))) fun t ⟨O, V, K'⟩ => ?_
  refine ⟨?_, ?_, (K.mono (by decide)).trans (K'.mono (by decide))⟩
  · rw [M] at O; simpa only [show 4 * (2 * n) = 8 * n by omega] using O
  · rw [wordsVal_eq_val32, V, M, wordsVal_eq_val32]
    simp only [decide_eq_true_eq]

/-- The offset of the entry of window `d`. -/
def entryOff (n d : Nat) : Nat :=
  if d = 1 then slot n 5 else if d = 2 then slot n 4 else if d = 3 then cellGY n else cellR n

/-- Slot 7 = the window's entry. -/
theorem select2_ok {s : State} {base : Addr} {size n : Nat} (hs : Scr s base size) (hn : 0 < n)
    (cb : contextBytes n ≤ size) (hw : w32 s.mem base 4 < 4) :
    WP isa (select2 n) s fun t => Outside base (slot n 7) (8 * n) s.mem t.mem ∧
      wordsVal t.mem base (slot n 7) n = wordsVal s.mem base (entryOff n (w32 s.mem base 4)) n ∧
      Keeps [.eax, .ecx, .edx, .ebp] s t := by
  have nw := hs.nowrap
  have q : slot n 3 + 16 * n + 8 = slot n 4 ∧ slot n 4 + 16 * n + 8 = slot n 5 ∧
      slot n 5 + 2 * (16 * n + 8) = slot n 7 ∧ slot n 7 + 2 * (16 * n + 8) = contextBytes n ∧ 64 ≤ slot n 3 := by
    simp only [slot_lin, contextBytes]; omega
  -- A later piece reads the entries and the window as `s` has them.
  have rd : ∀ {u : State} {o : Nat}, Outside base (slot n 7) (8 * n) s.mem u.mem →
      o + 8 * n ≤ slot n 7 → wordsVal u.mem base o n = wordsVal s.mem base o n :=
    fun O ho => O.wordsVal (.inl ho) (by omega)
  have wd : ∀ {u : State}, Outside base (slot n 7) (8 * n) s.mem u.mem → w32 u.mem base 4 = w32 s.mem base 4 :=
    fun O => O.w32 (.inl (by omega)) (by omega)
  unfold select2 cellR cellGY
  refine WP.seq (WP.mono (copyWords_ok hs hn (by omega) (by omega) (.inr (.inr (by omega))))
    fun u₀ ⟨V₀, O₀, K₀⟩ => ?_)
  refine WP.seq (WP.mono (pick_ok (o := slot n 5) (hs.of_keeps K₀ (by decide)) hn (by omega) (by omega)
    (.inr (by omega)) (by rw [wd O₀]; omega) (by decide)) fun u₁ ⟨O₁, V₁, K₁⟩ => ?_)
  have O₀₁ := O₀.trans O₁
  have K₀₁ := K₀.trans K₁
  refine WP.seq (WP.mono (pick_ok (o := slot n 4) (hs.of_keeps K₀₁ (by decide)) hn (by omega) (by omega)
    (.inr (by omega)) (by rw [wd O₀₁]; omega) (by decide)) fun u₂ ⟨O₂, V₂, K₂⟩ => ?_)
  have O₀₂ := O₀₁.trans O₂
  have K₀₂ := K₀₁.trans K₂
  refine WP.mono (pick_ok (o := slot n 3 + 8 * n) (hs.of_keeps K₀₂ (by decide)) hn (by omega) (by omega)
    (.inr (by omega)) (by rw [wd O₀₂]; omega) (by decide)) fun t ⟨O₃, V₃, K₃⟩ => ?_
  refine ⟨O₀₂.trans O₃, ?_, K₀₂.trans K₃⟩
  rw [V₃, wd O₀₂]
  unfold entryOff cellGY cellR
  by_cases h3 : w32 s.mem base 4 = 3
  · rw [ite_eq_left h3, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h3, rd O₀₂ (by omega)]
  rw [ite_eq_right h3, V₂, wd O₀₁]
  by_cases h2 : w32 s.mem base 4 = 2
  · rw [ite_eq_left h2, ite_eq_right (by omega), ite_eq_left h2, rd O₀₁ (by omega)]
  rw [ite_eq_right h2, V₁, wd O₀]
  by_cases h1 : w32 s.mem base 4 = 1
  · rw [ite_eq_left h1, ite_eq_left h1, rd O₀ (by omega)]
  rw [ite_eq_right h1, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, V₀]

section
variable {n m size e : Nat} {base : Addr} {s₀ : State}

theorem St.hz {t : State} (S : St n m size base s₀ t) : contextBytes n ≤ 2 ^ 64 := by
  have := S.ctx.size_le
  have := S.ctx.scr.nowrap
  omega

/-- A piece between calls that writes within slots 1 to 8, or the header's
window word, keeps the state. -/
theorem St.write {t u : State} (S : St n m size base s₀ t) {rs : List Reg} (K : Keeps rs t u)
    (hrs : ∀ r ∈ rs, r ∈ powerClob) {d len : Nat} (O : Outside base d len t.mem u.mem)
    (hd : (slot n 1 ≤ d ∧ d + len ≤ contextBytes n) ∨ (d = 4 ∧ len = 4)) : St n m size base s₀ u := by
  have q : slot n 0 + 8 * n ≤ slot n 1 ∧ slot n 0 = 64 := by simp only [slot_lin]; omega
  have C : Context n m base size u := S.ctx.outside_keep K
    (fun hh => by have := hrs _ hh; revert this; decide) (fun hh => by have := hrs _ hh; revert this; decide) O
    (by rcases hd with ⟨h1, _⟩ | ⟨rfl, rfl⟩ <;> omega) (by rcases hd with ⟨h1, _⟩ | ⟨rfl, rfl⟩ <;> omega)
  refine S.next C (K.mono hrs) (rs := [(d, len)]) (OutsS.of_outs (Outs.of_outside O (by simp))) fun r hr => ?_
  rw [List.mem_singleton.mp hr]
  rcases hd with ⟨h1, h2⟩ | ⟨rfl, rfl⟩
  · exact ⟨(slot n 1, contextBytes n - slot n 1), List.mem_cons_of_mem _ (List.mem_cons_self ..), h1,
      by dsimp only; omega⟩
  · exact ⟨(0, 8), List.mem_cons_self .., by decide, by decide⟩

/-- A piece between calls that writes within the cell `w`. -/
theorem St.cell {t u : State} (S : St n m size base s₀ t) (he : e ≤ 2 * n) {rs : List Reg} (K : Keeps rs t u)
    (hrs : ∀ r ∈ rs, r ∈ powerClob) (w : Cell) {len : Nat} (O : Outside base (w.off n) len t.mem u.mem)
    (hl : len ≤ 4 * w.len n e) :
    St n m size base s₀ u ∧ Kept n e base (some w) t.mem u.mem ∧ w32 u.mem base 4 = w32 t.mem base 4 := by
  have b := cell_bound he w
  have h3 := slot_le (n := n) (i := 1) (j := 3) (by decide)
  have hd := slot_header n 3
  exact ⟨S.write K hrs O (.inl ⟨by omega, by omega⟩), kept_out w O hl he S.hz, O.w32 (.inl (by omega)) (by omega)⟩

/-- A multiplication into the cell `w`, slot `o`. -/
theorem mulC_ok {t : State} {o a b : Nat} (S : St n m size base s₀ t) (hn : 6 ≤ n) (he : e ≤ 2 * n) (w : Cell)
    (hwo : w.off n = slot n o) (hwl : w.len n e = 2 * n)
    (ho : 4 ≤ o) (ho7 : o ≤ 7) (ha : 4 ≤ a) (ha7 : a ≤ 7) (hb : 4 ≤ b) (hb7 : b ≤ 7)
    (hB : wordsVal t.mem base (slot n b) n < m) :
    WP isa (VG.Impl.Dsa.X86.Pow.mul n o a b) t fun u => St n m size base s₀ u ∧ u.gpr .esi = t.gpr .esi ∧
      wordsVal u.mem base (slot n o) n < m ∧
      wordsVal u.mem base (slot n o) n * 2 ^ (64 * n) % m =
        wordsVal t.mem base (slot n a) n * wordsVal t.mem base (slot n b) n % m ∧
      Kept n e base (some w) t.mem u.mem ∧ w32 u.mem base 4 = w32 t.mem base 4 := by
  have h := S.ctx
  have cb := h.size_le
  have nw := h.scr.nowrap
  refine WP.mono (mul_ok h S.room' (by omega) ho ho7 ha ha7 hb hb7 hB) fun u ⟨cs, rd, wr, O, L, V⟩ => ?_
  have K : Keeps powerClob t u :=
    ⟨fun r hr => cs r (by revert hr; cases r <;> simp [powerClob, calleeSaved]), rd, wr⟩
  have lo := Nat.mul_le_mul_right (16 * n + 8) ho
  have hi := Nat.mul_le_mul_right (16 * n + 8) ho7
  have C : Context n m base size u := Context.outsS_keep h S.room' K (by decide) (by decide) O
    (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> simp only [calleeScratch, slot_lin] <;> omega_arith)
    (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> simp only [calleeScratch, slot_lin] <;> omega_using [])
  rw [S.esp] at O
  have b8 := slot_bound (n := n) (i := 8) (by decide)
  simp only [stride] at b8
  refine ⟨S.next C K O fun r hr => ⟨(slot n 1, contextBytes n - slot n 1),
      List.mem_cons_of_mem _ (List.mem_cons_self ..), ?_⟩,
    cs .esi (by decide), L, V,
    kept_mul w hwl (show OutsS base (s₀.gpr .esp) [(w.off n, 8 * n), (calleeScratch n, scratchBytes n)] t.mem u.mem by
      rw [hwo]; exact O) S.room nw cb hn he, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> simp only [contextBytes, calleeScratch, scratchBytes, slot_lin] at b8 ⊢ <;> omega_arith
  · exact congrArg BitVec.toNat (O.readW32 S.room nw (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> simp only [calleeScratch, slot_lin] <;> omega_using [])
      (by simp only [contextBytes, slot_lin] at cb; omega_using [cb]))

/-- One in the cell `w`. -/
theorem oneC_ok {t : State} (S : St n m size base s₀ t) (he : e ≤ 2 * n) (w : Cell) (hw : w.len n e = 2 * n) :
    WP isa (one n (w.off n)) t fun u => St n m size base s₀ u ∧
      wordsVal u.mem base (w.off n) n = 1 ∧ Kept n e base (some w) t.mem u.mem := by
  have b := cell_bound he w
  have cb := S.ctx.size_le
  refine WP.mono (one_ok S.ctx.scr S.ctx.modulus.n0 (by omega)) fun u ⟨O, V, K⟩ => ?_
  obtain ⟨Su, Ku, _⟩ := S.cell he K (by decide) w O (by omega)
  exact ⟨Su, V, Ku⟩

/-- A copy of the cell `src` into the cell `dst`. -/
theorem copyC_ok {t : State} (S : St n m size base s₀ t) (he : e ≤ 2 * n) (src dst : Cell)
    (hs : src.len n e = 2 * n) (hd : dst.len n e = 2 * n) (hne : dst ≠ src) :
    WP isa (copyWords n (src.off n) (dst.off n)) t fun u => St n m size base s₀ u ∧
      wordsVal u.mem base (dst.off n) n = wordsVal t.mem base (src.off n) n ∧
      Kept n e base (some dst) t.mem u.mem ∧ w32 u.mem base 4 = w32 t.mem base 4 := by
  have bs := cell_bound he src
  have bd := cell_bound he dst
  have cb := S.ctx.size_le
  have sep := cell_sep he hne
  refine WP.mono (copyWords_ok S.ctx.scr S.ctx.modulus.n0 (by omega) (by omega) (.inr (by omega)))
    fun u ⟨V, O, K⟩ => ?_
  obtain ⟨Su, Ku, W⟩ := S.cell he K (by decide) dst O (by omega)
  exact ⟨Su, V, Ku, W⟩

/-- The selected entry in slot 7. -/
theorem selectC_ok {t : State} (S : St n m size base s₀ t) (he : e ≤ 2 * n) (hw : w32 t.mem base 4 < 4) :
    WP isa (select2 n) t fun u => St n m size base s₀ u ∧ u.gpr .esi = t.gpr .esi ∧
      wordsVal u.mem base (slot n 7) n = wordsVal t.mem base (entryOff n (w32 t.mem base 4)) n ∧
      Kept n e base (some .sel) t.mem u.mem := by
  refine WP.mono (select2_ok S.ctx.scr S.ctx.modulus.n0 S.ctx.size_le hw) fun u ⟨O, V, K⟩ => ?_
  obtain ⟨Su, Ku, _⟩ := S.cell he K (by decide) .sel O (Nat.le_of_eq (by show 8 * n = 4 * (2 * n); omega))
  exact ⟨Su, K.1 .esi (by decide), V, Ku⟩

end

/-! ## The arithmetic of the pass

With `k` bits of each exponent left, `ru` and `rv`, an iteration takes the
result `A` to `A² g^bu y^bv` for their top bits `bu` and `bv`, and leaves the
`k - 1` bits below them: `A^(2^k) g^ru y^rv` does not change (`joint_step`).
The exponents' words hold those bits at the top (`ru 2^i`, after `i`
iterations): their double carries the top bit out (`top_step`).
-/

theorem joint_step (A g y ru rv k : Nat) (hk : 0 < k) :
    (A * A * (g ^ (ru / 2 ^ (k - 1)) * y ^ (rv / 2 ^ (k - 1)))) ^ 2 ^ (k - 1) *
      g ^ (ru % 2 ^ (k - 1)) * y ^ (rv % 2 ^ (k - 1)) = A ^ 2 ^ k * g ^ ru * y ^ rv := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have hA : A ^ 2 ^ (j + 1) = (A * A) ^ 2 ^ j := by
    rw [Nat.pow_succ, Nat.mul_comm, Nat.pow_mul, Nat.pow_two]
  generalize 2 ^ j = P at hA ⊢
  have hu : g ^ ru = (g ^ (ru / P)) ^ P * g ^ (ru % P) := by
    rw [← Nat.pow_mul, ← Nat.pow_add, Nat.mul_comm, Nat.div_add_mod]
  have hv : y ^ rv = (y ^ (rv / P)) ^ P * y ^ (rv % P) := by
    rw [← Nat.pow_mul, ← Nat.pow_add, Nat.mul_comm, Nat.div_add_mod]
  rw [hA, hu, hv]
  simp only [Nat.mul_pow]
  ac_rfl

theorem top_step (r i k W : Nat) (h : W = i + k) (hk : 0 < k) :
    r * 2 ^ i * 2 / 2 ^ W = r / 2 ^ (k - 1) ∧ r * 2 ^ i * 2 % 2 ^ W = r % 2 ^ (k - 1) * 2 ^ (i + 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  subst h
  rw [Nat.add_sub_cancel, show r * 2 ^ i * 2 = r * 2 ^ (i + 1) by rw [Nat.pow_succ, Nat.mul_assoc],
    show 2 ^ (i + (j + 1)) = 2 ^ j * 2 ^ (i + 1) by rw [← Nat.pow_add]; congr 1; omega]
  exact ⟨Nat.mul_div_mul_right _ _ (Nat.two_pow_pos _), Nat.mul_mod_mul_right _ _ _⟩

theorem Kept.refl (n e : Nat) (base : Addr) (w : Option Cell) (m : Mem) : Kept n e base w m m := fun _ _ => rfl

theorem Kept.trans {n e : Nat} {base : Addr} {w : Option Cell} {m₁ m₂ m₃ : Mem} (h₁ : Kept n e base w m₁ m₂)
    (h₂ : Kept n e base w m₂ m₃) : Kept n e base w m₁ m₃ := fun c hc => (h₂ c hc).trans (h₁ c hc)

/-- The entries of `core2`: `R`, `g R`, `y R` and `g y R` modulo `m`. -/
structure Tab (n m : Nat) (base : Addr) (g y : Nat) (mem : Mem) : Prop where
  rR : wordsVal mem base (cellR n) n = 2 ^ (64 * n) % m
  gR : wordsVal mem base (slot n 5) n = g * 2 ^ (64 * n) % m
  yR : wordsVal mem base (slot n 4) n = y * 2 ^ (64 * n) % m
  gyR : wordsVal mem base (cellGY n) n = g * y * 2 ^ (64 * n) % m

theorem Tab.keep {n m e : Nat} {base : Addr} {g y : Nat} {mem mem' : Mem} {w : Option Cell}
    (T : Tab n m base g y mem) (K : Kept n e base w mem mem')
    (hw : w = none ∨ w = some .acc ∨ w = some .sel ∨ w = some .u ∨ w = some .v) : Tab n m base g y mem' := by
  rcases hw with rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨(K.r (by decide)).trans T.rR, (K.g (by decide)).trans T.gR, (K.y (by decide)).trans T.yR,
      (K.gy (by decide)).trans T.gyR⟩

theorem Tab.entry {n m : Nat} {base : Addr} {g y : Nat} {mem : Mem} (T : Tab n m base g y mem) {d : Nat}
    (hd : d < 4) : wordsVal mem base (entryOff n d) n = g ^ (d % 2) * y ^ (d / 2) * 2 ^ (64 * n) % m := by
  have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl
  · simpa [entryOff] using T.rR
  · simpa [entryOff] using T.gR
  · simpa [entryOff] using T.yR
  · simpa [entryOff] using T.gyR

section
variable {n m size e : Nat} {base : Addr} {s₀ : State}

/-- `k` squarings of slot 4, as `squarings_ok`, with the cells they keep. -/
theorem squaringsC_ok {t : State} (hn : 6 ≤ n) (he : e ≤ 2 * n) (j : Nat) :
    ∀ k, St n m size base s₀ t →
    wordsVal t.mem base (slot n 4) n = 2 ^ (64 * n + n * 2 ^ j) % m →
    WP isa (squarings n k) t fun u => St n m size base s₀ u ∧
      wordsVal u.mem base (slot n 4) n = 2 ^ (64 * n + n * 2 ^ (j + k)) % m ∧
      Kept n e base (some .y) t.mem u.mem
  | 0, S, hx => WP.block_nil ⟨S, hx, Kept.refl _ _ _ _ _⟩
  | k + 1, S, hx => by
    refine WP.seq (WP.mono (squaringsC_ok hn he j k S hx) fun u ⟨Su, xu, Ku⟩ => ?_)
    refine WP.mono (mulC_ok (e := e) (o := 4) (a := 4) (b := 4) Su hn he .y rfl rfl (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (by rw [xu]; exact Nat.mod_lt _ (by have := Su.ctx.gt_one; omega)))
      fun w ⟨Sw, _, L, P, K, _⟩ => ⟨Sw, ?_, Ku.trans K⟩
    rw [square_value Su.ctx.coprime xu P L, show j + (k + 1) = (j + k) + 1 from rfl, Nat.pow_succ,
      Nat.mul_comm (2 ^ (j + k)) 2, Nat.mul_left_comm]

/-- The entries, from `R²`, `g` and `y`. -/
theorem table2_ok {t : State} {g y : Nat} (S : St n m size base s₀ t) (hn : 6 ≤ n) (he : e ≤ 2 * n)
    (hr2 : wordsVal t.mem base (slot n 4) n = 2 ^ (128 * n) % m)
    (hg : wordsVal t.mem base (slot n 5) n = g) (hy : wordsVal t.mem base (slot n 7) n = y) :
    WP isa (table2 n) t fun u => St n m size base s₀ u ∧ Tab n m base g y u.mem ∧
      wordsVal u.mem base (slot n 6) n = 2 ^ (64 * n) % m ∧
      val32 u.mem base (slot n 8) e = val32 t.mem base (slot n 8) e ∧
      val32 u.mem base (exp2 n) e = val32 t.mem base (exp2 n) e := by
  have cop := S.ctx.coprime
  have hm1 := S.ctx.gt_one
  have mpos : 0 < m := by omega
  obtain RR : 2 ^ (128 * n) = 2 ^ (64 * n) * 2 ^ (64 * n) := by rw [← Nat.pow_add]; congr 1; omega
  unfold table2
  refine WP.seq (WP.mono (mulC_ok (e := e) (o := 5) (a := 5) (b := 4) S hn he .g rfl rfl (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by rw [hr2]; exact Nat.mod_lt _ mpos))
    fun s₁ ⟨S₁, _, L₁, P₁, K₁, _⟩ => ?_)
  obtain g₁ : wordsVal s₁.mem base (slot n 5) n = g * 2 ^ (64 * n) % m := by
    obtain v := VG.Proof.Bignum.mont_cancel cop (o := wordsVal s₁.mem base (slot n 5) n) (c := g * 2 ^ (64 * n)) (by
      rw [P₁, hr2, hg, Nat.mul_mod_mod, RR, Nat.mul_assoc])
    rwa [Nat.mod_eq_of_lt L₁] at v
  obtain x₁ : wordsVal s₁.mem base (slot n 4) n = 2 ^ (128 * n) % m := by rw [K₁.y (by decide), hr2]
  refine WP.seq (WP.mono (mulC_ok (e := e) (o := 7) (a := 7) (b := 4) S₁ hn he .sel rfl rfl (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by rw [x₁]; exact Nat.mod_lt _ mpos))
    fun s₂ ⟨S₂, _, L₂, P₂, K₂, _⟩ => ?_)
  obtain y₂ : wordsVal s₂.mem base (slot n 7) n = y * 2 ^ (64 * n) % m := by
    obtain v := VG.Proof.Bignum.mont_cancel cop (o := wordsVal s₂.mem base (slot n 7) n) (c := y * 2 ^ (64 * n)) (by
      rw [P₂, x₁, K₁.sel (by decide), hy, Nat.mul_mod_mod, RR, Nat.mul_assoc])
    rwa [Nat.mod_eq_of_lt L₂] at v
  refine WP.seq (WP.mono (oneC_ok (e := e) S₂ he .acc rfl) fun s₃ ⟨S₃, O₃, K₃⟩ => ?_)
  have o₃ : wordsVal s₃.mem base (slot n 6) n = 1 := O₃
  obtain x₃ : wordsVal s₃.mem base (slot n 4) n = 2 ^ (128 * n) % m := by
    rw [K₃.y (by decide), K₂.y (by decide), x₁]
  refine WP.seq (WP.mono (mulC_ok (e := e) (o := 6) (a := 4) (b := 6) S₃ hn he .acc rfl rfl (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by rw [o₃]; exact hm1))
    fun s₄ ⟨S₄, _, L₄, P₄, K₄, _⟩ => ?_)
  obtain r₄ : wordsVal s₄.mem base (slot n 6) n = 2 ^ (64 * n) % m := by
    obtain v := VG.Proof.Dsa.mont_decode cop (A := wordsVal s₃.mem base (slot n 4) n) (a := 2 ^ (64 * n))
      (by rw [x₃, Nat.mod_mod, RR]) (by rw [P₄, o₃])
    rwa [Nat.mod_eq_of_lt L₄] at v
  refine WP.seq (WP.mono (copyC_ok (e := e) S₄ he .acc .r rfl rfl (by decide)) fun s₅ ⟨S₅, V₅, K₅, _⟩ => ?_)
  obtain r₅ : wordsVal s₅.mem base (cellR n) n = 2 ^ (64 * n) % m := V₅.trans r₄
  obtain g₅ : wordsVal s₅.mem base (slot n 5) n = g * 2 ^ (64 * n) % m := by
    rw [K₅.g (by decide), K₄.g (by decide), K₃.g (by decide), K₂.g (by decide), g₁]
  obtain y₅ : wordsVal s₅.mem base (slot n 7) n = y * 2 ^ (64 * n) % m := by
    rw [K₅.sel (by decide), K₄.sel (by decide), K₃.sel (by decide), y₂]
  refine WP.seq (WP.mono (mulC_ok (e := e) (o := 4) (a := 5) (b := 7) S₅ hn he .y rfl rfl (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by rw [y₅]; exact Nat.mod_lt _ mpos))
    fun s₆ ⟨S₆, _, L₆, P₆, K₆, _⟩ => ?_)
  obtain gy₆ : wordsVal s₆.mem base (slot n 4) n = g * y * 2 ^ (64 * n) % m := by
    obtain v := VG.Proof.Dsa.mont_product cop (a := g) (b := y) (by rw [g₅, Nat.mod_mod]) (by rw [y₅, Nat.mod_mod]) P₆
    rwa [Nat.mod_eq_of_lt L₆] at v
  refine WP.seq (WP.mono (copyC_ok (e := e) S₆ he .y .gy rfl rfl (by decide)) fun s₇ ⟨S₇, V₇, K₇, _⟩ => ?_)
  obtain gy₇ : wordsVal s₇.mem base (cellGY n) n = g * y * 2 ^ (64 * n) % m := V₇.trans gy₆
  refine WP.mono (copyC_ok (e := e) S₇ he .sel .y rfl rfl (by decide)) fun u ⟨Su, Vu, Ku, _⟩ => ?_
  have yu : wordsVal u.mem base (slot n 4) n = wordsVal s₇.mem base (slot n 7) n := Vu
  refine ⟨Su, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [Ku.r (by decide), K₇.r (by decide), K₆.r (by decide), r₅]
  · rw [Ku.g (by decide), K₇.g (by decide), K₆.g (by decide), g₅]
  · rw [yu, K₇.sel (by decide), K₆.sel (by decide), y₅]
  · rw [Ku.gy (by decide), gy₇]
  · rw [Ku.acc (by decide), K₇.acc (by decide), K₆.acc (by decide), K₅.acc (by decide), r₄]
  · rw [Ku.u (by decide), K₇.u (by decide), K₆.u (by decide), K₅.u (by decide), K₄.u (by decide),
      K₃.u (by decide), K₂.u (by decide), K₁.u (by decide)]
  · rw [Ku.v (by decide), K₇.v (by decide), K₆.v (by decide), K₅.v (by decide), K₄.v (by decide),
      K₃.v (by decide), K₂.v (by decide), K₁.v (by decide)]

end

/-! ## The exponent's length, from the caller

The window's pass (`coreW`) serves every exponent of its width: it reads the
exponent's length, `4 e` bytes, from its second argument (`expBytes`), at
`[esp + 8]`, where its caller pushed it (`ArgE`). The arguments lie above the
stack pointer and apart from the working space, so every piece of the pass
keeps them (`ArgE.next`): it changes only the working space and the stack
below `esp`.
-/

/-- The body's two arguments at `sp`, its stack pointer: the working space
`base` and the exponent's length in bytes, `4 e`, both apart from the
working space's `size` bytes. -/
structure ArgE (e : Nat) (base : Addr) (size : Nat) (sp : BitVec 32) (u : State) : Prop where
  esp : u.gpr .esp = sp
  fit : sp.toNat + 12 ≤ 2 ^ 32
  rd : InRegions (u.rd ++ u.wr) (argAddr u 1) 4
  apart : Region.Disjoint ⟨VG.X86.Taint.argByte u 0, 12⟩ ⟨base, size⟩
  a0 : arg u 0 = BitVec.ofNat 32 base.toNat
  a1 : arg u 1 = BitVec.ofNat 32 (4 * e)

theorem ArgE.read {e size : Nat} {base : Addr} {sp : BitVec 32} {u : State} (A : ArgE e base size sp u) :
    readSrc u expBytes = some (BitVec.ofNat 32 (4 * e)) := by
  change u.load32 (argAddr u 1) = _
  simp only [State.load32, A.rd, ↓reduceIte]
  exact congrArg some A.a1

/-- A byte of the arguments is outside the working space. -/
theorem argByte_ofs {base : Addr} {u : State} {size k : Nat}
    (apart : Region.Disjoint ⟨VG.X86.Taint.argByte u 0, 12⟩ ⟨base, size⟩) (hk : k < 12) :
    size ≤ ofs base (VG.X86.Taint.argByte u k) := by
  have hb : (VG.X86.Taint.argByte u k - VG.X86.Taint.argByte u 0).toNat = k := by
    simp only [VG.X86.Taint.argByte, BitVec.add_zero]
    rw [Mem.sub_ofNat_toNat _ (by omega)]
  have := apart (VG.X86.Taint.argByte u k) (by simp only [Region.Contains]; omega)
  simp only [Region.Contains, ofs] at this ⊢
  omega

/-- A byte of the arguments is not among the 96 below the stack pointer. -/
theorem argByte_above {u : State} {k : Nat} (fit : (u.gpr .esp).toNat + 12 ≤ 2 ^ 32)
    (low : 96 ≤ (u.gpr .esp).toNat) (hk : k < 12) :
    ¬ (below (u.gpr .esp) 96).Contains (VG.X86.Taint.argByte u k) 1 := by
  simp only [Region.Contains, VG.X86.Taint.argByte]
  rw [VG.X86.Taint.sub_setWidth low]
  have hs := (u.gpr .esp).isLt
  have e : ((u.gpr .esp).setWidth 64 + BitVec.ofNat 64 k -
      ((u.gpr .esp).setWidth 64 - BitVec.ofNat 64 96)).toNat = 96 + k := by
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  rw [e]; omega

/-- The arguments in a state `v` whose arguments' bytes, stack pointer and
regions are `u`'s. -/
theorem ArgE.transfer {e size : Nat} {base : Addr} {sp : BitVec 32} {u v : State} (A : ArgE e base size sp u)
    (hsp : v.gpr .esp = u.gpr .esp) (hrd : v.rd = u.rd) (hwr : v.wr = u.wr)
    (bytes : ∀ k, 4 ≤ k → k < 12 → v.mem (VG.X86.Taint.argByte u k) = u.mem (VG.X86.Taint.argByte u k)) :
    ArgE e base size sp v := by
  have hb : ∀ k, VG.X86.Taint.argByte v k = VG.X86.Taint.argByte u k := fun k => by
    simp only [VG.X86.Taint.argByte, hsp]
  have ha : ∀ i, argAddr v i = argAddr u i := fun i => by simp only [argAddr, hsp]
  have args : ∀ i, i < 2 → arg v i = arg u i := by
    intro i hi
    simp only [arg, ha]
    refine Mem.readW_congr fun j hj => ?_
    have e := VG.X86.Taint.argByte_eq (s := u) (n := 12) (by rw [A.esp]; exact A.fit) (k := 4 + 4 * i + j)
      (by omega) (by omega)
    rw [show (4 + 4 * i + j - 4) / 4 = i by omega, show (4 + 4 * i + j - 4) % 4 = j by omega] at e
    rw [← e]
    exact bytes _ (by omega) (by omega)
  refine ⟨hsp.trans A.esp, A.fit, ?_, ?_, ?_, ?_⟩
  · rw [hrd, hwr, ha]; exact A.rd
  · rw [hb]; exact A.apart
  · rw [args 0 (by decide)]; exact A.a0
  · rw [args 1 (by decide)]; exact A.a1

/-- A state of the pass keeps the arguments of its start. -/
theorem St.argByte {n m size k : Nat} {base : Addr} {s₀ v : State} (S : St n m size base s₀ v)
    (fit : (s₀.gpr .esp).toNat + 12 ≤ 2 ^ 32)
    (apart : Region.Disjoint ⟨VG.X86.Taint.argByte s₀ 0, 12⟩ ⟨base, contextBytes n⟩) (hk : k < 12) :
    v.mem (VG.X86.Taint.argByte s₀ k) = s₀.mem (VG.X86.Taint.argByte s₀ k) := by
  have o₁ := argByte_ofs apart hk
  refine S.mem _ (fun r hr => ?_) (argByte_above fit S.room.low hk)
  simp only [coreRanges, List.mem_cons, List.not_mem_nil, or_false] at hr
  have : 8 ≤ slot n 1 ∧ slot n 1 ≤ contextBytes n := by simp only [contextBytes, slot_lin]; omega
  rcases hr with rfl | rfl <;> dsimp only <;> omega

/-- The arguments of the pass's start, in any of its states. -/
theorem ArgE.of_st {n m size e : Nat} {base : Addr} {sp : BitVec 32} {s₀ v : State}
    (A : ArgE e base (contextBytes n) sp s₀) (Sv : St n m size base s₀ v) : ArgE e base (contextBytes n) sp v :=
  A.transfer Sv.esp Sv.keeps.2.1 Sv.keeps.2.2 fun k _ hk =>
    Sv.argByte (by rw [A.esp]; exact A.fit) A.apart hk

/-- A piece of the pass keeps the arguments. -/
theorem ArgE.next {n m size e : Nat} {base : Addr} {sp : BitVec 32} {s₀ u v : State}
    (Su : St n m size base s₀ u) (Sv : St n m size base s₀ v) (A : ArgE e base (contextBytes n) sp u) :
    ArgE e base (contextBytes n) sp v := by
  have hsp : u.gpr .esp = s₀.gpr .esp := Su.esp
  have hb : ∀ k, VG.X86.Taint.argByte u k = VG.X86.Taint.argByte s₀ k := fun k => by
    simp only [VG.X86.Taint.argByte, hsp]
  have fit : (s₀.gpr .esp).toNat + 12 ≤ 2 ^ 32 := by rw [← hsp, A.esp]; exact A.fit
  have apart : Region.Disjoint ⟨VG.X86.Taint.argByte s₀ 0, 12⟩ ⟨base, contextBytes n⟩ := by
    rw [← hb]; exact A.apart
  refine A.transfer (Sv.esp.trans hsp.symm) (Sv.keeps.2.1.trans Su.keeps.2.1.symm)
    (Sv.keeps.2.2.trans Su.keeps.2.2.symm) fun k _ hk => ?_
  rw [hb, Sv.argByte fit apart hk, Su.argByte fit apart hk]

/-- The address `[r + d]`, with `r` at `4 i` bytes into the working space. -/
theorem ea_atReg {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) {r : Reg} {i d : Nat}
    (hp : s.gpr r = s.gpr .edi + BitVec.ofNat 32 (4 * i)) (hd : 4 * i + d + 4 ≤ size) :
    s.ea (at_ r d) = off base (4 * i + d) := by
  change ((s.gpr r + BitVec.ofNat 32 d).setWidth 64) = _
  rw [hp, Offset.add_add]
  exact hs.ea (by omega)

/-- A load of the working space through `r`, at `4 i` bytes into it. -/
theorem readSrc_atReg {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) {r : Reg} {i d : Nat}
    (hp : s.gpr r = s.gpr .edi + BitVec.ofNat 32 (4 * i)) (hd : 4 * i + d + 4 ≤ size) :
    readSrc s (.mem (at_ r d)) = some (s.mem.readW (off base (4 * i + d)) 32) := by
  show s.load32 (s.ea (at_ r d)) = _
  rw [ea_atReg hs hp hd, State.load32, ite_eq_left_iff.mpr fun h => absurd (hs.read hd) h]

/-- A load of the working space through `eax`, at `4 i` bytes into it. -/
theorem readSrc_atEax {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) {i d : Nat}
    (hp : s.gpr .eax = s.gpr .edi + BitVec.ofNat 32 (4 * i)) (hd : 4 * i + d + 4 ≤ size) :
    readSrc s (.mem (at_ .eax d)) = some (s.mem.readW (off base (4 * i + d)) 32) := by
  have ea : s.ea (at_ .eax d) = off base (4 * i + d) := by
    change ((s.gpr .eax + BitVec.ofNat 32 d).setWidth 64) = _
    rw [hp, Offset.add_add]
    exact hs.ea (by omega)
  show s.load32 (s.ea (at_ .eax d)) = _
  rw [ea, State.load32, ite_eq_left_iff.mpr fun h => absurd (hs.read hd) h]

/-- The second argument is read through the stack pointer, from memory and
regions that a change of other registers keeps. -/
theorem readSrc_expBytes {s t : State} (hsp : t.gpr .esp = s.gpr .esp) (hm : t.mem = s.mem)
    (hrd : t.rd = s.rd) (hwr : t.wr = s.wr) : readSrc t expBytes = readSrc s expBytes := by
  change t.load32 (argAddr t 1) = s.load32 (argAddr s 1)
  have ha : argAddr t 1 = argAddr s 1 := by simp only [argAddr, hsp]
  unfold State.load32
  rw [ha, hm, hrd, hwr]

/-- `shiftOne_ok`, for `shiftOneE`: the `k` words at `o` times 2, modulo
their width, the second argument being `4 k`. -/
theorem shiftOneE_ok {s : State} {base : Addr} {size k o : Nat} (hs : Scr s base size)
    (hk : 0 < k) (ho : o + 4 * k ≤ size) (hr : readSrc s expBytes = some (BitVec.ofNat 32 (4 * k))) :
    WP isa (shiftOneE o) s fun t =>
      Outside base o (4 * k) s.mem t.mem ∧
      val32 t.mem base o k = val32 s.mem base o k * 2 % 2 ^ (32 * k) ∧
      Keeps [.eax, .ebx, .ecx, .edx, .ebp] s t := by
  have hn := hs.nowrap
  have hk32 : 4 * k < 2 ^ 32 := by have := hs.size_lt; omega_using [ho, this]
  have t2 : ∀ x : BitVec 32, (x + x).toNat = x.toNat * 2 % 2 ^ 32 := fun x => by
    rw [BitVec.toNat_add]; congr 1; omega
  unfold shiftOneE
  refine WP.seq (wp_movS rfl fun s₁ u₁ _ => wp_movS rfl fun s₂ u₂ _ => wp_movS rfl fun s₃ u₃ _ => ?_)
  have k₃ : Keeps [.eax, .ebx, .ecx, .edx, .ebp] s s₃ :=
    ((u₁.keeps.mono (by decide)).trans (u₂.keeps.mono (by decide))).trans (u₃.keeps.mono (by decide))
  have m₃ : s₃.mem = s.mem := u₃.mem.trans (u₂.mem.trans u₁.mem)
  refine wp_addS ((readSrc_expBytes (k₃.1 _ (by decide)) m₃ k₃.2.1 k₃.2.2).trans hr) fun s₄ u₄ _ => WP.block_nil ?_
  have k₄ : Keeps [.eax, .ebx, .ecx, .edx, .ebp] s s₄ := k₃.trans (u₄.keeps.mono (by decide))
  -- The invariant after `j` words: those words doubled, the bit carried out in `ecx`.
  let P : Nat → State → Prop := fun j t => Keeps [.eax, .ebx, .ecx, .edx, .ebp] s t ∧
      Outside base o (4 * j) s.mem t.mem ∧
      val32 t.mem base o j = val32 s.mem base o j * 2 % 2 ^ (32 * j) ∧
      (t.gpr .ecx).toNat = val32 s.mem base o j * 2 / 2 ^ (32 * j) ∧
      t.gpr .ebx = t.gpr .edi + BitVec.ofNat 32 (4 * j) ∧ t.gpr .edx = t.gpr .edi + BitVec.ofNat 32 (4 * k)
  have p₀ : P 0 s₄ := by
    have e₁ : s₄.gpr .edi = s.gpr .edi := by
      rw [u₄.other _ (by decide), u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide)]
    have e₂ : s₄.gpr .ebx = s.gpr .edi := by
      rw [u₄.other _ (by decide), u₃.other _ (by decide), u₂.gpr, u₁.other _ (by decide)]
    have e₃ : s₄.gpr .edx = s.gpr .edi + BitVec.ofNat 32 (4 * k) := by
      rw [u₄.gpr, u₃.gpr, u₂.other _ (by decide), u₁.other _ (by decide)]
    have e₄ : s₄.gpr .ecx = 0 := by
      rw [u₄.other _ (by decide), u₃.other _ (by decide), u₂.other _ (by decide), u₁.gpr]
    refine ⟨k₄, by rw [u₄.mem, m₃]; exact VG.Proof.Mont.Outside.refl _ _ _ _,
      by simp only [val32, Nat.zero_mul, Nat.zero_mod], ?_, ?_, ?_⟩
    · rw [e₄]; simp only [val32, Nat.zero_mul, Nat.zero_div]; rfl
    · rw [e₁, e₂]; simp
    · rw [e₁, e₃]
  refine WP.loop (M := isa) (fun m t => ∃ j, m = k - j ∧ j < k ∧ P j t) ?_ k s₄ ⟨0, rfl, hk, p₀⟩
  rintro m t ⟨j, rfl, hj, K, O, V, C, ej, edx⟩
  have ht := hs.of_keeps K (by decide)
  have word : w32 t.mem base (o + 4 * j) = w32 s.mem base (o + 4 * j) :=
    O.w32 (by omega_using []) (by omega_using [ho, hn, hj])
  have hc2 : val32 s.mem base o j * 2 / 2 ^ (32 * j) < 2 :=
    (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2 (by have := val32_lt s.mem base o j; omega_using [this])
  have hw := (t.mem.readW (off base (o + 4 * j)) 32).isLt
  refine wp_addS rfl fun s₅ u₅ c₅ => ?_
  refine wp_movS (readSrc_atReg (ht.of_keeps u₅.keeps (by decide)) (r := .ebx) (i := j) (d := o)
    (by rw [u₅.other _ (by decide), u₅.other _ (by decide)]; exact ej) (by omega_using [ho, hj]))
    fun s₆ u₆ f₆ => ?_
  refine wp_adcS rfl (f₆.trans c₅) fun s₇ u₇ c₇ => ?_
  have k₇ : Keeps [.eax, .ecx] t s₇ := ((u₅.keeps.mono (by decide)).widen u₆.keeps).widen u₇.keeps
  have hs₇ := ht.of_keeps k₇ (by decide)
  have ej₇ : s₇.gpr .ebx = s₇.gpr .edi + BitVec.ofNat 32 (4 * j) := by
    rw [k₇.1 _ (by decide), k₇.1 _ (by decide)]; exact ej
  refine wp_storeS (ea_atReg hs₇ ej₇ (d := o) (by omega_using [ho, hj]))
    (hs₇.write (d := 4 * j + o) (n := 4) (by omega_using [ho, hj])) fun s₈ m₈ => ?_
  refine wp_movS rfl fun s₉ u₉ f₉ => ?_
  refine wp_adcS rfl (f₉.trans (m₈.cf.trans c₇)) fun s₁₀ u₁₀ _ => ?_
  refine wp_addS rfl fun s₁₁ u₁₁ _ => ?_
  refine wp_cmpS rfl fun u f₁₂ z₁₂ => WP.block_nil ?_
  have mem₇ : s₇.mem = t.mem := by rw [u₇.mem, u₆.mem, u₅.mem]
  have memu : u.mem = s₈.mem := by rw [f₁₂.mem, u₁₁.mem, u₁₀.mem, u₉.mem]
  have k₁₂ : Keeps [.eax, .ebx, .ecx, .edx, .ebp] t u :=
    ((((k₇.mono (by decide)).trans (m₈.keeps _)).trans ((u₉.keeps.mono (by decide)).trans
      (u₁₀.keeps.mono (by decide)))).trans (u₁₁.keeps.mono (by decide))).trans (f₁₂.keeps _)
  have edi₁₁ : s₁₁.gpr .edi = t.gpr .edi := by
    rw [u₁₁.other _ (by decide), u₁₀.other _ (by decide), u₉.other _ (by decide), m₈.gpr, k₇.1 _ (by decide)]
  have ebx₁₁ : s₁₁.gpr .ebx = t.gpr .edi + BitVec.ofNat 32 (4 * j) + 4 := by
    rw [u₁₁.gpr, u₁₀.other _ (by decide), u₉.other _ (by decide), m₈.gpr, k₇.1 _ (by decide), ej]
  have edx₁₁ : s₁₁.gpr .edx = t.gpr .edi + BitVec.ofNat 32 (4 * k) := by
    rw [u₁₁.other _ (by decide), u₁₀.other _ (by decide), u₉.other _ (by decide), m₈.gpr, k₇.1 _ (by decide), edx]
  -- The carry in: `ecx + 0xFFFFFFFF` carries exactly when the bit in `ecx` is set.
  have cin : (decide (2 ^ 32 ≤ (t.gpr .ecx).toNat + (0xFFFFFFFF : BitVec 32).toNat)).toNat =
      val32 s.mem base o j * 2 / 2 ^ (32 * j) := by
    rw [C, show (0xFFFFFFFF : BitVec 32).toNat = 2 ^ 32 - 1 from rfl]
    rcases Nat.lt_or_ge (val32 s.mem base o j * 2 / 2 ^ (32 * j)) 1 with h | h
    · rw [decide_eq_false (by omega_using [h])]; simp only [Bool.toNat_false]; omega_using [h]
    · rw [decide_eq_true (by omega_using [h])]; simp only [Bool.toNat_true]; omega_using [h, hc2]
  have eax₆ : s₆.gpr .eax = t.mem.readW (off base (o + 4 * j)) 32 := by
    rw [u₆.gpr, u₅.mem, Nat.add_comm (4 * j)]
  have next : P (j + 1) u := by
    refine ⟨K.trans k₁₂, ?_, ?_, ?_, ?_, ?_⟩
    · rw [memu, m₈.mem, mem₇, Nat.add_comm (4 * j)]
      exact (O.mono (Nat.le_refl _) (by omega_using [])).trans
        ((writeW32_outside _ _ _ (by omega_using [ho, hn, hj])).mono (by omega_using []) (by omega_using []))
    · have value : (s₇.gpr .eax).toNat =
          w32 s.mem base (o + 4 * j) * 2 % 2 ^ 32 + val32 s.mem base o j * 2 / 2 ^ (32 * j) := by
        rw [u₇.gpr, add3_toNat, eax₆, cin]
        change (w32 t.mem base (o + 4 * j) + w32 t.mem base (o + 4 * j) + _) % 2 ^ 32 = _
        rw [word]
        omega_using [hc2]
      rw [memu, m₈.mem, mem₇, Nat.add_comm (4 * j), val32_store hn (by omega_using [ho, hj]), V, value,
        val32_succ, pow32_succ, Nat.mul_comm (2 ^ 32),
        shift_top_scale (by decide) (by decide) (Nat.two_pow_pos _) (val32_lt _ _ _ _)]
    · rw [f₁₂.gpr, u₁₁.other _ (by decide), u₁₀.gpr, u₉.gpr, add3_toNat, top_bit32,
        eax₆, cin]
      change (0 + 0 + (decide (2 ^ 32 ≤ w32 t.mem base (o + 4 * j) + w32 t.mem base (o + 4 * j) +
        val32 s.mem base o j * 2 / 2 ^ (32 * j))).toNat) % 2 ^ 32 = _
      rw [word]
      have hw' : w32 s.mem base (o + 4 * j) < 2 ^ 32 := by rw [← word]; exact hw
      rcases Nat.lt_or_ge (w32 s.mem base (o + 4 * j)) (2 ^ 31) with h | h
      · rw [decide_eq_false (by omega_using [h, hc2])]; simp only [Bool.toNat_false]
        rw [Nat.div_eq_of_lt h]
      · rw [decide_eq_true (by omega_using [h])]; simp only [Bool.toNat_true]
        omega_using [h, hw']
    · rw [f₁₂.gpr, ebx₁₁, edi₁₁, row_ebp]
    · rw [f₁₂.gpr, edx₁₁, edi₁₁]
  rw [ebx₁₁, edx₁₁, row_zf _ hj hk32] at z₁₂
  by_cases hjk : j + 1 = k
  · refine .inl ⟨by simp only [eval, z₁₂, hjk, decide_true, Option.map_some, Bool.not_true], ?_⟩
    obtain ⟨Ku, Ou, Vu, _⟩ := hjk ▸ next
    exact ⟨Ou, Vu, Ku⟩
  · exact .inr ⟨by simp only [eval, z₁₂, hjk, decide_false, Option.map_some, Bool.not_false],
      k - (j + 1), by omega_using [hj], j + 1, rfl, by omega_using [hj, hjk], next⟩

section
variable {n m size e : Nat} {base : Addr} {s₀ : State}

/-- The exponent in the cell `w` (`u` or `v`) shifted up by a bit, its length
the second argument. -/
theorem shiftEC_ok {t : State} (S : St n m size base s₀ t) (A : ArgE e base (contextBytes n) (s₀.gpr .esp) t) (he0 : 0 < e)
    (he : e ≤ 2 * n) (w : Cell) (hw : w.len n e = e) :
    WP isa (shiftOneE (w.off n)) t fun u => St n m size base s₀ u ∧ u.gpr .esi = t.gpr .esi ∧
      val32 u.mem base (w.off n) e = val32 t.mem base (w.off n) e * 2 % 2 ^ (32 * e) ∧
      Kept n e base (some w) t.mem u.mem := by
  have b := (cell_bound he w).2
  rw [hw] at b
  have cb := S.ctx.size_le
  refine WP.mono (shiftOneE_ok S.ctx.scr he0 (by omega) A.read) fun u ⟨O, V, K⟩ => ?_
  obtain ⟨Su, Ku, _⟩ := S.cell he K (by decide) w O (Nat.le_of_eq (by rw [hw]))
  exact ⟨Su, K.1 .esi (by decide), V, Ku⟩

end

/-! ## The power by a window of two bits

`coreW` is `core2`'s pass over one exponent, two bits an iteration: its
entries are `core2`'s for `y = g²` (`tableW_ok`), the window `d` of the
exponent's top two bits selects `g^(d mod 2) y^(d / 2) = g^d`, and an
iteration takes the result `A` to `A⁴ g^d` (`win_step`).
-/

theorem shr30_nat (x : BitVec 32) : (x >>> 30).toNat = x.toNat / 2 ^ 30 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

/-- The top two bits of `j + 1` words. -/
theorem top_bits32 (m : Mem) (base : Addr) (d j : Nat) :
    val32 m base d (j + 1) * 4 / 2 ^ (32 * (j + 1)) = w32 m base (d + 4 * j) / 2 ^ 30 := by
  have hP : 0 < 2 ^ (32 * j) := Nat.two_pow_pos _
  have hV := val32_lt m base d j
  have hq : val32 m base d j * 4 / 2 ^ (32 * j) < 4 := (Nat.div_lt_iff_lt_mul hP).2 (by omega)
  rw [val32_succ, pow32_succ, Nat.mul_comm (2 ^ 32), ← Nat.div_div_eq_div_mul, Nat.add_mul,
    Nat.mul_assoc, Nat.add_mul_div_left _ _ hP]
  generalize val32 m base d j * 4 / 2 ^ (32 * j) = q at hq
  omega

/-- The window word: the exponent's top two bits, from its top word, at the
second argument's `4 e` bytes into it. -/
theorem digitW_ok {s : State} {base : Addr} {size n e : Nat} (hs : Scr s base size) (he : 0 < e)
    (hu : slot n 8 + 4 * e ≤ size) (hr : readSrc s expBytes = some (BitVec.ofNat 32 (4 * e))) :
    WP isa (.block (digitW n)) s fun t => Outside base 4 4 s.mem t.mem ∧
      w32 t.mem base 4 = w32 s.mem base (slot n 8 + 4 * (e - 1)) / 2 ^ 30 ∧ Keeps [.eax, .ecx] s t := by
  have h8 := slot_header n 8
  unfold digitW windowOffset
  refine wp_movS hr fun s₁ u₁ _ => ?_
  refine wp_addS rfl fun s₂ u₂ _ => ?_
  have k₂ : Keeps [.eax, .ecx] s s₂ := (u₁.keeps.mono (by decide)).trans (u₂.keeps.mono (by decide))
  have hs₂ := hs.of_keeps k₂ (by decide)
  have hp : s₂.gpr .eax = s₂.gpr .edi + BitVec.ofNat 32 (4 * e) := by
    rw [u₂.gpr, u₁.gpr, u₂.other _ (by decide), u₁.other _ (by decide), BitVec.add_comm]
  refine wp_movS (readSrc_atEax hs₂ hp (d := slot n 8 - 4) (by omega)) fun s₃ u₃ _ => ?_
  refine wp_shr (by decide) fun s₄ u₄ _ => ?_
  have k₄ : Keeps [.eax, .ecx] s s₄ := (k₂.trans (u₃.keeps.mono (by decide))).trans (u₄.keeps.mono (by decide))
  have m₄ : s₄.mem = s.mem := u₄.mem.trans (u₃.mem.trans (u₂.mem.trans u₁.mem))
  have hs₄ := hs.of_keeps k₄ (by decide)
  refine wp_storeS (hs₄.ea (d := 4) (by omega)) (hs₄.write (d := 4) (n := 4) (by omega)) fun t mt =>
    WP.block_nil ⟨?_, ?_, k₄.trans (mt.keeps _)⟩
  · rw [mt.mem, m₄]; exact writeW32_outside _ _ _ (by decide)
  · show (t.mem.readW (off base 4) 32).toNat = _
    rw [mt.mem, Mem.readW_writeW_self32, u₄.gpr, shr30_nat, u₃.gpr, u₂.mem, u₁.mem,
      show 4 * e + (slot n 8 - 4) = slot n 8 + 4 * (e - 1) by omega]

theorem win_entry (g d : Nat) : g ^ (d % 2) * (g * g) ^ (d / 2) = g ^ d := by
  rw [← Nat.pow_two, ← Nat.pow_mul, ← Nat.pow_add, Nat.mod_add_div]

theorem win_step (A g r k : Nat) (hk : 2 ≤ k) :
    (A * A * (A * A) * g ^ (r / 2 ^ (k - 2))) ^ 2 ^ (k - 2) * g ^ (r % 2 ^ (k - 2)) = A ^ 2 ^ k * g ^ r := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  rw [Nat.add_sub_cancel]
  have hA : A ^ 2 ^ (j + 2) = (A * A * (A * A)) ^ 2 ^ j := by
    rw [Nat.pow_add, Nat.mul_comm, Nat.pow_mul]
    congr 1
    rw [show (2 : Nat) ^ 2 = 2 + 2 from rfl, Nat.pow_add, Nat.pow_two]
  generalize 2 ^ j = P at hA ⊢
  have hu : g ^ r = (g ^ (r / P)) ^ P * g ^ (r % P) := by
    rw [← Nat.pow_mul, ← Nat.pow_add, Nat.mul_comm, Nat.div_add_mod]
  rw [hA, hu]
  simp only [Nat.mul_pow]
  ac_rfl

theorem top2_digit (r i k W : Nat) (h : W = i + k) (hk : 2 ≤ k) :
    r * 2 ^ i * 4 / 2 ^ W = r / 2 ^ (k - 2) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  subst h
  rw [Nat.add_sub_cancel, show r * 2 ^ i * 4 = r * 2 ^ (i + 2) by rw [Nat.pow_add, Nat.mul_assoc],
    show 2 ^ (i + (j + 2)) = 2 ^ j * 2 ^ (i + 2) by rw [← Nat.pow_add]; congr 1; omega]
  exact Nat.mul_div_mul_right _ _ (Nat.two_pow_pos _)

section
variable {n m size e : Nat} {base : Addr} {s₀ : State}

theorem digitWC_ok {t : State} (S : St n m size base s₀ t) (A : ArgE e base (contextBytes n) (s₀.gpr .esp) t) (he0 : 0 < e)
    (he : e ≤ 2 * n) :
    WP isa (.block (digitW n)) t fun u => St n m size base s₀ u ∧ u.gpr .esi = t.gpr .esi ∧
      w32 u.mem base 4 = val32 t.mem base (slot n 8) e * 4 / 2 ^ (32 * e) ∧
      Kept n e base none t.mem u.mem := by
  have bu : slot n 8 + 4 * e ≤ contextBytes n := (cell_bound he .u).2
  have cb := S.ctx.size_le
  refine WP.mono (digitW_ok S.ctx.scr he0 (by omega) A.read) fun u ⟨O, V, K⟩ => ?_
  refine ⟨S.write K (by decide) O (.inr ⟨rfl, rfl⟩), K.1 .esi (by decide), ?_, kept_hdr O he S.hz⟩
  obtain ⟨j, rfl⟩ : ∃ j, e = j + 1 := ⟨e - 1, by omega⟩
  rw [V, top_bits32]
  rfl

/-- The entries `R`, `g R`, `g² R` and `g³ R`: `core2`'s for `y = g²`. -/
theorem tableW_ok {t : State} {g : Nat} (S : St n m size base s₀ t) (hn : 6 ≤ n) (he : e ≤ 2 * n)
    (hr2 : wordsVal t.mem base (slot n 4) n = 2 ^ (128 * n) % m)
    (hg : wordsVal t.mem base (slot n 5) n = g) :
    WP isa (tableW n) t fun u => St n m size base s₀ u ∧ Tab n m base g (g * g) u.mem ∧
      wordsVal u.mem base (slot n 6) n = 2 ^ (64 * n) % m ∧
      val32 u.mem base (slot n 8) e = val32 t.mem base (slot n 8) e := by
  have cop := S.ctx.coprime
  have hm1 := S.ctx.gt_one
  have mpos : 0 < m := by omega
  unfold tableW
  refine WP.seq (WP.mono (copyC_ok (e := e) S he .g .sel rfl rfl (by decide)) fun s₁ ⟨S₁, V₁, K₁, _⟩ => ?_)
  have y₁ : wordsVal s₁.mem base (slot n 7) n = g := V₁.trans hg
  refine WP.seq (WP.mono (table2_ok (e := e) (g := g) (y := g) S₁ hn he (by rw [K₁.y (by decide), hr2])
    (by rw [K₁.g (by decide), hg]) y₁) fun s₂ ⟨S₂, T₂, A₂, U₂, _⟩ => ?_)
  refine WP.seq (WP.mono (mulC_ok (e := e) (o := 7) (a := 4) (b := 5) S₂ hn he .sel rfl rfl (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by rw [T₂.gR]; exact Nat.mod_lt _ mpos))
    fun s₃ ⟨S₃, _, L₃, P₃, K₃, _⟩ => ?_)
  obtain q₃ : wordsVal s₃.mem base (slot n 7) n = g * g * 2 ^ (64 * n) % m := by
    obtain v := VG.Proof.Dsa.mont_product cop (a := g) (b := g) (by rw [T₂.yR, Nat.mod_mod])
      (by rw [T₂.gR, Nat.mod_mod]) P₃
    rwa [Nat.mod_eq_of_lt L₃] at v
  refine WP.seq (WP.mono (copyC_ok (e := e) S₃ he .sel .y rfl rfl (by decide)) fun s₄ ⟨S₄, V₄, K₄, _⟩ => ?_)
  have y₄ : wordsVal s₄.mem base (slot n 4) n = g * g * 2 ^ (64 * n) % m := V₄.trans q₃
  have g₄ : wordsVal s₄.mem base (slot n 5) n = g * 2 ^ (64 * n) % m := by
    rw [K₄.g (by decide), K₃.g (by decide), T₂.gR]
  have q₄ : wordsVal s₄.mem base (slot n 7) n = g * g * 2 ^ (64 * n) % m := by
    rw [K₄.sel (by decide), q₃]
  refine WP.seq (WP.mono (mulC_ok (e := e) (o := 7) (a := 7) (b := 5) S₄ hn he .sel rfl rfl (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by rw [g₄]; exact Nat.mod_lt _ mpos))
    fun s₅ ⟨S₅, _, L₅, P₅, K₅, _⟩ => ?_)
  obtain c₅ : wordsVal s₅.mem base (slot n 7) n = g * (g * g) * 2 ^ (64 * n) % m := by
    obtain v := VG.Proof.Dsa.mont_product cop (a := g * g) (b := g) (by rw [q₄, Nat.mod_mod])
      (by rw [g₄, Nat.mod_mod]) P₅
    rwa [Nat.mod_eq_of_lt L₅, Nat.mul_comm (g * g) g] at v
  refine WP.mono (copyC_ok (e := e) S₅ he .sel .gy rfl rfl (by decide)) fun u ⟨Su, Vu, Ku, _⟩ => ?_
  have gyu : wordsVal u.mem base (cellGY n) n = wordsVal s₅.mem base (slot n 7) n := Vu
  refine ⟨Su, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [Ku.r (by decide), K₅.r (by decide), K₄.r (by decide), K₃.r (by decide), T₂.rR]
  · rw [Ku.g (by decide), K₅.g (by decide), g₄]
  · rw [Ku.y (by decide), K₅.y (by decide), y₄]
  · rw [gyu, c₅]
  · rw [Ku.acc (by decide), K₅.acc (by decide), K₄.acc (by decide), K₃.acc (by decide), A₂]
  · rw [Ku.u (by decide), K₅.u (by decide), K₄.u (by decide), K₃.u (by decide), U₂, K₁.u (by decide)]

/-- An iteration, with `2 c` bits of the exponent left after `i`. -/
theorem stepW_ok {t : State} {g A r i c : Nat} (S : St n m size base s₀ t)
    (Ag : ArgE e base (contextBytes n) (s₀.gpr .esp) t) (hn : 6 ≤ n) (he0 : 0 < e)
    (he : e ≤ 2 * n) (T : Tab n m base g (g * g) t.mem)
    (hA : wordsVal t.mem base (slot n 6) n = A * 2 ^ (64 * n) % m)
    (hU : val32 t.mem base (slot n 8) e = r * 2 ^ i)
    (hik : 32 * e = i + 2 * c) (hc0 : 0 < c) (hr : r < 2 ^ (2 * c))
    (hc32 : c < 2 ^ 32) (hc : t.gpr .esi = BitVec.ofNat 32 c) :
    WP isa (stepW n) t fun u => St n m size base s₀ u ∧ ArgE e base (contextBytes n) (s₀.gpr .esp) u ∧
      Tab n m base g (g * g) u.mem ∧
      u.gpr .esi = BitVec.ofNat 32 (c - 1) ∧ u.zf = some (decide (c = 1)) ∧
      wordsVal u.mem base (slot n 6) n =
        A * A * (A * A) * g ^ (r / 2 ^ (2 * c - 2)) * 2 ^ (64 * n) % m ∧
      val32 u.mem base (slot n 8) e = r % 2 ^ (2 * c - 2) * 2 ^ (i + 2) := by
  have cop := S.ctx.coprime
  have hm1 := S.ctx.gt_one
  have mpos : 0 < m := by omega
  have dg := top2_digit r i (2 * c) (32 * e) hik (by omega)
  obtain ⟨_, t₁⟩ := top_step r i (2 * c) (32 * e) hik (by omega)
  obtain ⟨_, t₂⟩ := top_step (r % 2 ^ (2 * c - 1)) (i + 1) (2 * c - 1) (32 * e) (by omega) (by omega)
  have mm : r % 2 ^ (2 * c - 1) % 2 ^ (2 * c - 1 - 1) = r % 2 ^ (2 * c - 2) := by
    rw [show 2 * c - 1 - 1 = 2 * c - 2 by omega]
    exact Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega))
  rw [mm, show i + 1 + 1 = i + 2 by omega] at t₂
  have e2 : 2 ^ (2 * c) = 4 * 2 ^ (2 * c - 2) := by
    obtain ⟨j, hj⟩ : ∃ j, 2 * c = j + 2 := ⟨2 * c - 2, by omega⟩
    rw [hj, Nat.add_sub_cancel, Nat.pow_add, Nat.mul_comm]
  have bd : r / 2 ^ (2 * c - 2) < 4 := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2 (by omega)
  generalize r / 2 ^ (2 * c - 2) = d at dg bd ⊢
  unfold stepW
  refine WP.seq (WP.mono (mulC_ok (e := e) (o := 6) (a := 6) (b := 6) S hn he .acc rfl rfl (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by rw [hA]; exact Nat.mod_lt _ mpos))
    fun s₁ ⟨S₁, i₁, L₁, P₁, K₁, _⟩ => ?_)
  obtain a₁ : wordsVal s₁.mem base (slot n 6) n = A * A * 2 ^ (64 * n) % m := by
    obtain v := VG.Proof.Dsa.mont_product cop (a := A) (b := A) (by rw [hA, Nat.mod_mod]) (by rw [hA, Nat.mod_mod]) P₁
    rwa [Nat.mod_eq_of_lt L₁] at v
  obtain T₁ := T.keep K₁ (.inr (.inl rfl))
  refine WP.seq (WP.mono (mulC_ok (e := e) (o := 6) (a := 6) (b := 6) S₁ hn he .acc rfl rfl (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by rw [a₁]; exact Nat.mod_lt _ mpos))
    fun s₁' ⟨S₁', i₁', L₁', P₁', K₁', _⟩ => ?_)
  obtain a₁' : wordsVal s₁'.mem base (slot n 6) n = A * A * (A * A) * 2 ^ (64 * n) % m := by
    obtain v := VG.Proof.Dsa.mont_product cop (a := A * A) (b := A * A) (by rw [a₁, Nat.mod_mod])
      (by rw [a₁, Nat.mod_mod]) P₁'
    rwa [Nat.mod_eq_of_lt L₁'] at v
  obtain T₁' := T₁.keep K₁' (.inr (.inl rfl))
  refine WP.seq (WP.mono (digitWC_ok S₁' (Ag.next S S₁') he0 he) fun s₂ ⟨S₂, i₂, D₂, K₂⟩ => ?_)
  obtain d₂ : w32 s₂.mem base 4 = d := by
    rw [D₂, K₁'.u (by decide), K₁.u (by decide), hU, dg]
  obtain T₂ := T₁'.keep K₂ (.inl rfl)
  refine WP.seq (WP.mono (selectC_ok (e := e) S₂ he (by rw [d₂]; exact bd)) fun s₃ ⟨S₃, i₃, V₃, K₃⟩ => ?_)
  obtain sel₃ : wordsVal s₃.mem base (slot n 7) n = g ^ d * 2 ^ (64 * n) % m := by
    rw [V₃, T₂.entry (d := w32 s₂.mem base 4) (by rw [d₂]; exact bd), d₂, win_entry]
  obtain a₃ : wordsVal s₃.mem base (slot n 6) n = A * A * (A * A) * 2 ^ (64 * n) % m := by
    rw [K₃.acc (by decide), K₂.acc (by decide), a₁']
  obtain T₃ := T₂.keep K₃ (.inr (.inr (.inl rfl)))
  refine WP.seq (WP.mono (mulC_ok (e := e) (o := 6) (a := 6) (b := 7) S₃ hn he .acc rfl rfl (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by rw [sel₃]; exact Nat.mod_lt _ mpos))
    fun s₄ ⟨S₄, i₄, L₄, P₄, K₄, _⟩ => ?_)
  obtain a₄ : wordsVal s₄.mem base (slot n 6) n = A * A * (A * A) * g ^ d * 2 ^ (64 * n) % m := by
    obtain v := VG.Proof.Dsa.mont_product cop (a := A * A * (A * A)) (b := g ^ d)
      (by rw [a₃, Nat.mod_mod]) (by rw [sel₃, Nat.mod_mod]) P₄
    rwa [Nat.mod_eq_of_lt L₄] at v
  obtain T₄ := T₃.keep K₄ (.inr (.inl rfl))
  refine WP.seq (WP.mono (shiftEC_ok S₄ (Ag.next S S₄) he0 he .u rfl) fun s₅ ⟨S₅, i₅, U₅, K₅⟩ => ?_)
  have u₅ : val32 s₅.mem base (slot n 8) e = val32 s₄.mem base (slot n 8) e * 2 % 2 ^ (32 * e) := U₅
  refine WP.seq (WP.mono (shiftEC_ok S₅ (Ag.next S S₅) he0 he .u rfl) fun s₆ ⟨S₆, i₆, U₆, K₆⟩ => ?_)
  have u₆ : val32 s₆.mem base (slot n 8) e = val32 s₅.mem base (slot n 8) e * 2 % 2 ^ (32 * e) := U₆
  obtain T₆ := (T₄.keep K₅ (.inr (.inr (.inr (.inl rfl))))).keep K₆ (.inr (.inr (.inr (.inl rfl))))
  obtain c₆ : s₆.gpr .esi = BitVec.ofNat 32 c := by rw [i₆, i₅, i₄, i₃, i₂, i₁', i₁, hc]
  refine wp_subS rfl fun v uv _ => ?_
  refine wp_cmpS rfl fun u fu zu => WP.block_nil ?_
  obtain mu : u.mem = s₆.mem := fu.mem.trans uv.mem
  obtain ku : Keeps powerClob s₆ u := (uv.keeps.mono (by decide)).trans (fu.keeps _)
  obtain Cu : Context n m base size u := ⟨S₆.ctx.scr.of_keeps ku (by decide), S₆.ctx.size_le,
    mu ▸ S₆.ctx.modulus, S₆.ctx.gt_one, mu ▸ S₆.ctx.inverse⟩
  obtain Su : St n m size base s₀ u := ⟨Cu, S₆.room, S₆.keeps.trans ku, mu ▸ S₆.mem⟩
  refine ⟨Su, Ag.next S Su, mu ▸ T₆, ?_, ?_, ?_, ?_⟩
  · rw [fu.gpr, uv.gpr, c₆, counter_sub hc32 hc0]
  · rw [zu, uv.gpr, c₆, counter_sub hc32 hc0, counter_zero hc32 hc0]
  · rw [mu, K₆.acc (by decide), K₅.acc (by decide), a₄]
  · rw [mu, u₆, u₅, K₄.u (by decide), K₃.u (by decide), K₂.u (by decide), K₁'.u (by decide),
      K₁.u (by decide), hU, t₁, t₂]

/-- After `it` iterations: the result `A`, and the bits of the exponent
left, `r`, at the top of its words. -/
structure LoopW (n m size e : Nat) (g target it : Nat) (base : Addr) (s₀ t : State) : Prop where
  st : St n m size base s₀ t
  arg : ArgE e base (contextBytes n) (s₀.gpr .esp) t
  tab : Tab n m base g (g * g) t.mem
  counter : t.gpr .esi = BitVec.ofNat 32 (16 * e - it)
  value : ∃ A r, wordsVal t.mem base (slot n 6) n = A * 2 ^ (64 * n) % m ∧
    val32 t.mem base (slot n 8) e = r * 2 ^ (2 * it) ∧ r < 2 ^ (2 * (16 * e - it)) ∧
    A ^ 2 ^ (2 * (16 * e - it)) * g ^ r % m = target

theorem loopW_ok {t : State} {g : Nat} (S : St n m size base s₀ t) (Ag : ArgE e base (contextBytes n) (s₀.gpr .esp) t)
    (hn : 6 ≤ n) (he0 : 0 < e)
    (he : e ≤ 2 * n) (T : Tab n m base g (g * g) t.mem)
    (hA : wordsVal t.mem base (slot n 6) n = 2 ^ (64 * n) % m)
    (hk32 : 16 * e < 2 ^ 32) (hc : t.gpr .esi = BitVec.ofNat 32 (16 * e)) :
    WP isa (.loop (stepW n) .ne) t
      (LoopW n m size e g (g ^ val32 t.mem base (slot n 8) e % m) (16 * e) base s₀) := by
  generalize htg : g ^ val32 t.mem base (slot n 8) e % m = target
  obtain init : LoopW n m size e g target 0 base s₀ t :=
    ⟨S, Ag, T, by rw [Nat.sub_zero]; exact hc, 1, val32 t.mem base (slot n 8) e,
      by rw [Nat.one_mul]; exact hA, by rw [Nat.mul_zero, Nat.pow_zero, Nat.mul_one],
      by rw [Nat.sub_zero, show 2 * (16 * e) = 32 * e by omega]; exact val32_lt _ _ _ _,
      by rw [Nat.one_pow, Nat.one_mul]; exact htg⟩
  refine WP.loop (M := isa)
    (fun k u => ∃ i, k = 16 * e - i ∧ i < 16 * e ∧ LoopW n m size e g target i base s₀ u)
    ?_ (16 * e) t ⟨0, rfl, by omega, init⟩
  rintro k u ⟨i, rfl, hi, I⟩
  obtain ⟨A, r, hA', hU, br, hT⟩ := I.value
  obtain ⟨j, hj⟩ : ∃ j, 16 * e - i = j + 1 := ⟨16 * e - i - 1, by omega⟩
  have hj' : 16 * e - (i + 1) = j := by omega
  have cnt₀ := I.counter
  rw [hj] at br hT cnt₀ ⊢
  refine WP.mono (stepW_ok (i := 2 * i) (c := j + 1) I.st I.arg hn he0 he I.tab hA' hU (by omega) (by omega) br
    (by omega) cnt₀) fun w ⟨S', Ag', T', cnt, zf, A', U'⟩ => ?_
  rw [Nat.add_sub_cancel] at cnt
  rw [show 2 * (j + 1) - 2 = 2 * j by omega] at A' U'
  obtain next : LoopW n m size e g target (i + 1) base s₀ w := by
    refine ⟨S', Ag', T', by rw [hj']; exact cnt, _, _, A', by rw [U']; congr 2, ?_, ?_⟩
    · rw [hj']; exact Nat.mod_lt _ (Nat.two_pow_pos _)
    · have := win_step A g r (2 * (j + 1)) (by omega)
      rw [show 2 * (j + 1) - 2 = 2 * j by omega] at this
      rw [hj', this]; exact hT
  by_cases hdone : i + 1 = 16 * e
  · refine .inl ⟨?_, ?_⟩
    · have eq : j + 1 = 1 := by omega
      simp only [eval, zf, eq, decide_true, Option.map_some, Bool.not_true]
    · rw [hdone] at next
      exact next
  · refine .inr ⟨?_, 16 * e - (i + 1), by omega, i + 1, rfl, by omega, next⟩
    obtain ne : j + 1 ≠ 1 := by omega
    simp only [eval, zf, decide_eq_false ne, Option.map_some, Bool.not_false]

theorem LoopW.finished {g target : Nat} {t : State} (I : LoopW n m size e g target (16 * e) base s₀ t) :
    wordsVal t.mem base (slot n 6) n = target * 2 ^ (64 * n) % m := by
  obtain ⟨A, r, hA, _, br, hT⟩ := I.value
  simp only [Nat.sub_self, Nat.mul_zero, Nat.pow_zero] at br hT
  obtain rfl : r = 0 := by omega
  simp only [Nat.pow_one, Nat.pow_zero, Nat.mul_one] at hT
  rw [hA, Nat.mul_mod A, hT, Nat.mul_mod_mod]

end

/-- The context and the window's entries, from the pass's start `s`. -/
theorem setupW_ok {s : State} {base : Addr} {size n e m : Nat}
    (hs : Scr s base size) (R : CallRoom (s.gpr .esp) base size) (hz : contextBytes n ≤ size)
    (hn : 6 ≤ n) (hn48 : n ≤ 48) (hen : e ≤ 2 * n)
    (hv : wordsVal s.mem base (slot n 0) n = m) (hm1 : 1 < m) (hodd : m % 2 = 1) :
    WP isa (.seq (setup2 n) (tableW n)) s fun v => St n m size base s v ∧
      Tab n m base (wordsVal s.mem base (slot n 5) n) (wordsVal s.mem base (slot n 5) n *
        wordsVal s.mem base (slot n 5) n) v.mem ∧
      wordsVal v.mem base (slot n 6) n = 2 ^ (64 * n) % m ∧
      val32 v.mem base (slot n 8) e = val32 s.mem base (slot n 8) e := by
  have nw := hs.nowrap
  unfold setup2
  refine WP.seq (WP.seq (WP.mono (VG.Proof.Dsa.X86.Comb.seed_ok hs (by omega) (by omega) hz hv hm1 hodd)
    fun u ⟨Cu, _, Xu, Ou, Ku⟩ => ?_))
  obtain Su : St n m size base s u := ⟨Cu, R, Ku, (OutsS.of_outs Ou).core (setupRanges_core n)⟩
  obtain keep₀ : ∀ (c : Cell), slot n 5 ≤ c.off n →
      val32 u.mem base (c.off n) (c.len n e) = val32 s.mem base (c.off n) (c.len n e) := by
    intro c hc
    have b := (cell_bound hen c).2
    apply Ou.val32
    · simp only [setupRanges, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
      simp only [slot_lin] at hc ⊢
      omega
    · omega
  refine WP.mono (squaringsC_ok (e := e) hn hen 0 6 Su (by
    rw [Xu, Nat.pow_zero, Nat.mul_one, show 64 * n + n = 65 * n by omega])) fun w ⟨Sw, Xw, Kw⟩ => ?_
  have q : slot n 5 ≤ slot n 8 := by simp only [slot_lin]; omega
  have gw : wordsVal w.mem base (slot n 5) n = wordsVal s.mem base (slot n 5) n := by
    rw [Kw.g (by decide), wordsVal_eq_val32, wordsVal_eq_val32]; exact keep₀ .g (Nat.le_refl _)
  have uw : val32 w.mem base (slot n 8) e = val32 s.mem base (slot n 8) e := (Kw.u (by decide)).trans (keep₀ .u q)
  refine WP.mono (tableW_ok (e := e) Sw hn hen (by
    rw [Xw, show 64 * n + n * 2 ^ (0 + 6) = 128 * n by rw [show (2 : Nat) ^ (0 + 6) = 64 from rfl]; omega]) gw)
    fun v ⟨Sv, Tv, Av, Uv⟩ => ⟨Sv, Tv, Av, Uv.trans uw⟩

/-- The count of iterations, from the second argument. -/
theorem startW_ok {s : State} {e : Nat} (hr : readSrc s expBytes = some (BitVec.ofNat 32 (4 * e)))
    (he : 16 * e < 2 ^ 32) :
    WP isa (.block startW) s fun t => Keeps [.esi] s t ∧ t.mem = s.mem ∧
      t.gpr .esi = BitVec.ofNat 32 (16 * e) := by
  unfold startW
  refine wp_movS hr fun s₁ u₁ _ => wp_addS rfl fun s₂ u₂ _ => wp_addS rfl fun t u₃ _ => WP.block_nil ?_
  refine ⟨(u₁.keeps.trans u₂.keeps).trans u₃.keeps, u₃.mem.trans (u₂.mem.trans u₁.mem), ?_⟩
  rw [u₃.gpr, u₂.gpr, u₁.gpr]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem coreW_ok {s : State} {base : Addr} {size n e m : Nat}
    (hs : Scr s base size) (R : CallRoom (s.gpr .esp) base size) (hz : contextBytes n ≤ size)
    (hn : 6 ≤ n) (hn48 : n ≤ 48) (he : 0 < e) (hen : e ≤ 2 * n) (Ag : ArgE e base (contextBytes n) (s.gpr .esp) s)
    (hv : wordsVal s.mem base (slot n 0) n = m) (hm1 : 1 < m) (hodd : m % 2 = 1) :
    WP isa (coreW n) s fun t =>
      wordsVal t.mem base (slot n 6) n =
        wordsVal s.mem base (slot n 5) n ^ val32 s.mem base (slot n 8) e % m ∧
      OutsS base (s.gpr .esp) (coreRanges n) s.mem t.mem ∧ Keeps powerClob s t := by
  unfold coreW
  refine WP.assoc (WP.seq (WP.mono (setupW_ok (e := e) hs R hz hn hn48 hen hv hm1 hodd)
    fun v ⟨Sv, Tv, Av, Uv⟩ => ?_))
  have Agv := Ag.of_st Sv
  refine WP.seq (WP.mono (startW_ok Agv.read (by omega)) fun v₁ ⟨k₁', m₁, i₁⟩ => ?_)
  obtain k₁ : Keeps powerClob v v₁ := k₁'.mono (by decide)
  obtain S₁ : St n m size base s v₁ := ⟨⟨Sv.ctx.scr.of_keeps k₁ (by decide), Sv.ctx.size_le,
    m₁ ▸ Sv.ctx.modulus, Sv.ctx.gt_one, m₁ ▸ Sv.ctx.inverse⟩, Sv.room, Sv.keeps.trans k₁, m₁ ▸ Sv.mem⟩
  refine WP.seq (WP.mono (loopW_ok S₁ (Ag.of_st S₁) hn he hen (m₁ ▸ Tv) (by rw [m₁]; exact Av) (by omega) i₁)
    fun x I => ?_)
  refine WP.mono (finish_ok I.st (by omega) I.finished (Nat.mod_lt _ (by omega))) fun t ⟨St, V⟩ =>
    ⟨?_, St.mem, St.keeps⟩
  rw [V, m₁, Uv]

/-- The power, by either pass. -/
theorem core_ok {s : State} {base : Addr} {size n e m : Nat}
    (hs : Scr s base size) (R : CallRoom (s.gpr .esp) base size) (hz : contextBytes n ≤ size)
    (hn : 2 ≤ n) (hn48 : n ≤ 48) (he : 1 < e) (hen : e ≤ 2 * n)
    (Ag : 6 ≤ n → ArgE e base (contextBytes n) (s.gpr .esp) s)
    (hv : wordsVal s.mem base (slot n 0) n = m) (hm1 : 1 < m) (hodd : m % 2 = 1) :
    WP isa (core n e) s fun t =>
      wordsVal t.mem base (slot n 6) n =
        wordsVal s.mem base (slot n 5) n ^ val32 s.mem base (slot n 8) e % m ∧
      OutsS base (s.gpr .esp) (coreRanges n) s.mem t.mem ∧ Keeps powerClob s t := by
  unfold core
  split
  · exact coreW_ok hs R hz (by assumption) hn48 (by omega) hen (Ag (by assumption)) hv hm1 hodd
  · exact coreBits_ok hs R hz hn hn48 he hen hv hm1 hodd

/-! ## The product of two powers

`core2` reads the exponents' length from its second argument, as `coreW`
does: the window word from their top words (`digit2_ok`), their shifts
(`shiftEC_ok`) and the count (`start2_ok`) from `4 e`. -/

/-- The window word: the top bit of `u`, and twice that of `v`, from their
top words, at the second argument's `4 e` bytes into each. -/
theorem digit2_ok {s : State} {base : Addr} {size n e : Nat} (hs : Scr s base size) (he : 0 < e)
    (hu : slot n 8 + 4 * e ≤ size) (hv : exp2 n + 4 * e ≤ size)
    (hr : readSrc s expBytes = some (BitVec.ofNat 32 (4 * e))) :
    WP isa (.block (digit2 n)) s fun t => Outside base 4 4 s.mem t.mem ∧
      w32 t.mem base 4 = w32 s.mem base (slot n 8 + 4 * (e - 1)) / 2 ^ 31 +
        2 * (w32 s.mem base (exp2 n + 4 * (e - 1)) / 2 ^ 31) ∧ Keeps [.eax, .ecx] s t := by
  have h8 := slot_header n 8
  have hx : slot n 8 ≤ exp2 n := by simp only [exp2]; omega
  unfold digit2 windowOffset
  refine wp_movS hr fun s₁ u₁ _ => ?_
  refine wp_addS rfl fun s₂ u₂ _ => ?_
  have k₂ : Keeps [.eax, .ecx] s s₂ := (u₁.keeps.mono (by decide)).trans (u₂.keeps.mono (by decide))
  have m₂ : s₂.mem = s.mem := u₂.mem.trans u₁.mem
  have hs₂ := hs.of_keeps k₂ (by decide)
  have hp : s₂.gpr .eax = s₂.gpr .edi + BitVec.ofNat 32 (4 * e) := by
    rw [u₂.gpr, u₁.gpr, u₂.other _ (by decide), u₁.other _ (by decide), BitVec.add_comm]
  refine wp_movS (readSrc_atEax hs₂ hp (d := slot n 8 - 4) (by omega)) fun s₃ u₃ _ => ?_
  refine wp_shr (by decide) fun s₄ u₄ _ => ?_
  have k₄ : Keeps [.eax, .ecx] s s₄ := (k₂.trans (u₃.keeps.mono (by decide))).trans (u₄.keeps.mono (by decide))
  have m₄ : s₄.mem = s.mem := u₄.mem.trans (u₃.mem.trans m₂)
  have hs₄ := hs.of_keeps k₄ (by decide)
  have hp₄ : s₄.gpr .eax = s₄.gpr .edi + BitVec.ofNat 32 (4 * e) := by
    rw [u₄.other .eax (by decide), u₃.other .eax (by decide), u₄.other .edi (by decide),
      u₃.other .edi (by decide)]
    exact hp
  refine wp_movS (readSrc_atEax hs₄ hp₄ (d := exp2 n - 4) (by omega)) fun s₅ u₅ _ => ?_
  refine wp_shr (by decide) fun s₆ u₆ _ => ?_
  refine wp_addS rfl fun s₇ u₇ _ => ?_
  refine wp_addS rfl fun s₈ u₈ _ => ?_
  have k₈ : Keeps [.eax, .ecx] s s₈ := (((k₄.trans (u₅.keeps.mono (by decide))).trans
    (u₆.keeps.mono (by decide))).trans (u₇.keeps.mono (by decide))).trans (u₈.keeps.mono (by decide))
  have m₈ : s₈.mem = s.mem := u₈.mem.trans (u₇.mem.trans (u₆.mem.trans (u₅.mem.trans m₄)))
  have hs₈ := hs.of_keeps k₈ (by decide)
  refine wp_storeS (hs₈.ea (d := 4) (by omega)) (hs₈.write (d := 4) (n := 4) (by omega)) fun t mt =>
    WP.block_nil ⟨?_, ?_, k₈.trans (mt.keeps _)⟩
  · rw [mt.mem, m₈]; exact writeW32_outside _ _ _ (by decide)
  · have hU : (s₄.gpr .ecx).toNat = w32 s.mem base (slot n 8 + 4 * (e - 1)) / 2 ^ 31 := by
      rw [u₄.gpr, shr31_nat, u₃.gpr, m₂, show 4 * e + (slot n 8 - 4) = slot n 8 + 4 * (e - 1) by omega]
    have hV : (s₆.gpr .eax).toNat = w32 s.mem base (exp2 n + 4 * (e - 1)) / 2 ^ 31 := by
      rw [u₆.gpr, shr31_nat, u₅.gpr, m₄, show 4 * e + (exp2 n - 4) = exp2 n + 4 * (e - 1) by omega]
    have e7 : s₇.gpr .eax = s₆.gpr .eax + s₆.gpr .eax := u₇.gpr
    have e8 : s₈.gpr .eax = s₇.gpr .eax + s₇.gpr .ecx := u₈.gpr
    have c7 : s₇.gpr .ecx = s₄.gpr .ecx := by
      rw [u₇.other .ecx (by decide), u₆.other .ecx (by decide), u₅.other .ecx (by decide)]
    have bV : w32 s.mem base (exp2 n + 4 * (e - 1)) < 2 ^ 32 := BitVec.isLt _
    have bU : w32 s.mem base (slot n 8 + 4 * (e - 1)) < 2 ^ 32 := BitVec.isLt _
    show (t.mem.readW (off base 4) 32).toNat = _
    rw [mt.mem, Mem.readW_writeW_self32, e8, e7, c7, BitVec.toNat_add, BitVec.toNat_add, hV, hU]
    omega

/-- The count of iterations, `32 e`, from the second argument. -/
theorem start2_ok {s : State} {e : Nat} (hr : readSrc s expBytes = some (BitVec.ofNat 32 (4 * e)))
    (he : 32 * e < 2 ^ 32) :
    WP isa (.block start2) s fun t => Keeps [.esi] s t ∧ t.mem = s.mem ∧
      t.gpr .esi = BitVec.ofNat 32 (32 * e) := by
  unfold start2 startW
  simp only [List.cons_append, List.nil_append]
  refine wp_movS hr fun s₁ u₁ _ => wp_addS rfl fun s₂ u₂ _ => wp_addS rfl fun s₃ u₃ _ =>
    wp_addS rfl fun t u₄ _ => WP.block_nil ?_
  refine ⟨((u₁.keeps.trans u₂.keeps).trans u₃.keeps).trans u₄.keeps,
    u₄.mem.trans (u₃.mem.trans (u₂.mem.trans u₁.mem)), ?_⟩
  rw [u₄.gpr, u₃.gpr, u₂.gpr, u₁.gpr]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

section
variable {n m size e : Nat} {base : Addr} {s₀ : State}

/-- The window word from the exponents' top bits. -/
theorem digitC_ok {t : State} (S : St n m size base s₀ t) (A : ArgE e base (contextBytes n) (s₀.gpr .esp) t)
    (he0 : 0 < e) (he : e ≤ 2 * n) :
    WP isa (.block (digit2 n)) t fun u => St n m size base s₀ u ∧ u.gpr .esi = t.gpr .esi ∧
      w32 u.mem base 4 = val32 t.mem base (slot n 8) e * 2 / 2 ^ (32 * e) +
        2 * (val32 t.mem base (exp2 n) e * 2 / 2 ^ (32 * e)) ∧ Kept n e base none t.mem u.mem := by
  have bu : slot n 8 + 4 * e ≤ contextBytes n := (cell_bound he .u).2
  have bv : exp2 n + 4 * e ≤ contextBytes n := (cell_bound he .v).2
  have cb := S.ctx.size_le
  refine WP.mono (digit2_ok S.ctx.scr he0 (by omega) (by omega) A.read) fun u ⟨O, V, K⟩ => ?_
  refine ⟨S.write K (by decide) O (.inr ⟨rfl, rfl⟩), K.1 .esi (by decide), ?_, kept_hdr O he S.hz⟩
  obtain ⟨j, rfl⟩ : ∃ j, e = j + 1 := ⟨e - 1, by omega⟩
  rw [V, top_bit32, top_bit32]
  rfl

/-- An iteration, with `k` bits of each exponent left after `i`. -/
theorem step2_ok {t : State} {g y A ru rv i k : Nat} (S : St n m size base s₀ t)
    (Ag : ArgE e base (contextBytes n) (s₀.gpr .esp) t) (hn : 6 ≤ n) (he0 : 0 < e)
    (he : e ≤ 2 * n) (T : Tab n m base g y t.mem)
    (hA : wordsVal t.mem base (slot n 6) n = A * 2 ^ (64 * n) % m)
    (hU : val32 t.mem base (slot n 8) e = ru * 2 ^ i) (hV : val32 t.mem base (exp2 n) e = rv * 2 ^ i)
    (hik : 32 * e = i + k) (hk : 0 < k) (hru : ru < 2 ^ k) (hrv : rv < 2 ^ k)
    (hk32 : k < 2 ^ 32) (hc : t.gpr .esi = BitVec.ofNat 32 k) :
    WP isa (step2 n) t fun u => St n m size base s₀ u ∧ ArgE e base (contextBytes n) (s₀.gpr .esp) u ∧
      Tab n m base g y u.mem ∧
      u.gpr .esi = BitVec.ofNat 32 (k - 1) ∧ u.zf = some (decide (k = 1)) ∧
      wordsVal u.mem base (slot n 6) n =
        A * A * (g ^ (ru / 2 ^ (k - 1)) * y ^ (rv / 2 ^ (k - 1))) * 2 ^ (64 * n) % m ∧
      val32 u.mem base (slot n 8) e = ru % 2 ^ (k - 1) * 2 ^ (i + 1) ∧
      val32 u.mem base (exp2 n) e = rv % 2 ^ (k - 1) * 2 ^ (i + 1) := by
  have cop := S.ctx.coprime
  have hm1 := S.ctx.gt_one
  have mpos : 0 < m := by omega
  obtain ⟨tu₁, tu₂⟩ := top_step ru i k (32 * e) hik hk
  obtain ⟨tv₁, tv₂⟩ := top_step rv i k (32 * e) hik hk
  have e2 : 2 ^ k = 2 * 2 ^ (k - 1) := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [Nat.add_sub_cancel, Nat.pow_succ, Nat.mul_comm]
  have bu : ru / 2 ^ (k - 1) < 2 := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2 (by omega)
  have bv : rv / 2 ^ (k - 1) < 2 := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2 (by omega)
  generalize ru / 2 ^ (k - 1) = du at tu₁ bu ⊢
  generalize rv / 2 ^ (k - 1) = dv at tv₁ bv ⊢
  unfold step2
  refine WP.seq (WP.mono (mulC_ok (e := e) (o := 6) (a := 6) (b := 6) S hn he .acc rfl rfl (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by rw [hA]; exact Nat.mod_lt _ mpos))
    fun s₁ ⟨S₁, i₁, L₁, P₁, K₁, _⟩ => ?_)
  obtain a₁ : wordsVal s₁.mem base (slot n 6) n = A * A * 2 ^ (64 * n) % m := by
    obtain v := VG.Proof.Dsa.mont_product cop (a := A) (b := A) (by rw [hA, Nat.mod_mod]) (by rw [hA, Nat.mod_mod]) P₁
    rwa [Nat.mod_eq_of_lt L₁] at v
  obtain T₁ := T.keep K₁ (.inr (.inl rfl))
  refine WP.seq (WP.mono (digitC_ok S₁ (Ag.next S S₁) he0 he) fun s₂ ⟨S₂, i₂, D₂, K₂⟩ => ?_)
  obtain d₂ : w32 s₂.mem base 4 = du + 2 * dv := by
    rw [D₂, K₁.u (by decide), K₁.v (by decide), hU, hV, tu₁, tv₁]
  obtain T₂ := T₁.keep K₂ (.inl rfl)
  refine WP.seq (WP.mono (selectC_ok (e := e) S₂ he (by rw [d₂]; omega)) fun s₃ ⟨S₃, i₃, V₃, K₃⟩ => ?_)
  obtain sel₃ : wordsVal s₃.mem base (slot n 7) n = g ^ du * y ^ dv * 2 ^ (64 * n) % m := by
    rw [V₃, T₂.entry (d := w32 s₂.mem base 4) (by rw [d₂]; omega), d₂, show (du + 2 * dv) % 2 = du by omega,
      show (du + 2 * dv) / 2 = dv by omega]
  obtain a₃ : wordsVal s₃.mem base (slot n 6) n = A * A * 2 ^ (64 * n) % m := by
    rw [K₃.acc (by decide), K₂.acc (by decide), a₁]
  obtain T₃ := T₂.keep K₃ (.inr (.inr (.inl rfl)))
  refine WP.seq (WP.mono (mulC_ok (e := e) (o := 6) (a := 6) (b := 7) S₃ hn he .acc rfl rfl (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by rw [sel₃]; exact Nat.mod_lt _ mpos))
    fun s₄ ⟨S₄, i₄, L₄, P₄, K₄, _⟩ => ?_)
  obtain a₄ : wordsVal s₄.mem base (slot n 6) n = A * A * (g ^ du * y ^ dv) * 2 ^ (64 * n) % m := by
    obtain v := VG.Proof.Dsa.mont_product cop (a := A * A) (b := g ^ du * y ^ dv)
      (by rw [a₃, Nat.mod_mod]) (by rw [sel₃, Nat.mod_mod]) P₄
    rwa [Nat.mod_eq_of_lt L₄] at v
  obtain T₄ := T₃.keep K₄ (.inr (.inl rfl))
  refine WP.seq (WP.mono (shiftEC_ok S₄ (Ag.next S S₄) he0 he .u rfl) fun s₅ ⟨S₅, i₅, U₅, K₅⟩ => ?_)
  have u₅ : val32 s₅.mem base (slot n 8) e = val32 s₄.mem base (slot n 8) e * 2 % 2 ^ (32 * e) := U₅
  refine WP.seq (WP.mono (shiftEC_ok S₅ (Ag.next S S₅) he0 he .v rfl) fun s₆ ⟨S₆, i₆, V₆, K₆⟩ => ?_)
  have v₆ : val32 s₆.mem base (exp2 n) e = val32 s₅.mem base (exp2 n) e * 2 % 2 ^ (32 * e) := V₆
  obtain T₆ := (T₄.keep K₅ (.inr (.inr (.inr (.inl rfl))))).keep K₆ (.inr (.inr (.inr (.inr rfl))))
  obtain c₆ : s₆.gpr .esi = BitVec.ofNat 32 k := by rw [i₆, i₅, i₄, i₃, i₂, i₁, hc]
  refine wp_subS rfl fun v uv _ => ?_
  refine wp_cmpS rfl fun u fu zu => WP.block_nil ?_
  obtain mu : u.mem = s₆.mem := fu.mem.trans uv.mem
  obtain ku : Keeps powerClob s₆ u := (uv.keeps.mono (by decide)).trans (fu.keeps _)
  obtain Cu : Context n m base size u := ⟨S₆.ctx.scr.of_keeps ku (by decide), S₆.ctx.size_le,
    mu ▸ S₆.ctx.modulus, S₆.ctx.gt_one, mu ▸ S₆.ctx.inverse⟩
  obtain Su : St n m size base s₀ u := ⟨Cu, S₆.room, S₆.keeps.trans ku, mu ▸ S₆.mem⟩
  refine ⟨Su, Ag.next S Su, mu ▸ T₆, ?_, ?_, ?_, ?_, ?_⟩
  · rw [fu.gpr, uv.gpr, c₆, counter_sub hk32 hk]
  · rw [zu, uv.gpr, c₆, counter_sub hk32 hk, counter_zero hk32 hk]
  · rw [mu, K₆.acc (by decide), K₅.acc (by decide), a₄]
  · rw [mu, K₆.u (by decide), u₅, K₄.u (by decide), K₃.u (by decide), K₂.u (by decide), K₁.u (by decide), hU, tu₂]
  · rw [mu, v₆, K₅.v (by decide), K₄.v (by decide), K₃.v (by decide), K₂.v (by decide), K₁.v (by decide), hV, tv₂]

/-- After `i` iterations: the result `A`, and the bits of the exponents
left, `ru` and `rv`, at the top of their words. -/
structure Loop2 (n m size e : Nat) (g y target i : Nat) (base : Addr) (s₀ t : State) : Prop where
  st : St n m size base s₀ t
  arg : ArgE e base (contextBytes n) (s₀.gpr .esp) t
  tab : Tab n m base g y t.mem
  counter : t.gpr .esi = BitVec.ofNat 32 (32 * e - i)
  value : ∃ A ru rv, wordsVal t.mem base (slot n 6) n = A * 2 ^ (64 * n) % m ∧
    val32 t.mem base (slot n 8) e = ru * 2 ^ i ∧ val32 t.mem base (exp2 n) e = rv * 2 ^ i ∧
    ru < 2 ^ (32 * e - i) ∧ rv < 2 ^ (32 * e - i) ∧
    A ^ 2 ^ (32 * e - i) * g ^ ru * y ^ rv % m = target

theorem loop2_ok {t : State} {g y : Nat} (S : St n m size base s₀ t)
    (Ag : ArgE e base (contextBytes n) (s₀.gpr .esp) t) (hn : 6 ≤ n) (he0 : 0 < e)
    (he : e ≤ 2 * n) (T : Tab n m base g y t.mem)
    (hA : wordsVal t.mem base (slot n 6) n = 2 ^ (64 * n) % m)
    (hk32 : 32 * e < 2 ^ 32) (hc : t.gpr .esi = BitVec.ofNat 32 (32 * e)) :
    WP isa (.loop (step2 n) .ne) t
      (Loop2 n m size e g y (g ^ val32 t.mem base (slot n 8) e * y ^ val32 t.mem base (exp2 n) e % m)
        (32 * e) base s₀) := by
  generalize htg : g ^ val32 t.mem base (slot n 8) e * y ^ val32 t.mem base (exp2 n) e % m = target
  obtain init : Loop2 n m size e g y target 0 base s₀ t :=
    ⟨S, Ag, T, by rw [Nat.sub_zero]; exact hc, 1, val32 t.mem base (slot n 8) e, val32 t.mem base (exp2 n) e,
      by rw [Nat.one_mul]; exact hA, by rw [Nat.pow_zero, Nat.mul_one], by rw [Nat.pow_zero, Nat.mul_one],
      by rw [Nat.sub_zero]; exact val32_lt _ _ _ _, by rw [Nat.sub_zero]; exact val32_lt _ _ _ _,
      by rw [Nat.one_pow, Nat.one_mul]; exact htg⟩
  refine WP.loop (M := isa)
    (fun k u => ∃ i, k = 32 * e - i ∧ i < 32 * e ∧ Loop2 n m size e g y target i base s₀ u)
    ?_ (32 * e) t ⟨0, rfl, by omega, init⟩
  rintro k u ⟨i, rfl, hi, I⟩
  obtain ⟨A, ru, rv, hA', hU, hV, bu, bv, hT⟩ := I.value
  obtain ⟨j, hj⟩ : ∃ j, 32 * e - i = j + 1 := ⟨32 * e - i - 1, by omega⟩
  have hj' : 32 * e - (i + 1) = j := by omega
  have cnt₀ := I.counter
  rw [hj] at bu bv hT cnt₀ ⊢
  refine WP.mono (step2_ok (i := i) (k := j + 1) I.st I.arg hn he0 he I.tab hA' hU hV (by omega) (by omega) bu bv
    (by omega) cnt₀) fun w ⟨S', Ag', T', cnt, zf, A', U', V'⟩ => ?_
  rw [Nat.add_sub_cancel] at cnt A' U' V'
  obtain next : Loop2 n m size e g y target (i + 1) base s₀ w := by
    refine ⟨S', Ag', T', by rw [hj']; exact cnt, _, _, _, A', U', V', ?_, ?_, ?_⟩
    · rw [hj']; exact Nat.mod_lt _ (Nat.two_pow_pos _)
    · rw [hj']; exact Nat.mod_lt _ (Nat.two_pow_pos _)
    · have := joint_step A g y ru rv (j + 1) (by omega)
      rw [Nat.add_sub_cancel] at this
      rw [hj', this]; exact hT
  by_cases hdone : i + 1 = 32 * e
  · refine .inl ⟨?_, ?_⟩
    · have eq : j + 1 = 1 := by omega
      simp only [eval, zf, eq, decide_true, Option.map_some, Bool.not_true]
    · rw [hdone] at next
      exact next
  · refine .inr ⟨?_, 32 * e - (i + 1), by omega, i + 1, rfl, by omega, next⟩
    obtain ne : j + 1 ≠ 1 := by omega
    simp only [eval, zf, decide_eq_false ne, Option.map_some, Bool.not_false]

theorem Loop2.finished {g y target : Nat} {t : State} (I : Loop2 n m size e g y target (32 * e) base s₀ t) :
    wordsVal t.mem base (slot n 6) n = target * 2 ^ (64 * n) % m := by
  obtain ⟨A, ru, rv, hA, _, _, bu, bv, hT⟩ := I.value
  simp only [Nat.sub_self, Nat.pow_zero] at bu bv hT
  obtain rfl : ru = 0 := by omega
  obtain rfl : rv = 0 := by omega
  simp only [Nat.pow_one, Nat.pow_zero, Nat.mul_one] at hT
  rw [hA, Nat.mul_mod A, hT, Nat.mul_mod_mod]

end

/-- The context and the entries, from the pass's start `s`. -/
theorem setup2T_ok {s : State} {base : Addr} {size n e m : Nat}
    (hs : Scr s base size) (R : CallRoom (s.gpr .esp) base size) (hz : contextBytes n ≤ size)
    (hn : 6 ≤ n) (hn48 : n ≤ 48) (hen : e ≤ 2 * n)
    (hv : wordsVal s.mem base (slot n 0) n = m) (hm1 : 1 < m) (hodd : m % 2 = 1) :
    WP isa (.seq (setup2 n) (table2 n)) s fun v => St n m size base s v ∧
      Tab n m base (wordsVal s.mem base (slot n 5) n) (wordsVal s.mem base (slot n 7) n) v.mem ∧
      wordsVal v.mem base (slot n 6) n = 2 ^ (64 * n) % m ∧
      val32 v.mem base (slot n 8) e = val32 s.mem base (slot n 8) e ∧
      val32 v.mem base (exp2 n) e = val32 s.mem base (exp2 n) e := by
  have nw := hs.nowrap
  unfold setup2
  refine WP.seq (WP.seq (WP.mono (VG.Proof.Dsa.X86.Comb.seed_ok hs (by omega) (by omega) hz hv hm1 hodd)
    fun u ⟨Cu, _, Xu, Ou, Ku⟩ => ?_))
  obtain Su : St n m size base s u := ⟨Cu, R, Ku, (OutsS.of_outs Ou).core (setupRanges_core n)⟩
  -- The setup writes the header and slots 1 to 4.
  obtain keep₀ : ∀ (c : Cell), slot n 5 ≤ c.off n →
      val32 u.mem base (c.off n) (c.len n e) = val32 s.mem base (c.off n) (c.len n e) := by
    intro c hc
    have b := (cell_bound hen c).2
    apply Ou.val32
    · simp only [setupRanges, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
      simp only [slot_lin] at hc ⊢
      omega
    · omega
  refine WP.mono (squaringsC_ok (e := e) hn hen 0 6 Su (by
    rw [Xu, Nat.pow_zero, Nat.mul_one, show 64 * n + n = 65 * n by omega])) fun w ⟨Sw, Xw, Kw⟩ => ?_
  have q : slot n 5 ≤ slot n 7 ∧ slot n 5 ≤ slot n 8 ∧ slot n 5 ≤ exp2 n := by
    simp only [slot_lin, exp2]; omega
  have gw : wordsVal w.mem base (slot n 5) n = wordsVal s.mem base (slot n 5) n := by
    rw [Kw.g (by decide), wordsVal_eq_val32, wordsVal_eq_val32]; exact keep₀ .g (Nat.le_refl _)
  have yw : wordsVal w.mem base (slot n 7) n = wordsVal s.mem base (slot n 7) n := by
    rw [Kw.sel (by decide), wordsVal_eq_val32, wordsVal_eq_val32]; exact keep₀ .sel q.1
  have uw : val32 w.mem base (slot n 8) e = val32 s.mem base (slot n 8) e := (Kw.u (by decide)).trans (keep₀ .u q.2.1)
  have vw : val32 w.mem base (exp2 n) e = val32 s.mem base (exp2 n) e := (Kw.v (by decide)).trans (keep₀ .v q.2.2)
  refine WP.mono (table2_ok (e := e) Sw hn hen (by
    rw [Xw, show 64 * n + n * 2 ^ (0 + 6) = 128 * n by rw [show (2 : Nat) ^ (0 + 6) = 64 from rfl]; omega]) gw yw)
    fun v ⟨Sv, Tv, Av, Uv, Vv⟩ => ⟨Sv, Tv, Av, Uv.trans uw, Vv.trans vw⟩

theorem core2_ok {s : State} {base : Addr} {size n e m : Nat}
    (hs : Scr s base size) (R : CallRoom (s.gpr .esp) base size) (hz : contextBytes n ≤ size)
    (hn : 6 ≤ n) (hn48 : n ≤ 48) (he : 0 < e) (hen : e ≤ 2 * n)
    (Ag : ArgE e base (contextBytes n) (s.gpr .esp) s)
    (hv : wordsVal s.mem base (slot n 0) n = m) (hm1 : 1 < m) (hodd : m % 2 = 1) :
    WP isa (core2 n) s fun t =>
      wordsVal t.mem base (slot n 6) n =
        wordsVal s.mem base (slot n 5) n ^ val32 s.mem base (slot n 8) e *
          wordsVal s.mem base (slot n 7) n ^ val32 s.mem base (exp2 n) e % m ∧
      OutsS base (s.gpr .esp) (coreRanges n) s.mem t.mem ∧ Keeps powerClob s t := by
  unfold core2
  refine WP.assoc (WP.seq (WP.mono (setup2T_ok (e := e) hs R hz hn hn48 hen hv hm1 hodd)
    fun v ⟨Sv, Tv, Av, Uv, Vv⟩ => ?_))
  have Agv := Ag.of_st Sv
  refine WP.seq (WP.mono (start2_ok Agv.read (by omega)) fun v₁ ⟨k₁', m₁, i₁⟩ => ?_)
  obtain k₁ : Keeps powerClob v v₁ := k₁'.mono (by decide)
  obtain S₁ : St n m size base s v₁ := ⟨⟨Sv.ctx.scr.of_keeps k₁ (by decide), Sv.ctx.size_le,
    m₁ ▸ Sv.ctx.modulus, Sv.ctx.gt_one, m₁ ▸ Sv.ctx.inverse⟩, Sv.room, Sv.keeps.trans k₁, m₁ ▸ Sv.mem⟩
  refine WP.seq (WP.mono (loop2_ok S₁ (Ag.of_st S₁) hn he hen (m₁ ▸ Tv) (by rw [m₁]; exact Av) (by omega) i₁)
    fun x I => ?_)
  refine WP.mono (finish_ok I.st (by omega) I.finished (Nat.mod_lt _ (by omega))) fun t ⟨St, V⟩ =>
    ⟨?_, St.mem, St.keeps⟩
  rw [V, m₁, Uv, Vv]

section
open VG.X86.Spill

/-- The arguments on entry, for the window's pass, as `save` leaves them. -/
theorem ArgE.saved {s u : State} {base : Addr} {size n e : Nat} (E : Entry s base size)
    (hz : contextBytes n ≤ size) (a1 : arg s 1 = BitVec.ofNat 32 (arg2 n e))
    (rd : InRegions (s.rd ++ s.wr) (argAddr s 1) 4) (fit : (s.gpr .esp).toNat + 12 ≤ 2 ^ 32)
    (apart : Region.Disjoint ⟨(s.gpr .esp).setWidth 64, 12⟩ ⟨base, size⟩)
    (Ou : Outside base 8 16 s.mem u.mem) (Ku : Keeps [.eax, .edi] s u) (hn : 6 ≤ n) :
    ArgE e base (contextBytes n) (s.gpr .esp) u := by
  have A : ArgE e base (contextBytes n) (s.gpr .esp) s := by
    refine ⟨rfl, fit, rd, ?_, ?_, ?_⟩
    · intro a h₁ h₂
      refine apart a (by simpa only [VG.X86.Taint.argByte, BitVec.add_zero] using h₁) ?_
      simp only [Region.Contains] at h₂ ⊢; omega
    · apply BitVec.eq_of_toNat_eq
      have := (arg s 0).isLt
      rw [← E.base_eq, BitVec.toNat_ofNat, BitVec.toNat_setWidth]
      omega
    · rw [a1]; simp only [arg2, hn, ↓reduceIte]
  refine A.transfer (Ku.1 _ (by decide)) Ku.2.1 Ku.2.2 fun k _ hk => Ou _ (.inr ?_)
  have := argByte_ofs A.apart hk
  have : 24 ≤ contextBytes n := by simp only [contextBytes, slot_lin]; omega
  omega

theorem body_ok {s : State} {base : Addr} {size n e m : Nat}
    (E : Entry s base size) (R : CallRoom (s.gpr .esp) base size) (hz : contextBytes n ≤ size)
    (hn : 2 ≤ n) (hn48 : n ≤ 48) (he : 1 < e) (hen : e ≤ 2 * n) (A1 : Arg1 (arg2 n e) s)
    (hv : wordsVal s.mem base (slot n 0) n = m) (hm1 : 1 < m) (hodd : m % 2 = 1) :
    WP isa (body n e) s fun t =>
      wordsVal t.mem base (slot n 6) n =
        wordsVal s.mem base (slot n 5) n ^ val32 s.mem base (slot n 8) e % m ∧
      OutsS base (s.gpr .esp) (scratch n) s.mem t.mem ∧
      (∀ r ∈ calleeSaved, t.gpr r = s.gpr r) ∧ t.rd = s.rd ∧ t.wr = s.wr := by
  refine WP.of_fp (show noFp (body n e) = true by unfold body core; split <;> exact rfl) ?_
  have nw := E.nowrap
  have hz24 : 24 ≤ size := by simp only [contextBytes, slot, stride] at hz; omega_using [hz]
  unfold body
  refine WP.seq (WP.mono (save_ok E hz24) fun u ⟨Su, Saved, Ou, Ku⟩ => ?_)
  have uesp : u.gpr .esp = s.gpr .esp := Ku.1 _ (by decide)
  have vals : ∀ {d k : Nat}, 24 ≤ d → d + 4 * k ≤ 2 ^ 64 →
      val32 u.mem base d k = val32 s.mem base d k :=
    fun hd hk => Ou.val32 (by omega_using [hd]) hk
  have V : wordsVal u.mem base (slot n 0) n = m := by
    rw [wordsVal_eq_val32, vals (by simp only [slot]; omega_using []) (by simp only [slot, stride]; omega_using [hn48]),
      ← wordsVal_eq_val32, hv]
  have Ag : 6 ≤ n → ArgE e base (contextBytes n) (u.gpr .esp) u := fun h6 => by
    rw [uesp]; exact ArgE.saved E hz A1.val A1.rd A1.fit (A1.apart _ E.wr) Ou Ku h6
  refine WP.seq (WP.mono (core_ok Su (by rw [uesp]; exact R) hz hn hn48 he hen Ag V hm1 hodd)
    fun v ⟨Vv, Ov, Kv⟩ => ?_)
  rw [uesp] at Ov
  refine WP.mono (restore_ok (Su.of_keeps Kv (by decide)) hz24 (core_saved Ov R nw hz24 Saved))
    fun t R' hbp => ⟨?_, ?_, R'.abiFp (by decide) (by decide) ?_ hbp, ?_, ?_⟩
  · rw [R'.mem, Vv, wordsVal_eq_val32, vals (by simp only [slot]; omega_using [])
      (by simp only [slot, stride]; omega_using [hn48]), vals (by simp only [slot]; omega_using [])
      (by simp only [slot, stride]; omega_using [hn48, hen]), ← wordsVal_eq_val32]
  · rw [R'.mem]
    refine (OutsS.of_outs (Outs.of_outside (Ou.mono (by decide) (by decide)) (List.mem_cons_self ..))).trans ?_
    refine Ov.widen fun y hy r hr => ?_
    simp only [coreRanges, List.mem_cons, List.not_mem_nil, or_false] at hr
    have h0 := hy (0, 64) (List.mem_cons_self ..)
    have h1 := hy _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    rcases hr with rfl | rfl <;> dsimp only at * <;> omega_arith
  · exact (Kv.1 _ (by decide)).trans (Ku.1 _ (by decide))
  · rw [R'.rd, Kv.2.1, Ku.2.1]
  · rw [R'.wr, Kv.2.2, Ku.2.2]

/-- `body_ok`, for the product of two powers. -/
theorem body2_ok {s : State} {base : Addr} {size n e m : Nat}
    (E : Entry s base size) (R : CallRoom (s.gpr .esp) base size) (hz : contextBytes n ≤ size)
    (hn : 6 ≤ n) (hn48 : n ≤ 48) (he : 0 < e) (hen : e ≤ 2 * n) (A1 : Arg1 (arg2 n e) s)
    (hv : wordsVal s.mem base (slot n 0) n = m) (hm1 : 1 < m) (hodd : m % 2 = 1) :
    WP isa (body2 n) s fun t =>
      wordsVal t.mem base (slot n 6) n =
        wordsVal s.mem base (slot n 5) n ^ val32 s.mem base (slot n 8) e *
          wordsVal s.mem base (slot n 7) n ^ val32 s.mem base (exp2 n) e % m ∧
      OutsS base (s.gpr .esp) (scratch n) s.mem t.mem ∧
      (∀ r ∈ calleeSaved, t.gpr r = s.gpr r) ∧ t.rd = s.rd ∧ t.wr = s.wr := by
  refine WP.of_fp (show noFp (body2 n) = true from rfl) ?_
  have nw := E.nowrap
  have hz24 : 24 ≤ size := by simp only [contextBytes, slot, stride] at hz; omega_using [hz]
  unfold body2
  refine WP.seq (WP.mono (save_ok E hz24) fun u ⟨Su, Saved, Ou, Ku⟩ => ?_)
  have uesp : u.gpr .esp = s.gpr .esp := Ku.1 _ (by decide)
  have vals : ∀ {d k : Nat}, 24 ≤ d → d + 4 * k ≤ 2 ^ 64 →
      val32 u.mem base d k = val32 s.mem base d k :=
    fun hd hk => Ou.val32 (by omega_using [hd]) hk
  have V : wordsVal u.mem base (slot n 0) n = m := by
    rw [wordsVal_eq_val32, vals (by simp only [slot]; omega_using []) (by simp only [slot, stride]; omega_using [hn48]),
      ← wordsVal_eq_val32, hv]
  have Ag : ArgE e base (contextBytes n) (u.gpr .esp) u := by
    rw [uesp]; exact ArgE.saved E hz A1.val A1.rd A1.fit (A1.apart _ E.wr) Ou Ku hn
  have wv : ∀ {d : Nat}, 24 ≤ d → d + 4 * (2 * n) ≤ 2 ^ 64 →
      wordsVal u.mem base d n = wordsVal s.mem base d n := fun hd hk => by
    rw [wordsVal_eq_val32, wordsVal_eq_val32]; exact vals hd hk
  refine WP.seq (WP.mono (core2_ok Su (by rw [uesp]; exact R) hz hn hn48 he hen Ag V hm1 hodd)
    fun v ⟨Vv, Ov, Kv⟩ => ?_)
  rw [uesp] at Ov
  refine WP.mono (restore_ok (Su.of_keeps Kv (by decide)) hz24 (core_saved Ov R nw hz24 Saved))
    fun t R' hbp => ⟨?_, ?_, R'.abiFp (by decide) (by decide) ?_ hbp, ?_, ?_⟩
  · rw [R'.mem, Vv, wv (d := slot n 5) (by simp only [slot]; omega_using [])
      (by simp only [slot, stride]; omega_using [hn48]),
      wv (d := slot n 7) (by simp only [slot]; omega_using [])
      (by simp only [slot, stride]; omega_using [hn48]),
      vals (d := slot n 8) (by simp only [slot]; omega_using [])
      (by simp only [slot, stride]; omega_using [hn48, hen]),
      vals (d := exp2 n) (by simp only [exp2, slot]; omega_using [])
      (by simp only [exp2, slot, stride]; omega_using [hn48, hen])]
  · rw [R'.mem]
    refine (OutsS.of_outs (Outs.of_outside (Ou.mono (by decide) (by decide)) (List.mem_cons_self ..))).trans ?_
    refine Ov.widen fun y hy r hr => ?_
    simp only [coreRanges, List.mem_cons, List.not_mem_nil, or_false] at hr
    have h0 := hy (0, 64) (List.mem_cons_self ..)
    have h1 := hy _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    rcases hr with rfl | rfl <;> dsimp only at * <;> omega_arith
  · exact (Kv.1 _ (by decide)).trans (Ku.1 _ (by decide))
  · rw [R'.rd, Kv.2.1, Ku.2.1]
  · rw [R'.wr, Kv.2.2, Ku.2.2]
end

/-! ## The trace

Two runs of `core2` from the same stack pointer and working space leak the
same trace. As for `core` (`Wk`), what each piece needs of a run each piece
keeps (`Wc`): the state `St`, the counter where the code uses it, and the
cells that a later call takes as its second operand below the modulus. The
pieces between calls are checked by the taint analysis, whose result does
not depend on the offsets (`check_of_erase_eq`); the calls are related by
`mul_relCT`.
-/

section
variable {n e : Nat} {base : Addr} {sp : BitVec 32}

/-- A run of `core2`: its state `St` from a start at `sp`, the counter `cnt`
in `esi` where known, and the cells `cs` below the modulus. -/
def Wc (n : Nat) (base : Addr) (sp : BitVec 32) (cnt : Option Nat) (cs : List Cell) (u : State) : Prop :=
  ∃ size m s₀, St n m size base s₀ u ∧ s₀.gpr .esp = sp ∧
    (∀ c, cnt = some c → u.gpr .esi = BitVec.ofNat 32 c) ∧
    ∀ x ∈ cs, wordsVal u.mem base (x.off n) n < m

theorem Wc.agree {cnt : Option Nat} {cs : List Cell} {s t : State} (W₁ : Wc n base sp cnt cs s)
    (W₂ : Wc n base sp cnt cs t) : VG.X86.Taint.Agree (workspaceTaint cnt.isSome) s t := by
  obtain ⟨_, _, _, S₁, _, c₁, _⟩ := W₁
  obtain ⟨_, _, _, S₂, _, c₂, _⟩ := W₂
  have edi : s.gpr .edi = t.gpr .edi :=
    BitVec.eq_of_toNat_eq (S₁.ctx.scr.edi_toNat.trans S₂.ctx.scr.edi_toNat.symm)
  cases cnt with
  | none => exact agree_regs (rs := [.edi]) fun r hr => by obtain rfl := List.mem_singleton.mp hr; exact edi
  | some c =>
    refine agree_regs (rs := [.edi, .esi]) fun r hr => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact edi
    · rw [c₁ c rfl, c₂ c rfl]

/-- A piece the taint analysis checks, for a run that also meets `X`. -/
theorem wc_taint {cnt : Option Nat} {cs : List Cell} {c : Prog isa} {X F : State → Prop}
    {hc : VG.Taint.Hint VG.X86.Taint.T}
    (hT : (VG.Taint.check taint (workspaceTaint cnt.isSome) c hc).isSome = true)
    (hw : ∀ u, Wc n base sp cnt cs u → X u → WP isa c u F) :
    RelCT isa (Both fun u => Wc n base sp cnt cs u ∧ X u) c (Both F) :=
  relCT_both (RelCT.taint _ (fun _ _ h => Wc.agree h.1.1 h.2.1) hT) fun u h => hw u h.1 h.2

/-- The run after a piece that writes the cell `w` (or none): the cells of
`cs'` are `w`, below the modulus, or cells of `cs` that it keeps. -/
theorem wc_set {size m : Nat} {s₀ u v : State} {cnt : Option Nat} {cs cs' : List Cell} {w : Option Cell}
    (Sv : St n m size base s₀ v) (hsp : s₀.gpr .esp = sp)
    (cv : ∀ c, cnt = some c → v.gpr .esi = BitVec.ofNat 32 c)
    (B : ∀ x ∈ cs, wordsVal u.mem base (x.off n) n < m) (hcs : ∀ x ∈ cs, x.len n e = 2 * n)
    (K : Kept n e base w u.mem v.mem)
    (hnew : ∀ x ∈ cs', some x = w → wordsVal v.mem base (x.off n) n < m)
    (hcs' : ∀ x ∈ cs', some x = w ∨ (x ∈ cs ∧ some x ≠ w)) : Wc n base sp cnt cs' v := by
  refine ⟨size, m, s₀, Sv, hsp, cv, fun x hx => ?_⟩
  rcases hcs' x hx with h | ⟨hx', hxw⟩
  · exact hnew x hx h
  · have k := K x hxw
    rw [hcs x hx'] at k
    rw [wordsVal_eq_val32, k, ← wordsVal_eq_val32]
    exact B x hx'

/-- A multiplication into the cell `w` (slot `o`) by the cell `wb` (slot `b`). -/
theorem wc_mul {cnt : Option Nat} {cs cs' : List Cell} (hn : 6 ≤ n) (he : e ≤ 2 * n) {o a b : Nat} (w wb : Cell)
    (hwo : w.off n = slot n o) (hwl : w.len n e = 2 * n) (hbo : wb.off n = slot n b)
    (ho : 4 ≤ o) (ho7 : o ≤ 7) (ha : 4 ≤ a) (ha7 : a ≤ 7) (hb4 : 4 ≤ b) (hb7 : b ≤ 7) (hb : wb ∈ cs)
    (hcs : ∀ x ∈ cs, x.len n e = 2 * n) (hcs' : ∀ x ∈ cs', some x = some w ∨ (x ∈ cs ∧ some x ≠ some w)) :
    RelCT isa (Both (Wc n base sp cnt cs)) (VG.Impl.Dsa.X86.Pow.mul n o a b) (Both (Wc n base sp cnt cs')) := by
  refine relCT_both ((mul_relCT (base := base) sp (by omega) ho ho7 ha ha7 hb4 hb7).mono
    (fun _ _ h => ⟨?_, ?_⟩) fun _ _ h => h) ?_
  · obtain ⟨size, m, s₀, S, e', _, B⟩ := h.1
    exact ⟨size, m, S.ctx, e' ▸ S.room, S.esp.trans e', by rw [← hbo]; exact B wb hb⟩
  · obtain ⟨size, m, s₀, S, e', _, B⟩ := h.2
    exact ⟨size, m, S.ctx, e' ▸ S.room, S.esp.trans e', by rw [← hbo]; exact B wb hb⟩
  intro u ⟨size, m, s₀, S, e', c, B⟩
  refine WP.mono (mulC_ok S hn he w hwo hwl ho ho7 ha ha7 hb4 hb7 (by rw [← hbo]; exact B wb hb))
    fun v ⟨Sv, iv, L, _, K, _⟩ => wc_set Sv e' (fun c' h => by rw [iv]; exact c c' h) B hcs K
      (fun x _ hx => by obtain rfl := Option.some.inj hx; rw [hwo]; exact L) hcs'

def copyHint (counter : Bool) : VG.Taint.Hint VG.X86.Taint.T :=
  VG.Taint.hintOf taint (workspaceTaint counter) (Code.erase (copyWords 1 0 0))

theorem copy_check (counter : Bool) (n src dst : Nat) :
    (VG.Taint.check taint (workspaceTaint counter) (copyWords n src dst) (copyHint counter)).isSome = true :=
  (congrArg Option.isSome (check_of_erase_eq (copyWords n src dst) (copyWords 1 0 0) (workspaceTaint counter)
    (copyHint counter) rfl (by cases counter <;> rfl) (by cases counter <;> kernel_rfl))).trans
    (by cases counter <;> kernel_rfl)

def select2Hint : VG.Taint.Hint VG.X86.Taint.T :=
  VG.Taint.hintOf taint (workspaceTaint true) (Code.erase (select2 1))

theorem select2_check (n : Nat) :
    (VG.Taint.check taint (workspaceTaint true) (select2 n) select2Hint).isSome = true :=
  (congrArg Option.isSome (check_of_erase_eq (select2 n) (select2 1) (workspaceTaint true) select2Hint rfl rfl
    (by kernel_rfl))).trans (by kernel_rfl)

/-- Cells that are not exponents hold `2 n` words. -/
theorem res_len {cs : List Cell} (h : ∀ x ∈ cs, x ≠ Cell.u ∧ x ≠ Cell.v) : ∀ x ∈ cs, x.len n e = 2 * n := by
  intro x hx
  have := h x hx
  cases x <;> first | rfl | exact absurd rfl this.1 | exact absurd rfl this.2

/-- The cells an iteration keeps below the modulus: the entries and the result. -/
abbrev loopCells : List Cell := [.y, .g, .r, .gy, .acc]

theorem loopCells_len (x : Cell) (hx : x ∈ loopCells) : x.len n e = 2 * n := by
  simp only [loopCells, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl <;> rfl

theorem entry_lt {m : Nat} {mem : Mem} (B : ∀ x ∈ loopCells, wordsVal mem base (x.off n) n < m) (d : Nat) :
    wordsVal mem base (entryOff n d) n < m := by
  unfold entryOff
  split
  · exact B .g (by decide)
  split
  · exact B .y (by decide)
  split
  · exact B .gy (by decide)
  · exact B .r (by decide)

/-- The entries. -/
theorem wc_table (hn : 6 ≤ n) (he : e ≤ 2 * n) :
    RelCT isa (Both (Wc n base sp none [.y])) (table2 n) (Both (Wc n base sp none loopCells)) := by
  have none_cnt : ∀ {u : State} (c : Nat), (none : Option Nat) = some c → u.gpr .esi = BitVec.ofNat 32 c :=
    fun _ h => nomatch h
  unfold table2
  refine VG.RelCT.seq (wc_mul (cs' := [.y, .g]) hn he .g .y rfl rfl rfl (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (res_len (by decide)) (by decide)) ?_
  refine VG.RelCT.seq (wc_mul (cs' := [.y, .g, .sel]) hn he .sel .y rfl rfl rfl (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (res_len (by decide)) (by decide)) ?_
  refine VG.RelCT.seq (((wc_taint (cnt := none) (cs := [.y, .g, .sel]) (X := fun _ => True)
    (F := Wc n base sp none [.acc, .y, .g, .sel]) (hc := oneHint false)
    (by rw [show (none : Option Nat).isSome = false from rfl, one_check]; rfl) fun u W _ => ?_)).mono
    (fun _ _ h => ⟨⟨h.1, trivial⟩, ⟨h.2, trivial⟩⟩) fun _ _ h => h) ?_
  · obtain ⟨size, m, s₀, S, e', _, B⟩ := W
    exact WP.mono (oneC_ok (e := e) S he .acc rfl) fun v ⟨Sv, O, K⟩ => wc_set Sv e' none_cnt B (res_len (by decide)) K
      (fun x _ hx => by obtain rfl := Option.some.inj hx; rw [O]; exact S.ctx.gt_one) (by decide)
  refine VG.RelCT.seq (wc_mul (cs' := [.acc, .y, .g, .sel]) hn he .acc .acc rfl rfl rfl (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (res_len (by decide)) (by decide)) ?_
  refine VG.RelCT.seq (((wc_taint (cnt := none) (cs := [.acc, .y, .g, .sel]) (X := fun _ => True)
    (F := Wc n base sp none [.r, .acc, .y, .g, .sel]) (hc := copyHint false)
    (copy_check false n _ _) fun u W _ => ?_)).mono
    (fun _ _ h => ⟨⟨h.1, trivial⟩, ⟨h.2, trivial⟩⟩) fun _ _ h => h) ?_
  · obtain ⟨size, m, s₀, S, e', _, B⟩ := W
    exact WP.mono (copyC_ok (e := e) S he .acc .r rfl rfl (by decide)) fun v ⟨Sv, V, K, _⟩ =>
      wc_set Sv e' none_cnt B (res_len (by decide)) K
        (fun x _ hx => by obtain rfl := Option.some.inj hx; rw [V]; exact B .acc (by decide)) (by decide)
  refine VG.RelCT.seq (wc_mul (cs' := [.r, .acc, .y, .g, .sel]) hn he .y .sel rfl rfl rfl (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (res_len (by decide)) (by decide)) ?_
  refine VG.RelCT.seq (((wc_taint (cnt := none) (cs := [.r, .acc, .y, .g, .sel]) (X := fun _ => True)
    (F := Wc n base sp none [.gy, .r, .acc, .y, .g, .sel]) (hc := copyHint false)
    (copy_check false n _ _) fun u W _ => ?_)).mono
    (fun _ _ h => ⟨⟨h.1, trivial⟩, ⟨h.2, trivial⟩⟩) fun _ _ h => h) ?_
  · obtain ⟨size, m, s₀, S, e', _, B⟩ := W
    exact WP.mono (copyC_ok (e := e) S he .y .gy rfl rfl (by decide)) fun v ⟨Sv, V, K, _⟩ =>
      wc_set Sv e' none_cnt B (res_len (by decide)) K
        (fun x _ hx => by obtain rfl := Option.some.inj hx; rw [V]; exact B .y (by decide)) (by decide)
  refine ((wc_taint (cnt := none) (cs := [.gy, .r, .acc, .y, .g, .sel]) (X := fun _ => True)
    (F := Wc n base sp none loopCells) (hc := copyHint false)
    (copy_check false n _ _) fun u W _ => ?_)).mono
    (fun _ _ h => ⟨⟨h.1, trivial⟩, ⟨h.2, trivial⟩⟩) fun _ _ h => h
  obtain ⟨size, m, s₀, S, e', _, B⟩ := W
  exact WP.mono (copyC_ok (e := e) S he .sel .y rfl rfl (by decide)) fun v ⟨Sv, V, K, _⟩ =>
    wc_set Sv e' none_cnt B (res_len (by decide)) K
      (fun x _ hx => by obtain rfl := Option.some.inj hx; rw [V]; exact B .sel (by decide)) (by decide)

/-! ### The window's trace -/

/-- A copy of the cell `src` into the cell `dst`. -/
theorem wc_copy (he : e ≤ 2 * n) {cs cs' : List Cell} (src dst : Cell)
    (hs : src.len n e = 2 * n) (hd : dst.len n e = 2 * n) (hne : dst ≠ src)
    (hcs : ∀ x ∈ cs, x.len n e = 2 * n) (hsrc : dst ∈ cs' → src ∈ cs)
    (hcs' : ∀ x ∈ cs', some x = some dst ∨ (x ∈ cs ∧ some x ≠ some dst)) :
    RelCT isa (Both (Wc n base sp none cs)) (copyWords n (src.off n) (dst.off n))
      (Both (Wc n base sp none cs')) :=
  ((wc_taint (cnt := none) (cs := cs) (X := fun _ => True) (F := Wc n base sp none cs') (hc := copyHint false)
    (copy_check false n _ _) fun u W _ => by
      obtain ⟨size, m, s₀, S, e', _, B⟩ := W
      exact WP.mono (copyC_ok (e := e) S he src dst hs hd hne) fun v ⟨Sv, V, K, _⟩ =>
        wc_set Sv e' (fun _ h => nomatch h) B hcs K
          (fun x hx hw => by obtain rfl := Option.some.inj hw; rw [V]; exact B src (hsrc hx)) hcs')).mono
    (fun _ _ h => ⟨⟨h.1, trivial⟩, ⟨h.2, trivial⟩⟩) fun _ _ h => h

theorem selCells_len (x : Cell) (hx : x ∈ Cell.sel :: loopCells) : x.len n e = 2 * n := by
  simp only [loopCells, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- The window's entries. -/
theorem wc_tableW (hn : 6 ≤ n) (he : e ≤ 2 * n) :
    RelCT isa (Both (Wc n base sp none [.y])) (tableW n) (Both (Wc n base sp none loopCells)) := by
  unfold tableW
  refine VG.RelCT.seq (wc_copy (cs' := [.y]) he .g .sel rfl rfl (by decide) (res_len (by decide))
    (by decide) (by decide)) ?_
  refine VG.RelCT.seq (wc_table hn he) ?_
  refine VG.RelCT.seq (wc_mul (cs' := .sel :: loopCells) hn he .sel .g rfl rfl rfl (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) loopCells_len (by decide)) ?_
  refine VG.RelCT.seq (wc_copy (cs' := .sel :: loopCells) he .sel .y rfl rfl (by decide) selCells_len
    (by decide) (by decide)) ?_
  refine VG.RelCT.seq (wc_mul (cs' := .sel :: loopCells) hn he .sel .g rfl rfl rfl (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) selCells_len (by decide)) ?_
  exact wc_copy (cs' := loopCells) he .sel .gy rfl rfl (by decide) selCells_len (by decide) (by decide)

theorem edi_of_scr {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) :
    s.gpr .edi = BitVec.ofNat 32 base.toNat := by
  apply BitVec.eq_of_toNat_eq
  have := hs.edi_toNat
  have := (s.gpr .edi).isLt
  rw [hs.edi_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_arith)]

/-! ### The window's pass, reading its exponent's length

Where the pass reads the second argument, its address is public (`esp`),
but the analysis does not know the value read: each such block is checked
for its trace alone, from the working space, the stack pointer and the
counter, and what it computes from the argument, the same in both runs
(`ArgE`), each run's proof gives (`Wa`). The digit's load through `eax`
and the shift's loop are then checked from the registers that hold it. -/

/-- A run of the window's pass: `Wc`, and its arguments. -/
def Wa (n e : Nat) (base : Addr) (sp : BitVec 32) (cnt : Option Nat) (cs : List Cell) (u : State) : Prop :=
  Wc n base sp cnt cs u ∧ ArgE e base (contextBytes n) sp u

/-- The registers two runs of the pass share. -/
theorem wc_regs {cnt : Option Nat} {cs : List Cell} {s t : State} (W₁ : Wc n base sp cnt cs s)
    (W₂ : Wc n base sp cnt cs t) :
    s.gpr .edi = t.gpr .edi ∧ (∀ c, cnt = some c → s.gpr .esi = t.gpr .esi) := by
  obtain ⟨_, _, _, S₁, _, c₁, _⟩ := W₁
  obtain ⟨_, _, _, S₂, _, c₂, _⟩ := W₂
  exact ⟨BitVec.eq_of_toNat_eq (S₁.ctx.scr.edi_toNat.trans S₂.ctx.scr.edi_toNat.symm),
    fun c h => by rw [c₁ c h, c₂ c h]⟩

/-- A piece of the pass, given what it keeps of the arguments. -/
theorem relCT_arg {P Q : State → Prop} {c : Prog isa} (h : RelCT isa (Both P) c (Both Q))
    (hw : ∀ u, P u → ArgE e base (contextBytes n) sp u → WP isa c u (ArgE e base (contextBytes n) sp)) :
    RelCT isa (Both fun u => P u ∧ ArgE e base (contextBytes n) sp u) c
      (Both fun u => Q u ∧ ArgE e base (contextBytes n) sp u) :=
  ((h.mono (fun _ _ H => ⟨H.1.1, H.2.1⟩) fun _ _ H => H).wp (F₁ := ArgE e base (contextBytes n) sp)
    (F₂ := ArgE e base (contextBytes n) sp) fun _ _ H => ⟨hw _ H.1.1 H.1.2, hw _ H.2.1 H.2.2⟩).mono
    (fun _ _ H => H) fun _ _ H => ⟨⟨H.1.1, H.2.1⟩, ⟨H.1.2, H.2.2⟩⟩

/-- `wc_mul`, keeping the arguments. -/
theorem wa_mul {cnt : Option Nat} {cs cs' : List Cell} (hn : 6 ≤ n) (he : e ≤ 2 * n) {o a b : Nat} (w wb : Cell)
    (hwo : w.off n = slot n o) (hwl : w.len n e = 2 * n) (hbo : wb.off n = slot n b)
    (ho : 4 ≤ o) (ho7 : o ≤ 7) (ha : 4 ≤ a) (ha7 : a ≤ 7) (hb4 : 4 ≤ b) (hb7 : b ≤ 7) (hb : wb ∈ cs)
    (hcs : ∀ x ∈ cs, x.len n e = 2 * n) (hcs' : ∀ x ∈ cs', some x = some w ∨ (x ∈ cs ∧ some x ≠ some w)) :
    RelCT isa (Both (Wa n e base sp cnt cs)) (VG.Impl.Dsa.X86.Pow.mul n o a b) (Both (Wa n e base sp cnt cs')) :=
  relCT_arg (wc_mul hn he w wb hwo hwl hbo ho ho7 ha ha7 hb4 hb7 hb hcs hcs') fun u W A => by
    obtain ⟨size, m, s₀, S, _, _, B⟩ := W
    exact WP.mono (mulC_ok (e := e) S hn he w hwo hwl ho ho7 ha ha7 hb4 hb7 (by rw [← hbo]; exact B wb hb))
      fun v ⟨Sv, _⟩ => A.next S Sv

/-- The digit's first instructions: the address of the exponent's top word,
`edi + 4 e`, in `eax`. -/
def digitA : List Instr := [.mov .eax expBytes, .alu .add .eax (.reg .edi)]

/-- The digit's last instructions: the window from that word. -/
def digitB (n : Nat) : List Instr :=
  [.mov .eax (.mem (at_ .eax (slot n 8 - 4))), .shift .shr .eax 30, .store (sc windowOffset) .eax]

theorem digitW_eq (n : Nat) : digitW n = digitA ++ digitB n := rfl

theorem digitA_check :
    (VG.Taint.check taint (τr [.edi, .esp, .esi]) (.block digitA) (.block [])).isSome = true := by
  kernel_rfl

theorem digitB_check (n : Nat) :
    (VG.Taint.check taint (τr [.edi, .esp, .esi, .eax]) (.block (digitB n)) (.block [])).isSome = true :=
  (congrArg Option.isSome (check_of_erase_eq (.block (digitB n)) (.block (digitB 1)) (τr [.edi, .esp, .esi, .eax])
    (.block []) rfl rfl rfl)).trans (by kernel_rfl)

/-- The shift's start: its carry, pointer and bound. -/
def shiftA : List Instr :=
  [.mov .ecx (.imm 0), .mov .ebx (.reg .edi), .mov .edx (.reg .edi), .alu .add .edx expBytes]

theorem shiftA_check :
    (VG.Taint.check taint (τr [.edi, .esp, .esi]) (.block shiftA) (.block [])).isSome = true := by
  kernel_rfl

/-- The shift's loop. -/
def shiftB (o : Nat) : Prog isa :=
  .loop (.block [.alu .add .ecx (.imm 0xFFFFFFFF), .mov .eax (.mem (at_ .ebx o)), .alu .adc .eax (.reg .eax),
    .store (at_ .ebx o) .eax, .mov .ecx (.imm 0), .alu .adc .ecx (.imm 0),
    .alu .add .ebx (.imm 4), .alu .cmp .ebx (.reg .edx)]) .ne

theorem shiftOneE_eq (o : Nat) : shiftOneE o = .seq (.block shiftA) (shiftB o) := rfl

def shiftBHint : VG.Taint.Hint VG.X86.Taint.T :=
  VG.Taint.hintOf taint (τr [.edi, .esp, .esi, .ebx, .edx]) (Code.erase (shiftB 0))

theorem shiftB_check (o : Nat) :
    (VG.Taint.check taint (τr [.edi, .esp, .esi, .ebx, .edx]) (shiftB o) shiftBHint).isSome = true :=
  (congrArg Option.isSome (check_of_erase_eq (shiftB o) (shiftB 0) (τr [.edi, .esp, .esi, .ebx, .edx])
    shiftBHint rfl rfl (by kernel_rfl))).trans (by kernel_rfl)

theorem startW_check :
    (VG.Taint.check taint (τr [.edi, .esp]) (.block startW) (.block [])).isSome = true := by
  kernel_rfl

/-- A block of the pass that reads the second argument: its trace, from the
working space, the stack pointer and the counter. -/
theorem wa_trace {j : Nat} {cs : List Cell} {is : List Instr}
    (hT : (VG.Taint.check taint (τr [.edi, .esp, .esi]) (.block is) (.block [])).isSome = true) :
    RelCT isa (Both (Wa n e base sp (some j) cs)) (.block is) fun _ _ => True :=
  RelCT.taint (A := taint) (τr [.edi, .esp, .esi]) (fun s t ⟨⟨W₁, A₁⟩, ⟨W₂, A₂⟩⟩ =>
    agree_regs (rs := [.edi, .esp, .esi]) fun r hr => by
    obtain ⟨di, si⟩ := wc_regs W₁ W₂
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact di
    · exact A₁.esp.trans A₂.esp.symm
    · exact si j rfl) hT

/-- The window word, from the exponent's top word: its trace. -/
theorem wa_digit_trace {j : Nat} {cs : List Cell} :
    RelCT isa (Both (Wa n e base sp (some j) cs)) (.block (digitW n)) fun _ _ => True := by
  rw [digitW_eq]
  refine RelCT.block_append (RelCT.seq (R := Both fun u => u.gpr .edi = BitVec.ofNat 32 base.toNat ∧
    u.gpr .esp = sp ∧ u.gpr .esi = BitVec.ofNat 32 j ∧
    u.gpr .eax = u.gpr .edi + BitVec.ofNat 32 (4 * e)) ?_ ?_)
  · refine relCT_both (wa_trace digitA_check) fun u ⟨W, A⟩ => ?_
    obtain ⟨_, _, _, S, _, c, _⟩ := W
    unfold digitA
    refine wp_movS A.read fun u₁ U₁ _ => wp_addS rfl fun v U₂ _ => WP.block_nil ⟨?_, ?_, ?_, ?_⟩
    · rw [U₂.other _ (by decide), U₁.other _ (by decide)]; exact edi_of_scr S.ctx.scr
    · rw [U₂.other _ (by decide), U₁.other _ (by decide)]; exact A.esp
    · rw [U₂.other _ (by decide), U₁.other _ (by decide)]; exact c j rfl
    · rw [U₂.gpr, U₁.gpr, U₂.other _ (by decide), U₁.other _ (by decide), BitVec.add_comm]
  · exact RelCT.taint (A := taint) (τr [.edi, .esp, .esi, .eax]) (fun s t ⟨⟨d₁, p₁, i₁, a₁⟩, ⟨d₂, p₂, i₂, a₂⟩⟩ =>
      agree_regs (rs := [.edi, .esp, .esi, .eax]) fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl
        · rw [d₁, d₂]
        · rw [p₁, p₂]
        · rw [i₁, i₂]
        · rw [a₁, a₂, d₁, d₂]) (digitB_check n)

/-- The exponent's shift: its trace. -/
theorem wa_shift_trace {j o : Nat} {cs : List Cell} :
    RelCT isa (Both (Wa n e base sp (some j) cs)) (shiftOneE o) fun _ _ => True := by
  rw [shiftOneE_eq]
  refine RelCT.seq (R := Both fun u => u.gpr .edi = BitVec.ofNat 32 base.toNat ∧
    u.gpr .esp = sp ∧ u.gpr .esi = BitVec.ofNat 32 j ∧ u.gpr .ebx = u.gpr .edi ∧
    u.gpr .edx = u.gpr .edi + BitVec.ofNat 32 (4 * e)) ?_ ?_
  · refine relCT_both (wa_trace shiftA_check) fun u ⟨W, A⟩ => ?_
    obtain ⟨_, _, _, S, _, c, _⟩ := W
    unfold shiftA
    refine wp_movS rfl fun u₁ U₁ _ => wp_movS rfl fun u₂ U₂ _ => wp_movS rfl fun u₃ U₃ _ => ?_
    have k₃ : Keeps [.ecx, .ebx, .edx] u u₃ :=
      ((U₁.keeps.mono (by decide)).trans (U₂.keeps.mono (by decide))).trans (U₃.keeps.mono (by decide))
    have m₃ : u₃.mem = u.mem := U₃.mem.trans (U₂.mem.trans U₁.mem)
    refine wp_addS ((readSrc_expBytes (k₃.1 _ (by decide)) m₃ k₃.2.1 k₃.2.2).trans A.read) fun v U₄ _ =>
      WP.block_nil ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [U₄.other _ (by decide), k₃.1 _ (by decide)]; exact edi_of_scr S.ctx.scr
    · rw [U₄.other _ (by decide), k₃.1 _ (by decide)]; exact A.esp
    · rw [U₄.other _ (by decide), k₃.1 _ (by decide)]; exact c j rfl
    · rw [U₄.other _ (by decide), U₃.other _ (by decide), U₂.gpr, U₄.other _ (by decide),
        U₃.other _ (by decide), U₂.other _ (by decide)]
    · rw [U₄.gpr, U₃.gpr, U₄.other _ (by decide), U₃.other _ (by decide)]
  · exact RelCT.taint (A := taint) (τr [.edi, .esp, .esi, .ebx, .edx])
      (fun s t ⟨⟨d₁, p₁, i₁, b₁, x₁⟩, ⟨d₂, p₂, i₂, b₂, x₂⟩⟩ =>
        agree_regs (rs := [.edi, .esp, .esi, .ebx, .edx]) fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl
        · rw [d₁, d₂]
        · rw [p₁, p₂]
        · rw [i₁, i₂]
        · rw [b₁, b₂, d₁, d₂]
        · rw [x₁, x₂, d₁, d₂]) (shiftB_check _)

/-- The exponent in the cell `w` shifted, keeping the run. -/
theorem wa_shift {j : Nat} (he0 : 0 < e) (he : e ≤ 2 * n) (w : Cell) (hw : w.len n e = e)
    (hnot : w ∉ loopCells) (hk : ∀ x ∈ loopCells, some x = some w ∨ (x ∈ loopCells ∧ some x ≠ some w)) :
    RelCT isa (Both (Wa n e base sp (some j) loopCells)) (shiftOneE (w.off n))
      (Both (Wa n e base sp (some j) loopCells)) :=
  relCT_both wa_shift_trace fun u ⟨W, A⟩ => by
    obtain ⟨size, m, s₀, S, hsp, c, B⟩ := W
    exact WP.mono (shiftEC_ok S (hsp ▸ A) he0 he w hw) fun v ⟨Sv, iv, _, K⟩ =>
      ⟨wc_set Sv hsp (fun c' h => by rw [iv]; exact c c' h) B loopCells_len K (fun x hm hx => by
        obtain rfl := Option.some.inj hx; exact absurd hm hnot) hk, A.next S Sv⟩

theorem wc_stepW {j : Nat} (hn : 6 ≤ n) (he0 : 0 < e) (he : e ≤ 2 * n) (hj : 0 < j) (hj32 : j < 2 ^ 32) :
    RelCT isa (Both (Wa n e base sp (some j) loopCells)) (stepW n)
      (Both fun u => Wa n e base sp (some (j - 1)) loopCells u ∧ u.zf = some (decide (j = 1))) := by
  have tr : ∀ s t : State, Both (Wc n base sp (some j) loopCells) s t →
      Both (fun u => Wc n base sp (some j) loopCells u ∧ True) s t := fun _ _ h => ⟨⟨h.1, trivial⟩, ⟨h.2, trivial⟩⟩
  have same : ∀ x ∈ loopCells, some x = some Cell.acc ∨ (x ∈ loopCells ∧ some x ≠ some Cell.acc) := by decide
  unfold stepW
  refine VG.RelCT.seq (wa_mul (cs' := loopCells) hn he .acc .acc rfl rfl rfl (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) loopCells_len same) ?_
  refine VG.RelCT.seq (wa_mul (cs' := loopCells) hn he .acc .acc rfl rfl rfl (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) loopCells_len same) ?_
  refine VG.RelCT.seq (relCT_both wa_digit_trace (F := fun u => Wa n e base sp (some j) loopCells u ∧
    w32 u.mem base 4 < 4) fun u ⟨W, A⟩ => ?_) ?_
  · obtain ⟨size, m, s₀, S, hsp, c, B⟩ := W
    refine WP.mono (digitWC_ok S (hsp ▸ A) he0 he) fun v ⟨Sv, iv, D, K⟩ =>
      ⟨⟨wc_set Sv hsp (fun c' h => by rw [iv]; exact c c' h) B loopCells_len K (fun x _ hx => nomatch hx)
        (by decide), A.next S Sv⟩, ?_⟩
    rw [D]
    exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2 (by have := val32_lt u.mem base (slot n 8) e; omega)
  refine VG.RelCT.seq ((relCT_arg (P := fun u => Wc n base sp (some j) loopCells u ∧ w32 u.mem base 4 < 4)
    (wc_taint (cnt := some j) (cs := loopCells) (F := Wc n base sp (some j) (.sel :: loopCells))
    (hc := select2Hint) (select2_check n) fun u W hw => ?_) fun u ⟨W, hw⟩ A => ?_).mono
    (fun _ _ h => ⟨⟨⟨h.1.1.1, h.1.2⟩, h.1.1.2⟩, ⟨⟨h.2.1.1, h.2.2⟩, h.2.1.2⟩⟩) fun _ _ h => h) ?_
  · obtain ⟨size, m, s₀, S, hsp, c, B⟩ := W
    exact WP.mono (selectC_ok (e := e) S he hw) fun v ⟨Sv, iv, V, K⟩ =>
      wc_set Sv hsp (fun c' h => by rw [iv]; exact c c' h) B loopCells_len K
        (fun x _ hx => by obtain rfl := Option.some.inj hx; rw [show Cell.off n .sel = slot n 7 from rfl, V]; exact entry_lt B _)
        (by decide)
  · obtain ⟨size, m, s₀, S, hsp, c, B⟩ := W
    exact WP.mono (selectC_ok (e := e) S he hw) fun v ⟨Sv, _⟩ => A.next S Sv
  refine VG.RelCT.seq (wa_mul (cs := .sel :: loopCells) (cs' := loopCells) hn he .acc .sel rfl rfl rfl (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) selCells_len (by decide)) ?_
  refine VG.RelCT.seq (wa_shift he0 he .u rfl (by decide) (by decide)) ?_
  refine VG.RelCT.seq (wa_shift he0 he .u rfl (by decide) (by decide)) ?_
  refine ((relCT_arg (P := Wc n base sp (some j) loopCells)
    (Q := fun u => Wc n base sp (some (j - 1)) loopCells u ∧ u.zf = some (decide (j = 1)))
    ((wc_taint (cnt := some j) (cs := loopCells) (X := fun _ => True) (hc := .block [])
    (show (VG.Taint.check taint (workspaceTaint true) _ _).isSome = true from rfl) fun u W _ => ?_).mono tr
    fun _ _ h => h) fun u _ A => ?_).mono (fun _ _ h => h)
    fun _ _ h => ⟨⟨⟨h.1.1.1, h.1.2⟩, h.1.1.2⟩, ⟨⟨h.2.1.1, h.2.2⟩, h.2.1.2⟩⟩)
  · obtain ⟨size, m, s₀, S, hsp, c, B⟩ := W
    have hc := c j rfl
    refine wp_subS rfl fun v uv _ => ?_
    refine wp_cmpS rfl fun w fw zw => WP.block_nil ?_
    have mw : w.mem = u.mem := fw.mem.trans uv.mem
    have kw : Keeps powerClob u w := (uv.keeps.mono (by decide)).trans (fw.keeps _)
    refine ⟨⟨size, m, s₀, ⟨⟨S.ctx.scr.of_keeps kw (by decide), S.ctx.size_le, mw ▸ S.ctx.modulus, S.ctx.gt_one,
      mw ▸ S.ctx.inverse⟩, S.room, S.keeps.trans kw, mw ▸ S.mem⟩, hsp, fun c' h => ?_, fun b hb => ?_⟩, ?_⟩
    · cases h; rw [fw.gpr, uv.gpr, hc, counter_sub hj32 hj]
    · rw [mw]; exact B b hb
    · rw [zw, uv.gpr, hc, counter_sub hj32 hj, counter_zero hj32 hj]
  · refine wp_subS rfl fun v uv _ => wp_cmpS rfl fun w fw _ => WP.block_nil ?_
    have kw : Keeps [.esi] u w := uv.keeps.trans (fw.keeps _)
    exact A.transfer (kw.1 _ (by decide)) kw.2.1 kw.2.2 fun k _ _ => by rw [fw.mem, uv.mem]

theorem wc_loopW (hn : 6 ≤ n) (he0 : 0 < e) (he : e ≤ 2 * n) (j : Nat) :
    RelCT isa (fun s t => 0 < j ∧ j < 2 ^ 32 ∧ Both (Wa n e base sp (some j) loopCells) s t)
      (.loop (stepW n) .ne) (Both (Wa n e base sp (some 0) loopCells)) := by
  refine VG.RelCT.loop (M := isa)
    (I := fun j s t => 0 < j ∧ j < 2 ^ 32 ∧ Both (Wa n e base sp (some j) loopCells) s t) (fun j => ?_) j
  by_cases hj : 0 < j ∧ j < 2 ^ 32
  · refine (wc_stepW hn he0 he hj.1 hj.2).mono (fun _ _ h => h.2.2) ?_
    rintro s t ⟨⟨W₁, z₁⟩, ⟨W₂, z₂⟩⟩
    have e₁ : isa.eval .ne s = some (!decide (j = 1)) := by show s.zf.map (!·) = _; rw [z₁]; rfl
    have e₂ : isa.eval .ne t = some (!decide (j = 1)) := by show t.zf.map (!·) = _; rw [z₂]; rfl
    refine ⟨e₁.trans e₂.symm, fun h => ?_, fun h => ?_⟩
    · rw [e₁] at h
      have d : j = 1 := by simpa using h
      rw [d] at W₁ W₂
      exact ⟨W₁, W₂⟩
    · rw [e₁] at h
      have : j ≠ 1 := by simpa using h
      exact ⟨j - 1, by omega, by omega, by omega, W₁, W₂⟩
  · exact VG.RelCT.of_false fun _ _ h => hj ⟨h.1, h.2.1⟩

theorem coreW_relCT {size m : Nat} (hn : 6 ≤ n) (hn48 : n ≤ 48) (he : 0 < e) (hen : e ≤ 2 * n) :
    RelCT isa (Both fun u => CoreIn2 n base sp size m u ∧ ArgE e base (contextBytes n) sp u) (coreW n)
      (fun _ _ => True) := by
  have toWc : ∀ u : State, Wk n base sp none [4] u → Wc n base sp none [.y] u := by
    rintro u ⟨size, m, s₀, S, hsp, c, B⟩
    exact ⟨size, m, s₀, S, hsp, c, fun x hx => by rw [List.mem_singleton.mp hx]; exact B 4 (by simp)⟩
  have toWk : ∀ u : State, Wa n e base sp (some 0) loopCells u → Wk n base sp (some 0) [] u := by
    rintro u ⟨⟨size, m, s₀, S, hsp, c, _⟩, _⟩
    exact ⟨size, m, s₀, S, hsp, c, fun _ h => nomatch h⟩
  have pre : RelCT isa (Both (CoreIn2 n base sp size m)) (.seq (setup2 n) (tableW n))
      (Both (Wc n base sp none loopCells)) := by
    unfold setup2
    refine VG.RelCT.seq (VG.RelCT.seq (wk_seed2 (by omega) hn48) (wk_squarings (by omega) 6)) ?_
    exact (wc_tableW hn hen).mono (fun _ _ h => ⟨toWc _ h.1, toWc _ h.2⟩) fun _ _ h => h
  have go : ∀ u, CoreIn2 n base sp size m u → ArgE e base (contextBytes n) sp u →
      WP isa (.seq (setup2 n) (tableW n)) u (ArgE e base (contextBytes n) sp) := by
    intro u ⟨hs, R, esp, hz, hv, hm1, hodd⟩ A
    rw [← esp] at R
    exact WP.mono (setupW_ok (e := e) hs R hz hn hn48 hen hv hm1 hodd) fun v ⟨Sv, _⟩ => A.of_st Sv
  unfold coreW
  refine RelCT.assoc (VG.RelCT.seq (R := Both (Wa n e base sp none loopCells)) (relCT_arg pre go) ?_)
  refine VG.RelCT.seq (R := Both (Wa n e base sp (some (16 * e)) loopCells)) ?_ ?_
  · refine relCT_both (RelCT.taint (A := taint) (τr [.edi, .esp]) (fun s t ⟨⟨W₁, A₁⟩, ⟨W₂, A₂⟩⟩ =>
      agree_regs (rs := [.edi, .esp]) fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact (wc_regs W₁ W₂).1
      · exact A₁.esp.trans A₂.esp.symm) startW_check) fun u ⟨W, A⟩ => ?_
    obtain ⟨size, m, s₀, S, hsp, c, B⟩ := W
    refine WP.mono (startW_ok A.read (by omega)) fun v ⟨K, M, I⟩ => ?_
    have kv : Keeps powerClob u v := K.mono (by decide)
    have Sv : St n m size base s₀ v := ⟨⟨S.ctx.scr.of_keeps kv (by decide), S.ctx.size_le, M ▸ S.ctx.modulus,
      S.ctx.gt_one, M ▸ S.ctx.inverse⟩, S.room, S.keeps.trans kv, M ▸ S.mem⟩
    exact ⟨⟨size, m, s₀, Sv, hsp, fun c' h => by cases h; exact I, fun b hb => by rw [M]; exact B b hb⟩,
      A.next S Sv⟩
  refine VG.RelCT.seq ((wc_loopW hn he hen (16 * e)).mono (fun _ _ h => ⟨by omega, by omega, h⟩) fun _ _ h => h) ?_
  exact (wk_finish (base := base) (sp := sp) (cnt := some 0) (by omega)).mono
    (fun _ _ h => ⟨toWk _ h.1, toWk _ h.2⟩) fun _ _ h => h

/-! ### The product of two powers' trace -/

/-- The window word's last instructions: from the exponents' top words. -/
def digit2B (n : Nat) : List Instr :=
  [.mov .ecx (.mem (at_ .eax (slot n 8 - 4))), .shift .shr .ecx 31,
   .mov .eax (.mem (at_ .eax (exp2 n - 4))), .shift .shr .eax 31, .alu .add .eax (.reg .eax),
   .alu .add .eax (.reg .ecx), .store (sc windowOffset) .eax]

theorem digit2_eq (n : Nat) : digit2 n = digitA ++ digit2B n := rfl

theorem digit2B_check (n : Nat) :
    (VG.Taint.check taint (τr [.edi, .esp, .esi, .eax]) (.block (digit2B n)) (.block [])).isSome = true :=
  (congrArg Option.isSome (check_of_erase_eq (.block (digit2B n)) (.block (digit2B 1)) (τr [.edi, .esp, .esi, .eax])
    (.block []) rfl rfl rfl)).trans (by kernel_rfl)

theorem start2_check :
    (VG.Taint.check taint (τr [.edi, .esp]) (.block start2) (.block [])).isSome = true := by
  kernel_rfl

/-- The window word of the product of two powers: its trace. -/
theorem wa_digit2_trace {j : Nat} {cs : List Cell} :
    RelCT isa (Both (Wa n e base sp (some j) cs)) (.block (digit2 n)) fun _ _ => True := by
  rw [digit2_eq]
  refine RelCT.block_append (RelCT.seq (R := Both fun u => u.gpr .edi = BitVec.ofNat 32 base.toNat ∧
    u.gpr .esp = sp ∧ u.gpr .esi = BitVec.ofNat 32 j ∧
    u.gpr .eax = u.gpr .edi + BitVec.ofNat 32 (4 * e)) ?_ ?_)
  · refine relCT_both (wa_trace digitA_check) fun u ⟨W, A⟩ => ?_
    obtain ⟨_, _, _, S, _, c, _⟩ := W
    unfold digitA
    refine wp_movS A.read fun u₁ U₁ _ => wp_addS rfl fun v U₂ _ => WP.block_nil ⟨?_, ?_, ?_, ?_⟩
    · rw [U₂.other _ (by decide), U₁.other _ (by decide)]; exact edi_of_scr S.ctx.scr
    · rw [U₂.other _ (by decide), U₁.other _ (by decide)]; exact A.esp
    · rw [U₂.other _ (by decide), U₁.other _ (by decide)]; exact c j rfl
    · rw [U₂.gpr, U₁.gpr, U₂.other _ (by decide), U₁.other _ (by decide), BitVec.add_comm]
  · exact RelCT.taint (A := taint) (τr [.edi, .esp, .esi, .eax]) (fun s t ⟨⟨d₁, p₁, i₁, a₁⟩, ⟨d₂, p₂, i₂, a₂⟩⟩ =>
      agree_regs (rs := [.edi, .esp, .esi, .eax]) fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl
        · rw [d₁, d₂]
        · rw [p₁, p₂]
        · rw [i₁, i₂]
        · rw [a₁, a₂, d₁, d₂]) (digit2B_check n)

theorem wc_step2 {j : Nat} (hn : 6 ≤ n) (he0 : 0 < e) (he : e ≤ 2 * n) (hj : 0 < j) (hj32 : j < 2 ^ 32) :
    RelCT isa (Both (Wa n e base sp (some j) loopCells)) (step2 n)
      (Both fun u => Wa n e base sp (some (j - 1)) loopCells u ∧ u.zf = some (decide (j = 1))) := by
  have tr : ∀ s t : State, Both (Wc n base sp (some j) loopCells) s t →
      Both (fun u => Wc n base sp (some j) loopCells u ∧ True) s t := fun _ _ h => ⟨⟨h.1, trivial⟩, ⟨h.2, trivial⟩⟩
  have same : ∀ x ∈ loopCells, some x = some Cell.acc ∨ (x ∈ loopCells ∧ some x ≠ some Cell.acc) := by decide
  unfold step2
  refine VG.RelCT.seq (wa_mul (cs' := loopCells) hn he .acc .acc rfl rfl rfl (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) loopCells_len same) ?_
  refine VG.RelCT.seq (relCT_both wa_digit2_trace (F := fun u => Wa n e base sp (some j) loopCells u ∧
    w32 u.mem base 4 < 4) fun u ⟨W, A⟩ => ?_) ?_
  · obtain ⟨size, m, s₀, S, hsp, c, B⟩ := W
    refine WP.mono (digitC_ok S (hsp ▸ A) he0 he) fun v ⟨Sv, iv, D, K⟩ =>
      ⟨⟨wc_set Sv hsp (fun c' h => by rw [iv]; exact c c' h) B loopCells_len K (fun x _ hx => nomatch hx)
        (by decide), A.next S Sv⟩, ?_⟩
    have b₁ : val32 u.mem base (slot n 8) e * 2 / 2 ^ (32 * e) < 2 :=
      (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2 (by have := val32_lt u.mem base (slot n 8) e; omega)
    have b₂ : val32 u.mem base (exp2 n) e * 2 / 2 ^ (32 * e) < 2 :=
      (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2 (by have := val32_lt u.mem base (exp2 n) e; omega)
    rw [D]; omega
  refine VG.RelCT.seq ((relCT_arg (P := fun u => Wc n base sp (some j) loopCells u ∧ w32 u.mem base 4 < 4)
    (wc_taint (cnt := some j) (cs := loopCells) (F := Wc n base sp (some j) (.sel :: loopCells))
    (hc := select2Hint) (select2_check n) fun u W hw => ?_) fun u ⟨W, hw⟩ A => ?_).mono
    (fun _ _ h => ⟨⟨⟨h.1.1.1, h.1.2⟩, h.1.1.2⟩, ⟨⟨h.2.1.1, h.2.2⟩, h.2.1.2⟩⟩) fun _ _ h => h) ?_
  · obtain ⟨size, m, s₀, S, hsp, c, B⟩ := W
    exact WP.mono (selectC_ok (e := e) S he hw) fun v ⟨Sv, iv, V, K⟩ =>
      wc_set Sv hsp (fun c' h => by rw [iv]; exact c c' h) B loopCells_len K
        (fun x _ hx => by obtain rfl := Option.some.inj hx; rw [show Cell.off n .sel = slot n 7 from rfl, V]; exact entry_lt B _)
        (by decide)
  · obtain ⟨size, m, s₀, S, hsp, c, B⟩ := W
    exact WP.mono (selectC_ok (e := e) S he hw) fun v ⟨Sv, _⟩ => A.next S Sv
  refine VG.RelCT.seq (wa_mul (cs := .sel :: loopCells) (cs' := loopCells) hn he .acc .sel rfl rfl rfl (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) selCells_len (by decide)) ?_
  refine VG.RelCT.seq (wa_shift he0 he .u rfl (by decide) (by decide)) ?_
  refine VG.RelCT.seq (wa_shift he0 he .v rfl (by decide) (by decide)) ?_
  refine ((relCT_arg (P := Wc n base sp (some j) loopCells)
    (Q := fun u => Wc n base sp (some (j - 1)) loopCells u ∧ u.zf = some (decide (j = 1)))
    ((wc_taint (cnt := some j) (cs := loopCells) (X := fun _ => True) (hc := .block [])
    (show (VG.Taint.check taint (workspaceTaint true) _ _).isSome = true from rfl) fun u W _ => ?_).mono tr
    fun _ _ h => h) fun u _ A => ?_).mono (fun _ _ h => h)
    fun _ _ h => ⟨⟨⟨h.1.1.1, h.1.2⟩, h.1.1.2⟩, ⟨⟨h.2.1.1, h.2.2⟩, h.2.1.2⟩⟩)
  · obtain ⟨size, m, s₀, S, hsp, c, B⟩ := W
    have hc := c j rfl
    refine wp_subS rfl fun v uv _ => ?_
    refine wp_cmpS rfl fun w fw zw => WP.block_nil ?_
    have mw : w.mem = u.mem := fw.mem.trans uv.mem
    have kw : Keeps powerClob u w := (uv.keeps.mono (by decide)).trans (fw.keeps _)
    refine ⟨⟨size, m, s₀, ⟨⟨S.ctx.scr.of_keeps kw (by decide), S.ctx.size_le, mw ▸ S.ctx.modulus, S.ctx.gt_one,
      mw ▸ S.ctx.inverse⟩, S.room, S.keeps.trans kw, mw ▸ S.mem⟩, hsp, fun c' h => ?_, fun b hb => ?_⟩, ?_⟩
    · cases h; rw [fw.gpr, uv.gpr, hc, counter_sub hj32 hj]
    · rw [mw]; exact B b hb
    · rw [zw, uv.gpr, hc, counter_sub hj32 hj, counter_zero hj32 hj]
  · refine wp_subS rfl fun v uv _ => wp_cmpS rfl fun w fw _ => WP.block_nil ?_
    have kw : Keeps [.esi] u w := uv.keeps.trans (fw.keeps _)
    exact A.transfer (kw.1 _ (by decide)) kw.2.1 kw.2.2 fun k _ _ => by rw [fw.mem, uv.mem]

theorem wc_loop2 (hn : 6 ≤ n) (he0 : 0 < e) (he : e ≤ 2 * n) (j : Nat) :
    RelCT isa (fun s t => 0 < j ∧ j < 2 ^ 32 ∧ Both (Wa n e base sp (some j) loopCells) s t)
      (.loop (step2 n) .ne) (Both (Wa n e base sp (some 0) loopCells)) := by
  refine VG.RelCT.loop (M := isa)
    (I := fun j s t => 0 < j ∧ j < 2 ^ 32 ∧ Both (Wa n e base sp (some j) loopCells) s t) (fun j => ?_) j
  by_cases hj : 0 < j ∧ j < 2 ^ 32
  · refine (wc_step2 hn he0 he hj.1 hj.2).mono (fun _ _ h => h.2.2) ?_
    rintro s t ⟨⟨W₁, z₁⟩, ⟨W₂, z₂⟩⟩
    have e₁ : isa.eval .ne s = some (!decide (j = 1)) := by show s.zf.map (!·) = _; rw [z₁]; rfl
    have e₂ : isa.eval .ne t = some (!decide (j = 1)) := by show t.zf.map (!·) = _; rw [z₂]; rfl
    refine ⟨e₁.trans e₂.symm, fun h => ?_, fun h => ?_⟩
    · rw [e₁] at h
      have d : j = 1 := by simpa using h
      rw [d] at W₁ W₂
      exact ⟨W₁, W₂⟩
    · rw [e₁] at h
      have : j ≠ 1 := by simpa using h
      exact ⟨j - 1, by omega, by omega, by omega, W₁, W₂⟩
  · exact VG.RelCT.of_false fun _ _ h => hj ⟨h.1, h.2.1⟩

theorem core2_relCT {size m : Nat} (hn : 6 ≤ n) (hn48 : n ≤ 48) (he : 0 < e) (hen : e ≤ 2 * n) :
    RelCT isa (Both fun u => CoreIn2 n base sp size m u ∧ ArgE e base (contextBytes n) sp u) (core2 n)
      (fun _ _ => True) := by
  have toWc : ∀ u : State, Wk n base sp none [4] u → Wc n base sp none [.y] u := by
    rintro u ⟨size, m, s₀, S, hsp, c, B⟩
    exact ⟨size, m, s₀, S, hsp, c, fun x hx => by rw [List.mem_singleton.mp hx]; exact B 4 (by simp)⟩
  have toWk : ∀ u : State, Wa n e base sp (some 0) loopCells u → Wk n base sp (some 0) [] u := by
    rintro u ⟨⟨size, m, s₀, S, hsp, c, _⟩, _⟩
    exact ⟨size, m, s₀, S, hsp, c, fun _ h => nomatch h⟩
  have pre : RelCT isa (Both (CoreIn2 n base sp size m)) (.seq (setup2 n) (table2 n))
      (Both (Wc n base sp none loopCells)) := by
    unfold setup2
    refine VG.RelCT.seq (VG.RelCT.seq (wk_seed2 (by omega) hn48) (wk_squarings (by omega) 6)) ?_
    exact (wc_table hn hen).mono (fun _ _ h => ⟨toWc _ h.1, toWc _ h.2⟩) fun _ _ h => h
  have go : ∀ u, CoreIn2 n base sp size m u → ArgE e base (contextBytes n) sp u →
      WP isa (.seq (setup2 n) (table2 n)) u (ArgE e base (contextBytes n) sp) := by
    intro u ⟨hs, R, esp, hz, hv, hm1, hodd⟩ A
    rw [← esp] at R
    exact WP.mono (setup2T_ok (e := e) hs R hz hn hn48 hen hv hm1 hodd) fun v ⟨Sv, _⟩ => A.of_st Sv
  unfold core2
  refine RelCT.assoc (VG.RelCT.seq (R := Both (Wa n e base sp none loopCells)) (relCT_arg pre go) ?_)
  refine VG.RelCT.seq (R := Both (Wa n e base sp (some (32 * e)) loopCells)) ?_ ?_
  · refine relCT_both (RelCT.taint (A := taint) (τr [.edi, .esp]) (fun s t ⟨⟨W₁, A₁⟩, ⟨W₂, A₂⟩⟩ =>
      agree_regs (rs := [.edi, .esp]) fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact (wc_regs W₁ W₂).1
      · exact A₁.esp.trans A₂.esp.symm) start2_check) fun u ⟨W, A⟩ => ?_
    obtain ⟨size, m, s₀, S, hsp, c, B⟩ := W
    refine WP.mono (start2_ok A.read (by omega)) fun v ⟨K, M, I⟩ => ?_
    have kv : Keeps powerClob u v := K.mono (by decide)
    have Sv : St n m size base s₀ v := ⟨⟨S.ctx.scr.of_keeps kv (by decide), S.ctx.size_le, M ▸ S.ctx.modulus,
      S.ctx.gt_one, M ▸ S.ctx.inverse⟩, S.room, S.keeps.trans kv, M ▸ S.mem⟩
    exact ⟨⟨size, m, s₀, Sv, hsp, fun c' h => by cases h; exact I, fun b hb => by rw [M]; exact B b hb⟩,
      A.next S Sv⟩
  refine VG.RelCT.seq ((wc_loop2 hn he hen (32 * e)).mono (fun _ _ h => ⟨by omega, by omega, h⟩) fun _ _ h => h) ?_
  exact (wk_finish (base := base) (sp := sp) (cnt := some 0) (by omega)).mono
    (fun _ _ h => ⟨toWk _ h.1, toWk _ h.2⟩) fun _ _ h => h

/-- The power's trace, by either pass. -/
theorem core_relCT {size m : Nat} (hn : 2 ≤ n) (hn48 : n ≤ 48) (he : 1 < e) (hen : e ≤ 2 * n) :
    RelCT isa (Both fun u => CoreIn2 n base sp size m u ∧ (6 ≤ n → ArgE e base (contextBytes n) sp u))
      (core n e) (fun _ _ => True) := by
  unfold core
  split
  · rename_i h6
    exact (coreW_relCT h6 hn48 (by omega) hen).mono (fun _ _ h => ⟨⟨h.1.1, h.1.2 h6⟩, ⟨h.2.1, h.2.2 h6⟩⟩)
      fun _ _ h => h
  · exact (coreBits_relCT hn hn48 he hen).mono (fun _ _ h => ⟨h.1.1, h.2.1⟩) fun _ _ h => h

/-! ### The body's trace

Two runs from the same stack pointer and working space, each ready for the
body (`BodyIn`), leak the same trace: the saves read the argument and store
through public pointers, the core's traces agree (`core_relCT`), and it
leaves `edi` as it found it, through which the restores read. -/

/-- What the body needs of a run on entry: the working space at its first argument, the 96 bytes
of stack below `esp` apart from it, and the modulus `m` odd and above 1. -/
def BodyIn (n size m : Nat) (s : State) : Prop :=
  Entry s ((arg s 0).setWidth 64) size ∧ CallRoom (s.gpr .esp) ((arg s 0).setWidth 64) size ∧
    contextBytes n ≤ size ∧ wordsVal s.mem ((arg s 0).setWidth 64) (slot n 0) n = m ∧ 1 < m ∧ m % 2 = 1

/-- The second argument on entry, `arg2 n e`, readable, with the arguments
and the return address below 2³² and apart from the working space. -/
def ArgIn (n e size : Nat) (s : State) : Prop :=
  arg s 1 = BitVec.ofNat 32 (arg2 n e) ∧ InRegions (s.rd ++ s.wr) (argAddr s 1) 4 ∧
    (s.gpr .esp).toNat + 12 ≤ 2 ^ 32 ∧
    Region.Disjoint ⟨(s.gpr .esp).setWidth 64, 12⟩ ⟨(arg s 0).setWidth 64, size⟩

theorem body_relCT (n e size m : Nat) (hn : 2 ≤ n) (hn48 : n ≤ 48) (he : 1 < e) (hen : e ≤ 2 * n) :
    RelCT isa (fun s t => s.gpr .esp = t.gpr .esp ∧ arg s 0 = arg t 0 ∧
      readSrc s (.mem (VG.Impl.Mont.X86.at_ .esp 4)) = some (arg s 0) ∧
      readSrc t (.mem (VG.Impl.Mont.X86.at_ .esp 4)) = some (arg t 0) ∧ BodyIn n size m s ∧ BodyIn n size m t ∧
      ArgIn n e size s ∧ ArgIn n e size t)
      (body n e) (fun _ _ => True) := by
  unfold body
  have saveCT : RelCT isa (fun s t => s.gpr .esp = t.gpr .esp ∧ arg s 0 = arg t 0 ∧
      readSrc s (.mem (VG.Impl.Mont.X86.at_ .esp 4)) = some (arg s 0) ∧
      readSrc t (.mem (VG.Impl.Mont.X86.at_ .esp 4)) = some (arg t 0))
      (.block save) (VG.X86.Taint.Agree (workspaceTaint false)) := by
    unfold save
    rw [List.append_assoc]
    exact RelCT.block_append (RelCT.seq (scratchArgument_relCT 0)
      (checkedProgramChange (σ := workspaceTaint false) (hint := .block []) rfl rfl))
  have saved := (saveCT.mono (P' := fun (s t : State) => s.gpr .esp = t.gpr .esp ∧ arg s 0 = arg t 0 ∧
      readSrc s (.mem (VG.Impl.Mont.X86.at_ .esp 4)) = some (arg s 0) ∧
      readSrc t (.mem (VG.Impl.Mont.X86.at_ .esp 4)) = some (arg t 0) ∧ BodyIn n size m s ∧ BodyIn n size m t ∧
      ArgIn n e size s ∧ ArgIn n e size t)
      (fun _ _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩) fun _ _ h => h).wpDep
    (F := fun (σ u : State) => (CoreIn2 n ((arg σ 0).setWidth 64) (σ.gpr .esp) size m u ∧
      (6 ≤ n → ArgE e ((arg σ 0).setWidth 64) (contextBytes n) (σ.gpr .esp) u)) ∧
      (∀ r ∈ calleeSaved, r ≠ .edi → u.gpr r = σ.gpr r))
    fun s t ⟨_, _, _, _, B₁, B₂, I₁, I₂⟩ => by
      have go : ∀ σ, BodyIn n size m σ → ArgIn n e size σ → WP isa (.block save) σ fun u =>
          (CoreIn2 n ((arg σ 0).setWidth 64) (σ.gpr .esp) size m u ∧
            (6 ≤ n → ArgE e ((arg σ 0).setWidth 64) (contextBytes n) (σ.gpr .esp) u)) ∧
          (∀ r ∈ calleeSaved, r ≠ .edi → u.gpr r = σ.gpr r) := by
        intro σ ⟨E, R, hz, hm, hm1, hodd⟩ ⟨a1, rd, fit, apart⟩
        have hz24 : 24 ≤ size := by simp only [contextBytes, slot, stride] at hz; omega_using [hz]
        refine WP.mono (save_ok E hz24) fun u ⟨Su, _, Ou, Ku⟩ => ?_
        have hv : wordsVal u.mem ((arg σ 0).setWidth 64) (slot n 0) n =
            wordsVal σ.mem ((arg σ 0).setWidth 64) (slot n 0) n := by
          rw [wordsVal_eq_val32, wordsVal_eq_val32]
          exact Ou.val32 (by simp only [slot]; omega_using []) (by have := E.nowrap; simp only [slot, stride] at hz ⊢; omega_using [hn48])
        exact ⟨⟨⟨Su, R, Ku.1 _ (by decide), hz, hv.trans hm, hm1, hodd⟩,
          ArgE.saved E hz a1 rd fit apart Ou Ku⟩,
          fun r hr hne => Ku.1 r (by revert hr hne; cases r <;> simp [calleeSaved])⟩
      exact ⟨go s B₁ I₁, go t B₂ I₂⟩
  refine VG.RelCT.seq (R := fun u v => ∃ p : Addr × BitVec 32, Both (fun w => CoreIn2 n p.1 p.2 size m w ∧
      (6 ≤ n → ArgE e p.1 (contextBytes n) p.2 w)) u v)
    (saved.mono (fun _ _ h => h) fun u v ⟨_, σ₁, σ₂, ⟨SP, A0, _⟩, ⟨C₁, _⟩, ⟨C₂, _⟩⟩ =>
      ⟨((arg σ₁ 0).setWidth 64, σ₁.gpr .esp), C₁, by rw [A0, SP]; exact C₂⟩) ?_
  refine VG.RelCT.seq (R := VG.X86.Taint.Agree (workspaceTaint false)) ?_
    ((checkedProgramChange (σ := { regs := .ofList [], flags := false }) (hint := .block []) (by rfl) rfl).mono
      (fun _ _ h => h) (fun _ _ _ => trivial))
  refine VG.RelCT.exists_ fun p => ?_
  have go : ∀ u, CoreIn2 n p.1 p.2 size m u ∧ (6 ≤ n → ArgE e p.1 (contextBytes n) p.2 u) →
      WP isa (core n e) u fun w => w.gpr .edi = BitVec.ofNat 32 p.1.toNat := by
    intro u ⟨⟨hs, R, esp, hz, hv, hm1, hodd⟩, A⟩
    rw [← esp] at R A
    exact WP.mono (core_ok hs R hz hn hn48 he hen A hv hm1 hodd) fun w ⟨_, _, K⟩ => by
      rw [K.1 _ (by decide)]; exact edi_of_scr hs
  refine ((core_relCT (base := p.1) (sp := p.2) (size := size) (m := m) hn hn48 he hen).wp (F₁ := fun (w : State) => w.gpr .edi = BitVec.ofNat 32 p.1.toNat)
    (F₂ := fun (w : State) => w.gpr .edi = BitVec.ofNat 32 p.1.toNat) fun u v h => ⟨go u h.1, go v h.2⟩).mono
    (fun _ _ h => h) fun w₁ w₂ ⟨_, e₁, e₂⟩ => agree_regs (rs := [.edi]) fun r hr => by
      obtain rfl := List.mem_singleton.mp hr
      rw [e₁, e₂]


/-- `body_relCT`, for the product of two powers. -/
theorem body2_relCT (n e size m : Nat) (hn : 6 ≤ n) (hn48 : n ≤ 48) (he : 0 < e) (hen : e ≤ 2 * n) :
    RelCT isa (fun s t => s.gpr .esp = t.gpr .esp ∧ arg s 0 = arg t 0 ∧
      readSrc s (.mem (VG.Impl.Mont.X86.at_ .esp 4)) = some (arg s 0) ∧
      readSrc t (.mem (VG.Impl.Mont.X86.at_ .esp 4)) = some (arg t 0) ∧ BodyIn n size m s ∧ BodyIn n size m t ∧
      ArgIn n e size s ∧ ArgIn n e size t)
      (body2 n) (fun _ _ => True) := by
  unfold body2
  have saveCT : RelCT isa (fun s t => s.gpr .esp = t.gpr .esp ∧ arg s 0 = arg t 0 ∧
      readSrc s (.mem (VG.Impl.Mont.X86.at_ .esp 4)) = some (arg s 0) ∧
      readSrc t (.mem (VG.Impl.Mont.X86.at_ .esp 4)) = some (arg t 0))
      (.block save) (VG.X86.Taint.Agree (workspaceTaint false)) := by
    unfold save
    rw [List.append_assoc]
    exact RelCT.block_append (RelCT.seq (scratchArgument_relCT 0)
      (checkedProgramChange (σ := workspaceTaint false) (hint := .block []) rfl rfl))
  have saved := (saveCT.mono (P' := fun (s t : State) => s.gpr .esp = t.gpr .esp ∧ arg s 0 = arg t 0 ∧
      readSrc s (.mem (VG.Impl.Mont.X86.at_ .esp 4)) = some (arg s 0) ∧
      readSrc t (.mem (VG.Impl.Mont.X86.at_ .esp 4)) = some (arg t 0) ∧ BodyIn n size m s ∧ BodyIn n size m t ∧
      ArgIn n e size s ∧ ArgIn n e size t)
      (fun _ _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩) fun _ _ h => h).wpDep
    (F := fun (σ u : State) => (CoreIn2 n ((arg σ 0).setWidth 64) (σ.gpr .esp) size m u ∧
      ArgE e ((arg σ 0).setWidth 64) (contextBytes n) (σ.gpr .esp) u) ∧
      (∀ r ∈ calleeSaved, r ≠ .edi → u.gpr r = σ.gpr r))
    fun s t ⟨_, _, _, _, B₁, B₂, I₁, I₂⟩ => by
      have go : ∀ σ, BodyIn n size m σ → ArgIn n e size σ → WP isa (.block save) σ fun u =>
          (CoreIn2 n ((arg σ 0).setWidth 64) (σ.gpr .esp) size m u ∧
            ArgE e ((arg σ 0).setWidth 64) (contextBytes n) (σ.gpr .esp) u) ∧
          (∀ r ∈ calleeSaved, r ≠ .edi → u.gpr r = σ.gpr r) := by
        intro σ ⟨E, R, hz, hm, hm1, hodd⟩ ⟨a1, rd, fit, apart⟩
        have hz24 : 24 ≤ size := by simp only [contextBytes, slot, stride] at hz; omega_using [hz]
        refine WP.mono (save_ok E hz24) fun u ⟨Su, _, Ou, Ku⟩ => ?_
        have hv : wordsVal u.mem ((arg σ 0).setWidth 64) (slot n 0) n =
            wordsVal σ.mem ((arg σ 0).setWidth 64) (slot n 0) n := by
          rw [wordsVal_eq_val32, wordsVal_eq_val32]
          exact Ou.val32 (by simp only [slot]; omega_using []) (by have := E.nowrap; simp only [slot, stride] at hz ⊢; omega_using [hn48])
        exact ⟨⟨⟨Su, R, Ku.1 _ (by decide), hz, hv.trans hm, hm1, hodd⟩,
          ArgE.saved E hz a1 rd fit apart Ou Ku hn⟩,
          fun r hr hne => Ku.1 r (by revert hr hne; cases r <;> simp [calleeSaved])⟩
      exact ⟨go s B₁ I₁, go t B₂ I₂⟩
  refine VG.RelCT.seq (R := fun u v => ∃ p : Addr × BitVec 32, Both (fun w => CoreIn2 n p.1 p.2 size m w ∧
      ArgE e p.1 (contextBytes n) p.2 w) u v)
    (saved.mono (fun _ _ h => h) fun u v ⟨_, σ₁, σ₂, ⟨SP, A0, _⟩, ⟨C₁, _⟩, ⟨C₂, _⟩⟩ =>
      ⟨((arg σ₁ 0).setWidth 64, σ₁.gpr .esp), C₁, by rw [A0, SP]; exact C₂⟩) ?_
  refine VG.RelCT.seq (R := VG.X86.Taint.Agree (workspaceTaint false)) ?_
    ((checkedProgramChange (σ := { regs := .ofList [], flags := false }) (hint := .block []) (by rfl) rfl).mono
      (fun _ _ h => h) (fun _ _ _ => trivial))
  refine VG.RelCT.exists_ fun p => ?_
  have go : ∀ u, CoreIn2 n p.1 p.2 size m u ∧ ArgE e p.1 (contextBytes n) p.2 u →
      WP isa (core2 n) u fun w => w.gpr .edi = BitVec.ofNat 32 p.1.toNat := by
    intro u ⟨⟨hs, R, esp, hz, hv, hm1, hodd⟩, A⟩
    rw [← esp] at R A
    exact WP.mono (core2_ok hs R hz hn hn48 he hen A hv hm1 hodd) fun w ⟨_, _, K⟩ => by
      rw [K.1 _ (by decide)]; exact edi_of_scr hs
  refine ((core2_relCT (base := p.1) (sp := p.2) (size := size) (m := m) hn hn48 he hen).wp (F₁ := fun (w : State) => w.gpr .edi = BitVec.ofNat 32 p.1.toNat)
    (F₂ := fun (w : State) => w.gpr .edi = BitVec.ofNat 32 p.1.toNat) fun u v h => ⟨go u h.1, go v h.2⟩).mono
    (fun _ _ h => h) fun w₁ w₂ ⟨_, e₁, e₂⟩ => agree_regs (rs := [.edi]) fun r hr => by
      obtain rfl := List.mem_singleton.mp hr
      rw [e₁, e₂]

end

/-! ## In a stage of DSA's schedule

A stage calls its helper from a stack with `Room`, 108 bytes: `core2`'s
multiplications, called from the stage itself, use 96 of them. -/

theorem Room.callRoom {sp : BitVec 32} {base : Addr} {size : Nat} (H : Room sp base size)
    (nw : base.toNat + size ≤ 2 ^ 32) : CallRoom sp base size := by
  obtain ⟨h108, _⟩ := id H
  refine ⟨by omega, fun x h₁ h₂ => ?_⟩
  have := zone_ofs' H nw (k := 96) (by decide) h₁
  simp only [Region.Contains, ofs] at h₂ this
  omega

theorem OutsS.stackOuts {sp : BitVec 32} {base : Addr} {size : Nat} {rs : List (Nat × Nat)} {m₁ m₂ : Mem}
    (O : OutsS base sp rs m₁ m₂) (H : Room sp base size) (nw : base.toNat + size ≤ 2 ^ 32)
    (hu : VG.Impl.Dsa.Layout.usedBytes ≤ size) : StackOuts base sp rs m₁ m₂ := by
  obtain ⟨h108, _⟩ := id H
  intro x hx hs
  refine O x hx fun hz => ?_
  rcases hs with h | h
  · have := zone_ofs' H nw (k := 96) (by decide) hz
    omega
  · exact h (VG.X86.below_sub (by decide) h108 x hz)

end VG.Proof.Dsa.X86.Pow
