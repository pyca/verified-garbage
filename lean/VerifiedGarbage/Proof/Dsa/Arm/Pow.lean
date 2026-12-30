module

public import VerifiedGarbage.Proof.Mont.Arm.Dyn.Timing
public import VerifiedGarbage.Proof.Dsa.SameTrace
import VerifiedGarbage.Proof.Framework.Arm.Contract
import VerifiedGarbage.Proof.Framework.Contract
public import VerifiedGarbage.Proof.Framework.Arm.Call
import VerifiedGarbage.Proof.Framework.Arm.RelCT
import VerifiedGarbage.Proof.Mont.Arm.Dyn.Inverse
import VerifiedGarbage.Proof.Framework.KernelRfl
public import VerifiedGarbage.Proof.Mont.Arm.Dyn.Context
import VerifiedGarbage.Proof.Dsa.Arithmetic
public import VerifiedGarbage.Proof.Mont.Arm.Dyn.Ws
public import VerifiedGarbage.Proof.Mont.Words32
import VerifiedGarbage.Proof.Mont.Arm.Dyn.Add
import VerifiedGarbage.Proof.Mont.Arm.Csub
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.PlainSimp
public import VerifiedGarbage.Proof.Framework.Arm.TaintErase
public import VerifiedGarbage.Proof.Framework.RelCT
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RegionsSub
public import VerifiedGarbage.Proof.Dsa.ModPowContract
meta import VerifiedGarbage.Proof.Mont.Arm.Dyn.Timing
meta import VerifiedGarbage.Proof.Framework.Arm.TaintErase
meta import VerifiedGarbage.Proof.Framework.RelCT
meta import VerifiedGarbage.Proof.Mont.Arm.Dyn.Context
meta import VerifiedGarbage.Proof.Framework.Arm.Contract
meta import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.Dsa.ModPowContract
meta import VerifiedGarbage.Proof.Dsa.SameTrace
public import VerifiedGarbage.Impl.Dsa.Arm.Pow
import VerifiedGarbage.Proof.Mont.Read
public import VerifiedGarbage.TCB.Arm.Target
public import VerifiedGarbage.Proof.Framework.Covers
import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Impl.Dsa.Arm.Pow
meta import VerifiedGarbage.Proof.Mont.Read
meta import VerifiedGarbage.TCB.Arm.Target
meta import VerifiedGarbage.Proof.Framework.Covers
meta import VerifiedGarbage.Proof.Mont.Arm.Dyn.Ws
meta import VerifiedGarbage.Proof.Mont.Words32
meta import VerifiedGarbage.Proof.Framework.AddrArith
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.PlainSimp
import VerifiedGarbage.Proof.Bignum.Math
import VerifiedGarbage.Proof.Framework.RelCTAssoc
meta import VerifiedGarbage.Proof.Bignum.Math
meta import VerifiedGarbage.Proof.Mont.Arm.Dyn.Inverse
meta import VerifiedGarbage.Proof.Mont.Arm.Dyn.Add
meta import VerifiedGarbage.Proof.Framework.RelCTAssoc

/-! ### `Dsa.Arm.ContextBody`, which this module and modules that import it used -/

section

/-! ### `Mont.Arm.Dyn.ContextInit`, which this module and modules that import it used -/

section

/-! ### `Mont.Arm.Dyn.ExponentParts`, which this module and modules that import it used -/

section

/-!
# Runtime-modulus Montgomery arithmetic on 32-bit ARM: the exponent's windows

The facts about `m` a context gives (`Context.odd`, `Context.coprime`), the
Montgomery forms of one and of the base (`mont_one`, `mont_encode`), the
table's entry a register chooses (`pick_ok`, `scan_ok`), the exponent's four
bits at a position a register holds (`digit_ok`), an exponent shifted up by two
bits (`shiftUp2_ok`), and a number copied to the table's next entry (`copyOut_ok`).
-/

@[expose] public section

namespace VG.Proof.Mont.Arm.Dyn

open VG VG.Arm VG.Impl.Mont VG.Impl.Mont.Arm VG.Impl.Mont.Arm.Dynamic VG.Proof.Mont VG.Proof.Mont.Arm
open VG.Proof.X25519.Arm (Rest Upd Mupd Fupd wp_mov wp_str wp_ldr wp_ldrb wp_dp wp_cmp op2_imm op2_reg op2_lsr
  op2_lsl dpVal toNat_shr toNat_shl toNat_imm ofNat_beq_zero)

variable {umaal : Bool}

theorem Context.odd {n size m : Nat} {base : Addr} {s : State} (h : Context n m base size s) : m % 2 = 1 := by
  have hi := h.inverse
  have hmod : (m * w32 s.mem base invO + 1) % 2 = 0 := by omega_using [hi]
  rcases (by omega_using [] : m % 2 = 0 ∨ m % 2 = 1) with hm | hm
  · rw [Nat.add_mod, Nat.mul_mod, hm] at hmod; simp at hmod
  · exact hm

theorem Context.coprime {n size m : Nat} {base : Addr} {s : State} (h : Context n m base size s) :
    Nat.Coprime (2 ^ (64 * n)) m :=
  VG.Proof.Bignum.coprime_pow2 h.odd _

theorem radix_squared (n : Nat) : 2 ^ (128 * n) = 2 ^ (64 * n) * 2 ^ (64 * n) := by
  rw [← Nat.pow_add]; congr 1; omega_using []

theorem mont_one {v n m : Nat} (hc : Nat.Coprime (2 ^ (64 * n)) m) (hv : v < m)
    (h : v * 2 ^ (64 * n) % m = 2 ^ (128 * n) % m) : v = 2 ^ (64 * n) % m := by
  have he : v % m = 2 ^ (64 * n) % m := VG.Proof.Bignum.mont_cancel hc (by rw [h, radix_squared])
  rwa [Nat.mod_eq_of_lt hv] at he

theorem mont_encode {v a n m : Nat} (hc : Nat.Coprime (2 ^ (64 * n)) m) (hv : v < m)
    (h : v * 2 ^ (64 * n) % m = a * (2 ^ (128 * n) % m) % m) : v = a * 2 ^ (64 * n) % m := by
  rw [radix_squared] at h
  have he := VG.Proof.Dsa.mont_scale hc h
  rwa [Nat.mod_eq_of_lt hv] at he

theorem val32_parity (m : Mem) (base : Addr) (out n : Nat) : val32 m base out (n + 1) % 2 = w32 m base out % 2 := by
  rw [val32]; omega_using []

/-! ## Slots -/

theorem slot_mono {n i j : Nat} (h : i ≤ j) : slot n i ≤ slot n j := by
  simp only [slot]; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _

theorem slot_succ (n i : Nat) : slot n (i + 1) = slot n i + stride n := by
  simp only [slot, Nat.succ_mul]; omega_using []

/-- A number in a slot, after code that changed only bytes of another slot. -/
theorem slot_outside {n o i k len : Nat} {base : Addr} {m m' : Mem} (O : Outside base (slot n o) len m m')
    (hl : len ≤ stride n) (hio : i ≠ o) (hk : 4 * k ≤ stride n) (hi : i < 30) (h16 : contextBytes n < 2 ^ 16) :
    val32 m' base (slot n i) k = val32 m base (slot n i) k := by
  have sep := slot_sep (n := n) hio
  have bi := slot_bound (n := n) hi
  exact O.val32 (by omega_using [sep, hl, hk]) (by omega_using [bi, hk, h16])

/-- The memory an exponentiation changes: the temporary slot and the
accumulator, and the slots from the base's on. -/
def exponentRanges (n : Nat) : List (Nat × Nat) := [(slot n 1, 5 * stride n), (slot n 8, 20 * stride n)]

theorem exponentRanges_of {n o len : Nat} {base : Addr} {m m' : Mem} (O : Outside base (slot n o) len m m')
    (ho : 8 ≤ o) (ho' : o < 28) (hl : len ≤ stride n) : Outs base (exponentRanges n) m m' := by
  have l8 := slot_mono (n := n) ho
  have bo := slot_le (n := n) ho'
  have e28 : slot n 28 = slot n 8 + 20 * stride n := by simp only [slot]; omega_using []
  intro x hx
  have h2 := hx (slot n 8, 20 * stride n) (by simp [exponentRanges])
  simp only at h2
  exact O x (by omega_using [l8, bo, e28, hl, h2])

theorem exponentRanges_op {n o : Nat} {base : Addr} {m m' : Mem} (O : Outs base (opRanges n o) m m')
    (ho : 8 ≤ o) (ho' : o < 28) : Outs base (exponentRanges n) m m' := by
  have l8 := slot_mono (n := n) ho
  have bo := slot_le (n := n) ho'
  have e28 : slot n 28 = slot n 8 + 20 * stride n := by simp only [slot]; omega_using []
  have e2 : slot n 2 = slot n 1 + stride n := slot_succ n 1
  have st : stride n = 8 * n + 8 := rfl
  intro x hx
  have h1 := hx (slot n 1, 5 * stride n) (by simp [exponentRanges])
  have h2 := hx (slot n 8, 20 * stride n) (by simp [exponentRanges])
  simp only at h1 h2
  refine O x fun r hr => ?_
  simp only [opRanges, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl <;> simp only <;> omega_using [l8, bo, e28, e2, st, h1, h2]

/-- The modulus, one and `R²` are not among them. -/
theorem exponentRanges_slot {n i k : Nat} {base : Addr} {m m' : Mem}
    (O : Outs base (exponentRanges n) m m') (hi : i = 0 ∨ i = 6 ∨ i = 7) (hk : k ≤ 2 * n)
    (h16 : contextBytes n < 2 ^ 16) : val32 m' base (slot n i) k = val32 m base (slot n i) k := by
  apply O.val32
  · intro r hr
    simp only [exponentRanges, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hi with rfl | rfl | rfl <;> rcases hr with rfl | rfl <;> simp only [slot, stride] <;> omega_using [hk]
  · simp only [contextBytes, slot, stride] at h16
    rcases hi with rfl | rfl | rfl <;> simp only [slot, stride] <;> omega_using [hk, h16]

/-- The memory a product of two powers changes: the second base's and
exponent's slots too. -/
def exponentRanges2 (n : Nat) : List (Nat × Nat) := [(slot n 1, 5 * stride n), (slot n 8, 22 * stride n)]

theorem exponentRanges2_of {n o len : Nat} {base : Addr} {m m' : Mem} (O : Outside base (slot n o) len m m')
    (ho : 8 ≤ o) (ho' : o < 30) (hl : len ≤ stride n) : Outs base (exponentRanges2 n) m m' := by
  have l8 := slot_mono (n := n) ho
  have bo := slot_le (n := n) ho'
  have e28 : slot n 30 = slot n 8 + 22 * stride n := by simp only [slot]; omega_using []
  intro x hx
  have h2 := hx (slot n 8, 22 * stride n) (by simp [exponentRanges2])
  simp only at h2
  exact O x (by omega_using [l8, bo, e28, hl, h2])

theorem exponentRanges2_op {n o : Nat} {base : Addr} {m m' : Mem} (O : Outs base (opRanges n o) m m')
    (ho : 8 ≤ o) (ho' : o < 30) : Outs base (exponentRanges2 n) m m' := by
  have l8 := slot_mono (n := n) ho
  have bo := slot_le (n := n) ho'
  have e28 : slot n 30 = slot n 8 + 22 * stride n := by simp only [slot]; omega_using []
  have e2 : slot n 2 = slot n 1 + stride n := slot_succ n 1
  have st : stride n = 8 * n + 8 := rfl
  intro x hx
  have h1 := hx (slot n 1, 5 * stride n) (by simp [exponentRanges2])
  have h2 := hx (slot n 8, 22 * stride n) (by simp [exponentRanges2])
  simp only at h1 h2
  refine O x fun r hr => ?_
  simp only [opRanges, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl <;> simp only <;> omega_using [l8, bo, e28, e2, st, h1, h2]

theorem exponentRanges2_wider {n : Nat} {base : Addr} {m m' : Mem} (O : Outs base (exponentRanges n) m m') :
    Outs base (exponentRanges2 n) m m' := by
  intro x hx
  have h1 := hx (slot n 1, 5 * stride n) (by simp [exponentRanges2])
  have h2 := hx (slot n 8, 22 * stride n) (by simp [exponentRanges2])
  simp only at h1 h2
  refine O x fun r hr => ?_
  simp only [exponentRanges, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl <;> simp only <;> omega_using [h1, h2]

/-- The modulus, one and `R²` are not among them either. -/
theorem exponentRanges2_slot {n i k : Nat} {base : Addr} {m m' : Mem}
    (O : Outs base (exponentRanges2 n) m m') (hi : i = 0 ∨ i = 6 ∨ i = 7) (hk : k ≤ 2 * n)
    (h16 : contextBytes n < 2 ^ 16) : val32 m' base (slot n i) k = val32 m base (slot n i) k := by
  apply O.val32
  · intro r hr
    simp only [exponentRanges2, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hi with rfl | rfl | rfl <;> rcases hr with rfl | rfl <;> simp only [slot, stride] <;> omega_using [hk]
  · simp only [contextBytes, slot, stride] at h16
    rcases hi with rfl | rfl | rfl <;> simp only [slot, stride] <;> omega_using [hk, h16]

/-! ## The table's entry a register chooses -/

theorem maskEq_val : ∀ v < 16, ∀ j < 16,
    (0 : BitVec 32) - (((BitVec.ofNat 32 v ^^^ BitVec.ofNat 32 j) - 1) >>> 31) =
      if v = j then BitVec.allOnes 32 else 0 := by decide

/-- `r3` all ones if `r2 = r0`, else zero. -/
theorem maskEq_ok {s : State} {v j : Nat} {is : List Instr} {Q : State → Prop} (hv : v < 16) (hj : j < 16)
    (h2 : s.gpr .r2 = BitVec.ofNat 32 v) (h0 : s.gpr .r0 = BitVec.ofNat 32 j)
    (k : ∀ t, t.gpr .r3 = (if v = j then BitVec.allOnes 32 else 0) → Rest [.r3, .r4] s t → t.mem = s.mem →
      WP isa (.block is) t Q) :
    WP isa (.block (maskEq ++ is)) s Q := by
  unfold maskEq
  simp only [List.cons_append, List.nil_append]
  refine wp_dp (op2_reg _ _) fun s₁ u₁ =>
    wp_dp (op2_imm (by decide)) fun s₂ u₂ => wp_mov (op2_lsr (by decide)) fun s₃ u₃ =>
    wp_mov (op2_imm (by decide)) fun s₄ u₄ => wp_dp (op2_reg _ _) fun t u₅ => k t ?_ ?_ ?_
  · simp only [u₅.get, u₄.get, u₃.get, u₂.get, u₁.get, reduceCtorEq, ↓reduceIte, dpVal, h2, h0]
    exact maskEq_val v hv j hj
  · exact ((((u₁.rest (by decide)).trans (u₂.rest (by decide))).trans (u₃.rest (by decide))).trans
      (u₄.rest (by decide))).trans (u₅.rest (by decide))
  · rw [u₅.mem, u₄.mem, u₃.mem, u₂.mem, u₁.mem]

theorem choose_val (b : Bool) (x y : BitVec 32) :
    y ^^^ ((x ^^^ y) &&& (if b then BitVec.allOnes 32 else 0)) = if b then x else y := by
  cases b
  · simp
  · simp only [↓reduceIte, BitVec.and_allOnes]
    rw [BitVec.xor_comm x y, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

/-- The registers a scan changes. -/
abbrev scanRegs : List Reg := [.r0, .r3, .r4, .r5, .r7, .r8, .r9, .r10]

/-- `[slot 10]` becomes the table's entry `j` if `r2 = j`, and `r10` and `r0` move to the next. -/
theorem pick_ok {n size v j : Nat} {base : Addr} {s : State} (hs : Ws s base size) (hn : 0 < n)
    (hz : contextBytes n ≤ size) (h16 : contextBytes n < 2 ^ 16) (hv : v < 16) (hj : j < 16)
    (h2 : s.gpr .r2 = BitVec.ofNat 32 v) (h0 : s.gpr .r0 = BitVec.ofNat 32 j)
    (h10 : s.gpr .r10 = s.gpr .r12 + BitVec.ofNat 32 (slot n (12 + j))) :
    WP isa (pick n) s fun t => Ws t base size ∧
      val32 t.mem base (slot n 10) (2 * n) =
        (if v = j then val32 s.mem base (slot n (12 + j)) (2 * n) else val32 s.mem base (slot n 10) (2 * n)) ∧
      Outside base (slot n 10) (8 * n) s.mem t.mem ∧ Rest scanRegs s t ∧
      t.gpr .r0 = BitVec.ofNat 32 (j + 1) ∧
      t.gpr .r10 = s.gpr .r12 + BitVec.ofNat 32 (slot n (12 + (j + 1))) ∧ t.z = decide (j + 1 = 16) := by
  have b10 := slot_bound (n := n) (i := 10) (by decide)
  have bj := slot_bound (n := n) (i := 12 + j) (by omega_using [hj])
  have lj := slot_le (n := n) (i := 10) (j := 12 + j) (by omega_using [])
  have hnw := hs.nowrap
  simp only [stride] at b10 bj lj
  unfold pick prodS
  refine WP.seq (maskEq_ok hv hj h2 h0 fun s₁ r3 R₁ m₁ =>
    wp_ptr (d := .r8) (by decide) (by omega_using [h16, b10]) fun s₂ u₂ => ?_)
  rw [← List.append_nil (ptr .r9 _)]
  refine wp_ptr (d := .r9) (by decide) (by omega_using [h16, b10]) fun t u₃ => WP.block_nil ?_
  obtain R : Rest scanRegs s t := ((R₁.mono (by decide)).trans (u₂.rest (by decide))).trans (u₃.rest (by decide))
  obtain wt : Ws t base size := hs.of_rest R (by decide)
  obtain mt : t.mem = s.mem := by rw [u₃.mem, u₂.mem, m₁]
  obtain e12 : s₁.gpr .r12 = s.gpr .r12 := R₁.gpr _ (by decide)
  obtain p8 : t.gpr .r8 = s.gpr .r12 + BitVec.ofNat 32 (slot n 10) := by
    simp only [u₃.get, u₂.get, reduceCtorEq, ↓reduceIte, e12]
  obtain p9 : t.gpr .r9 = s.gpr .r12 + BitVec.ofNat 32 (slot n 10 + 8 * n) := by
    simp only [u₃.get, u₂.get, reduceCtorEq, ↓reduceIte, e12]
  obtain p10 : t.gpr .r10 = s.gpr .r12 + BitVec.ofNat 32 (slot n (12 + j)) := by
    rw [u₃.other _ (by decide), u₂.other _ (by decide), R₁.gpr _ (by decide)]; exact h10
  obtain p3 : t.gpr .r3 = if decide (v = j) then BitVec.allOnes 32 else 0 := by
    rw [u₃.other _ (by decide), u₂.other _ (by decide), r3]; simp only [decide_eq_true_eq]
  obtain p0 : t.gpr .r0 = BitVec.ofNat 32 j := by
    rw [u₃.other _ (by decide), u₂.other _ (by decide), R₁.gpr _ (by decide)]; exact h0
  clear u₂ u₃
  refine WP.seq (ptrLoop_ok (A := s.gpr .r12 + BitVec.ofNat 32 (slot n 10)) (step := 4) (k := 2 * n)
    (fun i u => Ws u base size ∧ Rest scanRegs s u ∧
      u.gpr .r10 = s.gpr .r12 + BitVec.ofNat 32 (slot n (12 + j)) + BitVec.ofNat 32 (4 * i) ∧
      u.gpr .r3 = (if decide (v = j) then BitVec.allOnes 32 else 0) ∧ u.gpr .r0 = BitVec.ofNat 32 j ∧
      (∀ l < i, w32 u.mem base (slot n 10 + 4 * l) = if decide (v = j) then w32 s.mem base (slot n (12 + j) + 4 * l)
        else w32 s.mem base (slot n 10 + 4 * l)) ∧
      Outside base (slot n 10) (4 * i) s.mem u.mem)
    (by decide) (by omega_using [hn]) (by omega_using [h16, b10])
    (fun i u u' ⟨a, c, d, e, e', f, g⟩ F => ⟨a.of_fupd F, c.trans (F.rest _),
      by rw [F.gpr]; exact d, by rw [F.gpr]; exact e, by rw [F.gpr]; exact e', by rw [F.mem]; exact f,
      by rw [F.mem]; exact g⟩)
    ⟨wt, R, by rw [p10]; exact (BitVec.add_zero _).symm, p3, p0, fun i hi => absurd hi (Nat.not_lt_zero _),
      by rw [mt]; exact Outside.refl _ _ _ _⟩
    p8 (by rw [p9, Offset.add_add, show 4 * (2 * n) = 8 * n by omega_using []]) ?_
    fun u ⟨a, c, d, _, e', f, g⟩ _ => ?_)
  · intro i hi u ⟨wu, Ru, p10u, p3u, p0u, Vu, Ou⟩ pu p9u
    obtain e12u : u.gpr .r12 = s.gpr .r12 := Ru.gpr _ (by decide)
    obtain xt : w32 u.mem base (slot n (12 + j) + 4 * i + 0) = w32 s.mem base (slot n (12 + j) + 4 * i) :=
      Ou.w32 (by omega_using [lj, hi]) (by omega_using [h16, bj, hi])
    obtain xs : w32 u.mem base (slot n 10 + 4 * i + 0) = w32 s.mem base (slot n 10 + 4 * i) :=
      Ou.w32 (by omega_using [hi]) (by omega_using [h16, b10, hi])
    refine wp_ldr (by decide) (wu.ea (K := slot n (12 + j) + 4 * i) (at_ptr p10u e12u) (by omega_using [hz, bj, hi]))
      (wu.read (d := slot n (12 + j) + 4 * i + 0) (n := 4) (by omega_using [hz, bj, hi])) fun u₁ v₁ => ?_
    obtain w₁ := wu.of_upd v₁ (by decide)
    refine wp_ldr (by decide) (w₁.ea (K := slot n 10 + 4 * i) (at_ptr (by rw [v₁.other .r8 (by decide)]; exact pu)
      (by rw [v₁.other .r12 (by decide)]; exact e12u)) (by omega_using [hz, b10, hi]))
      (w₁.read (d := slot n 10 + 4 * i + 0) (n := 4) (by omega_using [hz, b10, hi])) fun u₂ v₂ =>
      wp_dp (op2_reg _ _) fun u₃ v₃ => wp_dp (op2_reg _ _) fun u₄ v₄ => wp_dp (op2_reg _ _) fun u₅ v₅ => ?_
    obtain w₅ : Ws u₅ base size :=
      (((w₁.of_upd v₂ (by decide)).of_upd v₃ (by decide)).of_upd v₄ (by decide)).of_upd v₅ (by decide)
    obtain m5 : u₅.mem = u.mem := by rw [v₅.mem, v₄.mem, v₃.mem, v₂.mem, v₁.mem]
    refine wp_str (by decide) (w₅.ea (K := slot n 10 + 4 * i)
      (at_ptr (by simp only [v₅.get, v₄.get, v₃.get, v₂.get, v₁.get, reduceCtorEq, ↓reduceIte]; exact pu)
        (by simp only [v₅.get, v₄.get, v₃.get, v₂.get, v₁.get, reduceCtorEq, ↓reduceIte]; exact e12u))
      (by omega_using [hz, b10, hi])) (w₅.write (d := slot n 10 + 4 * i + 0) (n := 4) (by omega_using [hz, b10, hi]))
      fun u₆ m₆ => wp_bump (by decide) fun u₇ v₇ => wp_bump (by decide) fun u₈ v₈ => WP.block_nil ?_
    obtain m8 : u₈.mem = u.mem.writeW (off base (slot n 10 + 4 * i)) (u₅.gpr .r7) := by
      rw [v₈.mem, v₇.mem, m₆.mem, m5, Nat.add_zero]
    obtain val : u₅.gpr .r7 = if decide (v = j) then u.mem.readW (off base (slot n (12 + j) + 4 * i + 0)) 32
        else u.mem.readW (off base (slot n 10 + 4 * i + 0)) 32 := by
      simp only [v₅.get, v₄.get, v₃.get, v₂.get, v₁.get, reduceCtorEq, ↓reduceIte, dpVal, p3u]
      rw [v₁.mem, choose_val]
    refine ⟨⟨((w₅.of_mupd m₆).of_upd v₇ (by decide)).of_upd v₈ (by decide), ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · exact Ru.trans ((((((v₁.rest (by decide)).trans (v₂.rest (by decide))).trans (v₃.rest (by decide))).trans
        (v₄.rest (by decide))).trans (v₅.rest (by decide))).trans ((m₆.rest _).trans
        ((v₇.rest (by decide)).trans (v₈.rest (by decide)))))
    · simp only [v₈.get, v₇.get, m₆.gpr, v₅.get, v₄.get, v₃.get, v₂.get, v₁.get, reduceCtorEq, ↓reduceIte]
      exact ptr_step p10u
    · simp only [v₈.get, v₇.get, m₆.gpr, v₅.get, v₄.get, v₃.get, v₂.get, v₁.get, reduceCtorEq, ↓reduceIte]; exact p3u
    · simp only [v₈.get, v₇.get, m₆.gpr, v₅.get, v₄.get, v₃.get, v₂.get, v₁.get, reduceCtorEq, ↓reduceIte]; exact p0u
    · intro l hl
      rw [m8]
      rcases Nat.lt_or_ge l i with h | h
      · rw [w32_write_lt (by omega_using [hz, b10, hnw, hi]) (by omega_using [h]), Vu l h]
      · rw [show l = i by omega_using [hl, h], w32_write_self, val]
        by_cases e : v = j
        · simp only [e, decide_true, ↓reduceIte] at xt ⊢; exact xt
        · simp only [e, decide_false, Bool.false_eq_true, ↓reduceIte] at xs ⊢; exact xs
    · rw [m8]
      exact (Ou.mono (Nat.le_refl _) (by omega_using [])).trans
        ((writeW32_outside _ _ _ (by omega_using [h16, b10, hi])).mono (by omega_using []) (by omega_using []))
    · simp only [v₈.get, v₇.get, m₆.gpr, v₅.get, v₄.get, v₃.get, v₂.get, v₁.get, reduceCtorEq, ↓reduceIte]
      exact ptr_step pu
    · simp only [v₈.get, v₇.get, m₆.gpr, v₅.get, v₄.get, v₃.get, v₂.get, v₁.get, reduceCtorEq, ↓reduceIte]; exact p9u
  · refine wp_bump (by decide) fun u₁ v₁ => wp_bump (by decide) fun u₂ v₂ => wp_cmp (op2_imm (by decide))
      fun t f' z => WP.block_nil ⟨(((a.of_upd v₁ (by decide)).of_upd v₂ (by decide)).of_fupd f'), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [f'.mem, v₂.mem, v₁.mem]
      by_cases e : v = j
      · rw [ite_eq_left e]
        exact val32_move fun i hi => by simp only [f i hi, decide_eq_true e, ↓reduceIte]
      · rw [ite_eq_right e]
        exact val32_congr fun i hi => by simp only [f i hi, decide_eq_false e, Bool.false_eq_true, ↓reduceIte]
    · rw [f'.mem, v₂.mem, v₁.mem, show 8 * n = 4 * (2 * n) by omega_using []]; exact g
    · exact c.trans (((v₁.rest (by decide)).trans (v₂.rest (by decide))).trans (f'.rest _))
    · rw [f'.gpr, v₂.gpr, v₁.other _ (by decide), e', ← BitVec.ofNat_add]
    · rw [f'.gpr, v₂.other _ (by decide), v₁.gpr, d, Offset.add_add, Offset.add_add]
      refine congrArg (fun k => s.gpr .r12 + BitVec.ofNat 32 k) ?_
      rw [show 12 + (j + 1) = 12 + j + 1 from rfl, slot_succ]; simp only [stride]; omega_using []
    · rw [z, v₂.gpr, v₁.other _ (by decide), e', ← BitVec.ofNat_add]
      exact cmp_ofNat (by omega_using [hj]) (by decide)

/-- `[slot 10]` becomes the table's entry `r2`. -/
theorem scan_ok {n size v : Nat} {base : Addr} {s : State} (T : Nat → Nat) (hs : Ws s base size) (hn : 0 < n)
    (hz : contextBytes n ≤ size) (h16 : contextBytes n < 2 ^ 16) (hv : v < 16)
    (h2 : s.gpr .r2 = BitVec.ofNat 32 v)
    (htab : ∀ i < 16, val32 s.mem base (slot n (12 + i)) (2 * n) = T i) :
    WP isa (scan n) s fun t => Ws t base size ∧ val32 t.mem base (slot n 10) (2 * n) = T v ∧
      Outside base (slot n 10) (8 * n) s.mem t.mem ∧ Rest scanRegs s t := by
  have b12 := slot_bound (n := n) (i := 12) (by decide)
  unfold scan
  refine WP.seq (wp_ptr (d := .r10) (by decide) (by simp only [tabS, Nat.add_zero]; simp only [stride] at b12; omega_using [b12, h16])
    fun s₁ u₁ => wp_mov (op2_imm (by decide)) fun s₂ u₂ => WP.block_nil ?_)
  refine WP.loop (M := isa) (fun r u => ∃ j, r = 16 - j ∧ j < 16 ∧ Ws u base size ∧
      u.gpr .r0 = BitVec.ofNat 32 j ∧ u.gpr .r10 = u.gpr .r12 + BitVec.ofNat 32 (slot n (12 + j)) ∧
      (v < j → val32 u.mem base (slot n 10) (2 * n) = T v) ∧
      Outside base (slot n 10) (8 * n) s.mem u.mem ∧ Rest scanRegs s u) ?_ 16 s₂
    ⟨0, rfl, by decide, (hs.of_upd u₁ (by decide)).of_upd u₂ (by decide), u₂.gpr, ?_,
      fun h => absurd h (Nat.not_lt_zero _), by rw [u₂.mem, u₁.mem]; exact Outside.refl _ _ _ _,
      (u₁.rest (by decide)).trans (u₂.rest (by decide))⟩
  · rintro r u ⟨j, rfl, hj, wu, r0, r10, V, O, R⟩
    refine WP.mono (pick_ok wu hn hz h16 hv hj (by rw [R.gpr _ (by decide)]; exact h2) r0 r10)
      fun t ⟨wt, V', O', R', r0', r10', z⟩ => ?_
    have V₁ : v < j + 1 → val32 t.mem base (slot n 10) (2 * n) = T v := fun hlt => by
      rw [V']
      by_cases e : v = j
      · rw [ite_eq_left e, e, ← htab j hj]
        exact slot_outside O (by simp only [stride]; omega_using []) (by omega_using [])
          (by simp only [stride]; omega_using []) (by omega_using [hj]) h16
      · rw [ite_eq_right e]; exact V (by omega_using [hlt, e])
    by_cases hd : j + 1 = 16
    · exact .inl ⟨by rw [VG.Proof.X25519.Arm.eval_ne, z, decide_eq_true hd]; rfl, wt,
        V₁ (by omega_using [hd, hv]), O.trans O', R.trans R'⟩
    · exact .inr ⟨by rw [VG.Proof.X25519.Arm.eval_ne, z, decide_eq_false hd]; rfl, 16 - (j + 1),
        by omega_using [hj], j + 1, rfl, by omega_using [hj, hd], wt, r0',
        by rw [r10', R'.gpr _ (by decide)], V₁, O.trans O', R.trans R'⟩
  · rw [u₂.other _ (by decide), u₂.other _ (by decide), u₁.gpr, u₁.other _ (by decide)]; rfl

/-! ## Four bits of the exponent -/

theorem read_eq_val32 (m : Mem) (base : Addr) : ∀ (k d : Nat),
    (m.read (off base d) (4 * k)).toNat = val32 m base d k
  | 0, d => by simp [Mem.read, val32]
  | k + 1, d => by
    rw [show 4 * (k + 1) = 4 * k + 4 from rfl, read_toNat_add, val32, ← read_eq_val32 m base k (d + 4),
      Offset.add_add]
    congr 1

/-- A byte of a number of `k` words. -/
theorem val32_byte (m : Mem) (base : Addr) (d : Nat) {k i : Nat} (hi : i < 4 * k) :
    (m (off base (d + i))).toNat = val32 m base d k / 2 ^ (8 * i) % 2 ^ 8 := by
  rw [← read_eq_val32, off, off, BitVec.ofNat_add, ← BitVec.add_assoc, ← Mem.extractLsb'_read m (off base d) hi, BitVec.extractLsb'_toNat,
    Nat.shiftRight_eq_div_pow]

/-- `r2` is the exponent's digit `j` in base 16, for `lr = 4 j`. -/
theorem digit_ok {n size e j : Nat} {base : Addr} {s : State} (hs : Ws s base size) (hen : e ≤ 2 * n)
    (hz : contextBytes n ≤ size) (h16 : contextBytes n < 2 ^ 16) (hj : j < 8 * e)
    (hc : s.gpr .lr = BitVec.ofNat 32 (4 * j)) :
    WP isa (digit n) s fun t => t.gpr .r2 = BitVec.ofNat 32 (val32 s.mem base (slot n 11) e / 16 ^ j % 16) ∧
      t.mem = s.mem ∧ Rest [.r1, .r2, .r4] s t := by
  have b11 := slot_bound (n := n) (i := 11) (by decide)
  simp only [stride] at b11
  have cl : (s.gpr .lr).toNat = 4 * j := by rw [hc, toNat_imm (by omega_using [hj, hen, h16, b11])]
  unfold digit expS
  refine WP.seq (wp_ptr (d := .r1) (by decide) (by omega_using [b11, h16]) fun s₁ u₁ =>
    wp_mov (op2_lsr (by decide)) fun s₂ u₂ => wp_dp (op2_reg _ _) fun s₃ u₃ => ?_)
  have w₃ := ((hs.of_upd u₁ (by decide)).of_upd u₂ (by decide)).of_upd u₃ (by decide)
  have r1 : s₃.gpr .r1 = s₃.gpr .r12 + BitVec.ofNat 32 (slot n 11 + j / 2) := by
    have h : s.gpr .lr >>> 3 = BitVec.ofNat 32 (j / 2) := BitVec.eq_of_toNat_eq (by
      rw [toNat_shr, cl, toNat_imm (by omega_using [hj, hen, h16, b11])]; omega_using [])
    simp only [u₃.get, u₂.get, u₁.get, reduceCtorEq, ↓reduceIte, dpVal, h, Offset.add_add]
  refine wp_ldrb (by decide) (w₃.ea r1 (by omega_using [hj, hen, hz, b11]))
    (w₃.read (by omega_using [hj, hen, hz, b11])) fun s₄ u₄ => wp_dp (op2_imm (by decide)) fun s₅ u₅ =>
    wp_cmp (op2_imm (by decide)) fun s₆ f z => WP.block_nil ?_
  have m3 : s₃.mem = s.mem := by rw [u₃.mem, u₂.mem, u₁.mem]
  have B : (s₆.gpr .r2).toNat = val32 s.mem base (slot n 11) e / 2 ^ (8 * (j / 2)) % 2 ^ 8 := by
    rw [f.gpr, u₅.other _ (by decide), u₄.gpr, m3, Nat.add_zero, BitVec.toNat_setWidth, val32_byte (k := e) _ _ _ (by omega_using [hj]),
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide))]
  have Z : s₆.z = decide (j % 2 = 0) := by
    have e4 : s₅.gpr .r4 = BitVec.ofNat 32 (4 * (j % 2)) := by
      rw [u₅.gpr, u₄.other _ (by decide), u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide), dpVal, hc]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and, toNat_imm (by omega_using [hj, hen, h16, b11]), toNat_imm (by omega_using []),
        show (4 : BitVec 32).toNat = 2 ^ 2 from rfl, show 4 * j = j <<< 2 by rw [Nat.shiftLeft_eq]; omega_using [],
        show (2 : Nat) ^ 2 = 1 <<< 2 from rfl, ← Nat.shiftLeft_and_distrib, Nat.and_one_is_mod, Nat.shiftLeft_eq]
      omega_using []
    rw [z, e4, show ∀ x : BitVec 32, x - 0 = x from BitVec.sub_zero, ofNat_beq_zero (by omega_using [])]
    simp only [decide_eq_decide]; omega_using []
  have R : Rest [.r1, .r2, .r4] s s₆ := (((((u₁.rest (by decide)).trans (u₂.rest (by decide))).trans
    (u₃.rest (by decide))).trans (u₄.rest (by decide))).trans (u₅.rest (by decide))).trans (f.rest _)
  have M : s₆.mem = s.mem := by rw [f.mem, u₅.mem, u₄.mem, m3]
  -- The digit from the byte.
  have last : ∀ {t : State} {y : Nat}, (t.gpr .r2).toNat = y → y % 16 = val32 s.mem base (slot n 11) e / 16 ^ j % 16 →
      t.mem = s.mem → Rest [.r1, .r2, .r4] s t →
      WP isa (.block [.dp .and .r2 .r2 (.imm 15)]) t fun t =>
        t.gpr .r2 = BitVec.ofNat 32 (val32 s.mem base (slot n 11) e / 16 ^ j % 16) ∧
        t.mem = s.mem ∧ Rest [.r1, .r2, .r4] s t := fun {t y} hy e' m r => by
    refine wp_dp (op2_imm (by decide)) fun u v => WP.block_nil ⟨?_, by rw [v.mem, m], r.trans (v.rest (by decide))⟩
    rw [v.gpr, dpVal]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, hy, show (15 : BitVec 32).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      toNat_imm (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide))]
    exact e'
  have p16 : (16 : Nat) ^ j = 2 ^ (4 * j) := by rw [show (16 : Nat) = 2 ^ 4 from rfl, ← Nat.pow_mul]
  rcases Nat.mod_two_eq_zero_or_one j with h | h
  · refine WP.seq (WP.ite false (by rw [VG.Proof.X25519.Arm.eval_ne, Z, decide_eq_true h]; rfl)
      (fun e => Bool.noConfusion e) (fun _ => WP.block_nil (last B ?_ M R)))
    rw [p16, show 8 * (j / 2) = 4 * j by omega_using [h]]; omega_using []
  · refine WP.seq (WP.ite true (by rw [VG.Proof.X25519.Arm.eval_ne, Z, decide_eq_false (by omega_using [h])]; rfl)
      (fun _ => wp_mov (op2_lsr (by decide)) fun s₇ u₇ => WP.block_nil
        (last (by rw [u₇.gpr, toNat_shr, B]) ?_ (by rw [u₇.mem, M]) (R.trans (u₇.rest (by decide)))))
      (fun e => Bool.noConfusion e))
    rw [p16, show 4 * j = 8 * (j / 2) + 4 by omega_using [h], Nat.pow_add, ← Nat.div_div_eq_div_mul]
    omega_using []

/-! ## An exponent shifted up two bits -/

theorem carry_word2 (c x : BitVec 32) (hc : c.toNat < 4) :
    (c ||| x <<< 2).toNat = x.toNat % 2 ^ 30 * 2 ^ 2 + c.toNat := by
  rw [BitVec.toNat_or, toNat_shl]
  have e : x.toNat * 2 ^ 2 % 2 ^ 32 = (x.toNat % 2 ^ 30) <<< 2 := by rw [Nat.shiftLeft_eq]; omega_using []
  rw [e, Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt (by omega_using [hc] : c.toNat < 2 ^ 2), Nat.shiftLeft_eq]

/-- The `k` words at `[r1 + 4j]` (`r1 = r12 + E`) shifted up two bits: the
bits in `r2` come in, and those that go out are left there. -/
theorem shiftUp2_ok {E size : Nat} {base : Addr} :
    ∀ (k j : Nat) (s : State), Ws s base size → s.gpr .r1 = s.gpr .r12 + BitVec.ofNat 32 E →
    E + 4 * (j + k) ≤ size → 4 * (j + k) ≤ 4096 → (s.gpr .r2).toNat < 4 →
    WP isa (.block (shiftUp2 k j)) s fun t => Ws t base size ∧
      Outside base (E + 4 * j) (4 * k) s.mem t.mem ∧ (t.gpr .r2).toNat < 4 ∧
      val32 t.mem base (E + 4 * j) k + 2 ^ (32 * k) * (t.gpr .r2).toNat =
        4 * val32 s.mem base (E + 4 * j) k + (s.gpr .r2).toNat ∧ Rest [.r2, .r4, .r5] s t
  | 0, j, s, hs, _, _, _, h2 =>
    WP.block_nil ⟨hs, Outside.refl _ _ _ _, h2, by
      simp only [val32, Nat.mul_zero, Nat.pow_zero, Nat.one_mul, Nat.zero_add], Rest.refl _ _⟩
  | k + 1, j, s, hs, h1, hk, h4, h2 => by
    have hnw := hs.nowrap
    rw [shiftUp2]
    simp only [List.cons_append, List.nil_append]
    refine wp_ldr (by omega_arith) (hs.ea h1 (by omega_arith)) (hs.read (by omega_arith)) fun s₁ u₁ =>
      wp_dp (op2_lsl (by decide)) fun s₂ u₂ => wp_mov (op2_lsr (by decide)) fun s₃ u₃ => ?_
    have w₃ := ((hs.of_upd u₁ (by decide)).of_upd u₂ (by decide)).of_upd u₃ (by decide)
    have e3 : s₃.gpr .r1 = s₃.gpr .r12 + BitVec.ofNat 32 E := by
      simp only [u₃.get, u₂.get, u₁.get, reduceCtorEq, ↓reduceIte]; exact h1
    refine wp_str (by omega_arith) (w₃.ea e3 (by omega_arith)) (w₃.write (by omega_arith)) fun s₄ m₄ => ?_
    have w₄ := w₃.of_mupd m₄
    have wlt : w32 s.mem base (E + 4 * j) < 2 ^ 32 := (s.mem.readW (off base (E + 4 * j)) 32).isLt
    have r5 : (s₃.gpr .r5).toNat = w32 s.mem base (E + 4 * j) % 2 ^ 30 * 2 ^ 2 + (s.gpr .r2).toNat := by
      simp only [u₃.get, u₂.get, reduceCtorEq, ↓reduceIte, dpVal]
      rw [u₁.other .r2 (by decide), u₁.gpr, carry_word2 _ _ h2]
    have r2 : (s₄.gpr .r2).toNat = w32 s.mem base (E + 4 * j) / 2 ^ 30 := by
      rw [m₄.gpr, u₃.gpr, toNat_shr, u₂.other .r4 (by decide), u₁.gpr]
    have m4 : s₄.mem = s.mem.writeW (off base (E + 4 * j)) (s₃.gpr .r5) := by
      rw [m₄.mem, u₃.mem, u₂.mem, u₁.mem]
    refine WP.mono (shiftUp2_ok (E := E) k (j + 1) s₄ w₄ (by rw [m₄.gpr]; exact e3) (by omega_arith) (by omega_arith)
      (by rw [r2]; omega_using [wlt])) fun t ⟨wt, O, c2, V, R⟩ => ⟨wt, ?_, c2, ?_, ?_⟩
    · rw [m4] at O
      exact ((writeW32_outside _ _ _ (by omega_arith)).mono (by omega_arith) (by omega_arith)).trans
        (O.mono (by omega_arith) (by omega_arith))
    · rw [m4, show E + 4 * (j + 1) = E + 4 * j + 4 by omega_arith] at O V
      have head : w32 t.mem base (E + 4 * j) = (s₃.gpr .r5).toNat := by
        rw [O.w32 (by omega_arith) (by omega_arith), w32_write_self]
      have tail : val32 (s.mem.writeW (off base (E + 4 * j)) (s₃.gpr .r5)) base (E + 4 * j + 4) k =
          val32 s.mem base (E + 4 * j + 4) k :=
        (writeW32_outside s.mem base (d := E + 4 * j) (s₃.gpr .r5) (by omega_arith)).val32 (by omega_arith) (by omega_arith)
      rw [tail, r2] at V
      rw [val32, val32, head, r5, pow32_succ, Nat.mul_assoc]
      omega_using [V, wlt]
    · exact (((u₁.rest (by decide)).trans (u₂.rest (by decide))).trans (u₃.rest (by decide))).trans
        ((m₄.rest _).trans R)

/-- `r2` is the top two bits of the exponent at `[E]`, which is shifted up by them. -/
theorem windowTwo_ok {E size expWords : Nat} {base : Addr} {s : State} (hs : Ws s base size)
    (he : E + 4 * expWords ≤ size) (h16 : E < 2 ^ 16) (hew : expWords ≤ 1024) :
    WP isa (.block (windowTwo E expWords)) s fun t => Ws t base size ∧
      Outside base (E) (4 * expWords) s.mem t.mem ∧ (t.gpr .r2).toNat < 4 ∧
      val32 t.mem base (E) expWords + 2 ^ (32 * expWords) * (t.gpr .r2).toNat =
        4 * val32 s.mem base (E) expWords ∧ Rest [.r1, .r2, .r4, .r5] s t := by
  unfold windowTwo
  refine wp_ptr (d := .r1) (by decide) h16 fun s₁ u₁ => wp_mov (op2_imm (by decide)) fun s₂ u₂ => ?_
  have w₂ := (hs.of_upd u₁ (by decide)).of_upd u₂ (by decide)
  have z2 : (s₂.gpr .r2).toNat = 0 := by rw [u₂.gpr]; rfl
  refine WP.mono (shiftUp2_ok (E := E) expWords 0 s₂ w₂
    (by rw [u₂.other .r1 (by decide), u₂.other .r12 (by decide), u₁.gpr, u₁.other .r12 (by decide)])
    (by omega_using [he]) (by omega_using [hew]) (by omega_using [z2])) fun t ⟨wt, O, c, V, R⟩ => ?_
  simp only [Nat.mul_zero, Nat.add_zero] at O V
  rw [u₂.mem, u₁.mem] at O V
  exact ⟨wt, O, c, by rw [V, z2, Nat.add_zero],
    ((u₁.rest (by decide)).trans (u₂.rest (by decide))).trans (R.mono (by decide))⟩

/-! ## The table's next entry -/

/-- The `k` words at `[src]` go to `[dst]`, where `lr` is, which moves past them. -/
theorem copyOut_ok {s : State} {base : Addr} {size : Nat} (hs : Ws s base size) {k src dst : Nat}
    (hp : s.gpr .lr = s.gpr .r12 + BitVec.ofNat 32 dst) (hk : 0 < k)
    (hsrc : src + 4 * k ≤ size) (hdst : dst + 4 * k ≤ size) (h16s : src + 4 * k < 2 ^ 16)
    (h16d : dst + 4 * k < 2 ^ 16) (hsep : src + 4 * k ≤ dst ∨ dst + 4 * k ≤ src) :
    WP isa (copyOut k src) s fun t => Ws t base size ∧
      val32 t.mem base dst k = val32 s.mem base src k ∧ Outside base dst (4 * k) s.mem t.mem ∧
      t.gpr .lr = s.gpr .r12 + BitVec.ofNat 32 (dst + 4 * k) ∧ Rest [.r5, .r9, .r10, .lr] s t := by
  have hn := hs.nowrap
  unfold copyOut
  refine WP.seq (wp_ptr (d := .r10) (by decide) (by omega_using [h16s]) fun s₁ u₁ =>
    wp_ptr (d := .r9) (by decide) (by omega_using [h16s]) fun t u₂ => WP.block_nil ?_)
  obtain R : Rest [.r5, .r9, .r10, .lr] s t := (u₁.rest (by simp)).trans (u₂.rest (by simp))
  obtain wt : Ws t base size := hs.of_rest R (by decide)
  obtain mt : t.mem = s.mem := by rw [u₂.mem, u₁.mem]
  obtain p10 : t.gpr .r10 = s.gpr .r12 + BitVec.ofNat 32 src := by
    simp only [u₂.get, u₁.get, reduceCtorEq, ↓reduceIte]
  obtain p9 : t.gpr .r9 = s.gpr .r12 + BitVec.ofNat 32 (src + 4 * k) := by
    simp only [u₂.get, u₁.get, reduceCtorEq, ↓reduceIte]
  obtain pl : t.gpr .lr = s.gpr .r12 + BitVec.ofNat 32 dst := by
    rw [u₂.other _ (by decide), u₁.other _ (by decide)]; exact hp
  clear u₁ u₂
  refine ptrLoop_ok (A := s.gpr .r12 + BitVec.ofNat 32 src) (step := 4) (k := k)
    (fun j u => Ws u base size ∧ Rest [.r5, .r9, .r10, .lr] s u ∧
      u.gpr .lr = s.gpr .r12 + BitVec.ofNat 32 dst + BitVec.ofNat 32 (4 * j) ∧
      (∀ i < j, w32 u.mem base (dst + 4 * i) = w32 s.mem base (src + 4 * i)) ∧
      Outside base dst (4 * j) s.mem u.mem)
    (by decide) hk (by omega_using [h16s]) (fun j u u' ⟨a, c, d, f, g⟩ F => ⟨a.of_fupd F, c.trans (F.rest _),
      by rw [F.gpr]; exact d, by rw [F.mem]; exact f, by rw [F.mem]; exact g⟩)
    ⟨wt, R, by rw [pl]; exact (BitVec.add_zero _).symm, fun i hi => absurd hi (Nat.not_lt_zero _),
      by rw [mt]; exact Outside.refl _ _ _ _⟩
    p10 (by rw [p9, Offset.add_add]) ?_ fun u ⟨a, c, d, f, g⟩ _ =>
      ⟨a, val32_move f, g, by rw [d, Offset.add_add], c⟩
  intro j hj u ⟨wu, Ru, plu, Vu, Ou⟩ pu p9u
  obtain e12 : u.gpr .r12 = s.gpr .r12 := Ru.gpr _ (by decide)
  obtain xs : w32 u.mem base (src + 4 * j + 0) = w32 s.mem base (src + 4 * j) :=
    Ou.w32 (by omega_using [hsep, hj]) (by omega_using [h16s, hj])
  refine wp_ldr (by decide) (wu.ea (K := src + 4 * j) (at_ptr pu e12) (by omega_using [hsrc, hj]))
    (wu.read (d := src + 4 * j + 0) (n := 4) (by omega_using [hsrc, hj])) fun u₁ v₁ => ?_
  obtain w₁ := wu.of_upd v₁ (by decide)
  refine wp_str (by decide) (w₁.ea (K := dst + 4 * j) (at_ptr (by rw [v₁.other .lr (by decide)]; exact plu)
    (by rw [v₁.other .r12 (by decide)]; exact e12)) (by omega_using [hdst, hj]))
    (w₁.write (d := dst + 4 * j + 0) (n := 4) (by omega_using [hdst, hj])) fun u₂ m₂ =>
    wp_bump (by decide) fun u₃ v₃ => wp_bump (by decide) fun u₄ v₄ => WP.block_nil ?_
  obtain m4 : u₄.mem = u.mem.writeW (off base (dst + 4 * j)) (u₁.gpr .r5) := by
    rw [v₄.mem, v₃.mem, m₂.mem, v₁.mem, Nat.add_zero]
  obtain val : (u₁.gpr .r5).toNat = w32 s.mem base (src + 4 * j) := by rw [v₁.gpr]; exact xs
  refine ⟨⟨((w₁.of_mupd m₂).of_upd v₃ (by decide)).of_upd v₄ (by decide), ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · exact Ru.trans (((v₁.rest (by simp)).trans (m₂.rest _)).trans ((v₃.rest (by simp)).trans (v₄.rest (by simp))))
  · simp only [v₄.get, v₃.get, m₂.gpr, v₁.get, reduceCtorEq, ↓reduceIte]; exact ptr_step plu
  · intro i hi
    rw [m4]
    rcases Nat.lt_or_ge i j with h | h
    · rw [w32_write_lt (by omega_using [hdst, hn, hj]) (by omega_using [h]), Vu i h]
    · rw [show i = j by omega_using [hi, h], w32_write_self, val]
  · rw [m4]
    exact (Ou.mono (Nat.le_refl _) (by omega_using [])).trans
      ((writeW32_outside _ _ _ (by omega_using [h16d, hj])).mono (by omega_using []) (by omega_using []))
  · simp only [v₄.get, v₃.get, m₂.gpr, v₁.get, reduceCtorEq, ↓reduceIte]; exact ptr_step pu
  · simp only [v₄.get, v₃.get, m₂.gpr, v₁.get, reduceCtorEq, ↓reduceIte]; exact p9u

end VG.Proof.Mont.Arm.Dyn

end

end

/-! ### `Mont.Arm.Dyn.PowerTwo`, which this module and modules that import it used -/

section

/-!
# Runtime-modulus Montgomery arithmetic on 32-bit ARM: one and powers of two

`one n out` writes 1 (`one_ok`) and `wordTop n out w` the top bit of word
`w`, `2^(32 w + 31)` (`wordTop_ok`); `doublings` doubles a number below the
modulus as many times as `lr` counts (`doublings_ok`).
-/

@[expose] public section

namespace VG.Proof.Mont.Arm.Dyn

open VG VG.Arm VG.Impl.Mont VG.Impl.Mont.Arm VG.Impl.Mont.Arm.Dynamic VG.Proof.Mont VG.Proof.Mont.Arm
open VG.Proof.X25519.Arm (Rest Upd Mupd Fupd wp_mov wp_str wp_ldr wp_dp wp_movw wp_subs op2_imm op2_reg op2_lsl
  dpVal)

/-- `[out] = 1`, `2n` words. -/
theorem one_ok {s : State} {base : Addr} {size : Nat} (hs : Ws s base size) {n out : Nat} (hn : 0 < n)
    (hout : out + 8 * n ≤ size) (h16 : out + 8 * n < 2 ^ 16) :
    WP isa (one n out) s fun t => Ws t base size ∧ val32 t.mem base out (2 * n) = 1 ∧
      Outside base out (8 * n) s.mem t.mem ∧ Rest [.r4, .r7, .r9, .r10] s t := by
  have hnw := hs.nowrap
  unfold one
  refine WP.seq (WP.mono (zeros_ok hs (o := out) (k := 2 * n) (by omega_using [hn]) (by omega_using [hout]) (by omega_using [h16]))
    fun t₀ ⟨w₀, Z₀, O₀, R₀⟩ => ?_)
  refine wp_ptr (d := .r10) (by decide) (by omega_using [h16]) fun t₁ u₁ => wp_mov (op2_imm (by decide)) fun t₂ u₂ => ?_
  have w₂ := (w₀.of_upd u₁ (by decide)).of_upd u₂ (by decide)
  refine wp_str (by decide) (w₂.ea (d := 0) (K := out)
    (by simp only [u₂.get, u₁.get, reduceCtorEq, ↓reduceIte]) (by omega_using [hn, hout]))
    (w₂.write (d := out + 0) (n := 4) (by omega_using [hn, hout])) fun t m => WP.block_nil ⟨w₂.of_mupd m, ?_, ?_, ?_⟩
  · rw [m.mem, u₂.mem, u₁.mem, Nat.add_zero, show 2 * n = 1 + (2 * n - 1) by omega_using [hn], val32_append, val32, val32,
      w32_write_self, val32_zeros (k := 2 * n - 1) fun j hj => ?_]
    · simp only [u₂.gpr]; rfl
    · rw [w32_write_ne (size := size) hnw (by omega_using [hn, hout]) (by omega_using [hout, hj]) (by omega_using []),
        show out + 4 * 1 + 4 * j = out + 4 * (1 + j) by omega_using [], Z₀ (1 + j) (by omega_using [hj])]
  · rw [m.mem, u₂.mem, u₁.mem, Nat.add_zero]
    rw [show 4 * (2 * n) = 8 * n by omega_using []] at O₀
    exact O₀.trans ((writeW32_outside _ _ (d := out) _ (by omega_using [h16])).mono (by omega_using []) (by omega_using [hn]))
  · exact (R₀.mono (by decide)).trans ((((u₁.rest (by decide)).trans (u₂.rest (by decide)))).trans (m.rest _))

/-- `[out] = 2^(32 w + 31)`, `2n` words, for a word `w` of theirs. -/
theorem wordTop_ok {s : State} {base : Addr} {size : Nat} (hs : Ws s base size) {n out w : Nat} (hw : w < 2 * n)
    (hout : out + 8 * n ≤ size) (h16 : out + 8 * n < 2 ^ 16) (h12 : 8 * n ≤ 4096) :
    WP isa (wordTop n out w) s fun t => Ws t base size ∧ val32 t.mem base out (2 * n) = 2 ^ (32 * w + 31) ∧
      Outside base out (8 * n) s.mem t.mem ∧ Rest [.r4, .r7, .r9, .r10] s t := by
  have hnw := hs.nowrap
  unfold wordTop
  refine WP.seq (WP.mono (zeros_ok hs (o := out) (k := 2 * n) (by omega_using [hw]) (by omega_using [hout])
    (by omega_using [h16])) fun t₀ ⟨w₀, Z₀, O₀, R₀⟩ => ?_)
  refine wp_ptr (d := .r10) (by decide) (by omega_using [h16]) fun t₁ u₁ => wp_mov (op2_imm (by decide)) fun t₂ u₂ =>
    wp_mov (op2_lsl (by decide)) fun t₃ u₃ => ?_
  have w₃ := ((w₀.of_upd u₁ (by decide)).of_upd u₂ (by decide)).of_upd u₃ (by decide)
  refine wp_str (by omega_using [hw, h12]) (w₃.ea (d := 4 * w) (K := out)
    (by simp only [u₃.get, u₂.get, u₁.get, reduceCtorEq, ↓reduceIte]) (by omega_using [hw, hout]))
    (w₃.write (d := out + 4 * w) (n := 4) (by omega_using [hw, hout])) fun t m =>
      WP.block_nil ⟨w₃.of_mupd m, ?_, ?_, ?_⟩
  · rw [m.mem, u₃.mem, u₂.mem, u₁.mem, show 2 * n = w + ((2 * n - w - 1) + 1) by omega_using [hw], val32_append,
      val32, w32_write_self, val32_zeros (k := w) fun j hj => ?_,
      val32_zeros (k := 2 * n - w - 1) fun j hj => ?_]
    · rw [u₃.gpr, u₂.gpr, Nat.zero_add, Nat.mul_zero, Nat.add_zero,
        show ((1 : BitVec 32) <<< 31).toNat = 2 ^ 31 from rfl, ← Nat.pow_add]
    · rw [w32_write_ne (size := size) hnw (by omega_using [hw, hout]) (by omega_using [hw, hout, hj])
        (.inr (by omega_using [])), show out + 4 * w + 4 + 4 * j = out + 4 * (w + 1 + j) by omega_using [],
        Z₀ (w + 1 + j) (by omega_using [hj])]
    · rw [w32_write_ne (size := size) hnw (by omega_using [hw, hout]) (by omega_using [hw, hout, hj])
        (.inl (by omega_using [hj])), Z₀ j (by omega_using [hj, hw])]
  · rw [m.mem, u₃.mem, u₂.mem, u₁.mem]
    rw [show 4 * (2 * n) = 8 * n by omega_using []] at O₀
    exact O₀.trans ((writeW32_outside _ _ (d := out + 4 * w) _ (by omega_using [h16, hw])).mono
      (by omega_using []) (by omega_using [hw]))
  · exact (R₀.mono (by decide)).trans (((((u₁.rest (by decide)).trans (u₂.rest (by decide)))).trans
      (u₃.rest (by decide))).trans (m.rest _))

/-- A count down by one. -/
theorem ofNat_sub_one {k : Nat} (h0 : 0 < k) (h : k < 2 ^ 32) :
    BitVec.ofNat 32 k - (1 : BitVec 32) = BitVec.ofNat 32 (k - 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, show (1 : BitVec 32).toNat = 1 from rfl]
  omega

/-- The invariant of the doublings after `j` of them. -/
structure DblInv (n m : Nat) (base : Addr) (size o count V : Nat) (s : State) (j : Nat) (u : State) : Prop where
  ctx : Context n m base size u
  val : val32 u.mem base (slot n o) (2 * n) = 2 ^ j * V % m
  mem : Outs base (opRanges n o) s.mem u.mem
  rest : Rest (.lr :: dclob) s u
  lr : u.gpr .lr = BitVec.ofNat 32 (count - j)

/-- `[slot o]`, below `m`, doubled modulo `m` the `count` times in `lr`. -/
theorem doublings_ok {n m size o count V : Nat} {base : Addr} {s : State} (h : Context n m base size s)
    (ho : 6 ≤ o ∧ o < 30) (hc : 0 < count) (hc32 : count < 2 ^ 32) (hlr : s.gpr .lr = BitVec.ofNat 32 count)
    (hV : val32 s.mem base (slot n o) (2 * n) = V) (hVm : V < m) :
    WP isa (doublings (contextMod n) (accS n) (slot n o)) s fun t => Context n m base size t ∧
      val32 t.mem base (slot n o) (2 * n) = 2 ^ count * V % m ∧ Outs base (opRanges n o) s.mem t.mem ∧
      Rest (.lr :: dclob) s t := by
  have hm0 : 0 < m := by omega_using [hVm]
  have I0 : DblInv n m base size o count V s 0 s :=
    ⟨h, by rw [hV, Nat.pow_zero, Nat.one_mul, Nat.mod_eq_of_lt hVm], Outs.refl _ _ _, Rest.refl _ _, by rw [hlr, Nat.sub_zero]⟩
  unfold doublings
  refine WP.loop (M := isa) (fun r u => ∃ j, r = count - j ∧ j < count ∧ DblInv n m base size o count V s j u) ?_ count s
    ⟨0, rfl, hc, I0⟩
  rintro r u ⟨j, rfl, hj, I⟩
  have hv : val32 u.mem base (slot n o) (2 * n) < m := by rw [I.val]; exact Nat.mod_lt _ hm0
  refine WP.seq (WP.mono (context_add_ok I.ctx ho ho ho hv hv) fun u₁ ⟨c₁, K₁, V₁⟩ => ?_)
  refine wp_subs (op2_imm (encodable_lt (n := 1) (by decide))) fun u₂ v₂ z₂ => WP.block_nil ?_
  have I' : DblInv n m base size o count V s (j + 1) u₂ := by
    refine ⟨⟨c₁.ws.of_upd v₂ (by decide), c₁.size_le, c₁.small, c₁.n0, by rw [v₂.mem]; exact c₁.modulus, c₁.gt_one,
      by rw [v₂.mem]; exact c₁.inverse⟩, ?_, ?_, ?_, ?_⟩
    · rw [v₂.mem, V₁, I.val, ← Nat.add_mod, Nat.pow_succ, Nat.mul_assoc, Nat.two_mul, Nat.mul_add]
    · rw [v₂.mem]; exact I.mem.trans K₁.mem
    · exact (I.rest.trans (K₁.rest.mono (by decide))).trans (v₂.rest (by decide))
    · rw [v₂.gpr, K₁.rest.gpr .lr (by decide), I.lr, ofNat_sub_one (by omega_using [hj]) (by omega_using [hc32])]
      congr 1
  have hz : u₂.z = decide (j + 1 = count) := by
    rw [z₂, K₁.rest.gpr .lr (by decide), I.lr, ofNat_sub_one (by omega_using [hj]) (by omega_using [hc32]),
      VG.Proof.X25519.Arm.ofNat_beq_zero (by omega_using [hc32])]
    simp only [decide_eq_decide]
    omega_using [hj]
  by_cases hj1 : j + 1 = count
  · exact .inl ⟨by rw [VG.Proof.X25519.Arm.eval_ne, hz, decide_eq_true hj1]; rfl,
      I'.ctx, by rw [I'.val, hj1], I'.mem, I'.rest⟩
  · exact .inr ⟨by rw [VG.Proof.X25519.Arm.eval_ne, hz, decide_eq_false hj1]; rfl, count - (j + 1),
      by omega_using [hj], j + 1, rfl, by omega_using [hj, hj1], I'⟩

end VG.Proof.Mont.Arm.Dyn

end

end

/-!
# Runtime-modulus Montgomery arithmetic on 32-bit ARM: setting up the context

`contextSetup umaal n`, for the odd modulus `m > 1` in slot 0, stores `m'`,
one in slot 6 (`setupHead_ok`) and `R² mod m` in slot 7 (`contextSetup_ok`,
`rSquared_ok`). The top bits of some of the modulus's words (`topTest_ok`)
choose what `2ⁿ R` is doubled from (`start_ok`): the first of them that is
set, which is then below the modulus (`fromTop_ok`); or one, `65 n` times
(`fromOne_ok`). Six Montgomery squarings follow, each of which squares the
power of two beside `R` (`mont_square`, `raise_ok`).
-/

@[expose] public section

namespace VG.Proof.Mont.Arm.Dyn

open VG VG.Arm VG.Impl.Mont VG.Impl.Mont.Arm VG.Impl.Mont.Arm.Dynamic VG.Proof.Mont VG.Proof.Mont.Arm
open VG.Proof.X25519.Arm (Rest Upd Fupd wp_mov wp_ldr wp_movw wp_cmp op2_imm op2_lsr toNat_shr)

variable {umaal : Bool}

/-- The memory the setup changes. -/
def setupRanges (n : Nat) : List (Nat × Nat) :=
  [(0, 4), (slot n 6, 8 * n), (slot n 7, 8 * n), (slot n 1, 8 * n), (slot n 2, 4 * (8 * n + 2))]

/-- The low digit of a number is its low word's. -/
theorem val32_mod16 (m : Mem) (base : Addr) (d k : Nat) (hk : 0 < k) :
    val32 m base d k % 2 ^ 16 = w32 m base d % 2 ^ 16 := by
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega_using [hk]⟩
  rw [val32, Nat.add_mod, show 2 ^ 32 * val32 m base (d + 4) k = 2 ^ 16 * (2 ^ 16 * val32 m base (d + 4) k) by
    rw [← Nat.mul_assoc], Nat.mul_mod_right, Nat.add_zero, Nat.mod_mod]

/-- A Montgomery square of `2^e R mod m` is `2^(2e) R mod m`. -/
theorem mont_square {v e n m : Nat} (hc : Nat.Coprime (2 ^ (64 * n)) m) (hv : v < m)
    (h : v * 2 ^ (64 * n) % m = (2 ^ e * 2 ^ (64 * n) % m) * (2 ^ e * 2 ^ (64 * n) % m) % m) :
    v = 2 ^ (2 * e) * 2 ^ (64 * n) % m := by
  have he : v % m = 2 ^ (2 * e) * 2 ^ (64 * n) % m := VG.Proof.Bignum.mont_cancel hc (by
    rw [h, ← Nat.mul_mod, show 2 * e = e + e by omega_using [], Nat.pow_add]
    exact congrArg (· % m) (by grind))
  rwa [Nat.mod_eq_of_lt hv] at he

/-- The invariant of the squarings after `i` of them. -/
structure SqInv (n m : Nat) (base : Addr) (size : Nat) (s : State) (i : Nat) (u : State) : Prop where
  ctx : Context n m base size u
  val : val32 u.mem base (slot n 7) (2 * n) = 2 ^ (n * 2 ^ i) * 2 ^ (64 * n) % m
  mem : Outs base (opRanges n 7) s.mem u.mem
  rest : Rest (.lr :: dclob) s u
  lr : u.gpr .lr = BitVec.ofNat 32 (6 - i)

/-- A word's top bit, by a shift. -/
theorem lsr31_beq_zero (x : BitVec 32) :
    (x >>> 31 - (0 : BitVec 32) == (0 : BitVec 32)) = decide (x.toNat < 2 ^ 31) := by
  have e : (x >>> 31).toNat = x.toNat / 2 ^ 31 := toNat_shr x 31
  have z : x >>> 31 - (0 : BitVec 32) = x >>> 31 := BitVec.sub_zero _
  rw [z, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    rw [e, show (0 : BitVec 32).toNat = 0 from rfl] at this
    omega_using [this]
  · intro h
    apply BitVec.eq_of_toNat_eq
    rw [e, show (0 : BitVec 32).toNat = 0 from rfl]
    omega_using [h]

/-- The top bit of a number's word `w` is its bit `32 w + 31`. -/
theorem wordTop_iff (m : Mem) (base : Addr) (d : Nat) {k w : Nat} (hw : w < k) :
    w32 m base (d + 4 * w) < 2 ^ 31 ↔ val32 m base d k / 2 ^ (32 * w + 31) % 2 = 0 := by
  have lo := val32_lt m base d w
  have hx : w32 m base (d + 4 * w) < 2 ^ 32 := (m.readW _ 32).isLt
  rw [show k = w + ((k - w - 1) + 1) by omega_using [hw], val32_append, val32, Nat.pow_add,
    ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)), Nat.div_eq_of_lt lo, Nat.zero_add]
  generalize w32 m base (d + 4 * w) = x at hx ⊢
  generalize val32 m base (d + 4 * w + 4) (k - w - 1) = hi
  omega_using [hx]

/-- `Z` is whether the top bit of the modulus's word `w` is clear. -/
theorem topTest_ok {n m size w : Nat} {base : Addr} {s : State} (h : Context n m base size s) (hw : w < 2 * n) :
    WP isa (.block (topTest n w)) s fun t => t.z = decide (m / 2 ^ (32 * w + 31) % 2 = 0) ∧ t.mem = s.mem ∧
      Rest [.r4] s t := by
  have sz := h.size_le
  have sm := h.small
  have b0 := slot_bound (n := n) (i := 0) (by decide)
  unfold topTest
  refine wp_ldr (by simp only [modS, slot, contextBytes, stride] at *; omega_using [sm, hw])
    (h.ws.ea12 (d := modS n + 4 * w) (by simp only [modS, stride] at *; omega_using [sz, b0, hw]))
    (h.ws.read (d := modS n + 4 * w) (n := 4) (by simp only [modS, stride] at *; omega_using [sz, b0, hw]))
    fun t₁ u₁ => wp_mov (op2_lsr (by decide)) fun t₂ u₂ => wp_cmp (op2_imm (by decide)) fun t f z =>
      WP.block_nil ⟨?_, by rw [f.mem, u₂.mem, u₁.mem], ((u₁.rest (by decide)).trans (u₂.rest (by decide))).trans (f.rest _)⟩
  rw [z, u₂.gpr, u₁.gpr, lsr31_beq_zero, decide_eq_decide, ← h.modulus]
  exact wordTop_iff s.mem base (modS n) hw

/-- What the doublings start from: `[slot 7]`, below `m`, and their count in
`lr`, which make it `2ⁿ R`. -/
structure Start (n m : Nat) (base : Addr) (size count : Nat) (s t : State) : Prop where
  ctx : Context n m base size t
  lt : val32 t.mem base (slot n 7) (2 * n) < m
  pos : 0 < count
  small : count < 2 ^ 16
  lr : t.gpr .lr = BitVec.ofNat 32 count
  val : 2 ^ count * val32 t.mem base (slot n 7) (2 * n) % m = 2 ^ (65 * n) % m
  mem : Outs base (opRanges n 7) s.mem t.mem
  rest : Rest (.lr :: dclob) s t

/-- A start, after a test that changed `r4` and the flags alone. -/
theorem Start.after {n m size count : Nat} {base : Addr} {s s₀ t : State} (S : Start n m base size count s₀ t)
    (M : s₀.mem = s.mem) (R : Rest [.r4] s s₀) : Start n m base size count s t :=
  ⟨S.ctx, S.lt, S.pos, S.small, S.lr, S.val, by rw [← M]; exact S.mem, (R.mono (by decide)).trans S.rest⟩

/-- From the top bit of a word, which is below a modulus that has it set. -/
theorem fromTop_ok {n m size w : Nat} {base : Addr} {s : State} (h : Context n m base size s)
    (h128 : 128 * n < 2 ^ 16) (hw : w < 2 * n) (ht : m / 2 ^ (32 * w + 31) % 2 ≠ 0) :
    WP isa (fromTop n w) s fun t => Start n m base size (65 * n - (32 * w + 31)) s t := by
  have sz := h.size_le
  have sm := h.small
  have b7 := slot_bound (n := n) (i := 7) (by decide)
  have lt : 2 ^ (32 * w + 31) < m := by
    have le : 2 ^ (32 * w + 31) ≤ m := by
      by_contra hlt
      rw [Nat.div_eq_of_lt (Nat.lt_of_not_le hlt)] at ht
      exact ht rfl
    have e : 2 ^ (32 * w + 31) = 2 * 2 ^ (32 * w + 30) := by rw [← Nat.pow_succ']
    have := h.odd
    omega_using [e, this, le]
  unfold fromTop
  refine WP.seq (WP.mono (wordTop_ok h.ws (n := n) (out := slot n 7) hw (by simp only [stride] at *; omega_using [b7, sz])
    (by simp only [stride] at *; omega_using [b7, sm]) (by omega_using [h128])) fun t₁ ⟨w₁, V₁, O₁, R₁⟩ => ?_)
  have c₁ := h.of_slot w₁ O₁ (by decide)
  refine wp_movw fun t u => WP.block_nil ?_
  have V : val32 t.mem base (slot n 7) (2 * n) = 2 ^ (32 * w + 31) := by rw [u.mem]; exact V₁
  refine ⟨⟨c₁.ws.of_upd u (by decide), c₁.size_le, c₁.small, c₁.n0, by rw [u.mem]; exact c₁.modulus, c₁.gt_one,
    by rw [u.mem]; exact c₁.inverse⟩, by rw [V]; exact lt, by omega_using [hw], by omega_using [h128],
    by rw [u.gpr, movw_ofNat (by omega_using [h128])], ?_, ?_, ?_⟩
  · rw [V, ← Nat.pow_add]
    exact congrArg (2 ^ · % m) (by omega_using [hw])
  · rw [u.mem]; exact Outs.of_outside O₁ (by simp)
  · exact (R₁.mono (by decide)).trans (u.rest (by decide))

/-- From one, for any modulus. -/
theorem fromOne_ok {n m size : Nat} {base : Addr} {s : State} (h : Context n m base size s)
    (h128 : 128 * n < 2 ^ 16) :
    WP isa (fromOne n) s fun t => Start n m base size (65 * n) s t := by
  have hn := h.n0
  have sz := h.size_le
  have sm := h.small
  have b7 := slot_bound (n := n) (i := 7) (by decide)
  unfold fromOne
  refine WP.seq (WP.mono (one_ok h.ws (n := n) (out := slot n 7) hn (by simp only [stride] at *; omega_using [b7, sz])
    (by simp only [stride] at *; omega_using [b7, sm])) fun t₁ ⟨w₁, V₁, O₁, R₁⟩ => ?_)
  have c₁ := h.of_slot w₁ O₁ (by decide)
  refine wp_movw fun t u => WP.block_nil ?_
  have V : val32 t.mem base (slot n 7) (2 * n) = 1 := by rw [u.mem]; exact V₁
  refine ⟨⟨c₁.ws.of_upd u (by decide), c₁.size_le, c₁.small, c₁.n0, by rw [u.mem]; exact c₁.modulus, c₁.gt_one,
    by rw [u.mem]; exact c₁.inverse⟩, by rw [V]; exact h.gt_one, by omega_using [hn], by omega_using [h128],
    by rw [u.gpr, movw_ofNat (by omega_using [h128])], by rw [V, Nat.mul_one], ?_, ?_⟩
  · rw [u.mem]; exact Outs.of_outside O₁ (by simp)
  · exact (R₁.mono (by decide)).trans (u.rest (by decide))

/-- The context, after a test that changed `r4` and the flags alone. -/
theorem Context.after_test {n m size : Nat} {base : Addr} {s t : State} (h : Context n m base size s)
    (M : t.mem = s.mem) (R : Rest [.r4] s t) : Context n m base size t :=
  ⟨h.ws.of_rest R (by decide), h.size_le, h.small, h.n0, by rw [M]; exact h.modulus, h.gt_one,
    by rw [M]; exact h.inverse⟩

/-- Where the doublings start: at the first of the words that has its top
bit set, or at one. -/
theorem start_ok {n m size : Nat} {base : Addr} (h128 : 128 * n < 2 ^ 16) :
    ∀ (ks : List Nat) {s : State}, (∀ k ∈ ks, 0 < k) → Context n m base size s →
      WP isa (start n ks) s fun t => ∃ count, Start n m base size count s t
  | [], _, _, h => WP.mono (fromOne_ok h h128) fun _ S => ⟨_, S⟩
  | k :: ks, s, hk, h => by
    have hw : 2 * n - k < 2 * n := by have k0 := hk k List.mem_cons_self; have n0 := h.n0; omega_using [k0, n0]
    rw [start]
    refine WP.seq (WP.mono (topTest_ok h hw) fun t₀ ⟨z₀, M₀, R₀⟩ => ?_)
    have c₀ := h.after_test M₀ R₀
    refine WP.ite (!t₀.z) (VG.Proof.X25519.Arm.eval_ne t₀) (fun ht => ?_) (fun hf => ?_)
    · refine WP.mono (fromTop_ok c₀ h128 hw ?_) fun _ S => ⟨_, S.after M₀ R₀⟩
      rw [z₀] at ht
      simpa only [Bool.not_eq_true', decide_eq_false_iff_not] using ht
    · exact WP.mono (start_ok h128 ks (fun k hk' => hk k (List.mem_cons_of_mem _ hk')) c₀)
        fun _ ⟨count, S⟩ => ⟨count, S.after M₀ R₀⟩

/-- The doublings and the squarings: `[slot 7] = R² mod m`. -/
theorem raise_ok {n m size count : Nat} {base : Addr} {s₀ s : State} (S : Start n m base size count s₀ s) :
    WP isa (raise umaal n) s fun t => Context n m base size t ∧
      val32 t.mem base (slot n 7) (2 * n) = 2 ^ (128 * n) % m ∧ Outs base (opRanges n 7) s₀.mem t.mem ∧
      Rest (.lr :: dclob) s₀ t := by
  have h := S.ctx
  have hn := h.n0
  have hm0 : 0 < m := by have := h.gt_one; omega_using [this]
  unfold raise
  rw [show squarings = 6 from rfl]
  refine WP.seq (WP.mono (doublings_ok h (o := 7) (by decide) S.pos (by have := S.small; omega_using [this]) S.lr rfl S.lt)
    fun t₀ ⟨c₀, V₀, O₀, R₀⟩ => ?_)
  rw [S.val] at V₀
  refine WP.seq (VG.Proof.X25519.Arm.wp_mov (VG.Proof.X25519.Arm.op2_imm (encodable_lt (n := 6) (by decide)))
    fun t₁ u₁ => WP.block_nil ?_)
  have I0 : SqInv n m base size s₀ 0 t₁ := by
    refine ⟨⟨c₀.ws.of_upd u₁ (by decide), c₀.size_le, c₀.small, c₀.n0, by rw [u₁.mem]; exact c₀.modulus, c₀.gt_one,
      by rw [u₁.mem]; exact c₀.inverse⟩, ?_, ?_, ?_, ?_⟩
    · rw [u₁.mem, V₀, ← Nat.pow_add]
      exact congrArg (2 ^ · % m) (by omega_using [])
    · rw [u₁.mem]; exact S.mem.trans O₀
    · exact (S.rest.trans R₀).trans (u₁.rest (by decide))
    · rw [u₁.gpr]
  refine WP.loop (M := isa) (fun r u => ∃ i, r = 6 - i ∧ i < 6 ∧ SqInv n m base size s₀ i u) ?_
    6 t₁ ⟨0, rfl, by decide, I0⟩
  rintro r u ⟨i, rfl, hi, I⟩
  have hv : val32 u.mem base (slot n 7) (2 * n) < m := by rw [I.val]; exact Nat.mod_lt _ hm0
  refine WP.seq (WP.mono (context_mul_ok I.ctx (o := 7) (a := 7) (b := 7) (by decide) (by decide) (by decide) hv)
    fun u₁ ⟨c₁, K₁, lt₁, V₁⟩ => ?_)
  refine VG.Proof.X25519.Arm.wp_subs (VG.Proof.X25519.Arm.op2_imm (encodable_lt (n := 1) (by decide)))
    fun u₂ v₂ z₂ => WP.block_nil ?_
  have I' : SqInv n m base size s₀ (i + 1) u₂ := by
    refine ⟨⟨c₁.ws.of_upd v₂ (by decide), c₁.size_le, c₁.small, c₁.n0, by rw [v₂.mem]; exact c₁.modulus, c₁.gt_one,
      by rw [v₂.mem]; exact c₁.inverse⟩, ?_, ?_, ?_, ?_⟩
    · rw [v₂.mem, Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm _ 2]
      exact mont_square I.ctx.coprime lt₁ (by rw [V₁, I.val])
    · rw [v₂.mem]; exact I.mem.trans K₁.mem
    · exact (I.rest.trans (K₁.rest.mono (by decide))).trans (v₂.rest (by decide))
    · rw [v₂.gpr, K₁.rest.gpr .lr (by decide), I.lr, ofNat_sub_one (by omega_using [hi]) (by omega_using [])]
      congr 1
  have hz : u₂.z = decide (i + 1 = 6) := by
    rw [z₂, K₁.rest.gpr .lr (by decide), I.lr, ofNat_sub_one (by omega_using [hi]) (by omega_using []),
      VG.Proof.X25519.Arm.ofNat_beq_zero (by omega_using [])]
    simp only [decide_eq_decide]
    omega_using [hi]
  by_cases hi1 : i + 1 = 6
  · refine .inl ⟨by rw [VG.Proof.X25519.Arm.eval_ne, hz, decide_eq_true hi1]; rfl, I'.ctx, ?_, I'.mem, I'.rest⟩
    rw [I'.val, hi1, ← Nat.pow_add]
    exact congrArg (2 ^ · % m) (by omega_using [])
  · exact .inr ⟨by rw [VG.Proof.X25519.Arm.eval_ne, hz, decide_eq_false hi1]; rfl, 6 - (i + 1),
      by omega_using [hi], i + 1, rfl, by omega_using [hi, hi1], I'⟩

/-- `[slot 7] = R² mod m`. -/
theorem rSquared_ok {n m size : Nat} {base : Addr} {s : State} (h : Context n m base size s)
    (h128 : 128 * n < 2 ^ 16) :
    WP isa (rSquared umaal n) s fun t => Context n m base size t ∧
      val32 t.mem base (slot n 7) (2 * n) = 2 ^ (128 * n) % m ∧ Outs base (opRanges n 7) s.mem t.mem ∧
      Rest (.lr :: dclob) s t := by
  unfold rSquared
  exact WP.seq (WP.mono (start_ok h128 tops (by decide) h) fun _ ⟨_, S⟩ => raise_ok S)

/-- The inverse and one: the context, before `R²`. -/
theorem setupHead_ok {n size m : Nat} {base : Addr} {s : State} (hs : Ws s base size) (hn : 0 < n)
    (hz : contextBytes n ≤ size) (h16 : contextBytes n < 2 ^ 16)
    (hv : val32 s.mem base (slot n 0) (2 * n) = m) (hm1 : 1 < m) (hodd : m % 2 = 1) :
    WP isa (.seq (.block (setupInverse (modS n))) (one n (oneS n))) s fun t => Context n m base size t ∧
      val32 t.mem base (slot n 6) (2 * n) = 1 ∧ Outs base (setupRanges n) s.mem t.mem ∧ Rest dclob s t := by
  have b0 := slot_bound (n := n) (i := 0) (by decide)
  have h0 := slot_header n 0
  have low : w32 s.mem base (slot n 0) % 2 ^ 16 = m % 2 ^ 16 := by rw [← hv, val32_mod16 _ _ _ _ (by omega_using [hn])]
  refine WP.seq (WP.mono (setupInverse_ok hs (mo := modS n) (by simp only [modS, stride] at *; omega_using [hz, b0])
    (by simp only [modS, stride] at *; omega_using [h16, b0]) (by omega_using [hz, b0, h0]) (by simp only [modS]; omega_using [hodd, low])) fun t₁ ⟨w₁, I₁, O₁, R₁, _⟩ => ?_)
  have c₁ : Context n m base size t₁ := by
    refine ⟨w₁, hz, h16, hn, ?_, hm1, ?_⟩
    · rw [O₁.val32 (by simp only [invO]; omega_using [h0]) (by simp only [stride] at *; omega_using [h16, b0])]; exact hv
    · rw [Nat.add_mod, Nat.mul_mod, ← low, ← Nat.mul_mod, ← Nat.add_mod]; exact I₁
  have b6 := slot_bound (n := n) (i := 6) (by decide)
  refine WP.mono (one_ok w₁ (n := n) (out := oneS n) hn (by simp only [oneS, stride] at *; omega_using [hz, b6])
    (by simp only [oneS, stride] at *; omega_using [h16, b6])) fun t₂ ⟨w₂, V₂, O₂, R₂⟩ => ?_
  have K₂ : OpKeep n base 6 t₁ t₂ := ⟨R₂.mono (by decide), Outs.of_outside O₂ (by simp [oneS])⟩
  exact ⟨c₁.keep (by omega_using []) w₂ K₂, V₂, (Outs.of_outside O₁ (by simp [setupRanges, invO])).trans
    (Outs.of_outside O₂ (by simp [setupRanges, oneS])), (R₁.mono (by decide)).trans (R₂.mono (by decide))⟩

theorem contextSetup_ok {n size m : Nat} {base : Addr} {s : State} (hs : Ws s base size) (hn : 0 < n)
    (hz : contextBytes n ≤ size) (h16 : contextBytes n < 2 ^ 16) (h128 : 128 * n < 2 ^ 16)
    (hv : val32 s.mem base (slot n 0) (2 * n) = m) (hm1 : 1 < m) (hodd : m % 2 = 1) :
    WP isa (contextSetup umaal n) s fun t => Context n m base size t ∧ val32 t.mem base (slot n 6) (2 * n) = 1 ∧
      val32 t.mem base (slot n 7) (2 * n) = 2 ^ (128 * n) % m ∧ Outs base (setupRanges n) s.mem t.mem ∧
      Rest (.lr :: dclob) s t := by
  have nw := hs.nowrap
  unfold contextSetup
  refine WP.assoc (WP.seq (WP.mono (setupHead_ok hs hn hz h16 hv hm1 hodd) fun t₂ ⟨c₂, V₂, O₂, R₂⟩ => ?_))
  refine WP.mono (rSquared_ok c₂ h128) fun t ⟨c, V, O, R⟩ => ⟨c, ?_, V, ?_, ?_⟩
  · have nw' : base.toNat + contextBytes n ≤ 2 ^ 32 := by omega_using [hz, nw]
    rw [slot_val32 O (by decide) (Nat.le_refl _) (by decide) (by decide) (.inl (by decide)) nw']; exact V₂
  · refine O₂.trans (O.mono ?_)
    intro r hr; simp only [opRanges, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> simp [setupRanges]
  · exact (R₂.mono (by decide)).trans R

end VG.Proof.Mont.Arm.Dyn

end

end

/-! ### `Dsa.Arm.RegisterSave`, which this module and modules that import it used -/

section

/-! # Workspace register saves and byte/word conversions shared by DSA helpers -/

@[expose] public section
namespace VG.Proof.Dsa.Arm.Pow
open VG VG.Arm VG.Impl.Mont.Arm VG.Impl.Mont.Arm.Dynamic VG.Proof.Mont VG.Proof.Mont.Arm VG.Proof.Mont.Arm.Dyn
open VG.Impl.Dsa.Arm.Pow
open VG.Proof.Dsa.ModPow (numAt)
open VG.Proof.X25519.Arm (Rest Upd Mupd wp_mov wp_str wp_ldr op2_reg)

/-- Words at the offsets `l` of the working space, four bytes apart. -/
def Apart (l : List (Reg × Nat)) : Prop := l.Pairwise fun a b => a.2 + 4 ≤ b.2 ∨ b.2 + 4 ≤ a.2

/-- The words `l` lists, each within an immediate offset of `r12` and the
working space. -/
def Fit (size : Nat) (l : List (Reg × Nat)) : Prop := ∀ x ∈ l, x.2 < 4096 ∧ x.2 + 4 ≤ size

/-- The ranges of the words. -/
def words (l : List (Reg × Nat)) : List (Nat × Nat) := l.map fun x => (x.2, 4)

/-- Stores of registers at offsets of `r12`, none of them `r12`. -/
theorem stores_ok {base : Addr} {size : Nat} :
    ∀ (l : List (Reg × Nat)) {s : State}, Ws s base size → Fit size l → Apart l →
      WP isa (.block (l.map fun (r, o) => .str r .r12 o)) s fun t =>
        (∀ x ∈ l, t.mem.readW (off base x.2) 32 = s.gpr x.1) ∧ Outs base (words l) s.mem t.mem ∧
        Rest [] s t
  | [], s, _, _, _ => WP.block_nil ⟨(fun _ h => nomatch h), Outs.refl _ _ _, Rest.refl _ _⟩
  | (r, o) :: l, s, hs, hf, ha => by
    have nw := hs.nowrap
    obtain ⟨ho, ho'⟩ := hf _ (List.mem_cons_self ..)
    refine wp_str ho (hs.ea12 (by omega_using [ho'])) (hs.write ho') fun s₁ m₁ => ?_
    have ha' := List.pairwise_cons.mp ha
    refine WP.mono (stores_ok l (hs.of_mupd m₁) (fun x hx => hf x (List.mem_cons_of_mem _ hx)) ha'.2)
      fun t ⟨V, O, R⟩ => ⟨fun x hx => ?_, ?_, (m₁.rest _).trans R⟩
    · rcases List.mem_cons.mp hx with rfl | hx
      · have k : t.mem.readW (off base o) 32 = s₁.mem.readW (off base o) 32 :=
          Mem.readW_congr fun i hi => O _ fun w hw => by
            obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hw
            have := ha'.1 y hy
            have := (hf y (List.mem_cons_of_mem _ hy)).2
            rw [ofs_off base (by omega)]; omega
        rw [k, m₁.mem]
        exact Mem.readW_writeW_self32 _ _ _
      · rw [V x hx, m₁.gpr]
    · intro x hx
      rw [O x fun w hw => hx w (List.mem_cons_of_mem _ hw), m₁.mem]
      exact writeW32_outside _ _ _ (by omega) x (hx _ (List.mem_cons_self ..))

/-- Loads of distinct registers, none of them `r12`, from offsets of `r12`. -/
theorem loads_ok {base : Addr} {size : Nat} :
    ∀ (l : List (Reg × Nat)) {s : State}, Ws s base size → Fit size l → (∀ x ∈ l, x.1 ≠ .r12) →
      (l.map (·.1)).Nodup →
      WP isa (.block (l.map fun (r, o) => .ldr r .r12 o)) s fun t =>
        (∀ x ∈ l, t.gpr x.1 = s.mem.readW (off base x.2) 32) ∧ Rest (l.map (·.1)) s t ∧ t.mem = s.mem
  | [], s, _, _, _, _ => WP.block_nil ⟨(fun _ h => nomatch h), Rest.refl _ _, rfl⟩
  | (r, o) :: l, s, hs, hf, h12, hd => by
    have nw := hs.nowrap
    obtain ⟨ho, ho'⟩ := hf _ (List.mem_cons_self ..)
    refine wp_ldr ho (hs.ea12 (by omega_using [ho'])) (hs.read ho') fun s₁ v₁ => ?_
    have hd' := List.nodup_cons.mp hd
    refine WP.mono (loads_ok l (hs.of_upd v₁ (h12 _ (List.mem_cons_self ..)))
      (fun x hx => hf x (List.mem_cons_of_mem _ hx)) (fun x hx => h12 x (List.mem_cons_of_mem _ hx)) hd'.2)
      fun t ⟨V, R, M⟩ => ⟨fun x hx => ?_, ?_, M.trans v₁.mem⟩
    · rcases List.mem_cons.mp hx with rfl | hx
      · rw [R.gpr _ hd'.1, v₁.gpr]
      · rw [V x hx, v₁.mem]
    · exact (v₁.rest (List.mem_cons_self ..)).trans (R.mono fun _ h => List.mem_cons_of_mem _ h)

theorem slots_eq : slots =
    [(.r4, 8), (.r5, 12), (.r6, 16), (.r7, 20), (.r8, 24), (.r9, 28), (.r10, 32), (.lr, 36)] := rfl

theorem slots_fit {size : Nat} (hz : 44 ≤ size) : Fit size slots := by
  intro x hx
  simp only [slots_eq, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by omega_using [hz]⟩

theorem slots_apart : Apart slots := by unfold Apart; decide

theorem slots_r12 : ∀ x ∈ slots, x.1 ≠ .r12 := by decide

theorem slots_nodup : (slots.map (·.1)).Nodup := by decide

/-- Every register that the calling convention keeps has a slot, but `r11`. -/
theorem slots_or : ∀ r ∈ preserved, r = .r11 ∨ r ∈ slots.map (·.1) := by decide

/-- The saved words lie in the header, from its byte 8 on, past `m'`. -/
theorem slots_words : ∀ r ∈ words slots, 8 ≤ r.1 ∧ r.1 + r.2 ≤ 44 := by decide

/-- Ranges each within one of others. -/
theorem outs_within {base : Addr} {rs rs' : List (Nat × Nat)} {m m' : Mem} (O : Outs base rs m m')
    (h : ∀ r ∈ rs, ∃ r' ∈ rs', r'.1 ≤ r.1 ∧ r.1 + r.2 ≤ r'.1 + r'.2) : Outs base rs' m m' :=
  fun x hx => O x fun r hr => by
    obtain ⟨r', hr', h₁, h₂⟩ := h r hr
    have := hx r' hr'
    omega_using [h₁, h₂, this]

/-- A word apart from every range that changed. -/
theorem outs_readW {base : Addr} {rs : List (Nat × Nat)} {m m' : Mem} (O : Outs base rs m m') {d : Nat}
    (hd : ∀ r ∈ rs, d + 4 ≤ r.1 ∨ r.1 + r.2 ≤ d) (hd' : d + 4 ≤ 2 ^ 64) :
    m'.readW (off base d) 32 = m.readW (off base d) 32 :=
  Mem.readW_congr fun i hi => O _ fun r hr => by
    have := hd r hr
    rw [ofs_off base (by omega_using [hd', hi])]; omega_using [hi, this]

/-- The function's working space on entry: `r0` holds its base. -/
structure Entry (s : State) (base : Addr) (size : Nat) : Prop where
  wb : State.addr (s.gpr .r0) = base
  wr : ∃ len, size ≤ len ∧ len ≤ 2 ^ 32 ∧ (⟨base, len⟩ : Region) ∈ s.wr
  nowrap : base.toNat + size ≤ 2 ^ 32

theorem contextBytes_bounds {n : Nat} (hn : n ≤ 48) : 44 ≤ contextBytes n ∧ contextBytes n ≤ 12016 := by
  simp only [contextBytes, slot, stride]; omega_using [hn]

/-- Ranges in the header's first 64 bytes or past the modulus's slot are the
function's own. -/
theorem within_scratch {n : Nat} {rs : List (Nat × Nat)}
    (h : ∀ r ∈ rs, r.1 + r.2 ≤ 64 ∨ (slot n 1 ≤ r.1 ∧ r.1 + r.2 ≤ contextBytes n)) :
    ∀ r ∈ rs, ∃ r' ∈ scratch n, r'.1 ≤ r.1 ∧ r.1 + r.2 ≤ r'.1 + r'.2 := fun r hr =>
  (h r hr).elim (fun h => ⟨(0, 64), List.mem_cons_self .., by simp only; omega_using [h]⟩)
    fun h => ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), by simp only; omega_using [h]⟩

theorem setup_scratch {n : Nat} (hn : 0 < n) :
    ∀ r ∈ Impl.Dsa.Arm.Context.scratch n, ∃ r' ∈ scratch n, r'.1 ≤ r.1 ∧ r.1 + r.2 ≤ r'.1 + r'.2 :=
  within_scratch (by
    simp only [Impl.Dsa.Arm.Context.scratch, resS, oneS, rrS, tmpS, accS,
      List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true,
      contextBytes, slot, stride]
    omega_using [hn])

theorem words_scratch (n : Nat) :
    ∀ r ∈ words slots, ∃ r' ∈ scratch n, r'.1 ≤ r.1 ∧ r.1 + r.2 ≤ r'.1 + r'.2 :=
  fun r hr => ⟨(0, 64), List.mem_cons_self .., by have := slots_words r hr; omega_using [this]⟩


/-- The `4k` bytes at `base + d` are its `k` 32-bit words. -/
theorem numAt_eq8 (m : Mem) (base : Addr) (d n : Nat) : numAt m base d (8 * n) = val32 m base d (2 * n) := by
  rw [← wordsVal_eq_val32, ← read_eq_wordsVal]; rfl

theorem numAt_eq4 (m : Mem) (base : Addr) (d e : Nat) : numAt m base d (4 * e) = val32 m base d e := by
  rw [← read_eq_val32]; rfl



/-- The context's bytes, in words: the function's `ws_len`. -/
theorem words_eq {n : Nat} (hn48 : n ≤ 48) :
    ((BitVec.ofNat 16 (contextBytes n / 8)).setWidth 32).toNat * 8 = contextBytes n := by
  have h : contextBytes n / 8 < 2 ^ 16 := by simp only [contextBytes, slot, stride]; omega_using [hn48]
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (by omega_using [h])]
  simp only [contextBytes, slot, stride]
  omega_using []


/-- The context's region, within the working space's. -/
theorem covers_ctx {s : State} {base : Addr} {size n : Nat} (hs : Ws s base size) (hz : contextBytes n ≤ size) :
    Covers [⟨base, contextBytes n⟩] s.wr := by
  have h := hs.write (d := 0) (n := contextBytes n) (by omega_using [hz])
  rw [show off base 0 = base from BitVec.add_zero _] at h
  exact Covers.one h


end VG.Proof.Dsa.Arm.Pow

end

end

/-! # Correctness and contract of shared ARMv7 Montgomery setup -/

@[expose] public section
namespace VG.Proof.Dsa.Arm.Context
open VG VG.Arm VG.Impl.Mont.Arm VG.Impl.Mont.Arm.Dynamic VG.Proof.Mont VG.Proof.Mont.Arm VG.Proof.Mont.Arm.Dyn
open VG.Impl.Dsa.Arm.Context
open VG.Proof.Dsa.ModPow (numAt Keeps)
open VG.Proof.X25519.Arm (Rest wp_mov op2_reg)

variable {umaal : Bool}

theorem slots_eq (n : Nat) : slots n =
    [(.r4, resS n), (.r5, resS n + 4), (.r6, resS n + 8), (.r7, resS n + 12),
      (.r8, resS n + 16), (.r9, resS n + 20), (.r10, resS n + 24), (.lr, resS n + 28)] := by
  simp [slots, regs]

theorem slots_fit {n size : Nat} (hn : 0 < n) (hn48 : n ≤ 48) (hz : contextBytes n ≤ size) :
    Pow.Fit size (slots n) := by
  intro x hx
  simp only [slots_eq, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    constructor <;> simp only [resS, contextBytes, slot, stride] at * <;> omega_arith

theorem slots_apart (n : Nat) : Pow.Apart (slots n) := by
  simp [Pow.Apart, slots_eq] <;> omega_arith

theorem slots_r12 (n : Nat) : ∀ x ∈ slots n, x.1 ≠ .r12 := by simp [slots_eq]
theorem slots_nodup (n : Nat) : ((slots n).map (·.1)).Nodup := by simp [slots_eq]

theorem slots_words {n : Nat} : ∀ r ∈ Pow.words (slots n), resS n ≤ r.1 ∧ r.1 + r.2 ≤ resS n + 32 := by
  simp only [Pow.words, slots_eq, List.map_cons, List.map_nil, List.forall_mem_cons, List.not_mem_nil,
    false_imp_iff, implies_true, and_true]
  omega_arith

/-- The registers saved, with the working space in `r12`. -/
theorem save_ok {s : State} {base : Addr} {size n : Nat} (E : Pow.Entry s base size)
    (hz : contextBytes n ≤ size) (hn : 0 < n) (hn48 : n ≤ 48) :
    WP isa (.block (save n)) s fun t => Ws t base size ∧
      (∀ x ∈ slots n, t.mem.readW (off base x.2) 32 = s.gpr x.1) ∧
      Outs base (Pow.words (slots n)) s.mem t.mem ∧ Rest [.r12] s t := by
  unfold save
  refine wp_mov (op2_reg s .r0) fun s₁ U => ?_
  have W₁ : Ws s₁ base size := ⟨by rw [U.gpr]; exact E.wb, U.wr ▸ E.wr, E.nowrap⟩
  refine WP.mono (Pow.stores_ok (slots n) W₁ (slots_fit hn hn48 hz) (slots_apart n)) fun t ⟨S, O, R⟩ =>
    ⟨W₁.of_rest R (by decide), fun x hx => by rw [S x hx, U.other _ (slots_r12 n x hx)], by rw [← U.mem]; exact O,
      (U.rest (by decide)).trans (R.mono (by decide))⟩

/-- The saves leave the modulus as it was. -/
theorem save_modulus {s t : State} {base : Addr} {size n : Nat} (E : Pow.Entry s base size)
    (hz : contextBytes n ≤ size) (O : Outs base (Pow.words (slots n)) s.mem t.mem) :
    val32 t.mem base (slot n 0) (2 * n) = val32 s.mem base (slot n 0) (2 * n) :=
  O.val32 (fun r hr => .inl (by have := slots_words r hr; simp only [resS, slot, stride] at *; omega_arith))
    (by have := E.nowrap; simp only [contextBytes, slot, stride] at *; omega_arith)

theorem body_ok {s : State} {base : Addr} {size n m : Nat} (E : Pow.Entry s base size)
    (hz : contextBytes n ≤ size) (hn : 0 < n) (hn48 : n ≤ 48)
    (hv : val32 s.mem base (slot n 0) (2 * n) = m) (hm1 : 1 < m) (hodd : m % 2 = 1) :
    WP isa (body umaal n) s fun t => Context n m base size t ∧
      val32 t.mem base (oneS n) (2 * n) = 1 ∧
      val32 t.mem base (rrS n) (2 * n) = 2 ^ (128 * n) % m ∧
      Outs base (scratch n) s.mem t.mem ∧ (∀ r ∈ preserved, t.gpr r = s.gpr r) ∧
      t.sp = s.sp ∧ t.rd = s.rd ∧ t.wr = s.wr := by
  unfold body
  refine WP.seq (WP.mono (save_ok E hz hn hn48) fun s₂ ⟨W₂, S, O, R⟩ => ?_)
  have V₂ : val32 s₂.mem base (slot n 0) (2 * n) = m := (save_modulus E hz O).trans hv
  refine WP.seq (WP.mono (contextSetup_ok W₂ hn hz
    (by simp only [contextBytes, slot, stride]; omega_arith) (by omega_arith) V₂ hm1 hodd)
    fun s₃ ⟨C, One, RR, O₃, R₃⟩ => ?_)
  refine WP.mono (Pow.loads_ok (slots n) C.ws (slots_fit hn hn48 hz) (slots_r12 n) (slots_nodup n))
    fun t ⟨L, R₄, M⟩ => ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨C.ws.of_rest R₄ (by simp [slots_eq]), C.size_le, C.small, C.n0,
      by rw [M]; exact C.modulus, C.gt_one, by rw [M]; exact C.inverse⟩
  · rw [M]; exact One
  · rw [M]; exact RR
  · rw [M]
    refine (Pow.outs_within O fun r hr => ⟨(resS n, 32), by simp [scratch], (slots_words r hr).1,
      (slots_words r hr).2⟩).trans (O₃.mono ?_)
    intro r hr
    simpa only [scratch, setupRanges, oneS, rrS, tmpS, accS] using List.mem_cons_of_mem (resS n, 32) hr
  · intro r hr
    by_cases h11 : r = .r11
    · subst r
      rw [R₄.gpr _ (by simp [slots_eq]), R₃.gpr _ (by decide), R.gpr _ (by decide)]
    · have hr' : r ∈ (slots n).map (·.1) := by
        simp only [preserved, List.mem_cons, List.not_mem_nil, or_false] at hr
        simp only [slots_eq, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr'
      rw [L x hx, Pow.outs_readW O₃ (fun a ha => by
          have := slots_words (x.2, 4) (List.mem_map_of_mem (f := fun x => (x.2, 4)) hx)
          simp only [setupRanges, List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl | rfl | rfl | rfl <;>
            simp only [resS, slot, stride] at * <;> omega_arith)
        (by have := (slots_fit hn hn48 hz) x hx; have := E.nowrap; omega_arith), S x hx]
  · rw [R₄.sp, R₃.sp, R.sp]
  · rw [R₄.rd, R₃.rd, R.rd]
  · rw [R₄.wr, R₃.wr, R.wr]

/-- Internal form of the contract, retaining the word-level output facts.
Its time may depend on the working space's address and on the modulus, some
of whose bits choose where the setup's doublings start (`rSquared`). -/
def setupK (n : Nat) : Contract isa where
  pre s :=
    let base := State.addr (s.gpr .r0)
    let M := val32 s.mem base (modS n) (2 * n)
    s.rd = [] ∧ s.wr = [⟨base, (s.gpr .r1).toNat * 8⟩] ∧
      (s.gpr .r0).toNat + (s.gpr .r1).toNat * 8 ≤ 2 ^ 32 ∧
      contextBytes n ≤ (s.gpr .r1).toNat * 8 ∧ M % 2 = 1 ∧ 1 < M
  post s t :=
    let base := State.addr (s.gpr .r0)
    let M := val32 s.mem base (modS n) (2 * n)
    (M * w32 t.mem base invO + 1) % 2 ^ 16 = 0 ∧
      val32 t.mem base (oneS n) (2 * n) = 1 ∧
      val32 t.mem base (rrS n) (2 * n) = 2 ^ (128 * n) % M ∧
      Outs base (scratch n) s.mem t.mem
  pub s t := s.gpr .r0 = t.gpr .r0 ∧
    val32 s.mem (State.addr (s.gpr .r0)) (modS n) (2 * n) = val32 t.mem (State.addr (t.gpr .r0)) (modS n) (2 * n)

theorem setupK_correct {n : Nat} (hn : 0 < n) (hn48 : n ≤ 48) (s : State) (h : (setupK n).pre s) :
    ∃ tr t, Exec isa (body umaal n) s tr t ∧ abiPreserved s t ∧ (setupK n).post s t := by
  obtain ⟨-, hwr, hnw, hz, ho, hm⟩ := h
  have E : Pow.Entry s (State.addr (s.gpr .r0)) ((s.gpr .r1).toNat * 8) :=
    ⟨rfl, ⟨_, Nat.le_refl _, by omega_arith, by rw [hwr]; exact List.mem_singleton_self _⟩,
      by rw [VG.Proof.X25519.Arm.addr_toNat]; exact hnw⟩
  obtain ⟨tr, t, Ex, C, One, RR, O, P, SP, -, -⟩ := body_ok E hz hn hn48 rfl hm ho
  exact ⟨tr, t, Ex, ⟨P, SP⟩, C.inverse, One, RR, O⟩

/-- The working space's base, the same in two runs. -/
theorem agreeBase {s₁ s₂ : State} {base : Addr} {size₁ size₂ : Nat} (h₁ : Ws s₁ base size₁) (h₂ : Ws s₂ base size₂) :
    VG.Arm.Taint.Agree (wsT false) s₁ s₂ :=
  Taint.agree_ofRegs fun r hr => by
    simp only [wsRegs, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hr
    subst r
    exact BitVec.eq_of_toNat_eq (by rw [h₁.wb_toNat, h₂.wb_toNat])

theorem save_relCT (n : Nat) :
    RelCT isa (VG.Arm.Taint.Agree (Taint.ofRegs [.r0])) (.block (save n)) (VG.Arm.Taint.Agree (wsT false)) := by
  obtain ⟨h, H⟩ : ∃ h, (VG.Taint.check taintU (Taint.ofRegs [.r0]) (.block (save 1)) h).map
      (taintU.le (wsT false)) = some true := ⟨_, by taint_decide⟩
  exact erased_relCT h (by simp only [save, slots_eq]; rfl) (Taint.noBase_ofRegs _) H

theorem restore_relCT (n : Nat) :
    RelCT isa (VG.Arm.Taint.Agree (wsT false)) (.block (restore n)) (fun _ _ => True) := by
  obtain ⟨h, H⟩ : ∃ h, (VG.Taint.check taintU (wsT false) (.block (restore 1)) h).map
      (taintU.le (Taint.ofRegs [])) = some true := ⟨_, by taint_decide⟩
  exact (erased_relCT h (by simp only [restore, slots_eq]; rfl) (wsT_noBase _) H).mono (fun _ _ h => h)
    fun _ _ _ => trivial

/-- Where the doublings start, and what follows, in two runs with the same
modulus: each test reads the same bit in both. -/
theorem start_trace {base : Addr} {size₁ size₂ n m : Nat} (h128 : 128 * n < 2 ^ 16) :
    ∀ (ks : List Nat) {s₁ s₂ : State}, (∀ k ∈ ks, 0 < k) → Dyn.Context n m base size₁ s₁ →
      Dyn.Context n m base size₂ s₂ → SameTrace isa (.seq (start n ks) (raise umaal n)) s₁ s₂
  | [], _, _, _, c₁, c₂ =>
    SameTrace.of_relCT (RelCT.seq (fromOne_relCT n) (raise_relCT n)) (agreeBase c₁.ws c₂.ws)
  | k :: ks, s₁, s₂, hk, c₁, c₂ => by
    have hw : 2 * n - k < 2 * n := by have k0 := hk k List.mem_cons_self; have n0 := c₁.n0; omega_arith
    rw [start]
    refine SameTrace.assoc_left (SameTrace.seq (SameTrace.of_relCT (topTest_relCT n _) (agreeBase c₁.ws c₂.ws))
      (topTest_ok c₁ hw) (topTest_ok c₂ hw) fun x₁ x₂ ⟨z₁, M₁, R₁⟩ ⟨z₂, M₂, R₂⟩ => ?_)
    obtain d₁ := c₁.after_test M₁ R₁
    obtain d₂ := c₂.after_test M₂ R₂
    refine SameTrace.seq_ite (by rw [VG.Proof.X25519.Arm.eval_ne, VG.Proof.X25519.Arm.eval_ne, z₁, z₂])
      (fun _ => SameTrace.of_relCT (RelCT.seq (fromTop_relCT n _) (raise_relCT n)) (agreeBase d₁.ws d₂.ws))
      (fun _ => start_trace h128 ks (fun k hk' => hk k (List.mem_cons_of_mem _ hk')) d₁ d₂)

/-- Two runs from the same working space, with the same modulus, leak the
same trace: some of its bits choose where the doublings start (`rSquared`),
and every other address and branch is public. -/
theorem body_trace {s₁ s₂ : State} {base : Addr} {size₁ size₂ n m : Nat}
    (E₁ : Pow.Entry s₁ base size₁) (E₂ : Pow.Entry s₂ base size₂)
    (hz₁ : contextBytes n ≤ size₁) (hz₂ : contextBytes n ≤ size₂) (hn : 0 < n) (hn48 : n ≤ 48)
    (hv₁ : val32 s₁.mem base (slot n 0) (2 * n) = m) (hv₂ : val32 s₂.mem base (slot n 0) (2 * n) = m)
    (hm1 : 1 < m) (hodd : m % 2 = 1) :
    SameTrace isa (body umaal n) s₁ s₂ := by
  have h16 : contextBytes n < 2 ^ 16 := by simp only [contextBytes, slot, stride]; omega_arith
  have R0 : s₁.gpr .r0 = s₂.gpr .r0 := by
    apply BitVec.eq_of_toNat_eq
    have H := congrArg BitVec.toNat (E₁.wb.trans E₂.wb.symm)
    simpa only [VG.Proof.X25519.Arm.addr_toNat] using H
  unfold body
  refine SameTrace.seq (SameTrace.of_relCT (save_relCT n) (Taint.agree_ofRegs fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; exact R0))
    (save_ok E₁ hz₁ hn hn48) (save_ok E₂ hz₂ hn hn48) fun u₁ u₂ ⟨W₁, _, O₁, _⟩ ⟨W₂, _, O₂, _⟩ => ?_
  obtain V₁ := (save_modulus E₁ hz₁ O₁).trans hv₁
  obtain V₂ := (save_modulus E₂ hz₂ O₂).trans hv₂
  refine SameTrace.seq ?_ (contextSetup_ok (umaal := umaal) W₁ hn hz₁ h16 (by omega_arith) V₁ hm1 hodd)
    (contextSetup_ok (umaal := umaal) W₂ hn hz₂ h16 (by omega_arith) V₂ hm1 hodd) fun v₁ v₂ ⟨C₁, _⟩ ⟨C₂, _⟩ =>
      SameTrace.of_relCT (restore_relCT n) (agreeBase C₁.ws C₂.ws)
  unfold contextSetup
  refine SameTrace.assoc (SameTrace.seq (SameTrace.of_relCT (setupHead_relCT n) (agreeBase W₁ W₂))
    (setupHead_ok W₁ hn hz₁ h16 V₁ hm1 hodd) (setupHead_ok W₂ hn hz₂ h16 V₂ hm1 hodd)
    fun t₁ t₂ ⟨c₁, _⟩ ⟨c₂, _⟩ => ?_)
  unfold rSquared
  exact start_trace (by omega_arith) tops (by decide) c₁ c₂

theorem setupK_ct (n : Nat) (hn : 0 < n) (hn48 : n ≤ 48) :
    ConstantTime isa (setupK n).pre (setupK n).pub (body umaal n) := by
  refine SameTrace.constantTime fun s₁ s₂ h₁ h₂ ⟨e0, em⟩ => ?_
  have E : ∀ {s : State}, (setupK n).pre s → Pow.Entry s (State.addr (s.gpr .r0)) ((s.gpr .r1).toNat * 8) :=
    fun {s} H => ⟨rfl, ⟨_, Nat.le_refl _, by have := H.2.2.1; omega_arith, by rw [H.2.1]; exact List.mem_singleton_self _⟩,
      by rw [VG.Proof.X25519.Arm.addr_toNat]; exact H.2.2.1⟩
  have E₂ : Pow.Entry s₂ (State.addr (s₁.gpr .r0)) ((s₂.gpr .r1).toNat * 8) := by rw [e0]; exact E h₂
  rw [← e0] at em
  exact body_trace (E h₁) E₂ h₁.2.2.2.1 h₂.2.2.2.1 hn hn48 rfl em.symm h₁.2.2.2.2.2 h₁.2.2.2.2.1

end VG.Proof.Dsa.Arm.Context

end

end

/-! ### `Mont.Arm.Dyn.Exponent`, which this module and modules that import it used -/

section

/-!
# Runtime-modulus Montgomery arithmetic on 32-bit ARM: exponentiation

`exponentiateP n expWords` (`Impl/Dsa/Arm/Pow.lean`) writes `[slot 9] = [slot 8]^[slot 11] mod m`
(`exponentiateP_ok`), from one in slot 6 and `R² mod m` in slot 7, by windows
of four bits: the table of the base's sixteen powers, encoded (`table_ok`),
then `8 expWords` windows from the top (`windowStep_ok`; `lr` holds the
window's position), each of which raises the result to its sixteenth power
(`squareFour_ok`) and multiplies it by the power that the exponent's four bits
there choose; then the result is decoded (`lastC_ok`). The windows are a
function that every length of exponent shares (`windowsCall_ok`).
-/

@[expose] public section

namespace VG.Proof.Mont.Arm.Dyn

open VG VG.Arm VG.Impl.Mont VG.Impl.Mont.Arm VG.Impl.Mont.Arm.Dynamic VG.Proof.Mont VG.Proof.Mont.Arm
open VG.Proof.X25519.Arm (Rest Upd Mupd Fupd wp_mov wp_movw wp_ldr wp_str wp_subs wp_dp wp_cmp op2_imm op2_reg dpVal)

variable {umaal : Bool}

/-- A context, after a register but `r12` changed. -/
theorem Context.of_upd {n size m : Nat} {base : Addr} {s t : State} {d : Reg} {v : BitVec 32}
    (h : Context n m base size s) (u : Upd s t d v) (hd : d ≠ .r12) : Context n m base size t :=
  ⟨h.ws.of_upd u hd, h.size_le, h.small, h.n0, by rw [u.mem]; exact h.modulus, h.gt_one,
    by rw [u.mem]; exact h.inverse⟩

/-- The first `k` entries of the table: the powers of `a`, encoded. -/
def Tab (n m a k : Nat) (base : Addr) (mem : Mem) : Prop :=
  ∀ j < k, val32 mem base (slot n (12 + j)) (2 * n) = a ^ j * 2 ^ (64 * n) % m

/-! ## The table -/

/-- `d = r12 + k`, alone. -/
theorem ptr_ok {s : State} {d : Reg} {k : Nat} (hd : d ≠ .r12) (hk : k < 2 ^ 16) :
    WP isa (.block (ptr d k)) s fun t => Upd s t d (s.gpr .r12 + BitVec.ofNat 32 k) := by
  have h := wp_ptr (is := []) (s := s) (Q := fun t => Upd s t d (s.gpr .r12 + BitVec.ofNat 32 k)) hd hk
    fun _ u => WP.block_nil u
  rwa [List.append_nil] at h

/-! ## Copies and products by calls

`copyS` copies a slot into another, `montCall` calls `vg_dsa_mul_{n}` on the result's and the
product's slots, and `mulC n o a b` copies `[a]` and `[b]` into those, calls it, and copies the
result into `[o]` (`context_mulC_ok`), as `mul` would compute it in place; it changes those two
slots too, which the tables' products leave unused. -/

/-- `[slot o] = [slot a]`. -/
theorem copyS_ok {n size m o a : Nat} {base : Addr} {s : State} (h : Context n m base size s)
    (ho : 6 ≤ o ∧ o < 30) (ha : a < 30) (hoa : a ≠ o) :
    WP isa (copyS n (slot n o) (slot n a)) s fun t => Context n m base size t ∧
      val32 t.mem base (slot n o) (2 * n) = val32 s.mem base (slot n a) (2 * n) ∧
      Outside base (slot n o) (8 * n) s.mem t.mem ∧ Rest [.r5, .r9, .r10, .lr] s t ∧
      ∀ i k, i < 30 → k ≤ 2 * n → i ≠ o → val32 t.mem base (slot n i) k = val32 s.mem base (slot n i) k := by
  have sm := h.small
  have sz := h.size_le
  have n0 := h.n0
  have st : stride n = 8 * n + 8 := rfl
  have bo := slot_bound (n := n) ho.2
  have ba := slot_bound (n := n) ha
  have sep := slot_sep (n := n) hoa
  unfold copyS
  refine WP.seq (WP.mono (ptr_ok (d := .lr) (by decide) (by omega_using [bo, sm])) fun s₁ u₁ => ?_)
  refine WP.mono (copyOut_ok (h.ws.of_upd u₁ (by decide)) (k := 2 * n) (src := slot n a) (dst := slot n o)
    (by rw [u₁.gpr, u₁.other _ (by decide)]) (by omega_using [n0]) (by omega_using [ba, sz, st])
    (by omega_using [bo, sz, st]) (by omega_using [ba, sm, st]) (by omega_using [bo, sm, st])
    (by omega_using [sep, st])) fun t ⟨w, V, O, _, R⟩ => ?_
  rw [show 4 * (2 * n) = 8 * n by omega_using [], u₁.mem] at O
  rw [u₁.mem] at V
  exact ⟨h.of_slot w O ho.1, V, O, (u₁.rest (by decide)).trans R, fun i k hi hk hio =>
    slot_outside O (by omega_using [st]) hio (by omega_using [hk, st]) hi sm⟩

/-- What a product by a call keeps: every register but `lr` and `r0`–`r10`; the memory outside what
an exponentiation, or with the second base's and exponent's slots a product of two powers, may
change; and every slot but the product's, the result's, the product slot's, the temporary and the
accumulator. -/
structure OpKeepC (n : Nat) (base : Addr) (o : Nat) (s t : State) : Prop where
  rest : Rest (.lr :: dclob) s t
  mem : Outs base (exponentRanges2 n) s.mem t.mem
  mem1 : o < 28 → Outs base (exponentRanges n) s.mem t.mem
  val : ∀ i k, i < 30 → k ≤ 2 * n → i ≠ o → i ≠ 9 → i ≠ 10 → i ≠ 1 → (6 ≤ i ∨ i = 0) →
    val32 t.mem base (slot n i) k = val32 s.mem base (slot n i) k

/-- A call of code that returns to where it was called from. -/
theorem wp_callRaw {nm : String} {c : Prog isa} {s : State} {Q : State → Prop}
    (h : WP isa c s.callEntry fun t => t.gpr .lr = s.callEntry.gpr .lr ∧ Q t) : WP isa (.call nm c) s Q := by
  obtain ⟨tr, t, he, hl, hq⟩ := h
  exact ⟨_, t, .call (call_callEntry s) he (by show (if _ then _ else _) = _; rw [ite_eq_left hl]), hq⟩

/-- `[slot 9] = [slot 9] [slot 10] / R mod m`. -/
theorem montCall_ok {n size m : Nat} {base : Addr} {s : State} (h : Context n m base size s)
    (hB : val32 s.mem base (slot n 10) (2 * n) < m) :
    WP isa (montCall umaal n) s fun t =>
      Context n m base size t ∧ Outs base (opRanges n 9) s.mem t.mem ∧ Rest (.lr :: dclob) s t ∧
      val32 t.mem base (slot n 9) (2 * n) < m ∧
      val32 t.mem base (slot n 9) (2 * n) * 2 ^ (64 * n) % m =
        val32 s.mem base (slot n 9) (2 * n) * val32 s.mem base (slot n 10) (2 * n) % m ∧
      t.gpr .r0 = t.gpr .r12 := by
  unfold montCall
  refine WP.seq (wp_mov (op2_reg s .r12) fun s₅ u₅ => WP.block_nil ?_)
  have c₅ := h.of_upd u₅ (by decide)
  refine WP.seq (wp_callRaw ?_)
  unfold mulFn
  refine WP.seq (wp_mov (op2_reg s₅.callEntry .r0) fun s₆ u₆ => WP.block_nil ?_)
  have b₆ : s₆.gpr .r12 = s₅.gpr .r12 := by
    rw [u₆.gpr, State.callEntry_gpr _ (by decide), u₅.gpr, u₅.other _ (by decide)]
  have mem₆ : s₆.mem = s.mem := by rw [u₆.mem, State.callEntry_mem, u₅.mem]
  have c₆ : Context n m base size s₆ :=
    ⟨⟨by rw [b₆]; exact c₅.ws.wb, by rw [u₆.wr, State.callEntry_wr]; exact c₅.ws.wr, c₅.ws.nowrap⟩,
      c₅.size_le, c₅.small, c₅.n0, by rw [mem₆]; exact h.modulus, c₅.gt_one, by rw [mem₆]; exact h.inverse⟩
  refine WP.seq (WP.mono (context_mul_ok c₆ (o := 9) (a := 9) (b := 10) (by decide) (by decide) (by decide)
    (by rw [mem₆]; exact hB)) fun t₀ ⟨c₀, K₀, lt₀, V₀⟩ =>
      wp_mov (op2_reg t₀ .r12) fun t' u' => WP.block_nil ⟨?_, ?_⟩)
  · rw [u'.other _ (by decide), K₀.rest.gpr _ (by decide), u₆.other _ (by decide)]
  refine wp_mov (op2_reg t' .r0) fun t w => WP.block_nil ?_
  have bt : t.gpr .r12 = t₀.gpr .r12 := by rw [w.gpr, u'.gpr]
  have mt : t.mem = t₀.mem := by rw [w.mem, u'.mem]
  have K := K₀.mem
  rw [mem₆] at K V₀
  refine ⟨⟨⟨by rw [bt]; exact c₀.ws.wb, by rw [w.wr, u'.wr]; exact c₀.ws.wr, c₀.ws.nowrap⟩, c₀.size_le, c₀.small,
    c₀.n0, by rw [mt]; exact c₀.modulus, c₀.gt_one, by rw [mt]; exact c₀.inverse⟩, by rw [mt]; exact K,
    ⟨fun r hr => ?_, ?_, ?_, ?_⟩, by rw [mt]; exact lt₀, by rw [mt]; exact V₀,
    by rw [w.gpr, w.other _ (by decide)]⟩
  · have H : r = .r11 ∨ r = .r12 := by revert hr; cases r <;> decide
    rcases H with rfl | rfl
    · rw [w.other _ (by decide), u'.other _ (by decide), K₀.rest.gpr _ (by decide), u₆.other _ (by decide),
        State.callEntry_gpr _ (by decide), u₅.other _ (by decide)]
    · rw [bt, K₀.rest.gpr _ (by decide), b₆, u₅.other _ (by decide)]
  · rw [w.rd, u'.rd, K₀.rest.rd, u₆.rd, State.callEntry_rd, u₅.rd]
  · rw [w.wr, u'.wr, K₀.rest.wr, u₆.wr, State.callEntry_wr, u₅.wr]
  · rw [w.sp, u'.sp, K₀.rest.sp, u₆.sp, State.callEntry_sp, u₅.sp]

theorem context_mulC_ok {n size m o a b : Nat} {base : Addr} {s : State} (h : Context n m base size s)
    (ho : 8 ≤ o ∧ o < 30 ∧ o ≠ 9) (ha : 6 ≤ a ∧ a < 30) (hb : 6 ≤ b ∧ b < 30)
    (ha' : a ≠ 9 ∧ a ≠ 10) (hb' : b ≠ 9 ∧ b ≠ 10)
    (hB : val32 s.mem base (slot n b) (2 * n) < m) :
    WP isa (mulC umaal n (slot n o) (slot n a) (slot n b)) s fun t =>
      Context n m base size t ∧ OpKeepC n base o s t ∧
      val32 t.mem base (slot n o) (2 * n) < m ∧
      val32 t.mem base (slot n o) (2 * n) * 2 ^ (64 * n) % m =
        val32 s.mem base (slot n a) (2 * n) * val32 s.mem base (slot n b) (2 * n) % m := by
  have st : 8 * n ≤ stride n := by simp only [stride]; omega_using []
  have nw' : base.toNat + contextBytes n ≤ 2 ^ 32 := by have := h.ws.nowrap; have := h.size_le; omega_arith
  unfold mulC
  refine WP.seq (WP.mono (copyS_ok h (o := 9) (by decide) ha.2 ha'.1) fun s₁ ⟨c₁, V₁, O₁, R₁, M₁⟩ => ?_)
  refine WP.seq (WP.mono (copyS_ok c₁ (o := 10) (by decide) hb.2 hb'.2) fun s₂ ⟨c₂, V₂, O₂, R₂, M₂⟩ => ?_)
  have A : val32 s₂.mem base (slot n 9) (2 * n) = val32 s.mem base (slot n a) (2 * n) := by
    rw [M₂ 9 _ (by decide) (Nat.le_refl _) (by decide), V₁]
  have B : val32 s₂.mem base (slot n 10) (2 * n) = val32 s.mem base (slot n b) (2 * n) := by
    rw [V₂, M₁ b _ hb.2 (Nat.le_refl _) hb'.1]
  refine WP.seq (WP.mono (montCall_ok c₂ (by rw [B]; exact hB)) fun s₃ ⟨c₃, K₃, R₃, lt₃, V₃, _⟩ => ?_)
  refine WP.mono (copyS_ok c₃ (o := o) ⟨by omega_using [ho], ho.2.1⟩ (a := 9) (by decide) (Ne.symm ho.2.2))
    fun t ⟨ct, Vt, Ot, Rt, Mt⟩ => ⟨ct, ⟨?_, ?_, fun h28 => ?_, ?_⟩, by rw [Vt]; exact lt₃, by rw [Vt, V₃, A, B]⟩
  · exact (((R₁.mono (by decide)).trans (R₂.mono (by decide))).trans R₃).trans (Rt.mono (by decide))
  · exact (((exponentRanges2_of O₁ (by decide) (by decide) st).trans
      (exponentRanges2_of O₂ (by decide) (by decide) st)).trans (exponentRanges2_op K₃ (by decide) (by decide))).trans
      (exponentRanges2_of Ot ho.1 ho.2.1 st)
  · exact (((exponentRanges_of O₁ (by decide) (by decide) st).trans
      (exponentRanges_of O₂ (by decide) (by decide) st)).trans (exponentRanges_op K₃ (by decide) (by decide))).trans
      (exponentRanges_of Ot ho.1 h28 st)
  · intro i k hi hk hio h9 h10 h1 h6
    rw [Mt i k hi hk hio, slot_val32 K₃ hi hk h9 h1 h6 nw', M₂ i k hi hk h10, M₁ i k hi hk h9]

/-- `[slot 9] / R mod m` into slot 9, from one in slot 6. -/
theorem lastC_ok {n size m x : Nat} {base : Addr} {s : State} (h : Context n m base size s)
    (hone : val32 s.mem base (slot n 6) (2 * n) = 1)
    (hx : val32 s.mem base (slot n 9) (2 * n) = x * 2 ^ (64 * n) % m) :
    WP isa (lastC umaal n) s fun t => Context n m base size t ∧
      val32 t.mem base (slot n 9) (2 * n) = x % m ∧
      Outs base (exponentRanges n) s.mem t.mem ∧ Rest (.lr :: dclob) s t ∧ t.gpr .r0 = t.gpr .r12 ∧
      ∀ i k, i < 30 → k ≤ 2 * n → i ≠ 9 → i ≠ 10 → 6 ≤ i →
        val32 t.mem base (slot n i) k = val32 s.mem base (slot n i) k := by
  obtain nw' : base.toNat + contextBytes n ≤ 2 ^ 32 := by have a := h.ws.nowrap; have b := h.size_le; omega_using [a, b]
  have st : 8 * n ≤ stride n := by simp only [stride]; omega_using []
  unfold lastC
  refine WP.seq (WP.mono (copyS_ok h (o := 10) (a := 6) (by decide) (by decide) (by decide))
    fun s₁ ⟨c₁, V₁, O₁, R₁, M₁⟩ => ?_)
  rw [hone] at V₁
  refine WP.mono (montCall_ok c₁ (by rw [V₁]; exact h.gt_one)) fun t ⟨ct, Kt, Rt, ltt, Vt, r0⟩ => ⟨ct, ?_, ?_, ?_, r0, fun i k hi hk h9 h10 h6 => by
    rw [slot_val32 Kt hi hk h9 (by omega_using [h6]) (.inl h6) nw', M₁ i k hi hk h10]⟩
  · have v := VG.Proof.Dsa.mont_decode (A := val32 s₁.mem base (slot n 9) (2 * n))
      (out := val32 t.mem base (slot n 9) (2 * n)) (a := x) h.coprime
      (by rw [M₁ 9 _ (by decide) (Nat.le_refl _) (by decide), hx, Nat.mod_mod]) (by rw [Vt, V₁])
    rwa [Nat.mod_eq_of_lt ltt] at v
  · exact (exponentRanges_of O₁ (by decide) (by decide) st).trans (exponentRanges_op Kt (by decide) (by decide))
  · exact (R₁.mono (by decide)).trans Rt

/-! ## The table's entries -/

/-- The invariant of the table's loop after `i` entries. -/
structure TabInv (n m a size expWords : Nat) (base : Addr) (s : State) (i : Nat) (u : State) : Prop where
  ctx : Context n m base size u
  tab : Tab n m a i base u.mem
  cur : val32 u.mem base (slot n 10) (2 * n) = a ^ i * 2 ^ (64 * n) % m
  bas : val32 u.mem base (slot n 8) (2 * n) = a * 2 ^ (64 * n) % m
  exp : val32 u.mem base (slot n 11) expWords = val32 s.mem base (slot n 11) expWords
  lr : u.gpr .lr = u.gpr .r12 + BitVec.ofNat 32 (slot n (12 + i))
  mem : Outs base (exponentRanges n) s.mem u.mem
  rest : Rest (.lr :: dclob) s u

theorem tableStep_ok {n m a size expWords i : Nat} {base : Addr} {s u : State} (hen : expWords ≤ 2 * n)
    (I : TabInv n m a size expWords base s i u) (hi : i < 16) :
    WP isa (tableStep umaal n) u fun t =>
      TabInv n m a size expWords base s (i + 1) t ∧ t.z = decide (i + 1 = 16) := by
  have h := I.ctx
  have sz := h.size_le
  have sm := h.small
  have hn := h.n0
  have nw := h.ws.nowrap
  obtain hm0 : 0 < m := by have := h.gt_one; omega_arith
  obtain nw' : base.toNat + contextBytes n ≤ 2 ^ 32 := by omega_arith
  obtain b10 := slot_bound (n := n) (i := 10) (by decide)
  obtain bi := slot_bound (n := n) (i := 12 + i) (by omega_arith)
  obtain li := slot_le (n := n) (i := 10) (j := 12 + i) (by omega_arith)
  obtain st : stride n = 8 * n + 8 := rfl
  unfold tableStep
  refine WP.seq (WP.mono (copyOut_ok h.ws (k := 2 * n) (src := slot n 10) (dst := slot n (12 + i)) I.lr
    (by omega_arith) (by omega_arith) (by omega_arith) (by omega_arith) (by omega_arith)
    (.inl (by omega_arith))) fun u₁ ⟨w₁, V₁, O₁, p₁, R₁⟩ => ?_)
  rw [show 4 * (2 * n) = 8 * n by omega_arith] at O₁ p₁
  obtain c₁ := h.of_slot w₁ O₁ (by omega_arith)
  obtain cur₁ : val32 u₁.mem base (slot n 10) (2 * n) = a ^ i * 2 ^ (64 * n) % m := by
    rw [slot_outside O₁ (by omega_arith) (by omega_arith) (by omega_arith) (by decide) sm]; exact I.cur
  obtain bas₁ : val32 u₁.mem base (slot n 8) (2 * n) = a * 2 ^ (64 * n) % m := by
    rw [slot_outside O₁ (by omega_arith) (by omega_arith) (by omega_arith) (by decide) sm]; exact I.bas
  obtain exp₁ : val32 u₁.mem base (slot n 11) expWords = val32 s.mem base (slot n 11) expWords := by
    rw [slot_outside O₁ (by omega_arith) (by omega_arith) (by omega_arith) (by decide) sm]; exact I.exp
  obtain tab₁ : Tab n m a (i + 1) base u₁.mem := fun j hj => by
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h' | h'
    · rw [slot_outside O₁ (by omega_arith) (by omega_arith) (by omega_arith) (by omega_arith) sm]; exact I.tab j h'
    · rw [h', V₁]; exact I.cur
  refine WP.seq (WP.mono (context_mul_ok c₁ (o := 10) (a := 10) (b := 8) (by decide) (by decide) (by decide)
    (by rw [bas₁]; exact Nat.mod_lt _ hm0)) fun u₂ ⟨c₂, K₂, lt₂, V₂⟩ => ?_)
  obtain cur₂ : val32 u₂.mem base (slot n 10) (2 * n) = a ^ (i + 1) * 2 ^ (64 * n) % m := by
    obtain v := VG.Proof.Dsa.mont_product h.coprime (a := a ^ i) (b := a)
      (by rw [cur₁, Nat.mod_mod]) (by rw [bas₁, Nat.mod_mod]) V₂
    rwa [Nat.mod_eq_of_lt lt₂, ← Nat.pow_succ] at v
  obtain bas₂ : val32 u₂.mem base (slot n 8) (2 * n) = a * 2 ^ (64 * n) % m := by
    rw [K₂.val32 (by decide) (Nat.le_refl _) (by decide) (by decide) (.inl (by decide)) nw', bas₁]
  obtain exp₂ : val32 u₂.mem base (slot n 11) expWords = val32 s.mem base (slot n 11) expWords := by
    rw [K₂.val32 (by decide) hen (by decide) (by decide) (.inl (by decide)) nw', exp₁]
  obtain tab₂ : Tab n m a (i + 1) base u₂.mem := fun j hj => by
    rw [K₂.val32 (by omega_arith) (Nat.le_refl _) (by omega_arith) (by omega_arith) (.inl (by omega_arith)) nw']
    exact tab₁ j hj
  obtain b28 := slot_bound (n := n) (i := 28) (by decide)
  refine wp_bump (by decide) fun u₃ v₃ => wp_ptr (d := .r10) (by decide) (by show slot n 28 < _; omega_arith)
    fun u₄ v₄ => wp_cmp (op2_reg _ _) fun t f z => WP.block_nil ?_
  obtain e₂ : u₂.gpr .r12 = u.gpr .r12 := by rw [K₂.rest.gpr _ (by decide), R₁.gpr _ (by decide)]
  obtain e12 : t.gpr .r12 = u.gpr .r12 := by
    rw [f.gpr, v₄.other _ (by decide), v₃.other _ (by decide), e₂]
  obtain lr₄ : u₄.gpr .lr = u.gpr .r12 + BitVec.ofNat 32 (slot n (12 + (i + 1))) := by
    rw [v₄.other _ (by decide), v₃.gpr, K₂.rest.gpr _ (by decide), p₁, Offset.add_add]
    refine congrArg (fun k => u.gpr .r12 + BitVec.ofNat 32 k) ?_
    rw [show 12 + (i + 1) = 12 + i + 1 from rfl, slot_succ]; omega_arith
  obtain mt : t.mem = u₂.mem := by rw [f.mem, v₄.mem, v₃.mem]
  obtain c₄ := (c₂.of_upd v₃ (by decide)).of_upd v₄ (by decide)
  refine ⟨⟨⟨c₄.ws.of_fupd f, c₄.size_le, c₄.small, c₄.n0, by rw [f.mem]; exact c₄.modulus, c₄.gt_one,
    by rw [f.mem]; exact c₄.inverse⟩, ?_, ?_, ?_, ?_, by rw [e12, f.gpr]; exact lr₄, ?_, ?_⟩, ?_⟩
  · rw [mt]; exact tab₂
  · rw [mt]; exact cur₂
  · rw [mt]; exact bas₂
  · rw [mt]; exact exp₂
  · rw [mt]
    exact (I.mem.trans (exponentRanges_of O₁ (by omega_arith) (by omega_arith) (by omega_arith))).trans
      (exponentRanges_op K₂.mem (by decide) (by decide))
  · exact ((I.rest.trans (R₁.mono (by decide))).trans (K₂.rest.mono (by decide))).trans
      (((v₃.rest (by decide)).trans (v₄.rest (by decide))).trans (f.rest _))
  · obtain b := slot_bound (n := n) (i := 12 + (i + 1)) (by omega_arith)
    rw [z, lr₄, v₄.gpr, v₃.other _ (by decide), e₂, sub_add_add, tabS, cmp_ofNat (by omega_arith) (by show slot n 28 < _; omega_arith)]
    simp only [decide_eq_decide]
    refine ⟨fun e => ?_, fun e => by rw [e]⟩
    rcases Nat.lt_or_ge (i + 1) 16 with hlt | hge
    · have := slot_le (n := n) (i := 12 + (i + 1)) (j := 12 + 16) (by omega_arith)
      omega_arith
    · omega_arith

/-- The table's sixteen entries are the powers of the base in slot 8, encoded;
the exponent is kept. -/
theorem table_ok {n size m expWords : Nat} {base : Addr} {s : State} (h : Context n m base size s)
    (hen : expWords ≤ 2 * n) (hone : val32 s.mem base (slot n 6) (2 * n) = 1)
    (hr2 : val32 s.mem base (slot n 7) (2 * n) = 2 ^ (128 * n) % m) :
    WP isa (table umaal n) s fun t => Context n m base size t ∧
      Tab n m (val32 s.mem base (slot n 8) (2 * n)) 16 base t.mem ∧
      val32 t.mem base (slot n 11) expWords = val32 s.mem base (slot n 11) expWords ∧
      Outs base (exponentRanges n) s.mem t.mem ∧ Rest (.lr :: dclob) s t := by
  obtain hm0 : 0 < m := by have := h.gt_one; omega_arith
  have sm := h.small
  obtain b12 := slot_bound (n := n) (i := 12) (by decide)
  unfold table
  refine WP.seq (WP.mono (context_mulC_ok h (o := 8) (a := 8) (b := 7) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by rw [hr2]; exact Nat.mod_lt _ hm0)) fun s₁ ⟨c₁, K₁, lt₁, V₁⟩ => ?_)
  obtain B₁ : val32 s₁.mem base (slot n 8) (2 * n) = val32 s.mem base (slot n 8) (2 * n) * 2 ^ (64 * n) % m :=
    mont_encode h.coprime lt₁ (by rw [V₁, hr2])
  obtain one₁ := (K₁.val 6 (2 * n) (by decide) (Nat.le_refl _) (by decide) (by decide) (by decide) (by decide)
    (.inl (by decide))).trans hone
  obtain rr₁ := (K₁.val 7 (2 * n) (by decide) (Nat.le_refl _) (by decide) (by decide) (by decide) (by decide)
    (.inl (by decide))).trans hr2
  refine WP.seq (WP.mono (context_mulC_ok c₁ (o := 10) (a := 7) (b := 6) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by rw [one₁]; exact h.gt_one)) fun s₂ ⟨c₂, K₂, lt₂, V₂⟩ => ?_)
  obtain Y₂ : val32 s₂.mem base (slot n 10) (2 * n) = 2 ^ (64 * n) % m :=
    mont_one h.coprime lt₂ (by rw [V₂, one₁, rr₁, Nat.mul_one, Nat.mod_mod])
  obtain B₂ := (K₂.val 8 (2 * n) (by decide) (Nat.le_refl _) (by decide) (by decide) (by decide) (by decide)
    (.inl (by decide))).trans B₁
  obtain E₂ := (K₂.val 11 expWords (by decide) hen (by decide) (by decide) (by decide) (by decide)
    (.inl (by decide))).trans (K₁.val 11 expWords (by decide) hen (by decide) (by decide) (by decide) (by decide)
    (.inl (by decide)))
  refine WP.seq (WP.mono (ptr_ok (d := .lr) (by decide)
    (by simp only [tabS, Nat.add_zero]; simp only [stride] at b12; omega_using [b12, sm])) fun s₄ u₄ => ?_)
  obtain I0 : TabInv n m (val32 s.mem base (slot n 8) (2 * n)) size expWords base s 0 s₄ := by
    refine ⟨c₂.of_upd u₄ (by decide), fun j hj => absurd hj (Nat.not_lt_zero _), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [u₄.mem, Y₂, Nat.pow_zero, Nat.one_mul]
    · rw [u₄.mem]; exact B₂
    · rw [u₄.mem]; exact E₂
    · rw [u₄.gpr, u₄.other _ (by decide)]; rfl
    · rw [u₄.mem]
      exact (K₁.mem1 (by decide)).trans (K₂.mem1 (by decide))
    · exact (K₁.rest.trans K₂.rest).trans (u₄.rest (by decide))
  refine WP.loop (M := isa) (fun r u => ∃ i, r = 16 - i ∧ i < 16 ∧
      TabInv n m (val32 s.mem base (slot n 8) (2 * n)) size expWords base s i u) ?_ 16 s₄ ⟨0, rfl, by decide, I0⟩
  rintro r u ⟨i, rfl, hi, I⟩
  refine WP.mono (tableStep_ok hen I hi) fun t ⟨I', hz⟩ => ?_
  by_cases hi1 : i + 1 = 16
  · refine .inl ⟨by rw [VG.Proof.X25519.Arm.eval_ne, hz, decide_eq_true hi1]; rfl, I'.ctx, ?_, I'.exp, I'.mem,
      I'.rest⟩
    have T := I'.tab
    rw [hi1] at T
    exact T
  · exact .inr ⟨by rw [VG.Proof.X25519.Arm.eval_ne, hz, decide_eq_false hi1]; rfl, 16 - (i + 1),
      by omega_arith, i + 1, rfl, by omega_arith, I'⟩

/-! ## A window -/

/-- The invariant of a window's squarings after `i` of them, `4 k` squarings
being left before the window. -/
structure SqInv4 (n m y size k : Nat) (base : Addr) (s : State) (i : Nat) (u : State) : Prop where
  ctx : Context n m base size u
  val : val32 u.mem base (slot n 9) (2 * n) = y ^ 2 ^ i * 2 ^ (64 * n) % m
  mem : Outs base (opRanges n 9) s.mem u.mem
  rest : Rest (.lr :: dclob) s u
  lr : u.gpr .lr = BitVec.ofNat 32 (4 * k - i)

/-- What the count's low two bits say. -/
theorem low_two {c : Nat} (hc : c < 2 ^ 32) :
    ((BitVec.ofNat 32 c &&& 3#32) - 0 == 0) = decide (c % 4 = 0) := by
  have e : BitVec.ofNat 32 c &&& 3#32 = BitVec.ofNat 32 (c % 4) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (3#32).toNat = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt (show c % 4 < 2 ^ 32 by omega_arith)]
  rw [e, show ∀ x : BitVec 32, x - 0 = x from BitVec.sub_zero, VG.Proof.X25519.Arm.ofNat_beq_zero (by omega_arith)]

/-- The result to its sixteenth power, and `lr` down by four. -/
theorem squareFour_ok {n size m y k : Nat} {base : Addr} {s : State} (h : Context n m base size s)
    (hk : 0 < k) (hk32 : 4 * k < 2 ^ 32) (hc : s.gpr .lr = BitVec.ofNat 32 (4 * k))
    (hy : val32 s.mem base (slot n 9) (2 * n) = y * 2 ^ (64 * n) % m) :
    WP isa (squareFour umaal n) s fun t => Context n m base size t ∧
      val32 t.mem base (slot n 9) (2 * n) = y ^ 2 ^ 4 * 2 ^ (64 * n) % m ∧
      Outs base (opRanges n 9) s.mem t.mem ∧ Rest (.lr :: dclob) s t ∧
      t.gpr .lr = BitVec.ofNat 32 (4 * (k - 1)) := by
  obtain hm0 : 0 < m := by have := h.gt_one; omega_arith
  unfold squareFour
  have I0 : SqInv4 n m y size k base s 0 s :=
    ⟨h, by rw [hy, Nat.pow_zero, Nat.pow_one], Outs.refl _ _ _, Rest.refl _ _, hc⟩
  refine WP.loop (M := isa) (fun r u => ∃ i, r = 4 - i ∧ i < 4 ∧ SqInv4 n m y size k base s i u) ?_
    4 s ⟨0, rfl, by decide, I0⟩
  rintro r u ⟨i, rfl, hi, I⟩
  have hv : val32 u.mem base (slot n 9) (2 * n) < m := by rw [I.val]; exact Nat.mod_lt _ hm0
  refine WP.seq (WP.mono (context_mul_ok I.ctx (o := 9) (a := 9) (b := 9) (by decide) (by decide) (by decide) hv)
    fun u₁ ⟨c₁, K₁, lt₁, V₁⟩ => ?_)
  refine wp_dp (op2_imm (by decide)) fun x₁ y₁ => wp_dp (op2_imm (by decide)) fun x₂ y₂ =>
    wp_cmp (op2_imm (by decide)) fun u₂ f z₂ => WP.block_nil ?_
  have e : y ^ 2 ^ i * y ^ 2 ^ i = y ^ 2 ^ (i + 1) := by rw [← Nat.pow_add, Nat.pow_succ, Nat.mul_two]
  have lr₁ : x₁.gpr .lr = BitVec.ofNat 32 (4 * k - (i + 1)) := by
    rw [y₁.gpr, dpVal, K₁.rest.gpr .lr (by decide), I.lr]
    exact ofNat_sub_one (by omega_arith) (by omega_arith)
  have m₂ : u₂.mem = u₁.mem := by rw [f.mem, y₂.mem, y₁.mem]
  have c₂ := (c₁.of_upd y₁ (by decide)).of_upd y₂ (by decide)
  have I' : SqInv4 n m y size k base s (i + 1) u₂ := by
    refine ⟨⟨c₂.ws.of_fupd f, c₂.size_le, c₂.small, c₂.n0, by rw [f.mem]; exact c₂.modulus, c₂.gt_one,
      by rw [f.mem]; exact c₂.inverse⟩, ?_, ?_, ?_, ?_⟩
    · obtain v := VG.Proof.Dsa.mont_product h.coprime (a := y ^ 2 ^ i) (b := y ^ 2 ^ i)
        (by rw [I.val, Nat.mod_mod]) (by rw [I.val, Nat.mod_mod]) V₁
      rw [m₂]
      rwa [Nat.mod_eq_of_lt lt₁, e] at v
    · rw [m₂]; exact I.mem.trans K₁.mem
    · exact (I.rest.trans (K₁.rest.mono (by decide))).trans
        (((y₁.rest (by decide)).trans (y₂.rest (by decide))).trans (f.rest _))
    · rw [f.gpr, y₂.other .lr (by decide), lr₁]
  have hz : u₂.z = decide (i + 1 = 4) := by
    rw [z₂, y₂.gpr, dpVal, lr₁]
    refine (low_two (by omega_arith)).trans ?_
    simp only [decide_eq_decide]
    omega_arith
  by_cases hi1 : i + 1 = 4
  · refine .inl ⟨by rw [VG.Proof.X25519.Arm.eval_ne, hz, decide_eq_true hi1]; rfl, I'.ctx, ?_, I'.mem, I'.rest, ?_⟩
    · rw [I'.val, hi1]
    · rw [I'.lr]; exact congrArg _ (by omega_arith)
  · exact .inr ⟨by rw [VG.Proof.X25519.Arm.eval_ne, hz, decide_eq_false hi1]; rfl, 4 - (i + 1),
      by omega_arith, i + 1, rfl, by omega_arith, I'⟩

/-- A window: from the base to the power of the exponent's digits from `j + 1` on to that of those
from `j` on, by its sixteenth power and a multiplication by the power of digit `j`. -/
theorem windowStep_ok {n size m a E e j : Nat} {base : Addr} {s : State} (h : Context n m base size s)
    (hen : e ≤ 2 * n) (hj : j < 8 * e) (T : Tab n m a 16 base s.mem)
    (hE : val32 s.mem base (slot n 11) e = E)
    (hy : val32 s.mem base (slot n 9) (2 * n) = a ^ (E / 16 ^ (j + 1)) * 2 ^ (64 * n) % m)
    (hc : s.gpr .lr = BitVec.ofNat 32 (4 * (j + 1))) :
    WP isa (windowStep umaal n) s fun t =>
      t.gpr .lr = BitVec.ofNat 32 (4 * j) ∧ t.z = decide (j = 0) ∧ Context n m base size t ∧
      Tab n m a 16 base t.mem ∧ val32 t.mem base (slot n 11) e = E ∧
      val32 t.mem base (slot n 9) (2 * n) = a ^ (E / 16 ^ j) * 2 ^ (64 * n) % m ∧
      Outs base (exponentRanges n) s.mem t.mem ∧ Rest (.lr :: dclob) s t ∧
      ∀ q, q ≤ 2 * n → val32 t.mem base (slot n 6) q = val32 s.mem base (slot n 6) q := by
  have sz := h.size_le
  have sm := h.small
  have hn := h.n0
  have nw := h.ws.nowrap
  obtain hm0 : 0 < m := by have := h.gt_one; omega_arith
  obtain nw' : base.toNat + contextBytes n ≤ 2 ^ 32 := by omega_arith
  obtain b11 := slot_bound (n := n) (i := 11) (by decide)
  obtain st : stride n = 8 * n + 8 := rfl
  unfold windowStep
  refine WP.seq (WP.mono (squareFour_ok h (Nat.succ_pos j) (by omega_arith) hc hy) fun s₁ ⟨c₁, Y₁, O₁, R₁, L₁⟩ => ?_)
  have keep₁ : ∀ {i q : Nat}, i ≠ 9 → 6 ≤ i → i < 30 → q ≤ 2 * n →
      val32 s₁.mem base (slot n i) q = val32 s.mem base (slot n i) q := fun h9 h6 hi hq =>
    slot_val32 O₁ hi hq h9 (by omega_arith) (.inl h6) nw'
  refine WP.seq (WP.mono (digit_ok c₁.ws hen sz sm hj L₁) fun s₂ ⟨r2, M₂, R₂⟩ => ?_)
  rw [keep₁ (by decide) (by decide) (by decide) hen, hE] at r2
  have w₂ := c₁.ws.of_rest R₂ (by decide)
  refine WP.seq (WP.mono (scan_ok (fun j => a ^ j * 2 ^ (64 * n) % m) w₂ hn sz sm (Nat.mod_lt _ (by decide)) r2
    fun i hi => by
      rw [M₂, keep₁ (by omega_arith) (by omega_arith) (by omega_arith) (Nat.le_refl _)]; exact T i hi)
    fun s₃ ⟨w₃, S₃, O₃, R₃⟩ => ?_)
  rw [M₂] at O₃
  obtain c₃ : Context n m base size s₃ := c₁.of_slot w₃ O₃ (by decide)
  have keep₃ : ∀ {i q : Nat}, i ≠ 10 → i < 30 → 4 * q ≤ stride n →
      val32 s₃.mem base (slot n i) q = val32 s₁.mem base (slot n i) q := fun hi hi' hq =>
    slot_outside O₃ (by omega_arith) hi hq hi' sm
  obtain Y₃ := (keep₃ (i := 9) (q := 2 * n) (by decide) (by decide) (by omega_arith)).trans Y₁
  refine WP.seq (WP.mono (context_mul_ok c₃ (o := 9) (a := 9) (b := 10) (by decide) (by decide) (by decide)
    (by rw [S₃]; exact Nat.mod_lt _ hm0)) fun s₄ ⟨c₄, K₄, lt₄, V₄⟩ => ?_)
  refine wp_cmp (op2_imm (by decide)) fun t u z => WP.block_nil ?_
  obtain l₄ : s₄.gpr .lr = BitVec.ofNat 32 (4 * j) := by
    rw [K₄.rest.gpr _ (by decide), R₃.gpr _ (by decide), R₂.gpr _ (by decide)]; exact L₁
  have keep₄ : ∀ {i q : Nat}, i ≠ 9 → i ≠ 10 → 6 ≤ i → i < 30 → q ≤ 2 * n →
      val32 s₄.mem base (slot n i) q = val32 s.mem base (slot n i) q := fun h9 h10 h6 hi hq => by
    rw [K₄.val32 hi hq h9 (by omega_arith) (.inl h6) nw', keep₃ h10 hi (by omega_arith), keep₁ h9 h6 hi hq]
  obtain e' : (a ^ (E / 16 ^ (j + 1))) ^ 2 ^ 4 * a ^ (E / 16 ^ j % 16) = a ^ (E / 16 ^ j) := by
    rw [← Nat.pow_mul, ← Nat.pow_add, Nat.pow_succ, ← Nat.div_div_eq_div_mul]
    exact congrArg (a ^ ·) (by omega_using [])
  refine ⟨by rw [u.gpr, l₄], ?_, ⟨c₄.ws.of_fupd u, c₄.size_le, c₄.small, c₄.n0, by rw [u.mem]; exact c₄.modulus,
    c₄.gt_one, by rw [u.mem]; exact c₄.inverse⟩, fun i hi => ?_, ?_, ?_, ?_, ?_, fun q hq => ?_⟩
  · rw [z, l₄, show ∀ x : BitVec 32, x - 0 = x from BitVec.sub_zero, VG.Proof.X25519.Arm.ofNat_beq_zero (by omega_arith)]
    simp only [decide_eq_decide]
    omega_arith
  · rw [u.mem, keep₄ (by omega_arith) (by omega_arith) (by omega_arith) (by omega_arith) (Nat.le_refl _)]
    exact T i hi
  · rw [u.mem, keep₄ (by decide) (by decide) (by decide) (by decide) hen, hE]
  · obtain v := VG.Proof.Dsa.mont_product h.coprime (a := (a ^ (E / 16 ^ (j + 1))) ^ 2 ^ 4) (b := a ^ (E / 16 ^ j % 16))
      (by rw [Y₃, Nat.mod_mod]) (by rw [S₃, Nat.mod_mod]) V₄
    rw [u.mem]
    rwa [Nat.mod_eq_of_lt lt₄, e'] at v
  · rw [u.mem]
    exact ((exponentRanges_op O₁ (by decide) (by decide)).trans
      (exponentRanges_of O₃ (by decide) (by decide) (by omega_arith))).trans
      (exponentRanges_op K₄.mem (by decide) (by decide))
  · exact (((R₁.mono (by decide)).trans (R₂.mono (by decide))).trans ((R₃.mono (by decide)).trans
      (K₄.rest.mono (by decide)))).trans (u.rest _)
  · rw [u.mem, keep₄ (by decide) (by decide) (by decide) (by decide) hq]

/-! ## The windows -/

/-- The windows over an exponent of `e` words, and the product out of Montgomery form. -/
theorem windows_ok {n size m a e : Nat} {base : Addr} {s : State}
    (h : Context n m base size s) (he : 0 < e) (hen : e ≤ 2 * n)
    (T : Tab n m a 16 base s.mem) (hy : val32 s.mem base (slot n 9) (2 * n) = 2 ^ (64 * n) % m)
    (hone : val32 s.mem base (slot n 6) (2 * n) = 1)
    (hc : s.gpr .lr = BitVec.ofNat 32 (32 * e)) :
    WP isa (.seq (.loop (windowStep umaal n) .ne) (lastC umaal n)) s fun t => Context n m base size t ∧
      val32 t.mem base (slot n 9) (2 * n) = a ^ val32 s.mem base (slot n 11) e % m ∧
      Outs base (exponentRanges n) s.mem t.mem ∧ Rest (.lr :: dclob) s t ∧ t.gpr .r0 = t.gpr .r12 := by
  generalize hE : val32 s.mem base (slot n 11) e = E
  have hlt : E < 16 ^ (8 * e) := by
    rw [show (16 : Nat) = 2 ^ 4 from rfl, ← Nat.pow_mul, ← hE, show 4 * (8 * e) = 32 * e by omega_using []]
    exact val32_lt _ _ _ _
  refine WP.seq (Q := fun t => _) (WP.loop (M := isa) (fun r u => ∃ j, r = j + 1 ∧ j < 8 * e ∧
      Context n m base size u ∧ u.gpr .lr = BitVec.ofNat 32 (4 * (j + 1)) ∧ Tab n m a 16 base u.mem ∧
      val32 u.mem base (slot n 11) e = E ∧
      val32 u.mem base (slot n 9) (2 * n) = a ^ (E / 16 ^ (j + 1)) * 2 ^ (64 * n) % m ∧
      val32 u.mem base (slot n 6) (2 * n) = 1 ∧
      Outs base (exponentRanges n) s.mem u.mem ∧ Rest (.lr :: dclob) s u) ?_ (8 * e) s
    ⟨8 * e - 1, by omega_using [he], by omega_using [he], h,
      by rw [hc]; exact congrArg _ (by omega_using [he]), T, hE,
      by rw [show 8 * e - 1 + 1 = 8 * e by omega_using [he], Nat.div_eq_of_lt hlt, Nat.pow_zero, Nat.one_mul]; exact hy,
      hone, Outs.refl _ _ _, Rest.refl _ _⟩)
  rintro r u ⟨j, rfl, hj, C, L, T', E', Y, one', O, R⟩
  refine WP.mono (windowStep_ok C hen hj T' E' Y L) fun v ⟨L₁, z, C₁, T₁, E₁, Y₁, O₁, R₁, one₁⟩ => ?_
  have o₁ := (one₁ (2 * n) (Nat.le_refl _)).trans one'
  rcases Nat.eq_zero_or_pos j with h0 | hpos
  · subst h0
    rw [Nat.pow_zero, Nat.div_one] at Y₁
    exact .inl ⟨by rw [VG.Proof.X25519.Arm.eval_ne, z]; rfl,
      WP.mono (lastC_ok C₁ o₁ Y₁) fun t ⟨ct, V, Ot, Rt, r0, _⟩ =>
        ⟨ct, V, (O.trans O₁).trans Ot, (R.trans R₁).trans Rt, r0⟩⟩
  · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega_using [hpos]⟩
    exact .inr ⟨by rw [VG.Proof.X25519.Arm.eval_ne, z, decide_eq_false (by omega_using [])]; rfl, i + 1, by omega_using [],
      i, rfl, by omega_using [hj], C₁, L₁, T₁, E₁, Y₁, o₁, O.trans O₁, R.trans R₁⟩

/-- The bytes where `vg_dsa_windows_{n}` keeps its return address. -/
abbrev linkRange : Nat × Nat := (LINK, 4)

/-- A call of `vg_dsa_windows_{n}`. -/
theorem windowsCall_ok {n size m a e : Nat} {base : Addr} {s : State}
    (h : Context n m base size s) (hn48 : n ≤ 48) (he : 0 < e) (hen : e ≤ 2 * n)
    (T : Tab n m a 16 base s.mem) (hy : val32 s.mem base (slot n 9) (2 * n) = 2 ^ (64 * n) % m)
    (hone : val32 s.mem base (slot n 6) (2 * n) = 1) :
    WP isa (windowsCall umaal n e) s fun t => Context n m base size t ∧
      val32 t.mem base (slot n 9) (2 * n) = a ^ val32 s.mem base (slot n 11) e % m ∧
      Outs base (linkRange :: exponentRanges n) s.mem t.mem ∧ Rest (.lr :: dclob) s t := by
  have c256 : 256 ≤ contextBytes n := slot_header n 30
  have sz := h.size_le
  have sm := h.small
  unfold windowsCall
  refine WP.seq (wp_mov (op2_reg s .r12) fun s₁ u₁ => wp_movw fun s₂ u₂ => WP.block_nil ?_)
  refine WP.seq (wp_callRaw ?_)
  have g0 : s₂.callEntry.gpr .r0 = s.gpr .r12 := by
    rw [State.callEntry_gpr _ (by decide), u₂.other _ (by decide), u₁.gpr]
  have g1 : s₂.callEntry.gpr .r1 = BitVec.ofNat 32 (32 * e) := by
    rw [State.callEntry_gpr _ (by decide), u₂.gpr, movw_ofNat (by omega_using [hen, hn48])]
  have m₂ : s₂.callEntry.mem = s.mem := by rw [State.callEntry_mem, u₂.mem, u₁.mem]
  unfold windowsFn
  refine WP.seq (wp_mov (op2_reg _ .r0) fun s₃ u₃ => ?_)
  have w₃ : Ws s₃ base size := ⟨by rw [u₃.gpr, g0]; exact h.ws.wb,
    by rw [u₃.wr, State.callEntry_wr, u₂.wr, u₁.wr]; exact h.ws.wr, h.ws.nowrap⟩
  refine wp_str (by decide) (w₃.ea12 (by simp only [LINK]; omega_using [c256, sz]))
    (w₃.write (by simp only [LINK]; omega_using [c256, sz])) fun s₄ u₄ => wp_mov (op2_reg s₄ .r1) fun s₅ u₅ => WP.block_nil ?_
  have w₅ := (w₃.of_mupd u₄).of_upd u₅ (by decide)
  have m₅ : s₅.mem = s.mem.writeW (off base LINK) (s₃.gpr .lr) := by rw [u₅.mem, u₄.mem, u₃.mem, m₂]
  have W : Outside base LINK 4 s.mem s₅.mem := by rw [m₅]; exact writeW32_outside _ _ _ (by decide)
  have k₅ : ∀ {i q : Nat}, i < 30 → q ≤ 2 * n →
      val32 s₅.mem base (slot n i) q = val32 s.mem base (slot n i) q := fun {i q} hi hq => by
    have b := slot_bound (n := n) hi
    have hh := slot_header n i
    simp only [stride] at b
    exact W.val32 (.inr (by simp only [LINK]; omega_using [hh])) (by omega_using [b, sm, hq])
  have c₅ : Context n m base size s₅ := ⟨w₅, sz, sm, h.n0, by rw [k₅ (by decide) (Nat.le_refl _)]; exact h.modulus,
    h.gt_one, by rw [W.w32 (by decide) (by decide)]; exact h.inverse⟩
  refine WP.assoc (WP.seq (WP.mono (windows_ok (a := a) c₅ he hen (fun j hj => by
      rw [k₅ (by omega_using [hj]) (Nat.le_refl _)]; exact T j hj)
    (by rw [k₅ (by decide) (Nat.le_refl _)]; exact hy) (by rw [k₅ (by decide) (Nat.le_refl _)]; exact hone)
    (by rw [u₅.gpr, u₄.gpr, u₃.other _ (by decide), g1])) fun s₆ ⟨c₆, V₆, O₆, R₆, r0₆⟩ => ?_))
  refine wp_ldr (by decide) (c₆.ws.ea12 (by simp only [LINK]; omega_using [c256, sz]))
    (c₆.ws.read (by simp only [LINK]; omega_using [c256, sz])) fun s₇ u₇ => WP.block_nil ⟨?_, ?_⟩
  · rw [u₇.gpr, VG.Proof.Dsa.Arm.Pow.outs_readW O₆ (by
        simp only [exponentRanges, LINK, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
          and_true, slot, stride]
        omega_using []) (by decide), m₅, Mem.readW_writeW_self32, u₃.other _ (by decide)]
  refine wp_mov (op2_reg s₇ .r0) fun t u₈ => WP.block_nil ?_
  have b : t.gpr .r12 = s₆.gpr .r12 := by rw [u₈.gpr, u₇.other _ (by decide), r0₆]
  have mt : t.mem = s₆.mem := by rw [u₈.mem, u₇.mem]
  have c₇ := c₆.of_upd u₇ (by decide)
  refine ⟨⟨⟨by rw [b]; exact c₆.ws.wb, by rw [u₈.wr]; exact c₇.ws.wr, h.ws.nowrap⟩, sz, sm, h.n0,
    by rw [mt]; exact c₆.modulus, h.gt_one, by rw [mt]; exact c₆.inverse⟩, ?_, ?_, ⟨fun r hr => ?_, ?_, ?_, ?_⟩⟩
  · rw [mt, V₆, k₅ (by decide) hen]
  · rw [mt]
    exact ((Outs.of_outside W (by simp)).mono fun _ h => h).trans (O₆.mono fun _ h => List.mem_cons_of_mem _ h)
  · have H : r = .r11 ∨ r = .r12 := by revert hr; cases r <;> decide
    rcases H with rfl | rfl
    · rw [u₈.other _ (by decide), u₇.other _ (by decide), R₆.gpr _ (by decide), u₅.other _ (by decide), u₄.gpr,
        u₃.other _ (by decide), State.callEntry_gpr _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide)]
    · rw [b, R₆.gpr _ (by decide), u₅.other _ (by decide), u₄.gpr, u₃.gpr, g0]
  · rw [u₈.rd, u₇.rd, R₆.rd, u₅.rd, u₄.rd, u₃.rd, State.callEntry_rd, u₂.rd, u₁.rd]
  · rw [u₈.wr, u₇.wr, R₆.wr, u₅.wr, u₄.wr, u₃.wr, State.callEntry_wr, u₂.wr, u₁.wr]
  · rw [u₈.sp, u₇.sp, R₆.sp, u₅.sp, u₄.sp, u₃.sp, State.callEntry_sp, u₂.sp, u₁.sp]

/-- `R mod m` into slot 9, the first entry of a table. -/
theorem oneC_ok {n size m : Nat} {base : Addr} {s : State} (h : Context n m base size s)
    (hT : val32 s.mem base (slot n 12) (2 * n) = 2 ^ (64 * n) % m) :
    WP isa (oneC n) s fun t => Context n m base size t ∧ val32 t.mem base (slot n 9) (2 * n) = 2 ^ (64 * n) % m ∧
      Outside base (slot n 9) (8 * n) s.mem t.mem ∧ Rest [.r5, .r9, .r10, .lr] s t ∧
      ∀ i k, i < 30 → k ≤ 2 * n → i ≠ 9 → val32 t.mem base (slot n i) k = val32 s.mem base (slot n i) k :=
  WP.mono (copyS_ok h (o := 9) (a := 12) (by decide) (by decide) (by decide)) fun _ ⟨c, V, O, R, M⟩ =>
    ⟨c, V.trans hT, O, R, M⟩

/-- A number shifted up by its whole width has left it. -/
theorem shifted_out {P v E N : Nat} (hN : 0 < N) (hv : v < N) (Q : P * N + v = E * N) : P = E :=
  calc P = (v + P * N) / N := by rw [Nat.add_mul_div_right _ _ hN, Nat.div_eq_of_lt hv, Nat.zero_add]
    _ = E * N / N := by rw [Nat.add_comm, Q]
    _ = E := Nat.mul_div_cancel _ hN

/-! ## A product of two powers

`[slot 9] = [slot 8]^[slot 11] · [slot 28]^[slot 29] mod m`: the table's
entry `4 i + j` is the second base to the power `i` times the first to the
power `j` (`tabv`, `table2_ok`), and each window (`windowStep2_ok`) raises
the result to its fourth power and multiplies it by the entry of the
exponents' top two bits (`jointLoopK_ok`). `exponentiate2_ok` runs all of it
in place; `vg_dsa_pow2_{n}_{e}` runs the windows (`pow2K_correct`), after the
caller's table and pre-shift (`preShift2_ok`). -/

/-- The value of the table's entry `j`. -/
def tabv (b1 b2 j : Nat) : Nat := b2 ^ (j / 4) * b1 ^ (j % 4)

theorem tabv_zero (b1 b2 : Nat) : tabv b1 b2 0 = 1 := by simp [tabv]

theorem tabv_one (b1 b2 : Nat) : tabv b1 b2 1 = b1 := by simp [tabv]

theorem tabv_four (b1 b2 : Nat) : tabv b1 b2 4 = b2 := by simp [tabv]

theorem tabv_mul {b1 b2 k a b : Nat} (h1 : a / 4 + b / 4 = k / 4) (h2 : a % 4 + b % 4 = k % 4) :
    tabv b1 b2 a * tabv b1 b2 b = tabv b1 b2 k := by
  simp only [tabv, ← h1, ← h2, Nat.pow_add]
  ac_rfl

/-- The entries `ops` computes are products of entries already there, `D`. -/
def opsOk : List (Nat × Nat × Nat) → List Nat → Bool
  | [], _ => true
  | (k, a, b) :: r, D =>
    decide (a ∈ D) && decide (b ∈ D) && decide (k < 16) && decide (a / 4 + b / 4 = k / 4) &&
      decide (a % 4 + b % 4 = k % 4) && opsOk r (k :: D)

/-- The entries there after `ops`. -/
def opsDone : List (Nat × Nat × Nat) → List Nat → List Nat
  | [], D => D
  | (k, _, _) :: r, D => opsDone r (k :: D)

theorem tableOps_all : ∀ j < 16, j ∈ opsDone tableOps [4, 1, 0] := by decide

theorem tableFill_ok {n size m b1 b2 : Nat} {base : Addr} :
    ∀ (ops : List (Nat × Nat × Nat)) (D : List Nat) (s : State), opsOk ops D = true → Context n m base size s →
    (∀ j ∈ D, j < 16 ∧ val32 s.mem base (slot n (12 + j)) (2 * n) = tabv b1 b2 j * 2 ^ (64 * n) % m) →
    WP isa (tableFill umaal n ops) s fun t => Context n m base size t ∧
      (∀ j ∈ opsDone ops D, val32 t.mem base (slot n (12 + j)) (2 * n) = tabv b1 b2 j * 2 ^ (64 * n) % m) ∧
      (∀ i k, ((6 ≤ i ∧ i < 9) ∨ i = 11 ∨ (28 ≤ i ∧ i < 30)) → k ≤ 2 * n →
        val32 t.mem base (slot n i) k = val32 s.mem base (slot n i) k) ∧
      Outs base (exponentRanges2 n) s.mem t.mem ∧ Rest (.lr :: dclob) s t
  | [], D, s, _, h, hD =>
    WP.block_nil ⟨h, fun j hj => (hD j hj).2, fun _ _ _ _ => rfl, Outs.refl _ _ _, Rest.refl _ _⟩
  | (k, a, b) :: r, D, s, ok, h, hD => by
    simp only [opsOk, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨⟨ha, hb⟩, hk⟩, h1⟩, h2⟩, okr⟩ := ok
    obtain hm0 : 0 < m := by have := h.gt_one; omega_arith
    obtain nw' : base.toNat + contextBytes n ≤ 2 ^ 32 := by have := h.ws.nowrap; have := h.size_le; omega_arith
    obtain ⟨a16, Va⟩ := hD a ha
    obtain ⟨b16, Vb⟩ := hD b hb
    rw [tableFill]
    refine WP.seq (WP.mono (context_mulC_ok h (o := 12 + k) (a := 12 + a) (b := 12 + b) (by omega_arith)
      (by omega_arith) (by omega_arith) (by omega_arith) (by omega_arith) (by rw [Vb]; exact Nat.mod_lt _ hm0))
      fun s₁ ⟨c₁, K₁, lt₁, V₁⟩ => ?_)
    obtain new : val32 s₁.mem base (slot n (12 + k)) (2 * n) = tabv b1 b2 k * 2 ^ (64 * n) % m := by
      obtain v := VG.Proof.Dsa.mont_product h.coprime (a := tabv b1 b2 a) (b := tabv b1 b2 b)
        (by rw [Va, Nat.mod_mod]) (by rw [Vb, Nat.mod_mod]) V₁
      rwa [Nat.mod_eq_of_lt lt₁, tabv_mul h1 h2] at v
    refine WP.mono (tableFill_ok r (k :: D) s₁ okr c₁ (fun j hj => ?_)) fun t ⟨ct, T, Kp, O, R⟩ =>
      ⟨ct, T, fun i q hi hq => ?_, K₁.mem.trans O, (K₁.rest.mono (by decide)).trans R⟩
    · by_cases e : j = k
      · rw [e]; exact ⟨hk, new⟩
      · obtain ⟨j16, Vj⟩ := hD j ((List.mem_cons.mp hj).resolve_left e)
        refine ⟨j16, ?_⟩
        rw [K₁.val _ _ (by omega_arith) (Nat.le_refl _) (by omega_arith) (by omega_arith) (by omega_arith)
          (by omega_arith) (.inl (by omega_arith))]
        exact Vj
    · rw [Kp i q hi hq, K₁.val _ _ (by omega_arith) hq (by omega_arith) (by omega_arith) (by omega_arith)
        (by omega_arith) (.inl (by omega_arith))]

/-- The table of a product of two powers; the slots from 6 to 11 and the
second base's and exponent's keep their numbers. -/
theorem table2_ok {n size m : Nat} {base : Addr} {s : State} (h : Context n m base size s)
    (hone : val32 s.mem base (slot n 6) (2 * n) = 1)
    (hr2 : val32 s.mem base (slot n 7) (2 * n) = 2 ^ (128 * n) % m) :
    WP isa (table2 umaal n) s fun t => Context n m base size t ∧
      (∀ j < 16, val32 t.mem base (slot n (12 + j)) (2 * n) =
        tabv (val32 s.mem base (slot n 8) (2 * n)) (val32 s.mem base (slot n 28) (2 * n)) j * 2 ^ (64 * n) % m) ∧
      (∀ i k, ((6 ≤ i ∧ i < 9) ∨ i = 11 ∨ (28 ≤ i ∧ i < 30)) → k ≤ 2 * n →
        val32 t.mem base (slot n i) k = val32 s.mem base (slot n i) k) ∧
      Outs base (exponentRanges2 n) s.mem t.mem ∧ Rest (.lr :: dclob) s t := by
  obtain hm0 : 0 < m := by have := h.gt_one; omega_arith
  unfold table2
  refine WP.seq (WP.mono (context_mulC_ok h (o := 12) (a := 7) (b := 6) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by rw [hone]; exact h.gt_one)) fun s₁ ⟨c₁, K₁, lt₁, V₁⟩ => ?_)
  obtain T0₁ : val32 s₁.mem base (slot n 12) (2 * n) = 2 ^ (64 * n) % m :=
    mont_one h.coprime lt₁ (by rw [V₁, hone, hr2, Nat.mul_one, Nat.mod_mod])
  have k₁ : ∀ (i q : Nat), ((6 ≤ i ∧ i < 9) ∨ i = 11 ∨ (28 ≤ i ∧ i < 30)) → q ≤ 2 * n →
      val32 s₁.mem base (slot n i) q = val32 s.mem base (slot n i) q := fun i q hi hq =>
    K₁.val i q (by omega_arith) hq (by omega_arith) (by omega_arith) (by omega_arith) (by omega_arith)
      (.inl (by omega_arith))
  obtain rr₁ := (k₁ 7 (2 * n) (by decide) (Nat.le_refl _)).trans hr2
  refine WP.seq (WP.mono (context_mulC_ok c₁ (o := 13) (a := 8) (b := 7) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by rw [rr₁]; exact Nat.mod_lt _ hm0)) fun s₂ ⟨c₂, K₂, lt₂, V₂⟩ => ?_)
  obtain T1₂ : val32 s₂.mem base (slot n 13) (2 * n) = val32 s.mem base (slot n 8) (2 * n) * 2 ^ (64 * n) % m :=
    mont_encode h.coprime lt₂ (by rw [V₂, rr₁, k₁ 8 (2 * n) (by decide) (Nat.le_refl _)])
  have k₂ : ∀ (i q : Nat), ((6 ≤ i ∧ i < 9) ∨ i = 11 ∨ (28 ≤ i ∧ i < 30)) → q ≤ 2 * n →
      val32 s₂.mem base (slot n i) q = val32 s.mem base (slot n i) q := fun i q hi hq =>
    (K₂.val i q (by omega_arith) hq (by omega_arith) (by omega_arith) (by omega_arith) (by omega_arith)
      (.inl (by omega_arith))).trans (k₁ i q hi hq)
  obtain T0₂ : val32 s₂.mem base (slot n 12) (2 * n) = 2 ^ (64 * n) % m := by
    rw [K₂.val _ _ (by decide) (Nat.le_refl _) (by decide) (by decide) (by decide) (by decide) (.inl (by decide)), T0₁]
  obtain rr₂ := (k₂ 7 (2 * n) (by decide) (Nat.le_refl _)).trans hr2
  refine WP.seq (WP.mono (context_mulC_ok c₂ (o := 16) (a := 28) (b := 7) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by rw [rr₂]; exact Nat.mod_lt _ hm0)) fun s₃ ⟨c₃, K₃, lt₃, V₃⟩ => ?_)
  obtain T4₃ : val32 s₃.mem base (slot n 16) (2 * n) = val32 s.mem base (slot n 28) (2 * n) * 2 ^ (64 * n) % m :=
    mont_encode h.coprime lt₃ (by rw [V₃, rr₂, k₂ 28 (2 * n) (by decide) (Nat.le_refl _)])
  have k₃ : ∀ (i q : Nat), ((6 ≤ i ∧ i < 9) ∨ i = 11 ∨ (28 ≤ i ∧ i < 30)) → q ≤ 2 * n →
      val32 s₃.mem base (slot n i) q = val32 s.mem base (slot n i) q := fun i q hi hq =>
    (K₃.val i q (by omega_arith) hq (by omega_arith) (by omega_arith) (by omega_arith) (by omega_arith)
      (.inl (by omega_arith))).trans (k₂ i q hi hq)
  obtain T0₃ : val32 s₃.mem base (slot n 12) (2 * n) = 2 ^ (64 * n) % m := by
    rw [K₃.val _ _ (by decide) (Nat.le_refl _) (by decide) (by decide) (by decide) (by decide) (.inl (by decide)), T0₂]
  obtain T1₃ : val32 s₃.mem base (slot n 13) (2 * n) = val32 s.mem base (slot n 8) (2 * n) * 2 ^ (64 * n) % m := by
    rw [K₃.val _ _ (by decide) (Nat.le_refl _) (by decide) (by decide) (by decide) (by decide) (.inl (by decide)), T1₂]
  refine WP.mono (tableFill_ok (b1 := val32 s.mem base (slot n 8) (2 * n)) (b2 := val32 s.mem base (slot n 28) (2 * n))
    tableOps [4, 1, 0] s₃ (by decide) c₃ (fun j hj => ?_)) fun t ⟨ct, T, Kp, O, R⟩ =>
    ⟨ct, fun j hj => T j (tableOps_all j hj), fun i q hi hq => (Kp i q hi hq).trans (k₃ i q hi hq),
      ((K₁.mem.trans K₂.mem).trans K₃.mem).trans O, ((K₁.rest.trans K₂.rest).trans K₃.rest).trans R⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl
  · exact ⟨by decide, by rw [tabv_four]; exact T4₃⟩
  · exact ⟨by decide, by rw [tabv_one]; exact T1₃⟩
  · exact ⟨by decide, by rw [tabv_zero, Nat.one_mul]; exact T0₃⟩

/-- `r2 = 4 w₂ + w₁`, the top two bits of the second exponent and of the
first, which are shifted out; every other slot keeps its numbers. -/
theorem window2_ok {n size m expWords : Nat} {base : Addr} {s : State} (h : Context n m base size s)
    (hen : expWords ≤ 2 * n) (hew : expWords ≤ 1024) :
    WP isa (window2 n expWords) s fun t => Context n m base size t ∧
      (∃ w1 w2, w1 < 4 ∧ w2 < 4 ∧ t.gpr .r2 = BitVec.ofNat 32 (4 * w2 + w1) ∧
        val32 t.mem base (slot n 11) expWords + w1 * 2 ^ (32 * expWords) =
          4 * val32 s.mem base (slot n 11) expWords ∧
        val32 t.mem base (slot n 29) expWords + w2 * 2 ^ (32 * expWords) =
          4 * val32 s.mem base (slot n 29) expWords) ∧
      (∀ i q, i ≠ 11 → i ≠ 29 → i < 30 → 4 * q ≤ stride n →
        val32 t.mem base (slot n i) q = val32 s.mem base (slot n i) q) ∧
      Outs base (exponentRanges2 n) s.mem t.mem ∧ Rest [.r1, .r2, .r4, .r5, .r6] s t := by
  have sz := h.size_le
  have sm := h.small
  obtain b11 := slot_bound (n := n) (i := 11) (by decide)
  obtain b29 := slot_bound (n := n) (i := 29) (by decide)
  obtain st : stride n = 8 * n + 8 := rfl
  unfold window2
  refine WP.seq (WP.mono (windowTwo_ok h.ws (E := exp2S n) (expWords := expWords) (by simp only [exp2S]; omega_arith)
    (by simp only [exp2S]; omega_arith) hew) fun s₁ ⟨w₁, O₁, c₁, V₁, R₁⟩ => ?_)
  simp only [exp2S] at O₁ V₁
  obtain x₁ := h.of_slot w₁ (O₁.mono (Nat.le_refl _) (by omega_arith)) (by decide)
  refine WP.seq (VG.Proof.X25519.Arm.wp_mov (VG.Proof.X25519.Arm.op2_lsl (by decide)) fun s₂ u₂ => WP.block_nil ?_)
  obtain x₂ := x₁.of_upd u₂ (by decide)
  refine WP.seq (WP.mono (windowTwo_ok x₂.ws (E := expS n) (expWords := expWords) (by simp only [expS]; omega_arith)
    (by simp only [expS]; omega_arith) hew) fun s₃ ⟨w₃, O₃, c₃, V₃, R₃⟩ => ?_)
  simp only [expS] at O₃ V₃
  obtain x₃ := x₂.of_slot w₃ (O₃.mono (Nat.le_refl _) (by omega_arith)) (by decide)
  refine VG.Proof.X25519.Arm.wp_dp (VG.Proof.X25519.Arm.op2_reg _ _) fun t u₄ => WP.block_nil ?_
  have keep : ∀ i q, i ≠ 11 → i ≠ 29 → i < 30 → 4 * q ≤ stride n →
      val32 t.mem base (slot n i) q = val32 s.mem base (slot n i) q := fun i q hr10 h29 hi hq => by
    rw [u₄.mem, slot_outside O₃ (by omega_arith) hr10 hq hi sm, u₂.mem, slot_outside O₁ (by omega_arith) h29 hq hi sm]
  obtain e6 : s₃.gpr .r6 = s₁.gpr .r2 <<< 2 := by rw [R₃.gpr _ (by decide), u₂.gpr]
  obtain r2 : (t.gpr .r2).toNat = (s₁.gpr .r2).toNat % 2 ^ 30 * 2 ^ 2 + (s₃.gpr .r2).toNat := by
    rw [u₄.gpr, VG.Proof.X25519.Arm.dpVal, e6, carry_word2 _ _ c₃]
  refine ⟨x₃.of_upd u₄ (by decide), ⟨(s₃.gpr .r2).toNat, (s₁.gpr .r2).toNat, c₃, c₁, ?_, ?_, ?_⟩, keep, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    rw [r2, BitVec.toNat_ofNat]
    omega_using [c₁, c₃]
  · rw [u₄.mem, Nat.mul_comm (s₃.gpr .r2).toNat, V₃, u₂.mem,
      slot_outside O₁ (by omega_arith) (by decide) (by omega_arith) (by decide) sm]
  · rw [u₄.mem, slot_outside O₃ (by omega_arith) (by decide) (by omega_arith) (by decide) sm, u₂.mem,
      Nat.mul_comm (s₁.gpr .r2).toNat, V₁]
  · rw [u₄.mem]
    refine (exponentRanges2_of O₁ (by decide) (by decide) (by omega_arith)).trans ?_
    rw [← u₂.mem]
    exact exponentRanges2_of O₃ (by decide) (by decide) (by omega_arith)
  · exact (((R₁.mono (by decide)).trans (u₂.rest (by decide))).trans (R₃.mono (by decide))).trans (u₄.rest (by decide))

theorem pow4 (y : Nat) : y ^ 4 = y * y * (y * y) := by
  rw [show (4 : Nat) = 2 + 2 from rfl, Nat.pow_add, Nat.pow_two]

theorem joint_step (b1 b2 P1 P2 w1 w2 : Nat) :
    (b2 ^ P2 * b1 ^ P1) * (b2 ^ P2 * b1 ^ P1) * ((b2 ^ P2 * b1 ^ P1) * (b2 ^ P2 * b1 ^ P1)) * (b2 ^ w2 * b1 ^ w1) =
      b2 ^ (P2 * 4 + w2) * b1 ^ (P1 * 4 + w1) := by
  rw [Nat.pow_add, Nat.pow_add, Nat.pow_mul, Nat.pow_mul, pow4, pow4]
  ac_rfl

/-- A window of both exponents. -/
theorem windowStep2_ok {n size m b1 b2 P1 P2 expWords k : Nat} {base : Addr} {s : State}
    (h : Context n m base size s) (hen : expWords ≤ 2 * n) (hew : expWords ≤ 1024)
    (T : ∀ j < 16, val32 s.mem base (slot n (12 + j)) (2 * n) = tabv b1 b2 j * 2 ^ (64 * n) % m)
    (hy : val32 s.mem base (slot n 9) (2 * n) = (b2 ^ P2 * b1 ^ P1) * 2 ^ (64 * n) % m)
    (hk : 0 < k) (hk32 : k < 2 ^ 32) (hc : s.gpr .lr = BitVec.ofNat 32 k) :
    WP isa (windowStep2 umaal n expWords) s fun t =>
      t.gpr .lr = BitVec.ofNat 32 (k - 1) ∧ t.z = decide (k = 1) ∧ Context n m base size t ∧
      (∀ j < 16, val32 t.mem base (slot n (12 + j)) (2 * n) = tabv b1 b2 j * 2 ^ (64 * n) % m) ∧
      (∃ w1 w2, val32 t.mem base (slot n 9) (2 * n) =
          (b2 ^ (P2 * 4 + w2) * b1 ^ (P1 * 4 + w1)) * 2 ^ (64 * n) % m ∧
        val32 t.mem base (slot n 11) expWords + w1 * 2 ^ (32 * expWords) =
          4 * val32 s.mem base (slot n 11) expWords ∧
        val32 t.mem base (slot n 29) expWords + w2 * 2 ^ (32 * expWords) =
          4 * val32 s.mem base (slot n 29) expWords) ∧
      Outs base (exponentRanges2 n) s.mem t.mem ∧ Rest (.lr :: dclob) s t := by
  have sz := h.size_le
  have sm := h.small
  have hn := h.n0
  obtain hm0 : 0 < m := by have := h.gt_one; omega_arith
  obtain nw' : base.toNat + contextBytes n ≤ 2 ^ 32 := by have := h.ws.nowrap; omega_arith
  obtain st : stride n = 8 * n + 8 := rfl
  unfold windowStep2
  refine WP.seq (WP.mono (context_mul_ok h (o := 9) (a := 9) (b := 9) (by decide) (by decide) (by decide)
    (by rw [hy]; exact Nat.mod_lt _ hm0)) fun s₁ ⟨c₁, K₁, lt₁, V₁⟩ => ?_)
  obtain Y₁ : val32 s₁.mem base (slot n 9) (2 * n) =
      (b2 ^ P2 * b1 ^ P1) * (b2 ^ P2 * b1 ^ P1) * 2 ^ (64 * n) % m := by
    obtain v := VG.Proof.Dsa.mont_product h.coprime (a := b2 ^ P2 * b1 ^ P1) (b := b2 ^ P2 * b1 ^ P1)
      (by rw [hy, Nat.mod_mod]) (by rw [hy, Nat.mod_mod]) V₁
    rwa [Nat.mod_eq_of_lt lt₁] at v
  refine WP.seq (WP.mono (context_mul_ok c₁ (o := 9) (a := 9) (b := 9) (by decide) (by decide) (by decide)
    (by rw [Y₁]; exact Nat.mod_lt _ hm0)) fun s₂ ⟨c₂, K₂, lt₂, V₂⟩ => ?_)
  obtain Y₂ : val32 s₂.mem base (slot n 9) (2 * n) =
      (b2 ^ P2 * b1 ^ P1) * (b2 ^ P2 * b1 ^ P1) * ((b2 ^ P2 * b1 ^ P1) * (b2 ^ P2 * b1 ^ P1)) * 2 ^ (64 * n) % m := by
    obtain v := VG.Proof.Dsa.mont_product h.coprime (a := (b2 ^ P2 * b1 ^ P1) * (b2 ^ P2 * b1 ^ P1))
      (b := (b2 ^ P2 * b1 ^ P1) * (b2 ^ P2 * b1 ^ P1)) (by rw [Y₁, Nat.mod_mod]) (by rw [Y₁, Nat.mod_mod]) V₂
    rwa [Nat.mod_eq_of_lt lt₂] at v
  have keep₂ : ∀ (i q : Nat), i ≠ 9 → 6 ≤ i → i < 30 → q ≤ 2 * n →
      val32 s₂.mem base (slot n i) q = val32 s.mem base (slot n i) q := fun i q h9 h6 hi hq => by
    rw [K₂.val32 hi hq h9 (by omega_arith) (.inl h6) nw', K₁.val32 hi hq h9 (by omega_arith) (.inl h6) nw']
  refine WP.seq (WP.mono (window2_ok c₂ hen hew) fun s₃ ⟨c₃, ⟨w1, w2, hw1, hw2, r2, E1, E2⟩, keep₃, O₃, R₃⟩ => ?_)
  refine WP.seq (WP.mono (scan_ok (fun j => tabv b1 b2 j * 2 ^ (64 * n) % m) c₃.ws hn sz sm
    (show 4 * w2 + w1 < 16 by omega_arith) r2
    (fun i hi => by
      rw [keep₃ (12 + i) (2 * n) (by omega_arith) (by omega_arith) (by omega_arith) (by omega_arith),
        keep₂ (12 + i) (2 * n) (by omega_arith) (by omega_arith) (by omega_arith) (Nat.le_refl _)]
      exact T i hi)) fun s₄ ⟨w₄, S₄, O₄, R₄⟩ => ?_)
  obtain c₄ : Context n m base size s₄ := c₃.of_slot w₄ O₄ (by decide)
  have keep₄ : ∀ (i q : Nat), i ≠ 10 → i < 30 → 4 * q ≤ stride n →
      val32 s₄.mem base (slot n i) q = val32 s₃.mem base (slot n i) q := fun i q hi hi' hq =>
    slot_outside O₄ (by omega_arith) hi hq hi' sm
  obtain Y₄ : val32 s₄.mem base (slot n 9) (2 * n) =
      (b2 ^ P2 * b1 ^ P1) * (b2 ^ P2 * b1 ^ P1) * ((b2 ^ P2 * b1 ^ P1) * (b2 ^ P2 * b1 ^ P1)) * 2 ^ (64 * n) % m := by
    rw [keep₄ 9 (2 * n) (by decide) (by decide) (by omega_arith),
      keep₃ 9 (2 * n) (by decide) (by decide) (by decide) (by omega_arith)]
    exact Y₂
  obtain S₄' : val32 s₄.mem base (slot n 10) (2 * n) = (b2 ^ w2 * b1 ^ w1) * 2 ^ (64 * n) % m := by
    rw [S₄, tabv, show (4 * w2 + w1) / 4 = w2 by omega_arith, show (4 * w2 + w1) % 4 = w1 by omega_arith]
  refine WP.seq (WP.mono (context_mul_ok c₄ (o := 9) (a := 9) (b := 10) (by decide) (by decide) (by decide)
    (by rw [S₄']; exact Nat.mod_lt _ hm0)) fun s₅ ⟨c₅, K₅, lt₅, V₅⟩ => ?_)
  refine wp_subs (op2_imm (encodable_lt (n := 1) (by decide))) fun t u z => WP.block_nil ?_
  obtain l₅ : s₅.gpr .lr = BitVec.ofNat 32 k := by
    rw [K₅.rest.gpr _ (by decide), R₄.gpr _ (by decide), R₃.gpr _ (by decide), K₂.rest.gpr _ (by decide),
      K₁.rest.gpr _ (by decide)]
    exact hc
  have keep₅ : ∀ (i q : Nat), i ≠ 9 → i ≠ 10 → i ≠ 11 → i ≠ 29 → 6 ≤ i → i < 30 → q ≤ 2 * n →
      val32 t.mem base (slot n i) q = val32 s.mem base (slot n i) q := fun i q h9 h10 hr10 h29 h6 hi hq => by
    rw [u.mem, K₅.val32 hi hq h9 (by omega_arith) (.inl h6) nw', keep₄ i q h10 hi (by omega_arith),
      keep₃ i q hr10 h29 hi (by omega_arith), keep₂ i q h9 h6 hi hq]
  refine ⟨by rw [u.gpr, l₅, ofNat_sub_one hk hk32], ?_, c₅.of_upd u (by decide), ?_, ⟨w1, w2, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [z, l₅, ofNat_sub_one hk hk32, VG.Proof.X25519.Arm.ofNat_beq_zero (by omega_arith)]
    simp only [decide_eq_decide]
    omega_arith
  · intro j hj
    rw [keep₅ (12 + j) (2 * n) (by omega_arith) (by omega_arith) (by omega_arith) (by omega_arith) (by omega_arith)
      (by omega_arith) (Nat.le_refl _)]
    exact T j hj
  · obtain v := VG.Proof.Dsa.mont_product h.coprime
      (a := (b2 ^ P2 * b1 ^ P1) * (b2 ^ P2 * b1 ^ P1) * ((b2 ^ P2 * b1 ^ P1) * (b2 ^ P2 * b1 ^ P1)))
      (b := b2 ^ w2 * b1 ^ w1) (by rw [Y₄, Nat.mod_mod]) (by rw [S₄', Nat.mod_mod]) V₅
    rw [u.mem]
    rwa [Nat.mod_eq_of_lt lt₅, joint_step] at v
  · rw [u.mem, K₅.val32 (by decide) hen (by decide) (by decide) (.inl (by decide)) nw',
      keep₄ 11 expWords (by decide) (by decide) (by omega_arith), E1,
      keep₂ 11 expWords (by decide) (by decide) (by decide) hen]
  · rw [u.mem, K₅.val32 (by decide) hen (by decide) (by decide) (.inl (by decide)) nw',
      keep₄ 29 expWords (by decide) (by decide) (by omega_arith), E2,
      keep₂ 29 expWords (by decide) (by decide) (by decide) hen]
  · rw [u.mem]
    exact ((((exponentRanges2_op K₁.mem (by decide) (by decide)).trans
      (exponentRanges2_op K₂.mem (by decide) (by decide))).trans O₃).trans
      (exponentRanges2_of O₄ (by decide) (by decide) (by omega_arith))).trans
      (exponentRanges2_op K₅.mem (by decide) (by decide))
  · exact ((((K₁.rest.trans K₂.rest).mono (by decide)).trans (R₃.mono (by decide))).trans
      ((R₄.mono (by decide)).trans (K₅.rest.mono (by decide)))).trans (u.rest (by decide))

/-- The invariant of the loop after `i` of its windows, as `ExponentInv`,
for both exponents. -/
structure JointInv (n size m expWords b1 b2 E1 E2 steps i : Nat) (base : Addr) (s t : State) : Prop where
  context : Context n m base size t
  counter : t.gpr .lr = BitVec.ofNat 32 (steps - i)
  tab : ∀ j < 16, val32 t.mem base (slot n (12 + j)) (2 * n) = tabv b1 b2 j * 2 ^ (64 * n) % m
  value : ∃ P1 P2, val32 t.mem base (slot n 9) (2 * n) = (b2 ^ P2 * b1 ^ P1) * 2 ^ (64 * n) % m ∧
    P1 * 2 ^ (32 * expWords) + val32 t.mem base (slot n 11) expWords = E1 * 4 ^ i ∧
    P2 * 2 ^ (32 * expWords) + val32 t.mem base (slot n 29) expWords = E2 * 4 ^ i
  mem : Outs base (exponentRanges2 n) s.mem t.mem
  rest : Rest (.lr :: dclob) s t

theorem jointLoopK_ok {n size m expWords b1 b2 : Nat} {base : Addr} {s : State}
    (h : Context n m base size s) (hen : expWords ≤ 2 * n) (hew : expWords ≤ 1024)
    (T : ∀ j < 16, val32 s.mem base (slot n (12 + j)) (2 * n) = tabv b1 b2 j * 2 ^ (64 * n) % m)
    (hy : val32 s.mem base (slot n 9) (2 * n) = 2 ^ (64 * n) % m)
    {steps : Nat} (hs0 : 0 < steps) (hs32 : steps < 2 ^ 32)
    (hc : s.gpr .lr = BitVec.ofNat 32 steps) :
    WP isa (.loop (windowStep2 umaal n expWords) .ne) s
      (JointInv n size m expWords b1 b2 (val32 s.mem base (slot n 11) expWords)
        (val32 s.mem base (slot n 29) expWords) (steps) (steps) base s) := by
  obtain init : JointInv n size m expWords b1 b2 (val32 s.mem base (slot n 11) expWords)
      (val32 s.mem base (slot n 29) expWords) (steps) 0 base s s :=
    ⟨h, by rw [hc]; exact congrArg _ (by omega_arith), T, ⟨0, 0, by rw [Nat.pow_zero, Nat.pow_zero, Nat.one_mul]; exact hy,
      by rw [Nat.zero_mul, Nat.zero_add, Nat.pow_zero, Nat.mul_one],
      by rw [Nat.zero_mul, Nat.zero_add, Nat.pow_zero, Nat.mul_one]⟩, Outs.refl _ _ _, Rest.refl _ _⟩
  refine WP.loop (M := isa)
    (fun k t => ∃ i, k = steps - i ∧ i < steps ∧
      JointInv n size m expWords b1 b2 (val32 s.mem base (slot n 11) expWords)
        (val32 s.mem base (slot n 29) expWords) (steps) i base s t)
    ?_ (steps) s ⟨0, rfl, hs0, init⟩
  rintro k t ⟨i, rfl, hi, I⟩
  obtain ⟨P1, P2, Y, Q1, Q2⟩ := I.value
  refine WP.mono (windowStep2_ok I.context hen hew I.tab Y (by omega_arith) (by omega_arith) I.counter)
    fun u ⟨count, zf, C, T', ⟨w1, w2, Y', V1, V2⟩, O, K⟩ => ?_
  obtain next : JointInv n size m expWords b1 b2 (val32 s.mem base (slot n 11) expWords)
      (val32 s.mem base (slot n 29) expWords) (steps) (i + 1) base s u := by
    refine ⟨C, ?_, T', ⟨P1 * 4 + w1, P2 * 4 + w2, Y', ?_, ?_⟩, I.mem.trans O, I.rest.trans K⟩
    · rw [count, show steps - i - 1 = steps - (i + 1) by omega_arith]
    · rw [Nat.add_mul, Nat.mul_right_comm, Nat.pow_succ, ← Nat.mul_assoc]
      omega_using [V1, Q1]
    · rw [Nat.add_mul, Nat.mul_right_comm, Nat.pow_succ, ← Nat.mul_assoc]
      omega_using [V2, Q2]
  by_cases hdone : i + 1 = steps
  · refine .inl ⟨?_, ?_⟩
    · rw [VG.Proof.X25519.Arm.eval_ne, zf, decide_eq_true (by omega_arith)]; rfl
    · rw [hdone] at next; exact next
  · refine .inr ⟨?_, steps - (i + 1), by omega_arith, i + 1, rfl, by omega_arith, next⟩
    rw [VG.Proof.X25519.Arm.eval_ne, zf, decide_eq_false (by omega_arith)]; rfl


theorem jointLoop_ok {n size m expWords b1 b2 : Nat} {base : Addr} {s : State}
    (h : Context n m base size s) (he : 0 < expWords) (hen : expWords ≤ 2 * n) (hew : expWords ≤ 1024)
    (T : ∀ j < 16, val32 s.mem base (slot n (12 + j)) (2 * n) = tabv b1 b2 j * 2 ^ (64 * n) % m)
    (hy : val32 s.mem base (slot n 9) (2 * n) = 2 ^ (64 * n) % m)
    (hc : s.gpr .lr = BitVec.ofNat 32 (16 * expWords)) :
    WP isa (.loop (windowStep2 umaal n expWords) .ne) s
      (JointInv n size m expWords b1 b2 (val32 s.mem base (slot n 11) expWords)
        (val32 s.mem base (slot n 29) expWords) (16 * expWords) (16 * expWords) base s) :=
  jointLoopK_ok h hen hew T hy (by omega_arith) (by omega_arith) hc

/-- What the pre-shift keeps after `i` of its windows. -/
structure ShiftInv (n size m W k : Nat) (base : Addr) (s : State) (i : Nat) (t : State) : Prop where
  context : Context n m base size t
  counter : t.gpr .lr = BitVec.ofNat 32 (k - i)
  e1 : val32 t.mem base (slot n 11) W = val32 s.mem base (slot n 11) W * 4 ^ i % 2 ^ (32 * W)
  e2 : val32 t.mem base (slot n 29) W = val32 s.mem base (slot n 29) W * 4 ^ i % 2 ^ (32 * W)
  keep : ∀ j q, j ≠ 11 → j ≠ 29 → j < 30 → 4 * q ≤ stride n →
    val32 t.mem base (slot n j) q = val32 s.mem base (slot n j) q
  mem : Outs base (exponentRanges2 n) s.mem t.mem
  rest : Rest [.lr, .r1, .r2, .r4, .r5, .r6] s t

/-- Both exponents shifted up `k` windows: times `4^k`, modulo their `W` words. -/
theorem preShift2_ok {n size m W k : Nat} {base : Addr} {s : State} (h : Context n m base size s)
    (hen : W ≤ 2 * n) (hew : W ≤ 1024) (hk : k < 2 ^ 16) :
    WP isa (preShift2 n W k) s fun t => Context n m base size t ∧
      val32 t.mem base (slot n 11) W = val32 s.mem base (slot n 11) W * 4 ^ k % 2 ^ (32 * W) ∧
      val32 t.mem base (slot n 29) W = val32 s.mem base (slot n 29) W * 4 ^ k % 2 ^ (32 * W) ∧
      (∀ j q, j ≠ 11 → j ≠ 29 → j < 30 → 4 * q ≤ stride n →
        val32 t.mem base (slot n j) q = val32 s.mem base (slot n j) q) ∧
      Outs base (exponentRanges2 n) s.mem t.mem ∧ Rest [.lr, .r1, .r2, .r4, .r5, .r6] s t := by
  unfold preShift2
  split
  · rename_i hk0
    subst hk0
    exact WP.block_nil ⟨h, by rw [Nat.pow_zero, Nat.mul_one, Nat.mod_eq_of_lt (val32_lt _ _ _ _)],
      by rw [Nat.pow_zero, Nat.mul_one, Nat.mod_eq_of_lt (val32_lt _ _ _ _)],
      fun _ _ _ _ _ _ => rfl, Outs.refl _ _ _, Rest.refl _ _⟩
  rename_i hk0
  refine WP.seq (wp_movw fun s₀ u₀ => WP.block_nil ?_)
  have init : ShiftInv n size m W k base s 0 s₀ :=
    ⟨h.of_upd u₀ (by decide), by rw [u₀.gpr, movw_ofNat (by omega_arith), Nat.sub_zero],
      by rw [u₀.mem, Nat.pow_zero, Nat.mul_one, Nat.mod_eq_of_lt (val32_lt _ _ _ _)],
      by rw [u₀.mem, Nat.pow_zero, Nat.mul_one, Nat.mod_eq_of_lt (val32_lt _ _ _ _)],
      fun _ _ _ _ _ _ => by rw [u₀.mem], by rw [u₀.mem]; exact Outs.refl _ _ _, u₀.rest (by decide)⟩
  refine WP.loop (M := isa) (fun j t => ∃ i, j = k - i ∧ i < k ∧ ShiftInv n size m W k base s i t) ?_ k s₀
    ⟨0, rfl, by omega_arith, init⟩
  rintro j t ⟨i, rfl, hi, I⟩
  refine WP.seq (WP.mono (window2_ok I.context hen hew) fun t₁ ⟨c₁, ⟨w1, w2, _, _, _, V1, V2⟩, keep₁, O₁, R₁⟩ => ?_)
  refine wp_subs (op2_imm (encodable_lt (n := 1) (by decide))) fun t₂ u z => WP.block_nil ?_
  obtain lt₁ : t₁.gpr .lr = BitVec.ofNat 32 (k - i) := by rw [R₁.gpr _ (by decide)]; exact I.counter
  have step : ∀ {E v v' w : Nat}, v = E * 4 ^ i % 2 ^ (32 * W) → v' < 2 ^ (32 * W) →
      v' + w * 2 ^ (32 * W) = 4 * v → v' = E * 4 ^ (i + 1) % 2 ^ (32 * W) := fun {E v v' w} hv hlt hs => by
    rw [← Nat.mod_eq_of_lt hlt, ← Nat.add_mul_mod_self_right v' w, hs, hv, Nat.mul_mod_mod]
    exact congrArg (· % 2 ^ (32 * W)) (by rw [Nat.pow_succ, Nat.mul_comm 4, Nat.mul_assoc])
  have e1 := step I.e1 (val32_lt _ _ _ _) V1
  have e2 := step I.e2 (val32_lt _ _ _ _) V2
  have next : ShiftInv n size m W k base s (i + 1) t₂ :=
    ⟨c₁.of_upd u (by decide), by rw [u.gpr, lt₁, ofNat_sub_one (by omega_arith) (by omega_arith), Nat.sub_sub],
      by rw [u.mem, e1], by rw [u.mem, e2],
      fun j q hr10 h29 hj hq => by rw [u.mem, keep₁ j q hr10 h29 hj hq, I.keep j q hr10 h29 hj hq],
      I.mem.trans (by rw [u.mem]; exact O₁), I.rest.trans ((R₁.mono (by decide)).trans (u.rest (by decide)))⟩
  have hz : t₂.z = decide (k - i = 1) := by
    rw [z, lt₁, ofNat_sub_one (by omega_arith) (by omega_arith), VG.Proof.X25519.Arm.ofNat_beq_zero (by omega_arith)]
    simp only [decide_eq_decide]
    omega_arith
  by_cases hdone : i + 1 = k
  · refine .inl ⟨?_, ?_⟩
    · rw [VG.Proof.X25519.Arm.eval_ne, hz, decide_eq_true (by omega_arith)]; rfl
    · subst hdone
      exact ⟨next.context, next.e1, next.e2, next.keep, next.mem, next.rest⟩
  · refine .inr ⟨?_, k - (i + 1), by omega_arith, i + 1, rfl, by omega_arith, next⟩
    rw [VG.Proof.X25519.Arm.eval_ne, hz, decide_eq_false (by omega_arith)]; rfl

theorem pow4_16 (e : Nat) : 4 ^ (16 * e) = 2 ^ (32 * e) := by
  rw [show (4 : Nat) = 2 ^ 2 from rfl, ← Nat.pow_mul]
  exact congrArg (2 ^ ·) (by omega_arith)

/-- `[slot 9] = [slot 8]^[slot 11] · [slot 28]^[slot 29] mod m`, the exponents
`expWords` words, from one in slot 6 and `R² mod m` in slot 7. -/
theorem exponentiate2_ok {n size m expWords : Nat} {base : Addr} {s : State}
    (h : Context n m base size s) (he : 0 < expWords) (hen : expWords ≤ 2 * n) (hew : expWords ≤ 1024)
    (hone : val32 s.mem base (slot n 6) (2 * n) = 1)
    (hr2 : val32 s.mem base (slot n 7) (2 * n) = 2 ^ (128 * n) % m) :
    WP isa (exponentiate2 umaal n expWords) s fun t =>
      Context n m base size t ∧
      val32 t.mem base (slot n 9) (2 * n) =
        val32 s.mem base (slot n 8) (2 * n) ^ val32 s.mem base (slot n 11) expWords *
          val32 s.mem base (slot n 28) (2 * n) ^ val32 s.mem base (slot n 29) expWords % m ∧
      Outs base (exponentRanges2 n) s.mem t.mem ∧ Rest (.lr :: dclob) s t := by
  have sm := h.small
  obtain nw' : base.toNat + contextBytes n ≤ 2 ^ 32 := by have := h.ws.nowrap; have := h.size_le; omega_arith
  unfold exponentiate2 windows2
  refine WP.seq (WP.mono (table2_ok h hone hr2) fun s₁ ⟨c₁, T₁, Kp₁, O₁, R₁⟩ => ?_)
  obtain one₁ : val32 s₁.mem base (slot n 6) (2 * n) = 1 := by
    rw [Kp₁ 6 (2 * n) (by decide) (Nat.le_refl _), hone]
  refine WP.seq (WP.mono (oneC_ok c₁ ((T₁ 0 (by decide)).trans (by rw [tabv_zero, Nat.one_mul])))
    fun s₂ ⟨c₂, Y₂, O₂, R₂, M₂⟩ => ?_)
  have keep₂ : ∀ (i q : Nat), ((6 ≤ i ∧ i < 9) ∨ i = 11 ∨ (28 ≤ i ∧ i < 30)) → i ≠ 9 → q ≤ 2 * n →
      val32 s₂.mem base (slot n i) q = val32 s.mem base (slot n i) q := fun i q hi h9 hq => by
    rw [M₂ i q (by omega_arith) hq h9, Kp₁ i q hi hq]
  refine WP.seq (wp_movw fun s₃ u₃ => WP.block_nil ?_)
  refine WP.seq (WP.mono (jointLoop_ok (c₂.of_upd u₃ (by decide)) he hen hew
    (b1 := val32 s.mem base (slot n 8) (2 * n)) (b2 := val32 s.mem base (slot n 28) (2 * n))
    (fun j hj => by
      rw [u₃.mem, M₂ _ _ (by omega_arith) (Nat.le_refl _) (by omega_arith)]
      exact T₁ j hj)
    (by rw [u₃.mem]; exact Y₂) (by rw [u₃.gpr, movw_ofNat (by omega_arith)])) fun s₄ I => ?_)
  obtain one₄ : val32 s₄.mem base (slot n 6) (2 * n) = 1 := by
    rw [exponentRanges2_slot I.mem (.inr (.inl rfl)) (Nat.le_refl _) sm, u₃.mem,
      keep₂ 6 (2 * n) (by decide) (by decide) (Nat.le_refl _), hone]
  obtain fin : val32 s₄.mem base (slot n 9) (2 * n) =
      (val32 s.mem base (slot n 28) (2 * n) ^ val32 s.mem base (slot n 29) expWords *
        val32 s.mem base (slot n 8) (2 * n) ^ val32 s.mem base (slot n 11) expWords) * 2 ^ (64 * n) % m := by
    obtain ⟨P1, P2, Y, Q1, Q2⟩ := I.value
    rw [pow4_16] at Q1 Q2
    rw [Y, shifted_out (Nat.two_pow_pos _) (val32_lt s₄.mem base (slot n 11) expWords) Q1,
      shifted_out (Nat.two_pow_pos _) (val32_lt s₄.mem base (slot n 29) expWords) Q2, u₃.mem,
      keep₂ 11 expWords (by decide) (by decide) hen, keep₂ 29 expWords (by decide) (by decide) hen]
  refine WP.mono (lastC_ok I.context one₄ fin) fun t ⟨ct, V, Ot, Rt, _⟩ => ⟨ct, ?_, ?_, ?_⟩
  · rw [V, Nat.mul_comm (val32 s.mem base (slot n 28) (2 * n) ^ _)]
  · have o₃ : Outs base (exponentRanges2 n) s₂.mem s₃.mem := by rw [u₃.mem]; exact Outs.refl _ _ _
    exact (((O₁.trans (exponentRanges2_of O₂ (by decide) (by decide) (by simp only [stride]; omega_using []))).trans
      o₃).trans I.mem).trans (exponentRanges2_wider Ot)
  · exact ((((R₁.mono (by decide)).trans (R₂.mono (by decide))).trans (u₃.rest (by decide))).trans
      (I.rest.mono (by decide))).trans Rt

end VG.Proof.Mont.Arm.Dyn

end

end

/-! ### `Dsa.Arm.ContextCall`, which this module and modules that import it used -/

section

/-! # Calls of shared ARMv7 Montgomery setup -/

@[expose] public section
namespace VG.Proof.Dsa.Arm.Context
open VG VG.Arm VG.Impl.Mont.Arm VG.Impl.Mont.Arm.Dynamic VG.Proof.Mont VG.Proof.Mont.Arm VG.Proof.Mont.Arm.Dyn
open VG.Impl.Dsa.Arm.Context
open VG.Proof.X25519.Arm (Rest wp_mov wp_movw op2_reg)

variable {umaal : Bool}

abbrev callRanges (n : Nat) := Impl.Dsa.Arm.Context.scratch n

/-- The lightweight setup establishes exactly the invariant needed by sums,
subtractions and streaming reduction, without computing unused powers of two. -/
theorem light_ok {s : State} {base : Addr} {size n m : Nat} (hs : Ws s base size)
    (hz : contextBytes n ≤ size) (hn : 0 < n) (hn48 : n ≤ 48)
    (hv : val32 s.mem base (modS n) (2 * n) = m) (hm1 : 1 < m) (hodd : m % 2 = 1) :
    WP isa (light n) s fun t => Context n m base size t ∧
      Outs base (scratch n) s.mem t.mem ∧ Rest dclob s t := by
  have b0 := slot_bound (n := n) (i := 0) (by decide)
  have h0 := slot_header n 0
  have h16 : contextBytes n < 2 ^ 16 := by simp only [contextBytes, slot, stride]; omega_using [hn48]
  have low : w32 s.mem base (slot n 0) % 2 ^ 16 = m % 2 ^ 16 := by
    rw [← hv, val32_mod16 _ _ _ _ (by omega_using [hn])]
    rfl
  refine WP.mono (setupInverse_ok hs (mo := modS n)
    (by simp only [modS, stride] at *; omega_using [hz, b0])
    (by simp only [modS, stride] at *; omega_using [b0, h16]) (by omega_using [hz, b0, h0])
    (by simp only [modS] at *; omega_using [hodd, low])) fun t ⟨wt, I, O, R, _⟩ => ?_
  refine ⟨⟨wt, hz, h16, hn, ?_, hm1, ?_⟩, ?_, R.mono (by decide)⟩
  · rw [O.val32 (by simp only [invO, modS] at *; omega_using [h0])
      (by have := hs.nowrap; simp only [modS, stride] at *; omega_using [b0, h16])]; exact hv
  · rw [Nat.add_mod, Nat.mul_mod, ← low, ← Nat.mul_mod, ← Nat.add_mod]; exact I
  · exact Outs.of_outside O (by simp [scratch, invO])

theorem light_relCT (n : Nat) :
    RelCT isa (VG.Arm.Taint.Agree (wsT false)) (light n) (VG.Arm.Taint.Agree (wsT false)) :=
  erased_relCT (c₀ := .block (setupInverse 0))
    (VG.Taint.hintOf taintU (wsT false) (.block (setupInverse 0)))
    (by kernel_rfl) (wsT_noBase _) (by decide)

theorem light_trace {s₁ s₂ : State} {base : Addr} {size₁ size₂ n : Nat}
    (W₁ : Ws s₁ base size₁) (W₂ : Ws s₂ base size₂) : SameTrace isa (light n) s₁ s₂ :=
  SameTrace.of_relCT (light_relCT n) (agreeBase W₁ W₂)

theorem body_noCalls (n : Nat) : (body umaal n).noCalls = true := by
  cases umaal <;> rfl

theorem head_ok {s : State} (n : Nat) : WP isa (.block (head n)) s fun u =>
    u.gpr .r4 = s.gpr .r12 ∧ u.gpr .r0 = s.gpr .r12 ∧
      u.gpr .r1 = (BitVec.ofNat 16 (contextBytes n / 8)).setWidth 32 ∧
      Rest [.r0, .r1, .r4] s u ∧ u.mem = s.mem :=
  wp_mov (op2_reg s .r12) fun u₁ U₁ => wp_mov (op2_reg u₁ .r12) fun u₂ U₂ => wp_movw fun u U₃ =>
    WP.block_nil ⟨by rw [U₃.other _ (by decide), U₂.other _ (by decide), U₁.gpr],
      by rw [U₃.other _ (by decide), U₂.gpr, U₁.other _ (by decide)], U₃.gpr,
      ((U₁.rest (by decide)).trans (U₂.rest (by decide))).trans (U₃.rest (by decide)),
      by rw [U₃.mem, U₂.mem, U₁.mem]⟩

theorem entry_pre {s u : State} {base : Addr} {size n : Nat} (hs : Ws s base size)
    (hz : contextBytes n ≤ size) (hn48 : n ≤ 48)
    (h0 : u.gpr .r0 = s.gpr .r12) (h1 : u.gpr .r1 = (BitVec.ofNat 16 (contextBytes n / 8)).setWidth 32)
    (hm : u.mem = s.mem) (ho : val32 s.mem base (modS n) (2 * n) % 2 = 1)
    (hM : 1 < val32 s.mem base (modS n) (2 * n)) :
    (setupK n).pre (u.callEntry.withRegions [] [⟨base, contextBytes n⟩]) := by
  have b0 : State.addr (u.callEntry.gpr .r0) = base := by rw [State.callEntry_gpr _ (by decide), h0, hs.wb]
  have l1 : (u.callEntry.gpr .r1).toNat * 8 = contextBytes n := by
    rw [State.callEntry_gpr _ (by decide), h1]; exact Pow.words_eq hn48
  simp only [setupK, State.withRegions_gpr, State.withRegions_rd, State.withRegions_wr,
    State.withRegions_mem, State.callEntry_mem, b0, l1, hm]
  refine ⟨trivial, trivial, ?_, Nat.le_refl _, ho, hM⟩
  rw [State.callEntry_gpr _ (by decide), h0, hs.wb_toNat]
  have := hs.nowrap
  omega_using [hz, this]

theorem call_ok {s : State} {base : Addr} {size n m : Nat} (hs : Ws s base size)
    (hz : contextBytes n ≤ size) (hn : 0 < n) (hn48 : n ≤ 48)
    (hv : val32 s.mem base (modS n) (2 * n) = m) (hm1 : 1 < m) (hodd : m % 2 = 1) :
    WP isa (Impl.Dsa.Arm.Context.call umaal n) s fun t => Context n m base size t ∧
      val32 t.mem base (oneS n) (2 * n) = 1 ∧
      val32 t.mem base (rrS n) (2 * n) = 2 ^ (128 * n) % m ∧
      Outs base (scratch n) s.mem t.mem ∧ Rest (.lr :: dclob) s t := by
  unfold Impl.Dsa.Arm.Context.call
  refine WP.seq (WP.mono (head_ok n) fun u ⟨h4, h0, h1, R₁, M₁⟩ => ?_)
  have W₁ := hs.of_rest R₁ (by decide)
  refine WP.seq (WP.call (k := setupK n) (setupK_correct hn hn48)
    (entry_pre hs hz hn48 h0 h1 M₁ (by rw [hv]; exact hodd) (by rw [hv]; exact hm1))
    (Covers.right (Pow.covers_ctx W₁ hz)) (Pow.covers_ctx W₁ hz)
    (fun v RD WR SP _ P _ post => ?_) (body_noCalls n))
  have B : State.addr (u.callEntry.gpr .r0) = base := by rw [State.callEntry_gpr _ (by decide), h0, hs.wb]
  simp only [setupK, State.withRegions_gpr, State.withRegions_mem, State.callEntry_mem, B, M₁, hv] at post
  obtain ⟨Inv, One, RR, O⟩ := post
  have V4 : v.gpr .r4 = s.gpr .r12 := by rw [P _ (by decide) (by decide), h4]
  refine wp_mov (op2_reg v .r4) fun t U => WP.block_nil ?_
  have W : Ws t base size := ⟨by rw [U.gpr, V4, hs.wb], by rw [U.wr, WR]; exact W₁.wr, hs.nowrap⟩
  have Mod : val32 t.mem base (modS n) (2 * n) = m := by
    rw [U.mem, O.val32 (fun r hr => by
      simp only [scratch, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [modS, oneS, rrS, tmpS, accS, resS, slot, stride] <;> omega_using [])
      (by have := hs.nowrap; simp only [modS, contextBytes, slot, stride] at *; omega_using [hn48])]
    exact hv
  refine ⟨⟨W, hz, by simp only [contextBytes, slot, stride]; omega_using [hn48], hn, Mod, hm1,
    by rw [U.mem]; exact Inv⟩, by rw [U.mem]; exact One, by rw [U.mem]; exact RR,
    by rw [U.mem]; exact O, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro r hr
    have H : r = .r11 ∨ r = .r12 := by revert hr; cases r <;> decide
    rcases H with rfl | rfl
    · rw [U.other _ (by decide), P _ (by decide) (by decide), R₁.gpr _ (by decide)]
    · rw [U.gpr, V4]
  · rw [U.rd, RD, R₁.rd]
  · rw [U.wr, WR, R₁.wr]
  · rw [U.sp, SP, R₁.sp]

theorem call_trace {s₁ s₂ : State} {base : Addr} {size₁ size₂ n : Nat}
    (W₁ : Ws s₁ base size₁) (W₂ : Ws s₂ base size₂) (Z₁ : contextBytes n ≤ size₁)
    (Z₂ : contextBytes n ≤ size₂) (hn : 0 < n) (hn48 : n ≤ 48)
    (O₁ : val32 s₁.mem base (modS n) (2 * n) % 2 = 1) (M₁ : 1 < val32 s₁.mem base (modS n) (2 * n))
    (O₂ : val32 s₂.mem base (modS n) (2 * n) % 2 = 1) (M₂ : 1 < val32 s₂.mem base (modS n) (2 * n))
    (T : val32 s₁.mem base (modS n) (2 * n) = val32 s₂.mem base (modS n) (2 * n)) :
    SameTrace isa (Impl.Dsa.Arm.Context.call umaal n) s₁ s₂ := by
  have nothing : ∀ a b : State, VG.Arm.Taint.Agree (Taint.ofRegs []) a b :=
    fun _ _ => Taint.agree_ofRegs fun _ h => nomatch h
  unfold Impl.Dsa.Arm.Context.call
  refine SameTrace.seq (SameTrace.of_relCT
    (erased_relCT (τ := Taint.ofRegs []) (σ := Taint.ofRegs [])
      (c₀ := .block [.mov .r4 (.reg .r12), .mov .r0 (.reg .r12), .movw .r1 0])
      (.block []) rfl (Taint.noBase_ofRegs _) (by decide)) (nothing _ _))
    (head_ok n) (head_ok n) fun u₁ u₂ ⟨_, h0₁, h1₁, R₁, H₁⟩ ⟨_, h0₂, h1₂, R₂, H₂⟩ => ?_
  refine SameTrace.of_relCT (P := fun a b => a = u₁ ∧ b = u₂) (RelCT.seq
    (RelCT.call (setupK_correct hn hn48) (setupK_ct n hn hn48) [] [⟨base, contextBytes n⟩] ?_)
    ((relCT_of_check (τ := Taint.ofRegs []) (σ := Taint.ofRegs []) (h := .block []) (by decide)).mono
      (fun _ _ _ => nothing _ _) fun _ _ _ => trivial)) ⟨rfl, rfl⟩
  rintro a b ⟨rfl, rfl⟩
  have b₁ : State.addr (a.callEntry.gpr .r0) = base := by rw [State.callEntry_gpr _ (by decide), h0₁, W₁.wb]
  have b₂ : State.addr (b.callEntry.gpr .r0) = base := by rw [State.callEntry_gpr _ (by decide), h0₂, W₂.wb]
  refine ⟨entry_pre W₁ Z₁ hn48 h0₁ h1₁ H₁ O₁ M₁, entry_pre W₂ Z₂ hn48 h0₂ h1₂ H₂ O₂ M₂, ⟨?_, ?_⟩,
    Covers.right (Pow.covers_ctx (W₁.of_rest R₁ (by decide)) Z₁), Pow.covers_ctx (W₁.of_rest R₁ (by decide)) Z₁,
    Covers.right (Pow.covers_ctx (W₂.of_rest R₂ (by decide)) Z₂), Pow.covers_ctx (W₂.of_rest R₂ (by decide)) Z₂⟩
  · simp only [State.withRegions_gpr]
    rw [State.callEntry_gpr _ (by decide), State.callEntry_gpr _ (by decide), h0₁, h0₂]
    exact BitVec.eq_of_toNat_eq (by rw [W₁.wb_toNat, W₂.wb_toNat])
  · simp only [State.withRegions_gpr, State.withRegions_mem, State.callEntry_mem, b₁, b₂, H₁, H₂]
    exact T

end VG.Proof.Dsa.Arm.Context

end

end

/-!
# DSA's exponentiation as a function on 32-bit ARM: its code

`vg_dsa_pow_{n}_{e}` (`Impl/Dsa/Arm/Pow.lean`) saves the registers it uses
in the header (`stores_ok`), sets up the context and exponentiates, and
loads them back (`loads_ok`): `body_ok`.
-/

@[expose] public section

namespace VG.Proof.Dsa.Arm.Pow

open VG VG.Arm VG.Impl.Mont.Arm VG.Impl.Mont.Arm.Dynamic VG.Proof.Mont VG.Proof.Mont.Arm VG.Proof.Mont.Arm.Dyn
open VG.Impl.Dsa.Arm.Pow
open VG.Proof.X25519.Arm (Rest Upd Mupd wp_mov wp_str wp_ldr op2_reg)

variable {umaal : Bool}

theorem exponent2_scratch (n : Nat) :
    ∀ r ∈ exponentRanges2 n, ∃ r' ∈ scratch n, r'.1 ≤ r.1 ∧ r.1 + r.2 ≤ r'.1 + r'.2 :=
  within_scratch (by
    simp only [exponentRanges2, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true,
      contextBytes, slot, stride]
    omega_arith)

/-! ## `vg_dsa_pow_table_{n}` -/

theorem slotsP_eq : slotsP =
    [(.r4, 0), (.r5, 4), (.r6, 8), (.r7, 12), (.r8, 16), (.r9, 20), (.r10, 24), (.lr, 28)] := rfl

/-- Stores of registers at offsets of `p`, which is `K` bytes into the working space. -/
theorem storesP_ok {base : Addr} {size K : Nat} {p : Reg} :
    ∀ (l : List (Reg × Nat)) {s : State}, Ws s base size → s.gpr p = s.gpr .r12 + BitVec.ofNat 32 K →
      (∀ x ∈ l, x.2 < 4096 ∧ K + x.2 + 4 ≤ size) → Apart l →
      WP isa (.block (l.map fun (r, o) => .str r p o)) s fun t =>
        (∀ x ∈ l, t.mem.readW (off base (K + x.2)) 32 = s.gpr x.1) ∧
        Outs base (l.map fun x => (K + x.2, 4)) s.mem t.mem ∧ Rest [] s t
  | [], s, _, _, _, _ => WP.block_nil ⟨(fun _ h => nomatch h), Outs.refl _ _ _, Rest.refl _ _⟩
  | (r, o) :: l, s, hs, hp, hf, ha => by
    have nw := hs.nowrap
    obtain ⟨ho, ho'⟩ := hf _ (List.mem_cons_self ..)
    refine wp_str ho (hs.ea hp (by omega_using [ho'])) (hs.write ho') fun s₁ m₁ => ?_
    have ha' := List.pairwise_cons.mp ha
    refine WP.mono (storesP_ok l (hs.of_mupd m₁) (by rw [m₁.gpr]; exact hp)
      (fun x hx => hf x (List.mem_cons_of_mem _ hx)) ha'.2)
      fun t ⟨V, O, R⟩ => ⟨fun x hx => ?_, ?_, (m₁.rest _).trans R⟩
    · rcases List.mem_cons.mp hx with rfl | hx
      · have k : t.mem.readW (off base (K + o)) 32 = s₁.mem.readW (off base (K + o)) 32 :=
          Mem.readW_congr fun i hi => O _ fun w hw => by
            obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hw
            have := ha'.1 y hy
            have := (hf y (List.mem_cons_of_mem _ hy)).2
            rw [ofs_off base (by omega)]; omega
        rw [k, m₁.mem]
        exact Mem.readW_writeW_self32 _ _ _
      · rw [V x hx, m₁.gpr]
    · intro x hx
      rw [O x fun w hw => hx w (List.mem_cons_of_mem _ hw), m₁.mem]
      exact writeW32_outside _ _ _ (by omega) x (hx _ (List.mem_cons_self ..))

/-- Loads of distinct registers, neither `r12` nor `p`, from offsets of `p`, which is `K` bytes
into the working space. -/
theorem loadsP_ok {base : Addr} {size K : Nat} {p : Reg} :
    ∀ (l : List (Reg × Nat)) {s : State}, Ws s base size → s.gpr p = s.gpr .r12 + BitVec.ofNat 32 K →
      (∀ x ∈ l, x.2 < 4096 ∧ K + x.2 + 4 ≤ size) → (∀ x ∈ l, x.1 ≠ .r12 ∧ x.1 ≠ p) →
      (l.map (·.1)).Nodup →
      WP isa (.block (l.map fun (r, o) => .ldr r p o)) s fun t =>
        (∀ x ∈ l, t.gpr x.1 = s.mem.readW (off base (K + x.2)) 32) ∧ Rest (l.map (·.1)) s t ∧ t.mem = s.mem
  | [], s, _, _, _, _, _ => WP.block_nil ⟨(fun _ h => nomatch h), Rest.refl _ _, rfl⟩
  | (r, o) :: l, s, hs, hp, hf, h12, hd => by
    have nw := hs.nowrap
    obtain ⟨ho, ho'⟩ := hf _ (List.mem_cons_self ..)
    obtain ⟨hr12, hrp⟩ := h12 _ (List.mem_cons_self ..)
    refine wp_ldr ho (hs.ea hp (by omega_using [ho'])) (hs.read ho') fun s₁ v₁ => ?_
    have hd' := List.nodup_cons.mp hd
    refine WP.mono (loadsP_ok l (hs.of_upd v₁ hr12)
      (by rw [v₁.other _ (Ne.symm hrp), v₁.other _ (Ne.symm hr12)]; exact hp)
      (fun x hx => hf x (List.mem_cons_of_mem _ hx)) (fun x hx => h12 x (List.mem_cons_of_mem _ hx)) hd'.2)
      fun t ⟨V, R, M⟩ => ⟨fun x hx => ?_, ?_, M.trans v₁.mem⟩
    · rcases List.mem_cons.mp hx with rfl | hx
      · rw [R.gpr _ hd'.1, v₁.gpr]
      · rw [V x hx, v₁.mem]
    · exact (v₁.rest (List.mem_cons_self ..)).trans (R.mono fun _ h => List.mem_cons_of_mem _ h)

theorem slotsP_fit {n size : Nat} (hz : contextBytes n ≤ size) (hn : 0 < n) :
    ∀ x ∈ slotsP, x.2 < 4096 ∧ base2S n + x.2 + 4 ≤ size := by
  intro x hx
  simp only [slotsP_eq, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by decide, by simp only [base2S, contextBytes, slot, stride] at *; omega_arith⟩

theorem slotsP_apart : Apart slotsP := by unfold Apart; decide

theorem slotsP_regs : ∀ x ∈ slotsP, x.1 ≠ .r12 ∧ x.1 ≠ .r0 := by decide

theorem slotsP_nodup : (slotsP.map (·.1)).Nodup := by decide

/-- The words the function saves its registers in: slot 28's first 32 bytes. -/
theorem slotsP_words {n : Nat} :
    ∀ r ∈ slotsP.map (fun x => (base2S n + x.2, 4)), base2S n ≤ r.1 ∧ r.1 + r.2 ≤ base2S n + 32 := by
  simp only [slotsP_eq, List.map_cons, List.map_nil, List.forall_mem_cons, List.not_mem_nil,
    false_imp_iff, implies_true, and_true]
  omega_arith

/-- What the function changes: slot 28's first 32 bytes and the exponentiation's own slots. -/
def scratchP (n : Nat) : List (Nat × Nat) :=
  [(base2S n, 32), (slot n 1, 5 * stride n), (slot n 8, 20 * stride n)]

theorem scratchP_scratch {n : Nat} (hn : 0 < n) :
    ∀ r ∈ scratchP n, ∃ r' ∈ scratch n, r'.1 ≤ r.1 ∧ r.1 + r.2 ≤ r'.1 + r'.2 :=
  within_scratch (by
    simp only [scratchP, base2S, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
      and_true, contextBytes, slot, stride]
    omega_arith)

theorem exponent_scratchP (n : Nat) : ∀ r ∈ exponentRanges n, r ∈ scratchP n := by
  simp [exponentRanges, scratchP]

/-- The registers in slot 28. -/
theorem saveP_ok {s : State} {base : Addr} {size n : Nat} (E : Entry s base size)
    (hz : contextBytes n ≤ size) (hn : 0 < n) (h16 : contextBytes n < 2 ^ 16) :
    WP isa (saveP n) s fun t => Ws t base size ∧
      (∀ x ∈ slotsP, t.mem.readW (off base (base2S n + x.2)) 32 = s.gpr x.1) ∧
      Outs base [(base2S n, 32)] s.mem t.mem ∧ Rest [.r0, .r12] s t := by
  have nw := E.nowrap
  have b28 := slot_bound (n := n) (i := 28) (by decide)
  have hk : base2S n < 2 ^ 16 := by simp only [base2S]; omega_arith
  have w := slotsP_words (n := n)
  unfold saveP
  refine WP.seq (wp_mov (op2_reg s .r0) fun s₁ u₁ => WP.block_nil ?_)
  have w₁ : Ws s₁ base size := ⟨by rw [u₁.gpr]; exact E.wb, u₁.wr ▸ E.wr, nw⟩
  refine wp_ptr (d := .r0) (by decide) hk fun s₃ u₃ => ?_
  have w₃ := w₁.of_upd u₃ (by decide)
  refine WP.mono (storesP_ok slotsP w₃ (by rw [u₃.gpr, u₃.other _ (by decide)]) (slotsP_fit hz hn) slotsP_apart)
    fun t ⟨S, O, R⟩ => ⟨w₃.of_rest R (by decide), fun x hx => ?_, ?_, ?_⟩
  · rw [S x hx, u₃.other _ (slotsP_regs x hx).2, u₁.other _ (slotsP_regs x hx).1]
  · rw [← u₁.mem, ← u₃.mem]
    exact outs_within O fun r hr => ⟨(base2S n, 32), by simp, (w r hr).1, (w r hr).2⟩
  · exact ((u₁.rest (by decide)).trans (u₃.rest (by decide))).trans (R.mono (by decide))

/-- The registers back. -/
theorem restoreP_ok {s : State} {base : Addr} {size n : Nat} (W : Ws s base size)
    (hz : contextBytes n ≤ size) (hn : 0 < n) (h16 : contextBytes n < 2 ^ 16) :
    WP isa (restoreP n) s fun t =>
      (∀ x ∈ slotsP, t.gpr x.1 = s.mem.readW (off base (base2S n + x.2)) 32) ∧
      Rest (.r0 :: slotsP.map (·.1)) s t ∧ t.mem = s.mem ∧ Ws t base size := by
  have b28 := slot_bound (n := n) (i := 28) (by decide)
  have hk : base2S n < 2 ^ 16 := by simp only [base2S]; omega_arith
  unfold restoreP
  refine wp_ptr (d := .r0) (by decide) hk fun s₁ u₁ => ?_
  have w₁ := W.of_upd u₁ (by decide)
  refine WP.mono (loadsP_ok slotsP w₁ (by rw [u₁.gpr, u₁.other _ (by decide)]) (slotsP_fit hz hn) slotsP_regs
    slotsP_nodup) fun t ⟨L, R, M⟩ => ⟨fun x hx => by rw [L x hx, u₁.mem], ?_, by rw [M, u₁.mem],
      w₁.of_rest R (by decide)⟩
  exact (u₁.rest (by decide)).trans (R.mono (by decide))

/-- `vg_dsa_pow_table_{n}`: the table of the base in slot 8 and `R mod m` in slot 9; the context and
the exponent are kept. -/
theorem bodyP_ok {s : State} {base : Addr} {size n m e : Nat} (E : Entry s base size)
    (hz : contextBytes n ≤ size) (h16 : contextBytes n < 2 ^ 16) (hn : 0 < n) (hen : e ≤ 2 * n)
    (hv : val32 s.mem base (slot n 0) (2 * n) = m) (hm1 : 1 < m)
    (hinv : (m * w32 s.mem base invO + 1) % 2 ^ 16 = 0)
    (hone : val32 s.mem base (slot n 6) (2 * n) = 1)
    (hr2 : val32 s.mem base (slot n 7) (2 * n) = 2 ^ (128 * n) % m) :
    WP isa (bodyP umaal n) s fun t =>
      Tab n m (val32 s.mem base (slot n 8) (2 * n)) 16 base t.mem ∧
      val32 t.mem base (slot n 9) (2 * n) = 2 ^ (64 * n) % m ∧
      val32 t.mem base (slot n 11) e = val32 s.mem base (slot n 11) e ∧
      Outs base (scratchP n) s.mem t.mem ∧ (∀ r ∈ preserved, t.gpr r = s.gpr r) ∧
      t.sp = s.sp ∧ t.rd = s.rd ∧ t.wr = s.wr := by
  have nw := E.nowrap
  have c256 : 256 ≤ contextBytes n := by simp only [contextBytes, slot, stride]; omega_arith
  have b28 := slot_bound (n := n) (i := 28) (by decide)
  have st : stride n = 8 * n + 8 := rfl
  have hk : base2S n < 2 ^ 16 := by simp only [base2S]; omega_arith
  have w := slotsP_words (n := n)
  unfold bodyP
  refine WP.seq (WP.mono (saveP_ok E hz hn h16) fun s₄ ⟨w₄, S₄, O₄, R₄⟩ => ?_)
  have away : ∀ {d k : Nat}, 48 ≤ d → d + 4 * k ≤ base2S n →
      val32 s₄.mem base d k = val32 s.mem base d k := fun {d k} hd hd' =>
    O₄.val32 (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; omega_arith)
      (by omega_arith)
  have aw : ∀ {i q : Nat}, i < 28 → q ≤ 2 * n → val32 s₄.mem base (slot n i) q = val32 s.mem base (slot n i) q :=
    fun {i q} hi hq => away (by have := slot_header n i; omega_arith) (by
      have := slot_le (n := n) (i := i) (j := 28) hi; simp only [base2S] at *; omega_arith)
  obtain inv₄ : w32 s₄.mem base invO = w32 s.mem base invO := by
    unfold w32
    rw [outs_readW O₄ (by
        simp only [invO, base2S, slot, stride, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
          implies_true, and_true]
        omega_arith) (by simp only [invO]; omega_arith)]
  have c₄ : Context n m base size s₄ :=
    ⟨w₄, hz, h16, hn, by rw [aw (by decide) (Nat.le_refl _)]; exact hv, hm1, by rw [inv₄]; exact hinv⟩
  have sm := c₄.small
  refine WP.seq (WP.mono (table_ok c₄ hen (by rw [aw (by decide) (Nat.le_refl _)]; exact hone)
    (by rw [aw (by decide) (Nat.le_refl _)]; exact hr2)) fun s₅ ⟨c₅, T₅, E₅, O₅, R₅⟩ => ?_)
  refine WP.seq (WP.mono (oneC_ok c₅ ((T₅ 0 (by decide)).trans (by rw [Nat.pow_zero, Nat.one_mul])))
    fun s₆ ⟨c₆, Y₆, K₆, R₆, M₆⟩ => ?_)
  have O₆ : Outs base (exponentRanges n) s₅.mem s₆.mem :=
    exponentRanges_of K₆ (by decide) (by decide) (by omega_arith)
  have hdr : ∀ {d : Nat}, (d + 4 ≤ 256 ∨ (base2S n ≤ d ∧ d + 4 ≤ contextBytes n)) →
      s₆.mem.readW (off base d) 32 = s₄.mem.readW (off base d) 32 := fun hd => by
    rw [outs_readW O₆ (by
        simp only [exponentRanges, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
          and_true, base2S, contextBytes, slot, stride] at *
        omega_arith) (by omega_arith),
      outs_readW O₅ (by
        simp only [exponentRanges, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
          and_true, base2S, contextBytes, slot, stride] at *
        omega_arith) (by omega_arith)]
  refine WP.mono (restoreP_ok c₆.ws hz hn h16) fun t ⟨L, Rt, Mt, _⟩ =>
    ⟨fun j hj => ?_, by rw [Mt]; exact Y₆, ?_, ?_, fun r hr => ?_, ?_, ?_, ?_⟩
  · rw [Mt, M₆ _ _ (by omega_arith) (Nat.le_refl _) (by omega_arith),
      ← aw (i := 8) (by decide) (Nat.le_refl _)]
    exact T₅ j hj
  · rw [Mt, M₆ _ _ (by decide) hen (by decide), E₅, aw (by decide) hen]
  · rw [Mt]
    exact (O₄.mono (by simp [scratchP])).trans ((O₅.trans O₆).mono (exponent_scratchP n))
  · have P : r = .r11 ∨ ∃ x ∈ slotsP, x.1 = r := by
      simp only [preserved, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [slotsP_eq]
    rcases P with rfl | ⟨x, hx, rfl⟩
    · rw [Rt.gpr _ (by decide), R₆.gpr _ (by decide), R₅.gpr _ (by decide), R₄.gpr _ (by decide)]
    · have := w _ (List.mem_map_of_mem (f := fun x => (base2S n + x.2, 4)) hx)
      simp only at this
      have b28 := slot_bound (n := n) (i := 28) (by decide)
      have e : x.2 + 4 ≤ 32 := by have := this.2; omega_arith
      rw [L x hx, hdr (.inr ⟨this.1, by simp only [base2S, contextBytes, slot, stride] at *; omega_arith⟩), S₄ x hx]
  · rw [Rt.sp, R₆.sp, R₅.sp, R₄.sp]
  · rw [Rt.rd, R₆.rd, R₅.rd, R₄.rd]
  · rw [Rt.wr, R₆.wr, R₅.wr, R₄.wr]

/-- The table function's contract: the context at `r0` (its modulus, `m'`, `R² mod m` and one), and
the base in slot 8; the exponent of `e` words in slot 11 is kept. -/
def tabPK (n e : Nat) : Contract isa where
  pre s :=
    let base := State.addr (s.gpr .r0)
    let M := val32 s.mem base (slot n 0) (2 * n)
    s.rd = [] ∧ s.wr = [⟨base, contextBytes n⟩] ∧ (s.gpr .r0).toNat + contextBytes n ≤ 2 ^ 32 ∧
      1 < M ∧ (M * w32 s.mem base invO + 1) % 2 ^ 16 = 0 ∧ val32 s.mem base (slot n 6) (2 * n) = 1 ∧
      val32 s.mem base (slot n 7) (2 * n) = 2 ^ (128 * n) % M
  post s t :=
    let base := State.addr (s.gpr .r0)
    let M := val32 s.mem base (slot n 0) (2 * n)
    Tab n M (val32 s.mem base (slot n 8) (2 * n)) 16 base t.mem ∧
      val32 t.mem base (slot n 9) (2 * n) = 2 ^ (64 * n) % M ∧
      val32 t.mem base (slot n 11) e = val32 s.mem base (slot n 11) e ∧
      Outs base (scratchP n) s.mem t.mem
  pub s t := s.gpr .r0 = t.gpr .r0

theorem tabPK_correct {n e : Nat} (hn : 0 < n) (hn48 : n ≤ 48) (hen : e ≤ 2 * n) (s : State)
    (h : (tabPK n e).pre s) :
    ∃ tr t, Exec isa (bodyP umaal n) s tr t ∧ abiPreserved s t ∧ (tabPK n e).post s t := by
  obtain ⟨c44, c12016⟩ := contextBytes_bounds hn48
  have E : Entry s (State.addr (s.gpr .r0)) (contextBytes n) :=
    ⟨rfl, ⟨_, Nat.le_refl _, by omega_arith, by rw [h.2.1]; exact List.mem_singleton_self _⟩,
      by rw [VG.Proof.X25519.Arm.addr_toNat]; exact h.2.2.1⟩
  obtain ⟨-, -, -, hm1, hinv, hone, hr2⟩ := h
  obtain ⟨tr, t, ex, T, Y, X, O, P, hsp, -, -⟩ :=
    bodyP_ok (umaal := umaal) E (Nat.le_refl _) (by omega_arith) hn hen rfl hm1 hinv hone hr2
  exact ⟨tr, t, ex, ⟨P, hsp⟩, T, Y, X, O⟩

theorem saveP_relCT (n : Nat) :
    RelCT isa (VG.Arm.Taint.Agree (VG.Arm.Taint.ofRegs [.r0])) (saveP n) (VG.Arm.Taint.Agree (wsT false)) := by
  obtain ⟨h, H⟩ : ∃ h, (VG.Taint.check taintU (wsT false)
      (.block (ptr .r0 (base2S 1) ++ slotsP.map fun (r, o) => .str r .r0 o)) h).map
      (taintU.le (wsT false)) = some true := ⟨_, by taint_decide⟩
  unfold saveP
  exact RelCT.seq (relCT_of_check (τ := VG.Arm.Taint.ofRegs [.r0]) (σ := wsT false) (h := .block [])
    (by decide)) (erased_relCT h (by simp only [Code.eraseOff, ptr, List.map_append, List.map_cons, List.map_nil, Instr.eraseOff, slotsP_eq]) (wsT_noBase _) H)

theorem restoreP_relCT (n : Nat) :
    RelCT isa (VG.Arm.Taint.Agree (wsT false)) (restoreP n) (fun _ _ => True) := by
  obtain ⟨h, H⟩ : ∃ h, (VG.Taint.check taintU (wsT false)
      (.block (ptr .r0 (base2S 1) ++ slotsP.map fun (r, o) => .ldr r .r0 o)) h).map
      (taintU.le (wsT false)) = some true := ⟨_, by taint_decide⟩
  unfold restoreP
  exact (erased_relCT h (by simp only [Code.eraseOff, ptr, List.map_append, List.map_cons, List.map_nil, Instr.eraseOff, slotsP_eq]) (wsT_noBase _) H).mono
    (fun _ _ h => h) fun _ _ _ => trivial

/-- The table function is constant time: its code depends only on the working space's base. -/
theorem tabPK_ct (n e : Nat) :
    ConstantTime isa (tabPK n e).pre (tabPK n e).pub (bodyP umaal n) := by
  have H : RelCT isa (VG.Arm.Taint.Agree (VG.Arm.Taint.ofRegs [.r0])) (bodyP umaal n) (fun _ _ => True) := by
    obtain ⟨h₁, H₁⟩ : ∃ h, (VG.Taint.check taintU (wsT false) (table umaal 1) h).map
        (taintU.le (wsT false)) = some true := by cases umaal <;> exact ⟨_, by taint_decide⟩
    unfold bodyP
    exact RelCT.seq (saveP_relCT n) (RelCT.seq (relCT_of_check (σ := wsT false) (h := h₁)
      (check_erased_map (table_eraseOff n) (wsT_noBase _) H₁))
      (RelCT.seq (oneC_relCT n) (restoreP_relCT n)))
  refine SameTrace.constantTime fun s₁ s₂ _ _ E0 => ?_
  exact SameTrace.of_relCT H (VG.Arm.Taint.agree_ofRegs fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr; exact E0)

theorem bodyP_noFrames (n : Nat) : (bodyP umaal n).noFrames = true := by
  cases umaal <;> rfl

theorem headP_ok {s : State} : WP isa (.block [.mov .r10 (.reg .r12), .mov .r0 (.reg .r12)]) s fun u =>
    u.gpr .r10 = s.gpr .r12 ∧ u.gpr .r0 = s.gpr .r12 ∧ Rest [.r0, .r10] s u ∧ u.mem = s.mem :=
  wp_mov (op2_reg s .r12) fun u₁ U₁ => wp_mov (op2_reg u₁ .r12) fun u U₂ =>
    WP.block_nil ⟨by rw [U₂.other _ (by decide), U₁.gpr], by rw [U₂.gpr, U₁.other _ (by decide)],
      (U₁.rest (by decide)).trans (U₂.rest (by decide)), by rw [U₂.mem, U₁.mem]⟩

theorem entryP_pre {s u : State} {base : Addr} {size n e m : Nat} (h : Context n m base size s)
    (h0 : u.gpr .r0 = s.gpr .r12) (hm : u.mem = s.mem)
    (hone : val32 s.mem base (slot n 6) (2 * n) = 1)
    (hr2 : val32 s.mem base (slot n 7) (2 * n) = 2 ^ (128 * n) % m) :
    (tabPK n e).pre (u.callEntry.withRegions [] [⟨base, contextBytes n⟩]) := by
  have b0 : State.addr (u.callEntry.gpr .r0) = base := by rw [State.callEntry_gpr _ (by decide), h0, h.ws.wb]
  simp only [tabPK, State.withRegions_gpr, State.withRegions_rd, State.withRegions_wr,
    State.withRegions_mem, State.callEntry_mem, b0, hm, h.modulus]
  refine ⟨trivial, trivial, ?_, h.gt_one, h.inverse, hone, hr2⟩
  rw [State.callEntry_gpr _ (by decide), h0, h.ws.wb_toNat]
  have := h.ws.nowrap
  have := h.size_le
  omega_arith

/-- A call of the table function: its working space `r12`, kept in `r10`. -/
theorem callP_ok {s : State} {base : Addr} {size n e m : Nat} (h : Context n m base size s)
    (hn48 : n ≤ 48) (hen : e ≤ 2 * n)
    (hone : val32 s.mem base (slot n 6) (2 * n) = 1)
    (hr2 : val32 s.mem base (slot n 7) (2 * n) = 2 ^ (128 * n) % m) :
    WP isa (callP umaal n) s fun t => Context n m base size t ∧
      Tab n m (val32 s.mem base (slot n 8) (2 * n)) 16 base t.mem ∧
      val32 t.mem base (slot n 9) (2 * n) = 2 ^ (64 * n) % m ∧
      val32 t.mem base (slot n 11) e = val32 s.mem base (slot n 11) e ∧
      Outs base (scratchP n) s.mem t.mem ∧ Rest (.lr :: dclob) s t ∧ t.gpr .r10 = t.gpr .r12 := by
  unfold callP
  refine WP.seq (WP.mono headP_ok fun u ⟨hr10, h0, R₁, M₁⟩ => ?_)
  have W₁ := h.ws.of_rest R₁ (by decide)
  refine WP.seq (WP.callCalls (k := tabPK n e) (tabPK_correct h.n0 hn48 hen)
    (entryP_pre h h0 M₁ hone hr2)
    (Covers.right (covers_ctx W₁ h.size_le)) (covers_ctx W₁ h.size_le)
    (fun v RD WR SP _ P _ post => ?_) (bodyP_noFrames n))
  have B : State.addr (u.callEntry.gpr .r0) = base := by rw [State.callEntry_gpr _ (by decide), h0, h.ws.wb]
  simp only [tabPK, State.withRegions_gpr, State.withRegions_mem, State.callEntry_mem, B, M₁, h.modulus] at post
  obtain ⟨T, Y, X, O⟩ := post
  have V11 : v.gpr .r10 = s.gpr .r12 := by rw [P _ (by decide) (by decide), hr10]
  refine wp_mov (op2_reg v .r10) fun t U => WP.block_nil ?_
  have W : Ws t base size := ⟨by rw [U.gpr, V11, h.ws.wb], by rw [U.wr, WR]; exact W₁.wr, h.ws.nowrap⟩
  have sm := h.small
  have nw := h.ws.nowrap
  have hz := h.size_le
  have Mod : val32 t.mem base (slot n 0) (2 * n) = m := by
    rw [U.mem, O.val32 (by
      simp only [scratchP, base2S, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true,
        slot, stride]
      omega_arith) (by simp only [contextBytes, slot, stride] at *; omega_arith)]
    exact h.modulus
  have Inv : w32 t.mem base invO = w32 s.mem base invO := by
    unfold w32
    rw [U.mem, outs_readW O (by
      simp only [scratchP, base2S, invO, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
        and_true, slot, stride]
      omega_arith) (by simp only [invO]; omega_arith)]
  refine ⟨⟨W, h.size_le, h.small, h.n0, Mod, h.gt_one, by rw [Inv]; exact h.inverse⟩,
    by rw [U.mem]; exact T, by rw [U.mem]; exact Y, by rw [U.mem]; exact X, by rw [U.mem]; exact O,
    ⟨?_, ?_, ?_, ?_⟩, by rw [U.gpr, U.other _ (by decide), V11]⟩
  · intro r hr
    have H : r = .r11 ∨ r = .r12 := by revert hr; cases r <;> decide
    rcases H with rfl | rfl
    · rw [U.other _ (by decide), P _ (by decide) (by decide), R₁.gpr _ (by decide)]
    · rw [U.gpr, V11]
  · rw [U.rd, RD, R₁.rd]
  · rw [U.wr, WR, R₁.wr]
  · rw [U.sp, SP, R₁.sp]

/-- `[slot 9] = [slot 8]^[slot 11] mod m`, the exponent `e` words, from one in slot 6 and
`R² mod m` in slot 7: the table and `R mod m` from the table function, then `vg_dsa_windows_{n}`. -/
theorem exponentiateP_ok {n size m e : Nat} {base : Addr} {s : State}
    (h : Context n m base size s) (hn48 : n ≤ 48) (he : 0 < e) (hen : e ≤ 2 * n)
    (hone : val32 s.mem base (slot n 6) (2 * n) = 1)
    (hr2 : val32 s.mem base (slot n 7) (2 * n) = 2 ^ (128 * n) % m) :
    WP isa (exponentiateP umaal n e) s fun t =>
      Context n m base size t ∧
      val32 t.mem base (slot n 9) (2 * n) =
        val32 s.mem base (slot n 8) (2 * n) ^ val32 s.mem base (slot n 11) e % m ∧
      Outs base (linkRange :: scratchP n) s.mem t.mem ∧ Rest (.lr :: dclob) s t := by
  have sm := h.small
  unfold exponentiateP
  refine WP.seq (WP.mono (callP_ok h hn48 hen hone hr2) fun s₂ ⟨c₂, T₂, Y₂, E₂, O₂, R₂, _⟩ => ?_)
  obtain one₂ : val32 s₂.mem base (slot n 6) (2 * n) = 1 := by
    rw [O₂.val32 (by
      simp only [scratchP, base2S, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true,
        slot, stride]
      omega_arith) (by have := h.ws.nowrap; have := h.size_le; simp only [contextBytes, slot, stride] at *; omega_arith),
      hone]
  refine WP.mono (windowsCall_ok c₂ hn48 he hen T₂ Y₂ one₂) fun t ⟨ct, Vt, Ot, Rt⟩ =>
    ⟨ct, by rw [Vt, E₂], (O₂.mono fun _ h => List.mem_cons_of_mem _ h).trans (Ot.mono fun r hr => ?_), R₂.trans Rt⟩
  rcases List.mem_cons.mp hr with rfl | hr
  · exact List.mem_cons_self ..
  · exact List.mem_cons_of_mem _ (exponent_scratchP n r hr)

theorem callP_trace {s₁ s₂ : State} {base : Addr} {size₁ size₂ n m₁ m₂ : Nat}
    (C₁ : Context n m₁ base size₁ s₁) (C₂ : Context n m₂ base size₂ s₂) (hn48 : n ≤ 48)
    (one₁ : val32 s₁.mem base (slot n 6) (2 * n) = 1)
    (rr₁ : val32 s₁.mem base (slot n 7) (2 * n) = 2 ^ (128 * n) % m₁)
    (one₂ : val32 s₂.mem base (slot n 6) (2 * n) = 1)
    (rr₂ : val32 s₂.mem base (slot n 7) (2 * n) = 2 ^ (128 * n) % m₂) :
    SameTrace isa (callP umaal n) s₁ s₂ := by
  have nothing : ∀ a b : State, VG.Arm.Taint.Agree (VG.Arm.Taint.ofRegs []) a b :=
    fun _ _ => VG.Arm.Taint.agree_ofRegs fun _ h => nomatch h
  unfold callP
  refine SameTrace.seq (SameTrace.of_relCT
    (relCT_of_check (τ := VG.Arm.Taint.ofRegs []) (σ := VG.Arm.Taint.ofRegs []) (h := .block []) (by decide))
    (nothing _ _)) headP_ok headP_ok fun u₁ u₂ ⟨_, h0₁, R₁, H₁⟩ ⟨_, h0₂, R₂, H₂⟩ => ?_
  refine SameTrace.of_relCT (P := fun a b => a = u₁ ∧ b = u₂) (RelCT.seq
    (RelCT.call (tabPK_correct (e := 0) C₁.n0 hn48 (Nat.zero_le _)) (tabPK_ct n 0) [] [⟨base, contextBytes n⟩] ?_)
    ((relCT_of_check (τ := VG.Arm.Taint.ofRegs []) (σ := VG.Arm.Taint.ofRegs []) (h := .block []) (by decide)).mono
      (fun _ _ _ => nothing _ _) fun _ _ _ => trivial)) ⟨rfl, rfl⟩
  rintro a b ⟨rfl, rfl⟩
  refine ⟨entryP_pre C₁ h0₁ H₁ one₁ rr₁, entryP_pre C₂ h0₂ H₂ one₂ rr₂, ?_,
    Covers.right (covers_ctx (C₁.ws.of_rest R₁ (by decide)) C₁.size_le),
    covers_ctx (C₁.ws.of_rest R₁ (by decide)) C₁.size_le,
    Covers.right (covers_ctx (C₂.ws.of_rest R₂ (by decide)) C₂.size_le),
    covers_ctx (C₂.ws.of_rest R₂ (by decide)) C₂.size_le⟩
  simp only [tabPK, State.withRegions_gpr]
  rw [State.callEntry_gpr _ (by decide), State.callEntry_gpr _ (by decide), h0₁, h0₂]
  exact BitVec.eq_of_toNat_eq (by rw [C₁.ws.wb_toNat, C₂.ws.wb_toNat])

/-- What follows the table function's call in `vg_dsa_pow_{n}_{e}`: every address and branch is
public, with the working space in `r12`. -/
theorem tailP_relCT (n e : Nat) :
    RelCT isa (VG.Arm.Taint.Agree (wsT false))
      (.seq (windowsCall umaal n e) (.block restore)) (fun _ _ => True) :=
  RelCT.seq (windowsCall_relCT n e) ((relCT_of_check (τ := wsT false) (σ := VG.Arm.Taint.ofRegs []) (h := .block [])
    (by decide)).mono (fun _ _ h => h) fun _ _ _ => trivial)

/-- Two runs of the exponentiation and the restores, from the same context. -/
theorem restP_trace {v₁ v₂ : State} {base : Addr} {size₁ size₂ n e m : Nat}
    (C₁ : Context n m base size₁ v₁) (C₂ : Context n m base size₂ v₂) (hn48 : n ≤ 48)
    (one₁ : val32 v₁.mem base (oneS n) (2 * n) = 1) (one₂ : val32 v₂.mem base (oneS n) (2 * n) = 1)
    (rr₁ : val32 v₁.mem base (rrS n) (2 * n) = 2 ^ (128 * n) % m)
    (rr₂ : val32 v₂.mem base (rrS n) (2 * n) = 2 ^ (128 * n) % m) :
    SameTrace isa (.seq (exponentiateP umaal n e) (.block restore)) v₁ v₂ := by
  unfold exponentiateP
  refine SameTrace.assoc_left (SameTrace.seq (callP_trace C₁ C₂ hn48 one₁ rr₁ one₂ rr₂)
    (callP_ok (e := 0) C₁ hn48 (Nat.zero_le _) one₁ rr₁) (callP_ok (e := 0) C₂ hn48 (Nat.zero_le _) one₂ rr₂)
    fun w₁ w₂ ⟨D₁, _, _, _, _, _, E₁⟩ ⟨D₂, _, _, _, _, _, E₂⟩ => ?_)
  exact SameTrace.of_relCT (tailP_relCT n e) (Context.agreeBase D₁.ws D₂.ws)

/-- `b ^ x mod m` into slot 9, for the modulus in slot 0, the base in slot 8
and the exponent of `e` words in slot 11; the registers the calling
convention keeps are restored. -/
theorem body_ok {s : State} {base : Addr} {size n e m : Nat} (E : Entry s base size)
    (hz : contextBytes n ≤ size) (hn : 0 < n) (hn48 : n ≤ 48) (he : 0 < e) (hen : e ≤ 2 * n)
    (hv : val32 s.mem base (slot n 0) (2 * n) = m) (hm1 : 1 < m) (hodd : m % 2 = 1) :
    WP isa (body umaal n e) s fun t =>
      val32 t.mem base (slot n 9) (2 * n) =
        val32 s.mem base (slot n 8) (2 * n) ^ val32 s.mem base (slot n 11) e % m ∧
      Outs base (scratch n) s.mem t.mem ∧ (∀ r ∈ preserved, t.gpr r = s.gpr r) ∧
      t.sp = s.sp ∧ t.rd = s.rd ∧ t.wr = s.wr := by
  obtain ⟨c44, c4960⟩ := contextBytes_bounds hn48
  have nw := E.nowrap
  have s0 := slot_bound (n := n) (i := 0) (by decide)
  have s8 := slot_bound (n := n) (i := 8) (by decide)
  have s11 := slot_bound (n := n) (i := 11) (by decide)
  have h0 := slot_header n 0
  have h8 := slot_header n 8
  have hr10 := slot_header n 11
  unfold body save
  refine WP.seq (wp_mov (op2_reg s .r0) fun s₁ u₁ => ?_)
  have w₁ : Ws s₁ base size := ⟨by rw [u₁.gpr]; exact E.wb, u₁.wr ▸ E.wr, nw⟩
  refine WP.mono (stores_ok slots w₁ (slots_fit (by omega_arith)) slots_apart) fun s₂ ⟨S₂, O₂, R₂⟩ => ?_
  have w₂ := w₁.of_rest R₂ (by decide)
  have away : ∀ {d k : Nat}, 44 ≤ d → d + 4 * k ≤ 2 ^ 64 →
      val32 s₂.mem base d k = val32 s.mem base d k := fun hd hd' => by
    rw [O₂.val32 (fun r hr => .inr (by have := slots_words r hr; omega_arith)) hd', u₁.mem]
  have hv₂ : val32 s₂.mem base (slot n 0) (2 * n) = m := by
    rw [away (by omega_arith) (by simp only [contextBytes, slot, stride] at *; omega_arith)]; exact hv
  refine WP.seq (WP.mono (Context.call_ok w₂ (by omega_arith) hn hn48 hv₂ hm1 hodd)
    fun s₃ ⟨c₃, one₃, rr₃, O₃, R₃⟩ => ?_)
  refine WP.seq (WP.mono (exponentiateP_ok c₃ hn48 he hen one₃ rr₃) fun s₄ ⟨c₄, V₄, O₄, R₄⟩ => ?_)
  refine WP.mono (loads_ok slots c₄.ws (slots_fit (by omega_arith)) slots_r12 slots_nodup) fun t ⟨L, R₅, M₅⟩ =>
    ⟨?_, ?_, fun r hr => ?_, ?_, ?_, ?_⟩
  · have k₃ : ∀ {d k : Nat}, (∀ r ∈ Context.callRanges n, d + 4 * k ≤ r.1 ∨ r.1 + r.2 ≤ d) → d + 4 * k ≤ 2 ^ 64 →
        val32 s₃.mem base d k = val32 s₂.mem base d k := fun h h' => O₃.val32 h h'
    rw [show val32 t.mem base (slot n 9) (2 * n) = val32 s₄.mem base (slot n 9) (2 * n) by rw [M₅], V₄,
      k₃ (by simp only [Impl.Dsa.Arm.Context.scratch, resS, oneS, rrS, tmpS, accS, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
        implies_true, and_true, slot, stride]; omega_arith) (by omega_arith),
      k₃ (by simp only [Impl.Dsa.Arm.Context.scratch, resS, oneS, rrS, tmpS, accS, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
        implies_true, and_true, slot, stride]; omega_arith) (by omega_arith),
      away (by omega_arith) (by omega_arith), away (by omega_arith) (by omega_arith)]
  · have O₂' : Outs base (scratch n) s.mem s₂.mem := by rw [← u₁.mem]; exact outs_within O₂ (words_scratch n)
    rw [M₅]
    exact (O₂'.trans (outs_within O₃ (setup_scratch hn))).trans (outs_within O₄ fun r hr => (List.mem_cons.mp hr).elim
      (fun h => ⟨(0, 64), List.mem_cons_self .., by subst h; decide⟩) (scratchP_scratch hn r))
  · rcases slots_or r hr with rfl | hr
    · rw [R₅.gpr _ (by decide), R₄.gpr _ (by decide), R₃.gpr _ (by decide), R₂.gpr _ (by decide), u₁.other _ (by decide)]
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
    have hx12 := slots_r12 x hx
    have hw := slots_words _ (List.mem_map_of_mem (f := fun x => (x.2, 4)) hx)
    simp only at hw
    rw [L x hx,
      outs_readW O₄ (by
        simp only [scratchP, base2S, linkRange, LINK, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
          and_true, slot, stride]
        omega_arith) (by omega_arith),
      outs_readW O₃ (by
        simp only [Impl.Dsa.Arm.Context.scratch, resS, oneS, rrS, tmpS, accS, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true,
          slot, stride]
        omega_arith) (by omega_arith),
      S₂ x hx, u₁.other _ hx12]
  · rw [R₅.sp, R₄.sp, R₃.sp, R₂.sp, u₁.sp]
  · rw [R₅.rd, R₄.rd, R₃.rd, R₂.rd, u₁.rd]
  · rw [R₅.wr, R₄.wr, R₃.wr, R₂.wr, u₁.wr]

/-- `vg_dsa_pow2_{n}_{e}`: `k` windows of both exponents (`windows2`), from the table and `R mod m`
in slot 9, then the product out of Montgomery form: the bits the windows shifted out of each
exponent, `P1` and `P2`, as its exponents. -/
theorem body2_ok {s : State} {base : Addr} {size n e m b1 b2 k : Nat} (E : Entry s base size)
    (hz : contextBytes n ≤ size) (h16 : contextBytes n < 2 ^ 16) (hn : 0 < n) (hen : e ≤ 2 * n)
    (hew : e ≤ 1024) (hv : val32 s.mem base (slot n 0) (2 * n) = m) (hm1 : 1 < m)
    (hinv : (m * w32 s.mem base invO + 1) % 2 ^ 16 = 0)
    (T : ∀ j < 16, val32 s.mem base (slot n (12 + j)) (2 * n) = tabv b1 b2 j * 2 ^ (64 * n) % m)
    (hy : val32 s.mem base (slot n 9) (2 * n) = 2 ^ (64 * n) % m)
    (hone : val32 s.mem base (slot n 6) (2 * n) = 1)
    (hk0 : 0 < k) (hk : k < 2 ^ 16) (hr1 : s.gpr .r1 = BitVec.ofNat 32 k) :
    WP isa (body2 umaal n e) s fun t =>
      (∃ P1 P2, val32 t.mem base (slot n 9) (2 * n) = b2 ^ P2 * b1 ^ P1 % m ∧
        P1 * 2 ^ (32 * e) + val32 t.mem base (slot n 11) e = val32 s.mem base (slot n 11) e * 4 ^ k ∧
        P2 * 2 ^ (32 * e) + val32 t.mem base (slot n 29) e = val32 s.mem base (slot n 29) e * 4 ^ k) ∧
      Outs base (scratch n) s.mem t.mem ∧ (∀ r ∈ preserved, t.gpr r = s.gpr r) ∧
      t.sp = s.sp ∧ t.rd = s.rd ∧ t.wr = s.wr := by
  have nw := E.nowrap
  have c44 : 44 ≤ contextBytes n := by simp only [contextBytes, slot, stride]; omega_arith
  unfold body2 save
  refine WP.seq (wp_mov (op2_reg s .r0) fun s₁ u₁ => ?_)
  have w₁ : Ws s₁ base size := ⟨by rw [u₁.gpr]; exact E.wb, u₁.wr ▸ E.wr, nw⟩
  refine WP.mono (stores_ok slots w₁ (slots_fit (by omega_arith)) slots_apart) fun s₂ ⟨S₂, O₂, R₂⟩ => ?_
  have w₂ := w₁.of_rest R₂ (by decide)
  have away : ∀ {d q : Nat}, 44 ≤ d → d + 4 * q ≤ 2 ^ 64 →
      val32 s₂.mem base d q = val32 s.mem base d q := fun hd hd' => by
    rw [O₂.val32 (fun r hr => .inr (by have := slots_words r hr; omega_arith)) hd', u₁.mem]
  have sb : ∀ i, i < 30 → 44 ≤ slot n i ∧ slot n i + 4 * (2 * n) ≤ 2 ^ 64 := fun i hi => by
    have b := slot_bound (n := n) hi
    have hh := slot_header n i
    have st : stride n = 8 * n + 8 := rfl
    constructor <;> omega_arith
  obtain inv₂ : (m * w32 s₂.mem base invO + 1) % 2 ^ 16 = 0 := by
    unfold w32
    rw [outs_readW O₂ (fun r hr => .inl (by have := slots_words r hr; simp only [invO]; omega_arith))
      (by simp only [invO]; omega_arith), u₁.mem]
    exact hinv
  have c₂ : Context n m base size s₂ :=
    ⟨w₂, hz, h16, hn, by rw [away (sb 0 (by decide)).1 (sb 0 (by decide)).2]; exact hv, hm1, inv₂⟩
  refine WP.seq (wp_mov (op2_reg s₂ .r1) fun s₃ u₃ => WP.block_nil ?_)
  have c₃ : Context n m base size s₃ := c₂.of_upd u₃ (by decide)
  obtain lr₃ : s₃.gpr .lr = BitVec.ofNat 32 k := by
    rw [u₃.gpr, R₂.gpr _ (by decide), u₁.other _ (by decide), hr1]
  have m₃ : s₃.mem = s₂.mem := u₃.mem
  unfold windows2
  refine WP.seq (WP.seq (WP.mono (jointLoopK_ok (b1 := b1) (b2 := b2) c₃ hen hew
    (fun j hj => by rw [m₃, away (sb (12 + j) (by omega_arith)).1 (sb (12 + j) (by omega_arith)).2]; exact T j hj)
    (by rw [m₃, away (sb 9 (by decide)).1 (sb 9 (by decide)).2]; exact hy) hk0 (by omega_arith) lr₃)
    fun s₄ I => ?_))
  obtain ⟨P1, P2, Y, Q1, Q2⟩ := I.value
  have sm := c₃.small
  obtain one₄ : val32 s₄.mem base (slot n 6) (2 * n) = 1 := by
    rw [exponentRanges2_slot I.mem (.inr (.inl rfl)) (Nat.le_refl _) sm, m₃,
      away (sb 6 (by decide)).1 (sb 6 (by decide)).2, hone]
  refine WP.mono (lastC_ok I.context one₄ Y) fun s₅ ⟨c₅, V₅, K₅, R₅, _, M₅⟩ => ?_
  refine WP.mono (loads_ok slots c₅.ws (slots_fit (by omega_arith)) slots_r12 slots_nodup) fun t ⟨L, R₆, M₆⟩ =>
    ⟨⟨P1, P2, ?_, ?_, ?_⟩, ?_, fun r hr => ?_, ?_, ?_, ?_⟩
  · rw [M₆, V₅]
  · have e11 : val32 s₅.mem base (slot n 11) e = val32 s₄.mem base (slot n 11) e :=
      M₅ _ _ (by decide) hen (by decide) (by decide) (by decide)
    rw [M₆, e11, Q1, m₃, away (sb 11 (by decide)).1 (by have := (sb 11 (by decide)).2; omega_arith)]
  · have e29 : val32 s₅.mem base (slot n 29) e = val32 s₄.mem base (slot n 29) e :=
      M₅ _ _ (by decide) hen (by decide) (by decide) (by decide)
    rw [M₆, e29, Q2, m₃, away (sb 29 (by decide)).1 (by have := (sb 29 (by decide)).2; omega_arith)]
  · have O₂' : Outs base (scratch n) s.mem s₂.mem := by rw [← u₁.mem]; exact outs_within O₂ (words_scratch n)
    rw [M₆]
    exact ((O₂'.trans (by rw [← m₃]; exact outs_within I.mem (exponent2_scratch n)))).trans
      (outs_within (exponentRanges2_wider K₅) (exponent2_scratch n))
  · rcases slots_or r hr with rfl | hr
    · rw [R₆.gpr _ (by decide), R₅.gpr _ (by decide), I.rest.gpr _ (by decide), u₃.other _ (by decide), R₂.gpr _ (by decide), u₁.other _ (by decide)]
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
    have hx12 := slots_r12 x hx
    have hw := slots_words _ (List.mem_map_of_mem (f := fun x => (x.2, 4)) hx)
    simp only at hw
    rw [L x hx,
      outs_readW K₅ (by
        simp only [exponentRanges, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
          and_true, slot, stride]
        omega_arith) (by omega_arith),
      outs_readW I.mem (by
        simp only [exponentRanges2, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
          and_true, slot, stride]
        omega_arith) (by omega_arith),
      m₃, S₂ x hx, u₁.other _ hx12]
  · rw [R₆.sp, R₅.sp, I.rest.sp, u₃.sp, R₂.sp, u₁.sp]
  · rw [R₆.rd, R₅.rd, I.rest.rd, u₃.rd, R₂.rd, u₁.rd]
  · rw [R₆.wr, R₅.wr, I.rest.wr, u₃.wr, R₂.wr, u₁.wr]

/-! ## The function -/

/-- The function's contract in this file's terms: the working space at `r0`,
of `r1` words, and the numbers as `val32` reads them. Its time may depend on
the modulus, as its context's does (`Context.setupK`). -/
def powK (n e : Nat) : Contract isa where
  pre s :=
    let base := State.addr (s.gpr .r0)
    let M := val32 s.mem base (slot n 0) (2 * n)
    s.rd = [] ∧ s.wr = [⟨base, (s.gpr .r1).toNat * 8⟩] ∧ (s.gpr .r0).toNat + (s.gpr .r1).toNat * 8 ≤ 2 ^ 32 ∧
      contextBytes n ≤ (s.gpr .r1).toNat * 8 ∧ M % 2 = 1 ∧ 1 < M
  post s t :=
    let base := State.addr (s.gpr .r0)
    val32 t.mem base (slot n 9) (2 * n) =
        val32 s.mem base (slot n 8) (2 * n) ^ val32 s.mem base (slot n 11) e % val32 s.mem base (slot n 0) (2 * n) ∧
      Outs base (scratch n) s.mem t.mem
  pub s t := s.gpr .r0 = t.gpr .r0 ∧
    val32 s.mem (State.addr (s.gpr .r0)) (slot n 0) (2 * n) = val32 t.mem (State.addr (t.gpr .r0)) (slot n 0) (2 * n)

theorem powK_correct {n e : Nat} (hn : 0 < n) (hn48 : n ≤ 48) (he : 0 < e) (hen : e ≤ 2 * n) (s : State)
    (h : (powK n e).pre s) :
    ∃ tr t, Exec isa (body umaal n e) s tr t ∧ abiPreserved s t ∧ (powK n e).post s t := by
  obtain ⟨-, hwr, hnw, hz, hodd, hm1⟩ := h
  have E : Entry s (State.addr (s.gpr .r0)) ((s.gpr .r1).toNat * 8) :=
    ⟨rfl, ⟨_, Nat.le_refl _, by omega_arith, by rw [hwr]; exact List.mem_singleton_self _⟩,
      by rw [VG.Proof.X25519.Arm.addr_toNat]; exact hnw⟩
  obtain ⟨tr, t, ex, V, O, P, hsp, -, -⟩ := body_ok E hz hn hn48 he hen rfl hm1 hodd
  exact ⟨tr, t, ex, ⟨P, hsp⟩, V, O⟩

/-- Saving the outer helper's registers leaves its arguments in memory. -/
theorem saveHead_ok {s : State} {base : Addr} {size : Nat} (E : Entry s base size) (hz : 44 ≤ size) :
    WP isa (.block save) s fun u => Ws u base size ∧
      Outs base (words slots) s.mem u.mem ∧ Rest [.r12] s u := by
  unfold save
  refine wp_mov (op2_reg s .r0) fun u₁ U => ?_
  have W : Ws u₁ base size := ⟨by rw [U.gpr]; exact E.wb, U.wr ▸ E.wr, E.nowrap⟩
  refine WP.mono (stores_ok slots W (slots_fit hz) slots_apart) fun u ⟨_, O, R⟩ =>
    ⟨W.of_rest R (by decide), by rw [← U.mem]; exact O,
      (U.rest (by decide)).trans (R.mono (by decide))⟩

/-- Context setup may call a helper; its outputs recover the public workspace
before the remainder's taint proof resumes. -/
theorem savedSetup_trace {n : Nat} {s₁ s₂ : State} {base : Addr} {size₁ size₂ : Nat} {rest : Prog isa}
    (E₁ : Entry s₁ base size₁) (E₂ : Entry s₂ base size₂)
    (Z₁ : contextBytes n ≤ size₁) (Z₂ : contextBytes n ≤ size₂) (hn : 0 < n) (hn48 : n ≤ 48)
    (O₁ : val32 s₁.mem base (modS n) (2 * n) % 2 = 1) (M₁ : 1 < val32 s₁.mem base (modS n) (2 * n))
    (O₂ : val32 s₂.mem base (modS n) (2 * n) % 2 = 1) (M₂ : 1 < val32 s₂.mem base (modS n) (2 * n))
    (T : val32 s₁.mem base (modS n) (2 * n) = val32 s₂.mem base (modS n) (2 * n))
    (H : ∀ {v₁ v₂ : State} {m : Nat}, Context n m base size₁ v₁ → Context n m base size₂ v₂ →
      val32 v₁.mem base (oneS n) (2 * n) = 1 → val32 v₂.mem base (oneS n) (2 * n) = 1 →
      val32 v₁.mem base (rrS n) (2 * n) = 2 ^ (128 * n) % m →
      val32 v₂.mem base (rrS n) (2 * n) = 2 ^ (128 * n) % m → SameTrace isa rest v₁ v₂) :
    SameTrace isa (.seq (.block save) (.seq (Impl.Dsa.Arm.Context.call umaal n) rest)) s₁ s₂ := by
  have c44 := (contextBytes_bounds hn48).1
  have Eq : s₁.gpr .r0 = s₂.gpr .r0 := by
    apply BitVec.eq_of_toNat_eq
    have H := congrArg BitVec.toNat (E₁.wb.trans E₂.wb.symm)
    simpa only [VG.Proof.X25519.Arm.addr_toNat] using H
  refine SameTrace.seq (SameTrace.of_relCT
    (relCT_of_check (τ := VG.Arm.Taint.ofRegs [.r0]) (σ := wsT false) (h := .block []) (by decide))
    (VG.Arm.Taint.agree_ofRegs fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; exact Eq))
    (saveHead_ok E₁ (by omega_arith)) (saveHead_ok E₂ (by omega_arith)) fun u₁ u₂ ⟨W₁, Q₁, _⟩ ⟨W₂, Q₂, _⟩ => ?_
  have mod : ∀ {s u : State}, Outs base (words slots) s.mem u.mem →
      val32 u.mem base (modS n) (2 * n) = val32 s.mem base (modS n) (2 * n) := fun O =>
    O.val32 (fun r hr => .inr (by
      have := slots_words r hr; simp only [modS, slot, stride]; omega_arith)) (by
      have := E₁.nowrap; simp only [modS, contextBytes, slot, stride] at *; omega_arith)
  refine SameTrace.seq (Context.call_trace W₁ W₂ Z₁ Z₂ hn hn48
    (by rw [mod Q₁]; exact O₁) (by rw [mod Q₁]; exact M₁)
    (by rw [mod Q₂]; exact O₂) (by rw [mod Q₂]; exact M₂) (by rw [mod Q₁, mod Q₂]; exact T))
    (Context.call_ok W₁ Z₁ hn hn48 rfl (by rw [mod Q₁]; exact M₁) (by rw [mod Q₁]; exact O₁))
    (Context.call_ok W₂ Z₂ hn hn48 (m := val32 u₁.mem base (modS n) (2 * n)) (by rw [mod Q₁, mod Q₂]; exact T.symm)
      (by rw [mod Q₁]; exact M₁) (by rw [mod Q₁]; exact O₁))
    fun v₁ v₂ ⟨C₁, o₁, r₁, _⟩ ⟨C₂, o₂, r₂, _⟩ => H C₁ C₂ o₁ o₂ r₁ r₂

theorem powK_ct (n e : Nat) (hn : 0 < n) (hn48 : n ≤ 48) :
    ConstantTime isa (powK n e).pre (powK n e).pub (body umaal n e) := by
  refine SameTrace.constantTime fun s₁ s₂ h₁ h₂ ⟨Eq, T⟩ => ?_
  have E : ∀ {s : State}, (powK n e).pre s → Entry s (State.addr (s.gpr .r0)) ((s.gpr .r1).toNat * 8) := by
    intro s H
    exact ⟨rfl, ⟨_, Nat.le_refl _, by have := H.2.2.1; omega_arith, by rw [H.2.1]; simp⟩,
      by simpa only [VG.Proof.X25519.Arm.addr_toNat] using H.2.2.1⟩
  have E₂ : Entry s₂ (State.addr (s₁.gpr .r0)) ((s₂.gpr .r1).toNat * 8) := by rw [Eq]; exact E h₂
  unfold body
  refine savedSetup_trace (E h₁) E₂ h₁.2.2.2.1 h₂.2.2.2.1 hn hn48
    h₁.2.2.2.2.1 h₁.2.2.2.2.2 ?_ ?_ ?_ ?_
  · rw [Eq]; exact h₂.2.2.2.2.1
  · rw [Eq]; exact h₂.2.2.2.2.2
  · rw [← Eq] at T; exact T
  · exact fun C₁ C₂ o₁ o₂ r₁ r₂ => restP_trace C₁ C₂ hn48 o₁ o₂ r₁ r₂

/-! ## `vg_dsa_pow2_{n}_{e}` -/

/-- The table's entries, from slot 12, `R mod m` in slot 9 and one in slot 6, for the bases `b1`
and `b2`. -/
def Table2 (n m b1 b2 : Nat) (base : Addr) (mem : Mem) : Prop :=
  (∀ j < 16, val32 mem base (slot n (12 + j)) (2 * n) = tabv b1 b2 j * 2 ^ (64 * n) % m) ∧
    val32 mem base (slot n 9) (2 * n) = 2 ^ (64 * n) % m ∧ val32 mem base (slot n 6) (2 * n) = 1

/-- What the windows function leaves, for the bases of a table. -/
def Pow2Post (n e m k b1 b2 : Nat) (base : Addr) (m₀ m₁ : Mem) : Prop :=
  ∃ P1 P2, val32 m₁ base (slot n 9) (2 * n) = b2 ^ P2 * b1 ^ P1 % m ∧
    P1 * 2 ^ (32 * e) + val32 m₁ base (slot n 11) e = val32 m₀ base (slot n 11) e * 4 ^ k ∧
    P2 * 2 ^ (32 * e) + val32 m₁ base (slot n 29) e = val32 m₀ base (slot n 29) e * 4 ^ k

/-- The windows function's contract: the context at `r0` (its modulus, `m'` and a table), and
`r1` windows, which its time depends on. -/
def pow2K (n e : Nat) : Contract isa where
  pre s :=
    let base := State.addr (s.gpr .r0)
    let M := val32 s.mem base (slot n 0) (2 * n)
    s.rd = [] ∧ s.wr = [⟨base, contextBytes n⟩] ∧ (s.gpr .r0).toNat + contextBytes n ≤ 2 ^ 32 ∧
      1 < M ∧ (M * w32 s.mem base invO + 1) % 2 ^ 16 = 0 ∧ 0 < (s.gpr .r1).toNat ∧
      (s.gpr .r1).toNat < 2 ^ 16 ∧ ∃ b1 b2, Table2 n M b1 b2 base s.mem
  post s t :=
    let base := State.addr (s.gpr .r0)
    let M := val32 s.mem base (slot n 0) (2 * n)
    (∀ b1 b2, Table2 n M b1 b2 base s.mem → Pow2Post n e M (s.gpr .r1).toNat b1 b2 base s.mem t.mem) ∧
      Outs base (scratch n) s.mem t.mem
  pub s t := s.gpr .r0 = t.gpr .r0 ∧ s.gpr .r1 = t.gpr .r1

theorem pow2_run {n e : Nat} (hn : 0 < n) (hn48 : n ≤ 48) (hen : e ≤ 2 * n) {s : State}
    (h : (pow2K n e).pre s) {b1 b2 : Nat}
    (T : Table2 n (val32 s.mem (State.addr (s.gpr .r0)) (slot n 0) (2 * n)) b1 b2 (State.addr (s.gpr .r0)) s.mem) :
    ∃ tr t, Exec isa (body2 umaal n e) s tr t ∧
      Pow2Post n e (val32 s.mem (State.addr (s.gpr .r0)) (slot n 0) (2 * n)) (s.gpr .r1).toNat b1 b2
        (State.addr (s.gpr .r0)) s.mem t.mem ∧
      Outs (State.addr (s.gpr .r0)) (scratch n) s.mem t.mem ∧ (∀ r ∈ preserved, t.gpr r = s.gpr r) ∧
      t.sp = s.sp := by
  obtain ⟨-, hwr, hnw, hm1, hinv, hk0, hk, -⟩ := h
  obtain ⟨c44, c12016⟩ := contextBytes_bounds hn48
  have E : Entry s (State.addr (s.gpr .r0)) (contextBytes n) :=
    ⟨rfl, ⟨_, Nat.le_refl _, by omega_arith, by rw [hwr]; exact List.mem_singleton_self _⟩,
      by rw [VG.Proof.X25519.Arm.addr_toNat]; exact hnw⟩
  obtain ⟨tr, t, ex, ⟨P1, P2, V, Q1, Q2⟩, O, P, hsp, -, -⟩ :=
    body2_ok (umaal := umaal) E (Nat.le_refl _) (by omega_arith) hn hen (by omega_arith) rfl hm1 hinv
      T.1 T.2.1 T.2.2 hk0 hk (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])
  exact ⟨tr, t, ex, ⟨P1, P2, V, Q1, Q2⟩, O, P, hsp⟩

theorem pow2K_correct {n e : Nat} (hn : 0 < n) (hn48 : n ≤ 48) (hen : e ≤ 2 * n) (s : State)
    (h : (pow2K n e).pre s) :
    ∃ tr t, Exec isa (body2 umaal n e) s tr t ∧ abiPreserved s t ∧ (pow2K n e).post s t := by
  obtain ⟨b1, b2, T⟩ := h.2.2.2.2.2.2.2
  obtain ⟨tr, t, ex, _, O, P, hsp⟩ := pow2_run (umaal := umaal) hn hn48 hen h T
  refine ⟨tr, t, ex, ⟨P, hsp⟩, fun c1 c2 T' => ?_, O⟩
  obtain ⟨tr', t', ex', V', -⟩ := pow2_run (umaal := umaal) hn hn48 hen h T'
  obtain ⟨-, rfl⟩ := Exec.det ex ex'
  exact V'

/-- The windows function is constant time for a fixed count of windows. -/
theorem pow2K_ct (n e : Nat) :
    ConstantTime isa (pow2K n e).pre (pow2K n e).pub (body2 umaal n e) := by
  have H : RelCT isa (VG.Arm.Taint.Agree (VG.Arm.Taint.ofRegs [.r0, .r1])) (body2 umaal n e)
      (fun _ _ => True) := by
    unfold body2
    refine RelCT.seq (relCT_of_check (τ := VG.Arm.Taint.ofRegs [.r0, .r1]) (σ := VG.Arm.Taint.ofRegs [.r12, .r1])
      (h := .block []) (by decide)) ?_
    refine RelCT.seq (relCT_of_check (τ := VG.Arm.Taint.ofRegs [.r12, .r1]) (σ := wsT true)
      (h := .block []) (by decide)) ?_
    refine RelCT.seq (windows2_relCT n e) ?_
    exact (relCT_of_check (σ := VG.Arm.Taint.ofRegs []) (h := .block []) (by decide)).mono (fun _ _ h => h)
      fun _ _ _ => trivial
  refine SameTrace.constantTime fun s₁ s₂ _ _ ⟨E0, E1⟩ => ?_
  exact SameTrace.of_relCT H (VG.Arm.Taint.agree_ofRegs fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact E0
      · exact E1)

/-! ## `vg_dsa_table2_{n}` -/

/-- What the table function keeps of its working space: the slots of the context and the
exponents, and `m'`. -/
def KeepT (n : Nat) (base : Addr) (m₀ m₁ : Mem) : Prop :=
  (∀ i q, ((6 ≤ i ∧ i < 9) ∨ i = 11 ∨ (28 ≤ i ∧ i < 30)) → q ≤ 2 * n →
    val32 m₁ base (slot n i) q = val32 m₀ base (slot n i) q) ∧
  val32 m₁ base (slot n 0) (2 * n) = val32 m₀ base (slot n 0) (2 * n) ∧ w32 m₁ base invO = w32 m₀ base invO

/-- `vg_dsa_table2_{n}`: the table of the bases in slots 8 and 28 and `R mod m` in slot 9; the
context and the exponents are kept. -/
theorem bodyT_ok {s : State} {base : Addr} {size n m : Nat} (E : Entry s base size)
    (hz : contextBytes n ≤ size) (h16 : contextBytes n < 2 ^ 16) (hn : 0 < n)
    (hv : val32 s.mem base (slot n 0) (2 * n) = m) (hm1 : 1 < m)
    (hinv : (m * w32 s.mem base invO + 1) % 2 ^ 16 = 0)
    (hone : val32 s.mem base (slot n 6) (2 * n) = 1)
    (hr2 : val32 s.mem base (slot n 7) (2 * n) = 2 ^ (128 * n) % m) :
    WP isa (bodyT umaal n) s fun t =>
      Table2 n m (val32 s.mem base (slot n 8) (2 * n)) (val32 s.mem base (slot n 28) (2 * n)) base t.mem ∧
      KeepT n base s.mem t.mem ∧ Outs base (scratch n) s.mem t.mem ∧ (∀ r ∈ preserved, t.gpr r = s.gpr r) ∧
      t.sp = s.sp ∧ t.rd = s.rd ∧ t.wr = s.wr := by
  have nw := E.nowrap
  have c44 : 44 ≤ contextBytes n := by simp only [contextBytes, slot, stride]; omega_arith
  unfold bodyT save
  refine WP.seq (wp_mov (op2_reg s .r0) fun s₁ u₁ => ?_)
  have w₁ : Ws s₁ base size := ⟨by rw [u₁.gpr]; exact E.wb, u₁.wr ▸ E.wr, nw⟩
  refine WP.mono (stores_ok slots w₁ (slots_fit (by omega_arith)) slots_apart) fun s₂ ⟨S₂, O₂, R₂⟩ => ?_
  have w₂ := w₁.of_rest R₂ (by decide)
  have sb : ∀ i, i < 30 → 44 ≤ slot n i ∧ slot n i + 4 * (2 * n) ≤ 2 ^ 64 := fun i hi => by
    have b := slot_bound (n := n) hi
    have hh := slot_header n i
    have st : stride n = 8 * n + 8 := rfl
    constructor <;> omega_arith
  have away : ∀ {i q : Nat}, i < 30 → q ≤ 2 * n →
      val32 s₂.mem base (slot n i) q = val32 s.mem base (slot n i) q := fun hi hq => by
    rw [O₂.val32 (fun r hr => .inr (by have := slots_words r hr; have := (sb _ hi).1; omega_arith))
      (by have := (sb _ hi).2; omega_arith), u₁.mem]
  obtain inv₂ : w32 s₂.mem base invO = w32 s.mem base invO := by
    unfold w32
    rw [outs_readW O₂ (fun r hr => .inl (by have := slots_words r hr; simp only [invO]; omega_arith))
      (by simp only [invO]; omega_arith), u₁.mem]
  have c₂ : Context n m base size s₂ :=
    ⟨w₂, hz, h16, hn, by rw [away (by decide) (Nat.le_refl _)]; exact hv, hm1, by rw [inv₂]; exact hinv⟩
  have sm := c₂.small
  obtain nw' : base.toNat + contextBytes n ≤ 2 ^ 32 := by omega_arith
  refine WP.seq (WP.mono (table2_ok c₂ (by rw [away (by decide) (Nat.le_refl _)]; exact hone)
    (by rw [away (by decide) (Nat.le_refl _)]; exact hr2)) fun s₃ ⟨c₃, T₃, Kp₃, O₃, R₃⟩ => ?_)
  refine WP.seq (WP.mono (oneC_ok c₃ ((T₃ 0 (by decide)).trans (by rw [tabv_zero, Nat.one_mul])))
    fun s₄ ⟨c₄, Y₄, K₄, R₄, M₄⟩ => ?_)
  have keep₄ : ∀ (i q : Nat), ((6 ≤ i ∧ i < 9) ∨ i = 11 ∨ (28 ≤ i ∧ i < 30)) → i ≠ 9 → q ≤ 2 * n →
      val32 s₄.mem base (slot n i) q = val32 s.mem base (slot n i) q := fun i q hi h9 hq => by
    rw [M₄ i q (by omega_arith) hq h9, Kp₃ i q hi hq,
      away (by omega_arith) hq]
  have O₄ : Outs base (exponentRanges n) s₃.mem s₄.mem :=
    exponentRanges_of K₄ (by decide) (by decide) (by simp only [stride]; omega_arith)
  have hdr : ∀ {d : Nat}, d + 4 ≤ 44 → s₄.mem.readW (off base d) 32 = s₂.mem.readW (off base d) 32 := fun hd => by
    rw [outs_readW O₄ (by
        simp only [exponentRanges, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
          and_true, slot, stride]
        omega_arith) (by omega_arith),
      outs_readW O₃ (by
        simp only [exponentRanges2, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
          and_true, slot, stride]
        omega_arith) (by omega_arith)]
  refine WP.mono (loads_ok slots c₄.ws (slots_fit (by omega_arith)) slots_r12 slots_nodup) fun t ⟨L, R₅, M₅⟩ =>
    ⟨⟨fun j hj => ?_, ?_, ?_⟩, ⟨fun i q hi hq => ?_, ?_, ?_⟩, ?_, fun r hr => ?_, ?_, ?_, ?_⟩
  · rw [M₅, M₄ _ _ (by omega_arith) (Nat.le_refl _) (by omega_arith),
      ← away (i := 8) (by decide) (Nat.le_refl _), ← away (i := 28) (by decide) (Nat.le_refl _)]
    exact T₃ j hj
  · rw [M₅]; exact Y₄
  · rw [M₅, keep₄ 6 (2 * n) (by decide) (by decide) (Nat.le_refl _), hone]
  · by_cases h9 : i = 9
    · subst h9; omega_arith
    · rw [M₅]; exact keep₄ i q hi h9 hq
  · rw [M₅]; exact c₄.modulus.trans hv.symm
  · rw [M₅]
    unfold w32
    rw [outs_readW O₄ (by
        simp only [exponentRanges, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
          and_true, slot, stride, invO]
        omega_arith) (by simp only [invO]; omega_arith),
      outs_readW O₃ (by
        simp only [exponentRanges2, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
          and_true, slot, stride, invO]
        omega_arith) (by simp only [invO]; omega_arith)]
    exact inv₂
  · have O₂' : Outs base (scratch n) s.mem s₂.mem := by rw [← u₁.mem]; exact outs_within O₂ (words_scratch n)
    rw [M₅]
    exact (O₂'.trans (outs_within O₃ (exponent2_scratch n))).trans (outs_within (exponentRanges2_wider O₄) (exponent2_scratch n))
  · rcases slots_or r hr with rfl | hr
    · rw [R₅.gpr _ (by decide), R₄.gpr _ (by decide), R₃.gpr _ (by decide), R₂.gpr _ (by decide), u₁.other _ (by decide)]
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
    have hw := slots_words _ (List.mem_map_of_mem (f := fun x => (x.2, 4)) hx)
    simp only at hw
    rw [L x hx, hdr (by omega_arith), S₂ x hx, u₁.other _ (slots_r12 x hx)]
  · rw [R₅.sp, R₄.sp, R₃.sp, R₂.sp, u₁.sp]
  · rw [R₅.rd, R₄.rd, R₃.rd, R₂.rd, u₁.rd]
  · rw [R₅.wr, R₄.wr, R₃.wr, R₂.wr, u₁.wr]

/-- The table function's contract: the context at `r0` (its modulus, `m'`, `R² mod m` and one),
and the bases in slots 8 and 28. -/
def tabK (n : Nat) : Contract isa where
  pre s :=
    let base := State.addr (s.gpr .r0)
    let M := val32 s.mem base (slot n 0) (2 * n)
    s.rd = [] ∧ s.wr = [⟨base, contextBytes n⟩] ∧ (s.gpr .r0).toNat + contextBytes n ≤ 2 ^ 32 ∧
      1 < M ∧ (M * w32 s.mem base invO + 1) % 2 ^ 16 = 0 ∧ val32 s.mem base (slot n 6) (2 * n) = 1 ∧
      val32 s.mem base (slot n 7) (2 * n) = 2 ^ (128 * n) % M
  post s t :=
    let base := State.addr (s.gpr .r0)
    Table2 n (val32 s.mem base (slot n 0) (2 * n)) (val32 s.mem base (slot n 8) (2 * n))
        (val32 s.mem base (slot n 28) (2 * n)) base t.mem ∧
      KeepT n base s.mem t.mem ∧ Outs base (scratch n) s.mem t.mem
  pub s t := s.gpr .r0 = t.gpr .r0

theorem tabK_correct {n : Nat} (hn : 0 < n) (hn48 : n ≤ 48) (s : State) (h : (tabK n).pre s) :
    ∃ tr t, Exec isa (bodyT umaal n) s tr t ∧ abiPreserved s t ∧ (tabK n).post s t := by
  obtain ⟨c44, c12016⟩ := contextBytes_bounds hn48
  have E : Entry s (State.addr (s.gpr .r0)) (contextBytes n) :=
    ⟨rfl, ⟨_, Nat.le_refl _, by omega_arith, by rw [h.2.1]; exact List.mem_singleton_self _⟩,
      by rw [VG.Proof.X25519.Arm.addr_toNat]; exact h.2.2.1⟩
  obtain ⟨-, -, -, hm1, hinv, hone, hr2⟩ := h
  obtain ⟨tr, t, ex, T, K, O, P, hsp, -, -⟩ :=
    bodyT_ok (umaal := umaal) E (Nat.le_refl _) (by omega_arith) hn rfl hm1 hinv hone hr2
  exact ⟨tr, t, ex, ⟨P, hsp⟩, T, K, O⟩

/-- The table function is constant time: its code depends only on the working space's base. -/
theorem tabK_ct (n : Nat) :
    ConstantTime isa (tabK n).pre (tabK n).pub (bodyT umaal n) := by
  have H : RelCT isa (VG.Arm.Taint.Agree (VG.Arm.Taint.ofRegs [.r0])) (bodyT umaal n) (fun _ _ => True) := by
    unfold bodyT
    refine RelCT.seq (relCT_of_check (τ := VG.Arm.Taint.ofRegs [.r0]) (σ := wsT false)
      (h := .block []) (by decide)) ?_
    refine RelCT.seq (table2_relCT n) (RelCT.seq (oneC_relCT n) ?_)
    exact (relCT_of_check (τ := wsT false) (σ := VG.Arm.Taint.ofRegs []) (h := .block [])
      (by decide)).mono (fun _ _ h => h) fun _ _ _ => trivial
  refine SameTrace.constantTime fun s₁ s₂ _ _ E0 => ?_
  exact SameTrace.of_relCT H (VG.Arm.Taint.agree_ofRegs fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr; exact E0)

end VG.Proof.Dsa.Arm.Pow
