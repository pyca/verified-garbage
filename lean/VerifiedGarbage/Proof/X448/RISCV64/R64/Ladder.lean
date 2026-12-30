module

public import VerifiedGarbage.Proof.X448.RISCV64.R64.Basic
import VerifiedGarbage.Proof.X25519.RISCV64.Cswap
import VerifiedGarbage.Proof.Framework.Range
import VerifiedGarbage.Proof.Framework.Offset
public import VerifiedGarbage.Proof.X448.RISCV64.Slots
import VerifiedGarbage.Proof.X448.RISCV64.R64.Mul
import VerifiedGarbage.Proof.X448.RISCV64.R64.AddSub
public import VerifiedGarbage.Proof.X448.RISCV64.R64.Call
public import VerifiedGarbage.Proof.X448.RISCV64.Ladder
public import VerifiedGarbage.Proof.X448.Ladder
import VerifiedGarbage.Proof.Framework.AddrArith
public import VerifiedGarbage.Impl.X448.RISCV64.R64
public import VerifiedGarbage.Proof.X25519.RISCV64.Field
public import VerifiedGarbage.Proof.X448.RISCV64.Field

/-!
# X448 on RISC-V, 64-bit limbs: the field elements, and the ladder

The conditional swap a doubleword at a time (`cswap_ok`, the invariant
`SwapInv64`), as X25519's swap does a word at a time; the field operations of
`Impl/X448/RISCV64/R64.lean` as updates of the elements of `SlotsOk`
(`mulS`, `addS`, `subS`, `cswapS`), as `Proof/X448/RISCV64/Slots.lean` states
them for the 32-bit operations, for slots whose separation (`Sep1`) and
alignment to doublewords (`Sep8`) are decided on their offsets.

Then the ladder, as `Proof/X448/RISCV64/Ladder.lean` proves it: one iteration
(`step_ok`) takes the elements `x1, x2, z2, x3, z3, a24` from the state after
the bits `447` down to `n` (`ladderAfter k x1 n`) to the state after `n - 1`,
with the swap in `t2` and the counter in `t1`; the loop (`ladder_ok`) runs it
for the bits 447 down to 0. The operations' list (`ladOps`), the elements
(`ladV`) and their values after an iteration (`ladOps_vals`) are that
file's, but for the multiplication by `a24`, by the one-word constant
(`mulSmallS`) rather than by its slot (`ladAB_vals`).
-/

-- separate module: its proofs (about 2.5 s) cost more than its imports, and its importer's
-- changes need not re-check them

@[expose] public section

namespace VG.Proof.X448.RISCV64.R64

section

open VG VG.RISCV64 VG.RISCV64.Steps VG.Impl.X448.RISCV64.R64 VG.Proof.X25519 VG.Proof.X25519.RISCV64

section
variable {b : Addr}

/-- While swapping `x` and `y` from `s0`, after `n` doublewords. -/
structure SwapInv64 (b : Addr) (x y sw : Nat) (s0 : State) (n : Nat) (s : State) : Prop where
  rest : Rest [.a2, .a4, .a5] s0 s
  frame : Frame [⟨b + BitVec.ofNat 64 x, 8 * n⟩, ⟨b + BitVec.ofNat 64 y, 8 * n⟩] s0.mem s.mem
  lx : ∀ j < n, ew s.mem b x j = sel sw (ew s0.mem b x j) (ew s0.mem b y j)
  ly : ∀ j < n, ew s.mem b y j = sel sw (ew s0.mem b y j) (ew s0.mem b x j)

theorem cswap_ok {x y : Nat} (hx : x + 56 ≤ 2048) (hy : y + 56 ≤ 2048) (hxy : x + 56 ≤ y ∨ y + 56 ≤ x)
    (hx8 : x % 8 = 0) (hy8 : y % 8 = 0)
    {s0 : State} (hc : Ctx b s0) {sw : Nat} (hsw : sw ≤ 1) (h11 : s0.gpr .t0 = 0 - BitVec.ofNat 64 sw) :
    WP isa (.block (cswap x y)) s0 (SwapInv64 b x y sw s0 7) := by
  refine wp_range_flatMap (M := isa) (SwapInv64 b x y sw s0) (fun k s hk h => ?_) 7 (Nat.le_refl _) s0
    ⟨Rest.refl _ _, Frame.refl _ _, fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ h => absurd h (Nat.not_lt_zero _)⟩
  obtain hcs : Ctx b s := hc.of_rest h.rest (by decide)
  obtain wx : dw s.mem b (x + 8 * k) = ew s0.mem b x k :=
    dw_frame h.frame fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact Offset.disjoint _ (.inr (by omega_using [])) (by omega_using [hx, hk]) (by omega_using [hx, hk])
      · exact Offset.disjoint _ (by omega_using [hxy, hk]) (by omega_using [hx, hk]) (by omega_using [hy, hk])
  obtain wy : dw s.mem b (y + 8 * k) = ew s0.mem b y k :=
    dw_frame h.frame fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact Offset.disjoint _ (by omega_using [hxy, hk]) (by omega_using [hy, hk]) (by omega_using [hx, hk])
      · exact Offset.disjoint _ (.inr (by omega_using [])) (by omega_using [hy, hk]) (by omega_using [hy, hk])
  unfold cswapStep
  refine ld_ok hcs (d := x + 8 * k) (by omega_using [hx, hk]) (by omega_using [hx8]) fun t1 v1 => ?_
  refine ld_ok (hcs.of_rest (v1.rest (ws := [.a2]) (by decide)) (by decide)) (d := y + 8 * k)
    (by omega_using [hy, hk]) (by omega_using [hy8]) fun t2 v2 => ?_
  refine wp_xor fun t3 v3 => wp_and fun t4 v4 => ?_
  refine wp_xor fun t5 v5 => wp_xor fun t6 v6 => ?_
  obtain hr6 : Rest [.a2, .a4, .a5] s t6 :=
    (v1.rest (by decide)).trans ((v2.rest (by decide)).trans ((v3.rest (by decide)).trans
      ((v4.rest (by decide)).trans ((v5.rest (by decide)).trans (v6.rest (by decide))))))
  obtain hc6 : Ctx b t6 := hcs.of_rest hr6 (by decide)
  refine sd_ok hc6 (d := x + 8 * k) (by omega_using [hx, hk]) (by omega_using [hx8]) fun t7 v7 => ?_
  refine sd_ok (hc6.of_rest (v7.rest []) (by decide)) (d := y + 8 * k) (by omega_using [hy, hk]) (by omega_using [hy8])
    fun t8 v8 => ?_
  refine WP.block_nil ?_
  -- The values.
  obtain eX : t2.gpr .a2 = s.mem.readW (b + BitVec.ofNat 64 (x + 8 * k)) 64 := by
    rw [v2.other _ (by decide), v1.gpr]
  obtain eY : t2.gpr .a4 = s.mem.readW (b + BitVec.ofNat 64 (y + 8 * k)) 64 := by
    rw [v2.gpr, v1.mem]
  obtain em : t3.gpr .t0 = 0 - BitVec.ofNat 64 sw := by
    rw [v3.other _ (by decide), v2.other _ (by decide), v1.other _ (by decide), h.rest.gpr _ (by decide), h11]
  obtain e6x : t6.gpr .a2 = t2.gpr .a2 ^^^ ((t2.gpr .a2 ^^^ t2.gpr .a4) &&& (0 - BitVec.ofNat 64 sw)) := by
    rw [v6.other _ (by decide), v5.gpr, v4.other _ (by decide), v3.other _ (by decide), v4.gpr, v3.gpr, em]
  obtain e6y : t6.gpr .a4 = t2.gpr .a4 ^^^ ((t2.gpr .a2 ^^^ t2.gpr .a4) &&& (0 - BitVec.ofNat 64 sw)) := by
    rw [v6.gpr, v5.other _ (by decide), v4.other _ (by decide), v3.other _ (by decide), v5.other _ (by decide),
      v4.gpr, v3.gpr, em]
  obtain hm8 : t8.mem = (s.mem.writeW (b + BitVec.ofNat 64 (x + 8 * k)) (t6.gpr .a2)).writeW
      (b + BitVec.ofNat 64 (y + 8 * k)) (t6.gpr .a4) := by
    rw [v8.mem, v7.gpr, v7.mem, v6.mem, v5.mem, v4.mem, v3.mem, v2.mem, v1.mem]
  obtain vx : (t6.gpr .a2).toNat = sel sw (ew s0.mem b x k) (ew s0.mem b y k) := by
    rw [e6x, eX, eY, ← wx, ← wy]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hsw with rfl | rfl
    · rw [sel0]; rfl
    · rw [sel1]; rfl
  obtain vy : (t6.gpr .a4).toNat = sel sw (ew s0.mem b y k) (ew s0.mem b x k) := by
    rw [e6y, eX, eY, ← wx, ← wy]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hsw with rfl | rfl
    · rw [sel0']; rfl
    · rw [sel1']; rfl
  refine ⟨h.rest.trans (hr6.trans ((v7.rest _).trans (v8.rest _))), ?_, fun j hj => ?_, fun j hj => ?_⟩
  · rw [hm8]
    refine ((h.frame.sub fun r hr => ?_).writeW (List.mem_cons_self ..) _
      (Offset.contains _ (Nat.le_add_right _ _) (by omega_using []) (by omega_using [hx, hk]))).writeW
      (List.mem_cons_of_mem _ (List.mem_singleton_self _)) _
      (Offset.contains _ (Nat.le_add_right _ _) (by omega_using []) (by omega_using [hy, hk]))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨_, List.mem_cons_self .., Region.sub_prefix (by omega_using [])⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), Region.sub_prefix (by omega_using [])⟩
  · rw [ew, hm8, dw_write_other _ _ _ (by omega_using [hxy, hk, hj]) (by omega_using [hx, hk, hj]) (by omega_using [hy, hk])]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · rw [dw_write_other _ _ _ (by omega_using [hj]) (by omega_arith) (by omega_using [hx, hk])]; exact h.lx j hj
    · rw [dw_write_self, vx]
  · rw [ew, hm8]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · rw [dw_write_other _ _ _ (by omega_using [hj]) (by omega_arith) (by omega_using [hy, hk]),
        dw_write_other _ _ _ (by omega_arith) (by omega_arith) (by omega_using [hx, hk])]; exact h.ly j hj
    · rw [dw_write_self, vy]

end

end

section

open VG VG.RISCV64 VG.Impl.X448.RISCV64.R64 VG.Proof.X25519 VG.Proof.X25519.RISCV64
open VG.Proof.X448.RISCV64 (V FS SlotsOk upd upd_self upd_of_ne Sep1 sep1_o sep1_get FA
  slots_after frame_FA frame_o swapV limb_frame)
open VG.Impl.X448.RISCV64 (ACC)
open VG.Spec.X448 (P Fe)
open VG.Proof.X448 (toFe toFe_mul toFe_add toFe_sub)

/-- `Sep1`, and every offset a multiple of 8. -/
def Sep8 (o : Nat) (qs : List Nat) : Bool :=
  Sep1 o qs && o % 8 == 0 && qs.all fun q => q % 8 == 0

theorem sep8_sep1 {o : Nat} {qs : List Nat} (h : Sep8 o qs = true) : Sep1 o qs = true := by
  simp only [Sep8, Bool.and_eq_true] at h; exact h.1.1

theorem sep8_o {o : Nat} {qs : List Nat} (h : Sep8 o qs = true) : o % 8 = 0 := by
  simp only [Sep8, Bool.and_eq_true, beq_iff_eq] at h; exact h.1.2

theorem sep8_get {o : Nat} {qs : List Nat} (h : Sep8 o qs = true) {q : Nat} (hq : q ∈ qs) :
    q % 8 = 0 := by
  simp only [Sep8, Bool.and_eq_true] at h
  have := List.all_eq_true.mp h.2 q hq
  simpa using this

section
variable {b : Addr}

theorem mulSF {o x y : Nat} {qs : List Nat} {v : Nat → Fe} (hq : Sep8 o qs = true)
    (ho : o + 56 ≤ ACC) (hx : x ∈ qs) (hy : y ∈ qs) {s : State} (hc : Ctx b s)
    (hS : SlotsOk s.mem b qs v) :
    WP isa (mul o x y) s fun s' => Rest clob64 s s' ∧ Frame [⟨b + BitVec.ofNat 64 o, 56⟩, ⟨b + BitVec.ofNat 64 ACC, 112⟩] s.mem s'.mem ∧
      SlotsOk s'.mem b (o :: qs) (upd v o (v x * v y)) := by
  obtain hq1 := sep8_sep1 hq
  refine WP.mono (mul_ok ho (sep1_get hq1 hx).2.1 (sep1_get hq1 hy).2.1 (sep8_o hq)
    (sep8_get hq hx) (sep8_get hq hy) hc)
    fun s' ⟨hr, hf, hv⟩ => ⟨hr, hf, fun q hq' => ?_⟩
  by_cases hqo : q = o
  · subst hqo
    rw [upd_self, ← hS x hx, ← hS y hy]
    exact toFe_mul hv
  · rw [upd_of_ne _ _ hqo]
    exact slots_after hq1 ho hf hS ((List.mem_cons.mp hq').resolve_left hqo) hqo

/-- `mulSF` for a product by a call, which writes `ra`, `t1` and `t2` too. -/
theorem mulCSF {o x y : Nat} {qs : List Nat} {v : Nat → Fe} (hq : Sep8 o qs = true)
    (ho : o + 56 ≤ ACC) (hx : x ∈ qs) (hy : y ∈ qs) {s : State} (hc : Ctx b s)
    (hS : SlotsOk s.mem b qs v) :
    WP isa (mulC o x y) s fun s' => Rest (.ra :: .t1 :: .t2 :: clob64) s s' ∧
      Frame [⟨b + BitVec.ofNat 64 o, 56⟩, ⟨b + BitVec.ofNat 64 ACC, 112⟩] s.mem s'.mem ∧
      SlotsOk s'.mem b (o :: qs) (upd v o (v x * v y)) := by
  have hA := ACC_eq
  obtain hx' := (sep1_get (sep8_sep1 hq) hx).2.1
  obtain hy' := (sep1_get (sep8_sep1 hq) hy).2.1
  refine mulC_wp (by omega_using [hx', hA]) (by omega_using [hy', hA]) fun s1 r1 m1 => ?_
  refine WP.mono (mulSF hq ho hx hy (hc.of_rest r1 (by decide)) (by rw [m1]; exact hS)) fun s' ⟨hr, hf, h⟩ =>
    ⟨(r1.mono (by decide)).trans (hr.mono (by decide)), m1 ▸ hf, h⟩

theorem addSF {o x y : Nat} {qs : List Nat} {v : Nat → Fe} (hq : Sep8 o qs = true)
    (ho : o + 56 ≤ ACC) (hx : x ∈ qs) (hy : y ∈ qs) {s : State} (hc : Ctx b s)
    (hS : SlotsOk s.mem b qs v) :
    WP isa (.block (add o x y)) s fun s' => Rest clob64 s s' ∧ Frame [⟨b + BitVec.ofNat 64 o, 56⟩, ⟨b + BitVec.ofNat 64 ACC, 112⟩] s.mem s'.mem ∧
      SlotsOk s'.mem b (o :: qs) (upd v o (v x + v y)) := by
  obtain hq1 := sep8_sep1 hq
  obtain hx' := sep1_get hq1 hx
  obtain hy' := sep1_get hq1 hy
  have hA := ACC_eq
  refine WP.mono (add_ok (by omega_using [ho, hA]) (by omega_using [hx', hA]) (by omega_using [hy', hA]) (sep8_o hq) (sep8_get hq hx)
    (sep8_get hq hy) hc) fun s' ⟨hr, hf, hv⟩ => ⟨hr, frame_o hf, fun q hq' => ?_⟩
  by_cases hqo : q = o
  · subst hqo
    rw [upd_self, ← hS x hx, ← hS y hy]
    exact toFe_add hv
  · rw [upd_of_ne _ _ hqo]
    exact slots_after hq1 ho (frame_o hf) hS ((List.mem_cons.mp hq').resolve_left hqo) hqo

theorem subSF {o x y : Nat} {qs : List Nat} {v : Nat → Fe} (hq : Sep8 o qs = true)
    (ho : o + 56 ≤ ACC) (hx : x ∈ qs) (hy : y ∈ qs) {s : State} (hc : Ctx b s)
    (hS : SlotsOk s.mem b qs v) :
    WP isa (.block (sub o x y)) s fun s' => Rest clob64 s s' ∧ Frame [⟨b + BitVec.ofNat 64 o, 56⟩, ⟨b + BitVec.ofNat 64 ACC, 112⟩] s.mem s'.mem ∧
      SlotsOk s'.mem b (o :: qs) (upd v o (v x - v y)) := by
  obtain hq1 := sep8_sep1 hq
  obtain hx' := sep1_get hq1 hx
  obtain hy' := sep1_get hq1 hy
  have hA := ACC_eq
  refine WP.mono (sub_ok (by omega_using [ho, hA]) (by omega_using [hx', hA]) (by omega_using [hy', hA]) (sep8_o hq) (sep8_get hq hx)
    (sep8_get hq hy) hc) fun s' ⟨hr, hf, hv⟩ => ⟨hr, frame_o hf, fun q hq' => ?_⟩
  by_cases hqo : q = o
  · subst hqo
    rw [upd_self, ← hS x hx, ← hS y hy]
    exact toFe_sub hv
  · rw [upd_of_ne _ _ hqo]
    exact slots_after hq1 ho (frame_o hf) hS ((List.mem_cons.mp hq').resolve_left hqo) hqo

/-- `a24 · [x]`, the ladder's multiplication by a one-word constant. -/
theorem mulSmallSF {o x : Nat} {qs : List Nat} {v : Nat → Fe} (hq : Sep8 o qs = true)
    (ho : o + 56 ≤ ACC) (hx : x ∈ qs) {s : State} (hc : Ctx b s) (hS : SlotsOk s.mem b qs v) :
    WP isa (.block (mulSmall o x 39081)) s fun s' => Rest clob64 s s' ∧
      Frame [⟨b + BitVec.ofNat 64 o, 56⟩, ⟨b + BitVec.ofNat 64 ACC, 112⟩] s.mem s'.mem ∧
      SlotsOk s'.mem b (o :: qs) (upd v o (VG.Spec.X448.a24 * v x)) := by
  obtain hq1 := sep8_sep1 hq
  obtain hx' := sep1_get hq1 hx
  have hA := ACC_eq
  obtain hK : (sext32 (39081 : BitVec 32)).toNat = 39081 := by decide
  refine WP.mono (mulSmall_ok (by rw [hK]; decide) (by rw [hK]; decide) (by omega_using [ho, hA]) (by omega_using [hx', hA])
    (sep8_o hq) (sep8_get hq hx) hc) fun s' ⟨hr, hf, hv⟩ => ⟨hr, frame_o hf, fun q hq' => ?_⟩
  by_cases hqo : q = o
  · subst hqo
    rw [upd_self, ← hS x hx]
    rw [hK] at hv
    exact toFe_mul hv
  · rw [upd_of_ne _ _ hqo]
    exact slots_after hq1 ho (frame_o hf) hS ((List.mem_cons.mp hq').resolve_left hqo) hqo

/-- The number of an element is unchanged if its doublewords are. -/
theorem V_congr64 {m m' : Mem} {q q' : Nat} (h : ∀ k < 7, ew m' b q k = ew m b q' k) :
    V m' b q = V m b q' := by
  rw [V_eq, V_eq]; exact val7_congr h

theorem cswapS {x y : Nat} {qs : List Nat} {v : Nat → Fe}
    (hq : Sep8 x qs = true) (hq' : Sep8 y qs = true)
    (hx : x ∈ qs) (hy : y ∈ qs) (hxy : x + 56 ≤ y ∨ y + 56 ≤ x) (hx1 : x + 56 ≤ SAVS1) (hy1 : y + 56 ≤ SAVS1)
    {s : State} (hc : Ctx b s) {sw : Nat}
    (hsw : sw ≤ 1) (h11 : s.gpr .t0 = 0 - BitVec.ofNat 64 sw) (hS : SlotsOk s.mem b qs v) :
    WP isa (.block (cswap x y)) s fun s' => Rest [.a2, .a4, .a5] s s' ∧ Frame [⟨b, SAVS1⟩] s.mem s'.mem ∧
      SlotsOk s'.mem b qs (swapV x y sw v) := by
  obtain hq1 := sep8_sep1 hq
  obtain hq1' := sep8_sep1 hq'
  obtain hx' := sep1_get hq1 hx
  obtain hy' := sep1_get hq1 hy
  have hA := ACC_eq
  refine WP.mono (cswap_ok (b := b) (by omega_using [hx', hA]) (by omega_using [hy', hA]) hxy (sep8_get hq hx) (sep8_get hq hy)
    hc hsw h11)
    fun s' h => ⟨h.rest, ?_, ?_⟩
  · refine h.frame.sub fun r hr => ⟨_, List.mem_singleton_self _, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> exact Offset.sub_base _ (by assumption)
  · intro q hq''
    have hlx : ∀ k < 7, ew s'.mem b x k = sel sw (ew s.mem b x k) (ew s.mem b y k) := h.lx
    have hly : ∀ k < 7, ew s'.mem b y k = sel sw (ew s.mem b y k) (ew s.mem b x k) := h.ly
    by_cases hqx : q = x
    · subst hqx
      simp only [swapV, ite_true]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hsw with rfl | rfl
      · rw [FS, V_congr64 (m := s.mem) (m' := s'.mem) (q' := q) fun k hk => by rw [hlx k hk]; rfl]; exact hS q hx
      · rw [FS, V_congr64 (m := s.mem) (m' := s'.mem) (q' := y) fun k hk => by rw [hlx k hk]; rfl]; exact hS y hy
    by_cases hqy : q = y
    · subst hqy
      simp only [swapV, hqx, ite_false, ite_true]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hsw with rfl | rfl
      · rw [FS, V_congr64 (m := s.mem) (m' := s'.mem) (q' := q) fun k hk => by rw [hly k hk]; rfl]; exact hS q hy
      · rw [FS, V_congr64 (m := s.mem) (m' := s'.mem) (q' := x) fun k hk => by rw [hly k hk]; rfl]; exact hS x hx
    · simp only [swapV, hqx, hqy, ite_false]
      obtain ⟨h1, h3, -⟩ := sep1_get hq1 hq''
      obtain ⟨h1', -⟩ := sep1_get hq1' hq''
      rw [FS, V_congr64 (m := s.mem) (m' := s'.mem) (q' := q) fun k hk => dw_frame h.frame fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact Offset.disjoint _ (by omega_using [hqx, h1, hk]) (by omega_using [hA, h3, hk]) (by omega_using [hx', hA])
        · exact Offset.disjoint _ (by omega_using [hqy, h1', hk]) (by omega_using [hA, h3, hk]) (by omega_using [hy', hA])]
      exact hS q hq''

end

end

section

open VG VG.RISCV64 VG.RISCV64.Steps VG.Impl.X448.RISCV64.R64 VG.Proof.X25519 VG.Proof.X25519.RISCV64
open VG.Impl.X448.RISCV64 (X1 X2 Z2 X3 Z3 A B C D AA BB E DA CB A24 ACC BITS)
open VG.Proof.X448.RISCV64 (FS SlotsOk SlotsOk.mono SlotsOk.congr upd FA swapV FOp FOp.out FOp.x FOp.y
  FOp.val runOps outsQ ladOps LQ ladV ladOps_vals ofNat_xor xor_le_one Bits cswap_fst cswap_snd)
open VG.Spec.X448 (P Fe Ladder ladderStep cswap a24)
open VG.Proof.X448 (toFe ladderAfter ladderAfter_step ladderStep_eq bit bit_le ladderAfter_swap_le)

/-- The registers the code changes: all but the pointers to `out` (`a0`) and
the working space (`a3`). -/
abbrev work : List Reg := [.t2, .t1, .t0, .t3, .t4, .t5, .t6, .a1, .a2, .a4, .a5, .a6, .a7]

/-- `s'` is `s` but for the registers `work` and the field area. -/
structure Stp (b : Addr) (s s' : State) : Prop where
  rest : Rest work s s'
  frame : Frame [FA b] s.mem s'.mem

theorem Stp.refl (b : Addr) (s : State) : Stp b s s := ⟨Rest.refl _ _, Frame.refl _ _⟩

theorem Stp.trans {b : Addr} {s₁ s₂ s₃ : State} (h₁ : Stp b s₁ s₂) (h₂ : Stp b s₂ s₃) : Stp b s₁ s₃ :=
  ⟨h₁.rest.trans h₂.rest, h₁.frame.trans h₂.frame⟩

theorem Stp.of_rest {b : Addr} {s s' : State} {ws : List Reg} (hr : Rest ws s s')
    (hws : ∀ r ∈ ws, r ∈ work) (hm : s'.mem = s.mem) : Stp b s s' :=
  ⟨hr.mono hws, by rw [hm]; exact Frame.refl _ _⟩

/-- Between field operations, from `s0`: `t2` and `t1` hold `a` and `c`,
and the slots `qs` the elements `v`. -/
structure Cur (b : Addr) (s0 : State) (a c : BitVec 64) (qs : List Nat) (v : Nat → Fe) (s : State) :
    Prop where
  ctx : Ctx b s
  stp : Stp b s0 s
  t2 : s.gpr .t2 = a
  t1 : s.gpr .t1 = c
  slots : SlotsOk s.mem b qs v

section
variable {b : Addr} {s0 : State} {a c : BitVec 64} {qs : List Nat} {v : Nat → Fe}

theorem Cur.next {s s' : State} (h : Cur b s0 a c qs v s) (hr : Rest clob64 s s')
    (hf : Frame [FA b] s.mem s'.mem) {qs' : List Nat} {v' : Nat → Fe}
    (hS : SlotsOk s'.mem b qs' v') : Cur b s0 a c qs' v' s' :=
  ⟨h.ctx.of_rest hr (by decide), h.stp.trans ⟨hr.mono (by decide), hf⟩,
    by rw [hr.gpr _ (by decide), h.t2], by rw [hr.gpr _ (by decide), h.t1], hS⟩

/-- `mulSF`, with the field area for its frame. -/
theorem mulS {o x y : Nat} {qs : List Nat} {v : Nat → Fe} (hq : Sep8 o qs = true)
    (ho : o + 56 ≤ ACC) (hx : x ∈ qs) (hy : y ∈ qs) {s : State} (hc : Ctx b s)
    (hS : SlotsOk s.mem b qs v) :
    WP isa (mul o x y) s fun s' => Rest clob64 s s' ∧ Frame [FA b] s.mem s'.mem ∧
      SlotsOk s'.mem b (o :: qs) (upd v o (v x * v y)) :=
  WP.mono (mulSF hq ho hx hy hc hS) fun _ ⟨hr, hf, h⟩ => ⟨hr, frame_FA ho hf, h⟩

/-- `addSF`, with the field area for its frame. -/
theorem addS {o x y : Nat} {qs : List Nat} {v : Nat → Fe} (hq : Sep8 o qs = true)
    (ho : o + 56 ≤ ACC) (hx : x ∈ qs) (hy : y ∈ qs) {s : State} (hc : Ctx b s)
    (hS : SlotsOk s.mem b qs v) :
    WP isa (.block (add o x y)) s fun s' => Rest clob64 s s' ∧ Frame [FA b] s.mem s'.mem ∧
      SlotsOk s'.mem b (o :: qs) (upd v o (v x + v y)) :=
  WP.mono (addSF hq ho hx hy hc hS) fun _ ⟨hr, hf, h⟩ => ⟨hr, frame_FA ho hf, h⟩

/-- `subSF`, with the field area for its frame. -/
theorem subS {o x y : Nat} {qs : List Nat} {v : Nat → Fe} (hq : Sep8 o qs = true)
    (ho : o + 56 ≤ ACC) (hx : x ∈ qs) (hy : y ∈ qs) {s : State} (hc : Ctx b s)
    (hS : SlotsOk s.mem b qs v) :
    WP isa (.block (sub o x y)) s fun s' => Rest clob64 s s' ∧ Frame [FA b] s.mem s'.mem ∧
      SlotsOk s'.mem b (o :: qs) (upd v o (v x - v y)) :=
  WP.mono (subSF hq ho hx hy hc hS) fun _ ⟨hr, hf, h⟩ => ⟨hr, frame_FA ho hf, h⟩

theorem opMul {o x y : Nat} (hq : Sep8 o qs = true) (ho : o + 56 ≤ ACC) (hx : x ∈ qs)
    (hy : y ∈ qs) {s : State} (h : Cur b s0 a c qs v s) :
    WP isa (mul o x y) s (Cur b s0 a c (o :: qs) (upd v o (v x * v y))) :=
  WP.mono (mulS hq ho hx hy h.ctx h.slots) fun _ ⟨hr, hf, hS⟩ => h.next hr hf hS

theorem opAdd {o x y : Nat} (hq : Sep8 o qs = true) (ho : o + 56 ≤ ACC) (hx : x ∈ qs)
    (hy : y ∈ qs) {s : State} (h : Cur b s0 a c qs v s) :
    WP isa (.block (add o x y)) s (Cur b s0 a c (o :: qs) (upd v o (v x + v y))) :=
  WP.mono (addS hq ho hx hy h.ctx h.slots) fun _ ⟨hr, hf, hS⟩ => h.next hr hf hS

theorem opSub {o x y : Nat} (hq : Sep8 o qs = true) (ho : o + 56 ≤ ACC) (hx : x ∈ qs)
    (hy : y ∈ qs) {s : State} (h : Cur b s0 a c qs v s) :
    WP isa (.block (sub o x y)) s (Cur b s0 a c (o :: qs) (upd v o (v x - v y))) :=
  WP.mono (subS hq ho hx hy h.ctx h.slots) fun _ ⟨hr, hf, hS⟩ => h.next hr hf hS

end

/-! ## Sequences of field operations

Their products are calls, so they write every caller-saved register but the
two pointers, and `ra`. Their results are below the slot `Y`, where their
callers keep registers. -/

/-- A field operation's code. -/
def fcode : FOp → Prog isa
  | .mul o x y => mulC o x y
  | .add o x y => .block (Impl.X448.RISCV64.R64.add o x y)
  | .sub o x y => .block (Impl.X448.RISCV64.R64.sub o x y)

/-- The operations `ops`, then `k`. -/
def opsCode : List FOp → Prog isa → Prog isa
  | [], k => k
  | op :: ops, k => .seq (fcode op) (opsCode ops k)

/-- What field operations with outputs below `Y` write: below `Y`, and the accumulator. -/
abbrev Low (b : Addr) : List Region := [⟨b, SAVS1⟩, ⟨b + BitVec.ofNat 64 ACC, 112⟩]

/-- Each operation's slots are separate or equal, its output below `Y`, and
its inputs known. -/
def opsOk : List FOp → List Nat → Bool
  | [], _ => true
  | op :: ops, qs => Sep8 op.out qs && op.out + 56 ≤ SAVS1 && qs.contains op.x &&
      qs.contains op.y && opsOk ops (op.out :: qs)

/-- Between field operations with calls, from `s0`: the slots `qs` hold the elements `v`. -/
structure CurC (b : Addr) (s0 : State) (qs : List Nat) (v : Nat → Fe) (s : State) : Prop where
  ctx : Ctx b s
  rest : Rest (.ra :: work) s0 s
  frame : Frame (Low b) s0.mem s.mem
  slots : SlotsOk s.mem b qs v

theorem CurC.refl {b : Addr} {s : State} {qs : List Nat} {v : Nat → Fe} (hc : Ctx b s)
    (hS : SlotsOk s.mem b qs v) : CurC b s qs v s := ⟨hc, Rest.refl _ _, Frame.refl _ _, hS⟩

theorem low_of {b : Addr} {o : Nat} (ho : o + 56 ≤ SAVS1) {m m' : Mem}
    (hf : Frame [⟨b + BitVec.ofNat 64 o, 56⟩, ⟨b + BitVec.ofNat 64 ACC, 112⟩] m m') : Frame (Low b) m m' :=
  hf.sub fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨_, List.mem_cons_self .., Offset.sub_base _ ho⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), fun _ h => h⟩

/-- What field operations write is in the field area. -/
theorem low_FA {b : Addr} {m m' : Mem} (hf : Frame (Low b) m m') : Frame [FA b] m m' :=
  hf.sub fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨_, List.mem_singleton_self _, Region.sub_prefix (by decide)⟩
    · exact ⟨_, List.mem_singleton_self _, Offset.sub_base _ (Nat.le_refl _)⟩

theorem op_ok {b : Addr} {s0 : State} {qs : List Nat} {v : Nat → Fe} (op : FOp)
    (hq : Sep8 op.out qs = true) (ho : op.out + 56 ≤ SAVS1) (hx : op.x ∈ qs) (hy : op.y ∈ qs)
    {s : State} (h : CurC b s0 qs v s) :
    WP isa (fcode op) s (CurC b s0 (op.out :: qs) (upd v op.out (op.val v))) := by
  have hA : op.out + 56 ≤ ACC := Nat.le_trans ho (by decide)
  have next : ∀ {s' : State} {ws : List Reg} {v' : Nat → Fe}, Rest ws s s' → (∀ r ∈ ws, r ∈ .ra :: work) →
      Frame [⟨b + BitVec.ofNat 64 op.out, 56⟩, ⟨b + BitVec.ofNat 64 ACC, 112⟩] s.mem s'.mem →
      SlotsOk s'.mem b (op.out :: qs) v' → CurC b s0 (op.out :: qs) v' s' := fun hr hw hf hS =>
    ⟨h.ctx.of_rest (hr.mono hw) (by decide), h.rest.trans (hr.mono hw), h.frame.trans (low_of ho hf), hS⟩
  cases op with
  | mul o x y => exact WP.mono (mulCSF hq hA hx hy h.ctx h.slots) fun _ ⟨hr, hf, hS⟩ => next hr (by decide) hf hS
  | add o x y => exact WP.mono (addSF hq hA hx hy h.ctx h.slots) fun _ ⟨hr, hf, hS⟩ => next hr (by decide) hf hS
  | sub o x y => exact WP.mono (subSF hq hA hx hy h.ctx h.slots) fun _ ⟨hr, hf, hS⟩ => next hr (by decide) hf hS

theorem ops_ok {b : Addr} {s0 : State} {k : Prog isa} {Q : State → Prop} :
    ∀ (ops : List FOp) (qs : List Nat) (v : Nat → Fe) (s : State), opsOk ops qs = true →
      CurC b s0 qs v s → (∀ s', CurC b s0 (outsQ ops qs) (runOps ops v) s' → WP isa k s' Q) →
      WP isa (opsCode ops k) s Q
  | [], _, _, s, _, h, hk => hk s h
  | op :: ops, qs, v, s, hok, h, hk => by
    simp only [opsOk, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hok
    obtain ⟨⟨⟨⟨h1, h3⟩, h4⟩, h5⟩, h6⟩ := hok
    exact WP.seq (WP.mono (op_ok op h1 h3 h4 h5 h) fun s' h' => ops_ok ops _ _ s' h6 h' hk)

/-! ## One iteration -/

/-- The loop invariant of the ladder from `sL`, before the iteration for the
bit `n - 1`: the counter in `s1`, and the swap in its slot. -/
structure LadInv (b : Addr) (k : Nat) (x1 : Fe) (sL : State) (n : Nat) (s : State) : Prop where
  ctx : Ctx b s
  rest : Rest (.s1 :: .ra :: work) sL s
  frame : Frame (⟨b + BitVec.ofNat 64 SWAP, 8⟩ :: Low b) sL.mem s.mem
  count : s.gpr .s1 = BitVec.ofNat 64 n
  swap : s.mem.readW (b + BitVec.ofNat 64 SWAP) 64 = BitVec.ofNat 64 (ladderAfter k x1 n).swap
  slots : SlotsOk s.mem b LQ (ladV x1 (ladderAfter k x1 n))

/-- The ladder's slots are not the swap's. -/
theorem swap_slots {m : Mem} {b : Addr} {v : Nat → Fe} (w : BitVec 64) (hS : SlotsOk m b LQ v) :
    SlotsOk (m.writeW (b + BitVec.ofNat 64 SWAP) w) b LQ v := fun q hq => by
  have hf : Frame [⟨b + BitVec.ofNat 64 SAVS1, 56⟩, ⟨b + BitVec.ofNat 64 ACC, 112⟩] m
      (m.writeW (b + BitVec.ofNat 64 SWAP) w) :=
    (Frame.refl _ _).writeW (List.mem_cons_self ..) _
      (Offset.contains b (by decide) (by decide) (by decide))
  exact slots_after (o := SAVS1) (qs := LQ) (by decide) (by decide) hf hS hq
    (fun e => absurd (e ▸ hq) (by decide))

/-- The start of an iteration, before its conditional swaps. -/
def headBit : List Instr :=
  [.addi .s1 .s1 (-1), .add .a1 .a3 .s1, .load .b .a1 .a1 BITS, .load .d .t2 .a3 SWAP,
    .store .d .a1 .a3 SWAP, .logic .xor .t2 .t2 .a1] ++ mask

theorem stepHead_eq : stepHead = headBit ++ (cswap X2 X3 ++ cswap Z2 Z3) := List.append_assoc ..

/-- After `headBit`: the counter, this bit in the swap's slot, and the mask of the swaps. -/
structure HeadBit (b : Addr) (k n sw : Nat) (s s' : State) : Prop where
  rest : Rest [.t2, .a1, .t0, .s1] s s'
  mem : s'.mem = s.mem.writeW (b + BitVec.ofNat 64 SWAP) (BitVec.ofNat 64 (bit k (n - 1)))
  count : s'.gpr .s1 = BitVec.ofNat 64 (n - 1)
  mask : s'.gpr .t0 = 0 - BitVec.ofNat 64 (sw ^^^ bit k (n - 1))

theorem headBit_ok {b : Addr} {k : Nat} {x1 : Fe} {sL : State} (hbits : Bits b k sL.mem)
    {n : Nat} (hn : 1 ≤ n) (hn' : n ≤ 448) {s : State} (h : LadInv b k x1 sL n s) :
    WP isa (.block headBit) s (HeadBit b k n (ladderAfter k x1 n).swap s) := by
  have hc := h.ctx
  have hB : BITS = 1064 := rfl
  have hA := ACC_eq
  obtain hsw := ladderAfter_swap_le k x1 hn'
  obtain hbt := bit_le k (n - 1)
  show WP isa (.block [_, _, _, _, _, _, _, _]) s _
  refine wp_subi (by decide) fun s1 u1 => ?_
  obtain e12 : s1.gpr .s1 = BitVec.ofNat 64 (n - 1) := by
    rw [u1.gpr, h.count, ofNat_sub_one hn (by omega_arith)]
  refine wp_add fun s2 u2 => ?_
  refine wp_lbz (a := b + BitVec.ofNat 64 (n - 1 + BITS)) (by decide)
    (by rw [u2.gpr, e12, u1.other _ (by decide), hc.a3, Offset.add_add])
    (by rw [u2.rd, u2.wr, u1.rd, u1.wr]; exact hc.inR (by omega_arith)) fun s3 u3 => ?_
  obtain e4 : s3.gpr .a1 = BitVec.ofNat 64 (bit k (n - 1)) := by
    rw [u3.gpr, u2.mem, u1.mem, h.frame _ fun r hr => ?_, Nat.add_comm, hbits _ (by omega_arith)]
    · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_arith)]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact fun h => Offset.disjoint b (d := n - 1 + BITS) (n := 1) (e := SWAP) (k := 8)
          (.inr (by simp only [SWAP]; omega_arith)) (by omega_arith) (by decide) _ (Region.contains_self _ _) h
      · exact fun h => Offset.disjoint_base b (d := n - 1 + BITS) (n := 1) (k := SAVS1)
          (by simp only [SAVS1]; omega_arith) (by omega_arith) _ (Region.contains_self _ _) h
      · exact fun h => Offset.disjoint b (d := n - 1 + BITS) (n := 1) (e := ACC) (k := 112)
          (.inr (by omega_arith)) (by omega_arith) (by decide) _ (Region.contains_self _ _) h
  have r3 : Rest [.s1, .a1] s s3 := (u1.rest (by decide)).trans ((u2.rest (by decide)).trans (u3.rest (by decide)))
  have c3 := hc.of_rest r3 (by decide)
  have m3 : s3.mem = s.mem := by rw [u3.mem, u2.mem, u1.mem]
  refine ld_ok c3 (by decide) (by decide) fun s4 u4 => ?_
  have c4 := c3.of_rest (u4.rest (ws := [.t2]) (by decide)) (by decide)
  refine sd_ok c4 (by decide) (by decide) fun s5 u5 => ?_
  have m5 : s5.mem = s.mem.writeW (b + BitVec.ofNat 64 SWAP) (BitVec.ofNat 64 (bit k (n - 1))) := by
    rw [u5.mem, u4.mem, m3, u4.other _ (by decide), e4]
  refine wp_xor fun s6 u6 => ?_
  obtain e0 : s6.gpr .t2 = BitVec.ofNat 64 ((ladderAfter k x1 n).swap ^^^ bit k (n - 1)) := by
    rw [u6.gpr, u5.gpr, u4.gpr, u4.other _ (by decide), e4, m3, h.swap,
      ofNat_xor (by omega_arith) (by omega_arith)]
  refine wp_li (by decide) fun s7 u7 => wp_sub fun s8 u8 => WP.block_nil ?_
  obtain e11 : s8.gpr .t0 = 0 - BitVec.ofNat 64 ((ladderAfter k x1 n).swap ^^^ bit k (n - 1)) := by
    rw [u8.gpr, u7.gpr, u7.other _ (by decide), e0]; rfl
  exact ⟨(r3.mono (by decide)).trans ((u4.rest (by decide)).trans ((u5.rest _).trans ((u6.rest (by decide)).trans
      ((u7.rest (by decide)).trans (u8.rest (by decide)))))),
    by rw [u8.mem, u7.mem, u6.mem, m5],
    by rw [u8.other _ (by decide), u7.other _ (by decide), u6.other _ (by decide), u5.gpr,
      u4.other _ (by decide), u3.other _ (by decide), u2.other _ (by decide), e12], e11⟩
theorem head_ok {b : Addr} {k : Nat} {x1 : Fe} {sL : State} (hbits : Bits b k sL.mem)
    {n : Nat} (hn : 1 ≤ n) (hn' : n ≤ 448) {s : State} (h : LadInv b k x1 sL n s) :
    WP isa (.block stepHead) s fun s' => Ctx b s' ∧ Rest (.s1 :: .ra :: work) sL s' ∧
      Frame (⟨b + BitVec.ofNat 64 SWAP, 8⟩ :: Low b) sL.mem s'.mem ∧
      s'.gpr .s1 = BitVec.ofNat 64 (n - 1) ∧
      s'.mem.readW (b + BitVec.ofNat 64 SWAP) 64 = BitVec.ofNat 64 (bit k (n - 1)) ∧
      SlotsOk s'.mem b LQ (swapV Z2 Z3 ((ladderAfter k x1 n).swap ^^^ bit k (n - 1))
        (swapV X2 X3 ((ladderAfter k x1 n).swap ^^^ bit k (n - 1)) (ladV x1 (ladderAfter k x1 n)))) := by
  have hc := h.ctx
  obtain hx := xor_le_one (ladderAfter_swap_le k x1 hn') (bit_le k (n - 1))
  rw [stepHead_eq]
  refine WP.append (headBit_ok hbits hn hn' h) fun s8 ⟨hr8, hm8, e8, e11⟩ => ?_
  obtain hc8 : Ctx b s8 := hc.of_rest hr8 (by decide)
  obtain hS8 : SlotsOk s8.mem b LQ (ladV x1 (ladderAfter k x1 n)) := by
    rw [hm8]; exact swap_slots _ h.slots
  refine WP.append (cswapS (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hc8 hx e11 hS8) fun s9 ⟨hr9, hf9, hS9⟩ => ?_
  obtain hc9 : Ctx b s9 := hc8.of_rest hr9 (by decide)
  refine WP.mono (cswapS (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hc9 hx (by rw [hr9.gpr _ (by decide), e11]) hS9) fun s10 ⟨hr10, hf10, hS10⟩ => ?_
  obtain hr : Rest [.t2, .a1, .a2, .a4, .a5, .t0, .s1] s s10 :=
    (hr8.mono (by decide)).trans ((hr9.mono (by decide)).trans (hr10.mono (by decide)))
  have keepW : s10.mem.readW (b + BitVec.ofNat 64 SWAP) 64 = s8.mem.readW (b + BitVec.ofNat 64 SWAP) 64 :=
    (hf9.trans hf10).readW (Region.contains_self _ _) (fun r hr => by
      rw [List.mem_singleton.mp hr]; exact Offset.disjoint_base b (by decide) (by decide)) (by decide)
  refine ⟨hc.of_rest hr (by decide), h.rest.trans (hr.mono (by decide)), h.frame.trans ?_, ?_, ?_, hS10⟩
  · refine Frame.trans (m₂ := s8.mem) ?_ ((hf9.trans hf10).sub fun r hr => ?_)
    · rw [hm8]
      exact (Frame.refl _ _).writeW (List.mem_cons_self ..) _ (Region.contains_self _ _)
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), fun _ h => List.mem_singleton.mp hr ▸ h⟩
  · rw [hr10.gpr _ (by decide), hr9.gpr _ (by decide), e8]
  · rw [keepW, hm8, Mem.readW_writeW_self64]

/-- The operations of an iteration before its multiplication by `a24`, and
after it. -/
def ladA : List FOp := ladOps.take 15
def ladB : List FOp := ladOps.drop 16

theorem step_eq : step = .seq (.block stepHead)
    (opsCode ladA (.seq (.block (mulSmall Z2 E 39081)) (opsCode ladB (.block [])))) := rfl

theorem ladA_ok : opsOk ladA LQ = true := by decide

theorem ladB_ok : opsOk ladB (Z2 :: outsQ ladA LQ) = true := by decide

/-- The multiplication by `a24` is `ladOps`'s by the slot `A24`, which holds `a24`. -/
theorem ladAB_vals (k : Nat) (x1 : Fe) (st : Ladder) (t : Nat) (q : Nat) :
    runOps ladB (upd (runOps ladA (swapV Z2 Z3 (st.swap ^^^ bit k t) (swapV X2 X3 (st.swap ^^^ bit k t)
      (ladV x1 st)))) Z2 (a24 * runOps ladA (swapV Z2 Z3 (st.swap ^^^ bit k t)
        (swapV X2 X3 (st.swap ^^^ bit k t) (ladV x1 st))) E)) q =
    runOps ladOps (swapV Z2 Z3 (st.swap ^^^ bit k t) (swapV X2 X3 (st.swap ^^^ bit k t)
      (ladV x1 st))) q := by
  simp only [ladA, ladB, ladOps, List.take, List.drop, runOps, FOp.out, FOp.val, upd, swapV, ladV,
    X1, X2, Z2, X3, Z3, A, B, C, D, AA, BB, E, DA, CB, A24, Nat.reduceEqDiff, ↓reduceIte]

theorem step_ok {b : Addr} {k : Nat} {x1 : Fe} {sL : State} (hbits : Bits b k sL.mem)
    {n : Nat} (hn : 1 ≤ n) (hn' : n ≤ 448) {s : State} (h : LadInv b k x1 sL n s) :
    WP isa step s fun s' => LadInv b k x1 sL (n - 1) s' ∧ (s'.gpr .s1 != 0) = decide (n - 1 ≠ 0) := by
  rw [step_eq]
  refine WP.seq (WP.mono (head_ok hbits hn hn' h) fun s1 ⟨c1, r1, f1, e1, w1, sl1⟩ =>
    ops_ok ladA LQ _ s1 ladA_ok (CurC.refl c1 sl1) fun s2 h2 => ?_)
  refine WP.seq (WP.mono (mulSmallSF (o := Z2) (x := E) (by decide) (by decide) (by decide) h2.ctx h2.slots)
    fun s3 ⟨r3, f3, sl3⟩ => ops_ok ladB _ _ s3 ladB_ok ⟨h2.ctx.of_rest r3 (by decide),
      h2.rest.trans (r3.mono (by decide)), h2.frame.trans (low_of (by decide) f3), sl3⟩ fun s4 h4 => ?_)
  have e4 : s4.gpr .s1 = BitVec.ofNat 64 (n - 1) := (h4.rest.gpr _ (by decide)).trans e1
  have w4 : s4.mem.readW (b + BitVec.ofNat 64 SWAP) 64 = s1.mem.readW (b + BitVec.ofNat 64 SWAP) 64 :=
    h4.frame.readW (Region.contains_self _ _) (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact Offset.disjoint_base b (by decide) (by decide)
      · exact Offset.disjoint b (by decide) (by decide) (by decide)) (by decide)
  refine WP.block_nil ⟨⟨h4.ctx, r1.trans (h4.rest.mono (by decide)),
    f1.trans (h4.frame.mono fun _ hr => List.mem_cons_of_mem _ hr), e4, ?_, ?_⟩, ?_⟩
  · rw [w4, w1, ladderAfter_step k x1 (show n - 1 < 448 by omega_arith), Nat.sub_add_cancel hn,
      ladderStep_eq]
  · refine (h4.slots.mono (by decide)).congr fun q hq => ?_
    rw [ladderAfter_step k x1 (show n - 1 < 448 by omega_arith), Nat.sub_add_cancel hn,
      ladAB_vals]
    exact ladOps_vals k x1 _ (n - 1) q hq
  · rw [e4, ofNat_ne_zero (by omega_arith)]

/-- The ladder, from the state with the bits of the scalar in `BITS` and the
initial elements in `LQ`. -/
theorem ladder_ok {b : Addr} {k : Nat} {x1 : Fe} {s : State} (hc : Ctx b s) (hbits : Bits b k s.mem)
    (hS : SlotsOk s.mem b LQ (ladV x1 (VG.Proof.X448.init x1))) :
    WP isa ladder s fun s' => Stp b s s' ∧ Ctx b s' ∧
      s'.gpr .t2 = BitVec.ofNat 64 (ladderAfter k x1 0).swap ∧
      SlotsOk s'.mem b LQ (ladV x1 (ladderAfter k x1 0)) := by
  unfold ladder
  -- The saved registers, the counter and the swap.
  refine WP.seq (sd_ok hc (by decide) (by decide) fun s1 u1 => ?_)
  have c1 := hc.of_rest (u1.rest []) (by decide)
  refine sd_ok c1 (by decide) (by decide) fun s2 u2 => wp_li (by decide) fun s3 u3 => wp_li (by decide) fun s4 u4 => ?_
  have r4 : Rest [.s1, .a4] s s4 := (u1.rest _).trans ((u2.rest _).trans ((u3.rest (by decide)).trans (u4.rest (by decide))))
  have c4 := hc.of_rest r4 (by decide)
  refine sd_ok c4 (by decide) (by decide) fun s5 u5 => WP.block_nil ?_
  have r5 : Rest [.s1, .a4] s s5 := r4.trans (u5.rest _)
  have c5 := hc.of_rest r5 (by decide)
  have m2 : s2.mem = (s.mem.writeW (b + BitVec.ofNat 64 SAVS1) (s.gpr .s1)).writeW
      (b + BitVec.ofNat 64 SAVRA) (s.gpr .ra) := by rw [u2.mem, u1.mem, u1.gpr]
  have m5 : s5.mem = s2.mem.writeW (b + BitVec.ofNat 64 SWAP) (0 : BitVec 64) := by
    rw [u5.mem, u4.gpr, u4.mem, u3.mem]; rfl
  have fY : Frame [⟨b + BitVec.ofNat 64 SAVS1, 56⟩, ⟨b + BitVec.ofNat 64 ACC, 112⟩] s.mem s5.mem := by
    rw [m5, m2]
    exact (((Frame.refl _ _).writeW (List.mem_cons_self ..) _
      (Offset.contains b (by decide) (by decide) (by decide))).writeW (List.mem_cons_self ..) _
      (Offset.contains b (by decide) (by decide) (by decide))).writeW (List.mem_cons_self ..) _
      (Offset.contains b (by decide) (by decide) (by decide))
  have fA : Frame [FA b] s.mem s5.mem := frame_FA (o := SAVS1) (by decide) fY
  have bits5 : Bits b k s5.mem := fun t ht => by
    rw [← hbits t ht]
    refine fA _ fun r hr hcon => ?_
    rw [List.mem_singleton.mp hr] at hcon
    have hB : BITS = 1064 := rfl
    exact Offset.disjoint_base b (d := BITS + t) (n := 1) (k := ACC + 112)
      (by have := ACC_eq; omega_using [this, hB]) (by omega_using [ht, hB]) _ (Region.contains_self _ _) hcon
  have start : LadInv b k x1 s5 448 s5 := ⟨c5, Rest.refl _ _, Frame.refl _ _,
    by rw [u5.gpr, u4.other _ (by decide), u3.gpr], by rw [m5, Mem.readW_writeW_self64]; rfl,
    fun q hq => slots_after (o := SAVS1) (qs := LQ) (by decide) (by decide) fY hS hq
      (fun e => absurd (e ▸ hq) (by decide))⟩
  refine WP.seq (WP.mono (Q := LadInv b k x1 s5 0) (WP.loop (M := isa)
    (fun m s' => 1 ≤ m ∧ m ≤ 448 ∧ LadInv b k x1 s5 m s') ?_ 448 s5 ⟨by decide, Nat.le_refl _, start⟩)
    fun s' h' => ?_)
  · rintro m s' ⟨h1, h2, hl⟩
    refine WP.mono (step_ok bits5 h1 h2 hl) fun s'' ⟨hl', hz⟩ => ?_
    by_cases hm : m - 1 = 0
    · exact .inl ⟨by rw [eval_nonzero, hz]; simp [hm], by rw [hm] at hl'; exact hl'⟩
    · exact .inr ⟨by rw [eval_nonzero, hz]; simp [hm], m - 1, by omega_arith, by omega_arith, by omega_arith, hl'⟩
  -- The saved registers and the swap back.
  have kept : ∀ d, (d = SAVS1 ∨ d = SAVRA) → s'.mem.readW (b + BitVec.ofNat 64 d) 64 =
      s2.mem.readW (b + BitVec.ofNat 64 d) 64 := fun d hd => by
    rw [h'.frame.readW (Region.contains_self _ _) (fun r hr => ?_) (by decide), m5,
      Mem.readW_writeW_sep (Offset.sep b (by rcases hd with rfl | rfl <;> decide)
        (by rcases hd with rfl | rfl <;> decide) (by decide)) (by decide)]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact Offset.disjoint b (by rcases hd with rfl | rfl <;> decide)
        (by rcases hd with rfl | rfl <;> decide) (by decide)
    · exact Offset.disjoint_base b (by rcases hd with rfl | rfl <;> decide) (by rcases hd with rfl | rfl <;> decide)
    · exact Offset.disjoint b (by rcases hd with rfl | rfl <;> decide)
        (by rcases hd with rfl | rfl <;> decide) (by decide)
  have kra : s'.mem.readW (b + BitVec.ofNat 64 SAVRA) 64 = s.gpr .ra := by
    rw [kept _ (.inr rfl), m2, Mem.readW_writeW_self64]
  have ks1 : s'.mem.readW (b + BitVec.ofNat 64 SAVS1) 64 = s.gpr .s1 := by
    rw [kept _ (.inl rfl), m2, Mem.readW_writeW_sep (Offset.sep b (by decide) (by decide) (by decide)) (by decide),
      Mem.readW_writeW_self64]
  refine ld_ok h'.ctx (by decide) (by decide) fun t1 v1 => ?_
  have d1 := h'.ctx.of_rest (v1.rest (ws := [.ra]) (by decide)) (by decide)
  refine ld_ok d1 (by decide) (by decide) fun t2 v2 => ?_
  have d2 := d1.of_rest (v2.rest (ws := [.s1]) (by decide)) (by decide)
  refine ld_ok d2 (by decide) (by decide) fun t3 v3 => WP.block_nil ?_
  have rt : Rest [.ra, .s1, .t2] s' t3 :=
    (v1.rest (by decide)).trans ((v2.rest (by decide)).trans (v3.rest (by decide)))
  have mt : t3.mem = s'.mem := by rw [v3.mem, v2.mem, v1.mem]
  have all := (r5.mono (ws' := .s1 :: .ra :: work) (by decide)).trans
    (h'.rest.trans (rt.mono (ws' := .s1 :: .ra :: work) (by decide)))
  refine ⟨⟨⟨fun r hr => ?_, all.rd, all.wr, all.sp⟩, ?_⟩, h'.ctx.of_rest rt (by decide), ?_, by rw [mt]; exact h'.slots⟩
  · by_cases e1 : r = .ra
    · subst r
      rw [v3.other _ (by decide), v2.other _ (by decide), v1.gpr, kra]
    by_cases e2 : r = .s1
    · subst r
      rw [v3.other _ (by decide), v2.gpr, v1.mem, ks1]
    · exact all.gpr r (by simp only [List.mem_cons, not_or] at hr ⊢; exact ⟨e2, e1, hr⟩)
  · rw [mt]
    refine fA.trans (h'.frame.sub fun r hr => ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨_, List.mem_singleton_self _, Offset.sub_base _ (by decide)⟩
    · exact ⟨_, List.mem_singleton_self _, Region.sub_prefix (by decide)⟩
    · exact ⟨_, List.mem_singleton_self _, Offset.sub_base _ (Nat.le_refl _)⟩
  · rw [v3.gpr, v2.mem, v1.mem, h'.swap]

end

end VG.Proof.X448.RISCV64.R64
