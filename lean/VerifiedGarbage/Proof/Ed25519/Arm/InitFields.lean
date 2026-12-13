module

public import VerifiedGarbage.Impl.Ed25519.Arm.FieldMemory
public import VerifiedGarbage.Proof.Ed25519.Arm.FieldProg
import VerifiedGarbage.Proof.Framework.Range
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.Lit

/-! Establish the limb bounds for the whole field workspace. -/

@[expose] public section

namespace VG.Proof.Ed25519.Arm
open VG VG.Arm VG.Impl.Ed25519.Arm VG.Proof.X25519.Arm
variable {b : BitVec 32}

/-- Stores of register `r` into the `n` words from `o`. -/
theorem stores_ok {r : Reg} {o n : Nat} (ho : o + 4 * n ≤ 4096) {s : State} (hc : Ctx b s) :
    WP isa (.block (storeN r o n)) s fun s' =>
      (∀ j < n, wd s'.mem (State.addr b) (o + 4 * j) = (s.gpr r).toNat) ∧
      Frame [⟨State.addr b + BitVec.ofNat 64 o, 4 * n⟩] s.mem s'.mem ∧ s'.gpr = s.gpr ∧ Rest [] s s' := by
  unfold storeN
  refine WP.mono (wp_range_flatMap (M := isa)
    (fun m s' => (∀ j < m, wd s'.mem (State.addr b) (o + 4 * j) = (s.gpr r).toNat) ∧
      Frame [⟨State.addr b + BitVec.ofNat 64 o, 4 * m⟩] s.mem s'.mem ∧ s'.gpr = s.gpr ∧ Rest [] s s')
    (fun m s' hm ⟨h1, h2, h3, h4⟩ => ?_) n (Nat.le_refl _) s
    ⟨fun _ h => absurd h (Nat.not_lt_zero _), Frame.refl _ _, rfl, Rest.refl _ _⟩) fun s' h => h
  refine str0_ok (hc.of_rest h4 (by decide)) (d := o + 4 * m) (by omega_using [ho, hm]) fun s2 u2 =>
    WP.block_nil ⟨fun j hj => ?_, ?_, by rw [u2.gpr, h3], h4.trans (u2.rest _)⟩
  · rw [u2.mem]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · rw [wd_write_other _ _ _ (by omega_using [hj]) (by omega_arith) (by omega_using [ho, hm])]; exact h1 j hj
    · rw [wd_write_self, h3]
  · rw [u2.mem]
    exact (h2.sub fun r hr => ⟨_, List.mem_singleton_self _, by
      rw [List.mem_singleton.mp hr]; exact Region.sub_prefix (by omega_using [])⟩).writeW
      (List.mem_singleton_self _) _ (Offset.contains _ (by omega_using []) (by omega_using []) (by omega_using [ho, hm]))

/-- One store of `r3`, which is zero, through the pointer in `r2`, to word `N` from byte 64: the
words below `N` stay zero and word `N` becomes zero, inside `R`. -/
theorem zstore_ok {t : State} (hc : Ctx b t) {N off : Nat} (hN : N < 352) (hoff : off ≤ 4 * N)
    (hoff' : off < 16) (hp : t.gpr .r2 = b + BitVec.ofNat 32 (64 + 4 * N - off)) (hz : t.gpr .r3 = 0)
    (hw : ∀ j < N, wd t.mem (State.addr b) (64 + 4 * j) = 0) {m₀ : Mem}
    (hf : Frame [⟨State.addr b + BitVec.ofNat 64 64, 1408⟩] m₀ t.mem) {is : List Instr} {Q : State → Prop}
    (k : ∀ t', Rest [] t t' → t'.gpr = t.gpr → (∀ j < N + 1, wd t'.mem (State.addr b) (64 + 4 * j) = 0) →
      Frame [⟨State.addr b + BitVec.ofNat 64 64, 1408⟩] m₀ t'.mem → WP isa (.block is) t' Q) :
    WP isa (.block (.str .r3 .r2 off :: is)) t Q := by
  have ha : State.addr (t.gpr .r2 + BitVec.ofNat 32 off) = State.addr b + BitVec.ofNat 64 (64 + 4 * N) := by
    rw [hp, BitVec.add_assoc, BitVec.ofNat_add_ofNat, Nat.sub_add_cancel (by omega_using [hoff])]
    have := hc.ea (d := 64 + 4 * N) (by omega_using [hN])
    rwa [hc.r0] at this
  refine wp_str (by omega_using [hoff']) ha (hc.inW (d := 64 + 4 * N) (n := 4) (by omega_using [hN]))
    fun t' u => k t' (u.rest _) u.gpr (fun j hj => ?_) ?_
  · rw [u.mem]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · rw [wd_write_other _ _ _ (by omega_using [hj]) (by omega_arith) (by omega_using [hN])]; exact hw j hj
    · rw [wd_write_self, hz]; rfl
  · rw [u.mem]
    exact hf.writeW (List.mem_singleton_self _) _
      (Offset.contains _ (by omega_using []) (by omega_using [hN]) (by omega_using [hN]))

/-- The loop of `initFields`, with `m` passes left. -/
def InitInv (b : BitVec 32) (s : State) (m : Nat) (t : State) : Prop :=
  1 ≤ m ∧ m ≤ 88 ∧ Rest [.r1, .r2, .r3] s t ∧ t.gpr .r3 = 0 ∧
    t.gpr .r2 = b + BitVec.ofNat 32 (64 + 16 * (88 - m)) ∧ t.gpr .r1 = BitVec.ofNat 32 m ∧
    (∀ j < 4 * (88 - m), wd t.mem (State.addr b) (64 + 4 * j) = 0) ∧
    Frame [⟨State.addr b + BitVec.ofNat 64 64, 1408⟩] s.mem t.mem

/-- The 352 words from byte 64 cleared, changing no register but `r1`, `r2` and `r3`. -/
theorem initLoop_ok {s : State} (hc : Ctx b s) :
    WP isa initFields s fun t => (∀ j < 352, wd t.mem (State.addr b) (64 + 4 * j) = 0) ∧
      Frame [⟨State.addr b + BitVec.ofNat 64 64, 1408⟩] s.mem t.mem ∧ Rest [.r1, .r2, .r3] s t := by
  refine WP.seq (wp_mov (op2_imm (by decide)) fun u1 h1 => wp_dp (op2_imm (by decide)) fun u2 h2 =>
    wp_mov (op2_imm (by decide)) fun u3 h3 => WP.block_nil ?_)
  have r3 : Rest [.r1, .r2, .r3] s u3 :=
    ((h1.rest (by decide)).trans (h2.rest (by decide))).trans (h3.rest (by decide))
  refine WP.loop (M := isa) (Inv := InitInv b s) ?_ 88 u3 ⟨by decide, by decide, r3, ?_, ?_, ?_,
    fun j hj => absurd hj (by omega_arith), ?_⟩
  · intro m t ⟨hm1, hm2, hr, hz, hp, h1', hw, hf⟩
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega_using [hm1]⟩
    have hct : Ctx b t := hc.of_rest hr (by decide)
    have hN : 4 * (88 - (m + 1)) + 3 < 352 := by omega_using [hm1]
    refine zstore_ok hct (N := 4 * (88 - (m + 1))) (off := 0) (by omega_using [hN]) (by omega_arith) (by decide)
      (by rw [hp]; congr 2; omega_using []) hz hw hf fun t1 r1 g1 w1 f1 => ?_
    refine zstore_ok (hct.of_rest r1 (by decide)) (N := 4 * (88 - (m + 1)) + 1) (off := 4) (by omega_using [hN])
      (by omega_arith) (by decide) (by rw [g1, hp]; congr 2; omega_using [hm2]) (by rw [g1, hz]) w1 f1
      fun t2 r2 g2 w2 f2 => ?_
    refine zstore_ok ((hct.of_rest r1 (by decide)).of_rest r2 (by decide)) (N := 4 * (88 - (m + 1)) + 2) (off := 8)
      (by omega_using [hN]) (by omega_arith) (by decide) (by rw [g2, g1, hp]; congr 2; omega_using [hm2])
      (by rw [g2, g1, hz]) w2 f2 fun t3 r3' g3 w3 f3 => ?_
    refine zstore_ok (((hct.of_rest r1 (by decide)).of_rest r2 (by decide)).of_rest r3' (by decide))
      (N := 4 * (88 - (m + 1)) + 3) (off := 12) (by omega_using [hN]) (by omega_arith) (by decide)
      (by rw [g3, g2, g1, hp]; congr 2; omega_using [hm2]) (by rw [g3, g2, g1, hz]) w3 f3 fun t4 r4 g4 w4 f4 => ?_
    refine wp_dp (op2_imm (by decide)) fun t5 u5 => wp_subs (op2_imm (by decide)) fun t6 u6 z6 => WP.block_nil ?_
    have hr6 : Rest [.r1, .r2, .r3] s t6 :=
      hr.trans ((((r1.trans r2).trans r3').trans r4).mono (by decide) |>.trans
        ((u5.rest (by decide)).trans (u6.rest (by decide))))
    have m6 : t6.mem = t4.mem := by rw [u6.mem, u5.mem]
    have e1 : t4.gpr .r1 - 1 = BitVec.ofNat 32 m := by
      rw [g4, g3, g2, g1, h1', BitVec.ofNat_add]
      change BitVec.ofNat 32 m + (1 : BitVec 32) - 1 = _
      exact BitVec.add_sub_cancel _ _
    have b6 : t6.gpr .r1 = BitVec.ofNat 32 m := by
      rw [u6.gpr, u5.other _ (by decide)]; exact e1
    have hz6 : t6.z = decide (m = 0) := by
      rw [z6, u5.other _ (by decide), e1, ofNat_beq_zero (by omega_using [hm2])]
    have p6 : t6.gpr .r2 = b + BitVec.ofNat 32 (64 + 16 * (88 - m)) := by
      rw [u6.other _ (by decide), u5.gpr, g4, g3, g2, g1, hp]
      change b + BitVec.ofNat 32 _ + BitVec.ofNat 32 16 = _
      rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
      congr 2
      omega_using [hm1, hm2]
    have z6' : t6.gpr .r3 = 0 := by
      rw [u6.other _ (by decide), u5.other _ (by decide), g4, g3, g2, g1, hz]
    have w6 : ∀ j < 4 * (88 - m), wd t6.mem (State.addr b) (64 + 4 * j) = 0 := fun j hj => by
      rw [m6]; exact w4 j (by omega_using [hj, hm2])
    have f6 : Frame [⟨State.addr b + BitVec.ofNat 64 64, 1408⟩] s.mem t6.mem := by rw [m6]; exact f4
    simp only [VG.Arm.eval, hz6]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact .inl ⟨rfl, fun j hj => w6 j (by omega_using [hj]), f6, hr6⟩
    · exact .inr ⟨by simp only [decide_eq_false (by omega_using [hm] : m ≠ 0), Bool.not_false],
        m, by omega_using [], ⟨by omega_using [hm], by omega_using [hm2], hr6, z6', p6, b6, w6, f6⟩⟩
  · rw [h3.other _ (by decide), h2.other _ (by decide), h1.gpr]
  · rw [h3.other _ (by decide), h2.gpr, h1.other _ (by decide), hc.r0]; rfl
  · rw [h3.gpr]; rfl
  · rw [h3.mem, h2.mem, h1.mem]; exact Frame.refl _ _

/-- `initFields_ok`, which also changes no register but X25519's `clob`. -/
theorem initFields_rest {s : State} (hc : Ctx b s) :
    WP isa initFields s fun t => Keep b s t ∧ Rest clob s t ∧ AllLim t.mem b ∧
      ∀ i : Slot, env t.mem b i = 0 := by
  refine WP.mono (initLoop_ok hc) fun t ⟨hout, hf, hr⟩ => ?_
  have he : ∀ (i : Slot) k, k < 16 → limb t.mem (State.addr b) (offset i) k = 0 := by
    intro i k hk
    have h := hout (16 * i.val + k) (by omega_using [hk])
    have hd : 64 + 4 * (16 * i.val + k) = offset i + 4 * k := by
      simp only [offset]
      omega_using []
    rw [hd] at h
    exact h
  refine ⟨⟨hr.mono (by decide), ?_⟩, hr.mono (by decide), fun i k hk => by rw [he i k hk]; decide, fun i => ?_⟩
  · exact hf.sub fun r hmem => ⟨_, List.mem_singleton_self _, by
      rw [List.mem_singleton.mp hmem]; exact Offset.sub _ (by decide) (by decide)⟩
  · change VG.Proof.X25519.toFe (val16 (limb t.mem (State.addr b) (offset i)) 16) = 0
    rw [val16_congr (he i), val16_zero_fn]
    rfl

theorem initFields_ok {s : State} (hc : Ctx b s) :
    WP isa initFields s fun t => Keep b s t ∧ AllLim t.mem b ∧
      ∀ i : Slot, env t.mem b i = 0 :=
  WP.mono (initFields_rest hc) fun _ ⟨k, _, l, e⟩ => ⟨k, l, e⟩

end VG.Proof.Ed25519.Arm
