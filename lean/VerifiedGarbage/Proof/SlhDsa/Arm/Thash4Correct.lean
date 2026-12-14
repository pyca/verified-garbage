module

public import VerifiedGarbage.Proof.SlhDsa.Arm.Thash4Lane
import VerifiedGarbage.Proof.Sha3.Arm.Permute
import VerifiedGarbage.Proof.MdStream.Arm.Common
import VerifiedGarbage.Proof.Sha512.Arm.Rounds
import VerifiedGarbage.Proof.Framework.Arm.Exec
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Sha3.Arith

-- separate module: it builds in parallel with the constant-time check (`Thash4CT`).

/-!
# SLH-DSA on ARMv7: SHAKE's `thash4`, correctness

`Thash4.thash4 n` from a state satisfying `Thash4Pre shakeFam n` ends with
each of the `count` outputs `SHAKE256` of its message, the callee-saved
registers and `sp` kept, and memory changed only in the outputs and the first
`workUsed` bytes of `work` (`correct`). The proof follows the code: the
prologue saves the caller's registers (`pro_ok`); each lane (`lane_ok`)
zeroes the state (`start_ok`), absorbs the message (`absorb_ok`,
`Thash4Lane`), pads it (`pad_ok`), permutes the state and copies its first
`n` bytes to the output (`next_ok`), which are `SHAKE256` of the message
(`Proof/SlhDsa/Shake.lean`); the epilogue restores the registers.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.Arm.Thash4

open VG VG.Arm
open VG.Impl.SlhDsa.Arm (mov zeroWords copyWords)
open VG.Impl.SlhDsa.Arm.Thash4 (pro restore start pad next lane thash4)
open VG.Spec.Sha3 (bytesAt keccakF stateAt)
open VG.Proof.Sha3 (byteOf xorByte Rep rep_nil ext_bytes byteOf_stateAt stateAt_xorByte)
open VG.Proof.MdStream.Arm (Upd Mupd Fupd op2_imm op2_reg wp_mov wp_add wp_sub wp_subs wp_ldr wp_str wp_ldrb
  wp_strb)
open VG.Proof.Sha512.Arm (wp_eor)
open VG.Proof.SlhDsa (finalState)

variable {n : Nat} {σ : State}

/-! ## The prologue -/

theorem pro_eq : pro = slots.map (fun p => Instr.str p.1 .r4 p.2) ++
    ([mov .r5 .r0, mov .r6 .r1, mov .r7 .r2, mov .r8 .r3] : List Instr) := rfl

theorem pro_ok (hp : Thash4Pre shakeFam n σ) : WP isa (.block pro) σ (Base n σ 0) := by
  have hW := wfit hp
  rw [pro_eq]
  refine Spill.save_slots_ok slots_ok (by omega_using [hW])
    (fun d _ hd => in_work hp rfl (by omega_using [hd])) ?_
  refine wp_mov (op2_reg _ _) fun s₁ u₁ => wp_mov (op2_reg _ _) fun s₂ u₂ => wp_mov (op2_reg _ _) fun s₃ u₃ =>
    wp_mov (op2_reg _ _) fun s₄ u₄ => WP.block_nil ?_
  refine ⟨by rw [u₄.rd, u₃.rd, u₂.rd, u₁.rd], by rw [u₄.wr, u₃.wr, u₂.wr, u₁.wr],
    by rw [u₄.sp, u₃.sp, u₂.sp, u₁.sp], ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  · rw [u₄.other _ (by decide), u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide)]
  · rw [u₄.other _ (by decide), u₃.other _ (by decide), u₂.other _ (by decide), u₁.gpr]; simp
  · rw [u₄.other _ (by decide), u₃.other _ (by decide), u₂.gpr, u₁.other _ (by decide)]
  · rw [u₄.other _ (by decide), u₃.gpr, u₂.other _ (by decide), u₁.other _ (by decide)]
  · rw [u₄.gpr, u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide)]; simp
  · rw [u₄.mem, u₃.mem, u₂.mem, u₁.mem]
    refine (Spill.saveMem_frame_slots slots_ok _ _ _).sub fun r hr => ?_
    rw [List.mem_singleton] at hr; subst hr
    exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), Offset.sub_base _ (by simp only [workUsed]; omega_using [])⟩
  · rw [u₄.mem, u₃.mem, u₂.mem, u₁.mem]
    exact Spill.saveMem_saved _ _ _ _ slots_ok

/-! ## Zeroing the state -/

theorem zero_byte (q : Nat) : byteOf Spec.Sha3.zero q = 0 := by
  have : (Spec.Sha3.zero)[q / 8]! = 0 := by
    by_cases h : q / 8 < 25
    · rw [getElem!_pos Spec.Sha3.zero (q / 8) h]; simp [Spec.Sha3.zero]
    · rw [getElem!_neg Spec.Sha3.zero (q / 8) h]; rfl
  rw [byteOf, this]; simp

theorem zeros_ok (hp : Thash4Pre shakeFam n σ) : ∀ j ≤ 50, ∀ t : State, t.gpr .r4 = σ.gpr .r4 →
    t.gpr .r12 = 0 → t.wr = σ.wr →
    WP isa (.block ((List.range j).map fun i => .str .r12 .r4 (0 + 4 * i))) t (fun t' =>
      t'.gpr = t.gpr ∧ t'.rd = t.rd ∧ t'.wr = t.wr ∧ t'.sp = t.sp ∧
      (∀ q < 4 * j, t'.mem (W σ + BitVec.ofNat 64 q) = 0) ∧ Frame [⟨W σ, 712⟩] t.mem t'.mem) := by
  intro j
  induction j with
  | zero => intro _ t _ _ _; exact WP.block_nil ⟨rfl, rfl, rfl, rfl, fun q hq => absurd hq (by omega_using [hq]), Frame.refl _ _⟩
  | succ j ih =>
    intro hj t h4 h12 hw
    rw [List.range_succ, List.map_append]
    refine WP.block_append (WP.mono (ih (by omega_using [hj]) t h4 h12 hw) fun t₁ ⟨g₁, r₁, w₁, p₁, b₁, f₁⟩ => ?_)
    refine wp_str (a := W σ + BitVec.ofNat 64 (4 * j)) (by omega_using [hj])
      (by rw [g₁, h4, Nat.zero_add]; exact addr_work hp (by omega_using [hj]))
      (in_work hp (by rw [w₁, hw]) (by omega_using [hj])) fun t₂ m₂ => WP.block_nil ?_
    refine ⟨by rw [m₂.gpr, g₁], by rw [m₂.rd, r₁], by rw [m₂.wr, w₁], by rw [m₂.sp, p₁], fun q hq => ?_, ?_⟩
    · rw [m₂.mem, g₁, h12, writeW32_off _ _ _ (by omega_using [hj]) (by omega_using [hq, hj])]
      by_cases c : 4 * j ≤ q ∧ q < 4 * j + 4
      · rw [ite_eq_left c]; simp
      · rw [ite_eq_right c]; exact b₁ q (by omega_using [hq, c])
    · rw [m₂.mem]
      exact f₁.writeW (List.mem_singleton_self _) _ (Offset.contains_base _ (by omega_using [hj]) (by omega_using [hj]))

theorem start_eq : start = .mov .r12 (.imm 0) :: ((List.range 50).map fun i => .str .r12 .r4 (0 + 4 * i)) ++
    ([mov .r9 .r5, mov .r10 .r7, mov .r11 .r4] : List Instr) := rfl

theorem start_ok (hp : Thash4Pre shakeFam n σ) {k : Nat} (hk : k ≤ 4) {s : State} (hb : Base n σ k s) :
    WP isa (.block start) s (LInv n σ k 0) := by
  rw [start_eq]
  refine wp_mov (op2_imm (by decide)) fun s₁ u₁ => ?_
  refine WP.block_append (WP.mono (zeros_ok hp 50 (Nat.le_refl _) s₁ (by rw [u₁.other _ (by decide), hb.r4])
    u₁.gpr (by rw [u₁.wr, hb.wr])) fun t ⟨gt, rt, wt, pt, bt, ft⟩ => ?_)
  refine wp_mov (op2_reg _ _) fun t₁ v₁ => wp_mov (op2_reg _ _) fun t₂ v₂ => wp_mov (op2_reg _ _) fun t₃ v₃ =>
    WP.block_nil ?_
  have g : ∀ r, r ≠ .r9 → r ≠ .r10 → r ≠ .r11 → r ≠ .r12 → t₃.gpr r = s.gpr r := fun r h9 h10 h11 h12 => by
    rw [v₃.other r h11, v₂.other r h10, v₁.other r h9, gt, u₁.other r h12]
  have hm : t₃.mem = t.mem := by rw [v₃.mem, v₂.mem, v₁.mem]
  refine ⟨hb.keep hp hk (by rw [v₃.rd, v₂.rd, v₁.rd, rt, u₁.rd]) (by rw [v₃.wr, v₂.wr, v₁.wr, wt, u₁.wr])
    (by rw [v₃.sp, v₂.sp, v₁.sp, pt, u₁.sp])
    (fun r hr => g r (by rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide)
      (by rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide) (by rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide)
      (by rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide)) (by rw [hm, ← u₁.mem]; exact ft), ?_, ?_, ?_, ?_⟩
  · rw [v₃.other _ (by decide), v₂.other _ (by decide), v₁.gpr, gt, u₁.other _ (by decide), hb.r5]; simp
  · rw [v₃.other _ (by decide), v₂.gpr, v₁.other _ (by decide), gt, u₁.other _ (by decide), hb.r7]; simp
  · rw [v₃.gpr, v₂.other _ (by decide), v₁.other _ (by decide), gt, u₁.other _ (by decide), hb.r4]; simp
  · rw [hm, Nat.mul_zero, List.take_zero, rep_nil]
    exact ext_bytes fun q hq => by rw [byteOf_stateAt _ _ hq, bt q (by omega_using [hq]), zero_byte]

/-! ## The padding -/

/-- A byte of the state at `p` XORed with `b`. -/
theorem stateAt_byte (m : Mem) (p : Addr) {j : Nat} (hj : j < 200) (b : Byte) :
    stateAt (m.writeW (p + BitVec.ofNat 64 j) (m (p + BitVec.ofNat 64 j) ^^^ b)) p = xorByte (stateAt m p) j b :=
  stateAt_xorByte hj (by rw [Proof.Sha3.writeW8_apply, ite_eq_left rfl])
    fun i hi hne => by
      rw [Proof.Sha3.writeW8_apply, ite_eq_right (Offset.add_ofNat_ne _ (by omega_using [hi]) (by omega_using [hj]) hne)]

theorem pad_byte (x : Byte) (c : BitVec 32) : ((x.setWidth 32 ^^^ c).setWidth 8) = x ^^^ c.setWidth 8 :=
  Proof.Sha3.Arm.xor_setWidth32' x c

/-- The padded state, whose permutation's first bytes are the output. -/
abbrev padded (M : List Byte) : Spec.Sha3.State := xorByte (xorByte (Rep 136 M) (M.length % 136) 0x1f) 135 0x80

theorem pad_ok (hp : Thash4Pre shakeFam n σ) {k : Nat} (hk : k < 4) {s : State} (hI : LInv n σ k (nw σ) s) :
    WP isa (.block pad) s fun t => Base n σ k t ∧ stateAt t.mem (W σ) = padded (msg σ k) := by
  have hmod := hp.len_mod
  have hj : nw σ % 17 < 17 := Nat.mod_lt _ (by decide)
  have hwr := hI.base.wr
  unfold pad
  refine wp_ldrb (a := W σ + BitVec.ofNat 64 (8 * (nw σ % 17))) (by decide)
    (by rw [hI.r11, BitVec.add_zero]; exact addr_work hp (by omega_using [hj]))
    (rw_of (in_work hp hwr (by omega_using [hj]))) fun s₁ u₁ => ?_
  refine wp_eor (op2_imm (by decide)) fun s₂ u₂ => ?_
  refine wp_strb (a := W σ + BitVec.ofNat 64 (8 * (nw σ % 17))) (by decide)
    (by rw [u₂.other _ (by decide), u₁.other _ (by decide), hI.r11, BitVec.add_zero]
        exact addr_work hp (by omega_using [hj]))
    (in_work hp (by rw [u₂.wr, u₁.wr, hwr]) (by omega_using [hj])) fun s₃ m₃ => ?_
  refine wp_ldrb (a := W σ + BitVec.ofNat 64 135) (by decide)
    (by rw [m₃.gpr, u₂.other _ (by decide), u₁.other _ (by decide), hI.base.r4]; exact addr_work hp (by decide))
    (rw_of (in_work hp (by rw [m₃.wr, u₂.wr, u₁.wr, hwr]) (by decide))) fun s₄ u₄ => ?_
  refine wp_eor (op2_imm (by decide)) fun s₅ u₅ => ?_
  refine wp_strb (a := W σ + BitVec.ofNat 64 135) (by decide)
    (by rw [u₅.other _ (by decide), u₄.other _ (by decide), m₃.gpr, u₂.other _ (by decide),
          u₁.other _ (by decide), hI.base.r4]; exact addr_work hp (by decide))
    (in_work hp (by rw [u₅.wr, u₄.wr, m₃.wr, u₂.wr, u₁.wr, hwr]) (by decide)) fun s₆ m₆ => WP.block_nil ?_
  have hm₃ : s₃.mem = s.mem.writeW (W σ + BitVec.ofNat 64 (8 * (nw σ % 17)))
      (s.mem (W σ + BitVec.ofNat 64 (8 * (nw σ % 17))) ^^^ 0x1f) := by
    rw [m₃.mem, u₂.gpr, u₁.gpr, pad_byte, u₂.mem, u₁.mem]; rfl
  have hm₆ : s₆.mem = s₃.mem.writeW (W σ + BitVec.ofNat 64 135) (s₃.mem (W σ + BitVec.ofNat 64 135) ^^^ 0x80) := by
    rw [m₆.mem, u₅.gpr, u₄.gpr, pad_byte, u₅.mem, u₄.mem]; rfl
  have hlen : (msg σ k).length % 136 = 8 * (nw σ % 17) := by
    rw [length_msg]; simp only [nw]; omega_using [hmod]
  refine ⟨hI.base.keep hp (by omega_using [hk]) (by rw [m₆.rd, u₅.rd, u₄.rd, m₃.rd, u₂.rd, u₁.rd])
    (by rw [m₆.wr, u₅.wr, u₄.wr, m₃.wr, u₂.wr, u₁.wr]) (by rw [m₆.sp, u₅.sp, u₄.sp, m₃.sp, u₂.sp, u₁.sp])
    (fun r hr => ?_) ?_, ?_⟩
  · have h0 : r ≠ .r0 := by rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide
    rw [m₆.gpr, u₅.other r h0, u₄.other r h0, m₃.gpr, u₂.other r h0, u₁.other r h0]
  · rw [hm₆, hm₃]
    exact ((Frame.refl _ _).writeW (List.mem_singleton_self _) _
      (Offset.contains_base _ (by omega_using [hj]) (by omega_using [hj]))).writeW (List.mem_singleton_self _) _
      (Offset.contains_base _ (by decide) (by decide))
  · rw [hm₆, stateAt_byte _ _ (by decide), hm₃, stateAt_byte _ _ (by omega_using [hj]), hI.st, ← hlen,
      show 8 * nw σ = (msg σ k).length by rw [length_msg]; simp only [nw]; omega_using [hmod], List.take_length]

/-! ## The output -/

theorem copies_ok (hp : Thash4Pre shakeFam n σ) (hn4 : n % 4 = 0) (hn : n ≤ 136) {k : Nat} (hk : k < 4) :
    ∀ j ≤ n / 4, ∀ t : State, t.gpr .r4 = σ.gpr .r4 → t.gpr .r5 = lane32 σ k → t.wr = σ.wr →
    WP isa (.block ((List.range j).flatMap fun i => [Instr.ldr .r12 .r4 (0 + 4 * i), .str .r12 .r5 (n + 32 + 4 * i)]))
      t (fun t' => (∀ r, r ≠ .r12 → t'.gpr r = t.gpr r) ∧ t'.rd = t.rd ∧ t'.wr = t.wr ∧ t'.sp = t.sp ∧
        (∀ q < 4 * j, t'.mem (outAt σ n k + BitVec.ofNat 64 q) = t.mem (W σ + BitVec.ofNat 64 q)) ∧
        Frame [⟨outAt σ n k, n⟩] t.mem t'.mem) := by
  have hf := hp.out_fit
  intro j
  induction j with
  | zero => intro _ t _ _ _; exact WP.block_nil ⟨fun _ _ => rfl, rfl, rfl, rfl, fun q hq => absurd hq (by omega_using [hq]),
      Frame.refl _ _⟩
  | succ j ih =>
    intro hj t h4 h5 hw
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    refine WP.block_append (WP.mono (ih (by omega_using [hj]) t h4 h5 hw) fun t₁ ⟨g₁, r₁, w₁, p₁, b₁, f₁⟩ => ?_)
    have hj4 : 4 * j + 4 ≤ n := by omega_using [hj, hn4]
    refine wp_ldr (a := W σ + BitVec.ofNat 64 (4 * j)) (by omega_using [hj, hn])
      (by rw [g₁ _ (by decide), h4, Nat.zero_add]; exact addr_work hp (by omega_using [hj4, hn]))
      (rw_of (in_work hp (by rw [w₁, hw]) (by omega_using [hj4, hn]))) fun t₂ u₂ => ?_
    refine wp_str (a := outAt σ n k + BitVec.ofNat 64 (4 * j)) (by omega_using [hj4, hn])
      (by rw [u₂.other _ (by decide), g₁ _ (by decide), h5, addr_lane hp hk (by omega_using [hj4, hf]), outAt,
          Offset.add_add])
      (by rw [u₂.wr, w₁, outAt, Offset.add_add]; exact in_lane hp hw hk (by omega_using [hj4, hf]))
      fun t₃ m₃ => WP.block_nil ?_
    have hm : t₃.mem = t₁.mem.writeW (outAt σ n k + BitVec.ofNat 64 (4 * j)) (t₁.mem.readW (W σ + BitVec.ofNat 64 (4 * j)) 32) := by
      rw [m₃.mem, u₂.gpr, u₂.mem]
    have hdis := out_work hp (n := n) (σ := σ) hk (d := 0) (w := 136) (by omega_using [])
    rw [BitVec.add_zero] at hdis
    refine ⟨fun r hr => by rw [m₃.gpr, u₂.other r hr, g₁ r hr], by rw [m₃.rd, u₂.rd, r₁], by rw [m₃.wr, u₂.wr, w₁],
      by rw [m₃.sp, u₂.sp, p₁], fun q hq => ?_, ?_⟩
    · rw [hm, writeW32_off _ _ _ (by omega_using [hj4, hn]) (by omega_using [hq, hj4, hn])]
      by_cases c : 4 * j ≤ q ∧ q < 4 * j + 4
      · rw [ite_eq_left c, readW_ext _ _ (by omega_using [c]), Offset.add_add,
          show 4 * j + (q - 4 * j) = q by omega_using [c]]
        exact f₁.bytes (R := ⟨W σ, 136⟩) (fun r hr => by rw [List.mem_singleton] at hr; subst hr; exact hdis.symm)
          (by show 136 ≤ 2 ^ 64; decide) (by show q < 136; omega_using [hq, hj4, hn])
      · rw [ite_eq_right c]; exact b₁ q (by omega_using [hq, c])
    · rw [hm]
      exact f₁.writeW (List.mem_singleton_self _) _ (Offset.contains_base _ (by omega_using [hj4]) (by omega_using [hj4, hn]))

theorem bytesAt_getElem {m : Mem} {p : Addr} {c i : Nat} (h : i < (bytesAt m p c).length) :
    (bytesAt m p c)[i] = m (p + BitVec.ofNat 64 i) := by
  simp [bytesAt]

theorem next_eq (n : Nat) : next n = (List.range (n / 4)).flatMap (fun i => [Instr.ldr .r12 .r4 (0 + 4 * i),
    .str .r12 .r5 (n + 32 + 4 * i)]) ++ ([.dp .add .r5 .r5 (.reg .r6), .subs .r8 .r8 (.imm 1)] : List Instr) := rfl

theorem lane32_succ (k : Nat) : lane32 σ k + σ.gpr .r1 = lane32 σ (k + 1) := by
  rw [show σ.gpr .r1 = BitVec.ofNat 32 (σ.gpr .r1).toNat by simp, Offset.add_add]
  show _ = σ.gpr .r0 + BitVec.ofNat 32 ((k + 1) * (σ.gpr .r1).toNat)
  rw [Nat.succ_mul]

theorem next_ok (hp : Thash4Pre shakeFam n σ) (hn4 : n % 4 = 0) (hn : n ≤ 136) {k : Nat} (hk : k < (σ.gpr .r3).toNat)
    {s : State} (hb : Base n σ k s) (hst : stateAt s.mem (W σ) = finalState (msg σ k)) :
    WP isa (.block (next n)) s fun t => Base n σ (k + 1) t ∧ t.z = decide (k + 1 = (σ.gpr .r3).toNat) := by
  have hc := hp.count_le
  have hk4 : k < 4 := by omega_using [hk, hc]
  have hf := hp.out_fit
  rw [next_eq]
  refine WP.block_append (WP.mono (copies_ok hp hn4 hn hk4 (n / 4) (Nat.le_refl _) s hb.r4 hb.r5 hb.wr)
    fun t₁ ⟨g₁, r₁, w₁, p₁, b₁, f₁⟩ => ?_)
  refine wp_add (op2_reg _ _) fun t₂ u₂ => wp_subs (op2_imm (by decide)) fun t₃ u₃ hz => WP.block_nil ?_
  have hb4 : 4 * (n / 4) = n := by omega_using [hn4]
  have hfo : Frame (chg σ n (k + 1)) σ.mem t₃.mem := by
    rw [u₃.mem, u₂.mem]
    refine (hb.frame.mono fun r hr => ?_).trans (f₁.mono fun r hr => ?_)
    · simp only [chg, List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at hr ⊢
      rcases hr with ⟨j, hj, rfl⟩ | rfl
      · exact .inl ⟨j, by omega_using [hj], rfl⟩
      · exact .inr rfl
    · rw [List.mem_singleton] at hr; subst hr
      simp only [chg, List.mem_append, List.mem_map, List.mem_range, List.mem_singleton]
      exact .inl ⟨k, by omega_using [], rfl⟩
  have hm : t₃.mem = t₁.mem := by rw [u₃.mem, u₂.mem]
  refine ⟨⟨by rw [u₃.rd, u₂.rd, r₁, hb.rd], by rw [u₃.wr, u₂.wr, w₁, hb.wr], by rw [u₃.sp, u₂.sp, p₁, hb.sp],
    by rw [u₃.other _ (by decide), u₂.other _ (by decide), g₁ _ (by decide), hb.r4], ?_,
    by rw [u₃.other _ (by decide), u₂.other _ (by decide), g₁ _ (by decide), hb.r6],
    by rw [u₃.other _ (by decide), u₂.other _ (by decide), g₁ _ (by decide), hb.r7], ?_, hfo, ?_, fun j hj => ?_⟩, ?_⟩
  · rw [u₃.other _ (by decide), u₂.gpr, g₁ _ (by decide), g₁ _ (by decide), hb.r5, hb.r6, lane32_succ]
  · rw [u₃.gpr, u₂.other _ (by decide), g₁ _ (by decide), hb.r8, show (1 : BitVec 32) = BitVec.ofNat 32 1 from rfl,
      VG.Proof.MdStream.Arm.sub_ofNat (by omega_using [hk]), Nat.sub_sub]
  · rw [hm]
    refine Spill.Saved.frame hb.saved slots_ok f₁ fun r hr => ?_
    rw [List.mem_singleton] at hr; subst hr
    exact (out_work hp hk4 (d := 712) (w := 32) (by decide)).symm
  · rw [hm]
    by_cases e : j = k
    · subst e
      refine (Proof.SlhDsa.shake256_ext (L := bytesAt t₁.mem (outAt σ n j) n) hn
        (Proof.Sha3.bytesAt_length _ _ _) fun i hi => ?_)
      rw [bytesAt_getElem, b₁ i (by omega_using [hi, hb4]), ← byteOf_stateAt s.mem (W σ) (j := i) (by omega_using [hi, hn]), hst]
    · rw [← hb.outs j (by omega_using [hj, e])]
      refine bytesAt_congr fun i hi => f₁.bytes (R := ⟨outAt σ n j, n⟩) (fun r hr => ?_)
        (by have := (σ.gpr .r1).isLt; show n ≤ 2 ^ 64; omega_using [this, hf]) hi
      rw [List.mem_singleton] at hr; subst hr
      have hj' : j < k := by omega_using [hj, e]
      have h2 := kstr_le σ hk4
      have := Nat.mul_le_mul_right ((σ.gpr .r1).toNat) (show j + 1 ≤ k by omega_using [hj'])
      rw [Nat.succ_mul] at this
      simp only [outAt]
      rw [laneAt_off, laneAt_off]
      have h1 := lfit hp
      exact Offset.disjoint _ (.inl (by omega_using [this, hf])) (by omega_using [this, hf, h1, h2])
        (by omega_using [hf, h1, h2])
  · rw [hz, u₂.other _ (by decide), g₁ _ (by decide), hb.r8, show (1 : BitVec 32) = BitVec.ofNat 32 1 from rfl,
      VG.Proof.MdStream.Arm.sub_beq (by have := (σ.gpr .r3).isLt; omega_using [this]) (by decide)]
    exact decide_eq_decide.mpr (by omega_using [hk])

/-! ## The lanes -/

theorem lane_ok (hp : Thash4Pre shakeFam n σ) (hn4 : n % 4 = 0) (hn : n ≤ 136) {k : Nat}
    (hk : k < (σ.gpr .r3).toNat) {s : State} (hb : Base n σ k s) :
    WP isa (lane n) s fun t => Base n σ (k + 1) t ∧ t.z = decide (k + 1 = (σ.gpr .r3).toNat) := by
  have hc := hp.count_le
  have hk4 : k < 4 := by omega_using [hk, hc]
  unfold lane
  refine WP.seq (WP.mono (start_ok hp (Nat.le_of_lt hk4) hb) fun t₀ h₀ => ?_)
  refine WP.seq (WP.mono (absorb_ok hp hk4 h₀) fun t₁ h₁ => ?_)
  refine WP.seq (WP.mono (pad_ok hp hk4 h₁) fun t₂ ⟨b₂, st₂⟩ => ?_)
  refine WP.seq (WP.mono (perm_ok hp (Nat.le_of_lt hk4) b₂) fun t₃ ⟨b₃, _, st₃⟩ => ?_)
  exact next_ok hp hn4 hn hk b₃ (by rw [st₃, st₂]; rfl)

theorem loop_ok (hp : Thash4Pre shakeFam n σ) (hn4 : n % 4 = 0) (hn : n ≤ 136) {s : State} (hb : Base n σ 0 s) :
    WP isa (.loop (lane n) .ne) s (Base n σ (σ.gpr .r3).toNat) := by
  have h0 := hp.count_pos
  refine WP.loop (M := isa) (Q := Base n σ (σ.gpr .r3).toNat)
    (fun (m : Nat) (t : State) => ∃ k, m = (σ.gpr .r3).toNat - k ∧ k + 1 ≤ (σ.gpr .r3).toNat ∧ Base n σ k t) ?_
    _ s ⟨0, rfl, h0, hb⟩
  rintro m t ⟨k, rfl, hk, hbk⟩
  refine WP.mono (lane_ok hp hn4 hn hk hbk) fun t' ⟨h1, hz⟩ => ?_
  have ev : isa.eval .ne t' = some (!t'.z) := rfl
  by_cases e : k + 1 = (σ.gpr .r3).toNat
  · exact Or.inl ⟨by rw [ev, hz, decide_eq_true e]; rfl, e ▸ h1⟩
  · exact Or.inr ⟨by rw [ev, hz, decide_eq_false e]; rfl, _, by omega_using [hk, e], k + 1, rfl,
      by omega_using [hk, e], h1⟩

/-! ## The function -/

theorem restore_eq : restore = slots.map (fun p => Instr.ldr p.1 .r4 p.2) := rfl

theorem restored : ∀ r ∈ preserved, r ≠ .r4 → r ∈ slots.map Prod.fst := by decide

/-- `thash4` for outputs of `n` bytes meets its contract, and keeps the
callee-saved registers and `sp`. -/
theorem correct (hp : Thash4Pre shakeFam n σ) (hn4 : n % 4 = 0) (hn : n ≤ 136) :
    WP isa (thash4 n) σ fun s' => abiPreserved σ s' ∧ (thash4Contract shakeFam n).post σ s' := by
  have hW := wfit hp
  have hc := hp.count_le
  unfold thash4
  refine WP.seq (WP.mono (pro_ok hp) fun s₀ h₀ => ?_)
  refine WP.seq (WP.mono (loop_ok hp hn4 hn h₀) fun s₁ h₁ => ?_)
  rw [restore_eq]
  refine (Spill.restore_block_ok (g := σ.gpr) slots_ok (by decide) (by rw [h₁.r4]; omega_using [hW])
    (fun d _ hd => by rw [h₁.r4]; exact rw_of (in_work hp h₁.wr (by omega_using [hd])))
    (by rw [h₁.r4]; exact h₁.saved)).mono fun s' ⟨hg, ho, hm, _, _, hsp⟩ => ?_
  refine ⟨⟨fun r hr => ?_, by rw [hsp, h₁.sp]⟩, fun k hk => ?_, ?_⟩
  · by_cases h4 : r = .r4
    · subst h4; rw [ho _ (by decide), h₁.r4]
    · exact Spill.restored_reg hg (restored r hr h4)
  · rw [hm]; exact h₁.outs k hk
  · rw [hm]
    refine h₁.frame.mono fun r hr => ?_
    simp only [chg, thash4Changes, List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at hr ⊢
    rcases hr with ⟨j, hj, rfl⟩ | rfl
    · exact .inl ⟨j, by omega_using [hj, hc], rfl⟩
    · exact .inr rfl

end VG.Proof.SlhDsa.Arm.Thash4
