module

public import VerifiedGarbage.Proof.SlhDsa.Arm.Thash4Lane
import VerifiedGarbage.Proof.Sha3.Arm.Permute
public import VerifiedGarbage.Proof.Sha3.Arm.Out
import VerifiedGarbage.Proof.Sha3.Arm.OutCheck
public import VerifiedGarbage.Proof.SlhDsa.Arm.Thash4Absorb
import VerifiedGarbage.Proof.Sha3.Arm.Round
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
prologue saves the caller's registers and stores the round constants in the
permutation's scratch space (`pro_ok`); a lane of `F`'s or `H`'s length
(`lane_ok`, `cmp_len_ok`) absorbs its message straight into the interleaved
state (`short_ok`: `absorbIn_ok`, `Thash4Absorb`, whose lanes are those of
the padded state, `padded_lane`), permutes it with
`vg_keccak_f1600_rounds_out{n/8}` (`Proof/Sha3/Arm/Out.lean`) and copies
the output (`next_ok`); any other lane (`general_ok`) zeroes the
state (`start_ok`), absorbs the message (`absorb_ok`, `Thash4Lane`), pads it
(`pad_ok`), permutes the state (`final_ok`: for a message shorter than a
block, whose padded state is zero past the rate, `padded_cap`, the
single-block permutation, which brings back only the first `n / 8` lanes,
`Proof/Sha3/Arm/Out.lean`) and copies its first `n` bytes to the output
(`next_ok`), which are `SHAKE256` of the message (`Proof/SlhDsa/Shake.lean`);
the epilogue restores the registers. The round constants stay in the
scratch space for every lane of a message shorter than a block
(`Base.rc`): only the full permutation, for longer messages, changes them.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.Arm.Thash4

open VG VG.Arm
open VG.Impl.SlhDsa.Arm (mov zeroWords copyWords)
open VG.Impl.SlhDsa.Arm.Thash4 (pro restore start pad next lane thash4 final lenTest permRate perm short general
  lenF lenH absorbIn permOut padLane)
open VG.Spec.Sha3 (bytesAt keccakF stateAt)
open VG.Proof.Sha3 (byteOf xorByte Rep rep_nil ext_bytes byteOf_stateAt stateAt_xorByte)
open VG.Proof.MdStream.Arm (Upd Mupd Fupd op2_imm op2_reg wp_mov wp_add wp_sub wp_subs wp_ldr wp_str wp_ldrb
  wp_strb)
open VG.Proof.Sha512.Arm (wp_eor)
open VG.Proof.SlhDsa (finalState)
open VG.Arm.Straight (wordAddr)

variable {n : Nat} {σ : State}

/-! ## The prologue -/

theorem pro_eq : pro = slots.map (fun p => Instr.str p.1 .r4 p.2) ++
    (([mov .r5 .r0, mov .r6 .r1, mov .r7 .r2, mov .r8 .r3, .dp .add .r1 .r4 (.imm (BitVec.ofNat 32 200))] :
      List Instr) ++ Impl.Sha3.Arm.rcStores) := rfl

theorem pro_ok (hp : Thash4Pre shakeFam n σ) : WP isa (.block pro) σ (Base n σ 0) := by
  have hW := wfit hp
  rw [pro_eq]
  refine Spill.save_slots_ok slots_ok (by omega_using [hW])
    (fun d _ hd => in_work hp rfl (by omega_using [hd])) ?_
  refine WP.block_append ?_
  refine wp_mov (op2_reg _ _) fun s₁ u₁ => wp_mov (op2_reg _ _) fun s₂ u₂ => wp_mov (op2_reg _ _) fun s₃ u₃ =>
    wp_mov (op2_reg _ _) fun s₄ u₄ => wp_add (op2_imm (by decide)) fun s₅ u₅ => WP.block_nil ?_
  have e1 : s₅.gpr .r1 = σ.gpr .r4 + BitVec.ofNat 32 200 := by
    rw [u₅.gpr, u₄.other _ (by decide), u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide)]
  have e0 : s₅.gpr .r0 = σ.gpr .r0 + BitVec.ofNat 32 0 := by
    rw [BitVec.add_zero, u₅.other _ (by decide), u₄.other _ (by decide), u₃.other _ (by decide),
      u₂.other _ (by decide), u₁.other _ (by decide)]
  have hwr₅ : s₅.wr = σ.wr := by rw [u₅.wr, u₄.wr, u₃.wr, u₂.wr, u₁.wr]
  have hok : Straight.Ok Proof.Sha3.Arm.cfgRC s₅ :=
    Proof.Sha3.Arm.ok_offs (c := Proof.Sha3.Arm.cfgRC) (lb := 1024) (le := 4 * (σ.gpr .r1).toNat) e1 e0
      (by rw [hwr₅, hp.wr]; simp [workLen]) (by rw [hwr₅, hp.wr]; simp) hW (lfit hp)
      (by show 200 + 4 * 98 ≤ 1024; decide) (by show 0 + 4 * 0 ≤ _; omega_using []) hp.lanes_work.symm
  obtain ⟨s₆, hs₆, hrc, rd₆, wr₆, sp₆, g₆, f₆⟩ := Proof.Sha3.Arm.rcStores_ok hok
  refine WP.of_runBlock ⟨s₆, hs₆, ?_⟩
  rw [e1, addr_work hp (by decide)] at f₆
  rw [e1] at hrc
  have g : ∀ r, r ≠ .r1 → r ≠ .r12 → s₆.gpr r = s₄.gpr r := fun r h1 h12 => by rw [g₆ r h12, u₅.other r h1]
  have f₀ : Frame (chg σ n 0) σ.mem s₅.mem := by
    rw [u₅.mem, u₄.mem, u₃.mem, u₂.mem, u₁.mem]
    refine (Spill.saveMem_frame_slots slots_ok _ _ _).sub fun r hr => ?_
    rw [List.mem_singleton] at hr; subst hr
    exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), Offset.sub_base _ (by simp only [workUsed]; omega_using [])⟩
  refine ⟨by rw [rd₆, u₅.rd, u₄.rd, u₃.rd, u₂.rd, u₁.rd], by rw [wr₆, hwr₅],
    by rw [sp₆, u₅.sp, u₄.sp, u₃.sp, u₂.sp, u₁.sp], ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun j hj => absurd hj (Nat.not_lt_zero _), fun _ => hrc⟩
  · rw [g _ (by decide) (by decide), u₄.other _ (by decide), u₃.other _ (by decide), u₂.other _ (by decide),
      u₁.other _ (by decide)]
  · rw [g _ (by decide) (by decide), u₄.other _ (by decide), u₃.other _ (by decide), u₂.other _ (by decide), u₁.gpr]
    simp
  · rw [g _ (by decide) (by decide), u₄.other _ (by decide), u₃.other _ (by decide), u₂.gpr, u₁.other _ (by decide)]
  · rw [g _ (by decide) (by decide), u₄.other _ (by decide), u₃.gpr, u₂.other _ (by decide), u₁.other _ (by decide)]
  · rw [g _ (by decide) (by decide), u₄.gpr, u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide)]
    simp
  · refine f₀.trans (f₆.sub fun r hr => ?_)
    rw [List.mem_singleton] at hr; subst hr
    exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), Offset.sub_base _ (by simp only [workUsed]; omega_using [])⟩
  · refine Spill.Saved.frame ?_ slots_ok f₆ fun r hr => ?_
    · rw [u₅.mem, u₄.mem, u₃.mem, u₂.mem, u₁.mem]
      exact Spill.saveMem_saved _ _ _ _ slots_ok
    · rw [List.mem_singleton] at hr; subst hr
      exact Offset.disjoint _ (.inr (by decide)) (by decide) (by decide)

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
      (∀ q < 4 * j, t'.mem (W σ + BitVec.ofNat 64 q) = 0) ∧ Frame [⟨W σ, 200⟩] t.mem t'.mem) := by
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
      (by rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide)) (by rw [hm, ← u₁.mem]; exact Frame.work712 ft)
    (fun _ h => by rw [hm]; exact rc_frame hp ft (by rw [u₁.mem]; exact h)), ?_, ?_, ?_, ?_⟩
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
  have f200 : Frame [⟨W σ, 200⟩] s.mem s₆.mem := by
    rw [hm₆, hm₃]
    exact ((Frame.refl _ _).writeW (List.mem_singleton_self _) _
      (Offset.contains_base _ (by omega_using [hj]) (by omega_using [hj]))).writeW (List.mem_singleton_self _) _
      (Offset.contains_base _ (by decide) (by decide))
  refine ⟨hI.base.keep hp (by omega_using [hk]) (by rw [m₆.rd, u₅.rd, u₄.rd, m₃.rd, u₂.rd, u₁.rd])
    (by rw [m₆.wr, u₅.wr, u₄.wr, m₃.wr, u₂.wr, u₁.wr]) (by rw [m₆.sp, u₅.sp, u₄.sp, m₃.sp, u₂.sp, u₁.sp])
    (fun r hr => ?_) (Frame.work712 f200) (fun _ => rc_frame hp f200), ?_⟩
  · have h0 : r ≠ .r0 := by rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide
    rw [m₆.gpr, u₅.other r h0, u₄.other r h0, m₃.gpr, u₂.other r h0, u₁.other r h0]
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

theorem next_ok (hp : Thash4Pre shakeFam n σ) (hn4 : n % 4 = 0) (hn8 : n % 8 = 0) (hn : n ≤ 136) {k : Nat}
    (hk : k < (σ.gpr .r3).toNat) {s : State} (hb : Base n σ k s)
    (hst : ∀ j < n / 8, (stateAt s.mem (W σ))[j]! = (finalState (msg σ k))[j]!) :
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
    by rw [u₃.other _ (by decide), u₂.other _ (by decide), g₁ _ (by decide), hb.r7], ?_, hfo, ?_, fun j hj => ?_,
    fun h => ?_⟩, ?_⟩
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
      rw [bytesAt_getElem, b₁ i (by omega_using [hi, hb4]), ← byteOf_stateAt s.mem (W σ) (j := i) (by omega_using [hi, hn])]
      unfold byteOf
      rw [hst (i / 8) (by omega_using [hi, hn8])]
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
  · rw [hm]
    refine (hb.rc h).keep fun d hd hd' => f₁.readW (r := ⟨W σ + BitVec.ofNat 64 (200 + d), 4⟩)
      (by rw [rcb_addr hp (by omega_using [hd'])]; exact Region.contains_self _ _) (fun r hr => ?_) (by decide)
    rw [List.mem_singleton] at hr; subst hr
    exact (out_work hp hk4 (d := 200 + d) (w := 4) (by omega_using [hd'])).symm
  · rw [hz, u₂.other _ (by decide), g₁ _ (by decide), hb.r8, show (1 : BitVec 32) = BitVec.ofNat 32 1 from rfl,
      VG.Proof.MdStream.Arm.sub_beq (by have := (σ.gpr .r3).isLt; omega_using [this]) (by decide)]
    exact decide_eq_decide.mpr (by omega_using [hk])

/-! ## The last permutation -/

/-- A lane of a state is zero if its bytes are. -/
theorem lane_zero {A : Spec.Sha3.State} {j : Nat} (hj : j < 25) (h : ∀ q < 8, byteOf A (8 * j + q) = 0) :
    A[j]! = 0 := by
  rw [getElem!_pos A j hj]
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  have := congrArg (fun x : Byte => x.getLsbD (b % 8)) (h (b / 8) (by omega_using [hb]))
  simp only [Proof.Sha3.byteOf_eq A hj (show b / 8 < 8 by omega_using [hb]), BitVec.getLsbD_extractLsb',
    show b % 8 < 8 by omega_using [], decide_true, Bool.true_and, show 8 * (b / 8) + b % 8 = b by omega_using []] at this
  rw [this]; simp

/-- The padded state of a message shorter than a block is zero past the rate. -/
theorem padded_byte {M : List Byte} (hM : M.length < 136) {q : Nat} (hq : 136 ≤ q) (hq' : q < 200) :
    byteOf (padded M) q = 0 := by
  have hm := Nat.mod_lt M.length (show 0 < 136 by decide)
  rw [Proof.Sha3.byteOf_xorByte _ _ _ hq', ite_eq_right (by omega_using [hq]), Proof.Sha3.byteOf_xorByte _ _ _ hq',
    ite_eq_right (by omega_using [hq, hm]), Rep, Proof.Sha3.byteOf_xorBytes _ _ hq', Nat.div_eq_of_lt hM,
    Nat.mul_zero, List.drop_zero, Spec.Sha3.absorb, Nat.div_eq_of_lt hM, List.range_zero, List.foldl_nil, zero_byte,
    List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega_using [hq, hM])]
  rfl

theorem padded_cap {M : List Byte} (hM : M.length < 136) : Proof.Sha3.Arm.Cap (padded M) :=
  fun j hj hj' => lane_zero hj' fun q hq => padded_byte hM (by omega_using [hj, hq]) (by omega_using [hj', hq])

/-- The last permutation: the full one for a message of a block or more,
the one of a single block otherwise; the first `n / 8` lanes are those of
`finalState`. -/
theorem final_ok (hp : Thash4Pre shakeFam n σ) (hn : n = 16 ∨ n = 24 ∨ n = 32) {k : Nat} (hk : k < 4) {s : State}
    (hb : Base n σ k s) (hst : stateAt s.mem (W σ) = padded (msg σ k)) :
    WP isa (final n) s fun t => Base n σ k t ∧
      ∀ j < n / 8, (stateAt t.mem (W σ))[j]! = (finalState (msg σ k))[j]! := by
  have hW := wfit hp
  have hk4 : k ≤ 4 := Nat.le_of_lt hk
  have ea := addr_work hp (d := 200) (by decide)
  unfold final lenTest
  refine WP.seq ?_
  refine Proof.Sha3.Arm.wp_geq (d := .r3) (n := .r7) (y := 136) (by decide) (by decide) hb.r7
    (fun _ _ => op2_imm (by decide)) fun s₁ h3 g₁ m₁ rd₁ wr₁ sp₁ => ?_
  refine VG.Proof.MdStream.Arm.wp_cmp (op2_imm (by decide)) fun s₂ u₂ hz => WP.block_nil ?_
  rw [h3, Proof.Sha3.Arm.geq_beq] at hz
  have b₂ : Base n σ k s₂ := hb.regs hp hk4 (by rw [u₂.rd, rd₁]) (by rw [u₂.wr, wr₁]) (by rw [u₂.sp, sp₁])
    (fun r hr => by
      have h : r ≠ .r3 ∧ r ≠ .r2 := by rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide
      rw [u₂.gpr, g₁ r h.1 h.2]) (by rw [u₂.mem, m₁])
  have st₂ : stateAt s₂.mem (W σ) = padded (msg σ k) := by rw [u₂.mem, m₁, hst]
  refine WP.ite (decide ((136 : BitVec 32).toNat ≤ (σ.gpr .r2).toNat))
    (by rw [show isa.eval .eq s₂ = some s₂.z from rfl, hz]) (fun hl => ?_) (fun hl => ?_)
  · have hl' : 136 ≤ (σ.gpr .r2).toNat := of_decide_eq_true hl
    exact WP.mono (perm_ok hp hk4 hl' b₂) fun t ⟨bt, _, stt⟩ => ⟨bt, fun j _ => by rw [stt, st₂]; rfl⟩
  · have hl' : (σ.gpr .r2).toNat < 136 := by
      have := of_decide_eq_false hl; simp only [Nat.not_le] at this; exact this
    have hlen : (msg σ k).length < 136 := by rw [length_msg]; exact hl'
    have hk8 : n / 8 = 2 ∨ n / 8 = 3 ∨ n / 8 = 4 := by rcases hn with rfl | rfl | rfl <;> decide
    unfold permRate
    refine WP.seq (wp_mov (op2_reg _ _) fun s₃ u₃ => wp_add (op2_imm (by decide)) fun s₄ u₄ => WP.block_nil ?_)
    have m₄ : s₄.mem = s₂.mem := by rw [u₄.mem, u₃.mem]
    refine Proof.Sha3.Arm.rateOutCall_ok hk8 (st := σ.gpr .r4) (scr := σ.gpr .r4 + BitVec.ofNat 32 200)
      (by rw [u₄.other _ (by decide), u₃.gpr, b₂.r4])
      (by rw [u₄.gpr, u₃.other _ (by decide), b₂.r4]; rfl) (by omega_using [hW])
      (by rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 200 < 2 ^ 32 by decide),
        Nat.mod_eq_of_lt (by omega_using [hW])]; omega_using [hW])
      (by show Region.Disjoint ⟨W σ, 200⟩ ⟨State.addr (σ.gpr .r4 + BitVec.ofNat 32 200), 512⟩
          rw [ea]; exact Offset.base_disjoint _ (Nat.le_refl _) (by decide))
      (Covers.of_sub fun r hr => ⟨⟨W σ, workLen⟩, by rw [u₄.wr, u₃.wr, b₂.wr, hp.wr]; simp, by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact ⟨0, by simp, by simp only [workLen]; omega_using []⟩
        · exact ⟨200, ea, by simp only [workLen]; omega_using []⟩⟩)
      (by show Proof.Sha3.Arm.Cap (stateAt s₄.mem (W σ)); rw [m₄, st₂]; exact padded_cap hlen)
      (by rw [m₄]; exact b₂.rc hl')
      fun t rd wr sp cs _ _ f hout hrc => ⟨?_, fun j hj => ?_⟩
    · refine b₂.keep hp hk4 (by rw [rd, u₄.rd, u₃.rd]) (by rw [wr, u₄.wr, u₃.wr]) (by rw [sp, u₄.sp, u₃.sp])
        (fun r hr => ?_) ?_ fun _ _ => hrc
      · have h : r ∈ preserved ∧ r ≠ .lr ∧ r ≠ .r0 ∧ r ≠ .r1 := by
          rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide
        rw [cs r h.1 h.2.1, u₄.other r h.2.2.2, u₃.other r h.2.2.1]
      · rw [m₄] at f
        refine f.sub fun r hr => ⟨_, List.mem_singleton_self _, ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact Region.sub_prefix (by decide)
        · show Region.Sub ⟨State.addr (σ.gpr .r4 + BitVec.ofNat 32 200), 512⟩ _
          rw [ea]; exact Offset.sub_base _ (by decide)
    · have := hout j hj
      rw [m₄, st₂] at this
      exact this

/-! ## A short message, absorbed straight into the interleaved state -/

/-- A lane of a state, from its bytes. -/
theorem lane_of_bytes {A : Spec.Sha3.State} {j : Nat} (hj : j < 25) {v : BitVec 64}
    (h : ∀ q < 8, byteOf A (8 * j + q) = v.extractLsb' (8 * q) 8) : A[j]! = v := by
  rw [getElem!_pos A j hj]
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  have := congrArg (fun x : Byte => x.getLsbD (b % 8)) (h (b / 8) (by omega_using [hb]))
  simp only [Proof.Sha3.byteOf_eq A hj (show b / 8 < 8 by omega_using [hb]), BitVec.getLsbD_extractLsb',
    show b % 8 < 8 by omega_using [], decide_true, Bool.true_and, show 8 * (b / 8) + b % 8 = b by omega_using []] at this
  exact this

/-- A byte of the absorbed state of a message shorter than a block. -/
theorem rep_byte {M : List Byte} (hM : M.length < 136) {i : Nat} (hi : i < 200) :
    byteOf (Rep 136 M) i = M.getD i 0 := by
  rw [Rep, Proof.Sha3.byteOf_xorBytes _ _ hi, Nat.div_eq_of_lt hM, Nat.mul_zero, List.drop_zero, Spec.Sha3.absorb,
    Nat.div_eq_of_lt hM, List.range_zero, List.foldl_nil, zero_byte]
  exact BitVec.zero_xor

/-- A byte of the padded state of a message shorter than a block. -/
theorem padded_byte' {M : List Byte} (hM : M.length < 136) {i : Nat} (hi : i < 200) :
    byteOf (padded M) i =
      M.getD i 0 ^^^ (if i = M.length then 0x1f else 0) ^^^ (if i = 135 then 0x80 else 0) := by
  rw [Proof.Sha3.byteOf_xorByte _ _ _ hi, Proof.Sha3.byteOf_xorByte _ _ _ hi, rep_byte hM hi, Nat.mod_eq_of_lt hM]
  by_cases h₁ : i = 135 <;> by_cases h₂ : i = M.length
  · simp only [ite_eq_left h₁, ite_eq_left h₂]
  · simp only [ite_eq_left h₁, ite_eq_right h₂, BitVec.ofNat_eq_ofNat, BitVec.xor_zero]
  · simp only [ite_eq_right h₁, ite_eq_left h₂, BitVec.ofNat_eq_ofNat, BitVec.xor_zero]
  · simp only [ite_eq_right h₁, ite_eq_right h₂, BitVec.ofNat_eq_ofNat, BitVec.xor_zero]

/-- The bytes of the padding's lanes. -/
theorem padLane_byte {m : Nat} (hm : MLanes m) : ∀ j < 25, ∀ q < 8, m ≤ j →
    (padLane m j).extractLsb' (8 * q) 8 =
      ((if 8 * j + q = 8 * m then 0x1f else 0) ^^^ (if 8 * j + q = 135 then 0x80 else 0) : Byte) := by
  rcases hm with rfl | rfl | rfl | rfl | rfl <;> decide

theorem msg_getD {k i : Nat} (hi : i < (σ.gpr .r2).toNat) :
    (msg σ k).getD i 0 = σ.mem (laneAt σ k + BitVec.ofNat 64 i) := by
  simp [msg, bytesAt, List.getD_eq_getElem?_getD, hi]

/-- The padded state of a message of `8 m` bytes: its lanes, and the
padding's. -/
theorem padded_lane (hp : Thash4Pre shakeFam n σ) {m k j : Nat} (hm : MLanes m)
    (hlen : (σ.gpr .r2).toNat = 8 * m) (hk : k < 4) {s : State} (hb : Base n σ k s) (hj : j < 25) :
    (padded (msg σ k))[j]! = if j < m then s.mem.readW (wordAddr (lane32 σ k) (2 * j + 1)) 32 ++
      s.mem.readW (wordAddr (lane32 σ k) (2 * j)) 32 else padLane m j := by
  have hm16 : m ≤ 16 := by rcases hm with rfl | rfl | rfl | rfl | rfl <;> decide
  have hl := hp.len_le
  have hM : (msg σ k).length < 136 := by rw [length_msg, hlen]; omega_using [hm16]
  have hML : (msg σ k).length = 8 * m := by rw [length_msg, hlen]
  by_cases hjm : j < m
  · rw [ite_eq_left hjm]
    have e0 : wordAddr (lane32 σ k) (2 * j) = laneAt σ k + BitVec.ofNat 64 (8 * j) := by
      rw [wordAddr, show 4 * (2 * j) = 8 * j by omega_using []]
      exact addr_lane hp hk (by omega_using [hjm, hlen, hl])
    have e1 : wordAddr (lane32 σ k) (2 * j + 1) = laneAt σ k + BitVec.ofNat 64 (8 * j) + 4 := by
      rw [wordAddr, show 4 * (2 * j + 1) = 8 * j + 4 by omega_using [],
        addr_lane hp hk (by omega_using [hjm, hlen, hl]), ← Offset.add_add]
      rfl
    rw [e0, e1, ← Proof.Sha512.Arm.readW64]
    refine lane_of_bytes hj fun q hq => ?_
    have hi : 8 * j + q < 8 * m := by omega_using [hjm, hq]
    rw [padded_byte' hM (by omega_using [hi, hm16]), hML, ite_eq_right (by omega_using [hi]),
      ite_eq_right (by omega_using [hi, hm16]), msg_getD (σ := σ) (k := k) (by omega_using [hi, hlen]),
      BitVec.ofNat_eq_ofNat, BitVec.xor_zero, BitVec.xor_zero, ← msg_mem hp hk hb (by omega_using [hi, hlen]),
      ← Proof.Sha3.byteOf_stateAt s.mem (laneAt σ k) (by omega_using [hi, hm16]),
      Proof.Sha3.byteOf_eq _ hj hq]
    simp only [Spec.Sha3.stateAt, Vector.getElem_ofFn]
  · rw [ite_eq_right hjm]
    refine lane_of_bytes hj fun q hq => ?_
    rw [padLane_byte hm j hj q hq (by omega_using [hjm]), padded_byte' hM (by omega_using [hj, hq]), hML,
      List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [hML]; omega_using [hjm]), Option.getD_none]
    simp only [BitVec.ofNat_eq_ofNat, BitVec.zero_xor]

/-- The round constants are kept where only `work[0, 400)` changes. -/
theorem rc_frame400 (hp : Thash4Pre shakeFam n σ) {m m' : Mem} (hf : Frame [⟨W σ, 400⟩] m m')
    (h : Proof.Sha3.Arm.RCs (rcb σ) m) : Proof.Sha3.Arm.RCs (rcb σ) m' := by
  refine h.keep fun d hd hd' => hf.readW (Region.contains_self _ _) (fun r hr => ?_) (by decide)
  rw [List.mem_singleton] at hr; subst hr
  rw [rcb_addr hp (by omega_using [hd'])]
  exact Offset.disjoint_base _ (by omega_using [hd]) (by omega_using [hd'])

/-- A lane whose message is `8 m` bytes long, absorbed straight into the
interleaved state and permuted by `vg_keccak_f1600_rounds_out{n/8}`. -/
theorem short_ok (hp : Thash4Pre shakeFam n σ) (hn : n = 16 ∨ n = 24 ∨ n = 32) {m k : Nat} (hm : MLanes m)
    (hlen : (σ.gpr .r2).toNat = 8 * m) (hk : k < (σ.gpr .r3).toNat) {s : State} (hb : Base n σ k s) :
    WP isa (short n m) s fun t => Base n σ (k + 1) t ∧ t.z = decide (k + 1 = (σ.gpr .r3).toNat) := by
  have hc := hp.count_le
  have hk4 : k < 4 := by omega_using [hk, hc]
  have hW := wfit hp
  have hl := hp.len_le
  have hm16 : m ≤ 16 := by rcases hm with rfl | rfl | rfl | rfl | rfl <;> decide
  have ea := addr_work hp (d := 200) (by decide)
  unfold short
  refine WP.seq ?_
  have hok : Straight.Ok (cfgA m) s :=
    Proof.Sha3.Arm.ok_offs (c := cfgA m) (lb := 1024) (le := 4 * (σ.gpr .r1).toNat) (ob := 0)
      (oe := k * (σ.gpr .r1).toNat) (by rw [BitVec.add_zero]; exact hb.r4) hb.r5
      (by rw [hb.wr, hp.wr]; simp [workLen]) (by rw [hb.wr, hp.wr]; simp) hW (lfit hp)
      (by show 0 + 4 * 100 ≤ 1024; decide)
      (by have := kstr_le σ hk4; show _ + 4 * (2 * m) ≤ _; omega_using [this, hlen, hl]) hp.lanes_work.symm
  obtain ⟨s₁, hs₁, hst₁, rd₁, wr₁, sp₁, g₁, f₁⟩ := absorbIn_ok hm hok
  refine WP.of_runBlock ⟨s₁, hs₁, ?_⟩
  rw [hb.r4] at f₁ hst₁
  rw [hb.r5] at hst₁
  have f₁' : Frame [⟨W σ, 712⟩] s.mem s₁.mem := f₁.sub fun r hr => ⟨_, List.mem_singleton_self _, by
    rw [List.mem_singleton] at hr; subst hr; exact Region.sub_prefix (by decide)⟩
  have b₁ : Base n σ k s₁ := hb.keep hp (Nat.le_of_lt hk4) rd₁ wr₁ sp₁
    (fun r hr => g₁ r (by rcases hr with h | h | h | h | h <;> simp [h])) f₁' fun _ h => rc_frame400 hp f₁ h
  have hK : Proof.Sha3.Arm.Stored s₁.mem (rcb σ) (padded (msg σ k)) := by
    intro j hj h hh
    rw [padded_lane hp hm hlen hk4 hb hj]
    have e : wordAddr (rcb σ) (2 * j + h) = wordAddr (σ.gpr .r4) (50 + (2 * j + h)) := by
      simp only [wordAddr, rcb]
      rw [Straight.add_ofNat_ofNat, show 200 + 4 * (2 * j + h) = 4 * (50 + (2 * j + h)) by omega_using []]
    rw [e, hst₁ j hj h hh]
  -- the permutation
  have hk8 : n / 8 = 2 ∨ n / 8 = 3 ∨ n / 8 = 4 := by rcases hn with rfl | rfl | rfl <;> decide
  refine WP.seq ?_
  unfold permOut
  refine WP.seq (wp_mov (op2_reg _ _) fun s₃ u₃ => wp_add (op2_imm (by decide)) fun s₄ u₄ => WP.block_nil ?_)
  have m₄ : s₄.mem = s₁.mem := by rw [u₄.mem, u₃.mem]
  refine Proof.Sha3.Arm.outCall_ok hk8 (st := σ.gpr .r4) (scr := σ.gpr .r4 + BitVec.ofNat 32 200)
    (by rw [u₄.other _ (by decide), u₃.gpr, b₁.r4])
    (by rw [u₄.gpr, u₃.other _ (by decide), b₁.r4]; rfl) (by omega_using [hW])
    (by rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 200 < 2 ^ 32 by decide),
      Nat.mod_eq_of_lt (by omega_using [hW])]; omega_using [hW])
    (by show Region.Disjoint ⟨W σ, 200⟩ ⟨State.addr (σ.gpr .r4 + BitVec.ofNat 32 200), 512⟩
        rw [ea]; exact Offset.base_disjoint _ (Nat.le_refl _) (by decide))
    (Covers.of_sub fun r hr => ⟨⟨W σ, workLen⟩, by rw [u₄.wr, u₃.wr, b₁.wr, hp.wr]; simp, by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact ⟨0, by simp, by simp only [workLen]; omega_using []⟩
      · exact ⟨200, ea, by simp only [workLen]; omega_using []⟩⟩)
    (K := padded (msg σ k)) (by rw [m₄]; exact hK)
    (by rw [m₄]; exact b₁.rc (by rw [hlen]; omega_using [hm16]))
    fun t rd wr sp cs _ _ f hout hrc => ?_
  have b₃ : Base n σ k t := by
    refine b₁.keep hp (Nat.le_of_lt hk4) (by rw [rd, u₄.rd, u₃.rd]) (by rw [wr, u₄.wr, u₃.wr]) (by rw [sp, u₄.sp, u₃.sp])
      (fun r hr => ?_) ?_ fun _ _ => hrc
    · have h : r ∈ preserved ∧ r ≠ .lr ∧ r ≠ .r0 ∧ r ≠ .r1 := by
        rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide
      rw [cs r h.1 h.2.1, u₄.other r h.2.2.2, u₃.other r h.2.2.1]
    · rw [m₄] at f
      refine f.sub fun r hr => ⟨_, List.mem_singleton_self _, ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact Region.sub_prefix (by decide)
      · show Region.Sub ⟨State.addr (σ.gpr .r4 + BitVec.ofNat 32 200), 512⟩ _
        rw [ea]; exact Offset.sub_base _ (by decide)
  exact next_ok hp (by rcases hn with rfl | rfl | rfl <;> decide) (by rcases hn with rfl | rfl | rfl <;> decide)
    (by rcases hn with rfl | rfl | rfl <;> decide) hk b₃ hout

/-! ## The lanes -/

/-- A lane of any length: the message absorbed into the plain state. -/
theorem general_ok (hp : Thash4Pre shakeFam n σ) (hn : n = 16 ∨ n = 24 ∨ n = 32) {k : Nat}
    (hk : k < (σ.gpr .r3).toNat) {s : State} (hb : Base n σ k s) :
    WP isa (general n) s fun t => Base n σ (k + 1) t ∧ t.z = decide (k + 1 = (σ.gpr .r3).toNat) := by
  have hc := hp.count_le
  have hk4 : k < 4 := by omega_using [hk, hc]
  unfold general
  refine WP.seq (WP.mono (start_ok hp (Nat.le_of_lt hk4) hb) fun t₀ h₀ => ?_)
  refine WP.seq (WP.mono (absorb_ok hp hk4 h₀) fun t₁ h₁ => ?_)
  refine WP.seq (WP.mono (pad_ok hp hk4 h₁) fun t₂ ⟨b₂, st₂⟩ => ?_)
  refine WP.seq (WP.mono (final_ok hp hn hk4 b₂ st₂) fun t₃ ⟨b₃, st₃⟩ => ?_)
  exact next_ok hp (by rcases hn with rfl | rfl | rfl <;> decide) (by rcases hn with rfl | rfl | rfl <;> decide)
    (by rcases hn with rfl | rfl | rfl <;> decide) hk b₃ st₃

/-- A test of `len`: Z set if it is `c`. -/
theorem cmp_len_ok (hp : Thash4Pre shakeFam n σ) {k c : Nat} (hk : k ≤ 4)
    (hc : c < 256 ∧ encodable (BitVec.ofNat 32 c) = true) {s : State}
    (hb : Base n σ k s) {Q : State → Prop}
    (hQ : ∀ t, Base n σ k t → t.z = decide ((σ.gpr .r2).toNat = c) → Q t) :
    WP isa (.block [.cmp .r7 (.imm (BitVec.ofNat 32 c))]) s Q := by
  refine VG.Proof.MdStream.Arm.wp_cmp (op2_imm hc.2) fun t u hz => WP.block_nil (hQ t ?_ ?_)
  · exact hb.regs hp hk u.rd u.wr u.sp (fun r _ => by rw [u.gpr]) u.mem
  · have e := VG.Proof.MdStream.Arm.sub_beq (a := (σ.gpr .r2).toNat) (b := c) (σ.gpr .r2).isLt
      (by omega_using [hc.1])
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at e
    rw [hz, hb.r7]; exact e

theorem lane_ok (hp : Thash4Pre shakeFam n σ) (hn : n = 16 ∨ n = 24 ∨ n = 32) {k : Nat}
    (hk : k < (σ.gpr .r3).toNat) {s : State} (hb : Base n σ k s) :
    WP isa (lane n) s fun t => Base n σ (k + 1) t ∧ t.z = decide (k + 1 = (σ.gpr .r3).toNat) := by
  have hc := hp.count_le
  have hk4 : k ≤ 4 := by omega_using [hk, hc]
  have hF : MLanes (lenF n / 8) ∧ 8 * (lenF n / 8) = lenF n ∧
      (lenF n < 256 ∧ encodable (BitVec.ofNat 32 (lenF n)) = true) := by
    rcases hn with rfl | rfl | rfl <;> decide
  have hH : MLanes (lenH n / 8) ∧ 8 * (lenH n / 8) = lenH n ∧
      (lenH n < 256 ∧ encodable (BitVec.ofNat 32 (lenH n)) = true) := by
    rcases hn with rfl | rfl | rfl <;> decide
  unfold lane
  refine WP.seq (cmp_len_ok hp hk4 hF.2.2 hb fun t₁ b₁ z₁ => ?_)
  refine WP.ite (decide ((σ.gpr .r2).toNat = lenF n)) (by rw [show isa.eval .eq t₁ = some t₁.z from rfl, z₁])
    (fun h => short_ok hp hn hF.1 (by rw [of_decide_eq_true h, hF.2.1]) hk b₁) (fun _ => ?_)
  refine WP.seq (cmp_len_ok hp hk4 hH.2.2 b₁ fun t₂ b₂ z₂ => ?_)
  refine WP.ite (decide ((σ.gpr .r2).toNat = lenH n)) (by rw [show isa.eval .eq t₂ = some t₂.z from rfl, z₂])
    (fun h => short_ok hp hn hH.1 (by rw [of_decide_eq_true h, hH.2.1]) hk b₂) (fun _ => general_ok hp hn hk b₂)

theorem loop_ok (hp : Thash4Pre shakeFam n σ) (hn : n = 16 ∨ n = 24 ∨ n = 32) {s : State} (hb : Base n σ 0 s) :
    WP isa (.loop (lane n) .ne) s (Base n σ (σ.gpr .r3).toNat) := by
  have h0 := hp.count_pos
  refine WP.loop (M := isa) (Q := Base n σ (σ.gpr .r3).toNat)
    (fun (m : Nat) (t : State) => ∃ k, m = (σ.gpr .r3).toNat - k ∧ k + 1 ≤ (σ.gpr .r3).toNat ∧ Base n σ k t) ?_
    _ s ⟨0, rfl, h0, hb⟩
  rintro m t ⟨k, rfl, hk, hbk⟩
  refine WP.mono (lane_ok hp hn hk hbk) fun t' ⟨h1, hz⟩ => ?_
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
theorem correct (hp : Thash4Pre shakeFam n σ) (hn : n = 16 ∨ n = 24 ∨ n = 32) :
    WP isa (thash4 n) σ fun s' => abiPreserved σ s' ∧ (thash4Contract shakeFam n).post σ s' := by
  have hW := wfit hp
  have hc := hp.count_le
  unfold thash4
  refine WP.seq (WP.mono (pro_ok hp) fun s₀ h₀ => ?_)
  refine WP.seq (WP.mono (loop_ok hp hn h₀) fun s₁ h₁ => ?_)
  rw [restore_eq]
  refine (Spill.restore_block_ok (g := σ.gpr) slots_ok (by decide) (by rw [h₁.r4]; omega_using [hW])
    (fun d _ hd => by rw [h₁.r4]; exact rw_of (in_work hp h₁.wr (by omega_using [hd])))
    (by rw [h₁.r4]; exact h₁.saved)).mono fun s' ⟨hg, ho, hm, _, _, hsp⟩ => ?_
  refine ⟨⟨fun r hr => ?_, by rw [hsp, h₁.sp]⟩, fun _ k hk => ?_, ?_⟩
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
