module

-- separate module: thash4's correctness, built beside the literal of its code (`Thash4Sha2Lit`) that its
-- constant-time checks evaluate

public import VerifiedGarbage.Proof.SlhDsa.Arm.Thash4Sha2Lane
public import VerifiedGarbage.Proof.SlhDsa.Arm.Thash4Sha2Build
import VerifiedGarbage.Proof.Framework.Arm.Exec
import VerifiedGarbage.Proof.Framework.Arm.RegUpd
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.SlhDsa.Lemmas

/-!
# SLH-DSA on ARMv7: SHA2's `thash4`, correctness

`Thash4Sha2.thash4` from a state satisfying `Thash4Pre sha2Fam 16` ends with
each of the first `count` outputs `sha2Th` of its message with the key lane
0's first 16 bytes, the calling convention's registers kept, and memory
changed only in the outputs and `work`'s first `workUsed` bytes (`correct`).
The proof follows the code: the prologue (`pro_ok`), the call of the
compression function on the key's block (`keyCall_ok`), the padding
(`start_ok`), each lane (`lane_ok`), and the epilogue (`restore_ok`). Each
piece goes from a predicate on its state to the next, which the
constant-time proof (`Thash4Sha2Impls`) relates in two runs.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.Arm.Thash4Sha2

open VG VG.Arm VG.Arm.Steps
open VG.Impl.SlhDsa.Arm.Thash4Sha2 (oBuf oKey oSt oMid oScr oSave saved compressAt padding restore thash4 lane)
open VG.Impl.SlhDsa.Arm (lea)
open VG.Proof.SlhDsa.Arm (sha2Fam Thash4Pre thash4Contract workLen workUsed key msg)
open VG.Proof.Sha256 (md)

variable {σ : State}

/-! ## The hash value after the key's block -/

/-- Before the key's call: its arguments. -/
def M2 (σ : State) (t : State) : Prop := ProPost σ t ∧ CallArgs σ oMid oKey 1 t

/-- After it: the hash value after the key's block at `work[MID]`. -/
structure M3 (σ : State) (t : State) : Prop where
  base : Base σ t
  r5 : t.gpr .r5 = σ.gpr .r0
  r9 : t.gpr .r9 = σ.gpr .r3
  mid : Cont t.mem (WA σ + BitVec.ofNat 64 oMid) (hvB (midHV σ)) 32
  frame : Frame [⟨WA σ, workUsed⟩] σ.mem t.mem

theorem lea_key : lea .r1 .r4 oKey = [.dp .add .r1 .r4 (.imm (BitVec.ofNat 32 oKey))] := by decide

theorem keySetup_ok {s : State} (h : ProPost σ s) :
    WP isa (.block (([.dp .add .r0 .r4 (.imm (BitVec.ofNat 32 oMid))] : List Instr) ++ lea .r1 .r4 oKey ++
      ([.mov .r2 (.imm 1), .dp .add .r3 .r4 (.imm (BitVec.ofNat 32 oScr))] : List Instr))) s (M2 σ) := by
  rw [lea_key]
  simp only [List.cons_append, List.nil_append]
  refine wp_addi (by decide) fun t₁ u₁ => wp_addi (by decide) fun t₂ u₂ => wp_movi (by decide) fun t₃ u₃ =>
    wp_addi (by decide) fun t₄ u₄ => WP.block_nil ?_
  have hb := h.base
  have b₄ := (((hb.upd u₁ (by decide)).upd u₂ (by decide)).upd u₃ (by decide)).upd u₄ (by decide)
  have hm : t₄.mem = s.mem := by rw [u₄.mem, u₃.mem, u₂.mem, u₁.mem]
  refine ⟨⟨b₄, ?_, ?_, by rw [hm]; exact h.key, by rw [hm]; exact h.h0, by rw [hm]; exact h.frame⟩, b₄, ?_, ?_, ?_, ?_⟩
  · rw [u₄.other _ (by decide), u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide), h.r5]
  · rw [u₄.other _ (by decide), u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide), h.r9]
  · rw [u₄.other _ (by decide), u₃.other _ (by decide), u₂.other _ (by decide), u₁.gpr, hb.r4]
  · rw [u₄.other _ (by decide), u₃.other _ (by decide), u₂.gpr, u₁.other _ (by decide), hb.r4]
  · rw [u₄.other _ (by decide), u₃.gpr]; rfl
  · rw [u₄.gpr, u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide), hb.r4]

theorem keyBlk_getD {j : Nat} (hj : j < 64) :
    (key σ 16 ++ Spec.SlhDsa.toByte 0 (64 - (key σ 16).length)).getD j 0 = keyB σ j := by
  have hk : (key σ 16).length = 16 := by simp [key, Spec.Sha3.bytesAt]
  simp only [keyB]
  by_cases c : j < 16
  · rw [ite_eq_left c, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]
    simp [key, Spec.Sha3.bytesAt, c, laneP]
  · rw [ite_eq_right c, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), ← List.getD_eq_getElem?_getD,
      Proof.SlhDsa.getD_toByte_zero]

theorem keyCall_ok (hp : Thash4Pre sha2Fam 16 σ) {s : State} (h : M2 σ s) :
    WP isa (.call "vg_sha256_compress" Impl.Sha256.Arm.compress) s (M3 σ) := by
  obtain ⟨hP, ha⟩ := h
  have hW := (dims hp).work_fit
  have o₁ : oMid = 736 := rfl
  have o₂ : oKey = 640 := rfl
  refine WP.mono (call_ok hp ha (by omega) (by omega) (by omega)) fun t ⟨b, g, e, f⟩ => ⟨b, ?_, ?_, ?_, ?_⟩
  · rw [g _ (by decide) (by decide), hP.r5]
  · rw [g _ (by decide) (by decide), hP.r9]
  · refine cont_of_stateAt ?_
    rw [e, stateAt_of_cont hP.h0]
    exact md.compressBlocks_eq fun j hj => by rw [hP.key j (by omega), keyBlk_getD (by omega)]
  · refine hP.frame.trans (f.sub fun r hr => ⟨⟨WA σ, workUsed⟩, List.mem_singleton_self _, ?_⟩)
    simp only [callWr, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact Offset.sub_base _ (by simp only [workUsed]; omega)
    · exact Offset.sub_base _ (by simp only [workUsed, oScr]; omega)

/-- The padding, after which the invariant holds before lane 0. -/
theorem padStart_ok (hp : Thash4Pre sha2Fam 16 σ) {s : State} (h : M3 σ s) : WP isa padding s (LInv σ 0) := by
  have hW := (dims hp).work_fit
  have o₂ : oMid = 736 := rfl
  have o₃ : oBuf = 0 := rfl
  refine WP.mono (padding_ok hp h.base) fun t ⟨b, r5, r9, pad, f⟩ => ⟨b, ?_, ?_, Nat.zero_le _, fun j hj => ?_, pad,
    fun k' _ hk' j hj => ?_, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  · rw [r5, h.r5, laneR_zero]
  · rw [r9, h.r9, Nat.sub_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · rw [f _ fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; rw [add_ofNat (WA σ) oMid j]
      exact nc_work_work hp (by omega) (by omega) (by omega)]
    exact h.mid j hj
  · have F : Frame [⟨WA σ, workUsed⟩] σ.mem t.mem :=
      h.frame.trans (f.sub fun r hr => ⟨⟨WA σ, workUsed⟩, List.mem_singleton_self _, by
        simp only [List.mem_singleton] at hr; subst hr; exact Offset.sub_base _ (by simp only [workUsed]; omega)⟩)
    exact lane_work hp F hk' hj

/-! ## `thash4` -/

theorem restore_eq : restore = [.ldr .r5 .r4 oSave, .ldr .r6 .r4 (oSave + 4 * 1), .ldr .r7 .r4 (oSave + 4 * 2),
    .ldr .r8 .r4 (oSave + 4 * 3), .ldr .r9 .r4 (oSave + 4 * 4), .ldr .lr .r4 (oSave + 4 * 5)] := rfl

/-- The epilogue: the saved registers. -/
theorem restore_ok (hp : Thash4Pre sha2Fam 16 σ) {s : State} (h : LInv σ (cnt σ) s) :
    WP isa (.block restore) s fun s' => abiPreserved σ s' ∧ (thash4Contract sha2Fam 16).post σ s' := by
  have hW := (dims hp).work_fit
  have o : oSave = 880 := rfl
  have hb := h.base
  have hin : ∀ i < 6, InRegions (s.rd ++ s.wr) (WA σ + BitVec.ofNat 64 (oSave + 4 * i)) 4 := fun i hi => by
    rw [hb.rd, hb.wr]; exact rw_work hp rfl (by omega)
  have ad : ∀ i < 6, State.addr (s.gpr .r4 + BitVec.ofNat 32 (oSave + 4 * i)) = WA σ + BitVec.ofNat 64 (oSave + 4 * i) :=
    fun i hi => by rw [hb.r4]; exact addrW hp (by omega)
  rw [restore_eq]
  refine wp_ldr (a := WA σ + BitVec.ofNat 64 (oSave + 4 * 0)) (ho := by decide) (ad 0 (by decide)) (hin 0 (by decide)) fun u₁ v₁ => ?_
  refine wp_ldr (a := WA σ + BitVec.ofNat 64 (oSave + 4 * 1)) (ho := by decide) (by rw [v₁.other _ (by decide)]; exact ad 1 (by decide))
    (by rw [v₁.rd, v₁.wr]; exact hin 1 (by decide)) fun u₂ v₂ => ?_
  refine wp_ldr (a := WA σ + BitVec.ofNat 64 (oSave + 4 * 2)) (ho := by decide) (by rw [v₂.other _ (by decide), v₁.other _ (by decide)]; exact ad 2 (by decide))
    (by rw [v₂.rd, v₂.wr, v₁.rd, v₁.wr]; exact hin 2 (by decide)) fun u₃ v₃ => ?_
  refine wp_ldr (a := WA σ + BitVec.ofNat 64 (oSave + 4 * 3)) (ho := by decide)
    (by rw [v₃.other _ (by decide), v₂.other _ (by decide), v₁.other _ (by decide)]; exact ad 3 (by decide))
    (by rw [v₃.rd, v₃.wr, v₂.rd, v₂.wr, v₁.rd, v₁.wr]; exact hin 3 (by decide)) fun u₄ v₄ => ?_
  refine wp_ldr (a := WA σ + BitVec.ofNat 64 (oSave + 4 * 4)) (ho := by decide)
    (by rw [v₄.other _ (by decide), v₃.other _ (by decide), v₂.other _ (by decide), v₁.other _ (by decide)]; exact ad 4 (by decide))
    (by rw [v₄.rd, v₄.wr, v₃.rd, v₃.wr, v₂.rd, v₂.wr, v₁.rd, v₁.wr]; exact hin 4 (by decide)) fun u₅ v₅ => ?_
  refine wp_ldr (a := WA σ + BitVec.ofNat 64 (oSave + 4 * 5)) (ho := by decide)
    (by rw [v₅.other _ (by decide), v₄.other _ (by decide), v₃.other _ (by decide), v₂.other _ (by decide),
      v₁.other _ (by decide)]; exact ad 5 (by decide))
    (by rw [v₅.rd, v₅.wr, v₄.rd, v₄.wr, v₃.rd, v₃.wr, v₂.rd, v₂.wr, v₁.rd, v₁.wr]; exact hin 5 (by decide))
    fun u₆ v₆ => WP.block_nil ?_
  have m₆ : u₆.mem = s.mem := by rw [v₆.mem, v₅.mem, v₄.mem, v₃.mem, v₂.mem, v₁.mem]
  refine ⟨⟨fun r hr => ?_, by rw [v₆.sp, v₅.sp, v₄.sp, v₃.sp, v₂.sp, v₁.sp, hb.sp]⟩, fun k hk => ?_,
    by rw [m₆]; exact hb.frame⟩
  · simp only [preserved, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [v₆.other _ (by decide), v₅.other _ (by decide), v₄.other _ (by decide), v₃.other _ (by decide),
        v₂.other _ (by decide), v₁.other _ (by decide), hb.r4]
    · rw [v₆.other _ (by decide), v₅.other _ (by decide), v₄.other _ (by decide), v₃.other _ (by decide),
        v₂.other _ (by decide), v₁.gpr]; exact hb.saved 0 (by decide)
    · rw [v₆.other _ (by decide), v₅.other _ (by decide), v₄.other _ (by decide), v₃.other _ (by decide), v₂.gpr,
        v₁.mem]; exact hb.saved 1 (by decide)
    · rw [v₆.other _ (by decide), v₅.other _ (by decide), v₄.other _ (by decide), v₃.gpr, v₂.mem, v₁.mem]
      exact hb.saved 2 (by decide)
    · rw [v₆.other _ (by decide), v₅.other _ (by decide), v₄.gpr, v₃.mem, v₂.mem, v₁.mem]; exact hb.saved 3 (by decide)
    · rw [v₆.other _ (by decide), v₅.gpr, v₄.mem, v₃.mem, v₂.mem, v₁.mem]; exact hb.saved 4 (by decide)
    · rw [v₆.other _ (by decide), v₅.other _ (by decide), v₄.other _ (by decide), v₃.other _ (by decide),
        v₂.other _ (by decide), v₁.other _ (by decide), hb.r10]
    · rw [v₆.other _ (by decide), v₅.other _ (by decide), v₄.other _ (by decide), v₃.other _ (by decide),
        v₂.other _ (by decide), v₁.other _ (by decide), hb.r11]
    · rw [v₆.gpr, v₅.mem, v₄.mem, v₃.mem, v₂.mem, v₁.mem]; exact hb.saved 5 (by decide)
  · rw [m₆]; exact h.done k hk

/-- The lanes. -/
theorem lanes_ok (hp : Thash4Pre sha2Fam 16 σ) {s : State} (h : LInv σ 0 s) :
    WP isa (.loop lane .ne) s (LInv σ (cnt σ)) :=
  count_loop (dims hp).cnt_pos (fun _ hi _ ht => lane_ok hp hi ht) h

theorem correct (hp : Thash4Pre sha2Fam 16 σ) :
    WP isa thash4 σ fun s' => abiPreserved σ s' ∧ (thash4Contract sha2Fam 16).post σ s' := by
  unfold thash4 compressAt
  exact WP.seq (WP.mono (pro_ok hp) fun _ h₁ => WP.seq (WP.seq (WP.mono (keySetup_ok h₁) fun _ h₂ =>
    WP.mono (keyCall_ok hp h₂) fun _ h₃ => WP.seq (WP.mono (padStart_ok hp h₃) fun _ h₄ =>
      WP.seq (WP.mono (lanes_ok hp h₄) fun _ h₅ => restore_ok hp h₅)))))

end VG.Proof.SlhDsa.Arm.Thash4Sha2
