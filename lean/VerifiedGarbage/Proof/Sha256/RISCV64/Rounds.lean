module

public import VerifiedGarbage.Proof.Framework.Block
public import VerifiedGarbage.Proof.Framework.Mem
public import VerifiedGarbage.Proof.Framework.RISCV64.ByteLoad
import VerifiedGarbage.Proof.Framework.RISCV64.Exec
import VerifiedGarbage.Proof.Framework.RISCV64.RegUpd
import VerifiedGarbage.Proof.Framework.Offset
public import VerifiedGarbage.Proof.Sha256.Spec
public import VerifiedGarbage.Impl.Sha256.RISCV64
import all Init.Data.Nat.Bitwise.Basic
public import VerifiedGarbage.Proof.Framework.Semantics
public import VerifiedGarbage.TCB.RISCV64.Isa

/-!
# SHA-256 compression function on RISC-V: the message schedule and the rounds

Untrusted: everything here is checked by Lean. The structure of the PPC64LE
proof (`Proof/Sha256/PPC64LE/Rounds.lean`).
-/

@[expose] public section

namespace VG.Proof.Sha256.RISCV64

open VG VG.RISCV64 VG.RISCV64.ByteLoad VG.Impl.Sha256.RISCV64 VG.Impl.Words.RISCV64
open VG.Spec.Sha256 (HashValue Word Block K W bsig0 bsig1 ch maj ssig0 ssig1)

/-! ## The functions as the shifts compute them -/

/-- A rotation as `Impl`'s `bsig` computes it: the bits shifted right are in
the high word of `(x ≪ 32) ≫ r`, those that wrap around in its low word. -/
theorem rotr_halves (x : BitVec 64) {r : Nat} (h0 : 0 < r) (h : r < 32) :
    (x <<< 32 >>> r >>> 32).setWidth 32 ^^^ (x <<< 32 >>> r).setWidth 32 = (x.setWidth 32).rotateRight r := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_rotateRight]
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and, Nat.mod_eq_of_lt h]
  by_cases hr : i < 32 - r
  · simp only [hr, ite_true, show ¬ r + (32 + i) < 32 by omega_arith, show r + (32 + i) < 64 by omega_arith,
      show r + i < 32 by omega_arith, decide_true, decide_false, Bool.not_true, Bool.not_false,
      Bool.and_true, Bool.true_and, Bool.and_false, Bool.false_and, Bool.xor_false,
      show r + (32 + i) - 32 = r + i by omega_arith]
  · simp only [hr, ite_false, show ¬ r + i < 32 by omega_arith, show r + i < 64 by omega_arith,
      show ¬ r + (32 + i) < 64 by omega_arith, show i - (32 - r) < 32 by omega_arith,
      decide_true, decide_false, Bool.not_false, Bool.true_and, Bool.false_and, Bool.false_xor,
      show r + i - 32 = i - (32 - r) by omega_arith]

/-- A `Σ` as `bsig` computes it. -/
theorem bsig_halves (x : BitVec 64) {r₁ r₂ r₃ : Nat} (h₁ : 0 < r₁ ∧ r₁ < 32) (h₂ : 0 < r₂ ∧ r₂ < 32)
    (h₃ : 0 < r₃ ∧ r₃ < 32) :
    (((x <<< 32 >>> r₁ ^^^ x <<< 32 >>> r₂ ^^^ x <<< 32 >>> r₃) >>> 32) ^^^
      (x <<< 32 >>> r₁ ^^^ x <<< 32 >>> r₂ ^^^ x <<< 32 >>> r₃)).setWidth 32 =
    (x.setWidth 32).rotateRight r₁ ^^^ (x.setWidth 32).rotateRight r₂ ^^^ (x.setWidth 32).rotateRight r₃ := by
  rw [← rotr_halves x h₁.1 h₁.2, ← rotr_halves x h₂.1 h₂.2, ← rotr_halves x h₃.1 h₃.2]
  simp only [BitVec.ushiftRight_xor_distrib, lo32_xor]
  ac_rfl

/-- A rotation of a word that is in both words of a register. -/
theorem rotr_twice (x : BitVec 32) {r : Nat} (h : r < 32) :
    ((x.setWidth 64 <<< 32 ||| x.setWidth 64) >>> r).setWidth 32 = x.rotateRight r := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_rotateRight]
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and, Nat.mod_eq_of_lt h,
    show r + i < 64 by omega_arith]
  by_cases hr : i < 32 - r
  · simp only [hr, ite_true, show r + i < 32 by omega_arith, decide_true, Bool.not_true, Bool.false_and,
      Bool.false_or]
  · simp only [hr, ite_false, show ¬ r + i < 32 by omega_arith,
      show i - (32 - r) < 64 by omega_arith, decide_true, decide_false, Bool.not_false, Bool.true_and,
      BitVec.getLsbD_of_ge x (r + i) (by omega_arith), Bool.or_false,
      show r + i - 32 = i - (32 - r) by omega_arith]

/-- A shift of a zero-extended word. -/
theorem shr_ext (x : BitVec 32) (r : Nat) : (x.setWidth 64 >>> r).setWidth 32 = x >>> r := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hi, decide_true, Bool.true_and]
  by_cases h : r + i < 64
  · simp only [h, decide_true, Bool.true_and]
  · simp only [h, decide_false, Bool.false_and, BitVec.getLsbD_of_ge x (r + i) (by omega_arith)]

/-! ## One round -/

/-- The working variables `v` are in the registers of round `t`. -/
def Vars (t : Nat) (s : State) (v : HashValue) : Prop :=
  (s.gpr (var t 0)).setWidth 32 = v[0] ∧ (s.gpr (var t 1)).setWidth 32 = v[1] ∧
  (s.gpr (var t 2)).setWidth 32 = v[2] ∧ (s.gpr (var t 3)).setWidth 32 = v[3] ∧
  (s.gpr (var t 4)).setWidth 32 = v[4] ∧ (s.gpr (var t 5)).setWidth 32 = v[5] ∧
  (s.gpr (var t 6)).setWidth 32 = v[6] ∧ (s.gpr (var t 7)).setWidth 32 = v[7]

/-- The pointers, the count, the return address and the callee-saved
registers the rounds do not use: never written by the rounds. -/
def pubRegs : List Reg := [.a0, .a1, .a2, .a3, .ra, .s0, .s1, .s2, .s3, .s4, .s5, .s6, .s7, .s8,
  .s9, .s10, .s11]

/-- The working variables move one register along each round. -/
theorem var_succ (t k : Nat) (hk : k < 7) : var (t + 1) (k + 1) = var t k := by
  simp only [var]; congr 1; omega_arith

theorem var_succ_zero (t : Nat) : var (t + 1) 0 = var t 7 := by
  simp only [var]; congr 1; omega_arith

/-- The registers of a round are all different. -/
theorem round_nodup (t : Nat) :
    ([var t 0, var t 1, var t 2, var t 3, var t 4, var t 5, var t 6, var t 7, T0, T1, T2] ++
      pubRegs).Nodup := by
  simp only [var]
  have := Nat.mod_lt t (show 8 > 0 by omega_arith)
  generalize t % 8 = c at *
  revert this; revert c; decide

/-- `w` added before three terms, as after them: the round adds `Wₜ` first,
the specification last. -/
theorem sum_w (w x y z r : BitVec 32) : w + (x + (y + (z + r))) = x + (y + (z + (w + r))) := by
  rw [← BitVec.add_assoc w x, BitVec.add_comm w x, BitVec.add_assoc x w, ← BitVec.add_assoc w y,
    BitVec.add_comm w y, BitVec.add_assoc y w, ← BitVec.add_assoc w z, BitVec.add_comm w z, BitVec.add_assoc z w]

theorem sum_w1 (a w x y z r : BitVec 32) :
    a + (w + (x + (y + (z + r)))) = a + (x + (y + (z + (w + r)))) :=
  congrArg (a + ·) (sum_w w x y z r)

theorem sum_wd (a b w x y z : BitVec 32) :
    a + (b + (w + (x + (y + z)))) = a + (b + (x + (y + (z + w)))) := by
  rw [← BitVec.add_assoc w x, BitVec.add_comm w x, BitVec.add_assoc x w, ← BitVec.add_assoc w y,
    BitVec.add_comm w y, BitVec.add_assoc y w, BitVec.add_comm w z]

/-- The round is symbolically executed once, for any registers `a … h`
(which `round_nodup` says are different from each other and the others). -/
theorem round_ok (t : Nat) (s : State) (v : HashValue) (w : Word)
    (hv : Vars t s v) (hw : (s.gpr T0).setWidth 32 = w) :
    WP isa (.block (round t)) s fun s' =>
      Vars (t + 1) s' (roundKW v (K t) w) ∧
      s'.mem = s.mem ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧ ∀ r ∈ pubRegs, s'.gpr r = s.gpr r := by
  -- The registers the round reads and writes.
  have hs := (List.nodup_append.mp (round_nodup t)).1
  have hs' := (List.reverse_perm _).nodup_iff.mpr hs
  have hdj := (List.nodup_append.mp (round_nodup t)).2.2
  -- The registers the round writes are not in `pubRegs`.
  have hpw : ∀ r ∈ pubRegs, r ≠ var t 3 ∧ r ≠ var t 7 ∧ r ≠ T1 ∧ r ≠ T2 ∧ r ≠ T0 :=
    fun r hr => ⟨fun e => hdj _ (by simp) r hr e.symm, fun e => hdj _ (by simp) r hr e.symm, fun e => hdj _ (by simp) r hr e.symm,
      fun e => hdj _ (by simp) r hr e.symm, fun e => hdj _ (by simp) r hr e.symm⟩
  clear hdj
  simp only [Vars, var_succ_zero, var_succ t _ (show 0 < 7 by omega_arith),
    var_succ t _ (show 1 < 7 by omega_arith), var_succ t _ (show 2 < 7 by omega_arith),
    var_succ t _ (show 3 < 7 by omega_arith), var_succ t _ (show 4 < 7 by omega_arith),
    var_succ t _ (show 5 < 7 by omega_arith), var_succ t _ (show 6 < 7 by omega_arith)] at hv ⊢
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := hv
  apply WP.of_runBlock
  simp only [Impl.Sha256.RISCV64.round, bsigShifts, bsigXors, bsigFold, li32, List.cons_append, List.nil_append]
  generalize var t 0 = a at *
  generalize var t 1 = b at *
  generalize var t 2 = c at *
  generalize var t 3 = d at *
  generalize var t 4 = e at *
  generalize var t 5 = f at *
  generalize var t 6 = g at *
  generalize var t 7 = h at *
  simp only [T0, T1, T2] at hpw hw ⊢
  simp only [T0, T1, T2, List.nodup_cons, List.mem_cons, List.not_mem_nil,
    List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, or_false, not_or,
    List.nodup_nil, and_true] at hs hs'
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec_add, exec_logic,
    exec_shift_d (show 32 < 64 by decide), exec_shift_d (show 6 < 64 by decide),
    exec_shift_d (show 11 < 64 by decide), exec_shift_d (show 25 < 64 by decide),
    exec_shift_d (show 2 < 64 by decide), exec_shift_d (show 13 < 64 by decide),
    exec_shift_d (show 22 < 64 by decide),
    exec_lui, exec_addiw_lo12, RegUpd.gpr_write, RegUpd.mem_write, RegUpd.rd_write,
    RegUpd.wr_write, hs, hs', Option.some.injEq, exists_eq_left', ↓reduceIte, true_and]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun r hr => ?_⟩
  rotate_right
  · obtain ⟨n3, n7, n17, n18, n19⟩ := hpw r hr
    simp only [n3, n7, n17, n18, n19, ↓reduceIte]
  all_goals
    simp only [lo32_add, bsig_halves _ (show 0 < 6 ∧ 6 < 32 by decide) (show 0 < 11 ∧ 11 < 32 by decide)
        (show 0 < 25 ∧ 25 < 32 by decide), bsig_halves _ (show 0 < 2 ∧ 2 < 32 by decide)
        (show 0 < 13 ∧ 13 < 32 by decide) (show 0 < 22 ∧ 22 < 32 by decide), ↓lo32_add, lo32_xor,
      lo32_and, lo32_or, lo32_sext, li32_val, h0, h1, h2, h3, h4, h5,
      h6, h7, hw]
  all_goals
    simp (config := {failIfUnchanged := false}) only [roundKW, bsig1, ch_eq, bsig0,
      maj_eq, Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_zero,
      List.getElem_cons_succ] <;>
    simp (config := {failIfUnchanged := false}) only [BitVec.add_assoc] <;>
    first | with_reducible exact sum_w1 _ _ _ _ _ _ | with_reducible exact sum_wd _ _ _ _ _ _

/-! ## The message schedule -/

theorem slot_lt (j : Nat) : slot j < 2048 := by
  simp only [slot]; omega_arith

/-- The address of `W[j mod 16]`. -/
abbrev slotAddr (scr : Addr) (j : Nat) : Addr := scr + BitVec.ofNat 64 (slot j)

/-- With `scratch` 8-byte aligned, the slots are naturally aligned. -/
theorem slot_al {scr : Addr} (hal : scr.toNat % 8 = 0) (j : Nat) :
    (scr + BitVec.ofNat 64 (slot j)).toNat % 4 = 0 := by
  simp only [slot]
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 4 * (j % 16)) (by omega_arith)]
  have := scr.isLt
  omega_arith

/-- A load of a slot, with `scratch` (`a3`) aligned. -/
theorem exec_lw_slot {s : State} {t : Reg} {j : Nat} (hal : (s.gpr .a3).toNat % 8 = 0)
    (hin : InRegions (s.rd ++ s.wr) (s.gpr .a3 + BitVec.ofNat 64 (slot j)) 4) :
    exec (.load .w t .a3 (slot j)) s =
      some (s.write t ((s.mem.readW (s.gpr .a3 + BitVec.ofNat 64 (slot j)) 32).setWidth 64)) :=
  exec_load_w (slot_lt j) (slot_al hal j) hin

/-- A store to a slot, with `scratch` (`a3`) aligned. -/
theorem exec_sw_slot {s : State} {t : Reg} {j : Nat} (hal : (s.gpr .a3).toNat % 8 = 0)
    (hout : InRegions s.wr (s.gpr .a3 + BitVec.ofNat 64 (slot j)) 4) :
    exec (.store .w t .a3 (slot j)) s =
      some { s with mem := s.mem.writeW (s.gpr .a3 + BitVec.ofNat 64 (slot j)) ((s.gpr t).setWidth 32) } :=
  exec_store_w (slot_lt j) (slot_al hal j) hout

theorem slot_sep (scr : Addr) {i j : Nat} (h : i % 16 ≠ j % 16) :
    Mem.Sep (slotAddr scr i) 4 (slotAddr scr j) 4 := by
  simp only [slotAddr, slot]
  exact Offset.sep scr (by omega_arith) (by omega_arith) (by omega_arith)

/-- Two writes of the same word. -/
theorem writeW_writeW32 (m : Mem) (a : Addr) (v v' : BitVec 32) :
    (m.writeW a v).writeW a v' = m.writeW a v' := by
  funext x
  simp only [Mem.writeW, Mem.write]
  split <;> rfl

theorem schedule_ok (t : Nat) (s : State) (M : Block) (bp scr : Addr)
    (hr1 : s.gpr .a1 = bp) (hr3 : s.gpr .a3 = scr) (hal : scr.toNat % 8 = 0)
    (hin : ∀ j, InRegions (s.rd ++ s.wr) (slotAddr scr j) 4)
    (hout : ∀ j, InRegions s.wr (slotAddr scr j) 4)
    (hbin : t < 16 → InRegions (s.rd ++ s.wr) (bp + BitVec.ofNat 64 (4 * t)) 4)
    (hblk : t < 16 → beWord s.mem bp (4 * t) = W M t)
    (hwin : 16 ≤ t → ∀ j, j < t → t ≤ j + 16 → s.mem.readW (slotAddr scr j) 32 = W M j) :
    WP isa (.block (schedule t)) s fun s' =>
      (s'.gpr T0).setWidth 32 = W M t ∧
      s'.mem = s.mem.writeW (slotAddr scr t) (W M t) ∧
      s'.rd = s.rd ∧ s'.wr = s.wr ∧
      ∀ r, r ≠ T0 → r ≠ T1 → r ≠ T2 → s'.gpr r = s.gpr r := by
  simp only [slotAddr] at hin hout hwin ⊢
  by_cases ht : t < 16
  · have hi := hbin ht
    have hb := hblk ht
    simp only [Impl.Sha256.RISCV64.schedule, ht, ite_true]
    rw [WP.block_append_iff]
    refine WP.mono (loadBE32_ok (by decide) (by decide) (by decide) (by omega_arith) (by rw [hr1]; exact hi))
      fun s₁ e => ?_
    have g3 : s₁.gpr .a3 = scr := by rw [e, ← hr3]; rfl
    have gw : s₁.wr = s.wr := by rw [e]; rfl
    have gr : s₁.rd = s.rd := by rw [e]; rfl
    have gm : s₁.mem = s.mem := by rw [e]; rfl
    have g0 : (s₁.gpr T0).setWidth 32 = W M t := by
      rw [e, RegUpd.gpr_write_self, lo32_ext, hr1, hb]
    have gk : ∀ r, r ≠ T0 → r ≠ T1 → s₁.gpr r = s.gpr r := fun r h0 h1 => by
      rw [e, RegUpd.gpr_write_of_ne _ _ h0, RegUpd.gpr_write_of_ne _ _ h1]
    apply WP.of_runBlock
    simp only [runBlock_cons, runStep_some, runBlock_nil,
      exec_store_w (s := s₁) (slot_lt t) (by rw [g3]; exact slot_al hal t)
        (by rw [gw, g3]; exact hout t), Option.some.injEq, exists_eq_left', g3]
    exact ⟨g0, by rw [gm, g0], gr, gw, fun r h0 h1 _ => gk r h0 h1⟩
  · have hw := hwin (by omega_arith)
    have e2 := hw (t - 2) (by omega_arith) (by omega_arith)
    have e7 := hw (t - 7) (by omega_arith) (by omega_arith)
    have e15 := hw (t - 15) (by omega_arith) (by omega_arith)
    have e16 := hw (t - 16) (by omega_arith) (by omega_arith)
    rw [show slot (t - 2) = slot (t + 14) by simp only [slot]; omega_arith] at e2
    rw [show slot (t - 7) = slot (t + 9) by simp only [slot]; omega_arith] at e7
    rw [show slot (t - 15) = slot (t + 1) by simp only [slot]; omega_arith] at e15
    rw [show slot (t - 16) = slot t by simp only [slot]; omega_arith] at e16
    simp only [Impl.Sha256.RISCV64.schedule, ht, ite_false, ssig, ssigIn, T0, T1, T2,
      List.cons_append, List.nil_append, Nat.reduceSub]
    apply WP.of_runBlock
    simp only [runBlock_cons, runStep_some, runBlock_nil, exec_add, exec_logic,
      exec_shift_d (show 32 < 64 by decide), exec_shift_d (show 17 < 64 by decide),
      exec_shift_d (show 19 < 64 by decide), exec_shift_d (show 10 < 64 by decide),
      exec_shift_d (show 7 < 64 by decide),
      exec_shift_d (show 3 < 64 by decide), exec_shift_d (show 11 < 64 by decide),
      RegUpd.gpr_write, RegUpd.mem_write, RegUpd.rd_write, RegUpd.wr_write, reduceCtorEq,
      ↓reduceIte, hr3, exec_lw_slot, exec_sw_slot, hal, hin, hout, Option.some.injEq,
      exists_eq_left']
    simp only [← BitVec.shiftRight_add, Nat.reduceAdd]
    simp only [lo32_add, lo32_xor, lo32_ext, rotr_twice _ (show 17 < 32 by decide),
      rotr_twice _ (show 19 < 32 by decide), rotr_twice _ (show 7 < 32 by decide),
      rotr_twice _ (show 18 < 32 by decide), shr_ext, e2, e7, e15, e16]
    have hW := W_ge M (t := t) (by omega_arith)
    rw [ssig1, ssig0] at hW
    simp only [BitVec.xor_comm (BitVec.rotateRight _ 17), BitVec.xor_comm (BitVec.rotateRight _ 7)] at hW
    obtain e : ∀ x : BitVec 32, x >>> 3 ^^^ x.rotateRight 7 ^^^ x.rotateRight 18 =
        x.rotateRight 18 ^^^ x.rotateRight 7 ^^^ x >>> 3 := fun x => by ac_rfl
    simp only [e, ← hW, true_and]
    intro r h0 h1 h2
    simp only [h0, h1, h2, ↓reduceIte]

/-! ## The 64 rounds -/

theorem var_mem (t k : Nat) : var t k ∈ work := by
  unfold var List.getD
  cases h : work[(k + 8 - t % 8) % 8]?
  · simp [work]
  · exact List.mem_of_getElem? h

theorem work_ne' : ∀ r ∈ work, r ≠ T0 ∧ r ≠ T1 ∧ r ≠ T2 := by decide

theorem work_ne {r : Reg} (h : r ∈ work) : r ≠ T0 ∧ r ≠ T1 ∧ r ≠ T2 :=
  work_ne' r h

theorem pubRegs_ne' : ∀ r ∈ pubRegs, r ≠ T0 ∧ r ≠ T1 ∧ r ≠ T2 := by decide

theorem pubRegs_ne {r : Reg} (h : r ∈ pubRegs) : r ≠ T0 ∧ r ≠ T1 ∧ r ≠ T2 :=
  pubRegs_ne' r h

/-- The window `⟨scr, 64⟩`. -/
abbrev winRegion (scr : Addr) : Region := ⟨scr, 64⟩

theorem win_contains (scr : Addr) (j : Nat) : (winRegion scr).Contains (slotAddr scr j) 4 := by
  simp only [slotAddr, slot]
  exact Offset.contains_base scr (by omega_arith) (by omega_arith)

/-- Rounds invariant, relative to the state `sB` at the start of the rounds. -/
structure RInv (H : HashValue) (M : Block) (scr : Addr) (sB : State) (t : Nat) (s : State) : Prop where
  vars : Vars t s (VG.Spec.Sha256.rounds H M t)
  pub : ∀ r ∈ pubRegs, s.gpr r = sB.gpr r
  rd : s.rd = sB.rd
  wr : s.wr = sB.wr
  frame : Frame [winRegion scr] sB.mem s.mem
  win : ∀ j < t, t ≤ j + 16 → s.mem.readW (slotAddr scr j) 32 = W M j

theorem rounds_ok (H : HashValue) (M : Block) (bp scr : Addr) (sB : State)
    (hr1 : sB.gpr .a1 = bp) (hr3 : sB.gpr .a3 = scr) (hal : scr.toNat % 8 = 0)
    (hin : ∀ j, InRegions (sB.rd ++ sB.wr) (slotAddr scr j) 4)
    (hout : ∀ j, InRegions sB.wr (slotAddr scr j) 4)
    (hbin : ∀ t : Nat, t < 16 → InRegions (sB.rd ++ sB.wr) (bp + BitVec.ofNat 64 (4 * t)) 4)
    (hblk : ∀ m, Frame [winRegion scr] sB.mem m →
      ∀ t : Nat, t < 16 → beWord m bp (4 * t) = W M t)
    (h0 : Vars 0 sB H) :
    ∀ t ≤ 64, WP isa (rounds t) sB (RInv H M scr sB t) := by
  intro t ht
  induction t with
  | zero =>
    refine WP.block_nil (M := isa) ⟨?_, fun _ _ => rfl, rfl, rfl, Frame.refl _ _,
      fun j hj => absurd hj (by omega_arith)⟩
    rw [rounds_zero]; exact h0
  | succ t ih =>
    refine WP.seq (WP.mono (ih (by omega_arith)) fun s hs => ?_)
    rw [WP.block_append_iff]
    have hs_r1 : s.gpr .a1 = bp := (hs.pub .a1 (by decide)).trans hr1
    have hs_r3 : s.gpr .a3 = scr := (hs.pub .a3 (by decide)).trans hr3
    refine WP.mono (schedule_ok t s M bp scr hs_r1 hs_r3 hal
      (by rw [hs.rd, hs.wr]; exact hin) (by rw [hs.wr]; exact hout)
      (fun h => by rw [hs.rd, hs.wr]; exact hbin t h) (hblk _ hs.frame t)
      (fun _ => hs.win)) fun s₁ ⟨hT0, hm₁, hrd₁, hwr₁, hr₁⟩ => ?_
    have hv₁ : Vars t s₁ (VG.Spec.Sha256.rounds H M t) := by
      have hv := hs.vars
      have e : ∀ k, s₁.gpr (var t k) = s.gpr (var t k) := fun k =>
        have := work_ne (var_mem t k); hr₁ _ this.1 this.2.1 this.2.2
      simp only [Vars, e] at hv ⊢
      exact hv
    refine WP.mono (round_ok t s₁ _ _ hv₁ hT0) fun s₂ ⟨hv₂, hm₂, hrd₂, hwr₂, hr₂⟩ => ?_
    refine ⟨?_, fun r hr => ?_, by rw [hrd₂, hrd₁, hs.rd], by rw [hwr₂, hwr₁, hs.wr], ?_, ?_⟩
    · have e : VG.Spec.Sha256.rounds H M (t + 1) =
          roundKW (VG.Spec.Sha256.rounds H M t) (K t) (W M t) := by
        rw [rounds_succ, round_eq]
      rw [e]; exact hv₂
    · have := pubRegs_ne hr
      rw [hr₂ r hr, hr₁ r this.1 this.2.1 this.2.2, hs.pub r hr]
    · rw [hm₂, hm₁]
      exact hs.frame.writeW (List.mem_singleton_self _) _ (win_contains scr t)
    · intro j hj hj'
      rw [hm₂, hm₁]
      by_cases hjt : j = t
      · subst hjt; exact Mem.readW_writeW_self32 _ _ _
      · rw [Mem.readW_writeW_sep (slot_sep scr (by omega_arith)) (by decide)]
        exact hs.win j (by omega_arith) (by omega_arith)

end VG.Proof.Sha256.RISCV64
