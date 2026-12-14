module

public import VerifiedGarbage.Impl.Words.Arm
public import VerifiedGarbage.Proof.Framework.Mem
public import VerifiedGarbage.Proof.Framework.Semantics
public import VerifiedGarbage.TCB.Arm.Target
import VerifiedGarbage.Proof.Framework.Arm.Exec
import VerifiedGarbage.Proof.Framework.Arm.Reduce
import VerifiedGarbage.Proof.Framework.Arm.RegUpd
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.Range
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega

/-!
# ARMv7: the zeroing loop

`zeroLoop z p c w n` (`Impl/Words/Arm.lean`) zeroes the `4 · w · n` bytes
from `p` (`zeroLoop_ok`): each of their words reads zero after it, it writes
nothing else, and it changes no register but `z`, `p` and `c`, leaving zero
in `z`.
-/

@[expose] public section

namespace VG.Arm.ZeroLoop

open VG VG.Arm VG.Impl.Words.Arm

/-- After `i` iterations of `zeroLoop z p c w n` from `P`, entered in `s₀`. -/
structure Inv (z p c : Reg) (w n : Nat) (P : BitVec 32) (s₀ : State) (i : Nat) (s : State) : Prop where
  rz : s.gpr z = 0
  rp : s.gpr p = P + BitVec.ofNat 32 (4 * (w * i))
  rc : s.gpr c = BitVec.ofNat 32 (n - i)
  keep : ∀ r, r ≠ z → r ≠ p → r ≠ c → s.gpr r = s₀.gpr r
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr
  sp : s.sp = s₀.sp
  syms : s.syms = s₀.syms
  frame : Frame [⟨State.addr P, 4 * (w * n)⟩] s₀.mem s.mem
  zero : ∀ j < w * i, s.mem.readW (State.addr P + BitVec.ofNat 64 (4 * j)) 32 = 0

/-- Within the stores of iteration `i`, after `k` of them. -/
structure SInv (z p c : Reg) (w n : Nat) (P : BitVec 32) (s₀ : State) (i : Nat) (s₁ : State) (k : Nat)
    (s : State) : Prop where
  gpr : s.gpr = s₁.gpr
  z : s.z = s₁.z
  rd : s.rd = s₁.rd
  wr : s.wr = s₁.wr
  sp : s.sp = s₁.sp
  syms : s.syms = s₁.syms
  frame : Frame [⟨State.addr P, 4 * (w * n)⟩] s₀.mem s.mem
  zero : ∀ j < w * i + k, s.mem.readW (State.addr P + BitVec.ofNat 64 (4 * j)) 32 = 0

theorem count_pred {n i : Nat} (hi : i < n) :
    BitVec.ofNat 32 (n - i) - 1 = BitVec.ofNat 32 (n - (i + 1)) := by
  rw [show n - i = (n - (i + 1)) + 1 by omega_using [hi], BitVec.ofNat_add]
  exact BitVec.add_sub_cancel _ _

theorem count_z {n i : Nat} (hn : n < 2 ^ 32) (hi : i < n) :
    (BitVec.ofNat 32 (n - (i + 1)) == 0) = decide (i + 1 = n) := by
  by_cases e : i + 1 = n
  · rw [decide_eq_true e, show n - (i + 1) = 0 by omega_using [e]]; rfl
  · rw [decide_eq_false e]
    apply beq_eq_false_iff_ne.mpr
    intro h0
    have h1 := congrArg BitVec.toNat h0
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [hn]),
      show BitVec.toNat (0 : BitVec 32) = 0 from rfl] at h1
    exact e (by omega_using [h1, hi])

section
variable {z p c : Reg} {w n : Nat} {P : BitVec 32} {s₀ : State}

theorem stores_ok (hw : 4 * w ≤ 4096) (hfit : P.toNat + 4 * (w * n) ≤ 2 ^ 32)
    (hwr : ∀ j < w * n, InRegions s₀.wr (State.addr P + BitVec.ofNat 64 (4 * j)) 4)
    {i : Nat} (hi : i < n) {s : State} (h : Inv z p c w n P s₀ i s) :
    WP isa (.block ((List.range w).flatMap fun k => [.str z p (4 * k)])) s (SInv z p c w n P s₀ i s w) := by
  obtain hle : w * (i + 1) ≤ w * n := Nat.mul_le_mul_left w hi
  rw [Nat.mul_succ] at hle
  refine wp_range_flatMap (M := isa) (SInv z p c w n P s₀ i s) (fun k t hk ht => ?_) w (Nat.le_refl _) s
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, h.frame, fun j hj => h.zero j (by omega_using [hj])⟩
  obtain ea : State.addr (t.gpr p + BitVec.ofNat 32 (4 * k)) = State.addr P + BitVec.ofNat 64 (4 * (w * i + k)) := by
    rw [ht.gpr, h.rp, BitVec.add_assoc, ← BitVec.ofNat_add, show 4 * (w * i) + 4 * k = 4 * (w * i + k) by
      omega_using [], addr_add (by omega_using [hfit, hle, hk])]
  obtain hc : (⟨State.addr P, 4 * (w * n)⟩ : Region).Contains (State.addr P + BitVec.ofNat 64 (4 * (w * i + k))) 4 :=
    Offset.contains_base _ (by omega_using [hle, hk]) (by omega_using [hfit, hle, hk])
  apply WP.of_runBlock
  rw [runBlock_cons, exec_str (by omega_using [hw, hk]) (by rw [ea, ht.wr, h.wr]; exact hwr _ (by omega_using [hle, hk])),
    runStep_some, runBlock_nil]
  refine ⟨_, rfl, ht.gpr, ht.z, ht.rd, ht.wr, ht.sp, ht.syms, ?_, fun j hj => ?_⟩
  · rw [ea]; exact ht.frame.writeW (List.mem_singleton_self _) _ hc
  · show (t.mem.writeW _ _).readW _ _ = _
    rw [ea, ht.gpr, h.rz]
    by_cases e : j = w * i + k
    · subst e; exact Mem.readW_writeW_self32 _ _ _
    · rw [Mem.readW_writeW_sep (Offset.sep _ (by omega_using [hj, e]) (by omega_using [hfit, hle, hk, hj])
        (by omega_using [hfit, hle, hk])) (by decide)]
      exact ht.zero j (by omega_using [hj, e])

theorem step_ok (hw : 4 * w ≤ 4096) (hwe : encodable (BitVec.ofNat 32 (4 * w)) = true)
    (hzp : z ≠ p) (hzc : z ≠ c) (hpc : p ≠ c) (hn : n < 2 ^ 32) (hfit : P.toNat + 4 * (w * n) ≤ 2 ^ 32)
    (hwr : ∀ j < w * n, InRegions s₀.wr (State.addr P + BitVec.ofNat 64 (4 * j)) 4)
    {i : Nat} (hi : i < n) {s : State} (h : Inv z p c w n P s₀ i s) :
    WP isa (.block (zeroStep z p c w)) s fun s' => Inv z p c w n P s₀ (i + 1) s' ∧ s'.z = decide (i + 1 = n) := by
  rw [zeroStep, WP.block_append_iff]
  refine WP.mono (stores_ok hw hfit hwr hi h) fun t ht => ?_
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, reduceExec, Op2.eval, hwe, ite_true, Option.map_some,
    show encodable (1 : BitVec 32) = true by decide]
  refine ⟨_, rfl, ⟨?_, ?_, ?_, fun r h1 h2 h3 => ?_, ht.rd.trans h.rd, ht.wr.trans h.wr, ht.sp.trans h.sp,
    ht.syms.trans h.syms, ht.frame, fun j hj => ht.zero j (by rw [Nat.mul_succ] at hj; exact hj)⟩, ?_⟩
  · rw [RegUpd.gpr_setReg_of_ne _ _ hzc]
    show (State.setReg t p _).gpr z = 0
    rw [RegUpd.gpr_setReg_of_ne _ _ hzp, ht.gpr, h.rz]
  · rw [RegUpd.gpr_setReg_of_ne _ _ hpc]
    show (State.setReg t p _).gpr p = _
    rw [RegUpd.gpr_setReg_self, ht.gpr, h.rp, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_succ,
      Nat.mul_add 4 (w * i) w]
  · rw [RegUpd.gpr_setReg_self]
    show (State.setReg t p _).gpr c - 1 = _
    rw [RegUpd.gpr_setReg_of_ne _ _ (Ne.symm hpc), ht.gpr, h.rc]
    exact count_pred hi
  · rw [RegUpd.gpr_setReg_of_ne _ _ h3]
    show (State.setReg t p _).gpr r = _
    rw [RegUpd.gpr_setReg_of_ne _ _ h2, ht.gpr, h.keep r h1 h2 h3]
  · show ((State.setReg t p _).gpr c - 1 == 0) = _
    rw [RegUpd.gpr_setReg_of_ne _ _ (Ne.symm hpc), ht.gpr, h.rc]
    rw [count_pred hi]
    exact count_z hn hi

end

/-- `zeroLoop z p c w n` from `s`: the `4 · w · n` bytes from `p` zeroed,
nothing else written, and no register changed but `z` (zero), `p` and `c`. -/
theorem zeroLoop_ok {z p c : Reg} {w n : Nat} (hzp : z ≠ p) (hzc : z ≠ c) (hpc : p ≠ c) (hw0 : 0 < w)
    (hw : 4 * w ≤ 4096) (hwe : encodable (BitVec.ofNat 32 (4 * w)) = true) (hn0 : 0 < n)
    (hne : encodable (BitVec.ofNat 32 n) = true) {s : State} (hfit : (s.gpr p).toNat + 4 * (w * n) ≤ 2 ^ 32)
    (hwr : ∀ j < w * n, InRegions s.wr (State.addr (s.gpr p) + BitVec.ofNat 64 (4 * j)) 4) :
    WP isa (zeroLoop z p c w n) s fun t => t.gpr z = 0 ∧ (∀ r, r ≠ z → r ≠ p → r ≠ c → t.gpr r = s.gpr r) ∧
      t.rd = s.rd ∧ t.wr = s.wr ∧ t.sp = s.sp ∧ t.syms = s.syms ∧
      Frame [⟨State.addr (s.gpr p), 4 * (w * n)⟩] s.mem t.mem ∧
      ∀ j < w * n, t.mem.readW (State.addr (s.gpr p) + BitVec.ofNat 64 (4 * j)) 32 = 0 := by
  obtain hn : n < 2 ^ 32 := by
    obtain hnw : n ≤ w * n := Nat.le_mul_of_pos_left n hw0
    omega_using [hfit, hnw]
  refine WP.seq ?_
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, reduceExec, Op2.eval, hne, ite_true, Option.map_some,
    show encodable (0 : BitVec 32) = true by decide]
  refine ⟨_, rfl, ?_⟩
  let I : Nat → State → Prop := fun m t => ∃ i, i < n ∧ m = n - i ∧ Inv z p c w n (s.gpr p) s i t
  refine WP.loop (M := isa) (body := .block (zeroStep z p c w)) (c := .ne) I ?_ n _
    ⟨0, hn0, (Nat.sub_zero n).symm, ?_⟩
  · rintro m t ⟨i, hi, rfl, ht⟩
    refine WP.mono (step_ok hw hwe hzp hzc hpc hn hfit hwr hi ht) fun t' ⟨ht', hz⟩ => ?_
    by_cases e : i + 1 = n
    · refine .inl ⟨?_, ?_⟩
      · show some (!t'.z) = some false
        rw [hz, decide_eq_true e]; rfl
      · rw [e] at ht'
        exact ⟨ht'.rz, ht'.keep, ht'.rd, ht'.wr, ht'.sp, ht'.syms, ht'.frame, ht'.zero⟩
    · refine .inr ⟨?_, n - (i + 1), by omega_using [hi], i + 1, by omega_using [hi, e], rfl, ht'⟩
      show some (!t'.z) = some true
      rw [hz, decide_eq_false e]; rfl
  · refine ⟨?_, ?_, ?_, fun r h1 h2 h3 => ?_, rfl, rfl, rfl, rfl, Frame.refl _ _, fun j hj => absurd hj (by simp)⟩
    · rw [RegUpd.gpr_setReg_of_ne _ _ hzc, RegUpd.gpr_setReg_self]
    · rw [RegUpd.gpr_setReg_of_ne _ _ hpc, RegUpd.gpr_setReg_of_ne _ _ (Ne.symm hzp), Nat.mul_zero, Nat.mul_zero]
      exact (BitVec.add_zero _).symm
    · rw [RegUpd.gpr_setReg_self, Nat.sub_zero]
    · rw [RegUpd.gpr_setReg_of_ne _ _ h3, RegUpd.gpr_setReg_of_ne _ _ h1]

end VG.Arm.ZeroLoop
