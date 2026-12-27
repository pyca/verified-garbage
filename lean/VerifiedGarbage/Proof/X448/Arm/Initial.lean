module

public import VerifiedGarbage.Proof.X448.Arm.Env
import VerifiedGarbage.Proof.Framework.Semantics
import VerifiedGarbage.Proof.X448.Arm.Mem
import VerifiedGarbage.Proof.X448.Arm.Carry
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.Arm.ZeroLoop
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.PlainSimp

/-!
# X448 on ARMv7: initial field values

Every slot starts with bounded limbs. The decoded coordinates are retained,
and the ladder starts with X2 = 1, Z2 = 0, Z3 = 1, and a zero swap bit.
-/

@[expose] public section

namespace VG.Proof.X448.Arm

open VG VG.Arm VG.Impl.X448.Arm VG.Proof.X448.Radix16

/-- `zeroRun o n`: the `8 n` words from `o` zeroed. -/
theorem zeroRun_ok {s : State} {base : Addr} (hs : Scr s base) {o n : Nat} (ho : o + 4 * (8 * n) ≤ 4096)
    (hn : 0 < n) (he : encodable (BitVec.ofNat 32 o) = true) (hne : encodable (BitVec.ofNat 32 n) = true) :
    WP isa (zeroRun o n) s fun t =>
      (∀ i < 8 * n, limbs t.mem base o i = 0) ∧ Outside base o (4 * (8 * n)) s.mem t.mem ∧
      Keeps [.r2, .r3, .r4] s t ∧ t.gpr .r3 = 0 := by
  have hnw := hs.nowrap
  unfold zeroRun
  refine WP.seq (VG.Proof.X25519.Arm.wp_dp (VG.Proof.X25519.Arm.op2_imm he) fun s₁ u₁ => WP.block_nil ?_)
  obtain e2 : s₁.gpr .r2 = s.gpr .r0 + BitVec.ofNat 32 o := u₁.gpr
  obtain ea : State.addr (s₁.gpr .r2) = off base o := by rw [e2]; exact hs.ea (by omega_using [ho])
  have hs₁ := hs.of_upd u₁ (by decide) (by decide)
  refine (VG.Arm.ZeroLoop.zeroLoop_ok (z := .r3) (p := .r2) (c := .r4) (w := 8) (n := n)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hn hne ?_ fun j hj => ?_).mono
    fun t ⟨tz, kt, rdt, wrt, _, _, ft, zt⟩ => ⟨fun i hi => ?_, fun x hx => ?_, ⟨fun r hr => ?_, rdt.trans u₁.rd,
      wrt.trans u₁.wr⟩, tz⟩
  · rw [e2, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := o) (by omega_using [ho]),
      Nat.mod_eq_of_lt (by omega_using [ho, hnw])]
    omega_using [ho, hnw]
  · rw [ea, Offset.add_ofNat_add_ofNat]
    exact hs₁.write (by omega_using [ho, hj])
  · show (t.mem.readW (off base (o + 4 * i)) 32).toNat = 0
    rw [show off base (o + 4 * i) = State.addr (s₁.gpr .r2) + BitVec.ofNat 64 (4 * i) by
      rw [ea]; exact (Offset.add_ofNat_add_ofNat base o (4 * i)).symm, zt i hi]; rfl
  · rw [← u₁.mem]
    refine ft x fun r hr => ?_
    simp only [List.mem_singleton] at hr; subst hr
    intro hc
    rw [ea] at hc
    simp only [Region.Contains, off] at hc
    have h2 := (Offset.lt_iff x base (d := o) (n := 4 * (8 * n)) (by omega_using [ho])).mp
      (by omega_using [hc])
    simp only [ofs] at hx
    omega_using [hx, h2]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [kt r hr.2.1 hr.1 hr.2.2, u₁.other _ hr.1]

theorem zeroSlots_ok {s : State} {base : Addr} (hs : Scr s base) :
    WP isa zeroSlots s fun t =>
      (∀ i : Index, ∀ j < 28, limbs t.mem base (slot i.val) j =
        if i = 0 ∨ i = 3 then limbs s.mem base (slot i.val) j else 0) ∧
      t.gpr .r3 = 0 ∧ Outside base X2 2688 s.mem t.mem ∧ Keeps [.r2, .r3, .r4] s t := by
  unfold zeroSlots
  refine WP.seq (WP.mono (zeroRun_ok hs (o := X2) (n := 8) (by decide) (by decide) (by decide) (by decide))
    fun u ⟨uf, um, uk, _⟩ => ?_)
  refine WP.mono (zeroRun_ok (hs.of_keeps uk (by decide)) (o := Z3) (n := 72) (by decide) (by decide) (by decide)
    (by decide)) fun v ⟨vf, vm, vk, vz⟩ => ?_
  refine ⟨?_, vz, ?_, uk.trans vk⟩
  · intro i j hj
    have il := i.isLt
    by_cases h0 : i = 0
    · subst i
      rw [ite_eq_left (Or.inl rfl)]
      change (word v.mem base (64 + 4 * j)).toNat = _
      rw [vm.word (by change 64 + 4 * j + 4 ≤ 576 ∨ _; omega_using [hj]) (by omega_using [hj]),
        um.word (by change 64 + 4 * j + 4 ≤ 192 ∨ _; omega_using [hj]) (by omega_using [hj])]
      rfl
    · by_cases h3 : i = 3
      · subst i
        rw [ite_eq_left (Or.inr rfl)]
        change (word v.mem base (448 + 4 * j)).toNat = _
        rw [vm.word (by change 448 + 4 * j + 4 ≤ 576 ∨ _; omega_using [hj]) (by omega_using [hj]),
          um.word (by change _ ∨ 192 + 4 * 64 ≤ 448 + 4 * j; omega_using []) (by omega_using [hj])]
        rfl
      · rw [ite_eq_right (not_or_intro h0 h3)]
        have i0 : i.val ≠ 0 := fun h => h0 (Fin.ext h)
        have i3 : i.val ≠ 3 := fun h => h3 (Fin.ext h)
        rcases Nat.lt_or_ge i.val 3 with h | h
        · have index : slot i.val + 4 * j = X2 + 4 * (32 * (i.val - 1) + j) := by
            simp only [slot, X2]; omega_using [i0]
          change (word v.mem base (slot i.val + 4 * j)).toNat = 0
          rw [vm.word (Or.inl (by simp only [slot, Z3]; omega_using [hj, h])) (by simp only [slot]; omega_using [hj]), index]
          exact uf _ (by omega_using [hj, h])
        · have index : slot i.val + 4 * j = Z3 + 4 * (32 * (i.val - 4) + j) := by
            simp only [slot, Z3]; omega_using [i3, h]
          change (word v.mem base (slot i.val + 4 * j)).toNat = 0
          rw [index]
          exact vf _ (by omega_using [hj])
  · exact (um.mono (by omega_using []) (by omega_using [])).trans (vm.mono (by decide) (by decide))

def initialMem (m : Mem) (base : Addr) : Mem :=
  ((m.writeW (off base SWAP) (0 : BitVec 32)).writeW (off base X2) (1 : BitVec 32)).writeW
    (off base Z3) (1 : BitVec 32)

theorem initialStores_ok {s : State} {base : Addr} (hs : Scr s base) (hz : s.gpr .r3 = 0) :
    WP isa (.block [st .r3 SWAP, .mov .r3 (.imm 1), st .r3 X2, st .r3 Z3]) s
      fun t => t.mem = initialMem s.mem base ∧ Keeps [.r3] s t := by
  refine store_ok hs (by decide) fun s1 h1 => ?_
  have hs1 := hs.of_keeps (rest_keeps (h1.rest [])) (by decide)
  refine VG.Proof.X25519.Arm.wp_mov (VG.Proof.X25519.Arm.op2_imm (by decide)) fun s2 h2 => ?_
  have hs2 := hs1.of_upd h2 (by decide) (by decide)
  refine store_ok hs2 (by decide) fun s3 h3 => ?_
  have hs3 := hs2.of_keeps (rest_keeps (h3.rest [])) (by decide)
  refine store_ok hs3 (by decide) fun s4 h4 => WP.block_nil ⟨?_, ?_⟩
  · rw [h4.mem, h3.mem, h2.mem, h1.mem, h3.gpr, h2.gpr, hz]
    rfl
  · exact rest_keeps ((h1.rest _).trans ((h2.rest (by decide)).trans ((h3.rest _).trans (h4.rest _))))

theorem initialMem_limb (m : Mem) (base : Addr) (i : Index) {j : Nat} (hj : j < 28) :
    limbs (initialMem m base) base (slot i.val) j =
      if (i = 1 ∨ i = 4) ∧ j = 0 then 1 else limbs m base (slot i.val) j := by
  have il := i.isLt
  have hd : slot i.val + 4 * j + 4 ≤ 8192 := by simp only [slot]; omega_using [hj]
  have hm : (slot i.val + 4 * j) % 4 = 0 := by simp only [slot]; omega_using []
  have es : slot i.val + 4 * j ≠ SWAP := by simp only [slot, SWAP]; omega_using []
  have ex : slot i.val + 4 * j = X2 ↔ i = 1 ∧ j = 0 := by
    simp only [slot, X2]
    constructor
    · intro h; exact ⟨Fin.ext (by omega_using [hj, h]), by omega_using [hj, h]⟩
    · rintro ⟨rfl, rfl⟩; rfl
  have ez : slot i.val + 4 * j = Z3 ↔ i = 4 ∧ j = 0 := by
    simp only [slot, Z3]
    constructor
    · intro h; exact ⟨Fin.ext (by omega_using [hj, h]), by omega_using [hj, h]⟩
    · rintro ⟨rfl, rfl⟩; rfl
  simp only [limbs, initialMem]
  rw [word_write_aligned _ base (by decide) hd (by decide) hm,
    word_write_aligned _ base (by decide) hd (by decide) hm,
    word_write_aligned _ base (by decide) hd (by decide) hm, ite_eq_right es]
  simp only [ex, ez]
  by_cases h1 : i = 1 <;> by_cases h4 : i = 4 <;> by_cases h0 : j = 0 <;>
    simp only [h1, h4, h0, and_true, and_false, or_true, or_false,
      true_or, ite_true, ite_false] <;> rfl

theorem initialMem_outside (m : Mem) (base : Addr) : Outside base 32 2848 m (initialMem m base) := by
  intro p hp
  simp only [initialMem]
  rw [writeW_outside _ _ _ (by decide : Z3 + 4 ≤ 8192) p (by simp only [Z3, slot]; omega_using [hp]),
    writeW_outside _ _ _ (by decide : X2 + 4 ≤ 8192) p (by simp only [X2, slot]; omega_using [hp]),
    writeW_outside _ _ _ (by decide : SWAP + 4 ≤ 8192) p (by simp only [SWAP]; omega_using [hp])]

theorem initSlots_ok {s : State} {base : Addr} (hs : Scr s base)
    (h0 : Bounded s.mem base X1) (h3 : Bounded s.mem base X3) :
    WP isa initSlots s fun t =>
      BoundedEnv t.mem base ∧ E t.mem base 0 = E s.mem base 0 ∧ E t.mem base 1 = 1 ∧
      E t.mem base 2 = 0 ∧ E t.mem base 3 = E s.mem base 3 ∧ E t.mem base 4 = 1 ∧
      word t.mem base SWAP = 0 ∧ Outside base 32 2848 s.mem t.mem ∧ Keeps [.r2, .r3, .r4] s t := by
  unfold initSlots
  refine WP.seq (WP.mono (zeroSlots_ok hs) fun t ⟨tf, tz, tm, tk⟩ => ?_)
  refine WP.mono (initialStores_ok (hs.of_keeps tk (by decide)) tz) fun u ⟨um, uk⟩ => ?_
  have lf : ∀ i : Index, ∀ j < 28, limbs u.mem base (slot i.val) j =
      if (i = 1 ∨ i = 4) ∧ j = 0 then 1 else
        if i = 0 ∨ i = 3 then limbs s.mem base (slot i.val) j else 0 := by
    intro i j hj
    rw [um, initialMem_limb _ _ i hj, tf i j hj]
  have zval : valN (fun _ => 0) 28 = 0 := by decide
  have oval : valN (fun j => if j = 0 then 1 else 0) 28 = 1 := by decide +kernel
  have l0 : ∀ j < 28, limbs u.mem base X1 j = limbs s.mem base X1 j := by
    intro j hj
    have h := lf (⟨0, by decide⟩ : Index) j hj
    dsimp only [X1]
    simpa (config := {decide := true}) only [false_or, false_and, ite_true, ite_false] using h
  have l1 : ∀ j < 28, limbs u.mem base X2 j = if j = 0 then 1 else 0 := by
    intro j hj
    have h := lf (⟨1, by decide⟩ : Index) j hj
    dsimp only [X2]
    simpa (config := {decide := true}) only [true_or, true_and, ite_false] using h
  have l2 : ∀ j < 28, limbs u.mem base Z2 j = 0 := by
    intro j hj
    have h := lf (⟨2, by decide⟩ : Index) j hj
    dsimp only [Z2]
    simpa (config := {decide := true}) only [false_or, false_and, ite_false] using h
  have l3 : ∀ j < 28, limbs u.mem base X3 j = limbs s.mem base X3 j := by
    intro j hj
    have h := lf (⟨3, by decide⟩ : Index) j hj
    dsimp only [X3]
    simpa (config := {decide := true}) only [false_or, false_and, ite_true, ite_false] using h
  have l4 : ∀ j < 28, limbs u.mem base Z3 j = if j = 0 then 1 else 0 := by
    intro j hj
    have h := lf (⟨4, by decide⟩ : Index) j hj
    dsimp only [Z3]
    simpa (config := {decide := true}) only [or_true, true_and, ite_false] using h
  refine ⟨?_, congrArg toFe (valN_congr l0), ?_, ?_, congrArg toFe (valN_congr l3), ?_, ?_, ?_, tk.trans (uk.mono (by decide))⟩
  · intro i j hj
    rw [lf i j hj]
    split
    · decide
    · split
      · rename_i h
        rcases h with rfl | rfl
        · exact h0 j hj
        · exact h3 j hj
      · decide
  · change toFe (fe u.mem base X2) = 1
    rw [show fe u.mem base X2 = valN (fun j => if j = 0 then 1 else 0) 28 from valN_congr l1, oval]
    exact toFe_one
  · change toFe (fe u.mem base Z2) = 0
    rw [show fe u.mem base Z2 = valN (fun _ => 0) 28 from valN_congr l2, zval]
    exact toFe_zero
  · change toFe (fe u.mem base Z3) = 1
    rw [show fe u.mem base Z3 = valN (fun j => if j = 0 then 1 else 0) 28 from valN_congr l4, oval]
    exact toFe_one
  · rw [um, initialMem,
      word_write_aligned _ base (by decide) (by decide) (by decide) (by decide), ite_eq_right (by decide),
      word_write_aligned _ base (by decide) (by decide) (by decide) (by decide), ite_eq_right (by decide)]
    exact Mem.readW_writeW_self32 _ _ _
  · rw [um]
    exact (tm.mono (by decide) (by decide)).trans (initialMem_outside _ _)

end VG.Proof.X448.Arm
