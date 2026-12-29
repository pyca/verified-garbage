module

public import VerifiedGarbage.Proof.Weierstrass.X86_64.Copy
public import VerifiedGarbage.Proof.Weierstrass.X86_64.Flags
public import VerifiedGarbage.Proof.Weierstrass.Unch
public import VerifiedGarbage.Proof.Ecdsa.X86_64.Layout
public import VerifiedGarbage.Proof.Ecdh.X86_64.Main
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Merge
public import VerifiedGarbage.Proof.Weierstrass.X86_64.Unch

/-!
# Steps of the IFMA verifiers whose points come from two multiplications

Lemmas that P-384's and P-521's verifiers with AVX512_IFMA share around their comb and base-point
multiplications: copies, the scalar's low bit and mask, loads of a mask into `rcx`, a point kept by a mask or set
to `O`.
-/

@[expose] public section

namespace VG.Proof.Ecdsa.Verify.X86_64.CombSteps

open VG VG.X86_64 VG.Impl.Mont VG.Impl.Mont.X86_64 VG.Impl.Weierstrass VG.Impl.Weierstrass.X86_64
open VG.Impl.Ecdsa.X86_64
open VG.Proof.Mont VG.Proof.Mont.X86_64 VG.Proof.Weierstrass VG.Proof.Weierstrass.X86_64
open VG.Proof.X25519.X86_64 (Keeps)
open VG.Proof.Ecdsa.X86_64 VG.Proof.Ecdh.X86_64 Spec.Weierstrass

/-- `copy_ok`, its frame as `Unch`. -/
theorem copyU_ok {s : State} {base : Addr} {size : Nat} (n : Nat) {o a : Nat} (hs : Scr s base size)
    (ho : o + 8 * n ≤ size) (ha : a + 8 * n ≤ size) (hsep : o ≤ a ∨ a + 8 * n ≤ o) :
    WP isa (.block (copy n o a)) s fun t =>
      wordsVal t.mem base o n = wordsVal s.mem base a n ∧ KeepRegs [.rax] s t ∧ Unch base [(o, 8 * n)] s.mem t.mem :=
  WP.mono (copy_ok n hs ho ha hsep) fun _ ⟨e, k, O⟩ => ⟨e, k, O.unch⟩

theorem and_one_setWidth (w : BitVec 64) :
    (w &&& 1).setWidth 8 = if w.toNat.testBit 0 then 1 else 0 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_and, Nat.testBit_zero]
  have h1 : (1 : BitVec 64).toNat = 1 := rfl
  rw [h1, Nat.and_one_is_mod]
  rcases Nat.mod_two_eq_zero_or_one w.toNat with h | h
  · simp only [h, Nat.zero_ne_one, decide_false, Bool.false_eq_true, ↓reduceIte]; rfl
  · simp only [h, decide_true, ↓reduceIte]; rfl

theorem testBit0_wordsVal (m : Mem) (base : Addr) (a n : Nat) :
    (wordsVal m base a (n + 1)).testBit 0 = (word m base a).toNat.testBit 0 := by
  simp only [wordsVal, Nat.testBit_zero]
  have : ((word m base a).toNat + 2 ^ 64 * wordsVal m base (a + 8) n) % 2 = (word m base a).toNat % 2 := by
    omega
  rw [this]

theorem byte_writeW_self (m : Mem) (a : Addr) (v : BitVec 8) : m.writeW a v a = v := by
  simp only [Mem.writeW, Mem.write, BitVec.sub_self, BitVec.toNat_zero, Nat.mul_zero,
    show 0 < 8 / 8 from by decide, ↓reduceIte]
  ext i hi
  simp

theorem writeW_byte_unch (m : Mem) (base : Addr) {d : Nat} (v : BitVec 8) (h : d + 1 ≤ 2 ^ 64) :
    Unch base [(d, 1)] m (m.writeW (off base d) v) := by
  refine Outside.unch fun x hx => ?_
  simp only [Mem.writeW]
  apply Mem.write_apply
  rw [Offset.lt_iff x base (by omega_using [h])]
  simp only [ofs] at hx
  omega_using [hx]

/-- `v`'s low bit, as the byte the comb's sign fix reads (`bitsAt 6 0`). -/
theorem bit0_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) {k b : Nat} (hk : k + 8 ≤ size)
    (hb : b + 1 ≤ size) :
    WP isa (.block [.mov .rax (.mem (sc k)), .alu .and .rax (.imm 1), .store8 (sc b) .rax]) s fun t =>
      t.mem (off base b) = (if (word s.mem base k).toNat.testBit 0 then 1 else 0) ∧ KeepRegs [.rax] s t ∧
        Unch base [(b, 1)] s.mem t.mem := by
  have hn := hs.nowrap
  have hw : InRegions s.wr (off base b) 1 := hs.wr.inRegions (hs.contains hb (by decide))
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, readSrc, execAlu, Option.map_some,
    Option.bind_some, State.load64, State.store8, ea_sc, RegUpd.gpr_setReg, RegUpd.gpr_arithFlags,
    RegUpd.rd_setReg, RegUpd.wr_setReg, RegUpd.mem_setReg, RegUpd.rd_arithFlags, RegUpd.wr_arithFlags,
    RegUpd.mem_arithFlags, reduceCtorEq, ite_true, ite_false, hs.rdi,
    ld_sc hs (d := k) hk, hw, Option.some.injEq, exists_eq_left']
  refine ⟨?_, ⟨fun r hr => ?_, ?_, ?_⟩, writeW_byte_unch _ _ _ (by omega)⟩
  · rw [byte_writeW_self]
    exact and_one_setWidth _
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    simp only [RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, hr, ite_false]
  · rfl
  · rfl

theorem writeW_word_unch (m : Mem) (base : Addr) {d : Nat} (v : BitVec 64) (h : d + 8 ≤ 2 ^ 64) :
    Unch base [(d, 8)] m (m.writeW (off base d) v) := by
  refine Outside.unch fun x hx => ?_
  simp only [Mem.writeW]
  apply Mem.write_apply
  rw [Offset.lt_iff x base (by omega_using [h])]
  simp only [ofs] at hx
  omega_using [hx]

/-- A store of any register, its frame as `Unch`. -/
theorem storeU_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) (r : Reg) {d : Nat}
    (hd : d + 8 ≤ size) :
    WP isa (.block [.store (sc d) r]) s fun t =>
      word t.mem base d = s.gpr r ∧ KeepRegs [] s t ∧ Unch base [(d, 8)] s.mem t.mem := by
  have hn := hs.nowrap
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, store_sc hs hd, Option.some.injEq,
    exists_eq_left']
  exact ⟨Mem.readW_writeW_self64 _ _ _, ⟨fun _ _ => rfl, rfl, rfl⟩, writeW_word_unch _ _ _ (by omega)⟩

theorem Fixed.cfg {c c' : Cfg} (hn : c.n = c'.n) (hC : c.C = c'.C) {base : Addr} {g : Reg → BitVec 64} {m : Mem}
    (h : Fixed c base g m) : Fixed c' base g m := by
  have hsl : c.sl = c'.sl := by funext i; unfold Cfg.sl; rw [hn]
  have hm : c.mont = c'.mont := by funext x; unfold Cfg.mont Cfg.R; rw [hn, hC]
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ := h
  rw [hsl, hn] at a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11
  rw [hC] at a1 a2 a5 a10 a11
  rw [hm, hC] at a6 a7 a8 a9
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩

theorem movRcx_ok (s : State) :
    WP isa (.block [.mov .rcx (.reg .rdx)]) s fun t => t.gpr .rcx = s.gpr .rdx ∧ Keeps [.rcx] s t := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, readSrc, Option.map_some, RegUpd.gpr_setReg,
    Option.some.injEq, exists_eq_left', ite_true]
  refine ⟨trivial, fun r hr => ?_, rfl, rfl, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  simp only [RegUpd.gpr_setReg, hr, ite_false]

theorem loadRcx_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) {d : Nat} (hd : d + 8 ≤ size) :
    WP isa (.block [.mov .rcx (.mem (sc d))]) s fun t => t.gpr .rcx = word s.mem base d ∧ Keeps [.rcx] s t := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, readSrc, Option.map_some, State.load64, ea_sc,
    hs.rdi, ld_sc hs hd, RegUpd.gpr_setReg, Option.some.injEq, exists_eq_left', ite_true]
  refine ⟨trivial, fun r hr => ?_, rfl, rfl, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  simp only [RegUpd.gpr_setReg, hr, ite_false]

theorem mask_decide (b : Prop) [Decidable b] : mask b = if decide b then BitVec.allOnes 64 else 0 := by
  unfold mask; by_cases h : b <;> simp [h]

theorem WP.assoc {a b c : Prog isa} {s : State} {Q : State → Prop} (h : WP isa (.seq (.seq a b) c) s Q) :
    WP isa (.seq a (.seq b c)) s Q :=
  let ⟨t, s', e, q⟩ := h; ⟨t, s', Exec.seq_assoc.mp e, q⟩

theorem mul_zero' {C : Curve} (P : Point C) : mul 0 P = .infinity := by
  rw [Spec.Weierstrass.mul]; simp

/-- A point kept by a mask, or `(0 : 1 : 0)`, represents `[k]P` for `k < n`. -/
theorem rep_kept {C : Curve} (hC : Weierstrass.Law C) {P : Point C} {k n : Nat} (hkn : k < n)
    {X Y Z X' Y' Z' : Fe C} (hk : 0 < k → k < n → Rep C X Y Z (mul k P))
    (hX : X' = if decide (k ≠ 0) then X else 0) (hY : Y' = if decide (k ≠ 0) then Y else 1)
    (hZ : Z' = if decide (k ≠ 0) then Z else 0) : Rep C X' Y' Z' (mul k P) := by
  by_cases h : k = 0
  · subst h
    simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte] at hX hY hZ
    rw [mul_zero', hX, hY, hZ]
    exact ⟨rfl, hC.one_ne_zero, rfl⟩
  · simp only [ne_eq, h, not_false_eq_true, decide_true, ↓reduceIte] at hX hY hZ
    rw [hX, hY, hZ]
    exact hk (Nat.pos_of_ne_zero h) hkn

theorem toM_ite (m R : Nat) [NeZero m] (c : Bool) (a b : Nat) :
    toM m R (if c then a else b) = if c then toM m R a else toM m R b := by
  cases c <;> rfl

theorem ite_lt {c : Bool} {a b p : Nat} (ha : c = true → a < p) (hb : c = false → b < p) :
    (if c then a else b) < p := by
  cases c
  · exact hb rfl
  · exact ha rfl

end VG.Proof.Ecdsa.Verify.X86_64.CombSteps
