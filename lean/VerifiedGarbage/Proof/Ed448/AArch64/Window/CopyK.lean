module

import VerifiedGarbage.Proof.X448.AArch64.BitWrite
public import VerifiedGarbage.Impl.Ed448.AArch64.VerifyWindow
public import VerifiedGarbage.Proof.Framework.Semantics
public import VerifiedGarbage.Proof.X448.AArch64.Mem
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.PlainSimp
public import VerifiedGarbage.Proof.Ed448.Formulas
import VerifiedGarbage.Proof.X448.AArch64.Base.Const
import VerifiedGarbage.Proof.X448.AArch64.Weak.Main
public import VerifiedGarbage.Impl.Ed448.AArch64.VerifyEquation
public import VerifiedGarbage.Proof.X448.AArch64.Setup
public import VerifiedGarbage.Proof.X448.AArch64.Weak.Env
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.X448.AArch64.Mul
import VerifiedGarbage.Proof.Framework.Range
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.AArch64.Inline

/-! ### `Ed448.AArch64.VerifyEntry`, which the modules that import this one used -/

section

/-!
# Ed448 verification's equation on AArch64: the entry and the constants

`ventry`: `x12 = 2^28 - 1`, `x19` and `x20` saved in the working space's
first 16 bytes and the return address at `LRS` (`LrSaved`), `x20 = 0` (no check has failed), every slot zeroed, then `B`
in slots 8–10 and `d` in slot 11, each from immediates (`constSlot`). A
constant slot keeps every slot's limbs bounded (`constE_ok`).
-/

@[expose] public section

namespace VG.Proof.Ed448.AArch64

open VG VG.AArch64 VG.Impl.Ed448 VG.Impl.Ed448.AArch64
open VG.Proof.X448.AArch64 (Scr Keeps off word limbs Outside Saved store_ok
  word_write_aligned writeW_outside)
open VG.Proof.X448.AArch64.Weak (E BoundedEnv E_outside slot_sep)
open VG.Proof.X448.AArch64.Base (constSlot_ok F_of_words limb_lt)
open VG.Impl.X448.AArch64 (ld st slot)
open VG.Impl.X448.AArch64.Base (constSlot limb)

/-- The return address, saved at `LRS`. -/
def LrSaved (base : Addr) (g : Reg → BitVec 64) (m : Mem) : Prop := word m base LRS = g .x30

theorem LrSaved.outside {base : Addr} {g : Reg → BitVec 64} {m m' : Mem} (h : LrSaved base g m)
    {o n : Nat} (ho : Outside base o n m m') (hl : LRS + 8 ≤ o ∨ o + n ≤ LRS) : LrSaved base g m' :=
  (ho.word hl (by decide)).trans h

theorem limb_zero (w : Nat) : limb 0 w = 0 := by
  rw [limb, Fin.val_zero, Nat.zero_shiftRight, Nat.zero_mod]; rfl

/-- `x12 := 2²⁸ - 1`. -/
theorem mask12_ok (s : State) :
    WP isa (.block ([.movz .x .x12 0xffff 0, .movk .x .x12 0x0fff 1] : List Instr)) s
      fun t => t.gpr .x12 = 0x0fffffff ∧ Keeps [.x12] s t ∧ t.mem = s.mem := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, State.read, Size.bits,
    Nat.reduceMul, Nat.reduceLT, ite_true, BitVec.shiftLeft_zero,
    RegUpd.gpr_write, BitVec.setWidth_eq, Option.some.injEq, exists_eq_left']
  refine ⟨by decide, ⟨fun r hr => ?_, rfl, rfl⟩, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  simp only [RegUpd.gpr_write, hr, ite_false]

theorem zero20_ok (s : State) :
    WP isa (.block [.movz .x .x20 0 0]) s fun t =>
      t.gpr .x20 = 0 ∧ t.mem = s.mem ∧ Keeps [.x20] s t := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, Size.bits,
    Nat.reduceMul, Nat.reduceLT, ite_true, BitVec.shiftLeft_zero,
    RegUpd.gpr_write_self, BitVec.setWidth_eq, Option.some.injEq, exists_eq_left']
  refine ⟨rfl, rfl, (fun r hr => ?_), rfl, rfl⟩
  simp only [List.mem_singleton] at hr
  exact RegUpd.gpr_write_of_ne _ _ _ hr

/-- `x4 := x3 + slot 0`. -/
theorem ptr4_ok (s : State) {base : Addr} (hb : s.gpr .x3 = base) :
    WP isa (.block [.addImm .x .x4 .x3 (slot 0)]) s fun t =>
      t.gpr .x4 = off base (slot 0) ∧ t.mem = s.mem ∧ Keeps [.x4] s t := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, State.read, Size.bits, slot,
    Nat.reduceMul, Nat.reduceAdd, show (64 : Nat) < 4096 from by decide, ite_true,
    RegUpd.gpr_write_self, BitVec.setWidth_eq, hb, Option.some.injEq, exists_eq_left']
  refine ⟨trivial, rfl, (fun r hr => ?_), rfl, rfl⟩
  simp only [List.mem_singleton] at hr
  exact RegUpd.gpr_write_of_ne _ _ _ hr

/-- The mask, the saves of `x19`, `x20` and the return address, `x20 = 0` and `x4` at slot 0. -/
theorem vhead_ok {s : State} {base : Addr} (hb : s.gpr .x3 = base) (hw : (⟨base, 8192⟩ : Region) ∈ s.wr)
    (hn : base.toNat + 8192 ≤ 2 ^ 64) :
    WP isa (.block vhead) s fun t =>
      Scr t base ∧ t.gpr .x20 = 0 ∧ t.gpr .x4 = off base (slot 0) ∧ Saved base s.gpr t.mem ∧ LrSaved base s.gpr t.mem ∧
      Outside base 0 8192 s.mem t.mem ∧ Keeps [.x12, .x20, .x4] s t := by
  rw [show vhead =
      [.movz .x .x12 0xffff 0, .movk .x .x12 0x0fff 1] ++
        ([st .x19 0] ++ ([st .x20 8] ++ ([st .x30 LRS] ++ ([.movz .x .x20 0 0] ++
          [.addImm .x .x4 .x3 (slot 0)])))) from rfl]
  rw [WP.block_append_iff]
  refine WP.mono (mask12_ok s) fun a ⟨a12, ka, ma⟩ => ?_
  have ha : Scr a base := ⟨(ka.1 _ (by decide)).trans hb, a12, by rw [ka.2.2]; exact hw, hn⟩
  rw [WP.block_append_iff]
  refine WP.mono (store_ok ha (d := 0) (by decide) (by decide) .x19) fun b ⟨mb, kb⟩ => ?_
  have hsb := ha.of_keeps kb (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (store_ok hsb (d := 8) (by decide) (by decide) .x20) fun c ⟨mc, kc⟩ => ?_
  have hsc := hsb.of_keeps kc (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (store_ok hsc (d := LRS) (by decide) (by decide) .x30) fun c' ⟨mc', kc'⟩ => ?_
  have hsc' := hsc.of_keeps kc' (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (zero20_ok c') fun d ⟨d20, md, kd⟩ => ?_
  have hsd := hsc'.of_keeps kd (by decide)
  refine WP.mono (ptr4_ok d hsd.x3) fun t ⟨t4, mt, kt⟩ => ?_
  have k : Keeps [.x12, .x20, .x4] s t :=
    (((((ka.mono (by simp)).trans (kb.mono (by simp))).trans (kc.mono (by simp))).trans
      (kc'.mono (by simp))).trans (kd.mono (by simp))).trans (kt.mono (by simp))
  have ob : Outside base 0 8192 s.mem b.mem := by
    rw [mb, ← ma]; exact (writeW_outside _ _ _ (by decide)).mono (by omega_arith) (by omega_arith)
  have oc : Outside base 0 8192 b.mem c.mem := by
    rw [mc]; exact (writeW_outside _ _ _ (by decide)).mono (by omega_arith) (by omega_arith)
  have oc' : Outside base 0 8192 c.mem c'.mem := by
    rw [mc']; exact (writeW_outside _ _ _ (by decide)).mono (by simp only [LRS]; omega_arith) (by simp only [LRS]; omega_arith)
  refine ⟨hsd.of_keeps kt (by decide), by rw [kt.1 _ (by decide)]; exact d20, t4, ⟨?_, ?_⟩, ?_,
    by rw [mt, md]; exact (ob.trans oc).trans oc', k⟩
  · rw [mt, md, mc', word_write_aligned _ _ (by decide) (by decide) (by decide) (by decide),
      ite_eq_right (by decide), mc, word_write_aligned _ _ (by decide) (by decide) (by decide) (by decide),
      ite_eq_right (by decide), mb, word_write_aligned _ _ (by decide) (by decide) (by decide) (by decide),
      ite_eq_left rfl, ka.1 _ (by decide)]
  · rw [mt, md, mc', word_write_aligned _ _ (by decide) (by decide) (by decide) (by decide),
      ite_eq_right (by decide), mc, word_write_aligned _ _ (by decide) (by decide) (by decide) (by decide),
      ite_eq_left rfl, kb.1 _ (by decide), ka.1 _ (by decide)]
  · show word t.mem base LRS = _
    rw [mt, md, mc', word_write_aligned _ _ (by decide) (by decide) (by decide) (by decide),
      ite_eq_left rfl, kc.1 _ (by decide), kb.1 _ (by decide), ka.1 _ (by decide)]

/-- A constant slot, among bounded ones: its value, every slot still bounded,
and the other slots unchanged. -/
theorem constE_ok {s : State} {base : Addr} (hs : Scr s base) (hb : BoundedEnv s.mem base)
    (o : Fin 22) (v : Spec.X448.Fe) :
    WP isa (.block (constSlot (slot o.val) v)) s fun t =>
      BoundedEnv t.mem base ∧ E t.mem base o = v ∧ (∀ i : Fin 22, i ≠ o → E t.mem base i = E s.mem base i) ∧
      Outside base (slot o.val) 64 s.mem t.mem ∧ Keeps [.x4] s t := by
  have ho := o.isLt
  refine WP.mono (constSlot_ok hs (o := slot o.val) (by simp only [slot]; omega_arith) (by simp only [slot]; omega_arith) v)
    fun t ⟨tv, tm, tk⟩ => ⟨fun i j hj => ?_, F_of_words tv, fun i hi => ?_, tm, tk⟩
  · by_cases h : i = o
    · subst h
      show (word t.mem base (slot i.val + 8 * j)).toNat < _
      rw [tv j hj]
      exact Nat.lt_of_lt_of_le (limb_lt v j) (by decide)
    · have hsep := slot_sep h
      rw [show limbs t.mem base (slot i.val) j = limbs s.mem base (slot i.val) j from
        tm.limbs (by omega_arith) (by have := i.isLt; simp only [slot]; omega_arith) (by omega_arith)]
      exact hb i j hj
  · have hsep := slot_sep hi
    exact E_outside tm i (by omega_arith)

/-- The constants, from zeroed slots: every slot bounded, slot 0 zero, `B`
and `d`. -/
theorem vconsts_ok {s : State} {base : Addr} (hs : Scr s base)
    (hz : ∀ i : Fin 22, ∀ w < 8, word s.mem base (slot i.val + 8 * w) = 0) :
    WP isa (.block (constSlot (slot 8) Spec.Ed448.basePoint.X ++ (constSlot (slot 9) Spec.Ed448.basePoint.Y ++
      (constSlot (slot 10) 1 ++ constSlot (slot 11) Spec.Ed448.d)))) s fun t =>
      BoundedEnv t.mem base ∧ E t.mem base 0 = 0 ∧ pt (E t.mem base) 8 9 10 = Spec.Ed448.basePoint ∧
      E t.mem base 11 = Spec.Ed448.d ∧ Outside base 64 2816 s.mem t.mem ∧ Keeps [.x4] s t := by
  have b0 : BoundedEnv s.mem base := fun i w hw => by
    show (word s.mem base (slot i.val + 8 * w)).toNat < _
    rw [hz i w hw]; decide
  have e0 : E s.mem base 0 = 0 := F_of_words fun w hw => by rw [limb_zero]; exact hz 0 w hw
  rw [WP.block_append_iff]
  refine WP.mono (constE_ok hs b0 8 _) fun t1 ⟨b1, v1, o1, m1, k1⟩ => ?_
  have h1 := hs.of_keeps k1 (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (constE_ok h1 b1 9 _) fun t2 ⟨b2, v2, o2, m2, k2⟩ => ?_
  have h2 := h1.of_keeps k2 (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (constE_ok h2 b2 10 1) fun t3 ⟨b3, v3, o3, m3, k3⟩ => ?_
  have h3 := h2.of_keeps k3 (by decide)
  refine WP.mono (constE_ok h3 b3 11 _) fun t ⟨b4, v4, o4, m4, k4⟩ => ?_
  refine ⟨b4, ?_, ?_, v4, ?_, ((k1.trans k2).trans k3).trans k4⟩
  · rw [o4 0 (by decide), o3 0 (by decide), o2 0 (by decide), o1 0 (by decide), e0]
  · simp only [pt]
    rw [o4 8 (by decide), o3 8 (by decide), o2 8 (by decide), v1, o4 9 (by decide), o3 9 (by decide), v2,
      o4 10 (by decide), v3]
    rfl
  · simp only [slot] at m1 m2 m3 m4
    exact (((m1.mono (by omega_arith) (by omega_arith)).trans (m2.mono (by omega_arith) (by omega_arith))).trans
      (m3.mono (by omega_arith) (by omega_arith))).trans (m4.mono (by omega_arith) (by omega_arith))

/-- The entry: the registers, the saves, the zeroed slots and the constants. -/
theorem ventry_ok {s : State} {base : Addr} (hb : s.gpr .x3 = base) (hw : (⟨base, 8192⟩ : Region) ∈ s.wr)
    (hn : base.toNat + 8192 ≤ 2 ^ 64) :
    WP isa ventry s fun t =>
      Scr t base ∧ BoundedEnv t.mem base ∧ Saved base s.gpr t.mem ∧ LrSaved base s.gpr t.mem ∧
      t.gpr .x20 = 0 ∧ Keeps [.x12, .x20, .x4] s t ∧ Outside base 0 8192 s.mem t.mem ∧
      E t.mem base 0 = 0 ∧ pt (E t.mem base) 8 9 10 = Spec.Ed448.basePoint ∧
      E t.mem base 11 = Spec.Ed448.d := by
  unfold ventry
  refine WP.seq (WP.mono (vhead_ok hb hw hn) fun a ⟨ha, a20, a4, sa, la, oa, ka⟩ => ?_)
  refine WP.seq (WP.mono (VG.Proof.X448.AArch64.zeroLoop_ok (z := .x20) (c := .x12) (by decide) (by decide) (by decide) (by decide) ha.x3 ha.wr a20 a4) fun b ⟨zb, ob, kb⟩ => ?_)
  simp only [List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (mask12_ok b) fun c ⟨c12, kc, mc⟩ => ?_
  have hsc : Scr c base := ⟨(kc.1 _ (by decide)).trans ((kb.1 _ (by decide)).trans ha.x3), c12,
    by rw [kc.2.2, kb.2.2]; exact ha.wr, hn⟩
  have zs : ∀ i : Fin 22, ∀ w < 8, word c.mem base (slot i.val + 8 * w) = 0 := fun i w hw => by
    have := i.isLt
    have hz := zb (16 * i.val + w) (by omega_arith)
    rwa [mc, show slot i.val + 8 * w = slot 0 + 8 * (16 * i.val + w) by simp only [slot]; omega_arith]
  refine WP.mono (vconsts_ok hsc zs) fun t ⟨bt, e0, pB, dt, ot, kt⟩ => ?_
  have obc : Outside base (slot 0) 2816 a.mem c.mem := by rw [mc]; exact ob
  refine ⟨hsc.of_keeps kt (by decide), bt, (sa.outside obc (by decide)).outside ot (by decide),
    (la.outside obc (by simp only [LRS, slot]; omega_arith)).outside ot (by simp only [LRS]; omega_arith),
    by rw [kt.1 _ (by decide), kc.1 _ (by decide), kb.1 _ (by decide)]; exact a20,
    ((ka.trans (kb.mono (by simp))).trans (kc.mono (by simp))).trans (kt.mono (by simp)), ?_, e0, pB, dt⟩
  exact ((oa.mono (by omega_arith) (by omega_arith)).trans (obc.mono (by simp only [slot]; omega_arith)
    (by simp only [slot]; omega_arith))).trans (ot.mono (by omega_arith) (by omega_arith))

end VG.Proof.Ed448.AArch64

end

end

/-!
# Ed448 verification on AArch64: the challenge copied

Untrusted: everything here is checked by Lean. The entry copies the
challenge's 57 bytes (at `x2`) to `KB` in the working space, in words
(`copyK_ok`), so that the windows read them at addresses from public
registers.
-/

@[expose] public section

namespace VG.Proof.Ed448.AArch64.Window

open VG VG.AArch64 VG.Impl.Ed448.AArch64
open VG.Proof.X448.AArch64 (Scr Keeps off word Outside ofs write1_eq writeW8_apply read1_eq read8_eq write8_eq
  word_write writeW_outside)

private theorem byte_rt : ∀ b : BitVec 8,
    BitVec.setWidth 8 (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 b))) = b := by decide +kernel

theorem ofs_off0' (base : Addr) {d : Nat} (h : d < 2 ^ 64) : ofs base (off base d) = d := by
  have := VG.Proof.X448.AArch64.ofs_off base (d := d) (i := 0) (by omega_using [h])
  simpa only [BitVec.add_zero, Nat.add_zero] using this

theorem copyByte_ok {s : State} {base p : Addr} (hs : Scr s base) (hp : s.gpr .x2 = p) {i : Nat} (hi : i < 57)
    (hr : InRegions (s.rd ++ s.wr) (p + BitVec.ofNat 64 i) 1) :
    WP isa (.block [.ldrb .x4 .x2 i, .strb .x4 .x3 (KB + i)]) s fun t =>
      t.mem = s.mem.writeW (off base (KB + i)) (s.mem (p + BitVec.ofNat 64 i)) ∧ Keeps [.x4] s t := by
  have w := hs.write (d := KB + i) (n := 1) (by simp only [KB]; omega_using [hi])
  have e1 : i % 1 = 0 ∧ i < 4096 := ⟨Nat.mod_one _, by omega_using [hi]⟩
  have e2 : (KB + i) % 1 = 0 ∧ KB + i < 4096 := ⟨Nat.mod_one _, by simp only [KB]; omega_using [hi]⟩
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, State.read, Size.bits, addr, e1, e2, and_self,
    hp, hs.x3, State.load, hr, read1_eq, RegUpd.gpr_write, RegUpd.mem_write, RegUpd.rd_write, RegUpd.wr_write,
    off, State.store, w, ite_true, ite_false, reduceCtorEq, Option.map_some, Option.bind_some,
    write1_eq, byte_rt, Option.some.injEq, exists_eq_left']
  refine ⟨trivial, (fun r hr => ?_), rfl, rfl⟩
  simp only [List.mem_singleton] at hr
  simp only [RegUpd.gpr_write, hr, ite_false]

theorem copyWord_ok {s : State} {base p : Addr} (hs : Scr s base) (hp : s.gpr .x2 = p) {i : Nat} (hi : i < 7)
    (hr : InRegions (s.rd ++ s.wr) (p + BitVec.ofNat 64 (8 * i)) 8) :
    WP isa (.block [.ldr .x .x4 .x2 (8 * i), .str .x .x4 .x3 (KB + 8 * i)]) s fun t =>
      t.mem = s.mem.writeW (off base (KB + 8 * i)) (s.mem.readW (p + BitVec.ofNat 64 (8 * i)) 64) ∧ Keeps [.x4] s t := by
  have w := hs.write (d := KB + 8 * i) (n := 8) (by simp only [KB]; omega_using [hi])
  have e1 : 8 * i % 8 = 0 ∧ 8 * i < 4096 * 8 := ⟨Nat.mul_mod_right _ _, by omega_using [hi]⟩
  have e2 : (KB + 8 * i) % 8 = 0 ∧ KB + 8 * i < 4096 * 8 := by simp only [KB]; omega_using [hi]
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, State.read, Size.bits, Size.bytes, addr, e1, e2, and_self,
    hp, hs.x3, State.load, hr, read8_eq, RegUpd.gpr_write, RegUpd.mem_write, RegUpd.rd_write, RegUpd.wr_write,
    off, State.store, w, ite_true, ite_false, reduceCtorEq, Option.map_some, Option.bind_some, BitVec.setWidth_eq,
    write8_eq, Option.some.injEq, exists_eq_left']
  refine ⟨trivial, (fun r hr => ?_), rfl, rfl⟩
  simp only [List.mem_singleton] at hr
  simp only [RegUpd.gpr_write, hr, ite_false]

private theorem copyWords_ok {s : State} {base p : Addr} (hs : Scr s base) (hp : s.gpr .x2 = p)
    (hr : ∀ i < 50, InRegions (s.rd ++ s.wr) (p + BitVec.ofNat 64 i) 8)
    (hfar : ∀ i < 57, 8192 ≤ ofs base (p + BitVec.ofNat 64 i)) :
    WP isa (.block ((List.range 7).flatMap fun i => [.ldr .x .x4 .x2 (8 * i), .str .x .x4 .x3 (KB + 8 * i)])) s fun t =>
      (∀ i < 7, word t.mem base (KB + 8 * i) = s.mem.readW (p + BitVec.ofNat 64 (8 * i)) 64) ∧
      Outside base KB 56 s.mem t.mem ∧ Keeps [.x4] s t := by
  let inv := fun k (t : State) =>
    (∀ i < k, word t.mem base (KB + 8 * i) = s.mem.readW (p + BitVec.ofNat 64 (8 * i)) 64) ∧
      Outside base KB 56 s.mem t.mem ∧ Keeps [.x4] s t
  refine wp_range_flatMap (M := isa) (N := 7) inv (fun k t hk ⟨t1, t2, kt⟩ => ?_) 7 (by decide) s
    ⟨fun i hi => absurd hi (Nat.not_lt_zero _), Outside.refl _ _ _ _, Keeps.refl _ _⟩
  refine WP.mono (copyWord_ok (hs.of_keeps kt (by decide)) ((kt.1 _ (by decide)).trans hp) hk
    (by rw [kt.2.1, kt.2.2]; exact hr _ (by omega_using [hk]))) fun u ⟨mu, ku⟩ => ⟨fun i hi => ?_, ?_, kt.trans ku⟩
  · have hsrc : t.mem.readW (p + BitVec.ofNat 64 (8 * k)) 64 = s.mem.readW (p + BitVec.ofNat 64 (8 * k)) 64 :=
      Mem.readW_congr fun j hj => by
        rw [Offset.add_add]
        exact t2 _ (Or.inr (by have := hfar (8 * k + j) (by omega_using [hk, hj]); simp only [KB]; omega_using [this]))
    rw [mu, word_write _ base (by simp only [KB]; omega_using [hk]) (by simp only [KB]; omega_using [hk, hi])]
    by_cases hik : i = k
    · rw [ite_eq_left hik, hsrc, hik]
    · rw [ite_eq_right hik]; exact t1 i (by omega_using [hi, hik])
  · rw [mu]
    exact t2.trans ((writeW_outside _ _ _ (by simp only [KB]; omega_using [hk])).mono (by omega_using [])
      (by omega_using [hk]))

/-- **The challenge copied** to `KB`: only those 57 bytes change. -/
theorem copyK_ok {s : State} {base p : Addr} (hs : Scr s base) (hp : s.gpr .x2 = p)
    (hr : ∀ i < 50, InRegions (s.rd ++ s.wr) (p + BitVec.ofNat 64 i) 8)
    (hfar : ∀ i < 57, 8192 ≤ ofs base (p + BitVec.ofNat 64 i)) :
    WP isa (.block copyK) s fun t =>
      (∀ i < 57, t.mem (off base (KB + i)) = s.mem (p + BitVec.ofNat 64 i)) ∧
      Outside base KB 57 s.mem t.mem ∧ Keeps [.x4] s t := by
  rw [copyK, WP.block_append_iff]
  refine WP.mono (copyWords_ok hs hp hr hfar) fun t ⟨t1, t2, kt⟩ => ?_
  refine WP.mono (copyByte_ok (hs.of_keeps kt (by decide)) ((kt.1 _ (by decide)).trans hp) (i := 56) (by decide)
    (by rw [kt.2.1, kt.2.2]; exact VG.Proof.X448.AArch64.inRegions_byte hr (by decide) (by decide)))
    fun u ⟨mu, ku⟩ => ⟨fun i hi => ?_, ?_, kt.trans ku⟩
  · rw [mu, writeW8_apply]
    by_cases hi6 : i = 56
    · subst hi6
      rw [ite_eq_left rfl]
      exact t2 _ (Or.inr (by have := hfar 56 (by decide); simp only [KB]; omega_using [this]))
    · rw [ite_eq_right (fun h => by
        have := congrArg (ofs base) h
        rw [ofs_off0' base (by simp only [KB]; omega_using [hi]), ofs_off0' base (by decide)] at this
        omega_using [hi6, this])]
      have h := congrArg (BitVec.extractLsb' (8 * (i % 8)) 8) (t1 (i / 8) (by omega_using [hi, hi6]))
      rw [word, ← read8_eq, ← read8_eq, Mem.extractLsb'_read _ _ (Nat.mod_lt _ (by decide)),
        Mem.extractLsb'_read _ _ (Nat.mod_lt _ (by decide)), off, Offset.add_add, Offset.add_add,
        Nat.add_assoc, Nat.div_add_mod] at h
      exact h
  · rw [mu]
    refine (t2.mono (Nat.le_refl _) (by decide)).trans fun x hx => ?_
    rw [writeW8_apply, ite_eq_right_iff.mpr]
    intro h; subst h
    rw [ofs_off0' base (by decide)] at hx
    simp only [KB] at hx
    omega_using [hx]

end VG.Proof.Ed448.AArch64.Window
