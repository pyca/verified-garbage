module

public import VerifiedGarbage.Proof.X448.AArch64.Fast.VSave
public import VerifiedGarbage.Proof.X448.AArch64.Weak.Env
public import VerifiedGarbage.Impl.X448.AArch64.Weak
public import VerifiedGarbage.Proof.Framework.AArch64.VecPreserved
import VerifiedGarbage.Proof.Framework.KernelRfl
public import VerifiedGarbage.Proof.Curve448.AArch64.Legacy
public import VerifiedGarbage.Proof.X448.AArch64.Freeze
public import VerifiedGarbage.Proof.X448.AArch64.FreezePrep
public import VerifiedGarbage.Proof.X448.AArch64.Finish
import VerifiedGarbage.Proof.Curve448.AArch64.Stage
import VerifiedGarbage.Proof.X448.AArch64.Fast.Env
import VerifiedGarbage.Proof.Curve448.AArch64.Fast.Sqr
import VerifiedGarbage.Proof.Curve448.AArch64.Neon.Value
import VerifiedGarbage.Proof.Ed448.Scalar
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.AArch64.LaneSave
import VerifiedGarbage.Proof.Framework.AArch64.Lit
import VerifiedGarbage.Proof.Framework.AArch64.Simd
import VerifiedGarbage.Proof.Framework.AArch64.SimdMem
import VerifiedGarbage.Proof.Framework.AArch64.SimdMem64
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.BitByte
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Pratt
import VerifiedGarbage.Proof.Framework.Range
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.X448.AArch64.BitWrite
import VerifiedGarbage.Proof.X448.AArch64.Bits
import VerifiedGarbage.Proof.X448.AArch64.Carry
import VerifiedGarbage.Proof.X448.AArch64.Copy
public import VerifiedGarbage.Proof.X448.AArch64.Setup
import VerifiedGarbage.Proof.X448.AArch64.Mul
import VerifiedGarbage.Proof.X448.AArch64.Iter
import VerifiedGarbage.Proof.X448.AArch64.Step
import VerifiedGarbage.Proof.X448.AArch64.Weak.Iter
import VerifiedGarbage.Proof.X448.Bytes
import VerifiedGarbage.Proof.X448.Wide.Pass
import VerifiedGarbage.Proof.X448.Wide.Fold
import VerifiedGarbage.Proof.X448.Wide.Pack
public import VerifiedGarbage.Proof.Framework.Semantics
public import VerifiedGarbage.TCB.AArch64.Isa
import VerifiedGarbage.Proof.X448.Limbs
import VerifiedGarbage.Proof.X448.AArch64.Swap
import VerifiedGarbage.Impl.X448.AArch64
import VerifiedGarbage.Proof.X448.AArch64.Mem
import Batteries.Logic
import VerifiedGarbage.Impl.X448.AArch64.Symmetric
import VerifiedGarbage.Proof.X448.Wide.Product
import VerifiedGarbage.Proof.X448.Wide.Word
import VerifiedGarbage.Proof.X448.Wide.Memory
public import VerifiedGarbage.Proof.X448.AArch64.Fast.Ladder
public import VerifiedGarbage.Proof.X448.AArch64.Fast.Chain
public import VerifiedGarbage.Proof.Ed448.AArch64.Point56.Call
public import VerifiedGarbage.Proof.Ed448.AArch64.Point56.MulSlots

/-! ### `X448.AArch64.Fast.Inv`, which this module and modules that import it used -/

section

/-!
# X448 on AArch64: inversion

Untrusted: everything here is checked by Lean. `z` (slot 2) copied to slot 12,
a call of `vg_gf448_r56_pow_p34` (`powCall_ok`) with the return address kept in a
lane of `v8` (`call_spec`), and the power squared twice and multiplied by `z` (a call of
`vg_gf448_r56_mul`, `mulCallKI`):
slot 21 ends as `z^(p-2)` (`invEnv_eval`), since `z^(p-2) = (z^((p-3)/4))^4 z`
(`invert_rootPow`). It keeps what the inlined chain did (`IKeep`).
-/

@[expose] public section

namespace VG.Proof.X448.AArch64.Fast

open VG VG.AArch64
open VG.Impl.X448.AArch64 (slot)
open VG.Proof.X448.AArch64 (Keeps Scr)
open VG.Proof.X448.AArch64.Weak (Index Env FieldOp applyOps opMul opCopy opSqn)
open VG.Proof.Ed448 (invert_rootPow)
open VG.Proof.Ed448.AArch64 (rootEnv rootEnv_eval rootEnv_keep)
open VG.Proof.Ed448.AArch64.Point56 (CKeep powCall_ok)

local notation "EV" => VG.Proof.X448.AArch64.Weak.E

/-- The call, with the return address kept in `v8`: the slots as after `root 12`. -/
theorem call_spec (base : Addr) : ISpec base Impl.X448.AArch64.Fast.powCallKeep rootEnv := by
  intro s hs hb
  rw [Impl.X448.AArch64.Fast.powCallKeep, WP.seq_iff]
  refine WP.mono (insOf_ok [(.x30, .v8, 0)] s (by decide) (by decide))
    fun t₁ ⟨g₁, m₁, r₁, w₁, _, l₁, _⟩ => ?_
  have hs₁ : Scr t₁ base := hs.of_keeps (rs := []) ⟨fun r _ => by rw [g₁], r₁, w₁⟩ (by decide)
  rw [WP.seq_iff]
  refine WP.mono (powCall_ok hs₁ (m₁ ▸ hb)) fun t ⟨ck, pb, pe, _⟩ => ?_
  refine WP.mono (umovOf_ok [(.x30, .v8, 0)] t (by decide) (by decide))
    fun u ⟨um, ur, uw, _, ul, uo⟩ => ?_
  have l30 : u.gpr .x30 = s.gpr .x30 := by
    rw [ul _ List.mem_cons_self, ← l₁ _ List.mem_cons_self]
    exact ck.v .v8 (by decide)
  refine ⟨⟨⟨fun r hr => ?_, by rw [ur, ck.regs.2.1, r₁], by rw [uw, ck.regs.2.2, w₁]⟩,
    by rw [um, ← m₁]; exact ck.mem⟩, by rw [um]; exact pb, by rw [um, pe, m₁]⟩
  by_cases h30 : r = .x30
  · rw [h30]; exact l30
  · rw [uo r (by simpa using h30), ck.regs.1 r fun h => hr ((List.mem_cons.mp h).resolve_left h30 |> List.mem_cons_of_mem _), g₁]

/-- The slots after the inversion. -/
def invEnv (e : Env) : Env :=
  applyOps [.mul 21 21 2] (opSqn 21 2 (rootEnv (applyOps [.copy 12 2] e)))

theorem invert_spec (base : Addr) : ISpec base Impl.X448.AArch64.Fast.invert invEnv := by
  have h : ISpec base _ _ :=
    (opsI base [.copy 12 2] (by simp [MulCopy])).seq <| (call_spec base).seq <|
      (VG.Proof.Ed448.AArch64.Point56.sqrCallKI base 21 (n := 2) (by decide) (by decide)).seq
        (VG.Proof.Ed448.AArch64.Point56.mulCallKI base 21 21 2 (by decide))
  exact h

theorem invEnv_eq (e : Env) :
    invEnv e = opMul 21 21 2 (opSqn 21 2 (rootEnv (opCopy 12 2 e))) := rfl

theorem invEnv_eval (e : Env) : invEnv e 21 = Proof.X448.invert (e 2) := by
  have h2 : rootEnv (opCopy 12 2 e) 2 = e 2 := by
    rw [rootEnv_keep _ 2 (by decide)]; rfl
  have h21 : rootEnv (opCopy 12 2 e) 21 = Proof.Ed448.rootPow (e 2) := by
    rw [rootEnv_eval]; rfl
  rw [invEnv_eq]
  simp only [opMul, opSqn, Fun.update_self, Fun.update_of_ne (show (2 : Index) ≠ 21 by decide),
    h2, h21]
  exact invert_rootPow (e 2)

theorem invEnv_keep (e : Env) (i : Index) (hi : i.val < 12) : invEnv e i = e i := by
  have h12 : i ≠ 12 := fun h => absurd hi (by rw [h]; decide)
  have h21 : i ≠ 21 := fun h => absurd hi (by rw [h]; decide)
  rw [invEnv_eq]
  simp only [opMul, opSqn, opCopy, Fun.update_of_ne h21, rootEnv_keep _ i (by omega_using [hi]),
    Fun.update_of_ne h12]

theorem invEnv_x2 (e : Env) : invEnv e 1 = e 1 := invEnv_keep e 1 (by decide)

theorem invert_ok {s : State} {base : Addr} (hs : Scr s base) (hb : BEnv s.mem base) :
    WP isa Impl.X448.AArch64.Fast.invert s fun t =>
      IKeep base s t ∧ BEnv t.mem base ∧ EV t.mem base = invEnv (EV s.mem base) :=
  invert_spec base s hs hb

end VG.Proof.X448.AArch64.Fast

end

end

/-!
# X448 on AArch64: setup, saving `x21`–`x28` and `v8`–`v15`

Untrusted: everything here is checked by Lean.
-/

@[expose] public section

namespace VG.Proof.X448.AArch64.Fast

open VG VG.AArch64
open VG.Impl.X448.AArch64 (ld st slot SWAP BITS ACC X1 X2 X3 Z3 decode setupHead zeroPass)
open VG.Impl.X448.AArch64.Fast (SAVE VSAVE saved save restore vsave)
open VG.Proof.X448.AArch64 (Keeps Scr word off Outside Outside2 limbs FieldMem ofs Slot Saved)
open VG.Proof.X448.AArch64.Weak (Index Env)
open VG.Proof.Curve448.AArch64.Fast (Mb Ib stw_ok)

local notation "EV" => VG.Proof.X448.AArch64.Weak.E

def setupRegs : List Reg := [.x4, .x5, .x6, .x7, .x20, .x12]

theorem saved_not_setup : ∀ k < 8, saved k ∉ setupRegs := by decide

/-- The chunks, as limbs of 56 bits. -/
theorem chunks_val (m : Mem) (p : Addr) (n : Nat) :
    VG.Proof.X448.Wide.valN (VG.Proof.X448.chunk m p) n = VG.Proof.X25519.leNum (Spec.X448.bytesAt m p (7 * n)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [VG.Proof.X448.Wide.valN_succ, ih, show 7 * (n + 1) = 7 * n + 7 by omega_using [], VG.Proof.X448.bytesAt_add,
      VG.Proof.X25519.leNum_append, VG.Proof.X448.length_bytesAt]
    congr 2
    rw [Nat.pow_mul]; rfl

theorem zeroRegs_ok (s : State) {base : Addr} (h3 : s.gpr .x3 = base) :
    WP isa (.block [.movz .x .x5 0 0, .addImm .x .x4 .x3 (slot 0)]) s fun t =>
      t.gpr .x5 = 0 ∧ t.gpr .x4 = off base (slot 0) ∧ t.mem = s.mem ∧ Keeps [.x4, .x5] s t := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, State.read, Size.bits, slot,
    Nat.reduceMul, Nat.reduceAdd, Nat.reduceLT, ite_true, BitVec.shiftLeft_zero, RegUpd.gpr_write, BitVec.setWidth_eq,
    reduceCtorEq, ite_false, h3, Option.some.injEq, exists_eq_left']
  refine ⟨rfl, trivial, rfl, (fun r hr => ?_), rfl, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  simp only [RegUpd.gpr_write, hr.1, hr.2, ite_false]

theorem one4_ok (s : State) :
    WP isa (.block [.movz .x .x4 1 0]) s fun t => t.gpr .x4 = 1 ∧ t.mem = s.mem ∧ Keeps [.x4] s t := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, Size.bits, Nat.reduceMul, Nat.reduceLT, ite_true,
    BitVec.shiftLeft_zero, RegUpd.gpr_write_self, BitVec.setWidth_eq, Option.some.injEq, exists_eq_left']
  refine ⟨rfl, rfl, (fun r hr => ?_), rfl, rfl⟩
  exact RegUpd.gpr_write_of_ne _ _ _ (by simpa using hr)

/-- The coordinate in slots 0 and 3, 1 in slots 1 and 4, and zero in every other slot. -/
theorem coord_ok {s : State} {base p : Addr} (hc : s.gpr .x3 = base)
    (hw : (⟨base, 8192⟩ : Region) ∈ s.wr) (hn : base.toNat + 8192 ≤ 2 ^ 64) (hp : s.gpr .x2 = p)
    (hr : ∀ j ≤ 48, InRegions (s.rd ++ s.wr) (off p j) 8)
    (hd : ∀ j < 56, 8192 ≤ ofs base (off p j)) :
    WP isa Impl.X448.AArch64.setup s fun t =>
      Scr t base ∧ (∀ i : Index, Bnd Mb t.mem base (slot i.val)) ∧ t.gpr .x20 = s.gpr .x0 ∧ Keeps setupRegs s t ∧
      Outside base 0 8192 s.mem t.mem ∧ Saved base s.gpr t.mem ∧
      EV t.mem base 0 = VG.Proof.X448.toFe (Spec.X448.decodeUCoordinate (Spec.X448.bytesAt s.mem p 56)) ∧
      EV t.mem base 1 = 1 ∧ EV t.mem base 2 = 0 ∧
      EV t.mem base 3 = EV t.mem base 0 ∧ EV t.mem base 4 = 1 ∧ word t.mem base SWAP = 0 := by
  unfold Impl.X448.AArch64.setup
  rw [WP.seq_iff, WP.block_append_iff]
  refine WP.mono (VG.Proof.X448.AArch64.setupHead_ok hc hw hn) fun a ⟨ha, a20, a2, asv, ao, ak⟩ => ?_
  refine WP.mono (zeroRegs_ok a ha.x3) fun b ⟨b5, b4, bm, bk⟩ => ?_
  have hb := ha.of_keeps bk (by decide)
  refine WP.seq (WP.mono (VG.Proof.X448.AArch64.zeroLoop_ok (z := .x5) (c := .x6) (by decide) (by decide) (by decide)
    (by decide) hb.x3 hb.wr b5 b4) fun c ⟨cz, co, ck⟩ => ?_)
  have hcs := hb.of_keeps ck (by decide)
  have kac : Keeps setupRegs s c := (ak.mono (by decide)).trans ((bk.mono (by decide)).trans (ck.mono (by decide)))
  rw [WP.block_append_iff]
  refine WP.mono (VG.Proof.X448.AArch64.decode_ok hcs ((kac.1 _ (by decide)).trans hp)
    (by rw [kac.2.1, kac.2.2]; exact hr) hd) fun d ⟨dx, dy, dm, dk⟩ => ?_
  have hds := hcs.of_keeps dk (by decide)
  rw [show ([st .x5 SWAP, .movz .x .x4 1 0, st .x4 X2, st .x4 Z3] : List Instr) =
    ([st .x5 SWAP] : List Instr) ++ (([.movz .x .x4 1 0] : List Instr) ++ (([st .x4 X2] : List Instr) ++
      ([st .x4 Z3] : List Instr))) from rfl, WP.block_append_iff]
  refine WP.mono (VG.Proof.X448.AArch64.store_ok hds (d := SWAP) (by decide) (by decide) .x5) fun e ⟨em, ek⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (one4_ok e) fun f ⟨f4, fm, fk⟩ => ?_
  have hfs := (hds.of_keeps ek (by decide)).of_keeps fk (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (VG.Proof.X448.AArch64.store_ok hfs (d := X2) (by decide) (by decide) .x4) fun g ⟨gm, gk⟩ => ?_
  refine WP.mono (VG.Proof.X448.AArch64.store_ok (hfs.of_keeps gk (by decide)) (d := Z3) (by decide) (by decide) .x4)
    fun t ⟨tm, tk⟩ => ?_
  have d5 : d.gpr .x5 = 0 := by rw [dk.1 _ (by decide), ck.1 _ (by decide)]; exact b5
  have g4 : g.gpr .x4 = 1 := by rw [gk.1 _ (by decide)]; exact f4
  rw [gm, g4, f4, fm, em, d5] at tm
  -- Every word of the slots.
  have hW : ∀ q, q + 8 ≤ 8192 → q % 8 = 0 → word t.mem base q =
      if q = Z3 then 1 else if q = X2 then 1 else if q = SWAP then 0 else word d.mem base q := by
    intro q h1 h2
    rw [tm, VG.Proof.X448.AArch64.word_write_aligned _ base (by decide) h1 (by decide) h2]
    split
    · rfl
    · rw [VG.Proof.X448.AArch64.word_write_aligned _ base (by decide) h1 (by decide) h2]
      split
      · rfl
      · rw [VG.Proof.X448.AArch64.word_write_aligned _ base (by decide) h1 (by decide) h2]
  have zero : ∀ i : Index, i ≠ 0 → i ≠ 3 → ∀ j < 8, word d.mem base (slot i.val + 8 * j) = 0 := by
    intro i h0 h3 j hj
    have hi := i.isLt
    have h0' : i.val ≠ 0 := fun e => h0 (Fin.ext e)
    have h3' : i.val ≠ 3 := fun e => h3 (Fin.ext e)
    rw [dm.word (by simp only [X1, slot]; omega_arith) (by simp only [X3, slot]; omega_arith) (by simp only [slot]; omega_arith)]
    have := cz (16 * i.val + j) (by omega_arith)
    rwa [show slot 0 + 8 * (16 * i.val + j) = slot i.val + 8 * j by simp only [slot]; omega_arith] at this
  have lim : ∀ i : Index, ∀ j < 8, limbs t.mem base (slot i.val) j =
      if i = 0 ∨ i = 3 then VG.Proof.X448.chunk c.mem p j else if (i = 1 ∨ i = 4) ∧ j = 0 then 1 else 0 := by
    intro i j hj
    have hi := i.isLt
    show (word t.mem base (slot i.val + 8 * j)).toNat = _
    rw [hW _ (by simp only [slot]; omega_arith) (by simp only [slot]; omega_arith)]
    by_cases h0 : i = 0
    · subst h0
      rw [ite_eq_right (by simp only [Z3, slot, Fin.val_zero]; omega_arith), ite_eq_right (by simp only [X2, slot, Fin.val_zero]; omega_arith),
        ite_eq_right (by simp only [SWAP, slot, Fin.val_zero]; omega_arith), ite_eq_left (Or.inl rfl)]
      exact dx j hj
    by_cases h3 : i = 3
    · subst h3
      rw [ite_eq_right (by show slot 3 + 8 * j ≠ Z3; simp only [Z3, slot]; omega_arith),
        ite_eq_right (by show slot 3 + 8 * j ≠ X2; simp only [X2, slot]; omega_arith),
        ite_eq_right (by show slot 3 + 8 * j ≠ SWAP; simp only [SWAP, slot]; omega_arith), ite_eq_left (Or.inr rfl)]
      exact dy j hj
    rw [zero i h0 h3 j hj, ite_eq_right (c := i = 0 ∨ i = 3) (fun h => h.elim h0 h3)]
    have e1 : slot i.val + 8 * j = X2 ↔ i = 1 ∧ j = 0 := by
      rw [Fin.ext_iff]; show _ ↔ i.val = 1 ∧ _; simp only [X2, slot]; omega_arith
    have e4 : slot i.val + 8 * j = Z3 ↔ i = 4 ∧ j = 0 := by
      rw [Fin.ext_iff]; show _ ↔ i.val = 4 ∧ _; simp only [Z3, slot]; omega_arith
    simp only [e1, e4]
    have eS : ¬ slot i.val + 8 * j = SWAP := by simp only [SWAP, slot]; omega_arith
    by_cases h4 : i = 4 ∧ j = 0
    · rw [ite_eq_left h4, ite_eq_left ⟨.inr h4.1, h4.2⟩]; rfl
    by_cases h1 : i = 1 ∧ j = 0
    · rw [ite_eq_right h4, ite_eq_left h1, ite_eq_left ⟨.inl h1.1, h1.2⟩]; rfl
    · rw [ite_eq_right h4, ite_eq_right h1, ite_self, ite_eq_right (fun h => h.1.elim (fun e => h1 ⟨e, h.2⟩)
        (fun e => h4 ⟨e, h.2⟩))]; rfl
  have byte : Spec.X448.bytesAt c.mem p 56 = Spec.X448.bytesAt s.mem p 56 := by
    apply List.map_congr_left
    intro j hj
    have h : 8192 ≤ ofs base (p + BitVec.ofNat 64 j) := hd j (List.mem_range.mp hj)
    rw [co _ (Or.inr (by simp only [slot]; omega_using [h])), bm, ao _ (Or.inr (by omega_using [h]))]
  have v0 : EV t.mem base 0 = VG.Proof.X448.toFe (VG.Proof.X25519.leNum (Spec.X448.bytesAt s.mem p 56)) := by
    rw [← byte, ← chunks_val c.mem p 8]
    exact congrArg VG.Proof.X448.toFe (VG.Proof.X448.Wide.valN_congr fun j hj => by
      rw [lim 0 j hj, ite_eq_left (Or.inl rfl)])
  have v1 : ∀ i : Index, i = 1 ∨ i = 4 → EV t.mem base i = 1 := fun i hi => by
    have : ∀ j < 8, limbs t.mem base (slot i.val) j = if j = 0 then 1 else 0 := fun j hj => by
      rw [lim i j hj, ite_eq_right (by rcases hi with rfl | rfl <;> decide)]
      simp only [hi, true_and]
    refine (congrArg VG.Proof.X448.toFe (VG.Proof.X448.Wide.valN_congr this)).trans ?_
    decide +kernel
  refine ⟨(hfs.of_keeps gk (by decide)).of_keeps tk (by decide), fun i j hj => ?_, ?_,
    kac.trans ((dk.mono (by decide)).trans ((ek.mono (by simp)).trans ((fk.mono (by decide)).trans
      ((gk.mono (by simp)).trans (tk.mono (by simp)))))), ?_, ?_, ?_, v1 1 (.inl rfl), ?_, ?_, v1 4 (.inr rfl), ?_⟩
  · rw [lim i j hj]
    split
    · exact Nat.lt_of_lt_of_le (VG.Proof.X448.chunk_lt c.mem p j) (by decide)
    · split <;> decide
  · rw [tk.1 _ (by decide), gk.1 _ (by decide), fk.1 _ (by decide), ek.1 _ (by decide), dk.1 _ (by decide),
      ck.1 _ (by decide), bk.1 _ (by decide)]
    exact a20
  · have hO : Outside base 0 8192 d.mem t.mem := by
      rw [tm]
      exact (((VG.Proof.X448.AArch64.writeW_outside _ base _ (d := SWAP) (by decide)).mono (by decide) (by decide)).trans
        ((VG.Proof.X448.AArch64.writeW_outside _ base _ (d := X2) (by decide)).mono (by decide) (by decide))).trans
        ((VG.Proof.X448.AArch64.writeW_outside _ base _ (d := Z3) (by decide)).mono (by decide) (by decide))
    refine (ao.mono (by decide) (by decide)).trans (?_ : Outside base 0 8192 a.mem c.mem) |>.trans
      (?_ : Outside base 0 8192 c.mem d.mem) |>.trans hO
    · rw [← bm]; exact co.mono (by decide) (by decide)
    · exact fun x h => dm x (by simp only [X1, slot]; omega_using [h]) (by simp only [X3, slot]; omega_using [h])
  · refine ⟨?_, ?_⟩
    · rw [hW _ (by decide) (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
        dm.word (by decide) (by decide) (by decide), co.word (by decide) (by decide), bm]
      exact asv.1
    · rw [hW _ (by decide) (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
        dm.word (by decide) (by decide) (by decide), co.word (by decide) (by decide), bm]
      exact asv.2
  · rw [VG.Proof.X448.decodeUCoordinate_eq (VG.Proof.X448.length_bytesAt _ _ _)]
    exact v0
  · refine (congrArg VG.Proof.X448.toFe (VG.Proof.X448.Wide.valN_congr (g := fun _ => 0) fun j hj => ?_)).trans ?_
    · rw [lim 2 j hj, ite_eq_right (by decide), ite_eq_right (by simp)]
    · decide +kernel
  · exact congrArg VG.Proof.X448.toFe (VG.Proof.X448.Wide.valN_congr fun j hj => by
      rw [lim 3 j hj, lim 0 j hj, ite_eq_left (Or.inr rfl), ite_eq_left (Or.inl rfl)])
  · rw [hW _ (by decide) (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]

theorem setup_ok {s : State} {base p : Addr} (hc : s.gpr .x3 = base)
    (hw : (⟨base, 8192⟩ : Region) ∈ s.wr) (hn : base.toNat + 8192 ≤ 2 ^ 64) (hp : s.gpr .x2 = p)
    (hr : ∀ j ≤ 48, InRegions (s.rd ++ s.wr) (off p j) 8)
    (hd : ∀ j < 56, 8192 ≤ ofs base (off p j)) :
    WP isa Impl.X448.AArch64.Fast.setup s fun t =>
      Scr t base ∧ BEnv t.mem base ∧ (∀ i : Index, Bnd Mb t.mem base (slot i.val)) ∧
      t.gpr .x20 = s.gpr .x0 ∧ Keeps setupRegs s t ∧
      Outside base 0 8192 s.mem t.mem ∧ Saved base s.gpr t.mem ∧ SavedX base s.gpr t.mem ∧
      EV t.mem base 0 = VG.Proof.X448.toFe (Spec.X448.decodeUCoordinate (Spec.X448.bytesAt s.mem p 56)) ∧
      EV t.mem base 1 = 1 ∧ EV t.mem base 2 = 0 ∧
      EV t.mem base 3 = EV t.mem base 0 ∧ EV t.mem base 4 = 1 ∧ word t.mem base SWAP = 0 ∧
      SavedV base s.v t.mem := by
  have hV : VSAVE = 4736 := rfl
  have hS : SAVE = 2880 := rfl
  rw [Impl.X448.AArch64.Fast.setup, WP.seq_iff]
  refine WP.mono (WP.preservedV (coord_ok hc hw hn hp hr hd) (by lit_decide))
    fun a ⟨⟨as, ab, ax, ak, ao, asv, a0, a1, a2, a3, a4, aw⟩, av⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (WP.preservedV (save_ok as) (by lit_decide)) fun u ⟨⟨uv, uO, ug, ur, uw⟩, uvv⟩ => ?_
  have us : Scr u base := VG.Proof.Curve448.AArch64.Neon.scr_of as ug uw
  refine WP.mono (vsave_ok us) fun t ⟨tv, tO, tg, tr, tw⟩ => ?_
  have sl : ∀ i : Index, ∀ j < 8, limbs t.mem base (slot i.val) j = limbs a.mem base (slot i.val) j := by
    intro i j hj
    have hi := i.isLt
    rw [tO.limbs (Or.inl (by simp only [slot]; omega_using [hV])) (by simp only [slot]; omega_using []) (by omega_using [hj]),
      uO.limbs (Or.inl (by simp only [slot]; omega_using [hS])) (by simp only [slot]; omega_using []) (by omega_using [hj])]
  have sm : Same base [] a.mem t.mem := fun i _ j hj => sl i j hj
  have red : ∀ i : Index, Bnd Mb t.mem base (slot i.val) := fun i => sm.bnd (by simp) (ab i)
  have gg : ∀ r, t.gpr r = a.gpr r := fun r => by rw [tg, ug]
  refine ⟨VG.Proof.Curve448.AArch64.Neon.scr_of us tg tw,
    fun i j hj => Nat.lt_of_lt_of_le (red i j hj) VG.Proof.Curve448.AArch64.Fast.Mb_le_Ib, red, (gg _).trans ax,
    ⟨fun r hr => (gg r).trans (ak.1 r hr), tr.trans (ur.trans ak.2.1), tw.trans (uw.trans ak.2.2)⟩,
    (ao.trans fun x hx => uO x (by omega_using [hS, hx])).trans fun x hx => tO x (by omega_using [hV, hx]),
    (asv.outside uO (by decide)).outside tO (by decide), ?_, by rw [sm.env (by simp)]; exact a0,
    by rw [sm.env (by simp)]; exact a1, by rw [sm.env (by simp)]; exact a2,
    by rw [sm.env (by simp), sm.env (by simp)]; exact a3, by rw [sm.env (by simp)]; exact a4,
    by rw [tO.word (Or.inl (by decide)) (by decide), uO.word (Or.inl (by decide)) (by decide)]; exact aw, fun k hk => ?_⟩
  · have hx : SavedX base s.gpr u.mem := fun k hk => by rw [uv k hk, ak.1 _ (saved_not_setup k hk)]
    exact hx.outside tO (by decide)
  · rw [tv k hk]
    have hm : VG.Impl.Curve448.AArch64.Neon.V (8 + k) ∈ preservedV := by
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 by omega_using [hk])
        with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [uvv _ hm, av _ hm]

end VG.Proof.X448.AArch64.Fast
