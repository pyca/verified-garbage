module

public import VerifiedGarbage.Proof.MlKem.Ntt
public import VerifiedGarbage.Impl.MlKem.PPC64LE.Ntt
public import VerifiedGarbage.Proof.MlKem.Arith
public import VerifiedGarbage.Proof.MlKem.PPC64LE.Common
public import VerifiedGarbage.TCB.PPC64LE.Target
import VerifiedGarbage.Proof.Framework.Range
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.PPC64LE.Step
import all Init.Data.Nat.Bitwise.Basic
import VerifiedGarbage.Proof.Framework.PPC64LE.Exec

/-!
# ML-KEM on PPC64LE: the tables and the saved registers

`table` stores a table of 128 `u32`s (`table_ok`), and the tables of the
code are those of the standard (`zetaTable_eq`, `gammaTable_eq`).
-/

@[expose] public section

namespace VG.Proof.MlKem.PPC64LE

open VG VG.PPC64LE VG.Impl.MlKem.PPC64LE
open VG.Spec.MlKem

/-! ## Values -/

theorem toNat_val64 (x : Zq) : (BitVec.ofNat 64 x.val).toNat = x.val := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := val_lt x; omega_using [this])]

/-! ## Tables -/

theorem zetaTable_eq : zetaTable = zetas := rfl

theorem gammaTable_eq : gammaTable = gammas := rfl

/-- After the first `k` entries of a table at `B`. -/
structure TabInv (T : List Nat) (B : Addr) (s₀ : State) (k : Nat) (s : State) : Prop where
  gpr : ∀ r, r ≠ .r12 → s.gpr r = s₀.gpr r
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr
  sp : s.sp = s₀.sp
  lr : s.lr = s₀.lr
  frame : Frame [⟨B, 512⟩] s₀.mem s.mem
  tab : ∀ j < k, s.mem.readW (B + BitVec.ofNat 64 (4 * j)) 32 = BitVec.ofNat 32 (T.getD j 0)

/-- `table T b` stores the table `T` at `b`. -/
theorem table_ok (T : List Nat) (hT : ∀ k < 128, T.getD k 0 < 2 ^ 15) {b : Reg} (hb : b ≠ .r12)
    (hb0 : b ≠ .r0) {s₀ : State} {B : Addr} (hB : s₀.gpr b = B)
    (hwr : ∀ k < 128, InRegions s₀.wr (B + BitVec.ofNat 64 (4 * k)) 4) :
    WP isa (.block (table T b)) s₀ (TabInv T B s₀ 128) := by
  refine wp_range_flatMap (M := isa) (TabInv T B s₀) (fun k s hk h => ?_) 128 (Nat.le_refl _) s₀
    ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl, Frame.refl _ _, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  have e : (s.write .r12 (BitVec.ofNat 64 (T.getD k 0))).gpr b + BitVec.ofNat 64 (4 * k) =
      B + BitVec.ofNat 64 (4 * k) := by
    simp only [State.write, hb, ite_false, h.gpr b hb, hB]
  refine WP.cons (exec_li (hT k hk)) (WP.cons (exec_store_w hb0 (show 4 * k < 2 ^ 15 by omega_using [hk])
    (by rw [e]; simp only [State.write]; rw [h.wr]; exact hwr k hk)) (wp_nil ?_))
  rw [e]
  have hv : ((s.write .r12 (BitVec.ofNat 64 (T.getD k 0))).gpr .r12).setWidth 32 =
      BitVec.ofNat 32 (T.getD k 0) :=
    setWidth32_ofNat (by simp only [State.write, ite_true, BitVec.toNat_ofNat]
                         exact Nat.mod_eq_of_lt (by have := hT k hk; omega_using [this])) (by have := hT k hk; omega_using [this])
  refine ⟨fun r hr => ?_, h.rd, h.wr, h.sp, h.lr, ?_, fun j hj => ?_⟩
  · simp only [State.write, hr, ite_false]; exact h.gpr r hr
  · exact h.frame.writeW (List.mem_singleton_self _) _ (Offset.contains_base _ (by omega_using [hk]) (by omega_using [hk]))
  · simp only [State.write] at hv ⊢
    rw [hv]
    by_cases ej : j = k
    · subst ej; exact Mem.readW_writeW_self32 _ _ _
    · rw [Mem.readW_writeW_sep (Offset.sep _ (by omega_using [ej]) (by omega_using [hk, hj]) (by omega_using [hk])) (by decide)]
      exact h.tab j (by omega_using [hj, ej])

/-! ## Saved registers -/

/-- The preserved registers the functions never write. -/
def kept : List Reg := [.r2, .r16, .r17, .r18, .r19, .r20, .r21, .r22, .r23, .r24, .r25, .r26, .r27,
  .r28, .r29, .r30, .r31]

/-- Our caller's `r14` and `r15`, from `g`, saved at `A`. -/
def Saved (m : Mem) (A : Addr) (g : Reg → BitVec 64) : Prop :=
  m.readW A 64 = g .r14 ∧ m.readW (A + BitVec.ofNat 64 8) 64 = g .r15

/-- `saveRegs b off` stores `r14` and `r15` at `A = b + off`. -/
theorem save_ok {s : State} {b : Reg} (hb : b ≠ .r0) {off : Nat} (ho : off + 8 < 2 ^ 15) (ho4 : off % 4 = 0)
    {A : Addr} (hA : s.gpr b + BitVec.ofNat 64 off = A) (hw0 : InRegions s.wr A 8)
    (hw8 : InRegions s.wr (A + BitVec.ofNat 64 8) 8) :
    WP isa (.block (saveRegs b off)) s fun s' => s'.gpr = s.gpr ∧ s'.lr = s.lr ∧ s'.sp = s.sp ∧
      s'.rd = s.rd ∧ s'.wr = s.wr ∧
      s'.mem = (s.mem.writeW A (s.gpr .r14)).writeW (A + BitVec.ofNat 64 8) (s.gpr .r15) := by
  have e8 : s.gpr b + BitVec.ofNat 64 (off + 8) = A + BitVec.ofNat 64 8 := by
    rw [← hA, BitVec.add_assoc, ← BitVec.ofNat_add]
  refine WP.cons (exec_store_d hb ⟨by omega_using [ho], ho4⟩ (by rw [hA]; exact hw0)) ?_
  refine WP.cons (exec_store_d hb ⟨ho, by omega_using [ho4]⟩ (by show InRegions s.wr _ 8; rw [e8]; exact hw8)) (wp_nil ?_)
  show s.gpr = s.gpr ∧ s.lr = s.lr ∧ s.sp = s.sp ∧ s.rd = s.rd ∧ s.wr = s.wr ∧
    (s.mem.writeW (s.gpr b + BitVec.ofNat 64 off) (s.gpr .r14)).writeW (s.gpr b + BitVec.ofNat 64 (off + 8))
      (s.gpr .r15) = _
  rw [hA, e8]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end VG.Proof.MlKem.PPC64LE
