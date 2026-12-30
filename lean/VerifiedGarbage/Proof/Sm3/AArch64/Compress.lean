module

import VerifiedGarbage.Proof.Framework.AArch64.VecPreserved
import VerifiedGarbage.Proof.Framework.AArch64.Taint
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
public import VerifiedGarbage.Proof.Sm3.Spec
public import VerifiedGarbage.Impl.Sm3.AArch64
import VerifiedGarbage.Proof.Framework.Offset
public import VerifiedGarbage.Proof.Sm3.StateMem
public import VerifiedGarbage.Proof.Sm3.AArch64.Contract
public import VerifiedGarbage.TCB.AArch64.Target
public import VerifiedGarbage.Proof.Framework.Semantics
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Sm3.AArch64.Lit
import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.Framework.AArch64.VecPreserved
meta import VerifiedGarbage.Proof.Framework.AArch64.Taint
meta import VerifiedGarbage.Proof.Framework.AArch64.Exec
meta import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
meta import VerifiedGarbage.Proof.Sm3.Spec
meta import VerifiedGarbage.Impl.Sm3.AArch64
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Sm3.StateMem
meta import VerifiedGarbage.Proof.Sm3.AArch64.Contract
meta import VerifiedGarbage.TCB.AArch64.Target
meta import VerifiedGarbage.Proof.Framework.Semantics
meta import VerifiedGarbage.Proof.Framework.AddrArith
meta import VerifiedGarbage.Proof.Sm3.AArch64.Lit
meta import VerifiedGarbage.Proof.Framework.RegionsSub

/-!
# SM3 compression function on AArch64: the message expansion and the iterations
-/

@[expose] public section

namespace VG.Proof.Sm3.AArch64

open VG VG.AArch64 VG.Impl.Sm3.AArch64
open VG.Spec.Sm3 (HashValue Word Block W p0 p1 ff gg)

/-- The registers `v` are in the registers of iteration `t`. -/
def Vars (t : Nat) (s : State) (v : HashValue) : Prop :=
  s.gpr (var t 0) = v[0].setWidth 64 ∧ s.gpr (var t 1) = v[1].setWidth 64 ∧
  s.gpr (var t 2) = v[2].setWidth 64 ∧ s.gpr (var t 3) = v[3].setWidth 64 ∧
  s.gpr (var t 4) = v[4].setWidth 64 ∧ s.gpr (var t 5) = v[5].setWidth 64 ∧
  s.gpr (var t 6) = v[6].setWidth 64 ∧ s.gpr (var t 7) = v[7].setWidth 64

/-- The pointers, the count and the registers the ABI requires us to
preserve: never written by the iterations. -/
def pubRegs : List Reg := [.x0, .x1, .x2, .x3, .x17, .x19, .x20, .x21, .x22, .x23, .x24, .x25,
  .x26, .x27, .x28, .x30]

/-- `A … D` move one register along each iteration, and so do `E … H`:
the new `A` and `E` are written over `D` and `H`. -/
theorem var_succ (t : Nat) :
    var (t + 1) 0 = var t 3 ∧ var (t + 1) 1 = var t 0 ∧ var (t + 1) 2 = var t 1 ∧
    var (t + 1) 3 = var t 2 ∧ var (t + 1) 4 = var t 7 ∧ var (t + 1) 5 = var t 4 ∧
    var (t + 1) 6 = var t 5 ∧ var (t + 1) 7 = var t 6 := by
  simp only [var]
  rw [show (t + 1) % 4 = (t % 4 + 1) % 4 by omega_using []]
  have := Nat.mod_lt t (show 4 > 0 by decide)
  generalize t % 4 = c at *
  revert this; revert c; decide

/-! The registers an iteration reads are not those it writes after them
(`T0 … T3`, `B`, `D`, `F`, `H`). In parts: `decide` cannot synthesize the
instance of one long conjunction. -/

theorem round_ne0 (t : Nat) :
    ¬var t 0 = .x12 ∧ ¬var t 0 = .x13 ∧ ¬var t 0 = .x14 ∧ ¬var t 0 = .x15 ∧
      ¬var t 1 = .x12 ∧ ¬var t 1 = .x13 ∧ ¬var t 1 = .x14 ∧ ¬var t 1 = .x15 ∧
      ¬var t 2 = .x12 ∧ ¬var t 2 = .x13 ∧ ¬var t 2 = .x14 ∧ ¬var t 2 = .x15 := by
  simp only [var]
  have := Nat.mod_lt t (show 4 > 0 by decide)
  generalize t % 4 = c at *
  revert this; revert c; decide

theorem round_ne1 (t : Nat) :
    ¬var t 3 = .x12 ∧ ¬var t 3 = .x13 ∧ ¬var t 3 = .x14 ∧ ¬var t 3 = .x15 ∧
      ¬var t 4 = .x12 ∧ ¬var t 4 = .x13 ∧ ¬var t 4 = .x14 ∧ ¬var t 4 = .x15 ∧
      ¬var t 5 = .x12 ∧ ¬var t 5 = .x13 ∧ ¬var t 5 = .x14 ∧ ¬var t 5 = .x15 := by
  simp only [var]
  have := Nat.mod_lt t (show 4 > 0 by decide)
  generalize t % 4 = c at *
  revert this; revert c; decide

theorem round_ne2 (t : Nat) :
    ¬var t 6 = .x12 ∧ ¬var t 6 = .x13 ∧ ¬var t 6 = .x14 ∧ ¬var t 6 = .x15 ∧
      ¬var t 7 = .x12 ∧ ¬var t 7 = .x13 ∧ ¬var t 7 = .x14 ∧ ¬var t 7 = .x15 ∧
      ¬Reg.x12 = var t 1 ∧ ¬Reg.x12 = var t 3 ∧ ¬Reg.x12 = var t 5 ∧ ¬Reg.x12 = var t 7 := by
  simp only [var]
  have := Nat.mod_lt t (show 4 > 0 by decide)
  generalize t % 4 = c at *
  revert this; revert c; decide

theorem round_ne3 (t : Nat) :
    ¬Reg.x13 = var t 1 ∧ ¬Reg.x13 = var t 3 ∧ ¬Reg.x13 = var t 5 ∧ ¬Reg.x13 = var t 7 ∧
      ¬Reg.x14 = var t 1 ∧ ¬Reg.x14 = var t 3 ∧ ¬Reg.x14 = var t 5 ∧ ¬Reg.x14 = var t 7 ∧
      ¬Reg.x15 = var t 1 ∧ ¬Reg.x15 = var t 3 ∧ ¬Reg.x15 = var t 5 ∧ ¬Reg.x15 = var t 7 := by
  simp only [var]
  have := Nat.mod_lt t (show 4 > 0 by decide)
  generalize t % 4 = c at *
  revert this; revert c; decide

theorem round_ne4 (t : Nat) :
    ¬Reg.x3 = var t 1 ∧ ¬Reg.x3 = var t 3 ∧ ¬Reg.x3 = var t 5 ∧ ¬Reg.x3 = var t 7 ∧
      ¬var t 0 = var t 1 ∧ ¬var t 0 = var t 3 ∧ ¬var t 0 = var t 5 ∧ ¬var t 0 = var t 7 ∧
      ¬var t 1 = var t 3 ∧ ¬var t 1 = var t 5 ∧ ¬var t 1 = var t 7 ∧ ¬var t 2 = var t 1 := by
  simp only [var]
  have := Nat.mod_lt t (show 4 > 0 by decide)
  generalize t % 4 = c at *
  revert this; revert c; decide

theorem round_ne5 (t : Nat) :
    ¬var t 2 = var t 3 ∧ ¬var t 2 = var t 5 ∧ ¬var t 2 = var t 7 ∧ ¬var t 3 = var t 1 ∧
      ¬var t 3 = var t 5 ∧ ¬var t 3 = var t 7 ∧ ¬var t 4 = var t 1 ∧ ¬var t 4 = var t 3 ∧
      ¬var t 4 = var t 5 ∧ ¬var t 4 = var t 7 ∧ ¬var t 5 = var t 1 ∧ ¬var t 5 = var t 3 := by
  simp only [var]
  have := Nat.mod_lt t (show 4 > 0 by decide)
  generalize t % 4 = c at *
  revert this; revert c; decide

theorem round_ne6 (t : Nat) :
    ¬var t 5 = var t 7 ∧ ¬var t 6 = var t 1 ∧ ¬var t 6 = var t 3 ∧ ¬var t 6 = var t 5 ∧
      ¬var t 6 = var t 7 ∧ ¬var t 7 = var t 1 ∧ ¬var t 7 = var t 3 ∧ ¬var t 7 = var t 5 := by
  simp only [var]
  have := Nat.mod_lt t (show 4 > 0 by decide)
  generalize t % 4 = c at *
  revert this; revert c; decide

/-- The constant's register is none of the working registers. -/
theorem k_ne (t : Nat) :
    (¬var t 0 = .x16 ∧ ¬var t 1 = .x16 ∧ ¬var t 2 = .x16 ∧ ¬var t 3 = .x16 ∧
      ¬var t 4 = .x16 ∧ ¬var t 5 = .x16 ∧ ¬var t 6 = .x16 ∧ ¬var t 7 = .x16) ∧
    ¬.x16 = var t 1 ∧ ¬.x16 = var t 3 ∧ ¬.x16 = var t 5 ∧ ¬.x16 = var t 7 := by
  simp only [var]
  have := Nat.mod_lt t (show 4 > 0 by omega_using [])
  generalize t % 4 = c at *
  revert this; revert c; decide

/-- The registers the iterations keep are none of those an iteration writes. -/
theorem pub_ne (t : Nat) :
    ∀ r ∈ pubRegs, ¬r = .x12 ∧ ¬r = .x13 ∧ ¬r = .x14 ∧ ¬r = .x15 ∧ ¬r = .x16 ∧
      ¬r = var t 1 ∧ ¬r = var t 3 ∧ ¬r = var t 5 ∧ ¬r = var t 7 := by
  simp only [var]
  have := Nat.mod_lt t (show 4 > 0 by omega_using [])
  generalize t % 4 = c at *
  revert this; revert c; decide

/-- `movz` of the low half then `movk` of the high half (`movz_movk`, with
the mask a literal, as `exec_movk_w` leaves it). -/
theorem movzk (x : BitVec 32) :
    (x.extractLsb' 0 16).setWidth 32 &&& (65535 : BitVec 32) ||| (x.extractLsb' 16 16).setWidth 32 <<< 16 = x :=
  movz_movk x

theorem slot_ok (j : Nat) : slot j % 4 = 0 ∧ slot j < 16384 := by
  simp only [slot]; omega_using []

/-- The address of `W[j mod 16]`. -/
abbrev slotAddr (scr : Addr) (j : Nat) : Addr := scr + BitVec.ofNat 64 (slot j)

set_option linter.unusedSimpArgs false in
/-- The symbolic execution of an iteration, of either shape (`t < 16` or not; one tactic for
both, written once, not as a macro, whose definition costs a second to elaborate; some simp arguments are
for one shape only): for any
registers `A … H` (which `round_ne0 … round_ne6` say are different where it matters), with the
register writes kept folded (`VG.AArch64.RegUpd`). -/
theorem round_ok (t : Nat) (s : State) (v : HashValue) (w w₄ : Word) (scr : Addr)
    (hv : Vars t s v) (hrcx : s.gpr .x3 = scr)
    (hin : InRegions (s.rd ++ s.wr) (slotAddr scr t) 4)
    (hin₄ : InRegions (s.rd ++ s.wr) (slotAddr scr (t + 4)) 4)
    (hw : s.mem.readW (slotAddr scr t) 32 = w) (hw₄ : s.mem.readW (slotAddr scr (t + 4)) 32 = w₄)
    (hk : s.gpr K = (tj t).setWidth 64) :
    WP isa (.block (round t)) s fun s' =>
      Vars (t + 1) s' (roundW v t w w₄) ∧ s'.gpr K = ((tj t).rotateRight 31).setWidth 64 ∧
      s'.mem = s.mem ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧ ∀ r ∈ pubRegs, s'.gpr r = s.gpr r := by
  by_cases ht : t < 16 <;> (
    obtain ⟨n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11⟩ := round_ne0 t
    obtain ⟨n12, n13, n14, n15, n16, n17, n18, n19, n20, n21, n22, n23⟩ := round_ne1 t
    obtain ⟨n24, n25, n26, n27, n28, n29, n30, n31, n32, n33, n34, n35⟩ := round_ne2 t
    obtain ⟨n36, n37, n38, n39, n40, n41, n42, n43, n44, n45, n46, n47⟩ := round_ne3 t
    obtain ⟨n48, n49, n50, n51, n52, n53, n54, n55, n56, n57, n58, n59⟩ := round_ne4 t
    obtain ⟨n60, n61, n62, n63, n64, n65, n66, n67, n68, n69, n70, n71⟩ := round_ne5 t
    obtain ⟨n72, n73, n74, n75, n76, n77, n78, n79⟩ := round_ne6 t
    obtain ⟨⟨k0, k1, k2, k3, k4, k5, k6, k7⟩, k8, k9, k10, k11⟩ := k_ne t
    have hp := pub_ne t
    rw [K] at hk
    obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := var_succ t
    simp only [Vars, e0, e1, e2, e3, e4, e5, e6, e7] at hv ⊢
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := hv
    simp only [slotAddr] at hin hin₄ hw hw₄
    apply WP.of_runBlock
    simp only [Impl.Sm3.AArch64.round, ht, ite_true, ite_false, List.cons_append, List.nil_append]
    generalize var t 0 = a at *
    generalize var t 1 = b at *
    generalize var t 2 = c at *
    generalize var t 3 = d at *
    generalize var t 4 = e at *
    generalize var t 5 = f at *
    generalize var t 6 = g at *
    generalize var t 7 = h at *
    simp only [T0, T1, T2, T3, K, runBlock_cons, runStep_some, runBlock_nil, exec_ldr_w (slot_ok _),
      exec_add, exec_logic, exec_ror_w, isa, State.read, Size.bits,
      RegUpd.gpr_write_self, RegUpd.gpr_write_of_ne, RegUpd.mem_write, RegUpd.rd_write,
      RegUpd.wr_write, ite_true, Nat.reduceLT, Nat.reduceLeDiff, Nat.reduceMul, not_false_eq_true,
      reduceCtorEq, hrcx, hin, hin₄, hw, hw₄,
      n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19, n20, n21, n22, n23, n24, n25, n26, n27, n28, n29, n30, n31, n32, n33, n34, n35, n36, n37, n38, n39, n40, n41, n42, n43, n44, n45, n46, n47, n48, n49, n50, n51, n52, n53, n54, n55, n56, n57, n58, n59, n60, n61, n62, n63, n64, n65, n66, n67, n68, n69, n70, n71, n72, n73, n74, n75, n76, n77, n78, n79,
      k0, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, hk,
      h0, h1, h2, h3, h4, h5, h6, h7,
      BitVec.setWidth_setWidth_of_le, BitVec.setWidth_eq, Option.some.injEq, exists_eq_left']
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, trivial, trivial, trivial, trivial, fun r hr => ?_⟩
    rotate_right
    · obtain ⟨p₁, p₂, p₃, p₄, p₀, p₅, p₆, p₇, p₈⟩ := hp r hr
      simp only [RegUpd.gpr_write_of_ne, p₀, p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈, not_false_eq_true]
    all_goals
      refine congrArg (BitVec.setWidth 64) ?_
      simp only [roundW_0, roundW_1, roundW_2, roundW_3, roundW_4, roundW_5, roundW_6, roundW_7,
        Spec.Sm3.ff, Spec.Sm3.gg, ht, ite_true, ite_false, maj_eq, ch_eq, tj, rotl9,
        rotl12, rotl7, rotl19] <;>
      first | exact tt1_eq _ _ _ _ _ | exact tt2_eq _ _ _ _)

theorem expand_ok (i : Nat) (s : State) (M : Block) (bp scr : Addr)
    (hx1 : s.gpr .x1 = bp) (hx3 : s.gpr .x3 = scr)
    (hin : ∀ j, InRegions (s.rd ++ s.wr) (slotAddr scr j) 4)
    (hout : ∀ j, InRegions s.wr (slotAddr scr j) 4)
    (hbin : i < 16 → InRegions (s.rd ++ s.wr) (bp + BitVec.ofNat 64 (4 * i)) 4)
    (hblk : i < 16 → rev32 (s.mem.readW (bp + BitVec.ofNat 64 (4 * i)) 32) = W M i)
    (hwin : 16 ≤ i → ∀ j, j < i → i ≤ j + 16 → s.mem.readW (slotAddr scr j) 32 = W M j) :
    WP isa (.block (expand i)) s fun s' =>
      s'.mem = s.mem.writeW (slotAddr scr i) (W M i) ∧
      s'.rd = s.rd ∧ s'.wr = s.wr ∧
      ∀ r, r ≠ T0 → r ≠ T1 → r ≠ T2 → r ≠ T3 → s'.gpr r = s.gpr r := by
  simp only [slotAddr] at hin hout hwin ⊢
  apply WP.of_runBlock
  by_cases hi : i < 16
  · have hi' := hbin hi
    have hb := hblk hi
    have ho : 4 * i % 4 = 0 ∧ 4 * i < 16384 := by omega_using [hi]
    simp only [Impl.Sm3.AArch64.expand, hi, ite_true, T0]
    simp only [runBlock_cons, runStep_some,
      runBlock_nil, exec_ldr_w ho, exec_str_w (slot_ok _),
      exec_rev32, isa, State.read, Size.bits, RegUpd.gpr_write_self, RegUpd.gpr_write_of_ne,
      RegUpd.mem_write, RegUpd.rd_write,
      RegUpd.wr_write, not_false_eq_true, reduceCtorEq,
      Nat.reduceLeDiff, hx1, hx3, hi', hout,
      BitVec.setWidth_setWidth_of_le, BitVec.setWidth_eq, hb,
      Option.some.injEq, exists_eq_left']
    refine ⟨trivial, trivial, trivial, fun r h0 _ _ _ => ?_⟩
    simp only [RegUpd.gpr_write_of_ne, h0, not_false_eq_true]
  · have hw := hwin (by omega_using [hi])
    have e16 := hw (i - 16) (by omega_using [hi]) (by omega_using [])
    have e9 := hw (i - 9) (by omega_using [hi]) (by omega_using [])
    have e3 := hw (i - 3) (by omega_using [hi]) (by omega_using [])
    have e13 := hw (i - 13) (by omega_using [hi]) (by omega_using [])
    have e6 := hw (i - 6) (by omega_using [hi]) (by omega_using [])
    rw [show slot (i - 16) = slot i by simp only [slot]; omega_using [hi]] at e16
    rw [show slot (i - 9) = slot (i + 7) by simp only [slot]; omega_using [hi]] at e9
    rw [show slot (i - 3) = slot (i + 13) by simp only [slot]; omega_using [hi]] at e3
    rw [show slot (i - 13) = slot (i + 3) by simp only [slot]; omega_using [hi]] at e13
    rw [show slot (i - 6) = slot (i + 10) by simp only [slot]; omega_using [hi]] at e6
    simp only [Impl.Sm3.AArch64.expand, hi, ite_false, T0, T1, T2]
    simp only [runBlock_cons, runStep_some,
      runBlock_nil, exec_ldr_w (slot_ok _),
      exec_str_w (slot_ok _), exec_logic, exec_ror_w, isa, State.read,
      Size.bits, RegUpd.gpr_write_self, RegUpd.gpr_write_of_ne, RegUpd.mem_write, RegUpd.rd_write,
      RegUpd.wr_write, Nat.reduceLT, Nat.reduceLeDiff, not_false_eq_true, reduceCtorEq, hx3, hin,
      hout, BitVec.setWidth_setWidth_of_le,
      BitVec.setWidth_eq, e16, e9, e3, e13, e6, Option.some.injEq, exists_eq_left']
    have hW := W_ge M (j := i) (by omega_using [hi])
    rw [Spec.Sm3.p1, rotl15 (W M (i - 3)), rotl7, rotl15, rotl23] at hW
    refine ⟨by rw [hW], trivial, trivial, fun r h0 h1 h2 _ => ?_⟩
    simp only [RegUpd.gpr_write_of_ne, h0, h1, h2, not_false_eq_true]

/-! ## The 64 iterations -/

theorem getD_mem (l : List Reg) (n : Nat) (h : Reg.x4 ∈ l) : l.getD n .x4 ∈ l := by
  unfold List.getD
  cases hn : l[n]?
  · exact h
  · exact List.mem_of_getElem? hn

theorem var_mem (t k : Nat) : var t k ∈ group₁ ++ group₂ := by
  unfold var
  split
  · exact List.mem_append_left _ (getD_mem _ _ (by decide))
  · refine List.mem_append_right _ ?_
    unfold List.getD
    cases hn : group₂[(k + 4 - t % 4) % 4]?
    · have := Nat.mod_lt (k + 4 - t % 4) (show 4 > 0 by decide)
      simp [group₂] at hn; omega
    · exact List.mem_of_getElem? hn

theorem work_ne' : ∀ r ∈ group₁ ++ group₂, r ≠ T0 ∧ r ≠ T1 ∧ r ≠ T2 ∧ r ≠ T3 := by decide

theorem work_ne {r : Reg} (h : r ∈ group₁ ++ group₂) : r ≠ T0 ∧ r ≠ T1 ∧ r ≠ T2 ∧ r ≠ T3 :=
  work_ne' r h

theorem pubRegs_ne' : ∀ r ∈ pubRegs, r ≠ T0 ∧ r ≠ T1 ∧ r ≠ T2 ∧ r ≠ T3 := by decide

theorem pubRegs_ne {r : Reg} (h : r ∈ pubRegs) : r ≠ T0 ∧ r ≠ T1 ∧ r ≠ T2 ∧ r ≠ T3 :=
  pubRegs_ne' r h

/-- The window `⟨scr, 64⟩`. -/
abbrev winRegion (scr : Addr) : Region := ⟨scr, 64⟩

theorem win_contains (scr : Addr) (j : Nat) : (winRegion scr).Contains (slotAddr scr j) 4 := by
  simp only [Region.Contains, slotAddr, slot]
  have : j % 16 < 16 := Nat.mod_lt _ (by omega_using [])
  generalize j % 16 = p at *
  rw [Offset.add_sub_cancel_left]
  simp only [BitVec.toNat_ofNat]
  omega_using [this]

theorem slot_sep (scr : Addr) {i j : Nat} (h : i % 16 ≠ j % 16) :
    Mem.Sep (slotAddr scr i) 4 (slotAddr scr j) 4 := by
  simp only [slotAddr, slot]
  exact Offset.sep _ (by omega_using [h]) (by omega_using []) (by omega_using [])

/-- What holds during the iterations, relative to the state `sB` at their
start: the registers `V` are those of iteration `t`, and the window holds
`W_j` for the 16 words `j` before `i`. -/
structure Inv (V : HashValue) (M : Block) (scr : Addr) (sB : State) (t i : Nat) (s : State) : Prop where
  vars : Vars t s V
  pub : ∀ r ∈ pubRegs, s.gpr r = sB.gpr r
  rd : s.rd = sB.rd
  wr : s.wr = sB.wr
  frame : Frame [winRegion scr] sB.mem s.mem
  win : ∀ j < i, i ≤ j + 16 → s.mem.readW (slotAddr scr j) 32 = W M j

/-- The constant of iteration `t`, from the first iterations' (`b` false) or
the later ones' `T_j`. -/
def kAt (b : Bool) (t : Nat) : Word :=
  (if b then 0x7a879d8a else 0x79cc4519 : Word).rotateLeft (t % 32)

theorem kAt_first {t : Nat} (h : t < 16) : kAt false t = tj t := by
  simp only [kAt, tj, Spec.Sm3.T, h, ite_true, Bool.false_eq_true, ite_false]

theorem kAt_later {t : Nat} (h : 16 ≤ t) : kAt true t = tj t := by
  simp only [kAt, tj, Spec.Sm3.T, show ¬t < 16 by omega_using [h], ite_true, ite_false]

theorem kAt_succ (b : Bool) (t : Nat) : (kAt b t).rotateRight 31 = kAt b (t + 1) := by
  simp only [kAt]
  rw [show (t + 1) % 32 = (t % 32 + 1) % 32 by omega_using []]
  have := Nat.mod_lt t (show 32 > 0 by decide)
  generalize t % 32 = c at *
  revert this; revert c; cases b <;> decide +kernel

/-- After iteration `t`, the window holds `W_{t-12} … W_{t+3}`, and `K` the
next constant. -/
structure RInv (H : HashValue) (M : Block) (scr : Addr) (sB : State) (b : Bool) (t : Nat) (s : State) :
    Prop where
  inv : Inv (Spec.Sm3.rounds H M t) M scr sB t (t + 4) s
  k : s.gpr K = (kAt b t).setWidth 64

section
variable {H : HashValue} {M : Block} {scr : Addr} {sB : State}

theorem expand_inv (hx3 : sB.gpr .x3 = scr)
    (hin : ∀ j, InRegions (sB.rd ++ sB.wr) (slotAddr scr j) 4)
    (hout : ∀ j, InRegions sB.wr (slotAddr scr j) 4) {i : Nat}
    (hbin : i < 16 → InRegions (sB.rd ++ sB.wr) (sB.gpr .x1 + BitVec.ofNat 64 (4 * i)) 4)
    (hblk : i < 16 → ∀ m, Frame [winRegion scr] sB.mem m →
      rev32 (m.readW (sB.gpr .x1 + BitVec.ofNat 64 (4 * i)) 32) = W M i)
    {V : HashValue} {t : Nat} {s : State} (hs : Inv V M scr sB t i s) :
    WP isa (.block (expand i)) s fun s' => Inv V M scr sB t (i + 1) s' ∧ s'.gpr K = s.gpr K := by
  refine WP.mono (expand_ok i s M (sB.gpr .x1) scr (hs.pub .x1 (by decide))
    ((hs.pub .x3 (by decide)).trans hx3)
    (by rw [hs.rd, hs.wr]; exact hin) (by rw [hs.wr]; exact hout)
    (fun h => by rw [hs.rd, hs.wr]; exact hbin h) (fun h => hblk h _ hs.frame)
    (fun _ => hs.win)) fun s₁ ⟨hm₁, hrd₁, hwr₁, hr₁⟩ => ?_
  refine ⟨⟨?_, fun r hr => ?_, by rw [hrd₁, hs.rd], by rw [hwr₁, hs.wr], ?_, ?_⟩,
    hr₁ _ (by decide) (by decide) (by decide) (by decide)⟩
  · have hv := hs.vars
    have e : ∀ k, s₁.gpr (var t k) = s.gpr (var t k) := fun k =>
      have := work_ne (var_mem t k); hr₁ _ this.1 this.2.1 this.2.2.1 this.2.2.2
    simp only [Vars, e] at hv ⊢
    exact hv
  · have := pubRegs_ne hr
    rw [hr₁ r this.1 this.2.1 this.2.2.1 this.2.2.2, hs.pub r hr]
  · rw [hm₁]
    exact hs.frame.writeW (List.mem_singleton_self _) _ (win_contains scr i)
  · intro j hj hj'
    rw [hm₁]
    by_cases hji : j = i
    · subst hji; exact Mem.readW_writeW_self32 _ _ _
    · rw [Mem.readW_writeW_sep (slot_sep scr (by omega_using [hj, hj', hji])) (by decide)]
      exact hs.win j (by omega_using [hj, hji]) (by omega_using [hj'])

/-- One iteration, after its message word. -/
theorem round_inv (hx3 : sB.gpr .x3 = scr) (hin : ∀ j, InRegions (sB.rd ++ sB.wr) (slotAddr scr j) 4)
    {b : Bool} {t : Nat} (hb : kAt b t = tj t) {s : State}
    (hs : Inv (Spec.Sm3.rounds H M t) M scr sB t (t + 5) s) (hk : s.gpr K = (kAt b t).setWidth 64) :
    WP isa (.block (round t)) s (RInv H M scr sB b (t + 1)) := by
  refine WP.mono (round_ok t s _ (W M t) (W M (t + 4)) scr hs.vars ((hs.pub .x3 (by decide)).trans hx3)
    (by rw [hs.rd, hs.wr]; exact hin t) (by rw [hs.rd, hs.wr]; exact hin (t + 4))
    (hs.win t (by omega_using []) (by omega_using []))
    (hs.win (t + 4) (by omega_using []) (by omega_using [])) (hb ▸ hk))
    fun s₂ ⟨hv₂, hk₂, hm₂, hrd₂, hwr₂, hr₂⟩ => ?_
  refine ⟨⟨?_, fun r hr => by rw [hr₂ r hr, hs.pub r hr], by rw [hrd₂, hs.rd],
    by rw [hwr₂, hs.wr], by rw [hm₂]; exact hs.frame, fun j hj hj' => ?_⟩, by rw [hk₂, ← hb, kAt_succ]⟩
  · rw [rounds_succ, round_eq]; exact hv₂
  · rw [hm₂]; exact hs.win j (by omega_using [hj]) (by omega_using [hj'])

theorem setK_ok (j : Nat) (s : State) :
    WP isa (.block (setK j)) s fun s' =>
      s'.gpr K = (tj j).setWidth 64 ∧ (∀ r, r ≠ K → s'.gpr r = s.gpr r) ∧
      s'.mem = s.mem ∧ s'.rd = s.rd ∧ s'.wr = s.wr := by
  apply WP.of_runBlock
  simp only [setK, runBlock_cons, runStep_some, runBlock_nil, exec_movz_w, exec_movk_w, Size.bits,
    RegUpd.gpr_write_self, BitVec.setWidth_setWidth_of_le, BitVec.setWidth_eq, Nat.reduceLeDiff, movzk,
    Option.some.injEq, exists_eq_left']
  exact ⟨trivial, fun r h => by simp only [RegUpd.gpr_write_of_ne, h, not_false_eq_true], rfl, rfl, rfl⟩

/-- The registers `A … H`, through code that writes none of them. -/
theorem vars_keep {s s' : State} {v : HashValue} {t t' : Nat} (ht : t % 4 = t' % 4) (hv : Vars t s v)
    (h : ∀ r, r ≠ K → r ≠ N → s'.gpr r = s.gpr r) : Vars t' s' v := by
  have e : ∀ k, s'.gpr (var t' k) = s.gpr (var t k) := fun k => by
    rw [show var t' k = var t k by simp only [var, ht]]
    exact h _ (fun h' => absurd (h' ▸ var_mem t k) (by decide)) (fun h' => absurd (h' ▸ var_mem t k) (by decide))
  simp only [Vars, e] at hv ⊢
  exact hv

/-- The first iterations. -/
theorem rounds_ok (hx3 : sB.gpr .x3 = scr)
    (hin : ∀ j, InRegions (sB.rd ++ sB.wr) (slotAddr scr j) 4)
    (hout : ∀ j, InRegions sB.wr (slotAddr scr j) 4)
    (hbin : ∀ t : Nat, t < 16 → InRegions (sB.rd ++ sB.wr) (sB.gpr .x1 + BitVec.ofNat 64 (4 * t)) 4)
    (hblk : ∀ m, Frame [winRegion scr] sB.mem m →
      ∀ t : Nat, t < 16 → rev32 (m.readW (sB.gpr .x1 + BitVec.ofNat 64 (4 * t)) 32) = W M t)
    (h0 : Vars 0 sB H) : ∀ t ≤ 16, WP isa (rounds t) sB (RInv H M scr sB false t) := by
  have ex {i : Nat} {V : HashValue} {t : Nat} {s : State} (hs : Inv V M scr sB t i s) :=
    expand_inv hx3 hin hout (hbin i) (fun h m hm => hblk m hm i h) hs
  intro t ht
  induction t with
  | zero =>
    refine WP.seq (WP.mono (setK_ok 0 sB) fun s₀ ⟨hk, hg, hm, hrd, hwr⟩ => ?_)
    have i₀ : Inv H M scr sB 0 0 s₀ :=
      ⟨vars_keep rfl h0 fun r h _ => hg r h,
        fun r hr => hg r ((by decide : ∀ r ∈ pubRegs, r ≠ K) r hr), hrd, hwr,
        by rw [hm]; exact Frame.refl _ _, fun j hj => absurd hj (by omega_using [])⟩
    rw [WP.block_append_iff, WP.block_append_iff, WP.block_append_iff]
    refine WP.mono (ex i₀) fun s₁ ⟨h₁, k₁⟩ => ?_
    refine WP.mono (ex h₁) fun s₂ ⟨h₂, k₂⟩ => ?_
    refine WP.mono (ex h₂) fun s₃ ⟨h₃, k₃⟩ => ?_
    refine WP.mono (ex h₃) fun s₄ ⟨h₄, k₄⟩ => ⟨h₄, ?_⟩
    rw [k₄, k₃, k₂, k₁, hk, kAt_first (by decide)]
  | succ t ih =>
    refine WP.seq (WP.mono (ih (by omega_using [ht])) fun s hs => ?_)
    rw [WP.block_append_iff]
    exact WP.mono (ex hs.inv) fun s₁ ⟨h₁, k₁⟩ =>
      round_inv hx3 hin (kAt_first (by omega_using [ht])) h₁ (k₁.trans hs.k)

/-! ## The loop -/

theorem slot_mod {a b : Nat} (h : a % 16 = b % 16) : slot a = slot b := by
  simp only [slot, h]

theorem expand_shift {a b : Nat} (ha : 16 ≤ a) (hb : 16 ≤ b) (h : a % 16 = b % 16) : expand a = expand b := by
  simp only [Impl.Sm3.AArch64.expand, show ¬a < 16 by omega_using [ha], show ¬b < 16 by omega_using [hb],
    ite_false, slot_mod h,
    slot_mod (show (a + 7) % 16 = (b + 7) % 16 by omega_using [h]),
    slot_mod (show (a + 13) % 16 = (b + 13) % 16 by omega_using [h]),
    slot_mod (show (a + 3) % 16 = (b + 3) % 16 by omega_using [h]),
    slot_mod (show (a + 10) % 16 = (b + 10) % 16 by omega_using [h])]

theorem round_shift {a b : Nat} (ha : 16 ≤ a) (hb : 16 ≤ b) (h : a % 16 = b % 16) : round a = round b := by
  have hv : ∀ k, var a k = var b k := fun k => by
    simp only [var, show a % 4 = b % 4 by omega_using [h]]
  simp only [Impl.Sm3.AArch64.round, show ¬a < 16 by omega_using [ha], show ¬b < 16 by omega_using [hb],
    ite_false, slot_mod h, slot_mod (show (a + 4) % 16 = (b + 4) % 16 by omega_using [h]), hv]

/-- The first `n` iterations of the loop's body, the `j`th time, from its start `sI`. -/
theorem iter_ok {sI : State} {j : Nat} (hx3 : sI.gpr .x3 = scr)
    (hin : ∀ i, InRegions (sI.rd ++ sI.wr) (slotAddr scr i) 4) (hout : ∀ i, InRegions sI.wr (slotAddr scr i) 4)
    (h0 : RInv H M scr sI true (16 + 16 * j) sI) :
    ∀ n ≤ 16, WP isa (iter n) sI (RInv H M scr sI true (16 + (16 * j + n))) := by
  intro n hn
  induction n with
  | zero => exact WP.block_nil (M := isa) h0
  | succ n ih =>
    refine WP.seq (WP.mono (ih (by omega_using [hn])) fun s hs => ?_)
    rw [WP.block_append_iff,
      expand_shift (b := 16 + (16 * j + n) + 4) (by omega_using []) (by omega_using []) (by omega_using []),
      round_shift (b := 16 + (16 * j + n)) (by omega_using []) (by omega_using []) (by omega_using [])]
    exact WP.mono (expand_inv hx3 hin hout (fun h => absurd h (by omega_using []))
      (fun h => absurd h (by omega_using [])) hs.inv) fun s₁ ⟨h₁, k₁⟩ =>
      round_inv hx3 hin (kAt_later (by omega_using [])) h₁ (k₁.trans hs.k)

theorem toLoop_ok (s : State) :
    WP isa (.block toLoop) s fun s' =>
      s'.gpr N = 3 ∧ s'.gpr K = (tj 16).setWidth 64 ∧ (∀ r, r ≠ K → r ≠ N → s'.gpr r = s.gpr r) ∧
      s'.mem = s.mem ∧ s'.rd = s.rd ∧ s'.wr = s.wr := by
  rw [toLoop, WP.block_append_iff]
  refine WP.mono (setK_ok 16 s) fun s₁ ⟨hk, hg, hm, hrd, hwr⟩ => ?_
  refine WP.of_runBlock ⟨s₁.write .x N 3, rfl, (RegUpd.gpr_write_self _ _ _ _).trans (BitVec.setWidth_eq _), ?_, fun r h h' => ?_, hm, hrd, hwr⟩
  · rw [RegUpd.gpr_write_of_ne _ _ _ (by decide), hk]
  · rw [RegUpd.gpr_write_of_ne _ _ _ h', hg r h]

/-- What holds each time around the loop, relative to the state `sL` before it. -/
structure LoopInv (H : HashValue) (M : Block) (scr : Addr) (sL : State) (t : Nat) (s : State) : Prop where
  vars : Vars t s (Spec.Sm3.rounds H M t)
  k : s.gpr K = (kAt true t).setWidth 64
  pub : ∀ r ∈ pubRegs, r ≠ N → s.gpr r = sL.gpr r
  rd : s.rd = sL.rd
  wr : s.wr = sL.wr
  frame : Frame [winRegion scr] sL.mem s.mem
  win : ∀ j < t + 4, t + 4 ≤ j + 16 → s.mem.readW (slotAddr scr j) 32 = W M j

/-- Iterations 16–63. -/
theorem loop_ok {sL : State} (hx3 : sL.gpr .x3 = scr)
    (hin : ∀ i, InRegions (sL.rd ++ sL.wr) (slotAddr scr i) 4) (hout : ∀ i, InRegions sL.wr (slotAddr scr i) 4)
    (hn : sL.gpr N = 3) (h0 : LoopInv H M scr sL 16 sL) :
    WP isa loop sL (LoopInv H M scr sL 64) := by
  let I : Nat → State → Prop := fun m s => ∃ j < 3, m = 3 - j ∧ s.gpr N = BitVec.ofNat 64 (3 - j) ∧
    LoopInv H M scr sL (16 + 16 * j) s
  refine WP.loop (M := isa) I ?_ 3 sL ⟨0, by decide, rfl, hn, h0⟩
  rintro m s ⟨j, hj, rfl, hc, hs⟩
  refine WP.seq (WP.mono (iter_ok (H := H) (M := M) (scr := scr) ((hs.pub .x3 (by decide) (by decide)).trans hx3)
    (by rw [hs.rd, hs.wr]; exact hin) (by rw [hs.wr]; exact hout)
    ⟨⟨hs.vars, fun _ _ => rfl, rfl, rfl, Frame.refl _ _, hs.win⟩, hs.k⟩ 16 (Nat.le_refl _)) fun s₁ h₁ => ?_)
  refine WP.block_cons_iff.mpr ⟨_, exec_subImm_x (imm := 1) (by decide), WP.block_nil ?_⟩
  rw [show 16 + (16 * j + 16) = 16 + 16 * (j + 1) by omega_using []] at h₁
  have hg : ∀ r, r ≠ N → (s₁.write .x N (s₁.read .x N - BitVec.ofNat _ 1)).gpr r = s₁.gpr r :=
    fun r h => RegUpd.gpr_write_of_ne _ _ _ h
  have hc₂ : (s₁.write .x N (s₁.read .x N - BitVec.ofNat _ 1)).gpr N = BitVec.ofNat 64 (3 - (j + 1)) := by
    rw [RegUpd.gpr_write_self]
    simp only [State.read, BitVec.setWidth_eq, h₁.inv.pub N (by decide), hc]
    exact (by decide : ∀ j < 3, BitVec.ofNat 64 (3 - j) - BitVec.ofNat 64 1 = BitVec.ofNat 64 (3 - (j + 1))) j hj
  have h₂ : LoopInv H M scr sL (16 + 16 * (j + 1)) (s₁.write .x N (s₁.read .x N - BitVec.ofNat _ 1)) :=
    ⟨vars_keep rfl h₁.inv.vars fun r _ h => hg r h, (hg K (by decide)).trans h₁.k,
      fun r hr hr' => by rw [hg r hr', h₁.inv.pub r hr, hs.pub r hr hr'],
      h₁.inv.rd.trans hs.rd, h₁.inv.wr.trans hs.wr, hs.frame.trans h₁.inv.frame, h₁.inv.win⟩
  have he : isa.eval (.nonzero .x N) (s₁.write .x N (s₁.read .x N - BitVec.ofNat _ 1)) =
      some (decide (j + 1 ≠ 3)) := by
    show some (((s₁.write .x N (s₁.read .x N - BitVec.ofNat _ 1)).gpr N).setWidth 64 != 0) = _
    rw [hc₂, BitVec.setWidth_eq]
    exact congrArg some ((by decide : ∀ j < 3, (BitVec.ofNat 64 (3 - (j + 1)) != 0) = decide (j + 1 ≠ 3)) j hj)
  by_cases hl : j + 1 = 3
  · refine .inl ⟨by rw [he, hl]; rfl, ?_⟩
    rw [hl] at h₂
    exact h₂
  · exact .inr ⟨by rw [he]; simp only [ne_eq, hl, not_false_eq_true, decide_true], 3 - (j + 1),
      by omega_using [hj], j + 1, by omega_using [hj, hl], rfl, hc₂, h₂⟩

end

end VG.Proof.Sm3.AArch64

/-!
# SM3 compression function on AArch64: the whole function
-/

namespace VG.Proof.Sm3.AArch64

open VG VG.AArch64 VG.Impl.Sm3.AArch64
open VG.Spec.Sm3 (HashValue Word Block W stateAt blockAt compressBlocks compress parseBlock)

/-! The hash value in memory and offsets into regions (`Proof/Sm3/StateMem.lean`). -/
export VG.Proof.Sm3.StateMem (toNat_ofNat_lt contains_offset sub_offset word_sep
  readW_writeW_word stateAt_eq stateAt_get writeState stateAt_writeState)

/-! ## The precondition -/

section
variable (s₀ : State)

abbrev st : Addr := s₀.gpr .x0
abbrev bp : Addr := s₀.gpr .x1
abbrev nb : Nat := (s₀.gpr .x2).toNat
abbrev scr : Addr := s₀.gpr .x3
abbrev stR : Region := ⟨st s₀, 32⟩
abbrev blR : Region := ⟨bp s₀, 64 * nb s₀⟩
abbrev scrR : Region := ⟨scr s₀, 64⟩
abbrev H₀ : HashValue := stateAt s₀.mem (st s₀)

/-- Block `i`, and where it starts. -/
abbrev blkAddr (i : Nat) : Addr := bp s₀ + BitVec.ofNat 64 (64 * i)
abbrev blk (i : Nat) : Block := blockAt s₀.mem (blkAddr s₀ i)

end

structure Pre (s₀ : State) : Prop where
  rd : s₀.rd = [blR s₀]
  wr : s₀.wr = [stR s₀, scrR s₀]
  st_scr : (stR s₀).Disjoint (scrR s₀)
  blk_st : (blR s₀).Disjoint (stR s₀)
  blk_scr : (blR s₀).Disjoint (scrR s₀)

theorem pre_of (s₀ : State) (h : Proof.Sm3.compressAArch64.pre s₀) : Pre s₀ := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact ⟨h1, h2, h3, h4, h5⟩

namespace Pre
variable {s₀ : State} (h : Pre s₀)
include h

theorem nb_lt : 64 * nb s₀ < 2 ^ 64 := by
  by_contra hn
  refine h.blk_st (st s₀) ?_ (by simp [Region.Contains])
  simp only [Region.Contains]
  have := (st s₀ - bp s₀).isLt
  omega_using [hn]

theorem in_state {k : Nat} (hk : k < 8) :
    InRegions (s₀.rd ++ s₀.wr) (st s₀ + BitVec.ofNat 64 (4 * k)) 4 :=
  ⟨stR s₀, by simp [h.wr], contains_offset (by omega_using [hk]) (by omega_using [hk])⟩

theorem out_state {k : Nat} (hk : k < 8) :
    InRegions s₀.wr (st s₀ + BitVec.ofNat 64 (4 * k)) 4 :=
  ⟨stR s₀, by simp [h.wr], contains_offset (by omega_using [hk]) (by omega_using [hk])⟩

theorem in_slot (j : Nat) : InRegions (s₀.rd ++ s₀.wr) (slotAddr (scr s₀) j) 4 :=
  ⟨scrR s₀, by simp [h.wr], contains_offset (by simp only [slot]; omega_using []) (by simp only [slot]; omega_using [])⟩

theorem out_slot (j : Nat) : InRegions s₀.wr (slotAddr (scr s₀) j) 4 :=
  ⟨scrR s₀, by simp [h.wr], contains_offset (by simp only [slot]; omega_using []) (by simp only [slot]; omega_using [])⟩

theorem blk_contains {i t : Nat} (hi : i < nb s₀) (ht : t < 16) :
    (blR s₀).Contains (blkAddr s₀ i + BitVec.ofNat 64 (4 * t)) 4 := by
  have := h.nb_lt
  rw [show blkAddr s₀ i + BitVec.ofNat 64 (4 * t) =
    bp s₀ + BitVec.ofNat 64 (64 * i + 4 * t) from Offset.add_add _ _ _]
  exact contains_offset (by omega_using [hi, ht]) (by omega_using [hi, ht, this])

theorem in_blk {i t : Nat} (hi : i < nb s₀) (ht : t < 16) :
    InRegions (s₀.rd ++ s₀.wr) (blkAddr s₀ i + BitVec.ofNat 64 (4 * t)) 4 :=
  ⟨blR s₀, by simp [h.rd], h.blk_contains hi ht⟩

end Pre

/-! ## The loop invariant -/

/-- What holds between blocks, after `i` of them. -/
structure Common (s₀ : State) (i : Nat) (s : State) : Prop where
  x0 : s.gpr .x0 = st s₀
  x3 : s.gpr .x3 = scr s₀
  kept : ∀ r ∈ preserved, s.gpr r = s₀.gpr r
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr
  frame : Frame [stR s₀, scrR s₀] s₀.mem s.mem
  state : stateAt s.mem (st s₀) = compressBlocks (H₀ s₀) s₀.mem (bp s₀) i

/-- The loop invariant, at the start of block `i`. -/
structure LInv (s₀ : State) (i : Nat) (s : State) : Prop extends Common s₀ i s where
  x1 : s.gpr .x1 = blkAddr s₀ i
  x2 : s.gpr .x2 = BitVec.ofNat 64 (nb s₀ - i)

theorem preserved_sub : ∀ r ∈ preserved, r ∈ pubRegs := by decide

/-! ## One block -/

theorem load_eq : load = [
    .ldr .w .x4 .x0 (4 * 0), .ldr .w .x5 .x0 (4 * 1), .ldr .w .x6 .x0 (4 * 2),
    .ldr .w .x7 .x0 (4 * 3), .ldr .w .x8 .x0 (4 * 4), .ldr .w .x9 .x0 (4 * 5),
    .ldr .w .x10 .x0 (4 * 6), .ldr .w .x11 .x0 (4 * 7)] := by
  decide

theorem update_eq : update ++ advance = [
    .ldr .w .x12 .x0 (4 * 0), .ldr .w .x13 .x0 (4 * 1), .ldr .w .x14 .x0 (4 * 2),
    .ldr .w .x15 .x0 (4 * 3),
    .logic .eor .w .x4 .x4 .x12, .logic .eor .w .x5 .x5 .x13, .logic .eor .w .x6 .x6 .x14,
    .logic .eor .w .x7 .x7 .x15,
    .ldr .w .x12 .x0 (4 * (0 + 4)), .ldr .w .x13 .x0 (4 * (1 + 4)), .ldr .w .x14 .x0 (4 * (2 + 4)),
    .ldr .w .x15 .x0 (4 * (3 + 4)),
    .logic .eor .w .x8 .x8 .x12, .logic .eor .w .x9 .x9 .x13, .logic .eor .w .x10 .x10 .x14,
    .logic .eor .w .x11 .x11 .x15,
    .str .w .x4 .x0 (4 * 0), .str .w .x5 .x0 (4 * 1), .str .w .x6 .x0 (4 * 2),
    .str .w .x7 .x0 (4 * 3), .str .w .x8 .x0 (4 * 4), .str .w .x9 .x0 (4 * 5),
    .str .w .x10 .x0 (4 * 6), .str .w .x11 .x0 (4 * 7),
    .addImm .x .x1 .x1 64, .subImm .x .x2 .x2 1] := by
  decide

theorem vars0 (s : State) (v : HashValue) : Vars 0 s v ↔
    s.gpr .x4 = v[0].setWidth 64 ∧ s.gpr .x5 = v[1].setWidth 64 ∧
    s.gpr .x6 = v[2].setWidth 64 ∧ s.gpr .x7 = v[3].setWidth 64 ∧
    s.gpr .x8 = v[4].setWidth 64 ∧ s.gpr .x9 = v[5].setWidth 64 ∧
    s.gpr .x10 = v[6].setWidth 64 ∧ s.gpr .x11 = v[7].setWidth 64 := Iff.rfl

set_option simprocs false in
theorem load_ok {s₀ : State} (hp : Pre s₀) {s : State} (hx0 : s.gpr .x0 = st s₀)
    (hrd : s.rd = s₀.rd) (hwr : s.wr = s₀.wr) :
    WP isa (.block load) s fun s₁ =>
      Vars 0 s₁ (stateAt s.mem (st s₀)) ∧ (∀ r ∈ pubRegs, s₁.gpr r = s.gpr r) ∧
      s₁.rd = s.rd ∧ s₁.wr = s.wr ∧ s₁.mem = s.mem := by
  have hin : ∀ k : Nat, k < 8 → InRegions (s.rd ++ s.wr) (st s₀ + BitVec.ofNat 64 (4 * k)) 4 := by
    rw [hrd, hwr]; exact fun k hk => hp.in_state hk
  have h0 := hin 0 (by decide); have h1 := hin 1 (by decide); have h2 := hin 2 (by decide)
  have h3 := hin 3 (by decide); have h4 := hin 4 (by decide); have h5 := hin 5 (by decide)
  have h6 := hin 6 (by decide); have h7 := hin 7 (by decide)
  apply WP.of_runBlock
  rw [load_eq]
  simp (config := {decide := true}) only [vars0, runBlock_cons, runStep_some,
    runBlock_nil, exec_ldr_w, isa, RegUpd.gpr_write_self, RegUpd.gpr_write_of_ne,
    RegUpd.mem_write, RegUpd.rd_write, RegUpd.wr_write, hx0,
    h0, h1, h2, h3, h4, h5, h6, h7, Option.some.injEq,
    exists_eq_left']
  simp only [stateAt_get _ _ (show 0 < 8 by decide), stateAt_get _ _ (show 1 < 8 by decide),
    stateAt_get _ _ (show 2 < 8 by decide), stateAt_get _ _ (show 3 < 8 by decide),
    stateAt_get _ _ (show 4 < 8 by decide), stateAt_get _ _ (show 5 < 8 by decide),
    stateAt_get _ _ (show 6 < 8 by decide), stateAt_get _ _ (show 7 < 8 by decide)]
  refine ⟨⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩, fun r hr => ?_, trivial⟩
  simp only [pubRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl <;>
    simp (disch := decide) only [RegUpd.gpr_write_of_ne]

theorem frame_writeState {s₀ : State} {m m' : Mem} (h : Frame [stR s₀] m m') (v : HashValue) :
    Frame [stR s₀] m (writeState m' (st s₀) v) := by
  have c : ∀ k, k < 8 → (stR s₀).Contains (st s₀ + BitVec.ofNat 64 (4 * k)) (32 / 8) :=
    fun k hk => contains_offset (by omega_using [hk]) (by omega_using [hk])
  simp only [writeState]
  refine (((((((h.writeW ?_ _ (c 0 ?_)).writeW ?_ _ (c 1 ?_)).writeW ?_ _ (c 2 ?_)).writeW ?_ _
    (c 3 ?_)).writeW ?_ _ (c 4 ?_)).writeW ?_ _ (c 5 ?_)).writeW ?_ _ (c 6 ?_)).writeW ?_ _ (c 7 ?_) <;>
  simp

/-- The registers kept are none of those `update ++ advance` writes. -/
theorem preserved_ne_update : ∀ r ∈ preserved, ¬r = .x1 ∧ ¬r = .x2 ∧ ¬r = .x4 ∧ ¬r = .x5 ∧ ¬r = .x6 ∧
    ¬r = .x7 ∧ ¬r = .x8 ∧ ¬r = .x9 ∧ ¬r = .x10 ∧ ¬r = .x11 ∧ ¬r = .x12 ∧ ¬r = .x13 ∧ ¬r = .x14 ∧ ¬r = .x15 := by
  decide

set_option simprocs false in
theorem update_ok {s₀ : State} (hp : Pre s₀) {s : State} (V H : HashValue) (hv : Vars 0 s V)
    (hx0 : s.gpr .x0 = st s₀) (hrd : s.rd = s₀.rd) (hwr : s.wr = s₀.wr)
    (hH : ∀ k : Nat, (hk : k < 8) → s.mem.readW (st s₀ + BitVec.ofNat 64 (4 * k)) 32 = H[k]) :
    WP isa (.block (update ++ advance)) s fun s' =>
      s'.mem = writeState s.mem (st s₀) (Vector.zipWith (· ^^^ ·) V H) ∧
      s'.gpr .x1 = s.gpr .x1 + 64 ∧ s'.gpr .x2 = s.gpr .x2 - 1 ∧
      s'.gpr .x0 = s.gpr .x0 ∧ s'.gpr .x3 = s.gpr .x3 ∧
      (∀ r ∈ preserved, s'.gpr r = s.gpr r) ∧ s'.rd = s.rd ∧ s'.wr = s.wr := by
  have hin : ∀ k : Nat, k < 8 → InRegions (s.rd ++ s.wr) (st s₀ + BitVec.ofNat 64 (4 * k)) 4 := by
    rw [hrd, hwr]; exact fun k hk => hp.in_state hk
  have hout : ∀ k : Nat, k < 8 → InRegions s.wr (st s₀ + BitVec.ofNat 64 (4 * k)) 4 := by
    rw [hwr]; exact fun k hk => hp.out_state hk
  have i0 := hin 0 (by decide); have i1 := hin 1 (by decide); have i2 := hin 2 (by decide)
  have i3 := hin 3 (by decide); have i4 := hin (0 + 4) (by decide); have i5 := hin (1 + 4) (by decide)
  have i6 := hin (2 + 4) (by decide); have i7 := hin (3 + 4) (by decide)
  have o0 := hout 0 (by decide); have o1 := hout 1 (by decide); have o2 := hout 2 (by decide)
  have o3 := hout 3 (by decide); have o4 := hout 4 (by decide); have o5 := hout 5 (by decide)
  have o6 := hout 6 (by decide); have o7 := hout 7 (by decide)
  have m0 := hH 0 (by decide); have m1 := hH 1 (by decide); have m2 := hH 2 (by decide)
  have m3 := hH 3 (by decide); have m4 := hH (0 + 4) (by decide); have m5 := hH (1 + 4) (by decide)
  have m6 := hH (2 + 4) (by decide); have m7 := hH (3 + 4) (by decide)
  rw [vars0] at hv
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7⟩ := hv
  apply WP.of_runBlock
  rw [update_eq]
  simp (config := {decide := true}) only [runBlock_cons, runStep_some,
    runBlock_nil, exec_ldr_w, exec_str_w, exec_logic, exec_addImm_x, exec_subImm_x, State.read,
    RegUpd.gpr_write_self, RegUpd.gpr_write_of_ne, RegUpd.mem_write, RegUpd.rd_write, RegUpd.wr_write,
    RegUpd.sp_write, Size.bits, hx0,
    i0, i1, i2, i3, i4, i5, i6, i7, o0, o1, o2, o3, o4, o5, o6, o7,
    m0, m1, m2, m3, m4, m5, m6, m7, v0, v1, v2, v3, v4, v5, v6, v7,
    BitVec.setWidth_setWidth_of_le, BitVec.setWidth_eq,
    Option.some.injEq, exists_eq_left']
  refine ⟨?_, ?_⟩
  · simp only [writeState, Vector.getElem_zipWith]
  and_intros
  all_goals first
    | trivial
    | rfl
    | (intro r hr
       obtain ⟨n1, n2, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15⟩ := preserved_ne_update r hr
       simp only [RegUpd.gpr_write_of_ne, n1, n2, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15,
         not_false_eq_true])

theorem compressBlocks_succ (H : HashValue) (m : Mem) (p : Addr) (i : Nat) :
    compressBlocks H m p (i + 1) =
      compress (compressBlocks H m p i) (blockAt m (p + BitVec.ofNat 64 (64 * i))) := by
  simp [compressBlocks, List.range_succ, List.foldl_append]

theorem blk_word {s₀ : State} (i t : Nat) (ht : t < 16) :
    rev32 (s₀.mem.readW (blkAddr s₀ i + BitVec.ofNat 64 (4 * t)) 32) = W (blk s₀ i) t := by
  rw [W_lt _ ht, rev32_readW]
  simp only [blk, blockAt, parseBlock]
  rw [show blkAddr s₀ i + BitVec.ofNat 64 (4 * t) + 1 = blkAddr s₀ i + BitVec.ofNat 64 (4 * t + 1) from
      Offset.add_add _ _ 1,
    show blkAddr s₀ i + BitVec.ofNat 64 (4 * t + 1) + 1 = blkAddr s₀ i + BitVec.ofNat 64 (4 * t + 2) from
      Offset.add_add _ _ 1,
    show blkAddr s₀ i + BitVec.ofNat 64 (4 * t + 2) + 1 = blkAddr s₀ i + BitVec.ofNat 64 (4 * t + 3) from
      Offset.add_add _ _ 1]

theorem win_sub (p : Addr) : Region.Sub (winRegion p) ⟨p, 64⟩ := Region.sub_prefix (by omega_using [])

/-- After the 64 iterations, relative to the state `sB` at their start. -/
structure Tail (sB : State) (V : HashValue) (scr : Addr) (s : State) : Prop where
  vars : Vars 0 s V
  pub : ∀ r ∈ pubRegs, r ≠ N → s.gpr r = sB.gpr r
  rd : s.rd = sB.rd
  wr : s.wr = sB.wr
  frame : Frame [winRegion scr] sB.mem s.mem

theorem body_ok {s₀ : State} (hp : Pre s₀) {i : Nat} (hi : i < nb s₀) {s : State}
    (hL : LInv s₀ i s) :
    WP isa body s fun s' =>
      (eval (.nonzero .x .x2) s' = some false ∧ Common s₀ (nb s₀) s') ∨
      (eval (.nonzero .x .x2) s' = some true ∧ i + 1 < nb s₀ ∧ LInv s₀ (i + 1) s') := by
  refine WP.seq (WP.mono (load_ok hp hL.x0 hL.rd hL.wr) fun s₁ ⟨hv₁, hpub₁, hrd₁, hwr₁, hm₁⟩ => ?_)
  have hwin : ∀ r' ∈ [winRegion (scr s₀)], (blR s₀).Disjoint r' := by
    simpa using Region.Disjoint.sub_right hp.blk_scr (win_sub _)
  have hblk : ∀ m, Frame [winRegion (scr s₀)] s₁.mem m → ∀ t : Nat, t < 16 →
      rev32 (m.readW (blkAddr s₀ i + BitVec.ofNat 64 (4 * t)) 32) = W (blk s₀ i) t := by
    intro m hm t ht
    rw [hm.readW (hp.blk_contains hi ht) hwin (by decide), hm₁,
      hL.frame.readW (hp.blk_contains hi ht) (by simpa using ⟨hp.blk_st, hp.blk_scr⟩) (by decide)]
    exact blk_word i t ht
  have hx1₁ : s₁.gpr .x1 = blkAddr s₀ i := (hpub₁ .x1 (by decide)).trans hL.x1
  have hx3₁ : s₁.gpr .x3 = scr s₀ := (hpub₁ .x3 (by decide)).trans hL.x3
  rw [← hx1₁] at hblk
  refine WP.seq (WP.mono (rounds_ok (M := blk s₀ i) (scr := scr s₀) (sB := s₁) hx3₁
    (by rw [hrd₁, hwr₁, hL.rd, hL.wr]; exact hp.in_slot)
    (by rw [hwr₁, hL.wr]; exact hp.out_slot)
    (fun t ht => by rw [hrd₁, hwr₁, hL.rd, hL.wr, hx1₁]; exact hp.in_blk hi ht) hblk hv₁ 16 (Nat.le_refl _))
    fun sF hF => ?_)
  -- the loop
  refine WP.seq (WP.mono (toLoop_ok sF) fun sL ⟨hnL, hkL, hgL, hmL, hrdL, hwrL⟩ => ?_)
  have hpubL : ∀ r ∈ pubRegs, r ≠ N → sL.gpr r = s₁.gpr r := fun r hr h => by
    rw [hgL r ((by decide : ∀ r ∈ pubRegs, r ≠ K) r hr) h, hF.inv.pub r hr]
  have hrdL' : sL.rd = s₁.rd := hrdL.trans hF.inv.rd
  have hwrL' : sL.wr = s₁.wr := hwrL.trans hF.inv.wr
  refine WP.seq (WP.mono (loop_ok (H := stateAt s.mem (st s₀)) (M := blk s₀ i) (scr := scr s₀)
    ((hpubL .x3 (by decide) (by decide)).trans hx3₁)
    (by rw [hrdL', hwrL', hrd₁, hwr₁, hL.rd, hL.wr]; exact hp.in_slot)
    (by rw [hwrL', hwr₁, hL.wr]; exact hp.out_slot) hnL
    ⟨vars_keep rfl hF.inv.vars hgL, by rw [hkL, kAt_later (by decide)], fun _ _ _ => rfl, rfl, rfl,
      Frame.refl _ _, by rw [hmL]; exact hF.inv.win⟩) fun s₂ hR' => ?_)
  have hR : Tail s₁ (Spec.Sm3.rounds (stateAt s.mem (st s₀)) (blk s₀ i) 64) (scr s₀) s₂ :=
    ⟨vars_keep rfl hR'.vars fun _ _ _ => rfl, fun r hr h => (hR'.pub r hr h).trans (hpubL r hr h),
      hR'.rd.trans hrdL', hR'.wr.trans hwrL', hF.inv.frame.trans (hmL ▸ hR'.frame)⟩
  have hst : ∀ r' ∈ [winRegion (scr s₀)], (stR s₀).Disjoint r' := by
    simpa using Region.Disjoint.sub_right hp.st_scr (win_sub _)
  have pub₂ : ∀ r ∈ pubRegs, r ≠ N → s₂.gpr r = s.gpr r := fun r hr h => by
    rw [hR.pub r hr h, hpub₁ r hr]
  have hx0₂ : s₂.gpr .x0 = st s₀ := by rw [pub₂ .x0 (by decide) (by decide), hL.x0]
  refine WP.mono (update_ok hp _ (stateAt s.mem (st s₀)) hR.vars hx0₂
    (by rw [hR.rd, hrd₁, hL.rd]) (by rw [hR.wr, hwr₁, hL.wr]) fun k hk => ?_) fun s₃ h₃ => ?_
  · rw [hR.frame.readW (contains_offset (by omega_using [hk]) (by omega_using [hk])) hst (by decide), hm₁,
      stateAt_get _ _ hk]
  obtain ⟨hm₃, hx1₃, hx2₃, hx0₃, hx3₃, hkept₃, hrd₃, hwr₃⟩ := h₃
  have hx2 : s₂.gpr .x2 - 1 = BitVec.ofNat 64 (nb s₀ - (i + 1)) := by
    rw [pub₂ .x2 (by decide) (by decide), hL.x2]
    rw [show (1 : BitVec 64) = BitVec.ofNat 64 1 from rfl, Offset.ofNat_sub_ofNat (by omega_using [hi]), Nat.sub_sub]
  have hframe : Frame [stR s₀, scrR s₀] s₀.mem s₃.mem := by
    refine hL.frame.trans ?_
    rw [← hm₁]
    refine Frame.trans (hR.frame.sub fun r hr => ⟨scrR s₀, by simp, by simp at hr; subst hr; exact win_sub _⟩) ?_
    rw [hm₃]
    exact (frame_writeState (Frame.refl _ _) _).sub fun r hr => ⟨r, by simp at hr; simp [hr], fun _ h => h⟩
  have hcommon : ∀ j, j = i + 1 → Common s₀ j s₃ := by
    rintro j rfl
    refine ⟨by rw [hx0₃, hx0₂], by rw [hx3₃, pub₂ .x3 (by decide) (by decide), hL.x3],
      fun r hr => by rw [hkept₃ r hr, pub₂ r (preserved_sub r hr) ((by decide : ∀ r ∈ preserved, r ≠ N) r hr), hL.kept r hr],
      by rw [hrd₃, hR.rd, hrd₁, hL.rd], by rw [hwr₃, hR.wr, hwr₁, hL.wr], hframe, ?_⟩
    rw [hm₃, stateAt_writeState, compressBlocks_succ, ← hL.state]
    rfl
  have hev : eval (.nonzero .x .x2) s₃ = some (BitVec.ofNat 64 (nb s₀ - (i + 1)) != 0) := by
    simp only [eval, State.read, Size.bits, BitVec.setWidth_eq, hx2₃, hx2]
  have := hp.nb_lt
  by_cases hlast : i + 1 = nb s₀
  · left
    refine ⟨by rw [hev, hlast]; simp, hlast ▸ hcommon _ rfl⟩
  · right
    have hne : nb s₀ - (i + 1) ≠ 0 := by omega_using [hi, hlast]
    have h0 : BitVec.ofNat 64 (nb s₀ - (i + 1)) ≠ 0 := by
      intro h
      have h' := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [this])] at h'
      exact hne h'
    refine ⟨by rw [hev]; simpa using h0, by omega_using [hi, hlast], { hcommon _ rfl with x1 := ?_, x2 := ?_ }⟩
    · rw [hx1₃, pub₂ .x1 (by decide) (by decide), hL.x1]
      exact (Offset.add_add _ _ 64).trans
        (congrArg (bp s₀ + ·) (congrArg (BitVec.ofNat 64) (by omega_using [])))
    · rw [hx2₃, hx2]

/-! ## The whole function -/

theorem correct {s₀ : State} (hp : Pre s₀) :
    WP isa compress s₀ fun s' =>
      (∀ r ∈ preserved, s'.gpr r = s₀.gpr r) ∧ Proof.Sm3.compressAArch64.post s₀ s' := by
  have hc₀ : Common s₀ 0 s₀ :=
    ⟨rfl, rfl, fun _ _ => rfl, rfl, rfl, Frame.refl _ _, rfl⟩
  refine WP.mono (Q := Common s₀ (nb s₀)) ?_ fun s' hc => ⟨hc.kept, hc.state⟩
  refine WP.ite (s₀.gpr .x2 == 0) (by simp [eval, State.read]) (fun h => ?_) (fun h => ?_)
  · have h0 : nb s₀ = 0 := by simp at h; simp [nb, h]
    exact WP.block_nil (M := isa) (h0 ▸ hc₀)
  · have hpos : 0 < nb s₀ := by
      simp only [beq_eq_false_iff_ne, ne_eq] at h
      exact Nat.pos_of_ne_zero fun h' => h (BitVec.eq_of_toNat_eq (by simpa using h'))
    let Inv : Nat → State → Prop := fun m s => ∃ i, m = nb s₀ - i ∧ i < nb s₀ ∧ LInv s₀ i s
    have hstep : ∀ m s, Inv m s → WP isa body s (fun s' =>
        (eval (.nonzero .x .x2) s' = some false ∧ Common s₀ (nb s₀) s') ∨
        (eval (.nonzero .x .x2) s' = some true ∧ ∃ m' < m, Inv m' s')) := by
      rintro m s ⟨i, rfl, hi, hL⟩
      refine WP.mono (body_ok hp hi hL) fun s' h => ?_
      rcases h with ⟨he, hc⟩ | ⟨he, hi', hL'⟩
      · exact .inl ⟨he, hc⟩
      · exact .inr ⟨he, nb s₀ - (i + 1), by omega_using [hi], i + 1, rfl, hi', hL'⟩
    have hL₀ : LInv s₀ 0 s₀ :=
      { hc₀ with
        x1 := by simp [blkAddr]
        x2 := by simp [nb] }
    exact WP.loop (M := isa) Inv hstep (nb s₀) s₀ ⟨0, rfl, hpos, hL₀⟩

/-- A state satisfying the precondition (with no blocks). -/
def satState : State where
  gpr r := match r with
    | .x0 => 0x1000 | .x1 => 0x2000 | .x3 => 0x3000 | _ => 0
  sp := 0x4000
  mem _ := 0
  rd := [⟨0x2000, 0⟩]
  wr := [⟨0x1000, 32⟩, ⟨0x3000, 64⟩]

theorem compress_verified :
    Verified AArch64.target Impl.Sm3.AArch64.compress Proof.Sm3.compressAArch64 := by
  refine ⟨fun s hs => ?_, ?_, ?_⟩
  · obtain ⟨t, s', he, h₁, h₂⟩ := correct (pre_of s hs)
    exact ⟨t, s', he, ⟨h₁, Exec.sp he, Exec.preservedV he (by lit_decide)⟩, h₂⟩
  · refine VG.Taint.constantTime (A := taint) (Taint.ofRegs [.x0, .x1, .x2, .x3]) ?_ (by taint_decide)
    intro s₁ s₂ _ _ ⟨h1, h2, h3, h4, hsp⟩
    refine ⟨hsp, fun r hr => ?_⟩
    simp only [VG.AArch64.Taint.mem_ofRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> with_reducible assumption
  · refine ⟨satState, rfl, rfl, ?_, ?_, ?_⟩ <;>
    first
    | exact Offset.disjoint_of_le (by decide) (by decide)
    | exact Region.Disjoint.symm (Offset.disjoint_of_le (by decide) (by decide))

end VG.Proof.Sm3.AArch64
