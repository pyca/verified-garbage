module

public import VerifiedGarbage.Proof.Ecdsa.RISCV64.P521.MulVerified
public import VerifiedGarbage.Proof.Ecdh.RISCV64.P521.Tail
public import VerifiedGarbage.Proof.Framework.RISCV64.TaintSym
public import VerifiedGarbage.Proof.Framework.RISCV64.CallAny
public import VerifiedGarbage.Proof.Framework.RISCV64.Consts
public import VerifiedGarbage.Proof.Framework.ConstMem
import VerifiedGarbage.Proof.Ecdsa.RISCV64.P521.CombLit
import VerifiedGarbage.Proof.Weierstrass.PointFacts
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Covers
import VerifiedGarbage.Proof.Framework.RISCV64.Syms
import VerifiedGarbage.Proof.Ecdsa.RISCV64.Comb.Tail
public import VerifiedGarbage.Proof.P521.HComb6S
meta import VerifiedGarbage.Proof.Ecdsa.RISCV64.P521.MulVerified
meta import VerifiedGarbage.Proof.Ecdh.RISCV64.P521.Tail
meta import VerifiedGarbage.Proof.Framework.RISCV64.CallAny
meta import VerifiedGarbage.Proof.Framework.RISCV64.Consts
meta import VerifiedGarbage.Proof.Framework.ConstMem
meta import VerifiedGarbage.Proof.Ecdsa.RISCV64.P521.CombLit
meta import VerifiedGarbage.Proof.Weierstrass.PointFacts
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.Omega
meta import VerifiedGarbage.Proof.Framework.Covers
meta import VerifiedGarbage.Proof.Framework.RISCV64.Syms
meta import VerifiedGarbage.Proof.Ecdsa.RISCV64.Comb.Tail
meta import VerifiedGarbage.Proof.P521.HComb6S
public import VerifiedGarbage.Proof.Framework.RISCV64.Taint
public meta import VerifiedGarbage.Proof.Framework.RISCV64.Taint
public import VerifiedGarbage.Proof.Framework.RISCV64.TaintMono
public meta import VerifiedGarbage.Proof.Framework.RISCV64.TaintMono
public meta import VerifiedGarbage.Proof.Framework.RISCV64.TaintSym
meta import VerifiedGarbage.Impl.Ecdsa.RISCV64.CombU
public import VerifiedGarbage.Impl.Ecdsa.RISCV64.CombU
public import VerifiedGarbage.Proof.Ecdsa.RISCV64.Comb.Main
import VerifiedGarbage.Proof.Framework.RISCV64.Exec
import VerifiedGarbage.Proof.Weierstrass.RISCV64.Ladder
import VerifiedGarbage.Proof.Weierstrass.Words
import VerifiedGarbage.Proof.Weierstrass.CombForm
public import VerifiedGarbage.Proof.Ecdsa.RISCV64.CombH.Main
public import VerifiedGarbage.Proof.Ecdsa.RISCV64.CombS.Main
public import VerifiedGarbage.Proof.Ecdsa.RISCV64.CombS.Fix
import VerifiedGarbage.Proof.P521.Order
import VerifiedGarbage.Proof.Framework.Apart
import VerifiedGarbage.Proof.P521.Point
import VerifiedGarbage.Proof.Ecdh.RISCV64.Bytes
import VerifiedGarbage.Proof.Weierstrass.HambTwo
meta import VerifiedGarbage.Proof.Ecdsa.RISCV64.Comb.Main
meta import VerifiedGarbage.Proof.Framework.RISCV64.Exec
meta import VerifiedGarbage.Proof.Weierstrass.RISCV64.Ladder
meta import VerifiedGarbage.Proof.Weierstrass.Words
meta import VerifiedGarbage.Proof.Weierstrass.CombForm
meta import VerifiedGarbage.Proof.Ecdsa.RISCV64.CombH.Main
meta import VerifiedGarbage.Proof.Ecdsa.RISCV64.CombS.Main
meta import VerifiedGarbage.Proof.Ecdsa.RISCV64.CombS.Fix
meta import VerifiedGarbage.Proof.P521.Order
meta import VerifiedGarbage.Proof.Framework.Apart
meta import VerifiedGarbage.Proof.P521.Point
meta import VerifiedGarbage.Proof.Ecdh.RISCV64.Bytes
meta import VerifiedGarbage.Proof.Weierstrass.HambTwo

section

/-!
# Hamburg's comb on RISC-V over P-521, in 58-bit limbs: the body

`vg_p521_mul_g`'s body (`Impl/Ecdsa/RISCV64/CombU.lean`), as
`Proof/Ecdsa/RISCV64/P384/CombS.lean` proves P-384's comb with one XYZZ
accumulator and a narrower top comb, from the lemmas of
`Proof/Ecdsa/RISCV64/CombS/Main.lean` that do not depend on the words (the
teeth, the masks, the table's facts), on `vg_p521_mul`'s limbs
(`Proof/Ecdsa/RISCV64/P521/MulVerified.lean`: the conversions and the limbs'
numbered formulas, `ufprog_ok`). What differs:

* The scan: quadword `q` of a full comb's entry is selected among four
  groups of eight entries of 144 bytes, each by `tree_ok` over bits 0 to 2 at
  `a7`, which steps through them, and the groups by bits 3 and 4
  (`groups_ok`); a top comb's among its four entries by `tree_ok`.
* `B`, ten words at `KC`, past 2047, which the window reads and the sum
  writes by `ldAt` and `sdAt`; the top tooth's mask kept past it, at `MS`.
* The rows are `4608` bytes, `4096 c + 512 c` (`rowFull_ok`, `rowTop_ok`).
* The entry goes to limbs (`toU_ok`), its negation is the limbs'
  subtraction (`entryU_ok`), and the XYZZ formulas run on limbs (`fp9_ok`),
  with `a` in limbs at `UA` (`KH`, `convInH_ok`).
* The 43 full combs of 6 teeth and the top comb of 3, the nine-word slots.
-/

@[expose] public section

-- `p`, below `2^576`, is evaluated.
set_option exponentiation.threshold 1024

namespace VG.Proof.Ecdsa.RISCV64.P521.Comb

open VG.Proof.Ecdsa.RISCV64.Comb (upd_keep wp_and wp_sra pick_mask wp_pick mod_two_pow_succ' tree_ok wp_sllReg
  wp_xori mask_bit maskOfBit_ok masks_ok)
open VG.Proof.Ecdsa.RISCV64.CombH (top_fact carry_step ite_t ite_f funnel_bit le_two_pow bv_mul wp_mul horner_ok)

/-! ## The scan of a table's entries -/

section

open VG VG.RISCV64 VG.RISCV64.Steps VG.Impl.Ecdsa.RISCV64.Comb VG.Impl.Ecdsa.RISCV64.CombU VG.Proof.Mont
open VG.Proof.Weierstrass.RISCV64 (maskOf WsReg sd_ws)
open VG.Impl.Ecdsa.RISCV64 (DX)
open VG.Impl.Ecdsa.RISCV64.WindowU (c)

/-- The address of quadword `q` of entry `e` of the row at `T`. -/
abbrev entAddr (T : Addr) (q e : Nat) : Addr := T + BitVec.ofNat 64 (8 * q + 144 * e)

/-- What the scan needs of the row at `A`: each quadword `q` of its `ne`
entries aligned and readable. -/
def RowOk (s : State) (A : Addr) (q ne : Nat) : Prop :=
  ∀ e < ne, (entAddr A q e).toNat % 8 = 0 ∧ InRegions (s.rd ++ s.wr) (entAddr A q e) 8

/-- The selections' registers are apart from the bases' and the masks'. -/
theorem treeRegs_ne : ∀ r ∈ treeRegs, r ≠ .a7 ∧ r ≠ .a0 ∧ r ≠ .s0 ∧ ∀ c, c < 6 → r ≠ maskReg c := by decide

theorem maskReg_ne : ∀ c, c < 6 → maskReg c ≠ .a7 ∧ maskReg c ≠ .a0 ∧ maskReg c ∉ treeRegs := by decide

/-- The selection of quadword `q` among the `2 ^ L` groups from group `g`
on, `a7` at group `g`: the first register holds the quadword of entry
`8 g + t % 2 ^ (3 + L)`, and `a7` is at group `g + 2 ^ L`, among `G ≤ 4`
groups. -/
theorem groups_ok {q t G : Nat} (hq : q < 18) (hG : G ≤ 4) {A : Addr} (L : Nat) :
    ∀ (g : Nat) (a : Reg) (rs : List Reg) (s : State), g + 2 ^ L ≤ G →
    3 + L ≤ rs.length → (a :: rs).Nodup → (∀ r ∈ a :: rs, r ∈ treeRegs) →
    (∀ c < 5, s.gpr (maskReg c) = maskOf (t.testBit c)) →
    s.gpr .a7 = A + BitVec.ofNat 64 (1152 * g) → RowOk s A q (8 * G) →
    WP isa (.block (groups q L (a :: rs))) s fun s' =>
      s'.gpr a = s.mem.readW (entAddr A q (8 * g + t % 2 ^ (3 + L))) 64 ∧
      s'.gpr .a7 = A + BitVec.ofNat 64 (1152 * (g + 2 ^ L)) ∧
      Keep (a :: rs ++ ([.a7] : List Reg)) s s' ∧ s'.mem = s.mem := by
  induction L with
  | zero =>
    intro g a rs s hg hlen hnd hin hm h7 hr
    obtain hne : ∀ r ∈ a :: rs, r ≠ .a7 ∧ ∀ c < 3, r ≠ maskReg c := fun r hr' =>
      ⟨(treeRegs_ne r (hin r hr')).1, fun c hc => (treeRegs_ne r (hin r hr')).2.2.2 c (by omega_using [hc])⟩
    obtain hadr : ∀ e, s.gpr .a7 + BitVec.ofNat 64 (8 * q + 144 * e) = entAddr A q (8 * g + e) := fun e => by
      rw [h7, BitVec.add_assoc, BitVec.ofNat_add_ofNat]; congr 2; omega_using []
    show WP isa (.block (tree .a7 144 3 (8 * q) (a :: rs) ++ [.addi .a7 .a7 (1152 : Nat)])) s _
    refine WP.block_append (WP.mono (tree_ok .a7 144 t 3 (8 * q) a rs s (by omega_using [hlen]) hnd hne
      (fun c hc => hm c (by omega_using [hc])) (by omega_using [hq])
      (fun e he => by rw [hadr]; exact hr _ (by omega_using [hg, he]))) fun s₁ ⟨v₁, k₁, m₁⟩ => ?_)
    obtain a7₁ : s₁.gpr .a7 = s.gpr .a7 := k₁.gpr fun h => (hne _ h).1 rfl
    refine wp_addi (by decide) fun s₂ u₂ => WP.block_nil ⟨?_, ?_, k₁.trans (upd_keep u₂), ?_⟩
    · rw [u₂.other _ (hne a (by simp)).1, v₁, hadr]
    · rw [u₂.gpr, a7₁, h7, BitVec.add_assoc, BitVec.ofNat_add_ofNat]; congr 2
    · rw [u₂.mem, m₁]
  | succ L ih =>
    intro g a rs s hg hlen hnd hin hm h7 hr
    obtain ⟨b, rs, rfl⟩ : ∃ b rs', rs = b :: rs' := by
      cases rs with
      | nil => simp at hlen
      | cons b rs' => exact ⟨b, rs', rfl⟩
    simp only [List.length_cons] at hlen
    obtain hp : 2 ^ (L + 1) = 2 ^ L + 2 ^ L := by rw [Nat.pow_succ]; omega_using []
    obtain hab : a ≠ b := fun e => by subst e; simp at hnd
    obtain hb := treeRegs_ne b (hin b (by simp))
    obtain ha := treeRegs_ne a (hin a (by simp))
    obtain hL3 : 3 + L < 5 := by
      obtain h8 : 2 ^ (L + 1) ≤ 2 ^ 2 := by omega_using [hg, hG]
      have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h8
      omega_using [this]
    show WP isa (.block (groups q L (a :: b :: rs) ++ groups q L (b :: rs) ++ pick a b (maskReg (3 + L)))) s _
    rw [List.append_assoc]
    -- The low half, into `a`.
    refine WP.block_append (WP.mono (ih g a (b :: rs) s (by omega_using [hg, hp]) (by simp; omega_using [hlen]) hnd hin hm
      h7 hr) fun s₁ ⟨v₁, a7₁, k₁, m₁⟩ => ?_)
    obtain hmk : ∀ {s' : State} {l : List Reg}, Keep l s s' → (∀ r ∈ l, r ∈ treeRegs ∨ r = .a7) →
        ∀ c < 5, s'.gpr (maskReg c) = maskOf (t.testBit c) := fun k hl c hc => by
      rw [k.gpr fun h => by
        rcases hl _ h with h' | h'
        · exact (maskReg_ne c (by omega_using [hc])).2.2 h'
        · exact (maskReg_ne c (by omega_using [hc])).1 h']
      exact hm c hc
    obtain hl₁ : ∀ r ∈ a :: b :: rs ++ ([.a7] : List Reg), r ∈ treeRegs ∨ r = .a7 := fun r hr' => by
      rcases List.mem_append.mp hr' with h | h
      · exact .inl (hin r h)
      · exact .inr (List.mem_singleton.mp h)
    -- The high half, into `b`.
    refine WP.block_append (WP.mono (ih (g + 2 ^ L) b rs s₁ (by omega_using [hg, hp]) (by omega_using [hlen])
      (List.nodup_cons.mp hnd).2 (fun r hr' => hin r (List.mem_cons_of_mem _ hr')) (hmk k₁ hl₁) a7₁
      (fun e he => by rw [k₁.2.1, k₁.2.2]; exact hr e he)) fun s₂ ⟨v₂, a7₂, k₂, m₂⟩ => ?_)
    rw [m₁] at v₂
    obtain ua : s₂.gpr a = s₁.gpr a := k₂.gpr fun h => by
      rcases List.mem_append.mp h with h | h
      · exact (List.nodup_cons.mp hnd).1 h
      · exact ha.1 (List.mem_singleton.mp h)
    obtain hl₂ : ∀ r ∈ (a :: b :: rs ++ ([.a7] : List Reg)) ++ (b :: rs ++ ([.a7] : List Reg)), r ∈ treeRegs ∨ r = .a7 :=
      fun r hr' => by
        rcases List.mem_append.mp hr' with h | h
        · exact hl₁ r h
        · exact hl₁ r (by
            rcases List.mem_append.mp h with h | h
            · exact List.mem_append_left _ (List.mem_cons_of_mem _ h)
            · exact List.mem_append_right _ h)
    obtain k₁₂ := k₁.trans k₂
    rw [← List.append_nil (pick a b (maskReg (3 + L)))]
    refine wp_pick hab (hb.2.2.2 _ (by omega_using [hL3])) (hmk k₁₂ hl₂ _ hL3) fun s₃ v₃ k₃ m₃ => WP.block_nil ⟨?_, ?_, ?_, ?_⟩
    · rw [v₃, ua, v₁, v₂, show 3 + (L + 1) = 3 + L + 1 from rfl, mod_two_pow_succ' t (3 + L)]
      obtain e8 : 2 ^ (3 + L) = 8 * 2 ^ L := by rw [Nat.pow_add]
      by_cases hbit : t.testBit (3 + L)
      · simp only [hbit, ↓reduceIte]
        rw [show 8 * (g + 2 ^ L) + t % 2 ^ (3 + L) = 8 * g + (2 ^ (3 + L) + t % 2 ^ (3 + L)) by omega_using [e8]]
      · simp only [hbit, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    · rw [k₃.gpr (fun h => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with h | h
        · exact hb.1 h.symm
        · exact ha.1 h.symm), a7₂, show g + 2 ^ L + 2 ^ L = g + 2 ^ (L + 1) by omega_using [hp]]
    · exact (k₁₂.trans k₃).mono fun r hr' => by
        rcases List.mem_append.mp hr' with h | h
        · rcases List.mem_append.mp h with h | h
          · exact h
          · rcases List.mem_append.mp h with h | h
            · exact List.mem_append_left _ (List.mem_cons_of_mem _ h)
            · exact List.mem_append_right _ h
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with rfl | rfl <;> simp
    · rw [m₃, m₂, m₁]

/-- Quadword `q` of a full comb's entry `t % 32`, of the row at `a0`, by the
masks of `t`'s bits, to `D`'s word `q`. -/
theorem scanFull_ok {s : State} {base : Addr} (hw : WsReg s base) {q t : Nat} (hq : q < 18)
    (hm : ∀ c < 5, s.gpr (maskReg c) = maskOf (t.testBit c)) (hr : RowOk s (s.gpr .a0) q 32) :
    WP isa (.block (scanFull q)) s fun s' =>
      s'.mem = s.mem.writeW (off base (1288 + 8 * q)) (s.mem.readW (entAddr (s.gpr .a0) q (t % 32)) 64) ∧
      Keep (treeRegs ++ ([.a7] : List Reg)) s s' := by
  rw [scanFull, show c.sl DX = 1288 from rfl]
  refine wp_mv fun s₁ u₁ => ?_
  obtain k₁ := upd_keep u₁
  obtain hm₁ : ∀ c < 5, s₁.gpr (maskReg c) = maskOf (t.testBit c) := fun c hc => by
    rw [u₁.other _ (maskReg_ne c (by omega_using [hc])).1]; exact hm c hc
  refine WP.block_append (WP.mono (groups_ok (t := t) (G := 4) hq (by decide) (A := s.gpr .a0) 2 0 Reg.t0
    ([.t1, .t2, .t3, .t4, .t5, .t6] : List Reg) s₁
    (by decide) (by decide) (by decide) (fun r hr' => hr') hm₁
    (by rw [u₁.gpr]; simp) (fun e he => by rw [u₁.rd, u₁.wr]; exact hr e he)) fun s₂ ⟨v₂, _, k₂, m₂⟩ => ?_)
  obtain K₂ : Keep (treeRegs ++ ([.a7] : List Reg)) s s₂ := (k₁.trans k₂).mono (by simp [treeRegs])
  obtain hw₂ : WsReg s₂ base := ⟨by rw [K₂.gpr (by decide), hw.s0], by rw [K₂.2.2]; exact hw.wr, hw.nowrap, hw.al⟩
  refine sd_ws hw₂ (by omega_using [hq]) (by omega_using []) fun s₃ u₃ => WP.block_nil ⟨?_, ?_⟩
  · have e32 : 8 * 0 + t % 2 ^ (3 + 2) = t % 32 := by rw [Nat.mul_zero, Nat.zero_add]
    rw [u₃.mem, m₂, u₁.mem, v₂, u₁.mem, e32]
  · exact ⟨fun r hr' => by rw [u₃.gpr, K₂.gpr hr'], by rw [u₃.rd, K₂.2.1], by rw [u₃.wr, K₂.2.2]⟩

/-- Quadword `q` of the top comb's entry `t % 4`, of the row at `a0`, by the
masks of `t`'s bits, to `D`'s word `q`. -/
theorem scanTop_ok {s : State} {base : Addr} (hw : WsReg s base) {q t : Nat} (hq : q < 18)
    (hm : ∀ c < 2, s.gpr (maskReg c) = maskOf (t.testBit c)) (hr : RowOk s (s.gpr .a0) q 4) :
    WP isa (.block (scanTop q)) s fun s' =>
      s'.mem = s.mem.writeW (off base (1288 + 8 * q)) (s.mem.readW (entAddr (s.gpr .a0) q (t % 4)) 64) ∧
      Keep treeRegs s s' := by
  rw [scanTop, show c.sl DX = 1288 from rfl]
  obtain hne : ∀ r ∈ Reg.t0 :: ([.t1, .t2, .t3, .t4, .t5, .t6] : List Reg), r ≠ .a0 ∧ ∀ c < 2, r ≠ maskReg c :=
    fun r hr' => ⟨(treeRegs_ne r hr').2.1, fun c hc => (treeRegs_ne r hr').2.2.2 c (by omega_using [hc])⟩
  refine WP.block_append (WP.mono (tree_ok .a0 144 t 2 (8 * q) .t0 [.t1, .t2, .t3, .t4, .t5, .t6] s
    (by decide) (by decide) hne hm (by omega_using [hq]) (fun e he => hr e he)) fun s₁ ⟨v₁, k₁, m₁⟩ => ?_)
  obtain hw₁ : WsReg s₁ base := ⟨by rw [k₁.gpr (by decide), hw.s0], by rw [k₁.2.2]; exact hw.wr, hw.nowrap, hw.al⟩
  refine sd_ws hw₁ (by omega_using [hq]) (by omega_using []) fun s₂ u₂ => WP.block_nil ⟨?_, ?_⟩
  · rw [u₂.mem, m₁, v₁]
  · exact ⟨fun r hr' => by rw [u₂.gpr, k₁.gpr hr'], by rw [u₂.rd, k₁.2.1], by rw [u₂.wr, k₁.2.2]⟩

end
/-! ## The window and the digit -/

section

open VG VG.RISCV64 VG.RISCV64.Steps VG.Impl.Ecdsa.RISCV64 VG.Impl.Weierstrass.RISCV64 VG.Proof.Mont
open VG.Impl.Ecdsa.RISCV64.CombU (MS digit rowFull rowTop nc)
open VG.Proof.Ecdsa.RISCV64.CombS (idx_factW lowW)
open VG.Proof.Weierstrass (hornerS hIdx hTop hLow hBitN)
open VG.Impl.Ecdsa.RISCV64.WindowU (c)
open VG.Proof.Weierstrass.RISCV64 (maskOf WsReg)
open VG.Proof.X25519.RISCV64 (Rest)

/-- The shift of the high word. -/
theorem shamt_eq' : ∀ a < 9, ∀ r < 64,
    (BitVec.ofNat 64 (64 * a + r) ^^^ BitVec.ofInt 64 63).toNat % 64 = 63 - r := by
  decide

theorem shamt_eq {p : Nat} (hp : p < 576) : (BitVec.ofNat 64 p ^^^ BitVec.ofInt 64 63).toNat % 64 = 63 - p % 64 := by
  have := shamt_eq' (p / 64) (by omega_using [hp]) (p % 64) (Nat.mod_lt _ (by decide))
  rwa [Nat.div_add_mod] at this

/-- Bit `b < 25` of `t6` is bit `p + b` of the ten words at `KC`, for `p`
in `t0`. -/
theorem window_ok {s : State} {base : Addr} (hw : WsReg s base) {p : Nat} (hp : p < 576)
    (h0 : s.gpr .t0 = BitVec.ofNat 64 p) :
    WP isa (.block (Impl.Ecdsa.RISCV64.CombH.Cfg.window c)) s fun s' =>
      (∀ b < 25, (s'.gpr .t6).getLsbD b = (wordsVal s.mem base 3376 10).testBit (p + b)) ∧
        Rest [.t1, .t2, .t3, .t4, .t6] s s' ∧ s'.mem = s.mem := by
  have hn := hw.nowrap
  have hal := hw.al
  obtain hq : p / 64 ≤ 8 := by omega_using [hp]
  rw [Impl.Ecdsa.RISCV64.CombH.Cfg.window, show c.sl Comb.KC = 3376 from rfl]
  simp only [List.cons_append, List.nil_append, List.append_assoc]
  refine wp_srl (by decide) fun s₃ u₃ => wp_sll (by decide) fun s₄ u₄ => wp_add fun s₅ u₅ => ?_
  obtain e₅' : s₅.gpr .t1 = base + BitVec.ofNat 64 (8 * (p / 64)) := by
    rw [u₅.gpr, u₄.gpr, u₄.other .s0 (by decide), u₃.gpr, u₃.other .s0 (by decide), hw.s0, h0]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
      Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.reducePow]
    rw [Nat.mod_eq_of_lt (by omega_using [hp] : p < 18446744073709551616),
      Nat.mod_eq_of_lt (by omega_using [hp] : p / 64 * 8 < 18446744073709551616),
      Nat.mod_eq_of_lt (by omega_using [hp] : 8 * (p / 64) < 18446744073709551616)]
    omega_using []
  obtain e₅ : ∀ d, s₅.gpr .t1 + BitVec.ofNat 64 d = off base (d + 8 * (p / 64)) := by
    intro d
    rw [e₅', BitVec.add_assoc, BitVec.ofNat_add_ofNat, off, Nat.add_comm]
  obtain r₅ : Rest [.t1] s s₅ :=
    (u₃.rest (by decide)).trans ((u₄.rest (by decide)).trans (u₅.rest (by decide)))
  obtain m₅ : s₅.mem = s.mem := by rw [u₅.mem, u₄.mem, u₃.mem]
  obtain inr : ∀ d, d + 8 ≤ 8192 → InRegions (s₅.rd ++ s₅.wr) (off base d) 8 := fun d hd =>
    ⟨_, List.mem_append_right _ (r₅.wr ▸ hw.wr), Offset.contains_base base hd (by omega_using [hd])⟩
  obtain alg : ∀ d, d % 8 = 0 → d < 8192 → (off base d).toNat % 8 = 0 := fun d h8 hd => by
    simp only [off]; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega_using [hal, h8]
  refine VG.Proof.Weierstrass.RISCV64.wp_ldAt (by omega_using []) (e₅ 3376) (alg _ (by omega_using []) (by omega_using [hq]))
    (inr _ (by omega_using [hq])) fun s₆ u₆ => ?_
  refine VG.Proof.Weierstrass.RISCV64.wp_ldAt (by omega_using []) (by rw [u₆.other .t1 (by decide)]; exact e₅ 3384)
    (alg _ (by omega_using []) (by omega_using [hq])) (by rw [u₆.rd, u₆.wr]; exact inr _ (by omega_using [hq]))
    fun s₇ u₇ => ?_
  refine VG.Proof.Weierstrass.RISCV64.wp_srlReg fun s₈ u₈ => Comb.wp_xori (by decide) fun s₉ u₉ => ?_
  refine wp_sll (by decide) fun s₁₀ u₁₀ => Comb.wp_sllReg fun s₁₁ u₁₁ => wp_or fun s₁₂ u₁₂ => WP.block_nil ⟨?_, ?_, ?_⟩
  · have t0₈ : s₈.gpr .t0 = BitVec.ofNat 64 p := by
      rw [u₈.other .t0 (by decide), u₇.other .t0 (by decide), u₆.other .t0 (by decide), u₅.other .t0 (by decide),
        u₄.other .t0 (by decide), u₃.other .t0 (by decide)]
      exact h0
    obtain sh : (s₉.gpr .t4).toNat % 64 = 63 - p % 64 := by
      rw [u₉.gpr, t0₈]; exact shamt_eq hp
    obtain sh7 : (s₇.gpr .t0).toNat % 64 = p % 64 := by
      rw [u₇.other .t0 (by decide), u₆.other .t0 (by decide), u₅.other .t0 (by decide), u₄.other .t0 (by decide),
        u₃.other .t0 (by decide), h0, BitVec.toNat_ofNat]
      omega_using []
    rw [u₁₂.gpr, u₁₁.gpr, u₁₁.other .t2 (by decide), u₁₀.gpr, u₁₀.other .t2 (by decide),
      u₁₀.other .t4 (by decide), sh, u₉.other .t2 (by decide), u₉.other .t3 (by decide), u₈.gpr,
      u₈.other .t3 (by decide), sh7, u₇.gpr, u₇.other .t2 (by decide), u₆.gpr, u₆.mem, m₅]
    intro i hi
    rw [funnel_bit _ _ (by omega_using []) (by omega_using [hi])]
    rw [← VG.Proof.Weierstrass.RISCV64.testBit_wordsVal s.mem base 10 3376 (p + i) (by omega_using [hp, hi])]
    by_cases h : p % 64 + i < 64
    · simp only [h, ↓reduceIte]
      rw [show (p + i) / 64 = p / 64 by omega_using [h], show (p + i) % 64 = p % 64 + i by omega_using [h],
        ← BitVec.testBit_toNat]
    · simp only [h, ↓reduceIte]
      rw [show (p + i) / 64 = p / 64 + 1 by omega_using [hi, h],
        show (p + i) % 64 = p % 64 + i - 64 by omega_using [hi, h], ← BitVec.testBit_toNat,
        show 3376 + 8 * (p / 64 + 1) = 3384 + 8 * (p / 64) by omega_using []]
  · exact (r₅.mono (by decide)).trans ((u₆.rest (by decide)).trans ((u₇.rest (by decide)).trans
      ((u₈.rest (by decide)).trans ((u₉.rest (by decide)).trans ((u₁₀.rest (by decide)).trans
        ((u₁₁.rest (by decide)).trans (u₁₂.rest (by decide))))))))
  · rw [u₁₂.mem, u₁₁.mem, u₁₀.mem, u₉.mem, u₈.mem, u₇.mem, u₆.mem, m₅]

theorem ms_eq : MS = 3456 := rfl

/-- The digit of the window in `t6` for `w` teeth: the entry's number in `t2`,
the top tooth's mask at `MS`. -/
theorem digitU_ok {w : Nat} (hw : w = 3 ∨ w = 6) {s : State} {base : Addr} (hws : WsReg s base) :
    WP isa (.block (digit w)) s fun s' =>
      s'.gpr .t2 = BitVec.ofNat 64 (if (s.gpr .t6).getLsbD (2 * (w - 1)) then lowW w (s.gpr .t6)
        else 2 ^ (w - 1) - 1 - lowW w (s.gpr .t6)) ∧
      word s'.mem base 3456 = maskOf (!(s.gpr .t6).getLsbD (2 * (w - 1))) ∧
      Outside base 3456 8 s.mem s'.mem ∧ Rest [.t1, .t2, .t3, .t4] s s' := by
  have hn := hws.nowrap
  obtain hw7 : w ≤ 7 := by omega_using [hw]
  obtain hw2 : 2 ≤ w := by omega_using [hw]
  rw [digit, ms_eq]
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  refine WP.block_append (WP.mono (horner_ok (w - 1) 0 (by omega_using [hw7])) fun s₁ ⟨v₁, r₁, m₁⟩ => ?_)
  refine wp_srl (by omega_using [hw7]) fun s₂ u₂ => wp_andi (by decide) fun s₃ u₃ =>
    wp_subi (imm := 1) (by decide) fun s₄ u₄ => ?_
  obtain hw₄ : WsReg s₄ base := hws.of_rest (((r₁.mono (ws' := [.t1, .t2, .t3]) (by decide)).trans
    ((u₂.rest (ws := [.t1, .t2, .t3]) (by decide)).trans ((u₃.rest (by decide)).trans (u₄.rest (by decide))))))
  obtain a4 : s₄.gpr .t3 = maskOf (!(s.gpr .t6).getLsbD (2 * (w - 1))) := by
    rw [u₄.gpr, u₃.gpr, u₂.gpr, r₁.gpr .t6 (by decide), show BitVec.ofInt 64 1 = 1 from rfl,
      VG.Proof.Weierstrass.RISCV64.and1, ← BitVec.testBit_toNat, top_fact]
  refine VG.Proof.Weierstrass.RISCV64.sdAt_ws hw₄ (by decide) (d := 3456) (by decide) (by decide) fun s₅ u₅ => ?_
  refine wp_srl (by omega_using [hw2]) fun s₆ u₆ => wp_xor fun s₇ u₇ => WP.block_nil ⟨?_, ?_, ?_, ?_⟩
  · have hl : lowW w (s.gpr .t6) < 2 ^ (w - 1) :=
      VG.Proof.Weierstrass.hornerS_lt (fun _ => Bool.toNat_le _) 2 0 (w - 1)
    rw [u₇.gpr, u₆.gpr, u₆.other .t2 (by decide), u₅.gpr, a4, u₄.other .t2 (by decide),
      u₃.other .t2 (by decide), u₂.other .t2 (by decide), v₁]
    exact idx_factW (by omega_using [hw]) _ hl _
  · rw [u₇.mem, u₆.mem, u₅.mem, word_writeW_self, a4]
  · rw [u₇.mem, u₆.mem, u₅.mem, u₄.mem, u₃.mem, u₂.mem, m₁]; exact writeW_outside _ _ _ (by omega_using [])
  · exact (r₁.mono (by decide)).trans ((u₂.rest (by decide)).trans ((u₃.rest (by decide)).trans
      ((u₄.rest (by decide)).trans (((u₅.rest []).mono (by decide)).trans ((u₆.rest (by decide)).trans
        (u₇.rest (by decide)))))))

/-- A full comb's row: `a0 = s4 + 4608 c` for the counter `s1 = c`, as `4096 c + 512 c`. -/
theorem rowFull_ok {s : State} {cc : Nat} (hc : cc < 2 ^ 32) (h1 : s.gpr .s1 = BitVec.ofNat 64 cc) :
    WP isa (.block rowFull) s fun s' =>
      s'.gpr .a0 = s.gpr .s4 + BitVec.ofNat 64 (4608 * cc) ∧ Rest [.t0, .t1, .a0] s s' ∧ s'.mem = s.mem := by
  rw [rowFull]
  refine wp_sll (by decide) fun s₁ u₁ => wp_sll (by decide) fun s₂ u₂ => wp_add fun s₃ u₃ => ?_
  refine wp_add fun s₄ u₄ => WP.block_nil ⟨?_, ?_, ?_⟩
  · rw [u₄.gpr, u₃.other .s4 (by decide), u₂.other .s4 (by decide), u₁.other .s4 (by decide), u₃.gpr,
      u₂.other .t0 (by decide), u₁.gpr, u₂.gpr, u₁.other .s1 (by decide), h1]
    congr 1
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.shiftLeft_eq, Nat.shiftLeft_eq]
    have := hc
    omega_using []
  · exact (u₁.rest (by decide)).trans ((u₂.rest (by decide)).trans ((u₃.rest (by decide)).trans
      (u₄.rest (by decide))))
  · rw [u₄.mem, u₃.mem, u₂.mem, u₁.mem]

/-- The top comb's row: `a0 = s4 + 4608 · 43`. -/
theorem rowTop_ok {s : State} :
    WP isa (.block rowTop) s fun s' =>
      s'.gpr .a0 = s.gpr .s4 + BitVec.ofNat 64 (4608 * 43) ∧ Rest [.t5, .t0, .t1, .a0] s s' ∧ s'.mem = s.mem := by
  rw [rowTop, show ((nc : Nat) : Int) = 43 from rfl]
  refine wp_li (by decide) fun s₀ u₀ => ?_
  refine wp_sll (by decide) fun s₁ u₁ => wp_sll (by decide) fun s₂ u₂ => wp_add fun s₃ u₃ => ?_
  refine wp_add fun s₄ u₄ => WP.block_nil ⟨?_, ?_, ?_⟩
  · rw [u₄.gpr, u₃.other .s4 (by decide), u₂.other .s4 (by decide), u₁.other .s4 (by decide), u₃.gpr,
      u₂.other .t0 (by decide), u₁.gpr, u₂.gpr, u₁.other .t5 (by decide), u₀.gpr, u₀.other .s4 (by decide)]
    rfl
  · exact (u₀.rest (by decide)).trans ((u₁.rest (by decide)).trans ((u₂.rest (by decide)).trans
      ((u₃.rest (by decide)).trans (u₄.rest (by decide)))))
  · rw [u₄.mem, u₃.mem, u₂.mem, u₁.mem, u₀.mem]

end

/-! ## The table and the selections -/

section

open VG VG.RISCV64 VG.RISCV64.Steps VG.Impl.Ecdsa.RISCV64.Comb VG.Impl.Ecdsa.RISCV64.CombU VG.Proof.Mont
open VG.Impl.Ecdsa.RISCV64.WindowU (c)
open VG.Proof.Weierstrass.RISCV64 (maskOf WsReg copy_ok sel_ok ld_ws)
open VG.Proof.Weierstrass (Unch hIdx hTop combAt)
open VG.Proof.X25519.RISCV64 (Rest)
open VG.Proof.Ecdsa.RISCV64.CombS (lowW teethW_eq masksL_ok TabS take_getD_eqS getD_app_lS getD_app_rS)

/-- The words of the comb's tables: the 43 full combs' rows of 32 entries, then the top comb's of 4. -/
abbrev tabWords : List (BitVec 64) := Impl.Weierstrass.tcombWords 9 (2 ^ 576) Spec.P521.curve.p Impl.P521.hcomb6s

theorem hcomb_len : Impl.P521.hcomb6s.length = 44 := by decide

theorem hcomb_lenR : ∀ j < 43, (Impl.P521.hcomb6s.getD j []).length = 32 := by decide

theorem hcomb_lenT : (Impl.P521.hcomb6s.getD 43 []).length = 4 := by decide

/-- `x R mod p`. -/
abbrev montP (x : Nat) : Nat := x * 2 ^ 576 % Spec.P521.curve.p

/-- Quadword `q` of entry `e` of row `j`: the words of `x`, then of `y`, in Montgomery's form. -/
theorem tcomb9_getD {j e q : Nat} (hj : j ≤ 43) (he : e < (Impl.P521.hcomb6s.getD j []).length) (hq : q < 18) :
    tabWords.getD (j * 576 + e * 18 + q) 0 =
      if q < 9 then Impl.Weierstrass.wordOf (montP (combAt Impl.P521.hcomb6s j e).1) q
      else Impl.Weierstrass.wordOf (montP (combAt Impl.P521.hcomb6s j e).2) (q - 9) := by
  have hl := hcomb_len
  have hr := hcomb_lenR
  have ht : (Impl.P521.hcomb6s.take 43).length = 43 := by simp only [List.length_take]; omega_using [hl]
  have tk : ∀ j' < 43, (Impl.P521.hcomb6s.take 43).getD j' [] = Impl.P521.hcomb6s.getD j' [] := fun j' hj' => by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hj', ↓reduceIte]
  have hr' : ∀ j' < 43, ((Impl.P521.hcomb6s.take 43).getD j' []).length = 32 := fun j' hj' => by
    rw [tk j' hj']; exact hr j' hj'
  have hlenA : (Impl.Weierstrass.tcombWords 9 (2 ^ 576) Spec.P521.curve.p (Impl.P521.hcomb6s.take 43)).length =
      43 * 576 := by
    unfold Impl.Weierstrass.tcombWords
    rw [VG.Proof.Weierstrass.length_flatMap_uniform _ (32 * (2 * 9)) _ fun t ht' => by
      obtain ⟨j', hj', rfl⟩ := List.getElem_of_mem ht'
      rw [ht] at hj'
      have := hr' j' hj'
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega_using [hj', ht]), Option.getD_some] at this
      rw [VG.Proof.Weierstrass.length_flatMap_uniform _ (2 * 9) _ fun xy _ =>
        VG.Proof.Weierstrass.tcombWords_entry_len 9 _ _ xy, this], ht]
  have hsplit := take_getD_eqS (d := ([] : List (Nat × Nat))) hl
  have hW : tabWords = Impl.Weierstrass.tcombWords 9 (2 ^ 576) Spec.P521.curve.p (Impl.P521.hcomb6s.take 43) ++
      Impl.Weierstrass.tcombWords 9 (2 ^ 576) Spec.P521.curve.p [Impl.P521.hcomb6s.getD 43 []] := by
    unfold tabWords
    conv => lhs; rw [hsplit]
    unfold Impl.Weierstrass.tcombWords
    rw [List.flatMap_append]
  rw [hW]
  rcases Nat.lt_or_ge j 43 with hjJ | hjJ
  · have heA : e < 32 := by rw [hr j hjJ] at he; exact he
    rw [getD_app_lS (by rw [hlenA]; omega_using [hjJ, heA, hq])]
    have := VG.Proof.Weierstrass.tcombWords_getD (n := 9) (R := 2 ^ 576) (p := Spec.P521.curve.p) ht hr' hjJ heA hq
    rw [show j * 576 + e * 18 + q = j * (32 * (2 * 9)) + e * (2 * 9) + q by omega_using [], this]
    unfold combAt
    rw [tk j hjJ]
  · obtain rfl : j = 43 := by omega_using [hj, hjJ]
    rw [getD_app_rS (by rw [hlenA]; omega_using []), hlenA,
      show 43 * 576 + e * 18 + q - 43 * 576 = 0 * ((Impl.P521.hcomb6s.getD 43 []).length * (2 * 9)) + e * (2 * 9) + q by
        omega_using []]
    have := VG.Proof.Weierstrass.tcombWords_getD (n := 9) (R := 2 ^ 576) (p := Spec.P521.curve.p) (J := 1)
      (tbl := [Impl.P521.hcomb6s.getD 43 []]) rfl (fun j' hj' => by
        cases j' with
        | zero => rfl
        | succ k => exact absurd hj' (by omega_using []))
      (j := 0) Nat.one_pos he hq
    rw [this]
    unfold combAt
    rw [List.getD_cons_zero]

/-- The table's words: 576 for each full comb's row, 72 for the top comb's. -/
theorem tabWords_length : tabWords.length = 24840 := by
  have hl := hcomb_len
  have hr := hcomb_lenR
  have ht : (Impl.P521.hcomb6s.take 43).length = 43 := by simp only [List.length_take]; omega_using [hl]
  have tk : ∀ j' < 43, (Impl.P521.hcomb6s.take 43).getD j' [] = Impl.P521.hcomb6s.getD j' [] := fun j' hj' => by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hj', ↓reduceIte]
  have hr' : ∀ j' < 43, ((Impl.P521.hcomb6s.take 43).getD j' []).length = 32 := fun j' hj' => by
    rw [tk j' hj']; exact hr j' hj'
  have hlenA : (Impl.Weierstrass.tcombWords 9 (2 ^ 576) Spec.P521.curve.p (Impl.P521.hcomb6s.take 43)).length =
      43 * 576 := by
    unfold Impl.Weierstrass.tcombWords
    rw [VG.Proof.Weierstrass.length_flatMap_uniform _ (32 * (2 * 9)) _ fun t ht' => by
      obtain ⟨j', hj', rfl⟩ := List.getElem_of_mem ht'
      rw [ht] at hj'
      have := hr' j' hj'
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega_using [hj', ht]), Option.getD_some] at this
      rw [VG.Proof.Weierstrass.length_flatMap_uniform _ (2 * 9) _ fun xy _ =>
        VG.Proof.Weierstrass.tcombWords_entry_len 9 _ _ xy, this], ht]
  have hW : tabWords = Impl.Weierstrass.tcombWords 9 (2 ^ 576) Spec.P521.curve.p (Impl.P521.hcomb6s.take 43) ++
      Impl.Weierstrass.tcombWords 9 (2 ^ 576) Spec.P521.curve.p [Impl.P521.hcomb6s.getD 43 []] := by
    unfold tabWords
    conv => lhs; rw [take_getD_eqS (d := ([] : List (Nat × Nat))) hl]
    unfold Impl.Weierstrass.tcombWords
    rw [List.flatMap_append]
  rw [hW, List.length_append, hlenA]
  unfold Impl.Weierstrass.tcombWords
  rw [VG.Proof.Weierstrass.length_flatMap_uniform _ (4 * (2 * 9)) _ fun t ht' => by
    rw [List.mem_singleton] at ht'
    subst ht'
    rw [VG.Proof.Weierstrass.length_flatMap_uniform _ (2 * 9) _ fun xy _ =>
      VG.Proof.Weierstrass.tcombWords_entry_len 9 _ _ xy, hcomb_lenT]]
  rfl

/-- The address of quadword `q` of entry `e` of the row at `T + 4608 j`. -/
theorem entAddr_row (T : Addr) (j q e : Nat) :
    entAddr (T + BitVec.ofNat 64 (4608 * j)) q e = T + BitVec.ofNat 64 (8 * (j * 576 + e * 18 + q)) := by
  rw [entAddr, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  congr 2
  omega_using []

/-- What the scan of row `j` needs, for its `ne` entries. -/
theorem rowOk_of_tab {s : State} {base T : Addr} (h : TabS 24840 tabWords s base T) {j q ne : Nat}
    (hrow : ∀ e < ne, j * 576 + e * 18 + q < 24840) :
    RowOk s (T + BitVec.ofNat 64 (4608 * j)) q ne := by
  intro e he
  rw [entAddr_row]
  obtain hd : 8 * (j * 576 + e * 18 + q) + 8 ≤ 8 * 24840 := by have := hrow e he; omega_using [this]
  have hf := h.fit
  refine ⟨?_, ⟨_, List.mem_append_left _ h.rd, Offset.contains_base T hd (by omega_using [hd, hf])⟩⟩
  obtain e : (T + BitVec.ofNat 64 (8 * (j * 576 + e * 18 + q))).toNat = T.toNat + 8 * (j * 576 + e * 18 + q) := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 8 * (j * 576 + e * 18 + q) < 2 ^ 64 by
      omega_using [hd, hf]), Nat.mod_eq_of_lt (by omega_using [hd, hf])]
  have := h.al
  rw [e]
  omega_using [this]

/-- The `n` quadwords of a full comb's entry `t % 32` of row `j < 43` to `D`. -/
theorem scansFull_ok {base T : Addr} {j t : Nat} (hj : j < 43) : ∀ n ≤ 18, ∀ {s : State}, WsReg s base →
    TabS 24840 tabWords s base T → s.gpr .a0 = T + BitVec.ofNat 64 (4608 * j) →
    (∀ c < 5, s.gpr (maskReg c) = maskOf (t.testBit c)) →
    WP isa (.block ((List.range n).flatMap scanFull)) s fun s' =>
      (∀ q < n, word s'.mem base (1288 + 8 * q) = s.mem.readW (entAddr (s.gpr .a0) q (t % 32)) 64) ∧
      Outside base 1288 (8 * n) s.mem s'.mem ∧ Keep (treeRegs ++ ([.a7] : List Reg)) s s'
  | 0, _, s, _, _, _, _ => WP.block_nil ⟨fun q hq => absurd hq (by omega_using []), Outside.refl _ _ _ _, Keep.refl _ _⟩
  | n + 1, hn, s, hw, hT, h0, hm => by
    have hnw := hw.nowrap
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    refine WP.block_append (WP.mono (scansFull_ok hj n (by omega_using [hn]) hw hT h0 hm) fun s₁ ⟨v₁, O₁, k₁⟩ => ?_)
    obtain ne : ∀ r ∈ [Reg.s0, .a0, .a1, .a2, .a3, .a4, .a5, .a6], r ∉ treeRegs ++ ([.a7] : List Reg) := by decide
    obtain e0 : s₁.gpr .a0 = s.gpr .a0 := k₁.gpr (ne _ (by simp))
    obtain hw₁ : WsReg s₁ base := ⟨by rw [k₁.gpr (ne _ (by simp)), hw.s0], by rw [k₁.2.2]; exact hw.wr, hw.nowrap, hw.al⟩
    obtain hT₁ : TabS 24840 tabWords s₁ base T := hT.of_outside k₁.2.1 (by omega_using [hn]) O₁
    obtain hm₁ : ∀ c < 5, s₁.gpr (maskReg c) = maskOf (t.testBit c) := fun c hc => by
      rw [k₁.gpr (by
        have : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 := by omega_using [hc]
        rcases this with rfl | rfl | rfl | rfl | rfl <;> decide)]
      exact hm c hc
    refine WP.mono (scanFull_ok hw₁ (q := n) (by omega_using [hn]) hm₁
      (by rw [e0, h0]; exact rowOk_of_tab hT₁ fun e he => by omega_using [hj, hn, he])) fun s₂ ⟨m₂, k₂⟩ => ?_
    rw [e0] at m₂
    obtain hr : s₁.mem.readW (entAddr (s.gpr .a0) n (t % 32)) 64 = s.mem.readW (entAddr (s.gpr .a0) n (t % 32)) 64 := by
      refine Mem.readW_congr fun b hb => O₁ _ (.inr ?_)
      rw [h0, entAddr_row, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
      have := hT.far (8 * (j * 576 + t % 32 * 18 + n) + b) (by
        have := Nat.mod_lt t (show 32 > 0 by decide); omega_using [hj, hn, hb, this])
      omega
    obtain O₂ : Outside base (1288 + 8 * n) 8 s₁.mem s₂.mem := by rw [m₂]; exact writeW_outside _ _ _ (by omega_using [hn])
    refine ⟨fun q hq => ?_, ?_, k₁.trans k₂ |>.mono (fun r hr => (List.mem_append.mp hr).elim id id)⟩
    · by_cases hqn : q < n
      · rw [O₂.word (by omega_using [hqn]) (by omega_using [hn, hq]), v₁ q hqn]
      · obtain rfl : q = n := by omega_using [hq, hqn]
        rw [m₂, word_writeW_self, hr]
    · exact (O₁.mono (Nat.le_refl _) (by omega_using [])).trans (O₂.mono (by omega_using []) (by omega_using []))

/-- The `n` quadwords of the top comb's entry `t % 4` of row 43 to `D`. -/
theorem scansTop_ok {base T : Addr} {t : Nat} : ∀ n ≤ 18, ∀ {s : State}, WsReg s base →
    TabS 24840 tabWords s base T → s.gpr .a0 = T + BitVec.ofNat 64 (4608 * 43) →
    (∀ c < 2, s.gpr (maskReg c) = maskOf (t.testBit c)) →
    WP isa (.block ((List.range n).flatMap scanTop)) s fun s' =>
      (∀ q < n, word s'.mem base (1288 + 8 * q) = s.mem.readW (entAddr (s.gpr .a0) q (t % 4)) 64) ∧
      Outside base 1288 (8 * n) s.mem s'.mem ∧ Keep treeRegs s s'
  | 0, _, s, _, _, _, _ => WP.block_nil ⟨fun q hq => absurd hq (by omega_using []), Outside.refl _ _ _ _, Keep.refl _ _⟩
  | n + 1, hn, s, hw, hT, h0, hm => by
    have hnw := hw.nowrap
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    refine WP.block_append (WP.mono (scansTop_ok n (by omega_using [hn]) hw hT h0 hm) fun s₁ ⟨v₁, O₁, k₁⟩ => ?_)
    obtain ne : ∀ r ∈ [Reg.s0, .a0, .a1, .a2, .a3, .a4, .a5, .a6], r ∉ treeRegs := by decide
    obtain e0 : s₁.gpr .a0 = s.gpr .a0 := k₁.gpr (ne _ (by simp))
    obtain hw₁ : WsReg s₁ base := ⟨by rw [k₁.gpr (ne _ (by simp)), hw.s0], by rw [k₁.2.2]; exact hw.wr, hw.nowrap, hw.al⟩
    obtain hT₁ : TabS 24840 tabWords s₁ base T := hT.of_outside k₁.2.1 (by omega_using [hn]) O₁
    obtain hm₁ : ∀ c < 2, s₁.gpr (maskReg c) = maskOf (t.testBit c) := fun c hc => by
      rw [k₁.gpr (by
        have : c = 0 ∨ c = 1 := by omega_using [hc]
        rcases this with rfl | rfl <;> decide)]
      exact hm c hc
    refine WP.mono (scanTop_ok hw₁ (q := n) (by omega_using [hn]) hm₁
      (by rw [e0, h0]; exact rowOk_of_tab hT₁ fun e he => by omega_using [hn, he])) fun s₂ ⟨m₂, k₂⟩ => ?_
    rw [e0] at m₂
    obtain hr : s₁.mem.readW (entAddr (s.gpr .a0) n (t % 4)) 64 = s.mem.readW (entAddr (s.gpr .a0) n (t % 4)) 64 := by
      refine Mem.readW_congr fun b hb => O₁ _ (.inr ?_)
      rw [h0, entAddr_row, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
      have := hT.far (8 * (43 * 576 + t % 4 * 18 + n) + b) (by
        have := Nat.mod_lt t (show 4 > 0 by decide); omega_using [hn, hb, this])
      omega
    obtain O₂ : Outside base (1288 + 8 * n) 8 s₁.mem s₂.mem := by rw [m₂]; exact writeW_outside _ _ _ (by omega_using [hn])
    refine ⟨fun q hq => ?_, ?_, (k₁.trans k₂).mono (by simp [treeRegs])⟩
    · by_cases hqn : q < n
      · rw [O₂.word (by omega_using [hqn]) (by omega_using [hn, hq]), v₁ q hqn]
      · obtain rfl : q = n := by omega_using [hq, hqn]
        rw [m₂, word_writeW_self, hr]
    · exact (O₁.mono (Nat.le_refl _) (by omega_using [])).trans (O₂.mono (by omega_using []) (by omega_using []))

/-- `B`, ten words at `KC`. -/
abbrev bOf (m : Mem) (base : Addr) : Nat := wordsVal m base 3376 10

/-- The registers the entry's selection writes. -/
abbrev selRegs : List Reg := [.t0, .t1, .t2, .t3, .t4, .t5, .t6, .a0, .a1, .a2, .a3, .a4, .a5, .a6, .a7]

/-- The window, the digit and the masks of a comb of `w` teeth whose first bit `pos` is in `t0`,
for `B`'s bits there: the masks of the entry's number's bits, the top tooth's mask at `MS`. -/
theorem selPre_ok {w : Nat} (hw : w = 3 ∨ w = 6) {s : State} {base : Addr} (hws : WsReg s base) {pos : Nat}
    (hpos : pos < 576) (h0 : s.gpr .t0 = BitVec.ofNat 64 pos) {B cc i : Nat}
    (hB : ∀ b < 2 * w - 1, (bOf s.mem base).testBit (pos + b) = B.testBit (2 * w * cc + i + b)) :
    WP isa (.block (Impl.Ecdsa.RISCV64.CombH.Cfg.window c ++ digit w ++ (List.range (w - 1)).flatMap Impl.Ecdsa.RISCV64.Comb.Cfg.maskOfBit)) s fun s' =>
      (∀ c' < w - 1, s'.gpr (maskReg c') = maskOf ((hIdx B w 2 cc i).testBit c')) ∧
      word s'.mem base 3456 = maskOf (!hTop B w 2 cc i) ∧ Outside base 3456 8 s.mem s'.mem ∧
      Rest [.t1, .t2, .t3, .t4, .t6, .a1, .a2, .a3, .a4, .a5, .a6] s s' := by
  obtain hw1 : 1 ≤ w := by omega_using [hw]
  obtain hw5 : w - 1 ≤ 5 := by omega_using [hw]
  rw [List.append_assoc]
  refine WP.block_append (WP.mono (window_ok hws hpos h0) fun s₁ ⟨t₁, r₁, m₁⟩ => ?_)
  obtain hw₁ := hws.of_rest r₁
  refine WP.block_append (WP.mono (digitU_ok hw hw₁) fun s₂ ⟨t₂, pt₂, O₂, r₂⟩ => ?_)
  obtain ⟨ei, et⟩ := teethW_eq hw1 (x := s₁.gpr .t6) (B := B) (c := cc) (i := i)
    (fun b hb => by rw [t₁ b (by omega_using [hb, hw]), ← hB b hb])
  rw [ei] at t₂
  rw [et] at pt₂
  refine WP.mono (masksL_ok (w - 1) (by omega_using [hw5])) fun s₃ ⟨v₃, r₃, m₃⟩ => ⟨fun c' hc' => ?_, ?_, ?_, ?_⟩
  · rw [v₃ c' hc', t₂, BitVec.getLsbD_ofNat]
    simp only [show c' < 64 by omega_using [hc', hw5], decide_true, Bool.true_and]
  · rw [m₃, pt₂]
  · rw [m₃, ← m₁]; exact O₂
  · exact (r₁.mono (by decide)).trans ((r₂.mono (by decide)).trans (r₃.mono (by decide)))

/-- The entry of a full comb of 6 teeth whose first bit `pos` is in `t0`, from row `s1 = j < 43`:
`D`'s first two slots the affine entry `hIdx` of the digit of `B`'s bits there, in Montgomery's form,
and the top tooth's mask at `MS`. -/
theorem selFull_ok {s : State} {base T : Addr} (hws : WsReg s base) {pos j : Nat} (hpos : pos < 576)
    (h0 : s.gpr .t0 = BitVec.ofNat 64 pos) (h1 : s.gpr .s1 = BitVec.ofNat 64 j) (hj : j < 43) (h4 : s.gpr .s4 = T)
    (hT : TabS 24840 tabWords s base T) {B cc i : Nat}
    (hB : ∀ b < 11, (bOf s.mem base).testBit (pos + b) = B.testBit (12 * cc + i + b)) :
    WP isa (.block (Impl.Ecdsa.RISCV64.CombH.Cfg.window c ++ digit 6 ++ (List.range (6 - 1)).flatMap Impl.Ecdsa.RISCV64.Comb.Cfg.maskOfBit ++ rowFull ++
      (List.range 18).flatMap scanFull)) s fun s' =>
      wordsVal s'.mem base 1288 9 = montP (combAt Impl.P521.hcomb6s j (hIdx B 6 2 cc i)).1 ∧
      wordsVal s'.mem base 1360 9 = montP (combAt Impl.P521.hcomb6s j (hIdx B 6 2 cc i)).2 ∧
      word s'.mem base 3456 = maskOf (!hTop B 6 2 cc i) ∧
      Unch base [(1288, 144), (3456, 8)] s.mem s'.mem ∧ Rest selRegs s s' := by
  have hn := hws.nowrap
  rw [List.append_assoc]
  refine WP.block_append (WP.mono (selPre_ok (w := 6) (.inr rfl) hws hpos h0 (B := B) (cc := cc) (i := i)
    (fun b hb => hB b hb)) fun s₁ ⟨v₁, pt₁, O₁, r₁⟩ => ?_)
  obtain hw₁ := hws.of_rest r₁
  generalize hix : hIdx B 6 2 cc i = ix at v₁
  obtain hix32 : ix < 32 := hix ▸ VG.Proof.Weierstrass.hIdx_lt B 6 2 cc i
  refine WP.block_append (WP.mono (rowFull_ok (cc := j) (by omega_using [hj])
    (by rw [r₁.gpr _ (by decide)]; exact h1)) fun s₂ ⟨a₂, r₂, m₂⟩ => ?_)
  rw [r₁.gpr _ (by decide), h4] at a₂
  obtain hw₂ := hw₁.of_rest r₂
  obtain hT₂ : TabS 24840 tabWords s₂ base T :=
    hT.of_unch (W := [(3456, 8)]) (by rw [r₂.rd, r₁.rd]) (by simp) (by rw [m₂]; exact O₁.unch)
  obtain hm₂ : ∀ c' < 5, s₂.gpr (maskReg c') = maskOf (ix.testBit c') := fun c' hc' => by
    rw [r₂.gpr _ (by
      have : c' = 0 ∨ c' = 1 ∨ c' = 2 ∨ c' = 3 ∨ c' = 4 := by omega_using [hc']
      rcases this with rfl | rfl | rfl | rfl | rfl <;> decide)]
    exact v₁ c' hc'
  refine WP.mono (WP.rdwr (scansFull_ok hj 18 (Nat.le_refl _) hw₂ hT₂ a₂ hm₂))
    fun s₃ ⟨⟨v₃, O₃, k₃⟩, rd₃, wr₃, sp₃⟩ => ?_
  obtain r₃ : Rest (treeRegs ++ ([.a7] : List Reg)) s₂ s₃ := ⟨k₃.1, rd₃, wr₃, sp₃⟩
  obtain hD : ∀ q < 18, word s₃.mem base (1288 + 8 * q) =
      if q < 9 then Impl.Weierstrass.wordOf (montP (combAt Impl.P521.hcomb6s j ix).1) q
      else Impl.Weierstrass.wordOf (montP (combAt Impl.P521.hcomb6s j ix).2) (q - 9) := by
    intro q hq
    rw [v₃ q hq, a₂, Nat.mod_eq_of_lt hix32, entAddr_row, hT₂.held _ (by omega_using [hj, hix32, hq]),
      tcomb9_getD (by omega_using [hj]) (by rw [hcomb_lenR j hj]; exact hix32) hq]
  obtain hpx : montP (combAt Impl.P521.hcomb6s j ix).1 < 2 ^ 576 :=
    Nat.lt_trans (Nat.mod_lt _ (show 0 < Spec.P521.curve.p by decide)) (by decide)
  obtain hpy : montP (combAt Impl.P521.hcomb6s j ix).2 < 2 ^ 576 :=
    Nat.lt_trans (Nat.mod_lt _ (show 0 < Spec.P521.curve.p by decide)) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine Proof.Weierstrass.wordsVal_of_shifts _ _ _ _ _ hpx fun i' hi' => ?_
    rw [hD i' (by omega_using [hi'])]; simp only [show i' < 9 from hi', ↓reduceIte]; rfl
  · refine Proof.Weierstrass.wordsVal_of_shifts _ _ _ _ _ hpy fun i' hi' => ?_
    rw [show 1360 + 8 * i' = 1288 + 8 * (i' + 9) by omega_using [], hD (i' + 9) (by omega_using [hi'])]
    simp only [show ¬ i' + 9 < 9 by omega_using [], ↓reduceIte, Nat.add_sub_cancel]; rfl
  · rw [O₃.word (by omega_using []) (by omega_using []), m₂, pt₁]
  · exact ((O₁.unch.trans (show Unch base [] s₁.mem s₂.mem by rw [m₂]; exact Unch.refl _ _ _)).trans O₃.unch).cover
      (by decide)
  · exact (r₁.mono (by decide)).trans ((r₂.mono (by decide)).trans (r₃.mono (by decide)))

/-- The entry of the top comb of 3 teeth whose first bit `pos` is in `t0`, from row 43: `D`'s first
two slots the affine entry `hIdx` of the digit of `B`'s bits there, in Montgomery's form, and the
top tooth's mask at `MS`. -/
theorem selTop_ok {s : State} {base T : Addr} (hws : WsReg s base) {pos : Nat} (hpos : pos < 576)
    (h0 : s.gpr .t0 = BitVec.ofNat 64 pos) (h4 : s.gpr .s4 = T) (hT : TabS 24840 tabWords s base T) {B i : Nat}
    (hB : ∀ b < 5, (bOf s.mem base).testBit (pos + b) = B.testBit (6 * 0 + i + b)) :
    WP isa (.block (Impl.Ecdsa.RISCV64.CombH.Cfg.window c ++ digit 3 ++ (List.range (3 - 1)).flatMap Impl.Ecdsa.RISCV64.Comb.Cfg.maskOfBit ++ rowTop ++
      (List.range 18).flatMap scanTop)) s fun s' =>
      wordsVal s'.mem base 1288 9 = montP (combAt Impl.P521.hcomb6s 43 (hIdx B 3 2 0 i)).1 ∧
      wordsVal s'.mem base 1360 9 = montP (combAt Impl.P521.hcomb6s 43 (hIdx B 3 2 0 i)).2 ∧
      word s'.mem base 3456 = maskOf (!hTop B 3 2 0 i) ∧
      Unch base [(1288, 144), (3456, 8)] s.mem s'.mem ∧ Rest selRegs s s' := by
  have hn := hws.nowrap
  rw [List.append_assoc]
  refine WP.block_append (WP.mono (selPre_ok (w := 3) (.inl rfl) hws hpos h0 (B := B) (cc := 0) (i := i)
    (fun b hb => hB b hb)) fun s₁ ⟨v₁, pt₁, O₁, r₁⟩ => ?_)
  obtain hw₁ := hws.of_rest r₁
  generalize hix : hIdx B 3 2 0 i = ix at v₁
  obtain hix4 : ix < 4 := hix ▸ VG.Proof.Weierstrass.hIdx_lt B 3 2 0 i
  refine WP.block_append (WP.mono rowTop_ok fun s₂ ⟨a₂, r₂, m₂⟩ => ?_)
  rw [r₁.gpr _ (by decide), h4] at a₂
  obtain hw₂ := hw₁.of_rest r₂
  obtain hT₂ : TabS 24840 tabWords s₂ base T :=
    hT.of_unch (W := [(3456, 8)]) (by rw [r₂.rd, r₁.rd]) (by simp) (by rw [m₂]; exact O₁.unch)
  obtain hm₂ : ∀ c' < 2, s₂.gpr (maskReg c') = maskOf (ix.testBit c') := fun c' hc' => by
    rw [r₂.gpr _ (by
      have : c' = 0 ∨ c' = 1 := by omega_using [hc']
      rcases this with rfl | rfl <;> decide)]
    exact v₁ c' hc'
  refine WP.mono (WP.rdwr (scansTop_ok 18 (Nat.le_refl _) hw₂ hT₂ a₂ hm₂))
    fun s₃ ⟨⟨v₃, O₃, k₃⟩, rd₃, wr₃, sp₃⟩ => ?_
  obtain r₃ : Rest treeRegs s₂ s₃ := ⟨k₃.1, rd₃, wr₃, sp₃⟩
  obtain hD : ∀ q < 18, word s₃.mem base (1288 + 8 * q) =
      if q < 9 then Impl.Weierstrass.wordOf (montP (combAt Impl.P521.hcomb6s 43 ix).1) q
      else Impl.Weierstrass.wordOf (montP (combAt Impl.P521.hcomb6s 43 ix).2) (q - 9) := by
    intro q hq
    rw [v₃ q hq, a₂, Nat.mod_eq_of_lt hix4, entAddr_row, hT₂.held _ (by omega_using [hix4, hq]),
      tcomb9_getD (Nat.le_refl _) (by rw [hcomb_lenT]; exact hix4) hq]
  obtain hpx : montP (combAt Impl.P521.hcomb6s 43 ix).1 < 2 ^ 576 :=
    Nat.lt_trans (Nat.mod_lt _ (show 0 < Spec.P521.curve.p by decide)) (by decide)
  obtain hpy : montP (combAt Impl.P521.hcomb6s 43 ix).2 < 2 ^ 576 :=
    Nat.lt_trans (Nat.mod_lt _ (show 0 < Spec.P521.curve.p by decide)) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine Proof.Weierstrass.wordsVal_of_shifts _ _ _ _ _ hpx fun i' hi' => ?_
    rw [hD i' (by omega_using [hi'])]; simp only [show i' < 9 from hi', ↓reduceIte]; rfl
  · refine Proof.Weierstrass.wordsVal_of_shifts _ _ _ _ _ hpy fun i' hi' => ?_
    rw [show 1360 + 8 * i' = 1288 + 8 * (i' + 9) by omega_using [], hD (i' + 9) (by omega_using [hi'])]
    simp only [show ¬ i' + 9 < 9 by omega_using [], ↓reduceIte, Nat.add_sub_cancel]; rfl
  · rw [O₃.word (by omega_using []) (by omega_using []), m₂, pt₁]
  · exact ((O₁.unch.trans (show Unch base [] s₁.mem s₂.mem by rw [m₂]; exact Unch.refl _ _ _)).trans O₃.unch).cover
      (by decide)
  · exact (r₁.mono (by decide)).trans ((r₂.mono (by decide)).trans (r₃.mono (by decide)))

end

/-! ## The entry in limbs, and the additions -/

section

open VG VG.RISCV64 VG.RISCV64.Steps VG.Impl.Ecdsa.RISCV64.CombU VG.Proof.Mont VG.Impl.Ecdsa.RISCV64
open VG.Impl.Weierstrass VG.Impl.Weierstrass.RISCV64
open VG.Proof.Weierstrass VG.Proof.Weierstrass.RISCV64
open VG.Proof.Weierstrass.RISCV64.P521Unsat (uf Tight uv wv usubCall_ok uf_sub uv_le LInv uofN_ok)
open VG.Proof.Ecdsa.RISCV64.P521.Window (PtOk ev copyPt_ok tight_zero uf_zero jSl jLay am3)
open VG.Impl.Ecdsa.RISCV64.WindowU (c F S toU UONE UA UB UC)
open VG.Proof.X25519.RISCV64 (Rest)
open VG.Spec.Weierstrass (Curve Fe Point)

/-- The constants the steps read: `a` and `b` in limbs, zero, one in limbs
and the conversions' constant. -/
structure KH (base : Addr) (s : State) : Prop where
  ta : Tight (wv base s 3592)
  va : ev base s 3592 = Fin.ofNat W.p W.a
  tb : Tight (wv base s 3664)
  vb : ev base s 3664 = Fin.ofNat W.p W.b
  zero : wv base s 280 = 0
  to : Tight (wv base s 3736)
  vo : ev base s 3736 = 1
  ct : Tight (wv base s 3808)
  cv : uv (wv base s 3808) = 2 ^ 466

/-- The constants' slots. -/
abbrev khSl : List Nat := [3592, 3664, 280, 3736, 3808]

theorem KH.of_eq {base : Addr} {s s' : State} (h : KH base s)
    (e : ∀ d ∈ khSl, wv base s' d = wv base s d) : KH base s' := by
  obtain ea := e 3592 (by simp)
  obtain eb := e 3664 (by simp)
  obtain ez := e 280 (by simp)
  obtain eo := e 3736 (by simp)
  obtain ec := e 3808 (by simp)
  refine ⟨?_, ?_, ?_, ?_, ez.trans h.zero, ?_, ?_, ?_, ?_⟩
  · rw [ea]; exact h.ta
  · show uf (wv base s' 3592) = _; rw [ea]; exact h.va
  · rw [eb]; exact h.tb
  · show uf (wv base s' 3664) = _; rw [eb]; exact h.vb
  · rw [eo]; exact h.to
  · show uf (wv base s' 3736) = _; rw [eo]; exact h.vo
  · rw [ec]; exact h.ct
  · rw [ec]; exact h.cv

/-- The constants survive what leaves their slots. -/
theorem KH.of_unch {base : Addr} {s s' : State} (h : KH base s) {Wl : List (Nat × Nat)}
    (U : Unch base Wl s.mem s'.mem) (hW : ∀ d ∈ khSl, ∀ w ∈ Wl, d + 8 * 9 ≤ w.1 ∨ w.1 + w.2 ≤ d) : KH base s' := by
  refine h.of_eq fun d hd => U.wordsVal (hW d hd) ?_
  simp only [khSl, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl <;> decide

/-- What the entry's conversion writes: `D`, `ACC` and the functions' own
working space. -/
abbrev entryW : List (Nat × Nat) := [(1288, 216), (2152, 72), (7616, 576)]

theorem montP_lt (x : Nat) : montP x < 2 ^ 522 :=
  Nat.lt_trans (Nat.mod_lt _ (show 0 < Spec.P521.curve.p by decide)) (by decide)

/-- The limbs' element, times `2⁴⁶⁶`, of a number in Montgomery's form. -/
theorem ofNat_montP (x : Nat) : (Fin.ofNat W.p (montP x * 2 ^ 466) : Fe W) = Fin.ofNat W.p x := by
  rw [show montP x = 2 ^ 576 * x % W.p by rw [montP, Nat.mul_comm]]; exact ofNat_in x

/-- The entry in `D`'s first two slots, in Montgomery's form, to limbs, and
`y` negated by the mask at `MS`. -/
theorem entryU_ok {s : State} {base : Addr} (hw : WsReg s base) (hK : KH base s)
    {x y : Nat} {cs : Bool} (hx : wv base s 1288 = montP x) (hy : wv base s 1360 = montP y)
    (hms : word s.mem base 3456 = maskOf cs) :
    WP isa (progs [toU (c.sl DX) (c.sl DX), toU (c.sl DY) (c.sl DY), subCall F (c.sl ACC) (c.sl ZERO) (c.sl DY),
      .block (ldAt .a7 wb MS ++ sel 9 (c.sl DY) (c.sl DY) (c.sl ACC))]) s fun s' =>
      Kp s s' ∧ Unch base entryW s.mem s'.mem ∧
      Tight (wv base s' 1288) ∧ Tight (wv base s' 1360) ∧
      ev base s' 1288 = Fin.ofNat W.p x ∧
      ev base s' 1360 = (if cs then -Fin.ofNat W.p y else Fin.ofNat W.p y) := by
  have hn := hw.nowrap
  obtain wm : ∀ {t t' : State}, t'.mem = t.mem → ∀ d, wv base t' d = wv base t d := fun h d => by
    show wordsVal _ base d 9 = wordsVal _ base d 9; rw [h]
  have hz : wv base s 280 = 0 := hK.zero
  show WP isa (.seq (toU 1288 1288) (.seq (toU 1360 1360)
    (.seq (subCall F 2152 280 1360) (.block (ldAt .a7 .s0 3456 ++ sel 9 1360 1360 2152))))) s _
  -- `x` to limbs.
  refine WP.seq (WP.mono (toU_ok hw (o := 1288) (a := 1288) (by decide) (by decide) (by decide)
    (by rw [hx]; exact montP_lt x) hK.ct hK.cv) fun s₁ ⟨k₁, t₁, v₁⟩ => ?_)
  rw [hx, ofNat_montP] at v₁
  obtain hw₁ := hw.of_kp k₁.kp
  obtain e₁ : ∀ d, d + 72 ≤ 1288 ∨ 1360 ≤ d → d + 72 ≤ 7616 → wv base s₁ d = wv base s d :=
    fun d h h' => keepR_wv k₁ (by simp only [List.mem_singleton, forall_eq]; omega_using [h]) h'
  obtain U₁ : Unch base [(1288, 72), (7616, 576)] s.mem s₁.mem := fun a ha => k₁.mem a ha
  -- `y` to limbs.
  refine WP.seq (WP.mono (toU_ok hw₁ (o := 1360) (a := 1360) (by decide) (by decide) (by decide)
    (by rw [e₁ _ (by decide) (by decide), hy]; exact montP_lt y)
    (by rw [e₁ _ (by decide) (by decide)]; exact hK.ct) (by rw [e₁ _ (by decide) (by decide)]; exact hK.cv))
    fun s₂ ⟨k₂, t₂, v₂⟩ => ?_)
  rw [e₁ _ (by decide) (by decide), hy, ofNat_montP] at v₂
  obtain hw₂ := hw₁.of_kp k₂.kp
  obtain e₂ : ∀ d, d + 72 ≤ 1360 ∨ 1432 ≤ d → d + 72 ≤ 7616 → wv base s₂ d = wv base s₁ d :=
    fun d h h' => keepR_wv k₂ (by simp only [List.mem_singleton, forall_eq]; omega_using [h]) h'
  obtain U₂ : Unch base [(1360, 72), (7616, 576)] s₁.mem s₂.mem := fun a ha => k₂.mem a ha
  obtain z₂ : wv base s₂ 280 = 0 := by rw [e₂ _ (by decide) (by decide), e₁ _ (by decide) (by decide), hz]
  obtain o₂ : wv base s₂ 3736 = wv base s 3736 := by rw [e₂ _ (by decide) (by decide), e₁ _ (by decide) (by decide)]
  obtain x₂ : wv base s₂ 1288 = wv base s₁ 1288 := e₂ _ (by decide) (by decide)
  -- `-y`.
  refine WP.seq (WP.mono (usubCall_ok hw₂ (o := 2152) (a := 280) (b := 1360) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by rw [z₂]; exact tight_zero) t₂) fun s₄ ⟨K₄, t₄, v₄⟩ => ?_)
  obtain hw₄ := hw₂.of_kp K₄.kp
  obtain k₄ := KeepR.of_call K₄
  obtain e₄ : ∀ d, d + 72 ≤ 2152 ∨ 2224 ≤ d → d + 72 ≤ 7616 → wv base s₄ d = wv base s₂ d :=
    fun d h h' => keepR_wv k₄ (by simp only [List.mem_singleton, forall_eq]; omega_using [h]) h'
  obtain U₄ : Unch base [(2152, 72), (7616, 576)] s₂.mem s₄.mem := fun a ha => k₄.mem a ha
  obtain vT : uf (wv base s₄ 2152) = -Fin.ofNat W.p y := by
    have := uf_sub (uv_le t₂) v₄
    rw [z₂, uf_zero, v₂] at this
    rw [this]; grind
  -- The sign.
  refine ldAt_ws hw₄ (d := 3456) (by decide) (by decide) fun s₅ u₅ => ?_
  obtain a7₅ : s₅.gpr .a7 = maskOf cs := by
    rw [u₅.gpr, U₄.word (by decide) (by decide), U₂.word (by decide) (by decide),
      U₁.word (by decide) (by decide), hms]
  obtain hw₅ := hw₄.of_rest (u₅.rest (ws := [.a7]) (by decide))
  refine WP.mono (sel_ok cs 9 hw₅ a7₅ (o := 1360) (a := 1360) (b := 2152)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    fun s₆ ⟨e₆, r₆, O₆⟩ => ?_
  obtain m₅ : ∀ d, wv base s₅ d = wv base s₄ d := wm u₅.mem
  obtain o₆ : ∀ d, d + 72 ≤ 1360 ∨ 1432 ≤ d → d + 72 ≤ 8192 → wv base s₆ d = wv base s₅ d := fun d h h' =>
    O₆.wordsVal (by omega_using [h]) (by omega_using [h'])
  obtain X₆ : wv base s₆ 1288 = wv base s₁ 1288 := by
    rw [o₆ _ (by decide) (by decide), m₅, e₄ _ (by decide) (by decide), x₂]
  obtain Y₆ : wv base s₆ 1360 = if cs then wv base s₄ 2152 else wv base s₂ 1360 := by
    rw [show wv base s₆ 1360 = if cs then wv base s₅ 2152 else wv base s₅ 1360 from e₆, m₅, m₅,
      e₄ 1360 (by decide) (by decide)]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact k₁.kp.trans (k₂.kp.trans (K₄.kp.trans
      (Kp.of_rest (((u₅.rest (ws := [.a7]) (by decide)).mono (by decide)).trans (r₆.mono (by decide)))
        (ws := [.a7, .t0, .t1]))))
  · exact (((U₁.trans U₂).trans U₄).trans (show Unch base [(1360, 8 * 9)] s₄.mem s₆.mem by
      rw [← u₅.mem]; exact O₆.unch)).cover (by decide)
  · rw [X₆]; exact t₁
  · rw [Y₆]; cases cs <;> [exact t₂; exact t₄]
  · show uf (wv base s₆ 1288) = _
    rw [X₆]; exact v₁
  · show uf (wv base s₆ 1360) = _
    rw [Y₆]; cases cs <;> [exact v₂; exact vT]

end

/-! ## A step -/

section

open VG VG.RISCV64 VG.RISCV64.Steps VG.Impl.Ecdsa.RISCV64.CombU VG.Proof.Mont VG.Impl.Ecdsa.RISCV64
open VG.Impl.Weierstrass VG.Impl.Weierstrass.RISCV64
open VG.Proof.Weierstrass VG.Proof.Weierstrass.RISCV64
open VG.Proof.Weierstrass.RISCV64.P521Unsat (uf Tight uv wv)
open VG.Proof.Ecdsa.RISCV64.P521.Window (PtOk ev copyPt_ok)
open VG.Impl.Ecdsa.RISCV64.WindowU (c)
open VG.Impl.Ecdsa.RISCV64.WindowA.Cfg (copyPt)
open VG.Proof.X25519.RISCV64 (Rest)
open VG.Spec.Weierstrass (Curve Fe Point)

/-- The table's point: `G` is twice it. -/
abbrev tP : Point W := ptN W VG.Proof.P521.hcomb6P

/-- The signed entry `E`, `y` negated for a clear top tooth, is `[v]P` when the table's entry
is `±[v]P`. -/
theorem entry_pt {E : Nat × Nat} {top : Bool} {v : Int}
    (h : zmul v tP = if top then ptN W E else negPt (ptN W E)) :
    Point.affine (Fin.ofNat W.p E.1) (if !top then -Fin.ofNat W.p E.2 else Fin.ofNat W.p E.2) = zmul v tP := by
  rw [h]
  cases top
  · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true, ptN, negPt]
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, ptN]

open VG.Proof.Weierstrass.RISCV64.P521Unsat (ufprog_ok ULay LInv uofN_ok)
open VG.Proof.Ecdsa.RISCV64.P521.Window (tight_zero uf_zero am3)
open VG.Impl.Ecdsa.RISCV64.WindowU (F S)

/-! ## One accumulator over the rounds: the formulas in place -/

/-- The slots of the formulas: zero, `a` and `b` in limbs, `R`, `D`, `T`, the
temporaries and `J`. -/
abbrev accSl : List Nat :=
  [280, 3592, 3664, 1072, 1144, 1216, 1288, 1360, 1432, 1504, 1576, 1648, 1720, 1792, 1864, 1936, 2008, 2080,
    3880, 3952, 4024]

theorem accLay : ULay (· ∈ accSl) :=
  ⟨by decide, fun x y hx hy => apart_of (n := 72) (l := accSl) (by decide) x hx y hy, by decide⟩

/-- A field program on the slots `accSl`, from the values the state holds. -/
theorem fp9_ok {s : State} {base : Addr} (hw : WsReg s base) (ops : List FOp) (V : List Nat)
    (hS : ∀ op ∈ ops, ∀ x ∈ op.out :: op.ins, x ∈ accSl) (hV : ∀ x ∈ V, x ∈ accSl)
    (ht : ∀ x ∈ V, Tight (wordsVal s.mem base x 9)) (hR : readsOk ops V = true) :
    WP isa (fprog F ops) s fun s' => KeepR 9 base (ops.map FOp.out) s s' ∧
      ∀ x ∈ validAfter ops V, Tight (wordsVal s'.mem base x 9) ∧ ev base s' x = runOps ops (fun y => ev base s y) x :=
  WP.mono (ufprog_ok accLay ops ⟨hw, hV, ht, fun _ _ => rfl⟩ hS hR)
    fun _ ⟨K, I⟩ => ⟨K, fun x hx => ⟨I.tight x hx, I.val x hx⟩⟩

/-- `R` and `TX`'s slot hold XYZZ coordinates of `A`: `(X, Y, ZZ)` and `ZZZ`, in limbs. -/
def ZAtU (base : Addr) (s : State) (A : Point W) : Prop :=
  (∀ x ∈ [1072, 1144, 1216, 1504], Tight (wordsVal s.mem base x 9)) ∧
    InvZ W (ev base s 1072) (ev base s 1144) (ev base s 1216) (ev base s 1504) A

theorem ZAtU.congr {base : Addr} {s t : State} {A : Point W}
    (e : ∀ x ∈ [1072, 1144, 1216, 1504], wordsVal t.mem base x 9 = wordsVal s.mem base x 9) (h : ZAtU base s A) :
    ZAtU base t A := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at e
  obtain ⟨e0, e1, e2, e3⟩ := e
  refine ⟨fun x hx => ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · rw [e0]; exact h.1 _ (by simp)
    · rw [e1]; exact h.1 _ (by simp)
    · rw [e2]; exact h.1 _ (by simp)
    · rw [e3]; exact h.1 _ (by simp)
  · simp only [ev]
    rw [show wordsVal t.mem base 1072 9 = _ from e0, show wordsVal t.mem base 1144 9 = _ from e1,
      show wordsVal t.mem base 1216 9 = _ from e2, show wordsVal t.mem base 1504 9 = _ from e3]
    exact h.2

/-- What the formulas write: `R`, `TX`'s slot and the temporaries past it, `J`'s old slots and the
functions' own working space. -/
abbrev fW : List (Nat × Nat) := [(1072, 216), (1504, 648), (3880, 216), (7616, 576)]

/-- `(R, ZZZ) += D` in place by the incomplete mixed addition, for `D` the affine point its first
two slots hold: when `Q` holds, an accumulator neither `O` nor it gives their sum. -/
theorem zmaddU_ok (hL : Law W) {s : State} {base : Addr} (hw : WsReg s base) {A : Point W} {Q : Prop}
    (hlt : ∀ x ∈ [1072, 1144, 1216, 1504, 1288, 1360], Tight (wordsVal s.mem base x 9))
    (hv : Q → ZAtU base s A ∧ Spec.Weierstrass.onCurve W A = true ∧
      Spec.Weierstrass.onCurve W (.affine (ev base s 1288) (ev base s 1360)) = true ∧
      A ≠ .infinity ∧ A ≠ .affine (ev base s 1288) (ev base s 1360)) :
    WP isa madd s fun s' => Kp s s' ∧ Unch base fW s.mem s'.mem ∧
      (∀ x ∈ [1072, 1144, 1216, 1504], Tight (wordsVal s'.mem base x 9)) ∧
      (Q → ZAtU base s' (Spec.Weierstrass.add A (.affine (ev base s 1288) (ev base s 1360)))) := by
  rw [madd, show acc = (⟨1072, 1144, 1216⟩ : Pt) from rfl, show c.pt DX DY DZ = (⟨1288, 1360, 1432⟩ : Pt) from rfl,
    show c.sl TX = 1504 from rfl]
  refine WP.mono (fp9_ok hw _ [1072, 1144, 1216, 1504, 1288, 1360] (by decide) (by decide) hlt (by decide))
    fun s' ⟨K, v⟩ => ?_
  have hva : ∀ x ∈ [1072, 1144, 1216, 1504], x ∈ validAfter (maddZIP S ⟨1072, 1144, 1216⟩ ⟨1288, 1360, 1432⟩ 1504)
      [1072, 1144, 1216, 1504, 1288, 1360] := by decide
  obtain ⟨l0, e0⟩ := v 1072 (hva _ (by simp))
  obtain ⟨l1, e1⟩ := v 1144 (hva _ (by simp))
  obtain ⟨l2, e2⟩ := v 1216 (hva _ (by simp))
  obtain ⟨l3, e3⟩ := v 1504 (hva _ (by simp))
  obtain bnd : ∀ x ∈ [1072, 1144, 1216, 1504], Tight (wordsVal s'.mem base x 9) := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact l0
    · exact l1
    · exact l2
    · exact l3
  refine ⟨K.kp, (show Unch base _ s.mem s'.mem from fun w hw => K.mem w hw).cover (by decide), bnd, fun hq => ?_⟩
  obtain ⟨za, hA, hE, hA0, hne⟩ := hv hq
  have hv := maddZIP_run S ⟨1072, 1144, 1216⟩ ⟨1288, 1360, 1432⟩ 1504 (fun w => ev base s w) (by decide)
  refine ⟨bnd, ?_⟩
  rw [Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq] at hv
  obtain ⟨vx, vy, vz, vzz⟩ := hv
  simp only at vx vy vz vzz
  rw [e0, e1, e2, e3, vx, vy, vz, vzz]
  exact InvZ.maddAny hL hA hE za.2 hA0 hne

/-- `(R, ZZZ)` doubled in place, for any `a` (in limbs at `UA`). -/
theorem zdblU_ok (hL : Law W) {s : State} {base : Addr} (hw : WsReg s base) (hK : KH base s) {A : Point W}
    (za : ZAtU base s A) (hA : Spec.Weierstrass.onCurve W A = true) :
    WP isa (fprog F (dblZAIP S acc (c.sl TX))) s fun s' => Kp s s' ∧ Unch base fW s.mem s'.mem ∧
      ZAtU base s' (Spec.Weierstrass.add A A) := by
  rw [show acc = (⟨1072, 1144, 1216⟩ : Pt) from rfl, show c.sl TX = 1504 from rfl]
  refine WP.mono (fp9_ok hw _ [1072, 1144, 1216, 1504, 3592] (by decide) (by decide)
    (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact za.1 _ (by simp)
      · exact za.1 _ (by simp)
      · exact za.1 _ (by simp)
      · exact za.1 _ (by simp)
      · exact hK.ta)
    (by decide)) fun s' ⟨K, v⟩ => ?_
  have hv := dblZAIP_run S ⟨1072, 1144, 1216⟩ 1504 (fun w => ev base s w) (by decide)
  have hva : ∀ x ∈ [1072, 1144, 1216, 1504], x ∈ validAfter (dblZAIP S ⟨1072, 1144, 1216⟩ 1504)
      [1072, 1144, 1216, 1504, 3592] := by decide
  obtain ⟨l0, e0⟩ := v 1072 (hva _ (by simp))
  obtain ⟨l1, e1⟩ := v 1144 (hva _ (by simp))
  obtain ⟨l2, e2⟩ := v 1216 (hva _ (by simp))
  obtain ⟨l3, e3⟩ := v 1504 (hva _ (by simp))
  refine ⟨K.kp, (show Unch base _ s.mem s'.mem from fun w hw => K.mem w hw).cover (by decide), ?_, ?_⟩
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact l0
    · exact l1
    · exact l2
    · exact l3
  · rw [Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq] at hv
    obtain ⟨vx, vy, vz, vzz⟩ := hv
    simp only at vx vy vz vzz
    rw [e0, e1, e2, e3, vx, vy, vz, vzz, show S.a = 3592 from rfl, hK.va]
    exact InvZ.dblAny hL hA za.2

/-- `R` to homogeneous coordinates in place: a triple of the sum, for a sum other than `O`. -/
theorem ztohU_ok (hL : Law W) {s : State} {base : Addr} (hw : WsReg s base) {A : Point W} {Q : Prop}
    (hlt : ∀ x ∈ [1072, 1144, 1216, 1504], Tight (wordsVal s.mem base x 9)) (za : Q → ZAtU base s A ∧ A ≠ .infinity) :
    WP isa (fprog F (ztohIP acc (c.sl TX))) s fun s' => Kp s s' ∧ Unch base fW s.mem s'.mem ∧
      (∀ x ∈ [1072, 1144, 1216], Tight (wordsVal s'.mem base x 9)) ∧ (Q → PtOk base s' (c.pt RX RY RZ) A) := by
  rw [show acc = (⟨1072, 1144, 1216⟩ : Pt) from rfl, show c.sl TX = 1504 from rfl]
  refine WP.mono (fp9_ok hw _ [1072, 1144, 1216, 1504] (by decide) (by decide) hlt (by decide))
    fun s' ⟨K, v⟩ => ?_
  have hv := ztohIP_run ⟨1072, 1144, 1216⟩ 1504 (fun w => ev base s w) (by decide)
  have hva : ∀ x ∈ [1072, 1144, 1216], x ∈ validAfter (ztohIP ⟨1072, 1144, 1216⟩ 1504) [1072, 1144, 1216, 1504] := by
    decide
  obtain ⟨l0, e0⟩ := v 1072 (hva _ (by simp))
  obtain ⟨l1, e1⟩ := v 1144 (hva _ (by simp))
  obtain ⟨l2, e2⟩ := v 1216 (hva _ (by simp))
  refine ⟨K.kp, (show Unch base _ s.mem s'.mem from fun w hw => K.mem w hw).cover (by decide), fun x hx => ?_,
    fun hq => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact l0
    · exact l1
    · exact l2
  obtain ⟨za, hA0⟩ := za hq
  refine ⟨?_, l0, l1, l2⟩
  show Rep W (ev base s' 1072) (ev base s' 1144) (ev base s' 1216) A
  rw [Prod.mk.injEq, Prod.mk.injEq] at hv
  obtain ⟨vx, vy, vz⟩ := hv
  simp only at vx vy vz
  rw [e0, e1, e2, vx, vy, vz]
  rcases invZ_toh hL za.2 with h | ⟨h, -⟩
  · exact h
  · exact absurd h hA0

end


/-! ## The rounds -/

section

open VG VG.RISCV64 VG.RISCV64.Steps VG.Impl.Ecdsa.RISCV64.CombU VG.Proof.Mont VG.Impl.Ecdsa.RISCV64
open VG.Impl.Weierstrass VG.Impl.Weierstrass.RISCV64
open VG.Proof.Weierstrass VG.Proof.Weierstrass.RISCV64
open VG.Proof.Weierstrass.RISCV64.P521Unsat (uf Tight uv wv)
open VG.Proof.Ecdsa.RISCV64.P521.Window (PtOk ev)
open VG.Impl.Ecdsa.RISCV64.WindowU (c UONE)
open VG.Proof.X25519.RISCV64 (Rest)
open VG.Proof.Ecdsa.RISCV64.CombS (TabS)
open VG.Spec.Weierstrass (Curve Fe Point)

/-- What an entry writes: `D`, `ACC`, the top tooth's mask and the functions' own working space. -/
abbrev entW : List (Nat × Nat) := [(1288, 216), (2152, 72), (3456, 8), (7616, 576)]

/-- A full comb's entry, in limbs: `[hDig B 6 2 j i]P`, from row `j`. -/
theorem entFullU_ok (hL : Law W) {s : State} {base T : Addr} (hws : WsReg s base) (hK : KH base s) {pos j : Nat}
    (hpos : pos < 576) (h0 : s.gpr .t0 = BitVec.ofNat 64 pos) (h1 : s.gpr .s1 = BitVec.ofNat 64 j) (hj : j < 43)
    (h4 : s.gpr .s4 = T) (hT : TabS 24840 tabWords s base T) {B i : Nat}
    (hB : ∀ b < 11, (bOf s.mem base).testBit (pos + b) = B.testBit (12 * j + i + b)) :
    WP isa (entry 6 rowFull ((List.range 18).flatMap scanFull)) s fun s' =>
      Kp s s' ∧ Unch base entW s.mem s'.mem ∧ Tight (wv base s' 1288) ∧ Tight (wv base s' 1360) ∧
      Point.affine (ev base s' 1288) (ev base s' 1360) = zmul (hDig B 6 2 j i) tP := by
  rw [entry]
  refine WP.seq (WP.mono (selFull_ok hws hpos h0 h1 hj h4 hT hB) fun s₁ ⟨x₁, y₁, m₁, U₁, r₁⟩ => ?_)
  refine WP.mono (entryU_ok (hws.of_rest r₁) (hK.of_unch U₁ (by decide)) x₁ y₁ m₁)
    fun s₂ ⟨K₂, U₂, tx, ty, ex, ey⟩ => ?_
  refine ⟨(Kp.of_rest r₁).trans K₂, (U₁.trans U₂).cover (by decide), tx, ty, ?_⟩
  rw [ex, ey]
  refine entry_pt ?_
  rw [hDig_pt (hambOk_of_gRowsS (VG.Proof.P521.hcomb6sRows hL)) (by decide) hj B i]
  have tk : (Impl.P521.hcomb6s.take 43).getD j [] = Impl.P521.hcomb6s.getD j [] := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hj, ↓reduceIte]
  simp only [combAt, tk]

/-- The top comb's entry, in limbs: `[gDig B 258 3 i]P`, from row 43. -/
theorem entTopU_ok (hL : Law W) {s : State} {base T : Addr} (hws : WsReg s base) (hK : KH base s) {pos : Nat}
    (hpos : pos < 576) (h0 : s.gpr .t0 = BitVec.ofNat 64 pos) (h4 : s.gpr .s4 = T)
    (hT : TabS 24840 tabWords s base T) {B i : Nat}
    (hB : ∀ b < 5, (bOf s.mem base).testBit (pos + b) = (B >>> (2 * (43 * 6))).testBit (6 * 0 + i + b)) :
    WP isa (entry 3 rowTop ((List.range 18).flatMap scanTop)) s fun s' =>
      Kp s s' ∧ Unch base entW s.mem s'.mem ∧ Tight (wv base s' 1288) ∧ Tight (wv base s' 1360) ∧
      Point.affine (ev base s' 1288) (ev base s' 1360) = zmul (gDig B (43 * 6) 3 i) tP := by
  rw [entry]
  refine WP.seq (WP.mono (selTop_ok hws hpos h0 h4 hT hB) fun s₁ ⟨x₁, y₁, m₁, U₁, r₁⟩ => ?_)
  refine WP.mono (entryU_ok (hws.of_rest r₁) (hK.of_unch U₁ (by decide)) x₁ y₁ m₁)
    fun s₂ ⟨K₂, U₂, tx, ty, ex, ey⟩ => ?_
  refine ⟨(Kp.of_rest r₁).trans K₂, (U₁.trans U₂).cover (by decide), tx, ty, ?_⟩
  rw [ex, ey]
  exact entry_pt (top_entryD (VG.Proof.P521.hcomb6sRows hL) B i)

/-- What the rounds read, as the body's start `s₀` holds it. -/
structure UPre (base T : Addr) (s₀ : State) : Prop where
  s4 : s₀.gpr .s4 = T
  kh : KH base s₀

/-- What the rounds write. -/
abbrev roundW : List (Nat × Nat) := [(1072, 1152), (3456, 8), (3880, 216), (7616, 576)]

/-- At counter `s1 = j` in a round: the accumulator holds `[z]P` when `Q`. -/
structure SInv (base T : Addr) (s₀ s : State) (Q : Prop) (z : Int) (j : Nat) : Prop where
  ws : WsReg s base
  ctr : s.gpr .s1 = BitVec.ofNat 64 j
  keep : Kc s₀ s
  unch : Unch base roundW s₀.mem s.mem
  tab : TabS 24840 tabWords s base T
  bnd : ∀ x ∈ [1072, 1144, 1216, 1504], Tight (wordsVal s.mem base x 9)
  acc : Q → ZAtU base s (zmul z tP)

/-- Comb `j - 1` of round `i`: `s1 -= 1`, its entry added, for a sum `[z]P`
neither `O` nor the entry. -/
theorem stepU_ok (hL : Law W) {base T : Addr} {s₀ : State} (hP : UPre base T s₀) {i j : Nat} (hi : i < 2)
    (hj1 : 1 ≤ j) (hj : j ≤ 43) {z : Int} {Q Q' : Prop} {s : State} (hI : SInv base T s₀ s Q z j)
    (hQ : Q' → Q)
    (hs : Q' → zmul z tP ≠ .infinity ∧ zmul z tP ≠ zmul (hDig (bOf s₀.mem base) 6 2 (j - 1) i) tP) :
    WP isa (step i) s fun s' => SInv base T s₀ s' Q' (z + hDig (bOf s₀.mem base) 6 2 (j - 1) i) (j - 1) := by
  have hn := hI.ws.nowrap
  obtain hP0 := (VG.Proof.P521.hcomb6sRows hL).onP
  obtain hB : bOf s.mem base = bOf s₀.mem base := hI.unch.wordsVal (by decide) (by decide)
  rw [step]
  refine WP.seq (wp_decCounter hj1 hI.ctr fun s₁ u₁ => wp_li (imm := 12) (by decide) fun s₂ u₂ =>
    wp_mul fun s₃ u₃ => wp_addi (imm := i) (by omega_using [hi]) fun s₄ u₄ => WP.block_nil ?_)
  obtain r₄ : Rest [.s1, .t1, .t0] s s₄ :=
    ((u₁.rest (ws := [.s1, .t1, .t0]) (by decide)).trans ((u₂.rest (ws := [.s1, .t1, .t0]) (by decide)).trans
    ((u₃.rest (ws := [.s1, .t1, .t0]) (by decide)).trans (u₄.rest (ws := [.s1, .t1, .t0]) (by decide))))).mono
      (by decide)
  obtain m₄ : s₄.mem = s.mem := by rw [u₄.mem, u₃.mem, u₂.mem, u₁.mem]
  obtain hw₄ := hI.ws.of_kc (Kc.of_rest r₄)
  obtain c₄ : s₄.gpr .s1 = BitVec.ofNat 64 (j - 1) := by
    rw [u₄.other .s1 (by decide), u₃.other .s1 (by decide), u₂.other .s1 (by decide), u₁.gpr]
  obtain p₄ : s₄.gpr .t0 = BitVec.ofNat 64 (12 * (j - 1) + i) := by
    rw [u₄.gpr, u₃.gpr, u₂.other .s1 (by decide), u₁.gpr, u₂.gpr,
      bv_mul (by omega_using [hj]) (by decide) (by omega_using [hj]), BitVec.ofNat_add_ofNat,
      Nat.mul_comm]
  obtain e4 : s₄.gpr .s4 = T := by
    rw [r₄.gpr _ (by decide), hI.keep.gpr _ (by decide) (by decide), hP.s4]
  obtain hT₄ : TabS 24840 tabWords s₄ base T := hI.tab.of_mem r₄.rd fun x _ => by rw [m₄]
  obtain U₄ : Unch base roundW s₀.mem s₄.mem := by rw [m₄]; exact hI.unch
  obtain hK₄ : KH base s₄ := hP.kh.of_unch U₄ (by decide)
  -- The entry.
  refine WP.seq (WP.mono (entFullU_ok hL hw₄ hK₄ (pos := 12 * (j - 1) + i) (by omega_using [hj, hi]) p₄ c₄
    (by omega_using [hj, hj1]) e4 hT₄ (B := bOf s₀.mem base) (i := i) (fun b _ => by rw [m₄, hB]))
    fun s₅ ⟨K₅, U₅, tx₅, ty₅, pt₅⟩ => ?_)
  obtain hw₅ := hw₄.of_kp K₅
  obtain e₅ : ∀ x ∈ [1072, 1144, 1216, 1504], wordsVal s₅.mem base x 9 = wordsVal s.mem base x 9 := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rw [← m₄]
    rcases hx with rfl | rfl | rfl | rfl <;> exact U₅.wordsVal (by decide) (by decide)
  -- The addition.
  refine WP.mono (zmaddU_ok hL hw₅ (Q := Q') (A := zmul z tP) (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [e₅ 1072 (by simp)]; exact hI.bnd _ (by simp)
      · rw [e₅ 1144 (by simp)]; exact hI.bnd _ (by simp)
      · rw [e₅ 1216 (by simp)]; exact hI.bnd _ (by simp)
      · rw [e₅ 1504 (by simp)]; exact hI.bnd _ (by simp)
      · exact tx₅
      · exact ty₅)
    (fun hq => ⟨(hI.acc (hQ hq)).congr e₅, hL.onCurve_zmul hP0 _, by rw [pt₅]; exact hL.onCurve_zmul hP0 _,
      (hs hq).1, by rw [pt₅]; exact (hs hq).2⟩))
    fun s₆ ⟨K₆, U₆, bnd₆, za₆⟩ => ?_
  refine ⟨hw₅.of_kp K₆, by rw [K₆.gpr _ (by decide), K₅.gpr _ (by decide), c₄],
    ((hI.keep.trans (Kc.of_rest r₄)).trans K₅.kc).trans K₆.kc,
    ((U₄.trans U₅).trans U₆).cover (by decide),
    (hT₄.of_unch K₅.rd (by decide) U₅).of_unch K₆.rd (by decide) U₆, bnd₆, fun hq => ?_⟩
  have z6 := za₆ hq
  rw [pt₅, hL.add_zmul hP0] at z6
  exact z6

/-- A round's full combs from `42` down. -/
theorem stepLoopU_ok (hL : Law W) {base T : Addr} {s₀ : State} (hP : UPre base T s₀) {i : Nat} (hi : i < 2)
    (f : Nat → Int) (hf : ∀ j, 1 ≤ j → j ≤ 43 → f (j - 1) = f j + hDig (bOf s₀.mem base) 6 2 (j - 1) i)
    (Q : Nat → Prop) (hQ : ∀ j, 1 ≤ j → j ≤ 43 → Q (j - 1) → Q j)
    (hs : ∀ j, 1 ≤ j → j ≤ 43 → Q (j - 1) → zmul (f j) tP ≠ .infinity ∧
      zmul (f j) tP ≠ zmul (hDig (bOf s₀.mem base) 6 2 (j - 1) i) tP)
    {s : State} (hI : SInv base T s₀ s (Q 43) (f 43) 43) :
    WP isa (.loop (step i) more) s fun s' => SInv base T s₀ s' (Q 0) (f 0) 0 := by
  refine countLoop_ok (Inv := fun j s' => SInv base T s₀ s' (Q j) (f j) j) (fun j s' hi' => hi'.ctr)
    (fun j s' h1 h2 hi' => ?_) (fun s' hi' => hi') (by decide) (by decide) hI
  refine WP.mono (stepU_ok hL hP hi h1 h2 hi' (hQ j h1 h2) (hs j h1 h2)) fun t ht => ?_
  rw [hf j h1 h2]; exact ht

/-- Round `i`'s top comb: its entry loaded into the accumulator (`fst`), or
added to `[z]P`, neither `O` nor the entry. -/
theorem topU_ok (hL : Law W) {base T : Addr} {s₀ : State} (hP : UPre base T s₀) {i : Nat} (hi : i < 2)
    {fst : Bool} {s : State} {j₀ : Nat} {z : Int} (hws : WsReg s base) (hc : s.gpr .s1 = BitVec.ofNat 64 j₀)
    (hk : Kc s₀ s) (hu : Unch base roundW s₀.mem s.mem) (hT : TabS 24840 tabWords s base T)
    (hacc : fst = false → ZAtU base s (zmul z tP) ∧ zmul z tP ≠ .infinity ∧
      zmul z tP ≠ zmul (gDig (bOf s₀.mem base) (43 * 6) 3 i) tP) :
    WP isa (top i fst) s fun s' =>
      SInv base T s₀ s' True ((if fst then 0 else z) + gDig (bOf s₀.mem base) (43 * 6) 3 i) j₀ := by
  have hn := hws.nowrap
  obtain hP0 := (VG.Proof.P521.hcomb6sRows hL).onP
  obtain hB : bOf s.mem base = bOf s₀.mem base := hu.wordsVal (by decide) (by decide)
  rw [top, show liAt .t0 (516 + i) = [.li .t0 ((516 + i : Nat) : Int)] by
      simp only [liAt, show 516 + i < 2048 by omega_using [hi], ↓reduceIte]]
  refine WP.seq (wp_li (by omega_using [hi]) fun s₁ u₁ => WP.block_nil ?_)
  obtain r₁ : Rest [.t0] s s₁ := u₁.rest (by decide)
  obtain hw₁ := hws.of_rest r₁
  obtain e4 : s₁.gpr .s4 = T := by rw [r₁.gpr _ (by decide), hk.gpr _ (by decide) (by decide), hP.s4]
  obtain hT₁ : TabS 24840 tabWords s₁ base T := hT.of_mem r₁.rd fun x _ => by rw [u₁.mem]
  obtain U₁ : Unch base roundW s₀.mem s₁.mem := by rw [u₁.mem]; exact hu
  obtain hK₁ : KH base s₁ := hP.kh.of_unch U₁ (by decide)
  -- The entry.
  refine WP.seq (WP.mono (entTopU_ok hL hw₁ hK₁ (pos := 516 + i) (by omega_using [hi]) u₁.gpr e4 hT₁
    (B := bOf s₀.mem base) (i := i) (fun b _ => by
      rw [u₁.mem, hB, Nat.testBit_shiftRight, show 2 * (43 * 6) + (6 * 0 + i + b) = 516 + i + b by omega_using []]))
    fun s₂ ⟨K₂, U₂, tx₂, ty₂, pt₂⟩ => ?_)
  obtain hw₂ := hw₁.of_kp K₂
  obtain U₁₂ : Unch base roundW s₀.mem s₂.mem := (U₁.trans U₂).cover (by decide)
  obtain hT₂ := hT₁.of_unch K₂.rd (by decide) U₂
  obtain k₂ : Kc s₀ s₂ := (hk.trans (Kc.of_rest r₁)).trans K₂.kc
  obtain c₂ : s₂.gpr .s1 = BitVec.ofNat 64 j₀ := by rw [K₂.gpr _ (by decide), r₁.gpr _ (by decide), hc]
  obtain hK₂ : KH base s₂ := hK₁.of_unch U₂ (by decide)
  cases fst with
  | true =>
    simp only [↓reduceIte, Int.zero_add]
    -- `R = (x, y, 1)`, `ZZZ = 1`.
    rw [show c.sl RX = 1072 from rfl, show c.sl DX = 1288 from rfl, show c.sl RY = 1144 from rfl,
      show c.sl DY = 1360 from rfl, show c.sl RZ = 1216 from rfl, show c.sl UONE = 3736 from rfl,
      show c.sl TX = 1504 from rfl, List.append_assoc, List.append_assoc]
    refine WP.block_append (WP.mono (copy_ok 9 hw₂ (o := 1072) (a := 1288) (by decide) (by decide) (by decide)
      (by decide) (by decide)) fun s₃ ⟨e₃, r₃, O₃⟩ => ?_)
    obtain hw₃ := hw₂.of_rest r₃
    refine WP.block_append (WP.mono (copy_ok 9 hw₃ (o := 1144) (a := 1360) (by decide) (by decide) (by decide)
      (by decide) (by decide)) fun s₄ ⟨e₄, r₄, O₄⟩ => ?_)
    obtain hw₄ := hw₃.of_rest r₄
    refine WP.block_append (WP.mono (copy_ok 9 hw₄ (o := 1216) (a := 3736) (by decide) (by decide) (by decide)
      (by decide) (by decide)) fun s₅ ⟨e₅, r₅, O₅⟩ => ?_)
    obtain hw₅ := hw₄.of_rest r₅
    refine WP.mono (copy_ok 9 hw₅ (o := 1504) (a := 3736) (by decide) (by decide) (by decide)
      (by decide) (by decide)) fun s₆ ⟨e₆, r₆, O₆⟩ => ?_
    obtain U₆ : Unch base [(1072, 72), (1144, 72), (1216, 72), (1504, 72)] s₂.mem s₆.mem :=
      ((O₃.unch.trans O₄.unch).trans O₅.unch).trans O₆.unch
    obtain v0 : wordsVal s₆.mem base 1072 9 = wordsVal s₂.mem base 1288 9 := by
      rw [O₆.wordsVal (by omega_using []) (by omega_using []), O₅.wordsVal (by omega_using []) (by omega_using []),
        O₄.wordsVal (by omega_using []) (by omega_using []), e₃]
    obtain v1 : wordsVal s₆.mem base 1144 9 = wordsVal s₂.mem base 1360 9 := by
      rw [O₆.wordsVal (by omega_using []) (by omega_using []), O₅.wordsVal (by omega_using []) (by omega_using []), e₄,
        O₃.wordsVal (by omega_using []) (by omega_using [])]
    obtain v2 : wordsVal s₆.mem base 1216 9 = wordsVal s₂.mem base 3736 9 := by
      rw [O₆.wordsVal (by omega_using []) (by omega_using []), e₅, O₄.wordsVal (by omega_using []) (by omega_using []),
        O₃.wordsVal (by omega_using []) (by omega_using [])]
    obtain v3 : wordsVal s₆.mem base 1504 9 = wordsVal s₂.mem base 3736 9 := by
      rw [e₆, O₅.wordsVal (by omega_using []) (by omega_using []), O₄.wordsVal (by omega_using []) (by omega_using []),
        O₃.wordsVal (by omega_using []) (by omega_using [])]
    obtain r₆ : Rest [.t0] s₂ s₆ := ((r₃.trans r₄).trans (r₅.trans r₆)).mono (by decide)
    obtain bnd₆ : ∀ x ∈ [1072, 1144, 1216, 1504], Tight (wordsVal s₆.mem base x 9) := by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · rw [v0]; exact tx₂
      · rw [v1]; exact ty₂
      · rw [v2]; exact hK₂.to
      · rw [v3]; exact hK₂.to
    refine ⟨hw₂.of_rest r₆, by rw [r₆.gpr _ (by decide), c₂], k₂.trans (Kc.of_rest r₆),
      (U₁₂.trans U₆).cover (by decide), hT₂.of_unch r₆.rd (by decide) U₆, bnd₆, fun _ => ⟨bnd₆, ?_⟩⟩
    obtain o₂ : uf (wordsVal s₂.mem base 3736 9) = 1 := hK₂.vo
    show InvZ W (uf (wordsVal s₆.mem base 1072 9)) (uf (wordsVal s₆.mem base 1144 9))
      (uf (wordsVal s₆.mem base 1216 9)) (uf (wordsVal s₆.mem base 1504 9)) _
    rw [v0, v1, v2, v3, o₂, ← pt₂]
    exact InvZ.of_rep1 (rep_affine' hL _ _)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨za, n0, n1⟩ := hacc rfl
    obtain e₂ : ∀ x ∈ [1072, 1144, 1216, 1504], wordsVal s₂.mem base x 9 = wordsVal s.mem base x 9 := by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rw [← show s₁.mem = s.mem from u₁.mem]
      rcases hx with rfl | rfl | rfl | rfl <;> exact U₂.wordsVal (by decide) (by decide)
    obtain za₂ := za.congr e₂
    refine WP.mono (zmaddU_ok hL hw₂ (Q := True) (A := zmul z tP) (fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
        · exact za₂.1 _ (by simp)
        · exact za₂.1 _ (by simp)
        · exact za₂.1 _ (by simp)
        · exact za₂.1 _ (by simp)
        · exact tx₂
        · exact ty₂)
      (fun _ => ⟨za₂, hL.onCurve_zmul hP0 _, by rw [pt₂]; exact hL.onCurve_zmul hP0 _, n0,
        by rw [pt₂]; exact n1⟩))
      fun s₃ ⟨K₃, U₃, bnd₃, za₃⟩ => ?_
    obtain za₃ := za₃ trivial
    rw [pt₂, hL.add_zmul hP0] at za₃
    exact ⟨hw₂.of_kp K₃, by rw [K₃.gpr _ (by decide), c₂], k₂.trans K₃.kc, (U₁₂.trans U₃).cover (by decide),
      hT₂.of_unch K₃.rd (by decide) U₃, bnd₃, fun _ => za₃⟩

/-- Round `i`: the top comb, then the full combs from `42` down. -/
theorem roundU_ok (hL : Law W) {base T : Addr} {s₀ : State} (hP : UPre base T s₀) {i : Nat} (hi : i < 2)
    {fst : Bool} {s : State} {j₀ : Nat} {z : Int} (hws : WsReg s base) (hc : s.gpr .s1 = BitVec.ofNat 64 j₀)
    (hk : Kc s₀ s) (hu : Unch base roundW s₀.mem s.mem) (hT : TabS 24840 tabWords s base T)
    (hacc : fst = false → ZAtU base s (zmul z tP) ∧ zmul z tP ≠ .infinity ∧
      zmul z tP ≠ zmul (gDig (bOf s₀.mem base) (43 * 6) 3 i) tP)
    (Q : Nat → Prop) (hQ : ∀ j, 1 ≤ j → j ≤ 43 → Q (j - 1) → Q j)
    (hs : ∀ j, 1 ≤ j → j ≤ 43 → Q (j - 1) →
      zmul ((if fst then 0 else z) + gPart (bOf s₀.mem base) (sTs 6 43 3) i j) tP ≠ .infinity ∧
      zmul ((if fst then 0 else z) + gPart (bOf s₀.mem base) (sTs 6 43 3) i j) tP ≠
        zmul (hDig (bOf s₀.mem base) 6 2 (j - 1) i) tP) :
    WP isa (round i fst) s fun s' =>
      SInv base T s₀ s' (Q 0) ((if fst then 0 else z) + gPart (bOf s₀.mem base) (sTs 6 43 3) i 0) 0 := by
  rw [round]
  refine WP.seq (WP.mono (topU_ok hL hP hi hws hc hk hu hT hacc) fun u Iu => ?_)
  refine WP.seq (wp_li (by decide) fun v uv => WP.block_nil ?_)
  obtain rv : Rest [.s1] u v := uv.rest (by decide)
  obtain Iv : SInv base T s₀ v (Q 43)
      ((if fst then 0 else z) + gPart (bOf s₀.mem base) (sTs 6 43 3) i 43) 43 := by
    rw [gPart_topS]
    exact ⟨Iu.ws.of_kc (Kc.of_rest rv), uv.gpr, Iu.keep.trans (Kc.of_rest rv), by rw [uv.mem]; exact Iu.unch,
      Iu.tab.of_mem rv.rd fun x _ => by rw [uv.mem], fun x hx => by rw [uv.mem]; exact Iu.bnd x hx,
      fun _ => (Iu.acc trivial).congr fun x _ => by rw [uv.mem]⟩
  exact stepLoopU_ok hL hP hi (fun j => (if fst then 0 else z) + gPart (bOf s₀.mem base) (sTs 6 43 3) i j)
    (fun j h1 h2 => by simp only [gPart_stepS h1 h2, Int.add_assoc]) Q hQ hs Iv

end
section

open VG VG.RISCV64 VG.RISCV64.Steps VG.Impl.Ecdsa.RISCV64.CombU VG.Proof.Mont VG.Impl.Ecdsa.RISCV64
open VG.Impl.Weierstrass VG.Impl.Weierstrass.RISCV64
open VG.Proof.Weierstrass VG.Proof.Weierstrass.RISCV64
open VG.Proof.Weierstrass.RISCV64.P521Unsat (uf Tight uv wv)
open VG.Proof.Ecdsa.RISCV64.P521.Window (PtOk ev)
open VG.Impl.Ecdsa.RISCV64.WindowU (c UA UB UONE UC)
open VG.Proof.X25519.RISCV64 (Rest)
open VG.Spec.Weierstrass (Curve Fe Point)

/-! ## `B = k + c₀` -/

/-- `k`'s words, but past its nine. -/
abbrev kLow (m : Mem) (base : Addr) (j : Nat) : Nat := wordsVal m base 2296 (min j 9)

/-- `t0` = word `m` of `k`, zero past its nine. -/
theorem loadK_ok {is : List Instr} {Q : State → Prop} {s : State} {base : Addr} (hw : WsReg s base) {m : Nat}
    (k : ∀ s', Rest [.t0] s s' → s'.mem = s.mem →
      (s'.gpr .t0).toNat = (if m < 9 then (word s.mem base (2296 + 8 * m)).toNat else 0) → WP isa (.block is) s' Q) :
    WP isa (.block ((if m < 9 then ldAt .t0 wb (2296 + 8 * m) else [.li .t0 0]) ++ is)) s Q := by
  by_cases h : m < 9
  · simp only [h, ↓reduceIte]
    exact VG.Proof.Weierstrass.RISCV64.ldAt_ws hw (d := 2296 + 8 * m) (by omega_using [h]) (by omega_using [])
      fun s' u => k s' (u.rest (by decide)) u.mem (by rw [u.gpr, ite_t h])
  · simp only [h, ↓reduceIte, List.cons_append, List.nil_append]
    exact wp_li (imm := 0) (by decide) fun s' u => k s' (u.rest (by decide)) u.mem (by rw [u.gpr, ite_f h]; rfl)

/-- Words `0 … m - 1` of `k + c₀`, for `c₀`'s at `DX`, to `KC`'s slot, with the
carry in `t3`. -/
theorem addWords_ok : ∀ (m : Nat), m ≤ 10 → ∀ {s : State} {base : Addr}, WsReg s base →
    WP isa (.block (Impl.Ecdsa.RISCV64.CombH.Cfg.addWords c m)) s fun s' =>
      wordsVal s'.mem base 3376 m + 2 ^ (64 * m) * (s'.gpr .t3).toNat =
        kLow s.mem base m + wordsVal s.mem base 1288 m ∧
      (s'.gpr .t3).toNat ≤ 1 ∧ Rest [.t0, .t1, .t2, .t3, .t4] s s' ∧ Outside base 3376 (8 * m) s.mem s'.mem
  | 0, _, s, base, hw => by
    rw [Impl.Ecdsa.RISCV64.CombH.Cfg.addWords]
    refine wp_li (imm := 0) (by decide) fun s' u => WP.block_nil ⟨?_, ?_, u.rest (by decide), ?_⟩
    · rw [u.gpr]; simp [wordsVal, kLow]
    · rw [u.gpr]; decide
    · rw [u.mem]; exact Outside.refl _ _ _ _
  | m + 1, hm, s, base, hw => by
    have hn := hw.nowrap
    rw [Impl.Ecdsa.RISCV64.CombH.Cfg.addWords]
    refine WP.block_append (WP.mono (addWords_ok m (by omega_using [hm]) hw) fun s₁ ⟨v₁, c₁, r₁, O₁⟩ => ?_)
    obtain hw₁ := hw.of_rest r₁
    rw [Impl.Ecdsa.RISCV64.CombH.Cfg.addWord, show c.n = 9 from rfl, show c.sl K = 2296 from rfl,
      show c.sl DX = 1288 from rfl, show c.sl Comb.KC = 3376 from rfl,
      VG.Proof.Weierstrass.RISCV64.ldAt_lo (show 1288 + 8 * m < 2048 by omega_using [hm])]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [← List.append_nil (sdAt .t0 wb (3376 + 8 * m))]
    refine loadK_ok hw₁ fun s₂ r₂ m₂ k₂ => ?_
    obtain hw₂ := hw₁.of_rest r₂
    refine VG.Proof.Weierstrass.RISCV64.ld_ws hw₂ (d := 1288 + 8 * m) (by omega_using [hm]) (by omega_using [])
      fun s₃ u₃ => ?_
    refine wp_add fun s₄ u₄ => wp_sltu fun s₅ u₅ => wp_add fun s₆ u₆ => wp_sltu fun s₇ u₇ => ?_
    refine wp_or fun s₈ u₈ => ?_
    obtain hw₈ : WsReg s₈ base := hw₂.of_rest ((u₃.rest (ws := [.t0, .t1, .t2, .t3, .t4]) (by decide)).trans
      ((u₄.rest (by decide)).trans ((u₅.rest (by decide)).trans ((u₆.rest (by decide)).trans
      ((u₇.rest (by decide)).trans (u₈.rest (by decide)))))))
    refine VG.Proof.Weierstrass.RISCV64.sdAt_ws hw₈ (d := 3376 + 8 * m) (by decide) (by omega_using [hm]) (by omega_using [])
      fun s₉ u₉ => WP.block_nil ?_
    -- The values.
    have a0 : s₃.gpr .t0 = s₂.gpr .t0 := u₃.other _ (by decide)
    have a1 : s₃.gpr .t1 = word s₂.mem base (1288 + 8 * m) := u₃.gpr
    have a3 : s₃.gpr .t3 = s₁.gpr .t3 := by rw [u₃.other _ (by decide), r₂.gpr _ (by decide)]
    obtain ⟨hcar, hc1⟩ := carry_step (s₃.gpr .t0) (s₃.gpr .t1) (s₃.gpr .t3) (by rw [a3]; exact c₁)
    have g4t0 : s₄.gpr .t0 = s₃.gpr .t0 + s₃.gpr .t1 := u₄.gpr
    have g4t1 : s₄.gpr .t1 = s₃.gpr .t1 := u₄.other _ (by decide)
    have g4t3 : s₄.gpr .t3 = s₃.gpr .t3 := u₄.other _ (by decide)
    have g5t2 : s₅.gpr .t2 = if s₃.gpr .t0 + s₃.gpr .t1 < s₃.gpr .t1 then 1 else 0 := by
      rw [u₅.gpr, g4t0, g4t1]
    have g5t0 : s₅.gpr .t0 = s₃.gpr .t0 + s₃.gpr .t1 := by rw [u₅.other _ (by decide), g4t0]
    have g5t3 : s₅.gpr .t3 = s₃.gpr .t3 := by rw [u₅.other _ (by decide), g4t3]
    have g6t0 : s₆.gpr .t0 = (s₃.gpr .t0 + s₃.gpr .t1) + s₃.gpr .t3 := by rw [u₆.gpr, g5t0, g5t3]
    have g6t2 : s₆.gpr .t2 = if s₃.gpr .t0 + s₃.gpr .t1 < s₃.gpr .t1 then 1 else 0 := by
      rw [u₆.other _ (by decide), g5t2]
    have g6t3 : s₆.gpr .t3 = s₃.gpr .t3 := by rw [u₆.other _ (by decide), g5t3]
    have g7t4 : s₇.gpr .t4 = if (s₃.gpr .t0 + s₃.gpr .t1) + s₃.gpr .t3 < s₃.gpr .t3 then 1 else 0 := by
      rw [u₇.gpr, g6t0, g6t3]
    have g7t2 : s₇.gpr .t2 = if s₃.gpr .t0 + s₃.gpr .t1 < s₃.gpr .t1 then 1 else 0 := by
      rw [u₇.other _ (by decide), g6t2]
    have g7t0 : s₇.gpr .t0 = (s₃.gpr .t0 + s₃.gpr .t1) + s₃.gpr .t3 := by rw [u₇.other _ (by decide), g6t0]
    have e8 : s₈.gpr .t3 = ((if s₃.gpr .t0 + s₃.gpr .t1 < s₃.gpr .t1 then (1 : BitVec 64) else 0) |||
        (if (s₃.gpr .t0 + s₃.gpr .t1) + s₃.gpr .t3 < s₃.gpr .t3 then 1 else 0)) := by
      rw [u₈.gpr, g7t2, g7t4]
    have e0 : s₈.gpr .t0 = (s₃.gpr .t0 + s₃.gpr .t1) + s₃.gpr .t3 := by rw [u₈.other _ (by decide), g7t0]
    have m₈ : s₈.mem = s₁.mem := by rw [u₈.mem, u₇.mem, u₆.mem, u₅.mem, u₄.mem, u₃.mem, m₂]
    obtain O₉ : Outside base (3376 + 8 * m) 8 s₈.mem s₉.mem := by
      rw [u₉.mem]; exact writeW_outside _ _ _ (by omega_using [hm])
    -- The words of `k` and of `c₀`, as they were.
    obtain O₁' : ∀ d, d + 8 ≤ 3376 → word s₁.mem base d = word s.mem base d := fun d hd =>
      O₁.word (by omega_using [hd]) (by omega_using [hd])
    have kw : (s₃.gpr .t0).toNat = (if m < 9 then (word s.mem base (2296 + 8 * m)).toNat else 0) := by
      rw [a0, k₂, O₁' _ (by omega_using [hm])]
    have dw : (s₃.gpr .t1).toNat = (word s.mem base (1288 + 8 * m)).toNat := by
      rw [a1, m₂, O₁' _ (by omega_using [hm])]
    have kL : kLow s.mem base (m + 1) = kLow s.mem base m +
        2 ^ (64 * m) * (if m < 9 then (word s.mem base (2296 + 8 * m)).toNat else 0) := by
      simp only [kLow]
      by_cases h4 : m < 9
      · rw [show min (m + 1) 9 = m + 1 by omega_using [h4], show min m 9 = m by omega_using [h4],
          wordsVal_succ_top]
        simp only [h4, ↓reduceIte]
      · rw [show min (m + 1) 9 = 9 by omega_using [h4], show min m 9 = 9 by omega_using [h4, hm]]
        simp only [h4, ↓reduceIte, Nat.mul_zero, Nat.add_zero]
    have dL : wordsVal s.mem base 1288 (m + 1) = wordsVal s.mem base 1288 m +
        2 ^ (64 * m) * (word s.mem base (1288 + 8 * m)).toNat := wordsVal_succ_top _ _ _ _
    have vL : wordsVal s₉.mem base 3376 (m + 1) = wordsVal s₁.mem base 3376 m +
        2 ^ (64 * m) * (s₈.gpr .t0).toNat := by
      rw [wordsVal_succ_top, u₉.mem, word_writeW_self, ← u₉.mem, O₉.wordsVal (by omega_using [hm]) (by omega_using [hm]),
        m₈]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [vL, kL, dL, u₉.gpr, e8, e0, show 64 * (m + 1) = 64 * m + 64 by omega_using [], Nat.pow_add]
      rw [← kw, ← dw]
      have hP := congrArg (2 ^ (64 * m) * ·) hcar
      simp only [Nat.mul_add] at hP
      rw [← a3] at v₁
      rw [Nat.mul_assoc]
      omega_using [hP, v₁]
    · rw [u₉.gpr, e8]; exact hc1
    · exact r₁.trans ((r₂.mono (by decide)).trans ((u₃.rest (by decide)).trans ((u₄.rest (by decide)).trans
        ((u₅.rest (by decide)).trans ((u₆.rest (by decide)).trans ((u₇.rest (by decide)).trans
        ((u₈.rest (by decide)).trans ((u₉.rest []).mono (by decide)))))))))
    · rw [← m₈] at O₁
      exact (O₁.mono (Nat.le_refl _) (by omega_using [])).trans (O₉.mono (by omega_using []) (by omega_using []))


/-! ## The constants in limbs -/

/-- One, `a` and `b` to limbs, and the conversions' constant, `2⁴⁶⁶`, left at `UC`. -/
theorem convInH_ok {s : State} {base : Addr} (hw : WsReg s base) (hz : wordsVal s.mem base (c.sl ZERO) 9 = 0)
    (ho : wv base s (c.sl ONEP) < 2 ^ 522) (ha : wv base s (c.sl AP) < 2 ^ 522)
    (hb : wv base s (c.sl Impl.Ecdh.RISCV64.BP) < 2 ^ 522) :
    WP isa Impl.Ecdsa.RISCV64.CombU.convIn s fun s' => Kp s s' ∧ Unch base [(3592, 288), (7616, 576)] s.mem s'.mem ∧
      (∀ q ∈ [(c.sl UONE, c.sl ONEP), (c.sl UA, c.sl AP), (c.sl UB, c.sl Impl.Ecdh.RISCV64.BP)],
        Tight (wv base s' q.1) ∧ uf (wv base s' q.1) = Fin.ofNat W.p (wv base s q.2 * 2 ^ 466)) ∧
      Tight (wv base s' (c.sl UC)) ∧ uv (wv base s' (c.sl UC)) = 2 ^ 466 := by
  have hn := hw.nowrap
  have hUC : c.sl UC = 3808 := rfl
  rw [Impl.Ecdsa.RISCV64.CombU.convIn]
  simp only [progs]
  refine WP.seq (WP.mono (setIn_ok hw hz) fun s₁ ⟨r₁, U₁, tc₁, vc₁⟩ => ?_)
  obtain hw₁ := hw.of_rest r₁
  obtain e₁ : ∀ d, d + 72 ≤ c.sl UC ∨ c.sl UC + 72 ≤ d ∧ d + 72 ≤ 4095 → wv base s₁ d = wv base s d :=
    fun d hd => U₁.wordsVal (by simp only [List.mem_singleton, forall_eq]; omega_using [hd]) (by omega_using [hUC, hd])
  refine WP.seq (WP.mono (toU_ok hw₁ (o := c.sl UONE) (a := c.sl ONEP) (by decide) (by decide) (by decide)
    (by rw [e₁ _ (by decide)]; exact ho) tc₁ vc₁) fun s₂ ⟨k₂, t₂, v₂⟩ => ?_)
  obtain hw₂ := hw₁.of_kp k₂.kp
  obtain c₂ : wv base s₂ (c.sl UC) = wv base s₁ (c.sl UC) := fr k₂ _ (by decide) (by decide)
  refine WP.seq (WP.mono (toU_ok hw₂ (o := c.sl UA) (a := c.sl AP) (by decide) (by decide) (by decide)
    (by rw [fr k₂ _ (by decide) (by decide), e₁ _ (by decide)]; exact ha) (by rw [c₂]; exact tc₁)
    (by rw [c₂]; exact vc₁)) fun s₃ ⟨k₃, t₃, v₃⟩ => ?_)
  obtain hw₃ := hw₂.of_kp k₃.kp
  obtain c₃ : wv base s₃ (c.sl UC) = wv base s₁ (c.sl UC) := (fr k₃ _ (by decide) (by decide)).trans c₂
  refine WP.mono (toU_ok hw₃ (o := c.sl UB) (a := c.sl Impl.Ecdh.RISCV64.BP) (by decide) (by decide) (by decide)
    (by rw [fr k₃ _ (by decide) (by decide), fr k₂ _ (by decide) (by decide), e₁ _ (by decide)]; exact hb)
    (by rw [c₃]; exact tc₁) (by rw [c₃]; exact vc₁)) fun s₄ ⟨k₄, t₄, v₄⟩ =>
    ⟨?_, ?_, ?_, by rw [fr k₄ _ (by decide) (by decide), c₃]; exact tc₁,
      by rw [fr k₄ _ (by decide) (by decide), c₃]; exact vc₁⟩
  · exact (Kp.of_rest r₁).trans (k₂.kp.trans (k₃.kp.trans k₄.kp))
  · exact (U₁.trans (Unch.trans k₂.mem (Unch.trans k₃.mem k₄.mem))).cover (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · rw [fr k₄ _ (by decide) (by decide), fr k₃ _ (by decide) (by decide), ← e₁ (c.sl ONEP) (by decide)]
      exact ⟨t₂, v₂⟩
    · rw [fr k₄ _ (by decide) (by decide), ← e₁ (c.sl AP) (by decide), ← fr k₂ (c.sl AP) (by decide) (by decide)]
      exact ⟨t₃, v₃⟩
    · rw [← e₁ (c.sl Impl.Ecdh.RISCV64.BP) (by decide), ← fr k₂ (c.sl Impl.Ecdh.RISCV64.BP) (by decide) (by decide),
        ← fr k₃ (c.sl Impl.Ecdh.RISCV64.BP) (by decide) (by decide)]
      exact ⟨t₄, v₄⟩

/-! ## The body -/

open VG.Proof.Ecdsa.RISCV64.CombS (TabS)

/-- `c₀ + 2⁵⁷⁶ ≤ 2⁶⁴⁰`: `B` fits the ten words at `KC`. -/
theorem c0_fits : c0 + 2 ^ (64 * 9) ≤ 2 ^ (64 * 10) := by
  unfold c0; decide

/-- What the body writes: `R` to `ACC`, `B`, the top tooth's mask, the
constants in limbs, the temporaries past them, and the functions' own working space. -/
abbrev bodyWA : List (Nat × Nat) := [(1072, 1152), (3376, 80), (3456, 8), (3592, 504), (7616, 576)]

/-- The body: `B = k + c₀` at `KC`, the constants to limbs, round `1`, the
doubling, round `0`, then `R` in homogeneous coordinates: `[2 gPart 1 + gPart 0]P`
(`gTotal`), for `B` whose last addition is exact and whose sum is not `O`. -/
theorem body_ok (hL : Law W) {s : State} {base T : Addr} (hw : WsReg s base) (h2 : s.gpr .s4 = T)
    (hT : TabS 24840 tabWords s base T) (hz : wv base s 280 = 0) (hone : wv base s (c.sl ONEP) = 2 ^ 576 % W.p)
    (ha : wv base s (c.sl AP) = 2 ^ 576 * W.a % W.p)
    (hb : wv base s (c.sl Impl.Ecdh.RISCV64.BP) = 2 ^ 576 * W.b % W.p) :
    WP isa body s fun s' =>
      Kc s s' ∧ Unch base bodyWA s.mem s'.mem ∧ (∀ x ∈ [1072, 1144, 1216], Tight (wordsVal s'.mem base x 9)) ∧
      (¬ (W.n : Int) ∣ (2 * gPart (wv base s 2296 + c0) (sTs 6 43 3) 1 0 +
          gPart (wv base s 2296 + c0) (sTs 6 43 3) 0 1 - gDig (wv base s 2296 + c0) 0 6 0) →
        zmul (2 * gPart (wv base s 2296 + c0) (sTs 6 43 3) 1 0 + gPart (wv base s 2296 + c0) (sTs 6 43 3) 0 0) tP ≠
          .infinity →
        PtOk base s' (c.pt RX RY RZ)
          (zmul (2 * gPart (wv base s 2296 + c0) (sTs 6 43 3) 1 0 + gPart (wv base s 2296 + c0) (sTs 6 43 3) 0 0)
            tP)) := by
  have hn := hw.nowrap
  obtain hR := VG.Proof.P521.hcomb6sRows hL
  obtain hP0 := hR.onP
  obtain h2P := hR.dbl
  obtain hS : SSafe W 521 := ⟨VG.Proof.P521.mul_n_of hL, by decide, VG.Proof.P521.n_cop, by decide, by decide⟩
  obtain hp0 : 0 < W.p := by decide
  obtain m522 : ∀ x, x % W.p < 2 ^ 522 := fun x => Nat.lt_trans (Nat.mod_lt _ hp0) (by decide)
  rw [body, Impl.Ecdsa.RISCV64.CombH.Cfg.prep, show c.n + 1 = 10 from rfl, show c.sl DX = 1288 from rfl]
  -- `c₀` at `DX`, and `B = k + c₀` at `KC`.
  refine WP.seq (WP.block_append (WP.mono (VG.Proof.Weierstrass.RISCV64.setConst_ok 10 hw (o := 1288) (x := c0)
    (by decide) (by decide)) fun s₁ ⟨r₁, O₁, e₁⟩ => ?_))
  obtain hw₁ := hw.of_rest r₁
  refine WP.mono (addWords_ok 10 (by decide) hw₁) fun s₂ ⟨v₂, c₂, r₂, O₂⟩ => ?_
  obtain hw₂ := hw₁.of_rest r₂
  obtain U₂ : Unch base [(1288, 80), (3376, 80)] s.mem s₂.mem := O₁.unch.trans O₂.unch
  obtain e₂ : ∀ d, d + 72 ≤ 1288 ∨ 1368 ≤ d → d + 72 ≤ 3376 ∨ 3456 ≤ d → d + 72 ≤ 4096 →
      wv base s₂ d = wv base s d := fun d h1 h2 h3 =>
    U₂.wordsVal (by simp; omega_using [h1, h2]) (by omega_using [h3])
  obtain hk : wordsVal s₁.mem base 2296 9 = wv base s 2296 :=
    O₁.wordsVal (by omega_using []) (by omega_using [])
  obtain hB : bOf s₂.mem base = wv base s 2296 + c0 := by
    have hl : wv base s 2296 < 2 ^ (64 * 9) := wordsVal_lt s.mem base 2296 9
    have hv := wordsVal_lt s₂.mem base 3376 10
    have hc0 := c0_fits
    simp only [kLow, show min 10 9 = 9 from rfl, hk] at v₂
    rw [e₁] at v₂
    show wordsVal s₂.mem base 3376 10 = _
    generalize 2 ^ (64 * 10) = W' at hc0 v₂ hv
    generalize 2 ^ (64 * 9) = W'' at hc0 hl
    rw [Nat.mod_eq_of_lt (show c0 < W' by omega_using [hc0, hl])] at v₂
    rcases Nat.lt_or_ge (s₂.gpr .t3).toNat 1 with hc | hc
    · rw [show (s₂.gpr .t3).toNat = 0 by omega_using [hc], Nat.mul_zero, Nat.add_zero] at v₂
      exact v₂
    · exfalso
      have : W' * 1 ≤ W' * (s₂.gpr .t3).toNat := Nat.mul_le_mul_left _ hc
      omega_using [v₂, this, hl, hc0, hv]
  -- One, `a` and `b` to limbs.
  refine WP.seq (WP.mono (convInH_ok hw₂ (by rw [show wordsVal s₂.mem base (c.sl ZERO) 9 = wv base s₂ 280 from rfl,
      e₂ _ (by decide) (by decide) (by decide)]; exact hz)
    (by rw [e₂ _ (by decide) (by decide) (by decide), hone]; exact m522 _)
    (by rw [e₂ _ (by decide) (by decide) (by decide), ha]; exact m522 _)
    (by rw [e₂ _ (by decide) (by decide) (by decide), hb]; exact m522 _))
    fun s₃ ⟨K₃, U₃, cv₃, tc₃, vc₃⟩ => ?_)
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at cv₃
  obtain ⟨⟨to₃, vo₃⟩, ⟨ta₃, va₃⟩, ⟨tb₃, vb₃⟩⟩ := cv₃
  rw [e₂ _ (by decide) (by decide) (by decide), hone, ← Nat.mul_one (2 ^ 576), ofNat_in] at vo₃
  rw [e₂ _ (by decide) (by decide) (by decide), ha, ofNat_in] at va₃
  rw [e₂ _ (by decide) (by decide) (by decide), hb, ofNat_in] at vb₃
  obtain hw₃ := hw₂.of_kp K₃
  obtain e₃ : ∀ d, d + 72 ≤ 3592 ∨ 3880 ≤ d → d + 72 ≤ 7616 → wv base s₃ d = wv base s₂ d := fun d h1 h2 =>
    U₃.wordsVal (by simp; omega_using [h1, h2]) (by omega_using [h2])
  obtain hK₃ : KH base s₃ := ⟨ta₃, va₃, tb₃, vb₃,
    (e₃ _ (by decide) (by decide)).trans ((e₂ _ (by decide) (by decide) (by decide)).trans hz), to₃, vo₃, tc₃, vc₃⟩
  obtain hB₃ : bOf s₃.mem base = wv base s 2296 + c0 := by
    rw [show bOf s₃.mem base = bOf s₂.mem base from U₃.wordsVal (by decide) (by decide)]; exact hB
  obtain hT₃ : TabS 24840 tabWords s₃ base T := hT.of_unch (by rw [K₃.rd, r₂.rd, r₁.rd]) (by decide) (U₂.trans U₃)
  obtain hP : UPre base T s₃ :=
    ⟨by rw [K₃.gpr _ (by decide), r₂.gpr _ (by decide), r₁.gpr _ (by decide), h2], hK₃⟩
  obtain r₀ : Rest [.t0, .t1, .t2, .t3, .t4] s s₂ := (r₁.mono (by decide)).trans r₂
  generalize hBd : wv base s 2296 + c0 = B at hB₃ ⊢
  generalize hLst : (¬ (W.n : Int) ∣ (2 * gPart B (sTs 6 43 3) 1 0 + gPart B (sTs 6 43 3) 0 1 - gDig B 0 6 0)) = hl
  -- Round 1.
  refine WP.seq (WP.mono (roundU_ok hL hP (i := 1) (fst := true) (z := 0) (by decide) hw₃
    (VG.Proof.Ecdsa.RISCV64.CombH.bv_of rfl) (Kc.refl _) (Unch.refl _ _ _) hT₃ (fun e => absurd e (by decide))
    (fun _ => True) (fun _ _ _ _ => trivial) (fun j h1 h2 _ => ?_)) fun s₄ I₄ => ?_)
  · rw [hB₃]
    simp only [↓reduceIte, Int.zero_add]
    obtain ⟨n1, n2⟩ := VG.Proof.P521.s6Round1 B h1 h2
    exact ⟨zmul_ne_inf_of_ndvd hL hP0 h2P hS n1, zmul_ne_of_ndvd hL hP0 h2P hS n2⟩
  simp only [↓reduceIte, Int.zero_add, hB₃] at I₄
  -- The doubling.
  obtain hK₄ : KH base s₄ := hP.kh.of_unch I₄.unch (by decide)
  refine WP.seq (WP.mono (zdblU_ok hL I₄.ws hK₄ (I₄.acc trivial) (hL.onCurve_zmul hP0 _))
    fun s₅ ⟨K₅, U₅, za₅⟩ => ?_)
  rw [hL.add_zmul hP0, show gPart B (sTs 6 43 3) 1 0 + gPart B (sTs 6 43 3) 1 0 =
    2 * gPart B (sTs 6 43 3) 1 0 by omega_using []] at za₅
  obtain hw₅ := I₄.ws.of_kp K₅
  obtain U₃₅ : Unch base roundW s₃.mem s₅.mem := (I₄.unch.trans U₅).cover (by decide)
  -- Round 0.
  obtain ⟨t1, t2⟩ := VG.Proof.P521.s6Top0 B
  refine WP.seq (WP.mono (roundU_ok hL hP (i := 0) (fst := false) (z := 2 * gPart B (sTs 6 43 3) 1 0) (by decide)
    hw₅ (by rw [K₅.gpr _ (by decide)]; exact I₄.ctr) (I₄.keep.trans K₅.kc) U₃₅
    (I₄.tab.of_unch K₅.rd (by decide) U₅)
    (fun _ => ⟨za₅, zmul_ne_inf_of_ndvd hL hP0 h2P hS t1, by rw [hB₃]; exact zmul_ne_of_ndvd hL hP0 h2P hS t2⟩)
    (fun j => j = 0 → hl) (fun j h1 _ _ h0 => absurd h0 (by omega_using [h1])) (fun j h1 h2 hq => ?_))
    fun s₆ I₆ => ?_)
  · rw [hB₃]
    simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨n1, n2⟩ := VG.Proof.P521.s6Round0 B h1 h2
    refine ⟨zmul_ne_inf_of_ndvd hL hP0 h2P hS n1, zmul_ne_of_ndvd hL hP0 h2P hS ?_⟩
    by_cases hj : 2 ≤ j
    · exact n2 hj
    · obtain rfl : j = 1 := by omega_using [hj, h1]
      rw [hDig_g, Nat.sub_self, Nat.zero_mul, hLst]
      exact hq rfl
  simp only [Bool.false_eq_true, ↓reduceIte, hB₃] at I₆
  -- Homogeneous coordinates.
  refine WP.mono (ztohU_ok hL I₆.ws I₆.bnd
    (Q := hl ∧ zmul (2 * gPart B (sTs 6 43 3) 1 0 + gPart B (sTs 6 43 3) 0 0) tP ≠ .infinity)
    (fun ⟨q1, q2⟩ => ⟨I₆.acc fun _ => q1, q2⟩)) fun s₇ ⟨K₇, U₇, T₇, R₇⟩ => ?_
  exact ⟨(Kc.of_rest r₀).trans (K₃.kc.trans (I₆.keep.trans K₇.kc)),
    ((U₂.trans U₃).trans (I₆.unch.trans U₇)).cover (by decide), T₇, fun q1 q2 => R₇ ⟨q1, q2⟩⟩

/-- The sum of every digit: `2 k - n`, for `B = k + c₀`. -/
theorem tot_eq {k : Nat} (hk : k < W.n) :
    2 * gPart (k + c0) (sTs 6 43 3) 1 0 + gPart (k + c0) (sTs 6 43 3) 0 0 = 2 * (k : Int) - W.n := by
  have h2 : 2 * c0 + W.n + 1 = 2 ^ 522 := by unfold c0; decide
  rw [gTotal _ (.inl rfl), sTs_sum, show 6 * 43 + 3 + (6 * 43 + 3) = 522 from rfl]
  have h3 : (((2 ^ 522 : Nat)) : Int) = (2 : Int) ^ 522 := Int.natCast_pow 2 522
  rw [← h3]
  generalize 2 ^ 522 = T at *
  rw [Nat.mod_eq_of_lt (show k + c0 < T by omega_using [h2, hk])]
  omega_using [h2]

/-- `[2 k - n]P = [k]G`. -/
theorem hamb_rep (hL : Law W) {k : Nat} (hk : k < W.n) :
    zmul (2 * gPart (k + c0) (sTs 6 43 3) 1 0 + gPart (k + c0) (sTs 6 43 3) 0 0) tP =
      Spec.Weierstrass.mul k (Spec.Weierstrass.G W) := by
  obtain hR := VG.Proof.P521.hcomb6sRows hL
  rw [gTotal _ (.inl rfl), sTs_sum, show 6 * 43 + 3 + (6 * 43 + 3) = 2 * (6 * 43 + 3) from rfl,
    show c0 = (2 ^ (2 * (6 * 43 + 3)) - 1 - W.n) / 2 from rfl]
  exact hamb_final hL hR.onP hR.dbl hR.ord hk (by decide) (by decide) (by decide)

/-- The sum is not `O` for `1 ≤ k < n`. -/
theorem tot_ne (hL : Law W) {k : Nat} (h1 : 1 ≤ k) (hk : k < W.n) :
    zmul (2 * gPart (k + c0) (sTs 6 43 3) 1 0 + gPart (k + c0) (sTs 6 43 3) 0 0) tP ≠ .infinity := by
  obtain hR := VG.Proof.P521.hcomb6sRows hL
  obtain hS : SSafe W 521 := ⟨VG.Proof.P521.mul_n_of hL, by decide, VG.Proof.P521.n_cop, by decide, by decide⟩
  refine zmul_ne_inf_of_ndvd hL hR.onP hR.dbl hS fun hd => ?_
  rw [tot_eq hk] at hd
  have h2 := Int.dvd_add hd (Int.dvd_refl (W.n : Int))
  rw [Int.sub_add_cancel] at h2
  have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (hdvd_two (by decide) h2) (by omega_using [hk])
  omega_using [hz, h1]

/-- For every `k`, `B = k + c₀` and the comb's last digit `d` have `2 k - n - 2 d` no multiple of `n`
but for `k = 0` (and `k = n`), which the kernel checks. -/
theorem comb_last :
    VG.Proof.Ecdsa.RISCV64.CombS.evCheckX W.n ((2 ^ (2 * (6 * 43 + 3)) - 1 - W.n) / 2) 6
      (fun b => 2 * evDig 6 0 b) ((W.n + 1) / 2 : Nat) 0 = true := by
  decide +kernel

/-- The comb's last addition is exact for `1 ≤ k < n`. -/
theorem last_ok {k : Nat} (h1 : 1 ≤ k) (hk : k < W.n) :
    ¬ (W.n : Int) ∣ (2 * gPart (k + c0) (sTs 6 43 3) 1 0 + gPart (k + c0) (sTs 6 43 3) 0 1 -
      gDig (k + c0) 0 6 0) :=
  VG.Proof.Ecdsa.RISCV64.CombS.lastSafeX_of_evCheck (by decide) (by decide) (by decide) (by decide) comb_last hk
    (by omega_using [h1]) (by omega_using [hk])

end
end VG.Proof.Ecdsa.RISCV64.P521.Comb

end

end
/-!
# `vg_p521_mul_g` on RISC-V: the contract, and ECDH's `tail` with it

`vg_p521_mul_g(ws = a0)`, an internal function: `vg_p521_mul`'s contract
(`mulRVc`) for `Q = G`, with the table of Hamburg's comb (`VG_P521_HCOMB6S`,
its only readable region) and `b` in Montgomery's form at `BP`: `mulGRVc`,
which `mulG_rv` proves from `body_ok`, `last_ok`, `tot_ne` and `hamb_rep` around the table's
address (`lla`), the saves past the numbered slots (at `3304`, by `sdAt`),
the result's conversion from limbs (`convOut_ok`) and the loads.
`tailG_ok` is ECDH's `tail` with `R = [k]G` by a call of it, for P-521's
signatures and public keys, as `Proof/Ecdsa/RISCV64/P384/CombVerified.lean`
gives P-384's.
-/

@[expose] public section

-- `p`, below `2^576`, is evaluated.
set_option exponentiation.threshold 1024

namespace VG.Proof.Ecdsa.RISCV64.P521.Comb

open VG.Proof.Ecdsa.RISCV64.Comb (WP.mono_syms WP.of_syms wp_syms_frame)

open VG VG.RISCV64 VG.RISCV64.Steps VG.Impl.Ecdsa.RISCV64.CombU VG.Proof.Mont VG.Impl.Ecdsa.RISCV64
open VG.Impl.Weierstrass VG.Impl.Weierstrass.RISCV64
open VG.Proof.Weierstrass VG.Proof.Weierstrass.RISCV64
open VG.Spec.Weierstrass (Curve Fe Point)

/-- The table's region, at the address `lla` gives its symbol. -/
abbrev tabRegion (s : State) : Region := ⟨s.syms p521Sym, 198720⟩

/-- `vg_p521_mul_g(ws = a0)`: the table its only readable region, its words
there, at a multiple of 64, apart from the working space; `b` in Montgomery's
form at `BP`, for the additions for `a = -3`. -/
def mulGRVc : Contract isa where
  pre s := s.rd = [tabRegion s] ∧ s.wr = [⟨s.gpr .a0, 8192⟩] ∧ (s.gpr .a0).toNat + 8192 ≤ 2 ^ 64 ∧
    (s.gpr .a0).toNat % 8 = 0 ∧ MC.ConstsOk (s.gpr .a0) s.mem ∧
    wordsVal s.mem (s.gpr .a0) (p521.sl Impl.Ecdh.RISCV64.BP) 9 = W.b * 2 ^ 576 % W.p ∧
    (∀ i < 24840, s.mem.readW (s.syms p521Sym + BitVec.ofNat 64 (8 * i)) 64 = p521CombWords.getD i 0) ∧
    (s.syms p521Sym).toNat % 64 = 0 ∧ (s.syms p521Sym).toNat + 198720 ≤ 2 ^ 64 ∧
    Region.Disjoint (tabRegion s) ⟨s.gpr .a0, 8192⟩
  post s s' := MC.ResultInRange (MC.scalar (s.gpr .a0) s.mem) (Spec.Weierstrass.G W) (s.gpr .a0) s.mem s'.mem
  pub s₁ s₂ := s₁.sp = s₂.sp ∧ s₁.gpr .a0 = s₂.gpr .a0 ∧ s₁.syms p521Sym = s₂.syms p521Sym

theorem combWords_eq : p521CombWords = tabWords := by unfold p521CombWords; rfl

/-- The table, apart from the working space. -/
theorem tabOk_of_pre {s : State} {base : Addr} (hrd : (tabRegion s) ∈ s.rd)
    (hheld : ∀ i < 24840, s.mem.readW (s.syms p521Sym + BitVec.ofNat 64 (8 * i)) 64 = p521CombWords.getD i 0)
    (hal : (s.syms p521Sym).toNat % 64 = 0) (hfit : (s.syms p521Sym).toNat + 198720 ≤ 2 ^ 64)
    (hd : Region.Disjoint (tabRegion s) ⟨base, 8192⟩) :
    VG.Proof.Ecdsa.RISCV64.CombS.TabS 24840 tabWords s base (s.syms p521Sym) where
  held i hi := by rw [hheld i hi, combWords_eq]
  al := hal
  rd := hrd
  fit := hfit
  far d hd' := by
    obtain hc : (tabRegion s).Contains (s.syms p521Sym + BitVec.ofNat 64 d) 1 :=
      Offset.contains_base _ (by omega_using [hd']) (by omega_using [hd'])
    have := hd _ hc
    simp only [Region.Contains, Nat.not_le] at this
    simp only [ofs]; omega_using [this]

/-- The saves, at `mulSave = 3304`. -/
abbrev savesG : List (Nat × Nat) := [(3304, 8), (3312, 8), (3320, 8), (3328, 8)]

/-- What the function writes is its own working space or the result's. -/
theorem keepsG_of_unch {ws : Addr} {m m' : Mem} (hu : Unch ws (savesG ++ (bodyWA ++ coutW)) m m') :
    MC.Keeps ws m m' := by
  intro i hi hown hp
  have h8 : Impl.Weierstrass.Mont.wsBytes = 8192 := rfl
  refine hu _ fun w hw => ?_
  rw [show ws + BitVec.ofNat 64 i = off ws i from rfl, ofs_off0 ws (by omega_using [hi, h8])]
  obtain hw' := (by decide : ∀ w ∈ savesG ++ (bodyWA ++ coutW), (1072 ≤ w.1 ∧ w.1 + w.2 ≤ 2296) ∨ 3304 ≤ w.1) w hw
  simp only [Impl.Weierstrass.Mul.Curve.Own, Impl.Weierstrass.Mul.Curve.slot, Impl.Weierstrass.Mul.Curve.tmpAt,
    Impl.Weierstrass.Mul.Curve.bitsAt, Impl.Weierstrass.Mul.Curve.pAt, Impl.Weierstrass.Mul.Curve.ptBytes,
    MC, Impl.Weierstrass.Mul.p521, true_and] at hown hp
  omega_using [hp, hw', hown]



/-- `vg_p521_mul_g` meets `mulGRVc`, given the group law. -/
theorem mulG_rv (hL : Law W) (s : State) (hs : mulGRVc.pre s) :
    ∃ t s', Exec isa mulGP521 s t s' ∧ abiPreserved s s' ∧ mulGRVc.post s s' := by
  obtain ⟨hrd, hwr, hfit, hal, ⟨-, hz, hone, ha, -⟩, hbp, hheld, htal, htfit, hdisj⟩ := hs
  generalize hb : s.gpr .a0 = base at hwr hfit hal hz hone ha hbp hdisj
  obtain hT₀ : VG.Proof.Ecdsa.RISCV64.CombS.TabS 24840 tabWords s base (s.syms p521Sym) :=
    tabOk_of_pre (by rw [hrd]; exact List.mem_singleton_self _) hheld htal htfit hdisj
  obtain hwr' : (⟨base, 8192⟩ : Region) ∈ s.wr := by rw [hwr]; exact List.mem_singleton_self _
  have hpR := unit
  obtain hp0 : 0 < W.p := by decide
  obtain ca : ∀ (m : Mem) {o : Nat}, o < 4096 → MC.toPoint.coordAt m base o = wordsVal m base o 9 :=
    fun m _ ho => coordAt_eq m base (by omega_using [ho])
  obtain dq : ∀ x, MC.toPoint.dec x = toM W.p (2 ^ 576) x :=
    VG.Proof.Weierstrass.Point.dec_eq MC.toPoint hL.one_ne_zero (VG.Proof.Weierstrass.Point.fermat_of_law hL) hpR
  suffices h : WP isa mulGP521 s fun s' => abiPreserved s s' ∧ mulGRVc.post s s' by
    obtain ⟨t, s', he, h⟩ := h; exact ⟨t, s', he, h⟩
  rw [mulGP521, show WindowU.c.mulSave = 3304 from rfl]
  simp only [List.singleton_append, List.append_assoc]
  rw [← List.append_nil (ldAt .s0 .s0 3304)]
  refine WP.seq (WP.cons exec_lla ?_)
  generalize hs₀ : s.write .t0 (s.syms p521Sym) = s₀
  obtain u₀ : Upd s s₀ .t0 (s.syms p521Sym) := hs₀ ▸ Upd.write _ _ _
  obtain b₀ : s₀.gpr .a0 = base := by rw [u₀.other _ (by decide), hb]
  refine sdAt_a0 b₀ (by rw [u₀.wr]; exact hwr') hal (by decide) (d := 3304) (by decide)
    (by decide) fun s₁ u₁ => ?_
  refine sdAt_a0 (by rw [u₁.gpr]; exact b₀) (by rw [u₁.wr, u₀.wr]; exact hwr') hal
    (by decide) (d := 3312) (by decide) (by decide) fun s₂ u₂ => ?_
  refine sdAt_a0 (by rw [u₂.gpr, u₁.gpr]; exact b₀) (by rw [u₂.wr, u₁.wr, u₀.wr]; exact hwr')
    hal (by decide) (d := 3320) (by decide) (by decide) fun s₃ u₃ => ?_
  refine sdAt_a0 (by rw [u₃.gpr, u₂.gpr, u₁.gpr]; exact b₀)
    (by rw [u₃.wr, u₂.wr, u₁.wr, u₀.wr]; exact hwr') hal (by decide) (d := 3328) (by decide) (by decide)
    fun s₄ u₄ => wp_mv fun s₅ u₅ => wp_mv fun s₆ u₆ => WP.block_nil ?_
  obtain g₄ : ∀ r, s₄.gpr r = s₀.gpr r := fun r => by rw [u₄.gpr, u₃.gpr, u₂.gpr, u₁.gpr]
  obtain g₆ : ∀ r, r ≠ .s0 → r ≠ .s4 → s₆.gpr r = s₀.gpr r := fun r h0 h2 => by
    rw [u₆.other r h2, u₅.other r h0, g₄]
  obtain hw₆ : WsReg s₆ base := ⟨by rw [u₆.other _ (by decide), u₅.gpr, g₄, b₀],
    by rw [u₆.wr, u₅.wr, u₄.wr, u₃.wr, u₂.wr, u₁.wr, u₀.wr]; exact hwr', hfit, hal⟩
  obtain m₄ : s₄.mem = (((s.mem.writeW (off base 3304) (s.gpr .s0)).writeW (off base 3312) (s.gpr .s1)).writeW
      (off base 3320) (s.gpr .ra)).writeW (off base 3328) (s.gpr .s4) := by
    simp only [u₄.mem, u₃.mem, u₂.mem, u₁.mem, u₃.gpr, u₂.gpr, u₁.gpr, u₀.mem]
    rw [u₀.other _ (by decide), u₀.other _ (by decide), u₀.other _ (by decide), u₀.other _ (by decide)]
  obtain m₆ : s₆.mem = s₄.mem := by rw [u₆.mem, u₅.mem]
  obtain O₄ : Unch base savesG s.mem s₆.mem := by
    rw [m₆, m₄]
    exact ((((writeW_outside _ _ _ (by omega_using [])).unch.trans (writeW_outside _ _ _ (by omega_using [])).unch).trans
      (writeW_outside _ _ _ (by omega_using [])).unch).trans (writeW_outside _ _ _ (by omega_using [])).unch)
  obtain sv₆ : ∀ i, i < 45 → sv base s₆ i = sv base s i := fun i hi =>
    O₄.wordsVal (fun w hw => by
      simp only [savesG, List.mem_cons, List.not_mem_nil, or_false] at hw
      have : p521.sl i + 72 ≤ 3304 := by simp only [Cfg.sl, slot, p521]; omega_using [hi]
      rcases hw with rfl | rfl | rfl | rfl <;> (simp only; omega_using [this]))
      (by simp only [Cfg.sl, slot, p521]; omega_using [hi])
  obtain cs : ∀ i, i < 45 → MC.toPoint.coordAt s.mem base (p521.sl i) = sv base s i := fun i hi =>
    ca s.mem (by simp only [Cfg.sl, slot, p521]; omega_using [hi])
  obtain hT₆ : VG.Proof.Ecdsa.RISCV64.CombS.TabS 24840 tabWords s₆ base (s.syms p521Sym) :=
    hT₀.of_unch (by rw [u₆.rd, u₅.rd, u₄.rd, u₃.rd, u₂.rd, u₁.rd, u₀.rd]) (by decide) O₄
  -- The slots' values, from the contract's.
  obtain hz' : sv base s₆ ZERO = 0 := by rw [sv₆ _ (by decide)]; exact (cs ZERO (by decide)).symm.trans hz
  obtain hone' : sv base s₆ ONEP = 2 ^ 576 % W.p := by
    rw [sv₆ _ (by decide)]; refine (cs ONEP (by decide)).symm.trans (hone.trans ?_)
    simp only [Impl.Weierstrass.Mul.Curve.mont, Nat.one_mul]; rfl
  obtain ha' : sv base s₆ AP = 2 ^ 576 * W.a % W.p := by
    rw [sv₆ _ (by decide)]; refine (cs AP (by decide)).symm.trans (ha.trans ?_)
    simp only [Impl.Weierstrass.Mul.Curve.mont]; rw [Nat.mul_comm]; rfl
  obtain hbp' : sv base s₆ Impl.Ecdh.RISCV64.BP = 2 ^ 576 * W.b % W.p := by
    rw [sv₆ _ (by decide), Nat.mul_comm]; exact hbp
  -- The body.
  refine WP.seq (WP.mono (body_ok hL hw₆ (by rw [u₆.gpr, u₅.other _ (by decide), g₄, u₀.gpr]) hT₆ hz' hone' ha'
    hbp') fun q₇ ⟨K₇, U₇, T₇, pR₇⟩ => ?_)
  obtain hw₇ := hw₆.of_kc K₇
  obtain z₇ : wordsVal q₇.mem base (WindowU.c.sl ZERO) 9 = 0 := by
    rw [U₇.wordsVal (by decide) (by decide)]; exact hz'
  -- Back to Montgomery's form.
  refine WP.seq (WP.mono (convOut_ok hw₇ z₇ (T₇ 1072 (by simp)) (T₇ 1144 (by simp)) (T₇ 1216 (by simp))) fun q₈ ⟨K₈, U₈, cv₈⟩ => ?_)
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at cv₈
  obtain ⟨ox₈, oy₈, oz₈⟩ := cv₈
  obtain KK : Kc s₆ q₈ := K₇.trans K₈.kc
  obtain UU : Unch base (bodyWA ++ coutW) s₆.mem q₈.mem := U₇.trans U₈
  -- The loads.
  obtain hw₈ := hw₆.of_kc KK
  obtain far : ∀ d ∈ [3304, 3312, 3320, 3328], word q₈.mem base d = word s₄.mem base d := fun d hd => by
    rw [UU.word (fun w hw => by
      have := (by decide : ∀ w ∈ bodyWA ++ coutW, w.1 + w.2 ≤ 3304 ∨ 3376 ≤ w.1) w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      omega_using [this, hd]) (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; omega_using [hd]), m₆]
  obtain w28 : word q₈.mem base 3328 = s.gpr .s4 := by rw [far 3328 (by simp), m₄, word_writeW_self]
  obtain w20 : word q₈.mem base 3320 = s.gpr .ra := by
    rw [far 3320 (by simp), m₄, (writeW_outside (d := 3328) _ base _ (by omega_using [])).word (by omega_using []) (by omega_using []),
      word_writeW_self]
  obtain w12 : word q₈.mem base 3312 = s.gpr .s1 := by
    rw [far 3312 (by simp), m₄, (writeW_outside (d := 3328) _ base _ (by omega_using [])).word (by omega_using []) (by omega_using []),
      (writeW_outside (d := 3320) _ base _ (by omega_using [])).word (by omega_using []) (by omega_using []), word_writeW_self]
  obtain w04 : word q₈.mem base 3304 = s.gpr .s0 := by
    rw [far 3304 (by simp), m₄, (writeW_outside (d := 3328) _ base _ (by omega_using [])).word (by omega_using []) (by omega_using []),
      (writeW_outside (d := 3320) _ base _ (by omega_using [])).word (by omega_using []) (by omega_using []),
      (writeW_outside (d := 3312) _ base _ (by omega_using [])).word (by omega_using []) (by omega_using []), word_writeW_self]
  refine ldAt_ws hw₈ (d := 3320) (by decide) (by decide) fun s₉ u₉ => ?_
  refine ldAt_ws (hw₈.of_kp (Kp.of_upd u₉)) (d := 3328) (by decide) (by decide) fun s₁₀ u₁₀ => ?_
  obtain hw₁₀ : WsReg s₁₀ base := ⟨by rw [u₁₀.other .s0 (by decide), u₉.other .s0 (by decide)]; exact hw₈.s0,
    by rw [u₁₀.wr, u₉.wr]; exact hw₈.wr, hfit, hal⟩
  refine ldAt_ws hw₁₀ (d := 3312) (by decide) (by decide) fun s₁₁ u₁₁ => ?_
  obtain hw₁₁ : WsReg s₁₁ base := ⟨by rw [u₁₁.other .s0 (by decide)]; exact hw₁₀.s0,
    by rw [u₁₁.wr]; exact hw₁₀.wr, hfit, hal⟩
  refine ldAt_ws hw₁₁ (d := 3304) (by decide) (by decide) fun s₁₂ u₁₂ => WP.block_nil ⟨⟨fun r hr => ?_, ?_, ?_⟩, ?_⟩
  · have m₁₁ : s₁₁.mem = q₈.mem := by rw [u₁₁.mem, u₁₀.mem, u₉.mem]
    by_cases h0 : r = .s0
    · subst h0; rw [u₁₂.gpr, m₁₁, w04]
    by_cases h1 : r = .s1
    · subst h1; rw [u₁₂.other _ (by decide), u₁₁.gpr, u₁₀.mem, u₉.mem, w12]
    by_cases h2 : r = .s4
    · subst h2; rw [u₁₂.other _ (by decide), u₁₁.other _ (by decide), u₁₀.gpr, u₉.mem, w28]
    rw [u₁₂.other _ h0, u₁₁.other _ h1, u₁₀.other _ h2, u₉.other _ (fun e => by subst e; revert hr; decide),
      KK.gpr r hr h1, g₆ r h0 h2, u₀.other _ (fun e => by subst e; revert hr; decide)]
  · rw [u₁₂.sp, u₁₁.sp, u₁₀.sp, u₉.sp, KK.sp, u₆.sp, u₅.sp, u₄.sp, u₃.sp, u₂.sp, u₁.sp, u₀.sp]
  · rw [u₁₂.other _ (by decide), u₁₁.other _ (by decide), u₁₀.other _ (by decide), u₉.gpr, w20]
  · have m₁₂ : s₁₂.mem = q₈.mem := by rw [u₁₂.mem, u₁₁.mem, u₁₀.mem, u₉.mem]
    show MC.ResultInRange _ _ (s.gpr .a0) s.mem s₁₂.mem
    rw [hb, m₁₂]
    refine ⟨fun hk1 hkn => ?_, keepsG_of_unch (O₄.trans UU)⟩
    obtain e : MC.scalar base s.mem = sv base s₆ K := by rw [sv₆ _ (by decide)]; exact cs K (by decide)
    obtain c8 : ∀ i, i < 45 → MC.toPoint.coordAt q₈.mem base (p521.sl i) = sv base q₈ i := fun i hi =>
      ca q₈.mem (by simp only [Cfg.sl, slot, p521]; omega_using [hi])
    obtain x0 : MC.toPoint.coordAt q₈.mem base MC.pAt = sv base q₈ RX := c8 RX (by decide)
    obtain x1 : MC.toPoint.coordAt q₈.mem base (MC.pAt + Impl.Weierstrass.Point.elemBytes MC.toPoint.k) =
        sv base q₈ RY := c8 RY (by decide)
    obtain x2 : MC.toPoint.coordAt q₈.mem base (MC.pAt + 2 * Impl.Weierstrass.Point.elemBytes MC.toPoint.k) =
        sv base q₈ RZ := c8 RZ (by decide)
    have ex : sv base q₈ RX = P521Unsat.uv (P521Unsat.wv base q₇ (WindowU.c.sl RX)) * 2 ^ 55 % W.p := ox₈
    have ey : sv base q₈ RY = P521Unsat.uv (P521Unsat.wv base q₇ (WindowU.c.sl RY)) * 2 ^ 55 % W.p := oy₈
    have ez : sv base q₈ RZ = P521Unsat.uv (P521Unsat.wv base q₇ (WindowU.c.sl RZ)) * 2 ^ 55 % W.p := oz₈
    rw [e]
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · show _ < W.p; rw [Impl.Weierstrass.Point.Curve.pointAt, x0, ex]; exact Nat.mod_lt _ hp0
    · show _ < W.p; rw [Impl.Weierstrass.Point.Curve.pointAt, x1, ey]; exact Nat.mod_lt _ hp0
    · show _ < W.p; rw [Impl.Weierstrass.Point.Curve.pointAt, x2, ez]; exact Nat.mod_lt _ hp0
    · rw [Impl.Weierstrass.Point.Curve.pointAt, x0, x1, x2, dq, dq, dq, ex, ey, ez, toM_out, toM_out, toM_out]
      obtain hk' : P521Unsat.wv base s₆ 2296 < W.n := by
        rw [show P521Unsat.wv base s₆ 2296 = sv base s₆ K from rfl, ← e]; exact hkn
      obtain hk1' : 1 ≤ P521Unsat.wv base s₆ 2296 := by
        rw [show P521Unsat.wv base s₆ 2296 = sv base s₆ K from rfl, ← e]; exact hk1
      have R₇ := (pR₇ (last_ok hk1' hk') (tot_ne hL hk1' hk')).rep
      rw [hamb_rep hL hk'] at R₇
      exact represents_of_rep R₇

/-! ## The table, for the callers -/

open VG VG.RISCV64 VG.RISCV64.Steps VG.Impl.Ecdsa.RISCV64.CombU VG.Proof.Mont VG.Impl.Ecdsa.RISCV64
open VG.Impl.Weierstrass VG.Impl.Weierstrass.RISCV64 VG.Impl.Ecdh.RISCV64
open VG.Proof.Weierstrass VG.Proof.Weierstrass.RISCV64
open VG.Spec.Weierstrass (Point)
open VG.Proof.Ecdh.RISCV64.P521 (TailConsts tailW tailWith_ok coord_sv point_eq sv_unch sl_eq FL)

/-- The table, as the callers of `vg_p521_mul_g` hold it, for the working
space at `base`. -/
structure TabAt (base : Addr) (s : State) : Prop where
  rd : tabRegion s ∈ s.rd
  held : ∀ i < 24840, s.mem.readW (s.syms p521Sym + BitVec.ofNat 64 (8 * i)) 64 = p521CombWords.getD i 0
  al : (s.syms p521Sym).toNat % 64 = 0
  fit : (s.syms p521Sym).toNat + 198720 ≤ 2 ^ 64
  disj : Region.Disjoint (tabRegion s) ⟨base, 8192⟩

/-- The table survives what changes memory only in the working space. -/
theorem TabAt.of_mem {base : Addr} {s s' : State} (h : TabAt base s) (hsy : s'.syms = s.syms) (hrd : s'.rd = s.rd)
    (hm : ∀ x, 8192 ≤ ofs base x → s'.mem x = s.mem x) : TabAt base s' := by
  obtain hT := tabOk_of_pre h.rd h.held h.al h.fit h.disj
  refine ⟨by rw [hrd, tabRegion, hsy]; exact h.rd, fun i hi => ?_, by rw [hsy]; exact h.al,
    by rw [hsy]; exact h.fit, by rw [tabRegion, hsy]; exact h.disj⟩
  rw [hsy, ← h.held i hi]
  refine Mem.readW_congr fun b hb => hm _ ?_
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  exact hT.far _ (by omega_using [hi, hb])

theorem TabAt.of_unch {base : Addr} {s s' : State} (h : TabAt base s) (hsy : s'.syms = s.syms) (hrd : s'.rd = s.rd)
    {W' : List (Nat × Nat)} (hW : ∀ w ∈ W', w.1 + w.2 ≤ 8192) (hu : Unch base W' s.mem s'.mem) : TabAt base s' :=
  h.of_mem hsy hrd fun x hx => hu.far fun w hw => by have := hW w hw; omega_using [hx, this]

/-- The table survives what keeps the symbols and changes memory only in
writable regions apart from it. -/
theorem TabAt.of_frame {base : Addr} {s s' : State} (h : TabAt base s) (hsy : s'.syms = s.syms) (hrd : s'.rd = s.rd)
    (hF : Frame s.wr s.mem s'.mem) (hd : ∀ r ∈ s.wr, Region.Disjoint (tabRegion s) r) : TabAt base s' := by
  refine ⟨by rw [hrd, tabRegion, hsy]; exact h.rd, fun i hi => ?_, by rw [hsy]; exact h.al,
    by rw [hsy]; exact h.fit, by rw [tabRegion, hsy]; exact h.disj⟩
  rw [hsy, ← h.held i hi]
  refine Mem.readW_congr fun b hb => hF _ fun r hr hc => hd r hr _ ?_ hc
  simp only [Region.Contains]
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat, Mem.sub_ofNat_toNat _ (by omega_using [hi, hb])]
  omega_using [hi, hb]

theorem combWords_length : p521CombWords.length = 24840 := by
  rw [combWords_eq]
  exact tabWords_length

/-- A memory holding the table at `0x100000`, for the witnesses of the
contracts with it (irreducible: unfolding it in a definitional check would
evaluate the table). -/
@[irreducible] def combSatMem : Mem := constMem 0x100000 p521CombWords

theorem combSatMem_held : ∀ i < p521CombWords.length,
    combSatMem.readW (0x100000 + BitVec.ofNat 64 (8 * i)) 64 = p521CombWords.getD i 0 := by
  obtain h := constMem_held 0x100000 p521CombWords (by rw [combWords_length]; decide)
  unfold combSatMem
  exact h

/-- The table, as `abi.withConsts p521CombConsts` gives it, for a working space
among the writable regions. -/
theorem tabAt_of_consts {st : Nat} {s : State} {base : Addr} (h : ConstsOk p521CombConsts st s)
    (hw : (⟨base, 8192⟩ : Region) ∈ s.wr) : TabAt base s := by
  have h' : ConstsOk [(p521Sym, p521CombWords)] st s := h
  obtain hr := ConstsOk.rd1 h'
  obtain hw' := ConstsOk.wr1 h' _ hw
  obtain hf := ConstsOk.fit h' List.mem_cons_self
  rw [combWords_length] at hr hw' hf
  exact ⟨hr, fun i hi => ConstsOk.held1 h' i (by rw [combWords_length]; exact hi),
    ConstsOk.aligned h' List.mem_cons_self, hf, hw'⟩

theorem tab_wr_of_consts {st : Nat} {s : State} (h : ConstsOk p521CombConsts st s) :
    ∀ r ∈ s.wr, Region.Disjoint (tabRegion s) r := by
  have h' : ConstsOk [(p521Sym, p521CombWords)] st s := h
  obtain hw' := ConstsOk.wr1 h'
  rw [combWords_length] at hw'
  exact hw'

/-- `tail` with `vg_p521_mul_g`, from `G` in `R`'s first two slots. -/
theorem tailG_ok (hL : Law W) {s : State} {base : Addr} (hw : WsReg s base)
    (h3 : s.gpr .s3 = base) (hc : TailConsts base s) (hx : sv base s RX = W.gx * 2 ^ 576 % W.p)
    (hy : sv base s RY = W.gy * 2 ^ 576 % W.p) (hbp : sv base s BP = W.b * 2 ^ 576 % W.p) (hT : TabAt base s) :
    WP isa (Impl.Ecdh.RISCV64.Cfg.tail p521 mulGP521Name mulGP521) s fun s' =>
      Kc s s' ∧ Unch base tailW s.mem s'.mem ∧
      word s'.mem base FL = word s.mem base FL &&& maskOf (decide (sv base s K < W.n)) &&&
        maskOf (!decide (sv base s K = 0)) ∧
      (1 ≤ sv base s K → sv base s K < W.n →
        Rep W (toM W.p (2 ^ 576) (sv base s' RX)) (toM W.p (2 ^ 576) (sv base s' RY))
          (toM W.p (2 ^ 576) (sv base s' RZ))
          (Spec.Weierstrass.mul (sv base s K) (.affine (toM W.p (2 ^ 576) (sv base s RX))
            (toM W.p (2 ^ 576) (sv base s RY)))) ∧
        sv base s' RX < W.p ∧ sv base s' RY < W.p ∧ sv base s' RZ < W.p) ∧
      sv base s' XO < W.p ∧
      Fin.ofNat W.p (sv base s' XO) =
        toM W.p (2 ^ 576) (sv base s' RX) * toM W.p (2 ^ 576) (sv base s' RZ) ^ (W.p - 2) ∧
      sv base s' ACC < W.p ∧
      toM W.p (2 ^ 576) (sv base s' ACC) = toM W.p (2 ^ 576) (sv base s' RZ) ^ (W.p - 2) := by
  refine tailWith_ok hL hw h3 hc fun s₁ hw₁ h3₁ K₁ U₁ sy₁ => ?_
  obtain hc₁ := hc.of_unch U₁ (by decide)
  obtain e₁ : ∀ i, i < 44 → sv base s₁ i = sv base s i := fun i hi =>
    sv_unch U₁ i (fun w hw => by simp only [List.mem_singleton] at hw; subst hw; rw [sl_eq, FL]; omega_using [hi])
      (by omega_using [hi])
  obtain hT₁ : TabAt base s₁ := hT.of_unch sy₁ K₁.rd (by decide) U₁
  obtain eG : MC.point base s₁.mem = Spec.Weierstrass.G W := by
    rw [point_eq hL]
    show Point.affine (toM _ _ (sv base s₁ RX)) (toM _ _ (sv base s₁ RY)) = _
    rw [e₁ RX (by decide), e₁ RY (by decide), hx, hy]
    exact congr (congrArg Point.affine (toM_mont unit)) (toM_mont unit)
  -- The call, with the table its readable region.
  rw [Cfg.wsCall, eG]
  refine WP.seq (WP.seq (WP.cons (exec_addi (by decide)) (WP.block_nil ?_)))
  generalize hs₂ : s₁.write .a0 (s₁.gpr wb + BitVec.ofInt 64 0) = s₂
  obtain u₂ : Upd s₁ s₂ .a0 (s₁.gpr wb + BitVec.ofInt 64 0) := hs₂ ▸ Upd.write _ _ _
  obtain sy₂ : s₂.syms = s₁.syms := by rw [← hs₂]; rfl
  obtain K₂ : Kp s₁ s₂ := Kp.of_upd u₂
  obtain a0₂ : s₂.gpr .a0 = base := by rw [u₂.gpr, hw₁.s0]; simp
  obtain hcov : Covers [⟨base, 8192⟩] s₂.wr := Covers.of_mem fun r hr => by
    rw [List.mem_singleton] at hr; subst hr; rw [K₂.wr]; exact hw₁.wr
  obtain htab : Covers [tabRegion s₂] s₂.rd := Covers.of_mem fun r hr => by
    rw [List.mem_singleton] at hr; subst hr; rw [K₂.rd, tabRegion, sy₂]; exact hT₁.rd
  obtain e0 : (s₂.callEntry.withRegions [tabRegion s₂] [⟨base, 8192⟩]).gpr .a0 = base := by
    simp only [State.withRegions_gpr]; rw [State.callEntry_gpr _ (by decide), a0₂]
  obtain em : (s₂.callEntry.withRegions [tabRegion s₂] [⟨base, 8192⟩]).mem = s₁.mem := by
    simp only [State.withRegions_mem, State.callEntry_mem, u₂.mem]
  refine WP.call (mulG_rv hL) (rd := [tabRegion s₂]) (wr := [⟨base, 8192⟩]) ?_ (Covers.append htab hcov) hcov
    (fun s₃ r₃ w₃ p₃ _ G₃ _ hp => ?_) Impl.Ecdsa.RISCV64.CombU.mulGP521_noFrames
  · refine ⟨rfl, by rw [e0]; rfl, by rw [e0]; exact hw₁.nowrap, by rw [e0]; exact hw₁.al, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [e0, em]
      exact ⟨(coord_sv _ _ MP).trans hc₁.mp, (coord_sv _ _ ZERO).trans hc₁.zero,
        (coord_sv _ _ ONEP).trans hc₁.onep, (coord_sv _ _ AP).trans hc₁.ap, (coord_sv _ _ B3P).trans hc₁.b3p⟩
    · rw [e0, em]; exact (e₁ BP (by decide)).trans hbp
    · rw [em]; exact fun i hi => by rw [show (s₂.callEntry.withRegions _ _).syms = s₁.syms from sy₂]; exact hT₁.held i hi
    · exact (show (s₂.callEntry.withRegions [tabRegion s₂] [⟨base, 8192⟩]).syms = s₁.syms from sy₂) ▸ hT₁.al
    · exact (show (s₂.callEntry.withRegions [tabRegion s₂] [⟨base, 8192⟩]).syms = s₁.syms from sy₂) ▸ hT₁.fit
    · rw [e0]
      simp only [tabRegion]
      rw [show (s₂.callEntry.withRegions [tabRegion s₂] [⟨base, 8192⟩]).syms = s₁.syms from sy₂]
      exact hT₁.disj
  -- `s0` from `s3`.
  refine wp_mv fun s₄ u₄ => WP.block_nil ⟨⟨fun r hr => ?_, by rw [u₄.rd, r₃, K₂.rd], by rw [u₄.wr, w₃, K₂.wr],
    by rw [u₄.sp, p₃, K₂.sp]⟩, ?_⟩
  · by_cases h : r = .s0
    · subst h; rw [u₄.gpr, G₃ _ (by decide), K₂.gpr _ (by decide), h3₁, hw₁.s0]
    · rw [u₄.other _ h, G₃ _ hr, K₂.gpr _ hr]
  · have := hp
    simp only [mulGRVc, State.withRegions_mem] at this
    rw [e0] at this
    rw [show s₂.callEntry.mem = s₁.mem by rw [State.callEntry_mem, u₂.mem]] at this
    rw [u₄.mem]
    exact this

/-! The constant-time analyses of the calls of the functions on limbs from their arguments, with
the comb's table public, each done once for every check of code that calls it, which keep what is
public of `s0`–`s11`: the functions write none of them. -/
taint_summary uMulSymSum : (taintSym [p521Sym]) (Taint.ofRegs [.a0, .a1, .a2, .a3])
  (.call (Impl.Weierstrass.RISCV64.P521Unsat.S.fn "mul") Impl.Weierstrass.RISCV64.P521Unsat.mulFnA)
  keeping (Taint.ofRegs [.s0, .s1, .s2, .s3, .s4, .s5, .s6, .s7, .s8, .s9, .s10, .s11])
taint_summary uAddSymSum : (taintSym [p521Sym]) (Taint.ofRegs [.a0, .a1, .a2, .a3])
  (.call (Impl.Weierstrass.RISCV64.P521Unsat.S.fn "add") Impl.Weierstrass.RISCV64.P521Unsat.addFn)
  keeping (Taint.ofRegs [.s0, .s1, .s2, .s3, .s4, .s5, .s6, .s7, .s8, .s9, .s10, .s11])
taint_summary uSubSymSum : (taintSym [p521Sym]) (Taint.ofRegs [.a0, .a1, .a2, .a3])
  (.call (Impl.Weierstrass.RISCV64.P521Unsat.S.fn "sub") Impl.Weierstrass.RISCV64.P521Unsat.subFn)
  keeping (Taint.ofRegs [.s0, .s1, .s2, .s3, .s4, .s5, .s6, .s7, .s8, .s9, .s10, .s11])
taint_summary uPackSymSum : (taintSym [p521Sym]) (Taint.ofRegs [.a0, .a1, .a2, .a3])
  (.call (Impl.Weierstrass.RISCV64.P521Unsat.S.fn "pack") Impl.Weierstrass.RISCV64.P521Unsat.packFn)
  keeping (Taint.ofRegs [.s0, .s1, .s2, .s3, .s4, .s5, .s6, .s7, .s8, .s9, .s10, .s11])
taint_summary uUnpackSymSum : (taintSym [p521Sym]) (Taint.ofRegs [.a0, .a1, .a2, .a3])
  (.call (Impl.Weierstrass.RISCV64.P521Unsat.S.fn "unpack") Impl.Weierstrass.RISCV64.P521Unsat.unpackFn)
  keeping (Taint.ofRegs [.s0, .s1, .s2, .s3, .s4, .s5, .s6, .s7, .s8, .s9, .s10, .s11])

/-! The same for the multiplication modulo `p` in Montgomery's form, which the comb's callers
call (the inversion and the affine coordinates). -/
taint_summary pMulSymSum : (taintSym [p521Sym]) (Taint.ofRegs [.a0, .a1, .a2, .a3])
  (.call (Impl.Weierstrass.Mont.p521p.fn "mul") Impl.Weierstrass.RISCV64.P521Field.mulFnA)
  keeping (Taint.ofRegs [.s0, .s1, .s2, .s3, .s4, .s5, .s6, .s7, .s8, .s9, .s10, .s11])

/-! The constant-time analysis of the call of `vg_p521_mul_g` from its argument, with the comb's
table public, done once for every check of code that calls it, which keeps what is public of `s2`,
`s3` and `s5`–`s11`: the function writes none of them (`s0`, `s1` and `s4` it restores from
memory). -/
taint_summary mulGSum : (taintSym [p521Sym]) (Taint.ofRegs [.a0])
  (.call mulGP521Name mulGP521)
  keeping (Taint.ofRegs [.s2, .s3, .s5, .s6, .s7, .s8, .s9, .s10, .s11])
  using uMulSymSum uAddSymSum uSubSymSum uPackSymSum uUnpackSymSum

end VG.Proof.Ecdsa.RISCV64.P521.Comb

