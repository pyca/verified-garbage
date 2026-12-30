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
import VerifiedGarbage.Proof.P521.HComb4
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
meta import VerifiedGarbage.Proof.P521.HComb4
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
public import VerifiedGarbage.Proof.P521.HComb
import VerifiedGarbage.Proof.Weierstrass.CombForm
public import VerifiedGarbage.Proof.Ecdsa.RISCV64.CombH.Main
public import VerifiedGarbage.Proof.Ecdsa.RISCV64.CombH.Acc
import VerifiedGarbage.Proof.P521.Order
import VerifiedGarbage.Proof.Framework.Apart
import VerifiedGarbage.Proof.P521.Point
import VerifiedGarbage.Proof.Ecdh.RISCV64.Bytes
meta import VerifiedGarbage.Proof.Ecdsa.RISCV64.Comb.Main
meta import VerifiedGarbage.Proof.Framework.RISCV64.Exec
meta import VerifiedGarbage.Proof.Weierstrass.RISCV64.Ladder
meta import VerifiedGarbage.Proof.Weierstrass.Words
meta import VerifiedGarbage.Proof.P521.HComb
meta import VerifiedGarbage.Proof.Weierstrass.CombForm
meta import VerifiedGarbage.Proof.Ecdsa.RISCV64.CombH.Main
meta import VerifiedGarbage.Proof.Ecdsa.RISCV64.CombH.Acc
meta import VerifiedGarbage.Proof.P521.Order
meta import VerifiedGarbage.Proof.Framework.Apart
meta import VerifiedGarbage.Proof.P521.Point
meta import VerifiedGarbage.Proof.Ecdh.RISCV64.Bytes

section

/-!
# Hamburg's comb on RISC-V over P-521, in 58-bit limbs: the body

`vg_p521_mul_g`'s body (`Impl/Ecdsa/RISCV64/CombU.lean`), as
`Proof/Ecdsa/RISCV64/CombH/Main.lean` proves the four-word curves', from its
lemmas that do not depend on the words (the comb and bit of a step, the
teeth, Horner's rule, the accumulator, the carries), on `vg_p521_mul`'s limbs
(`Proof/Ecdsa/RISCV64/P521/MulVerified.lean`: `PtOk`, the conversions and
the limbs' numbered formulas, `uofN_ok`). What differs:

* The scan: quadword `q` of the entry is selected among eight groups of
  eight entries of 144 bytes, each by `tree_ok` over bits 0 to 2 at `a7`,
  which steps through them, and the groups by bits 3 to 5 (`groups_ok`).
* `B`, ten words at `KC`, past 2047, which the window reads and the sum
  writes by `ldAt` and `sdAt`; the top tooth's mask kept past it, at `MS`.
* The rows are `9216` bytes, `8192 c + 1024 c` (`row_ok`).
* The entry goes to limbs (`toU_ok`), its negation is the limbs'
  subtraction (`entry_ok`), and the additions are the form for `a = -3` on
  limbs (`addF_ok`), with `b` in limbs at `UB` (`KH`, `convInH_ok`).
* The 76 steps, the nine-word slots and the table of 38 combs.
-/

@[expose] public section

-- `p`, below `2^576`, is evaluated.
set_option exponentiation.threshold 1024

namespace VG.Proof.Ecdsa.RISCV64.P521.Comb

open VG.Proof.Ecdsa.RISCV64.Comb (upd_keep wp_and wp_sra pick_mask wp_pick mod_two_pow_succ' tree_ok wp_sllReg
  wp_xori mask_bit maskOfBit_ok masks_ok)
open VG.Proof.Ecdsa.RISCV64.CombH (idx_fact top_fact carry_step eval_eq_ofNat ite_t ite_f funnel_bit le_two_pow
  invJ_rep_ne invJ_z_ne maddIP_run dblIP_run fromJIP_run liAt_lt hRnd4 hCmb4 hRnd4_lt hRnd4_bounds hCmb4_lt aJ4 aT4
  aJ4_pre aJ4_dbl aJ4_post aJ4_top aJ4_first aT4_pre aT4_post aT4_first aT4_mid aJ4_aT4 HSafe4 aJ4_zero_ne aT4_zero_ne
  hamb_top4_ne hCmb4_top_iff hCmb4_zero_iff hRnd4_eq bv_mul bv_sub wp_mul)

/-! ## The scan of a table's entries -/

section

open VG VG.RISCV64 VG.RISCV64.Steps VG.Impl.Ecdsa.RISCV64.Comb VG.Impl.Ecdsa.RISCV64.CombU VG.Proof.Mont
open VG.Proof.Weierstrass.RISCV64 (maskOf WsReg sd_ws)
open VG.Impl.Ecdsa.RISCV64 (DX)
open VG.Impl.Ecdsa.RISCV64.WindowU (c)

/-- The address of quadword `q` of entry `e` of the row at `T`. -/
abbrev entAddr (T : Addr) (q e : Nat) : Addr := T + BitVec.ofNat 64 (8 * q + 144 * e)

/-- What the scan needs of the row at `A`: each quadword `q` of its 64
entries aligned and readable. -/
def RowOk (s : State) (A : Addr) (q : Nat) : Prop :=
  ∀ e < 64, (entAddr A q e).toNat % 8 = 0 ∧ InRegions (s.rd ++ s.wr) (entAddr A q e) 8

/-- The selections' registers are apart from the bases' and the masks'. -/
theorem treeRegs_ne : ∀ r ∈ treeRegs, r ≠ .a7 ∧ r ≠ .a0 ∧ r ≠ .s5 ∧ ∀ c, c < 6 → r ≠ maskReg c := by decide

theorem maskReg_ne : ∀ c, c < 6 → maskReg c ≠ .a7 ∧ maskReg c ≠ .a0 ∧ maskReg c ∉ treeRegs := by decide

/-- The selection of quadword `q` among the `2 ^ L` groups from group `g`
on, `a7` at group `g`: the first register holds the quadword of entry
`8 g + t % 2 ^ (3 + L)`, and `a7` is at group `g + 2 ^ L`. -/
theorem groups_ok {q t : Nat} (hq : q < 18) {A : Addr} (L : Nat) :
    ∀ (g : Nat) (a : Reg) (rs : List Reg) (s : State), g + 2 ^ L ≤ 8 →
    3 + L ≤ rs.length → (a :: rs).Nodup → (∀ r ∈ a :: rs, r ∈ treeRegs) →
    (∀ c < 6, s.gpr (maskReg c) = maskOf (t.testBit c)) →
    s.gpr .a7 = A + BitVec.ofNat 64 (1152 * g) → RowOk s A q →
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
    obtain hL3 : 3 + L < 6 := by
      obtain h8 : 2 ^ (L + 1) ≤ 2 ^ 3 := by omega_using [hg]
      have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h8
      omega_using [this]
    show WP isa (.block (groups q L (a :: b :: rs) ++ groups q L (b :: rs) ++ pick a b (maskReg (3 + L)))) s _
    rw [List.append_assoc]
    -- The low half, into `a`.
    refine WP.block_append (WP.mono (ih g a (b :: rs) s (by omega_using [hg, hp]) (by simp; omega_using [hlen]) hnd hin hm
      h7 hr) fun s₁ ⟨v₁, a7₁, k₁, m₁⟩ => ?_)
    obtain hmk : ∀ {s' : State} {l : List Reg}, Keep l s s' → (∀ r ∈ l, r ∈ treeRegs ∨ r = .a7) →
        ∀ c < 6, s'.gpr (maskReg c) = maskOf (t.testBit c) := fun k hl c hc => by
      rw [k.gpr fun h => by
        rcases hl _ h with h' | h'
        · exact (maskReg_ne c hc).2.2 h'
        · exact (maskReg_ne c hc).1 h']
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
    refine wp_pick hab (hb.2.2.2 _ hL3) (hmk k₁₂ hl₂ _ hL3) fun s₃ v₃ k₃ m₃ => WP.block_nil ⟨?_, ?_, ?_, ?_⟩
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

end

/-! ## The window and the digit -/

section

open VG VG.RISCV64 VG.RISCV64.Steps VG.Impl.Ecdsa.RISCV64 VG.Impl.Weierstrass.RISCV64 VG.Proof.Mont
open VG.Impl.Ecdsa.RISCV64.CombU (MS digit row horner4 posS rowSel nc)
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
    rw [u₅.gpr, u₄.gpr, u₄.other .s5 (by decide), u₃.gpr, u₃.other .s5 (by decide), hw.s0, h0]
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

/-- `t6`'s bits `d, d + 4, …` by Horner's rule into `t2`. -/
theorem horner4_ok : ∀ (k d : Nat) {s : State}, d + 4 * k ≤ 64 →
    WP isa (.block (horner4 d k)) s fun s' =>
      s'.gpr .t2 = BitVec.ofNat 64 (hornerS (fun q => ((s.gpr .t6).getLsbD q).toNat) 4 d k) ∧
      Rest [.t1, .t2] s s' ∧ s'.mem = s.mem
  | 0, d, s, _ => by
    rw [horner4]
    exact wp_li (imm := 0) (by decide) fun s' u => WP.block_nil ⟨u.gpr, u.rest (by decide), u.mem⟩
  | k + 1, d, s, hk => by
    rw [horner4]
    refine WP.block_append (WP.mono (horner4_ok k (d + 4) (by omega_using [hk])) fun s₁ ⟨v₁, r₁, m₁⟩ => ?_)
    refine wp_srl (by omega_using [hk]) fun s₂ u₂ => wp_andi (by decide) fun s₃ u₃ => wp_add fun s₄ u₄ => ?_
    refine wp_add fun s₅ u₅ => WP.block_nil ⟨?_, ?_, ?_⟩
    · have hl := VG.Proof.Weierstrass.hornerS_lt (v := fun q => ((s.gpr .t6).getLsbD q).toNat)
        (fun _ => Bool.toNat_le _) 4 (d + 4) k
      have hk2 : 2 ^ k ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) (by omega_using [hk])
      rw [u₅.gpr, u₄.gpr, u₄.other .t1 (by decide), u₃.gpr, u₃.other .t2 (by decide), u₂.other .t2 (by decide), v₁,
        u₂.gpr, r₁.gpr .t6 (by decide), show BitVec.ofInt 64 1 = 1 from rfl,
        VG.Proof.Weierstrass.RISCV64.and1, BitVec.testBit_toNat]
      simp only [hornerS]
      apply BitVec.eq_of_toNat_eq
      generalize hornerS (fun q => ((s.gpr .t6).getLsbD q).toNat) 4 (d + 4) k = b at hl ⊢
      have z : (0 : BitVec 64).toNat = 0 := rfl
      have o : (1 : BitVec 64).toNat = 1 := rfl
      cases h : (s.gpr .t6).getLsbD d
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.toNat_false, BitVec.toNat_add, BitVec.toNat_ofNat]
        omega_using [hl, hk2, z]
      · simp only [↓reduceIte, Bool.toNat_true, BitVec.toNat_add, BitVec.toNat_ofNat]
        omega_using [hl, hk2, o]
    · exact r₁.trans ((u₂.rest (by decide)).trans ((u₃.rest (by decide)).trans ((u₄.rest (by decide)).trans
        (u₅.rest (by decide)))))
    · rw [u₅.mem, u₄.mem, u₃.mem, u₂.mem, m₁]

/-- The low teeth of the window `x`, 4 bits apart. -/
abbrev lowOf4 (x : BitVec 64) : Nat := hornerS (fun q => (x.getLsbD q).toNat) 4 0 6

/-- The digit of the window in `t6`: the entry's number in `t2`, the top
tooth's mask at `MS`. -/
theorem digit_ok {s : State} {base : Addr} (hw : WsReg s base) :
    WP isa (.block digit) s fun s' =>
      s'.gpr .t2 = BitVec.ofNat 64 (if (s.gpr .t6).getLsbD 24 then lowOf4 (s.gpr .t6) else 63 - lowOf4 (s.gpr .t6)) ∧
      word s'.mem base 3456 = maskOf (!(s.gpr .t6).getLsbD 24) ∧
      Outside base 3456 8 s.mem s'.mem ∧ Rest [.t1, .t2, .t3, .t4] s s' := by
  have hn := hw.nowrap
  rw [digit, ms_eq]
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  refine WP.block_append (WP.mono (horner4_ok 6 0 (by decide)) fun s₁ ⟨v₁, r₁, m₁⟩ => ?_)
  refine wp_srl (by decide) fun s₂ u₂ => wp_andi (by decide) fun s₃ u₃ => wp_subi (imm := 1) (by decide) fun s₄ u₄ => ?_
  obtain hw₄ : WsReg s₄ base := hw.of_rest (((r₁.mono (ws' := [.t1, .t2, .t3]) (by decide)).trans
    ((u₂.rest (ws := [.t1, .t2, .t3]) (by decide)).trans ((u₃.rest (by decide)).trans (u₄.rest (by decide))))))
  obtain a4 : s₄.gpr .t3 = maskOf (!(s.gpr .t6).getLsbD 24) := by
    rw [u₄.gpr, u₃.gpr, u₂.gpr, r₁.gpr .t6 (by decide), show BitVec.ofInt 64 1 = 1 from rfl,
      VG.Proof.Weierstrass.RISCV64.and1, ← BitVec.testBit_toNat, top_fact]
  refine VG.Proof.Weierstrass.RISCV64.sdAt_ws hw₄ (by decide) (d := 3456) (by decide) (by decide) fun s₅ u₅ => ?_
  refine wp_srl (by decide) fun s₆ u₆ => wp_xor fun s₇ u₇ => WP.block_nil ⟨?_, ?_, ?_, ?_⟩
  · have hl : lowOf4 (s.gpr .t6) < 64 :=
      VG.Proof.Weierstrass.hornerS_lt (v := fun q => ((s.gpr .t6).getLsbD q).toNat) (fun _ => Bool.toNat_le _) 4 0 6
    rw [u₇.gpr, u₆.gpr, u₆.other .t2 (by decide), u₅.gpr, a4, u₄.other .t2 (by decide),
      u₃.other .t2 (by decide), u₂.other .t2 (by decide), v₁]
    exact idx_fact _ hl _
  · rw [u₇.mem, u₆.mem, u₅.mem, word_writeW_self, a4]
  · rw [u₇.mem, u₆.mem, u₅.mem, u₄.mem, u₃.mem, u₂.mem, m₁]; exact writeW_outside _ _ _ (by omega_using [])
  · exact (r₁.mono (by decide)).trans ((u₂.rest (by decide)).trans ((u₃.rest (by decide)).trans
      ((u₄.rest (by decide)).trans (((u₅.rest []).mono (by decide)).trans ((u₆.rest (by decide)).trans (u₇.rest (by decide)))))))

/-- The digit of comb `c` in round `i` from the window at `p = 28 c + i`:
`hIdx` and `hTop`, 4 rounds. -/
theorem teeth_eq4 {x : BitVec 64} {B c i : Nat} (hx : ∀ b < 25, x.getLsbD b = B.testBit (28 * c + i + b)) :
    (if x.getLsbD 24 then lowOf4 x else 63 - lowOf4 x) = hIdx B 7 4 c i ∧ x.getLsbD 24 = hTop B 7 4 c i := by
  have hl : lowOf4 x = hLow B 7 4 c i := by
    unfold lowOf4 hLow
    refine VG.Proof.Weierstrass.hornerS_congr fun j hj => ?_
    show (x.getLsbD (0 + j * 4)).toNat = hBitN B (c * 7 * 4 + i + j * 4)
    rw [hx _ (by omega_using [hj]), hBitN, show 28 * c + i + (0 + j * 4) = c * 7 * 4 + i + j * 4 by omega_using []]
  have ht : x.getLsbD 24 = hTop B 7 4 c i := by
    rw [hx 24 (by decide), hTop, show 28 * c + i + 24 = c * 7 * 4 + i + (7 - 1) * 4 by omega_using []]
  refine ⟨?_, ht⟩
  rw [hIdx, ← ht, ← hl]

/-- `[q ≥ k]` by `sltu` and `xori`. -/
theorem ge_bit {q k : Nat} (hq : q < 2 ^ 64) (hk : k < 2 ^ 64) :
    ((if BitVec.ofNat 64 q < BitVec.ofNat 64 k then (1 : BitVec 64) else 0) ^^^ BitVec.ofInt 64 1) =
      BitVec.ofNat 64 (if q < k then 0 else 1) := by
  have e : (BitVec.ofNat 64 q < BitVec.ofNat 64 k) = (q < k) := by
    rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq, Nat.mod_eq_of_lt hk]
  by_cases h : q < k
  · simp only [e, h, ↓reduceIte]; decide
  · simp only [e, h, ↓reduceIte]; decide

/-- One of the round's comparisons: `t1 += [q ≥ k]`. -/
theorem cmpAdd_ok {is : List Instr} {Q : State → Prop} {s : State} {q a k : Nat} (hk : k < 2048) (hq : q < 2048)
    (h1 : s.gpr .s1 = BitVec.ofNat 64 q) (ht : s.gpr .t1 = BitVec.ofNat 64 a)
    (cont : ∀ s', s'.gpr .t1 = BitVec.ofNat 64 (a + if q < k then 0 else 1) → s'.gpr .s1 = BitVec.ofNat 64 q →
      Rest [.t0, .t1, .t2] s s' → s'.mem = s.mem → WP isa (.block is) s' Q) :
    WP isa (.block (.li .t0 (k : Int) :: .sltu .t2 ctr .t0 :: .logicImm .xor .t2 .t2 1 :: .add .t1 .t1 .t2 :: is)) s Q := by
  refine wp_li hk fun s₁ u₁ => wp_sltu fun s₂ u₂ => Comb.wp_xori (by decide) fun s₃ u₃ => wp_add fun s₄ u₄ => ?_
  refine cont s₄ ?_ ?_ ?_ ?_
  · rw [u₄.gpr, u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide), ht, u₃.gpr, u₂.gpr,
      u₁.other _ (by decide), h1, u₁.gpr, ge_bit (by omega_using [hq]) (by omega_using [hk]), BitVec.ofNat_add_ofNat]
  · rw [u₄.other _ (by decide), u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide), h1]
  · exact (u₁.rest (by decide)).trans ((u₂.rest (by decide)).trans ((u₃.rest (by decide)).trans (u₄.rest (by decide))))
  · rw [u₄.mem, u₃.mem, u₂.mem, u₁.mem]

/-- The round as `posS` sums it. -/
theorem hRnd4_sum {nc q : Nat} : hRnd4 nc q =
    0 + (if q < nc then 0 else 1) + (if q < 2 * nc then 0 else 1) + (if q < 3 * nc then 0 else 1) := by
  unfold hRnd4
  by_cases h1 : q < nc
  · rw [ite_t h1, ite_t h1, ite_t (by omega_using [h1]), ite_t (by omega_using [h1])]
  by_cases h2 : q < 2 * nc
  · rw [ite_f h1, ite_t h2, ite_f h1, ite_t h2, ite_t (by omega_using [h2])]
  by_cases h3 : q < 3 * nc
  · rw [ite_f h1, ite_f h2, ite_t h3, ite_f h1, ite_f h2, ite_t h3]
  · rw [ite_f h1, ite_f h2, ite_f h3, ite_f h1, ite_f h2, ite_f h3]

/-- For step `q < 76`: the round in `t1`, the comb in `t5`, `p = 28 c + i` in
`t0`. -/
theorem posS_ok {s : State} {q : Nat} (hq : q < 4 * nc) (h1 : s.gpr .s1 = BitVec.ofNat 64 q) :
    WP isa (.block posS) s fun s' =>
      s'.gpr .t1 = BitVec.ofNat 64 (hRnd4 nc q) ∧ s'.gpr .t5 = BitVec.ofNat 64 (hCmb4 nc q) ∧
      s'.gpr .t0 = BitVec.ofNat 64 (28 * hCmb4 nc q + hRnd4 nc q) ∧
      Rest [.t0, .t1, .t2, .t5] s s' ∧ s'.mem = s.mem := by
  have hq' : q < 76 := hq
  have hr := hRnd4_lt 19 q
  have hb := hRnd4_bounds (nc := 19) hq'
  simp only [posS, liAt_lt (show nc < 2048 by decide), liAt_lt (show 2 * nc < 2048 by decide),
    liAt_lt (show 3 * nc < 2048 by decide), liAt_lt (show nc - 1 < 2048 by decide), liAt_lt (show 28 < 2048 by decide)]
  rw [show nc = 19 from rfl]
  refine wp_li (imm := 0) (by decide) fun s₀ u₀ => ?_
  refine cmpAdd_ok (q := q) (a := 0) (k := 19) (by decide) (by omega_using [hq'])
    (by rw [u₀.other _ (by decide), h1]) u₀.gpr fun s₁ a₁ q₁ r₁ m₁ => ?_
  refine cmpAdd_ok (k := 38) (by decide) (by omega_using [hq']) q₁ a₁ fun s₂ a₂ q₂ r₂ m₂ => ?_
  refine cmpAdd_ok (k := 57) (by decide) (by omega_using [hq']) q₂ a₂
    fun s₃ a₃ q₃ r₃ m₃ => ?_
  rw [← hRnd4_sum (nc := 19)] at a₃
  refine wp_li (by decide) fun s₄ u₄ => wp_mul fun s₅ u₅ => wp_sub fun s₆ u₆ => wp_li (by decide) fun s₇ u₇ => ?_
  refine wp_sub fun s₈ u₈ => wp_li (by decide) fun s₉ u₉ => wp_mul fun s₁₀ u₁₀ => wp_add fun s₁₁ u₁₁ => ?_
  refine WP.block_nil ?_
  have hr19 : hRnd4 19 q * 19 < 2 ^ 64 := by have := hRnd4_lt 19 q; omega_using [this]
  obtain v5 : s₅.gpr .t2 = BitVec.ofNat 64 (hRnd4 19 q * 19) := by
    rw [u₅.gpr, u₄.other _ (by decide), a₃, u₄.gpr, bv_mul (by omega_using [hr]) (by decide) hr19]
  obtain v6 : s₆.gpr .t5 = BitVec.ofNat 64 (q - 19 * hRnd4 19 q) := by
    rw [u₆.gpr, u₅.other _ (by decide), u₄.other _ (by decide), q₃, v5,
      bv_sub (by omega_using [hq']) (by have := hb.1; omega_using [this]), Nat.mul_comm]
  obtain v8 : s₈.gpr .t5 = BitVec.ofNat 64 (hCmb4 19 q) := by
    rw [u₈.gpr, u₇.gpr, u₇.other _ (by decide), v6, bv_sub (by decide) (by have := hb.2; omega_using [this, hb.1])]
    rfl
  obtain i8 : s₈.gpr .t1 = BitVec.ofNat 64 (hRnd4 19 q) := by
    rw [u₈.other _ (by decide), u₇.other _ (by decide), u₆.other _ (by decide), u₅.other _ (by decide),
      u₄.other _ (by decide), a₃]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [u₁₁.other _ (by decide), u₁₀.other _ (by decide), u₉.other _ (by decide), i8]
  · rw [u₁₁.other _ (by decide), u₁₀.other _ (by decide), u₉.other _ (by decide), v8]
  · rw [u₁₁.gpr, u₁₀.gpr, u₉.other _ (by decide), v8, u₉.gpr, u₁₀.other _ (by decide), u₉.other _ (by decide), i8,
      bv_mul (by have := hCmb4_lt (nc := 19) hq'; omega_using [this]) (by decide)
        (by have := hCmb4_lt (nc := 19) hq'; omega_using [this]), BitVec.ofNat_add_ofNat, Nat.mul_comm]
  · exact ((((((((((((u₀.rest (ws := [.t0, .t1, .t2, .t5]) (by decide)).trans (r₁.mono (by decide))).trans (r₂.mono (by decide))).trans (r₃.mono (by decide))).trans (u₄.rest (by decide))).trans (u₅.rest (by decide))).trans (u₆.rest (by decide))).trans (u₇.rest (by decide))).trans (u₈.rest (by decide))).trans (u₉.rest (by decide))).trans (u₁₀.rest (by decide))).trans (u₁₁.rest (by decide)))
  · rw [u₁₁.mem, u₁₀.mem, u₉.mem, u₈.mem, u₇.mem, u₆.mem, u₅.mem, u₄.mem, m₃, m₂, m₁, u₀.mem]

/-- The row of step `q`: its comb, but `18 + i` for the top comb. -/
def hRow4 (nc q : Nat) : Nat := hCmb4 nc q + if hCmb4 nc q = nc - 1 then hRnd4 nc q else 0

theorem hRow4_lt {nc q : Nat} (hq : q < 4 * nc) : hRow4 nc q < nc + 3 := by
  have h1 := hCmb4_lt hq
  have h2 := hRnd4_lt nc q
  unfold hRow4
  split
  · rename_i h; omega_using [h, h2, h1]
  · omega_using [h1]

/-- The comparison of the comb with the top one, for combs below 19. -/
theorem top_bit : ∀ c < 19, (if (BitVec.ofNat 64 c ^^^ BitVec.ofNat 64 18) < BitVec.ofNat 64 1 then (1 : BitVec 64)
    else 0) = BitVec.ofNat 64 (if c = 18 then 1 else 0) := by
  decide

/-- The row, in `t5`. -/
theorem rowSel_ok {s : State} {q : Nat} (hq : q < 4 * nc) (h1 : s.gpr .s1 = BitVec.ofNat 64 q) :
    WP isa (.block rowSel) s fun s' =>
      s'.gpr .t5 = BitVec.ofNat 64 (hRow4 nc q) ∧ Rest [.t0, .t1, .t2, .t3, .t5] s s' ∧ s'.mem = s.mem := by
  have hq' : q < 76 := hq
  rw [rowSel, List.append_assoc]
  refine WP.block_append (WP.mono (posS_ok hq h1) fun s₁ ⟨i₁, c₁, _, r₁, m₁⟩ => ?_)
  simp only [liAt_lt (show nc - 1 < 2048 by decide), List.cons_append, List.nil_append]
  rw [show nc = 19 from rfl] at i₁ c₁ ⊢
  refine wp_li (by decide) fun s₂ u₂ => wp_xor fun s₃ u₃ => wp_li (imm := 1) (by decide) fun s₄ u₄ => ?_
  refine wp_sltu fun s₅ u₅ => wp_mul fun s₆ u₆ => wp_add fun s₇ u₇ => WP.block_nil ⟨?_, ?_, ?_⟩
  · have hc := hCmb4_lt (nc := 19) hq'
    have hr := hRnd4_lt 19 q
    rw [u₇.gpr, u₆.other _ (by decide), u₅.other _ (by decide), u₄.other _ (by decide), u₃.other _ (by decide),
      u₂.other _ (by decide), c₁, u₆.gpr, u₅.gpr, u₄.gpr, u₄.other _ (by decide), u₃.gpr, u₂.gpr,
      u₂.other _ (by decide), c₁, top_bit _ hc, u₅.other _ (by decide), u₄.other _ (by decide), u₃.other _ (by decide),
      u₂.other _ (by decide), i₁]
    unfold hRow4
    by_cases h : hCmb4 19 q = 18
    · rw [ite_t h, ite_t (show hCmb4 19 q = 19 - 1 from h),
        bv_mul (by decide) (by omega_using [hr]) (by omega_using [hr]), Nat.one_mul, BitVec.ofNat_add_ofNat]
    · rw [ite_f h, ite_f (show ¬ hCmb4 19 q = 19 - 1 from h),
        bv_mul (by decide) (by omega_using [hr]) (by omega_using [hr]), Nat.zero_mul, BitVec.ofNat_add_ofNat]
  · exact (r₁.mono (by decide)).trans ((u₂.rest (by decide)).trans ((u₃.rest (by decide)).trans
      ((u₄.rest (by decide)).trans ((u₅.rest (by decide)).trans ((u₆.rest (by decide)).trans (u₇.rest (by decide)))))))
  · rw [u₇.mem, u₆.mem, u₅.mem, u₄.mem, u₃.mem, u₂.mem, m₁]

/-- The row: `a0 = s4 + 9216 c` for `c` in `t5`. -/
theorem row_ok {s : State} {cc : Nat} (hc : cc < 2 ^ 32) (h5 : s.gpr .t5 = BitVec.ofNat 64 cc) :
    WP isa (.block row) s fun s' =>
      s'.gpr .a0 = s.gpr .s4 + BitVec.ofNat 64 (9216 * cc) ∧ Rest [.t0, .t1, .a0] s s' ∧ s'.mem = s.mem := by
  rw [row]
  refine wp_sll (by decide) fun s₁ u₁ => wp_sll (by decide) fun s₂ u₂ => wp_add fun s₃ u₃ => ?_
  refine wp_add fun s₄ u₄ => WP.block_nil ⟨?_, ?_, ?_⟩
  · rw [u₄.gpr, u₃.other .s4 (by decide), u₂.other .s4 (by decide), u₁.other .s4 (by decide), u₃.gpr,
      u₂.other .t0 (by decide), u₁.gpr, u₂.gpr, u₁.other .t5 (by decide), h5]
    congr 1
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.shiftLeft_eq, Nat.shiftLeft_eq]
    have := hc
    omega_using []
  · exact (u₁.rest (by decide)).trans ((u₂.rest (by decide)).trans ((u₃.rest (by decide)).trans
      (u₄.rest (by decide))))
  · rw [u₄.mem, u₃.mem, u₂.mem, u₁.mem]

end

/-! ## The table and the entry -/

section

open VG VG.RISCV64 VG.RISCV64.Steps VG.Impl.Ecdsa.RISCV64.Comb VG.Impl.Ecdsa.RISCV64.CombU VG.Proof.Mont
open VG.Impl.Ecdsa.RISCV64.WindowU (c)
open VG.Proof.Weierstrass.RISCV64 (maskOf WsReg copy_ok sel_ok ld_ws)
open VG.Proof.Weierstrass (Unch hIdx hTop combAt)
open VG.Proof.X25519.RISCV64 (Rest)

/-- The words of P-521's tables for Hamburg's comb in 4 rounds: the 19 combs'
rows, then the top comb's scaled ones. -/
abbrev tabWords : List (BitVec 64) := Impl.Weierstrass.tcombWords 9 (2 ^ 576) Spec.P521.curve.p (Impl.P521.hcomb4 ++ Impl.P521.hcomb4S)

/-- What the comb needs of the table at `T`, for the working space at `base`. -/
structure TabOk (s : State) (base T : Addr) : Prop where
  held : ∀ i < 25344, s.mem.readW (T + BitVec.ofNat 64 (8 * i)) 64 = tabWords.getD i 0
  al : T.toNat % 64 = 0
  rd : (⟨T, 202752⟩ : Region) ∈ s.rd
  fit : T.toNat + 202752 ≤ 2 ^ 64
  far : ∀ d < 202752, 8192 ≤ ofs base (T + BitVec.ofNat 64 d)

/-- Memory changed only in the working space keeps the table. -/
theorem TabOk.of_mem {s s' : State} {base T : Addr} (h : TabOk s base T) (hrd : s'.rd = s.rd)
    (hm : ∀ x, 8192 ≤ ofs base x → s'.mem x = s.mem x) : TabOk s' base T where
  held i hi := by
    rw [← h.held i hi]
    refine Mem.readW_congr fun b hb => hm _ ?_
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
    exact h.far _ (by omega_using [hi, hb])
  al := h.al
  rd := hrd ▸ h.rd
  fit := h.fit
  far := h.far

theorem TabOk.of_outside {s s' : State} {base T : Addr} (h : TabOk s base T) (hrd : s'.rd = s.rd) {o n : Nat}
    (hon : o + n ≤ 8192) (ho : Outside base o n s.mem s'.mem) : TabOk s' base T :=
  h.of_mem hrd fun x hx => ho x (.inr (by omega_using [hon, hx]))

/-- Memory but the working space keeps the table. -/
theorem TabOk.of_unch {s s' : State} {base T : Addr} (h : TabOk s base T) (hrd : s'.rd = s.rd)
    {W : List (Nat × Nat)} (hW : ∀ w ∈ W, w.1 + w.2 ≤ 8192) (hu : Unch base W s.mem s'.mem) : TabOk s' base T :=
  h.of_mem hrd fun x hx => hu.far fun w hw => by have := hW w hw; omega_using [hx, this]

/-- The address of quadword `q` of entry `e` of row `j`. -/
theorem entAddr_row (T : Addr) (j q e : Nat) :
    entAddr (T + BitVec.ofNat 64 (9216 * j)) q e = T + BitVec.ofNat 64 (8 * (j * (64 * (2 * 9)) + e * (2 * 9) + q)) := by
  rw [entAddr, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  congr 2
  omega_using []

/-- What the scan of row `j` needs. -/
theorem rowOk_of_tab {s : State} {base T : Addr} (h : TabOk s base T) {j q : Nat} (hj : j < 22) (hq : q < 18) :
    RowOk s (T + BitVec.ofNat 64 (9216 * j)) q := by
    intro e he
    rw [entAddr_row]
    obtain hd : 8 * (j * (64 * (2 * 9)) + e * (2 * 9) + q) + 8 ≤ 202752 := by omega_using [hj, hq, he]
    refine ⟨?_, ⟨_, List.mem_append_left _ h.rd, Offset.contains_base T hd (by omega_using [hj, hq, he])⟩⟩
    have hf := h.fit
    obtain e : (T + BitVec.ofNat 64 (8 * (j * (64 * (2 * 9)) + e * (2 * 9) + q))).toNat =
        T.toNat + 8 * (j * (64 * (2 * 9)) + e * (2 * 9) + q) := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 8 * (j * (64 * (2 * 9)) + e * (2 * 9) + q) <
        2 ^ 64 by omega_using [hj, hq, he]), Nat.mod_eq_of_lt (by omega_using [hj, hq, he, hf])]
    have := h.al
    rw [e]
    omega_using [this]

/-- The registers `scans` writes. -/
abbrev scanRegs : List Reg := treeRegs ++ ([.a7, .a0] : List Reg)

/-- While the entry's quadwords are selected, `n` of the 18 left. -/
structure ScanInv (base A : Addr) (t : Nat) (s₀ : State) (n : Nat) (s : State) : Prop where
  le : n ≤ 18
  a7 : s.gpr .a7 = A + BitVec.ofNat 64 (8 * (18 - n))
  a0 : s.gpr .a0 = base + BitVec.ofNat 64 (1288 + 8 * (18 - n))
  val : ∀ q < 18 - n, word s.mem base (1288 + 8 * q) = s₀.mem.readW (entAddr A q (t % 64)) 64
  out : Outside base 1288 (8 * (18 - n)) s₀.mem s.mem
  rest : Rest scanRegs s₀ s

/-- One quadword of entry `t % 64` of row `j`. -/
theorem scanStep_ok {base T : Addr} {j t : Nat} (hj : j < 22) {s₀ : State} (hw : WsReg s₀ base) (hT : TabOk s₀ base T)
    (hm : ∀ c < 6, s₀.gpr (maskReg c) = maskOf (t.testBit c)) {n : Nat} (h1 : 1 ≤ n) {s : State}
    (hI : ScanInv base (T + BitVec.ofNat 64 (9216 * j)) t s₀ n s) :
    WP isa (.block Impl.Ecdsa.RISCV64.CombU.scanStep) s fun s' => ScanInv base (T + BitVec.ofNat 64 (9216 * j)) t s₀ (n - 1) s' ∧
      s'.gpr .t1 = base + BitVec.ofNat 64 1432 := by
  have hn := hw.nowrap
  have hal := hw.al
  have hle := hI.le
  generalize hA : T + BitVec.ofNat 64 (9216 * j) = A at hI ⊢
  generalize hq : 18 - n = q at hI
  obtain ⟨-, ha7, ha0, hv, hO, hR⟩ := hI
  rw [hq] at ha7 ha0 hv hO
  obtain hqn : q < 18 := by omega_using [hq, h1, hle]
  obtain hq' : 18 - (n - 1) = q + 1 := by omega_using [hq, h1, hle]
  obtain hwr : (⟨base, 8192⟩ : Region) ∈ s.wr := by rw [hR.wr]; exact hw.wr
  obtain hm' : ∀ c < 6, s.gpr (maskReg c) = maskOf (t.testBit c) := fun c hc => by
    rw [hR.gpr _ ((by decide : ∀ c < 6, maskReg c ∉ scanRegs) c hc)]
    exact hm c hc
  obtain ea : ∀ e, entAddr (A + BitVec.ofNat 64 (8 * q)) 0 e = entAddr A q e := fun e => by
    rw [entAddr, entAddr, BitVec.add_assoc, BitVec.ofNat_add_ofNat]; congr 2; omega_using []
  obtain hr : RowOk s (A + BitVec.ofNat 64 (8 * q)) 0 := fun e he => by
    rw [ea, hR.rd, hR.wr, ← hA]; exact rowOk_of_tab hT hj hqn e he
  unfold Impl.Ecdsa.RISCV64.CombU.scanStep
  refine WP.block_append (WP.mono (WP.rdwr (groups_ok (q := 0) (t := t) (by decide) (A := A + BitVec.ofNat 64 (8 * q)) 3 0 Reg.t0
    ([.t1, .t2, .t3, .t4, .t5, .t6] : List Reg) s (by decide) (by decide) (by decide) (fun r hr' => hr') hm'
    (by rw [ha7]; simp) hr)) fun s₁ ⟨⟨v₁, a7₁, k₁, m₁⟩, rd₁, wr₁, sp₁⟩ => ?_)
  rw [show 8 * 0 + t % 2 ^ (3 + 3) = t % 64 by rw [Nat.mul_zero, Nat.zero_add], ea] at v₁
  refine wp_sd (a := off base (1288 + 8 * q)) (by decide)
    (by rw [k₁.gpr (by decide), ha0, off]; exact BitVec.add_zero _)
    (by simp only [off]; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega_using [hal])
    ⟨_, by rw [wr₁]; exact hwr, Offset.contains_base base (by omega_using [hqn])
      (by omega_using [hqn])⟩ fun s₂ u₂ => ?_
  refine wp_addi (imm := 8) (by decide) fun s₃ u₃ => WP.cons (exec_li (by decide)) ?_
  obtain u₄ := Upd.write s₃ .t2 (BitVec.ofInt 64 (1 - 8 * (eb : Int)))
  generalize s₃.write .t2 (BitVec.ofInt 64 (1 - 8 * (eb : Int))) = s₄ at u₄ ⊢
  refine wp_sll (by decide) fun s₅ u₅ => wp_add fun s₆ u₆ => ?_
  rw [show c.sl Impl.Ecdsa.RISCV64.DX + 144 = 1432 from rfl]
  refine wp_addi (imm := 1432) (by decide) fun s₇ u₇ => WP.block_nil ?_
  obtain m₇ : s₇.mem = s.mem.writeW (off base (1288 + 8 * q)) (s.mem.readW (entAddr A q (t % 64)) 64) := by
    rw [u₇.mem, u₆.mem, u₅.mem, u₄.mem, u₃.mem, u₂.mem, m₁, v₁]
  obtain O₇ : Outside base (1288 + 8 * q) 8 s.mem s₇.mem := by
    rw [m₇]; exact writeW_outside _ _ _ (by omega_using [hqn])
  obtain R₂ : Rest scanRegs s s₂ :=
    ⟨fun r hr => by rw [u₂.gpr, k₁.gpr fun h => hr (by
        rcases List.mem_append.mp h with h | h
        · exact List.mem_append_left _ h
        · exact List.mem_append_right _ (by simp only [List.mem_singleton] at h; simp [h]))],
      by rw [u₂.rd, rd₁], by rw [u₂.wr, wr₁], by rw [u₂.sp, sp₁]⟩
  obtain R₇ : Rest scanRegs s s₇ := R₂.trans ((u₃.rest (by decide)).trans ((u₄.rest (by decide)).trans
    ((u₅.rest (by decide)).trans ((u₆.rest (by decide)).trans (u₇.rest (by decide))))))
  refine ⟨⟨by omega_using [hle], ?_, ?_, ?_, ?_, hR.trans R₇⟩, ?_⟩
  · rw [u₇.other _ (by decide), u₆.gpr, u₅.gpr, u₅.other .a7 (by decide), u₄.gpr, u₄.other .a7 (by decide),
      u₃.other .a7 (by decide), u₂.gpr, a7₁, hq', BitVec.add_assoc, BitVec.add_assoc,
      show BitVec.ofInt 64 (1 - 8 * (eb : Int)) <<< 3 = BitVec.ofInt 64 (8 - 9216) from by decide]
    congr 1
    rw [show BitVec.ofNat 64 (1152 * (0 + 2 ^ 3)) + BitVec.ofInt 64 (8 - 9216) = BitVec.ofNat 64 8 from by decide,
      BitVec.ofNat_add_ofNat]
    rfl
  · rw [u₇.other _ (by decide), u₆.other _ (by decide), u₅.other _ (by decide), u₄.other _ (by decide), u₃.gpr,
      u₂.gpr, k₁.gpr (by decide), ha0, hq', BitVec.add_assoc, BitVec.ofNat_add_ofNat]
    rfl
  · rw [hq']
    intro i hi
    by_cases hin : i < q
    · rw [O₇.word (by omega_using [hin]) (by omega_using [hqn, hin]), hv i hin]
    · obtain rfl : i = q := by omega_using [hi, hin]
      rw [m₇, word_writeW_self, ← hA]
      refine (Mem.readW_congr fun b hb => (hO _ (.inr ?_)).symm).symm
      rw [entAddr_row, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
      have := hT.far (8 * (j * (64 * (2 * 9)) + t % 64 * (2 * 9) + i) + b) (by
        have := Nat.mod_lt t (show 64 > 0 by decide); omega_using [hj, hqn, hb])
      omega
  · rw [hq']
    exact (hO.mono (Nat.le_refl _) (by omega_using [])).trans (O₇.mono (by omega_using []) (by omega_using []))
  · rw [u₇.gpr, u₆.other _ (by decide), u₅.other _ (by decide), u₄.other _ (by decide), u₃.other _ (by decide),
      R₂.gpr _ (by decide), hR.gpr _ (by decide), hw.s0]

/-- The 18 quadwords of entry `t % 64` of row `j` to `D`. -/
theorem scans_ok {base T : Addr} {j t : Nat} (hj : j < 22) {s : State} (hw : WsReg s base) (hT : TabOk s base T)
    (h0 : s.gpr .a0 = T + BitVec.ofNat 64 (9216 * j)) (hm : ∀ c < 6, s.gpr (maskReg c) = maskOf (t.testBit c)) :
    WP isa Impl.Ecdsa.RISCV64.CombU.scans s fun s' =>
      (∀ q < 18, word s'.mem base (1288 + 8 * q) = s.mem.readW (entAddr (s.gpr .a0) q (t % 64)) 64) ∧
      Outside base 1288 (8 * 18) s.mem s'.mem ∧ Rest scanRegs s s' := by
  unfold Impl.Ecdsa.RISCV64.CombU.scans
  rw [show c.sl Impl.Ecdsa.RISCV64.DX = 1288 from rfl]
  refine WP.seq (wp_mv fun s₁ u₁ => wp_addi (imm := 1288) (by decide) fun s₂ u₂ => WP.block_nil ?_)
  obtain hI : ScanInv base (T + BitVec.ofNat 64 (9216 * j)) t s 18 s₂ := by
    refine ⟨Nat.le_refl _, ?_, ?_, fun q hq => absurd hq (by omega_using []), ?_,
      (u₁.rest (by decide)).trans (u₂.rest (by decide))⟩
    · rw [u₂.other _ (by decide), u₁.gpr, h0, Nat.sub_self]; exact (BitVec.add_zero _).symm
    · rw [u₂.gpr, u₁.other _ (by decide), hw.s0]
    · rw [u₂.mem, u₁.mem]; exact Outside.refl _ _ _ _
  rw [h0]
  refine WP.loop (M := isa) (fun n s' => 1 ≤ n ∧ ScanInv base (T + BitVec.ofNat 64 (9216 * j)) t s n s')
    (fun n s' ⟨h1, hi⟩ => ?_) 18 s₂ ⟨by decide, hI⟩
  refine WP.mono (scanStep_ok hj hw hT hm h1 hi) fun s₃ ⟨hi', ht⟩ => ?_
  obtain he : isa.eval (.ne .a0 .t1) s₃ = some (decide (n - 1 ≠ 0)) := by
    show some (s₃.gpr .a0 != s₃.gpr .t1) = _
    rw [hi'.a0, ht]
    congr 1
    have hl := hi'.le
    have hb := hw.nowrap
    by_cases hz : n - 1 = 0
    · simp [hz]
    · obtain hne : BitVec.ofNat 64 (1288 + 8 * (18 - (n - 1))) ≠ BitVec.ofNat 64 1432 := fun e => by
        have := congrArg BitVec.toNat e
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
        omega_using [this, hz, hl]
      simp [hz, hne]
  by_cases hz : n - 1 = 0
  · rw [hz] at hi'
    exact .inl ⟨by rw [he]; simp [hz], hi'.val, hi'.out, hi'.rest⟩
  · exact .inr ⟨by rw [he]; simp [hz], n - 1, by omega_using [h1], by omega_using [hz], hi'⟩

theorem hcomb_len : (Impl.P521.hcomb4 ++ Impl.P521.hcomb4S).length = 22 := by decide

theorem hcomb_lenH : ∀ j < 22, ((Impl.P521.hcomb4 ++ Impl.P521.hcomb4S).getD j []).length = 64 := by decide

/-- `x R mod p`. -/
abbrev montP (x : Nat) : Nat := x * 2 ^ 576 % Spec.P521.curve.p

/-- Entry `e` of row `j`. -/
abbrev entOf (j e : Nat) : Nat × Nat := combAt (Impl.P521.hcomb4 ++ Impl.P521.hcomb4S) j e

/-- Quadword `q` of entry `e` of row `j`: the words of `x`, then of `y`, in
Montgomery's form. -/
theorem entry_word {s : State} {base T : Addr} (hT : TabOk s base T) {j e q : Nat} (hj : j < 22) (he : e < 64)
    (hq : q < 18) :
    s.mem.readW (entAddr (T + BitVec.ofNat 64 (9216 * j)) q e) 64 =
      if q < 9 then Impl.Weierstrass.wordOf (montP (entOf j e).1) q
      else Impl.Weierstrass.wordOf (montP (entOf j e).2) (q - 9) := by
  rw [entAddr_row, hT.held _ (by omega_using [hj, he, hq])]
  exact Proof.Weierstrass.tcombWords_getD hcomb_len hcomb_lenH hj he hq

/-- `B`, ten words at `KC`. -/
abbrev bOf (m : Mem) (base : Addr) : Nat := wordsVal m base 3376 10

/-- The registers the entry's selection writes. -/
abbrev selRegs : List Reg := [.t0, .t1, .t2, .t3, .t4, .t5, .t6, .a0, .a1, .a2, .a3, .a4, .a5, .a6, .a7]

/-- The entry of step `q` (`s1 = q`, after the decrement), for the comb
`c = hCmb4 19 q` (a round's combs in descending order) in round `i = hRnd4 19 q`,
of `B` the ten words at `KC`: the affine entry `hIdx` of row `hRow4 19 q` (the
comb's, or the top comb's row scaled by `2^i`), in Montgomery's form, in `D`'s
first two slots, and the mask of the top tooth's complement at `MS`. -/
theorem selectA_ok {s : State} {base T : Addr} (hw : WsReg s base) {q : Nat} (hq : q < 76)
    (h1 : s.gpr .s1 = BitVec.ofNat 64 q) (h2 : s.gpr .s4 = T) (hT : TabOk s base T) :
    WP isa selectA s fun s' =>
      wordsVal s'.mem base 1288 9 =
        montP (entOf (hRow4 19 q) (hIdx (bOf s.mem base) 7 4 (hCmb4 19 q) (hRnd4 19 q))).1 ∧
      wordsVal s'.mem base 1360 9 =
        montP (entOf (hRow4 19 q) (hIdx (bOf s.mem base) 7 4 (hCmb4 19 q) (hRnd4 19 q))).2 ∧
      word s'.mem base 3456 = maskOf (!hTop (bOf s.mem base) 7 4 (hCmb4 19 q) (hRnd4 19 q)) ∧
      Unch base [(1288, 144), (3456, 8)] s.mem s'.mem ∧ Rest selRegs s s' := by
  have hn := hw.nowrap
  have hc : hCmb4 19 q < 19 := hCmb4_lt (nc := 19) hq
  have hr := hRnd4_lt 19 q
  have hj : hRow4 19 q < 22 := hRow4_lt (nc := 19) hq
  generalize hB : bOf s.mem base = B
  rw [selectA]
  simp only [List.append_assoc]
  refine WP.seq ?_
  -- The comb and the round.
  refine WP.block_append (WP.mono (posS_ok hq h1) fun s₁ ⟨_, _, p₁, r₁, m₁⟩ => ?_)
  obtain hw₁ := hw.of_rest r₁
  -- The window.
  refine WP.block_append (WP.mono (window_ok hw₁ (p := 28 * hCmb4 19 q + hRnd4 19 q) (by omega_using [hc, hr]) p₁)
    fun s₂ ⟨t₂, r₂, m₂⟩ => ?_)
  rw [m₁, show wordsVal s.mem base 3376 10 = bOf s.mem base from rfl, hB] at t₂
  obtain hw₂ := hw₁.of_rest r₂
  -- The digit.
  refine WP.block_append (WP.mono (digit_ok hw₂) fun s₃ ⟨t₃, pt₃, O₃, r₃⟩ => ?_)
  obtain ⟨ei, et⟩ := teeth_eq4 (x := s₂.gpr .t6) (B := B) (c := hCmb4 19 q) (i := hRnd4 19 q) t₂
  rw [ei] at t₃
  rw [et] at pt₃
  obtain hw₃ := hw₂.of_rest r₃
  generalize hix : hIdx B 7 4 (hCmb4 19 q) (hRnd4 19 q) = ix at t₃
  obtain hix64 : ix < 64 := hix ▸ VG.Proof.Weierstrass.hIdx_lt B 7 4 _ _
  -- The masks.
  refine WP.block_append (WP.mono masks_ok fun s₄ ⟨v₄, r₄, m₄⟩ => ?_)
  obtain hw₄ := hw₃.of_rest r₄
  -- The row.
  obtain q₄ : s₄.gpr .s1 = BitVec.ofNat 64 q := by
    rw [r₄.gpr _ (by decide), r₃.gpr _ (by decide), r₂.gpr _ (by decide), r₁.gpr _ (by decide), h1]
  refine WP.block_append (WP.mono (rowSel_ok hq q₄) fun s₅ ⟨c₅, r₅, m₅⟩ => ?_)
  obtain hw₅ := hw₄.of_rest r₅
  obtain e2 : s₅.gpr .s4 = T := by
    rw [r₅.gpr _ (by decide), r₄.gpr _ (by decide), r₃.gpr _ (by decide), r₂.gpr _ (by decide),
      r₁.gpr _ (by decide), h2]
  refine WP.mono (row_ok (cc := hRow4 19 q) (by omega_using [hj]) c₅) fun s₆ ⟨a₆, r₆, m₆⟩ => ?_
  rw [e2] at a₆
  obtain hw₆ := hw₅.of_rest r₆
  obtain U₆ : Unch base [(3456, 8)] s.mem s₆.mem := by
    rw [m₆, m₅, m₄, ← m₁, ← m₂]; exact O₃.unch
  obtain hT₆ : TabOk s₆ base T :=
    hT.of_unch (by rw [r₆.rd, r₅.rd, r₄.rd, r₃.rd, r₂.rd, r₁.rd]) (by simp) U₆
  obtain hm₆ : ∀ c < 6, s₆.gpr (maskReg c) = maskOf (ix.testBit c) := fun c hc => by
    have : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 := by omega_using [hc]
    rw [r₆.gpr _ (by rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> decide),
      r₅.gpr _ (by rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> decide), v₄ c hc, t₃,
      BitVec.getLsbD_ofNat]
    simp only [show c < 64 by omega_using [hc], decide_true, Bool.true_and]
  -- The scans.
  refine WP.mono (scans_ok hj hw₆ hT₆ a₆ hm₆) fun s₇ ⟨v₇, O₇, r₇⟩ => ?_
  -- What the slots hold.
  obtain hD : ∀ q' < 18, word s₇.mem base (1288 + 8 * q') =
      if q' < 9 then Impl.Weierstrass.wordOf (montP (entOf (hRow4 19 q) ix).1) q'
      else Impl.Weierstrass.wordOf (montP (entOf (hRow4 19 q) ix).2) (q' - 9) := by
    intro q' hq'
    rw [v₇ q' hq', a₆, Nat.mod_eq_of_lt hix64, entry_word hT₆ hj hix64 hq']
  obtain hpx : montP (entOf (hRow4 19 q) ix).1 < 2 ^ 576 :=
    Nat.lt_trans (Nat.mod_lt _ (show 0 < Spec.P521.curve.p by decide)) (by decide)
  obtain hpy : montP (entOf (hRow4 19 q) ix).2 < 2 ^ 576 :=
    Nat.lt_trans (Nat.mod_lt _ (show 0 < Spec.P521.curve.p by decide)) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine Proof.Weierstrass.wordsVal_of_shifts _ _ _ _ _ hpx fun i hi => ?_
    rw [hD i (by omega_using [hi])]; simp only [show i < 9 from hi, ↓reduceIte]; rfl
  · refine Proof.Weierstrass.wordsVal_of_shifts _ _ _ _ _ hpy fun i hi => ?_
    rw [show 1360 + 8 * i = 1288 + 8 * (i + 9) by omega_using [], hD (i + 9) (by omega_using [hi])]
    simp only [show ¬ i + 9 < 9 by omega_using [], ↓reduceIte, Nat.add_sub_cancel]; rfl
  · rw [O₇.word (by omega_using []) (by omega_using []), m₆, m₅, m₄, pt₃]
  · exact (U₆.trans O₇.unch).cover (by decide)
  · exact (r₁.mono (by decide)).trans ((r₂.mono (by decide)).trans ((r₃.mono (by decide)).trans
      ((r₄.mono (by decide)).trans ((r₅.mono (by decide)).trans ((r₆.mono (by decide)).trans (r₇.mono (by decide)))))))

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

/-- The entry in `D`'s first two slots, in Montgomery's form, to limbs, with
`Z = 1`, and `y` negated by the mask at `MS`. -/
theorem entry_ok {s : State} {base : Addr} (hw : WsReg s base) (hK : KH base s)
    {x y : Nat} {cs : Bool} (hx : wv base s 1288 = montP x) (hy : wv base s 1360 = montP y)
    (hms : word s.mem base 3456 = maskOf cs) :
    WP isa entry s fun s' => Kp s s' ∧ Unch base entryW s.mem s'.mem ∧
      Tight (wv base s' 1288) ∧ Tight (wv base s' 1360) ∧ Tight (wv base s' 1432) ∧
      ev base s' 1288 = Fin.ofNat W.p x ∧
      ev base s' 1360 = (if cs then -Fin.ofNat W.p y else Fin.ofNat W.p y) ∧
      ev base s' 1432 = 1 := by
  have hn := hw.nowrap
  obtain wm : ∀ {t t' : State}, t'.mem = t.mem → ∀ d, wv base t' d = wv base t d := fun h d => by
    show wordsVal _ base d 9 = wordsVal _ base d 9; rw [h]
  have hz : wv base s 280 = 0 := hK.zero
  have hot : Tight (wv base s 3736) := hK.to
  have hov : uf (wv base s 3736) = 1 := hK.vo
  show WP isa (.seq (toU 1288 1288) (.seq (toU 1360 1360) (.seq (.block (copy 9 1432 3736))
    (.seq (subCall F 2152 280 1360) (.block (ldAt .a7 .s5 3456 ++ sel 9 1360 1360 2152)))))) s _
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
  -- `Z = 1`.
  refine WP.seq (WP.mono (copy_ok 9 hw₂ (o := 1432) (a := 3736) (by decide) (by decide) (by decide)
    (by decide) (by decide)) fun s₃ ⟨e₃, r₃, O₃⟩ => ?_)
  obtain hw₃ := hw₂.of_rest r₃
  obtain o₃ : ∀ d, d + 72 ≤ 1432 ∨ 1504 ≤ d → d + 72 ≤ 8192 → wv base s₃ d = wv base s₂ d := fun d h h' =>
    O₃.wordsVal (by omega_using [h]) (by omega_using [h'])
  obtain z₃ : wv base s₃ 280 = 0 := by rw [o₃ _ (by decide) (by decide), z₂]
  obtain Z₃ : wv base s₃ 1432 = wv base s 3736 := by
    rw [show wv base s₃ 1432 = wv base s₂ 3736 from e₃, o₂]
  -- `-y`.
  refine WP.seq (WP.mono (usubCall_ok hw₃ (o := 2152) (a := 280) (b := 1360) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by rw [z₃]; exact tight_zero)
    (by rw [o₃ _ (by decide) (by decide)]; exact t₂)) fun s₄ ⟨K₄, t₄, v₄⟩ => ?_)
  obtain hw₄ := hw₃.of_kp K₄.kp
  obtain k₄ := KeepR.of_call K₄
  obtain e₄ : ∀ d, d + 72 ≤ 2152 ∨ 2224 ≤ d → d + 72 ≤ 7616 → wv base s₄ d = wv base s₃ d :=
    fun d h h' => keepR_wv k₄ (by simp only [List.mem_singleton, forall_eq]; omega_using [h]) h'
  obtain U₄ : Unch base [(2152, 72), (7616, 576)] s₃.mem s₄.mem := fun a ha => k₄.mem a ha
  obtain vT : uf (wv base s₄ 2152) = -Fin.ofNat W.p y := by
    have := uf_sub (uv_le (by rw [o₃ _ (by decide) (by decide)]; exact t₂)) v₄
    rw [z₃, uf_zero, o₃ _ (by decide) (by decide), v₂] at this
    rw [this]; grind
  -- The sign.
  refine ldAt_ws hw₄ (d := 3456) (by decide) (by decide) fun s₅ u₅ => ?_
  obtain a7₅ : s₅.gpr .a7 = maskOf cs := by
    rw [u₅.gpr, U₄.word (by decide) (by decide), O₃.word (by decide) (by decide), U₂.word (by decide) (by decide),
      U₁.word (by decide) (by decide), hms]
  obtain hw₅ := hw₄.of_rest (u₅.rest (ws := [.a7]) (by decide))
  refine WP.mono (sel_ok cs 9 hw₅ a7₅ (o := 1360) (a := 1360) (b := 2152)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    fun s₆ ⟨e₆, r₆, O₆⟩ => ?_
  obtain m₅ : ∀ d, wv base s₅ d = wv base s₄ d := wm u₅.mem
  obtain o₆ : ∀ d, d + 72 ≤ 1360 ∨ 1432 ≤ d → d + 72 ≤ 8192 → wv base s₆ d = wv base s₅ d := fun d h h' =>
    O₆.wordsVal (by omega_using [h]) (by omega_using [h'])
  obtain X₆ : wv base s₆ 1288 = wv base s₁ 1288 := by
    rw [o₆ _ (by decide) (by decide), m₅, e₄ _ (by decide) (by decide), o₃ _ (by decide) (by decide), x₂]
  obtain Z₆ : wv base s₆ 1432 = wv base s 3736 := by
    rw [o₆ _ (by decide) (by decide), m₅, e₄ _ (by decide) (by decide), Z₃]
  obtain Y₆ : wv base s₆ 1360 = if cs then wv base s₄ 2152 else wv base s₂ 1360 := by
    rw [show wv base s₆ 1360 = if cs then wv base s₅ 2152 else wv base s₅ 1360 from e₆, m₅, m₅,
      e₄ 1360 (by decide) (by decide), o₃ _ (by decide) (by decide)]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact k₁.kp.trans (k₂.kp.trans ((Kp.of_rest r₃).trans (K₄.kp.trans
      (Kp.of_rest (((u₅.rest (ws := [.a7]) (by decide)).mono (by decide)).trans (r₆.mono (by decide)))
        (ws := [.a7, .t0, .t1])))))
  · exact ((((U₁.trans U₂).trans O₃.unch).trans U₄).trans (show Unch base [(1360, 8 * 9)] s₄.mem s₆.mem by
      rw [← u₅.mem]; exact O₆.unch)).cover (by decide)
  · rw [X₆]; exact t₁
  · rw [Y₆]; cases cs <;> [exact t₂; exact t₄]
  · rw [Z₆]; exact hot
  · show uf (wv base s₆ 1288) = _
    rw [X₆]; exact v₁
  · show uf (wv base s₆ 1360) = _
    rw [Y₆]; cases cs <;> [exact v₂; exact vT]
  · show uf (wv base s₆ 1432) = _
    rw [Z₆]; exact hov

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
abbrev tP : Point W := ptN W VG.Proof.P521.hcombP

/-- What the steps read, as the loop's start `s₀` holds it. -/
structure HPre (base T : Addr) (s₀ : State) : Prop where
  s4 : s₀.gpr .s4 = T
  kh : KH base s₀

/-- The signed entry `E`, `y` negated for a clear top tooth, represents
`[v]P` when the table's entry is `±[v]P`. -/
theorem entry_rep (hL : Law W) {E : Nat × Nat} {top : Bool} {v : Int}
    (h : zmul v tP = if top then ptN W E else negPt (ptN W E)) :
    Rep W (Fin.ofNat W.p E.1) (if !top then -Fin.ofNat W.p E.2 else Fin.ofNat W.p E.2) 1 (zmul v tP) := by
  rw [h]
  cases top
  · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true, ptN, negPt]
    exact rep_affine' hL _ _
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, ptN]
    exact rep_affine' hL _ _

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

/-- `p = p + D` in place, for `p` at `x` (`T` or `J`): `p` stands for `Q + d`,
for `Q` neither `O` nor `d`. -/
theorem maddA_ok (hL : Law W) {s : State} {base : Addr} (hw : WsReg s base) {x y z : Nat}
    (hx : x = 1504 ∧ y = 1576 ∧ z = 1648 ∨ x = 3880 ∧ y = 3952 ∧ z = 4024)
    (hlt : ∀ w ∈ [x, y, z, 1288, 1360], Tight (wordsVal s.mem base w 9))
    {Q d : Point W} (hQ : Spec.Weierstrass.onCurve W Q = true) (hd : Spec.Weierstrass.onCurve W d = true)
    (hD : Rep W (ev base s 1288) (ev base s 1360) 1 d)
    (hJ : InvJ W (ev base s x) (ev base s y) (ev base s z) Q)
    (hZ : Q ≠ .infinity) (hne : Q ≠ d) :
    WP isa (fprog F (maddJ S ⟨x, y, z⟩ ⟨1288, 1360, 1432⟩ ⟨x, y, z⟩)) s fun s' =>
      Kp s s' ∧ Unch base [(x, 216), (1720, 432), (7616, 576)] s.mem s'.mem ∧
      (∀ w ∈ [x, y, z], Tight (wordsVal s'.mem base w 9)) ∧
      InvJ W (ev base s' x) (ev base s' y) (ev base s' z) (Spec.Weierstrass.add Q d) := by
  obtain rfl := Rep.eq_affine hL hD
  refine WP.mono (fp9_ok hw _ [x, y, z, 1288, 1360]
    (by rcases hx with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide)
    (by rcases hx with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide) hlt
    (by rcases hx with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide)) fun s' ⟨K, v⟩ => ?_
  have hv := maddIP_run S ⟨x, y, z⟩ ⟨1288, 1360, 1432⟩ (fun w => ev base s w)
    (by rcases hx with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide)
  have hva : ∀ w ∈ [x, y, z], w ∈ validAfter (maddJ S ⟨x, y, z⟩ ⟨1288, 1360, 1432⟩ ⟨x, y, z⟩)
      [x, y, z, 1288, 1360] := by
    rcases hx with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide
  obtain ⟨l0, e0⟩ := v x (hva x (by simp))
  obtain ⟨l1, e1⟩ := v y (hva y (by simp))
  obtain ⟨l2, e2⟩ := v z (hva z (by simp))
  refine ⟨K.kp, (show Unch base _ s.mem s'.mem from fun w hw => K.mem w hw).cover
      (by rcases hx with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide), ?_, ?_⟩
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact l0
    · exact l1
    · exact l2
  · rw [e0, e1, e2]
    rw [Prod.mk.injEq, Prod.mk.injEq] at hv
    obtain ⟨vx, vy, vz⟩ := hv
    simp only at vx vy vz
    rw [vx, vy, vz]
    exact InvJ.madd hL am3 hQ hd hJ (invJ_z_ne hL hJ hZ) hne

/-- `p = 2 p` in place, for `p` at `x` (`T` or `J`). -/
theorem dblA_ok (hL : Law W) {s : State} {base : Addr} (hw : WsReg s base) {x y z : Nat}
    (hx : x = 1504 ∧ y = 1576 ∧ z = 1648 ∨ x = 3880 ∧ y = 3952 ∧ z = 4024)
    (hlt : ∀ w ∈ [x, y, z], Tight (wordsVal s.mem base w 9))
    {Q : Point W} (hQ : Spec.Weierstrass.onCurve W Q = true)
    (hJ : InvJ W (ev base s x) (ev base s y) (ev base s z) Q) :
    WP isa (fprog F (dblJMul S ⟨x, y, z⟩ ⟨x, y, z⟩)) s fun s' =>
      Kp s s' ∧ Unch base [(x, 216), (1720, 432), (7616, 576)] s.mem s'.mem ∧
      (∀ w ∈ [x, y, z], Tight (wordsVal s'.mem base w 9)) ∧
      InvJ W (ev base s' x) (ev base s' y) (ev base s' z) (Spec.Weierstrass.add Q Q) := by
  refine WP.mono (fp9_ok hw _ [x, y, z]
    (by rcases hx with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide)
    (by rcases hx with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide) hlt
    (by rcases hx with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide)) fun s' ⟨K, v⟩ => ?_
  have hv := dblIP_run S ⟨x, y, z⟩ (fun w => ev base s w)
    (by rcases hx with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide)
  have hva : ∀ w ∈ [x, y, z], w ∈ validAfter (dblJMul S ⟨x, y, z⟩ ⟨x, y, z⟩) [x, y, z] := by
    rcases hx with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide
  obtain ⟨l0, e0⟩ := v x (hva x (by simp))
  obtain ⟨l1, e1⟩ := v y (hva y (by simp))
  obtain ⟨l2, e2⟩ := v z (hva z (by simp))
  refine ⟨K.kp, (show Unch base _ s.mem s'.mem from fun w hw => K.mem w hw).cover
      (by rcases hx with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide), ?_, ?_⟩
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact l0
    · exact l1
    · exact l2
  · rw [e0, e1, e2]
    exact InvJ.dbl' hL am3 hQ hJ hv

/-- `p` to projective coordinates in place, for `p` at `x` (`T` or `J`) of a
point other than `O`: a representative. -/
theorem fromJA_ok {s : State} {base : Addr} (hw : WsReg s base) {x y z : Nat}
    (hx : x = 1504 ∧ y = 1576 ∧ z = 1648 ∨ x = 3880 ∧ y = 3952 ∧ z = 4024)
    (hlt : ∀ w ∈ [x, y, z], Tight (wordsVal s.mem base w 9)) (hz : wv base s 280 = 0) {Q : Point W}
    (hJ : InvJ W (ev base s x) (ev base s y) (ev base s z) Q) (hQ : Q ≠ .infinity) :
    WP isa (fprog F (fromJ S ⟨x, y, z⟩ ⟨280, 280, 280⟩ ⟨x, y, z⟩)) s fun s' =>
      Kp s s' ∧ Unch base [(x, 216), (1720, 432), (7616, 576)] s.mem s'.mem ∧
      (∀ w ∈ [x, y, z], Tight (wordsVal s'.mem base w 9)) ∧
      Rep W (ev base s' x) (ev base s' y) (ev base s' z) Q := by
  refine WP.mono (fp9_ok hw _ [x, y, z, 280]
    (by rcases hx with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide)
    (by rcases hx with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide)
    (fun w hw => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl
      · exact hlt _ (by simp)
      · exact hlt _ (by simp)
      · exact hlt _ (by simp)
      · show Tight (wv base s 280); rw [hz]; exact tight_zero)
    (by rcases hx with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide)) fun s' ⟨K, v⟩ => ?_
  have hv := fromJIP_run S ⟨x, y, z⟩ ⟨280, 280, 280⟩ (fun w => ev base s w)
    (by rcases hx with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide)
  have hva : ∀ w ∈ [x, y, z], w ∈ validAfter (fromJ S ⟨x, y, z⟩ ⟨280, 280, 280⟩ ⟨x, y, z⟩) [x, y, z, 280] := by
    rcases hx with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide
  obtain ⟨l0, e0⟩ := v x (hva x (by simp))
  obtain ⟨l1, e1⟩ := v y (hva y (by simp))
  obtain ⟨l2, e2⟩ := v z (hva z (by simp))
  refine ⟨K.kp, (show Unch base _ s.mem s'.mem from fun w hw => K.mem w hw).cover
      (by rcases hx with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide), ?_, ?_⟩
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact l0
    · exact l1
    · exact l2
  · rw [Prod.mk.injEq, Prod.mk.injEq] at hv
    obtain ⟨vx, vy, vz⟩ := hv
    simp only at vx vy vz
    have h0 : ev base s 280 = 0 := by
      simp only [ev]; rw [show wordsVal s.mem base 280 9 = wv base s 280 from rfl, hz]; exact uf_zero
    rw [e0, e1, e2, vx, vy, vz, h0, Lean.Grind.AddCommMonoid.add_zero]
    exact invJ_rep_ne hJ hQ

/-- `R = J + T` by Algorithm 4, for `J` and `T` representing `Q₁` and `Q₂`. -/
theorem rcbA_ok (hL : Law W) {s : State} {base : Addr} (hw : WsReg s base) (hK : KH base s)
    (hlt : ∀ x ∈ [3880, 3952, 4024, 1504, 1576, 1648], Tight (wordsVal s.mem base x 9))
    {P Q : Point W} (hP : Spec.Weierstrass.onCurve W P = true) (hQ : Spec.Weierstrass.onCurve W Q = true)
    (hR : Rep W (ev base s 3880) (ev base s 3952) (ev base s 4024) P)
    (hD : Rep W (ev base s 1504) (ev base s 1576) (ev base s 1648) Q) :
    WP isa (fprog F (CombForm.m3.ops false S ⟨3880, 3952, 4024⟩ ⟨1504, 1576, 1648⟩ (c.pt RX RY RZ))) s
      fun s' => Kp s s' ∧ Unch base [(1072, 216), (1720, 432), (7616, 576)] s.mem s'.mem ∧
        PtOk base s' (c.pt RX RY RZ) (Spec.Weierstrass.add P Q) := by
  rw [ops_eq]
  obtain hI : LInv base (· ∈ accSl) (rcbR S ⟨3880, 3952, 4024⟩ ⟨1504, 1576, 1648⟩) (fun x => ev base s x) s := by
    refine ⟨hw, fun x hx => (by decide : ∀ x ∈ rcbR S ⟨3880, 3952, 4024⟩ ⟨1504, 1576, 1648⟩, x ∈ accSl) x hx,
      fun x hx => ?_, fun x _ => rfl⟩
    simp only [rcbR, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [hK.ta, hK.tb, hlt _ (by simp), hlt _ (by simp), hlt _ (by simp), hlt _ (by simp), hlt _ (by simp),
      hlt _ (by simp)]
  refine WP.mono (uofN_ok accLay (formN_ok .m3 false) ⟨by decide, by decide⟩ (by decide) hI (fun x hx => hx))
    fun s₁ ⟨k₁, I₁, t₁, _⟩ => ?_
  obtain hrep := formN_rep hL (f := .m3) (aff := false) am3 hP hQ
    (e := fun y => ev base s (rcbσ S ⟨3880, 3952, 4024⟩ ⟨1504, 1576, 1648⟩ (c.pt RX RY RZ) y))
    hK.va hK.vb (fun h => absurd h (by decide)) hR hD
  obtain ⟨ex, ey, ez⟩ : _ ∧ _ ∧ _ := by
    simp only [Prod.mk.injEq] at t₁; exact t₁
  obtain hm : ∀ x ∈ [(c.pt RX RY RZ).x, (c.pt RX RY RZ).y, (c.pt RX RY RZ).z],
      x ∈ [(c.pt RX RY RZ).x, (c.pt RX RY RZ).y, (c.pt RX RY RZ).z] ++
      rcbR S ⟨3880, 3952, 4024⟩ ⟨1504, 1576, 1648⟩ := fun x hx => List.mem_append_left _ hx
  refine ⟨k₁.kp, (show Unch base _ s.mem s₁.mem from fun w hw => k₁.mem w hw).cover (by decide), ?_⟩
  refine ⟨?_, I₁.tight _ (hm _ (by simp)), I₁.tight _ (hm _ (by simp)), I₁.tight _ (hm _ (by simp))⟩
  show Rep W (uf (wv base s₁ (c.pt RX RY RZ).x)) (uf (wv base s₁ (c.pt RX RY RZ).y))
    (uf (wv base s₁ (c.pt RX RY RZ).z)) _
  rw [I₁.val _ (hm _ (by simp)), I₁.val _ (hm _ (by simp)), I₁.val _ (hm _ (by simp)), ex, ey, ez]
  exact hrep

/-- `o = D`, for `o` at `x` (`T` or `J`). -/
theorem cpA_ok {s : State} {base : Addr} (hw : WsReg s base) {x y z : Nat}
    (hx : x = 1504 ∧ y = 1576 ∧ z = 1648 ∨ x = 3880 ∧ y = 3952 ∧ z = 4024) :
    WP isa (.block (Impl.Ecdsa.RISCV64.CombH.Cfg.cpPt c ⟨x, y, z⟩ ⟨1288, 1360, 1432⟩)) s fun s' =>
      Rest [.t0] s s' ∧ Unch base [(x, 216)] s.mem s'.mem ∧
      wordsVal s'.mem base x 9 = wordsVal s.mem base 1288 9 ∧
      wordsVal s'.mem base y 9 = wordsVal s.mem base 1360 9 ∧
      wordsVal s'.mem base z 9 = wordsVal s.mem base 1432 9 := by
  refine WP.mono (copyPt_ok hw (o := ⟨x, y, z⟩) (p := ⟨1288, 1360, 1432⟩)
    (by rcases hx with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide)
    (by rcases hx with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide)
    (by rcases hx with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide)
    (by rcases hx with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide)) fun s' ⟨x', y', z', r', U'⟩ =>
      ⟨r', U'.cover (by rcases hx with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide), x', y', z'⟩

/-! ## A step with one accumulator over the rounds -/

/-- What the steps write: `R` to `ACC`, the top tooth's mask, `J`, and the
functions' own working space. -/
abbrev stepWA : List (Nat × Nat) := [(1072, 1152), (3456, 8), (3880, 216), (7616, 576)]

/-- The loop's invariant at `s1 = j`: `J` stands for `[aJ4 j]P` once set
(below step 75), `T` for `[aT4 j]P` once set (below step 57). -/
structure HInvA (base T : Addr) (s₀ s : State) (j : Nat) : Prop where
  ws : WsReg s base
  ctr : s.gpr .s1 = BitVec.ofNat 64 j
  keep : Kc s₀ s
  unch : Unch base stepWA s₀.mem s.mem
  tab : TabOk s base T
  jlt : j < 76 → ∀ x ∈ [3880, 3952, 4024], Tight (wordsVal s.mem base x 9)
  jrep : j < 76 → InvJ W (ev base s 3880) (ev base s 3952) (ev base s 4024) (zmul (aJ4 (bOf s₀.mem base) 19 j) tP)
  tlt : j ≤ 57 → ∀ x ∈ [1504, 1576, 1648], Tight (wordsVal s.mem base x 9)
  trep : j ≤ 57 → InvJ W (ev base s 1504) (ev base s 1576) (ev base s 1648) (zmul (aT4 (bOf s₀.mem base) 19 j) tP)

/-- A step: from `HInvA … j` to `HInvA … (j - 1)`. -/
theorem stepA_ok (hL : Law W) (hS : HSafe4 W 19) {base T : Addr} {s₀ : State} (hP0 : HPre base T s₀) {j : Nat}
    (hj1 : 1 ≤ j) (hj : j ≤ 76) {s : State} (hI : HInvA base T s₀ s j) :
    WP isa stepA s fun s' => HInvA base T s₀ s' (j - 1) := by
  have hw := hI.ws
  have hn := hw.nowrap
  have hH := VG.Proof.P521.hcomb4Ok hL
  have hPt := hH.1.onP
  have hu := hI.unch
  obtain hK : KH base s := hP0.kh.of_unch hu (by decide)
  obtain hB : bOf s.mem base = bOf s₀.mem base := hu.wordsVal (by decide) (by decide)
  generalize hBv : bOf s₀.mem base = B at hB
  have hq : j - 1 < 76 := by omega_using [hj, hj1]
  have hq' : j - 1 < 4 * 19 := hq
  rw [stepA, tailS, show c.pt TX TY TZ = ⟨1504, 1576, 1648⟩ from rfl,
    show c.pt DX DY DZ = ⟨1288, 1360, 1432⟩ from rfl, show accJ = ⟨3880, 3952, 4024⟩ from rfl,
    show nc = 19 from rfl]
  -- `s1 -= 1` and the entry.
  refine WP.seq (wp_decCounter hj1 hI.ctr fun s₁ u₁ => WP.block_nil ?_)
  obtain hw₁ := hw.of_kc (Kc.of_rest (u₁.rest (ws := [.s1]) (by decide)))
  refine WP.seq (WP.mono (selectA_ok hw₁ (q := j - 1) hq u₁.gpr
    (by rw [u₁.other _ (by decide), hI.keep.gpr _ (by decide) (by decide), hP0.s4])
    (hI.tab.of_mem u₁.rd fun x _ => by rw [u₁.mem])) fun s₂ ⟨dx₂, dy₂, pt₂, U₂, r₂⟩ => ?_)
  rw [u₁.mem, hB] at dx₂ dy₂ pt₂
  rw [u₁.mem] at U₂
  obtain hw₂ := hw₁.of_rest r₂
  have hc19 : hCmb4 19 (j - 1) < 19 := hCmb4_lt hq'
  have hi4 : hRnd4 19 (j - 1) < 4 := hRnd4_lt 19 (j - 1)
  generalize hE : entOf (hRow4 19 (j - 1)) (hIdx B 7 4 (hCmb4 19 (j - 1)) (hRnd4 19 (j - 1))) = E at dx₂ dy₂
  obtain hK₂ : KH base s₂ := hK.of_unch (show Unch base [(1288, 144), (3456, 8)] s.mem s₂.mem from U₂) (by decide)
  -- The entry in limbs.
  refine WP.seq (WP.mono (entry_ok hw₂ hK₂ dx₂ dy₂ pt₂) fun s₃ ⟨K₃, U₃, tx, ty, tz, vx, vy, vz⟩ => ?_)
  obtain hw₃ := hw₂.of_kp K₃
  obtain hDof : ∀ v : Int, zmul v tP = (if hTop B 7 4 (hCmb4 19 (j - 1)) (hRnd4 19 (j - 1)) then ptN W E
      else negPt (ptN W E)) → Rep W (ev base s₃ 1288) (ev base s₃ 1360) (ev base s₃ 1432) (zmul v tP) :=
    fun v hv => by rw [vx, vy, vz]; exact entry_rep hL hv
  have hz1 : uf (wordsVal s₃.mem base 1432 9) = 1 := vz
  obtain hDlt : ∀ x ∈ [1288, 1360, 1432], Tight (wordsVal s₃.mem base x 9) := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [tx, ty, tz]
  obtain c₃ : s₃.gpr .s1 = BitVec.ofNat 64 (j - 1) := by
    rw [K₃.gpr _ (by decide), r₂.gpr _ (by decide), u₁.gpr]
  obtain U₃' : Unch base [(1288, 144), (3456, 8), (1288, 216), (2152, 72), (7616, 576)] s.mem s₃.mem := U₂.trans U₃
  obtain Kc₃ : Kc s₀ s₃ := ((hI.keep.trans (Kc.of_rest (u₁.rest (ws := [.s1]) (by decide)))).trans
    (Kc.of_rest r₂)).trans K₃.kc
  obtain hT₃ : TabOk s₃ base T := hI.tab.of_unch (by rw [K₃.rd, r₂.rd, u₁.rd]) (by decide) U₃'
  obtain eS : ∀ d ∈ [3880, 3952, 4024, 1504, 1576, 1648], wordsVal s₃.mem base d 9 = wordsVal s.mem base d 9 := by
    intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> exact U₃'.wordsVal (by simp) (by omega_using [])
  obtain U₃₀ : Unch base stepWA s₀.mem s₃.mem := (hu.trans U₃').cover (by decide)
  obtain jlt₃ : j < 76 → ∀ x ∈ [3880, 3952, 4024], Tight (wordsVal s₃.mem base x 9) := fun hl x hx => by
    rw [eS x (by simp at hx ⊢; omega_using [hx])]; exact hI.jlt hl x hx
  obtain jrep₃ : j < 76 → InvJ W (ev base s₃ 3880) (ev base s₃ 3952) (ev base s₃ 4024)
      (zmul (aJ4 B 19 j) tP) := fun hl => by
    simp only [ev]; rw [eS 3880 (by simp), eS 3952 (by simp), eS 4024 (by simp), ← hBv]; exact hI.jrep hl
  obtain tlt₃ : j ≤ 57 → ∀ x ∈ [1504, 1576, 1648], Tight (wordsVal s₃.mem base x 9) := fun hl x hx => by
    rw [eS x (by simp at hx ⊢; omega_using [hx])]; exact hI.tlt hl x hx
  obtain trep₃ : j ≤ 57 → InvJ W (ev base s₃ 1504) (ev base s₃ 1576) (ev base s₃ 1648)
      (zmul (aT4 B 19 j) tP) := fun hl => by
    simp only [ev]; rw [eS 1504 (by simp), eS 1576 (by simp), eS 1648 (by simp), ← hBv]; exact hI.trep hl
  clear eS
  obtain ejs : j = j - 1 + 1 := by omega_using [hj1]
  -- The comb again, and whether it is the top one.
  refine WP.seq (WP.block_append (WP.mono (posS_ok (q := j - 1) hq' c₃) fun s₄ ⟨_, c₄, _, r₄, m₄⟩ => ?_))
  replace c₄ : s₄.gpr .t5 = BitVec.ofNat 64 (hCmb4 19 (j - 1)) := c₄
  rw [liAt_lt (show 19 - 1 < 2048 by decide)]
  refine wp_li (by decide) fun s₅ u₅ => WP.block_nil ?_
  obtain r₅ : Rest [.t0, .t1, .t2, .t5] s₃ s₅ := r₄.trans (u₅.rest (by decide))
  obtain m₅ : s₅.mem = s₃.mem := by rw [u₅.mem, m₄]
  obtain c₅ : s₅.gpr .t5 = BitVec.ofNat 64 (hCmb4 19 (j - 1)) := by rw [u₅.other _ (by decide), c₄]
  obtain q₅ : s₅.gpr .s1 = BitVec.ofNat 64 (j - 1) := by
    rw [u₅.other _ (by decide), r₄.gpr _ (by decide), c₃]
  obtain hw₅ := hw₃.of_rest r₅
  obtain Kc₅ : Kc s₀ s₅ := Kc₃.trans (Kc.of_rest r₅)
  refine WP.ite (decide (hCmb4 19 (j - 1) = 19 - 1))
    (eval_eq_ofNat s₅ (by omega_using [hc19]) (by decide) c₅ u₅.gpr) (fun ht => ?_) (fun hf => ?_)
  · -- The top comb: its entry is scaled by `2^i`.
    obtain hct : hCmb4 19 (j - 1) = 19 - 1 := of_decide_eq_true ht
    obtain hqt : j - 1 = 19 * hRnd4 19 (j - 1) := (hCmb4_top_iff hq' (by decide)).mp hct
    obtain hD : Rep W (ev base s₃ 1288) (ev base s₃ 1360) (ev base s₃ 1432)
        (zmul (2 ^ hRnd4 19 (j - 1) * hDig B 7 4 (19 - 1) (hRnd4 19 (j - 1))) tP) := hDof _ (by
      rw [← hE, show hRow4 19 (j - 1) = 19 - 1 + hRnd4 19 (j - 1) by unfold hRow4; rw [hct, ite_t rfl], hct]
      exact hDig_topF hH.1 hH.2 (by decide) (by decide) hi4 B)
    -- `J` is unchanged.
    obtain jJ : j - 1 < 76 → (∀ x ∈ [3880, 3952, 4024], Tight (wordsVal s₃.mem base x 9)) ∧
        InvJ W (ev base s₃ 3880) (ev base s₃ 3952) (ev base s₃ 4024) (zmul (aJ4 B 19 (j - 1)) tP) := fun _ => by
      have hj76 : j < 76 := by
        have := hRnd4_lt 19 (j - 1)
        generalize hRnd4 19 (j - 1) = a at hqt this
        omega_using [hqt, this, hj1]
      refine ⟨jlt₃ hj76, ?_⟩
      have := jrep₃ hj76
      rw [ejs, aJ4_top hq' (by decide) hqt] at this
      exact this
    rw [liAt_lt (show 3 * 19 < 2048 by decide)]
    refine WP.seq (wp_li (by decide) fun s₆ u₆ => WP.block_nil ?_)
    obtain r₆ : Rest [.t0, .t1, .t2, .t5] s₃ s₆ := r₅.trans (u₆.rest (by decide))
    obtain m₆ : s₆.mem = s₃.mem := by rw [u₆.mem, m₅]
    obtain c₆ : s₆.gpr .s1 = BitVec.ofNat 64 (j - 1) := by rw [u₆.other _ (by decide), q₅]
    refine WP.ite (decide (j - 1 = 3 * 19))
      (eval_eq_ofNat s₆ (by omega_using [hq]) (by decide) c₆ u₆.gpr) (fun ht => ?_) (fun hf => ?_)
    · -- Round 3's: `T = D`.
      obtain hjn : j - 1 = 3 * 19 := of_decide_eq_true ht
      refine WP.mono (cpA_ok (hw₃.of_rest r₆) (x := 1504) (.inl ⟨rfl, rfl, rfl⟩)) fun s₇ ⟨r₇, U₇, vx, vy, vz⟩ => ?_
      rw [m₆] at vx vy vz U₇
      obtain eJ : ∀ d ∈ [3880, 3952, 4024], wordsVal s₇.mem base d 9 = wordsVal s₃.mem base d 9 := by
        intro d hd
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl <;> exact U₇.wordsVal (by simp) (by omega_using [])
      obtain ⟨jJl, jJr⟩ := jJ (by omega_using [hjn])
      refine ⟨hw₃.of_rest (r₆.trans (r₇.mono (by decide))), by rw [r₇.gpr _ (by decide), c₆], Kc₃.trans (Kc.of_rest (r₆.trans (r₇.mono (by decide)))),
        (U₃₀.trans U₇).cover (by decide), hT₃.of_unch (by rw [r₇.rd, r₆.rd]) (by decide) U₇,
        fun _ x hx => ?_, fun _ => ?_, fun _ x hx => ?_, fun _ => ?_⟩
      · rw [eJ x hx]; exact jJl x hx
      · simp only [ev] at jJr ⊢
        rw [eJ 3880 (by simp), eJ 3952 (by simp), eJ 4024 (by simp), hBv]
        exact jJr
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | rfl
        · rw [vx]; exact hDlt 1288 (by simp)
        · rw [vy]; exact hDlt 1360 (by simp)
        · rw [vz]; exact hDlt 1432 (by simp)
      · simp only [ev]
        rw [vx, vy, vz, hBv, hjn, aT4_first (by decide)]
        rw [hjn] at hD
        simp only [ev] at hD
        exact InvJ.of_rep01 hD (.inl hz1)
    · -- Rounds 0 to 2's: `T = T + D`.
      obtain hq57 : j - 1 ≠ 3 * 19 := of_decide_eq_false hf
      obtain hi3 : hRnd4 19 (j - 1) + 1 < 4 := by
        have := hRnd4_lt 19 (j - 1)
        generalize hRnd4 19 (j - 1) = a at hqt this
        omega_using [hqt, this, hq57]
      obtain hj57 : j ≤ 57 := by
        generalize hRnd4 19 (j - 1) = a at hqt hi3
        omega_using [hqt, hi3, hj1]
      obtain ⟨ne1, -, ne3⟩ := hamb_top4_ne hL hH.1 hS hi4 B
      obtain hTr := trep₃ hj57
      rw [ejs, aT4_pre] at hTr
      refine WP.mono (maddA_ok hL (hw₃.of_rest r₆) (x := 1504) (.inl ⟨rfl, rfl, rfl⟩)
        (fun y hy => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rw [m₆]
          rcases hy with rfl | rfl | rfl | rfl | rfl
          · exact tlt₃ hj57 1504 (by simp)
          · exact tlt₃ hj57 1576 (by simp)
          · exact tlt₃ hj57 1648 (by simp)
          · exact hDlt 1288 (by simp)
          · exact hDlt 1360 (by simp))
        (hL.onCurve_zmul hPt _) (hL.onCurve_zmul hPt _)
        (by simp only [ev] at hD ⊢; rw [m₆]; rw [hz1] at hD; exact hD)
        (by simp only [ev] at hTr ⊢; rw [m₆]; exact hTr) (ne3 hi3) ne1) fun s₇ ⟨K₇, U₇, lt₇, R₇⟩ => ?_
      rw [m₆] at U₇
      obtain eJ : ∀ d ∈ [3880, 3952, 4024], wordsVal s₇.mem base d 9 = wordsVal s₃.mem base d 9 := by
        intro d hd
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl <;> exact U₇.wordsVal (by simp) (by omega_using [])
      obtain ⟨jJl, jJr⟩ := jJ hq
      refine ⟨(hw₃.of_rest r₆).of_kp K₇, by rw [K₇.gpr _ (by decide), c₆],
        (Kc₃.trans (Kc.of_rest r₆)).trans K₇.kc,
        (U₃₀.trans U₇).cover (by decide), hT₃.of_unch (by rw [K₇.rd, r₆.rd]) (by decide) U₇,
        fun _ x hx => ?_, fun _ => ?_, fun _ => lt₇, fun _ => ?_⟩
      · rw [eJ x hx]; exact jJl x hx
      · simp only [ev] at jJr ⊢
        rw [eJ 3880 (by simp), eJ 3952 (by simp), eJ 4024 (by simp), hBv]
        exact jJr
      · rw [hBv, aT4_post hq' (by decide) hqt]
        rw [hL.add_zmul hPt] at R₇
        exact R₇
  -- Below the top comb: `D` is the comb's own entry.
  obtain hnt : hCmb4 19 (j - 1) ≠ 19 - 1 := of_decide_eq_false hf
  obtain hqn : j - 1 ≠ 19 * hRnd4 19 (j - 1) := fun h => hnt ((hCmb4_top_iff hq' (by decide)).mpr h)
  obtain hD : Rep W (ev base s₃ 1288) (ev base s₃ 1360) (ev base s₃ 1432)
      (zmul (hDig B 7 4 (hCmb4 19 (j - 1)) (hRnd4 19 (j - 1))) tP) := hDof _ (by
    rw [← hE, show hRow4 19 (j - 1) = hCmb4 19 (j - 1) by unfold hRow4; rw [ite_f hnt, Nat.add_zero]]
    exact hDig_ptF hH.1 (by decide) hc19 B _)
  -- `T` is unchanged.
  obtain tT : j - 1 ≤ 57 → (∀ x ∈ [1504, 1576, 1648], Tight (wordsVal s₃.mem base x 9)) ∧
      InvJ W (ev base s₃ 1504) (ev base s₃ 1576) (ev base s₃ 1648) (zmul (aT4 B 19 (j - 1)) tP) := fun hl => by
    have hj57 : j ≤ 57 := by
      by_contra hc
      have := hRnd4_eq (nc := 19) (q := j - 1) (k := 3) (by decide) (by omega_using [hc, hj1])
        (by omega_using [hq])
      rw [this] at hqn
      omega_using [hl, hc, hqn, hj1]
    refine ⟨tlt₃ hj57, ?_⟩
    have := trep₃ hj57
    rw [ejs, aT4_mid hq' hqn] at this
    exact this
  rw [liAt_lt (show 4 * 19 - 1 < 2048 by decide)]
  refine WP.seq (wp_li (by decide) fun s₆ u₆ => WP.block_nil ?_)
  obtain r₆ : Rest [.t0, .t1, .t2, .t5] s₃ s₆ := r₅.trans (u₆.rest (by decide))
  obtain m₆ : s₆.mem = s₃.mem := by rw [u₆.mem, m₅]
  obtain c₆ : s₆.gpr .s1 = BitVec.ofNat 64 (j - 1) := by rw [u₆.other _ (by decide), q₅]
  refine WP.ite (decide (j - 1 = 4 * 19 - 1))
    (eval_eq_ofNat s₆ (by omega_using [hq]) (by decide) c₆ u₆.gpr) (fun ht => ?_) (fun hf => ?_)
  · -- Round 3's first comb: `J = D`.
    obtain hjn : j - 1 = 4 * 19 - 1 := of_decide_eq_true ht
    refine WP.mono (cpA_ok (hw₃.of_rest r₆) (x := 3880) (.inr ⟨rfl, rfl, rfl⟩)) fun s₇ ⟨r₇, U₇, vx, vy, vz⟩ => ?_
    rw [m₆] at vx vy vz U₇
    refine ⟨hw₃.of_rest (r₆.trans (r₇.mono (by decide))), by rw [r₇.gpr _ (by decide), c₆], Kc₃.trans (Kc.of_rest (r₆.trans (r₇.mono (by decide)))),
      (U₃₀.trans U₇).cover (by decide), hT₃.of_unch (by rw [r₇.rd, r₆.rd]) (by decide) U₇,
      fun _ x hx => ?_, fun _ => ?_, fun hl => absurd hl (by omega_using [hjn]),
      fun hl => absurd hl (by omega_using [hjn])⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | rfl
      · rw [vx]; exact hDlt 1288 (by simp)
      · rw [vy]; exact hDlt 1360 (by simp)
      · rw [vz]; exact hDlt 1432 (by simp)
    · simp only [ev]
      rw [vx, vy, vz, hBv, hjn, aJ4_first (by decide)]
      rw [hjn] at hD
      simp only [ev] at hD
      exact InvJ.of_rep01 hD (.inl hz1)
  obtain hq75 : j - 1 ≠ 4 * 19 - 1 := of_decide_eq_false hf
  obtain hj76 : j < 76 := by omega_using [hq75, hj, hj1]
  -- The doubling before a round's first comb, then `J = J + D`.
  refine WP.seq (wp_li (by decide) fun s₇ u₇ => WP.block_nil ?_)
  obtain r₇ : Rest [.t0, .t1, .t2, .t5] s₃ s₇ := r₆.trans (u₇.rest (by decide))
  obtain m₇ : s₇.mem = s₃.mem := by rw [u₇.mem, m₆]
  obtain c₇ : s₇.gpr .s1 = BitVec.ofNat 64 (j - 1) := by rw [u₇.other _ (by decide), c₆]
  obtain t₇ : s₇.gpr .t5 = BitVec.ofNat 64 (hCmb4 19 (j - 1)) := by
    rw [u₇.other _ (by decide), u₆.other _ (by decide), c₅]
  obtain hw₇ := hw₃.of_rest r₇
  refine WP.seq (WP.mono (Q := fun (s₈ : State) => WsReg s₈ base ∧ s₈.gpr .s1 = BitVec.ofNat 64 (j - 1) ∧ Kc s₃ s₈ ∧
      Unch base [(3880, 216), (1720, 432), (7616, 576)] s₃.mem s₈.mem ∧ s₈.rd = s₃.rd ∧
      (∀ x ∈ [3880, 3952, 4024], Tight (wordsVal s₈.mem base x 9)) ∧
      InvJ W (ev base s₈ 3880) (ev base s₈ 3952) (ev base s₈ 4024)
        (zmul (2 * hAccJ B 7 4 19 (hRnd4 19 (j - 1) + 1) + hPre B 7 4 (hRnd4 19 (j - 1)) (hCmb4 19 (j - 1))) tP))
    (WP.ite (decide (hCmb4 19 (j - 1) = 0))
      (eval_eq_ofNat s₇ (by omega_using [hc19]) (by decide) t₇ u₇.gpr) (fun ht => ?_) (fun hf => ?_))
    (fun s₈ ⟨hw₈, c₈, K₈, U₈, rd₈, jlt₈, J₈⟩ => ?_))
  · -- `J = 2 J`.
    obtain hc0 : hCmb4 19 (j - 1) = 0 := of_decide_eq_true ht
    have hJr := jrep₃ hj76
    refine WP.mono (dblA_ok hL hw₇ (x := 3880) (.inr ⟨rfl, rfl, rfl⟩)
      (Q := zmul (aJ4 B 19 j) tP)
      (fun y hy => by rw [m₇]; exact jlt₃ hj76 y hy) (hL.onCurve_zmul hPt _)
      (by simp only [ev] at hJr ⊢; rw [m₇]; exact hJr)) fun s₈ ⟨K₈, U₈, lt₈, R₈⟩ => ?_
    rw [m₇] at U₈
    refine ⟨hw₇.of_kp K₈, by rw [K₈.gpr _ (by decide), c₇], (Kc.of_rest r₇).trans K₈.kc, U₈, by rw [K₈.rd, r₇.rd],
      lt₈, ?_⟩
    rw [hL.add_zmul hPt, ← Int.two_mul, ejs, aJ4_dbl hc0] at R₈
    exact R₈
  · -- No doubling.
    obtain hc0 : hCmb4 19 (j - 1) ≠ 0 := of_decide_eq_false hf
    refine WP.block_nil ⟨hw₇, c₇, Kc.of_rest r₇, by rw [m₇]; exact Unch.refl _ _ _, r₇.rd,
      fun x hx => by rw [m₇]; exact jlt₃ hj76 x hx, ?_⟩
    have := jrep₃ hj76
    rw [ejs, aJ4_pre hc0] at this
    simp only [ev] at this ⊢
    rw [m₇]; exact this
  -- `J = J + D`.
  obtain hc1 : hCmb4 19 (j - 1) + 1 < 19 := by omega_using [hc19, hnt]
  obtain hcp : 1 ≤ hCmb4 19 (j - 1) ∨ hRnd4 19 (j - 1) + 1 < 4 := by
    by_cases h0 : hCmb4 19 (j - 1) = 0
    · refine .inr ?_
      have hz := (hCmb4_zero_iff hq' (by decide)).mp h0
      have := hRnd4_lt 19 (j - 1)
      generalize hRnd4 19 (j - 1) = a at hz this
      omega_using [hz, this, hq75, hj1]
    · exact .inl (by omega_using [h0])
  obtain ⟨ne1, -, ne3⟩ := hamb_acc_ne hL hPt hH.1.dbl hS.ord hS.pos hS.cop hS.odd (by decide) (by decide)
    (by decide) hS.span hi4 hc1 B
  obtain eD : ∀ d ∈ [1288, 1360, 1432], wordsVal s₈.mem base d 9 = wordsVal s₃.mem base d 9 := by
    intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> exact U₈.wordsVal (by simp) (by omega_using [])
  refine WP.mono (maddA_ok hL hw₈ (x := 3880) (.inr ⟨rfl, rfl, rfl⟩)
    (fun y hy => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl | rfl
      · exact jlt₈ 3880 (by simp)
      · exact jlt₈ 3952 (by simp)
      · exact jlt₈ 4024 (by simp)
      · rw [eD 1288 (by simp)]; exact hDlt 1288 (by simp)
      · rw [eD 1360 (by simp)]; exact hDlt 1360 (by simp))
    (hL.onCurve_zmul hPt _) (hL.onCurve_zmul hPt _)
    (by simp only [ev] at hD ⊢; rw [eD 1288 (by simp), eD 1360 (by simp)]; rw [hz1] at hD; exact hD)
    J₈ (ne3 hcp) ne1) fun s₉ ⟨K₉, U₉, lt₉, R₉⟩ => ?_
  obtain eT : ∀ d ∈ [1504, 1576, 1648], wordsVal s₉.mem base d 9 = wordsVal s₃.mem base d 9 := by
    intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> exact (U₈.trans U₉).wordsVal (by simp) (by omega_using [])
  refine ⟨hw₈.of_kp K₉, by rw [K₉.gpr _ (by decide), c₈], (Kc₃.trans K₈).trans K₉.kc,
    ((U₃₀.trans U₈).trans U₉).cover (by decide), hT₃.of_unch (by rw [K₉.rd, rd₈]) (by decide) (U₈.trans U₉),
    fun _ => lt₉, fun _ => ?_, fun hl x hx => by rw [eT x hx]; exact (tT hl).1 x hx, fun hl => ?_⟩
  · rw [hL.add_zmul hPt, Int.add_assoc, ← VG.Proof.Weierstrass.hPre_succ, ← aJ4_post hq' hqn] at R₉
    rw [hBv]
    exact R₉
  · simp only [ev]
    rw [eT 1504 (by simp), eT 1576 (by simp), eT 1648 (by simp), hBv]
    have := (tT hl).2
    simp only [ev] at this
    exact this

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

/-- `c₀ + 2⁵⁷⁶ ≤ 2⁶⁴⁰`: `B` fits the ten words at `KC`. -/
theorem c0_fits : c0 + 2 ^ (64 * 9) ≤ 2 ^ (64 * 10) := by
  unfold c0 Impl.Ecdsa.RISCV64.CombH.hC0; decide

/-- What the body writes: `R` to `ACC`, `B`, the top tooth's mask, the
constants in limbs and `J`, and the functions' own working space. -/
abbrev bodyWA : List (Nat × Nat) := [(1072, 1152), (3376, 80), (3456, 8), (3592, 504), (7616, 576)]

/-- The body: `B = k + c₀` at `KC`, the constants to limbs, then the 76
steps and `R = J + T` leave `R` representing `[hHi B]P`, both rounds of the
comb. -/
theorem bodyA_ok (hL : Law W) (hS : HSafe4 W 19) {s : State} {base T : Addr} (hw : WsReg s base) (h2 : s.gpr .s4 = T)
    (hT : TabOk s base T) (hz : wv base s 280 = 0) (hone : wv base s (c.sl ONEP) = 2 ^ 576 % W.p)
    (ha : wv base s (c.sl AP) = 2 ^ 576 * W.a % W.p)
    (hb : wv base s (c.sl Impl.Ecdh.RISCV64.BP) = 2 ^ 576 * W.b % W.p) :
    WP isa bodyA s fun s' =>
      Kc s s' ∧ Unch base bodyWA s.mem s'.mem ∧
      PtOk base s' (c.pt RX RY RZ) (zmul (hHi (wv base s 2296 + c0) 7 4 19 0) tP) := by
  have hn := hw.nowrap
  have hH := (VG.Proof.P521.hcomb4Ok hL).1
  obtain hp0 : 0 < W.p := by decide
  obtain m522 : ∀ x, x % W.p < 2 ^ 522 := fun x => Nat.lt_trans (Nat.mod_lt _ hp0) (by decide)
  rw [bodyA, Impl.Ecdsa.RISCV64.CombH.Cfg.prep, show c.n + 1 = 10 from rfl, show c.sl DX = 1288 from rfl]
  -- `c₀` at `DX`, and `B = k + c₀` at `KC`.
  refine WP.seq (WP.seq (WP.block_append (WP.mono (VG.Proof.Weierstrass.RISCV64.setConst_ok 10 hw (o := 1288) (x := c0)
    (by decide) (by decide)) fun s₁ ⟨r₁, O₁, e₁⟩ => ?_)))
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
  -- The counter.
  refine WP.seq (wp_li (by decide) fun s₄ u₄ => WP.block_nil ?_)
  obtain hw₄ : WsReg s₄ base := hw₃.of_kc (Kc.of_rest (u₄.rest (ws := [.s1]) (by decide)))
  obtain m₄ : s₄.mem = s₃.mem := u₄.mem
  obtain U₄ : Unch base ([(1288, 80), (3376, 80)] ++ [(3592, 288), (7616, 576)]) s.mem s₄.mem := by
    rw [m₄]; exact U₂.trans U₃
  obtain hK₄ : KH base s₄ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show Tight (wordsVal s₄.mem base 3592 9); rw [m₄]; exact ta₃
    · show uf (wordsVal s₄.mem base 3592 9) = _; rw [m₄]; exact va₃
    · show Tight (wordsVal s₄.mem base 3664 9); rw [m₄]; exact tb₃
    · show uf (wordsVal s₄.mem base 3664 9) = _; rw [m₄]; exact vb₃
    · show wordsVal s₄.mem base 280 9 = 0
      rw [m₄]; exact (e₃ _ (by decide) (by decide)).trans ((e₂ _ (by decide) (by decide) (by decide)).trans hz)
    · show Tight (wordsVal s₄.mem base 3736 9); rw [m₄]; exact to₃
    · show uf (wordsVal s₄.mem base 3736 9) = _; rw [m₄]; exact vo₃
    · show Tight (wordsVal s₄.mem base 3808 9); rw [m₄]; exact tc₃
    · show uv (wordsVal s₄.mem base 3808 9) = _; rw [m₄]; exact vc₃
  obtain hB₄ : bOf s₄.mem base = wv base s 2296 + c0 := by
    rw [m₄, show bOf s₃.mem base = bOf s₂.mem base from U₃.wordsVal (by decide) (by decide)]; exact hB
  obtain hT₄ : TabOk s₄ base T := hT.of_unch (by rw [u₄.rd, K₃.rd, r₂.rd, r₁.rd]) (by decide) U₄
  obtain hP0 : HPre base T s₄ :=
    ⟨by rw [u₄.other _ (by decide), K₃.gpr _ (by decide), r₂.gpr _ (by decide), r₁.gpr _ (by decide), h2],
      hK₄⟩
  obtain hI : HInvA base T s₄ s₄ 76 :=
    ⟨hw₄, u₄.gpr, Kc.refl _, Unch.refl _ _ _, hT₄, fun hl => absurd hl (Nat.lt_irrefl _),
      fun hl => absurd hl (Nat.lt_irrefl _), fun hl => absurd hl (by decide), fun hl => absurd hl (by decide)⟩
  -- The steps.
  refine countLoop_ok (Inv := fun j s' => HInvA base T s₄ s' j) (n := 76) (fun j s' hi => hi.ctr)
    (fun j s' h1 h2 hi => stepA_ok hL hS hP0 h1 h2 hi) (fun s' hi => ?_) (by decide) (by decide) hI
  -- `R = J + T`.
  obtain hK' : KH base s' := hK₄.of_unch hi.unch (by decide)
  have hj := hi.jlt (by decide)
  have ht := hi.tlt (by decide)
  rw [Impl.Ecdsa.RISCV64.CombH.Cfg.endA, show c.pt TX TY TZ = ⟨1504, 1576, 1648⟩ from rfl,
    show c.pt ZERO ZERO ZERO = ⟨280, 280, 280⟩ from rfl, show accJ = ⟨3880, 3952, 4024⟩ from rfl]
  refine WP.seq (WP.mono (fromJA_ok hi.ws (x := 3880) (.inr ⟨rfl, rfl, rfl⟩) hj hK'.zero (hi.jrep (by decide))
    (aJ4_zero_ne hL hH hS _)) fun s₅ ⟨K₅, U₅, lt₅, R₅⟩ => ?_)
  obtain e₅ : ∀ d ∈ [1504, 1576, 1648], wordsVal s₅.mem base d 9 = wordsVal s'.mem base d 9 := by
    intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> exact U₅.wordsVal (by simp) (by omega_using [])
  obtain hK₅ : KH base s₅ := hK'.of_unch U₅ (by decide)
  refine WP.seq (WP.mono (fromJA_ok (hi.ws.of_kp K₅) (x := 1504) (.inl ⟨rfl, rfl, rfl⟩)
    (Q := zmul (aT4 (bOf s₄.mem base) 19 0) tP)
    (fun x hx => by rw [e₅ x hx]; exact ht x hx) hK₅.zero
    (by simp only [ev]; rw [e₅ 1504 (by simp), e₅ 1576 (by simp), e₅ 1648 (by simp)]; exact hi.trep (by decide))
    (aT4_zero_ne hL hH hS _)) fun s₆ ⟨K₆, U₆, lt₆, R₆⟩ => ?_)
  obtain e₆ : ∀ d ∈ [3880, 3952, 4024], wordsVal s₆.mem base d 9 = wordsVal s₅.mem base d 9 := by
    intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> exact U₆.wordsVal (by simp) (by omega_using [])
  refine WP.mono (rcbA_ok hL ((hi.ws.of_kp K₅).of_kp K₆) (hK₅.of_unch U₆ (by decide)) (fun x hx => ?_)
    (hL.onCurve_zmul hH.onP (aJ4 (bOf s₄.mem base) 19 0)) (hL.onCurve_zmul hH.onP _)
    (by simp only [ev]; rw [e₆ 3880 (by simp), e₆ 3952 (by simp), e₆ 4024 (by simp)]; exact R₅) R₆)
    fun s₇ ⟨K₇, U₇, R₇⟩ => ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [e₆ 3880 (by simp)]; exact lt₅ 3880 (by simp)
    · rw [e₆ 3952 (by simp)]; exact lt₅ 3952 (by simp)
    · rw [e₆ 4024 (by simp)]; exact lt₅ 4024 (by simp)
    · exact lt₆ 1504 (by simp)
    · exact lt₆ 1576 (by simp)
    · exact lt₆ 1648 (by simp)
  obtain r₀ : Rest [.t0, .t1, .t2, .t3, .t4] s s₂ := (r₁.mono (by decide)).trans r₂
  refine ⟨(((Kc.of_rest r₀).trans K₃.kc).trans ((Kc.of_rest (u₄.rest (ws := [.s1]) (by decide))).trans
    hi.keep)).trans ((K₅.trans K₆).trans K₇).kc,
    ((((U₄.trans hi.unch).trans U₅).trans U₆).trans U₇).cover (by decide), ?_⟩
  rw [hL.add_zmul hH.onP, aJ4_aT4 (by decide), hB₄] at R₇
  exact R₇

/-- `[hHi B]P = [k]G`, for `B = k + c₀`. -/
theorem hamb_rep (hL : Law W) {k : Nat} (hk : k < W.n) :
    zmul (hHi (k + c0) 7 4 19 0) tP = Spec.Weierstrass.mul k (Spec.Weierstrass.G W) := by
  obtain h := (VG.Proof.P521.hcomb4Ok hL).1
  rw [hHi_zero, show 19 * 7 * 4 = 14 * 38 from rfl]
  exact hamb_final hL h.onP h.dbl h.ord hk (le_two_pow (b := 521) (by decide) (by decide)) (by decide) (by decide)

end

end VG.Proof.Ecdsa.RISCV64.P521.Comb

end

end

/-!
# `vg_p521_mul_g` on RISC-V: the contract, and ECDH's `tail` with it

`vg_p521_mul_g(ws = a0)`, an internal function: `vg_p521_mul`'s contract
(`mulRVc`) for `Q = G`, with the table of Hamburg's comb (`VG_P521_HCOMB`,
its only readable region) and `b` in Montgomery's form at `BP`: `mulGRVc`,
which `mulG_rv` proves from `bodyA_ok` and `hamb_rep` around the table's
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
abbrev tabRegion (s : State) : Region := ⟨s.syms p521Sym, 202752⟩

/-- `vg_p521_mul_g(ws = a0)`: the table its only readable region, its words
there, at a multiple of 64, apart from the working space; `b` in Montgomery's
form at `BP`, for the additions for `a = -3`. -/
def mulGRVc : Contract isa where
  pre s := s.rd = [tabRegion s] ∧ s.wr = [⟨s.gpr .a0, 8192⟩] ∧ (s.gpr .a0).toNat + 8192 ≤ 2 ^ 64 ∧
    (s.gpr .a0).toNat % 8 = 0 ∧ MC.ConstsOk (s.gpr .a0) s.mem ∧
    wordsVal s.mem (s.gpr .a0) (p521.sl Impl.Ecdh.RISCV64.BP) 9 = W.b * 2 ^ 576 % W.p ∧
    (∀ i < 25344, s.mem.readW (s.syms p521Sym + BitVec.ofNat 64 (8 * i)) 64 = p521CombWords.getD i 0) ∧
    (s.syms p521Sym).toNat % 64 = 0 ∧ (s.syms p521Sym).toNat + 202752 ≤ 2 ^ 64 ∧
    Region.Disjoint (tabRegion s) ⟨s.gpr .a0, 8192⟩
  post s s' := MC.ResultInRange (MC.scalar (s.gpr .a0) s.mem) (Spec.Weierstrass.G W) (s.gpr .a0) s.mem s'.mem
  pub s₁ s₂ := s₁.sp = s₂.sp ∧ s₁.gpr .a0 = s₂.gpr .a0 ∧ s₁.syms p521Sym = s₂.syms p521Sym

theorem combWords_eq : p521CombWords = tabWords := by unfold p521CombWords; rfl

/-- The table, apart from the working space. -/
theorem tabOk_of_pre {s : State} {base : Addr} (hrd : (tabRegion s) ∈ s.rd)
    (hheld : ∀ i < 25344, s.mem.readW (s.syms p521Sym + BitVec.ofNat 64 (8 * i)) 64 = p521CombWords.getD i 0)
    (hal : (s.syms p521Sym).toNat % 64 = 0) (hfit : (s.syms p521Sym).toNat + 202752 ≤ 2 ^ 64)
    (hd : Region.Disjoint (tabRegion s) ⟨base, 8192⟩) : TabOk s base (s.syms p521Sym) where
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



/-- What the incomplete additions of the accumulators need of P-521. -/
theorem hsafe (hL : Law W) : VG.Proof.Ecdsa.RISCV64.CombH.HSafe4 W 19 :=
  ⟨VG.Proof.Ecdsa.RISCV64.P521.Window.am3, VG.Proof.P521.mul_n_of hL, by decide, VG.Proof.P521.n_cop, by decide, by decide, by decide, by decide⟩

/-- `vg_p521_mul_g` meets `mulGRVc`, given the group law. -/
theorem mulG_rv (hL : Law W) (s : State) (hs : mulGRVc.pre s) :
    ∃ t s', Exec isa mulGP521 s t s' ∧ abiPreserved s s' ∧ mulGRVc.post s s' := by
  obtain ⟨hrd, hwr, hfit, hal, ⟨-, hz, hone, ha, -⟩, hbp, hheld, htal, htfit, hdisj⟩ := hs
  generalize hb : s.gpr .a0 = base at hwr hfit hal hz hone ha hbp hdisj
  obtain hT₀ : TabOk s base (s.syms p521Sym) :=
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
  rw [← List.append_nil (ldAt .s5 .s5 3304)]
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
  obtain g₆ : ∀ r, r ≠ .s5 → r ≠ .s4 → s₆.gpr r = s₀.gpr r := fun r h0 h2 => by
    rw [u₆.other r h2, u₅.other r h0, g₄]
  obtain hw₆ : WsReg s₆ base := ⟨by rw [u₆.other _ (by decide), u₅.gpr, g₄, b₀],
    by rw [u₆.wr, u₅.wr, u₄.wr, u₃.wr, u₂.wr, u₁.wr, u₀.wr]; exact hwr', hfit, hal⟩
  obtain m₄ : s₄.mem = (((s.mem.writeW (off base 3304) (s.gpr .s5)).writeW (off base 3312) (s.gpr .s1)).writeW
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
  obtain hT₆ : TabOk s₆ base (s.syms p521Sym) :=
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
  refine WP.seq (WP.mono (bodyA_ok hL (hsafe hL) hw₆ (by rw [u₆.gpr, u₅.other _ (by decide), g₄, u₀.gpr]) hT₆ hz' hone' ha' hbp')
    fun q₇ ⟨K₇, U₇, pR₇⟩ => ?_)
  obtain hw₇ := hw₆.of_kc K₇
  obtain z₇ : wordsVal q₇.mem base (WindowU.c.sl ZERO) 9 = 0 := by
    rw [U₇.wordsVal (by decide) (by decide)]; exact hz'
  -- Back to Montgomery's form.
  refine WP.seq (WP.mono (convOut_ok hw₇ z₇ pR₇.x pR₇.y pR₇.z) fun q₈ ⟨K₈, U₈, cv₈⟩ => ?_)
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at cv₈
  obtain ⟨ox₈, oy₈, oz₈⟩ := cv₈
  have R₇ := pR₇.rep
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
  obtain w04 : word q₈.mem base 3304 = s.gpr .s5 := by
    rw [far 3304 (by simp), m₄, (writeW_outside (d := 3328) _ base _ (by omega_using [])).word (by omega_using []) (by omega_using []),
      (writeW_outside (d := 3320) _ base _ (by omega_using [])).word (by omega_using []) (by omega_using []),
      (writeW_outside (d := 3312) _ base _ (by omega_using [])).word (by omega_using []) (by omega_using []), word_writeW_self]
  refine ldAt_ws hw₈ (d := 3320) (by decide) (by decide) fun s₉ u₉ => ?_
  refine ldAt_ws (hw₈.of_kp (Kp.of_upd u₉)) (d := 3328) (by decide) (by decide) fun s₁₀ u₁₀ => ?_
  obtain hw₁₀ : WsReg s₁₀ base := ⟨by rw [u₁₀.other .s5 (by decide), u₉.other .s5 (by decide)]; exact hw₈.s0,
    by rw [u₁₀.wr, u₉.wr]; exact hw₈.wr, hfit, hal⟩
  refine ldAt_ws hw₁₀ (d := 3312) (by decide) (by decide) fun s₁₁ u₁₁ => ?_
  obtain hw₁₁ : WsReg s₁₁ base := ⟨by rw [u₁₁.other .s5 (by decide)]; exact hw₁₀.s0,
    by rw [u₁₁.wr]; exact hw₁₀.wr, hfit, hal⟩
  refine ldAt_ws hw₁₁ (d := 3304) (by decide) (by decide) fun s₁₂ u₁₂ => WP.block_nil ⟨⟨fun r hr => ?_, ?_, ?_⟩, ?_⟩
  · have m₁₁ : s₁₁.mem = q₈.mem := by rw [u₁₁.mem, u₁₀.mem, u₉.mem]
    by_cases h0 : r = .s5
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
    refine ⟨fun _ hkn => ?_, keepsG_of_unch (O₄.trans UU)⟩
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
      rw [show P521Unsat.wv base s₆ 2296 = sv base s₆ K from rfl, hamb_rep hL (by rw [← e]; exact hkn)] at R₇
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
  held : ∀ i < 25344, s.mem.readW (s.syms p521Sym + BitVec.ofNat 64 (8 * i)) 64 = p521CombWords.getD i 0
  al : (s.syms p521Sym).toNat % 64 = 0
  fit : (s.syms p521Sym).toNat + 202752 ≤ 2 ^ 64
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

theorem combWords_length : p521CombWords.length = 25344 := by
  rw [combWords_eq]
  exact tcombWords_length hcomb_len hcomb_lenH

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
theorem tailG_ok (hL : Law W) (hD : VG.Proof.Ecdh.RISCV64.DivInv.DivOk W.p) {s : State} {base : Addr}
    (hw : WsReg s base)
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
  refine tailWith_ok hL hD hw h3 hc fun s₁ hw₁ h3₁ K₁ U₁ sy₁ => ?_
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
  -- `s5` from `s3`.
  refine wp_mv fun s₄ u₄ => WP.block_nil ⟨⟨fun r hr => ?_, by rw [u₄.rd, r₃, K₂.rd], by rw [u₄.wr, w₃, K₂.wr],
    by rw [u₄.sp, p₃, K₂.sp]⟩, ?_⟩
  · by_cases h : r = .s5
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
public of `s5`–`s11`: the functions write none of them. -/
taint_summary uMulSymSum : (taintSym [p521Sym]) (Taint.ofRegs [.a0, .a1, .a2, .a3])
  (.call (Impl.Weierstrass.RISCV64.P521Unsat.S.fn "mul") Impl.Weierstrass.RISCV64.P521Unsat.mulFnA)
  keeping (Taint.ofRegs [.s5, .s1, .s2, .s3, .s4, .s0, .s6, .s7, .s8, .s9, .s10, .s11])
taint_summary uAddSymSum : (taintSym [p521Sym]) (Taint.ofRegs [.a0, .a1, .a2, .a3])
  (.call (Impl.Weierstrass.RISCV64.P521Unsat.S.fn "add") Impl.Weierstrass.RISCV64.P521Unsat.addFn)
  keeping (Taint.ofRegs [.s5, .s1, .s2, .s3, .s4, .s0, .s6, .s7, .s8, .s9, .s10, .s11])
taint_summary uSubSymSum : (taintSym [p521Sym]) (Taint.ofRegs [.a0, .a1, .a2, .a3])
  (.call (Impl.Weierstrass.RISCV64.P521Unsat.S.fn "sub") Impl.Weierstrass.RISCV64.P521Unsat.subFn)
  keeping (Taint.ofRegs [.s5, .s1, .s2, .s3, .s4, .s0, .s6, .s7, .s8, .s9, .s10, .s11])
taint_summary uPackSymSum : (taintSym [p521Sym]) (Taint.ofRegs [.a0, .a1, .a2, .a3])
  (.call (Impl.Weierstrass.RISCV64.P521Unsat.S.fn "pack") Impl.Weierstrass.RISCV64.P521Unsat.packFn)
  keeping (Taint.ofRegs [.s5, .s1, .s2, .s3, .s4, .s0, .s6, .s7, .s8, .s9, .s10, .s11])
taint_summary uUnpackSymSum : (taintSym [p521Sym]) (Taint.ofRegs [.a0, .a1, .a2, .a3])
  (.call (Impl.Weierstrass.RISCV64.P521Unsat.S.fn "unpack") Impl.Weierstrass.RISCV64.P521Unsat.unpackFn)
  keeping (Taint.ofRegs [.s5, .s1, .s2, .s3, .s4, .s0, .s6, .s7, .s8, .s9, .s10, .s11])

/-! The same for the multiplication modulo `p` in Montgomery's form, which the comb's callers
call (the inversion and the affine coordinates). -/
taint_summary pMulSymSum : (taintSym [p521Sym]) (Taint.ofRegs [.a0, .a1, .a2, .a3])
  (.call (Impl.Weierstrass.Mont.p521p.fn "mul") Impl.Weierstrass.RISCV64.P521Field.mulFnA)
  keeping (Taint.ofRegs [.s5, .s1, .s2, .s3, .s4, .s0, .s6, .s7, .s8, .s9, .s10, .s11])

/-! The constant-time analysis of the call of `vg_p521_mul_g` from its argument, with the comb's
table public, done once for every check of code that calls it, which keeps what is public of `s2`,
`s3` and `s0`–`s11`: the function writes none of them (`s5`, `s1` and `s4` it restores from
memory). -/
taint_summary mulGSum : (taintSym [p521Sym]) (Taint.ofRegs [.a0])
  (.call mulGP521Name mulGP521)
  keeping (Taint.ofRegs [.s2, .s3, .s0, .s6, .s7, .s8, .s9, .s10, .s11])
  using uMulSymSum uAddSymSum uSubSymSum uPackSymSum uUnpackSymSum

end VG.Proof.Ecdsa.RISCV64.P521.Comb
