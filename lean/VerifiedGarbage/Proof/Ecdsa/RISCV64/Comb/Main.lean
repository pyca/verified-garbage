module

public import VerifiedGarbage.Impl.Ecdsa.RISCV64.Comb
public import VerifiedGarbage.Proof.Framework.RISCV64.Steps
public import VerifiedGarbage.Proof.Framework.RISCV64.Keep
public import VerifiedGarbage.Proof.Framework.Semantics
public import VerifiedGarbage.Proof.Weierstrass.RISCV64.Copy
public import VerifiedGarbage.Proof.Framework.Mem
public import VerifiedGarbage.Proof.Weierstrass.Unch
public import VerifiedGarbage.Proof.Weierstrass.CombW
public import VerifiedGarbage.Proof.Weierstrass.CombDigitW
public import VerifiedGarbage.Proof.Weierstrass.Law3
public import VerifiedGarbage.Proof.Ecdsa.RISCV64.P256.MulFn
public import VerifiedGarbage.Proof.Weierstrass.Env
import VerifiedGarbage.Proof.Framework.RISCV64.Exec
import VerifiedGarbage.Proof.Weierstrass.RISCV64.Ladder
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Weierstrass.Words
import VerifiedGarbage.Proof.Framework.Omega

/-!
# The combs on RISC-V: the selection of an entry

What the signed combs of `Impl/Ecdsa/RISCV64/Comb.lean` (Hamburg's,
`Proof/Ecdsa/RISCV64/CombH/Main.lean`) and of `Impl/Ecdsa/RISCV64/CombU.lean`
(P-521's) share:

* The scan of a table's entries: a selection `pick a b m` by a mask `maskOf c`
  (all ones or zero) leaves `b` in `a` if `c`, else `a` (`wp_pick`). A tree of
  them by the masks of the bits of a number `t` (`tree_ok`) leaves the
  quadword of the entry whose number is `t`'s low bits, without a secret
  address; `scanWord_ok` puts the two halves of a table's 64 entries together,
  by bit 5.

* The window and the masks: bit `i` of the funnel shift of the two words
  holding a window is bit `r + i` of the first, or `r + i - 64` of the second
  (`funnel_bit`, `window_bits`), and the masks of the bits of the entry's
  number are those of `t2`'s (`masks_ok`).
-/

@[expose] public section

namespace VG.Proof.Ecdsa.RISCV64.Comb

/-! ## The scan of a table's entries -/

section

open VG VG.RISCV64 VG.RISCV64.Steps VG.Impl.Ecdsa.RISCV64.Comb VG.Proof.Mont
open VG.Proof.Weierstrass.RISCV64 (maskOf WsReg sd_ws)
open VG.Impl.Ecdsa.RISCV64 (DX)

section
variable {is : List Instr} {s : State} {Q : State → Prop}

theorem upd_keep {s s' : State} {d : Reg} {v : BitVec 64} (u : Upd s s' d v) : Keep [d] s s' :=
  ⟨fun r hr => u.other r (by simpa using hr), u.rd, u.wr⟩

theorem wp_and {d n m : Reg}
    (k : ∀ s', Upd s s' d (s.gpr n &&& s.gpr m) → WP isa (.block is) s' Q) :
    WP isa (.block (.logic .and d n m :: is)) s Q :=
  WP.cons exec_logic (k _ (Upd.write _ _ _))

theorem wp_sra {d n : Reg} {sh : Nat} (h : sh < 64)
    (k : ∀ s', Upd s s' d ((s.gpr n).sshiftRight sh) → WP isa (.block is) s' Q) :
    WP isa (.block (.shift .sra .d d n sh :: is)) s Q :=
  WP.cons (exec_shift_d h) (k _ (Upd.write _ _ _))

end

/-- A selection by a mask. -/
theorem pick_mask (a b : BitVec 64) (c : Bool) : a ^^^ ((b ^^^ a) &&& maskOf c) = if c then b else a := by
  cases c
  · show a ^^^ ((b ^^^ a) &&& 0#64) = a
    rw [BitVec.and_zero, BitVec.xor_zero]
  · simp only [maskOf, ↓reduceIte, BitVec.and_allOnes]
    rw [BitVec.xor_comm b a, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

/-- `pick a b m`: `a` := `b` if the mask `m` is all ones, else `a`. -/
theorem wp_pick {is : List Instr} {s : State} {Q : State → Prop} {a b m : Reg} (hab : a ≠ b)
    (hbm : b ≠ m) {c : Bool} (hm : s.gpr m = maskOf c)
    (k : ∀ s', s'.gpr a = (if c then s.gpr b else s.gpr a) → Keep [b, a] s s' →
      s'.mem = s.mem → WP isa (.block is) s' Q) :
    WP isa (.block (pick a b m ++ is)) s Q := by
  unfold pick
  simp only [List.cons_append, List.nil_append]
  refine wp_xor fun s₁ u₁ => wp_and fun s₂ u₂ => wp_xor fun s₃ u₃ => k s₃ ?_ ?_ ?_
  · rw [u₃.gpr, u₂.gpr, u₂.other _ hab, u₁.other _ hab, u₁.gpr, u₁.other _ hbm.symm, hm, pick_mask]
  · exact ((upd_keep u₁ |>.trans (upd_keep u₂)).trans (upd_keep u₃)).mono (by simp)
  · rw [u₃.mem, u₂.mem, u₁.mem]

/-- `n % 2 ^ (L + 1)` from `n % 2 ^ L` and bit `L`. -/
theorem mod_two_pow_succ' (n L : Nat) :
    n % 2 ^ (L + 1) = (if n.testBit L then 2 ^ L else 0) + n % 2 ^ L := by
  rw [Nat.pow_succ, Nat.mod_mul, Nat.testBit_eq_decide_div_mod_eq, Nat.add_comm]
  congr 1
  rcases Nat.mod_two_eq_zero_or_one (n / 2 ^ L) with h | h <;> simp [h]

/-- The selection among the `2 ^ L` quadwords at `base + o + stride e` by
the masks of the bits below `L` of `t`: the first register holds the
quadword at `e = t % 2 ^ L`. -/
theorem tree_ok (base : Reg) (stride : Nat) (t : Nat) (L : Nat) :
    ∀ (o : Nat) (a : Reg) (rs : List Reg) (s : State),
    L ≤ rs.length → (a :: rs).Nodup → (∀ r ∈ a :: rs, r ≠ base ∧ ∀ c < L, r ≠ maskReg c) →
    (∀ c < L, s.gpr (maskReg c) = maskOf (t.testBit c)) →
    o + stride * (2 ^ L - 1) < 2048 →
    (∀ e < 2 ^ L, (s.gpr base + BitVec.ofNat 64 (o + stride * e)).toNat % 8 = 0 ∧
      InRegions (s.rd ++ s.wr) (s.gpr base + BitVec.ofNat 64 (o + stride * e)) 8) →
    WP isa (.block (tree base stride L o (a :: rs))) s fun s' =>
      s'.gpr a = s.mem.readW (s.gpr base + BitVec.ofNat 64 (o + stride * (t % 2 ^ L))) 64 ∧
      Keep (a :: rs) s s' ∧ s'.mem = s.mem := by
  induction L with
  | zero =>
    intro o a rs s _ _ hne _ ho hal
    obtain h0 := hal 0 (by decide)
    simp only [Nat.mul_zero, Nat.add_zero] at h0
    unfold tree
    refine wp_ld (by omega_using [ho]) rfl h0.1 h0.2 fun s' u => WP.block_nil ⟨?_, (upd_keep u).mono (by simp), u.mem⟩
    rw [u.gpr, Nat.pow_zero, Nat.mod_one, Nat.mul_zero, Nat.add_zero]
  | succ L ih =>
    intro o a rs s hlen hnd hne hm ho hal
    obtain ⟨b, rs, rfl⟩ : ∃ b rs', rs = b :: rs' := by
      cases rs with
      | nil => simp at hlen
      | cons b rs' => exact ⟨b, rs', rfl⟩
    simp only [List.length_cons] at hlen
    obtain hab : a ≠ b := fun e => by subst e; simp at hnd
    obtain hb := hne b (by simp)
    obtain hp : stride * 2 ^ L ≤ stride * (2 ^ (L + 1) - 1) := by
      apply Nat.mul_le_mul_left; rw [Nat.pow_succ]; have := Nat.two_pow_pos L; omega_using []
    obtain hp' : stride * (2 ^ L - 1) ≤ stride * 2 ^ L := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    unfold tree
    rw [WP.block_append_iff, WP.block_append_iff]
    -- The low half, into `a`.
    refine WP.mono (ih o a (b :: rs) s (by simp; omega_using [hlen]) hnd
      (fun r hr => ⟨(hne r hr).1, fun c hc => (hne r hr).2 c (by omega_using [hc])⟩)
      (fun c hc => hm c (by omega_using [hc])) (by omega_using [ho, hp, hp'])
      (fun e he => hal e (by rw [Nat.pow_succ]; omega_using [he]))) fun s₁ ⟨ta, tk, tm⟩ => ?_
    obtain tep : s₁.gpr base = s.gpr base := tk.gpr (by simpa using fun h => (hne base h).1 rfl)
    have tmk (c : Nat) (hc : c < L + 1) : s₁.gpr (maskReg c) = s.gpr (maskReg c) :=
      tk.gpr fun h => (hne _ h).2 c hc rfl
    -- The high half, into `b`.
    obtain hp2 : stride * 2 ^ L + stride * (2 ^ L - 1) = stride * (2 ^ (L + 1) - 1) := by
      rw [← Nat.mul_add, Nat.pow_succ]; congr 1; have := Nat.two_pow_pos L; omega_using []
    refine WP.mono (ih (o + stride * 2 ^ L) b rs s₁ (by omega_using [hlen]) (List.nodup_cons.mp hnd).2
      (fun r hr => ⟨(hne r (by simp [hr])).1, fun c hc => (hne r (by simp [hr])).2 c (by omega_using [hc])⟩)
      (fun c hc => by rw [tmk c (by omega_using [hc])]; exact hm c (by omega_using [hc])) (by omega_using [ho, hp2])
      (fun e he => by
        rw [tep, tk.2.1, tk.2.2, show o + stride * 2 ^ L + stride * e = o + stride * (2 ^ L + e) by
          rw [Nat.mul_add, Nat.add_assoc]]
        exact hal _ (by rw [Nat.pow_succ]; omega_using [he]))) fun s₂ ⟨ub, uk, um⟩ => ?_
    obtain ua : s₂.gpr a = s₁.gpr a := uk.gpr (List.nodup_cons.mp hnd).1
    obtain umk : s₂.gpr (maskReg L) = maskOf (t.testBit L) := by
      rw [uk.gpr fun h => (hne _ (by simp [h])).2 L (by omega_using []) rfl, tmk L (by omega_using []), hm L (by omega_using [])]
    obtain hbm : b ≠ maskReg L := hb.2 L (by omega_using [])
    -- The selection by bit `L`.
    refine wp_pick hab hbm umk fun s₃ va vk vm => WP.block_nil ⟨?_, ?_, by rw [vm, um, tm]⟩
    · rw [va, ub, ua, ta, tep, tm, mod_two_pow_succ']
      split
      · rw [Nat.mul_add, Nat.add_assoc]
      · rw [Nat.zero_add]
    · exact ((tk.trans uk).trans vk).mono (fun r hr => by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
      rcases hr with ((h | h | h) | h | h) | h | h <;> simp only [h, true_or, or_true])


/-- The address of quadword `q` of entry `e` of the row at `T`. -/
abbrev entAddr (T : Addr) (q e : Nat) : Addr := T + BitVec.ofNat 64 (8 * q + 64 * e)

/-- What the scan needs of the row at `a0` (`a7 = a0 + 2048`): each
quadword `q` of its 64 entries aligned and readable. -/
structure RowOk (s : State) (q : Nat) : Prop where
  a7 : s.gpr .a7 = s.gpr .a0 + BitVec.ofNat 64 2048
  ent : ∀ e < 64, (entAddr (s.gpr .a0) q e).toNat % 8 = 0 ∧ InRegions (s.rd ++ s.wr) (entAddr (s.gpr .a0) q e) 8

/-- Quadword `q` of entry `t % 64` of the row at `a0`, by the masks of
`t`'s bits, to `D`'s word `q`. -/
theorem scanWord_ok {s : State} {base : Addr} (hw : WsReg s base) {q t : Nat} (hq : q < 8)
    (hm : ∀ c < 6, s.gpr (maskReg c) = maskOf (t.testBit c)) (hr : RowOk s q) :
    WP isa (.block (Impl.Ecdsa.RISCV64.Comb.Cfg.scanWord Impl.Ecdsa.RISCV64.p256 q)) s fun s' =>
      s'.mem = s.mem.writeW (off base (Impl.Ecdsa.RISCV64.p256.sl DX + 8 * q))
        (s.mem.readW (entAddr (s.gpr .a0) q (t % 64)) 64) ∧
      Keep treeRegs s s' := by
  have heb : Impl.Ecdsa.RISCV64.Comb.Cfg.eb Impl.Ecdsa.RISCV64.p256 = 64 := rfl
  unfold Impl.Ecdsa.RISCV64.Comb.Cfg.scanWord
  simp only [show Impl.Ecdsa.RISCV64.p256.n = 4 from rfl, ↓reduceIte]
  rw [heb, List.append_assoc, List.append_assoc]
  obtain hne : ∀ (b : Reg), b = .a0 ∨ b = .a7 → ∀ r ∈ treeRegs, r ≠ b ∧ ∀ c < 5, r ≠ maskReg c := by
    intro b hb r hr
    simp only [treeRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
    refine ⟨?_, fun c hc => ?_⟩
    · rcases hb with rfl | rfl <;> rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · have : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 := by omega_using [hc]
      rcases this with rfl | rfl | rfl | rfl | rfl <;>
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  -- The low half.
  refine WP.block_append (WP.mono (tree_ok .a0 64 t 5 (8 * q) .t0 [.t1, .t2, .t3, .t4, .t5, .t6] s (by decide)
    (by decide) (hne .a0 (.inl rfl)) (fun c hc => hm c (by omega_using [hc])) (by omega_using [hq])
    (fun e he => by
      have := hr.ent e (by omega_using [he])
      exact this)) fun s₁ ⟨v₁, k₁, m₁⟩ => ?_)
  obtain e0 : s₁.gpr .a0 = s.gpr .a0 := k₁.gpr (by decide)
  obtain e7 : s₁.gpr .a7 = s.gpr .a0 + BitVec.ofNat 64 2048 := by rw [k₁.gpr (by decide), hr.a7]
  obtain hhi : ∀ e, s₁.gpr .a7 + BitVec.ofNat 64 (8 * q + 64 * e) = entAddr (s.gpr .a0) q (32 + e) := by
    intro e
    rw [e7, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
    congr 2
    omega_using []
  obtain hmk : ∀ c < 5, s₁.gpr (maskReg c) = s.gpr (maskReg c) := fun c hc => k₁.gpr (by
    have : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 := by omega_using [hc]
    rcases this with rfl | rfl | rfl | rfl | rfl <;> decide)
  -- The high half.
  refine WP.block_append (WP.mono (tree_ok .a7 64 t 5 (8 * q) .t1 [.t2, .t3, .t4, .t5, .t6] s₁ (by decide)
    (by decide) (fun r hr => hne .a7 (.inr rfl) r (by simp only [treeRegs]; exact List.mem_cons_of_mem _ hr))
    (fun c hc => by rw [hmk c hc]; exact hm c (by omega_using [hc])) (by omega_using [hq])
    (fun e he => by
      rw [hhi, k₁.2.1, k₁.2.2]
      exact hr.ent (32 + e) (by omega_using [he]))) fun s₂ ⟨v₂, k₂, m₂⟩ => ?_)
  obtain a6 : s₂.gpr .a6 = maskOf (t.testBit 5) := by
    rw [k₂.gpr (by decide), k₁.gpr (by decide)]; exact hm 5 (by decide)
  obtain t0₂ : s₂.gpr .t0 = s₁.gpr .t0 := k₂.gpr (by decide)
  refine WP.block_append (wp_pick (by decide) (by decide) a6 fun s₃ v₃ k₃ m₃ => WP.block_nil ?_)
  obtain hw₃ : WsReg s₃ base := ⟨by rw [k₃.gpr (by decide), k₂.gpr (by decide), k₁.gpr (by decide), hw.s0],
    by rw [k₃.2.2, k₂.2.2, k₁.2.2]; exact hw.wr, hw.nowrap, hw.al⟩
  have hDX : Impl.Ecdsa.RISCV64.p256.sl DX = 608 := rfl
  refine sd_ws hw₃ (by omega_using [hq, hDX]) (by omega_using [hDX]) fun s₄ u₄ => WP.block_nil ⟨?_, ?_⟩
  · rw [u₄.mem, m₃, m₂, m₁, v₃, v₂, t0₂, v₁, m₁, mod_two_pow_succ' t 5]
    split
    · rw [hhi]
    · rw [Nat.zero_add]
  · exact ⟨fun r hr => by
      rw [u₄.gpr, k₃.gpr (fun h => hr (by simp only [List.mem_cons] at h ⊢; simp only [treeRegs]; rcases h with
        rfl | rfl | h <;> simp_all)), k₂.gpr (fun h => hr (by simp only [treeRegs]; exact List.mem_cons_of_mem _ h)),
        k₁.gpr (by simpa only [treeRegs] using hr)],
      by rw [u₄.rd, k₃.2.1, k₂.2.1, k₁.2.1], by rw [u₄.wr, k₃.2.2, k₂.2.2, k₁.2.2]⟩

end

/-! ## The window, the digit and the masks -/

section

open VG VG.RISCV64 VG.RISCV64.Steps VG.Impl.Ecdsa.RISCV64.Comb VG.Proof.Mont VG.Impl.Ecdsa.RISCV64
open VG.Proof.Weierstrass.RISCV64 (maskOf WsReg sd_ws ld_ws testBit_wordsVal wp_srlReg)
open VG.Proof.X25519.RISCV64 (Rest)
open VG.Proof.Weierstrass (combWin magH)

section
variable {is : List Instr} {s : State} {Q : State → Prop}

theorem wp_sllReg {d n m : Reg}
    (k : ∀ s', Upd s s' d (s.gpr n <<< ((s.gpr m).toNat % 64)) → WP isa (.block is) s' Q) :
    WP isa (.block (.shiftReg .sll .d d n m :: is)) s Q :=
  WP.cons rfl (k _ (Upd.write _ _ _))

theorem wp_xori {d n : Reg} {imm : Int} (h : imm12 imm)
    (k : ∀ s', Upd s s' d (s.gpr n ^^^ BitVec.ofInt 64 imm) → WP isa (.block is) s' Q) :
    WP isa (.block (.logicImm .xor d n imm :: is)) s Q :=
  WP.cons (exec_logicImm h) (k _ (Upd.write _ _ _))

end

/-- A bit of the funnel shift of `a` and `b` by `r`. -/
theorem funnel_bit (a b : BitVec 64) {r i : Nat} (hr : r < 64) (hi : i < 7) :
    ((a >>> r) ||| ((b <<< 1) <<< (63 - r))).getLsbD i =
      if r + i < 64 then a.getLsbD (r + i) else b.getLsbD (r + i - 64) := by
  rw [BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_shiftLeft]
  obtain i64 : i < 64 := by omega_using [hi]
  by_cases h : r + i < 64
  · have e1 : i - (63 - r) < 1 := by omega_using [h]
    obtain e0 : ¬ 64 ≤ i + r := by omega_using [h]
    simp [e0, e1, Nat.add_comm r i]
  · have e2 : ¬ i - (63 - r) < 1 := by omega_using [hr, h]
    obtain e3 : ¬ i < 63 - r := by omega_using [h]
    obtain e5 : i - (63 - r) < 64 := by omega_using [hi]
    simp [h, e2, e3, e5, i64, BitVec.getLsbD_of_ge a (r + i) (by omega_using [h]),
      show i - (63 - r) - 1 = r + i - 64 by omega_using [hr]]

/-- The window's value from the bits of the five words at `KC`. -/
theorem window_bits {K : Nat} {a b : BitVec 64} {j : Nat}
    (hbit : ∀ i < 7, K.testBit (7 * j + i) =
      if 7 * j % 64 + i < 64 then a.getLsbD (7 * j % 64 + i) else b.getLsbD (7 * j % 64 + i - 64)) :
    ((a >>> (7 * j % 64)) ||| ((b <<< 1) <<< (63 - 7 * j % 64))) &&& BitVec.ofInt 64 127 =
      BitVec.ofNat 64 (combWin 7 K j) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, BitVec.getLsbD_ofNat, combWin, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow,
    show (BitVec.ofInt 64 127) = BitVec.ofNat 64 (2 ^ 7 - 1) from rfl, BitVec.getLsbD_ofNat,
    Nat.testBit_two_pow_sub_one]
  by_cases h7 : i < 7
  · rw [funnel_bit a b (by omega_using []) h7, ← hbit i h7, Nat.add_comm i]
    simp [h7, hi]
  · simp [h7]

/-! ## The digit and the masks -/

/-- From the window `v`: the digit's sign's mask, the mask of its magnitude
being zero, and the entry's number, its magnitude less one. -/
theorem digit_facts : ∀ v < 128,
    (BitVec.ofNat 64 v - BitVec.ofNat 64 64).sshiftRight 63 = maskOf (decide (v < 64)) ∧
    ((((BitVec.ofNat 64 v - BitVec.ofNat 64 64) ^^^ (BitVec.ofNat 64 v - BitVec.ofNat 64 64).sshiftRight 63) -
      (BitVec.ofNat 64 v - BitVec.ofNat 64 64).sshiftRight 63) - BitVec.ofNat 64 1).sshiftRight 63 =
      maskOf (decide (magH 64 v = 0)) ∧
    (magH 64 v ≠ 0 → ((((BitVec.ofNat 64 v - BitVec.ofNat 64 64) ^^^
      (BitVec.ofNat 64 v - BitVec.ofNat 64 64).sshiftRight 63) -
      (BitVec.ofNat 64 v - BitVec.ofNat 64 64).sshiftRight 63) - BitVec.ofNat 64 1).toNat = magH 64 v - 1) := by
  decide

/-- The mask of bit `c` of `x`: bit `c` shifted to the top, arithmetically down. -/
theorem mask_bit (x : BitVec 64) {c : Nat} (hc : c < 64) :
    (x <<< (63 - c)).sshiftRight 63 = maskOf (x.getLsbD c) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_sshiftRight]
  obtain hm : (x <<< (63 - c)).msb = x.getLsbD c := by
    rw [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_shiftLeft]
    simp only [show 64 - 1 = 63 from rfl, show 63 - (63 - c) = c by omega_using [hc]]
    simp
  obtain hl : (x <<< (63 - c)).getLsbD 63 = x.getLsbD c := by
    rw [← hm, BitVec.msb_eq_getLsbD_last]
  by_cases h0 : i = 0
  · subst h0; simp only [Nat.add_zero, show (63 : Nat) < 64 from by omega_using [], ↓reduceIte, hl]
    cases x.getLsbD c <;> simp [maskOf]
  · simp only [show ¬ 63 + i < 64 by omega_using [h0], ↓reduceIte, hm]
    cases x.getLsbD c
    · simp only [maskOf, Bool.false_eq_true, ↓reduceIte, Bool.and_false]
      exact (BitVec.getLsbD_zero (w := 64) (i := i)).symm
    · simp only [maskOf, ↓reduceIte, BitVec.getLsbD_allOnes, Bool.and_true]
      simp only [hi, decide_true, show ¬ 64 ≤ i by omega_using [hi], decide_false, Bool.not_false]

/-- The mask of bit `b` of `t2`. -/
theorem maskOfBit_ok {is : List Instr} {s : State} {Q : State → Prop} {b : Nat} (hb : b < 6)
    (k : ∀ s', s'.gpr (maskReg b) = maskOf ((s.gpr .t2).getLsbD b) → Rest [maskReg b] s s' → s'.mem = s.mem →
      WP isa (.block is) s' Q) :
    WP isa (.block (Cfg.maskOfBit b ++ is)) s Q := by
  obtain hne : maskReg b ≠ .t2 := by
    have : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 := by omega_using [hb]
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  rw [Cfg.maskOfBit, List.cons_append, List.cons_append, List.nil_append]
  refine wp_sll (by omega_using []) fun s₁ u₁ => wp_sra (by decide) fun s₂ u₂ => k s₂ ?_ ?_ ?_
  · rw [u₂.gpr, u₁.gpr]; exact mask_bit _ (by omega_using [hb])
  · exact (u₁.rest (by simp)).trans (u₂.rest (by simp))
  · rw [u₂.mem, u₁.mem]

/-- The masks of the bits `0 … 5` of `t2` into `a1`–`a6`. -/
theorem masks_ok {s : State} :
    WP isa (.block ((List.range 6).flatMap Cfg.maskOfBit)) s fun s' =>
      (∀ c < 6, s'.gpr (maskReg c) = maskOf ((s.gpr .t2).getLsbD c)) ∧
        Rest [.a1, .a2, .a3, .a4, .a5, .a6] s s' ∧ s'.mem = s.mem := by
  rw [show List.range 6 = [0, 1, 2, 3, 4, 5] from rfl]
  simp only [List.flatMap_cons, List.flatMap_nil]
  refine maskOfBit_ok (b := 0) (by decide) fun s₁ v₁ r₁ m₁ => ?_
  refine maskOfBit_ok (b := 1) (by decide) fun s₂ v₂ r₂ m₂ => ?_
  refine maskOfBit_ok (b := 2) (by decide) fun s₃ v₃ r₃ m₃ => ?_
  refine maskOfBit_ok (b := 3) (by decide) fun s₄ v₄ r₄ m₄ => ?_
  refine maskOfBit_ok (b := 4) (by decide) fun s₅ v₅ r₅ m₅ => ?_
  refine maskOfBit_ok (b := 5) (by decide) fun s₆ v₆ r₆ m₆ => WP.block_nil ⟨?_, ?_, ?_⟩
  · simp only [maskReg] at v₁ v₂ v₃ v₄ v₅ v₆ r₁ r₂ r₃ r₄ r₅ r₆
    obtain t1 : s₁.gpr .t2 = s.gpr .t2 := r₁.gpr .t2 (by decide)
    obtain t2 : s₂.gpr .t2 = s.gpr .t2 := (r₂.gpr .t2 (by decide)).trans t1
    obtain t3 : s₃.gpr .t2 = s.gpr .t2 := (r₃.gpr .t2 (by decide)).trans t2
    obtain t4 : s₄.gpr .t2 = s.gpr .t2 := (r₄.gpr .t2 (by decide)).trans t3
    obtain t5 : s₅.gpr .t2 = s.gpr .t2 := (r₅.gpr .t2 (by decide)).trans t4
    intro c hc
    have : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 := by omega_using [hc]
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [maskReg]
    · rw [r₆.gpr _ (by decide), r₅.gpr _ (by decide), r₄.gpr _ (by decide), r₃.gpr _ (by decide),
        r₂.gpr _ (by decide), v₁]
    · rw [r₆.gpr _ (by decide), r₅.gpr _ (by decide), r₄.gpr _ (by decide), r₃.gpr _ (by decide), v₂, t1]
    · rw [r₆.gpr _ (by decide), r₅.gpr _ (by decide), r₄.gpr _ (by decide), v₃, t2]
    · rw [r₆.gpr _ (by decide), r₅.gpr _ (by decide), v₄, t3]
    · rw [r₆.gpr _ (by decide), v₅, t4]
    · rw [v₆, t5]
  · exact (r₁.mono (by simp [maskReg])).trans ((r₂.mono (by simp [maskReg])).trans ((r₃.mono (by simp [maskReg])).trans
      ((r₄.mono (by simp [maskReg])).trans ((r₅.mono (by simp [maskReg])).trans (r₆.mono (by simp [maskReg]))))))
  · rw [m₆, m₅, m₄, m₃, m₂, m₁]

end

/-! ## What the combs share -/

section

open VG VG.RISCV64 VG.Impl.Ecdsa.RISCV64
open VG.Proof.Ecdsa.RISCV64.P256 (W)
open VG.Proof.Weierstrass (AM3)

/-- `x R mod p`. -/
abbrev montOf (p x : Nat) : Nat := x * 2 ^ 256 % p

/-- The registers the entry's selection writes. -/
abbrev selRegs : List Reg := [.t0, .t1, .t2, .t3, .t4, .t5, .t6, .a0, .a1, .a2, .a3, .a4, .a5, .a6, .a7]

/-- P-256's `a` is `-3`. -/
theorem am3 : AM3 W := by unfold AM3; decide

end

end VG.Proof.Ecdsa.RISCV64.Comb
