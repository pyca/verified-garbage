module

public import VerifiedGarbage.Impl.Ecdsa.RISCV64.CombSFix
public import VerifiedGarbage.Proof.Ecdsa.RISCV64.CombS.Main
public import VerifiedGarbage.Proof.Ecdsa.RISCV64.P384.Comb
import VerifiedGarbage.Proof.Ecdsa.RISCV64.Joint.Table
import VerifiedGarbage.Proof.Framework.RISCV64.Exec
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Weierstrass.Words
import VerifiedGarbage.Proof.Framework.Apart
import VerifiedGarbage.Proof.Ecdh.RISCV64.Bytes

/-!
# The signed comb with one XYZZ accumulator on RISC-V, for P-384

`Proof/Ecdsa/RISCV64/CombS/Main.lean`'s comb on six-word coordinates (`c6 F`:
P-384's slots, with `F`'s functions), from its lemmas that do not depend on
the words (the teeth, the masks, the table's facts) and P-384's from
`Proof/Ecdsa/RISCV64/P384/Comb.lean` (the window over the seven words of `B`
at `KC`, the negation, the field programs). What differs:

* The entries are 96 bytes, so a row of 32 passes offset 2047: each quadword
  is selected by `treeAt` (`Joint.treeAt_ok`), and the rows are `3072` bytes.
* The six-word slots, `B` in seven words at `KC`, and `2^384`.
* The top comb has six teeth, as the others, so the two rounds are one loop of `2 (J + 1)` combs
  (`CombS.Cfg.bodyF`): at counter `s`, comb `s - (J + 1) [J < s]` of round `[J < s]`, its row the
  table's (`stepF_ok`, the invariant `FInvR`, the accumulator `fV`), loaded into the accumulator at
  the first comb and doubled after round `1` (`bodyF_ok`).
-/

@[expose] public section

-- `p`, below `2^384`, is evaluated.
set_option exponentiation.threshold 512

namespace VG.Proof.Ecdsa.RISCV64.P384.CombS

open VG VG.RISCV64 VG.RISCV64.Steps VG.Impl.Ecdsa.RISCV64 VG.Impl.Weierstrass.RISCV64 VG.Proof.Mont
open VG.Proof.Weierstrass.RISCV64 (maskOf WsReg sd_ws copy_ok)
open VG.Proof.X25519.RISCV64 (Rest)
open VG.Proof.Weierstrass (Unch hIdx hTop hLow hBitN hornerS combAt)
open VG.Proof.Ecdsa.RISCV64.P384.Comb (entAddr selRegs montOf c6)
open VG.Impl.Ecdsa.RISCV64.Comb (maskReg treeRegs)
open VG.Proof.Ecdsa.RISCV64.CombS (idx_factW lowW teethW_eq masksL_ok TabS take_getD_eqS getD_app_lS getD_app_rS)
open VG.Proof.Ecdsa.RISCV64.CombH (horner_ok top_fact)

/-! ## The digit of a comb of `w` teeth -/

/-- The digit of the window in `t6` for `w` teeth: the entry's number in `t2`,
the top tooth's mask in `PT`'s first word. -/
theorem digitW_ok {w : Nat} (hw : w = 2 ∨ w = 3 ∨ w = 4 ∨ w = 5 ∨ w = 6 ∨ w = 7) {s : State} {base : Addr}
    (hws : WsReg s base) :
    WP isa (.block (Impl.Ecdsa.RISCV64.CombS.Cfg.digit p384 w)) s fun s' =>
      s'.gpr .t2 = BitVec.ofNat 64 (if (s.gpr .t6).getLsbD (2 * (w - 1)) then lowW w (s.gpr .t6)
        else 2 ^ (w - 1) - 1 - lowW w (s.gpr .t6)) ∧
      word s'.mem base 1504 = maskOf (!(s.gpr .t6).getLsbD (2 * (w - 1))) ∧
      Outside base 1504 8 s.mem s'.mem ∧ Rest [.t1, .t2, .t3, .t4] s s' := by
  have hn := hws.nowrap
  obtain hw7 : w ≤ 7 := by omega_using [hw]
  obtain hw2 : 2 ≤ w := by omega_using [hw]
  rw [Impl.Ecdsa.RISCV64.CombS.Cfg.digit, show p384.sl PT = 1504 from rfl,
    VG.Proof.Weierstrass.RISCV64.sdAt_lo (by decide)]
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  refine WP.block_append (WP.mono (horner_ok (w - 1) 0 (by omega_using [hw7])) fun s₁ ⟨v₁, r₁, m₁⟩ => ?_)
  refine wp_srl (by omega_using [hw7]) fun s₂ u₂ => wp_andi (by decide) fun s₃ u₃ =>
    wp_subi (imm := 1) (by decide) fun s₄ u₄ => ?_
  obtain hw₄ : WsReg s₄ base := hws.of_rest (((r₁.mono (ws' := [.t1, .t2, .t3]) (by decide)).trans
    ((u₂.rest (ws := [.t1, .t2, .t3]) (by decide)).trans ((u₃.rest (by decide)).trans (u₄.rest (by decide))))))
  obtain a4 : s₄.gpr .t3 = maskOf (!(s.gpr .t6).getLsbD (2 * (w - 1))) := by
    rw [u₄.gpr, u₃.gpr, u₂.gpr, r₁.gpr .t6 (by decide), show BitVec.ofInt 64 1 = 1 from rfl,
      VG.Proof.Weierstrass.RISCV64.and1, ← BitVec.testBit_toNat, top_fact]
  refine sd_ws hw₄ (d := 1504) (by decide) (by decide) fun s₅ u₅ => ?_
  refine wp_srl (by omega_using [hw2]) fun s₆ u₆ => wp_xor fun s₇ u₇ => WP.block_nil ⟨?_, ?_, ?_, ?_⟩
  · have hl : lowW w (s.gpr .t6) < 2 ^ (w - 1) :=
      VG.Proof.Weierstrass.hornerS_lt (fun _ => Bool.toNat_le _) 2 0 (w - 1)
    rw [u₇.gpr, u₆.gpr, u₆.other .t2 (by decide), u₅.gpr, a4, u₄.other .t2 (by decide),
      u₃.other .t2 (by decide), u₂.other .t2 (by decide), v₁]
    exact idx_factW hw _ hl _
  · rw [u₇.mem, u₆.mem, u₅.mem, word_writeW_self, a4]
  · rw [u₇.mem, u₆.mem, u₅.mem, u₄.mem, u₃.mem, u₂.mem, m₁]; exact writeW_outside _ _ _ (by omega_using [])
  · exact (r₁.mono (by decide)).trans ((u₂.rest (by decide)).trans ((u₃.rest (by decide)).trans
      ((u₄.rest (by decide)).trans (((u₅.rest []).mono (by decide)).trans ((u₆.rest (by decide)).trans
        (u₇.rest (by decide)))))))


/-- Quadword `q` of entry `e` of row `j` of a table of `J` rows of 32 entries
and a last row: the words of `x`, then of `y`, in Montgomery's form. -/
theorem tcombS_getD {p J : Nat} {tbl : List (List (Nat × Nat))} (hl : tbl.length = J + 1)
    (hr : ∀ j < J, (tbl.getD j []).length = 32) {j e q : Nat} (hj : j ≤ J)
    (he : e < (tbl.getD j []).length) (hq : q < 12) :
    (Impl.Weierstrass.tcombWords 6 (2 ^ 384) p tbl).getD (j * 384 + e * 12 + q) 0 =
      if q < 6 then Impl.Weierstrass.wordOf (montOf p (combAt tbl j e).1) q
      else Impl.Weierstrass.wordOf (montOf p (combAt tbl j e).2) (q - 6) := by
  have ht : (tbl.take J).length = J := by simp only [List.length_take]; omega_using [hl]
  have tk : ∀ j' < J, (tbl.take J).getD j' [] = tbl.getD j' [] := fun j' hj' => by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hj', ↓reduceIte]
  have hr' : ∀ j' < J, ((tbl.take J).getD j' []).length = 32 := fun j' hj' => by rw [tk j' hj']; exact hr j' hj'
  have hlenA : (Impl.Weierstrass.tcombWords 6 (2 ^ 384) p (tbl.take J)).length = J * 384 := by
    unfold Impl.Weierstrass.tcombWords
    rw [VG.Proof.Weierstrass.length_flatMap_uniform _ (32 * (2 * 6)) _ fun t ht' => by
      obtain ⟨j', hj', rfl⟩ := List.getElem_of_mem ht'
      rw [ht] at hj'
      have := hr' j' hj'
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega_using [hj', ht]), Option.getD_some] at this
      rw [VG.Proof.Weierstrass.length_flatMap_uniform _ (2 * 6) _ fun xy _ =>
        VG.Proof.Weierstrass.tcombWords_entry_len 6 _ p xy, this], ht]
  have hsplit := take_getD_eqS (d := ([] : List (Nat × Nat))) hl
  have hW : Impl.Weierstrass.tcombWords 6 (2 ^ 384) p tbl = Impl.Weierstrass.tcombWords 6 (2 ^ 384) p (tbl.take J) ++
      Impl.Weierstrass.tcombWords 6 (2 ^ 384) p [tbl.getD J []] := by
    conv => lhs; rw [hsplit]
    unfold Impl.Weierstrass.tcombWords
    rw [List.flatMap_append]
  rw [hW]
  rcases Nat.lt_or_ge j J with hjJ | hjJ
  · have heA : e < 32 := by rw [hr j hjJ] at he; exact he
    rw [getD_app_lS (by rw [hlenA]; omega_using [hjJ, heA, hq])]
    have := VG.Proof.Weierstrass.tcombWords_getD (n := 6) (R := 2 ^ 384) (p := p) ht hr' hjJ heA hq
    rw [show j * 384 + e * 12 + q = j * (32 * (2 * 6)) + e * (2 * 6) + q by omega_using [], this]
    unfold combAt
    rw [tk j hjJ]
  · obtain rfl : j = J := by omega_using [hj, hjJ]
    rw [getD_app_rS (by rw [hlenA]; omega_using []), hlenA,
      show j * 384 + e * 12 + q - j * 384 = 0 * ((tbl.getD j []).length * (2 * 6)) + e * (2 * 6) + q by
        omega_using []]
    have := VG.Proof.Weierstrass.tcombWords_getD (n := 6) (R := 2 ^ 384) (p := p) (J := 1)
      (tbl := [tbl.getD j []]) rfl (fun j' hj' => by
        cases j' with
        | zero => rfl
        | succ k => exact absurd hj' (by omega_using []))
      (j := 0) Nat.one_pos he hq
    rw [this]
    unfold combAt
    rw [List.getD_cons_zero]

/-- The address of quadword `q` of entry `e` of the row at `T + 3072 j`. -/
theorem entAddr_rowS (T : Addr) (j q e : Nat) :
    entAddr (T + BitVec.ofNat 64 (3072 * j)) q e = T + BitVec.ofNat 64 (8 * (j * 384 + e * 12 + q)) := by
  rw [entAddr, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  congr 2
  omega_using []

/-! ## The scans -/

/-- Quadword `q` of entry `t % 2^L` of the row at `a0`, to `D`'s word `q`. -/
theorem scanL_ok {nw words} {base T : Addr} {j t L q : Nat} (hL : L ≤ 5) (hq : q < 12)
    (hrow : ∀ e < 2 ^ L, 8 * (j * 384 + e * 12 + q) + 8 ≤ 8 * nw) {s : State} (hw : WsReg s base)
    (hT : TabS nw words s base T) (h0 : s.gpr .a0 = T + BitVec.ofNat 64 (3072 * j))
    (hm : ∀ c < L, s.gpr (maskReg c) = maskOf (t.testBit c)) :
    WP isa (.block (Impl.Ecdsa.RISCV64.CombS.Cfg.scan p384 L q)) s fun s' =>
      s'.mem = s.mem.writeW (off base (880 + 8 * q)) (s.mem.readW (entAddr (s.gpr .a0) q (t % 2 ^ L)) 64) ∧
      Keep treeRegs s s' := by
  have hn := hw.nowrap
  have hf := hT.fit
  have hal := hT.al
  have heb : Impl.Ecdsa.RISCV64.Comb.Cfg.eb p384 = 96 := rfl
  have h2L : 2 ^ L ≤ 32 := Nat.le_trans (Nat.pow_le_pow_right (by decide) hL) (by decide)
  rw [Impl.Ecdsa.RISCV64.CombS.Cfg.scan, heb, show p384.sl DX = 880 from rfl,
    VG.Proof.Weierstrass.RISCV64.sdAt_lo (by omega_using [hq])]
  obtain hne : ∀ r ∈ Reg.t0 :: [Reg.t1, .t2, .t3, .t4, .t5, .t6], r ≠ .a0 ∧ ∀ c < L, r ≠ maskReg c := by
    intro r hr
    refine ⟨?_, fun c hc => ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · have : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 := by omega_using [hc, hL]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases this with rfl | rfl | rfl | rfl | rfl <;>
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  refine WP.block_append (WP.mono (Joint.treeAt_ok .a0 96 t L (8 * q) .t0 [.t1, .t2, .t3, .t4, .t5, .t6] s
    (by simp only [List.length_cons, List.length_nil]; omega_using [hL]) (by decide)
    hne hm (by omega_using [hq, h2L])
    (fun e he => by
      rw [h0, show T + BitVec.ofNat 64 (3072 * j) + BitVec.ofNat 64 (8 * q + 96 * e) = entAddr (T + BitVec.ofNat 64 (3072 * j)) q e from rfl,
        entAddr_rowS]
      obtain hd := hrow e he
      refine ⟨?_, ⟨_, List.mem_append_left _ hT.rd, Offset.contains_base T hd (by omega_using [hd, hf])⟩⟩
      obtain ev : (T + BitVec.ofNat 64 (8 * (j * 384 + e * 12 + q))).toNat = T.toNat + 8 * (j * 384 + e * 12 + q) := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 8 * (j * 384 + e * 12 + q) < 2 ^ 64 by
          omega_using [hd, hf]), Nat.mod_eq_of_lt (by omega_using [hd, hf])]
      rw [ev]
      omega_using [hal])) fun s₁ ⟨v₁, k₁, m₁⟩ => ?_)
  obtain hw₁ : WsReg s₁ base := ⟨by rw [k₁.gpr (by decide), hw.s0], by rw [k₁.2.2]; exact hw.wr, hw.nowrap, hw.al⟩
  refine sd_ws hw₁ (by omega_using [hq]) (by omega_using []) fun s₂ u₂ => WP.block_nil ⟨?_, ?_⟩
  · rw [u₂.mem, m₁, v₁]
  · exact (k₁.trans (rs' := []) ⟨fun r _ => congrFun u₂.gpr r, u₂.rd, u₂.wr⟩).mono (by decide)

/-- The `n` quadwords of entry `t % 2^L` of the row at `a0` to `D`. -/
theorem scansL_ok {nw words} {base T : Addr} {j t L : Nat} (hL : L ≤ 5)
    (hrow : ∀ e < 2 ^ L, ∀ q < 12, 8 * (j * 384 + e * 12 + q) + 8 ≤ 8 * nw) : ∀ n ≤ 12, ∀ {s : State}, WsReg s base →
    TabS nw words s base T → s.gpr .a0 = T + BitVec.ofNat 64 (3072 * j) →
    (∀ c < L, s.gpr (maskReg c) = maskOf (t.testBit c)) →
    WP isa (.block ((List.range n).flatMap (Impl.Ecdsa.RISCV64.CombS.Cfg.scan p384 L))) s fun s' =>
      (∀ q < n, word s'.mem base (880 + 8 * q) = s.mem.readW (entAddr (s.gpr .a0) q (t % 2 ^ L)) 64) ∧
      Outside base 880 (8 * n) s.mem s'.mem ∧ Keep treeRegs s s'
  | 0, _, s, _, _, _, _ => WP.block_nil ⟨fun q hq => absurd hq (by omega_using []), Outside.refl _ _ _ _, Keep.refl _ _⟩
  | n + 1, hn, s, hw, hT, h0, hm => by
    have hnw := hw.nowrap
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    refine WP.block_append (WP.mono (scansL_ok hL hrow n (by omega_using [hn]) hw hT h0 hm) fun s₁ ⟨v₁, O₁, k₁⟩ => ?_)
    obtain ne : ∀ r ∈ [Reg.s0, .a0, .a1, .a2, .a3, .a4, .a5, .a6], r ∉ treeRegs := by decide
    obtain e0 : s₁.gpr .a0 = s.gpr .a0 := k₁.gpr (ne _ (by simp))
    obtain hw₁ : WsReg s₁ base := ⟨by rw [k₁.gpr (ne _ (by simp)), hw.s0], by rw [k₁.2.2]; exact hw.wr, hw.nowrap, hw.al⟩
    obtain hT₁ : TabS nw words s₁ base T := hT.of_outside k₁.2.1 (by omega_using [hn]) O₁
    obtain hm₁ : ∀ c < L, s₁.gpr (maskReg c) = maskOf (t.testBit c) := fun c hc => by
      rw [k₁.gpr (by
        have : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 := by omega_using [hc, hL]
        rcases this with rfl | rfl | rfl | rfl | rfl <;> decide)]
      exact hm c hc
    refine WP.mono (scanL_ok (q := n) hL (by omega_using [hn]) (fun e he => hrow e he n (by omega_using [hn])) hw₁ hT₁
      (by rw [e0, h0]) hm₁) fun s₂ ⟨m₂, k₂⟩ => ?_
    rw [e0] at m₂
    obtain hr : s₁.mem.readW (entAddr (s.gpr .a0) n (t % 2 ^ L)) 64 =
        s.mem.readW (entAddr (s.gpr .a0) n (t % 2 ^ L)) 64 := by
      refine Mem.readW_congr fun b hb => O₁ _ (.inr ?_)
      rw [h0, entAddr_rowS, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
      have := hT.far (8 * (j * 384 + t % 2 ^ L * 12 + n) + b) (by
        have := hrow (t % 2 ^ L) (Nat.mod_lt _ (Nat.two_pow_pos L)) n (by omega_using [hn])
        omega_using [this, hb])
      omega
    obtain O₂ : Outside base (880 + 8 * n) 8 s₁.mem s₂.mem := by
      rw [m₂]; exact writeW_outside _ _ _ (by omega_using [hn])
    refine ⟨fun q hq => ?_, ?_, (k₁.trans k₂).mono (by simp [treeRegs])⟩
    · by_cases hqn : q < n
      · rw [O₂.word (by omega_using [hqn]) (by omega_using [hn, hq]), v₁ q hqn]
      · obtain rfl : q = n := by omega_using [hq, hqn]
        rw [m₂, word_writeW_self, hr]
    · exact (O₁.mono (Nat.le_refl _) (by omega_using [])).trans (O₂.mono (by omega_using []) (by omega_using []))

/-! ## The rows -/

theorem rowBytes6 : Impl.Ecdsa.RISCV64.CombS.Cfg.rowBytes p384 6 = 3072 := rfl

theorem liAt3072 (r : Reg) : liAt r 3072 = [.li r 2047, .addi r r ((1025 : Nat) : Int)] := rfl

/-- A full comb's row: `a0 = s4 + 3072 c` for the counter `s1 = c`. -/
theorem rowStep_ok {s : State} {c : Nat} (hc : c < 2 ^ 32) (h1 : s.gpr .s1 = BitVec.ofNat 64 c) :
    WP isa (.block (liAt .t1 (Impl.Ecdsa.RISCV64.CombS.Cfg.rowBytes p384 6) ++
      ([.mul .t5 ctr .t1, .add .a0 .s4 .t5] : List Instr))) s
      fun s' => s'.gpr .a0 = s.gpr .s4 + BitVec.ofNat 64 (3072 * c) ∧ Rest [.t1, .t5, .a0] s s' ∧ s'.mem = s.mem := by
  rw [rowBytes6, liAt3072]
  simp only [List.cons_append, List.nil_append]
  refine wp_li (imm := 2047) (by decide) fun s₁ u₁ => wp_addi (imm := 1025) (by decide) fun s₂ u₂ => ?_
  refine CombH.wp_mul fun s₃ u₃ => wp_add fun s₄ u₄ => WP.block_nil ⟨?_, ?_, ?_⟩
  · rw [u₄.gpr, u₃.other .s4 (by decide), u₃.gpr, u₂.other .s4 (by decide), u₂.other .s1 (by decide), u₂.gpr,
      u₁.other .s4 (by decide), u₁.other .s1 (by decide), u₁.gpr, h1,
      BitVec.ofNat_add_ofNat, CombH.bv_mul (by omega_using [hc]) (by decide) (by omega_using [hc]), Nat.mul_comm]
  · exact (u₁.rest (by decide)).trans ((u₂.rest (by decide)).trans ((u₃.rest (by decide)).trans
      (u₄.rest (by decide))))
  · rw [u₄.mem, u₃.mem, u₂.mem, u₁.mem]

/-- The top comb's row: `a0 = s4 + 3072 J`. -/
theorem rowTop_ok {s : State} {J : Nat} (hJ : J < 2048) :
    WP isa (.block (([.li .t1 (J : Nat)] : List Instr) ++ liAt .t5 (Impl.Ecdsa.RISCV64.CombS.Cfg.rowBytes p384 6) ++
      ([.mul .t5 .t1 .t5, .add .a0 .s4 .t5] : List Instr))) s
      fun s' => s'.gpr .a0 = s.gpr .s4 + BitVec.ofNat 64 (3072 * J) ∧ Rest [.t1, .t5, .a0] s s' ∧ s'.mem = s.mem := by
  rw [rowBytes6, liAt3072]
  simp only [List.cons_append, List.nil_append]
  refine wp_li hJ fun s₀ u₀ => wp_li (imm := 2047) (by decide) fun s₁ u₁ => wp_addi (imm := 1025) (by decide) fun s₂ u₂ => ?_
  refine CombH.wp_mul fun s₃ u₃ => wp_add fun s₄ u₄ => WP.block_nil ⟨?_, ?_, ?_⟩
  · rw [u₄.gpr, u₃.other .s4 (by decide), u₃.gpr, u₂.other .s4 (by decide), u₂.other .t1 (by decide), u₂.gpr,
      u₁.other .s4 (by decide), u₁.other .t1 (by decide), u₁.gpr, u₀.gpr, u₀.other .s4 (by decide),
      BitVec.ofNat_add_ofNat, CombH.bv_mul (by omega_using [hJ]) (by decide) (by omega_using [hJ]), Nat.mul_comm]
  · exact (u₀.rest (by decide)).trans ((u₁.rest (by decide)).trans ((u₂.rest (by decide)).trans
      ((u₃.rest (by decide)).trans (u₄.rest (by decide)))))
  · rw [u₄.mem, u₃.mem, u₂.mem, u₁.mem, u₀.mem]


/-! ## The entry -/

section
open VG.Proof.Weierstrass.RISCV64

/-- The signed entry of a comb of `w` teeth whose first bit `pos` is in `t0`,
from row `j` (at `a0` after `row`): `D` the affine entry `hIdx` of the digit
of `B`'s bits there, in Montgomery's form, `y` negated for a clear top tooth. -/
theorem entryS_ok (F : Field) (hF : FieldOk F) (hk : F.S.k = 6) {pm : Nat} (hm : F.S.m = pm)
    {w : Nat} (hw : w = 2 ∨ w = 3 ∨ w = 4 ∨ w = 5 ∨ w = 6) {tbl : List (List (Nat × Nat))} {J nw : Nat}
    (hl : tbl.length = J + 1) (hr : ∀ j < J, (tbl.getD j []).length = 32) (hnw : nw = (32 * J + (tbl.getD J []).length) * 12)
    (hp0 : 0 < pm) (hp : pm < 2 ^ 384)
    {s : State} {base T : Addr} (hws : WsReg s base) {pos : Nat} (hpos : pos < 384)
    (h0 : s.gpr .t0 = BitVec.ofNat 64 pos) (hT : TabS nw (Impl.Weierstrass.tcombWords 6 (2 ^ 384) pm tbl) s base T)
    {row : List Instr} {j : Nat} (hj : j ≤ J) (hlen : (tbl.getD j []).length = 2 ^ (w - 1))
    (hrow : ∀ s', s'.gpr .s1 = s.gpr .s1 → s'.gpr .s4 = s.gpr .s4 → WP isa (.block row) s' fun s'' =>
      s''.gpr .a0 = T + BitVec.ofNat 64 (3072 * j) ∧ Rest [.t1, .t5, .a0] s' s'' ∧ s''.mem = s'.mem)
    {B c i : Nat} (hB : ∀ b < 2 * w - 1, (wordsVal s.mem base 2272 7).testBit (pos + b) = B.testBit (2 * w * c + i + b))
    (hZ : wordsVal s.mem base 208 6 = 0) :
    WP isa (Impl.Ecdsa.RISCV64.CombS.Cfg.entry (c6 F) w row) s fun s' =>
      wordsVal s'.mem base 880 6 = montOf pm (combAt tbl j (hIdx B w 2 c i)).1 ∧
      wordsVal s'.mem base 928 6 = (if !hTop B w 2 c i then (0 + pm - montOf pm (combAt tbl j (hIdx B w 2 c i)).2) % pm
        else montOf pm (combAt tbl j (hIdx B w 2 c i)).2) ∧
      Unch base [(880, 96), (1456, 56), (3712, 384)] s.mem s'.mem ∧ Kp s s' := by
  have hn := hws.nowrap
  obtain hw1 : 1 ≤ w := by omega_using [hw]
  obtain hw5 : w - 1 ≤ 5 := by omega_using [hw]
  rw [show Impl.Ecdsa.RISCV64.CombS.Cfg.entry (c6 F) w row = .seq (.block (Impl.Ecdsa.RISCV64.CombH.Cfg.window p384 ++
      (Impl.Ecdsa.RISCV64.CombS.Cfg.digit p384 w ++ ((List.range (w - 1)).flatMap Impl.Ecdsa.RISCV64.Comb.Cfg.maskOfBit ++
      (row ++ (List.range 12).flatMap (Impl.Ecdsa.RISCV64.CombS.Cfg.scan p384 (w - 1)))))))
      (Impl.Ecdsa.RISCV64.Comb.Cfg.negate (c6 F)) by
    simp only [Impl.Ecdsa.RISCV64.CombS.Cfg.entry, List.append_assoc]; rfl]
  refine WP.seq ?_
  -- The window.
  refine WP.block_append (WP.mono (Comb.window_ok hws hpos h0) fun s₁ ⟨t₁, r₁, m₁⟩ => ?_)
  obtain hw₁ := hws.of_rest r₁
  -- The digit.
  refine WP.block_append (WP.mono (digitW_ok (by omega_using [hw]) hw₁) fun s₂ ⟨t₂, pt₂, O₂, r₂⟩ => ?_)
  obtain ⟨ei, et⟩ := teethW_eq hw1 (x := s₁.gpr .t6) (B := B) (c := c) (i := i)
    (fun b hb => by rw [t₁ b (by omega_using [hb, hw]), hB b hb])
  rw [ei] at t₂
  rw [et] at pt₂
  obtain hw₂ := hw₁.of_rest r₂
  generalize hix : hIdx B w 2 c i = ix at t₂
  obtain hixl : ix < 2 ^ (w - 1) := hix ▸ VG.Proof.Weierstrass.hIdx_lt B w 2 c i
  obtain hix32 : ix < 32 := Nat.lt_of_lt_of_le hixl (Nat.le_trans (Nat.pow_le_pow_right (by decide) hw5) (by decide))
  -- The masks.
  refine WP.block_append (WP.mono (masksL_ok (w - 1) (by omega_using [hw5])) fun s₃ ⟨v₃, r₃, m₃⟩ => ?_)
  obtain hw₃ := hw₂.of_rest r₃
  -- The row.
  refine WP.block_append (WP.mono (hrow s₃ (by rw [r₃.gpr _ (by decide), r₂.gpr _ (by decide), r₁.gpr _ (by decide)])
    (by rw [r₃.gpr _ (by decide), r₂.gpr _ (by decide), r₁.gpr _ (by decide)])) fun s₄ ⟨a₄, r₄, m₄⟩ => ?_)
  obtain hw₄ := hw₃.of_rest r₄
  obtain U₄ : Unch base [(1504, 8)] s.mem s₄.mem := by
    rw [m₄, m₃, ← m₁]; exact O₂.unch
  obtain hT₄ : TabS nw (Impl.Weierstrass.tcombWords 6 (2 ^ 384) pm tbl) s₄ base T :=
    hT.of_unch (by rw [r₄.rd, r₃.rd, r₂.rd, r₁.rd]) (by simp) U₄
  obtain hm₄ : ∀ c' < w - 1, s₄.gpr (maskReg c') = maskOf (ix.testBit c') := fun c' hc' => by
    rw [r₄.gpr _ (by
      have : c' = 0 ∨ c' = 1 ∨ c' = 2 ∨ c' = 3 ∨ c' = 4 := by omega_using [hc', hw5]
      rcases this with rfl | rfl | rfl | rfl | rfl <;> decide), v₃ c' hc', t₂, BitVec.getLsbD_ofNat]
    simp only [show c' < 64 by omega_using [hc', hw5], decide_true, Bool.true_and]
  -- The scans.
  obtain hrowB : ∀ e < 2 ^ (w - 1), ∀ q < 12, 8 * (j * 384 + e * 12 + q) + 8 ≤ 8 * nw := fun e he q hq => by
    rw [hnw]
    rcases Nat.lt_or_ge j J with hjJ | hjJ
    · have : e < 32 := by rw [← hr j hjJ, hlen]; exact he
      omega_using [hjJ, this, hq]
    · obtain rfl : j = J := by omega_using [hj, hjJ]
      rw [hlen]; omega_using [he, hq]
  refine WP.mono (WP.rdwr (scansL_ok hw5 hrowB 12 (Nat.le_refl _) hw₄ hT₄ a₄ hm₄))
    fun s₅ ⟨⟨v₅, O₅, k₅⟩, rd₅, wr₅, sp₅⟩ => ?_
  obtain r₅ : Rest treeRegs s₄ s₅ := ⟨k₅.1, rd₅, wr₅, sp₅⟩
  obtain hw₅ := hw₄.of_rest r₅
  -- What `D` holds.
  rw [Nat.mod_eq_of_lt hixl, a₄] at v₅
  obtain hD : ∀ q < 12, word s₅.mem base (880 + 8 * q) =
      if q < 6 then Impl.Weierstrass.wordOf (montOf pm (combAt tbl j ix).1) q
      else Impl.Weierstrass.wordOf (montOf pm (combAt tbl j ix).2) (q - 6) := by
    intro q hq
    rw [v₅ q hq, entAddr_rowS, hT₄.held _ (by have := hrowB ix hixl q hq; omega_using [this]),
      tcombS_getD hl hr hj (by rw [hlen]; exact hixl) hq]
  obtain hpx : montOf pm (combAt tbl j ix).1 < 2 ^ 384 := Nat.lt_trans (Nat.mod_lt _ hp0) hp
  obtain hpy : montOf pm (combAt tbl j ix).2 < 2 ^ 384 := Nat.lt_trans (Nat.mod_lt _ hp0) hp
  obtain dx : wordsVal s₅.mem base 880 6 = montOf pm (combAt tbl j ix).1 := by
    refine Proof.Weierstrass.wordsVal_of_shifts _ _ _ _ _ hpx fun i' hi' => ?_
    rw [hD i' (by omega_using [hi'])]; simp only [show i' < 6 from hi', ↓reduceIte]; rfl
  obtain dy : wordsVal s₅.mem base 928 6 = montOf pm (combAt tbl j ix).2 := by
    refine Proof.Weierstrass.wordsVal_of_shifts _ _ _ _ _ hpy fun i' hi' => ?_
    rw [show 928 + 8 * i' = 880 + 8 * (i' + 6) by omega_using [], hD (i' + 6) (by omega_using [hi'])]
    simp only [show ¬ i' + 6 < 6 by omega_using [], ↓reduceIte, Nat.add_sub_cancel]; rfl
  obtain U₅ : Unch base [(1504, 8), (880, 96)] s.mem s₅.mem := U₄.trans O₅.unch
  obtain pt₅ : word s₅.mem base 1504 = maskOf (!hTop B w 2 c i) := by
    rw [O₅.word (by omega_using []) (by omega_using []), m₄, m₃, pt₂]
  -- The negation.
  refine WP.mono (Comb.negate_ok F hF hk hw₅ (by rw [U₅.wordsVal (by simp) (by omega_using []), hZ])
    (by rw [dy, hm]; exact Nat.mod_lt _ hp0) pt₅) fun s₆ ⟨dy₆, U₆, K₆⟩ => ⟨?_, ?_, ?_, ?_⟩
  · rw [U₆.wordsVal (by simp) (by omega_using []), dx]
  · rw [dy₆, dy, hm]
  · exact (U₅.trans U₆).cover (by decide)
  · exact (Kp.of_rest ((r₁.mono (by decide)).trans ((r₂.mono (by decide)).trans ((r₃.mono (by decide)).trans
      ((r₄.mono (by decide)).trans (r₅.mono (ws' := selRegs) (by decide)))))) (ws := selRegs) (by decide)).trans K₆

end

/-! ## The XYZZ accumulator -/

section
open VG.Impl.Weierstrass VG.Proof.Weierstrass VG.Proof.Weierstrass.RISCV64
open VG.Spec.Weierstrass (Curve Fe Point)
open VG.Proof.Ecdsa.RISCV64.P384.Comb (fp4_ok)

/-- `R` and `TX`'s slot hold XYZZ coordinates of `A`: `(X, Y, ZZ)` and `ZZZ`. -/
def ZAtR (C : Curve) (base : Addr) (s : State) (A : Point C) : Prop :=
  (∀ x ∈ [736, 784, 832, 1024], wordsVal s.mem base x 6 < C.p) ∧
    InvZ C (tmv C 6 base s 736) (tmv C 6 base s 784) (tmv C 6 base s 832) (tmv C 6 base s 1024) A

theorem ZAtR.congr {C : Curve} {base : Addr} {s t : State} {A : Point C}
    (e : ∀ x ∈ [736, 784, 832, 1024], wordsVal t.mem base x 6 = wordsVal s.mem base x 6) (h : ZAtR C base s A) :
    ZAtR C base t A := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at e
  obtain ⟨e0, e1, e2, e3⟩ := e
  refine ⟨fun x hx => ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · rw [e0]; exact h.1 _ (by simp)
    · rw [e1]; exact h.1 _ (by simp)
    · rw [e2]; exact h.1 _ (by simp)
    · rw [e3]; exact h.1 _ (by simp)
  · simp only [tmv]; rw [e0, e1, e2, e3]; exact h.2

theorem slots_eq (F : Field) : (c6 F).rcbSlots = p384.rcbSlots ∧
    Impl.Ecdsa.RISCV64.CombS.Cfg.acc (c6 F) = (⟨736, 784, 832⟩ : Pt) ∧ (c6 F).pt DX DY DZ = (⟨880, 928, 976⟩ : Pt) ∧
    (c6 F).sl TX = 1024 ∧ (c6 F).FP = F :=
  ⟨rfl, (show Impl.Ecdsa.RISCV64.CombS.Cfg.acc (c6 F) = Impl.Ecdsa.RISCV64.CombS.Cfg.acc p384 from rfl).trans rfl,
    (show (c6 F).pt DX DY DZ = p384.pt DX DY DZ from rfl).trans rfl,
    (show (c6 F).sl TX = p384.sl TX from rfl).trans rfl, rfl⟩

theorem madd_eq (F : Field) : Impl.Ecdsa.RISCV64.CombS.Cfg.madd (c6 F) =
    fprog F (maddZIP p384.rcbSlots ⟨736, 784, 832⟩ ⟨880, 928, 976⟩ 1024) := by
  obtain ⟨e1, e2, e3, e4, e5⟩ := slots_eq F
  unfold Impl.Ecdsa.RISCV64.CombS.Cfg.madd
  rw [e1, e2, e3, e4, e5]

/-- `(R, ZZZ) += D` in place by the incomplete mixed addition, for `D` the
affine point `(x, y)` its slots hold: when `Q` holds, an accumulator neither
`O` nor it gives their sum. -/
theorem zmaddR_ok {C : Curve} (hL : Law C) (F : Field) (hF : FieldOk F) (hk : F.S.k = 6) (hm : F.S.m = C.p)
    (hu : UnitMod C.p (2 ^ 384)) {s : State} {base : Addr} (hw : WsReg s base) {A : Point C} {Q : Prop}
    (hlt : ∀ x ∈ [736, 784, 832, 1024, 880, 928], wordsVal s.mem base x 6 < C.p)
    (hv : Q → ZAtR C base s A ∧ Spec.Weierstrass.onCurve C A = true ∧
      Spec.Weierstrass.onCurve C (.affine (tmv C 6 base s 880) (tmv C 6 base s 928)) = true ∧
      A ≠ .infinity ∧ A ≠ .affine (tmv C 6 base s 880) (tmv C 6 base s 928)) :
    WP isa (Impl.Ecdsa.RISCV64.CombS.Cfg.madd (c6 F)) s fun s' =>
      Kp s s' ∧ Unch base [(736, 144), (1024, 48), (1168, 288), (3712, 384)] s.mem s'.mem ∧
      (∀ x ∈ [736, 784, 832, 1024], wordsVal s'.mem base x 6 < C.p) ∧
      (Q → ZAtR C base s' (Spec.Weierstrass.add A (.affine (tmv C 6 base s 880) (tmv C 6 base s 928)))) := by
  have hn := hw.nowrap
  rw [madd_eq]
  refine WP.mono (fp4_ok F hF hk hm hu hw _ [736, 784, 832, 1024, 880, 928] (by decide) (by decide) hlt
    (by decide)) fun s' ⟨K, v⟩ => ?_
  have hva : ∀ x ∈ [736, 784, 832, 1024], x ∈ validAfter (maddZIP p384.rcbSlots ⟨736, 784, 832⟩ ⟨880, 928, 976⟩ 1024)
      [736, 784, 832, 1024, 880, 928] := by decide
  obtain ⟨l0, e0⟩ := v 736 (hva _ (by simp))
  obtain ⟨l1, e1⟩ := v 784 (hva _ (by simp))
  obtain ⟨l2, e2⟩ := v 832 (hva _ (by simp))
  obtain ⟨l3, e3⟩ := v 1024 (hva _ (by simp))
  obtain bnd : ∀ x ∈ [736, 784, 832, 1024], wordsVal s'.mem base x 6 < C.p := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact l0
    · exact l1
    · exact l2
    · exact l3
  refine ⟨K.kp, (show Unch base _ s.mem s'.mem from fun w hw => K.mem w hw).cover (by decide), bnd, fun hq => ?_⟩
  obtain ⟨za, hA, hE, hA0, hne⟩ := hv hq
  have hv := maddZIP_run p384.rcbSlots ⟨736, 784, 832⟩ ⟨880, 928, 976⟩ 1024 (fun w => tmv C 6 base s w) (by decide)
  refine ⟨bnd, ?_⟩
  rw [Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq] at hv
  obtain ⟨vx, vy, vz, vzz⟩ := hv
  simp only at vx vy vz vzz
  rw [e0, e1, e2, e3, vx, vy, vz, vzz]
  exact InvZ.maddAny hL hA hE za.2 hA0 hne

theorem dbl_eq (F : Field) :
    fprog (c6 F).FP (dblZAIP (c6 F).rcbSlots (Impl.Ecdsa.RISCV64.CombS.Cfg.acc (c6 F)) ((c6 F).sl TX)) =
      fprog F (dblZAIP p384.rcbSlots ⟨736, 784, 832⟩ 1024) := by
  obtain ⟨e1, e2, -, e4, e5⟩ := slots_eq F
  rw [e1, e2, e4, e5]

/-- `(R, ZZZ)` doubled in place, on any curve. -/
theorem zdblR_ok {C : Curve} (hL : Law C) (F : Field) (hF : FieldOk F) (hk : F.S.k = 6) (hm : F.S.m = C.p)
    (hu : UnitMod C.p (2 ^ 384)) {s : State} {base : Addr} (hw : WsReg s base) {A : Point C}
    (za : ZAtR C base s A) (hA : Spec.Weierstrass.onCurve C A = true)
    (ha : tmv C 6 base s 352 = Fin.ofNat C.p C.a) (halt : wordsVal s.mem base 352 6 < C.p) :
    WP isa (fprog (c6 F).FP (dblZAIP (c6 F).rcbSlots (Impl.Ecdsa.RISCV64.CombS.Cfg.acc (c6 F)) ((c6 F).sl TX))) s
      fun s' => Kp s s' ∧ Unch base [(736, 144), (1024, 48), (1168, 288), (3712, 384)] s.mem s'.mem ∧
        ZAtR C base s' (Spec.Weierstrass.add A A) := by
  have hn := hw.nowrap
  rw [dbl_eq]
  refine WP.mono (fp4_ok F hF hk hm hu hw _ [736, 784, 832, 1024, 352] (by decide) (by decide)
    (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact za.1 _ (by simp)
      · exact za.1 _ (by simp)
      · exact za.1 _ (by simp)
      · exact za.1 _ (by simp)
      · exact halt)
    (by decide)) fun s' ⟨K, v⟩ => ?_
  have hv := dblZAIP_run p384.rcbSlots ⟨736, 784, 832⟩ 1024 (fun w => tmv C 6 base s w) (by decide)
  have hva : ∀ x ∈ [736, 784, 832, 1024], x ∈ validAfter (dblZAIP p384.rcbSlots ⟨736, 784, 832⟩ 1024)
      [736, 784, 832, 1024, 352] := by decide
  obtain ⟨l0, e0⟩ := v 736 (hva _ (by simp))
  obtain ⟨l1, e1⟩ := v 784 (hva _ (by simp))
  obtain ⟨l2, e2⟩ := v 832 (hva _ (by simp))
  obtain ⟨l3, e3⟩ := v 1024 (hva _ (by simp))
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
    rw [e0, e1, e2, e3, vx, vy, vz, vzz, show p384.rcbSlots.a = 352 from rfl, ha]
    exact InvZ.dblAny hL hA za.2

theorem toh_eq (F : Field) :
    fprog (c6 F).FP (ztohIP (Impl.Ecdsa.RISCV64.CombS.Cfg.acc (c6 F)) ((c6 F).sl TX)) =
      fprog F (ztohIP ⟨736, 784, 832⟩ 1024) := by
  obtain ⟨-, e2, -, e4, e5⟩ := slots_eq F
  rw [e2, e4, e5]

/-- `R` to homogeneous coordinates in place, for any sum: a triple of it, or,
for `O`, a zero `Z`. -/
theorem ztohR_ok {C : Curve} (hL : Law C) (F : Field) (hF : FieldOk F) (hk : F.S.k = 6) (hm : F.S.m = C.p)
    (hu : UnitMod C.p (2 ^ 384)) {s : State} {base : Addr} (hw : WsReg s base) {A : Point C} {Q : Prop}
    (hlt : ∀ x ∈ [736, 784, 832, 1024], wordsVal s.mem base x 6 < C.p) (za : Q → ZAtR C base s A) :
    WP isa (fprog (c6 F).FP (ztohIP (Impl.Ecdsa.RISCV64.CombS.Cfg.acc (c6 F)) ((c6 F).sl TX))) s
      fun s' => Kp s s' ∧ Unch base [(736, 144), (3712, 384)] s.mem s'.mem ∧
        (∀ x ∈ [736, 784, 832], wordsVal s'.mem base x 6 < C.p) ∧
        (Q → Rep C (tmv C 6 base s' 736) (tmv C 6 base s' 784) (tmv C 6 base s' 832) A ∨
          (A = .infinity ∧ tmv C 6 base s' 832 = 0)) := by
  have hn := hw.nowrap
  rw [toh_eq]
  refine WP.mono (fp4_ok F hF hk hm hu hw _ [736, 784, 832, 1024] (by decide) (by decide) hlt (by decide))
    fun s' ⟨K, v⟩ => ?_
  have hv := ztohIP_run ⟨736, 784, 832⟩ 1024 (fun w => tmv C 6 base s w) (by decide)
  have hva : ∀ x ∈ [736, 784, 832], x ∈ validAfter (ztohIP ⟨736, 784, 832⟩ 1024) [736, 784, 832, 1024] := by decide
  obtain ⟨l0, e0⟩ := v 736 (hva _ (by simp))
  obtain ⟨l1, e1⟩ := v 784 (hva _ (by simp))
  obtain ⟨l2, e2⟩ := v 832 (hva _ (by simp))
  refine ⟨K.kp, (show Unch base _ s.mem s'.mem from fun w hw => K.mem w hw).cover (by decide), ?_, fun hq => ?_⟩
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact l0
    · exact l1
    · exact l2
  · rw [Prod.mk.injEq, Prod.mk.injEq] at hv
    obtain ⟨vx, vy, vz⟩ := hv
    simp only at vx vy vz
    rw [e0, e1, e2, vx, vy, vz]
    exact invZ_toh hL (za hq).2

end

/-! ## `O` -/

section
open VG.Proof.Weierstrass VG.Proof.Weierstrass.RISCV64
open VG.Spec.Weierstrass (Curve Fe Point)

theorem zeroFix_eq : Impl.Ecdsa.RISCV64.CombS.Cfg.zeroFix p384 = ([.li .t0 0, .load .d .t1 .s0 832,
    .logic .or .t0 .t0 .t1, .load .d .t1 .s0 840, .logic .or .t0 .t0 .t1, .load .d .t1 .s0 848, .logic .or .t0 .t0 .t1,
    .load .d .t1 .s0 856, .logic .or .t0 .t0 .t1, .load .d .t1 .s0 864, .logic .or .t0 .t0 .t1,
    .load .d .t1 .s0 872, .logic .or .t0 .t0 .t1, .li .t1 0, .sltu .t0 .t1 .t0, .addi .a7 .t0 (-1)] : List Instr) ++
    sel 6 736 736 208 ++ sel 6 784 784 304 := rfl

/-- `R = (0 : 1 : 0)` if its `Z` is zero: a representative of the sum, for
`O` too. -/
theorem zeroFixR_ok {C : Curve} (hL : Law C) (hu : UnitMod C.p (2 ^ 384)) {s : State} {base : Addr}
    (hw : WsReg s base) (hlt : ∀ x ∈ [736, 784, 832], wordsVal s.mem base x 6 < C.p)
    (hz : wordsVal s.mem base 208 6 = 0) (hone : wordsVal s.mem base 304 6 = 2 ^ 384 % C.p) {A : Point C}
    {Q : Prop} (hR : Q → Rep C (tmv C 6 base s 736) (tmv C 6 base s 784) (tmv C 6 base s 832) A ∨
      (A = .infinity ∧ tmv C 6 base s 832 = 0)) :
    WP isa (.block (Impl.Ecdsa.RISCV64.CombS.Cfg.zeroFix p384)) s fun s' =>
      Rest [.t0, .t1, .a7] s s' ∧ Unch base [(736, 96)] s.mem s'.mem ∧
      (∀ x ∈ [736, 784, 832], wordsVal s'.mem base x 6 < C.p) ∧
      (Q → Rep C (tmv C 6 base s' 736) (tmv C 6 base s' 784) (tmv C 6 base s' 832) A) := by
  have hn := hw.nowrap
  have hp0 : 0 < C.p := Nat.pos_of_ne_zero (NeZero.ne C.p)
  rw [zeroFix_eq]
  simp only [List.cons_append, List.nil_append]
  refine wp_li (imm := 0) (by decide) fun s₁ u₁ => ?_
  obtain hw₁ := hw.of_rest (u₁.rest (ws := [.t0]) (by decide))
  refine ld_ws hw₁ (d := 832) (by decide) (by decide) fun s₂ u₂ => wp_or fun s₃ u₃ => ?_
  obtain hw₃ := hw.of_rest (((u₁.rest (ws := [.t0, .t1]) (by decide)).trans (u₂.rest (by decide))).trans
    (u₃.rest (by decide)))
  refine ld_ws hw₃ (d := 840) (by decide) (by decide) fun s₄ u₄ => wp_or fun s₅ u₅ => ?_
  obtain hw₅ := hw₃.of_rest ((u₄.rest (ws := [.t0, .t1]) (by decide)).trans (u₅.rest (by decide)))
  refine ld_ws hw₅ (d := 848) (by decide) (by decide) fun s₆ u₆ => wp_or fun s₇ u₇ => ?_
  obtain hw₇ := hw₅.of_rest ((u₆.rest (ws := [.t0, .t1]) (by decide)).trans (u₇.rest (by decide)))
  refine ld_ws hw₇ (d := 856) (by decide) (by decide) fun s₈ u₈ => wp_or fun s₉ u₉ => ?_
  obtain hw₉ := hw₇.of_rest ((u₈.rest (ws := [.t0, .t1]) (by decide)).trans (u₉.rest (by decide)))
  refine ld_ws hw₉ (d := 864) (by decide) (by decide) fun s₈' u₈' => wp_or fun s₉' u₉' => ?_
  obtain hw₉' := hw₉.of_rest ((u₈'.rest (ws := [.t0, .t1]) (by decide)).trans (u₉'.rest (by decide)))
  refine ld_ws hw₉' (d := 872) (by decide) (by decide) fun s₈'' u₈'' => wp_or fun s₉'' u₉'' => ?_
  refine wp_li (imm := 0) (by decide) fun s₁₀ u₁₀ => wp_sltu fun s₁₁ u₁₁ => wp_subi (imm := 1) (by decide)
    fun s₁₂ u₁₂ => ?_
  obtain r₁₂ : Rest [.t0, .t1, .a7] s s₁₂ := by
    have q : ∀ {a b : State} {d : Reg} {v : BitVec 64}, Upd a b d v → d ∈ [Reg.t0, .t1, .a7] → Rest [.t0, .t1, .a7] a b :=
      fun u h => u.rest h
    exact ((q u₁ (by decide)).trans ((q u₂ (by decide)).trans ((q u₃ (by decide)).trans ((q u₄ (by decide)).trans ((q u₅ (by decide)).trans ((q u₆ (by decide)).trans ((q u₇ (by decide)).trans ((q u₈ (by decide)).trans ((q u₉ (by decide)).trans ((q u₈' (by decide)).trans ((q u₉' (by decide)).trans ((q u₈'' (by decide)).trans ((q u₉'' (by decide)).trans ((q u₁₀ (by decide)).trans ((q u₁₁ (by decide)).trans (q u₁₂ (by decide)))))))))))))))))
  obtain m₁₂ : s₁₂.mem = s.mem := by
    rw [u₁₂.mem, u₁₁.mem, u₁₀.mem, u₉''.mem, u₈''.mem, u₉'.mem, u₈'.mem, u₉.mem, u₈.mem, u₇.mem, u₆.mem, u₅.mem,
      u₄.mem, u₃.mem, u₂.mem, u₁.mem]
  obtain hw₁₂ := hw.of_rest r₁₂
  -- `t0`: the `or` of `Z`'s words.
  obtain t9 : s₉''.gpr .t0 = (((((0#64 ||| word s.mem base 832) ||| word s.mem base 840) ||| word s.mem base 848) |||
      word s.mem base 856) ||| word s.mem base 864) ||| word s.mem base 872 := by
    rw [u₉''.gpr, u₈''.gpr, u₈''.other .t0 (by decide), u₉'.gpr, u₈'.gpr, u₈'.other .t0 (by decide),
      u₉.gpr, u₈.gpr, u₈.other .t0 (by decide), u₇.gpr, u₆.gpr, u₆.other .t0 (by decide), u₅.gpr, u₄.gpr,
      u₄.other .t0 (by decide), u₃.gpr, u₂.gpr, u₂.other .t0 (by decide), u₁.gpr, u₉'.mem, u₈'.mem, u₉.mem, u₈.mem,
      u₇.mem, u₆.mem, u₅.mem, u₄.mem, u₃.mem, u₂.mem, u₁.mem]
  obtain hz0 : s₉''.gpr .t0 = 0#64 ↔ wordsVal s.mem base 832 6 = 0 := by
    rw [t9, wordsVal_eq_zero_iff]
    simp only [BitVec.or_eq_zero_iff, true_and]
    constructor
    · intro ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ j hj
      have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega_using [hj]
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl
      · exact h0
      · exact h1
      · exact h2
      · exact h3
      · exact h4
      · exact h5
    · intro h
      exact ⟨⟨⟨⟨⟨h 0 (by decide), h 1 (by decide)⟩, h 2 (by decide)⟩, h 3 (by decide)⟩, h 4 (by decide)⟩,
        h 5 (by decide)⟩
  -- The mask.
  generalize hc : decide (wordsVal s.mem base 832 6 = 0) = c
  obtain a7 : s₁₂.gpr .a7 = if c then BitVec.allOnes 64 else 0 := by
    rw [u₁₂.gpr, u₁₁.gpr, u₁₀.gpr, u₁₀.other .t0 (by decide)]
    cases c
    · have hne : s₉''.gpr .t0 ≠ 0#64 := fun h => by
        have := hz0.mp h; simp [this] at hc
      have : 0#64 < s₉''.gpr .t0 := by
        rw [BitVec.lt_def]; exact Nat.pos_of_ne_zero fun h => hne (BitVec.eq_of_toNat_eq h)
      simp only [this, ↓reduceIte, Bool.false_eq_true]; decide
    · have h0 : s₉''.gpr .t0 = 0#64 := hz0.mpr (of_decide_eq_true hc)
      simp only [h0, BitVec.lt_irrefl, ↓reduceIte]; decide
  refine WP.block_append (WP.mono (sel_ok c 6 hw₁₂ a7 (o := 736) (a := 736) (b := 208) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) fun s₁₃ ⟨e₁₃, r₁₃, O₁₃⟩ => ?_)
  obtain hw₁₃ := hw₁₂.of_rest r₁₃
  refine WP.mono (sel_ok c 6 hw₁₃ (by rw [r₁₃.gpr _ (by decide), a7]) (o := 784) (a := 784) (b := 304) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) fun s₁₄ ⟨e₁₄, r₁₄, O₁₄⟩ => ?_
  rw [m₁₂] at e₁₃ O₁₃
  obtain U : Unch base [(736, 48), (784, 48)] s.mem s₁₄.mem := O₁₃.unch.trans O₁₄.unch
  obtain e₁₄' : wordsVal s₁₄.mem base 736 6 = if c then wordsVal s.mem base 208 6 else wordsVal s.mem base 736 6 := by
    rw [O₁₄.wordsVal (by omega_using []) (by omega_using []), e₁₃]
  obtain f : ∀ x ∈ [208, 304, 784, 832], wordsVal s₁₃.mem base x 6 = wordsVal s.mem base x 6 := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> exact O₁₃.wordsVal (by omega_using []) (by omega_using [])
  rw [f 304 (by simp), f 784 (by simp)] at e₁₄
  obtain ez : wordsVal s₁₄.mem base 832 6 = wordsVal s.mem base 832 6 := U.wordsVal (by simp) (by omega_using [])
  refine ⟨r₁₂.trans ((r₁₃.trans r₁₄).mono (by decide)) |>.mono (by decide), U.cover (by decide), ?_, ?_⟩
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · rw [e₁₄']; split
      · rw [hz]; exact hp0
      · exact hlt _ (by simp)
    · rw [e₁₄]; split
      · rw [hone]; exact Nat.mod_lt _ hp0
      · exact hlt _ (by simp)
    · rw [ez]; exact hlt _ (by simp)
  · intro hq
    obtain hR := hR hq
    simp only [tmv]
    rw [e₁₄', e₁₄, ez]
    cases c
    · have hz' : wordsVal s.mem base 832 6 ≠ 0 := fun h => by simp [h] at hc
      simp only [Bool.false_eq_true, ↓reduceIte]
      rcases hR with hr | ⟨-, h0⟩
      · exact hr
      · exact absurd ((toM_eq_zero_iff hu (hlt 832 (by simp))).mp h0) hz'
    · have hz' : wordsVal s.mem base 832 6 = 0 := of_decide_eq_true hc
      simp only [↓reduceIte]
      obtain hA : A = .infinity := by
        rcases hR with hr | ⟨hA, -⟩
        · cases A with
          | infinity => rfl
          | affine _ _ =>
            refine absurd ?_ hr.1
            show toM _ _ _ = 0
            rw [hz']; exact toM_zero _ _
        · exact hA
      subst hA
      refine ⟨by rw [hz]; exact toM_zero _ _, ?_, by rw [hz']; exact toM_zero _ _⟩
      rw [hone, show 2 ^ 384 % C.p = 1 * 2 ^ 384 % C.p by rw [Nat.one_mul], toM_one hu]
      exact hL.one_ne_zero

end

/-! ## The rounds -/

section
open VG.Impl.Weierstrass VG.Proof.Weierstrass VG.Proof.Weierstrass.RISCV64
open VG.Spec.Weierstrass (Curve Fe Point)

/-- The signed entry as `entryS_ok` leaves it: the entry, or its reflection
for a clear top tooth. -/
theorem signed_entry {C : Curve} (hu : UnitMod C.p (2 ^ 384)) (e : Nat × Nat) (top : Bool) :
    Point.affine (toM C.p (2 ^ 384) (montOf C.p e.1))
      (toM C.p (2 ^ 384) (if !top then (0 + C.p - montOf C.p e.2) % C.p else montOf C.p e.2)) =
      if top then ptN C e else negPt (ptN C e) := by
  have hp0 : 0 < C.p := Nat.pos_of_ne_zero (NeZero.ne C.p)
  rw [show montOf C.p e.1 = e.1 * 2 ^ 384 % C.p from rfl, toM_mont hu]
  cases top
  · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true]
    rw [toM_sub (A := 0) (B := montOf C.p e.2) (Nat.le_of_lt (Nat.lt_of_lt_of_le
        (Nat.mod_lt _ hp0) (Nat.le_of_eq (Nat.zero_add _).symm))),
      toM_zero, show montOf C.p e.2 = e.2 * 2 ^ 384 % C.p from rfl, toM_mont hu]
    simp only [ptN, negPt]
    -- `-lia`: Lean 4.36's `grind` builds a proof the kernel rejects from `lia`
    -- over `Fin` of a non-literal modulus (lean4#15857, fixed in 4.37).
    rw [show (0 : Fe C) - Fin.ofNat C.p e.2 = -Fin.ofNat C.p e.2 by grind -lia]
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [show montOf C.p e.2 = e.2 * 2 ^ 384 % C.p from rfl, toM_mont hu]
    rfl

/-- What the rounds read, as the body's start `s₀` holds it. -/
structure SPre (C : Curve) (base T : Addr) (s₀ : State) : Prop where
  s4 : s₀.gpr .s4 = T
  zero : wordsVal s₀.mem base 208 6 = 0
  one : wordsVal s₀.mem base 304 6 = 2 ^ 384 % C.p
  a : tmv C 6 base s₀ 352 = Fin.ofNat C.p C.a
  alt : wordsVal s₀.mem base 352 6 < C.p

/-- What the rounds write. -/
abbrev roundW : List (Nat × Nat) := [(736, 816), (3712, 384)]

/-- What the comb needs of the curve, its field and its table of `J` rows of
32 entries and the top comb's row, of the widths `sSpec 6 J w'`. -/
structure SCfg (C : Curve) (F : Field) (P : Point C) (tbl : List (List (Nat × Nat))) (J w' : Nat) : Prop where
  law : Law C
  field : FieldOk F
  k : F.S.k = 6
  m : F.S.m = C.p
  unit : UnitMod C.p (2 ^ 384)
  rows : GRows C P (sSpec 6 J w') tbl
  w'ok : w' = 2 ∨ w' = 3 ∨ w' = 4 ∨ w' = 5 ∨ w' = 6
  J1 : 1 ≤ J
  bits : 12 * J + 2 * w' ≤ 384
  plt : C.p < 2 ^ 384

theorem SCfg.len {C : Curve} {F : Field} {P : Point C} {tbl : List (List (Nat × Nat))} {J w' : Nat}
    (h : SCfg C F P tbl J w') : tbl.length = J + 1 := by rw [h.rows.len, sSpec_length]

theorem SCfg.lenR {C : Curve} {F : Field} {P : Point C} {tbl : List (List (Nat × Nat))} {J w' : Nat}
    (h : SCfg C F P tbl J w') : ∀ j < J, (tbl.getD j []).length = 32 := fun j hj => by
  have := h.rows.lenR j (by rw [sSpec_length]; omega_using [hj])
  rwa [sSpec_lo hj] at this

theorem SCfg.lenT {C : Curve} {F : Field} {P : Point C} {tbl : List (List (Nat × Nat))} {J w' : Nat}
    (h : SCfg C F P tbl J w') : (tbl.getD J []).length = 2 ^ (w' - 1) := by
  have := h.rows.lenR J (by rw [sSpec_length]; omega_using [])
  rwa [sSpec_top] at this

/-- The table's words. -/
abbrev sWords (p : Nat) (tbl : List (List (Nat × Nat))) : List (BitVec 64) :=
  Impl.Weierstrass.tcombWords 6 (2 ^ 384) p tbl

/-- Its number of words. -/
abbrev sNw (tbl : List (List (Nat × Nat))) (J : Nat) : Nat := (32 * J + (tbl.getD J []).length) * 12

/-- `B`, as the body's start holds it. -/
abbrev bOfS (m : Mem) (base : Addr) : Nat := wordsVal m base 2272 7

end


/-! ## The body -/

section
open VG.Impl.Weierstrass VG.Proof.Weierstrass VG.Proof.Weierstrass.RISCV64
open VG.Spec.Weierstrass (Curve Fe Point)

/-- What the body writes. -/
abbrev bodyWS : List (Nat × Nat) := [(2272, 56), (736, 816), (3712, 384)]

/-- `B = k + c₀` at `KC`. -/
theorem prepS_ok (F : Field) {s : State} {base : Addr} (hw : WsReg s base) {c0 : Nat}
    (hc0 : c0 + 2 ^ (64 * 6) ≤ 2 ^ (64 * 7)) :
    WP isa (.block (Impl.Ecdsa.RISCV64.CombH.Cfg.prep (c6 F) c0)) s fun s' =>
      bOfS s'.mem base = wordsVal s.mem base 1552 6 + c0 ∧ Rest [.t0, .t1, .t2, .t3, .t4] s s' ∧
      Unch base [(880, 56), (2272, 56)] s.mem s'.mem := by
  have hn := hw.nowrap
  rw [(show Impl.Ecdsa.RISCV64.CombH.Cfg.prep (c6 F) c0 = Impl.Ecdsa.RISCV64.CombH.Cfg.prep p384 c0 from rfl).trans
    (show Impl.Ecdsa.RISCV64.CombH.Cfg.prep p384 c0 = Impl.Ecdh.RISCV64.setConst 7 880 c0 ++
      Impl.Ecdsa.RISCV64.CombH.Cfg.addWords p384 7 from rfl)]
  refine WP.block_append (WP.mono (VG.Proof.Weierstrass.RISCV64.setConst_ok 7 hw (o := 880) (x := c0) (by decide)
    (by decide)) fun s₁ ⟨r₁, O₁, e₁⟩ => ?_)
  obtain hw₁ := hw.of_rest r₁
  refine WP.mono (Comb.addWords_ok 7 (by decide) hw₁) fun s₂ ⟨v₂, c₂, r₂, O₂⟩ => ?_
  obtain hk : wordsVal s₁.mem base 1552 6 = wordsVal s.mem base 1552 6 :=
    O₁.wordsVal (by omega_using []) (by omega_using [])
  refine ⟨?_, (r₁.mono (by decide)).trans r₂ |>.mono (by decide), O₁.unch.trans O₂.unch⟩
  have hl := wordsVal_lt s.mem base 1552 6
  have hv := wordsVal_lt s₂.mem base 2272 7
  simp only [Comb.kLow, show min 7 6 = 6 from rfl, hk] at v₂
  rw [e₁] at v₂
  show wordsVal s₂.mem base 2272 7 = _
  generalize 2 ^ (64 * 7) = W at hc0 v₂ hv
  generalize 2 ^ (64 * 6) = W' at hc0 hl
  rw [Nat.mod_eq_of_lt (show c0 < W by omega_using [hc0, hl])] at v₂
  rcases Nat.lt_or_ge (s₂.gpr .t3).toNat 1 with hc | hc
  · rw [show (s₂.gpr .t3).toNat = 0 by omega_using [hc], Nat.mul_zero, Nat.add_zero] at v₂; exact v₂
  · exfalso
    have : W * 1 ≤ W * (s₂.gpr .t3).toNat := Nat.mul_le_mul_left _ hc
    omega_using [v₂, this, hl, hc0, hv]


end

/-! ## The rounds as one loop, the top comb of six teeth (`stepF`, `bodyF`) -/

section
open VG.Impl.Weierstrass VG.Proof.Weierstrass VG.Proof.Weierstrass.RISCV64
open VG.Spec.Weierstrass (Curve Fe Point)

/-- The round of the loop's comb at counter `s`: `1` above `J`. -/
def fI (J s : Nat) : Nat := if J < s then 1 else 0

/-- The comb at counter `s` in its round. -/
def fC (J s : Nat) : Nat := s - fI J s * (J + 1)

theorem fI_lt (J s : Nat) : fI J s < 2 := by unfold fI; split <;> decide

theorem fI_mul_le {J s : Nat} : fI J s * (J + 1) ≤ s := by
  unfold fI; by_cases h : J < s <;> simp only [h, ↓reduceIte] <;> omega_using [h]

theorem fC_le {J s : Nat} (hs : s < 2 * (J + 1)) : fC J s ≤ J := by
  unfold fC fI; by_cases h : J < s <;> simp only [h, ↓reduceIte] <;> omega_using [h, hs]

theorem beq_ofNatF {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a == BitVec.ofNat 64 b) = decide (a = b) := by
  by_cases h : a = b
  · subst h; simp
  · rw [decide_eq_false h]
    simp only [beq_eq_false_iff_ne, ne_eq]
    intro e
    have := congrArg BitVec.toNat e
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
    exact h this

/-- What the accumulator holds after the loop's comb at counter `s`: round `1`'s combs from comb
`s - (J + 1)` on, or, after round `1` and its doubling, round `0`'s from comb `s`. -/
def fV (B J s : Nat) : Int :=
  if J + 1 < s then gPart B (sTs 6 J 6) 1 (s - (J + 1)) else 2 * gPart B (sTs 6 J 6) 1 0 + gPart B (sTs 6 J 6) 0 s

theorem sTs_getD6 {J c : Nat} (hc : c ≤ J) : (sTs 6 J 6).getD c 0 = 6 := by
  by_cases h : c < J
  · exact sTs_lo h
  · obtain rfl : c = J := by omega_using [h, hc]
    exact sTs_top 6 c 6

/-- Every comb's digits, the top comb's too: steps of `gPart`. -/
theorem gPart_stepF {B J i j : Nat} (h1 : 1 ≤ j) (hj : j ≤ J + 1) :
    gPart B (sTs 6 J 6) i (j - 1) = gPart B (sTs 6 J 6) i j + hDig B 6 2 (j - 1) i := by
  rw [gPart_step h1 (by rw [sTs_length]; omega_using [hj]), sTs_start (by omega_using [hj]),
    sTs_getD6 (by omega_using [h1, hj]), hDig_g, Int.add_comm]

/-- Each comb's entry, the top comb's too, from row `c` of the table. -/
theorem entF {C : Curve} {P : Point C} {J : Nat} {tbl : List (List (Nat × Nat))}
    (hR : GRows C P (sSpec 6 J 6) tbl) {c : Nat} (hc : c ≤ J) (B i : Nat) :
    zmul (hDig B 6 2 c i) P =
      if hTop (B >>> (2 * (c * 6))) 6 2 0 i then
        ptN C (combAt tbl c (hIdx (B >>> (2 * (c * 6))) 6 2 0 i))
      else negPt (ptN C (combAt tbl c (hIdx (B >>> (2 * (c * 6))) 6 2 0 i))) := by
  have e : (sSpec 6 J 6).getD c (0, 0) = (c * 6, 6) := by
    by_cases h : c < J
    · exact sSpec_lo h
    · obtain rfl : c = J := by omega_using [h, hc]
      exact sSpec_top 6 c 6
  have := gDig_pt hR (r := c) (by rw [sSpec_length]; omega_using [hc]) B i
  rw [e] at this
  rw [hDig_g, this, hTop_shift, hIdx_shift]

theorem sltuF {m k : Nat} (hm : m < 2 ^ 64) (hk : k < 2 ^ 64) :
    (if BitVec.ofNat 64 m < BitVec.ofNat 64 k then (1 : BitVec 64) else 0) =
      BitVec.ofNat 64 (if m < k then 1 else 0) := by
  have : (BitVec.ofNat 64 m < BitVec.ofNat 64 k) ↔ m < k := by
    rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt hk]
  by_cases h : m < k
  · simp only [this.mpr h, h, ↓reduceIte]; rfl
  · simp only [show ¬ (BitVec.ofNat 64 m < BitVec.ofNat 64 k) from fun h' => h (this.mp h'), h, ↓reduceIte]; rfl

/-- The loop's comb at counter `s1 = k`: its first bit `12 c + i` to `t0`. -/
theorem combOf_ok {s : State} {J k : Nat} (hJ : J + 1 < 2048) (hk : k < 2 * (J + 1))
    (h1 : s.gpr .s1 = BitVec.ofNat 64 k) :
    WP isa (.block (Impl.Ecdsa.RISCV64.CombS.Cfg.combOf J ++
      ([.li .t3 ((2 * 6 : Nat) : Int), .mul .t0 .t2 .t3, .add .t0 .t0 .t1] : List Instr))) s
      fun s' => s'.gpr .t0 = BitVec.ofNat 64 (12 * fC J k + fI J k) ∧ Rest [.t3, .t1, .t2, .t0] s s' ∧
        s'.mem = s.mem := by
  obtain hfi := fI_lt J k
  obtain hfm := fI_mul_le (J := J) (s := k)
  obtain hfc := fC_le hk
  simp only [Impl.Ecdsa.RISCV64.CombS.Cfg.combOf, List.cons_append, List.nil_append]
  refine wp_li (imm := J) (by omega_using [hJ]) fun s₁ u₁ => wp_sltu fun s₂ u₂ =>
    wp_addi (imm := 1) (by decide) fun s₃ u₃ => CombH.wp_mul fun s₄ u₄ => wp_sub fun s₅ u₅ =>
    wp_li (imm := 2 * 6) (by decide) fun s₆ u₆ => CombH.wp_mul fun s₇ u₇ => wp_add fun s₈ u₈ =>
    WP.block_nil ⟨?_, ?_, ?_⟩
  · obtain e₂ : s₂.gpr .t1 = BitVec.ofNat 64 (fI J k) := by
      rw [u₂.gpr, u₁.gpr, u₁.other .s1 (by decide), h1, sltuF (by omega_using [hJ]) (by omega_using [hk, hJ])]; rfl
    obtain e₃ : s₃.gpr .t3 = BitVec.ofNat 64 (J + 1) := by
      rw [u₃.gpr, u₂.other .t3 (by decide), u₁.gpr, BitVec.ofNat_add_ofNat]
    obtain e₄ : s₄.gpr .t2 = BitVec.ofNat 64 (fI J k * (J + 1)) := by
      rw [u₄.gpr, u₃.other .t1 (by decide), e₂, e₃,
        CombH.bv_mul (by omega_using [hfi]) (by omega_using [hJ]) (by omega_using [hfm, hk, hJ])]
    obtain e₅ : s₅.gpr .t2 = BitVec.ofNat 64 (fC J k) := by
      rw [u₅.gpr, u₄.other .s1 (by decide), u₃.other .s1 (by decide), u₂.other .s1 (by decide),
        u₁.other .s1 (by decide), h1, e₄, CombH.bv_sub (by omega_using [hk, hJ]) hfm]; rfl
    rw [u₈.gpr, u₇.gpr, u₇.other .t1 (by decide), u₆.other .t1 (by decide), u₆.gpr, u₆.other .t2 (by decide), e₅,
      u₅.other .t1 (by decide), u₄.other .t1 (by decide), u₃.other .t1 (by decide), e₂,
      CombH.bv_mul (by omega_using [hfc, hJ]) (by decide) (by omega_using [hfc, hJ]), BitVec.ofNat_add_ofNat,
      Nat.mul_comm]
  · exact ((u₁.rest (ws := [.t3, .t1, .t2, .t0]) (by decide)).trans ((u₂.rest (by decide)).trans
      ((u₃.rest (by decide)).trans ((u₄.rest (by decide)).trans ((u₅.rest (by decide)).trans
      ((u₆.rest (by decide)).trans ((u₇.rest (by decide)).trans (u₈.rest (by decide)))))))))
  · rw [u₈.mem, u₇.mem, u₆.mem, u₅.mem, u₄.mem, u₃.mem, u₂.mem, u₁.mem]

/-- The loop's comb's row at counter `s1 = k`: `a0 = s4 + 3072 c`. -/
theorem rowOf_ok {s : State} {J k : Nat} (hJ : J + 1 < 2048) (hk : k < 2 * (J + 1))
    (h1 : s.gpr .s1 = BitVec.ofNat 64 k) :
    WP isa (.block (Impl.Ecdsa.RISCV64.CombS.Cfg.rowOf p384 6 J)) s
      fun s' => s'.gpr .a0 = s.gpr .s4 + BitVec.ofNat 64 (3072 * fC J k) ∧ Rest [.t1, .t5, .a0] s s' ∧
        s'.mem = s.mem := by
  obtain hfi := fI_lt J k
  obtain hfm := fI_mul_le (J := J) (s := k)
  obtain hfc := fC_le hk
  rw [Impl.Ecdsa.RISCV64.CombS.Cfg.rowOf, rowBytes6, liAt3072]
  simp only [List.cons_append, List.nil_append]
  refine wp_li (imm := J) (by omega_using [hJ]) fun s₁ u₁ => wp_sltu fun s₂ u₂ =>
    wp_addi (imm := 1) (by decide) fun s₃ u₃ => CombH.wp_mul fun s₄ u₄ => wp_sub fun s₅ u₅ =>
    wp_li (imm := 2047) (by decide) fun s₆ u₆ => wp_addi (imm := 1025) (by decide) fun s₇ u₇ =>
    CombH.wp_mul fun s₈ u₈ => wp_add fun s₉ u₉ => WP.block_nil ⟨?_, ?_, ?_⟩
  · obtain e₂ : s₂.gpr .t5 = BitVec.ofNat 64 (fI J k) := by
      rw [u₂.gpr, u₁.gpr, u₁.other .s1 (by decide), h1, sltuF (by omega_using [hJ]) (by omega_using [hk, hJ])]; rfl
    obtain e₃ : s₃.gpr .t1 = BitVec.ofNat 64 (J + 1) := by
      rw [u₃.gpr, u₂.other .t1 (by decide), u₁.gpr, BitVec.ofNat_add_ofNat]
    obtain e₄ : s₄.gpr .t5 = BitVec.ofNat 64 (fI J k * (J + 1)) := by
      rw [u₄.gpr, u₃.other .t5 (by decide), e₂, e₃,
        CombH.bv_mul (by omega_using [hfi]) (by omega_using [hJ]) (by omega_using [hfm, hk, hJ])]
    obtain e₅ : s₅.gpr .t5 = BitVec.ofNat 64 (fC J k) := by
      rw [u₅.gpr, u₄.other .s1 (by decide), u₃.other .s1 (by decide), u₂.other .s1 (by decide),
        u₁.other .s1 (by decide), h1, e₄, CombH.bv_sub (by omega_using [hk, hJ]) hfm]; rfl
    rw [u₉.gpr, u₈.gpr, u₈.other .s4 (by decide), u₇.other .s4 (by decide), u₆.other .s4 (by decide),
      u₅.other .s4 (by decide), u₄.other .s4 (by decide), u₃.other .s4 (by decide), u₂.other .s4 (by decide),
      u₁.other .s4 (by decide), u₇.other .t5 (by decide), u₆.other .t5 (by decide), e₅, u₇.gpr, u₆.gpr,
      BitVec.ofNat_add_ofNat, CombH.bv_mul (by omega_using [hfc, hJ]) (by decide) (by omega_using [hfc, hJ]),
      Nat.mul_comm]
  · exact (u₁.rest (ws := [.t1, .t5, .a0]) (by decide)).trans ((u₂.rest (by decide)).trans
      ((u₃.rest (by decide)).trans ((u₄.rest (by decide)).trans ((u₅.rest (by decide)).trans
      ((u₆.rest (by decide)).trans ((u₇.rest (by decide)).trans ((u₈.rest (by decide)).trans
      (u₉.rest (by decide)))))))))
  · rw [u₉.mem, u₈.mem, u₇.mem, u₆.mem, u₅.mem, u₄.mem, u₃.mem, u₂.mem, u₁.mem]

/-- At counter `s1 = k` of the loop: what the rounds keep, and below `2 (J + 1)` the accumulator,
reduced, and where `Q k` holds `[fV B J k]P`, for `B` as the body's start holds it. -/
structure FInvR (C : Curve) (P : Point C) (tbl : List (List (Nat × Nat))) (J : Nat) (base T : Addr)
    (s₀ s : State) (B : Nat) (Q : Nat → Prop) (k : Nat) : Prop where
  ws : WsReg s base
  ctr : s.gpr .s1 = BitVec.ofNat 64 k
  keep : Kc s₀ s
  unch : Unch base roundW s₀.mem s.mem
  tab : TabS (sNw tbl J) (sWords C.p tbl) s base T
  bnd : k < 2 * (J + 1) → ∀ x ∈ [736, 784, 832, 1024], wordsVal s.mem base x 6 < C.p
  acc : k < 2 * (J + 1) → Q k → ZAtR C base s (zmul (fV B J k) P)

/-- The loop's comb at counter `s1 = k` (from `k - 1`'s): its entry, loaded at `k - 1 = 2 J + 1`,
else added to `[fV B J k]P`, neither `O` nor the entry where `Q (k - 1)` holds; then, at
`k - 1 = J + 1`, the doubling. -/
theorem stepF_ok {C : Curve} {F : Field} {P : Point C} {tbl : List (List (Nat × Nat))} {J : Nat}
    (h : SCfg C F P tbl J 6) {base T : Addr} {s₀ : State} (hP : SPre C base T s₀) {B : Nat}
    (hBs : bOfS s₀.mem base = B) {k : Nat} (hk1 : 1 ≤ k) (hk : k ≤ 2 * (J + 1)) {Q : Nat → Prop} {s : State}
    (hI : FInvR C P tbl J base T s₀ s B Q k) (hQJ : Q (J + 1)) (hQ : k < 2 * (J + 1) → Q (k - 1) → Q k)
    (hs : k < 2 * (J + 1) → Q (k - 1) → zmul (fV B J k) P ≠ .infinity ∧
      zmul (fV B J k) P ≠ zmul (hDig B 6 2 (fC J (k - 1)) (fI J (k - 1))) P) :
    WP isa (Impl.Ecdsa.RISCV64.CombS.Cfg.stepF (c6 F) 6 J) s fun s' => FInvR C P tbl J base T s₀ s' B Q (k - 1) := by
  have hn := hI.ws.nowrap
  have hb := h.bits
  have hJ1 := h.J1
  have hp0 : 0 < C.p := Nat.pos_of_ne_zero (NeZero.ne C.p)
  obtain hP0 := h.rows.onP
  obtain hJ : J + 1 < 2048 := by omega_using [hb]
  obtain hk' : k - 1 < 2 * (J + 1) := by omega_using [hk, hk1]
  obtain hfi := fI_lt J (k - 1)
  obtain hfc := fC_le hk'
  obtain uS : ∀ d, d + 48 ≤ 736 ∨ 1552 ≤ d → d + 48 ≤ 3712 →
      wordsVal s.mem base d 6 = wordsVal s₀.mem base d 6 := fun d h1 h2 =>
    hI.unch.wordsVal (by simp; omega_using [h1, h2]) (by omega_using [h2])
  obtain hB : wordsVal s.mem base 2272 7 = B := (hI.unch.wordsVal (by simp) (by omega_using [])).trans hBs
  rw [Impl.Ecdsa.RISCV64.CombS.Cfg.stepF]
  -- `s1 -= 1`, and the comb's first bit.
  refine WP.seq (wp_decCounter hk1 hI.ctr fun s₁ u₁ => ?_)
  refine WP.mono (combOf_ok hJ hk' u₁.gpr) fun s₄ ⟨p₄, r₄', m₄'⟩ => ?_
  obtain r₄ : Rest [.s1, .t3, .t1, .t2, .t0] s s₄ :=
    (u₁.rest (ws := [.s1, .t3, .t1, .t2, .t0]) (by decide)).trans (r₄'.mono (by decide))
  obtain m₄ : s₄.mem = s.mem := by rw [m₄', u₁.mem]
  obtain hw₄ := hI.ws.of_kc (Kc.of_rest r₄)
  obtain c₄ : s₄.gpr .s1 = BitVec.ofNat 64 (k - 1) := by rw [r₄'.gpr _ (by decide), u₁.gpr]
  obtain e4 : s₄.gpr .s4 = T := by
    rw [r₄.gpr _ (by decide), hI.keep.gpr _ (by decide) (by decide), hP.s4]
  obtain hT₄ : TabS (sNw tbl J) (sWords C.p tbl) s₄ base T := hI.tab.of_mem r₄.rd fun x _ => by rw [m₄]
  obtain hlen : (tbl.getD (fC J (k - 1)) []).length = 2 ^ (6 - 1) := by
    by_cases hc : fC J (k - 1) < J
    · rw [h.lenR _ hc]
    · rw [show fC J (k - 1) = J by omega_using [hc, hfc], h.lenT]
  -- The entry.
  refine WP.seq (WP.mono (entryS_ok F h.field h.k h.m (w := 6) (by decide) h.len h.lenR rfl hp0 h.plt hw₄
    (pos := 12 * fC J (k - 1) + fI J (k - 1)) (by omega_using [hfc, hfi, hb]) p₄ hT₄ (j := fC J (k - 1)) hfc hlen
    (fun s' h1 h2 => WP.mono (rowOf_ok hJ hk' (by rw [h1, c₄]))
      fun s'' ⟨a, r, m⟩ => ⟨by rw [a, h2, e4], r, m⟩)
    (B := B >>> (2 * (fC J (k - 1) * 6))) (c := 0) (i := fI J (k - 1)) (fun b _ => by
      rw [m₄, hB, Nat.testBit_shiftRight, show 2 * (fC J (k - 1) * 6) + (2 * 6 * 0 + fI J (k - 1) + b) =
        12 * fC J (k - 1) + fI J (k - 1) + b by omega_using []])
    (by rw [m₄, uS 208 (by omega_using []) (by omega_using []), hP.zero])) fun s₅ ⟨dx₅, dy₅, U₅, K₅⟩ => ?_)
  obtain hw₅ := hw₄.of_kp K₅
  generalize hE : combAt tbl (fC J (k - 1)) (hIdx (B >>> (2 * (fC J (k - 1) * 6))) 6 2 0 (fI J (k - 1))) = E
    at dx₅ dy₅
  obtain hEpt : Point.affine (tmv C 6 base s₅ 880) (tmv C 6 base s₅ 928) =
      zmul (hDig B 6 2 (fC J (k - 1)) (fI J (k - 1))) P := by
    simp only [tmv]
    rw [dx₅, dy₅, signed_entry h.unit E, ← hE, entF h.rows hfc]
  obtain U₁₅ : Unch base roundW s₀.mem s₅.mem :=
    (show Unch base roundW s₀.mem s₄.mem by rw [m₄]; exact hI.unch).trans U₅ |>.cover (by decide)
  obtain hT₅ := hT₄.of_unch K₅.rd (by decide) U₅
  obtain k₅ : Kc s₀ s₅ := (hI.keep.trans (Kc.of_rest r₄)).trans K₅.kc
  obtain c₅ : s₅.gpr .s1 = BitVec.ofNat 64 (k - 1) := by rw [K₅.gpr _ (by decide), c₄]
  -- The accumulator, loaded or added to.
  refine WP.seq (wp_li (imm := 2 * J + 1) (by omega_using [hb]) fun s₆ u₆ => WP.block_nil ?_)
  obtain r₆ : Rest [.t1] s₅ s₆ := u₆.rest (by decide)
  obtain hw₆ := hw₅.of_rest r₆
  obtain c₆ : s₆.gpr .s1 = BitVec.ofNat 64 (k - 1) := by rw [r₆.gpr _ (by decide), c₅]
  obtain dx₆ : wordsVal s₆.mem base 880 6 = wordsVal s₅.mem base 880 6 := by rw [u₆.mem]
  obtain dy₆ : wordsVal s₆.mem base 928 6 = wordsVal s₅.mem base 928 6 := by rw [u₆.mem]
  obtain hEpt₆ : Point.affine (tmv C 6 base s₆ 880) (tmv C 6 base s₆ 928) =
      zmul (hDig B 6 2 (fC J (k - 1)) (fI J (k - 1))) P := by
    simp only [tmv]; rw [dx₆, dy₆]; exact hEpt
  -- After the addition: the accumulator `[fV B J (k - 1)]P` before the doubling, at `k - 1 ≠ 2 J + 1`.
  let A1 : Int := if k - 1 = J + 1 then gPart B (sTs 6 J 6) 1 0 else fV B J (k - 1)
  obtain eA1 : k - 1 ≠ J + 1 → A1 = fV B J (k - 1) := fun hne => by simp only [A1, hne, ↓reduceIte]
  refine WP.seq (WP.mono (WP.ite (decide (k - 1 = 2 * J + 1))
    (Q := fun (s₇ : State) => WsReg s₇ base ∧ s₇.gpr .s1 = BitVec.ofNat 64 (k - 1) ∧ Kc s₀ s₇ ∧
      Unch base roundW s₀.mem s₇.mem ∧ TabS (sNw tbl J) (sWords C.p tbl) s₇ base T ∧
      (∀ x ∈ [736, 784, 832, 1024], wordsVal s₇.mem base x 6 < C.p) ∧
      (Q (k - 1) → ZAtR C base s₇ (zmul A1 P)))
    (by
      show some (s₆.gpr .s1 == s₆.gpr .t1) = _
      rw [c₆, u₆.gpr, beq_ofNatF (by omega_using [hk', hJ]) (by omega_using [hb])])
    (fun hfst => ?_) (fun hnf => ?_)) fun s₈ ⟨hw₈, c₈, k₈, U₈, hT₈, bnd₈, za₈⟩ => ?_)
  · -- Round `1`'s top comb: `R = (x, y, 1)`, `ZZZ = 1`.
    obtain hk2 : k - 1 = 2 * J + 1 := of_decide_eq_true hfst
    obtain hfJ : fC J (k - 1) = J := by unfold fC fI; rw [hk2]; simp only [show J < 2 * J + 1 by omega_using [hJ1], ↓reduceIte]; omega_using []
    obtain hfI : fI J (k - 1) = 1 := by unfold fI; rw [hk2]; simp only [show J < 2 * J + 1 by omega_using [hJ1], ↓reduceIte]
    rw [Impl.Ecdsa.RISCV64.CombS.Cfg.load, show (c6 F).n = 6 from rfl,
      (show (c6 F).sl RX = p384.sl RX from rfl).trans (show p384.sl RX = 736 from rfl),
      (show (c6 F).sl DX = p384.sl DX from rfl).trans (show p384.sl DX = 880 from rfl),
      (show (c6 F).sl RY = p384.sl RY from rfl).trans (show p384.sl RY = 784 from rfl),
      (show (c6 F).sl DY = p384.sl DY from rfl).trans (show p384.sl DY = 928 from rfl),
      (show (c6 F).sl RZ = p384.sl RZ from rfl).trans (show p384.sl RZ = 832 from rfl),
      (show (c6 F).sl ONEP = p384.sl ONEP from rfl).trans (show p384.sl ONEP = 304 from rfl),
      (show (c6 F).sl TX = p384.sl TX from rfl).trans (show p384.sl TX = 1024 from rfl), List.append_assoc,
      List.append_assoc]
    refine WP.block_append (WP.mono (copy_ok 6 hw₆ (o := 736) (a := 880) (by decide) (by decide) (by decide)
      (by decide) (by decide)) fun s₃ ⟨e₃, r₃, O₃⟩ => ?_)
    obtain hw₃ := hw₆.of_rest r₃
    refine WP.block_append (WP.mono (copy_ok 6 hw₃ (o := 784) (a := 928) (by decide) (by decide) (by decide)
      (by decide) (by decide)) fun s₄ ⟨e₄, r₄, O₄⟩ => ?_)
    obtain hw₄ := hw₃.of_rest r₄
    refine WP.block_append (WP.mono (copy_ok 6 hw₄ (o := 832) (a := 304) (by decide) (by decide) (by decide)
      (by decide) (by decide)) fun s₅' ⟨e₅, r₅, O₅⟩ => ?_)
    obtain hw₅' := hw₄.of_rest r₅
    refine WP.mono (copy_ok 6 hw₅' (o := 1024) (a := 304) (by decide) (by decide) (by decide)
      (by decide) (by decide)) fun s₇ ⟨e₇, r₇, O₇⟩ => ?_
    obtain U₇ : Unch base [(736, 48), (784, 48), (832, 48), (1024, 48)] s₆.mem s₇.mem :=
      ((O₃.unch.trans O₄.unch).trans O₅.unch).trans O₇.unch
    obtain one₆ : wordsVal s₆.mem base 304 6 = 2 ^ 384 % C.p := by
      rw [u₆.mem, U₅.wordsVal (by simp) (by omega_using []), m₄, uS 304 (by omega_using []) (by omega_using []),
        hP.one]
    obtain v512 : wordsVal s₇.mem base 736 6 = wordsVal s₆.mem base 880 6 := by
      rw [O₇.wordsVal (by omega_using []) (by omega_using []), O₅.wordsVal (by omega_using []) (by omega_using []),
        O₄.wordsVal (by omega_using []) (by omega_using []), e₃]
    obtain v544 : wordsVal s₇.mem base 784 6 = wordsVal s₆.mem base 928 6 := by
      rw [O₇.wordsVal (by omega_using []) (by omega_using []), O₅.wordsVal (by omega_using []) (by omega_using []), e₄,
        O₃.wordsVal (by omega_using []) (by omega_using [])]
    obtain v576 : wordsVal s₇.mem base 832 6 = 2 ^ 384 % C.p := by
      rw [O₇.wordsVal (by omega_using []) (by omega_using []), e₅, O₄.wordsVal (by omega_using []) (by omega_using []),
        O₃.wordsVal (by omega_using []) (by omega_using []), one₆]
    obtain v704 : wordsVal s₇.mem base 1024 6 = 2 ^ 384 % C.p := by
      rw [e₇, O₅.wordsVal (by omega_using []) (by omega_using []), O₄.wordsVal (by omega_using []) (by omega_using []),
        O₃.wordsVal (by omega_using []) (by omega_using []), one₆]
    obtain r₇ : Rest [.t0] s₆ s₇ := ((r₃.trans r₄).trans (r₅.trans r₇)).mono (by decide)
    obtain bnd₇ : ∀ x ∈ [736, 784, 832, 1024], wordsVal s₇.mem base x 6 < C.p := by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · rw [v512, dx₆, dx₅]; exact Nat.mod_lt _ hp0
      · rw [v544, dy₆, dy₅]; split <;> exact Nat.mod_lt _ hp0
      · rw [v576]; exact Nat.mod_lt _ hp0
      · rw [v704]; exact Nat.mod_lt _ hp0
    obtain U₆₇ : Unch base roundW s₀.mem s₇.mem :=
      ((show Unch base roundW s₀.mem s₆.mem by rw [u₆.mem]; exact U₁₅).trans U₇).cover (by decide)
    refine ⟨hw₆.of_rest r₇, by rw [r₇.gpr _ (by decide), c₆], (k₅.trans (Kc.of_rest r₆)).trans (Kc.of_rest r₇),
      U₆₇, (hT₅.of_mem r₆.rd fun x _ => by rw [u₆.mem]).of_unch r₇.rd (by decide) U₇, bnd₇, fun _ => ⟨bnd₇, ?_⟩⟩
    have eA : A1 = hDig B 6 2 (fC J (k - 1)) (fI J (k - 1)) := by
      simp only [A1, show k - 1 ≠ J + 1 by omega_using [hk2, hJ1], ↓reduceIte, fV,
        show J + 1 < k - 1 by omega_using [hk2, hJ1]]
      rw [hfJ, hfI, show k - 1 - (J + 1) = J by omega_using [hk2]]
      have g := gPart_stepF (B := B) (J := J) (i := 1) (j := J + 1) (by omega_using []) (Nat.le_refl _)
      rw [Nat.add_sub_cancel, show J + 1 = (sTs 6 J 6).length by rw [sTs_length], gPart_top, Int.zero_add] at g
      exact g
    rw [eA, ← hEpt₆]
    simp only [tmv]
    rw [v512, v544, v576, v704, show 2 ^ 384 % C.p = 1 * 2 ^ 384 % C.p by rw [Nat.one_mul], toM_one h.unit]
    exact InvZ.of_rep1 (rep_affine' h.law _ _)
  · -- Every other comb: added.
    obtain hk2 : k - 1 ≠ 2 * J + 1 := of_decide_eq_false hnf
    obtain hkk : k < 2 * (J + 1) := by omega_using [hk2, hk, hk1]
    obtain e₆ : ∀ x ∈ [736, 784, 832, 1024], wordsVal s₆.mem base x 6 = wordsVal s.mem base x 6 := by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rw [u₆.mem, ← m₄]
      rcases hx with rfl | rfl | rfl | rfl <;> exact U₅.wordsVal (by simp) (by omega_using [])
    refine WP.mono (zmaddR_ok h.law F h.field h.k h.m h.unit hw₆ (Q := Q (k - 1)) (A := zmul (fV B J k) P)
      (fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
        · rw [e₆ 736 (by simp)]; exact hI.bnd hkk _ (by simp)
        · rw [e₆ 784 (by simp)]; exact hI.bnd hkk _ (by simp)
        · rw [e₆ 832 (by simp)]; exact hI.bnd hkk _ (by simp)
        · rw [e₆ 1024 (by simp)]; exact hI.bnd hkk _ (by simp)
        · rw [dx₆, dx₅]; exact Nat.mod_lt _ hp0
        · rw [dy₆, dy₅]; split <;> exact Nat.mod_lt _ hp0)
      (fun hq => ⟨(hI.acc hkk (hQ hkk hq)).congr e₆, h.law.onCurve_zmul hP0 _,
        by rw [hEpt₆]; exact h.law.onCurve_zmul hP0 _, (hs hkk hq).1, by rw [hEpt₆]; exact (hs hkk hq).2⟩))
      fun s₇ ⟨K₇, U₇, bnd₇, za₇⟩ => ?_
    refine ⟨hw₆.of_kp K₇, by rw [K₇.gpr _ (by decide), c₆], (k₅.trans (Kc.of_rest r₆)).trans K₇.kc,
      ((show Unch base roundW s₀.mem s₆.mem by rw [u₆.mem]; exact U₁₅).trans U₇).cover (by decide),
      (hT₅.of_mem r₆.rd fun x _ => by rw [u₆.mem]).of_unch K₇.rd (by decide) U₇, bnd₇, fun hq => ?_⟩
    have z7 := za₇ hq
    rw [hEpt₆, h.law.add_zmul hP0] at z7
    have eA : fV B J k + hDig B 6 2 (fC J (k - 1)) (fI J (k - 1)) = A1 := by
      by_cases hr : J + 1 ≤ k - 1
      · -- Round `1`: comb `k - 1 - (J + 1)`.
        obtain hfI : fI J (k - 1) = 1 := by unfold fI; simp only [show J < k - 1 by omega_using [hr], ↓reduceIte]
        obtain hfC : fC J (k - 1) = k - 1 - (J + 1) := by unfold fC; rw [hfI, Nat.one_mul]
        have g := gPart_stepF (B := B) (J := J) (i := 1) (j := k - (J + 1)) (by omega_using [hr])
          (by omega_using [hk2, hkk])
        rw [show k - (J + 1) - 1 = k - 1 - (J + 1) by omega_using []] at g
        have eL : fV B J k = gPart B (sTs 6 J 6) 1 (k - (J + 1)) := by
          simp only [fV, show J + 1 < k by omega_using [hr], ↓reduceIte]
        have eR : A1 = gPart B (sTs 6 J 6) 1 (k - 1 - (J + 1)) := by
          by_cases he : k - 1 = J + 1
          · simp only [A1, he, ↓reduceIte, Nat.sub_self]
          · simp only [A1, he, ↓reduceIte, fV, show J + 1 < k - 1 by omega_using [he, hr]]
        rw [eL, eR, hfI, hfC, g]
      · -- Round `0`: comb `k - 1`.
        obtain hfI : fI J (k - 1) = 0 := by unfold fI; simp only [show ¬ J < k - 1 by omega_using [hr], ↓reduceIte]
        obtain hfC : fC J (k - 1) = k - 1 := by unfold fC; rw [hfI, Nat.zero_mul, Nat.sub_zero]
        have g := gPart_stepF (B := B) (J := J) (i := 0) (j := k) hk1 (by omega_using [hr])
        have eL : fV B J k = 2 * gPart B (sTs 6 J 6) 1 0 + gPart B (sTs 6 J 6) 0 k := by
          simp only [fV, show ¬ J + 1 < k by omega_using [hr], ↓reduceIte]
        have eR : A1 = 2 * gPart B (sTs 6 J 6) 1 0 + gPart B (sTs 6 J 6) 0 (k - 1) := by
          simp only [A1, show k - 1 ≠ J + 1 by omega_using [hr], ↓reduceIte, fV,
            show ¬ J + 1 < k - 1 by omega_using [hr]]
        rw [eL, eR, hfI, hfC, g, Int.add_assoc]
    rw [← eA]; exact z7
  -- The doubling, after round `1`.
  refine WP.seq (wp_li (imm := J + 1) (by omega_using [hJ]) fun s₉ u₉ => WP.block_nil ?_)
  obtain r₉ : Rest [.t1] s₈ s₉ := u₉.rest (by decide)
  obtain hw₉ := hw₈.of_rest r₉
  obtain c₉ : s₉.gpr .s1 = BitVec.ofNat 64 (k - 1) := by rw [r₉.gpr _ (by decide), c₈]
  obtain e₉ : ∀ x ∈ [736, 784, 832, 1024], wordsVal s₉.mem base x 6 = wordsVal s₈.mem base x 6 :=
    fun x _ => by rw [u₉.mem]
  obtain hT₉ : TabS (sNw tbl J) (sWords C.p tbl) s₉ base T := hT₈.of_mem r₉.rd fun x _ => by rw [u₉.mem]
  obtain U₉ : Unch base roundW s₀.mem s₉.mem := by rw [u₉.mem]; exact U₈
  obtain k₉ : Kc s₀ s₉ := k₈.trans (Kc.of_rest r₉)
  refine WP.ite (decide (k - 1 = J + 1)) (by
      show some (s₉.gpr .s1 == s₉.gpr .t1) = _
      rw [c₉, u₉.gpr, beq_ofNatF (by omega_using [hk', hJ]) (by omega_using [hJ])])
    (fun hd => ?_) (fun hnd => ?_)
  · obtain he : k - 1 = J + 1 := of_decide_eq_true hd
    obtain hq : Q (k - 1) := by rw [he]; exact hQJ
    obtain eA : A1 = gPart B (sTs 6 J 6) 1 0 := by simp only [A1, he, ↓reduceIte]
    obtain za₉ : ZAtR C base s₉ (zmul (gPart B (sTs 6 J 6) 1 0) P) := by rw [← eA]; exact (za₈ hq).congr e₉
    obtain uS₉ : ∀ d, d + 48 ≤ 736 → wordsVal s₉.mem base d 6 = wordsVal s₀.mem base d 6 := fun d h1 =>
      U₉.wordsVal (by simp; omega_using [h1]) (by omega_using [h1])
    refine WP.mono (zdblR_ok h.law F h.field h.k h.m h.unit hw₉ za₉ (h.law.onCurve_zmul hP0 _)
      (by simp only [tmv]; rw [uS₉ 352 (by omega_using [])]; exact hP.a)
      (by rw [uS₉ 352 (by omega_using [])]; exact hP.alt)) fun t ⟨Kt, Ut, zat⟩ => ?_
    rw [h.law.add_zmul hP0] at zat
    refine ⟨hw₉.of_kp Kt, by rw [Kt.gpr _ (by decide), c₉], k₉.trans Kt.kc, (U₉.trans Ut).cover (by decide),
      hT₉.of_unch Kt.rd (by decide) Ut, fun _ => zat.1, fun _ _ => ?_⟩
    have eV : fV B J (k - 1) = gPart B (sTs 6 J 6) 1 0 + gPart B (sTs 6 J 6) 1 0 := by
      simp only [fV, he, Nat.lt_irrefl, ↓reduceIte]
      rw [show J + 1 = (sTs 6 J 6).length by rw [sTs_length], gPart_top]
      omega_using []
    rw [eV]; exact zat
  · obtain he : k - 1 ≠ J + 1 := of_decide_eq_false hnd
    refine WP.block_nil ⟨hw₉, c₉, k₉, U₉, hT₉, fun _ x hx => by rw [e₉ x hx]; exact bnd₈ x hx, fun _ hq => ?_⟩
    rw [← eA1 he]
    exact (za₈ hq).congr e₉

end

section
open VG.Impl.Weierstrass VG.Proof.Weierstrass VG.Proof.Weierstrass.RISCV64
open VG.Spec.Weierstrass (Curve Fe Point)

/-- `bodyS_ok`, for a top comb of six teeth, the rounds one loop (`bodyF`). -/
theorem bodyF_ok {C : Curve} {F : Field} {P : Point C} {tbl : List (List (Nat × Nat))} {J : Nat}
    (h : SCfg C F P tbl J 6) (hS : SSafe C (2 * (6 * J + 6))) {s : State} {base T : Addr} (hw : WsReg s base)
    (h2 : s.gpr .s4 = T) (hT : TabS (sNw tbl J) (sWords C.p tbl) s base T) (hz : wordsVal s.mem base 208 6 = 0)
    (hone : wordsVal s.mem base 304 6 = 2 ^ 384 % C.p) (ha : tmv C 6 base s 352 = Fin.ofNat C.p C.a)
    (hap : wordsVal s.mem base 352 6 < C.p) {c0 : Nat} (hc0 : c0 + 2 ^ (64 * 6) ≤ 2 ^ (64 * 7)) :
    WP isa (Impl.Ecdsa.RISCV64.CombS.Cfg.bodyF (c6 F) 6 J c0) s fun s' =>
      Kc s s' ∧ Unch base bodyWS s.mem s'.mem ∧ TabS (sNw tbl J) (sWords C.p tbl) s' base T ∧
      (∀ x ∈ [736, 784, 832], wordsVal s'.mem base x 6 < C.p) ∧
      (¬ (C.n : Int) ∣ (2 * gPart (wordsVal s.mem base 1552 6 + c0) (sTs 6 J 6) 1 0 +
        gPart (wordsVal s.mem base 1552 6 + c0) (sTs 6 J 6) 0 1 - gDig (wordsVal s.mem base 1552 6 + c0) 0 6 0) →
      Rep C (tmv C 6 base s' 736) (tmv C 6 base s' 784) (tmv C 6 base s' 832)
        (zmul (2 * gPart (wordsVal s.mem base 1552 6 + c0) (sTs 6 J 6) 1 0 +
          gPart (wordsVal s.mem base 1552 6 + c0) (sTs 6 J 6) 0 0) P)) := by
  have hn := hw.nowrap
  have hJ1 := h.J1
  have hb := h.bits
  have hp0 : 0 < C.p := Nat.pos_of_ne_zero (NeZero.ne C.p)
  obtain hP0 := h.rows.onP
  obtain h2P := h.rows.dbl
  generalize hBd : wordsVal s.mem base 1552 6 + c0 = B
  generalize hL : (¬ (C.n : Int) ∣ (2 * gPart B (sTs 6 J 6) 1 0 + gPart B (sTs 6 J 6) 0 1 - gDig B 0 6 0)) = hl
  rw [Impl.Ecdsa.RISCV64.CombS.Cfg.bodyF]
  -- `B`.
  refine WP.seq (WP.mono (prepS_ok F hw hc0) fun s₁ ⟨hB₁, r₁, U₁⟩ => ?_)
  rw [hBd] at hB₁
  obtain hw₁ := hw.of_rest r₁
  obtain e₁ : ∀ d, d + 48 ≤ 880 ∨ 936 ≤ d → d + 48 ≤ 2272 ∨ 2328 ≤ d → d + 48 ≤ 4096 →
      wordsVal s₁.mem base d 6 = wordsVal s.mem base d 6 := fun d h1 h2 h3 =>
    U₁.wordsVal (by simp; omega_using [h1, h2]) (by omega_using [h3])
  obtain hP : SPre C base T s₁ := ⟨by rw [r₁.gpr _ (by decide), h2],
    by rw [e₁ 208 (by omega_using []) (by omega_using []) (by omega_using []), hz],
    by rw [e₁ 304 (by omega_using []) (by omega_using []) (by omega_using []), hone],
    by simp only [tmv]; rw [e₁ 352 (by omega_using []) (by omega_using []) (by omega_using [])]; exact ha,
    by rw [e₁ 352 (by omega_using []) (by omega_using []) (by omega_using [])]; exact hap⟩
  obtain hT₁ : TabS (sNw tbl J) (sWords C.p tbl) s₁ base T := hT.of_unch r₁.rd (by decide) U₁
  have hBs : bOfS s₁.mem base = B := hB₁
  -- The facts of the rounds.
  obtain hteeth := sTs_teeth (J := J) (w := 6) (w' := 6) (by decide) (by decide)
  obtain hn2 : 2 ^ ((sTs 6 J 6).sum + (sTs 6 J 6).sum) < 2 * C.n := by
    rw [sTs_sum, show 6 * J + 6 + (6 * J + 6) = 2 * (6 * J + 6) by omega_using []]
    exact hS.bound
  obtain hlen : 1 ≤ (sTs 6 J 6).length := by rw [sTs_length]; omega_using []
  -- The counter.
  refine WP.seq (wp_li (imm := 2 * (J + 1)) (by omega_using [hb]) fun s₂ u₂ => WP.block_nil ?_)
  obtain r₂ : Rest [.s1] s₁ s₂ := u₂.rest (by decide)
  obtain I₂ : FInvR C P tbl J base T s₁ s₂ B (fun k => k = 0 → hl) (2 * (J + 1)) :=
    ⟨hw₁.of_kc (Kc.of_rest r₂), u₂.gpr, Kc.of_rest r₂, by rw [u₂.mem]; exact Unch.refl _ _ _,
      hT₁.of_mem r₂.rd fun x _ => by rw [u₂.mem], fun h' => absurd h' (Nat.lt_irrefl _),
      fun h' => absurd h' (Nat.lt_irrefl _)⟩
  -- The loop.
  refine WP.seq (WP.mono (countLoop_ok (n := 2 * (J + 1))
    (Inv := fun k t => FInvR C P tbl J base T s₁ t B (fun k => k = 0 → hl) k) (fun _ _ hi' => hi'.ctr)
    (fun k t h1 h2 It => stepF_ok h hP hBs h1 h2 It (fun h0 => absurd h0 (by omega_using []))
      (fun _ _ h0 => absurd h0 (by omega_using [h1])) (fun hk hq => ?_))
    (fun t It => It) (by omega_using []) (by omega_using [hb]) I₂) fun s₃ I₃ => ?_)
  · -- The additions are exact.
    by_cases hr : J + 1 < k
    · -- Round `1`: comb `k - 1 - (J + 1)`, `gPart` from comb `k - (J + 1)`.
      obtain hfI : fI J (k - 1) = 1 := by unfold fI; simp only [show J < k - 1 by omega_using [hr], ↓reduceIte]
      obtain hfC : fC J (k - 1) = k - (J + 1) - 1 := by unfold fC; rw [hfI, Nat.one_mul]; omega_using []
      obtain ⟨n1, n2⟩ := gamb_r1 (B := B) hteeth (Nat.le_refl _) hn2 (j := k - (J + 1)) (by omega_using [hr])
        (by rw [sTs_length]; omega_using [hk])
      simp only [fV, hr, ↓reduceIte, hfI, hfC]
      refine ⟨zmul_ne_inf_of_ndvd h.law hP0 h2P hS n1, zmul_ne_of_ndvd h.law hP0 h2P hS ?_⟩
      rwa [sTs_start (by omega_using [hk]), sTs_getD6 (by omega_using [hk]), ← hDig_g] at n2
    · -- Round `0`: comb `k - 1`, `gPart` from comb `k`.
      obtain hfI : fI J (k - 1) = 0 := by unfold fI; simp only [show ¬ J < k - 1 by omega_using [hr], ↓reduceIte]
      obtain hfC : fC J (k - 1) = k - 1 := by unfold fC; rw [hfI, Nat.zero_mul, Nat.sub_zero]
      obtain ⟨n1, n2⟩ := gamb_r0 (B := B) hteeth hteeth hlen (.inl rfl) hn2 hS.odd (j := k) h1
        (by rw [sTs_length]; omega_using [hr])
      simp only [fV, hr, ↓reduceIte, hfI, hfC]
      refine ⟨zmul_ne_inf_of_ndvd h.law hP0 h2P hS n1, zmul_ne_of_ndvd h.law hP0 h2P hS ?_⟩
      by_cases hj : 2 ≤ k
      · obtain n2 := n2 hj
        rwa [sTs_start (by omega_using [hr]), sTs_getD6 (by omega_using [hr]), ← hDig_g] at n2
      · obtain rfl : k = 1 := by omega_using [hj, h1]
        rw [hDig_g, Nat.sub_self, Nat.zero_mul, hL]
        exact hq rfl
  -- Homogeneous coordinates, and `O`.
  refine WP.seq (WP.mono (ztohR_ok h.law F h.field h.k h.m h.unit I₃.ws (I₃.bnd (by omega_using []))
    (Q := hl) (A := zmul (2 * gPart B (sTs 6 J 6) 1 0 + gPart B (sTs 6 J 6) 0 0) P) (fun q => by
      have := I₃.acc (by omega_using []) (fun _ => q)
      simp only [fV, Nat.not_lt_zero, ↓reduceIte] at this
      exact this)) fun s₅ ⟨K₅, U₅, lt₅, R₅⟩ => ?_)
  obtain hw₅ := I₃.ws.of_kp K₅
  obtain U₁₅ : Unch base roundW s₁.mem s₅.mem := (I₃.unch.trans U₅).cover (by decide)
  obtain uS₅ : ∀ d, d + 48 ≤ 736 ∨ 1552 ≤ d → d + 48 ≤ 3712 →
      wordsVal s₅.mem base d 6 = wordsVal s₁.mem base d 6 := fun d h1 h2 =>
    U₁₅.wordsVal (by simp; omega_using [h1, h2]) (by omega_using [h2])
  refine WP.mono (zeroFixR_ok h.law h.unit hw₅ lt₅ (by rw [uS₅ 208 (by omega_using []) (by omega_using []), hP.zero])
    (by rw [uS₅ 304 (by omega_using []) (by omega_using []), hP.one]) R₅) fun s₆ ⟨r₆, U₆, lt₆, R₆⟩ => ?_
  exact ⟨((Kc.of_rest r₁).trans ((I₃.keep.trans K₅.kc).trans (Kc.of_rest r₆))),
    ((U₁.trans (U₁₅.trans U₆)).cover (by decide)),
    ((I₃.tab.of_unch K₅.rd (by decide) U₅).of_unch r₆.rd (by decide) U₆), lt₆, R₆⟩

end

/-! ## For the curves -/

section
open VG.Proof.Weierstrass

/-- The table's words: 8 for each entry. -/
theorem sWords_length {p J : Nat} {tbl : List (List (Nat × Nat))} (hl : tbl.length = J + 1)
    (hr : ∀ j < J, (tbl.getD j []).length = 32) : (sWords p tbl).length = sNw tbl J := by
  have ht : (tbl.take J).length = J := by simp only [List.length_take]; omega_using [hl]
  have tk : ∀ j' < J, (tbl.take J).getD j' [] = tbl.getD j' [] := fun j' hj' => by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hj', ↓reduceIte]
  have hW : sWords p tbl = Impl.Weierstrass.tcombWords 6 (2 ^ 384) p (tbl.take J) ++
      Impl.Weierstrass.tcombWords 6 (2 ^ 384) p [tbl.getD J []] := by
    conv => lhs; rw [take_getD_eqS (d := ([] : List (Nat × Nat))) hl]
    unfold sWords Impl.Weierstrass.tcombWords
    rw [List.flatMap_append]
  rw [hW, List.length_append]
  unfold Impl.Weierstrass.tcombWords
  rw [length_flatMap_uniform _ (32 * (2 * 6)) _ fun t ht' => by
      obtain ⟨j', hj', rfl⟩ := List.getElem_of_mem ht'
      rw [ht] at hj'
      have := hr j' hj'
      rw [← tk j' hj', List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega_using [hj', ht]),
        Option.getD_some] at this
      rw [length_flatMap_uniform _ (2 * 6) _ fun xy _ => tcombWords_entry_len 6 _ p xy, this],
    length_flatMap_uniform _ ((tbl.getD J []).length * (2 * 6)) _ fun t ht' => by
      rw [List.mem_singleton] at ht'
      subst ht'
      rw [length_flatMap_uniform _ (2 * 6) _ fun xy _ => tcombWords_entry_len 6 _ p xy], ht]
  simp only [List.length_singleton]
  unfold sNw
  omega_using []

/-- `c₀ + 2²⁵⁶ ≤ 2³²⁰`: `B` fits the five words at `KC`. -/
theorem sC0_fits (n : Nat) {w J w' : Nat} (hN : 2 * (w * J + w') ≤ 384) :
    Impl.Ecdsa.RISCV64.CombS.sC0 n w J w' + 2 ^ (64 * 6) ≤ 2 ^ (64 * 7) := by
  generalize hE : (447 : Nat) = E
  rw [show 64 * 6 = 384 from rfl, show 64 * 7 = E + 1 by omega_using [hE], Nat.pow_succ' (n := E)]
  obtain h1 : Impl.Ecdsa.RISCV64.CombS.sC0 n w J w' ≤ 2 ^ E := by
    unfold Impl.Ecdsa.RISCV64.CombS.sC0
    have := Nat.pow_le_pow_right (n := 2) (show 0 < 2 by decide) (show 2 * (w * J + w') ≤ E by omega_using [hN, hE])
    exact Nat.le_trans (Nat.div_le_self _ _) (Nat.le_trans (Nat.sub_le _ _) (Nat.le_trans (Nat.sub_le _ _) this))
  obtain h2 : 2 ^ 384 ≤ 2 ^ E := Nat.pow_le_pow_right (n := 2) (show 0 < 2 by decide) (by omega_using [hE])
  generalize 2 ^ E = X at h1 h2 ⊢
  omega_using [h1, h2]

end

end VG.Proof.Ecdsa.RISCV64.P384.CombS
