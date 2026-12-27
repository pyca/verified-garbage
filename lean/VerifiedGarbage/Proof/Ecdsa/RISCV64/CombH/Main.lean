module

public import VerifiedGarbage.Proof.Ecdsa.RISCV64.Comb.Main
public import VerifiedGarbage.Proof.Weierstrass.TCombWords
public import VerifiedGarbage.Proof.Weierstrass.Unch
import VerifiedGarbage.Proof.Framework.RISCV64.Exec
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Weierstrass.Words
public import VerifiedGarbage.Proof.Weierstrass.RISCV64.Fprog
public import VerifiedGarbage.Proof.Weierstrass.CombForm
public import VerifiedGarbage.Proof.Weierstrass.Booth
public import VerifiedGarbage.Proof.Weierstrass.Hamburg
public import VerifiedGarbage.Proof.Weierstrass.RISCV64.Ladder
import VerifiedGarbage.Proof.Framework.Apart
import VerifiedGarbage.Proof.Ecdh.RISCV64.Bytes
public import VerifiedGarbage.Impl.Ecdsa.RISCV64.Comb
public import VerifiedGarbage.Proof.Framework.RISCV64.Steps
public import VerifiedGarbage.Proof.Weierstrass.RISCV64.Copy
public import VerifiedGarbage.Proof.Framework.Mem

/-!
# Hamburg's comb on RISC-V: the proof, for four-word coordinates

The steps of `Impl/Ecdsa/RISCV64/Comb.lean`'s Hamburg comb (`CombH`) on
four-word coordinates, for any field `F` (`c4 F`: P-256's slots, with `F`'s
functions):

* The digit: from the counter `q`, its comb and bit (`pos_ok`:
  `c = hCmb nc q` in `t5`, `p = 14 c + hRnd nc q` in `t0`), the bits of `B`
  from `p` (`window_ok`: bit `b < 13` of `t6` is bit `p + b` of the five words
  at `KC`), and the digit (`digit_ok`: the entry's number in `t2`, the low
  teeth by Horner's rule or their complement in six bits, and the top tooth's
  mask, all ones for a clear top tooth, in `PT`'s first word); `teeth_eq`:
  the number is `hIdx` and the mask is that of `hTop`'s negation
  (`Proof/Weierstrass/Hamburg.lean`).

* The entry: the table of `J` rows, a row's address from the comb
  in `t5` (`row_ok`), its `2 n` quadwords by the shared scan
  (`Comb.scanWord_ok`, `scans_ok`), and `select_ok`: `D` the affine entry
  `hIdx` of comb `c` in round `i`, in Montgomery's form, with `Z = 1`, and the
  top tooth's mask in `PT`'s first word; `y = -y` by it (`negate_ok`), so that
  `D` represents the digit's point.

* The additions, by the curve's `CombForm` (`addF_ok`, `formN_rep`), and the
  doubling between the rounds (`dbl_ok`).

* A step (`step_ok`) takes `R` from `[hAcc j]P` to `[hAcc (j - 1)]P`, the
  combs added so far by Horner's rule over the rounds; the body (`body_ok`)
  sets `B = k + c₀` (`addWords_ok`, by `carry_step`) and runs the `2 nc` steps,
  which leave `[hHi B 7 2 nc 0]P`, which is `[k]G` (`hamb_rep`).
-/

@[expose] public section

namespace VG.Proof.Ecdsa.RISCV64.CombH

open VG VG.RISCV64 VG.RISCV64.Steps VG.Impl.Ecdsa.RISCV64 VG.Impl.Weierstrass.RISCV64 VG.Proof.Mont
open VG.Proof.Weierstrass.RISCV64 (maskOf WsReg copy_ok)
open VG.Proof.X25519.RISCV64 (Rest)
open VG.Proof.Weierstrass (Unch hIdx hTop combAt)
open VG.Proof.Ecdsa.RISCV64.Comb (entAddr RowOk selRegs montOf)
open VG.Impl.Ecdsa.RISCV64.Comb (maskReg treeRegs)

section
open VG VG.RISCV64 VG.RISCV64.Steps VG.Impl.Ecdsa.RISCV64 VG.Impl.Weierstrass.RISCV64 VG.Proof.Mont
open VG.Proof.Weierstrass.RISCV64 (maskOf WsReg sd_ws)
open VG.Proof.X25519.RISCV64 (Rest)
open VG.Proof.Weierstrass (hornerS hIdx hTop hLow hBitN)

/-- The round of step `q` (counted down from `2 nc`): `1` for `q ≥ nc`. -/
def hRnd (nc q : Nat) : Nat := if q < nc then 0 else 1

/-- The comb of step `q`: `q - nc` in round `1`. -/
def hCmb (nc q : Nat) : Nat := q - nc * hRnd nc q

theorem hCmb_lt {nc q : Nat} (hq : q < 2 * nc) : hCmb nc q < nc := by
  unfold hCmb hRnd; split <;> rename_i h <;> simp only [Nat.mul_zero, Nat.mul_one, Nat.sub_zero] <;>
    omega_using [hq, h]

theorem hRnd_le (nc q : Nat) : hRnd nc q ≤ 1 := by unfold hRnd; split <;> omega_using []

/-! ## The comb and the bit -/

section
variable {is : List Instr} {s : State} {Q : State → Prop}

theorem wp_mul {d n m : Reg}
    (k : ∀ s', Upd s s' d (s.gpr n * s.gpr m) → WP isa (.block is) s' Q) :
    WP isa (.block (.mul d n m :: is)) s Q :=
  WP.cons exec_mul (k _ (Upd.write _ _ _))

end

/-- A 64-bit value by its number. -/
theorem bv_of {x : BitVec 64} {v : Nat} (h : x.toNat = v) : x = BitVec.ofNat 64 v := by
  apply BitVec.eq_of_toNat_eq; rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (h ▸ x.isLt)]

theorem bv_mul {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : a * b < 2 ^ 64) :
    BitVec.ofNat 64 a * BitVec.ofNat 64 b = BitVec.ofNat 64 (a * b) := by
  apply bv_of
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb,
    Nat.mod_eq_of_lt h]

theorem bv_sub {a b : Nat} (ha : a < 2 ^ 64) (hb : b ≤ a) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply bv_of
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hb ha)]
  omega_using [ha, hb]

theorem bv_shl {a k : Nat} (h : a * 2 ^ k < 2 ^ 64) :
    BitVec.ofNat 64 a <<< k = BitVec.ofNat 64 (a * 2 ^ k) := by
  apply bv_of
  have ha : a < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right a (Nat.two_pow_pos k)) h
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.shiftLeft_eq, Nat.mod_eq_of_lt h]

/-- `t5 = c` and `t0 = 14 c + i` for step `q < 2 nc`. -/
theorem pos_ok {s : State} {nc q : Nat} (hnc : nc < 2048) (hq : q < 2 * nc) (h1 : s.gpr .s1 = BitVec.ofNat 64 q) :
    WP isa (.block (Impl.Ecdsa.RISCV64.CombH.Cfg.pos nc)) s fun s' =>
      s'.gpr .t5 = BitVec.ofNat 64 (hCmb nc q) ∧ s'.gpr .t0 = BitVec.ofNat 64 (14 * hCmb nc q + hRnd nc q) ∧
      Rest [.t0, .t1, .t2, .t5] s s' ∧ s'.mem = s.mem := by
  simp only [Impl.Ecdsa.RISCV64.CombH.Cfg.pos, liAt, hnc, ↓reduceIte, List.cons_append, List.nil_append]
  have hr := hRnd_le nc q
  have hcq : nc * hRnd nc q ≤ q := by
    unfold hRnd; split <;> rename_i h <;> simp only [Nat.mul_zero, Nat.mul_one] <;> omega_using [hq, h]
  have hc := hCmb_lt hq
  have hrn : nc * hRnd nc q ≤ nc := by
    have := Nat.mul_le_mul_left nc hr; rwa [Nat.mul_one] at this
  refine wp_li hnc fun s₁ u₁ => wp_sltu fun s₂ u₂ => Comb.wp_xori (by decide) fun s₃ u₃ => ?_
  refine wp_mul fun s₄ u₄ => wp_sub fun s₅ u₅ => wp_sll (by decide) fun s₆ u₆ => wp_sll (by decide) fun s₇ u₇ => ?_
  refine wp_sub fun s₈ u₈ => wp_add fun s₉ u₉ => WP.block_nil ?_
  obtain a1 : s₁.gpr .t0 = BitVec.ofNat 64 nc := u₁.gpr
  obtain q1 : s₁.gpr .s1 = BitVec.ofNat 64 q := by rw [u₁.other _ (by decide), h1]
  obtain a3 : s₃.gpr .t1 = BitVec.ofNat 64 (hRnd nc q) := by
    rw [u₃.gpr, u₂.gpr, q1, a1]
    have e : (BitVec.ofNat 64 q < BitVec.ofNat 64 nc) = (q < nc) := by
      rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [hq, hnc]),
        Nat.mod_eq_of_lt (by omega_using [hnc])]
    unfold hRnd
    by_cases h : q < nc
    · simp only [e, h, ↓reduceIte]; decide
    · simp only [e, h, ↓reduceIte]; decide
  obtain a0 : s₃.gpr .t0 = BitVec.ofNat 64 nc := by rw [u₃.other _ (by decide), u₂.other _ (by decide), a1]
  obtain q3 : s₃.gpr .s1 = BitVec.ofNat 64 q := by rw [u₃.other _ (by decide), u₂.other _ (by decide), q1]
  obtain a4 : s₄.gpr .t2 = BitVec.ofNat 64 (nc * hRnd nc q) := by
    rw [u₄.gpr, a3, a0, bv_mul (by omega_using [hr]) (by omega_using [hnc]) (by rw [Nat.mul_comm]; omega_using [hrn, hnc]),
      Nat.mul_comm]
  obtain a5 : s₅.gpr .t5 = BitVec.ofNat 64 (hCmb nc q) := by
    rw [u₅.gpr, a4, u₄.other _ (by decide), q3, bv_sub (by omega_using [hq, hnc]) hcq]; rfl
  obtain r5 : s₅.gpr .t1 = BitVec.ofNat 64 (hRnd nc q) := by rw [u₅.other _ (by decide), u₄.other _ (by decide), a3]
  obtain a6 : s₆.gpr .t0 = BitVec.ofNat 64 (16 * hCmb nc q) := by
    rw [u₆.gpr, a5, bv_shl (by omega_using [hc, hnc]), Nat.mul_comm]
  obtain c6 : s₆.gpr .t5 = BitVec.ofNat 64 (hCmb nc q) := by rw [u₆.other _ (by decide), a5]
  obtain a7 : s₇.gpr .t2 = BitVec.ofNat 64 (2 * hCmb nc q) := by
    rw [u₇.gpr, c6, bv_shl (by omega_using [hc, hnc]), Nat.mul_comm]
  obtain a8 : s₈.gpr .t0 = BitVec.ofNat 64 (14 * hCmb nc q) := by
    rw [u₈.gpr, a7, u₇.other _ (by decide), a6, bv_sub (by omega_using [hc, hnc]) (by omega_using [])]
    congr 1; omega_using []
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [u₉.other _ (by decide), u₈.other _ (by decide), u₇.other _ (by decide), c6]
  · rw [u₉.gpr, a8, u₈.other _ (by decide), u₇.other _ (by decide), u₆.other _ (by decide), r5,
      BitVec.ofNat_add_ofNat]
  · exact (u₁.rest (by decide)).trans ((u₂.rest (by decide)).trans ((u₃.rest (by decide)).trans
      ((u₄.rest (by decide)).trans ((u₅.rest (by decide)).trans ((u₆.rest (by decide)).trans
      ((u₇.rest (by decide)).trans ((u₈.rest (by decide)).trans (u₉.rest (by decide)))))))))
  · rw [u₉.mem, u₈.mem, u₇.mem, u₆.mem, u₅.mem, u₄.mem, u₃.mem, u₂.mem, u₁.mem]

/-! ## The window -/

/-- A bit of the funnel shift of `a` and `b` by `r`. -/
theorem funnel_bit (a b : BitVec 64) {r i : Nat} (hr : r < 64) (hi : i < 64) :
    ((a >>> r) ||| ((b <<< 1) <<< (63 - r))).getLsbD i =
      if r + i < 64 then a.getLsbD (r + i) else b.getLsbD (r + i - 64) := by
  rw [BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_shiftLeft]
  by_cases h : r + i < 64
  · have e1 : i - (63 - r) < 1 := by omega_using [h]
    obtain e0 : ¬ 64 ≤ i + r := by omega_using [h]
    simp [e0, e1, Nat.add_comm r i]
  · have e2 : ¬ i - (63 - r) < 1 := by omega_using [hr, h]
    obtain e3 : ¬ i < 63 - r := by omega_using [h]
    obtain e5 : i - (63 - r) < 64 := by omega_using [hi, hr]
    simp [h, e2, e3, e5, hi, BitVec.getLsbD_of_ge a (r + i) (by omega_using [h]),
      show i - (63 - r) - 1 = r + i - 64 by omega_using [hr]]

/-- The shift of the high word. -/
theorem shamt_eq' : ∀ a < 4, ∀ r < 64,
    (BitVec.ofNat 64 (64 * a + r) ^^^ BitVec.ofInt 64 63).toNat % 64 = 63 - r := by
  decide

theorem shamt_eq {p : Nat} (hp : p < 256) : (BitVec.ofNat 64 p ^^^ BitVec.ofInt 64 63).toNat % 64 = 63 - p % 64 := by
  have := shamt_eq' (p / 64) (by omega_using [hp]) (p % 64) (Nat.mod_lt _ (by decide))
  rwa [Nat.div_add_mod] at this

/-- Bit `b < 13` of `t6` is bit `p + b` of the five words at `KC`, for `p`
in `t0`. -/
theorem window_ok {s : State} {base : Addr} (hw : WsReg s base) {p : Nat} (hp : p < 256)
    (h0 : s.gpr .t0 = BitVec.ofNat 64 p) :
    WP isa (.block (Impl.Ecdsa.RISCV64.CombH.Cfg.window p256)) s fun s' =>
      (∀ b < 13, (s'.gpr .t6).getLsbD b = (wordsVal s.mem base 1536 5).testBit (p + b)) ∧
        Rest [.t1, .t2, .t3, .t4, .t6] s s' ∧ s'.mem = s.mem := by
  have hn := hw.nowrap
  have hal := hw.al
  obtain hq : p / 64 ≤ 3 := by omega_using [hp]
  rw [Impl.Ecdsa.RISCV64.CombH.Cfg.window, show p256.sl Comb.KC = 1536 from rfl]
  rw [VG.Proof.Weierstrass.RISCV64.ldAt_lo (by decide), VG.Proof.Weierstrass.RISCV64.ldAt_lo (by decide)]
  simp only [List.cons_append, List.nil_append]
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
  refine wp_ld (by omega_using []) (e₅ 1536) (alg _ (by omega_using []) (by omega_using [hq])) (inr _ (by omega_using [hq]))
    fun s₆ u₆ => ?_
  refine wp_ld (by omega_using []) (by rw [u₆.other .t1 (by decide)]; exact e₅ 1544) (alg _ (by omega_using [])
    (by omega_using [hq])) (by rw [u₆.rd, u₆.wr]; exact inr _ (by omega_using [hq])) fun s₇ u₇ => ?_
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
    rw [← VG.Proof.Weierstrass.RISCV64.testBit_wordsVal s.mem base 5 1536 (p + i) (by omega_using [hp, hi])]
    by_cases h : p % 64 + i < 64
    · simp only [h, ↓reduceIte]
      rw [show (p + i) / 64 = p / 64 by omega_using [h], show (p + i) % 64 = p % 64 + i by omega_using [h],
        ← BitVec.testBit_toNat]
    · simp only [h, ↓reduceIte]
      rw [show (p + i) / 64 = p / 64 + 1 by omega_using [hi, h],
        show (p + i) % 64 = p % 64 + i - 64 by omega_using [hi, h], ← BitVec.testBit_toNat,
        show 1536 + 8 * (p / 64 + 1) = 1544 + 8 * (p / 64) by omega_using []]
  · exact (r₅.mono (by decide)).trans ((u₆.rest (by decide)).trans ((u₇.rest (by decide)).trans
      ((u₈.rest (by decide)).trans ((u₉.rest (by decide)).trans ((u₁₀.rest (by decide)).trans
        ((u₁₁.rest (by decide)).trans (u₁₂.rest (by decide))))))))
  · rw [u₁₂.mem, u₁₁.mem, u₁₀.mem, u₉.mem, u₈.mem, u₇.mem, u₆.mem, m₅]

/-! ## The digit -/

/-- `t2` the bits `d, d + 2, …` of `t6`, by Horner's rule. -/
theorem horner_ok : ∀ (k d : Nat) {s : State}, d + 2 * k ≤ 64 →
    WP isa (.block (Impl.Ecdsa.RISCV64.CombH.horner d k)) s fun s' =>
      s'.gpr .t2 = BitVec.ofNat 64 (hornerS (fun q => ((s.gpr .t6).getLsbD q).toNat) 2 d k) ∧
      Rest [.t1, .t2] s s' ∧ s'.mem = s.mem
  | 0, d, s, _ => by
    rw [Impl.Ecdsa.RISCV64.CombH.horner]
    exact wp_li (imm := 0) (by decide) fun s' u => WP.block_nil ⟨u.gpr, u.rest (by decide), u.mem⟩
  | k + 1, d, s, hk => by
    rw [Impl.Ecdsa.RISCV64.CombH.horner]
    refine WP.block_append (WP.mono (horner_ok k (d + 2) (by omega_using [hk])) fun s₁ ⟨v₁, r₁, m₁⟩ => ?_)
    refine wp_srl (by omega_using [hk]) fun s₂ u₂ => wp_andi (by decide) fun s₃ u₃ => wp_add fun s₄ u₄ => ?_
    refine wp_add fun s₅ u₅ => WP.block_nil ⟨?_, ?_, ?_⟩
    · have hl := VG.Proof.Weierstrass.hornerS_lt (v := fun q => ((s.gpr .t6).getLsbD q).toNat)
        (fun _ => Bool.toNat_le _) 2 (d + 2) k
      have hk2 : 2 ^ k ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) (by omega_using [hk])
      rw [u₅.gpr, u₄.gpr, u₄.other .t1 (by decide), u₃.gpr, u₃.other .t2 (by decide), u₂.other .t2 (by decide), v₁,
        u₂.gpr, r₁.gpr .t6 (by decide), show BitVec.ofInt 64 1 = 1 from rfl,
        VG.Proof.Weierstrass.RISCV64.and1, BitVec.testBit_toNat]
      simp only [hornerS]
      apply BitVec.eq_of_toNat_eq
      generalize hornerS (fun q => ((s.gpr .t6).getLsbD q).toNat) 2 (d + 2) k = b at hl ⊢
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

/-- The entry's number from the low teeth and the top tooth's mask. -/
theorem idx_fact : ∀ l < 64, ∀ b : Bool,
    BitVec.ofNat 64 l ^^^ (maskOf (!b) >>> 58) = BitVec.ofNat 64 (if b then l else 63 - l) := by
  decide

theorem top_fact (b : Bool) : (if b then (1 : BitVec 64) else 0) - BitVec.ofNat 64 1 = maskOf (!b) := by
  cases b <;> decide

/-- The low teeth of the window `x`. -/
abbrev lowOf (x : BitVec 64) : Nat := hornerS (fun q => (x.getLsbD q).toNat) 2 0 6

/-- The digit of comb `c` in round `i` from the window at `p = 14 c + i`:
`hIdx` and `hTop`. -/
theorem teeth_eq {x : BitVec 64} {B c i : Nat} (hx : ∀ b < 13, x.getLsbD b = B.testBit (14 * c + i + b)) :
    (if x.getLsbD 12 then lowOf x else 63 - lowOf x) = hIdx B 7 2 c i ∧ x.getLsbD 12 = hTop B 7 2 c i := by
  have hl : lowOf x = hLow B 7 2 c i := by
    unfold lowOf hLow
    refine VG.Proof.Weierstrass.hornerS_congr fun j hj => ?_
    show (x.getLsbD (0 + j * 2)).toNat = hBitN B (c * 7 * 2 + i + j * 2)
    rw [hx _ (by omega_using [hj]), hBitN, show 14 * c + i + (0 + j * 2) = c * 7 * 2 + i + j * 2 by omega_using []]
  have ht : x.getLsbD 12 = hTop B 7 2 c i := by
    rw [hx 12 (by decide), hTop, show 14 * c + i + 12 = c * 7 * 2 + i + (7 - 1) * 2 by omega_using []]
  refine ⟨?_, ht⟩
  rw [hIdx, ← ht, ← hl]

/-! ## The accumulator -/

section
open VG.Proof.Weierstrass (hPartT hDig hHi hPartT_step hPartT_top hHi_step hHi_top hPartT_zero)

theorem ite_t {α : Type} {c : Prop} [Decidable c] (h : c) (a b : α) : (if c then a else b) = a := by
  simp only [h, ↓reduceIte]

theorem ite_f {α : Type} {c : Prop} [Decidable c] (h : ¬ c) (a b : α) : (if c then a else b) = b := by
  simp only [h, ↓reduceIte]

end

end

/-- A four-word curve's code, with the field `F`: P-256's slots. -/
abbrev c4 (F : Field) : Cfg := { p256 with FP := F }

/-! ## The negation -/

section

open VG.Proof.Weierstrass.RISCV64

/-- `y = -y` by the mask in `PT`'s first word. -/
theorem negate_ok (F : Field) (hF : FieldOk F) (hk : F.S.k = 4) {s : State} {base : Addr} (hw : WsReg s base)
    (hZ : wordsVal s.mem base 160 4 = 0) (hY : wordsVal s.mem base 640 4 < F.S.m) {c : Bool}
    (hPT : word s.mem base 1024 = maskOf c) :
    WP isa (Impl.Ecdsa.RISCV64.Comb.Cfg.negate (c4 F)) s fun s' =>
      wordsVal s'.mem base 640 4 = (if c then (0 + F.S.m - wordsVal s.mem base 640 4) % F.S.m
        else wordsVal s.mem base 640 4) ∧
      Unch base [(992, 32), (3840, 256), (640, 32)] s.mem s'.mem ∧ Kp s s' := by
  rw [show Impl.Ecdsa.RISCV64.Comb.Cfg.negate (c4 F) = .seq (subCall F (p256.sl ACC) (p256.sl ZERO) (p256.sl DY))
      (.block ([.load .d .a7 wb (p256.sl PT)] ++ sel p256.n (p256.sl DY) (p256.sl DY) (p256.sl ACC))) from rfl,
    show p256.sl ACC = 992 from rfl, show p256.sl ZERO = 160 from rfl, show p256.sl DY = 640 from rfl,
    show p256.sl PT = 1024 from rfl, show p256.n = 4 from rfl]
  have hn := hw.nowrap
  refine WP.seq (WP.mono (subCall_ok hF hw (o := 992) (a := 160) (b := 640)
    (by rw [hk]; decide) (by rw [hk]; decide) (by rw [hk]; decide) (by decide) (by decide) (by decide)
    (by rw [hk, hZ]; exact Nat.lt_of_le_of_lt (Nat.zero_le _) hY) (by rw [hk]; exact hY))
    fun s₁ ⟨K₁, v₁⟩ => ?_)
  rw [hk] at K₁ v₁
  generalize F.S.m = m at v₁ ⊢
  obtain hw₁ := hw.of_kp K₁.kp
  obtain U₁ : Unch base [(992, 32), (3840, 256)] s.mem s₁.mem := fun x hx => K₁.mem x hx
  rw [List.cons_append, List.nil_append]
  refine ld_ws hw₁ (d := 1024) (by decide) (by decide) fun s₂ u₂ => ?_
  obtain a7 : s₂.gpr .a7 = maskOf c := by
    rw [u₂.gpr, U₁.word (by simp) (by omega_using []), hPT]
  obtain hw₂ := hw₁.of_rest (u₂.rest (ws := [.a7]) (by decide))
  refine WP.mono (sel_ok c 4 hw₂ a7 (o := 640) (a := 640) (b := 992) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)) fun s₃ ⟨e₃, r₃, O₃⟩ => ⟨?_, ?_, ?_⟩
  · have hacc : wordsVal s₂.mem base 992 4 = (0 + m - wordsVal s.mem base 640 4) % m := by
      rw [u₂.mem]
      have : wordsVal s₁.mem base 992 4 = (wordsVal s.mem base 160 4 + m - wordsVal s.mem base 640 4) % m := v₁
      rw [hZ] at this
      exact this
    obtain hy : wordsVal s₂.mem base 640 4 = wordsVal s.mem base 640 4 := by
      rw [u₂.mem]; exact U₁.wordsVal (by simp) (by omega_using [])
    rw [e₃, hacc, hy]
  · have O₃' := O₃; rw [u₂.mem] at O₃'; exact U₁.trans O₃'.unch
  · exact K₁.kp.trans (Kp.of_rest ((u₂.rest (ws := [.a7]) (by decide)).mono (by decide) |>.trans
      (r₃.mono (by decide))) (ws := [.a7, .t0, .t1]) (by decide))

end

/-! ## A step -/

section

open VG.Impl.Weierstrass VG.Proof.Weierstrass VG.Proof.Weierstrass.RISCV64
open VG.Spec.Weierstrass (Curve Fe Point)

/-- `beq` of two registers holding numbers. -/
theorem eval_eq_ofNat (s : State) {a b : Reg} {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64)
    (ha : s.gpr a = BitVec.ofNat 64 x) (hb : s.gpr b = BitVec.ofNat 64 y) :
    isa.eval (.eq a b) s = some (decide (x = y)) := by
  show some (s.gpr a == s.gpr b) = _
  rw [ha, hb]
  congr 1
  by_cases h : x = y
  · subst h; simp
  · have : BitVec.ofNat 64 x ≠ BitVec.ofNat 64 y := fun e => h (by
      have := congrArg BitVec.toNat e
      rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this)
    simp [h, this]

/-- What the steps write. -/
abbrev stepW : List (Nat × Nat) := [(512, 544), (3840, 256)]

/-! ## `B = k + c₀` -/

/-- A word of the sum: `a + b` and the carry `c` in, its carry out at most one. -/
theorem carry_step (a b c : BitVec 64) (hc : c.toNat ≤ 1) :
    a.toNat + b.toNat + c.toNat = ((a + b) + c).toNat +
      2 ^ 64 * ((if a + b < b then (1 : BitVec 64) else 0) ||| (if (a + b) + c < c then 1 else 0)).toNat ∧
    ((if a + b < b then (1 : BitVec 64) else 0) ||| (if (a + b) + c < c then 1 else 0)).toNat ≤ 1 := by
  have ha := a.isLt
  have hb := b.isLt
  have e1 : (a + b).toNat = (a.toNat + b.toNat) % 2 ^ 64 := BitVec.toNat_add a b
  have e2 : ((a + b) + c).toNat = ((a + b).toNat + c.toNat) % 2 ^ 64 := BitVec.toNat_add _ c
  by_cases h1 : a + b < b <;> by_cases h2 : (a + b) + c < c <;>
    simp only [h1, h2, ↓reduceIte] <;> rw [BitVec.lt_def] at h1 h2 <;> refine ⟨?_, by decide⟩
  · rw [show ((1 : BitVec 64) ||| 1).toNat = 1 by decide]; omega_using [e1, e2, h1, h2, hc, ha, hb]
  · rw [show ((1 : BitVec 64) ||| 0).toNat = 1 by decide]; omega_using [e1, e2, h1, h2, hc, ha, hb]
  · rw [show ((0 : BitVec 64) ||| 1).toNat = 1 by decide]; omega_using [e1, e2, h1, h2, hc, ha, hb]
  · rw [show ((0 : BitVec 64) ||| 0).toNat = 0 by decide]; omega_using [e1, e2, h1, h2, hc, ha, hb]

/-- `k`'s words, but past its four. -/
abbrev kLow (m : Mem) (base : Addr) (j : Nat) : Nat := wordsVal m base 1056 (min j 4)

/-- `t0` = word `m` of `k`, zero past its four. -/
theorem loadK_ok {is : List Instr} {Q : State → Prop} {s : State} {base : Addr} (hw : WsReg s base) {m : Nat}
    (k : ∀ s', Rest [.t0] s s' → s'.mem = s.mem →
      (s'.gpr .t0).toNat = (if m < 4 then (word s.mem base (1056 + 8 * m)).toNat else 0) → WP isa (.block is) s' Q) :
    WP isa (.block ((if m < 4 then ldAt .t0 wb (1056 + 8 * m) else [.li .t0 0]) ++ is)) s Q := by
  by_cases h : m < 4
  · simp only [h, ↓reduceIte, VG.Proof.Weierstrass.RISCV64.ldAt_lo (show 1056 + 8 * m < 2048 by omega_using [h]),
      List.cons_append, List.nil_append]
    exact VG.Proof.Weierstrass.RISCV64.ld_ws hw (by omega_using [h]) (by omega_using []) fun s' u =>
      k s' (u.rest (by decide)) u.mem (by rw [u.gpr, ite_t h])
  · simp only [h, ↓reduceIte, List.cons_append, List.nil_append]
    exact wp_li (imm := 0) (by decide) fun s' u => k s' (u.rest (by decide)) u.mem (by rw [u.gpr, ite_f h]; rfl)

/-- Words `0 … m - 1` of `k + c₀`, for `c₀`'s at `DX`, to `KC`'s slot, with the
carry in `t3`. -/
theorem addWords_ok : ∀ (m : Nat), m ≤ 5 → ∀ {s : State} {base : Addr}, WsReg s base →
    WP isa (.block (Impl.Ecdsa.RISCV64.CombH.Cfg.addWords p256 m)) s fun s' =>
      wordsVal s'.mem base 1536 m + 2 ^ (64 * m) * (s'.gpr .t3).toNat =
        kLow s.mem base m + wordsVal s.mem base 608 m ∧
      (s'.gpr .t3).toNat ≤ 1 ∧ Rest [.t0, .t1, .t2, .t3, .t4] s s' ∧ Outside base 1536 (8 * m) s.mem s'.mem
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
    rw [Impl.Ecdsa.RISCV64.CombH.Cfg.addWord, show p256.n = 4 from rfl, show p256.sl K = 1056 from rfl,
      show p256.sl DX = 608 from rfl, show p256.sl Comb.KC = 1536 from rfl,
      VG.Proof.Weierstrass.RISCV64.ldAt_lo (show 608 + 8 * m < 2048 by omega_using [hm]),
      VG.Proof.Weierstrass.RISCV64.sdAt_lo (show 1536 + 8 * m < 2048 by omega_using [hm])]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    refine loadK_ok hw₁ fun s₂ r₂ m₂ k₂ => ?_
    obtain hw₂ := hw₁.of_rest r₂
    refine VG.Proof.Weierstrass.RISCV64.ld_ws hw₂ (d := 608 + 8 * m) (by omega_using [hm]) (by omega_using [])
      fun s₃ u₃ => ?_
    refine wp_add fun s₄ u₄ => wp_sltu fun s₅ u₅ => wp_add fun s₆ u₆ => wp_sltu fun s₇ u₇ => ?_
    refine wp_or fun s₈ u₈ => ?_
    obtain hw₈ : WsReg s₈ base := hw₂.of_rest ((u₃.rest (ws := [.t0, .t1, .t2, .t3, .t4]) (by decide)).trans
      ((u₄.rest (by decide)).trans ((u₅.rest (by decide)).trans ((u₆.rest (by decide)).trans
      ((u₇.rest (by decide)).trans (u₈.rest (by decide)))))))
    refine VG.Proof.Weierstrass.RISCV64.sd_ws hw₈ (d := 1536 + 8 * m) (by omega_using [hm]) (by omega_using [])
      fun s₉ u₉ => WP.block_nil ?_
    -- The values.
    have a0 : s₃.gpr .t0 = s₂.gpr .t0 := u₃.other _ (by decide)
    have a1 : s₃.gpr .t1 = word s₂.mem base (608 + 8 * m) := u₃.gpr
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
    obtain O₉ : Outside base (1536 + 8 * m) 8 s₈.mem s₉.mem := by
      rw [u₉.mem]; exact writeW_outside _ _ _ (by omega_using [hm])
    -- The words of `k` and of `c₀`, as they were.
    obtain O₁' : ∀ d, d + 8 ≤ 1536 → word s₁.mem base d = word s.mem base d := fun d hd =>
      O₁.word (by omega_using [hd]) (by omega_using [hd])
    have kw : (s₃.gpr .t0).toNat = (if m < 4 then (word s.mem base (1056 + 8 * m)).toNat else 0) := by
      rw [a0, k₂, O₁' _ (by omega_using [hm])]
    have dw : (s₃.gpr .t1).toNat = (word s.mem base (608 + 8 * m)).toNat := by
      rw [a1, m₂, O₁' _ (by omega_using [hm])]
    have kL : kLow s.mem base (m + 1) = kLow s.mem base m +
        2 ^ (64 * m) * (if m < 4 then (word s.mem base (1056 + 8 * m)).toNat else 0) := by
      simp only [kLow]
      by_cases h4 : m < 4
      · rw [show min (m + 1) 4 = m + 1 by omega_using [h4], show min m 4 = m by omega_using [h4],
          wordsVal_succ_top]
        simp only [h4, ↓reduceIte]
      · rw [show min (m + 1) 4 = 4 by omega_using [h4], show min m 4 = 4 by omega_using [h4, hm]]
        simp only [h4, ↓reduceIte, Nat.mul_zero, Nat.add_zero]
    have dL : wordsVal s.mem base 608 (m + 1) = wordsVal s.mem base 608 m +
        2 ^ (64 * m) * (word s.mem base (608 + 8 * m)).toNat := wordsVal_succ_top _ _ _ _
    have vL : wordsVal s₉.mem base 1536 (m + 1) = wordsVal s₁.mem base 1536 m +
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

/-! ## The body -/

/-- What the body writes. -/
abbrev bodyW : List (Nat × Nat) := [(1536, 40), (512, 544), (3840, 256)]

/-- `n ≤ 2^N` from `n < 2^b`, `b ≤ N`, without evaluating `2^N`. -/
theorem le_two_pow {n b N : Nat} (hn : n < 2 ^ b) (hb : b ≤ N) : n ≤ 2 ^ N :=
  Nat.le_trans (Nat.le_of_lt hn) (Nat.pow_le_pow_right (by decide) hb)

end

end VG.Proof.Ecdsa.RISCV64.CombH
