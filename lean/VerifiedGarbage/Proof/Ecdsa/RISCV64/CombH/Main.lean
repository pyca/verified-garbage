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

* The entry: the table of `J` rows (`TabH`), a row's address from the comb
  in `t5` (`row_ok`), its `2 n` quadwords by the shared scan
  (`Comb.scanWord_ok`, `scans_ok`), and `select_ok`: `D` the affine entry
  `hIdx` of comb `c` in round `i`, in Montgomery's form, with `Z = 1`, and the
  top tooth's mask in `PT`'s first word; `y = -y` by it (`negate_ok`), so that
  `D` represents the digit's point (`entryH_rep`).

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

/-- The digit of the window in `t6`: the entry's number in `t2`, the top
tooth's mask in `PT`'s first word. -/
theorem digit_ok {s : State} {base : Addr} (hw : WsReg s base) :
    WP isa (.block (Impl.Ecdsa.RISCV64.CombH.Cfg.digit p256)) s fun s' =>
      s'.gpr .t2 = BitVec.ofNat 64 (if (s.gpr .t6).getLsbD 12 then lowOf (s.gpr .t6) else 63 - lowOf (s.gpr .t6)) ∧
      word s'.mem base 1024 = maskOf (!(s.gpr .t6).getLsbD 12) ∧
      Outside base 1024 8 s.mem s'.mem ∧ Rest [.t1, .t2, .t3, .t4] s s' := by
  have hn := hw.nowrap
  rw [Impl.Ecdsa.RISCV64.CombH.Cfg.digit, show p256.sl PT = 1024 from rfl,
    VG.Proof.Weierstrass.RISCV64.sdAt_lo (by decide)]
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  refine WP.block_append (WP.mono (horner_ok 6 0 (by decide)) fun s₁ ⟨v₁, r₁, m₁⟩ => ?_)
  refine wp_srl (by decide) fun s₂ u₂ => wp_andi (by decide) fun s₃ u₃ => wp_subi (imm := 1) (by decide) fun s₄ u₄ => ?_
  obtain hw₄ : WsReg s₄ base := hw.of_rest (((r₁.mono (ws' := [.t1, .t2, .t3]) (by decide)).trans
    ((u₂.rest (ws := [.t1, .t2, .t3]) (by decide)).trans ((u₃.rest (by decide)).trans (u₄.rest (by decide))))))
  obtain a4 : s₄.gpr .t3 = maskOf (!(s.gpr .t6).getLsbD 12) := by
    rw [u₄.gpr, u₃.gpr, u₂.gpr, r₁.gpr .t6 (by decide), show BitVec.ofInt 64 1 = 1 from rfl,
      VG.Proof.Weierstrass.RISCV64.and1, ← BitVec.testBit_toNat, top_fact]
  refine sd_ws hw₄ (d := 1024) (by decide) (by decide) fun s₅ u₅ => ?_
  refine wp_srl (by decide) fun s₆ u₆ => wp_xor fun s₇ u₇ => WP.block_nil ⟨?_, ?_, ?_, ?_⟩
  · have hl : lowOf (s.gpr .t6) < 64 :=
      VG.Proof.Weierstrass.hornerS_lt (fun _ => Bool.toNat_le _) 2 0 6
    rw [u₇.gpr, u₆.gpr, u₆.other .t2 (by decide), u₅.gpr, a4, u₄.other .t2 (by decide),
      u₃.other .t2 (by decide), u₂.other .t2 (by decide), v₁]
    exact idx_fact _ hl _
  · rw [u₇.mem, u₆.mem, u₅.mem, word_writeW_self, a4]
  · rw [u₇.mem, u₆.mem, u₅.mem, u₄.mem, u₃.mem, u₂.mem, m₁]; exact writeW_outside _ _ _ (by omega_using [])
  · exact (r₁.mono (by decide)).trans ((u₂.rest (by decide)).trans ((u₃.rest (by decide)).trans
      ((u₄.rest (by decide)).trans (((u₅.rest []).mono (by decide)).trans ((u₆.rest (by decide)).trans (u₇.rest (by decide)))))))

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

/-- What `R` stands for with `j` steps left (as a multiple of `P`): the
combs of round 1 from `j - nc` on, then, from `j < nc`, twice round 1 and the
combs of round 0 from `j` on. -/
def hAcc (B nc j : Nat) : Int :=
  if nc ≤ j then hPartT B 7 2 nc 1 (j - nc) else 2 * hPartT B 7 2 nc 1 0 + hPartT B 7 2 nc 0 j

/-- What `R` stands for before the addition of step `q`. -/
def hBefore (B nc q : Nat) : Int :=
  if nc ≤ q then hPartT B 7 2 nc 1 (q + 1 - nc) else 2 * hPartT B 7 2 nc 1 0 + hPartT B 7 2 nc 0 (q + 1)

/-- No doubling: the accumulator is what the addition starts from. -/
theorem hAcc_before {B nc j : Nat} (h1 : 1 ≤ j) (hne : j ≠ nc) : hAcc B nc j = hBefore B nc (j - 1) := by
  unfold hAcc hBefore
  by_cases h : nc ≤ j
  · rw [ite_t h, ite_t (show nc ≤ j - 1 by omega_using [h, hne]), show j - 1 + 1 - nc = j - nc by omega_using [h1]]
  · rw [ite_f h, ite_f (show ¬ nc ≤ j - 1 by omega_using [h]), show j - 1 + 1 = j by omega_using [h1]]

/-- The doubling between the rounds. -/
theorem hAcc_dbl {B nc : Nat} (h1 : 1 ≤ nc) : 2 * hAcc B nc nc = hBefore B nc (nc - 1) := by
  unfold hAcc hBefore
  rw [ite_t (Nat.le_refl _), ite_f (show ¬ nc ≤ nc - 1 by omega_using [h1]),
    show nc - 1 + 1 = nc by omega_using [h1], hPartT_top, Nat.sub_self]
  omega_using []

/-- The addition of step `q`'s digit. -/
theorem hBefore_add {B nc q : Nat} (hq : q < 2 * nc) :
    hBefore B nc q + hDig B 7 2 (hCmb nc q) (hRnd nc q) = hAcc B nc q := by
  unfold hBefore hAcc hCmb hRnd
  by_cases h : nc ≤ q
  · rw [ite_t h, ite_t h, ite_f (show ¬ q < nc by omega_using [h]), Nat.mul_one]
    have e := hPartT_step (B := B) (t := 7) (s := 2) (nc := nc) (i := 1) (j := q + 1 - nc)
      (by omega_using [h]) (by omega_using [hq])
    rw [show q + 1 - nc - 1 = q - nc by omega_using [h]] at e
    omega_using [e]
  · rw [ite_f h, ite_f h, ite_t (show q < nc by omega_using [h]), Nat.mul_zero, Nat.sub_zero]
    have e := hPartT_step (B := B) (t := 7) (s := 2) (nc := nc) (i := 0) (j := q + 1)
      (by omega_using []) (by omega_using [h])
    rw [Nat.add_sub_cancel] at e
    omega_using [e]

/-- The first step's digit. -/
theorem hAcc_first {B nc : Nat} (h1 : 1 ≤ nc) :
    hDig B 7 2 (hCmb nc (2 * nc - 1)) (hRnd nc (2 * nc - 1)) = hAcc B nc (2 * nc - 1) := by
  have e := hBefore_add (B := B) (nc := nc) (q := 2 * nc - 1) (by omega_using [h1])
  unfold hBefore at e
  rw [ite_t (show nc ≤ 2 * nc - 1 by omega_using [h1]), show 2 * nc - 1 + 1 - nc = nc by omega_using [h1],
    hPartT_top] at e
  omega_using [e]

/-- All the steps: both rounds. -/
theorem hAcc_zero (B nc : Nat) (h1 : 1 ≤ nc) : hAcc B nc 0 = hHi B 7 2 nc 0 := by
  unfold hAcc
  rw [ite_f (show ¬ nc ≤ 0 by omega_using [h1]), hHi_step (by decide), hHi_step (by decide),
    hHi_top, hPartT_zero, hPartT_zero, show (0 + 1 : Nat) = 1 from rfl]
  omega_using []

end

end

/-- A four-word curve's code, with the field `F`: P-256's slots. -/
abbrev c4 (F : Field) : Cfg := { p256 with FP := F }

/-! ## The table -/

/-- What the comb needs of the table of `J` rows of words `words` at `T`,
for the working space at `base`. -/
structure TabH (J : Nat) (words : List (BitVec 64)) (s : State) (base T : Addr) : Prop where
  held : ∀ i < 512 * J, s.mem.readW (T + BitVec.ofNat 64 (8 * i)) 64 = words.getD i 0
  al : T.toNat % 64 = 0
  rd : (⟨T, 4096 * J⟩ : Region) ∈ s.rd
  fit : T.toNat + 4096 * J ≤ 2 ^ 64
  far : ∀ d < 4096 * J, 8192 ≤ ofs base (T + BitVec.ofNat 64 d)

/-- Memory changed only in the working space keeps the table. -/
theorem TabH.of_mem {J words} {s s' : State} {base T : Addr} (h : TabH J words s base T) (hrd : s'.rd = s.rd)
    (hm : ∀ x, 8192 ≤ ofs base x → s'.mem x = s.mem x) : TabH J words s' base T where
  held i hi := by
    rw [← h.held i hi]
    refine Mem.readW_congr fun b hb => hm _ ?_
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
    exact h.far _ (by omega_using [hi, hb])
  al := h.al
  rd := hrd ▸ h.rd
  fit := h.fit
  far := h.far

theorem TabH.of_outside {J words} {s s' : State} {base T : Addr} (h : TabH J words s base T) (hrd : s'.rd = s.rd)
    {o n : Nat} (hon : o + n ≤ 8192) (ho : Outside base o n s.mem s'.mem) : TabH J words s' base T :=
  h.of_mem hrd fun x hx => ho x (.inr (by omega_using [hon, hx]))

/-- Memory but the working space keeps the table. -/
theorem TabH.of_unch {J words} {s s' : State} {base T : Addr} (h : TabH J words s base T) (hrd : s'.rd = s.rd)
    {W : List (Nat × Nat)} (hW : ∀ w ∈ W, w.1 + w.2 ≤ 8192) (hu : Unch base W s.mem s'.mem) :
    TabH J words s' base T :=
  h.of_mem hrd fun x hx => hu.far fun w hw => by have := hW w hw; omega_using [hx, this]

/-- The address of quadword `q` of entry `e` of row `j`. -/
theorem entAddr_row (T : Addr) (j q e : Nat) :
    entAddr (T + BitVec.ofNat 64 (4096 * j)) q e = T + BitVec.ofNat 64 (8 * (j * (64 * (2 * 4)) + e * (2 * 4) + q)) := by
  rw [entAddr, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  congr 2
  omega_using []

/-- What the scan of row `j` needs. -/
theorem rowOk_of_tab {J words} {s : State} {base T : Addr} (h : TabH J words s base T) {j q : Nat} (hj : j < J)
    (hq : q < 8) (h0 : s.gpr .a0 = T + BitVec.ofNat 64 (4096 * j))
    (h7 : s.gpr .a7 = s.gpr .a0 + BitVec.ofNat 64 2048) : RowOk s q where
  a7 := h7
  ent e he := by
    rw [h0, entAddr_row]
    obtain hd : 8 * (j * (64 * (2 * 4)) + e * (2 * 4) + q) + 8 ≤ 4096 * J := by omega_using [hj, hq, he]
    have hf := h.fit
    refine ⟨?_, ⟨_, List.mem_append_left _ h.rd, Offset.contains_base T hd (by omega_using [hd, hf])⟩⟩
    obtain e : (T + BitVec.ofNat 64 (8 * (j * (64 * (2 * 4)) + e * (2 * 4) + q))).toNat =
        T.toNat + 8 * (j * (64 * (2 * 4)) + e * (2 * 4) + q) := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 8 * (j * (64 * (2 * 4)) + e * (2 * 4) + q) <
        2 ^ 64 by omega_using [hd, hf]), Nat.mod_eq_of_lt (by omega_using [hd, hf])]
    have := h.al
    rw [e]
    omega_using [this]

/-- The `2 n` quadwords of entry `t % 64` of row `j` to `D`. -/
theorem scans_ok {J words} {base T : Addr} {j t : Nat} (hj : j < J) : ∀ n ≤ 8, ∀ {s : State}, WsReg s base →
    TabH J words s base T →
    s.gpr .a0 = T + BitVec.ofNat 64 (4096 * j) → s.gpr .a7 = s.gpr .a0 + BitVec.ofNat 64 2048 →
    (∀ c < 6, s.gpr (maskReg c) = maskOf (t.testBit c)) →
    WP isa (.block ((List.range n).flatMap (Impl.Ecdsa.RISCV64.Comb.Cfg.scanWord p256))) s fun s' =>
      (∀ q < n, word s'.mem base (608 + 8 * q) = s.mem.readW (entAddr (s.gpr .a0) q (t % 64)) 64) ∧
      Outside base 608 (8 * n) s.mem s'.mem ∧ Keep treeRegs s s'
  | 0, _, s, _, _, _, _, _ => WP.block_nil ⟨fun q hq => absurd hq (by omega_using []), Outside.refl _ _ _ _, Keep.refl _ _⟩
  | n + 1, hn, s, hw, hT, h0, h7, hm => by
    have hnw := hw.nowrap
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    refine WP.block_append (WP.mono (scans_ok hj n (by omega_using [hn]) hw hT h0 h7 hm) fun s₁ ⟨v₁, O₁, k₁⟩ => ?_)
    obtain ne : ∀ r ∈ [Reg.s0, .a0, .a7, .a1, .a2, .a3, .a4, .a5, .a6], r ∉ treeRegs := by decide
    obtain e0 : s₁.gpr .a0 = s.gpr .a0 := k₁.gpr (ne _ (by simp))
    obtain e7 : s₁.gpr .a7 = s.gpr .a7 := k₁.gpr (ne _ (by simp))
    obtain hw₁ : WsReg s₁ base := ⟨by rw [k₁.gpr (ne _ (by simp)), hw.s0], by rw [k₁.2.2]; exact hw.wr, hw.nowrap, hw.al⟩
    obtain hT₁ : TabH J words s₁ base T := hT.of_outside k₁.2.1 (by omega_using [hn]) O₁
    obtain hm₁ : ∀ c < 6, s₁.gpr (maskReg c) = maskOf (t.testBit c) := fun c hc => by
      rw [k₁.gpr (by
        have : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 := by omega_using [hc]
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)]
      exact hm c hc
    refine WP.mono (Comb.scanWord_ok hw₁ (q := n) (by omega_using [hn]) hm₁
      (rowOk_of_tab hT₁ hj (by omega_using [hn]) (by rw [e0, h0]) (by rw [e7, e0, h7]))) fun s₂ ⟨m₂, k₂⟩ => ?_
    rw [show p256.sl DX = 608 from rfl, e0] at m₂
    obtain hr : s₁.mem.readW (entAddr (s.gpr .a0) n (t % 64)) 64 = s.mem.readW (entAddr (s.gpr .a0) n (t % 64)) 64 := by
      refine Mem.readW_congr fun b hb => O₁ _ (.inr ?_)
      rw [h0, entAddr_row, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
      have := hT.far (8 * (j * (64 * (2 * 4)) + t % 64 * (2 * 4) + n) + b) (by
        have := Nat.mod_lt t (show 64 > 0 by decide); omega_using [hj, hn, hb, this])
      omega
    obtain O₂ : Outside base (608 + 8 * n) 8 s₁.mem s₂.mem := by rw [m₂]; exact writeW_outside _ _ _ (by omega_using [hn])
    refine ⟨fun q hq => ?_, ?_, k₁.trans k₂ |>.mono (by simp [treeRegs])⟩
    · by_cases hqn : q < n
      · rw [O₂.word (by omega_using [hqn]) (by omega_using [hn, hq]), v₁ q hqn]
      · obtain rfl : q = n := by omega_using [hq, hqn]
        rw [m₂, word_writeW_self, hr]
    · exact (O₁.mono (Nat.le_refl _) (by omega_using [])).trans (O₂.mono (by omega_using []) (by omega_using []))

/-- Quadword `q` of entry `e` of row `j` of a table of `J` rows of 64
entries: the words of `x`, then of `y`, in Montgomery's form. -/
theorem entry_word {J p : Nat} {comb : List (List (Nat × Nat))} (hl : comb.length = J)
    (hh : ∀ j < J, (comb.getD j []).length = 64) {s : State} {base T : Addr}
    (hT : TabH J (Impl.Weierstrass.tcombWords 4 (2 ^ 256) p comb) s base T) {j e q : Nat} (hj : j < J) (he : e < 64)
    (hq : q < 8) :
    s.mem.readW (entAddr (T + BitVec.ofNat 64 (4096 * j)) q e) 64 =
      if q < 4 then Impl.Weierstrass.wordOf (montOf p (combAt comb j e).1) q
      else Impl.Weierstrass.wordOf (montOf p (combAt comb j e).2) (q - 4) := by
  rw [entAddr_row, hT.held _ (by omega_using [hj, he, hq])]
  exact Proof.Weierstrass.tcombWords_getD hl hh hj he hq

/-- The row: `a0 = s4 + 4096 c` for `c` in `t5`, `a7 = a0 + 2048`. -/
theorem row_ok {s : State} {c : Nat} (hc : c < 2 ^ 32) (h5 : s.gpr .t5 = BitVec.ofNat 64 c) :
    WP isa (.block (Impl.Ecdsa.RISCV64.CombH.Cfg.row p256)) s fun s' =>
      s'.gpr .a0 = s.gpr .s4 + BitVec.ofNat 64 (4096 * c) ∧
      s'.gpr .a7 = s'.gpr .a0 + BitVec.ofNat 64 2048 ∧ Rest [.t0, .a0, .a7] s s' ∧ s'.mem = s.mem := by
  simp only [Impl.Ecdsa.RISCV64.CombH.Cfg.row, show p256.n = 4 from rfl, ↓reduceIte]
  refine wp_sll (by decide) fun s₁ u₁ => wp_add fun s₂ u₂ => wp_addi (imm := 2047) (by decide) fun s₃ u₃ => ?_
  refine wp_addi (imm := 1) (by decide) fun s₄ u₄ => WP.block_nil ⟨?_, ?_, ?_, ?_⟩
  · rw [u₄.other .a0 (by decide), u₃.other .a0 (by decide), u₂.gpr, u₁.gpr, u₁.other .s4 (by decide), h5,
      bv_shl (by omega_using [hc]), Nat.mul_comm]
  · rw [u₄.gpr, u₃.gpr, u₄.other .a0 (by decide), u₃.other .a0 (by decide), BitVec.add_assoc,
      BitVec.ofNat_add_ofNat]
  · exact (u₁.rest (by decide)).trans ((u₂.rest (by decide)).trans ((u₃.rest (by decide)).trans
      (u₄.rest (by decide))))
  · rw [u₄.mem, u₃.mem, u₂.mem, u₁.mem]

/-! ## The entry -/

theorem select_eq (F : Field) (nc : Nat) :
    Impl.Ecdsa.RISCV64.CombH.Cfg.select (c4 F) nc = Impl.Ecdsa.RISCV64.CombH.Cfg.select p256 nc := rfl

/-- The entry of step `q` (`s1 = q`, after the decrement), for the comb
`c = hCmb nc q` in round `i = hRnd nc q`, of `B` the five words at `KC`:
`D` the affine entry `hIdx` of row `c`, in Montgomery's form, with `Z` the one
at `ONEP`, and the mask of the top tooth's complement in `PT`'s first word. -/
theorem select_ok (F : Field) {nc p : Nat} {comb : List (List (Nat × Nat))} (hl : comb.length = nc)
    (hh : ∀ j < nc, (comb.getD j []).length = 64) (hp0 : 0 < p) (hp : p < 2 ^ 256) (hnc : nc ≤ 19)
    {s : State} {base T : Addr} (hw : WsReg s base) {q : Nat} (hq : q < 2 * nc)
    (h1 : s.gpr .s1 = BitVec.ofNat 64 q) (h2 : s.gpr .s4 = T)
    (hT : TabH nc (Impl.Weierstrass.tcombWords 4 (2 ^ 256) p comb) s base T) :
    WP isa (.block (Impl.Ecdsa.RISCV64.CombH.Cfg.select (c4 F) nc)) s fun s' =>
      wordsVal s'.mem base 608 4 = montOf p (combAt comb (hCmb nc q)
        (hIdx (wordsVal s.mem base 1536 5) 7 2 (hCmb nc q) (hRnd nc q))).1 ∧
      wordsVal s'.mem base 640 4 = montOf p (combAt comb (hCmb nc q)
        (hIdx (wordsVal s.mem base 1536 5) 7 2 (hCmb nc q) (hRnd nc q))).2 ∧
      wordsVal s'.mem base 672 4 = wordsVal s.mem base 224 4 ∧
      word s'.mem base 1024 = maskOf (!hTop (wordsVal s.mem base 1536 5) 7 2 (hCmb nc q) (hRnd nc q)) ∧
      Unch base [(608, 96), (1024, 8)] s.mem s'.mem ∧ Rest selRegs s s' := by
  have hn := hw.nowrap
  have hc := hCmb_lt hq
  have hr := hRnd_le nc q
  generalize hB : wordsVal s.mem base 1536 5 = B
  rw [select_eq, Impl.Ecdsa.RISCV64.CombH.Cfg.select]
  simp only [List.append_assoc]
  -- The comb and the bit.
  refine WP.block_append (WP.mono (pos_ok (by omega_using [hnc]) hq h1) fun s₁ ⟨c₁, p₁, r₁, m₁⟩ => ?_)
  obtain hw₁ := hw.of_rest r₁
  -- The window.
  refine WP.block_append (WP.mono (window_ok hw₁ (p := 14 * hCmb nc q + hRnd nc q) (by omega_using [hc, hnc, hr]) p₁)
    fun s₂ ⟨t₂, r₂, m₂⟩ => ?_)
  rw [m₁, hB] at t₂
  obtain hw₂ := hw₁.of_rest r₂
  -- The digit.
  refine WP.block_append (WP.mono (digit_ok hw₂) fun s₃ ⟨t₃, pt₃, O₃, r₃⟩ => ?_)
  obtain ⟨ei, et⟩ := teeth_eq (x := s₂.gpr .t6) (B := B) (c := hCmb nc q) (i := hRnd nc q) t₂
  rw [ei] at t₃
  rw [et] at pt₃
  obtain hw₃ := hw₂.of_rest r₃
  generalize hix : hIdx B 7 2 (hCmb nc q) (hRnd nc q) = ix at t₃
  obtain hix64 : ix < 64 := hix ▸ VG.Proof.Weierstrass.hIdx_lt B 7 2 _ _
  -- The masks.
  refine WP.block_append (WP.mono Comb.masks_ok fun s₄ ⟨v₄, r₄, m₄⟩ => ?_)
  obtain hw₄ := hw₃.of_rest r₄
  -- The row.
  obtain c₄ : s₄.gpr .t5 = BitVec.ofNat 64 (hCmb nc q) := by
    rw [r₄.gpr _ (by decide), r₃.gpr _ (by decide), r₂.gpr _ (by decide), c₁]
  obtain e2 : s₄.gpr .s4 = T := by
    rw [r₄.gpr _ (by decide), r₃.gpr _ (by decide), r₂.gpr _ (by decide), r₁.gpr _ (by decide), h2]
  refine WP.block_append (WP.mono (row_ok (by omega_using [hc, hnc]) c₄) fun s₅ ⟨a₅, a7₅, r₅, m₅⟩ => ?_)
  rw [e2] at a₅
  obtain hw₅ := hw₄.of_rest r₅
  obtain U₅ : Unch base [(1024, 8)] s.mem s₅.mem := by
    rw [m₅, m₄, ← m₁, ← m₂]; exact O₃.unch
  obtain hT₅ : TabH nc (Impl.Weierstrass.tcombWords 4 (2 ^ 256) p comb) s₅ base T :=
    hT.of_unch (by rw [r₅.rd, r₄.rd, r₃.rd, r₂.rd, r₁.rd]) (by simp) U₅
  obtain hm₅ : ∀ c < 6, s₅.gpr (maskReg c) = maskOf (ix.testBit c) := fun c hc => by
    rw [r₅.gpr _ (by
      have : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 := by omega_using [hc]
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> decide), v₄ c hc, t₃, BitVec.getLsbD_ofNat]
    simp only [show c < 64 by omega_using [hc], decide_true, Bool.true_and]
  -- The scans.
  refine WP.block_append (WP.mono (WP.rdwr (scans_ok hc 8 (Nat.le_refl _) hw₅ hT₅ a₅ a7₅ hm₅))
    fun s₆ ⟨⟨v₆, O₆, k₆⟩, rd₆, wr₆, sp₆⟩ => ?_)
  obtain r₆ : Rest treeRegs s₅ s₆ := ⟨k₆.1, rd₆, wr₆, sp₆⟩
  obtain hw₆ := hw₅.of_rest r₆
  -- `Z = 1`.
  refine WP.mono (copy_ok 4 hw₆ (o := 672) (a := 224) (by decide) (by decide) (by decide)
    (by decide) (by decide)) fun s₇ ⟨e₇, r₇, O₇⟩ => ?_
  -- What the slots hold.
  obtain hD : ∀ q' < 8, word s₇.mem base (608 + 8 * q') =
      if q' < 4 then Impl.Weierstrass.wordOf (montOf p (combAt comb (hCmb nc q) ix).1) q'
      else Impl.Weierstrass.wordOf (montOf p (combAt comb (hCmb nc q) ix).2) (q' - 4) := by
    intro q' hq'
    rw [O₇.word (by omega_using [hq']) (by omega_using [hq']), v₆ q' hq', a₅, Nat.mod_eq_of_lt hix64,
      entry_word hl hh hT₅ hc hix64 hq']
  obtain hpx : montOf p (combAt comb (hCmb nc q) ix).1 < 2 ^ 256 := Nat.lt_trans (Nat.mod_lt _ hp0) hp
  obtain hpy : montOf p (combAt comb (hCmb nc q) ix).2 < 2 ^ 256 := Nat.lt_trans (Nat.mod_lt _ hp0) hp
  obtain U₆ : Unch base [(1024, 8), (608, 64)] s.mem s₆.mem := U₅.trans O₆.unch
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine Proof.Weierstrass.wordsVal_of_shifts _ _ _ _ _ hpx fun i hi => ?_
    rw [hD i (by omega_using [hi])]; simp only [show i < 4 from hi, ↓reduceIte]; rfl
  · refine Proof.Weierstrass.wordsVal_of_shifts _ _ _ _ _ hpy fun i hi => ?_
    rw [show 640 + 8 * i = 608 + 8 * (i + 4) by omega_using [], hD (i + 4) (by omega_using [hi])]
    simp only [show ¬ i + 4 < 4 by omega_using [], ↓reduceIte, Nat.add_sub_cancel]; rfl
  · rw [e₇, U₆.wordsVal (by simp) (by omega_using [])]
  · rw [O₇.word (by omega_using []) (by omega_using []), O₆.word (by omega_using []) (by omega_using []), m₅, m₄, pt₃]
  · exact (U₆.trans O₇.unch).cover (by decide)
  · exact (r₁.mono (by decide)).trans ((r₂.mono (by decide)).trans ((r₃.mono (by decide)).trans
      ((r₄.mono (by decide)).trans ((r₅.mono (by decide)).trans ((r₆.mono (by decide)).trans
      (r₇.mono (by decide)))))))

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

/-! ## The additions -/

section

open VG.Impl.Weierstrass VG.Proof.Weierstrass VG.Proof.Weierstrass.RISCV64
open VG.Spec.Weierstrass (Curve Fe Point)

/-- The slot of `b` (`a = -3`) or `3 b`, for the form `f`. -/
def b3At : CombForm → Nat
  | .m3 => 1344
  | _ => 288

theorem slotsOf_a (f : CombForm) : (Impl.Ecdsa.RISCV64.CombH.Cfg.slotsOf p256 f).a = 256 := by
  cases f <;> rfl

theorem slotsOf_b3 (f : CombForm) :
    (Impl.Ecdsa.RISCV64.CombH.Cfg.slotsOf p256 f).b3 = b3At f := by
  cases f <;> rfl

/-- The slots of the additions. -/
abbrev addSl : List Nat :=
  [256, 288, 1344, 512, 544, 576, 608, 640, 672, 704, 736, 768, 800, 832, 864, 896, 928, 960]

theorem addLay : Lay p256.MP' (own 4) (· ∈ addSl) :=
  ⟨by decide, fun x y hx hy => apart_of (n := 8 * 4) (l := addSl) (by decide +kernel) x hx y hy, by decide, by decide⟩

/-- The slots an addition reads. -/
abbrev addV (f : CombForm) : List Nat := [256, b3At f, 512, 544, 576, 608, 640, 672]

/-- `T = R + D` by the form `f` (`D` affine if `aff`), copied to `R`: `R`
then represents `P + Q`, for `R` representing `P` and `D` `Q`. -/
theorem addF_ok {C : Curve} (hL : Law C) {f : CombForm} (hfo : FormOk C f) (aff : Bool)
    (F : Field) (hF : FieldOk F) (hk : F.S.k = 4) (hm : F.S.m = C.p) (hu : UnitMod C.p (2 ^ 256))
    {s : State} {base : Addr} (hw : WsReg s base) (hlt : ∀ x ∈ addV f, wordsVal s.mem base x 4 < C.p)
    {P Q : Point C} (hP : Spec.Weierstrass.onCurve C P = true) (hQ : Spec.Weierstrass.onCurve C Q = true)
    (ha : tmv C 4 base s 256 = Fin.ofNat C.p C.a) (hb : tmv C 4 base s (b3At f) = Fin.ofNat C.p (f.b3 C.b))
    (hz : aff = true → tmv C 4 base s 672 = 1)
    (hR : Rep C (tmv C 4 base s 512) (tmv C 4 base s 544) (tmv C 4 base s 576) P)
    (hD : Rep C (tmv C 4 base s 608) (tmv C 4 base s 640) (tmv C 4 base s 672) Q) :
    WP isa (Impl.Ecdsa.RISCV64.CombH.Cfg.addR (c4 F) f aff) s fun s' =>
      Kp s s' ∧ Unch base [(512, 512), (3840, 256)] s.mem s'.mem ∧
      (∀ x ∈ [512, 544, 576], wordsVal s'.mem base x 4 < C.p) ∧
      Rep C (tmv C 4 base s' 512) (tmv C 4 base s' 544) (tmv C 4 base s' 576) (Spec.Weierstrass.add P Q) := by
  rw [show Impl.Ecdsa.RISCV64.CombH.Cfg.addR (c4 F) f aff =
      .seq (fprog F (f.ops aff (Impl.Ecdsa.RISCV64.CombH.Cfg.slotsOf p256 f) (p256.pt RX RY RZ) (p256.pt DX DY DZ)
        (p256.pt TX TY TZ)))
      (.block (copy p256.n (p256.sl RX) (p256.sl TX) ++ copy p256.n (p256.sl RY) (p256.sl TY) ++
        copy p256.n (p256.sl RZ) (p256.sl TZ))) from rfl,
    show p256.pt RX RY RZ = ⟨512, 544, 576⟩ from rfl, show p256.pt DX DY DZ = ⟨608, 640, 672⟩ from rfl,
    show p256.pt TX TY TZ = ⟨704, 736, 768⟩ from rfl, show p256.n = 4 from rfl, show p256.sl RX = 512 from rfl,
    show p256.sl RY = 544 from rfl, show p256.sl RZ = 576 from rfl, show p256.sl TX = 704 from rfl,
    show p256.sl TY = 736 from rfl, show p256.sl TZ = 768 from rfl]
  obtain ⟨⟨cv, wh, m, k, ds⟩, fmul, fadd, fsub, fmulA, faddA, fsubA⟩ := F
  dsimp only at hk hm
  subst hk hm
  have hn := hw.nowrap
  generalize hS : Impl.Ecdsa.RISCV64.CombH.Cfg.slotsOf p256 f = S
  obtain hSa : S.a = 256 := hS ▸ slotsOf_a f
  obtain hSb : S.b3 = b3At f := hS ▸ slotsOf_b3 f
  obtain hSt : S.t0 = 800 ∧ S.t1 = 832 ∧ S.t2 = 864 ∧ S.t3 = 896 ∧ S.t4 = 928 ∧ S.t5 = 960 := by
    rw [← hS]; cases f <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨t0, t1, t2, t3, t4, t5⟩ := hSt
  have hb3 : b3At f = 288 ∨ b3At f = 1344 := by cases f <;> simp [b3At]
  obtain hW : rcbW S ⟨704, 736, 768⟩ = [800, 832, 864, 896, 928, 960, 704, 736, 768] := by
    simp only [rcbW, t0, t1, t2, t3, t4, t5]
  obtain hRd : rcbR S ⟨512, 544, 576⟩ ⟨608, 640, 672⟩ = [256, b3At f, 512, 544, 576, 608, 640, 672] := by
    simp only [rcbR, hSa, hSb]
  obtain hA : RcbApart S ⟨512, 544, 576⟩ ⟨608, 640, 672⟩ ⟨704, 736, 768⟩ := by
    refine ⟨by rw [hW]; decide, fun x hx => ?_⟩
    rw [hRd] at hx; rw [hW]
    rcases hb3 with h | h <;> rw [h] at hx <;> revert x <;> decide
  obtain hI : Inv 4 base C.p (· ∈ addSl) (addV f) (fun x => tmv C 4 base s x) s :=
    ⟨hw, fun x hx => by rcases hb3 with h | h <;> rw [addV, h] at hx <;> revert x <;> decide, hlt, fun _ _ => rfl⟩
  rw [ops_eq]
  refine WP.seq (WP.mono (ofN_ok (M := p256.MP') (F := ⟨⟨cv, wh, C.p, 4, ds⟩, fmul, fadd, fsub, fmulA, faddA, fsubA⟩)
    hF rfl addLay (fun x hx => by have := (by decide : ∀ x ∈ addSl, x < 4095) x hx; exact this) hu
    (formN_ok f aff) hA
    (fun x hx => by
      rw [hW, hRd] at hx
      rcases hb3 with h | h <;> rw [h] at hx <;> revert x <;> decide)
    hI (fun x hx => by rw [hRd] at hx; exact hx)) fun s₁ ⟨K₁, I₁, v₁, _⟩ => ?_)
  obtain hw₁ := hw.of_kp K₁.kp
  simp only [List.append_assoc]
  refine WP.block_append (WP.mono (copy_ok 4 hw₁ (o := 512) (a := 704) (by decide) (by decide) (by decide)
    (by decide) (by decide)) fun s₂ ⟨e₂, r₂, O₂⟩ => ?_)
  obtain hw₂ := hw₁.of_rest r₂
  refine WP.block_append (WP.mono (copy_ok 4 hw₂ (o := 544) (a := 736) (by decide) (by decide) (by decide)
    (by decide) (by decide)) fun s₃ ⟨e₃, r₃, O₃⟩ => ?_)
  obtain hw₃ := hw₂.of_rest r₃
  refine WP.mono (copy_ok 4 hw₃ (o := 576) (a := 768) (by decide) (by decide) (by decide)
    (by decide) (by decide)) fun s₄ ⟨e₄, r₄, O₄⟩ => ?_
  obtain tx : wordsVal s₄.mem base 512 4 = wordsVal s₁.mem base 704 4 := by
    rw [O₄.wordsVal (by omega_using []) (by omega_using []), O₃.wordsVal (by omega_using []) (by omega_using []), e₂]
  obtain ty : wordsVal s₄.mem base 544 4 = wordsVal s₁.mem base 736 4 := by
    rw [O₄.wordsVal (by omega_using []) (by omega_using []), e₃, O₂.wordsVal (by omega_using []) (by omega_using [])]
  obtain tz : wordsVal s₄.mem base 576 4 = wordsVal s₁.mem base 768 4 := by
    rw [e₄, O₃.wordsVal (by omega_using []) (by omega_using []), O₂.wordsVal (by omega_using []) (by omega_using [])]
  obtain hT : ∀ x ∈ [704, 736, 768], x ∈ [(Pt.mk 704 736 768).x, (Pt.mk 704 736 768).y,
      (Pt.mk 704 736 768).z] ++ addV f := fun x hx => List.mem_append_left _ hx
  refine ⟨K₁.kp.trans (Kp.of_rest ((r₂.trans r₃).trans r₄)), ?_, ?_, ?_⟩
  · have U₁ : Unch base ((rcbW S ⟨704, 736, 768⟩).map (fun w => (w, 8 * 4)) ++ [(own 4, 64 * 4)])
        s.mem s₁.mem := fun x hx => K₁.mem x hx
    rw [hW] at U₁
    exact (((U₁.trans O₂.unch).trans O₃.unch).trans O₄.unch).cover (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · rw [tx]; exact I₁.lt 704 (hT 704 (by simp))
    · rw [ty]; exact I₁.lt 736 (hT 736 (by simp))
    · rw [tz]; exact I₁.lt 768 (hT 768 (by simp))
  · simp only [tmv]
    obtain h704 : toM C.p (2 ^ (64 * 4)) (wordsVal s₁.mem base 704 4) = _ := I₁.val 704 (hT 704 (by simp))
    obtain h736 : toM C.p (2 ^ (64 * 4)) (wordsVal s₁.mem base 736 4) = _ := I₁.val 736 (hT 736 (by simp))
    obtain h768 : toM C.p (2 ^ (64 * 4)) (wordsVal s₁.mem base 768 4) = _ := I₁.val 768 (hT 768 (by simp))
    rw [tx, ty, tz, h704, h736, h768]
    rw [Prod.mk.injEq, Prod.mk.injEq] at v₁
    obtain ⟨vx, vy, vz⟩ := v₁
    rw [show (⟨704, 736, 768⟩ : Pt).x = 704 from rfl] at vx
    rw [show (⟨704, 736, 768⟩ : Pt).y = 736 from rfl] at vy
    rw [show (⟨704, 736, 768⟩ : Pt).z = 768 from rfl] at vz
    rw [vx, vy, vz]
    have rσ : ∀ i, rcbσ S ⟨512, 544, 576⟩ ⟨608, 640, 672⟩ ⟨704, 736, 768⟩ i =
        ([800, 832, 864, 896, 928, 960, 704, 736, 768] ++ [256, b3At f, 512, 544, 576, 608, 640, 672]).getD i 256 := by
      intro i; rw [rcbσ, hW, hRd, hSa]
    refine formN_rep (e := fun y => tmv C 4 base s (rcbσ S ⟨512, 544, 576⟩ ⟨608, 640, 672⟩ ⟨704, 736, 768⟩ y))
      hL hfo hP hQ ?_ ?_ ?_ ?_ ?_
    · show tmv C 4 base s (rcbσ _ _ _ _ 9) = _; rw [rσ]; exact ha
    · show tmv C 4 base s (rcbσ _ _ _ _ 10) = _; rw [rσ]; exact hb
    · intro haff; show tmv C 4 base s (rcbσ _ _ _ _ 16) = _; rw [rσ]; exact hz haff
    · show Rep C (tmv C 4 base s (rcbσ _ _ _ _ 11)) (tmv C 4 base s (rcbσ _ _ _ _ 12))
        (tmv C 4 base s (rcbσ _ _ _ _ 13)) P
      rw [rσ, rσ, rσ]; exact hR
    · show Rep C (tmv C 4 base s (rcbσ _ _ _ _ 14)) (tmv C 4 base s (rcbσ _ _ _ _ 15))
        (tmv C 4 base s (rcbσ _ _ _ _ 16)) Q
      rw [rσ, rσ, rσ]; exact hD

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

/-- What the comb's steps need of the curve, its field, its form and its
table: `nc` combs, whose entries are `[hVal]P`. -/
structure HCfg (C : Curve) (F : Field) (f : CombForm) (P : Point C) (tbl : List (List (Nat × Nat)))
    (nc : Nat) : Prop where
  law : Law C
  form : FormOk C f
  field : FieldOk F
  k : F.S.k = 4
  m : F.S.m = C.p
  unit : UnitMod C.p (2 ^ 256)
  hamb : HambOk C P nc 7 2 tbl
  nc1 : 1 ≤ nc
  nc19 : nc ≤ 19
  plt : C.p < 2 ^ 256

/-- The table's words, in Montgomery's form. -/
abbrev hWords (p : Nat) (tbl : List (List (Nat × Nat))) : List (BitVec 64) :=
  Impl.Weierstrass.tcombWords 4 (2 ^ 256) p tbl

/-- What the steps read, as the loop's start `s₀` holds it. -/
structure HPre (C : Curve) (f : CombForm) (base T : Addr) (s₀ : State) : Prop where
  s4 : s₀.gpr .s4 = T
  zero : wordsVal s₀.mem base 160 4 = 0
  one : wordsVal s₀.mem base 224 4 = 2 ^ 256 % C.p
  a : tmv C 4 base s₀ 256 = Fin.ofNat C.p C.a
  b : tmv C 4 base s₀ (b3At f) = Fin.ofNat C.p (f.b3 C.b)
  alt : wordsVal s₀.mem base 256 4 < C.p
  blt : wordsVal s₀.mem base (b3At f) 4 < C.p

/-- What the steps write. -/
abbrev stepW : List (Nat × Nat) := [(512, 544), (3840, 256)]

/-- `B`, as the loop's start holds it. -/
abbrev bOf (m : Mem) (base : Addr) : Nat := wordsVal m base 1536 5

/-- The loop's invariant at `s1 = j`: but before the first step, `R`
represents `[hAcc j]P`. -/
structure HInv (C : Curve) (P : Point C) (tbl : List (List (Nat × Nat))) (nc : Nat) (base T : Addr)
    (s₀ s : State) (j : Nat) : Prop where
  ws : WsReg s base
  ctr : s.gpr .s1 = BitVec.ofNat 64 j
  keep : Kc s₀ s
  unch : Unch base stepW s₀.mem s.mem
  tab : TabH nc (hWords C.p tbl) s base T
  lt : j < 2 * nc → ∀ x ∈ [512, 544, 576], wordsVal s.mem base x 4 < C.p
  rep : j < 2 * nc → Rep C (tmv C 4 base s 512) (tmv C 4 base s 544) (tmv C 4 base s 576)
    (zmul (hAcc (bOf s₀.mem base) nc j) P)

/-- The signed entry, `y` negated for a clear top tooth, represents the digit's
point. -/
theorem entryH_rep {C : Curve} {F : Field} {f : CombForm} {P : Point C} {tbl : List (List (Nat × Nat))}
    {nc : Nat} (h : HCfg C F f P tbl nc) {B c i : Nat} (hc : c < nc) :
    Rep C (toM C.p (2 ^ 256) (montOf C.p (combAt tbl c (hIdx B 7 2 c i)).1))
      (toM C.p (2 ^ 256) (if !hTop B 7 2 c i then
        (0 + C.p - montOf C.p (combAt tbl c (hIdx B 7 2 c i)).2) % C.p
        else montOf C.p (combAt tbl c (hIdx B 7 2 c i)).2))
      (toM C.p (2 ^ 256) (2 ^ 256 % C.p)) (zmul (hDig B 7 2 c i) P) := by
  rw [hDig_pt h.hamb (by decide) hc B i, toM_mont h.unit, toM_one h.unit]
  generalize combAt tbl c (hIdx B 7 2 c i) = e
  cases hTop B 7 2 c i
  · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true]
    rw [toM_sub (A := 0) (B := montOf C.p e.2) (Nat.le_of_lt (Nat.lt_of_lt_of_le
        (Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne C.p))) (Nat.le_of_eq (Nat.zero_add _).symm))),
      toM_zero, toM_mont h.unit]
    have := rep_affine' h.law (Fin.ofNat C.p e.1) (-Fin.ofNat C.p e.2)
    simp only [ptN, negPt]
    -- `-lia`: Lean 4.36's `grind` builds a proof the kernel rejects from `lia`
    -- over `Fin` of a non-literal modulus (lean4#15857, fixed in 4.37).
    rwa [show (0 : Fe C) - Fin.ofNat C.p e.2 = -Fin.ofNat C.p e.2 by grind -lia]
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [toM_mont h.unit]
    exact rep_affine' h.law _ _

/-- `R = 2 R`: `D = R`, then `R = R + D`. -/
theorem dbl_ok {C : Curve} {F : Field} {f : CombForm} {P : Point C} {tbl : List (List (Nat × Nat))}
    {nc : Nat} (h : HCfg C F f P tbl nc) {s : State} {base : Addr} (hw : WsReg s base)
    (hlt : ∀ x ∈ [256, b3At f, 512, 544, 576], wordsVal s.mem base x 4 < C.p)
    (ha : tmv C 4 base s 256 = Fin.ofNat C.p C.a) (hb : tmv C 4 base s (b3At f) = Fin.ofNat C.p (f.b3 C.b))
    {z : Int} (hR : Rep C (tmv C 4 base s 512) (tmv C 4 base s 544) (tmv C 4 base s 576) (zmul z P)) :
    WP isa (Impl.Ecdsa.RISCV64.CombH.Cfg.dbl (c4 F) f) s fun s' =>
      Kp s s' ∧ Unch base [(512, 512), (3840, 256)] s.mem s'.mem ∧
      (∀ x ∈ [512, 544, 576], wordsVal s'.mem base x 4 < C.p) ∧
      Rep C (tmv C 4 base s' 512) (tmv C 4 base s' 544) (tmv C 4 base s' 576) (zmul (2 * z) P) := by
  have hn := hw.nowrap
  have hb3 : b3At f = 288 ∨ b3At f = 1344 := by cases f <;> simp [b3At]
  rw [show Impl.Ecdsa.RISCV64.CombH.Cfg.dbl (c4 F) f =
      .seq (.block (copy p256.n (p256.sl DX) (p256.sl RX) ++ copy p256.n (p256.sl DY) (p256.sl RY) ++
        copy p256.n (p256.sl DZ) (p256.sl RZ))) (Impl.Ecdsa.RISCV64.CombH.Cfg.addR (c4 F) f false) from rfl,
    show p256.n = 4 from rfl, show p256.sl DX = 608 from rfl, show p256.sl DY = 640 from rfl,
    show p256.sl DZ = 672 from rfl, show p256.sl RX = 512 from rfl, show p256.sl RY = 544 from rfl,
    show p256.sl RZ = 576 from rfl]
  simp only [List.append_assoc]
  refine WP.seq (WP.block_append (WP.mono (copy_ok 4 hw (o := 608) (a := 512) (by decide) (by decide) (by decide)
    (by decide) (by decide)) fun s₁ ⟨e₁, r₁, O₁⟩ => ?_))
  obtain hw₁ := hw.of_rest r₁
  refine WP.block_append (WP.mono (copy_ok 4 hw₁ (o := 640) (a := 544) (by decide) (by decide) (by decide)
    (by decide) (by decide)) fun s₂ ⟨e₂, r₂, O₂⟩ => ?_)
  obtain hw₂ := hw₁.of_rest r₂
  refine WP.mono (copy_ok 4 hw₂ (o := 672) (a := 576) (by decide) (by decide) (by decide)
    (by decide) (by decide)) fun s₃ ⟨e₃, r₃, O₃⟩ => ?_
  obtain hw₃ := hw₂.of_rest r₃
  obtain U₃ : Unch base [(608, 32), (640, 32), (672, 32)] s.mem s₃.mem := (O₁.unch.trans O₂.unch).trans O₃.unch
  obtain key : ∀ x ∈ [256, b3At f, 512, 544, 576], (∀ w ∈ [(608, 32), (640, 32), (672, 32)],
      x + 8 * 4 ≤ w.1 ∨ w.1 + w.2 ≤ x) ∧ x + 8 * 4 ≤ 4096 := by
    rcases hb3 with e | e <;> rw [e] <;> decide
  obtain eS : ∀ x ∈ [256, b3At f, 512, 544, 576], wordsVal s₃.mem base x 4 = wordsVal s.mem base x 4 :=
    fun x hx => U₃.wordsVal (key x hx).1 (by have := (key x hx).2; omega_using [this])
  obtain dx : wordsVal s₃.mem base 608 4 = wordsVal s.mem base 512 4 := by
    rw [O₃.wordsVal (by omega_using []) (by omega_using []), O₂.wordsVal (by omega_using []) (by omega_using []), e₁]
  obtain dy : wordsVal s₃.mem base 640 4 = wordsVal s.mem base 544 4 := by
    rw [O₃.wordsVal (by omega_using []) (by omega_using []), e₂, O₁.wordsVal (by omega_using []) (by omega_using [])]
  obtain dz : wordsVal s₃.mem base 672 4 = wordsVal s.mem base 576 4 := by
    rw [e₃, O₂.wordsVal (by omega_using []) (by omega_using []), O₁.wordsVal (by omega_using []) (by omega_using [])]
  have hP := h.hamb.onP
  refine WP.mono (addF_ok h.law h.form false F h.field h.k h.m h.unit hw₃ (fun x hx => ?_)
    (h.law.onCurve_zmul hP z) (h.law.onCurve_zmul hP z)
    (by simp only [tmv]; rw [eS 256 (by simp)]; exact ha)
    (by simp only [tmv]; rw [eS (b3At f) (by simp)]; exact hb)
    (fun e => absurd e (by decide))
    (by simp only [tmv]; rw [eS 512 (by simp), eS 544 (by simp), eS 576 (by simp)]; exact hR)
    (by simp only [tmv]; rw [dx, dy, dz]; exact hR)) fun s₄ ⟨K₄, U₄, lt₄, R₄⟩ => ⟨?_, ?_, lt₄, ?_⟩
  · simp only [addV, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [eS 256 (by simp)]; exact hlt 256 (by simp)
    · rw [eS (b3At f) (by simp)]; exact hlt _ (by simp)
    · rw [eS 512 (by simp)]; exact hlt 512 (by simp)
    · rw [eS 544 (by simp)]; exact hlt 544 (by simp)
    · rw [eS 576 (by simp)]; exact hlt 576 (by simp)
    · rw [dx]; exact hlt 512 (by simp)
    · rw [dy]; exact hlt 544 (by simp)
    · rw [dz]; exact hlt 576 (by simp)
  · exact (Kp.of_rest ((r₁.trans r₂).trans r₃)).trans K₄
  · exact (U₃.trans U₄).cover (by decide)
  · rw [h.law.add_zmul hP, show z + z = 2 * z by omega_using []] at R₄
    exact R₄

/-- A step after the doubling: `s1 -= 1`, the signed entry `D`, then `R = D`
for the first, else `R = R + D`. -/
theorem tail_ok {C : Curve} {F : Field} {f : CombForm} {P : Point C} {tbl : List (List (Nat × Nat))}
    {nc : Nat} (h : HCfg C F f P tbl nc) {base T : Addr} {s₀ : State} (hP : HPre C f base T s₀) {j : Nat}
    (hj1 : 1 ≤ j) (hj : j ≤ 2 * nc) {s : State} (hw : WsReg s base) (hc : s.gpr .s1 = BitVec.ofNat 64 j)
    (hk : Kc s₀ s) (hu : Unch base stepW s₀.mem s.mem) (hT : TabH nc (hWords C.p tbl) s base T)
    (hlt : j < 2 * nc → ∀ x ∈ [512, 544, 576], wordsVal s.mem base x 4 < C.p)
    (hR : j < 2 * nc → Rep C (tmv C 4 base s 512) (tmv C 4 base s 544) (tmv C 4 base s 576)
      (zmul (hBefore (bOf s₀.mem base) nc (j - 1)) P)) :
    WP isa (.seq (.block (decCounter :: Impl.Ecdsa.RISCV64.CombH.Cfg.select (c4 F) nc)) <|
      .seq (Impl.Ecdsa.RISCV64.Comb.Cfg.negate (c4 F)) <|
      .seq (.block (liAt .t0 (2 * nc - 1)))
        (.ite (.eq ctr .t0)
          (.block (copy (c4 F).n ((c4 F).sl RX) ((c4 F).sl DX) ++ copy (c4 F).n ((c4 F).sl RY) ((c4 F).sl DY) ++
            copy (c4 F).n ((c4 F).sl RZ) ((c4 F).sl DZ)))
          (Impl.Ecdsa.RISCV64.CombH.Cfg.addR (c4 F) f true))) s
      fun s' => HInv C P tbl nc base T s₀ s' (j - 1) := by
  have hn := hw.nowrap
  have hnc := h.nc19
  have hp0 : 0 < C.p := Nat.pos_of_ne_zero (NeZero.ne C.p)
  obtain uS : ∀ d, d + 32 ≤ 512 ∨ 1056 ≤ d → d + 32 ≤ 3840 →
      wordsVal s.mem base d 4 = wordsVal s₀.mem base d 4 := fun d h1 h2 =>
    hu.wordsVal (by simp; omega_using [h1, h2]) (by omega_using [h2])
  obtain hB : wordsVal s.mem base 1536 5 = bOf s₀.mem base :=
    hu.wordsVal (by simp) (by omega_using [])
  rw [show (c4 F).n = 4 from rfl]
  rw [show copy 4 ((c4 F).sl RX) ((c4 F).sl DX) = copy 4 (p256.sl RX) (p256.sl DX) from rfl,
    show copy 4 ((c4 F).sl RY) ((c4 F).sl DY) = copy 4 (p256.sl RY) (p256.sl DY) from rfl,
    show copy 4 ((c4 F).sl RZ) ((c4 F).sl DZ) = copy 4 (p256.sl RZ) (p256.sl DZ) from rfl,
    show p256.sl DX = 608 from rfl, show p256.sl DY = 640 from rfl,
    show p256.sl DZ = 672 from rfl, show p256.sl RX = 512 from rfl, show p256.sl RY = 544 from rfl,
    show p256.sl RZ = 576 from rfl]
  -- `s1 -= 1` and the entry.
  refine WP.seq (wp_decCounter hj1 hc fun s₁ u₁ => ?_)
  obtain hw₁ := hw.of_kc (Kc.of_rest (u₁.rest (ws := [.s1]) (by decide)))
  refine WP.mono (select_ok F h.hamb.len (fun c hc => h.hamb.lenH c hc) hp0 h.plt hnc hw₁ (q := j - 1)
    (by omega_using [hj, hj1]) u₁.gpr
    (by rw [u₁.other _ (by decide), hk.gpr _ (by decide) (by decide), hP.s4])
    (hT.of_mem u₁.rd fun x _ => by rw [u₁.mem])) fun s₂ ⟨dx₂, dy₂, dz₂, pt₂, U₂, r₂⟩ => ?_
  rw [u₁.mem, hB] at dx₂ dy₂ pt₂
  rw [u₁.mem] at dz₂ U₂
  rw [uS 224 (by omega_using []) (by omega_using []), hP.one] at dz₂
  obtain hw₂ := hw₁.of_rest r₂
  generalize hcq : hCmb nc (j - 1) = c at dx₂ dy₂ pt₂
  generalize hiq : hRnd nc (j - 1) = i at dx₂ dy₂ pt₂
  obtain hc : c < nc := hcq ▸ hCmb_lt (by omega_using [hj, hj1])
  generalize hE : combAt tbl c (hIdx (bOf s₀.mem base) 7 2 c i) = E at dx₂ dy₂
  obtain uS₂ : ∀ d, d + 32 ≤ 512 ∨ 1056 ≤ d → d + 32 ≤ 3840 →
      wordsVal s₂.mem base d 4 = wordsVal s₀.mem base d 4 := fun d h1 h2 => by
    rw [U₂.wordsVal (by simp; omega_using [h1]) (by omega_using [h2]), uS d h1 h2]
  -- The negation.
  refine WP.seq (WP.mono (negate_ok F h.field h.k hw₂ (by rw [uS₂ 160 (by omega_using []) (by omega_using []), hP.zero])
    (by rw [dy₂, h.m]; exact Nat.mod_lt _ hp0) pt₂) fun s₃ ⟨dy₃, U₃, K₃⟩ => ?_)
  rw [dy₂, h.m] at dy₃
  obtain hw₃ := hw₂.of_kp K₃
  obtain e₃ : ∀ d, (d + 32 ≤ 640 ∨ 672 ≤ d) → (d + 32 ≤ 992 ∨ 1024 ≤ d) → d + 32 ≤ 3840 →
      wordsVal s₃.mem base d 4 = wordsVal s₂.mem base d 4 := fun d h1 h2 h3 =>
    U₃.wordsVal (by simp; omega_using [h1, h2, h3]) (by omega_using [h3])
  obtain ex : wordsVal s₃.mem base 608 4 = montOf C.p E.1 := by
    rw [e₃ _ (by omega_using []) (by omega_using []) (by omega_using []), dx₂]
  obtain ez : wordsVal s₃.mem base 672 4 = 2 ^ 256 % C.p := by
    rw [e₃ _ (by omega_using []) (by omega_using []) (by omega_using []), dz₂]
  obtain hD : Rep C (tmv C 4 base s₃ 608) (tmv C 4 base s₃ 640) (tmv C 4 base s₃ 672)
      (zmul (hDig (bOf s₀.mem base) 7 2 c i) P) := by
    simp only [tmv]
    rw [ex, ez, dy₃, ← hE]
    exact entryH_rep h hc
  obtain hDlt : ∀ x ∈ [608, 640, 672], wordsVal s₃.mem base x 4 < C.p := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · rw [ex]; exact Nat.mod_lt _ hp0
    · rw [dy₃]; split
      · exact Nat.mod_lt _ hp0
      · exact Nat.mod_lt _ hp0
    · rw [ez]; exact Nat.mod_lt _ hp0
  obtain c₃ : s₃.gpr .s1 = BitVec.ofNat 64 (j - 1) := by
    rw [K₃.gpr _ (by decide), r₂.gpr _ (by decide), u₁.gpr]
  obtain U₃' : Unch base [(608, 96), (1024, 8), (992, 32), (3840, 256), (640, 32)] s.mem s₃.mem := U₂.trans U₃
  obtain Kc₃ : Kc s₀ s₃ := ((hk.trans (Kc.of_rest (u₁.rest (ws := [.s1]) (by decide)))).trans
    (Kc.of_rest r₂)).trans K₃.kc
  obtain hT₃ : TabH nc (hWords C.p tbl) s₃ base T :=
    hT.of_unch (by rw [K₃.rd, r₂.rd, u₁.rd]) (by decide) U₃'
  -- The first entry, or the addition.
  refine WP.seq ?_
  rw [show liAt .t0 (2 * nc - 1) = [.li .t0 ((2 * nc - 1 : Nat) : Int)] by
    simp only [liAt, show 2 * nc - 1 < 2048 by omega_using [hnc], ↓reduceIte]]
  refine wp_li (by omega_using [hnc]) fun s₄ u₄ => WP.block_nil ?_
  obtain r₄ : Rest [.t0] s₃ s₄ := u₄.rest (by decide)
  obtain hw₄ := hw₃.of_rest r₄
  obtain m₄ : s₄.mem = s₃.mem := u₄.mem
  obtain c₄ : s₄.gpr .s1 = BitVec.ofNat 64 (j - 1) := by rw [u₄.other _ (by decide), c₃]
  obtain hT₄ : TabH nc (hWords C.p tbl) s₄ base T := hT₃.of_mem u₄.rd fun x _ => by rw [m₄]
  obtain Kc₄ : Kc s₀ s₄ := Kc₃.trans (Kc.of_rest r₄)
  obtain U₄ : Unch base [(608, 96), (1024, 8), (992, 32), (3840, 256), (640, 32)] s.mem s₄.mem := by
    rw [m₄]; exact U₃'
  refine WP.ite (decide (j - 1 = 2 * nc - 1))
    (eval_eq_ofNat s₄ (by omega_using [hj, hnc]) (by omega_using [hnc]) c₄ u₄.gpr) (fun ht => ?_) (fun hf => ?_)
  · -- The first entry: `R = D`.
    obtain hjn : j - 1 = 2 * nc - 1 := of_decide_eq_true ht
    simp only [List.append_assoc]
    refine WP.block_append (WP.mono (copy_ok 4 hw₄ (o := 512) (a := 608) (by decide) (by decide) (by decide)
      (by decide) (by decide)) fun s₅ ⟨e₅, r₅, O₅⟩ => ?_)
    obtain hw₅ := hw₄.of_rest r₅
    refine WP.block_append (WP.mono (copy_ok 4 hw₅ (o := 544) (a := 640) (by decide) (by decide) (by decide)
      (by decide) (by decide)) fun s₆ ⟨e₆, r₆, O₆⟩ => ?_)
    obtain hw₆ := hw₅.of_rest r₆
    refine WP.mono (copy_ok 4 hw₆ (o := 576) (a := 672) (by decide) (by decide) (by decide)
      (by decide) (by decide)) fun s₇ ⟨e₇, r₇, O₇⟩ => ?_
    obtain rx : wordsVal s₇.mem base 512 4 = wordsVal s₃.mem base 608 4 := by
      rw [O₇.wordsVal (by omega_using []) (by omega_using []), O₆.wordsVal (by omega_using []) (by omega_using []), e₅, m₄]
    obtain ry : wordsVal s₇.mem base 544 4 = wordsVal s₃.mem base 640 4 := by
      rw [O₇.wordsVal (by omega_using []) (by omega_using []), e₆, O₅.wordsVal (by omega_using []) (by omega_using []), m₄]
    obtain rz : wordsVal s₇.mem base 576 4 = wordsVal s₃.mem base 672 4 := by
      rw [e₇, O₆.wordsVal (by omega_using []) (by omega_using []), O₅.wordsVal (by omega_using []) (by omega_using []), m₄]
    obtain U₇ : Unch base [(512, 32), (544, 32), (576, 32)] s₄.mem s₇.mem := (O₅.unch.trans O₆.unch).trans O₇.unch
    refine ⟨hw₄.of_rest ((r₅.trans r₆).trans r₇), by rw [r₇.gpr _ (by decide), r₆.gpr _ (by decide),
      r₅.gpr _ (by decide), c₄], Kc₄.trans (Kc.of_rest ((r₅.trans r₆).trans r₇)), ?_,
      hT₄.of_unch (by rw [r₇.rd, r₆.rd, r₅.rd]) (by decide) U₇, fun _ => ?_, fun _ => ?_⟩
    · exact ((hu.trans U₄).trans U₇).cover (by decide)
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · rw [rx]; exact hDlt 608 (by simp)
      · rw [ry]; exact hDlt 640 (by simp)
      · rw [rz]; exact hDlt 672 (by simp)
    · simp only [tmv]
      rw [rx, ry, rz, hjn, ← hAcc_first h.nc1, ← show j - 1 = 2 * nc - 1 from hjn, hcq, hiq]
      exact hD
  · -- `R = R + D`.
    obtain hjn : j < 2 * nc := by
      have := of_decide_eq_false hf; omega_using [this, hj, hj1]
    obtain eR : ∀ d ∈ [512, 544, 576], wordsVal s₄.mem base d 4 = wordsVal s.mem base d 4 := by
      intro d hd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rw [m₄]
      rcases hd with rfl | rfl | rfl <;>
        rw [e₃ _ (by omega_using []) (by omega_using []) (by omega_using []),
          U₂.wordsVal (by simp) (by omega_using [])]
    obtain eA : ∀ d ∈ [256, b3At f], wordsVal s₄.mem base d 4 = wordsVal s₀.mem base d 4 := by
      have hb3 : b3At f = 288 ∨ b3At f = 1344 := by cases f <;> simp [b3At]
      intro d hd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rw [m₄]
      rcases hd with rfl | e
      · rw [e₃ _ (by omega_using []) (by omega_using []) (by omega_using []), uS₂ _ (by omega_using []) (by omega_using [])]
      · rw [e]
        rcases hb3 with e' | e' <;> rw [e'] <;>
          rw [e₃ _ (by omega_using []) (by omega_using []) (by omega_using []),
            uS₂ _ (by omega_using []) (by omega_using [])]
    have hPt := h.hamb.onP
    refine WP.mono (addF_ok h.law h.form true F h.field h.k h.m h.unit hw₄ (fun x hx => ?_)
      (h.law.onCurve_zmul hPt (hBefore (bOf s₀.mem base) nc (j - 1)))
      (h.law.onCurve_zmul hPt (hDig (bOf s₀.mem base) 7 2 c i))
      (by simp only [tmv]; rw [eA 256 (by simp)]; exact hP.a)
      (by simp only [tmv]; rw [eA (b3At f) (by simp)]; exact hP.b)
      (fun _ => by simp only [tmv]; rw [m₄, ez]; exact toM_one h.unit)
      (by simp only [tmv]; rw [eR 512 (by simp), eR 544 (by simp), eR 576 (by simp)]; exact hR hjn)
      (by simp only [tmv]; rw [m₄]; exact hD)) fun s₅ ⟨K₅, U₅, lt₅, R₅⟩ => ?_
    · simp only [addV, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | e | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [eA 256 (by simp)]; exact hP.alt
      · rw [e, eA (b3At f) (by simp)]; exact hP.blt
      · rw [eR 512 (by simp)]; exact hlt hjn 512 (by simp)
      · rw [eR 544 (by simp)]; exact hlt hjn 544 (by simp)
      · rw [eR 576 (by simp)]; exact hlt hjn 576 (by simp)
      · rw [m₄]; exact hDlt 608 (by simp)
      · rw [m₄]; exact hDlt 640 (by simp)
      · rw [m₄]; exact hDlt 672 (by simp)
    refine ⟨hw₄.of_kp K₅, by rw [K₅.gpr _ (by decide), c₄], Kc₄.trans K₅.kc, ?_,
      hT₄.of_unch K₅.rd (by decide) U₅, fun _ => lt₅, fun _ => ?_⟩
    · exact ((hu.trans U₄).trans U₅).cover (by decide)
    · rw [h.law.add_zmul hPt, ← hcq, ← hiq, hBefore_add (by omega_using [hj, hjn])] at R₅
      exact R₅

/-- A step: from `[hAcc j]P` to `[hAcc (j - 1)]P`. -/
theorem step_ok {C : Curve} {F : Field} {f : CombForm} {P : Point C} {tbl : List (List (Nat × Nat))}
    {nc : Nat} (h : HCfg C F f P tbl nc) {base T : Addr} {s₀ : State} (hP : HPre C f base T s₀) {j : Nat}
    (hj1 : 1 ≤ j) (hj : j ≤ 2 * nc) {s : State} (hI : HInv C P tbl nc base T s₀ s j) :
    WP isa (Impl.Ecdsa.RISCV64.CombH.Cfg.step (c4 F) f nc) s fun s' => HInv C P tbl nc base T s₀ s' (j - 1) := by
  have hn := hI.ws.nowrap
  have hnc := h.nc19
  rw [Impl.Ecdsa.RISCV64.CombH.Cfg.step]
  rw [show liAt .t0 nc = [.li .t0 (nc : Int)] by simp only [liAt, show nc < 2048 by omega_using [hnc], ↓reduceIte]]
  refine WP.seq (wp_li (by omega_using [hnc]) fun s₁ u₁ => WP.block_nil ?_)
  obtain r₁ : Rest [.t0] s s₁ := u₁.rest (by decide)
  obtain hw₁ := hI.ws.of_rest r₁
  obtain c₁ : s₁.gpr .s1 = BitVec.ofNat 64 j := by rw [u₁.other _ (by decide), hI.ctr]
  obtain eA : ∀ d ∈ [256, b3At f], wordsVal s₁.mem base d 4 = wordsVal s₀.mem base d 4 := by
    have hb3 : b3At f = 288 ∨ b3At f = 1344 := by cases f <;> simp [b3At]
    intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rw [u₁.mem]
    rcases hd with rfl | e
    · exact hI.unch.wordsVal (by simp) (by omega_using [])
    · rw [e]; rcases hb3 with e' | e' <;> rw [e'] <;> exact hI.unch.wordsVal (by simp) (by omega_using [])
  refine WP.seq (WP.ite (decide (j = nc))
    (eval_eq_ofNat s₁ (by omega_using [hj, hnc]) (by omega_using [hnc]) c₁ u₁.gpr) (fun ht => ?_) (fun hf => ?_))
  · -- `R = 2 R` between the rounds.
    obtain hjn : j = nc := of_decide_eq_true ht
    obtain hj2 : j < 2 * nc := by omega_using [hjn, h.nc1]
    refine WP.mono (dbl_ok h hw₁ (z := hAcc (bOf s₀.mem base) nc j) (fun x hx => ?_)
      (by simp only [tmv]; rw [eA 256 (by simp)]; exact hP.a)
      (by simp only [tmv]; rw [eA (b3At f) (by simp)]; exact hP.b)
      (by simp only [tmv]; rw [u₁.mem]; exact hI.rep hj2)) fun s₂ ⟨K₂, U₂, lt₂, R₂⟩ => ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | e | rfl | rfl | rfl
      · rw [eA 256 (by simp)]; exact hP.alt
      · rw [e, eA (b3At f) (by simp)]; exact hP.blt
      · rw [u₁.mem]; exact hI.lt hj2 512 (by simp)
      · rw [u₁.mem]; exact hI.lt hj2 544 (by simp)
      · rw [u₁.mem]; exact hI.lt hj2 576 (by simp)
    refine tail_ok h hP hj1 hj (hw₁.of_kp K₂) (by rw [K₂.gpr _ (by decide), c₁])
      ((hI.keep.trans (Kc.of_rest r₁)).trans K₂.kc)
      ((hI.unch.trans (show Unch base [(512, 512), (3840, 256)] s.mem s₂.mem by rw [← u₁.mem]; exact U₂)).cover
        (by decide))
      ((hI.tab.of_mem u₁.rd fun x _ => by rw [u₁.mem]).of_unch K₂.rd (by decide) U₂) (fun _ => lt₂) (fun _ => ?_)
    rw [hjn, ← hAcc_dbl h.nc1]
    rw [hjn] at R₂
    exact R₂
  · -- No doubling.
    obtain hjn : j ≠ nc := of_decide_eq_false hf
    refine WP.block_nil (tail_ok h hP hj1 hj hw₁ c₁ (hI.keep.trans (Kc.of_rest r₁)) (by rw [u₁.mem]; exact hI.unch)
      (hI.tab.of_mem u₁.rd fun x _ => by rw [u₁.mem]) (fun hl => by rw [u₁.mem]; exact hI.lt hl)
      (fun hl => ?_))
    simp only [tmv]
    rw [u₁.mem, ← hAcc_before hj1 hjn]
    exact hI.rep hl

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

/-- The body: `B = k + c₀` at `KC`, then the `2 nc` steps leave `R`
representing `[hHi B]P`, both rounds of the comb. -/
theorem body_ok {C : Curve} {F : Field} {f : CombForm} {P : Point C} {tbl : List (List (Nat × Nat))}
    {nc : Nat} (h : HCfg C F f P tbl nc) {s : State} {base T : Addr} (hw : WsReg s base) (h2 : s.gpr .s4 = T)
    (hT : TabH nc (hWords C.p tbl) s base T) (hz : wordsVal s.mem base 160 4 = 0)
    (hone : wordsVal s.mem base 224 4 = 2 ^ 256 % C.p)
    (ha : tmv C 4 base s 256 = Fin.ofNat C.p C.a) (hb : tmv C 4 base s (b3At f) = Fin.ofNat C.p (f.b3 C.b))
    (hap : wordsVal s.mem base 256 4 < C.p) (hbp : wordsVal s.mem base (b3At f) 4 < C.p)
    {c0 : Nat} (hc0 : c0 + 2 ^ (64 * 4) ≤ 2 ^ (64 * 5)) :
    WP isa (Impl.Ecdsa.RISCV64.CombH.Cfg.body (c4 F) f nc c0) s fun s' =>
      Kc s s' ∧ Unch base bodyW s.mem s'.mem ∧ TabH nc (hWords C.p tbl) s' base T ∧
      (∀ x ∈ [512, 544, 576], wordsVal s'.mem base x 4 < C.p) ∧
      Rep C (tmv C 4 base s' 512) (tmv C 4 base s' 544) (tmv C 4 base s' 576)
        (zmul (hHi (wordsVal s.mem base 1056 4 + c0) 7 2 nc 0) P) := by
  have hn := hw.nowrap
  have hnc := h.nc19
  have hb3 : b3At f = 288 ∨ b3At f = 1344 := by cases f <;> simp [b3At]
  rw [show Impl.Ecdsa.RISCV64.CombH.Cfg.body (c4 F) f nc c0 =
      .seq (.block (Impl.Ecdh.RISCV64.setConst (p256.n + 1) (p256.sl DX) c0 ++
        Impl.Ecdsa.RISCV64.CombH.Cfg.addWords p256 (p256.n + 1) ++ [.li ctr ((2 * nc : Nat) : Int)]))
        (.loop (Impl.Ecdsa.RISCV64.CombH.Cfg.step (c4 F) f nc) more) from rfl,
    show p256.n = 4 from rfl, show p256.sl DX = 608 from rfl, show (4 + 1 : Nat) = 5 from rfl]
  simp only [List.append_assoc]
  refine WP.seq ?_
  -- `c₀` at `DX`.
  refine WP.block_append (WP.mono (VG.Proof.Weierstrass.RISCV64.setConst_ok 5 hw (o := 608) (x := c0) (by decide)
    (by decide)) fun s₁ ⟨r₁, O₁, e₁⟩ => ?_)
  obtain hw₁ := hw.of_rest r₁
  -- `B = k + c₀` at `KC`.
  refine WP.block_append (WP.mono (addWords_ok 5 (by decide) hw₁) fun s₂ ⟨v₂, c₂, r₂, O₂⟩ => ?_)
  obtain hw₂ := hw₁.of_rest r₂
  refine wp_li (by omega_using [hnc]) fun s₃ u₃ => WP.block_nil ?_
  obtain hw₃ : WsReg s₃ base := hw₂.of_kc (Kc.of_rest (u₃.rest (ws := [.s1]) (by decide)))
  obtain m₃ : s₃.mem = s₂.mem := u₃.mem
  obtain U₃ : Unch base [(608, 40), (1536, 40)] s.mem s₃.mem := by rw [m₃]; exact O₁.unch.trans O₂.unch
  obtain e₃ : ∀ d, d + 32 ≤ 608 ∨ 648 ≤ d → d + 32 ≤ 1536 ∨ 1576 ≤ d → d + 32 ≤ 4096 →
      wordsVal s₃.mem base d 4 = wordsVal s.mem base d 4 := fun d h1 h2 h3 =>
    U₃.wordsVal (by simp; omega_using [h1, h2]) (by omega_using [h3])
  obtain hk : wordsVal s₁.mem base 1056 4 = wordsVal s.mem base 1056 4 :=
    O₁.wordsVal (by omega_using []) (by omega_using [])
  obtain hB : bOf s₃.mem base = wordsVal s.mem base 1056 4 + c0 := by
    have hl := wordsVal_lt s.mem base 1056 4
    have hv := wordsVal_lt s₂.mem base 1536 5
    simp only [kLow, show min 5 4 = 4 from rfl, hk] at v₂
    rw [e₁] at v₂
    show wordsVal s₃.mem base 1536 5 = _
    rw [m₃]
    generalize 2 ^ (64 * 5) = W at hc0 v₂ hv
    generalize 2 ^ (64 * 4) = W' at hc0 hl
    rw [Nat.mod_eq_of_lt (show c0 < W by omega_using [hc0, hl])] at v₂
    rcases Nat.lt_or_ge (s₂.gpr .t3).toNat 1 with hc | hc
    · rw [show (s₂.gpr .t3).toNat = 0 by omega_using [hc], Nat.mul_zero, Nat.add_zero] at v₂; exact v₂
    · exfalso
      have : W * 1 ≤ W * (s₂.gpr .t3).toNat := Nat.mul_le_mul_left _ hc
      omega_using [v₂, this, hl, hc0, hv]
  obtain hT₃ : TabH nc (hWords C.p tbl) s₃ base T :=
    hT.of_unch (by rw [u₃.rd, r₂.rd, r₁.rd]) (by decide) U₃
  obtain eA : ∀ d ∈ [256, b3At f], wordsVal s₃.mem base d 4 = wordsVal s.mem base d 4 := by
    intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | e
    · exact e₃ _ (by omega_using []) (by omega_using []) (by omega_using [])
    · rw [e]; rcases hb3 with e' | e' <;> rw [e'] <;>
        exact e₃ _ (by omega_using []) (by omega_using []) (by omega_using [])
  obtain hP : HPre C f base T s₃ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [u₃.other _ (by decide), r₂.gpr _ (by decide), r₁.gpr _ (by decide), h2]
    · rw [e₃ 160 (by omega_using []) (by omega_using []) (by omega_using [])]; exact hz
    · rw [e₃ 224 (by omega_using []) (by omega_using []) (by omega_using [])]; exact hone
    · simp only [tmv]; rw [eA 256 (by simp)]; exact ha
    · simp only [tmv]; rw [eA (b3At f) (by simp)]; exact hb
    · rw [eA 256 (by simp)]; exact hap
    · rw [eA (b3At f) (by simp)]; exact hbp
  obtain hI : HInv C P tbl nc base T s₃ s₃ (2 * nc) :=
    ⟨hw₃, u₃.gpr, Kc.refl _, Unch.refl _ _ _, hT₃, fun hl => absurd hl (Nat.lt_irrefl _),
      fun hl => absurd hl (Nat.lt_irrefl _)⟩
  -- The steps.
  refine countLoop_ok (Inv := fun j s' => HInv C P tbl nc base T s₃ s' j) (n := 2 * nc) (fun j s' hi => hi.ctr)
    (fun j s' h1 h2 hi => step_ok h hP h1 h2 hi) (fun s' hi => ?_) (by omega_using [h.nc1])
    (by omega_using [hnc]) hI
  obtain r₀ : Rest [.t0, .t1, .t2, .t3, .t4] s s₂ := (r₁.mono (by decide)).trans r₂
  refine ⟨(Kc.of_rest r₀).trans ((Kc.of_rest (u₃.rest (ws := [.s1]) (by decide))).trans hi.keep),
    ((U₃.trans hi.unch).cover (by decide)), hi.tab, hi.lt (by omega_using [h.nc1]), ?_⟩
  have hr := hi.rep (by omega_using [h.nc1])
  rw [hAcc_zero _ _ h.nc1, hB] at hr
  exact hr

/-- `n ≤ 2^N` from `n < 2^b`, `b ≤ N`, without evaluating `2^N`. -/
theorem le_two_pow {n b N : Nat} (hn : n < 2 ^ b) (hb : b ≤ N) : n ≤ 2 ^ N :=
  Nat.le_trans (Nat.le_of_lt hn) (Nat.pow_le_pow_right (by decide) hb)

/-- Both rounds of the comb over `B = k + c₀` are `[k]G`, for `1 ≤ k < n`
(`hamb_final`). -/
theorem hamb_rep {C : Curve} {F : Field} {f : CombForm} {P : Point C} {tbl : List (List (Nat × Nat))}
    {nc : Nat} (h : HCfg C F f P tbl nc) {b : Nat} (hnb : C.n < 2 ^ b) (hb : b ≤ 14 * nc) (hodd : C.n % 2 = 1)
    {k : Nat} (hk : k < C.n) :
    zmul (hHi (k + Impl.Ecdsa.RISCV64.CombH.hC0 C.n nc) 7 2 nc 0) P = Spec.Weierstrass.mul k (Spec.Weierstrass.G C) := by
  rw [hHi_zero, show nc * 7 * 2 = 14 * nc by omega_using []]
  exact hamb_final h.law h.hamb.onP h.hamb.dbl h.hamb.ord hk (le_two_pow hnb hb) (by have := h.nc1; omega_using [this])
    hodd

/-- `c₀ + 2²⁵⁶ ≤ 2³²⁰`: `B` fits the five words at `KC`. -/
theorem hC0_fits (n : Nat) {nc : Nat} (hnc : nc ≤ 19) :
    Impl.Ecdsa.RISCV64.CombH.hC0 n nc + 2 ^ (64 * 4) ≤ 2 ^ (64 * 5) := by
  -- The exponents as a variable, so that no power past the elaborator's threshold is evaluated.
  generalize hE : (319 : Nat) = E
  rw [show 64 * 4 = 256 from rfl, show 64 * 5 = E + 1 by omega_using [hE], Nat.pow_succ' (n := E)]
  obtain h1 : Impl.Ecdsa.RISCV64.CombH.hC0 n nc ≤ 2 ^ E := by
    unfold Impl.Ecdsa.RISCV64.CombH.hC0
    have := Nat.pow_le_pow_right (n := 2) (show 0 < 2 by decide) (show 14 * nc ≤ E by omega_using [hnc, hE])
    exact Nat.le_trans (Nat.div_le_self _ _) (Nat.le_trans (Nat.sub_le _ _) (Nat.le_trans (Nat.sub_le _ _) this))
  obtain h2 : 2 ^ 256 ≤ 2 ^ E := Nat.pow_le_pow_right (n := 2) (show 0 < 2 by decide) (by omega_using [hE])
  generalize 2 ^ E = X at h1 h2 ⊢
  omega_using [h1, h2]

end

end VG.Proof.Ecdsa.RISCV64.CombH
