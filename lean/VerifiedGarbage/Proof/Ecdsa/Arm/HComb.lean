module

public import VerifiedGarbage.Impl.Ecdsa.Arm.HComb
public import VerifiedGarbage.Proof.Mont.Arm.Words
public import VerifiedGarbage.Proof.Mont.Words32
public import VerifiedGarbage.Proof.Ecdsa.Arm.Main
public import VerifiedGarbage.Proof.Weierstrass.Arm.TCombH
public import VerifiedGarbage.Proof.Weierstrass.Arm.TCombA
import VerifiedGarbage.Proof.X25519.Arm.Instr
import VerifiedGarbage.Proof.Bignum.Arm.AddCarry
import VerifiedGarbage.Proof.Weierstrass.Arm.Const
import VerifiedGarbage.Proof.Weierstrass.Arm.Copy
import VerifiedGarbage.Proof.Weierstrass.HambFinal
import VerifiedGarbage.Proof.Framework.Arm.Syms
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.Omega

/-!
# `[k]G` by Hamburg's signed comb, from a slot, on 32-bit ARM

`Cfg.addWords` adds numbers of 32-bit words (`addWords_ok`); `Cfg.hPrep`
(`Impl/Ecdsa/Arm/HComb.lean`) leaves the bits of `B = k' + c₀` at `DX`, for
`k' = k` or (`red`) `k mod n` (`hPrep_ok`); `Cfg.hGen`, the comb after it,
meets `GeneratorPost` for `[k]G` (`hGen_ok`), by `combH_ok` and
`hamb_final_mod`.
-/

@[expose] public section

namespace VG.Proof.Ecdsa.Arm

open VG VG.Arm VG.Impl.Ecdsa.Arm VG.Proof.Mont VG.Proof.Mont.Arm
open VG.Impl.Mont.Arm (wb setConst)
open VG.Impl.Weierstrass.Arm (sel bits TCombCfg)
open VG.Proof.Weierstrass VG.Proof.Weierstrass.Arm
open VG.Proof.X25519.Arm (Rest Upd Mupd wp_ldr wp_str wp_mov wp_dp op2_reg op2_imm)
open VG.Proof.Bignum.Arm (wp_adds wp_adc wp_mov_c add_carry adc_zero)

/-- A word's sum with a carry, and the carry out. -/
theorem carry_bits (x y r : BitVec 32) (c : Bool) (hc : c = decide (2 ^ 32 ≤ x.toNat + y.toNat))
    (hr : r.toNat ≤ 1) :
    (x + y).toNat + 2 ^ 32 * (r + 0 + (if c then 1 else 0)).toNat = x.toNat + y.toNat + 2 ^ 32 * r.toNat := by
  rw [adc_zero r c (by omega_using [hr])]
  obtain e := add_carry x y
  subst hc
  by_cases h : 2 ^ 32 ≤ x.toNat + y.toNat
  · simp only [h, decide_true, ↓reduceIte] at e ⊢; omega_using [e]
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte] at e ⊢; omega_using [e]

/-- The start of `Cfg.addWord`: `r4 = [a] + r6`, its carry to `r6`. -/
theorem addIn_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) {a : Nat}
    (ha : a + 4 ≤ size) (h6 : (s.gpr .r6).toNat ≤ 1) :
    WP isa (.block [.ldr .r4 wb a, .adds .r4 .r4 (.reg .r6), .mov .r6 (.imm 0), .adc .r6 .r6 (.imm 0)]) s
      fun t => (t.gpr .r4).toNat + 2 ^ 32 * (t.gpr .r6).toNat = w32 s.mem base a + (s.gpr .r6).toNat ∧
        (t.gpr .r6).toNat ≤ 1 ∧ Rest [.r4, .r6] s t ∧ t.mem = s.mem := by
  refine wp_ldr (hs.off_lt (d := a) (by omega_using [ha])) (hs.ea (by omega_using [ha]))
    (hs.read (d := a) (n := 4) (by omega_using [ha])) fun s₁ u₁ => ?_
  refine wp_adds (op2_reg _ _) fun s₂ u₂ c₂ => ?_
  refine wp_mov_c (op2_imm (by decide)) fun s₃ u₃ c₃ => ?_
  refine wp_adc (op2_imm (by decide)) fun s₄ u₄ _ => WP.block_nil ?_
  obtain r4 : s₄.gpr .r4 = s.mem.readW (off base a) 32 + s.gpr .r6 := by
    rw [u₄.other _ (by decide), u₃.other _ (by decide), u₂.gpr, u₁.gpr, u₁.other _ (by decide)]
  obtain r6 : s₄.gpr .r6 = 0 + 0 + (if s₂.c then 1 else 0) := by rw [u₄.gpr, u₃.gpr, c₃]
  obtain c₂' : s₂.c = decide (2 ^ 32 ≤ (s.mem.readW (off base a) 32).toNat + (s.gpr .r6).toNat) := by
    rw [c₂, u₁.gpr, u₁.other _ (by decide)]
  obtain e := carry_bits _ _ 0 _ c₂' (by decide)
  rw [← r4, ← r6] at e
  obtain hlt := (s.mem.readW (off base a) 32).isLt
  refine ⟨by rw [e]; rfl, ?_, ?_, by rw [u₄.mem, u₃.mem, u₂.mem, u₁.mem]⟩
  · have : (s₄.gpr .r4).toNat + 2 ^ 32 * (s₄.gpr .r6).toNat < 2 ^ 32 + 2 := by
      rw [e]; show _ + _ + 2 ^ 32 * 0 < _; omega_using [hlt, h6]
    omega_using [this]
  · exact (u₁.rest (by simp)).trans ((u₂.rest (by simp)).trans ((u₃.rest (by simp)).trans (u₄.rest (by simp))))

/-- The middle of `Cfg.addWord`, if `b` has the word: `r4 += [b]`, its carry
added to `r6`. -/
theorem addMid_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) {b : Nat} (p : Prop)
    [Decidable p] (hb : p → b + 4 ≤ size) (h6 : (s.gpr .r6).toNat ≤ 1) :
    WP isa (.block (if p then ([.ldr .r5 wb b, .adds .r4 .r4 (.reg .r5), .adc .r6 .r6 (.imm 0)] : List Instr)
        else [])) s
      fun t => (t.gpr .r4).toNat + 2 ^ 32 * (t.gpr .r6).toNat =
          (s.gpr .r4).toNat + 2 ^ 32 * (s.gpr .r6).toNat + (if p then w32 s.mem base b else 0) ∧
        Rest [.r4, .r5, .r6] s t ∧ t.mem = s.mem := by
  by_cases hp : p
  · simp only [hp, ↓reduceIte]
    obtain hb := hb hp
    refine wp_ldr (hs.off_lt (d := b) (by omega_using [hb])) (hs.ea (by omega_using [hb]))
      (hs.read (d := b) (n := 4) (by omega_using [hb])) fun s₁ u₁ => ?_
    refine wp_adds (op2_reg _ _) fun s₂ u₂ c₂ => ?_
    refine wp_adc (op2_imm (by decide)) fun s₃ u₃ _ => WP.block_nil ?_
    obtain r4 : s₃.gpr .r4 = s.gpr .r4 + s.mem.readW (off base b) 32 := by
      rw [u₃.other _ (by decide), u₂.gpr, u₁.gpr, u₁.other _ (by decide)]
    obtain r6 : s₃.gpr .r6 = s.gpr .r6 + 0 + (if s₂.c then 1 else 0) := by
      rw [u₃.gpr, u₂.other _ (by decide), u₁.other _ (by decide)]
    obtain c₂' : s₂.c = decide (2 ^ 32 ≤ (s.gpr .r4).toNat + (s.mem.readW (off base b) 32).toNat) := by
      rw [c₂, u₁.gpr, u₁.other _ (by decide)]
    obtain e := carry_bits _ _ _ _ c₂' h6
    rw [← r4, ← r6] at e
    refine ⟨by show _ = _ + _ + (s.mem.readW (off base b) 32).toNat; rw [e]; omega_using [], ?_,
      by rw [u₃.mem, u₂.mem, u₁.mem]⟩
    exact (u₁.rest (by simp)).trans ((u₂.rest (by simp)).trans (u₃.rest (by simp)))
  · simp only [hp, ↓reduceIte, Nat.add_zero]
    exact WP.block_nil ⟨rfl, Rest.refl _ _, rfl⟩

/-- `[d] = [a] + [b]` (`m` words, `b`'s first `mb`), its carry in `r6`. -/
theorem addWords_ok {size : Nat} {d a b mb : Nat} : ∀ (m : Nat) {s : State} {base : Addr},
    Scr s base size → d + 4 * m ≤ size → a + 4 * m ≤ size → b + 4 * mb ≤ size →
    (d + 4 * m ≤ a ∨ a + 4 * m ≤ d) → (d + 4 * m ≤ b ∨ b + 4 * mb ≤ d) →
    WP isa (.block (Cfg.addWords d a b mb m)) s fun t =>
      val32 t.mem base d m + 2 ^ (32 * m) * (t.gpr .r6).toNat =
          val32 s.mem base a m + val32 s.mem base b (min m mb) ∧
        (t.gpr .r6).toNat ≤ 1 ∧ Rest [.r4, .r5, .r6] s t ∧ Outside base d (4 * m) s.mem t.mem
  | 0, s, base, _, _, _, _, _, _ => by
    rw [Cfg.addWords]
    refine wp_mov (op2_imm (by decide)) fun s₁ u₁ => WP.block_nil ⟨?_, ?_, u₁.rest (by simp), ?_⟩
    · rw [u₁.gpr]; simp only [val32, Nat.zero_min]; rfl
    · rw [u₁.gpr]; decide
    · rw [u₁.mem]; exact Outside.refl _ _ _ _
  | j + 1, s, base, hs, hd, ha, hb, hda, hdb => by
    have hn := hs.nowrap
    have hsm := hs.small
    rw [Cfg.addWords, WP.block_append_iff]
    refine WP.mono (addWords_ok j hs (by omega_using [hd]) (by omega_using [ha]) hb (by omega_using [hda])
      (by omega_using [hdb])) fun s₀ ⟨V, c₀, k₀, O₀⟩ => ?_
    have hs₀ := hs.of_rest k₀ (by decide)
    rw [Cfg.addWord, List.append_assoc, WP.block_append_iff]
    refine WP.mono (addIn_ok hs₀ (a := a + 4 * j) (by omega_using [ha]) c₀) fun s₁ ⟨e₁, c₁, k₁, m₁⟩ => ?_
    have hs₁ := hs₀.of_rest k₁ (by decide)
    rw [WP.block_append_iff]
    refine WP.mono (addMid_ok hs₁ (b := b + 4 * j) (j < mb) (fun h => by omega_using [hb, h]) c₁)
      fun s₂ ⟨e₂, k₂, m₂⟩ => ?_
    have hs₂ := hs₁.of_rest k₂ (by decide)
    refine wp_str (hs.off_lt (d := d + 4 * j) (by omega_using [hd])) (hs₂.ea (by omega_using [hd]))
      (hs₂.write (d := d + 4 * j) (n := 4) (by omega_using [hd])) fun s₃ m₃ => WP.block_nil ?_
    obtain O₃ : Outside base (d + 4 * j) 4 s₂.mem s₃.mem := by
      rw [m₃.mem]; exact writeW32_outside _ _ _ (by omega_using [hd, hn])
    obtain mem₂ : s₂.mem = s₀.mem := by rw [m₂, m₁]
    obtain r6 : s₃.gpr .r6 = s₂.gpr .r6 := by rw [m₃.gpr]
    obtain w₃ : w32 s₃.mem base (d + 4 * j) = (s₂.gpr .r4).toNat := by rw [m₃.mem, w32_write_self]
    obtain v₃ : val32 s₃.mem base d j = val32 s₀.mem base d j := by
      rw [O₃.val32 (.inl (by omega_using [])) (by omega_using [hd, hn]), mem₂]
    obtain wa : w32 s₀.mem base (a + 4 * j) = w32 s.mem base (a + 4 * j) :=
      O₀.w32 (by omega_using [hda]) (by omega_using [ha, hn])
    obtain wb' : (if j < mb then w32 s₁.mem base (b + 4 * j) else 0) =
        (if j < mb then w32 s.mem base (b + 4 * j) else 0) := by
      by_cases h : j < mb
      · simp only [h, ↓reduceIte]; rw [m₁]; exact O₀.w32 (by omega_using [hdb, h]) (by omega_using [hb, hn, h])
      · simp only [h, ↓reduceIte]
    rw [wb', e₁, wa] at e₂
    -- `e₂`: `r4 + 2³² r6 = [a + 4j] + r6₀ + [b + 4j]` (if `j < mb`).
    obtain hlt := (s₂.gpr .r4).isLt
    obtain hal : w32 s.mem base (a + 4 * j) < 2 ^ 32 := (s.mem.readW _ 32).isLt
    obtain hbl : (if j < mb then w32 s.mem base (b + 4 * j) else 0) < 2 ^ 32 := by
      split
      · exact (s.mem.readW _ 32).isLt
      · decide
    obtain c₃ : (s₃.gpr .r6).toNat ≤ 1 := by
      rw [r6]
      by_contra hc
      omega_using [e₂, hlt, hal, hbl, hc, c₀]
    refine ⟨?_, c₃, ((k₀.trans (k₁.mono (by simp))).trans k₂).trans (m₃.rest _), ?_⟩
    · obtain eb : val32 s.mem base b (min (j + 1) mb) =
          val32 s.mem base b (min j mb) + 2 ^ (32 * j) * (if j < mb then w32 s.mem base (b + 4 * j) else 0) := by
        by_cases h : j < mb
        · rw [Nat.min_eq_left (by omega_using [h]), Nat.min_eq_left (by omega_using [h]), val32_succ]
          simp only [h, ↓reduceIte]
        · rw [Nat.min_eq_right (by omega_using [h]), Nat.min_eq_right (by omega_using [h])]
          simp only [h, ↓reduceIte, Nat.mul_zero, Nat.add_zero]
      rw [val32_succ, val32_succ, eb, v₃, w₃, r6, pow32_succ]
      generalize (s₂.gpr .r4).toNat = x at e₂ ⊢
      generalize (s₂.gpr .r6).toNat = y at e₂ ⊢
      generalize (if j < mb then w32 s.mem base (b + 4 * j) else 0) = z at e₂ ⊢
      generalize 2 ^ (32 * j) = P at V ⊢
      obtain e := congrArg (P * ·) e₂
      simp only [Nat.mul_add] at e
      rw [show 2 ^ 32 * P * y = P * (2 ^ 32 * y) by rw [Nat.mul_comm (2 ^ 32), Nat.mul_assoc]]
      omega_using [e, V]
    · obtain O₃' : Outside base d (4 * (j + 1)) s₀.mem s₃.mem := by
        rw [← mem₂]; exact O₃.mono (by omega_using []) (by omega_using [])
      exact (O₀.mono (Nat.le_refl _) (by omega_using [])).trans O₃'

variable {c : Cfg}

/-- `0 - r6` for a carry `r6`: all ones for a carry, zero for none. -/
theorem carry_mask {r : BitVec 32} (h : r.toNat ≤ 1) : ∃ b : Bool, r.toNat = b.toNat ∧
    VG.Proof.X25519.Arm.dpVal .sub 0 r = if b then BitVec.allOnes 32 else 0 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with e | e
  · obtain rfl : r = 0 := BitVec.eq_of_toNat_eq (by rw [e]; rfl)
    exact ⟨false, rfl, by decide⟩
  · obtain rfl : r = 1 := BitVec.eq_of_toNat_eq (by rw [e]; rfl)
    exact ⟨true, rfl, by decide⟩

/-- `k mod n` into `TX`, for `k < 2n` at `src`: what changes is `DX` and `TX`. -/
theorem hRed_ok (hc : CfgOk c) {s : State} {base : Addr} (hs : Scr s base size) {src k : Nat}
    (hsrc1 : PT < src) (hsrc2 : src < 45) (hk : sv c base s src = k) (hk2 : k < 2 * c.C.n) :
    WP isa (.block (c.hRed src)) s fun t =>
      sv c base t TX = k % c.C.n ∧ Rest [.r4, .r5, .r6, .r10] s t ∧
      Unch base [(c.sl DX, 8 * c.n), (c.sl TX, 8 * c.n)] s.mem t.mem := by
  have h7 := hc.n10
  have h0 := hc.n0
  have hn := hs.nowrap
  have hnl := hc.n_lt
  have hn3 := hc.n_ge
  obtain eDX : c.sl DX = 64 + 8 * c.n * 17 := sl_eq c DX
  obtain eTX : c.sl TX = 64 + 8 * c.n * 20 := sl_eq c TX
  obtain eS : c.sl src = 64 + 8 * c.n * src := sl_eq c src
  obtain hPT : PT = 30 := rfl
  obtain hs1 : 8 * c.n * 31 ≤ 8 * c.n * src := Nat.mul_le_mul_left _ (by omega_using [hsrc1, hPT])
  obtain hs2 : 8 * c.n * src ≤ 8 * c.n * 44 := Nat.mul_le_mul_left _ (by omega_using [hsrc2])
  obtain hsz : size = 4096 := rfl
  obtain e2n : 32 * (2 * c.n) = 64 * c.n := by omega_using []
  unfold Cfg.hRed
  simp only [List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (setConst_ok hs (n := c.n) (o := c.sl DX) (x := 2 ^ (64 * c.n) - c.C.n)
    (by omega_using [eDX, hsz, h7]) (by omega_using [hnl, hn3])) fun s₁ ⟨v₁, k₁, o₁⟩ => ?_
  have hs₁ := hs.of_rest k₁ (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (addWords_ok (d := c.sl TX) (a := c.sl src) (b := c.sl DX) (mb := 2 * c.n) (2 * c.n) hs₁
    (by omega_using [eTX, hsz, h7]) (by omega_using [eS, hs2, hsz, h7]) (by omega_using [eDX, hsz, h7])
    (.inl (by omega_using [eTX, eS, hs1])) (.inr (by omega_using [eTX, eDX])))
    fun s₂ ⟨v₂, c₂, k₂, o₂⟩ => ?_
  have hs₂ := hs₁.of_rest k₂ (by decide)
  simp only [List.cons_append, List.nil_append]
  refine wp_mov (op2_imm (by decide)) fun s₃ u₃ => wp_dp (op2_reg _ _) fun s₄ u₄ => ?_
  obtain ⟨b, eb, mb⟩ := carry_mask c₂
  obtain m₄ : s₄.gpr .r10 = if b then BitVec.allOnes 32 else 0 := by
    rw [u₄.gpr, u₃.gpr, u₃.other _ (by decide), mb]
  obtain k₄ : Rest [.r4, .r5, .r6, .r10] s s₄ :=
    ((k₁.mono (by simp)).trans (k₂.mono (by simp))).trans ((u₃.rest (by simp)).trans (u₄.rest (by simp)))
  have hs₄ := hs.of_rest k₄ (by decide)
  obtain mem₄ : s₄.mem = s₂.mem := by rw [u₄.mem, u₃.mem]
  refine WP.mono (sel_ok b (2 * c.n) hs₄ m₄ (o := c.sl TX) (a := c.sl src) (b := c.sl TX)
    (by omega_using [eTX, hsz, h7]) (by omega_using [eS, hs2, hsz, h7]) (by omega_using [eTX, hsz, h7])
    (.inl (by omega_using [eTX, eS, hs1])) (.inl (Nat.le_refl _))) fun t ⟨vt, kt, ot⟩ => ⟨?_, k₄.trans (kt.mono (by simp)), ?_⟩
  · -- The values: `T + 2^(64 n) c = k + 2^(64 n) - n`.
    obtain vS₁ : val32 s₁.mem base (c.sl src) (2 * c.n) = k := by
      rw [o₁.val32 (.inr (by omega_using [eDX, eS, hs1])) (by omega_using [eS, hs2, hsz, h7, hn]),
        ← wordsVal_eq_val32]
      exact hk
    obtain vS : val32 s₂.mem base (c.sl src) (2 * c.n) = k := by
      rw [o₂.val32 (.inr (by omega_using [eTX, eS, hs1])) (by omega_using [eS, hs2, hsz, h7, hn])]
      exact vS₁
    obtain vD : val32 s₁.mem base (c.sl DX) (2 * c.n) = 2 ^ (64 * c.n) - c.C.n := by
      rw [← wordsVal_eq_val32]; exact v₁
    rw [Nat.min_self, vD, vS₁, e2n, eb] at v₂
    obtain hT := val32_lt s₂.mem base (c.sl TX) (2 * c.n)
    rw [e2n] at hT
    show wordsVal t.mem base (c.sl TX) c.n = k % c.C.n
    rw [wordsVal_eq_val32, vt, mem₄, vS]
    generalize val32 s₂.mem base (c.sl TX) (2 * c.n) = T at v₂ hT ⊢
    generalize 2 ^ (64 * c.n) = P at v₂ hT hnl
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.toNat_false, Nat.mul_zero, Nat.add_zero] at v₂ ⊢
      exact (Nat.mod_eq_of_lt (by omega_using [v₂, hT, hnl])).symm
    · simp only [↓reduceIte, Bool.toNat_true, Nat.mul_one] at v₂ ⊢
      rw [Nat.mod_eq_sub_mod (by omega_using [v₂, hT, hnl]), Nat.mod_eq_of_lt (by omega_using [hk2])]
      omega_using [v₂, hT, hnl]
  · have ot' : Unch base [(c.sl TX, 4 * (2 * c.n))] s₂.mem t.mem := by rw [← mem₄]; exact ot.unch
    refine ((o₁.unch.trans o₂.unch).trans ot').cover fun w hw => ?_
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact ⟨_, List.mem_cons_self .., Nat.le_refl _, Nat.le_refl _⟩
    · exact ⟨(c.sl TX, 8 * c.n), by simp, Nat.le_refl _, by dsimp only; omega_using []⟩
    · exact ⟨(c.sl TX, 8 * c.n), by simp, Nat.le_refl _, by dsimp only; omega_using []⟩

/-- `B = k + c₀` into `ACC` and `PT`'s first word (`n + 1` words), from `k`
at `a` and `c₀` set at `DX`: what changes is `DX` and `ACC`, each `n + 1`
words. -/
theorem hSum_ok (hc : CfgOk c) {s : State} {base : Addr} (hs : Scr s base size) {N a k : Nat}
    (ha1 : c.sl a + 8 * c.n ≤ size) (haD : c.sl DX + 8 * (c.n + 1) ≤ c.sl a)
    (haA : c.sl a + 8 * c.n ≤ c.sl ACC ∨ c.sl ACC + 8 * (c.n + 1) ≤ c.sl a) (hk : sv c base s a = k)
    (hc0 : c.hC0 N < 2 ^ (64 * (c.n + 1))) (hB : k + c.hC0 N < 2 ^ (64 * (c.n + 1))) :
    WP isa (.block (c.hSum N a)) s fun t =>
      wordsVal t.mem base (c.sl ACC) (c.n + 1) = k + c.hC0 N ∧ Rest [.r4, .r5, .r6] s t ∧
      Unch base [(c.sl DX, 8 * (c.n + 1)), (c.sl ACC, 8 * (c.n + 1))] s.mem t.mem := by
  have h7 := hc.n10
  have h0 := hc.n0
  have hn := hs.nowrap
  obtain eDX : c.sl DX = 64 + 8 * c.n * 17 := sl_eq c DX
  obtain eACC : c.sl ACC = 64 + 8 * c.n * 29 := sl_eq c ACC
  obtain hsz : size = 4096 := rfl
  obtain e2n : 2 * (c.n + 1) = 2 * c.n + 2 := by omega_using []
  obtain e2p : 32 * (2 * c.n + 2) = 64 * (c.n + 1) := by omega_using []
  unfold Cfg.hSum
  rw [WP.block_append_iff]
  refine WP.mono (setConst_ok hs (n := c.n + 1) (o := c.sl DX) (x := c.hC0 N)
    (by omega_using [eDX, hsz, h7]) hc0) fun s₁ ⟨v₁, k₁, o₁⟩ => ?_
  have hs₁ := hs.of_rest k₁ (by decide)
  refine WP.mono (addWords_ok (d := c.sl ACC) (a := c.sl DX) (b := c.sl a) (mb := 2 * c.n) (2 * c.n + 2) hs₁
    (by omega_using [eACC, hsz, h7]) (by omega_using [eDX, hsz, h7]) (by omega_using [ha1])
    (.inr (show c.sl DX + 4 * (2 * c.n + 2) ≤ c.sl ACC by omega_using [eACC, eDX, h0])) (by omega_using [haA]))
    fun t ⟨vt, ct, kt, ot⟩ => ⟨?_, ?_, ?_⟩
  · obtain vS : val32 s₁.mem base (c.sl a) (2 * c.n) = k := by
      rw [o₁.val32 (.inr (by omega_using [haD])) (by omega_using [ha1, hsz, hn]), ← wordsVal_eq_val32]
      exact hk
    obtain vD : val32 s₁.mem base (c.sl DX) (2 * c.n + 2) = c.hC0 N := by
      rw [← e2n, ← wordsVal_eq_val32]; exact v₁
    rw [Nat.min_eq_right (by omega_using []), vD, vS, e2p] at vt
    rw [wordsVal_eq_val32, e2n]
    generalize val32 t.mem base (c.sl ACC) (2 * c.n + 2) = T at vt ⊢
    generalize (t.gpr .r6).toNat = r at vt ct
    generalize 2 ^ (64 * (c.n + 1)) = P at vt hB
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ct with rfl | rfl
    · omega_using [vt]
    · omega_using [vt, hB]
  · exact (k₁.mono (by simp)).trans kt
  · refine (o₁.unch.trans ot.unch).cover fun w hw => ?_
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact ⟨_, List.mem_cons_self .., Nat.le_refl _, Nat.le_refl _⟩
    · exact ⟨(c.sl ACC, 8 * (c.n + 1)), by simp, Nat.le_refl _, by dsimp only; omega_using []⟩

/-- What `Cfg.hPrep` writes: the table of bits at `DX` (over `DX`'s `n + 1`
words), `TX`, and `ACC` with `PT`'s first word. -/
abbrev hPrepW (c : Cfg) : List (Nat × Nat) :=
  [(c.sl DX, 64 * (c.n + 1)), (c.sl TX, 8 * c.n), (c.sl ACC, 8 * (c.n + 1))]

/-- `Cfg.hPrep`: the bits of `B = k' + c₀` at `DX`, for `k' = k` or (`red`)
`k mod n`. -/
theorem hPrep_ok (hc : CfgOk c) (hn2 : 2 ≤ c.n) {s : State} {base : Addr} (hs : Scr s base size)
    (hf : Far s base 8192) {N src k : Nat} {red : Bool} (hsrc1 : PT < src) (hsrc2 : src < 45)
    (hk : sv c base s src = k) (hk2 : red = true → k < 2 * c.C.n)
    (hc0 : c.hC0 N < 2 ^ (64 * (c.n + 1)))
    (hB : (if red then k % c.C.n else k) + c.hC0 N < 2 ^ (64 * (c.n + 1))) :
    WP isa (c.hPrep N red src) s fun t =>
      (∀ q < 64 * (c.n + 1), t.mem (off base (c.sl DX + q)) =
        if ((if red then k % c.C.n else k) + c.hC0 N).testBit q then 1 else 0) ∧
      Rest [.r4, .r5, .r6, .r7, .r10, .r11] s t ∧ Unch base (hPrepW c) s.mem t.mem := by
  have h7 := hc.n10
  have hn := hs.nowrap
  obtain eDX : c.sl DX = 64 + 8 * c.n * 17 := sl_eq c DX
  obtain eTX : c.sl TX = 64 + 8 * c.n * 20 := sl_eq c TX
  obtain eACC : c.sl ACC = 64 + 8 * c.n * 29 := sl_eq c ACC
  obtain eS : c.sl src = 64 + 8 * c.n * src := sl_eq c src
  obtain hPT : PT = 30 := rfl
  obtain hs1 : 8 * c.n * 31 ≤ 8 * c.n * src := Nat.mul_le_mul_left _ (by omega_using [hsrc1, hPT])
  obtain hs2 : 8 * c.n * src ≤ 8 * c.n * 44 := Nat.mul_le_mul_left _ (by omega_using [hsrc2])
  obtain hsz : size = 4096 := rfl
  obtain sum : WP isa (.block (if red then c.hRed src ++ c.hSum N TX else c.hSum N src)) s fun u =>
      wordsVal u.mem base (c.sl ACC) (c.n + 1) = (if red then k % c.C.n else k) + c.hC0 N ∧
      Rest [.r4, .r5, .r6, .r10] s u ∧
      Unch base [(c.sl DX, 8 * (c.n + 1)), (c.sl TX, 8 * c.n), (c.sl ACC, 8 * (c.n + 1))] s.mem u.mem := by
    cases red
    · simp only [Bool.false_eq_true, ↓reduceIte] at hB ⊢
      refine WP.mono (hSum_ok hc hs (a := src) (by omega_using [eS, hs2, hsz, h7]) (by omega_using [eDX, eS, hs1, hn2])
        (.inr (by omega_using [eACC, eS, hs1, hn2])) hk hc0 hB) fun t ⟨v, kt, ot⟩ =>
        ⟨v, kt.mono (by simp), ot.mono fun w hw => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hw ⊢; rcases hw with h | h <;> simp only [h, true_or, or_true]⟩
    · simp only [↓reduceIte] at hB ⊢
      rw [WP.block_append_iff]
      refine WP.mono (hRed_ok hc hs hsrc1 hsrc2 hk (hk2 rfl)) fun u ⟨vu, ku, ou⟩ => ?_
      refine WP.mono (hSum_ok hc (hs.of_rest ku (by decide)) (a := TX) (by omega_using [eTX, hsz, h7])
        (by omega_using [eDX, eTX, hn2]) (.inl (by omega_using [eTX, eACC, hn2])) vu hc0 hB) fun t ⟨v, kt, ot⟩ =>
        ⟨v, ku.trans (kt.mono (by simp)), (ou.trans ot).cover fun w hw => ?_⟩
      simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl
      · exact ⟨_, List.mem_cons_self .., Nat.le_refl _, by dsimp only; omega_using []⟩
      · exact ⟨(c.sl TX, 8 * c.n), by simp, Nat.le_refl _, Nat.le_refl _⟩
      · exact ⟨_, List.mem_cons_self .., Nat.le_refl _, Nat.le_refl _⟩
      · exact ⟨(c.sl ACC, 8 * (c.n + 1)), by simp, Nat.le_refl _, Nat.le_refl _⟩
  obtain en : ∀ n < 10, encodable (BitVec.ofNat 32 (8 * (n + 1))) = true := by decide
  unfold Cfg.hPrep
  refine WP.seq (WP.mono sum fun u ⟨vu, ku, ou⟩ => ?_)
  refine WP.mono (bits_ok (hs.of_rest ku (by decide)) (hf.of_rest ku) (n := c.n + 1) (src := c.sl ACC)
    (dst := c.sl DX) (by omega_using []) (by omega_using [eACC, hsz, h7]) (by omega_using [eDX, h7])
    (by omega_using [eDX, h7]) (by omega_using [eDX]) (.inr (by omega_using [eDX, eACC, hn2])) (en _ h7))
    fun t ⟨bt, kt, ot⟩ => ⟨fun q hq => ?_, ?_, ?_⟩
  · rw [bt q hq, vu]
  · exact (ku.mono (by simp)).trans (kt.mono (by simp))
  · refine (ou.trans ot.unch).cover fun w hw => ?_
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact ⟨_, List.mem_cons_self .., Nat.le_refl _, by dsimp only; omega_using [hn2]⟩
    · exact ⟨(c.sl TX, 8 * c.n), by simp, Nat.le_refl _, Nat.le_refl _⟩
    · exact ⟨(c.sl ACC, 8 * (c.n + 1)), by simp, Nat.le_refl _, Nat.le_refl _⟩
    · exact ⟨_, List.mem_cons_self .., Nat.le_refl _, Nat.le_refl _⟩

/-- `hPrepW` slot by slot: twelve from `DX`, `ACC` and `PT`, and `TX`. -/
abbrev hPrepWf (c : Cfg) : List (Nat × Nat) :=
  (List.range 12).map (fun i => (c.sl DX + 8 * c.n * i, 8 * c.n)) ++
    (List.range 2).map (fun i => (c.sl ACC + 8 * c.n * i, 8 * c.n)) ++ [(c.sl TX, 8 * c.n)]

theorem unch_hPrepWf (hn2 : 2 ≤ c.n) {base : Addr} {m m' : Mem} (h : Unch base (hPrepW c) m m') :
    Unch base (hPrepWf c) m m' := by
  have h1 : Unch base ([] ++ (c.sl DX, 8 * c.n * 12) :: [(c.sl ACC, 8 * c.n * 2), (c.sl TX, 8 * c.n)]) m m' :=
    h.cover fun w hw => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl
      · exact ⟨(c.sl DX, 8 * c.n * 12), by simp, Nat.le_refl _, by dsimp only; omega_using [hn2]⟩
      · exact ⟨(c.sl TX, 8 * c.n), by simp, Nat.le_refl _, Nat.le_refl _⟩
      · exact ⟨(c.sl ACC, 8 * c.n * 2), by simp, Nat.le_refl _, by dsimp only; omega_using [hn2]⟩
  have h2 := unch_runs h1
  rw [List.nil_append] at h2
  exact unch_runs (V := (List.range 12).map (fun i => (c.sl DX + 8 * c.n * i, 8 * c.n))) h2

/-- What the generator may write, as slots: the ladder's, then `ACC` and
`PT`. -/
abbrev genW (c : Cfg) : List (Nat × Nat) :=
  slWkP c [RX, RY, RZ, T0, T1, T2, T3, T4, T5, DX, DY, DZ, T0, T1, T2, T3, T4, T5, TX, TY, TZ, TMP] ++
    slW c [ACC, PT]

theorem genW_sub (c : Cfg) :
    ∀ w ∈ genW c, w ∈ VG.Proof.Weierstrass.Arm.Point.ladWp c.ladderCfg c.wk ++ genX c := by
  intro w hw
  rcases List.mem_append.mp hw with h | h
  · exact List.mem_append_left _ (by rw [VG.Proof.Weierstrass.Arm.Point.ladWp, ladWx_eq]; exact h)
  · exact List.mem_append_right _ (List.mem_append_left _ h)

section
open VG.Proof.Weierstrass.Arm.TComb VG.Proof.Weierstrass.Arm.TCombH Spec.Weierstrass
/-- `GeneratorPost`, with the generator's writes within `W`. -/
def GeneratorPostW (c : Cfg) (base : Addr) (k : Nat) (W : List (Nat × Nat)) (s t : State) : Prop :=
  Rest powClob s t ∧ Unch base W s.mem t.mem ∧ ModOkW c.MP' size c.C.p t.mem base ∧
  (∀ x ∈ [c.sl RX,c.sl RY,c.sl RZ],wordsVal t.mem base x c.n<c.C.p) ∧
  Rep c.C (tmv c.C c.n base t (c.sl RX)) (tmv c.C c.n base t (c.sl RY))
    (tmv c.C c.n base t (c.sl RZ)) (mul k (G c.C))

theorem GeneratorPostW.post {c : Cfg} {base : Addr} {k : Nat} {W : List (Nat × Nat)} {s t : State}
    (hW : ∀ w ∈ W, ∃ v ∈ VG.Proof.Weierstrass.Arm.Point.ladWp c.ladderCfg c.wk ++ genX c,
      v.1 ≤ w.1 ∧ w.1 + w.2 ≤ v.1 + v.2)
    (h : GeneratorPostW c base k W s t) : GeneratorPost c base k s t :=
  ⟨h.1, h.2.1.cover hW, h.2.2⟩

theorem genW_cover (c : Cfg) : ∀ w ∈ genW c, ∃ v ∈ VG.Proof.Weierstrass.Arm.Point.ladWp c.ladderCfg c.wk ++ genX c,
    v.1 ≤ w.1 ∧ w.1 + w.2 ≤ v.1 + v.2 :=
  fun w hw => ⟨w, genW_sub c w hw, Nat.le_refl _, Nat.le_refl _⟩


/-- `[k]G` by `Cfg.hGen`: the bits of `B = k' + c₀` at `DX`, for `k' = k` or
(`red`) `k mod n`, then Hamburg's comb of `K`, which leaves `[2 B + 1 - 2^N]P
= [k]G` in `R` (`hamb_final_mod`). -/
theorem hGen_ok (hc : CfgOk c) (hn2 : 2 ≤ c.n) {K : TCombCfg} {P : Spec.Weierstrass.Point c.C}
    {tbl : List (List (Nat × Nat))} {st : Nat} (h : HConfig K c.C P tbl st (c.sl DX)) (hC : Law c.C)
    (hL : K.L = c.ladderCfg) (hz : K.zero = c.sl ZERO)
    (hcover : ∀ w ∈ hPrepWf c ++ writes K, ∃ v ∈ genW c, v.1 ≤ w.1 ∧ w.1 + w.2 ≤ v.1 + v.2)
    (hNn : K.w * st * K.J ≤ 64 * (c.n + 1)) (hN1 : 1 ≤ K.w * st * K.J) (hlenN : 8 * c.C.len ≤ K.w * st * K.J)
    {s : State} {base T : Addr} (hs : Scr s base size) (hf : Far s base 8192) {g : Reg → BitVec 32}
    (F : Fixed c base g s.mem) (ht : TableMem s T (tableWords K c.C tbl))
    (sym : State.addr (s.syms K.tsym) = T)
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K c.C tbl).length⟩ ⟨base, 4096⟩)
    {src k : Nat} {red : Bool} (hsrc1 : PT < src) (hsrc2 : src < 45) (hk : sv c base s src = k)
    (hk2 : red = true → k < 2 * c.C.n)
    (hk' : (if red then k % c.C.n else k) < c.C.n ∨
      ((if red then k % c.C.n else k) < 2 ^ (8 * c.C.len) ∧ 8 * c.C.len < K.w * st * K.J)) :
    WP isa (c.hGen K st red src) s (GeneratorPost c base k s) := by
  have h7 := hc.n10
  have hnw := hs.nowrap
  have hpw : 2 ^ (K.w * st * K.J) ≤ 2 ^ (64 * (c.n + 1)) := Nat.pow_le_pow_right (by decide) hNn
  have hNC : c.C.n ≤ 2 ^ (K.w * st * K.J) :=
    Nat.le_of_lt (Nat.lt_of_lt_of_le hc.n_enc (Nat.pow_le_pow_right (by decide) hlenN))
  have hB : (if red then k % c.C.n else k) + c.hC0 (K.w * st * K.J) < 2 ^ (K.w * st * K.J) := by
    have hpow : 2 ^ (K.w * st * K.J) = 2 * 2 ^ (K.w * st * K.J - 1) := by
      rw [← Nat.pow_succ']; congr 1; omega_using [hN1]
    have hk'' : (if red then k % c.C.n else k) < c.C.n ∨
        (if red then k % c.C.n else k) < 2 ^ (K.w * st * K.J - 1) :=
      hk'.imp_right fun ⟨a, b⟩ => Nat.lt_of_lt_of_le a (Nat.pow_le_pow_right (by decide) (by omega_using [b]))
    unfold Cfg.hC0
    generalize (if red then k % c.C.n else k) = k' at hk'' ⊢
    omega_using [hk'', hNC, hpow]
  obtain eDX : c.sl DX = 64 + 8 * c.n * 17 := sl_eq c DX
  obtain eTX : c.sl TX = 64 + 8 * c.n * 20 := sl_eq c TX
  obtain eACC : c.sl ACC = 64 + 8 * c.n * 29 := sl_eq c ACC
  obtain e12 : c.sl 12 = 64 + 8 * c.n * 12 := sl_eq c 12
  obtain hsz : size = 4096 := rfl
  unfold Cfg.hGen
  refine WP.seq (WP.mono_syms (hPrep_ok hc hn2 hs hf hsrc1 hsrc2 hk hk2
    (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) (Nat.lt_of_lt_of_le hB hpw)) (Nat.lt_of_lt_of_le hB hpw))
    fun u ⟨bu, ku, ou⟩ syu => ?_)
  have hsu := hs.of_rest ku (by decide)
  have hfu := hf.of_rest ku
  obtain hWF : FixedOk c (hPrepW c) := fun w hw => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl <;> exact .inr (by dsimp only; omega_using [eDX, eTX, eACC, e12])
  have Fu := F.unch h7 hnw hWF ou
  obtain frame : Frame [⟨base, 4096⟩] s.mem u.mem := outside_frame
    (ou.outside (o := 0) (n := 4096) fun w hw => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl <;> exact ⟨Nat.zero_le _, by dsimp only; omega_using [eDX, eTX, eACC, h7]⟩)
    (Nat.le_refl _)
  have htu := ht.of_frame (by rw [ku.rd, ku.wr]) frame (by simpa only [List.mem_singleton, forall_eq] using hd)
  have hkk : (if red then k % c.C.n else k) % c.C.n = k % c.C.n := by
    cases red <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.mod_mod]
  refine WP.mono (combH_ok K h hC hsu hfu htu (by rw [syu]; exact sym) hd (by rw [hz, hL]; exact Fu.zero)
    (fun q hq => bu q (Nat.lt_of_lt_of_le hq hNn)) (by rw [hL]; exact Fu.ap) (by rw [hL]; exact Fu.b3p)
    (bm := c.mont c.C.b) (by rw [hL]; rfl))
    fun t ⟨rk, ut, lt, rep⟩ => ?_
  have UW := ((unch_hPrepWf hn2 ou).trans ut).cover hcover
  have Ft := F.unch h7 hnw ((fixedOk_slWkP h7 (by decide)).append (fixedOk_slW (by decide))) UW
  refine ⟨(ku.mono (by simp [powClob, VG.Proof.Mont.Arm.clob])).trans rk, UW.mono (genW_sub c),
    modP_of hc Ft.mp, by rw [hL] at lt; exact lt, ?_⟩
  rw [hL, hHi_zero, Nat.mul_assoc K.J, Nat.mul_comm K.J] at rep
  unfold Cfg.hC0 at rep
  rw [hamb_final_mod hC h.hamb.onP h.hamb.dbl h.hamb.ord (by unfold Cfg.hC0 at hB; exact hB) hNC hN1
    hc.n_odd hkk] at rep
  exact rep


/-- `[k]G` by `Cfg.hGenA`: `hGen_ok`, by the comb with incomplete additions (`combB_ok`), for a
curve `HSafe` holds of. `[k]G` by `Cfg.hGen`: the bits of `B = k' + c₀` at `DX`, for `k' = k` or
(`red`) `k mod n`, then Hamburg's comb of `K`, which leaves `[2 B + 1 - 2^N]P
= [k]G` in `R` (`hamb_final_mod`). -/
theorem hGenA_ok (hc : CfgOk c) (hn2 : 2 ≤ c.n) {K : TCombCfg} {P : Spec.Weierstrass.Point c.C}
    {tbl : List (List (Nat × Nat))} {st : Nat} (h : HConfig K c.C P tbl st (c.sl DX)) (hC : Law c.C)
    (hS : VG.Proof.Weierstrass.HSafe c.C K.J K.w st)
    (encTop : encodable (BitVec.ofNat 32 (4194304 * st)) = true)
    (hL : K.L = c.ladderCfg) (hz : K.zero = c.sl ZERO)
    (hcover : ∀ w ∈ hPrepWf c ++ writes K, ∃ v ∈ genW c, v.1 ≤ w.1 ∧ w.1 + w.2 ≤ v.1 + v.2)
    (hNn : K.w * st * K.J ≤ 64 * (c.n + 1)) (hN1 : 1 ≤ K.w * st * K.J) (hlenN : 8 * c.C.len ≤ K.w * st * K.J)
    {s : State} {base T : Addr} (hs : Scr s base size) (hf : Far s base 8192) {g : Reg → BitVec 32}
    (F : Fixed c base g s.mem) (ht : TableMem s T (tableWords K c.C tbl))
    (sym : State.addr (s.syms K.tsym) = T)
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K c.C tbl).length⟩ ⟨base, 4096⟩)
    {src k : Nat} {red : Bool} (hsrc1 : PT < src) (hsrc2 : src < 45) (hk : sv c base s src = k)
    (hk2 : red = true → k < 2 * c.C.n)
    (hk' : (if red then k % c.C.n else k) < c.C.n ∨
      ((if red then k % c.C.n else k) < 2 ^ (8 * c.C.len) ∧ 8 * c.C.len < K.w * st * K.J)) :
    WP isa (c.hGenA K st red src) s (GeneratorPostW c base k (genW c) s) := by
  have h7 := hc.n10
  have hnw := hs.nowrap
  have hpw : 2 ^ (K.w * st * K.J) ≤ 2 ^ (64 * (c.n + 1)) := Nat.pow_le_pow_right (by decide) hNn
  have hNC : c.C.n ≤ 2 ^ (K.w * st * K.J) :=
    Nat.le_of_lt (Nat.lt_of_lt_of_le hc.n_enc (Nat.pow_le_pow_right (by decide) hlenN))
  have hB : (if red then k % c.C.n else k) + c.hC0 (K.w * st * K.J) < 2 ^ (K.w * st * K.J) := by
    have hpow : 2 ^ (K.w * st * K.J) = 2 * 2 ^ (K.w * st * K.J - 1) := by
      rw [← Nat.pow_succ']; congr 1; omega_using [hN1]
    have hk'' : (if red then k % c.C.n else k) < c.C.n ∨
        (if red then k % c.C.n else k) < 2 ^ (K.w * st * K.J - 1) :=
      hk'.imp_right fun ⟨a, b⟩ => Nat.lt_of_lt_of_le a (Nat.pow_le_pow_right (by decide) (by omega_using [b]))
    unfold Cfg.hC0
    generalize (if red then k % c.C.n else k) = k' at hk'' ⊢
    omega_using [hk'', hNC, hpow]
  obtain eDX : c.sl DX = 64 + 8 * c.n * 17 := sl_eq c DX
  obtain eTX : c.sl TX = 64 + 8 * c.n * 20 := sl_eq c TX
  obtain eACC : c.sl ACC = 64 + 8 * c.n * 29 := sl_eq c ACC
  obtain e12 : c.sl 12 = 64 + 8 * c.n * 12 := sl_eq c 12
  obtain hsz : size = 4096 := rfl
  unfold Cfg.hGenA
  refine WP.seq (WP.mono_syms (hPrep_ok hc hn2 hs hf hsrc1 hsrc2 hk hk2
    (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) (Nat.lt_of_lt_of_le hB hpw)) (Nat.lt_of_lt_of_le hB hpw))
    fun u ⟨bu, ku, ou⟩ syu => ?_)
  have hsu := hs.of_rest ku (by decide)
  have hfu := hf.of_rest ku
  obtain hWF : FixedOk c (hPrepW c) := fun w hw => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl <;> exact .inr (by dsimp only; omega_using [eDX, eTX, eACC, e12])
  have Fu := F.unch h7 hnw hWF ou
  obtain frame : Frame [⟨base, 4096⟩] s.mem u.mem := outside_frame
    (ou.outside (o := 0) (n := 4096) fun w hw => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl <;> exact ⟨Nat.zero_le _, by dsimp only; omega_using [eDX, eTX, eACC, h7]⟩)
    (Nat.le_refl _)
  have htu := ht.of_frame (by rw [ku.rd, ku.wr]) frame (by simpa only [List.mem_singleton, forall_eq] using hd)
  have hkk : (if red then k % c.C.n else k) % c.C.n = k % c.C.n := by
    cases red <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.mod_mod]
  refine WP.mono (VG.Proof.Weierstrass.Arm.TCombA.combB_ok K h hC hS encTop hsu hfu htu (by rw [syu]; exact sym) hd (by rw [hz, hL]; exact Fu.zero)
    (fun q hq => bu q (Nat.lt_of_lt_of_le hq hNn)) (by rw [hL]; exact Fu.ap) (by rw [hL]; exact Fu.b3p)
    (bm := c.mont c.C.b) (by rw [hL]; rfl))
    fun t ⟨rk, ut, lt, rep⟩ => ?_
  have UW := ((unch_hPrepWf hn2 ou).trans ut).cover hcover
  have Ft := F.unch h7 hnw ((fixedOk_slWkP h7 (by decide)).append (fixedOk_slW (by decide))) UW
  refine ⟨(ku.mono (by simp [powClob, VG.Proof.Mont.Arm.clob])).trans rk, UW,
    modP_of hc Ft.mp, by rw [hL] at lt; exact lt, ?_⟩
  rw [hL, hHi_zero, Nat.mul_assoc K.J, Nat.mul_comm K.J] at rep
  unfold Cfg.hC0 at rep
  rw [hamb_final_mod hC h.hamb.onP h.hamb.dbl h.hamb.ord (by unfold Cfg.hC0 at hB; exact hB) hNC hN1
    hc.n_odd hkk] at rep
  exact rep

end

end VG.Proof.Ecdsa.Arm
