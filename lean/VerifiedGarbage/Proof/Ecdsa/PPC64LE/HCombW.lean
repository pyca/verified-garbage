module

public import VerifiedGarbage.Impl.Ecdsa.PPC64LE.HComb
public import VerifiedGarbage.Impl.Ecdsa.PPC64LE.HCombW
public import VerifiedGarbage.Proof.Ecdsa.PPC64LE.LadPow
public import VerifiedGarbage.Proof.Weierstrass.PPC64LE.TCombA
public import VerifiedGarbage.Proof.Weierstrass.PPC64LE.TCombAI
public import VerifiedGarbage.Proof.Weierstrass.PPC64LE.TCombH
public import VerifiedGarbage.Proof.Weierstrass.PPC64LE.TCombHI
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.PPC64LE.Carry
import VerifiedGarbage.Proof.Framework.PPC64LE.Exec
import VerifiedGarbage.Proof.Framework.PPC64LE.Syms
import VerifiedGarbage.Proof.Mont.PPC64LE.Carry
import VerifiedGarbage.Proof.Mont.PPC64LE.Const
import VerifiedGarbage.Proof.Mont.PPC64LE.Csub
import VerifiedGarbage.Proof.Mont.PPC64LE.Row
import VerifiedGarbage.Proof.Mont.PPC64LE.Step
import VerifiedGarbage.Proof.Mont.Words32
import VerifiedGarbage.Proof.Weierstrass.HambFinal
import VerifiedGarbage.Proof.Weierstrass.PPC64LE.Copy
import VerifiedGarbage.Proof.Weierstrass.PPC64LE.Pow

/-!
# `[k]G` by Hamburg's signed comb, from a slot, on PPC64LE

`Cfg.hPrep` (`Impl/Ecdsa/PPC64LE/HComb.lean`) leaves the bits of
`B = k' + c₀` at `DX`, for `k' = k` or (`red`) `k mod n` (`hPrep_ok`);
`Cfg.hGen`, the comb after it, meets `GeneratorPost` for `[k]G`
(`hGen_ok`), by `combH_ok` and `hamb_final'`.
-/

@[expose] public section

namespace VG.Proof.Ecdsa.PPC64LE

open VG VG.PPC64LE VG.Impl.Mont VG.Impl.Weierstrass VG.Impl.Weierstrass.PPC64LE
open VG.Impl.Mont.PPC64LE VG.Impl.Ecdsa.PPC64LE
open VG.Proof.Mont VG.Proof.Mont.PPC64LE VG.Proof.Weierstrass VG.Proof.Weierstrass.PPC64LE

variable {c : Cfg}

/-- `k mod n` into `PT`, for `k < 2n` at `src`: what changes is `DX` and the
word after it, `TMP` and `PT`. -/
theorem hRed_ok (hc : CfgOk c) {s : State} {base : Addr} (hs : Ws s base size) (h3 : At s base .r3 0)
    {src k : Nat} (hsrc1 : ACC < src) (hsrc2 : src < 45) (hk : sv c base s src = k)
    (hmn : sv c base s MN = c.C.n) (hk2 : k < 2 * c.C.n) :
    WP isa (.block (c.hRed src)) s fun t =>
      sv c base t PT = k % c.C.n ∧ Kp [.r4, .r7, .r10, .r11, .r12] s t ∧
      Unch base [(c.sl DX, 8 * (c.n + 1)), (c.sl TMP, 8 * c.n), (c.sl PT, 8 * c.n)] s.mem t.mem := by
  have h7 := hc.n10
  have h0 := hc.n0
  have hn := hs.nowrap
  have hsz : size = 8192 := rfl
  have hk' : wordsVal s.mem base (c.sl src) c.n = k := hk
  obtain eDX : c.sl DX = 64 + 8 * c.n * 17 := sl_eq c DX
  obtain eTMP : c.sl TMP = 64 + 8 * c.n * 2 := sl_eq c TMP
  obtain eMN : c.sl MN = 64 + 8 * c.n * 1 := sl_eq c MN
  obtain ePT : c.sl PT = 64 + 8 * c.n * 30 := sl_eq c PT
  obtain eS : c.sl src = 64 + 8 * c.n * src := sl_eq c src
  obtain hACC : ACC = 29 := rfl
  obtain hsrc' : 8 * c.n * 30 ≤ 8 * c.n * src := Nat.mul_le_mul_left _ (by omega_using [hsrc1, hACC])
  obtain hsrc'' : 8 * c.n * src ≤ 8 * c.n * 44 := Nat.mul_le_mul_left _ (by omega_using [hsrc2])
  unfold Cfg.hRed
  rw [List.append_assoc]
  refine wp_append (WP.mono (copy_ok c.n (o := c.sl DX) (a := c.sl src) hs h3 (sl_al c _) (sl_al c _)
    (by omega_arith) (by omega_arith) (.inl (by omega_arith))) fun s₁ ⟨v₁, k₁, o₁⟩ => ?_)
  obtain hs₁ := k₁.ws hs
  obtain h3₁ := k₁.at h3
  refine wp_step (exec_li (by decide)) ?_
  refine wp_step (std_ok (hs₁.write _ _) (h3₁.write _) (by decide) (d := c.sl DX + 8 * c.n)
    (by rw [eDX]; omega_arith) (by omega_arith)) ?_
  refine wp_step (exec_addi (by decide) (by omega_arith)) ?_
  refine wp_step (exec_addi (by decide) (show c.sl MN < 2 ^ 15 by omega_arith)) ?_
  simp only [List.append_eq, List.nil_append, Nat.zero_add, write_gpr, ite_true]
  generalize hm₂ : (State.write s₁ .r11 0#64).mem.writeW (off base (c.sl DX + 8 * c.n)) 0#64 = m₂
  obtain om₂ : Outside base (c.sl DX + 8 * c.n) 8 s₁.mem m₂ := by
    rw [← hm₂]; exact writeW_outside _ _ _ (by omega_arith)
  obtain top : word m₂ base (c.sl DX + 8 * c.n) = 0#64 := by rw [← hm₂]; exact word_writeW_self _ _ _ _
  refine WP.mono (csub_ok (M := c.MN') (src := c.sl DX) (O := c.sl PT) (m := c.C.n)
    ((((hs₁.write _ _).store _).write _ _).write _ _) ((((h3₁.write _).store _).write _).write _) ?_ ?_
    ⟨?_, ?_, ?_, ?_, sl_al c _, sl_al c _, ?_, ?_, ?_, ?_⟩ h0 ?_ ?_) fun t ⟨vt, ot, kt⟩ => ?_
  · simp only [At, write_gpr, reduceCtorEq, ite_false, ite_true]
    rw [h3₁, off_add, Nat.zero_add]
  · simp only [At, write_gpr, reduceCtorEq, ite_false, ite_true, Cfg.MN']
    rw [h3₁, off_add, Nat.zero_add]
  · show c.sl DX + 8 * (c.n + 1) ≤ size; omega_arith
  · show c.sl TMP + 8 * c.n ≤ size; omega_arith
  · show c.sl MN + 8 * c.n ≤ size; omega_arith
  · show c.sl PT + 8 * c.n ≤ size; omega_arith
  · show c.sl DX + 8 * (c.n + 1) ≤ c.sl TMP ∨ c.sl TMP + 8 * c.n ≤ c.sl DX; omega_arith
  · show c.sl MN + 8 * c.n ≤ c.sl TMP ∨ c.sl TMP + 8 * c.n ≤ c.sl MN; omega_arith
  · show c.sl DX + 8 * c.n ≤ c.sl PT ∨ c.sl PT + 8 * c.n ≤ c.sl DX; omega_arith
  · show c.sl TMP + 8 * c.n ≤ c.sl PT ∨ c.sl PT + 8 * c.n ≤ c.sl TMP; omega_arith
  · show wordsVal m₂ base (c.sl MN) c.n = c.C.n
    rw [om₂.wordsVal (.inl (by omega_arith)) (by omega_arith), o₁.wordsVal (.inl (by omega_arith)) (by omega_arith)]
    exact hmn
  · show wordsVal m₂ base (c.sl DX) (c.n + 1) < 2 * c.C.n
    rw [wordsVal_succ_top, top, om₂.wordsVal (.inl (by omega_arith)) (by omega_arith), v₁, hk']
    simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.mul_zero, Nat.add_zero]
    exact hk2
  · obtain vDX : wordsVal m₂ base (c.sl DX) (c.n + 1) = k := by
      rw [wordsVal_succ_top, top, om₂.wordsVal (.inl (by omega_arith)) (by omega_arith), v₁, hk']
      simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.mul_zero, Nat.add_zero]
    refine ⟨?_, ?_, ?_⟩
    · show wordsVal t.mem base (c.sl PT) c.n = k % c.C.n
      have vt' : wordsVal t.mem base (c.sl PT) c.n = wordsVal m₂ base (c.sl DX) (c.n + 1) % c.C.n := vt
      rw [vt', vDX]
    · exact (((((k₁.mono (by decide)).trans (Kp.write _ _ (by decide))).trans (Kp.store _ _ _)).trans
        (Kp.write _ _ (by decide))).trans (Kp.write _ _ (by decide))).trans (kt.mono (by decide))
    · have ot' : Unch base [(c.sl TMP, 8 * c.n), (c.sl PT, 8 * c.n)] m₂ t.mem := ot
      have om' : Unch base [(c.sl DX + 8 * c.n, 8)] s₁.mem m₂ := om₂.unch
      refine ((o₁.unch.trans om').trans ot').cover fun w hw => ?_
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with (rfl | rfl) | (rfl | rfl)
      · exact ⟨_, List.mem_cons_self .., Nat.le_refl _, by dsimp only; omega_arith⟩
      · exact ⟨_, List.mem_cons_self .., by dsimp only; omega_arith, by dsimp only; omega_arith⟩
      · exact ⟨_, by simp, Nat.le_refl _, Nat.le_refl _⟩
      · exact ⟨_, by simp, Nat.le_refl _, Nat.le_refl _⟩

/-- `B = k + c₀` into `ACC` (`n + 1` words), from `k` at `a` and `c₀` set at
`DX`: what changes is `DX` and `ACC`, each `n + 1` words. -/
theorem hSum_ok (hc : CfgOk c) {s : State} {base : Addr} (hs : Ws s base size) (h3 : At s base .r3 0)
    {a k c0 : Nat} (ha1 : ACC < a) (ha2 : a < 45) (hk : sv c base s a = k) (hc0 : c0 < 2 ^ (64 * (c.n + 1)))
    (hB : k + c0 < 2 ^ (64 * (c.n + 1))) :
    WP isa (.block (setConst (c.n + 1) (c.sl DX) c0 ++ chain false .r3 (c.sl a) .r3 (c.sl DX) (c.sl ACC) c.n ++
      ([.load .d .r11 .r3 (c.sl DX + 8 * c.n), .addze .r11 .r11, .store .d .r11 .r3 (c.sl ACC + 8 * c.n)] : List Instr))) s
      fun t => wordsVal t.mem base (c.sl ACC) (c.n + 1) = k + c0 ∧ Kp [.r11, .r12] s t ∧
        Unch base [(c.sl DX, 8 * (c.n + 1)), (c.sl ACC, 8 * (c.n + 1))] s.mem t.mem := by
  have h7 := hc.n10
  have h0 := hc.n0
  have hn := hs.nowrap
  have hsz : size = 8192 := rfl
  have hk' : wordsVal s.mem base (c.sl a) c.n = k := hk
  obtain eDX : c.sl DX = 64 + 8 * c.n * 17 := sl_eq c DX
  obtain eACC : c.sl ACC = 64 + 8 * c.n * 29 := sl_eq c ACC
  obtain eS : c.sl a = 64 + 8 * c.n * a := sl_eq c a
  obtain hACC : ACC = 29 := rfl
  obtain ha' : 8 * c.n * 30 ≤ 8 * c.n * a := Nat.mul_le_mul_left _ (by omega_using [ha1, hACC])
  obtain ha'' : 8 * c.n * a ≤ 8 * c.n * 44 := Nat.mul_le_mul_left _ (by omega_using [ha2])
  rw [List.append_assoc]
  refine wp_append (WP.mono (setConst_ok hs h3 (n := c.n + 1) (o := c.sl DX) (x := c0) (by omega_arith) hc0)
    fun s₁ ⟨o₁, v₁, k₁⟩ => ?_)
  obtain hs₁ := k₁.ws hs
  obtain h3₁ := k₁.at h3
  obtain c0w : wordsVal s₁.mem base (c.sl DX) (c.n + 1) = c0 := by rw [wordsVal_eq_val32]; exact v₁
  obtain kw : wordsVal s₁.mem base (c.sl a) c.n = k := by
    rw [o₁.wordsVal (.inr (by omega_arith)) (by omega_arith)]; exact hk'
  refine wp_append (WP.mono (chain_ok (sub := false) (W := c.n) hs₁ h3₁ h3₁ h3₁ (by decide) (by decide)
    (sl_al c a) (sl_al c DX) (sl_al c ACC) (by omega_arith) (by omega_arith) (by omega_arith)
    (.inr (by omega_arith)) (.inl (by omega_arith)) (k := c.n) (Nat.le_refl _)) fun s₂ ⟨o₂, v₂, k₂⟩ => ?_)
  simp only [Nat.zero_add, Bool.false_eq_true, ↓reduceIte, Bool.toNat_false, Nat.add_zero] at v₂
  rw [show cOf false c.n s₂.ca = s₂.ca.toNat by simp only [cOf, Nat.pos_iff_ne_zero.mp h0, ↓reduceIte], kw] at v₂
  obtain hs₂ := k₂.ws hs₁
  obtain h3₂ := k₂.at h3₁
  refine wp_step (ld0_ok hs₂ h3₂ (by decide) (by rw [eDX]; omega_arith) (by omega_arith)) ?_
  refine wp_step exec_addze ?_
  refine wp_step (std_ok ((hs₂.write _ _).writeCarry _ _) ((h3₂.write _).writeCarry _) (by decide)
    (d := c.sl ACC + 8 * c.n) (by rw [eACC]; omega_arith) (by omega_arith)) (WP.block_nil ?_)
  simp only [Nat.zero_add, writeCarry_gpr, write_gpr, ite_true, RegUpd.mem_writeCarry, RegUpd.ca_write,
    write_mem]
  -- The top word of `c₀`, and the sum.
  obtain htop : word s₂.mem base (c.sl DX + 8 * c.n) = word s₁.mem base (c.sl DX + 8 * c.n) :=
    o₂.word (.inl (by omega_arith)) (by omega_arith)
  rw [wordsVal_succ_top] at c0w
  rw [htop]
  generalize (word s₁.mem base (c.sl DX + 8 * c.n)).toNat = top at c0w ⊢
  generalize s₂.ca.toNat = ca at v₂ ⊢
  obtain om : Outside base (c.sl ACC + 8 * c.n) 8 s₂.mem
      (s₂.mem.writeW (off base (c.sl ACC + 8 * c.n)) (BitVec.ofNat 64 (top + ca))) :=
    writeW_outside _ _ _ (by omega_arith)
  refine ⟨?_, ?_, ?_⟩
  · rw [wordsVal_succ_top, word_writeW_self, om.wordsVal (.inl (by omega_arith)) (by omega_arith),
      BitVec.toNat_ofNat]
    obtain hL := wordsVal_lt s₂.mem base (c.sl ACC) c.n
    obtain hP : 2 ^ (64 * (c.n + 1)) = 2 ^ 64 * 2 ^ (64 * c.n) := pow64_succ c.n
    obtain hlt : top + ca < 2 ^ 64 := by
      by_contra hge
      have : 2 ^ 64 * 2 ^ (64 * c.n) ≤ (top + ca) * 2 ^ (64 * c.n) :=
        Nat.mul_le_mul_right _ (by omega_using [hge])
      rw [Nat.add_mul] at this
      have e1 : top * 2 ^ (64 * c.n) = 2 ^ (64 * c.n) * top := Nat.mul_comm _ _
      have e2 : ca * 2 ^ (64 * c.n) = 2 ^ (64 * c.n) * ca := Nat.mul_comm _ _
      omega_using [this, e1, e2, hB, hP, c0w, v₂]
    rw [Nat.mod_eq_of_lt hlt, Nat.mul_add]
    omega_using [c0w, v₂]
  · exact (((k₁.mono (by decide)).trans (k₂.mono (by decide))).trans ((Kp.write _ _ (by decide)).trans
      (Kp.writeCarry _ _ (by decide)))).trans (Kp.store _ _ _)
  · have om' : Unch base [(c.sl ACC + 8 * c.n, 8)] s₂.mem
        (s₂.mem.writeW (off base (c.sl ACC + 8 * c.n)) (BitVec.ofNat 64 (top + ca))) := om.unch
    refine ((o₁.unch.trans o₂.unch).trans om').cover fun w hw => ?_
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with (rfl | rfl) | rfl
    · exact ⟨_, List.mem_cons_self .., Nat.le_refl _, Nat.le_refl _⟩
    · exact ⟨(c.sl ACC, 8 * (c.n + 1)), by simp, Nat.le_refl _, by dsimp only; omega_arith⟩
    · exact ⟨(c.sl ACC, 8 * (c.n + 1)), by simp, by dsimp only; omega_arith, by dsimp only; omega_arith⟩

/-- What `Cfg.hPrep` writes: the table of bits at `DX` (over `DX`'s `n + 1`
words), `TMP`, and `ACC` with `PT`. -/
abbrev hPrepW (c : Cfg) : List (Nat × Nat) :=
  [(c.sl DX, 64 * (c.n + 1)), (c.sl TMP, 8 * c.n), (c.sl ACC, 16 * c.n)]

/-- `B = k' + c₀` into `ACC`, for `k' = k` or (`red`) `k mod n`. -/
theorem hPrepSum_ok (hc : CfgOk c) {s : State} {base : Addr} (hs : Ws s base size) (h3 : At s base .r3 0)
    {N src k : Nat} {red : Bool} (hsrc1 : ACC < src) (hsrc2 : src < 45) (hk : sv c base s src = k)
    (hmn : sv c base s MN = c.C.n) (hk2 : red = true → k < 2 * c.C.n)
    (hc0 : c.hC0 N < 2 ^ (64 * (c.n + 1)))
    (hB : (if red then k % c.C.n else k) + c.hC0 N < 2 ^ (64 * (c.n + 1))) :
    WP isa (.block ((if red then c.hRed src else []) ++ setConst (c.n + 1) (c.sl DX) (c.hC0 N) ++
      chain false .r3 (c.sl (if red then PT else src)) .r3 (c.sl DX) (c.sl ACC) c.n ++
      ([.load .d .r11 .r3 (c.sl DX + 8 * c.n), .addze .r11 .r11, .store .d .r11 .r3 (c.sl ACC + 8 * c.n)] : List Instr))) s
      fun t => wordsVal t.mem base (c.sl ACC) (c.n + 1) = (if red then k % c.C.n else k) + c.hC0 N ∧
        Kp [.r4, .r7, .r10, .r11, .r12] s t ∧ Unch base (hPrepW c) s.mem t.mem := by
  have h7 := hc.n10
  have h0 := hc.n0
  obtain eDX : c.sl DX = 64 + 8 * c.n * 17 := sl_eq c DX
  obtain eTMP : c.sl TMP = 64 + 8 * c.n * 2 := sl_eq c TMP
  obtain eACC : c.sl ACC = 64 + 8 * c.n * 29 := sl_eq c ACC
  obtain ePT : c.sl PT = 64 + 8 * c.n * 30 := sl_eq c PT
  cases red
  · simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append]
    refine WP.mono (hSum_ok hc hs h3 hsrc1 hsrc2 hk hc0 (by simpa only [Bool.false_eq_true, ↓reduceIte] using hB))
      fun t ⟨v, kt, ot⟩ => ⟨v, kt.mono (by decide), ot.cover fun w hw => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact ⟨_, List.mem_cons_self .., Nat.le_refl _, by dsimp only; omega_arith⟩
    · exact ⟨(c.sl ACC, 16 * c.n), by simp, Nat.le_refl _, by dsimp only; omega_arith⟩
  · simp only [↓reduceIte, List.append_assoc]
    refine wp_append (WP.mono (hRed_ok hc hs h3 hsrc1 hsrc2 hk hmn (hk2 rfl)) fun u ⟨vu, ku, ou⟩ => ?_)
    rw [← List.append_assoc]
    refine WP.mono (hSum_ok hc (ku.ws hs) (ku.at h3) (a := PT) (by decide) (by decide) vu hc0
      (by simpa only [↓reduceIte] using hB)) fun t ⟨v, kt, ot⟩ => ⟨v, ku.trans (kt.mono (by decide)), ?_⟩
    refine (ou.trans ot).cover fun w hw => ?_
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with (rfl | rfl | rfl) | (rfl | rfl)
    · exact ⟨_, List.mem_cons_self .., Nat.le_refl _, by dsimp only; omega_arith⟩
    · exact ⟨(c.sl TMP, 8 * c.n), by simp, Nat.le_refl _, Nat.le_refl _⟩
    · exact ⟨(c.sl ACC, 16 * c.n), by simp, by dsimp only; omega_arith, by dsimp only; omega_arith⟩
    · exact ⟨_, List.mem_cons_self .., Nat.le_refl _, by dsimp only; omega_arith⟩
    · exact ⟨(c.sl ACC, 16 * c.n), by simp, Nat.le_refl _, by dsimp only; omega_arith⟩

/-- `Cfg.hPrep`: the bits of `B = k' + c₀` at `DX`, for `k' = k` or (`red`)
`k mod n`. -/
theorem hPrep_ok (hc : CfgOk c) (hn2 : 2 ≤ c.n) {s : State} {base : Addr} (hs : Ws s base size) (h3 : At s base .r3 0)
    {N src k : Nat} {red : Bool} (hsrc1 : ACC < src) (hsrc2 : src < 45) (hk : sv c base s src = k)
    (hmn : sv c base s MN = c.C.n) (hk2 : red = true → k < 2 * c.C.n)
    (hc0 : c.hC0 N < 2 ^ (64 * (c.n + 1)))
    (hB : (if red then k % c.C.n else k) + c.hC0 N < 2 ^ (64 * (c.n + 1))) :
    WP isa (c.hPrep N red src) s fun t =>
      (∀ q < 64 * (c.n + 1), t.mem (off base (c.sl DX + q)) =
        if ((if red then k % c.C.n else k) + c.hC0 N).testBit q then 1 else 0) ∧
      Kp [.r4, .r5, .r6, .r7, .r10, .r11, .r12, .r31] s t ∧ Unch base (hPrepW c) s.mem t.mem := by
  have h7 := hc.n10
  have h0 := hc.n0
  have hsz : size = 8192 := rfl
  obtain eDX : c.sl DX = 64 + 8 * c.n * 17 := sl_eq c DX
  obtain eACC : c.sl ACC = 64 + 8 * c.n * 29 := sl_eq c ACC
  unfold Cfg.hPrep
  refine WP.seq (WP.mono (hPrepSum_ok hc hs h3 hsrc1 hsrc2 hk hmn hk2 hc0 hB) fun u ⟨vu, ku, ou⟩ => ?_)
  refine WP.mono (bits_ok (ku.ws hs) (ku.at h3) (n := c.n + 1) (src := c.sl ACC) (dst := c.sl DX) (by omega_arith)
    (by omega_arith) (by omega_arith) (.inr (by omega_arith))) fun t ⟨bt, kt, ot⟩ => ⟨fun q hq => ?_, ?_, ?_⟩
  · rw [bt q hq, vu]
  · exact (ku.mono (by decide)).trans (kt.mono (by decide))
  · refine (ou.trans ot.unch).cover fun w hw => ?_
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with (rfl | rfl | rfl) | rfl
    · exact ⟨_, List.mem_cons_self .., Nat.le_refl _, Nat.le_refl _⟩
    · exact ⟨(c.sl TMP, 8 * c.n), by simp, Nat.le_refl _, Nat.le_refl _⟩
    · exact ⟨(c.sl ACC, 16 * c.n), by simp, Nat.le_refl _, Nat.le_refl _⟩
    · exact ⟨_, List.mem_cons_self .., Nat.le_refl _, Nat.le_refl _⟩

/-- `hPrepW` slot by slot: ten from `DX`, `ACC` and `PT`, and `TMP`. -/
abbrev hPrepWf (c : Cfg) : List (Nat × Nat) :=
  (List.range 10).map (fun i => (c.sl DX + 8 * c.n * i, 8 * c.n)) ++
    (List.range 2).map (fun i => (c.sl ACC + 8 * c.n * i, 8 * c.n)) ++ [(c.sl TMP, 8 * c.n)]

theorem unch_hPrepWf (hn4 : 4 ≤ c.n) {base : Addr} {m m' : Mem} (h : Unch base (hPrepW c) m m') :
    Unch base (hPrepWf c) m m' := by
  have h1 : Unch base ([] ++ (c.sl DX, 8 * c.n * 10) :: [(c.sl ACC, 8 * c.n * 2), (c.sl TMP, 8 * c.n)]) m m' :=
    h.cover fun w hw => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl
      · exact ⟨(c.sl DX, 8 * c.n * 10), by simp, Nat.le_refl _, by dsimp only; omega_using [hn4]⟩
      · exact ⟨(c.sl TMP, 8 * c.n), by simp, Nat.le_refl _, Nat.le_refl _⟩
      · exact ⟨(c.sl ACC, 8 * c.n * 2), by simp, Nat.le_refl _, by dsimp only; omega_using []⟩
  have h2 := unch_runs h1
  rw [List.nil_append] at h2
  exact unch_runs (V := (List.range 10).map (fun i => (c.sl DX + 8 * c.n * i, 8 * c.n))) h2

open VG.Proof.Weierstrass.PPC64LE.Mont VG.Proof.Weierstrass.PPC64LE.TComb VG.Proof.Weierstrass.PPC64LE.TCombH
  VG.Proof.Weierstrass.PPC64LE.Point VG.Spec.Weierstrass in
/-- `[k]G` by `Cfg.hGen`: the bits of `B = k' + c₀` at `DX`, for `k' = k` or
(`red`) `k mod n`, then Hamburg's comb of `K`, which leaves `[2 B + 1 - 2^N]P
= [k]G` in `R` (`hamb_final_mod`). -/
theorem hGen_ok (hc : CfgOk c) (hn4 : 4 ≤ c.n) {K : TCombCfg} {P : Spec.Weierstrass.Point c.C}
    {tbl : List (List (Nat × Nat))} {st : Nat} (h : HConfig K c.C P tbl st (c.sl DX)) (hC : Law c.C)
    (hKn : K.L.M.n = c.n) (hRx : K.L.R.x = c.sl RX) (hRy : K.L.R.y = c.sl RY) (hRz : K.L.R.z = c.sl RZ)
    (hapart : ∀ x ∈ [K.zero, K.L.S.a, K.L.S.b3], x + 8 * c.n ≤ 8192 ∧
      ∀ w ∈ hPrepW c, x + 8 * c.n ≤ w.1 ∨ w.1 + w.2 ≤ x)
    (hcover : ∀ w ∈ hPrepWf c ++ writes K, ∃ v ∈ ladWp (ladderAt c GX GY) ++ genX c,
      v.1 ≤ w.1 ∧ w.1 + w.2 ≤ v.1 + v.2)
    (hNn : K.w * st * K.J ≤ 64 * (c.n + 1)) (hN1 : 1 ≤ K.w * st * K.J) (hlenN : 8 * c.C.len ≤ K.w * st * K.J)
    {s : State} {base T : Addr} (hw : WsReg s base) (ht : TableMem s T (tableWords K c.C tbl))
    (sym : s.syms K.tsym = T) (hd : Region.Disjoint ⟨T, 8 * (tableWords K c.C tbl).length⟩ ⟨base, 8192⟩)
    (zero : wordsVal s.mem base K.zero K.L.M.n = 0)
    (coeffA : wordsVal s.mem base K.L.S.a K.L.M.n = c.C.a * 2 ^ (64 * K.L.M.n) % c.C.p)
    (coeffB : wordsVal s.mem base K.L.S.b3 K.L.M.n = (3 * c.C.b) * 2 ^ (64 * K.L.M.n) % c.C.p)
    {src k : Nat} {red : Bool} (hsrc1 : ACC < src) (hsrc2 : src < 45) (hk : sv c base s src = k)
    (hmn : sv c base s MN = c.C.n) (hk2 : red = true → k < 2 * c.C.n)
    (hk' : (if red then k % c.C.n else k) < c.C.n ∨
      ((if red then k % c.C.n else k) < 2 ^ (8 * c.C.len) ∧ 8 * c.C.len < K.w * st * K.J)) :
    WP isa (c.hGen K st red src) s (GeneratorPost c base k (G c.C) s) := by
  have h7 := hc.n10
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
  unfold Cfg.hGen
  refine WP.seq (WP.mono_syms (hPrep_ok hc (by omega_using [hn4]) hw.ws hw.at3 hsrc1 hsrc2 hk hmn hk2
    (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) (Nat.lt_of_lt_of_le hB hpw)) (Nat.lt_of_lt_of_le hB hpw))
    fun u ⟨bu, ku, ou⟩ syu => ?_)
  have hwu : WsReg u base := hw.of_kp ku
  have rku : Rk powClob s u := (⟨ku.gpr, ku.rd, ku.wr, ku.sp⟩ : Rk _ s u).mono
  have hWb : ∀ w ∈ hPrepW c, w.1 + w.2 ≤ 8192 := by
    obtain eDX : c.sl DX = 64 + 8 * c.n * 17 := sl_eq c DX
    obtain eTMP : c.sl TMP = 64 + 8 * c.n * 2 := sl_eq c TMP
    obtain eACC : c.sl ACC = 64 + 8 * c.n * 29 := sl_eq c ACC
    intro w hw'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl | rfl <;> dsimp only <;> omega_arith
  have keepW : ∀ x ∈ [K.zero, K.L.S.a, K.L.S.b3], wordsVal u.mem base x K.L.M.n = wordsVal s.mem base x K.L.M.n :=
    fun x hx => by
      obtain ⟨hx1, hx2⟩ := hapart x hx
      rw [hKn]; exact ou.wordsVal hx2 (by have := hw.nowrap; omega_using [hx1, this])
  have hkk : (if red then k % c.C.n else k) % c.C.n = k % c.C.n := by
    cases red <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.mod_mod]
  refine WP.mono (combH_ok K h hC hwu (ht.unch (by rw [ku.rd, ku.wr]) ou hWb hd) (by rw [syu]; exact sym) hd
    (by rw [keepW _ (by simp), zero]) (fun q hq => bu q (Nat.lt_of_lt_of_le hq hNn))
    (by rw [keepW _ (by simp), coeffA]) (by rw [keepW _ (by simp), coeffB])
    (bm := c.mont c.C.b) (by rw [hKn]; rfl))
    fun t ⟨rk, ut, lt, rep⟩ => ⟨rku.trans rk, ((unch_hPrepWf hn4 ou).trans ut).cover hcover, ?_, ?_⟩
  · rw [hKn, hRx, hRy, hRz] at lt; exact lt
  · rw [hKn, hRx, hRy, hRz, hHi_zero, Nat.mul_assoc K.J, Nat.mul_comm K.J] at rep
    unfold Cfg.hC0 at rep
    rw [hamb_final_mod hC h.hamb.onP h.hamb.dbl h.hamb.ord (by unfold Cfg.hC0 at hB; exact hB) hNC hN1
      hc.n_odd hkk] at rep
    exact rep

open VG.Proof.Weierstrass.PPC64LE.Mont VG.Proof.Weierstrass.PPC64LE.TComb VG.Proof.Weierstrass.PPC64LE.TCombH
  VG.Proof.Weierstrass.PPC64LE.Point VG.Spec.Weierstrass in
/-- `[k]G` by `Cfg.hGenA`: `hGen_ok`, by the comb with incomplete additions
(`combB_ok`), for a curve `HSafe` holds of. -/
theorem hGenA_ok (hc : CfgOk c) (hn4 : 4 ≤ c.n) {K : TCombCfg} {P : Spec.Weierstrass.Point c.C}
    {tbl : List (List (Nat × Nat))} {st : Nat} (h : HConfig K c.C P tbl st (c.sl DX)) (hC : Law c.C)
    (hS : VG.Proof.Weierstrass.HSafe c.C K.J K.w st)
    (hKn : K.L.M.n = c.n) (hRx : K.L.R.x = c.sl RX) (hRy : K.L.R.y = c.sl RY) (hRz : K.L.R.z = c.sl RZ)
    (hapart : ∀ x ∈ [K.zero, K.L.S.a, K.L.S.b3], x + 8 * c.n ≤ 8192 ∧
      ∀ w ∈ hPrepW c, x + 8 * c.n ≤ w.1 ∨ w.1 + w.2 ≤ x)
    (hcover : ∀ w ∈ hPrepWf c ++ writes K, ∃ v ∈ ladWp (ladderAt c GX GY) ++ genX c,
      v.1 ≤ w.1 ∧ w.1 + w.2 ≤ v.1 + v.2)
    (hNn : K.w * st * K.J ≤ 64 * (c.n + 1)) (hN1 : 1 ≤ K.w * st * K.J) (hlenN : 8 * c.C.len ≤ K.w * st * K.J)
    {s : State} {base T : Addr} (hw : WsReg s base) (ht : TableMem s T (tableWords K c.C tbl))
    (sym : s.syms K.tsym = T) (hd : Region.Disjoint ⟨T, 8 * (tableWords K c.C tbl).length⟩ ⟨base, 8192⟩)
    (zero : wordsVal s.mem base K.zero K.L.M.n = 0)
    (coeffA : wordsVal s.mem base K.L.S.a K.L.M.n = c.C.a * 2 ^ (64 * K.L.M.n) % c.C.p)
    (coeffB : wordsVal s.mem base K.L.S.b3 K.L.M.n = (3 * c.C.b) * 2 ^ (64 * K.L.M.n) % c.C.p)
    {src k : Nat} {red : Bool} (hsrc1 : ACC < src) (hsrc2 : src < 45) (hk : sv c base s src = k)
    (hmn : sv c base s MN = c.C.n) (hk2 : red = true → k < 2 * c.C.n)
    (hk' : (if red then k % c.C.n else k) < c.C.n ∨
      ((if red then k % c.C.n else k) < 2 ^ (8 * c.C.len) ∧ 8 * c.C.len < K.w * st * K.J)) :
    WP isa (c.hGenA K st red src) s (GeneratorPost c base k (G c.C) s) := by
  have h7 := hc.n10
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
  unfold Cfg.hGenA
  refine WP.seq (WP.mono_syms (hPrep_ok hc (by omega_using [hn4]) hw.ws hw.at3 hsrc1 hsrc2 hk hmn hk2
    (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) (Nat.lt_of_lt_of_le hB hpw)) (Nat.lt_of_lt_of_le hB hpw))
    fun u ⟨bu, ku, ou⟩ syu => ?_)
  have hwu : WsReg u base := hw.of_kp ku
  have rku : Rk powClob s u := (⟨ku.gpr, ku.rd, ku.wr, ku.sp⟩ : Rk _ s u).mono
  have hWb : ∀ w ∈ hPrepW c, w.1 + w.2 ≤ 8192 := by
    obtain eDX : c.sl DX = 64 + 8 * c.n * 17 := sl_eq c DX
    obtain eTMP : c.sl TMP = 64 + 8 * c.n * 2 := sl_eq c TMP
    obtain eACC : c.sl ACC = 64 + 8 * c.n * 29 := sl_eq c ACC
    intro w hw'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl | rfl <;> dsimp only <;> omega_arith
  have keepW : ∀ x ∈ [K.zero, K.L.S.a, K.L.S.b3], wordsVal u.mem base x K.L.M.n = wordsVal s.mem base x K.L.M.n :=
    fun x hx => by
      obtain ⟨hx1, hx2⟩ := hapart x hx
      rw [hKn]; exact ou.wordsVal hx2 (by have := hw.nowrap; omega_using [hx1, this])
  have hkk : (if red then k % c.C.n else k) % c.C.n = k % c.C.n := by
    cases red <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.mod_mod]
  refine WP.mono (VG.Proof.Weierstrass.PPC64LE.TCombA.combB_ok K h hC hS hwu (ht.unch (by rw [ku.rd, ku.wr]) ou hWb hd) (by rw [syu]; exact sym) hd
    (by rw [keepW _ (by simp), zero]) (fun q hq => bu q (Nat.lt_of_lt_of_le hq hNn))
    (by rw [keepW _ (by simp), coeffA]) (by rw [keepW _ (by simp), coeffB])
    (bm := c.mont c.C.b) (by rw [hKn]; rfl))
    fun t ⟨rk, ut, lt, rep⟩ => ⟨rku.trans rk, ((unch_hPrepWf hn4 ou).trans ut).cover hcover, ?_, ?_⟩
  · rw [hKn, hRx, hRy, hRz] at lt; exact lt
  · rw [hKn, hRx, hRy, hRz, hHi_zero, Nat.mul_assoc K.J, Nat.mul_comm K.J] at rep
    unfold Cfg.hC0 at rep
    rw [hamb_final_mod hC h.hamb.onP h.hamb.dbl h.hamb.ord (by unfold Cfg.hC0 at hB; exact hB) hNC hN1
      hc.n_odd hkk] at rep
    exact rep

end VG.Proof.Ecdsa.PPC64LE

end

/-!
# `[k]G` by Hamburg's signed comb, from a slot, on PPC64LE, for wide curves

`Cfg.hPrepW` (`Impl/Ecdsa/PPC64LE/HCombW.lean`) leaves the bits of
`B = k + c₀` in the fifth table of bits (`hPrepW_ok`); `Cfg.hGenW`, the comb
with the addition inlined after it, meets `GeneratorPost` for `[k]G`
(`hGenW_ok`), by `combHI_ok` and `hamb_final_mod`.
-/

-- separate module: only the generators of the curves of more than 6 words use it.

@[expose] public section

namespace VG.Proof.Ecdsa.PPC64LE

open VG VG.PPC64LE VG.Impl.Mont VG.Impl.Weierstrass VG.Impl.Weierstrass.PPC64LE
open VG.Impl.Mont.PPC64LE VG.Impl.Ecdsa.PPC64LE
open VG.Proof.Mont VG.Proof.Mont.PPC64LE VG.Proof.Weierstrass VG.Proof.Weierstrass.PPC64LE

variable {c : Cfg}

/-- What `Cfg.hPrepW` writes: `DX` and `ACC`, `n + 1` words each, and the
fifth table of bits. -/
abbrev hPrepWW (c : Cfg) : List (Nat × Nat) :=
  [(c.sl DX, 8 * (c.n + 1)), (c.sl ACC, 8 * (c.n + 1)), (c.hbW, 64 * (c.n + 1))]

/-- `Cfg.hPrepW`: the bits of `B = k + c₀` in the fifth table of bits. -/
theorem hPrepW_ok (hc : CfgOk c) {s : State} {base : Addr} (hs : Ws s base size) (h3 : At s base .r3 0)
    {N src k : Nat} (hsrc1 : ACC < src) (hsrc2 : src < 45) (hk : sv c base s src = k)
    (hc0 : c.hC0 N < 2 ^ (64 * (c.n + 1))) (hB : k + c.hC0 N < 2 ^ (64 * (c.n + 1))) :
    WP isa (c.hPrepW N src) s fun t =>
      (∀ q < 64 * (c.n + 1), t.mem (off base (c.hbW + q)) = if (k + c.hC0 N).testBit q then 1 else 0) ∧
      Kp [.r4, .r5, .r6, .r7, .r10, .r11, .r12, .r31] s t ∧ Unch base (hPrepWW c) s.mem t.mem := by
  have h7 := hc.n10
  have h0 := hc.n0
  have hsz : size = 8192 := rfl
  obtain eACC : c.sl ACC = 64 + 8 * c.n * 29 := sl_eq c ACC
  obtain eW : c.hbW = 4096 + 64 * c.n * 4 := bitsAt_eq c 4
  obtain hACC : c.sl ACC + 8 * c.n ≤ 4096 := sl_le c h7 (i := ACC) (by decide)
  unfold Cfg.hPrepW
  refine WP.seq (WP.mono (hSum_ok hc hs h3 hsrc1 hsrc2 hk hc0 hB) fun u ⟨vu, ku, ou⟩ => ?_)
  refine WP.mono (bits_ok (ku.ws hs) (ku.at h3) (n := c.n + 1) (src := c.sl ACC) (dst := c.hbW) (by omega_arith)
    (by omega_arith) (by omega_arith) (.inl (by omega_arith))) fun t ⟨bt, kt, ot⟩ => ⟨fun q hq => ?_, ?_, ?_⟩
  · rw [bt q hq, vu]
  · exact (ku.mono (by decide)).trans (kt.mono (by decide))
  · exact (ou.trans ot.unch).cover fun w hw => ⟨w, by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
      rcases hw with (rfl | rfl) | rfl <;> simp, Nat.le_refl _, Nat.le_refl _⟩

/-- `hPrepWW` slot by slot, as `hPrepWf`, and the fifth table of bits. -/
theorem unch_hPrepWf_W (hn4 : 4 ≤ c.n) {base : Addr} {m m' : Mem} (h : Unch base (hPrepWW c) m m') :
    Unch base (hPrepWf c ++ [(c.hbW, 64 * (c.n + 1))]) m m' := by
  have h1 : Unch base ([] ++ (c.sl DX, 8 * c.n * 10) ::
      [(c.sl ACC, 8 * c.n * 2), (c.sl TMP, 8 * c.n), (c.hbW, 64 * (c.n + 1))]) m m' :=
    h.cover fun w hw => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl
      · exact ⟨(c.sl DX, 8 * c.n * 10), by simp, Nat.le_refl _, by dsimp only; omega_using [hn4]⟩
      · exact ⟨(c.sl ACC, 8 * c.n * 2), by simp, Nat.le_refl _, by dsimp only; omega_using [hn4]⟩
      · exact ⟨_, by simp, Nat.le_refl _, Nat.le_refl _⟩
  have h2 := unch_runs h1
  rw [List.nil_append] at h2
  have h3 := unch_runs (V := (List.range 10).map (fun i => (c.sl DX + 8 * c.n * i, 8 * c.n))) h2
  simpa only [hPrepWf, List.append_assoc, List.cons_append, List.nil_append] using h3

open VG.Proof.Weierstrass.PPC64LE.Mont VG.Proof.Weierstrass.PPC64LE.TComb VG.Proof.Weierstrass.PPC64LE.TCombHI
  VG.Proof.Weierstrass.PPC64LE.Point VG.Spec.Weierstrass in
/-- `[k]G` by `Cfg.hGenW`: the bits of `B = k + c₀` in the fifth table of
bits, then Hamburg's comb of `K` with the addition inlined, which leaves
`[2 B + 1 - 2^N]P = [k]G` in `R` (`hamb_final_mod`). -/
theorem hGenW_ok (hc : CfgOk c) (hn4 : 4 ≤ c.n) {K : TCombCfg} {P : Spec.Weierstrass.Point c.C}
    {tbl : List (List (Nat × Nat))} {st : Nat} (h : HConfigI K c.C P tbl st c.hbW (c.sl ACC)) (hC : Law c.C)
    (hKn : K.L.M.n = c.n) (hRx : K.L.R.x = c.sl RX) (hRy : K.L.R.y = c.sl RY) (hRz : K.L.R.z = c.sl RZ)
    (hapart : ∀ x ∈ [K.zero, K.L.S.a, K.L.S.b3], x + 8 * c.n ≤ 8192 ∧
      ∀ w ∈ hPrepWW c, x + 8 * c.n ≤ w.1 ∨ w.1 + w.2 ≤ x)
    (hcover : ∀ w ∈ hPrepWf c ++ [(c.hbW, 64 * (c.n + 1))] ++ (c.sl ACC, 8 * c.n) :: ladWx K.L,
      ∃ v ∈ ladWp (ladderAt c GX GY) ++ genX c, v.1 ≤ w.1 ∧ w.1 + w.2 ≤ v.1 + v.2)
    (hNn : K.w * st * K.J ≤ 64 * (c.n + 1)) (hN1 : 1 ≤ K.w * st * K.J)
    (hlenN : 8 * c.C.len < K.w * st * K.J)
    {s : State} {base T : Addr} (hw : WsReg s base) (ht : TableMem s T (tableWords K c.C tbl))
    (sym : s.syms K.tsym = T) (hd : Region.Disjoint ⟨T, 8 * (tableWords K c.C tbl).length⟩ ⟨base, 8192⟩)
    (zero : wordsVal s.mem base K.zero K.L.M.n = 0)
    (coeffA : wordsVal s.mem base K.L.S.a K.L.M.n = c.C.a * 2 ^ (64 * K.L.M.n) % c.C.p)
    (coeffB : wordsVal s.mem base K.L.S.b3 K.L.M.n = (3 * c.C.b) * 2 ^ (64 * K.L.M.n) % c.C.p)
    {src k : Nat} (hsrc1 : ACC < src) (hsrc2 : src < 45) (hk : sv c base s src = k)
    (hkl : k < 2 ^ (8 * c.C.len)) :
    WP isa (c.hGenW K st src) s (GeneratorPost c base k (G c.C) s) := by
  have h7 := hc.n10
  have hpw : 2 ^ (K.w * st * K.J) ≤ 2 ^ (64 * (c.n + 1)) := Nat.pow_le_pow_right (by decide) hNn
  have hNC : c.C.n ≤ 2 ^ (K.w * st * K.J) :=
    Nat.le_of_lt (Nat.lt_of_lt_of_le hc.n_enc (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt hlenN)))
  have hB : k + c.hC0 (K.w * st * K.J) < 2 ^ (K.w * st * K.J) := by
    have hpow : 2 ^ (K.w * st * K.J) = 2 * 2 ^ (K.w * st * K.J - 1) := by
      rw [← Nat.pow_succ']; congr 1; omega_using [hN1]
    have hk' : k < 2 ^ (K.w * st * K.J - 1) :=
      Nat.lt_of_lt_of_le hkl (Nat.pow_le_pow_right (by decide) (by omega_using [hlenN]))
    unfold Cfg.hC0
    omega_using [hk', hNC, hpow]
  unfold Cfg.hGenW
  refine WP.seq (WP.mono_syms (hPrepW_ok hc hw.ws hw.at3 hsrc1 hsrc2 hk
    (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) (Nat.lt_of_lt_of_le hB hpw)) (Nat.lt_of_lt_of_le hB hpw))
    fun u ⟨bu, ku, ou⟩ syu => ?_)
  have hwu : WsReg u base := hw.of_kp ku
  have rku : Rk powClob s u := (⟨ku.gpr, ku.rd, ku.wr, ku.sp⟩ : Rk _ s u).mono
  have hWb : ∀ w ∈ hPrepWW c, w.1 + w.2 ≤ 8192 := by
    obtain eDX : c.sl DX = 64 + 8 * c.n * 17 := sl_eq c DX
    obtain eACC : c.sl ACC = 64 + 8 * c.n * 29 := sl_eq c ACC
    obtain eW : c.hbW = 4096 + 64 * c.n * 4 := bitsAt_eq c 4
    intro w hw'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl | rfl <;> dsimp only <;> omega_arith
  have keepW : ∀ x ∈ [K.zero, K.L.S.a, K.L.S.b3], wordsVal u.mem base x K.L.M.n = wordsVal s.mem base x K.L.M.n :=
    fun x hx => by
      obtain ⟨hx1, hx2⟩ := hapart x hx
      rw [hKn]; exact ou.wordsVal hx2 (by have := hw.nowrap; omega_using [hx1, this])
  refine WP.mono (combHI_ok K h hC hwu (ht.unch (by rw [ku.rd, ku.wr]) ou hWb hd) (by rw [syu]; exact sym) hd
    (by rw [keepW _ (by simp), zero]) (fun q hq => bu q (Nat.lt_of_lt_of_le hq hNn))
    (by rw [keepW _ (by simp), coeffA]) (by rw [keepW _ (by simp), coeffB]) (bm := c.mont c.C.b)
    (by rw [hKn]; rfl))
    fun t ⟨rk, ut, lt, rep⟩ => ⟨rku.trans rk, ((unch_hPrepWf_W hn4 ou).trans (hKn ▸ ut)).cover hcover, ?_, ?_⟩
  · rw [hKn, hRx, hRy, hRz] at lt; exact lt
  · rw [hKn, hRx, hRy, hRz, hHi_zero, Nat.mul_assoc K.J, Nat.mul_comm K.J] at rep
    unfold Cfg.hC0 at rep
    rw [hamb_final_mod hC h.hamb.onP h.hamb.dbl h.hamb.ord (by unfold Cfg.hC0 at hB; exact hB) hNC hN1
      hc.n_odd rfl] at rep
    exact rep

open VG.Proof.Weierstrass.PPC64LE.Mont VG.Proof.Weierstrass.PPC64LE.TComb VG.Proof.Weierstrass.PPC64LE.TCombHI
  VG.Proof.Weierstrass.PPC64LE.Point VG.Spec.Weierstrass in
/-- `[k]G` by `Cfg.hGenWA`: `hGenW_ok`, by the comb with incomplete
additions and one Jacobian accumulator in `accW` (`combBI_ok`), for a curve
`HSafe` holds of. -/
theorem hGenWA_ok (hc : CfgOk c) (hn4 : 4 ≤ c.n) {K : TCombCfg} {P : Spec.Weierstrass.Point c.C}
    {tbl : List (List (Nat × Nat))} {st : Nat} (h : HConfigI K c.C P tbl st c.hbW (c.sl ACC)) (hC : Law c.C)
    (hA : VG.Proof.Weierstrass.PPC64LE.TCombAI.AccOk K (c.sl ACC) c.hbW c.accW)
    (hS : VG.Proof.Weierstrass.HSafe c.C K.J K.w st)
    (hKn : K.L.M.n = c.n) (hRx : K.L.R.x = c.sl RX) (hRy : K.L.R.y = c.sl RY) (hRz : K.L.R.z = c.sl RZ)
    (hapart : ∀ x ∈ [K.zero, K.L.S.a, K.L.S.b3], x + 8 * c.n ≤ 8192 ∧
      ∀ w ∈ hPrepWW c, x + 8 * c.n ≤ w.1 ∨ w.1 + w.2 ≤ x)
    (hcover : ∀ w ∈ hPrepWf c ++ [(c.hbW, 64 * (c.n + 1))] ++
      (c.sl ACC, 8 * c.n) :: VG.Proof.Weierstrass.PPC64LE.TCombAI.lwA K c.accW,
      ∃ v ∈ ladWp (ladderAt c GX GY) ++ genX c, v.1 ≤ w.1 ∧ w.1 + w.2 ≤ v.1 + v.2)
    (hNn : K.w * st * K.J ≤ 64 * (c.n + 1)) (hN1 : 1 ≤ K.w * st * K.J)
    (hlenN : 8 * c.C.len < K.w * st * K.J)
    {s : State} {base T : Addr} (hw : WsReg s base) (ht : TableMem s T (tableWords K c.C tbl))
    (sym : s.syms K.tsym = T) (hd : Region.Disjoint ⟨T, 8 * (tableWords K c.C tbl).length⟩ ⟨base, 8192⟩)
    (zero : wordsVal s.mem base K.zero K.L.M.n = 0)
    (coeffA : wordsVal s.mem base K.L.S.a K.L.M.n = c.C.a * 2 ^ (64 * K.L.M.n) % c.C.p)
    (coeffB : wordsVal s.mem base K.L.S.b3 K.L.M.n = (3 * c.C.b) * 2 ^ (64 * K.L.M.n) % c.C.p)
    {src k : Nat} (hsrc1 : ACC < src) (hsrc2 : src < 45) (hk : sv c base s src = k)
    (hkl : k < 2 ^ (8 * c.C.len)) :
    WP isa (c.hGenWA K st src) s (GeneratorPost c base k (G c.C) s) := by
  have h7 := hc.n10
  have hpw : 2 ^ (K.w * st * K.J) ≤ 2 ^ (64 * (c.n + 1)) := Nat.pow_le_pow_right (by decide) hNn
  have hNC : c.C.n ≤ 2 ^ (K.w * st * K.J) :=
    Nat.le_of_lt (Nat.lt_of_lt_of_le hc.n_enc (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt hlenN)))
  have hB : k + c.hC0 (K.w * st * K.J) < 2 ^ (K.w * st * K.J) := by
    have hpow : 2 ^ (K.w * st * K.J) = 2 * 2 ^ (K.w * st * K.J - 1) := by
      rw [← Nat.pow_succ']; congr 1; omega_using [hN1]
    have hk' : k < 2 ^ (K.w * st * K.J - 1) :=
      Nat.lt_of_lt_of_le hkl (Nat.pow_le_pow_right (by decide) (by omega_using [hlenN]))
    unfold Cfg.hC0
    omega_using [hk', hNC, hpow]
  unfold Cfg.hGenWA
  refine WP.seq (WP.mono_syms (hPrepW_ok hc hw.ws hw.at3 hsrc1 hsrc2 hk
    (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) (Nat.lt_of_lt_of_le hB hpw)) (Nat.lt_of_lt_of_le hB hpw))
    fun u ⟨bu, ku, ou⟩ syu => ?_)
  have hwu : WsReg u base := hw.of_kp ku
  have rku : Rk powClob s u := (⟨ku.gpr, ku.rd, ku.wr, ku.sp⟩ : Rk _ s u).mono
  have hWb : ∀ w ∈ hPrepWW c, w.1 + w.2 ≤ 8192 := by
    obtain eDX : c.sl DX = 64 + 8 * c.n * 17 := sl_eq c DX
    obtain eACC : c.sl ACC = 64 + 8 * c.n * 29 := sl_eq c ACC
    obtain eW : c.hbW = 4096 + 64 * c.n * 4 := bitsAt_eq c 4
    intro w hw'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl | rfl <;> dsimp only <;> omega_arith
  have keepW : ∀ x ∈ [K.zero, K.L.S.a, K.L.S.b3], wordsVal u.mem base x K.L.M.n = wordsVal s.mem base x K.L.M.n :=
    fun x hx => by
      obtain ⟨hx1, hx2⟩ := hapart x hx
      rw [hKn]; exact ou.wordsVal hx2 (by have := hw.nowrap; omega_using [hx1, this])
  refine WP.mono (VG.Proof.Weierstrass.PPC64LE.TCombAI.combBI_ok K h hA hC hS hwu (ht.unch (by rw [ku.rd, ku.wr]) ou hWb hd) (by rw [syu]; exact sym) hd
    (by rw [keepW _ (by simp), zero]) (fun q hq => bu q (Nat.lt_of_lt_of_le hq hNn))
    (by rw [keepW _ (by simp), coeffA]) (by rw [keepW _ (by simp), coeffB]) (bm := c.mont c.C.b)
    (by rw [hKn]; rfl))
    fun t ⟨rk, ut, lt, rep⟩ => ⟨rku.trans rk, ((unch_hPrepWf_W hn4 ou).trans (hKn ▸ ut)).cover hcover, ?_, ?_⟩
  · rw [hKn, hRx, hRy, hRz] at lt; exact lt
  · rw [hKn, hRx, hRy, hRz, hHi_zero, Nat.mul_assoc K.J, Nat.mul_comm K.J] at rep
    unfold Cfg.hC0 at rep
    rw [hamb_final_mod hC h.hamb.onP h.hamb.dbl h.hamb.ord (by unfold Cfg.hC0 at hB; exact hB) hNC hN1
      hc.n_odd rfl] at rep
    exact rep

end VG.Proof.Ecdsa.PPC64LE
