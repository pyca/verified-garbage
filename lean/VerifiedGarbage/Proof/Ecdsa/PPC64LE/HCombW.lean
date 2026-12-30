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
`Cfg.hGen`, the comb after it, meets `GeneratorPost` for `[k]G`,
by `combH_ok` and `hamb_final'`.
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
    {c0 src k : Nat} {red : Bool} (hsrc1 : ACC < src) (hsrc2 : src < 45) (hk : sv c base s src = k)
    (hmn : sv c base s MN = c.C.n) (hk2 : red = true → k < 2 * c.C.n)
    (hc0 : c0 < 2 ^ (64 * (c.n + 1)))
    (hB : (if red then k % c.C.n else k) + c0 < 2 ^ (64 * (c.n + 1))) :
    WP isa (.block ((if red then c.hRed src else []) ++ setConst (c.n + 1) (c.sl DX) c0 ++
      chain false .r3 (c.sl (if red then PT else src)) .r3 (c.sl DX) (c.sl ACC) c.n ++
      ([.load .d .r11 .r3 (c.sl DX + 8 * c.n), .addze .r11 .r11, .store .d .r11 .r3 (c.sl ACC + 8 * c.n)] : List Instr))) s
      fun t => wordsVal t.mem base (c.sl ACC) (c.n + 1) = (if red then k % c.C.n else k) + c0 ∧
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

/-- `Cfg.hPrepC`: the bits of `B = k' + c₀` at `DX`, for `k' = k` or (`red`)
`k mod n`. -/
theorem hPrepC_ok (hc : CfgOk c) (hn2 : 2 ≤ c.n) {s : State} {base : Addr} (hs : Ws s base size) (h3 : At s base .r3 0)
    {c0 src k : Nat} {red : Bool} (hsrc1 : ACC < src) (hsrc2 : src < 45) (hk : sv c base s src = k)
    (hmn : sv c base s MN = c.C.n) (hk2 : red = true → k < 2 * c.C.n)
    (hc0 : c0 < 2 ^ (64 * (c.n + 1)))
    (hB : (if red then k % c.C.n else k) + c0 < 2 ^ (64 * (c.n + 1))) :
    WP isa (c.hPrepC c0 red src) s fun t =>
      (∀ q < 64 * (c.n + 1), t.mem (off base (c.sl DX + q)) =
        if ((if red then k % c.C.n else k) + c0).testBit q then 1 else 0) ∧
      Kp [.r4, .r5, .r6, .r7, .r10, .r11, .r12, .r31] s t ∧ Unch base (hPrepW c) s.mem t.mem := by
  have h7 := hc.n10
  have h0 := hc.n0
  have hsz : size = 8192 := rfl
  obtain eDX : c.sl DX = 64 + 8 * c.n * 17 := sl_eq c DX
  obtain eACC : c.sl ACC = 64 + 8 * c.n * 29 := sl_eq c ACC
  unfold Cfg.hPrepC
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

/-- `hPrepC_ok` for `Cfg.hPrep`. -/
theorem hPrep_ok (hc : CfgOk c) (hn2 : 2 ≤ c.n) {s : State} {base : Addr} (hs : Ws s base size) (h3 : At s base .r3 0)
    {N src k : Nat} {red : Bool} (hsrc1 : ACC < src) (hsrc2 : src < 45) (hk : sv c base s src = k)
    (hmn : sv c base s MN = c.C.n) (hk2 : red = true → k < 2 * c.C.n)
    (hc0 : c.hC0 N < 2 ^ (64 * (c.n + 1)))
    (hB : (if red then k % c.C.n else k) + c.hC0 N < 2 ^ (64 * (c.n + 1))) :
    WP isa (c.hPrep N red src) s fun t =>
      (∀ q < 64 * (c.n + 1), t.mem (off base (c.sl DX + q)) =
        if ((if red then k % c.C.n else k) + c.hC0 N).testBit q then 1 else 0) ∧
      Kp [.r4, .r5, .r6, .r7, .r10, .r11, .r12, .r31] s t ∧ Unch base (hPrepW c) s.mem t.mem :=
  hPrepC_ok hc hn2 hs h3 hsrc1 hsrc2 hk hmn hk2 hc0 hB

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

end VG.Proof.Ecdsa.PPC64LE

end

/-!
# `[k]G` by Hamburg's signed comb, from a slot, on PPC64LE, for wide curves

`Cfg.hPrepW` (`Impl/Ecdsa/PPC64LE/HCombW.lean`) leaves the bits of
`B = k + c₀` in the fifth table of bits (`hPrepW_ok`).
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

/-- `Cfg.hPrepWC`: the bits of `B = k + c₀` in the fifth table of bits. -/
theorem hPrepWC_ok (hc : CfgOk c) {s : State} {base : Addr} (hs : Ws s base size) (h3 : At s base .r3 0)
    {c0 src k : Nat} (hsrc1 : ACC < src) (hsrc2 : src < 45) (hk : sv c base s src = k)
    (hc0 : c0 < 2 ^ (64 * (c.n + 1))) (hB : k + c0 < 2 ^ (64 * (c.n + 1))) :
    WP isa (c.hPrepWC c0 src) s fun t =>
      (∀ q < 64 * (c.n + 1), t.mem (off base (c.hbW + q)) = if (k + c0).testBit q then 1 else 0) ∧
      Kp [.r4, .r5, .r6, .r7, .r10, .r11, .r12, .r31] s t ∧ Unch base (hPrepWW c) s.mem t.mem := by
  have h7 := hc.n10
  have h0 := hc.n0
  have hsz : size = 8192 := rfl
  obtain eACC : c.sl ACC = 64 + 8 * c.n * 29 := sl_eq c ACC
  obtain eW : c.hbW = 4096 + 64 * c.n * 4 := bitsAt_eq c 4
  obtain hACC : c.sl ACC + 8 * c.n ≤ 4096 := sl_le c h7 (i := ACC) (by decide)
  unfold Cfg.hPrepWC
  refine WP.seq (WP.mono (hSum_ok hc hs h3 hsrc1 hsrc2 hk hc0 hB) fun u ⟨vu, ku, ou⟩ => ?_)
  refine WP.mono (bits_ok (ku.ws hs) (ku.at h3) (n := c.n + 1) (src := c.sl ACC) (dst := c.hbW) (by omega_arith)
    (by omega_arith) (by omega_arith) (.inl (by omega_arith))) fun t ⟨bt, kt, ot⟩ => ⟨fun q hq => ?_, ?_, ?_⟩
  · rw [bt q hq, vu]
  · exact (ku.mono (by decide)).trans (kt.mono (by decide))
  · exact (ou.trans ot.unch).cover fun w hw => ⟨w, by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
      rcases hw with (rfl | rfl) | rfl <;> simp, Nat.le_refl _, Nat.le_refl _⟩

/-- `hPrepWC_ok` for `Cfg.hPrepW`. -/
theorem hPrepW_ok (hc : CfgOk c) {s : State} {base : Addr} (hs : Ws s base size) (h3 : At s base .r3 0)
    {N src k : Nat} (hsrc1 : ACC < src) (hsrc2 : src < 45) (hk : sv c base s src = k)
    (hc0 : c.hC0 N < 2 ^ (64 * (c.n + 1))) (hB : k + c.hC0 N < 2 ^ (64 * (c.n + 1))) :
    WP isa (c.hPrepW N src) s fun t =>
      (∀ q < 64 * (c.n + 1), t.mem (off base (c.hbW + q)) = if (k + c.hC0 N).testBit q then 1 else 0) ∧
      Kp [.r4, .r5, .r6, .r7, .r10, .r11, .r12, .r31] s t ∧ Unch base (hPrepWW c) s.mem t.mem :=
  hPrepWC_ok hc hs h3 hsrc1 hsrc2 hk hc0 hB

/-- What `Cfg.hRedT` writes: `DX` and the word after it, `TMP` and `PT`. -/
abbrev hRedTW (c : Cfg) : List (Nat × Nat) := [(c.sl DX, 8 * (c.n + 1)), (c.sl TMP, 8 * c.n), (c.sl PT, 8 * c.n)]

/-- `k mod n` into `PT`, for `k < 2n` in `DX`: `hRed_ok` after the copy. -/
theorem hRedT_ok (hc : CfgOk c) {s : State} {base : Addr} (hs : Ws s base size) (h3 : At s base .r3 0)
    {k : Nat} (hk : wordsVal s.mem base (c.sl DX) c.n = k)
    (hmn : sv c base s MN = c.C.n) (hk2 : k < 2 * c.C.n) :
    WP isa (.block c.hRedT) s fun t =>
      sv c base t PT = k % c.C.n ∧ Kp [.r4, .r7, .r10, .r11, .r12] s t ∧ Unch base (hRedTW c) s.mem t.mem := by
  have h7 := hc.n10
  have h0 := hc.n0
  have hn := hs.nowrap
  have hsz : size = 8192 := rfl
  obtain eDX : c.sl DX = 64 + 8 * c.n * 17 := sl_eq c DX
  obtain eTMP : c.sl TMP = 64 + 8 * c.n * 2 := sl_eq c TMP
  obtain eMN : c.sl MN = 64 + 8 * c.n * 1 := sl_eq c MN
  obtain ePT : c.sl PT = 64 + 8 * c.n * 30 := sl_eq c PT
  unfold Cfg.hRedT
  refine wp_step (exec_li (by decide)) ?_
  refine wp_step (std_ok (hs.write _ _) (h3.write _) (by decide) (d := c.sl DX + 8 * c.n)
    (by rw [eDX]; omega_arith) (by omega_arith)) ?_
  refine wp_step (exec_addi (by decide) (by omega_arith)) ?_
  refine wp_step (exec_addi (by decide) (show c.sl MN < 2 ^ 15 by omega_arith)) ?_
  simp only [List.append_eq, List.nil_append, Nat.zero_add, write_gpr, ite_true]
  generalize hm₂ : (State.write s .r11 0#64).mem.writeW (off base (c.sl DX + 8 * c.n)) 0#64 = m₂
  obtain om₂ : Outside base (c.sl DX + 8 * c.n) 8 s.mem m₂ := by
    rw [← hm₂]; exact writeW_outside _ _ _ (by omega_arith)
  obtain top : word m₂ base (c.sl DX + 8 * c.n) = 0#64 := by rw [← hm₂]; exact word_writeW_self _ _ _ _
  obtain vDX : wordsVal m₂ base (c.sl DX) (c.n + 1) = k := by
    rw [wordsVal_succ_top, top, om₂.wordsVal (.inl (by omega_arith)) (by omega_arith), hk]
    simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.mul_zero, Nat.add_zero]
  refine WP.mono (csub_ok (M := c.MN') (src := c.sl DX) (O := c.sl PT) (m := c.C.n)
    ((((hs.write _ _).store _).write _ _).write _ _) ((((h3.write _).store _).write _).write _) ?_ ?_
    ⟨?_, ?_, ?_, ?_, sl_al c _, sl_al c _, ?_, ?_, ?_, ?_⟩ h0 ?_ ?_) fun t ⟨vt, ot, kt⟩ => ?_
  · simp only [At, write_gpr, reduceCtorEq, ite_false, ite_true]
    rw [h3, off_add, Nat.zero_add]
  · simp only [At, write_gpr, reduceCtorEq, ite_false, ite_true, Cfg.MN']
    rw [h3, off_add, Nat.zero_add]
  · show c.sl DX + 8 * (c.n + 1) ≤ size; omega_arith
  · show c.sl TMP + 8 * c.n ≤ size; omega_arith
  · show c.sl MN + 8 * c.n ≤ size; omega_arith
  · show c.sl PT + 8 * c.n ≤ size; omega_arith
  · show c.sl DX + 8 * (c.n + 1) ≤ c.sl TMP ∨ c.sl TMP + 8 * c.n ≤ c.sl DX; omega_arith
  · show c.sl MN + 8 * c.n ≤ c.sl TMP ∨ c.sl TMP + 8 * c.n ≤ c.sl MN; omega_arith
  · show c.sl DX + 8 * c.n ≤ c.sl PT ∨ c.sl PT + 8 * c.n ≤ c.sl DX; omega_arith
  · show c.sl TMP + 8 * c.n ≤ c.sl PT ∨ c.sl PT + 8 * c.n ≤ c.sl TMP; omega_arith
  · show wordsVal m₂ base (c.sl MN) c.n = c.C.n
    rw [om₂.wordsVal (.inl (by omega_arith)) (by omega_arith)]
    exact hmn
  · show wordsVal m₂ base (c.sl DX) (c.n + 1) < 2 * c.C.n
    rw [vDX]; exact hk2
  · refine ⟨?_, ?_, ?_⟩
    · show wordsVal t.mem base (c.sl PT) c.n = k % c.C.n
      have vt' : wordsVal t.mem base (c.sl PT) c.n = wordsVal m₂ base (c.sl DX) (c.n + 1) % c.C.n := vt
      rw [vt', vDX]
    · exact ((((Kp.write _ _ (by decide)).trans (Kp.store _ _ _)).trans
        (Kp.write _ _ (by decide))).trans (Kp.write _ _ (by decide))).trans (kt.mono (by decide))
    · have ot' : Unch base [(c.sl TMP, 8 * c.n), (c.sl PT, 8 * c.n)] m₂ t.mem := ot
      have om' : Unch base [(c.sl DX + 8 * c.n, 8)] s.mem m₂ := om₂.unch
      refine (om'.trans ot').cover fun w hw => ?_
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl
      · exact ⟨_, List.mem_cons_self .., by dsimp only; omega_arith, by dsimp only; omega_arith⟩
      · exact ⟨_, by simp [hRedTW], Nat.le_refl _, Nat.le_refl _⟩
      · exact ⟨_, by simp [hRedTW], Nat.le_refl _, Nat.le_refl _⟩

/-- `Cfg.hPrepWR`: the bits of `B = k mod n + c₀` in the fifth table of bits,
from `k < 2n` in `DX`. -/
theorem hPrepWR_ok (hc : CfgOk c) {s : State} {base : Addr} (hs : Ws s base size) (h3 : At s base .r3 0)
    {c0 k : Nat} (hk : wordsVal s.mem base (c.sl DX) c.n = k) (hmn : sv c base s MN = c.C.n)
    (hk2 : k < 2 * c.C.n) (hc0 : c0 < 2 ^ (64 * (c.n + 1)))
    (hB : k % c.C.n + c0 < 2 ^ (64 * (c.n + 1))) :
    WP isa (c.hPrepWR c0) s fun t =>
      (∀ q < 64 * (c.n + 1), t.mem (off base (c.hbW + q)) = if (k % c.C.n + c0).testBit q then 1 else 0) ∧
      Kp [.r4, .r5, .r6, .r7, .r10, .r11, .r12, .r31] s t ∧ Unch base (hRedTW c ++ hPrepWW c) s.mem t.mem := by
  unfold Cfg.hPrepWR
  refine WP.seq (WP.mono (hRedT_ok hc hs h3 hk hmn hk2) fun u ⟨vu, ku, ou⟩ => ?_)
  refine WP.mono (hPrepWC_ok hc (ku.ws hs) (ku.at h3) (src := PT) (by decide) (by decide) vu hc0 hB)
    fun t ⟨bt, kt, ot⟩ => ⟨bt, (ku.mono (by decide)).trans kt, ou.trans ot⟩

/-- What `Cfg.hPrepWR` writes, slot by slot (`hPrepWf`), and the fifth table
of bits. -/
theorem unch_hRedWf (hn4 : 4 ≤ c.n) {base : Addr} {m m' : Mem} (h : Unch base (hRedTW c ++ hPrepWW c) m m') :
    Unch base (hPrepWf c ++ [(c.hbW, 64 * (c.n + 1))]) m m' := by
  obtain eACC : c.sl ACC = 64 + 8 * c.n * 29 := sl_eq c ACC
  obtain ePT : c.sl PT = 64 + 8 * c.n * 30 := sl_eq c PT
  have h1 : Unch base ([] ++ (c.sl DX, 8 * c.n * 10) ::
      [(c.sl ACC, 8 * c.n * 2), (c.sl TMP, 8 * c.n), (c.hbW, 64 * (c.n + 1))]) m m' :=
    h.cover fun w hw => by
      simp only [hRedTW, hPrepWW, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with (rfl | rfl | rfl) | (rfl | rfl | rfl)
      · exact ⟨(c.sl DX, 8 * c.n * 10), by simp, Nat.le_refl _, by dsimp only; omega_using [hn4]⟩
      · exact ⟨(c.sl TMP, 8 * c.n), by simp, Nat.le_refl _, Nat.le_refl _⟩
      · exact ⟨(c.sl ACC, 8 * c.n * 2), by simp, by dsimp only; omega_using [eACC, ePT],
          by dsimp only; omega_using [eACC, ePT]⟩
      · exact ⟨(c.sl DX, 8 * c.n * 10), by simp, Nat.le_refl _, by dsimp only; omega_using [hn4]⟩
      · exact ⟨(c.sl ACC, 8 * c.n * 2), by simp, Nat.le_refl _, by dsimp only; omega_using [hn4]⟩
      · exact ⟨_, by simp, Nat.le_refl _, Nat.le_refl _⟩
  have h2 := unch_runs h1
  rw [List.nil_append] at h2
  have h3 := unch_runs (V := (List.range 10).map (fun i => (c.sl DX + 8 * c.n * i, 8 * c.n))) h2
  simpa only [hPrepWf, List.append_assoc, List.cons_append, List.nil_append] using h3

end VG.Proof.Ecdsa.PPC64LE
