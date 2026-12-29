module

-- separate module: the comparison and the whole body, which the digest's hash and the layers do not need

public import VerifiedGarbage.Proof.Framework.Arm.CodeFp
meta import VerifiedGarbage.Proof.Framework.Arm.CodeFp
public import VerifiedGarbage.Proof.Framework.Arm.SavedFp
public import VerifiedGarbage.Proof.SlhDsa.Arm.VerifyTopLoop
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset

/-!
# SLH-DSA on ARMv7, `verify`: the body

The comparison of the last root with `PK.root`, without a branch, and the
epilogue (`tail_ok`); then the body as a whole, for any digest's hash `hD`
that computes the digest to `oDigest` keeping `Ctx` and `HRegs`
(`bodyWith_ok`, which SHA2's verification shares), from the entry state:
`BodyPost`, 1 if the root is `PK.root` and 0 if not (`vOk`). As AArch64's
(`Proof/SlhDsa/AArch64/VerifyTopBody.lean`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.Arm.VerifyTop

open VG VG.Arm VG.Arm.Steps
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.Arm (Layout mov)
open VG.Proof.SlhDsa.X86_64.VerifyTop (VPar)
open VG.Proof.SlhDsa.Arm (at' scratchLen forsPkContract xmssPkContract)
open VG.Proof.SlhDsa.Arm.Top
open VG.Proof.SlhDsa.Arm.Blocks
open VG.Proof.SlhDsa.Arm.Sign (scrB SCR STK Only12)

/-! ## Words and bytes -/

theorem eq_of_bytes32 {x y : BitVec 32}
    (h : ∀ j < 4, x.extractLsb' (8 * j) 8 = y.extractLsb' (8 * j) 8) : x = y := by
  ext i hi
  have e := congrArg (fun v : Byte => v.getLsbD (i % 8)) (h (i / 8) (by omega_using [hi]))
  simp only [BitVec.getLsbD_extractLsb', show i % 8 < 8 from Nat.mod_lt _ (by decide),
    decide_true, Bool.true_and] at e
  rw [show 8 * (i / 8) + i % 8 = i by omega_using []] at e
  simpa only [BitVec.getLsbD_eq_getElem hi] using e

theorem bytes4_eq (m : Mem) (A B : Addr) : bytesAt m A 4 = bytesAt m B 4 ↔ m.readW A 32 = m.readW B 32 := by
  constructor
  · intro h
    apply eq_of_bytes32
    intro j hj
    rw [← Mem.readW_byte m A hj, ← Mem.readW_byte m B hj]
    have := congrArg (fun l : List Byte => l[j]?) h
    simpa [bytesAt, hj] using this
  · intro h
    simp only [bytesAt]
    refine List.map_congr_left fun j hj => ?_
    have hj' := List.mem_range.mp hj
    rw [Mem.readW_byte m A hj', Mem.readW_byte m B hj', h]

theorem bytes_eq_words (m : Mem) (A B : Addr) : ∀ w, bytesAt m A (4 * w) = bytesAt m B (4 * w) ↔
    ∀ i < w, m.readW (A + BitVec.ofNat 64 (4 * i)) 32 = m.readW (B + BitVec.ofNat 64 (4 * i)) 32
  | 0 => by simp [bytesAt]
  | w + 1 => by
    rw [show 4 * (w + 1) = 4 * w + 4 by omega_using [], bytesAt_add, bytesAt_add]
    have iff : bytesAt m A (4 * w) ++ bytesAt m (A + BitVec.ofNat 64 (4 * w)) 4 =
        bytesAt m B (4 * w) ++ bytesAt m (B + BitVec.ofNat 64 (4 * w)) 4 ↔
        bytesAt m A (4 * w) = bytesAt m B (4 * w) ∧
          bytesAt m (A + BitVec.ofNat 64 (4 * w)) 4 = bytesAt m (B + BitVec.ofNat 64 (4 * w)) 4 :=
      ⟨fun h => List.append_inj h (by rw [bytesAt_len, bytesAt_len]), fun ⟨h1, h2⟩ => by rw [h1, h2]⟩
    rw [iff, bytes_eq_words m A B w, bytes4_eq]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · exact h1 i hi
      · exact h2
    · intro h
      exact ⟨fun i hi => h i (by omega_using [hi]), h w (by omega_using [])⟩

theorem nz_bit (x : BitVec 32) : ((0 - x) ||| x) >>> 31 = if x = 0 then 0 else 1 := by
  by_cases h : x = 0
  · subst h; rfl
  · simp only [h, ↓reduceIte]
    obtain hx : x.toNat ≠ 0 := fun h' => h (BitVec.eq_of_toNat_eq h')
    have hlt := x.isLt
    obtain hneg : (0 - x).toNat = 2 ^ 32 - x.toNat := by
      rw [BitVec.toNat_sub, show (0 : BitVec 32).toNat = 0 from rfl]; omega_using [hx, hlt]
    obtain h1 : 2 ^ 31 ≤ ((0 - x) ||| x).toNat := by
      rw [BitVec.toNat_or]
      rcases Nat.lt_or_ge x.toNat (2 ^ 31) with h2 | h2
      · exact Nat.le_trans (by omega_using [hneg, h2, hx]) (Nat.left_le_or (m := x.toNat))
      · exact Nat.le_trans h2 Nat.right_le_or
    obtain h2 := ((0 - x) ||| x).isLt
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, show (1 : BitVec 32).toNat = 1 from rfl]
    omega_using [h1, h2]

theorem or_xor_zero (a b c : BitVec 32) : (a ||| (b ^^^ c)) = 0 ↔ a = 0 ∧ b = c := by
  rw [← BitVec.xor_eq_zero_iff (x := b)]
  exact BitVec.or_eq_zero_iff

/-! ## The comparison and the epilogue -/

/-- After `w` words of the comparison. -/
def CI (S : BitVec 32) (t : State) (w : Nat) (u : State) : Prop :=
  (∀ r, r ≠ .r1 → r ≠ .r2 → r ≠ .r3 → u.gpr r = t.gpr r) ∧ u.mem = t.mem ∧ Keep t u ∧
    (u.gpr .r1 = 0 ↔ ∀ i < w, t.mem.readW (at' S Layout.oMsg + BitVec.ofNat 64 (4 * i)) 32 =
      t.mem.readW (at' S Layout.oPkRoot + BitVec.ofNat 64 (4 * i)) 32)

theorem cmp_ok {p : Params} (hn : NOk p.n) {σ t : State} (hK : VG p σ) (hc : Ctx p σ t) {is : List Instr}
    {Q : State → Prop}
    (k : ∀ u, (∀ r, r ≠ .r1 → r ≠ .r2 → r ≠ .r3 → u.gpr r = t.gpr r) → u.mem = t.mem → Keep t u →
      u.gpr .r1 = (if bytesAt t.mem (at' (scrB σ) Layout.oMsg) p.n =
        bytesAt t.mem (at' (scrB σ) Layout.oPkRoot) p.n then 1 else 0) → WP isa (.block is) u Q) :
    WP isa (.block (Impl.SlhDsa.Arm.Verify.compareRoot p ++ is)) t Q := by
  have hn32 := hn.le
  have h4 := hn.four
  have hS := hc.scr hK
  have fS := hS.fit
  rw [scratchLen_eq] at fS
  unfold Impl.SlhDsa.Arm.Verify.compareRoot
  simp only [List.cons_append, List.append_assoc]
  refine wp_mov (eval_imm (by decide)) fun t₀ u₀ => ?_
  refine wp_app (P := CI (scrB σ) t (p.n / 4)) (wp_range_flatMap (P := CI (scrB σ) t) (p.n / 4)
    ⟨fun r h _ _ => u₀.other r h, u₀.mem, upd_keep u₀, by rw [u₀.gpr]; exact ⟨fun _ _ h => absurd h (by omega_using []),
      fun _ => rfl⟩⟩ (fun w hw u ⟨hg, hm, hk, hz⟩ => ?_)) fun u ⟨hg, hm, hk, hz⟩ => ?_
  · have hu4 : u.gpr .r4 = scrB σ := by rw [hg _ (by decide) (by decide) (by decide), hc.r4]
    have hSu : Scr u (scrB σ) := hS.keep (by rw [hg _ (by decide) (by decide) (by decide)]) hk
    have hw4 : 4 * w + 4 ≤ p.n := by omega_using [hw, h4]
    refine wp_ldr' (by rw [oMsg_eq]; omega_using [hw4, hn32]) (by rw [hu4]; rw [oMsg_eq]; omega_using [fS, hw4, hn32])
      (by rw [hu4]; exact inRegions_wr (hSu.wrIn (by rw [oMsg_eq]; omega_using [hw4, hn32]))) fun u₁ v₁ => ?_
    refine wp_ldr' (by rw [oPkRoot_eq]; omega_using [hw4, hn32])
      (by rw [v₁.other _ (by decide), hu4]; rw [oPkRoot_eq]; omega_using [fS, hw4, hn32])
      (by rw [v₁.other _ (by decide), hu4, v₁.rd, v₁.wr]
          exact inRegions_wr (hSu.wrIn (by rw [oPkRoot_eq]; omega_using [hw4, hn32]))) fun u₂ v₂ => ?_
    refine wp_dp (op := .eor) (eval_reg _ _) fun u₃ v₃ => wp_dp (op := .orr) (eval_reg _ _) fun u₄ v₄ =>
      WP.block_nil ⟨fun r h1 h2 h3 => ?_, ?_, ?_, ?_⟩
    · rw [v₄.other _ h1, v₃.other _ h2, v₂.other _ h3, v₁.other _ h2, hg r h1 h2 h3]
    · rw [v₄.mem, v₃.mem, v₂.mem, v₁.mem, hm]
    · exact hk.trans ((upd_keep v₁).trans ((upd_keep v₂).trans ((upd_keep v₃).trans (upd_keep v₄))))
    · rw [v₄.gpr, v₃.other _ (by decide), v₂.other _ (by decide), v₁.other _ (by decide)]
      simp only [dpAp]
      rw [v₃.gpr, v₂.other _ (by decide), v₁.gpr, v₂.gpr, v₁.mem]
      simp only [dpAp]
      rw [v₁.other _ (by decide), hu4, hm, or_xor_zero, hz, at'_add, at'_add]
      constructor
      · rintro ⟨h1, h2⟩ i hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
        · exact h1 i hi
        · exact h2
      · intro h
        exact ⟨fun i hi => h i (by omega_using [hi]), h w (by omega_using [])⟩
  · refine wp_mov (eval_imm (by decide)) fun u₁ v₁ => wp_dp (op := .sub) (eval_reg _ _) fun u₂ v₂ =>
      wp_dp (op := .orr) (eval_reg _ _) fun u₃ v₃ => wp_mov (eval_lsr ⟨by decide, by decide⟩) fun u₄ v₄ =>
      wp_mov (eval_imm (by decide)) fun u₅ v₅ => wp_dp (op := .sub) (eval_reg _ _) fun u₆ v₆ => k u₆ ?_ ?_ ?_ ?_
    · intro r h1 h2 h3
      rw [v₆.other _ h1, v₅.other _ h3, v₄.other _ h2, v₃.other _ h2, v₂.other _ h2, v₁.other _ h2, hg r h1 h2 h3]
    · rw [v₆.mem, v₅.mem, v₄.mem, v₃.mem, v₂.mem, v₁.mem, hm]
    · exact hk.trans ((upd_keep v₁).trans ((upd_keep v₂).trans ((upd_keep v₃).trans ((upd_keep v₄).trans
        ((upd_keep v₅).trans (upd_keep v₆))))))
    · have hw' := bytes_eq_words t.mem (at' (scrB σ) Layout.oMsg) (at' (scrB σ) Layout.oPkRoot) (p.n / 4)
      rw [h4] at hw'
      have e1 : u₅.gpr .r1 = u.gpr .r1 := by
        rw [v₅.other _ (by decide), v₄.other _ (by decide), v₃.other _ (by decide), v₂.other _ (by decide),
          v₁.other _ (by decide)]
      rw [v₆.gpr, v₅.gpr, v₅.other _ (by decide), v₄.gpr, v₃.gpr, v₂.gpr, v₁.gpr]
      simp only [dpAp]
      rw [v₂.other _ (by decide), v₁.other _ (by decide), nz_bit]
      by_cases hb : bytesAt t.mem (at' (scrB σ) Layout.oMsg) p.n = bytesAt t.mem (at' (scrB σ) Layout.oPkRoot) p.n
      · have h0 : u.gpr .r1 = 0 := hz.mpr (hw'.mp hb)
        simp only [hb, h0, ↓reduceIte]; rfl
      · have h0 : u.gpr .r1 ≠ 0 := fun h => hb (hw'.mpr (hz.mp h))
        simp only [hb, h0, ↓reduceIte]; rfl

/-- The comparison and the epilogue: the caller's registers back, and the result. -/
theorem tail_ok {p : Params} (hn : NOk p.n) {σ t : State} (hK : VG p σ) (hc : Ctx p σ t) :
    WP isa (.block (Impl.SlhDsa.Arm.Verify.compareRoot p ++
      Impl.SlhDsa.Arm.restoreRegsAt Layout.oTop Impl.SlhDsa.Arm.Shake.topSaved ++ [mov .r0 .r1])) t fun w =>
      restPreserved σ w ∧ w.gpr .r0 = (if bytesAt t.mem (at' (scrB σ) Layout.oMsg) p.n =
        bytesAt t.mem (at' (scrB σ) Layout.oPkRoot) p.n then 1 else 0) := by
  rw [List.append_assoc]
  refine cmp_ok hn hK hc fun u hg hm hk e => ?_
  have hS : Scr u (scrB σ) := (hc.scr hK).keep (by rw [hg _ (by decide) (by decide) (by decide)]) hk
  refine wp_app (restoreTop_ok (σ := σ) hS (by rw [hm]; exact hc.saved)) fun u' ⟨cs, other, _, kk⟩ => ?_
  refine wp_movr fun w uw => WP.block_nil ⟨⟨fun r hr h11 => ?_, by rw [uw.sp, kk.sp, hk.sp, hc.sp]⟩, ?_⟩
  · rw [uw.other r (by rintro rfl; revert hr; decide), cs r hr h11]
  · rw [uw.gpr, other _ (by decide), e]

/-! ## The body -/

theorem verifyBodyWith_eq (p : Params) (f : Impl.SlhDsa.Arm.Shake.Fns) (g : Impl.SlhDsa.Arm.Verify.VFns)
    (hD : Prog isa) :
    Impl.SlhDsa.Arm.Verify.verifyBodyWith p f g hD =
      .seq (.block (Impl.SlhDsa.Arm.Verify.verifyPro p)) (.seq hD
        (.seq (fblock p)
          (.seq (.call g.forsPkName (Impl.SlhDsa.Arm.Verify.forsPk p f))
            (.seq (.block (([.mov .r6 (.imm 0), mov .r5 .r10] : List Instr) ++ Impl.SlhDsa.Arm.addI .r5 (p.n + p.forsSigLen) .r0))
              (.seq (.loop (Impl.SlhDsa.Arm.Verify.layerBody p f g) .ne)
                (.block (Impl.SlhDsa.Arm.Verify.compareRoot p ++
                  Impl.SlhDsa.Arm.restoreRegsAt Layout.oTop Impl.SlhDsa.Arm.Shake.topSaved ++ [mov .r0 .r1]))))))) :=
  rfl

/-- What the hypotheses about the internal functions of verification say. -/
structure VFnsOk (p : Params) (f : Impl.SlhDsa.Arm.Shake.Fns) : Prop where
  fors : Verified Arm.target (Impl.SlhDsa.Arm.Verify.forsPk p f) (forsPkContract p)
  forsN : (Impl.SlhDsa.Arm.Verify.forsPk p f).noFrames = true
  xmss : Verified Arm.target (Impl.SlhDsa.Arm.Verify.xmssPk p f) (xmssPkContract p)
  xmssN : (Impl.SlhDsa.Arm.Verify.xmssPk p f).noFrames = true
  forsF : noFp (Impl.SlhDsa.Arm.Verify.forsPk p f) = true
  xmssF : noFp (Impl.SlhDsa.Arm.Verify.xmssPk p f) = true

/-- The body does not write `r11`, given that the digest's hash does not. -/
theorem bodyWith_fp {p : Params} {f : Impl.SlhDsa.Arm.Shake.Fns} (g : Impl.SlhDsa.Arm.Verify.VFns)
    (hF : VFnsOk p f) {hD : Prog isa} (hf : noFp hD = true) :
    noFp (Impl.SlhDsa.Arm.Verify.verifyBodyWith p f g hD) = true := by
  have h₁ := hF.forsF
  have h₂ := hF.xmssF
  code_fp

/-- The body of `verify` with the digest's hash `hD`. -/
theorem bodyWith_ok {p : Params} (hp : VS p) (hd : encodable (BitVec.ofNat 32 p.d) = true)
    {f : Impl.SlhDsa.Arm.Shake.Fns} (g : Impl.SlhDsa.Arm.Verify.VFns) (hF : VFnsOk p f)
    {σ s : State} (hK : VG p σ) (hsl : sigL σ = p.sigLen) (hs : Only12 σ s) {hD : Prog isa} (hf : noFp hD = true)
    (hDok : ∀ t, Ctx p σ t → HRegs σ t →
      WP isa hD t fun t' => Ctx p σ t' ∧ HRegs σ t' ∧ bytesAt t'.mem (at' (scrB σ) Layout.oDigest) p.m = Dv p σ ∧
        MidV p σ t') :
    WP isa (Impl.SlhDsa.Arm.Verify.verifyBodyWith p f g hD) s (BodyPost p σ) := by
  refine WP.of_fp (bodyWith_fp g hF hf) ?_
  rw [verifyBodyWith_eq]
  refine WP.seq (WP.mono (pro_ok hp.nv hK hs) fun t₁ ⟨c₁, r₁⟩ => ?_)
  refine WP.seq (WP.mono (hDok t₁ c₁ r₁) fun t₂ ⟨c₂, r₂, D₂, M₂⟩ => ?_)
  refine WP.seq (WP.mono (fblock_ok hp hK c₂ r₂ D₂ M₂) fun u hu => ?_)
  refine WP.seq (WP.mono (fors_ok hp hF.fors hF.forsN g.forsPkName hK hsl hu) fun s' hs' => ?_)
  refine WP.seq (WP.mono (init_ok hp hs') fun w hw => ?_)
  refine WP.seq (WP.mono (loop_ok hp hd g hF.xmss hF.xmssN hK hsl hw) fun t₄ h₄ => ?_)
  refine WP.mono (tail_ok hp.nv hK h₄.ctx) fun w ⟨habi, hret⟩ hfp =>
    ⟨habi.abi (hfp.trans (hs.gpr _ (by decide))), ?_⟩
  have hk1 := h₄.ctx.keys 1 (by decide)
  simp only [Nat.mul_one] at hk1
  rw [show Layout.oPkSeed + 32 = Layout.oPkRoot from rfl] at hk1
  rw [hret, h₄.msg, hk1]
  by_cases e : (htV p σ p.d).1 = PKr p σ
  · simp only [vOk, e, beq_self_eq_true, ↓reduceIte]
  · simp only [vOk, e, ↓reduceIte, beq_iff_eq]

end VG.Proof.SlhDsa.Arm.VerifyTop
