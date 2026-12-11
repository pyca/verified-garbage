module

public import VerifiedGarbage.Proof.Weierstrass.Arm.TCombH
public import VerifiedGarbage.Proof.Weierstrass.HambSafe
public import VerifiedGarbage.Proof.Weierstrass.JacMadd
public import VerifiedGarbage.Proof.Framework.IsPrime
import VerifiedGarbage.Proof.Framework.Arm.Call
import VerifiedGarbage.Proof.Framework.Arm.RelCT
import VerifiedGarbage.Proof.Framework.Covers
import VerifiedGarbage.Proof.Framework.Arm.Exec
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Weierstrass.Arm.Loop
import VerifiedGarbage.Proof.Weierstrass.Arm.Saves
import VerifiedGarbage.Proof.Framework.Arm.Syms

/-!
# Hamburg's signed comb with incomplete additions, on 32-bit ARM

`combA` (`Impl/Weierstrass/Arm/TCombH.lean`): each round's combs from the
first up, into the point functions' `P` in Jacobian coordinates (`HInvA`):
comb `0`'s entry loaded, combs `1 … J - 2`'s by the incomplete mixed addition
(`jmaddStep_ok`: `InvJ.madd`, which `hamb_ne` shows exact there), then `P` to
homogeneous coordinates and the top comb's entry by the complete mixed
addition, into `O` (`topStep_ok`). `R` holds the rounds above, kept through
the round, and is doubled before it and `O` added after it (`roundA_ok`), so
that `combA_ok` ends with what `combH_ok` does: `R = [hHi 0]P`.
-/

-- separate module: the comb with incomplete additions, which only the
-- signatures' generator (`Proof/Ecdsa/Arm/HComb.lean`) uses.

@[expose] public section

namespace VG.Proof.Weierstrass.Arm.TCombA

open VG VG.Arm VG.Impl.Weierstrass VG.Impl.Weierstrass.Arm VG.Impl.Weierstrass.Arm.Point VG.Impl.Mont.Arm
open VG.Proof.Mont VG.Proof.Mont.Arm VG.Proof.X25519.Arm
open VG.Proof.Weierstrass.Arm.Point VG.Proof.Weierstrass.Arm.TComb VG.Proof.Weierstrass.Arm.TCombH
open Spec.Weierstrass

/-! ## Flags and the counter -/

/-- `Z` for `c = v`, from `r11 = c + 2²² i`. -/
theorem hcIs_ok {s : State} {c i v : Nat} (hc : c < 256) (hv : v < 256)
    (enc : encodable (BitVec.ofNat 32 v) = true)
    (g : s.gpr .r11 = BitVec.ofNat 32 (TCombCfg.hctr c i)) :
    WP isa (.block (hcIs v)) s fun t => t.z = decide (c = v) ∧ RegOnly [.r4] s t := by
  unfold hcIs
  refine wp_dp (op2_imm (by decide)) fun s₁ u₁ => wp_cmp (op2_imm enc) fun s₂ f₂ z₂ =>
    WP.block_nil ⟨?_, ⟨(u₁.rest (by simp)).trans (f₂.rest _), by rw [f₂.mem, u₁.mem]⟩⟩
  rw [z₂, u₁.gpr, dpVal, g, hctr_and hc]
  exact ofNat_sub_beq (by omega_using [hc]) (by omega_using [hv])

/-- `Z` for `r11 = c + 2²² i`, from `r11 = v`. -/
theorem hIs_ok {s : State} {c i v : Nat}
    (e1 : encodable (BitVec.ofNat 32 (4194304 * i)) = true) (e2 : encodable (BitVec.ofNat 32 c) = true)
    (hv : v < 2 ^ 32) (ht : TCombCfg.hctr c i < 2 ^ 32) (g : s.gpr .r11 = BitVec.ofNat 32 v) :
    WP isa (.block (hIs c i)) s fun t => t.z = decide (v = TCombCfg.hctr c i) ∧ RegOnly [.r4] s t := by
  unfold hIs
  refine wp_mov (op2_imm e1) fun s₁ u₁ => wp_dp (op2_imm e2) fun s₂ u₂ => wp_cmp (op2_reg _ _) fun s₃ f₃ z₃ =>
    WP.block_nil ⟨?_, ⟨(u₁.rest (by simp)).trans ((u₂.rest (by simp)).trans (f₃.rest _)),
      by rw [f₃.mem, u₂.mem, u₁.mem]⟩⟩
  rw [z₃, u₂.other .r11 (by decide), u₁.other .r11 (by decide), g, u₂.gpr, dpVal, u₁.gpr, ← BitVec.ofNat_add,
    show 4194304 * i + c = TCombCfg.hctr c i by rw [TCombCfg.hctr, Nat.add_comm]]
  exact ofNat_sub_beq hv ht

/-- `r11 += 1`, then `Z` for `c + 1 = J`. -/
theorem incr_ok {s : State} {c i J : Nat} (hc : c < J) (hJ : J < 256) (hi : i < 1024)
    (enc : encodable (BitVec.ofNat 32 J) = true)
    (g : s.gpr .r11 = BitVec.ofNat 32 (TCombCfg.hctr c i)) :
    WP isa (.block (([.dp .add .r11 .r11 (.imm 1)] : List Instr) ++ hcIs J)) s fun t =>
      t.gpr .r11 = BitVec.ofNat 32 (TCombCfg.hctr (c + 1) i) ∧ t.z = decide (c + 1 = J) ∧
        RegOnly [.r4, .r11] s t := by
  refine wp_dp (op2_imm (by decide)) fun s₁ u₁ => ?_
  obtain g₁ : s₁.gpr .r11 = BitVec.ofNat 32 (TCombCfg.hctr (c + 1) i) := by
    rw [u₁.gpr, dpVal, g]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, TCombCfg.hctr]
    have : (1 : BitVec 32).toNat = 1 := rfl
    rw [this]
    omega_using [hc, hJ, hi]
  refine WP.mono (hcIs_ok (by omega_using [hc, hJ]) hJ enc g₁) fun t ⟨zt, kt⟩ =>
    ⟨by rw [kt.keep.gpr .r11 (by decide)]; exact g₁, zt,
      ⟨(u₁.rest (by simp)).trans (kt.keep.mono (by simp)), by rw [kt.mem, u₁.mem]⟩⟩

/-! ## Point functions of any formula -/

/-- A call of the point function made of `ops` (`OpsOk`), from the working
space at `r12`: `formCall_ok` for any formula. -/
theorem opsCall_ok {S : Impl.Weierstrass.Mont.Modulus} {m k : Nat} [NeZero m] (hm : S.m = m) (hk : S.k = k)
    (hM : VG.Proof.Weierstrass.Arm.Mont.ModOk k m) (hodd : m % 2 = 1) (hk6 : k ≤ 6) (nm : String) {ops : List FOp}
    (hO : OpsOk ops) {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) (hf : Far s base 8192)
    (hlt : ∀ x ∈ rIds, wordsVal s.mem base (enc k false x) k < m) {u : Bool} :
    WP isa (opsCall S nm ops u) s fun s' => Rest [.r10, .r0, .r1, .r2, .r3] s s' ∧
      Outs base [(Impl.Weierstrass.Point.oAt k, 3 * Impl.Weierstrass.Point.elemBytes k),
        (Impl.Weierstrass.Point.ownAt k, 4096 - Impl.Weierstrass.Point.ownAt k)] s.mem s'.mem ∧
      (∀ j < 3, wordsVal s'.mem base (enc k false j) k < m) ∧
      (Eb k m false s'.mem base 0, Eb k m false s'.mem base 1, Eb k m false s'.mem base 2) =
        (runOps (ops) (Eb k m false s.mem base) 0,
          runOps (ops) (Eb k m false s.mem base) 1,
          runOps (ops) (Eb k m false s.mem base) 2) := by
  obtain ⟨c, w, m', k', d⟩ := S
  dsimp only at hm hk
  subst hm hk
  rw [opsCall]
  refine WP.seq (wp_mov (op2_reg _ _) fun s₁ u₁ => wp_mov (op2_reg _ _) fun s₂ u₂ => WP.block_nil ?_)
  obtain k₂ : Rest [.r10, .r0] s s₂ := (u₁.rest (by simp)).trans (u₂.rest (by simp))
  obtain m₂ : s₂.mem = s.mem := by rw [u₂.mem, u₁.mem]
  obtain g10 : s₂.gpr .r10 = s.gpr .lr := by rw [u₂.other _ (by decide), u₁.gpr]
  obtain g0 : s₂.gpr .r0 = s.gpr .r12 := by rw [u₂.gpr, u₁.other _ (by decide)]
  obtain hf₂ : Far s₂ base 8192 := hf.of_rest k₂
  obtain hcov : Covers [⟨base, 8192⟩] s₂.wr := by
    obtain h := hf₂.write (d := 0) (n := 8192) (by omega_using [])
    simp only [off, BitVec.add_zero] at h
    exact Covers.one h
  obtain e0 : ∀ t : State, t.gpr .r0 = s.gpr .r12 → State.addr (t.gpr .r0) = base := fun t h => by
    rw [h]; exact hs.wb
  refine WP.seq (WP.callCalls (k := ⟨fun t => PrePt k' m' false t ∧ t.gpr .r0 = s.gpr .r12 ∧ t.mem = s.mem,
      fun t t' => Outs (State.addr (t.gpr .r0)) [(Impl.Weierstrass.Point.oAt k', 3 * Impl.Weierstrass.Point.elemBytes k'),
          (Impl.Weierstrass.Point.ownAt k', 4096 - Impl.Weierstrass.Point.ownAt k')] t.mem t'.mem ∧
        t'.gpr .r12 = t.gpr .r0 ∧
        (∀ j < 3, wordsVal t'.mem (State.addr (t.gpr .r0)) (enc k' false j) k' < m') ∧
        (Eb k' m' false t'.mem (State.addr (t.gpr .r0)) 0, Eb k' m' false t'.mem (State.addr (t.gpr .r0)) 1,
          Eb k' m' false t'.mem (State.addr (t.gpr .r0)) 2) =
        (runOps (ops) (Eb k' m' false t.mem (State.addr (t.gpr .r0))) 0,
          runOps (ops) (Eb k' m' false t.mem (State.addr (t.gpr .r0))) 1,
          runOps (ops) (Eb k' m' false t.mem (State.addr (t.gpr .r0))) 2),
      fun _ _ => True, none⟩)
    (fun t ⟨hp, _, _⟩ => by
      obtain ⟨tr, t', he, A, O, R, L, E⟩ :=
        fnOps_ok (S := ⟨c, w, m', k', d⟩) hM hodd hO hp
      exact ⟨tr, t', he, A, O, R, L, E⟩)
    (rd := []) (wr := [⟨base, 8192⟩])
    ⟨⟨rfl, by rw [State.withRegions_wr, State.withRegions_gpr, State.callEntry_gpr _ (by decide),
        e0 _ g0],
      by rw [State.withRegions_gpr, State.callEntry_gpr _ (by decide), g0, hs.wb_toNat]; exact hf.nowrap,
      hM.n3, hk6,
      fun x hx => by
        rw [State.withRegions_gpr, State.callEntry_gpr _ (by decide), e0 _ g0, State.withRegions_mem,
          State.callEntry_mem, m₂]
        exact hlt x hx⟩,
      by rw [State.withRegions_gpr, State.callEntry_gpr _ (by decide), g0],
      by rw [State.withRegions_mem, State.callEntry_mem, m₂]⟩
    (Covers.right hcov) hcov ?_ (fnOps_noFrames _ _ _ u))
  intro s₇ r₇ w₇ p₇ _ hp₇ _ ⟨O, R, L, E⟩
  simp only [State.withRegions_mem, State.callEntry_mem, m₂, State.withRegions_gpr] at O R L E
  rw [State.callEntry_gpr _ (by decide), g0] at R
  rw [State.callEntry_gpr _ (by decide), e0 _ g0] at O L E
  refine wp_mov (op2_reg _ _) fun s₈ u₈ => WP.block_nil ?_
  have hm : s₈.mem = s₇.mem := u₈.mem
  refine ⟨⟨fun r hr => ?_, by rw [u₈.rd, r₇, k₂.rd], by rw [u₈.wr, w₇, k₂.wr],
    by rw [u₈.sp, p₇, k₂.sp]⟩, by rw [hm]; exact O, by rw [hm]; exact L, by rw [hm]; exact E⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  obtain ⟨h10, h0, h1, h2, h3⟩ := hr
  by_cases hlr : r = .lr
  · subst hlr
    rw [u₈.gpr, hp₇ _ (by decide) (by decide), g10]
  by_cases h12 : r = .r12
  · subst h12
    rw [u₈.other _ (by decide), R]
  obtain hpres : r ∈ preserved := by revert h10 h0 h1 h2 h3 h12 hlr; cases r <;> decide
  rw [u₈.other _ hlr, hp₇ r hpres hlr, k₂.gpr r (by simp [h10, h0])]

theorem jmaddOps_opsOk : OpsOk jmaddOps := ⟨by decide, by decide, by decide⟩

theorem jtohOps_opsOk : OpsOk jtohOps := ⟨by decide, by decide, by decide⟩

theorem jmaddOps_run {F : Type _} [Lean.Grind.CommRing F] (E : Nat → F) :
    (runOps jmaddOps E 0, runOps jmaddOps E 1, runOps jmaddOps E 2) =
      maddJF (E 3) (E 4) (E 5) (E 6) (E 7) := by
  have e0 := ofN_run maddJN_ok rcbIds_apart E 6
  have e1 := ofN_run maddJN_ok rcbIds_apart E 7
  have e2 := ofN_run maddJN_ok rcbIds_apart E 8
  have r := maddJN_run (fun y => E (rcbσ sId pId qId oId y))
  rw [jmaddOps, maddJ_eq]
  rw [show (0 : Nat) = rcbσ sId pId qId oId 6 from rfl, show (1 : Nat) = rcbσ sId pId qId oId 7 from rfl,
    show (2 : Nat) = rcbσ sId pId qId oId 8 from rfl, e0, e1, e2]
  exact r

theorem jtohOps_run {F : Type _} [Lean.Grind.CommRing F] (E : Nat → F) :
    (runOps jtohOps E 0, runOps jtohOps E 1, runOps jtohOps E 2) =
      (E 3 * E 5, E 4 * E 8, E 5 * E 5 * E 5) := rfl

/-! ## The point functions on the comb's slots -/

section
variable {K : TCombCfg} {C : Curve}

theorem eb_P0 (mem : Mem) (base : Addr) :
    Eb K.L.M.n C.p false mem base 3 = toM C.p (2 ^ (64 * K.L.M.n)) (wordsVal mem base K.P.x K.L.M.n) := by
  rw [Eb, enc_3]; rfl
theorem eb_P1 (mem : Mem) (base : Addr) :
    Eb K.L.M.n C.p false mem base 4 = toM C.p (2 ^ (64 * K.L.M.n)) (wordsVal mem base K.P.y K.L.M.n) := by
  rw [Eb, enc_4]; rfl
theorem eb_P2 (mem : Mem) (base : Addr) :
    Eb K.L.M.n C.p false mem base 5 = toM C.p (2 ^ (64 * K.L.M.n)) (wordsVal mem base K.P.z K.L.M.n) := by
  rw [Eb, enc_5]; rfl
theorem eb_Q0 (hq : K.qBase = Impl.Weierstrass.Point.qAt K.L.M.n) (mem : Mem) (base : Addr) :
    Eb K.L.M.n C.p false mem base 6 = toM C.p (2 ^ (64 * K.L.M.n)) (wordsVal mem base K.Q.x K.L.M.n) := by
  rw [Eb, enc_6]; simp only [Bool.false_eq_true, ↓reduceIte, TCombCfg.Q, ptAt, hq]
theorem eb_Q1 (hq : K.qBase = Impl.Weierstrass.Point.qAt K.L.M.n) (mem : Mem) (base : Addr) :
    Eb K.L.M.n C.p false mem base 7 = toM C.p (2 ^ (64 * K.L.M.n)) (wordsVal mem base K.Q.y K.L.M.n) := by
  rw [Eb, enc_7]; simp only [Bool.false_eq_true, ↓reduceIte, TCombCfg.Q, ptAt, hq]
theorem eb_Q2 (hq : K.qBase = Impl.Weierstrass.Point.qAt K.L.M.n) (mem : Mem) (base : Addr) :
    Eb K.L.M.n C.p false mem base 8 = toM C.p (2 ^ (64 * K.L.M.n)) (wordsVal mem base K.Q.z K.L.M.n) := by
  rw [Eb, enc_8]; simp only [Bool.false_eq_true, ↓reduceIte, TCombCfg.Q, ptAt, hq]

/-- A call of the point function made of `ops` on the comb's slots: `O`
holds what `ops` computes from `P`, `Q`, `a` and `3b`, and only `O` and the
functions' own working space change. -/
theorem pcall_ok (h : Layout K) (hq : K.qBase = Impl.Weierstrass.Point.qAt K.L.M.n) {s : State} {base : Addr}
    (hs : Scr s base 4096) (hf : Far s base 8192) (hm : K.F.m = C.p) (hn : K.F.k = K.L.M.n)
    (hM : VG.Proof.Weierstrass.Arm.Mont.ModOk K.L.M.n C.p) (nm : String) {ops : List FOp} (hO : OpsOk ops)
    (hlt : ∀ x ∈ [K.P.x, K.P.y, K.P.z, K.Q.x, K.Q.y, K.Q.z,
      Impl.Weierstrass.Point.aAt K.L.M.n, Impl.Weierstrass.Point.b3At K.L.M.n],
      wordsVal s.mem base x K.L.M.n < C.p) :
    WP isa (opsCall K.F nm ops K.u) s fun t => Rest [.r10, .r0, .r1, .r2, .r3] s t ∧
      Outs base [(Impl.Weierstrass.Point.oAt K.L.M.n, 3 * Impl.Weierstrass.Point.elemBytes K.L.M.n),
        (Impl.Weierstrass.Point.ownAt K.L.M.n, 4096 - Impl.Weierstrass.Point.ownAt K.L.M.n)] s.mem t.mem ∧
      (∀ x ∈ [K.O.x, K.O.y, K.O.z], wordsVal t.mem base x K.L.M.n < C.p) ∧
      tmv C K.L.M.n base t K.O.x = runOps ops (Eb K.L.M.n C.p false s.mem base) 0 ∧
      tmv C K.L.M.n base t K.O.y = runOps ops (Eb K.L.M.n C.p false s.mem base) 1 ∧
      tmv C K.L.M.n base t K.O.z = runOps ops (Eb K.L.M.n C.p false s.mem base) 2 := by
  have hlt' := rIds_lt_of (k := K.L.M.n) (m := C.p) false (mem := s.mem) (base := base) (by
    simpa only [TCombCfg.P, TCombCfg.Q, ptAt, hq, Bool.false_eq_true, ↓reduceIte] using hlt)
  refine WP.mono (opsCall_ok hm hn hM (ModOk.odd hM) h.n6 nm hO hs hf hlt') fun t ⟨kt, ot, lt, et⟩ => ?_
  rw [Eb, Eb, Eb, enc_0, enc_1, enc_2, Prod.mk.injEq, Prod.mk.injEq] at et
  obtain ⟨e0, e1, e2⟩ := et
  refine ⟨kt, ot, ?_, ?_, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    have l0 := lt 0 (by decide)
    have l1 := lt 1 (by decide)
    have l2 := lt 2 (by decide)
    rw [enc_0] at l0; rw [enc_1] at l1; rw [enc_2] at l2
    exact ⟨l0, l1, l2⟩
  · exact e0
  · exact e1
  · exact e2

end

/-! ## A call into `P` -/

/-- What the comb's additions into `P` change: `O`, `P` and `Q`, and the
functions' own working space. -/
def pw (K : TCombCfg) : List (Nat × Nat) :=
  [(Impl.Weierstrass.Point.oAt K.L.M.n, 72 * K.L.M.n),
    (Impl.Weierstrass.Point.ownAt K.L.M.n, 4096 - Impl.Weierstrass.Point.ownAt K.L.M.n)]

theorem pw_sub (K : TCombCfg) : ∀ w ∈ pw K, w ∈ loopWrites K := by
  intro w hw
  simp only [pw, loopWrites, List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
  rcases hw with rfl | rfl <;> simp

/-- Slots apart from `pw` keep their values. -/
theorem pw_keep {K : TCombCfg} (h : Layout K) {base : Addr} {m m' : Mem} (U : Unch base (pw K) m m')
    {x : Nat}
    (hx : x + 8 * K.L.M.n ≤ Impl.Weierstrass.Point.oAt K.L.M.n ∨
      (Impl.Weierstrass.Point.oAt K.L.M.n + 72 * K.L.M.n ≤ x ∧
        x + 8 * K.L.M.n ≤ Impl.Weierstrass.Point.ownAt K.L.M.n)) :
    wordsVal m' base x K.L.M.n = wordsVal m base x K.L.M.n := by
  obtain hl := lay_nums h.n3 h.n6
  apply U.wordsVal
  · simp only [pw, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    rcases hx with hx | ⟨h1, h2⟩
    · exact ⟨.inl hx, .inl (by omega_using [hx, hl])⟩
    · exact ⟨.inr h1, .inl h2⟩
  · rcases hx with hx | ⟨_, hx⟩ <;> omega_using [hx, hl]

theorem params_pw {K : TCombCfg} (h : Layout K) :
    ∀ x ∈ [Impl.Weierstrass.Point.aAt K.L.M.n, Impl.Weierstrass.Point.b3At K.L.M.n],
      Impl.Weierstrass.Point.oAt K.L.M.n + 72 * K.L.M.n ≤ x ∧
        x + 8 * K.L.M.n ≤ Impl.Weierstrass.Point.ownAt K.L.M.n := by
  intro x hx
  exact lay_cases K.L.M.n h.n3 h.n6 (by decide) (by decide) (by decide) (by decide) x hx

theorem q_pw {K : TCombCfg} (h : Layout K) (hq : K.qBase = Impl.Weierstrass.Point.qAt K.L.M.n) :
    ∀ x ∈ [K.Q.x, K.Q.y, K.Q.z],
      Impl.Weierstrass.Point.pAt K.L.M.n + 24 * K.L.M.n ≤ x ∧
        x + 8 * K.L.M.n ≤ Impl.Weierstrass.Point.oAt K.L.M.n + 72 * K.L.M.n := by
  intro x hx
  simp only [TCombCfg.Q, ptAt, hq] at hx
  exact lay_cases K.L.M.n h.n3 h.n6 (by decide) (by decide) (by decide) (by decide) x hx

/-- A call of the point function of `ops`, then `P = O`: `P` holds what `ops`
computes, `Q`, `a` and `3b` are kept, and only `pw` changes. -/
theorem callToP_ok {K : TCombCfg} {C : Curve} (h : Layout K) (hq : K.qBase = Impl.Weierstrass.Point.qAt K.L.M.n)
    {s : State} {base : Addr}
    (hs : Scr s base 4096) (hf : Far s base 8192) (hm : K.F.m = C.p) (hn : K.F.k = K.L.M.n)
    (hM : VG.Proof.Weierstrass.Arm.Mont.ModOk K.L.M.n C.p) (nm : String) {ops : List FOp} (hO : OpsOk ops)
    (hlt : ∀ x ∈ [K.P.x, K.P.y, K.P.z, K.Q.x, K.Q.y, K.Q.z,
      Impl.Weierstrass.Point.aAt K.L.M.n, Impl.Weierstrass.Point.b3At K.L.M.n],
      wordsVal s.mem base x K.L.M.n < C.p) :
    WP isa (.seq (opsCall K.F nm ops K.u) (.block (copyPt K.L.M.n K.P K.O))) s fun t =>
      Rest [.r4, .r10, .r0, .r1, .r2, .r3] s t ∧ Unch base (pw K) s.mem t.mem ∧
      (∀ x ∈ [K.P.x, K.P.y, K.P.z], wordsVal t.mem base x K.L.M.n < C.p) ∧
      (∀ x ∈ [K.Q.x, K.Q.y, K.Q.z], wordsVal t.mem base x K.L.M.n = wordsVal s.mem base x K.L.M.n) ∧
      tmv C K.L.M.n base t K.P.x = runOps ops (Eb K.L.M.n C.p false s.mem base) 0 ∧
      tmv C K.L.M.n base t K.P.y = runOps ops (Eb K.L.M.n C.p false s.mem base) 1 ∧
      tmv C K.L.M.n base t K.P.z = runOps ops (Eb K.L.M.n C.p false s.mem base) 2 := by
  obtain hl := lay_nums h.n3 h.n6
  simp only [Impl.Weierstrass.Point.elemBytes] at hl
  have nw := hs.nowrap
  refine WP.seq (WP.mono (pcall_ok h hq hs hf hm hn hM nm hO hlt) fun u ⟨ku, ou, lu, e0, e1, e2⟩ => ?_)
  obtain hsu := hs.of_rest ku (by decide)
  obtain cp := copyPt_conds (a := K.O) (o := Impl.Weierstrass.Point.pAt K.L.M.n) h.n3 h.n6 rfl (.inl rfl)
    (by simp only [TCombCfg.O, ptAt, Impl.Weierstrass.Point.elemBytes]; omega_using [hl])
    (by simp only [TCombCfg.O, ptAt, Impl.Weierstrass.Point.elemBytes]; omega_using [hl])
    (by simp only [TCombCfg.O, ptAt, Impl.Weierstrass.Point.elemBytes]; omega_using [hl])
  refine WP.mono (copyPt_ok hsu cp.1 cp.2.1 cp.2.2) fun t ⟨tx, ty, tz, kt, ot⟩ => ?_
  obtain U : Unch base (pw K) s.mem t.mem := by
    refine ((Outs.unch ou).trans (Outs.unch ot)).cover fun w hw => ?_
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    simp only [pw, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
    rcases hw with (rfl | rfl) | (rfl | rfl | rfl) <;> simp only [Impl.Weierstrass.Point.elemBytes, TCombCfg.P, ptAt] <;>
      first
      | exact .inl ⟨Nat.le_refl _, by omega_using [hl]⟩
      | exact .inr ⟨Nat.le_refl _, Nat.le_refl _⟩
      | exact .inl ⟨by omega_using [hl], by omega_using [hl]⟩
  refine ⟨(ku.mono (by simp)).trans (kt.mono (by simp)), U, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp only [TCombCfg.P, ptAt] at tx ty tz ⊢
    rw [tx, ty, tz]
    exact ⟨lu _ (by simp), lu _ (by simp), lu _ (by simp)⟩
  · intro x hx
    obtain g := q_pw h hq x hx
    apply ((Outs.unch ou).trans (Outs.unch ot)).wordsVal
    · intro w hw
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, TCombCfg.P, ptAt,
        Impl.Weierstrass.Point.elemBytes] at hw
      rcases hw with (rfl | rfl) | (rfl | rfl | rfl)
      · exact .inr (by dsimp only; omega_using [g, hl])
      · exact .inl (by dsimp only; omega_using [g, hl])
      all_goals exact .inr (by dsimp only; omega_using [g, hl])
    · omega_using [g, hl, nw]
  · show toM _ _ _ = _
    simp only [TCombCfg.P, ptAt] at tx ⊢
    rw [tx]; exact e0
  · show toM _ _ _ = _
    simp only [TCombCfg.P, ptAt] at ty ⊢
    rw [ty]; exact e1
  · show toM _ _ _ = _
    simp only [TCombCfg.P, ptAt] at tz ⊢
    rw [tz]; exact e2

/-! ## The additions into `P` and `O` -/

section
variable {K : TCombCfg} {C : Curve}

/-- The complete addition of the form `f` from `P` and `Q` into `O` (`Q`
affine if `aff`), from `P = A` and `Q = E`, `a` and the form's `b`. -/
theorem formP_ok (hC : Law C) {f : CombForm} (hfo : FormOk C f) (aff : Bool)
    {s : State} {base : Addr} (h : Layout K) (hq : K.qBase = Impl.Weierstrass.Point.qAt K.L.M.n)
    (hs : Scr s base 4096) (hf : Far s base 8192)
    (hm : K.F.m = C.p) (hn : K.F.k = K.L.M.n) (hM : VG.Proof.Weierstrass.Arm.Mont.ModOk K.L.M.n C.p)
    (hlt : ∀ x ∈ [K.P.x, K.P.y, K.P.z, K.Q.x, K.Q.y, K.Q.z,
      Impl.Weierstrass.Point.aAt K.L.M.n, Impl.Weierstrass.Point.b3At K.L.M.n],
      wordsVal s.mem base x K.L.M.n < C.p)
    {A E : Point C} (hA : onCurve C A = true) (hE : onCurve C E = true)
    (ha : tmv C K.L.M.n base s (Impl.Weierstrass.Point.aAt K.L.M.n) = Fin.ofNat C.p C.a)
    (hb : tmv C K.L.M.n base s (Impl.Weierstrass.Point.b3At K.L.M.n) = Fin.ofNat C.p (f.b3 C.b))
    (hz : aff = true → tmv C K.L.M.n base s K.Q.z = 1)
    (hAp : Rep C (tmv C K.L.M.n base s K.P.x) (tmv C K.L.M.n base s K.P.y) (tmv C K.L.M.n base s K.P.z) A)
    (hEp : Rep C (tmv C K.L.M.n base s K.Q.x) (tmv C K.L.M.n base s K.Q.y) (tmv C K.L.M.n base s K.Q.z) E) :
    WP isa (formCall K.F f aff K.u) s fun t =>
      Rest [.r10, .r0, .r1, .r2, .r3] s t ∧
      Outs base [(Impl.Weierstrass.Point.oAt K.L.M.n, 3 * Impl.Weierstrass.Point.elemBytes K.L.M.n),
        (Impl.Weierstrass.Point.ownAt K.L.M.n, 4096 - Impl.Weierstrass.Point.ownAt K.L.M.n)] s.mem t.mem ∧
      (∀ x ∈ [K.O.x, K.O.y, K.O.z], wordsVal t.mem base x K.L.M.n < C.p) ∧
      Rep C (tmv C K.L.M.n base t K.O.x) (tmv C K.L.M.n base t K.O.y) (tmv C K.L.M.n base t K.O.z)
        (Spec.Weierstrass.add A E) := by
  have hlt' := rIds_lt_of (k := K.L.M.n) (m := C.p) false (mem := s.mem) (base := base) (by
    simpa only [TCombCfg.P, TCombCfg.Q, ptAt, hq, Bool.false_eq_true, ↓reduceIte] using hlt)
  refine WP.mono (formCall_ok hm hn hM (ModOk.odd hM) h.n6 f aff hs hf hlt') fun t ⟨kt, ot, lt, eqv⟩ => ?_
  refine ⟨kt, ot, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    have l0 := lt 0 (by decide)
    have l1 := lt 1 (by decide)
    have l2 := lt 2 (by decide)
    rw [enc_0] at l0; rw [enc_1] at l1; rw [enc_2] at l2
    exact ⟨l0, l1, l2⟩
  · show Rep C (toM _ _ _) (toM _ _ _) (toM _ _ _) _
    rw [Eb, Eb, Eb, enc_0, enc_1, enc_2, Prod.mk.injEq, Prod.mk.injEq] at eqv
    obtain ⟨e0, e1, e2⟩ := eqv
    simp only [TCombCfg.O, ptAt]
    rw [e0, e1, e2]
    generalize hE' : Eb K.L.M.n C.p false s.mem base = Ev
    rw [ops_eq]
    obtain k6 : runOps (ofN (formN f aff) sId pId qId oId) Ev 0 =
        runOps (formN f aff) (fun y => Ev (rcbσ sId pId qId oId y)) 6 := ofN_run (formN_ok f aff) rcbIds_apart Ev 6
    obtain k7 : runOps (ofN (formN f aff) sId pId qId oId) Ev 1 =
        runOps (formN f aff) (fun y => Ev (rcbσ sId pId qId oId y)) 7 := ofN_run (formN_ok f aff) rcbIds_apart Ev 7
    obtain k8 : runOps (ofN (formN f aff) sId pId qId oId) Ev 2 =
        runOps (formN f aff) (fun y => Ev (rcbσ sId pId qId oId y)) 8 := ofN_run (formN_ok f aff) rcbIds_apart Ev 8
    rw [k6, k7, k8]
    refine formN_rep (e := fun y => Ev (rcbσ sId pId qId oId y)) hC hfo hA hE ?_ ?_ ?_ ?_ ?_
    · show Ev 9 = _
      rw [← hE', ← ha, Eb, enc_9]
    · show Ev 10 = _
      rw [← hE', ← hb, Eb, enc_10]
    · intro haff
      show Ev 8 = _
      rw [← hE', ← hz haff, eb_Q2 hq]
    · show Rep C (Ev 3) (Ev 4) (Ev 5) A
      rw [← hE', eb_P0, eb_P1, eb_P2]
      exact hAp
    · show Rep C (Ev 6) (Ev 7) (Ev 8) E
      rw [← hE', eb_Q0 hq, eb_Q1 hq, eb_Q2 hq]
      exact hEp

end

/-! ## Jacobian facts -/

section
variable {C : Curve} {X Y Z : Fe C} {A : Point C}

/-- A Jacobian triple of a point other than `O` is the homogeneous
`(X Z, Y, Z³)`. -/
theorem invJ_rep (h : InvJ C X Y Z A) (hA : A ≠ .infinity) : Rep C (X * Z) Y (Z * Z * Z) A := by
  rcases h with ⟨h0, -⟩ | h
  · exact absurd h0 hA
  · exact h

/-- ... and its `Z` is not zero. -/
theorem invJ_z_ne (h : InvJ C X Y Z A) (hA : A ≠ .infinity) : Z ≠ 0 := by
  intro hz
  obtain r := invJ_rep h hA
  cases A with
  | infinity => exact hA rfl
  | affine x y => exact r.1 (by rw [hz]; grind)

end

/-! ## The branches of a comb's step -/

section
variable {K : TCombCfg} {C : Curve} {P : Point C} {tbl : List (List (Nat × Nat))} {st hb : Nat}

theorem hPre_succ (B t s i c : Nat) : hPre B t s i (c + 1) = hPre B t s i c + hDig B t s c i := rfl

/-- The bounds the calls need, from the inputs and the bounds of `P` and `Q`. -/
theorem callBounds {s : State} {base T : Addr} {B : Nat}
    (iv : HCurveInputs K C tbl base T B hb st s)
    (lp : ∀ x ∈ [K.P.x, K.P.y, K.P.z], wordsVal s.mem base x K.L.M.n < C.p)
    (lq : ∀ x ∈ [K.Q.x, K.Q.y, K.Q.z], wordsVal s.mem base x K.L.M.n < C.p) :
    ∀ x ∈ [K.P.x, K.P.y, K.P.z, K.Q.x, K.Q.y, K.Q.z,
      Impl.Weierstrass.Point.aAt K.L.M.n, Impl.Weierstrass.Point.b3At K.L.M.n],
      wordsVal s.mem base x K.L.M.n < C.p := by
  obtain hp : 0 < C.p := Nat.pos_of_ne_zero (NeZero.ne C.p)
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at lp lq ⊢
  exact ⟨lp.1, lp.2.1, lp.2.2, lq.1, lq.2.1, lq.2.2, iv.coeffA ▸ Nat.mod_lt _ hp, iv.coeffB ▸ Nat.mod_lt _ hp⟩

theorem coeffA_val (h : HConfig K C P tbl st hb) {s : State} {base T : Addr} {B : Nat}
    (iv : HCurveInputs K C tbl base T B hb st s) :
    tmv C K.L.M.n base s (Impl.Weierstrass.Point.aAt K.L.M.n) = Fin.ofNat C.p C.a := by
  show toM _ _ _ = _
  rw [iv.coeffA, toM_mont h.unit]

theorem coeffB_val (h : HConfig K C P tbl st hb) {s : State} {base T : Addr} {B : Nat}
    (iv : HCurveInputs K C tbl base T B hb st s) :
    tmv C K.L.M.n base s (Impl.Weierstrass.Point.b3At K.L.M.n) =
      Fin.ofNat C.p ((CombForm.ofA C.p C.a).b3 C.b) := by
  show toM _ _ _ = _
  rw [iv.coeffB, toM_mont h.unit]

/-- The entry, affine. -/
theorem entry_affine (hC : Law C) {s : State} {base : Addr} {E : Point C}
    (pq : Rep C (tmv C K.L.M.n base s K.Q.x) (tmv C K.L.M.n base s K.Q.y) (tmv C K.L.M.n base s K.Q.z) E)
    (zq : tmv C K.L.M.n base s K.Q.z = 1) :
    E = .affine (tmv C K.L.M.n base s K.Q.x) (tmv C K.L.M.n base s K.Q.y) := by
  rw [zq] at pq; exact Rep.eq_affine hC pq

/-- Comb `0`: `P = Q`, the entry, as a Jacobian triple. -/
theorem loadBranch_ok (h : HConfig K C P tbl st hb) {s : State} {base : Addr} {E : Point C}
    (hs : Scr s base 4096)
    (lq : ∀ x ∈ [K.Q.x, K.Q.y, K.Q.z], wordsVal s.mem base x K.L.M.n < C.p)
    (pq : Rep C (tmv C K.L.M.n base s K.Q.x) (tmv C K.L.M.n base s K.Q.y) (tmv C K.L.M.n base s K.Q.z) E)
    (zq : tmv C K.L.M.n base s K.Q.z = 1) :
    WP isa (.block (copyPt K.L.M.n K.P K.Q)) s fun t =>
      Rest [.r4] s t ∧ Unch base (pw K) s.mem t.mem ∧
      (∀ x ∈ [K.P.x, K.P.y, K.P.z], wordsVal t.mem base x K.L.M.n < C.p) ∧
      InvJ C (tmv C K.L.M.n base t K.P.x) (tmv C K.L.M.n base t K.P.y) (tmv C K.L.M.n base t K.P.z) E := by
  obtain hl := lay_nums h.layout.n3 h.layout.n6
  simp only [Impl.Weierstrass.Point.elemBytes] at hl
  obtain gq := q_pw h.layout h.qBase
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at gq
  obtain ⟨⟨qx1, qx2⟩, ⟨qy1, qy2⟩, ⟨qz1, qz2⟩⟩ := gq
  refine WP.mono (copyPt_ok hs (o := K.P) (a := K.Q) (n := K.L.M.n)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, TCombCfg.P, ptAt,
          Impl.Weierstrass.Point.elemBytes]
        omega_using [hl, qx2, qy2, qz2])
    (by simp only [TCombCfg.P, ptAt, Impl.Weierstrass.Point.elemBytes]; omega_using [])
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, TCombCfg.P, ptAt,
          Impl.Weierstrass.Point.elemBytes]
        omega_using [hl, qx1, qy1, qz1]))
    fun t ⟨tx, ty, tz, kt, ot⟩ => ⟨kt, ?_, ?_, ?_⟩
  · refine (Outs.unch ot).cover fun w hw => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, TCombCfg.P, ptAt, Impl.Weierstrass.Point.elemBytes] at hw
    refine ⟨(Impl.Weierstrass.Point.oAt K.L.M.n, 72 * K.L.M.n), by simp [pw], ?_⟩
    rcases hw with rfl | rfl | rfl <;> dsimp only <;> omega_using [hl]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at lq ⊢
    rw [tx, ty, tz]; exact lq
  · refine InvJ.of_rep01 (Z := tmv C K.L.M.n base t K.P.z) ?_ (.inl (by show toM _ _ _ = _; rw [tz]; exact zq))
    show Rep C (toM _ _ _) (toM _ _ _) (toM _ _ _) _
    rw [tx, ty, tz]; exact pq

/-- Combs `1 … J - 2`: `P = P + Q` by the incomplete Jacobian addition, for
`P` neither `O` nor the entry. -/
theorem maddBranch_ok (h : HConfig K C P tbl st hb) (hC : Law C) (ha3 : AM3 C) {s : State} {base T : Addr}
    {B : Nat} (iv : HCurveInputs K C tbl base T B hb st s) {A E : Point C}
    (hA : onCurve C A = true) (hE : onCurve C E = true)
    (lp : ∀ x ∈ [K.P.x, K.P.y, K.P.z], wordsVal s.mem base x K.L.M.n < C.p)
    (jp : InvJ C (tmv C K.L.M.n base s K.P.x) (tmv C K.L.M.n base s K.P.y) (tmv C K.L.M.n base s K.P.z) A)
    (lq : ∀ x ∈ [K.Q.x, K.Q.y, K.Q.z], wordsVal s.mem base x K.L.M.n < C.p)
    (pq : Rep C (tmv C K.L.M.n base s K.Q.x) (tmv C K.L.M.n base s K.Q.y) (tmv C K.L.M.n base s K.Q.z) E)
    (zq : tmv C K.L.M.n base s K.Q.z = 1) (hA0 : A ≠ .infinity) (hne : A ≠ E) :
    WP isa (.seq (opsCall K.F "jmadd" jmaddOps K.u) (.block (copyPt K.L.M.n K.P K.O))) s fun t =>
      Rest [.r4, .r10, .r0, .r1, .r2, .r3] s t ∧ Unch base (pw K) s.mem t.mem ∧
      (∀ x ∈ [K.P.x, K.P.y, K.P.z], wordsVal t.mem base x K.L.M.n < C.p) ∧
      InvJ C (tmv C K.L.M.n base t K.P.x) (tmv C K.L.M.n base t K.P.y) (tmv C K.L.M.n base t K.P.z)
        (Spec.Weierstrass.add A E) := by
  refine WP.mono (callToP_ok h.layout h.qBase iv.scr iv.far h.fieldM h.fieldK h.modulus "jmadd" jmaddOps_opsOk
    (callBounds iv lp lq)) fun t ⟨kt, ut, lt, _, e0, e1, e2⟩ => ⟨kt, ut, lt, ?_⟩
  obtain r := jmaddOps_run (Eb K.L.M.n C.p false s.mem base)
  rw [Prod.mk.injEq, Prod.mk.injEq] at r
  obtain ⟨r0, r1, r2⟩ := r
  rw [e0, e1, e2, r0, r1, r2, eb_P0, eb_P1, eb_P2, eb_Q0 h.qBase, eb_Q1 h.qBase]
  obtain eE := entry_affine hC pq zq
  subst eE
  exact InvJ.madd hC ha3 hA hE jp (invJ_z_ne jp hA0) hne

/-- The top comb: `P` to homogeneous coordinates, then `O = P + Q` by the
complete mixed addition, for `P` not `O`. -/
theorem topBranch_ok (h : HConfig K C P tbl st hb) (hC : Law C) {s : State} {base T : Addr}
    {B : Nat} (iv : HCurveInputs K C tbl base T B hb st s) {A E : Point C}
    (hA : onCurve C A = true) (hE : onCurve C E = true)
    (lp : ∀ x ∈ [K.P.x, K.P.y, K.P.z], wordsVal s.mem base x K.L.M.n < C.p)
    (jp : InvJ C (tmv C K.L.M.n base s K.P.x) (tmv C K.L.M.n base s K.P.y) (tmv C K.L.M.n base s K.P.z) A)
    (lq : ∀ x ∈ [K.Q.x, K.Q.y, K.Q.z], wordsVal s.mem base x K.L.M.n < C.p)
    (pq : Rep C (tmv C K.L.M.n base s K.Q.x) (tmv C K.L.M.n base s K.Q.y) (tmv C K.L.M.n base s K.Q.z) E)
    (zq : tmv C K.L.M.n base s K.Q.z = 1) (hA0 : A ≠ .infinity) :
    WP isa (.seq (.seq (opsCall K.F "jtoh" jtohOps K.u) (.block (copyPt K.L.M.n K.P K.O)))
      (formCall K.F (CombForm.ofA C.p C.a) true K.u)) s fun t =>
      Rest [.r4, .r10, .r0, .r1, .r2, .r3] s t ∧ Unch base (pw K) s.mem t.mem ∧
      (∀ x ∈ [K.O.x, K.O.y, K.O.z], wordsVal t.mem base x K.L.M.n < C.p) ∧
      Rep C (tmv C K.L.M.n base t K.O.x) (tmv C K.L.M.n base t K.O.y) (tmv C K.L.M.n base t K.O.z)
        (Spec.Weierstrass.add A E) := by
  obtain hl := lay_nums h.layout.n3 h.layout.n6
  simp only [Impl.Weierstrass.Point.elemBytes] at hl
  have nw := iv.scr.nowrap
  refine WP.seq (WP.mono (callToP_ok h.layout h.qBase iv.scr iv.far h.fieldM h.fieldK h.modulus "jtoh"
    jtohOps_opsOk (callBounds iv lp lq)) fun u ⟨ku, uu, lu, qu, e0, e1, e2⟩ => ?_)
  obtain r := jtohOps_run (Eb K.L.M.n C.p false s.mem base)
  rw [Prod.mk.injEq, Prod.mk.injEq] at r
  obtain ⟨r0, r1, r2⟩ := r
  rw [r0, eb_P0, eb_P2] at e0
  rw [r1, eb_P1, eb_Q2 h.qBase] at e1
  rw [r2, eb_P2] at e2
  obtain hAp : Rep C (tmv C K.L.M.n base u K.P.x) (tmv C K.L.M.n base u K.P.y) (tmv C K.L.M.n base u K.P.z) A := by
    rw [e0, e1, e2]
    rw [show toM C.p (2 ^ (64 * K.L.M.n)) (wordsVal s.mem base K.Q.z K.L.M.n) = 1 from zq,
      Lean.Grind.Semiring.mul_one]
    exact invJ_rep jp hA0
  obtain qx := qu K.Q.x (by simp)
  obtain qy := qu K.Q.y (by simp)
  obtain qz := qu K.Q.z (by simp)
  obtain par := params_pw h.layout
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at par
  obtain ua := pw_keep h.layout uu (.inr par.1)
  obtain ub := pw_keep h.layout uu (.inr par.2)
  obtain hsu := iv.scr.of_rest ku (by decide)
  obtain hfu := iv.far.of_rest ku
  obtain hltu : ∀ x ∈ [K.P.x, K.P.y, K.P.z, K.Q.x, K.Q.y, K.Q.z,
      Impl.Weierstrass.Point.aAt K.L.M.n, Impl.Weierstrass.Point.b3At K.L.M.n],
      wordsVal u.mem base x K.L.M.n < C.p := by
    obtain hp : 0 < C.p := Nat.pos_of_ne_zero (NeZero.ne C.p)
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at lu lq ⊢
    rw [qx, qy, qz, ua, ub, iv.coeffA, iv.coeffB]
    exact ⟨lu.1, lu.2.1, lu.2.2, lq.1, lq.2.1, lq.2.2, Nat.mod_lt _ hp, Nat.mod_lt _ hp⟩
  obtain hau : tmv C K.L.M.n base u (Impl.Weierstrass.Point.aAt K.L.M.n) = Fin.ofNat C.p C.a := by
    show toM _ _ _ = _; rw [ua]; exact coeffA_val h iv
  obtain hbu : tmv C K.L.M.n base u (Impl.Weierstrass.Point.b3At K.L.M.n) =
      Fin.ofNat C.p ((CombForm.ofA C.p C.a).b3 C.b) := by
    show toM _ _ _ = _; rw [ub]; exact coeffB_val h iv
  obtain hEu : Rep C (tmv C K.L.M.n base u K.Q.x) (tmv C K.L.M.n base u K.Q.y) (tmv C K.L.M.n base u K.Q.z) E := by
    show Rep C (toM _ _ _) (toM _ _ _) (toM _ _ _) _
    rw [qx, qy, qz]; exact pq
  refine WP.mono (formP_ok hC (formOk_ofA C) true h.layout h.qBase hsu hfu h.fieldM h.fieldK h.modulus hltu
    hA hE hau hbu (fun _ => by show toM _ _ _ = _; rw [qz]; exact zq) hAp hEu) fun t ⟨kt, ot, lt, rt⟩ => ?_
  refine ⟨(ku.mono (by simp)).trans (kt.mono (by simp)), ?_, lt, rt⟩
  refine (uu.trans (Outs.unch ot)).cover fun w hw => ?_
  simp only [pw, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
  simp only [pw, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
  rcases hw with (rfl | rfl) | (rfl | rfl)
  · exact .inl ⟨Nat.le_refl _, Nat.le_refl _⟩
  · exact .inr ⟨Nat.le_refl _, Nat.le_refl _⟩
  · exact .inl ⟨Nat.le_refl _, by simp only [Impl.Weierstrass.Point.elemBytes]; omega_using []⟩
  · exact .inr ⟨Nat.le_refl _, Nat.le_refl _⟩

end

/-! ## A round's combs -/

/-- What the incomplete additions need of the curve: `a = -3` (for the
Jacobian addition), `G` of prime order `n`, and the combs below the top
below `n`. -/
structure HSafe (C : Curve) (J w st : Nat) : Prop where
  am3 : AM3 C
  nG : mul C.n (G C) = .infinity
  n0 : 0 < C.n
  cop : ∀ m, 0 < m → m < C.n → Nat.gcd m C.n = 1
  bound : 2 ^ ((J - 1) * w * st) ≤ C.n

/-- `[n]G = O` from `[n]P = O` and `2 P = G`. -/
theorem nG_of {C : Curve} (hC : Law C) {P : Point C} (hP : onCurve C P = true) (h2 : Spec.Weierstrass.add P P = G C)
    (hn : mul C.n P = .infinity) : mul C.n (G C) = .infinity := by
  have hG : onCurve C (G C) = true := by rw [← h2]; exact hC.onCurve_add hP hP
  obtain ⟨A, _, f, hf⟩ := hC.group
  have hO : f .infinity = 0 := by
    have := hf.mul hP 0
    rw [show mul 0 P = .infinity by rw [Spec.Weierstrass.mul]; simp, Int.natCast_zero,
      Lean.Grind.IntModule.zero_zsmul] at this
    exact this
  refine hf.inj (hC.onCurve_mul hG _) rfl ?_
  rw [hf.mul hG, ← h2, hf.add hP hP, Lean.Grind.IntModule.zsmul_add, ← hf.mul hP, hn, hO]
  grind

/-- `HSafe` for a curve of prime order, from `HambOk`'s `P`. -/
theorem HSafe.of_prime {C : Curve} (hC : Law C) {P : Point C} (hP : onCurve C P = true)
    (h2 : Spec.Weierstrass.add P P = G C) (hn : mul C.n P = .infinity) (ha : AM3 C) (hp : IsPrime C.n)
    {J w st : Nat} (hb : 2 ^ ((J - 1) * w * st) ≤ C.n) : HSafe C J w st :=
  ⟨ha, nG_of hC hP h2 hn, Nat.lt_of_lt_of_le (by decide) hp.1, fun m h0 h1 => by
    rcases hp.2 _ (Nat.gcd_dvd_right m C.n) with h | h
    · exact h
    · have : C.n ∣ m := h ▸ Nat.gcd_dvd_left m C.n
      exact absurd (Nat.le_of_dvd h0 this) (Nat.not_le.mpr h1), hb⟩

section
variable {K : TCombCfg} {C : Curve} {P : Point C} {tbl : List (List (Nat × Nat))} {st hb : Nat}

/-- What a round keeps at every comb: the inputs, `r11 = j`, the registers
and memory but `powClob` and `writes` since `s₀`, and `R` as at `sR`. -/
structure ABase (K : TCombCfg) (C : Curve) (tbl : List (List (Nat × Nat))) (base T : Addr) (B hb st : Nat)
    (s₀ sR : State) (j : Nat) (s : State) : Prop where
  inp : HCurveInputs K C tbl base T B hb st s
  r11 : s.gpr .r11 = BitVec.ofNat 32 j
  keep : Rest powClob s₀ s
  unch : Unch base (writes K) s₀.mem s.mem
  rk : ∀ x ∈ [K.L.R.x, K.L.R.y, K.L.R.z], wordsVal s.mem base x K.L.M.n = wordsVal sR.mem base x K.L.M.n

theorem ABase.next (h : HConfig K C P tbl st hb) {base T : Addr} {B : Nat} {s₀ sR s t : State} {j j' : Nat}
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 4096⟩)
    (I : ABase K C tbl base T B hb st s₀ sR j s) (k : Rest powClob s t)
    (U : Unch base (loopWrites K) s.mem t.mem)
    (rk : ∀ x ∈ [K.L.R.x, K.L.R.y, K.L.R.z], wordsVal t.mem base x K.L.M.n = wordsVal s.mem base x K.L.M.n)
    (g : t.gpr .r11 = BitVec.ofNat 32 j') (sy : t.syms = s.syms) : ABase K C tbl base T B hb st s₀ sR j' t :=
  ⟨h.keep I.inp hd k (by decide) U sy, g, I.keep.trans k,
    (I.unch.trans (U.cover h.layout.loop_cover)).cover fun w hw => ⟨w, by
      simpa only [List.mem_append, or_self] using hw, Nat.le_refl _, Nat.le_refl _⟩,
    fun x hx => (rk x hx).trans (I.rk x hx)⟩

/-- `R` lies apart from `pw`. -/
theorem r_pw (h : Layout K) {base : Addr} {m m' : Mem} (U : Unch base (pw K) m m') :
    ∀ x ∈ [K.L.R.x, K.L.R.y, K.L.R.z], wordsVal m' base x K.L.M.n = wordsVal m base x K.L.M.n := by
  intro x hx
  exact pw_keep h U (.inl (h.low x (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl <;> simp)))

/-- The invariant of round `i` before comb `c`: `ABase`, and for `1 ≤ c < J`
`P` the Jacobian `[hPre c]P`, and after the top comb (`c = J`) `O` the
homogeneous `[hPre J]P`. -/
def AInv (K : TCombCfg) (C : Curve) (P : Point C) (tbl : List (List (Nat × Nat))) (base T : Addr)
    (B hb st : Nat) (s₀ sR : State) (i c : Nat) (s : State) : Prop :=
  ABase K C tbl base T B hb st s₀ sR (TCombCfg.hctr c i) s ∧
  (1 ≤ c → c < K.J → (∀ x ∈ [K.P.x, K.P.y, K.P.z], wordsVal s.mem base x K.L.M.n < C.p) ∧
    InvJ C (tmv C K.L.M.n base s K.P.x) (tmv C K.L.M.n base s K.P.y) (tmv C K.L.M.n base s K.P.z)
      (zmul (hPre B K.w st i c) P)) ∧
  (c = K.J → (∀ x ∈ [K.O.x, K.O.y, K.O.z], wordsVal s.mem base x K.L.M.n < C.p) ∧
    Rep C (tmv C K.L.M.n base s K.O.x) (tmv C K.L.M.n base s K.O.y) (tmv C K.L.M.n base s K.O.z)
      (zmul (hPre B K.w st i K.J) P))

/-- The accumulator before comb `c ≥ 1`, `2^(c w st) ≤ n`, is not `O`. -/
theorem acc_ne_inf (hC : Law C) (hP : onCurve C P = true) (h2 : Spec.Weierstrass.add P P = G C)
    {J w st : Nat} (hS : HSafe C J w st) (hw : 1 ≤ w) (hst : 1 ≤ st) {c : Nat} (hc1 : 1 ≤ c)
    (hb : 2 ^ (c * w * st) ≤ C.n) (B i : Nat) : zmul (hPre B w st i c) P ≠ .infinity := fun h0 =>
  hamb_safe_acc hst hw hc1 hb B i (by
    have h00 : zmul 0 P = .infinity := by simp [zmul, Spec.Weierstrass.mul]
    have := hC.zmul_dvd_half hP h2 hS.nG hS.n0 hS.cop (h0.trans h00.symm)
    rwa [Int.sub_zero] at this)

theorem bound_le {J w st c : Nat} (hc : c + 1 ≤ J - 1) {n : Nat} (hb : 2 ^ ((J - 1) * w * st) ≤ n) :
    2 ^ ((c + 1) * w * st) ≤ n :=
  Nat.le_trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc))) hb

end

section
variable {K : TCombCfg} {C : Curve} {P : Point C} {tbl : List (List (Nat × Nat))} {st hb : Nat}

/-- What the branches of comb `c`'s step leave, for `AInv` at `c + 1`. -/
def APost (K : TCombCfg) (C : Curve) (P : Point C) (base : Addr) (B st i c : Nat) (s : State) : Prop :=
  (1 ≤ c + 1 → c + 1 < K.J → (∀ x ∈ [K.P.x, K.P.y, K.P.z], wordsVal s.mem base x K.L.M.n < C.p) ∧
    InvJ C (tmv C K.L.M.n base s K.P.x) (tmv C K.L.M.n base s K.P.y) (tmv C K.L.M.n base s K.P.z)
      (zmul (hPre B K.w st i (c + 1)) P)) ∧
  (c + 1 = K.J → (∀ x ∈ [K.O.x, K.O.y, K.O.z], wordsVal s.mem base x K.L.M.n < C.p) ∧
    Rep C (tmv C K.L.M.n base s K.O.x) (tmv C K.L.M.n base s K.O.y) (tmv C K.L.M.n base s K.O.z)
      (zmul (hPre B K.w st i K.J) P))

/-- The branches of comb `c`'s step, from the entry in `Q` and `Z` for the
top comb. -/
theorem branches_ok (h : HConfig K C P tbl st hb) (hC : Law C) (hS : HSafe C K.J K.w st)
    {w : State} {base T : Addr} {B i c : Nat} (hc : c < K.J)
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 4096⟩)
    (iw : HCurveInputs K C tbl base T B hb st w)
    (gw : w.gpr .r11 = BitVec.ofNat 32 (TCombCfg.hctr c i))
    (zw : w.z = decide (c = K.J - 1))
    (lq : ∀ x ∈ [K.Q.x, K.Q.y, K.Q.z], wordsVal w.mem base x K.L.M.n < C.p)
    (pq : Rep C (tmv C K.L.M.n base w K.Q.x) (tmv C K.L.M.n base w K.Q.y) (tmv C K.L.M.n base w K.Q.z)
      (zmul (hDig B K.w st c i) P))
    (zq : tmv C K.L.M.n base w K.Q.z = 1)
    (Ip : 1 ≤ c → c < K.J → (∀ x ∈ [K.P.x, K.P.y, K.P.z], wordsVal w.mem base x K.L.M.n < C.p) ∧
      InvJ C (tmv C K.L.M.n base w K.P.x) (tmv C K.L.M.n base w K.P.y) (tmv C K.L.M.n base w K.P.z)
        (zmul (hPre B K.w st i c) P)) :
    WP isa (.ite .eq
      (.seq (.seq (opsCall K.F "jtoh" jtohOps K.u) (.block (copyPt K.L.M.n K.P K.O)))
        (formCall K.F (CombForm.ofA C.p C.a) true K.u))
      (.seq (.block (hcIs 0)) (.ite .eq (.block (copyPt K.L.M.n K.P K.Q))
        (.seq (opsCall K.F "jmadd" jmaddOps K.u) (.block (copyPt K.L.M.n K.P K.O)))))) w fun a =>
      Rest [.r4, .r10, .r0, .r1, .r2, .r3] w a ∧ Unch base (pw K) w.mem a.mem ∧ APost K C P base B st i c a := by
  have hJ8 := h.J8
  have hJ2 := h.J2
  obtain hc8 : c < 256 := by omega_using [hc, hJ8]
  obtain hP := h.hamb.onP
  obtain hw1 : 1 ≤ K.w := by have := h.w2; omega_using [this]
  obtain hst1 := h.st1
  obtain hE := hC.onCurve_zmul hP (hDig B K.w st c i)
  obtain hA := hC.onCurve_zmul hP (hPre B K.w st i c)
  obtain sum : Spec.Weierstrass.add (zmul (hPre B K.w st i c) P) (zmul (hDig B K.w st c i) P) =
      zmul (hPre B K.w st i (c + 1)) P := by rw [hC.add_zmul hP, hPre_succ]
  by_cases ht : c = K.J - 1
  · apply WP.ite true (by change some w.z = some true; rw [zw, decide_eq_true ht])
    · intro _
      have hc1 : 1 ≤ c := by omega_using [ht, hJ2]
      obtain ⟨lp, jp⟩ := Ip hc1 hc
      obtain hA0 := acc_ne_inf hC hP h.hamb.dbl hS hw1 hst1 hc1 (by rw [ht]; exact hS.bound) B i
      refine WP.mono (topBranch_ok h hC iw hA hE lp jp lq pq zq hA0) fun a ⟨ka, ua, la, ra⟩ =>
        ⟨ka, ua, fun _ h2 => absurd h2 (by omega_using [ht, hJ2]), fun hJ => ⟨la, ?_⟩⟩
      rw [sum, hJ] at ra; exact ra
    · intro e; cases e
  · apply WP.ite false (by change some w.z = some false; rw [zw, decide_eq_false ht])
    · intro e; cases e
    · intro _
      refine WP.seq (WP.mono_syms (hcIs_ok hc8 (by decide) (by decide) gw) fun w₂ ⟨z₂, k₂⟩ sy₂ => ?_)
      obtain m₂ : w₂.mem = w.mem := k₂.mem
      obtain hs₂ := iw.scr.of_rest k₂.keep (by decide)
      obtain lq₂ : ∀ x ∈ [K.Q.x, K.Q.y, K.Q.z], wordsVal w₂.mem base x K.L.M.n < C.p := by rw [m₂]; exact lq
      obtain pq₂ : Rep C (tmv C K.L.M.n base w₂ K.Q.x) (tmv C K.L.M.n base w₂ K.Q.y)
          (tmv C K.L.M.n base w₂ K.Q.z) (zmul (hDig B K.w st c i) P) := by
        show Rep C (toM _ _ _) (toM _ _ _) (toM _ _ _) _; rw [m₂]; exact pq
      obtain zq₂ : tmv C K.L.M.n base w₂ K.Q.z = 1 := by show toM _ _ _ = 1; rw [m₂]; exact zq
      obtain back : ∀ a : State, Rest [.r4, .r10, .r0, .r1, .r2, .r3] w₂ a → Unch base (pw K) w₂.mem a.mem →
          Rest [.r4, .r10, .r0, .r1, .r2, .r3] w a ∧ Unch base (pw K) w.mem a.mem := fun a ka ua =>
        ⟨(k₂.keep.mono (by simp)).trans ka, by rw [← m₂]; exact ua⟩
      by_cases h0 : c = 0
      · subst h0
        apply WP.ite true (by change some w₂.z = some true; rw [z₂]; rfl)
        · intro _
          refine WP.mono (loadBranch_ok h hs₂ lq₂ pq₂ zq₂) fun a ⟨ka, ua, la, ja⟩ =>
            ⟨(back a (ka.mono (by simp)) ua).1, (back a (ka.mono (by simp)) ua).2, fun _ _ => ⟨la, ?_⟩,
              fun hJ => absurd hJ (by omega_using [hJ2])⟩
          rw [show hPre B K.w st i (0 + 1) = hDig B K.w st 0 i by simp [hPre, isum]]
          exact ja
        · intro e; cases e
      · apply WP.ite false (by change some w₂.z = some false; rw [z₂, decide_eq_false h0])
        · intro e; cases e
        · intro _
          have hc1 : 1 ≤ c := by omega_using [h0]
          obtain ⟨lp, jp⟩ := Ip hc1 hc
          obtain lp₂ : ∀ x ∈ [K.P.x, K.P.y, K.P.z], wordsVal w₂.mem base x K.L.M.n < C.p := by rw [m₂]; exact lp
          obtain jp₂ : InvJ C (tmv C K.L.M.n base w₂ K.P.x) (tmv C K.L.M.n base w₂ K.P.y)
              (tmv C K.L.M.n base w₂ K.P.z) (zmul (hPre B K.w st i c) P) := by
            show InvJ C (toM _ _ _) (toM _ _ _) (toM _ _ _) _; rw [m₂]; exact jp
          obtain iw₂ := iw.keep h.layout h.loopApart h.bitsEnd hd k₂.keep (by decide)
            (by rw [m₂]; exact Unch.refl _ _ _) sy₂
          obtain ⟨hne, -, hA0⟩ := hamb_ne (c := c) hC hP h.hamb.dbl hS.nG hS.n0 hS.cop hst1 hw1
            (bound_le (J := K.J) (c := c) (by omega_using [ht, hc]) hS.bound) B i
          refine WP.mono (maddBranch_ok h hC hS.am3 iw₂ hA hE lp₂ jp₂ lq₂ pq₂ zq₂ (hA0 hc1) hne)
            fun a ⟨ka, ua, la, ja⟩ =>
              ⟨(back a ka ua).1, (back a ka ua).2, fun _ _ => ⟨la, by rw [← sum]; exact ja⟩,
                fun hJ => absurd hJ (by omega_using [ht, hc])⟩

end

section
variable {K : TCombCfg} {C : Curve} {P : Point C} {tbl : List (List (Nat × Nat))} {st hb : Nat}

/-- Comb `c` of round `i`: its entry, then the branch, then the counter. -/
theorem stepA_ok (h : HConfig K C P tbl st hb) (hC : Law C) (hS : HSafe C K.J K.w st)
    {s₀ sR s : State} {base T : Addr} {B i c : Nat}
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 4096⟩)
    (hi : i < st) (hc : c < K.J) (I : AInv K C P tbl base T B hb st s₀ sR i c s) :
    WP isa (K.stepA hb st (CombForm.ofA C.p C.a)) s fun t =>
      AInv K C P tbl base T B hb st s₀ sR i (c + 1) t ∧ t.z = decide (c + 1 = K.J) := by
  apply WP.of_syms
  unfold TCombCfg.stepA
  obtain ⟨Ib, Ip, -⟩ := I
  have hJ8 := h.J8
  have hs10 := h.st10
  obtain hc8 : c < 256 := by omega_using [hc, hJ8]
  obtain hi10 : i < 1024 := by omega_using [hi, hs10]
  refine WP.seq (WP.mono_syms (hentry_ok K h hC Ib.inp hi hc Ib.r11 hd)
    fun v ⟨kv, ov, rv, lv, pv, zv, pk⟩ syv => ?_)
  obtain gv : v.gpr .r11 = BitVec.ofNat 32 (TCombCfg.hctr c i) := by rw [kv.gpr .r11 (by decide), Ib.r11]
  obtain iv := h.keep Ib.inp hd kv (by decide) ov syv
  refine WP.seq (WP.mono_syms (hcIs_ok hc8 (by omega_using [hJ8]) h.encLast gv) fun w ⟨zw, kw⟩ syw => ?_)
  obtain mw : w.mem = v.mem := kw.mem
  obtain iw := h.keep iv hd kw.keep (by decide) (by rw [mw]; exact Unch.refl _ _ _) syw
  obtain gw : w.gpr .r11 = BitVec.ofNat 32 (TCombCfg.hctr c i) := by rw [kw.keep.gpr .r11 (by decide), gv]
  obtain body := branches_ok (w := w) (B := B) (i := i) h hC hS hc hd iw gw zw
    (fun x hx => by rw [mw]; exact lv x hx)
    (by show Rep C (toM _ _ _) (toM _ _ _) (toM _ _ _) _; rw [mw]; exact pv)
    (by show toM _ _ _ = 1; rw [mw]; exact zv)
    (fun h1 h2 => by
      obtain ⟨lp, jp⟩ := Ip h1 h2
      refine ⟨fun x hx => by rw [mw, pk x hx]; exact lp x hx, ?_⟩
      show InvJ C (toM _ _ _) (toM _ _ _) (toM _ _ _) _
      rw [mw, pk _ (by simp), pk _ (by simp), pk _ (by simp)]; exact jp)
  refine WP.seq (WP.mono_syms body fun a ⟨ka, ua, pa⟩ sya => ?_)
  obtain ga : a.gpr .r11 = BitVec.ofNat 32 (TCombCfg.hctr c i) := by rw [ka.gpr .r11 (by decide), gw]
  refine WP.mono_syms (incr_ok hc hJ8 hi10 h.encJ ga) fun t ⟨gt, zt, kt⟩ syt _ => ⟨⟨?_, ?_, ?_⟩, zt⟩
  · refine Ib.next h hd ?_ ?_ ?_ gt (by rw [syt, sya, syw, syv])
    · exact (kv.mono (by simp [VG.Proof.Weierstrass.Arm.Mont.callClob, powClob, VG.Proof.Mont.Arm.clob])).trans
        ((kw.keep.mono (by simp [powClob, VG.Proof.Mont.Arm.clob])).trans
        ((ka.mono (by simp [powClob, VG.Proof.Mont.Arm.clob])).trans
        (kt.keep.mono (by simp [powClob, VG.Proof.Mont.Arm.clob]))))
    · rw [kt.mem]
      obtain ua' : Unch base (loopWrites K) v.mem a.mem := by rw [← mw]; exact ua.mono (pw_sub K)
      refine (ov.trans ua').cover fun w hw => ⟨w, by
        simpa only [List.mem_append, or_self] using hw, Nat.le_refl _, Nat.le_refl _⟩
    · intro x hx
      rw [kt.mem, r_pw h.layout ua x hx, mw]
      exact rv x hx
  · intro h1 h2
    obtain ⟨la, ja⟩ := pa.1 h1 h2
    refine ⟨fun x hx => by rw [kt.mem]; exact la x hx, ?_⟩
    show InvJ C (toM _ _ _) (toM _ _ _) (toM _ _ _) _
    rw [kt.mem]; exact ja
  · intro hJ
    obtain ⟨la, ra⟩ := pa.2 hJ
    refine ⟨fun x hx => by rw [kt.mem]; exact la x hx, ?_⟩
    show Rep C (toM _ _ _) (toM _ _ _) (toM _ _ _) _
    rw [kt.mem]; exact ra

end

section
variable {K : TCombCfg} {C : Curve} {P : Point C} {tbl : List (List (Nat × Nat))} {st hb : Nat}

/-- A round's combs from the first up: `O = [hPre J]P = [hRound i]P`. -/
theorem roundLoopA_ok (h : HConfig K C P tbl st hb) (hC : Law C) (hS : HSafe C K.J K.w st)
    {s₀ sR s : State} {base T : Addr} {B i : Nat}
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 4096⟩)
    (hi : i < st) (I : AInv K C P tbl base T B hb st s₀ sR i 0 s) :
    WP isa (.loop (K.stepA hb st (CombForm.ofA C.p C.a)) .ne) s fun t =>
      AInv K C P tbl base T B hb st s₀ sR i K.J t := by
  have hJ2 := h.J2
  refine countLoop_ok (Inv := fun j t => AInv K C P tbl base T B hb st s₀ sR i (K.J - j) t)
    (n := K.J) (fun j t h1 h2 L => ?_) (fun t L => by rw [Nat.sub_zero] at L; exact L) (by omega_using [hJ2])
    (by rw [Nat.sub_self]; exact I)
  refine WP.mono (stepA_ok h hC hS (c := K.J - j) hd hi (by omega_using [h1, h2]) L) fun t' ⟨I', z'⟩ => ⟨?_, ?_⟩
  · rw [show K.J - (j - 1) = K.J - j + 1 by omega_using [h1, h2]]; exact I'
  · rw [z']; exact decide_eq_decide.mpr ⟨fun e => by omega_using [e, h1, h2], fun e => by omega_using [e, h1, h2]⟩

/-- `r11 -= 2²²`, then `Z` for round `st - 1`: the start of round `i`. -/
theorem startA_ok {s : State} {i st : Nat} (hi : i < st) (hst : st ≤ 1023)
    (enc : encodable (BitVec.ofNat 32 (4194304 * (st - 1))) = true)
    (g : s.gpr .r11 = BitVec.ofNat 32 (TCombCfg.hctr 0 (i + 1))) :
    WP isa (.block (.dp .sub .r11 .r11 (.imm (BitVec.ofNat 32 4194304)) :: hIs 0 (st - 1))) s fun t =>
      t.gpr .r11 = BitVec.ofNat 32 (TCombCfg.hctr 0 i) ∧ t.z = decide (i = st - 1) ∧ RegOnly [.r4, .r11] s t := by
  refine wp_dp (op2_imm (by decide)) fun s₁ u₁ => ?_
  obtain g₁ : s₁.gpr .r11 = BitVec.ofNat 32 (TCombCfg.hctr 0 i) := by
    rw [u₁.gpr, dpVal, g, show TCombCfg.hctr 0 (i + 1) = TCombCfg.hctr 0 i + 4194304 by
      unfold TCombCfg.hctr; omega_using [], BitVec.ofNat_add, BitVec.add_sub_cancel]
  refine WP.mono (hIs_ok (c := 0) (i := st - 1) enc (by decide) (by unfold TCombCfg.hctr; omega_using [hi, hst])
    (by unfold TCombCfg.hctr; omega_using [hst]) g₁) fun t ⟨zt, kt⟩ => ⟨?_, ?_, ?_⟩
  · rw [kt.keep.gpr .r11 (by decide), g₁]
  · rw [zt]; exact decide_eq_decide.mpr ⟨fun e => by unfold TCombCfg.hctr at e; omega_using [e, hi, hst],
      fun e => by rw [e]⟩
  · exact ⟨(u₁.rest (by simp)).trans (kt.keep.mono (by simp)), by rw [kt.mem, u₁.mem]⟩

/-- `r11 -= J`, then `Z` for round `0`: the end of round `i`. -/
theorem endA_ok {s : State} {i J : Nat} (hi : i < 1024)
    (enc : encodable (BitVec.ofNat 32 J) = true)
    (g : s.gpr .r11 = BitVec.ofNat 32 (TCombCfg.hctr J i)) :
    WP isa (.block [.dp .sub .r11 .r11 (.imm (BitVec.ofNat 32 J)), testCounter]) s fun t =>
      t.gpr .r11 = BitVec.ofNat 32 (TCombCfg.hctr 0 i) ∧ t.z = decide (i = 0) ∧ RegOnly [.r11] s t := by
  refine wp_dp (op2_imm enc) fun s₁ u₁ => ?_
  obtain g₁ : s₁.gpr .r11 = BitVec.ofNat 32 (TCombCfg.hctr 0 i) := by
    rw [u₁.gpr, dpVal, g, show TCombCfg.hctr J i = TCombCfg.hctr 0 i + J by
      unfold TCombCfg.hctr; omega_using [], BitVec.ofNat_add, BitVec.add_sub_cancel]
  refine wp_testCounter (by unfold TCombCfg.hctr; omega_using [hi]) g₁ fun t f z => WP.block_nil
    ⟨by rw [f.gpr]; exact g₁, by
      rw [z]; exact decide_eq_decide.mpr ⟨fun e => by unfold TCombCfg.hctr at e; omega_using [e, hi],
        fun e => by rw [e]; rfl⟩,
      ⟨(u₁.rest (by simp)).trans (f.rest _), by rw [f.mem, u₁.mem]⟩⟩

end

/-! ## The rounds -/

section
variable {K : TCombCfg} {C : Curve} {P : Point C} {tbl : List (List (Nat × Nat))} {st hb : Nat}

/-- The rounds' invariant before round `k - 1` (`r11 = 2²² k`): for `k = st`
the inputs alone, else `R = [hHi k]P`; and after round `0` (`k = 0`),
`R = [hHi 0]P`. -/
def ARounds (K : TCombCfg) (C : Curve) (P : Point C) (tbl : List (List (Nat × Nat))) (base T : Addr)
    (B hb st : Nat) (s₀ : State) (k : Nat) (s : State) : Prop :=
  if k = 0 then
    Rest powClob s₀ s ∧ Unch base (writes K) s₀.mem s.mem ∧
      (∀ x ∈ [K.L.R.x, K.L.R.y, K.L.R.z], wordsVal s.mem base x K.L.M.n < C.p) ∧
      Rep C (tmv C K.L.M.n base s K.L.R.x) (tmv C K.L.M.n base s K.L.R.y) (tmv C K.L.M.n base s K.L.R.z)
        (zmul (hHi B K.w st K.J 0) P)
  else if k = st then HPre K C tbl base T B hb st s₀ (TCombCfg.hctr 0 k) s
  else HInv K C P tbl base T B hb st s₀ (hHi B K.w st K.J k) (TCombCfg.hctr 0 k) s

/-- `R = O`. -/
theorem copyRO_ok (h : Layout K) {s : State} {base : Addr} (hs : Scr s base 4096) :
    WP isa (.block (copyPt K.L.M.n K.L.R K.O)) s fun t =>
      wordsVal t.mem base K.L.R.x K.L.M.n = wordsVal s.mem base K.O.x K.L.M.n ∧
      wordsVal t.mem base K.L.R.y K.L.M.n = wordsVal s.mem base K.O.y K.L.M.n ∧
      wordsVal t.mem base K.L.R.z K.L.M.n = wordsVal s.mem base K.O.z K.L.M.n ∧
      Rest [.r4] s t ∧ Outs base [(K.L.R.x, 8 * K.L.M.n), (K.L.R.y, 8 * K.L.M.n), (K.L.R.z, 8 * K.L.M.n)]
        s.mem t.mem := by
  obtain hl := lay_nums h.n3 h.n6
  simp only [Impl.Weierstrass.Point.elemBytes] at hl
  have low := h.low
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at low
  obtain ⟨rx, ry, rz, -, -⟩ := low
  refine copyPt_ok hs
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, TCombCfg.O, ptAt,
          Impl.Weierstrass.Point.elemBytes]
        omega_using [hl, rx, ry, rz])
    h.apart
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, TCombCfg.O, ptAt,
          Impl.Weierstrass.Point.elemBytes]
        omega_using [rx, ry, rz])

/-- `Q = O`. -/
theorem copyQO_ok (h : Layout K) (hq : K.qBase = Impl.Weierstrass.Point.qAt K.L.M.n) {s : State} {base : Addr}
    (hs : Scr s base 4096) :
    WP isa (.block (copyPt K.L.M.n K.Q K.O)) s fun t =>
      wordsVal t.mem base K.Q.x K.L.M.n = wordsVal s.mem base K.O.x K.L.M.n ∧
      wordsVal t.mem base K.Q.y K.L.M.n = wordsVal s.mem base K.O.y K.L.M.n ∧
      wordsVal t.mem base K.Q.z K.L.M.n = wordsVal s.mem base K.O.z K.L.M.n ∧
      Rest [.r4] s t ∧ Unch base (pw K) s.mem t.mem := by
  obtain hl := lay_nums h.n3 h.n6
  simp only [Impl.Weierstrass.Point.elemBytes] at hl
  obtain cp := copyPt_conds (a := K.O) (o := Impl.Weierstrass.Point.qAt K.L.M.n) h.n3 h.n6 rfl (.inr rfl)
    (by simp only [TCombCfg.O, ptAt, Impl.Weierstrass.Point.elemBytes]; omega_using [hl])
    (by simp only [TCombCfg.O, ptAt, Impl.Weierstrass.Point.elemBytes]; omega_using [hl])
    (by simp only [TCombCfg.O, ptAt, Impl.Weierstrass.Point.elemBytes]; omega_using [hl])
  obtain eQ : K.Q = ptAt K.L.M.n (Impl.Weierstrass.Point.qAt K.L.M.n) := by simp only [TCombCfg.Q, hq]
  rw [eQ]
  refine WP.mono (copyPt_ok hs cp.1 cp.2.1 cp.2.2) fun t ⟨tx, ty, tz, kt, ot⟩ => ⟨tx, ty, tz, kt, ?_⟩
  refine (Outs.unch ot).cover fun w hw => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false, ptAt, Impl.Weierstrass.Point.elemBytes] at hw
  refine ⟨(Impl.Weierstrass.Point.oAt K.L.M.n, 72 * K.L.M.n), by simp [pw], ?_⟩
  rcases hw with rfl | rfl | rfl <;> dsimp only <;> omega_using [hl]

end

section
variable {K : TCombCfg} {C : Curve} {P : Point C} {tbl : List (List (Nat × Nat))} {st hb : Nat}

theorem hPre_J (B t s i J : Nat) : hPre B t s i J = hRound B t s J i := rfl

/-- After `startA`: `R = 2 R` but before round `st - 1`, and the round's
invariant before its first comb, with `R` as it then is. -/
theorem roundStart_ok (h : HConfig K C P tbl st hb) (hC : Law C) {s₀ s u : State} {base T : Addr} {B k : Nat}
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 4096⟩) (h1 : 1 ≤ k) (h2 : k ≤ st)
    (I : ARounds K C P tbl base T B hb st s₀ k s)
    (gu : u.gpr .r11 = BitVec.ofNat 32 (TCombCfg.hctr 0 (k - 1))) (zu : u.z = decide (k - 1 = st - 1))
    (ku : RegOnly [.r4, .r11] s u) (syu : u.syms = s.syms) :
    WP isa (.ite .eq (.block []) (K.dblH (CombForm.ofA C.p C.a))) u fun v =>
      AInv K C P tbl base T B hb st s₀ v (k - 1) 0 v ∧
      (k ≠ st → (∀ x ∈ [K.L.R.x, K.L.R.y, K.L.R.z], wordsVal v.mem base x K.L.M.n < C.p) ∧
        Rep C (tmv C K.L.M.n base v K.L.R.x) (tmv C K.L.M.n base v K.L.R.y) (tmv C K.L.M.n base v K.L.R.z)
          (zmul (2 * hHi B K.w st K.J k) P)) := by
  have hJ2 := h.J2
  unfold ARounds at I
  rw [ite_eq_right (by omega_using [h1])] at I
  by_cases hk : k = st
  · rw [ite_eq_left hk] at I
    apply WP.ite true (by change some u.z = some true; rw [zu, decide_eq_true (by omega_using [hk])])
    · intro _
      refine WP.block_nil ⟨⟨⟨h.keep I.inp hd ku.keep (by decide) (by rw [ku.mem]; exact Unch.refl _ _ _) syu,
        gu, I.keep.trans (ku.keep.mono (by simp [powClob, VG.Proof.Mont.Arm.clob])),
        by rw [ku.mem]; exact I.unch, fun _ _ => rfl⟩, fun e => absurd e (by decide),
        fun e => absurd e (by omega_using [hJ2])⟩, fun e => absurd hk e⟩
    · intro e; cases e
  · rw [ite_eq_right hk] at I
    apply WP.ite false (by change some u.z = some false; rw [zu, decide_eq_false (by omega_using [hk, h2, h1])])
    · intro e; cases e
    · intro _
      obtain Iu := I.reg h hd ku.keep ku.mem gu syu
      refine WP.mono (dblH_ok K h hC Iu hd) fun v Iv => ⟨⟨⟨Iv.inp, Iv.r11, Iv.keep, Iv.unch, fun _ _ => rfl⟩,
        fun e => absurd e (by decide), fun e => absurd e (by omega_using [hJ2])⟩, fun _ => ⟨Iv.lt, Iv.rep⟩⟩

end

section
variable {K : TCombCfg} {C : Curve} {P : Point C} {tbl : List (List (Nat × Nat))} {st hb : Nat}

/-- After round `k - 1`'s combs (`O = [hRound (k - 1)]P`): `R = O` after round
`st - 1`, else `R = R + O`, `R` having been `[2 hHi k]P`: `R = [hHi (k - 1)]P`. -/
theorem roundEnd_ok (h : HConfig K C P tbl st hb) (hC : Law C) {s₀ sR v : State} {base T : Addr} {B k : Nat}
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 4096⟩) (h1 : 1 ≤ k) (h2 : k ≤ st)
    (I : AInv K C P tbl base T B hb st s₀ sR (k - 1) K.J v)
    (R0 : k ≠ st → (∀ x ∈ [K.L.R.x, K.L.R.y, K.L.R.z], wordsVal sR.mem base x K.L.M.n < C.p) ∧
      Rep C (tmv C K.L.M.n base sR K.L.R.x) (tmv C K.L.M.n base sR K.L.R.y) (tmv C K.L.M.n base sR K.L.R.z)
        (zmul (2 * hHi B K.w st K.J k) P)) :
    WP isa (.seq (.block (hIs K.J (st - 1))) (.seq (.ite .eq (.block (copyPt K.L.M.n K.L.R K.O))
      (.seq (.block (copyPt K.L.M.n K.Q K.O)) (K.addF (CombForm.ofA C.p C.a) false)))
      (.block [.dp .sub .r11 .r11 (.imm (BitVec.ofNat 32 K.J)), testCounter]))) v fun t =>
      ARounds K C P tbl base T B hb st s₀ (k - 1) t ∧ t.z = decide (k - 1 = 0) := by
  apply WP.of_syms
  obtain ⟨Ib, -, Io⟩ := I
  obtain ⟨lo, ro⟩ := Io rfl
  have hJ8 := h.J8
  have hs10 := h.st10
  obtain eH : hHi B K.w st K.J (k - 1) = hRound B K.w st K.J (k - 1) + 2 * hHi B K.w st K.J k := by
    have e := hHi_step (B := B) (t := K.w) (s := st) (nc := K.J) (r := k - 1) (by omega_using [h1, h2])
    rwa [Nat.sub_add_cancel h1] at e
  refine WP.seq (WP.mono_syms (hIs_ok (c := K.J) (i := st - 1) h.encRound h.encJ
    (by unfold TCombCfg.hctr; omega_using [h1, h2, hs10, hJ8]) (by unfold TCombCfg.hctr; omega_using [hs10, hJ8])
    Ib.r11) fun w ⟨zw, kw⟩ syw => ?_)
  obtain mw : w.mem = v.mem := kw.mem
  obtain gw : w.gpr .r11 = BitVec.ofNat 32 (TCombCfg.hctr K.J (k - 1)) := by rw [kw.keep.gpr .r11 (by decide), Ib.r11]
  obtain iw := h.keep Ib.inp hd kw.keep (by decide) (by rw [mw]; exact Unch.refl _ _ _) syw
  obtain hsw := iw.scr
  obtain hl := lay_nums h.layout.n3 h.layout.n6
  have low := h.layout.low
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at low
  obtain ⟨rx, ry, rz, -, -⟩ := low
  obtain body : WP isa (.ite .eq (.block (copyPt K.L.M.n K.L.R K.O))
      (.seq (.block (copyPt K.L.M.n K.Q K.O)) (K.addF (CombForm.ofA C.p C.a) false))) w fun t =>
      t.syms = w.syms → HInv K C P tbl base T B hb st s₀ (hHi B K.w st K.J (k - 1)) (TCombCfg.hctr K.J (k - 1)) t := by
   by_cases hk : k = st
   · apply WP.ite true (by
       change some w.z = some true
       rw [zw, decide_eq_true (by rw [hk])])
     · intro _
       refine WP.mono_syms (copyRO_ok h.layout hsw) fun t ⟨tx, ty, tz, kt, ot⟩ syt _ => ?_
       obtain U : Unch base (loopWrites K) v.mem t.mem := by
         rw [← mw]
         exact (Outs.unch ot).cover fun w hw => ⟨w, by
           simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
           rcases hw with rfl | rfl | rfl <;> simp [loopWrites], Nat.le_refl _, Nat.le_refl _⟩
       obtain kt' : Rest powClob v t := (kw.keep.mono (by simp [powClob, VG.Proof.Mont.Arm.clob])).trans
         (kt.mono (by simp [powClob, VG.Proof.Mont.Arm.clob]))
       refine ⟨h.keep Ib.inp hd kt' (by decide) U (by rw [syt, syw]), ?_, ?_,
         by rw [kt.gpr .r11 (by decide), gw], Ib.keep.trans kt',
         (Ib.unch.trans (U.cover h.layout.loop_cover)).cover fun w hw => ⟨w, by
           simpa only [List.mem_append, or_self] using hw, Nat.le_refl _, Nat.le_refl _⟩⟩
       · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at lo ⊢
         rw [tx, ty, tz, mw]; exact lo
       · show Rep C (toM _ _ _) (toM _ _ _) (toM _ _ _) _
         rw [tx, ty, tz, mw, eH, hk, hHi_top, Int.mul_zero, Int.add_zero, ← hPre_J]
         rw [hk] at ro
         exact ro
     · intro e; cases e
   · apply WP.ite false (by
       change some w.z = some false
       rw [zw, decide_eq_false (by unfold TCombCfg.hctr; omega_using [hk, h1, h2, hJ8])])
     · intro e; cases e
     · intro _
       obtain ⟨lR, rR⟩ := R0 hk
       obtain Iw : HInv K C P tbl base T B hb st s₀ (2 * hHi B K.w st K.J k) (TCombCfg.hctr K.J (k - 1)) w := by
         refine ⟨iw, fun x hx => by rw [mw, Ib.rk x hx]; exact lR x hx, ?_, gw,
           Ib.keep.trans (kw.keep.mono (by simp [powClob, VG.Proof.Mont.Arm.clob])), by rw [mw]; exact Ib.unch⟩
         show Rep C (toM _ _ _) (toM _ _ _) (toM _ _ _) _
         rw [mw, Ib.rk _ (by simp), Ib.rk _ (by simp), Ib.rk _ (by simp)]; exact rR
       refine WP.seq (WP.mono_syms (copyQO_ok h.layout h.qBase hsw) fun w₂ ⟨qx, qy, qz, k₂, u₂⟩ sy₂ => ?_)
       refine WP.mono_syms (hsum_ok K h hC (z' := hRound B K.w st K.J (k - 1)) Iw hd
         (k₂.mono (by simp [VG.Proof.Weierstrass.Arm.Mont.callClob, VG.Proof.Mont.Arm.clob]))
         (u₂.mono (pw_sub K)) (r_pw h.layout u₂) ?_ ?_ false (fun e => Bool.noConfusion e) sy₂)
         fun t It syt _ => ?_
       · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at lo ⊢
         rw [qx, qy, qz, mw]; exact lo
       · show Rep C (toM _ _ _) (toM _ _ _) (toM _ _ _) _
         rw [qx, qy, qz, mw, ← hPre_J]; exact ro
       · obtain I' := It syt
         rw [Int.add_comm, ← eH] at I'
         exact I'

  refine WP.seq (WP.mono_syms body fun t It syt => ?_)
  obtain I₁ := It syt
  refine WP.mono_syms (endA_ok (i := k - 1) (by omega_using [h2, hs10]) h.encJ I₁.r11) fun t' ⟨gt, zt, kt⟩ syt' _ =>
    ⟨?_, zt⟩
  unfold ARounds
  by_cases hk0 : k - 1 = 0
  · rw [ite_eq_left hk0]
    rw [hk0] at I₁
    refine ⟨I₁.keep.trans (kt.keep.mono (by simp [powClob, VG.Proof.Mont.Arm.clob])), by rw [kt.mem]; exact I₁.unch,
      fun x hx => by rw [kt.mem]; exact I₁.lt x hx, ?_⟩
    show Rep C (toM _ _ _) (toM _ _ _) (toM _ _ _) _
    rw [kt.mem]; exact I₁.rep
  · rw [ite_eq_right hk0, ite_eq_right (by omega_using [h1, h2])]
    exact I₁.reg h hd (kt.keep.mono (by simp)) kt.mem gt syt'

end

private theorem b3_ne {f : CombForm} (h : f ≠ .m3) (b : Nat) : f.b3 b = 3 * b := by
  cases f
  · rfl
  · exact absurd rfl h
  · rfl

section
variable {K : TCombCfg} {C : Curve} {P : Point C} {tbl : List (List (Nat × Nat))} {st hb : Nat}

/-- Round `k - 1`: its start, its combs and its end. -/
theorem roundA_ok (h : HConfig K C P tbl st hb) (hC : Law C) (hS : HSafe C K.J K.w st) {s₀ : State}
    {base T : Addr} {B k : Nat}
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 4096⟩) (h1 : 1 ≤ k) (h2 : k ≤ st)
    {s : State} (I : ARounds K C P tbl base T B hb st s₀ k s) :
    WP isa (K.roundA hb st (CombForm.ofA C.p C.a)) s fun t =>
      ARounds K C P tbl base T B hb st s₀ (k - 1) t ∧ t.z = decide (k - 1 = 0) := by
  apply WP.of_syms
  unfold TCombCfg.roundA
  obtain g : s.gpr .r11 = BitVec.ofNat 32 (TCombCfg.hctr 0 (k - 1 + 1)) := by
    rw [Nat.sub_add_cancel h1]
    unfold ARounds at I
    rw [ite_eq_right (by omega_using [h1])] at I
    by_cases hk : k = st
    · rw [ite_eq_left hk] at I; exact I.r11
    · rw [ite_eq_right hk] at I; exact I.r11
  refine WP.seq (WP.mono_syms (startA_ok (i := k - 1) (by omega_using [h1, h2]) h.st10 h.encRound g)
    fun u ⟨gu, zu, ku⟩ syu => ?_)
  refine WP.seq (WP.mono_syms (roundStart_ok h hC hd h1 h2 I gu zu ku syu) fun v ⟨Iv, Rv⟩ _ => ?_)
  refine WP.seq (WP.mono_syms (roundLoopA_ok h hC hS hd (by omega_using [h1, h2]) Iv) fun w Iw _ => ?_)
  exact WP.mono_syms (roundEnd_ok h hC hd h1 h2 Iw Rv) fun t It _ _ => It

end

theorem combA_ok (K : TCombCfg) {C : Curve} {P : Point C} {tbl : List (List (Nat × Nat))} {st hb : Nat}
    (h : HConfig K C P tbl st hb) (hC : Law C) (hS : HSafe C K.J K.w st)
    (encTop : encodable (BitVec.ofNat 32 (4194304 * st)) = true) {s : State} {base T : Addr} {B : Nat}
    (hs : Scr s base 4096) (hf : Far s base 8192)
    (ht : TableMem s T (tableWords K C tbl)) (sym : State.addr (s.syms K.tsym) = T)
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 4096⟩)
    (zero : wordsVal s.mem base K.zero K.L.M.n = 0)
    (bits : ∀ q < K.w * st * K.J, s.mem (off base (hb + q)) = if B.testBit q then 1 else 0)
    (coeffA : wordsVal s.mem base K.L.S.a K.L.M.n = C.a * 2 ^ (64 * K.L.M.n) % C.p)
    (coeffB : wordsVal s.mem base K.L.S.b3 K.L.M.n = (3 * C.b) * 2 ^ (64 * K.L.M.n) % C.p)
    {bm : Nat} (hbm : bm = C.b * 2 ^ (64 * K.L.M.n) % C.p) :
    WP isa (K.combA hb st (CombForm.ofA C.p C.a) bm) s fun t =>
      Rest powClob s t ∧ Unch base (writes K) s.mem t.mem ∧
      (∀ x ∈ [K.L.R.x, K.L.R.y, K.L.R.z], wordsVal t.mem base x K.L.M.n < C.p) ∧
      Rep C (tmv C K.L.M.n base t K.L.R.x) (tmv C K.L.M.n base t K.L.R.y) (tmv C K.L.M.n base t K.L.R.z)
        (zmul (hHi B K.w st K.J 0) P) := by
  apply WP.of_syms
  unfold TCombCfg.combA
  have hk3 := h.layout.n3
  have hk6 := h.layout.n6
  obtain hl := lay_nums hk3 hk6
  have low := h.layout.low
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at low
  obtain ⟨-, -, -, zlo, -⟩ := low
  have hbE := h.bitsEnd
  -- The set-up: `a` and `3b` (`b` for `a = -3`) to the point functions' slots, `r11 = 2²² st`.
  obtain bmlt : bm < 2 ^ (64 * K.L.M.n) := by
    rw [hbm]
    exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne C.p))) (Nat.le_of_lt h.modulus.m_lt)
  obtain setup : WP isa (.block (ladderSetup K.L ++ K.formSetup (CombForm.ofA C.p C.a) bm ++
      [.mov .r11 (.imm (BitVec.ofNat 32 (4194304 * st)))]))
      s fun u' =>
      Rest [.r4, .r11] s u' ∧ Unch base (writes K) s.mem u'.mem ∧
        wordsVal u'.mem base (Impl.Weierstrass.Point.aAt K.L.M.n) K.L.M.n = C.a * 2 ^ (64 * K.L.M.n) % C.p ∧
        wordsVal u'.mem base (Impl.Weierstrass.Point.b3At K.L.M.n) K.L.M.n =
          (CombForm.ofA C.p C.a).b3 C.b * 2 ^ (64 * K.L.M.n) % C.p ∧
        u'.gpr .r11 = BitVec.ofNat 32 (TCombCfg.hctr 0 st) := by
    rw [List.append_assoc]
    refine VG.Proof.X25519.Arm.WP.append (ladderSetup_ok hs hk3 hk6 h.layout.point) fun u ⟨ku, ou, cp⟩ => ?_
    refine VG.Proof.X25519.Arm.WP.append (formSetup_ok K h.layout (hs.of_rest ku (by decide)) _ bmlt)
      fun u₂ ⟨k₂, ob, bv, bm'⟩ => ?_
    obtain ou₂ : Unch base [(Impl.Weierstrass.Point.oAt K.L.M.n, 4096 - Impl.Weierstrass.Point.oAt K.L.M.n)]
        s.mem u₂.mem :=
      (ou.trans ob.unch).cover fun w hw' => by
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw'
        rcases hw' with rfl | rfl
        · exact ⟨_, List.mem_singleton_self _, Nat.le_refl _, Nat.le_refl _⟩
        · exact ⟨_, List.mem_singleton_self _, by dsimp only; omega_using [hl], by dsimp only; omega_using [hl]⟩
    obtain ua : wordsVal u₂.mem base (Impl.Weierstrass.Point.aAt K.L.M.n) K.L.M.n =
        C.a * 2 ^ (64 * K.L.M.n) % C.p := by
      rw [ob.wordsVal (.inl (by omega_using [hl])) (by omega_using [hl]), cp.2.2.2.1, coeffA]
    obtain ub : wordsVal u₂.mem base (Impl.Weierstrass.Point.b3At K.L.M.n) K.L.M.n =
        (CombForm.ofA C.p C.a).b3 C.b * 2 ^ (64 * K.L.M.n) % C.p := by
      by_cases hf3 : CombForm.ofA C.p C.a = .m3
      · rw [bv hf3, hbm, hf3]; rfl
      · rw [bm' hf3, cp.2.2.2.2, coeffB, b3_ne hf3]
    exact wp_mov (op2_imm encTop) fun u' uu => WP.block_nil
      ⟨(ku.mono (by simp)).trans ((k₂.mono (by simp)).trans (uu.rest (by simp))),
        by rw [uu.mem]; exact ou₂.mono fun w hw' => by rw [List.mem_singleton] at hw'; subst hw'; simp [writes],
        by rw [uu.mem]; exact ua,
        by rw [uu.mem]; exact ub,
        by rw [uu.gpr, TCombCfg.hctr, Nat.zero_add]⟩
  refine WP.seq (WP.mono_syms setup fun u' ⟨ku', ou', ua, ub, gu'⟩ syu' => ?_)
  obtain frame : Frame [⟨base, 4096⟩] s.mem u'.mem := outside_frame
    (ou'.outside (o := 0) (n := 4096) h.layout.bounded) (Nat.le_refl _)
  obtain iu : HCurveInputs K C tbl base T B hb st u' := by
    refine ⟨hs.of_rest ku' (by decide), hf.of_rest ku',
      ht.of_frame (by rw [ku'.rd, ku'.wr]) frame (by simpa only [List.mem_singleton, forall_eq] using hd),
      by rw [syu']; exact sym, ?_, ?_, ?_, ?_⟩
    · rw [ou'.wordsVal (by
        intro r hr
        simp only [writes, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl
        · exact h.layout.zeroApart _ (by simp)
        · exact h.layout.zeroApart _ (by simp)
        · exact h.layout.zeroApart _ (by simp)
        · exact (h.layout.negApart K.zero (by simp)).symm
        · exact .inl zlo) (by omega_using [hl, zlo]), zero]
    · intro q hq
      rw [ou'.byte (fun w hw' => by
          rcases h.bitsApart w hw' with e | e
          · exact .inl (by omega_using [e, hq])
          · exact .inr (by omega_using [e])) (by omega_using [hbE, hq]), bits q hq]
    · exact ua
    · exact ub
  obtain I₀ : ARounds K C P tbl base T B hb st s st u' := by
    rw [ARounds, ite_eq_right (by have := h.st1; omega_using [this]), ite_eq_left rfl]
    exact ⟨iu, gu', ku'.mono (by simp [powClob, VG.Proof.Mont.Arm.clob]), ou'⟩
  refine WP.mono (countLoop_ok (Inv := ARounds K C P tbl base T B hb st s)
    (fun k t h1 h2 I => roundA_ok h hC hS hd h1 h2 I) (fun t I => I) h.st1 I₀) fun t I _ => ?_
  rw [ARounds, ite_eq_left rfl] at I
  exact I

end VG.Proof.Weierstrass.Arm.TCombA
