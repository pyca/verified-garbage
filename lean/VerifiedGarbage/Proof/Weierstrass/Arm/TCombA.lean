module

public import VerifiedGarbage.Proof.Weierstrass.Arm.TCombH
public import VerifiedGarbage.Proof.Weierstrass.HambSafe
public import VerifiedGarbage.Proof.Weierstrass.JacMadd
public import VerifiedGarbage.Proof.Weierstrass.JacIP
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

end

/-! ## Point functions in place -/

/-- The slots an in-place point function writes: `O`, `P` and the
temporaries. -/
def wIdsW : List Nat := [0, 1, 2, 3, 4, 5, 11, 12, 13, 14, 15, 16]

/-- The slots it reads first: `O`, `P`, `Q`, `a` and `3b`. -/
def rIdsW : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]

/-- A formula on the function's slots that writes only `wIdsW` and reads only
`R` (`P`, `Q`, `a`, `3b`, and maybe `O`) or what it wrote. -/
structure OpsOkW (R : List Nat) (ops : List FOp) : Prop where
  slots : ∀ op ∈ ops, op.out ∈ wIdsW ∧ ∀ x ∈ op.out :: op.ins, x < 17
  reads : readsOk ops R = true
  sub : ∀ x ∈ R, x ∈ rIdsW
  has : ∀ x ∈ rIds, x ∈ R

theorem rIdsW_lt : ∀ x ∈ rIdsW, x < 17 := by decide

theorem enc_rIdsW {k : Nat} (hk3 : 3 ≤ k) (hk6 : k ≤ 6) :
    ∀ x ∈ rIdsW, enc k false x + 8 * k ≤ Impl.Weierstrass.Point.ownAt k := by
  obtain rfl | rfl | rfl | rfl : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega_using [hk3, hk6]
  all_goals decide

theorem enc_layW {k : Nat} (hk3 : 3 ≤ k) (hk6 : k ≤ 6) : LayR k 17 wIdsW (enc k false) := by
  obtain rfl | rfl | rfl | rfl : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega_using [hk3, hk6]
  all_goals exact ⟨by decide, by decide⟩

theorem enc_wIdsW {k : Nat} (hk3 : 3 ≤ k) (hk6 : k ≤ 6) :
    ∀ w ∈ wIdsW, (enc k false w + 8 * k ≤ Impl.Weierstrass.Point.ownAt k ∨
        Impl.Weierstrass.Point.ownAt k + 4 ≤ enc k false w) ∧
      ((Impl.Weierstrass.Point.oAt k ≤ enc k false w ∧ enc k false w + 8 * k ≤ Impl.Weierstrass.Point.qAt k) ∨
        (Impl.Weierstrass.Point.ownAt k ≤ enc k false w ∧ enc k false w + 8 * k ≤ 4096)) := by
  obtain rfl | rfl | rfl | rfl : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega_using [hk3, hk6]
  all_goals decide

/-- An in-place point function: `fnOps_ok` for formulas that also write `P`
and may read `O` (`OpsOkW`): the memory changed only at `O`, `P` and the own
working space, and there only at the slots `ops` writes, which hold what
`ops` computes. -/
theorem fnOpsW_ok {S : Impl.Weierstrass.Mont.Modulus} [NeZero S.m] (hM : VG.Proof.Weierstrass.Arm.Mont.ModOk S.k S.m) (hodd : S.m % 2 = 1)
    {R : List Nat} {ops : List FOp} (hO : OpsOkW R ops) {s : State} (hp : PrePt S.k S.m false s)
    (hlt : ∀ x ∈ R, wordsVal s.mem (State.addr (s.gpr .r0)) (enc S.k false x) S.k < S.m) {u : Bool} :
    WP isa (Impl.Weierstrass.Arm.Point.fnOps S false ops u) s fun s' => abiPreserved s s' ∧
      Outs (State.addr (s.gpr .r0)) [(Impl.Weierstrass.Point.oAt S.k, 6 * Impl.Weierstrass.Point.elemBytes S.k),
        (Impl.Weierstrass.Point.ownAt S.k, 4096 - Impl.Weierstrass.Point.ownAt S.k)] s.mem s'.mem ∧
      s'.gpr .r12 = s.gpr .r0 ∧
      (∀ x, x + 8 * S.k ≤ Impl.Weierstrass.Point.ownAt S.k →
        (∀ op ∈ ops, enc S.k false op.out + 8 * S.k ≤ x ∨ x + 8 * S.k ≤ enc S.k false op.out) →
        wordsVal s'.mem (State.addr (s.gpr .r0)) x S.k = wordsVal s.mem (State.addr (s.gpr .r0)) x S.k) ∧
      ∀ j < 6, j ∈ validAfter ops R →
        wordsVal s'.mem (State.addr (s.gpr .r0)) (enc S.k false j) S.k < S.m ∧
        toM S.m (2 ^ (64 * S.k)) (wordsVal s'.mem (State.addr (s.gpr .r0)) (enc S.k false j) S.k) =
          runOps ops (E₀ S.k S.m false s) j := by
  obtain hl := lay_nums hp.k3 hp.k6
  obtain hR := enc_rIdsW hp.k3 hp.k6
  obtain hW := enc_wIdsW hp.k3 hp.k6
  rw [Impl.Weierstrass.Arm.Point.fnOps]
  refine WP.seq (WP.mono (entry_ok hp) fun s₁ E => ?_)
  obtain hI : InvR S.k 17 (enc S.k false) (State.addr (s.gpr .r0)) S.m R (E₀ S.k S.m false s) s₁ := by
    obtain heq : ∀ x ∈ R, wordsVal s₁.mem (State.addr (s.gpr .r0)) (enc S.k false x) S.k =
        wordsVal s.mem (State.addr (s.gpr .r0)) (enc S.k false x) S.k := fun x hx =>
      Outs.wordsVal E.mem (fun r hr => by
        rw [List.mem_singleton] at hr; subst hr; exact .inl (hR x (hO.sub x hx)))
        (by have := hR x (hO.sub x hx); omega_arith)
    exact ⟨E.scr, E.far, fun x hx => rIdsW_lt x (hO.sub x hx), fun x hx => by rw [heq x hx]; exact hlt x hx,
      fun x hx => by rw [heq x hx]; rfl⟩
  refine WP.seq (WP.mono (fprogR_ok hM rfl (enc_layW hp.k3 hp.k6) (unitMod_pow_two hodd _) ops hI hO.slots
    hO.reads) fun s₂ ⟨K₀, I₂⟩ => ?_)
  obtain K : KeepR S.k (enc S.k false) (State.addr (s.gpr .r0)) wIdsW s₁ s₂ := K₀.mono fun w hw => by
    obtain ⟨op, hop, rfl⟩ := List.mem_map.mp hw
    exact (hO.slots op hop).1
  refine WP.mono (ldrs_ok I₂.scr [(.lr, Impl.Weierstrass.Point.ownAt S.k)] (by simp; omega_arith) (by simp) (by simp))
    fun s₃ ⟨M₃, K₃, V₃⟩ => ⟨⟨fun r hr => ?_, ?_⟩, ?_, ?_, fun x hx hap => ?_, fun j hj hv => ?_⟩
  · by_cases hlr : r = .lr
    · subst hlr
      rw [V₃ (.lr, Impl.Weierstrass.Point.ownAt S.k) (by simp), ← E.saved]
      refine Unch.readW32 (Outs.unch K.mem) (fun w hw => ?_) (by omega_arith)
      simp only [List.mem_append, List.mem_map, List.mem_singleton] at hw
      rcases hw with ⟨x, hx, rfl⟩ | rfl
      · rcases (hW x hx).1 with h | h <;> [exact .inr (by dsimp only; omega_arith); exact .inl (by dsimp only; omega_arith)]
      · exact .inl (by dsimp only; omega_arith)
    · have hr' : r ∉ [Reg.r0, .r1, .r2, .r3, .r12, .lr] := by
        simp only [preserved, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all
      rw [K₃.gpr r (by simp [hlr]), K.rest.gpr r hr', E.keep r (by intro h; simp [h] at hr')]
  · rw [K₃.sp, K.rest.sp, E.sp]
  · rw [M₃]
    refine (VG.Proof.Weierstrass.Arm.Mont.Outs.sub (rs := [(Impl.Weierstrass.Point.ownAt S.k, 4)]) E.mem fun r hr => ?_).trans
      (VG.Proof.Weierstrass.Arm.Mont.Outs.sub K.mem fun r hr => ?_)
    · rw [List.mem_singleton] at hr; subst hr
      exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, Nat.le_refl _, by dsimp only; omega_arith⟩
    · simp only [List.mem_append, List.mem_map, List.mem_singleton] at hr
      rcases hr with ⟨x, hx, rfl⟩ | rfl
      · rcases (hW x hx).2 with h | h
        · exact ⟨_, List.mem_cons_self, h.1, by dsimp only; omega_arith⟩
        · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, h.1, by dsimp only; omega_arith⟩
      · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, by dsimp only; omega_arith, by dsimp only; omega_arith⟩
  · rw [K₃.gpr _ (by simp), K.r12, E.r12]
  · obtain e₂ : wordsVal s₂.mem (State.addr (s.gpr .r0)) x S.k = wordsVal s₁.mem (State.addr (s.gpr .r0)) x S.k := by
      refine Outs.wordsVal K₀.mem (fun r hr => ?_) (by omega_arith)
      simp only [List.mem_append, List.mem_map, List.mem_singleton] at hr
      rcases hr with ⟨w, ⟨op, hop, rfl⟩, rfl⟩ | rfl
      · exact (hap op hop).symm
      · exact .inl (by dsimp only; omega_arith)
    obtain e₁ : wordsVal s₁.mem (State.addr (s.gpr .r0)) x S.k = wordsVal s.mem (State.addr (s.gpr .r0)) x S.k := by
      refine Outs.wordsVal E.mem (fun r hr => ?_) (by omega_arith)
      rw [List.mem_singleton] at hr; subst hr; exact .inl hx
    rw [M₃, e₂, e₁]
  · rw [M₃]; exact ⟨I₂.lt j hv, I₂.val j hv⟩

/-- A call of the in-place point function made of `ops` (`OpsOkW`), from the
working space at `r12`: `opsCall_ok` for formulas writing `O` and `P`. -/
theorem opsCallW_ok {S : Impl.Weierstrass.Mont.Modulus} {m k : Nat} [NeZero m] (hm : S.m = m) (hk : S.k = k)
    (hM : VG.Proof.Weierstrass.Arm.Mont.ModOk k m) (hodd : m % 2 = 1) (hk6 : k ≤ 6) (nm : String) {ops : List FOp}
    {R : List Nat} (hO : OpsOkW R ops) {s : State} {base : Addr} {size : Nat} (hs : Scr s base size)
    (hf : Far s base 8192) (hlt : ∀ x ∈ R, wordsVal s.mem base (enc k false x) k < m) {u : Bool} :
    WP isa (opsCall S nm ops u) s fun s' => Rest [.r10, .r0, .r1, .r2, .r3] s s' ∧
      Outs base [(Impl.Weierstrass.Point.oAt k, 6 * Impl.Weierstrass.Point.elemBytes k),
        (Impl.Weierstrass.Point.ownAt k, 4096 - Impl.Weierstrass.Point.ownAt k)] s.mem s'.mem ∧
      (∀ x, x + 8 * k ≤ Impl.Weierstrass.Point.ownAt k →
        (∀ op ∈ ops, enc k false op.out + 8 * k ≤ x ∨ x + 8 * k ≤ enc k false op.out) →
        wordsVal s'.mem base x k = wordsVal s.mem base x k) ∧
      ∀ j < 6, j ∈ validAfter ops R → wordsVal s'.mem base (enc k false j) k < m ∧
        Eb k m false s'.mem base j = runOps ops (Eb k m false s.mem base) j := by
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
  refine WP.seq (WP.callCalls (k := ⟨fun t => PrePt k' m' false t ∧
        (∀ x ∈ R, wordsVal t.mem (State.addr (t.gpr .r0)) (enc k' false x) k' < m') ∧
        t.gpr .r0 = s.gpr .r12 ∧ t.mem = s.mem,
      fun t t' => Outs (State.addr (t.gpr .r0)) [(Impl.Weierstrass.Point.oAt k', 6 * Impl.Weierstrass.Point.elemBytes k'),
          (Impl.Weierstrass.Point.ownAt k', 4096 - Impl.Weierstrass.Point.ownAt k')] t.mem t'.mem ∧
        t'.gpr .r12 = t.gpr .r0 ∧
        (∀ x, x + 8 * k' ≤ Impl.Weierstrass.Point.ownAt k' →
          (∀ op ∈ ops, enc k' false op.out + 8 * k' ≤ x ∨ x + 8 * k' ≤ enc k' false op.out) →
          wordsVal t'.mem (State.addr (t.gpr .r0)) x k' = wordsVal t.mem (State.addr (t.gpr .r0)) x k') ∧
        ∀ j < 6, j ∈ validAfter ops R → wordsVal t'.mem (State.addr (t.gpr .r0)) (enc k' false j) k' < m' ∧
          Eb k' m' false t'.mem (State.addr (t.gpr .r0)) j =
            runOps ops (Eb k' m' false t.mem (State.addr (t.gpr .r0))) j,
      fun _ _ => True, none⟩)
    (fun t ⟨hp, hl, _, _⟩ => by
      obtain ⟨tr, t', he, A, O, R, Kp, L⟩ :=
        fnOpsW_ok (S := ⟨c, w, m', k', d⟩) hM hodd hO hp hl
      exact ⟨tr, t', he, A, O, R, Kp, L⟩)
    (rd := []) (wr := [⟨base, 8192⟩])
    ⟨⟨rfl, by rw [State.withRegions_wr, State.withRegions_gpr, State.callEntry_gpr _ (by decide),
        e0 _ g0],
      by rw [State.withRegions_gpr, State.callEntry_gpr _ (by decide), g0, hs.wb_toNat]; exact hf.nowrap,
      hM.n3, hk6,
      fun x hx => by
        rw [State.withRegions_gpr, State.callEntry_gpr _ (by decide), e0 _ g0, State.withRegions_mem,
          State.callEntry_mem, m₂]
        exact hlt x (hO.has x hx)⟩,
      fun x hx => by
        rw [State.withRegions_gpr, State.callEntry_gpr _ (by decide), e0 _ g0, State.withRegions_mem,
          State.callEntry_mem, m₂]
        exact hlt x hx,
      by rw [State.withRegions_gpr, State.callEntry_gpr _ (by decide), g0],
      by rw [State.withRegions_mem, State.callEntry_mem, m₂]⟩
    (Covers.right hcov) hcov ?_ (fnOps_noFrames _ _ _ u))
  intro s₇ r₇ w₇ p₇ _ hp₇ _ ⟨O, R', Kp, L⟩
  simp only [State.withRegions_mem, State.callEntry_mem, m₂, State.withRegions_gpr] at O R' Kp L
  rw [State.callEntry_gpr _ (by decide), g0] at R'
  rw [State.callEntry_gpr _ (by decide), e0 _ g0] at O Kp L
  refine wp_mov (op2_reg _ _) fun s₈ u₈ => WP.block_nil ?_
  have hm : s₈.mem = s₇.mem := u₈.mem
  refine ⟨⟨fun r hr => ?_, by rw [u₈.rd, r₇, k₂.rd], by rw [u₈.wr, w₇, k₂.wr],
    by rw [u₈.sp, p₇, k₂.sp]⟩, by rw [hm]; exact O, fun x h1 h2 => by rw [hm]; exact Kp x h1 h2,
    fun j hj hv => ⟨by rw [hm]; exact (L j hj hv).1, by rw [hm]; exact (L j hj hv).2⟩⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  obtain ⟨h10, h0, h1, h2, h3⟩ := hr
  by_cases hlr : r = .lr
  · subst hlr
    rw [u₈.gpr, hp₇ _ (by decide) (by decide), g10]
  by_cases h12 : r = .r12
  · subst h12
    rw [u₈.other _ (by decide), R']
  obtain hpres : r ∈ preserved := by revert h10 h0 h1 h2 h3 h12 hlr; cases r <;> decide
  rw [u₈.other _ hlr, hp₇ r hpres hlr, k₂.gpr r (by simp [h10, h0])]

/-! ## The branches of a comb's step -/

section
variable {K : TCombCfg} {C : Curve} {P : Point C} {tbl : List (List (Nat × Nat))} {st hb : Nat}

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

/-- The entry, affine. -/
theorem entry_affine (hC : Law C) {s : State} {base : Addr} {E : Point C}
    (pq : Rep C (tmv C K.L.M.n base s K.Q.x) (tmv C K.L.M.n base s K.Q.y) (tmv C K.L.M.n base s K.Q.z) E)
    (zq : tmv C K.L.M.n base s K.Q.z = 1) :
    E = .affine (tmv C K.L.M.n base s K.Q.x) (tmv C K.L.M.n base s K.Q.y) := by
  rw [zq] at pq; exact Rep.eq_affine hC pq

end

/-! ## A round's combs -/

section
variable {K : TCombCfg} {C : Curve} {P : Point C} {tbl : List (List (Nat × Nat))} {st hb : Nat}

/-- What a round keeps at every comb: the inputs, `r11 = j`, the registers
and memory but `powClob` and `writes` since `s₀`. -/
structure ABase (K : TCombCfg) (C : Curve) (tbl : List (List (Nat × Nat))) (base T : Addr) (B hb st : Nat)
    (s₀ : State) (j : Nat) (s : State) : Prop where
  inp : HCurveInputs K C tbl base T B hb st s
  r11 : s.gpr .r11 = BitVec.ofNat 32 j
  keep : Rest powClob s₀ s
  unch : Unch base (writes K) s₀.mem s.mem

theorem ABase.next (h : HConfigR K C P tbl st hb) {base T : Addr} {B : Nat} {s₀ s t : State} {j j' : Nat}
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 4096⟩)
    (I : ABase K C tbl base T B hb st s₀ j s) (k : Rest powClob s t)
    (U : Unch base (loopWrites K) s.mem t.mem)
    (g : t.gpr .r11 = BitVec.ofNat 32 j') (sy : t.syms = s.syms) : ABase K C tbl base T B hb st s₀ j' t :=
  ⟨h.keep I.inp hd k (by decide) U sy, g, I.keep.trans k,
    (I.unch.trans (U.cover h.layout.loop_cover)).cover fun w hw => ⟨w, by
      simpa only [List.mem_append, or_self] using hw, Nat.le_refl _, Nat.le_refl _⟩⟩

end

/-! ## The four points' slots -/

/-- The points the comb moves between: `R`, and the point functions' `O`,
`P` and `Q`. -/
inductive Sl where
  | r | o | p | q

/-- A point's slots. -/
def Sl.pt (K : TCombCfg) : Sl → Pt
  | .r => K.L.R
  | .o => K.O
  | .p => K.P
  | .q => K.Q

def Sl.idx : Sl → Nat
  | .r => 0
  | .o => 1
  | .p => 2
  | .q => 3

theorem Sl.ne {a b : Sl} (h : a.idx ≠ b.idx := by decide) : a ≠ b := fun e => h (congrArg Sl.idx e)

/-- The point `b` holds after `o = a`. -/
def Sl.upd (o₀ a₀ : Sl) : Sl → Sl
  | .r => match o₀ with | .r => a₀ | _ => .r
  | .o => match o₀ with | .o => a₀ | _ => .o
  | .p => match o₀ with | .p => a₀ | _ => .p
  | .q => match o₀ with | .q => a₀ | _ => .q

theorem Sl.upd_cases (o₀ a₀ b : Sl) : (b = o₀ ∧ Sl.upd o₀ a₀ b = a₀) ∨ (b ≠ o₀ ∧ Sl.upd o₀ a₀ b = b) := by
  cases o₀ <;> cases b <;> first | exact .inl ⟨rfl, rfl⟩ | exact .inr ⟨Sl.ne, rfl⟩

/-- A point's three words. -/
def PV (K : TCombCfg) (m : Mem) (base : Addr) (p : Pt) : Nat × Nat × Nat :=
  (wordsVal m base p.x K.L.M.n, wordsVal m base p.y K.L.M.n, wordsVal m base p.z K.L.M.n)

/-- A point's words below `p`. -/
def PLt (K : TCombCfg) (C : Curve) (base : Addr) (m : Mem) (p : Pt) : Prop :=
  ∀ x ∈ [p.x, p.y, p.z], wordsVal m base x K.L.M.n < C.p

/-- A point holds a Jacobian triple of `A`. -/
def JAt (K : TCombCfg) (C : Curve) (base : Addr) (s : State) (p : Pt) (A : Point C) : Prop :=
  PLt K C base s.mem p ∧
    InvJ C (tmv C K.L.M.n base s p.x) (tmv C K.L.M.n base s p.y) (tmv C K.L.M.n base s p.z) A

/-- A point holds a homogeneous triple of `A`. -/
def HAt (K : TCombCfg) (C : Curve) (base : Addr) (s : State) (p : Pt) (A : Point C) : Prop :=
  PLt K C base s.mem p ∧
    Rep C (tmv C K.L.M.n base s p.x) (tmv C K.L.M.n base s p.y) (tmv C K.L.M.n base s p.z) A

/-- `Q` holds an affine triple: `Z = 1`. -/
def QOk (K : TCombCfg) (C : Curve) (base : Addr) (s : State) : Prop :=
  PLt K C base s.mem K.Q ∧ tmv C K.L.M.n base s K.Q.z = 1

/-- `Q` holds the entry `E`, affine. -/
def QAt (K : TCombCfg) (C : Curve) (base : Addr) (s : State) (E : Point C) : Prop :=
  QOk K C base s ∧ HAt K C base s K.Q E

section
variable {K : TCombCfg} {C : Curve} {base : Addr}

theorem PV.of_words {m m' : Mem} {p : Pt}
    (h : ∀ x ∈ [p.x, p.y, p.z], wordsVal m' base x K.L.M.n = wordsVal m base x K.L.M.n) :
    PV K m' base p = PV K m base p := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h
  simp only [PV]; rw [h.1, h.2.1, h.2.2]

theorem PLt.congr {m m' : Mem} {p p' : Pt} (e : PV K m' base p = PV K m base p') (h : PLt K C base m p') :
    PLt K C base m' p := by
  simp only [PV, Prod.mk.injEq] at e
  obtain ⟨ex, ey, ez⟩ := e
  simp only [PLt, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h ⊢
  rw [ex, ey, ez]; exact h

theorem JAt.congr {s t : State} {p p' : Pt} {A : Point C} (e : PV K t.mem base p = PV K s.mem base p')
    (h : JAt K C base s p' A) : JAt K C base t p A := by
  refine ⟨h.1.congr e, ?_⟩
  simp only [PV, Prod.mk.injEq] at e
  obtain ⟨ex, ey, ez⟩ := e
  show InvJ C (toM _ _ _) (toM _ _ _) (toM _ _ _) A
  rw [ex, ey, ez]; exact h.2

theorem HAt.congr {s t : State} {p p' : Pt} {A : Point C} (e : PV K t.mem base p = PV K s.mem base p')
    (h : HAt K C base s p' A) : HAt K C base t p A := by
  refine ⟨h.1.congr e, ?_⟩
  simp only [PV, Prod.mk.injEq] at e
  obtain ⟨ex, ey, ez⟩ := e
  show Rep C (toM _ _ _) (toM _ _ _) (toM _ _ _) A
  rw [ex, ey, ez]; exact h.2

theorem QOk.congr {s t : State} (e : PV K t.mem base K.Q = PV K s.mem base K.Q) (h : QOk K C base s) :
    QOk K C base t := by
  refine ⟨h.1.congr e, ?_⟩
  simp only [PV, Prod.mk.injEq] at e
  show toM _ _ _ = 1
  rw [e.2.2]; exact h.2

theorem QAt.congr {s t : State} {E : Point C} (e : PV K t.mem base K.Q = PV K s.mem base K.Q)
    (h : QAt K C base s E) : QAt K C base t E :=
  ⟨h.1.congr e, h.2.congr e⟩

/-- A homogeneous triple with `Z = 1` is a Jacobian one. -/
theorem QAt.jat {s : State} {E : Point C} (h : QAt K C base s E) : JAt K C base s K.Q E :=
  ⟨h.1.1, InvJ.of_rep01 h.2.2 (.inl h.1.2)⟩

theorem sl_geom (h : Layout K) (hq : K.qBase = Impl.Weierstrass.Point.qAt K.L.M.n) (a b : Sl) :
    (∀ d ∈ [(a.pt K).x, (a.pt K).y, (a.pt K).z], d + 8 * K.L.M.n ≤ 4096) ∧
    (((a.pt K).x + 8 * K.L.M.n ≤ (a.pt K).y ∨ (a.pt K).y + 8 * K.L.M.n ≤ (a.pt K).x) ∧
      ((a.pt K).x + 8 * K.L.M.n ≤ (a.pt K).z ∨ (a.pt K).z + 8 * K.L.M.n ≤ (a.pt K).x) ∧
      ((a.pt K).y + 8 * K.L.M.n ≤ (a.pt K).z ∨ (a.pt K).z + 8 * K.L.M.n ≤ (a.pt K).y)) ∧
    (a ≠ b → ∀ d ∈ [(a.pt K).x, (a.pt K).y, (a.pt K).z], ∀ e ∈ [(b.pt K).x, (b.pt K).y, (b.pt K).z],
      d + 8 * K.L.M.n ≤ e ∨ e + 8 * K.L.M.n ≤ d) := by
  obtain hl := lay_nums h.n3 h.n6
  simp only [Impl.Weierstrass.Point.elemBytes] at hl
  have low := h.low
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at low
  obtain ⟨rx, ry, rz, -, -⟩ := low
  obtain ap := h.apart
  refine ⟨?_, ?_, fun hab => ?_⟩
  · cases a <;> simp only [Sl.pt, TCombCfg.O, TCombCfg.P, TCombCfg.Q, ptAt, hq,
      Impl.Weierstrass.Point.elemBytes, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] <;> omega_using [hl, rx, ry, rz]
  · cases a
    · exact ap
    all_goals (simp only [Sl.pt, TCombCfg.O, TCombCfg.P, TCombCfg.Q, ptAt, hq,
      Impl.Weierstrass.Point.elemBytes]; omega_using [])
  · cases a <;> cases b <;> first
      | exact absurd rfl hab
      | (simp only [Sl.pt, TCombCfg.O, TCombCfg.P, TCombCfg.Q, ptAt, hq,
          Impl.Weierstrass.Point.elemBytes, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq] <;> omega_using [hl, rx, ry, rz])

/-- The ranges of a point lie in `loopWrites`. -/
theorem sl_cover (h : Layout K) (hq : K.qBase = Impl.Weierstrass.Point.qAt K.L.M.n) (a : Sl) :
    ∀ w ∈ [((a.pt K).x, 8 * K.L.M.n), ((a.pt K).y, 8 * K.L.M.n), ((a.pt K).z, 8 * K.L.M.n)],
      ∃ w' ∈ loopWrites K, w'.1 ≤ w.1 ∧ w.1 + w.2 ≤ w'.1 + w'.2 := by
  obtain hl := lay_nums h.n3 h.n6
  simp only [Impl.Weierstrass.Point.elemBytes] at hl
  intro w hw
  cases a
  · simp only [Sl.pt, List.mem_cons, List.not_mem_nil, or_false] at hw
    exact ⟨w, by rcases hw with rfl | rfl | rfl <;> simp [loopWrites], Nat.le_refl _, Nat.le_refl _⟩
  all_goals
    refine ⟨(Impl.Weierstrass.Point.oAt K.L.M.n, 72 * K.L.M.n), by simp [loopWrites], ?_⟩
    simp only [Sl.pt, TCombCfg.O, TCombCfg.P, TCombCfg.Q, ptAt, hq, Impl.Weierstrass.Point.elemBytes,
      List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl <;> dsimp only <;> omega_using [hl]

theorem unch_lw {m₁ m₂ m₃ : Mem} (h₁ : Unch base (loopWrites K) m₁ m₂) (h₂ : Unch base (loopWrites K) m₂ m₃) :
    Unch base (loopWrites K) m₁ m₃ :=
  (h₁.trans h₂).cover fun w hw => ⟨w, by simpa only [List.mem_append, or_self] using hw, Nat.le_refl _,
    Nat.le_refl _⟩

/-- `o = a`, for two of the four points. -/
theorem copy4_ok (h : Layout K) (hq : K.qBase = Impl.Weierstrass.Point.qAt K.L.M.n) {s : State}
    (hs : Scr s base 4096) (o₀ a₀ : Sl) (hoa : o₀.idx ≠ a₀.idx := by decide) :
    WP isa (.block (copyPt K.L.M.n (o₀.pt K) (a₀.pt K))) s fun t =>
      Rest [.r4] s t ∧ Unch base (loopWrites K) s.mem t.mem ∧
      ∀ b : Sl, PV K t.mem base (b.pt K) = PV K s.mem base ((Sl.upd o₀ a₀ b).pt K) := by
  have nw := hs.nowrap
  obtain ⟨io, oo, oa⟩ := sl_geom h hq o₀ a₀
  obtain ⟨ia, -, -⟩ := sl_geom h hq a₀ o₀
  refine WP.mono (copyPt_ok hs (n := K.L.M.n) ?_ oo (oa (Sl.ne hoa))) fun t ⟨tx, ty, tz, kt, ot⟩ =>
    ⟨kt, (Outs.unch ot).cover (sl_cover h hq o₀), fun b => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at io ia ⊢
    exact ⟨io.1, io.2.1, io.2.2, ia.1, ia.2.1, ia.2.2⟩
  rcases Sl.upd_cases o₀ a₀ b with ⟨rfl, e⟩ | ⟨hb, e⟩
  · rw [e]; simp only [PV]; rw [tx, ty, tz]
  · rw [e]
    obtain ⟨ib, -, bo⟩ := sl_geom h hq b o₀
    obtain bo' := bo hb
    refine PV.of_words fun x hx => (Outs.unch ot).wordsVal (fun w hw => ?_) (by
      have := ib x hx; omega_using [this, nw])
    obtain g := bo' x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at g hw
    rcases hw with rfl | rfl | rfl
    · exact g.1
    · exact g.2.1
    · exact g.2.2

end

/-! ## The in-place point functions on the comb's slots -/

theorem enc_ge3 {k : Nat} (hk3 : 3 ≤ k) (hk6 : k ≤ 6) :
    ∀ w ∈ wIdsW, 3 ≤ w → Impl.Weierstrass.Point.pAt k ≤ enc k false w := by
  obtain rfl | rfl | rfl | rfl : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega_using [hk3, hk6]
  all_goals decide

theorem enc_notP {k : Nat} (hk3 : 3 ≤ k) (hk6 : k ≤ 6) :
    ∀ w ∈ wIdsW, (w < 3 ∨ 6 ≤ w) →
      enc k false w + 8 * k ≤ Impl.Weierstrass.Point.pAt k ∨ Impl.Weierstrass.Point.qAt k ≤ enc k false w := by
  obtain rfl | rfl | rfl | rfl : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega_using [hk3, hk6]
  all_goals decide

section
variable {K : TCombCfg} {C : Curve}

theorem eb_O2 (mem : Mem) (base : Addr) :
    Eb K.L.M.n C.p false mem base 2 = toM C.p (2 ^ (64 * K.L.M.n)) (wordsVal mem base K.O.z K.L.M.n) := by
  rw [Eb, enc_2]; rfl

/-- A call of an in-place point function on the comb's slots: `R` and `Q`
kept, `O` kept if `ops` writes no slot of it, `P` if none of `P`, and each
slot it writes of `O` and `P` holding what `ops` computes. -/
theorem callW4_ok (h : Layout K) (hq : K.qBase = Impl.Weierstrass.Point.qAt K.L.M.n) {s : State} {base : Addr}
    (hs : Scr s base 4096) (hf : Far s base 8192) (hm : K.F.m = C.p) (hn : K.F.k = K.L.M.n)
    (hM : VG.Proof.Weierstrass.Arm.Mont.ModOk K.L.M.n C.p) (nm : String) {R : List Nat} {ops : List FOp}
    (hO : OpsOkW R ops) (hlt : ∀ x ∈ R, wordsVal s.mem base (enc K.L.M.n false x) K.L.M.n < C.p) :
    WP isa (opsCall K.F nm ops K.u) s fun t => Rest [.r10, .r0, .r1, .r2, .r3] s t ∧
      Unch base (loopWrites K) s.mem t.mem ∧
      PV K t.mem base K.L.R = PV K s.mem base K.L.R ∧ PV K t.mem base K.Q = PV K s.mem base K.Q ∧
      ((∀ op ∈ ops, 3 ≤ op.out) → PV K t.mem base K.O = PV K s.mem base K.O) ∧
      ((∀ op ∈ ops, op.out < 3 ∨ 6 ≤ op.out) → PV K t.mem base K.P = PV K s.mem base K.P) ∧
      ∀ j < 6, j ∈ validAfter ops R → wordsVal t.mem base (enc K.L.M.n false j) K.L.M.n < C.p ∧
        Eb K.L.M.n C.p false t.mem base j = runOps ops (Eb K.L.M.n C.p false s.mem base) j := by
  have nw := hs.nowrap
  obtain hl := lay_nums h.n3 h.n6
  simp only [Impl.Weierstrass.Point.elemBytes] at hl
  have low := h.low
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at low
  obtain ⟨rx, ry, rz, -, -⟩ := low
  refine WP.mono (opsCallW_ok hm hn hM (ModOk.odd hM) h.n6 nm hO hs hf hlt) fun t ⟨kt, ot, kp, vt⟩ =>
    ⟨kt, ?_, ?_, ?_, fun hw => ?_, fun hw => ?_, vt⟩
  · refine (Outs.unch ot).cover fun w hw => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact ⟨(Impl.Weierstrass.Point.oAt K.L.M.n, 72 * K.L.M.n), by simp [loopWrites], Nat.le_refl _,
        by simp only [Impl.Weierstrass.Point.elemBytes]; omega_using []⟩
    · exact ⟨_, by simp [loopWrites], Nat.le_refl _, Nat.le_refl _⟩
  · refine PV.of_words fun x hx => (Outs.unch ot).wordsVal (fun w hw => ?_) ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hw
      rcases hw with rfl | rfl <;> rcases hx with rfl | rfl | rfl <;>
        exact .inl (by dsimp only; omega_using [hl, rx, ry, rz])
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> omega_using [hl, rx, ry, rz]
  · refine PV.of_words fun x hx => (Outs.unch ot).wordsVal (fun w hw => ?_) ?_
    · simp only [TCombCfg.Q, ptAt, hq, Impl.Weierstrass.Point.elemBytes, List.mem_cons, List.not_mem_nil,
        or_false] at hx hw
      rcases hw with rfl | rfl
      · exact .inr (by dsimp only; rcases hx with rfl | rfl | rfl <;> omega_using [hl])
      · exact .inl (by dsimp only; rcases hx with rfl | rfl | rfl <;> omega_using [hl])
    · simp only [TCombCfg.Q, ptAt, hq, Impl.Weierstrass.Point.elemBytes, List.mem_cons, List.not_mem_nil,
        or_false] at hx
      rcases hx with rfl | rfl | rfl <;> omega_using [hl]
  · refine PV.of_words fun x hx => kp x ?_ fun op hop => ?_
    · simp only [TCombCfg.O, ptAt, Impl.Weierstrass.Point.elemBytes, List.mem_cons, List.not_mem_nil,
        or_false] at hx
      rcases hx with rfl | rfl | rfl <;> omega_using [hl]
    · obtain g := enc_ge3 h.n3 h.n6 op.out (hO.slots op hop).1 (hw op hop)
      simp only [TCombCfg.O, ptAt, Impl.Weierstrass.Point.elemBytes, List.mem_cons, List.not_mem_nil,
        or_false] at hx
      exact .inr (by rcases hx with rfl | rfl | rfl <;> omega_using [hl, g])
  · refine PV.of_words fun x hx => kp x ?_ fun op hop => ?_
    · simp only [TCombCfg.P, ptAt, Impl.Weierstrass.Point.elemBytes, List.mem_cons, List.not_mem_nil,
        or_false] at hx
      rcases hx with rfl | rfl | rfl <;> omega_using [hl]
    · obtain g := enc_notP h.n3 h.n6 op.out (hO.slots op hop).1 (hw op hop)
      simp only [TCombCfg.P, ptAt, Impl.Weierstrass.Point.elemBytes, List.mem_cons, List.not_mem_nil,
        or_false] at hx
      rcases g with g | g
      · exact .inl (by rcases hx with rfl | rfl | rfl <;> omega_using [hl, g])
      · exact .inr (by rcases hx with rfl | rfl | rfl <;> omega_using [hl, g])

end

/-! ## The formulas in place -/

theorem jmaddIP_run {F : Type _} [Lean.Grind.CommRing F] (E : Nat → F) :
    (runOps (jmaddIP sId pId qId) E 3, runOps (jmaddIP sId pId qId) E 4, runOps (jmaddIP sId pId qId) E 5) =
      maddJF (E 3) (E 4) (E 5) (E 6) (E 7) := by
  simp only [jmaddIP, sId, pId, qId, runOps, List.foldl, FOp.run, Fun.update_apply, maddJF, Prod.mk.injEq]
  simp only [Nat.reduceEqDiff, ↓reduceIte]
  refine ⟨?_, ?_, ?_⟩ <;> grind

theorem dblP_run {F : Type _} [Lean.Grind.CommRing F] (E : Nat → F) :
    (runOps (dblJMulT sId pId) E 3, runOps (dblJMulT sId pId) E 4, runOps (dblJMulT sId pId) E 5) =
      dblJF (E 3) (E 4) (E 5) := by
  simp only [dblJMulT, sId, pId, runOps, List.foldl, FOp.run, Fun.update_apply, dblJF, Prod.mk.injEq]
  simp only [Nat.reduceEqDiff, ↓reduceIte]
  refine ⟨?_, ?_, ?_⟩ <;> grind

theorem tohP_run {F : Type _} [Lean.Grind.CommRing F] (E : Nat → F) :
    (runOps (jtohIP sId pId) E 3, runOps (jtohIP sId pId) E 4, runOps (jtohIP sId pId) E 5) =
      (E 3 * E 5, E 4, E 5 * E 5 * E 5) := by
  simp only [jtohIP, sId, pId, runOps, List.foldl, FOp.run, Fun.update_apply, Prod.mk.injEq]
  simp only [Nat.reduceEqDiff, ↓reduceIte]
  refine ⟨?_, ?_, ?_⟩ <;> grind

theorem jmaddP_okW : OpsOkW rIds (jmaddIP sId pId qId) := ⟨by decide, by decide, by decide, by decide⟩
theorem dblP_okW : OpsOkW rIds (dblJMulT sId pId) := ⟨by decide, by decide, by decide, by decide⟩
theorem tohP_okW : OpsOkW rIds (jtohIP sId pId) := ⟨by decide, by decide, by decide, by decide⟩

/-! ## The additions and doublings in place -/

section
variable {K : TCombCfg} {C : Curve} {P : Point C} {tbl : List (List (Nat × Nat))} {st hb : Nat}

theorem pLt_of {mem : Mem} {base : Addr}
    (h : ∀ j, 3 ≤ j → j < 6 → wordsVal mem base (enc K.L.M.n false j) K.L.M.n < C.p) :
    PLt K C base mem K.P := by
  simp only [PLt, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  refine ⟨?_, ?_, ?_⟩
  · have := h 3 (by decide) (by decide); rwa [enc_3] at this
  · have := h 4 (by decide) (by decide); rwa [enc_4] at this
  · have := h 5 (by decide) (by decide); rwa [enc_5] at this

/-- The bounds a call reads, from `P`'s and `Q`'s and the inputs'. -/
theorem bounds8 (h : HConfigR K C P tbl st hb) {s : State} {base T : Addr} {B : Nat}
    (iv : HCurveInputs K C tbl base T B hb st s) (lp : PLt K C base s.mem K.P) (lq : PLt K C base s.mem K.Q) :
    ∀ x ∈ rIds, wordsVal s.mem base (enc K.L.M.n false x) K.L.M.n < C.p :=
  rIds_lt_of false (by
    simpa only [TCombCfg.P, TCombCfg.Q, ptAt, h.qBase, Bool.false_eq_true, ↓reduceIte] using
      callBounds iv lp lq)

end

section
variable {K : TCombCfg} {C : Curve} {P : Point C} {tbl : List (List (Nat × Nat))} {st hb : Nat}

/-- The registers the comb's additions change. -/
abbrev cl : List Reg := [.r4, .r10, .r0, .r1, .r2, .r3]

end

end VG.Proof.Weierstrass.Arm.TCombA
