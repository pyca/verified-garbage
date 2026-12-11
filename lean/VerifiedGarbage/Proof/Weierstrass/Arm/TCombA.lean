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

end

/-! ## A round's combs -/

/-- What the incomplete additions need of the curve: `a = -3` (for the
Jacobian addition and doubling), `G` of odd prime order `n`, and the combs
below the top below `n`. -/
structure HSafe (C : Curve) (J w st : Nat) : Prop where
  am3 : AM3 C
  nG : mul C.n (G C) = .infinity
  n0 : 0 < C.n
  cop : ∀ m, 0 < m → m < C.n → Nat.gcd m C.n = 1
  odd : C.n % 2 = 1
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
    (hodd : C.n % 2 = 1) {J w st : Nat} (hb : 2 ^ ((J - 1) * w * st) ≤ C.n) : HSafe C J w st :=
  ⟨ha, nG_of hC hP h2 hn, Nat.lt_of_lt_of_le (by decide) hp.1, fun m h0 h1 => by
    rcases hp.2 _ (Nat.gcd_dvd_right m C.n) with h | h
    · exact h
    · have : C.n ∣ m := h ▸ Nat.gcd_dvd_left m C.n
      exact absurd (Nat.le_of_dvd h0 this) (Nat.not_le.mpr h1), hodd, hb⟩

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

theorem ABase.next (h : HConfig K C P tbl st hb) {base T : Addr} {B : Nat} {s₀ s t : State} {j j' : Nat}
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 4096⟩)
    (I : ABase K C tbl base T B hb st s₀ j s) (k : Rest powClob s t)
    (U : Unch base (loopWrites K) s.mem t.mem)
    (g : t.gpr .r11 = BitVec.ofNat 32 j') (sy : t.syms = s.syms) : ABase K C tbl base T B hb st s₀ j' t :=
  ⟨h.keep I.inp hd k (by decide) U sy, g, I.keep.trans k,
    (I.unch.trans (U.cover h.layout.loop_cover)).cover fun w hw => ⟨w, by
      simpa only [List.mem_append, or_self] using hw, Nat.le_refl _, Nat.le_refl _⟩⟩

end

section
variable {K : TCombCfg} {C : Curve} {P : Point C} {tbl : List (List (Nat × Nat))} {st hb : Nat}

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

private theorem b3_ne {f : CombForm} (h : f ≠ .m3) (b : Nat) : f.b3 b = 3 * b := by
  cases f
  · rfl
  · exact absurd rfl h
  · rfl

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

/-- What the point functions write lies in `loopWrites`. -/
theorem outs_lw {m m' : Mem}
    (ot : Outs base [(Impl.Weierstrass.Point.oAt K.L.M.n, 3 * Impl.Weierstrass.Point.elemBytes K.L.M.n),
      (Impl.Weierstrass.Point.ownAt K.L.M.n, 4096 - Impl.Weierstrass.Point.ownAt K.L.M.n)] m m') :
    Unch base (loopWrites K) m m' := by
  refine (Outs.unch ot).cover fun w hw => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · exact ⟨(Impl.Weierstrass.Point.oAt K.L.M.n, 72 * K.L.M.n), by simp [loopWrites], Nat.le_refl _,
      by simp only [Impl.Weierstrass.Point.elemBytes]; omega_using []⟩
  · exact ⟨_, by simp [loopWrites], Nat.le_refl _, Nat.le_refl _⟩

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

theorem eb_O0 (mem : Mem) (base : Addr) :
    Eb K.L.M.n C.p false mem base 0 = toM C.p (2 ^ (64 * K.L.M.n)) (wordsVal mem base K.O.x K.L.M.n) := by
  rw [Eb, enc_0]; rfl
theorem eb_O1 (mem : Mem) (base : Addr) :
    Eb K.L.M.n C.p false mem base 1 = toM C.p (2 ^ (64 * K.L.M.n)) (wordsVal mem base K.O.y K.L.M.n) := by
  rw [Eb, enc_1]; rfl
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

theorem jmaddIPo_run {F : Type _} [Lean.Grind.CommRing F] (E : Nat → F) :
    (runOps (jmaddIP sId oId qId) E 0, runOps (jmaddIP sId oId qId) E 1, runOps (jmaddIP sId oId qId) E 2) =
      maddJF (E 0) (E 1) (E 2) (E 6) (E 7) := by
  simp only [jmaddIP, sId, oId, qId, runOps, List.foldl, FOp.run, Fun.update_apply, maddJF, Prod.mk.injEq]
  simp only [Nat.reduceEqDiff, ↓reduceIte]
  refine ⟨?_, ?_, ?_⟩ <;> grind

theorem dblP_run {F : Type _} [Lean.Grind.CommRing F] (E : Nat → F) :
    (runOps (dblJMulT sId pId) E 3, runOps (dblJMulT sId pId) E 4, runOps (dblJMulT sId pId) E 5) =
      dblJF (E 3) (E 4) (E 5) := by
  simp only [dblJMulT, sId, pId, runOps, List.foldl, FOp.run, Fun.update_apply, dblJF, Prod.mk.injEq]
  simp only [Nat.reduceEqDiff, ↓reduceIte]
  refine ⟨?_, ?_, ?_⟩ <;> grind

theorem dblO_run {F : Type _} [Lean.Grind.CommRing F] (E : Nat → F) :
    (runOps (dblJMulT sId oId) E 0, runOps (dblJMulT sId oId) E 1, runOps (dblJMulT sId oId) E 2) =
      dblJF (E 0) (E 1) (E 2) := by
  simp only [dblJMulT, sId, oId, runOps, List.foldl, FOp.run, Fun.update_apply, dblJF, Prod.mk.injEq]
  simp only [Nat.reduceEqDiff, ↓reduceIte]
  refine ⟨?_, ?_, ?_⟩ <;> grind

theorem tohP_run {F : Type _} [Lean.Grind.CommRing F] (E : Nat → F) :
    (runOps (jtohIP sId pId) E 3, runOps (jtohIP sId pId) E 4, runOps (jtohIP sId pId) E 5) =
      (E 3 * E 5, E 4, E 5 * E 5 * E 5) := by
  simp only [jtohIP, sId, pId, runOps, List.foldl, FOp.run, Fun.update_apply, Prod.mk.injEq]
  simp only [Nat.reduceEqDiff, ↓reduceIte]
  refine ⟨?_, ?_, ?_⟩ <;> grind

theorem tohO_run {F : Type _} [Lean.Grind.CommRing F] (E : Nat → F) :
    (runOps (jtohIP sId oId) E 0, runOps (jtohIP sId oId) E 1, runOps (jtohIP sId oId) E 2) =
      (E 0 * E 2, E 1, E 2 * E 2 * E 2) := by
  simp only [jtohIP, sId, oId, runOps, List.foldl, FOp.run, Fun.update_apply, Prod.mk.injEq]
  simp only [Nat.reduceEqDiff, ↓reduceIte]
  refine ⟨?_, ?_, ?_⟩ <;> grind

theorem jmaddP_okW : OpsOkW rIds (jmaddIP sId pId qId) := ⟨by decide, by decide, by decide, by decide⟩
theorem jmaddO_okW : OpsOkW rIdsW (jmaddIP sId oId qId) := ⟨by decide, by decide, by decide, by decide⟩
theorem dblP_okW : OpsOkW rIds (dblJMulT sId pId) := ⟨by decide, by decide, by decide, by decide⟩
theorem dblO_okW : OpsOkW rIdsW (dblJMulT sId oId) := ⟨by decide, by decide, by decide, by decide⟩
theorem tohP_okW : OpsOkW rIds (jtohIP sId pId) := ⟨by decide, by decide, by decide, by decide⟩
theorem tohO_okW : OpsOkW rIdsW (jtohIP sId oId) := ⟨by decide, by decide, by decide, by decide⟩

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

theorem oLt_of {mem : Mem} {base : Addr}
    (h : ∀ j, j < 3 → wordsVal mem base (enc K.L.M.n false j) K.L.M.n < C.p) :
    PLt K C base mem K.O := by
  simp only [PLt, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  refine ⟨?_, ?_, ?_⟩
  · have := h 0 (by decide); rwa [enc_0] at this
  · have := h 1 (by decide); rwa [enc_1] at this
  · have := h 2 (by decide); rwa [enc_2] at this

/-- The bounds a call reads, from `P`'s and `Q`'s and the inputs'. -/
theorem bounds8 (h : HConfig K C P tbl st hb) {s : State} {base T : Addr} {B : Nat}
    (iv : HCurveInputs K C tbl base T B hb st s) (lp : PLt K C base s.mem K.P) (lq : PLt K C base s.mem K.Q) :
    ∀ x ∈ rIds, wordsVal s.mem base (enc K.L.M.n false x) K.L.M.n < C.p :=
  rIds_lt_of false (by
    simpa only [TCombCfg.P, TCombCfg.Q, ptAt, h.qBase, Bool.false_eq_true, ↓reduceIte] using
      callBounds iv lp lq)

/-- ... and `O`'s. -/
theorem bounds11 (h : HConfig K C P tbl st hb) {s : State} {base T : Addr} {B : Nat}
    (iv : HCurveInputs K C tbl base T B hb st s) (lo : PLt K C base s.mem K.O) (lp : PLt K C base s.mem K.P)
    (lq : PLt K C base s.mem K.Q) :
    ∀ x ∈ rIdsW, wordsVal s.mem base (enc K.L.M.n false x) K.L.M.n < C.p := by
  intro x hx
  obtain h8 := bounds8 h iv lp lq
  simp only [PLt, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at lo
  by_cases h3 : x < 3
  · obtain rfl | rfl | rfl : x = 0 ∨ x = 1 ∨ x = 2 := by omega_using [h3]
    · rw [enc_0]; exact lo.1
    · rw [enc_1]; exact lo.2.1
    · rw [enc_2]; exact lo.2.2
  · exact h8 x (by
      simp only [rIdsW, rIds, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
      omega_using [hx, h3])

/-- `P = P + Q` in place by the incomplete Jacobian mixed addition, for `P`
neither `O` nor the entry. -/
theorem jmaddP_ok (h : HConfig K C P tbl st hb) (hC : Law C) (ha3 : AM3 C) {s : State} {base T : Addr}
    {B : Nat} (iv : HCurveInputs K C tbl base T B hb st s) {A E : Point C}
    (hA : onCurve C A = true) (hE : onCurve C E = true)
    (jp : JAt K C base s K.P A) (qa : QAt K C base s E) (hA0 : A ≠ .infinity) (hne : A ≠ E) :
    WP isa (opsCall K.F "jmadd" (jmaddIP sId pId qId) K.u) s fun t => Rest [.r10, .r0, .r1, .r2, .r3] s t ∧
      Unch base (loopWrites K) s.mem t.mem ∧
      PV K t.mem base K.L.R = PV K s.mem base K.L.R ∧ PV K t.mem base K.Q = PV K s.mem base K.Q ∧
      PV K t.mem base K.O = PV K s.mem base K.O ∧ JAt K C base t K.P (Spec.Weierstrass.add A E) := by
  refine WP.mono (callW4_ok h.layout h.qBase iv.scr iv.far h.fieldM h.fieldK h.modulus "jmadd" jmaddP_okW
    (bounds8 h iv jp.1 qa.1.1)) fun t ⟨kt, ut, rt, qt, ot, _, vt⟩ =>
      ⟨kt, ut, rt, qt, ot (by decide), pLt_of fun j h1 h2 => (vt j h2 (by
        simp only [jmaddIP, sId, pId, qId, validAfter, FOp.out, rIds, List.mem_cons, List.not_mem_nil, or_false]; omega_using [h1, h2])).1, ?_⟩
  obtain e3 := (vt 3 (by decide) (by decide)).2
  obtain e4 := (vt 4 (by decide) (by decide)).2
  obtain e5 := (vt 5 (by decide) (by decide)).2
  obtain r := jmaddIP_run (Eb K.L.M.n C.p false s.mem base)
  rw [Prod.mk.injEq, Prod.mk.injEq] at r
  rw [eb_P0, r.1] at e3
  rw [eb_P1, r.2.1] at e4
  rw [eb_P2, r.2.2] at e5
  show InvJ C (toM _ _ _) (toM _ _ _) (toM _ _ _) _
  rw [e3, e4, e5, eb_P0, eb_P1, eb_P2, eb_Q0 h.qBase, eb_Q1 h.qBase]
  obtain eE := entry_affine hC qa.2.2 qa.1.2
  subst eE
  exact InvJ.madd hC ha3 hA hE jp.2 (invJ_z_ne jp.2 hA0) hne

/-- `O = O + Q` in place by the incomplete Jacobian mixed addition. -/
theorem jmaddO_ok (h : HConfig K C P tbl st hb) (hC : Law C) (ha3 : AM3 C) {s : State} {base T : Addr}
    {B : Nat} (iv : HCurveInputs K C tbl base T B hb st s) {A E : Point C}
    (hA : onCurve C A = true) (hE : onCurve C E = true)
    (jo : JAt K C base s K.O A) (lp : PLt K C base s.mem K.P) (qa : QAt K C base s E)
    (hA0 : A ≠ .infinity) (hne : A ≠ E) :
    WP isa (opsCall K.F "jmadd_o" (jmaddIP sId oId qId) K.u) s fun t => Rest [.r10, .r0, .r1, .r2, .r3] s t ∧
      Unch base (loopWrites K) s.mem t.mem ∧
      PV K t.mem base K.L.R = PV K s.mem base K.L.R ∧ PV K t.mem base K.Q = PV K s.mem base K.Q ∧
      PV K t.mem base K.P = PV K s.mem base K.P ∧ JAt K C base t K.O (Spec.Weierstrass.add A E) := by
  refine WP.mono (callW4_ok h.layout h.qBase iv.scr iv.far h.fieldM h.fieldK h.modulus "jmadd_o" jmaddO_okW
    (bounds11 h iv jo.1 lp qa.1.1)) fun t ⟨kt, ut, rt, qt, _, pt, vt⟩ =>
      ⟨kt, ut, rt, qt, pt (by decide), oLt_of fun j h2 => (vt j (by omega_using [h2]) (by
        simp only [jmaddIP, sId, oId, qId, validAfter, FOp.out, rIdsW, List.mem_cons, List.not_mem_nil, or_false]; omega_using [h2])).1, ?_⟩
  obtain e0 := (vt 0 (by decide) (by decide)).2
  obtain e1 := (vt 1 (by decide) (by decide)).2
  obtain e2 := (vt 2 (by decide) (by decide)).2
  obtain r := jmaddIPo_run (Eb K.L.M.n C.p false s.mem base)
  rw [Prod.mk.injEq, Prod.mk.injEq] at r
  rw [eb_O0, r.1] at e0
  rw [eb_O1, r.2.1] at e1
  rw [eb_O2, r.2.2] at e2
  show InvJ C (toM _ _ _) (toM _ _ _) (toM _ _ _) _
  rw [e0, e1, e2, eb_O0, eb_O1, eb_O2, eb_Q0 h.qBase, eb_Q1 h.qBase]
  obtain eE := entry_affine hC qa.2.2 qa.1.2
  subst eE
  exact InvJ.madd hC ha3 hA hE jo.2 (invJ_z_ne jo.2 hA0) hne

/-- `P = 2 P` in place. -/
theorem dblP_ok (h : HConfig K C P tbl st hb) (hC : Law C) (ha3 : AM3 C) {s : State} {base T : Addr}
    {B : Nat} (iv : HCurveInputs K C tbl base T B hb st s) {A : Point C} (hA : onCurve C A = true)
    (jp : JAt K C base s K.P A) (lq : PLt K C base s.mem K.Q) :
    WP isa (opsCall K.F "jdbl" (dblJMulT sId pId) K.u) s fun t => Rest [.r10, .r0, .r1, .r2, .r3] s t ∧
      Unch base (loopWrites K) s.mem t.mem ∧
      PV K t.mem base K.L.R = PV K s.mem base K.L.R ∧ PV K t.mem base K.Q = PV K s.mem base K.Q ∧
      PV K t.mem base K.O = PV K s.mem base K.O ∧ JAt K C base t K.P (Spec.Weierstrass.add A A) := by
  refine WP.mono (callW4_ok h.layout h.qBase iv.scr iv.far h.fieldM h.fieldK h.modulus "jdbl" dblP_okW
    (bounds8 h iv jp.1 lq)) fun t ⟨kt, ut, rt, qt, ot, _, vt⟩ =>
      ⟨kt, ut, rt, qt, ot (by decide), pLt_of fun j h1 h2 => (vt j h2 (by
        simp only [dblJMulT, sId, pId, validAfter, FOp.out, rIds, List.mem_cons, List.not_mem_nil, or_false]; omega_using [h1, h2])).1, ?_⟩
  obtain e3 := (vt 3 (by decide) (by decide)).2
  obtain e4 := (vt 4 (by decide) (by decide)).2
  obtain e5 := (vt 5 (by decide) (by decide)).2
  obtain r := dblP_run (Eb K.L.M.n C.p false s.mem base)
  show InvJ C (toM _ _ _) (toM _ _ _) (toM _ _ _) _
  rw [← eb_P0, ← eb_P1, ← eb_P2, e3, e4, e5]
  refine InvJ.dbl' hC ha3 hA ?_ r
  rw [eb_P0, eb_P1, eb_P2]
  exact jp.2

/-- `O = 2 O` in place. -/
theorem dblO_ok (h : HConfig K C P tbl st hb) (hC : Law C) (ha3 : AM3 C) {s : State} {base T : Addr}
    {B : Nat} (iv : HCurveInputs K C tbl base T B hb st s) {A : Point C} (hA : onCurve C A = true)
    (jo : JAt K C base s K.O A) (lp : PLt K C base s.mem K.P) (lq : PLt K C base s.mem K.Q) :
    WP isa (opsCall K.F "jdbl_o" (dblJMulT sId oId) K.u) s fun t => Rest [.r10, .r0, .r1, .r2, .r3] s t ∧
      Unch base (loopWrites K) s.mem t.mem ∧
      PV K t.mem base K.L.R = PV K s.mem base K.L.R ∧ PV K t.mem base K.Q = PV K s.mem base K.Q ∧
      PV K t.mem base K.P = PV K s.mem base K.P ∧ JAt K C base t K.O (Spec.Weierstrass.add A A) := by
  refine WP.mono (callW4_ok h.layout h.qBase iv.scr iv.far h.fieldM h.fieldK h.modulus "jdbl_o" dblO_okW
    (bounds11 h iv jo.1 lp lq)) fun t ⟨kt, ut, rt, qt, _, pt, vt⟩ =>
      ⟨kt, ut, rt, qt, pt (by decide), oLt_of fun j h2 => (vt j (by omega_using [h2]) (by
        simp only [dblJMulT, sId, oId, validAfter, FOp.out, rIdsW, List.mem_cons, List.not_mem_nil, or_false]; omega_using [h2])).1, ?_⟩
  obtain e0 := (vt 0 (by decide) (by decide)).2
  obtain e1 := (vt 1 (by decide) (by decide)).2
  obtain e2 := (vt 2 (by decide) (by decide)).2
  obtain r := dblO_run (Eb K.L.M.n C.p false s.mem base)
  show InvJ C (toM _ _ _) (toM _ _ _) (toM _ _ _) _
  rw [← eb_O0, ← eb_O1, ← eb_O2, e0, e1, e2]
  refine InvJ.dbl' hC ha3 hA ?_ r
  rw [eb_O0, eb_O1, eb_O2]
  exact jo.2

/-- `P` to homogeneous coordinates in place, for `P` not `O`. -/
theorem tohP_ok (h : HConfig K C P tbl st hb) {s : State} {base T : Addr} {B : Nat}
    (iv : HCurveInputs K C tbl base T B hb st s) {A : Point C}
    (jp : JAt K C base s K.P A) (lq : PLt K C base s.mem K.Q) (hA0 : A ≠ .infinity) :
    WP isa (opsCall K.F "jtoh" (jtohIP sId pId) K.u) s fun t => Rest [.r10, .r0, .r1, .r2, .r3] s t ∧
      Unch base (loopWrites K) s.mem t.mem ∧
      PV K t.mem base K.L.R = PV K s.mem base K.L.R ∧ PV K t.mem base K.Q = PV K s.mem base K.Q ∧
      PV K t.mem base K.O = PV K s.mem base K.O ∧ HAt K C base t K.P A := by
  refine WP.mono (callW4_ok h.layout h.qBase iv.scr iv.far h.fieldM h.fieldK h.modulus "jtoh" tohP_okW
    (bounds8 h iv jp.1 lq)) fun t ⟨kt, ut, rt, qt, ot, _, vt⟩ =>
      ⟨kt, ut, rt, qt, ot (by decide), pLt_of fun j h1 h2 => (vt j h2 (by
        simp only [jtohIP, sId, pId, validAfter, FOp.out, rIds, List.mem_cons, List.not_mem_nil, or_false]; omega_using [h1, h2])).1, ?_⟩
  obtain e3 := (vt 3 (by decide) (by decide)).2
  obtain e4 := (vt 4 (by decide) (by decide)).2
  obtain e5 := (vt 5 (by decide) (by decide)).2
  obtain r := tohP_run (Eb K.L.M.n C.p false s.mem base)
  rw [Prod.mk.injEq, Prod.mk.injEq] at r
  show Rep C (toM _ _ _) (toM _ _ _) (toM _ _ _) _
  rw [← eb_P0, ← eb_P1, ← eb_P2, e3, e4, e5, r.1, r.2.1, r.2.2, eb_P0, eb_P1, eb_P2]
  exact invJ_rep jp.2 hA0

/-- `O` to homogeneous coordinates in place, for `O` not `O`. -/
theorem tohO_ok (h : HConfig K C P tbl st hb) {s : State} {base T : Addr} {B : Nat}
    (iv : HCurveInputs K C tbl base T B hb st s) {A : Point C}
    (jo : JAt K C base s K.O A) (lp : PLt K C base s.mem K.P) (lq : PLt K C base s.mem K.Q)
    (hA0 : A ≠ .infinity) :
    WP isa (opsCall K.F "jtoh_o" (jtohIP sId oId) K.u) s fun t => Rest [.r10, .r0, .r1, .r2, .r3] s t ∧
      Unch base (loopWrites K) s.mem t.mem ∧
      PV K t.mem base K.L.R = PV K s.mem base K.L.R ∧ PV K t.mem base K.Q = PV K s.mem base K.Q ∧
      PV K t.mem base K.P = PV K s.mem base K.P ∧ HAt K C base t K.O A := by
  refine WP.mono (callW4_ok h.layout h.qBase iv.scr iv.far h.fieldM h.fieldK h.modulus "jtoh_o" tohO_okW
    (bounds11 h iv jo.1 lp lq)) fun t ⟨kt, ut, rt, qt, _, pt, vt⟩ =>
      ⟨kt, ut, rt, qt, pt (by decide), oLt_of fun j h2 => (vt j (by omega_using [h2]) (by
        simp only [jtohIP, sId, oId, validAfter, FOp.out, rIdsW, List.mem_cons, List.not_mem_nil, or_false]; omega_using [h2])).1, ?_⟩
  obtain e0 := (vt 0 (by decide) (by decide)).2
  obtain e1 := (vt 1 (by decide) (by decide)).2
  obtain e2 := (vt 2 (by decide) (by decide)).2
  obtain r := tohO_run (Eb K.L.M.n C.p false s.mem base)
  rw [Prod.mk.injEq, Prod.mk.injEq] at r
  show Rep C (toM _ _ _) (toM _ _ _) (toM _ _ _) _
  rw [← eb_O0, ← eb_O1, ← eb_O2, e0, e1, e2, r.1, r.2.1, r.2.2, eb_O0, eb_O1, eb_O2]
  exact invJ_rep jo.2 hA0

end

section
variable {K : TCombCfg} {C : Curve} {P : Point C} {tbl : List (List (Nat × Nat))} {st hb : Nat}

/-- The registers the comb's additions change. -/
abbrev cl : List Reg := [.r4, .r10, .r0, .r1, .r2, .r3]

/-- `dblB`: `P = 2 P` and `O = 2 O`, in place. -/
theorem dblB_ok (h : HConfig K C P tbl st hb) (hC : Law C) (ha3 : AM3 C) {s : State} {base T : Addr} {B : Nat}
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 4096⟩)
    (iv : HCurveInputs K C tbl base T B hb st s) {A Tp : Point C}
    (hA : onCurve C A = true) (hT : onCurve C Tp = true)
    (jp : JAt K C base s K.P A) (jo : JAt K C base s K.O Tp) (lq : PLt K C base s.mem K.Q) :
    WP isa K.dblB s fun t => Rest cl s t ∧ Unch base (loopWrites K) s.mem t.mem ∧
      JAt K C base t K.P (Spec.Weierstrass.add A A) ∧ JAt K C base t K.O (Spec.Weierstrass.add Tp Tp) := by
  apply WP.of_syms
  unfold TCombCfg.dblB
  refine WP.seq (WP.mono_syms (dblP_ok h hC ha3 iv hA jp lq) fun u ⟨ku, uu, _, qu, ou, pu⟩ syu => ?_)
  obtain iu := h.keep iv hd ku (by decide) uu syu
  refine WP.mono (dblO_ok h hC ha3 iu hT (jo.congr ou) pu.1 (lq.congr qu)) fun t ⟨kt, ut, _, _, pt, ot⟩ _ =>
    ⟨(ku.mono (by simp)).trans (kt.mono (by simp)), unch_lw uu ut, pu.congr pt, ot⟩

/-- `sumB`: `R = P + O`, both Jacobian and neither `O`, by the complete
addition. -/
theorem sumB_ok (h : HConfig K C P tbl st hb) (hC : Law C) {s : State} {base T : Addr} {B : Nat}
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 4096⟩)
    (iv : HCurveInputs K C tbl base T B hb st s) {A Tp : Point C}
    (hA : onCurve C A = true) (hT : onCurve C Tp = true)
    (jp : JAt K C base s K.P A) (jo : JAt K C base s K.O Tp) (lq : PLt K C base s.mem K.Q)
    (hA0 : A ≠ .infinity) (hT0 : Tp ≠ .infinity) :
    WP isa (K.sumB (CombForm.ofA C.p C.a)) s fun t => Rest cl s t ∧ Unch base (loopWrites K) s.mem t.mem ∧
      HAt K C base t K.L.R (Spec.Weierstrass.add A Tp) := by
  apply WP.of_syms
  unfold TCombCfg.sumB
  refine WP.seq (WP.mono_syms (tohP_ok h iv jp lq hA0) fun v₁ ⟨k₁, u₁, _, q₁, o₁, p₁⟩ sy₁ => ?_)
  obtain i₁ := h.keep iv hd k₁ (by decide) u₁ sy₁
  refine WP.seq (WP.mono_syms (tohO_ok h i₁ (jo.congr o₁) p₁.1 (lq.congr q₁) hT0)
    fun v₂ ⟨k₂, u₂, _, _, p₂, o₂⟩ sy₂ => ?_)
  obtain i₂ := h.keep i₁ hd k₂ (by decide) u₂ sy₂
  refine WP.seq (WP.mono_syms (copy4_ok h.layout h.qBase i₂.scr .q .o) fun v₃ ⟨k₃, u₃, c₃⟩ sy₃ => ?_)
  obtain i₃ := h.keep i₂ hd k₃ (by decide) u₃ sy₃
  obtain hp₃ : HAt K C base v₃ K.P A := (p₁.congr p₂).congr (c₃ .p)
  obtain hq₃ : HAt K C base v₃ K.Q Tp := o₂.congr (c₃ .q)
  refine WP.seq (WP.mono_syms (formP_ok hC (formOk_ofA C) false h.layout h.qBase i₃.scr i₃.far h.fieldM
    h.fieldK h.modulus (callBounds i₃ hp₃.1 hq₃.1) hA hT (coeffA_val h i₃) (coeffB_val h i₃)
    (fun e => absurd e (by decide)) hp₃.2 hq₃.2) fun v₅ ⟨k₅, u₅, l₅, r₅⟩ _ => ?_)
  refine WP.mono (copy4_ok h.layout h.qBase (i₃.scr.of_rest k₅ (by decide)) .r .o) fun t ⟨kt, ut, ct⟩ _ =>
    ⟨(k₁.mono (by simp)).trans ((k₂.mono (by simp)).trans ((k₃.mono (by simp)).trans
      ((k₅.mono (by simp)).trans (kt.mono (by simp))))),
      unch_lw (unch_lw (unch_lw (unch_lw u₁ u₂) u₃) (outs_lw u₅)) ut,
      HAt.congr (p' := K.O) (ct .r) ⟨l₅, r₅⟩⟩

end

/-! ## A comb's step -/

/-- `[a]P ≠ -[d]P` gives `[a + d]P ≠ O`. -/
theorem zmul_add_ne_inf {C : Curve} (hC : Law C) {P : Point C} (hP : onCurve C P = true) {a d : Int}
    (h : zmul a P ≠ negPt (zmul d P)) : zmul (a + d) P ≠ .infinity := fun h0 => h (by
  rw [show a = (a + d) + -d by omega_using [], ← hC.add_zmul hP, h0, infinity_add', zmul_neg])

section
variable {K : TCombCfg} {C : Curve} {P : Point C} {tbl : List (List (Nat × Nat))} {st hb : Nat}

/-- Before comb `c` of round `i`: `P` holds the one accumulator
`[2 hAccJ (i + 1) + hPre i c]P` (once there is one: from round `st - 1`'s
comb `1`), `O` the tops' `[2 hAccT (i + 1)]P` (below round `st - 1`), and
after round `i`'s top comb `[2 hAccT (i + 1) + hDig (J - 1) i]P`; `Q` an
affine entry after comb `0`. -/
def BInv (K : TCombCfg) (C : Curve) (P : Point C) (tbl : List (List (Nat × Nat))) (base T : Addr)
    (B hb st : Nat) (s₀ : State) (i c : Nat) (s : State) : Prop :=
  ABase K C tbl base T B hb st s₀ (TCombCfg.hctr c i) s ∧
  ((1 ≤ c ∨ i + 1 < st) → JAt K C base s K.P
    (zmul (2 * hAccJ B K.w st K.J (i + 1) + hPre B K.w st i (min c (K.J - 1))) P)) ∧
  ((i + 1 < st ∨ c = K.J) → JAt K C base s K.O
    (zmul (2 * hAccT B K.w st K.J (i + 1) + (if c = K.J then hDig B K.w st (K.J - 1) i else 0)) P)) ∧
  (1 ≤ c → QOk K C base s)

/-- The top comb: `O` is loaded with the entry in round `st - 1`, and else
the entry added to it in place. -/
theorem topB_ok (h : HConfig K C P tbl st hb) (hC : Law C) (hS : HSafe C K.J K.w st) {w : State}
    {base T : Addr} {B i : Nat} (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 4096⟩)
    (hi : i < st) (iw : HCurveInputs K C tbl base T B hb st w)
    (gw : w.gpr .r11 = BitVec.ofNat 32 (TCombCfg.hctr (K.J - 1) i))
    (qa : QAt K C base w (zmul (hDig B K.w st (K.J - 1) i) P)) (lp : PLt K C base w.mem K.P)
    (jo : i + 1 < st → JAt K C base w K.O (zmul (2 * hAccT B K.w st K.J (i + 1)) P)) :
    WP isa (.seq (.block (hIs (K.J - 1) (st - 1))) (.ite .eq (.block (copyPt K.L.M.n K.O K.Q))
      (opsCall K.F "jmadd_o" (jmaddIP sId oId qId) K.u))) w
      fun a => Rest cl w a ∧ Unch base (loopWrites K) w.mem a.mem ∧
        PV K a.mem base K.P = PV K w.mem base K.P ∧ PV K a.mem base K.Q = PV K w.mem base K.Q ∧
        JAt K C base a K.O (zmul (2 * hAccT B K.w st K.J (i + 1) + hDig B K.w st (K.J - 1) i) P) := by
  have hJ8 := h.J8
  have hs10 := h.st10
  obtain hP := h.hamb.onP
  refine WP.seq (WP.mono_syms (hIs_ok h.encRound h.encLast (by unfold TCombCfg.hctr; omega_using [hJ8, hs10, hi])
    (by unfold TCombCfg.hctr; omega_using [hJ8, hs10, hi]) gw) fun w₂ ⟨z₂, k₂⟩ sy₂ => ?_)
  obtain m₂ : w₂.mem = w.mem := k₂.mem
  obtain iw₂ := h.keep iw hd k₂.keep (by decide) (by rw [m₂]; exact Unch.refl _ _ _) sy₂
  obtain e₂ : ∀ p, PV K w₂.mem base p = PV K w.mem base p := fun p => by rw [m₂]
  obtain back : ∀ a : State, Rest cl w₂ a → Unch base (loopWrites K) w₂.mem a.mem →
      Rest cl w a ∧ Unch base (loopWrites K) w.mem a.mem := fun a ka ua =>
    ⟨(k₂.keep.mono (by simp)).trans ka, by rw [← m₂]; exact ua⟩
  by_cases hl : i = st - 1
  · apply WP.ite true (by change some w₂.z = some true; rw [z₂, decide_eq_true (by rw [hl])])
    · intro _
      refine WP.mono (copy4_ok h.layout h.qBase iw₂.scr .o .q) fun a ⟨ka, ua, ca⟩ =>
        ⟨(back a (ka.mono (by simp)) ua).1, (back a (ka.mono (by simp)) ua).2, (ca .p).trans (e₂ _),
          (ca .q).trans (e₂ _), ?_⟩
      rw [show i + 1 = st by omega_using [hl, hi], hAccT_top, Int.mul_zero, Int.zero_add]
      exact (qa.congr (e₂ _)).jat.congr (ca .o)
    · intro e; cases e
  · apply WP.ite false (by
      change some w₂.z = some false
      rw [z₂, decide_eq_false fun e => hl (by unfold TCombCfg.hctr at e; omega_using [e, hJ8])])
    · intro e; cases e
    · intro _
      have hi1 : i + 1 < st := by omega_using [hl, hi]
      have hJ2 := h.J2
      obtain ⟨hne, -, hT0⟩ := hamb_top_ne hC hP h.hamb.dbl hS.nG hS.n0 hS.cop hS.odd (t := K.w) (s := st)
        (nc := K.J) h.st1 (by have := h.w2; omega_using [this])
        (Nat.le_trans (Nat.pow_le_pow_right (by decide) (by
          rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ (by omega_using [hJ2]))) hS.bound) hi B
      refine WP.mono (jmaddO_ok h hC hS.am3 iw₂ (hC.onCurve_zmul hP _) (hC.onCurve_zmul hP _)
        ((jo hi1).congr (e₂ _)) (lp.congr (e₂ _)) (qa.congr (e₂ _)) (hT0 hi1) hne)
        fun a ⟨ka, ua, _, qa', pa, ra⟩ =>
        ⟨(back a (ka.mono (by simp)) ua).1, (back a (ka.mono (by simp)) ua).2, pa.trans (e₂ _),
          qa'.trans (e₂ _), ?_⟩
      rw [← hC.add_zmul hP]; exact ra

/-- A comb below the top: `P` is loaded with the entry at round `st - 1`'s
comb `0`, and else the entry added to it in place. -/
theorem lowB_ok (h : HConfig K C P tbl st hb) (hC : Law C) (hS : HSafe C K.J K.w st) {w : State}
    {base T : Addr} {B i c : Nat} (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 4096⟩)
    (hi : i < st) (hc : c + 1 < K.J) (iw : HCurveInputs K C tbl base T B hb st w)
    (gw : w.gpr .r11 = BitVec.ofNat 32 (TCombCfg.hctr c i))
    (qa : QAt K C base w (zmul (hDig B K.w st c i) P))
    (jp : (1 ≤ c ∨ i + 1 < st) →
      JAt K C base w K.P (zmul (2 * hAccJ B K.w st K.J (i + 1) + hPre B K.w st i c) P)) :
    WP isa (.seq (.block (hIs 0 (st - 1))) (.ite .eq (.block (copyPt K.L.M.n K.P K.Q))
      (opsCall K.F "jmadd" (jmaddIP sId pId qId) K.u))) w
      fun a => Rest cl w a ∧ Unch base (loopWrites K) w.mem a.mem ∧
        PV K a.mem base K.O = PV K w.mem base K.O ∧ PV K a.mem base K.Q = PV K w.mem base K.Q ∧
        JAt K C base a K.P (zmul (2 * hAccJ B K.w st K.J (i + 1) + hPre B K.w st i (c + 1)) P) := by
  have hJ8 := h.J8
  have hs10 := h.st10
  obtain hP := h.hamb.onP
  refine WP.seq (WP.mono_syms (hIs_ok (c := 0) h.encRound (by decide)
    (by unfold TCombCfg.hctr; omega_using [hJ8, hs10, hi, hc]) (by unfold TCombCfg.hctr; omega_using [hs10])
    gw) fun w₂ ⟨z₂, k₂⟩ sy₂ => ?_)
  obtain m₂ : w₂.mem = w.mem := k₂.mem
  obtain iw₂ := h.keep iw hd k₂.keep (by decide) (by rw [m₂]; exact Unch.refl _ _ _) sy₂
  obtain e₂ : ∀ p, PV K w₂.mem base p = PV K w.mem base p := fun p => by rw [m₂]
  obtain back : ∀ a : State, Rest cl w₂ a → Unch base (loopWrites K) w₂.mem a.mem →
      Rest cl w a ∧ Unch base (loopWrites K) w.mem a.mem := fun a ka ua =>
    ⟨(k₂.keep.mono (by simp)).trans ka, by rw [← m₂]; exact ua⟩
  by_cases hl : c = 0 ∧ i = st - 1
  · obtain ⟨rfl, hl⟩ := hl
    apply WP.ite true (by change some w₂.z = some true; rw [z₂, decide_eq_true (by rw [hl])])
    · intro _
      refine WP.mono (copy4_ok h.layout h.qBase iw₂.scr .p .q) fun a ⟨ka, ua, ca⟩ =>
        ⟨(back a (ka.mono (by simp)) ua).1, (back a (ka.mono (by simp)) ua).2, (ca .o).trans (e₂ _),
          (ca .q).trans (e₂ _), ?_⟩
      rw [show i + 1 = st by omega_using [hl, hi], hAccJ_top, Int.mul_zero, Int.zero_add,
        show hPre B K.w st i (0 + 1) = hDig B K.w st 0 i by simp [hPre, isum]]
      exact (qa.congr (e₂ _)).jat.congr (ca .p)
    · intro e; cases e
  · apply WP.ite false (by
      change some w₂.z = some false
      rw [z₂, decide_eq_false fun e => hl (by unfold TCombCfg.hctr at e; omega_using [e, hJ8, hc])])
    · intro e; cases e
    · intro _
      have hJ2 := h.J2
      obtain hg : 1 ≤ c ∨ i + 1 < st := by
        by_cases h0 : c = 0
        · exact .inr (by omega_using [hl, h0, hi])
        · exact .inl (by omega_using [h0])
      obtain ⟨hne, -, hA0⟩ := hamb_acc_ne (t := K.w) (s := st) (nc := K.J) hC hP h.hamb.dbl hS.nG hS.n0
        hS.cop hS.odd h.st1 (by have := h.w2; omega_using [this]) hJ2 hS.bound hi hc B
      refine WP.mono (jmaddP_ok h hC hS.am3 iw₂ (hC.onCurve_zmul hP _) (hC.onCurve_zmul hP _)
        ((jp hg).congr (e₂ _)) (qa.congr (e₂ _)) (hA0 hg) hne) fun a ⟨ka, ua, _, qa', oa, pa⟩ =>
        ⟨(back a (ka.mono (by simp)) ua).1, (back a (ka.mono (by simp)) ua).2, oa.trans (e₂ _),
          qa'.trans (e₂ _), ?_⟩
      rw [hPre_succ, ← Int.add_assoc, ← hC.add_zmul hP]
      exact pa

/-- Comb `c` of round `i`: its entry, then the branch, then the counter. -/
theorem stepB_ok (h : HConfig K C P tbl st hb) (hC : Law C) (hS : HSafe C K.J K.w st)
    {s₀ s : State} {base T : Addr} {B i c : Nat}
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 4096⟩)
    (hi : i < st) (hc : c < K.J) (I : BInv K C P tbl base T B hb st s₀ i c s) :
    WP isa (K.stepB hb st) s fun t =>
      BInv K C P tbl base T B hb st s₀ i (c + 1) t ∧ t.z = decide (c + 1 = K.J) := by
  apply WP.of_syms
  unfold TCombCfg.stepB
  obtain ⟨Ib, Ip, Ir, -⟩ := I
  have hJ8 := h.J8
  have hJ2 := h.J2
  have hs10 := h.st10
  obtain hc8 : c < 256 := by omega_using [hc, hJ8]
  obtain hi10 : i < 1024 := by omega_using [hi, hs10]
  refine WP.seq (WP.mono_syms (hentry_ok K h hC Ib.inp hi hc Ib.r11 hd)
    fun v ⟨kv, ov, _, lv, pv, zv, pk⟩ syv => ?_)
  obtain gv : v.gpr .r11 = BitVec.ofNat 32 (TCombCfg.hctr c i) := by rw [kv.gpr .r11 (by decide), Ib.r11]
  obtain iv := h.keep Ib.inp hd kv (by decide) ov syv
  obtain epv : PV K v.mem base K.P = PV K s.mem base K.P := PV.of_words fun x hx => pk x (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; rcases hx with rfl | rfl | rfl <;> simp)
  obtain eov : PV K v.mem base K.O = PV K s.mem base K.O := PV.of_words fun x hx => pk x (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; rcases hx with rfl | rfl | rfl <;> simp)
  refine WP.seq (WP.mono_syms (hcIs_ok hc8 (by omega_using [hJ8]) h.encLast gv) fun w ⟨zw, kw⟩ syw => ?_)
  obtain mw : w.mem = v.mem := kw.mem
  obtain iw := h.keep iv hd kw.keep (by decide) (by rw [mw]; exact Unch.refl _ _ _) syw
  obtain gw : w.gpr .r11 = BitVec.ofNat 32 (TCombCfg.hctr c i) := by rw [kw.keep.gpr .r11 (by decide), gv]
  obtain ewv : ∀ p, PV K w.mem base p = PV K v.mem base p := fun p => by rw [mw]
  obtain qw : QAt K C base w (zmul (hDig B K.w st c i) P) :=
    QAt.congr (s := v) (ewv _) ⟨⟨lv, zv⟩, ⟨lv, pv⟩⟩
  obtain branch : WP isa (.ite .eq
      (.seq (.block (hIs (K.J - 1) (st - 1))) (.ite .eq (.block (copyPt K.L.M.n K.O K.Q))
        (opsCall K.F "jmadd_o" (jmaddIP sId oId qId) K.u)))
      (.seq (.block (hIs 0 (st - 1))) (.ite .eq (.block (copyPt K.L.M.n K.P K.Q))
        (opsCall K.F "jmadd" (jmaddIP sId pId qId) K.u)))) w fun a =>
      Rest cl w a ∧ Unch base (loopWrites K) w.mem a.mem ∧ PV K a.mem base K.Q = PV K w.mem base K.Q ∧
      ((1 ≤ c + 1 ∨ i + 1 < st) → JAt K C base a K.P
        (zmul (2 * hAccJ B K.w st K.J (i + 1) + hPre B K.w st i (min (c + 1) (K.J - 1))) P)) ∧
      ((i + 1 < st ∨ c + 1 = K.J) → JAt K C base a K.O
        (zmul (2 * hAccT B K.w st K.J (i + 1) +
          (if c + 1 = K.J then hDig B K.w st (K.J - 1) i else 0)) P)) := by
    by_cases ht : c = K.J - 1
    · apply WP.ite true (by change some w.z = some true; rw [zw, decide_eq_true ht])
      · intro _
        rw [ht] at gw qw
        obtain lpw : PLt K C base w.mem K.P :=
          (Ip (.inl (by omega_using [ht, hJ2]))).1.congr ((ewv _).trans epv)
        refine WP.mono (topB_ok h hC hS hd hi iw gw qw lpw fun hi1 => ?_) fun a ⟨ka, ua, pa, qa, ra⟩ =>
          ⟨ka, ua, qa, fun _ => ?_, fun _ => ?_⟩
        · obtain j := Ir (.inl hi1)
          rw [ite_eq_right (by omega_using [ht, hJ2]), Int.add_zero] at j
          exact j.congr ((ewv _).trans eov)
        · obtain j := Ip (.inl (by omega_using [ht, hJ2]))
          rw [show min (c + 1) (K.J - 1) = min c (K.J - 1) by omega_using [ht, hJ2]]
          exact j.congr (pa.trans ((ewv _).trans epv))
        · rw [ite_eq_left (by omega_using [ht, hJ2])]
          exact ra
      · intro e; cases e
    · apply WP.ite false (by change some w.z = some false; rw [zw, decide_eq_false ht])
      · intro e; cases e
      · intro _
        refine WP.mono (lowB_ok h hC hS hd hi (by omega_using [ht, hc]) iw gw qw fun hg => ?_)
          fun a ⟨ka, ua, oa, qa, pa⟩ => ⟨ka, ua, qa, fun _ => ?_, fun hg => ?_⟩
        · obtain j := Ip hg
          rw [show min c (K.J - 1) = c by omega_using [ht, hc]] at j
          exact j.congr ((ewv _).trans epv)
        · rw [show min (c + 1) (K.J - 1) = c + 1 by omega_using [ht, hc]]; exact pa
        · obtain hi1 : i + 1 < st := hg.resolve_right (by omega_using [ht, hc])
          obtain j := Ir (.inl hi1)
          rw [ite_eq_right (by omega_using [hc])] at j
          rw [ite_eq_right (by omega_using [ht, hc])]
          exact j.congr (oa.trans ((ewv _).trans eov))
  refine WP.seq (WP.mono_syms branch fun a ⟨ka, ua, qa, pa, ra⟩ sya => ?_)
  obtain ga : a.gpr .r11 = BitVec.ofNat 32 (TCombCfg.hctr c i) := by rw [ka.gpr .r11 (by decide), gw]
  refine WP.mono_syms (incr_ok hc hJ8 hi10 h.encJ ga) fun t ⟨gt, zt, kt⟩ syt _ => ⟨⟨?_, ?_, ?_, ?_⟩, zt⟩
  · refine Ib.next h hd ?_ ?_ gt (by rw [syt, sya, syw, syv])
    · exact (kv.mono (by simp [VG.Proof.Weierstrass.Arm.Mont.callClob, powClob, VG.Proof.Mont.Arm.clob])).trans
        ((kw.keep.mono (by simp [powClob, VG.Proof.Mont.Arm.clob])).trans
        ((ka.mono (by simp [powClob, VG.Proof.Mont.Arm.clob])).trans
        (kt.keep.mono (by simp [powClob, VG.Proof.Mont.Arm.clob]))))
    · rw [kt.mem]
      exact unch_lw ov (by rw [← mw]; exact ua)
  · intro g; exact (pa g).congr (by rw [kt.mem])
  · intro g; exact (ra g).congr (by rw [kt.mem])
  · intro _; exact (qw.1.congr qa).congr (by rw [kt.mem])

/-- A round's combs from the first up. -/
theorem stepLoopB_ok (h : HConfig K C P tbl st hb) (hC : Law C) (hS : HSafe C K.J K.w st)
    {s₀ s : State} {base T : Addr} {B i : Nat}
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 4096⟩)
    (hi : i < st) (I : BInv K C P tbl base T B hb st s₀ i 0 s) :
    WP isa (.loop (K.stepB hb st) .ne) s fun t => BInv K C P tbl base T B hb st s₀ i K.J t := by
  have hJ2 := h.J2
  refine countLoop_ok (Inv := fun j t => BInv K C P tbl base T B hb st s₀ i (K.J - j) t)
    (n := K.J) (fun j t h1 h2 L => ?_) (fun t L => by rw [Nat.sub_zero] at L; exact L) (by omega_using [hJ2])
    (by rw [Nat.sub_self]; exact I)
  refine WP.mono (stepB_ok h hC hS (c := K.J - j) hd hi (by omega_using [h1, h2]) L) fun t' ⟨I', z'⟩ => ⟨?_, ?_⟩
  · rw [show K.J - (j - 1) = K.J - j + 1 by omega_using [h1, h2]]; exact I'
  · rw [z']; exact decide_eq_decide.mpr ⟨fun e => by omega_using [e, h1, h2], fun e => by omega_using [e, h1, h2]⟩

end

/-! ## The rounds -/

section
variable {K : TCombCfg} {C : Curve} {P : Point C} {tbl : List (List (Nat × Nat))} {st hb : Nat}

/-- Before round `k - 1` (`r11 = 2²² k`): below round `st - 1`, `P` holds
`[hAccJ k]P`, `O` `[hAccT k]P`, and `Q` an affine entry. -/
def BRounds (K : TCombCfg) (C : Curve) (P : Point C) (tbl : List (List (Nat × Nat))) (base T : Addr)
    (B hb st : Nat) (s₀ : State) (k : Nat) (s : State) : Prop :=
  ABase K C tbl base T B hb st s₀ (TCombCfg.hctr 0 k) s ∧
  (k < st → JAt K C base s K.P (zmul (hAccJ B K.w st K.J k) P) ∧
    JAt K C base s K.O (zmul (hAccT B K.w st K.J k) P) ∧ QOk K C base s)

/-- Round `k - 1`: the doublings (below round `st - 1`), its combs, and the
counter. -/
theorem roundB_ok (h : HConfig K C P tbl st hb) (hC : Law C) (hS : HSafe C K.J K.w st) {s₀ : State}
    {base T : Addr} {B k : Nat}
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 4096⟩) (h1 : 1 ≤ k) (h2 : k ≤ st)
    {s : State} (I : BRounds K C P tbl base T B hb st s₀ k s) :
    WP isa (K.roundB hb st) s fun t =>
      BRounds K C P tbl base T B hb st s₀ (k - 1) t ∧ t.z = decide (k - 1 = 0) := by
  apply WP.of_syms
  unfold TCombCfg.roundB
  obtain ⟨Ib, Ia⟩ := I
  have hJ2 := h.J2
  obtain hP := h.hamb.onP
  obtain g : s.gpr .r11 = BitVec.ofNat 32 (TCombCfg.hctr 0 (k - 1 + 1)) := by
    rw [Nat.sub_add_cancel h1]; exact Ib.r11
  refine WP.seq (WP.mono_syms (startA_ok (i := k - 1) (by omega_using [h1, h2]) h.st10 h.encRound g)
    fun u ⟨gu, zu, ku⟩ syu => ?_)
  obtain mu : u.mem = s.mem := ku.mem
  obtain eu : ∀ p, PV K u.mem base p = PV K s.mem base p := fun p => by rw [mu]
  obtain Ibu := Ib.next h hd (ku.keep.mono (by simp [powClob, VG.Proof.Mont.Arm.clob]))
    (by rw [mu]; exact Unch.refl _ _ _) gu syu
  obtain hI0 : WP isa (.ite .eq (.block []) K.dblB) u fun v =>
      v.syms = u.syms → BInv K C P tbl base T B hb st s₀ (k - 1) 0 v := by
    by_cases hl : k - 1 = st - 1
    · apply WP.ite true (by change some u.z = some true; rw [zu, decide_eq_true hl])
      · intro _
        exact WP.block_nil fun _ => ⟨Ibu, fun g => absurd g (by omega_using [hl, h1, h2]),
          fun g => absurd g (by omega_using [hl, h1, h2, hJ2]), fun g => absurd g (by decide)⟩
      · intro e; cases e
    · apply WP.ite false (by change some u.z = some false; rw [zu, decide_eq_false hl])
      · intro e; cases e
      · intro _
        have hk : k < st := by omega_using [hl, h1, h2]
        obtain ⟨jp, jr, qo⟩ := Ia hk
        refine WP.mono_syms (dblB_ok h hC hS.am3 hd Ibu.inp
          (hC.onCurve_zmul hP _) (hC.onCurve_zmul hP _) (jp.congr (eu _)) (jr.congr (eu _)) (qo.1.congr (eu _)))
          fun v ⟨kv, uv, pv, rv⟩ syv _ =>
            ⟨Ibu.next h hd (kv.mono (by simp [powClob, VG.Proof.Mont.Arm.clob])) uv
              (by rw [kv.gpr .r11 (by decide), gu]) syv, fun _ => ?_, fun _ => ?_, fun g => absurd g (by decide)⟩
        · rw [show 2 * hAccJ B K.w st K.J (k - 1 + 1) + hPre B K.w st (k - 1) (min 0 (K.J - 1)) =
              hAccJ B K.w st K.J k + hAccJ B K.w st K.J k by
            rw [Nat.sub_add_cancel h1, Nat.zero_min, show hPre B K.w st (k - 1) 0 = 0 by simp [hPre, isum]]
            omega_using [], ← hC.add_zmul hP]
          exact pv
        · rw [ite_eq_right (by omega_using [hJ2]), show 2 * hAccT B K.w st K.J (k - 1 + 1) + 0 =
              hAccT B K.w st K.J k + hAccT B K.w st K.J k by rw [Nat.sub_add_cancel h1]; omega_using [],
            ← hC.add_zmul hP]
          exact rv
  refine WP.seq (WP.mono_syms hI0 fun v Iv syv => ?_)
  refine WP.seq (WP.mono_syms (stepLoopB_ok h hC hS hd (by omega_using [h1, h2]) (Iv syv)) fun w Iw _ => ?_)
  obtain ⟨Iwb, Iwp, Iwr, Iwq⟩ := Iw
  refine WP.mono_syms (endA_ok (i := k - 1) (by have := h.st10; omega_using [h1, h2, this]) h.encJ Iwb.r11)
    fun t ⟨gt, zt, kt⟩ syt _ => ⟨⟨Iwb.next h hd (kt.keep.mono (by simp [powClob, VG.Proof.Mont.Arm.clob]))
      (by rw [kt.mem]; exact Unch.refl _ _ _) gt syt, fun _ => ⟨?_, ?_, ?_⟩⟩, zt⟩
  · obtain j := Iwp (.inl (by omega_using [hJ2]))
    rw [show 2 * hAccJ B K.w st K.J (k - 1 + 1) + hPre B K.w st (k - 1) (min K.J (K.J - 1)) =
      hAccJ B K.w st K.J (k - 1) by
        rw [hAccJ_step (by omega_using [h1, h2] : k - 1 < st), show min K.J (K.J - 1) = K.J - 1 by
          omega_using [hJ2]]
        omega_using []] at j
    exact j.congr (by rw [kt.mem])
  · obtain j := Iwr (.inr rfl)
    rw [ite_eq_left rfl, show 2 * hAccT B K.w st K.J (k - 1 + 1) + hDig B K.w st (K.J - 1) (k - 1) =
      hAccT B K.w st K.J (k - 1) by
        rw [hAccT_step (by omega_using [h1, h2] : k - 1 < st)]; omega_using []] at j
    exact j.congr (by rw [kt.mem])
  · exact (Iwq (by omega_using [hJ2])).congr (by rw [kt.mem])

theorem combB_ok (K : TCombCfg) {C : Curve} {P : Point C} {tbl : List (List (Nat × Nat))} {st hb : Nat}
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
    WP isa (K.combB hb st (CombForm.ofA C.p C.a) bm) s fun t =>
      Rest powClob s t ∧ Unch base (writes K) s.mem t.mem ∧
      (∀ x ∈ [K.L.R.x, K.L.R.y, K.L.R.z], wordsVal t.mem base x K.L.M.n < C.p) ∧
      Rep C (tmv C K.L.M.n base t K.L.R.x) (tmv C K.L.M.n base t K.L.R.y) (tmv C K.L.M.n base t K.L.R.z)
        (zmul (hHi B K.w st K.J 0) P) := by
  apply WP.of_syms
  unfold TCombCfg.combB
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
  obtain I₀ : BRounds K C P tbl base T B hb st s st u' :=
    ⟨⟨iu, gu', ku'.mono (by simp [powClob, VG.Proof.Mont.Arm.clob]), ou'⟩, fun g => absurd g (Nat.lt_irrefl _)⟩
  refine WP.seq (WP.mono_syms (countLoop_ok (Inv := BRounds K C P tbl base T B hb st s)
    (fun k t h1 h2 I => roundB_ok h hC hS hd h1 h2 I) (fun t I => I) h.st1 I₀) fun t ⟨Ib, Ia⟩ syt => ?_)
  obtain ⟨jp, jr, qo⟩ := Ia h.st1
  obtain hP := h.hamb.onP
  have hJ2 := h.J2
  obtain hw1 : 1 ≤ K.w := by have := h.w2; omega_using [this]
  -- Neither accumulator is `O`.
  obtain hA0 : zmul (hAccJ B K.w st K.J 0) P ≠ .infinity := by
    obtain ⟨-, hne, -⟩ := hamb_acc_ne (c := K.J - 2) hC hP h.hamb.dbl hS.nG hS.n0 hS.cop hS.odd h.st1 hw1 hJ2
      hS.bound h.st1 (by omega_using [hJ2]) B
    obtain e := zmul_add_ne_inf hC hP hne
    rwa [Int.add_assoc, ← hPre_succ, show K.J - 2 + 1 = K.J - 1 by omega_using [hJ2], Int.add_comm,
      Nat.zero_add, ← hAccJ_step h.st1] at e
  obtain hT0 : zmul (hAccT B K.w st K.J 0) P ≠ .infinity := by
    obtain ⟨-, hne, -⟩ := hamb_top_ne (nc := K.J) hC hP h.hamb.dbl hS.nG hS.n0 hS.cop hS.odd h.st1 hw1
      (Nat.le_trans (Nat.pow_le_pow_right (by decide) (by
        rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ (by omega_using [hJ2]))) hS.bound) h.st1 B
    obtain e := zmul_add_ne_inf hC hP hne
    rwa [Int.add_comm, Nat.zero_add, ← hAccT_step h.st1] at e
  refine WP.mono_syms (sumB_ok h hC hd Ib.inp (hC.onCurve_zmul hP _) (hC.onCurve_zmul hP _) jp jr qo.1 hA0 hT0)
    fun t' ⟨kt, ut, rt⟩ syt' _ => ⟨Ib.keep.trans (kt.mono (by simp [powClob, VG.Proof.Mont.Arm.clob])),
      (Ib.unch.trans (ut.cover h.layout.loop_cover)).cover fun w hw => ⟨w, by
        simpa only [List.mem_append, or_self] using hw, Nat.le_refl _, Nat.le_refl _⟩, rt.1, ?_⟩
  rw [hHi_split (by omega_using [hJ2]), ← hC.add_zmul hP]
  exact rt.2

end

end VG.Proof.Weierstrass.Arm.TCombA
