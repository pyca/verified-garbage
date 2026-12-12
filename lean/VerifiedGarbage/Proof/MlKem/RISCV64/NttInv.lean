module

public import VerifiedGarbage.Proof.MlKem.RISCV64.Ntt
import VerifiedGarbage.Proof.MlKem.RISCV64.Add
import VerifiedGarbage.Proof.Framework.RISCV64.Run
import VerifiedGarbage.Proof.Framework.RISCV64.Steps
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Offset
import all Init.Data.Nat.Bitwise.Basic
meta import VerifiedGarbage.Proof.MlKem.RISCV64.Ntt
meta import VerifiedGarbage.Proof.MlKem.RISCV64.Add
meta import VerifiedGarbage.Proof.Framework.RISCV64.Run
meta import VerifiedGarbage.Proof.Framework.RISCV64.Steps
meta import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.Framework.Offset
meta import Init.Data.Nat.Bitwise.Basic

/-!
# ML-KEM on RISCV64: `vg_mlkem_inv_ntt`

As `vg_mlkem_ntt` (`Proof/MlKem/RISCV64/Ntt.lean`), whose setup and
invariant of what every loop keeps (`Ntt.Env`) it shares: six layers of
lazy inverse butterflies on words (`Lazy.lean`'s `opIB`, `lp_ibfly`), from
the last zeta of the table down, which leave words less than `64 q`
congruent to the specification's (`nttLIB_rel`); then the last layer
(`len = 128`), whose butterfly also multiplies both results by
`128⁻¹ = 3303` and reduces them (`opIS`, `SInv`). Layer `ℓ` has
`len = 2 <<< ℓ` and `64 >>> ℓ` blocks.
-/

@[expose] public section

namespace VG.Proof.MlKem.RISCV64.NttInv

open VG VG.RISCV64 VG.Impl.MlKem.RISCV64
open VG.Spec.MlKem
open VG.Proof.MlKem.RISCV64.Ntt (F S P Pre Setup Env Env.inR Env.inW Env.inRS bpost_ok lpre_ok setup_base
  satState wp_loop_ne ptr_bne reduceM_ok)
open VG.Proof.MlKem.RISCV64.Lazy (Word WPoly LP lp_writeW lp_lift w64 w64_load toW toW_store z64 opIB layerIB
  Rel lift residue layerIB_rel barM redM redM_toNat barQ)
open VG.Proof.MlKem (wbfly wBlockN wbfly_get layF)

/-- The inverse butterflies of a block, on words. -/
abbrev iblk : WPoly → Nat → Nat → Nat → Nat → WPoly := wBlockN opIB

/-! ## Values -/

/-- An inverse butterfly writes `f[j]`, then `f[j + len]`. -/
theorem lp_ibfly {op : Word → Word → Zq → Word × Word} {m : Mem} {F : Addr} {W : WPoly} (h : LP m F W)
    {j len : Nat} (hl : 0 < len) (hj : j + len < n) (z : Zq) {v₁ v₂ : BitVec 32}
    (h₁ : v₁.toNat = (op W[j]! W[j + len]! z).1.val) (h₂ : v₂.toNat = (op W[j]! W[j + len]! z).2.val) :
    LP ((m.writeW (coeffAddr F j) v₁).writeW (coeffAddr F (j + len)) v₂) F (wbfly op W j len z) := by
  intro i hi
  rw [wbfly_get _ _ hl hj _ hi, coeffAt_writeW _ _ hi hj, coeffAt_writeW _ _ hi (by omega_arith)]
  by_cases e2 : j + len = i
  · subst e2; rw [ite_eq_left rfl, ite_eq_right (by omega_arith), ite_eq_left rfl, h₂]
  · rw [ite_eq_right e2, ite_eq_right (Ne.symm e2)]
    by_cases e1 : j = i
    · subst e1; rw [ite_eq_left rfl, ite_eq_left rfl, h₁]
    · rw [ite_eq_right e1, ite_eq_right (Ne.symm e1), h i hi]

/-! ## The inverse butterfly -/

section
variable {s : State} {x z : BitVec 64} {o : Nat}

theorem ibfly_ok (ho : o < 2048) (h5 : s.gpr .a2 = x) (h7 : s.gpr .a4 = z)
    (h8 : s.gpr .a5 = 5541226816974932) (h9 : s.gpr .a6 = 3329) (h12 : s.gpr .t5 = 213056)
    (ia : InRegions (s.rd ++ s.wr) x 4) (ib : InRegions (s.rd ++ s.wr) (x + BitVec.ofNat 64 o) 4)
    (oa : InRegions s.wr x 4) (ob : InRegions s.wr (x + BitVec.ofNat 64 o) 4) (ax : x.toNat % 4 = 0)
    (ay : (x + BitVec.ofNat 64 o).toNat % 4 = 0) :
    WP isa (.block (ibflyBody o)) s fun s' =>
      s'.gpr .a2 = x + 4 ∧ s'.gpr .a3 = s.gpr .a3 ∧ s'.gpr .a0 = s.gpr .a0 ∧
      s'.gpr .a1 = s.gpr .a1 ∧ s'.gpr .a4 = z ∧ s'.gpr .a5 = 5541226816974932 ∧ s'.gpr .a6 = 3329 ∧
      s'.gpr .t5 = 213056 ∧ (∀ r ∈ kept, s'.gpr r = s.gpr r) ∧
      s'.rd = s.rd ∧ s'.wr = s.wr ∧ s'.sp = s.sp ∧
      s'.mem = (s.mem.writeW x (((s.mem.readW x 32).setWidth 64 +
            (s.mem.readW (x + BitVec.ofNat 64 o) 32).setWidth 64).setWidth 32)).writeW (x + BitVec.ofNat 64 o)
          ((barM (z * ((s.mem.readW (x + BitVec.ofNat 64 o) 32).setWidth 64 - (s.mem.readW x 32).setWidth 64 +
            213056))).setWidth 32) := by
  simp only [ibflyBody, List.append_assoc]
  refine WP.block_append ?_
  crun [ho, h5, h7, h12, ia, ib, oa, ax, ay]
  refine Ntt.barrettM_ok (by decide) (by decide) (by simp [h8]) (by simp [h9]) fun s₁ k₁ => ?_
  have g₁ := k₁.other
  crun [ho, kept, k₁.gpr, g₁, k₁.mem, k₁.rd, k₁.wr, k₁.sp, h5, h7, h8, h9, h12, ob, ay,
    List.forall_mem_cons, List.not_mem_nil, false_imp_iff, List.cons_append, List.nil_append]
  simp [Mem.writeW, Mem.readW, Mem.read]

end

/-! ## Butterflies of a block -/

/-- After `t` inverse butterflies of the block from `st` with the zeta
`zeta k` of the layer with `len`, from `Q`, the zeta pointer at `R4`, and
`a3` at the end of the block's first half. -/
structure FInv (s₀ : State) (m₁ : Mem) (R4 : BitVec 64) (Q : WPoly) (len k st : Nat) (t : Nat) (s : State) :
    Prop where
  env : Env 213056 s₀ m₁ s
  a1 : s.gpr .a1 = R4
  a2 : s.gpr .a2 = F s₀ + BitVec.ofNat 64 (4 * (st + t))
  a3 : s.gpr .a3 = F s₀ + BitVec.ofNat 64 (4 * (st + len))
  a4 : s.gpr .a4 = BitVec.ofNat 64 (zeta k).val
  poly : LP s.mem (F s₀) (iblk Q len k st t)

theorem fstep {s₀ : State} (hp : Pre s₀) {m₁ : Mem} {R4 : BitVec 64} {Q : WPoly} {len k st t : Nat}
    (hl4 : 4 * len < 2048) (hs : st + 2 * len ≤ 256) (ht : t < len) {s : State}
    (h : FInv s₀ m₁ R4 Q len k st t s) :
    WP isa (.block (ibflyBody (4 * len))) s fun s' =>
      FInv s₀ m₁ R4 Q len k st (t + 1) s' ∧ (s'.gpr .a2 != s'.gpr .a3) = decide (t + 1 ≠ len) := by
  have hl : 0 < len := by omega_arith
  have ea : F s₀ + BitVec.ofNat 64 (4 * (st + t)) = coeffAddr (F s₀) (st + t) := rfl
  have eb : F s₀ + BitVec.ofNat 64 (4 * (st + t)) + BitVec.ofNat 64 (4 * len) =
      coeffAddr (F s₀) (st + t + len) := by
    rw [ptr_add, show 4 * (st + t) + 4 * len = 4 * (st + t + len) by omega_arith]
  have ca := coeff_contains (F s₀) (i := st + t) (by rw [n_eq]; omega_arith)
  have cb := coeff_contains (F s₀) (i := st + t + len) (by rw [n_eq]; omega_arith)
  have va := h.poly (st + t) (by rw [n_eq]; omega_arith)
  have vb := h.poly (st + t + len) (by rw [n_eq]; omega_arith)
  refine WP.mono (ibfly_ok hl4 h.a2 h.a4 h.env.a5 h.env.a6 h.env.t5
    (by rw [ea]; exact h.env.inR hp ca) (by rw [eb]; exact h.env.inR hp cb)
    (by rw [ea]; exact h.env.inW hp ca) (by rw [eb]; exact h.env.inW hp cb)
    (align4_add hp.alF _) (by rw [eb]; exact align4_add hp.alF _))
    fun s' ⟨r5, r6, r3, r4, r7, r8, r9, r12, kp, rd, wr, sp, m⟩ =>
      ⟨⟨⟨r3.trans h.env.a0, r8, r9, r12, fun r hr => (kp r hr).trans (h.env.kept r hr), rd.trans h.env.rd,
        wr.trans h.env.wr, sp.trans h.env.sp, ?_⟩, r4.trans h.a1, ?_, r6.trans h.a3, r7, ?_⟩, ?_⟩
  · rw [m, eb, ea]
    exact (h.env.frame.writeW (List.mem_singleton_self _) _ ca).writeW (List.mem_singleton_self _) _ cb
  · rw [r5, ← Nat.add_assoc]; exact ptr_succ _ 4 _
  · rw [m, eb, ea, ← coeffAt_eq, ← coeffAt_eq, w64_load va, w64_load vb,
      show iblk Q len k st (t + 1) = wbfly opIB (iblk Q len k st t) (st + t) len (zeta k)
        from foldl_range'_succ _ _ _ _]
    exact lp_ibfly h.poly hl (by rw [n_eq]; omega_arith) _ (toW_store _) (toW_store _)
  · have e2 : s'.gpr .a2 = F s₀ + BitVec.ofNat 64 (4 * (st + t + 1)) := by rw [r5]; exact ptr_succ _ 4 _
    rw [e2, r6, h.a3, ptr_bne _ (by omega_arith) (by omega_arith)]
    exact decide_eq_decide.mpr ⟨fun e e' => e (by omega_arith), fun e e' => e (by omega_arith)⟩

/-! ## Blocks -/

section
variable {s : State} {x4 x5 : BitVec 64} {o : Nat}

/-- The start of a block: its zeta, the zeta pointer down, and the end of its
first half. -/
theorem bpre_ok (ho : o < 2048) (h4 : s.gpr .a1 = x4) (h5 : s.gpr .a2 = x5)
    (i4 : InRegions (s.rd ++ s.wr) x4 4) (a4 : x4.toNat % 4 = 0) :
    WP isa (.block [.load .w .a4 .a1 0, .addi .a1 .a1 (-4), .addi .a3 .a2 o]) s
      fun s' => s'.gpr .a4 = (s.mem.readW x4 32).setWidth 64 ∧ s'.gpr .a1 = x4 - 4 ∧
        s'.gpr .a3 = x5 + BitVec.ofNat 64 o ∧ s'.gpr .a2 = x5 ∧
        s'.gpr .a0 = s.gpr .a0 ∧ s'.gpr .a5 = s.gpr .a5 ∧ s'.gpr .a6 = s.gpr .a6 ∧ s'.gpr .t5 = s.gpr .t5 ∧
        (∀ r ∈ kept, s'.gpr r = s.gpr r) ∧ s'.mem = s.mem ∧ s'.rd = s.rd ∧
        s'.wr = s.wr ∧ s'.sp = s.sp := by
  refine Steps.wp_lwu (a := x4) (by decide) (by rw [h4]; simp) a4 i4 fun s₁ u₁ =>
    Steps.wp_subi (imm := 4) (by decide) fun s₂ u₂ => Steps.wp_addi ho fun s₃ u₃ => WP.block_nil ?_
  have g : ∀ r, r ≠ .a4 → r ≠ .a1 → r ≠ .a3 → s₃.gpr r = s.gpr r := fun r h1 h2 h3 => by
    rw [u₃.other r h3, u₂.other r h2, u₁.other r h1]
  refine ⟨by rw [u₃.other _ (by decide), u₂.other _ (by decide), u₁.gpr],
    by rw [u₃.other _ (by decide), u₂.gpr, u₁.other _ (by decide), h4]; rfl,
    by rw [u₃.gpr, u₂.other _ (by decide), u₁.other _ (by decide), h5],
    by rw [g _ (by decide) (by decide) (by decide), h5],
    g _ (by decide) (by decide) (by decide), g _ (by decide) (by decide) (by decide),
    g _ (by decide) (by decide) (by decide), g _ (by decide) (by decide) (by decide),
    fun r hr => g r (by revert r; decide) (by revert r; decide) (by revert r; decide),
    by rw [u₃.mem, u₂.mem, u₁.mem], by rw [u₃.rd, u₂.rd, u₁.rd], by rw [u₃.wr, u₂.wr, u₁.wr],
    by rw [u₃.sp, u₂.sp, u₁.sp]⟩

end

theorem ptr_sub4 (p : BitVec 64) {a : Nat} (ha : 1 ≤ a) :
    p + BitVec.ofNat 64 (4 * a) - 4 = p + BitVec.ofNat 64 (4 * (a - 1)) := by
  rw [show 4 * a = 4 * (a - 1) + 4 by omega_arith, BitVec.ofNat_add, ← BitVec.add_assoc]
  exact BitVec.add_sub_cancel _ _

/-- After `c` blocks of the layer with `len` and `nb` blocks, from `Q`. -/
structure BInv (s₀ : State) (m₁ : Mem) (Q : WPoly) (len nb : Nat) (c : Nat) (s : State) : Prop where
  env : Env 213056 s₀ m₁ s
  a1 : s.gpr .a1 = S s₀ + BitVec.ofNat 64 (4 * (256 / len - 1 - c))
  a2 : s.gpr .a2 = F s₀ + BitVec.ofNat 64 (4 * (2 * len * c))
  poly : LP s.mem (F s₀) (layF iblk Q len (fun c => 256 / len - 1 - c) c)

theorem bstep {s₀ : State} (hp : Pre s₀) {m₁ : Mem} (hm : Setup s₀ m₁) {Q : WPoly} {len nb c : Nat}
    (hl2 : 2 ≤ len) (ho : 4 * len < 2048) (hnb : len * nb = 128) (hc : c < nb) {s : State}
    (h : BInv s₀ m₁ Q len nb c s) :
    WP isa (nttInvBlockCode (4 * len)) s fun s' =>
      BInv s₀ m₁ Q len nb (c + 1) s' ∧ (s'.gpr .a2 != s'.gpr .a0) = decide (c + 1 ≠ nb) := by
  have hl : 0 < len := by omega_arith
  have hdiv : 256 / len = 2 * nb := by
    rw [show 256 = len * (2 * nb) by rw [← Nat.mul_assoc, Nat.mul_comm len 2, Nat.mul_assoc, hnb],
      Nat.mul_div_cancel_left _ hl]
  have hlc : len * (c + 1) ≤ len * nb := Nat.mul_le_mul_left _ hc
  have e2 : 2 * len * c = 2 * (len * c) := Nat.mul_assoc _ _ _
  rw [Nat.mul_add, Nat.mul_one] at hlc
  have hnb64 : 2 * nb ≤ len * nb := Nat.mul_le_mul_right nb hl2
  have hk : 256 / len - 1 - c < 128 := by omega_arith
  have cS : (polyRegion (S s₀)).Contains (S s₀ + BitVec.ofNat 64 (4 * (256 / len - 1 - c))) 4 :=
    Offset.contains_base _ (by omega_arith) (by omega_arith)
  have vz : (s.mem.readW (S s₀ + BitVec.ofNat 64 (4 * (256 / len - 1 - c))) 32).setWidth 64 =
      BitVec.ofNat 64 (zeta (256 / len - 1 - c)).val := by
    rw [h.env.frame.readW cS (fun r hr => by rw [List.mem_singleton] at hr; subst hr; exact hp.disj.symm)
      (by decide), hm.tab _ hk, zetaTable_eq, zetas_getD hk,
      setWidth64_ofNat (by have := val_lt (zeta (256 / len - 1 - c)); omega_arith)]
  refine WP.seq (WP.mono (bpre_ok ho h.a1 h.a2 (h.env.inRS hp cS)
    (align4_add (by have := hp.alS; omega_using [this]) _))
    fun s₁ ⟨r7, r4, r6, r5, r3, r8, r9, r12, kp, m, rd, wr, sp⟩ => WP.seq ?_)
  have R4 : s₁.gpr .a1 = S s₀ + BitVec.ofNat 64 (4 * (256 / len - 1 - (c + 1))) := by
    rw [r4, ptr_sub4 _ (by omega_arith), Nat.sub_sub]
  have h₁ : FInv s₀ m₁ (S s₀ + BitVec.ofNat 64 (4 * (256 / len - 1 - (c + 1))))
      (layF iblk Q len (fun c => 256 / len - 1 - c) c) len (256 / len - 1 - c) (2 * len * c) 0 s₁ := by
    refine ⟨⟨r3.trans h.env.a0, r8.trans h.env.a5, r9.trans h.env.a6, r12.trans h.env.t5,
      fun r hr => (kp r hr).trans (h.env.kept r hr), rd.trans h.env.rd,
      wr.trans h.env.wr, sp.trans h.env.sp, m ▸ h.env.frame⟩, R4, ?_, ?_, ?_, m ▸ h.poly⟩
    · rw [r5, Nat.add_zero]
    · rw [r6, ptr_add, show 4 * (2 * len * c) + 4 * len = 4 * (2 * len * c + len) by omega_arith]
    · rw [r7, vz]
  refine wp_loop_ne (FInv s₀ m₁ _ (layF iblk Q len (fun c => 256 / len - 1 - c) c) len (256 / len - 1 - c)
    (2 * len * c)) hl (fun t ht s h => fstep hp ho (by omega_arith) ht h) (fun s₂ h₂ => ?_) h₁
  refine WP.mono (bpost_ok ho h₂.a2) fun s' ⟨r5, r3, r4, r8, r9, r12, kp, m, rd, wr, sp⟩ =>
    ⟨⟨⟨r3.trans h₂.env.a0, r8.trans h₂.env.a5, r9.trans h₂.env.a6, r12.trans h₂.env.t5,
      fun r hr => (kp r hr).trans (h₂.env.kept r hr), rd.trans h₂.env.rd,
      wr.trans h₂.env.wr, sp.trans h₂.env.sp, m ▸ h₂.env.frame⟩, r4.trans h₂.a1, ?_, ?_⟩, ?_⟩
  · rw [r5, ptr_add]; congr 2; rw [Nat.mul_succ]; omega_arith
  · rw [m, layF, foldl_range_succ, ← layF]; exact h₂.poly
  · rw [r5, r3, h₂.env.a0, ptr_add, show (1024 : Nat) = 4 * 256 from rfl,
      ptr_bne _ (by omega_arith) (by omega_arith)]
    refine decide_eq_decide.mpr ⟨fun e e' => e ?_, fun e e' => e ?_⟩
    · subst e'; rw [Nat.mul_add, Nat.mul_one] at *; omega_arith
    · have : len * (c + 1) = len * nb := by rw [Nat.mul_add, Nat.mul_one]; omega_arith
      exact Nat.eq_of_mul_eq_mul_left hl this

/-! ## Layers -/

/-- What the layers' loops count: layer `ℓ` has `len = 2 <<< ℓ` and
`64 >>> ℓ` blocks. -/
theorem layer_facts : ∀ ℓ < 6, 2 ≤ 2 <<< ℓ ∧ (2 <<< ℓ) * (64 >>> ℓ) = 128 ∧ 0 < 64 >>> ℓ ∧
    256 / (2 <<< ℓ) - 1 - 0 = 128 >>> ℓ - 1 ∧
    256 / (2 <<< ℓ) - 1 - (64 >>> ℓ) = 128 >>> (ℓ + 1) - 1 ∧ 128 / (2 <<< ℓ) = 64 >>> ℓ ∧
    4 * (2 <<< ℓ) < 2048 := by
  decide

/-- The code of layer `ℓ` but the last is the `ℓ`-th of `nttInvOffs`. -/
theorem offs_facts : ∀ ℓ < 6, nttInvOffs.drop ℓ = 4 * (2 <<< ℓ) :: nttInvOffs.drop (ℓ + 1) := by
  decide

/-- The first `ℓ` layers of the inverse butterflies on words. -/
def nttLIB (ℓ : Nat) (W : WPoly) : WPoly := (nttInvLens.take ℓ).foldl layerIB W

theorem nttLIB_succ (W : WPoly) {ℓ : Nat} (hℓ : ℓ < 7) : nttLIB (ℓ + 1) W = layerIB (nttLIB ℓ W) (2 <<< ℓ) := by
  have e : nttInvLens[ℓ]'(by simp [nttInvLens]; omega_arith) = 2 <<< ℓ := by
    revert ℓ; decide
  unfold nttLIB
  rw [List.take_add_one, List.foldl_append, List.getElem?_eq_getElem (by simp [nttInvLens]; omega_arith), e]
  rfl

theorem pow_mem : ∀ ℓ < 7, 2 <<< ℓ ∈ [2, 4, 8, 16, 32, 64, 128] ∧ 1 ≤ 2 ^ ℓ ∧ 2 ^ ℓ ≤ 64 := by decide

/-- After `ℓ` layers, words less than `2^ℓ q` congruent to the
specification's. -/
theorem nttLIB_rel (f : Poly) : ∀ ℓ ≤ 7, Rel (2 ^ ℓ) (nttLIB ℓ (lift f)) (nttInvL ℓ f)
  | 0, _ => Lazy.lift_rel f
  | ℓ + 1, h => by
    obtain ⟨m, b1, b2⟩ := pow_mem ℓ (by omega_arith)
    rw [nttLIB_succ _ (by omega_arith), nttInvL_succ _ (by omega_arith), Nat.pow_succ, Nat.mul_comm]
    exact layerIB_rel b1 b2 (nttLIB_rel f ℓ (by omega_arith)) m

/-- After `ℓ` layers. -/
structure LInv (s₀ : State) (m₁ : Mem) (ℓ : Nat) (s : State) : Prop where
  env : Env 213056 s₀ m₁ s
  a1 : s.gpr .a1 = S s₀ + BitVec.ofNat 64 (4 * (128 >>> ℓ - 1))
  poly : LP s.mem (F s₀) (nttLIB ℓ (lift (P s₀)))

theorem lstep {s₀ : State} (hp : Pre s₀) {m₁ : Mem} (hm : Setup s₀ m₁) {ℓ : Nat} (hℓ : ℓ < 6) {s : State}
    (h : LInv s₀ m₁ ℓ s) :
    WP isa (nttInvLayerCode (4 * (2 <<< ℓ))) s (LInv s₀ m₁ (ℓ + 1)) := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := layer_facts ℓ hℓ
  refine WP.seq (WP.mono (lpre_ok h.env.a0)
    fun s₁ ⟨r5, r3, r4, r8, r9, r12, kp, m, rd, wr, sp⟩ => ?_)
  have h₁ : BInv s₀ m₁ (nttLIB ℓ (lift (P s₀))) (2 <<< ℓ) (64 >>> ℓ) 0 s₁ := by
    refine ⟨⟨r3, r8.trans h.env.a5, r9.trans h.env.a6, r12.trans h.env.t5,
      fun r hr => (kp r hr).trans (h.env.kept r hr),
      rd.trans h.env.rd, wr.trans h.env.wr, sp.trans h.env.sp, m ▸ h.env.frame⟩,
      by rw [r4, h.a1, f4], ?_, ?_⟩
    · rw [r5, show (1024 : BitVec 64) = BitVec.ofNat 64 1024 from rfl, BitVec.add_sub_cancel]; simp
    · rw [m]; exact h.poly
  refine wp_loop_ne (BInv s₀ m₁ (nttLIB ℓ (lift (P s₀))) (2 <<< ℓ) (64 >>> ℓ)) f3
    (fun c hc s h => bstep hp hm f1 f7 f2 hc h) (fun s₂ h₂ => ⟨h₂.env, ?_, ?_⟩) h₁
  · rw [h₂.a1, f5]
  · rw [nttLIB_succ _ (by omega_arith), layerIB]
    exact (congrArg (fun b => LP s₂.mem (F s₀) (layF iblk (nttLIB ℓ (lift (P s₀))) (2 <<< ℓ)
      (fun c => 256 / (2 <<< ℓ) - 1 - c) b)) f6).mpr h₂.poly

/-- The layers from `ℓ` on, but the last. -/
theorem layers_ok {s₀ : State} (hp : Pre s₀) {m₁ : Mem} (hm : Setup s₀ m₁) :
    ∀ j ℓ, ℓ + j = 6 → ∀ s, LInv s₀ m₁ ℓ s →
      WP isa (layers nttInvLayerCode (nttInvOffs.drop ℓ)) s (LInv s₀ m₁ 6)
  | 0, ℓ, h, s, hs => by
    obtain rfl : ℓ = 6 := by omega_using [h]
    exact WP.block_nil hs
  | j + 1, ℓ, h, s, hs => by
    have hℓ : ℓ < 6 := by omega_using [h]
    rw [offs_facts ℓ hℓ]
    exact WP.seq (WP.mono (lstep hp hm hℓ hs) fun s' h' =>
      layers_ok hp hm j (ℓ + 1) (by omega_using [h]) s' h')

/-! ## The last layer, scaled by `128⁻¹` -/

/-- What the last layer's inverse butterfly stores: `(x + y) · 3303` and
`zetaInvScaled · (y − x + 64 q)`, reduced. -/
def opIS (x y : Word) (_ : Zq) : Word × Word :=
  (toW (redM ((w64 x + w64 y) * 3303)), toW (redM (1652 * (w64 y - w64 x + 213056))))

theorem zetaInvScaled_val : (zeta 1 * (3303 : Zq)).val = zetaInvScaled := by
  rw [Fin.val_mul, ← zetas_getD (by decide : 1 < 128)]; decide

theorem opIS_values (x y : Word) (z : Zq) (hx : x.val < 64 * q) (hy : y.val < 64 * q) :
    (opIS x y z).1.val = (x.val + y.val) * 3303 % q ∧
    (opIS x y z).2.val = 1652 * (y.val + 213056 - x.val) % q := by
  have hx' := Lazy.w64_toNat x
  have hy' := Lazy.w64_toNat y
  have hx2 : x.val < 64 * 3329 := hx
  have hy2 : y.val < 64 * 3329 := hy
  have lt : ∀ v : Nat, v % q < 4294967296 := fun v =>
    Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide)
  have e1 : ((w64 x + w64 y) * 3303).toNat = (x.val + y.val) * 3303 := by
    rw [BitVec.toNat_mul, BitVec.toNat_add, hx', hy', show (3303 : BitVec 64).toNat = 3303 from rfl,
      Nat.mod_eq_of_lt (show x.val + y.val < 2 ^ 64 by omega_using [hx2, hy2])]
    exact Nat.mod_eq_of_lt (by omega_using [hx2, hy2])
  have hd : (w64 y - w64 x + 213056).toNat = y.val + 213056 - x.val := by
    generalize w64 x = X at hx' ⊢
    generalize w64 y = Y at hy' ⊢
    bv_omega
  have e2 : (1652 * (w64 y - w64 x + 213056)).toNat = 1652 * (y.val + 213056 - x.val) := by
    rw [BitVec.toNat_mul, hd, show (1652 : BitVec 64).toNat = 1652 from rfl]
    exact Nat.mod_eq_of_lt (by omega_using [hy2])
  refine ⟨?_, ?_⟩
  · show (redM _).toNat % 4294967296 = _
    rw [redM_toNat, e1]; exact Nat.mod_eq_of_lt (lt _)
  · show (redM _).toNat % 4294967296 = _
    rw [redM_toNat, e2]; exact Nat.mod_eq_of_lt (lt _)

theorem opIS_residue (x y : Word) (z : Zq) (hx : x.val < 64 * q) (hy : y.val < 64 * q) :
    (opIS x y z).1.val = ((residue x + residue y) * 3303).val ∧
    (opIS x y z).2.val = (zeta 1 * (residue y - residue x) * 3303).val := by
  have hv := opIS_values x y z hx hy
  refine ⟨?_, ?_⟩
  · rw [hv.1, Fin.val_mul, Fin.val_add, residue, residue, Fin.val_ofNat, Fin.val_ofNat,
      show ((3303 : Zq)).val = 3303 from rfl, ← Nat.add_mod, Nat.mod_mul_mod]
  · rw [hv.2, show zeta 1 * (residue y - residue x) * 3303 = zeta 1 * (3303 : Zq) * (residue y - residue x) by
        grind,
      Fin.val_mul, zetaInvScaled_val, Fin.val_sub, residue, residue, Fin.val_ofNat, Fin.val_ofNat,
      show zetaInvScaled = 1652 from rfl]
    have hl : (y.val + 213056 - x.val) % q = (q - x.val % q + y.val % q) % q := by
      rw [q_eq] at hx hy ⊢; omega_using [hx]
    rw [Nat.mul_mod, hl, Nat.mul_mod 1652 ((q - x.val % q + y.val % q) % q), Nat.mod_mod]

/-- After six layers, words less than `64 q` congruent to the
specification's; the last layer scaled: the specification's `NTT⁻¹`. -/
theorem last_full {m : Mem} {p : Addr} {W : WPoly} {f : Poly} (hr : Rel 64 W f)
    (h : LP m p (wBlockN opIS W 128 1 0 128)) :
    PolyIs m p ((nttInvLayer f 128).map (· * 3303)) := polyIs_of_toNat fun i hi => by
  have hi' : i < 256 := by rw [n_eq] at hi; exact hi
  rw [h i hi, wBlockN_get opIS W (by decide) (Nat.le_refl _) (by omega_using [n_eq]) hi, map_mul_get _ hi,
    nttInvLayer_get f (by decide) (by decide) hi']
  by_cases e : i < 128
  · simp only [ite_eq_left (show 0 ≤ i ∧ i < 0 + 128 by omega_arith),
      ite_eq_left (show i % (2 * 128) < 128 by omega_arith)]
    have h0 := hr i hi'
    have h1 := hr (i + 128) (by omega_arith)
    rw [(opIS_residue _ _ _ h0.1 h1.1).1, h0.2, h1.2]
  · simp only [ite_eq_right (show ¬ (0 ≤ i ∧ i < 0 + 128) by omega_arith),
      ite_eq_left (show 0 + 128 ≤ i ∧ i < 0 + 128 + 128 by omega_arith),
      ite_eq_right (show ¬ i % (2 * 128) < 128 by omega_arith),
      show 256 / 128 - 1 - i / (2 * 128) = 1 by omega_arith]
    have h0 := hr (i - 128) (by omega_arith)
    have h1 := hr i hi'
    rw [(opIS_residue _ _ _ h0.1 h1.1).2, h0.2, h1.2]

section
variable {s : State} {x : BitVec 64}

theorem lastI_ok (h5 : s.gpr .a2 = x) (h4 : s.gpr .a4 = 1652) (h17 : s.gpr .a7 = 3303)
    (h8 : s.gpr .a5 = 5541226816974932) (h9 : s.gpr .a6 = 3329) (h12 : s.gpr .t5 = 213056)
    (ia : InRegions (s.rd ++ s.wr) x 4) (ib : InRegions (s.rd ++ s.wr) (x + BitVec.ofNat 64 512) 4)
    (oa : InRegions s.wr x 4) (ob : InRegions s.wr (x + BitVec.ofNat 64 512) 4) (ax : x.toNat % 4 = 0)
    (ay : (x + BitVec.ofNat 64 512).toNat % 4 = 0) :
    WP isa (.block lastIBody) s fun s' =>
      s'.gpr .a2 = x + 4 ∧ s'.gpr .a3 = s.gpr .a3 ∧ s'.gpr .a0 = s.gpr .a0 ∧
      s'.gpr .a4 = 1652 ∧ s'.gpr .a7 = 3303 ∧ s'.gpr .a5 = 5541226816974932 ∧ s'.gpr .a6 = 3329 ∧
      s'.gpr .t5 = 213056 ∧ (∀ r ∈ kept, s'.gpr r = s.gpr r) ∧
      s'.rd = s.rd ∧ s'.wr = s.wr ∧ s'.sp = s.sp ∧
      s'.mem = (s.mem.writeW x ((redM (((s.mem.readW x 32).setWidth 64 +
          (s.mem.readW (x + BitVec.ofNat 64 512) 32).setWidth 64) * 3303)).setWidth 32)).writeW
          (x + BitVec.ofNat 64 512)
        ((redM (1652 * ((s.mem.readW (x + BitVec.ofNat 64 512) 32).setWidth 64 -
          (s.mem.readW x 32).setWidth 64 + 213056))).setWidth 32) := by
  rw [show lastIBody = ([.load .w .t2 .a2 0, .load .w .t0 .a2 512, .add .t3 .t2 .t0, .mul .t3 .t3 .a7] :
      List Instr) ++ (reduceM .t3 .t4 ++ (([.store .w .t3 .a2 0, .sub .t0 .t0 .t2, .add .t0 .t0 .t5,
      .mul .t0 .a4 .t0] : List Instr) ++ (reduceM .t0 .t4 ++ ([.store .w .t0 .a2 512, .addi .a2 .a2 4] :
      List Instr)))) by
    simp only [lastIBody, List.cons_append, List.nil_append, List.append_assoc]]
  refine WP.block_append ?_
  crun [h5, h17, ia, ib, ax, ay]
  refine reduceM_ok (by decide) (by decide) (by decide) (by simp [h8]) (by simp [h9]) fun s₁ k₁ => ?_
  have g₁ := k₁.other
  refine WP.block_append ?_
  crun [k₁.gpr, g₁, k₁.mem, k₁.rd, k₁.wr, h5, h4, h12, oa, ax]
  refine reduceM_ok (by decide) (by decide) (by decide) (by simp [g₁, h8]) (by simp [g₁, h9]) fun s₂ k₂ => ?_
  have g₂ := k₂.other
  crun [kept, k₂.gpr, g₂, k₂.mem, k₂.rd, k₂.wr, k₂.sp, k₁.gpr, g₁, k₁.mem, k₁.rd, k₁.wr, k₁.sp,
    h4, h5, h8, h9, h12, h17, oa, ob, ax, ay,
    List.forall_mem_cons, List.not_mem_nil, false_imp_iff, List.cons_append, List.nil_append]
  all_goals simp [Mem.writeW, Mem.readW, Mem.read]

end

theorem wBlockN_zero (op : Word → Word → Zq → Word × Word) (W : WPoly) (len k st : Nat) :
    wBlockN op W len k st 0 = W := rfl

/-- After `t` inverse butterflies of the last layer, from `W`. -/
structure SInv (s₀ : State) (m₁ : Mem) (W : WPoly) (t : Nat) (s : State) : Prop where
  env : Env 213056 s₀ m₁ s
  a2 : s.gpr .a2 = F s₀ + BitVec.ofNat 64 (4 * t)
  a3 : s.gpr .a3 = F s₀ + BitVec.ofNat 64 512
  a4 : s.gpr .a4 = 1652
  a7 : s.gpr .a7 = 3303
  poly : LP s.mem (F s₀) (wBlockN opIS W 128 1 0 t)

theorem sstep {s₀ : State} (hp : Pre s₀) {m₁ : Mem} {W : WPoly} {t : Nat} (ht : t < 128) {s : State}
    (h : SInv s₀ m₁ W t s) :
    WP isa (.block lastIBody) s fun s' =>
      SInv s₀ m₁ W (t + 1) s' ∧ (s'.gpr .a2 != s'.gpr .a3) = decide (t + 1 ≠ 128) := by
  have ea : F s₀ + BitVec.ofNat 64 (4 * t) = coeffAddr (F s₀) t := rfl
  have eb : F s₀ + BitVec.ofNat 64 (4 * t) + BitVec.ofNat 64 512 = coeffAddr (F s₀) (t + 128) := by
    rw [ptr_add, show 4 * t + 512 = 4 * (t + 128) by omega_arith]
  have ca := coeff_contains (F s₀) (i := t) (by rw [n_eq]; omega_arith)
  have cb := coeff_contains (F s₀) (i := t + 128) (by rw [n_eq]; omega_arith)
  have va := h.poly t (by rw [n_eq]; omega_arith)
  have vb := h.poly (t + 128) (by rw [n_eq]; omega_arith)
  have hB : wBlockN opIS W 128 1 0 (t + 1) = wbfly opIS (wBlockN opIS W 128 1 0 t) t 128 (zeta 1) := by
    rw [show wBlockN opIS W 128 1 0 (t + 1) = wbfly opIS (wBlockN opIS W 128 1 0 t) (0 + t) 128 (zeta 1)
      from foldl_range'_succ _ _ _ _, Nat.zero_add]
  refine WP.mono (lastI_ok h.a2 h.a4 h.a7 h.env.a5 h.env.a6 h.env.t5
    (by rw [ea]; exact h.env.inR hp ca) (by rw [eb]; exact h.env.inR hp cb)
    (by rw [ea]; exact h.env.inW hp ca) (by rw [eb]; exact h.env.inW hp cb)
    (align4_add hp.alF _) (by rw [eb]; exact align4_add hp.alF _))
    fun s' ⟨r5, r6, r3, r7, r17, r8, r9, r12, kp, rd, wr, sp, m⟩ =>
      ⟨⟨⟨r3.trans h.env.a0, r8, r9, r12, fun r hr => (kp r hr).trans (h.env.kept r hr),
        rd.trans h.env.rd, wr.trans h.env.wr, sp.trans h.env.sp, ?_⟩, ?_, r6.trans h.a3, r7, r17, ?_⟩, ?_⟩
  · rw [m, eb, ea]
    exact (h.env.frame.writeW (List.mem_singleton_self _) _ ca).writeW (List.mem_singleton_self _) _ cb
  · rw [r5]; exact ptr_succ _ 4 _
  · rw [m, eb, ea, ← coeffAt_eq, ← coeffAt_eq, w64_load va, w64_load vb, hB]
    exact lp_ibfly h.poly (by decide) (by rw [n_eq]; omega_arith) _ (toW_store _) (toW_store _)
  · have e2 : s'.gpr .a2 = F s₀ + BitVec.ofNat 64 (4 * (t + 1)) := by rw [r5]; exact ptr_succ _ 4 _
    rw [e2, r6, h.a3, ptr_bne _ (by omega_arith) (by omega_arith)]
    exact decide_eq_decide.mpr ⟨fun e e' => e (by omega_arith), fun e e' => e (by omega_arith)⟩

/-! ## Setup, the middle and the end -/

theorem tail_ok {s : State} :
    WP isa (.block (constsM ++ ([.lui .t5 0x34, .addi .t5 .t5 64] : List Instr) ++
      ([.addi .a0 .a0 1024, .addi .a1 .a1 508] : List Instr))) s
      fun s' => s'.gpr .a0 = s.gpr .a0 + BitVec.ofNat 64 1024 ∧ s'.gpr .a1 = s.gpr .a1 + 508 ∧
        s'.gpr .a5 = 5541226816974932 ∧ s'.gpr .a6 = 3329 ∧ s'.gpr .t5 = 213056 ∧
        (∀ r ∈ kept, s'.gpr r = s.gpr r) ∧ s'.mem = s.mem ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧ s'.sp = s.sp := by
  simp only [constsM, loadM, liq, Nat.reduceLT, ite_false, List.cons_append, List.nil_append,
    Int.reduceSub, Int.reduceNeg, Int.cast_ofNat_Int]
  crun [kept, List.forall_mem_cons, List.not_mem_nil, false_imp_iff]
  all_goals decide

theorem setup_ok {s₀ : State} (hp : Pre s₀) :
    WP isa (.block (table zetaTable .a1 ++ constsM ++ ([.lui .t5 0x34, .addi .t5 .t5 64] : List Instr) ++
      ([.addi .a0 .a0 1024, .addi .a1 .a1 508] : List Instr))) s₀
      fun s => Setup s₀ s.mem ∧ LInv s₀ s.mem 0 s := by
  rw [List.append_assoc, List.append_assoc, WP.block_append_iff, ← List.append_assoc]
  refine WP.mono (setup_base hp) fun s₂ ⟨hm, e, rd, wr, sp⟩ => ?_
  refine WP.mono tail_ok fun s ⟨r3, r4, r8, r9, r12, kp, m, rd', wr', sp'⟩ => ?_
  rw [m]
  refine ⟨hm, ⟨⟨by rw [r3, e .a0 (by decide) (by decide)], r8, r9, r12, fun r hr => ?_, rd'.trans rd,
    wr'.trans wr, sp'.trans sp, by rw [m]; exact Frame.refl _ _⟩,
    by rw [r4, e .a1 (by decide) (by decide)]; rfl, m ▸ lp_lift hm.poly⟩⟩
  rw [kp r hr, e r (by revert r hr; decide) (by revert r hr; decide)]

/-- The block before the last layer: its constants, `a2 = f`, `a3 = f + 512`. -/
theorem mid_ok {s : State} :
    WP isa (.block (liq .a4 zetaInvScaled ++ liq .a7 3303 ++
      ([.addi .a2 .a0 (-1024), .addi .a3 .a0 (-512)] : List Instr))) s
      fun s' => s'.gpr .a4 = 1652 ∧ s'.gpr .a7 = 3303 ∧ s'.gpr .a2 = s.gpr .a0 - 1024 ∧
        s'.gpr .a3 = s.gpr .a0 - 512 ∧ s'.gpr .a0 = s.gpr .a0 ∧ s'.gpr .a5 = s.gpr .a5 ∧
        s'.gpr .a6 = s.gpr .a6 ∧ s'.gpr .t5 = s.gpr .t5 ∧ (∀ r ∈ kept, s'.gpr r = s.gpr r) ∧ s'.mem = s.mem ∧
        s'.rd = s.rd ∧ s'.wr = s.wr ∧ s'.sp = s.sp := by
  simp only [liq, zetaInvScaled, Nat.reduceLT, ite_true, ite_false, List.cons_append, List.nil_append,
    Int.reduceSub, Int.reduceNeg, Int.cast_ofNat_Int]
  crun [kept, List.forall_mem_cons, List.not_mem_nil, false_imp_iff]
  all_goals decide

theorem correct {s₀ : State} (hp : Pre s₀) :
    WP isa nttInv s₀ fun s => (∀ r ∈ preserved, s.gpr r = s₀.gpr r) ∧ s.sp = s₀.sp ∧
      s.gpr .ra = s₀.gpr .ra ∧ PolyIs s.mem (F s₀) (Spec.MlKem.nttInv (P s₀)) := by
  refine WP.seq (WP.mono (setup_ok hp) fun s₁ ⟨hm, h₁⟩ => ?_)
  refine WP.seq (WP.mono (layers_ok hp hm 6 0 rfl s₁ h₁) fun s h => ?_)
  refine WP.seq (WP.mono mid_ok fun s₂ ⟨r4, r7, r5, r6, r3, r8, r9, r12, kp, m, rd, wr, sp⟩ => ?_)
  refine wp_loop_ne (SInv s₀ s₁.mem (nttLIB 6 (lift (P s₀)))) (N := 128) (by decide)
    (fun t ht s h => sstep hp ht h) (fun s' h' => ⟨fun r hr => h'.env.kept r (preserved_sub r hr), h'.env.sp,
      h'.env.kept .ra (by decide), by
        rw [nttInv_eq_nttInvL, show nttInvL 7 (P s₀) = nttInvLayer (nttInvL 6 (P s₀)) 128 from
          nttInvL_succ _ (by decide)]
        exact last_full (nttLIB_rel (P s₀) 6 (by decide)) h'.poly⟩) ?_
  refine ⟨⟨r3.trans h.env.a0, r8.trans h.env.a5, r9.trans h.env.a6, r12.trans h.env.t5,
    fun r hr => (kp r hr).trans (h.env.kept r hr), rd.trans h.env.rd,
    wr.trans h.env.wr, sp.trans h.env.sp, m ▸ h.env.frame⟩, ?_, ?_, r4, r7, ?_⟩
  · rw [r5, h.env.a0, show (1024 : BitVec 64) = BitVec.ofNat 64 1024 from rfl, BitVec.add_sub_cancel]; simp
  · rw [r6, h.env.a0]
    generalize F s₀ = p
    bv_omega
  · rw [m, wBlockN_zero]
    exact h.poly

end VG.Proof.MlKem.RISCV64.NttInv
