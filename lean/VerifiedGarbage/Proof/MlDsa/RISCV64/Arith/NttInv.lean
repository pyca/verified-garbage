module

public import VerifiedGarbage.Proof.MlDsa.RISCV64.Arith.Ntt
import VerifiedGarbage.Proof.MlKem.RISCV64.Common
import VerifiedGarbage.Proof.MlKem.RISCV64.Add
import VerifiedGarbage.Proof.MlDsa.RISCV64.Arith.AddSub
import VerifiedGarbage.Proof.Framework.RISCV64.Run
import VerifiedGarbage.Proof.Framework.RISCV64.Exec
import VerifiedGarbage.Proof.Framework.RISCV64.Steps
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Offset
import all Init.Data.Nat.Bitwise.Basic
meta import VerifiedGarbage.Proof.MlDsa.RISCV64.Arith.Ntt
meta import VerifiedGarbage.Proof.MlKem.RISCV64.Common
meta import VerifiedGarbage.Proof.MlKem.RISCV64.Add
meta import VerifiedGarbage.Proof.MlDsa.RISCV64.Arith.AddSub
meta import VerifiedGarbage.Proof.Framework.RISCV64.Run
meta import VerifiedGarbage.Proof.Framework.RISCV64.Exec
meta import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.Framework.Offset
meta import Init.Data.Nat.Bitwise.Basic

/-!
# ML-DSA on RISC-V: `vg_mldsa_inv_ntt`

As `vg_mldsa_ntt` (`Ntt.lean`),
with the lazy inverse butterflies (`ibfly_ok`, `lp_ibfly`, `Lazy.lean`'s
`opIB`), the table of the negated zetas read from `m = 255` down, and the
layers with `len = 2^ℓ` but the last, which leave words less than `128 q`
congruent to the specification's (`nttLIB_rel`); then the last layer's loop
(`SInv`, `sstep`), whose inverse butterflies also multiply by
`8347681 = 256⁻¹ mod q` and reduce (`opIS`, `opIS_residue`), which gives the
specification's `NTT⁻¹` (`last_full`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.RISCV64.Arith.NttInv

open VG VG.RISCV64 VG.Impl.MlDsa.RISCV64.Arith
open VG.Impl.MlKem.RISCV64 (fixup)
open VG.Spec.MlDsa
open VG.Proof.MlDsa.Arith
open VG.Proof.MlDsa.RISCV64.Arith
open VG.Proof.MlDsa.RISCV64.Arith.Ntt (F S P Pre Env Env.inW Env.inR Env.inRS bpost_ok lpre_ok sub_low satState
  LPoly len_mem wp_loop_ne ptr_bne)
open VG.Proof.MlDsa.RISCV64.Arith.Lazy (LP lp_writeW lp_lift w64 w64_load toW toW_store z64 opIB opIBn layerIB
  Rel lift residue layerIB_rel)

/-- The inverse butterflies of a block, on words. -/
abbrev iblk : LPoly → Nat → Nat → Nat → Nat → LPoly := fun f len k st t =>
  VG.Proof.MlDsa.Arith.Lazy.blockN (VG.Proof.MlDsa.Arith.Lazy.bfly opIBn) f len (zetas k) st t
open VG.Proof.MlKem.RISCV64 (wp_loop_nz count_sub count_nz ptr_succ ptr_add ptr_ne lsr2 align4_add
  toNat_setWidth64 setWidth64_ofNat kept preserved_sub)

/-! ## Values -/

/-- An inverse butterfly writes `f[j]`, then `f[j + len]`. -/
theorem lp_ibfly {op : VG.Proof.MlDsa.Arith.Lazy.Word → VG.Proof.MlDsa.Arith.Lazy.Word → Zq →
      VG.Proof.MlDsa.Arith.Lazy.Word × VG.Proof.MlDsa.Arith.Lazy.Word}
    {m : Mem} {F : Addr} {W : LPoly} (h : LP m F W) {j len : Nat} (hl : 0 < len)
    (hj : j + len < n) (z : Zq) {v₁ v₂ : BitVec 32} (h₁ : v₁.toNat = (op W[j]! W[j + len]! z).1.val)
    (h₂ : v₂.toNat = (op W[j]! W[j + len]! z).2.val) :
    LP ((m.writeW (coeffAddr F j) v₁).writeW (coeffAddr F (j + len)) v₂) F
      (VG.Proof.MlDsa.Arith.Lazy.bfly op W j len z) := by
  intro i hi
  rw [VG.Proof.MlDsa.Arith.Lazy.bfly_get _ _ hl hj _ hi, coeffAt_writeW _ _ hi hj,
    coeffAt_writeW _ _ hi (by omega_arith)]
  by_cases e2 : j + len = i
  · subst e2; rw [ite_eq_left rfl, ite_eq_right (by omega_arith), ite_eq_left rfl, h₂]
  · rw [ite_eq_right e2, ite_eq_right (Ne.symm e2)]
    by_cases e1 : j = i
    · subst e1; rw [ite_eq_left rfl, ite_eq_left rfl, h₁]
    · rw [ite_eq_right e1, ite_eq_right (Ne.symm e1), h i hi]

/-! ## The inverse butterfly -/

section
variable {s : State} {x z : BitVec 64} {o : Nat}

theorem ibfly_ok (ho : o < 2048) (h5 : s.gpr .a2 = x) (h7 : s.gpr .a4 = z) (h8 : s.gpr .a5 = 2201172575745)
    (h9 : s.gpr .a6 = 8380417) (h12 : s.gpr .t5 = 1072693376)
    (ia : InRegions (s.rd ++ s.wr) x 4) (ib : InRegions (s.rd ++ s.wr) (x + BitVec.ofNat 64 o) 4)
    (oa : InRegions s.wr x 4) (ob : InRegions s.wr (x + BitVec.ofNat 64 o) 4) (ax : x.toNat % 4 = 0)
    (ay : (x + BitVec.ofNat 64 o).toNat % 4 = 0) :
    WP isa (.block (ibflyBody o)) s fun s' =>
      s'.gpr .a2 = x + 4 ∧ s'.gpr .a3 = s.gpr .a3 ∧ s'.gpr .a0 = s.gpr .a0 ∧
      s'.gpr .a1 = s.gpr .a1 ∧ s'.gpr .a4 = z ∧ s'.gpr .a5 = 2201172575745 ∧ s'.gpr .a6 = 8380417 ∧
      s'.gpr .t5 = 1072693376 ∧ (∀ r ∈ kept, s'.gpr r = s.gpr r) ∧
      s'.rd = s.rd ∧ s'.wr = s.wr ∧ s'.sp = s.sp ∧
      s'.mem = (s.mem.writeW x (((s.mem.readW x 32).setWidth 64 +
          (s.mem.readW (x + BitVec.ofNat 64 o) 32).setWidth 64).setWidth 32)).writeW (x + BitVec.ofNat 64 o)
        ((barv (z * ((s.mem.readW x 32).setWidth 64 - (s.mem.readW (x + BitVec.ofNat 64 o) 32).setWidth 64 +
          1072693376))).setWidth 32) := by
  rw [show ibflyBody o = ([.load .w .t2 .a2 0, .load .w .t0 .a2 o, .add .t3 .t2 .t0, .store .w .t3 .a2 0,
      .sub .t0 .t2 .t0, .add .t0 .t0 .t5, .mul .t0 .a4 .t0] : List Instr) ++
    (barrett .t0 .t3 ++ ([.store .w .t0 .a2 o, .addi .a2 .a2 4] : List Instr)) by
      simp only [ibflyBody, List.cons_append, List.nil_append]]
  refine WP.block_append ?_
  crun [ho, h5, h7, h12, ia, ib, oa, ax, ay]
  refine barrett_ok (by decide) (by decide) (by simp [h8]) (by simp [h9]) fun s' k => ?_
  have g := k.other
  crun [ho, kept, k.gpr, g, k.mem, k.rd, k.wr, k.sp, h5, h7, h8, h9, h12, oa, ob, ax, ay,
    List.forall_mem_cons, List.not_mem_nil, false_imp_iff, List.cons_append, List.nil_append]
  simp [Mem.writeW, Mem.readW, Mem.read]

end

/-! ## Loops -/

/-- What the setup leaves in memory `m₁`. -/
structure Setup (s₀ : State) (m₁ : Mem) : Prop where
  tab : ∀ j < 256, m₁.readW (S s₀ + BitVec.ofNat 64 (4 * j)) 32 = BitVec.ofNat 32 (negZetaTab j)
  poly : PolyIs m₁ (F s₀) (P s₀)

/-- After `t` inverse butterflies of the block from `st` with the zeta
`-zetas k` of the layer with `len`, from `Q`: the zeta pointer is at
`k - 1`, and `a3` at the end of the block's first half. -/
structure FInv (s₀ : State) (m₁ : Mem) (Q : LPoly) (len k st : Nat) (t : Nat) (s : State) : Prop where
  env : Env 1072693376 s₀ m₁ s
  a1 : s.gpr .a1 = S s₀ + BitVec.ofNat 64 (4 * (k - 1))
  a2 : s.gpr .a2 = F s₀ + BitVec.ofNat 64 (4 * (st + t))
  a3 : s.gpr .a3 = F s₀ + BitVec.ofNat 64 (4 * (st + len))
  a4 : s.gpr .a4 = BitVec.ofNat 64 (-zetas k).val
  poly : LP s.mem (F s₀) (iblk Q len k st t)

theorem fstep {s₀ : State} (hp : Pre s₀) {m₁ : Mem} {Q : LPoly} {len k st t : Nat} (hl : 0 < len)
    (ho : 4 * len < 2048) (hs : st + 2 * len ≤ 256) (ht : t < len) {s : State} (h : FInv s₀ m₁ Q len k st t s) :
    WP isa (.block (ibflyBody (4 * len))) s fun s' =>
      FInv s₀ m₁ Q len k st (t + 1) s' ∧ (s'.gpr .a2 != s'.gpr .a3) = decide (t + 1 ≠ len) := by
  have ea : F s₀ + BitVec.ofNat 64 (4 * (st + t)) = coeffAddr (F s₀) (st + t) := rfl
  have eb : F s₀ + BitVec.ofNat 64 (4 * (st + t)) + BitVec.ofNat 64 (4 * len) =
      coeffAddr (F s₀) (st + t + len) := by
    rw [ptr_add, show 4 * (st + t) + 4 * len = 4 * (st + t + len) by omega_arith]
  have ca := coeff_contains (F s₀) (i := st + t) (by rw [n_eq]; omega_arith)
  have cb := coeff_contains (F s₀) (i := st + t + len) (by rw [n_eq]; omega_arith)
  have va := h.poly (st + t) (by rw [n_eq]; omega_arith)
  have vb := h.poly (st + t + len) (by rw [n_eq]; omega_arith)
  refine WP.mono (ibfly_ok ho h.a2 h.a4 h.env.a5 h.env.a6 h.env.t5
    (by rw [ea]; exact h.env.inR hp ca) (by rw [eb]; exact h.env.inR hp cb)
    (by rw [ea]; exact h.env.inW hp ca) (by rw [eb]; exact h.env.inW hp cb)
    (align4_add hp.alF _) (by rw [eb]; exact align4_add hp.alF _))
    fun s' ⟨r5, r6, r3, r4, r7, r8, r9, r12, kp, rd, wr, sp, m⟩ =>
      ⟨⟨⟨r3.trans h.env.a0, r8, r9, r12, fun r hr => (kp r hr).trans (h.env.kept r hr),
        rd.trans h.env.rd, wr.trans h.env.wr, sp.trans h.env.sp, ?_⟩, r4.trans h.a1, ?_, r6.trans h.a3, r7,
        ?_⟩, ?_⟩
  · rw [m, eb, ea]
    exact (h.env.frame.writeW (List.mem_singleton_self _) _ ca).writeW (List.mem_singleton_self _) _ cb
  · rw [r5, ← Nat.add_assoc]; exact ptr_succ _ 4 _
  · rw [m, eb, ea, ← coeffAt_eq, ← coeffAt_eq, w64_load va, w64_load vb,
      show iblk Q len k st (t + 1) = VG.Proof.MlDsa.Arith.Lazy.bfly opIBn (iblk Q len k st t) (st + t) len (zetas k)
        from VG.Proof.MlDsa.Arith.Lazy.blockN_succ _ _ _ _ _ _]
    exact lp_ibfly h.poly hl (by rw [n_eq]; omega_arith) _ (toW_store _) (toW_store _)
  · have e2 : s'.gpr .a2 = F s₀ + BitVec.ofNat 64 (4 * (st + t + 1)) := by rw [r5]; exact ptr_succ _ 4 _
    rw [e2, r6, h.a3, ptr_bne _ (by omega_arith) (by omega_arith)]
    exact decide_eq_decide.mpr ⟨fun e e' => e (by omega_arith), fun e e' => e (by omega_arith)⟩

/-! ## Blocks -/

section
variable {s : State} {x4 x5 : BitVec 64} {o : Nat}

/-- The start of a block: its zeta, and the end of its first half. -/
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

/-- After `c` blocks of the layer with `len` and `nb` blocks, from `Q`. -/
structure BInv (s₀ : State) (m₁ : Mem) (Q : LPoly) (len nb : Nat) (c : Nat) (s : State) : Prop where
  env : Env 1072693376 s₀ m₁ s
  a1 : s.gpr .a1 = S s₀ + BitVec.ofNat 64 (4 * (2 * nb - 1 - c))
  a2 : s.gpr .a2 = F s₀ + BitVec.ofNat 64 (4 * (2 * len * c))
  poly : LP s.mem (F s₀) (VG.Proof.MlDsa.Arith.Lazy.layF iblk Q len (fun c => 256 / len - 1 - c) c)

theorem bstep {s₀ : State} (hp : Pre s₀) {m₁ : Mem} (hm : Setup s₀ m₁) {Q : LPoly} {len nb c : Nat}
    (hl : 0 < len) (ho : 4 * len < 2048) (hnb : len * nb = 128) (hc : c < nb) {s : State}
    (h : BInv s₀ m₁ Q len nb c s) :
    WP isa (nttInvBlockCode (4 * len)) s fun s' =>
      BInv s₀ m₁ Q len nb (c + 1) s' ∧ (s'.gpr .a2 != s'.gpr .a0) = decide (c + 1 ≠ nb) := by
  have hdiv : 256 / len = 2 * nb := by
    rw [show 256 = len * (2 * nb) by rw [Nat.mul_left_comm, hnb], Nat.mul_div_cancel_left _ hl]
  have hlc : len * (c + 1) ≤ len * nb := Nat.mul_le_mul_left _ hc
  rw [Nat.mul_add, Nat.mul_one] at hlc
  have e2 : 2 * len * c = 2 * (len * c) := Nat.mul_assoc _ _ _
  have hnb1 : nb ≤ 128 := by
    have : nb ≤ len * nb := Nat.le_mul_of_pos_left nb hl
    omega_arith
  have hk : 2 * nb - 1 - c < 256 := by omega_arith
  have cS : (polyRegion (S s₀)).Contains (S s₀ + BitVec.ofNat 64 (4 * (2 * nb - 1 - c))) 4 :=
    Offset.contains_base _ (by omega_arith) (by omega_arith)
  have vz : (s.mem.readW (S s₀ + BitVec.ofNat 64 (4 * (2 * nb - 1 - c))) 32).setWidth 64 =
      BitVec.ofNat 64 (-zetas (256 / len - 1 - c)).val := by
    have ez : negZetaTab (2 * nb - 1 - c) = (-zetas (2 * nb - 1 - c)).val := negZetaNat_eq _
    rw [h.env.frame.readW cS (fun r hr => by rw [List.mem_singleton] at hr; subst hr; exact hp.disj.symm)
      (by decide), hm.tab _ hk, hdiv, ez, setWidth64_ofNat (by have := val_lt (-zetas (2 * nb - 1 - c)); omega_arith)]
  refine WP.seq (WP.mono (bpre_ok ho h.a1 h.a2 (h.env.inRS hp cS) (align4_add (by have := hp.alS; omega_using [this]) _))
    fun s₁ ⟨r7, r4, r6, r5, r3, r8, r9, r12, kp, m, rd, wr, sp⟩ => WP.seq ?_)
  have h₁ : FInv s₀ m₁ (VG.Proof.MlDsa.Arith.Lazy.layF iblk Q len (fun c => 256 / len - 1 - c) c) len
      (256 / len - 1 - c) (2 * len * c) 0 s₁ := by
    refine ⟨⟨r3.trans h.env.a0, r8.trans h.env.a5, r9.trans h.env.a6, r12.trans h.env.t5,
      fun r hr => (kp r hr).trans (h.env.kept r hr), rd.trans h.env.rd,
      wr.trans h.env.wr, sp.trans h.env.sp, m ▸ h.env.frame⟩, ?_, ?_, ?_, ?_, m ▸ h.poly⟩
    · rw [r4, hdiv, show 4 * (2 * nb - 1 - c) = 4 * (2 * nb - 1 - c - 1) + 4 by omega_arith, BitVec.ofNat_add,
        ← BitVec.add_assoc]
      exact BitVec.add_sub_cancel _ _
    · rw [r5, Nat.add_zero]
    · rw [r6, ptr_add, show 4 * (2 * len * c) + 4 * len = 4 * (2 * len * c + len) by omega_arith]
    · rw [r7, vz]
  refine wp_loop_ne (FInv s₀ m₁ (VG.Proof.MlDsa.Arith.Lazy.layF iblk Q len (fun c => 256 / len - 1 - c) c) len
    (256 / len - 1 - c) (2 * len * c)) hl (fun t ht s h => fstep hp hl ho (by omega_arith) ht h)
    (fun s₂ h₂ => ?_) h₁
  refine WP.mono (bpost_ok ho h₂.a2) fun s' ⟨r5, r3, r4, r8, r9, r12, kp, m, rd, wr, sp⟩ =>
    ⟨⟨⟨r3.trans h₂.env.a0, r8.trans h₂.env.a5, r9.trans h₂.env.a6, r12.trans h₂.env.t5,
      fun r hr => (kp r hr).trans (h₂.env.kept r hr), rd.trans h₂.env.rd,
      wr.trans h₂.env.wr, sp.trans h₂.env.sp, m ▸ h₂.env.frame⟩, ?_, ?_, ?_⟩, ?_⟩
  · rw [r4, h₂.a1, hdiv, show 2 * nb - 1 - c - 1 = 2 * nb - 1 - (c + 1) by omega_arith]
  · rw [r5, ptr_add]; congr 2; rw [Nat.mul_succ]; omega_arith
  · rw [m, VG.Proof.MlDsa.Arith.Lazy.layF, foldl_range_succ, ← VG.Proof.MlDsa.Arith.Lazy.layF]
    exact h₂.poly
  · rw [r5, r3, h₂.env.a0, ptr_add, show (1024 : Nat) = 4 * 256 from rfl,
      ptr_bne _ (by omega_arith) (by omega_arith)]
    refine decide_eq_decide.mpr ⟨fun e e' => e ?_, fun e e' => e ?_⟩
    · subst e'; rw [Nat.mul_add, Nat.mul_one] at *; omega_arith
    · have : len * (c + 1) = len * nb := by rw [Nat.mul_add, Nat.mul_one]; omega_arith
      exact Nat.eq_of_mul_eq_mul_left hl this

/-! ## Layers -/

/-- The first `ℓ` layers of `NTT⁻¹`. -/
def nttInvL (ℓ : Nat) (w : Poly) : Poly := (nttInvLens.take ℓ).foldl nttInvLayer w

theorem nttInvL_succ (w : Poly) {ℓ : Nat} (hℓ : ℓ < 8) :
    nttInvL (ℓ + 1) w = nttInvLayer (nttInvL ℓ w) (2 ^ ℓ) := by
  have e : nttInvLens[ℓ]'(by simp [nttInvLens]; omega_arith) = 2 ^ ℓ := by
    revert ℓ; decide
  unfold nttInvL
  rw [List.take_add_one, List.foldl_append, List.getElem?_eq_getElem (by simp [nttInvLens]; omega_arith), e]
  rfl

theorem nttInv_eq_nttInvL (w : Poly) : nttInv w = (nttInvL 8 w).map (· * 8347681) := by
  rw [nttInv_eq_layers]; rfl

/-- The first `ℓ` layers of the inverse butterflies on words. -/
def nttLIB (ℓ : Nat) (W : LPoly) : LPoly := (nttInvLens.take ℓ).foldl layerIB W

theorem nttLIB_succ (W : LPoly) {ℓ : Nat} (hℓ : ℓ < 8) : nttLIB (ℓ + 1) W = layerIB (nttLIB ℓ W) (2 ^ ℓ) := by
  have e : nttInvLens[ℓ]'(by simp [nttInvLens]; omega_arith) = 2 ^ ℓ := by
    revert ℓ; decide
  unfold nttLIB
  rw [List.take_add_one, List.foldl_append, List.getElem?_eq_getElem (by simp [nttInvLens]; omega_arith), e]
  rfl

theorem pow_mem : ∀ ℓ < 8, 2 ^ ℓ ∈ [1, 2, 4, 8, 16, 32, 64, 128] ∧ 1 ≤ 2 ^ ℓ ∧ 2 ^ ℓ ≤ 128 := by decide

/-- After `ℓ` layers, words less than `2^ℓ q` congruent to the
specification's. -/
theorem nttLIB_rel (f : Poly) : ∀ ℓ ≤ 8, Rel (2 ^ ℓ) (nttLIB ℓ (lift f)) (nttInvL ℓ f)
  | 0, _ => Lazy.lift_rel f
  | ℓ + 1, h => by
    obtain ⟨m, b1, b2⟩ := pow_mem ℓ (by omega_arith)
    rw [nttLIB_succ _ (by omega_arith), nttInvL_succ _ (by omega_arith), Nat.pow_succ, Nat.mul_comm]
    exact layerIB_rel b1 b2 (nttLIB_rel f ℓ (by omega_arith)) m

/-- What the layers' loops count: layer `ℓ` has `len = 2^ℓ` and
`128 >>> ℓ` blocks. -/
theorem layer_facts : ∀ ℓ < 8, 0 < 2 ^ ℓ ∧ 2 ^ ℓ * (128 >>> ℓ) = 128 ∧ 0 < 128 >>> ℓ ∧
    2 * (128 >>> ℓ) - 1 - (128 >>> ℓ) = 256 >>> (ℓ + 1) - 1 ∧ 2 * (128 >>> ℓ) = 256 >>> ℓ ∧
    128 / 2 ^ ℓ = 128 >>> ℓ ∧ 4 * 2 ^ ℓ < 2048 := by
  decide

/-- The code of layer `ℓ` but the last is the `ℓ`-th of `nttInvOffs`. -/
theorem offs_facts : ∀ ℓ < 7, nttInvOffs.drop ℓ = 4 * 2 ^ ℓ :: nttInvOffs.drop (ℓ + 1) := by
  decide

/-- After `ℓ` layers. -/
structure LInv (s₀ : State) (m₁ : Mem) (ℓ : Nat) (s : State) : Prop where
  env : Env 1072693376 s₀ m₁ s
  a1 : s.gpr .a1 = S s₀ + BitVec.ofNat 64 (4 * (256 >>> ℓ - 1))
  poly : LP s.mem (F s₀) (nttLIB ℓ (lift (P s₀)))

theorem lstep {s₀ : State} (hp : Pre s₀) {m₁ : Mem} (hm : Setup s₀ m₁) {ℓ : Nat} (hℓ : ℓ < 8) {s : State}
    (h : LInv s₀ m₁ ℓ s) :
    WP isa (nttInvLayerCode (4 * 2 ^ ℓ)) s (LInv s₀ m₁ (ℓ + 1)) := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := layer_facts ℓ hℓ
  refine WP.seq (WP.mono (lpre_ok h.env.a0)
    fun s₁ ⟨r5, r3, r4, r8, r9, r12, kp, m, rd, wr, sp⟩ => ?_)
  have h₁ : BInv s₀ m₁ (nttLIB ℓ (lift (P s₀))) (2 ^ ℓ) (128 >>> ℓ) 0 s₁ := by
    refine ⟨⟨r3, r8.trans h.env.a5, r9.trans h.env.a6, r12.trans h.env.t5, fun r hr => (kp r hr).trans (h.env.kept r hr),
      rd.trans h.env.rd, wr.trans h.env.wr, sp.trans h.env.sp, m ▸ h.env.frame⟩,
      by rw [r4, h.a1, Nat.sub_zero, f5], ?_, ?_⟩
    · rw [r5, show (1024 : BitVec 64) = BitVec.ofNat 64 1024 from rfl, BitVec.add_sub_cancel]; simp
    · rw [m]; exact h.poly
  refine wp_loop_ne (BInv s₀ m₁ (nttLIB ℓ (lift (P s₀))) (2 ^ ℓ) (128 >>> ℓ)) f3
    (fun c hc s h => bstep hp hm f1 f7 f2 hc h) (fun s₂ h₂ => ⟨h₂.env, ?_, ?_⟩) h₁
  · rw [h₂.a1, f4]
  · rw [nttLIB_succ _ hℓ, layerIB]
    exact (congrArg (fun b => LP s₂.mem (F s₀) (VG.Proof.MlDsa.Arith.Lazy.layF iblk (nttLIB ℓ (lift (P s₀)))
      (2 ^ ℓ) (fun c => 256 / 2 ^ ℓ - 1 - c) b)) f6).mpr h₂.poly

/-- The layers from `ℓ` on, but the last. -/
theorem layers_ok {s₀ : State} (hp : Pre s₀) {m₁ : Mem} (hm : Setup s₀ m₁) :
    ∀ j ℓ, ℓ + j = 7 → ∀ s, LInv s₀ m₁ ℓ s →
      WP isa (layers nttInvLayerCode (nttInvOffs.drop ℓ)) s (LInv s₀ m₁ 7)
  | 0, ℓ, h, s, hs => by
    obtain rfl : ℓ = 7 := by omega_using [h]
    exact WP.block_nil hs
  | j + 1, ℓ, h, s, hs => by
    have hℓ : ℓ < 7 := by omega_using [h]
    rw [offs_facts ℓ hℓ]
    exact WP.seq (WP.mono (lstep hp hm (by omega_using [hℓ]) hs) fun s' h' =>
      layers_ok hp hm j (ℓ + 1) (by omega_using [h]) s' h')

/-! ## The last layer, scaled by `256⁻¹` -/

/-- What the last layer's inverse butterfly stores: `(x + y) · 256⁻¹` and
`zetaInvScaled · (x − y + 128 q)`, reduced. -/
def opIS (x y : VG.Proof.MlDsa.Arith.Lazy.Word) (_ : Zq) :
    VG.Proof.MlDsa.Arith.Lazy.Word × VG.Proof.MlDsa.Arith.Lazy.Word :=
  (toW (red ((w64 x + w64 y) * 8347681)), toW (red (46690 * (w64 x - w64 y + 1072693376))))

theorem zetaInvScaled_val : (-zetas 1 * (8347681 : Zq)).val = zetaInvScaled := by
  rw [Fin.val_mul, ← negZetaNat_eq]; decide

theorem opIS_values (x y : VG.Proof.MlDsa.Arith.Lazy.Word) (z : Zq) (hx : x.val < 128 * q)
    (hy : y.val < 128 * q) :
    (opIS x y z).1.val = (x.val + y.val) * 8347681 % q ∧
    (opIS x y z).2.val = 46690 * (x.val + 128 * q - y.val) % q := by
  have hx' : (w64 x).toNat = x.val := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by have := x.isLt; omega_using [])
  have hy' : (w64 y).toNat = y.val := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by have := y.isLt; omega_using [])
  have hx2 : x.val < 128 * 8380417 := hx
  have hy2 : y.val < 128 * 8380417 := hy
  have lt : ∀ v : Nat, v % q < 4294967296 := fun v =>
    Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide)
  have e1 : ((w64 x + w64 y) * 8347681).toNat = (x.val + y.val) * 8347681 := by
    rw [BitVec.toNat_mul, BitVec.toNat_add, hx', hy',
      Nat.mod_eq_of_lt (show x.val + y.val < 2 ^ 64 by omega_using [hx2, hy2]),
      show (8347681 : BitVec 64).toNat = 8347681 from rfl]
    exact Nat.mod_eq_of_lt (by omega_using [hx2, hy2])
  have hd : (w64 x - w64 y + 1072693376).toNat = x.val + 1072693376 - y.val := by
    generalize w64 x = X at hx' ⊢
    generalize w64 y = Y at hy' ⊢
    bv_omega
  have e2 : (46690 * (w64 x - w64 y + 1072693376)).toNat = 46690 * (x.val + 1072693376 - y.val) := by
    rw [BitVec.toNat_mul, hd, show (46690 : BitVec 64).toNat = 46690 from rfl]
    exact Nat.mod_eq_of_lt (by omega_using [hx2])
  refine ⟨?_, ?_⟩
  · show (red _).toNat % 4294967296 = _
    rw [red_toNat, e1]; exact Nat.mod_eq_of_lt (lt _)
  · show (red _).toNat % 4294967296 = _
    rw [red_toNat, e2]; exact Nat.mod_eq_of_lt (lt _)

theorem opIS_residue (x y : VG.Proof.MlDsa.Arith.Lazy.Word) (z : Zq) (hx : x.val < 128 * q)
    (hy : y.val < 128 * q) :
    (opIS x y z).1.val = ((residue x + residue y) * 8347681).val ∧
    (opIS x y z).2.val = (zetas 1 * (residue y - residue x) * 8347681).val := by
  have hv := opIS_values x y z hx hy
  refine ⟨?_, ?_⟩
  · rw [hv.1, Fin.val_mul, Fin.val_add, residue, residue, Fin.val_ofNat, Fin.val_ofNat,
      show ((8347681 : Zq)).val = 8347681 from rfl,
      ← Nat.add_mod, Nat.mod_mul_mod]
  · rw [hv.2, show zetas 1 * (residue y - residue x) * 8347681 =
        -zetas 1 * (8347681 : Zq) * (residue x - residue y) by grind,
      Fin.val_mul, zetaInvScaled_val, Fin.val_sub, residue, residue, Fin.val_ofNat, Fin.val_ofNat,
      show zetaInvScaled = 46690 from rfl]
    have hl : (x.val + 128 * q - y.val) % q = (q - y.val % q + x.val % q) % q := by
      rw [q_eq] at hx hy ⊢; omega_using [hy]
    rw [Nat.mul_mod, hl, Nat.mul_mod 46690 ((q - y.val % q + x.val % q) % q), Nat.mod_mod]

/-- After seven layers, words less than `128 q` congruent to the
specification's; the last layer scaled: the specification's `NTT⁻¹`. -/
theorem last_full {m : Mem} {p : Addr} {W : LPoly} {f : Poly} (hr : Rel 128 W f)
    (h : LP m p (VG.Proof.MlDsa.Arith.Lazy.blockN (VG.Proof.MlDsa.Arith.Lazy.bfly opIS) W 128 0 0 128)) :
    PolyIs m p ((nttInvLayer f 128).map (· * 8347681)) := polyIs_of_toNat fun i hi => by
  have hi' : i < 256 := by rw [n_eq] at hi; exact hi
  rw [h i hi, VG.Proof.MlDsa.Arith.Lazy.blockN_bfly_get' opIS W (by decide) (Nat.le_refl _)
      (by rw [n_eq]) hi, map_mul_get _ _ hi, Lazy.nttInvLayer_eq,
    VG.Proof.MlDsa.Arith.layF_get VG.Proof.MlDsa.Arith.nttInvBlk_ok f (by decide) _ (by decide) hi']
  simp only [ite_eq_left (show i < 2 * 128 * (128 / 128) by omega_arith)]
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

theorem lastI_ok (h5 : s.gpr .a2 = x) (h4 : s.gpr .a4 = 46690) (h17 : s.gpr .a7 = 8347681)
    (h8 : s.gpr .a5 = 2201172575745) (h9 : s.gpr .a6 = 8380417) (h12 : s.gpr .t5 = 1072693376)
    (ia : InRegions (s.rd ++ s.wr) x 4) (ib : InRegions (s.rd ++ s.wr) (x + BitVec.ofNat 64 512) 4)
    (oa : InRegions s.wr x 4) (ob : InRegions s.wr (x + BitVec.ofNat 64 512) 4) (ax : x.toNat % 4 = 0)
    (ay : (x + BitVec.ofNat 64 512).toNat % 4 = 0) :
    WP isa (.block lastIBody) s fun s' =>
      s'.gpr .a2 = x + 4 ∧ s'.gpr .a3 = s.gpr .a3 ∧ s'.gpr .a0 = s.gpr .a0 ∧
      s'.gpr .a4 = 46690 ∧ s'.gpr .a7 = 8347681 ∧ s'.gpr .a5 = 2201172575745 ∧ s'.gpr .a6 = 8380417 ∧
      s'.gpr .t5 = 1072693376 ∧ (∀ r ∈ kept, s'.gpr r = s.gpr r) ∧
      s'.rd = s.rd ∧ s'.wr = s.wr ∧ s'.sp = s.sp ∧
      s'.mem = (s.mem.writeW x ((red (((s.mem.readW x 32).setWidth 64 +
          (s.mem.readW (x + BitVec.ofNat 64 512) 32).setWidth 64) * 8347681)).setWidth 32)).writeW
          (x + BitVec.ofNat 64 512)
        ((red (46690 * ((s.mem.readW x 32).setWidth 64 - (s.mem.readW (x + BitVec.ofNat 64 512) 32).setWidth 64 +
          1072693376))).setWidth 32) := by
  rw [show lastIBody = ([.load .w .t2 .a2 0, .load .w .t0 .a2 512, .add .t3 .t2 .t0, .mul .t3 .t3 .a7] :
      List Instr) ++ (reduce .t3 .t4 ++ (([.store .w .t3 .a2 0, .sub .t0 .t2 .t0, .add .t0 .t0 .t5,
      .mul .t0 .a4 .t0] : List Instr) ++ (reduce .t0 .t4 ++ ([.store .w .t0 .a2 512, .addi .a2 .a2 4] :
      List Instr)))) by
    simp only [lastIBody, List.cons_append, List.nil_append, List.append_assoc]]
  refine WP.block_append ?_
  crun [h5, h17, ia, ib, ax, ay]
  refine reduce_ok (by decide) (by decide) (by decide) (by simp [h8]) (by simp [h9]) fun s₁ k₁ => ?_
  have g₁ := k₁.other
  refine WP.block_append ?_
  crun [k₁.gpr, g₁, k₁.mem, k₁.rd, k₁.wr, h5, h4, h12, oa, ax]
  refine reduce_ok (by decide) (by decide) (by decide) (by simp [g₁, h8]) (by simp [g₁, h9]) fun s₂ k₂ => ?_
  have g₂ := k₂.other
  crun [kept, k₂.gpr, g₂, k₂.mem, k₂.rd, k₂.wr, k₂.sp, k₁.gpr, g₁, k₁.mem, k₁.rd, k₁.wr, k₁.sp,
    h4, h5, h8, h9, h12, h17, oa, ob, ax, ay,
    List.forall_mem_cons, List.not_mem_nil, false_imp_iff, List.cons_append, List.nil_append]
  all_goals simp [Mem.writeW, Mem.readW, Mem.read]

end

/-- After `t` inverse butterflies of the last layer, from `W`. -/
structure SInv (s₀ : State) (m₁ : Mem) (W : LPoly) (t : Nat) (s : State) : Prop where
  env : Env 1072693376 s₀ m₁ s
  a2 : s.gpr .a2 = F s₀ + BitVec.ofNat 64 (4 * t)
  a3 : s.gpr .a3 = F s₀ + BitVec.ofNat 64 512
  a4 : s.gpr .a4 = 46690
  a7 : s.gpr .a7 = 8347681
  poly : LP s.mem (F s₀) (VG.Proof.MlDsa.Arith.Lazy.blockN (VG.Proof.MlDsa.Arith.Lazy.bfly opIS) W 128 0 0 t)

theorem sstep {s₀ : State} (hp : Pre s₀) {m₁ : Mem} {W : LPoly} {t : Nat} (ht : t < 128) {s : State}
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
  have hB : VG.Proof.MlDsa.Arith.Lazy.blockN (VG.Proof.MlDsa.Arith.Lazy.bfly opIS) W 128 0 0 (t + 1) =
      VG.Proof.MlDsa.Arith.Lazy.bfly opIS
        (VG.Proof.MlDsa.Arith.Lazy.blockN (VG.Proof.MlDsa.Arith.Lazy.bfly opIS) W 128 0 0 t) t 128 0 := by
    rw [VG.Proof.MlDsa.Arith.Lazy.blockN_succ, Nat.zero_add]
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

/-! ## Setup -/

/-- The table stored in `scratch`. -/
theorem setup_base {s₀ : State} (hp : Pre s₀) :
    WP isa (.block (table negZetaTab .a1)) s₀ fun s =>
      Setup s₀ s.mem ∧ (∀ r, r ≠ .t2 → s.gpr r = s₀.gpr r) ∧ s.rd = s₀.rd ∧ s.wr = s₀.wr ∧
        s.sp = s₀.sp := by
  have fS := hp.fitS
  have wS : ∀ {o k : Nat}, o + k ≤ 1024 → InRegions s₀.wr (S s₀ + BitVec.ofNat 64 o) k := fun h => by
    rw [hp.wr]; exact ⟨_, by simp, Offset.contains_base _ h (by omega_arith)⟩
  have a8 : (s₀.gpr .a1).toNat % 8 = 0 := hp.alS
  refine WP.mono (table_ok negZetaTab negZetaTab_lt (b := .a1) (by decide) rfl
    (by omega_using [a8]) fun k hk => wS (by omega_arith)) fun s₂ h₂ => ?_
  have fr : Frame [polyRegion (S s₀)] s₀.mem s₂.mem := by
    refine h₂.frame.sub fun r hr => ⟨_, List.mem_singleton_self _, ?_⟩
    rw [List.mem_singleton] at hr; subst hr
    exact sub_low _ (by omega_arith)
  exact ⟨⟨fun j hj => h₂.tab j hj, polyIs_frame fr (fun r hr => by
      rw [List.mem_singleton] at hr; subst hr; exact hp.disj) ⟨hp.red, rfl⟩⟩,
    h₂.gpr, h₂.rd, h₂.wr, h₂.sp⟩

/-- `loadImm r (128 q)`, as instructions with their immediates. -/
theorem loadImm_q128 (r : Reg) : loadImm r 1072693376 = [.lui r 0x3FF00, .addi r r 128] := by
  simp only [loadImm, hi20]; rfl

theorem tail_ok {s : State} :
    WP isa (.block (consts ++ loadImm .t5 1072693376 ++
      ([.addi .a0 .a0 1024, .addi .a1 .a1 1020] : List Instr))) s
      fun s' => s'.gpr .a0 = s.gpr .a0 + BitVec.ofNat 64 1024 ∧ s'.gpr .a1 = s.gpr .a1 + BitVec.ofNat 64 1020 ∧
        s'.gpr .a5 = 2201172575745 ∧ s'.gpr .a6 = 8380417 ∧ s'.gpr .t5 = 1072693376 ∧
        (∀ r ∈ kept, s'.gpr r = s.gpr r) ∧ s'.mem = s.mem ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧ s'.sp = s.sp := by
  simp only [consts, loadM_eq, loadImm_q, loadImm_q128, List.cons_append, List.nil_append]
  crun [kept, List.forall_mem_cons, List.not_mem_nil, false_imp_iff]
  all_goals decide

theorem setup_ok {s₀ : State} (hp : Pre s₀) :
    WP isa (.block (table negZetaTab .a1 ++ consts ++ loadImm .t5 1072693376 ++
      ([.addi .a0 .a0 1024, .addi .a1 .a1 1020] : List Instr))) s₀
      fun s => Setup s₀ s.mem ∧ LInv s₀ s.mem 0 s := by
  rw [List.append_assoc, List.append_assoc, WP.block_append_iff, ← List.append_assoc]
  refine WP.mono (setup_base hp) fun s₂ ⟨hm, e, rd, wr, sp⟩ => ?_
  refine WP.mono tail_ok fun s ⟨r3, r4, r8, r9, r12, kp, m, rd', wr', sp'⟩ => ?_
  rw [m]
  refine ⟨hm, ⟨⟨by rw [r3, e .a0 (by decide)], r8, r9, r12, fun r hr => ?_, rd'.trans rd,
    wr'.trans wr, sp'.trans sp, by rw [m]; exact Frame.refl _ _⟩,
    by rw [r4, e .a1 (by decide)]; rfl, m ▸ lp_lift hm.poly⟩⟩
  rw [kp r hr, e r (by revert r hr; decide)]

theorem loadImm_zis (r : Reg) : loadImm r zetaInvScaled = [.lui r 11, .addi r r 1634] := by
  simp only [loadImm, hi20, zetaInvScaled]; rfl

/-- The block before the last layer: its constants, `a2 = f`, `a3 = f + 512`. -/
theorem mid_ok {s : State} :
    WP isa (.block (loadImm .a4 zetaInvScaled ++ loadImm .a7 8347681 ++
      ([.addi .a2 .a0 (-1024), .addi .a3 .a0 (-512)] : List Instr))) s
      fun s' => s'.gpr .a4 = 46690 ∧ s'.gpr .a7 = 8347681 ∧ s'.gpr .a2 = s.gpr .a0 - 1024 ∧
        s'.gpr .a3 = s.gpr .a0 - 512 ∧ s'.gpr .a0 = s.gpr .a0 ∧ s'.gpr .a5 = s.gpr .a5 ∧
        s'.gpr .a6 = s.gpr .a6 ∧ s'.gpr .t5 = s.gpr .t5 ∧ (∀ r ∈ kept, s'.gpr r = s.gpr r) ∧ s'.mem = s.mem ∧
        s'.rd = s.rd ∧ s'.wr = s.wr ∧ s'.sp = s.sp := by
  simp only [loadImm_zis, loadImm_inv, List.cons_append, List.nil_append]
  crun [kept, List.forall_mem_cons, List.not_mem_nil, false_imp_iff]
  all_goals decide

/-! ## Correctness -/

theorem correct {s₀ : State} (hp : Pre s₀) :
    WP isa nttInv s₀ fun s => (∀ r ∈ preserved, s.gpr r = s₀.gpr r) ∧ s.sp = s₀.sp ∧
      s.gpr .ra = s₀.gpr .ra ∧ PolyIs s.mem (F s₀) (Spec.MlDsa.nttInv (P s₀)) := by
  refine WP.seq (WP.mono (setup_ok hp) fun s₁ ⟨hm, h₁⟩ => ?_)
  refine WP.seq (WP.mono (layers_ok hp hm 7 0 rfl s₁ h₁) fun s h => ?_)
  refine WP.seq (WP.mono mid_ok fun s₂ ⟨r7, r17, r5, r6, r3, r8, r9, r12, kp, m, rd, wr, sp⟩ => ?_)
  refine wp_loop_ne (SInv s₀ s₁.mem (nttLIB 7 (lift (P s₀)))) (N := 128) (by decide)
    (fun t ht s h => sstep hp ht h) (fun s' h' => ⟨fun r hr => h'.env.kept r (preserved_sub r hr), h'.env.sp,
      h'.env.kept .ra (by decide), by
        rw [nttInv_eq_nttInvL, show nttInvL 8 (P s₀) = nttInvLayer (nttInvL 7 (P s₀)) 128 from
          nttInvL_succ _ (by decide)]
        exact last_full (nttLIB_rel (P s₀) 7 (by decide)) h'.poly⟩) ?_
  refine ⟨⟨r3.trans h.env.a0, r8.trans h.env.a5, r9.trans h.env.a6, r12.trans h.env.t5,
    fun r hr => (kp r hr).trans (h.env.kept r hr), rd.trans h.env.rd,
    wr.trans h.env.wr, sp.trans h.env.sp, m ▸ h.env.frame⟩, ?_, ?_, r7, r17, ?_⟩
  · rw [r5, h.env.a0, show (1024 : BitVec 64) = BitVec.ofNat 64 1024 from rfl, BitVec.add_sub_cancel]; simp
  · rw [r6, h.env.a0]
    generalize F s₀ = p
    bv_omega
  · rw [m, VG.Proof.MlDsa.Arith.Lazy.blockN_zero]; exact h.poly

/-! ## Verified -/

theorem pre_of {s : State} (h : (Proof.MlDsa.nttInvContract RISCV64.abi).pre s) : Pre s := by
  sig_pre [Proof.MlDsa.nttInvContract, Proof.MlDsa.inPlaceContract, Proof.MlDsa.inPlaceSig, RISCV64.abi,
    RISCV64.argRegs] at h
  obtain ⟨-, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

theorem verified : Verified RISCV64.target nttInv (Proof.MlDsa.nttInvContract RISCV64.abi) := by
  refine ⟨fun s hs => ?_, VG.Proof.MlKem.RISCV64.Add.ctRegs [.a0, .a1] (fun s₁ s₂ h => ?_) (fun s₁ s₂ h => ?_)
    (by taint_decide), ?_⟩
  · obtain ⟨t, s', he, hpres, hsp, hra, h⟩ := correct (pre_of hs)
    refine ⟨t, s', he, ⟨hpres, hsp, hra⟩, ?_⟩
    sig_post [Proof.MlDsa.nttInvContract, Proof.MlDsa.inPlaceContract, Proof.MlDsa.inPlaceSig, RISCV64.abi,
      RISCV64.argRegs]
    exact h
  · sig_pub [Proof.MlDsa.nttInvContract, Proof.MlDsa.inPlaceContract, Proof.MlDsa.inPlaceSig, RISCV64.abi,
      RISCV64.argRegs] at h
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact h.2.1
    · exact h.2.2
  · sig_pub [Proof.MlDsa.nttInvContract, Proof.MlDsa.inPlaceContract, Proof.MlDsa.inPlaceSig, RISCV64.abi,
      RISCV64.argRegs] at h
    exact h.1
  · refine ⟨satState, ?_⟩
    sig_apply_check
    · decide +kernel
    · sig_reduce [Proof.MlDsa.nttInvContract, Proof.MlDsa.inPlaceContract, Proof.MlDsa.inPlaceSig, RISCV64.abi,
        RISCV64.argRegs]
      sig_and_intros
      all_goals first
        | trivial
        | exact AddSub.reduced_zero _
        | decide +kernel

end VG.Proof.MlDsa.RISCV64.Arith.NttInv
