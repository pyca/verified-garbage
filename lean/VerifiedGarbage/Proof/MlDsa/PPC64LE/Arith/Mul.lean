module

public import VerifiedGarbage.Proof.MlDsa.PPC64LE.Arith.Common
public import VerifiedGarbage.Proof.Framework.PPC64LE.Taint
import VerifiedGarbage.Proof.MlKem.PPC64LE.Common
import VerifiedGarbage.Proof.MlKem.PPC64LE.Add
import VerifiedGarbage.Proof.MlDsa.PPC64LE.Arith.AddSub
import VerifiedGarbage.Proof.Framework.PPC64LE.Run
import VerifiedGarbage.Proof.Framework.PPC64LE.Exec
import VerifiedGarbage.Proof.Framework.PPC64LE.Step
import all Init.Data.Nat.Bitwise.Basic
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.MlDsa.PPC64LE.Arith.Common
meta import VerifiedGarbage.Proof.Framework.PPC64LE.Taint
meta import VerifiedGarbage.Proof.MlKem.PPC64LE.Common
meta import VerifiedGarbage.Proof.MlKem.PPC64LE.Add
meta import VerifiedGarbage.Proof.MlDsa.PPC64LE.Arith.AddSub
meta import VerifiedGarbage.Proof.Framework.PPC64LE.Run
meta import VerifiedGarbage.Proof.Framework.PPC64LE.Exec
meta import VerifiedGarbage.Proof.Framework.PPC64LE.Step
meta import Init.Data.Nat.Bitwise.Basic
meta import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.Framework.Offset
public import VerifiedGarbage.Proof.Framework.Mem
public import VerifiedGarbage.Proof.Framework.Semantics
public import VerifiedGarbage.Proof.MlKem.Mem
public import VerifiedGarbage.TCB.PPC64LE.Isa
public import VerifiedGarbage.Proof.MlDsa.PPC64LE.VNtt.Verified
public import VerifiedGarbage.Proof.MlDsa.Contract
public import VerifiedGarbage.TCB.PPC64LE.Target
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.PPC64LE.Vector
meta import VerifiedGarbage.Proof.MlDsa.PPC64LE.VNtt.Verified
meta import VerifiedGarbage.Proof.MlDsa.Contract
meta import VerifiedGarbage.TCB.PPC64LE.Target
meta import VerifiedGarbage.Proof.Framework.Block
meta import VerifiedGarbage.Proof.Framework.PPC64LE.Vector
public import VerifiedGarbage.Proof.MlDsa.PPC64LE.VNttInv.Wide
import VerifiedGarbage.Proof.Framework.PPC64LE.Reduce
meta import VerifiedGarbage.Proof.MlDsa.PPC64LE.VNttInv.Wide
meta import VerifiedGarbage.Proof.Framework.PPC64LE.Reduce

/-! ### `MlDsa.PPC64LE.VNttInv.Verified`, which the modules that import this one used -/

section

/-! ### `MlDsa.PPC64LE.VNttInv.Narrow`, which only this module used -/

section

/-! # ML-DSA's vector inverse NTT on PPC64LE: the layers of `len = 1` and `len = 2`, and the product by `f`

As the forward transform's (`VNtt/Narrow.lean`): sixteen coefficients at a
time, transposed, the inverse butterflies of `len = 1` and then of `len = 2`
(`igroup_ok`); then each coefficient times `f` (`scale_ok`). -/

@[expose] public section

namespace VG.Proof.MlDsa.PPC64LE.VNtt

open VG VG.PPC64LE VG.Impl.MlDsa.PPC64LE.VNtt
open VG.Proof.MlDsa (PolyIs coeffAt)
open VG.Proof.MlDsa.Arith (coeffAddr coeffAddr_add polyRegion polyIs_toNat polyIs_of_toNat bflyInv blockN
  nttInvLayer layF layF1_get layF2_get nttInvBlk_ok)
open VG.Proof.MlKem.PPC64LE (count_sub count_nz wp_loop_nz)
open VG.Spec.MlDsa (Poly Zq zetas)

/-! ## The two layers, coefficient by coefficient -/

theorem ilayer1_get (W : Poly) {j : Nat} (hj : j < 256) :
    (nttInvLayer W 1)[j]! = if j % 2 = 0 then W[j]! + W[j + 1]!
      else zetas (255 - j / 2) * (W[j]! - W[j - 1]!) := by
  obtain h := layF1_get nttInvBlk_ok W (fun c => 255 - c) (b := 128) (by decide) hj
  rw [ite_eq_left (by omega_using [hj])] at h
  exact h

theorem ilayer2_get (W : Poly) {j : Nat} (hj : j < 256) :
    (nttInvLayer W 2)[j]! = if j % 4 < 2 then W[j]! + W[j + 2]!
      else zetas (127 - j / 4) * (W[j]! - W[j - 2]!) := by
  obtain h := layF2_get nttInvBlk_ok W (fun c => 127 - c) (b := 64) (by decide) hj
  rw [ite_eq_left (by omega_using [hj])] at h
  exact h

/-- The two inverse layers on block `r` of group `g`, from `W`. -/
theorem ilayers_block (W : Poly) {g r : Nat} (hg : g < 16) (hr : r < 4) :
    let b := 16 * g + 4 * r
    let L := nttInvLayer W 1
    let za := zetas (255 - 8 * g - 2 * r)
    let zb := zetas (254 - 8 * g - 2 * r)
    let z2 := zetas (127 - 4 * g - r)
    L[b]! = W[b]! + W[b + 1]! ∧ L[b + 1]! = za * (W[b + 1]! - W[b]!) ∧
    L[b + 2]! = W[b + 2]! + W[b + 3]! ∧ L[b + 3]! = zb * (W[b + 3]! - W[b + 2]!) ∧
    (nttInvLayer L 2)[b]! = L[b]! + L[b + 2]! ∧ (nttInvLayer L 2)[b + 1]! = L[b + 1]! + L[b + 3]! ∧
    (nttInvLayer L 2)[b + 2]! = z2 * (L[b + 2]! - L[b]!) ∧
    (nttInvLayer L 2)[b + 3]! = z2 * (L[b + 3]! - L[b + 1]!) := by
  intro b L za zb z2
  obtain hb : b + 3 < 256 := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ilayer1_get W (by omega_using [hb]), ite_eq_left (by omega_using [])]
  · rw [ilayer1_get W (by omega_using [hb]), ite_eq_right (by omega_using []), show 255 - (b + 1) / 2 = 255 - 8 * g - 2 * r by omega_using [],
      show b + 1 - 1 = b by omega_using []]
  · rw [ilayer1_get W (by omega_using [hb]), ite_eq_left (by omega_using []), show b + 2 + 1 = b + 3 by omega_using []]
  · rw [ilayer1_get W (by omega_using [hb]), ite_eq_right (by omega_using []), show 255 - (b + 3) / 2 = 254 - 8 * g - 2 * r by omega_using [],
      show b + 3 - 1 = b + 2 by omega_using []]
  · rw [ilayer2_get L (by omega_using [hb]), ite_eq_left (by omega_using [])]
  · rw [ilayer2_get L (by omega_using [hb]), ite_eq_left (by omega_using []), show b + 1 + 2 = b + 3 by omega_using []]
  · rw [ilayer2_get L (by omega_using [hb]), ite_eq_right (by omega_using []), show 127 - (b + 2) / 4 = 127 - 4 * g - r by omega_using [],
      show b + 2 - 2 = b by omega_using []]
  · rw [ilayer2_get L (by omega_using [hb]), ite_eq_right (by omega_using []), show 127 - (b + 3) / 4 = 127 - 4 * g - r by omega_using [],
      show b + 3 - 2 = b + 1 by omega_using []]

/-! ## A group's arithmetic -/

abbrev ICEnv := CEnvK invK

/-- Lanes congruent to `f`'s and below `2q`. -/
def LanesL (x : BitVec 128) (f : Nat → Zq) : Prop :=
  ∀ r < 4, (vword x r).toNat % Spec.MlDsa.q = (f r).val ∧ (vword x r).toNat < 2 * Spec.MlDsa.q

/-- An inverse butterfly whose operands' lanes are known. -/
theorem ibfly_lanesV {K : Nat → Nat} {s₀ u t : State} {a b q2 : VReg} {x y : Nat → Zq} {z : Nat → Zq}
    (hc : CEnvK K s₀ u)
    (hz : Lanes (u.vpr .v2) z) (hzp : ∀ r < 4, (vword (u.vpr .v3) r).toNat = (z r).val * 2 ^ 32 / Spec.MlDsa.q)
    (hq2 : ∀ r < 4, (vword (u.vpr q2) r).toNat = 2 * Spec.MlDsa.q)
    (ha : LanesL (u.vpr a) x) (hb : LanesL (u.vpr b) y)
    (hta : t.vpr a = ibflyA (u.vpr a) (u.vpr b) (u.vpr q2))
    (htb : t.vpr b = ibflyB (u.vpr a) (u.vpr b) (u.vpr q2) (u.vpr .v2) (u.vpr .v3) (u.vpr .v4) (u.vpr .v5)) :
    LanesL (t.vpr a) (fun r => x r + y r) ∧ LanesL (t.vpr b) (fun r => z r * (y r - x r)) := by
  rw [hc.v5] at htb
  obtain L := fun r (hr : r < 4) => ibfly_lanes hr (ha r hr).1 (ha r hr).2 (hb r hr).1 (hb r hr).2 (hq2 r hr)
    (hz r hr) (hzp r hr) (hc.v4 r hr)
  exact ⟨fun r hr => by rw [hta]; exact ⟨(L r hr).1, (L r hr).2.1⟩,
    fun r hr => by rw [htb]; exact ⟨(L r hr).2.2.1, (L r hr).2.2.2⟩⟩

/-- A group's code between its loads and its stores. -/
def icore : List Instr :=
  transpose ++ ((.lxvd2x .v3 .r7 .r9 :: zcalc) ++ (ibfly .v9 .v8 .v0 ++ ((.lxvd2x .v3 .r7 .r8 :: zcalc) ++
  (ibfly .v11 .v10 .v0 ++ ((.lxvd2x .v3 .r6 .r9 :: zcalc) ++
  (.addi .r6 .r6 16 :: .addi .r7 .r7 32 :: (ibfly .v9 .v11 .v0 ++ (ibfly .v8 .v10 .v0 ++ transpose))))))))

theorem iGroupBody_eq : iGroupBody = loads4 ++ (icore ++ stores4) := by
  simp only [iGroupBody, loads4, icore, stores4, List.append_assoc, List.cons_append, List.nil_append]

theorem invK_even {g e : Nat} (hg : g < 16) (he : e < 4) :
    zeta (invK (128 + 8 * g + swap1 e)) = (zetas (255 - 8 * g - 2 * e)).val := by
  rw [invK, ite_eq_right (by omega_using []), ite_eq_right (by omega_using []), scrK_even hg he,
    show 383 - (128 + 8 * g + 2 * e) = 255 - 8 * g - 2 * e by omega_using [], zeta_eq]

theorem invK_odd {g e : Nat} (hg : g < 16) (he : e < 4) :
    zeta (invK (132 + 8 * g + swap1 e)) = (zetas (254 - 8 * g - 2 * e)).val := by
  rw [invK, ite_eq_right (by omega_using []), ite_eq_right (by omega_using []), scrK_odd hg he,
    show 383 - (128 + 8 * g + 2 * e + 1) = 254 - 8 * g - 2 * e by omega_using [], zeta_eq]

theorem invK_two {g e : Nat} (hg : g < 16) (he : e < 4) :
    zeta (invK (64 + 4 * g + swap1 e)) = (zetas (127 - 4 * g - e)).val := by
  have := flip_lt he
  rw [invK, ite_eq_right (by omega_using []), ite_eq_left (by omega_using [hg, this]), scrK_two hg he,
    show 191 - (64 + 4 * g + e) = 127 - 4 * g - e by omega_using [], zeta_eq]

theorem icore_run {s₀ : State} (hp : Pre s₀) (u : State) (hc : ICEnv s₀ u) {g : Nat} (hg : g < 16)
    (h6 : u.gpr .r6 = S s₀ + BitVec.ofNat 64 (4 * (64 + 4 * g)))
    (h7 : u.gpr .r7 = S s₀ + BitVec.ofNat 64 (4 * (128 + 8 * g)))
    (h8 : u.gpr .r8 = 16#64) (h9 : u.gpr .r9 = 0#64) (h0 : ∀ i < 4, (vword (u.vpr .v0) i).toNat = 2 * Spec.MlDsa.q)
    {W : Poly} (hin : ∀ r < 4, LanesL (u.vpr (tv r)) (fun e => W[16 * g + 4 * r + (e ^^^ 1)]!)) :
    WP isa (.block icore) u fun t =>
      (∀ r < 4, LanesL (t.vpr (tv r)) (fun e => (nttInvLayer (nttInvLayer W 1) 2)[16 * g + 4 * r + (e ^^^ 1)]!)) ∧
      Fr coreV [.r6, .r7] u t ∧ t.gpr .r6 = S s₀ + BitVec.ofNat 64 (4 * (64 + 4 * (g + 1))) ∧
      t.gpr .r7 = S s₀ + BitVec.ofNat 64 (4 * (128 + 8 * (g + 1))) := by
  unfold icore
  rw [WP.block_append_iff]
  refine WP.mono (transpose_run u hc.v16 hc.v17 hc.v18 hc.v19) fun u₁ ⟨l₁, vo₁, sy₁⟩ => ?_
  obtain f₁ : Fr coreV [.r6, .r7] u u₁ := (Fr.of_vonly vo₁ sy₁).mono (by decide) (by simp)
  obtain c₁ : ICEnv s₀ u₁ := hc.fr f₁ coreV_ok
  obtain L : ∀ k < 4, LanesL (u₁.vpr (tv k)) (fun r => W[16 * g + 4 * r + (k ^^^ 1)]!) := fun k hk r hr => by
    rw [l₁ k hk r hr]; exact hin r hr k hk
  obtain q₁ : ∀ i < 4, (vword (u₁.vpr .v0) i).toNat = 2 * Spec.MlDsa.q := by rw [f₁.v _ (by decide)]; exact h0
  obtain L9 := L 1 (by decide); have L8 := L 0 (by decide); have L11 := L 3 (by decide); have L10 := L 2 (by decide)
  simp only [tv, Nat.reduceXor, Nat.add_zero] at L9 L8 L11 L10
  -- `len = 1`, the even pairs
  rw [WP.block_append_iff]
  refine WP.mono (zl_run hp u₁ c₁ (a := .r7) (b := .r9) (by decide) (P := 128 + 8 * g) (by omega_using []) (by omega_using [hg])
    (by rw [vo₁.gpr, h7, h9, BitVec.add_zero]) (z := fun r => zetas (255 - 8 * g - 2 * r))
    fun e he => invK_even hg he) fun u₂ ⟨Z₂, P₂, f₂⟩ => ?_
  obtain c₂ : ICEnv s₀ u₂ := c₁.fr f₂ (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (ibfly_exec u₂ (.inr (.inr (.inr (.inl ⟨rfl, rfl, rfl⟩))))) fun u₃ ⟨a₃, b₃, vo₃, sy₃⟩ => ?_
  obtain q₂ : ∀ i < 4, (vword (u₂.vpr .v0) i).toNat = 2 * Spec.MlDsa.q := by rw [f₂.v _ (by decide)]; exact q₁
  obtain ⟨N9, N8⟩ := ibfly_lanesV c₂ Z₂ P₂ q₂ (by rw [f₂.v _ (by decide)]; exact L9)
    (by rw [f₂.v _ (by decide)]; exact L8) a₃ b₃
  obtain f₃ := Fr.of_vonly vo₃ sy₃
  obtain c₃ : ICEnv s₀ u₃ := c₂.fr f₃ (by decide)
  obtain g₃ : ∀ r, u₃.gpr r = u.gpr r := fun r => by rw [f₃.g _ (by simp), f₂.g _ (by simp), vo₁.gpr]
  -- `len = 1`, the odd pairs
  rw [WP.block_append_iff]
  refine WP.mono (zl_run hp u₃ c₃ (a := .r7) (b := .r8) (by decide) (P := 132 + 8 * g) (by omega_using []) (by omega_using [hg])
    (by rw [g₃, g₃, h7, h8, BitVec.add_assoc, ← BitVec.ofNat_add,
      show 4 * (128 + 8 * g) + 16 = 4 * (132 + 8 * g) by omega_using []])
    (z := fun r => zetas (254 - 8 * g - 2 * r)) fun e he => invK_odd hg he) fun u₄ ⟨Z₄, P₄, f₄⟩ => ?_
  obtain c₄ : ICEnv s₀ u₄ := c₃.fr f₄ (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (ibfly_exec u₄ (.inr (.inr (.inr (.inr ⟨rfl, rfl, rfl⟩))))) fun u₅ ⟨a₅, b₅, vo₅, sy₅⟩ => ?_
  obtain q₃ : ∀ i < 4, (vword (u₃.vpr .v0) i).toNat = 2 * Spec.MlDsa.q := by rw [f₃.v _ (by decide)]; exact q₂
  obtain q₄ : ∀ i < 4, (vword (u₄.vpr .v0) i).toNat = 2 * Spec.MlDsa.q := by rw [f₄.v _ (by decide)]; exact q₃
  obtain ⟨N11, N10⟩ := ibfly_lanesV c₄ Z₄ P₄ q₄
    (by rw [f₄.v _ (by decide), f₃.v _ (by decide), f₂.v _ (by decide)]; exact L11)
    (by rw [f₄.v _ (by decide), f₃.v _ (by decide), f₂.v _ (by decide)]; exact L10) a₅ b₅
  obtain f₅ := Fr.of_vonly vo₅ sy₅
  obtain c₅ : ICEnv s₀ u₅ := c₄.fr f₅ (by decide)
  obtain g₅ : ∀ r, u₅.gpr r = u.gpr r := fun r => by rw [f₅.g _ (by simp), f₄.g _ (by simp), g₃]
  -- `len = 2`
  rw [WP.block_append_iff]
  refine WP.mono (zl_run hp u₅ c₅ (a := .r6) (b := .r9) (by decide) (P := 64 + 4 * g) (by omega_using []) (by omega_using [hg])
    (by rw [g₅, g₅, h6, h9, BitVec.add_zero]) (z := fun r => zetas (127 - 4 * g - r))
    fun e he => invK_two hg he) fun u₆ ⟨Z₆, P₆, f₆⟩ => ?_
  obtain c₆ : ICEnv s₀ u₆ := c₅.fr f₆ (by decide)
  refine WP.block_cons_iff.2 ⟨_, rfl, WP.block_cons_iff.2 ⟨_, rfl, ?_⟩⟩
  generalize hu₇ : State.write (State.write u₆ _ _) _ _ = u₇
  obtain f₇ : Fr [] [.r6, .r7] u₆ u₇ := by
    rw [← hu₇]; exact (Fr.write _ _ _ (by decide) _).trans' (Fr.write _ _ _ (by decide) _)
  obtain r6₇ : u₇.gpr .r6 = S s₀ + BitVec.ofNat 64 (4 * (64 + 4 * (g + 1))) := by
    rw [← hu₇]; simp only [State.write, reduceCtorEq, ite_false, ite_true]
    rw [f₆.g _ (by simp), g₅, h6, BitVec.add_assoc, ← BitVec.ofNat_add,
      show 4 * (64 + 4 * g) + 16 = 4 * (64 + 4 * (g + 1)) by omega_using []]
  obtain r7₇ : u₇.gpr .r7 = S s₀ + BitVec.ofNat 64 (4 * (128 + 8 * (g + 1))) := by
    rw [← hu₇]; simp only [State.write, reduceCtorEq, ite_false, ite_true]
    rw [f₆.g _ (by simp), g₅, h7, BitVec.add_assoc, ← BitVec.ofNat_add,
      show 4 * (128 + 8 * g) + 32 = 4 * (128 + 8 * (g + 1)) by omega_using []]
  obtain c₇ : ICEnv s₀ u₇ := c₆.fr f₇ (by simp)
  rw [WP.block_append_iff]
  refine WP.mono (ibfly_exec u₇ (.inr (.inl ⟨rfl, rfl, rfl⟩))) fun u₈ ⟨a₈, b₈, vo₈, sy₈⟩ => ?_
  obtain q₅ : ∀ i < 4, (vword (u₅.vpr .v0) i).toNat = 2 * Spec.MlDsa.q := by rw [f₅.v _ (by decide)]; exact q₄
  obtain q₆ : ∀ i < 4, (vword (u₆.vpr .v0) i).toNat = 2 * Spec.MlDsa.q := by rw [f₆.v _ (by decide)]; exact q₅
  obtain q₇ : ∀ i < 4, (vword (u₇.vpr .v0) i).toNat = 2 * Spec.MlDsa.q := by rw [f₇.v _ (by simp)]; exact q₆
  obtain ⟨M9, M11⟩ := ibfly_lanesV c₇ (by rw [f₇.v _ (by simp)]; exact Z₆)
    (by intro r hr; rw [f₇.v _ (by simp)]; exact P₆ r hr) q₇
    (by rw [f₇.v _ (by simp), f₆.v _ (by decide), f₅.v _ (by decide), f₄.v _ (by decide)]; exact N9)
    (by rw [f₇.v _ (by simp), f₆.v _ (by decide)]; exact N11) a₈ b₈
  obtain f₈ := Fr.of_vonly vo₈ sy₈
  obtain c₈ : ICEnv s₀ u₈ := c₇.fr f₈ (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (ibfly_exec u₈ (.inr (.inr (.inl ⟨rfl, rfl, rfl⟩)))) fun u₉ ⟨a₉, b₉, vo₉, sy₉⟩ => ?_
  obtain q₈ : ∀ i < 4, (vword (u₈.vpr .v0) i).toNat = 2 * Spec.MlDsa.q := by rw [f₈.v _ (by decide)]; exact q₇
  obtain ⟨M8, M10⟩ := ibfly_lanesV c₈ (by rw [f₈.v _ (by decide), f₇.v _ (by simp)]; exact Z₆)
    (by intro r hr; rw [f₈.v _ (by decide), f₇.v _ (by simp)]; exact P₆ r hr) q₈
    (by rw [f₈.v _ (by decide), f₇.v _ (by simp), f₆.v _ (by decide), f₅.v _ (by decide), f₄.v _ (by decide)]
        exact N8)
    (by rw [f₈.v _ (by decide), f₇.v _ (by simp), f₆.v _ (by decide)]; exact N10) a₉ b₉
  obtain f₉ := Fr.of_vonly vo₉ sy₉
  obtain c₉ : ICEnv s₀ u₉ := c₈.fr f₉ (by decide)
  -- back
  refine WP.mono (transpose_run u₉ c₉.v16 c₉.v17 c₉.v18 c₉.v19) fun u₁₀ ⟨l₁₀, vo₁₀, sy₁₀⟩ => ?_
  obtain f₁₀ := Fr.of_vonly vo₁₀ sy₁₀
  have P9 := M9
  rw [← f₉.v .v9 (by decide)] at P9
  have P11 := M11
  rw [← f₉.v .v11 (by decide)] at P11
  refine ⟨fun r hr e he => ?_, ?_, ?_, ?_⟩
  · obtain ⟨e0, e1, e2, e3, t0, t1, t2, t3⟩ := ilayers_block W hg hr
    rw [l₁₀ r hr e he]
    rcases (by omega_using [he] : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3) with rfl | rfl | rfl | rfl <;>
      simp only [tv, Nat.reduceXor]
    · refine ⟨?_, (M8 r hr).2⟩; rw [(M8 r hr).1, t1, e1, e3]
    · refine ⟨?_, (P9 r hr).2⟩; rw [(P9 r hr).1, Nat.add_zero, t0, e0, e2]
    · refine ⟨?_, (M10 r hr).2⟩; rw [(M10 r hr).1, t3, e3, e1]
    · refine ⟨?_, (P11 r hr).2⟩; rw [(P11 r hr).1, t2, e2, e0]
  · exact (((((((((f₁.trans' (f₂.mono (by decide) (by simp))).trans' (f₃.mono (by decide) (by simp))).trans'
      (f₄.mono (by decide) (by simp))).trans' (f₅.mono (by decide) (by simp))).trans' (f₆.mono (by decide) (by simp))).trans'
      (f₇.mono (by simp) (by simp))).trans' (f₈.mono (by decide) (by simp))).trans' (f₉.mono (by decide) (by simp))).trans'
      (f₁₀.mono (by decide) (by simp)))
  · rw [f₁₀.g _ (by simp), f₉.g _ (by simp), f₈.g _ (by simp), r6₇]
  · rw [f₁₀.g _ (by simp), f₉.g _ (by simp), f₈.g _ (by simp), r7₇]

/-! ## Groups -/

/-- The polynomial after `g` groups, from `W`. -/
def imix (g : Nat) (W : Poly) : Poly :=
  Vector.ofFn fun i => if i.val < 16 * g then (nttInvLayer (nttInvLayer W 1) 2)[i.val]! else W[i.val]!

theorem imix_get (g : Nat) (W : Poly) {i : Nat} (hi : i < 256) :
    (imix g W)[i]! = if i < 16 * g then (nttInvLayer (nttInvLayer W 1) 2)[i]! else W[i]! := by
  rw [VG.Proof.MlDsa.Arith.getElem!_eq _ hi]
  simp only [imix, Vector.getElem_ofFn]

/-- Coefficient `i` after four stores of vectors of coefficients, at `j`,
`j + 4`, `j + 8`, `j + 12`: one whose lanes all have `Pr` has it, and the
others are as they were. -/
theorem coeffAt_store4P {m : Mem} {p : Addr} {j : Nat} (hj : j + 16 ≤ 256) {x : Nat → BitVec 128}
    (Pr : Nat → BitVec 32 → Prop) (hx : ∀ r < 4, ∀ e < 4, Pr (j + 4 * r + (e ^^^ 1)) (vword (x r) e))
    {i : Nat} (hi : i < 256) :
    (j ≤ i ∧ i < j + 16 → Pr i (coeffAt ((((m.write (coeffAddr p j) 16 (swapDwords (x 0))).write
      (coeffAddr p j + 16#64) 16 (swapDwords (x 1))).write (coeffAddr p j + 32#64) 16 (swapDwords (x 2))).write
      (coeffAddr p j + 48#64) 16 (swapDwords (x 3))) p i)) ∧
    (¬(j ≤ i ∧ i < j + 16) → coeffAt ((((m.write (coeffAddr p j) 16 (swapDwords (x 0))).write
      (coeffAddr p j + 16#64) 16 (swapDwords (x 1))).write (coeffAddr p j + 32#64) 16 (swapDwords (x 2))).write
      (coeffAddr p j + 48#64) 16 (swapDwords (x 3))) p i = coeffAt m p i) := by
  obtain e1 : coeffAddr p j + 16#64 = coeffAddr p (j + 4) := coeffAddr_add p j 4
  obtain e2 : coeffAddr p j + 32#64 = coeffAddr p (j + 8) := coeffAddr_add p j 8
  obtain e3 : coeffAddr p j + 48#64 = coeffAddr p (j + 12) := coeffAddr_add p j 12
  rw [e1, e2, e3, coeffAt_store _ _ (by omega_using [hj]) _ hi, coeffAt_store _ _ (by omega_using [hj]) _ hi,
    coeffAt_store _ _ (by omega_using [hj]) _ hi, coeffAt_store _ _ (by omega_using [hj]) _ hi]
  obtain key : ∀ r < 4, j + 4 * r ≤ i → i < j + 4 * r + 4 → Pr i (vword (x r) ((i - (j + 4 * r)) ^^^ 1)) :=
    fun r hr h1 h2 => by
      have := hx r hr ((i - (j + 4 * r)) ^^^ 1) (xor1_lt (by omega_using [h2]))
      rwa [xor1_xor1, show j + 4 * r + (i - (j + 4 * r)) = i by omega_using [h1]] at this
  by_cases h3 : j + 12 ≤ i ∧ i < j + 12 + 4
  · rw [ite_eq_left h3]
    exact ⟨fun _ => key 3 (by decide) (by omega_using [h3]) (by omega_using [h3]), fun h => absurd ⟨by omega_using [h3], by omega_using [h3]⟩ h⟩
  rw [ite_eq_right h3]
  by_cases h2 : j + 8 ≤ i ∧ i < j + 8 + 4
  · rw [ite_eq_left h2]
    exact ⟨fun _ => key 2 (by decide) (by omega_using [h2]) (by omega_using [h2]), fun h => absurd ⟨by omega_using [h2], by omega_using [h2]⟩ h⟩
  rw [ite_eq_right h2]
  by_cases h1 : j + 4 ≤ i ∧ i < j + 4 + 4
  · rw [ite_eq_left h1]
    exact ⟨fun _ => key 1 (by decide) (by omega_using [h1]) (by omega_using [h1]), fun h => absurd ⟨by omega_using [h1], by omega_using [h1]⟩ h⟩
  rw [ite_eq_right h1]
  by_cases h0 : j ≤ i ∧ i < j + 4
  · rw [ite_eq_left h0]
    refine ⟨fun _ => ?_, fun h => absurd ⟨by omega_using [h0], by omega_using [h0]⟩ h⟩
    have := key 0 (by decide) (by omega_using [h0]) (by omega_using [h0]); simpa using this
  rw [ite_eq_right h0]
  exact ⟨fun h => absurd h (by omega_using [h3, h2, h1, h0]), fun _ => rfl⟩

/-- Four stores of vectors of coefficients not reduced, at `j`, `j + 4`,
`j + 8`, `j + 12`. -/
theorem polyLz_store4 {m : Mem} {p : Addr} {P R : Poly} {B : Nat} (hP : PolyLz m p P B) {j : Nat}
    (hj : j + 16 ≤ 256) {x : Nat → BitVec 128}
    (hx : ∀ r < 4, ∀ e < 4, (vword (x r) e).toNat % Spec.MlDsa.q = (R[j + 4 * r + (e ^^^ 1)]!).val ∧
      (vword (x r) e).toNat < B)
    (hR : ∀ i < 256, ¬(j ≤ i ∧ i < j + 16) → R[i]! = P[i]!) :
    PolyLz ((((m.write (coeffAddr p j) 16 (swapDwords (x 0))).write (coeffAddr p j + 16#64) 16
      (swapDwords (x 1))).write (coeffAddr p j + 32#64) 16 (swapDwords (x 2))).write (coeffAddr p j + 48#64) 16
      (swapDwords (x 3))) p R B := by
  obtain key := fun i (hi : i < 256) =>
    coeffAt_store4P (m := m) (p := p) hj (fun i c => c.toNat % Spec.MlDsa.q = (R[i]!).val ∧ c.toNat < B) hx hi
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩ <;> by_cases h : j ≤ i ∧ i < j + 16
  · exact ((key i hi).1 h).1
  · rw [(key i hi).2 h, hR i hi h]; exact hP.cong i hi
  · exact ((key i hi).1 h).2
  · rw [(key i hi).2 h]; exact hP.lt i hi

/-- After `g` groups, from `W`. -/
structure IGInv (s₀ : State) (W : Poly) (g : Nat) (s : State) : Prop where
  env : IEnv s₀ s
  r5 : s.gpr .r5 = coeffAddr (F s₀) (16 * g)
  r9 : s.gpr .r9 = 0#64
  r8 : s.gpr .r8 = 16#64
  r11 : s.gpr .r11 = 32#64
  r12 : s.gpr .r12 = 48#64
  r10 : s.gpr .r10 = BitVec.ofNat 64 (16 - g)
  r6 : s.gpr .r6 = S s₀ + BitVec.ofNat 64 (4 * (64 + 4 * g))
  r7 : s.gpr .r7 = S s₀ + BitVec.ofNat 64 (4 * (128 + 8 * g))
  v0 : ∀ i < 4, (vword (s.vpr .v0) i).toNat = 2 * Spec.MlDsa.q
  poly : PolyLz s.mem (F s₀) (imix g W) (2 * Spec.MlDsa.q)

theorem igroup_ok {s₀ : State} (hp : Pre s₀) {W : Poly} {g : Nat} (hg : g < 16) {s : State}
    (h : IGInv s₀ W g s) :
    WP isa (.block iGroupBody) s fun s' => IGInv s₀ W (g + 1) s' ∧ (s'.gpr .r10 != 0) = decide (g + 1 ≠ 16) := by
  obtain ea : ∀ k, coeffAddr (F s₀) (16 * g) + BitVec.ofNat 64 (4 * k) = coeffAddr (F s₀) (16 * g + k) :=
    fun k => coeffAddr_add _ _ _
  obtain e16 : coeffAddr (F s₀) (16 * g) + 16#64 = coeffAddr (F s₀) (16 * g + 4) := ea 4
  obtain e32 : coeffAddr (F s₀) (16 * g) + 32#64 = coeffAddr (F s₀) (16 * g + 8) := ea 8
  obtain e48 : coeffAddr (F s₀) (16 * g) + 48#64 = coeffAddr (F s₀) (16 * g + 12) := ea 12
  rw [iGroupBody_eq, WP.block_append_iff]
  refine WP.mono (loads4_run s h.r5 h.r9 h.r8 h.r11 h.r12 (h.env.inR hp (by omega_using [hg]))
    (by rw [e16]; exact h.env.inR hp (by omega_using [hg])) (by rw [e32]; exact h.env.inR hp (by omega_using [hg]))
    (by rw [e48]; exact h.env.inR hp (by omega_using [hg]))) fun u₁ ⟨l₁, f₁⟩ => ?_
  obtain c₁ : ICEnv s₀ u₁ := (CEnvK.of_env h.env).fr f₁ (by decide)
  obtain hin : ∀ r < 4, LanesL (u₁.vpr (tv r)) (fun e => W[16 * g + 4 * r + (e ^^^ 1)]!) := fun r hr e he => by
    obtain hx := xor1_lt he
    obtain hi : 16 * g + 4 * r + (e ^^^ 1) < 256 := by omega_using [hg, hr, hx]
    obtain ew := imix_get g W hi
    rw [ite_eq_right (by omega_using [])] at ew
    rw [l₁ r hr, show 16 * r = 4 * (4 * r) by omega_using [], ea, vword_loadC _ _ _ he]
    dsimp only; rw [← ew]
    exact ⟨h.poly.cong _ hi, h.poly.lt _ hi⟩
  rw [WP.block_append_iff]
  refine WP.mono (icore_run hp u₁ c₁ hg (by rw [f₁.g _ (by simp)]; exact h.r6) (by rw [f₁.g _ (by simp)]; exact h.r7)
    (by rw [f₁.g _ (by simp)]; exact h.r8) (by rw [f₁.g _ (by simp)]; exact h.r9)
    (by rw [f₁.v _ (by decide)]; exact h.v0) hin)
    fun u₂ ⟨l₂, f₂, r6₂, r7₂⟩ => ?_
  obtain g₂ : ∀ r, r ∉ [.r6, .r7] → u₂.gpr r = s.gpr r := fun r hr => by
    rw [f₂.g r hr, f₁.g r (by simp)]
  refine WP.mono (stores4_run u₂ (x := coeffAddr (F s₀) (16 * g)) (by rw [g₂ _ (by decide), h.r5])
    (by rw [g₂ _ (by decide), h.r9]) (by rw [g₂ _ (by decide), h.r8]) (by rw [g₂ _ (by decide), h.r11])
    (by rw [g₂ _ (by decide), h.r12]) (by rw [f₂.wr, f₁.wr]; exact h.env.inW hp (by omega_using [hg]))
    (by rw [f₂.wr, f₁.wr, e16]; exact h.env.inW hp (by omega_using [hg]))
    (by rw [f₂.wr, f₁.wr, e32]; exact h.env.inW hp (by omega_using [hg]))
    (by rw [f₂.wr, f₁.wr, e48]; exact h.env.inW hp (by omega_using [hg])))
    fun u₃ ⟨m₃, r5₃, r10₃, gk₃, v₃, sy₃, rd₃, wr₃, sp₃, lr₃⟩ => ?_
  obtain hm : u₂.mem = s.mem := by rw [f₂.mem, f₁.mem]
  obtain hv : ∀ r, r ∉ [.v8, .v9, .v10, .v11] ++ coreV → u₃.vpr r = s.vpr r := fun r hr => by
    rw [List.mem_append, not_or] at hr; rw [v₃, f₂.v r hr.2, f₁.v r hr.1]
  obtain hg₃ : ∀ r, r ≠ .r5 → r ≠ .r10 → r ∉ [.r6, .r7] → u₃.gpr r = s.gpr r := fun r h5 h10 h67 => by
    rw [gk₃ r h5 h10, g₂ r h67]
  obtain g₂10 : u₂.gpr .r10 = s.gpr .r10 := g₂ _ (by decide)
  refine ⟨⟨⟨(hg₃ .r3 (by decide) (by decide) (by decide)).trans h.env.r3,
      fun i hi => by rw [hv .v4 (by decide)]; exact h.env.v4 i hi,
      (hv .v5 (by decide)).trans h.env.v5, (hv .v16 (by decide)).trans h.env.v16,
      (hv .v17 (by decide)).trans h.env.v17, (hv .v18 (by decide)).trans h.env.v18,
      (hv .v19 (by decide)).trans h.env.v19,
      fun r hr => (hg₃ r (fun e => hr (e ▸ by decide)) (fun e => hr (e ▸ by decide))
        (fun e => hr (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at e
          rcases e with rfl | rfl <;> decide))).trans (h.env.keep r hr),
      by rw [rd₃, f₂.rd, f₁.rd, h.env.rd], by rw [wr₃, f₂.wr, f₁.wr, h.env.wr],
      by rw [sp₃, f₂.sp, f₁.sp, h.env.sp], by rw [lr₃, f₂.lr, f₁.lr, h.env.lr], ?_, ?_⟩,
    ?_, (hg₃ .r9 (by decide) (by decide) (by decide)).trans h.r9,
    (hg₃ .r8 (by decide) (by decide) (by decide)).trans h.r8,
    (hg₃ .r11 (by decide) (by decide) (by decide)).trans h.r11,
    (hg₃ .r12 (by decide) (by decide) (by decide)).trans h.r12, ?_,
    by rw [gk₃ _ (by decide) (by decide), r6₂], by rw [gk₃ _ (by decide) (by decide), r7₂],
    by rw [hv .v0 (by decide)]; exact h.v0, ?_⟩, ?_⟩
  · rw [m₃, hm, e16, e32, e48]
    exact (((h.env.frame.write (by simp) _ (vector_contains _ (j := 16 * g) (by omega_using [hg]))).write (by simp) _
      (vector_contains _ (j := 16 * g + 4) (by omega_using [hg]))).write (by simp) _
      (vector_contains _ (j := 16 * g + 8) (by omega_using [hg]))).write (by simp) _
      (vector_contains _ (j := 16 * g + 12) (by omega_using [hg]))
  · rw [m₃, hm, e16, e32, e48]
    exact tab_write hp (j := 16 * g + 12) (tab_write hp (j := 16 * g + 8) (tab_write hp (j := 16 * g + 4)
      (tab_write hp (j := 16 * g) h.env.tab (by omega_using [hg]) _) (by omega_using [hg]) _) (by omega_using [hg]) _) (by omega_using [hg]) _
  · rw [r5₃, show (64 : BitVec 64) = BitVec.ofNat 64 (4 * 16) from rfl, ea]
    exact congrArg _ (by omega_using [])
  · rw [r10₃, g₂10, h.r10]; exact count_sub hg
  · rw [m₃, hm]
    refine polyLz_store4 (x := fun r => u₂.vpr (tv r)) h.poly (by omega_using [hg]) (fun r hr e he => ?_) (fun i hi hn => ?_)
    · refine ⟨?_, (l₂ r hr e he).2⟩
      rw [imix_get _ _ (by have := xor1_lt he; omega_using [hg, hr, this]), ite_eq_left (by have := xor1_lt he; omega_using [hr, this])]
      exact (l₂ r hr e he).1
    · rw [imix_get _ _ hi, imix_get _ _ hi]
      by_cases hi' : i < 16 * g
      · rw [ite_eq_left (by omega_using [hi']), ite_eq_left hi']
      · rw [ite_eq_right (by omega_using [hn, hi']), ite_eq_right hi']
  · rw [r10₃, g₂10, h.r10, show (1 : BitVec 64) = BitVec.ofNat 64 1 from rfl, count_sub hg]
    exact count_nz hg (by decide)

theorem imix_zero (W : Poly) : imix 0 W = W :=
  VG.Proof.MlDsa.Arith.ext_getElem! fun i hi => by rw [imix_get _ _ hi, ite_eq_right (by omega_using [])]

theorem imix_sixteen (W : Poly) : imix 16 W = nttInvLayer (nttInvLayer W 1) 2 :=
  VG.Proof.MlDsa.Arith.ext_getElem! fun i hi => by rw [imix_get _ _ hi, ite_eq_left (by show i < 256; exact hi)]

theorem inarrow_ok {s₀ : State} (hp : Pre s₀) {R : Poly} {s : State} (h₀ : IEnv s₀ s)
    (hR : PolyIs s.mem (F s₀) R) :
    WP isa narrowInv s fun s' => IEnv s₀ s' ∧ PolyLz s'.mem (F s₀) (nttInvLayer (nttInvLayer R 1) 2) (2 * Spec.MlDsa.q) := by
  unfold narrowInv
  refine WP.seq (wp_vop (eval_add _ _ _ _) ?_)
  generalize hs' : s.writeV .v0 _ = s'
  obtain h : IEnv s₀ s' := by rw [← hs']; exact h₀.writeV (by decide) _
  obtain v0' : ∀ i < 4, (vword (s'.vpr .v0) i).toNat = 2 * Spec.MlDsa.q := fun i hi => by
    rw [← hs']; simp only [vpr_writeV, ite_true]
    rw [vword_addV _ _ hi, BitVec.toNat_add, h₀.v4 i hi]; rfl
  obtain m' : s'.mem = s.mem := by rw [← hs']; rfl
  refine WP.block_cons_iff.2 ⟨_, rfl, WP.block_cons_iff.2 ⟨_, rfl, WP.block_cons_iff.2 ⟨_, rfl,
    WP.block_cons_iff.2 ⟨_, rfl, WP.block_cons_iff.2 ⟨_, rfl, WP.block_cons_iff.2 ⟨_, rfl,
    WP.block_cons_iff.2 ⟨_, rfl, WP.block_cons_iff.2 ⟨_, rfl, WP.block_nil ?_⟩⟩⟩⟩⟩⟩⟩⟩
  refine wp_loop_nz (fun g t => IGInv s₀ R g t) (N := 16) (by decide) (fun g hg t ht => igroup_ok hp hg ht)
    (fun t ht => ⟨ht.env, by rw [← imix_sixteen]; exact ht.poly⟩) ?_
  obtain r4 : s'.gpr .r4 = S s₀ := h.keep .r4 (by decide)
  refine ⟨(((((((h.write (by decide) (by decide) _).write (by decide) (by decide) _).write
      (by decide) (by decide) _).write (by decide) (by decide) _).write (by decide) (by decide) _).write
      (by decide) (by decide) _).write (by decide) (by decide) _).write (by decide) (by decide) _,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, v0', ?_⟩
  all_goals simp only [State.write, reduceCtorEq, ite_false, ite_true]
  · rw [h.r3, coeffAddr]
  · rw [r4]
  · rw [r4]
  · rw [imix_zero, m']; exact (PolyLz.of_polyIs hR).mono (by decide)

/-! ## The product by `f` -/

/-- The polynomial after `g` groups of sixteen coefficients times `f`. -/
def smix (g : Nat) (W : Poly) : Poly :=
  Vector.ofFn fun i => if i.val < 16 * g then W[i.val]! * 8347681 else W[i.val]!

theorem smix_get (g : Nat) (W : Poly) {i : Nat} (hi : i < 256) :
    (smix g W)[i]! = if i < 16 * g then W[i]! * 8347681 else W[i]! := by
  rw [VG.Proof.MlDsa.Arith.getElem!_eq _ hi]
  simp only [smix, Vector.getElem_ofFn]

/-- After `g` groups, from `W`. -/
structure SclInv (s₀ : State) (W : Poly) (g : Nat) (s : State) : Prop where
  env : IEnv s₀ s
  r5 : s.gpr .r5 = coeffAddr (F s₀) (16 * g)
  r9 : s.gpr .r9 = 0#64
  r8 : s.gpr .r8 = 16#64
  r11 : s.gpr .r11 = 32#64
  r12 : s.gpr .r12 = 48#64
  r10 : s.gpr .r10 = BitVec.ofNat 64 (16 - g)
  v2 : ∀ i < 4, (vword (s.vpr .v2) i).toNat = (8347681 : Zq).val
  v3 : ∀ i < 4, (vword (s.vpr .v3) i).toNat = (8347681 : Zq).val * 2 ^ 32 / Spec.MlDsa.q
  poly : PolyLz s.mem (F s₀) (smix g W) (2 * Spec.MlDsa.q)
  done : ∀ i < 16 * g, (coeffAt s.mem (F s₀) i).toNat < Spec.MlDsa.q

/-- `smul` of one of `v8 … v11`, the lanes of the others and of `v2 … v5` kept. -/
theorem smul_run {s₀ u : State} (hc : ICEnv s₀ u) {a : VReg} (ha : a = .v8 ∨ a = .v9 ∨ a = .v10 ∨ a = .v11)
    {x : Nat → Zq} (hx : LanesM (u.vpr a) x)
    (h2 : ∀ i < 4, (vword (u.vpr .v2) i).toNat = (8347681 : Zq).val)
    (h3 : ∀ i < 4, (vword (u.vpr .v3) i).toNat = (8347681 : Zq).val * 2 ^ 32 / Spec.MlDsa.q) :
    WP isa (.block (smul a)) u fun t =>
      Lanes (t.vpr a) (fun r => x r * 8347681) ∧ Fr [a, .v6, .v7] [] u t := by
  refine WP.mono (smul_exec u ha) fun t ⟨e, vo, sy⟩ => ⟨fun r hr => ?_, Fr.of_vonly vo sy⟩
  rw [e, hc.v5, smul_lanes hr (hx r hr) (h2 r hr) (h3 r hr) (hc.v4 r hr), Fin.mul_comm]

theorem sgroup_ok {s₀ : State} (hp : Pre s₀) {W : Poly} {g : Nat} (hg : g < 16) {s : State}
    (h : SclInv s₀ W g s) :
    WP isa (.block scaleBody) s fun s' => SclInv s₀ W (g + 1) s' ∧ (s'.gpr .r10 != 0) = decide (g + 1 ≠ 16) := by
  obtain ea : ∀ k, coeffAddr (F s₀) (16 * g) + BitVec.ofNat 64 (4 * k) = coeffAddr (F s₀) (16 * g + k) :=
    fun k => coeffAddr_add _ _ _
  obtain e16 : coeffAddr (F s₀) (16 * g) + 16#64 = coeffAddr (F s₀) (16 * g + 4) := ea 4
  obtain e32 : coeffAddr (F s₀) (16 * g) + 32#64 = coeffAddr (F s₀) (16 * g + 8) := ea 8
  obtain e48 : coeffAddr (F s₀) (16 * g) + 48#64 = coeffAddr (F s₀) (16 * g + 12) := ea 12
  unfold scaleBody
  simp only [List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (loads4_run s h.r5 h.r9 h.r8 h.r11 h.r12 (h.env.inR hp (by omega_using [hg]))
    (by rw [e16]; exact h.env.inR hp (by omega_using [hg])) (by rw [e32]; exact h.env.inR hp (by omega_using [hg]))
    (by rw [e48]; exact h.env.inR hp (by omega_using [hg]))) fun u₁ ⟨l₁, f₁⟩ => ?_
  obtain c₁ : ICEnv s₀ u₁ := (CEnvK.of_env h.env).fr f₁ (by decide)
  obtain hin : ∀ r < 4, LanesM (u₁.vpr (tv r)) (fun e => W[16 * g + 4 * r + (e ^^^ 1)]!) := fun r hr e he => by
    obtain hx := xor1_lt he
    obtain hi : 16 * g + 4 * r + (e ^^^ 1) < 256 := by omega_using [hg, hr, hx]
    obtain ew := smix_get g W hi
    rw [ite_eq_right (by omega_using [])] at ew
    rw [l₁ r hr, show 16 * r = 4 * (4 * r) by omega_using [], ea, vword_loadC _ _ _ he]
    dsimp only; rw [← ew]
    exact h.poly.cong _ hi
  obtain k2 : ∀ i < 4, (vword (u₁.vpr .v2) i).toNat = (8347681 : Zq).val := by
    rw [f₁.v _ (by decide)]; exact h.v2
  obtain k3 : ∀ i < 4, (vword (u₁.vpr .v3) i).toNat = (8347681 : Zq).val * 2 ^ 32 / Spec.MlDsa.q := by
    rw [f₁.v _ (by decide)]; exact h.v3
  rw [WP.block_append_iff]
  refine WP.mono (smul_run c₁ (.inl rfl) (hin 0 (by decide)) k2 k3) fun u₂ ⟨S8, f₂⟩ => ?_
  obtain c₂ : ICEnv s₀ u₂ := c₁.fr f₂ (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (smul_run c₂ (.inr (.inl rfl)) (x := fun e => W[16 * g + 4 * 1 + (e ^^^ 1)]!) (by rw [f₂.v _ (by decide)]; exact hin 1 (by decide))
    (by rw [f₂.v _ (by decide)]; exact k2) (by rw [f₂.v _ (by decide)]; exact k3)) fun u₃ ⟨S9, f₃⟩ => ?_
  obtain c₃ : ICEnv s₀ u₃ := c₂.fr f₃ (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (smul_run c₃ (.inr (.inr (.inl rfl))) (x := fun e => W[16 * g + 4 * 2 + (e ^^^ 1)]!)
    (by rw [f₃.v _ (by decide), f₂.v _ (by decide)]; exact hin 2 (by decide))
    (by rw [f₃.v _ (by decide), f₂.v _ (by decide)]; exact k2)
    (by rw [f₃.v _ (by decide), f₂.v _ (by decide)]; exact k3)) fun u₄ ⟨S10, f₄⟩ => ?_
  obtain c₄ : ICEnv s₀ u₄ := c₃.fr f₄ (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (smul_run c₄ (.inr (.inr (.inr rfl))) (x := fun e => W[16 * g + 4 * 3 + (e ^^^ 1)]!)
    (by rw [f₄.v _ (by decide), f₃.v _ (by decide), f₂.v _ (by decide)]; exact hin 3 (by decide))
    (by rw [f₄.v _ (by decide), f₃.v _ (by decide), f₂.v _ (by decide)]; exact k2)
    (by rw [f₄.v _ (by decide), f₃.v _ (by decide), f₂.v _ (by decide)]; exact k3)) fun u₅ ⟨S11, f₅⟩ => ?_
  obtain f₂₅ : Fr [.v8, .v9, .v10, .v11, .v6, .v7] [] u₁ u₅ :=
    (((f₂.mono (by decide) (by simp)).trans' (f₃.mono (by decide) (by simp))).trans'
      (f₄.mono (by decide) (by simp))).trans' (f₅.mono (by decide) (by simp))
  obtain out : ∀ r < 4, Lanes (u₅.vpr (tv r)) (fun e => W[16 * g + 4 * r + (e ^^^ 1)]! * 8347681) := by
    intro r hr
    rcases (by omega_using [hr] : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) with rfl | rfl | rfl | rfl <;> simp only [tv]
    · rw [f₅.v _ (by decide), f₄.v _ (by decide), f₃.v _ (by decide)]; exact S8
    · rw [f₅.v _ (by decide), f₄.v _ (by decide)]; exact S9
    · rw [f₅.v _ (by decide)]; exact S10
    · exact S11
  obtain g₅ : ∀ r, u₅.gpr r = s.gpr r := fun r => by rw [f₂₅.g _ (by simp), f₁.g _ (by simp)]
  refine WP.mono (stores4_run u₅ (x := coeffAddr (F s₀) (16 * g)) (by rw [g₅, h.r5])
    (by rw [g₅, h.r9]) (by rw [g₅, h.r8]) (by rw [g₅, h.r11])
    (by rw [g₅, h.r12]) (by rw [f₂₅.wr, f₁.wr]; exact h.env.inW hp (by omega_using [hg]))
    (by rw [f₂₅.wr, f₁.wr, e16]; exact h.env.inW hp (by omega_using [hg]))
    (by rw [f₂₅.wr, f₁.wr, e32]; exact h.env.inW hp (by omega_using [hg]))
    (by rw [f₂₅.wr, f₁.wr, e48]; exact h.env.inW hp (by omega_using [hg])))
    fun u₆ ⟨m₆, r5₆, r10₆, gk₆, v₆, sy₆, rd₆, wr₆, sp₆, lr₆⟩ => ?_
  obtain hm : u₅.mem = s.mem := by rw [f₂₅.mem, f₁.mem]
  obtain hv : ∀ r, r ∉ [.v8, .v9, .v10, .v11] ++ [.v8, .v9, .v10, .v11, .v6, .v7] → u₆.vpr r = s.vpr r :=
    fun r hr => by rw [List.mem_append, not_or] at hr; rw [v₆, f₂₅.v r hr.2, f₁.v r hr.1]
  obtain hg₆ : ∀ r, r ≠ .r5 → r ≠ .r10 → u₆.gpr r = s.gpr r := fun r h5 h10 => by rw [gk₆ r h5 h10, g₅]
  refine ⟨⟨⟨(hg₆ .r3 (by decide) (by decide)).trans h.env.r3,
      fun i hi => by rw [hv .v4 (by decide)]; exact h.env.v4 i hi,
      (hv .v5 (by decide)).trans h.env.v5, (hv .v16 (by decide)).trans h.env.v16,
      (hv .v17 (by decide)).trans h.env.v17, (hv .v18 (by decide)).trans h.env.v18,
      (hv .v19 (by decide)).trans h.env.v19,
      fun r hr => (hg₆ r (fun e => hr (e ▸ by decide)) (fun e => hr (e ▸ by decide))).trans (h.env.keep r hr),
      by rw [rd₆, f₂₅.rd, f₁.rd, h.env.rd], by rw [wr₆, f₂₅.wr, f₁.wr, h.env.wr],
      by rw [sp₆, f₂₅.sp, f₁.sp, h.env.sp], by rw [lr₆, f₂₅.lr, f₁.lr, h.env.lr], ?_, ?_⟩,
    ?_, (hg₆ .r9 (by decide) (by decide)).trans h.r9,
    (hg₆ .r8 (by decide) (by decide)).trans h.r8,
    (hg₆ .r11 (by decide) (by decide)).trans h.r11,
    (hg₆ .r12 (by decide) (by decide)).trans h.r12, ?_,
    by rw [hv .v2 (by decide)]; exact h.v2, by rw [hv .v3 (by decide)]; exact h.v3, ?_, ?_⟩, ?_⟩
  · rw [m₆, hm, e16, e32, e48]
    exact (((h.env.frame.write (by simp) _ (vector_contains _ (j := 16 * g) (by omega_using [hg]))).write (by simp) _
      (vector_contains _ (j := 16 * g + 4) (by omega_using [hg]))).write (by simp) _
      (vector_contains _ (j := 16 * g + 8) (by omega_using [hg]))).write (by simp) _
      (vector_contains _ (j := 16 * g + 12) (by omega_using [hg]))
  · rw [m₆, hm, e16, e32, e48]
    exact tab_write hp (j := 16 * g + 12) (tab_write hp (j := 16 * g + 8) (tab_write hp (j := 16 * g + 4)
      (tab_write hp (j := 16 * g) h.env.tab (by omega_using [hg]) _) (by omega_using [hg]) _) (by omega_using [hg]) _) (by omega_using [hg]) _
  · rw [r5₆, show (64 : BitVec 64) = BitVec.ofNat 64 (4 * 16) from rfl, ea]
    exact congrArg _ (by omega_using [])
  · rw [r10₆, g₅, h.r10]; exact count_sub hg
  · rw [m₆, hm]
    refine polyLz_store4 (x := fun r => u₅.vpr (tv r)) h.poly (by omega_using [hg]) (fun r hr e he => ?_) (fun i hi hn => ?_)
    · rw [smix_get _ _ (by have := xor1_lt he; omega_using [hg, hr, this]), ite_eq_left (by have := xor1_lt he; omega_using [hr, this]),
        out r hr e he]
      exact ⟨Nat.mod_eq_of_lt (Fin.isLt _), Nat.lt_of_lt_of_le (Fin.isLt _) (by decide)⟩
    · rw [smix_get _ _ hi, smix_get _ _ hi]
      by_cases hi' : i < 16 * g
      · rw [ite_eq_left (by omega_using [hi']), ite_eq_left hi']
      · rw [ite_eq_right (by omega_using [hn, hi']), ite_eq_right hi']
  · intro i hi
    rw [m₆, hm]
    obtain key := coeffAt_store4P (m := s.mem) (p := F s₀) (j := 16 * g) (x := fun r => u₅.vpr (tv r))
      (by omega_using [hg]) (fun _ c => c.toNat < Spec.MlDsa.q) (fun r hr e he => by
        rw [out r hr e he]; exact Fin.isLt _) (i := i) (by omega_using [hi, hg])
    simp only [tv] at key
    by_cases h1 : 16 * g ≤ i ∧ i < 16 * g + 16
    · exact key.1 h1
    · rw [key.2 h1]; exact h.done i (by omega_using [hi, h1])
  · rw [r10₆, g₅, h.r10, show (1 : BitVec 64) = BitVec.ofNat 64 1 from rfl, count_sub hg]
    exact count_nz hg (by decide)

theorem smix_zero (W : Poly) : smix 0 W = W :=
  VG.Proof.MlDsa.Arith.ext_getElem! fun i hi => by rw [smix_get _ _ hi, ite_eq_right (by omega_using [])]

theorem smix_sixteen (W : Poly) : smix 16 W = W.map (· * 8347681) :=
  VG.Proof.MlDsa.Arith.ext_getElem! fun i hi => by
    rw [smix_get _ _ hi, ite_eq_left (by show i < 256; exact hi), VG.Proof.MlDsa.Arith.getElem!_eq _ hi,
      VG.Proof.MlDsa.Arith.getElem!_eq _ hi, Vector.getElem_map]

end VG.Proof.MlDsa.PPC64LE.VNtt

end

end

/-! # ML-DSA's vector inverse NTT on PPC64LE: `vg_mldsa_inv_ntt`

The table of `invK` and the constants (`fill_ok`, `consts_run`, `setup_env`),
the layers of `len = 1` and `len = 2` (`inarrow_ok`), of `len = 4 … 128`
(`iwide_ok`), then the product by `f` (`scale_ok`): Algorithm 42
(`nttInv_eq_layers`). -/

@[expose] public section

namespace VG.Proof.MlDsa.PPC64LE.VNtt

open VG VG.PPC64LE VG.Impl.MlDsa.PPC64LE.VNtt
open VG.Proof.MlDsa.Arith
open VG.Proof.MlKem.PPC64LE (wp_loop_nz)

theorem nttInv_eq_eight (P : Spec.MlDsa.Poly) :
    Spec.MlDsa.nttInv P = (wideInvLens.foldl nttInvLayer (nttInvLayer (nttInvLayer P 1) 2)).map (· * 8347681) := by
  rw [nttInv_eq_layers]
  simp only [nttInvLens, wideInvLens, List.foldl_cons, List.foldl_nil]

/-- An environment kept through a frame that writes only scratch registers. -/
theorem EnvK.fr {K : Nat → Nat} {s₀ u t : State} (h : EnvK K s₀ u) {vs : List VReg} {gs : List Reg}
    (hf : Fr vs gs u t) (hv : ∀ r ∈ vs, r ≠ .v4 ∧ r ≠ .v5 ∧ r ≠ .v16 ∧ r ≠ .v17 ∧ r ≠ .v18 ∧ r ≠ .v19)
    (hg : ∀ r ∈ gs, r ∈ written ∧ r ≠ .r3) : EnvK K s₀ t :=
  ⟨by rw [hf.g _ fun e => (hg _ e).2 rfl]; exact h.r3,
   fun i hi => by rw [hf.v _ fun e => (hv _ e).1 rfl]; exact h.v4 i hi,
   by rw [hf.v _ fun e => (hv _ e).2.1 rfl, h.v5],
   by rw [hf.v _ fun e => (hv _ e).2.2.1 rfl, h.v16], by rw [hf.v _ fun e => (hv _ e).2.2.2.1 rfl, h.v17],
   by rw [hf.v _ fun e => (hv _ e).2.2.2.2.1 rfl, h.v18], by rw [hf.v _ fun e => (hv _ e).2.2.2.2.2 rfl, h.v19],
   fun r hr => by rw [hf.g _ fun e => hr (hg _ e).1]; exact h.keep r hr,
   by rw [hf.rd, h.rd], by rw [hf.wr, h.wr], by rw [hf.sp, h.sp], by rw [hf.lr, h.lr],
   by rw [hf.mem]; exact h.frame, by rw [hf.mem]; exact h.tab⟩

theorem e32 (x : BitVec 64) : x.extractLsb' 0 32 = x.setWidth 32 := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj; simp [hj]

/-- `v` in each lane of `d`, through `r12`. -/
theorem splat_imm (u : State) {d : VReg} {v : Nat} (hv : v < 2 ^ 32) :
    WP isa (.block (loadImm .r12 v ++ ([.mtvsrd d .r12, .vop (.splat true d d 1)] : List Instr))) u fun t =>
      (∀ i < 4, (vword (t.vpr d) i).toNat = v) ∧ Fr [d] [.r12] u t := by
  unfold loadImm
  refine WP.cons exec_lis (WP.cons exec_ori (WP.cons rfl (WP.cons rfl (wp_nil ?_))))
  refine ⟨fun i hi => ?_, ⟨fun r hr => ?_, fun r hr => ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  · simp only [State.writeV, State.write, ite_true]
    rw [vword_ofVWords _ hi, (vword_append _ _).2.1, e32, loadImm_lo hv]
    simpa using hv
  · simp only [List.mem_singleton] at hr
    simp only [State.writeV, hr, ite_false]; rfl
  · simp only [List.mem_singleton] at hr
    simp only [State.writeV, State.write, hr, ite_false]

theorem split2 (l : List Instr) (a b : Instr) (t : List Instr) : l ++ a :: b :: t = (l ++ [a, b]) ++ t := by
  simp

theorem scale_ok {s₀ : State} (hp : Pre s₀) {R : Spec.MlDsa.Poly} {s : State} (h : ILInv s₀ R 256 63 s) :
    WP isa scale s fun s' => IEnv s₀ s' ∧ PolyIs s'.mem (F s₀) (R.map (· * 8347681)) := by
  unfold scale
  refine WP.seq ?_
  simp only [List.append_assoc]
  rw [← List.append_assoc, WP.block_append_iff]
  refine WP.mono (splat_imm s (d := .v2) (v := fInv) (by decide)) fun u₁ ⟨l₁, f₁⟩ => ?_
  rw [split2, WP.block_append_iff]
  refine WP.mono (splat_imm u₁ (d := .v3) (v := shoup fInv) (by decide)) fun u₂ ⟨l₂, f₂⟩ => ?_
  have e₂ : IEnv s₀ u₂ := (h.env.fr f₁ (by decide) (by decide)).fr f₂ (by decide) (by decide)
  have g₂ : ∀ r, r ≠ .r12 → u₂.gpr r = s.gpr r := fun r hr => by
    rw [f₂.g _ (by simp [hr]), f₁.g _ (by simp [hr])]
  have v2 : ∀ i < 4, (vword (u₂.vpr .v2) i).toNat = (8347681 : Spec.MlDsa.Zq).val := fun i hi => by
    rw [f₂.v _ (by decide), l₁ i hi]; rfl
  have v3 : ∀ i < 4, (vword (u₂.vpr .v3) i).toNat = (8347681 : Spec.MlDsa.Zq).val * 2 ^ 32 / Spec.MlDsa.q :=
    fun i hi => by rw [l₂ i hi]; rfl
  refine WP.block_cons_iff.2 ⟨_, rfl, WP.block_cons_iff.2 ⟨_, rfl, WP.block_cons_iff.2 ⟨_, rfl,
    WP.block_cons_iff.2 ⟨_, rfl, WP.block_cons_iff.2 ⟨_, rfl, WP.block_nil ?_⟩⟩⟩⟩⟩
  refine wp_loop_nz (fun g t => SclInv s₀ R g t) (N := 16) (by decide) (fun g hg t ht => sgroup_ok hp hg ht)
    (fun t ht => ⟨ht.env, by
      rw [← smix_sixteen]
      exact polyIs_of_toNat fun i hi => by
        rw [← Nat.mod_eq_of_lt (ht.done i (by show i < 256; exact hi))]; exact ht.poly.cong i hi⟩) ?_
  refine ⟨((((e₂.write (by decide) (by decide) _).write (by decide) (by decide) _).write
      (by decide) (by decide) _).write (by decide) (by decide) _).write (by decide) (by decide) _,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun i hi => absurd hi (by omega_using [])⟩
  · simp only [State.write, reduceCtorEq, ite_false, ite_true]; rw [g₂ _ (by decide), h.env.r3, coeffAddr]
  · simp only [State.write, reduceCtorEq, ite_false]; rw [g₂ _ (by decide)]; exact h.r9
  · rfl
  · rfl
  · rfl
  · rfl
  · exact v2
  · exact v3
  · show PolyLz u₂.mem _ _ _
    rw [f₂.mem, f₁.mem, smix_zero]; exact h.poly

theorem icorrect {s₀ : State} (hp : Pre s₀) :
    WP isa nttInv s₀ fun s => (∀ r ∈ preserved, s.gpr r = s₀.gpr r) ∧ s.sp = s₀.sp ∧ s.lr = s₀.lr ∧
      PolyIs s.mem (F s₀) (Spec.MlDsa.nttInv (polyAt s₀.mem (F s₀))) := by
  unfold nttInv
  have hwr : ∀ p < 256, InRegions s₀.wr (s₀.gpr .r4 + BitVec.ofNat 64 (4 * p)) 4 := fun p hp' => by
    rw [hp.wr]
    exact ⟨polyRegion (S s₀), by simp, VG.Offset.contains_base (k := 1024) _ (by omega_using [hp']) (by omega_using [hp'])⟩
  refine WP.seq ?_
  rw [WP.block_append_iff]
  refine WP.mono (fill_ok invK hwr) fun u hu => WP.mono (consts_run u) fun t ht => ?_
  obtain ⟨env, hP⟩ := setup_env hp hu ht
  refine WP.seq (WP.mono (inarrow_ok hp env hP) fun s₁ ⟨e₁, p₁⟩ => WP.seq (WP.mono (iwide_ok hp e₁ p₁)
    fun s₂ h₂ => WP.mono (scale_ok hp h₂) fun s₃ ⟨e₃, p₃⟩ => ?_))
  refine ⟨fun r hr => e₃.keep r (by revert r hr; decide), e₃.sp, e₃.lr, ?_⟩
  rw [nttInv_eq_eight]; exact p₃

/-! ## Verified -/

theorem ipre_of {s : State} (h : (Proof.MlDsa.nttInvContract PPC64LE.abi 96).pre s) : Pre s := by
  sig_pre [Proof.MlDsa.nttInvContract, Proof.MlDsa.inPlaceContract, Proof.MlDsa.inPlaceSig, PPC64LE.abi,
    PPC64LE.argRegs] at h
  obtain ⟨_, h2, h3, h4, _, _, h7, h8, h9⟩ := h
  exact ⟨h2, h3, h4, h7, h8, h9⟩

theorem iverified : Verified PPC64LE.target nttInv (Proof.MlDsa.nttInvContract PPC64LE.abi 96) := by
  refine ⟨fun s hs => ?_, VG.Taint.constantTime (A := vectorTaint) (Taint.ofRegs [.r3, .r4])
    (fun s₁ s₂ _ _ h => ?_) (by taint_decide), ?_⟩
  · obtain ⟨t, s', he, hpres, hsp, hlr, h⟩ := icorrect (ipre_of hs)
    refine ⟨t, s', he, ⟨hpres, hsp, hlr⟩, ?_⟩
    sig_post [Proof.MlDsa.nttInvContract, Proof.MlDsa.inPlaceContract, Proof.MlDsa.inPlaceSig, PPC64LE.abi,
      PPC64LE.argRegs]
    exact h
  · sig_pub [Proof.MlDsa.nttInvContract, Proof.MlDsa.inPlaceContract, Proof.MlDsa.inPlaceSig, PPC64LE.abi,
      PPC64LE.argRegs] at h
    refine ⟨h.1, fun r hr => ?_⟩
    simp only [VG.PPC64LE.Taint.mem_ofRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact h.2.1
    · exact h.2.2
  · refine ⟨satState, ?_⟩
    sig_apply_check
    · decide +kernel
    · sig_reduce [Proof.MlDsa.nttInvContract, Proof.MlDsa.inPlaceContract, Proof.MlDsa.inPlaceSig, PPC64LE.abi,
        PPC64LE.argRegs]
      sig_and_intros
      all_goals first
        | trivial
        | exact Proof.MlDsa.PPC64LE.Arith.AddSub.reduced_zero _
        | decide +kernel

end VG.Proof.MlDsa.PPC64LE.VNtt

end

end

/-!
# ML-DSA on PPC64LE: `vg_mldsa_multiply_ntt` and `vg_mldsa_multiply_add_ntt`

Four coefficients at a time: one lane's arithmetic, Montgomery's reduction
of the product and then Shoup's product by `2³² mod q` (`vmul_lane`); the
vectors `mont` and `smul` compute (`montV`, `smulV`, `vmul_lanes`); one
symbolic execution of each loop body, for any pointers (`mulBody_ok`,
`mulAddBody_ok`); and the loop invariant, which says which rows of `h` are
done (`Inv`), as `vg_mlkem_add`'s (`Proof/MlKem/PPC64LE/Add.lean`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.PPC64LE.Arith.Mul

open VG VG.PPC64LE VG.Impl.MlDsa.PPC64LE.Arith
open VG.Spec.MlDsa
open VG.Proof.MlDsa.Arith
open VG.Proof.MlDsa.PPC64LE.Arith
open VG.Proof.MlDsa.PPC64LE.VNtt (shoup_lane smulV smul_exec minu_add_lane Fr splat_imm vconst_run vword_loadC
  coeffAt_store vector_contains)
open VG.Proof.MlKem.PPC64LE (wp_loop_nz count_sub count_nz)

theorem mq_lo (p : Nat) : (p % 2 ^ 32 * 58728449 % 2 ^ 32) * 8380417 % 2 ^ 32 = p % 2 ^ 32 := by
  rw [Nat.mod_mul_mod, Nat.mul_assoc, ← Nat.mul_mod_mod, show 58728449 * 8380417 % 2 ^ 32 = 1 by decide,
    Nat.mul_one, Nat.mod_mod]

theorem mont_aux {P M p mq r : Nat} (d1 : 4294967296 * P + r = p) (d2 : 4294967296 * M + r = mq)
    (hM : M < 8380417) : (P + 8380417 - M) * 4294967296 + mq = p + 4294967296 * 8380417 := by
  omega

/-- One lane: Montgomery's reduction of `a·b`, `X = P − M + q`, then Shoup's product
by `2³² mod q`, reduced. -/
theorem vmul_lane (a b qv qiv cv cpv P M H : BitVec 32) (x y : Zq) (hqv : qv.toNat = q)
    (hqi : qiv.toNat = 58728449) (hc : cv.toNat = 4193792) (hcp : cpv.toNat = 4193792 * 2 ^ 32 / q)
    (ha : a.toNat = x.val) (hb : b.toNat = y.val) (hP : P.toNat = a.toNat * b.toNat / 2 ^ 32)
    (hM : M.toNat = (a * b * qiv).toNat * qv.toNat / 2 ^ 32)
    (hH : H.toNat = (P - M + qv).toNat * cpv.toNat / 2 ^ 32) :
    (minu32 ((P - M + qv) * cv - H * qv) ((P - M + qv) * cv - H * qv - qv)).toNat = (x * y).val := by
  have hq : 0 < qv.toNat := by rw [hqv]; decide
  have hq2 : 2 * qv.toNat ≤ 2 ^ 32 := by rw [hqv]; decide
  rw [shoup_lane _ H qv cv cpv hq hq2 (by rw [hcp, hc, hqv]) hH, val_mul, hc, hqv]
  have hm : (a * b * qiv).toNat = a.toNat * b.toNat % 2 ^ 32 * 58728449 % 2 ^ 32 := by
    rw [BitVec.toNat_mul, BitVec.toNat_mul, hqi]
  have hlo := mq_lo (a.toNat * b.toNat)
  rw [← hm] at hlo
  have hpq : a.toNat * b.toNat < 8380417 * 8380417 := by
    rw [ha, hb]; exact Nat.mul_lt_mul'' x.isLt y.isLt
  rw [hm] at hM
  have hml : a.toNat * b.toNat % 2 ^ 32 * 58728449 % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  rw [← hm] at hM hml
  rw [hqv, show q = 8380417 from rfl] at hM
  rw [← ha, ← hb, show q = 8380417 from rfl]
  have hX : (P - M + qv).toNat = P.toNat + 8380417 - M.toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_sub, hqv, show q = 8380417 from rfl]
    omega
  rw [hX]
  generalize a.toNat * b.toNat = p at *
  generalize (a * b * qiv).toNat = m at *
  obtain hPl : P.toNat < 8380417 := by
    rw [hP, Nat.div_lt_iff_lt_mul (by decide)]; omega
  obtain hMl : M.toNat < 8380417 := by
    rw [hM, Nat.div_lt_iff_lt_mul (by decide)]; omega
  have d1 := Nat.div_add_mod p (2 ^ 32)
  have d2 := Nat.div_add_mod (m * 8380417) (2 ^ 32)
  rw [← hP] at d1
  rw [← hM, hlo] at d2
  obtain e : (P.toNat + 8380417 - M.toNat) * 2 ^ 32 = p + (2 ^ 32 - m) * 8380417 := by
    have := mont_aux d1 d2 hMl
    rw [Nat.sub_mul]
    have hmq : m * 8380417 ≤ 2 ^ 32 * 8380417 := Nat.mul_le_mul_right _ (Nat.le_of_lt hml)
    omega
  obtain e2 : (P.toNat + 8380417 - M.toNat) * 2 ^ 32 =
      (P.toNat + 8380417 - M.toNat) * 4193792 + (P.toNat + 8380417 - M.toNat) * 512 * 8380417 := by
    rw [Nat.mul_assoc, ← Nat.mul_add]
  rw [← Nat.add_mul_mod_self_right _ ((P.toNat + 8380417 - M.toNat) * 512), ← e2, e,
    Nat.add_mul_mod_self_right]

/-! ## The vectors -/

/-- `X`, as `mont` leaves it in `v8`, from `a` (`v8`), `b` (`v9`), `q⁻¹`
(`v1`), `q` (`v4`) and the control `c` (`v5`). -/
def montV (a b qi qv c : BitVec 128) : BitVec 128 :=
  addV (subV (permV (mulEV a b) (mulOV a b) c)
    (permV (mulEV (loV (loV a b) qi) qv) (mulOV (loV (loV a b) qi) qv) c)) qv

set_option linter.unusedSimpArgs false in
theorem mont_exec (s : State) :
    WP isa (.block mont) s fun t =>
      t.vpr .v8 = montV (s.vpr .v8) (s.vpr .v9) (s.vpr .v1) (s.vpr .v4) (s.vpr .v5) ∧
      VOnly [.v6, .v7, .v8, .v9] s t ∧ t.syms = s.syms := by
  unfold mont
  refine wp_vop (eval_mulE _ _ _ _) ?_; simp only [vpr_writeV, reduceCtorEq, ite_true, ite_false]
  refine wp_vop (eval_mulO _ _ _ _) ?_; simp only [vpr_writeV, reduceCtorEq, ite_true, ite_false]
  refine wp_vop (eval_perm _ _ _ _ _) ?_; simp only [vpr_writeV, reduceCtorEq, ite_true, ite_false]
  refine wp_vop (eval_lo _ _ _ _) ?_; simp only [vpr_writeV, reduceCtorEq, ite_true, ite_false]
  refine wp_vop (eval_lo _ _ _ _) ?_; simp only [vpr_writeV, reduceCtorEq, ite_true, ite_false]
  refine wp_vop (eval_mulE _ _ _ _) ?_; simp only [vpr_writeV, reduceCtorEq, ite_true, ite_false]
  refine wp_vop (eval_mulO _ _ _ _) ?_; simp only [vpr_writeV, reduceCtorEq, ite_true, ite_false]
  refine wp_vop (eval_perm _ _ _ _ _) ?_; simp only [vpr_writeV, reduceCtorEq, ite_true, ite_false]
  refine wp_vop (eval_sub _ _ _ _) ?_; simp only [vpr_writeV, reduceCtorEq, ite_true, ite_false]
  refine wp_vop (eval_add _ _ _ _) ?_; simp only [vpr_writeV, reduceCtorEq, ite_true, ite_false]
  refine WP.block_nil ?_
  refine ⟨rfl, ⟨fun r hr => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  rotate_left
  all_goals try simp only [gpr_writeV, mem_writeV, rd_writeV, wr_writeV, sp_writeV, lr_writeV, syms_writeV]
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  obtain ⟨r1, r2, r3, r4⟩ := hr
  simp only [vpr_writeV, r1, r2, r3, r4, ite_false]

/-- Lane `i` of the product, from its operands' lanes. -/
theorem vmul_lanes {A B QI Q C CP : BitVec 128} {x y : Zq} {i : Nat} (hi : i < 4)
    (hA : (vword A i).toNat = x.val) (hB : (vword B i).toNat = y.val) (hQI : (vword QI i).toNat = qInv)
    (hQ : (vword Q i).toNat = q) (hC : (vword C i).toNat = cR) (hCP : (vword CP i).toNat = cRp) :
    (vword (smulV (montV A B QI Q hiC) C CP Q hiC) i).toNat = (x * y).val := by
  have hX : vword (montV A B QI Q hiC) i = vword (permV (mulEV A B) (mulOV A B) hiC) i -
      vword (permV (mulEV (loV (loV A B) QI) Q) (mulOV (loV (loV A B) QI) Q) hiC) i + vword Q i := by
    simp only [montV, vword_addV _ _ hi, vword_subV _ _ hi]
  simp only [smulV, vword_minV _ _ hi, vword_subV _ _ hi, vword_loV _ _ hi]
  rw [hX]
  refine vmul_lane (vword A i) (vword B i) (vword Q i) (vword QI i) (vword C i) (vword CP i) _ _ _ x y hQ
    hQI hC hCP hA hB (vword_hi A B hi) ?_ ?_
  · rw [vword_hi _ _ hi, vword_loV _ _ hi, vword_loV _ _ hi]
  · rw [vword_hi _ _ hi, hX]

/-! ## The constants -/

/-- The constants in `v1` … `v5`. -/
structure Ks (s : State) : Prop where
  v1 : ∀ i < 4, (vword (s.vpr .v1) i).toNat = qInv
  v2 : ∀ i < 4, (vword (s.vpr .v2) i).toNat = cR
  v3 : ∀ i < 4, (vword (s.vpr .v3) i).toNat = cRp
  v4 : ∀ i < 4, (vword (s.vpr .v4) i).toNat = q
  v5 : s.vpr .v5 = hiC

theorem Ks.keep {s t : State} (h : Ks s)
    (hv : ∀ v, v ≠ .v6 → v ≠ .v7 → v ≠ .v8 → v ≠ .v9 → t.vpr v = s.vpr v) : Ks t :=
  ⟨by rw [hv _ (by decide) (by decide) (by decide) (by decide)]; exact h.v1,
   by rw [hv _ (by decide) (by decide) (by decide) (by decide)]; exact h.v2,
   by rw [hv _ (by decide) (by decide) (by decide) (by decide)]; exact h.v3,
   by rw [hv _ (by decide) (by decide) (by decide) (by decide)]; exact h.v4,
   by rw [hv _ (by decide) (by decide) (by decide) (by decide)]; exact h.v5⟩

theorem vconsts_ok (s : State) :
    WP isa (.block vconsts) s fun t => Ks t ∧ t.gpr .r6 = 0#64 ∧ t.gpr .r7 = BitVec.ofNat 64 64 ∧
      (∀ r, r ≠ .r6 → r ≠ .r7 → r ≠ .r11 → r ≠ .r12 → t.gpr r = s.gpr r) ∧ t.mem = s.mem ∧
      t.rd = s.rd ∧ t.wr = s.wr ∧ t.sp = s.sp ∧ t.lr = s.lr := by
  unfold vconsts splatC
  rw [WP.block_append_iff]
  refine WP.mono (splat_imm s (d := .v4) (by decide)) fun u₄ ⟨l₄, f₄⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (splat_imm u₄ (d := .v1) (by decide)) fun u₁ ⟨l₁, f₁⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (splat_imm u₁ (d := .v2) (by decide)) fun u₂ ⟨l₂, f₂⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (splat_imm u₂ (d := .v3) (by decide)) fun u₃ ⟨l₃, f₃⟩ => ?_
  rw [WP.block_append_iff]
  unfold Impl.MlDsa.PPC64LE.VNtt.ctl
  refine WP.mono (vconst_run u₃ (d := .v5) (by decide) (by decide) _ _)
    fun t ⟨d₅, v₅, g₅, m₅, rd₅, wr₅, sp₅, lr₅, _⟩ => ?_
  refine WP.cons (exec_li (by decide)) (WP.cons (exec_li (by decide)) (wp_nil ?_))
  have gg : ∀ r, r ≠ .r11 → r ≠ .r12 → t.gpr r = s.gpr r := fun r h1 h2 => by
    rw [g₅ r h1 h2, f₃.g r (by simp [h2]), f₂.g r (by simp [h2]), f₁.g r (by simp [h2]), f₄.g r (by simp [h2])]
  refine ⟨⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, ?_⟩, ?_, ?_, fun r h6 h7 h11 h12 => ?_,
    ?_, ?_, ?_, ?_, ?_⟩
  · simp only [State.write]
    rw [v₅ _ (by decide) (by decide) (by decide), f₃.v _ (by decide), f₂.v _ (by decide), l₁ i hi]
  · simp only [State.write]
    rw [v₅ _ (by decide) (by decide) (by decide), f₃.v _ (by decide), l₂ i hi]
  · simp only [State.write]
    rw [v₅ _ (by decide) (by decide) (by decide), l₃ i hi]
  · simp only [State.write]
    rw [v₅ _ (by decide) (by decide) (by decide), f₃.v _ (by decide), f₂.v _ (by decide), f₁.v _ (by decide),
      l₄ i hi]; rfl
  · simp only [State.write]; rw [d₅]; decide
  · simp [State.write]
  · simp [State.write]
  · simp only [State.write, h6, h7, ite_false]; exact gg r h11 h12
  · simp only [State.write]; rw [m₅, f₃.mem, f₂.mem, f₁.mem, f₄.mem]
  · simp only [State.write]; rw [rd₅, f₃.rd, f₂.rd, f₁.rd, f₄.rd]
  · simp only [State.write]; rw [wr₅, f₃.wr, f₂.wr, f₁.wr, f₄.wr]
  · simp only [State.write]; rw [sp₅, f₃.sp, f₂.sp, f₁.sp, f₄.sp]
  · simp only [State.write]; rw [lr₅, f₃.lr, f₂.lr, f₁.lr, f₄.lr]

/-! ## The loop bodies -/

/-- What an iteration of either loop does: it stores the row it leaves in
`v8`, and keeps the constants. -/
structure Step (s s' : State) : Prop where
  mem : s'.mem = s.mem.write (s.gpr .r3 + s.gpr .r6) 16 (swapDwords (s'.vpr .v8))
  r6 : s'.gpr .r6 = s.gpr .r6 + 16
  r7 : s'.gpr .r7 = s.gpr .r7 - 1
  g : ∀ r, r ≠ .r6 → r ≠ .r7 → s'.gpr r = s.gpr r
  v : ∀ v, v ≠ .v6 → v ≠ .v7 → v ≠ .v8 → v ≠ .v9 → s'.vpr v = s.vpr v
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr
  sp : s'.sp = s.sp
  lr : s'.lr = s.lr

/-- The rows of `h`, `f` and `g` an iteration reads. -/
abbrev rowH (s : State) : BitVec 128 := swapDwords (s.mem.read (s.gpr .r3 + s.gpr .r6) 16)
abbrev rowF (s : State) : BitVec 128 := swapDwords (s.mem.read (s.gpr .r4 + s.gpr .r6) 16)
abbrev rowG (s : State) : BitVec 128 := swapDwords (s.mem.read (s.gpr .r5 + s.gpr .r6) 16)

/-- The product of the rows, as the loops compute it. -/
abbrev prodV (s : State) : BitVec 128 :=
  smulV (montV (rowF s) (rowG s) (s.vpr .v1) (s.vpr .v4) (s.vpr .v5)) (s.vpr .v2) (s.vpr .v3) (s.vpr .v4)
    (s.vpr .v5)

section
variable {s : State} (ia : InRegions (s.rd ++ s.wr) (s.gpr .r4 + s.gpr .r6) 16)
  (ib : InRegions (s.rd ++ s.wr) (s.gpr .r5 + s.gpr .r6) 16) (oa : InRegions s.wr (s.gpr .r3 + s.gpr .r6) 16)
include ia ib oa

omit oa in
/-- The loads, `mont` and `smul`: the product in `v8`. -/
theorem prod_run {l : List Instr} {Q : State → Prop}
    (k : ∀ t, t.vpr .v8 = prodV s → VOnly [.v6, .v7, .v8, .v9] s t → WP isa (.block l) t Q) :
    WP isa (.block (vrows ++ mont ++ Impl.MlDsa.PPC64LE.VNtt.smul .v8 ++ l)) s Q := by
  simp only [vrows, List.append_assoc, List.cons_append, List.nil_append]
  refine WP.cons (exec_lxvd2x .v8 .r4 .r6 s (by decide) ia) (WP.cons (exec_lxvd2x .v9 .r5 .r6 _ (by decide)
    (by simpa only [rd_writeV, wr_writeV, gpr_writeV] using ib)) ?_)
  rw [WP.block_append_iff]
  refine WP.mono (mont_exec _) fun t₁ ⟨e₁, o₁, _⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (smul_exec t₁ (.inl rfl)) fun t₂ ⟨e₂, o₂, _⟩ => ?_
  have o₀ : VOnly [.v8, .v9] s ((s.writeV .v8 (rowF s)).writeV .v9 (swapDwords
      ((s.writeV .v8 (rowF s)).mem.read ((s.writeV .v8 (rowF s)).gpr .r5 + (s.writeV .v8 (rowF s)).gpr .r6) 16))) :=
    ⟨fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      simp only [vpr_writeV, hr.1, hr.2, ite_false], rfl, rfl, rfl, rfl, rfl, rfl⟩
  have o := o₀.trans (o₁.trans o₂)
  refine k t₂ ?_ (o.weaken (by decide))
  rw [e₂, e₁]
  simp only [vpr_writeV, mem_writeV, gpr_writeV, ite_true, ite_false, reduceCtorEq]
  rw [o₁.v _ (by decide), o₁.v _ (by decide), o₁.v _ (by decide), o₁.v _ (by decide)]
  simp only [vpr_writeV, ite_false, reduceCtorEq]

end

/-- The store of `v8`, and on to the next row. -/
theorem tail_run {t : State} (oa : InRegions t.wr (t.gpr .r3 + t.gpr .r6) 16) :
    WP isa (.block vtail) t fun s' =>
      s'.mem = t.mem.write (t.gpr .r3 + t.gpr .r6) 16 (swapDwords (t.vpr .v8)) ∧
      s'.gpr .r6 = t.gpr .r6 + 16 ∧ s'.gpr .r7 = t.gpr .r7 - 1 ∧
      (∀ r, r ≠ .r6 → r ≠ .r7 → s'.gpr r = t.gpr r) ∧ s'.vpr = t.vpr ∧
      s'.rd = t.rd ∧ s'.wr = t.wr ∧ s'.sp = t.sp ∧ s'.lr = t.lr := by
  refine WP.cons (exec_stxvd2x .v8 .r3 .r6 t (by decide) oa) (WP.cons (exec_addi (by decide) (by decide))
    (WP.cons (exec_subi (by decide) (by decide)) (wp_nil ?_)))
  refine ⟨rfl, ?_, ?_, fun r h6 h7 => ?_, rfl, rfl, rfl, rfl, rfl⟩
  · simp only [State.write, ite_true, reduceCtorEq, ite_false]; rfl
  · simp only [State.write, ite_true]; rfl
  · simp only [State.write, h6, h7, ite_false]

theorem step_of {s t s' : State} (o : VOnly [.v6, .v7, .v8, .v9] s t)
    (h : s'.mem = t.mem.write (t.gpr .r3 + t.gpr .r6) 16 (swapDwords (t.vpr .v8)) ∧
      s'.gpr .r6 = t.gpr .r6 + 16 ∧ s'.gpr .r7 = t.gpr .r7 - 1 ∧
      (∀ r, r ≠ .r6 → r ≠ .r7 → s'.gpr r = t.gpr r) ∧ s'.vpr = t.vpr ∧
      s'.rd = t.rd ∧ s'.wr = t.wr ∧ s'.sp = t.sp ∧ s'.lr = t.lr) : Step s s' := by
  obtain ⟨m, r6, r7, g, v, rd, wr, sp, lr⟩ := h
  refine ⟨by rw [m, v, o.mem, o.gpr], by rw [r6, o.gpr], by rw [r7, o.gpr], fun r h6 h7 => by rw [g r h6 h7, o.gpr],
    fun w h6 h7 h8 h9 => by rw [v, o.v w (by simp [h6, h7, h8, h9])], by rw [rd, o.rd], by rw [wr, o.wr],
    by rw [sp, o.sp], by rw [lr, o.lr]⟩

section
variable {s : State} (ia : InRegions (s.rd ++ s.wr) (s.gpr .r4 + s.gpr .r6) 16)
  (ib : InRegions (s.rd ++ s.wr) (s.gpr .r5 + s.gpr .r6) 16) (oa : InRegions s.wr (s.gpr .r3 + s.gpr .r6) 16)
include ia ib oa

theorem mulBody_ok : WP isa (.block mulBody) s fun s' => Step s s' ∧ s'.vpr .v8 = prodV s := by
  unfold mulBody
  refine prod_run ia ib fun t e o => ?_
  refine WP.mono (tail_run (by rw [o.wr, o.gpr]; exact oa)) fun s' h => ⟨step_of o h, by rw [h.2.2.2.2.1, e]⟩

/-- `h[i] + p`, reduced. -/
abbrev addHV (s : State) : BitVec 128 :=
  minV (addV (prodV s) (rowH s)) (subV (addV (prodV s) (rowH s)) (s.vpr .v4))

omit ia ib oa in
set_option linter.unusedSimpArgs false in
theorem addH_run {t : State} (ic : InRegions (t.rd ++ t.wr) (t.gpr .r3 + t.gpr .r6) 16) :
    WP isa (.block addH) t fun u =>
      u.vpr .v8 = minV (addV (t.vpr .v8) (rowH t)) (subV (addV (t.vpr .v8) (rowH t)) (t.vpr .v4)) ∧
      VOnly [.v8, .v9] t u := by
  unfold addH
  refine WP.cons (exec_lxvd2x .v9 .r3 .r6 t (by decide) ic) ?_
  refine wp_vop (eval_add _ _ _ _) ?_
  refine wp_vop (eval_sub _ _ _ _) ?_
  refine wp_vop (eval_min _ _ _ _) ?_
  refine WP.block_nil ?_
  refine ⟨?_, ⟨fun r hr => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · simp only [vpr_writeV, reduceCtorEq, ite_true, ite_false]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [vpr_writeV, hr.1, hr.2, ite_false]
  all_goals simp only [gpr_writeV, mem_writeV, rd_writeV, wr_writeV, sp_writeV, lr_writeV]

theorem mulAddBody_ok : WP isa (.block mulAddBody) s fun s' => Step s s' ∧ s'.vpr .v8 = addHV s := by
  unfold mulAddBody
  rw [List.append_assoc _ addH vtail]
  refine prod_run ia ib fun t e o => ?_
  obtain ⟨R, hR, hc⟩ := oa
  rw [WP.block_append_iff]
  refine WP.mono (addH_run (by rw [o.rd, o.wr, o.gpr]; exact ⟨R, List.mem_append_right _ hR, hc⟩)) fun u ⟨e', o'⟩ => ?_
  refine WP.mono (tail_run (by rw [o'.wr, o'.gpr, o.wr, o.gpr]; exact ⟨R, hR, hc⟩))
    fun s' h => ⟨step_of ((o.trans o').weaken (by decide)) h, ?_⟩
  rw [h.2.2.2.2.1, e', e]
  simp only [rowH, o.mem, o.gpr]
  rw [o.v .v4 (by decide)]

end

/-! ## The loop -/

section
variable (s₀ : State)

abbrev H : Addr := s₀.gpr .r3
abbrev F : Addr := s₀.gpr .r4
abbrev G : Addr := s₀.gpr .r5

end

/-- The precondition of both functions (`h` is reduced for `multiplyAddNTT`). -/
structure Pre (s₀ : State) : Prop where
  rd : s₀.rd = [polyRegion (F s₀), polyRegion (G s₀)]
  wr : s₀.wr = [polyRegion (H s₀)]
  hf : (polyRegion (H s₀)).Disjoint (polyRegion (F s₀))
  hg : (polyRegion (H s₀)).Disjoint (polyRegion (G s₀))
  fitH : (H s₀).toNat + 1024 ≤ 2 ^ 64
  fitF : (F s₀).toNat + 1024 ≤ 2 ^ 64
  fitG : (G s₀).toNat + 1024 ≤ 2 ^ 64
  redF : Reduced s₀.mem (F s₀)
  redG : Reduced s₀.mem (G s₀)

/-- After `i` rows, writing `out j` to coefficient `j` of `h`. -/
structure Inv (out : Nat → BitVec 32) (s₀ : State) (i : Nat) (s : State) : Prop where
  r3 : s.gpr .r3 = H s₀
  r4 : s.gpr .r4 = F s₀
  r5 : s.gpr .r5 = G s₀
  r6 : s.gpr .r6 = BitVec.ofNat 64 (16 * i)
  r7 : s.gpr .r7 = BitVec.ofNat 64 (64 - i)
  ks : Ks s
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr
  sp : s.sp = s₀.sp
  lr : s.lr = s₀.lr
  pres : ∀ r ∈ preserved, s.gpr r = s₀.gpr r
  frame : Frame [polyRegion (H s₀)] s₀.mem s.mem
  coeff : ∀ j < 256, coeffAt s.mem (H s₀) j = if j < 4 * i then out j else coeffAt s₀.mem (H s₀) j

theorem row_addr (p : Addr) (i : Nat) : p + BitVec.ofNat 64 (16 * i) = coeffAddr p (4 * i) := by
  rw [coeffAddr, ← Nat.mul_assoc]

section
variable {out : Nat → BitVec 32} {s₀ : State} (hp : Pre s₀) {i : Nat} (hi : i < 64) {s : State}
  (h : Inv out s₀ i s) {e : Nat} (he : e < 4)
include hi h he

theorem rowF_word (hp : Pre s₀) : vword (rowF s) e = coeffAt s₀.mem (F s₀) (4 * i + (e ^^^ 1)) := by
  rw [rowF, h.r4, h.r6, row_addr, h.frame.read (r := polyRegion (F s₀)) (vector_contains _ (by omega))
      (fun r hr => by rw [List.mem_singleton] at hr; subst hr; exact hp.hf.symm) (by decide),
    vword_loadC _ _ _ he]

theorem rowG_word (hp : Pre s₀) : vword (rowG s) e = coeffAt s₀.mem (G s₀) (4 * i + (e ^^^ 1)) := by
  rw [rowG, h.r5, h.r6, row_addr, h.frame.read (r := polyRegion (G s₀)) (vector_contains _ (by omega))
      (fun r hr => by rw [List.mem_singleton] at hr; subst hr; exact hp.hg.symm) (by decide),
    vword_loadC _ _ _ he]

theorem rowH_word : vword (rowH s) e = coeffAt s₀.mem (H s₀) (4 * i + (e ^^^ 1)) := by
  have := xor1_lt he
  rw [rowH, h.r3, h.r6, row_addr, vword_loadC _ _ _ he, h.coeff _ (by omega), ite_eq_right (by omega)]

end

/-- One iteration, from the row the body stores. -/
theorem inv_step {out : Nat → BitVec 32} {s₀ : State} (hp : Pre s₀) {i : Nat} (hi : i < 64)
    {s : State} (h : Inv out s₀ i s) {body : List Instr}
    (hb : InRegions (s.rd ++ s.wr) (s.gpr .r4 + s.gpr .r6) 16 → InRegions (s.rd ++ s.wr) (s.gpr .r5 + s.gpr .r6) 16 →
      InRegions s.wr (s.gpr .r3 + s.gpr .r6) 16 →
      WP isa (.block body) s fun s' => Step s s' ∧ ∀ e < 4, vword (s'.vpr .v8) e = out (4 * i + (e ^^^ 1))) :
    WP isa (.block body) s fun s' => Inv out s₀ (i + 1) s' ∧ (s'.gpr .r7 != 0) = decide (i + 1 ≠ 64) := by
  have cH := vector_contains (H s₀) (j := 4 * i) (by omega)
  have cF := vector_contains (F s₀) (j := 4 * i) (by omega)
  have cG := vector_contains (G s₀) (j := 4 * i) (by omega)
  have eH : s.gpr .r3 + s.gpr .r6 = coeffAddr (H s₀) (4 * i) := by rw [h.r3, h.r6, row_addr]
  have eF : s.gpr .r4 + s.gpr .r6 = coeffAddr (F s₀) (4 * i) := by rw [h.r4, h.r6, row_addr]
  have eG : s.gpr .r5 + s.gpr .r6 = coeffAddr (G s₀) (4 * i) := by rw [h.r5, h.r6, row_addr]
  refine WP.mono (hb ?_ ?_ ?_) fun s' ⟨st, hw⟩ => ⟨⟨?_, ?_, ?_, ?_, ?_, h.ks.keep st.v, st.rd.trans h.rd,
    st.wr.trans h.wr, st.sp.trans h.sp, st.lr.trans h.lr, fun r hr => ?_, ?_, fun j hj => ?_⟩, ?_⟩
  · rw [h.rd, h.wr, hp.rd, hp.wr, eF]; exact ⟨_, by simp, cF⟩
  · rw [h.rd, h.wr, hp.rd, hp.wr, eG]; exact ⟨_, by simp, cG⟩
  · rw [h.wr, hp.wr, eH]; exact ⟨_, by simp, cH⟩
  · rw [st.g _ (by decide) (by decide), h.r3]
  · rw [st.g _ (by decide) (by decide), h.r4]
  · rw [st.g _ (by decide) (by decide), h.r5]
  · rw [st.r6, h.r6, show (16 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ← BitVec.ofNat_add, Nat.mul_succ]
  · rw [st.r7, h.r7, show (1 : BitVec 64) = BitVec.ofNat 64 1 from rfl, count_sub hi]
  · have : r ≠ .r6 ∧ r ≠ .r7 := by revert r hr; decide
    rw [st.g r this.1 this.2, h.pres r hr]
  · rw [st.mem, eH]
    exact h.frame.write (List.mem_singleton_self _) _ cH
  · rw [st.mem, eH, coeffAt_store _ _ (by omega) _ hj, h.coeff j hj]
    by_cases hr : 4 * i ≤ j ∧ j < 4 * i + 4
    · have l := xor1_lt (e := j - 4 * i) (by omega)
      rw [ite_eq_left hr, ite_eq_left (by omega), hw _ l, xor1_xor1, Nat.add_sub_cancel' hr.1]
    · rw [ite_eq_right hr]
      by_cases hj' : j < 4 * i
      · rw [ite_eq_left hj', ite_eq_left (by omega)]
      · rw [ite_eq_right hj', ite_eq_right (by omega)]
  · rw [st.r7, h.r7, show (1 : BitVec 64) = BitVec.ofNat 64 1 from rfl, count_sub hi]
    exact count_nz hi (by decide)

/-- The whole loop. -/
theorem loop_ok {out : Nat → BitVec 32} {s₀ : State} (hp : Pre s₀) {body : List Instr}
    (hb : ∀ i < 64, ∀ s, Inv out s₀ i s → InRegions (s.rd ++ s.wr) (s.gpr .r4 + s.gpr .r6) 16 →
      InRegions (s.rd ++ s.wr) (s.gpr .r5 + s.gpr .r6) 16 → InRegions s.wr (s.gpr .r3 + s.gpr .r6) 16 →
      WP isa (.block body) s fun s' => Step s s' ∧ ∀ e < 4, vword (s'.vpr .v8) e = out (4 * i + (e ^^^ 1))) :
    WP isa (.seq (.block vconsts) (.loop (.block body) (.nonzero .d .r7))) s₀ (Inv out s₀ 64) := by
  refine WP.seq (WP.mono (vconsts_ok s₀) fun s ⟨ks, r6, r7, g, m, rd, wr, sp, lr⟩ => ?_)
  refine wp_loop_nz (Inv out s₀) (N := 64) (by decide)
    (fun i hi s h => inv_step hp hi h (hb i hi s h)) (fun _ h => h) ?_
  have n : ∀ r ∈ preserved, r ≠ .r6 ∧ r ≠ .r7 ∧ r ≠ .r11 ∧ r ≠ .r12 := by decide
  exact ⟨by rw [g _ (by decide) (by decide) (by decide) (by decide)],
    by rw [g _ (by decide) (by decide) (by decide) (by decide)],
    by rw [g _ (by decide) (by decide) (by decide) (by decide)], r6, r7, ks, rd, wr, sp, lr,
    fun r hr => g r (n r hr).1 (n r hr).2.1 (n r hr).2.2.1 (n r hr).2.2.2, m ▸ Frame.refl _ _,
    fun j _ => by rw [m]; rfl⟩

/-! ## Correctness -/

/-- The value stored in coefficient `j` by `vg_mldsa_multiply_ntt`. -/
def mulOut (s₀ : State) (j : Nat) : BitVec 32 :=
  BitVec.ofNat 32 ((multiplyNTT (polyAt s₀.mem (F s₀)) (polyAt s₀.mem (G s₀)))[j]!).val

/-- The value stored in coefficient `j` by `vg_mldsa_multiply_add_ntt`. -/
def mulAddOut (s₀ : State) (j : Nat) : BitVec 32 :=
  BitVec.ofNat 32 ((add (polyAt s₀.mem (H s₀)) (multiplyNTT (polyAt s₀.mem (F s₀)) (polyAt s₀.mem (G s₀))))[j]!).val

theorem ofNat_val {w : BitVec 32} {x : Zq} (h : w.toNat = x.val) : w = BitVec.ofNat 32 x.val := by
  apply BitVec.eq_of_toNat_eq
  rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]

section
variable {out : Nat → BitVec 32} {s₀ : State} (hp : Pre s₀) {i : Nat} (hi : i < 64) {s : State}
  (h : Inv out s₀ i s) {e : Nat} (he : e < 4)
include hp hi h he

/-- Lane `e` of the product of the rows. -/
theorem prod_lane :
    (vword (prodV s) e).toNat = ((multiplyNTT (polyAt s₀.mem (F s₀)) (polyAt s₀.mem (G s₀)))[4 * i + (e ^^^ 1)]!).val := by
  have hk : 4 * i + (e ^^^ 1) < 256 := by have := xor1_lt he; omega
  rw [prodV, h.ks.v5, mul_get _ _ hk]
  exact vmul_lanes he (by rw [rowF_word hi h he hp, polyAt_val hp.redF hk])
    (by rw [rowG_word hi h he hp, polyAt_val hp.redG hk]) (h.ks.v1 e he) (h.ks.v4 e he) (h.ks.v2 e he)
    (h.ks.v3 e he)

theorem mul_lane : vword (prodV s) e = mulOut s₀ (4 * i + (e ^^^ 1)) := ofNat_val (prod_lane hp hi h he)

theorem mulAdd_lane (hrH : Reduced s₀.mem (H s₀)) : vword (addHV s) e = mulAddOut s₀ (4 * i + (e ^^^ 1)) := by
  have hk : 4 * i + (e ^^^ 1) < 256 := by have := xor1_lt he; omega
  refine ofNat_val ?_
  have hq : 0 < (vword (s.vpr .v4) e).toNat := by rw [h.ks.v4 e he]; decide
  have hq2 : 2 * (vword (s.vpr .v4) e).toNat ≤ 2 ^ 32 := by rw [h.ks.v4 e he]; decide
  have hP : (vword (prodV s) e).toNat < (vword (s.vpr .v4) e).toNat := by
    rw [prod_lane hp hi h he, h.ks.v4 e he]; exact Fin.isLt _
  have hH : (vword (rowH s) e).toNat < (vword (s.vpr .v4) e).toNat := by
    rw [rowH_word hi h he, h.ks.v4 e he]; exact hrH _ hk
  simp only [addHV, vword_minV _ _ he, vword_subV _ _ he, vword_addV _ _ he]
  rw [minu_add_lane hq hq2 hP hH, prod_lane hp hi h he, rowH_word hi h he, h.ks.v4 e he, add_get _ _ hk,
    val_add', polyAt_val hrH hk, Nat.add_comm]

end

/-- The loop's result: `h` is `out` of each coefficient. -/
theorem polyIs_of_inv {out : Nat → BitVec 32} {s₀ s : State} {g : Poly}
    (h : Inv out s₀ 64 s) (hg : ∀ j < 256, out j = BitVec.ofNat 32 (g[j]!).val) :
    PolyIs s.mem (H s₀) g :=
  polyIs_of_toNat fun j hj => by
    rw [h.coeff j hj, ite_eq_left (by omega), hg j hj, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have := val_lt g[j]!; omega_using [this])]

/-! ## Verified -/

theorem pre_of {s : State} (h : (Proof.MlDsa.mulContract PPC64LE.abi).pre s) : Pre s := by
  sig_pre [Proof.MlDsa.mulContract, Proof.MlDsa.mulSig, PPC64LE.abi, PPC64LE.argRegs] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

theorem pre_of_add {s : State} (h : (Proof.MlDsa.mulAddContract PPC64LE.abi).pre s) :
    Pre s ∧ Reduced s.mem (H s) := by
  sig_pre [Proof.MlDsa.mulAddContract, Proof.MlDsa.mulSig, PPC64LE.abi, PPC64LE.argRegs] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  exact ⟨⟨h1, h2, h3, h4, h5, h6, h7, h9, h10⟩, h8⟩

/-- A state satisfying the precondition. -/
def satState : State where
  gpr r := match r with
    | .r3 => 0x1000 | .r4 => 0x2000 | .r5 => 0x3000 | _ => 0
  lr := 0
  sp := 0x8000
  mem _ := 0
  rd := [⟨0x2000, 1024⟩, ⟨0x3000, 1024⟩]
  wr := [⟨0x1000, 1024⟩]

theorem mul_verified : Verified PPC64LE.target mul (Proof.MlDsa.mulContract PPC64LE.abi) := by
  refine ⟨fun s hs => ?_, VG.Taint.constantTime (A := vectorTaint) (Taint.ofRegs [.r3, .r4, .r5])
    (fun s₁ s₂ _ _ h => ?_) (by taint_decide), ?_⟩
  · have hp := pre_of hs
    obtain ⟨t, s', he, h⟩ := loop_ok (out := mulOut s) hp fun i hi s h ia ib oa =>
      WP.mono (mulBody_ok ia ib oa) fun s' ⟨st, e⟩ => ⟨st, fun e' he' => by rw [e]; exact mul_lane hp hi h he'⟩
    refine ⟨t, s', he, ⟨h.pres, h.sp, h.lr⟩, ?_⟩
    sig_post [Proof.MlDsa.mulContract, Proof.MlDsa.mulSig, PPC64LE.abi, PPC64LE.argRegs]
    exact polyIs_of_inv h fun j _ => rfl
  · sig_pub [Proof.MlDsa.mulContract, Proof.MlDsa.mulSig, PPC64LE.abi, PPC64LE.argRegs] at h
    refine ⟨h.1, fun r hr => ?_⟩
    simp only [VG.PPC64LE.Taint.mem_ofRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact h.2.1
    · exact h.2.2.1
    · exact h.2.2.2
  · refine ⟨satState, ?_⟩
    sig_apply_check
    · decide +kernel
    · sig_reduce [Proof.MlDsa.mulContract, Proof.MlDsa.mulSig, PPC64LE.abi, PPC64LE.argRegs]
      sig_and_intros
      all_goals first
        | trivial
        | exact AddSub.reduced_zero _
        | decide +kernel

theorem mulAdd_verified : Verified PPC64LE.target mulAdd (Proof.MlDsa.mulAddContract PPC64LE.abi) := by
  refine ⟨fun s hs => ?_, VG.Taint.constantTime (A := vectorTaint) (Taint.ofRegs [.r3, .r4, .r5])
    (fun s₁ s₂ _ _ h => ?_) (by taint_decide), ?_⟩
  · obtain ⟨hp, hrH⟩ := pre_of_add hs
    obtain ⟨t, s', he, h⟩ := loop_ok (out := mulAddOut s) hp fun i hi s h ia ib oa =>
      WP.mono (mulAddBody_ok ia ib oa) fun s' ⟨st, e⟩ =>
        ⟨st, fun e' he' => by rw [e]; exact mulAdd_lane hp hi h he' hrH⟩
    refine ⟨t, s', he, ⟨h.pres, h.sp, h.lr⟩, ?_⟩
    sig_post [Proof.MlDsa.mulAddContract, Proof.MlDsa.mulSig, PPC64LE.abi, PPC64LE.argRegs]
    exact polyIs_of_inv h fun j _ => rfl
  · sig_pub [Proof.MlDsa.mulAddContract, Proof.MlDsa.mulSig, PPC64LE.abi, PPC64LE.argRegs] at h
    refine ⟨h.1, fun r hr => ?_⟩
    simp only [VG.PPC64LE.Taint.mem_ofRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact h.2.1
    · exact h.2.2.1
    · exact h.2.2.2
  · refine ⟨satState, ?_⟩
    sig_apply_check
    · decide +kernel
    · sig_reduce [Proof.MlDsa.mulAddContract, Proof.MlDsa.mulSig, PPC64LE.abi, PPC64LE.argRegs]
      sig_and_intros
      all_goals first
        | trivial
        | exact AddSub.reduced_zero _
        | decide +kernel

end VG.Proof.MlDsa.PPC64LE.Arith.Mul
