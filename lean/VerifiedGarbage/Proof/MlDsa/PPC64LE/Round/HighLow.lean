module

import VerifiedGarbage.Proof.MlDsa.PPC64LE.Arith.Common
import VerifiedGarbage.Proof.Framework.PPC64LE.Run
import VerifiedGarbage.Proof.Framework.PPC64LE.Exec
import VerifiedGarbage.Proof.Framework.PPC64LE.Step
import all Init.Data.Nat.Bitwise.Basic
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.MlKem.PPC64LE.Add
meta import VerifiedGarbage.Proof.MlDsa.PPC64LE.Arith.Common
meta import VerifiedGarbage.Proof.Framework.PPC64LE.Run
meta import VerifiedGarbage.Proof.Framework.PPC64LE.Exec
meta import VerifiedGarbage.Proof.Framework.PPC64LE.Step
meta import Init.Data.Nat.Bitwise.Basic
meta import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.Framework.Offset
public import VerifiedGarbage.Proof.MlDsa.PPC64LE.Round.Arith
public import VerifiedGarbage.Proof.MlDsa.Round.Mem
public import VerifiedGarbage.Proof.Framework.Block
public import VerifiedGarbage.Proof.Framework.Semantics
public import VerifiedGarbage.Proof.Framework.PPC64LE.Taint
import VerifiedGarbage.Proof.MlKem.PPC64LE.Common
import VerifiedGarbage.Proof.MlKem.PPC64LE.Add
import VerifiedGarbage.Proof.Framework.RelCT
import VerifiedGarbage.Proof.MlKem.PPC64LE.NttVBfly
meta import VerifiedGarbage.Proof.MlKem.PPC64LE.NttVBfly
public import VerifiedGarbage.Proof.Framework.PPC64LE.VWords
meta import VerifiedGarbage.Proof.Framework.PPC64LE.VWords
import VerifiedGarbage.Proof.Framework.PPC64LE.RegUpd
meta import VerifiedGarbage.Proof.Framework.PPC64LE.RegUpd
import VerifiedGarbage.Proof.Framework.Omega
meta import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.PPC64LE.Reduce
meta import VerifiedGarbage.Proof.Framework.PPC64LE.Reduce
import VerifiedGarbage.Proof.MlDsa.PPC64LE.VNtt.Table
meta import VerifiedGarbage.Proof.MlDsa.PPC64LE.VNtt.Table
import VerifiedGarbage.Proof.MlDsa.Round.Decompose
meta import VerifiedGarbage.Proof.MlDsa.Round.Decompose
import VerifiedGarbage.Proof.MlDsa.Contract
meta import VerifiedGarbage.Proof.MlDsa.Contract
public import VerifiedGarbage.Proof.Framework.PPC64LE.Vector
meta import VerifiedGarbage.Proof.Framework.PPC64LE.Vector
meta import VerifiedGarbage.Proof.MlDsa.PPC64LE.Round.Arith
meta import VerifiedGarbage.Proof.MlDsa.Round.Mem
meta import VerifiedGarbage.Proof.Framework.Block
meta import VerifiedGarbage.Proof.Framework.Semantics
meta import VerifiedGarbage.Proof.Framework.PPC64LE.Taint
meta import VerifiedGarbage.Proof.MlKem.PPC64LE.Common
meta import VerifiedGarbage.Proof.Framework.RelCT
public import VerifiedGarbage.Proof.Framework.Mem
public import VerifiedGarbage.Proof.MlKem.Mem
public import VerifiedGarbage.TCB.PPC64LE.Isa
meta import VerifiedGarbage.Proof.Framework.Mem
meta import VerifiedGarbage.Proof.MlKem.Mem
meta import VerifiedGarbage.TCB.PPC64LE.Isa

/-! ### `MlDsa.PPC64LE.Round.Bits`, which this module and modules that import it used -/

section

/-!
# ML-DSA on PPC64LE: `vg_mldsa_high_bits` and `vg_mldsa_low_bits`

Both are a comparison of `γ₂` with `(q - 1)/32` (`gSel`), which branches to
the loop for that `γ₂` (`sel_ok`); each loop is proven for any `γ₂` in
`gamma2s` (`loop_ok`), with one symbolic execution of its body for any
offset (`hbBody_ok`, `lbBody_ok`), four coefficients a row, and an invariant
saying which rows of `out` are done (`Inv`). Each word of a row is computed
on its own (`hbW`, `lbW`), whose values are `hbW_toNat` and `lbW_toNat`.
-/

@[expose] public section

namespace VG.Proof.MlDsa.PPC64LE.Round.Bits

open VG VG.PPC64LE VG.Impl.MlDsa.PPC64LE.Round
open VG.Impl.MlKem.PPC64LE (fixup)
open VG.Impl.MlDsa.PPC64LE.Arith (loadImm loadQ)
open VG.Spec.MlDsa
open VG.Proof.MlDsa.Round (coeffAddr pR coeff_contains coeffAt_writeW polyAt_val polyIs_of_toNat natPolyIs_of_toNat
  map_get coeffAt_frame highBits_eq lowBits_val mem_gamma2s hbF hbM hbF_le hbF_eq hbM_mul reduced_zero q_eq)
open VG.Proof.MlDsa.PPC64LE.Round
open VG.Proof.MlKem.PPC64LE (wp_loop_nz count_sub count_nz ptr_succ)
open VG.Proof.MlKem.PPC64LE.Add (minW minW_eq)
open VG.Proof.MlKem.PPC64LE.VBfly (exec_vadd exec_vsub exec_vminu exec_vmuluwm)

theorem dMod_le (g : Nat) : dMod g ≤ 32768 := by unfold dMod; split <;> decide

section
variable (s₀ : State)

abbrev R : Addr := s₀.gpr .r3
abbrev O : Addr := s₀.gpr .r5
abbrev G : BitVec 32 := (s₀.gpr .r4).setWidth 32

end

structure Pre (s₀ : State) : Prop where
  rd : s₀.rd = [pR (R s₀)]
  wr : s₀.wr = [pR (O s₀)]
  disj : (pR (R s₀)).Disjoint (pR (O s₀))
  fitR : (R s₀).toNat + 1024 ≤ 2 ^ 64
  fitO : (O s₀).toNat + 1024 ≤ 2 ^ 64
  g : (G s₀).toNat ∈ gamma2s
  red : Reduced s₀.mem (R s₀)

/-! ## The selection of `γ₂` -/

theorem g_cases' (x : BitVec 64) :
    ((x - BitVec.ofNat 64 261888).setWidth 32 == 0) = decide ((x.setWidth 32).toNat = g32) := by
  have hiff : (x - BitVec.ofNat 64 261888).setWidth 32 = 0 ↔ (x.setWidth 32).toNat = g32 := by
    rw [BitVec.toNat_eq, BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat,
      show (0 : BitVec 32).toNat = 0 from rfl, BitVec.toNat_setWidth, g32]
    omega_using []
  by_cases hc : (x.setWidth 32).toNat = g32
  · rw [decide_eq_true hc, beq_iff_eq.mpr (hiff.mpr hc)]
  · rw [decide_eq_false hc]
    exact beq_false_of_ne fun e => hc (hiff.mp e)

/-- The registers after `gSel rg`. -/
def selGpr (rg : Reg) (f : Reg → BitVec 64) (r : Reg) : BitVec 64 :=
  if r = .r0 then f rg - BitVec.ofNat 64 261888 else if r = .r7 then BitVec.ofNat 64 261888 else f r

/-- `gSel rg`. -/
theorem gsel_wp {rg : Reg} (hrg : rg ≠ .r0 ∧ rg ≠ .r7) (s₀ : State) :
    WP isa (.block (gSel rg)) s₀ fun s => s.gpr = selGpr rg s₀.gpr ∧ s.mem = s₀.mem ∧ s.rd = s₀.rd ∧
      s.wr = s₀.wr ∧ s.sp = s₀.sp ∧ s.lr = s₀.lr := by
  refine WP.cons exec_lis (WP.cons exec_ori (WP.cons exec_sub (wp_nil ⟨?_, rfl, rfl, rfl, rfl, rfl⟩)))
  have e7 : ((BitVec.ofNat 16 (261888 / 65536) ++ (0 : BitVec 16)).signExtend 64 |||
      (BitVec.ofNat 16 (261888 % 65536)).setWidth 64) = BitVec.ofNat 64 261888 :=
    VG.Proof.MlDsa.PPC64LE.Arith.loadImm_val (by decide)
  funext r
  simp only [State.write, selGpr, hrg.2, ite_false, ite_true, e7]
  by_cases h0 : r = .r0
  · subst h0; simp
  · by_cases h7 : r = .r7
    · subst h7; simp
    · simp [h0, h7]

/-- `gSel rg`, then the loop for `γ₂`. -/
theorem sel_ok' {rg : Reg} (hrg : rg ≠ .r0 ∧ rg ≠ .r7) {s₀ : State}
    (hg : ((s₀.gpr rg).setWidth 32).toNat ∈ gamma2s) {th el : Prog isa} {Q : State → Prop}
    (h : ∀ g ∈ gamma2s, ((s₀.gpr rg).setWidth 32).toNat = g → ∀ s, s.gpr = selGpr rg s₀.gpr →
      s.mem = s₀.mem → s.rd = s₀.rd → s.wr = s₀.wr → s.sp = s₀.sp → s.lr = s₀.lr →
      WP isa (if g = g32 then th else el) s Q) :
    WP isa (.seq (.block (gSel rg)) (.ite (.zero .w .r0) th el)) s₀ Q := by
  refine WP.seq (WP.mono (gsel_wp hrg s₀) fun s ⟨hgpr, hm, hrd, hwr, hsp, hlr⟩ => ?_)
  refine WP.ite (decide (((s₀.gpr rg).setWidth 32).toNat = g32)) ?_ (fun hb => ?_) (fun hb => ?_)
  · show VG.PPC64LE.eval (.zero .w .r0) _ = _
    simp only [VG.PPC64LE.eval, State.read, Size.bits, hgpr, selGpr, ite_true]
    rw [g_cases']
  · have e : ((s₀.gpr rg).setWidth 32).toNat = g32 := of_decide_eq_true hb
    have := h g32 (by rw [← e]; exact hg) e s hgpr hm hrd hwr hsp hlr
    rwa [ite_eq_left rfl] at this
  · have e : ((s₀.gpr rg).setWidth 32).toNat ≠ g32 := of_decide_eq_false hb
    have e88 : ((s₀.gpr rg).setWidth 32).toNat = g88 := by
      rcases mem_gamma2s hg with e' | e'
      · exact e'
      · exact absurd e' e
    have := h g88 (by rw [← e88]; exact hg) e88 s hgpr hm hrd hwr hsp hlr
    rwa [ite_eq_right (show g88 ≠ g32 by decide)] at this

/-- `gSel .r4`, then the loop for `γ₂`. -/
theorem sel_ok {s₀ : State} (hp : Pre s₀) {th el : Prog isa} {Q : State → Prop}
    (h : ∀ g ∈ gamma2s, (G s₀).toNat = g → ∀ s, s.gpr = selGpr .r4 s₀.gpr →
      s.mem = s₀.mem → s.rd = s₀.rd → s.wr = s₀.wr → s.sp = s₀.sp → s.lr = s₀.lr →
      WP isa (if g = g32 then th else el) s Q) :
    WP isa (.seq (.block (gSel .r4)) (.ite (.zero .w .r0) th el)) s₀ Q :=
  sel_ok' (by decide) hp.g h

/-! ## Constant time -/

/-- `gSel rg` and the branch to one of two loops are constant time when the
loops are (by `vectorTaint`), with the registers `rs` public, and the contract makes `rs`, the
stack pointer and the low word of `rg` (`γ₂`) public. -/
theorem sel_ct {rg : Reg} (hrg : rg ≠ .r0 ∧ rg ≠ .r7) (rs : List Reg) (hrs : Reg.r0 ∉ rs ∧ Reg.r7 ∉ rs)
    {pre : State → Prop} {pub : State → State → Prop}
    (hpub : ∀ s₁ s₂, pub s₁ s₂ → (∀ r ∈ rs, s₁.gpr r = s₂.gpr r) ∧ s₁.sp = s₂.sp ∧
      (s₁.gpr rg).setWidth 32 = (s₂.gpr rg).setWidth 32)
    {th el : Prog isa} {h₁ h₂ : VG.Taint.Hint vectorTaint.T}
    (ht : (vectorTaint.check (Taint.ofRegs rs) th h₁).isSome = true)
    (he : (vectorTaint.check (Taint.ofRegs rs) el h₂).isSome = true)
    {h₀ : VG.Taint.Hint VG.PPC64LE.taint.T}
    (hs : (VG.PPC64LE.taint.check (Taint.ofRegs []) (.block (gSel rg)) h₀).isSome = true) :
    ConstantTime isa pre pub (.seq (.block (gSel rg)) (.ite (.zero .w .r0) th el)) := by
  let F : State → State → Prop := fun σ s => s.gpr = selGpr rg σ.gpr ∧ s.sp = σ.sp
  let P : State → State → Prop := fun s₁ s₂ => pre s₁ ∧ pre s₂ ∧ pub s₁ s₂
  have h1 : RelCT isa P (.block (gSel rg)) fun s₁' s₂' => True ∧ ∃ σ₁ σ₂, P σ₁ σ₂ ∧ F σ₁ s₁' ∧ F σ₂ s₂' :=
    RelCT.wpDep (RelCT.taint (A := VG.PPC64LE.taint) (Taint.ofRegs []) (fun s₁ s₂ hp =>
        ⟨(hpub _ _ hp.2.2).2.1, fun r hr => absurd (Taint.mem_ofRegs.mp hr) (by simp)⟩) hs)
      (fun s₁ s₂ _ => ⟨WP.mono (gsel_wp hrg s₁) fun s h => ⟨h.1, h.2.2.2.2.1⟩,
        WP.mono (gsel_wp hrg s₂) fun s h => ⟨h.1, h.2.2.2.2.1⟩⟩)
  have agree : ∀ s₁ s₂, (True ∧ ∃ σ₁ σ₂, P σ₁ σ₂ ∧ F σ₁ s₁ ∧ F σ₂ s₂) →
      VG.PPC64LE.taint.Agree (Taint.ofRegs rs) s₁ s₂ := by
    rintro s₁ s₂ ⟨-, σ₁, σ₂, hp, ⟨g₁, p₁⟩, ⟨g₂, p₂⟩⟩
    obtain ⟨hr, hsp, -⟩ := hpub _ _ hp.2.2
    refine ⟨by rw [p₁, p₂, hsp], fun r hr' => ?_⟩
    have hr' := Taint.mem_ofRegs.mp hr'
    have : r ≠ .r0 ∧ r ≠ .r7 := ⟨fun e => hrs.1 (e ▸ hr'), fun e => hrs.2 (e ▸ hr')⟩
    rw [g₁, g₂]
    simp only [selGpr, this.1, this.2, ite_false]
    exact hr r hr'
  refine RelCT.constantTime (RelCT.seq h1 (RelCT.ite (fun s₁ s₂ h => ?_)
    ((RelCT.taint (A := vectorTaint) (Taint.ofRegs rs) (fun s₁ s₂ h => agree _ _ h.1) ht))
    ((RelCT.taint (A := vectorTaint) (Taint.ofRegs rs) (fun s₁ s₂ h => agree _ _ h.1) he))))
  obtain ⟨-, σ₁, σ₂, hp, ⟨g₁, -⟩, ⟨g₂, -⟩⟩ := h
  obtain ⟨-, -, hg⟩ := hpub _ _ hp.2.2
  show VG.PPC64LE.eval (.zero .w .r0) s₁ = VG.PPC64LE.eval (.zero .w .r0) s₂
  simp only [VG.PPC64LE.eval, State.read, Size.bits, g₁, g₂, selGpr, ite_true]
  rw [g_cases', g_cases', hg]

/-! ## The loops' constants -/

theorem dMul_lt (g : Nat) : dMul g < 2 ^ 31 ∧ dAdd g < 2 ^ 31 ∧ dMod g < 2 ^ 15 := by
  unfold dMul dAdd dMod; split <;> decide

/-- The registers after `hbConsts g`. -/
def kgpr (g : Nat) (f : Reg → BitVec 64) (r : Reg) : BitVec 64 :=
  if r = .r12 then BitVec.ofNat 64 (dMod g) else if r = .r11 then BitVec.ofNat 64 (dAdd g)
  else if r = .r10 then BitVec.ofNat 64 (dMul g) else f r

/-- What `hbConsts g` leaves, before the rest of a loop's head. -/
theorem consts_ok {g : Nat} {rest : List Instr} {s : State} {Q : State → Prop}
    (hx : WP isa (.block rest) ({ s with gpr := kgpr g s.gpr }) Q) :
    WP isa (.block (hbConsts g ++ rest)) s Q := by
  obtain ⟨b1, b2, b3⟩ := dMul_lt g
  refine WP.cons exec_lis (WP.cons exec_ori (WP.cons exec_lis (WP.cons exec_ori
    (WP.cons (exec_li b3) ?_))))
  refine (congrArg (fun t => WP isa (.block rest) t Q) ?_).mp hx
  cases s
  simp only [State.write, State.mk.injEq, and_true]
  funext r
  unfold kgpr
  by_cases h12 : r = .r12
  · subst h12; simp
  · by_cases h11 : r = .r11
    · subst h11; simpa using (VG.Proof.MlDsa.PPC64LE.Arith.loadImm_val b2).symm
    · by_cases h10 : r = .r10
      · subst h10; simpa using (VG.Proof.MlDsa.PPC64LE.Arith.loadImm_val b1).symm
      · simp [h12, h11, h10]

/-! ## The vector loops -/

theorem rot_mask (x : BitVec 32) {k : Nat} (hk0 : 0 < k) (hk : k < 32) :
    x.rotateLeft (32 - k) &&& BitVec.ofNat 32 (2 ^ (32 - k) - 1) = x >>> k := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_rotateLeft, BitVec.getLsbD_ofNat, BitVec.getLsbD_ushiftRight,
    Nat.testBit_two_pow_sub_one, hi, decide_true, Bool.true_and]
  rw [Nat.mod_eq_of_lt (by omega : 32 - k < 32)]
  by_cases h : i < 32 - k
  · simp only [h, ite_true, decide_true, Bool.and_true]
    exact congrArg x.getLsbD (by omega)
  · simp only [h, ite_false, decide_false, Bool.and_false]
    exact (BitVec.getLsbD_of_ge x _ (by omega)).symm

theorem dShift_mem (g : Nat) : dShift g = 22 ∨ dShift g = 24 := by unfold dShift; split <;> simp

def hbW (g : Nat) (a : BitVec 32) : BitVec 32 :=
  let x := ((a + BitVec.ofNat 32 127).rotateLeft (32 - 7) &&& BitVec.ofNat 32 (2 ^ (32 - 7) - 1)) *
    BitVec.ofNat 32 (dMul g) + BitVec.ofNat 32 (dAdd g)
  let y := x.rotateLeft (32 - dShift g) &&& BitVec.ofNat 32 (2 ^ (32 - dShift g) - 1)
  minu32 y (y - BitVec.ofNat 32 (dMod g))

theorem hbW_toNat {g : Nat} (hg : g ∈ gamma2s) {a : BitVec 32} (ha : a.toNat < q) :
    (hbW g a).toNat = hbF g a.toNat % hbM g := by
  unfold hbW; dsimp only
  have hf := hbF_le hg ha
  rw [hbF_eq hg ha] at hf ⊢
  rw [q_eq] at ha
  obtain ⟨e1, e2, e3, b1, b2⟩ := dMul_eq hg
  obtain ⟨m0, m64⟩ := dMod_pos hg
  have hS := dShift_mem g
  have h1 : (a + BitVec.ofNat 32 127).toNat = a.toNat + 127 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have h2 : ((a + BitVec.ofNat 32 127).rotateLeft (32 - 7) &&& BitVec.ofNat 32 (2 ^ (32 - 7) - 1)).toNat = (a.toNat + 127) / 128 := by
    rw [rot_mask _ (by decide) (by decide), BitVec.toNat_ushiftRight, h1, Nat.shiftRight_eq_div_pow]
  have hlt : (a.toNat + 127) / 128 ≤ 65473 := by omega
  have h3 : (((a + BitVec.ofNat 32 127).rotateLeft (32 - 7) &&& BitVec.ofNat 32 (2 ^ (32 - 7) - 1)) * BitVec.ofNat 32 (dMul g) +
      BitVec.ofNat 32 (dAdd g)).toNat = (a.toNat + 127) / 128 * dMul g + dAdd g := by
    have := Nat.mul_le_mul hlt b1
    rw [BitVec.toNat_add, BitVec.toNat_mul, h2, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : dMul g < 2 ^ 32), Nat.mod_eq_of_lt (by omega : dAdd g < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  generalize hX : ((a + BitVec.ofNat 32 127).rotateLeft (32 - 7) &&& BitVec.ofNat 32 (2 ^ (32 - 7) - 1)) * BitVec.ofNat 32 (dMul g) +
      BitVec.ofNat 32 (dAdd g) = X at h3
  have h4 : (X.rotateLeft (32 - dShift g) &&& BitVec.ofNat 32 (2 ^ (32 - dShift g) - 1)).toNat =
      ((a.toNat + 127) / 128 * dMul g + dAdd g) / 2 ^ dShift g := by
    rw [rot_mask _ (by omega) (by omega), BitVec.toNat_ushiftRight, h3, Nat.shiftRight_eq_div_pow]
  generalize hY : X.rotateLeft (32 - dShift g) &&& BitVec.ofNat 32 (2 ^ (32 - dShift g) - 1) = Y at h4
  have hm : (BitVec.ofNat 32 (dMod g)).toNat = dMod g := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hM := dMod_eq hg
  show (minW (BitVec.ofNat 32 (dMod g)) Y).toNat = _
  rw [minW_eq (by rw [hm, h4, e1, e2, e3, hM]; omega), BitVec.toNat_ofNat, hm, h4, e1, e2, e3, hM]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (hM ▸ m0)) (by omega))

def lbW (g : Nat) (a : BitVec 32) : BitVec 32 :=
  let t := a - hbW g a * BitVec.ofNat 32 (2 * g)
  minu32 t (t + BitVec.ofNat 32 8380417)

theorem lbW_toNat {g : Nat} (hg : g ∈ gamma2s) {a : BitVec 32} (ha : a.toNat < q) :
    (lbW g a).toNat = if a.toNat < hbF g a.toNat % hbM g * (2 * g) then a.toNat + q - hbF g a.toNat % hbM g * (2 * g)
      else a.toNat - hbF g a.toNat % hbM g * (2 * g) := by
  unfold lbW; dsimp only
  have hm := hbM_mul hg
  have hlt : hbF g a.toNat % hbM g < hbM g := Nat.mod_lt _ (by rcases mem_gamma2s hg with rfl | rfl <;> decide)
  have hbq : hbF g a.toNat % hbM g * (2 * g) ≤ q := by
    have := Nat.mul_le_mul_right (2 * g) (Nat.le_of_lt hlt); rw [hm] at this; omega
  have g2 : 2 * g < 2 ^ 32 := by rcases mem_gamma2s hg with rfl | rfl <;> decide
  have hR : (hbW g a * BitVec.ofNat 32 (2 * g)).toNat = hbF g a.toNat % hbM g * (2 * g) := by
    rw [BitVec.toNat_mul, hbW_toNat hg ha, BitVec.toNat_ofNat, Nat.mod_eq_of_lt g2]
    exact Nat.mod_eq_of_lt (by rw [q_eq] at hbq; omega)
  generalize hbF g a.toNat % hbM g * (2 * g) = R at hR hbq ⊢
  generalize hbW g a * BitVec.ofNat 32 (2 * g) = B at hR
  rw [q_eq] at ha hbq ⊢
  have hq : (BitVec.ofNat 32 8380417).toNat = 8380417 := rfl
  by_cases h : a.toNat < R
  · have e1 : (a - B).toNat = 2 ^ 32 - (R - a.toNat) := by rw [BitVec.toNat_sub, hR]; omega
    have e2 : (a - B + BitVec.ofNat 32 8380417).toNat = 8380417 - (R - a.toNat) := by rw [BitVec.toNat_add, e1, hq]; omega
    rw [minu32, ite_eq_right (by rw [e1, e2]; omega), e2, ite_eq_left h]
    omega
  · have e1 : (a - B).toNat = a.toNat - R := by rw [BitVec.toNat_sub, hR]; omega
    have e2 : (a - B + BitVec.ofNat 32 8380417).toNat = a.toNat - R + 8380417 := by rw [BitVec.toNat_add, e1, hq]; omega
    rw [minu32, ite_eq_left (by rw [e1, e2]; omega), e1, ite_eq_right h]

theorem exec_vrlw (d n m : VReg) (s : State) :
    exec (.vop (.rlw d n m)) s = some (s.writeV d (ofVWords fun i =>
      (vword (s.vpr n) i).rotateLeft ((vword (s.vpr m) i).toNat % 32))) := rfl

theorem exec_vand (d n m : VReg) (s : State) :
    exec (.vop (.logic .and d n m)) s = some (s.writeV d (s.vpr n &&& s.vpr m)) := rfl

theorem vword_and (x y : BitVec 128) (e : Nat) : vword (x &&& y) e = vword x e &&& vword y e := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [vword, BitVec.getLsbD_extractLsb', BitVec.getLsbD_and, hj, decide_true, Bool.true_and]

structure VK (g : Nat) (f : VReg → BitVec 128) : Prop where
  k1 : ∀ e < 4, vword (f .v1) e = BitVec.ofNat 32 127
  k2 : ∀ e < 4, (vword (f .v2) e).toNat % 32 = 32 - 7
  k3 : ∀ e < 4, vword (f .v3) e = BitVec.ofNat 32 (2 ^ (32 - 7) - 1)
  k4 : ∀ e < 4, vword (f .v4) e = BitVec.ofNat 32 (dMul g)
  k5 : ∀ e < 4, vword (f .v5) e = BitVec.ofNat 32 (dAdd g)
  k6 : ∀ e < 4, (vword (f .v6) e).toNat % 32 = 32 - dShift g
  k7 : ∀ e < 4, vword (f .v7) e = BitVec.ofNat 32 (2 ^ (32 - dShift g) - 1)
  k8 : ∀ e < 4, vword (f .v8) e = BitVec.ofNat 32 (dMod g)

/-- `VK` only reads `v1`–`v8`. -/
theorem VK.congr {g : Nat} {f f' : VReg → BitVec 128}
    (h : ∀ d, d ≠ .v9 → d ≠ .v10 → d ≠ .v11 → d ≠ .v12 → d ≠ .v13 → f' d = f d) (hk : VK g f) : VK g f' := by
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8⟩ := hk
  rw [← h .v1 (by decide) (by decide) (by decide) (by decide) (by decide)] at k1
  rw [← h .v2 (by decide) (by decide) (by decide) (by decide) (by decide)] at k2
  rw [← h .v3 (by decide) (by decide) (by decide) (by decide) (by decide)] at k3
  rw [← h .v4 (by decide) (by decide) (by decide) (by decide) (by decide)] at k4
  rw [← h .v5 (by decide) (by decide) (by decide) (by decide) (by decide)] at k5
  rw [← h .v6 (by decide) (by decide) (by decide) (by decide) (by decide)] at k6
  rw [← h .v7 (by decide) (by decide) (by decide) (by decide) (by decide)] at k7
  rw [← h .v8 (by decide) (by decide) (by decide) (by decide) (by decide)] at k8
  exact ⟨k1, k2, k3, k4, k5, k6, k7, k8⟩

/-- What an iteration does: the row of `r3` at `r6` mapped by `w` to the row of `r5` at `r6`. -/
structure Step (w : BitVec 32 → BitVec 32) (s s' : State) : Prop where
  mem : s'.mem = s.mem.write (s.gpr .r5 + s.gpr .r6) 16 (swapDwords (s'.vpr .v9))
  lane : ∀ e < 4, vword (s'.vpr .v9) e = w (vword (swapDwords (s.mem.read (s.gpr .r3 + s.gpr .r6) 16)) e)
  r6 : s'.gpr .r6 = s.gpr .r6 + 16
  r7 : s'.gpr .r7 = s.gpr .r7 - 1
  g : ∀ r, r ≠ .r6 → r ≠ .r7 → s'.gpr r = s.gpr r
  v : ∀ d, d ≠ .v9 → d ≠ .v10 → d ≠ .v11 → s'.vpr d = s.vpr d
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr
  sp : s'.sp = s.sp
  lr : s'.lr = s.lr

theorem hbBody_ok {g : Nat} {s : State} (hk : VK g s.vpr)
    (ia : InRegions (s.rd ++ s.wr) (s.gpr .r3 + s.gpr .r6) 16) (oa : InRegions s.wr (s.gpr .r5 + s.gpr .r6) 16) :
    WP isa (.block hbBody) s (Step (hbW g) s) := by
  apply WP.of_runBlock
  simp only [hbBody, vhb, vtail, List.cons_append, List.nil_append]
  rw [runBlock_cons, exec_lxvd2x .v9 .r3 .r6 s (by decide) ia, runStep_some,
    runBlock_cons, exec_vadd, runStep_some, runBlock_cons, exec_vrlw, runStep_some, runBlock_cons, exec_vand,
    runStep_some, runBlock_cons, exec_vmuluwm, runStep_some, runBlock_cons, exec_vadd, runStep_some,
    runBlock_cons, exec_vrlw, runStep_some, runBlock_cons, exec_vand, runStep_some, runBlock_cons, exec_vsub,
    runStep_some, runBlock_cons, exec_vminu, runStep_some, runBlock_cons,
    exec_stxvd2x .v9 .r5 .r6 _ (by decide) (by simpa only [wr_writeV, gpr_writeV] using oa),
    runStep_some, runBlock_cons, exec_addi (by decide) (by decide), runStep_some, runBlock_cons,
    exec_subi (by decide) (by decide), runStep_some, runBlock_nil]
  refine ⟨_, rfl, ⟨?_, fun e he => ?_, ?_, ?_, fun r h6 h7 => ?_, fun d h9 h10 h11 => ?_, ?_, ?_, ?_, ?_⟩⟩
  · simp only [State.write, mem_writeV, gpr_writeV, vpr_writeV]
  · simp only [State.write, vpr_writeV, reduceCtorEq, ite_true, ite_false, vword_ofVWords _ he, vword_and, hk.k1 e he,
      hk.k2 e he, hk.k3 e he, hk.k4 e he, hk.k5 e he, hk.k6 e he, hk.k7 e he, hk.k8 e he]
    rfl
  · simp only [RegUpd.gpr_write, gpr_writeV, ite_true, ite_false, reduceCtorEq]; rfl
  · simp only [RegUpd.gpr_write, gpr_writeV, ite_true]; rfl
  · simp only [RegUpd.gpr_write, gpr_writeV, h6, h7, ite_false]
  · simp only [State.write, vpr_writeV, h9, h10, ite_false]
  · simp only [State.write, rd_writeV]
  · simp only [State.write, wr_writeV]
  · simp only [State.write, sp_writeV]
  · simp only [State.write, lr_writeV]

theorem lbBody_ok {g : Nat} {s : State} (hk : VK g s.vpr)
    (k12 : ∀ e < 4, vword (s.vpr .v12) e = BitVec.ofNat 32 (2 * g))
    (k13 : ∀ e < 4, vword (s.vpr .v13) e = BitVec.ofNat 32 8380417)
    (ia : InRegions (s.rd ++ s.wr) (s.gpr .r3 + s.gpr .r6) 16) (oa : InRegions s.wr (s.gpr .r5 + s.gpr .r6) 16) :
    WP isa (.block lbBody) s (Step (lbW g) s) := by
  apply WP.of_runBlock
  simp only [lbBody, vhb, vtail, List.cons_append, List.nil_append]
  rw [runBlock_cons, exec_lxvd2x .v9 .r3 .r6 s (by decide) ia, runStep_some, runBlock_cons,
    exec_lxvd2x .v11 .r3 .r6 _ (by decide) (by simpa only [rd_writeV, wr_writeV, gpr_writeV] using ia), runStep_some,
    runBlock_cons, exec_vadd, runStep_some, runBlock_cons, exec_vrlw, runStep_some, runBlock_cons, exec_vand,
    runStep_some, runBlock_cons, exec_vmuluwm, runStep_some, runBlock_cons, exec_vadd, runStep_some,
    runBlock_cons, exec_vrlw, runStep_some, runBlock_cons, exec_vand, runStep_some, runBlock_cons, exec_vsub,
    runStep_some, runBlock_cons, exec_vminu, runStep_some, runBlock_cons, exec_vmuluwm, runStep_some,
    runBlock_cons, exec_vsub, runStep_some, runBlock_cons, exec_vadd, runStep_some, runBlock_cons, exec_vminu,
    runStep_some, runBlock_cons,
    exec_stxvd2x .v9 .r5 .r6 _ (by decide) (by simpa only [wr_writeV, gpr_writeV] using oa),
    runStep_some, runBlock_cons, exec_addi (by decide) (by decide), runStep_some, runBlock_cons,
    exec_subi (by decide) (by decide), runStep_some, runBlock_nil]
  refine ⟨_, rfl, ⟨?_, fun e he => ?_, ?_, ?_, fun r h6 h7 => ?_, fun d h9 h10 h11 => ?_, ?_, ?_, ?_, ?_⟩⟩
  · simp only [State.write, mem_writeV, gpr_writeV, vpr_writeV]
  · simp only [State.write, vpr_writeV, reduceCtorEq, ite_true, ite_false, vword_ofVWords _ he, vword_and, hk.k1 e he,
      hk.k2 e he, hk.k3 e he, hk.k4 e he, hk.k5 e he, hk.k6 e he, hk.k7 e he, hk.k8 e he, k12 e he, k13 e he]
    rfl
  · simp only [RegUpd.gpr_write, gpr_writeV, ite_true, ite_false, reduceCtorEq]; rfl
  · simp only [RegUpd.gpr_write, gpr_writeV, ite_true]; rfl
  · simp only [RegUpd.gpr_write, gpr_writeV, h6, h7, ite_false]
  · simp only [State.write, vpr_writeV, h9, h10, h11, ite_false]
  · simp only [State.write, rd_writeV]
  · simp only [State.write, wr_writeV]
  · simp only [State.write, sp_writeV]
  · simp only [State.write, lr_writeV]

/-- After `i` rows, writing `w` of each coefficient of `r` to `out`, with `C` of the vector registers. -/
structure Inv (w : BitVec 32 → BitVec 32) (C : (VReg → BitVec 128) → Prop) (s₀ : State) (i : Nat) (s : State) :
    Prop where
  r3 : s.gpr .r3 = R s₀
  r5 : s.gpr .r5 = O s₀
  r6 : s.gpr .r6 = BitVec.ofNat 64 (16 * i)
  r7 : s.gpr .r7 = BitVec.ofNat 64 (64 - i)
  c : C s.vpr
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr
  sp : s.sp = s₀.sp
  lr : s.lr = s₀.lr
  pres : ∀ r ∈ preserved, s.gpr r = s₀.gpr r
  frame : Frame [pR (O s₀)] s₀.mem s.mem
  coeff : ∀ j < 4 * i, coeffAt s.mem (O s₀) j = w (coeffAt s₀.mem (R s₀) j)

theorem row_addr (p : Addr) (i : Nat) : p + BitVec.ofNat 64 (16 * i) = coeffAddr p (4 * i) := by
  rw [coeffAddr, ← Nat.mul_assoc]

theorem inv_step {w : BitVec 32 → BitVec 32} {C : (VReg → BitVec 128) → Prop} {s₀ : State} (hp : Pre s₀) {i : Nat}
    (hi : i < 64) {s : State} (h : Inv w C s₀ i s) {body : List Instr}
    (hC : ∀ f f' : VReg → BitVec 128, (∀ d, d ≠ .v9 → d ≠ .v10 → d ≠ .v11 → f' d = f d) → C f → C f')
    (hb : InRegions (s.rd ++ s.wr) (s.gpr .r3 + s.gpr .r6) 16 → InRegions s.wr (s.gpr .r5 + s.gpr .r6) 16 →
      WP isa (.block body) s (Step w s)) :
    WP isa (.block body) s fun s' => Inv w C s₀ (i + 1) s' ∧ (s'.gpr .r7 != 0) = decide (i + 1 ≠ 64) := by
  have fR := hp.fitR
  have fO := hp.fitO
  have cR : (pR (R s₀)).Contains (coeffAddr (R s₀) (4 * i)) 16 := Offset.contains_base _ (by omega) (by omega)
  have cO : (pR (O s₀)).Contains (coeffAddr (O s₀) (4 * i)) 16 := Offset.contains_base _ (by omega) (by omega)
  have eR : s.gpr .r3 + s.gpr .r6 = coeffAddr (R s₀) (4 * i) := by rw [h.r3, h.r6, row_addr]
  have eO : s.gpr .r5 + s.gpr .r6 = coeffAddr (O s₀) (4 * i) := by rw [h.r5, h.r6, row_addr]
  refine WP.mono (hb ?_ ?_) fun s' st => ⟨⟨?_, ?_, ?_, ?_, hC _ _ st.v h.c, st.rd.trans h.rd,
    st.wr.trans h.wr, st.sp.trans h.sp, st.lr.trans h.lr, fun r hr => ?_, ?_, fun j hj => ?_⟩, ?_⟩
  · rw [h.rd, h.wr, hp.rd, hp.wr, eR]; exact ⟨_, by simp, cR⟩
  · rw [h.wr, hp.wr, eO]; exact ⟨_, by simp, cO⟩
  · rw [st.g .r3 (by decide) (by decide), h.r3]
  · rw [st.g .r5 (by decide) (by decide), h.r5]
  · rw [st.r6, h.r6, show (16 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ← BitVec.ofNat_add, Nat.mul_succ]
  · rw [st.r7, h.r7, show (1 : BitVec 64) = BitVec.ofNat 64 1 from rfl, count_sub hi]
  · have : r ≠ .r6 ∧ r ≠ .r7 := by revert r hr; decide
    rw [st.g r this.1 this.2, h.pres r hr]
  · rw [st.mem, eO]
    exact h.frame.write (List.mem_singleton_self _) _ cO
  · have e1 : coeffAt s'.mem (O s₀) j = VG.Proof.MlKem.coeffAt s'.mem (O s₀) j := rfl
    rw [e1, st.mem, eO, VG.Proof.MlKem.PPC64LE.VBfly.coeffAt_row _ _ _ _ (by omega) (by omega)]
    by_cases hr : 4 * i ≤ j ∧ j < 4 * i + 4
    · have l := xor1_lt (e := j - 4 * i) (by omega)
      rw [ite_eq_left hr, st.lane _ l, eR,
        h.frame.read (r := pR (R s₀)) cR (fun r hr => by rw [List.mem_singleton] at hr; subst hr; exact hp.disj)
          (by decide),
        vword_load _ _ l, xor1_xor1, VG.Proof.MlKem.PPC64LE.VBfly.coeffAddr_add, Nat.add_sub_cancel' hr.1]
      rfl
    · rw [ite_eq_right hr]
      exact (rfl : VG.Proof.MlKem.coeffAt s.mem (O s₀) j = coeffAt s.mem (O s₀) j).trans (h.coeff j (by omega))
  · rw [st.r7, h.r7, show (1 : BitVec 64) = BitVec.ofNat 64 1 from rfl, count_sub hi]
    exact count_nz hi (by decide)

/-- The loop, from the state after its head. -/
theorem loop_ok {w : BitVec 32 → BitVec 32} {C : (VReg → BitVec 128) → Prop} {s₀ : State} (hp : Pre s₀)
    {body : List Instr}
    (hC : ∀ f f' : VReg → BitVec 128, (∀ d, d ≠ .v9 → d ≠ .v10 → d ≠ .v11 → f' d = f d) → C f → C f')
    (hb : ∀ s, C s.vpr → InRegions (s.rd ++ s.wr) (s.gpr .r3 + s.gpr .r6) 16 →
      InRegions s.wr (s.gpr .r5 + s.gpr .r6) 16 → WP isa (.block body) s (Step w s))
    {s : State} (h0 : Inv w C s₀ 0 s) :
    WP isa (.loop (.block body) (.nonzero .d .r7)) s (Inv w C s₀ 64) :=
  wp_loop_nz (Inv w C s₀) (N := 64) (by decide) (fun i hi s h => inv_step hp hi h hC (hb s h.c)) (fun _ h => h) h0

/-! ## The loops' heads -/

theorem e32 (x : BitVec 64) : x.extractLsb' 0 32 = x.setWidth 32 := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj; simp [hj]

/-- What a register written by a splat leaves of the state. -/
structure Kp (d : VReg) (s t : State) : Prop where
  v : ∀ d', d' ≠ d → t.vpr d' = s.vpr d'
  g : ∀ r, r ≠ .r12 → t.gpr r = s.gpr r
  mem : t.mem = s.mem
  rd : t.rd = s.rd
  wr : t.wr = s.wr
  sp : t.sp = s.sp
  lr : t.lr = s.lr

theorem splat_cons {d : VReg} {v : Nat} (hv : v < 2 ^ 32) {rest : List Instr} {s : State} {Q : State → Prop}
    (h : ∀ t, (∀ e < 4, vword (t.vpr d) e = BitVec.ofNat 32 v) → Kp d s t → WP isa (.block rest) t Q) :
    WP isa (.block (VG.Impl.MlDsa.PPC64LE.Arith.splatC d v ++ rest)) s Q := by
  simp only [VG.Impl.MlDsa.PPC64LE.Arith.splatC, VG.Impl.MlDsa.PPC64LE.VNtt.loadImm, List.cons_append,
    List.nil_append]
  refine WP.cons exec_lis (WP.cons exec_ori (WP.cons rfl (WP.cons rfl (h _ (fun e he => ?_) ⟨fun d' hd => ?_,
    fun r hr => ?_, rfl, rfl, rfl, rfl, rfl⟩))))
  · simp only [State.writeV, State.write, ite_true]
    rw [vword_ofVWords _ he, (VG.Proof.MlDsa.PPC64LE.VNtt.vword_append _ _).2.1, e32,
      VG.Proof.MlDsa.PPC64LE.VNtt.loadImm_lo hv]
  · simp only [State.writeV, State.write, hd, ite_false]
  · simp only [State.writeV, State.write, hr, ite_false]

theorem splatImm_cons {d : VReg} {sim : Int} (hs : -16 ≤ sim ∧ sim < 16) {rest : List Instr} {s : State}
    {Q : State → Prop}
    (h : WP isa (.block rest) (s.writeV d (ofVWords fun _ => BitVec.ofInt 32 sim)) Q) :
    WP isa (.block (.vop (.splatImm true d sim) :: rest)) s Q :=
  WP.cons (by simp only [reduceExec, VOp.eval, hs, and_self, ite_true, Option.map_some]) h

theorem consts_lt (g : Nat) : dMul g < 2 ^ 32 ∧ dAdd g < 2 ^ 32 ∧ dMod g < 2 ^ 32 ∧
    2 ^ (32 - dShift g) - 1 < 2 ^ 32 ∧ (-16 ≤ ((32 - dShift g : Nat) : Int) ∧ ((32 - dShift g : Nat) : Int) < 16) ∧
    ∀ e < 4, (vword (ofVWords fun _ => BitVec.ofInt 32 ((32 - dShift g : Nat) : Int)) e).toNat % 32 = 32 - dShift g := by
  unfold dMul dAdd dMod
  rcases dShift_mem g with h | h <;> rw [h] <;> split <;>
    exact ⟨by decide, by decide, by decide, by decide, by decide, fun e he => by rw [vword_ofVWords _ he]; decide⟩

set_option linter.unusedSimpArgs false in
/-- The constants of `Decompose`, then `rest`. -/
theorem vconsts_ok {g : Nat} {rest : List Instr} {s : State} {Q : State → Prop}
    (h : ∀ t, VK g t.vpr → (∀ d, d ≠ .v1 → d ≠ .v2 → d ≠ .v3 → d ≠ .v4 → d ≠ .v5 → d ≠ .v6 → d ≠ .v7 →
      d ≠ .v8 → t.vpr d = s.vpr d) → (∀ r, r ≠ .r12 → t.gpr r = s.gpr r) → t.mem = s.mem → t.rd = s.rd →
      t.wr = s.wr → t.sp = s.sp → t.lr = s.lr → WP isa (.block rest) t Q) :
    WP isa (.block (vConsts g rest)) s Q := by
  obtain ⟨b4, b5, b8, b7, b6, r6⟩ := consts_lt g
  unfold vConsts
  refine splat_cons (by decide) fun t1 h1 p1 => splatImm_cons (by decide) (splat_cons (by decide) fun t3 h3 p3 =>
    splat_cons b4 fun t4 h4 p4 => splat_cons b5 fun t5 h5 p5 => splatImm_cons b6 (splat_cons b7 fun t7 h7 p7 =>
    splat_cons b8 fun t8 h8 p8 => h t8 ⟨fun e he => ?_, fun e he => ?_, fun e he => ?_, fun e he => ?_,
      fun e he => ?_, fun e he => ?_, fun e he => ?_, h8⟩ (fun d n1 n2 n3 n4 n5 n6 n7 n8 => ?_) (fun r hr => ?_) ?_ ?_ ?_
      ?_ ?_))
  · simp (disch := decide) only [p8.v, p7.v, p5.v, p4.v, p3.v, vpr_writeV, reduceCtorEq, ↓reduceIte]
    exact h1 e he
  · simp (disch := decide) only [p8.v, p7.v, p5.v, p4.v, p3.v, vpr_writeV, reduceCtorEq, ↓reduceIte]
    rw [vword_ofVWords _ he]; decide
  · simp (disch := decide) only [p8.v, p7.v, p5.v, p4.v, p3.v, vpr_writeV, reduceCtorEq, ↓reduceIte]
    exact h3 e he
  · simp (disch := decide) only [p8.v, p7.v, p5.v, p4.v, p3.v, vpr_writeV, reduceCtorEq, ↓reduceIte]
    exact h4 e he
  · simp (disch := decide) only [p8.v, p7.v, p5.v, p4.v, p3.v, vpr_writeV, reduceCtorEq, ↓reduceIte]
    exact h5 e he
  · simp (disch := decide) only [p8.v, p7.v, p5.v, p4.v, p3.v, vpr_writeV, reduceCtorEq, ↓reduceIte]
    exact r6 e he
  · simp (disch := decide) only [p8.v, p7.v, p5.v, p4.v, p3.v, vpr_writeV, reduceCtorEq, ↓reduceIte]
    exact h7 e he
  · simp (disch := assumption) only [p8.v, p7.v, p5.v, p4.v, p3.v, p1.v, vpr_writeV, n2, n6, ite_false]
  · simp (disch := assumption) only [p8.g, p7.g, p5.g, p4.g, p3.g, p1.g, gpr_writeV]
  · simp only [p8.mem, p7.mem, p5.mem, p4.mem, p3.mem, p1.mem, mem_writeV]
  · simp only [p8.rd, p7.rd, p5.rd, p4.rd, p3.rd, p1.rd, rd_writeV]
  · simp only [p8.wr, p7.wr, p5.wr, p4.wr, p3.wr, p1.wr, wr_writeV]
  · simp only [p8.sp, p7.sp, p5.sp, p4.sp, p3.sp, p1.sp, sp_writeV]
  · simp only [p8.lr, p7.lr, p5.lr, p4.lr, p3.lr, p1.lr, lr_writeV]

/-- What `lowBits`'s loop keeps: the constants of `Decompose`, `2γ₂` in `v12` and `q` in `v13`. -/
structure LK (g : Nat) (f : VReg → BitVec 128) : Prop where
  vk : VK g f
  k12 : ∀ e < 4, vword (f .v12) e = BitVec.ofNat 32 (2 * g)
  k13 : ∀ e < 4, vword (f .v13) e = BitVec.ofNat 32 8380417

end VG.Proof.MlDsa.PPC64LE.Round.Bits

end

end

/-!
# ML-DSA on PPC64LE: `vg_mldsa_high_bits` and `vg_mldsa_low_bits` against their contracts

The selection of `γ₂` (`sel_ok`), the head of the loop for it (`vconsts_ok`,
`head_inv`), the loop (`loop_ok`) with the values `hbW_toNat` (`highBits_eq`)
and `lbW_toNat` (`lowBits_val`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.PPC64LE.Round.HighLow

open VG VG.PPC64LE VG.Impl.MlDsa.PPC64LE.Round
open VG.Impl.MlDsa.PPC64LE.Arith (loadImm loadQ)
open VG.Spec.MlDsa
open VG.Proof.MlDsa.Round (polyAt_val natPolyIs_of_toNat polyIs_of_toNat map_get highBits_eq lowBits_val mem_gamma2s
  hbF hbM hbF_le hbM_mul reduced_zero)
open VG.Proof.MlDsa.PPC64LE.Round
open VG.Proof.MlDsa.PPC64LE.Round.Bits

/-! ## Values -/

/-- A reduced coefficient, as loaded: its value. -/
theorem load_toNat {m : Mem} {p : Addr} (hr : Reduced m p) {i : Nat} (hi : i < 256) :
    ((coeffAt m p i).setWidth 64).toNat = ((polyAt m p)[i]!).val ∧ ((coeffAt m p i).setWidth 64).toNat < q := by
  have := polyAt_val hr (i := i) hi
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := (coeffAt m p i).isLt; omega_arith)]
  exact ⟨this.symm, hr i hi⟩

/-- The value `highBits` stores for coefficient `j`. -/
def hbOut (g : Nat) (s₀ : State) (j : Nat) : BitVec 32 :=
  BitVec.ofNat 32 (((polyAt s₀.mem (R s₀)).map fun c => (highBits g c).toNat)[j]!)

/-- The value `lowBits` stores for coefficient `j`. -/
def lbOut (g : Nat) (s₀ : State) (j : Nat) : BitVec 32 :=
  BitVec.ofNat 32 (((polyAt s₀.mem (R s₀)).map fun c => ofInt (lowBits g c))[j]!).val

theorem hb_lt {g : Nat} (hg : g ∈ gamma2s) (a : Nat) : hbF g a % hbM g < 64 :=
  Nat.lt_of_lt_of_le (Nat.mod_lt _ (by rcases mem_gamma2s hg with rfl | rfl <;> decide))
    (by rcases mem_gamma2s hg with rfl | rfl <;> decide)

theorem hbOut_toNat {g : Nat} (hg : g ∈ gamma2s) (s₀ : State) {j : Nat} (hj : j < 256) :
    (hbOut g s₀ j).toNat = ((polyAt s₀.mem (R s₀)).map fun c => (highBits g c).toNat)[j]! := by
  rw [hbOut, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  rw [map_get _ _ hj, highBits_eq hg, Int.toNat_natCast]
  exact Nat.lt_trans (hb_lt hg _) (by decide)

theorem lbOut_toNat (g : Nat) (s₀ : State) {j : Nat} :
    (lbOut g s₀ j).toNat = (((polyAt s₀.mem (R s₀)).map fun c => ofInt (lowBits g c))[j]!).val := by
  rw [lbOut, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  exact Nat.lt_trans (Fin.isLt _) (by decide)

theorem hb_val {g : Nat} (hg : g ∈ gamma2s) {s₀ : State} (hp : Pre s₀) {i : Nat} (hi : i < 256) :
    hbW g (coeffAt s₀.mem (R s₀) i) = hbOut g s₀ i := by
  apply BitVec.eq_of_toNat_eq
  rw [hbW_toNat hg (hp.red i hi), hbOut_toNat hg s₀ hi, map_get _ _ hi, highBits_eq hg, Int.toNat_natCast,
    polyAt_val hp.red hi]

theorem lb_val {g : Nat} (hg : g ∈ gamma2s) {s₀ : State} (hp : Pre s₀) {i : Nat} (hi : i < 256) :
    lbW g (coeffAt s₀.mem (R s₀) i) = lbOut g s₀ i := by
  apply BitVec.eq_of_toNat_eq
  rw [lbW_toNat hg (hp.red i hi), lbOut_toNat, map_get _ _ hi, lowBits_val hg, polyAt_val hp.red hi]

/-! ## The functions -/

/-- What the functions leave. -/
def Post (out : Nat → BitVec 32) (s₀ s : State) : Prop :=
  (∀ r ∈ preserved, s.gpr r = s₀.gpr r) ∧ s.sp = s₀.sp ∧ s.lr = s₀.lr ∧ ∀ j < 256, coeffAt s.mem (O s₀) j = out j

/-- The end of a loop's head, from a state `t` keeping what `gSel` left of `s₀` but `r12`: the
offset and the count. -/
theorem head_inv {w : BitVec 32 → BitVec 32} {C : (VReg → BitVec 128) → Prop} {s₀ s t : State}
    (hgpr : s.gpr = selGpr .r4 s₀.gpr) (hc : C t.vpr) (hg : ∀ r, r ≠ .r12 → t.gpr r = s.gpr r)
    (hm : t.mem = s₀.mem) (hrd : t.rd = s₀.rd) (hwr : t.wr = s₀.wr) (hsp : t.sp = s₀.sp) (hlr : t.lr = s₀.lr) :
    WP isa (.block [.li .r6 0, .li .r7 64]) t (Inv w C s₀ 0) := by
  refine WP.cons (exec_li (by decide)) (WP.cons (exec_li (by decide)) (wp_nil ⟨?_, ?_, ?_, ?_, hc, hrd, hwr, hsp,
    hlr, fun r hr => ?_, ?_, fun j hj => absurd hj (by omega)⟩))
  · simp [State.write, hg .r3 (by decide), hgpr, selGpr]
  · simp [State.write, hg .r5 (by decide), hgpr, selGpr]
  · simp [State.write]
  · simp [State.write]
  · have : r ≠ .r0 ∧ r ≠ .r6 ∧ r ≠ .r7 ∧ r ≠ .r12 := by revert r hr; decide
    simp [State.write, this.1, this.2.1, this.2.2.1, hg r this.2.2.2, hgpr, selGpr]
  · show Frame _ _ t.mem
    rw [hm]; exact Frame.refl _ _

theorem high_correct {s₀ : State} (hp : Pre s₀) : WP isa highBits s₀ (Post (hbOut (G s₀).toNat s₀) s₀) := by
  refine sel_ok hp fun g hg hG s hgpr hm hrd hwr hsp hlr => ?_
  have e : (if g = g32 then hbLoop g32 else hbLoop g88) = hbLoop g := by
    rcases mem_gamma2s hg with rfl | rfl <;> rfl
  rw [e, hG]
  refine WP.seq (vconsts_ok fun t hk _ tg tm trd twr tsp tlr =>
    WP.mono (head_inv (w := hbW g) hgpr hk tg (tm.trans hm) (trd.trans hrd) (twr.trans hwr) (tsp.trans hsp)
      (tlr.trans hlr)) fun u hu => ?_)
  exact WP.mono (loop_ok hp (fun f f' h hk => VK.congr (fun d a b c _ _ => h d a b c) hk)
    (fun s hk ia oa => hbBody_ok hk ia oa) hu)
    fun s' h' => ⟨h'.pres, h'.sp, h'.lr, fun j hj => (h'.coeff j (by omega)).trans (hb_val hg hp hj)⟩

theorem low_correct {s₀ : State} (hp : Pre s₀) : WP isa lowBits s₀ (Post (lbOut (G s₀).toNat s₀) s₀) := by
  refine sel_ok hp fun g hg hG s hgpr hm hrd hwr hsp hlr => ?_
  have e : (if g = g32 then lbLoop g32 else lbLoop g88) = lbLoop g := by
    rcases mem_gamma2s hg with rfl | rfl <;> rfl
  rw [e, hG]
  have b2 : 2 * g < 2 ^ 32 := by rcases mem_gamma2s hg with rfl | rfl <;> decide
  refine WP.seq (vconsts_ok fun t hk _ tg tm trd twr tsp tlr => splat_cons b2 fun t2 h12 p2 =>
    splat_cons (by decide) fun t3 h13 p3 => WP.mono (head_inv (w := lbW g) (C := LK g) hgpr
      ⟨VK.congr (fun d _ _ _ n12 n13 => (p3.v d n13).trans (p2.v d n12)) hk,
        fun e he => by rw [p3.v .v12 (by decide)]; exact h12 e he, h13⟩
      (fun r hr => (p3.g r hr).trans ((p2.g r hr).trans (tg r hr))) (p3.mem.trans (p2.mem.trans (tm.trans hm)))
      (p3.rd.trans (p2.rd.trans (trd.trans hrd))) (p3.wr.trans (p2.wr.trans (twr.trans hwr)))
      (p3.sp.trans (p2.sp.trans (tsp.trans hsp))) (p3.lr.trans (p2.lr.trans (tlr.trans hlr)))) fun u hu => ?_)
  exact WP.mono (loop_ok hp (fun f f' h hk => ⟨VK.congr (fun d a b c _ _ => h d a b c) hk.vk,
      fun e he => by rw [h .v12 (by decide) (by decide) (by decide)]; exact hk.k12 e he,
      fun e he => by rw [h .v13 (by decide) (by decide) (by decide)]; exact hk.k13 e he⟩)
    (fun s hk ia oa => lbBody_ok hk.vk hk.k12 hk.k13 ia oa) hu)
    fun s' h' => ⟨h'.pres, h'.sp, h'.lr, fun j hj => (h'.coeff j (by omega)).trans (lb_val hg hp hj)⟩

/-! ## Verified -/

theorem pre_of {s : State} (h : (Proof.MlDsa.highBitsContract PPC64LE.abi).pre s) : Pre s := by
  sig_pre [Proof.MlDsa.highBitsContract, Proof.MlDsa.bitsSig, PPC64LE.abi, PPC64LE.argRegs] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

theorem pre_of_low {s : State} (h : (Proof.MlDsa.lowBitsContract PPC64LE.abi).pre s) : Pre s := by
  sig_pre [Proof.MlDsa.lowBitsContract, Proof.MlDsa.bitsSig, PPC64LE.abi, PPC64LE.argRegs] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

/-- A state satisfying the precondition. -/
def satState : State where
  gpr r := match r with
    | .r3 => 0x1000 | .r4 => 95232 | .r5 => 0x2000 | _ => 0
  lr := 0
  sp := 0x8000
  mem _ := 0
  rd := [⟨0x1000, 1024⟩]
  wr := [⟨0x2000, 1024⟩]

theorem high_verified : Verified PPC64LE.target highBits (Proof.MlDsa.highBitsContract PPC64LE.abi) := by
  refine ⟨fun s hs => ?_, sel_ct (rg := .r4) (by decide) [.r3, .r5] (by decide) (fun s₁ s₂ h => ?_)
    (by taint_decide) (by taint_decide) (by taint_decide), ?_⟩
  · have hp := pre_of hs
    obtain ⟨t, s', he, h⟩ := high_correct hp
    refine ⟨t, s', he, ⟨h.1, h.2.1, h.2.2.1⟩, ?_⟩
    sig_post [Proof.MlDsa.highBitsContract, Proof.MlDsa.bitsSig, PPC64LE.abi, PPC64LE.argRegs]
    refine natPolyIs_of_toNat fun j hj => ?_
    rw [h.2.2.2 j hj]
    exact hbOut_toNat hp.g s hj
  · sig_pub [Proof.MlDsa.highBitsContract, Proof.MlDsa.bitsSig, PPC64LE.abi, PPC64LE.argRegs] at h
    refine ⟨fun r hr => ?_, h.1, h.2.2.1⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact h.2.1
    · exact h.2.2.2
  · refine ⟨satState, ?_⟩
    sig_apply_check
    · decide +kernel
    · sig_reduce [Proof.MlDsa.highBitsContract, Proof.MlDsa.bitsSig, PPC64LE.abi, PPC64LE.argRegs]
      sig_and_intros
      all_goals first
        | trivial
        | exact reduced_zero _
        | decide +kernel

theorem low_verified : Verified PPC64LE.target lowBits (Proof.MlDsa.lowBitsContract PPC64LE.abi) := by
  refine ⟨fun s hs => ?_, sel_ct (rg := .r4) (by decide) [.r3, .r5] (by decide) (fun s₁ s₂ h => ?_)
    (by taint_decide) (by taint_decide) (by taint_decide), ?_⟩
  · have hp := pre_of_low hs
    obtain ⟨t, s', he, h⟩ := low_correct hp
    refine ⟨t, s', he, ⟨h.1, h.2.1, h.2.2.1⟩, ?_⟩
    sig_post [Proof.MlDsa.lowBitsContract, Proof.MlDsa.bitsSig, PPC64LE.abi, PPC64LE.argRegs]
    refine polyIs_of_toNat fun j hj => ?_
    rw [h.2.2.2 j hj]
    exact lbOut_toNat _ s
  · sig_pub [Proof.MlDsa.lowBitsContract, Proof.MlDsa.bitsSig, PPC64LE.abi, PPC64LE.argRegs] at h
    refine ⟨fun r hr => ?_, h.1, h.2.2.1⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact h.2.1
    · exact h.2.2.2
  · refine ⟨satState, ?_⟩
    sig_apply_check
    · decide +kernel
    · sig_reduce [Proof.MlDsa.lowBitsContract, Proof.MlDsa.bitsSig, PPC64LE.abi, PPC64LE.argRegs]
      sig_and_intros
      all_goals first
        | trivial
        | exact reduced_zero _
        | decide +kernel

end VG.Proof.MlDsa.PPC64LE.Round.HighLow

/-!
# ML-DSA on PPC64LE: `vg_mldsa_norm_lt`

Four coefficients a row, as `high_bits`'s loop reads them. Each word of a row
gives `b - 1 - min(a, q - a)` (`nlW`, with `b` the bound clamped to `2²⁴`,
`nlB`), whose top bit is set exactly when `a` is out of bounds (`nlW_msb`),
and the loop ors the row into `v5`: the invariant says the top bits of `v5`'s
words are all clear exactly when every coefficient so far is in bounds
(`Inv`). The tail ors the four top bits into bit 0 of `r3` and flips it
(`tail_val`), and `normRq_lt` turns that into the norm.
-/

@[expose] public section

namespace VG.Proof.MlDsa.PPC64LE.Round.NormLt

open VG VG.PPC64LE VG.Impl.MlDsa.PPC64LE.Round
open VG.Spec.MlDsa
open VG.Proof.MlDsa.Round (pR coeffAddr coeff_contains polyAt_val normZq_lt normRq_lt reduced_zero q_eq)
open VG.Proof.MlDsa.PPC64LE.Round.Bits (splat_cons splatImm_cons e32 row_addr)
open VG.Proof.MlKem.PPC64LE (wp_loop_nz count_sub count_nz)
open VG.Proof.MlKem.PPC64LE.VBfly (exec_vsub exec_vminu)

/-! ## Values -/

/-- The word `normLt`'s loop ors in, of `a`, with `bb` the bound less one. -/
def nlW (bb a : BitVec 32) : BitVec 32 := bb - minu32 a (8380417 - a)

/-- The bound less one, `min(B, 2²⁴) - 1`. -/
def nlB (B : BitVec 32) : BitVec 32 := minu32 B (BitVec.ofNat 32 (2 ^ 24)) - BitVec.ofInt 32 1

theorem nlW_msb (B : BitVec 32) {a : BitVec 32} (ha : a.toNat < q) :
    (nlW (nlB B) a).msb = !decide (a.toNat < B.toNat ∨ q - a.toNat < B.toNat) := by
  rw [q_eq] at ha ⊢
  have hq : (8380417 - a).toNat = 8380417 - a.toNat := by
    rw [BitVec.toNat_sub, show (8380417 : BitVec 32).toNat = 8380417 from rfl]; omega
  have ht : (minu32 a (8380417 - a)).toNat = min a.toNat (8380417 - a.toNat) := by
    rw [minu32]; split <;> rename_i h <;> simp only [hq] at h ⊢ <;> omega
  have hb : (minu32 B (BitVec.ofNat 32 (2 ^ 24))).toNat = min B.toNat (2 ^ 24) := by
    rw [minu32]; split <;> rename_i h <;> simp only [BitVec.toNat_ofNat] at h ⊢ <;> omega
  have h1 : (BitVec.ofInt 32 1).toNat = 1 := rfl
  unfold nlW nlB
  generalize minu32 a (8380417 - a) = T at ht
  generalize minu32 B (BitVec.ofNat 32 (2 ^ 24)) = B' at hb
  rw [BitVec.msb_eq_decide, BitVec.toNat_sub, BitVec.toNat_sub, h1, ht, hb]
  have := B.isLt
  by_cases h : a.toNat < B.toNat ∨ 8380417 - a.toNat < B.toNat <;> simp only [h, decide_true, decide_false,
    Bool.not_true, Bool.not_false, decide_eq_true_eq, decide_eq_false_iff_not, Nat.not_le] <;> omega

/-- The top bit of word `e`. -/
theorem vword_msb (x : BitVec 128) (e : Nat) : (vword x e).msb = x.getLsbD (32 * (3 - e) + 31) := by
  rw [BitVec.msb_eq_getLsbD_last]
  simp only [vword, BitVec.getLsbD_extractLsb', show 32 - 1 < 32 by decide, decide_true, Bool.true_and]

/-- What the tail leaves of the accumulator. -/
theorem tail_val (a : BitVec 128) :
    ((vdword (a ||| ((a ++ a) <<< 64).extractLsb' 128 128) 0 |||
      vdword (a ||| ((a ++ a) <<< 64).extractLsb' 128 128) 0 <<< 32) >>> 63) ^^^ BitVec.ofNat 64 1 =
      if (a.getLsbD 127 || a.getLsbD 95 || a.getLsbD 63 || a.getLsbD 31) then 0 else 1 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases h0 : i = 0
  · subst h0
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, vdword,
      BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, BitVec.getLsbD_ofNat]
    cases h1 : a[127] <;> cases h2 : a[95] <;> cases h3 : a[63] <;> cases h4 : a[31] <;> simp [h1, h2, h3, h4]
  · have : ∀ x : BitVec 64, ((x >>> 63) ^^^ BitVec.ofNat 64 1).getLsbD i = false := fun x => by
      simp only [BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ofNat]
      rw [BitVec.getLsbD_of_ge x _ (by omega)]
      obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
      simp [Nat.testBit_succ]
    rw [this]
    split <;> simp [h0]

theorem exec_vor (d n m : VReg) (s : State) :
    exec (.vop (.logic .or d n m)) s = some (s.writeV d (s.vpr n ||| s.vpr m)) := rfl

theorem vword_or (x y : BitVec 128) (e : Nat) : vword (x ||| y) e = vword x e ||| vword y e := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [vword, BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, hj, decide_true, Bool.true_and]

/-! ## The loop body -/

/-- What an iteration does: the row of `r3` at `r6` ored into `v5`. -/
structure Step (s s' : State) : Prop where
  lane : ∀ e < 4, vword (s'.vpr .v5) e = vword (s.vpr .v5) e |||
    nlW (vword (s.vpr .v2) e) (vword (swapDwords (s.mem.read (s.gpr .r3 + s.gpr .r6) 16)) e)
  r6 : s'.gpr .r6 = s.gpr .r6 + 16
  r7 : s'.gpr .r7 = s.gpr .r7 - 1
  g : ∀ r, r ≠ .r6 → r ≠ .r7 → s'.gpr r = s.gpr r
  v : ∀ d, d ≠ .v5 → d ≠ .v6 → d ≠ .v7 → s'.vpr d = s.vpr d
  mem : s'.mem = s.mem
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr
  sp : s'.sp = s.sp
  lr : s'.lr = s.lr

theorem body_ok {s : State} (k1 : ∀ e < 4, vword (s.vpr .v1) e = BitVec.ofNat 32 8380417)
    (ia : InRegions (s.rd ++ s.wr) (s.gpr .r3 + s.gpr .r6) 16) : WP isa (.block nlBody) s (Step s) := by
  apply WP.of_runBlock
  simp only [nlBody]
  rw [runBlock_cons, exec_lxvd2x .v6 .r3 .r6 s (by decide) ia, runStep_some, runBlock_cons, exec_vsub,
    runStep_some, runBlock_cons, exec_vminu, runStep_some, runBlock_cons, exec_vsub, runStep_some,
    runBlock_cons, exec_vor, runStep_some, runBlock_cons, exec_addi (by decide) (by decide), runStep_some,
    runBlock_cons, exec_subi (by decide) (by decide), runStep_some, runBlock_nil]
  refine ⟨_, rfl, ⟨fun e he => ?_, ?_, ?_, fun r h6 h7 => ?_, fun d h5 h6 h7 => ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · simp only [State.write, vpr_writeV, reduceCtorEq, ite_true, ite_false, vword_ofVWords _ he, vword_or, k1 e he]
    rfl
  · simp only [RegUpd.gpr_write, gpr_writeV, ite_true, ite_false, reduceCtorEq]; rfl
  · simp only [RegUpd.gpr_write, gpr_writeV, ite_true]; rfl
  · simp only [RegUpd.gpr_write, gpr_writeV, h6, h7, ite_false]
  · simp only [State.write, vpr_writeV, h5, h6, h7, ite_false]
  · simp only [State.write, mem_writeV]
  · simp only [State.write, rd_writeV]
  · simp only [State.write, wr_writeV]
  · simp only [State.write, sp_writeV]
  · simp only [State.write, lr_writeV]

/-! ## The loop -/

section
variable (s₀ : State)

abbrev Fp : Addr := s₀.gpr .r3
/-- The bound. -/
abbrev Bd : BitVec 32 := (s₀.gpr .r4).setWidth 32

end

structure Pre (s₀ : State) : Prop where
  rd : s₀.rd = [pR (Fp s₀)]
  wr : s₀.wr = []
  fit : (Fp s₀).toNat + 1024 ≤ 2 ^ 64
  red : Reduced s₀.mem (Fp s₀)

/-- All of the first `i` coefficients are in bounds. -/
def AllOk (s₀ : State) (i : Nat) : Prop :=
  ∀ j < i, normZq (polyAt s₀.mem (Fp s₀))[j]! < (Bd s₀).toNat

instance (s₀ : State) (i : Nat) : Decidable (AllOk s₀ i) := by unfold AllOk; infer_instance

/-- Whether coefficient `j` is in bounds. -/
def okC (s₀ : State) (j : Nat) : Bool := decide (normZq (polyAt s₀.mem (Fp s₀))[j]! < (Bd s₀).toNat)

theorem allOk4 (s₀ : State) (i : Nat) :
    decide (AllOk s₀ (4 * i + 4)) = (decide (AllOk s₀ (4 * i)) && okC s₀ (4 * i) && okC s₀ (4 * i + 1) &&
      okC s₀ (4 * i + 2) && okC s₀ (4 * i + 3)) := by
  unfold okC
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro h
    exact ⟨⟨⟨⟨fun j hj => h j (by omega), h _ (by omega)⟩, h _ (by omega)⟩, h _ (by omega)⟩, h _ (by omega)⟩
  · rintro ⟨⟨⟨⟨h, h0⟩, h1⟩, h2⟩, h3⟩ j hj
    by_cases hj' : j < 4 * i
    · exact h j hj'
    · rcases (by omega : j = 4 * i ∨ j = 4 * i + 1 ∨ j = 4 * i + 2 ∨ j = 4 * i + 3) with rfl | rfl | rfl | rfl
      exacts [h0, h1, h2, h3]

theorem msb_okC {s₀ : State} (hp : Pre s₀) {j : Nat} (hj : j < 256) :
    (nlW (nlB (Bd s₀)) (coeffAt s₀.mem (Fp s₀) j)).msb = !okC s₀ j := by
  rw [nlW_msb _ (hp.red j hj)]
  simp only [okC, normZq_lt, polyAt_val hp.red hj]

/-- What the loop keeps: `q` in `v1` and the bound less one in `v2`. -/
structure NK (s₀ : State) (f : VReg → BitVec 128) : Prop where
  k1 : ∀ e < 4, vword (f .v1) e = BitVec.ofNat 32 8380417
  k2 : ∀ e < 4, vword (f .v2) e = nlB (Bd s₀)

/-- After `i` rows. -/
structure Inv (s₀ : State) (i : Nat) (s : State) : Prop where
  r3 : s.gpr .r3 = Fp s₀
  r6 : s.gpr .r6 = BitVec.ofNat 64 (16 * i)
  r7 : s.gpr .r7 = BitVec.ofNat 64 (64 - i)
  k : NK s₀ s.vpr
  acc : ((vword (s.vpr .v5) 0).msb || (vword (s.vpr .v5) 1).msb || (vword (s.vpr .v5) 2).msb ||
    (vword (s.vpr .v5) 3).msb) = !decide (AllOk s₀ (4 * i))
  mem : s.mem = s₀.mem
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr
  sp : s.sp = s₀.sp
  lr : s.lr = s₀.lr
  pres : ∀ r ∈ preserved, s.gpr r = s₀.gpr r

theorem acc_step : ∀ a0 a1 a2 a3 o0 o1 o2 o3 P : Bool, (a0 || a1 || a2 || a3) = !P →
    ((a0 || !o1) || (a1 || !o0) || (a2 || !o3) || (a3 || !o2)) = !(P && o0 && o1 && o2 && o3) := by
  decide

theorem inv_step {s₀ : State} (hp : Pre s₀) {i : Nat} (hi : i < 64) {s : State} (h : Inv s₀ i s) :
    WP isa (.block nlBody) s fun s' => Inv s₀ (i + 1) s' ∧ (s'.gpr .r7 != 0) = decide (i + 1 ≠ 64) := by
  have fR := hp.fit
  have cR : (pR (Fp s₀)).Contains (coeffAddr (Fp s₀) (4 * i)) 16 := Offset.contains_base _ (by omega) (by omega)
  have eR : s.gpr .r3 + s.gpr .r6 = coeffAddr (Fp s₀) (4 * i) := by rw [h.r3, h.r6, row_addr]
  refine WP.mono (body_ok h.k.k1 (by rw [h.rd, h.wr, hp.rd, hp.wr, eR]; exact ⟨_, by simp, cR⟩))
    fun s' st => ⟨⟨?_, ?_, ?_, ⟨fun e he => ?_, fun e he => ?_⟩, ?_, st.mem.trans h.mem, st.rd.trans h.rd,
      st.wr.trans h.wr, st.sp.trans h.sp, st.lr.trans h.lr, fun r hr => ?_⟩, ?_⟩
  · rw [st.g .r3 (by decide) (by decide), h.r3]
  · rw [st.r6, h.r6, show (16 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ← BitVec.ofNat_add, Nat.mul_succ]
  · rw [st.r7, h.r7, show (1 : BitVec 64) = BitVec.ofNat 64 1 from rfl, count_sub hi]
  · rw [st.v .v1 (by decide) (by decide) (by decide)]; exact h.k.k1 e he
  · rw [st.v .v2 (by decide) (by decide) (by decide)]; exact h.k.k2 e he
  · have hl : ∀ e < 4, (vword (s'.vpr .v5) e).msb = ((vword (s.vpr .v5) e).msb || !okC s₀ (4 * i + (e ^^^ 1))) := by
      intro e he
      have l := xor1_lt he
      rw [st.lane e he, BitVec.msb_or, ← msb_okC hp (by omega), h.k.k2 e he, eR, h.mem, vword_load _ _ he,
        VG.Proof.MlKem.PPC64LE.VBfly.coeffAddr_add]
      rfl
    rw [hl 0 (by decide), hl 1 (by decide), hl 2 (by decide), hl 3 (by decide),
      show 4 * (i + 1) = 4 * i + 4 by omega, allOk4]
    simp only [Nat.reduceXor, Nat.add_zero]
    exact acc_step _ _ _ _ _ _ _ _ _ h.acc
  · have : r ≠ .r6 ∧ r ≠ .r7 := by revert r hr; decide
    rw [st.g r this.1 this.2, h.pres r hr]
  · rw [st.r7, h.r7, show (1 : BitVec 64) = BitVec.ofNat 64 1 from rfl, count_sub hi]
    exact count_nz hi (by decide)

/-! ## The head and the tail -/

set_option linter.unusedSimpArgs false in
theorem head_ok {s₀ : State} : WP isa (.block nlHead) s₀ (Inv s₀ 0) := by
  unfold nlHead
  refine splat_cons (by decide) fun t1 h1 p1 => WP.cons rfl (WP.cons rfl (splat_cons (by decide) fun t3 h3 p3 =>
    WP.cons rfl (splatImm_cons (by decide) (WP.cons rfl (splatImm_cons (by decide)
    (WP.cons (exec_li (by decide)) (WP.cons (exec_li (by decide)) (wp_nil ?_))))))))
  have h0 : AllOk s₀ 0 := fun j hj => absurd hj (Nat.not_lt_zero j)
  refine ⟨?_, ?_, ?_, ⟨fun e he => ?_, fun e he => ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, fun r hr => ?_⟩
  · simp only [State.write, ite_true, ite_false, reduceCtorEq, gpr_writeV]
    rw [p3.g .r3 (by decide)]
    simp only [State.write, gpr_writeV]
    rw [p1.g .r3 (by decide)]
  · simp [State.write]
  · simp [State.write]
  · simp only [State.write, vpr_writeV, reduceCtorEq, ite_false]
    rw [p3.v .v1 (by decide)]
    simp only [State.write, vpr_writeV, reduceCtorEq, ite_false]
    exact h1 e he
  · simp only [State.write, vpr_writeV, reduceCtorEq, ite_false, ite_true, vword_ofVWords _ he, h3 e he]
    rw [p3.v .v2 (by decide)]
    simp only [State.write, vpr_writeV, ite_true, vword_ofVWords _ he]
    rw [(VG.Proof.MlDsa.PPC64LE.VNtt.vword_append _ _).2.1, e32, p1.g .r4 (by decide)]
    rfl
  · simp only [State.write, vpr_writeV, reduceCtorEq, ite_false, ite_true, vword_ofVWords _ (by decide : 0 < 4),
      vword_ofVWords _ (by decide : 1 < 4), vword_ofVWords _ (by decide : 2 < 4), vword_ofVWords _ (by decide : 3 < 4),
      decide_eq_true h0]
    decide
  · simp only [State.write, mem_writeV, p3.mem, p1.mem]
  · simp only [State.write, rd_writeV, p3.rd, p1.rd]
  · simp only [State.write, wr_writeV, p3.wr, p1.wr]
  · simp only [State.write, sp_writeV, p3.sp, p1.sp]
  · simp only [State.write, lr_writeV, p3.lr, p1.lr]
  · have : r ≠ .r6 ∧ r ≠ .r7 ∧ r ≠ .r12 := by revert r hr; decide
    simp only [State.write, gpr_writeV, this.1, this.2.1, ite_false]
    rw [p3.g r this.2.2]
    simp only [State.write, gpr_writeV]
    rw [p1.g r this.2.2]

/-- The result, after the loop. -/
def Post (s₀ s : State) : Prop :=
  (∀ r ∈ preserved, s.gpr r = s₀.gpr r) ∧ s.sp = s₀.sp ∧ s.lr = s₀.lr ∧
    s.gpr .r3 = if AllOk s₀ 256 then 1 else 0

theorem exec_mfvsrd {s : State} {d : Reg} {n : VReg} :
    exec (.mfvsrd d n) s = some (s.write d (vdword (s.vpr n) 0)) := rfl

theorem exec_sldoi (d n m : VReg) (s : State) :
    exec (.vop (.sldoi d n m 8)) s = some (s.writeV d (((s.vpr n ++ s.vpr m) <<< 64).extractLsb' 128 128)) := rfl

set_option linter.unusedSimpArgs false in
theorem exit_ok {s₀ s : State} (h : Inv s₀ 64 s) : WP isa (.block nlTail) s (Post s₀) := by
  unfold nlTail
  refine WP.cons (exec_sldoi _ _ _ _) (WP.cons (exec_vor _ _ _ _) (WP.cons exec_mfvsrd (WP.cons (exec_lsl (by decide))
    (WP.cons exec_logic (WP.cons (exec_lsr_d (by decide)) (WP.cons (exec_li (by decide))
    (WP.cons exec_logic (wp_nil ⟨fun r hr => ?_, h.sp, h.lr, ?_⟩))))))))
  · have : r ≠ .r3 ∧ r ≠ .r4 := by revert r hr; decide
    simp only [RegUpd.gpr_write, gpr_writeV, this.1, this.2, ite_false]
    exact h.pres r hr
  · simp only [RegUpd.gpr_write, gpr_writeV, vpr_writeV, ite_true, ite_false, reduceCtorEq]
    rw [tail_val]
    have acc := h.acc
    simp only [vword_msb, Nat.reduceSub, Nat.reduceMul, Nat.reduceAdd] at acc
    rw [acc]
    by_cases hc : AllOk s₀ 256 <;> simp [hc]

theorem correct {s₀ : State} (hp : Pre s₀) : WP isa normLt s₀ (Post s₀) :=
  WP.seq (WP.mono head_ok fun _ h => WP.seq (wp_loop_nz (Inv s₀) (N := 64) (by decide)
    (fun i hi s h => inv_step hp hi h) (fun s h => exit_ok h) h))

/-! ## Verified -/

theorem pre_of {s : State} (h : (Proof.MlDsa.normLtContract PPC64LE.abi).pre s) : Pre s := by
  sig_pre [Proof.MlDsa.normLtContract, Proof.MlDsa.normLtSig, PPC64LE.abi, PPC64LE.argRegs] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨h1, h2, h3, h4⟩

/-- A state satisfying the precondition. -/
def satState : State where
  gpr r := match r with
    | .r3 => 0x1000 | _ => 0
  lr := 0
  sp := 0x8000
  mem _ := 0
  rd := [⟨0x1000, 1024⟩]
  wr := []

theorem verified : Verified PPC64LE.target normLt (Proof.MlDsa.normLtContract PPC64LE.abi) := by
  refine ⟨fun s hs => ?_, VG.Taint.constantTime (A := vectorTaint) (Taint.ofRegs [.r3])
    (fun s₁ s₂ _ _ h => ?_) (by taint_decide), ?_⟩
  · have hp := pre_of hs
    obtain ⟨t, s', he, h⟩ := correct hp
    refine ⟨t, s', he, ⟨h.1, h.2.1, h.2.2.1⟩, ?_⟩
    sig_post [Proof.MlDsa.normLtContract, Proof.MlDsa.normLtSig, PPC64LE.abi, PPC64LE.argRegs]
    rw [h.2.2.2]
    have e : AllOk s 256 ↔ normRq [polyAt s.mem (Fp s)] < ((s.gpr .r4).setWidth 32).toNat := by
      rw [normRq_lt]; rfl
    by_cases hc : AllOk s 256
    · rw [ite_eq_left hc, ite_eq_left (e.mp hc)]; rfl
    · rw [ite_eq_right hc, ite_eq_right (fun h' => hc (e.mpr h'))]; rfl
  · sig_pub [Proof.MlDsa.normLtContract, Proof.MlDsa.normLtSig, PPC64LE.abi, PPC64LE.argRegs] at h
    refine ⟨h.1, fun r hr => ?_⟩
    simp only [VG.PPC64LE.Taint.mem_ofRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
    subst hr; exact h.2.1
  · refine ⟨satState, ?_⟩
    sig_apply_check
    · decide +kernel
    · sig_reduce [Proof.MlDsa.normLtContract, Proof.MlDsa.normLtSig, PPC64LE.abi, PPC64LE.argRegs]
      sig_and_intros
      all_goals first
        | trivial
        | exact reduced_zero _
        | decide +kernel

end VG.Proof.MlDsa.PPC64LE.Round.NormLt

end
