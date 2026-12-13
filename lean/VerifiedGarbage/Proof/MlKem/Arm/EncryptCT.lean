module

public import VerifiedGarbage.Proof.MlKem.Arm.Calls
public import VerifiedGarbage.Proof.MlKem.Arm.CallsCT
public import VerifiedGarbage.Proof.MlKem.Arm.Encrypt
public import VerifiedGarbage.Proof.MlKem.Arm.HashCT
public import VerifiedGarbage.Proof.MlKem.Arm.KemLay
public import VerifiedGarbage.Proof.MlKem.Arm.RowSum
import VerifiedGarbage.Proof.Framework.Arm.Contract
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.MlKem.Arm.Loops
import VerifiedGarbage.Proof.MlKem.Arm.Prf
import VerifiedGarbage.Proof.MlKem.Arm.SampleCT
meta import VerifiedGarbage.Proof.Framework.Arm.Contract
meta import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.MlKem.Arm.Calls
meta import VerifiedGarbage.Proof.MlKem.Arm.CallsCT
meta import VerifiedGarbage.Proof.MlKem.Arm.HashCT
meta import VerifiedGarbage.Proof.MlKem.Arm.KemLay
meta import VerifiedGarbage.Proof.MlKem.Arm.Prf
meta import VerifiedGarbage.Proof.MlKem.Arm.SampleCT

/-! ### `MlKem.Arm.PrfCT`, which the modules that import this one used -/

section

/-!
# ML-KEM on 32-bit ARM: the `PRF`s in constant time

Two runs of `prfLoop` with the same `scratch` leak the same trace
(`prfLoop_ct`): every address is `scratch` plus an offset that depends only on
the counter `N`, and the calls take the same pointers in both runs. What each
run is at each point comes from its correctness (`relct_wp`).
-/

@[expose] public section

namespace VG.Proof.MlKem.Arm

open VG VG.Arm VG.Impl.MlKem.Arm
open VG.Spec.MlKem
open VG.Spec.Sha3 (bytesAt)
open VG.Proof.MlKem.Arm.Sample (taint_block relct_wp)

theorem prf_hashOk {L : Lay} {s : State} (hc : Ctx L s) :
    HashOk L (fun _ => 0) [⟨.r7, oSigma, 33⟩] [⟨.r7, oPrf, 128⟩] s := by
  refine ⟨hc, fun p hp => ?_, fun p hp => ?_⟩ <;> rw [List.mem_singleton] at hp <;> subst hp
  · exact ⟨⟨by decide, by decide⟩, hc.r7, by decide, by decide, by decide, by decide,
      hc.sepAll0 (by decide) (by decide), mem_rd_wr hc.buf0⟩
  · exact ⟨⟨by decide, by decide⟩, hc.r7, by decide, by decide, by decide, by decide,
      hc.sepAll0 (by decide) (by decide), hc.buf0⟩

/-- A state `prfBody` runs from, as far as its timing is concerned. -/
abbrev PS (L : Lay) (N : Nat) (s : State) : Prop := Ctx L s ∧ s.gpr .r9 = BitVec.ofNat 32 N

theorem prfBody_ct {K : KemLay} (hK : K.WF) {L : Lay} (withNtt : Bool) {N₁ N : Nat} (hN : N < N₁)
    (hN₁ : N₁ ≤ 2 * K.k + 1) :
    RelCT isa (fun a b => PS L N a ∧ PS L N b) (K.prfBody withNtt N₁) fun _ _ => True := by
  have k4 := hK.k4
  -- the counter
  refine RelCT.seq (R := fun a b => PS L N a ∧ PS L N b)
    (relct_wp (taint_block [.r7] (fun a b hab r hr => by
      rw [List.mem_singleton] at hr; subst hr; rw [hab.1.1.r7, hab.2.1.r7]) (by taint_decide))
      fun a b hab => ⟨WP.mono (strb9_ok hab.1.1 (by omega_using [hN, hN₁, k4]) hab.1.2) fun s' ⟨k', _⟩ =>
          ⟨k'.ctx (by decide) hab.1.1, by rw [k'.cs .r9 (by decide) (by decide) (by decide), hab.1.2]⟩,
        WP.mono (strb9_ok hab.2.1 (by omega_using [hN, hN₁, k4]) hab.2.2) fun s' ⟨k', _⟩ =>
          ⟨k'.ctx (by decide) hab.2.1, by rw [k'.cs .r9 (by decide) (by decide) (by decide), hab.2.2]⟩⟩) ?_
  -- `PRF`
  have hh : ∀ s, PS L N s → WP isa (hash 136 0x1f [⟨.r7, oSigma, 33⟩] [⟨.r7, oPrf, 128⟩]) s (PS L N) :=
    fun s h => WP.mono (hash_ok rate136 (by decide) (by decide) (by decide) h.1 (List.cons_ne_nil _ _)
      (prf_hashOk h.1).ins (prf_hashOk h.1).outs (List.pairwise_singleton _ _)) fun s' ⟨k', _⟩ =>
      ⟨h.1.kept k', by rw [k'.cs .r9 (by decide) (by decide), h.2]⟩
  refine RelCT.seq (R := fun a b => PS L N a ∧ PS L N b)
    (relct_wp (hash_ct rate136 (by decide) (by decide) (List.cons_ne_nil _ _) fun a b hab =>
      ⟨prf_hashOk hab.1.1, prf_hashOk hab.2.1, hab.1.1.sp_eq hab.2.1⟩) fun a b hab => ⟨hh a hab.1, hh b hab.2⟩) ?_
  -- `SamplePolyCBD₂`
  let F : State → Prop := fun s => PS L N s ∧ s.gpr .r0 = L.ptr 0 + BitVec.ofNat 32 oPrf ∧
    s.gpr .r1 = L.ptr 0 + BitVec.ofNat 32 (oPoly (K.k + N))
  have eo : oPoly (K.k + N) = oPoly K.k + 1024 * N := by simp only [oPoly]; omega_using []
  have ha : ∀ s, PS L N s → WP isa (.block (ptrTo .r0 .r7 oPrf :: slotAt .r1 .r9 (oPoly K.k))) s F :=
    fun s h => WP.mono (cbdArgs_ok hK h.1.r7 h.2) fun s' ⟨o', g0, g1⟩ =>
      ⟨⟨h.1.only o', by rw [o'.cs .r9 (by decide) (by decide), h.2]⟩, g0,
        by rw [g1, slot_eq _ (by offs), ← eo]⟩
  refine RelCT.seq (R := fun a b => F a ∧ F b) (relct_wp (relct_noMem rfl) fun a b hab => ⟨ha a hab.1, ha b hab.2⟩) ?_
  have hcb : ∀ s, F s → WP isa callCbd2 s (PS L N) := fun s h =>
    cbd2L h.1.1.ok h.2.1 h.2.2 (h.1.1.sep00 (by offs) (by offs) (by offs)) (mem_rd_wr h.1.1.buf0) h.1.1.buf0
      fun s' k' _ => ⟨h.1.1.kept k', by rw [k'.cs .r9 (by decide) (by decide), h.1.2]⟩
  refine RelCT.seq (R := fun a b => PS L N a ∧ PS L N b)
    (relct_wp (RelCT.callT cbd2T (regs2 fun a b hab => ⟨by rw [hab.1.2.1, hab.2.2.1], by rw [hab.1.2.2, hab.2.2.2]⟩))
      fun a b hab => ⟨hcb a hab.1, hcb b hab.2⟩) ?_
  -- the NTT, and the counter
  cases withNtt
  · exact RelCT.seq (R := fun _ _ => True) (relct_noMem rfl) (relct_noMem rfl)
  · refine RelCT.seq (R := fun _ _ => True) ?_ (relct_noMem rfl)
    let G : State → Prop := fun s => s.gpr .r0 = L.ptr 0 + BitVec.ofNat 32 (oPoly (K.k + N)) ∧
      s.gpr .r1 = L.ptr 0 + BitVec.ofNat 32 K.oNtt
    have hn : ∀ s, PS L N s → WP isa (.block (slotAt .r0 .r9 (oPoly K.k) ++ [ptrTo .r1 .r7 K.oNtt])) s G :=
      fun s h => WP.mono (nttArgs_ok hK h.1.r7 h.2) fun s' ⟨_, g0, g1⟩ => ⟨by rw [g0, slot_eq _ (by offs), ← eo], g1⟩
    exact RelCT.seq (R := fun a b => G a ∧ G b) (relct_wp (relct_noMem rfl) fun a b hab => ⟨hn a hab.1, hn b hab.2⟩)
      (RelCT.callT nttT (regs2 fun a b hab => ⟨by rw [hab.1.1, hab.2.1], by rw [hab.1.2, hab.2.2]⟩))

theorem prfLoop_ct {K : KemLay} (hK : K.WF) {L : Lay} (withNtt : Bool) {N₀ N₁ : Nat} (h01 : N₀ < N₁)
    (hN₁ : N₁ ≤ 2 * K.k + 1)
    {s₀₁ s₀₂ : State} (hc₁ : Ctx L s₀₁) (hc₂ : Ctx L s₀₂) {σ₁ σ₂ : List Byte}
    (hσ₁ : bytesAt s₀₁.mem (L.A 0 oSigma) 32 = σ₁) (hσ₂ : bytesAt s₀₂.mem (L.A 0 oSigma) 32 = σ₂) :
    RelCT isa (fun a b => a = s₀₁ ∧ b = s₀₂) (K.prfLoop withNtt N₀ N₁) fun _ _ => True := by
  have k4 := hK.k4
  refine RelCT.seq (R := fun a b => PrfInv K L withNtt σ₁ N₀ N₁ s₀₁ 0 a ∧ PrfInv K L withNtt σ₂ N₀ N₁ s₀₂ 0 b)
    (relct_wp (relct_noMem rfl) fun a b hab => ⟨?_, ?_⟩) (RelCT.mono (relct_loop_ne (I₁ := PrfInv K L withNtt σ₁ N₀ N₁ s₀₁) (I₂ := PrfInv K L withNtt σ₂ N₀ N₁ s₀₂)
      (N := N₁ - N₀) (by omega_using [h01]) fun t ht => ?_)
      (fun _ _ h => h) fun _ _ _ => trivial)
  · rw [hab.1]
    exact WP.mono (mov9_ok (enc_le9 N₀ (by omega_using [h01, hN₁, k4]))) fun s₁ ⟨k₁, g₁, m₁⟩ =>
      ⟨k₁.mono (fun _ h => absurd h List.not_mem_nil), by rw [g₁, Nat.add_zero], by rw [m₁]; exact hσ₁,
        fun N h1 h2 => absurd h2 (by omega_using [h1])⟩
  · rw [hab.2]
    exact WP.mono (mov9_ok (enc_le9 N₀ (by omega_using [h01, hN₁, k4]))) fun s₁ ⟨k₁, g₁, m₁⟩ =>
      ⟨k₁.mono (fun _ h => absurd h List.not_mem_nil), by rw [g₁, Nat.add_zero], by rw [m₁]; exact hσ₂,
        fun N h1 h2 => absurd h2 (by omega_using [h1])⟩
  -- one iteration: the body's timing from where it runs, and each run by correctness
  exact relct_wp (RelCT.mono (prfBody_ct hK (N := N₀ + t) withNtt (by omega_using [ht]) hN₁) (fun a b hab =>
      ⟨⟨hab.1.kx.ctx (by decide) hc₁, hab.1.r9⟩, ⟨hab.2.kx.ctx (by decide) hc₂, hab.2.r9⟩⟩) fun _ _ h => h)
    fun a b hab => ⟨prfStep_ok hK hc₁ withNtt hN₁ ht hab.1, prfStep_ok hK hc₂ withNtt hN₁ ht hab.2⟩

end VG.Proof.MlKem.Arm

end

end

/-!
# ML-KEM on 32-bit ARM: a row of `Â ∘ v̂` in constant time

Two runs of `rowSum` with the same `scratch`, the same `ρ` and the same row
leak the same trace (`rowSum_ct`): the seeds of the `SampleNTT`s are the same
(`ρ ‖ j ‖ i`), so their calls leak the same trace and return the same value,
on which the selection of the entry branches; every other address is `scratch`
plus an offset of the indices. What each run is at each step comes from its
correctness (`rowA_ok`, …).
-/

@[expose] public section

namespace VG.Proof.MlKem.Arm

open VG VG.Arm VG.Impl.MlKem.Arm
open VG.Spec.MlKem
open VG.Spec.Sha3 (bytesAt)
open VG.Proof.MlKem.Arm.Sample (taint_block relct_wp)

/-- Constant time from any two states related by `P`, proved for each pair. -/
theorem RelCT.pointwise {P Q : State → State → Prop} {c : Prog isa}
    (h : ∀ s₁ s₂, P s₁ s₂ → RelCT isa (fun a b => a = s₁ ∧ b = s₂) c Q) : RelCT isa P c Q :=
  fun s₁ s₂ _ _ _ _ hp e₁ e₂ => h s₁ s₂ hp s₁ s₂ _ _ _ _ ⟨rfl, rfl⟩ e₁ e₂

section
variable {K : KemLay} (hT : K.CallsOk) {L : Lay} {ρ : List Byte} {v₁ v₂ : Nat → Poly} {i : Nat} {fl₁ fl₂ : Bool}
  {s₀₁ s₀₂ : State}

include hT in
theorem rowBody_ct {transpose : Bool} (hp₁ : RowPre K L ρ v₁ i fl₁ s₀₁) (hp₂ : RowPre K L ρ v₂ i fl₂ s₀₂) {j : Nat}
    (hj : j < K.k) :
    RelCT isa (fun a b => RowInv K L transpose ρ v₁ i fl₁ s₀₁ j a ∧ RowInv K L transpose ρ v₂ i fl₂ s₀₂ j b)
      (K.rowBody transpose) fun _ _ => True := by
  -- the seed
  refine RelCT.seq (R := fun a b => RA K L transpose ρ v₁ i fl₁ s₀₁ j a ∧ RA K L transpose ρ v₂ i fl₂ s₀₂ j b)
    (relct_wp ?_ fun a b hab => ⟨rowA_ok hp₁ hj hab.1, rowA_ok hp₂ hj hab.2⟩) ?_
  · have h7 : ∀ a b, RowInv K L transpose ρ v₁ i fl₁ s₀₁ j a ∧ RowInv K L transpose ρ v₂ i fl₂ s₀₂ j b →
        ∀ r ∈ [Reg.r7], a.gpr r = b.gpr r := fun a b hab r hr => by
      rw [List.mem_singleton] at hr; subst hr
      rw [(hab.1.kx.ctx (by decide) hp₁.ctx).r7, (hab.2.kx.ctx (by decide) hp₂.ctx).r7]
    exact (hT.seedT transpose).relct h7
  -- `SampleNTT`
  refine RelCT.seq (R := fun a b => RB K L transpose ρ v₁ i fl₁ s₀₁ j a ∧ RB K L transpose ρ v₂ i fl₂ s₀₂ j b)
    (relct_wp (sample_ct (L := L) (i := 0) (o := oSeed) (j := 0) (o' := K.oAhat) (k := 0) (o'' := K.oSample)
      (fun a b hab => ?_) (by exact (hab_sep hp₁).1) (by exact (hab_sep hp₁).2.1) (by exact (hab_sep hp₁).2.2.1)
      (by exact (hab_sep hp₁).2.2.2.1) (by exact (hab_sep hp₁).2.2.2.2.1) (by exact (hab_sep hp₁).2.2.2.2.2))
      fun a b hab => ⟨rowB_ok hp₁ hab.1, rowB_ok hp₂ hab.2⟩) ?_
  · have ca := hab.1.rs.ctx hp₁
    have cb := hab.2.rs.ctx hp₂
    exact ⟨ca, cb, hab.1.r0, hab.1.r1, hab.1.r2, hab.2.r0, hab.2.r1, hab.2.r2, by rw [hab.1.seed, hab.2.seed],
      mem_rd_wr ca.buf0, ca.buf0, ca.buf0, mem_rd_wr cb.buf0, cb.buf0, cb.buf0⟩
  -- the flag
  refine RelCT.seq (R := fun a b => RC K L transpose ρ v₁ i fl₁ s₀₁ j a ∧ RC K L transpose ρ v₂ i fl₂ s₀₂ j b)
    (relct_wp (relct_noMem rfl) fun a b hab => ⟨rowC_ok hab.1, rowC_ok hab.2⟩) ?_
  -- the entry
  refine RelCT.seq (R := fun a b => RD K L transpose ρ v₁ i fl₁ s₀₁ j a ∧ RD K L transpose ρ v₂ i fl₂ s₀₂ j b)
    (relct_wp (RelCT.ite (fun a b hab => by show some a.z = some b.z; rw [hab.1.z, hab.2.z])
      (relct_noMem rfl) (relct_noMem rfl)) fun a b hab => ⟨rowD_ok hp₁ hj hab.1, rowD_ok hp₂ hj hab.2⟩) ?_
  -- the product
  refine RelCT.seq (R := fun a b => RE K L transpose ρ v₁ i fl₁ s₀₁ j a ∧ RE K L transpose ρ v₂ i fl₂ s₀₂ j b)
    (relct_wp (relct_noMem rfl) fun a b hab => ⟨rowE_ok hp₁ hj hab.1, rowE_ok hp₂ hj hab.2⟩) ?_
  refine RelCT.seq (R := fun a b => RH K L transpose ρ v₁ i fl₁ s₀₁ j a ∧ RH K L transpose ρ v₂ i fl₂ s₀₂ j b)
    (relct_wp (RelCT.callT mulT (regs4 fun a b hab => ⟨by rw [hab.1.r0, hab.2.r0], by rw [hab.1.rd.r1, hab.2.rd.r1],
      by rw [hab.1.r2, hab.2.r2], by rw [hab.1.r3, hab.2.r3]⟩))
      fun a b hab => ⟨rowF_ok hp₁ hj hab.1, rowF_ok hp₂ hj hab.2⟩) ?_
  -- the counter
  exact relct_noMem rfl
where
  hab_sep (hp : RowPre K L ρ v₁ i fl₁ s₀₁) :
      sepB L.sizes (0, oSeed, 34) (0, K.oAhat, 1024) = true ∧ sepB L.sizes (0, oSeed, 34) (0, K.oSample, 2048) = true ∧
      sepB L.sizes (0, K.oAhat, 1024) (0, K.oSample, 2048) = true ∧ sepB L.sizes (0, oSeed, 34) (1, 0, 8) = true ∧
      sepB L.sizes (0, K.oAhat, 1024) (1, 0, 8) = true ∧ sepB L.sizes (0, K.oSample, 2048) (1, 0, 8) = true := by
    have hK := hp.wf
    exact ⟨hp.ctx.sep00 (by offs) (by offs) (by offs), hp.ctx.sep00 (by offs) (by offs) (by offs),
      hp.ctx.sep00 (by offs) (by offs) (by offs), hp.ctx.sep01 (by offs) (by offs),
      hp.ctx.sep01 (by offs) (by offs), hp.ctx.sep01 (by offs) (by offs)⟩

include hT in
theorem rowSum_ct {transpose : Bool} (hp₁ : RowPre K L ρ v₁ i fl₁ s₀₁) (hp₂ : RowPre K L ρ v₂ i fl₂ s₀₂) :
    RelCT isa (fun a b => a = s₀₁ ∧ b = s₀₂) (K.rowSum transpose) fun _ _ => True := by
  have hK := hp₁.wf
  let Z : State → State → Prop := fun s₀ s₁ => Kept (L.RL [(0, K.oAcc, 1024)]) s₀ s₁ ∧ PolyIs s₁.mem (L.A 0 K.oAcc) zero
  refine RelCT.seq (R := fun a b => Z s₀₁ a ∧ Z s₀₂ b) (relct_wp (hT.zeroT.relct (fun a b hab r hr => by
      rw [List.mem_singleton] at hr; subst hr; rw [hab.1, hab.2, hp₁.ctx.r7, hp₂.ctx.r7]))
    fun a b hab => ⟨by rw [hab.1]; exact zeroPoly_ok hp₁.ctx (by kdecide) (by kenc),
      by rw [hab.2]; exact zeroPoly_ok hp₂.ctx (by kdecide) (by kenc)⟩) ?_
  have init : ∀ {v : Nat → Poly} {fl : Bool} {s₀ : State}, RowPre K L ρ v i fl s₀ → ∀ s₁, Z s₀ s₁ →
      WP isa (.block [.mov .r10 (.imm 0)]) s₁ (RowInv K L transpose ρ v i fl s₀ 0) :=
    fun {v fl s₀} hp s₁ ⟨k₁, z₁⟩ => WP.mono (movc_ok .r10 (N := 0) (by decide)) fun s₂ ⟨k₂, g₂, m₂⟩ =>
      ⟨((k₁.x _).subL hp.ctx (by kdecide)).trans ((k₂.weaken (by simp)).mono (fun _ h => absurd h List.not_mem_nil)),
        g₂, by rw [k₂.cs .r11 (by decide) (by decide) (by decide), k₁.cs .r11 (by decide) (by decide), hp.r11]
               simp [okRow],
        by rw [m₂]; exact z₁⟩
  refine RelCT.seq (R := fun a b => RowInv K L transpose ρ v₁ i fl₁ s₀₁ 0 a ∧ RowInv K L transpose ρ v₂ i fl₂ s₀₂ 0 b)
    (relct_wp (relct_noMem rfl) fun a b hab => ⟨init hp₁ a hab.1, init hp₂ b hab.2⟩) ?_
  exact RelCT.mono (relct_loop_ne (N := K.k) (by kdecide) fun j hj =>
    relct_wp (rowBody_ct hT hp₁ hp₂ hj) fun a b hab => ⟨rowBody_ok hp₁ hj hab.1, rowBody_ok hp₂ hj hab.2⟩)
    (fun _ _ h => h) fun _ _ _ => trivial

end

/-! ## `dot` -/

section
variable {K : KemLay} (hK : K.WF) {L : Lay} {a₁ v₁ a₂ v₂ : Nat → Poly} {x y : State} (hc₁ : Ctx L x) (hc₂ : Ctx L y)
    (ha₁ : ∀ j < K.k, PolyIs x.mem (L.A 0 (oPoly j)) (a₁ j))
    (hv₁ : ∀ j < K.k, PolyIs x.mem (L.A 0 (oPoly (K.k + j))) (v₁ j))
    (ha₂ : ∀ j < K.k, PolyIs y.mem (L.A 0 (oPoly j)) (a₂ j))
    (hv₂ : ∀ j < K.k, PolyIs y.mem (L.A 0 (oPoly (K.k + j))) (v₂ j))
include hK hc₁ hc₂ ha₁ hv₁ ha₂ hv₂

theorem dotBody_ct {j : Nat} (hj : j < K.k) :
    RelCT isa (fun a b => DotInv K L a₁ v₁ x j a ∧ DotInv K L a₂ v₂ y j b) K.dotBody fun a b =>
      (DotInv K L a₁ v₁ x (j + 1) a ∧ a.z = decide (j + 1 = K.k)) ∧
      (DotInv K L a₂ v₂ y (j + 1) b ∧ b.z = decide (j + 1 = K.k)) := by
  refine relct_wp (RelCT.pointwise fun u w ⟨hu, hw⟩ => ?_) fun a b hab =>
    ⟨dotBody_ok hK hc₁ ha₁ hv₁ hj hab.1, dotBody_ok hK hc₂ ha₂ hv₂ hj hab.2⟩
  refine RelCT.seq (R := fun (a b : State) =>
      (Only u a ∧ a.gpr .r0 = L.ptr 0 + BitVec.ofNat 32 K.oAcc ∧ a.gpr .r1 = L.ptr 0 + BitVec.ofNat 32 (oPoly j) ∧
        a.gpr .r2 = L.ptr 0 + BitVec.ofNat 32 (oPoly (K.k + j)) ∧ a.gpr .r3 = L.ptr 0 + BitVec.ofNat 32 K.oNtt) ∧
      (Only w b ∧ b.gpr .r0 = L.ptr 0 + BitVec.ofNat 32 K.oAcc ∧ b.gpr .r1 = L.ptr 0 + BitVec.ofNat 32 (oPoly j) ∧
        b.gpr .r2 = L.ptr 0 + BitVec.ofNat 32 (oPoly (K.k + j)) ∧ b.gpr .r3 = L.ptr 0 + BitVec.ofNat 32 K.oNtt))
    (relct_wp (relct_noMem rfl) fun a b hab => ⟨by rw [hab.1]; exact dot1_ok hK hc₁ hj hu,
      by rw [hab.2]; exact dot1_ok hK hc₂ hj hw⟩) ?_
  refine RelCT.seq (R := fun (a b : State) => DC K L a₁ v₁ x j a ∧ DC K L a₂ v₂ y j b)
    (relct_wp (RelCT.callT mulT (regs4 fun a b hab => ⟨by rw [hab.1.2.1, hab.2.2.1], by rw [hab.1.2.2.1, hab.2.2.2.1],
      by rw [hab.1.2.2.2.1, hab.2.2.2.2.1], by rw [hab.1.2.2.2.2, hab.2.2.2.2.2]⟩))
      fun a b ⟨⟨o₁, m0, m1, m2, m3⟩, ⟨o₂, n0, n1, n2, n3⟩⟩ =>
        ⟨dot2_ok hK hc₁ ha₁ hv₁ hj hu o₁ m0 m1 m2 m3, dot2_ok hK hc₂ ha₂ hv₂ hj hw o₂ n0 n1 n2 n3⟩) ?_
  exact relct_noMem rfl

theorem dot_ct (hT : K.CallsOk) : RelCT isa (fun a b => a = x ∧ b = y) K.dot fun _ _ => True := by
  let Z : State → State → Prop := fun s₀ s₁ => Kept (L.RL [(0, K.oAcc, 1024)]) s₀ s₁ ∧ PolyIs s₁.mem (L.A 0 K.oAcc) zero
  refine RelCT.seq (R := fun a b => Z x a ∧ Z y b) (relct_wp (hT.zeroT.relct (fun a b hab r hr => by
      rw [List.mem_singleton] at hr; subst hr; rw [hab.1, hab.2, hc₁.r7, hc₂.r7]))
    fun a b hab => ⟨by rw [hab.1]; exact zeroPoly_ok hc₁ (by kdecide) (by kenc),
      by rw [hab.2]; exact zeroPoly_ok hc₂ (by kdecide) (by kenc)⟩) ?_
  have init : ∀ {a v : Nat → Poly} {s₀ : State}, Ctx L s₀ → ∀ s₁, Z s₀ s₁ →
      WP isa (.block [.mov .r10 (.imm 0)]) s₁ (DotInv K L a v s₀ 0) :=
    fun {a v s₀} hc s₁ ⟨k₁, z₁⟩ => WP.mono (movc_ok .r10 (N := 0) (by decide)) fun s₂ ⟨k₂, g₂, m₂⟩ =>
      ⟨((k₁.x _).subL hc (by kdecide)).trans (k₂.mono (fun _ h => absurd h List.not_mem_nil)), g₂,
        by rw [m₂]; exact z₁⟩
  refine RelCT.seq (R := fun a b => DotInv K L a₁ v₁ x 0 a ∧ DotInv K L a₂ v₂ y 0 b)
    (relct_wp (relct_noMem rfl) fun a b hab => ⟨init hc₁ a hab.1, init hc₂ b hab.2⟩) ?_
  exact RelCT.mono (relct_loop_ne (N := K.k) (by kdecide) fun j hj =>
      dotBody_ct hK hc₁ hc₂ ha₁ hv₁ ha₂ hv₂ hj)
    (fun _ _ h => h) fun _ _ _ => trivial

end

end VG.Proof.MlKem.Arm

end

/-!
# ML-KEM on 32-bit ARM: K-PKE.Encrypt in constant time

Two runs of `encrypt` on the same buffers (`EncPre` of the same layout and
`EB`) whose encapsulation keys have the same `ρ` leak the same trace
(`encrypt_ct`): the blocks access no memory or only memory through the
pointers, the calls take the same pointers in both runs, and the rows'
`SampleNTT`s take the same seeds (`rowSum_ct`). What each run is at each point
comes from its correctness (`Encrypt.lean`).
-/

@[expose] public section

namespace VG.Proof.MlKem.Arm.Enc

open VG VG.Arm VG.Impl.MlKem.Arm
open VG.Spec.MlKem
open VG.Spec.Sha3 (bytesAt)
open VG.Proof.MlKem.Arm.Sample (taint_block relct_wp)

theorem atShifts_noMem (d b c : Reg) : ∀ ts, (atShifts d b c ts).all noMem = true
  | [] => rfl
  | _ :: ts => by
    rw [atShifts, List.all_cons, List.all_map]
    exact List.all_eq_true.mpr fun _ _ => rfl

/-! ## Decoding `t̂` -/

theorem decT1_ok {K : KemLay} {L : Lay} {i o : Nat} {x s : State} (hc : Ctx L x)
    (g4 : x.gpr .r4 = L.ptr i + BitVec.ofNat 32 o) {j : Nat} (hj : j < 4) (h : DecInv K L i o x j s) :
    WP isa (.block (at384 .r0 .r4 .r9 ++ slotAt .r1 .r9 (oPoly 0))) s fun s₁ =>
      s₁.gpr .r0 = L.ptr i + BitVec.ofNat 32 (o + 384 * j) ∧ s₁.gpr .r1 = L.ptr 0 + BitVec.ofNat 32 (oPoly j) := by
  have hc' := h.kx.ctx (by decide) hc
  have g4' : s.gpr .r4 = L.ptr i + BitVec.ofNat 32 o := by
    rw [h.kx.cs .r4 (by decide) (by decide) (by decide), g4]
  refine WP.mono (decTArgs_ok hc'.r7 g4' h.r9) fun s₁ ⟨_, a0, a1⟩ => ⟨?_, ?_⟩
  · rw [a0, at384_eq _ (by omega_using [hj]), ptr_add_add32]
  · rw [a1, slot_eq _ (by offs), show 2048 + 1024 * 0 + 1024 * j = 2048 + 1024 * j by omega_using []]

theorem decT_ctG {K : KemLay} (hK : K.WF) {L : Lay} {i o : Nat} {x y : State} (hcx : Ctx L x) (hcy : Ctx L y)
    (g4x : x.gpr .r4 = L.ptr i + BitVec.ofNat 32 o) (g4y : y.gpr .r4 = L.ptr i + BitVec.ofNat 32 o)
    (hs : sepAll L.sizes (i, o, 384 * K.k) [(0, 2048, 1024 * K.k)] = true) (hrx : L.buf i ∈ x.rd ++ x.wr)
    (hry : L.buf i ∈ y.rd ++ y.wr) {j : Nat} (hj : j < K.k) :
    RelCT isa (fun a₁ a₂ => DecInv K L i o x j a₁ ∧ DecInv K L i o y j a₂) K.decTBody fun a₁ a₂ =>
      (DecInv K L i o x (j + 1) a₁ ∧ a₁.z = decide (j + 1 = K.k)) ∧
      (DecInv K L i o y (j + 1) a₂ ∧ a₂.z = decide (j + 1 = K.k)) := by
  have hj4 : j < 4 := by have := hK.k4; omega_using [hj, this]
  refine relct_wp (RelCT.pointwise fun u w ⟨hu, hw⟩ => ?_) fun a₁ a₂ hab =>
    ⟨decT_step hK hcx g4x hs hrx hj hab.1, decT_step hK hcy g4y hs hry hj hab.2⟩
  refine RelCT.seq (R := fun (a₁ a₂ : State) =>
      (a₁.gpr .r0 = L.ptr i + BitVec.ofNat 32 (o + 384 * j) ∧ a₁.gpr .r1 = L.ptr 0 + BitVec.ofNat 32 (oPoly j)) ∧
      (a₂.gpr .r0 = L.ptr i + BitVec.ofNat 32 (o + 384 * j) ∧ a₂.gpr .r1 = L.ptr 0 + BitVec.ofNat 32 (oPoly j)))
    (relct_wp (relct_noMem rfl) fun a₁ a₂ hab => ⟨by rw [hab.1]; exact decT1_ok hcx g4x hj4 hu,
      by rw [hab.2]; exact decT1_ok hcy g4y hj4 hw⟩) ?_
  exact RelCT.seq (R := fun _ _ => True)
    (RelCT.callT decode12T (regs2 fun a₁ a₂ hab => ⟨by rw [hab.1.1, hab.2.1], by rw [hab.1.2, hab.2.2]⟩))
    (relct_noMem rfl)

section
variable {K : KemLay} {L : Lay} {b : EB} {s₀₁ s₀₂ : State} (hp₁ : EncPre K L b s₀₁) (hp₂ : EncPre K L b s₀₂)
include hp₁ hp₂

theorem decT_ct {x y : State} (ex : EA K L s₀₁ x) (ey : EA K L s₀₂ y) {j : Nat} (hj : j < K.k) :
    RelCT isa (fun a₁ a₂ => DecInv K L b.iE b.oE x j a₁ ∧ DecInv K L b.iE b.oE y j a₂) K.decTBody fun a b' =>
      (DecInv K L b.iE b.oE x (j + 1) a ∧ a.z = decide (j + 1 = K.k)) ∧
      (DecInv K L b.iE b.oE y (j + 1) b' ∧ b'.z = decide (j + 1 = K.k)) := by
  obtain ⟨hcx, g4x, hsx, hrx⟩ := dec_pre hp₁ ex
  obtain ⟨hcy, g4y, -, hry⟩ := dec_pre hp₂ ey
  exact decT_ctG hp₁.wf hcx hcy g4x g4y hsx hrx hry hj

/-! ## The rows of `u` -/

theorem encRow_ct (hρ : ρE K L b s₀₁ = ρE K L b s₀₂) {i : Nat} (hi : i < K.k) :
    RelCT isa (fun a b' => ERow K L b s₀₁ i a ∧ ERow K L b s₀₂ i b') K.encRowBody fun a b' =>
      (ERow K L b s₀₁ (i + 1) a ∧ a.z = decide (i + 1 = K.k)) ∧
      (ERow K L b s₀₂ (i + 1) b' ∧ b'.z = decide (i + 1 = K.k)) := by
  refine relct_wp (RelCT.pointwise fun u w ⟨hu, hw⟩ => ?_) fun a b' hab =>
    ⟨encRow_step hp₁ hi hab.1, encRow_step hp₂ hi hab.2⟩
  have pw : RowPre K L (ρE K L b s₀₁) (VG.Proof.MlKem.encY (rB L s₀₂)) i (okE K L b s₀₂ i) w := by
    have := hw.rowPre hp₂ hi; rwa [← hρ] at this
  -- `RowSum`
  refine RelCT.seq (R := fun (a b' : State) =>
      RowInv K L true (ρE K L b s₀₁) (VG.Proof.MlKem.encY (rB L s₀₁)) i (okE K L b s₀₁ i) u K.k a ∧
      RowInv K L true (ρE K L b s₀₂) (VG.Proof.MlKem.encY (rB L s₀₂)) i (okE K L b s₀₂ i) w K.k b')
    (relct_wp (rowSum_ct hp₁.calls (hu.rowPre hp₁ hi) pw) fun a b' hab =>
      ⟨by rw [hab.1]; exact rowSum_ok (hu.rowPre hp₁ hi), by rw [hab.2]; exact rowSum_ok (hw.rowPre hp₂ hi)⟩) ?_
  -- `NTT⁻¹`
  refine RelCT.seq (R := fun (a b' : State) =>
      (RB K L b s₀₁ i u (VG.Proof.MlKem.KPke.dotK (fun j => aE K L b s₀₁ j i) (VG.Proof.MlKem.encY (rB L s₀₁)) K.k) a ∧
        a.gpr .r0 = L.ptr 0 + BitVec.ofNat 32 K.oAcc ∧ a.gpr .r1 = L.ptr 0 + BitVec.ofNat 32 K.oNtt) ∧
      (RB K L b s₀₂ i w (VG.Proof.MlKem.KPke.dotK (fun j => aE K L b s₀₂ j i) (VG.Proof.MlKem.encY (rB L s₀₂)) K.k) b' ∧
        b'.gpr .r0 = L.ptr 0 + BitVec.ofNat 32 K.oAcc ∧ b'.gpr .r1 = L.ptr 0 + BitVec.ofNat 32 K.oNtt))
    (relct_wp (relct_noMem rfl) fun a b' hab => ⟨er2_ok hp₁ hu hab.1, er2_ok hp₂ hw hab.2⟩) ?_
  refine RelCT.seq (R := fun (a b' : State) =>
      RB K L b s₀₁ i u (nttInv (VG.Proof.MlKem.KPke.dotK (fun j => aE K L b s₀₁ j i) (VG.Proof.MlKem.encY (rB L s₀₁)) K.k)) a ∧
      RB K L b s₀₂ i w (nttInv (VG.Proof.MlKem.KPke.dotK (fun j => aE K L b s₀₂ j i) (VG.Proof.MlKem.encY (rB L s₀₂)) K.k)) b')
    (relct_wp (RelCT.callT nttInvT (regs2 fun a b' hab => ⟨by rw [hab.1.2.1, hab.2.2.1], by rw [hab.1.2.2, hab.2.2.2]⟩))
      fun a b' hab => ⟨er3_ok hp₁ hu hab.1.1 hab.1.2.1 hab.1.2.2, er3_ok hp₂ hw hab.2.1 hab.2.2.1 hab.2.2.2⟩) ?_
  -- `+ e₁[i]`
  refine RelCT.seq (R := fun (a b' : State) =>
      (RB K L b s₀₁ i u (nttInv (VG.Proof.MlKem.KPke.dotK (fun j => aE K L b s₀₁ j i) (VG.Proof.MlKem.encY (rB L s₀₁)) K.k)) a ∧
        a.gpr .r0 = L.ptr 0 + BitVec.ofNat 32 K.oAcc ∧
        a.gpr .r1 = L.ptr 0 + BitVec.ofNat 32 (oPoly (K.k + (K.k + i)))) ∧
      (RB K L b s₀₂ i w (nttInv (VG.Proof.MlKem.KPke.dotK (fun j => aE K L b s₀₂ j i) (VG.Proof.MlKem.encY (rB L s₀₂)) K.k)) b' ∧
        b'.gpr .r0 = L.ptr 0 + BitVec.ofNat 32 K.oAcc ∧
        b'.gpr .r1 = L.ptr 0 + BitVec.ofNat 32 (oPoly (K.k + (K.k + i)))))
    (relct_wp (relct_noMem rfl) fun a b' hab => ⟨er4_ok hp₁ hi hu hab.1, er4_ok hp₂ hi hw hab.2⟩) ?_
  refine RelCT.seq (R := fun (a b' : State) =>
      RB K L b s₀₁ i u (VG.Proof.MlKem.KPke.encU K.p (aE K L b s₀₁) (rB L s₀₁) i) a ∧
      RB K L b s₀₂ i w (VG.Proof.MlKem.KPke.encU K.p (aE K L b s₀₂) (rB L s₀₂) i) b')
    (relct_wp (RelCT.callT addT (regs2 fun a b' hab => ⟨by rw [hab.1.2.1, hab.2.2.1], by rw [hab.1.2.2, hab.2.2.2]⟩))
      fun a b' hab => ⟨er5_ok hp₁ hi hu hab.1.1 hab.1.2.1 hab.1.2.2, er5_ok hp₂ hi hw hab.2.1 hab.2.2.1 hab.2.2.2⟩) ?_
  -- its encoding
  refine RelCT.seq (R := fun (a b' : State) =>
      (RB K L b s₀₁ i u (VG.Proof.MlKem.KPke.encU K.p (aE K L b s₀₁) (rB L s₀₁) i) a ∧
        a.gpr .r0 = L.ptr 0 + BitVec.ofNat 32 K.oAcc ∧ a.gpr .r1 = BitVec.ofNat 32 K.du ∧
        a.gpr .r2 = L.ptr b.iC + BitVec.ofNat 32 (b.oC + K.uLen * i) ∧ a.gpr .r3 = BitVec.ofNat 32 (32 * K.du)) ∧
      (RB K L b s₀₂ i w (VG.Proof.MlKem.KPke.encU K.p (aE K L b s₀₂) (rB L s₀₂) i) b' ∧
        b'.gpr .r0 = L.ptr 0 + BitVec.ofNat 32 K.oAcc ∧ b'.gpr .r1 = BitVec.ofNat 32 K.du ∧
        b'.gpr .r2 = L.ptr b.iC + BitVec.ofNat 32 (b.oC + K.uLen * i) ∧ b'.gpr .r3 = BitVec.ofNat 32 (32 * K.du)))
    (relct_wp (relct_noMem (by rw [List.all_append, List.all_append, KemLay.atU, atShifts_noMem]; rfl)) fun a b' hab => ⟨er6_ok hp₁ hu hab.1, er6_ok hp₂ hw hab.2⟩) ?_
  exact RelCT.seq (R := fun _ _ => True)
    (RelCT.callT hp₁.calls.cuT (regs4 fun a b' hab => ⟨by rw [hab.1.2.1, hab.2.2.1],
      by rw [hab.1.2.2.1, hab.2.2.2.1], by rw [hab.1.2.2.2.1, hab.2.2.2.2.1], by rw [hab.1.2.2.2.2, hab.2.2.2.2.2]⟩))
    (relct_noMem rfl)

/-! ## `v` -/

theorem v_ct {x y : State} (hx : VEnv K L b s₀₁ x) (hy : VEnv K L b s₀₂ y) :
    RelCT isa (fun a b' => a = x ∧ b' = y)
      (.seq K.dot <|
      .seq (.block [ptrTo .r0 .r7 K.oAcc, ptrTo .r1 .r7 K.oNtt]) <|
      .seq callNttInv <|
      .seq (.block [ptrTo .r0 .r7 K.oAcc, ptrTo .r1 .r7 (oPoly (3 * K.k))]) <|
      .seq callAdd <|
      .seq (.block [ptrTo .r0 .r7 K.oAcc, ptrTo .r1 .r7 (oPoly (3 * K.k + 1))]) <|
      .seq callAdd <|
      .seq (.block [ptrTo .r0 .r7 K.oAcc, .mov .r1 (.imm (BitVec.ofNat 32 K.dv)), ptrTo .r2 .r8 (K.uLen * K.k),
        .mov .r3 (.imm (BitVec.ofNat 32 K.vLen))]) K.callCU)
      fun _ _ => True := by
  have hK := hp₁.wf
  have hcx := hx.kx.ctx (by decide) hp₁.ctx
  have hcy := hy.kx.ctx (by decide) hp₂.ctx
  have va : ∀ {s₀ s : State}, VEnv K L b s₀ s → ∀ j < K.k,
      PolyIs s.mem (L.A 0 (oPoly j)) (VG.Proof.MlKem.ekT (ekB K L b s₀) j) := fun h j hj => by
    have := h.d.v j (by omega_using [hj]); simp only [hj, ↓reduceIte] at this; exact this
  have vv : ∀ {s₀ s : State}, VEnv K L b s₀ s → ∀ j < K.k,
      PolyIs s.mem (L.A 0 (oPoly (K.k + j))) (VG.Proof.MlKem.encY (rB L s₀) j) := fun h j hj => by
    have := h.d.v (K.k + j) (by omega_using [hj])
    have e : ¬ (K.k + j < K.k) := by omega_using []
    simp only [e, ↓reduceIte, show K.k + j - K.k = j by omega_using []] at this
    exact this
  -- `dot`
  refine RelCT.seq (R := fun (a b' : State) =>
      (VEnv K L b s₀₁ a ∧ PolyIs a.mem (L.A 0 K.oAcc) (VG.Proof.MlKem.KPke.dotK (VG.Proof.MlKem.ekT (ekB K L b s₀₁)) (VG.Proof.MlKem.encY (rB L s₀₁)) K.k)) ∧
      (VEnv K L b s₀₂ b' ∧ PolyIs b'.mem (L.A 0 K.oAcc) (VG.Proof.MlKem.KPke.dotK (VG.Proof.MlKem.ekT (ekB K L b s₀₂)) (VG.Proof.MlKem.encY (rB L s₀₂)) K.k)))
    (relct_wp (dot_ct hK hcx hcy (va hx) (vv hx) (va hy) (vv hy) hp₁.calls) fun a b' hab =>
      ⟨by rw [hab.1]; exact ev1_ok hp₁ hx, by rw [hab.2]; exact ev1_ok hp₂ hy⟩) ?_
  -- `NTT⁻¹`
  refine RelCT.seq (R := fun (a b' : State) =>
      ((VEnv K L b s₀₁ a ∧ PolyIs a.mem (L.A 0 K.oAcc) (VG.Proof.MlKem.KPke.dotK (VG.Proof.MlKem.ekT (ekB K L b s₀₁)) (VG.Proof.MlKem.encY (rB L s₀₁)) K.k)) ∧
        a.gpr .r0 = L.ptr 0 + BitVec.ofNat 32 K.oAcc ∧ a.gpr .r1 = L.ptr 0 + BitVec.ofNat 32 K.oNtt) ∧
      ((VEnv K L b s₀₂ b' ∧ PolyIs b'.mem (L.A 0 K.oAcc) (VG.Proof.MlKem.KPke.dotK (VG.Proof.MlKem.ekT (ekB K L b s₀₂)) (VG.Proof.MlKem.encY (rB L s₀₂)) K.k)) ∧
        b'.gpr .r0 = L.ptr 0 + BitVec.ofNat 32 K.oAcc ∧ b'.gpr .r1 = L.ptr 0 + BitVec.ofNat 32 K.oNtt))
    (relct_wp (relct_noMem rfl) fun a b' hab =>
      ⟨evArgs_ok hp₁ hab.1.1 hab.1.2 (by kenc), evArgs_ok hp₂ hab.2.1 hab.2.2 (by kenc)⟩) ?_
  refine RelCT.seq (R := fun (a b' : State) =>
      (VEnv K L b s₀₁ a ∧ PolyIs a.mem (L.A 0 K.oAcc) (nttInv (VG.Proof.MlKem.KPke.dotK (VG.Proof.MlKem.ekT (ekB K L b s₀₁)) (VG.Proof.MlKem.encY (rB L s₀₁)) K.k))) ∧
      (VEnv K L b s₀₂ b' ∧ PolyIs b'.mem (L.A 0 K.oAcc) (nttInv (VG.Proof.MlKem.KPke.dotK (VG.Proof.MlKem.ekT (ekB K L b s₀₂)) (VG.Proof.MlKem.encY (rB L s₀₂)) K.k))))
    (relct_wp (RelCT.callT nttInvT (regs2 fun a b' hab => ⟨by rw [hab.1.2.1, hab.2.2.1], by rw [hab.1.2.2, hab.2.2.2]⟩))
      fun a b' hab => ⟨ev3_ok hp₁ hab.1.1 hab.1.2.1 hab.1.2.2, ev3_ok hp₂ hab.2.1 hab.2.2.1 hab.2.2.2⟩) ?_
  -- `+ e₂`
  refine RelCT.seq (R := fun (a b' : State) =>
      ((VEnv K L b s₀₁ a ∧ PolyIs a.mem (L.A 0 K.oAcc) (nttInv (VG.Proof.MlKem.KPke.dotK (VG.Proof.MlKem.ekT (ekB K L b s₀₁)) (VG.Proof.MlKem.encY (rB L s₀₁)) K.k))) ∧
        a.gpr .r0 = L.ptr 0 + BitVec.ofNat 32 K.oAcc ∧ a.gpr .r1 = L.ptr 0 + BitVec.ofNat 32 (oPoly (3 * K.k))) ∧
      ((VEnv K L b s₀₂ b' ∧ PolyIs b'.mem (L.A 0 K.oAcc) (nttInv (VG.Proof.MlKem.KPke.dotK (VG.Proof.MlKem.ekT (ekB K L b s₀₂)) (VG.Proof.MlKem.encY (rB L s₀₂)) K.k))) ∧
        b'.gpr .r0 = L.ptr 0 + BitVec.ofNat 32 K.oAcc ∧ b'.gpr .r1 = L.ptr 0 + BitVec.ofNat 32 (oPoly (3 * K.k))))
    (relct_wp (relct_noMem rfl) fun a b' hab =>
      ⟨evArgs_ok hp₁ hab.1.1 hab.1.2 (by kenc), evArgs_ok hp₂ hab.2.1 hab.2.2 (by kenc)⟩) ?_
  have e₂ : ∀ {s₀ s : State}, VEnv K L b s₀ s →
      PolyIs s.mem (L.A 0 (oPoly (3 * K.k))) (VG.Proof.MlKem.cbd (rB L s₀) (2 * K.k)) := fun h => by
    have := h.d.e (2 * K.k) (by omega_using []) (by omega_using [])
    rwa [show K.k + 2 * K.k = 3 * K.k by omega_using []] at this
  refine RelCT.seq (R := fun (a b' : State) =>
      (VEnv K L b s₀₁ a ∧ PolyIs a.mem (L.A 0 K.oAcc)
        (add (nttInv (VG.Proof.MlKem.KPke.dotK (VG.Proof.MlKem.ekT (ekB K L b s₀₁)) (VG.Proof.MlKem.encY (rB L s₀₁)) K.k)) (VG.Proof.MlKem.cbd (rB L s₀₁) (2 * K.k)))) ∧
      (VEnv K L b s₀₂ b' ∧ PolyIs b'.mem (L.A 0 K.oAcc)
        (add (nttInv (VG.Proof.MlKem.KPke.dotK (VG.Proof.MlKem.ekT (ekB K L b s₀₂)) (VG.Proof.MlKem.encY (rB L s₀₂)) K.k)) (VG.Proof.MlKem.cbd (rB L s₀₂) (2 * K.k)))))
    (relct_wp (RelCT.callT addT (regs2 fun a b' hab => ⟨by rw [hab.1.2.1, hab.2.2.1], by rw [hab.1.2.2, hab.2.2.2]⟩))
      fun a b' hab => ⟨evAdd_ok hp₁ (.inl rfl) hab.1.1 (e₂ hab.1.1.1) hab.1.2.1 hab.1.2.2,
        evAdd_ok hp₂ (.inl rfl) hab.2.1 (e₂ hab.2.1.1) hab.2.2.1 hab.2.2.2⟩) ?_
  -- `+ μ`
  refine RelCT.seq (R := fun (a b' : State) =>
      ((VEnv K L b s₀₁ a ∧ PolyIs a.mem (L.A 0 K.oAcc)
        (add (nttInv (VG.Proof.MlKem.KPke.dotK (VG.Proof.MlKem.ekT (ekB K L b s₀₁)) (VG.Proof.MlKem.encY (rB L s₀₁)) K.k)) (VG.Proof.MlKem.cbd (rB L s₀₁) (2 * K.k)))) ∧
        a.gpr .r0 = L.ptr 0 + BitVec.ofNat 32 K.oAcc ∧ a.gpr .r1 = L.ptr 0 + BitVec.ofNat 32 (oPoly (3 * K.k + 1))) ∧
      ((VEnv K L b s₀₂ b' ∧ PolyIs b'.mem (L.A 0 K.oAcc)
        (add (nttInv (VG.Proof.MlKem.KPke.dotK (VG.Proof.MlKem.ekT (ekB K L b s₀₂)) (VG.Proof.MlKem.encY (rB L s₀₂)) K.k)) (VG.Proof.MlKem.cbd (rB L s₀₂) (2 * K.k)))) ∧
        b'.gpr .r0 = L.ptr 0 + BitVec.ofNat 32 K.oAcc ∧ b'.gpr .r1 = L.ptr 0 + BitVec.ofNat 32 (oPoly (3 * K.k + 1))))
    (relct_wp (relct_noMem rfl) fun a b' hab =>
      ⟨evArgs_ok hp₁ hab.1.1 hab.1.2 (by kenc), evArgs_ok hp₂ hab.2.1 hab.2.2 (by kenc)⟩) ?_
  refine RelCT.seq (R := fun (a b' : State) =>
      (VEnv K L b s₀₁ a ∧ PolyIs a.mem (L.A 0 K.oAcc)
        (VG.Proof.MlKem.KPke.encV K.p (ekB K L b s₀₁) (mB L b s₀₁) (rB L s₀₁))) ∧
      (VEnv K L b s₀₂ b' ∧ PolyIs b'.mem (L.A 0 K.oAcc)
        (VG.Proof.MlKem.KPke.encV K.p (ekB K L b s₀₂) (mB L b s₀₂) (rB L s₀₂))))
    (relct_wp (RelCT.callT addT (regs2 fun a b' hab => ⟨by rw [hab.1.2.1, hab.2.2.1], by rw [hab.1.2.2, hab.2.2.2]⟩))
      fun a b' hab => ⟨evAdd_ok hp₁ (.inr rfl) hab.1.1 hab.1.1.1.d.mu hab.1.2.1 hab.1.2.2,
        evAdd_ok hp₂ (.inr rfl) hab.2.1 hab.2.1.1.d.mu hab.2.2.1 hab.2.2.2⟩) ?_
  -- its encoding
  refine RelCT.seq (R := fun (a b' : State) =>
      (a.gpr .r0 = L.ptr 0 + BitVec.ofNat 32 K.oAcc ∧ a.gpr .r1 = BitVec.ofNat 32 K.dv ∧
        a.gpr .r2 = L.ptr b.iC + BitVec.ofNat 32 (b.oC + K.uLen * K.k) ∧ a.gpr .r3 = BitVec.ofNat 32 (32 * K.dv)) ∧
      (b'.gpr .r0 = L.ptr 0 + BitVec.ofNat 32 K.oAcc ∧ b'.gpr .r1 = BitVec.ofNat 32 K.dv ∧
        b'.gpr .r2 = L.ptr b.iC + BitVec.ofNat 32 (b.oC + K.uLen * K.k) ∧ b'.gpr .r3 = BitVec.ofNat 32 (32 * K.dv)))
    (relct_wp (relct_noMem rfl) fun a b' hab =>
      ⟨WP.mono (ev8_ok hp₁ hab.1) fun _ h => h.2, WP.mono (ev8_ok hp₂ hab.2) fun _ h => h.2⟩) ?_
  exact RelCT.callT hp₁.calls.cuT (regs4 fun a b' hab => ⟨by rw [hab.1.1, hab.2.1], by rw [hab.1.2.1, hab.2.2.1],
    by rw [hab.1.2.2.1, hab.2.2.2.1], by rw [hab.1.2.2.2, hab.2.2.2.2]⟩)

/-! ## The whole of K-PKE.Encrypt -/

theorem encrypt_ct (hρ : ρE K L b s₀₁ = ρE K L b s₀₂) :
    RelCT isa (fun a c => a = s₀₁ ∧ c = s₀₂) K.encrypt fun _ _ => True := by
  have hK := hp₁.wf
  -- `ρ`
  refine RelCT.seq (R := fun (a c : State) =>
      (EA K L s₀₁ a ∧ Frame (L.RL [(0, oSeed, 32)]) s₀₁.mem a.mem ∧ bytesAt a.mem (L.A 0 oSeed) 32 = ρE K L b s₀₁) ∧
      (EA K L s₀₂ c ∧ Frame (L.RL [(0, oSeed, 32)]) s₀₂.mem c.mem ∧ bytesAt c.mem (L.A 0 oSeed) 32 = ρE K L b s₀₂))
    (relct_wp (hp₁.calls.encSeedT.relct (fun a c hac r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · rw [hac.1, hac.2, hp₁.r4, hp₂.r4]
        · rw [hac.1, hac.2, hp₁.ctx.r7, hp₂.ctx.r7]))
      fun a c hac => ⟨by rw [hac.1]; exact enc1_ok hp₁, by rw [hac.2]; exact enc1_ok hp₂⟩) ?_
  refine RelCT.pointwise fun x y ⟨⟨ex, _, ρx⟩, ⟨ey, _, ρy⟩⟩ => ?_
  -- `t̂`
  refine RelCT.seq (R := fun (a c : State) => DecInv K L b.iE b.oE x 0 a ∧ DecInv K L b.iE b.oE y 0 c)
    (relct_wp (relct_noMem rfl) fun a c hac => ⟨by rw [hac.1]; exact decT_init, by rw [hac.2]; exact decT_init⟩) ?_
  refine RelCT.seq (R := fun (a c : State) => DecInv K L b.iE b.oE x K.k a ∧ DecInv K L b.iE b.oE y K.k c)
    (relct_loop_ne (N := K.k) hK.k1 fun j hj => decT_ct hp₁ hp₂ ex ey hj) ?_
  -- `ŷ`
  refine RelCT.seq (R := fun (a c : State) =>
      (EA K L s₀₁ a ∧ bytesAt a.mem (L.A 0 oSeed) 32 = ρE K L b s₀₁ ∧
        (∀ k < K.k, PolyIs a.mem (L.A 0 (oPoly k)) (VG.Proof.MlKem.ekT (ekB K L b s₀₁) k)) ∧
        ∀ j < K.k, PolyIs a.mem (L.A 0 (oPoly (K.k + j))) (VG.Proof.MlKem.encY (rB L s₀₁) j)) ∧
      (EA K L s₀₂ c ∧ bytesAt c.mem (L.A 0 oSeed) 32 = ρE K L b s₀₂ ∧
        (∀ k < K.k, PolyIs c.mem (L.A 0 (oPoly k)) (VG.Proof.MlKem.ekT (ekB K L b s₀₂) k)) ∧
        ∀ j < K.k, PolyIs c.mem (L.A 0 (oPoly (K.k + j))) (VG.Proof.MlKem.encY (rB L s₀₂) j)))
    (relct_wp (RelCT.pointwise fun a c hac =>
      prfLoop_ct hK (L := L) true (N₀ := 0) (N₁ := K.k) hK.k1 (by omega_using [])
        (EA.ctx hp₁ (enc2_ok hp₁ ex ρx hac.1).1) (EA.ctx hp₂ (enc2_ok hp₂ ey ρy hac.2).1) rfl rfl)
      fun a c hac =>
        ⟨let ⟨e, ρ', t⟩ := enc2_ok hp₁ ex ρx hac.1; enc3_ok hp₁ e ρ' t,
          let ⟨e, ρ', t⟩ := enc2_ok hp₂ ey ρy hac.2; enc3_ok hp₂ e ρ' t⟩) ?_
  -- `e₁` and `e₂`
  refine RelCT.seq (R := fun (a c : State) =>
      (EA K L s₀₁ a ∧ bytesAt a.mem (L.A 0 oSeed) 32 = ρE K L b s₀₁ ∧
        (∀ k < 2 * K.k, PolyIs a.mem (L.A 0 (oPoly k)) (if k < K.k then VG.Proof.MlKem.ekT (ekB K L b s₀₁) k
          else VG.Proof.MlKem.encY (rB L s₀₁) (k - K.k))) ∧
        ∀ N, K.k ≤ N → N < 2 * K.k + 1 →
          PolyIs a.mem (L.A 0 (oPoly (K.k + N))) (VG.Proof.MlKem.cbd (rB L s₀₁) N)) ∧
      (EA K L s₀₂ c ∧ bytesAt c.mem (L.A 0 oSeed) 32 = ρE K L b s₀₂ ∧
        (∀ k < 2 * K.k, PolyIs c.mem (L.A 0 (oPoly k)) (if k < K.k then VG.Proof.MlKem.ekT (ekB K L b s₀₂) k
          else VG.Proof.MlKem.encY (rB L s₀₂) (k - K.k))) ∧
        ∀ N, K.k ≤ N → N < 2 * K.k + 1 →
          PolyIs c.mem (L.A 0 (oPoly (K.k + N))) (VG.Proof.MlKem.cbd (rB L s₀₂) N)))
    (relct_wp (RelCT.pointwise fun a c hac =>
      prfLoop_ct hK (L := L) false (N₀ := K.k) (N₁ := 2 * K.k + 1) (by omega_using []) (by omega_using [])
        (EA.ctx hp₁ hac.1.1) (EA.ctx hp₂ hac.2.1) rfl rfl)
      fun a c hac => ⟨enc4_ok hp₁ hac.1.1 hac.1.2.1 (v_of hac.1.2.2.1 hac.1.2.2.2),
        enc4_ok hp₂ hac.2.1 hac.2.2.1 (v_of hac.2.2.2.1 hac.2.2.2.2)⟩) ?_
  -- `μ`
  refine RelCT.pointwise fun x₄ y₄ ⟨⟨e₄, ρ₄, v₄, E₄⟩, ⟨e₄', ρ₄', v₄', E₄'⟩⟩ => ?_
  refine RelCT.seq (R := fun (a c : State) =>
      ((EA K L s₀₁ a ∧ a.mem = x₄.mem) ∧ a.gpr .r0 = L.ptr b.iM + BitVec.ofNat 32 b.oM ∧
        a.gpr .r1 = BitVec.ofNat 32 (32 * 1) ∧ a.gpr .r2 = BitVec.ofNat 32 1 ∧
        a.gpr .r3 = L.ptr 0 + BitVec.ofNat 32 (oPoly (3 * K.k + 1))) ∧
      ((EA K L s₀₂ c ∧ c.mem = y₄.mem) ∧ c.gpr .r0 = L.ptr b.iM + BitVec.ofNat 32 b.oM ∧
        c.gpr .r1 = BitVec.ofNat 32 (32 * 1) ∧ c.gpr .r2 = BitVec.ofNat 32 1 ∧
        c.gpr .r3 = L.ptr 0 + BitVec.ofNat 32 (oPoly (3 * K.k + 1))))
    (relct_wp (relct_noMem rfl) fun a c hac =>
      ⟨by rw [hac.1]; exact enc5a_ok hp₁ e₄, by rw [hac.2]; exact enc5a_ok hp₂ e₄'⟩) ?_
  refine RelCT.seq (R := fun (a c : State) =>
      (EA K L s₀₁ a ∧ Frame (L.RL [(0, oPoly (3 * K.k + 1), 1024)]) x₄.mem a.mem ∧
        PolyIs a.mem (L.A 0 (oPoly (3 * K.k + 1))) (decodeDecompress 1 (mB L b s₀₁))) ∧
      (EA K L s₀₂ c ∧ Frame (L.RL [(0, oPoly (3 * K.k + 1), 1024)]) y₄.mem c.mem ∧
        PolyIs c.mem (L.A 0 (oPoly (3 * K.k + 1))) (decodeDecompress 1 (mB L b s₀₂))))
    (relct_wp (RelCT.callT decompressT (regs4 fun a c hac => ⟨by rw [hac.1.2.1, hac.2.2.1],
      by rw [hac.1.2.2.1, hac.2.2.2.1], by rw [hac.1.2.2.2.1, hac.2.2.2.2.1], by rw [hac.1.2.2.2.2, hac.2.2.2.2.2]⟩))
      fun a c hac => ⟨enc5b_ok hp₁ e₄ hac.1.1 hac.1.2.1 hac.1.2.2.1 hac.1.2.2.2.1 hac.1.2.2.2.2,
        enc5b_ok hp₂ e₄' hac.2.1 hac.2.2.1 hac.2.2.2.1 hac.2.2.2.2.1 hac.2.2.2.2.2⟩) ?_
  -- the rows of `u`
  refine RelCT.seq (R := fun (a c : State) => ERow K L b s₀₁ 0 a ∧ ERow K L b s₀₂ 0 c)
    (relct_wp (relct_noMem rfl) fun a c hac =>
      ⟨rows_init hp₁ hac.1.1 (data5 hp₁ ρ₄ v₄ E₄ hac.1.2.1 hac.1.2.2),
        rows_init hp₂ hac.2.1 (data5 hp₂ ρ₄' v₄' E₄' hac.2.2.1 hac.2.2.2)⟩) ?_
  refine RelCT.seq (R := fun (a c : State) => ERow K L b s₀₁ K.k a ∧ ERow K L b s₀₂ K.k c)
    (relct_loop_ne (N := K.k) hK.k1 fun i hi => encRow_ct hp₁ hp₂ hρ hi) ?_
  -- `v`
  exact RelCT.pointwise fun x₇ y₇ ⟨h₇, h₇'⟩ => v_ct hp₁ hp₂ h₇.venv h₇'.venv

end

end VG.Proof.MlKem.Arm.Enc
