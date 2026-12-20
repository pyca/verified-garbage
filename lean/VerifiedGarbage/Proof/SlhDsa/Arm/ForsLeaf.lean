module

-- separate module: one lane's thash call and fields, apart from the four leaves so that the parts of FORS's proof build in parallel.

public import VerifiedGarbage.Proof.SlhDsa.Arm.ForsBase
public import VerifiedGarbage.Proof.SlhDsa.Arm.WotsChain
import VerifiedGarbage.Proof.SlhDsa.Lemmas
import VerifiedGarbage.Proof.Framework.Arm.Exec
import VerifiedGarbage.Proof.Framework.Arm.ZeroLoop
import VerifiedGarbage.Proof.Framework.Covers
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega

/-!
# SLH-DSA on ARMv7: `forsSign`, the steps in the lanes

The steps of `forsSign` that write the lanes `A` and call `thash4` on them,
with `Base` kept: a field or a copy in `scratch` (`fieldS_ok`, `fieldRS_ok`,
`copyS_ok`), a call of `thash4` on the lanes `A` (`acall_ok`), and the
setup of the lanes for four private key values (`setup_ok`: the address
`FORS_PRF`, `kp`, 0, the leaf, and `SK.seed` as the message, through
`Wots4.LaneA`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.Arm.Fors

open VG VG.Arm VG.Arm.Steps
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.Arm (Layout thashCall thashArgs)
open VG.Proof.SlhDsa.Arm.Blocks
open VG.Proof.SlhDsa.Arm.VerifyBase
open VG.Proof.SlhDsa.Arm.Wots4 (LaneA la laneR la_sub t4ch T4Args)

variable {p : Params} {σ : State} {S SG : BitVec 32} {KP : Nat} {pk a16 sk : List Byte}

/-! ## Writes of `scratch`, with `Base` -/

section
variable (hP : FP p) (hE : Entry p σ S SG KP pk a16 sk)
include hP hE

/-- `setField r4 d v`. -/
theorem fieldS_ok {u : State} (hb : Base hE u) {d v : Nat} (hd : d + 4 ≤ 4096) (hv : v < 2 ^ 32)
    (hW : WOk p S SG ⟨at' S d, 4⟩) {is : List Instr} {Q : State → Prop}
    (k : ∀ u', Base hE u' → (∀ g, g ≠ .r12 → u'.gpr g = u.gpr g) → bytesAt u'.mem (at' S d) 4 = toByte v 4 →
      Frame [⟨at' S d, 4⟩] u.mem u'.mem → WP isa (.block is) u' Q) :
    WP isa (.block (Impl.SlhDsa.Arm.setField .r4 d v ++ is)) u Q := by
  have hf := hE.scr_fit
  refine setField_ok (by decide) (by omega_using [hd]) hv (by rw [hb.r4]; omega_using [hf, hd])
    (by rw [hb.r4]; exact in_scr (hE.scr_mem hb.wr) (by omega_using [hd])) fun u' f => ?_
  rw [hb.r4] at f
  exact k u' (hb.mono hP f.keep.rd f.keep.wr f.keep.sp (f.gpr _ (by decide)) (f.gpr _ (by decide)) f.frame
    fun r hr => by rw [List.mem_singleton.mp hr]; exact hW) f.gpr f.bytes f.frame

/-- `setFieldR r4 d r`. -/
theorem fieldRS_ok {u : State} (hb : Base hE u) {d : Nat} {r : Reg} (hd : d + 4 ≤ 4096)
    (hW : WOk p S SG ⟨at' S d, 4⟩) {is : List Instr} {Q : State → Prop}
    (k : ∀ u', Base hE u' → (∀ g, g ≠ .r12 → u'.gpr g = u.gpr g) →
      bytesAt u'.mem (at' S d) 4 = toByte (u.gpr r).toNat 4 → Frame [⟨at' S d, 4⟩] u.mem u'.mem →
      WP isa (.block is) u' Q) :
    WP isa (.block (Impl.SlhDsa.Arm.setFieldR .r4 d r ++ is)) u Q := by
  have hf := hE.scr_fit
  refine setFieldR_ok (by decide) (by omega_using [hd]) (by rw [hb.r4]; omega_using [hf, hd])
    (by rw [hb.r4]; exact in_scr (hE.scr_mem hb.wr) (by omega_using [hd])) fun u' f => ?_
  rw [hb.r4] at f
  exact k u' (hb.mono hP f.keep.rd f.keep.wr f.keep.sp (f.gpr _ (by decide)) (f.gpr _ (by decide)) f.frame
    fun r hr => by rw [List.mem_singleton.mp hr]; exact hW) f.gpr f.bytes f.frame

/-- `copyWords r4 d₂ r4 d₁ w`, ranges of `scratch` that do not overlap. -/
theorem copyS_ok {u : State} (hb : Base hE u) {d₁ d₂ w : Nat} (h₁ : d₁ + 4 * w ≤ 4096) (h₂ : d₂ + 4 * w ≤ 4096)
    (hd : d₂ + 4 * w ≤ d₁ ∨ d₁ + 4 * w ≤ d₂) (hW : WOk p S SG ⟨at' S d₂, 4 * w⟩) :
    WP isa (.block (Impl.SlhDsa.Arm.copyWords .r4 d₂ .r4 d₁ w)) u (fun u' => Base hE u' ∧
      (∀ g, g ≠ .r12 → u'.gpr g = u.gpr g) ∧
      bytesAt u'.mem (at' S d₂) (4 * w) = bytesAt u.mem (at' S d₁) (4 * w) ∧
      Frame [⟨at' S d₂, 4 * w⟩] u.mem u'.mem) := by
  have hf := hE.scr_fit
  refine WP.mono (copyWords_ok (s := u) (by decide) (by decide) h₁ h₂ (by rw [hb.r4]; omega_using [hf, h₁])
    (by rw [hb.r4]; omega_using [hf, h₂]) (by rw [hb.r4]; exact in_scr' (hE.scr_mem hb.wr) (by omega_using [h₁]))
    (by rw [hb.r4]; exact in_scr (hE.scr_mem hb.wr) (by omega_using [h₂]))
    (by rw [hb.r4]; exact disj_scr S hd (by omega_using [h₂]) (by omega_using [h₁]))) fun u' c => ?_
  rw [hb.r4] at c
  exact ⟨hb.mono hP c.keep.rd c.keep.wr c.keep.sp (c.gpr _ (by decide) (by decide))
      (c.gpr _ (by decide) (by decide)) c.frame fun r hr => by rw [List.mem_singleton.mp hr]; exact hW,
    fun g hg => c.gpr g hg hg, bytesAt_ext fun q hq => c.bytes q hq, c.frame⟩

end

/-! ## A call of `thash4` on the lanes `A` -/

theorem laneA_eq' (j : Nat) : Layout.oA + j * Layout.strideA = Layout.laneA j := by
  simp only [Layout.laneA, Nat.mul_comm]

/-- What a call of `thash4` on the lanes `A` changes is allowed. -/
theorem wok_t4A (hP : FP p) (S SG : BitVec 32) : ∀ r ∈ t4ch p.n S Layout.oA Layout.strideA, WOk p S SG r := by
  have hn := hP.n32
  intro r hr
  simp only [t4ch, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with ⟨j, hj, rfl⟩ | rfl
  · rw [laneA_eq', show Layout.laneA j + p.n + 32 = Layout.laneA j + (p.n + 32) by omega_using []]
    exact wok_laneA hP S SG hj (by omega_using []) (by omega_using [hn])
  · rw [← at0]; exact wok_work S SG (by omega_using [])

/-- The arguments of a call of `thash4` on the lanes at `o`, from a state with `Base`. -/
theorem targs_ok (hE : Entry p σ S SG KP pk a16 sk) {o st len : Nat} {u : State} (hb : Base hE u) :
    WP isa (.block (thashArgs o st len 4)) u (fun u' => Base hE u' ∧ u'.mem = u.mem ∧
      (∀ g ∉ [Reg.r0, .r1, .r2, .r3], u'.gpr g = u.gpr g) ∧ T4Args u' S o st len) := by
  simp only [thashArgs, List.append_assoc]
  refine lea_ok (Or.inl (by decide)) fun t₁ u₁ => movI_ok fun t₂ u₂ => movI_ok fun t₃ u₃ =>
    wp_movi (by decide) fun t₄ u₄ => WP.block_nil ?_
  have hm : t₄.mem = u.mem := by rw [u₄.mem, u₃.mem, u₂.mem, u₁.mem]
  have hg : ∀ g ∉ [Reg.r0, .r1, .r2, .r3], t₄.gpr g = u.gpr g := fun g h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
    rw [u₄.other _ h.2.2.2, u₃.other _ h.2.2.1, u₂.other _ h.2.1, u₁.other _ h.1]
  refine ⟨hb.regs ((upd_keep u₁).trans ((upd_keep u₂).trans ((upd_keep u₃).trans (upd_keep u₄)))) hm
    (hg _ (by decide)) (hg _ (by decide)), hm, hg, ?_, ?_, ?_, ?_, ?_⟩
  · rw [u₄.other _ (by decide), u₃.other _ (by decide), u₂.other _ (by decide), u₁.gpr, hb.r4]
  · rw [u₄.other _ (by decide), u₃.other _ (by decide), u₂.gpr]
  · rw [u₄.other _ (by decide), u₃.gpr]
  · rw [u₄.gpr]
  · rw [hg _ (by decide), hb.r4]

theorem pres_not_args : ∀ r ∈ preserved, r ≠ .lr → r ∉ [Reg.r0, .r1, .r2, .r3] := by decide

/-- A call of `thash4` on the lanes `A`, for messages of `len` bytes, from a
state with `Base`. -/
theorem acall_ok (hP : FP p) (hE : Entry p σ S SG KP pk a16 sk) (T : Thash4Impl p.family p.n) (name : String)
    {len : Nat} (hlp : 0 < len) (hlm : len % 8 = 0) (hll : len ≤ 128) (hlo : (famOf p).LenOk p.n len)
    {u : State} (hb : Base hE u) {Q : State → Prop}
    (k : ∀ u', Base hE u' → (∀ r ∈ preserved, r ≠ .lr → u'.gpr r = u.gpr r) →
      (∀ j < 4, bytesAt u'.mem (at' S (Layout.laneA j + p.n + 32)) p.n =
        (famOf p).th (bytesAt u.mem (at' S (Layout.laneA 0)) p.n) (bytesAt u.mem (at' S (Layout.laneA j)) len) p.n) →
      Frame (t4ch p.n S Layout.oA Layout.strideA) u.mem u'.mem → Q u') :
    WP isa (thashCall name T.code Layout.oA Layout.strideA len) u Q := by
  have hn := hP.n32
  refine WP.seq (WP.mono (targs_ok hE hb) fun t₅ ⟨hb₅, hm, hg, ha⟩ => ?_)
  refine Wots4.t4call_ok T name (s := t₅) (S := S) (o := Layout.oA) (st := Layout.strideA) (len := len)
    (hE.scr_mem hb₅.wr) hE.scr_fit (by decide) (by decide) ha hlp hlm hll (by simp only [Layout.strideA]; omega_using [hn])
    hlo (hb₅.env.midAt (hb₅.env.seedA 0 (by decide))) fun t' h₁ h₂ h₃ h₄ h₆ h₇ => ?_
  rw [hm] at h₆ h₇
  have hpr : ∀ r ∈ preserved, r ≠ .lr → t'.gpr r = u.gpr r := fun r hr hlr => by
    rw [h₄ r hr hlr]; exact hg _ (pres_not_args r hr hlr)
  refine k t' (hb.mono hP (by rw [h₁, hb₅.rd, hb.rd]) (by rw [h₂, hb₅.wr, hb.wr]) (by rw [h₃, hb₅.sp, hb.sp])
    (hpr _ (by decide) (by decide)) (hpr _ (by decide) (by decide)) h₇ (wok_t4A hP S SG)) hpr (fun j hj => ?_) h₇
  have := h₆ j hj
  rwa [laneA_eq', show Layout.oA = Layout.laneA 0 from rfl] at this

/-! ## The lanes of four private key values -/

/-! ## Writes through a lane pointer, with `Base` -/

section
variable (hP : FP p) (hE : Entry p σ S SG KP pk a16 sk)
include hP hE

/-- `setField b d v`, with `b` at `S + o`. -/
theorem fieldP_ok {u : State} (hb : Base hE u) {b : Reg} (hb12 : b ≠ .r12) {o d v : Nat}
    (hbv : u.gpr b = S + BitVec.ofNat 32 o) (hd : d < 4096) (hod : o + d + 4 ≤ 4096) (hv : v < 2 ^ 32)
    (hW : WOk p S SG ⟨at' S (o + d), 4⟩) {is : List Instr} {Q : State → Prop}
    (k : ∀ u', Base hE u' → (∀ g, g ≠ .r12 → u'.gpr g = u.gpr g) → bytesAt u'.mem (at' S (o + d)) 4 = toByte v 4 →
      Frame [⟨at' S (o + d), 4⟩] u.mem u'.mem → WP isa (.block is) u' Q) :
    WP isa (.block (Impl.SlhDsa.Arm.setField b d v ++ is)) u Q := by
  have hf := hE.scr_fit
  have hat : at' (u.gpr b) d = at' S (o + d) := by rw [hbv, hE.scr_at (by omega_using [hod])]
  refine setField_ok hb12 hd hv (by rw [hbv, hE.scr_toNat (by omega_using [hod])]; omega_using [hf, hod])
    (by rw [hat]; exact in_scr (hE.scr_mem hb.wr) (by omega_using [hod])) fun u' f => ?_
  rw [hat] at f
  exact k u' (hb.mono hP f.keep.rd f.keep.wr f.keep.sp (f.gpr _ (by decide)) (f.gpr _ (by decide)) f.frame
    fun r hr => by rw [List.mem_singleton.mp hr]; exact hW) f.gpr f.bytes f.frame

/-- `setFieldR b d r`, with `b` at `S + o`. -/
theorem fieldRP_ok {u : State} (hb : Base hE u) {b r : Reg} (hb12 : b ≠ .r12) {o d : Nat}
    (hbv : u.gpr b = S + BitVec.ofNat 32 o) (hd : d < 4096) (hod : o + d + 4 ≤ 4096)
    (hW : WOk p S SG ⟨at' S (o + d), 4⟩) {is : List Instr} {Q : State → Prop}
    (k : ∀ u', Base hE u' → (∀ g, g ≠ .r12 → u'.gpr g = u.gpr g) →
      bytesAt u'.mem (at' S (o + d)) 4 = toByte (u.gpr r).toNat 4 → Frame [⟨at' S (o + d), 4⟩] u.mem u'.mem →
      WP isa (.block is) u' Q) :
    WP isa (.block (Impl.SlhDsa.Arm.setFieldR b d r ++ is)) u Q := by
  have hf := hE.scr_fit
  have hat : at' (u.gpr b) d = at' S (o + d) := by rw [hbv, hE.scr_at (by omega_using [hod])]
  refine setFieldR_ok hb12 hd (by rw [hbv, hE.scr_toNat (by omega_using [hod])]; omega_using [hf, hod])
    (by rw [hat]; exact in_scr (hE.scr_mem hb.wr) (by omega_using [hod])) fun u' f => ?_
  rw [hat] at f
  exact k u' (hb.mono hP f.keep.rd f.keep.wr f.keep.sp (f.gpr _ (by decide)) (f.gpr _ (by decide)) f.frame
    fun r hr => by rw [List.mem_singleton.mp hr]; exact hW) f.gpr f.bytes f.frame

end

/-- A step of the setup: lane `k` (at `r2`) with the address `FORS_PRF`,
`kp`, 0, `X + k` (`r0`) and the message `SK.seed`; then `r0`, `r2` and the
count `r3` to lane `k + 1`. -/
theorem setStep_ok (hP : FP p) (hE : Entry p σ S SG KP pk a16 sk) {k X : Nat} (hk : k < 4) (hX : X + 4 < 2 ^ 32)
    {u : State} (hb : Base hE u) (h0 : u.gpr .r0 = BitVec.ofNat 32 (X + k))
    (h2 : u.gpr .r2 = S + BitVec.ofNat 32 (Layout.laneA k)) (h3 : u.gpr .r3 = BitVec.ofNat 32 (4 - k)) :
    WP isa (.block (Impl.SlhDsa.Arm.Fors.setupStep ⟨p.n, p.len⟩)) u
      (fun u' => Base hE u' ∧ (∀ g, g ≠ .r0 → g ≠ .r2 → g ≠ .r3 → g ≠ .r12 → u'.gpr g = u.gpr g) ∧
        LaneA p u'.mem S k 6 KP 0 (X + k) sk ∧ Frame [laneR p S k] u.mem u'.mem ∧
        u'.gpr .r0 = BitVec.ofNat 32 (X + (k + 1)) ∧ u'.gpr .r2 = S + BitVec.ofNat 32 (Layout.laneA (k + 1)) ∧
        u'.gpr .r3 = BitVec.ofNat 32 (4 - (k + 1)) ∧ u'.z = decide (k + 1 = 4)) := by
  have hn := hP.n32
  have hz := hP.sz
  have h4 := hP.n4
  have hf := hE.scr_fit
  simp only [Impl.SlhDsa.Arm.Fors.setupStep, Layout.adrsOff, Layout.msgOff, List.append_assoc]
  have lb : Layout.laneA k + 128 ≤ 3264 := by flay
  have lb' : 2752 ≤ Layout.laneA k := by flay
  have W : ∀ o, 16 ≤ o → o ≤ 28 → WOk p S SG ⟨at' S (Layout.laneA k + (p.n + o)), 4⟩ := fun o h₁ h₂ =>
    wok_laneA hP S SG hk (by omega_using [h₁]) (by omega_using [h₂, hn])
  refine fieldP_ok hP hE hb (b := .r2) (by decide) h2 (by omega_using [hn]) (by omega_using [lb, hn]) (by decide)
    (W 16 (by decide) (by decide)) fun u₁ hb₁ g₁ y₁ f₁ => ?_
  have h2₁ : u₁.gpr .r2 = S + BitVec.ofNat 32 (Layout.laneA k) := by rw [g₁ _ (by decide), h2]
  refine fieldRP_ok hP hE hb₁ (b := .r2) (r := .r5) (by decide) h2₁ (by omega_using [hn]) (by omega_using [lb, hn])
    (W 20 (by decide) (by decide)) fun u₂ hb₂ g₂ y₂ f₂ => ?_
  have h2₂ : u₂.gpr .r2 = S + BitVec.ofNat 32 (Layout.laneA k) := by rw [g₂ _ (by decide), h2₁]
  refine fieldP_ok hP hE hb₂ (b := .r2) (by decide) h2₂ (by omega_using [hn]) (by omega_using [lb, hn]) (by decide)
    (W 24 (by decide) (by decide)) fun u₃ hb₃ g₃ y₃ f₃ => ?_
  have h2₃ : u₃.gpr .r2 = S + BitVec.ofNat 32 (Layout.laneA k) := by rw [g₃ _ (by decide), h2₂]
  refine fieldRP_ok hP hE hb₃ (b := .r2) (r := .r0) (by decide) h2₃ (by omega_using [hn]) (by omega_using [lb, hn])
    (W 28 (by decide) (by decide)) fun u₄ hb₄ g₄ y₄ f₄ => ?_
  have h2₄ : u₄.gpr .r2 = S + BitVec.ofNat 32 (Layout.laneA k) := by rw [g₄ _ (by decide), h2₃]
  have hd : Layout.laneA k + (p.n + 32) + p.n ≤ Layout.oSkSeed ∨
      Layout.oSkSeed + p.n ≤ Layout.laneA k + (p.n + 32) := by
    right; simp only [Layout.oSkSeed, Layout.oKeys]; omega_using [lb', h4, hn]
  have r4₄ : u₄.gpr .r4 = S := hb₄.r4
  have hdst : at' (u₄.gpr .r2) (p.n + 32) = at' S (Layout.laneA k + (p.n + 32)) := by
    rw [h2₄, hE.scr_at (by omega_using [lb, hn])]
  have hdis : Region.Disjoint ⟨at' S (Layout.laneA k + (p.n + 32)), p.n⟩ ⟨at' S Layout.oSkSeed, p.n⟩ :=
    disj_scr S hd (by omega_using [lb, hn]) (by simp only [Layout.oSkSeed, Layout.oKeys]; omega_using [hn])
  refine WP.block_append (WP.mono (copyWords_ok (s := u₄) (t := .r2) (sr := .r4) (d₁ := Layout.oSkSeed)
    (d₂ := p.n + 32) (w := p.n / 4) (by decide) (by decide)
    (by simp only [Layout.oSkSeed, Layout.oKeys]; omega_using [h4, hn]) (by omega_using [h4, hn])
    (by rw [r4₄]; simp only [Layout.oSkSeed, Layout.oKeys]; omega_using [h4, hn, hf])
    (by rw [h2₄, hE.scr_toNat (by omega_using [lb])]; omega_using [lb, h4, hn, hf])
    (by rw [r4₄, h4]; exact in_scr' (hE.scr_mem hb₄.wr) (by simp only [Layout.oSkSeed, Layout.oKeys]; omega_using [hn]))
    (by rw [hdst, h4]; exact in_scr (hE.scr_mem hb₄.wr) (by omega_using [lb, hn]))
    (by rw [hdst, r4₄, h4]; exact hdis)) fun u₅ c => ?_)
  rw [hdst, r4₄, h4] at c
  have hb₅ : Base hE u₅ := hb₄.mono hP c.keep.rd c.keep.wr c.keep.sp (c.gpr _ (by decide) (by decide))
    (c.gpr _ (by decide) (by decide)) c.frame fun r hr => by
      rw [List.mem_singleton.mp hr]
      exact wok_laneA hP S SG hk (by omega_using []) (by omega_using [hn])
  have g₅ : ∀ g, g ≠ .r12 → u₅.gpr g = u₄.gpr g := fun g h => c.gpr g h h
  have y₅ : bytesAt u₅.mem (at' S (Layout.laneA k + (p.n + 32))) p.n = sk := by
    rw [bytesAt_ext fun q hq => c.bytes q hq, hb₄.sk]
  have f₅ := c.frame
  refine wp_addi (by decide) fun u₆ v₆ => wp_addi (by decide) fun u₇ v₇ => wp_subs (eval_imm (by decide))
    fun u₈ v₈ => WP.block_nil ?_
  have m₈ : u₈.mem = u₅.mem := by rw [v₈.fl.mem, v₇.mem, v₆.mem]
  have g₄' : ∀ g, g ≠ .r12 → u₄.gpr g = u.gpr g := fun g h => by rw [g₄ g h, g₃ g h, g₂ g h, g₁ g h]
  have v5 : (u₁.gpr .r5).toNat = KP := by rw [g₁ _ (by decide), hb.r5, Wots4.toNat_small hE.kp]
  have v0 : (u₃.gpr .r0).toNat = X + k := by
    rw [g₃ _ (by decide), g₂ _ (by decide), g₁ _ (by decide), h0, Wots4.toNat_small (by omega_using [hX, hk])]
  rw [v5] at y₂
  rw [v0] at y₄
  simp only [← Nat.add_assoc] at y₁ y₂ y₃ y₄ y₅ f₁ f₂ f₃ f₄ f₅
  have K := fun {m m' : Mem} {o₁ l₁ o₂ l₂ : Nat} (hf : Frame [⟨at' S (Layout.laneA k + p.n + o₁), l₁⟩] m m')
    (h₁ : 16 ≤ o₁) (h₁' : o₁ + l₁ ≤ p.n + 32) (h₂ : 16 ≤ o₂) (h₂' : o₂ + l₂ ≤ p.n + 32)
    (h : o₁ + l₁ ≤ o₂ ∨ o₂ + l₂ ≤ o₁) => Wots4.la_keep hz hf hk hk h₁ h₁' h₂ h₂' (Or.inr h)
  have c₁ : la p u₁.mem S k 16 4 = toByte 6 4 := y₁
  have c₂ : la p u₂.mem S k 20 4 = toByte KP 4 := y₂
  have c₃ : la p u₃.mem S k 24 4 = toByte 0 4 := y₃
  have c₄ : la p u₄.mem S k 28 4 = toByte (X + k) 4 := y₄
  refine ⟨hb₅.same (by rw [v₈.fl.rd, v₇.rd, v₆.rd]) (by rw [v₈.fl.wr, v₇.wr, v₆.wr]) (by rw [v₈.fl.sp, v₇.sp, v₆.sp])
      m₈ (by rw [v₈.other _ (by decide), v₇.other _ (by decide), v₆.other _ (by decide)])
      (by rw [v₈.other _ (by decide), v₇.other _ (by decide), v₆.other _ (by decide)]),
    fun g h0 h2 h3 h12 => by rw [v₈.other _ h3, v₇.other _ h2, v₆.other _ h0, g₅ g h12, g₄' g h12],
    ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [m₈, K f₅ (by omega_using []) (by omega_using []) (by omega_using []) (by omega_using [hn]) (by omega_using []),
      K f₄ (by omega_using []) (by omega_using [hn]) (by omega_using []) (by omega_using [hn]) (by omega_using []),
      K f₃ (by omega_using []) (by omega_using [hn]) (by omega_using []) (by omega_using [hn]) (by omega_using []),
      K f₂ (by omega_using []) (by omega_using [hn]) (by omega_using []) (by omega_using [hn]) (by omega_using []), c₁]
  · rw [m₈, K f₅ (by omega_using []) (by omega_using []) (by omega_using []) (by omega_using [hn]) (by omega_using []),
      K f₄ (by omega_using []) (by omega_using [hn]) (by omega_using []) (by omega_using [hn]) (by omega_using []),
      K f₃ (by omega_using []) (by omega_using [hn]) (by omega_using []) (by omega_using [hn]) (by omega_using []), c₂]
  · rw [m₈, K f₅ (by omega_using []) (by omega_using []) (by omega_using []) (by omega_using [hn]) (by omega_using []),
      K f₄ (by omega_using []) (by omega_using [hn]) (by omega_using []) (by omega_using [hn]) (by omega_using []), c₃]
  · rw [m₈, K f₅ (by omega_using []) (by omega_using []) (by omega_using []) (by omega_using [hn]) (by omega_using []), c₄]
  · rw [m₈]; exact y₅
  · have s : ∀ {o l : Nat}, 16 ≤ o → o + l ≤ p.n + 32 → ∀ r ∈ [(⟨at' S (Layout.laneA k + p.n + o), l⟩ : Region)],
        ∃ R ∈ [laneR p S k], Region.Sub r R := fun h₁ h₂ r hr => by
      rw [List.mem_singleton.mp hr]; exact ⟨_, List.mem_singleton_self _, la_sub h₁ h₂⟩
    rw [m₈]
    exact ((((f₁.sub (s (by omega_using []) (by omega_using [hn]))).trans (f₂.sub (s (by omega_using [])
      (by omega_using [hn])))).trans (f₃.sub (s (by omega_using []) (by omega_using [hn])))).trans
      (f₄.sub (s (by omega_using []) (by omega_using [hn])))).trans (f₅.sub (s (by omega_using []) (by omega_using [])))
  · rw [v₈.other _ (by decide), v₇.other _ (by decide), v₆.gpr, g₅ _ (by decide), g₄' _ (by decide), h0,
      ← Nat.add_assoc, BitVec.ofNat_add (X + k) 1]
    rfl
  · rw [v₈.other _ (by decide), v₇.gpr, v₆.other _ (by decide), g₅ _ (by decide), h2₄, BitVec.add_assoc,
      ← BitVec.ofNat_add, ← laneA_eq', ← laneA_eq', Nat.add_mul, Nat.one_mul, Nat.add_assoc]
  · rw [v₈.gpr, v₇.other _ (by decide), v₆.other _ (by decide), g₅ _ (by decide), g₄' _ (by decide), h3]
    exact VG.Arm.ZeroLoop.count_pred hk
  · rw [v₈.fl.z, v₇.other _ (by decide), v₆.other _ (by decide), g₅ _ (by decide), g₄' _ (by decide), h3,
      VG.Arm.ZeroLoop.count_pred hk]
    exact VG.Arm.ZeroLoop.count_z (by decide) hk

end VG.Proof.SlhDsa.Arm.Fors
