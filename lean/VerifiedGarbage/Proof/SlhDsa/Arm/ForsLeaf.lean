module

-- separate module: one lane's thash call and fields, apart from the four leaves so that the parts of FORS's proof build in parallel.

public import VerifiedGarbage.Proof.SlhDsa.Arm.ForsBase
public import VerifiedGarbage.Proof.SlhDsa.Arm.WotsChain
import VerifiedGarbage.Proof.SlhDsa.Lemmas
import VerifiedGarbage.Proof.Framework.Arm.Exec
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

/-- Lane `k`'s address `FORS_PRF`, `kp`, 0, `X + k` and its message
`SK.seed`, from `r0 = X`. -/
theorem laneSet_ok (hP : FP p) (hE : Entry p σ S SG KP pk a16 sk) {k X : Nat} (hk : k < 4) (hX : X + 4 < 2 ^ 32)
    {u : State} (hb : Base hE u) (h0 : u.gpr .r0 = BitVec.ofNat 32 X) :
    WP isa (.block (Impl.SlhDsa.Arm.Fors.leafAdrs ⟨p.n, p.len⟩ 6 k ++
        Impl.SlhDsa.Arm.copyWords .r4 (Layout.laneA k + (Wots4.L p).msgOff) .r4 Layout.oSkSeed (p.n / 4))) u
      (fun u' => Base hE u' ∧ (∀ g, g ≠ .r1 → g ≠ .r12 → u'.gpr g = u.gpr g) ∧
        LaneA p u'.mem S k 6 KP 0 (X + k) sk ∧ Frame [laneR p S k] u.mem u'.mem) := by
  have hn := hP.n32
  have hz := hP.sz
  have h4 := hP.n4
  simp only [Impl.SlhDsa.Arm.Fors.leafAdrs, Layout.adrsOff, List.append_assoc]
  have lb : Layout.laneA k + 128 ≤ 3264 := by flay
  have lb' : 2752 ≤ Layout.laneA k := by flay
  have W : ∀ o, 16 ≤ o → o ≤ 28 → WOk p S SG ⟨at' S (Layout.laneA k + p.n + o), 4⟩ := fun o h₁ h₂ => by
    rw [Nat.add_assoc]; exact wok_laneA hP S SG hk (by omega_using [h₁]) (by omega_using [h₂, hn])
  refine fieldS_ok hP hE hb (by omega_using [lb, hn]) (by decide) (W 16 (by decide) (by decide))
    fun u₁ hb₁ g₁ y₁ f₁ => ?_
  refine fieldRS_ok hP hE hb₁ (r := .r5) (by omega_using [lb, hn]) (W 20 (by decide) (by decide))
    fun u₂ hb₂ g₂ y₂ f₂ => ?_
  refine fieldS_ok hP hE hb₂ (by omega_using [lb, hn]) (by decide) (W 24 (by decide) (by decide))
    fun u₃ hb₃ g₃ y₃ f₃ => ?_
  rw [List.cons_append]
  refine wp_dp (op := .add) (eval_imm (Wots4.enc_small (by omega_using [hk]))) fun u₄ v₄ => ?_
  have hb₄ := hb₃.upd v₄ (by decide) (by decide)
  refine fieldRS_ok hP hE hb₄ (r := .r1) (by omega_using [lb, hn]) (W 28 (by decide) (by decide))
    fun u₅ hb₅ g₅ y₅ f₅ => ?_
  have hd : Layout.laneA k + (p.n + 32) + 4 * (p.n / 4) ≤ Layout.oSkSeed ∨
      Layout.oSkSeed + 4 * (p.n / 4) ≤ Layout.laneA k + (p.n + 32) := by
    right; simp only [Layout.oSkSeed, Layout.oKeys]; omega_using [lb', h4, hn]
  refine WP.mono (copyS_ok hP hE hb₅ (d₁ := Layout.oSkSeed) (d₂ := Layout.laneA k + (p.n + 32)) (w := p.n / 4)
    (by simp only [Layout.oSkSeed, Layout.oKeys]; omega_using [h4, hn]) (by omega_using [lb, h4, hn]) hd
    (by rw [h4]; exact wok_laneA hP S SG hk (by omega_using []) (by omega_using [hn]))) fun u₆ ⟨hb₆, g₆, y₆, f₆⟩ => ?_
  rw [h4] at y₆ f₆
  rw [show Layout.laneA k + (p.n + 32) = Layout.laneA k + p.n + 32 by omega_using []] at y₆ f₆
  have K := fun {m m' : Mem} {o₁ l₁ o₂ l₂ : Nat} (hf : Frame [⟨at' S (Layout.laneA k + p.n + o₁), l₁⟩] m m')
    (h₁ : 16 ≤ o₁) (h₁' : o₁ + l₁ ≤ p.n + 32) (h₂ : 16 ≤ o₂) (h₂' : o₂ + l₂ ≤ p.n + 32)
    (h : o₁ + l₁ ≤ o₂ ∨ o₂ + l₂ ≤ o₁) => Wots4.la_keep hz hf hk hk h₁ h₁' h₂ h₂' (Or.inr h)
  have v1 : (u₄.gpr .r1).toNat = X + k := by
    rw [v₄.gpr]; simp only [dpAp]
    rw [g₃ _ (by decide), g₂ _ (by decide), g₁ _ (by decide), h0, ← BitVec.ofNat_add,
      Wots4.toNat_small (by omega_using [hX, hk])]
  have v5 : (u₁.gpr .r5).toNat = KP := by rw [g₁ _ (by decide), hb.r5, Wots4.toNat_small hE.kp]
  rw [v5] at y₂
  rw [v1] at y₅
  rw [v₄.mem] at f₅
  have c₁ : la p u₁.mem S k 16 4 = toByte 6 4 := y₁
  have c₂ : la p u₂.mem S k 20 4 = toByte KP 4 := y₂
  have c₃ : la p u₃.mem S k 24 4 = toByte 0 4 := y₃
  have c₅ : la p u₅.mem S k 28 4 = toByte (X + k) 4 := y₅
  refine ⟨hb₆, fun g h1 h12 => ?_, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [g₆ g h12, g₅ g h12, v₄.other _ h1, g₃ g h12, g₂ g h12, g₁ g h12]
  · rw [K f₆ (by omega_using []) (by omega_using []) (by omega_using []) (by omega_using [hn]) (by omega_using []),
      K f₅ (by omega_using []) (by omega_using [hn]) (by omega_using []) (by omega_using [hn]) (by omega_using []),
      K f₃ (by omega_using []) (by omega_using [hn]) (by omega_using []) (by omega_using [hn]) (by omega_using []),
      K f₂ (by omega_using []) (by omega_using [hn]) (by omega_using []) (by omega_using [hn]) (by omega_using []), c₁]
  · rw [K f₆ (by omega_using []) (by omega_using []) (by omega_using []) (by omega_using [hn]) (by omega_using []),
      K f₅ (by omega_using []) (by omega_using [hn]) (by omega_using []) (by omega_using [hn]) (by omega_using []),
      K f₃ (by omega_using []) (by omega_using [hn]) (by omega_using []) (by omega_using [hn]) (by omega_using []), c₂]
  · rw [K f₆ (by omega_using []) (by omega_using []) (by omega_using []) (by omega_using [hn]) (by omega_using []),
      K f₅ (by omega_using []) (by omega_using [hn]) (by omega_using []) (by omega_using [hn]) (by omega_using []), c₃]
  · rw [K f₆ (by omega_using []) (by omega_using []) (by omega_using []) (by omega_using [hn]) (by omega_using []), c₅]
  · show bytesAt _ _ _ = _
    rw [y₆, hb₅.sk]
  · have s : ∀ {o l : Nat}, 16 ≤ o → o + l ≤ p.n + 32 → ∀ r ∈ [(⟨at' S (Layout.laneA k + p.n + o), l⟩ : Region)],
        ∃ R ∈ [laneR p S k], Region.Sub r R := fun h₁ h₂ r hr => by
      rw [List.mem_singleton.mp hr]; exact ⟨_, List.mem_singleton_self _, la_sub h₁ h₂⟩
    exact ((((f₁.sub (s (by omega_using []) (by omega_using [hn]))).trans (f₂.sub (s (by omega_using [])
      (by omega_using [hn])))).trans (f₃.sub (s (by omega_using []) (by omega_using [hn])))).trans
      (f₅.sub (s (by omega_using []) (by omega_using [hn])))).trans (f₆.sub (s (by omega_using []) (by omega_using [])))

end VG.Proof.SlhDsa.Arm.Fors
