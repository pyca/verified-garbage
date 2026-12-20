module

-- separate module: forsPk's relational proof and taint checks, which only verify's top layer needs

public import VerifiedGarbage.Proof.SlhDsa.RISCV64.VerifyForsMain
public import VerifiedGarbage.Proof.Framework.RISCV64.RelCT
public import VerifiedGarbage.Proof.Framework.RISCV64.Taint
public import VerifiedGarbage.Proof.Framework.RelCT
import VerifiedGarbage.Proof.Framework.Covers
import VerifiedGarbage.Proof.Framework.Omega
public meta import VerifiedGarbage.Proof.SlhDsa.RISCV64.VerifyForsMain
public meta import VerifiedGarbage.Proof.Framework.RISCV64.RelCT
public meta import VerifiedGarbage.Proof.Framework.RISCV64.Taint
public meta import VerifiedGarbage.Proof.Framework.RelCT
meta import VerifiedGarbage.Proof.Framework.Covers
meta import VerifiedGarbage.Proof.Framework.Omega

/-!
# SLH-DSA on RISC-V: `forsPk` is constant time

Two runs of `forsPk` from states of `forsPkContract`'s precondition that
agree on its public data (`scratch`, `sig`, `kp`, `sp`, the signature's
bytes and the digest, so the indices) leak the same trace (`forsPk_ct`).
Each run keeps the invariants of its own correctness proof, with the same
group `t₀`, height `z` and lane, and indices that agree below `k`, so the
two runs agree on the registers that address memory and that the branches
and loops test (`s2`, `s4`–`s10`); the code between the calls of `thash` is
constant time by the taint analysis from those registers, for each of the
parameter sets; the calls by `thash`'s contract (`RelCT.call`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.RISCV64.ForsPk

open VG VG.RISCV64 VG.RISCV64.Steps VG.Proof.SlhDsa.RISCV64.Blocks
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.RISCV64
open VG.Impl.SlhDsa.RISCV64.Shake (layout)

variable {p : Params}

/-- Two runs' states agree on the stack pointer and the registers `rs`. -/
abbrev Ag (P : State → State → Prop) (rs : List Reg) : Prop :=
  ∀ x y, P x y → x.sp = y.sp ∧ ∀ r ∈ rs, x.gpr r = y.gpr r

/-! ## The blocks, by the taint analysis -/

section
variable {P : State → State → Prop}

theorem ct_leaves (hF : FP p) (hr : Ag P [.s2, .s4, .s5]) :
    RelCT isa P (Verify.leafLanes p 4) fun _ _ => True := by
  rcases hF.fa with ⟨hn, ha, hk⟩ | ⟨hn, ha, hk⟩ | ⟨hn, ha, hk⟩ | ⟨hn, ha, hk⟩ | ⟨hn, ha, hk⟩ | ⟨hn, ha, hk⟩ <;>
    (simp only [Verify.leafLanes, Verify.leafLane, Verify.treeT, Verify.treeSig, layout, Layout.adrsOff,
      Layout.msgOff, hn, ha, hk]) <;>
    exact taintR _ hr (by taint_decide)

theorem ct_entry (hF : FP p) (hr : Ag P [.a0]) :
    RelCT isa P (.seq (.block Verify.fpro) (.seq (Fors.indices p.a p.k) (.block [.li .s5 0]))) fun _ _ => True := by
  rcases hF.fa with ⟨hn, ha, hk⟩ | ⟨hn, ha, hk⟩ | ⟨hn, ha, hk⟩ | ⟨hn, ha, hk⟩ | ⟨hn, ha, hk⟩ | ⟨hn, ha, hk⟩ <;>
    (unfold Fors.indices Fors.index; simp only [ha, hk]) <;>
    exact taintR _ hr (by taint_decide)

theorem ct_argsF (hF : FP p) (hr : Ag P []) :
    RelCT isa P (.block (thashArgs (layout p) Layout.oA Layout.strideA (2 * p.n + 32))) fun _ _ => True := by
  rcases hF.fa with ⟨hn, ha, hk⟩ | ⟨hn, ha, hk⟩ | ⟨hn, ha, hk⟩ | ⟨hn, ha, hk⟩ | ⟨hn, ha, hk⟩ | ⟨hn, ha, hk⟩ <;>
    (unfold layout; simp only [hF.sz.len, hn]) <;> exact taintR _ hr (by taint_decide)

theorem ct_argsH (hF : FP p) (hr : Ag P []) :
    RelCT isa P (.block (thashArgs (layout p) Layout.oA Layout.strideA (3 * p.n + 32))) fun _ _ => True := by
  rcases hF.fa with ⟨hn, ha, hk⟩ | ⟨hn, ha, hk⟩ | ⟨hn, ha, hk⟩ | ⟨hn, ha, hk⟩ | ⟨hn, ha, hk⟩ | ⟨hn, ha, hk⟩ <;>
    (unfold layout; simp only [hF.sz.len, hn]) <;> exact taintR _ hr (by taint_decide)

theorem ct_argsT (hF : FP p) (hr : Ag P []) :
    RelCT isa P (.block (thashArgs (layout p) Layout.oB Layout.strideB (p.n + 32 + p.k * p.n))) fun _ _ => True := by
  rcases hF.fa with ⟨hn, ha, hk⟩ | ⟨hn, ha, hk⟩ | ⟨hn, ha, hk⟩ | ⟨hn, ha, hk⟩ | ⟨hn, ha, hk⟩ | ⟨hn, ha, hk⟩ <;>
    (unfold layout; simp only [hF.sz.len, hn, hk]) <;> exact taintR _ hr (by taint_decide)

theorem ct_li6 (hr : Ag P []) : RelCT isa P (.block [.li .s6 0]) fun _ _ => True :=
  taintR _ hr (by taint_decide)

theorem ct_upLane (hF : FP p) {k' : Nat} (hk' : k' < 4)
    (hr : Ag P [.s2, .s4, .s5, .s6, .s7, .s8, .s9, .s10]) :
    RelCT isa P (Verify.forsUpLane p k') fun _ _ => True := by
  rcases (show k' = 0 ∨ k' = 1 ∨ k' = 2 ∨ k' = 3 by omega) with rfl | rfl | rfl | rfl <;>
  rcases hF.fa with ⟨hn, ha, hk⟩ | ⟨hn, ha, hk⟩ | ⟨hn, ha, hk⟩ | ⟨hn, ha, hk⟩ | ⟨hn, ha, hk⟩ | ⟨hn, ha, hk⟩ <;>
    (unfold Verify.forsUpLane Verify.treeT Verify.treeSig layout
     simp only [Layout.adrsOff, Layout.msgOff, hn, ha, hk]) <;>
    exact taintR _ hr (by taint_decide)

theorem ct_utail (hF : FP p) (hr : Ag P []) :
    RelCT isa P (.block [.addi .s6 .s6 1, .addi .t0 .s6 (-(p.a : Int))]) fun _ _ => True := by
  rcases hF.fa with ⟨hn, ha, hk⟩ | ⟨hn, ha, hk⟩ | ⟨hn, ha, hk⟩ | ⟨hn, ha, hk⟩ | ⟨hn, ha, hk⟩ | ⟨hn, ha, hk⟩ <;>
    simp only [ha] <;> exact taintR _ hr (by taint_decide)

theorem ct_roots (hF : FP p) (hr : Ag P [.s2, .s5]) :
    RelCT isa P (.block ((List.range 4).flatMap (rootL p) ++
      ([.addi .s5 .s5 4, .addi .t0 .s5 (-(p.k : Int)), .shift .srl .d .t0 .t0 63] : List Instr))) fun _ _ => True := by
  rcases hF.fa with ⟨hn, ha, hk⟩ | ⟨hn, ha, hk⟩ | ⟨hn, ha, hk⟩ | ⟨hn, ha, hk⟩ | ⟨hn, ha, hk⟩ | ⟨hn, ha, hk⟩ <;>
    (unfold rootL Verify.treeT layout; simp only [Layout.msgOff, hn, hk]) <;>
    exact taintR _ hr (by taint_decide)

theorem ct_pkFields (hF : FP p) (hr : Ag P [.s2]) :
    RelCT isa P (.block (lea .t2 .s2 (Layout.laneB 0 + (layout p).adrsOff) ++ setField .t2 16 4 ++
      setFieldR .t2 20 .s3 ++ setField .t2 24 0 ++ setField .t2 28 0)) fun _ _ => True := by
  rcases hF.fa with ⟨hn, ha, hk⟩ | ⟨hn, ha, hk⟩ | ⟨hn, ha, hk⟩ | ⟨hn, ha, hk⟩ | ⟨hn, ha, hk⟩ | ⟨hn, ha, hk⟩ <;>
    (unfold layout; simp only [Layout.adrsOff, hn]) <;> exact taintR _ hr (by taint_decide)

theorem ct_pkCopy (hF : FP p) (hr : Ag P [.s2]) :
    RelCT isa P (.block (lea .t2 .s2 (Layout.laneB 0 + (layout p).msgOff) ++
      copyWords .s2 Layout.oMsg .t2 0 ((layout p).n / 8))) fun _ _ => True := by
  rcases hF.fa with ⟨hn, ha, hk⟩ | ⟨hn, ha, hk⟩ | ⟨hn, ha, hk⟩ | ⟨hn, ha, hk⟩ | ⟨hn, ha, hk⟩ | ⟨hn, ha, hk⟩ <;>
    (unfold layout; simp only [Layout.msgOff, hn]) <;> exact taintR _ hr (by taint_decide)

theorem ct_restore (hr : Ag P [.s2]) : RelCT isa P (.block (restoreRegs 2 Verify.fsaved)) fun _ _ => True :=
  taintR _ hr (by taint_decide)

end

/-! ## The calls of `thash` in two runs -/

/-- The values `thash`'s arguments leave. -/
abbrev AV (p : Params) (S : Addr) (o st len : Nat) (u : State) : Prop :=
  u.gpr .a0 = at' S o ∧ u.gpr .a1 = BitVec.ofNat 64 st ∧ u.gpr .a2 = BitVec.ofNat 64 len ∧
    u.gpr .a3 = at' S (o + p.n + 32) ∧ u.gpr .a4 = at' S Layout.oW

section
variable {σ₁ σ₂ : State} {S sig : Addr} {pk₁ a₁ pk₂ a₂ : List Byte} {I₁ I₂ : Nat → Nat}

/-- `thash`'s precondition of four lanes on the lanes `A`, from `FK` and its arguments. -/
theorem th4pre (hF : FP p) {len : Nat} (hlp : 0 < len) (hlm : len % 8 = 0) (hll : len ≤ 128)
    (hlo : (famOf p).LenOk p.n len) {u : State} (hx : FK p σ₁ S sig pk₁ a₁ I₁ u)
    (hv : AV p S Layout.oA Layout.strideA len u) :
    (Wots4.t4K p).pre (u.callEntry.withRegions [] (Wots4.t4wr S Layout.oA Layout.strideA)) := by
  have hn32 := hF.n32
  have hn16 := hF.n16
  exact Wots4.t4pre hx.fit hx.reg.scr_al (.inl ⟨rfl, rfl⟩) hv.1 hv.2.1 hv.2.2.1 hv.2.2.2.1 hv.2.2.2.2 hlp hlm hll
    (by simp only [Layout.strideA]; omega) hlo (by rw [hx.sp]; exact hx.reg.sp_al)
    (by rw [hx.sp]; exact hx.reg.sp_le) (by rw [hx.sp]; exact hx.reg.stk_scr)
    (by rw [show bytesAt u.mem (at' S Layout.oA) p.n = pk₁ from hx.env.seedA 0 (by decide)]; exact hx.env.ready)

/-- The single-lane `thash`'s precondition on lane 0 of `B`, from `FK` and its arguments. -/
theorem th1pre (hF : FP p) {len : Nat} (hlp : 0 < len) (hlm : len % 8 = 0) (hll : len ≤ Layout.strideB)
    (hlo : (famOf p).LenOk p.n len) {u : State} (hx : FK p σ₁ S sig pk₁ a₁ I₁ u)
    (hv : AV p S Layout.oB Layout.strideB len u) :
    (XmssPk.t1K p).pre (u.callEntry.withRegions [] (XmssPk.t1wr S Layout.oB Layout.strideB)) := by
  have hn32 := hF.n32
  have hn16 := hF.n16
  exact XmssPk.t1pre hx.fit hx.reg.scr_al (.inr ⟨rfl, rfl⟩) hv.1 hv.2.1 hv.2.2.1 hv.2.2.2.1 hv.2.2.2.2 hlp hlm hll
    (by simp only [Layout.strideB]; omega) hlo (by rw [hx.sp]; exact hx.reg.sp_al)
    (by rw [hx.sp]; exact hx.reg.sp_le) (by rw [hx.sp]; exact hx.reg.stk_scr)
    (by rw [show bytesAt u.mem (at' S Layout.oB) p.n = pk₁ from hx.env.seedB 0 (by decide)]; exact hx.env.ready)

/-- A call of `thash` of four lanes on the lanes `A` in two runs, each with `FK`. -/
theorem th4_rel (hF : FP p) {t4 : Prog isa} (hv : Wots4.T4Ok p t4)
    (hct : ConstantTime isa (Wots4.t4K p).pre (Wots4.t4K p).pub t4) (name : String) {len : Nat}
    (hlp : 0 < len) (hlm : len % 8 = 0) (hll : len ≤ 128) (hlo : (famOf p).LenOk p.n len) (hsp : σ₁.sp = σ₂.sp)
    (hargs : ∀ {P : State → State → Prop}, Ag P [] →
      RelCT isa P (.block (thashArgs (layout p) Layout.oA Layout.strideA len)) fun _ _ => True)
    {P : State → State → Prop}
    (hP : ∀ x y, P x y → FK p σ₁ S sig pk₁ a₁ I₁ x ∧ FK p σ₂ S sig pk₂ a₂ I₂ y) :
    RelCT isa P (thashCall (layout p) name t4 Layout.oA Layout.strideA len) fun _ _ => True := by
  have hl1 : XmssPk.Lane1 Layout.oA Layout.strideA := .inl ⟨rfl, rfl⟩
  refine RelCT.seq (RelCT.mono (RelCT.wp (F₁ := fun u => FK p σ₁ S sig pk₁ a₁ I₁ u ∧ AV p S Layout.oA Layout.strideA len u)
      (F₂ := fun u => FK p σ₂ S sig pk₂ a₂ I₂ u ∧ AV p S Layout.oA Layout.strideA len u)
      (hargs fun x y h => ⟨by rw [(hP x y h).1.sp, (hP x y h).2.sp, hsp], fun _ h => absurd h List.not_mem_nil⟩)
      fun x y h => ⟨WP.mono (XmssPk.targs1_ok hF.sz hl1 hll (hP x y h).1.s2) fun u hu =>
          show FK p σ₁ S sig pk₁ a₁ I₁ u ∧ AV p S Layout.oA Layout.strideA len u from
            ⟨(hP x y h).1.regs hF (by decide) hu.1.keep hu.1.mem, hu.2⟩,
        WP.mono (XmssPk.targs1_ok hF.sz hl1 hll (hP x y h).2.s2) fun u hu =>
          show FK p σ₂ S sig pk₂ a₂ I₂ u ∧ AV p S Layout.oA Layout.strideA len u from
            ⟨(hP x y h).2.regs hF (by decide) hu.1.keep hu.1.mem, hu.2⟩⟩) (fun _ _ h => h) fun _ _ h => h.2) ?_
  refine RelCT.call hv hct [] (Wots4.t4wr S Layout.oA Layout.strideA) fun x y ⟨⟨xa, va⟩, ⟨xb, vb⟩⟩ => ?_
  obtain ⟨c₁, w₁⟩ := Wots4.t4cov xa.wS (.inl ⟨rfl, rfl⟩)
  obtain ⟨c₂, w₂⟩ := Wots4.t4cov xb.wS (.inl ⟨rfl, rfl⟩)
  refine ⟨th4pre hF hlp hlm hll hlo xa va, th4pre hF hlp hlm hll hlo xb vb, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩,
    c₁, w₁, c₂, w₂⟩
  · rw [Wots4.ce_gpr _ _ (by decide), Wots4.ce_gpr _ _ (by decide), va.1, vb.1]
  · rw [Wots4.ce_gpr _ _ (by decide), Wots4.ce_gpr _ _ (by decide), va.2.1, vb.2.1]
  · rw [Wots4.ce_gpr _ _ (by decide), Wots4.ce_gpr _ _ (by decide), va.2.2.1, vb.2.2.1]
  · rw [Wots4.ce_gpr _ _ (by decide), Wots4.ce_gpr _ _ (by decide), va.2.2.2.1, vb.2.2.2.1]
  · rw [Wots4.ce_gpr _ _ (by decide), Wots4.ce_gpr _ _ (by decide), va.2.2.2.2, vb.2.2.2.2]
  · simp only [State.withRegions_sp, State.callEntry_sp]; rw [xa.sp, xb.sp, hsp]

/-- A call of the single-lane `thash` on lane 0 of `B` in two runs, each with `FK`. -/
theorem th1_rel (hF : FP p) {t1 : Prog isa} (hv : XmssPk.T1Ok p t1)
    (hct : ConstantTime isa (XmssPk.t1K p).pre (XmssPk.t1K p).pub t1) (name : String) {len : Nat}
    (hlp : 0 < len) (hlm : len % 8 = 0) (hll : len ≤ Layout.strideB) (hlo : (famOf p).LenOk p.n len)
    (hsp : σ₁.sp = σ₂.sp)
    (hargs : ∀ {P : State → State → Prop}, Ag P [] →
      RelCT isa P (.block (thashArgs (layout p) Layout.oB Layout.strideB len)) fun _ _ => True)
    {P : State → State → Prop}
    (hP : ∀ x y, P x y → FK p σ₁ S sig pk₁ a₁ I₁ x ∧ FK p σ₂ S sig pk₂ a₂ I₂ y) :
    RelCT isa P (thashCall (layout p) name t1 Layout.oB Layout.strideB len) fun _ _ => True := by
  have hl1 : XmssPk.Lane1 Layout.oB Layout.strideB := .inr ⟨rfl, rfl⟩
  refine RelCT.seq (RelCT.mono (RelCT.wp (F₁ := fun u => FK p σ₁ S sig pk₁ a₁ I₁ u ∧ AV p S Layout.oB Layout.strideB len u)
      (F₂ := fun u => FK p σ₂ S sig pk₂ a₂ I₂ u ∧ AV p S Layout.oB Layout.strideB len u)
      (hargs fun x y h => ⟨by rw [(hP x y h).1.sp, (hP x y h).2.sp, hsp], fun _ h => absurd h List.not_mem_nil⟩)
      fun x y h => ⟨WP.mono (XmssPk.targs1_ok hF.sz hl1 hll (hP x y h).1.s2) fun u hu =>
          show FK p σ₁ S sig pk₁ a₁ I₁ u ∧ AV p S Layout.oB Layout.strideB len u from
            ⟨(hP x y h).1.regs hF (by decide) hu.1.keep hu.1.mem, hu.2⟩,
        WP.mono (XmssPk.targs1_ok hF.sz hl1 hll (hP x y h).2.s2) fun u hu =>
          show FK p σ₂ S sig pk₂ a₂ I₂ u ∧ AV p S Layout.oB Layout.strideB len u from
            ⟨(hP x y h).2.regs hF (by decide) hu.1.keep hu.1.mem, hu.2⟩⟩) (fun _ _ h => h) fun _ _ h => h.2) ?_
  refine RelCT.call hv hct [] (XmssPk.t1wr S Layout.oB Layout.strideB) fun x y ⟨⟨xa, va⟩, ⟨xb, vb⟩⟩ => ?_
  obtain ⟨c₁, w₁⟩ := XmssPk.t1cov xa.wS hl1
  obtain ⟨c₂, w₂⟩ := XmssPk.t1cov xb.wS hl1
  refine ⟨th1pre hF hlp hlm hll hlo xa va, th1pre hF hlp hlm hll hlo xb vb, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩,
    c₁, w₁, c₂, w₂⟩
  · rw [XmssPk.ceg _ _ (by decide), XmssPk.ceg _ _ (by decide), va.1, vb.1]
  · rw [XmssPk.ceg _ _ (by decide), XmssPk.ceg _ _ (by decide), va.2.1, vb.2.1]
  · rw [XmssPk.ceg _ _ (by decide), XmssPk.ceg _ _ (by decide), va.2.2.1, vb.2.2.1]
  · rw [XmssPk.ceg _ _ (by decide), XmssPk.ceg _ _ (by decide), va.2.2.2.1, vb.2.2.2.1]
  · rw [XmssPk.ceg _ _ (by decide), XmssPk.ceg _ _ (by decide), va.2.2.2.2, vb.2.2.2.2]
  · simp only [State.withRegions_sp, State.callEntry_sp]; rw [xa.sp, xb.sp, hsp]

end

section
variable {σ₁ σ₂ : State} {S sig : Addr} {pk₁ a₁ pk₂ a₂ : List Byte}

/-- The leaves, in two runs. -/
theorem leaves_rel (hF : FP p) {f : Shake.Fns} (hv4 : Wots4.T4Ok p f.t4)
    (hct4 : ConstantTime isa (Wots4.t4K p).pre (Wots4.t4K p).pub f.t4) (hsp : σ₁.sp = σ₂.sp) {t₀ : Nat}
    (ht₀ : t₀ < 2 ^ 32) {I₁ I₂ : Nat → Nat} (hIa₁ : ∀ i < p.k, I₁ i < 2 ^ p.a)
    (hIa₂ : ∀ i < p.k, I₂ i < 2 ^ p.a) {P : State → State → Prop}
    (hP : ∀ x y, P x y → GP p σ₁ S sig pk₁ a₁ I₁ t₀ x ∧ GP p σ₂ S sig pk₂ a₂ I₂ t₀ y) :
    RelCT isa P (Verify.forsLeaves p f) fun _ _ => True := by
  have hn32 := hF.n32
  have hn8 := hF.n8
  unfold Verify.forsLeaves
  refine RelCT.seq (RelCT.mono (RelCT.wp (F₁ := FK p σ₁ S sig pk₁ a₁ I₁) (F₂ := FK p σ₂ S sig pk₂ a₂ I₂)
      (ct_leaves hF fun x y h => ⟨by rw [(hP x y h).1.fk.sp, (hP x y h).2.fk.sp, hsp], fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        · rw [(hP x y h).1.fk.s2, (hP x y h).2.fk.s2]
        · rw [(hP x y h).1.fk.s4, (hP x y h).2.fk.s4]
        · rw [(hP x y h).1.s5, (hP x y h).2.s5]⟩)
      fun x y h => ⟨WP.mono (leavesBlock_ok hF hIa₁ ht₀ (hP x y h).1.fk (hP x y h).1.s5 (hP x y h).1.roots)
          fun _ h => h.1,
        WP.mono (leavesBlock_ok hF hIa₂ ht₀ (hP x y h).2.fk (hP x y h).2.s5 (hP x y h).2.roots)
          fun _ h => h.1⟩) (fun _ _ h => h) fun _ _ h => h.2) ?_
  exact th4_rel hF hv4 hct4 f.t4name (len := 2 * p.n + 32) (by omega) (by omega) (by omega) hF.sz.fok.lenF hsp
    (fun hr => ct_argsF hF hr) fun _ _ h => h

end

/-! ## The loops in two runs -/

theorem idx_agree {x y : State} (h : ∀ k' < 4, x.gpr (Verify.idxReg k') = y.gpr (Verify.idxReg k')) :
    ∀ r ∈ [Reg.s7, .s8, .s9, .s10], x.gpr r = y.gpr r := by
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact h 0 (by decide)
  · exact h 1 (by decide)
  · exact h 2 (by decide)
  · exact h 3 (by decide)

section
variable {σ₁ σ₂ : State} {S sig : Addr} {pk₁ a₁ pk₂ a₂ : List Byte} {I₁ I₂ : Nat → Nat}

theorem lOf_eq (hF : FP p) (hI : ∀ i < p.k, I₁ i = I₂ i) (t₀ k' : Nat) : lOf p I₁ t₀ k' = lOf p I₂ t₀ k' := by
  simp only [lOf]; rw [hI _ (tOf_lt hF _ _)]

/-- Two runs at the same lane of a height agree on the registers a lane's step reads. -/
theorem up_ag (hF : FP p) (hI : ∀ i < p.k, I₁ i = I₂ i) (hsp : σ₁.sp = σ₂.sp) {t₀ z : Nat}
    {X₁ X₂ : Nat → List Byte} {j : Nat} {x y : State} (hx : UP p σ₁ S sig pk₁ a₁ I₁ t₀ z X₁ j x)
    (hy : UP p σ₂ S sig pk₂ a₂ I₂ t₀ z X₂ j y) :
    x.sp = y.sp ∧ ∀ r ∈ [Reg.s2, .s4, .s5, .s6, .s7, .s8, .s9, .s10], x.gpr r = y.gpr r := by
  refine ⟨by rw [hx.fk.sp, hy.fk.sp, hsp], fun r hr => ?_⟩
  have hidx := idx_agree (x := x) (y := y) fun k' hk' => by
    by_cases hj : k' < j
    · rw [(hx.done k' hj).idx, (hy.done k' hj).idx, lOf_eq hF hI]
    · rw [(hx.todo k' hk' (by omega)).idx, (hy.todo k' hk' (by omega)).idx, lOf_eq hF hI]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [hx.fk.s2, hy.fk.s2]
  · rw [hx.fk.s4, hy.fk.s4]
  · rw [hx.s5, hy.s5]
  · rw [hx.s6, hy.s6]
  all_goals exact hidx _ (by decide)

theorem hi_up {σ : State} {pk a : List Byte} {I : Nat → Nat} {t₀ m : Nat} {u : State}
    (hu : HI p σ S sig pk a I t₀ m u) :
    UP p σ S sig pk a I t₀ (p.a - m)
      (fun k' => rootZ p σ.mem sig pk a (σ.gpr .a2).toNat I (tOf p t₀ k') (p.a - m)) 0 u :=
  ⟨hu.2.2.1.fk, hu.2.2.1.s5, hu.2.2.2, hu.2.2.1.roots, fun _ h => absurd h (Nat.not_lt_zero _),
    fun k' hk _ => hu.2.2.1.lanes k' hk⟩

variable {f : Shake.Fns}

/-- A height of a group, in two runs. -/
theorem forsUp_rel (hF : FP p) (hv4 : Wots4.T4Ok p f.t4)
    (hct4 : ConstantTime isa (Wots4.t4K p).pre (Wots4.t4K p).pub f.t4) (hd4 : sdepth f.t4 ≤ t4Stack)
    (hsp : σ₁.sp = σ₂.sp) (hI : ∀ i < p.k, I₁ i = I₂ i) (hIa₁ : ∀ i < p.k, I₁ i < 2 ^ p.a)
    (hIa₂ : ∀ i < p.k, I₂ i < 2 ^ p.a) {t₀ : Nat} (ht₀ : t₀ < 2 ^ 32) (m : Nat) :
    RelCT isa (fun x y => HI p σ₁ S sig pk₁ a₁ I₁ t₀ m x ∧ HI p σ₂ S sig pk₂ a₂ I₂ t₀ m y)
      (Verify.forsUp p f) fun _ _ => True := by
  have hn32 := hF.n32
  have hn8 := hF.n8
  by_cases hm : 1 ≤ m ∧ m ≤ p.a
  swap
  · exact RelCT.of_false fun x y ⟨hx, _⟩ => hm ⟨hx.1, hx.2.1⟩
  have hz : p.a - m < p.a := by omega
  unfold Verify.forsUp
  refine relSeq (ct_upLane hF (k' := 0) (by decide) fun x y ⟨hx, hy⟩ => up_ag hF hI hsp (hi_up hx) (hi_up hy))
    (fun u hu => upStep hF hIa₁ ht₀ hz (by decide) (hi_up hu))
    (fun u hu => upStep hF hIa₂ ht₀ hz (by decide) (hi_up hu)) ?_
  refine relSeq (ct_upLane hF (k' := 1) (by decide) fun x y ⟨hx, hy⟩ => up_ag hF hI hsp hx hy)
    (fun u hu => upStep hF hIa₁ ht₀ hz (by decide) hu) (fun u hu => upStep hF hIa₂ ht₀ hz (by decide) hu) ?_
  refine relSeq (ct_upLane hF (k' := 2) (by decide) fun x y ⟨hx, hy⟩ => up_ag hF hI hsp hx hy)
    (fun u hu => upStep hF hIa₁ ht₀ hz (by decide) hu) (fun u hu => upStep hF hIa₂ ht₀ hz (by decide) hu) ?_
  refine relSeq (ct_upLane hF (k' := 3) (by decide) fun x y ⟨hx, hy⟩ => up_ag hF hI hsp hx hy)
    (fun u hu => upStep hF hIa₁ ht₀ hz (by decide) hu) (fun u hu => upStep hF hIa₂ ht₀ hz (by decide) hu) ?_
  refine relSeq (B₁ := FK p σ₁ S sig pk₁ a₁ I₁) (B₂ := FK p σ₂ S sig pk₂ a₂ I₂)
    (th4_rel hF hv4 hct4 f.t4name (len := 3 * p.n + 32) (by omega) (by omega) (by omega) hF.sz.fok.lenH hsp
      (fun hr => ct_argsH hF hr) fun x y h => ⟨h.1.fk, h.2.fk⟩)
    (fun u hu => th4_ok hF hv4 hd4 f.t4name (by omega) (by omega) (by omega) hF.sz.fok.lenH hu.fk
      fun t' X _ _ _ => X)
    (fun u hu => th4_ok hF hv4 hd4 f.t4name (by omega) (by omega) (by omega) hF.sz.fok.lenH hu.fk
      fun t' X _ _ _ => X) ?_
  exact ct_utail hF fun x y ⟨hx, hy⟩ => ⟨by rw [hx.sp, hy.sp, hsp], fun _ h => absurd h List.not_mem_nil⟩

/-- A group, in two runs. -/
theorem group_rel (hF : FP p) (hv4 : Wots4.T4Ok p f.t4)
    (hct4 : ConstantTime isa (Wots4.t4K p).pre (Wots4.t4K p).pub f.t4) (hd4 : sdepth f.t4 ≤ t4Stack)
    (hsp : σ₁.sp = σ₂.sp) (hI : ∀ i < p.k, I₁ i = I₂ i) (hIa₁ : ∀ i < p.k, I₁ i < 2 ^ p.a)
    (hIa₂ : ∀ i < p.k, I₂ i < 2 ^ p.a) (m : Nat) :
    RelCT isa (fun x y => GI p σ₁ S sig pk₁ a₁ I₁ m x ∧ GI p σ₂ S sig pk₂ a₂ I₂ m y)
      (Verify.forsGroup p f) fun _ _ => True := by
  have hn32 := hF.n32
  have hn8 := hF.n8
  have hk := hF.k35
  by_cases hm : 1 ≤ m ∧ m ≤ nG p
  swap
  · exact RelCT.of_false fun x y ⟨hx, _⟩ => hm ⟨hx.1, hx.2.1⟩
  have ht₀ : 4 * (nG p - m) < 2 ^ 32 := by simp only [nG]; omega
  unfold Verify.forsGroup
  refine relSeq (leaves_rel hF hv4 hct4 hsp ht₀ hIa₁ hIa₂ fun x y ⟨hx, hy⟩ => ⟨hx.2.2, hy.2.2⟩)
    (fun u hu => forsLeaves_ok hF hIa₁ hv4 hd4 ht₀ hu.2.2.fk hu.2.2.s5 hu.2.2.roots)
    (fun u hu => forsLeaves_ok hF hIa₂ hv4 hd4 ht₀ hu.2.2.fk hu.2.2.s5 hu.2.2.roots) ?_
  refine relSeq (ct_li6 fun x y ⟨hx, hy⟩ => ⟨by rw [hx.fk.sp, hy.fk.sp, hsp], fun _ h => absurd h List.not_mem_nil⟩)
    (fun u hu => li6_ok hF hu) (fun u hu => li6_ok hF hu) ?_
  refine relSeq (RelCT.mono (relLoop (I₁ := HI p σ₁ S sig pk₁ a₁ I₁ (4 * (nG p - m)))
      (I₂ := HI p σ₂ S sig pk₂ a₂ I₂ (4 * (nG p - m))) (fun m => decide (m ≠ 1)) (fun m => m - 1)
      (forsUp_rel hF hv4 hct4 hd4 hsp hI hIa₁ hIa₂ ht₀) (heights_step hF hIa₁ hv4 hd4 ht₀)
      (heights_step hF hIa₂ hv4 hd4 ht₀) p.a) (fun _ _ h => h) fun _ _ _ => trivial)
    (fun u hu => wpLoop _ _ (heights_step hF hIa₁ hv4 hd4 ht₀) p.a hu)
    (fun u hu => wpLoop _ _ (heights_step hF hIa₂ hv4 hd4 ht₀) p.a hu) ?_
  exact ct_roots hF fun x y ⟨hx, hy⟩ => ⟨by rw [hx.fk.sp, hy.fk.sp, hsp], fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · rw [hx.fk.s2, hy.fk.s2]
    · rw [hx.s5, hy.s5]⟩

end

section
variable {σ₁ σ₂ : State} {S sig : Addr} {pk₁ a₁ pk₂ a₂ : List Byte} {I₁ I₂ : Nat → Nat} {f : Shake.Fns}

/-- The groups, in two runs. -/
theorem groups_rel (hF : FP p) (hv4 : Wots4.T4Ok p f.t4)
    (hct4 : ConstantTime isa (Wots4.t4K p).pre (Wots4.t4K p).pub f.t4) (hd4 : sdepth f.t4 ≤ t4Stack)
    (hsp : σ₁.sp = σ₂.sp) (hI : ∀ i < p.k, I₁ i = I₂ i) (hIa₁ : ∀ i < p.k, I₁ i < 2 ^ p.a)
    (hIa₂ : ∀ i < p.k, I₂ i < 2 ^ p.a) :
    RelCT isa (fun x y => GI p σ₁ S sig pk₁ a₁ I₁ (nG p) x ∧ GI p σ₂ S sig pk₂ a₂ I₂ (nG p) y)
      (.loop (Verify.forsGroup p f) (.nonzero .t0)) fun _ _ => True :=
  RelCT.mono (relLoop (I₁ := GI p σ₁ S sig pk₁ a₁ I₁) (I₂ := GI p σ₂ S sig pk₂ a₂ I₂)
    (fun m => decide (m ≠ 1)) (fun m => m - 1) (group_rel hF hv4 hct4 hd4 hsp hI hIa₁ hIa₂)
    (groups_step hF hIa₁ hv4 hd4) (groups_step hF hIa₂ hv4 hd4) (nG p)) (fun _ _ h => h) fun _ _ _ => trivial

/-- `pkFors`, in two runs. -/
theorem pkFors_rel (hF : FP p) (hv1 : XmssPk.T1Ok p f.t1)
    (hct1 : ConstantTime isa (XmssPk.t1K p).pre (XmssPk.t1K p).pub f.t1) (hd1 : sdepth f.t1 ≤ t4Stack)
    (hsp : σ₁.sp = σ₂.sp) :
    RelCT isa (fun x y => (FK p σ₁ S sig pk₁ a₁ I₁ x ∧ RT p σ₁ S sig pk₁ a₁ I₁ p.k x.mem) ∧
        (FK p σ₂ S sig pk₂ a₂ I₂ y ∧ RT p σ₂ S sig pk₂ a₂ I₂ p.k y.mem))
      (Fors.pkFors (layout p) p.k f.t1name f.t1) fun _ _ => True := by
  have hn32 := hF.n32
  have hn8 := hF.n8
  have hkn := hF.kn
  have hm8 : (p.n + 32 + p.k * p.n) % 8 = 0 := by
    have : p.k * p.n % 8 = 0 := by rw [Nat.mul_mod, hn8, Nat.mul_zero, Nat.zero_mod]
    omega
  unfold Fors.pkFors
  refine relSeq (B₁ := FK p σ₁ S sig pk₁ a₁ I₁) (B₂ := FK p σ₂ S sig pk₂ a₂ I₂)
    (ct_pkFields hF fun x y ⟨hx, hy⟩ => ⟨by rw [hx.1.sp, hy.1.sp, hsp], fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; rw [hx.1.s2, hy.1.s2]⟩)
    (fun u hu => WP.mono (pkFields_ok hF hu.1 hu.2) fun _ h => h.1)
    (fun u hu => WP.mono (pkFields_ok hF hu.1 hu.2) fun _ h => h.1) ?_
  refine relSeq (B₁ := FK p σ₁ S sig pk₁ a₁ I₁) (B₂ := FK p σ₂ S sig pk₂ a₂ I₂)
    (th1_rel hF hv1 hct1 f.t1name (len := p.n + 32 + p.k * p.n) (by omega) hm8
      (by simp only [Layout.strideB]; omega) hF.sz.fok.lenK hsp (fun hr => ct_argsT hF hr) fun _ _ h => h)
    (fun u hu => th1_ok hF hv1 hd1 f.t1name (len := p.n + 32 + p.k * p.n) (by omega) hm8
      (by simp only [Layout.strideB]; omega) hF.sz.fok.lenK hu fun t' X _ => X)
    (fun u hu => th1_ok hF hv1 hd1 f.t1name (len := p.n + 32 + p.k * p.n) (by omega) hm8
      (by simp only [Layout.strideB]; omega) hF.sz.fok.lenK hu fun t' X _ => X) ?_
  exact ct_pkCopy hF fun x y ⟨hx, hy⟩ => ⟨by rw [hx.sp, hy.sp, hsp], fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr; rw [hx.s2, hy.s2]⟩

end

/-- The first group's loop state, from the entry's. -/
theorem gi0 (hF : FP p) {σ : State} {S sig : Addr} {pk a : List Byte} {t : State}
    (hK : FK p σ S sig pk a (Ix p σ.mem S) t) (h5 : t.gpr .s5 = BitVec.ofNat 64 0) :
    GI p σ S sig pk a (Ix p σ.mem S) (nG p) t := by
  have hk1 := hF.k14
  exact ⟨by simp only [nG]; omega, Nat.le_refl _, hK, by rw [Nat.sub_self, h5], by rw [Nat.sub_self]; omega,
    fun _ _ h => absurd h (by omega)⟩

/-! ## The whole function -/

/-- **`forsPk` is constant time**: two runs from states of `forsPkContract`'s
precondition that agree on its public data leak the same trace, for any
`thash` of four lanes and any single-lane `thash` meeting
`thash4Contract (famOf p) 4 p.n` and `… 1 p.n`. -/
theorem forsPk_ct (hz : Sz p) (hA : FA p) {f : Shake.Fns}
    (ht4 : Verified RISCV64.target f.t4 (thash4Contract (famOf p) 4 p.n)) (hd4 : sdepth f.t4 ≤ 608)
    (ht1 : Verified RISCV64.target f.t1 (thash4Contract (famOf p) 1 p.n)) (hd1 : sdepth f.t1 ≤ 608) :
    ConstantTime isa (forsPkContract p).pre (forsPkContract p).pub (Verify.forsPk p f) := by
  have hF : FP p := ⟨hz, hA⟩
  have hv4 : Wots4.T4Ok p f.t4 := ht4.1
  have hct4 : ConstantTime isa (Wots4.t4K p).pre (Wots4.t4K p).pub f.t4 := ht4.2.1
  have hv1 : XmssPk.T1Ok p f.t1 := ht1.1
  have hct1 : ConstantTime isa (XmssPk.t1K p).pre (XmssPk.t1K p).pub f.t1 := ht1.2.1
  have ha6 := hF.a6
  intro s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hpub e₁ e₂
  obtain ⟨hR₁, ⟨pk₁, a₁, hE₁⟩, hkp₁⟩ := h₁
  obtain ⟨hR₂, ⟨pk₂, a₂, hE₂⟩, hkp₂⟩ := h₂
  obtain ⟨p0, p1, -, hsp, -, pdig⟩ := hpub
  have c₁ : Ctx p s₁ (s₁.gpr .a0) (s₁.gpr .a1) := ⟨rfl, rfl, hR₁, hkp₁⟩
  have c₂ : Ctx p s₂ (s₁.gpr .a0) (s₁.gpr .a1) := ⟨p0.symm, p1.symm, by rw [p0, p1]; exact hR₂, hkp₂⟩
  rw [← p0] at hE₂ pdig
  generalize s₁.gpr .a0 = S at c₁ c₂ hE₁ hE₂ pdig
  generalize s₁.gpr .a1 = sig at c₁ c₂
  have hb : ∀ j < p.mdLen + 2, s₁.mem (at' S (Layout.oDigest + j)) = s₂.mem (at' S (Layout.oDigest + j)) :=
    fun j hj => by
      have := congrArg (·.getD j 0) pdig
      simp only [bytesAt_getD _ _ hj, at_add] at this
      exact this
  have hI : ∀ i < p.k, Ix p s₁.mem S i = Ix p s₂.mem S i := fun i hi => by
    have hmd : p.mdLen = (p.k * p.a + 7) / 8 := rfl
    have hib : i * p.a / 8 < p.mdLen := by
      rw [hmd]; have := Nat.mul_le_mul_right p.a (show i + 1 ≤ p.k by omega); rw [Nat.succ_mul] at this
      omega
    simp only [Ix, ixv]
    have h1 := hb (i * p.a / 8 + 1) (by omega)
    have h2 := hb (i * p.a / 8 + 2) (by omega)
    rw [← Nat.add_assoc] at h1 h2
    rw [hb _ (by omega), h1, h2]
  have hIa₁ : ∀ i < p.k, Ix p s₁.mem S i < 2 ^ p.a := fun i _ => ix_lt _ _ _
  have hIa₂ : ∀ i < p.k, Ix p s₂.mem S i < 2 ^ p.a := fun i _ => ix_lt _ _ _
  refine (?_ : RelCT isa (fun x y => x = s₁ ∧ y = s₂) (Verify.forsPk p f) fun _ _ => True)
    _ _ _ _ _ _ ⟨rfl, rfl⟩ e₁ e₂ |>.1
  unfold Verify.forsPk
  refine relSeq (A₁ := (· = s₁)) (A₂ := (· = s₂))
    (B₁ := GI p s₁ S sig pk₁ a₁ (Ix p s₁.mem S) (nG p)) (B₂ := GI p s₂ S sig pk₂ a₂ (Ix p s₂.mem S) (nG p))
    (ct_entry hF fun x y ⟨ex, ey⟩ => by
      subst ex ey
      exact ⟨hsp, fun r hr => by simp only [List.mem_singleton] at hr; subst hr; rw [c₁.a0, c₂.a0]⟩)
    (fun u hu => by subst hu; exact WP.mono (entry_ok hF c₁ hE₁) fun t ⟨hK, h5⟩ => gi0 hF hK h5)
    (fun u hu => by subst hu; exact WP.mono (entry_ok hF c₂ hE₂) fun t ⟨hK, h5⟩ => gi0 hF hK h5) ?_
  refine relSeq (groups_rel hF hv4 hct4 hd4 hsp hI hIa₁ hIa₂)
    (fun u hu => wpLoop _ _ (groups_step hF hIa₁ hv4 hd4) (nG p) hu)
    (fun u hu => wpLoop _ _ (groups_step hF hIa₂ hv4 hd4) (nG p) hu) ?_
  refine relSeq (B₁ := FK p s₁ S sig pk₁ a₁ (Ix p s₁.mem S)) (B₂ := FK p s₂ S sig pk₂ a₂ (Ix p s₂.mem S))
    (pkFors_rel hF hv1 hct1 hd1 hsp)
    (fun u hu => WP.mono (pkFors_ok hF hv1 hd1 hu.1 hu.2) fun _ h => h.1)
    (fun u hu => WP.mono (pkFors_ok hF hv1 hd1 hu.1 hu.2) fun _ h => h.1) ?_
  exact ct_restore fun x y ⟨hx, hy⟩ => ⟨by rw [hx.sp, hy.sp, hsp], fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr; rw [hx.s2, hy.s2]⟩

end VG.Proof.SlhDsa.RISCV64.ForsPk
