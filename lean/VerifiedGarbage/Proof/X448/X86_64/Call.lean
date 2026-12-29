module

public import VerifiedGarbage.Proof.Framework.X86_64.Parts
public import VerifiedGarbage.Proof.Framework.X86_64.Outline
public import VerifiedGarbage.Impl.X448.X86_64.Call
public import VerifiedGarbage.Proof.X448.X86_64.Iter
public import VerifiedGarbage.Impl.X86_64Scal
public import VerifiedGarbage.Proof.Mont.X86_64.Reloc
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.Framework.X86_64.OutlineWords
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.X86_64.Inline
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Framework.X86_64.VecKeep
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.X86_64.Reduce

/-!
# X448 on x86-64: multiplications and squarings as functions

`baselineCall` and `adxCall` (`Impl/X448/X86_64/Call.lean`) are `FieldOk`, with
`rbx` and `rsi` too among the registers written: their code, with each
operand through a register put back at that register's offset, is the inline
code (`wp_unptr`), which the kernel checks for any operands at
once. `keepField` of such a field keeps those registers again.
-/

-- separate module: Ed448's point functions, which are to call the same functions, will import it
-- without `Main`.

@[expose] public section

namespace VG.Proof.X448.X86_64

open VG VG.X86_64 VG.Impl.X448.X86_64 VG.Proof.X448
open VG.Impl.Mont.X86_64 (mA mB reloc relocTo)
open VG.Proof.Weierstrass.X86_64.Mont (unptr PtrsAt keepsPtrs wp_unptr reloc_unptr)

/-- Code keeps a register that no instruction of it writes. -/
theorem WP.keepReg {l : List Instr} {rs : List Reg} (hk : l.all (keepsPtrs rs) = true) {r : Reg} (hr : r ∈ rs)
    {s : State} {Q : State → Prop} (h : WP isa (.block l) s Q) :
    WP isa (.block l) s fun t => Q t ∧ t.gpr r = s.gpr r := by
  obtain ⟨t, s', e, q⟩ := h
  refine ⟨t, s', e, q, Exec.gpr (fun i hi => ?_) e⟩
  have := List.all_eq_true.mp hk i (by simpa [instrs] using hi)
  simp only [keepsPtrs, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at this
  exact this.2 r hr

/-- A pointer in a register. -/
theorem ptr_ok (s : State) (r : Reg) (hr : r ≠ .rdi) {a : Nat} (ha : Slot a) :
    WP isa (.block (ptr r a)) s fun t => t.gpr r = t.gpr .rdi + BitVec.ofNat 64 a ∧ Keeps [r] s t := by
  have hs : (BitVec.ofNat 32 a).signExtend 64 = BitVec.ofNat 64 a := by
    have : a + 56 ≤ 1536 := ha
    rw [BitVec.signExtend_eq_setWidth_of_msb_false]
    · apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      omega_using [this]
    · rw [BitVec.msb_eq_decide, BitVec.toNat_ofNat]
      exact decide_eq_false (by omega_using [this])
  apply WP.of_runBlock
  simp only [ptr, runBlock_cons, runStep_some, runBlock_nil, reduceExec, execAlu, readSrc, Option.map_some,
    Option.bind_some, Option.some.injEq, exists_eq_left', RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, Ne.symm hr,
    ite_true, ite_false, hs]
  refine ⟨trivial, fun q hq => ?_, rfl, rfl, rfl⟩
  simp only [List.mem_singleton] at hq
  simp only [RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, hq, ite_false]

/-- A field operation after the registers `rs` of `wclob` are set. -/
theorem Op.of_keeps {base : Addr} {o : Nat} {s s₁ s' : State} {rs : List Reg} (h : Op base o s₁ s')
    (k : Keeps rs s s₁) (hrs : rs ⊆ wclob) : Op base o s s' wclob :=
  ⟨fun r hr => (h.gpr r fun hc => hr (wclob_sub hc)).trans (k.1 r fun hc => hr (hrs hc)), h.rd.trans k.2.2.1,
    h.wr.trans k.2.2.2, k.2.1 ▸ h.mem⟩

theorem Op.trans_keeps {base : Addr} {o : Nat} {s s₁ s' : State} {rs : List Reg} (h : Op base o s₁ s' wclob)
    (k : Keeps rs s s₁) (hrs : rs ⊆ wclob) : Op base o s s' wclob :=
  ⟨fun r hr => (h.gpr r hr).trans (k.1 r fun hc => hr (hrs hc)), h.rd.trans k.2.2.1,
    h.wr.trans k.2.2.2, k.2.1 ▸ h.mem⟩

/-! ## The baseline's -/

theorem mulBody_split : mulBody = reloc [(mA, .rsi), (mB, .rcx)] ((mulCore baseline mA mB).take 7) ++
    reloc [(mA, .rsi), (mB, .rcx)] ((mulCore baseline mA mB).drop 7) := by kernel_rfl

theorem mul_load (a b : Nat) : ((mulCore baseline mA mB).take 7).map (Instr.mapMem
    (unptr [(.rcx, b)] ∘ relocTo [(mA, .rsi), (mB, .rcx)])) = (mulCore baseline a b).take 7 := by kernel_rfl

theorem mul_rest (a b : Nat) : ((mulCore baseline mA mB).drop 7).map (Instr.mapMem
    (unptr [(.rsi, a)] ∘ relocTo [(mA, .rsi), (mB, .rcx)])) = (mulCore baseline a b).drop 7 := by kernel_rfl

theorem mul_loadKeep :
    (reloc [(mA, .rsi), (mB, .rcx)] ((mulCore baseline mA mB).take 7)).all (keepsPtrs [.rcx, .rsi, .rdi]) = true := by
  decide +kernel

theorem mul_restKeep :
    (reloc [(mA, .rsi), (mB, .rcx)] ((mulCore baseline mA mB).drop 7)).all (keepsPtrs [.rsi]) = true := by
  decide +kernel

theorem mul_split (o a b : Nat) : baseline.mul o a b =
    (mulCore baseline a b).take 7 ++ ((mulCore baseline a b).drop 7 ++ stores o W) := by kernel_rfl

theorem sqr_map (a : Nat) : (sqrCore baseline mA).map (Instr.mapMem
    (unptr [(.rsi, a)] ∘ relocTo [(mA, .rsi)])) = sqrCore baseline a := by kernel_rfl

theorem sqr_keep : sqrBody.all (keepsPtrs [.rsi]) = true := by decide +kernel

theorem sqr_split (o a : Nat) : baseline.sqr o a = sqrCore baseline a ++ stores o W := by kernel_rfl

theorem baselineCall_ok : FieldOk baselineCall wclob where
  a24 hs _ _ ho ha := WP.mono (baseline_ok.a24 hs ho ha) fun _ ⟨h, e⟩ =>
    ⟨h.of_keeps (rs := []) ⟨fun _ _ => rfl, rfl, rfl, rfl⟩ (List.nil_subset _), e⟩
  mul {s base} hs {o a b} ho ha hb := by
    rw [show baselineCall.mul o a b = ptr .rsi a ++ (ptr .rcx b ++ (mulBody ++ stores o W)) by
      simp only [baselineCall, List.append_assoc], WP.block_append_iff]
    refine WP.mono (ptr_ok s .rsi (by decide) ha) fun s₁ ⟨i₁, k₁⟩ => ?_
    rw [WP.block_append_iff]
    refine WP.mono (ptr_ok s₁ .rcx (by decide) hb) fun s₂ ⟨c₂, k₂⟩ => ?_
    have hs₂ := (hs.of_keeps k₁ (by decide)).of_keeps k₂ (by decide)
    have w := baseline_ok.mul hs₂ ho ha hb
    rw [mul_split, WP.block_append_iff, ← mul_load a b, ← reloc_unptr] at w
    rw [mulBody_split, List.append_assoc, WP.block_append_iff]
    refine WP.mono (WP.keepReg mul_loadKeep (r := .rdi) (by simp) (WP.keepReg mul_loadKeep (r := .rsi) (by simp)
      (wp_unptr (rs := [.rcx, .rsi, .rdi]) (by simp) _ mul_loadKeep (PtrsAt.one c₂) w)))
      fun s₃ ⟨⟨w₃, i₃⟩, d₃⟩ => ?_
    rw [WP.block_append_iff, ← mul_rest a b, ← reloc_unptr] at w₃
    have p₃ : PtrsAt [(.rsi, a)] s₃ := PtrsAt.one (by
      rw [i₃, d₃, k₂.1 _ (by decide), k₂.1 _ (by decide), i₁])
    rw [WP.block_append_iff]
    refine WP.mono (wp_unptr (rs := [.rsi]) (by simp) _ mul_restKeep p₃ w₃) fun s₄ w₄ =>
      WP.mono w₄ fun s' ⟨h, e⟩ => ?_
    refine ⟨(h.of_keeps k₂ (by decide)).trans_keeps k₁ (by decide), ?_⟩
    rw [e, k₂.2.1, k₁.2.1]
  sqr {s base} hs {o a} ho ha := by
    rw [show baselineCall.sqr o a = ptr .rsi a ++ (sqrBody ++ stores o W) by
      simp only [baselineCall, List.append_assoc], WP.block_append_iff]
    refine WP.mono (ptr_ok s .rsi (by decide) ha) fun s₁ ⟨i₁, k₁⟩ => ?_
    have w := baseline_ok.sqr (hs.of_keeps k₁ (by decide)) ho ha
    rw [sqr_split, WP.block_append_iff, ← sqr_map a, ← reloc_unptr] at w
    rw [WP.block_append_iff]
    refine WP.mono (wp_unptr (rs := [.rsi]) (by simp) _ sqr_keep (PtrsAt.one i₁) w) fun s₂ w₂ =>
      WP.mono w₂ fun s' ⟨h, e⟩ => ?_
    exact ⟨h.of_keeps k₁ (by decide), by rw [e, k₁.2.1]⟩

/-! ## BMI2 and ADX's -/

theorem mulX_map (a b : Nat) : (mulCore adx mA mB).map (Instr.mapMem
    (unptr [(.rsi, a), (.rbx, b)] ∘ relocTo [(mA, .rsi), (mB, .rbx)])) = mulCore adx a b := by kernel_rfl

theorem mulX_keep : mulXBody.all (keepsPtrs [.rsi, .rbx]) = true := by decide +kernel

theorem mulX_split (o a b : Nat) : adx.mul o a b = mulCore adx a b ++ stores o W := by kernel_rfl

theorem sqrX_map (a : Nat) : (sqrCore adx mA).map (Instr.mapMem
    (unptr [(.rsi, a)] ∘ relocTo [(mA, .rsi)])) = sqrCore adx a := by kernel_rfl

theorem sqrX_keep : sqrXBody.all (keepsPtrs [.rsi]) = true := by decide +kernel

theorem sqrX_split (o a : Nat) : adx.sqr o a = sqrCore adx a ++ stores o W := by kernel_rfl

theorem adxCall_ok (hf : FieldOk adx) : FieldOk adxCall wclob where
  a24 hs _ _ ho ha := WP.mono (hf.a24 hs ho ha) fun _ ⟨h, e⟩ =>
    ⟨h.of_keeps (rs := []) ⟨fun _ _ => rfl, rfl, rfl, rfl⟩ (List.nil_subset _), e⟩
  mul {s base} hs {o a b} ho ha hb := by
    rw [show adxCall.mul o a b = ptr .rsi a ++ (ptr .rbx b ++ (mulXBody ++ stores o W)) by
      simp only [adxCall, List.append_assoc], WP.block_append_iff]
    refine WP.mono (ptr_ok s .rsi (by decide) ha) fun s₁ ⟨i₁, k₁⟩ => ?_
    rw [WP.block_append_iff]
    refine WP.mono (ptr_ok s₁ .rbx (by decide) hb) fun s₂ ⟨b₂, k₂⟩ => ?_
    have w := hf.mul ((hs.of_keeps k₁ (by decide)).of_keeps k₂ (by decide)) ho ha hb
    rw [mulX_split, WP.block_append_iff, ← mulX_map a b, ← reloc_unptr] at w
    rw [WP.block_append_iff]
    refine WP.mono (wp_unptr (rs := [.rsi, .rbx]) (by simp) _ mulX_keep
      (PtrsAt.two (by rw [k₂.1 _ (by decide), k₂.1 _ (by decide), i₁]) b₂) w) fun s₃ w₃ =>
      WP.mono w₃ fun s' ⟨h, e⟩ => ?_
    refine ⟨(h.of_keeps k₂ (by decide)).trans_keeps k₁ (by decide), ?_⟩
    rw [e, k₂.2.1, k₁.2.1]
  sqr {s base} hs {o a} ho ha := by
    rw [show adxCall.sqr o a = ptr .rsi a ++ (sqrXBody ++ stores o W) by
      simp only [adxCall, List.append_assoc], WP.block_append_iff]
    refine WP.mono (ptr_ok s .rsi (by decide) ha) fun s₁ ⟨i₁, k₁⟩ => ?_
    have w := hf.sqr (hs.of_keeps k₁ (by decide)) ho ha
    rw [sqrX_split, WP.block_append_iff, ← sqrX_map a, ← reloc_unptr] at w
    rw [WP.block_append_iff]
    refine WP.mono (wp_unptr (rs := [.rsi]) (by simp) _ sqrX_keep (PtrsAt.one i₁) w) fun s₂ w₂ =>
      WP.mono w₂ fun s' ⟨h, e⟩ => ?_
    exact ⟨h.of_keeps k₁ (by decide), by rw [e, k₁.2.1]⟩

/-! ## The registers kept -/

theorem keepOp {base : Addr} {o : Nat} {l : List Instr} (hv : scalCode (.block l) = true) {s : State}
    {Q : Mem → Mem → Prop} (hs : Scr s base) (h : ∀ {s : State}, Scr s base → WP isa (.block l) s fun s' =>
      Op base o s s' wclob ∧ Q s.mem s'.mem) :
    WP isa (.block (keepIn ++ l ++ keepOut)) s fun s' => Op base o s s' ∧ Q s.mem s'.mem := by
  rw [List.append_assoc, WP.block_append_iff]
  refine WP.mono (keepIn_ok s) fun s₁ ⟨g₁, m₁, rd₁, wr₁, x6, x7⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (WP.vecKeep hv (h ⟨by rw [g₁]; exact hs.rdi, by rw [wr₁]; exact hs.wr, hs.nowrap⟩))
    fun s₂ ⟨⟨hO, hQ⟩, x₂, _⟩ => ?_
  refine WP.mono (keepOut_ok s₂) fun s₃ ⟨b₃, i₃, k₃⟩ => ?_
  refine ⟨⟨fun r hr => ?_, by rw [k₃.2.2.1, hO.rd, rd₁], by rw [k₃.2.2.2, hO.wr, wr₁], by
    rw [k₃.2.1, ← m₁]; exact hO.mem⟩, by rw [k₃.2.1, ← m₁]; exact hQ⟩
  by_cases h1 : r = .rbx
  · subst h1; rw [b₃, x₂, x6]
  by_cases h2 : r = .rsi
  · subst h2; rw [i₃, x₂, x7]
  rw [k₃.1 r (by simp [h1, h2]), hO.gpr r (by simp [wclob, hr, h1, h2]), g₁]

/-- What the kernel evaluates of a field's code: it writes no vector register. -/
structure FieldScal (fld : Field) : Prop where
  mul : ∀ o a b, scalCode (.block (fld.mul o a b)) = true
  sqr : ∀ o a, scalCode (.block (fld.sqr o a)) = true
  ops : scalCode (.block (opsList fld)) = true

theorem keepField_ok {fld : Field} (hf : FieldOk fld wclob) (hv : FieldScal fld)
    (ha : ∀ {s : State} {base : Addr}, Scr s base → ∀ {o a : Nat}, Slot o → Slot a →
      WP isa (.block (fld.a24 o a)) s fun s' => Op base o s s' ∧ F s'.mem base o = Spec.X448.a24 * F s.mem base a) :
    FieldOk (keepField fld) where
  mul hs _ _ _ ho ha hb := keepOp (hv.mul _ _ _) (Q := fun m m' => F m' _ _ = F m _ _ * F m _ _) hs fun hs => hf.mul hs ho ha hb
  sqr hs _ _ ho ha := keepOp (hv.sqr _ _) (Q := fun m m' => F m' _ _ = F m _ _ * F m _ _) hs fun hs => hf.sqr hs ho ha
  a24 := ha

theorem baselineCall_scal : FieldScal baselineCall where
  mul o a b := by kernel_rfl
  sqr o a := by kernel_rfl
  ops := by decide +kernel

theorem adxCall_scal : FieldScal adxCall where
  mul o a b := by kernel_rfl
  sqr o a := by kernel_rfl
  ops := by decide +kernel

/-! ## The functions, called -/

theorem baselineParts_flat : baselineParts.flat = baselineCall := by
  simp only [PartField.flat, baselineParts, baselineCall, flatParts, Part.flat, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.append_assoc]

theorem adxParts_flat : adxParts.flat = adxCall := by
  simp only [PartField.flat, adxParts, adxCall, flatParts, Part.flat, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.append_assoc]

theorem keep_flat (G : PartField) : G.keep.flat = keepField G.flat := by
  simp only [PartField.keep, PartField.flat, keepField, flatParts, Part.flat, List.flatMap_cons, List.flatMap_nil,
    List.flatMap_append, List.append_nil, List.cons_append, List.append_assoc]

theorem items_flat (G : PartField) (is : List FItem) :
    flatParts (is.flatMap (FItem.parts G)) = flatItems G.flat is := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    rw [List.flatMap_cons, flatParts, List.flatMap_append, ← flatParts, ← flatParts, ih, flatItems, flatItems,
      List.flatMap_cons]
    congr 1
    cases i <;> simp only [FItem.parts, FItem.flat, PartField.flat, flatParts, Part.flat, List.flatMap_cons,
      List.flatMap_nil, List.append_nil]

/-- Pieces with their multiplications called run as in place. -/
theorem callItems_same (G : PartField) (is : List FItem) :
    SameRuns (blockItems G.flat is) (callItems G is).inlineAll := by
  rw [blockItems, ← items_flat]
  exact SameRuns.callParts _

theorem shared_ok : ∀ f ∈ shared, f.Ok := by
  intro f hf
  simp only [shared, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl <;> exact Proof.Outline.X86_64.fixed_ok

theorem x448With_same {F Fc : Field} {G : PartField} (h : G.flat = Fc) (suffix : String) :
    SameRuns (x448Flat F Fc suffix).inlineAll (x448With F G suffix).inlineAll := by
  subst h
  have r := @SameRuns.refl
  have e : SameRuns (blockItems (keepField G.flat) finishItems) (callItems G.keep finishItems).inlineAll := by
    rw [← keep_flat]; exact callItems_same _ _
  exact SameRuns.trans (b := (x448Of G.keep.flat (ladderCall G.flat ("vg_x448_ladder" ++ suffix) (callItems G))
      (invertCall F ("vg_gf448_r64_sqn_mul" ++ suffix)) (callItems G.keep)).inlineAll)
    ((r _).seq ((r _).seq ((r _).seq (((r _).seq (callItems_same G _).loop).seq ((r _).seq ((r _).seq e))))))
    (SameRuns.outline (fun _ _ h => absurd h List.not_mem_nil) shared_ok _)

theorem x448BaseWith_same {F Fc : Field} {G : PartField} (h : G.flat = Fc) (suffix : String) :
    SameRuns (x448BaseFlat F Fc suffix).inlineAll (x448BaseWith F G suffix).inlineAll := by
  subst h
  have r := @SameRuns.refl
  have e : SameRuns (blockItems (keepField G.flat) finishItems) (callItems G.keep finishItems).inlineAll := by
    rw [← keep_flat]; exact callItems_same _ _
  exact SameRuns.trans (b := (x448BaseOf G.keep.flat (ladderCall G.flat ("vg_x448_ladder" ++ suffix) (callItems G))
      (invertCall F ("vg_gf448_r64_sqn_mul" ++ suffix)) (callItems G.keep)).inlineAll)
    ((r _).seq ((r _).seq ((r _).seq (((r _).seq (callItems_same G _).loop).seq ((r _).seq ((r _).seq e))))))
    (SameRuns.outline (fun _ _ h => absurd h List.not_mem_nil) shared_ok _)

end VG.Proof.X448.X86_64
