module

public import VerifiedGarbage.Proof.Framework.X86.StackRoom
public import VerifiedGarbage.Proof.Dsa.ParameterPublic
public import VerifiedGarbage.Proof.Dsa.X86.Generation.Instances
public import VerifiedGarbage.Proof.Dsa.X86.Generation.Correct
public import VerifiedGarbage.Proof.Dsa.X86.Generation.SearchCT
import VerifiedGarbage.Proof.Dsa.X86.Generation.Geo
import VerifiedGarbage.Proof.Dsa.X86.Generation.Q
import VerifiedGarbage.Proof.Framework.KernelRfl
public import VerifiedGarbage.Proof.Framework.QualifiedName
import VerifiedGarbage.Proof.Framework.RelCTAssoc
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Sig
public import VerifiedGarbage.Proof.Framework.ConstMem
import VerifiedGarbage.Proof.Dsa.X86.ProbablePrime.ABIEntry
public import VerifiedGarbage.Impl.Dsa.X86.Generation
public import VerifiedGarbage.Proof.Framework.X86.Call
import VerifiedGarbage.Proof.Framework.X86.CallWith
import VerifiedGarbage.Proof.Framework.X86.CallBody
import VerifiedGarbage.Proof.Dsa.X86.PowCallFrame
import VerifiedGarbage.Proof.RsaKeyGen.X86.KeyNoSpBase
public import VerifiedGarbage.Proof.Variants.Sha1.X86
public import VerifiedGarbage.Proof.Variants.Sha256.X86
public import VerifiedGarbage.Proof.Framework.X86.KeepFp
public import VerifiedGarbage.Proof.RsaKeyGen.X86.CandidateNoSpLoop

/-! ### `Dsa.X86.Generation.TopCT`, which only this module used -/

section

/-! ### `Dsa.X86.Generation.FinishCT`, which only this module used -/

section

/-! # Two runs of one geometry's search and result leak the same -/

@[expose] public section
namespace VG.Proof.Dsa.X86.Generation
open VG VG.X86 VG.X86.Wp VG.Proof.Mont VG.Proof.Mont.X86 VG.Proof.Dsa.X86
open VG.Impl.Dsa.X86.Generation
open VG.Impl.Mont.X86 (sc at_)

/-- The pointers and the count of a copy or a clearing of `out`. -/
def outPins (E : Env) (src : Reg) (n : Nat) (r : Reg) : BitVec 32 :=
  if r = src then E.base.setWidth 32 + BitVec.ofNat 32 sPk
  else if r = .ebx ∨ r = .esi then E.out.setWidth 32
  else if r = .ecx then BitVec.ofNat 32 n
  else if r = .eax then 0
  else baseVal E r

/-- A part of one geometry's code whose trace depends on `esp` and `edi`, and in the shared
body on its arguments. -/
theorem both_S {α : Type} {Φ : α → State → Prop} {E : Env} (v : E.Valid) (hb : ∀ a s, Φ a s → Base E s)
    {S : Sel} (hSel : S.isSome = E.dyn) {c : Prog isa}
    (hc : RelCT isa (VG.X86.Taint.Agree (τS S.isSome [.esp, .edi])) c fun _ _ => True) :
    RelCT isa (Both Φ) c fun _ _ => True :=
  both_agreeS v (fun a s h => (hb a s h).argsOk) [.esp, .edi] (fun _ => baseVal E) (fun a s h => base_pins (hb a s h))
    (by rw [← hSel]; exact hc)

theorem outPart_ct {g : Geo} (_G : GeoOk g) {E : Env} (v : E.Valid) (hp : E.pLen = g.pLen) (hq : E.qLen = g.qLen)
    {S : Sel} (hSel : S.isSome = E.dyn) :
    RelCT isa (Both fun (o : COut) t => Base E t ∧ SRes E g t.mem o) (g.outPart S) fun _ _ => True := by
  have sz := v.size_ge
  obtain hb : ∀ (o : COut) t, Base E t ∧ SRes E g t.mem o → Base E t := fun _ _ h => h.1
  obtain rs : ∀ x, Base E x → readSrc x (VG.Impl.Dsa.X86.Generation.sz S.isSome iOut (2 * g.pLen + g.qLen)) =
      some (BitVec.ofNat 32 (2 * g.pLen + g.qLen)) := fun x B => by
    rw [hSel]; exact B.szRead v (by decide) fun hd => (argVals v hp hq hd).out
  unfold Geo.outPart
  simp only [seqs]
  refine cmpF_ct (o := fStatus) (v := 1) (by simp only [fStatus, hdr]; omega_using [sz]) (by decide) stOf hb
    (fun o t h => h.2.status) (fun o => by rcases o with _ | _ | _ <;> simp [stOf]) ?_ ?_
  · -- p||q||g out.
    refine RelCT.seq (both_post (Ψ := fun _ t => ∀ r ∈ [Reg.esp, .edi, .ebx, .esi, .ecx],
        t.gpr r = outPins E .esi (2 * g.pLen + g.qLen) r)
      (both_S v (fun _ _ h => h.1.base hb) hSel (by
        cases S
        · exact tcheckE _ _ (.block ([.mov .ebx (.mem (sc 0))] ++ scr .esi 0 ++ [.mov .ecx (.imm 0)])) (by kernel_rfl)
            (by decide +kernel) (by decide +kernel)
        · exact tcheckEA _ _ (.block ([.mov .ebx (.mem (sc 0))] ++ scr .esi 0 ++ [.mov .ecx (VG.Impl.Dsa.X86.Generation.sz true iOut 0)]))
            (by kernel_rfl) (by decide +kernel) (by decide +kernel))) fun R t h => ?_)
      (both_agree _ _ (fun _ _ h => h) (tcheck _ _ (by decide +kernel)))
    obtain B := h.1.base hb
    refine ld_ok B.scr (r := .ebx) (d := fOut) (by simp only [fOut, hdr]; omega_using [sz]) fun t₂ u₂ =>
      scr_ok fun t₃ e₃ g₃ m₃ rd₃ wr₃ _ => wp_movS ((readSrc_sz_congr (by rw [g₃ _ (by decide), u₂.other _ (by decide)])
        (by rw [m₃, u₂.mem]) (by rw [rd₃, u₂.rd]) (by rw [wr₃, u₂.wr])).trans (rs t B)) fun t₄ u₄ _ => WP.block_nil ?_
    obtain pins := base_pins B
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · rw [u₄.other _ (by decide), g₃ _ (by decide), u₂.other _ (by decide)]; exact pins _ (by simp)
    · rw [u₄.other _ (by decide), g₃ _ (by decide), u₂.other _ (by decide)]; exact pins _ (by simp)
    · rw [u₄.other _ (by decide), g₃ _ (by decide), u₂.gpr, B.outW]; rfl
    · rw [u₄.other _ (by decide), e₃, u₂.other _ (by decide), B.edi]; rfl
    · rw [u₄.gpr]; rfl
  · -- Zeros out.
    refine RelCT.seq (both_post (Ψ := fun _ t => ∀ r ∈ [Reg.esp, .edi, .esi, .ecx, .eax],
        t.gpr r = outPins E .edx (2 * g.pLen + g.qLen) r)
      (both_S v (fun _ _ h => h.1.base hb) hSel (by
        cases S
        · exact tcheckE _ _ (.block [.mov .esi (.mem (sc 0)), .mov .ecx (.imm 0), .mov .eax (.imm 0)]) (by kernel_rfl)
            (by decide +kernel) (by decide +kernel)
        · exact tcheckEA _ _ (.block [.mov .esi (.mem (sc 0)), .mov .ecx (VG.Impl.Dsa.X86.Generation.sz true iOut 0), .mov .eax (.imm 0)])
            (by kernel_rfl) (by decide +kernel) (by decide +kernel))) fun R t h => ?_)
      (both_agree _ _ (fun _ _ h => h) (tcheck _ _ (by decide +kernel)))
    obtain B := h.1.base hb
    refine ld_ok B.scr (r := .esi) (d := fOut) (by simp only [fOut, hdr]; omega_using [sz]) fun t₂ u₂ =>
      wp_movS ((readSrc_sz_congr (u₂.other _ (by decide)) u₂.mem u₂.rd u₂.wr).trans (rs t B)) fun t₃ u₃ _ =>
        wp_movi fun t₄ u₄ => WP.block_nil ?_
    obtain pins := base_pins B
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · rw [u₄.other _ (by decide), u₃.other _ (by decide), u₂.other _ (by decide)]; exact pins _ (by simp)
    · rw [u₄.other _ (by decide), u₃.other _ (by decide), u₂.other _ (by decide)]; exact pins _ (by simp)
    · rw [u₄.other _ (by decide), u₃.other _ (by decide), u₂.gpr, B.outW]; rfl
    · rw [u₄.other _ (by decide), u₃.gpr]; rfl
    · rw [u₄.gpr]; rfl

/-- `esp`, `edi` and `ebx` the pointer `P`. -/
def ptrPins (E : Env) (P : Addr) (r : Reg) : BitVec 32 := if r = .ebx then P.setWidth 32 else baseVal E r

/-- The words of `state` and `used`: each block's stores go through `ebx`,
which the block before loaded with the same pointer in both runs. -/
theorem results_ct {E : Env} (v : E.Valid) {α : Type} {Φ : α → State → Prop} (hb : ∀ a t, Φ a t → Base E t)
    (u val : Nat) : RelCT isa (Both Φ) (Geo.results u val) fun _ _ => True := by
  have sz := v.size_ge
  have nw := v.scratchFit
  have sf := v.stFit
  unfold Geo.results
  simp only [seqs]
  refine RelCT.seq (both_post (Ψ := fun _ t => Base E t ∧ ∀ r ∈ [Reg.esp, .edi, .ebx], t.gpr r = ptrPins E E.stP r)
    (both_agree [.esp, .edi] (fun _ => baseVal E) (fun a t h => base_pins (hb a t h))
      (tcheckE _ _ (.block [.mov .ebx (.mem (sc 0))]) (by kernel_rfl) (by decide +kernel) (by decide +kernel)))
    fun a t h => ?_) ?_
  · have B := hb a t h
    refine ld_ok B.scr (r := .ebx) (d := fStP) (by simp only [fStP, hdr]; omega_using [sz]) fun t₁ u₁ => WP.block_nil ?_
    refine ⟨B.regs u₁.mem (u₁.other _ (by decide)) (u₁.other _ (by decide)) u₁.rd u₁.wr u₁.syms, fun r hr => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · rw [u₁.other _ (by decide)]; exact base_pins B _ (by simp)
    · rw [u₁.other _ (by decide)]; exact base_pins B _ (by simp)
    · rw [u₁.gpr, B.stPW]; rfl
  refine RelCT.seq (both_post (Ψ := fun _ t => Base E t ∧ ∀ r ∈ [Reg.esp, .edi, .ebx], t.gpr r = ptrPins E E.usedP r)
    (both_agree [.esp, .edi, .ebx] (fun _ => ptrPins E E.stP) (fun a t h => h.2)
      (tcheckE _ _ (.block [.store (at_ .ebx 0) .edx, .store (at_ .ebx 0) .ecx, .mov .eax (.imm 0),
        .store (at_ .ebx 0) .eax, .store (at_ .ebx 0) .eax, .mov .ebx (.mem (sc 0))]) (by kernel_rfl)
        (by decide +kernel) (by decide +kernel))) fun a t h => ?_) ?_
  · obtain ⟨B, P⟩ := h
    obtain b₀ : t.gpr .ebx = E.stP.setWidth 32 := P .ebx (by simp)
    obtain cS : ∀ d, d + 4 ≤ 32 → E.stRegion.Contains (E.stP + BitVec.ofNat 64 d) 4 :=
      fun d h => Offset.contains_base _ h (by omega_using [h])
    refine stB_ok (P := E.stP) (d := 0) b₀ (by omega_using [sf]) B.stW (cS 0 (by omega_using [])) fun t₂ M₂ => ?_
    refine stB_ok (P := E.stP) (d := 24) (by rw [M₂.gpr]; exact b₀) (by omega_using [sf]) (by rw [M₂.wr]; exact B.stW)
      (cS 24 (by omega_using [])) fun t₃ M₃ => wp_movi fun t₄ u₄ => ?_
    obtain b₄ : t₄.gpr .ebx = E.stP.setWidth 32 := by rw [u₄.other _ (by decide), M₃.gpr, M₂.gpr, b₀]
    refine stB_ok (P := E.stP) (d := 4) b₄ (by omega_using [sf]) (by rw [u₄.wr, M₃.wr, M₂.wr]; exact B.stW)
      (cS 4 (by omega_using [])) fun t₅ M₅ => ?_
    refine stB_ok (P := E.stP) (d := 28) (by rw [M₅.gpr]; exact b₄) (by omega_using [sf])
      (by rw [M₅.wr, u₄.wr, M₃.wr, M₂.wr]; exact B.stW) (cS 28 (by omega_using [])) fun t₆ M₆ => ?_
    obtain F₆ : Frame [E.stRegion] t.mem t₆.mem := by
      rw [M₆.mem, M₅.mem, u₄.mem, M₃.mem, M₂.mem]
      exact ((((Frame.refl _ _).writeW List.mem_cons_self _ (cS 0 (by omega_using []))).writeW List.mem_cons_self _
        (cS 24 (by omega_using []))).writeW List.mem_cons_self _ (cS 4 (by omega_using []))).writeW List.mem_cons_self _
        (cS 28 (by omega_using []))
    obtain edi₆ : t₆.gpr .edi = t.gpr .edi := by
      rw [M₆.gpr, M₅.gpr, u₄.other _ (by decide), M₃.gpr, M₂.gpr]
    obtain esp₆ : t₆.gpr .esp = t.gpr .esp := by
      rw [M₆.gpr, M₅.gpr, u₄.other _ (by decide), M₃.gpr, M₂.gpr]
    obtain B₆ := B.frame v F₆ (fun r hr => by
      obtain rfl := List.mem_singleton.mp hr
      exact ⟨(v.stFar _ List.mem_cons_self).symm, (v.stFar _ (by simp)).symm, (v.stFar _ (by simp)).symm⟩)
      (fun hd r hr => by obtain rfl := List.mem_singleton.mp hr; exact B.argsWr hd _ B.stW) edi₆ esp₆
      (by rw [M₆.rd, M₅.rd, u₄.rd, M₃.rd, M₂.rd]) (by rw [M₆.wr, M₅.wr, u₄.wr, M₃.wr, M₂.wr])
      (by rw [M₆.syms, M₅.syms, u₄.syms, M₃.syms, M₂.syms])
    refine ld_ok B₆.scr (r := .ebx) (d := fUsedP) (by simp only [fUsedP, hdr]; omega_using [sz]) fun t₇ u₇ => WP.block_nil ?_
    refine ⟨B₆.regs u₇.mem (u₇.other _ (by decide)) (u₇.other _ (by decide)) u₇.rd u₇.wr u₇.syms, fun r hr => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · rw [u₇.other _ (by decide)]; exact base_pins B₆ _ (by simp)
    · rw [u₇.other _ (by decide)]; exact base_pins B₆ _ (by simp)
    · rw [u₇.gpr, B₆.usedPW]; rfl
  exact both_agree [.esp, .edi, .ebx] (fun _ => ptrPins E E.usedP) (fun a t h => h.2)
    (tcheckE _ _ (.block [.store (at_ .ebx 0) .eax, .mov .eax (.mem (sc 0)), .store (at_ .ebx 0) .eax,
      .mov .eax (.imm 0)]) (by kernel_rfl) (by decide +kernel) (by decide +kernel))

/-- `edx` and `ecx` zero, then the words. -/
theorem zeroResults_ct {E : Env} (v : E.Valid) {α : Type} {Φ : α → State → Prop} (hb : ∀ a t, Φ a t → Base E t)
    (u val : Nat) :
    RelCT isa (Both Φ) (.seq (.block [.mov .edx (.imm 0), .mov .ecx (.imm 0)]) (Geo.results u val))
      fun _ _ => True :=
  RelCT.seq (both_post (Ψ := fun _ t => Base E t)
    (both_agree [.esp, .edi] (fun _ => baseVal E) (fun a t h => base_pins (hb a t h)) (tcheck _ _ (by decide +kernel)))
    fun a t h => wp_movi fun t₁ u₁ => wp_movi fun t₂ u₂ => WP.block_nil ((hb a t h).regs (by rw [u₂.mem, u₁.mem])
      (by rw [u₂.other _ (by decide), u₁.other _ (by decide)]) (by rw [u₂.other _ (by decide), u₁.other _ (by decide)])
      (by rw [u₂.rd, u₁.rd]) (by rw [u₂.wr, u₁.wr]) (by rw [u₂.syms, u₁.syms]))) (results_ct v (fun _ _ h => h) u val)

/-- The request after `rand` ran out: its branches are on the octets left. -/
theorem ranOut_ct {g : Geo} (G : GeoOk g) {E : Env} (v : E.Valid) (hp : E.pLen = g.pLen) (hq : E.qLen = g.qLen)
    {S : Sel} (hSel : S.isSome = E.dyn) :
    RelCT isa (Both fun (a : Nat × Nat) t => Base E t ∧
      t.mem.readW (off E.base fC) 32 = BitVec.ofNat 32 a.2 ∧ a.2 ≤ E.witLen) (g.ranOut S) fun _ _ => True := by
  have sz := v.size_ge
  have bd := G.bounds
  have wl := v.witLen32
  obtain budget : g.budget < 2 ^ 32 := by simp only [Geo.budget]; omega_using [bd]
  obtain lb : 256 * g.pLen < 2 ^ 32 := by omega_using [bd]
  obtain rsz : ∀ {i w : Nat}, i < 14 → (E.dyn = true → E.argVal i = w) → ∀ x, Base E x →
      readSrc x (VG.Impl.Dsa.X86.Generation.sz S.isSome i w) = some (BitVec.ofNat 32 w) :=
    fun hi hw x B => by rw [hSel]; exact B.szRead v hi hw
  obtain rMin := rsz (i := iMin) (w := 256 * g.pLen) (by decide) (fun hd => (argVals v hp hq hd).min)
  obtain rBud := rsz (i := iBud) (w := g.budget) (by decide) (fun hd => (argVals v hp hq hd).bud)
  unfold Geo.ranOut
  simp only [seqs]
  -- The octets left, compared with the budget.
  refine RelCT.seq (both_post (Ψ := fun (a : Nat × Nat) t => Base E t ∧
      t.gpr .eax = BitVec.ofNat 32 (E.witLen - a.2) ∧ isa.eval .b t = some (decide (E.witLen - a.2 < g.budget)))
    (both_S v (fun a t h => h.1) hSel ?_) fun a t h => ?_) ?_
  · cases S
    · rcases G.lengths with ⟨h₁, _⟩ | ⟨h₁, _⟩ | ⟨h₁, _⟩ <;> simp only [Geo.budget, h₁] <;>
        exact tcheck _ _ (by decide +kernel)
    · exact tcheckEA _ _ (.block (Geo.avail ++ [.alu .cmp .eax (VG.Impl.Dsa.X86.Generation.sz true iBud 0)])) (by kernel_rfl)
        (by decide +kernel) (by decide +kernel)
  · rw [← List.append_nil (Geo.avail ++ _), List.append_assoc]
    exact availCmpS_ok v h.1 h.2.1 h.2.2 budget (rBud _ h.1) fun t' g' m' rd' wr' sy' e' c' =>
      WP.block_nil ⟨h.1.regs m' (g' _ (by decide) (by decide)) (g' _ (by decide) (by decide)) rd' wr' sy', e', c'⟩
  refine both_ite (fun a => decide (E.witLen - a.2 < g.budget)) (fun a t h => h.2.2) ?_
    (zeroResults_ct v (fun a t h => h.1.1) _ _)
  -- At least `256 p_len`.
  refine RelCT.seq (both_post (Ψ := fun (a : Nat × Nat) t => Base E t ∧
      t.gpr .eax = BitVec.ofNat 32 (E.witLen - a.2) ∧ E.witLen - a.2 < g.budget ∧
      isa.eval .b t = some (decide (E.witLen - a.2 < 256 * g.pLen)))
    (both_S v (fun a t h => h.1.1) hSel ?_) fun a t h => ?_) ?_
  · cases S
    · rcases G.lengths with ⟨h₁, _⟩ | ⟨h₁, _⟩ | ⟨h₁, _⟩ <;> simp only [h₁] <;> exact tcheck _ _ (by decide +kernel)
    · exact tcheckEA _ _ (.block [.alu .cmp .eax (VG.Impl.Dsa.X86.Generation.sz true iMin 0)]) (by kernel_rfl) (by decide +kernel)
        (by decide +kernel)
  · have lt : E.witLen - a.2 < g.budget := of_decide_eq_true h.2
    refine wp_cmpSb (rMin _ h.1.1) fun t₁ f₁ c₁ => WP.block_nil ⟨h.1.1.regs f₁.mem (by rw [f₁.gpr]) (by rw [f₁.gpr])
      f₁.rd f₁.wr f₁.syms, by rw [f₁.gpr]; exact h.1.2.1, lt, ?_⟩
    show t₁.cf = _
    rw [c₁, h.1.2.1, toNat_ofNat_lt (by omega_using [wl]), toNat_ofNat_lt lb]
  refine RelCT.seq (both_post (Ψ := fun (a : Nat × Nat) t => Base E t ∧
      t.gpr .eax = BitVec.ofNat 32 (max (E.witLen - a.2) (256 * g.pLen)) ∧ E.witLen - a.2 < g.budget)
    (both_ite (fun a => decide (E.witLen - a.2 < 256 * g.pLen)) (fun a t h => h.2.2.2)
      (both_S v (fun a t h => h.1.1) hSel (by
        cases S
        · exact tcheckE _ _ (.block [.mov .eax (.imm 0)]) (by kernel_rfl) (by decide +kernel) (by decide +kernel)
        · exact tcheckEA _ _ (.block [.mov .eax (VG.Impl.Dsa.X86.Generation.sz true iMin 0)]) (by kernel_rfl) (by decide +kernel)
            (by decide +kernel)))
      (RelCT.block_nil fun _ _ _ => trivial)) fun a t h => ?_) ?_
  · refine WP.ite _ h.2.2.2 (fun hl => wp_movS (rMin _ h.1) fun t₁ u₁ _ => WP.block_nil ⟨h.1.regs u₁.mem
      (u₁.other _ (by decide)) (u₁.other _ (by decide)) u₁.rd u₁.wr u₁.syms, ?_, h.2.2.1⟩)
      (fun hl => WP.block_nil ⟨h.1, ?_, h.2.2.1⟩)
    · rw [u₁.gpr, Nat.max_eq_right (by have := of_decide_eq_true hl; omega_using [this])]
    · rw [h.2.1, Nat.max_eq_left (by have := of_decide_eq_false hl; omega_using [this])]
  -- Twice, at most the budget.
  refine RelCT.seq (both_post (Ψ := fun (a : Nat × Nat) t => Base E t ∧
      isa.eval .b t = some (decide (2 * max (E.witLen - a.2) (256 * g.pLen) < g.budget)))
    (both_S v (fun a t h => h.1) hSel ?_) fun a t h => ?_) ?_
  · cases S
    · rcases G.lengths with ⟨h₁, _⟩ | ⟨h₁, _⟩ | ⟨h₁, _⟩ <;> simp only [Geo.budget, h₁] <;>
        exact tcheck _ _ (by decide +kernel)
    · exact tcheckEA _ _ (.block [.alu .add .eax (.reg .eax), .alu .cmp .eax (VG.Impl.Dsa.X86.Generation.sz true iBud 0)]) (by kernel_rfl)
        (by decide +kernel) (by decide +kernel)
  · have mx : max (E.witLen - a.2) (256 * g.pLen) < 2 ^ 31 := by
      have := h.2.2; simp only [Geo.budget] at this; omega_using [bd, this]
    refine wp_add fun t₁ u₁ _ => wp_cmpSb (rBud _ (h.1.regs u₁.mem (u₁.other _ (by decide)) (u₁.other _ (by decide))
      u₁.rd u₁.wr u₁.syms)) fun t₂ f₂ c₂ => WP.block_nil ⟨h.1.regs (by rw [f₂.mem, u₁.mem])
      (by rw [f₂.gpr, u₁.other _ (by decide)]) (by rw [f₂.gpr, u₁.other _ (by decide)]) (by rw [f₂.rd, u₁.rd])
      (by rw [f₂.wr, u₁.wr]) (by rw [f₂.syms, u₁.syms]), ?_⟩
    show t₂.cf = _
    obtain a₁ : t₁.gpr .eax = BitVec.ofNat 32 (2 * max (E.witLen - a.2) (256 * g.pLen)) := by
      rw [u₁.gpr, h.2.1, ← BitVec.ofNat_add]; congr 1; omega_using []
    rw [c₂, a₁, toNat_ofNat_lt (by omega_using [mx]), toNat_ofNat_lt budget]
  refine RelCT.seq (both_post (Ψ := fun _ t => Base E t)
    (both_ite (fun a => decide (2 * max (E.witLen - a.2) (256 * g.pLen) < g.budget)) (fun a t h => h.2)
      (RelCT.block_nil fun _ _ _ => trivial)
      (both_S v (fun a t h => h.1.1) hSel (by
        cases S
        · exact tcheckE _ _ (.block [.mov .eax (.imm 0)]) (by kernel_rfl) (by decide +kernel) (by decide +kernel)
        · exact tcheckEA _ _ (.block [.mov .eax (VG.Impl.Dsa.X86.Generation.sz true iBud 0)]) (by kernel_rfl) (by decide +kernel)
            (by decide +kernel))))
    fun a t h => ?_) ?_
  · exact WP.ite _ h.2 (fun _ => WP.block_nil h.1) (fun _ => wp_movS (rBud _ h.1) fun t₁ u₁ _ => WP.block_nil
      (h.1.regs u₁.mem (u₁.other _ (by decide)) (u₁.other _ (by decide)) u₁.rd u₁.wr u₁.syms))
  -- The seeds left, then the words.
  refine RelCT.seq (both_post (Ψ := fun _ t => Base E t)
    (both_agree [.esp, .edi] (fun _ => baseVal E) (fun a t h => base_pins h) (tcheck _ _ (by decide +kernel)))
    fun a t h => ?_) (results_ct v (fun _ _ h => h) _ _)
  exact wp_mov fun t₁ u₁ => ld_ok (Scr.of_eq h.scr (u₁.other _ (by decide)) (u₁.other _ (by decide)) u₁.wr)
    (r := .edx) (d := fSeedLeft) (by simp only [fSeedLeft, hdr]; omega_using [sz]) fun t₂ u₂ => WP.block_nil (h.regs
      (by rw [u₂.mem, u₁.mem]) (by rw [u₂.other _ (by decide), u₁.other _ (by decide)])
      (by rw [u₂.other _ (by decide), u₁.other _ (by decide)]) (by rw [u₂.rd, u₁.rd]) (by rw [u₂.wr, u₁.wr])
      (by rw [u₂.syms, u₁.syms]))

/-- The cursor of the controller's end. -/
def cOf : COut → Nat
  | .found _ u => u
  | .noSeeds c => c
  | .ranOut _ c => c

theorem finish_ct {g : Geo} (G : GeoOk g) {E : Env} (v : E.Valid) (hp : E.pLen = g.pLen) (hq : E.qLen = g.qLen)
    {S : Sel} (hSel : S.isSome = E.dyn) :
    RelCT isa (Both fun (o : COut) t => Base E t ∧ SRes E g t.mem o) (g.finish S) fun _ _ => True := by
  have sz := v.size_ge
  obtain stLt : ∀ o : COut, stOf o < 2 ^ 32 := fun o => by rcases o with _ | _ | _ <;> simp [stOf]
  unfold Geo.finish
  simp only [seqs]
  refine RelCT.seq (both_post (Ψ := fun o t => Base E t ∧ SRes E g t.mem o) (outPart_ct G v hp hq hSel) fun o t h =>
    WP.mono (outPart_ok G v hp hq hSel h.1 h.2) fun u ⟨_, F, e, p, r, w, y⟩ =>
      ⟨h.1.frame v F (fun r hr => by
        obtain rfl := List.mem_singleton.mp hr
        exact ⟨v.outScratch.symm, v.witFar.2.1, v.tableFar.2.1⟩)
        (fun hd r hr => by obtain rfl := List.mem_singleton.mp hr; exact v.argsOut hd) e p r w y,
        h.2.frame G v F fun r hr => by obtain rfl := List.mem_singleton.mp hr; exact v.outScratch.symm⟩) ?_
  obtain hb : ∀ (o : COut) t, Base E t ∧ SRes E g t.mem o → Base E t := fun _ _ h => h.1
  refine cmpF_ct (o := fStatus) (v := 1) (by simp only [fStatus, hdr]; omega_using [sz]) (by decide) stOf hb
    (fun o t h => h.2.status) stLt (zeroResults_ct v (fun o t h => h.1.base hb) _ _) ?_
  obtain hb₁ : ∀ (o : COut) t, (CmpAfter (fun o t => Base E t ∧ SRes E g t.mem o) o t ∧
      decide (stOf o = 1) = false) → Base E t := fun o t h => h.1.base hb
  refine cmpF_ct (o := fStatus) (v := 2) (by simp only [fStatus, hdr]; omega_using [sz]) (by decide) stOf hb₁
    (fun o t h => by obtain ⟨s, ⟨-, R⟩, m, -⟩ := h.1.elim; rw [m]; exact R.status) stLt ?_
    (zeroResults_ct v (fun o t h => h.1.base hb₁) _ _)
  refine both_map (fun o => (0, cOf o)) (fun o t h => ?_) (ranOut_ct G v hp hq hSel)
  obtain ⟨C, h2⟩ := h
  obtain ⟨s₁, ⟨C₁, -⟩, m₁, e₁, p₁, r₁, w₁, y₁⟩ := C.elim
  obtain ⟨s, ⟨B, R⟩, m, e, p, r, w, y⟩ := C₁.elim
  refine ⟨(B.regs m e p r w y).regs m₁ e₁ p₁ r₁ w₁ y₁, ?_⟩
  rcases o with _ | _ | ⟨j, c⟩
  · simp [stOf] at h2
  · simp [stOf] at h2
  · exact ⟨by rw [m₁, m]; exact R.2.1, R.2.2.2.1⟩

theorem generate_ct {g : Geo} (G : GeoOk g) {E : Env} (v : E.Valid) (hp : E.pLen = g.pLen) (hq : E.qLen = g.qLen)
    {S : Sel} (hSel : S.isSome = E.dyn) (hSS : SelOk g S) :
    RelCT isa (Both fun (_ : Unit) => SIn E) (g.generate S) fun _ _ => True := by
  unfold Geo.generate
  refine RelCT.seq (both_post (Ψ := fun _ t => Base E t ∧ SRes E g t.mem (sOut E E.k0 0)) (search_ct G v hp hq hSel hSS)
    fun _ s ⟨B, hL, hC, hst⟩ => WP.mono (search_ok G v hp hq hSel hSS B hL hC hst) fun t ⟨K, R, _⟩ => ⟨K.base, R⟩) ?_
  exact both_map (fun _ => sOut E E.k0 0) (fun _ _ h => h) (finish_ct G v hp hq hSel)

end VG.Proof.Dsa.X86.Generation

end

end


/-! # Parameter generation's trace depends only on its public inputs -/

@[expose] public section
namespace VG.Proof.Dsa.X86.Generation
open VG VG.X86 VG.X86.Wp VG.Proof.Mont VG.Proof.Mont.X86 VG.Proof.Dsa.X86
open VG.Impl.Dsa.X86.Generation
open VG.Proof.Mont.X86.Compact (entered savedRegisters)

theorem map_toNat_inj : ∀ {l₁ l₂ : List Byte}, l₁.map (fun x => x.toNat) = l₂.map (fun x => x.toNat) → l₁ = l₂
  | [], [], _ => rfl
  | a :: l₁, b :: l₂, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [BitVec.eq_of_toNat_eq h.1, map_toNat_inj h.2]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem map_toNat_inj64 {a b : List (BitVec 64)} (h : a.map (·.toNat) = b.map (·.toNat)) : a = b :=
  (List.map_inj_right (fun _ _ h => BitVec.toNat_inj.1 h)).1 h

theorem pub_env {s₁ s₂ : State} (h : genContract.pub s₁ s₂) :
    callEnv s₁ = callEnv s₂ ∧ s₁.gpr .esp = s₂.gpr .esp := by
  sig_pub [genContract, Proof.Dsa.parameterSearchAskedContract, Spec.Dsa.parameterSearchSig,
    abi, argSlots, argVal, argBytes, Abi.withConsts, VG.Impl.RsaKeyGen.TrialTable32.consts] at h
  obtain ⟨esp, sy, leak, a0, a1, a2, a3, a4, a5, a6, a7⟩ := h
  rw [a3, a4, a7] at leak
  obtain ⟨lw, lb⟩ := List.append_inj leak (by simp [Spec.Rsa.wordsAt])
  obtain eW := map_toNat_inj64 lw
  change [s₁.mem.readW (BitVec.setWidth 64 (arg s₂ 7) + BitVec.ofNat 64 0) 64,
      s₁.mem.readW (BitVec.setWidth 64 (arg s₂ 7) + 8) 64, _, _] =
    [s₂.mem.readW (BitVec.setWidth 64 (arg s₂ 7) + BitVec.ofNat 64 0) 64,
      s₂.mem.readW (BitVec.setWidth 64 (arg s₂ 7) + 8) 64, _, _] at eW
  simp only [List.cons.injEq] at eW
  obtain ⟨w0, w1, -, -, -⟩ := eW
  obtain e0 : BitVec.setWidth 64 (arg s₂ 7) + BitVec.ofNat 64 0 = BitVec.setWidth 64 (arg s₂ 7) := by simp
  rw [e0] at w0
  refine ⟨?_, esp⟩
  simp only [callEnv, pLenOf, a0, a2, a3, a4, a5, a6, a7, esp, sy, w0, w1, map_toNat_inj lb]

/-- At the entry: the frame of saved registers pushed, from a state the
contract holds in. -/
def TIn (E : Env) (t : State) : Prop := ∃ s, callEnv s = E ∧ CallFacts s ∧ t = entered s

/-- After the entry. -/
def TEnt (E : Env) (t : State) : Prop := ∃ s, callEnv s = E ∧ CallFacts s ∧ EPost s t

theorem entry_ct : RelCT isa (Both TIn) (.block entry) fun _ _ => True := by
  rw [show entry = [.mov .edi (.mem (VG.Impl.Mont.X86.Compact.arg 5))] ++ entry.tail from rfl]
  refine RelCT.block_append (RelCT.seq (both_post (Ψ := fun E t => ∀ r ∈ [Reg.esp, .edi], t.gpr r = baseVal E r)
    (both_agree [.esp] (fun E => baseVal E) (fun E t h r hr => ?_) (tcheck _ _ (by decide +kernel)))
    fun E t h => ?_) (both_agree [.esp, .edi] (fun E => baseVal E) (fun _ _ h => h) (tcheck _ _ (by decide +kernel))))
  · obtain ⟨s, rfl, F, rfl⟩ := h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    subst hr
    exact (entered_inv F).esp
  · obtain ⟨s, rfl, F, rfl⟩ := h
    obtain I₀ := entered_inv F
    refine wp_ldm (B := (callEnv s).sp) I₀.esp (by rw [addrArg]; exact argAccess F I₀ (by decide))
      fun t₀ u₀ => WP.block_nil fun r hr => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · rw [u₀.other _ (by decide)]; exact I₀.esp
    · rw [u₀.gpr, addrArg, argValue F I₀ (by decide)]
      exact (narrow _).symm

/-- After the pointer to `state`. -/
def TPtr (E : Env) (t : State) : Prop := ∃ s t₀, callEnv s = E ∧ CallFacts s ∧ EPost s t₀ ∧ DPtr s t₀ t

/-- After `state`'s reads, then the comparison of its width with `c`. -/
def TCmp (c : Nat) (E : Env) (t : State) : Prop :=
  ∃ s, callEnv s = E ∧ CallFacts s ∧ SIn E t ∧ t.gpr .eax = BitVec.ofNat 32 E.pLen ∧
    isa.eval .e t = some (decide (E.pLen = c)) ∧ t.wr = below (s.gpr .esp) 16 :: s.wr

theorem TCmp.pins {c : Nat} {E : Env} {t : State} (h : TCmp c E t) : ∀ r ∈ [Reg.esp], t.gpr r = baseVal E r := by
  obtain ⟨s, rfl, F, ⟨B, _⟩, _⟩ := h
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  subst hr
  exact B.sp

/-- The 1024-bit geometry, chosen by `state[1]`. -/
theorem run_ct {g : Geo} (G : GeoOk g) {c : Nat} {Φ : Env → State → Prop} (hd : ∀ E t, Φ E t → TCmp c E t)
    (hpl : ∀ E t, Φ E t → E.pLen = g.pLen) : RelCT isa (Both Φ) (g.generate none) fun _ _ => True := by
  refine both_exists fun E => relct_of_fact (P := E.Valid ∧ E.pLen = g.pLen ∧ E.qLen = g.qLen ∧ E.dyn = false)
    (fun s t h => ?_) fun ⟨v, hp, hq, hdyn⟩ =>
      (generate_ct G v hp hq (S := none) hdyn.symm trivial).mono (fun s t h => ⟨(), by
        obtain ⟨_, _, _, I, _⟩ := hd _ _ h.1; exact I, by obtain ⟨_, _, _, I, _⟩ := hd _ _ h.2; exact I⟩)
        fun _ _ h => h
  obtain hp := hpl _ _ h.1
  obtain ⟨s', rfl, F, _⟩ := hd _ _ h.1
  refine ⟨F.valid, hp, ?_, rfl⟩
  have := G.lengths
  change pLenOf s' = _ at hp
  change (if pLenOf s' = 128 then 20 else 32) = _
  split <;> omega

/-- A related pair of runs from states whose regions narrowed, from which the code runs. -/
theorem relct_narrow {c : Prog isa} {P R : State → State → Prop} (h : RelCT isa R c fun _ _ => True)
    (hx : ∀ s t, P s t → ∃ rd₁ wr₁ rd₂ wr₂, Covers (rd₁ ++ wr₁) (s.rd ++ s.wr) ∧ Covers wr₁ s.wr ∧
      Covers (rd₂ ++ wr₂) (t.rd ++ t.wr) ∧ Covers wr₂ t.wr ∧
      (∃ tr s', Exec isa c (s.withRegions rd₁ wr₁) tr s') ∧ (∃ tr t', Exec isa c (t.withRegions rd₂ wr₂) tr t') ∧
      R (s.withRegions rd₁ wr₁) (t.withRegions rd₂ wr₂)) :
    RelCT isa P c fun _ _ => True := by
  intro s t ts tt s' t' hp es et
  obtain ⟨rd₁, wr₁, rd₂, wr₂, c₁, w₁, c₂, w₂, ⟨tr₁, s₁, e₁⟩, ⟨tr₂, t₁, e₂⟩, hR⟩ := hx s t hp
  have e₁' := Exec.widen e₁ (rd := s.rd) (wr := s.wr) (by simpa using c₁) (by simpa using w₁)
  have e₂' := Exec.widen e₂ (rd := t.rd) (wr := t.wr) (by simpa using c₂) (by simpa using w₂)
  simp only [State.withRegions_withRegions, State.withRegions_self] at e₁' e₂'
  obtain ⟨rfl, -⟩ := Exec.det es e₁'
  obtain ⟨rfl, -⟩ := Exec.det et e₂'
  exact ⟨(h _ _ _ _ _ _ hR e₁ e₂).1, trivial⟩

/-- `Both`, after a frame's push. -/
theorem both_pushed {α : Type} {Φ : α → State → Prop} {rs : List Reg} {body : Prog isa}
    {R : State → State → Prop} (h : RelCT isa (Both fun a x => ∃ y, Φ a y ∧ x = pushed rs y) body R) :
    RelCT isa (fun a b => ∃ s₁ s₂, Both Φ s₁ s₂ ∧ a = pushed rs s₁ ∧ b = pushed rs s₂) body R :=
  h.mono (fun _ _ ⟨s₁, s₂, ⟨e, h₁, h₂⟩, ha, hb⟩ => ⟨e, ⟨s₁, h₁, ha⟩, ⟨s₂, h₂, hb⟩⟩) fun _ _ h => h

theorem sharedEnv_congr {s₁ s₂ : State} (h : callEnv s₁ = callEnv s₂) : sharedEnv s₁ = sharedEnv s₂ := by
  have e : s₁.gpr .esp = s₂.gpr .esp := by
    have := congrArg (fun E => E.sp + BitVec.ofNat 32 16) h
    change s₁.gpr .esp - BitVec.ofNat 32 16 + BitVec.ofNat 32 16 = s₂.gpr .esp - BitVec.ofNat 32 16 + BitVec.ofNat 32 16
      at this
    simpa only [BitVec.sub_add_cancel] using this
  show envAt s₁ 76 true = envAt s₂ 76 true
  unfold envAt
  rw [h, e]

/-- At the shared body's call: the dispatch's state `t₅`, from the call's state `s`. -/
def SF (E : Env) (s t₅ : State) : Prop :=
  callEnv s = E ∧ CallFacts s ∧ pLenOf s ≠ 128 ∧ SIn E t₅ ∧ t₅.gpr .eax = BitVec.ofNat 32 (pLenOf s) ∧
    t₅.wr = below (s.gpr .esp) 16 :: s.wr

/-- The shared body's call: its arguments are functions of `p_len` and `scratch`, the same in
both runs, and so is everything its search reads of them. -/
theorem callShared_ct {a b : Geo} (Ga : GeoOk a) (Gb : GeoOk b) (h2 : a.pLen = 256) (h3 : b.pLen = 384)
    (hshare : a.generate (some (a, b)) = b.generate (some (a, b))) {name : String} :
    RelCT isa (Both fun E t => TCmp 128 E t ∧ decide (E.pLen = 128) = false)
      (callShared name (a.generate (some (a, b)))) fun _ _ => True := by
  obtain hab : a.pLen ≠ b.pLen := by rw [h2, h3]; decide
  obtain ha : a.pLen < 2 ^ 32 := by rw [h2]; decide
  obtain reg : ∀ {α : Type} {Φ : α → State → Prop} (is : List Instr),
      (VG.Taint.check taint (τr []) (.block is) (VG.Taint.hintOf taint (τr []) (.block is))).isSome = true →
      RelCT isa (Both Φ) (.block is) fun _ _ => True := fun is h =>
    (tcheck [] _ h).mono (fun _ _ _ => agree_regs fun r hr => by simp at hr) fun _ _ h => h
  obtain pl : ∀ {s : State}, CallFacts s → pLenOf s ≤ 384 := fun F => by rcases F.pLens with h | h | h <;> omega
  obtain baseOf : ∀ {E s t₅}, SF E s t₅ → Base (callEnv s) t₅ := fun hS => by rw [hS.1]; exact hS.2.2.2.1.1
  -- The call, from each run's state after the pushes, its regions narrowed.
  obtain callN : ∀ {E s t₅ y z w}, SF E s t₅ → Y1 s t₅ y → Y2 s (pushed rsA y) z → Y3 s (pushed rsA z) w →
      Covers ((argRegs s ++ t₅.rd) ++ t₅.wr) ((pushed rsB w).rd ++ (pushed rsB w).wr) ∧
      Covers t₅.wr (pushed rsB w).wr ∧
      SIn (sharedEnv s) ((pushed rsB w).withRegions (argRegs s ++ t₅.rd) t₅.wr).callEntry ∧
      ∃ tr s', Exec isa (.call name (a.generate (some (a, b))))
        ((pushed rsB w).withRegions (argRegs s ++ t₅.rd) t₅.wr) tr s' := by
    intro E s t₅ y z w hS Y Z W
    obtain B := baseOf hS
    obtain ⟨hE, F, n, I, _, hw⟩ := hS
    subst hE
    have qOf : ∀ {g : Geo}, GeoOk g → g.pLen ≠ 128 → (callEnv s).qLen = g.qLen := fun G hg => by
      have := G.lengths
      change (if pLenOf s = 128 then 20 else 32) = _
      simp only [n, ↓reduceIte]; omega
    rcases (by rcases F.pLens with h | h | h <;> omega : pLenOf s = 256 ∨ pLenOf s = 384) with h256 | h384
    · obtain hp : (callEnv s).pLen = a.pLen := by rw [h2]; exact h256
      obtain N := callN_ok Ga (.inl rfl) hab ha F hp (qOf Ga (by rw [h2]; decide)) n B hw I.2.1 I.2.2.1 I.2.2.2 Y Z W
      obtain ⟨tr, s', e, _⟩ := N.wp
      exact ⟨N.cov, N.covw, ⟨N.base, N.left, N.cur, N.status⟩, tr, s', e⟩
    · obtain hp : (callEnv s).pLen = b.pLen := by rw [h3]; exact h384
      obtain N := callN_ok Gb (.inr rfl) hab ha F hp (qOf Gb (by rw [h3]; decide)) n B hw I.2.1 I.2.2.1 I.2.2.2 Y Z W
      obtain ⟨tr, s', e, _⟩ := N.wp
      rw [hshare]
      exact ⟨N.cov, N.covw, ⟨N.base, N.left, N.cur, N.status⟩, tr, s', e⟩
  unfold callShared
  -- The first frame's words.
  refine RelCT.seq (both_post (Ψ := fun E y => ∃ s t₅, SF E s t₅ ∧ Y1 s t₅ y) (reg _ (by decide +kernel))
    fun E t h => by
      obtain ⟨⟨s, hE, F, I, ax, _, hw⟩, n⟩ := h
      subst hE
      exact WP.mono (block1_ok (pl F) ax) fun y Y => ⟨s, t, ⟨rfl, F, of_decide_eq_false n, I, ax, hw⟩, Y⟩) ?_
  obtain espY : ∀ {E s t₅ y}, SF E s t₅ → Y1 s t₅ y → y.gpr .esp = E.sp := fun hS Y => by
    rw [Y.other _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hS.2.2.2.1.1.sp
  refine RelCT.frame (R := fun _ _ => True)
    (fun y₁ y₂ ⟨E, ⟨_, _, h₁, Y₁⟩, ⟨_, _, h₂, Y₂⟩⟩ => (espY h₁ Y₁).trans (espY h₂ Y₂).symm) (both_pushed ?_)
  -- The second's.
  refine RelCT.seq (both_post (Ψ := fun E z => ∃ s t₅ y, SF E s t₅ ∧ Y1 s t₅ y ∧ Y2 s (pushed rsA y) z)
    (reg _ (by decide +kernel)) fun E x h => by
      obtain ⟨y, ⟨s, t₅, hS, Y⟩, rfl⟩ := h
      obtain ecxZ : (pushed rsA y).gpr .ecx = BitVec.ofNat 32 (256 * pLenOf s) := by
        rw [pushed_gpr _ _ (by decide), Y.ecx]
      exact WP.mono (block2_ok (pl hS.2.1) ecxZ) fun z Z => ⟨s, t₅, y, hS, Y, Z⟩) ?_
  obtain espZ : ∀ {E s t₅ y z}, SF E s t₅ → Y1 s t₅ y → Y2 s (pushed rsA y) z →
      z.gpr .esp = E.sp - BitVec.ofNat 32 20 := fun hS Y Z => by
    rw [Z.other _ (by decide) (by decide) (by decide) (by decide) (by decide), pushed_esp, espY hS Y]
    simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceMul]
  refine RelCT.frame (R := fun _ _ => True) (fun z₁ z₂ ⟨E, ⟨_, _, _, h₁, Y₁, Z₁⟩, ⟨_, _, _, h₂, Y₂, Z₂⟩⟩ =>
    (espZ h₁ Y₁ Z₁).trans (espZ h₂ Y₂ Z₂).symm) (both_pushed ?_)
  -- The third's.
  refine RelCT.seq (both_post (Ψ := fun E w => ∃ s t₅ y z, SF E s t₅ ∧ Y1 s t₅ y ∧ Y2 s (pushed rsA y) z ∧
      Y3 s (pushed rsA z) w) (reg _ (by decide +kernel)) fun E x h => by
      obtain ⟨z, ⟨s, t₅, y, hS, Y, Z⟩, rfl⟩ := h
      obtain B := baseOf hS
      obtain F := hS.2.1
      have v := F.valid
      obtain ecxW : (pushed rsA z).gpr .ecx = BitVec.ofNat 32 (32 * pLenOf s) := by
        rw [pushed_gpr _ _ (by decide), Z.ecx]
      obtain ediW : ((pushed rsA z).gpr .edi).setWidth 64 = (callEnv s).base := by
        rw [pushed_gpr _ _ (by decide), Z.other _ (by decide) (by decide) (by decide) (by decide) (by decide),
          pushed_gpr _ _ (by decide), Y.other _ (by decide) (by decide) (by decide) (by decide) (by decide)]
        exact B.scr.edi
      obtain bp : (callEnv s).base.toNat + pLenOf s + 4 < 2 ^ 32 := by
        have := v.scratchFit; have := v.room; change 512 * pLenOf s + 8192 ≤ _ at this; omega
      exact WP.mono (block3_ok (pl F) ecxW ediW bp) fun w W => ⟨s, t₅, y, z, hS, Y, Z, W⟩) ?_
  obtain espW : ∀ {E s t₅ y z w}, SF E s t₅ → Y1 s t₅ y → Y2 s (pushed rsA y) z → Y3 s (pushed rsA z) w →
      w.gpr .esp = E.sp - BitVec.ofNat 32 40 := fun hS Y Z W => by
    rw [(entry_frame hS.2.1 (baseOf hS) Y Z W).espW, hS.1]
  refine RelCT.frame (R := fun _ _ => True) (fun w₁ w₂ ⟨E, ⟨_, _, _, _, h₁, Y₁, Z₁, W₁⟩, ⟨_, _, _, _, h₂, Y₂, Z₂, W₂⟩⟩ =>
    (espW h₁ Y₁ Z₁ W₁).trans (espW h₂ Y₂ Z₂ W₂).symm) (both_pushed ?_)
  -- The call, of the body that serves both widths.
  let CE : Env → State → Prop := fun E' e => SIn E' e ∧ ∃ s, sharedEnv s = E' ∧ CallFacts s ∧ pLenOf s ≠ 128
  refine relct_narrow (R := fun x y => Both CE x.callEntry y.callEntry) ?_ fun x y h => ?_
  · refine RelCT.callBody (R := Both CE) ?_ (fun _ _ h => h) fun x y ⟨E', h₁, h₂⟩ => ?_
    · refine both_exists fun E' => relct_of_fact (fun x y h => h.1.2) fun ⟨s, hE', F, n⟩ => ?_
      subst hE'
      have v' : (sharedEnv s).Valid := F.validAt ⟨by decide, Nat.le_refl _⟩ fun _ => ⟨rfl, n⟩
      have qOf : ∀ {g : Geo}, GeoOk g → g.pLen ≠ 128 → (sharedEnv s).qLen = g.qLen := fun G hg => by
        have := G.lengths
        change (if pLenOf s = 128 then 20 else 32) = _
        simp only [n, ↓reduceIte]; omega
      rcases (by rcases F.pLens with h | h | h <;> omega : pLenOf s = 256 ∨ pLenOf s = 384) with h256 | h384
      · obtain hp : (sharedEnv s).pLen = a.pLen := by rw [h2]; exact h256
        exact (generate_ct Ga v' hp (qOf Ga (by rw [h2]; decide)) (S := some (a, b)) rfl ⟨ha, hab, .inl rfl⟩).mono
          (fun x y h => ⟨(), h.1.1, h.2.1⟩) fun _ _ h => h
      · obtain hp : (sharedEnv s).pLen = b.pLen := by rw [h3]; exact h384
        rw [hshare]
        exact (generate_ct Gb v' hp (qOf Gb (by rw [h3]; decide)) (S := some (a, b)) rfl ⟨ha, hab, .inr rfl⟩).mono
          (fun x y h => ⟨(), h.1.1, h.2.1⟩) fun _ _ h => h
    · have a₁ := h₁.1.1.sp
      have a₂ := h₂.1.1.sp
      rw [State.callEntry_esp] at a₁ a₂
      have := congrArg (· + 4) (a₁.trans a₂.symm)
      simpa only [BitVec.sub_add_cancel] using this
  obtain ⟨E, ⟨w₁, ⟨s₁, t₁, y₁, z₁, h₁, Y₁, Z₁, W₁⟩, rfl⟩, ⟨w₂, ⟨s₂, t₂, y₂, z₂, h₂, Y₂, Z₂, W₂⟩, rfl⟩⟩ := h
  obtain ⟨c₁, cw₁, I₁, ex₁⟩ := callN h₁ Y₁ Z₁ W₁
  obtain ⟨c₂, cw₂, I₂, ex₂⟩ := callN h₂ Y₂ Z₂ W₂
  obtain eS : sharedEnv s₂ = sharedEnv s₁ := sharedEnv_congr (h₂.1.trans h₁.1.symm)
  exact ⟨_, _, _, _, c₁, cw₁, c₂, cw₂, ex₁, ex₂, sharedEnv s₁, ⟨I₁, s₁, rfl, h₁.2.1, h₁.2.2.1⟩,
    ⟨eS ▸ I₂, s₂, eS, h₂.2.1, h₂.2.2.1⟩⟩

theorem dispatch_ct {g1 a b : Geo} (G1 : GeoOk g1) (Ga : GeoOk a) (Gb : GeoOk b) (h1 : g1.pLen = 128)
    (h2 : a.pLen = 256) (h3 : b.pLen = 384) (hshare : a.generate (some (a, b)) = b.generate (some (a, b)))
    {name : String} :
    RelCT isa (Both TEnt) (dispatch name g1 a b) fun _ _ => True := by
  unfold dispatch
  simp only [seqs]
  refine RelCT.seq (both_post (Ψ := TPtr)
    (both_agree [.esp] (fun E => baseVal E) (fun E t h r hr => ?_) (tcheck _ _ (by decide +kernel)))
    fun E t h => ?_) ?_
  · obtain ⟨s, rfl, F, P⟩ := h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    subst hr
    exact P.inv.esp
  · obtain ⟨s, rfl, F, P⟩ := h
    exact WP.mono (dPtr_ok F P) fun t₁ D => ⟨s, t, rfl, F, P, D⟩
  refine RelCT.seq (both_post (Ψ := TCmp 128)
    (both_agree [.esp, .edi, .ebx] (fun E => ptrPins E E.stP) (fun E t h r hr => ?_)
      (tcheck _ _ (by decide +kernel))) fun E t h => ?_) ?_
  · obtain ⟨s, t₀, rfl, F, P, D⟩ := h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · rw [D.esp]; exact P.inv.esp
    · rw [D.edi]; exact P.base.edi
    · rw [D.ebx]; exact (narrow _).symm
  · obtain ⟨s, t₀, rfl, F, P, D⟩ := h
    exact WP.mono (dRead_ok F P D) fun t₅ R =>
      ⟨s, rfl, F, ⟨R.base, R.left, R.cur, R.status⟩, R.eax, R.zf, R.wr.trans P.inv.wr⟩
  exact both_ite (fun E => decide (E.pLen = 128)) (fun E t h => by obtain ⟨_, _, _, _, _, z, _⟩ := h; exact z)
    (run_ct G1 (fun _ _ h => h.1) fun E t h => by rw [h1]; exact of_decide_eq_true h.2)
    (callShared_ct Ga Gb h2 h3 hshare)

/-- Two runs from inputs the contract makes public leak the same. -/
theorem constantTime {g1 a b : Geo} (G1 : GeoOk g1) (Ga : GeoOk a) (Gb : GeoOk b) (h1 : g1.pLen = 128)
    (h2 : a.pLen = 256) (h3 : b.pLen = 384) (hshare : a.generate (some (a, b)) = b.generate (some (a, b)))
    {name : String} (hns : NoSp (callShared name (a.generate (some (a, b)))))
    (hsu : stackUse (a.generate (some (a, b))) ≤ 196) :
    ConstantTime isa genContract.pre genContract.pub (code name g1 a b) := by
  refine RelCT.constantTime (Q := fun _ _ => True) ?_
  unfold code
  refine RelCT.frame (R := fun _ _ => True) (fun s₁ s₂ h => (pub_env h.2.2).2) ?_
  refine RelCT.seq (R := VG.X86.Taint.Agree (τr [.esp])) ?_ (tcheck [.esp] _ (by decide +kernel))
  obtain body := RelCT.seq (both_post (Ψ := TEnt) entry_ct
    fun E t ⟨s, hE, F, ht⟩ => ht ▸ WP.mono (entry_ok F) fun u P => ⟨s, hE, F, P⟩)
    (dispatch_ct G1 Ga Gb h1 h2 h3 hshare (name := name))
  refine ((body.mono (fun a b ⟨s₁, s₂, ⟨p₁, p₂, pb⟩, ha, hb⟩ => ⟨callEnv s₁, ⟨s₁, rfl, call_facts p₁, ha⟩,
      ⟨s₂, (pub_env pb).1.symm, call_facts p₂, hb⟩⟩) fun _ _ h => h).wpDep
    (F := fun (σ u : State) => u.gpr .esp = σ.gpr .esp) fun a b h => ?_).mono (fun _ _ h => h)
    fun a' b' ⟨_, σ₁, σ₂, H, e₁, e₂⟩ => agree_regs fun r hr => ?_
  · obtain ⟨s₁, s₂, ⟨p₁, p₂, _⟩, rfl, rfl⟩ := h
    exact ⟨WP.mono (body_ok G1 Ga Gb h1 h2 h3 hshare hns hsu (call_facts p₁)) fun t ⟨_, _, K⟩ => K.1 .esp (by decide),
      WP.mono (body_ok G1 Ga Gb h1 h2 h3 hshare hns hsu (call_facts p₂)) fun t ⟨_, _, K⟩ => K.1 .esp (by decide)⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    subst hr
    obtain ⟨s₁, s₂, ⟨_, _, pb⟩, rfl, rfl⟩ := H
    rw [e₁, e₂, pushed_esp, pushed_esp, (pub_env pb).2]

end VG.Proof.Dsa.X86.Generation

end

end

/-! ### `Dsa.X86.Generation.Satisfiable`, which only this module used -/

section

/-! # A state meets the precondition: 1024-bit p, 160-bit q, an empty tape

`state` at `0x12000` holds `[0, 128, 32769 · 128, 0]`. -/

@[expose] public section
namespace VG.Proof.Dsa.X86.Generation
open VG VG.X86

def satArgument : Nat → BitVec 32
  | 0 => 0x10000
  | 1 => 276
  | 2 => 0x11000
  | 3 => 0x20000
  | 4 => 0
  | 5 => 0x100000
  | 6 => 9216
  | _ => 0x12000

/-- The arguments at the stack pointer plus 4. -/
def satArguments : Mem := fun a =>
  (satArgument ((a - 0x80004#64).toNat / 4)).extractLsb' (8 * ((a - 0x80004#64).toNat % 4)) 8

def satMemory : Mem := fun a =>
  if (a - 0x80004#64).toNat < 32 then satArguments a
  else if a.toNat = 0x12008 then 0x80
  else if a.toNat = 0x12010 then 0x80
  else if a.toNat = 0x12012 then 0x40
  else constMem 0x30000#64 VG.Impl.RsaKeyGen.TrialTable32.packed a

def satState : State where
  gpr r := if r = .esp then 0x80000 else 0
  cf := none
  zf := none
  sf := none
  of := none
  mem := satMemory
  rd := [⟨0x20000, 0⟩, ⟨0x30000, 8192⟩]
  wr := [⟨0x10000, 276⟩, ⟨0x11000, 8⟩, ⟨0x100000, 73728⟩, ⟨0x12000, 32⟩, ⟨0x80004, 32⟩]
  syms _ := 0x30000

theorem sat_argument_word (i : Nat) (index : i < 8) :
    satArguments.readW (BitVec.ofNat 64 (0x80004 + 4 * i)) 32 = satArgument i := by
  obtain cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega_using [index]
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem sat_arguments (i : Nat) (index : i < 8) : arg satState i = satArgument i := by
  obtain address : argAddr satState i = BitVec.ofNat 64 (0x80004 + 4 * i) := by
    change ((0x80000#32 + BitVec.ofNat 32 (4 + 4 * i)).setWidth 64) = _
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega_using [index]
  unfold arg
  rw [address, ← sat_argument_word i index]
  apply Mem.readW_congr
  intro j hj
  change (if _ then _ else _) = _
  refine ite_eq_left ?_
  change ((BitVec.ofNat 64 (0x80004 + 4 * i) + BitVec.ofNat 64 j) - 0x80004#64).toNat < 32
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega_using [index, hj]

private theorem single_held {m : Mem} {f : String → Addr} {name : String} {words : List (BitVec 64)}
    (H : ∀ i < words.length, m.readW (f name + BitVec.ofNat 64 (8 * i)) 64 = words.getD i 0) :
    Abi.constsHeld m f [(name, words)] := by
  intro c mem
  obtain rfl := List.mem_singleton.mp mem
  exact H

private theorem packed_regions (f : String → Addr) :
    Abi.constRegions f [(VG.Impl.RsaKeyGen.TrialTable32.symbol, VG.Impl.RsaKeyGen.TrialTable32.packed)] =
      [⟨f VG.Impl.RsaKeyGen.TrialTable32.symbol, 8192⟩] := by
  rw [Abi.constRegions_cons, Abi.constRegions_nil, VG.Proof.Dsa.X86.ProbablePrime.packed_length]

theorem sat_table :
    Abi.constsHeld satState.mem (fun name => (satState.syms name).setWidth 64)
      VG.Impl.RsaKeyGen.TrialTable32.consts := by
  apply single_held
  intro i index
  obtain fit : 8 * VG.Impl.RsaKeyGen.TrialTable32.packed.length ≤ 2 ^ 64 := by
    rw [VG.Proof.Dsa.X86.ProbablePrime.packed_length]; decide
  obtain small : i < 1024 := by simpa only [VG.Proof.Dsa.X86.ProbablePrime.packed_length] using index
  change satMemory.readW (0x30000#64 + BitVec.ofNat 64 (8 * i)) 64 =
    VG.Impl.RsaKeyGen.TrialTable32.packed.getD i 0
  obtain held := constMem_held 0x30000 VG.Impl.RsaKeyGen.TrialTable32.packed fit i index
  refine Eq.trans (Mem.readW_congr (m := satMemory)
    (m' := constMem 0x30000 VG.Impl.RsaKeyGen.TrialTable32.packed) ?_) held
  intro j hj
  obtain e : (0x30000#64 + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j).toNat = 0x30000 + 8 * i + j := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega_using [small, hj]
  change (if _ then _ else if _ then _ else if _ then _ else if _ then _ else _) = _
  rw [ite_eq_right (by simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; omega_using [small, hj]),
    ite_eq_right (by rw [e]; omega_using []), ite_eq_right (by rw [e]; omega_using []), ite_eq_right (by rw [e]; omega_using [])]
  rfl

theorem sat_w0 : satMemory.readW (BitVec.setWidth 64 (satArgument 7)) 64 = 0#64 := by decide +kernel

theorem sat_w8 : satMemory.readW (BitVec.setWidth 64 (satArgument 7) + 8) 64 = 128#64 := by decide +kernel

theorem sat_w16 : satMemory.readW (BitVec.setWidth 64 (satArgument 7) + 16) 64 = BitVec.ofNat 64 (32769 * 128) := by
  decide +kernel

theorem sat_argAddr : argAddr satState 0 = 0x80004#64 := by
  change ((0x80000#32 + BitVec.ofNat 32 (4 + 4 * 0)).setWidth 64) = _
  decide

theorem satisfiable : ∃ s, genContract.pre s ∧ Room 8192 s := by
  refine ⟨satState, ?_, by decide⟩
  sig_pre [genContract, Proof.Dsa.parameterSearchAskedContract, Spec.Dsa.parameterSearchSig,
    abi, argSlots, argVal, argBytes, Abi.withConsts, VG.Impl.RsaKeyGen.TrialTable32.consts, stackBelow]
  simp only [sat_arguments 0 (by decide), sat_arguments 1 (by decide), sat_arguments 2 (by decide),
    sat_arguments 3 (by decide), sat_arguments 4 (by decide), sat_arguments 5 (by decide),
    sat_arguments 6 (by decide), sat_arguments 7 (by decide), sat_argAddr]
  simp only [packed_regions, List.forall_mem_singleton]
  simp only [sat_w0, sat_w8, sat_w16]
  sig_and_intros
  all_goals first
    | exact sat_table
    | rfl
    | decide +kernel
    | exact Region.disjoint_of_sep (by decide +kernel)

end VG.Proof.Dsa.X86.Generation

end

end

/-! ### `Dsa.X86.Generation.NoSp`, which only this module used -/

section

/-! # Parameter generation never writes ESP outside its frames -/

@[expose] public section
namespace VG.Proof.Dsa.X86.Generation
open VG VG.X86
open VG.Impl.Dsa.X86.Generation

theorem checked {c : Prog isa} (H : NoSp c) : c.allInstrs (fun i => !Taint.clobbers i .esp) = true := by
  rw [Code.allInstrs_eq, List.all_eq_true]
  intro i hi
  rw [H i hi]
  rfl

theorem nosp_seq {a b : Prog isa} (A : NoSp a) (B : NoSp b) : NoSp (.seq a b) := fun i hi =>
  (List.mem_append.mp hi).elim (A i) (B i)

theorem storeW_mem {dst : Reg} {o : Nat} {xs : List Byte} {n : Nat} {i : Instr}
    (h : i ∈ Impl.Pbkdf2.Md.X86.storeW dst o xs n) : Taint.clobbers i .esp = false := by
  obtain ⟨k, _, hk⟩ := List.mem_flatMap.mp h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl <;> rfl

theorem hashTo_noSp (H : Impl.Pbkdf2.Md.X86.Hash) (iv : List (BitVec 32)) (n : Nat) (hc : NoSp H.compC)
    (hout : ∀ i ∈ H.out, Taint.clobbers i .esp = false) {dst : List Instr}
    (hd : ∀ i ∈ dst, Taint.clobbers i .esp = false) : NoSp (hashTo H iv n dst) := by
  unfold VG.Impl.Dsa.X86.Generation.hashTo
  simp only [seqs]
  refine nosp_seq ?_ (nosp_seq ?_ ?_)
  · intro i hi
    simp only [instrs, ivStore, scr, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with (((((rfl | rfl) | h) | h) | (rfl | rfl)) | (rfl | rfl))
    all_goals first | rfl | exact storeW_mem h
  · apply NoSp.of_all
    simp only [Impl.MdStream.X86.compressAt, Impl.MdStream.X86.compressWith, Code.allInstrs, checked hc]
    rfl
  · intro i hi
    simp only [instrs, scr, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with ((rfl | rfl) | h) | h
    all_goals first | rfl | exact hd i h | exact hout i h

theorem scrS_noSp (dyn : Bool) (d : Reg) (hd : d ≠ .esp) (i v : Nat) :
    ∀ x ∈ scrS dyn d i v, Taint.clobbers x .esp = false := by
  intro x hx
  simp only [scrS, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl <;> cases d <;> first | rfl | exact absurd rfl hd

theorem test_noSp (name : String) {callee : Prog isa} (C : NoSp callee) : NoSp (test name callee) := by
  apply NoSp.of_all
  simp only [test, seqs, Code.allInstrs, checked C]
  rfl

theorem check_call_noSp (dyn : Bool) (pLen qLen chkWords : Nat) (name : String) {callee : Prog isa} (C : NoSp callee) :
    NoSp (check dyn pLen qLen chkWords name callee) := by
  apply NoSp.of_all
  cases dyn <;> simp only [check, seqs, Code.allInstrs, checked C] <;> rfl

theorem pArith_noSp (dyn : Bool) (pLen qLen : Nat) : NoSp (pArith dyn pLen qLen) := by
  apply NoSp.of_all
  cases dyn <;> rfl

theorem pow_noSp (n e : Nat) : NoSp (Impl.Dsa.X86.Pow.call n e) := by
  apply NoSp.of_all
  simp only [Impl.Dsa.X86.Pow.call, Code.allInstrs, checked (Proof.Dsa.X86.Pow.body_noSp n e)]
  rfl

/-- What the shared body calls of its two geometries. -/
def SNoSp : Sel → Prop
  | none => True
  | some (a, b) => NoSp a.pCode ∧ NoSp b.pCode

namespace Geo
variable {g : Geo} (hc : NoSp g.H.compC) (hout : ∀ i ∈ g.H.out, Taint.clobbers i .esp = false)
  (hq : NoSp g.qCode) (hp : NoSp g.pCode) (hk : NoSp g.checkCode)
include hc hout

omit hc hout in
theorem seedIn_noSp' (g : Geo) : NoSp g.seedIn := NoSp.of_all (by rfl)

theorem qPart_noSp (hq : NoSp g.qCode) (S : Sel) : NoSp (g.qPart S) := by
  apply NoSp.of_all
  cases S <;> simp only [Geo.qPart, Geo.qShape, seqs, Code.allInstrs, checked (seedIn_noSp' g),
    checked (hashTo_noSp _ _ _ hc hout (scrS_noSp _ .eax (by decide) _ _)), checked (test_noSp _ hq)] <;> rfl

theorem pHash_noSp : NoSp g.pHash := by
  apply NoSp.of_all
  simp only [Geo.pHash, seqs, Code.allInstrs, checked (seedIn_noSp' g),
    checked (hashTo_noSp _ _ _ hc hout (dst := [.mov .eax (.reg .esi)]) (by decide))]
  rfl

theorem pX_noSp (S : Sel) : NoSp (g.pX S) := by
  apply NoSp.of_all
  cases S <;> simp only [Geo.pX, Geo.xLow, Geo.pNext, seqs, Code.allInstrs, checked (pHash_noSp hc hout)] <;> rfl

theorem pAttempt_noSp (hp : NoSp g.pCode) {S : Sel} (hS : SNoSp S) : NoSp (g.pAttempt S) := by
  apply NoSp.of_all
  cases S with
  | none =>
    simp only [Geo.pAttempt, Geo.pTest, seqs, Code.allInstrs, checked (pX_noSp hc hout _), checked (pArith_noSp _ _ _),
      checked (test_noSp _ hp)]
    rfl
  | some ab =>
    obtain ⟨a, b⟩ := ab
    obtain ⟨ha, hb⟩ := hS
    simp only [Geo.pAttempt, Geo.pTest, testBy, testCall, seqs, Code.allInstrs, checked (pX_noSp hc hout _),
      checked (pArith_noSp _ _ _), checked ha, checked hb]
    rfl

theorem pPart_noSp (hp : NoSp g.pCode) {S : Sel} (hS : SNoSp S) : NoSp (g.pPart S) := by
  apply NoSp.of_all
  cases S <;> simp only [Geo.pPart, Geo.pAdvance, seqs, Code.allInstrs, checked (pAttempt_noSp hc hout hp hS)] <;> rfl

omit hc hout in
theorem gStep_noSp (g : Geo) (S : Sel) : NoSp (g.gStep S) := by
  apply NoSp.of_all
  cases S with
  | none => simp only [Geo.gStep, Geo.gPowS, Geo.gPow, seqs, Code.allInstrs, checked (pow_noSp _ _)]; rfl
  | some ab =>
    obtain ⟨a, b⟩ := ab
    simp only [Geo.gStep, Geo.gPowS, Geo.gPow, seqs, Code.allInstrs, checked (pow_noSp _ _)]
    rfl

omit hc hout in
theorem gPart_noSp (g : Geo) (S : Sel) : NoSp (g.gPart S) := by
  apply NoSp.of_all
  cases S <;> simp only [Geo.gPart, seqs, Code.allInstrs, checked (gStep_noSp g _)] <;> rfl

theorem attempt_noSp (hq : NoSp g.qCode) (hp : NoSp g.pCode) (hk : NoSp g.checkCode) {S : Sel} (hS : SNoSp S) :
    NoSp (g.attempt S) := by
  apply NoSp.of_all
  cases S <;> simp only [Geo.attempt, Geo.gWindow, Geo.gShort, seqs, Code.allInstrs, checked (qPart_noSp hc hout hq _),
    checked (pPart_noSp hc hout hp hS), checked (gPart_noSp g _), checked (check_call_noSp _ _ _ _ _ hk)] <;> rfl

theorem generate_noSp (hq : NoSp g.qCode) (hp : NoSp g.pCode) (hk : NoSp g.checkCode) {S : Sel} (hS : SNoSp S) :
    NoSp (g.generate S) := by
  apply NoSp.of_all
  cases S <;> simp only [Geo.generate, Geo.search, Geo.finish, Geo.outPart, Geo.ranOut, Geo.accepted, Geo.exhausted,
    Geo.results, seqs, Code.allInstrs, checked (attempt_noSp hc hout hq hp hk hS)] <;> rfl

omit hc hout in
/-- The stack the search uses below its entry: at most a probable-prime test's. -/
theorem generate_stack (hq : stackUse g.qCode ≤ 152) (hp : stackUse g.pCode ≤ 152) (hk : stackUse g.checkCode ≤ 108)
    (hc : stackUse g.H.compC = 0) {S : Sel}
    (hS : ∀ a b, S = some (a, b) → stackUse a.pCode ≤ 152 ∧ stackUse b.pCode ≤ 152) :
    stackUse (g.generate S) ≤ 196 := by
  have w₁ := Proof.Dsa.X86.Pow.body_stackUse g.n64 g.e
  cases S with
  | none =>
    simp only [Geo.generate, Geo.search, Geo.attempt, Geo.qPart, Geo.seedIn, copyTo, hashTo, test, Geo.pPart,
      Geo.pAttempt, Geo.pX, Geo.pHash, Geo.pTest, Geo.gWindow, Geo.gPart, Geo.gStep, Geo.gPowS, Geo.gPow,
      Impl.Dsa.X86.Pow.call, check, Geo.gShort, Geo.finish, Geo.outPart, Geo.ranOut, Geo.accepted, Geo.exhausted,
      Geo.results, Impl.MdStream.X86.compressAt, Impl.MdStream.X86.compressWith, seqs, stackUse, hc,
      Nat.max_le, frameBytes, List.length_cons, List.length_nil, Nat.zero_le, true_and, and_true]
    repeat' apply And.intro
    all_goals first | omega | exact Nat.le_trans (Nat.le_of_eq (rfl : _ = 0)) (Nat.zero_le _)
  | some ab =>
    obtain ⟨a, b⟩ := ab
    obtain ⟨ha, hb⟩ := hS a b rfl
    have w₂ := Proof.Dsa.X86.Pow.body_stackUse a.n64 a.e
    have w₃ := Proof.Dsa.X86.Pow.body_stackUse b.n64 b.e
    simp only [Geo.generate, Geo.search, Geo.attempt, Geo.qPart, Geo.seedIn, copyTo, hashTo, test, Geo.pPart,
      Geo.pAttempt, Geo.pX, Geo.pHash, Geo.pTest, testBy, testCall, Geo.gWindow, Geo.gPart, Geo.gStep, Geo.gPowS,
      Geo.gPow, Impl.Dsa.X86.Pow.call, check, Geo.gShort, Geo.finish, Geo.outPart, Geo.ranOut, Geo.accepted,
      Geo.exhausted, Geo.results, Impl.MdStream.X86.compressAt, Impl.MdStream.X86.compressWith, seqs, stackUse, hc,
      Nat.max_le, frameBytes, List.length_cons, List.length_nil, Nat.zero_le, true_and, and_true]
    repeat' apply And.intro
    all_goals first | omega | exact Nat.le_trans (Nat.le_of_eq (rfl : _ = 0)) (Nat.zero_le _)

end Geo

end VG.Proof.Dsa.X86.Generation

/-! # Parameter generation never writes EBP

The `NoSp` proofs above with `ebp` for `esp`. -/

namespace VG.Proof.Dsa.X86.Generation.Fp
open VG VG.X86 VG.Proof.RsaKeyGen.X86.CandidateNoFp
open VG.Impl.Dsa.X86.Generation

private theorem checked {c : Prog isa} (H : NoFpI c) : c.allInstrs (fun i => !Taint.clobbers i .ebp) = true :=
  VG.Proof.RsaKeyGen.X86.CandidateNoFp.checked H

theorem storeW_mem {dst : Reg} {o : Nat} {xs : List Byte} {n : Nat} {i : Instr}
    (h : i ∈ Impl.Pbkdf2.Md.X86.storeW dst o xs n) : Taint.clobbers i .ebp = false := by
  obtain ⟨k, _, hk⟩ := List.mem_flatMap.mp h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl <;> rfl

theorem hashTo_fp (H : Impl.Pbkdf2.Md.X86.Hash) (iv : List (BitVec 32)) (n : Nat) (hc : NoFpI H.compC)
    (hout : ∀ i ∈ H.out, Taint.clobbers i .ebp = false) {dst : List Instr}
    (hd : ∀ i ∈ dst, Taint.clobbers i .ebp = false) : NoFpI (hashTo H iv n dst) := by
  unfold VG.Impl.Dsa.X86.Generation.hashTo
  simp only [seqs]
  refine sequence ?_ (sequence ?_ ?_)
  · intro i hi
    simp only [instrs, ivStore, scr, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with (((((rfl | rfl) | h) | h) | (rfl | rfl)) | (rfl | rfl))
    all_goals first | rfl | exact storeW_mem h
  · apply NoFpI.of_all
    simp only [Impl.MdStream.X86.compressAt, Impl.MdStream.X86.compressWith, Code.allInstrs, checked hc]
    rfl
  · intro i hi
    simp only [instrs, scr, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with ((rfl | rfl) | h) | h
    all_goals first | rfl | exact hd i h | exact hout i h

theorem scrS_fp (dyn : Bool) (d : Reg) (hd : d ≠ .ebp) (i v : Nat) :
    ∀ x ∈ scrS dyn d i v, Taint.clobbers x .ebp = false := by
  intro x hx
  simp only [scrS, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl <;> cases d <;> first | rfl | exact absurd rfl hd

theorem test_fp (name : String) {callee : Prog isa} (C : NoFpI callee) : NoFpI (test name callee) := by
  apply NoFpI.of_all
  simp only [test, seqs, Code.allInstrs, checked C]
  rfl

theorem check_call_fp (dyn : Bool) (pLen qLen chkWords : Nat) (name : String) {callee : Prog isa} (C : NoFpI callee) :
    NoFpI (check dyn pLen qLen chkWords name callee) := by
  apply NoFpI.of_all
  cases dyn <;> simp only [check, seqs, Code.allInstrs, checked C] <;> rfl

theorem pArith_fp (dyn : Bool) (pLen qLen : Nat) : NoFpI (pArith dyn pLen qLen) := by
  apply NoFpI.of_all
  cases dyn <;> rfl

theorem pow_body_fp (n e : Nat) : noFp (Impl.Dsa.X86.Pow.body n e) = true := by
  unfold Impl.Dsa.X86.Pow.body Impl.Dsa.X86.Pow.core; split <;> exact rfl

theorem pow_fp (n e : Nat) : NoFpI (Impl.Dsa.X86.Pow.call n e) := by
  apply NoFpI.of_all
  simp only [Impl.Dsa.X86.Pow.call, Code.allInstrs, checked (noFp_instrs (pow_body_fp n e))]
  rfl

/-- What the shared body calls of its two geometries. -/
def SNoFp : Sel → Prop
  | none => True
  | some (a, b) => NoFpI a.pCode ∧ NoFpI b.pCode

namespace Geo
variable {g : Geo} (hc : NoFpI g.H.compC) (hout : ∀ i ∈ g.H.out, Taint.clobbers i .ebp = false)
  (hq : NoFpI g.qCode) (hp : NoFpI g.pCode) (hk : NoFpI g.checkCode)
include hc hout

omit hc hout in
theorem seedIn_fp (g : Geo) : NoFpI g.seedIn := NoFpI.of_all (by rfl)

theorem qPart_fp (hq : NoFpI g.qCode) (S : Sel) : NoFpI (g.qPart S) := by
  apply NoFpI.of_all
  cases S <;> simp only [Geo.qPart, Geo.qShape, seqs, Code.allInstrs, checked (seedIn_fp g),
    checked (hashTo_fp _ _ _ hc hout (scrS_fp _ .eax (by decide) _ _)), checked (test_fp _ hq)] <;> rfl

theorem pHash_fp : NoFpI g.pHash := by
  apply NoFpI.of_all
  simp only [Geo.pHash, seqs, Code.allInstrs, checked (seedIn_fp g),
    checked (hashTo_fp _ _ _ hc hout (dst := [.mov .eax (.reg .esi)]) (by decide))]
  rfl

theorem pX_fp (S : Sel) : NoFpI (g.pX S) := by
  apply NoFpI.of_all
  cases S <;> simp only [Geo.pX, Geo.xLow, Geo.pNext, seqs, Code.allInstrs, checked (pHash_fp hc hout)] <;> rfl

theorem pAttempt_fp (hp : NoFpI g.pCode) {S : Sel} (hS : SNoFp S) : NoFpI (g.pAttempt S) := by
  apply NoFpI.of_all
  cases S with
  | none =>
    simp only [Geo.pAttempt, Geo.pTest, seqs, Code.allInstrs, checked (pX_fp hc hout _), checked (pArith_fp _ _ _),
      checked (test_fp _ hp)]
    rfl
  | some ab =>
    obtain ⟨a, b⟩ := ab
    obtain ⟨ha, hb⟩ := hS
    simp only [Geo.pAttempt, Geo.pTest, testBy, testCall, seqs, Code.allInstrs, checked (pX_fp hc hout _),
      checked (pArith_fp _ _ _), checked ha, checked hb]
    rfl

theorem pPart_fp (hp : NoFpI g.pCode) {S : Sel} (hS : SNoFp S) : NoFpI (g.pPart S) := by
  apply NoFpI.of_all
  cases S <;> simp only [Geo.pPart, Geo.pAdvance, seqs, Code.allInstrs, checked (pAttempt_fp hc hout hp hS)] <;> rfl

omit hc hout in
theorem gStep_fp (g : Geo) (S : Sel) : NoFpI (g.gStep S) := by
  apply NoFpI.of_all
  cases S with
  | none => simp only [Geo.gStep, Geo.gPowS, Geo.gPow, seqs, Code.allInstrs, checked (pow_fp _ _)]; rfl
  | some ab =>
    obtain ⟨a, b⟩ := ab
    simp only [Geo.gStep, Geo.gPowS, Geo.gPow, seqs, Code.allInstrs, checked (pow_fp _ _)]
    rfl

omit hc hout in
theorem gPart_fp (g : Geo) (S : Sel) : NoFpI (g.gPart S) := by
  apply NoFpI.of_all
  cases S <;> simp only [Geo.gPart, seqs, Code.allInstrs, checked (gStep_fp g _)] <;> rfl

theorem attempt_fp (hq : NoFpI g.qCode) (hp : NoFpI g.pCode) (hk : NoFpI g.checkCode) {S : Sel} (hS : SNoFp S) :
    NoFpI (g.attempt S) := by
  apply NoFpI.of_all
  cases S <;> simp only [Geo.attempt, Geo.gWindow, Geo.gShort, seqs, Code.allInstrs, checked (qPart_fp hc hout hq _),
    checked (pPart_fp hc hout hp hS), checked (gPart_fp g _), checked (check_call_fp _ _ _ _ _ hk)] <;> rfl

theorem generate_fp (hq : NoFpI g.qCode) (hp : NoFpI g.pCode) (hk : NoFpI g.checkCode) {S : Sel} (hS : SNoFp S) :
    NoFpI (g.generate S) := by
  apply NoFpI.of_all
  cases S <;> simp only [Geo.generate, Geo.search, Geo.finish, Geo.outPart, Geo.ranOut, Geo.accepted, Geo.exhausted,
    Geo.results, seqs, Code.allInstrs, checked (attempt_fp hc hout hq hp hk hS)] <;> rfl

end Geo

end VG.Proof.Dsa.X86.Generation.Fp

end

end


/-! # DSA parameter generation on i686 is verified

And the pairs of a SHA-1 and a SHA-256 backend that it is emitted for
(`hashPairs`). -/

@[expose] public section
namespace VG.Proof.Dsa.X86.Generation
open VG VG.X86 VG.Proof.MillerRabin.X86
open VG.Impl.Dsa.X86.Generation

theorem body_noSp {g1 a b : Geo} {name : String} (n1 : NoSp (g1.generate none))
    (n2 : NoSp (a.generate (some (a, b)))) :
    NoSp (.seq (.seq (.block entry) (dispatch name g1 a b)) (.block VG.Impl.Mont.X86.Compact.restoreRegs)) := by
  apply NoSp.of_all
  simp only [dispatch, callShared, seqs, Code.allInstrs, checked n1, checked n2]
  rfl

theorem body_fp {g1 a b : Geo} {name : String} (n1 : noFp (g1.generate none) = true)
    (n2 : noFp (a.generate (some (a, b))) = true) : noFp (.seq (.block entry) (dispatch name g1 a b)) = true :=
  noFp_seq rfl (noFp_seq rfl (noFp_seq rfl (noFp_ite n1
    (noFp_seq rfl (noFp_frame rfl (noFp_seq rfl (noFp_frame rfl (noFp_seq rfl
      (noFp_frame rfl (noFp_call n2) rfl)) rfl)) rfl)))))

theorem callShared_noSp {a b : Geo} {name : String} (n2 : NoSp (a.generate (some (a, b)))) :
    NoSp (callShared name (a.generate (some (a, b)))) := by
  apply NoSp.of_all
  simp only [callShared, Code.allInstrs, checked n2]
  rfl

/-- The name of the body that serves both 256-bit-q geometries. -/
def sharedName (v256 : Proof.Sha256.X86.Variants.Backend) (v : RoundImpl) : String :=
  qualifiedName "vg_dsa_parameter_search_q256" [("sha256", v256.suffix), ("mr", v.suffix)]

/-- The geometries' codes: 1024/160's, and the body that serves 2048/256 and 3072/256. -/
abbrev sel256 (v256 : Proof.Sha256.X86.Variants.Backend) (v : RoundImpl) : Sel :=
  some (geo256 256 v256 v, geo256 384 v256 v)

theorem generate1_noSp (v1 : Proof.Sha1.X86.Variants.Backend) (v : RoundImpl) : NoSp ((geo1 v1 v).generate none) :=
  Geo.generate_noSp v1.cmpSp sha1_outNoSp (geo1Ok v1 v).qNoSp (geo1Ok v1 v).pNoSp (geo1Ok v1 v).cNoSp trivial

theorem generate256_noSp (v256 : Proof.Sha256.X86.Variants.Backend) (v : RoundImpl) :
    NoSp ((geo256 256 v256 v).generate (sel256 v256 v)) :=
  Geo.generate_noSp v256.cmpSp sha256_outNoSp (geo2Ok v256 v).qNoSp (geo2Ok v256 v).pNoSp (geo2Ok v256 v).cNoSp
    ⟨(geo2Ok v256 v).pNoSp, (geo3Ok v256 v).pNoSp⟩

theorem generate1_fp (v1 : Proof.Sha1.X86.Variants.Backend) (v : RoundImpl) :
    noFp ((geo1 v1 v).generate none) = true :=
  (Fp.Geo.generate_fp (S := none) (noFp_instrs v1.cmpFp) sha1_outFp (noFp_instrs (geo1Ok v1 v).qFp)
    (noFp_instrs (geo1Ok v1 v).pFp) (noFp_instrs (geo1Ok v1 v).cFp) trivial).toFp

theorem generate256_fp (v256 : Proof.Sha256.X86.Variants.Backend) (v : RoundImpl) :
    noFp ((geo256 256 v256 v).generate (sel256 v256 v)) = true :=
  (Fp.Geo.generate_fp (S := sel256 v256 v) (noFp_instrs v256.cmpFp) sha256_outFp (noFp_instrs (geo2Ok v256 v).qFp)
    (noFp_instrs (geo2Ok v256 v).pFp) (noFp_instrs (geo2Ok v256 v).cFp)
    ⟨noFp_instrs (geo2Ok v256 v).pFp, noFp_instrs (geo3Ok v256 v).pFp⟩).toFp

theorem generate256_stack (v256 : Proof.Sha256.X86.Variants.Backend) (v : RoundImpl) :
    stackUse ((geo256 256 v256 v).generate (sel256 v256 v)) ≤ 196 :=
  Geo.generate_stack (geo2Ok v256 v).qStack (geo2Ok v256 v).pStack (geo2Ok v256 v).cStack v256.cmpStack
    fun a b h => by cases h; exact ⟨(geo2Ok v256 v).pStack, (geo3Ok v256 v).pStack⟩

theorem share256 (v256 : Proof.Sha256.X86.Variants.Backend) (v : RoundImpl) :
    (geo256 256 v256 v).generate (sel256 v256 v) = (geo256 384 v256 v).generate (sel256 v256 v) := by
  kernel_rfl

theorem verified (v1 : Proof.Sha1.X86.Variants.Backend) (v256 : Proof.Sha256.X86.Variants.Backend) (v : RoundImpl) :
    Verified target (code (sharedName v256 v) (geo1 v1 v) (geo256 256 v256 v) (geo256 384 v256 v)) genContract :=
  ⟨correct (geo1Ok v1 v) (geo2Ok v256 v) (geo3Ok v256 v) rfl rfl rfl (share256 v256 v)
      (body_fp (generate1_fp v1 v) (generate256_fp v256 v)) (body_noSp (generate1_noSp v1 v) (generate256_noSp v256 v)) (generate256_stack v256 v),
    constantTime (geo1Ok v1 v) (geo2Ok v256 v) (geo3Ok v256 v) rfl rfl rfl (share256 v256 v)
      (callShared_noSp (generate256_noSp v256 v)) (generate256_stack v256 v),
    satisfiable.imp fun _ h => h.1⟩

theorem writesSp_false {i : Instr} (h : VG.X86.Taint.clobbers i .esp = false) : isa.writesSp i = false := by
  cases i <;> simp_all [VG.X86.Taint.clobbers, VG.X86.Taint.dst, Instr.dst]

theorem code_all (v1 : Proof.Sha1.X86.Variants.Backend) (v256 : Proof.Sha256.X86.Variants.Backend) (v : RoundImpl) :
    (code (sharedName v256 v) (geo1 v1 v) (geo256 256 v256 v) (geo256 384 v256 v)).all
      (fun i => !isa.writesSp i) = true := by
  obtain hb := body_noSp (name := sharedName v256 v) (generate1_noSp v1 v) (generate256_noSp v256 v)
  refine Code.all_of_allInstrs ?_
  simp only [code, Code.allInstrs]
  obtain inner : Code.allInstrs (fun i => !isa.writesSp i)
      (.seq (.seq (.block entry) (dispatch (sharedName v256 v) (geo1 v1 v) (geo256 256 v256 v) (geo256 384 v256 v)))
        (.block VG.Impl.Mont.X86.Compact.restoreRegs)) = true := by
    rw [Code.allInstrs_eq, List.all_eq_true]
    intro i hi
    rw [writesSp_false (hb i hi)]
    rfl
  simp only [Code.allInstrs] at inner
  simp only [inner]
  rfl

/-- The pairs of a SHA-1 and a SHA-256 backend that the parameter search is
emitted for, best first: those for the same CPUs (both baselines or both SHA
extensions). Either other pair needs the features of one of these, which
runs both hashes with them. -/
def hashPairs : List (Proof.Sha1.X86.Variants.Backend × Proof.Sha256.X86.Variants.Backend) :=
  Proof.Variants.Sha1.X86.variants.flatMap fun v1 => Proof.Variants.Sha256.X86.variants.filterMap fun v256 =>
    if v1.suffix == v256.suffix then some (v1, v256) else none

end VG.Proof.Dsa.X86.Generation
