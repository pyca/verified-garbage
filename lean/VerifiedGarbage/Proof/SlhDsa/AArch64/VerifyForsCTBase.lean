module

-- separate module: the taint checks of `forsPk`'s blocks, rebuilt only when its blocks change

public import VerifiedGarbage.Proof.SlhDsa.AArch64.VerifyForsGroup
public import VerifiedGarbage.Proof.SlhDsa.AArch64.ForsCTBase
public meta import VerifiedGarbage.Proof.SlhDsa.AArch64.VerifyForsGroup
public meta import VerifiedGarbage.Proof.SlhDsa.AArch64.ForsCTBase

/-!
# SLH-DSA (SHAKE) on AArch64: `forsPk` is constant time, its blocks

The taint analysis checks each block of `forsPk` (`Impl/SlhDsa/AArch64/Verify.lean`)
from the stack pointer and the registers both runs agree on, for each of
the six parameter sets (`Fors.As`): `x19` (`scratch`), `x20` (`kp`), `x21`
(`sig`), `x22` (the group's first tree), `x23` (the height) and the loops'
lane `x24` and tree `x25`, all public in verification. A lane's index at a
height is loaded from memory, which the analysis treats as secret: the proof
of what branches on it starts from its value (`VerifyForsCT.lean`), and so
does a loop over the lanes (`overLanes_rel`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.AArch64.ForsPk

open VG VG.AArch64
open VG.Spec.SlhDsa
open VG.Impl.SlhDsa.AArch64 (Layout thashArgs)
open VG.Proof.SlhDsa.AArch64.TreeBase (taintR relSeq)
open VG.Proof.SlhDsa.AArch64.Fors (Agree As)

section
variable {P : State → State → Prop}

theorem ct_x23 (hr : Agree P []) : RelCT isa P (.block [.movz .x .x23 0 0]) fun _ _ => True :=
  taintR _ hr (by taint_decide)

theorem ct_frestore (hr : Agree P [.x19]) :
    RelCT isa P (.block (Impl.SlhDsa.AArch64.restoreRegs 2 Impl.SlhDsa.AArch64.Verify.fsaved)) fun _ _ => True :=
  taintR _ hr (by taint_decide)

variable {p : Params} (hA : As p)
include hA

/-- The prologue and the indices. -/
theorem ct_fentry (hr : Agree P [.x0]) :
    RelCT isa P (.seq (.block Impl.SlhDsa.AArch64.Verify.fpro) (.seq (Impl.SlhDsa.AArch64.Fors.indices p.a p.k)
      (.block (Impl.SlhDsa.AArch64.movV .x22 (p.k - 4))))) fun _ _ => True := by
  rcases hA with ⟨-, ha, hk⟩ | ⟨-, ha, hk⟩ | ⟨-, ha, hk⟩ | ⟨-, ha, hk⟩ | ⟨-, ha, hk⟩ | ⟨-, ha, hk⟩ <;>
    simp only [ha, hk] <;> exact taintR _ hr (by taint_decide)

/-- A lane's leaf. -/
theorem ct_leafLane (hr : Agree P [.x19, .x20, .x21, .x24, .x25]) :
    RelCT isa P (.block (Impl.SlhDsa.AArch64.Verify.leafLane p)) fun _ _ => True := by
  simp only [Impl.SlhDsa.AArch64.Verify.leafLane, Impl.SlhDsa.AArch64.Verify.treeSig,
    Impl.SlhDsa.AArch64.Shake.layout, Layout.adrsOff, Layout.msgOff]
  rcases hA with ⟨hn, ha, hk⟩ | ⟨hn, ha, hk⟩ | ⟨hn, ha, hk⟩ | ⟨hn, ha, hk⟩ | ⟨hn, ha, hk⟩ | ⟨hn, ha, hk⟩ <;>
    simp only [hn, ha] <;> exact taintR _ hr (by taint_decide)

/-- The arguments of the call of `thash4` of a height. -/
theorem ct_argsH (hr : Agree P [.x19]) :
    RelCT isa P (.block (thashArgs ⟨p.n, p.len⟩ Layout.oA Layout.strideA (3 * p.n + 32))) fun _ _ => True := by
  rcases hA with ⟨hn, -, -⟩ | ⟨hn, -, -⟩ | ⟨hn, -, -⟩ | ⟨hn, -, -⟩ | ⟨hn, -, -⟩ | ⟨hn, -, -⟩ <;>
    simp only [hn, thashArgs, Layout.msgOff] <;> exact taintR _ hr (by taint_decide)

/-- A lane's index loaded. -/
theorem ct_upLoad (hr : Agree P [.x24]) : RelCT isa P (.block (upLoad p)) fun _ _ => True := by
  simp only [upLoad, Impl.SlhDsa.AArch64.Shake.layout, Layout.adrsOff]
  rcases hA with ⟨hn, -, -⟩ | ⟨hn, -, -⟩ | ⟨hn, -, -⟩ | ⟨hn, -, -⟩ | ⟨hn, -, -⟩ | ⟨hn, -, -⟩ <;>
    simp only [hn] <;> exact taintR _ hr (by taint_decide)

/-- A lane at a height past the load of its index, which branches on the index's bit. -/
theorem ct_upRest (hr : Agree P [.x10, .x19, .x21, .x23, .x24, .x25]) {c : Prog isa}
    (hc : Impl.SlhDsa.AArch64.Verify.forsUpLane p = .seq (.block (upLoad p)) c) : RelCT isa P c fun _ _ => True := by
  obtain rfl := (Code.seq.inj hc).2
  simp only [Impl.SlhDsa.AArch64.Verify.treeSig, Impl.SlhDsa.AArch64.Shake.layout, Layout.adrsOff, Layout.msgOff]
  rcases hA with ⟨hn, ha, hk⟩ | ⟨hn, ha, hk⟩ | ⟨hn, ha, hk⟩ | ⟨hn, ha, hk⟩ | ⟨hn, ha, hk⟩ | ⟨hn, ha, hk⟩ <;>
    simp only [hn, ha] <;> exact taintR _ hr (by taint_decide)

/-- The end of a height. -/
theorem ct_utail (hr : Agree P []) :
    RelCT isa P (.block [.addImm .x .x23 .x23 1, .subImm .x .x9 .x23 p.a]) fun _ _ => True := by
  rcases hA with ⟨-, ha, -⟩ | ⟨-, ha, -⟩ | ⟨-, ha, -⟩ | ⟨-, ha, -⟩ | ⟨-, ha, -⟩ | ⟨-, ha, -⟩ <;>
    simp only [ha] <;> exact taintR _ hr (by taint_decide)

/-- A lane's root. -/
theorem ct_rootLane (hr : Agree P [.x19, .x24, .x25]) :
    RelCT isa P (.block (Impl.SlhDsa.AArch64.Verify.rootLane p)) fun _ _ => True := by
  simp only [Impl.SlhDsa.AArch64.Verify.rootLane, Impl.SlhDsa.AArch64.Shake.layout, Layout.msgOff]
  rcases hA with ⟨hn, ha, hk⟩ | ⟨hn, ha, hk⟩ | ⟨hn, ha, hk⟩ | ⟨hn, ha, hk⟩ | ⟨hn, ha, hk⟩ | ⟨hn, ha, hk⟩ <;>
    simp only [hn] <;> exact taintR _ hr (by taint_decide)

omit hA in
/-- The next group's first tree. -/
theorem ct_nextGroup (hr : Agree P [.x22]) :
    RelCT isa P (.block Impl.SlhDsa.AArch64.Verify.nextGroup) fun _ _ => True :=
  taintR _ hr (by taint_decide)

omit hA in
/-- Code run for each lane, in two runs: that code in two runs at the same lane. -/
theorem overLanes_rel {S : Addr} {t₀ : Nat} (ht₀ : t₀ < 2 ^ 32) {c : Prog isa} {I₁ I₂ : Nat → State → Prop}
    (hI₁ : Stable I₁) (hI₂ : Stable I₂) {sp : Addr}
    (hs₁ : ∀ K u, I₁ K u → u.sp = sp) (hs₂ : ∀ K u, I₂ K u → u.sp = sp)
    (hct : ∀ K < 4, RelCT isa (fun a b => (I₁ K a ∧ LaneRegs S t₀ K a) ∧ (I₂ K b ∧ LaneRegs S t₀ K b)) c
      fun _ _ => True)
    (hc₁ : ∀ K < 4, ∀ u, I₁ K u → LaneRegs S t₀ K u → WP isa c u fun u' =>
      I₁ (K + 1) u' ∧ LaneRegs S t₀ K u' ∧ u'.gpr .x22 = u.gpr .x22)
    (hc₂ : ∀ K < 4, ∀ u, I₂ K u → LaneRegs S t₀ K u → WP isa c u fun u' =>
      I₂ (K + 1) u' ∧ LaneRegs S t₀ K u' ∧ u'.gpr .x22 = u.gpr .x22)
    (h₁ : ∀ u, I₁ 0 u → u.gpr .x19 = S ∧ u.gpr .x22 = BitVec.ofNat 64 t₀)
    (h₂ : ∀ u, I₂ 0 u → u.gpr .x19 = S ∧ u.gpr .x22 = BitVec.ofNat 64 t₀) :
    RelCT isa (fun a b => I₁ 0 a ∧ I₂ 0 b) (Impl.SlhDsa.AArch64.Verify.overLanes c) fun _ _ => True := by
  have start : ∀ {I : Nat → State → Prop}, Stable I →
      (∀ u, I 0 u → u.gpr .x19 = S ∧ u.gpr .x22 = BitVec.ofNat 64 t₀) → ∀ a, I 0 a →
      WP isa (.block lanesInit) a (LI S t₀ I 4) := fun {I} hI h a ha =>
    WP.mono (lanesInit_ok (P := fun K u => I K u ∧ u.gpr .x22 = BitVec.ofNat 64 t₀)
      (fun K u u' o h => ⟨hI K u u' o h.1, by rw [o.get .x22, h.2]⟩) (h a ha).1 (h a ha).2 ⟨ha, (h a ha).2⟩)
      fun u hu => ⟨by decide, by decide, hu.1.1, hu.2, hu.1.2⟩
  refine relSeq (taintR [.x19, .x22] (fun x y ⟨hx, hy⟩ => ⟨by rw [hs₁ _ _ hx, hs₂ _ _ hy], fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · rw [(h₁ x hx).1, (h₂ y hy).1]
    · rw [(h₁ x hx).2, (h₂ y hy).2]⟩) (by taint_decide)) (start hI₁ h₁) (start hI₂ h₂) ?_
  refine RelCT.mono (TreeBase.relLoop _ _ (fun m => ?_) (lanes_step ht₀ hI₁ hc₁) (lanes_step ht₀ hI₂ hc₂) 4)
    (fun _ _ h => h) fun _ _ _ => trivial
  by_cases hm : 1 ≤ m ∧ m ≤ 4
  swap
  · exact RelCT.of_false fun a b ⟨h, _⟩ => hm ⟨h.1, h.2.1⟩
  have hK : 4 - m < 4 := by omega
  refine RelCT.mono (P := fun a b => (I₁ (4 - m) a ∧ LaneRegs S t₀ (4 - m) a) ∧ (I₂ (4 - m) b ∧ LaneRegs S t₀ (4 - m) b))
    ?_ (fun a b ⟨ha, hb⟩ => ⟨⟨ha.2.2.1, ha.2.2.2.1⟩, ⟨hb.2.2.1, hb.2.2.2.1⟩⟩) fun _ _ h => h
  refine relSeq (B₁ := fun u => u.sp = sp) (B₂ := fun u => u.sp = sp) (hct _ hK)
    (fun a h => WP.mono (hc₁ _ hK a h.1 h.2) fun _ h' => hs₁ _ _ h'.1)
    (fun a h => WP.mono (hc₂ _ hK a h.1 h.2) fun _ h' => hs₂ _ _ h'.1) ?_
  exact taintR [] (fun x y ⟨hx, hy⟩ => ⟨by rw [hx, hy], fun _ h => absurd h List.not_mem_nil⟩) (by taint_decide)

end

end VG.Proof.SlhDsa.AArch64.ForsPk
