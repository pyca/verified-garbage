module

public import VerifiedGarbage.Proof.SlhDsa.X86_64.Thash4Sha2Verified
public import VerifiedGarbage.Proof.SlhDsa.X86_64.Thash4Sha2Seq
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.X86_64.Steps

-- separate module: the variant list's records (`Thash4Sha2Impls.lean`) evaluate the emitted code, which a change here need not repeat

/-!
# SLH-DSA on x86-64: SHA2's `thash1`

`thash1` (`Impl/SlhDsa/X86_64/Thash4Sha2.lean`) with one call of a
compression function writes lane 0's output (`one_correct`), by the lemmas
about `thash4`'s parts, so it meets `thash4Contract` for one lane
(`one_verified`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86_64.Thash4Sha2

open VG VG.X86_64
open VG.Impl.SlhDsa.X86_64.Thash4Sha2
open VG.Proof.SlhDsa.Thash4Sha2
open VG.Proof.Sha256 (md)
open VG.Proof.MdStream.X86_64 (CalleeOk)
open VG.Proof.SlhDsa.X86_64 (sha2Fam Thash4Pre thash4Contract thash4Changes msg outAt workLen retR)

variable {stk : Nat} {σ : State}

theorem one_correct (hp : Thash4Pre sha2Fam 16 stk σ) (hstk : 8 ≤ stk) {so : Nat} (hso : so ≤ 208) {name : String}
    {code : Prog isa} (hf : CalleeOk (P := Proof.Sha256.X86_64.Stream.paramsS so) md code) :
    WP isa (thash1 (oneStep name code)) σ (fun s' =>
      (∀ pk, MidTable pk σ.mem (σ.gpr .r8) → ∀ k < 1, Spec.Sha3.bytesAt s'.mem (outAt σ k) 16 = sha2Th pk (msg σ k) 16) ∧
      Frame (thash4Changes 16 stk σ) σ.mem s'.mem ∧ ∀ r ∈ calleeSaved, s'.gpr r = σ.gpr r) := by
  have hd := dims hp
  have hW := hd.work_fit
  have sl : Slots oSt0 oBuf0 := .inl ⟨rfl, rfl⟩
  have o : oScr = 1392 := rfl
  have o₁ : oSt0 = 1280 := rfl
  have o₂ : oSave = 1344 := rfl
  simp only [thash1, oneStep]
  refine WP.seq (WP.mono (pro_ok hp) fun t₀ ⟨b₀, h₀, l₀, _⟩ => ?_)
  -- the blocks
  refine WP.seq (WP.mono (build_ok hp b₀ sl (L := .r12) (by decide) (k := 0) (by decide) h₀
    (l₀ _ (Nat.le_refl _) (by decide))) fun t₁ ⟨k₁, c₁, e₁⟩ => ?_)
  have b₁ := Base.of_keeps hp b₀ sl k₁
  -- the compression
  refine WP.seq (WP.seq (WP.mono (args1_ok (by decide) (by decide)) fun t₂ ⟨d₂, s₂, x₂, v₂, m₂, r₂, w₂, g₂⟩ => ?_))
  refine WP.seq (call_ok hp hstk hso hf sl (by rw [w₂, b₁.wr]) (by rw [g₂ _ (by decide), b₁.rsp])
    (by rw [d₂, b₁.rbx]) (by rw [s₂, b₁.rbx]) (by rw [x₂, b₁.r15]) (by rw [v₂, b₁.rbx])
    fun t₃ r₃ w₃ g₃ f₃ e₃ x₃ => ?_)
  refine Steps.wp_mov fun t₄ u₄ => wp_subi fun t₅ u₅ => WP.block_nil ?_
  have m₅ : t₅.mem = t₃.mem := by rw [u₅.mem, u₄.mem]
  have hbx : t₅.gpr .rbx = W σ := by
    rw [u₅.gpr, u₄.gpr, x₃, v₂, b₁.rbx, sx_ofNat (by decide), add_sub_ofNat _ (by decide) (by decide), Nat.sub_self, ofNat_zero]
  have g₅ : ∀ r ∈ calleeSaved, t₅.gpr r = t₁.gpr r := fun r hr => by
    by_cases h : r = .rbx
    · subst h; rw [hbx, b₁.rbx]
    · rw [u₅.other _ h, u₄.other _ h, g₃ r hr, g₂ r hr]
  have w₅ : t₅.wr = σ.wr := by rw [u₅.wr, u₄.wr, w₃, w₂, b₁.wr]
  have r₅ : t₅.rd = σ.rd := by rw [u₅.rd, u₄.rd, r₃, r₂, b₁.rd]
  have h12 : t₅.gpr .r12 = laneP σ 0 := by
    rw [g₅ _ (by decide), k₁.gpr _ (by decide) (by decide) (by decide), h₀]
  rw [m₂] at f₃ e₃
  -- the output
  refine WP.block_append (WP.mono (out_ok hp (L := .r12) (by decide) (k := 0) (by decide) (st := oSt0) (by decide) h12
    hbx w₅ r₅ 4 (Nat.le_refl _)) fun t₆ ⟨g₆, r₆, w₆, c₆, f₆⟩ => ?_)
  have G₆ : ∀ r ∈ calleeSaved, t₆.gpr r = t₁.gpr r := fun r hr => by
    rw [g₆ r (by
      simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide), g₅ r hr]
  have b₆ : Base σ stk t₆ := by
    refine ⟨by rw [r₆, r₅], by rw [w₆, w₅], by rw [G₆ _ (by decide), b₁.rbx], by rw [G₆ _ (by decide), b₁.r13],
      by rw [G₆ _ (by decide), b₁.r14], by rw [G₆ _ (by decide), b₁.r15], by rw [G₆ _ (by decide), b₁.rsp],
      by rw [G₆ _ (by decide), b₁.rbp], fun i hi => ?_, ?_⟩
    · rw [← b₁.saved i hi]
      refine Mem.readW_congr fun j hj => ?_
      rw [add_ofNat, work_frame_out hp (by decide) f₆ (by simp only [workLen]; omega), m₅,
        call_byte hp hstk f₃ (by simp only [workLen]; omega) (by simp only [workLen]; omega)
          (by simp only [workLen]; omega) (by omega) (by omega)]
    · have F₃ : Frame [⟨W σ + BitVec.ofNat 64 oSt0, 32⟩, ⟨W σ + BitVec.ofNat 64 oScr, so⟩, below (σ.gpr .rsp) stk]
          t₁.mem t₃.mem := f₃.sub fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        · exact ⟨_, .head _, fun _ h => h⟩
        · exact ⟨_, .tail _ (.head _), fun _ h => h⟩
        · exact ⟨_, .tail _ (.tail _ (.head _)), Offset.sub_below _ hstk (by omega)⟩
      refine b₁.frame.trans ((frame_thash4 F₃ fun r hr => ?_).trans (frame_thash4 (m₅ ▸ f₆) fun r hr => ?_))
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        · exact .inl (Offset.sub_base _ (by decide))
        · exact .inl (Offset.sub_base _ (by omega))
        · exact .inr (.inl rfl)
      · rw [List.mem_singleton.mp hr]
        exact .inr (.inr ⟨0, by decide, by rw [outAt_eq hp]⟩)
  refine WP.mono (epi_ok hp b₆) fun t₇ ⟨m₇, c₇⟩ => ⟨fun pk hm k hk => ?_, by rw [m₇]; exact b₆.frame, c₇⟩
  obtain rfl : k = 0 := by omega
  rw [m₇, bytes_of_cont hp c₆, ← digest_take16, m₅, e₃]
  exact lane_out hp c₁ e₁ hm

/-- `thash1` over a compression function, once it is constant time and never
loads MXCSR. -/
theorem one_verified {so : Nat} (hso : so ≤ 208) {name : String} {code : Prog isa}
    (hf : CalleeOk (P := Proof.Sha256.X86_64.Stream.paramsS so) md code)
    (hmx : (thash1 (oneStep name code)).allInstrs (fun i => !loadsMxcsr i) = true)
    (hct : ConstantTime isa (thash4Contract sha2Fam 16 8).pre (thash4Contract sha2Fam 16 8).pub (thash1 (oneStep name code))) :
    Verified X86_64.target (thash1 (oneStep name code)) (thash4Contract sha2Fam 16 8 1) :=
  ⟨fun s hs => by
    obtain ⟨t, s', he, h1, h2, h3⟩ := one_correct hs (Nat.le_refl 8) hso (name := name) hf
    exact ⟨t, s', he, abiPreserved_of_exec hmx he ⟨h3, h2.readW (r := retR s) (by simp [Region.Contains])
      (ret_changes hs (by decide)) (by decide)⟩, h1, h2⟩, hct, ⟨_, sat_pre⟩⟩

end VG.Proof.SlhDsa.X86_64.Thash4Sha2
