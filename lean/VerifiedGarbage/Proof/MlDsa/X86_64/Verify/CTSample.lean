module

public import VerifiedGarbage.Proof.MlDsa.X86_64.Verify.CTStages
public import VerifiedGarbage.Proof.MlDsa.X86_64.Verify.StageC
import VerifiedGarbage.Proof.MlDsa.X86_64.Verify.Control
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.X86_64.TaintErase

/-!
# ML-DSA verification on x86-64: constant time, the samplers

The seed of each entry of `Â` (of each four, `aOct_tr`) is `ρ ‖ s ‖ r`,
and `c̃` a piece of the signature, public in both runs; each sampler's output
is masked with its result, without a branch but for `Â`'s (`sampledTail_tr`, `sampledTail8_tr`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86_64.Verify

open VG VG.X86_64 VG.Impl.MlDsa.X86_64.Verify
open VG.Proof.MlKem.X86_64
open VG.Spec.MlDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Proof.MlDsa.Verify (vHint vZ vCt aSeed)

/-- A well-formed hint `h`, and `z` small. -/
def HN (p : Params) (σ : State) (h : List (Vector Bool n)) : Prop :=
  vHint p (vSig p σ) = some h ∧ ∀ i < p.ℓ, normRq [toRq (vZ p (vSig p σ) i)] < p.γ₁ - p.β

/-- Before the samplers, after them and while sampling `Â`. -/
def Is (p : Params) (σ s : State) : Prop := ∃ h, HN p σ h ∧ S2 p h p.ℓ σ s ∧ s.gpr .r15 = flag True
def I4 (p : Params) (σ s : State) : Prop := ∃ h, HN p σ h ∧ S4 p h σ s
def IA (p : Params) (e : Nat) (σ s : State) : Prop := ∃ h, HN p σ h ∧ S3 p h e σ s

theorem IA.t {p : Params} {e : Nat} {σ s : State} (h : IA p e σ s) : T p σ s := let ⟨_, _, hs⟩ := h; hs.t

/-- The seeds of `SB8`, for the entries `e, …, e + 7`. -/
theorem GS.seed {p : Params} {h : List (Vector Bool n)} {e d : Nat} {σ s : State} (g : GS p h e d 8 σ s) {k : Nat} (hk : k < 8) :
    seed4 s.mem (pa s (sc oSB8)) k = aSeed (vPk p σ) ((e + k) / p.ℓ) ((e + k) % p.ℓ) := by
  unfold seed4
  rw [show pa s (sc oSB8) + BitVec.ofNat 64 (34 * k) = pa s (sc (oSB8 + 34 * k)) by
    simp only [pa]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]]
  exact g.done k hk

theorem slotBlock_tr {p : Params} {e j : Nat} {P : State → State → Prop}
    (hP : ∀ s₁ s₂, P s₁ s₂ → s₁.gpr .rbx = s₂.gpr .rbx) :
    RelCT isa P (.block (setSR p e j)) fun _ _ => True :=
  taintRel [.rbx] (fun s₁ s₂ h r hr => by simp only [List.mem_singleton] at hr; subst hr; exact hP s₁ s₂ h)
    (hc := .block []) (by
      unfold setSR setB
      rcases VG.Proof.MlKem.X86_64.loadImm_cases .rax (BitVec.ofNat 32 ((e + j) % p.ℓ)) with h₁ | ⟨_, h₁⟩ <;>
        rcases VG.Proof.MlKem.X86_64.loadImm_cases .rax (BitVec.ofNat 32 ((e + j) / p.ℓ)) with h₂ | ⟨_, h₂⟩ <;> rw [h₁, h₂]
      all_goals
        refine (congrArg Option.isSome
          (taint_eraseInv.check _ (Taint.ofRegs [.rbx]) (.block []) rfl).1).symm.trans ?_
      · change (taint.check (Taint.ofRegs [.rbx]) (.block [.mov32 .rax (.imm 0), .store8 { base := .rbx, disp := 0 } .rax,
          .mov32 .rax (.imm 0), .store8 { base := .rbx, disp := 0 } .rax]) (.block [])).isSome = true
        decide +kernel
      · change (taint.check (Taint.ofRegs [.rbx]) (.block [.mov32 .rax (.imm 0), .store8 { base := .rbx, disp := 0 } .rax,
          .alu32 .xor .rax (.reg .rax), .store8 { base := .rbx, disp := 0 } .rax]) (.block [])).isSome = true
        decide +kernel
      · change (taint.check (Taint.ofRegs [.rbx]) (.block [.alu32 .xor .rax (.reg .rax), .store8 { base := .rbx, disp := 0 } .rax,
          .mov32 .rax (.imm 0), .store8 { base := .rbx, disp := 0 } .rax]) (.block [])).isSome = true
        decide +kernel
      · change (taint.check (Taint.ofRegs [.rbx]) (.block [.alu32 .xor .rax (.reg .rax), .store8 { base := .rbx, disp := 0 } .rax,
          .alu32 .xor .rax (.reg .rax), .store8 { base := .rbx, disp := 0 } .rax]) (.block [])).isSome = true
        decide +kernel)

/-- The bytes of seed `j` of `SB8`, from `GS j` to `GS (j + 1)`. -/
theorem slot_tr {p : Params} (hp : p ∈ params) {e d j : Nat} (hj : j < 8) (he : e + j < p.k * p.ℓ)
    (hd : d ≤ p.k * p.ℓ) (hck : slotChk p j = true) :
    RelCT isa (RV p fun σ s => ∃ h, HN p σ h ∧ GS p h e d j σ s) (.block (setSR p e j))
      (RV p fun σ s => ∃ h, HN p σ h ∧ GS p h e d (j + 1) σ s) :=
  relInv (fun σ s hv ⟨h, hh, g⟩ => WP.mono (slot_ok hp hv hj he hd hck g) fun _ g' => ⟨h, hh, g'⟩)
    (slotBlock_tr fun x y h => (RV.lrel hp (fun _ _ h => let ⟨_, _, g⟩ := h; g.s3.t) h).2.2.1 .rbx (by decide))

theorem aOct_tr {P : Prims} (C : PrimsOk P) {p : Params} (hp : p ∈ params) {e d : Nat} (hed : e ≤ d)
    (hde : d ≤ e + 8) (hck : gChk p e = true) :
    RelCT isa (RV p (IA p d)) (aOct P p e) (RV p (IA p (e + 8))) := by
  have hck' := hck
  simp only [gChk, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hck'
  obtain ⟨⟨⟨⟨⟨hsl, hrej⟩, hin⟩, _⟩, _⟩, hl⟩ := hck'
  have hTG : ∀ σ s, (∃ h, HN p σ h ∧ GS p h e d 8 σ s) → T p σ s := fun _ _ ⟨_, _, g⟩ => g.s3.t
  refine relInv (fun σ s hv ⟨h, hh, hs⟩ => WP.mono (aOct_ok C hp hv hed hde hck hs) fun _ h' => ⟨h, hh, h'⟩) ?_
  unfold aOct
  refine RelCT.seq (RelCT.mono (seqR_tr (R := fun j => RV p fun σ s => ∃ h, HN p σ h ∧ GS p h e d j σ s) 8 0 fun j _ hj =>
    slot_tr hp (by omega_using [hj]) (by omega_using [hj, hl]) (by omega_using [hde, hl]) (hsl j (by omega_using [hj])))
    (fun x y ⟨σ₁, σ₂, v₁, v₂, pub, ⟨h₁, hh₁, s₁⟩, ⟨h₂, hh₂, s₂⟩⟩ => ⟨σ₁, σ₂, v₁, v₂, pub,
      ⟨h₁, hh₁, s₁, fun _ h => absurd h (Nat.not_lt_zero _)⟩, ⟨h₂, hh₂, s₂, fun _ h => absurd h (Nat.not_lt_zero _)⟩⟩)
    fun _ _ h => h) ?_
  unfold sampled8
  refine RelCT.seq (RelCT.sameBAnd (rej8At_tr C.rej8 C.rej8Ret (layOk p hp) hrej fun x y h => ?_) (fun x y h => ?_)
    (fun x y h => (RV.lrel hp hTG h).2.2))
    (sampledTail8_tr (ptr_ok (layOk p hp) hin) (show Reg.rbx ∈ bases by decide))
  · have L := RV.lrel hp hTG h
    obtain ⟨σ₁, σ₂, _, _, pub, ⟨_, _, gx⟩, ⟨_, _, gy⟩⟩ := h
    exact ⟨L.1, L.2.1, L.2.2, bytes272 fun k hk => by rw [gx.seed hk, gy.seed hk, pub.2.2.2.2.2.1]⟩
  · have L := RV.lrel hp hTG h
    exact ⟨WP.mono (rej8At_ok C.rej8 L.1 hrej) fun _ h' => ⟨_, h'.1⟩,
      WP.mono (rej8At_ok C.rej8 L.2.1 hrej) fun _ h' => ⟨_, h'.1⟩⟩

theorem aGrp_tr {P : Prims} (C : PrimsOk P) {p : Params} (hp : p ∈ params) {g : Nat}
    (hck : gChk p (8 * g) = true) : RelCT isa (RV p (IA p (8 * g))) (aGrp P p g) (RV p (IA p (8 * (g + 1)))) :=
  aOct_tr C hp (Nat.le_refl _) (by omega_using []) hck

theorem ballStage_tr {P : Prims} (C : PrimsOk P) {p : Params} (hp : p ∈ params) :
    RelCT isa (RV p (IA p (p.k * p.ℓ))) (sampled (ballAt P (.r13, 0) p.ctildeLen p.τ pC) pC) (RV p (I4 p)) := by
  have hc := sChk_all p hp
  simp only [sChk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨_, c5⟩, c6⟩, c7⟩, _⟩, c9⟩, _⟩, _⟩ := hc
  have hT : ∀ σ s, IA p (p.k * p.ℓ) σ s → T p σ s := fun _ _ h => h.t
  refine relInv (fun σ s hv ⟨h, hh, hs⟩ => WP.mono (ballStage_ok C hp hv hs) fun _ h' => ⟨h, hh, h'⟩) ?_
  unfold sampled
  refine RelCT.seq (RelCT.sameB (ballAt_tr C.ball (layOk p hp) c6 c5 fun x y h => ?_) (fun x y h => ?_)
    (fun x y h => (RV.lrel hp hT h).2.2)) (sampledTail_tr (ptr_ok (layOk p hp) c9) (show Reg.rbx ∈ bases by decide))
  · have L := RV.lrel hp hT h
    obtain ⟨σ₁, σ₂, _, _, pub, ⟨_, _, hx⟩, ⟨_, _, hy⟩⟩ := h
    exact ⟨L.1, L.2.1, L.2.2, by rw [hx.t.sigSlice (by omega_using [c7] : 0 + p.ctildeLen ≤ p.sigLen),
      hy.t.sigSlice (by omega_using [c7] : 0 + p.ctildeLen ≤ p.sigLen), pub.2.2.2.2.2.2.2.1]⟩
  · have L := RV.lrel hp hT h
    exact ⟨WP.mono (ballAt_ok C.ball L.1 c6 c5) fun _ h' => ⟨_, h'.1⟩,
      WP.mono (ballAt_ok C.ball L.2.1 c6 c5) fun _ h' => ⟨_, h'.1⟩⟩

/-- While copying `ρ`. -/
def IRho (p : Params) (j : Nat) (σ s : State) : Prop := ∃ h, HN p σ h ∧ RhoS p h j σ s

theorem copyK_tr {p : Params} (hp : p ∈ params) {j : Nat} (hj : j < 8) :
    RelCT isa (RV p (IRho p j)) (copy (sc (oSB8 + 34 * j)) (.rbp, 0) 32) (RV p (IRho p (j + 1))) := by
  have hc := rChk_all p hp j hj
  simp only [rChk, Bool.and_eq_true] at hc
  have hS := layOk p hp
  have hsd' := sepB_spec hc.1.1.1
  have hok : ∀ a ∈ copyArgs (sc (oSB8 + 34 * j)) (.rbp, 0) 32, a.2.Ok ∧ a.1 ∈ argRegs := by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨⟨ptr_ok hS hsd'.2.1, by decide⟩, ⟨ptr_ok hS hsd'.1, by decide⟩, ⟨show 32 < 2 ^ 31 by decide, by decide⟩⟩
  exact relInv (fun σ s hv ⟨h, hh, hs⟩ => WP.mono (copyK_ok hp hv hj hs) fun _ h' => ⟨h, hh, h'⟩)
    (copy_tr hok (show Reg.rbx ∈ bases by decide) (by decide) fun x y h =>
      (RV.lrel hp (fun _ _ h => let ⟨_, _, hs⟩ := h; hs.t) h).2.2)

theorem samples_tr {P : Prims} (C : PrimsOk P) {p : Params} (hp : p ∈ params) :
    RelCT isa (RV p (Is p)) (samples P p) (RV p (I4 p)) := by
  unfold samples rhos
  refine RelCT.seq (RelCT.mono (seqR_tr (R := fun j => RV p (IRho p j)) 8 0 fun j _ hj => copyK_tr hp (by omega_using [hj]))
    (fun x y h => ?_) (Q' := RV p (IA p 0)) fun x y h => ?_) (RelCT.seq (R := RV p (IA p (8 * (p.k * p.ℓ / 8)))) ?_
    (RelCT.seq (R := RV p (IA p (p.k * p.ℓ))) ?_ (ballStage_tr C hp)))
  · obtain ⟨σ₁, σ₂, v₁, v₂, pub, ⟨h₁, hh₁, s₁, f₁⟩, ⟨h₂, hh₂, s₂, f₂⟩⟩ := h
    exact ⟨σ₁, σ₂, v₁, v₂, pub, ⟨h₁, hh₁, s₁.t, s₁.hint, s₁.z, fun _ h => absurd h (Nat.not_lt_zero _), f₁⟩,
      ⟨h₂, hh₂, s₂.t, s₂.hint, s₂.z, fun _ h => absurd h (Nat.not_lt_zero _), f₂⟩⟩
  · obtain ⟨σ₁, σ₂, v₁, v₂, pub, ⟨h₁, hh₁, r₁⟩, ⟨h₂, hh₂, r₂⟩⟩ := h
    exact ⟨σ₁, σ₂, v₁, v₂, pub, ⟨h₁, hh₁, r₁.s3⟩, ⟨h₂, hh₂, r₂.s3⟩⟩
  · have := seqR_tr (R := fun g => RV p (IA p (8 * g))) (p.k * p.ℓ / 8) 0 fun g _ hg =>
      aGrp_tr C hp (gChk_all p hp g (by omega_using [hg]))
    rwa [Nat.zero_add] at this
  · have h4 := kl_ge p hp
    have hm := Nat.div_add_mod (p.k * p.ℓ) 8
    have hlt := Nat.mod_lt (p.k * p.ℓ) (show 8 > 0 by decide)
    unfold aTail
    rcases (by omega_using [] : p.k * p.ℓ % 8 = 0 ∨ (p.k * p.ℓ % 8 + 7) / 8 = 1) with h0 | h1
    · rw [show (p.k * p.ℓ % 8 + 7) / 8 = 0 by omega_using [h0], seqR, show 8 * (p.k * p.ℓ / 8) = p.k * p.ℓ by omega_using [h0]]
      exact nil_tr
    · rw [h1, seqR, seqR]
      have := aOct_tr C hp (e := p.k * p.ℓ - 8) (d := 8 * (p.k * p.ℓ / 8)) (by omega_using []) (by omega_using []) (gTail_all p hp)
      rw [show p.k * p.ℓ - 8 + 8 = p.k * p.ℓ by omega_using [h4]] at this
      exact RelCT.seq this nil_tr

end VG.Proof.MlDsa.X86_64.Verify
