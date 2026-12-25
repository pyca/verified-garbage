module

public import VerifiedGarbage.Proof.MlDsa.X86_64.Verify.CTStages
public import VerifiedGarbage.Proof.MlDsa.X86_64.Verify.StageC
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.X86_64.TaintErase
import VerifiedGarbage.Proof.MlDsa.Verify.Norm
import VerifiedGarbage.Proof.MlDsa.X86_64.Sign.BlockTr
import VerifiedGarbage.Proof.MlDsa.X86_64.Verify.Control
import VerifiedGarbage.Proof.MlKem.Mem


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

/-- Before the samplers, after them, with `Â` and while sampling it. -/
def Is (p : Params) (σ s : State) : Prop := ∃ h, HN p σ h ∧ S2 p h p.ℓ σ s ∧ s.gpr .r15 = flag True
def I4 (p : Params) (σ s : State) : Prop := ∃ h, HN p σ h ∧ S4 p h (8 * (plan p).full) σ s
def IS (p : Params) (σ s : State) : Prop := ∃ h, HN p σ h ∧ SA p h (8 * (plan p).full) σ s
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
    (sampledTail8_tr (ptr_ok (layOk p hp) hin) (show Reg.rbx ∈ bases by decide) (by decide))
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
    RelCT isa (RV p (IS p)) (sampled (ballAt P (.r13, 0) p.ctildeLen p.τ pC) pC) (RV p (I4 p)) := by
  have hc := sChk_all p hp
  simp only [sChk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨_, c5⟩, c6⟩, c7⟩, _⟩, c9⟩, _⟩, _⟩, _⟩ := hc
  have hT : ∀ σ s, IS p σ s → T p σ s := fun _ _ ⟨_, _, h⟩ => h.t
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
    RelCT isa (RV p (IRho p j)) (Impl.MlDsa.X86_64.Sign.copy (sc (oSB8 + 34 * j)) (.r14, 0) 32) (RV p (IRho p (j + 1))) := by
  exact relInv (fun σ s hv ⟨h, hh, hs⟩ => WP.mono (copyK_ok hp hv hj hs) fun _ h' => ⟨h, hh, h'⟩)
    (Sign.copy_tr (by decide) (by decide) (by show oSB8 + 34 * j < 2 ^ 31; unfold oSB8; omega_using [hj]) (by decide) (by decide) fun x y h =>
      have L := (RV.lrel hp (fun _ _ h => let ⟨_, _, hs⟩ := h; hs.t) h).2.2
      ⟨L.1 .rbx (by decide), L.1 .r14 (by decide)⟩)

theorem matrixStart_tr {P : Prims} (C : PrimsOk P) {p : Params} (hp : p ∈ params) :
    RelCT isa (RV p (Is p)) (matrixStart P p) (RV p (IA p (8 * (plan p).full))) := by
  unfold matrixStart rhos
  refine RelCT.seq (RelCT.mono (seqR_tr (R := fun j => RV p (IRho p j)) 8 0 fun j _ hj => copyK_tr hp (by omega_using [hj]))
    (fun x y h => ?_) (Q' := RV p (IA p 0)) fun x y h => ?_) ?_
  · obtain ⟨σ₁, σ₂, v₁, v₂, pub, ⟨h₁, hh₁, s₁, f₁⟩, ⟨h₂, hh₂, s₂, f₂⟩⟩ := h
    exact ⟨σ₁, σ₂, v₁, v₂, pub, ⟨h₁, hh₁, s₁.t, s₁.hint, s₁.z, fun _ h => absurd h (Nat.not_lt_zero _), f₁⟩,
      ⟨h₂, hh₂, s₂.t, s₂.hint, s₂.z, fun _ h => absurd h (Nat.not_lt_zero _), f₂⟩⟩
  · obtain ⟨σ₁, σ₂, v₁, v₂, pub, ⟨h₁, hh₁, r₁⟩, ⟨h₂, hh₂, r₂⟩⟩ := h
    exact ⟨σ₁, σ₂, v₁, v₂, pub, ⟨h₁, hh₁, r₁.s3⟩, ⟨h₂, hh₂, r₂.s3⟩⟩
  · have := seqR_tr (R := fun g => RV p (IA p (8 * g))) (plan p).full 0 fun g _ hg =>
      aGrp_tr C hp (gChk_all p hp g (by have := full_le p hp; omega_using [hg, this]))
    rwa [Nat.zero_add] at this

/-- Two runs agree on the flag: whether they sample `Â`, or have it in the key. -/
theorem samples_tr {P : Prims} (C : PrimsOk P) {p : Params} (hp : p ∈ params) :
    RelCT isa (RV p (Is p)) (samples P p) (RV p (I4 p)) := by
  unfold samples
  refine RelCT.seq (RelCT.seq (R := RV p fun σ s => Is p σ s ∧ s.zf = some (σ.gpr .r8 == 0)) ?_
    (RelCT.ite (fun x y h => ?_) ?_ ?_)) (ballStage_tr C hp)
  · refine relInv (fun σ s hv ⟨h, hh, hs, h15⟩ => WP.mono (S2.test hp hv hs) fun _ ⟨h2, e, hz⟩ =>
      ⟨⟨h, hh, h2, e.trans h15⟩, hz⟩) (Sign.block_tr (rs := [.rbx]) rfl fun x y h r hr => ?_)
    simp only [List.mem_singleton] at hr; subst hr
    exact (RV.lrel hp (fun _ _ h => let ⟨_, _, hs, _⟩ := h; hs.t) h).2.2.1 .rbx (by decide)
  · obtain ⟨σ₁, σ₂, _, _, pub, ⟨_, z₁⟩, ⟨_, z₂⟩⟩ := h
    show x.zf.map (!·) = y.zf.map (!·)
    rw [z₁, z₂, pub.2.2.2.2.2.2.2.2]
  · refine RelCT.mono nil_tr (P := RV p (IS p)) (fun x y ⟨h, hb⟩ => ?_) fun _ _ h => h
    obtain ⟨σ₁, σ₂, v₁, v₂, pub, ⟨⟨h₁, hh₁, s₁, f₁⟩, z₁⟩, ⟨⟨h₂, hh₂, s₂, f₂⟩, _⟩⟩ := h
    have hb' : x.zf.map (!·) = some true := hb
    rw [z₁] at hb'
    have e₁ : σ₁.gpr .r8 ≠ 0 := by simpa using hb'
    exact ⟨σ₁, σ₂, v₁, v₂, pub, ⟨h₁, hh₁, s₁.sa v₁ e₁ f₁ _⟩,
      ⟨h₂, hh₂, s₂.sa v₂ (pub.2.2.2.2.2.2.2.2 ▸ e₁) f₂ _⟩⟩
  · refine RelCT.mono (P := RV p fun σ s => Is p σ s ∧ σ.gpr .r8 = 0) (relInv (fun σ s hv ⟨⟨h, hh, hs, h15⟩, h8⟩ =>
        WP.mono (matrixStart_ok C hp hv hs h15) fun _ h3 => ⟨h, hh, h3.sa h8⟩)
      (RelCT.mono (matrixStart_tr C hp) (fun _ _ ⟨σ₁, σ₂, v₁, v₂, pub, h₁, h₂⟩ => ⟨σ₁, σ₂, v₁, v₂, pub, h₁.1, h₂.1⟩)
        fun _ _ _ => trivial)) (fun x y ⟨h, hb⟩ => ?_) fun _ _ h => h
    obtain ⟨σ₁, σ₂, v₁, v₂, pub, ⟨s₁, z₁⟩, ⟨s₂, _⟩⟩ := h
    have hb' : x.zf.map (!·) = some false := hb
    rw [z₁] at hb'
    have e₁ : σ₁.gpr .r8 = 0 := by simpa using hb'
    exact ⟨σ₁, σ₂, v₁, v₂, pub, ⟨s₁, e₁⟩, ⟨s₂, pub.2.2.2.2.2.2.2.2 ▸ e₁⟩⟩

end VG.Proof.MlDsa.X86_64.Verify

end

/-!
# ML-DSA verification on x86-64: constant time, `w′₁`, the hash and the comparison

Each run's invariant is `SR` at the start of a row, with the facts after each
step of it (`IRX`), which give each call's trace the reduced inputs it needs.
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86_64.Verify

open VG VG.X86_64 VG.Impl.MlDsa.X86_64.Verify
open VG.Proof.MlKem.X86_64
open VG.Spec.MlDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Proof.MlDsa.Verify (vHint vZ vCt w1Row)

/-- Two runs whose states lie within the layout from states satisfying `T`. -/
theorem RV.lrelOf {p : Params} (hp : p ∈ params) {I : State → State → Prop}
    (hI : ∀ σ s, I σ s → ∃ s₀ W, T p σ s₀ ∧ PostB s₀ s W) {x y : State} (h : RV p I x y) :
    LRel (vR p) (vW p) x y := by
  obtain ⟨σ₁, σ₂, v₁, v₂, pub, i₁, i₂⟩ := h
  obtain ⟨x₀, _, t₁, hx⟩ := hI _ _ i₁
  obtain ⟨y₀, _, t₂, hy⟩ := hI _ _ i₂
  exact ⟨(t₁.lay hp v₁).post hx, (t₂.lay hp v₂).post hy, (T.sameB pub t₁ t₂).post hx hy⟩

/-- While computing with `e` entries of `Â` sampled, before `ẑ[j]`, with `f c` at `N`, and at the start of row `r`. -/
def IC (mont : Bool) (p : Params) (j e : Nat) (σ s : State) : Prop :=
  ∃ (h : List (Vector Bool n)) (A' : Nat → Nat → Poly) (q : Bool) (cH : Poly), SC mont p h A' (q = true) j cH 0 e σ s
def IN (mont : Bool) (f : Poly → Poly) (p : Params) (e : Nat) (σ s : State) : Prop :=
  ∃ (h : List (Vector Bool n)) (A' : Nat → Nat → Poly) (q : Bool) (cH : Poly), SC mont p h A' (q = true) p.ℓ cH 0 e σ s ∧
    PolyIs s.mem (pa s pN) (f cH)
def IR (mont : Bool) (p : Params) (r e : Nat) (σ s : State) : Prop :=
  ∃ (h : List (Vector Bool n)) (A' : Nat → Nat → Poly) (q : Bool) (cH : Poly), SR mont p h A' (q = true) cH r e σ s

/-- In row `r`, after a piece: `F` of the state at the start of the row. -/
def IRX (mont : Bool) (p : Params) (r e : Nat)
    (F : List (Vector Bool n) → (Nat → Nat → Poly) → Poly → State → State → State → Prop) (σ s : State) : Prop :=
  ∃ (h : List (Vector Bool n)) (A' : Nat → Nat → Poly) (q : Bool) (cH : Poly) (s₀ : State),
    SR mont p h A' (q = true) cH r e σ s₀ ∧ F h A' cH σ s₀ s

section
variable {mont : Bool} {p : Params} {r e : Nat}
  {F F' : List (Vector Bool n) → (Nat → Nat → Poly) → Poly → State → State → State → Prop}

theorem IRX.lrel (hp : p ∈ params) (hF : ∀ h A' cH σ s₀ s, F h A' cH σ s₀ s → ∃ W, PostB s₀ s W) {x y : State}
    (h : RV p (IRX mont p r e F) x y) : LRel (vR p) (vW p) x y :=
  RV.lrelOf hp (fun _ _ ⟨_, _, _, _, s₀, hs, hf⟩ => let ⟨W, hW⟩ := hF _ _ _ _ _ _ hf; ⟨s₀, W, hs.t, hW⟩) h

theorem IRX.step {c : Prog isa}
    (hw : ∀ h A' (q : Bool) cH σ s₀ s, VPre p σ → SR mont p h A' (q = true) cH r e σ s₀ → F h A' cH σ s₀ s →
      WP isa c s (F' h A' cH σ s₀))
    (ht : RelCT isa (RV p (IRX mont p r e F)) c fun _ _ => True) : RelCT isa (RV p (IRX mont p r e F)) c (RV p (IRX mont p r e F')) :=
  relInv (fun σ s hv ⟨h, A', q, cH, s₀, hs, hf⟩ => WP.mono (hw h A' q cH σ s₀ s hv hs hf)
    fun _ h' => ⟨h, A', q, cH, s₀, hs, h'⟩) ht

end

/-! ## `ẑ` and `-ĉ` -/

theorem nttZ_tr {P : Prims} (C : PrimsOk P) {p : Params} (hp : p ∈ params) {i e : Nat} (hi : i < p.ℓ) :
    RelCT isa (RV p (IC P.montgomery p i e)) (nttAt P (pZ i)) (RV p (IC P.montgomery p (i + 1) e)) := by
  have hc := nttChk_all p hp
  simp only [nttChk, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hc
  obtain ⟨⟨c1, _⟩, _⟩ := hc.1.1.1 i hi
  have hT : ∀ σ s, IC P.montgomery p i e σ s → T p σ s := fun _ _ ⟨_, _, _, _, hs⟩ => hs.t
  refine relInv (fun σ s hv ⟨h, A', q, cH, hs⟩ => WP.mono (nttZ_ok C hp hv hi hs) fun _ h' => ⟨h, A', q, cH, h'⟩)
    (ipAt_tr C.ntt (layOk p hp) c1 fun x y hxy => ?_)
  have L := RV.lrel hp hT hxy
  obtain ⟨_, _, _, _, _, ⟨_, _, _, _, hx⟩, ⟨_, _, _, _, hy⟩⟩ := hxy
  refine ⟨L.1, L.2.1, ?_, ?_, L.2.2⟩
  · have := hx.z i hi; rw [ifn (Nat.lt_irrefl _)] at this; exact this.1
  · have := hy.z i hi; rw [ifn (Nat.lt_irrefl _)] at this; exact this.1

theorem zeroN_tr {mont : Bool} {p : Params} (hp : p ∈ params) {e : Nat} :
    RelCT isa (RV p (IC mont p p.ℓ e)) zeroN (RV p (IN mont (fun _ => zero) p e)) := by
  have hc := negChk_all p hp
  simp only [negChk, Bool.and_eq_true] at hc
  have hT : ∀ σ s, IC mont p p.ℓ e σ s → T p σ s := fun _ _ ⟨_, _, _, _, hs⟩ => hs.t
  refine relInv (fun σ s hv ⟨h, A', q, cH, hs⟩ => WP.mono (zeroN_ok hp hv hs) fun _ h' => ⟨h, A', q, cH, h'⟩) ?_
  have hw : ∀ x : State, WP isa (.block [.mov32 .rax (.imm 0)]) x fun x' => ∃ W, PostB x x' W := fun x =>
    WP.mono (WP.keep [.rax] (Q := fun x' => x'.mem = x.mem) (by xrun) (by decide)) fun x' ⟨hm, k⟩ =>
      ⟨_, (postB_of_keep k (by decide) (by rw [hm]; exact Frame.refl _ _) : PPostB x x' [])⟩
  exact RelCT.seq (RelCT.sameB (Sign.block_tr (rs := []) rfl fun _ _ _ _ h => absurd h List.not_mem_nil)
    (fun x y _ => ⟨hw x, hw y⟩) fun _ _ h => (RV.lrel hp hT h).2.2)
    (mask_tr (ptr_ok (layOk p hp) hc.1.1.1.1) (by decide) (N := 256) (by decide) fun _ _ h => h)

theorem negSub_tr {P : Prims} (C : PrimsOk P) {p : Params} (hp : p ∈ params) {e : Nat} :
    RelCT isa (RV p (IN P.montgomery (fun _ => zero) p e)) (subAt P pN pC) (RV p (IN P.montgomery (sub zero) p e)) := by
  have hc := negChk_all p hp
  simp only [negChk, Bool.and_eq_true] at hc
  have hT : ∀ σ s, IN P.montgomery (fun _ => zero) p e σ s → T p σ s := fun _ _ ⟨_, _, _, _, hs, _⟩ => hs.t
  refine relInv (fun σ s hv ⟨h, A', q, cH, hs, hz⟩ => WP.mono (negSub_ok hp hv C hs hz) fun _ h' => ⟨h, A', q, cH, h'⟩)
    (subAt_tr C.sub (layOk p hp) hc.1.1.2 fun x y hxy => ?_)
  have L := RV.lrel hp hT hxy
  obtain ⟨_, _, _, _, _, ⟨_, _, _, _, hx, zx⟩, ⟨_, _, _, _, hy, zy⟩⟩ := hxy
  exact ⟨L.1, L.2.1, ⟨zx.1, hx.c.1⟩, ⟨zy.1, hy.c.1⟩, L.2.2⟩

theorem nttN_tr {P : Prims} (C : PrimsOk P) {p : Params} (hp : p ∈ params) {e : Nat} :
    RelCT isa (RV p (IN P.montgomery (sub zero) p e)) (nttAt P pN) (RV p (IR P.montgomery p 0 e)) := by
  have hc := nttChk_all p hp
  simp only [nttChk, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hc
  obtain ⟨⟨⟨_, c1⟩, _⟩, _⟩ := hc
  have hT : ∀ σ s, IN P.montgomery (sub zero) p e σ s → T p σ s := fun _ _ ⟨_, _, _, _, hs, _⟩ => hs.t
  refine relInv (fun σ s hv ⟨h, A', q, cH, hs, hN⟩ => WP.mono (nttN_ok hp hv C hs hN) fun _ h' => ⟨h, A', q, cH, h'⟩)
    (ipAt_tr C.ntt (layOk p hp) c1 fun x y hxy => ?_)
  have L := RV.lrel hp hT hxy
  obtain ⟨_, _, _, _, _, ⟨_, _, _, _, _, hx⟩, ⟨_, _, _, _, _, hy⟩⟩ := hxy
  exact ⟨L.1, L.2.1, hx.1, hy.1, L.2.2⟩

/-! ## A row -/

section Row
variable {P : Prims} (C : PrimsOk P) {p : Params} (hp : p ∈ params) {r e : Nat} (hr : r < p.k)
include C hp hr

omit C hp hr in
theorem keyRow_bases (p : Params) : ∀ b ∈ vRk p ++ vW p, b.1 ∈ bases := by
  intro b hb
  simp only [vRk, vW, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl <;> simp only [bases, List.mem_cons, true_or, or_true]

omit C hp hr in
/-- A state in a row, by its flag. -/
theorem IRX.flag {x y : State} {F : State → State → State → Prop} {b : Bool}
    (h : RV p (IRX P.montgomery p r e fun _ _ _ σ s₀ s => F σ s₀ s ∧ s.zf = some (σ.gpr .r8 == 0)) x y)
    (hb : x.zf.map (!·) = some b) :
    RV p (IRX P.montgomery p r e fun _ _ _ σ s₀ s => F σ s₀ s ∧ (!(σ.gpr .r8 == 0)) = b) x y := by
  obtain ⟨σ₁, σ₂, v₁, v₂, pub, ⟨h₁, A₁, q₁, c₁, x₀, hx, f₁, z₁⟩, ⟨h₂, A₂, q₂, c₂, y₀, hy, f₂, _⟩⟩ := h
  rw [z₁] at hb
  have e₁ : (!(σ₁.gpr .r8 == 0)) = b := Option.some.inj hb
  exact ⟨σ₁, σ₂, v₁, v₂, pub, ⟨h₁, A₁, q₁, c₁, x₀, hx, f₁, e₁⟩,
    ⟨h₂, A₂, q₂, c₂, y₀, hy, f₂, by rw [← pub.2.2.2.2.2.2.2.2]; exact e₁⟩⟩

/-- Two runs agree on the flag: whether they take the row from the key, or unpack and transform `t₁[r]`. -/
theorem keyRow_tr (he : p.ℓ * (r + 1) ≤ e) : RelCT isa (RV p (IRX P.montgomery p r e fun _ _ _ _ s₀ s => RB p r s₀ s)) (keyRow P p r)
    (RV p (IRX P.montgomery p r e fun _ A' cH σ s₀ s => RF5 P.montgomery p σ A' cH r s₀ s)) := by
  have R := rowC hp hr
  have hS := layOk p hp
  obtain ⟨_, cD, cK⟩ := keyRow_chk p hp
  unfold keyRow
  refine RelCT.seq (IRX.step (F' := fun _ _ _ σ s₀ s => RB p r s₀ s ∧ s.zf = some (σ.gpr .r8 == 0))
    (fun h A' q cH σ s₀ s hv hs hf => keyFlag_ok hp hv hr hs hf)
    (Sign.block_tr (rs := [.rbx]) rfl fun x y hxy r' hr' => ?_)) ?_
  · simp only [List.mem_singleton] at hr'; subst hr'
    exact (IRX.lrel hp (fun _ _ _ _ _ _ hf => ⟨_, hf.1⟩) hxy).2.2.1 .rbx (by decide)
  refine RelCT.ite (fun x y hxy => ?_) ?_ ?_
  · obtain ⟨σ₁, σ₂, _, _, pub, ⟨_, _, _, _, _, _, _, z₁⟩, ⟨_, _, _, _, _, _, _, z₂⟩⟩ := hxy
    show x.zf.map (!·) = y.zf.map (!·)
    rw [z₁, z₂, pub.2.2.2.2.2.2.2.2]
  · refine RelCT.mono (IRX.step (F := fun _ _ _ σ s₀ s => RB p r s₀ s ∧ (!(σ.gpr .r8 == 0)) = true)
      (F' := fun _ A' cH σ s₀ s => RF5 P.montgomery p σ A' cH r s₀ s)
      (fun h A' q cH σ s₀ s hv hs hf => keyDot_ok C hp hv hr hs hf.1 (by simpa using hf.2))
      (dotAt_tr (C.dot _ R.l) (rbs := vRk p) (fun b hb => ⟨cK b hb, keyRow_bases p b hb⟩) (cD r hr) fun x y hxy => ?_)) (fun x y ⟨hxy, hb⟩ => IRX.flag hxy hb)
      fun _ _ h => h
    have L := IRX.lrel hp (fun _ _ _ _ _ _ hf => ⟨_, hf.1.1⟩) hxy
    obtain ⟨_, _, v₁, v₂, _, ⟨_, _, _, _, _, sx, hx, bx⟩, ⟨_, _, _, _, _, sy, hy, by'⟩⟩ := hxy
    have e₁ := (by simpa using bx : _ ≠ _); have e₂ := (by simpa using by' : _ ≠ _)
    exact ⟨RB.layK hp v₁ hr sx hx e₁, RB.layK hp v₂ hr sy hy e₂, RB.kred hp v₁ hr sx hx e₁,
      RB.kred hp v₂ hr sy hy e₂, L.2.2⟩
  refine RelCT.mono (P := RV p (IRX P.montgomery p r e fun _ _ _ σ s₀ s => RB p r s₀ s ∧ (!(σ.gpr .r8 == 0)) = false)) ?_
    (fun x y ⟨hxy, hb⟩ => IRX.flag hxy hb) fun _ _ h => h
  refine RelCT.seq (RelCT.seq (IRX.step (F' := fun _ _ _ σ s₀ s => RF2 p σ r s₀ s ∧ σ.gpr .r8 = 0)
    (fun h A' q cH σ s₀ s hv hs hf => WP.mono (row1_ok C hp hv hr hs hf.1) fun _ h' => ⟨h', by simpa using hf.2⟩)
    (unpackT1At_tr C.unpackT1 hS R.t1 fun x y hxy => IRX.lrel hp (fun _ _ _ _ _ _ hf => ⟨_, hf.1.1⟩) hxy))
    (IRX.step (F' := fun _ _ _ σ s₀ s => RF3 P.montgomery p σ r s₀ s ∧ σ.gpr .r8 = 0)
    (fun h A' q cH σ s₀ s hv hs hf => WP.mono (row2_ok C hp hv hr hs hf.1) fun _ h' => ⟨h', hf.2⟩)
    (ipAt_tr C.ntt hS R.ipT fun x y hxy => ?_)))
    (IRX.step (F' := fun _ A' cH σ s₀ s => RF5 P.montgomery p σ A' cH r s₀ s)
    (fun h A' q cH σ s₀ s hv hs hf => row3_ok C hp hv hr hs he hf.1 hf.2)
    (dotAt_tr (C.dot _ R.l) hS R.dot fun x y hxy => ?_))
  · have L := IRX.lrel hp (fun _ _ _ _ _ _ hf => ⟨_, hf.1.1.1⟩) hxy
    obtain ⟨_, _, _, _, _, ⟨_, _, _, _, _, _, hx⟩, ⟨_, _, _, _, _, _, hy⟩⟩ := hxy
    exact ⟨L.1, L.2.1, hx.1.2.1, hy.1.2.1, L.2.2⟩
  · have L := IRX.lrel hp (fun _ _ _ _ _ _ hf => ⟨_, hf.1.1.1⟩) hxy
    obtain ⟨_, _, v₁, v₂, _, ⟨_, _, _, _, _, sx, hx⟩, ⟨_, _, _, _, _, sy, hy⟩⟩ := hxy
    exact ⟨L.1, L.2.1, RF3.red hp v₁ hr sx he hx.1 hx.2, RF3.red hp v₂ hr sy he hy.1 hy.2, L.2.2⟩

theorem rowRest_tr (he : p.ℓ * (r + 1) ≤ e) :
    RelCT isa (RV p (IRX P.montgomery p r e fun _ _ _ _ s₀ s => RB p r s₀ s)) (row P p r) fun _ _ => True := by
  have R := rowC hp hr
  have hS := layOk p hp
  unfold row
  refine RelCT.seq (keyRow_tr C hp hr he) ?_
  refine RelCT.seq (IRX.step (F' := fun _ A' cH σ s₀ s => RF6 p σ A' cH r s₀ s)
    (fun h A' q cH σ s₀ s hv hs hf => row5_ok C hp hv hr hs hf)
    (ipAt_tr C.invNtt hS R.ipW fun x y hxy => ?_)) ?_
  · have L := IRX.lrel hp (fun _ _ _ _ _ _ hf => ⟨_, hf.1.1⟩) hxy
    obtain ⟨_, _, _, _, _, ⟨_, _, _, _, _, _, hx⟩, ⟨_, _, _, _, _, _, hy⟩⟩ := hxy
    exact ⟨L.1, L.2.1, hx.2.1, hy.2.1, L.2.2⟩
  refine useHintPackAt_tr C.useHintPack hS R.g2 R.len R.uh fun x y hxy => ?_
  have L := IRX.lrel hp (fun _ _ _ _ _ _ hf => ⟨_, hf.1.1⟩) hxy
  obtain ⟨_, _, v₁, v₂, _, ⟨_, _, _, _, _, sx, hx⟩, ⟨_, _, _, _, _, sy, hy⟩⟩ := hxy
  exact ⟨L.1, L.2.1, ⟨hx.2.1, RB.hint hp v₁ hr sx hx.1⟩, ⟨hy.2.1, RB.hint hp v₂ hr sy hy.1⟩, L.2.2⟩

theorem row_tr (he : p.ℓ * (r + 1) ≤ e) :
    RelCT isa (RV p (IR P.montgomery p r e)) (row P p r) (RV p (IR P.montgomery p (r + 1) e)) :=
  relInv (fun _ _ hv ⟨h, A', q, cH, hs⟩ => WP.mono (row_ok C hp hv hr hs he) fun _ h' => ⟨h, A', q, cH, h'.1⟩)
    (RelCT.mono (rowRest_tr C hp hr he) (fun x y ⟨σ₁, σ₂, v₁, v₂, pub, ⟨h₁, A₁, q₁, c₁, hx⟩, ⟨h₂, A₂, q₂, c₂, hy⟩⟩ =>
      ⟨σ₁, σ₂, v₁, v₂, pub, ⟨h₁, A₁, q₁, c₁, x, hx, RB.refl x⟩, ⟨h₂, A₂, q₂, c₂, y, hy, RB.refl y⟩⟩) fun _ _ h => h)

end Row

/-! ## `μ`, and seven entries with blocks absorbed -/

theorem IR.t {mont : Bool} {p : Params} {r e : Nat} {σ s : State} (h : IR mont p r e σ s) : T p σ s :=
  let ⟨_, _, _, _, hs⟩ := h; hs.t

theorem openMsg_tr {mont : Bool} {p : Params} (hp : p ∈ params) {e : Nat} :
    RelCT isa (RV p (IR mont p 0 e)) openMsg (RV p (IR mont p 0 e)) := by
  refine relInv (fun σ s hv ⟨h, A', q, cH, hs⟩ => WP.mono (openMsg_ok hp hv hs) fun _ h' => ⟨h, A', q, cH, h'.1⟩) ?_
  have hc := openChk p hp
  simp only [openC, Bool.and_eq_true] at hc
  have c0 := hc.1.1.1.1.1
  have hL := fun x y (h : RV p (IR mont p 0 e) x y) => RV.lrel hp (fun _ _ h => h.t) h
  unfold openMsg
  refine RelCT.seq (RelCT.sameB (kzero_tr fun x y h => (hL x y h).2.2.1 .rbx (by decide)) (fun x y h => ?_)
      fun x y h => (hL x y h).2.2)
    (Sign.copy_tr (by decide) (by decide) (by decide) (by decide) (by decide) fun x y h =>
      ⟨h.1 .rbx (by decide), h.1 .r12 (by decide)⟩)
  exact ⟨WP.mono (kzero_ok x ((hL x y h).1.cW c0)) fun _ h' => ⟨_, h'.1⟩,
    WP.mono (kzero_ok y ((hL x y h).2.1.cW c0)) fun _ h' => ⟨_, h'.1⟩⟩

/-- Two runs whose test of the flag agrees. -/
theorem flagTest_tr {p : Params} (hp : p ∈ params) {I : State → State → Prop} (hT : ∀ σ s, I σ s → T p σ s)
    (hI : ∀ σ s s', VPre p σ → I σ s → PPostB s s' [] → s'.gpr .r15 = s.gpr .r15 → I σ s') :
    RelCT isa (RV p I) (.block testFlag) (RV p fun σ s => I σ s ∧ s.zf = some (σ.gpr .r8 == 0)) :=
  relInv (fun σ s hv hs => WP.mono (testFlag_ok (hT _ _ hs) (((hT _ _ hs).lay hp hv).inR (nilChk p hp).1))
      fun s' ⟨hP, h15, _, hz⟩ => ⟨hI σ s s' hv hs hP h15, hz⟩)
    (Sign.block_tr (rs := [.rbx]) rfl fun x y h r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact (RV.lrel hp hT h).2.2.1 .rbx (by decide))

/-- The branch on the flag, in two runs. -/
theorem flagIte_tr {p : Params} {I : State → State → Prop} {c₁ c₂ : Prog isa} {Q : State → State → Prop}
    (h₁ : RelCT isa (RV p fun σ s => I σ s ∧ σ.gpr .r8 ≠ 0) c₁ Q)
    (h₂ : RelCT isa (RV p fun σ s => I σ s ∧ σ.gpr .r8 = 0) c₂ Q) :
    RelCT isa (RV p fun σ s => I σ s ∧ s.zf = some (σ.gpr .r8 == 0)) (.ite .ne c₁ c₂) Q := by
  have H : ∀ {x y : State} {b : Bool}, RV p (fun σ s => I σ s ∧ s.zf = some (σ.gpr .r8 == 0)) x y →
      x.zf.map (!·) = some b → RV p (fun σ s => I σ s ∧ (σ.gpr .r8 == 0) = !b) x y := by
    rintro x y b ⟨σ₁, σ₂, v₁, v₂, pub, ⟨i₁, z₁⟩, ⟨i₂, _⟩⟩ hb
    rw [z₁] at hb
    have e₁ : (σ₁.gpr .r8 == 0) = !b := by rw [← Option.some.inj hb, Bool.not_not]
    exact ⟨σ₁, σ₂, v₁, v₂, pub, ⟨i₁, e₁⟩, ⟨i₂, by rw [← pub.2.2.2.2.2.2.2.2]; exact e₁⟩⟩
  refine RelCT.ite (fun x y h => ?_) (RelCT.mono h₁ (fun x y ⟨h, hb⟩ => ?_) fun _ _ h => h)
    (RelCT.mono h₂ (fun x y ⟨h, hb⟩ => ?_) fun _ _ h => h)
  · obtain ⟨σ₁, σ₂, _, _, pub, ⟨_, z₁⟩, ⟨_, z₂⟩⟩ := h
    show x.zf.map (!·) = y.zf.map (!·)
    rw [z₁, z₂, pub.2.2.2.2.2.2.2.2]
  · obtain ⟨σ₁, σ₂, v₁, v₂, pub, ⟨i₁, e₁⟩, ⟨i₂, e₂⟩⟩ := H h hb
    exact ⟨σ₁, σ₂, v₁, v₂, pub, ⟨i₁, by simpa using e₁⟩, ⟨i₂, by simpa using e₂⟩⟩
  · obtain ⟨σ₁, σ₂, v₁, v₂, pub, ⟨i₁, e₁⟩, ⟨i₂, e₂⟩⟩ := H h hb
    exact ⟨σ₁, σ₂, v₁, v₂, pub, ⟨i₁, by simpa using e₁⟩, ⟨i₂, by simpa using e₂⟩⟩

theorem IR.keep {mont : Bool} {p : Params} (hp : p ∈ params) {r e : Nat} (hr : r ≤ p.k) (σ s s' : State) (hv : VPre p σ)
    (h : IR mont p r e σ s) (hP : PPostB s s' []) (h15 : s'.gpr .r15 = s.gpr .r15) : IR mont p r e σ s' :=
  let ⟨h, A', q, cH, hs⟩ := h
  ⟨h, A', q, cH, hs.keep hp hv hP h15 ((nilChk p hp).2 r (Nat.lt_succ_of_le hr))⟩

section
variable {P : Prims} (C : PrimsOk P) {p : Params} (hp : p ∈ params) {e d m r : Nat} (R : BatchC p e d m r)
include C hp R

/-- While writing the seeds of seven entries. -/
def ISd (mont : Bool) (p : Params) (r e j : Nat) (σ s : State) : Prop :=
  ∃ s₀, (IR mont p r (e + 1) σ s₀ ∧ σ.gpr .r8 = 0) ∧ SeedI p σ e s₀ j s

theorem hept_tr : RelCT isa (RV p fun σ s => IR P.montgomery p r (e + 1) σ s ∧ σ.gpr .r8 = 0) (aHept P p e d m)
    fun _ _ => True := by
  have hL := fun j x y (h : RV p (ISd P.montgomery p r e j) x y) =>
    RV.lrelOf hp (fun _ _ ⟨s₀, hs, g⟩ => ⟨s₀, _, hs.1.t, g.b⟩) h
  have hS := layOk p hp
  unfold aHept
  refine RelCT.seq (RelCT.mono (seqR_tr (R := fun j => RV p (ISd P.montgomery p r e j)) 8 0 fun j _ hj =>
      relInv (fun σ s hv ⟨s₀, hs, g⟩ => WP.mono (seed_ok hp (hs.1.t.lay hp hv) R.le (by omega_using [hj]) g)
        fun _ g' => ⟨s₀, hs, g'⟩) (slotBlock_tr fun x y h => (hL j x y h).2.2.1 .rbx (by decide)))
    (fun x y ⟨σ₁, σ₂, v₁, v₂, pub, hx, hy⟩ => ⟨σ₁, σ₂, v₁, v₂, pub, ⟨x, hx, ?_⟩, ⟨y, hy, ?_⟩⟩) fun _ _ h => h) ?_
  · obtain ⟨⟨_, _, _, _, hs⟩, h8⟩ := hx; exact .zero e (hs.rho h8)
  · obtain ⟨⟨_, _, _, _, hs⟩, h8⟩ := hy; exact .zero e (hs.rho h8)
  refine RelCT.seq (RelCT.sameBAnd (rej7At_tr C.rej7 hS R.rej fun x y h => ?_) (fun x y h => ?_)
    (fun x y h => (hL 8 x y h).2.2))
    (sampledTail8_tr (ptr_ok hS R.ia) (show Reg.rbx ∈ bases by decide) (by decide))
  · have L := hL 8 x y h
    obtain ⟨σ₁, σ₂, _, _, pub, ⟨_, _, gx⟩, ⟨_, _, gy⟩⟩ := h
    exact ⟨L.1, L.2.1, L.2.2, bytes272 fun k hk => by rw [gx.seed hk, gy.seed hk, pub.2.2.2.2.2.1]⟩
  · have L := hL 8 x y h
    exact ⟨WP.mono (rej7At_ok C.rej7 L.1 R.rej) fun _ h' => ⟨_, h'.1⟩,
      WP.mono (rej7At_ok C.rej7 L.2.1 R.rej) fun _ h' => ⟨_, h'.1⟩⟩

theorem batch_tr (hr : r ≤ p.k) :
    RelCT isa (RV p (IR P.montgomery p r (e + 1))) (batch P p e d m) (RV p (IR P.montgomery p r (e + 8))) := by
  refine relInv (fun σ s hv ⟨h, A', q, cH, hs⟩ => WP.mono (batch_ok C hp hv R hr hs)
    fun _ ⟨⟨A'', q', h', _⟩, _⟩ => ⟨h, A'', q', cH, h'⟩) ?_
  exact RelCT.seq (flagTest_tr hp (fun _ _ h => h.t) (IR.keep hp hr))
    (flagIte_tr (RelCT.mono nil_tr (fun _ _ h => h) fun _ _ _ => trivial) (hept_tr C hp R))

end

/-! ## The end of the hash, and the comparison -/

section
variable {P : Prims} (hK : KeccakOk P) {p : Params} (hp : p ∈ params) {d : Nat} (R : FinC p d)
include hK hp R

theorem absorbFrom_tr {d' : Nat} (hd : d' = 0 ∨ d' = d) :
    RelCT isa (RV p (T p)) (absorbFrom P p d') (RV p (T p)) :=
  relInv (fun σ s hv ht => WP.mono (absorbFrom_ok hK hp hv R ht hd) fun _ h => ht.step hp hv h.1 R.t)
    (RelCT.mono (kabs_tr hK.absorb (layOk p hp) R.k (by rcases hd with rfl | rfl; exacts [R.m0, R.m]) (by decide))
      (fun _ _ h => RV.lrel hp (fun _ _ h => h) h) fun _ _ h => h)

theorem absorbRest_tr : RelCT isa (RV p (T p)) (absorbRest P p d) (RV p (T p)) := by
  unfold absorbRest
  split
  · exact absorbFrom_tr hK hp R (.inl rfl)
  · have h₁ : ∀ {I : State → Prop} {d'}, (d' = 0 ∨ d' = d) →
        RelCT isa (RV p fun σ s => T p σ s ∧ I σ) (absorbFrom P p d') (RV p (T p)) := fun hd =>
      RelCT.mono (absorbFrom_tr hK hp R hd) (fun _ _ ⟨σ₁, σ₂, v₁, v₂, pub, h₁, h₂⟩ => ⟨σ₁, σ₂, v₁, v₂, pub, h₁.1, h₂.1⟩)
        fun _ _ h => h
    exact RelCT.seq (flagTest_tr hp (fun _ _ h => h) fun _ _ _ hv ht hP _ => ht.step hp hv hP R.nil)
      (flagIte_tr (h₁ (.inl rfl)) (h₁ (.inr rfl)))

theorem finish_tr : RelCT isa (RV p fun σ s => T p σ s ∧ ∃ q : Bool, s.gpr .r15 = flag (q = true)) (finish P p d)
    (RV p (T p)) := by
  have hS := layOk p hp
  have hL := fun x y (h : RV p (T p) x y) => RV.lrel hp (fun _ _ h => h) h
  refine relInv (fun σ s hv ⟨ht, q, hq⟩ => WP.mono (finish_ok hK hp hv R ht hq) fun _ h => h.1) ?_
  refine RelCT.mono (P := RV p (T p)) ?_
    (fun _ _ ⟨σ₁, σ₂, v₁, v₂, pub, h₁, h₂⟩ => ⟨σ₁, σ₂, v₁, v₂, pub, h₁.1, h₂.1⟩) fun _ _ h => h
  have hok : ∀ x ∈ ([(.rsi, .ptr (sc oCT)), (.rdi, .ptr (.r13, 0)), (.rcx, .imm p.ctildeLen)] : List (Reg × Arg)),
      x.2.Ok ∧ x.1 ∈ argRegs := by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    have hn' : p.ctildeLen < 2 ^ 31 := by
      obtain ⟨m, hm, hl⟩ := inB_spec R.ct; have := (hS _ hm).1; omega_using [hl, this]
    exact ⟨⟨ptr_ok hS R.ct, by decide⟩, ⟨ptr_ok hS R.sig, by decide⟩, ⟨hn', by decide⟩⟩
  unfold finish
  refine RelCT.seq (absorbRest_tr hK hp R) (RelCT.seq (R := RV p (T p)) ?_ (RelCT.seq (R := RV p (T p)) ?_
    (cmpAnd_tr hok (by decide) (by decide) fun x y h => (hL x y h).2.2)))
  · exact relInv (fun σ s hv ht => WP.mono (kpad_ok hK.pad (ht.lay hp hv) R.k (Nat.mod_lt _ (by decide)))
      fun _ h => ht.step hp hv h.1 R.t)
      (RelCT.mono (kpad_tr hK.pad hS R.k (Nat.mod_lt _ (by decide))) hL fun _ _ h => h)
  · exact relInv (fun σ s hv ht => WP.mono (ksqz_ok hK.squeeze (ht.lay hp hv) R.k R.out) fun _ h => ht.step hp hv h.1 R.t')
      (RelCT.mono (ksqz_tr hK.squeeze hS R.k R.out) hL fun _ _ h => h)

end

/-! ## The whole computation -/

section
variable {P : Prims} (C : PrimsOk P) {p : Params} (hp : p ∈ params)
include C hp

theorem rows_tr {r n d e : Nat} (hc : rowsChk p r n d e = true) :
    RelCT isa (RV p (IR P.montgomery p r e)) (seqR (row P p) r n) (RV p (IR P.montgomery p (r + n) e)) := by
  simp only [rowsChk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hc
  obtain ⟨c1, c2⟩ := hc
  refine seqR_tr (R := fun r => RV p (IR P.montgomery p r e)) n r fun r' h1 h2 => ?_
  have k2 := (c2 (r' - r) (by omega_using [h1, h2])).2
  rw [show r + (r' - r) = r' by omega_using [h1]] at k2
  exact row_tr C hp (by omega_using [c1, h2]) k2

theorem rest_tr : ∀ (bs : List Batch) (r d e : Nat), restChk p bs r d e = true →
    RelCT isa (RV p (IR P.montgomery p r e)) (rest P p direct bs r d) (RV p (T p))
  | [], r, d, e, hc => by
    simp only [restChk, Bool.and_eq_true, decide_eq_true_eq] at hc
    exact RelCT.mono (finish_tr C.keccak hp (finC hc.2)) (fun _ _ ⟨σ₁, σ₂, v₁, v₂, pub, h₁, h₂⟩ =>
      ⟨σ₁, σ₂, v₁, v₂, pub, ⟨h₁.t, let ⟨_, _, q, _, hs⟩ := h₁; ⟨q, hs.r15⟩⟩,
        ⟨h₂.t, let ⟨_, _, q, _, hs⟩ := h₂; ⟨q, hs.r15⟩⟩⟩) fun _ _ h => h
  | b :: bs, r, d, e, hc => by
    simp only [restChk, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨rfl, c1⟩, c2⟩, c3⟩ := hc
    have hr : r ≤ p.k := by
      simp only [rowsChk, Bool.and_eq_true, decide_eq_true_eq] at c2
      exact Nat.le_trans (Nat.le_add_right _ _) c2.1
    exact RelCT.seq (batch_tr C hp (batchC c1) hr) (RelCT.seq (rows_tr C hp c2) (rest_tr bs _ _ _ c3))

theorem compute_tr : RelCT isa (RV p (IC P.montgomery p 0 (8 * (plan p).full))) (compute P p) (RV p (T p)) := by
  obtain ⟨c1, c2⟩ := planChk p hp
  have hz := seqR_tr (f := fun i => nttAt P (pZ i)) (R := fun i => RV p (IC P.montgomery p i (8 * (plan p).full))) p.ℓ 0
    fun i _ hi => nttZ_tr C hp (by omega_using [hi])
  have hrows := rows_tr C hp c1
  rw [Nat.zero_add] at hz hrows
  unfold compute
  exact RelCT.seq hz (RelCT.seq (RelCT.seq (zeroN_tr hp) (RelCT.seq (negSub_tr C hp) (nttN_tr C hp)))
    (RelCT.seq (openMsg_tr hp) (RelCT.seq hrows (rest_tr C hp _ _ _ _ c2))))

end

end VG.Proof.MlDsa.X86_64.Verify
