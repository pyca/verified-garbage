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

`ρ` is a piece of the public key, and `c̃` of the signature, public in both
runs; `c` is masked with its sampler's result without a branch (`sampledTail_tr`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86_64.Verify

open VG VG.X86_64 VG.Impl.MlDsa.X86_64.Verify
open VG.Proof.MlKem.X86_64
open VG.Spec.MlDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Proof.MlDsa.Verify (vHint vZ vCt aSeed)

variable {mk : Bool}

/-- A well-formed hint `h`, and `z` small. -/
def HN (p : Params) (σ : State) (h : List (Vector Bool n)) : Prop :=
  vHint p (vSig p σ) = some h ∧ ∀ i < p.ℓ, normRq [toRq (vZ p (vSig p σ) i)] < p.γ₁ - p.β

/-- Before the samplers, and after them. -/
def Is (p : Params) (σ s : State) : Prop := ∃ h, HN p σ h ∧ S2 p h p.ℓ σ s ∧ s.gpr .r15 = flag True
def I4 (p : Params) (σ s : State) : Prop := ∃ h, HN p σ h ∧ S4 p h σ s

/-- While copying `ρ`. -/
def IRho (p : Params) (j : Nat) (σ s : State) : Prop := ∃ h, HN p σ h ∧ RhoS p h j σ s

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

theorem ballStage_tr {P : Prims} (C : PrimsOk P) {p : Params} (hp : p ∈ params) :
    RelCT isa (RV p mk (IRho p 8)) (sampled (ballAt P (.r13, 0) p.ctildeLen p.τ pC) pC) (RV p mk (I4 p)) := by
  have hc := sChk_all p hp mk
  simp only [sChk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨_, c5⟩, c6⟩, c7⟩, _⟩, c9⟩, _⟩, _⟩ := hc
  have hT : ∀ σ s, IRho p 8 σ s → T p σ s := fun _ _ ⟨_, _, h⟩ => h.t
  refine relInv (fun σ s hv ⟨h, hh, hs⟩ => WP.mono (ballStage_ok C hp hv hs) fun _ h' => ⟨h, hh, h'⟩) ?_
  unfold sampled
  refine RelCT.seq (RelCT.sameB (ballAt_tr C.ball (layOk p hp mk) c6 c5 fun x y h => ?_) (fun x y h => ?_)
    (fun x y h => (RV.lrel hp hT h).2.2)) (sampledTail_tr (ptr_ok (layOk p hp mk) c9) (show Reg.rbx ∈ bases by decide))
  · have L := RV.lrel hp hT h
    obtain ⟨σ₁, σ₂, _, _, pub, ⟨_, _, hx⟩, ⟨_, _, hy⟩⟩ := h
    exact ⟨L.1, L.2.1, L.2.2, by rw [hx.t.sigSlice (by omega_using [c7] : 0 + p.ctildeLen ≤ p.sigLen),
      hy.t.sigSlice (by omega_using [c7] : 0 + p.ctildeLen ≤ p.sigLen), pub.2.2.2.2.2.2.2.1]⟩
  · have L := RV.lrel hp hT h
    exact ⟨WP.mono (ballAt_ok C.ball L.1 c6 c5) fun _ h' => ⟨_, h'.1⟩,
      WP.mono (ballAt_ok C.ball L.2.1 c6 c5) fun _ h' => ⟨_, h'.1⟩⟩

theorem copyK_tr {p : Params} (hp : p ∈ params) {j : Nat} (hj : j < 8) :
    RelCT isa (RV p mk (IRho p j)) (Impl.MlDsa.X86_64.Sign.copy (sc (oSB8 + 34 * j)) (.r14, 0) 32) (RV p mk (IRho p (j + 1))) := by
  exact relInv (fun σ s hv ⟨h, hh, hs⟩ => WP.mono (copyK_ok hp hv hj hs) fun _ h' => ⟨h, hh, h'⟩)
    (Sign.copy_tr (by decide) (by decide) (by show oSB8 + 34 * j < 2 ^ 31; unfold oSB8; omega_using [hj]) (by decide) (by decide) fun x y h =>
      have L := (RV.lrel hp (fun _ _ h => let ⟨_, _, hs⟩ := h; hs.t) h).2.2
      ⟨L.1 .rbx (by decide), L.1 .r14 (by decide)⟩)

theorem samples_tr {P : Prims} (C : PrimsOk P) {p : Params} (hp : p ∈ params) :
    RelCT isa (RV p mk (Is p)) (samples P p) (RV p mk (I4 p)) := by
  unfold samples rhos
  refine RelCT.seq (RelCT.mono (seqR_tr (R := fun j => RV p mk (IRho p j)) 8 0 fun j _ hj => copyK_tr hp (by omega_using [hj]))
    (fun x y h => ?_) fun _ _ h => h) (ballStage_tr C hp)
  obtain ⟨σ₁, σ₂, v₁, v₂, pub, ⟨h₁, hh₁, s₁, f₁⟩, ⟨h₂, hh₂, s₂, f₂⟩⟩ := h
  exact ⟨σ₁, σ₂, v₁, v₂, pub, ⟨h₁, hh₁, s₁.t, s₁.hint, s₁.z, fun _ h => absurd h (Nat.not_lt_zero _), f₁⟩,
    ⟨h₂, hh₂, s₂.t, s₂.hint, s₂.z, fun _ h => absurd h (Nat.not_lt_zero _), f₂⟩⟩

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

variable {mk : Bool}

/-- Two runs whose states lie within the layout from states satisfying `T`. -/
theorem RV.lrelOf {p : Params} (hp : p ∈ params) {I : State → State → Prop}
    (hI : ∀ σ s, I σ s → ∃ s₀ W, T p σ s₀ ∧ PostB s₀ s W) {x y : State} (h : RV p mk I x y) :
    LRel (vR p) (vW p mk) x y := by
  obtain ⟨σ₁, σ₂, v₁, v₂, pub, i₁, i₂⟩ := h
  obtain ⟨x₀, _, t₁, hx⟩ := hI _ _ i₁
  obtain ⟨y₀, _, t₂, hy⟩ := hI _ _ i₂
  exact ⟨(t₁.lay hp v₁).post hx, (t₂.lay hp v₂).post hy, (T.sameB pub t₁ t₂).post hx hy⟩

/-- While computing, before `ẑ[j]`, with `f c` at `N`, and at the start of row `r`, with `e` entries of `Â`
sampled, those in `scratch` from row `b` on. -/
def IC (mont : Bool) (p : Params) (j : Nat) (σ s : State) : Prop :=
  ∃ (h : List (Vector Bool n)) (A' : Nat → Nat → Poly) (q : Bool) (cH : Poly), SC mont p h A' (q = true) j cH 0 0 0 σ s
def IN (mont : Bool) (f : Poly → Poly) (p : Params) (σ s : State) : Prop :=
  ∃ (h : List (Vector Bool n)) (A' : Nat → Nat → Poly) (q : Bool) (cH : Poly), SC mont p h A' (q = true) p.ℓ cH 0 0 0 σ s ∧
    PolyIs s.mem (pa s pN) (f cH)
def IR (mont : Bool) (p : Params) (b r e : Nat) (σ s : State) : Prop :=
  ∃ (h : List (Vector Bool n)) (A' : Nat → Nat → Poly) (q : Bool) (cH : Poly), SR mont p h A' (q = true) cH b r e σ s

/-- In row `r`, after a piece: `F` of the state at the start of the row. -/
def IRX (mont : Bool) (p : Params) (b r e : Nat)
    (F : List (Vector Bool n) → (Nat → Nat → Poly) → Poly → State → State → State → Prop) (σ s : State) : Prop :=
  ∃ (h : List (Vector Bool n)) (A' : Nat → Nat → Poly) (q : Bool) (cH : Poly) (s₀ : State),
    SR mont p h A' (q = true) cH b r e σ s₀ ∧ F h A' cH σ s₀ s

section
variable {mont : Bool} {p : Params} {b r e : Nat}
  {F F' : List (Vector Bool n) → (Nat → Nat → Poly) → Poly → State → State → State → Prop}

theorem IRX.lrel (hp : p ∈ params) (hF : ∀ h A' cH σ s₀ s, F h A' cH σ s₀ s → ∃ W, PostB s₀ s W) {x y : State}
    (h : RV p mk (IRX mont p b r e F) x y) : LRel (vR p) (vW p mk) x y :=
  RV.lrelOf hp (fun _ _ ⟨_, _, _, _, s₀, hs, hf⟩ => let ⟨W, hW⟩ := hF _ _ _ _ _ _ hf; ⟨s₀, W, hs.t, hW⟩) h

theorem IRX.step {c : Prog isa}
    (hw : ∀ h A' (q : Bool) cH σ s₀ s, VPre p mk σ → SR mont p h A' (q = true) cH b r e σ s₀ → F h A' cH σ s₀ s →
      WP isa c s (F' h A' cH σ s₀))
    (ht : RelCT isa (RV p mk (IRX mont p b r e F)) c fun _ _ => True) : RelCT isa (RV p mk (IRX mont p b r e F)) c (RV p mk (IRX mont p b r e F')) :=
  relInv (fun σ s hv ⟨h, A', q, cH, s₀, hs, hf⟩ => WP.mono (hw h A' q cH σ s₀ s hv hs hf)
    fun _ h' => ⟨h, A', q, cH, s₀, hs, h'⟩) ht

end

/-! ## `ẑ` and `-ĉ` -/

theorem nttZ_tr {P : Prims} (C : PrimsOk P) {p : Params} (hp : p ∈ params) {i : Nat} (hi : i < p.ℓ) :
    RelCT isa (RV p mk (IC P.montgomery p i)) (nttAt P (pZ i)) (RV p mk (IC P.montgomery p (i + 1))) := by
  have hc := nttChk_all p hp mk
  simp only [nttChk, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hc
  obtain ⟨⟨c1, _⟩, _⟩ := hc.1.1.1 i hi
  have hT : ∀ σ s, IC P.montgomery p i σ s → T p σ s := fun _ _ ⟨_, _, _, _, hs⟩ => hs.t
  refine relInv (fun σ s hv ⟨h, A', q, cH, hs⟩ => WP.mono (nttZ_ok C hp hv hi hs) fun _ h' => ⟨h, A', q, cH, h'⟩)
    (ipAt_tr C.ntt (layOk p hp mk) c1 fun x y hxy => ?_)
  have L := RV.lrel hp hT hxy
  obtain ⟨_, _, _, _, _, ⟨_, _, _, _, hx⟩, ⟨_, _, _, _, hy⟩⟩ := hxy
  refine ⟨L.1, L.2.1, ?_, ?_, L.2.2⟩
  · have := hx.z i hi; rw [ifn (Nat.lt_irrefl _)] at this; exact this.1
  · have := hy.z i hi; rw [ifn (Nat.lt_irrefl _)] at this; exact this.1

theorem zeroN_tr {mont : Bool} {p : Params} (hp : p ∈ params) :
    RelCT isa (RV p mk (IC mont p p.ℓ)) zeroN (RV p mk (IN mont (fun _ => zero) p)) := by
  have hc := negChk_all p hp mk
  simp only [negChk, Bool.and_eq_true] at hc
  have hT : ∀ σ s, IC mont p p.ℓ σ s → T p σ s := fun _ _ ⟨_, _, _, _, hs⟩ => hs.t
  refine relInv (fun σ s hv ⟨h, A', q, cH, hs⟩ => WP.mono (zeroN_ok hp hv hs) fun _ h' => ⟨h, A', q, cH, h'⟩) ?_
  have hw : ∀ x : State, WP isa (.block [.mov32 .rax (.imm 0)]) x fun x' => ∃ W, PostB x x' W := fun x =>
    WP.mono (WP.keep [.rax] (Q := fun x' => x'.mem = x.mem) (by xrun) (by decide)) fun x' ⟨hm, k⟩ =>
      ⟨_, (postB_of_keep k (by decide) (by rw [hm]; exact Frame.refl _ _) : PPostB x x' [])⟩
  exact RelCT.seq (RelCT.sameB (Sign.block_tr (rs := []) rfl fun _ _ _ _ h => absurd h List.not_mem_nil)
    (fun x y _ => ⟨hw x, hw y⟩) fun _ _ h => (RV.lrel hp hT h).2.2)
    (mask_tr (ptr_ok (layOk p hp mk) hc.1.1.1.1) (by decide) (N := 256) (by decide) fun _ _ h => h)

theorem negSub_tr {P : Prims} (C : PrimsOk P) {p : Params} (hp : p ∈ params) :
    RelCT isa (RV p mk (IN P.montgomery (fun _ => zero) p)) (subAt P pN pC) (RV p mk (IN P.montgomery (sub zero) p)) := by
  have hc := negChk_all p hp mk
  simp only [negChk, Bool.and_eq_true] at hc
  have hT : ∀ σ s, IN P.montgomery (fun _ => zero) p σ s → T p σ s := fun _ _ ⟨_, _, _, _, hs, _⟩ => hs.t
  refine relInv (fun σ s hv ⟨h, A', q, cH, hs, hz⟩ => WP.mono (negSub_ok hp hv C hs hz) fun _ h' => ⟨h, A', q, cH, h'⟩)
    (subAt_tr C.sub (layOk p hp mk) hc.1.1.2 fun x y hxy => ?_)
  have L := RV.lrel hp hT hxy
  obtain ⟨_, _, _, _, _, ⟨_, _, _, _, hx, zx⟩, ⟨_, _, _, _, hy, zy⟩⟩ := hxy
  exact ⟨L.1, L.2.1, ⟨zx.1, hx.c.1⟩, ⟨zy.1, hy.c.1⟩, L.2.2⟩

theorem nttN_tr {P : Prims} (C : PrimsOk P) {p : Params} (hp : p ∈ params) :
    RelCT isa (RV p mk (IN P.montgomery (sub zero) p)) (nttAt P pN) (RV p mk (IR P.montgomery p 0 0 0)) := by
  have hc := nttChk_all p hp mk
  simp only [nttChk, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hc
  obtain ⟨⟨⟨_, c1⟩, _⟩, _⟩ := hc
  have hT : ∀ σ s, IN P.montgomery (sub zero) p σ s → T p σ s := fun _ _ ⟨_, _, _, _, hs, _⟩ => hs.t
  refine relInv (fun σ s hv ⟨h, A', q, cH, hs, hN⟩ => WP.mono (nttN_ok hp hv C hs hN) fun _ h' => ⟨h, A', q, cH, h'⟩)
    (ipAt_tr C.ntt (layOk p hp mk) c1 fun x y hxy => ?_)
  have L := RV.lrel hp hT hxy
  obtain ⟨_, _, _, _, _, ⟨_, _, _, _, _, hx⟩, ⟨_, _, _, _, _, hy⟩⟩ := hxy
  exact ⟨L.1, L.2.1, hx.1, hy.1, L.2.2⟩

/-! ## A row -/

/-- A piece that runs only without a matrix key. -/
theorem RelCT.when {P Q : State → State → Prop} {c : Prog isa} (h : ∀ x y, P x y → mk = false)
    (hc : mk = false → RelCT isa P c Q) : RelCT isa P c Q :=
  fun _ _ _ _ _ _ hp => hc (h _ _ hp) _ _ _ _ _ _ hp

section Row
variable {P : Prims} (C : PrimsOk P) {p : Params} (hp : p ∈ params) {b r e : Nat} (hr : r < p.k)
  (hi : p.ℓ * (r - b + 1) ≤ ring p)
include C hp hr hi

omit C hp hr hi in
theorem keyRow_bases (p : Params) : ∀ b ∈ vRk p ++ vW p mk, b.1 ∈ bases := by
  intro b hb
  simp only [vRk, vW, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl <;> simp only [bases, List.mem_cons, true_or, or_true]

omit C hp hr hi in
/-- A state in a row, by its flag. -/
theorem IRX.flag {x y : State} {F : State → State → State → Prop} {z : Bool}
    (h : RV p mk (IRX P.montgomery p b r e fun _ _ _ σ s₀ s => F σ s₀ s ∧ s.zf = some (σ.gpr .r8 == 0)) x y)
    (hb : x.zf.map (!·) = some z) :
    RV p mk (IRX P.montgomery p b r e fun _ _ _ σ s₀ s => F σ s₀ s ∧ (!(σ.gpr .r8 == 0)) = z) x y := by
  obtain ⟨σ₁, σ₂, v₁, v₂, pub, ⟨h₁, A₁, q₁, c₁, x₀, hx, f₁, z₁⟩, ⟨h₂, A₂, q₂, c₂, y₀, hy, f₂, _⟩⟩ := h
  rw [z₁] at hb
  have e₁ : (!(σ₁.gpr .r8 == 0)) = z := Option.some.inj hb
  exact ⟨σ₁, σ₂, v₁, v₂, pub, ⟨h₁, A₁, q₁, c₁, x₀, hx, f₁, e₁⟩,
    ⟨h₂, A₂, q₂, c₂, y₀, hy, f₂, by rw [← pub.2.2.2.2.2.2.2.2]; exact e₁⟩⟩

/-- Two runs agree on the flag: whether they take the row from the key, or unpack and transform `t₁[r]`. -/
theorem keyRow_tr (he : p.ℓ * (r + 1) ≤ e) : RelCT isa (RV p mk (IRX P.montgomery p b r e fun _ _ _ _ s₀ s => RB p mk b r s₀ s)) (keyRow P p (r - b) r)
    (RV p mk (IRX P.montgomery p b r e fun _ A' cH σ s₀ s => RF5 P.montgomery p mk σ A' cH b r s₀ s)) := by
  have R := rowC (mk := mk) hp hr hi
  have hS := layOk p hp mk
  obtain ⟨_, cD, cK⟩ := keyRow_chk p hp mk
  unfold keyRow
  refine RelCT.seq (IRX.step (F' := fun _ _ _ σ s₀ s => RB p mk b r s₀ s ∧ s.zf = some (σ.gpr .r8 == 0))
    (fun h A' q cH σ s₀ s hv hs hf => keyFlag_ok hp hv hr hi hs hf)
    (Sign.block_tr (rs := [.rbx]) rfl fun x y hxy r' hr' => ?_)) ?_
  · simp only [List.mem_singleton] at hr'; subst hr'
    exact (IRX.lrel hp (fun _ _ _ _ _ _ hf => ⟨_, hf.1⟩) hxy).2.2.1 .rbx (by decide)
  refine RelCT.ite (fun x y hxy => ?_) ?_ ?_
  · obtain ⟨σ₁, σ₂, _, _, pub, ⟨_, _, _, _, _, _, _, z₁⟩, ⟨_, _, _, _, _, _, _, z₂⟩⟩ := hxy
    show x.zf.map (!·) = y.zf.map (!·)
    rw [z₁, z₂, pub.2.2.2.2.2.2.2.2]
  · refine RelCT.mono (IRX.step (F := fun _ _ _ σ s₀ s => RB p mk b r s₀ s ∧ (!(σ.gpr .r8 == 0)) = true)
      (F' := fun _ A' cH σ s₀ s => RF5 P.montgomery p mk σ A' cH b r s₀ s)
      (fun h A' q cH σ s₀ s hv hs hf => keyDot_ok C hp hv hr hi hs hf.1 (by simpa using hf.2))
      (dotAt_tr (C.dot _ R.l) (rbs := vRk p) (fun b hb => ⟨cK b hb, keyRow_bases p b hb⟩) (cD r hr) fun x y hxy => ?_)) (fun x y ⟨hxy, hb⟩ => IRX.flag hxy hb)
      fun _ _ h => h
    have L := IRX.lrel hp (fun _ _ _ _ _ _ hf => ⟨_, hf.1.1⟩) hxy
    obtain ⟨_, _, v₁, v₂, _, ⟨_, _, _, _, _, sx, hx, bx⟩, ⟨_, _, _, _, _, sy, hy, by'⟩⟩ := hxy
    have e₁ := (by simpa using bx : _ ≠ _); have e₂ := (by simpa using by' : _ ≠ _)
    exact ⟨RB.layK hp v₁ hr hi sx hx e₁, RB.layK hp v₂ hr hi sy hy e₂, RB.kred hp v₁ hr hi sx hx e₁,
      RB.kred hp v₂ hr hi sy hy e₂, L.2.2⟩
  refine RelCT.mono (P := RV p mk (IRX P.montgomery p b r e fun _ _ _ σ s₀ s => RB p mk b r s₀ s ∧ (!(σ.gpr .r8 == 0)) = false)) ?_
    (fun x y ⟨hxy, hb⟩ => IRX.flag hxy hb) fun _ _ h => h
  refine RelCT.when (mk := mk) (fun x y hxy => ?_) fun h0 => ?_
  · obtain ⟨_, _, v₁, _, _, ⟨_, _, _, _, _, _, _, z₁⟩, _⟩ := hxy
    exact v₁.mk0 (by simpa using z₁)
  refine RelCT.seq (RelCT.seq (IRX.step (F' := fun _ _ _ σ s₀ s => RF2 p mk σ b r s₀ s ∧ σ.gpr .r8 = 0)
    (fun h A' q cH σ s₀ s hv hs hf => WP.mono (row1_ok C hp hv hr hi hs hf.1 (by simpa using hf.2)) fun _ h' => ⟨h', by simpa using hf.2⟩)
    (unpackT1At_tr C.unpackT1 hS (R.t1 h0) fun x y hxy => IRX.lrel hp (fun _ _ _ _ _ _ hf => ⟨_, hf.1.1⟩) hxy))
    (IRX.step (F' := fun _ _ _ σ s₀ s => RF3 P.montgomery p mk σ b r s₀ s ∧ σ.gpr .r8 = 0)
    (fun h A' q cH σ s₀ s hv hs hf => WP.mono (row2_ok C hp hv hr hi hs hf.1 hf.2) fun _ h' => ⟨h', hf.2⟩)
    (ipAt_tr C.ntt hS (R.ipT h0) fun x y hxy => ?_)))
    (IRX.step (F' := fun _ A' cH σ s₀ s => RF5 P.montgomery p mk σ A' cH b r s₀ s)
    (fun h A' q cH σ s₀ s hv hs hf => row3_ok C hp hv hr hi hs he hf.1 hf.2)
    (dotAt_tr (C.dot _ R.l) hS (R.dot h0) fun x y hxy => ?_))
  · have L := IRX.lrel hp (fun _ _ _ _ _ _ hf => ⟨_, hf.1.1.1⟩) hxy
    obtain ⟨_, _, _, _, _, ⟨_, _, _, _, _, _, hx⟩, ⟨_, _, _, _, _, _, hy⟩⟩ := hxy
    exact ⟨L.1, L.2.1, hx.1.2.1, hy.1.2.1, L.2.2⟩
  · have L := IRX.lrel hp (fun _ _ _ _ _ _ hf => ⟨_, hf.1.1.1⟩) hxy
    obtain ⟨_, _, v₁, v₂, _, ⟨_, _, _, _, _, sx, hx⟩, ⟨_, _, _, _, _, sy, hy⟩⟩ := hxy
    exact ⟨L.1, L.2.1, RF3.red hp v₁ hr hi sx he hx.1 hx.2, RF3.red hp v₂ hr hi sy he hy.1 hy.2, L.2.2⟩

theorem rowRest_tr (he : p.ℓ * (r + 1) ≤ e) :
    RelCT isa (RV p mk (IRX P.montgomery p b r e fun _ _ _ _ s₀ s => RB p mk b r s₀ s)) (row P p (r - b) r) fun _ _ => True := by
  have R := rowC (mk := mk) hp hr hi
  have hS := layOk p hp mk
  unfold row
  refine RelCT.seq (keyRow_tr C hp hr hi he) ?_
  refine RelCT.seq (IRX.step (F' := fun _ A' cH σ s₀ s => RF6 p mk σ A' cH b r s₀ s)
    (fun h A' q cH σ s₀ s hv hs hf => row5_ok C hp hv hr hi hs hf)
    (ipAt_tr C.invNtt hS R.ipW fun x y hxy => ?_)) ?_
  · have L := IRX.lrel hp (fun _ _ _ _ _ _ hf => ⟨_, hf.1.1⟩) hxy
    obtain ⟨_, _, _, _, _, ⟨_, _, _, _, _, _, hx⟩, ⟨_, _, _, _, _, _, hy⟩⟩ := hxy
    exact ⟨L.1, L.2.1, hx.2.1, hy.2.1, L.2.2⟩
  refine useHintPackAt_tr C.useHintPack hS R.g2 R.len R.uh fun x y hxy => ?_
  have L := IRX.lrel hp (fun _ _ _ _ _ _ hf => ⟨_, hf.1.1⟩) hxy
  obtain ⟨_, _, v₁, v₂, _, ⟨_, _, _, _, _, sx, hx⟩, ⟨_, _, _, _, _, sy, hy⟩⟩ := hxy
  exact ⟨L.1, L.2.1, ⟨hx.2.1, RB.hint hp v₁ hr hi sx hx.1⟩, ⟨hy.2.1, RB.hint hp v₂ hr hi sy hy.1⟩, L.2.2⟩

theorem row_tr (he : p.ℓ * (r + 1) ≤ e) :
    RelCT isa (RV p mk (IR P.montgomery p b r e)) (row P p (r - b) r) (RV p mk (IR P.montgomery p b (r + 1) e)) :=
  relInv (fun _ _ hv ⟨h, A', q, cH, hs⟩ => WP.mono (row_ok C hp hv hr hi hs he) fun _ h' => ⟨h, A', q, cH, h'.1⟩)
    (RelCT.mono (rowRest_tr C hp hr hi he) (fun x y ⟨σ₁, σ₂, v₁, v₂, pub, ⟨h₁, A₁, q₁, c₁, hx⟩, ⟨h₂, A₂, q₂, c₂, hy⟩⟩ =>
      ⟨σ₁, σ₂, v₁, v₂, pub, ⟨h₁, A₁, q₁, c₁, x, hx, RB.refl x⟩, ⟨h₂, A₂, q₂, c₂, y, hy, RB.refl y⟩⟩) fun _ _ h => h)

end Row

/-! ## `μ`, and the entries of a batch -/

theorem IR.t {mont : Bool} {p : Params} {b r e : Nat} {σ s : State} (h : IR mont p b r e σ s) : T p σ s :=
  let ⟨_, _, _, _, hs⟩ := h; hs.t

theorem openMsg_tr {mont : Bool} {p : Params} (hp : p ∈ params) {e : Nat} :
    RelCT isa (RV p mk (IR mont p 0 0 e)) openMsg (RV p mk (IR mont p 0 0 e)) := by
  refine relInv (fun σ s hv ⟨h, A', q, cH, hs⟩ => WP.mono (openMsg_ok hp hv hs) fun _ h' => ⟨h, A', q, cH, h'.1⟩) ?_
  have hc := openChk p hp mk
  simp only [openC, Bool.and_eq_true] at hc
  have c0 := hc.1.1.1.1.1
  have hL := fun x y (h : RV p mk (IR mont p 0 0 e) x y) => RV.lrel hp (fun _ _ h => h.t) h
  unfold openMsg
  refine RelCT.seq (RelCT.sameB (kzero_tr fun x y h => (hL x y h).2.2.1 .rbx (by decide)) (fun x y h => ?_)
      fun x y h => (hL x y h).2.2)
    (Sign.copy_tr (by decide) (by decide) (by decide) (by decide) (by decide) fun x y h =>
      ⟨h.1 .rbx (by decide), h.1 .r12 (by decide)⟩)
  exact ⟨WP.mono (kzero_ok x ((hL x y h).1.cW c0)) fun _ h' => ⟨_, h'.1⟩,
    WP.mono (kzero_ok y ((hL x y h).2.1.cW c0)) fun _ h' => ⟨_, h'.1⟩⟩

/-- Two runs whose test of the flag agrees. -/
theorem flagTest_tr {p : Params} (hp : p ∈ params) {I : State → State → Prop} (hT : ∀ σ s, I σ s → T p σ s)
    (hI : ∀ σ s s', VPre p mk σ → I σ s → PPostB s s' [] → s'.gpr .r15 = s.gpr .r15 → I σ s') :
    RelCT isa (RV p mk I) (.block testFlag) (RV p mk fun σ s => I σ s ∧ s.zf = some (σ.gpr .r8 == 0)) :=
  relInv (fun σ s hv hs => WP.mono (testFlag_ok (hT _ _ hs) (((hT _ _ hs).lay hp hv).inR (nilChk p hp mk).1))
      fun s' ⟨hP, h15, _, hz⟩ => ⟨hI σ s s' hv hs hP h15, hz⟩)
    (Sign.block_tr (rs := [.rbx]) rfl fun x y h r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact (RV.lrel hp hT h).2.2.1 .rbx (by decide))

/-- The branch on the flag, in two runs. -/
theorem flagIte_tr {p : Params} {I : State → State → Prop} {c₁ c₂ : Prog isa} {Q : State → State → Prop}
    (h₁ : RelCT isa (RV p mk fun σ s => I σ s ∧ σ.gpr .r8 ≠ 0) c₁ Q)
    (h₂ : RelCT isa (RV p mk fun σ s => I σ s ∧ σ.gpr .r8 = 0) c₂ Q) :
    RelCT isa (RV p mk fun σ s => I σ s ∧ s.zf = some (σ.gpr .r8 == 0)) (.ite .ne c₁ c₂) Q := by
  have H : ∀ {x y : State} {b : Bool}, RV p mk (fun σ s => I σ s ∧ s.zf = some (σ.gpr .r8 == 0)) x y →
      x.zf.map (!·) = some b → RV p mk (fun σ s => I σ s ∧ (σ.gpr .r8 == 0) = !b) x y := by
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

theorem IR.keep {mont : Bool} {p : Params} (hp : p ∈ params) {b r e : Nat} (hr : r ≤ p.k) (σ s s' : State) (hv : VPre p mk σ)
    (h : IR mont p b r e σ s) (hP : PPostB s s' []) (h15 : s'.gpr .r15 = s.gpr .r15) : IR mont p b r e σ s' :=
  let ⟨h, A', q, cH, hs⟩ := h
  ⟨h, A', q, cH, hs.keep hp hv hP h15 ((nilChk p hp mk).2 r (Nat.lt_succ_of_le hr))⟩

/-- A piece that runs only if the key has no `Â`, which both runs' keys say. -/
theorem unlessKey_tr {mont : Bool} {p : Params} (hp : p ∈ params) {b r e : Nat} (hr : r ≤ p.k) {c : Prog isa}
    (hc : mk = false → RelCT isa (RV p mk fun σ s => IR mont p b r e σ s ∧ σ.gpr .r8 = 0) c fun _ _ => True) :
    RelCT isa (RV p mk (IR mont p b r e)) (unlessKey c) fun _ _ => True :=
  RelCT.seq (flagTest_tr hp (fun _ _ h => h.t) (IR.keep hp hr))
    (flagIte_tr (RelCT.mono nil_tr (fun _ _ h => h) fun _ _ _ => trivial)
      (RelCT.when (fun _ _ ⟨_, _, v₁, _, _, ⟨_, h8⟩, _⟩ => v₁.mk0 h8) hc))

/-- While writing the seeds of the entries from `e`. -/
def ISd (mont : Bool) (p : Params) (b r e' e j : Nat) (σ s : State) : Prop :=
  ∃ s₀, (IR mont p b r e' σ s₀ ∧ σ.gpr .r8 = 0) ∧ SeedI p σ e s₀ j s

section
variable {mont : Bool} {p : Params} (hp : p ∈ params) {b r e' e : Nat}
include hp

theorem ISd.lrel {j : Nat} {x y : State} (h : RV p mk (ISd mont p b r e' e j) x y) : LRel (vR p) (vW p mk) x y :=
  RV.lrelOf hp (fun _ _ ⟨s₀, hs, g⟩ => ⟨s₀, _, hs.1.t, g.b⟩) h

omit hp in
theorem ISd.bytes {x y : State} (h : RV p mk (ISd mont p b r e' e 8) x y) :
    bytesAt x.mem (pa x (sc oSB8)) 272 = bytesAt y.mem (pa y (sc oSB8)) 272 := by
  obtain ⟨σ₁, σ₂, _, _, pub, ⟨_, _, gx⟩, ⟨_, _, gy⟩⟩ := h
  exact bytes272 fun k hk => by rw [gx.seed hk, gy.seed hk, pub.2.2.2.2.2.1]

theorem seeds_tr (he : e + 8 ≤ p.k * p.ℓ) : RelCT isa (RV p mk fun σ s => IR mont p b r e' σ s ∧ σ.gpr .r8 = 0)
    (seqR (fun k => .block (setSR p e k)) 0 8) (RV p mk (ISd mont p b r e' e 8)) := by
  refine RelCT.mono (seqR_tr (R := fun j => RV p mk (ISd mont p b r e' e j)) 8 0 fun j _ hj =>
      relInv (fun σ s hv ⟨s₀, hs, g⟩ => WP.mono (seed_ok hp (hs.1.t.lay hp hv) he (by omega_using [hj]) g)
        fun _ g' => ⟨s₀, hs, g'⟩) (slotBlock_tr fun x y h => (ISd.lrel hp h).2.2.1 .rbx (by decide)))
    (fun x y ⟨σ₁, σ₂, v₁, v₂, pub, hx, hy⟩ => ⟨σ₁, σ₂, v₁, v₂, pub, ⟨x, hx, ?_⟩, ⟨y, hy, ?_⟩⟩) fun _ _ h => h
  · obtain ⟨⟨_, _, _, _, hs⟩, _⟩ := hx; exact .zero e hs.rho
  · obtain ⟨⟨_, _, _, _, hs⟩, _⟩ := hy; exact .zero e hs.rho

variable {P : Prims} (C : PrimsOk P) {x d m : Nat}
include C

theorem oct_tr (R : OctC p mk x e d r) : RelCT isa (RV p mk fun σ s => IR mont p b r e' σ s ∧ σ.gpr .r8 = 0) (aOct8 P p x e)
    fun _ _ => True := by
  have hS := layOk p hp mk
  unfold aOct8 sampled8
  refine RelCT.seq (seeds_tr hp R.le) (RelCT.seq (RelCT.sameBAnd (rej8At_tr C.rej8 C.rej8Ret hS R.rej fun x y h => ?_)
    (fun x y h => ?_) (fun x y h => (ISd.lrel hp h).2.2))
    (sampledTail8_tr (ptr_ok hS R.ia) (show Reg.rbx ∈ bases by decide) (by decide)))
  · have L := ISd.lrel hp h
    exact ⟨L.1, L.2.1, L.2.2, ISd.bytes h⟩
  · have L := ISd.lrel hp h
    exact ⟨WP.mono (rej8At_ok C.rej8 L.1 R.rej) fun _ h' => ⟨_, h'.1⟩,
      WP.mono (rej8At_ok C.rej8 L.2.1 R.rej) fun _ h' => ⟨_, h'.1⟩⟩

theorem hept_tr (R : HeptC p mk x e d m r) : RelCT isa (RV p mk fun σ s => IR mont p b r e' σ s ∧ σ.gpr .r8 = 0)
    (aHept P p x e d m) fun _ _ => True := by
  have hS := layOk p hp mk
  unfold aHept
  refine RelCT.seq (seeds_tr hp R.le) (RelCT.seq (RelCT.sameBAnd (rej7At_tr C.rej7 hS R.rej fun x y h => ?_)
    (fun x y h => ?_) (fun x y h => (ISd.lrel hp h).2.2))
    (sampledTail8_tr (ptr_ok hS R.ia) (show Reg.rbx ∈ bases by decide) (by decide)))
  · have L := ISd.lrel hp h
    exact ⟨L.1, L.2.1, L.2.2, ISd.bytes h⟩
  · have L := ISd.lrel hp h
    exact ⟨WP.mono (rej7At_ok C.rej7 L.1 R.rej) fun _ h' => ⟨_, h'.1⟩,
      WP.mono (rej7At_ok C.rej7 L.2.1 R.rej) fun _ h' => ⟨_, h'.1⟩⟩

theorem batch_tr {m : Option Nat} (hc : batchChk p mk r e d m = true) :
    RelCT isa (RV p mk (IR P.montgomery p r r (newE e m))) (batch P p r e d m) (RV p mk (IR P.montgomery p r r (e + 8))) := by
  refine relInv (fun σ s hv ⟨h, A', q, cH, hs⟩ => WP.mono (batch_ok hp hv C hc hs)
    fun _ ⟨⟨A₂, q', h', _⟩, _⟩ => ⟨h, A₂, q', cH, h'⟩) ?_
  simp only [batchChk, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨_, hr⟩, hc⟩ := hc
  refine unlessKey_tr hp hr fun h0 => ?_
  subst h0
  rw [Bool.false_or] at hc
  cases m with
  | none => exact oct_tr hp C (octC hc)
  | some m => exact hept_tr hp C (heptC hc)

omit C in
theorem shift_tr {n : Nat} (hc : shiftChk p mk r n e d = true) (hn : n ≤ r) :
    RelCT isa (RV p mk (IR mont p (r - n) r e)) (shift p r n e) (RV p mk (IR mont p r r e)) := by
  refine relInv (fun σ s hv ⟨h, A', q, cH, hs⟩ => WP.mono (shift_ok hp hv hc hs hn) fun _ h' => ⟨h, A', q, cH, h'.1⟩) ?_
  unfold shift
  simp only [shiftChk, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
  by_cases h0 : e = p.ℓ * r
  · rw [ifp h0]
    exact RelCT.mono nil_tr (fun _ _ h => h) fun _ _ _ => trivial
  rw [ifn h0]
  obtain ⟨⟨⟨⟨c1, _⟩, c3⟩, _⟩, hc⟩ := hc.resolve_left h0
  refine unlessKey_tr hp c3 fun hk => ?_
  obtain ⟨⟨_, c9⟩, c10⟩ := hc.resolve_left (by rw [hk]; decide)
  refine (Sign.copy_tr ⟨by omega_using [c1], by omega_using []⟩ c9 (by decide) c10
    (show Reg.rbx ≠ .rdi by decide) fun x y h => ?_)
  have := (RV.lrel hp (fun _ _ h => h.1.t) h).2.2.1 .rbx (by decide)
  exact ⟨this, this⟩

end

/-! ## The end of the hash, and the comparison -/

section
variable {P : Prims} (hK : KeccakOk P) {p : Params} (hp : p ∈ params) {d : Nat} (R : FinC p mk d)
include hK hp R

theorem absorbFrom_tr {d' : Nat} (hd : d' = 0 ∨ d' = d) :
    RelCT isa (RV p mk (T p)) (absorbFrom P p d') (RV p mk (T p)) :=
  relInv (fun σ s hv ht => WP.mono (absorbFrom_ok hK hp hv R ht hd) fun _ h => ht.step hp hv h.1 R.t)
    (RelCT.mono (kabs_tr hK.absorb (layOk p hp mk) R.k (by rcases hd with rfl | rfl; exacts [R.m0, R.m]) (by decide))
      (fun _ _ h => RV.lrel hp (fun _ _ h => h) h) fun _ _ h => h)

theorem absorbRest_tr : RelCT isa (RV p mk (T p)) (absorbRest P p d) (RV p mk (T p)) := by
  unfold absorbRest
  split
  · exact absorbFrom_tr hK hp R (.inl rfl)
  · have h₁ : ∀ {I : State → Prop} {d'}, (d' = 0 ∨ d' = d) →
        RelCT isa (RV p mk fun σ s => T p σ s ∧ I σ) (absorbFrom P p d') (RV p mk (T p)) := fun hd =>
      RelCT.mono (absorbFrom_tr hK hp R hd) (fun _ _ ⟨σ₁, σ₂, v₁, v₂, pub, h₁, h₂⟩ => ⟨σ₁, σ₂, v₁, v₂, pub, h₁.1, h₂.1⟩)
        fun _ _ h => h
    exact RelCT.seq (flagTest_tr hp (fun _ _ h => h) fun _ _ _ hv ht hP _ => ht.step hp hv hP R.nil)
      (flagIte_tr (h₁ (.inl rfl)) (h₁ (.inr rfl)))

theorem finish_tr : RelCT isa (RV p mk fun σ s => T p σ s ∧ ∃ q : Bool, s.gpr .r15 = flag (q = true)) (finish P p d)
    (RV p mk (T p)) := by
  have hS := layOk p hp mk
  have hL := fun x y (h : RV p mk (T p) x y) => RV.lrel hp (fun _ _ h => h) h
  refine relInv (fun σ s hv ⟨ht, q, hq⟩ => WP.mono (finish_ok hK hp hv R ht hq) fun _ h => h.1) ?_
  refine RelCT.mono (P := RV p mk (T p)) ?_
    (fun _ _ ⟨σ₁, σ₂, v₁, v₂, pub, h₁, h₂⟩ => ⟨σ₁, σ₂, v₁, v₂, pub, h₁.1, h₂.1⟩) fun _ _ h => h
  have hok : ∀ x ∈ ([(.rsi, .ptr (sc oCT)), (.rdi, .ptr (.r13, 0)), (.rcx, .imm p.ctildeLen)] : List (Reg × Arg)),
      x.2.Ok ∧ x.1 ∈ argRegs := by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    have hn' : p.ctildeLen < 2 ^ 31 := by
      obtain ⟨m, hm, hl⟩ := inB_spec R.ct; have := (hS _ hm).1; omega_using [hl, this]
    exact ⟨⟨ptr_ok hS R.ct, by decide⟩, ⟨ptr_ok hS R.sig, by decide⟩, ⟨hn', by decide⟩⟩
  unfold finish
  refine RelCT.seq (absorbRest_tr hK hp R) (RelCT.seq (R := RV p mk (T p)) ?_ (RelCT.seq (R := RV p mk (T p)) ?_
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

theorem rows_tr {r n d e : Nat} (hc : rowsChk p mk r n d e = true) :
    RelCT isa (RV p mk (IR P.montgomery p r r e)) (seqR (fun r' => row P p (r' - r) r') r n)
      (RV p mk (IR P.montgomery p r (r + n) e)) := by
  simp only [rowsChk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hc
  obtain ⟨c1, c2⟩ := hc
  refine seqR_tr (R := fun r' => RV p mk (IR P.montgomery p r r' e)) n r fun r' h1 h2 => ?_
  obtain ⟨⟨_, k2⟩, k3⟩ := c2 (r' - r) (by omega_using [h1, h2])
  rw [show r + (r' - r) = r' by omega_using [h1]] at k2
  exact row_tr C hp (by omega_using [c1, h2]) k3 k2

theorem rest_tr : ∀ (bs : List Batch) (r d e : Nat), restChk p mk bs r d e = true →
    RelCT isa (RV p mk (IR P.montgomery p r r e)) (rest P p direct bs r d) (RV p mk (T p))
  | [], r, d, e, hc => by
    simp only [restChk, Bool.and_eq_true, decide_eq_true_eq] at hc
    exact RelCT.mono (finish_tr C.keccak hp (finC hc.2)) (fun _ _ ⟨σ₁, σ₂, v₁, v₂, pub, h₁, h₂⟩ =>
      ⟨σ₁, σ₂, v₁, v₂, pub, ⟨h₁.t, let ⟨_, _, q, _, hs⟩ := h₁; ⟨q, hs.r15⟩⟩,
        ⟨h₂.t, let ⟨_, _, q, _, hs⟩ := h₂; ⟨q, hs.r15⟩⟩⟩) fun _ _ h => h
  | b :: bs, r, d, e, hc => by
    simp only [restChk, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨⟨rfl, c1⟩, c2⟩, c3⟩, c4⟩ := hc
    have hs := shift_tr (mont := P.montgomery) hp c3 (Nat.le_add_left _ _)
    rw [Nat.add_sub_cancel] at hs
    exact RelCT.seq (batch_tr hp C c1) (RelCT.seq (rows_tr C hp c2) (RelCT.seq hs (rest_tr bs _ _ _ c4)))

theorem compute_tr : RelCT isa (RV p mk (IC P.montgomery p 0)) (compute P p) (RV p mk (T p)) := by
  have hz := seqR_tr (f := fun i => nttAt P (pZ i)) (R := fun i => RV p mk (IC P.montgomery p i)) p.ℓ 0
    fun i _ hi => nttZ_tr C hp (by omega_using [hi])
  rw [Nat.zero_add] at hz
  unfold compute
  exact RelCT.seq hz (RelCT.seq (RelCT.seq (zeroN_tr hp) (RelCT.seq (negSub_tr C hp) (nttN_tr C hp)))
    (RelCT.seq (openMsg_tr hp) (rest_tr C hp _ _ _ _ (batchesChk p hp mk))))

end

end VG.Proof.MlDsa.X86_64.Verify
