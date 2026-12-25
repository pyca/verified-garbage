module

public import VerifiedGarbage.Proof.MlDsa.X86_64.Sample.Rej8Contract
public import VerifiedGarbage.Proof.MlDsa.X86_64.Sample.RejBoundedShort
public import VerifiedGarbage.Proof.MlDsa.X86_64.Sample.SpongeStreamCT
import VerifiedGarbage.Proof.MlDsa.X86_64.Sample.RejNttCT
import VerifiedGarbage.Proof.MlDsa.X86_64.Sample.RejNttLoop
import VerifiedGarbage.Proof.Framework.X86_64.RelCT
meta import VerifiedGarbage.Proof.MlDsa.X86_64.Sample.RejBoundedShort
meta import VerifiedGarbage.Proof.MlDsa.X86_64.Sample.RejNttCT
meta import VerifiedGarbage.Proof.MlDsa.X86_64.Sample.RejNttLoop
meta import VerifiedGarbage.Proof.Framework.X86_64.RelCT

-- separate module: the relational proofs cost more to check than their imports.

/-!
# ML-DSA on x86-64: `vg_mldsa_rej_bounded_poly`, constant time but for which half-bytes it accepts

Two runs whose leaks agree (which half-bytes of the first 1088 bytes of output
are accepted, `rejBoundedLeak`) and whose pointers and `η` agree leak the
same: the sponge by `stream_ct` and `more_ct`, and the loops by relating the
two runs half-byte by half-byte. Both runs have as many half-bytes in the list
at each point (`pub_len`), so each store goes to the same address and each loop
ends at the same byte. The coefficients are made by code that the taint
analysis proves leaks nothing of them.
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86_64.Sample

open VG VG.X86_64
open VG.Proof.MlKem.X86_64
open VG.Impl.MlDsa.X86_64.Sample
open VG.Proof.MlDsa.Sample
open VG.Spec.MlDsa (Zq H)
open VG.Spec.Sha3 (bytesAt)

/-- A state satisfying the precondition. -/
def rbSat : State where
  gpr r := match r with
    | .rdi => 0x1000 | .rsi => 2 | .rdx => 0x2000 | .rcx => 0x3000 | .rsp => 0x8000 | _ => 0
  cf := none
  zf := none
  sf := none
  of := none
  mem _ := 0
  rd := [⟨0x1000, 66⟩]
  wr := [⟨0x2000, 1024⟩, ⟨0x3000, 2048⟩]

namespace RejBoundedShort

open RejBounded

section
variable {σ₁ σ₂ : State} (hq : rbK.pub σ₁ σ₂)
include hq

theorem pub_eta : etaOf σ₁ = etaOf σ₂ := by simp only [etaOf, hq.2.1]

theorem spPub {pos : BitVec 64} : SpPub (spOf σ₁ pos) (spOf σ₂ pos) σ₁ σ₂ :=
  ⟨hq.1, rfl, hq.2.2.2.1, hq.2.2.1, rfl, hq.2.2.2.2.1⟩

theorem initPub : SpongeStream.Public (spInit σ₁) (spInit σ₂) σ₁ σ₂ :=
  ⟨hq.1, rfl, hq.2.2.2.1, hq.2.2.1, hq.2.2.2.2.1⟩

/-- The half-bytes of the output are accepted alike in both runs. -/
theorem pub_oks {t : Nat} (ht : t ≤ 1088) : (H (B σ₁) t).map (hbOks (etaOf σ₁)) = (H (B σ₂) t).map (hbOks (etaOf σ₁)) := by
  have h := hq.2.2.2.2.2.1
  rw [← pub_eta hq] at h
  exact leak_hbOks h ht

theorem pub_len (p : rbK.pre σ₁) {t : Nat} (ht : t ≤ 1088) : (Ac σ₁ t).length = (Ac σ₂ t).length := by
  rw [Ac, Ac, ← pub_eta hq]
  exact foldl_length_congr (eta p) rfl (pub_oks hq ht)

theorem pub_ok {t : Nat} (ht : t < 1088) : hbOks (etaOf σ₁) (Zb σ₁ t) = hbOks (etaOf σ₁) (Zb σ₂ t) := by
  have h := congrArg (fun L => L[t]?) (pub_oks hq (t := t + 1) ht)
  have l₁ : t < (H (B σ₁) (t + 1)).length := by rw [H_length]; exact Nat.lt_succ_self t
  have l₂ : t < (H (B σ₂) (t + 1)).length := by rw [H_length]; exact Nat.lt_succ_self t
  simp only [List.getElem?_map, List.getElem?_eq_getElem l₁, List.getElem?_eq_getElem l₂, Option.map_some,
    Option.some.injEq] at h
  rw [Zb, Zb, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem l₁, List.getElem?_eq_getElem l₂]
  exact h

end

/-- Two runs of a call with `η`, each in `I`. -/
abbrev RR (η : Nat) (I : State → State → Prop) : State → State → Prop :=
  Rel2 rbK.pre rbK.pub fun σ s => etaOf σ = η ∧ I σ s

/-- As `relInv`, for a given `η`. -/
theorem relI {η : Nat} {I I' : State → State → Prop} {c : Prog isa}
    (hw : ∀ σ s, rbK.pre σ → etaOf σ = η → I σ s → WP isa c s (I' σ)) (ht : RelCT isa (RR η I) c fun _ _ => True) :
    RelCT isa (RR η I) c (RR η I') :=
  relInv (fun σ s hp h => WP.mono (hw σ s hp h.1 h.2) fun _ h' => ⟨h.1, h'⟩) ht

section
variable {pos : BitVec 64} {η M t₀ : Nat} (hη : η = 2 ∨ η = 4) (hM : M ≤ 544)
include hη hM

omit hη hM in
/-- A half-byte, with lists as long. -/
theorem nib_tr {r : Reg} (hη : η = 2 ∨ η = 4) (hr : r = .rax ∨ r = .rdx) {A : State → List Nat} {I : State → State → Prop}
    (hI : ∀ σ s, I σ s → PB σ pos M t₀ (A σ) s)
    (hl : ∀ σ₁ σ₂, rbK.pre σ₁ → rbK.pub σ₁ σ₂ → etaOf σ₁ = η → (A σ₁).length = (A σ₂).length) :
    RelCT isa (RR η I) (.block (rbNib η r)) fun _ _ => True := by
  have hc : ∃ h : VG.Taint.Hint X86_64.Taint.T,
      (taint.check (X86_64.Taint.ofRegs [.r9, .rdi]) (.block (rbNib η r)) h).isSome = true := by
    rcases hη with rfl | rfl <;> rcases hr with rfl | rfl <;> exact ⟨_, by taint_decide⟩
  obtain ⟨_, hc⟩ := hc
  refine taintRel [.r9, .rdi] (fun x y ⟨σ₁, σ₂, p₁, p₂, hq, h₁, h₂⟩ r hr => ?_) hc
  have i₁ := hI _ _ h₁.2
  have i₂ := hI _ _ h₂.2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · rw [i₁.r9, i₂.r9]; exact at_pub (spPub hq) _
  · rw [i₁.rdi, i₂.rdi, hl σ₁ σ₂ p₁ hq h₁.1]

/-- A byte. -/
theorem byte_ct {k : Nat} (hk : k < 4) (ht : t₀ + k < M) :
    RelCT isa (RR η fun σ s => (Ac σ (t₀ + k)).length < 263 ∧ PB σ pos M t₀ (Ac σ (t₀ + k)) s) (rbByte η k)
      (fun _ _ => True) := by
  have hld : ∃ h : VG.Taint.Hint X86_64.Taint.T,
      (taint.check (X86_64.Taint.ofRegs [.rsi]) (.block (rbLoad k)) h).isSome = true := by
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega_using [hk]
    rcases this with rfl | rfl | rfl | rfl <;> exact ⟨_, by taint_decide⟩
  obtain ⟨_, hld⟩ := hld
  refine RelCT.seq (relI (I' := fun σ s => (Ac σ (t₀ + k)).length < 263 ∧ PB σ pos M t₀ (Ac σ (t₀ + k)) s ∧
      s.gpr .rdx = BitVec.ofNat 64 ((Zb σ (t₀ + k)).toNat % 16) ∧ s.gpr .rax = BitVec.ofNat 64 ((Zb σ (t₀ + k)).toNat / 16))
    (fun σ s hp _ h => WP.mono (load_ok hp h.2 hM ht) fun _ h' => ⟨h.1, h'⟩)
    (taintRel [.rsi] (fun x y ⟨σ₁, σ₂, p₁, p₂, hq, h₁, h₂⟩ r hr => by
      simp only [List.mem_singleton] at hr
      subst hr
      rw [h₁.2.2.rsi, h₂.2.2.rsi]; exact at_pub (spPub hq) _) hld)) ?_
  refine RelCT.seq (relI (I' := fun σ s => PB σ pos M t₀ (hbA η (Ac σ (t₀ + k)) ((Zb σ (t₀ + k)).toNat % 16)) s)
    (fun σ s hp e h => by
      subst e
      exact WP.mono (nib_ok hp (.inr rfl) h.2.1 hM (by omega_using [h]) (Nat.mod_lt _ (by decide)) h.2.2.1) fun _ h' => h'.1)
    (nib_tr hη (.inr rfl) (fun _ _ h => h.2.1) fun _ _ p hq _ => pub_len hq p (by omega_using [hM, ht]))) ?_
  refine nib_tr hη (.inl rfl) (fun _ _ h => h) fun σ₁ σ₂ p hq e => ?_
  have ho := pub_ok hq (t := t₀ + k) (by omega_using [hM, ht])
  rw [e] at ho
  simp only [hbOks, Prod.mk.injEq] at ho
  rw [hbA_length hη, hbA_length hη, pub_len hq p (by omega_using [hM, ht]), ho.1]

omit hη hM in
theorem nil_ct {P : State → State → Prop} : RelCT isa P (.block []) fun _ _ => True :=
  taintRel [] nil_regs (by taint_decide)

/-- The bytes of an iteration. -/
theorem bytes_ct : ∀ (n k : Nat), k + n ≤ 4 → t₀ + k + n ≤ M →
    RelCT isa (RR η fun σ s => (Ac σ (t₀ + k)).length + 2 * n ≤ 264 ∧ PB σ pos M t₀ (Ac σ (t₀ + k)) s) (rbBytes η n k)
      (fun _ _ => True)
  | 0, _, _, _ => nil_ct
  | n + 1, k, hk, ht => by
    refine RelCT.seq (R := RR η fun σ s => (Ac σ (t₀ + (k + 1))).length + 2 * n ≤ 264 ∧ PB σ pos M t₀ (Ac σ (t₀ + (k + 1))) s)
      (relI (fun σ s hp e h => ?_) (RelCT.mono (byte_ct hη hM (k := k) (by omega_using [hk]) (by omega_using [ht]))
        (fun x y ⟨σ₁, σ₂, p₁, p₂, hq, h₁, h₂⟩ => ⟨σ₁, σ₂, p₁, p₂, hq, ⟨h₁.1, by omega_using [h₁], h₁.2.2⟩,
          ⟨h₂.1, by omega_using [h₂], h₂.2.2⟩⟩) fun _ _ h => h))
      (bytes_ct n (k + 1) (by omega_using [hk]) (by omega_using [ht]))
    subst e
    have hl := ac_length_succ σ (t₀ + k)
    exact WP.mono (byte_ok hp h.2 hM (by omega_using [ht]) (by omega_using [h])) fun _ h' =>
      ⟨by rw [← Nat.add_assoc]; omega_using [h, hl], h'⟩

end

/-! ## The loops -/

section
variable {pos : BitVec 64} {η M u : Nat} (hη : η = 2 ∨ η = 4) (hM : M ≤ 544) (hu : u = 4 ∨ u = 1)
include hη hM hu

/-- An iteration. -/
theorem body_ct (t : Nat) : RelCT isa (RR η (fun σ => LS σ pos M u t)) (.seq (rbBytes η u 0) (.block (rbStepEnd u)))
    (RR η fun σ s => (∃ s₀, LS σ pos M u t s₀) ∧ PB σ pos M (t + u) (Ac σ (t + u)) s ∧
      s.zf = some (decide (Lst σ M (t + u)))) := by
  have hu4 : u ≤ 4 := by omega_using [hu]
  refine relI (fun σ s hp e h => by
    subst e; exact WP.mono (body_ok hp h.toPB hM h.add_le hu4 h.len) fun _ h' => ⟨⟨s, h⟩, h'⟩) ?_
  have hst : ∃ h : VG.Taint.Hint X86_64.Taint.T,
      (taint.check (X86_64.Taint.ofRegs []) (.block (rbStepEnd u)) h).isSome = true := by
    rcases hu with rfl | rfl <;> exact ⟨_, by taint_decide⟩
  obtain ⟨_, hst⟩ := hst
  by_cases ht : t + u ≤ M
  · refine RelCT.seq (R := fun _ _ => True) (RelCT.mono (bytes_ct hη hM (t₀ := t) (pos := pos) u 0 (by omega_using [hu4]) ht) ?_
      fun _ _ h => h) (taintRel [] nil_regs hst)
    intro x y ⟨σ₁, σ₂, p₁, p₂, hq, h₁, h₂⟩
    exact ⟨σ₁, σ₂, p₁, p₂, hq, ⟨h₁.1, by have := h₁.2.len; rw [Nat.add_zero]; omega_using [this, hu4], h₁.2.toPB⟩,
      ⟨h₂.1, by have := h₂.2.len; rw [Nat.add_zero]; omega_using [this, hu4], h₂.2.toPB⟩⟩
  · exact RelCT.of_false fun _ _ ⟨_, _, _, _, _, h, _⟩ => ht h.2.add_le

end

/-- A loop: both runs end at the same byte, if an iteration does what `body_ct` says. -/
theorem loopGen_ct {pos : BitVec 64} {η M u : Nat} (hM : M ≤ 544) (hu : u ≤ 16) (hu0 : 0 < u) {I : State → State → Prop}
    {body : Prog isa} (hb : ∀ t, RelCT isa (RR η fun σ s => LS σ pos M u t s ∧ I σ s) body
      (RR η fun σ s => ((∃ s₀, LS σ pos M u t s₀) ∧ PB σ pos M (t + u) (Ac σ (t + u)) s ∧
        s.zf = some (decide (Lst σ M (t + u)))) ∧ I σ s)) (t : Nat) :
    RelCT isa (RR η fun σ s => LS σ pos M u t s ∧ I σ s) (.loop body .ne) fun x y => ∃ t', RR η (fun σ => LE σ pos M t') x y := by
  refine RelCT.mono (RelCT.loop (M := isa) (fun n x y => ∃ t, n = M - t ∧ RR η (fun σ s => LS σ pos M u t s ∧ I σ s) x y)
    (fun n => ?_) (M - t)) (fun _ _ h => ⟨t, rfl, h⟩) fun _ _ h => h
  refine RelCT.exists_ fun t => ?_
  by_cases hn : n = M - t
  swap
  · exact RelCT.of_false fun _ _ h => hn h.1
  refine RelCT.mono (hb t) (fun _ _ h => h.2) ?_
  intro x y ⟨σ₁, σ₂, p₁, p₂, hq, ⟨e₁, ⟨⟨s₁, l₁⟩, b₁, z₁⟩, i₁⟩, ⟨e₂, ⟨⟨s₂, l₂⟩, b₂, z₂⟩, i₂⟩⟩
  have hle := l₁.add_le
  have hlst : Lst σ₁ M (t + u) ↔ Lst σ₂ M (t + u) := by rw [Lst, Lst, pub_len hq p₁ (by omega_using [hle, hM])]
  have ev₁ : isa.eval .ne x = some (!decide (Lst σ₁ M (t + u))) := congrArg (Option.map (!·)) z₁
  have ev₂ : isa.eval .ne y = some (!decide (Lst σ₂ M (t + u))) := congrArg (Option.map (!·)) z₂
  refine ⟨by rw [ev₁, ev₂, decide_eq_decide.mpr hlst], fun hf => ?_, fun ht => ?_⟩
  · have hl : Lst σ₁ M (t + u) := Decidable.byContradiction fun hl => by rw [ev₁, decide_eq_false hl] at hf; cases hf
    exact ⟨t + u, σ₁, σ₂, p₁, p₂, hq, ⟨e₁, l₁.last hu b₁ hl⟩, ⟨e₂, l₂.last hu b₂ (hlst.mp hl)⟩⟩
  · have hl : ¬ Lst σ₁ M (t + u) := fun hl => by rw [ev₁, decide_eq_true hl] at ht; cases ht
    exact ⟨M - (t + u), by have := l₁.lt; omega_using [this, hn, hu0], t + u, rfl, σ₁, σ₂, p₁, p₂, hq,
      ⟨e₁, l₁.next b₁ hl, i₁⟩, ⟨e₂, l₂.next b₂ (fun h => hl (hlst.mpr h)), i₂⟩⟩

theorem loop_ct {pos : BitVec 64} {η M u : Nat} (hη : η = 2 ∨ η = 4) (hM : M ≤ 544) (hu : u = 4 ∨ u = 1) (t : Nat) :
    RelCT isa (RR η (fun σ => LS σ pos M u t)) (rbLoop η u) fun x y => ∃ t', RR η (fun σ => LE σ pos M t') x y :=
  RelCT.mono (loopGen_ct (I := fun _ _ => True) hM (by omega_using [hu]) (by omega_using [hu])
      (fun t => RelCT.mono (body_ct hη hM hu t)
        (fun _ _ ⟨σ₁, σ₂, p₁, p₂, hq, h₁, h₂⟩ => ⟨σ₁, σ₂, p₁, p₂, hq, ⟨h₁.1, h₁.2.1⟩, ⟨h₂.1, h₂.2.1⟩⟩)
        fun _ _ ⟨σ₁, σ₂, p₁, p₂, hq, h₁, h₂⟩ => ⟨σ₁, σ₂, p₁, p₂, hq, ⟨h₁.1, h₁.2, trivial⟩, ⟨h₂.1, h₂.2, trivial⟩⟩) t)
    (fun _ _ ⟨σ₁, σ₂, p₁, p₂, hq, h₁, h₂⟩ => ⟨σ₁, σ₂, p₁, p₂, hq, ⟨h₁.1, h₁.2, trivial⟩, ⟨h₂.1, h₂.2, trivial⟩⟩)
    fun _ _ h => h

/-- The scalar first loop. -/
theorem first_ct {η : Nat} (hη : η = 2 ∨ η = 4) (pos : BitVec 64) :
    RelCT isa (RR η fun σ => LS σ pos 272 8 0) (rbLoop η 4) fun x y => ∃ t, RR η (fun σ => LE σ pos 272 t) x y :=
  RelCT.mono (loop_ct hη (by decide) (.inl rfl) 0) (fun _ _ ⟨σ₁, σ₂, p₁, p₂, hq, h₁, h₂⟩ => ⟨σ₁, σ₂, p₁, p₂, hq,
    ⟨h₁.1, h₁.2.toPB, by decide, h₁.2.lt, h₁.2.len⟩, ⟨h₂.1, h₂.2.toPB, by decide, h₂.2.lt, h₂.2.len⟩⟩) fun _ _ h => h

/-! ## The function -/

section
variable {pos : BitVec 64} {η : Nat} (hη : η = 2 ∨ η = 4)
include hη

/-- The continuation. -/
theorem cont_ct {t : Nat} : RelCT isa (RR η fun σ s => LE σ pos 272 t s ∧ (Ac σ t).length < 256) (rbMore η)
    (RR η fun σ s => ∃ A, Dn σ pos A s) := by
  have hok : ∀ σ, rbK.pre σ → SpOk (spOf σ pos) σ := fun _ hp => spOk hp
  have hpub : ∀ σ₁ σ₂, rbK.pre σ₁ → rbK.pre σ₂ → rbK.pub σ₁ σ₂ → SpPub (spOf σ₁ pos) (spOf σ₂ pos) σ₁ σ₂ := fun _ _ _ _ hq => spPub hq
  have e272 : ∀ {σ s}, LE σ pos 272 t s ∧ (Ac σ t).length < 256 → t = 272 := fun h => h.1.lst.resolve_left (Nat.not_le_of_lt h.2)
  refine RelCT.seq (relI (I' := fun σ s => Cn σ pos 272 s ∧ SpongeStream.Stream 136 272 (spOf σ pos) σ pos s)
    (fun σ s hp _ h => by obtain rfl := e272 h; exact count_ok hp h.1 h.2)
    (RelCT.mono (SpongeStream.count_ct hok hpub (rate := 136) (done := 272) (pos := pos)) ?_ fun _ _ _ => trivial)) ?_
  · intro x y ⟨σ₁, σ₂, p₁, p₂, hq, h₁, h₂⟩
    exact ⟨σ₁, σ₂, p₁, p₂, hq, ⟨h₁.2.1.env, h₁.2.1.stream rfl⟩, ⟨h₂.2.1.env, h₂.2.1.stream rfl⟩⟩
  refine RelCT.seq (relI (I' := fun σ s => Cn σ pos 544 s) (fun σ s hp _ h => more_ok hp h.1 h.2)
    (RelCT.mono (SpongeStream.more_ct hok hpub .scalar (rate := 136) (offset := 1112) (len := 272) (done := 272) (pos := pos)
      (.inl rfl) (by decide) (fun _ _ => rfl) (by decide) (by taint_decide)) ?_ fun _ _ _ => trivial)) ?_
  · intro x y ⟨σ₁, σ₂, p₁, p₂, hq, h₁, h₂⟩
    exact ⟨σ₁, σ₂, p₁, p₂, hq, ⟨h₁.2.1.env, h₁.2.2⟩, ⟨h₂.2.1.env, h₂.2.2⟩⟩
  refine RelCT.seq (relI (I' := fun σ => LS σ pos 544 1 272) (fun σ s hp _ h => resume_ok hp h)
    (taintSp hpub (J := fun _ σ s => etaOf σ = η ∧ Cn σ pos 544 s) (fun _ _ h => h.2.env) [] nil_regs (by taint_decide))) ?_
  refine RelCT.mono (loop_ct hη (Nat.le_refl _) (.inr rfl) 272) (fun _ _ h => h) ?_
  intro x y ⟨t', σ₁, σ₂, p₁, p₂, hq, h₁, h₂⟩
  exact ⟨σ₁, σ₂, p₁, p₂, hq, ⟨h₁.1, _, done p₁ h₁.2 (Nat.le_refl _) (.inl rfl)⟩, ⟨h₂.1, _, done p₂ h₂.2 (Nat.le_refl _) (.inl rfl)⟩⟩

omit hη in
/-- From the list on, if the taint analysis proves that it leaks nothing. -/
theorem end_ct {last : Prog isa} (hc : ∃ h : VG.Taint.Hint X86_64.Taint.T,
      (taint.check (X86_64.Taint.ofRegs (([.rbx, .r15, .r12, .rsp] : List Reg) ++ [])) (.seq last (.block (retJ ++ epi))) h).isSome = true) :
    RelCT isa (RR η fun σ s => ∃ A, Dn σ pos A s) (.seq last (.block (retJ ++ epi))) (fun _ _ => True) := by
  obtain ⟨_, hc⟩ := hc
  exact taintSp (f := fun σ => spOf σ pos) (fun _ _ _ _ hq => spPub hq) (J := fun _ σ s => etaOf σ = η ∧ ∃ A, Dn σ pos A s)
    (fun _ _ ⟨_, _, h⟩ => h.env) [] nil_regs hc

/-- The baseline last loop. -/
theorem last_tr : ∃ h : VG.Taint.Hint X86_64.Taint.T, (taint.check (X86_64.Taint.ofRegs (([.rbx, .r15, .r12, .rsp] : List Reg) ++ []))
      (.seq (rbExpand η) (.block (retJ ++ epi))) h).isSome = true := by
  rcases hη with rfl | rfl <;> exact ⟨_, by taint_decide⟩

omit hη in
/-- Two runs squeeze the output, or both have it. -/
theorem src_ct : RelCT isa (Rel2 (fun σ => rbK.pre σ ∧ etaOf σ = η) rbK.pub P0) rbStream fun x y => ∃ pos,
    Rel2 (fun σ => rbK.pre σ ∧ etaOf σ = η) rbK.pub (fun σ s => J6 136 272 (spOf σ pos) σ s ∧
      SpongeStream.Stream 136 272 (spOf σ pos) σ pos s) x y := by
  refine RelCT.ite (fun x y ⟨σ₁, σ₂, _, _, hq, h₁, h₂⟩ => ?_) ?_ ?_
  · show x.zf = y.zf
    rw [h₁.zf_iff, h₂.zf_iff, hq.2.2.2.2.2.2]
  · refine RelCT.mono (SpongeStream.stream_ct (fun _ h => initOk h.1) (fun _ _ _ _ h => initPub h)
      (.inl rfl) (by decide) (by taint_decide) (by taint_decide) (by taint_decide)) ?_ (fun _ _ h => h)
    exact fun x y ⟨⟨σ₁, σ₂, p₁, p₂, hq, h₁, h₂⟩, _⟩ => ⟨σ₁, σ₂, p₁, p₂, hq, h₁.j, h₂.j⟩
  · refine RelCT.mono (relInv (I := fun σ s => P0 σ s ∧ (σ.gpr .r8).setWidth 32 ≠ 0) (fun _ _ _ h => have_ok h.1 h.2)
      (taintRel [] nil_regs (by taint_decide))) ?_ (fun _ _ h => ⟨136, h⟩)
    intro x y ⟨⟨σ₁, σ₂, p₁, p₂, hq, h₁, h₂⟩, hb⟩
    have hb : x.zf = some false := hb
    rw [h₁.zf_iff] at hb
    have h0 := of_decide_eq_false (Option.some.inj hb)
    exact ⟨σ₁, σ₂, p₁, p₂, hq, ⟨h₁, h0⟩, ⟨h₂, by rw [← hq.2.2.2.2.2.2]; exact h0⟩⟩

/-- The body for a fixed public parameter. -/
theorem short_ct {first last : Prog isa} (hf : ∀ pos, RelCT isa (RR η fun σ => LS σ pos 272 8 0) first
      fun x y => ∃ t, RR η (fun σ => LE σ pos 272 t) x y)
    (hl : ∃ h : VG.Taint.Hint X86_64.Taint.T,
      (taint.check (X86_64.Taint.ofRegs (([.rbx, .r15, .r12, .rsp] : List Reg) ++ [])) (.seq last (.block (retJ ++ epi))) h).isSome = true) :
    ConstantTime isa (fun σ => rbK.pre σ ∧ etaOf σ = η) rbK.pub (rbShort first last η) := by
  refine relStart (Q := fun _ _ => True) (RelCT.seq (relInv (I' := P0)
    (fun σ s hp h => by subst h; exact pro_ok hp.1)
    (taintRel [.rdi, .rdx, .rcx, .rsp] (fun x y ⟨σ₁, σ₂, _, _, hq, h₁, h₂⟩ r hr => by
      subst h₁ h₂
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      exacts [hq.1, hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2.1]) (by taint_decide))) ?_)
  refine RelCT.seq src_ct ?_
  apply RelCT.exists_
  intro pos
  refine RelCT.mono (P := RR η fun σ s => J6 136 272 (spOf σ pos) σ s ∧ SpongeStream.Stream 136 272 (spOf σ pos) σ pos s)
    (Q := fun _ _ => True) ?_ (fun x y ⟨σ₁, σ₂, p₁, p₂, hq, h₁, h₂⟩ => ⟨σ₁, σ₂, p₁.1, p₂.1, hq, ⟨p₁.2, h₁⟩, ⟨p₂.2, h₂⟩⟩)
    (fun _ _ h => h)
  refine RelCT.seq (relI (I' := fun σ => LS σ pos 272 8 0) (fun σ s _ _ h => start_ok h.1 h.2)
    (taintRel [] nil_regs (by taint_decide))) (RelCT.seq (hf pos) ?_)
  apply RelCT.exists_
  intro t
  refine RelCT.seq (relI (I' := fun σ s => LE σ pos 272 t s ∧ s.cf = some (decide ((Ac σ t).length < 256)))
    (fun σ s _ _ h => cmp_ok h) (taintRel [] nil_regs (by taint_decide)))
    (RelCT.seq (RelCT.ite (fun x y ⟨σ₁, σ₂, p₁, _, hq, h₁, h₂⟩ => ?_) ?_ ?_) (end_ct (pos := pos) (η := η) hl))
  · show x.cf = y.cf
    rw [h₁.2.2, h₂.2.2, pub_len hq p₁ (Nat.le_trans h₁.2.1.le (by decide))]
  · refine RelCT.mono (cont_ct hη (t := t)) ?_ (fun _ _ h => h)
    intro x y ⟨⟨σ₁, σ₂, p₁, p₂, hq, h₁, h₂⟩, hb⟩
    have hb : x.cf = some true := hb
    have hl : (Ac σ₁ t).length < 256 := by rw [h₁.2.2] at hb; exact of_decide_eq_true (Option.some.inj hb)
    exact ⟨σ₁, σ₂, p₁, p₂, hq, ⟨h₁.1, h₁.2.1, hl⟩,
      ⟨h₂.1, h₂.2.1, by rw [← pub_len hq p₁ (Nat.le_trans h₁.2.1.le (by decide))]; exact hl⟩⟩
  · refine RelCT.mono (RelCT.postDep (Q := RR η fun σ s => ∃ A, Dn σ pos A s) (F := fun x x' : State => x' = x)
      (taintRel [] nil_regs (by taint_decide))
      (fun x y _ => ⟨WP.block_nil rfl, WP.block_nil rfl⟩) ?_) (fun _ _ h => h) (fun _ _ h => h)
    intro x y x' y' ⟨⟨σ₁, σ₂, p₁, p₂, hq, h₁, h₂⟩, hb⟩ f₁ f₂
    subst f₁ f₂
    have hb : x'.cf = some false := hb
    have hl : 256 ≤ (Ac σ₁ t).length := by
      rw [h₁.2.2] at hb; exact Nat.le_of_not_lt (of_decide_eq_false (Option.some.inj hb))
    exact ⟨σ₁, σ₂, p₁, p₂, hq, ⟨h₁.1, _, done p₁ h₁.2.1 (by decide) (.inr hl)⟩, ⟨h₂.1, _, done p₂ h₂.2.1 (by decide)
      (.inr (by rw [← pub_len hq p₁ (Nat.le_trans h₁.2.1.le (by decide))]; exact hl))⟩⟩

/-- A relational wrapper for the two fixed-parameter bodies. -/
theorem short_rel {first last : Prog isa} (hf : ∀ pos, RelCT isa (RR η fun σ => LS σ pos 272 8 0) first
      fun x y => ∃ t, RR η (fun σ => LE σ pos 272 t) x y)
    (hl : ∃ h : VG.Taint.Hint X86_64.Taint.T,
      (taint.check (X86_64.Taint.ofRegs (([.rbx, .r15, .r12, .rsp] : List Reg) ++ [])) (.seq last (.block (retJ ++ epi))) h).isSome = true) : RelCT isa (fun x y => rbK.pre x ∧ rbK.pre y ∧ rbK.pub x y ∧
    etaOf x = η ∧ etaOf y = η) (rbShort first last η) (fun _ _ => True) := by
  intro x y t₁ t₂ x' y' ⟨p₁, p₂, hq, e₁, e₂⟩ h₁ h₂
  exact ⟨short_ct hη hf hl x y t₁ t₂ x' y' ⟨p₁, e₁⟩ ⟨p₂, e₂⟩ hq h₁ h₂, trivial⟩

end

/-- The entry comparison preserves every part of the sampler's public input. -/
theorem entry_pub {σ₁ σ₂ x y : State} (hq : rbK.pub σ₁ σ₂)
    (h₁ : Entry σ₁ x) (h₂ : Entry σ₂ y) : rbK.pub x y := by
  refine ⟨h₁.seed.trans (hq.1.trans h₂.seed.symm), h₁.eta.trans (hq.2.1.trans h₂.eta.symm),
    h₁.out.trans (hq.2.2.1.trans h₂.out.symm), h₁.scratch.trans (hq.2.2.2.1.trans h₂.scratch.symm),
    (h₁.preserved.1 _ (by decide)).trans (hq.2.2.2.2.1.trans (h₂.preserved.1 _ (by decide)).symm), ?_,
    by rw [h₁.ready, h₂.ready]; exact hq.2.2.2.2.2.2⟩
  show Spec.MlDsa.rejBoundedLeak (etaOf x) (bytesAt x.mem (x.gpr .rdi) 66) =
    Spec.MlDsa.rejBoundedLeak (etaOf y) (bytesAt y.mem (y.gpr .rdi) 66)
  rw [etaOf, etaOf, h₁.eta, h₂.eta, h₁.seed, h₂.seed, h₁.bytes, h₂.bytes]
  exact hq.2.2.2.2.2.1

/-- Both branches use only the sampler's existing public input and leak. -/
theorem ct {first last : Nat → Prog isa} (hf : ∀ η, η = 2 ∨ η = 4 → ∀ pos, RelCT isa (RR η fun σ => LS σ pos 272 8 0)
      (first η) fun x y => ∃ t, RR η (fun σ => LE σ pos 272 t) x y)
    (hl : ∀ η, η = 2 ∨ η = 4 → ∃ h : VG.Taint.Hint X86_64.Taint.T,
      (taint.check (X86_64.Taint.ofRegs (([.rbx, .r15, .r12, .rsp] : List Reg) ++ [])) (.seq (last η) (.block (retJ ++ epi))) h).isSome = true) :
    ConstantTime isa rbK.pre rbK.pub (rejBoundedWith first last) := by
  refine relStart (Q := fun _ _ => True) (RelCT.seq (relInv (I' := fun σ s => Entry σ s ∧ s.zf = some ((σ.gpr .rsi).setWidth 32 - 2 == 0))
    (fun σ s hp h => by subst h; exact entry_cmp_ok hp)
    (taintRel [] nil_regs (by taint_decide))) (RelCT.ite
      (fun x y ⟨σ₁, σ₂, _, _, hq, h₁, h₂⟩ => by
        show x.zf = y.zf; rw [h₁.2, h₂.2, hq.2.1]) ?_ ?_))
  · refine RelCT.mono (short_rel (.inl rfl) (hf 2 (.inl rfl)) (hl 2 (.inl rfl))) ?_ (fun _ _ h => h)
    intro x y ⟨⟨σ₁, σ₂, p₁, p₂, hq, h₁, h₂⟩, hb⟩
    have he : etaOf σ₁ = 2 := by
      rcases eta p₁ with h2 | h4
      · exact h2
      · have hv : (σ₁.gpr .rsi).setWidth 32 = BitVec.ofNat 32 (etaOf σ₁) := by
          simp only [etaOf, BitVec.ofNat_toNat, BitVec.setWidth_eq]
        have hz : x.zf = some true := hb
        rw [h₁.2, hv, h4] at hz
        contradiction
    exact ⟨h₁.1.pre, h₂.1.pre, entry_pub hq h₁.1 h₂.1,
      (congrArg BitVec.toNat h₁.1.eta).trans he,
      (congrArg BitVec.toNat h₂.1.eta).trans ((pub_eta hq).symm.trans he)⟩
  · refine RelCT.mono (short_rel (.inr rfl) (hf 4 (.inr rfl)) (hl 4 (.inr rfl))) ?_ (fun _ _ h => h)
    intro x y ⟨⟨σ₁, σ₂, p₁, p₂, hq, h₁, h₂⟩, hb⟩
    have he : etaOf σ₁ = 4 := by
      rcases eta p₁ with h2 | h4
      · have hv : (σ₁.gpr .rsi).setWidth 32 = BitVec.ofNat 32 (etaOf σ₁) := by
          simp only [etaOf, BitVec.ofNat_toNat, BitVec.setWidth_eq]
        have hz : x.zf = some false := hb
        rw [h₁.2, hv, h2] at hz
        contradiction
      · exact h4
    exact ⟨h₁.1.pre, h₂.1.pre, entry_pub hq h₁.1 h₂.1,
      (congrArg BitVec.toNat h₁.1.eta).trans he,
      (congrArg BitVec.toNat h₂.1.eta).trans ((pub_eta hq).symm.trans he)⟩

/-- What `rbK` states is what the callers' contract does. -/
theorem implies : rbK.Implies (Sample.rejBoundedContract X86_64.abi 16) :=
    { pre := by sig_implies_pre [Sample.rejBoundedContract, Sample.rejBoundedSig, rbK, X86_64.abi,
        X86_64.argRegs]
      post := by
        intro s s' _ h
        sig_post [Sample.rejBoundedContract, Sample.rejBoundedSig, rbK, X86_64.abi, X86_64.argRegs]
        dsimp only [rbK] at h
        obtain ⟨hr, hp⟩ := h
        by_cases hf : (rbFold (etaOf s) [] (H (bytesAt s.mem (s.gpr .rdi) 66) 544)).length = 256
        · rw [ifT hf] at hr
          obtain ⟨hred, hpoly⟩ := hp hf
          exact ⟨fun _ => hred, .inl ⟨hr, { Spec.MlDsa.minBounds with rejBounded := 544 }, by
            show Option.map _ (Spec.MlDsa.rejBoundedPoly _ 544 _) = _
            rw [rejBounded_some _ hf, hpoly]⟩⟩
        · rw [ifF hf] at hr
          exact ⟨fun h1 => absurd (hr.symm.trans h1) (by decide),
            .inr ⟨hr, by
              show Option.map _ (Spec.MlDsa.rejBoundedPoly _ 481 _) = none
              rw [rejBounded_none _ (B := 544) (by decide) hf]; rfl⟩⟩
      pub := by
        intro s₁ s₂ _ _ h
        sig_pub [Sample.rejBoundedContract, Sample.rejBoundedSig, rbK, X86_64.abi, X86_64.argRegs] at h
        obtain ⟨hsp, hb, hdi, hsi, hdx, hcx, h8⟩ := h
        exact ⟨hdi, hsi, hdx, hcx, hsp, hb, h8⟩
      sat := by
        refine ⟨rbSat, ?_⟩
        sig_pre [Sample.rejBoundedContract, Sample.rejBoundedSig, rbK, X86_64.abi, X86_64.argRegs]
        sig_and_intros
        all_goals first
          | rfl
          | decide
          | exact Region.disjoint_of_sep (by decide)
          | exact .inl rfl }

theorem verifiedWith {first last : Nat → Prog isa} (hf : ∀ σ pos s, rbK.pre σ → LS σ pos 272 8 0 s →
      WP isa (first (etaOf σ)) s fun s' => ∃ t, LE σ pos 272 t s')
    (hd : ∀ σ pos A s, rbK.pre σ → Dn σ pos A s → WP isa (last (etaOf σ)) s (Sx σ pos A))
    (hx : (rejBoundedWith first last).allInstrs (fun i => !loadsMxcsr i) = true)
    (hct : ∀ η, η = 2 ∨ η = 4 → ∀ pos, RelCT isa (RR η fun σ => LS σ pos 272 8 0)
      (first η) fun x y => ∃ t, RR η (fun σ => LE σ pos 272 t) x y)
    (hl : ∀ η, η = 2 ∨ η = 4 → ∃ h : VG.Taint.Hint X86_64.Taint.T,
      (taint.check (X86_64.Taint.ofRegs (([.rbx, .r15, .r12, .rsp] : List Reg) ++ [])) (.seq (last η) (.block (retJ ++ epi))) h).isSome = true) :
    Verified X86_64.target (rejBoundedWith first last) (Sample.rejBoundedContract X86_64.abi 16) :=
  Verified.of_correct (correct hf hd hx) (ct hct hl) implies

/-- Whether the sampler succeeds is the same in two runs whose leaks agree, which its callers branch on. -/
theorem retPub {c : Prog isa} (hv : Verified X86_64.target c (Sample.rejBoundedContract X86_64.abi 16))
    (hc : ∀ σ, rbK.pre σ → ∃ t s', Exec isa c σ t s' ∧ abiPreserved σ s' ∧ rbK.post σ s') :
    RetPub (Sample.rejBoundedContract X86_64.abi 16) c := fun s₁ s₂ t₁ t₂ s₁' s₂' ⟨h₁, h₂, hp⟩ e₁ e₂ => by
  refine ⟨hv.2.1 s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hp e₁ e₂, ?_⟩
  have hq := implies.pub _ _ h₁ h₂ hp
  obtain ⟨_, u₁, x₁, -, r₁, -⟩ := hc s₁ (implies.pre _ h₁)
  obtain ⟨_, u₂, x₂, -, r₂, -⟩ := hc s₂ (implies.pre _ h₂)
  obtain ⟨-, rfl⟩ := Exec.det e₁ x₁
  obtain ⟨-, rfl⟩ := Exec.det e₂ x₂
  have hl := hq.2.2.2.2.2.1
  rw [← pub_eta hq] at hl
  show (s₁'.gpr .rax).setWidth 32 = (s₂'.gpr .rax).setWidth 32
  rw [r₁, r₂, ← pub_eta hq, rbFold_length_congr rfl (leak_hbOks hl (B := 544) (by decide))]

theorem verified :
    Verified X86_64.target Impl.MlDsa.X86_64.Sample.rejBoundedShort (Sample.rejBoundedContract X86_64.abi 16) :=
  verifiedWith (fun _ _ _ hp h => first_ok hp h) (fun _ _ _ _ hp h => expand_ok hp h) mx_short (fun _ hη pos => first_ct hη pos)
    fun _ hη => last_tr hη

theorem verified_ret : RetPub (Sample.rejBoundedContract X86_64.abi 16) Impl.MlDsa.X86_64.Sample.rejBoundedShort :=
  retPub verified (correct (fun _ _ _ hp h => first_ok hp h) (fun _ _ _ _ hp h => expand_ok hp h) mx_short)

end RejBoundedShort
end VG.Proof.MlDsa.X86_64.Sample
