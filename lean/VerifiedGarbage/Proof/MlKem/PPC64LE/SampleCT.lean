module

public import VerifiedGarbage.Proof.MlKem.PPC64LE.Sample
public import VerifiedGarbage.Proof.Framework.RelCT
meta import VerifiedGarbage.Proof.Framework.RelCT
import VerifiedGarbage.Proof.MlKem.Arith
meta import VerifiedGarbage.Proof.MlKem.Arith
import VerifiedGarbage.Proof.Framework.PPC64LE.RelCT
meta import VerifiedGarbage.Proof.Framework.PPC64LE.RelCT
import VerifiedGarbage.Proof.Framework.PPC64LE.Taint
meta import VerifiedGarbage.Proof.Framework.PPC64LE.Taint
import VerifiedGarbage.Proof.Framework.TaintBatch
meta import VerifiedGarbage.Proof.Framework.TaintBatch
import VerifiedGarbage.Proof.Framework.PPC64LE.Step
meta import VerifiedGarbage.Proof.Framework.PPC64LE.Step
import VerifiedGarbage.Proof.Sha3.PPC64LE.Stream.Verified
meta import VerifiedGarbage.Proof.Sha3.PPC64LE.Stream.Verified
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.SigEval
meta import VerifiedGarbage.Proof.MlKem.PPC64LE.Sample
meta import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.Framework.SigEval

/-!
# ML-KEM on PPC64LE: `vg_mlkem_sample_ntt`, constant time and `Verified`
-/

@[expose] public section

namespace VG.Proof.MlKem.PPC64LE.Sample

open VG VG.PPC64LE VG.Impl.MlKem.PPC64LE
open VG.Spec.MlKem
open VG.Spec.Sha3 (stateAt)

theorem polyAt_toPoly {m : Mem} {p : Addr} {L : List Zq} (hl : L.length = n)
    (h : ∀ k < L.length, coeffAt m p k = BitVec.ofNat 32 (L.getD k 0).val) :
    PolyIs m p (VG.Proof.MlKem.toPoly L) := by
  refine polyIs_of_coeffAt fun i hi => ?_
  rw [h i (by rw [hl]; exact hi), getElem!_eq _ hi]
  simp only [VG.Proof.MlKem.toPoly, Vector.getElem_ofFn]

/-! ## Constant time -/

/-- Two runs, from states that agree on the public data. -/
structure Two (s₁ s₂ : State) : Prop where
  hp₁ : Pre s₁
  hp₂ : Pre s₂
  sp : s₁.sp = s₂.sp
  seed : s₁.gpr .r3 = s₂.gpr .r3
  a : s₁.gpr .r4 = s₂.gpr .r4
  scr : s₁.gpr .r5 = s₂.gpr .r5
  B : B s₁ = B s₂

theorem taint_block {P : State → State → Prop} {is : List Instr} (rs : List Reg)
    (hsp : ∀ a b, P a b → a.sp = b.sp) (hP : ∀ a b, P a b → ∀ r ∈ rs, a.gpr r = b.gpr r)
    {hc : VG.Taint.Hint VG.PPC64LE.taint.T}
    (h : (VG.PPC64LE.taint.check (Taint.ofRegs rs) (.block is) hc).isSome = true) :
    RelCT isa P (.block is) fun _ _ => True :=
  RelCT.taint (A := VG.PPC64LE.taint) (Taint.ofRegs rs)
    (fun a b hab => ⟨hsp a b hab, fun r hr => hP a b hab r (Taint.mem_ofRegs.mp hr)⟩) h

theorem relct_wp {c : Prog isa} {P : State → State → Prop} {F₁ F₂ : State → Prop}
    (hct : RelCT isa P c fun _ _ => True) (hw : ∀ a b, P a b → WP isa c a F₁ ∧ WP isa c b F₂) :
    RelCT isa P c fun a b => F₁ a ∧ F₂ b :=
  (hct.wp hw).mono (fun _ _ h => h) fun _ _ h => ⟨h.2.1, h.2.2⟩

section
variable {s₁ s₂ : State} (h : Two s₁ s₂)
include h

theorem Ls_eq (t : Nat) : Ls s₁ t = Ls s₂ t := by simp only [Ls, h.B]
theorem D1_eq (t : Nat) : D1 s₁ t = D1 s₂ t := by simp only [D1, h.B]
theorem D2_eq (t : Nat) : D2 s₁ t = D2 s₂ t := by simp only [D2, h.B]

/-- A call of verified code from the same registers in both runs, with the
same regions. -/
theorem call_ct {n : String} {c : Prog isa} {k : Contract isa}
    (hv : ∀ s, k.pre s → ∃ t s', Exec isa c s t s' ∧ abiPreserved s s' ∧ k.post s s')
    (hct : ConstantTime isa k.pre k.pub c) {F : State → State → Prop} (hF : ∀ s₀ t, F s₀ t → SEnv s₀ t)
    (rd wr : State → List Region) (hrd : ∀ s₀, ∀ r ∈ rd s₀, r = ⟨SEED s₀, 34⟩)
    (hwr : ∀ s₀, ∀ r ∈ wr s₀, ∃ o n, o + n ≤ 1680 ∧ r = ⟨S s₀ + BitVec.ofNat 64 o, n⟩)
    (hpre : ∀ s₀ t, Pre s₀ → F s₀ t → k.pre (t.callEntry.withRegions (rd s₀) (wr s₀)))
    (hrd₂ : rd s₂ = rd s₁) (hwr₂ : wr s₂ = wr s₁)
    (hpub : ∀ a b, F s₁ a → F s₂ b →
      k.pub (a.callEntry.withRegions (rd s₁) (wr s₁)) (b.callEntry.withRegions (rd s₁) (wr s₁))) :
    RelCT isa (fun a b => F s₁ a ∧ F s₂ b) (.call n c) fun _ _ => True :=
  RelCT.call hv hct (rd s₁) (wr s₁) fun a b ⟨fa, fb⟩ => by
    have c₁ := call_covers h.hp₁ (hF _ _ fa) (hrd s₁) (hwr s₁)
    have c₂ := call_covers h.hp₂ (hF _ _ fb) (hrd s₂) (hwr s₂)
    have p₂ := hpre _ _ h.hp₂ fb
    rw [hrd₂, hwr₂] at c₂ p₂
    exact ⟨hpre _ _ h.hp₁ fa, p₂, hpub a b fa fb, c₁.1, c₁.2, c₂.1, c₂.2⟩

/-! ## The loop -/

omit h in
/-- A candidate accepted or not, in both runs alike. -/
theorem accept_ct {d : Reg} (hd : d = .r10 ∨ d = .r11) {P : State → State → Prop}
    (hsp : ∀ a b, P a b → a.sp = b.sp) (hz : ∀ a b, P a b → a.gpr .r12 = b.gpr .r12)
    (h4 : ∀ a b, P a b → a.gpr .r4 = b.gpr .r4) :
    RelCT isa P (accept d) fun _ _ => True := by
  refine RelCT.ite (fun a b hab => by rw [eval_zero, eval_zero, hz a b hab]) ?_ ?_
  · exact taint_block [] (fun a b hab => hsp a b hab.1) (fun _ _ _ _ hr => absurd hr List.not_mem_nil)
      (by taint_decide)
  · have h4' : ∀ a b, (P a b ∧ isa.eval (.zero .d .r12) a = some false) → ∀ r ∈ [Reg.r4], a.gpr r = b.gpr r :=
      fun a b hab r hr => by rw [List.mem_singleton] at hr; subst hr; exact h4 a b hab.1
    rcases hd with rfl | rfl
    · exact taint_block [.r4] (fun a b hab => hsp a b hab.1) h4' (by taint_decide)
    · exact taint_block [.r4] (fun a b hab => hsp a b hab.1) h4' (by taint_decide)

theorem body_ct {N t : Nat} (ht : t < N) :
    RelCT isa (fun a b => Inv N s₁ t a ∧ Inv N s₂ t b) rejBody fun a b =>
      (Inv N s₁ (t + 1) a ∧ (a.gpr .r6 != 0) = decide (t + 1 ≠ N)) ∧
      (Inv N s₂ (t + 1) b ∧ (b.gpr .r6 != 0) = decide (t + 1 ≠ N)) := by
  have hp₁ := h.hp₁
  have hp₂ := h.hp₂
  have sp : ∀ {a b : State} {L₁ L₂ : List Zq}, LS N s₁ L₁ a → LS N s₂ L₂ b → a.sp = b.sp :=
    fun l₁ l₂ => by rw [l₁.env.sp, l₂.env.sp, h.sp]
  refine relct_wp ?_ fun a b hab => ⟨body_ok hp₁ ht hab.1, body_ok hp₂ ht hab.2⟩
  refine RelCT.seq (R := fun a b => P1 N s₁ t a ∧ P1 N s₂ t b) (relct_wp ?_ fun a b hab =>
    ⟨piece1 hp₁ ht hab.1, piece1 hp₂ ht hab.2⟩) ?_
  · exact taint_block [.r3] (fun a b hab => sp hab.1.ls hab.2.ls) (fun a b hab r hr => by
      rw [List.mem_singleton] at hr; subst hr; rw [hab.1.r3, hab.2.r3, S, S, h.scr]) (by taint_decide)
  refine RelCT.seq (R := fun a b => P2 N s₁ t a ∧ P2 N s₂ t b) (relct_wp ?_ fun a b hab =>
    ⟨piece2 hp₁ hab.1, piece2 hp₂ hab.2⟩) ?_
  · refine accept_ct (.inl rfl) (fun a b hab => sp hab.1.ls hab.2.ls)
      (fun a b hab => by rw [hab.1.r12, hab.2.r12, D1_eq h, Ls_eq h]) fun a b hab => ?_
    rw [hab.1.ls.r4, hab.2.ls.r4, A, A, h.a, Ls_eq h]
  refine RelCT.seq (R := fun a b => P3 N s₁ t a ∧ P3 N s₂ t b) (relct_wp ?_ fun a b hab =>
    ⟨piece3 hp₁ hab.1, piece3 hp₂ hab.2⟩) ?_
  · exact taint_block [] (fun a b hab => sp hab.1.ls hab.2.ls) (fun _ _ _ _ hr => absurd hr List.not_mem_nil)
      (by taint_decide)
  refine RelCT.seq (R := fun a b => P4 N s₁ t a ∧ P4 N s₂ t b) (relct_wp ?_ fun a b hab =>
    ⟨piece4 hp₁ hab.1, piece4 hp₂ hab.2⟩) ?_
  · refine accept_ct (.inr rfl) (fun a b hab => sp hab.1.p2.ls hab.2.p2.ls)
      (fun a b hab => by rw [hab.1.r12, hab.2.r12, D1_eq h, D2_eq h, Ls_eq h]) fun a b hab => ?_
    rw [hab.1.p2.ls.r4, hab.2.p2.ls.r4, A, A, h.a, Ls_eq h, D1_eq h]
  · exact taint_block [] (fun a b hab => sp hab.1.ls hab.2.ls) (fun _ _ _ _ hr => absurd hr List.not_mem_nil)
      (by taint_decide)

/-- The loop of `rejBody`, from the same chunk in both runs. -/
theorem loop_ct {N : Nat} :
    RelCT isa (fun a b => ∃ t < N, Inv N s₁ t a ∧ Inv N s₂ t b) (.loop rejBody (.nonzero .d .r6)) fun a b =>
      Inv N s₁ N a ∧ Inv N s₂ N b := by
  refine RelCT.exists_ fun t₀ => ?_
  refine RelCT.mono (RelCT.loop (M := isa) (body := rejBody) (c := .nonzero .d .r6)
    (Q := fun a b => Inv N s₁ N a ∧ Inv N s₂ N b)
    (fun n a b => ∃ t, t < N ∧ n = N - t ∧ Inv N s₁ t a ∧ Inv N s₂ t b) (fun n => ?_) (N - t₀))
    (fun a b ⟨ht, hab⟩ => ⟨t₀, ht, rfl, hab⟩) (fun _ _ h => h)
  refine RelCT.mono (P := fun a b => ∃ t, t < N ∧ n = N - t ∧ Inv N s₁ t a ∧ Inv N s₂ t b)
    (RelCT.exists_ fun t => ?_) (fun _ _ hab => hab) (fun _ _ h => h)
  by_cases ht : t < N
  · by_cases hn : n = N - t
    · refine RelCT.mono (P := fun a b => Inv N s₁ t a ∧ Inv N s₂ t b) (body_ct h ht) (fun _ _ hab => hab.2.2)
        fun a b ⟨⟨i₁, z₁⟩, ⟨i₂, z₂⟩⟩ => ⟨?_, fun e => ?_, fun e => ?_⟩
      · rw [eval_nonzero, eval_nonzero, z₁, z₂]
      · have : t + 1 = N := by
          have e' : (a.gpr .r6 != 0) = false := by rw [eval_nonzero] at e; exact Option.some.inj e
          rw [z₁] at e'; simpa using e'
        rw [this] at i₁ i₂; exact ⟨i₁, i₂⟩
      · have : t + 1 ≠ N := by
          have e' : (a.gpr .r6 != 0) = true := by rw [eval_nonzero] at e; exact Option.some.inj e
          rw [z₁] at e'; simpa using e'
        exact ⟨N - (t + 1), by omega_using [ht, hn], t + 1, by omega_using [ht, this], rfl, i₁, i₂⟩
    · exact RelCT.of_false fun _ _ hab => hn hab.2.1
  · exact RelCT.of_false fun _ _ hab => ht hab.1

/-- An iteration of the fast loop, in both runs alike. -/
theorem fast_ct {N t : Nat} (ht : t + 3 ≤ N) (hl : (Ls s₁ t).length ≤ 252) :
    RelCT isa (fun a b => FE N s₁ (Ls s₁ t) t a ∧ FE N s₂ (Ls s₂ t) t b) fastBody fun a b =>
      (FE N s₁ (Ls s₁ (t + 2)) (t + 2) a ∧
        (a.gpr .r12 != 0) = decide ((Ls s₁ (t + 2)).length ≤ 252 ∧ t + 5 ≤ N)) ∧
      (FE N s₂ (Ls s₂ (t + 2)) (t + 2) b ∧
        (b.gpr .r12 != 0) = decide ((Ls s₂ (t + 2)).length ≤ 252 ∧ t + 5 ≤ N)) := by
  have hp₁ := h.hp₁
  have hp₂ := h.hp₂
  have hl₂ : (Ls s₂ t).length ≤ 252 := by rw [← Ls_eq h]; exact hl
  have sp : ∀ {a b : State} {L₁ L₂ : List Zq} {c₁ c₂ : Nat}, FE N s₁ L₁ c₁ a → FE N s₂ L₂ c₂ b → a.sp = b.sp :=
    fun f₁ f₂ => by rw [f₁.la.env.sp, f₂.la.env.sp, h.sp]
  have r4 : ∀ {a b : State} {L : List Zq → List Zq} {c₁ c₂ : Nat} (_ : L (Ls s₁ t) = L (Ls s₂ t)),
      FE N s₁ (L (Ls s₁ t)) c₁ a → FE N s₂ (L (Ls s₂ t)) c₂ b → ∀ r ∈ [Reg.r4], a.gpr r = b.gpr r :=
    fun e f₁ f₂ r hr => by
      rw [List.mem_singleton] at hr; subst hr; rw [f₁.la.r4, f₂.la.r4, A, A, h.a, e]
  refine relct_wp ?_ fun a b hab => ⟨fast_ok hp₁ ht hl hab.1, fast_ok hp₂ ht hl₂ hab.2⟩
  refine RelCT.seq (R := fun a b => G1 N s₁ t a ∧ G1 N s₂ t b) (relct_wp ?_ fun a b hab =>
    ⟨fpiece1 hp₁ ht hab.1, fpiece1 hp₂ ht hab.2⟩) ?_
  · exact taint_block [.r3] (fun a b hab => sp hab.1 hab.2) (fun a b hab r hr => by
      rw [List.mem_singleton] at hr; subst hr; rw [hab.1.r3, hab.2.r3, S, S, h.scr]) (by taint_decide)
  refine RelCT.seq (R := fun a b => G2 N s₁ t a ∧ G2 N s₂ t b) (relct_wp ?_ fun a b hab =>
    ⟨fpiece2 hp₁ hl hab.1, fpiece2 hp₂ hl₂ hab.2⟩) ?_
  · exact taint_block [.r4] (fun a b hab => sp hab.1.1 hab.2.1)
      (fun a b hab => r4 (L := id) (Ls_eq h t) hab.1.1 hab.2.1) (by taint_decide)
  refine RelCT.seq (R := fun a b => G3 N s₁ t a ∧ G3 N s₂ t b) (relct_wp ?_ fun a b hab =>
    ⟨fpiece3 hp₁ hl hab.1, fpiece3 hp₂ hl₂ hab.2⟩) ?_
  · exact taint_block [.r4] (fun a b hab => sp hab.1.1 hab.2.1)
      (fun a b hab => r4 (L := fun L => accD L (D1 s₁ t).toNat) (by rw [Ls_eq h])
        hab.1.1 (by rw [D1_eq h]; exact hab.2.1)) (by taint_decide)
  refine RelCT.seq (R := fun a b => G4 N s₁ t a ∧ G4 N s₂ t b) (relct_wp ?_ fun a b hab =>
    ⟨fpiece4 hp₁ hab.1, fpiece4 hp₂ hab.2⟩) ?_
  · exact taint_block [] (fun a b hab => sp hab.1.1 hab.2.1) (fun _ _ _ _ hr => absurd hr List.not_mem_nil)
      (by taint_decide)
  refine RelCT.seq (R := fun a b => G5 N s₁ t a ∧ G5 N s₂ t b) (relct_wp ?_ fun a b hab =>
    ⟨fpiece5 hp₁ hl hab.1, fpiece5 hp₂ hl₂ hab.2⟩) ?_
  · exact taint_block [.r4] (fun a b hab => sp hab.1.1 hab.2.1)
      (fun a b hab => r4 (L := fun _ => Ls s₁ (t + 1)) rfl hab.1.1 (by rw [Ls_eq h]; exact hab.2.1))
      (by taint_decide)
  refine RelCT.seq (R := fun a b => FE N s₁ (Ls s₁ (t + 2)) t a ∧ FE N s₂ (Ls s₂ (t + 2)) t b)
    (relct_wp ?_ fun a b hab => ⟨fpiece6 hp₁ hl hab.1, fpiece6 hp₂ hl₂ hab.2⟩) ?_
  · exact taint_block [.r4] (fun a b hab => sp hab.1.1 hab.2.1)
      (fun a b hab => r4 (L := fun _ => accD (Ls s₁ (t + 1)) (D1 s₁ (t + 1)).toNat) rfl hab.1.1
        (by rw [Ls_eq h, D1_eq h]; exact hab.2.1)) (by taint_decide)
  · exact taint_block [] (fun a b hab => sp hab.1 hab.2) (fun _ _ _ _ hr => absurd hr List.not_mem_nil)
      (by taint_decide)

/-- The fast loop, leaving both runs at the same chunk. -/
theorem fastLoop_ct {N : Nat} (h0 : 3 ≤ N) :
    RelCT isa (fun a b => FE N s₁ (Ls s₁ 0) 0 a ∧ FE N s₂ (Ls s₂ 0) 0 b) (.loop fastBody (.nonzero .d .r12))
      fun a b => ∃ t < N, FE N s₁ (Ls s₁ t) t a ∧ FE N s₂ (Ls s₂ t) t b := by
  refine RelCT.mono (RelCT.loop (M := isa) (body := fastBody) (c := .nonzero .d .r12)
    (Q := fun a b => ∃ t < N, FE N s₁ (Ls s₁ t) t a ∧ FE N s₂ (Ls s₂ t) t b)
    (fun n a b => ∃ t, n = N - t ∧ t + 3 ≤ N ∧ (Ls s₁ t).length ≤ 252 ∧
      FE N s₁ (Ls s₁ t) t a ∧ FE N s₂ (Ls s₂ t) t b)
    (fun n => ?_) N)
    (fun a b hab => ⟨0, rfl, h0, by simp [Ls, sampleAfter], hab⟩) (fun _ _ h => h)
  refine RelCT.exists_ fun t => ?_
  by_cases hc : n = N - t ∧ t + 3 ≤ N ∧ (Ls s₁ t).length ≤ 252
  · refine RelCT.mono (P := fun a b => FE N s₁ (Ls s₁ t) t a ∧ FE N s₂ (Ls s₂ t) t b) (fast_ct h hc.2.1 hc.2.2)
      (fun _ _ hab => hab.2.2.2) fun a b ⟨⟨i₁, z₁⟩, ⟨i₂, z₂⟩⟩ => ⟨?_, fun e => ?_, fun e => ?_⟩
    · rw [eval_nonzero, eval_nonzero, z₁, z₂, Ls_eq h]
    · exact ⟨t + 2, by omega_using [hc.2.1], i₁, i₂⟩
    · have : (Ls s₁ (t + 2)).length ≤ 252 ∧ t + 5 ≤ N := by
        have e' : (a.gpr .r12 != 0) = true := by rw [eval_nonzero] at e; exact Option.some.inj e
        rw [z₁] at e'; simpa using e'
      exact ⟨N - (t + 2), by omega_using [hc.1, hc.2.1], t + 2, rfl, by omega_using [this.2], this.1, i₁, i₂⟩
  · exact RelCT.of_false fun _ _ hab => hc ⟨hab.1, hab.2.1, hab.2.2.1⟩

/-- After the fast loop, in both runs. -/
theorem fastEnd_ct {N : Nat} :
    RelCT isa (fun a b => ∃ t < N, FE N s₁ (Ls s₁ t) t a ∧ FE N s₂ (Ls s₂ t) t b) (.block fastEnd)
      fun a b => ∃ t < N, Inv N s₁ t a ∧ Inv N s₂ t b := by
  refine RelCT.exists_ fun t => ?_
  by_cases ht : t < N
  · refine RelCT.mono (P := fun a b => FE N s₁ (Ls s₁ t) t a ∧ FE N s₂ (Ls s₂ t) t b)
      (relct_wp (taint_block [] (fun a b hab => by rw [hab.1.la.env.sp, hab.2.la.env.sp, h.sp])
        (fun _ _ _ _ hr => absurd hr List.not_mem_nil) (by taint_decide))
        fun a b hab => ⟨fastEnd_ok h.hp₁ hab.1, fastEnd_ok h.hp₂ hab.2⟩)
      (fun _ _ hab => hab.2) fun a b hab => ⟨t, ht, hab⟩
  · exact RelCT.of_false fun _ _ hab => ht hab.1

end

/-! ## The sponge -/

/-- `absorb`'s arguments. -/
abbrev FA (s₀ t : State) : Prop := SEnv s₀ t ∧ t.gpr .r3 = S s₀ ∧ t.gpr .r4 = BitVec.ofNat 64 168 ∧
  t.gpr .r5 = BitVec.ofNat 64 0 ∧ t.gpr .r6 = SEED s₀ ∧ t.gpr .r7 = BitVec.ofNat 64 34 ∧
  t.gpr .r8 = S s₀ + BitVec.ofNat 64 200

/-- `pad`'s arguments. -/
abbrev FP (s₀ t : State) : Prop := SEnv s₀ t ∧ t.gpr .r3 = S s₀ ∧ t.gpr .r4 = BitVec.ofNat 64 168 ∧
  t.gpr .r5 = BitVec.ofNat 64 34 ∧ t.gpr .r6 = BitVec.ofNat 64 0x1f ∧ t.gpr .r7 = S s₀ + BitVec.ofNat 64 200

/-- `squeeze`'s arguments. -/
abbrev FS (len : Nat) (s₀ t : State) : Prop := SEnv s₀ t ∧ t.gpr .r3 = S s₀ ∧ t.gpr .r4 = BitVec.ofNat 64 168 ∧
  t.gpr .r5 = BitVec.ofNat 64 0 ∧ t.gpr .r6 = S s₀ + BitVec.ofNat 64 840 ∧ t.gpr .r7 = BitVec.ofNat 64 len ∧
  t.gpr .r8 = S s₀ + BitVec.ofNat 64 200

section
variable {s₁ s₂ : State} (h : Two s₁ s₂)
include h

theorem env_sp {a b : State} (ha : SEnv s₁ a) (hb : SEnv s₂ b) : a.sp = b.sp := by
  rw [ha.sp, hb.sp, h.sp]

theorem absorbPhase_ct :
    RelCT isa (fun a b => (SEnv s₁ a ∧ stateAt a.mem (S s₁) = Spec.Sha3.zero) ∧
      (SEnv s₂ b ∧ stateAt b.mem (S s₂) = Spec.Sha3.zero))
      (.seq (.block absorbSeedArgs) (.call "vg_keccak_absorb_scratch" Impl.Sha3.PPC64LE.Stream.absorb))
      fun _ _ => True := by
  have hw : ∀ s₀ s, Pre s₀ → SEnv s₀ s → WP isa (.block absorbSeedArgs) s (FA s₀) := fun s₀ s hp hs =>
    WP.mono (absorbArgs_ok hp hs) fun _ ⟨ht, _, g3, g4, g5, g6, g7, g8⟩ => ⟨ht, g3, g4, g5, g6, g7, g8⟩
  refine RelCT.seq (R := fun a b => FA s₁ a ∧ FA s₂ b) (relct_wp ?_ fun a b hab =>
    ⟨hw _ _ h.hp₁ hab.1.1, hw _ _ h.hp₂ hab.2.1⟩) ?_
  · exact taint_block [] (fun a b hab => env_sp h hab.1.1 hab.2.1) (fun _ _ _ _ hr => absurd hr List.not_mem_nil)
      (by taint_decide)
  refine call_ct h Proof.Sha3.PPC64LE.Stream.absorb_correct Proof.Sha3.PPC64LE.Stream.absorb_ct
    (F := FA) (fun _ _ hf => hf.1) (fun s₀ => [⟨SEED s₀, 34⟩])
    (fun s₀ => [⟨S s₀, 200⟩, ⟨S s₀ + BitVec.ofNat 64 200, 640⟩])
    (fun _ r hr => by rw [List.mem_singleton] at hr; exact hr) (fun _ r hr => wrS hr)
    (fun _ _ hp ⟨ht, g3, g4, g5, g6, g7, g8⟩ => absorb_pre hp ht g3 g4 g5 g6 g7 g8)
    (by simp only [SEED, h.seed]) (by simp only [S, h.scr]) fun a b ⟨ea, a3, a4, a5, a6, a7, a8⟩ ⟨eb, b3, b4, b5, b6, b7, b8⟩ => ?_
  simp only [Proof.Sha3.absorbPPC64LE, gpr_ce _ _ _ (by decide : Reg.r3 ∉ linkRegs),
    gpr_ce _ _ _ (by decide : Reg.r4 ∉ linkRegs), gpr_ce _ _ _ (by decide : Reg.r5 ∉ linkRegs),
    gpr_ce _ _ _ (by decide : Reg.r6 ∉ linkRegs), gpr_ce _ _ _ (by decide : Reg.r7 ∉ linkRegs),
    gpr_ce _ _ _ (by decide : Reg.r8 ∉ linkRegs), State.withRegions_sp, State.callEntry_sp,
    a3, a4, a5, a6, a7, a8, b3, b4, b5, b6, b7, b8, S, SEED, h.scr, h.seed, env_sp h ea eb, and_self]

theorem padPhase_ct :
    RelCT isa (fun a b => (SEnv s₁ a ∧ Spec.Sha3.Repr a.mem (S s₁) 168 (B s₁) ∧ (a.gpr .r3).toNat = 34) ∧
      (SEnv s₂ b ∧ Spec.Sha3.Repr b.mem (S s₂) 168 (B s₂) ∧ (b.gpr .r3).toNat = 34))
      (.seq (.block padArgs) (.call "vg_keccak_pad_scratch" Impl.Sha3.PPC64LE.Stream.pad)) fun _ _ => True := by
  have hw : ∀ s₀ s, Pre s₀ → SEnv s₀ s → (s.gpr .r3).toNat = 34 → WP isa (.block padArgs) s (FP s₀) :=
    fun s₀ s hp hs h3 => WP.mono (padArgs_ok hp hs h3) fun _ ⟨ht, _, g3, g4, g5, g6, g7⟩ => ⟨ht, g3, g4, g5, g6, g7⟩
  refine RelCT.seq (R := fun a b => FP s₁ a ∧ FP s₂ b) (relct_wp ?_ fun a b hab =>
    ⟨hw _ _ h.hp₁ hab.1.1 hab.1.2.2, hw _ _ h.hp₂ hab.2.1 hab.2.2.2⟩) ?_
  · exact taint_block [] (fun a b hab => env_sp h hab.1.1 hab.2.1) (fun _ _ _ _ hr => absurd hr List.not_mem_nil)
      (by taint_decide)
  refine call_ct h Proof.Sha3.PPC64LE.Stream.pad_correct Proof.Sha3.PPC64LE.Stream.pad_ct
    (F := FP) (fun _ _ hf => hf.1) (fun _ => []) (fun s₀ => [⟨S s₀, 200⟩, ⟨S s₀ + BitVec.ofNat 64 200, 640⟩])
    (fun _ r hr => absurd hr List.not_mem_nil) (fun _ r hr => wrS hr)
    (fun _ _ hp ⟨ht, g3, g4, g5, _, g7⟩ => pad_pre hp ht g3 g4 g5 g7)
    rfl (by simp only [S, h.scr]) fun a b ⟨ea, a3, a4, a5, a6, a7⟩ ⟨eb, b3, b4, b5, b6, b7⟩ => ?_
  simp only [Proof.Sha3.padPPC64LE, gpr_ce _ _ _ (by decide : Reg.r3 ∉ linkRegs),
    gpr_ce _ _ _ (by decide : Reg.r4 ∉ linkRegs), gpr_ce _ _ _ (by decide : Reg.r5 ∉ linkRegs),
    gpr_ce _ _ _ (by decide : Reg.r7 ∉ linkRegs), State.withRegions_sp, State.callEntry_sp,
    a3, a4, a5, a7, b3, b4, b5, b7, S, h.scr, env_sp h ea eb, and_self]

theorem squeezePhase_ct {len : Nat} (hl' : len = 504 ∨ len = 840) :
    RelCT isa (fun a b =>
      (SEnv s₁ a ∧ stateAt a.mem (S s₁) = VG.Proof.MlKem.padded 168 Spec.Sha3.shakeSuffix (B s₁)) ∧
      (SEnv s₂ b ∧ stateAt b.mem (S s₂) = VG.Proof.MlKem.padded 168 Spec.Sha3.shakeSuffix (B s₂)))
      (.seq (.block (squeezeArgs len)) (.call "vg_keccak_squeeze_scratch" Impl.Sha3.PPC64LE.Stream.squeeze))
      fun _ _ => True := by
  have hl : len ≤ 840 := by omega_using [hl']
  have hw : ∀ s₀ s, Pre s₀ → SEnv s₀ s → WP isa (.block (squeezeArgs len)) s (FS len s₀) := fun s₀ s hp hs =>
    WP.mono (squeezeArgs_ok hp hl hs) fun _ ⟨ht, _, g3, g4, g5, g6, g7, g8⟩ => ⟨ht, g3, g4, g5, g6, g7, g8⟩
  refine RelCT.seq (R := fun a b => FS len s₁ a ∧ FS len s₂ b) (relct_wp ?_ fun a b hab =>
    ⟨hw _ _ h.hp₁ hab.1.1, hw _ _ h.hp₂ hab.2.1⟩) ?_
  · rcases hl' with rfl | rfl <;>
      exact taint_block [] (fun a b hab => env_sp h hab.1.1 hab.2.1) (fun _ _ _ _ hr => absurd hr List.not_mem_nil)
        (by taint_decide)
  refine call_ct h Proof.Sha3.PPC64LE.Stream.squeeze_correct Proof.Sha3.PPC64LE.Stream.squeeze_ct
    (F := FS len) (fun _ _ hf => hf.1) (fun _ => [])
    (fun s₀ => [⟨S s₀, 200⟩, ⟨S s₀ + BitVec.ofNat 64 840, len⟩, ⟨S s₀ + BitVec.ofNat 64 200, 640⟩])
    (fun _ r hr => absurd hr List.not_mem_nil) (fun _ r hr => wrSq hl hr)
    (fun _ _ hp ⟨ht, g3, g4, g5, g6, g7, g8⟩ => squeeze_pre hp hl ht g3 g4 g5 g6 g7 g8)
    rfl (by simp only [S, h.scr]) fun a b ⟨ea, a3, a4, a5, a6, a7, a8⟩ ⟨eb, b3, b4, b5, b6, b7, b8⟩ => ?_
  simp only [Proof.Sha3.squeezePPC64LE, gpr_ce _ _ _ (by decide : Reg.r3 ∉ linkRegs),
    gpr_ce _ _ _ (by decide : Reg.r4 ∉ linkRegs), gpr_ce _ _ _ (by decide : Reg.r5 ∉ linkRegs),
    gpr_ce _ _ _ (by decide : Reg.r6 ∉ linkRegs), gpr_ce _ _ _ (by decide : Reg.r7 ∉ linkRegs),
    gpr_ce _ _ _ (by decide : Reg.r8 ∉ linkRegs), State.withRegions_sp, State.callEntry_sp,
    a3, a4, a5, a6, a7, a8, b3, b4, b5, b6, b7, b8, S, h.scr, env_sp h ea eb, and_self]

/-! ## The whole function -/

/-- What holds after each phase, in one run. -/
abbrev E1 (s₀ s : State) : Prop := SEnv s₀ s ∧ stateAt s.mem (S s₀) = Spec.Sha3.zero
abbrev E2 (s₀ s : State) : Prop := SEnv s₀ s ∧ Spec.Sha3.Repr s.mem (S s₀) 168 (B s₀) ∧ (s.gpr .r3).toNat = 34
abbrev E3 (s₀ s : State) : Prop :=
  SEnv s₀ s ∧ stateAt s.mem (S s₀) = VG.Proof.MlKem.padded 168 Spec.Sha3.shakeSuffix (B s₀)
abbrev E4 (len : Nat) (s₀ s : State) : Prop :=
  SEnv s₀ s ∧ Spec.Sha3.bytesAt s.mem (S s₀ + BitVec.ofNat 64 840) len = xof (B s₀) len

/-- The loops over `N` chunks, in both runs. -/
theorem loops_ct {N : Nat} (hN' : N = 168 ∨ N = 280) :
    RelCT isa (fun a b => E4 (3 * N) s₁ a ∧ E4 (3 * N) s₂ b) (sampleLoops N)
      fun a b => Inv N s₁ N a ∧ Inv N s₂ N b := by
  have hN : N ≤ 280 := by omega_using [hN']
  refine RelCT.seq (R := fun a b => FE N s₁ (Ls s₁ 0) 0 a ∧ FE N s₂ (Ls s₂ 0) 0 b) (relct_wp ?_ fun a b hab =>
    ⟨init_ok h.hp₁ hN hab.1.1 hab.1.2, init_ok h.hp₂ hN hab.2.1 hab.2.2⟩)
    (RelCT.seq (fastLoop_ct h (by omega_using [hN'])) (RelCT.seq (fastEnd_ct h) (loop_ct h)))
  rcases hN' with rfl | rfl <;>
    exact taint_block [] (fun a b hab => env_sp h hab.1.1 hab.2.1) (fun _ _ _ _ hr => absurd hr List.not_mem_nil)
      (by taint_decide)

/-- A try with `N` chunks, in both runs. -/
theorem try_ct {N : Nat} (hN' : N = 168 ∨ N = 280) :
    RelCT isa (fun a b => SEnv s₁ a ∧ SEnv s₂ b) (sampleTry N) fun a b => Inv N s₁ N a ∧ Inv N s₂ N b := by
  have hp₁ := h.hp₁
  have hp₂ := h.hp₂
  have hN : N ≤ 280 := by omega_using [hN']
  refine RelCT.seq (R := fun a b => E1 s₁ a ∧ E1 s₂ b) (relct_wp ?_ fun a b hab =>
    ⟨zero_ok hp₁ hab.1, zero_ok hp₂ hab.2⟩) ?_
  · exact taint_block [.r31] (fun a b hab => env_sp h hab.1 hab.2) (fun a b hab r hr => by
      rw [List.mem_singleton] at hr; subst hr; rw [hab.1.r31, hab.2.r31, S, S, h.scr]) (by taint_decide)
  refine RelCT.seq (R := fun a b => E2 s₁ a ∧ E2 s₂ b) (relct_wp (absorbPhase_ct h) fun a b hab =>
    ⟨absorb_phase hp₁ hab.1.1 hab.1.2, absorb_phase hp₂ hab.2.1 hab.2.2⟩) ?_
  refine RelCT.seq (R := fun a b => E3 s₁ a ∧ E3 s₂ b) (relct_wp (padPhase_ct h) fun a b hab =>
    ⟨pad_phase hp₁ hab.1.1 hab.1.2.1 hab.1.2.2, pad_phase hp₂ hab.2.1 hab.2.2.1 hab.2.2.2⟩) ?_
  refine RelCT.seq (R := fun a b => E4 (3 * N) s₁ a ∧ E4 (3 * N) s₂ b)
    (relct_wp (squeezePhase_ct h (by omega_using [hN'])) fun a b hab =>
      ⟨squeeze_phase hp₁ (by omega_using [hN']) hab.1.1 hab.1.2,
        squeeze_phase hp₂ (by omega_using [hN']) hab.2.1 hab.2.2⟩) ?_
  exact loops_ct h hN'

/-- The save of our caller's registers, in both runs. -/
theorem save_ct : RelCT isa (fun a b => a = s₁ ∧ b = s₂) (.block sampleSave) fun _ _ => True :=
  taint_block [.r5] (fun a b hab => by rw [hab.1, hab.2]; exact h.sp) (fun a b hab r hr => by
    rw [List.mem_singleton] at hr; subst hr; rw [hab.1, hab.2]; exact h.scr) (by taint_decide)

/-- After the first try, in both runs. -/
theorem rest_ct :
    RelCT isa (fun a b => Inv 168 s₁ 168 a ∧ Inv 168 s₂ 168 b) sampleRest fun _ _ => True := by
  have hp₁ := h.hp₁
  have hp₂ := h.hp₂
  -- The test, alike in both runs: their samples agree.
  refine RelCT.seq (R := fun (a b : State) =>
      (Inv 168 s₁ 168 a ∧ (a.gpr .r0 == 0) = decide ((Ls s₁ 168).length ≠ 256)) ∧
      (Inv 168 s₂ 168 b ∧ (b.gpr .r0 == 0) = decide ((Ls s₂ 168).length ≠ 256)))
    (relct_wp ?_ fun a b hab => ⟨test_ok hp₁ hab.1, test_ok hp₂ hab.2⟩) ?_
  · exact taint_block [] (fun a b hab => env_sp h hab.1.ls.env hab.2.ls.env)
      (fun _ _ _ _ hr => absurd hr List.not_mem_nil) (by taint_decide)
  refine RelCT.seq (R := fun a b => SEnv s₁ a ∧ SEnv s₂ b) ?_ ?_
  · refine RelCT.ite (fun a b hab => by rw [eval_zero, eval_zero, hab.1.2, hab.2.2, Ls_eq h]) ?_ ?_
    · exact RelCT.mono (P := fun a b => SEnv s₁ a ∧ SEnv s₂ b)
        (Q := fun a b => Inv 280 s₁ 280 a ∧ Inv 280 s₂ 280 b) (try_ct h (.inr rfl))
        (fun a b hab => ⟨hab.1.1.1.ls.env, hab.1.2.1.ls.env⟩) fun a b hab => ⟨hab.1.ls.env, hab.2.ls.env⟩
    · exact relct_wp (taint_block [] (fun a b hab => env_sp h hab.1.1.1.ls.env hab.1.2.1.ls.env)
          (fun _ _ _ _ hr => absurd hr List.not_mem_nil) (by taint_decide))
        fun a b hab => ⟨WP.block_nil hab.1.1.1.ls.env, WP.block_nil hab.1.2.1.ls.env⟩
  exact taint_block [.r31] (fun a b hab => env_sp h hab.1 hab.2) (fun a b hab r hr => by
    rw [List.mem_singleton] at hr; subst hr; rw [hab.1.r31, hab.2.r31, S, S, h.scr])
    (by taint_decide)

theorem all_ct : RelCT isa (fun a b => a = s₁ ∧ b = s₂) sampleNTT fun _ _ => True :=
  RelCT.seq (R := fun a b => SEnv s₁ a ∧ SEnv s₂ b) (relct_wp (save_ct h) fun a b hab =>
    ⟨by rw [hab.1]; exact save_env h.hp₁, by rw [hab.2]; exact save_env h.hp₂⟩)
  (RelCT.seq (R := fun a b => Inv 168 s₁ 168 a ∧ Inv 168 s₂ 168 b) (try_ct h (.inl rfl)) (rest_ct h))

theorem from_ct (hf₁ : PreFrom s₁) (hf₂ : PreFrom s₂) :
    RelCT isa (fun a b => a = s₁ ∧ b = s₂) sampleFrom fun _ _ => True :=
  RelCT.seq (R := fun a b => E4 (3 * 168) s₁ a ∧ E4 (3 * 168) s₂ b) (relct_wp (save_ct h) fun a b hab =>
    ⟨by rw [hab.1]; exact save_from hf₁, by rw [hab.2]; exact save_from hf₂⟩)
  (RelCT.seq (R := fun a b => Inv 168 s₁ 168 a ∧ Inv 168 s₂ 168 b) (loops_ct h (.inl rfl)) (rest_ct h))

end

end VG.Proof.MlKem.PPC64LE.Sample
