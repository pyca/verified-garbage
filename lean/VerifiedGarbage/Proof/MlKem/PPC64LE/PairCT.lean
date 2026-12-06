module

public import VerifiedGarbage.Proof.MlKem.PPC64LE.Pair
public import VerifiedGarbage.Proof.Framework.RelCT
meta import VerifiedGarbage.Proof.Framework.RelCT
import VerifiedGarbage.Proof.MlKem.PPC64LE.SampleCT
meta import VerifiedGarbage.Proof.MlKem.PPC64LE.SampleCT
import VerifiedGarbage.Proof.MlKem.PPC64LE.HashCT
meta import VerifiedGarbage.Proof.MlKem.PPC64LE.HashCT
import VerifiedGarbage.Proof.Framework.PPC64LE.RelCT
meta import VerifiedGarbage.Proof.Framework.PPC64LE.RelCT
import VerifiedGarbage.Proof.Framework.PPC64LE.Taint
meta import VerifiedGarbage.Proof.Framework.PPC64LE.Taint
import VerifiedGarbage.Proof.Framework.TaintBatch
meta import VerifiedGarbage.Proof.Framework.TaintBatch
import VerifiedGarbage.Proof.Framework.PPC64LE.Step
meta import VerifiedGarbage.Proof.Framework.PPC64LE.Step
import VerifiedGarbage.Proof.Framework.Covers
meta import VerifiedGarbage.Proof.Framework.Covers
meta import VerifiedGarbage.Proof.MlKem.PPC64LE.Pair

/-!
# ML-KEM on PPC64LE: `vg_mlkem_sample_ntt_x2`, constant time

Two runs from states that agree on the pointers and the seeds run alike:
every block's addresses are the pointers (`taint_block`), the loop runs
`nb` times in both, and each call's arguments agree, the seeds of the
sampler by the correctness proof's invariants (`XInv`, `F1`, `F3`), for any
sampler that is constant time with those arguments public (`FromCT`).
-/

@[expose] public section

namespace VG.Proof.MlKem.PPC64LE.Pair

open VG VG.PPC64LE VG.Impl.MlKem.PPC64LE VG.Impl.MlKem.PPC64LE.Pair
open VG.Spec.MlKem
open VG.Proof.MlKem.PPC64LE.Sample (gpr_ce taint_block relct_wp)

/-- `taint_block`, with the check's hint found for each shape of the streams. -/
theorem taint_block' {P : State → State → Prop} {is : List Instr} (rs : List Reg)
    (hsp : ∀ a b, P a b → a.sp = b.sp) (hP : ∀ a b, P a b → ∀ r ∈ rs, a.gpr r = b.gpr r)
    (h : ∃ hc, (VG.PPC64LE.taint.check (Taint.ofRegs rs) (.block is) hc).isSome = true) :
    RelCT isa P (.block is) fun _ _ => True :=
  let ⟨_, h⟩ := h
  taint_block rs hsp hP h

theorem kFrom_ct : ConstantTime isa kFrom.pre kFrom.pub sampleFrom :=
  fun s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ ⟨⟨hsp, hr⟩, hb⟩ e₁ e₂ =>
    (Sample.from_ct ⟨h₁.pre, h₂.pre, hsp, hr .r3 (by simp), hr .r4 (by simp), hr .r5 (by simp), hb⟩ h₁ h₂
      s₁ s₂ t₁ t₂ s₁' s₂' ⟨rfl, rfl⟩ e₁ e₂).1

/-- What the constant time of the function needs of the sampler `F`: its
own, and that its public data are the arguments and what `pb` says of the
seeds (`Eq`: the seeds; `fun _ _ => True`: nothing of them). -/
structure FromCT {wd : Bool} (F : FromFn wd) (pb : List Byte → List Byte → Prop) : Prop where
  ct : ConstantTime isa F.k.pre F.k.pub F.code
  pub : ∀ a b, regsEq [.r3, .r4, .r5] a b → pb (FB wd a) (FB wd b) → F.k.pub a b

theorem mlkemFrom_ct : FromCT mlkemFrom Eq := ⟨kFrom_ct, fun _ _ hr hb => ⟨hr, hb⟩⟩

/-- Two runs, from states that agree on the public data, with `pb` of
their seeds. -/
structure Two (wd : Bool) (pb : List Byte → List Byte → Prop) (s₁ s₂ : State) : Prop where
  hp₁ : Pre wd s₁
  hp₂ : Pre wd s₂
  sp : s₁.sp = s₂.sp
  rho : s₁.gpr .r3 = s₂.gpr .r3
  o0 : s₁.gpr .r4 = s₂.gpr .r4
  o1 : s₁.gpr .r5 = s₂.gpr .r5
  scr : s₁.gpr .r6 = s₂.gpr .r6
  B0 : pb (B wd s₁ 0) (B wd s₂ 0)
  B1 : pb (B wd s₁ 1) (B wd s₂ 1)

section
variable {wd : Bool} {pb : List Byte → List Byte → Prop} {s₁ s₂ : State} (h : Two wd pb s₁ s₂)
include h

theorem env_sp {a b : State} (ha : Env wd s₁ a) (hb : Env wd s₂ b) : a.sp = b.sp := by
  rw [ha.sp, hb.sp, h.sp]

theorem r31_eq {a b : State} (ha : Env wd s₁ a) (hb : Env wd s₂ b) : a.gpr .r31 = b.gpr .r31 := by
  rw [ha.r31, hb.r31, S, S, h.scr]

/-- Saving, the lanes' values, the seeds and the states, in both runs. -/
theorem enter_ct :
    RelCT isa (fun a b => a = s₁ ∧ b = s₂) (.block (save wd ++ (setup wd ++ (seeds wd ++ states wd)))) fun _ _ => True :=
  taint_block' [.r3, .r6] (fun a b hab => by rw [hab.1, hab.2]; exact h.sp) (fun a b hab r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · rw [hab.1, hab.2]; exact h.rho
    · rw [hab.1, hab.2]; exact h.scr) (by cases wd <;> exact ⟨_, by taint_decide⟩)

/-- After the permutation's arguments. -/
def A1 (wd : Bool) (s₀ : State) (k : Nat) (t : State) : Prop :=
  Env wd s₀ t ∧ t.gpr .r3 = S s₀ + BitVec.ofNat 64 4096 ∧ t.gpr .r4 = S s₀ + BitVec.ofNat 64 4496 ∧
    t.gpr .r29 = S s₀ + BitVec.ofNat 64 (840 + rate wd * k)

/-- After the permutation. -/
def A2 (wd : Bool) (s₀ : State) (k : Nat) (t : State) : Prop :=
  Env wd s₀ t ∧ t.gpr .r29 = S s₀ + BitVec.ofNat 64 (840 + rate wd * k)

/-- The permutation, from the same arguments in both runs. -/
theorem x2_ct {k : Nat} :
    RelCT isa (fun a b => A1 wd s₁ k a ∧ A1 wd s₂ k b) (.call Impl.Sha3.PPC64LE.X2.name Impl.Sha3.PPC64LE.X2.code)
      fun _ _ => True := by
  have eS : S s₂ = S s₁ := h.scr.symm
  refine RelCT.call Proof.Sha3.PPC64LE.X2.code_ok Proof.Sha3.PPC64LE.X2.code_ct []
    [⟨S s₁ + BitVec.ofNat 64 4096, 400⟩, ⟨S s₁ + BitVec.ofNat 64 4496, 128⟩] fun a b ⟨fa, fb⟩ => ?_
  have pb := x2_pre h.hp₂ fb.2.1 fb.2.2.1
  have cb := covers_of h.hp₂ fb.1 (rd := []) (fun _ hr => absurd hr List.not_mem_nil) x2_wr
  rw [eS] at pb cb
  have ca := covers_of h.hp₁ fa.1 (rd := []) (fun _ hr => absurd hr List.not_mem_nil) x2_wr
  refine ⟨x2_pre h.hp₁ fa.2.1 fa.2.2.1, pb, ⟨?_, ?_, ?_⟩, ca.1, ca.2, cb.1, cb.2⟩
  · rw [gpr_ce a _ _ (by decide), gpr_ce b _ _ (by decide), fa.2.1, fb.2.1, eS]
  · rw [gpr_ce a _ _ (by decide), gpr_ce b _ _ (by decide), fa.2.2.1, fb.2.2.1, eS]
  · simp only [State.withRegions_sp, State.callEntry_sp]; exact env_sp h fa.1 fb.1

/-- A permutation and a block of each stream, in both runs. -/
theorem body_ct {nb k : Nat} (hnb : 840 + rate wd * nb ≤ 2048) (hk : k < nb) :
    RelCT isa (fun a b => XInv wd s₁ nb k a ∧ XInv wd s₂ nb k b) (xofBody wd) fun a b =>
      (XInv wd s₁ nb (k + 1) a ∧ (a.gpr .r30 != 0) = decide (k + 1 ≠ nb)) ∧
      (XInv wd s₂ nb (k + 1) b ∧ (b.gpr .r30 != 0) = decide (k + 1 ≠ nb)) := by
  have hp₁ := h.hp₁
  have hp₂ := h.hp₂
  have a1 : ∀ {s₀ t : State}, Pre wd s₀ → XInv wd s₀ nb k t →
      WP isa (.block [.addi .r3 .r31 oSt, .addi .r4 .r31 oX2]) t (A1 wd s₀ k) := fun hp hx =>
    WP.mono (args_ok hp hx.env) fun _ ⟨e, _, g3, g4, g29, _⟩ => ⟨e, g3, g4, g29.trans hx.r29⟩
  have a2 : ∀ {s₀ t : State}, Pre wd s₀ → A1 wd s₀ k t →
      WP isa (.call Impl.Sha3.PPC64LE.X2.name Impl.Sha3.PPC64LE.X2.code) t (A2 wd s₀ k) := fun hp ha =>
    WP.mono (x2_call hp ha.1 ha.2.1 ha.2.2.1) fun _ ⟨e, _, hcs, _⟩ => ⟨e, (hcs _ (by decide)).trans ha.2.2.2⟩
  refine relct_wp ?_ fun a b hab => ⟨body_ok hp₁ hnb hk hab.1, body_ok hp₂ hnb hk hab.2⟩
  refine RelCT.seq (R := fun a b => A1 wd s₁ k a ∧ A1 wd s₂ k b) (relct_wp ?_ fun a b hab =>
    ⟨a1 hp₁ hab.1, a1 hp₂ hab.2⟩) ?_
  · exact taint_block' [.r31] (fun a b hab => env_sp h hab.1.env hab.2.env) (fun a b hab r hr => by
      rw [List.mem_singleton] at hr; subst hr; exact r31_eq h hab.1.env hab.2.env) (by cases wd <;> exact ⟨_, by taint_decide⟩)
  refine RelCT.seq (R := fun a b => A2 wd s₁ k a ∧ A2 wd s₂ k b) (relct_wp (x2_ct h) fun a b hab =>
    ⟨a2 hp₁ hab.1, a2 hp₂ hab.2⟩) ?_
  exact taint_block' [.r31, .r29] (fun a b hab => env_sp h hab.1.1 hab.2.1) (fun a b hab r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact r31_eq h hab.1.1 hab.2.1
    · rw [hab.1.2, hab.2.2, S, S, h.scr]) (by cases wd <;> exact ⟨_, by taint_decide⟩)

/-- The `nb` blocks of each stream, in both runs. -/
theorem xof_ct {nb : Nat} (hnb0 : 0 < nb) (hnb : 840 + rate wd * nb ≤ 2048) :
    RelCT isa (fun a b => Entered wd s₁ a ∧ Entered wd s₂ b) (xofN wd nb) fun a b =>
      XInv wd s₁ nb nb a ∧ XInv wd s₂ nb nb b := by
  refine RelCT.seq (R := fun a b => XInv wd s₁ nb 0 a ∧ XInv wd s₂ nb 0 b) (relct_wp (relct_noMem (by rfl))
    fun a b hab => ⟨xinit_ok hnb hab.1, xinit_ok hnb hab.2⟩) ?_
  refine RelCT.mono (RelCT.loop (M := isa) (body := xofBody wd) (c := .nonzero .d .r30)
    (Q := fun a b => XInv wd s₁ nb nb a ∧ XInv wd s₂ nb nb b)
    (fun n a b => ∃ t, t < nb ∧ n = nb - t ∧ XInv wd s₁ nb t a ∧ XInv wd s₂ nb t b) (fun n => ?_) nb)
    (fun a b hab => ⟨0, hnb0, rfl, hab⟩) (fun _ _ h => h)
  refine RelCT.mono (P := fun a b => ∃ t, t < nb ∧ n = nb - t ∧ XInv wd s₁ nb t a ∧ XInv wd s₂ nb t b)
    (RelCT.exists_ fun t => ?_) (fun _ _ hab => hab) (fun _ _ h => h)
  by_cases ht : t < nb
  · by_cases hn : n = nb - t
    · refine RelCT.mono (P := fun a b => XInv wd s₁ nb t a ∧ XInv wd s₂ nb t b) (body_ct h hnb ht) (fun _ _ hab => hab.2.2)
        fun a b ⟨⟨i₁, z₁⟩, ⟨i₂, z₂⟩⟩ => ⟨?_, fun e => ?_, fun e => ?_⟩
      · rw [eval_nonzero, eval_nonzero, z₁, z₂]
      · have : t + 1 = nb := by
          have e' : (a.gpr .r30 != 0) = false := by rw [eval_nonzero] at e; exact Option.some.inj e
          rw [z₁] at e'; simpa using e'
        rw [this] at i₁ i₂; exact ⟨i₁, i₂⟩
      · have : t + 1 ≠ nb := by
          have e' : (a.gpr .r30 != 0) = true := by rw [eval_nonzero] at e; exact Option.some.inj e
          rw [z₁] at e'; simpa using e'
        exact ⟨nb - (t + 1), by omega_using [ht, hn], t + 1, by omega_using [ht, this], rfl, i₁, i₂⟩
    · exact RelCT.of_false fun _ _ hab => hn hab.2.1
  · exact RelCT.of_false fun _ _ hab => ht hab.1

/-- The sampler `F`, from the same arguments and seeds in both runs. -/
theorem fromCall_ct {F : FromFn wd} (hF : FromCT F pb) {so sc k : Nat} {O : State → Addr} (hO : O s₁ = O s₂)
    {G : State → State → Prop}
    (hG : ∀ s₀ t, G s₀ t → Env wd s₀ t ∧ FromArgs wd s₀ t so sc (O s₀) (rate wd * F.nb) ∧
      Spec.Sha3.bytesAt t.mem (S s₀ + BitVec.ofNat 64 so) (seedLen wd) = B wd s₀ k)
    (hB : pb (B wd s₁ k) (B wd s₂ k)) :
    RelCT isa (fun a b => G s₁ a ∧ G s₂ b) (.call F.name F.code) fun _ _ => True := by
  have eS : S s₂ = S s₁ := h.scr.symm
  refine RelCT.call F.k_ok hF.ct (fromRd wd s₁ so) (fromWr s₁ sc (O s₁)) fun a b ⟨fa, fb⟩ => ?_
  obtain ⟨ea, aa, ba⟩ := hG _ _ fa
  obtain ⟨eb, ab, bb⟩ := hG _ _ fb
  have va := from_view h.hp₁ ea aa
  have vb := from_view h.hp₂ eb ab
  have ca := covers_of h.hp₁ ea aa.rd aa.wr
  have cb := covers_of h.hp₂ eb ab.rd ab.wr
  have eR : fromRd wd s₂ so = fromRd wd s₁ so := by simp only [fromRd, eS]
  have eW : fromWr s₂ sc (O s₂) = fromWr s₁ sc (O s₁) := by simp only [fromWr, eS, hO]
  rw [eR, eW] at vb cb
  refine ⟨F.view _ va.1 va.2.1, F.view _ vb.1 vb.2.1, hF.pub _ _ ⟨?_, fun r hr => ?_⟩ ?_, ca.1, ca.2, cb.1, cb.2⟩
  · simp only [State.withRegions_sp, State.callEntry_sp]; exact env_sp h ea eb
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · rw [gpr_ce a _ _ (by decide), gpr_ce b _ _ (by decide), aa.g3, ab.g3, eS]
    · rw [gpr_ce a _ _ (by decide), gpr_ce b _ _ (by decide), aa.g4, ab.g4, hO]
    · rw [gpr_ce a _ _ (by decide), gpr_ce b _ _ (by decide), aa.g5, ab.g5, eS]
  · rw [va.2.2.1, vb.2.2.1, ba, bb]; exact hB

/-- Both streams' sampling, in both runs. -/
theorem streams_ct {F : FromFn wd} (hF : FromCT F pb) :
    RelCT isa (fun a b => XInv wd s₁ F.nb F.nb a ∧ XInv wd s₂ F.nb F.nb b) (streamsOf wd (.call F.name F.code))
      fun a b => SDone F s₁ a ∧ SDone F s₂ b := by
  have hp₁ := h.hp₁
  have hp₂ := h.hp₂
  refine relct_wp ?_ fun a b hab => ⟨streams_ok F hp₁ hab.1, streams_ok F hp₂ hab.2⟩
  refine RelCT.seq (R := fun a b => F1 F s₁ a ∧ F1 F s₂ b) (relct_wp (taint_block' []
    (fun a b hab => env_sp h hab.1.env hab.2.env) (fun _ _ _ _ hr => absurd hr List.not_mem_nil) (by cases wd <;> exact ⟨_, by taint_decide⟩))
    fun a b hab => ⟨s1_ok F hp₁ hab.1, s1_ok F hp₂ hab.2⟩) ?_
  refine RelCT.seq (R := fun a b => F2 F s₁ a ∧ F2 F s₂ b) (relct_wp
    (fromCall_ct h hF (so := 4624) (sc := 0) (k := 0) (O := O0) h.o0 (fun _ _ hf => ⟨hf.1.env, hf.2, hf.1.seed0⟩) h.B0)
    fun a b hab => ⟨c1_ok F hp₁ hab.1, c1_ok F hp₂ hab.2⟩) ?_
  refine RelCT.seq (R := fun a b => F3 F s₁ a ∧ F3 F s₂ b) (relct_wp (taint_block' []
    (fun a b hab => env_sp h hab.1.env hab.2.env) (fun _ _ _ _ hr => absurd hr List.not_mem_nil) (by cases wd <;> exact ⟨_, by taint_decide⟩))
    fun a b hab => ⟨s2_ok F hab.1, s2_ok F hab.2⟩) ?_
  exact fromCall_ct h hF (so := oSeed1 wd) (sc := 2048) (k := 1) (O := O1) h.o1 (fun _ _ hf => ⟨hf.env, hf.args, hf.seed1⟩)
    h.B1

theorem all_ct {F : FromFn wd} (hF : FromCT F pb) :
    RelCT isa (fun a b => a = s₁ ∧ b = s₂) (samplePairOf wd F.nb (.call F.name F.code)) fun _ _ => True := by
  refine RelCT.seq (R := fun a b => Entered wd s₁ a ∧ Entered wd s₂ b) (relct_wp (enter_ct h) fun a b hab =>
    ⟨by rw [hab.1]; exact enter_ok h.hp₁, by rw [hab.2]; exact enter_ok h.hp₂⟩) ?_
  refine RelCT.seq (xof_ct h F.nb_pos F.nb_le) (RelCT.seq (streams_ct h hF) ?_)
  exact taint_block' [.r31] (fun a b hab => env_sp h hab.1.env hab.2.env) (fun a b hab r hr => by
    rw [List.mem_singleton] at hr; subst hr; exact r31_eq h hab.1.env hab.2.env) (by cases wd <;> exact ⟨_, by taint_decide⟩)

end

theorem kPairOf_ct {wd : Bool} {F : FromFn wd} (hF : FromCT F Eq) :
    ConstantTime isa (kPairOf F).pre (kPairOf F).pub (samplePairOf wd F.nb (.call F.name F.code)) :=
  fun s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ ⟨⟨hsp, hr⟩, hb0, hb1⟩ e₁ e₂ =>
    (all_ct ⟨h₁, h₂, hsp, hr .r3 (by simp), hr .r4 (by simp), hr .r5 (by simp), hr .r6 (by simp), hb0, hb1⟩ hF
      s₁ s₂ t₁ t₂ s₁' s₂' ⟨rfl, rfl⟩ e₁ e₂).1

theorem kPair_ct : ConstantTime isa kPair.pre kPair.pub samplePair := kPairOf_ct mlkemFrom_ct

/-- The function's contract for a sampler whose output may depend on the
seeds only as the contract says, with the seeds secret: its public data are
the pointers. -/
def kPairS {wd : Bool} (F : FromFn wd) : Contract isa :=
  mkK (Pre wd) (kPairOf F).post (fun a b => regsEq [.r3, .r4, .r5, .r6] a b)

theorem kPairS_ok {wd : Bool} (F : FromFn wd) : ∀ s, (kPairS F).pre s →
    ∃ t s', Exec isa (samplePairOf wd F.nb (.call F.name F.code)) s t s' ∧ abiPreserved s s' ∧
      (kPairS F).post s s' :=
  kPairOf_ok F

theorem kPairS_ct {wd : Bool} {F : FromFn wd} (hF : FromCT F fun _ _ => True) :
    ConstantTime isa (kPairS F).pre (kPairS F).pub (samplePairOf wd F.nb (.call F.name F.code)) :=
  fun s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ ⟨hsp, hr⟩ e₁ e₂ =>
    (all_ct ⟨h₁, h₂, hsp, hr .r3 (by simp), hr .r4 (by simp), hr .r5 (by simp), hr .r6 (by simp), trivial,
      trivial⟩ hF s₁ s₂ t₁ t₂ s₁' s₂' ⟨rfl, rfl⟩ e₁ e₂).1

end VG.Proof.MlKem.PPC64LE.Pair
