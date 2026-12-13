module

public import VerifiedGarbage.Impl.Dsa.X86.KeyRandom
public import VerifiedGarbage.Proof.Dsa.X86.KeyRandom.CTDefs
public import VerifiedGarbage.Proof.Dsa.X86.KeyRandom.Draw
public import VerifiedGarbage.Proof.Dsa.X86.RandomTwo
import VerifiedGarbage.Proof.Dsa.RandomEncoding
import VerifiedGarbage.Proof.Dsa.RandomTrace
import VerifiedGarbage.Proof.Dsa.X86.KeyRandom.Copy
import VerifiedGarbage.Proof.Framework.RelCTAssoc
import VerifiedGarbage.Proof.Mont.X86.Instr
public meta import VerifiedGarbage.Impl.Dsa.X86.KeyRandom
public meta import VerifiedGarbage.Proof.Framework.X86.RelCT
public meta import VerifiedGarbage.Proof.Framework.X86.Taint

/-! ### `Dsa.X86.KeyRandom.CT`, which only this module used -/

section

/-!
# The sampler's secret-byte loops leak nothing (x86)

Only pointers and counts are shared between runs; neither candidate bytes,
the borrow, nor the nonzero accumulator is assumed equal. The leading byte
of q, on which `mask` branches, is public.
-/

@[expose] public section

namespace VG.Proof.Dsa.X86.KeyRandom
open VG VG.X86 VG.Impl.Dsa.X86

theorem copyLoop_ct {α : Type} {Φ : α → State → Prop} (h : Pins Φ [.esi, .edx, .ecx]) :
    RelCT isa (Two Φ) (.loop (.block KeyRandom.copyByte) .ne) (fun _ _ => True) :=
  two_taint [.esi, .edx, .ecx] h (by taint_decide)

theorem rangeBody_ct {α : Type} {Φ : α → State → Prop} (h : Pins Φ [.esi, .edx, .ecx]) :
    RelCT isa (Two Φ) (.seq (.loop (.block KeyRandom.rangeByte) .ne) (.block KeyRandom.rangeFinish))
      (fun _ _ => True) :=
  two_taint [.esi, .edx, .ecx] h (by taint_decide)

end VG.Proof.Dsa.X86.KeyRandom

end

end

/-!
# A draw leaks only its public bounds and its decision (x86)

Two runs of `draw` with the same public data, consumption and budget, whose
complete draws are both accepted or both rejected (`DrawPub.acc`), take
the same branches and addresses: the candidate's bytes reach neither.
-/

@[expose] public section

namespace VG.Proof.Dsa.X86.KeyRandom
open VG VG.X86 VG.X86.Wp VG.Proof.Mont VG.Proof.Mont.X86 VG.Impl.Mont.X86
open VG.Impl.Dsa.X86 VG.Impl.Dsa.X86.KeyRandom

/-- The candidate of the draw at `used`. -/
abbrev drawCand (s₀ : State) (used : Nat) : List Byte :=
  copiedList (drawBytes s₀ used) (maskValue (rLead s₀).toNat) (rWidth s₀)

/-- What two runs of a draw share. -/
structure DrawPub where
  pub : Pub
  used : Nat
  draws : Nat
  /-- Whether a complete draw is accepted. -/
  acc : Bool

/-- A draw's entry. -/
structure DrawPre (a : DrawPub) (s₀ t : State) : Prop where
  smp : Smp s₀ a.used a.draws t
  pos : 1 ≤ a.draws
  le : a.draws ≤ 128
  q : 1 < rq s₀
  acc : a.used + rWidth s₀ ≤ (rInput s₀).rand.length → accepts s₀ (drawCand s₀ a.used) = a.acc

theorem width_pos {s₀ : State} (hq : 1 < rq s₀) : 1 ≤ rWidth s₀ :=
  Nat.pos_of_ne_zero ((VG.Proof.Dsa.random_valid_scan (rQBytes s₀)).mp hq).1

/-- `esp` is pinned by a predicate about the frame. -/
theorem pins_at {α : Type} {P : α → State → State → Prop} (f : α → Pub)
    (hr : ∀ a s₀ t, P a s₀ t → Ready s₀ t) : Pins (fun a => At (P a) (f a)) [.esp] :=
  pins_esp f (fun _ _ h => h) hr

/-- `esp` is pinned in a branch. -/
theorem pins_at' {α : Type} {P : α → State → State → Prop} {X : α → State → Prop} (f : α → Pub)
    (hr : ∀ a s₀ t, P a s₀ t → Ready s₀ t) : Pins (fun a s => At (P a) (f a) s ∧ X a s) [.esp] :=
  pins_esp (P := P) f (fun _ _ h => h.1) hr

/-- After the head: the tape's length against the width. -/
def DrawHead (a : DrawPub) (s₀ t : State) : Prop :=
  DrawPre a s₀ t ∧ t.cf = some (decide ((rInput s₀).rand.length - a.used < rWidth s₀))

/-- A complete draw. -/
def DrawFull (a : DrawPub) (s₀ t : State) : Prop :=
  DrawPre a s₀ t ∧ a.used + rWidth s₀ ≤ (rInput s₀).rand.length

/-- After the copy's header and first byte. -/
def CopyHead (a : DrawPub) (s₀ t : State) : Prop :=
  (∃ t₀, CopyInv s₀ t₀ (X86.arg s₀ 7 + BitVec.ofNat 32 a.used) (drawPlace s₀) (drawBytes s₀ a.used)
    (maskValue (rLead s₀).toNat) 1 t) ∧ t.zf = some (decide (rWidth s₀ - 1 = 0)) ∧
  (drawBytes s₀ a.used).length = rWidth s₀

/-- After the copy's header. -/
def CopyHdr (a : DrawPub) (s₀ t : State) : Prop :=
  Ready s₀ t ∧ t.gpr .esi = X86.arg s₀ 7 + BitVec.ofNat 32 a.used ∧ t.gpr .ecx = BitVec.ofNat 32 (rWidth s₀) ∧
    t.gpr .edx = t.gpr .esp + BitVec.ofNat 32 (drawPlace s₀)

theorem copyInit_ct : RelCT isa (Two fun a => At (DrawFull a) a.pub) (.block copyInit) fun _ _ => True := by
  unfold copyInit
  apply RelCT.block_append
  refine RelCT.seq (two_piece (Ψ := fun a => At (CopyHdr a) a.pub) [.esp]
    (pins_at DrawPub.pub fun _ _ _ h => h.1.smp.ready) (by taint_decide)
    fun a t ⟨s₀, A, e, D, _⟩ => WP.mono (copyHeader_ok A D.smp.ready D.smp.usedW D.smp.width)
      fun u ⟨h, _, _, x, c, d⟩ => ⟨s₀, A, e, h, x, c, d⟩) ?_
  refine two_taint [.esp, .esi, .ecx, .edx] (fun a t₁ t₂ h₁ h₂ r hr => ?_) (by taint_decide)
  obtain ⟨s₁, _, e₁, r₁, x₁, c₁, d₁⟩ := h₁
  obtain ⟨s₂, _, e₂, r₂, x₂, c₂, d₂⟩ := h₂
  have e := e₁.trans e₂.symm
  have esp := esp_of_rf r₁.rf (pub_rBase e ▸ r₂.rf)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact esp
  · rw [x₁, x₂, pub_arg e 7 (by decide)]
  · rw [c₁, c₂, pub_rWidth e]
  · rw [d₁, d₂, esp]
    simp only [drawPlace, pub_qBytes e, pub_rWidth e]

theorem copy_ct : RelCT isa (Two fun a => At (DrawFull a) a.pub) copy fun _ _ => True := by
  unfold copy
  refine RelCT.seq (two_post (Ψ := fun a => At (CopyHead a) a.pub) copyInit_ct
    fun a t ⟨s₀, A, e, D, hf⟩ => ?_) ?_
  · have hdl : (drawBytes s₀ a.used).length = rWidth s₀ := by
      simp only [drawBytes, List.length_take, List.length_drop]; omega_using [hf]
    exact WP.mono (copyInit_ok A D.smp.ready D.smp.usedW D.smp.width D.smp.mask hf (width_pos D.q))
      fun u ⟨I, z⟩ => ⟨s₀, A, e, ⟨t, I⟩, z, hdl⟩
  unfold copyRest
  refine two_ite (fun a t₁ t₂ ⟨s₁, _, e₁, _, z₁, _⟩ ⟨s₂, _, e₂, _, z₂, _⟩ => by
    simp only [eval, z₁, z₂, pub_rWidth (e₁.trans e₂.symm)]) ?_ ?_
  · refine copyLoop_ct fun a t₁ t₂ h₁ h₂ r hr => ?_
    obtain ⟨⟨s₁, _, e₁, ⟨_, I₁⟩, _, l₁⟩, _⟩ := h₁
    obtain ⟨⟨s₂, _, e₂, ⟨_, I₂⟩, _, l₂⟩, _⟩ := h₂
    have e := e₁.trans e₂.symm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · rw [I₁.esi, I₂.esi, pub_arg e 7 (by decide)]
    · rw [I₁.edx, I₂.edx, esp_of_rf I₁.ready.rf (pub_rBase e ▸ I₂.ready.rf)]
      simp only [drawPlace, pub_qBytes e, pub_rWidth e]
    · rw [I₁.ecx, I₂.ecx, l₁, l₂, pub_rWidth e]
  · exact two_taint [] (fun _ _ _ _ _ _ h => by cases h) (by taint_decide)

/-- After the copy. -/
structure Copied (a : DrawPub) (s₀ t : State) : Prop where
  pre : DrawPre a s₀ t
  full : a.used + rWidth s₀ ≤ (rInput s₀).rand.length
  bytes : ∀ i < rWidth s₀, t.mem (off (rBase s₀) (drawPlace s₀ + i)) =
    copied (drawBytes s₀ a.used) (maskValue (rLead s₀).toNat) i

/-- After consuming the draw. -/
structure Consumed (a : DrawPub) (s₀ t : State) : Prop where
  smp : Smp s₀ (a.used + rWidth s₀) a.draws t
  pos : 1 ≤ a.draws
  le : a.draws ≤ 128
  q : 1 < rq s₀
  acc : accepts s₀ (drawCand s₀ a.used) = a.acc
  bytes : ∀ i < rWidth s₀, t.mem (off (rBase s₀) (drawPlace s₀ + i)) =
    copied (drawBytes s₀ a.used) (maskValue (rLead s₀).toNat) i

/-- Before the comparison's loop. -/
def RangeHead (s₀ t : State) : Prop := ∃ t₀ cs, RangeInv s₀ t₀ cs (rWidth s₀) t

theorem inRange_ct : RelCT isa (Two fun a => At (Consumed a) a.pub) inRange fun _ _ => True := by
  unfold inRange
  refine RelCT.seq (two_piece (Ψ := fun a => At RangeHead a.pub) [.esp]
    (pins_at DrawPub.pub fun _ _ _ h => h.smp.ready) (by taint_decide)
    fun a t ⟨s₀, A, e, C⟩ => WP.mono (rangeInit_ok A C.smp.ready (cs := drawCand s₀ a.used) C.smp.q
      C.smp.width (copiedList_length _ _ _)) fun u ⟨I, _⟩ => ⟨s₀, A, e, t, _, I⟩) ?_
  refine rangeBody_ct fun a t₁ t₂ h₁ h₂ r hr => ?_
  obtain ⟨s₁, _, e₁, _, _, I₁⟩ := h₁
  obtain ⟨s₂, _, e₂, _, _, I₂⟩ := h₂
  have e := e₁.trans e₂.symm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · rw [I₁.esi, I₂.esi, pub_rQ e, pub_qBytes e, pub_rWidth e]
  · rw [I₁.edx, I₂.edx, esp_of_rf I₁.ready.rf (pub_rBase e ▸ I₂.ready.rf)]
    simp only [drawPlace, pub_qBytes e, pub_rWidth e]
  · rw [I₁.ecx, I₂.ecx, pub_rWidth e]

/-- Before the decision. -/
structure Decided (a : DrawPub) (s₀ t : State) : Prop where
  smp : Smp s₀ (a.used + rWidth s₀) a.draws t
  pos : 1 ≤ a.draws
  le : a.draws ≤ 128
  zf : t.zf = some (!a.acc)

/-- After spending a draw. -/
def Spent (a : DrawPub) (s₀ t : State) : Prop :=
  Ready s₀ t ∧ t.zf = some (decide (a.draws - 1 = 0))

theorem drawFinish_ct : RelCT isa (Two fun a => At (Decided a) a.pub) drawFinish fun _ _ => True := by
  unfold drawFinish
  refine two_ite (fun a t₁ t₂ ⟨_, _, _, D₁⟩ ⟨_, _, _, D₂⟩ => by simp only [eval, D₁.zf, D₂.zf]) ?_ ?_
  · exact two_taint [.esp] (pins_at' DrawPub.pub fun _ _ _ h => h.smp.ready) (by taint_decide)
  refine RelCT.seq (two_piece (Ψ := fun a => At (Spent a) a.pub) [.esp]
    (pins_at' DrawPub.pub fun _ _ _ h => h.smp.ready) (by taint_decide)
    fun a t ⟨⟨s₀, A, e, D⟩, _⟩ => WP.mono (drawDec_ok A D.smp D.pos D.le)
      fun u ⟨_, _, _, h, z, _⟩ => ⟨s₀, A, e, h, z⟩) ?_
  refine two_ite (fun a t₁ t₂ ⟨_, _, _, _, z₁⟩ ⟨_, _, _, _, z₂⟩ => by simp only [eval, z₁, z₂]) ?_ ?_
  · exact two_taint [.esp] (pins_at' DrawPub.pub fun _ _ _ h => h.1) (by taint_decide)
  · exact two_taint [] (fun _ _ _ _ _ _ h => by cases h) (by taint_decide)

/-- After the comparison, the decision: the draw's acceptance. -/
theorem inRange_decided {a : DrawPub} {s₀ t : State} (A : KeyABI s₀) (C : Consumed a s₀ t) :
    WP isa inRange t (Decided a s₀) :=
  WP.mono (inRange_ok A C.smp.ready (cs := drawCand s₀ a.used) C.smp.q C.smp.width (copiedList_length _ _ _)
    (width_pos C.q) fun i hi => by rw [copiedList_getD _ _ hi]; exact C.bytes i hi)
    fun u ⟨_, z, m, h, _⟩ => ⟨C.smp.congr A h (by rw [m]; exact Outs.refl _ _ _) (by rw [m]) (by rw [m]),
      C.pos, C.le, by rw [z, C.acc]⟩

theorem full_ct : RelCT isa (Two fun a => At (DrawFull a) a.pub)
    (.seq copy (.seq (.block [.mov .eax (.mem (sp oUsed)), .alu .add .eax (.mem (sp oWidth)),
      .store (sp oUsed) .eax]) (.seq inRange drawFinish))) fun _ _ => True := by
  refine RelCT.seq (two_post (Ψ := fun a => At (Copied a) a.pub) copy_ct
    fun a t ⟨s₀, A, e, D, hf⟩ => WP.mono (drawCopy_ok A D.smp hf (width_pos D.q))
      fun u ⟨S, hc, _, _⟩ => ⟨s₀, A, e, { D with smp := S }, hf, hc⟩) ?_
  refine RelCT.seq (two_piece (Ψ := fun a => At (Consumed a) a.pub) [.esp]
    (pins_at DrawPub.pub fun _ _ _ h => h.pre.smp.ready) (by taint_decide)
    fun a t ⟨s₀, A, e, C⟩ => WP.mono (drawUsed_ok A C.pre.smp C.full)
      fun u ⟨S, hm, _⟩ => ⟨s₀, A, e, S, C.pre.pos, C.pre.le, C.pre.q, C.pre.acc C.full,
        drawUsed_bytes A hm C.bytes⟩) ?_
  exact RelCT.seq (two_post (Ψ := fun a => At (Decided a) a.pub) inRange_ct
    fun a t ⟨s₀, A, e, C⟩ => WP.mono (inRange_decided A C) fun u D => ⟨s₀, A, e, D⟩) drawFinish_ct

theorem draw_ct : RelCT isa (Two fun a => At (DrawPre a) a.pub) draw fun _ _ => True := by
  unfold draw
  refine RelCT.seq (two_piece (Ψ := fun a => At (DrawHead a) a.pub) [.esp]
    (pins_at DrawPub.pub fun _ _ _ h => h.smp.ready) (by taint_decide)
    fun a t ⟨s₀, A, e, D⟩ => WP.mono (drawHead_ok A D.smp)
      fun u ⟨S, _, _, c⟩ => ⟨s₀, A, e, { D with smp := S }, c⟩) ?_
  refine two_ite (fun a t₁ t₂ ⟨s₁, _, e₁, _, c₁⟩ ⟨s₂, _, e₂, _, c₂⟩ => by
    have e := e₁.trans e₂.symm
    simp only [eval, c₁, c₂, pub_randLen e, pub_rWidth e]) ?_ ?_
  · exact two_taint [.esp] (pins_at' DrawPub.pub fun _ _ _ h => h.1.smp.ready) (by taint_decide)
  · refine two_map id (fun a t ⟨⟨s₀, A, e, D, c⟩, hb⟩ => ⟨s₀, A, e, D, ?_⟩) full_ct
    have := D.smp.usedBound
    show a.used + rWidth s₀ ≤ (rInput s₀).rand.length
    simp only [eval, c, Option.some.injEq, decide_eq_false_iff_not] at hb
    omega_using [this, hb]

end VG.Proof.Dsa.X86.KeyRandom

end

/-!
# Sampling a scalar (x86)

`sample` draws until a candidate is accepted, the tape is short, or the
budget of 128 draws is spent, as `Spec.Dsa.Random.sample (rq s₀) 128`
does from the tape's byte `used` on (`SampleOut`).
-/

@[expose] public section

namespace VG.Proof.Dsa.X86.KeyRandom
open VG VG.X86 VG.X86.Wp VG.Proof.Mont VG.Proof.Mont.X86 VG.Impl.Mont.X86
open VG.Impl.Dsa.X86 VG.Impl.Dsa.X86.KeyRandom

theorem Smp.mem {s₀ t u : State} (A : KeyABI s₀) {used draws : Nat} (S : Smp s₀ used draws t)
    (hr : Ready s₀ u) (hm : u.mem = t.mem) : Smp s₀ used draws u :=
  S.congr A hr (by rw [hm]; exact Outs.refl _ _ _) (by rw [hm]) (by rw [hm])

theorem SampleOut.mem {s₀ v u : State} (A : KeyABI s₀) {base : Nat} {S : Spec.Dsa.Random.Sample}
    (O : SampleOut s₀ base S v) (hr : Ready s₀ u) (hm : u.mem = v.mem) : SampleOut s₀ base S u :=
  ⟨let ⟨d, Sd⟩ := O.smp; ⟨d, Sd.mem A hr hm⟩, by rw [hm]; exact O.status, by rw [hm]; exact O.nonce⟩

/-- A new budget of 128 draws. -/
theorem sampleInit_ok {s₀ t : State} (A : KeyABI s₀) {used d₀ : Nat} (S : Smp s₀ used d₀ t) :
    WP isa (.block [.mov .eax (.imm 128), .store (sp oDraws) .eax, .mov .eax (.imm 4), .store (sp oStatus) .eax]) t
      fun u => Smp s₀ used 128 u ∧ slot u.mem (rBase s₀) oStatus = 4 ∧
        Outs (rBase s₀) [(oDraws, 4), (oStatus, 4)] t.mem u.mem ∧ Keeps sampleRegs t u := by
  have h := S.ready
  refine (wp_movS rfl fun t₁ u₁ _ => wp_slot (h.rf.of_keeps u₁.keeps) (by decide) u₁.gpr
    fun t₂ f₂ m₂ g₂ r₂ w₂ _ _ => wp_movS rfl fun t₃ u₃ _ => wp_slot (f₂.of_keeps u₃.keeps) (by decide) u₃.gpr
    fun t₄ f₄ m₄ g₄ r₄ w₄ _ _ => WP.block_nil ?_)
  have hm₄ : t₄.mem = (t.mem.writeW (off (rBase s₀) oDraws) (128 : BitVec 32)).writeW
      (off (rBase s₀) oStatus) (4 : BitVec 32) := by rw [m₄, u₃.mem, m₂, u₁.mem]
  have k₄ : Keeps sampleRegs t t₄ := (((u₁.keeps.mono (by decide)).trans ⟨fun r _ => by rw [g₂], r₂, w₂⟩).trans
    (u₃.keeps.mono (by decide))).trans ⟨fun r _ => by rw [g₄], r₄, w₄⟩
  have h₄ : Ready s₀ t₄ := h.congr k₄ (by
    rw [hm₄]; exact (frame_store s₀ _ (by decide) _).trans (frame_store s₀ _ (by decide) _))
  have o₄ : Outs (rBase s₀) [(oDraws, 4), (oStatus, 4)] t.mem t₄.mem := by
    rw [hm₄]; exact (store_outs _ _ _ (by decide)).trans (store_outs _ _ _ (by decide))
  have S₄ : Smp s₀ used 128 t₄ := S.of A h₄ (o₄.mono fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> simp [drawRanges])
    (by rw [hm₄, slot_write_ne _ _ _ (by decide) (by decide) (by decide),
      slot_write_ne _ _ _ (by decide) (by decide) (by decide)]; exact S.usedW)
    (by rw [hm₄, slot_write_ne _ _ _ (by decide) (by decide) (by decide), slot_write_self]; rfl) S.usedBound
  have st₄ : slot t₄.mem (rBase s₀) oStatus = 4 := by rw [hm₄, slot_write_self]
  exact ⟨S₄, st₄, o₄, k₄⟩

theorem sample_ok {s₀ t : State} (A : KeyABI s₀) {used d₀ : Nat} (S : Smp s₀ used d₀ t)
    (hq : 1 < rq s₀) :
    WP isa sample t fun u => SampleOut s₀ used (spl s₀ 128 used) u ∧
      u.gpr .eax = BitVec.ofNat 32 (VG.Proof.Dsa.Random.sampleStatus (spl s₀ 128 used)) ∧
      Ready s₀ u ∧ Outs (rBase s₀) sampleRanges t.mem u.mem ∧ Keeps sampleRegs t u := by
  unfold sample
  refine WP.seq (WP.mono (sampleInit_ok A S) fun t₄ ⟨S₄, st₄, o₄, k₄⟩ => ?_)
  let S₀ := spl s₀ 128 used
  refine WP.seq (WP.loop (M := isa) (fun (n : Nat) (u : State) => ∃ used', 1 ≤ n ∧ n ≤ 128 ∧
      Smp s₀ used' n u ∧ slot u.mem (rBase s₀) oStatus = 4 ∧ SampleRel s₀ S₀ used used' n ∧
      Outs (rBase s₀) sampleRanges t.mem u.mem ∧ Keeps sampleRegs t u) (fun n u hu => ?_) 128 t₄
    ⟨used, by decide, by decide, S₄, st₄, ⟨rfl, rfl, rfl⟩, o₄.mono (by decide), k₄⟩)
  obtain ⟨used', hn1, hn, Sm, st, R, ou, ku⟩ := hu
  refine WP.seq (WP.mono (draw_ok A Sm hn1 hn hq st) fun v ⟨hv, ov, kv, hcase⟩ => ?_)
  refine wp_movS (v := slot v.mem (rBase s₀) oStatus) (hv.rf.readSlot (by decide)) fun v₁ uv₁ _ =>
    wp_cmpi fun v₂ fv₂ _ zv₂ => WP.block_nil ?_
  have hv₂ : Ready s₀ v₂ := (hv.upd uv₁ (by decide)).fupd fv₂
  have mv₂ : v₂.mem = v.mem := by rw [fv₂.mem, uv₁.mem]
  have kv₂ : Keeps sampleRegs t v₂ := ((ku.trans kv).trans (uv₁.keeps.mono (by decide))).trans (fv₂.keeps _)
  have ov₂ : Outs (rBase s₀) sampleRanges t.mem v₂.mem := by rw [mv₂]; exact ou.trans ov
  rcases hcase with ⟨stv, h2, Sv, rel, _⟩ | ⟨stv, out, _⟩
  · right
    refine ⟨by simp only [eval, zv₂, uv₁.gpr, stv]; rfl, n - 1, by omega_using [hn1], used' + rWidth s₀, by omega_using [h2], by omega_using [hn],
      Sv.mem A hv₂ mv₂, by rw [mv₂]; exact stv, rel S₀ used R, ov₂, kv₂⟩
  · have O := out S₀ used R
    have hz : (slot v.mem (rBase s₀) oStatus - 4 == 0) = false := by
      rw [O.status, show (4 : BitVec 32) = BitVec.ofNat 32 4 from rfl,
        sub_beq (by have := sampleStatus_le S₀; omega_using [this]) (by decide)]
      have := sampleStatus_le S₀
      simp only [decide_eq_false_iff_not]; omega_using [this]
    left
    refine ⟨by simp only [eval, zv₂, uv₁.gpr, hz], ?_⟩
    refine wp_movS (v := slot v₂.mem (rBase s₀) oStatus) (hv₂.rf.readSlot (by decide)) fun u uu _ =>
      WP.block_nil ?_
    have hu : Ready s₀ u := hv₂.upd uu (by decide)
    have mu : u.mem = v.mem := by rw [uu.mem, mv₂]
    refine ⟨O.mem A hu mu, by rw [uu.gpr, mv₂, O.status], hu, by rw [uu.mem]; exact ov₂,
      kv₂.trans (uu.keeps.mono (by decide))⟩

end VG.Proof.Dsa.X86.KeyRandom

end

/-! ### `Dsa.X86.KeyRandom.PrepareCT`, which the modules that import this one used -/

section

/-!
# Preparing leaks only public data (x86)

`prepare` branches on q's bytes, which are public: the scan's registers
after `j` bytes are a function of them (`scanAfter`), so two runs with the
same public data take the same branches.
-/

@[expose] public section

namespace VG.Proof.Dsa.X86.KeyRandom
open VG VG.X86 VG.X86.Wp VG.Proof.Mont VG.Proof.Mont.X86 VG.Impl.Mont.X86
open VG.Impl.Dsa.X86 VG.Impl.Dsa.X86.KeyRandom

/-- The scan's pair after its first `j` bytes. -/
def scanAfter (bs : List Byte) : Nat → Nat × Byte
  | 0 => (0, 0)
  | j + 1 => scanNext (scanAfter bs j) (bs.length - j) (bs.getD j 0)

/-- The scan before byte `j`. -/
def ScanAt (j : Nat) (s₀ t : State) : Prop :=
  Ready s₀ t ∧ ScanState t (rQ s₀ + BitVec.ofNat 32 j) ((rQBytes s₀).drop j) (scanAfter (rQBytes s₀) j)

/-- After loading byte `j`. -/
def ScanLoaded (j : Nat) (s₀ t : State) : Prop :=
  ScanAt j s₀ t ∧ t.gpr .eax = ((rQBytes s₀).getD j 0).setWidth 32

theorem scanAt_pins {j : Nat} {a : Pub} {t₁ t₂ : State} (h₁ : At (ScanLoaded j) a t₁) (h₂ : At (ScanLoaded j) a t₂) :
    ∀ r ∈ [Reg.eax, .ebx, .ecx, .edx, .esi], t₁.gpr r = t₂.gpr r := by
  obtain ⟨s₁, -, e₁, ⟨-, S₁⟩, x₁⟩ := h₁
  obtain ⟨s₂, -, e₂, ⟨-, S₂⟩, x₂⟩ := h₂
  have e := e₁.trans e₂.symm
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · rw [x₁, x₂, pub_qBytes e]
  · rw [S₁.ebx, S₂.ebx, pub_qBytes e]
  · rw [S₁.ecx, S₂.ecx, pub_qBytes e]
  · rw [S₁.edx, S₂.edx, pub_qBytes e]
  · rw [S₁.esi, S₂.esi, pub_rQ e]

theorem scanAt_esi {j : Nat} {a : Pub} {t₁ t₂ : State} (h₁ : At (ScanAt j) a t₁) (h₂ : At (ScanAt j) a t₂) :
    t₁.gpr .esi = t₂.gpr .esi := by
  obtain ⟨s₁, -, e₁, -, S₁⟩ := h₁
  obtain ⟨s₂, -, e₂, -, S₂⟩ := h₂
  rw [S₁.esi, S₂.esi, pub_rQ (e₁.trans e₂.symm)]

theorem loadByte_ok {s₀ t : State} {j : Nat} (h : ScanAt j s₀ t) (hj : j < (rQBytes s₀).length) :
    WP isa (.block [.movzx8 .eax (at_ .esi 0)]) t (ScanLoaded j s₀) := by
  obtain ⟨hr, S⟩ := h
  have hb := S.bytes
  have hl : 0 < ((rQBytes s₀).drop j).length := by rw [List.length_drop]; omega_using [hj]
  refine wp_load8 (a := (rQ s₀ + BitVec.ofNat 32 j).setWidth 64 + BitVec.ofNat 64 0)
    (by rw [ea_at0, S.esi, BitVec.add_zero]) (hb.rd 0 hl) fun u v _ _ => WP.block_nil ?_
  have hv := hb.val 0 hl
  simp only [List.getElem_drop, Nat.add_zero] at hv
  rw [hv] at v
  refine ⟨⟨hr.upd v (by decide), ⟨by rw [v.other _ (by decide)]; exact S.esi,
    by rw [v.other _ (by decide)]; exact S.ecx, by rw [v.other _ (by decide)]; exact S.ebx,
    by rw [v.other _ (by decide)]; exact S.edx, hb.congr v.mem v.rd v.wr, S.bound, S.zero⟩⟩, ?_⟩
  rw [v.gpr, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl

theorem scanStep_ok {s₀ t : State} (A : KeyABI s₀) {j : Nat} (h : ScanAt j s₀ t)
    (hj : j < (rQBytes s₀).length) :
    WP isa significantByte t fun u => isa.eval .ne u = some (decide (j + 1 < (rQBytes s₀).length)) ∧
      ScanAt (j + 1) s₀ u := by
  obtain ⟨hr, S⟩ := h
  have hql := rQBytes_le A
  obtain ⟨b, rest, hbr⟩ : ∃ b rest, (rQBytes s₀).drop j = b :: rest :=
    ⟨_, _, List.drop_eq_getElem_cons hj⟩
  have hrl : rest.length + 1 = (rQBytes s₀).length - j := by
    have := congrArg List.length hbr; simp only [List.length_drop, List.length_cons] at this; omega_using [this]
  rw [hbr] at S
  refine WP.mono (significantByte_ok S (by omega_using [hql, hrl])) fun u ⟨S', z, m, k⟩ => ?_
  have hb : b = (rQBytes s₀).getD j 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    have := congrArg List.head? hbr
    rw [List.head?_drop, List.head?_cons] at this
    rw [List.getElem?_eq_getElem hj] at this
    exact (Option.some.inj this).symm
  have hd : (rQBytes s₀).drop (j + 1) = rest := by
    rw [← List.drop_drop, hbr, List.drop_one, List.tail_cons]
  refine ⟨?_, hr.congr k (by rw [m]; exact Frame.refl _ _), ?_⟩
  · simp only [eval, z, Option.map_some]
    congr 1
    by_cases h0 : rest.length = 0 <;> simp [h0] <;> omega_using [hrl, h0]
  · rw [hd, show rQ s₀ + BitVec.ofNat 32 (j + 1) = rQ s₀ + BitVec.ofNat 32 j + 1 by
      rw [BitVec.add_assoc, BitVec.ofNat_add]; rfl]
    show ScanState u _ rest (scanNext (scanAfter (rQBytes s₀) j) ((rQBytes s₀).length - j)
      ((rQBytes s₀).getD j 0))
    rw [← hrl, ← hb]; exact S'

/-- Before the scan. -/
def ScanPre (s₀ t : State) : Prop :=
  Ready s₀ t ∧ t.gpr .esi = rQ s₀ ∧ t.gpr .ecx = BitVec.ofNat 32 (rQBytes s₀).length

theorem significant_ct :
    RelCT isa (Two (At ScanPre)) KeyRandom.significant (Two fun a => At (ScanAt a.qBytes.length) a) := by
  unfold KeyRandom.significant
  refine RelCT.seq (two_piece (Ψ := fun a t => 0 < a.qBytes.length ∧ At (ScanAt 0) a t) []
    (by intro _ _ _ _ _ _ h; cases h) (by taint_decide) ?_) ?_
  · rintro a t ⟨s₀, A, e, hr, hsi, hcx⟩
    have hql := rQBytes_le A
    refine wp_movS rfl fun u₁ v₁ _ => wp_movS rfl fun u₂ v₂ _ => WP.block_nil ?_
    have k₂ : Keeps [.ebx, .edx] t u₂ := (v₁.keeps.mono (by decide)).trans (v₂.keeps.mono (by decide))
    refine ⟨by rw [← e]; exact rQBytes_pos A, s₀, A, e, hr.congr k₂ (by rw [v₂.mem, v₁.mem]; exact Frame.refl _ _),
      ⟨?_, ?_, ?_, ?_, ?_, by simp [scanAfter], fun _ => rfl⟩⟩
    · rw [BitVec.add_zero, k₂.1 _ (by decide)]; exact hsi
    · rw [List.drop_zero, k₂.1 _ (by decide)]; exact hcx
    · rw [v₂.other _ (by decide), v₁.gpr]; rfl
    · rw [v₂.gpr]; rfl
    · rw [BitVec.add_zero, List.drop_zero]
      exact (hr.q A).congr (by rw [v₂.mem, v₁.mem]) (by rw [v₂.rd, v₁.rd]) (by rw [v₂.wr, v₁.wr])
  · refine two_loop (Φ := fun a j => At (ScanAt j) a) (Ψ := fun a => At (ScanAt a.qBytes.length) a)
      (fun a => a.qBytes.length) ?_ ?_
    · unfold significantByte
      refine RelCT.seq (two_piece (Ψ := fun p => At (ScanLoaded p.2) p.1) [.esi]
        (fun p t₁ t₂ h₁ h₂ r hr => by
          rw [List.mem_singleton] at hr; subst hr; exact scanAt_esi h₁.2 h₂.2) (by taint_decide) ?_) ?_
      · rintro ⟨a, j⟩ t ⟨hj, s₀, A, e, h⟩
        subst e
        exact WP.mono (loadByte_ok h hj) fun u hu => ⟨s₀, A, rfl, hu⟩
      · exact two_taint [.eax, .ebx, .ecx, .edx, .esi] (fun p t₁ t₂ h₁ h₂ => scanAt_pins h₁ h₂)
          (by taint_decide)
    · rintro a j t hj ⟨s₀, A, e, h⟩
      subst e
      refine WP.mono (scanStep_ok A h hj) fun u ⟨z, hu⟩ => ⟨z, fun _ => ⟨s₀, A, rfl, hu⟩, fun he => ?_⟩
      have he' : j + 1 = (rQBytes s₀).length := he
      exact ⟨s₀, A, rfl, by show ScanAt (rQBytes s₀).length s₀ u; rw [← he']; exact hu⟩

theorem prepHead_ok {s₀ t : State} (A : KeyABI s₀) (h : Ready s₀ t) :
    WP isa (.block (clearNonce ++ ([.mov .esi (.mem (KeyRandom.arg aKey)), .alu .add .esi (.mem (KeyRandom.arg aPLen)),
      .mov .ecx (.mem (KeyRandom.arg aQLen))] : List Instr))) t (ScanPre s₀) := by
  have hqn := rQBytes_length A
  refine clearNonce_ok h.rf fun t₁ _ m₁ k₁ _ => ?_
  have h₁ : Ready s₀ t₁ := h.congr k₁ (by rw [m₁]; exact clearMem_frame s₀ _ 8 (by decide))
  refine wp_movS (h₁.argSrc A (j := 3) (by decide)) fun t₂ u₂ _ => ?_
  have h₂ := h₁.upd u₂ (by decide)
  refine wp_addS (h₂.argSrc A (j := 5) (by decide)) fun t₃ u₃ _ => ?_
  have h₃ := h₂.upd u₃ (by decide)
  refine wp_movS (h₃.argSrc A (j := 6) (by decide)) fun t₄ u₄ _ => WP.block_nil ?_
  exact ⟨h₃.upd u₄ (by decide), by rw [u₄.other _ (by decide), u₃.gpr, u₂.gpr]; rfl,
    by rw [u₄.gpr, hqn, BitVec.ofNat_toNat, BitVec.setWidth_eq]⟩

theorem prepStore_ok {s₀ t : State} (A : KeyABI s₀) (h : Ready s₀ t) :
    WP isa (.block [.mov .esi (.mem (KeyRandom.arg aKey)), .alu .add .esi (.mem (KeyRandom.arg aPLen)),
      .alu .add .esi (.mem (KeyRandom.arg aQLen)), .alu .sub .esi (.reg .ebx),
      .store (sp oQ) .esi, .store (sp oWidth) .ebx]) t fun u =>
      Ready s₀ u ∧ u.gpr .ebx = t.gpr .ebx ∧ u.gpr .edx = t.gpr .edx := by
  refine wp_movS (h.argSrc A (j := 3) (by decide)) fun t₁ u₁ _ => ?_
  have h₁ := h.upd u₁ (by decide)
  refine wp_addS (h₁.argSrc A (j := 5) (by decide)) fun t₂ u₂ _ => ?_
  have h₂ := h₁.upd u₂ (by decide)
  refine wp_addS (h₂.argSrc A (j := 6) (by decide)) fun t₃ u₃ _ => ?_
  have h₃ := h₂.upd u₃ (by decide)
  refine wp_subS rfl fun t₄ u₄ _ => ?_
  have h₄ := h₃.upd u₄ (by decide)
  refine wp_slot h₄.rf (by decide) rfl fun t₅ f₅ m₅ g₅ r₅ w₅ _ _ => ?_
  refine wp_slot f₅ (by decide) rfl fun t₆ f₆ m₆ g₆ r₆ w₆ _ _ => WP.block_nil ?_
  have kk : Keeps [.esi] t t₆ := ((((u₁.keeps.trans u₂.keeps).trans u₃.keeps).trans u₄.keeps).trans
    ⟨fun r _ => by rw [g₅], r₅, w₅⟩).trans ⟨fun r _ => by rw [g₆], r₆, w₆⟩
  refine ⟨h.congr kk (by
      rw [m₆, m₅, u₄.mem, u₃.mem, u₂.mem, u₁.mem]
      exact (frame_store s₀ _ (by decide) _).trans (frame_store s₀ _ (by decide) _)),
    kk.1 _ (by decide), kk.1 _ (by decide)⟩

/-- After the scan. -/
def Scanned (s₀ t : State) : Prop :=
  Ready s₀ t ∧ t.gpr .ebx = BitVec.ofNat 32 (scanAfter (rQBytes s₀) (rQBytes s₀).length).1 ∧
    t.gpr .edx = (scanAfter (rQBytes s₀) (rQBytes s₀).length).2.setWidth 32

theorem prepare_ct : RelCT isa (Two (At Ready)) KeyRandom.prepare fun _ _ => True := by
  unfold KeyRandom.prepare
  refine RelCT.seq (two_piece (Ψ := At ScanPre) [.esp] (pins_esp id (fun _ _ h => h) (fun _ _ _ h => h))
    (by taint_decide) fun a t ⟨s₀, A, e, h⟩ => WP.mono (prepHead_ok A h) fun u hu => ⟨s₀, A, e, hu⟩) ?_
  refine RelCT.seq significant_ct ?_
  refine RelCT.seq (two_piece (Ψ := At Scanned) [.esp]
    (pins_esp id (fun _ _ h => h) (fun _ _ _ h => h.1)) (by taint_decide)
    fun a t ⟨s₀, A, e, h, S⟩ => ?_) ?_
  · subst e
    refine WP.mono (prepStore_ok A h) fun u ⟨hu, bx, dx⟩ => ⟨s₀, A, rfl, hu, ?_, ?_⟩
    · rw [bx]; exact S.ebx
    · rw [dx]; exact S.edx
  · refine two_taint [.esp, .ebx, .edx] (fun a t₁ t₂ h₁ h₂ r hr => ?_) (by taint_decide)
    obtain ⟨s₁, -, e₁, r₁, b₁, d₁⟩ := h₁
    obtain ⟨s₂, -, e₂, r₂, b₂, d₂⟩ := h₂
    have e := e₁.trans e₂.symm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact esp_of_rf r₁.rf (pub_rBase e ▸ r₂.rf)
    · rw [b₁, b₂, pub_qBytes e]
    · rw [d₁, d₂, pub_qBytes e]

end VG.Proof.Dsa.X86.KeyRandom

end

end

/-!
# Sampling leaks only its public trace (x86)

The specification's trace of a sampling (`Spec.Dsa.Random.Sample.trace`)
records each draw's decision. Two runs with the same public data, tape
offset and trace accept or reject each draw alike (`sample_trace_head`), so
they take the same branches; after a rejection the rest of the trace is the
next draw's.
-/

@[expose] public section

namespace VG.Proof.Dsa.X86.KeyRandom
open VG VG.X86 VG.X86.Wp VG.Proof.Mont VG.Proof.Mont.X86 VG.Impl.Mont.X86
open VG.Impl.Dsa.X86 VG.Impl.Dsa.X86.KeyRandom

/-- The width of q's significant bytes. -/
def Pub.width (a : Pub) : Nat := (VG.Proof.Dsa.significant a.qBytes).1

theorem pub_width {s₀ : State} {a : Pub} (e : pubOf s₀ = a) : a.width = rWidth s₀ := by
  rw [← e]; rfl

/-- What two runs share before a draw of the sampling loop. -/
structure LoopPub where
  pub : Pub
  used : Nat
  draws : Nat
  tr : List Nat

/-- Before a draw of the sampling loop, whose trace is `tr`. -/
structure LoopAt (a : LoopPub) (s₀ t : State) : Prop where
  smp : Smp s₀ a.used a.draws t
  status : slot t.mem (rBase s₀) oStatus = 4
  pos : 1 ≤ a.draws
  le : a.draws ≤ 128
  q : 1 < rq s₀
  tr : (spl s₀ a.draws a.used).trace = a.tr

/-- Whether the loop draws again: a rejection, and draws left. -/
def LoopPub.cont (a : LoopPub) : Bool := (a.tr.head? == some 0) && decide (2 ≤ a.draws)

def LoopPub.next (a : LoopPub) : LoopPub := ⟨a.pub, a.used + a.pub.width, a.draws - 1, a.tr.tail⟩

/-- The draw's decision is the trace's. -/
theorem LoopAt.drawPre {a : LoopPub} {s₀ t : State} (L : LoopAt a s₀ t) :
    DrawPre ⟨a.pub, a.used, a.draws, a.tr.head? == some 1⟩ s₀ t := by
  refine ⟨L.smp, L.pos, L.le, L.q, fun hfull => ?_⟩
  dsimp only at hfull
  obtain ⟨d', hd'⟩ : ∃ d', a.draws = d' + 1 := ⟨a.draws - 1, by have := L.pos; omega_using [this]⟩
  have hdw : Spec.Dsa.Random.drawBytes (rq s₀) = rWidth s₀ := rWidth_eq s₀
  have hdl : (drawBytes s₀ a.used).length = rWidth s₀ := by
    simp only [drawBytes, List.length_take, List.length_drop]; omega_using [hfull]
  have htr := L.tr
  rw [hd'] at htr
  show accepts s₀ (drawCand s₀ a.used) = (a.tr.head? == some 1)
  rw [accepts_candidate s₀ hdl (width_pos L.q), ← htr, spl,
    VG.Proof.Dsa.Random.sample_trace_head _ _ _ L.q (by rw [hdw, List.length_drop]; omega_using [hfull]), hdw]

def sampleBody : Prog isa := .seq draw (.block [.mov .eax (.mem (sp oStatus)), .alu .cmp .eax (.imm 4)])

/-- After a draw and the loop's test. -/
def StepPost (a : LoopPub) (s₀ t : State) : Prop :=
  Ready s₀ t ∧ t.zf = some a.cont ∧ (a.cont = true → LoopAt a.next s₀ t)

theorem sub_four_ne {x : BitVec 32} (h : x ≠ 4) : (x - 4 == 0) = false := by
  simp only [beq_eq_false_iff_ne, ne_eq]
  intro h'
  apply h
  calc x = x - 4 + 4 := (BitVec.sub_add_cancel x 4).symm
    _ = 4 := by rw [h']; rfl

theorem step_ok {a : LoopPub} {s₀ t : State} (A : KeyABI s₀) (e : pubOf s₀ = a.pub) (L : LoopAt a s₀ t) :
    WP isa sampleBody t (StepPost a s₀) := by
  unfold sampleBody
  refine WP.seq (WP.mono (draw_ok A L.smp L.pos L.le L.q L.status) fun v ⟨hv, _, _, hcase⟩ => ?_)
  refine wp_movS (v := slot v.mem (rBase s₀) oStatus) (hv.rf.readSlot (by decide)) fun v₁ uv₁ _ =>
    wp_cmpi fun v₂ fv₂ _ zv₂ => WP.block_nil ?_
  have hv₂ : Ready s₀ v₂ := (hv.upd uv₁ (by decide)).fupd fv₂
  have mv₂ : v₂.mem = v.mem := by rw [fv₂.mem, uv₁.mem]
  have htr := L.tr
  rcases hcase with ⟨stv, h2, Sv, _, hspl⟩ | ⟨stv, _, hh⟩
  · have hc : a.cont = true := by
      simp only [LoopPub.cont, ← htr, hspl, List.head?_cons, beq_self_eq_true, Bool.true_and,
        decide_eq_true_eq]
      exact h2
    refine ⟨hv₂, by rw [zv₂, uv₁.gpr, stv, hc]; rfl, fun _ => ⟨?_, by rw [mv₂]; exact stv,
      by show 1 ≤ a.draws - 1; omega_using [h2], by show a.draws - 1 ≤ 128; have := L.le; omega_using [this], L.q, ?_⟩⟩
    · show Smp s₀ (a.used + a.pub.width) (a.draws - 1) v₂
      rw [pub_width e]; exact Sv.mem A hv₂ mv₂
    · show (spl s₀ (a.draws - 1) (a.used + a.pub.width)).trace = a.tr.tail
      rw [pub_width e, ← htr, hspl]; rfl
  · have hc : a.cont = false := by
      simp only [LoopPub.cont, ← htr, Bool.and_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]
      rcases hh with hh | hh
      · exact .inl hh
      · exact .inr (by omega_using [hh])
    refine ⟨hv₂, by rw [zv₂, uv₁.gpr, sub_four_ne stv, hc], fun h => by rw [hc] at h; cases h⟩

theorem sampleLoop_ct (n : Nat) :
    RelCT isa (Two fun a t => a.draws = n ∧ At (LoopAt a) a.pub t) (.loop sampleBody .e)
      (Two fun (a : Pub) => At (fun s₀ t => Ready s₀ t) a) := by
  refine RelCT.loop (M := isa) (fun n => Two fun a t => a.draws = n ∧ At (LoopAt a) a.pub t) (fun n => ?_) n
  have hct : RelCT isa (Two fun a t => a.draws = n ∧ At (LoopAt a) a.pub t) sampleBody fun _ _ => True := by
    unfold sampleBody
    refine RelCT.seq (two_post (Ψ := fun a => At (fun s₀ t => Ready s₀ t) a.pub)
      (two_map (fun a => (⟨a.pub, a.used, a.draws, a.tr.head? == some 1⟩ : DrawPub))
        (fun a t ⟨_, s₀, A, e, L⟩ => ⟨s₀, A, e, L.drawPre⟩) draw_ct)
      (fun a t ⟨_, s₀, A, e, L⟩ => WP.mono (draw_ok A L.smp L.pos L.le L.q L.status)
        fun u h => ⟨s₀, A, e, h.1⟩)) ?_
    exact two_taint [.esp] (pins_at (P := fun _ s₀ t => Ready s₀ t) LoopPub.pub fun _ _ _ h => h)
      (by taint_decide)
  have hp := two_post (Ψ := fun a t => a.draws = n ∧ At (StepPost a) a.pub t) hct
    fun a t ⟨hn, s₀, A, e, L⟩ => WP.mono (step_ok A e L) fun u h => ⟨hn, s₀, A, e, h⟩
  refine hp.mono (fun _ _ h => h) ?_
  rintro t₁ t₂ ⟨a, ⟨hn, s₁, A₁, e₁, r₁, z₁, c₁⟩, ⟨_, s₂, A₂, e₂, r₂, z₂, c₂⟩⟩
  refine ⟨by simp only [eval, z₁, z₂], fun _ => ⟨a.pub, ⟨s₁, A₁, e₁, r₁⟩, ⟨s₂, A₂, e₂, r₂⟩⟩, fun hc => ?_⟩
  have hc' : a.cont = true := by simpa only [eval, z₁, Option.some.injEq] using hc
  have h2 : 2 ≤ a.draws := by
    simp only [LoopPub.cont, Bool.and_eq_true, decide_eq_true_eq] at hc'; exact hc'.2
  exact ⟨n - 1, by omega, a.next, ⟨by show a.draws - 1 = n - 1; omega_using [hn], s₁, A₁, e₁, c₁ hc'⟩,
    ⟨by show a.draws - 1 = n - 1; omega_using [hn], s₂, A₂, e₂, c₂ hc'⟩⟩

/-- What two runs of the sampler share. -/
structure SmpPub where
  pub : Pub
  used : Nat
  tr : List Nat

/-- The sampler's entry. -/
def SamplePre (a : SmpPub) (s₀ t : State) : Prop :=
  (∃ d, Smp s₀ a.used d t) ∧ 1 < rq s₀ ∧ (spl s₀ 128 a.used).trace = a.tr

theorem sample_ct : RelCT isa (Two fun a => At (SamplePre a) a.pub) sample fun _ _ => True := by
  unfold sample
  refine RelCT.seq (two_piece (Ψ := fun a => At (LoopAt ⟨a.pub, a.used, 128, a.tr⟩) a.pub) [.esp]
    (pins_at SmpPub.pub fun _ _ _ h => h.1.choose_spec.ready) (by taint_decide)
    fun a t ⟨s₀, A, e, ⟨d, S⟩, hq, htr⟩ => WP.mono (sampleInit_ok A S)
      fun u ⟨S', st, _, _⟩ => ⟨s₀, A, e, S', st, (by decide : 1 ≤ 128), (by decide : 128 ≤ 128), hq, htr⟩) ?_
  refine RelCT.seq (two_map (fun a => (⟨a.pub, a.used, 128, a.tr⟩ : LoopPub)) (fun _ _ h => ⟨rfl, h⟩)
    (sampleLoop_ct 128)) ?_
  exact two_taint [.esp] (pins_at (P := fun _ s₀ t => Ready s₀ t) id fun _ _ _ h => h) (by taint_decide)

end VG.Proof.Dsa.X86.KeyRandom
