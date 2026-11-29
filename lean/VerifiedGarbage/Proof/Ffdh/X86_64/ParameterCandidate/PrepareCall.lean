module

public import VerifiedGarbage.Proof.Ffdh.X86_64.ParameterCandidate.PhaseWitness
public import VerifiedGarbage.Proof.Ffdh.X86_64.ParameterCandidate.PrepareCT
public import VerifiedGarbage.Proof.Ffdh.X86_64.ParameterCandidate.StageCTData
import VerifiedGarbage.Proof.Bignum.X86_64.PcCT
import VerifiedGarbage.Proof.Framework.X86_64.CallBody
import VerifiedGarbage.Proof.Bignum.X86_64.Template
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset

/-! # Sharing FFDH's modulus preparation across witness phases

The return address is below the candidate's stack pointer, disjoint from
its entire workspace. Preparation preserves that slot and the existing
128-byte stack allowance includes it.
-/

@[expose] public section
namespace VG.Proof.Ffdh.X86_64.ParameterCandidate

open VG VG.X86_64 VG.Proof.Bignum VG.Proof.Bignum.X86_64
open VG.Proof.MlKem.X86_64 VG.Proof.MillerRabin.X86_64
open VG.Impl.Ffdh.X86_64.ParameterCandidate VG.Impl.Bignum.X86_64.Public

theorem call_entry_frame {p : CandidateP} {s : State} (h : CandidateBase p s) :
    Frame [below p.sp 128] s.mem s.callEntry.mem := by
  exact Frame.writeW (Frame.refl _ _) (List.mem_singleton_self _) _
    (by rw [h.sp]; exact below_call _ (by decide) (by decide))

theorem call_entry_root {p : CandidateP} {s : State} (h : CandidateBase p s) :
    ∀ x, ofs p.B x < p.Z → s.callEntry.mem x = s.mem x := by
  intro x hx
  exact call_entry_frame h x (by
    intro r hr; simp only [List.mem_singleton] at hr; subst r
    exact h.stackRoot x (by change ofs p.B x + 1 ≤ p.Z; omega_using [hx]))

theorem call_root_wv {B : Addr} {Z d w : Nat} {m m' : Mem}
    (hZ : Z ≤ 2 ^ 64) (he : ∀ x, ofs B x < Z → m' x = m x) (hd : d + 8 * w ≤ Z) :
    wv m' B d w = wv m B d w :=
  wv_congr fun i hi => call_root_word hZ he (by omega_using [hd, hi])

theorem call_entry_inner {p : CandidateP} {s : State} (h : CandidateBase p s) :
    ∀ x, ofs (off p.B 256) x < p.Z - 256 → s.callEntry.mem x = s.mem x := by
  intro x hx
  apply call_entry_root h
  rcases ofs_rebase p.B x (o := 256) (by decide) with ⟨_, he⟩ | ⟨_, he⟩
  · omega_using [hx, he]
  · omega_using [hx, he, h.size64]

theorem call_inner_frame {p : CandidateP} {s : State} {m m' : Mem} {rs : List (Nat × Nat)}
    (h : CandidateBase p s) (hf : Frm (off p.B 256) rs m m')
    (hrs : ∀ r ∈ rs, r.1 + r.2 ≤ p.Z - 256) : InScr p.B p.Z m m' := by
  apply InScr.of_frm (hf.rebase (by decide : 256 < 2 ^ 64) (fun r hr => by
    have hb := hrs r hr
    omega_using [hb, h.size64]))
  intro r hr
  obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
  have hb := hrs r' hr'
  dsimp only
  omega_using [hb, h.header_room]

theorem inner_root {p : CandidateP} {s : State} (h : CandidateBase p s) {x : Addr}
    (hx : (⟨off p.B 256, p.Z - 256⟩ : Region).Contains x 1) : (⟨p.B, p.Z⟩ : Region).Contains x 1 := by
  change ofs (off p.B 256) x + 1 ≤ p.Z - 256 at hx
  change ofs p.B x + 1 ≤ p.Z
  rcases ofs_rebase p.B x (o := 256) (by decide) with ⟨_, he⟩ | ⟨_, he⟩
  · omega_using [hx, he]
  · omega_using [hx, he, h.size64]

theorem callee_hole {p : CandidateP} {s : State} (h : CandidateBase p s) (x : Addr)
    (hx : (⟨p.B, p.Z⟩ : Region).Contains x 1) : ¬ (hole (p.sp - 8)).Contains x 1 := fun hc =>
  h.stackRoot x hx (callee_below x hc)

/-- Calling preparation preserves the candidate's tape and header, and
changes only its modulus data and the existing stack allowance. -/
theorem prepareCall_state_ok (name : String) (M : Mont) (R : R2Impl M) {c₀ : Prog isa} (hc : c₀.InlineOk = true)
    (hi₀ : c₀.inline = prepareModulus M.mm R.code)
    {p : CandidateP} {used : Nat} {q : Bool} {c : Checks} {s : State} {mi : BitVec 64}
    (h : CandidateTape p used s)
    (hg : Good s (off p.B 256) (p.Z - 256) (p.phaseWords q) mi)
    (hp : PhaseHeader p q c s)
    (hn : wv s.mem (off p.B 256) (slot (p.phaseWords q) aN) (p.phaseWords q) = p.phaseValue q)
    (ho : p.phaseValue q % 2 = 1) :
    WP isa (.call name c₀) s fun t => ∃ mi', CandidateTape p used t ∧
      ModulusReady t (off p.B 256) (p.Z - 256) (p.phaseWords q) mi' (p.phaseValue q) ∧
      PhaseHeader p q c t ∧ CandidateSaved p s.mem t.mem ∧ CandidateFrame p s.mem t.mem ∧ Keep mmRegs s t := by
  have hd := h.base.phase_dims q
  have hz : slot (p.phaseWords q) 8 ≤ p.Z - 256 := hd.z
  have hi := call_entry_inner h.base
  have he := call_entry_root h.base
  have hw (d : Nat) (hd : d + 8 ≤ p.Z) := call_root_word h.base.size64 he hd
  have hg' := Good.of_inScr hg hz hi rfl (by rw [State.callEntry_gpr _ (by decide)]; exact hg.rdi)
  have hn' : wv s.callEntry.mem (off p.B 256) (slot (p.phaseWords q) aN) (p.phaseWords q) = p.phaseValue q := by
    rw [call_root_wv (Nat.le_trans (Nat.sub_le _ _) h.base.size64) hi (by
      have hh := slot_le (w := p.phaseWords q) (show aN < 8 by decide)
      omega_using [hh, hz])]
    exact hn
  apply WP.callBody
  have hdis : Region.Disjoint ⟨off p.B 256, p.Z - 256⟩ (hole (s.callEntry.gpr .rsp)) := by
    rw [State.callEntry_rsp, h.base.sp]
    intro x hx
    exact callee_hole h.base x (inner_root h.base hx)
  refine WP.mono (WP.of_inline_scr hc hg'.scr (dims_pos hd) hdis (by
    rw [hi₀]
    exact prepareModulus_ok M R (good_narrow hg') hd hn' ho
      (by omega_using [h.base.phase_large q]) (h.base.phase_wordshape q).1)) ?_
  rintro u ⟨b, ⟨mi', hb, hf, kb⟩, hgu, hrdu, hwru, hmu, -⟩
  have hb_root : ∀ x, ofs p.B x < p.Z → u.mem x = b.mem x := fun x hx => hmu x (by
    rw [State.callEntry_rsp, h.base.sp]
    exact callee_hole h.base x (by change ofs p.B x + 1 ≤ p.Z; omega_using [hx]))
  have hb_inner : ∀ x, ofs (off p.B 256) x < p.Z - 256 → u.mem x = b.mem x := fun x hx =>
    hb_root x (by
      have hc := inner_root h.base (x := x) (by change ofs (off p.B 256) x + 1 ≤ p.Z - 256; omega_using [hx])
      change ofs p.B x + 1 ≤ p.Z at hc
      omega_using [hc])
  have ku : Keep mmRegs s.callEntry u := keep_widen kb hgu hrdu hwru
  have hu : ModulusReady u (off p.B 256) (p.Z - 256) (p.phaseWords q) mi' (p.phaseValue q) :=
    hb.widen hd hg'.scr hb_inner hwru (by rw [hgu]; exact hb.good.rdi)
  have hrs := fun r hr => (h.base.modulus_ranges q r hr).1
  have hfroot := call_inner_frame h.base hf hrs
  have hfu : ∀ x, p.Z ≤ ofs p.B x → ¬ (hole (s.callEntry.gpr .rsp)).Contains x 1 →
      u.mem x = s.callEntry.mem x := fun x hx hho => (hmu x hho).trans (hfroot x hx)
  have hh : ∀ j < 32, word u.mem p.B (8 * j) = word s.mem p.B (8 * j) := by
    intro j hj
    rw [call_root_word h.base.size64 hb_root (by omega_using [hj, h.base.header_room]),
      hf.word_below hrs (by omega_using [h.base.header_room, h.base.size64]) (by decide) (by omega_using [hj])]
    exact hw _ (by omega_using [hj, h.base.header_room])
  let t := u.setReg .rsp (s.gpr .rsp)
  have kt : Keep mmRegs s t := by
    refine ⟨fun r hr => ?_, ku.2.1, ku.2.2⟩
    by_cases hrsp : r = .rsp
    · subst r; simp [t, State.setReg]
    · rw [show t.gpr r = u.gpr r by simp [t, State.setReg, hrsp], ku.gpr hr, State.callEntry_gpr _ hrsp]
  have hfr : CandidateFrame p s.mem t.mem := by
    intro a ha hout hstack
    refine (hfu a ha fun hc => ?_).trans (call_entry_frame h.base a (by simpa only [List.forall_mem_singleton] using hstack))
    rw [State.callEntry_rsp, h.base.sp] at hc
    exact hstack (callee_below a hc)
  have ht := h.keep hfr (fun j hj => hh j (by omega_using [hj])) kt
    (by simp [t, State.setReg, h.base.sp])
  have hu' : ModulusReady t (off p.B 256) (p.Z - 256) (p.phaseWords q) mi' (p.phaseValue q) := by
    refine ⟨⟨hu.good.scr.congr rfl, ?_, hu.good.hdr⟩, hu.inv, hu.n, hu.one, hu.r2, hu.r1, hu.rm1, hu.exponent⟩
    simpa [t, State.setReg] using hu.good.rdi
  have hp' : PhaseHeader p q c t := by
    refine ⟨(hh _ (by decide)).trans hp.bits, (hh _ (by decide)).trans hp.len,
      (hh _ (by decide)).trans hp.checks, ?_⟩
    change word u.mem (off p.B 256) (8 * VG.Impl.Rsa.X86_64.Crt.sLink) = p.B
    rw [call_root_word (Nat.le_trans (Nat.sub_le _ _) h.base.size64) hb_inner (by
        change 136 ≤ p.Z - 256
        have hh := hdr_lt_slot (p.phaseWords q) 8 (i := 31) (by decide)
        omega_using [hz, hh]),
      hf.word_eq (d := 8 * VG.Impl.Rsa.X86_64.Crt.sLink)
      (fun r hr => (h.base.modulus_ranges q r hr).2) (by decide)]
    have hl : word s.callEntry.mem (off p.B 256) (8 * VG.Impl.Rsa.X86_64.Crt.sLink) =
        word s.mem (off p.B 256) (8 * VG.Impl.Rsa.X86_64.Crt.sLink) :=
      call_root_word (Nat.le_trans (Nat.sub_le _ _) h.base.size64) hi (by
        change 136 ≤ p.Z - 256
        have hh := hdr_lt_slot (p.phaseWords q) 8 (i := 31) (by decide)
        omega_using [hz, hh])
    exact hl.trans hp.link
  refine ⟨(ku.gpr (by decide)).trans (State.callEntry_rsp s), ?_, mi', ht, hu', hp',
    fun j hj => hh j (by omega_using [hj]), hfr, kt⟩
  have hfout : u.mem.readW (s.gpr .rsp - 8) 64 = s.callEntry.mem.readW (s.gpr .rsp - 8) 64 := by
    apply Mem.readW_congr
    intro i hi8
    apply hfu
    swap
    · rw [State.callEntry_rsp]
      exact hole_byte (by omega_using [hi8])
    by_contra hn
    have hs : (below p.sp 128).Contains (s.gpr .rsp - 8 + BitVec.ofNat 64 i) 1 :=
      (show (below p.sp 128).Contains (s.gpr .rsp - 8) 8 by
        rw [h.base.sp]; exact below_call _ (by decide) (by decide)).byte
          (by rw [Mem.sub_ofNat_toNat _ (by omega_using [hi8])]; exact hi8)
    exact h.base.stackRoot _ (by change ofs p.B _ + 1 ≤ p.Z; omega_using [hn]) hs
  rw [hfout, State.callEntry_mem, Mem.readW_writeW_self64]

def PhasePrime (q : Bool) (c : Checks) (d : CandidatePublic) (s : State) : Prop :=
  PhaseLoaded q c d s ∧ d.p.phaseValue q % 2 = 1

private theorem output_root {B x : Addr} {Z o : Nat} (hZ : Z ≤ 2 ^ 64) (ho : o + 8 ≤ Z)
    (hx : (⟨off B o, 8⟩ : Region).Contains x 1) : (⟨B, Z⟩ : Region).Contains x 1 := by
  change ofs (off B o) x + 1 ≤ 8 at hx
  change ofs B x + 1 ≤ Z
  rcases ofs_rebase B x (o := o) (by omega_using [hZ, ho]) with ⟨_, he⟩ | ⟨_, he⟩
  · omega_using [hx, he, ho]
  · omega_using [hx, he, ho, hZ]

private theorem outputs_apart {B : Addr} {Z : Nat} (hZ : Z ≤ 2 ^ 64) (h16 : 16 ≤ Z) :
    [(⟨off B (Z - 16), 8⟩ : Region), ⟨off B (Z - 8), 8⟩, ⟨B, Z - 16⟩].Pairwise Region.Disjoint := by
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, false_implies, implies_true,
    List.Pairwise.nil, and_true, forall_eq_or_imp, forall_eq]
  refine ⟨⟨fun x hx hy => ?_, fun x hx hy => ?_⟩, fun x hx hy => ?_⟩
  · change ofs (off B (Z - 16)) x + 1 ≤ 8 at hx
    change ofs (off B (Z - 8)) x + 1 ≤ 8 at hy
    rcases ofs_rebase B x (o := Z - 16) (by omega_using [hZ, h16]) with ⟨h₀, he⟩ | ⟨h₀, he⟩ <;>
      rcases ofs_rebase B x (o := Z - 8) (by omega_using [hZ, h16]) with ⟨h₁, hf⟩ | ⟨h₁, hf⟩ <;>
      omega_using [h₀, h₁, hx, hy, he, hf, hZ, h16]
  · change ofs (off B (Z - 16)) x + 1 ≤ 8 at hx
    change ofs B x + 1 ≤ Z - 16 at hy
    rcases ofs_rebase B x (o := Z - 16) (by omega_using [hZ, h16]) with ⟨h₀, he⟩ | ⟨h₀, he⟩ <;>
      omega_using [h₀, hx, hy, he, hZ, h16]
  · change ofs (off B (Z - 8)) x + 1 ≤ 8 at hx
    change ofs B x + 1 ≤ Z - 16 at hy
    rcases ofs_rebase B x (o := Z - 8) (by omega_using [hZ, h16]) with ⟨h₀, he⟩ | ⟨h₀, he⟩ <;>
      omega_using [h₀, hx, hy, he, hZ, h16]

/-- The preparation's timing state, within the workspace alone: its last
two words stand for the caller's other outputs, which the preparation never reaches. -/
private def prepareIn (d : PreparePublic) : PreparePublic :=
  ⟨d.B, d.Z - 16, d.w, d.N, [⟨off d.B (d.Z - 16), 8⟩, ⟨off d.B (d.Z - 8), 8⟩, ⟨d.B, d.Z - 16⟩]⟩

private theorem entry_prepare {q : Bool} {c : Checks} {d : CandidatePublic} {s : State} (M : Mont) (R : R2Impl M)
    (h : PhasePrime q c d s) :
    Covers (prepareIn (d.prep q)).wr s.callEntry.wr ∧
    (∀ r ∈ (prepareIn (d.prep q)).wr, r.Disjoint (hole (s.callEntry.gpr .rsp))) ∧
    (∃ t s', Exec isa (prepareModulus M.mm R.code) (s.callEntry.withRegions [] (prepareIn (d.prep q)).wr) t s') ∧
    PrepareBefore (prepareIn (d.prep q)) (s.callEntry.withRegions [] (prepareIn (d.prep q)).wr) := by
  have hb := h.1.1.1.base
  have hp := h.1.prepare h.2
  obtain ⟨mi, hg, hd, hz, hw, hk⟩ := hp.1
  have hi := call_entry_inner hb
  have hn := hb.scr.nowrap
  have hz8 : slot (d.prep q).w 8 ≤ (d.prep q).IZ := hd.z
  have hg' := Good.of_inScr hg hz8 hi rfl (by rw [State.callEntry_gpr _ (by decide)]; exact hg.rdi)
  have hroom : 256 + (256 + 28 * (8 * (d.p.phaseWords q + 2))) + 16 ≤ d.p.Z := by
    have hw : d.p.phaseWords q ≤ (d.p.bits + 63) / 64 := by
      rw [phase_width64]
      cases q
      · exact Nat.le_refl _
      · change (d.p.bits - 1 + 63) / 64 ≤ _
        omega_using []
    omega_using [hw, hb.room, hb.len, hb.bits1]
  have hin : (prepareIn (d.prep q)).IZ = d.p.Z - 16 - 256 := rfl
  have hI : (prepareIn (d.prep q)).I = off d.p.B 256 := rfl
  have hsB : Covers [⟨d.p.B, d.p.Z - 16⟩] s.callEntry.wr := by
    have hc := hb.scr.region (d := 0) (n := d.p.Z - 16) (by omega_using [hroom]) (by omega_using [hroom])
    rw [show off d.p.B 0 = d.p.B by simp [off]] at hc
    exact Covers.one hc
  have hsU : Covers [⟨off d.p.B (d.p.Z - 8), 8⟩] s.callEntry.wr :=
    Covers.one (hb.scr.region (d := d.p.Z - 8) (n := 8) (by omega_using [hroom]) (by decide))
  have hsO : Covers [⟨off d.p.B (d.p.Z - 16), 8⟩] s.callEntry.wr :=
    Covers.one (hb.scr.region (d := d.p.Z - 16) (n := 8) (by omega_using [hroom]) (by decide))
  have hwr : (prepareIn (d.prep q)).wr = [⟨off d.p.B (d.p.Z - 16), 8⟩, ⟨off d.p.B (d.p.Z - 8), 8⟩, ⟨d.p.B, d.p.Z - 16⟩] := rfl
  have hctx : PrepareBefore (prepareIn (d.prep q)) (s.callEntry.withRegions [] (prepareIn (d.prep q)).wr) := by
    refine ⟨⟨mi, ⟨⟨⟨d.p.B, 256, d.p.Z - 16, by rw [hwr]; simp, rfl, by omega_using [hin, hroom], by omega_using [hn]⟩, ?_⟩,
      hg'.rdi, hg'.hdr⟩, ⟨?_, ?_, hd.w4, hd.w128⟩, ?_, rfl, ?_⟩, ?_, hp.2.2⟩
    · have := hg.scr.nowrap
      change (off d.p.B 256).toNat + (d.p.Z - 256) ≤ 2 ^ 64 at this
      change (off d.p.B 256).toNat + (d.p.Z - 16 - 256) ≤ 2 ^ 64
      omega_using [this]
    · change 256 + 8 * (8 * (d.p.phaseWords q + 2)) ≤ d.p.Z - 16 - 256
      omega_using [hroom]
    · change 256 + 26 * (8 * (d.p.phaseWords q + 2)) + 8 * (d.p.phaseWords q + 2) ≤ d.p.Z - 16 - 256
      omega_using [hroom]
    · change 256 + 28 * (8 * (d.p.phaseWords q + 2)) ≤ d.p.Z - 16 - 256
      omega_using [hroom]
    · refine ⟨_, _, _, rfl, Nat.le_refl 8, ?_, ?_, ?_⟩
      · change 512 ≤ d.p.Z - 16
        omega_using [hroom]
      · exact outputs_apart hb.size64 (by change 16 ≤ d.p.Z; omega_using [hroom])
      · rw [hwr]
        simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
        exact ⟨by decide, by decide, by omega_using [hn]⟩
    · change wv s.callEntry.mem (off d.p.B 256) (slot (d.p.phaseWords q) aN) (d.p.phaseWords q) = d.p.phaseValue q
      change slot (d.p.phaseWords q) 8 ≤ d.p.Z - 256 at hz8
      rw [call_root_wv (Nat.le_trans (Nat.sub_le _ _) hb.size64) hi (by
        have hh := slot_le (w := d.p.phaseWords q) (show aN < 8 by decide)
        omega_using [hh, hz8])]
      exact hp.2.1
  refine ⟨?_, ?_, ?_, hctx⟩
  · rw [hwr]
    exact hsO.cons (Covers.pair hsU hsB)
  · rw [hwr, State.callEntry_rsp, hb.sp]
    intro r hr x hx hc
    refine hb.stackRoot x ?_ (callee_below x hc)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact output_root hb.size64 (by omega_using [hroom]) hx
    · exact output_root hb.size64 (by omega_using [hroom]) hx
    · change ofs d.p.B x + 1 ≤ d.p.Z - 16 at hx
      change ofs d.p.B x + 1 ≤ d.p.Z
      omega_using [hx]
  · obtain ⟨⟨mi', hg₂, hd₂, _⟩, hn₂, ho₂, h1₂, hl₂⟩ := hctx
    obtain ⟨t, s', he, -⟩ := prepareModulus_ok M R hg₂ hd₂ hn₂ ho₂ h1₂ hl₂
    exact ⟨t, s', he⟩

theorem prepareCall_ct (name : String) (M : Mont) (R : R2Impl M) {c₀ : Prog isa} (hc : c₀.InlineOk = true)
    (hi₀ : c₀.inline = prepareModulus M.mm R.code) (q : Bool) (c : Checks) :
    RelCT isa (Two (PhasePrime q c)) (.call name c₀) fun _ _ => True := by
  have hct : RelCT isa (Two fun d s => ∃ s₀, PhasePrime q c d s₀ ∧ s = s₀.callEntry) c₀ fun _ _ => True := by
    refine RelCT.of_inline_in (N := Two PrepareBefore) hc ?_ (by rw [hi₀]; exact prepareModulus_ct M R)
    rintro _ _ ⟨d, ⟨s₁, h₁, rfl⟩, ⟨s₂, h₂, rfl⟩⟩
    obtain ⟨c₁, d₁, e₁, p₁⟩ := entry_prepare M R h₁
    obtain ⟨c₂, d₂, e₂, p₂⟩ := entry_prepare M R h₂
    rw [← hi₀] at e₁ e₂
    refine ⟨_, _, c₁, c₂, d₁, d₂, e₁, e₂, ?_, prepareIn (d.prep q), p₁, p₂⟩
    rw [State.callEntry_rsp, State.callEntry_rsp, h₁.1.1.1.base.sp, h₂.1.1.1.base.sp]
  apply RelCT.callBody hct
  · rintro s t ⟨d, hs, ht⟩
    exact ⟨d, ⟨s, hs, rfl⟩, ⟨t, ht, rfl⟩⟩
  · rintro s t ⟨d, hs, ht⟩
    exact hs.1.1.1.base.sp.trans ht.1.1.1.base.sp.symm

/-- The modulus preparation used by all witness phases. Its contract
includes the caller's tape, headers, memory frame and timing policy. -/
structure Preparation where
  code : Prog isa
  ok : ∀ {p : CandidateP} {used : Nat} {q : Bool} {c : Checks} {s : State} {mi : BitVec 64},
    CandidateTape p used s → Good s (off p.B 256) (p.Z - 256) (p.phaseWords q) mi →
    PhaseHeader p q c s →
    wv s.mem (off p.B 256) (slot (p.phaseWords q) aN) (p.phaseWords q) = p.phaseValue q →
    p.phaseValue q % 2 = 1 →
    WP isa code s fun t => ∃ mi', CandidateTape p used t ∧
      ModulusReady t (off p.B 256) (p.Z - 256) (p.phaseWords q) mi' (p.phaseValue q) ∧
      PhaseHeader p q c t ∧ CandidateSaved p s.mem t.mem ∧ CandidateFrame p s.mem t.mem ∧ Keep mmRegs s t
  ct : ∀ q c, RelCT isa (Two (PhasePrime q c)) code fun _ _ => True

def Preparation.called (name : String) (M : Mont) (R : R2Impl M) (c₀ : Prog isa) (hc : c₀.InlineOk = true)
    (hi₀ : c₀.inline = prepareModulus M.mm R.code) : Preparation where
  code := .call name c₀
  ok := prepareCall_state_ok name M R hc hi₀
  ct := prepareCall_ct name M R hc hi₀

theorem prepare_inlineOk (mul : Nat → Nat → Nat → Prog isa) (hm : ∀ o a b, (mul o a b).InlineOk = true) :
    (prepareModulus mul (VG.Impl.Bignum.X86_64.R2Words.choice mul)).InlineOk = true := by
  have hp : (prepareModulus (fun _ _ _ => .block []) (VG.Impl.Bignum.X86_64.R2Words.choice fun _ _ _ => .block [])).InlineOk = true := by
    decide +kernel
  unfold prepareModulus prepareR2 prepareConstants VG.Impl.Bignum.X86_64.R2Words.choice VG.Impl.Bignum.X86_64.R2Words.fast VG.Impl.Bignum.X86_64.R2Words.old R2Squares.run at hp ⊢
  simp only [inlineOk_seqs, Code.InlineOk, List.all_cons, hm] at hp ⊢
  exact hp

theorem prepare_inline (mul : Nat → Nat → Nat → Prog isa) :
    (prepareModulus mul (VG.Impl.Bignum.X86_64.R2Words.choice mul)).inline =
      prepareModulus (fun o a b => (mul o a b).inline) (VG.Impl.Bignum.X86_64.R2Words.choice fun o a b => (mul o a b).inline) := by
  unfold prepareModulus prepareR2 prepareConstants VG.Impl.Bignum.X86_64.R2Words.choice VG.Impl.Bignum.X86_64.R2Words.fast VG.Impl.Bignum.X86_64.R2Words.old R2Squares.run
  simp only [Code.inline, inline_seqs, List.map_cons, List.map_nil]
  simp (disch := decide) only [inline_of_noCalls, map_inline_of_noCalls]

/-- The preparation, called, with the backend's multiplication. -/
def Preparation.shared (name : String) (U : Muls) : Preparation :=
  .called name U.mont (R2Impl.words U.mont) (prepareModulus U.mm (VG.Impl.Bignum.X86_64.R2Words.choice U.mm)) (prepare_inlineOk U.mm U.ok) (by
    rw [prepare_inline]
    simp only [U.inline]
    rfl)

end VG.Proof.Ffdh.X86_64.ParameterCandidate
