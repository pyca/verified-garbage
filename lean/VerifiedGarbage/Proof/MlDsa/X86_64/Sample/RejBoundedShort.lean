module

import VerifiedGarbage.Proof.Sha3.X86_64.Stream.Pad
public import VerifiedGarbage.Impl.MlDsa.X86_64.Sample.RejBounded
public import VerifiedGarbage.Proof.MlDsa.Sample.RejBounded
public import VerifiedGarbage.Proof.MlDsa.X86_64.Sample.RejBounded
public import VerifiedGarbage.Proof.MlDsa.X86_64.Sample.SpongeStream
import VerifiedGarbage.Proof.MlDsa.X86_64.Sample.RejBoundedLoop
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.VMem
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.MlDsa.X86_64.Sample.RejNttLoop
import VerifiedGarbage.Proof.MlDsa.X86_64.CalleeLit
import VerifiedGarbage.Proof.Framework.X86_64.Lit
meta import VerifiedGarbage.Impl.MlDsa.X86_64.Sample.RejBounded
meta import VerifiedGarbage.Proof.MlDsa.X86_64.CalleeLit
meta import VerifiedGarbage.Proof.Framework.X86_64.Lit

-- separate module: the prefix loop proofs cost more to check than their imports.

/-!
# ML-DSA on x86-64: `vg_mldsa_rej_bounded_poly`, correctness

The function runs in pieces: the prologue (`J0`), the sponge, whose output is
`H(ρ, 272)` (`J6`), the loop over it and, if that has too few half-bytes to
accept, over 272 more bytes of the same stream (`more_ok`). Either way, the
first 256 half-bytes in the list are those of the coefficients that `rbFold`
samples from 544 bytes (`Dn`), which the last loop stores (`expand_ok`).
-/

@[expose] public section

namespace VG
materialize_code Impl.MlDsa.X86_64.Sample.rejBoundedShort
materialize_code Impl.MlDsa.X86_64.Sample.rejBoundedAvx2
end VG

namespace VG.Proof.MlDsa.X86_64.Sample

open VG VG.X86_64
open VG.Proof.MlKem.X86_64
open VG.Impl.MlDsa.X86_64.Sample
open VG.Proof.MlDsa.Sample
open VG.Spec.MlDsa (Zq q H)
open VG.Proof.MlDsa (PolyIs)
open VG.Spec.Sha3 (bytesAt)

namespace RejBoundedShort

open RejBounded

abbrev spInit (σ : State) : Sp := spOf σ (σ.gpr .r12)

section
variable {σ : State} {pos : BitVec 64} (hp : rbK.pre σ)
include hp

omit hp in
/-- After the prologue. -/
structure P0 (σ s : State) : Prop where
  j : J0 (spInit σ) σ s
  zf : s.zf = some ((σ.gpr .r8).setWidth 32 - 0 == 0)
  ready : (σ.gpr .r8).setWidth 32 = 0 ∨ Started s.mem (σ.gpr .rcx) (B σ)

theorem initOk : SpOk (spInit σ) σ := spOk hp

theorem pro_ok : WP isa (.block rbShortPro) σ (P0 σ) := by
  have hsp := initOk hp
  refine WP.mono (WP.keep [.rbx, .r15, .rcx, .r8] (Q := fun s =>
      s.zf = some ((σ.gpr .r8).setWidth 32 - 0 == 0) ∧ s.mem = ((σ.mem.writeW ((spInit σ).at' 2024) (σ.gpr .rbx)).writeW ((spInit σ).at' 2032) (σ.gpr .r15)).writeW
        ((spInit σ).at' 2040) (σ.gpr .r12) ∧ s.gpr .rbx = σ.gpr .rcx ∧ s.gpr .r15 = σ.gpr .rdx ∧
        s.gpr .rcx = σ.gpr .rdi ∧ s.gpr .r8 = BitVec.ofNat 64 66)
    (by unfold rbShortPro; xrun [inScrσ hsp (a := 2024) (n := 8) (by decide),
      inScrσ hsp (a := 2032) (n := 8) (by decide), inScrσ hsp (a := 2040) (n := 8) (by decide), sx66])
    (by decide)) fun s ⟨⟨hz, hm, hb, hbp, hc, h8⟩, hk⟩ =>
      ⟨pro_J0 hm hb hbp (hk.gpr (by decide)) hc h8 (hk.mono (by decide)), hz, hp.2.2.2.2.2.2.2.2.2.2.2.2.2.imp_right fun h => ?_⟩
  have hf : Frame [⟨(spInit σ).at' 2024, 24⟩] σ.mem s.mem := by
    rw [hm]
    exact (((Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Offset.contains _ (by decide) (by decide) (by decide))).writeW
      (List.mem_singleton_self _) _ (Offset.contains _ (by decide) (by decide) (by decide))).writeW
      (List.mem_singleton_self _) _ (Offset.contains _ (by decide) (by decide) (by decide))
  exact h.frame hf (by simpa using disj_scr0 (P := spInit σ) (n := 200) (b := 2024) (m := 24) (by decide) (by decide))
    (by simpa using disj_scr (P := spInit σ) (a := 840) (n := 272) (b := 2024) (m := 24) (by decide) (by decide))

omit hp in
/-- The output is there. -/
theorem have_ok {s : State} (h : P0 σ s) (h0 : (σ.gpr .r8).setWidth 32 ≠ 0) : WP isa (.block [.mov32 .r12 (.imm 136)]) s fun t =>
    J6 136 272 (spOf σ 136) σ t ∧ SpongeStream.Stream 136 272 (spOf σ 136) σ 136 t := by
  have hs := h.ready.resolve_left h0
  refine WP.mono (WP.keep [.r12] (Q := fun t => t.mem = s.mem ∧ t.gpr .r12 = 136) (by xrun) (by rfl)) fun t ⟨⟨hm, h12⟩, hk⟩ =>
    ⟨⟨SpongeStream.env_param h.j.env hm (hk.mono (by decide)) h12, ?_⟩, by decide, fun d => ?_⟩
  · rw [hm]; exact hs.out.trans (H_eq _ _)
  · rw [hm]
    show Spec.Sha3.squeezeFrom 136 (Spec.Sha3.stateAt s.mem (σ.gpr .rcx)) 136 d = _
    rw [hs.st, Proof.Sha3.squeezeFrom_iterF (by decide) (by decide)]

omit hp in
theorem P0.zf_iff {s : State} (h : P0 σ s) : s.zf = some (decide ((σ.gpr .r8).setWidth 32 = 0)) := by
  rw [h.zf]; simp [BEq.beq]

theorem src_ok {s : State} (h : P0 σ s) : WP isa rbStream s fun s' =>
    ∃ pos, J6 136 272 (spOf σ pos) σ s' ∧ SpongeStream.Stream 136 272 (spOf σ pos) σ pos s' := by
  by_cases h0 : (σ.gpr .r8).setWidth 32 = 0
  · exact WP.ite true (by show s.zf = _; rw [h.zf_iff, decide_eq_true h0]) (fun _ => SpongeStream.stream_ok (initOk hp) (rate := 136) (outlen := 272)
      (.inl rfl) (by decide) h.j) (fun e => Bool.noConfusion e)
  · exact WP.ite false (by show s.zf = _; rw [h.zf_iff, decide_eq_false h0]) (fun e => Bool.noConfusion e)
      fun _ => WP.mono (have_ok h h0) fun _ h' => ⟨136, h'⟩

/-! ## The loop -/

omit hp in
/-- The pointers and the count of a loop. -/
theorem args_ok {s : State} {off : Nat} (ho : off < 2 ^ 31) (he : Env (spOf σ pos) σ s) (c : List Instr) {Q : State → Prop}
    (h : ∀ s', s'.mem = s.mem → Keep [.rsi, .r9, .rcx] s s' → s'.gpr .rsi = (spOf σ pos).at' off →
      s'.gpr .r9 = (spOf σ pos).at' 1384 → s'.gpr .rcx = BitVec.ofNat 64 272 → WP isa (.block c) s' Q) :
    WP isa (.block (rbArgs off ++ c)) s Q := by
  rw [WP.block_append_iff]
  refine WP.mono (WP.keep [.rsi, .r9, .rcx] (Q := fun s' => s'.mem = s.mem ∧ s'.gpr .rsi = (spOf σ pos).at' off ∧
      s'.gpr .r9 = (spOf σ pos).at' 1384 ∧ s'.gpr .rcx = BitVec.ofNat 64 272)
    (by unfold rbArgs oNib; xrun [he.rbx, sx_ofNat ho, (by decide : BitVec.signExtend 64 (1384 : BitVec 32) = BitVec.ofNat 64 1384), (by decide : BitVec.signExtend 64 (BitVec.ofNat 32 1384) = BitVec.ofNat 64 1384)]) (by rfl)) fun s' ⟨⟨hm, h1, h2, h3⟩, hk⟩ => h s' hm hk h1 h2 h3

omit hp in
/-- Before the loop over the first 272 bytes. -/
theorem start_ok {s : State} (h : J6 136 272 (spOf σ pos) σ s) (hs : SpongeStream.Stream 136 272 (spOf σ pos) σ pos s) :
    WP isa (.block (rbArgs 840 ++ ([.alu32 .xor .rdi (.reg .rdi)] : List Instr))) s (LS σ pos 272 8 0) := by
  refine args_ok (by decide) h.env _ fun s1 hm hk hsi h9 hcx => ?_
  refine WP.mono (WP.keep [.rdi] (Q := fun s' => s'.mem = s1.mem ∧ s'.gpr .rdi = 0) (by xrun) (by rfl))
    fun s2 ⟨⟨hm2, hdi⟩, k2⟩ => ⟨?_, by decide, by decide, by rw [ac_zero]; decide⟩
  have m2 : s2.mem = s.mem := hm2.trans hm
  rw [ac_zero]
  exact ⟨h.env.keep m2 ((hk.trans k2).mono (by decide)), by rw [m2, h.out]; exact (H_eq _ _).symm, (k2.gpr (by decide)).trans hsi,
    (k2.gpr (by decide)).trans h9, hdi, (k2.gpr (by decide)).trans hcx, wds_nil _ _, fun _ => hs.mem_eq m2⟩

/-- The list when no more of it is needed. -/
structure Dn (σ : State) (pos : BitVec 64) (A : List Nat) (s : State) : Prop where
  env : Env (spOf σ pos) σ s
  rdi : s.gpr .rdi = BitVec.ofNat 64 A.length
  wds : Wds s.mem ((spOf σ pos).at' 1384) A
  len : A.length < 288
  lt : ∀ b ∈ A, b < rbB (etaOf σ)
  val : coefs (etaOf σ) A = rbFold (etaOf σ) [] (H (B σ) 544)

theorem done {M t : Nat} {s : State} (h : LE σ pos M t s) (hM : M ≤ 544) (hl : M = 544 ∨ 256 ≤ (Ac σ t).length) :
    Dn σ pos (Ac σ t) s := by
  refine ⟨h.env, h.rdi, h.wds, h.len, acc_lt _ _, ?_⟩
  rw [coefs_acc (eta hp)]
  by_cases hf : 256 ≤ (Ac σ t).length
  · rw [← List.take_append_drop t (H (B σ) 544), H_take _ (Nat.le_trans h.le hM), rbFold_append, rbFold_full (a := rbFold (etaOf σ) [] (H (B σ) t)) ?_]
    rw [← coefs_acc (eta hp), coefs_length]
    exact Nat.min_eq_left hf
  · have e : t = 544 := (h.lst.resolve_left hf).trans (hl.resolve_right hf)
    rw [e]

/-! ## The continuation -/

/-- While it squeezes: `M` bytes of output, the list and its length. -/
structure Cn (σ : State) (pos : BitVec 64) (M : Nat) (s : State) : Prop where
  env : Env (spOf σ pos) σ s
  out : bytesAt s.mem ((spOf σ pos).at' 840) M = H (B σ) M
  cnt : s.mem.readW ((spOf σ pos).at' 2016) 64 = BitVec.ofNat 64 (Ac σ 272).length
  wds : Wds s.mem ((spOf σ pos).at' 1384) (Ac σ 272)
  len : (Ac σ 272).length < 256

theorem count_ok {s : State} (h : LE σ pos 272 272 s) (hl : (Ac σ 272).length < 256) :
    WP isa (.block saveCount) s fun s' => Cn σ pos 272 s' ∧ SpongeStream.Stream 136 272 (spOf σ pos) σ pos s' := by
  refine WP.mono (SpongeStream.count_ok (spOk hp) h.env) fun s1 ⟨he1, _, hj1, hf1⟩ => ⟨⟨he1, ?_, hj1.trans h.rdi, ?_, hl⟩,
    (h.stream rfl).frame hf1 (by simpa using (disj_scr0 (P := spOf σ pos) (n := 200) (b := 2016) (m := 8) (by decide) (by decide)))⟩
  · rw [MlKem.bytesAt_frame hf1 (by simpa using
      (disj_scr (P := spOf σ pos) (a := 840) (n := 272) (b := 2016) (m := 8) (by decide) (by decide))) (by decide)]
    exact h.out
  · exact h.wds.frame (L := 544) hf1 (by simpa using
      (disj_scr (P := spOf σ pos) (a := 1384) (n := 544) (b := 2016) (m := 8) (by decide) (by decide))) (by omega_using [hl]) (by decide)

theorem more_ok {s : State} (h : Cn σ pos 272 s) (hs : SpongeStream.Stream 136 272 (spOf σ pos) σ pos s) :
    WP isa (squeezeMore .scalar 136 1112 272) s (Cn σ pos 544) := by
  have hp' := spOk (pos := pos) hp
  refine WP.mono (SpongeStream.more_ok hp' .scalar (rate := 136) (offset := 1112) (len := 272)
    (.inl rfl) (by decide) rfl (by decide) h.env hs) fun s2 ⟨he2, hout2, hf2⟩ => ⟨he2, ?_, ?_, ?_, h.len⟩
  all_goals
    change Frame [⟨(spOf σ pos).scr, 200⟩, ⟨(spOf σ pos).at' 1112, 272⟩,
      ⟨(spOf σ pos).at' 200, 640⟩, below (σ.gpr .rsp) 16] s.mem s2.mem at hf2
  · change bytesAt s2.mem ((spOf σ pos).at' 1112) 272 = Spec.Sha3.squeezeFrom 136
      (padded 136 Spec.Sha3.shakeSuffix (B σ)) 272 272 at hout2
    rw [show 544 = 272 + 272 from rfl, MlKem.bytesAt_add,
      show (spOf σ pos).at' 840 + BitVec.ofNat 64 272 = (spOf σ pos).at' (840 + 272) from offAdd _ _ _,
      hout2, MlKem.bytesAt_frame hf2 (SpongeStream.more_prefix_apart hp' (done := 272) (len := 272) (by decide)) (by decide), h.out]
    rw [H_eq, H_eq, SpongeStream.squeeze_append (by decide) (by decide)]
  · rw [hf2.readW (Region.contains_self _ _)
      (SpongeStream.more_word_apart hp' (done := 272) (len := 272) (k := 2016) (by decide) (by decide) (by decide)) (by decide)]
    exact h.cnt
  · refine h.wds.frame (L := 544) hf2 ?_ (by have := h.len; omega_using [this]) (by decide)
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact (disj_scr0 (by decide) (by decide)).symm
    · exact (disj_scr (by decide) (by decide)).symm
    · exact (disj_scr (by decide) (by decide)).symm
    · exact (stk_scr' hp' (by decide)).symm

/-- Before the loop over the other 272 bytes. -/
theorem resume_ok {s : State} (h : Cn σ pos 544 s) :
    WP isa (.block (rbArgs 1112 ++ ([.mov .rdi (.mem (Impl.MlKem.X86_64.at_ .rbx 2016))] : List Instr))) s (LS σ pos 544 1 272) := by
  refine args_ok (by decide) h.env _ fun s1 hm hk hsi h9 hcx => ?_
  have e1 := h.env.keep hm (hk.mono (by decide))
  refine WP.mono (WP.keep [.rdi] (Q := fun s' => s'.mem = s1.mem ∧ s'.gpr .rdi = BitVec.ofNat 64 (Ac σ 272).length)
    (by xrun [e1.rbx, inScrRd (spOk hp) e1 (a := 2016) (n := 8) (by decide), hm, h.cnt]) (by rfl))
    fun s2 ⟨⟨hm2, hdi⟩, k2⟩ => ⟨?_, by decide, by decide, h.len⟩
  have m2 : s2.mem = s.mem := hm2.trans hm
  exact ⟨h.env.keep m2 ((hk.trans k2).mono (by decide)), by rw [m2, h.out], (k2.gpr (by decide)).trans hsi,
    (k2.gpr (by decide)).trans h9, hdi, (k2.gpr (by decide)).trans hcx, by rw [m2]; exact h.wds, fun e => absurd e (by decide)⟩

end

/-! ## The coefficients -/

/-- The coefficients of the list stored. -/
structure Sx (σ : State) (pos : BitVec 64) (A : List Nat) (s : State) : Prop where
  dn : Dn σ pos A s
  val : ∀ k < 256, k < A.length → coeffAt s.mem (σ.gpr .rdx) k = outW (etaOf σ) (BitVec.ofNat 16 (A.getD k 0))

/-- After `i` iterations of `rbExpand`. -/
structure Ex (σ : State) (pos : BitVec 64) (A : List Nat) (i : Nat) (s : State) : Prop where
  dn : Dn σ pos A s
  cs : ECs (etaOf σ) s
  rsi : s.gpr .rsi = (spOf σ pos).at' (1384 + 16 * i)
  rdx : s.gpr .rdx = σ.gpr .rdx + BitVec.ofNat 64 (32 * i)
  val : ∀ k < 8 * i, k < A.length → coeffAt s.mem (σ.gpr .rdx) k = outW (etaOf σ) (BitVec.ofNat 16 (A.getD k 0))

section
variable {σ : State} {pos : BitVec 64} (hp : rbK.pre σ)
include hp

/-- Writes to the polynomial keep the list. -/
theorem dn_poly {A : List Nat} {s s' : State} (h : Dn σ pos A s) (hf : Frame [pR (σ.gpr .rdx)] s.mem s'.mem)
    (hk : Keep [.rax, .rcx, .rdx, .rsi, .r11] s s') : Dn σ pos A s' := by
  have hp' := spOk (pos := pos) hp
  have hsv : ∀ k, 2024 ≤ k → k + 8 ≤ 2048 →
      s'.mem.readW ((spOf σ pos).at' k) 64 = s.mem.readW ((spOf σ pos).at' k) 64 := fun k h1 h2 =>
    hf.readW (Region.contains_self _ _) (by simpa using (a_scr' hp' h2).symm) (by decide)
  have he := h.env
  have hk' : Keep [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] s s' := hk.mono (by decide)
  refine ⟨⟨hk.2.1.trans he.rd, hk.2.2.trans he.wr, (hk.gpr (by decide)).trans he.rbx, (hk.gpr (by decide)).trans he.r15,
    (hk.gpr (by decide)).trans he.r12, (hk.gpr (by decide)).trans he.rsp, fun r hr => (hk'.gpr (r13_not hr)).trans (he.cs r hr),
    ?_, he.frame.trans (hf.mono (by simp))⟩, (hk.gpr (by decide)).trans h.rdi,
    h.wds.frame (L := 576) hf (by simpa using (a_scr' hp' (a := 1384) (n := 576) (by decide)).symm)
      (by have := h.len; omega_using [this]) (by decide), h.len, h.lt, h.val⟩
  rw [hsv 2024 (by decide) (by decide), hsv 2032 (by decide) (by decide), hsv 2040 (by decide) (by decide)]
  exact he.saved

theorem expand_step {A : List Nat} {i : Nat} (hi : i < 32) {s : State} (h : Ex σ pos A i s) :
    WP isa (.block (rbExpandBody (etaOf σ))) s fun s' => Ex σ pos A (i + 1) s' ∧ s'.gpr .rcx = s.gpr .rcx - 1 ∧
      s'.zf = some (s.gpr .rcx - 1 == 0) := by
  have hp' := spOk (pos := pos) hp
  have ha : ∀ d, d + 16 ≤ 1024 → InRegions s.wr (σ.gpr .rdx + BitVec.ofNat 64 d) 16 := fun d hd =>
    ⟨pR (σ.gpr .rdx), by rw [h.dn.env.wr, hp.2.1]; simp, Offset.contains_base _ hd (by omega_using [hd])⟩
  refine WP.mono (rbExpandBody_ok (eta hp) h.cs (by rw [h.rsi]; exact inScrRd hp' h.dn.env (by omega_using [hi]))
    (by rw [h.rdx]; exact ha _ (by omega_using [hi])) (by rw [h.rdx, offAdd]; exact ha _ (by omega_using [hi])))
    fun s' ⟨⟨hc, hsi, hdx, hcx, hz, X, Y, hm, hXY⟩, hk⟩ => ⟨?_, hcx, hz⟩
  have e1 : s.gpr .rdx = Arith.coeffAddr (σ.gpr .rdx) (8 * i) := by
    rw [h.rdx]; exact congrArg (σ.gpr .rdx + BitVec.ofNat 64 ·) (by omega_using [])
  have e2 : s.gpr .rdx + BitVec.ofNat 64 16 = Arith.coeffAddr (σ.gpr .rdx) (8 * i + 4) := by
    rw [h.rdx, offAdd]; exact congrArg (σ.gpr .rdx + BitVec.ofNat 64 ·) (by omega_using [])
  have lw : ∀ e < 8, 8 * i + e < A.length →
      word (s.mem.readW (s.gpr .rsi) 128) e = BitVec.ofNat 16 (A.getD (8 * i + e) 0) := fun e he hl => by
    rw [word_readW _ _ he, h.rsi, at_add, ← h.dn.wds _ hl, at_add]
    rw [show 1384 + 16 * i + 2 * e = 1384 + 2 * (8 * i + e) by omega_using []]
  rw [e2, e1] at hm
  have hf : Frame [pR (σ.gpr .rdx)] s.mem s'.mem := by
    rw [hm]; exact Arith.frame_write2 (Frame.refl _ _) (by omega_using [hi]) (by omega_using [hi]) X Y
  refine ⟨dn_poly hp h.dn hf (hk.mono (by decide)), hc, by rw [hsi, h.rsi, at_add, Nat.mul_succ, Nat.add_assoc],
    by rw [hdx, h.rdx, offAdd, Nat.mul_succ], fun k hk hl => ?_⟩
  rw [hm, Arith.coeffAt_write128 _ _ (by omega_using [hi]) _ (by omega_using [hi, hk]),
    Arith.coeffAt_write128 _ _ (by omega_using [hi]) _ (by omega_using [hi, hk])]
  by_cases h1 : 8 * i + 4 ≤ k
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h1
    have hj : j < 4 := by omega_using [hk]
    rw [ifp ⟨h1, by omega_using [hj]⟩, Nat.add_sub_cancel_left, (hXY j hj).2, lw (4 + j) (by omega_using [hj]) (by omega_using [hl]),
      Nat.add_assoc]
  · rw [ifn (fun h => h1 h.1)]
    by_cases h2 : 8 * i ≤ k
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h2
      have hj : j < 4 := by omega_using [h1]
      rw [ifp ⟨h2, by omega_using [hj]⟩, Nat.add_sub_cancel_left, (hXY j hj).1, lw j (by omega_using [hj]) hl]
    · rw [ifn (fun h => h2 h.1)]
      exact h.val k (by omega_using [h2]) hl

theorem expand0_ok {A : List Nat} {s : State} (h : Dn σ pos A s) :
    WP isa (.block (rbConsts (etaOf σ) ++ ([.mov .rsi (.reg .rbx), .alu .add .rsi (.imm (BitVec.ofNat 32 oNib)),
      .mov .rdx (.reg .r15), .mov32 .rcx (.imm 32)] : List Instr))) s fun s' => Ex σ pos A 0 s' ∧
        s'.gpr .rcx = BitVec.ofNat 64 32 := by
  refine WP.mono (rbExpandArgs_ok (eta hp) s) fun s' ⟨⟨hc, hsi, hdx, hcx, hm⟩, hk⟩ => ⟨⟨dn_poly hp h
    (by rw [hm]; exact Frame.refl _ _) (hk.mono (by decide)), hc, by rw [hsi, h.env.rbx], ?_, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩, hcx⟩
  rw [hdx, h.env.r15]; exact (BitVec.add_zero _).symm

/-- The coefficients stored, and the length of the list returned in `rdi`. -/
theorem expand_ok {A : List Nat} {s : State} (h : Dn σ pos A s) : WP isa (rbExpand (etaOf σ)) s (Sx σ pos A) :=
  WP.seq (WP.mono (expand0_ok hp h) fun _ ⟨h1, hcx⟩ =>
    wp_countdown (by decide) (by decide) (Ex σ pos A) (fun _ hi _ hI _ => expand_step hp hi hI) (fun _ h => ⟨h.dn, h.val⟩) h1 hcx)

theorem end_ok {A : List Nat} {s : State} (h : Sx σ pos A s) :
    WP isa (.block (retJ ++ epi)) s fun s' => rbK.post σ s' ∧ gprPreserved σ s' := by
  have hl : (rbFold (etaOf σ) [] (H (B σ) 544)).length = min 256 A.length := by rw [← h.dn.val, coefs_length]
  refine WP.mono (retEpi_le (spOk hp) h.dn.env h.dn.rdi (Nat.lt_trans h.dn.len (by decide))) fun s' ⟨hax, hm, hg⟩ => ⟨⟨?_, fun hf => ?_⟩, hg⟩
  · rw [hax, hl]
    by_cases hA : 256 ≤ A.length
    · rw [ifp hA, ifp (Nat.min_eq_left hA)]
    · rw [ifn hA, ifn (by omega_using [hA])]
  · refine stored_polyIs (fun k hk => ?_) hf
    rw [hf] at hk
    have hA : k < A.length := by have h := hl.symm.trans hf; omega_using [h, hk]
    have hg : A.getD k 0 = A[k] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hA]; rfl
    rw [hm, h.val k hk hA, hg, outW_eq (eta hp) _ (h.dn.lt _ (List.getElem_mem hA)), ← h.dn.val, coefs,
      List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_take_of_lt hk, List.getElem?_eq_getElem hA]
    rfl

omit hp in
/-- Whether there are 256 half-bytes. -/
theorem cmp_ok {t : Nat} {s : State} (h : LE σ pos 272 t s) :
    WP isa (.block [.alu .cmp .rdi (.imm 256)]) s fun s' => LE σ pos 272 t s' ∧
      s'.cf = some (decide ((Ac σ t).length < 256)) := by
  refine WP.mono (WP.keep [.rdi] (Q := fun s' => s'.mem = s.mem ∧ s'.gpr .rdi = s.gpr .rdi ∧
      s'.cf = some (decide ((s.gpr .rdi).toNat < 256))) (by xrun; rfl) (by decide)) fun s' ⟨⟨hm, hd, hc⟩, hk⟩ => ⟨?_, ?_⟩
  · exact ⟨⟨h.env.keep hm (hk.mono (by decide)), by rw [hm]; exact h.out, (hk.gpr (by decide)).trans h.rsi,
      (hk.gpr (by decide)).trans h.r9, hd.trans h.rdi, (hk.gpr (by decide)).trans h.rcx, by rw [hm]; exact h.wds,
      fun e => (h.stream e).mem_eq hm⟩, h.le, h.len, h.lst⟩
  · rw [hc, h.rdi, ofNat64_toNat (by have := h.len; omega_arith)]

theorem cont_ok {t : Nat} {s : State} (h : LE σ pos 272 t s) (hl : (Ac σ t).length < 256) :
    WP isa (rbMore (etaOf σ)) s fun s' => ∃ t', LE σ pos 544 t' s' := by
  obtain rfl : t = 272 := h.lst.resolve_left (Nat.not_le_of_lt hl)
  exact WP.seq (WP.mono (count_ok hp h hl) fun _ ⟨h1, hs⟩ => WP.seq (WP.mono (more_ok hp h1 hs) fun _ h2 =>
    WP.seq (WP.mono (resume_ok hp h2) fun _ h3 => loop_ok hp (by decide) (by decide) (by decide) h3)))

omit hp in
/-- The scalar first loop. -/
theorem first_ok (hp : rbK.pre σ) {s : State} (h : LS σ pos 272 8 0 s) :
    WP isa (rbLoop (etaOf σ) 4) s fun s' => ∃ t, LE σ pos 272 t s' :=
  loop_ok hp (by decide) (by decide) (by decide) ⟨h.toPB, by decide, h.lt, h.len⟩

/-- The function for one `η`, with any first and last loops that do what the baseline ones do. -/
theorem short_correct {first last : Prog isa}
    (hf : ∀ pos s, LS σ pos 272 8 0 s → WP isa first s fun s' => ∃ t, LE σ pos 272 t s')
    (hl : ∀ pos A s, Dn σ pos A s → WP isa last s (Sx σ pos A))
    {η : Nat} (hη : etaOf σ = η) : WP isa (rbShort first last η) σ fun s' => rbK.post σ s' ∧ gprPreserved σ s' := by
  subst η
  refine WP.seq (WP.mono (pro_ok hp) fun _ h0 =>
    WP.seq (WP.mono (src_ok hp h0)
      fun _ ⟨pos, h1, hs⟩ => WP.seq (WP.mono (start_ok h1 hs) fun _ h2 =>
        WP.seq (WP.mono (hf pos _ h2) fun _ ⟨t, h3⟩ =>
          WP.seq (WP.mono (cmp_ok h3) fun s4 ⟨h4, hc⟩ => WP.seq (WP.mono (Q := fun s' => ∃ A, Dn σ pos A s') ?_
            fun _ ⟨_, h5⟩ => WP.seq (WP.mono (hl _ _ _ h5) fun _ h6 => end_ok hp h6)))))))
  by_cases hl : (Ac σ t).length < 256
  · refine WP.ite true (by show s4.cf = _; rw [hc, decide_eq_true hl]) (fun _ => ?_) (fun e => Bool.noConfusion e)
    exact WP.mono (cont_ok hp h4 hl) fun _ ⟨_, h5⟩ => ⟨_, done hp h5 (by decide) (.inl rfl)⟩
  · refine WP.ite false (by show s4.cf = _; rw [hc, decide_eq_false hl]) (fun e => Bool.noConfusion e) (fun _ => ?_)
    exact WP.block_nil ⟨_, done hp h4 (by decide) (.inr (Nat.le_of_not_lt hl))⟩

end

/-- The restored arguments and calling convention before the parameter branch. -/
structure Entry (σ s : State) : Prop where
  pre : rbK.pre s
  seed : s.gpr .rdi = σ.gpr .rdi
  eta : (s.gpr .rsi).setWidth 32 = (σ.gpr .rsi).setWidth 32
  out : s.gpr .rdx = σ.gpr .rdx
  scratch : s.gpr .rcx = σ.gpr .rcx
  ready : s.gpr .r8 = σ.gpr .r8
  bytes : bytesAt s.mem (σ.gpr .rdi) 66 = B σ
  preserved : gprPreserved σ s

section
variable {σ : State} {pos : BitVec 64} (hp : rbK.pre σ)
include hp

omit hp in
theorem Entry.post {s s' : State} (h : Entry σ s) (hp' : rbK.post s s') : rbK.post σ s' := by
  simpa only [rbK, etaOf, h.seed, h.eta, h.out, h.bytes] using hp'

omit hp in
theorem Entry.trans {s s' : State} (h : Entry σ s) (hg : gprPreserved s s') : gprPreserved σ s' := by
  refine ⟨fun r hr => (hg.1 r hr).trans (h.preserved.1 r hr), ?_⟩
  have hs : s.gpr .rsp = σ.gpr .rsp := h.preserved.1 _ (by decide)
  rw [← hs, hg.2, hs]
  exact h.preserved.2

/-- Comparing the public parameter changes only flags. -/
theorem entry_cmp_ok : WP isa (.block [.alu32 .cmp .rsi (.imm 2)]) σ fun s =>
    Entry σ s ∧ s.zf = some ((σ.gpr .rsi).setWidth 32 - 2 == 0) := by
  refine WP.mono (WP.keep [.rsi] (Q := fun s => s.mem = σ.mem ∧ s.gpr .rsi = σ.gpr .rsi ∧
      s.zf = some ((σ.gpr .rsi).setWidth 32 - 2 == 0)) (by xrun) (by decide))
    fun s ⟨⟨hm, hsi, hz⟩, hk⟩ => ?_
  have hg : ∀ r, s.gpr r = σ.gpr r := fun r => by
    by_cases hr : r = .rsi
    · subst hr; exact hsi
    · exact hk.gpr (by simp [hr])
  refine ⟨⟨?_, hg _, congrArg (BitVec.setWidth 32) (hg _), hg _, hg _, hg _, by rw [hm],
    ⟨fun r _ => hg r, by rw [hm]⟩⟩, hz⟩
  simpa only [rbK, etaOf, retR, hk.2.1, hk.2.2, hg, hm] using hp

end

/-- The complete staged sampler has the original four-block postcondition. -/
theorem correct {first last : Nat → Prog isa} (hf : ∀ σ pos s, rbK.pre σ → LS σ pos 272 8 0 s →
      WP isa (first (etaOf σ)) s fun s' => ∃ t, LE σ pos 272 t s')
    (hl : ∀ σ pos A s, rbK.pre σ → Dn σ pos A s → WP isa (last (etaOf σ)) s (Sx σ pos A))
    (hx : (rejBoundedWith first last).allInstrs (fun i => !loadsMxcsr i) = true) (σ : State) (hp : rbK.pre σ) :
    ∃ t s', Exec isa (rejBoundedWith first last) σ t s' ∧ abiPreserved σ s' ∧ rbK.post σ s' := by
  have hw : WP isa (rejBoundedWith first last) σ fun s' => rbK.post σ s' ∧ gprPreserved σ s' := by
    refine WP.seq (WP.mono (entry_cmp_ok hp) fun s ⟨h, hz⟩ => ?_)
    have hv : (σ.gpr .rsi).setWidth 32 = BitVec.ofNat 32 (etaOf σ) := by
      simp only [etaOf, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have he : etaOf s = etaOf σ := congrArg BitVec.toNat h.eta
    rcases eta hp with h2 | h4
    · refine WP.ite true (by show s.zf = _; rw [hz, hv, h2]; rfl)
        (fun _ => WP.mono (short_correct h.pre (fun pos s' hs => he.trans h2 ▸ hf s pos s' h.pre hs)
          (fun pos A s' hs => he.trans h2 ▸ hl s pos A s' h.pre hs) (he.trans h2)) fun s' ⟨hr, hg⟩ => ⟨h.post hr, h.trans hg⟩)
        (fun h => by contradiction)
    · refine WP.ite false (by show s.zf = _; rw [hz, hv, h4]; rfl)
        (fun h => by contradiction)
        (fun _ => WP.mono (short_correct h.pre (fun pos s' hs => he.trans h4 ▸ hf s pos s' h.pre hs)
          (fun pos A s' hs => he.trans h4 ▸ hl s pos A s' h.pre hs) (he.trans h4)) fun s' ⟨hr, hg⟩ => ⟨h.post hr, h.trans hg⟩)
  obtain ⟨t, s', he, hr, hg⟩ := hw
  exact ⟨t, s', he, abiPreserved_of_exec hx he hg, hr⟩

theorem mx_short : (rejBoundedWith (fun η => rbLoop η 4) rbExpand).allInstrs (fun i => !loadsMxcsr i) = true :=
  (by lit_decide : rejBoundedShort.allInstrs (fun i => !loadsMxcsr i) = true)

theorem mx_avx2 : (rejBoundedWith rbLoopY rbExpandY).allInstrs (fun i => !loadsMxcsr i) = true :=
  (by lit_decide : rejBoundedAvx2.allInstrs (fun i => !loadsMxcsr i) = true)

end RejBoundedShort
end VG.Proof.MlDsa.X86_64.Sample
