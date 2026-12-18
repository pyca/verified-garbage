module

-- separate module: a stage of forsPk's proof, rebuilt only when it changes

public import VerifiedGarbage.Proof.SlhDsa.Arm.VerifyForsTree
import VerifiedGarbage.Proof.SlhDsa.Lemmas
import VerifiedGarbage.Proof.SlhDsa.VerifySpec
import VerifiedGarbage.Proof.Framework.Arm.Exec
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega

/-!
# SLH-DSA on ARMv7, `forsPk`: `T_k` of the roots, and correctness

`pkFors` (`T_k` of the roots in lane 0 of `B`, to `oMsg`: `pk_ok`), the
restores, the whole function (`forsPk_wp`), and the FORS public key it
computes, `forsPkFromSig` (`forsPk_correct`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.Arm.VerifyFors

open VG VG.Arm VG.Arm.Steps
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.Arm (Layout setField setFieldR copyWords)
open VG.Proof.SlhDsa (adrsOf path)
open VG.Proof.SlhDsa.Arm.Blocks
open VG.Proof.SlhDsa.Arm.VerifyBase

variable {p : Params}

/-- The FORS public key the roots give. -/
def pkOf (p : Params) (σ : State) (pk a : List Byte) (I : Nat → Nat) : List Byte :=
  T p pk (adrsOf a 4 (σ.gpr .r2).toNat 0 0) ((List.range p.k).flatMap fun i => node p σ pk a I i p.a)

/-- `pkFors`: `T_k` of the roots, with the type `FORS_ROOTS`, to `oMsg`. -/
theorem pk_ok (hP : VP p) {σ : State} (c : Ctx p σ) {pk a : List Byte} {I : Nat → Nat}
    (T : Thash4Impl p.family p.n) (name : String) {u : State} (hu : TI p σ pk a I p.k u) :
    WP isa (Impl.SlhDsa.Arm.Fors.pkFors (Impl.SlhDsa.Arm.Shake.layout p) p.k name T.code) u fun w =>
      FB p σ pk a I w ∧ bytesAt w.mem (at' (σ.gpr .r0) Layout.oMsg) p.n = pkOf p σ pk a I := by
  have hn := hP.n32
  have hn16 := hP.n16
  have hn4 := hP.n4
  have hk := hP.k
  have hk1 := hP.k1
  have hkn : p.k * p.n ≤ 33 * 32 := Nat.mul_le_mul hk hn
  have hfit := c.fit
  have hLB0 : Layout.laneB 0 = 3264 := rfl
  have hw4 : 4 * (p.n / 4) = p.n := hP.nw
  have hfb := hu.fb
  have hwu : (⟨State.addr (σ.gpr .r0), 65536⟩ : Region) ∈ u.wr := by rw [hfb.wr]; exact c.scr
  have hao : (Impl.SlhDsa.Arm.Shake.layout p).adrsOff = p.n := rfl
  have hmo : (Impl.SlhDsa.Arm.Shake.layout p).msgOff = p.n + 32 := rfl
  have hB : (σ.gpr .r0).toNat + Layout.laneB 0 < 2 ^ 32 := by omega
  unfold Impl.SlhDsa.Arm.Fors.pkFors
  simp only [hao, hmo, List.append_assoc]
  refine WP.seq (lea_ok (.inl (by decide)) fun u₁ v₁ => ?_)
  have e1 : u₁.gpr .r1 = σ.gpr .r0 + BitVec.ofNat 32 (Layout.laneB 0) := by rw [v₁.gpr, hfb.r4]
  have hw1 : (⟨State.addr (σ.gpr .r0), 65536⟩ : Region) ∈ u₁.wr := by rw [v₁.wr]; exact hwu
  refine setField_ok (by decide) (by omega) (by decide) (by rw [e1, toNat_add32 hB]; omega)
    (by rw [e1, at'_shift hB]; exact in_scr hw1 (by omega)) fun u₂ v₂ => ?_
  rw [e1, at'_shift hB, show Layout.laneB 0 + (p.n + 16) = Layout.laneB 0 + p.n + 16 by omega] at v₂
  have e2 : u₂.gpr .r1 = σ.gpr .r0 + BitVec.ofNat 32 (Layout.laneB 0) := by rw [v₂.gpr _ (by decide), e1]
  refine setFieldR_ok (by decide) (by omega) (by rw [e2, toNat_add32 hB]; omega)
    (by rw [e2, at'_shift hB, v₂.keep.wr]; exact in_scr hw1 (by omega)) fun u₃ v₃ => ?_
  rw [e2, at'_shift hB, v₂.gpr _ (by decide), v₁.other _ (by decide), hfb.r5,
    show Layout.laneB 0 + (p.n + 20) = Layout.laneB 0 + p.n + 20 by omega] at v₃
  have e3 : u₃.gpr .r1 = σ.gpr .r0 + BitVec.ofNat 32 (Layout.laneB 0) := by rw [v₃.gpr _ (by decide), e2]
  refine setField_ok (by decide) (by omega) (by decide) (by rw [e3, toNat_add32 hB]; omega)
    (by rw [e3, at'_shift hB, v₃.keep.wr, v₂.keep.wr]; exact in_scr hw1 (by omega)) fun u₄ v₄ => ?_
  rw [e3, at'_shift hB, show Layout.laneB 0 + (p.n + 24) = Layout.laneB 0 + p.n + 24 by omega] at v₄
  have e4 : u₄.gpr .r1 = σ.gpr .r0 + BitVec.ofNat 32 (Layout.laneB 0) := by rw [v₄.gpr _ (by decide), e3]
  rw [← List.append_nil (Impl.SlhDsa.Arm.setField .r1 (p.n + 28) 0)]
  refine setField_ok (by decide) (by omega) (by decide) (by rw [e4, toNat_add32 hB]; omega)
    (by rw [e4, at'_shift hB, v₄.keep.wr, v₃.keep.wr, v₂.keep.wr]; exact in_scr hw1 (by omega))
    fun u₅ v₅ => WP.block_nil ?_
  rw [e4, at'_shift hB, show Layout.laneB 0 + (p.n + 28) = Layout.laneB 0 + p.n + 28 by omega] at v₅
  have r4₅ : u₅.gpr .r4 = σ.gpr .r0 := by
    rw [v₅.gpr _ (by decide), v₄.gpr _ (by decide), v₃.gpr _ (by decide), v₂.gpr _ (by decide),
      v₁.other _ (by decide), hfb.r4]
  have g5 : ∀ r, r ≠ .r1 → r ≠ .r12 → u₅.gpr r = u.gpr r := fun r h1 h12 => by
    rw [v₅.gpr _ h12, v₄.gpr _ h12, v₃.gpr _ h12, v₂.gpr _ h12, v₁.other _ h1]
  have k5 : Keep u u₅ := (upd_keep v₁).trans (v₂.keep.trans (v₃.keep.trans (v₄.keep.trans v₅.keep)))
  have fF : Frame [⟨at' (σ.gpr .r0) (Layout.laneB 0 + p.n + 16), 16⟩] u.mem u₅.mem := by
    have f2 := frame_widen (y := Layout.laneB 0 + p.n + 16) (L := 16) v₂.frame (by lay) (by lay)
    have f3 := frame_widen (y := Layout.laneB 0 + p.n + 16) (L := 16) v₃.frame (by lay) (by lay)
    have f4 := frame_widen (y := Layout.laneB 0 + p.n + 16) (L := 16) v₄.frame (by lay) (by lay)
    have f5 := frame_widen (y := Layout.laneB 0 + p.n + 16) (L := 16) v₅.frame (by lay) (by lay)
    rw [v₁.mem] at f2
    exact f2.trans (f3.trans (f4.trans f5))
  have hrt : rB p 0 + p.k * p.n ≤ Layout.laneB 0 + Layout.strideB := by simp only [rB]; lay
  have ti5 : TI p σ pk a I p.k u₅ := hu.mono hP k5.sp k5.rd k5.wr
    (fun r hr => g5 r (by rcases hr with h | h | h | h | h | h <;> subst h <;> decide)
      (by rcases hr with h | h | h | h | h | h <;> subst h <;> decide)) fF
    (fun r hr => by rw [List.mem_singleton.mp hr]; exact inCh_laneB0 hP _ (by lay) (by lay))
    (fun r hr => by rw [List.mem_singleton.mp hr]; exact low_disj _ (.inl (by lay)) (by lay))
    (fun r hr => by rw [List.mem_singleton.mp hr]; exact disj_scr _ (.inr (by simp only [rB]; lay)) (by lay) (by lay))
  have b16 : bytesAt u₅.mem (at' (σ.gpr .r0) (Layout.laneB 0 + p.n + 16)) 4 = toByte 4 4 := by
    rw [keepB v₅.frame (by lay) (by lay) (by lay), keepB v₄.frame (by lay) (by lay) (by lay),
      keepB v₃.frame (by lay) (by lay) (by lay), v₂.bytes]
  have b20 : bytesAt u₅.mem (at' (σ.gpr .r0) (Layout.laneB 0 + p.n + 20)) 4 = toByte (σ.gpr .r2).toNat 4 := by
    rw [keepB v₅.frame (by lay) (by lay) (by lay), keepB v₄.frame (by lay) (by lay) (by lay), v₃.bytes]
  have b24 : bytesAt u₅.mem (at' (σ.gpr .r0) (Layout.laneB 0 + p.n + 24)) 4 = toByte 0 4 := by
    rw [keepB v₅.frame (by lay) (by lay) (by lay), v₄.bytes]
  have b28 : bytesAt u₅.mem (at' (σ.gpr .r0) (Layout.laneB 0 + p.n + 28)) 4 = toByte 0 4 := by
    exact v₅.bytes
  have hw5 : (⟨State.addr (σ.gpr .r0), 65536⟩ : Region) ∈ u₅.wr := by rw [k5.wr]; exact hwu
  have hlen : (p.n + 32 + p.k * p.n) % 8 = 0 := by
    rcases hP.n with e | e <;> rw [e] <;> omega
  have hlB : p.n + 32 + p.k * p.n ≤ Layout.strideB := by lay
  refine WP.seq (tcall_wp (o := Layout.oB) (st := Layout.strideB) (len := p.n + 32 + p.k * p.n) (by lay) (by lay)
    (by omega) hlen hlB (by lay) hP.fam.lenK hfit T name r4₅ hw5 (ti5.fb.env.midAt (ti5.fb.env.seedB 0 (by decide))) fun w hrd hwr hsp hpres hfr hout => ?_)
  have hLB : Layout.oB = Layout.laneB 0 := rfl
  rw [hLB] at hout hfr
  have e₁ := ti5.fb.env.seedB 0 (by decide)
  have e₂ := ti5.fb.env.adrsB 0 (by decide)
  have hroots : bytesAt u₅.mem (at' (σ.gpr .r0) (Layout.laneB 0 + p.n + 32)) (p.k * p.n) =
      (List.range p.k).flatMap fun i => node p σ pk a I i p.a := by
    rw [bytesAt_flat]
    refine flatMap_range_congr fun i hi => ?_
    rw [← at'_add, ← ti5.roots i hi]
  rw [lane_msg e₁ e₂ b16 b20 b24 b28, hroots, e₁,
    hP.fam.tw.T _ _ _ (env_pk_len ti5.fb.env) (Proof.SlhDsa.adrsOf_length (env_a_len ti5.fb.env) _ _ _ _)] at hout
  have r4w : w.gpr .r4 = σ.gpr .r0 := by rw [hpres _ (by decide) (by decide), r4₅]
  have fbw : FB p σ pk a I w := ti5.fb.mono hP hsp hrd hwr (hpres _ (by decide) (by decide))
    (hpres _ (by decide) (by decide)) (hpres _ (by decide) (by decide)) hfr (inCh_tchB hP _)
    (tch_low _ (by lay) (by lay) (by lay))
  have hB' : (σ.gpr .r0).toNat + (Layout.laneB 0 + p.n + 32) < 2 ^ 32 := by lay
  refine lea_ok (.inl (by decide)) fun w₁ x₁ => ?_
  have e0 : w₁.gpr .r0 = σ.gpr .r0 + BitVec.ofNat 32 (Layout.laneB 0 + p.n + 32) := by
    rw [x₁.gpr, r4w, Nat.add_assoc]
  have r4₁ : w₁.gpr .r4 = σ.gpr .r0 := by rw [x₁.other _ (by decide), r4w]
  have hww : (⟨State.addr (σ.gpr .r0), 65536⟩ : Region) ∈ w₁.wr := by
    rw [x₁.wr, hwr, k5.wr]; exact hwu
  have esrc : at' (w₁.gpr .r0) 0 = at' (σ.gpr .r0) (Layout.laneB 0 + p.n + 32) := by
    rw [e0, at'_shift hB', Nat.add_zero]
  refine WP.mono (copyWords_ok (t := .r4) (sr := .r0) (d₁ := 0) (d₂ := Layout.oMsg) (w := p.n / 4) (by decide)
    (by decide) (by omega) (by lay) (by rw [e0, toNat_add32 hB']; omega) (by rw [r4₁]; lay)
    (by rw [esrc, hw4]; exact in_scr' hww (by lay)) (by rw [r4₁, hw4]; exact in_scr hww (by lay))
    (by rw [r4₁, esrc, hw4]; exact disj_scr _ (.inl (by lay)) (by lay) (by lay))) fun y hy => ?_
  rw [r4₁, esrc, hw4] at hy
  have fb₁ : FB p σ pk a I w₁ := by
    have := fbw
    exact ⟨by rw [r4₁], by rw [x₁.other _ (by decide), fbw.r5], by rw [x₁.other _ (by decide), fbw.r11],
      by rw [x₁.sp, this.sp], by rw [x₁.rd, this.rd], by rw [x₁.wr, this.wr], by rw [x₁.mem]; exact this.env,
      fun i hi => by rw [x₁.mem]; exact this.saved i hi, fun i hi => by rw [x₁.mem]; exact this.fidx i hi,
      by rw [x₁.mem]; exact this.frame⟩
  refine ⟨fb₁.monoMsg hP hy.keep.sp hy.keep.rd hy.keep.wr (hy.gpr _ (by decide) (by decide))
    (hy.gpr _ (by decide) (by decide)) (hy.gpr _ (by decide) (by decide)) hy.frame, ?_⟩
  rw [bytesAt_ext hy.bytes, x₁.mem, hout]
  rfl

/-! ## The restores, and the whole function -/

/-- What `forsPk` leaves. -/
structure FPost (p : Params) (σ : State) (pk a : List Byte) (I : Nat → Nat) (s : State) : Prop where
  abi : abiPreserved σ s
  env : Env p s.mem (σ.gpr .r0) pk a
  frame : Frame (changes p (σ.gpr .r0)) σ.mem s.mem
  msg : bytesAt s.mem (at' (σ.gpr .r0) Layout.oMsg) p.n = pkOf p σ pk a I

theorem restore_ok {σ : State} (c : Ctx p σ) {pk a : List Byte} {I : Nat → Nat} {t : State}
    (hb : FB p σ pk a I t) {Q : State → Prop}
    (k : ∀ t', t'.mem = t.mem → t'.sp = t.sp → (∀ r ∈ preserved, t'.gpr r = σ.gpr r) → Q t') :
    WP isa (.block (Impl.SlhDsa.Arm.restoreRegs 2 fsaved)) t Q := by
  have hfit := c.fit
  have hlen : fsaved.length = 8 := rfl
  have hwt : (⟨State.addr (σ.gpr .r0), 65536⟩ : Region) ∈ t.wr := by rw [hb.wr]; exact c.scr
  refine WP.mono (restoreRegsAt_ok (s := t) (o := Layout.oSave 2 0) (rs := fsaved) (by decide) (by decide)
    (by rw [hb.r4, hlen]; lay) (by rw [hb.r4, hlen]; exact in_scr' hwt (by lay)))
    fun t' rp => k t' rp.mem rp.keep.sp fun r hr => ?_
  by_cases h11 : r = .r11
  · subst h11; rw [rp.other _ (by decide), hb.r11]
  · have hr' : r ∈ fsaved := by
      simp only [preserved, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | decide | exact absurd rfl h11
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr'
    rw [rp.regs i hi, hb.r4]
    exact hb.saved i hi

theorem forsPk_wp (hP : VP p) {σ : State} (c : Ctx p σ) {pk a : List Byte} (hE : Env p σ.mem (σ.gpr .r0) pk a)
    (T : Thash4Impl p.family p.n) {f : Impl.SlhDsa.Arm.Shake.Fns} (ht4 : f.t4 = T.code) :
    WP isa (Impl.SlhDsa.Arm.Verify.forsPk p f) σ (FPost p σ pk a (Ix p σ.mem (σ.gpr .r0))) := by
  have hIa : ∀ i < p.k, Ix p σ.mem (σ.gpr .r0) i < 2 ^ p.a := fun i _ => ix_lt _ _ _ _
  unfold Impl.SlhDsa.Arm.Verify.forsPk
  refine WP.seq (WP.mono (entry_ok hP c hE) fun t₁ h₁ => ?_)
  have g₁ : TL p σ pk a (Ix p σ.mem (σ.gpr .r0)) p.k t₁ :=
    ⟨hP.k1, Nat.le_refl _, by rw [Nat.sub_self]; exact h₁⟩
  refine WP.seq (WP.mono (wpLoop (fun m => decide (m ≠ 1)) (· - 1) (tree_step hP c hIa T ht4) p.k g₁)
    fun t₂ h₂ => ?_)
  refine WP.seq ?_
  rw [ht4]
  refine WP.mono (pk_ok hP c T f.t4name h₂) fun t₃ ⟨h₃, m₃⟩ => ?_
  exact restore_ok c h₃ fun t₄ e₄ sp₄ cs₄ =>
    ⟨⟨cs₄, by rw [sp₄, h₃.sp]⟩, by rw [e₄]; exact h₃.env, by rw [e₄]; exact h₃.frame, by rw [e₄]; exact m₃⟩

/-! ## Correctness -/

theorem forsPk_correct (hP : VP p) (T : Thash4Impl p.family p.n) {f : Impl.SlhDsa.Arm.Shake.Fns}
    (ht4 : f.t4 = T.code) :
    ∀ s, (forsPkContract p).pre s → ∃ t s', Exec isa (Impl.SlhDsa.Arm.Verify.forsPk p f) s t s' ∧
      abiPreserved s s' ∧ (forsPkContract p).post s s' := by
  intro s ⟨R, ⟨pk, a, hE⟩⟩
  have c : Ctx p s := ⟨R⟩
  obtain ⟨t, s', he, q⟩ := forsPk_wp hP c hE T ht4
  refine ⟨t, s', he, q.abi, fun pk' a' hE' => ?_⟩
  obtain ⟨e₁, e₂⟩ := env_unique hE hE'
  subst e₁ e₂
  refine ⟨q.env, ?_, q.frame⟩
  have hsl := c.sig_fit
  rw [q.msg, forsPkFromSig_eq p (env_a_len hE) (s.gpr .r2).isLt hP.ka]
  simp only [pkOf]
  refine congrArg (Spec.SlhDsa.T p pk _) (flatMap_range_congr fun i hi => ?_)
  have hpc0 := sig_piece (p := p) hi (Nat.zero_le _)
  have hpca := sig_piece (p := p) hi (Nat.le_refl _)
  have hA : ((bytesAt s.mem (State.addr (s.gpr .r1)) p.forsSigLen).drop (p.n * (i * (p.a + 1) + 1))).take
      (p.a * p.n) = bytesAt s.mem (at' (s.gpr .r1) ((i * (p.a + 1) + 1) * p.n)) (p.a * p.n) := by
    have e : p.n * (i * (p.a + 1) + 1) + p.a * p.n = (i * (p.a + 1) + p.a) * p.n + p.n := by
      rw [Nat.mul_comm p.n, Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
    rw [drop_take_bytes _ _ (by rw [e]; exact hpca), Nat.mul_comm p.n]
  have hS : chunk (bytesAt s.mem (State.addr (s.gpr .r1)) p.forsSigLen) p.n (i * (p.a + 1)) =
      bytesAt s.mem (at' (s.gpr .r1) ((i * (p.a + 1) + 0) * p.n)) p.n := by
    rw [chunk, drop_take_bytes _ _ (by rw [Nat.mul_comm p.n]; rw [Nat.add_zero] at hpc0; exact hpc0),
      Nat.mul_comm p.n, Nat.add_zero]
    rfl
  simp only [node, leafNum, Ix, sigAt]
  rw [hA, hS]

end VG.Proof.SlhDsa.Arm.VerifyFors
