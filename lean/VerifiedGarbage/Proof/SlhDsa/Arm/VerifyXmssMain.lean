module

-- separate module: a stage of xmssPk's proof, rebuilt only when it changes

public import VerifiedGarbage.Proof.Framework.Arm.SavedFp
public import VerifiedGarbage.Proof.Framework.Arm.CodeFp
meta import VerifiedGarbage.Proof.Framework.Arm.CodeFp
public import VerifiedGarbage.Proof.SlhDsa.Arm.VerifyXmssPath
import VerifiedGarbage.Proof.SlhDsa.Lemmas
import VerifiedGarbage.Proof.SlhDsa.VerifySpec
import VerifiedGarbage.Proof.Framework.Arm.Exec
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega

/-!
# SLH-DSA on ARMv7, `xmssPk`: the heights, and correctness

A height of the path (`path_ok`), the heights' loop (`path_step`), the root
to `oMsg` and the restores, the whole function (`xmssPk_wp`), and the root it
computes, `xmssPkFromSig` (`xmssPk_correct`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.Arm.VerifyXmss

open VG VG.Arm VG.Arm.Steps
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.Arm (Layout setField setFieldR copyWords)
open VG.Proof.SlhDsa (adrsOf path)
open VG.Proof.SlhDsa.Arm.Blocks
open VG.Proof.SlhDsa.Arm.VerifyBase
open VG.Proof.SlhDsa.Arm.VerifyFors (fA mA rB at'_shift toNat_add32 InCh inCh_laneA0 inCh_tchA
  low low_disj tch_low zf_eq eval_ne_dec frame_ch)

variable {p : Params}

/-- Height `z < h′` of the path: node `z + 1`. -/
theorem path_ok (hP : VP p) {σ : State} (c : Ctx p σ) {pk a : List Byte} (T : Thash4Impl p.family p.n)
    {f : Impl.SlhDsa.Arm.Shake.Fns} (ht4 : f.t4 = T.code) {z : Nat} (hz : z < p.hp) {u : State}
    (hu : PI p σ pk a z u) :
    WP isa (Impl.SlhDsa.Arm.Verify.pathBody p f) u fun y => PI p σ pk a (z + 1) y ∧ y.z = decide (z + 1 = p.hp) := by
  have hn := hP.n32
  have hn16 := hP.n16
  have hh := hP.hp
  have hfit := c.fit
  have hLA0 : Layout.laneA 0 = 2752 := rfl
  have hi := idx_lt hP c
  have hwu : (⟨State.addr (σ.gpr .r0), 65536⟩ : Region) ∈ u.wr := by rw [hu.xb.wr]; exact c.scr
  unfold Impl.SlhDsa.Arm.Verify.pathBody
  refine WP.seq (WP.mono (pp1_ok hP c hz hu) fun v ⟨g1, m1, sp1, rd1, wr1, r21, zf1⟩ => ?_)
  have h4v : v.gpr .r4 = σ.gpr .r0 := by rw [g1 _ (by decide) (by decide) (by decide), hu.xb.r4]
  have hfv : Frame (changes p (σ.gpr .r0)) σ.mem v.mem := by rw [m1]; exact hu.xb.frame
  refine WP.seq (WP.mono (pp2_ok (pk := pk) (a := a) hP c hz h4v r21 (by rw [wr1]; exact hwu)
    (by rw [rd1, hu.xb.rd]) (by rw [m1]; exact hu.nd) hfv zf1) fun w ⟨g2, k2, f2, b2⟩ => ?_)
  have gw : ∀ r, r ≠ .r0 → r ≠ .r2 → r ≠ .r3 → r ≠ .r12 → w.gpr r = u.gpr r := fun r h0 h2 h3 h12 => by
    rw [g2 r h12, g1 r h0 h2 h3]
  refine WP.seq (WP.mono (pp3_ok (p := p) (z := z) (L := idxOf σ) (by omega) (by omega) hn hfit
      (by rw [gw _ (by decide) (by decide) (by decide) (by decide), hu.xb.r4])
      (by rw [gw _ (by decide) (by decide) (by decide) (by decide), hu.r10])
      (by rw [gw _ (by decide) (by decide) (by decide) (by decide), hu.r9])
      (by rw [k2.wr, wr1]; exact hwu)) fun x ⟨g3, r113, k3, f3, b16, b20, b24, b28⟩ => ?_)
  have gx : ∀ r, r ≠ .r0 → r ≠ .r2 → r ≠ .r3 → r ≠ .r9 → r ≠ .r12 → x.gpr r = u.gpr r :=
    fun r h0 h2 h3 h11 h12 => by rw [g3 r h0 h11 h12, gw r h0 h2 h3 h12]
  have h4x : x.gpr .r4 = σ.gpr .r0 := by
    rw [gx _ (by decide) (by decide) (by decide) (by decide) (by decide), hu.xb.r4]
  have hwx : (⟨State.addr (σ.gpr .r0), 65536⟩ : Region) ∈ x.wr := by rw [k3.wr, k2.wr, wr1]; exact hwu
  have fx : Frame [⟨at' (σ.gpr .r0) (fA p 16), 16 + 2 * p.n⟩] u.mem x.mem := by
    rw [← m1]
    exact (frame_widen f2 (by xlay) (by xlay)).trans (frame_widen f3 (by xlay) (by xlay))
  have bm : bytesAt x.mem (at' (σ.gpr .r0) (mA p)) (2 * p.n) = pMsg p σ pk a z := by
    rw [keepB f3 (by xlay) (by xlay) (by xlay), b2]
  have xbx : XB p σ pk a x := hu.xb.mono hP (by rw [k3.sp, k2.sp, sp1]) (by rw [k3.rd, k2.rd, rd1])
    (by rw [k3.wr, k2.wr, wr1]) (gx _ (by decide) (by decide) (by decide) (by decide) (by decide))
    (gx _ (by decide) (by decide) (by decide) (by decide) (by decide))
    (gx _ (by decide) (by decide) (by decide) (by decide) (by decide)) fx
    (fun r hr => by rw [List.mem_singleton.mp hr]; exact inCh_laneA0 hP _ (by xlay) (by xlay))
    (fun r hr => by rw [List.mem_singleton.mp hr]; exact low_disj _ (.inl (by xlay)) (by xlay))
  have hlen : (3 * p.n + 32) % 8 = 0 := by rcases hP.n with e | e <;> rw [e]
  refine WP.seq ?_
  rw [ht4]
  refine tcall_wp (o := Layout.oA) (st := Layout.strideA) (len := 3 * p.n + 32) (by xlay) (by xlay) (by omega) hlen
    (by xlay) (by xlay) hP.fam.lenH hfit T f.t4name h4x hwx (xbx.env.midAt (xbx.env.seedA 0 (by decide))) fun y hrd hwr hsp hpres hfr hout => ?_
  have hLA : Layout.oA = Layout.laneA 0 := rfl
  rw [hLA] at hout hfr
  have e₁ := xbx.env.seedA 0 (by decide)
  have e₂ := xbx.env.adrsA 0 (by decide)
  rw [show 3 * p.n + 32 = p.n + 32 + 2 * p.n by omega, lane_msg e₁ e₂ b16 b20 b24 b28, bm,
    e₁, hP.fam.tw.H _ _ _ (env_pk_len xbx.env) (Proof.SlhDsa.adrsOf_length (env_a_len xbx.env) _ _ _ _),
    ← pnode_succ hP hz] at hout
  have r10y : y.gpr .r10 = BitVec.ofNat 32 z := by
    rw [hpres _ (by decide) (by decide), gx _ (by decide) (by decide) (by decide) (by decide) (by decide), hu.r10]
  refine wp_dp (op := .add) (eval_imm (by decide)) fun y₁ v₁ => wp_cmp (eval_imm (enc_small (by omega)))
    fun y₂ e₂' f₂ => ?_
  refine WP.block_nil ⟨⟨xbx.mono hP (by rw [f₂.sp, v₁.sp, hsp]) (by rw [f₂.rd, v₁.rd, hrd])
      (by rw [f₂.wr, v₁.wr, hwr])
      (by rw [e₂', v₁.other _ (by decide), hpres _ (by decide) (by decide)])
      (by rw [e₂', v₁.other _ (by decide), hpres _ (by decide) (by decide)])
      (by rw [e₂', v₁.other _ (by decide), hpres _ (by decide) (by decide)])
      (by rw [f₂.mem, v₁.mem]; exact hfr) (inCh_tchA hP _) (tch_low _ (by xlay) (by xlay) (by xlay)),
    by omega, ?_, ?_, ?_⟩, ?_⟩
  · rw [e₂', v₁.gpr]; simp only [dpAp]; rw [r10y]; exact (BitVec.ofNat_add z 1).symm
  · rw [e₂', v₁.other _ (by decide), hpres _ (by decide) (by decide), r113]
  · rw [f₂.mem, v₁.mem]; exact hout
  · rw [f₂.z, v₁.gpr]; simp only [dpAp]
    rw [r10y, show BitVec.ofNat 32 z + 1 = BitVec.ofNat 32 (z + 1) from (BitVec.ofNat_add z 1).symm]
    exact zf_eq (by omega) (by omega)

/-- The heights' loop at measure `m`: height `h′ - m`. -/
def PL (p : Params) (σ : State) (pk a : List Byte) (m : Nat) (u : State) : Prop :=
  1 ≤ m ∧ m ≤ p.hp ∧ PI p σ pk a (p.hp - m) u

theorem path_step (hP : VP p) {σ : State} (c : Ctx p σ) {pk a : List Byte} (T : Thash4Impl p.family p.n)
    {f : Impl.SlhDsa.Arm.Shake.Fns} (ht4 : f.t4 = T.code) (m : Nat) (u : State) (hu : PL p σ pk a m u) :
    WP isa (Impl.SlhDsa.Arm.Verify.pathBody p f) u fun u' => isa.eval .ne u' = some (decide (m ≠ 1)) ∧
      (decide (m ≠ 1) = false → PI p σ pk a p.hp u') ∧
      (decide (m ≠ 1) = true → m - 1 < m ∧ PL p σ pk a (m - 1) u') := by
  obtain ⟨hm1, hmh, hi⟩ := hu
  refine WP.mono (path_ok hP c T ht4 (by omega) hi) fun y ⟨hy, zf⟩ => ⟨?_, fun hd => ?_, fun hd => ?_⟩
  · rw [eval_ne_dec zf]; congr 1; exact decide_eq_decide.mpr (by omega)
  · have : m = 1 := by simpa using hd
    subst this
    rwa [show p.hp - 1 + 1 = p.hp by omega] at hy
  · have : m ≠ 1 := by simpa using hd
    exact ⟨by omega, by omega, by omega, by rwa [show p.hp - (m - 1) = p.hp - m + 1 by omega]⟩

/-- The start of the path. -/
theorem pstart_ok {σ : State} {pk a : List Byte} {u : State} (hu : XB p σ pk a u)
    (hm : bytesAt u.mem (at' (σ.gpr .r0) (mA p)) p.n = wpk p σ pk a) :
    WP isa (.block [.mov .r10 (.imm 0), Impl.SlhDsa.Arm.mov .r9 .r5]) u (PI p σ pk a 0) := by
  refine wp_mov (eval_imm (by decide)) fun u₁ v₁ => wp_movr fun u₂ v₂ => WP.block_nil ?_
  have k2 : Keep u u₂ := (upd_keep v₁).trans (upd_keep v₂)
  refine ⟨⟨by rw [v₂.other _ (by decide), v₁.other _ (by decide), hu.r4],
      by rw [v₂.other _ (by decide), v₁.other _ (by decide), hu.r5],
      by rw [v₂.other _ (by decide), v₁.other _ (by decide), hu.r6], by rw [k2.sp, hu.sp], by rw [k2.rd, hu.rd],
      by rw [k2.wr, hu.wr], by rw [v₂.mem, v₁.mem]; exact hu.env,
      fun i hi => by rw [v₂.mem, v₁.mem]; exact hu.saved i hi, fun i hi => by rw [v₂.mem, v₁.mem]; exact hu.dig i hi,
      by rw [v₂.mem, v₁.mem]; exact hu.frame⟩, Nat.zero_le _, by rw [v₂.other _ (by decide), v₁.gpr]; rfl, ?_, ?_⟩
  · rw [v₂.gpr, v₁.other _ (by decide), hu.r5, Nat.pow_zero, Nat.div_one, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · rw [v₂.mem, v₁.mem, hm]; rfl

/-! ## The root to `oMsg`, and the restores -/

/-- `XB` across a write of `oMsg`. -/
theorem XB.monoMsg (hP : VP p) {σ u u' : State} {pk a : List Byte} (h : XB p σ pk a u)
    (hsp : u'.sp = u.sp) (hrd : u'.rd = u.rd) (hwr : u'.wr = u.wr) (g4 : u'.gpr .r4 = u.gpr .r4)
    (g5 : u'.gpr .r5 = u.gpr .r5) (g6 : u'.gpr .r6 = u.gpr .r6)
    (hf : Frame [⟨at' (σ.gpr .r0) Layout.oMsg, p.n⟩] u.mem u'.mem) : XB p σ pk a u' := by
  have hl := hP.len
  have hn := hP.n32
  have fc : Frame (changes p (σ.gpr .r0)) u.mem u'.mem := frame_ch hf fun r hr => by
    rw [List.mem_singleton.mp hr]
    exact ⟨⟨at' (σ.gpr .r0) Layout.oMsg, 64⟩, List.mem_append_right _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))), sub_scr _ (Nat.le_refl _) (by omega)⟩
  refine ⟨by rw [g4, h.r4], by rw [g5, h.r5], by rw [g6, h.r6], by rw [hsp, h.sp], by rw [hrd, h.rd],
    by rw [hwr, h.wr], env_changes hP h.env fc, fun i hi => ?_, fun i hi => ?_, h.frame.trans fc⟩
  · have hi8 : i < 8 := hi
    rw [readW_keep hf fun r hr => by
      rw [List.mem_singleton.mp hr, ← at'_add]
      exact disj_scr _ (.inl (by xlay)) (by xlay) (by xlay)]
    exact h.saved i hi
  · simp only [digitAt]
    rw [frame_byte hf fun r hr => by
      rw [List.mem_singleton.mp hr]
      exact disj_scr _ (.inl (by xlay)) (by xlay) (by xlay)]
    exact h.dig i hi

/-- What `xmssPk` leaves. -/
structure XPost (p : Params) (σ : State) (pk a : List Byte) (s : State) : Prop where
  abi : restPreserved σ s
  env : Env p s.mem (σ.gpr .r0) pk a
  frame : Frame (changes p (σ.gpr .r0)) σ.mem s.mem
  msg : bytesAt s.mem (at' (σ.gpr .r0) Layout.oMsg) p.n = pnode p σ pk a p.hp

theorem fin_ok (hP : VP p) {σ : State} (c : Ctx p σ) {pk a : List Byte} {t : State} (ht : PI p σ pk a p.hp t) :
    WP isa (.block (copyWords .r4 Layout.oMsg .r4 (Impl.SlhDsa.Arm.Verify.msgA p) (p.n / 4) ++
      Impl.SlhDsa.Arm.restoreRegs 1 xsaved)) t (XPost p σ pk a) := by
  have hn := hP.n32
  have hn4 := hP.n4
  have hfit := c.fit
  have hw4 : 4 * (p.n / 4) = p.n := hP.nw
  have hb := ht.xb
  have hwt : (⟨State.addr (σ.gpr .r0), 65536⟩ : Region) ∈ t.wr := by rw [hb.wr]; exact c.scr
  refine WP.block_append (WP.mono (copyWords_ok (t := .r4) (sr := .r4) (d₁ := mA p) (d₂ := Layout.oMsg)
    (w := p.n / 4) (by decide) (by decide) (by xlay) (by xlay) (by rw [hb.r4]; xlay) (by rw [hb.r4]; xlay)
    (by rw [hb.r4, hw4]; exact in_scr' hwt (by xlay)) (by rw [hb.r4, hw4]; exact in_scr hwt (by xlay))
    (by rw [hb.r4, hw4]; exact disj_scr _ (.inl (by xlay)) (by xlay) (by xlay))) fun t₁ h₁ => ?_)
  rw [hb.r4, hw4] at h₁
  have xb₁ : XB p σ pk a t₁ := hb.monoMsg hP h₁.keep.sp h₁.keep.rd h₁.keep.wr (h₁.gpr _ (by decide) (by decide))
    (h₁.gpr _ (by decide) (by decide)) (h₁.gpr _ (by decide) (by decide)) h₁.frame
  have hm₁ : bytesAt t₁.mem (at' (σ.gpr .r0) Layout.oMsg) p.n = pnode p σ pk a p.hp := by
    rw [bytesAt_ext h₁.bytes, ht.nd]
  have hwt₁ : (⟨State.addr (σ.gpr .r0), 65536⟩ : Region) ∈ t₁.wr := by rw [xb₁.wr]; exact c.scr
  have hlen : xsaved.length = 8 := rfl
  refine WP.mono (restoreRegsAt_ok (s := t₁) (o := Layout.oSave 1 0) (rs := xsaved) (by decide) (by decide)
    (by rw [xb₁.r4, hlen]; xlay) (by rw [xb₁.r4, hlen]; exact in_scr' hwt₁ (by xlay))) fun t' rp => ?_
  refine ⟨⟨fun r hr h11 => ?_, by rw [rp.keep.sp, xb₁.sp]⟩, by rw [rp.mem]; exact xb₁.env, by rw [rp.mem]; exact xb₁.frame,
    by rw [rp.mem]; exact hm₁⟩
  have hr' : r ∈ xsaved := by revert r; decide
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr'
  rw [rp.regs i hi, xb₁.r4]
  exact xb₁.saved i hi

/-! ## The whole function -/

theorem xmssPk_wp (hP : VP p) {σ : State} (c : Ctx p σ) {pk a : List Byte} (hE : Env p σ.mem (σ.gpr .r0) pk a)
    (T : Thash4Impl p.family p.n) {f : Impl.SlhDsa.Arm.Shake.Fns} (ht4 : f.t4 = T.code) :
    WP isa (Impl.SlhDsa.Arm.Verify.xmssPk p f) σ (XPost p σ pk a) := by
  have hl := hP.len
  unfold Impl.SlhDsa.Arm.Verify.xmssPk
  refine WP.seq (WP.mono (entry_ok hP c hE) fun t₁ h₁ => ?_)
  have g₁ : CL p σ pk a p.len t₁ := ⟨by omega, Nat.le_refl _, by rw [Nat.sub_self]; exact h₁⟩
  refine WP.seq (WP.mono (wpLoop (fun m => decide (m ≠ 1)) (· - 1) (chain_step hP c T ht4) p.len g₁)
    fun t₂ h₂ => ?_)
  refine WP.seq (WP.mono (wotsPk_ok hP c T ht4 h₂) fun t₃ ⟨h₃, m₃⟩ => ?_)
  refine WP.seq (WP.mono (pstart_ok h₃ m₃) fun t₄ h₄ => ?_)
  have g₄ : PL p σ pk a p.hp t₄ := ⟨hP.hp1, Nat.le_refl _, by rw [Nat.sub_self]; exact h₄⟩
  refine WP.seq (WP.mono (wpLoop (fun m => decide (m ≠ 1)) (· - 1) (path_step hP c T ht4) p.hp g₄)
    fun t₅ h₅ => ?_)
  exact fin_ok hP c h₅

/-! ## Correctness -/

/-- `xmssPk` does not write `r11`, given that `thash4` does not. -/
theorem xmssPk_fp (p : Params) (f : Impl.SlhDsa.Arm.Shake.Fns) (h : noFp f.t4 = true) :
    noFp (Impl.SlhDsa.Arm.Verify.xmssPk p f) = true := by
  code_fp

theorem xmssPk_correct (hP : VP p) (T : Thash4Impl p.family p.n) {f : Impl.SlhDsa.Arm.Shake.Fns}
    (ht4 : f.t4 = T.code) :
    ∀ s, (xmssPkContract p).pre s → ∃ t s', Exec isa (Impl.SlhDsa.Arm.Verify.xmssPk p f) s t s' ∧
      abiPreserved s s' ∧ (xmssPkContract p).post s s' := by
  intro s ⟨R, ⟨pk, a, hE⟩, hidx⟩
  have c : Ctx p s := ⟨R, hidx⟩
  obtain ⟨t, s', he, q⟩ := xmssPk_wp hP c hE T ht4
  refine ⟨t, s', he, q.abi.abi (Exec.fp (xmssPk_fp p f (by rw [ht4]; exact T.fp)) he), fun pk' a' hE' => ?_⟩
  obtain ⟨e₁, e₂⟩ := env_unique hE hE'
  subst e₁ e₂
  refine ⟨q.env, ?_, q.frame⟩
  have ha := env_a_len hE
  have hsplit : bytesAt s.mem (State.addr (s.gpr .r2)) p.xmssSigLen =
      bytesAt s.mem (State.addr (s.gpr .r2)) (p.len * p.n) ++ bytesAt s.mem (sigX p s p.len) (p.hp * p.n) := by
    rw [Params.xmssSigLen, Nat.add_mul, bytesAt_add]; rfl
  have hlen := bytesAt_length s.mem (State.addr (s.gpr .r2)) (p.len * p.n)
  have hw : p.w - 1 = 15 := by simp only [Params.w, hP.lgw]
  rw [q.msg, Proof.SlhDsa.xmssPkFromSig_eq p ha (s.gpr .r1).isLt, hsplit, List.take_left' hlen,
    List.drop_left' hlen, Proof.SlhDsa.wotsPkFromSig_eq p ha (s.gpr .r1).isLt, hw]
  simp only [pnode, wpk]
  refine congrArg (fun X => path p pk a 2 0 (idxOf s) (bytesAt s.mem (sigX p s p.len) (p.hp * p.n)) p.hp
    (Spec.SlhDsa.T p pk (adrsOf a 1 (idxOf s) 0 0) X)) (Proof.SlhDsa.flatMap_range_congr fun i hi => ?_)
  have hc : chunk (bytesAt s.mem (State.addr (s.gpr .r2)) (p.len * p.n)) p.n i = bytesAt s.mem (sigX p s i) p.n := by
    rw [chunk_bytesAt _ _ (by
      have := Nat.mul_le_mul_right p.n (show i + 1 ≤ p.len by omega); rw [Nat.succ_mul, Nat.mul_comm i] at this
      exact this), Nat.mul_comm p.n i]
    rfl
  rw [hc]
  rfl

end VG.Proof.SlhDsa.Arm.VerifyXmss
