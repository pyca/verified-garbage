module

-- separate module: a stage of xmssPk's proof, rebuilt only when it changes

public import VerifiedGarbage.Proof.SlhDsa.Arm.VerifyXmssBase
public import VerifiedGarbage.Proof.SlhDsa.Arm.VerifyForsTree
import VerifiedGarbage.Proof.SlhDsa.Lemmas
import VerifiedGarbage.Proof.Framework.Arm.Exec
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega

/-!
# SLH-DSA on ARMv7, `xmssPk`: a chain

A chain `c` of `xmssPk` (`Impl.SlhDsa.Arm.Verify.chainBody`): its address
and its signature value in lane 0 of `A`, its digit `d` (`head_ok`); the
steps from `d` to 14, each an `F` (`step_ok`), none if `d = 15`
(`steps_ok`); then its end to lane 0 of `B` (`ctail_ok`).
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
open VG.Proof.SlhDsa.Arm.VerifyFors (fA mA rB at'_shift toNat_add32 InCh inCh_laneA0 inCh_laneB0 inCh_tchA
  low low_disj tch_low adrsA_eq msgA_eq zf_eq eval_ne_dec)

variable {p : Params}

/-- One more step of a chain. -/
theorem chain_succ (X : List Byte) (d s : Nat) (pk : List Byte) (adrs : Adrs) :
    chain p X d (s + 1) pk adrs = F p pk (setHashAddress adrs (d + s)) (chain p X d s pk adrs) := by
  simp only [chain, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- Before step `j` of chain `c`: its node in lane 0 of `A`'s message, its
address's type, key pair and chain, the step in `r8`. -/
structure SI (p : Params) (σ : State) (pk a : List Byte) (c j : Nat) (u : State) : Prop where
  ci : CI p σ pk a c u
  lt : c < p.len
  dj : Dg p σ c ≤ j
  j15 : j ≤ 15
  r8 : u.gpr .r8 = BitVec.ofNat 32 j
  f16 : bytesAt u.mem (at' (σ.gpr .r0) (fA p 16)) 4 = toByte 0 4
  f20 : bytesAt u.mem (at' (σ.gpr .r0) (fA p 20)) 4 = toByte (idxOf σ) 4
  f24 : bytesAt u.mem (at' (σ.gpr .r0) (fA p 24)) 4 = toByte c 4
  nd : bytesAt u.mem (at' (σ.gpr .r0) (mA p)) p.n =
    chain p (bytesAt σ.mem (sigX p σ c) p.n) (Dg p σ c) (j - Dg p σ c) pk (adrsOf a 0 (idxOf σ) c 0)

/-- The bytes of chain `c < len`'s value are in the signature. -/
theorem sig_chain {c : Nat} (hc : c < p.len) : c * p.n + p.n ≤ p.xmssSigLen := by
  have := Nat.mul_le_mul_right p.n (show c + 1 ≤ p.len + p.hp by omega)
  simp only [Params.xmssSigLen]; rw [Nat.succ_mul] at this; exact this

/-- The head of chain `c`: its address, its value, its digit; Z set if the
digit is 15. -/
theorem head_ok (hP : VP p) {σ : State} (c : Ctx p σ) {pk a : List Byte} {ch : Nat} (hc : ch < p.len)
    {u : State} (hu : CI p σ pk a ch u) :
    WP isa (.block (setField .r4 (Impl.SlhDsa.Arm.Verify.adrsA p 16) 0 ++
      setFieldR .r4 (Impl.SlhDsa.Arm.Verify.adrsA p 20) .r5 ++ setFieldR .r4 (Impl.SlhDsa.Arm.Verify.adrsA p 24) .r7 ++
      copyWords .r4 (Impl.SlhDsa.Arm.Verify.msgA p) .r9 0 (p.n / 4) ++
      ([.dp .add .r0 .r4 (.reg .r7), .ldrb .r8 .r0 Layout.oDigits, .cmp .r8 (.imm 15)] : List Instr))) u fun v =>
      SI p σ pk a ch (Dg p σ ch) v ∧ v.z = decide (Dg p σ ch = 15) := by
  have hn := hP.n32
  have hn16 := hP.n16
  have hn4 := hP.n4
  have hl := hP.len
  have hfit := c.fit
  have hLA0 : Layout.laneA 0 = 2752 := rfl
  have hr4 := hu.xb.r4
  have hwr : (⟨State.addr (σ.gpr .r0), 65536⟩ : Region) ∈ u.wr := by rw [hu.xb.wr]; exact c.scr
  have hln : p.len * p.n ≤ 67 * 32 := Nat.mul_le_mul (by omega) hn
  simp only [List.append_assoc, adrsA_eq, msgA_eq]
  refine setField_ok (by decide) (by xlay) (by decide) (by rw [hr4]; xlay) (by rw [hr4]; exact in_scr hwr (by xlay))
    fun u₁ v₁ => ?_
  rw [hr4] at v₁
  have r4₁ : u₁.gpr .r4 = σ.gpr .r0 := by rw [v₁.gpr _ (by decide), hr4]
  refine setFieldR_ok (by decide) (by xlay) (by rw [r4₁]; xlay) (by rw [r4₁, v₁.keep.wr]; exact in_scr hwr (by xlay))
    fun u₂ v₂ => ?_
  rw [r4₁, v₁.gpr _ (by decide), hu.xb.r5] at v₂
  have r4₂ : u₂.gpr .r4 = σ.gpr .r0 := by rw [v₂.gpr _ (by decide), r4₁]
  refine setFieldR_ok (by decide) (by xlay) (by rw [r4₂]; xlay)
    (by rw [r4₂, v₂.keep.wr, v₁.keep.wr]; exact in_scr hwr (by xlay)) fun u₃ v₃ => ?_
  rw [r4₂, v₂.gpr _ (by decide), v₁.gpr _ (by decide), hu.r7, toNat32 (by omega)] at v₃
  have r4₃ : u₃.gpr .r4 = σ.gpr .r0 := by rw [v₃.gpr _ (by decide), r4₂]
  have k3 : Keep u u₃ := v₁.keep.trans (v₂.keep.trans v₃.keep)
  have g3 : ∀ r, r ≠ .r12 → u₃.gpr r = u.gpr r := fun r h12 => by
    rw [v₃.gpr _ h12, v₂.gpr _ h12, v₁.gpr _ h12]
  have hsl := c.sig_fit
  have hcs := sig_chain (p := p) hc
  have hG : (σ.gpr .r2).toNat + ch * p.n < 2 ^ 32 := by omega
  have r9₃ : u₃.gpr .r9 = σ.gpr .r2 + BitVec.ofNat 32 (ch * p.n) := by rw [g3 _ (by decide), hu.r9]
  have esrc : at' (u₃.gpr .r9) 0 = sigX p σ ch := by rw [r9₃, at'_shift hG, Nat.add_zero]; rfl
  have hw4 : 4 * (p.n / 4) = p.n := hP.nw
  refine WP.block_append (WP.mono (copyWords_ok (t := .r4) (sr := .r9) (d₁ := 0) (d₂ := mA p) (w := p.n / 4)
    (by decide) (by decide) (by omega) (by xlay) (by rw [r9₃, toNat_add32 hG]; omega) (by rw [r4₃]; xlay)
    (by rw [esrc, k3.rd, k3.wr, hu.xb.rd, hw4]
        exact ⟨_, List.mem_append_left _ c.sig_rd, Offset.contains_base _ (by omega) (by omega)⟩)
    (by rw [r4₃, k3.wr, hw4]; exact in_scr hwr (by xlay))
    (by
      rw [r4₃, esrc, hw4]
      have hd := c.reg.rd_scr _ List.mem_cons_self
      exact (hd.symm.sub_left (by rw [← at0]; exact sub_scr _ (Nat.zero_le _) (by xlay))).sub_right
        (Offset.sub_base _ (by omega)))) fun u₄ v₄ => ?_)
  rw [r4₃, esrc, hw4] at v₄
  have r4₄ : u₄.gpr .r4 = σ.gpr .r0 := by rw [v₄.gpr _ (by decide) (by decide), r4₃]
  refine wp_addr fun u₅ v₅ => ?_
  have e5 : u₅.gpr .r0 = σ.gpr .r0 + BitVec.ofNat 32 ch := by
    rw [v₅.gpr, r4₄, v₄.gpr _ (by decide) (by decide), g3 _ (by decide), hu.r7]
  have hS5 : (σ.gpr .r0).toNat + ch < 2 ^ 32 := by omega
  have hw5 : (⟨State.addr (σ.gpr .r0), 65536⟩ : Region) ∈ u₅.wr := by rw [v₅.wr, v₄.keep.wr, k3.wr]; exact hwr
  refine wp_ldrb (by xlay) (by rw [e5, addr_at' (by rw [toNat_add32 hS5]; xlay), at'_shift hS5]) (in_scr' hw5 (by xlay)) fun u₆ v₆ => ?_
  -- the digit
  have fW3 : Frame [⟨at' (σ.gpr .r0) (fA p 16), 16⟩] u.mem u₃.mem := by
    have f1 := frame_widen (y := fA p 16) (L := 16) v₁.frame (by xlay) (by xlay)
    have f2 := frame_widen (y := fA p 16) (L := 16) v₂.frame (by xlay) (by xlay)
    have f3 := frame_widen (y := fA p 16) (L := 16) v₃.frame (by xlay) (by xlay)
    exact f1.trans (f2.trans f3)
  have fW : Frame [⟨at' (σ.gpr .r0) (fA p 16), 16 + p.n⟩] u.mem u₄.mem :=
    (frame_widen fW3 (by xlay) (by xlay)).trans (frame_widen (y := fA p 16) (L := 16 + p.n) v₄.frame (by xlay) (by xlay))
  have m6 : u₆.mem = u₄.mem := by rw [v₆.mem, v₅.mem]
  have hdig : u₄.mem (at' (σ.gpr .r0) (ch + Layout.oDigits)) = u.mem (at' (σ.gpr .r0) (ch + Layout.oDigits)) :=
    frame_byte fW fun r hr => by rw [List.mem_singleton.mp hr]; exact disj_scr _ (.inl (by xlay)) (by xlay) (by xlay)
  have e8 : u₆.gpr .r8 = BitVec.ofNat 32 (Dg p σ ch) := by
    rw [v₆.gpr, v₅.mem, hdig, Xmss.byte32, Nat.add_comm]
    exact congrArg (BitVec.ofNat 32) (hu.xb.dig ch hc)
  have hd16 := dg_lt hP σ ch
  refine wp_cmp (eval_imm (by decide)) fun u₇ e₇ f₇ => WP.block_nil ⟨?_, ?_⟩
  · have g7 : ∀ r, r ≠ .r0 → r ≠ .r8 → r ≠ .r12 → u₇.gpr r = u.gpr r := fun r h0 h8 h12 => by
      rw [e₇, v₆.other _ h8, v₅.other _ h0, v₄.gpr _ h12 h12, g3 _ h12]
    have k6 : Keep u u₆ := k3.trans (v₄.keep.trans ((upd_keep v₅).trans (upd_keep v₆)))
    have m7 : u₇.mem = u₄.mem := by rw [f₇.mem, m6]
    have hsd : Region.Disjoint ⟨sigX p σ ch, p.n⟩ ⟨at' (σ.gpr .r0) (fA p 16), 16⟩ := by
      have hd := c.reg.rd_scr _ List.mem_cons_self
      exact (hd.sub_left (Offset.sub_base _ (by omega))).sub_right
        (by rw [← at0]; exact sub_scr _ (Nat.zero_le _) (by xlay))
    refine ⟨hu.mono hP (by rw [f₇.sp, k6.sp]) (by rw [f₇.rd, k6.rd]) (by rw [f₇.wr, k6.wr])
      (fun r hr => g7 r (by rcases hr with h | h | h | h | h <;> subst h <;> decide)
        (by rcases hr with h | h | h | h | h <;> subst h <;> decide)
        (by rcases hr with h | h | h | h | h <;> subst h <;> decide)) (by rw [m7]; exact fW)
      (fun r hr => by rw [List.mem_singleton.mp hr]; exact inCh_laneA0 hP _ (by xlay) (by xlay))
      (fun r hr => by rw [List.mem_singleton.mp hr]; exact low_disj _ (.inl (by xlay)) (by xlay))
      (fun r hr => by rw [List.mem_singleton.mp hr]; exact disj_scr _ (.inr (by xlay)) (by xlay) (by xlay)),
      hc, Nat.le_refl _, by omega, by rw [e₇]; exact e8, ?_, ?_, ?_, ?_⟩
    · rw [m7, keepB v₄.frame (by xlay) (by xlay) (by xlay), keepB v₃.frame (by xlay) (by xlay) (by xlay),
        keepB v₂.frame (by xlay) (by xlay) (by xlay), v₁.bytes]
    · rw [m7, keepB v₄.frame (by xlay) (by xlay) (by xlay), keepB v₃.frame (by xlay) (by xlay) (by xlay), v₂.bytes]
    · rw [m7, keepB v₄.frame (by xlay) (by xlay) (by xlay), v₃.bytes]
    · rw [m7, bytesAt_ext v₄.bytes, bytesAt_keep fW3 (fun r hr => by rw [List.mem_singleton.mp hr]; exact hsd)
        (by omega), sigX, sig_keep hP c hu.xb.frame (VerifyFors.changes_sub hP _) hcs, Nat.sub_self]
      rfl
  · rw [f₇.z, e8]
    exact zf_eq (by omega) (by decide)

/-! ## The steps -/

/-- Step `j < 15` of chain `c`: one `F`, its hash address `j`. -/
theorem step_ok (hP : VP p) {σ : State} (c : Ctx p σ) {pk a : List Byte} (T : Thash4Impl p.family p.n)
    {f : Impl.SlhDsa.Arm.Shake.Fns} (ht4 : f.t4 = T.code) {ch j : Nat} (hj : j < 15) {u : State}
    (hu : SI p σ pk a ch j u) :
    WP isa (Impl.SlhDsa.Arm.Verify.stepBody p f) u fun y =>
      SI p σ pk a ch (j + 1) y ∧ y.z = decide (j + 1 = 15) := by
  have hn := hP.n32
  have hn16 := hP.n16
  have hl := hP.len
  have hfit := c.fit
  have hln : p.len * p.n ≤ 67 * 32 := Nat.mul_le_mul (by omega) hn
  have hLA0 : Layout.laneA 0 = 2752 := rfl
  have hr4 := hu.ci.xb.r4
  have hwu : (⟨State.addr (σ.gpr .r0), 65536⟩ : Region) ∈ u.wr := by rw [hu.ci.xb.wr]; exact c.scr
  unfold Impl.SlhDsa.Arm.Verify.stepBody
  refine WP.seq ?_
  rw [← List.append_nil (setFieldR .r4 (Impl.SlhDsa.Arm.Verify.adrsA p 28) .r8), adrsA_eq]
  refine setFieldR_ok (by decide) (by xlay) (by rw [hr4]; xlay) (by rw [hr4]; exact in_scr hwu (by xlay))
    fun u₁ v₁ => WP.block_nil ?_
  rw [hr4, hu.r8, toNat32 (by omega)] at v₁
  have r4₁ : u₁.gpr .r4 = σ.gpr .r0 := by rw [v₁.gpr _ (by decide), hr4]
  have hw1 : (⟨State.addr (σ.gpr .r0), 65536⟩ : Region) ∈ u₁.wr := by rw [v₁.keep.wr]; exact hwu
  have ci₁ : CI p σ pk a ch u₁ := hu.ci.mono hP v₁.keep.sp v₁.keep.rd v₁.keep.wr
    (fun r hr => v₁.gpr r (by rcases hr with h | h | h | h | h <;> subst h <;> decide)) v₁.frame
    (fun r hr => by rw [List.mem_singleton.mp hr]; exact inCh_laneA0 hP _ (by xlay) (by xlay))
    (fun r hr => by rw [List.mem_singleton.mp hr]; exact low_disj _ (.inl (by xlay)) (by xlay))
    (fun r hr => by rw [List.mem_singleton.mp hr]; exact disj_scr _ (.inr (by xlay)) (by xlay) (by xlay))
  have b16 : bytesAt u₁.mem (at' (σ.gpr .r0) (fA p 16)) 4 = toByte 0 4 := by
    rw [keepB v₁.frame (by xlay) (by xlay) (by xlay), hu.f16]
  have b20 : bytesAt u₁.mem (at' (σ.gpr .r0) (fA p 20)) 4 = toByte (idxOf σ) 4 := by
    rw [keepB v₁.frame (by xlay) (by xlay) (by xlay), hu.f20]
  have b24 : bytesAt u₁.mem (at' (σ.gpr .r0) (fA p 24)) 4 = toByte ch 4 := by
    rw [keepB v₁.frame (by xlay) (by xlay) (by xlay), hu.f24]
  have bm : bytesAt u₁.mem (at' (σ.gpr .r0) (mA p)) p.n =
      chain p (bytesAt σ.mem (sigX p σ ch) p.n) (Dg p σ ch) (j - Dg p σ ch) pk (adrsOf a 0 (idxOf σ) ch 0) := by
    rw [keepB v₁.frame (by xlay) (by xlay) (by xlay)]; exact hu.nd
  have hlen : (2 * p.n + 32) % 8 = 0 := by rcases hP.n with e | e <;> rw [e]
  refine WP.seq ?_
  rw [ht4]
  refine tcall_wp (o := Layout.oA) (st := Layout.strideA) (len := 2 * p.n + 32) (by xlay) (by xlay) (by omega) hlen
    (by xlay) (by xlay) hP.fam.lenF hfit T f.t4name r4₁ hw1 (ci₁.xb.env.midAt (ci₁.xb.env.seedA 0 (by decide))) fun y hrd hwr hsp hpres hfr hout => ?_
  have hLA : Layout.oA = Layout.laneA 0 := rfl
  rw [hLA] at hout hfr
  have tdisj : ∀ x l, Layout.laneA 0 + p.n + 16 ≤ x → x + l ≤ Layout.laneA 0 + p.n + 32 →
      ∀ r ∈ tch p.n (σ.gpr .r0) (Layout.laneA 0) Layout.strideA, Region.Disjoint ⟨at' (σ.gpr .r0) x, l⟩ r :=
    fun x l h₁ h₂ => tch_disj _ (by xlay) (by xlay) (by xlay) (by xlay) fun k hk => .inl (by xlay)
  have e₁ := ci₁.xb.env.seedA 0 (by decide)
  have e₂ := ci₁.xb.env.adrsA 0 (by decide)
  have ha16 := env_a_len ci₁.xb.env
  have hstep : F p pk (adrsOf a 0 (idxOf σ) ch j)
      (chain p (bytesAt σ.mem (sigX p σ ch) p.n) (Dg p σ ch) (j - Dg p σ ch) pk (adrsOf a 0 (idxOf σ) ch 0)) =
      chain p (bytesAt σ.mem (sigX p σ ch) p.n) (Dg p σ ch) (j + 1 - Dg p σ ch) pk (adrsOf a 0 (idxOf σ) ch 0) := by
    have := hu.dj
    rw [show j + 1 - Dg p σ ch = (j - Dg p σ ch) + 1 by omega, chain_succ, show Dg p σ ch + (j - Dg p σ ch) = j by omega,
      Proof.SlhDsa.setHashAddress_adrsOf ha16]
  rw [show 2 * p.n + 32 = p.n + 32 + p.n by omega, lane_msg e₁ e₂ b16 b20 b24 v₁.bytes, bm, e₁,
    hP.fam.tw.F _ _ _ (env_pk_len ci₁.xb.env) (Proof.SlhDsa.adrsOf_length ha16 _ _ _ _), hstep] at hout
  have r8y : y.gpr .r8 = BitVec.ofNat 32 j := by
    rw [hpres _ (by decide) (by decide), v₁.gpr _ (by decide), hu.r8]
  refine wp_dp (op := .add) (eval_imm (by decide)) fun y₁ w₁ => wp_cmp (eval_imm (by decide)) fun y₂ e₂' f₂ => ?_
  refine WP.block_nil ⟨⟨ci₁.mono hP (by rw [f₂.sp, w₁.sp, hsp]) (by rw [f₂.rd, w₁.rd, hrd])
      (by rw [f₂.wr, w₁.wr, hwr])
      (fun r hr => by
        rw [e₂', w₁.other _ (by rcases hr with h | h | h | h | h <;> subst h <;> decide),
          hpres r (by rcases hr with h | h | h | h | h <;> subst h <;> decide)
            (by rcases hr with h | h | h | h | h <;> subst h <;> decide)])
      (by rw [f₂.mem, w₁.mem]; exact hfr) (inCh_tchA hP _) (tch_low _ (by xlay) (by xlay) (by xlay))
      (tch_disj _ (by xlay) (by xlay) (by xlay) (by xlay) fun k hk => .inr (by xlay)),
    hu.lt, by have := hu.dj; omega, by omega, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [e₂', w₁.gpr]; simp only [dpAp]; rw [r8y]; exact (BitVec.ofNat_add j 1).symm
  · rw [f₂.mem, w₁.mem, bytesAt_keep hfr (tdisj _ _ (by xlay) (by xlay)) (by omega), b16]
  · rw [f₂.mem, w₁.mem, bytesAt_keep hfr (tdisj _ _ (by xlay) (by xlay)) (by omega), b20]
  · rw [f₂.mem, w₁.mem, bytesAt_keep hfr (tdisj _ _ (by xlay) (by xlay)) (by omega), b24]
  · rw [f₂.mem, w₁.mem]; exact hout
  · rw [f₂.z, w₁.gpr]; simp only [dpAp]
    rw [r8y, show BitVec.ofNat 32 j + 1 = BitVec.ofNat 32 (j + 1) from (BitVec.ofNat_add j 1).symm]
    exact zf_eq (by omega) (by decide)

/-- The steps' loop at measure `m`: step `15 - m`. -/
def SL (p : Params) (σ : State) (pk a : List Byte) (ch m : Nat) (u : State) : Prop :=
  1 ≤ m ∧ m ≤ 15 ∧ SI p σ pk a ch (15 - m) u

theorem step_step (hP : VP p) {σ : State} (c : Ctx p σ) {pk a : List Byte} (T : Thash4Impl p.family p.n)
    {f : Impl.SlhDsa.Arm.Shake.Fns} (ht4 : f.t4 = T.code) {ch : Nat} (m : Nat) (u : State)
    (hu : SL p σ pk a ch m u) :
    WP isa (Impl.SlhDsa.Arm.Verify.stepBody p f) u fun u' => isa.eval .ne u' = some (decide (m ≠ 1)) ∧
      (decide (m ≠ 1) = false → SI p σ pk a ch 15 u') ∧
      (decide (m ≠ 1) = true → m - 1 < m ∧ SL p σ pk a ch (m - 1) u') := by
  obtain ⟨hm1, hm15, hi⟩ := hu
  refine WP.mono (step_ok hP c T ht4 (by omega) hi) fun y ⟨hy, zf⟩ => ⟨?_, fun hd => ?_, fun hd => ?_⟩
  · rw [eval_ne_dec zf]; congr 1; exact decide_eq_decide.mpr (by omega)
  · have : m = 1 := by simpa using hd
    subst this
    exact hy
  · have : m ≠ 1 := by simpa using hd
    exact ⟨by omega, by omega, by omega, by rwa [show 15 - (m - 1) = 15 - m + 1 by omega]⟩

/-- The steps from the digit to 14, none if it is 15. -/
theorem steps_ok (hP : VP p) {σ : State} (c : Ctx p σ) {pk a : List Byte} (T : Thash4Impl p.family p.n)
    {f : Impl.SlhDsa.Arm.Shake.Fns} (ht4 : f.t4 = T.code) {ch : Nat} {u : State}
    (hu : SI p σ pk a ch (Dg p σ ch) u) (hz : u.z = decide (Dg p σ ch = 15)) :
    WP isa (.ite .eq (.block []) (.loop (Impl.SlhDsa.Arm.Verify.stepBody p f) .ne)) u (SI p σ pk a ch 15) := by
  have hd := dg_lt hP σ ch
  refine WP.ite u.z (eval_eq u) (fun hb => ?_) (fun hb => ?_)
  · rw [hb] at hz
    have e : Dg p σ ch = 15 := of_decide_eq_true hz.symm
    refine WP.block_nil ?_
    rw [e] at hu; exact hu
  · rw [hb] at hz
    have e : Dg p σ ch ≠ 15 := of_decide_eq_false hz.symm
    exact wpLoop (fun m => decide (m ≠ 1)) (· - 1) (step_step hP c T ht4) (15 - Dg p σ ch)
      ⟨by omega, by omega, by rwa [show 15 - (15 - Dg p σ ch) = Dg p σ ch by omega]⟩

/-! ## The end of a chain, to lane 0 of `B` -/

theorem ctail_ok (hP : VP p) {σ : State} (c : Ctx p σ) {pk a : List Byte} {t : Nat}
    {u : State} (hu : SI p σ pk a t 15 u) :
    WP isa (.block (([Impl.SlhDsa.Arm.mov .r0 .r7] : List Instr) ++ Impl.SlhDsa.Arm.mulN p.n .r0 ++
      ([.dp .add .r0 .r0 (.reg .r4)] : List Instr) ++
      Impl.SlhDsa.Arm.addI .r0 (Layout.laneB 0 + (Impl.SlhDsa.Arm.Shake.layout p).msgOff) .r1 ++
      copyWords .r0 0 .r4 (Impl.SlhDsa.Arm.Verify.msgA p) (p.n / 4) ++
      ([.dp .add .r9 .r9 (.imm (BitVec.ofNat 32 p.n)), .dp .add .r7 .r7 (.imm 1),
        .cmp .r7 (.imm (BitVec.ofNat 32 p.len))] : List Instr))) u fun y =>
      CI p σ pk a (t + 1) y ∧ y.z = decide (t + 1 = p.len) := by
  have hn := hP.n32
  have hn16 := hP.n16
  have hn4 := hP.n4
  have hl := hP.len
  have hln : p.len * p.n ≤ 67 * 32 := Nat.mul_le_mul (by omega) hn
  have hfit := c.fit
  have hLA0 : Layout.laneA 0 = 2752 := rfl
  have hLB0 : Layout.laneB 0 = 3264 := rfl
  have ht := hu.lt
  have hti := hu.ci
  have hw4 : 4 * (p.n / 4) = p.n := hP.nw
  have hwu : (⟨State.addr (σ.gpr .r0), 65536⟩ : Region) ∈ u.wr := by rw [hti.xb.wr]; exact c.scr
  have htn : t * p.n ≤ 67 * 32 := Nat.mul_le_mul (by omega) hn
  have hmo : (Impl.SlhDsa.Arm.Shake.layout p).msgOff = p.n + 32 := rfl
  simp only [List.append_assoc, List.singleton_append, msgA_eq, hmo]
  refine wp_movr fun u₁ v₁ => mulN_ok hP.nn fun u₂ v₂ => wp_addr fun u₃ v₃ => addI_ok (by decide) fun u₄ v₄ => ?_
  have e0 : u₄.gpr .r0 = σ.gpr .r0 + BitVec.ofNat 32 (rB p t) := by
    rw [v₄.gpr, v₃.gpr, v₂.gpr, v₂.other .r4 (by decide), v₁.other .r4 (by decide), v₁.gpr,
      hti.r7, hti.xb.r4, toNat32 (by omega)]
    rw [BitVec.add_comm (BitVec.ofNat 32 (t * p.n)), BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2; simp only [rB]; omega
  have g4 : ∀ r, r ≠ .r0 → r ≠ .r1 → u₄.gpr r = u.gpr r := fun r h0 h1 => by
    rw [v₄.other _ h0 h1, v₃.other _ h0, v₂.other _ h0, v₁.other _ h0]
  have k4 : Keep u u₄ := (upd_keep v₁).trans ((upd_keep v₂).trans ((upd_keep v₃).trans v₄.keep))
  have m4 : u₄.mem = u.mem := by rw [v₄.mem, v₃.mem, v₂.mem, v₁.mem]
  have r4₄ : u₄.gpr .r4 = σ.gpr .r0 := by rw [g4 _ (by decide) (by decide), hti.xb.r4]
  have hR : (σ.gpr .r0).toNat + rB p t < 2 ^ 32 := by simp only [rB]; omega
  have ed : at' (u₄.gpr .r0) 0 = at' (σ.gpr .r0) (rB p t) := by rw [e0, at'_shift hR, Nat.add_zero]
  have hw4' : (⟨State.addr (σ.gpr .r0), 65536⟩ : Region) ∈ u₄.wr := by rw [k4.wr]; exact hwu
  refine WP.block_append (WP.mono (copyWords_ok (t := .r0) (sr := .r4) (d₁ := mA p) (d₂ := 0) (w := p.n / 4)
    (by decide) (by decide) (by xlay) (by omega) (by rw [r4₄]; xlay) (by rw [e0, toNat_add32 hR]; simp only [rB]; omega)
    (by rw [r4₄, hw4]; exact in_scr' hw4' (by xlay)) (by rw [ed, hw4]; exact in_scr hw4' (by simp only [rB]; omega))
    (by rw [ed, r4₄, hw4]; exact disj_scr _ (.inr (by xlay)) (by xlay) (by xlay)))
    fun u₅ v₅ => ?_)
  rw [ed, r4₄, hw4] at v₅
  refine wp_dp (op := .add) (eval_imm (by rcases hP.n with e | e <;> rw [e] <;> decide)) fun u₆ v₆ => ?_
  refine wp_dp (op := .add) (eval_imm (by decide)) fun u₈ v₈ =>
    wp_cmp (eval_imm (enc_small (by omega))) fun u₉ e₉ f₉ => WP.block_nil ⟨?_, ?_⟩
  · have g9 : ∀ r, r ≠ .r0 → r ≠ .r1 → r ≠ .r7 → r ≠ .r9 → r ≠ .r12 → u₉.gpr r = u.gpr r :=
      fun r h0 h1 h7 h9 h12 => by
        rw [e₉, v₈.other _ h7, v₆.other _ h9, v₅.gpr _ h12 h12, g4 _ h0 h1]
    have m9 : u₉.mem = u₅.mem := by rw [f₉.mem, v₈.mem, v₆.mem]
    have k9 : Keep u u₈ := k4.trans (v₅.keep.trans ((upd_keep v₆).trans (upd_keep v₈)))
    have fr : Frame [⟨at' (σ.gpr .r0) (rB p t), p.n⟩] u.mem u₉.mem := by rw [m9, ← m4]; exact v₅.frame
    have htn1 : t * p.n + p.n ≤ p.len * p.n := by
      have := Nat.mul_le_mul_right p.n (show t + 1 ≤ p.len by omega); rwa [Nat.succ_mul] at this
    refine ⟨hti.xb.mono hP (by rw [f₉.sp, k9.sp]) (by rw [f₉.rd, k9.rd]) (by rw [f₉.wr, k9.wr])
      (g9 _ (by decide) (by decide) (by decide) (by decide) (by decide))
      (g9 _ (by decide) (by decide) (by decide) (by decide) (by decide))
      (g9 _ (by decide) (by decide) (by decide) (by decide) (by decide)) fr
      (fun r hr => by rw [List.mem_singleton.mp hr]; exact inCh_laneB0 hP _ (by xlay) (by simp only [rB]; xlay))
      (fun r hr => by rw [List.mem_singleton.mp hr]; exact low_disj _ (.inl (by xlay)) (by simp only [rB]; xlay)),
      by omega, ?_, ?_, fun i hi => ?_⟩
    · rw [e₉, v₈.gpr]; simp only [dpAp]
      rw [v₆.other _ (by decide), v₅.gpr _ (by decide) (by decide), g4 _ (by decide) (by decide), hti.r7]
      exact (BitVec.ofNat_add t 1).symm
    · rw [e₉, v₈.other _ (by decide), v₆.gpr, v₅.gpr _ (by decide) (by decide), g4 _ (by decide) (by decide),
        hti.r9]
      simp only [dpAp]
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.succ_mul]
    · rw [m9]
      by_cases hit : i = t
      · subst hit
        rw [bytesAt_ext v₅.bytes, m4, hu.nd]; rfl
      · have := Nat.mul_le_mul_right p.n (show i + 1 ≤ t by omega)
        rw [Nat.succ_mul] at this
        rw [keepB v₅.frame (by xlay) (by xlay) (by xlay), m4]
        exact hti.ends i (by omega)
  · rw [f₉.z, v₈.gpr]; simp only [dpAp]
    rw [v₆.other _ (by decide), v₅.gpr _ (by decide) (by decide),
      g4 _ (by decide) (by decide), hti.r7, show BitVec.ofNat 32 t + 1 = BitVec.ofNat 32 (t + 1) from
        (BitVec.ofNat_add t 1).symm]
    exact zf_eq (by omega) (by omega)

/-! ## The chains -/

/-- The chains' loop at measure `m`: chain `len - m`. -/
def CL (p : Params) (σ : State) (pk a : List Byte) (m : Nat) (u : State) : Prop :=
  1 ≤ m ∧ m ≤ p.len ∧ CI p σ pk a (p.len - m) u

theorem chain_step (hP : VP p) {σ : State} (c : Ctx p σ) {pk a : List Byte} (T : Thash4Impl p.family p.n)
    {f : Impl.SlhDsa.Arm.Shake.Fns} (ht4 : f.t4 = T.code) (m : Nat) (u : State) (hu : CL p σ pk a m u) :
    WP isa (Impl.SlhDsa.Arm.Verify.chainBody p f) u fun u' => isa.eval .ne u' = some (decide (m ≠ 1)) ∧
      (decide (m ≠ 1) = false → CI p σ pk a p.len u') ∧
      (decide (m ≠ 1) = true → m - 1 < m ∧ CL p σ pk a (m - 1) u') := by
  obtain ⟨hm1, hml, hci⟩ := hu
  have ht : p.len - m < p.len := by omega
  unfold Impl.SlhDsa.Arm.Verify.chainBody
  refine WP.seq (WP.mono (head_ok hP c ht hci) fun v ⟨hv, zv⟩ => ?_)
  refine WP.seq (WP.mono (steps_ok hP c T ht4 hv zv) fun w hw => ?_)
  refine WP.mono (ctail_ok hP c hw) fun y ⟨hy, zy⟩ => ⟨?_, fun hd => ?_, fun hd => ?_⟩
  · rw [eval_ne_dec zy]; congr 1; exact decide_eq_decide.mpr (by omega)
  · have : m = 1 := by simpa using hd
    subst this
    rwa [show p.len - 1 + 1 = p.len by omega] at hy
  · have : m ≠ 1 := by simpa using hd
    exact ⟨by omega, by omega, by omega, by rwa [show p.len - (m - 1) = p.len - m + 1 by omega]⟩

end VG.Proof.SlhDsa.Arm.VerifyXmss
