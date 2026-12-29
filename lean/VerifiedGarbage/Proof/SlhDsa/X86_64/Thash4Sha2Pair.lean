module

-- separate module: the `thash4` of two messages at a time, rebuilt only when it changes

public import VerifiedGarbage.Proof.SlhDsa.X86_64.Thash4Sha2Correct
public import VerifiedGarbage.Proof.SlhDsa.X86_64.Thash4Sha2Verified
public import VerifiedGarbage.Proof.SlhDsa.X86_64.Compress2
import VerifiedGarbage.Proof.SlhDsa.X86_64.Thash4Sha2Seq
import VerifiedGarbage.Proof.SlhDsa.X86_64.CountLoop
import VerifiedGarbage.Proof.SlhDsa.X86_64.LevelsBase
import VerifiedGarbage.Proof.MdStream.X86_64.Common
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Covers

/-!
# SLH-DSA on x86-64: SHA2's `thash4`, two lanes at a time, correctness

`thash4x2` with `Compress2.compress2` computes the outputs of the four lanes
(`pairs_correct`): a pass of its loop does two (`pair_ok`), whose blocks and
hash values are next to each other in `work`.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86_64.Thash4Sha2

open VG VG.X86_64 VG.X86_64.Steps
open VG.Impl.SlhDsa.X86_64.Thash4Sha2
open VG.Proof.SlhDsa.Thash4Sha2
open VG.Proof.Sha256 (md)
open VG.Proof.MdStream.X86_64 (callEntry_byte)
open VG.Proof.SlhDsa.X86_64 (sha2Fam Thash4Pre workLen thash4Changes thash4Contract msg outAt MidTable retR)
open VG.Impl.SlhDsa.X86_64.Compress2 (compress2)

variable {stk : Nat} {σ : State}

theorem compress2_keeps : ((instrs compress2).all fun i => !Taint.clobbers i .rsp && !Taint.clobbers i .r8 &&
    !Taint.clobbers i .r9) = true := by decide +kernel

/-- One call of the compression function of two messages, on the hash values
`work[oSt]` and `work[oSt + 32]` and the blocks `work[oBuf]` and `work[oBuf + 640]`. -/
theorem call2_ok (hp : Thash4Pre sha2Fam 16 stk σ) (hstk : 8 ≤ stk) {name : String} {s : State} (hwr : s.wr = σ.wr)
    (hsp : s.gpr .rsp = σ.gpr .rsp) (hdi : s.gpr .rdi = W σ + BitVec.ofNat 64 oSt) (hsi : s.gpr .rsi = W σ)
    (hdx : s.gpr .rdx = BitVec.ofNat 64 (nb σ)) {Q : State → Prop}
    (hQ : ∀ s', s'.rd = s.rd → s'.wr = s.wr → (∀ r ∈ calleeSaved, s'.gpr r = s.gpr r) → s'.gpr .r8 = s.gpr .r8 →
      s'.gpr .r9 = s.gpr .r9 → Frame [⟨W σ + BitVec.ofNat 64 oSt, 64⟩, below (σ.gpr .rsp) 8] s.mem s'.mem →
      (∀ st buf, Slots st buf → md.stateAt s'.mem (W σ + BitVec.ofNat 64 st) =
        md.compressBlocks (md.stateAt s.mem (W σ + BitVec.ofNat 64 st)) s.mem (W σ + BitVec.ofNat 64 buf) (nb σ)) → Q s') :
    WP isa (.call name compress2) s Q := by
  have hd := dims hp
  have hW := hd.work_fit
  have hn := hd.nb_hi
  have hn' := hd.nb_lo
  have o : oSt = 1280 := rfl
  have hw' : workLen = 2400 := rfl
  have hnb : (BitVec.ofNat 64 (nb σ)).toNat = nb σ := by rw [BitVec.toNat_ofNat]; omega
  have hne : ∀ r : Reg, r ≠ .rsp → s.callEntry.gpr r = s.gpr r := fun r h => State.callEntry_gpr _ h
  have hsw : Region.Sub (below (σ.gpr .rsp) 8) (below (σ.gpr .rsp) stk) := Offset.sub_below _ hstk (by omega)
  have hsk : ∀ {a n : Nat}, a + n ≤ workLen →
      (below (σ.gpr .rsp) 8).Disjoint ⟨W σ + BitVec.ofNat 64 a, n⟩ := fun h =>
    (hp.stk_work.sub_left hsw).sub_right (Offset.sub_base _ h)
  have hwk : ∀ {a n : Nat}, a + n ≤ workLen → Covers [⟨W σ + BitVec.ofNat 64 a, n⟩] s.wr := fun h =>
    Covers.of_sub fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact ⟨⟨W σ, workLen⟩, by rw [hwr, hp.wr]; simp, _, rfl, h⟩
  have keeps := List.all_eq_true.mp compress2_keeps
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at keeps
  refine WP.call (k := Compress2.contract) Compress2.ok (fun i hi => (keeps i hi).1.1) (by rw [Compress2.depth]; decide)
    (rd := [⟨W σ + BitVec.ofNat 64 0, 640 + 64 * nb σ⟩]) (wr := [⟨W σ + BitVec.ofNat 64 oSt, 64⟩]) ?_ ?_ ?_ ?_
  · simp only [Compress2.contract, State.withRegions_gpr, State.withRegions_rd, State.withRegions_wr, State.callEntry_rsp,
      hne _ (by decide : Reg.rdi ≠ .rsp), hne _ (by decide : Reg.rsi ≠ .rsp), hne _ (by decide : Reg.rdx ≠ .rsp),
      hdi, hsi, hdx, hsp, hnb, ofNat_zero]
    refine ⟨trivial, trivial, ?_, hsk (a := oSt) (n := 64) (by omega), hn', hn⟩
    have := Offset.disjoint (W σ) (d := oSt) (n := 64) (e := 0) (k := 640 + 64 * nb σ) (by omega) (by omega) (by omega)
    rwa [ofNat_zero] at this
  · refine Covers.right ?_
    exact Covers.append_left (hwk (a := 0) (n := 640 + 64 * nb σ) (by omega)) (hwk (a := oSt) (n := 64) (by omega))
  · exact hwk (a := oSt) (n := 64) (by omega)
  intro s' hrd' hwr' hcs hfr hkeep ⟨s₃, hm₃, _, hpost⟩
  simp only [Compress2.contract, State.withRegions_gpr, State.withRegions_mem, hne _ (by decide : Reg.rdi ≠ .rsp),
    hne _ (by decide : Reg.rsi ≠ .rsp), hne _ (by decide : Reg.rdx ≠ .rsp), hdi, hsi, hdx, hm₃, hnb] at hpost
  refine hQ s' hrd' hwr' hcs (hkeep _ fun i hi => (keeps i hi).1.2) (hkeep _ fun i hi => (keeps i hi).2)
    (by rw [Compress2.depth, hsp] at hfr; simpa using hfr) fun st buf hsl => ?_
  have hsl' := hsl.le
  have key : md.stateAt s'.mem (W σ + BitVec.ofNat 64 st) = md.compressBlocks (md.stateAt s.callEntry.mem (W σ + BitVec.ofNat 64 st))
      s.callEntry.mem (W σ + BitVec.ofNat 64 buf) (nb σ) := by
    rcases hsl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have h := hpost _ (.inl rfl)
      rw [show Impl.SlhDsa.X86_64.Compress2.fst.st = 0 from rfl, show Impl.SlhDsa.X86_64.Compress2.fst.buf = 0 from rfl, ofNat_zero] at h
      exact h
    · have h := hpost _ (.inr rfl)
      rw [show Impl.SlhDsa.X86_64.Compress2.snd.st = 32 from rfl, show Impl.SlhDsa.X86_64.Compress2.snd.buf = 640 from rfl, add_ofNat] at h
      exact h
  have hst : md.stateAt s.callEntry.mem (W σ + BitVec.ofNat 64 st) = md.stateAt s.mem (W σ + BitVec.ofNat 64 st) :=
    md.stateAt_congr fun i hi =>
      callEntry_byte s (R := ⟨W σ + BitVec.ofNat 64 st, 32⟩)
        (by rw [hsp]; exact hsk (a := st) (n := 32) (by omega)) (show 32 ≤ 2 ^ 64 by decide) hi
  rw [key, hst]
  exact md.compressBlocks_congr fun j hj =>
    callEntry_byte s (R := ⟨W σ + BitVec.ofNat 64 buf, 64 * nb σ⟩)
      (by rw [hsp]; exact hsk (a := buf) (n := 64 * nb σ) (by omega)) (show 64 * nb σ ≤ 2 ^ 64 by omega) hj

/-- The arguments of a call. -/
theorem args2_ok {u : State} :
    WP isa (.block args2) u (fun v => v.gpr .rdi = u.gpr .r8 + BitVec.ofNat 64 oSt ∧
      v.gpr .rsi = u.gpr .r8 ∧ v.gpr .rdx = u.gpr .r15 ∧ v.mem = u.mem ∧ v.rd = u.rd ∧ v.wr = u.wr ∧
      ∀ r, r ≠ .rdi → r ≠ .rsi → r ≠ .rdx → v.gpr r = u.gpr r) := by
  simp only [args2]
  refine Steps.wp_mov fun t₁ u₁ => Steps.wp_addi fun t₂ u₂ => Steps.wp_mov fun t₃ u₃ => Steps.wp_mov fun t₄ u₄ => WP.block_nil ?_
  refine ⟨?_, ?_, ?_, by rw [u₄.mem, u₃.mem, u₂.mem, u₁.mem], by rw [u₄.rd, u₃.rd, u₂.rd, u₁.rd],
    by rw [u₄.wr, u₃.wr, u₂.wr, u₁.wr], fun r a b c => ?_⟩
  · rw [u₄.other _ (by decide), u₃.other _ (by decide), u₂.gpr, u₁.gpr, sx_ofNat (by decide)]
  · rw [u₄.other _ (by decide), u₃.gpr, u₂.other _ (by decide), u₁.other _ (by decide)]
  · rw [u₄.gpr, u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide)]
  · rw [u₄.other _ c, u₃.other _ b, u₂.other _ a, u₁.other _ a]

/-- What `work` holds for the first lane, while the second's is built. -/
theorem cont_other (hp : Thash4Pre sha2Fam 16 stk σ) {s t : State} (hk : Keeps σ (oSt + 32) (oBuf + 640) s t) {a n : Nat} {f : Nat → Byte}
    (h : Cont s.mem (W σ + BitVec.ofNat 64 a) f n) (ha : a + n ≤ oBuf + 640 ∨ oBuf + 1280 ≤ a ∧ a + n ≤ oSt + 32) :
    Cont t.mem (W σ + BitVec.ofNat 64 a) f n := fun j hj => by
  have hW := (dims hp).work_fit
  have o : oSt = 1280 := rfl
  have o' : oBuf = 0 := rfl
  have hw' : workLen = 2400 := rfl
  rw [← h j hj, add_ofNat]
  refine hk.frame _ fun r hr hc => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl <;> exact not_contains_off _ (by omega) (by omega) (by omega) (by omega) hc

/-- Two lanes, `k` and `k + 1`, and `rest` after them. -/
theorem pair_ok (hp : Thash4Pre sha2Fam 16 stk σ) (hstk : 8 ≤ stk) {name : String} {k : Nat} (hk : k + 1 < 4) {m : Nat} (hm : m < 2) {s : State}
    (b₀ : Base σ stk s) (h₀ : s.gpr .r12 = laneP σ k) (hx : s.gpr .rbx = BitVec.ofNat 64 m) (l₀ : LanesFrom σ k s) (d₀ : Done σ k s) :
    WP isa (pair name compress2) s fun t => (Base σ stk t ∧ t.gpr .r12 = laneP σ (k + 2) ∧ t.gpr .rbx = BitVec.ofNat 64 (m + 1) ∧
      LanesFrom σ (k + 2) t ∧ Done σ (k + 2) t) ∧ t.zf = some (decide (m + 1 = 2)) := by
  have hd := dims hp
  have hW := hd.work_fit
  have hs := hd.str_lo
  have hstr := hd.len_str
  have hn := hd.nb_hi
  have sl : Slots oSt oBuf := .inl ⟨rfl, rfl⟩
  have sl' : Slots (oSt + 32) (oBuf + 640) := .inr ⟨rfl, rfl⟩
  have o₁ : oSt = 1280 := rfl
  have o₂ : oSave = 1344 := rfl
  have o₃ : oBuf = 0 := rfl
  have hw' : workLen = 2400 := rfl
  simp only [pair]
  -- the blocks
  refine WP.seq (WP.mono (build_ok hp b₀ sl (L := .r12) (by decide) (by omega) h₀ (l₀ _ (Nat.le_refl _) (by omega))) fun t₁ ⟨k₁, c₁, e₁⟩ => ?_)
  have b₁ := Base.of_keeps hp b₀ sl k₁
  have g₁ : t₁.gpr .r12 = laneP σ k := by rw [k₁.gpr _ (by decide) (by decide) (by decide), h₀]
  refine WP.seq (Steps.wp_mov fun t₂ u₂ => Steps.wp_add fun t₃ u₃ => WP.block_nil ?_)
  have m₃ : t₃.mem = t₁.mem := by rw [u₃.mem, u₂.mem]
  have G₃ : ∀ r, r ≠ .r9 → t₃.gpr r = t₁.gpr r := fun r h => by rw [u₃.other r h, u₂.other r h]
  have b₃ : Base σ stk t₃ := ⟨by rw [u₃.rd, u₂.rd, b₁.rd], by rw [u₃.wr, u₂.wr, b₁.wr], by rw [G₃ _ (by decide), b₁.r8],
    by rw [G₃ _ (by decide), b₁.r13], by rw [G₃ _ (by decide), b₁.r14], by rw [G₃ _ (by decide), b₁.r15],
    by rw [G₃ _ (by decide), b₁.rsp], by rw [G₃ _ (by decide), b₁.rbp], by rw [m₃]; exact b₁.saved, by rw [m₃]; exact b₁.frame⟩
  have h9 : t₃.gpr .r9 = laneP σ (k + 1) := by
    rw [u₃.gpr, u₂.gpr, u₂.other _ (by decide), g₁, b₁.r13, laneP_succ]
  refine WP.seq (WP.mono (build_ok hp b₃ sl' (L := .r9) (by decide) hk h9 fun j hj => by
    rw [m₃, lane_frame hp k₁.frame (away_keeps sl) hk (by omega)]; exact l₀ _ (by omega) hk j hj) fun t₄ ⟨k₄, c₄, e₄⟩ => ?_)
  have b₄ := Base.of_keeps hp b₃ sl' k₄
  have c₁' : Cont t₄.mem _ _ _ := cont_other hp k₄ (m₃ ▸ c₁) (by omega)
  have e₁' : Cont t₄.mem _ _ _ := cont_other hp k₄ (m₃ ▸ e₁) (by omega)
  -- the compression
  refine WP.seq (WP.mono args2_ok fun t₅ ⟨d₅, s₅, x₅, m₅, r₅, w₅, g₅⟩ => ?_)
  refine WP.seq (call2_ok hp hstk (by rw [w₅, b₄.wr]) (by rw [g₅ _ (by decide) (by decide) (by decide), b₄.rsp])
    (by rw [d₅, b₄.r8]) (by rw [s₅, b₄.r8]) (by rw [x₅, b₄.r15]) fun t₆ r₆ w₆ g₆ h8 h9' f₆ e₆ => ?_)
  rw [m₅] at f₆ e₆
  have C₆ : ∀ r ∈ calleeSaved, t₆.gpr r = t₄.gpr r := fun r hr => by
    rw [g₆ r hr]
    refine g₅ r ?_ ?_ ?_ <;> (rintro rfl; revert hr; decide)
  have R8 : t₆.gpr .r8 = W σ := by rw [h8, g₅ _ (by decide) (by decide) (by decide), b₄.r8]
  have R9 : t₆.gpr .r9 = laneP σ (k + 1) := by
    rw [h9', g₅ _ (by decide) (by decide) (by decide), k₄.gpr _ (by decide) (by decide) (by decide), h9]
  have R12 : t₆.gpr .r12 = laneP σ k := by
    rw [C₆ _ (by decide), k₄.gpr _ (by decide) (by decide) (by decide), G₃ _ (by decide), g₁]
  have W₆ : t₆.wr = σ.wr := by rw [w₆, w₅, b₄.wr]
  have D₆ : t₆.rd = σ.rd := by rw [r₆, r₅, b₄.rd]
  have F₆ : Frame [⟨W σ + BitVec.ofNat 64 oSt, 64⟩, below (σ.gpr .rsp) stk] t₄.mem t₆.mem := f₆.sub fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨_, .head _, fun _ h => h⟩
    · exact ⟨_, .tail _ (.head _), Offset.sub_below _ hstk (by omega)⟩
  have a₆ : ∀ {j}, AwayFrom σ stk j [⟨W σ + BitVec.ofNat 64 oSt, 64⟩, below (σ.gpr .rsp) stk] := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact .inl (Offset.sub_base _ (by decide))
    · exact .inr (.inl rfl)
  -- the outputs
  refine WP.block_append (WP.mono (out_ok hp (L := .r12) (by decide) (by omega) (st := oSt) (by decide) R12
    R8 W₆ D₆ 4 (Nat.le_refl _)) fun t₇ ⟨g₇, r₇, w₇, c₇, f₇⟩ => ?_)
  refine WP.block_append (WP.mono (out_ok hp (L := .r9) (by decide) hk (st := oSt + 32) (by decide) (by rw [g₇ _ (by decide), R9])
    (by rw [g₇ _ (by decide), R8]) (by rw [w₇, W₆]) (by rw [r₇, D₆]) 4 (Nat.le_refl _)) fun t₈ ⟨g₈, r₈, w₈, c₈, f₈⟩ => ?_)
  refine Steps.wp_mov fun v₁ y₁ => Steps.wp_add fun v₂ y₂ => Steps.wp_addi fun v₃ y₃ => Levels.wp_cmpi fun v₄ gx mx rx wx zx => WP.block_nil ?_
  have M : v₄.mem = t₈.mem := by rw [mx, y₃.mem, y₂.mem, y₁.mem]
  have G : ∀ r, r ≠ .rax → r ≠ .r12 → r ≠ .rbx → v₄.gpr r = t₆.gpr r := fun r a b c => by
    rw [gx, y₃.other r c, y₂.other r b, y₁.other r b, g₈ r a, g₇ r a]
  have X : v₃.gpr .rbx = BitVec.ofNat 64 (m + 1) := by
    rw [y₃.gpr, y₂.other _ (by decide), y₁.other _ (by decide), g₈ _ (by decide), g₇ _ (by decide), C₆ _ (by decide),
      k₄.gpr _ (by decide) (by decide) (by decide), G₃ _ (by decide), k₁.gpr _ (by decide) (by decide) (by decide), hx, BitVec.ofNat_add]
    rfl
  have R13 : t₈.gpr .r13 = σ.gpr .rsi := by rw [g₈ _ (by decide), g₇ _ (by decide), C₆ _ (by decide), b₄.r13]
  have digest : ∀ {st buf j : Nat}, Slots st buf → Cont t₄.mem (W σ + BitVec.ofNat 64 st) (fmid σ) 32 →
      Cont t₄.mem (W σ + BitVec.ofNat 64 buf) (tb (msg σ j)) (64 * nb σ) → ∀ pk, MidTable pk σ.mem (W σ) →
      (List.range 16).map (outByte t₆.mem (W σ + BitVec.ofNat 64 st)) = sha2Th pk (msg σ j) 16 := fun h c e pk hpk => by
    rw [← digest_take16, e₆ _ _ h]; exact lane_out hp c e hpk
  refine ⟨⟨⟨by rw [rx, y₃.rd, y₂.rd, y₁.rd, r₈, r₇, D₆], by rw [wx, y₃.wr, y₂.wr, y₁.wr, w₈, w₇, W₆],
      by rw [G _ (by decide) (by decide) (by decide), R8], by rw [G _ (by decide) (by decide) (by decide), C₆ _ (by decide), b₄.r13],
      by rw [G _ (by decide) (by decide) (by decide), C₆ _ (by decide), b₄.r14],
      by rw [G _ (by decide) (by decide) (by decide), C₆ _ (by decide), b₄.r15],
      by rw [G _ (by decide) (by decide) (by decide), C₆ _ (by decide), b₄.rsp],
      by rw [G _ (by decide) (by decide) (by decide), C₆ _ (by decide), b₄.rbp], fun i hi => ?_, ?_⟩, ?_, by rw [gx, X],
      fun j hj hj4 q hq => ?_, fun pk hpk j hj => ?_⟩, ?_⟩
  · rw [M, ← b₄.saved i hi]
    refine Mem.readW_congr fun j hj => ?_
    rw [add_ofNat, work_frame_out hp hk f₈ (by omega), work_frame_out hp (by omega) f₇ (by omega)]
    refine F₆ _ fun r hr hc => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact not_contains_off _ (by omega) (by omega) (by omega) (by omega) hc
    · exact hp.stk_work _ hc (Offset.contains_base _ (by omega) (by omega))
  · rw [M]
    refine b₄.frame.trans ((frame_thash4 F₆ fun r hr => ?_).trans ((frame_thash4 f₇ fun r hr => ?_).trans (frame_thash4 f₈ fun r hr => ?_)))
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact .inl (Offset.sub_base _ (by decide))
      · exact .inr (.inl rfl)
    · rw [List.mem_singleton.mp hr]
      exact .inr (.inr ⟨k, by omega, by rw [outAt_eq hp]⟩)
    · rw [List.mem_singleton.mp hr]
      exact .inr (.inr ⟨k + 1, hk, by rw [outAt_eq hp]⟩)
  · rw [gx, y₃.other _ (by decide), y₂.gpr, y₁.gpr, y₁.other _ (by decide), g₈ _ (by decide), g₇ _ (by decide), R9, R13,
      show k + 2 = k + 1 + 1 from rfl, laneP_succ (k + 1)]
  · rw [M, lane_frame hp f₈ (away_out hk (by omega)) hj4 (by omega), lane_frame hp f₇ (away_out (by omega) (by omega)) hj4 (by omega),
      lane_frame hp F₆ a₆ hj4 (by omega), lane_frame hp k₄.frame (away_keeps sl') hj4 (by omega), m₃,
      lane_frame hp k₁.frame (away_keeps sl) hj4 (by omega)]
    exact l₀ j (by omega) hj4 q hq
  · rw [M]
    by_cases c : j = k + 1
    · subst c
      rw [bytes_of_cont hp c₈]
      rw [← digest_take16, stateAt_frame_out hp (by omega) f₇ (by omega), digest_take16]
      exact digest sl' c₄ e₄ pk hpk
    · rw [out_frame hp f₈ (away_out hk (by omega)) (by omega)]
      by_cases c' : j = k
      · subst c'
        rw [bytes_of_cont hp c₇]
        exact digest sl c₁' e₁' pk hpk
      · rw [out_frame hp f₇ (away_out (by omega) (by omega)) (by omega), out_frame hp F₆ a₆ (by omega),
          out_frame hp k₄.frame (away_keeps sl') (by omega), m₃, out_frame hp k₁.frame (away_keeps sl) (by omega)]
        exact d₀ pk hpk j (by omega)
  · rw [zx, X]
    exact (by decide : ∀ k < 2, some (BitVec.ofNat 64 (k + 1) - BitVec.signExtend 64 (2 : BitVec 32) == 0) = some (decide (k + 1 = 2))) m hm

/-- `thash4x2` from a state satisfying `Thash4Pre sha2Fam 16 stk` ends with each
output `sha2Th` of its message, for every key whose hash value after its
block `work` holds. -/
theorem pairs_correct (hp : Thash4Pre sha2Fam 16 stk σ) (hstk : 8 ≤ stk) {name : String} :
    WP isa (thash4x2 name compress2) σ (fun s' =>
      (∀ pk, MidTable pk σ.mem (σ.gpr .r8) → ∀ k < 4, Spec.Sha3.bytesAt s'.mem (outAt σ k) 16 = sha2Th pk (msg σ k) 16) ∧
      Frame (thash4Changes 16 stk σ) σ.mem s'.mem ∧ ∀ r ∈ calleeSaved, s'.gpr r = σ.gpr r) := by
  let I (m : Nat) (t : State) : Prop := Base σ stk t ∧ t.gpr .r12 = laneP σ (2 * m) ∧ t.gpr .rbx = BitVec.ofNat 64 m ∧
    LanesFrom σ (2 * m) t ∧ Done σ (2 * m) t
  refine WP.seq (WP.mono (pro_ok hp) fun t₀ ⟨b₀, h₀, c₀, l₀, d₀⟩ => ?_)
  refine WP.seq (WP.mono (count_wp (I := I) (N := 2) (n := 0) (fun m hm s ⟨b, h, c, l, d⟩ => ?_) (by decide)
    ⟨b₀, h₀, c₀, l₀, d₀⟩) fun t₂ ⟨b₂, _, _, _, d₂⟩ => ?_)
  · exact pair_ok hp hstk (k := 2 * m) (show 2 * m + 1 < 4 by omega) hm b h c l d
  · exact WP.mono (epi_ok hp b₂) fun t₅ ⟨m₅, c₅⟩ => ⟨fun pk hm k hk => by rw [m₅]; exact d₂ pk hm k hk, by rw [m₅]; exact b₂.frame, c₅⟩

/-- `thash4x2`, once it is constant time and never loads MXCSR. -/
theorem pairs_verified {name : String} (hmx : (thash4x2 name compress2).allInstrs (fun i => !loadsMxcsr i) = true)
    (hct : ConstantTime isa (thash4Contract sha2Fam 16 8).pre (thash4Contract sha2Fam 16 8).pub (thash4x2 name compress2)) :
    Verified X86_64.target (thash4x2 name compress2) (thash4Contract sha2Fam 16 8) :=
  ⟨fun s hs => by
    obtain ⟨t, s', he, h1, h2, h3⟩ := pairs_correct hs (Nat.le_refl 8) (name := name)
    exact ⟨t, s', he, abiPreserved_of_exec hmx he ⟨h3, h2.readW (r := retR s) (by simp [Region.Contains])
      (ret_changes hs (by decide)) (by decide)⟩, h1, h2⟩, hct, ⟨_, sat_pre⟩⟩

end VG.Proof.SlhDsa.X86_64.Thash4Sha2
