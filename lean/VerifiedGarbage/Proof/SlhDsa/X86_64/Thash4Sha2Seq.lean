module

-- separate module: the sequential `thash4` over a compression function, rebuilt only when it changes

public import VerifiedGarbage.Proof.SlhDsa.X86_64.Thash4Sha2Correct
public import VerifiedGarbage.Proof.SlhDsa.X86_64.Thash4Sha2Verified
import VerifiedGarbage.Proof.SlhDsa.X86_64.VerifyChainsSha2Group
import VerifiedGarbage.Proof.SlhDsa.X86_64.LevelsBase
public import VerifiedGarbage.Proof.MdStream.X86_64.Common
public import VerifiedGarbage.Proof.Sha256.X86_64.Stream.Md
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Covers

/-!
# SLH-DSA on x86-64: SHA2's `thash4`, correctness

`thash4 name code` computes the outputs of the four lanes (`correct`) for any
implementation of the SHA-256 compression function whose scratch space fits
`work[oScr]` (208 bytes): a pass of its loop does one (`lane_ok`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86_64.Thash4Sha2

open VG VG.X86_64 VG.X86_64.Steps
open VG.Impl.SlhDsa.X86_64.Thash4Sha2
open VG.Proof.SlhDsa.Thash4Sha2
open VG.Proof.Sha256 (md)
open VG.Proof.MdStream.X86_64 (CalleeOk compressK callEntry_byte)
open VG.Proof.SlhDsa.X86_64 (sha2Fam Thash4Pre workLen thash4Changes thash4Contract msg outAt MidTable retR)

variable {stk : Nat} {σ : State}

/-- One call of the compression function, on the hash value `work[st]` and
the blocks `work[buf]`. -/
theorem call_ok (hp : Thash4Pre sha2Fam 16 stk σ) (hstk : 8 ≤ stk) {so : Nat} (hso : so ≤ 208) {name : String}
    {code : Prog isa} (hf : CalleeOk (P := Proof.Sha256.X86_64.Stream.paramsS so) md code) {st buf : Nat}
    (hsl : Slots st buf) {s : State} (hwr : s.wr = σ.wr) (hsp : s.gpr .rsp = σ.gpr .rsp)
    (hdi : s.gpr .rdi = W σ + BitVec.ofNat 64 st) (hsi : s.gpr .rsi = W σ + BitVec.ofNat 64 buf)
    (hdx : s.gpr .rdx = BitVec.ofNat 64 (nb σ)) (hcx : s.gpr .rcx = W σ + BitVec.ofNat 64 oScr) {Q : State → Prop}
    (hQ : ∀ s', s'.rd = s.rd → s'.wr = s.wr → (∀ r ∈ calleeSaved, s'.gpr r = s.gpr r) →
      Frame [⟨W σ + BitVec.ofNat 64 st, 32⟩, ⟨W σ + BitVec.ofNat 64 oScr, so⟩, below (σ.gpr .rsp) 8] s.mem s'.mem →
      md.stateAt s'.mem (W σ + BitVec.ofNat 64 st) =
        md.compressBlocks (md.stateAt s.mem (W σ + BitVec.ofNat 64 st)) s.mem (W σ + BitVec.ofNat 64 buf) (nb σ) →
      s'.gpr .rcx = s.gpr .rcx → Q s') :
    WP isa (.call name code) s Q := by
  have hd := dims hp
  have hW := hd.work_fit
  have hn := hd.nb_hi
  have hsl' := hsl.le
  have o : oScr = 1392 := rfl
  have hnb : (BitVec.ofNat 64 (nb σ)).toNat = nb σ := by rw [BitVec.toNat_ofNat]; omega
  have hN : Proof.Sha256.X86_64.Stream.params.N = 32 := rfl
  have hB : Proof.Sha256.X86_64.Stream.params.B = 64 := rfl
  have hne : ∀ r : Reg, r ≠ .rsp → s.callEntry.gpr r = s.gpr r := fun r h => State.callEntry_gpr _ h
  have hsw : Region.Sub (below (σ.gpr .rsp) 8) (below (σ.gpr .rsp) stk) := Offset.sub_below _ hstk (by omega)
  have hsk : ∀ {a n : Nat}, a + n ≤ workLen →
      (below (σ.gpr .rsp) 8).Disjoint ⟨W σ + BitVec.ofNat 64 a, n⟩ := fun h =>
    (hp.stk_work.sub_left hsw).sub_right (Offset.sub_base _ h)
  have hwk : ∀ {a n : Nat}, a + n ≤ workLen → Covers [⟨W σ + BitVec.ofNat 64 a, n⟩] s.wr := fun h =>
    Covers.of_sub fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact ⟨⟨W σ, workLen⟩, by rw [hwr, hp.wr]; simp, _, rfl, h⟩
  refine WP.call (k := compressK (P := Proof.Sha256.X86_64.Stream.paramsS so) md) hf.verified hf.nosp (by rw [hf.depth]; decide)
    (rd := [⟨W σ + BitVec.ofNat 64 buf, 64 * nb σ⟩])
    (wr := [⟨W σ + BitVec.ofNat 64 st, 32⟩, ⟨W σ + BitVec.ofNat 64 oScr, so⟩]) ?_ ?_ ?_ ?_
  · simp only [compressK, State.withRegions_gpr, State.withRegions_rd, State.withRegions_wr, State.callEntry_rsp,
      hne _ (by decide : Reg.rdi ≠ .rsp), hne _ (by decide : Reg.rsi ≠ .rsp), hne _ (by decide : Reg.rdx ≠ .rsp),
      hne _ (by decide : Reg.rcx ≠ .rsp), hdi, hsi, hdx, hcx, hsp, hnb, hN, hB]
    refine ⟨trivial, trivial, Offset.disjoint _ (by omega) (by omega) (by omega),
      Offset.disjoint _ (by omega) (by simp only [workLen] at hW; omega) (by omega),
      Offset.disjoint _ (by omega) (by simp only [workLen] at hW; omega) (by omega),
      hsk (a := st) (n := 32) (by simp only [workLen]; omega), hsk (a := oScr) (n := so) (by simp only [workLen]; omega)⟩
  · refine Covers.right ?_
    exact Covers.append_left (hwk (a := buf) (n := 64 * nb σ) (by simp only [workLen]; omega))
      (Covers.pair (hwk (a := st) (n := 32) (by simp only [workLen]; omega))
        (hwk (a := oScr) (n := so) (by simp only [workLen]; omega)))
  · exact Covers.pair (hwk (a := st) (n := 32) (by simp only [workLen]; omega))
      (hwk (a := oScr) (n := so) (by simp only [workLen]; omega))
  intro s' hrd' hwr' hcs hfr hkeep ⟨s₃, hm₃, _, hpost⟩
  simp only [compressK, State.withRegions_gpr, State.withRegions_mem, hne _ (by decide : Reg.rdi ≠ .rsp),
    hne _ (by decide : Reg.rsi ≠ .rsp), hne _ (by decide : Reg.rdx ≠ .rsp), hdi, hsi, hdx, hm₃, hnb, hN, hB] at hpost
  refine hQ s' hrd' hwr' hcs (by rw [hf.depth, hsp] at hfr; simpa using hfr) ?_ (hkeep .rcx hf.keeps_rcx)
  rw [hpost]
  have hst : md.stateAt s.callEntry.mem (W σ + BitVec.ofNat 64 st) = md.stateAt s.mem (W σ + BitVec.ofNat 64 st) :=
    md.stateAt_congr fun i hi =>
      callEntry_byte s (R := ⟨W σ + BitVec.ofNat 64 st, 32⟩)
        (by rw [hsp]; exact hsk (a := st) (n := 32) (by simp only [workLen]; omega))
        (show 32 ≤ 2 ^ 64 by decide) hi
  rw [hst]
  exact md.compressBlocks_congr fun j hj =>
    callEntry_byte s (R := ⟨W σ + BitVec.ofNat 64 buf, 64 * nb σ⟩)
      (by rw [hsp]; exact hsk (a := buf) (n := 64 * nb σ) (by simp only [workLen]; omega))
      (show 64 * nb σ ≤ 2 ^ 64 by omega) hj

theorem add_sub_ofNat (p : Addr) {a b : Nat} (h : b ≤ a) (_ha : a < 2 ^ 64) :
    p + BitVec.ofNat 64 a - BitVec.ofNat 64 b = p + BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- The arguments of a call. -/
theorem args_ok {u : State} :
    WP isa (.block args) u (fun v => v.gpr .rdi = u.gpr .r8 + BitVec.ofNat 64 oSt ∧
      v.gpr .rsi = u.gpr .r8 + BitVec.ofNat 64 oBuf ∧ v.gpr .rdx = u.gpr .r15 ∧
      v.gpr .rcx = u.gpr .r8 + BitVec.ofNat 64 oScr ∧ v.mem = u.mem ∧ v.rd = u.rd ∧ v.wr = u.wr ∧
      ∀ r ∈ calleeSaved, v.gpr r = u.gpr r) := by
  simp only [args]
  refine Steps.wp_mov fun t₁ u₁ => Steps.wp_addi fun t₂ u₂ => Steps.wp_mov fun t₃ u₃ => Steps.wp_addi fun t₄ u₄ =>
    Steps.wp_mov fun t₅ u₅ => Steps.wp_mov fun t₆ u₆ => Steps.wp_addi fun t₇ u₇ => WP.block_nil ?_
  refine ⟨?_, ?_, ?_, ?_, by rw [u₇.mem, u₆.mem, u₅.mem, u₄.mem, u₃.mem, u₂.mem, u₁.mem],
    by rw [u₇.rd, u₆.rd, u₅.rd, u₄.rd, u₃.rd, u₂.rd, u₁.rd], by rw [u₇.wr, u₆.wr, u₅.wr, u₄.wr, u₃.wr, u₂.wr, u₁.wr],
    fun r hr => ?_⟩
  · rw [u₇.other _ (by decide), u₆.other _ (by decide), u₅.other _ (by decide), u₄.other _ (by decide),
      u₃.other _ (by decide), u₂.gpr, u₁.gpr, sx_ofNat (by decide)]
  · rw [u₇.other _ (by decide), u₆.other _ (by decide), u₅.other _ (by decide), u₄.gpr, u₃.gpr,
      u₂.other _ (by decide), u₁.other _ (by decide), sx_ofNat (by decide)]
  · rw [u₇.other _ (by decide), u₆.other _ (by decide), u₅.gpr, u₄.other _ (by decide), u₃.other _ (by decide),
      u₂.other _ (by decide), u₁.other _ (by decide)]
  · rw [u₇.gpr, u₆.gpr, u₅.other _ (by decide), u₄.other _ (by decide), u₃.other _ (by decide),
      u₂.other _ (by decide), u₁.other _ (by decide), sx_ofNat (by decide)]
  · have hne : r ≠ .rdi ∧ r ≠ .rsi ∧ r ≠ .rdx ∧ r ≠ .rcx := by
      simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [u₇.other _ hne.2.2.2, u₆.other _ hne.2.2.2, u₅.other _ hne.2.2.1, u₄.other _ hne.2.1,
      u₃.other _ hne.2.1, u₂.other _ hne.1, u₁.other _ hne.1]

/-- A byte of `work` outside a call's hash value and scratch space. -/
theorem call_byte (hp : Thash4Pre sha2Fam 16 stk σ) (hstk : 8 ≤ stk) {so st : Nat} {m m' : Mem}
    (hf : Frame [⟨W σ + BitVec.ofNat 64 st, 32⟩, ⟨W σ + BitVec.ofNat 64 oScr, so⟩, below (σ.gpr .rsp) 8] m m')
    (hst : st + 32 ≤ workLen) (hso : oScr + so ≤ workLen) {a : Nat} (ha : a < workLen) (h₁ : a < st ∨ st + 32 ≤ a)
    (h₂ : a < oScr ∨ oScr + so ≤ a) : m' (W σ + BitVec.ofNat 64 a) = m (W σ + BitVec.ofNat 64 a) := by
  have hW := (dims hp).work_fit
  simp only [workLen] at *
  refine hf _ fun r hr hc => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact not_contains_off _ h₁ (by omega) (by omega) (by omega) hc
  · exact not_contains_off _ h₂ (by omega) (by omega) (by omega) hc
  · exact hp.stk_work _ ((Offset.sub_below _ hstk (by omega)) _ hc)
      (Offset.contains_base _ (by simp only [workLen]; omega) (by omega))

/-- A lane, `k`, and `rest` after it. -/
theorem lane_ok (hp : Thash4Pre sha2Fam 16 stk σ) (hstk : 8 ≤ stk) {so : Nat} (hso : so ≤ 208) {name : String}
    {code : Prog isa} (hf : CalleeOk (P := Proof.Sha256.X86_64.Stream.paramsS so) md code) {k : Nat} (hk : k < 4) {s : State}
    (b₀ : Base σ stk s) (h₀ : s.gpr .r12 = laneP σ k) (l₀ : LanesFrom σ k s) (d₀ : Done σ k s) {rest : List Instr} {Q : State → Prop}
    (hQ : ∀ t, Base σ stk t → t.gpr .r12 = laneP σ k → t.gpr .rbx = s.gpr .rbx → LanesFrom σ (k + 1) t → Done σ (k + 1) t →
      WP isa (.block rest) t Q) : WP isa (lane name code rest) s Q := by
  have hd := dims hp
  have hW := hd.work_fit
  have hs := hd.str_lo
  have hstr := hd.len_str
  have sl : Slots oSt oBuf := ⟨rfl, rfl⟩
  have o : oScr = 1392 := rfl
  have o₁ : oSt = 1280 := rfl
  have o₂ : oSave = 1344 := rfl
  simp only [lane]
  -- the blocks
  refine WP.seq (WP.mono (build_ok hp b₀ sl (L := .r12) (by decide) hk h₀ (l₀ _ (Nat.le_refl _) hk)) fun t₁ ⟨k₁, c₁, e₁⟩ => ?_)
  have b₁ := Base.of_keeps hp b₀ sl k₁
  -- the compression
  refine WP.seq (WP.mono args_ok fun t₂ ⟨d₂, s₂, x₂, v₂, m₂, r₂, w₂, g₂⟩ => ?_)
  refine WP.seq (call_ok hp hstk hso hf sl (by rw [w₂, b₁.wr]) (by rw [g₂ _ (by decide), b₁.rsp])
    (by rw [d₂, b₁.r8]) (by rw [s₂, b₁.r8]) (by rw [x₂, b₁.r15]) (by rw [v₂, b₁.r8])
    fun t₃ r₃ w₃ g₃ f₃ e₃ x₃ => ?_)
  refine Steps.wp_mov fun t₄ u₄ => wp_subi fun t₅ u₅ => ?_
  have m₅ : t₅.mem = t₃.mem := by rw [u₅.mem, u₄.mem]
  have hr8 : t₅.gpr .r8 = W σ := by
    rw [u₅.gpr, u₄.gpr, x₃, v₂, b₁.r8, sx_ofNat (by decide), add_sub_ofNat _ (by decide) (by decide), Nat.sub_self, ofNat_zero]
  have g₅ : ∀ r ∈ calleeSaved, t₅.gpr r = t₁.gpr r := fun r hr => by
    have h : r ≠ .r8 := by rintro rfl; revert hr; decide
    rw [u₅.other _ h, u₄.other _ h, g₃ r hr, g₂ r hr]
  have w₅ : t₅.wr = σ.wr := by rw [u₅.wr, u₄.wr, w₃, w₂, b₁.wr]
  have r₅ : t₅.rd = σ.rd := by rw [u₅.rd, u₄.rd, r₃, r₂, b₁.rd]
  have h12 : t₅.gpr .r12 = laneP σ k := by
    rw [g₅ _ (by decide), k₁.gpr _ (by decide) (by decide) (by decide), h₀]
  rw [m₂] at f₃ e₃
  have F₃ : Frame [⟨W σ + BitVec.ofNat 64 oSt, 32⟩, ⟨W σ + BitVec.ofNat 64 oScr, so⟩, below (σ.gpr .rsp) stk]
      t₁.mem t₅.mem := m₅ ▸ f₃.sub fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨_, .head _, fun _ h => h⟩
    · exact ⟨_, .tail _ (.head _), fun _ h => h⟩
    · exact ⟨_, .tail _ (.tail _ (.head _)), Offset.sub_below _ hstk (by omega)⟩
  have a₃ : ∀ {j}, AwayFrom σ stk j [⟨W σ + BitVec.ofNat 64 oSt, 32⟩, ⟨W σ + BitVec.ofNat 64 oScr, so⟩, below (σ.gpr .rsp) stk] :=
    fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact .inl (Offset.sub_base _ (by decide))
      · exact .inl (Offset.sub_base _ (by simp only [workLen]; omega))
      · exact .inr (.inl rfl)
  -- the output
  change WP isa (.block (out .r12 oSt ++ rest)) t₅ Q
  refine WP.block_append (WP.mono (out_ok hp (L := .r12) (by decide) hk (st := oSt) (by decide) h12
    hr8 w₅ r₅ 4 (Nat.le_refl _)) fun t₆ ⟨g₆, r₆, w₆, c₆, f₆⟩ => ?_)
  have G₆ : ∀ r ∈ calleeSaved, t₆.gpr r = t₁.gpr r := fun r hr => by
    rw [g₆ r (by
      simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide), g₅ r hr]
  refine hQ t₆ ⟨by rw [r₆, r₅], by rw [w₆, w₅], by rw [g₆ _ (by decide), hr8], by rw [G₆ _ (by decide), b₁.r13],
      by rw [G₆ _ (by decide), b₁.r14], by rw [G₆ _ (by decide), b₁.r15], by rw [G₆ _ (by decide), b₁.rsp],
      by rw [G₆ _ (by decide), b₁.rbp], fun i hi => ?_, ?_⟩ (by rw [g₆ _ (by decide), h12])
    (by rw [G₆ _ (by decide), k₁.gpr _ (by decide) (by decide) (by decide)]) (fun j hj hj4 q hq => ?_) fun pk hm j hj => ?_
  · rw [← b₁.saved i hi]
    refine Mem.readW_congr fun j hj => ?_
    rw [add_ofNat, work_frame_out hp hk f₆ (by simp only [workLen]; omega), m₅,
      call_byte hp hstk f₃ (by simp only [workLen]; omega) (by simp only [workLen]; omega)
        (by simp only [workLen]; omega) (by omega) (by omega)]
  · refine b₁.frame.trans ((frame_thash4 F₃ fun r hr => ?_).trans (frame_thash4 f₆ fun r hr => ?_))
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact .inl (Offset.sub_base _ (by decide))
      · exact .inl (Offset.sub_base _ (by omega))
      · exact .inr (.inl rfl)
    · rw [List.mem_singleton.mp hr]
      exact .inr (.inr ⟨k, hk, by rw [outAt_eq hp]⟩)
  · rw [lane_frame hp f₆ (away_out hk (by omega)) hj4 (by omega), lane_frame hp F₃ a₃ hj4 (by omega),
      lane_frame hp k₁.frame (away_keeps sl) hj4 (by omega)]
    exact l₀ j (by omega) hj4 q hq
  · by_cases c : j = k
    · subst c
      rw [bytes_of_cont hp c₆, ← digest_take16, m₅, e₃]
      exact lane_out hp c₁ e₁ hm
    · rw [out_frame hp f₆ (away_out hk (by omega)) (by omega), out_frame hp F₃ a₃ (by omega),
        out_frame hp k₁.frame (away_keeps sl) (by omega)]
      exact d₀ pk hm j (by omega)

/-- `thash4` from a state satisfying `Thash4Pre sha2Fam 16 stk` ends with each
output `sha2Th` of its message, for every key whose hash value after its
block `work` holds. -/
theorem correct (hp : Thash4Pre sha2Fam 16 stk σ) (hstk : 8 ≤ stk) {so : Nat} (hso : so ≤ 208) {name : String}
    {code : Prog isa} (hf : CalleeOk (P := Proof.Sha256.X86_64.Stream.paramsS so) md code) :
    WP isa (thash4 name code) σ (fun s' =>
      (∀ pk, MidTable pk σ.mem (σ.gpr .r8) → ∀ k < 4, Spec.Sha3.bytesAt s'.mem (outAt σ k) 16 = sha2Th pk (msg σ k) 16) ∧
      Frame (thash4Changes 16 stk σ) σ.mem s'.mem ∧ ∀ r ∈ calleeSaved, s'.gpr r = σ.gpr r) := by
  let I (k : Nat) (t : State) : Prop := Base σ stk t ∧ t.gpr .r12 = laneP σ k ∧ t.gpr .rbx = BitVec.ofNat 64 k ∧ LanesFrom σ k t ∧ Done σ k t
  have base : ∀ {t u : State}, Base σ stk t → (∀ r, r ≠ .r12 → r ≠ .rbx → u.gpr r = t.gpr r) → u.mem = t.mem → u.rd = t.rd →
      u.wr = t.wr → Base σ stk u := fun b g m r w =>
    ⟨r.trans b.rd, w.trans b.wr, (g _ (by decide) (by decide)).trans b.r8, (g _ (by decide) (by decide)).trans b.r13,
      (g _ (by decide) (by decide)).trans b.r14, (g _ (by decide) (by decide)).trans b.r15, (g _ (by decide) (by decide)).trans b.rsp,
      (g _ (by decide) (by decide)).trans b.rbp,
      by rw [m]; exact b.saved, by rw [m]; exact b.frame⟩
  refine WP.seq (WP.mono (pro_ok hp) fun t₀ ⟨b₀, h₀, c₀, l₀, d₀⟩ => ?_)
  refine WP.seq (WP.mono (WotsSha2.Ver.count_wp (I := I) (N := 4) (n := 0) (fun k hk s ⟨b, h, c, l, d⟩ => ?_) (by decide)
    ⟨b₀, h₀, c₀, l₀, d₀⟩) fun t₂ ⟨b₂, _, _, _, d₂⟩ => ?_)
  · refine lane_ok hp hstk hso hf hk b h l d fun t bt ht ct lt dt => ?_
    refine Steps.wp_add fun v e => Steps.wp_addi fun w f => Levels.wp_cmpi fun x gx mx rx wx zx => WP.block_nil ?_
    have mm : x.mem = t.mem := by rw [mx, f.mem, e.mem]
    have hc : w.gpr .rbx = BitVec.ofNat 64 (k + 1) := by
      rw [f.gpr, e.other _ (by decide), ct, c, BitVec.ofNat_add]; rfl
    refine ⟨⟨base bt (fun r h₁ h₂ => by rw [gx, f.other r h₂, e.other r h₁]) mm (by rw [rx, f.rd, e.rd]) (by rw [wx, f.wr, e.wr]),
      by rw [gx, f.other _ (by decide), e.gpr, ht, bt.r13, laneP_succ], by rw [gx, hc], by rw [LanesFrom, mm]; exact lt,
      by rw [Done, mm]; exact dt⟩, ?_⟩
    rw [zx, hc]
    exact (by decide : ∀ k < 4, some (BitVec.ofNat 64 (k + 1) - BitVec.signExtend 64 (4 : BitVec 32) == 0) = some (decide (k + 1 = 4))) k hk
  · exact WP.mono (epi_ok hp b₂) fun t₅ ⟨m₅, c₅⟩ => ⟨fun pk hm k hk => by rw [m₅]; exact d₂ pk hm k hk, by rw [m₅]; exact b₂.frame, c₅⟩

/-- `thash4` over a compression function, once it is constant time and never
loads MXCSR. -/
theorem verified {so : Nat} (hso : so ≤ 208) {name : String} {code : Prog isa}
    (hf : CalleeOk (P := Proof.Sha256.X86_64.Stream.paramsS so) md code)
    (hmx : (thash4 name code).allInstrs (fun i => !loadsMxcsr i) = true)
    (hct : ConstantTime isa (thash4Contract sha2Fam 16 8).pre (thash4Contract sha2Fam 16 8).pub (thash4 name code)) :
    Verified X86_64.target (thash4 name code) (thash4Contract sha2Fam 16 8) :=
  ⟨fun s hs => by
    obtain ⟨t, s', he, h1, h2, h3⟩ := correct hs (Nat.le_refl 8) hso (name := name) hf
    exact ⟨t, s', he, abiPreserved_of_exec hmx he ⟨h3, h2.readW (r := retR s) (by simp [Region.Contains])
      (ret_changes hs (by decide)) (by decide)⟩, h1, h2⟩, hct, ⟨_, sat_pre⟩⟩

end VG.Proof.SlhDsa.X86_64.Thash4Sha2
