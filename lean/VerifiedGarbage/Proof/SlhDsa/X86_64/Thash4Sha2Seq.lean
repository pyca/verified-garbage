module

-- separate module: the sequential `thash4` over a compression function, rebuilt only when it changes

public import VerifiedGarbage.Proof.SlhDsa.X86_64.Thash4Sha2Correct
public import VerifiedGarbage.Proof.MdStream.X86_64.Common
public import VerifiedGarbage.Proof.Sha256.X86_64.Stream.Md
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Covers

/-!
# SLH-DSA on x86-64: SHA2's `thash4`, the step of two calls

`seqStep name code` meets `StepOk` (`seq_ok`) for any implementation of the
SHA-256 compression function whose scratch space fits `work[oScr]` (208
bytes): it calls it once for each lane of the pair, with its hash value,
its blocks and `nb`.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86_64.Thash4Sha2

open VG VG.X86_64 VG.X86_64.Steps
open VG.Impl.SlhDsa.X86_64.Thash4Sha2
open VG.Proof.SlhDsa.Thash4Sha2
open VG.Proof.Sha256 (md)
open VG.Proof.MdStream.X86_64 (CalleeOk compressK callEntry_byte)
open VG.Proof.SlhDsa.X86_64 (sha2Fam Thash4Pre workLen)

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

/-- `args1 st buf`: the arguments of a call. -/
theorem args1_ok {st buf : Nat} (hst : st < 2 ^ 31) (hbuf : buf < 2 ^ 31) {u : State} :
    WP isa (.block (args1 st buf)) u (fun v => v.gpr .rdi = u.gpr .rbx + BitVec.ofNat 64 st ∧
      v.gpr .rsi = u.gpr .rbx + BitVec.ofNat 64 buf ∧ v.gpr .rdx = u.gpr .r15 ∧
      v.gpr .rcx = u.gpr .rbx + BitVec.ofNat 64 oScr ∧ v.mem = u.mem ∧ v.rd = u.rd ∧ v.wr = u.wr ∧
      ∀ r ∈ calleeSaved, v.gpr r = u.gpr r) := by
  simp only [args1]
  refine Steps.wp_mov fun t₁ u₁ => Steps.wp_addi fun t₂ u₂ => Steps.wp_mov fun t₃ u₃ => Steps.wp_addi fun t₄ u₄ =>
    Steps.wp_mov fun t₅ u₅ => Steps.wp_mov fun t₆ u₆ => Steps.wp_addi fun t₇ u₇ => WP.block_nil ?_
  refine ⟨?_, ?_, ?_, ?_, by rw [u₇.mem, u₆.mem, u₅.mem, u₄.mem, u₃.mem, u₂.mem, u₁.mem],
    by rw [u₇.rd, u₆.rd, u₅.rd, u₄.rd, u₃.rd, u₂.rd, u₁.rd], by rw [u₇.wr, u₆.wr, u₅.wr, u₄.wr, u₃.wr, u₂.wr, u₁.wr],
    fun r hr => ?_⟩
  · rw [u₇.other _ (by decide), u₆.other _ (by decide), u₅.other _ (by decide), u₄.other _ (by decide),
      u₃.other _ (by decide), u₂.gpr, u₁.gpr, sx_ofNat hst]
  · rw [u₇.other _ (by decide), u₆.other _ (by decide), u₅.other _ (by decide), u₄.gpr, u₃.gpr,
      u₂.other _ (by decide), u₁.other _ (by decide), sx_ofNat hbuf]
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

/-- The step of two calls of a compression function whose scratch space fits `work[oScr]`. -/
theorem seq_ok (hp : Thash4Pre sha2Fam 16 stk σ) (hstk : 8 ≤ stk) {so : Nat} (hso : so ≤ 208) {name : String}
    {code : Prog isa} (hf : CalleeOk (P := Proof.Sha256.X86_64.Stream.paramsS so) md code) :
    StepOk σ (seqStep name code) stk := by
  intro u hrd hwr hsp hrbx hr15
  have hW := (dims hp).work_fit
  have sl₀ : Slots oSt0 oBuf0 := .inl ⟨rfl, rfl⟩
  have sl₁ : Slots oSt1 oBuf1 := .inr ⟨rfl, rfl⟩
  simp only [seqStep]
  refine WP.seq (WP.mono (args1_ok (by decide) (by decide)) fun t₁ ⟨d₁, s₁, x₁, c₁, m₁, r₁, w₁, k₁⟩ => ?_)
  refine WP.seq (call_ok hp hstk hso hf sl₀ (by rw [w₁, hwr]) (by rw [k₁ _ (by decide), hsp])
    (by rw [d₁, hrbx]) (by rw [s₁, hrbx]) (by rw [x₁, hr15]) (by rw [c₁, hrbx])
    fun t₂ r₂ w₂ k₂ f₂ e₂ x₂ => ?_)
  have hcx₂ : t₂.gpr .rcx = W σ + BitVec.ofNat 64 oScr := by rw [x₂, c₁, hrbx]
  refine WP.seq (Steps.wp_mov fun t₃a v₁ => wp_subi fun t₃b v₂ => Steps.wp_mov fun t₃c v₃ => wp_subi fun t₃d v₄ =>
    Steps.wp_mov fun t₃ v₅ => WP.block_nil ?_)
  have k₃ : ∀ r ∈ calleeSaved, t₃.gpr r = t₂.gpr r := fun r hr => by
    have hne : r ≠ .rdi ∧ r ≠ .rsi ∧ r ≠ .rdx := by
      simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [v₅.other _ hne.2.2, v₄.other _ hne.2.1, v₃.other _ hne.2.1, v₂.other _ hne.1, v₁.other _ hne.1]
  have m₃ : t₃.mem = t₂.mem := by rw [v₅.mem, v₄.mem, v₃.mem, v₂.mem, v₁.mem]
  have r₃ : t₃.rd = t₂.rd := by rw [v₅.rd, v₄.rd, v₃.rd, v₂.rd, v₁.rd]
  have w₃ : t₃.wr = t₂.wr := by rw [v₅.wr, v₄.wr, v₃.wr, v₂.wr, v₁.wr]
  have hcx₃ : t₃.gpr .rcx = W σ + BitVec.ofNat 64 oScr := by
    rw [v₅.other _ (by decide), v₄.other _ (by decide), v₃.other _ (by decide), v₂.other _ (by decide),
      v₁.other _ (by decide), hcx₂]
  refine WP.seq (call_ok hp hstk hso hf sl₁ (by rw [w₃, w₂, w₁, hwr])
    (by rw [k₃ _ (by decide), k₂ _ (by decide), k₁ _ (by decide), hsp])
    (by rw [v₅.other _ (by decide), v₄.other _ (by decide), v₃.other _ (by decide), v₂.gpr, v₁.gpr, hcx₂,
      sx_ofNat (by decide), add_sub_ofNat _ (by decide) (by decide)]; rfl)
    (by rw [v₅.other _ (by decide), v₄.gpr, v₃.gpr, v₂.other _ (by decide),
      v₁.other _ (by decide), hcx₂, sx_ofNat (by decide), add_sub_ofNat _ (by decide) (by decide)]; rfl)
    (by rw [v₅.gpr, v₄.other _ (by decide), v₃.other _ (by decide), v₂.other _ (by decide), v₁.other _ (by decide),
      k₂ _ (by decide), k₁ _ (by decide), hr15]) hcx₃
    fun t₄a r₄ w₄ k₄ f₄ e₄ x₄ => ?_)
  refine Steps.wp_mov fun t₄b v₆ => wp_subi fun t₄ v₇ => WP.block_nil ?_
  have hm₄ : t₄.mem = t₄a.mem := by rw [v₇.mem, v₆.mem]
  have hbx₄ : t₄.gpr .rbx = u.gpr .rbx := by
    rw [v₇.gpr, v₆.gpr, x₄, hcx₃, sx_ofNat (by decide), add_sub_ofNat _ (by decide) (by decide), hrbx, Nat.sub_self,
      ofNat_zero]
  have o : oScr = 1392 := rfl
  have o₁ : oSt0 = 1280 := rfl
  have o₂ : oSt1 = 1312 := rfl
  have o₃ : oBuf0 = 0 := rfl
  have o₄ : oBuf1 = 640 := rfl
  have hn := (dims hp).nb_hi
  have hm₃ : t₃.mem = t₂.mem := m₃
  have hm₁ : t₁.mem = u.mem := m₁
  rw [hm₄]
  refine ⟨?_, ?_, ?_, by rw [v₇.rd, v₆.rd, r₄, r₃, r₂, r₁], by rw [v₇.wr, v₆.wr, w₄, w₃, w₂, w₁],
    fun g hg => ?_⟩
  rotate_left 3
  · by_cases hb : g = .rbx
    · subst hb; exact hbx₄
    · rw [v₇.other _ hb, v₆.other _ hb, k₄ g hg, k₃ g hg, k₂ g hg, k₁ g hg]
  · rw [show md.stateAt t₄a.mem (W σ + BitVec.ofNat 64 oSt0) = md.stateAt t₂.mem (W σ + BitVec.ofNat 64 oSt0) from
      stateAt_reloc fun i hi => by
        rw [add_ofNat, ← hm₃, call_byte hp hstk f₄ (by simp only [workLen]; omega) (by simp only [workLen]; omega)
          (by simp only [workLen]; omega) (by omega) (by omega)], e₂, hm₁]
  · rw [e₄, hm₃]
    have e₅ : md.stateAt t₂.mem (W σ + BitVec.ofNat 64 oSt1) = md.stateAt u.mem (W σ + BitVec.ofNat 64 oSt1) :=
      stateAt_reloc fun i hi => by
        rw [add_ofNat, call_byte hp hstk f₂ (by simp only [workLen]; omega) (by simp only [workLen]; omega)
          (by simp only [workLen]; omega) (by omega) (by omega), hm₁]
    rw [e₅]
    exact md.compressBlocks_congr fun j hj => by
      rw [add_ofNat, call_byte hp hstk f₂ (by simp only [workLen]; omega) (by simp only [workLen]; omega)
        (by simp only [workLen]; omega) (by omega) (by omega), hm₁]
  · have hsw : Region.Sub (below (σ.gpr .rsp) 8) (below (σ.gpr .rsp) stk) := Offset.sub_below _ hstk (by omega)
    have F₂ : Frame [⟨W σ + BitVec.ofNat 64 oSt0, 64⟩, ⟨W σ + BitVec.ofNat 64 oScr, 208⟩, below (σ.gpr .rsp) stk]
        u.mem t₂.mem := by
      rw [← hm₁]
      refine f₂.sub fun r hr => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact ⟨_, List.mem_cons_self .., Region.sub_prefix (by omega)⟩
      · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), Region.sub_prefix (by omega)⟩
      · exact ⟨_, by simp, hsw⟩
    have F₄ : Frame [⟨W σ + BitVec.ofNat 64 oSt0, 64⟩, ⟨W σ + BitVec.ofNat 64 oScr, 208⟩, below (σ.gpr .rsp) stk]
        t₂.mem t₄a.mem := by
      rw [← hm₃]
      refine f₄.sub fun r hr => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact ⟨_, List.mem_cons_self .., Offset.sub (W σ) (by omega) (by omega)⟩
      · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), Region.sub_prefix (by omega)⟩
      · exact ⟨_, by simp, hsw⟩
    exact F₂.trans F₄

end VG.Proof.SlhDsa.X86_64.Thash4Sha2
