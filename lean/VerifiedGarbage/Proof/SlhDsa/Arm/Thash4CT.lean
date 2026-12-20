module

public import VerifiedGarbage.Proof.SlhDsa.Arm.Thash4Contract
public import VerifiedGarbage.Impl.SlhDsa.Arm.Thash4
public import VerifiedGarbage.Proof.Framework.TaintRel
public import VerifiedGarbage.Proof.Framework.Arm.Taint
import VerifiedGarbage.Proof.Sha3.Arm.Permute
public import VerifiedGarbage.Proof.Sha3.Arm.Out
import VerifiedGarbage.Proof.SlhDsa.Arm.Thash4Lit
import VerifiedGarbage.Proof.Framework.Arm.RelCT
import VerifiedGarbage.Proof.Framework.Arm.Call
import VerifiedGarbage.Proof.Framework.Arm.Exec
import VerifiedGarbage.Proof.Framework.Arm.Steps
import VerifiedGarbage.Proof.Framework.Covers
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.KernelRfl
meta import VerifiedGarbage.Proof.SlhDsa.Arm.Thash4Lit
meta import VerifiedGarbage.Proof.Framework.TaintRel
meta import VerifiedGarbage.Proof.Framework.Arm.Taint
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.Arm.Lit
meta import VerifiedGarbage.Proof.Framework.KernelRfl

-- separate module: it builds in parallel with the proof of correctness (`Thash4Correct`).

/-!
# SLH-DSA on ARMv7: SHAKE's `thash4`, constant time

The taint analysis cannot follow the permutation's saves of `r4`–`r11` in
its scratch space, which the code points `r1` at with an `add` (`work + 200`,
not the base of a region the analysis knows). So each permutation, with the
two moves before it that set its arguments (`perm`, `permRate` for the
last of a message shorter than a block, and `permOut` for a message of
`F`'s or `H`'s length, absorbed straight into the interleaved state), is a
relational summary (`permSum`, `rateSum`, `outSum`,
`Proof/Framework/TaintRel.lean`): from two states that agree on
`r4`, the base of `work`, its call leaks the same trace, since the
precondition it is constant time and returns under (`permRegions`, which
asks only for its regions: `work` is long enough for the state, its scratch
space and the saved registers) holds in both, and it keeps `r4`–`r11`
(`perm_relG`). The analysis of `thash4` uses them at each permutation: the
hint is computed on the same code with each a call of a stub (`thash4'`),
where the summary search finds it by the call's name, and `fillR` puts the
code back where the hint says.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.Arm.Thash4

open VG VG.Arm
open VG.Arm.Taint (T Agree Wf)
open VG.Impl.SlhDsa.Arm (mov)
open VG.Impl.SlhDsa.Arm.Thash4 (perm permRate permOut absorbIn lenF lenH lenTest pro restore start row pad next oPs)

/-! ## The summary of the permutation -/

/-- The registers the permutation keeps. -/
def keepRegs : RegSet Reg := RegSet.ofList [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11]

/-- What the summary needs: `r4` public, the base of `work`, the second of
two writable regions, of at least 1024 bytes. -/
def permPre : T := { regs := RegSet.ofList [.r4], flags := false, lens := [0, 1024], bases := [(.r4, 1)] }

/-- What is public after it: what was of `r4`–`r11`. -/
def permPost (τ : T) : T :=
  { regs := τ.regs.inter keepRegs, flags := false, lens := τ.lens,
    bases := τ.bases.filter (fun p => keepRegs.mem p.1), slots := [], argLen := 0, argBases := [] }

def permSum : VG.Taint.RSum isa taint.T := ⟨perm, permPre, permPost⟩

/-- A call of a stub, where `thash4'` has `perm`. -/
def permStub : Prog isa := .call "vg_keccak_f1600" (.block [])

def stubSum : VG.Taint.RSum isa taint.T := ⟨permStub, permPre, permPost⟩

/-- A call of a stub, where `thash4'` has `permRate n`. -/
def rateStub (n : Nat) : Prog isa := .call (Impl.Sha3.Arm.rateOutName (n / 8)) (.block [])

/-- A call of a stub, where `thash4'` has `permOut n`. -/
def outStub (n : Nat) : Prog isa := .call (Impl.Sha3.Arm.outName (n / 8)) (.block [])

/-- The stubs' summaries. -/
def stubs (n : Nat) : List (VG.Taint.RSum isa taint.T) :=
  [stubSum, ⟨rateStub n, permPre, permPost⟩, ⟨outStub n, permPre, permPost⟩]

def body' : Prog isa :=
  .seq (.block row)
    (.seq (.ite .eq (.seq permStub (.block [mov .r11 .r4])) (.block [])) (.block [.cmp .r10 (.imm 0)]))

def final' (n : Nat) : Prog isa := .seq (.block lenTest) (.ite .eq permStub (rateStub n))

def short' (n m : Nat) : Prog isa := .seq (.block (absorbIn m)) (.seq (outStub n) (.block (next n)))

def general' (n : Nat) : Prog isa :=
  .seq (.block start) (.seq (.loop body' .ne) (.seq (.block pad) (.seq (final' n) (.block (next n)))))

def lane' (n : Nat) : Prog isa :=
  .seq (.block [.cmp .r7 (.imm (BitVec.ofNat 32 (lenF n)))])
    (.ite .eq (short' n (lenF n / 8))
      (.seq (.block [.cmp .r7 (.imm (BitVec.ofNat 32 (lenH n)))]) (.ite .eq (short' n (lenH n / 8)) (general' n))))

/-- `thash4 n`, with each `perm` a call of the stub: the code the hint is
computed on. -/
def thash4' (n : Nat) : Prog isa := .seq (.block pro) (.seq (.loop (lane' n) .ne) (.block restore))

/-! ### The summary holds -/

private theorem addr_toNat' (a : BitVec 32) : (State.addr a).toNat = a.toNat := by
  simp only [State.addr, BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (by have := a.isLt; omega_using [this])

/-- `work`, as `permPre` describes it. -/
theorem work_of_wf {s : State} (h : Wf permPre s) :
    ∃ b ∈ s.wr, b.base = State.addr (s.gpr .r4) ∧ 1024 ≤ b.len ∧ (s.gpr .r4).toNat + 1024 ≤ 2 ^ 32 := by
  obtain ⟨hf, -, hfit⟩ := h.lens (by simp [permPre])
  have hb := h.bases (.r4, 1) (by simp [permPre])
  simp only [VG.Arm.Taint.region] at hb
  generalize hw : s.wr = l at hf hfit hb
  obtain _ | @⟨a, _, l', _, -, hf₂⟩ := hf
  obtain _ | @⟨b, _, l'', _, hbl, -⟩ := hf₂
  have hfb := hfit b (by simp)
  simp only [List.getD_cons_succ, List.getD_cons_zero] at hb
  refine ⟨b, by simp, hb.symm, hbl, ?_⟩
  rw [← hb, addr_toNat'] at hfb
  omega_using [hfb, hbl]

/-- The permutation's regions, within `work`. -/
theorem perm_regions {s : State} {x : BitVec 32} (h : Wf permPre s) (hx : s.gpr .r4 = x) :
    x.toNat + 712 ≤ 2 ^ 32 ∧ (x + BitVec.ofNat 32 200).toNat + 512 ≤ 2 ^ 32 ∧
      Region.Disjoint ((⟨State.addr x, 200⟩ : Region)) ((⟨State.addr (x + BitVec.ofNat 32 200), 512⟩ : Region)) ∧
      Covers [(⟨State.addr x, 200⟩ : Region), (⟨State.addr (x + BitVec.ofNat 32 200), 512⟩ : Region)] s.wr := by
  obtain ⟨b, hb, hbase, hlen, hfit⟩ := work_of_wf h
  rw [hx] at hbase hfit
  have ea : State.addr (x + BitVec.ofNat 32 200) = State.addr x + BitVec.ofNat 64 200 :=
    addr_add (by omega_using [hfit])
  have et : (x + BitVec.ofNat 32 200).toNat = x.toNat + 200 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show 200 < 2 ^ 32 by decide)]
    exact Nat.mod_eq_of_lt (by omega_using [hfit])
  refine ⟨by omega_using [hfit], by rw [et]; omega_using [hfit], ?_, ?_⟩
  · simp only [ea]
    exact Offset.base_disjoint _ (Nat.le_refl _) (by decide)
  · refine Covers.of_sub fun r hr => ⟨b, hb, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨0, by simp [hbase], by show 0 + 200 ≤ b.len; omega_using [hlen]⟩
    · exact ⟨200, by simp only [ea, hbase], by show 200 + 512 ≤ b.len; omega_using [hlen]⟩

/-- What the two moves before the call leave. -/
def After (σ s : State) : Prop :=
  s.gpr .r0 = σ.gpr .r4 ∧ s.gpr .r1 = σ.gpr .r4 + BitVec.ofNat 32 200 ∧
    (∀ r, r ≠ .r0 → r ≠ .r1 → s.gpr r = σ.gpr r) ∧ s.mem = σ.mem ∧ s.rd = σ.rd ∧ s.wr = σ.wr ∧ s.sp = σ.sp

theorem args_wp (σ : State) :
    WP isa (.block [mov .r0 .r4, .dp .add .r1 .r4 (.imm (BitVec.ofNat 32 oPs))]) σ (After σ) := by
  refine Steps.wp_movr fun s₁ u₁ => Steps.wp_addi (by decide) fun s₂ u₂ => WP.block_nil ?_
  refine ⟨by rw [u₂.other _ (by decide), u₁.gpr], by rw [u₂.gpr, u₁.other _ (by decide)]; rfl,
    fun r h0 h1 => by rw [u₂.other _ h1, u₁.other _ h0], by rw [u₂.mem, u₁.mem], by rw [u₂.rd, u₁.rd],
    by rw [u₂.wr, u₁.wr], by rw [u₂.sp, u₁.sp]⟩

/-- Before the call: two states, each from one that agrees with the other on `τ`. -/
def Mid (τ : T) (s₁ s₂ : State) : Prop := ∃ σ₁ σ₂, taint.Agree τ σ₁ σ₂ ∧ After σ₁ s₁ ∧ After σ₂ s₂

/-- What the call keeps. -/
def CallPost (s s' : State) : Prop :=
  s'.rd = s.rd ∧ s'.wr = s.wr ∧ s'.sp = s.sp ∧ ∀ r ∈ preserved, r ≠ .lr → s'.gpr r = s.gpr r

theorem keep_cases {r : Reg} (hr : r ∈ keepRegs) : r ∈ preserved ∧ r ≠ .lr ∧ r ≠ .r0 ∧ r ≠ .r1 := by
  simp only [keepRegs, RegSet.mem_ofList, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- The registers the permutation keeps, over the moves and the call. -/
theorem keep_gpr {σ u s : State} (ha : After σ u) (hc : CallPost u s) {r : Reg} (hr : r ∈ keepRegs) :
    s.gpr r = σ.gpr r := by
  obtain ⟨hp, hl, h0, h1⟩ := keep_cases hr
  rw [hc.2.2.2 r hp hl, ha.2.2.1 r h0 h1]

theorem wr_eq {σ u s : State} (ha : After σ u) (hc : CallPost u s) : s.wr = σ.wr := by
  rw [hc.2.1, ha.2.2.2.2.2.1]

theorem wf_post {τ : T} {σ u s : State} (hw : Wf τ σ) (ha : After σ u) (hc : CallPost u s) :
    Wf (permPost τ) s where
  lens h := by rw [wr_eq ha hc]; exact hw.lens h
  bases p hp := by
    simp only [permPost, List.mem_filter] at hp
    rw [keep_gpr ha hc hp.2, VG.Arm.Taint.region, wr_eq ha hc]
    exact hw.bases p hp.1
  args h := absurd h (Nat.lt_irrefl 0)
  argBases _ h := (List.not_mem_nil h).elim

section
variable {nm : String} {c : Prog isa}
  (hv : ∀ s, Proof.Sha3.Arm.permRegions.pre s →
    ∃ t s', Exec isa c s t s' ∧ abiPreserved s s' ∧ Proof.Sha3.Arm.permRegions.post s s')
  (hnf : c.noFrames = true)
include hv hnf

theorem call_wp {σ s : State} (hw : Wf permPre σ) (hs : After σ s) : WP isa (.call nm c) s (CallPost s) := by
  obtain ⟨h0, h1, -, -, -, hwr, -⟩ := hs
  obtain ⟨fS, fC, d₁, hc⟩ := perm_regions hw rfl
  have hc' : Covers [(⟨State.addr (σ.gpr .r4), 200⟩ : Region),
      (⟨State.addr (σ.gpr .r4 + BitVec.ofNat 32 200), 512⟩ : Region)] s.wr := by rw [hwr]; exact hc
  have c0 : s.callEntry.gpr .r0 = σ.gpr .r4 := (State.callEntry_gpr _ (by decide)).trans h0
  have c1 : s.callEntry.gpr .r1 = σ.gpr .r4 + BitVec.ofNat 32 200 := (State.callEntry_gpr _ (by decide)).trans h1
  refine WP.callCalls (k := Proof.Sha3.Arm.permRegions) hv (rd := []) ?_ ?_ hc' ?_ hnf
  · simp only [Proof.Sha3.Arm.permRegions, Proof.Sha3.permuteArm, State.withRegions_gpr, State.withRegions_rd,
      State.withRegions_wr, c0, c1]
    exact ⟨trivial, trivial, d₁, by omega_using [fS], fC⟩
  · intro a n h
    obtain ⟨r, hr, hc''⟩ := hc' a n (by simpa using h)
    exact ⟨r, List.mem_append_right _ hr, hc''⟩
  · intro s' hrd hwr' hsp _ hcs _ _
    exact ⟨hrd, hwr', hsp, hcs⟩

variable (hct : ConstantTime isa Proof.Sha3.Arm.permRegions.pre Proof.Sha3.Arm.permRegions.pub c)
include hct

omit hnf in
theorem call_rel {τ : T} (hle : taint.le permPre τ = true) :
    RelCT isa (Mid τ) (.call nm c) fun _ _ => True := by
  have h : ∀ x : BitVec 32, RelCT isa (fun s₁ s₂ => Mid τ s₁ s₂ ∧ s₁.gpr .r0 = x)
      (.call nm c) fun _ _ => True := fun x =>
    RelCT.call hv hct []
      [(⟨State.addr x, 200⟩ : Region), (⟨State.addr (x + BitVec.ofNat 32 200), 512⟩ : Region)] fun s₁ s₂ ⟨⟨σ₁, σ₂, ha, a₁, a₂⟩, hx⟩ => by
      have hp := taint.le_sound hle ha
      have e4 : σ₂.gpr .r4 = σ₁.gpr .r4 := (hp.rf.1 .r4 (by simp [permPre])).symm
      have x₁ : σ₁.gpr .r4 = x := by rw [← a₁.1, hx]
      have x₂ : σ₂.gpr .r4 = x := by rw [e4, x₁]
      obtain ⟨fS, fC, d₁, c₁⟩ := perm_regions hp.wf₁ x₁
      obtain ⟨-, -, -, c₂⟩ := perm_regions hp.wf₂ x₂
      have pre : ∀ s σ, After σ s → σ.gpr .r4 = x →
          Covers [(⟨State.addr x, 200⟩ : Region), (⟨State.addr (x + BitVec.ofNat 32 200), 512⟩ : Region)] σ.wr →
          Proof.Sha3.Arm.permRegions.pre (s.callEntry.withRegions []
            [(⟨State.addr x, 200⟩ : Region), (⟨State.addr (x + BitVec.ofNat 32 200), 512⟩ : Region)]) ∧
          (s.callEntry.gpr .r0 = x ∧ s.callEntry.gpr .r1 = x + BitVec.ofNat 32 200) ∧
          Covers ([] ++ [(⟨State.addr x, 200⟩ : Region), (⟨State.addr (x + BitVec.ofNat 32 200), 512⟩ : Region)])
            (s.rd ++ s.wr) ∧
          Covers [(⟨State.addr x, 200⟩ : Region), (⟨State.addr (x + BitVec.ofNat 32 200), 512⟩ : Region)] s.wr := by
        intro s σ a hσ hc
        have c0 : s.callEntry.gpr .r0 = x := by rw [State.callEntry_gpr _ (by decide), a.1, hσ]
        have c1 : s.callEntry.gpr .r1 = x + BitVec.ofNat 32 200 := by
          rw [State.callEntry_gpr _ (by decide), a.2.1, hσ]
        have hw : Covers [(⟨State.addr x, 200⟩ : Region), (⟨State.addr (x + BitVec.ofNat 32 200), 512⟩ : Region)] s.wr := by
          rw [a.2.2.2.2.2.1]; exact hc
        refine ⟨?_, ⟨c0, c1⟩, Covers.right (by simpa using hw), hw⟩
        simp only [Proof.Sha3.Arm.permRegions, Proof.Sha3.permuteArm, State.withRegions_gpr, State.withRegions_rd,
          State.withRegions_wr, c0, c1]
        exact ⟨trivial, trivial, d₁, by omega_using [fS], fC⟩
      obtain ⟨p₁, ⟨g₁, h₁⟩, cc₁, cw₁⟩ := pre s₁ σ₁ a₁ x₁ c₁
      obtain ⟨p₂, ⟨g₂, h₂⟩, cc₂, cw₂⟩ := pre s₂ σ₂ a₂ x₂ c₂
      exact ⟨p₁, p₂, ⟨by simp only [State.withRegions_gpr, g₁, g₂], by simp only [State.withRegions_gpr, h₁, h₂]⟩,
        cc₁, cw₁, cc₂, cw₂⟩
  exact (RelCT.exists_ h).mono (fun s₁ s₂ hm => ⟨s₁.gpr .r0, hm, rfl⟩) fun _ _ h => h

theorem perm_relG (τ : T) (hle : taint.le permPre τ = true) :
    RelCT isa (taint.Agree τ) (.seq (.block [mov .r0 .r4, .dp .add .r1 .r4 (.imm (BitVec.ofNat 32 oPs))]) (.call nm c))
      (taint.Agree (permPost τ)) := by
  refine RelCT.seq (R := Mid τ) ?_ ?_
  · have h₀ : RelCT isa (taint.Agree τ) (.block [mov .r0 .r4, .dp .add .r1 .r4 (.imm (BitVec.ofNat 32 oPs))])
        fun _ _ => True :=
      RelCT.taint (A := taint) (Taint.ofRegs []) (fun _ _ _ => Taint.agree_ofRegs (by simp)) (by taint_decide)
    have h₁ : RelCT isa (taint.Agree τ) (.block [mov .r0 .r4, .dp .add .r1 .r4 (.imm (BitVec.ofNat 32 oPs))])
        fun s₁' s₂' => True ∧ ∃ σ₁ σ₂, taint.Agree τ σ₁ σ₂ ∧ After σ₁ s₁' ∧ After σ₂ s₂' :=
      RelCT.wpDep h₀ fun s₁ s₂ _ => ⟨args_wp s₁, args_wp s₂⟩
    exact h₁.mono (fun _ _ h => h) fun _ _ h => h.2
  · refine ((call_rel hv hct hle).wpDep (F := CallPost) fun s₁ s₂ ⟨σ₁, σ₂, ha, a₁, a₂⟩ =>
      ⟨call_wp hv hnf (taint.le_sound hle ha).wf₁ a₁, call_wp hv hnf (taint.le_sound hle ha).wf₂ a₂⟩).mono (fun _ _ h => h) fun s₁ s₂ h => ?_
    obtain ⟨-, u₁, u₂, ⟨σ₁, σ₂, ha, a₁, a₂⟩, c₁, c₂⟩ := h
    exact {
      rf := ⟨fun r hr => by
          simp only [permPost, RegSet.mem_inter] at hr
          rw [keep_gpr a₁ c₁ hr.2, keep_gpr a₂ c₂ hr.2]; exact ha.rf.1 r hr.1,
        fun h => absurd h (by simp [permPost])⟩
      wr := fun h => by rw [wr_eq a₁ c₁, wr_eq a₂ c₂]; exact ha.wr h
      wf₁ := wf_post ha.wf₁ a₁ c₁
      wf₂ := wf_post ha.wf₂ a₂ c₂
      ok := fun _ h => (List.not_mem_nil h).elim
      slots := fun _ h => (List.not_mem_nil h).elim
      sp := fun h => absurd h (Nat.lt_irrefl 0)
      argMem := fun _ h => absurd h (Nat.not_lt_zero _) }

end

theorem perm_rel (τ : T) (hle : taint.le permPre τ = true) :
    RelCT isa (taint.Agree τ) perm (taint.Agree (permPost τ)) :=
  perm_relG Proof.Sha3.Arm.permute_hvR Proof.Sha3.Arm.permute_noFrames Proof.Sha3.Arm.permute_ctR τ hle

/-- The single-block permutation of a lane whose message is shorter than a
block, for outputs of `n` bytes. -/
def rateSum (n : Nat) : VG.Taint.RSum isa taint.T := ⟨permRate n, permPre, permPost⟩

theorem rate_rel {n : Nat} (hn : n = 16 ∨ n = 24 ∨ n = 32) (τ : T) (hle : taint.le permPre τ = true) :
    RelCT isa (taint.Agree τ) (permRate n) (taint.Agree (permPost τ)) := by
  have hk : n / 8 = 2 ∨ n / 8 = 3 ∨ n / 8 = 4 := by rcases hn with rfl | rfl | rfl <;> decide
  exact perm_relG (Proof.Sha3.Arm.rateOut_hvR hk) (Proof.Sha3.Arm.rateOut_noFrames hk)
    (Proof.Sha3.Arm.rateOut_ct hk) τ hle

/-- The permutation of a lane whose message was absorbed straight into the
interleaved state, for outputs of `n` bytes. -/
def outSum (n : Nat) : VG.Taint.RSum isa taint.T := ⟨permOut n, permPre, permPost⟩

theorem out_rel {n : Nat} (hn : n = 16 ∨ n = 24 ∨ n = 32) (τ : T) (hle : taint.le permPre τ = true) :
    RelCT isa (taint.Agree τ) (permOut n) (taint.Agree (permPost τ)) := by
  have hk : n / 8 = 2 ∨ n / 8 = 3 ∨ n / 8 = 4 := by rcases hn with rfl | rfl | rfl <;> decide
  exact perm_relG (Proof.Sha3.Arm.out_hvR hk) (Proof.Sha3.Arm.out_noFrames hk)
    (Proof.Sha3.Arm.out_ct hk) τ hle

/-- The summaries of `thash4 n`. -/
def sums (n : Nat) : List (VG.Taint.RSum isa taint.T) := [permSum, rateSum n, outSum n]

theorem sums_ok {n : Nat} (hn : n = 16 ∨ n = 24 ∨ n = 32) : VG.Taint.RAllOk taint (sums n) :=
  ⟨perm_rel, rate_rel hn, out_rel hn, trivial⟩

/-! ## The analysis -/

/-- The initial taint: the arguments are public, and `r4` is the base of
`work`, the second writable region, of 1024 bytes. -/
def τ₀ : T :=
  { regs := RegSet.ofList [.r0, .r1, .r2, .r3, .r4], flags := false, lens := [0, 1024], bases := [(.r4, 1)] }

theorem wf₀ {F : Thash4Fam} {n : Nat} {s : State} (hp : Thash4Pre F n s) : Wf τ₀ s where
  lens _ := by
    have h1 := hp.lanes_fit
    have h2 := hp.work_fit
    refine ⟨by simp [hp.wr, τ₀, workLen], by simpa [hp.wr] using hp.lanes_work, ?_⟩
    simp only [hp.wr, List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl) <;> simp only [addr_toNat'] <;> omega_using [h1, h2]
  bases p hp' := by
    simp only [τ₀, List.mem_singleton] at hp'; subst hp'
    simp [VG.Arm.Taint.region, hp.wr]
  args h := absurd h (Nat.lt_irrefl 0)
  argBases _ h := (List.not_mem_nil h).elim

theorem agree₀ {F : Thash4Fam} {n : Nat} {s₁ s₂ : State} (h₁ : Thash4Pre F n s₁) (h₂ : Thash4Pre F n s₂)
    (hpub : (thash4Contract F n).pub s₁ s₂) : taint.Agree τ₀ s₁ s₂ := by
  obtain ⟨p0, p1, p2, p3, p4, -⟩ := hpub
  refine ⟨⟨fun r hr => ?_, fun h => nomatch h⟩, fun _ => ?_, wf₀ h₁, wf₀ h₂,
    fun _ h => (List.not_mem_nil h).elim, fun _ h => (List.not_mem_nil h).elim,
    fun h => absurd h (Nat.lt_irrefl 0), fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
  · simp only [τ₀, RegSet.mem_ofList, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> with_reducible assumption
  · rw [h₁.wr, h₂.wr, p0, p1, p4]

/-- The check of `thash4 n` with the summary, from `τ₀`. -/
abbrev Checks (n : Nat) : Prop :=
  (taint.checkR (sums n) τ₀ (Impl.SlhDsa.Arm.Thash4.thash4 n)
      (Taint.hintROf taint (stubs n) 256 τ₀ (thash4' n))).isSome = true ∧
    Taint.fillR (sums n) (Impl.SlhDsa.Arm.Thash4.thash4 n) (Taint.hintROf taint (stubs n) 256 τ₀ (thash4' n)) =
      Impl.SlhDsa.Arm.Thash4.thash4 n

theorem checks16 : Checks 16 := ⟨by lit_decide, by kernel_rfl⟩
theorem checks24 : Checks 24 := ⟨by lit_decide, by kernel_rfl⟩
theorem checks32 : Checks 32 := ⟨by lit_decide, by kernel_rfl⟩

/-- `thash4` for outputs of `n` bytes is constant time: only the pointers,
`stride`, `len` and `count` affect its timing. -/
theorem ct (n : Nat) (hn : n = 16 ∨ n = 24 ∨ n = 32) :
    ConstantTime isa (thash4Contract shakeFam n).pre (thash4Contract shakeFam n).pub
      (Impl.SlhDsa.Arm.Thash4.thash4 n) := by
  have hc : Checks n := by rcases hn with rfl | rfl | rfl; exacts [checks16, checks24, checks32]
  exact RelCT.constantTime (RelCT.taintR (A := taint) (sums_ok hn) τ₀ (fun _ _ h => agree₀ h.1 h.2.1 h.2.2) hc.2 hc.1)

end VG.Proof.SlhDsa.Arm.Thash4
