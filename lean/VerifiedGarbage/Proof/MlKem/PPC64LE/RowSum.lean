module

public import VerifiedGarbage.Proof.MlKem.PPC64LE.Prf
public import VerifiedGarbage.Proof.MlKem.PPC64LE.Pair
import VerifiedGarbage.Proof.MlKem.PPC64LE.Loops
import VerifiedGarbage.Proof.MlKem.PPC64LE.HashTop
import VerifiedGarbage.Proof.MlKem.PPC64LE.Common
import VerifiedGarbage.Proof.MlKem.PPC64LE.Sample
import VerifiedGarbage.Proof.MlKem.PPC64LE.KCall
import VerifiedGarbage.Proof.Framework.PPC64LE.RegUpd
import VerifiedGarbage.Proof.Framework.PPC64LE.Exec
import VerifiedGarbage.Proof.Framework.PPC64LE.Step
import VerifiedGarbage.Proof.Framework.WriteBytes
import VerifiedGarbage.Proof.Framework.Offset
public import VerifiedGarbage.Proof.MlKem.PPC64LE.Calls
import VerifiedGarbage.Proof.MlKem.PPC64LE.SampleCT
import VerifiedGarbage.Proof.Framework.PPC64LE.RelCT
import VerifiedGarbage.Proof.Framework.TaintBatch
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Covers
import VerifiedGarbage.Proof.Framework.PPC64LE.Vector
meta import VerifiedGarbage.Proof.MlKem.PPC64LE.Calls
meta import VerifiedGarbage.Proof.MlKem.PPC64LE.KemLay
meta import VerifiedGarbage.Proof.MlKem.PPC64LE.HashTop
meta import VerifiedGarbage.Proof.MlKem.PPC64LE.SampleCT
meta import VerifiedGarbage.Proof.Framework.PPC64LE.RelCT
meta import VerifiedGarbage.Proof.Framework.PPC64LE.Step
meta import VerifiedGarbage.Proof.Framework.TaintBatch
meta import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.Framework.Covers
meta import VerifiedGarbage.Proof.Framework.PPC64LE.Vector
public import VerifiedGarbage.Impl.MlKem.PPC64LE.Top

/-! ### `MlKem.PPC64LE.CallsCT`, which the modules that import this one used -/

section

/-!
# ML-KEM on PPC64LE: calling the primitives in constant time

As on 32-bit ARM (`Proof/MlKem/Arm/CallsCT.lean`). The taint analysis proves
the primitives constant time from any state whose stack pointer and argument
registers are public (`addT`, …), so two runs that call one with the same
arguments leak the same trace (`RelCT.callT`), whatever else holds of them.
`vg_mlkem_sample_ntt` leaks its seed, so two runs that call it must also have
the same seed (`sample_ct`).
-/

@[expose] public section

namespace VG.Proof.MlKem.PPC64LE

open VG VG.PPC64LE VG.Impl.MlKem.PPC64LE
open VG.Spec.MlKem
open VG.Spec.Sha3 (bytesAt)

/-- A call of code that is constant time from any state with public `pub`. -/
theorem RelCT.callT {n : String} {c : Prog isa} {pub : State → State → Prop}
    (hct : ConstantTime isa (fun _ => True) pub c) {P : State → State → Prop}
    (hP : ∀ s₁ s₂, P s₁ s₂ → pub s₁.callEntry s₂.callEntry) :
    RelCT isa P (.call n c) fun _ _ => True := by
  intro s₁ s₂ t₁ t₂ s₁' s₂' hp e₁ e₂
  cases e₁ with
  | call h₁ b₁ r₁ =>
    cases e₂ with
    | call h₂ b₂ r₂ =>
      rw [call_callEntry, Option.some.injEq] at h₁ h₂
      subst h₁ h₂
      have ht := hct _ _ _ _ _ _ trivial trivial (hP _ _ hp) b₁ b₂
      exact ⟨by simp only [ht], trivial⟩

/-- Taint analysis of any code (not only a block). -/
theorem taint_prog {P : State → State → Prop} {c : Prog isa} (rs : List Reg)
    (hsp : ∀ a b, P a b → a.sp = b.sp) (hP : ∀ a b, P a b → ∀ r ∈ rs, a.gpr r = b.gpr r)
    {hc : VG.Taint.Hint VG.PPC64LE.taint.T}
    (h : (VG.PPC64LE.taint.check (Taint.ofRegs rs) c hc).isSome = true) :
    RelCT isa P c fun _ _ => True :=
  RelCT.taint (A := VG.PPC64LE.taint) (Taint.ofRegs rs)
    (fun a b hab => ⟨hsp a b hab, fun r hr => hP a b hab r (Taint.mem_ofRegs.mp hr)⟩) h

/-- `c` is constant time from any two states that agree on the stack pointer
and the registers `rs`, by the taint analysis. -/
def RegsCT (rs : List Reg) (c : Prog isa) : Prop :=
  ∃ hc : VG.Taint.Hint VG.PPC64LE.taint.T, (VG.PPC64LE.taint.check (Taint.ofRegs rs) c hc).isSome = true

theorem RegsCT.relct {rs : List Reg} {c : Prog isa} (h : RegsCT rs c) {P : State → State → Prop}
    (hsp : ∀ a b, P a b → a.sp = b.sp) (hP : ∀ a b, P a b → ∀ r ∈ rs, a.gpr r = b.gpr r) :
    RelCT isa P c fun _ _ => True :=
  h.elim fun _ h => taint_prog rs hsp hP h

/-- A contract with no precondition, whose public data is the stack pointer
and the registers `rs`. -/
def kT (rs : List Reg) : Contract isa := mkK (fun _ => True) (fun _ _ => True) (regsEq rs)

theorem addT : ConstantTime isa (fun _ => True) (regsEq [.r3, .r4]) Impl.MlKem.PPC64LE.add :=
  VG.Taint.constantTime (A := vectorTaint) (Taint.ofRegs [.r3, .r4])
    (fun _ _ _ _ hp => ⟨hp.1, fun r hr => hp.2 r (Taint.mem_ofRegs.mp hr)⟩) (by taint_decide)

theorem subT : ConstantTime isa (fun _ => True) (regsEq [.r3, .r4]) Impl.MlKem.PPC64LE.sub :=
  VG.Taint.constantTime (A := vectorTaint) (Taint.ofRegs [.r3, .r4])
    (fun _ _ _ _ hp => ⟨hp.1, fun r hr => hp.2 r (Taint.mem_ofRegs.mp hr)⟩) (by taint_decide)

theorem mulT : ConstantTime isa (fun _ => True) (regsEq [.r3, .r4, .r5, .r6]) Impl.MlKem.PPC64LE.multiplyAddNTTs :=
  VG.Taint.constantTime (A := vectorTaint) (Taint.ofRegs [.r3, .r4, .r5, .r6])
    (fun _ _ _ _ hp => ⟨hp.1, fun r hr => hp.2 r (Taint.mem_ofRegs.mp hr)⟩) (by taint_decide)

/-- The vector code, by the analysis that follows vector registers. -/
theorem nttT : ConstantTime isa (fun _ => True) (regsEq [.r3, .r4]) Impl.MlKem.PPC64LE.ntt :=
  VG.Taint.constantTime (A := vectorTaint) (Taint.ofRegs [.r3, .r4])
    (fun _ _ _ _ hp => ⟨hp.1, fun r hr => hp.2 r (Taint.mem_ofRegs.mp hr)⟩) (by taint_decide)

theorem nttInvT : ConstantTime isa (fun _ => True) (regsEq [.r3, .r4]) Impl.MlKem.PPC64LE.nttInv :=
  VG.Taint.constantTime (A := vectorTaint) (Taint.ofRegs [.r3, .r4])
    (fun _ _ _ _ hp => ⟨hp.1, fun r hr => hp.2 r (Taint.mem_ofRegs.mp hr)⟩) (by taint_decide)

theorem cbd2T : ConstantTime isa (fun _ => True) (regsEq [.r3, .r4]) Impl.MlKem.PPC64LE.cbd2 :=
  VG.Taint.constantTime (A := vectorTaint) (Taint.ofRegs [.r3, .r4])
    (fun _ _ _ _ hp => ⟨hp.1, fun r hr => hp.2 r (Taint.mem_ofRegs.mp hr)⟩) (by taint_decide)

theorem encode12T : ConstantTime isa (fun _ => True) (regsEq [.r3, .r4]) Impl.MlKem.PPC64LE.encode12 :=
  VG.Taint.constantTime (A := vectorTaint) (Taint.ofRegs [.r3, .r4])
    (fun _ _ _ _ hp => ⟨hp.1, fun r hr => hp.2 r (Taint.mem_ofRegs.mp hr)⟩) (by taint_decide)

theorem decode12T : ConstantTime isa (fun _ => True) (regsEq [.r3, .r4]) Impl.MlKem.PPC64LE.decode12 :=
  VG.Taint.constantTime (A := vectorTaint) (Taint.ofRegs [.r3, .r4])
    (fun _ _ _ _ hp => ⟨hp.1, fun r hr => hp.2 r (Taint.mem_ofRegs.mp hr)⟩) (by taint_decide)

theorem compressT :
    ConstantTime isa (fun _ => True) (regsEq [.r3, .r4, .r5, .r6]) Impl.MlKem.PPC64LE.compressEncode := by
  refine RelCT.constantTime (Q := fun _ _ => True)
    (RelCT.seq (CompressEncode.zext_rel.mono (fun s₁ s₂ ⟨_, _, hsp, hr⟩ => ?_) fun _ _ h => h)
      (RelCT.taint (A := taint) (Taint.ofRegs [.r3, .r4, .r5, .r6])
        (fun _ _ ⟨hsp, hr⟩ => ⟨hsp, fun r h => hr r (Taint.mem_ofRegs.mp h)⟩) (by taint_decide)))
  refine ⟨hsp, fun r hm => hr r (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; rcases hm with rfl | rfl | rfl <;> simp),
    by rw [hr .r4 (by simp)]⟩

theorem decompressT :
    ConstantTime isa (fun _ => True) (regsEq [.r3, .r4, .r5, .r6]) Impl.MlKem.PPC64LE.decodeDecompress := by
  refine RelCT.constantTime (Q := fun _ _ => True)
    (RelCT.seq (DecodeDecompress.zext_rel.mono (fun s₁ s₂ ⟨_, _, hsp, hr⟩ => ?_) fun _ _ h => h)
      (RelCT.taint (A := taint) (Taint.ofRegs [.r3, .r4, .r5, .r6])
        (fun _ _ ⟨hsp, hr⟩ => ⟨hsp, fun r h => hr r (Taint.mem_ofRegs.mp h)⟩) (by taint_decide)))
  refine ⟨hsp, fun r hm => hr r (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; rcases hm with rfl | rfl | rfl <;> simp),
    by rw [hr .r5 (by simp)]⟩

/-- Two runs that call a primitive with the same stack pointer and registers `rs`. -/
theorem callEq {rs : List Reg} (hl : ∀ r ∈ rs, r ∉ linkRegs) {a b : State} (hsp : a.sp = b.sp)
    (h : ∀ r ∈ rs, a.gpr r = b.gpr r) : regsEq rs a.callEntry b.callEntry :=
  ⟨by rw [State.callEntry_sp, State.callEntry_sp, hsp], fun r hr => by
    rw [State.callEntry_gpr _ (hl r hr), State.callEntry_gpr _ (hl r hr), h r hr]⟩

theorem regs2 {P : State → State → Prop}
    (hP : ∀ a b, P a b → a.sp = b.sp ∧ a.gpr .r3 = b.gpr .r3 ∧ a.gpr .r4 = b.gpr .r4) :
    ∀ a b, P a b → regsEq [.r3, .r4] a.callEntry b.callEntry := fun a b h =>
  callEq (by decide) (hP a b h).1 fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact (hP a b h).2.1
    · exact (hP a b h).2.2

theorem regs4 {P : State → State → Prop}
    (hP : ∀ a b, P a b → a.sp = b.sp ∧ a.gpr .r3 = b.gpr .r3 ∧ a.gpr .r4 = b.gpr .r4 ∧ a.gpr .r5 = b.gpr .r5 ∧
      a.gpr .r6 = b.gpr .r6) :
    ∀ a b, P a b → regsEq [.r3, .r4, .r5, .r6] a.callEntry b.callEntry := fun a b h =>
  callEq (by decide) (hP a b h).1 fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact (hP a b h).2.1
    · exact (hP a b h).2.2.1
    · exact (hP a b h).2.2.2.1
    · exact (hP a b h).2.2.2.2

/-! ## `vg_mlkem_sample_ntt` -/

theorem kSample_ct : ConstantTime isa kSample.pre kSample.pub Impl.MlKem.PPC64LE.sampleNTT :=
  fun s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ ⟨⟨hsp, hr⟩, hb⟩ e₁ e₂ =>
    (Sample.all_ct ⟨h₁, h₂, hsp, hr .r3 (by simp), hr .r4 (by simp), hr .r5 (by simp), hb⟩
      s₁ s₂ t₁ t₂ s₁' s₂' ⟨rfl, rfl⟩ e₁ e₂).1

theorem Ctx.sp_eq {L : Lay} {a b : State} (ha : Ctx L a) (hb : Ctx L b) : a.sp = b.sp := by
  have e := ha.sp.symm.trans hb.sp
  have := BitVec.sub_add_cancel a.sp (BitVec.ofNat 64 48)
  rw [e, BitVec.sub_add_cancel] at this
  exact this.symm

/-- What `vg_mlkem_sample_ntt` needs, as `sampleL` builds it. -/
theorem sample_view {L : Lay} {s : State} (hc : Ctx L s) {i o j o' k o'' : Nat}
    (g3 : s.gpr .r3 = L.A i o) (g4 : s.gpr .r4 = L.A j o') (g5 : s.gpr .r5 = L.A k o'')
    (s_ij : sepB L.sizes (i, o, 34) (j, o', 1024) = true) (s_ik : sepB L.sizes (i, o, 34) (k, o'', 2048) = true)
    (s_jk : sepB L.sizes (j, o', 1024) (k, o'', 2048) = true) (s_i1 : sepB L.sizes (i, o, 34) (1, 0, 48) = true)
    (s_j1 : sepB L.sizes (j, o', 1024) (1, 0, 48) = true) (s_k1 : sepB L.sizes (k, o'', 2048) (1, 0, 48) = true)
    (wi : L.buf i ∈ s.rd ++ s.wr) (wj : L.buf j ∈ s.wr) (wk : L.buf k ∈ s.wr) :
    Sample.Pre (view s [⟨L.A i o, 34⟩] [polyRegion (L.A j o'), ⟨L.A k o'', 2048⟩]) ∧
      Covers ([⟨L.A i o, 34⟩] ++ [polyRegion (L.A j o'), ⟨L.A k o'', 2048⟩]) (s.rd ++ s.wr) ∧
      Covers [polyRegion (L.A j o'), ⟨L.A k o'', 2048⟩] s.wr ∧
      Sample.B (view s [⟨L.A i o, 34⟩] [polyRegion (L.A j o'), ⟨L.A k o'', 2048⟩]) = bytesAt s.mem (L.A i o) 34 := by
  have hL := hc.ok
  let V := view s [⟨L.A i o, 34⟩] [polyRegion (L.A j o'), ⟨L.A k o'', 2048⟩]
  have eS : Sample.SEED V = L.A i o := by simp only [V, Sample.SEED, view_r3, g3]
  have eA : Sample.A V = L.A j o' := by simp only [V, Sample.A, view_r4, g4]
  have eC : Sample.S V = L.A k o'' := by simp only [V, Sample.S, view_r5, g5]
  have eb : Sample.STK V = L.R 1 0 48 := hc.bel
  have cw : Covers [polyRegion (L.A j o'), ⟨L.A k o'', 2048⟩] s.wr :=
    covers_cons' (Lay.covers wj (sepB_bounds s_jk).2) (covers_cons' (Lay.covers wk (sepB_bounds (sepB_symm s_ik)).2)
      covers_nil')
  have hpre : Sample.Pre V := by
    refine ⟨hc.sp48, by simp only [V, eS, State.withRegions_rd], by simp only [V, eA, eC, State.withRegions_wr],
      by rw [eS, eA]; exact Lay.disj hL s_ij, by rw [eS, eC]; exact Lay.disj hL s_ik,
      by rw [eA, eC]; exact Lay.disj hL s_jk, by rw [eb, eS]; exact Lay.disj hL (sepB_symm s_i1),
      by rw [eb, eA]; exact Lay.disj hL (sepB_symm s_j1), by rw [eb, eC]; exact Lay.disj hL (sepB_symm s_k1),
      by rw [eS]; exact Lay.fitB hL (sepB_bounds s_ij) (by decide),
      by rw [eA]; exact Lay.fitB hL (sepB_bounds s_jk) (by decide),
      by rw [eC]; exact Lay.fitB hL (sepB_bounds (sepB_symm s_ik)) (by decide)⟩
  refine ⟨hpre, covers_append (Lay.covers wi (sepB_bounds s_ij).2) (covers_wr cw), cw, ?_⟩
  show bytesAt s.mem (Sample.SEED V) 34 = _
  rw [eS]

/-- Two runs that call `vg_mlkem_sample_ntt` on the same pointers and seed. -/
theorem sample_ct {L : Lay} {i o j o' k o'' : Nat} {P : State → State → Prop}
    (hP : ∀ a b, P a b → Ctx L a ∧ Ctx L b ∧
      a.gpr .r3 = L.A i o ∧ a.gpr .r4 = L.A j o' ∧ a.gpr .r5 = L.A k o'' ∧
      b.gpr .r3 = L.A i o ∧ b.gpr .r4 = L.A j o' ∧ b.gpr .r5 = L.A k o'' ∧
      bytesAt a.mem (L.A i o) 34 = bytesAt b.mem (L.A i o) 34 ∧
      L.buf i ∈ a.rd ++ a.wr ∧ L.buf j ∈ a.wr ∧ L.buf k ∈ a.wr ∧
      L.buf i ∈ b.rd ++ b.wr ∧ L.buf j ∈ b.wr ∧ L.buf k ∈ b.wr)
    (s_ij : sepB L.sizes (i, o, 34) (j, o', 1024) = true) (s_ik : sepB L.sizes (i, o, 34) (k, o'', 2048) = true)
    (s_jk : sepB L.sizes (j, o', 1024) (k, o'', 2048) = true) (s_i1 : sepB L.sizes (i, o, 34) (1, 0, 48) = true)
    (s_j1 : sepB L.sizes (j, o', 1024) (1, 0, 48) = true) (s_k1 : sepB L.sizes (k, o'', 2048) (1, 0, 48) = true) :
    RelCT isa P callSample fun _ _ => True :=
  RelCT.call kSample_ok kSample_ct [⟨L.A i o, 34⟩] [polyRegion (L.A j o'), ⟨L.A k o'', 2048⟩] fun a b hab => by
    obtain ⟨ca, cb, a3, a4, a5, b3, b4, b5, eb, wia, wja, wka, wib, wjb, wkb⟩ := hP a b hab
    obtain ⟨pa, c1a, c2a, ba⟩ := sample_view ca a3 a4 a5 s_ij s_ik s_jk s_i1 s_j1 s_k1 wia wja wka
    obtain ⟨pb, c1b, c2b, bb⟩ := sample_view cb b3 b4 b5 s_ij s_ik s_jk s_i1 s_j1 s_k1 wib wjb wkb
    refine ⟨pa, pb, ⟨⟨by simp only [State.withRegions_sp, State.callEntry_sp]; exact Ctx.sp_eq ca cb,
      fun r hr => ?_⟩, by rw [ba, bb, eb]⟩, c1a, c2a, c1b, c2b⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · rw [view_r3, view_r3, a3, b3]
    · rw [view_r4, view_r4, a4, b4]
    · rw [view_r5, view_r5, a5, b5]

/-! ## Loops counted by a register -/

/-- A loop whose body runs `N` times, related in two runs by invariants at
the same iteration. -/
theorem relct_loop_nz {body : Prog isa} {r : Reg} {I₁ I₂ : Nat → State → Prop} {N : Nat} (hN : 0 < N)
    (hstep : ∀ i < N, RelCT isa (fun a b => I₁ i a ∧ I₂ i b) body fun a b =>
      (I₁ (i + 1) a ∧ (a.gpr r != 0) = decide (i + 1 ≠ N)) ∧ (I₂ (i + 1) b ∧ (b.gpr r != 0) = decide (i + 1 ≠ N))) :
    RelCT isa (fun a b => I₁ 0 a ∧ I₂ 0 b) (.loop body (.nonzero .d r)) fun a b => I₁ N a ∧ I₂ N b := by
  refine RelCT.mono (RelCT.loop (M := isa) (body := body) (c := .nonzero .d r)
    (Q := fun a b => I₁ N a ∧ I₂ N b)
    (fun n a b => ∃ t, t < N ∧ n = N - t ∧ I₁ t a ∧ I₂ t b) (fun n => ?_) N) ?_ (fun _ _ h => h)
  · refine RelCT.mono (P := fun a b => ∃ t, t < N ∧ n = N - t ∧ I₁ t a ∧ I₂ t b)
      (RelCT.exists_ fun t => ?_) (fun _ _ hab => hab) (fun _ _ h => h)
    by_cases ht : t < N
    · by_cases hn : n = N - t
      · refine RelCT.mono (P := fun a b => I₁ t a ∧ I₂ t b) (hstep t ht) (fun _ _ hab => hab.2.2)
          fun a b ⟨⟨i₁, z₁⟩, ⟨i₂, z₂⟩⟩ => ⟨?_, fun e => ?_, fun e => ?_⟩
        · rw [eval_nonzero, eval_nonzero, z₁, z₂]
        · have : t + 1 = N := by
            rw [eval_nonzero, z₁, Option.some.injEq] at e; simpa using e
          rw [this] at i₁ i₂; exact ⟨i₁, i₂⟩
        · have : t + 1 ≠ N := by
            rw [eval_nonzero, z₁, Option.some.injEq] at e; simpa using e
          exact ⟨N - (t + 1), by omega_using [ht, hn], t + 1, by omega_using [ht, this], rfl, i₁, i₂⟩
      · exact RelCT.of_false fun _ _ hab => hn hab.2.1
    · exact RelCT.of_false fun _ _ hab => ht hab.1
  · exact fun a b hab => ⟨0, hN, rfl, hab⟩

/-! ## What each parameter set checks by evaluation -/

/-- What each parameter set proves of its code by evaluation: the contracts of
its primitives that compress to `d_u` and `d_v` bits (and decompress from
them), as calls on regions of a layout (as `compressL` and `decompressL`),
and their constant time. -/
structure _root_.VG.Impl.MlKem.PPC64LE.KemLay.CallsOk (K : KemLay) : Prop where
  cu : ∀ {L : Lay} {s : State}, L.Ok → ∀ {i o j o' d : Nat}, s.gpr .r3 = L.A i o →
    s.gpr .r4 = BitVec.ofNat 64 d → s.gpr .r5 = L.A j o' → s.gpr .r6 = BitVec.ofNat 64 (32 * d) →
    d = K.du ∨ d = K.dv → sepB L.sizes (i, o, 1024) (j, o', 32 * d) = true → L.buf i ∈ s.rd ++ s.wr →
    L.buf j ∈ s.wr → ∀ {f : Poly}, PolyIs s.mem (L.A i o) f → ∀ {Q : State → Prop},
    (∀ s', Kept (L.RL [(j, o', 32 * d)]) s s' → bytesAt s'.mem (L.A j o') (32 * d) = compressEncode d f → Q s') →
    WP isa K.callCU s Q
  du : ∀ {L : Lay} {s : State}, L.Ok → ∀ {i o j o' d : Nat}, s.gpr .r3 = L.A i o →
    s.gpr .r4 = BitVec.ofNat 64 (32 * d) → s.gpr .r5 = BitVec.ofNat 64 d → s.gpr .r6 = L.A j o' →
    d = K.du ∨ d = K.dv → sepB L.sizes (i, o, 32 * d) (j, o', 1024) = true → L.buf i ∈ s.rd ++ s.wr →
    L.buf j ∈ s.wr → ∀ {Q : State → Prop},
    (∀ s', Kept (L.RL [(j, o', 1024)]) s s' →
      PolyIs s'.mem (L.A j o') (decodeDecompress d (bytesAt s.mem (L.A i o) (32 * d))) → Q s') →
    WP isa K.callDU s Q
  cuT : ConstantTime isa (fun _ => True) (regsEq [.r3, .r4, .r5, .r6]) K.compress
  duT : ConstantTime isa (fun _ => True) (regsEq [.r3, .r4, .r5, .r6]) K.decompress
  seedT : ∀ t, RegsCT [.r31]
    (.block (seedBytes t ++ [.addi .r3 .r31 oSeed, .addi .r4 .r31 K.oAhat, .addi .r5 .r31 K.oSample]))
  zeroT : RegsCT [.r31] (zeroPoly K.oAcc)
  kgSetupT : RegsCT [.r3, .r4, .r5, .r6] (.block K.kgSetup)
  rhoT : RegsCT [.r29, .r31] (copyD .r31 oSeed .r29 (384 * K.k) 32)
  ekT : RegsCT [.r28, .r29] (copyD .r29 0 .r28 (384 * K.k) K.ekLen)
  zT : RegsCT [.r28, .r30] (copyD .r30 32 .r28 (768 * K.k + 64) 32)
  encSeedT : RegsCT [.r30, .r31] (copyD .r30 (384 * K.k) .r31 oSeed 32)
  ctT : RegsCT [.r28, .r31] (copyD .r28 0 .r31 oCin K.ctLen)
  cmpT : RegsCT [.r28, .r31] K.compare

theorem kl768_calls : kl768.CallsOk :=
  ⟨fun hL _ _ _ _ _ g3 g4 g5 g6 hd => compressL hL g3 g4 g5 g6 (by rcases hd with rfl | rfl <;> decide),
    fun hL _ _ _ _ _ g3 g4 g5 g6 hd => decompressL hL g3 g4 g5 g6 (by rcases hd with rfl | rfl <;> decide),
    compressT, decompressT, fun t => by cases t <;> exact ⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩,
    ⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩,
    ⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩⟩

end VG.Proof.MlKem.PPC64LE

end

end

/-!
# ML-KEM on PPC64LE: a row of `Â ∘ v̂`

As on 32-bit ARM (`Proof/MlKem/Arm/RowSum.lean`). `K.rowSum transpose` sums,
in polynomial `3k + 2`, the products of the entries `j < k` (in `r25`) of row
`i` (in `r26`) of `Â` (or of `Â^⊺`, `transpose`) with polynomials `k + j`,
sampling each entry into polynomial `3k + 4` from the seed `ρ ‖ j ‖ i`
(`ρ ‖ i ‖ j`) at 1248. If a `SampleNTT` does not finish, the product uses
polynomial `k + j` in its place (`effA`), and the flag in `r24` becomes 0
(`rowSum_ok`). The sum is `KPke.dotK` (`rowAcc_eq`). `K.dot` sums the
products of polynomials `j` and `k + j` (`dot_ok`).
-/

@[expose] public section

namespace VG.Proof.MlKem.PPC64LE

open VG VG.PPC64LE VG.Impl.MlKem.PPC64LE
open VG.Spec.MlKem
open VG.Spec.Sha3 (bytesAt)

/-! ## The algorithm -/

/-- The seed of entry `j` of row `i`: that of `Â[i, j]`, or of `Â[j, i]`. -/
def rowSeed (transpose : Bool) (ρ : List Byte) (i j : Nat) : List Byte :=
  if transpose then VG.Proof.MlKem.matSeed ρ j i else VG.Proof.MlKem.matSeed ρ i j

/-- The entry the product uses: the sampled one, or `v` if `SampleNTT` does not finish. -/
def effA (transpose : Bool) (ρ : List Byte) (i j : Nat) (v : Poly) : Poly :=
  (sampleNTT 280 (rowSeed transpose ρ i j)).getD v

/-- The sum of the first `j` products. -/
def rowAcc (a v : Nat → Poly) : Nat → Poly
  | 0 => zero
  | j + 1 => add (rowAcc a v j) (multiplyNTTs (a j) (v j))

/-- Whether the first `j` entries' `SampleNTT`s finished. -/
def okRow (transpose : Bool) (ρ : List Byte) (i j : Nat) : Bool :=
  (List.range j).all fun j' => (sampleNTT 280 (rowSeed transpose ρ i j')).isSome

theorem okRow_succ (transpose : Bool) (ρ : List Byte) (i j : Nat) :
    okRow transpose ρ i (j + 1) = (okRow transpose ρ i j && (sampleNTT 280 (rowSeed transpose ρ i j)).isSome) := by
  simp only [okRow, List.range_succ, List.all_append, List.all_cons, List.all_nil, Bool.and_true]

theorem rowAcc_eq (a v : Nat → Poly) : ∀ k, rowAcc a v k = VG.Proof.MlKem.KPke.dotK a v k
  | 0 => rfl
  | k + 1 => by
    rw [rowAcc, rowAcc_eq a v k]
    exact (VG.Proof.MlKem.KPke.foldK_succ VG.Proof.MlKem.zero_add_poly _ k).symm

/-! ## The blocks -/

section
variable {K : KemLay} (hK : K.WF)
include hK

theorem oAcc_lt : K.oAcc < 32768 := by offs
theorem oAhat_lt : K.oAhat < 32768 := by offs
theorem oSample_lt : K.oSample < 32768 := by offs
theorem oNtt_lt : K.oNtt < 32768 := by offs
theorem oPolyK_lt : oPoly K.k < 32768 := by offs

end

section
variable {K : KemLay} {s : State} {P : BitVec 64} {i j : Nat}

theorem seedArgs_ok (hK : K.WF) (transpose : Bool) (h31 : s.gpr .r31 = P) (h26 : s.gpr .r26 = BitVec.ofNat 64 i)
    (h25 : s.gpr .r25 = BitVec.ofNat 64 j) (hi : i < 256) (hj : j < 256)
    (w1 : InRegions s.wr (P + BitVec.ofNat 64 (oSeed + 32)) 1)
    (w2 : InRegions s.wr (P + BitVec.ofNat 64 (oSeed + 33)) 1) :
    WP isa (.block (seedBytes transpose ++ ([.addi .r3 .r31 oSeed, .addi .r4 .r31 K.oAhat,
      .addi .r5 .r31 K.oSample] : List Instr)))
      s fun s' => (∀ r ∈ preserved, s'.gpr r = s.gpr r) ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧ s'.sp = s.sp ∧
        s'.mem = (s.mem.writeW (P + BitVec.ofNat 64 (oSeed + 32)) (BitVec.ofNat 8 (if transpose then i else j))).writeW
          (P + BitVec.ofNat 64 (oSeed + 33)) (BitVec.ofNat 8 (if transpose then j else i)) ∧
        s'.gpr .r3 = P + BitVec.ofNat 64 oSeed ∧ s'.gpr .r4 = P + BitVec.ofNat 64 K.oAhat ∧
        s'.gpr .r5 = P + BitVec.ofNat 64 K.oSample := by
  have e1 : oSeed < 32768 := by decide
  have e2 : K.oAhat < 32768 := oAhat_lt hK
  have e3 : K.oSample < 32768 := oSample_lt hK
  have o1 : oSeed + 32 < 2 ^ 15 := by decide
  have o2 : oSeed + 33 < 2 ^ 15 := by decide
  have si := setWidth8_ofNat (N := i) (by omega_using [hi])
  have sj := setWidth8_ofNat (N := j) (by omega_using [hj])
  cases transpose <;>
  · prun [seedBytes, exec_stb, List.cons_append, List.nil_append, Bool.false_eq_true, ite_true, ite_false, e1, e2, e3,
      o1, o2, h31, h25, h26, w1, w2, si, sj]
    and_intros <;> first | exact trivial | rfl | pres_tac

theorem flag_ok {b c : Bool} (h3 : s.gpr .r3 = if c then 1 else 0) (h24 : s.gpr .r24 = if b then 1 else 0) :
    WP isa (.block [.logic .and .r24 .r24 .r3]) s fun s' =>
      KeptX [.r24] [] s s' ∧ s'.gpr .r24 = (if b && c then 1 else 0) ∧ s'.gpr .r3 = s.gpr .r3 ∧ s'.mem = s.mem := by
  prun [h3, h24]
  refine ⟨⟨fun r _ hx => ?_, rfl, rfl, rfl, Frame.refl _ _⟩, ?_, trivial⟩
  · exact RegUpd.gpr_write_of_ne _ _ fun e => hx (by rw [e]; exact List.mem_singleton_self _)
  · cases b <;> cases c <;> rfl

theorem selT_ok (hK : K.WF) (h31 : s.gpr .r31 = P) (h25 : s.gpr .r25 = BitVec.ofNat 64 j) :
    WP isa (.block (slotAt .r4 .r25 (oPoly K.k))) s fun s' =>
      Only s s' ∧ s'.gpr .r4 = P + BitVec.ofNat 64 j <<< 10 + BitVec.ofNat 64 (oPoly K.k) := by
  have e1 : oPoly K.k < 32768 := oPolyK_lt hK
  prun [slotAt, e1, h31, h25]
  exact ⟨Only.of_writes rfl rfl rfl rfl (by pres_tac), trivial⟩

theorem selF_ok {oa : Nat} (e1 : oa < 32768) (h31 : s.gpr .r31 = P) :
    WP isa (.block [.addi .r4 .r31 oa]) s fun s' => Only s s' ∧ s'.gpr .r4 = P + BitVec.ofNat 64 oa := by
  prun [e1, h31]
  exact ⟨Only.of_writes rfl rfl rfl rfl (by pres_tac), trivial⟩

theorem mulArgs_ok (hK : K.WF) (h31 : s.gpr .r31 = P) (h25 : s.gpr .r25 = BitVec.ofNat 64 j) :
    WP isa (.block (.addi .r3 .r31 K.oAcc :: slotAt .r5 .r25 (oPoly K.k) ++
      ([.addi .r6 .r31 K.oNtt] : List Instr))) s fun s' =>
      Only s s' ∧ s'.gpr .r3 = P + BitVec.ofNat 64 K.oAcc ∧ s'.gpr .r4 = s.gpr .r4 ∧
      s'.gpr .r5 = P + BitVec.ofNat 64 j <<< 10 + BitVec.ofNat 64 (oPoly K.k) ∧
      s'.gpr .r6 = P + BitVec.ofNat 64 K.oNtt := by
  have e1 : K.oAcc < 32768 := oAcc_lt hK
  have e2 : oPoly K.k < 32768 := oPolyK_lt hK
  have e3 : K.oNtt < 32768 := oNtt_lt hK
  prun [slotAt, List.cons_append, List.nil_append, e1, e2, e3, h31, h25]
  exact ⟨Only.of_writes rfl rfl rfl rfl (by pres_tac), trivial⟩

theorem accArgs_ok {o o' : Nat} (h31 : s.gpr .r31 = P) (he : o < 32768) (he' : o' < 32768) :
    WP isa (.block [.addi .r3 .r31 o, .addi .r4 .r31 o']) s fun s' =>
      Only s s' ∧ s'.gpr .r3 = P + BitVec.ofNat 64 o ∧ s'.gpr .r4 = P + BitVec.ofNat 64 o' := by
  prun [he, he', h31]
  exact ⟨Only.of_writes rfl rfl rfl rfl (by pres_tac), trivial⟩

end

/-! ## The loop -/

/-- What a row needs of the state it starts from. -/
structure RowPre (K : KemLay) (L : Lay) (ρ : List Byte) (v : Nat → Poly) (i : Nat) (fl : Bool) (s : State) : Prop where
  wf : K.WF
  ctx : Ctx L s
  ik : i < K.k
  r26 : s.gpr .r26 = BitVec.ofNat 64 i
  r24 : s.gpr .r24 = if fl then 1 else 0
  rho : bytesAt s.mem (L.A 0 oSeed) 32 = ρ
  vec : ∀ j < K.k, PolyIs s.mem (L.A 0 (oPoly (K.k + j))) (v j)

/-- What a row changes: the indices of the seed and the flag, polynomials
`3k + 2` to `3k + 4`, the working space of the callees, the second entry of
a pair and the working space of `vg_mlkem_sample_ntt_x2`, and the stack. -/
abbrev rowW (K : KemLay) : List (Nat × Nat × Nat) :=
  [(0, 1280, 16), (0, K.oAcc, 3072), (0, K.oSample, 3072), (0, oA1, 5776), (1, 0, 48)]

/-- After the first `j` entries of the row. -/
structure RowInv (K : KemLay) (L : Lay) (transpose : Bool) (ρ : List Byte) (v : Nat → Poly) (i : Nat) (fl : Bool)
    (s₀ : State) (j : Nat) (s : State) : Prop where
  kx : KeptX [.r25, .r24] (L.RL (rowW K)) s₀ s
  r25 : s.gpr .r25 = BitVec.ofNat 64 j
  r24 : s.gpr .r24 = if fl && okRow transpose ρ i j then 1 else 0
  acc : PolyIs s.mem (L.A 0 K.oAcc) (rowAcc (fun j => effA transpose ρ i j (v j)) v j)

/-- The polynomials of `v̂` apart from what a row changes. -/
abbrev RowWVec (K : KemLay) : Prop := ∀ j < K.k, (rowW K).all (sep0 (oPoly (K.k + j)) 1024) = true

/-- The facts on the offsets of `scratch` that a row's steps use. -/
abbrev RowLF (K : KemLay) : Prop :=
  (rowW K).all (sep0 oSeed 32) = true ∧ [((0 : Nat), (1280 : Nat), (2 : Nat))].all (fun w => (rowW K).any (subB0 w)) = true ∧
  K.oAcc + 1024 ≤ 32768 ∧ [((0 : Nat), (1280 : Nat), (2 : Nat))].all (sep0 K.oAcc 1024) = true ∧
  K.oAhat + 1024 ≤ 32768 ∧ (oSeed + 34 ≤ K.oAhat ∨ K.oAhat + 1024 ≤ oSeed) ∧
  K.oSample + 2048 ≤ 32768 ∧ (oSeed + 34 ≤ K.oSample ∨ K.oSample + 2048 ≤ oSeed) ∧
  (K.oAhat + 1024 ≤ K.oSample ∨ K.oSample + 2048 ≤ K.oAhat) ∧
  [((0 : Nat), K.oAhat, (1024 : Nat)), (0, K.oSample, 2048), (1, 0, 48)].all (fun w => (rowW K).any (subB0 w)) = true ∧
  [((0 : Nat), K.oAhat, (1024 : Nat)), (0, K.oSample, 2048), (1, 0, 48)].all (sep0 K.oAcc 1024) = true ∧
  [((0 : Nat), K.oAcc, (1024 : Nat)), (0, K.oNtt, 1024)].all (fun w => (rowW K).any (subB0 w)) = true ∧
  [((0 : Nat), K.oAcc, (1024 : Nat))].all (fun w => (rowW K).any (subB0 w)) = true

theorem row_lf {K : KemLay} (hK : K.WF) : RowLF K :=
  (by decide : ∀ k < 5, RowLF (kOf k)) K.k (by have := hK.k4; omega_using [this])

theorem rowW_vec {K : KemLay} (hK : K.WF) : RowWVec K :=
  (by decide : ∀ k < 5, RowWVec (kOf k)) K.k (by have := hK.k4; omega_using [this])

theorem bytes_two (m : Mem) (p : Addr) : bytesAt m p 2 = [m p, m (p + BitVec.ofNat 64 1)] := by
  simp only [bytesAt, show List.range 2 = [0, 1] from rfl, List.map_cons, List.map_nil,
    BitVec.add_zero]

theorem rowSeed_eq (transpose : Bool) (ρ : List Byte) (i j : Nat) :
    rowSeed transpose ρ i j =
      ρ ++ [BitVec.ofNat 8 (if transpose then i else j), BitVec.ofNat 8 (if transpose then j else i)] := by
  cases transpose <;> rfl

/-! ### The steps of an iteration -/

/-- Whether entry `j`'s `SampleNTT` finishes. -/
abbrev cOk (transpose : Bool) (ρ : List Byte) (i j : Nat) : Bool := (sampleNTT 280 (rowSeed transpose ρ i j)).isSome

/-- Where the product takes entry `j` from: `oa`, where it was sampled, or
polynomial `k + j`. -/
abbrev oSel (K : KemLay) (oa : Nat) (c : Bool) (j : Nat) : Nat := if c then oa else oPoly (K.k + j)

/-- What the use of an entry changes: the sum and the working space of the product. -/
abbrev useW (K : KemLay) : List (Nat × Nat × Nat) := [(0, K.oAcc, 1024), (0, K.oNtt, 1024)]

/-- Where an entry is sampled: polynomial `3k + 4`, or `26624` (the second of a pair). -/
abbrev EntryOff (K : KemLay) (oa : Nat) : Prop := oa = K.oAhat ∨ oa = oA1

section
variable (K : KemLay) (L : Lay) (transpose : Bool) (ρ : List Byte) (v : Nat → Poly) (i : Nat) (fl : Bool)
  (s₀ : State) (j : Nat)

/-- What holds through an iteration: what it changed, the counter, the sum so far. -/
structure RS (s : State) : Prop where
  kx : KeptX [.r25, .r24] (L.RL (rowW K)) s₀ s
  r25 : s.gpr .r25 = BitVec.ofNat 64 j
  acc : PolyIs s.mem (L.A 0 K.oAcc) (rowAcc (fun j => effA transpose ρ i j (v j)) v j)

/-- After the seed and the arguments of `SampleNTT`. -/
structure RA (s : State) : Prop where
  rs : RS K L transpose ρ v i s₀ j s
  r24 : s.gpr .r24 = if fl && okRow transpose ρ i j then 1 else 0
  r3 : s.gpr .r3 = L.A 0 oSeed
  r4 : s.gpr .r4 = L.A 0 K.oAhat
  r5 : s.gpr .r5 = L.A 0 K.oSample
  seed : bytesAt s.mem (L.A 0 oSeed) 34 = rowSeed transpose ρ i j

/-- After `SampleNTT`. -/
structure RB (s : State) : Prop where
  rs : RS K L transpose ρ v i s₀ j s
  r24 : s.gpr .r24 = if fl && okRow transpose ρ i j then 1 else 0
  r3 : s.gpr .r3 = if cOk transpose ρ i j then 1 else 0
  ahat : ∀ a, sampleNTT 280 (rowSeed transpose ρ i j) = some a → PolyIs s.mem (L.A 0 K.oAhat) a

/-- Before the use of entry `j`, sampled at `oa`. -/
structure UseC (oa : Nat) (s : State) : Prop where
  rs : RS K L transpose ρ v i s₀ j s
  r3 : s.gpr .r3 = if cOk transpose ρ i j then 1 else 0
  ahat : ∀ a, sampleNTT 280 (rowSeed transpose ρ i j) = some a → PolyIs s.mem (L.A 0 oa) a

/-- After the flag of a single entry. -/
structure RC (s : State) : Prop where
  uc : UseC K L transpose ρ v i s₀ j K.oAhat s
  r24 : s.gpr .r24 = if fl && okRow transpose ρ i (j + 1) then 1 else 0

/-- In the use of entry `j` from `s₁`: after the selection of the entry. -/
structure UseD (oa : Nat) (s₁ s : State) : Prop where
  rs : RS K L transpose ρ v i s₀ j s
  ux : Only s₁ s
  r4 : s.gpr .r4 = L.A 0 (oSel K oa (cOk transpose ρ i j) j)
  sel : PolyIs s.mem (L.A 0 (oSel K oa (cOk transpose ρ i j) j)) (effA transpose ρ i j (v j))

/-- After the arguments of the product. -/
structure UseE (oa : Nat) (s₁ s : State) : Prop where
  ud : UseD K L transpose ρ v i s₀ j oa s₁ s
  r3 : s.gpr .r3 = L.A 0 K.oAcc
  r5 : s.gpr .r5 = L.A 0 (oPoly (K.k + j))
  r6 : s.gpr .r6 = L.A 0 K.oNtt

/-- After the product, added to the sum. -/
structure UseF (s₁ s : State) : Prop where
  kx : KeptX [.r25, .r24] (L.RL (rowW K)) s₀ s
  ux : KeptX [] (L.RL (useW K)) s₁ s
  r25 : s.gpr .r25 = BitVec.ofNat 64 j
  acc : PolyIs s.mem (L.A 0 K.oAcc) (rowAcc (fun j => effA transpose ρ i j (v j)) v (j + 1))

/-- After the use of entry `j` from `s₁`, the counter `j + 1`. -/
structure UseH (N : Nat) (s₁ s : State) : Prop where
  rs : RS K L transpose ρ v i s₀ (j + 1) s
  ux : KeptX [.r25] (L.RL (useW K)) s₁ s
  r0 : (s.gpr .r0 != 0) = decide (j + 1 ≠ N)

end

theorem Only.trans {s₁ s₂ s₃ : State} (h₁ : Only s₁ s₂) (h₂ : Only s₂ s₃) : Only s₁ s₃ :=
  ⟨fun r hr => by rw [h₂.cs r hr, h₁.cs r hr], by rw [h₂.mem, h₁.mem], by rw [h₂.rd, h₁.rd], by rw [h₂.wr, h₁.wr],
    by rw [h₂.sp, h₁.sp]⟩

section
variable {K : KemLay} {L : Lay} {transpose : Bool} {ρ : List Byte} {v : Nat → Poly} {i : Nat} {fl : Bool}
  {s₀ : State} {j : Nat}

theorem RS.ctx (hp : RowPre K L ρ v i fl s₀) {s : State} (h : RS K L transpose ρ v i s₀ j s) : Ctx L s :=
  h.kx.ctx (by decide) hp.ctx

theorem RS.vec (hp : RowPre K L ρ v i fl s₀) (hj : j < K.k) {s : State} (h : RS K L transpose ρ v i s₀ j s) :
    PolyIs s.mem (L.A 0 (oPoly (K.k + j))) (v j) := by
  have hK := hp.wf
  exact Lay.polyIs_keep hp.ctx.ok h.kx.frame (hp.ctx.sepAll0 (by offs) (rowW_vec hp.wf j hj)) (hp.vec j hj)

/-- A step that keeps `RS`: it changes only the regions of `rowW K` and not `r25`, nor the sum. -/
theorem RS.step (hp : RowPre K L ρ v i fl s₀) {s s' : State} (h : RS K L transpose ρ v i s₀ j s) {xs : List Reg}
    {W : List (Nat × Nat × Nat)} (hk : KeptX xs (L.RL W) s s') (hx : ∀ x ∈ xs, x ∈ [Reg.r25, .r24])
    (h25 : Reg.r25 ∉ xs) (hW : W.all (fun w => (rowW K).any (subB0 w)) = true)
    (hA : sepAll L.sizes (0, K.oAcc, 1024) W = true) : RS K L transpose ρ v i s₀ j s' :=
  ⟨h.kx.trans ((hk.weaken hx).subL hp.ctx hW), by rw [hk.cs .r25 (by decide) h25, h.r25],
    Lay.polyIs_keep hp.ctx.ok hk.frame hA h.acc⟩

theorem RS.only (hp : RowPre K L ρ v i fl s₀) {s s' : State} (h : RS K L transpose ρ v i s₀ j s) (o : Only s s') :
    RS K L transpose ρ v i s₀ j s' :=
  h.step hp (o.x [] []) (W := []) (by simp) (by simp) rfl rfl

theorem rowA_ok (hp : RowPre K L ρ v i fl s₀) (hj : j < K.k) {s : State}
    (h : RowInv K L transpose ρ v i fl s₀ j s) :
    WP isa (.block (seedBytes transpose ++ ([.addi .r3 .r31 oSeed, .addi .r4 .r31 K.oAhat,
      .addi .r5 .r31 K.oSample] : List Instr)))
      s (RA K L transpose ρ v i fl s₀ j) := by
  have hK := hp.wf
  have k4 := hK.k4
  have hL := hp.ctx.ok
  have hi := hp.ik
  have hc := h.kx.ctx (by decide) hp.ctx
  have g26 : s.gpr .r26 = BitVec.ofNat 64 i := by rw [h.kx.cs .r26 (by decide) (by decide), hp.r26]
  have ρs : bytesAt s.mem (L.A 0 oSeed) 32 = ρ := by
    rw [← hp.rho]; exact Lay.bytes_keep hL h.kx.frame (hp.ctx.sepAll0 (by decide) (row_lf hK).1) (by decide)
  have w1 : InRegions s.wr (L.ptr 0 + BitVec.ofNat 64 (oSeed + 32)) 1 :=
    hc.cs (o := 1280) (l := 1) (by decide) _ _ ⟨_, List.mem_singleton_self _, Region.contains_self _ _⟩
  have w2 : InRegions s.wr (L.ptr 0 + BitVec.ofNat 64 (oSeed + 33)) 1 :=
    hc.cs (o := 1281) (l := 1) (by decide) _ _ ⟨_, List.mem_singleton_self _, Region.contains_self _ _⟩
  refine WP.mono (seedArgs_ok hK transpose hc.r31 g26 h.r25 (by omega_using [k4, hi]) (by omega_using [hj, k4]) w1 w2)
    fun s₁ ⟨cs₁, rd₁, wr₁, sp₁, m₁, g3, g4, g5⟩ => ?_
  have m₁' : s₁.mem = (s.mem.writeW (L.A 0 1280) (BitVec.ofNat 8 (if transpose then i else j))).writeW (L.A 0 1281)
      (BitVec.ofNat 8 (if transpose then j else i)) := m₁
  have k₁ : KeptX [] (L.RL [(0, 1280, 2)]) s s₁ := by
    refine ⟨fun r hr _ => cs₁ r hr, sp₁, rd₁, wr₁, ?_⟩
    rw [m₁']
    have c1 : (L.R 0 1280 2).Contains (L.A 0 1280) 1 := Offset.contains _ (by omega_using []) (by omega_using []) (by omega_using [])
    have c2 : (L.R 0 1280 2).Contains (L.A 0 1281) 1 := Offset.contains _ (by omega_using []) (by omega_using []) (by omega_using [])
    exact ((Frame.refl _ _).writeW (List.mem_singleton_self _) _ c1).writeW (List.mem_singleton_self _) _ c2
  have ne : (L.A 0 1280 : Addr) ≠ L.A 0 1281 := Offset.add_ofNat_ne _ (by omega_using []) (by omega_using []) (by omega_using [])
  have b1 : s₁.mem (L.A 0 1280) = BitVec.ofNat 8 (if transpose then i else j) := by
    rw [m₁', writeW8_apply, writeW8_apply, ite_eq_right ne, ite_eq_left rfl]
  have b2 : s₁.mem (L.A 0 1281) = BitVec.ofNat 8 (if transpose then j else i) := by
    rw [m₁', writeW8_apply, ite_eq_left rfl]
  refine ⟨⟨h.kx.trans ((k₁.weaken (by simp)).subL hp.ctx (row_lf hK).2.1),
    by rw [k₁.cs .r25 (by decide) (by decide), h.r25],
    Lay.polyIs_keep hL k₁.frame (hc.sepAll0 (row_lf hK).2.2.1 (row_lf hK).2.2.2.1) h.acc⟩,
    by rw [k₁.cs .r24 (by decide) (by decide), h.r24], g3, g4, g5, ?_⟩
  rw [rowSeed_eq]
  show bytesAt s₁.mem (L.ptr 0 + BitVec.ofNat 64 1248) (32 + 2) = _
  rw [bytesAt_add, bytes_two, ptr_add, ptr_add]
  congr 1
  · rw [← ρs]
    exact Lay.bytes_keep hL k₁.frame (hc.sepAll0 (by decide) (by decide)) (by decide)
  · rw [b1, b2]

theorem rowB_ok (hp : RowPre K L ρ v i fl s₀) {s : State} (h : RA K L transpose ρ v i fl s₀ j s) :
    WP isa callSample s (RB K L transpose ρ v i fl s₀ j) := by
  have hK := hp.wf
  have hc := h.rs.ctx hp
  have lf := row_lf hK
  refine sampleL hc h.r3 h.r4 h.r5 (hc.sep00 (by decide) lf.2.2.2.2.1 lf.2.2.2.2.2.1)
    (hc.sep00 (by decide) lf.2.2.2.2.2.2.1 lf.2.2.2.2.2.2.2.1)
    (hc.sep00 lf.2.2.2.2.1 lf.2.2.2.2.2.2.1 lf.2.2.2.2.2.2.2.2.1)
    (hc.sep01 (by decide) (by decide)) (hc.sep01 lf.2.2.2.2.1 (by decide)) (hc.sep01 lf.2.2.2.2.2.2.1 (by decide))
    (mem_rd_wr hc.cw) hc.cw hc.cw fun s' k' r3' a' => ?_
  rw [h.seed] at r3' a'
  exact ⟨h.rs.step hp (k'.x []) (by simp) (by simp) lf.2.2.2.2.2.2.2.2.2.1
      (hc.sepAll0 lf.2.2.1 lf.2.2.2.2.2.2.2.2.2.2.1),
    by rw [k'.cs .r24 (by decide), h.r24], r3', a'⟩

theorem rowC_ok {s : State} (hp : RowPre K L ρ v i fl s₀) (h : RB K L transpose ρ v i fl s₀ j s) :
    WP isa (.block [.logic .and .r24 .r24 .r3]) s (RC K L transpose ρ v i fl s₀ j) :=
  WP.mono (flag_ok h.r3 h.r24) fun s' ⟨k', f', g3', m'⟩ =>
    ⟨⟨h.rs.step hp (W := []) k' (by simp) (by decide) rfl rfl, by rw [g3', h.r3], by rw [m']; exact h.ahat⟩,
      by rw [f', Bool.and_assoc, ← okRow_succ]⟩

theorem entry_lt (hK : K.WF) {oa : Nat} (hoa : EntryOff K oa) : oa < 32768 := by
  rcases hoa with rfl | rfl <;> offs

theorem useD_ok (hp : RowPre K L ρ v i fl s₀) {oa : Nat} (hoa : EntryOff K oa) (hj : j < K.k) {s : State}
    (h : UseC K L transpose ρ v i s₀ j oa s) :
    WP isa (.ite (.zero .d .r3) (.block (slotAt .r4 .r25 (oPoly K.k))) (.block [.addi .r4 .r31 oa])) s
      (UseD K L transpose ρ v i s₀ j oa s) := by
  have hK := hp.wf
  have hc := h.rs.ctx hp
  have eo : oPoly (K.k + j) = oPoly K.k + 1024 * j := by simp only [oPoly]; omega_using []
  refine WP.ite (s.gpr .r3 == 0) (eval_zero _ _) (fun hz => WP.mono (selT_ok hK hc.r31 h.rs.r25)
    fun s₄ ⟨o₄, g4₄⟩ => ?_) (fun hz => WP.mono (selF_ok (entry_lt hK hoa) hc.r31) fun s₄ ⟨o₄, g4₄⟩ => ?_)
  · have hc' : cOk transpose ρ i j = false := by
      rw [h.r3] at hz; cases e : cOk transpose ρ i j <;> simp_all
    rw [slot_eq _ (by offs), ← eo] at g4₄
    have e : effA transpose ρ i j (v j) = v j := by
      simp only [effA]
      simp only [cOk] at hc'
      cases e' : sampleNTT 280 (rowSeed transpose ρ i j)
      · rfl
      · rw [e'] at hc'; cases hc'
    refine ⟨h.rs.only hp o₄, o₄, by rw [g4₄, hc']; rfl, ?_⟩
    rw [hc', e, o₄.mem]; exact h.rs.vec hp hj
  · have hc' : cOk transpose ρ i j = true := by
      rw [h.r3] at hz; cases e : cOk transpose ρ i j <;> simp_all
    refine ⟨h.rs.only hp o₄, o₄, by rw [g4₄, hc']; rfl, ?_⟩
    simp only [cOk] at hc'
    cases e' : sampleNTT 280 (rowSeed transpose ρ i j) with
    | none => rw [e'] at hc'; cases hc'
    | some a =>
      have e : effA transpose ρ i j (v j) = a := by simp only [effA, e', Option.getD_some]
      rw [e, o₄.mem, show oSel K oa (cOk transpose ρ i j) j = oa by simp [cOk, e']]
      exact h.ahat a e'

theorem useE_ok (hp : RowPre K L ρ v i fl s₀) (hj : j < K.k) {oa : Nat} {s₁ s : State}
    (h : UseD K L transpose ρ v i s₀ j oa s₁ s) :
    WP isa (.block (.addi .r3 .r31 K.oAcc :: slotAt .r5 .r25 (oPoly K.k) ++
      ([.addi .r6 .r31 K.oNtt] : List Instr))) s (UseE K L transpose ρ v i s₀ j oa s₁) := by
  have hK := hp.wf
  have hc := h.rs.ctx hp
  have eo : oPoly (K.k + j) = oPoly K.k + 1024 * j := by simp only [oPoly]; omega_using []
  refine WP.mono (mulArgs_ok (j := j) hK hc.r31 h.rs.r25) fun s' ⟨o', m3, m4, m5, m6⟩ => ?_
  rw [slot_eq _ (by offs), ← eo] at m5
  exact ⟨⟨h.rs.only hp o', h.ux.trans o', by rw [m4, h.r4], by rw [o'.mem]; exact h.sel⟩, m3, m5, m6⟩

theorem sel_sep (hK : K.WF) {oa : Nat} (hoa : EntryOff K oa) (c : Bool) {j : Nat} (hj : j < K.k) :
    oSel K oa c j + 1024 ≤ 32768 ∧ (K.oAcc + 1024 ≤ oSel K oa c j ∨ oSel K oa c j + 1024 ≤ K.oAcc) ∧
      (oSel K oa c j + 1024 ≤ K.oNtt ∨ K.oNtt + 1024 ≤ oSel K oa c j) := by
  cases c <;> simp only [oSel, Bool.false_eq_true, ite_false, ite_true] <;> rcases hoa with rfl | rfl <;> offs

theorem useF_ok (hp : RowPre K L ρ v i fl s₀) {oa : Nat} (hoa : EntryOff K oa) (hj : j < K.k) {s₁ s : State}
    (h : UseE K L transpose ρ v i s₀ j oa s₁ s) :
    WP isa callMulAdd s (UseF K L transpose ρ v i s₀ j s₁) := by
  have hK := hp.wf
  have hc := h.ud.rs.ctx hp
  have lf := row_lf hK
  obtain ⟨s1, s2, s3⟩ := sel_sep hK hoa (cOk transpose ρ i j) hj
  refine mulL hc.ok h.r3 h.ud.r4 h.r5 h.r6 (hc.sep00 lf.2.2.1 s1 s2) (hc.sep00 (by offs) (by offs) (by offs))
    (hc.sep00 (by offs) (by offs) (by offs)) (hc.sep00 s1 (by offs) s3) (hc.sep00 (by offs) (by offs) (by offs))
    hc.cw (mem_rd_wr hc.cw) (mem_rd_wr hc.cw) hc.cw h.ud.rs.acc h.ud.sel (h.ud.rs.vec hp hj) fun s' k' p' => ?_
  exact ⟨h.ud.rs.kx.trans ((k'.x _).subL hp.ctx lf.2.2.2.2.2.2.2.2.2.2.2.1), (h.ud.ux.x [] _).trans (k'.x []),
    by rw [k'.cs .r25 (by decide), h.ud.rs.r25], p'⟩

theorem useI_ok (hK : K.WF) {s₁ s : State} {N : Nat} (hj : j < K.k) (hN : N < 32768)
    (h : UseF K L transpose ρ v i s₀ j s₁ s) :
    WP isa (.block (count .r25 N)) s (UseH K L transpose ρ v i s₀ j N s₁) := by
  have k4 := hK.k4
  exact WP.mono (count_ok (by decide) (by omega_using [hj, k4]) hN h.r25) fun s' ⟨k', g', z'⟩ =>
    ⟨⟨h.kx.trans ((k'.weaken (by simp)).mono (fun _ h => absurd h List.not_mem_nil)), g',
      polyIs_frame k'.frame (fun _ h => absurd h List.not_mem_nil) h.acc⟩,
      (h.ux.weaken (by simp)).trans (k'.mono (fun _ h => absurd h List.not_mem_nil)), z'⟩

/-- The use of entry `j`, sampled at `oa`. -/
theorem useBody_ok (hp : RowPre K L ρ v i fl s₀) {oa : Nat} (hoa : EntryOff K oa) (hj : j < K.k) {N : Nat}
    (hN : N < 32768) {s : State} (h : UseC K L transpose ρ v i s₀ j oa s) :
    WP isa (K.useBody oa N) s (UseH K L transpose ρ v i s₀ j N s) :=
  WP.seq (WP.mono (useD_ok hp hoa hj h) fun _ h₄ =>
    WP.seq (WP.mono (useE_ok hp hj h₄) fun _ h₅ => WP.seq (WP.mono (useF_ok hp hoa hj h₅) fun _ h₆ =>
      useI_ok hp.wf hj hN h₆)))

theorem rowBody_ok (hp : RowPre K L ρ v i fl s₀) (hj : j < K.k) {s : State}
    (h : RowInv K L transpose ρ v i fl s₀ j s) :
    WP isa (K.rowBody transpose) s fun s' =>
      RowInv K L transpose ρ v i fl s₀ (j + 1) s' ∧ (s'.gpr .r0 != 0) = decide (j + 1 ≠ K.k) := by
  have hK := hp.wf
  exact WP.seq (WP.mono (rowA_ok hp hj h) fun _ h₁ => WP.seq (WP.mono (rowB_ok hp h₁) fun _ h₂ =>
    WP.seq (WP.mono (rowC_ok hp h₂) fun _ h₃ => WP.mono (useBody_ok hp (.inl rfl) hj (by offs) h₃.uc)
      fun _ u => ⟨⟨u.rs.kx, u.rs.r25, by rw [u.ux.cs .r24 (by decide) (by decide), h₃.r24], u.rs.acc⟩, u.r0⟩)))

/-! ### A pair of entries -/

/-- The two-byte index of the seed of entry `j` of row `i`, little-endian. -/
def idxN (transpose : Bool) (i j : Nat) : Nat := if transpose then i + 256 * j else j + 256 * i

theorem idx_val {a b : Nat} (ha : a < 256) (hb : b < 256) :
    BitVec.ofNat 64 a <<< 8 + BitVec.ofNat 64 b = BitVec.ofNat 64 (b + 256 * a) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega_using [ha, hb]

theorem idx_add (n c : Nat) : BitVec.ofNat 64 n + BitVec.ofNat 64 c = BitVec.ofNat 64 (n + c) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega_using []

theorem idx_bytes (transpose : Bool) {i j : Nat} (hi : i < 256) (hj : j < 256) :
    [(BitVec.ofNat 64 (idxN transpose i j)).setWidth 8, (BitVec.ofNat 64 (idxN transpose i j) >>> 8).setWidth 8] =
      [BitVec.ofNat 8 (if transpose then i else j), BitVec.ofNat 8 (if transpose then j else i)] := by
  have lo : ∀ {a b : Nat}, b < 256 → (BitVec.ofNat 64 (b + 256 * a)).setWidth 8 = BitVec.ofNat 8 b :=
    fun hb => by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      omega_using [hb]
  have hi8 : ∀ {a b : Nat}, a < 256 → b < 256 →
      (BitVec.ofNat 64 (b + 256 * a) >>> 8).setWidth 8 = BitVec.ofNat 8 a := fun ha hb => by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    omega_using [ha, hb]
  cases transpose <;> simp only [idxN, Bool.false_eq_true, ite_false, ite_true, lo hi, lo hj, hi8 hi hj, hi8 hj hi]

section
variable (K : KemLay) (L : Lay) (transpose : Bool) (ρ : List Byte) (v : Nat → Poly) (i : Nat) (fl : Bool)
  (s₀ : State) (j : Nat)

/-- After the indices and the arguments of `vg_mlkem_sample_ntt_x2`. -/
structure PairA (s : State) : Prop where
  ri : RowInv K L transpose ρ v i fl s₀ j s
  r3 : s.gpr .r3 = L.A 0 oSeed
  r4 : s.gpr .r4 = L.A 0 K.oAhat
  r5 : s.gpr .r5 = L.A 0 oA1
  r6 : s.gpr .r6 = L.A 0 oPair
  r7 : s.gpr .r7 = BitVec.ofNat 64 (idxN transpose i j)
  r8 : s.gpr .r8 = BitVec.ofNat 64 (idxN transpose i (j + 1))

/-- After `vg_mlkem_sample_ntt_x2`. -/
structure PairB (s : State) : Prop where
  rs : RS K L transpose ρ v i s₀ j s
  r24 : s.gpr .r24 = if fl && okRow transpose ρ i j then 1 else 0
  r3 : s.gpr .r3 = if cOk transpose ρ i j then 1 else 0
  r4 : s.gpr .r4 = if cOk transpose ρ i (j + 1) then 1 else 0
  a0 : ∀ a, sampleNTT 280 (rowSeed transpose ρ i j) = some a → PolyIs s.mem (L.A 0 K.oAhat) a
  a1 : ∀ a, sampleNTT 280 (rowSeed transpose ρ i (j + 1)) = some a → PolyIs s.mem (L.A 0 oA1) a

/-- After the flags, the second entry's in `scratch`. -/
structure PairC (s : State) : Prop where
  uc : UseC K L transpose ρ v i s₀ j K.oAhat s
  r24 : s.gpr .r24 = if fl && okRow transpose ρ i (j + 2) then 1 else 0
  flag : s.mem.readW (L.A 0 oFlag) 64 = if cOk transpose ρ i (j + 1) then 1 else 0
  a1 : ∀ a, sampleNTT 280 (rowSeed transpose ρ i (j + 1)) = some a → PolyIs s.mem (L.A 0 oA1) a

/-- After the use of the first entry. -/
structure PairD (s : State) : Prop where
  rs : RS K L transpose ρ v i s₀ (j + 1) s
  r24 : s.gpr .r24 = if fl && okRow transpose ρ i (j + 2) then 1 else 0
  flag : s.mem.readW (L.A 0 oFlag) 64 = if cOk transpose ρ i (j + 1) then 1 else 0
  a1 : ∀ a, sampleNTT 280 (rowSeed transpose ρ i (j + 1)) = some a → PolyIs s.mem (L.A 0 oA1) a

/-- Before the use of the second entry. -/
structure PairE (s : State) : Prop where
  uc : UseC K L transpose ρ v i s₀ (j + 1) oA1 s
  r24 : s.gpr .r24 = if fl && okRow transpose ρ i (j + 2) then 1 else 0

end

/-- The facts on the offsets of `scratch` that a pair's steps use. -/
abbrev PairLF (K : KemLay) : Prop :=
  [((0 : Nat), K.oAhat, (1024 : Nat)), (0, oA1, 1024), (0, oPair, 4752), (1, 0, 48)].all
    (fun w => (rowW K).any (subB0 w)) = true ∧
  [((0 : Nat), K.oAhat, (1024 : Nat)), (0, oA1, 1024), (0, oPair, 4752), (1, 0, 48)].all (sep0 K.oAcc 1024) = true ∧
  [((0 : Nat), oFlag, (8 : Nat))].all (fun w => (rowW K).any (subB0 w)) = true ∧
  [((0 : Nat), oFlag, (8 : Nat))].all (sep0 K.oAcc 1024) = true ∧
  [((0 : Nat), oFlag, (8 : Nat))].all (sep0 K.oAhat 1024) = true ∧
  [((0 : Nat), oFlag, (8 : Nat))].all (sep0 oA1 1024) = true ∧
  (useW K).all (sep0 oFlag 8) = true ∧ (useW K).all (sep0 oA1 1024) = true ∧
  oSeed + 32 ≤ K.oAhat ∧ K.oAhat + 1024 ≤ oA1 ∧ K.oAhat + 1024 ≤ 32768

theorem pair_lf {K : KemLay} (hK : K.WF) : PairLF K :=
  (by decide : ∀ k < 5, PairLF (kOf k)) K.k (by have := hK.k4; omega_using [this])

theorem RowInv.only (hp : RowPre K L ρ v i fl s₀) {s s' : State} (h : RowInv K L transpose ρ v i fl s₀ j s)
    (o : Only s s') : RowInv K L transpose ρ v i fl s₀ j s' :=
  ⟨h.kx.trans (KeptX.subL (W := []) hp.ctx (o.x _ _) rfl), by rw [o.cs .r25 (by decide), h.r25],
    by rw [o.cs .r24 (by decide), h.r24], by rw [o.mem]; exact h.acc⟩

theorem pairArgs_ok (hK : K.WF) {s : State} {P : BitVec 64} (transpose : Bool) (h31 : s.gpr .r31 = P)
    (h26 : s.gpr .r26 = BitVec.ofNat 64 i) (h25 : s.gpr .r25 = BitVec.ofNat 64 j) (hi : i < 256) (hj : j + 1 < 256) :
    WP isa (.block (pairIdx transpose ++
      ([.addi .r3 .r31 oSeed, .addi .r4 .r31 K.oAhat, .addi .r5 .r31 oA1, .addi .r6 .r31 oPair] : List Instr))) s
      fun s' => Only s s' ∧ s'.gpr .r3 = P + BitVec.ofNat 64 oSeed ∧ s'.gpr .r4 = P + BitVec.ofNat 64 K.oAhat ∧
        s'.gpr .r5 = P + BitVec.ofNat 64 oA1 ∧ s'.gpr .r6 = P + BitVec.ofNat 64 oPair ∧
        s'.gpr .r7 = BitVec.ofNat 64 (idxN transpose i j) ∧ s'.gpr .r8 = BitVec.ofNat 64 (idxN transpose i (j + 1)) := by
  have e1 : oSeed < 32768 := by decide
  have e2 : K.oAhat < 32768 := oAhat_lt hK
  have e3 : oA1 < 32768 := by decide
  have e4 : oPair < 32768 := by decide
  cases transpose
  · prun [pairIdx, List.cons_append, List.nil_append, Bool.false_eq_true, ite_false, e1, e2, e3, e4, h31, h25, h26]
    refine ⟨Only.of_writes rfl rfl rfl rfl (by pres_tac), trivial, trivial, trivial, trivial, ?_, ?_⟩
    · rw [idx_val hi (by omega_using [hj])]; rfl
    · rw [idx_val hi (by omega_using [hj]), idx_add]; simp only [idxN, Bool.false_eq_true, ite_false]
      exact congrArg _ (by omega_using [])
  · prun [pairIdx, List.cons_append, List.nil_append, ite_true, e1, e2, e3, e4, h31, h25, h26]
    refine ⟨Only.of_writes rfl rfl rfl rfl (by pres_tac), trivial, trivial, trivial, trivial, ?_, ?_⟩
    · rw [idx_val (by omega_using [hj]) hi]; rfl
    · rw [idx_val (by omega_using [hj]) hi, idx_add]; simp only [idxN, ite_true]
      exact congrArg _ (by omega_using [])

theorem pairA_ok (hp : RowPre K L ρ v i fl s₀) (hj : j + 2 ≤ K.k) {s : State}
    (h : RowInv K L transpose ρ v i fl s₀ j s) :
    WP isa (.block (pairIdx transpose ++
      ([.addi .r3 .r31 oSeed, .addi .r4 .r31 K.oAhat, .addi .r5 .r31 oA1, .addi .r6 .r31 oPair] : List Instr))) s
      (PairA K L transpose ρ v i fl s₀ j) := by
  have hK := hp.wf
  have k4 := hK.k4
  have hi := hp.ik
  have hc := h.kx.ctx (by decide) hp.ctx
  have g26 : s.gpr .r26 = BitVec.ofNat 64 i := by rw [h.kx.cs .r26 (by decide) (by decide), hp.r26]
  exact WP.mono (pairArgs_ok hK transpose hc.r31 g26 h.r25 (by omega_using [k4, hi]) (by omega_using [hj, k4]))
    fun s' ⟨o', g3, g4, g5, g6, g7, g8⟩ => ⟨h.only hp o', g3, g4, g5, g6, g7, g8⟩

/-- The seed `ρ ‖ idx` of `vg_mlkem_sample_ntt_x2`. -/
abbrev pairSeed (m : Mem) (p : Addr) (x : BitVec 64) : List Byte :=
  bytesAt m p 32 ++ [x.setWidth 8, (x >>> 8).setWidth 8]

/-- The regions `vg_mlkem_sample_ntt_x2` reads and writes, as `pairL` calls it. -/
abbrev pairRd (L : Lay) : List Region := [⟨L.A 0 oSeed, 32⟩]
abbrev pairWr (K : KemLay) (L : Lay) : List Region :=
  [polyRegion (L.A 0 K.oAhat), polyRegion (L.A 0 oA1), ⟨L.A 0 oPair, Impl.MlKem.PPC64LE.Pair.size false⟩]

/-- What `vg_mlkem_sample_ntt_x2` needs, as `pairL` builds it. -/
theorem pair_view (hK : K.WF) {s : State} (hc : Ctx L s)
    (g3 : s.gpr .r3 = L.A 0 oSeed) (g4 : s.gpr .r4 = L.A 0 K.oAhat) (g5 : s.gpr .r5 = L.A 0 oA1)
    (g6 : s.gpr .r6 = L.A 0 oPair) (i0 : (s.gpr .r7).toNat < 65536) (i1 : (s.gpr .r8).toNat < 65536) :
    Pair.Pre false (view s (pairRd L) (pairWr K L)) ∧ Covers (pairRd L ++ pairWr K L) (s.rd ++ s.wr) ∧
      Covers (pairWr K L) s.wr ∧
      Pair.B false (view s (pairRd L) (pairWr K L)) 0 = pairSeed s.mem (L.A 0 oSeed) (s.gpr .r7) ∧
      Pair.B false (view s (pairRd L) (pairWr K L)) 1 = pairSeed s.mem (L.A 0 oSeed) (s.gpr .r8) := by
  have hL := hc.ok
  have lf := pair_lf hK
  let V := view s (pairRd L) (pairWr K L)
  have eS : Pair.RHO V = L.A 0 oSeed := by simp only [V, Pair.RHO, view_r3, g3]
  have eA : Pair.O0 V = L.A 0 K.oAhat := by simp only [V, Pair.O0, view_r4, g4]
  have eB : Pair.O1 V = L.A 0 oA1 := by simp only [V, Pair.O1, view_r5, g5]
  have eC : Pair.S V = L.A 0 oPair := by simp only [V, Pair.S, view_r6, g6]
  have eb : Pair.STK V = L.R 1 0 48 := hc.bel
  have s_sa : sepB L.sizes (0, oSeed, 32) (0, K.oAhat, 1024) = true := hc.sep00 (by decide) lf.2.2.2.2.2.2.2.2.2.2 (.inl lf.2.2.2.2.2.2.2.2.1)
  have s_sb : sepB L.sizes (0, oSeed, 32) (0, oA1, 1024) = true := hc.sep00 (by decide) (by decide) (.inl (by decide))
  have s_sc : sepB L.sizes (0, oSeed, 32) (0, oPair, 4752) = true := hc.sep00 (by decide) (by decide) (.inl (by decide))
  have s_ab : sepB L.sizes (0, K.oAhat, 1024) (0, oA1, 1024) = true :=
    hc.sep00 lf.2.2.2.2.2.2.2.2.2.2 (by decide) (.inl lf.2.2.2.2.2.2.2.2.2.1)
  have s_ac : sepB L.sizes (0, K.oAhat, 1024) (0, oPair, 4752) = true :=
    hc.sep00 lf.2.2.2.2.2.2.2.2.2.2 (by decide)
      (.inl (by have := lf.2.2.2.2.2.2.2.2.2.1; simp only [oA1, oPair] at this ⊢; omega_using [this]))
  have s_bc : sepB L.sizes (0, oA1, 1024) (0, oPair, 4752) = true := hc.sep00 (by decide) (by decide) (.inl (by decide))
  have s_s1 : sepB L.sizes (0, oSeed, 32) (1, 0, 48) = true := hc.sep01 (by decide) (by decide)
  have s_a1 : sepB L.sizes (0, K.oAhat, 1024) (1, 0, 48) = true := hc.sep01 lf.2.2.2.2.2.2.2.2.2.2 (by decide)
  have s_b1 : sepB L.sizes (0, oA1, 1024) (1, 0, 48) = true := hc.sep01 (by decide) (by decide)
  have s_c1 : sepB L.sizes (0, oPair, 4752) (1, 0, 48) = true := hc.sep01 (by decide) (by decide)
  have cw : Covers (pairWr K L) s.wr :=
    covers_cons' (Lay.covers hc.cw (sepB_bounds s_ab).2) (covers_cons' (Lay.covers hc.cw (sepB_bounds s_bc).2)
      (covers_cons' (Lay.covers hc.cw (sepB_bounds (sepB_symm s_bc)).2) covers_nil'))
  have hpre : Pair.Pre false V := by
    refine ⟨hc.sp48, by simp only [V, eS, State.withRegions_rd]; rfl, by simp only [V, eA, eB, eC, State.withRegions_wr],
      by rw [eS, eA]; exact Lay.disj hL s_sa, by rw [eS, eB]; exact Lay.disj hL s_sb,
      by rw [eS, eC]; exact Lay.disj hL s_sc, by rw [eA, eB]; exact Lay.disj hL s_ab,
      by rw [eA, eC]; exact Lay.disj hL s_ac, by rw [eB, eC]; exact Lay.disj hL s_bc,
      by rw [eb, eS]; exact Lay.disj hL (sepB_symm s_s1), by rw [eb, eA]; exact Lay.disj hL (sepB_symm s_a1),
      by rw [eb, eB]; exact Lay.disj hL (sepB_symm s_b1), by rw [eb, eC]; exact Lay.disj hL (sepB_symm s_c1),
      by rw [eS]; exact Lay.fitB hL (sepB_bounds s_sa) (by decide),
      by rw [eA]; exact Lay.fitB hL (sepB_bounds s_ab) (by decide),
      by rw [eB]; exact Lay.fitB hL (sepB_bounds s_bc) (by decide),
      by rw [eC]; exact Lay.fitB hL (sepB_bounds (sepB_symm s_bc)) (by decide),
      by rw [view_gpr' _ _ _ (by decide)]; exact i0, by rw [view_gpr' _ _ _ (by decide)]; exact i1⟩
  refine ⟨hpre, covers_append (Lay.covers (mem_rd_wr hc.cw) (sepB_bounds s_sa).2) (covers_wr cw), cw, ?_, ?_⟩
  · show bytesAt s.mem (Pair.RHO V) 32 ++ _ = _
    rw [eS]; simp only [Pair.idx, ite_true, view_gpr' _ _ _ (show Reg.r7 ∉ linkRegs by decide)]
  · show bytesAt s.mem (Pair.RHO V) 32 ++ _ = _
    rw [eS]; simp only [Pair.idx, Nat.one_ne_zero, ite_false, view_gpr' _ _ _ (show Reg.r8 ∉ linkRegs by decide)]

/-- A call of `vg_mlkem_sample_ntt_x2` with the entries at `K.oAhat` and `26624`. -/
theorem pairL (hK : K.WF) {s : State} (hc : Ctx L s)
    (g3 : s.gpr .r3 = L.A 0 oSeed) (g4 : s.gpr .r4 = L.A 0 K.oAhat) (g5 : s.gpr .r5 = L.A 0 oA1)
    (g6 : s.gpr .r6 = L.A 0 oPair) (i0 : (s.gpr .r7).toNat < 65536) (i1 : (s.gpr .r8).toNat < 65536)
    {Q : State → Prop}
    (hQ : ∀ s', Kept (L.RL [(0, K.oAhat, 1024), (0, oA1, 1024), (0, oPair, 4752), (1, 0, 48)]) s s' →
      s'.gpr .r3 = (if (sampleNTT 280 (pairSeed s.mem (L.A 0 oSeed) (s.gpr .r7))).isSome then 1 else 0) →
      s'.gpr .r4 = (if (sampleNTT 280 (pairSeed s.mem (L.A 0 oSeed) (s.gpr .r8))).isSome then 1 else 0) →
      (∀ a, sampleNTT 280 (pairSeed s.mem (L.A 0 oSeed) (s.gpr .r7)) = some a → PolyIs s'.mem (L.A 0 K.oAhat) a) →
      (∀ a, sampleNTT 280 (pairSeed s.mem (L.A 0 oSeed) (s.gpr .r8)) = some a → PolyIs s'.mem (L.A 0 oA1) a) →
      Q s') :
    WP isa callPair s Q := by
  obtain ⟨hpre, c1, c2, b0, b1⟩ := pair_view hK hc g3 g4 g5 g6 i0 i1
  have eA : Pair.O0 (view s (pairRd L) (pairWr K L)) = L.A 0 K.oAhat := by simp only [Pair.O0, view_r4, g4]
  have eB : Pair.O1 (view s (pairRd L) (pairWr K L)) = L.A 0 oA1 := by simp only [Pair.O1, view_r5, g5]
  refine call48 (k := Pair.kPair) Pair.kPair_ok Pair.pair_sdepth hpre c1 c2
    fun s' hrd hwr hsp hf hcs hq => hQ s' ⟨hcs, hsp, hrd, hwr, ?_⟩ ?_ ?_ ?_ ?_
  · rw [hc.bel] at hf; exact hf
  · have h := hq.1
    rw [b0] at h; exact h
  · have h := hq.2.1
    rw [b1] at h; exact h
  · intro a ha
    have h := hq.2.2.1 a (by rw [b0]; exact ha)
    rw [eA] at h; exact h
  · intro a ha
    have h := hq.2.2.2 a (by rw [b1]; exact ha)
    rw [eB] at h; exact h

theorem pairB_ok (hp : RowPre K L ρ v i fl s₀) (hj : j + 2 ≤ K.k) {s : State} (h : PairA K L transpose ρ v i fl s₀ j s) :
    WP isa callPair s (PairB K L transpose ρ v i fl s₀ j) := by
  have hK := hp.wf
  have k4 := hK.k4
  have hi := hp.ik
  have hL := hp.ctx.ok
  have hc := h.ri.kx.ctx (by decide) hp.ctx
  have lf := pair_lf hK
  have ρs : bytesAt s.mem (L.A 0 oSeed) 32 = ρ := by
    rw [← hp.rho]; exact Lay.bytes_keep hL h.ri.kx.frame (hp.ctx.sepAll0 (by decide) (row_lf hK).1) (by decide)
  have sd : ∀ t, t < 2 → pairSeed s.mem (L.A 0 oSeed) (BitVec.ofNat 64 (idxN transpose i (j + t))) =
      rowSeed transpose ρ i (j + t) := fun t ht => by
    rw [pairSeed, ρs, idx_bytes transpose (by omega_using [hi, k4]) (by omega_using [hj, k4, ht]), rowSeed_eq]
  have n : ∀ t, t < 2 → (BitVec.ofNat 64 (idxN transpose i (j + t))).toNat < 65536 := fun t ht => by
    rw [BitVec.toNat_ofNat]
    cases transpose <;> simp only [idxN, Bool.false_eq_true, ite_false, ite_true] <;>
      omega_using [hi, hj, k4, ht]
  have i0 : (BitVec.ofNat 64 (idxN transpose i j)).toNat < 65536 := n 0 (by decide)
  have i1 := n 1 (by decide)
  have sd0 : pairSeed s.mem (L.A 0 oSeed) (BitVec.ofNat 64 (idxN transpose i j)) = rowSeed transpose ρ i j :=
    sd 0 (by decide)
  rw [← h.r7] at i0; rw [← h.r8] at i1
  refine pairL hK hc h.r3 h.r4 h.r5 h.r6 i0 i1 fun s' k' r3' r4' a0' a1' => ?_
  rw [h.r7, sd0] at r3' a0'
  rw [h.r8, sd 1 (by decide)] at r4' a1'
  exact ⟨(show RS K L transpose ρ v i s₀ j s from ⟨h.ri.kx, h.ri.r25, h.ri.acc⟩).step hp (k'.x []) (by simp) (by simp) lf.1 (hc.sepAll0 (by offs) lf.2.1),
    by rw [k'.cs .r24 (by decide), h.ri.r24], r3', r4', a0', a1'⟩

theorem flags_ok {s : State} {P : BitVec 64} {b c d : Bool} (h3 : s.gpr .r3 = if c then 1 else 0)
    (h4 : s.gpr .r4 = if d then 1 else 0) (h24 : s.gpr .r24 = if b then 1 else 0) (h31 : s.gpr .r31 = P)
    (hw : InRegions s.wr (P + BitVec.ofNat 64 oFlag) 8) :
    WP isa (.block [.logic .and .r24 .r24 .r3, .logic .and .r24 .r24 .r4, .store .d .r4 .r31 oFlag]) s fun s' =>
      KeptX [.r24] [⟨P + BitVec.ofNat 64 oFlag, 8⟩] s s' ∧ s'.gpr .r24 = (if b && c && d then 1 else 0) ∧
        s'.gpr .r3 = s.gpr .r3 ∧ s'.mem.readW (P + BitVec.ofNat 64 oFlag) 64 = (if d then 1 else 0) := by
  have o1 : oFlag % 8 = 0 ∧ oFlag < 32768 := by decide
  prun [exec_std, o1, h3, h4, h24, h31, hw]
  refine ⟨⟨fun r _ hx => ?_, rfl, rfl, rfl,
    (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Region.contains_self _ _)⟩, ?_, trivial, ?_⟩
  · have ne : r ≠ .r24 := fun e => hx (by rw [e]; exact List.mem_singleton_self _)
    exact (RegUpd.gpr_write_of_ne _ _ ne).trans (RegUpd.gpr_write_of_ne _ _ ne)
  · cases b <;> cases c <;> cases d <;> rfl
  · exact Mem.readW_writeW_self64 _ _ _

theorem pairC_ok (hp : RowPre K L ρ v i fl s₀) {s : State} (h : PairB K L transpose ρ v i fl s₀ j s) :
    WP isa (.block [.logic .and .r24 .r24 .r3, .logic .and .r24 .r24 .r4, .store .d .r4 .r31 oFlag]) s
      (PairC K L transpose ρ v i fl s₀ j) := by
  have hK := hp.wf
  have hc := h.rs.ctx hp
  have hL := hc.ok
  have lf := pair_lf hK
  have hw : InRegions s.wr (L.ptr 0 + BitVec.ofNat 64 oFlag) 8 :=
    hc.cs (o := oFlag) (l := 8) (by decide) _ _ ⟨_, List.mem_singleton_self _, Region.contains_self _ _⟩
  refine WP.mono (flags_ok h.r3 h.r4 h.r24 hc.r31 hw) fun s' ⟨k', f', g3', m'⟩ => ?_
  have k'' : KeptX [.r24] (L.RL [(0, oFlag, 8)]) s s' := k'
  refine ⟨⟨h.rs.step hp k'' (by simp) (by decide) lf.2.2.1 (hc.sepAll0 (by offs) lf.2.2.2.1), by rw [g3', h.r3],
    fun a ha => Lay.polyIs_keep hL k''.frame (hc.sepAll0 (by offs) lf.2.2.2.2.1) (h.a0 a ha)⟩, ?_, m',
    fun a ha => Lay.polyIs_keep hL k''.frame (hc.sepAll0 (by decide) lf.2.2.2.2.2.1) (h.a1 a ha)⟩
  rw [f', show j + 2 = j + 1 + 1 from rfl, okRow_succ, okRow_succ]
  simp only [Bool.and_assoc]

theorem loadFlag_ok {s : State} {P : BitVec 64} (h31 : s.gpr .r31 = P)
    (hr : InRegions (s.rd ++ s.wr) (P + BitVec.ofNat 64 oFlag) 8) :
    WP isa (.block [.load .d .r3 .r31 oFlag]) s fun s' =>
      Only s s' ∧ s'.gpr .r3 = s.mem.readW (P + BitVec.ofNat 64 oFlag) 64 := by
  have o1 : oFlag % 8 = 0 ∧ oFlag < 32768 := by decide
  prun [exec_ld, o1, h31, hr]
  exact ⟨Only.of_writes rfl rfl rfl rfl (by pres_tac), trivial⟩

/-- The first entry of a pair used, the second's flag and entry kept. -/
theorem pairD_ok (hp : RowPre K L ρ v i fl s₀) (hj : j + 2 ≤ K.k) {s : State}
    (h : PairC K L transpose ρ v i fl s₀ j s) :
    WP isa (K.useBody K.oAhat K.k) s (PairD K L transpose ρ v i fl s₀ j) := by
  have hK := hp.wf
  have lf := pair_lf hK
  refine WP.mono (useBody_ok hp (.inl rfl) (by omega_using [hj]) (by offs) h.uc) fun s₄ u₄ => ?_
  have hc₄ := u₄.rs.ctx hp
  have hL := hc₄.ok
  exact ⟨u₄.rs, by rw [u₄.ux.cs .r24 (by decide) (by decide), h.r24],
    (u₄.ux.frame.readW (r := L.R 0 oFlag 8) (Region.contains_self _ _)
      (Lay.disjAll hL (hc₄.sepAll0 (by decide) lf.2.2.2.2.2.2.1)) (by decide)).trans h.flag,
    fun a ha => Lay.polyIs_keep hL u₄.ux.frame (hc₄.sepAll0 (by decide) lf.2.2.2.2.2.2.2.1) (h.a1 a ha)⟩

/-- The second entry's flag loaded. -/
theorem pairE_ok (hp : RowPre K L ρ v i fl s₀) {s : State} (h : PairD K L transpose ρ v i fl s₀ j s) :
    WP isa (.block [.load .d .r3 .r31 oFlag]) s (PairE K L transpose ρ v i fl s₀ j) := by
  have hc := h.rs.ctx hp
  have hr : InRegions (s.rd ++ s.wr) (L.ptr 0 + BitVec.ofNat 64 oFlag) 8 :=
    covers_wr (hc.cs (o := oFlag) (l := 8) (by decide)) _ _ ⟨_, List.mem_singleton_self _, Region.contains_self _ _⟩
  exact WP.mono (loadFlag_ok hc.r31 hr) fun s₅ ⟨o₅, g₅⟩ =>
    ⟨⟨h.rs.only hp o₅, by rw [g₅]; exact h.flag, fun a ha => by rw [o₅.mem]; exact h.a1 a ha⟩,
      by rw [o₅.cs .r24 (by decide), h.r24]⟩

/-- The second entry of a pair used. -/
theorem pairF_ok (hp : RowPre K L ρ v i fl s₀) (hj : j + 2 ≤ K.k) {s : State} (h : PairE K L transpose ρ v i fl s₀ j s) :
    WP isa (K.useBody oA1 (2 * (K.k / 2))) s fun s' =>
      RowInv K L transpose ρ v i fl s₀ (j + 2) s' ∧ (s'.gpr .r0 != 0) = decide (j + 2 ≠ 2 * (K.k / 2)) := by
  have hK := hp.wf
  exact WP.mono (useBody_ok hp (.inr rfl) (by omega_using [hj]) (by offs) h.uc) fun _ u =>
    ⟨⟨u.rs.kx, u.rs.r25, by rw [u.ux.cs .r24 (by decide) (by decide), h.r24], u.rs.acc⟩, u.r0⟩

/-- Entries `j` and `j + 1` of the row, sampled side by side. -/
theorem pairBody_ok (hp : RowPre K L ρ v i fl s₀) (hj : j + 2 ≤ K.k) {s : State}
    (h : RowInv K L transpose ρ v i fl s₀ j s) :
    WP isa (K.pairBody transpose) s fun s' =>
      RowInv K L transpose ρ v i fl s₀ (j + 2) s' ∧ (s'.gpr .r0 != 0) = decide (j + 2 ≠ 2 * (K.k / 2)) :=
  WP.seq (WP.mono (pairA_ok hp hj h) fun _ h₁ => WP.seq (WP.mono (pairB_ok hp hj h₁) fun _ h₂ =>
    WP.seq (WP.mono (pairC_ok hp h₂) fun _ h₃ => WP.seq (WP.mono (pairD_ok hp hj h₃) fun _ h₄ =>
    WP.seq (WP.mono (pairE_ok hp h₄) fun _ h₅ => pairF_ok hp hj h₅)))))

end

theorem li_ok {s : State} (c : Reg) {N : Nat} (he : N < 32768) :
    WP isa (.block [.li c N]) s fun s' =>
      KeptX [c] [] s s' ∧ s'.gpr c = BitVec.ofNat 64 N ∧ s'.mem = s.mem := by
  prun [he]
  refine ⟨⟨fun r _ hx => ?_, rfl, rfl, rfl, Frame.refl _ _⟩, trivial⟩
  exact RegUpd.gpr_write_of_ne _ _ fun e => hx (by rw [e]; exact List.mem_singleton_self _)

/-- Iteration `t` of the loop of pairs. -/
theorem pairStep_ok {K : KemLay} {L : Lay} {transpose : Bool} {ρ : List Byte} {v : Nat → Poly} {i : Nat}
    {fl : Bool} {s₀ : State} (hp : RowPre K L ρ v i fl s₀) {t : Nat} (ht : t < K.k / 2) {s : State}
    (h : RowInv K L transpose ρ v i fl s₀ (2 * t) s) :
    WP isa (K.pairBody transpose) s fun s' =>
      RowInv K L transpose ρ v i fl s₀ (2 * (t + 1)) s' ∧ (s'.gpr .r0 != 0) = decide (t + 1 ≠ K.k / 2) :=
  WP.mono (pairBody_ok hp (by omega_using [ht]) h) fun _ ⟨r, z⟩ =>
    ⟨r, by rw [z]; exact decide_eq_decide.mpr ⟨fun e e' => e (by omega_using [e']), fun e e' => e (by omega_using [e'])⟩⟩

theorem pairs_ok {K : KemLay} {L : Lay} {transpose : Bool} {ρ : List Byte} {v : Nat → Poly} {i : Nat}
    {fl : Bool} {s₀ : State} (hp : RowPre K L ρ v i fl s₀) {s : State} (h : RowInv K L transpose ρ v i fl s₀ 0 s) :
    WP isa (K.pairs transpose) s (RowInv K L transpose ρ v i fl s₀ (2 * (K.k / 2))) := by
  unfold KemLay.pairs
  split
  · rename_i hz
    rw [WP.block_nil_iff, hz]; exact h
  · rename_i hz
    exact wp_loop_nz (fun t s => RowInv K L transpose ρ v i fl s₀ (2 * t) s) (N := K.k / 2)
      (by omega_using [hz]) (fun _ ht _ h => pairStep_ok hp ht h) (fun _ h => h) h

theorem tail_ok {K : KemLay} {L : Lay} {transpose : Bool} {ρ : List Byte} {v : Nat → Poly} {i : Nat}
    {fl : Bool} {s₀ : State} (hp : RowPre K L ρ v i fl s₀) {s : State}
    (h : RowInv K L transpose ρ v i fl s₀ (2 * (K.k / 2)) s) :
    WP isa (K.tail transpose) s (RowInv K L transpose ρ v i fl s₀ K.k) := by
  unfold KemLay.tail
  split
  · rename_i hz
    obtain e : 2 * (K.k / 2) = K.k := by omega_using [hz]
    rw [WP.block_nil_iff]; rw [e] at h; exact h
  · rename_i hz
    obtain e : 2 * (K.k / 2) + 1 = K.k := by omega_using [hz]
    exact WP.mono (rowBody_ok hp (by omega_using [e]) h) fun s' ⟨r, _⟩ => by rw [e] at r; exact r

theorem rowSum_ok {K : KemLay} {L : Lay} {transpose : Bool} {ρ : List Byte} {v : Nat → Poly} {i : Nat}
    {fl : Bool} {s₀ : State} (hp : RowPre K L ρ v i fl s₀) :
    WP isa (K.rowSum transpose) s₀ (RowInv K L transpose ρ v i fl s₀ K.k) := by
  have hK := hp.wf
  have lf := row_lf hK
  refine WP.seq (WP.mono (zeroPoly_ok hp.ctx lf.2.2.1) fun s₁ ⟨k₁, z₁⟩ => ?_)
  refine WP.seq (WP.mono (li_ok .r25 (N := 0) (by decide)) fun s₂ ⟨k₂, g₂, m₂⟩ => ?_)
  refine WP.seq (WP.mono (pairs_ok hp ⟨?_, g₂, ?_, by rw [m₂]; exact z₁⟩) fun _ h => tail_ok hp h)
  · exact ((k₁.x _).subL hp.ctx lf.2.2.2.2.2.2.2.2.2.2.2.2).trans
      ((k₂.weaken (by simp)).mono (fun _ h => absurd h List.not_mem_nil))
  · rw [k₂.cs .r24 (by decide) (by decide), k₁.cs .r24 (by decide), hp.r24]
    simp [okRow]

/-! ## `dot` -/

theorem dotArgs_ok {K : KemLay} (hK : K.WF) {s : State} {P : BitVec 64} {j : Nat} (h31 : s.gpr .r31 = P)
    (h25 : s.gpr .r25 = BitVec.ofNat 64 j) :
    WP isa (.block (.addi .r3 .r31 K.oAcc :: slotAt .r4 .r25 (oPoly 0) ++ slotAt .r5 .r25 (oPoly K.k) ++
      ([.addi .r6 .r31 K.oNtt] : List Instr))) s fun s' =>
      Only s s' ∧ s'.gpr .r3 = P + BitVec.ofNat 64 K.oAcc ∧
      s'.gpr .r4 = P + BitVec.ofNat 64 j <<< 10 + BitVec.ofNat 64 (oPoly 0) ∧
      s'.gpr .r5 = P + BitVec.ofNat 64 j <<< 10 + BitVec.ofNat 64 (oPoly K.k) ∧
      s'.gpr .r6 = P + BitVec.ofNat 64 K.oNtt := by
  have e1 : K.oAcc < 32768 := oAcc_lt hK
  have e2 : oPoly K.k < 32768 := oPolyK_lt hK
  have e3 : K.oNtt < 32768 := oNtt_lt hK
  have e4 : oPoly 0 < 32768 := by decide
  prun [slotAt, List.cons_append, List.nil_append, List.append_assoc, e1, e2, e3, e4, h31, h25]
  exact ⟨Only.of_writes rfl rfl rfl rfl (by pres_tac), trivial⟩

/-- What `dot` changes: polynomials `3k + 2` and `3k + 3` (unused), and the working space of the callees. -/
abbrev dotW (K : KemLay) : List (Nat × Nat × Nat) := [(0, K.oAcc, 2048), (0, K.oNtt, 1024)]

/-- After the first `j` products. -/
structure DotInv (K : KemLay) (L : Lay) (a v : Nat → Poly) (s₀ : State) (j : Nat) (s : State) : Prop where
  kx : KeptX [.r25] (L.RL (dotW K)) s₀ s
  r25 : s.gpr .r25 = BitVec.ofNat 64 j
  acc : PolyIs s.mem (L.A 0 K.oAcc) (rowAcc a v j)

/-- The polynomials of the operands apart from what `dot` changes. -/
abbrev DotWVec (K : KemLay) : Prop := ∀ j < 2 * K.k, (dotW K).all (sep0 (oPoly j) 1024) = true

theorem dotW_vec {K : KemLay} (hK : K.WF) : DotWVec K :=
  (by decide : ∀ k < 5, DotWVec (kOf k)) K.k (by have := hK.k4; omega_using [this])

/-- In `dotBody`, after the product, added to the sum. -/
structure DC (K : KemLay) (L : Lay) (a v : Nat → Poly) (s₀ : State) (j : Nat) (s : State) : Prop where
  kx : KeptX [.r25] (L.RL (dotW K)) s₀ s
  r25 : s.gpr .r25 = BitVec.ofNat 64 j
  acc : PolyIs s.mem (L.A 0 K.oAcc) (rowAcc a v (j + 1))

section
variable {K : KemLay} (hK : K.WF) {L : Lay} {a v : Nat → Poly} {s₀ : State} (hc₀ : Ctx L s₀)
    (ha : ∀ j < K.k, PolyIs s₀.mem (L.A 0 (oPoly j)) (a j))
    (hv : ∀ j < K.k, PolyIs s₀.mem (L.A 0 (oPoly (K.k + j))) (v j))
    {j : Nat} (hj : j < K.k) {s : State} (h : DotInv K L a v s₀ j s)
include hK hc₀ ha hv hj h

omit ha hv in
theorem dot1_ok : WP isa (.block (.addi .r3 .r31 K.oAcc :: slotAt .r4 .r25 (oPoly 0) ++
      slotAt .r5 .r25 (oPoly K.k) ++ ([.addi .r6 .r31 K.oNtt] : List Instr))) s fun s₁ =>
      Only s s₁ ∧ s₁.gpr .r3 = L.A 0 K.oAcc ∧
      s₁.gpr .r4 = L.A 0 (oPoly j) ∧ s₁.gpr .r5 = L.A 0 (oPoly (K.k + j)) ∧ s₁.gpr .r6 = L.A 0 K.oNtt := by
  have hc := h.kx.ctx (by decide) hc₀
  have eo : oPoly (K.k + j) = oPoly K.k + 1024 * j := by simp only [oPoly]; omega_using []
  have eo' : oPoly j = oPoly 0 + 1024 * j := by simp only [oPoly]; try omega
  refine WP.mono (dotArgs_ok hK hc.r31 h.r25) fun s₁ ⟨o₁, m3, m4, m5, m6⟩ => ⟨o₁, m3, ?_, ?_, m6⟩
  · rw [m4, slot_eq _ (by offs), ← eo']
  · rw [m5, slot_eq _ (by offs), ← eo]

theorem dot2_ok {s₁ : State} (o₁ : Only s s₁) (m3 : s₁.gpr .r3 = L.A 0 K.oAcc)
    (m4 : s₁.gpr .r4 = L.A 0 (oPoly j)) (m5 : s₁.gpr .r5 = L.A 0 (oPoly (K.k + j)))
    (m6 : s₁.gpr .r6 = L.A 0 K.oNtt) : WP isa callMulAdd s₁ (DC K L a v s₀ j) := by
  have hL := hc₀.ok
  have hc := h.kx.ctx (by decide) hc₀
  have as : PolyIs s.mem (L.A 0 (oPoly j)) (a j) :=
    Lay.polyIs_keep hL h.kx.frame (hc₀.sepAll0 (by offs) (dotW_vec hK j (by omega_using [hj]))) (ha j hj)
  have vs : PolyIs s.mem (L.A 0 (oPoly (K.k + j))) (v j) :=
    Lay.polyIs_keep hL h.kx.frame (hc₀.sepAll0 (by offs) (dotW_vec hK (K.k + j) (by omega_using [hj]))) (hv j hj)
  have hc₁ := hc.only o₁
  refine mulL hL m3 m4 m5 m6 (hc.sep00 (by offs) (by offs) (by offs)) (hc.sep00 (by offs) (by offs) (by offs))
    (hc.sep00 (by offs) (by offs) (by offs)) (hc.sep00 (by offs) (by offs) (by offs))
    (hc.sep00 (by offs) (by offs) (by offs)) hc₁.cw (mem_rd_wr hc₁.cw) (mem_rd_wr hc₁.cw) hc₁.cw
    (by rw [o₁.mem]; exact h.acc) (by rw [o₁.mem]; exact as) (by rw [o₁.mem]; exact vs) fun s₂ k₂ p₂ => ⟨?_, ?_, p₂⟩
  · exact h.kx.trans ((o₁.x _ _).trans ((k₂.x _).subL hc₀ (by kdecide)))
  · rw [k₂.cs .r25 (by decide), o₁.cs .r25 (by decide), h.r25]

omit hc₀ ha hv h in
theorem dot5_ok {s₄ : State} (r : DC K L a v s₀ j s₄) :
    WP isa (.block (count .r25 K.k)) s₄ fun s' =>
      DotInv K L a v s₀ (j + 1) s' ∧ (s'.gpr .r0 != 0) = decide (j + 1 ≠ K.k) := by
  have k4 := hK.k4
  exact WP.mono (count_ok (by decide) (by omega_using [hj, k4]) (by omega_using [k4]) r.r25) fun s' ⟨k', g', z'⟩ =>
    ⟨⟨r.kx.trans (k'.mono (fun _ h => absurd h List.not_mem_nil)), g',
      polyIs_frame k'.frame (fun _ h => absurd h List.not_mem_nil) r.acc⟩, z'⟩

end

theorem dotBody_ok {K : KemLay} (hK : K.WF) {L : Lay} {a v : Nat → Poly} {s₀ : State} (hc₀ : Ctx L s₀)
    (ha : ∀ j < K.k, PolyIs s₀.mem (L.A 0 (oPoly j)) (a j))
    (hv : ∀ j < K.k, PolyIs s₀.mem (L.A 0 (oPoly (K.k + j))) (v j))
    {j : Nat} (hj : j < K.k) {s : State} (h : DotInv K L a v s₀ j s) :
    WP isa K.dotBody s fun s' => DotInv K L a v s₀ (j + 1) s' ∧ (s'.gpr .r0 != 0) = decide (j + 1 ≠ K.k) :=
  WP.seq (WP.mono (dot1_ok hK hc₀ hj h) fun _ ⟨o₁, m3, m4, m5, m6⟩ =>
    WP.seq (WP.mono (dot2_ok hK hc₀ ha hv hj h o₁ m3 m4 m5 m6) fun _ r₂ => dot5_ok hK hj r₂))

theorem dot_ok {K : KemLay} (hK : K.WF) {L : Lay} {a v : Nat → Poly} {s₀ : State} (hc₀ : Ctx L s₀)
    (ha : ∀ j < K.k, PolyIs s₀.mem (L.A 0 (oPoly j)) (a j))
    (hv : ∀ j < K.k, PolyIs s₀.mem (L.A 0 (oPoly (K.k + j))) (v j)) :
    WP isa K.dot s₀ fun s => KeptX [.r25] (L.RL (dotW K)) s₀ s ∧
      PolyIs s.mem (L.A 0 K.oAcc) (VG.Proof.MlKem.KPke.dotK a v K.k) := by
  refine WP.seq (WP.mono (zeroPoly_ok hc₀ (by offs)) fun s₁ ⟨k₁, z₁⟩ => ?_)
  refine WP.seq (WP.mono (li_ok .r25 (N := 0) (by decide)) fun s₂ ⟨k₂, g₂, m₂⟩ => ?_)
  refine wp_loop_nz (DotInv K L a v s₀) (N := K.k) (by have := hK.k1; omega_using [this])
    (fun j hj s h => dotBody_ok hK hc₀ ha hv hj h)
    (fun _ h => ⟨h.kx, by rw [← rowAcc_eq]; exact h.acc⟩)
    ⟨((k₁.x _).subL hc₀ (by kdecide)).trans (k₂.mono (fun _ h => absurd h List.not_mem_nil)), g₂,
      by rw [m₂]; exact z₁⟩

end VG.Proof.MlKem.PPC64LE
