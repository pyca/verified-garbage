module

public import VerifiedGarbage.Proof.Bignum.X86.PrecomputedInputs
public import VerifiedGarbage.Proof.Bignum.X86.PrecomputedRt.Correct
public import VerifiedGarbage.Proof.Bignum.X86.PublicArgumentTiming
public import VerifiedGarbage.Proof.Bignum.X86.PublicEntryTiming
public import VerifiedGarbage.Proof.Bignum.X86.PublicRt.TimeExp
public import VerifiedGarbage.Proof.Framework.CallLay
public import VerifiedGarbage.Proof.Rsa.Contract
public import VerifiedGarbage.Spec.Rsa.Contract
public import VerifiedGarbage.TCB.Artifact
public import VerifiedGarbage.TCB.X86.Isa
import VerifiedGarbage.Proof.Bignum.Octets
import VerifiedGarbage.Proof.Bignum.WordsFrame
import VerifiedGarbage.Proof.Bignum.X86.ExponentCheckTiming
import VerifiedGarbage.Proof.Bignum.X86.PrecomputedResources
import VerifiedGarbage.Proof.Bignum.X86.PublicArgs
import VerifiedGarbage.Proof.Bignum.X86.PublicRt.Exponentiate
import VerifiedGarbage.Proof.Dsa.X86.TimingBlocks
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.RelCTAssoc
import VerifiedGarbage.Proof.Framework.X86.RelCT
meta import VerifiedGarbage.Proof.Bignum.X86.PrecomputedRt.Correct
meta import VerifiedGarbage.Proof.Bignum.X86.PublicArgumentTiming
meta import VerifiedGarbage.Proof.Bignum.X86.PublicRt.TimeExp
meta import VerifiedGarbage.Proof.Rsa.Contract
meta import VerifiedGarbage.TCB.Artifact
meta import VerifiedGarbage.TCB.X86.Isa

/-! # The trace of the exponentiation of public RSA at a run-time width

What the exponentiation needs of a run and leaves (`ExpIn`, `ExpOut`); runs
from the same exponent leak the same traces (`seed_relCT`,
`exponentiate_relCT`).
-/

@[expose] public section

namespace VG.Proof.Bignum.X86.PublicRt

open VG VG.X86 VG.X86.Wp VG.Impl.Mont.X86 VG.Impl.Bignum.X86 VG.Impl.Bignum.X86.PublicRt VG.Proof.Mont
open VG.Proof.Mont.X86 VG.Proof.Mont.X86.Rt VG.Proof.Bignum.X86

section
variable {base : Addr} {bytes len : Nat} {args : Nat → BitVec 32}

/-- What the exponentiation needs of a run: `Env`, the arguments apart, `esp`, one and `R² mod M` below `M`,
and the exponent `k` at 128. -/
def ExpIn (base : Addr) (bytes len : Nat) (args : Nat → BitVec 32) (sp : BitVec 32) (M k : Nat) (s : State) : Prop :=
  Env base bytes len args M s ∧ ArgsOk s ∧ s.gpr .esp = sp ∧
    val32 s.mem base (numAt len 3) (nw len) < M ∧ val32 s.mem base (numAt len 4) (nw len) < M ∧
    val32 s.mem base 128 2 = k

/-- After the exponentiation. -/
def ExpOut (base : Addr) (bytes len : Nat) (args : Nat → BitVec 32) (sp : BitVec 32) (s : State) : Prop :=
  ∃ M, Env base bytes len args M s ∧ ArgsOk s ∧ s.gpr .esp = sp

/-- Seeding branches only on the public exponent; copying reads no secret addresses. -/
theorem seed_relCT (hbytes : bytes = (args 9).toNat * 8) (sp : BitVec 32) (k : Nat) :
    RelCT isa (Both fun s => ∃ M, St base bytes len args sp M k s) seed
      (Both fun s => ∃ M, St base bytes len args sp M (k - k % 2) s) := by
  apply relCT_both
  · unfold seed
    refine VG.RelCT.seq (taint_both (F := fun s => (∃ M, St base bytes len args sp M k s) ∧
        s.zf = some (decide (k % 2 = 0))) (fun _ _ ⟨_, S₁⟩ ⟨_, S₂⟩ => S₁.agree S₂) (.block [])
      (by taint_decide) fun _ ⟨M, S⟩ => WP.mono (bit_st sp S) fun _ ⟨h, z⟩ => ⟨⟨M, h⟩, z⟩) ?_
    refine VG.RelCT.ite (M := isa) (c := .e) (fun _ _ h => h.1.2.trans h.2.2.symm) ?_ ?_
    · exact ((mul_relCT hbytes sp (o := 2) (a := 4) (b := 3) (by decide) (by decide) (by decide) (by decide)
        (by taint_decide)).mono (by
          rintro s t ⟨⟨⟨⟨M₁, S₁⟩, _⟩, ⟨⟨M₂, S₂⟩, _⟩⟩, _⟩
          exact ⟨S₁.2.2.1, S₂.2.2.1, ⟨⟨M₁, S₁.1, S₁.2.2.2.2.1⟩, S₁.2.1⟩,
            ⟨⟨M₂, S₂.1, S₂.2.2.2.2.1⟩, S₂.2.1⟩⟩) fun _ _ h => h)
    · exact RelCT.taint (A := taint) τA (by
        rintro s t ⟨⟨⟨⟨_, S₁⟩, _⟩, ⟨⟨_, S₂⟩, _⟩⟩, _⟩
        exact S₁.agree S₂) (hc := VG.Taint.hintOf taint τA (.seq seedCopy (.block seedConsume)))
        (by taint_decide)
  · rintro s ⟨M, E, A, sp₀, X, O, W⟩
    exact WP.mono (seed_ok E hbytes X O) fun t ⟨Et, _, K, _, V, Wt, _⟩ =>
      ⟨M, Et, A.keep K (by decide), (K.1 _ (by decide)).trans sp₀,
        by rw [V 1 (by decide) (by decide)]; exact X,
        by rw [V 3 (by decide) (by decide)]; exact O, by rw [Wt, W]⟩

/-- Runs from the same exponent `k` leak the same traces. -/
theorem exponentiate_relCT (hbytes : bytes = (args 9).toNat * 8) (sp : BitVec 32) (k : Nat) :
    RelCT isa (Both fun s => ∃ M, ExpIn base bytes len args sp M k s) exponentiate
      (Both (ExpOut base bytes len args sp)) := by
  unfold exponentiate
  refine VG.RelCT.seq (relCT_both (F := fun s => ∃ M, St base bytes len args sp M k s)
    ((mul_relCT hbytes sp (o := 1) (a := 1) (b := 4) (by decide) (by decide) (by decide) (by decide)
      (by taint_decide)).mono (fun _ _ ⟨⟨_, X₁⟩, ⟨_, X₂⟩⟩ =>
        ⟨X₁.2.2.1, X₂.2.2.1, ⟨⟨_, X₁.1, X₁.2.2.2.2.1⟩, X₁.2.1⟩, ⟨⟨_, X₂.1, X₂.2.2.2.2.1⟩, X₂.2.1⟩⟩) fun _ _ h => h)
    fun _ ⟨M, E, A, sp₀, O, T, W⟩ => WP.mono (mulKeep_ok E A hbytes (o := 1) (a := 1) (b := 4) (by decide)
      (by decide) (by decide) (by decide) T) fun _ ⟨Eu, Au, K, L, V, Wu⟩ => ⟨M, Eu, Au, (K.1 _ (by decide)).trans sp₀,
        L, by rw [V 3 (by decide) (by decide)]; exact O, Wu.trans W⟩) ?_
  refine VG.RelCT.seq (seed_relCT hbytes sp k) ?_
  refine VG.RelCT.seq (sparseLoop_relCT sp hbytes (k - k % 2)) ?_
  exact relCT_both ((mul_relCT hbytes sp (o := 2) (a := 2) (b := 3) (by decide) (by decide) (by decide) (by decide)
      (by taint_decide)).mono (fun _ _ ⟨⟨_, S₁⟩, ⟨_, S₂⟩⟩ =>
        ⟨S₁.2.2.1, S₂.2.2.1, ⟨⟨_, S₁.1, S₁.2.2.2.2.1⟩, S₁.2.1⟩, ⟨⟨_, S₂.1, S₂.2.2.2.2.1⟩, S₂.2.1⟩⟩) fun _ _ h => h)
    fun _ ⟨M, E, A, sp₀, _, O, _⟩ => WP.mono (mulKeep_ok E A hbytes (o := 2) (a := 2) (b := 3) (by decide)
      (by decide) (by decide) (by decide) O) fun _ ⟨Eu, Au, K, _⟩ => ⟨M, Eu, Au, (K.1 _ (by decide)).trans sp₀⟩

end

end VG.Proof.Bignum.X86.PublicRt

end

/-! # The trace of precomputed public RSA at a run-time width, from the values to the result

The copies and checks, the failure, `applyPrefix` and the output are checked
by the taint analysis (`τA`), the exponentiation related by
`exponentiate_relCT` from the same exponent, on runs narrowed to the output and the working space
(`sized_relCT`); the checks' outcome agrees as the values of `pre` do. The
runs from the states themselves leak the same traces (`sizedNarrow_relCT`).
-/

@[expose] public section

namespace VG.Proof.Bignum.X86.PrecomputedRt

open VG VG.X86 VG.X86.Wp VG.Impl.Mont.X86 VG.Impl.Bignum.X86 VG.Impl.Bignum.X86.PublicRt
open VG.Impl.Bignum.X86.PrecomputedRt VG.Proof.Mont VG.Proof.Mont.X86 VG.Proof.Mont.X86.Rt
open VG.Proof.Bignum.X86 VG.Proof.Bignum.X86.PublicRt

section
variable {base : Addr} {bytes len : Nat} {args : Nat → BitVec 32}

/-- What `sized`'s narrowed runs need of a run. -/
def SIn (base : Addr) (bytes len : Nat) (args : Nat → BitVec 32) (sp : BitVec 32) (s : State) : Prop :=
  RtIn base bytes len args s ∧ PreIn base bytes len args s ∧ Room base bytes args s ∧ ArgsOk s ∧ s.gpr .esp = sp

/-- The modulus `pre` holds. -/
abbrev preM (len : Nat) (args : Nat → BitVec 32) (s : State) : Nat := val32 s.mem (byteAddr (args 2)) 0 (nw len)

/-- The `R² mod M` `pre` holds. -/
abbrev preT (len : Nat) (args : Nat → BitVec 32) (s : State) : Nat :=
  val32 s.mem (byteAddr (args 2)) (wb len) (nw len)

theorem SIn.agree {sp : BitVec 32} {s t : State} (S₁ : SIn base bytes len args sp s)
    (S₂ : SIn base bytes len args sp t) : VG.X86.Taint.Agree τA s t :=
  agreeA S₁.1 S₂.1 S₁.2.2.2.1 S₂.2.2.2.1 (S₁.2.2.2.2.trans S₂.2.2.2.2.symm)

theorem SIn.keep {sp : BitVec 32} {s t : State} (S : SIn base bytes len args sp s) {rs : List Reg}
    (K : Keeps rs s t) (di : .edi ∉ rs) (sp' : .esp ∉ rs) (O : Outside base 0 bytes s.mem t.mem) :
    SIn base bytes len args sp t :=
  ⟨S.1.keep K di sp' O, S.2.1.keep K, S.2.2.1.keep K sp', S.2.2.2.1.keep K sp', (K.1 _ sp').trans S.2.2.2.2⟩

/-- After the copies and the checks, from `σ`. -/
def KeyOut (base : Addr) (bytes len : Nat) (args : Nat → BitVec 32) (sp : BitVec 32) (σ s : State) : Prop :=
  SIn base bytes len args sp s ∧ s.zf = some (!Accepted (preM len args σ) (preT len args σ)) ∧
    val32 s.mem base (numAt len 0) (nw len) = preM len args σ ∧
    val32 s.mem base (numAt len 4) (nw len) = preT len args σ ∧ val32 s.mem base (numAt len 3) (nw len) = 1 ∧
    val32 s.mem base 128 2 = val32 σ.mem base 128 2

theorem keyChecks_ok {sp : BitVec 32} {σ : State} (S : SIn base bytes len args sp σ) :
    WP isa (.seq importKey checks) σ (KeyOut base bytes len args sp σ) := by
  have h := S.1
  have nw' := h.scratch.nowrap
  have wbe := wb_eq len
  have f7 := h.fits (j := 7) (by decide)
  have wl := wb_ge h.lower
  refine WP.seq (WP.mono (importKey_ok h S.2.1) fun u ⟨V0, V4, V3, O₁, K₁⟩ => ?_)
  have O₁' : Outside base 0 bytes σ.mem u.mem := O₁.mono (by simp only [numOff]; omega_using []) (by
    have := (h.fits (j := 5) (by decide)).2; simp only [numAt, numOff] at this ⊢; omega_using [this])
  have Su := S.keep K₁ (by decide) (by decide) O₁'
  refine WP.mono (checks_ok Su.1 V3) fun v ⟨Z, O₂, K₂⟩ => ?_
  simp only [checkOffset] at O₂
  have O₂' : Outside base 0 bytes u.mem v.mem := O₂.mono (by omega_using []) (by
    have := (h.fits (j := 0) (by decide)).1; simp only [numAt, numOff] at this; omega_using [this])
  have uv : ∀ j, j ≤ 4 → val32 v.mem base (numAt len j) (nw len) = val32 u.mem base (numAt len j) (nw len) :=
    fun j hj => VG.Proof.Mont.Outside.val32 O₂ (.inr (by simp only [numAt, numOff]; omega_using [])) (by
      have := (h.fits (j := j) (by omega_using [hj])).1; simp only [nw, wb] at *; omega_using [nw', this])
  exact ⟨Su.keep K₂ (by decide) (by decide) O₂', by rw [Z, V0, V4], by rw [uv 0 (by decide), V0],
    by rw [uv 4 (by decide), V4], by rw [uv 3 (by decide), V3],
    by rw [VG.Proof.Mont.Outside.val32 O₂ (.inl (by decide)) (by decide), O₁.val32 (.inl (by simp only [numOff]; omega_using [])) (by decide)]⟩

theorem sized_relCT (hbytes : bytes = (args 9).toNat * 8) (sp : BitVec 32) :
    RelCT isa (fun s t => SIn base bytes len args sp s ∧ SIn base bytes len args sp t ∧
      preM len args s = preM len args t ∧ preT len args s = preT len args t ∧
      val32 s.mem base 128 2 = val32 t.mem base 128 2) PrecomputedRt.sized
      fun _ _ => True := by
  unfold PrecomputedRt.sized
  apply VG.RelCT.assoc
  refine VG.RelCT.seq ((RelCT.taint (A := taint) τA (fun _ _ ⟨S₁, S₂, _⟩ => S₁.agree S₂)
    (hc := VG.Taint.hintOf taint τA (.seq importKey checks)) (by taint_decide)).wpDep
    (F := KeyOut base bytes len args sp) fun _ _ ⟨S₁, S₂, _⟩ => ⟨keyChecks_ok S₁, keyChecks_ok S₂⟩) ?_
  refine VG.RelCT.ite (fun s t ⟨_, σ₁, σ₂, ⟨_, _, eM, eT, _⟩, F₁, F₂⟩ => by
    show s.zf = t.zf; rw [F₁.2.1, F₂.2.1, eM, eT]) ?_ ?_
  · exact RelCT.taint (A := taint) τA (fun _ _ ⟨⟨_, _, _, _, F₁, F₂⟩, _⟩ => F₁.1.agree F₂.1)
      (hc := VG.Taint.hintOf taint τA PublicFn.failure) (by taint_decide)
  · unfold applyInput
    have pre : ∀ k s, (∃ σ, KeyOut base bytes len args sp σ s ∧ Accepted (preM len args σ) (preT len args σ) = true) ∧
        val32 s.mem base 128 2 = k → WP isa applyPrefix s fun u => ∃ M, ExpIn base bytes len args sp M k u := by
      rintro k s ⟨⟨σ, ⟨⟨h, _, X, A, sp₀⟩, _, N, T, O, _⟩, acc⟩, W⟩
      simp only [Accepted, Bool.and_eq_true, decide_eq_true_eq] at acc
      obtain ⟨⟨hM1, hTM⟩, odd⟩ := acc
      refine WP.mono (applyPrefix_ok h X.room X.top N odd W rfl) fun u ⟨E, _, T₄, One₄, _, W₄, _, K⟩ =>
        ⟨_, E, A.keep K (by decide), (K.1 _ (by decide)).trans sp₀, by rw [One₄, O]; exact hM1,
          by rw [T₄, T]; exact hTM, W₄⟩
    have core : ∀ k, RelCT isa (Both fun s => (∃ σ, KeyOut base bytes len args sp σ s ∧
        Accepted (preM len args σ) (preT len args σ) = true) ∧ val32 s.mem base 128 2 = k)
        (.seq applyPrefix (.seq exponentiate (.seq maskOut write))) fun _ _ => True := fun k =>
      VG.RelCT.seq (taint_both (fun _ _ ⟨⟨_, K₁, _⟩, _⟩ ⟨⟨_, K₂, _⟩, _⟩ => K₁.1.agree K₂.1)
        (VG.Taint.hintOf taint τA applyPrefix) (by taint_decide) (pre k))
        (VG.RelCT.seq (exponentiate_relCT hbytes sp k)
          (RelCT.taint (A := taint) τA (fun _ _ ⟨⟨_, E₁, A₁, sp₁⟩, ⟨_, E₂, A₂, sp₂⟩⟩ =>
            agreeA E₁.pi E₂.pi A₁ A₂ (sp₁.trans sp₂.symm)) (hc := VG.Taint.hintOf taint τA (.seq maskOut write))
            (by taint_decide)))
    rintro s t tr ur sf tf ⟨⟨_, σ₁, σ₂, ⟨_, _, eM, eT, eE⟩, F₁, F₂⟩, ev⟩ E F
    have z : s.zf = some false := ev
    rw [F₁.2.1] at z
    have acc : Accepted (preM len args σ₁) (preT len args σ₁) = true := by simpa using z
    exact core (val32 s.mem base 128 2) _ _ _ _ _ _ ⟨⟨⟨σ₁, F₁, acc⟩, rfl⟩,
      ⟨⟨σ₂, F₂, by rw [← eM, ← eT]; exact acc⟩, by rw [F₂.2.2.2.2.2, F₁.2.2.2.2.2, eE]⟩⟩ E F

/-- The permissions of `sized`'s narrowed runs: everything readable, the output and the working space
writable. -/
abbrev narrowW (base : Addr) (bytes len : Nat) (args : Nat → BitVec 32) : List Region :=
  [⟨byteAddr (args 0), len⟩, ⟨base, bytes⟩]

/-- The exponent saved at 128 and valid. -/
def ExpAt (base : Addr) (args : Nat → BitVec 32) (s : State) : Prop :=
  val32 s.mem base 128 2 = Spec.Rsa.os2ip (Spec.Rsa.bytesAt s.mem (byteAddr (args 4)) (args 5).toNat) ∧
    Spec.Rsa.exponentValid (Spec.Rsa.os2ip (Spec.Rsa.bytesAt s.mem (byteAddr (args 4)) (args 5).toNat)) = true

/-- What the runs of `sized` from the states themselves need: what the narrowed runs need, the arguments
apart from the output and the working space. -/
def SAt (base : Addr) (bytes len : Nat) (args : Nat → BitVec 32) (sp : BitVec 32) (s : State) : Prop :=
  PrecomputedInputs base bytes len args s ∧ Room base bytes args s ∧ s.gpr .esp = sp ∧ ExpAt base args s ∧
    Region.Disjoint ⟨(s.gpr .esp).setWidth 64, 44⟩ ⟨byteAddr (args 0), len⟩ ∧
    Region.Disjoint ⟨(s.gpr .esp).setWidth 64, 44⟩ ⟨base, bytes⟩

theorem narrow_inputs {sp : BitVec 32} {s : State} (S : SAt base bytes len args sp s) :
    PrecomputedInputs base bytes len args (s.withRegions (s.rd ++ s.wr) (narrowW base bytes len args)) := by
  obtain ⟨h, -, -, -, -, -⟩ := S
  refine ⟨⟨h.scratch.edi, by simp, h.scratch.nowrap, h.scratch.stk⟩, h.lower, h.upper, h.space,
    fun i hi => ⟨⟨?_, (h.stack i hi).stack.apart⟩, (h.stack i hi).value⟩, h.outLen, h.preLen, h.inLen,
    h.ePositive, h.eBound, h.outFit, h.preFit, h.eFit, h.inFit,
    ⟨_, List.mem_cons_self .., Region.contains_self _ _⟩, ?_, ?_, ?_, h.outApart, h.preApart, h.eApart,
    h.inApart⟩
  · obtain ⟨r, hr, hc⟩ := (h.stack i hi).stack.read
    exact ⟨r, List.mem_append_left _ hr, hc⟩
  · obtain ⟨r, hr, hc⟩ := h.preRead; exact ⟨r, List.mem_append_left _ hr, hc⟩
  · obtain ⟨r, hr, hc⟩ := h.eRead; exact ⟨r, List.mem_append_left _ hr, hc⟩
  · obtain ⟨r, hr, hc⟩ := h.inRead; exact ⟨r, List.mem_append_left _ hr, hc⟩

theorem narrow_in {sp : BitVec 32} {s : State} (S : SAt base bytes len args sp s) :
    SIn base bytes len args sp (s.withRegions (s.rd ++ s.wr) (narrowW base bytes len args)) := by
  have h := narrow_inputs S
  obtain ⟨-, X, sp₀, -, Do, Ds⟩ := S
  refine ⟨h.rt, h.pre, ⟨X.hbase, X.hbytes, X.room, X.top⟩, ⟨X.top, ?_⟩, sp₀⟩
  intro r hr
  simp only [State.withRegions, narrowW, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact Do
  · exact Ds

theorem sizedNarrow_relCT (hbytes : bytes = (args 9).toNat * 8)
    (sp : BitVec 32) : RelCT isa (fun s t => SAt base bytes len args sp s ∧ SAt base bytes len args sp t ∧
      preM len args s = preM len args t ∧ preT len args s = preT len args t ∧
      val32 s.mem base 128 2 = val32 t.mem base 128 2) PrecomputedRt.sized
      fun _ _ => True := by
  refine relCT_narrow (fun s => s.rd ++ s.wr) (fun _ => narrowW base bytes len args)
    (fun s₁ s₂ ⟨S₁, S₂, eM, eT, eE⟩ => ?_) (sized_relCT (base := base) (len := len) hbytes sp)
  have cov : ∀ {s : State}, SAt base bytes len args sp s → Covers (narrowW base bytes len args) s.wr := by
    intro s S
    rintro a n ⟨r, hr, hc⟩
    simp only [narrowW, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact Covers.one S.1.outWrite a n ⟨_, List.mem_singleton_self _, hc⟩
    · exact ⟨_, S.1.scratch.wr, hc⟩
  have wp : ∀ {s : State}, SAt base bytes len args sp s →
      ∃ F, WP isa PrecomputedRt.sized (s.withRegions (s.rd ++ s.wr) (narrowW base bytes len args)) F := by
    intro s S
    have h := narrow_inputs S
    obtain ⟨-, X, -, ⟨E, V⟩, -⟩ := S
    exact ⟨_, sized_ok h ⟨X.hbase, X.hbytes, X.room, X.top⟩ E V⟩
  exact ⟨Covers.append_left (Covers.refl _) (Covers.right (cov S₁)), cov S₁,
    Covers.append_left (Covers.refl _) (Covers.right (cov S₂)), cov S₂, wp S₁, wp S₂,
    narrow_in S₁, narrow_in S₂, eM, eT, eE⟩

end

end VG.Proof.Bignum.X86.PrecomputedRt

end

/-! # Relate two calls with the same public lengths and pointers -/

@[expose] public section
namespace VG.Proof.Bignum.X86
open VG VG.X86 VG.Proof.Mont VG.Proof.Mont.X86

structure PrecomputedPair (base : Addr) (bytes len : Nat) (args : Nat → BitVec 32) (s t : State) : Prop where
  left : PrecomputedInputs base bytes len args s
  right : PrecomputedInputs base bytes len args t
  sp : s.gpr .esp = t.gpr .esp

theorem PrecomputedPair.agree {base : Addr} {bytes len : Nat} {args : Nat → BitVec 32} {s t : State}
    (H : PrecomputedPair base bytes len args s t) : VG.X86.Taint.Agree argumentTaint s t := by
  apply agree_regs (rs := [.edi, .esp])
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · apply BitVec.eq_of_toNat_eq
    exact H.left.scratch.edi_toNat.trans H.right.scratch.edi_toNat.symm
  · exact H.sp

end VG.Proof.Bignum.X86

end

/-! ### `Bignum.X86.PrecomputedFailureTiming`, which the modules that import this one used -/

section

/-! # Invalid public keys clear a public-length output with a fixed trace -/

@[expose] public section
namespace VG.Proof.Bignum.X86
open VG VG.X86 VG.Impl.Bignum.X86 VG.Proof.Dsa.X86

theorem precomputedFailure_relCT (base : Addr) (bytes len : Nat) (args : Nat → BitVec 32) :
    RelCT isa (PrecomputedPair base bytes len args) PublicFn.failure (fun _ _ => True) := by
  have Zero : RelCT isa (VG.X86.Taint.Agree loadTaint) (.block [.mov .eax (.imm 0)])
      (VG.X86.Taint.Agree loadTaint) := checkedProgramChange (hint := .block []) rfl rfl
  have Head := VG.RelCT.block_append (VG.RelCT.seq (loadArguments_relCT 0 1 (args 0) (args 1)) Zero)
  have Loop : RelCT isa (VG.X86.Taint.Agree loadTaint) (.loop (.block PublicFn.clearStep) .ne)
      (fun _ _ => True) := by
    apply RelCT.taint (A := taint) loadTaint (fun _ _ h => h)
      (hc := VG.Taint.hintOf taint loadTaint (.loop (.block PublicFn.clearStep) .ne))
    rfl
  apply (VG.RelCT.seq Head Loop).mono
  · intro s t H
    exact ⟨H.agree, (H.left.stack 0 (by decide)).readSrc, (H.right.stack 0 (by decide)).readSrc,
      (H.left.stack 1 (by decide)).readSrc, (H.right.stack 1 (by decide)).readSrc⟩
  · exact fun _ _ h => h

end VG.Proof.Bignum.X86

end

end

/-! ### `Bignum.X86.PrecomputedExponentTiming`, which the modules that import this one used -/

section

/-! # Public exponent argument loading and scanning share a common trace -/

@[expose] public section
namespace VG.Proof.Bignum.X86
open VG VG.X86 VG.Impl.Bignum.X86 VG.Proof.Mont.X86 VG.Proof.Dsa.X86

theorem precomputedExponent_trace {base : Addr} {bytes len : Nat} {args : Nat → BitVec 32} {s t : State}
    (H : PrecomputedPair base bytes len args s t)
    (same : Spec.Rsa.bytesAt s.mem (byteAddr (args 4)) (args 5).toNat =
      Spec.Rsa.bytesAt t.mem (byteAddr (args 4)) (args 5).toNat)
    {tr ur : List Leak} {sf tf : State}
    (E : Exec isa PublicFn.scanExponent s tr sf) (F : Exec isa PublicFn.scanExponent t ur tf) : tr = ur := by
  cases E with
  | seq E1 E2 =>
    cases F with
    | seq F1 F2 =>
      have T1 := (loadArguments_relCT 4 5 (args 4) (args 5) _ _ _ _ _ _
        ⟨H.agree, (H.left.stack 4 (by decide)).readSrc, (H.right.stack 4 (by decide)).readSrc,
          (H.left.stack 5 (by decide)).readSrc, (H.right.stack 5 (by decide)).readSrc⟩ E1 F1).1
      obtain ⟨Ps, Cs, Ms, Ks⟩ := wp_result (argumentPair_ok (by decide) (by decide)
        (H.left.stack 4 (by decide)).readSrc (H.left.stack 5 (by decide)).readSrc) E1
      obtain ⟨Pt, Ct, Mt, Kt⟩ := wp_result (argumentPair_ok (by decide) (by decide)
        (H.right.stack 4 (by decide)).readSrc (H.right.stack 5 (by decide)).readSrc) F1
      have T2 := exponentCheck_trace (ep := args 4)
        (eb := Spec.Rsa.bytesAt s.mem (byteAddr (args 4)) (args 5).toNat)
        (by rw [bytesAt_length]; exact H.left.ePositive)
        (by rw [bytesAt_length]; exact (args 5).isLt)
        (by rw [bytesAt_length]; exact H.left.eFit)
        (by rw [bytesAt_length, Ks.2.1, Ks.2.2]; exact H.left.eRead)
        (by rw [bytesAt_length, Kt.2.1, Kt.2.2]; exact H.right.eRead)
        (by intro i hi; rw [Ms]; simp only [Spec.Rsa.bytesAt, List.getElem_map, List.getElem_range])
        (by
          intro i hi
          rw [Mt]
          have Eq := List.getElem_of_eq same hi
          simpa only [Spec.Rsa.bytesAt, List.getElem_map, List.getElem_range] using Eq.symm)
        Ps Pt (by rw [bytesAt_length, BitVec.ofNat_toNat]; exact Cs)
        (by rw [bytesAt_length, BitVec.ofNat_toNat]; exact Ct) E2 F2
      rw [T1, T2]

end VG.Proof.Bignum.X86

end

end

/-! # Only the ten signature arguments determine public-call resources -/

@[expose] public section
namespace VG.Proof.Bignum.X86
open VG VG.X86

theorem PrecomputedInputs.argsEq {base : Addr} {bytes len : Nat} {args other : Nat → BitVec 32} {s : State}
    (H : PrecomputedInputs base bytes len args s) (eq : ∀ i < 10, args i = other i) :
    PrecomputedInputs base bytes len other s := by
  have H0 := eq 0 (by decide)
  have H1 := eq 1 (by decide)
  have H2 := eq 2 (by decide)
  have H3 := eq 3 (by decide)
  have H4 := eq 4 (by decide)
  have H5 := eq 5 (by decide)
  have H6 := eq 6 (by decide)
  have H7 := eq 7 (by decide)
  refine ⟨H.scratch, H.lower, H.upper, H.space, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi; rw [← eq i hi]; exact H.stack i hi
  · rw [← H1]; exact H.outLen
  · rw [← H3]; exact H.preLen
  · rw [← H7]; exact H.inLen
  · rw [← H5]; exact H.ePositive
  · rw [← H5]; exact H.eBound
  · rw [← H0]; exact H.outFit
  · rw [← H2]; exact H.preFit
  · rw [← H4, ← H5]; exact H.eFit
  · rw [← H6]; exact H.inFit
  · rw [← H0]; exact H.outWrite
  · rw [← H2]; exact H.preRead
  · rw [← H4, ← H5]; exact H.eRead
  · rw [← H6]; exact H.inRead
  · rw [← H0]; exact H.outApart
  · rw [← H2]; exact H.preApart
  · rw [← H4, ← H5]; exact H.eApart
  · rw [← H6]; exact H.inApart

end VG.Proof.Bignum.X86

end

/-! # The trace of precomputed public RSA at a run-time width, from the entry to the return

The exponent's scan and the failure are `PublicFn`'s, related by their own
lemmas (`precomputedExponent_trace`, `precomputedFailure_relCT`,
`publicEntry_relCT`), with `sized` related by `sizedNarrow_relCT` from what
each run keeps (`Side`) and the exponent it saved (`VExp`).
-/

@[expose] public section

namespace VG.Proof.Bignum.X86.PrecomputedRt

open VG VG.X86 VG.X86.Wp VG.Impl.Mont.X86 VG.Impl.Bignum.X86 VG.Impl.Bignum.X86.PublicRt
open VG.Impl.Bignum.X86.PrecomputedRt VG.Proof.Mont VG.Proof.Mont.X86 VG.Proof.Mont.X86.Rt
open VG.Proof.Bignum.X86 VG.Proof.Bignum.X86.PublicRt VG.Proof.Dsa.X86

section
variable {base : Addr} {bytes len : Nat} {args : Nat → BitVec 32}

/-- What each run keeps from the entry on: its inputs, the room for calls, `esp`, and the arguments apart
from the output and the working space. -/
def Side (base : Addr) (bytes len : Nat) (args : Nat → BitVec 32) (sp : BitVec 32) (s : State) : Prop :=
  PrecomputedInputs base bytes len args s ∧ Room base bytes args s ∧ s.gpr .esp = sp ∧
    Region.Disjoint ⟨(s.gpr .esp).setWidth 64, 44⟩ ⟨byteAddr (args 0), len⟩ ∧
    Region.Disjoint ⟨(s.gpr .esp).setWidth 64, 44⟩ ⟨base, bytes⟩

theorem Side.keep {sp : BitVec 32} {s t : State} (S : Side base bytes len args sp s) {regs : List Reg}
    (K : Keeps regs s t) (di : .edi ∉ regs) (sp' : .esp ∉ regs) (O : Outside base 0 bytes s.mem t.mem) :
    Side base bytes len args sp t :=
  ⟨S.1.keep K di sp' O, S.2.1.keep K sp', (K.1 _ sp').trans S.2.2.1, by rw [K.1 _ sp']; exact S.2.2.2.1,
    by rw [K.1 _ sp']; exact S.2.2.2.2⟩

theorem Side.pair {sp : BitVec 32} {s t : State} (S₁ : Side base bytes len args sp s)
    (S₂ : Side base bytes len args sp t) : PrecomputedPair base bytes len args s t :=
  ⟨S₁.1, S₂.1, S₁.2.2.1.trans S₂.2.2.1.symm⟩

/-- The exponent. -/
abbrev expOf (args : Nat → BitVec 32) (s : State) : Nat :=
  Spec.Rsa.os2ip (Spec.Rsa.bytesAt s.mem (byteAddr (args 4)) (args 5).toNat)

/-- The exponent is valid, its words in `ebx` and `edx`. -/
def VExp (args : Nat → BitVec 32) (s : State) : Prop :=
  Spec.Rsa.exponentValid (expOf args s) = true ∧ s.gpr .ebx = BitVec.ofNat 32 (expOf args s % 2 ^ 32) ∧
    s.gpr .edx = BitVec.ofNat 32 (VG.Proof.Bignum.exponentHigh (expOf args s))

theorem VExp.bound {s : State} (V : VExp args s) : expOf args s < 2 ^ 33 := by
  have H := V.1
  simp only [Spec.Rsa.exponentValid, Bool.and_eq_true, decide_eq_true_eq] at H
  exact H.2

theorem valid_relCT (sp : BitVec 32) :
    RelCT isa (fun s t => (Side base bytes len args sp s ∧ VExp args s) ∧
      (Side base bytes len args sp t ∧ VExp args t) ∧
      preM len args s = preM len args t ∧ preT len args s = preT len args t ∧
      Spec.Rsa.bytesAt s.mem (byteAddr (args 4)) (args 5).toNat =
        Spec.Rsa.bytesAt t.mem (byteAddr (args 4)) (args 5).toNat) PrecomputedRt.valid
      fun _ _ => True := by
  unfold PrecomputedRt.valid
  intro s t tr ur sf tf ⟨⟨S₁, V₁⟩, ⟨S₂, V₂⟩, eM, eT, same⟩ E F
  obtain sz := PublicContext.size_eq (Spec.Rsa.modulusWords len)
  have space := S₁.1.space
  have nw' := S₁.1.scratch.nowrap
  obtain wbe := wb_eq len
  have P₁ := S₁.1.pre
  have P₂ := S₂.1.pre
  cases E with
  | seq E1 E2 =>
    cases F with
    | seq F1 F2 =>
      obtain T1 := (RelCT.taint (A := taint) argumentTaint (fun _ _ h => h) (hc := .block []) (by taint_decide)
        _ _ _ _ _ _ (S₁.pair S₂).agree E1 F1).1
      obtain ⟨Xs, Os, Ks⟩ := wp_result (saveExponent_ok S₁.1.scratch (by omega_arith) V₁.bound V₁.2.1 V₁.2.2) E1
      obtain ⟨Xt, Ot, Kt⟩ := wp_result (saveExponent_ok S₂.1.scratch (by omega_arith) V₂.bound V₂.2.1 V₂.2.2) F1
      obtain Os' : Outside base 0 bytes s.mem _ := Os.mono (by omega_arith) (by omega_arith)
      obtain Ot' : Outside base 0 bytes t.mem _ := Ot.mono (by omega_arith) (by omega_arith)
      obtain U₁ := S₁.keep Ks (by decide) (by decide) Os'
      obtain U₂ := S₂.keep Kt (by decide) (by decide) Ot'
      obtain es := scratch_bytes Os' (by have := S₁.1.eBound; have := S₁.1.upper; omega_arith) S₁.1.eApart
      obtain et := scratch_bytes Ot' (by have := S₁.1.eBound; have := S₁.1.upper; omega_arith) S₁.1.eApart
      obtain ms := val32_apart (d := 0) (k := nw len) Os (by omega_arith) P₁.apart (by simp only [nw, wb]; omega_arith)
      obtain mt := val32_apart (d := 0) (k := nw len) Ot (by omega_arith) P₂.apart (by simp only [nw, wb]; omega_arith)
      obtain ts := val32_apart (d := wb len) (k := nw len) Os (by omega_arith) P₁.apart (by simp only [nw, wb]; omega_arith)
      obtain tt := val32_apart (d := wb len) (k := nw len) Ot (by omega_arith) P₂.apart (by simp only [nw, wb]; omega_arith)
      obtain T2 := (sizedNarrow_relCT S₁.2.1.hbytes sp _ _ _ _ _ _
        ⟨⟨U₁.1, U₁.2.1, U₁.2.2.1, ⟨by rw [Xs, es], by rw [es]; exact V₁.1⟩, U₁.2.2.2⟩,
          ⟨U₂.1, U₂.2.1, U₂.2.2.1, ⟨by rw [Xt, et], by rw [et]; exact V₂.1⟩, U₂.2.2.2⟩,
          by simp only [preM]; rw [ms, mt]; exact eM, by simp only [preT]; rw [ts, tt]; exact eT,
          by rw [Xs, Xt]; simp only [expOf]; rw [same]⟩ E2 F2).1
      exact ⟨by rw [T1, T2], trivial⟩

theorem body_relCT (sp : BitVec 32) :
    RelCT isa (fun s t => Side base bytes len args sp s ∧ Side base bytes len args sp t ∧
      preM len args s = preM len args t ∧ preT len args s = preT len args t ∧
      Spec.Rsa.bytesAt s.mem (byteAddr (args 4)) (args 5).toNat =
        Spec.Rsa.bytesAt t.mem (byteAddr (args 4)) (args 5).toNat)
      PrecomputedRt.body (fun _ _ => True) := by
  let R := fun s t => (Side base bytes len args sp s ∧ Side base bytes len args sp t) ∧
    (preM len args s = preM len args t ∧ preT len args s = preT len args t ∧
      Spec.Rsa.bytesAt s.mem (byteAddr (args 4)) (args 5).toNat =
        Spec.Rsa.bytesAt t.mem (byteAddr (args 4)) (args 5).toNat) ∧
    ∃ b : Bool, s.zf = some b ∧ t.zf = some b ∧ (b = false → VExp args s ∧ VExp args t)
  obtain Branch : RelCT isa R (.ite .e PublicFn.failure PrecomputedRt.valid) (fun _ _ => True) := by
    apply VG.RelCT.ite (M := isa) (c := .e) (P := R)
    · intro s t ⟨_, _, b, Zs, Zt, _⟩
      exact Zs.trans Zt.symm
    · exact (precomputedFailure_relCT base bytes len args).mono (fun _ _ H => H.1.1.1.pair H.1.1.2)
        (fun _ _ h => h)
    · intro s t tr ur sf tf ⟨H, Z⟩ E F
      obtain ⟨b, Zs, _, Valid⟩ := H.2.2
      obtain B : b = false := by
        change s.zf = some false at Z
        exact Option.some.inj (Zs.symm.trans Z)
      exact valid_relCT sp _ _ _ _ _ _ ⟨⟨H.1.1, (Valid B).1⟩, ⟨H.1.2, (Valid B).2⟩, H.2.1.1, H.2.1.2.1,
        H.2.1.2.2⟩ E F
  obtain Compare : RelCT isa (fun _ _ => True) (.block [.alu .cmp .eax (.imm 0)]) (fun _ _ => True) := by
    apply RelCT.taint (A := taint) (τr []) (fun _ _ _ => agree_regs (by simp)) (hc := .block [])
    rfl
  intro s t tr ur sf tf ⟨S₁, S₂, eM, eT, same⟩ E F
  unfold PrecomputedRt.body at E F
  cases E with
  | seq E1 Erest =>
    cases F with
    | seq F1 Frest =>
      obtain T1 := precomputedExponent_trace (S₁.pair S₂) same E1 F1
      obtain ⟨Vs, Ls, Hs, Ms, Ks⟩ := wp_result (precomputedExponentScan_ok S₁.1) E1
      obtain ⟨Vt, Lt, Ht, Mt, Kt⟩ := wp_result (precomputedExponentScan_ok S₂.1) F1
      obtain U₁ := S₁.keep Ks (by decide) (by decide) (by rw [Ms]; exact Outside.refl _ _ _ _)
      obtain U₂ := S₂.keep Kt (by decide) (by decide) (by rw [Mt]; exact Outside.refl _ _ _ _)
      cases Erest with
      | @seq _ _ _ w _ _ _ E2 E3 =>
        cases Frest with
        | @seq _ _ _ z _ _ _ F2 F3 =>
          obtain T2 := (Compare _ _ _ _ _ _ trivial E2 F2).1
          obtain ⟨Zs, Mvs, Kvs⟩ := wp_result (exponentFlag_ok _ Vs) E2
          obtain ⟨Zt, Mvt, Kvt⟩ := wp_result (exponentFlag_ok _ Vt) F2
          obtain W₁ := U₁.keep Kvs (by decide) (by decide) (by rw [Mvs]; exact Outside.refl _ _ _ _)
          obtain W₂ := U₂.keep Kvt (by decide) (by decide) (by rw [Mvt]; exact Outside.refl _ _ _ _)
          obtain ms : w.mem = s.mem := Mvs.trans Ms
          obtain mt : z.mem = t.mem := Mvt.trans Mt
          obtain Rel : R w z := by
            refine ⟨⟨W₁, W₂⟩, ⟨by simp only [preM]; rw [ms, mt]; exact eM,
              by simp only [preT]; rw [ms, mt]; exact eT, by rw [ms, mt]; exact same⟩, _, Zs, by rw [Zt, same], fun hb => ⟨?_, ?_⟩⟩
            · refine ⟨?_, ?_, ?_⟩
              · simp only [expOf, ms]; simpa using hb
              · simp only [expOf, ms]; rw [Kvs.1 _ (by decide)]; exact Ls
              · simp only [expOf, ms]; rw [Kvs.1 _ (by decide)]; exact Hs
            · refine ⟨?_, ?_, ?_⟩
              · simp only [expOf, mt, ← same]; simpa using hb
              · simp only [expOf, mt]; rw [Kvt.1 _ (by decide)]; exact Lt
              · simp only [expOf, mt]; rw [Kvt.1 _ (by decide)]; exact Ht
          obtain T3 := (Branch _ _ _ _ _ _ Rel E3 F3).1
          exact ⟨by rw [T1, T2, T3], trivial⟩

end

/-- The arguments' bytes lie apart from the output and the working space. -/
theorem args_apart {s : State} (A : TopABI s) {r : Region}
    (hret : Region.Disjoint ⟨(s.gpr .esp).setWidth 64, 4⟩ r) (hargs : Region.Disjoint ⟨argAddr s 0, 40⟩ r) :
    Region.Disjoint ⟨(s.gpr .esp).setWidth 64, 44⟩ r :=
  VG.X86.Taint.frame_disjoint (n := 40) (by have := A.abi.stackBound; omega_arith) hret hargs

theorem operation_trace {s t : State} (A : TopABI s) (B : TopABI t)
    (args : ∀ i < 10, arg s i = arg t i) (SP : s.gpr .esp = t.gpr .esp)
    (N : Spec.Rsa.wordsAt s.mem (argumentPointer s 2) (arg s 3).toNat =
      Spec.Rsa.wordsAt t.mem (argumentPointer t 2) (arg t 3).toNat)
    (Ex : Spec.Rsa.bytesAt s.mem (argumentPointer s 4) (arg s 5).toNat =
      Spec.Rsa.bytesAt t.mem (argumentPointer t 4) (arg t 5).toNat)
    {tr ur : List Leak} {sf tf : State}
    (E : Exec isa PrecomputedRt.code s tr sf) (F : Exec isa PrecomputedRt.code t ur tf) : tr = ur := by
  obtain A0 := args 0 (by decide)
  obtain A1 := args 1 (by decide)
  obtain A2 := args 2 (by decide)
  obtain A3 := args 3 (by decide)
  obtain A4 := args 4 (by decide)
  obtain A5 := args 5 (by decide)
  obtain A8 := args 8 (by decide)
  obtain A9 := args 9 (by decide)
  cases E with
  | @seq _ _ _ u _ _ _ E1 Erest =>
    cases F with
    | @seq _ _ _ v _ _ _ F1 Frest =>
      obtain T1 := (publicEntry_relCT _ _ _ _ _ _
        ⟨SP, A8, (A.abi.stackArgument (by decide : 8 < 10)).readSrc,
          (B.abi.stackArgument (by decide : 8 < 10)).readSrc⟩ E1 F1).1
      obtain ⟨Is, _, Ks, Os⟩ := wp_result (precomputedInstalled_ok A.abi) E1
      obtain ⟨It, _, Kt, Ot⟩ := wp_result (precomputedInstalled_ok B.abi) F1
      obtain Iv : PrecomputedInputs (argumentPointer s 8) ((arg s 9).toNat * 8) (arg s 1).toNat (arg s) v := by
        obtain J := It.argsEq (fun i hi => (args i hi).symm)
        simpa only [argumentPointer, ← A8, ← A9, ← A1] using J
      obtain Ov : VG.Proof.Mont.Outside (argumentPointer s 8) 0 ((arg s 9).toNat * 8) t.mem v.mem := by
        simpa only [argumentPointer, ← A8, ← A9] using Ot
      obtain espu : u.gpr .esp = s.gpr .esp := Ks.1 _ (by decide)
      obtain espv : v.gpr .esp = s.gpr .esp := (Kt.1 _ (by decide)).trans SP.symm
      obtain Su : Side (argumentPointer s 8) ((arg s 9).toNat * 8) (arg s 1).toNat (arg s) (s.gpr .esp) u := by
        refine ⟨Is, ⟨(setWidth_toNat _).symm, rfl, by rw [espu]; exact A.room, by rw [espu]; exact A.abi.stackBound⟩,
          espu, ?_, ?_⟩
        · rw [espu]; exact args_apart A A.abi.retOut A.outArgs.symm
        · rw [espu]; exact args_apart A A.abi.retScratch A.abi.scratchArgs.symm
      obtain Sv : Side (argumentPointer s 8) ((arg s 9).toNat * 8) (arg s 1).toNat (arg s) (s.gpr .esp) v := by
        refine ⟨Iv, ⟨(setWidth_toNat _).symm, rfl, ?_, by rw [espv]; exact A.abi.stackBound⟩, espv, ?_, ?_⟩
        · rw [espv]
          have R := B.room
          simp only [argumentPointer, ← A8, ← A9, ← SP] at R
          exact R
        · rw [espv]
          obtain D := args_apart B B.abi.retOut B.outArgs.symm
          simp only [argumentPointer, ← A0, ← A1, ← SP] at D
          exact D
        · rw [espv]
          obtain D := args_apart B B.abi.retScratch B.abi.scratchArgs.symm
          simp only [argumentPointer, ← A8, ← A9, ← SP] at D
          exact D
      obtain Ns := scratch_words Os (by have := A.abi.scratchBound; omega_arith)
        (n := 2 * Spec.Rsa.modulusWords (arg s 1).toNat) (by have := Is.rt.dimensions; omega_arith)
        (by simpa only [show 8 * (2 * Spec.Rsa.modulusWords (arg s 1).toNat) =
          16 * Spec.Rsa.modulusWords (arg s 1).toNat by omega_arith] using Is.preApart)
      obtain Nt := scratch_words Ov (by have := A.abi.scratchBound; omega_arith)
        (n := 2 * Spec.Rsa.modulusWords (arg s 1).toNat) (by have := Iv.rt.dimensions; omega_arith)
        (by simpa only [show 8 * (2 * Spec.Rsa.modulusWords (arg s 1).toNat) =
          16 * Spec.Rsa.modulusWords (arg s 1).toNat by omega_arith] using Iv.preApart)
      obtain Es := scratch_bytes Os (by have := (arg s 5).isLt; omega_arith) Is.eApart
      obtain Et := scratch_bytes Ov (by have := (arg s 5).isLt; omega_arith) Iv.eApart
      obtain NN : Spec.Rsa.wordsAt u.mem (byteAddr (arg s 2)) (2 * Spec.Rsa.modulusWords (arg s 1).toNat) =
          Spec.Rsa.wordsAt v.mem (byteAddr (arg s 2)) (2 * Spec.Rsa.modulusWords (arg s 1).toNat) := by
        rw [Ns, Nt]
        simpa only [argumentPointer, byteAddr, ← A2, ← A3, A.abi.preLength, Spec.Rsa.precomputedWords] using N
      obtain EE : Spec.Rsa.bytesAt u.mem (byteAddr (arg s 4)) (arg s 5).toNat =
          Spec.Rsa.bytesAt v.mem (byteAddr (arg s 4)) (arg s 5).toNat := by
        rw [Es, Et]
        simpa only [argumentPointer, byteAddr, ← A4, ← A5] using Ex
      obtain PM : preM (arg s 1).toNat (arg s) u = preM (arg s 1).toNat (arg s) v := by
        simp only [preM, nw]
        rw [val32_eq_wv, val32_eq_wv]
        simpa only [Nat.mul_zero] using
          VG.Proof.Bignum.wv_of_wordsAt NN (c := 0) (w := Spec.Rsa.modulusWords (arg s 1).toNat) (by omega_arith)
      obtain PT : preT (arg s 1).toNat (arg s) u = preT (arg s 1).toNat (arg s) v := by
        simp only [preT, nw, wb]
        rw [val32_eq_wv, val32_eq_wv]
        exact VG.Proof.Bignum.wv_of_wordsAt NN (by omega_arith)
      cases Erest with
      | @seq _ _ _ w _ _ _ E2 E3 =>
        cases Frest with
        | @seq _ _ _ z _ _ _ F2 F3 =>
          obtain T2 := (body_relCT (s.gpr .esp) _ _ _ _ _ _ ⟨Su, Sv, PM, PT, EE⟩ E2 F2).1
          obtain ⟨_, Ksu⟩ := wp_result (body_ok Is Su.2.1) E2
          obtain ⟨_, Ktv⟩ := wp_result (body_ok Iv Sv.2.1) F2
          obtain Agree : VG.X86.Taint.Agree (VG.Proof.Mont.X86.Dynamic.workspaceTaint false) w z :=
            agree_regs (by
              intro r hr
              obtain rfl := List.mem_singleton.mp hr
              rw [Ksu.1 _ (by decide), Ktv.1 _ (by decide)]
              exact (Su.pair Sv).agree.rf.1 _ (by decide))
          obtain T3 := (publicRestore_relCT _ _ _ _ _ _ Agree E3 F3).1
          rw [T1, T2, T3]

theorem publicArgs {s t : State} (H : (Proof.Rsa.publicPrecomputedCheckedContract abi 96).pub s t) :
    s.gpr .esp = t.gpr .esp ∧ ∀ i < 10, arg s i = arg t i := by
  sig_pub [Proof.Rsa.publicPrecomputedCheckedContract, Proof.Rsa.publicPrecomputedSig, abi, argSlots, argVal,
    argBytes] at H
  sig_split H
  constructor
  · with_reducible assumption
  · intro i hi
    obtain cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by omega_arith
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> with_reducible assumption

theorem keyLeak {s t : State} (H : (Proof.Rsa.publicPrecomputedCheckedContract abi 96).pub s t) :
    (Spec.Rsa.wordsAt s.mem (argumentPointer s 2) (arg s 3).toNat).map (·.toNat) ++
      (Spec.Rsa.bytesAt s.mem (argumentPointer s 4) (arg s 5).toNat).map (·.toNat) =
    (Spec.Rsa.wordsAt t.mem (argumentPointer t 2) (arg t 3).toNat).map (·.toNat) ++
      (Spec.Rsa.bytesAt t.mem (argumentPointer t 4) (arg t 5).toNat).map (·.toNat) := by
  sig_pub [Proof.Rsa.publicPrecomputedCheckedContract, Proof.Rsa.publicPrecomputedSig, abi, argSlots, argVal,
    argBytes] at H
  exact H.2.1

theorem keyBytes {s t : State} (H : (Proof.Rsa.publicPrecomputedCheckedContract abi 96).pub s t) :
    Spec.Rsa.wordsAt s.mem (argumentPointer s 2) (arg s 3).toNat =
      Spec.Rsa.wordsAt t.mem (argumentPointer t 2) (arg t 3).toNat ∧
    Spec.Rsa.bytesAt s.mem (argumentPointer s 4) (arg s 5).toNat =
      Spec.Rsa.bytesAt t.mem (argumentPointer t 4) (arg t 5).toNat := by
  obtain Leak := keyLeak H
  obtain Length : ((Spec.Rsa.bytesAt s.mem (argumentPointer s 4) (arg s 5).toNat).map (·.toNat)).length =
      ((Spec.Rsa.bytesAt t.mem (argumentPointer t 4) (arg t 5).toNat).map (·.toNat)).length := by
    simp only [Spec.Rsa.bytesAt, List.length_map, List.length_range]
    exact congrArg (fun x : BitVec 32 => x.toNat) ((publicArgs H).2 5 (by decide))
  obtain Both := List.append_inj' Leak Length
  exact ⟨(List.map_inj_right (fun x y h => BitVec.eq_of_toNat_eq h)).mp Both.1,
    (List.map_inj_right (fun x y h => BitVec.eq_of_toNat_eq h)).mp Both.2⟩

theorem constantTime : ConstantTime isa (Proof.Rsa.publicPrecomputedCheckedContract abi 96).pre
    (Proof.Rsa.publicPrecomputedCheckedContract abi 96).pub PrecomputedRt.code := by
  intro s t tr ur sf tf S T H E F
  obtain Args := publicArgs H
  obtain Key := keyBytes H
  exact operation_trace (topABI_of S) (topABI_of T) Args.2 Args.1 Key.1 Key.2 E F

end VG.Proof.Bignum.X86.PrecomputedRt
