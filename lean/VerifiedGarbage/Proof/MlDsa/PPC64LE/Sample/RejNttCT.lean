module

public import VerifiedGarbage.TCB.PPC64LE.Target
public import VerifiedGarbage.Proof.MlDsa.PPC64LE.Sample.Pro
import VerifiedGarbage.Proof.MlKem.PPC64LE.Sample
import VerifiedGarbage.Proof.MlKem.PPC64LE.SampleCT
import VerifiedGarbage.Proof.MlKem.PPC64LE.HashCT
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.SigEval
import VerifiedGarbage.Proof.Framework.PPC64LE.Step
import VerifiedGarbage.Proof.Framework.PPC64LE.Taint
import VerifiedGarbage.Proof.Framework.TaintBatch
meta import VerifiedGarbage.TCB.PPC64LE.Target
meta import VerifiedGarbage.Proof.MlDsa.PPC64LE.Sample.Pro
meta import VerifiedGarbage.Proof.MlKem.PPC64LE.Sample
meta import VerifiedGarbage.Proof.MlKem.PPC64LE.SampleCT
meta import VerifiedGarbage.Proof.MlKem.PPC64LE.HashCT
meta import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.Framework.SigEval
meta import VerifiedGarbage.Proof.Framework.PPC64LE.RelCT
meta import VerifiedGarbage.Proof.Framework.PPC64LE.Step
meta import VerifiedGarbage.Proof.Framework.PPC64LE.Taint
meta import VerifiedGarbage.Proof.Framework.TaintBatch
public import VerifiedGarbage.Impl.MlDsa.PPC64LE.Sample.RejNtt
public import VerifiedGarbage.Proof.MlDsa.Sample.RejNtt
import VerifiedGarbage.Proof.MlKem.PPC64LE.Common
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.PPC64LE.Exec
import VerifiedGarbage.Proof.Framework.PPC64LE.RegUpd
meta import VerifiedGarbage.Impl.MlDsa.PPC64LE.Sample.RejNtt
meta import VerifiedGarbage.Proof.MlDsa.Sample.RejNtt
meta import VerifiedGarbage.Proof.MlKem.PPC64LE.Common
meta import VerifiedGarbage.Proof.MlKem.Mem
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.PPC64LE.Exec
meta import VerifiedGarbage.Proof.Framework.PPC64LE.RegUpd

/-! ### `MlDsa.PPC64LE.Sample.RejNtt`, which this module and modules that import it used -/

section

/-!
# ML-DSA on PPC64LE: `vg_mldsa_rej_ntt_poly`, correctness

As on 32-bit ARM (`Proof/MlDsa/Arm/Sample/RejNttCT.lean`). The function runs
in pieces: the prologue (`J0`), the sponge, whose output is `G(ρ, 1008)`
(`J6`), and the loop, iteration `t` of which starts from `LAt N σ t`, with the
coefficients `rnFold` samples from the first `3t` bytes of output stored. An
iteration (`body_ok`, from `body_run`) takes the value of its 3 bytes from the
word there (`word_V`), stores it past the coefficients sampled, which keeps
them (`stored_past`), and counts it if it is less than `q` (`kflag`), what
`rnStep` does with fewer than 256 coefficients; it goes on while there are
fewer than 256 and iterations left (`xflag`). Once there are 256 the later
iterations keep them (`Lt_full`), so the loop ends with the coefficients of
all `N` (`LEnd`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.PPC64LE.Sample.RejNtt

open VG VG.PPC64LE
open VG.Proof.MlDsa.PPC64LE.Sample
open VG.Impl.MlDsa.PPC64LE.Sample
open VG.Impl.Sha3.PPC64LE.Stream (mov)
open VG.Proof.MlDsa.Sample
open VG.Proof.MlKem.PPC64LE (ptr_add count_sub count_nz wp_loop_nz)
open VG.Proof.MlKem.PPC64LE.Sample (read_one toNat_setWidth8)
open VG.Spec.MlDsa (Zq q G)
open VG.Proof.MlDsa (PolyIs)
open VG.Spec.Sha3 (bytesAt)

/-- The call, from the entry state: `seed = r3`, `a = r4`, `scratch = r5`. -/
abbrev spOf (σ : State) : Sp := ⟨σ.gpr .r3, 34, σ.gpr .r5, σ.gpr .r4⟩

/-- The seed. -/
abbrev B (σ : State) : List Byte := bytesAt σ.mem (σ.gpr .r3) 34

/-- The XOF output of a loop of `N` iterations: `3N` bytes. -/
abbrev X (N : Nat) (σ : State) : List Byte := G (B σ) (3 * N)

/-- Byte `i` of the XOF output. -/
abbrev Xb (N : Nat) (σ : State) (i : Nat) : Byte := (X N σ).getD i 0

/-- The coefficients sampled after `t` iterations. -/
abbrev Lt (N : Nat) (σ : State) (t : Nat) : List Zq := rnFold [] ((X N σ).take (3 * t))

/-- The value of 3 bytes, as the code computes it. -/
def rnw (b₀ b₁ b₂ : Byte) : BitVec 64 :=
  b₂.setWidth 64 <<< 57 >>> 41 + b₁.setWidth 64 <<< 8 + b₀.setWidth 64

theorem rnw_toNat (b₀ b₁ b₂ : Byte) : (rnw b₀ b₁ b₂).toNat = rnZ b₀ b₁ b₂ := by
  have h0 := b₀.isLt
  have h1 := b₁.isLt
  have h2 := b₂.isLt
  unfold rnw rnZ
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft,
    toNat_setWidth8, toNat_setWidth8, toNat_setWidth8, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq,
    Nat.shiftLeft_eq]
  omega_using []

/-- The value of the 3 bytes of iteration `t`. -/
abbrev V (N : Nat) (σ : State) (t : Nat) : BitVec 64 := rnw (Xb N σ (3 * t)) (Xb N σ (3 * t + 1)) (Xb N σ (3 * t + 2))

theorem V_lt (N : Nat) (σ : State) (t : Nat) : (V N σ t).toNat < 2 ^ 23 := by
  rw [rnw_toNat]; unfold rnZ
  have := (Xb N σ (3 * t)).isLt; have := (Xb N σ (3 * t + 1)).isLt; have := (Xb N σ (3 * t + 2)).isLt
  omega_using []

theorem X_length (N : Nat) (σ : State) : (X N σ).length = 3 * N := G_length _ _

theorem take_add_three (L : List Byte) {i : Nat} (h : i + 3 ≤ L.length) :
    L.take (i + 3) = L.take i ++ [L.getD i 0, L.getD (i + 1) 0, L.getD (i + 2) 0] := by
  rw [List.take_add, List.drop_eq_getElem_cons (by omega_using [h]), List.drop_eq_getElem_cons (by omega_using [h]),
    List.drop_eq_getElem_cons (by omega_using [h])]
  simp only [List.take_succ_cons, List.take_zero, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (show i < L.length by omega_using [h]), List.getElem?_eq_getElem (show i + 1 < L.length by omega_using [h]),
    List.getElem?_eq_getElem (show i + 2 < L.length by omega_using [h]), Option.getD_some]

theorem Lt_succ (N : Nat) (σ : State) {t : Nat} (ht : t < N) :
    Lt N σ (t + 1) = rnStep (Lt N σ t) (Xb N σ (3 * t)) (Xb N σ (3 * t + 1)) (Xb N σ (3 * t + 2)) := by
  simp only [Lt]
  rw [show 3 * (t + 1) = 3 * t + 3 by omega_using [], take_add_three _ (by rw [X_length]; omega_using [ht]),
    rnFold_snoc _ (by rw [List.length_take, X_length]; omega_using [])]

theorem Lt_length_le (N : Nat) (σ : State) (t : Nat) : (Lt N σ t).length ≤ 256 := rnFold_length_le (by simp) _

/-- At the start of iteration `t`. -/
structure LAt (N : Nat) (σ : State) (t : Nat) (s : State) : Prop where
  env : Env (spOf σ) σ s
  nle : N ≤ 336
  out : bytesAt s.mem ((spOf σ).at' 840) (3 * N) = X N σ
  r3 : s.gpr .r3 = σ.gpr .r5 + BitVec.ofNat 64 (840 + 3 * t)
  r6 : s.gpr .r6 = BitVec.ofNat 64 (N - t)
  r7 : s.gpr .r7 = BitVec.ofNat 64 8380417
  r28 : s.gpr .r28 = BitVec.ofNat 64 34
  r29 : s.gpr .r29 = σ.gpr .r3
  at' : At (spOf σ) (Lt N σ t) s

/-- `LAt` after the loop: at an iteration whose coefficients are those of
every iteration, the last one's or once there are 256. -/
abbrev LEnd (N : Nat) (σ : State) (s : State) : Prop := ∃ t, LAt N σ t s ∧ Lt N σ t = Lt N σ N

section
variable {N : Nat} {σ : State} (hp : SpOk (spOf σ) σ)
include hp

/-- Byte `k` of iteration `t`. -/
theorem byte_ok {t : Nat} (ht : t < N) {s : State} (h : LAt N σ t s) {k : Nat} (hk : k < 3) :
    InRegions (s.rd ++ s.wr) (σ.gpr .r5 + BitVec.ofNat 64 (840 + 3 * t) + BitVec.ofNat 64 k) 1 ∧
      s.mem (σ.gpr .r5 + BitVec.ofNat 64 (840 + 3 * t) + BitVec.ofNat 64 k) = Xb N σ (3 * t + k) := by
  have := h.nle
  rw [ptr_add]
  refine ⟨inScrRd hp h.env.wr (by omega_using [ht, hk, this]), ?_⟩
  have := congrArg (fun L => L.getD (3 * t + k) 0) h.out
  rw [MlKem.bytesAt_getD _ _ (by omega_using [ht, hk]), ptr_add, ← Nat.add_assoc] at this
  exact this

/-- `LAt` through a block that writes no memory and none of `r3`–`r7` and
the callee-saved registers. -/
theorem LAt.keep {t : Nat} {s s' : State} (h : LAt N σ t s) (hm : s'.mem = s.mem)
    (g : ∀ r, r ≠ .r8 → r ≠ .r9 → r ≠ .r10 → r ≠ .r11 → r ≠ .r12 → s'.gpr r = s.gpr r) (rd : s'.rd = s.rd)
    (wr : s'.wr = s.wr) (sp : s'.sp = s.sp) : LAt N σ t s' := by
  have gp : ∀ r ∈ preserved, s'.gpr r = s.gpr r := fun r hr =>
    g r (by rintro rfl; exact absurd hr (by decide)) (by rintro rfl; exact absurd hr (by decide))
      (by rintro rfl; exact absurd hr (by decide)) (by rintro rfl; exact absurd hr (by decide))
      (by rintro rfl; exact absurd hr (by decide))
  exact ⟨h.env.regs hp hm gp rd wr sp, h.nle, by rw [hm]; exact h.out, (g _ (by decide) (by decide) (by decide)
    (by decide) (by decide)).trans h.r3, (g _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.r6,
    (g _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.r7,
    (gp _ (by decide)).trans h.r28, (gp _ (by decide)).trans h.r29,
    ⟨(g _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.at'.r4,
      (g _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.at'.r5, h.at'.len,
      by rw [hm]; exact h.at'.st⟩⟩

end

theorem zw_V {N : Nat} {σ : State} {t : Nat} (hq : (V N σ t).toNat < q) :
    (V N σ t).setWidth 32 = zw (Fin.ofNat q (V N σ t).toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [zw_toNat, Fin.val_ofNat, Nat.mod_eq_of_lt hq, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (by have := V_lt N σ t; omega_using [this])]

/-- The value of the 3 bytes at `x`, from the word there. -/
theorem word_V (m : Mem) (x : Addr) :
    ((m.readW x 32).setWidth 64 <<< 41) >>> 41 = rnw (m x) (m (x + BitVec.ofNat 64 1)) (m (x + BitVec.ofNat 64 2)) := by
  have e0 := Mem.readW_byte m x (i := 0) (by decide)
  rw [BitVec.add_zero] at e0
  rw [e0, Mem.readW_byte m x (i := 1) (by decide), Mem.readW_byte m x (i := 2) (by decide)]
  generalize m.readW x 32 = w
  apply BitVec.eq_of_toNat_eq
  rw [rnw_toNat]
  unfold rnZ
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.extractLsb'_toNat,
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  have := w.isLt
  omega

/-- Whether a value `v < 2²³` is less than `q`, as the loop computes it. -/
theorem kflag {v : BitVec 64} (hv : v.toNat < 2 ^ 23) :
    (v - BitVec.ofNat 64 8380417) >>> 63 = BitVec.ofNat 64 (if v.toNat < 8380417 then 1 else 0) := by
  by_cases h : v.toNat < 8380417
  · rw [ite_eq_left h]; bv_omega
  · rw [ite_eq_right h]; bv_omega

/-- The loop's test, with `j` coefficients and `c` iterations left. -/
theorem xflag {j c : Nat} (hj : j ≤ 256) (hc : c ≤ 336) :
    (BitVec.ofNat 64 c * ((BitVec.ofNat 64 j - BitVec.ofNat 64 256) >>> 63) != 0) = decide (j < 256 ∧ 0 < c) := by
  rw [Bool.eq_iff_iff, bne_iff_ne, ne_eq, decide_eq_true_iff]
  by_cases h : j < 256
  · have e : (BitVec.ofNat 64 j - BitVec.ofNat 64 256) >>> 63 = 1 := by bv_omega
    rw [e]
    exact ⟨fun hh => ⟨h, by bv_omega⟩, fun hh => by bv_omega⟩
  · have e : (BitVec.ofNat 64 j - BitVec.ofNat 64 256) >>> 63 = 0 := by bv_omega
    rw [e]
    exact ⟨fun hh => absurd (by bv_omega) hh, fun hh => absurd hh.1 h⟩

/-- A value stored past the coefficients sampled keeps them. -/
theorem stored_past {m : Mem} {p : Addr} {L : List Zq} (h : Stored m p L) {k : Nat} (hk : L.length ≤ k)
    (hk' : k < 256) (v : BitVec 32) : Stored (m.writeW (coeffAddr p k) v) p L := fun i hi => by
  rw [coeffAt_writeW _ _ (by omega_using [hi, hk, hk']) hk', ite_eq_right (by omega_using [hi, hk])]
  exact h i hi

/-- Once there are 256 coefficients, the later iterations keep them. -/
theorem Lt_full (N : Nat) (σ : State) {t : Nat} (hl : (Lt N σ t).length = 256) :
    ∀ k, t + k ≤ N → Lt N σ (t + k) = Lt N σ t
  | 0, _ => rfl
  | k + 1, hk => by
    rw [← Nat.add_assoc, Lt_succ N σ (by omega_using [hk]), Lt_full N σ hl k (by omega_using [hk]), rnStep,
      ifF (show ¬ (Lt N σ t).length < Spec.MlDsa.n by rw [hl]; decide)]

/-- The loop stops after iteration `t` with the coefficients of every iteration. -/
theorem LEnd.of_stop {N : Nat} {σ : State} {t : Nat} {s : State} (ht : t < N) (h : LAt N σ (t + 1) s)
    (e : ¬ ((Lt N σ (t + 1)).length < 256 ∧ t + 1 < N)) : LEnd N σ s := by
  refine ⟨t + 1, h, ?_⟩
  by_cases e1 : t + 1 = N
  · rw [e1]
  · have hl : (Lt N σ (t + 1)).length = 256 := by
      have := Lt_length_le N σ (t + 1); omega_using [this, e, e1, ht]
    have := Lt_full N σ hl (N - (t + 1)) (by omega_using [ht])
    rw [show t + 1 + (N - (t + 1)) = N by omega_using [ht]] at this
    exact this.symm

/-- An iteration, from the 3 bytes at `x` to the coefficient at `y`. -/
theorem body_run {s : State} {x y : Addr} (h3 : s.gpr .r3 = x) (h4 : s.gpr .r4 = y)
    (iw : InRegions (s.rd ++ s.wr) x 4) (ia : InRegions s.wr y 4) :
    WP isa (.block rnBody) s fun t =>
      t.mem = s.mem.writeW y ((((s.mem.readW x 32).setWidth 64 <<< 41) >>> 41).setWidth 32) ∧
      t.gpr .r3 = x + BitVec.ofNat 64 3 ∧
      t.gpr .r4 = y + ((((s.mem.readW x 32).setWidth 64 <<< 41) >>> 41 - s.gpr .r7) >>> 63) <<< 2 ∧
      t.gpr .r5 = s.gpr .r5 + ((((s.mem.readW x 32).setWidth 64 <<< 41) >>> 41 - s.gpr .r7) >>> 63) ∧
      t.gpr .r6 = s.gpr .r6 - BitVec.ofNat 64 1 ∧
      t.gpr .r12 = t.gpr .r6 * ((t.gpr .r5 - BitVec.ofNat 64 256) >>> 63) ∧
      (∀ r, r ≠ .r3 → r ≠ .r4 → r ≠ .r5 → r ≠ .r6 → r ≠ .r10 → r ≠ .r11 → r ≠ .r12 → t.gpr r = s.gpr r) ∧
      t.rd = s.rd ∧ t.wr = s.wr ∧ t.sp = s.sp := by
  prun [rnBody, exec_load_w, exec_store_w, exec_mul, h3, h4, iw, ia]
  simp only [true_and, and_true]
  intro r a b c d e f g
  simp only [RegUpd.gpr_write, a, b, c, d, e, f, g, ite_false]

section
variable {N : Nat} {σ : State} (hp : SpOk (spOf σ) σ)
include hp

/-- An iteration, with room for its coefficient. -/
theorem body_ok {t : Nat} (ht : t < N) (hl : (Lt N σ t).length < 256) {s : State} (h : LAt N σ t s) :
    WP isa (.block rnBody) s fun s' => LAt N σ (t + 1) s' ∧
      (s'.gpr .r12 != 0) = decide ((Lt N σ (t + 1)).length < 256 ∧ t + 1 < N) := by
  have hN := h.nle
  have iw : InRegions (s.rd ++ s.wr) (σ.gpr .r5 + BitVec.ofNat 64 (840 + 3 * t)) 4 :=
    inScrRd hp h.env.wr (a := 840 + 3 * t) (n := 4) (by omega_using [ht, hN])
  have cA := coeff_contains (σ.gpr .r4) (i := (Lt N σ t).length) hl
  have ia : InRegions s.wr (σ.gpr .r4 + BitVec.ofNat 64 (4 * (Lt N σ t).length)) 4 :=
    ⟨(spOf σ).aR, by rw [h.env.wr, hp.wr]; simp, cA⟩
  obtain ⟨-, v0⟩ := byte_ok hp ht h (k := 0) (by decide)
  obtain ⟨-, v1⟩ := byte_ok hp ht h (k := 1) (by decide)
  obtain ⟨-, v2⟩ := byte_ok hp ht h (k := 2) (by decide)
  rw [BitVec.add_zero, Nat.add_zero] at v0
  have hv : ((s.mem.readW (σ.gpr .r5 + BitVec.ofNat 64 (840 + 3 * t)) 32).setWidth 64 <<< 41) >>> 41 =
      V N σ t := by
    rw [word_V, v0, v1, v2]
  have hc := kflag (V_lt N σ t)
  rw [← h.r7] at hc
  refine WP.mono (body_run h.r3 h.at'.r4 iw ia) fun s' ⟨m, r3, r4, r5, r6, r12, rr, rd, wr, sp⟩ => ?_
  rw [hv, hc] at r4 r5
  rw [hv] at m
  have hf : Frame [(spOf σ).aR] s.mem s'.mem := by
    rw [m]; exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ cA
  have gp : ∀ r ∈ preserved, s'.gpr r = s.gpr r := fun r hr => rr r (by rintro rfl; exact absurd hr (by decide)) (by rintro rfl; exact absurd hr (by decide)) (by rintro rfl; exact absurd hr (by decide)) (by rintro rfl; exact absurd hr (by decide)) (by rintro rfl; exact absurd hr (by decide)) (by rintro rfl; exact absurd hr (by decide)) (by rintro rfl; exact absurd hr (by decide))
  have env := h.env.step hp hf (fun r hr => by
    rw [List.mem_singleton] at hr; subst hr; exact .inr (.inl fun _ h => h)) gp rd wr sp
  have out : bytesAt s'.mem ((spOf σ).at' 840) (3 * N) = X N σ := by
    rw [MlKem.bytesAt_frame hf (fun r hr => by
      rw [List.mem_singleton] at hr; subst hr
      exact (hp.a_scr.sub_right (sub_scr (a := 840) (n := 3 * N) (by omega_using [hN]))).symm)
      (by omega_using [hN])]
    exact h.out
  have r6' : s'.gpr .r6 = BitVec.ofNat 64 (N - (t + 1)) := by rw [r6, h.r6]; exact count_sub ht
  have hstep := Lt_succ N σ ht
  rw [rnStep, ifT (show (Lt N σ t).length < Spec.MlDsa.n from hl), ← rnw_toNat] at hstep
  have hA : At (spOf σ) (Lt N σ (t + 1)) s' := by
    by_cases hq : (V N σ t).toNat < 8380417
    · rw [ite_eq_left hq] at r4 r5
      rw [hstep, ifT (show (V N σ t).toNat < q from hq)]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [r4, show (BitVec.ofNat 64 1 <<< 2 : BitVec 64) = BitVec.ofNat 64 4 by decide, List.length_append,
          List.length_singleton]
        exact MlKem.PPC64LE.ptr_succ _ 4 _
      · rw [r5, h.at'.r5, List.length_append, List.length_singleton, BitVec.ofNat_add]
      · simp only [List.length_append, List.length_singleton]; omega_using [hl]
      · rw [m, zw_V hq]; exact stored_snoc h.at'.st hl _
    · rw [ite_eq_right hq] at r4 r5
      rw [hstep, ifF (show ¬ (V N σ t).toNat < q from hq)]
      refine ⟨?_, ?_, h.at'.len, ?_⟩
      · rw [r4]; simp
      · rw [r5, h.at'.r5]; simp
      · rw [m]; exact stored_past h.at'.st (Nat.le_refl _) hl _
  refine ⟨⟨env, hN, out, ?_, r6', (rr _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.r7, (gp _ (by decide)).trans h.r28,
    (gp _ (by decide)).trans h.r29, hA⟩, ?_⟩
  · rw [r3, ptr_add, show 840 + 3 * t + 3 = 840 + 3 * (t + 1) by omega_using []]
  · rw [r12, r6', hA.r5, xflag hA.len (by omega_using [hN])]
    exact decide_eq_decide.mpr ⟨fun ⟨a, b⟩ => ⟨a, by omega_using [b]⟩, fun ⟨a, b⟩ => ⟨a, by omega_using [b, ht]⟩⟩

omit hp in
theorem Lt_zero : Lt N σ 0 = [] := by simp [Lt, rnFold]

/-- The loop's setup, with the XOF output at `scratch + 840`. -/
theorem lat0' (hN : N ≤ 336) {s : State} (j0 : J0 (spOf σ) σ s)
    (out : bytesAt s.mem ((spOf σ).at' 840) (3 * N) = X N σ) :
    WP isa (.block (([.addi .r3 .r31 840, mov .r4 .r30, .li .r5 0, .li .r6 N] : List Instr) ++ loadQ)) s
      (LAt N σ 0) := by
  have g30 := j0.env.r30
  have g31 := j0.env.r31
  have hN' : N < 32768 := by omega_using [hN]
  have hk : WP isa (.block (([.addi .r3 .r31 840, mov .r4 .r30, .li .r5 0, .li .r6 N] : List Instr) ++ loadQ)) s
      fun s' => s'.gpr .r3 = σ.gpr .r5 + BitVec.ofNat 64 (840 + 3 * 0) ∧ s'.gpr .r4 = σ.gpr .r4 ∧
        s'.gpr .r5 = BitVec.ofNat 64 0 ∧ s'.gpr .r6 = BitVec.ofNat 64 N ∧
        s'.gpr .r7 = BitVec.ofNat 64 8380417 ∧ (∀ r ∈ preserved, s'.gpr r = s.gpr r) ∧ s'.mem = s.mem ∧
        s'.rd = s.rd ∧ s'.wr = s.wr ∧ s'.sp = s.sp := by
    prun [loadQ, List.cons_append, List.nil_append, exec_lis, exec_ori, loadQ_val, g30, g31, hN']
    simp only [true_and, and_true]
    pres_tac
  refine WP.mono hk fun s' ⟨g3, g4, g5, g6, g7, gp, m, rd, wr, sp⟩ => ⟨j0.env.regs hp m gp rd wr sp, hN,
    by rw [m, out], g3, by rw [Nat.sub_zero]; exact g6, g7,
    (gp _ (by decide)).trans j0.r28, (gp _ (by decide)).trans j0.r29, ?_⟩
  rw [Lt_zero]
  exact ⟨by rw [g4]; exact (BitVec.add_zero _).symm, g5, by simp, stored_nil _ _⟩

/-- The loop's setup, after the sponge. -/
theorem lat0 (hN : N ≤ 336) {s₀ s : State} (h : J6 168 (3 * N) (spOf σ) σ s₀ s) :
    WP isa (.block (([.addi .r3 .r31 840, mov .r4 .r30, .li .r5 0, .li .r6 N] : List Instr) ++ loadQ)) s
      (LAt N σ 0) :=
  lat0' hp hN h.j0 (by rw [h.out]; exact (G_eq _ _).symm)

/-- The loop, with the XOF output at `scratch + 840`. -/
theorem loop_ok' (hN0 : 0 < N) (hN : N ≤ 336) {s : State} (j0 : J0 (spOf σ) σ s)
    (out : bytesAt s.mem ((spOf σ).at' 840) (3 * N) = X N σ) :
    WP isa (rnLoop N) s (LEnd N σ) := by
  refine WP.seq (WP.mono (lat0' hp hN j0 out) fun s₁ h₀ => ?_)
  refine WP.loop (M := isa)
    (fun n s => ∃ t, n = N - t ∧ t < N ∧ (Lt N σ t).length < 256 ∧ LAt N σ t s) ?_ N s₁
    ⟨0, rfl, hN0, by rw [Lt_zero]; decide, h₀⟩
  rintro n s ⟨t, rfl, ht, hl, hs⟩
  refine WP.mono (body_ok hp ht hl hs) fun s' ⟨hs', hz⟩ => ?_
  rw [show isa.eval (.nonzero .d .r12) s' = some (s'.gpr .r12 != 0) from eval_nonzero _ _, hz]
  by_cases e : (Lt N σ (t + 1)).length < 256 ∧ t + 1 < N
  · exact .inr ⟨by simp [e], N - (t + 1), by omega_using [ht], t + 1, rfl, e.2, e.1, hs'⟩
  · exact .inl ⟨by simp [e], LEnd.of_stop ht hs' e⟩

theorem loop_ok (hN0 : 0 < N) (hN : N ≤ 336) {s₀ s : State} (h : J6 168 (3 * N) (spOf σ) σ s₀ s) :
    WP isa (rnLoop N) s (LEnd N σ) :=
  loop_ok' hp hN0 hN h.j0 (by rw [h.out]; exact (G_eq _ _).symm)

/-- A try with `N` iterations, from the registers of the sponge's arguments. -/
theorem rnTry_ok (hN0 : 0 < N) (hN : N ≤ 336) {s : State} (j0 : J0 (spOf σ) σ s) :
    WP isa (rnTry N) s (LEnd N σ) :=
  WP.seq (WP.mono (sponge_ok hp (rate := 168) (outlen := 3 * N) (by decide) (by omega_using [hN]) j0) fun _ h =>
    loop_ok hp hN0 hN h)

/-- The test of `j = 256`. -/
theorem jtest_ok {t : Nat} {s : State} (h : LAt N σ t s) :
    WP isa (.block [.subi .r12 .r5 256]) s fun s' => LAt N σ t s' ∧
      isa.eval (.zero .d .r12) s' = some (decide ((Lt N σ t).length = 256)) := by
  have hk : WP isa (.block [.subi .r12 .r5 256]) s fun s' => s' = s.write .r12 (s.gpr .r5 - BitVec.ofNat 64 256) := by
    prun []
  refine WP.mono hk fun s' e' => ?_
  subst e'
  refine ⟨h.keep hp rfl (fun r _ _ _ _ a => RegUpd.gpr_write_of_ne _ _ a) rfl rfl rfl, ?_⟩
  rw [eval_zero, RegUpd.gpr_write_self, h.at'.r5]
  have hl := Lt_length_le N σ t
  by_cases e : (Lt N σ t).length = 256
  · rw [e]; rfl
  · rw [decide_eq_false e]
    exact congrArg some (beq_eq_false_iff_ne.mpr (by bv_omega))

omit hp in
theorem Lt_all : Lt N σ N = rnFold [] (X N σ) := by
  simp only [Lt]; rw [List.take_of_length_le (by rw [X_length])]

/-- The coefficients the function samples: those of the first 840 bytes if
there are 256 of them, and those of 1008 bytes otherwise. -/
abbrev Lr (σ : State) : List Zq :=
  if (rnFold [] (X 280 σ)).length = 256 then rnFold [] (X 280 σ) else rnFold [] (X 336 σ)

theorem end_ok {s : State} (h : LEnd N σ s) (hL : rnFold [] (X N σ) = Lr σ) :
    WP isa (.block (retJ ++ epi)) s fun s' => s'.gpr .r3 = (if (Lr σ).length = 256 then 1 else 0) ∧
      ((Lr σ).length = 256 → PolyIs s'.mem (σ.gpr .r4) (toPoly (Lr σ))) ∧
      abiPreserved σ s' := by
  obtain ⟨t, h, e⟩ := h
  have hA := h.at'
  rw [e, Lt_all, hL] at hA
  exact WP.mono (retEpi_ok hp h.env hA.r5 hA.len) fun s' ⟨h3, hm, ha⟩ =>
    ⟨h3, fun hf => by rw [hm]; exact stored_polyIs hA.st hf, ha⟩

/-- What the function leaves. -/
abbrev Post (σ s' : State) : Prop :=
  s'.gpr .r3 = (if (Lr σ).length = 256 then 1 else 0) ∧
    ((Lr σ).length = 256 → PolyIs s'.mem (σ.gpr .r4) (toPoly (Lr σ))) ∧ abiPreserved σ s'

/-- After the first try: the test, the second try if it is needed, and the
epilogue. -/
theorem rest_ok {s1 : State} (h1 : LEnd 280 σ s1) :
    WP isa (.seq (.seq (.block [.subi .r12 .r5 256]) (.ite (.zero .d .r12) (.block []) (rnTry 336)))
      (.block (retJ ++ epi))) s1 (Post σ) := by
  obtain ⟨t1, h1, e1⟩ := h1
  refine WP.seq (WP.seq (WP.mono (jtest_ok hp h1) fun s2 ⟨h2, ev⟩ =>
    WP.ite _ ev (fun he => ?_) (fun he => ?_)))
  · simp only [decide_eq_true_eq] at he
    rw [e1, Lt_all] at he
    exact WP.block_nil (end_ok hp ⟨t1, h2, e1⟩ (by rw [Lr, ifT he]))
  · simp only [decide_eq_false_iff_not] at he
    rw [e1, Lt_all] at he
    exact WP.mono (rnTry_ok hp (N := 336) (by decide) (by decide) ⟨h2.env, h2.r29, h2.r28⟩)
      fun s3 h3 => end_ok hp h3 (by rw [Lr, ifF he])

/-- The function, from an entry state whose regions are those of a call. -/
theorem correct : WP isa Impl.MlDsa.PPC64LE.Sample.rejNTT σ (Post σ) := by
  unfold rejNTT
  refine WP.seq (WP.mono (pro_rn hp rfl rfl rfl rfl) fun _ ⟨j1, _⟩ => ?_)
  exact WP.seq (WP.mono (rnTry_ok hp (N := 280) (by decide) (by decide) j1) fun s1 h1 => rest_ok hp h1)

/-- The prologue keeps the XOF output at `scratch + 840`. -/
theorem pro_buf : WP isa (.block (pro .r5 .r4 .r3 [.li .r28 34] [])) σ fun s =>
    bytesAt s.mem ((spOf σ).at' 840) 840 = bytesAt σ.mem ((spOf σ).at' 840) 840 := by
  have fs := hp.fscr
  rw [show pro .r5 .r4 .r3 [.li .r28 34] [] = ([.mflr .r0, .store .d .r27 .r5 2000, .store .d .r28 .r5 2008,
      .store .d .r29 .r5 2016, .store .d .r30 .r5 2024, .store .d .r31 .r5 2032, .store .d .r0 .r5 2040] :
      List Instr) ++ ([mov .r31 .r5, mov .r30 .r4, mov .r29 .r3, .li .r28 34] : List Instr) from rfl,
    WP.block_append_iff]
  refine WP.mono (save_ok hp (scr := .r5) rfl (by decide)) fun s1 ⟨_, _, _, _, m1⟩ => ?_
  have hk : WP isa (.block ([mov .r31 .r5, mov .r30 .r4, mov .r29 .r3, .li .r28 34] : List Instr)) s1
      fun s2 => s2.mem = s1.mem := by
    prun []
  refine WP.mono hk fun s2 m2 => ?_
  have fr : Frame [⟨σ.gpr .r5 + BitVec.ofNat 64 2000, 48⟩] σ.mem s2.mem := by
    rw [m2, m1]
    refine ((((((Frame.refl _ _).writeW (List.mem_singleton_self _) _ ?_).writeW (List.mem_singleton_self _) _ ?_).writeW
      (List.mem_singleton_self _) _ ?_).writeW (List.mem_singleton_self _) _ ?_).writeW
      (List.mem_singleton_self _) _ ?_).writeW (List.mem_singleton_self _) _ ?_ <;>
      exact Offset.contains _ (by omega_using []) (by omega_using []) (by omega_using [])
  exact MlKem.bytesAt_frame fr (fun r hr => by
    rw [List.mem_singleton] at hr; subst hr
    exact Offset.disjoint _ (by omega_using []) (by omega_using []) (by omega_using [])) (by decide)

/-- `vg_mldsa_rej_ntt_from`: the function, with the first 840 bytes of
XOF output at `scratch + 840`. -/
theorem correctFrom (hb : bytesAt σ.mem ((spOf σ).at' 840) 840 = X 280 σ) :
    WP isa Impl.MlDsa.PPC64LE.Sample.rejFrom σ (Post σ) := by
  unfold rejFrom
  refine WP.seq (WP.mono (WP.and (pro_rn hp rfl rfl rfl rfl) (pro_buf hp)) fun s0 ⟨⟨j1, _⟩, b1⟩ => ?_)
  exact WP.seq (WP.mono (loop_ok' hp (N := 280) (by decide) (by decide) j1 (by rw [b1]; exact hb))
    fun s1 h1 => rest_ok hp h1)

end

end VG.Proof.MlDsa.PPC64LE.Sample.RejNtt

end

end

/-!
# ML-DSA on PPC64LE: `vg_mldsa_rej_ntt_poly`, constant time but for the seed, and `Verified`

As on 32-bit ARM (`Proof/MlDsa/Arm/Sample/RejNttCT.lean`). Two runs from
entry states whose seeds (the declared leak), pointers and stack pointers
agree leak the same (`all_ct`): the prologue and the blocks around the loops
by the taint analysis, each try (`rnTry_ct`): the sponge by `sponge_ct`, and
the loop, whose
exit and stores depend on the XOF output, by relating the two runs
iteration by iteration (`body_ct`): both are at the same iteration with the
same coefficients sampled, so each store goes to the same address and the
loop stops at the same iteration; so the test of whether the first try
sampled 256 coefficients agrees too.
-/

@[expose] public section

namespace VG.Proof.MlDsa.PPC64LE.Sample.RejNtt

open VG VG.PPC64LE
open VG.Proof.MlDsa.PPC64LE.Sample
open VG.Impl.MlDsa.PPC64LE.Sample
open VG.Proof.MlDsa.Sample
open VG.Proof.MlKem.PPC64LE (relct_noMem relct_nil)
open VG.Proof.MlKem.PPC64LE.Sample (taint_block relct_wp)
open VG.Spec.MlDsa (Zq q G)
open VG.Proof.MlDsa (PolyIs)
open VG.Spec.Sha3 (bytesAt rates)

/-- Two runs, from entry states that agree on the public data. -/
structure Two (σ₁ σ₂ : State) : Prop where
  hp₁ : SpOk (spOf σ₁) σ₁
  hp₂ : SpOk (spOf σ₂) σ₂
  sp : σ₁.sp = σ₂.sp
  r3 : σ₁.gpr .r3 = σ₂.gpr .r3
  r4 : σ₁.gpr .r4 = σ₂.gpr .r4
  r5 : σ₁.gpr .r5 = σ₂.gpr .r5
  B : B σ₁ = B σ₂

section
variable {σ₁ σ₂ : State} (h : Two σ₁ σ₂)
include h

theorem sp_eq : spOf σ₂ = spOf σ₁ := by simp only [spOf, h.r3, h.r4, h.r5]

theorem X_eq (N : Nat) : X N σ₁ = X N σ₂ := by simp only [X, h.B]

theorem Lt_eq (N t : Nat) : Lt N σ₁ t = Lt N σ₂ t := by simp only [Lt, X_eq h]

theorem lsp {N N' t t' : Nat} {a b : State} (ha : LAt N σ₁ t a) (hb : LAt N' σ₂ t' b) : a.sp = b.sp := by
  rw [ha.env.sp, hb.env.sp, h.sp]

/-! ## The loop -/

theorem body_ct {N t : Nat} (ht : t < N) :
    RelCT isa (fun a b => (Lt N σ₁ t).length < 256 ∧ LAt N σ₁ t a ∧ LAt N σ₂ t b) (.block rnBody) fun a b =>
      (LAt N σ₁ (t + 1) a ∧ (a.gpr .r12 != 0) = decide ((Lt N σ₁ (t + 1)).length < 256 ∧ t + 1 < N)) ∧
      (LAt N σ₂ (t + 1) b ∧ (b.gpr .r12 != 0) = decide ((Lt N σ₂ (t + 1)).length < 256 ∧ t + 1 < N)) := by
  refine relct_wp ?_ fun a b hab =>
    ⟨body_ok h.hp₁ ht hab.1 hab.2.1, body_ok h.hp₂ ht (by rw [← Lt_eq h]; exact hab.1) hab.2.2⟩
  exact taint_block [.r3, .r4] (fun a b hab => lsp h hab.2.1 hab.2.2) (fun a b hab r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · rw [hab.2.1.r3, hab.2.2.r3, h.r5]
    · rw [hab.2.1.at'.r4, hab.2.2.at'.r4, Lt_eq h, sp_eq h]) (by taint_decide)

theorem loop_ct {N : Nat} (hN : 0 < N) :
    RelCT isa (fun a b => LAt N σ₁ 0 a ∧ LAt N σ₂ 0 b) (.loop (.block rnBody) (.nonzero .d .r12)) fun a b =>
      LEnd N σ₁ a ∧ LEnd N σ₂ b := by
  refine RelCT.mono (RelCT.loop (M := isa) (body := .block rnBody) (c := .nonzero .d .r12)
    (Q := fun a b => LEnd N σ₁ a ∧ LEnd N σ₂ b)
    (fun n a b => ∃ t, (t < N ∧ n = N - t) ∧ (Lt N σ₁ t).length < 256 ∧ LAt N σ₁ t a ∧ LAt N σ₂ t b)
    (fun n => ?_) N)
    (fun a b hab => ⟨0, ⟨hN, rfl⟩, by rw [Lt_zero]; decide, hab⟩) (fun _ _ h => h)
  refine RelCT.mono (RelCT.exists_ fun t => ?_) (fun _ _ hab => hab) (fun _ _ h => h)
  by_cases ht : t < N ∧ n = N - t
  · refine RelCT.mono (P := fun a b => (Lt N σ₁ t).length < 256 ∧ LAt N σ₁ t a ∧ LAt N σ₂ t b)
      (body_ct h ht.1) (fun _ _ hab => hab.2) fun a b ⟨⟨i₁, z₁⟩, ⟨i₂, z₂⟩⟩ => ⟨?_, fun e => ?_, fun e => ?_⟩
    · rw [eval_nonzero, eval_nonzero, z₁, z₂, Lt_eq h]
    · have e' : ¬ ((Lt N σ₁ (t + 1)).length < 256 ∧ t + 1 < N) := by
        have e' : (a.gpr .r12 != 0) = false := by rw [eval_nonzero] at e; exact Option.some.inj e
        rw [z₁] at e'; simpa using e'
      exact ⟨LEnd.of_stop ht.1 i₁ e', LEnd.of_stop ht.1 i₂ (by rw [← Lt_eq h]; exact e')⟩
    · have e' : (Lt N σ₁ (t + 1)).length < 256 ∧ t + 1 < N := by
        have e' : (a.gpr .r12 != 0) = true := by rw [eval_nonzero] at e; exact Option.some.inj e
        rw [z₁] at e'; simpa using e'
      exact ⟨N - (t + 1), by omega_using [ht, e'], t + 1, ⟨e'.2, rfl⟩, e'.1, i₁, i₂⟩
  · exact RelCT.of_false fun _ _ hab => ht hab.1

/-! ## The whole function -/

/-- A try with `N` iterations: the sponge, and the loop. -/
theorem rnTry_ct {N : Nat} (hN0 : 0 < N) (hN : N ≤ 336) :
    RelCT isa (fun a b => J0 (spOf σ₁) σ₁ a ∧ J0 (spOf σ₁) σ₂ b) (rnTry N) fun a b => LEnd N σ₁ a ∧ LEnd N σ₂ b := by
  have hp₁ := h.hp₁
  have hp₂ := h.hp₂
  have eP := sp_eq h
  have hp₂' : SpOk (spOf σ₁) σ₂ := eP ▸ hp₂
  refine RelCT.seq (R := fun a b => (∃ x, J6 168 (3 * N) (spOf σ₁) σ₁ x a) ∧ (∃ y, J6 168 (3 * N) (spOf σ₁) σ₂ y b))
    (relct_wp (sponge_ct hp₁ hp₂' h.sp (by decide) (by omega_using [hN])) fun a b hab =>
      ⟨WP.mono (sponge_ok hp₁ (by decide) (by omega_using [hN]) hab.1) fun _ x => ⟨_, x⟩,
        WP.mono (sponge_ok hp₂' (by decide) (by omega_using [hN]) hab.2) fun _ x => ⟨_, x⟩⟩) ?_
  exact RelCT.seq (R := fun a b => LAt N σ₁ 0 a ∧ LAt N σ₂ 0 b)
    (relct_wp (relct_noMem rfl) fun a b ⟨⟨x, ha⟩, ⟨y, hb⟩⟩ =>
      ⟨lat0 hp₁ hN ha, lat0 hp₂ hN (by rw [eP]; exact hb)⟩) (loop_ct h hN0)

/-- After the first try. -/
theorem rest_ct : RelCT isa (fun a b => LEnd 280 σ₁ a ∧ LEnd 280 σ₂ b)
    (.seq (.seq (.block [.subi .r12 .r5 256]) (.ite (.zero .d .r12) (.block []) (rnTry 336)))
      (.block (retJ ++ epi))) fun _ _ => True := by
  have hp₁ := h.hp₁
  have hp₂ := h.hp₂
  have eP := sp_eq h
  refine RelCT.seq (R := fun (a b : State) => (∃ N t, LAt N σ₁ t a) ∧ (∃ N t, LAt N σ₂ t b)) ?_ ?_
  · refine RelCT.seq (R := fun (a b : State) =>
        ((∃ N t, LAt N σ₁ t a) ∧ isa.eval (.zero .d .r12) a = some (decide ((Lt 280 σ₁ 280).length = 256))) ∧
        ((∃ N t, LAt N σ₂ t b) ∧ isa.eval (.zero .d .r12) b = some (decide ((Lt 280 σ₂ 280).length = 256))))
      (relct_wp (relct_noMem rfl) fun a b ⟨⟨t₁, ha, e₁⟩, ⟨t₂, hb, e₂⟩⟩ =>
        ⟨WP.mono (jtest_ok hp₁ ha) fun _ ⟨x, ev⟩ => ⟨⟨_, _, x⟩, by rw [ev, e₁]⟩,
          WP.mono (jtest_ok hp₂ hb) fun _ ⟨x, ev⟩ => ⟨⟨_, _, x⟩, by rw [ev, e₂]⟩⟩) ?_
    refine RelCT.ite (fun a b hab => by rw [hab.1.2, hab.2.2, Lt_eq h]) ?_ ?_
    · exact RelCT.mono relct_nil (fun _ _ h => h) fun a b hab => ⟨hab.1.1.1, hab.1.2.1⟩
    · refine RelCT.mono (rnTry_ct h (N := 336) (by decide) (by decide)) (fun a b hab => ⟨?_, ?_⟩)
        fun a b ⟨⟨_, x₁, _⟩, ⟨_, x₂, _⟩⟩ => ⟨⟨_, _, x₁⟩, ⟨_, _, x₂⟩⟩
      · obtain ⟨_, _, x⟩ := hab.1.1.1
        exact ⟨x.env, x.r29, x.r28⟩
      · obtain ⟨_, _, x⟩ := hab.1.2.1
        exact eP ▸ ⟨x.env, x.r29, x.r28⟩
  exact retEpi_ct (fun a b ⟨⟨_, _, ha⟩, ⟨_, _, hb⟩⟩ => lsp h ha hb)
    fun a b ⟨⟨_, _, ha⟩, ⟨_, _, hb⟩⟩ => by rw [ha.env.r31, hb.env.r31]; exact h.r5

theorem all_ct : RelCT isa (fun a b => a = σ₁ ∧ b = σ₂) Impl.MlDsa.PPC64LE.Sample.rejNTT fun _ _ => True := by
  have hp₁ := h.hp₁
  have hp₂ := h.hp₂
  have eP := sp_eq h
  have hp₂' : SpOk (spOf σ₁) σ₂ := eP ▸ hp₂
  refine RelCT.seq (R := fun a b => J0 (spOf σ₁) σ₁ a ∧ J0 (spOf σ₁) σ₂ b) (relct_wp (pro_rn_ct
    (fun a b hab => by rw [hab.1, hab.2]; exact h.sp) fun a b hab => by rw [hab.1, hab.2]; exact h.r5)
    fun a b hab => ⟨?_, ?_⟩) ?_
  · rw [hab.1]; exact WP.mono (pro_rn hp₁ rfl rfl rfl rfl) fun _ x => x.1
  · rw [hab.2]; exact WP.mono (pro_rn hp₂' h.r3.symm h.r4.symm h.r5.symm rfl) fun _ x => x.1
  exact RelCT.seq (rnTry_ct h (N := 280) (by decide) (by decide)) (rest_ct h)

/-- `vg_mldsa_rej_ntt_from`, from runs with the XOF output at `scratch + 840`. -/
theorem from_ct (hb₁ : bytesAt σ₁.mem ((spOf σ₁).at' 840) 840 = X 280 σ₁)
    (hb₂ : bytesAt σ₂.mem ((spOf σ₂).at' 840) 840 = X 280 σ₂) :
    RelCT isa (fun a b => a = σ₁ ∧ b = σ₂) Impl.MlDsa.PPC64LE.Sample.rejFrom fun _ _ => True := by
  have hp₁ := h.hp₁
  have hp₂ := h.hp₂
  have eP := sp_eq h
  have hp₂' : SpOk (spOf σ₁) σ₂ := eP ▸ hp₂
  refine RelCT.seq (R := fun (a b : State) => (J0 (spOf σ₁) σ₁ a ∧ bytesAt a.mem ((spOf σ₁).at' 840) (3 * 280) = X 280 σ₁) ∧
      (J0 (spOf σ₂) σ₂ b ∧ bytesAt b.mem ((spOf σ₂).at' 840) (3 * 280) = X 280 σ₂))
    (relct_wp (pro_rn_ct
    (fun a b hab => by rw [hab.1, hab.2]; exact h.sp) fun a b hab => by rw [hab.1, hab.2]; exact h.r5)
    fun a b hab => ⟨?_, ?_⟩) ?_
  · rw [hab.1]; exact WP.mono (WP.and (pro_rn hp₁ rfl rfl rfl rfl) (pro_buf hp₁)) fun _ x => ⟨x.1.1, x.2.trans hb₁⟩
  · rw [hab.2]; exact WP.mono (WP.and (pro_rn hp₂ rfl rfl rfl rfl) (pro_buf hp₂)) fun _ x => ⟨x.1.1, x.2.trans hb₂⟩
  refine RelCT.seq (RelCT.seq (R := fun a b => LAt 280 σ₁ 0 a ∧ LAt 280 σ₂ 0 b)
    (relct_wp (relct_noMem rfl) fun a b ⟨⟨j₁, o₁⟩, ⟨j₂, o₂⟩⟩ =>
      ⟨lat0' hp₁ (by decide) j₁ o₁, lat0' hp₂ (by decide) j₂ o₂⟩) (loop_ct h (by decide))) (rest_ct h)

end

/-! ## `Verified` -/

theorem spOk_of {s : State} (h : (Proof.MlDsa.rejNTTContract PPC64LE.abi 48).pre s) : SpOk (spOf s) s := by
  sig_pre [Proof.MlDsa.rejNTTContract, Proof.MlDsa.rejNTTSig, PPC64LE.abi, PPC64LE.argRegs] at h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  exact ⟨by rw [h1]; exact List.mem_singleton_self _, h2, h3, h4, h5, h6, h7, h8, show (34 : Nat) < 2 ^ 64 by decide, h10, h11, h0⟩

theorem leakBytes_inj : ∀ {a b : List Byte}, a.map (fun x => x.toNat) = b.map (fun x => x.toNat) → a = b
  | [], [], _ => rfl
  | x :: a, y :: b, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [BitVec.eq_of_toNat_eq h.1, leakBytes_inj h.2]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

/-- A state satisfying the precondition. -/
def satState : State where
  gpr r := match r with
    | .r3 => 0x1000 | .r4 => 0x2000 | .r5 => 0x3000 | _ => 0
  lr := 0
  sp := 0x8000
  mem _ := 0
  rd := [⟨0x1000, 34⟩]
  wr := [⟨0x2000, 1024⟩, ⟨0x3000, 2048⟩]

end VG.Proof.MlDsa.PPC64LE.Sample.RejNtt

namespace VG.Proof.MlDsa.PPC64LE.Sample

open VG VG.PPC64LE
open VG.Proof.MlDsa.Sample
open RejNtt

theorem rejNTT_verified :
    Verified PPC64LE.target Impl.MlDsa.PPC64LE.Sample.rejNTT (Proof.MlDsa.rejNTTContract PPC64LE.abi 48) := by
  refine ⟨fun s hs => ?_, fun s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hpub e₁ e₂ => ?_, ?_⟩
  · obtain ⟨t, s', he, h3, hpoly, ha⟩ := correct (spOk_of hs)
    refine ⟨t, s', he, ha, ?_⟩
    sig_post [Proof.MlDsa.rejNTTContract, Proof.MlDsa.rejNTTSig, PPC64LE.abi, PPC64LE.argRegs]
    rw [h3]
    by_cases h1 : (rnFold [] (X 280 s)).length = 256
    · rw [Lr, ifT h1, ifT h1] at *
      have hpi := hpoly h1
      exact ⟨fun _ => hpi.1, .inl ⟨rfl, { Spec.MlDsa.minBounds with rejNTT := 840 }, by
        show Spec.MlDsa.rejNTTPoly (3 * 280) _ = _
        exact (rejNTT_some h1).trans (congrArg some hpi.2.symm)⟩⟩
    · simp only [Lr, ifF h1] at hpoly ⊢
      by_cases hf : (rnFold [] (X 336 s)).length = 256
      · rw [ifT hf]
        have hpi := hpoly hf
        exact ⟨fun _ => hpi.1, .inl ⟨rfl, { Spec.MlDsa.minBounds with rejNTT := 1008 }, by
          show Spec.MlDsa.rejNTTPoly (3 * 336) _ = _
          exact (rejNTT_some hf).trans (congrArg some hpi.2.symm)⟩⟩
      · rw [ifF hf]
        exact ⟨fun e => absurd e (by decide), .inr ⟨rfl, rejNTT_none (B := 3 * 336) (by decide) (by decide) hf⟩⟩
  · sig_pub [Proof.MlDsa.rejNTTContract, Proof.MlDsa.rejNTTSig, PPC64LE.abi, PPC64LE.argRegs] at hpub
    obtain ⟨hsp, hb, h3, h4, h5⟩ := hpub
    exact (all_ct ⟨spOk_of h₁, spOk_of h₂, hsp, h3, h4, h5, leakBytes_inj hb⟩ s₁ s₂ t₁ t₂ s₁' s₂' ⟨rfl, rfl⟩
      e₁ e₂).1
  · refine ⟨satState, ?_⟩
    sig_apply_check
    · decide +kernel
    · sig_reduce [Proof.MlDsa.rejNTTContract, Proof.MlDsa.rejNTTSig, PPC64LE.abi, PPC64LE.argRegs]
      sig_and_intros
      all_goals first
        | trivial
        | decide +kernel

end VG.Proof.MlDsa.PPC64LE.Sample
