module

-- separate module: it needs none of the kernels `Inst` imports, so it builds in parallel with them
public import VerifiedGarbage.Impl.MlDsa.PPC64LE.PreparedKey.Prepare
public import VerifiedGarbage.Proof.MlDsa.Prepare
public import VerifiedGarbage.Proof.MlDsa.PPC64LE.Verify.SampA
import VerifiedGarbage.Proof.MlDsa.PPC64LE.Copy
import VerifiedGarbage.Proof.MlDsa.PPC64LE.KeyGen.Steps
import VerifiedGarbage.Proof.MlDsa.KeyGen.Masked
import VerifiedGarbage.Proof.MlDsa.KeyGen.Leak
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.MlKem.PPC64LE.SampleCT
import VerifiedGarbage.Proof.Framework.PPC64LE.RegUpd
import VerifiedGarbage.Proof.Framework.PPC64LE.Exec
import VerifiedGarbage.Proof.Framework.PPC64LE.Step
import VerifiedGarbage.Proof.Framework.PPC64LE.Taint
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Impl.MlDsa.PPC64LE.PreparedKey.Prepare
meta import VerifiedGarbage.Proof.Framework.PPC64LE.Taint
meta import VerifiedGarbage.Spec.MlDsa.MatrixKey
meta import VerifiedGarbage.Impl.MlDsa.KeyForm

/-!
# ML-DSA on PPC64LE: preparing keys

`vg_mldsa*_prepare_verifying_key_matrix` and `vg_mldsa*_prepare_signing_key_matrix`
(`Impl/MlDsa/PPC64LE/PreparedKey/Prepare.lean`), piece by piece as verification
(`Verify/Top.lean`), in a layout of their own (`play`): `scratch`, the
stack and `prepared` written, the key only read. `Core` is what holds between
the pieces: our caller's registers saved in `scratch`, the key copied, the
first polynomials of the key and entries of `Â` in their slots, and in `r24` 1
if every entry of `Â` so far was sampled within its bound and 0 if not. A
piece writes the slots `J`, none of them in use (`Core.keep`). Two runs agree on
the pointers and on `ρ` (`PPub`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.PPC64LE.Prepare

open VG VG.PPC64LE VG.Proof.MlKem.PPC64LE
open VG.Impl.MlDsa (KeyKind)
open VG.Impl.MlDsa.PPC64LE (copyW)
open VG.Impl.MlDsa.PPC64LE.PreparedKey
open VG.Impl.MlDsa.PPC64LE.Verify (Prims sc oSS oP pS nttAt bitUnpackAt unpackT1At)
open VG.Impl.MlDsa.PPC64LE.KeyGen (Ptr Arg callAt seqR and2 pairAt)
open VG.Impl.MlKem.PPC64LE (topSave topEnd)
open VG.Impl.Sha3.PPC64LE.Stream (mov)
open VG.Proof.MlDsa.PPC64LE.KeyGen (Site OkW ix tri lpa PtrIn Piece Two Rel2 rel_of relStart reg disjW disjW' Callee
  Regs2 keepD bytes_keepW polyIs_keepW taint31 taint4 Str)
open VG.Proof.MlDsa.PPC64LE.Verify (VPrimsOk vptr_ok)
open VG.Proof.MlDsa (PolyIs Reduced)
open VG.Proof.MlDsa.Prepare
open VG.Proof.MlDsa.Sample (rnFold rejNTT_some rejNTT_none)
open VG.Proof.MlDsa.Verify (vRho aSeed)
open VG.Spec.MlDsa
open VG.Spec.Sha3 (bytesAt)

/-- The size of `scratch`. -/
abbrev scrLen (p : Params) : Nat := scratchWords p * 8

/-- 1 if `P`, and otherwise 0. -/
def bit (P : Prop) [Decidable P] : BitVec 64 := if P then 1 else 0

theorem bit_and {P Q R : Prop} [Decidable P] [Decidable Q] [Decidable R] (h : P ∧ Q ↔ R) : bit P &&& bit Q = bit R := by
  unfold bit
  by_cases hP : P <;> by_cases hQ : Q
  · rw [ite_eq_left hP, ite_eq_left hQ, ite_eq_left (h.mp ⟨hP, hQ⟩)]; rfl
  · rw [ite_eq_left hP, ite_eq_right hQ, ite_eq_right fun r => hQ (h.mpr r).2]; rfl
  · rw [ite_eq_right hP, ite_eq_right fun r => hP (h.mpr r).1]; exact BitVec.zero_and
  · rw [ite_eq_right hP, ite_eq_right fun r => hP (h.mpr r).1]; exact BitVec.zero_and

/-- The sampler of two entries samples a seed's polynomial if it is `Full`. -/
theorem lr_full (B : List Byte) : (Sample.Pair.Lr B).length = 256 ↔ Full B := by
  unfold Sample.Pair.Lr
  by_cases h : (rnFold [] (G B (3 * 280))).length = 256
  · rw [ite_eq_left h]
    refine ⟨fun _ => ?_, fun _ => h⟩
    by_cases hf : Full B
    · exact hf
    · have h1 := rejNTT_none (ρ := B) (B := 1008) (B' := 3 * 280) (by decide) (by decide) hf
      rw [rejNTT_some h] at h1
      exact absurd h1 (by simp)
  · rw [ite_eq_right h]; exact Iff.rfl

/-- What a stream leaves: whether its seed is `Full`, and then its polynomial. -/
theorem str_bit {B : List Byte} {r : BitVec 64} {m : Mem} {O : Addr} (h : Str B r m O) :
    r = bit (Full B) ∧ (Full B → PolyIs m O (ent B)) := by
  have hr : r = bit (Full B) := by
    rw [h.det]; unfold bit
    by_cases hf : Full B
    · rw [ite_eq_left hf, ite_eq_left ((lr_full B).mpr hf)]
    · rw [ite_eq_right hf, ite_eq_right fun e => hf ((lr_full B).mp e)]
  refine ⟨hr, fun hf => ?_⟩
  have hp := (h.ok (by rw [hr, bit, ite_eq_left hf])).2
  rw [hf.max] at hp
  exact hp

/-! ## The parameter sets -/

/-- What the proof uses of a parameter set and a kind of key. -/
structure PF (p : Params) (k : KeyKind) : Prop where
  k8 : 4 ≤ p.k ∧ p.k ≤ 8
  l7 : 4 ≤ p.ℓ ∧ p.ℓ ≤ 7
  kl : 32 ≤ k.len p
  kb : keyB p k < 2 ^ 31
  scr : 32768 ≤ scrLen p
  pk : p.pkLen = 32 + 320 * p.k
  sk : t0Off p p.k ≤ p.skLen
  dv : 8 * (k.len p / 8) = k.len p
  lt : k.len p < 2 ^ 15
  ev : 2 * (p.k * p.ℓ / 2) = p.k * p.ℓ

theorem PF.of {p : Params} (h : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) (k : KeyKind) : PF p k := by
  rcases h with rfl | rfl | rfl <;> cases k <;>
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel⟩

/-! ## The precondition -/

section
variable (σ : State)

abbrev aKey : Addr := σ.gpr .r3
abbrev aOut : Addr := σ.gpr .r4
abbrev aScr : Addr := σ.gpr .r5

end

/-- The precondition of the contracts, with `STK` bytes of stack. -/
structure PPre (p : Params) (k : KeyKind) (STK : Nat) (σ : State) : Prop where
  stk : STK ≤ σ.sp.toNat
  rd : σ.rd = [reg (aKey σ) (k.len p)]
  wr : σ.wr = [reg (aOut σ) (keyB p k), reg (aScr σ) (scrLen p)]
  d_ko : (reg (aKey σ) (k.len p)).Disjoint (reg (aOut σ) (keyB p k))
  d_kc : (reg (aKey σ) (k.len p)).Disjoint (reg (aScr σ) (scrLen p))
  d_oc : (reg (aOut σ) (keyB p k)).Disjoint (reg (aScr σ) (scrLen p))
  b_k : (below σ.sp STK).Disjoint (reg (aKey σ) (k.len p))
  b_o : (below σ.sp STK).Disjoint (reg (aOut σ) (keyB p k))
  b_c : (below σ.sp STK).Disjoint (reg (aScr σ) (scrLen p))
  l_k : (⟨σ.sp + 16, 8⟩ : Region).Disjoint (reg (aKey σ) (k.len p))
  l_o : (⟨σ.sp + 16, 8⟩ : Region).Disjoint (reg (aOut σ) (keyB p k))
  l_c : (⟨σ.sp + 16, 8⟩ : Region).Disjoint (reg (aScr σ) (scrLen p))
  f_k : (aKey σ).toNat + k.len p ≤ 2 ^ 64
  f_o : (aOut σ).toNat + keyB p k ≤ 2 ^ 64
  f_c : (aScr σ).toNat + scrLen p ≤ 2 ^ 64

/-- The key on entry. -/
abbrev keyOf (p : Params) (k : KeyKind) (σ : State) : List Byte := bytesAt σ.mem (aKey σ) (k.len p)

/-- What two runs agree on: the pointers and `ρ`. -/
def PPub (p : Params) (k : KeyKind) (σ₁ σ₂ : State) : Prop :=
  σ₁.sp = σ₂.sp ∧ vRho (keyOf p k σ₁) = vRho (keyOf p k σ₂) ∧ aKey σ₁ = aKey σ₂ ∧ aOut σ₁ = aOut σ₂ ∧
    aScr σ₁ = aScr σ₂

/-! ## The buffers -/

/-- The sizes of the buffers. -/
abbrev psz (p : Params) (k : KeyKind) (STK : Nat) : List Nat := [scrLen p, STK, k.len p, keyB p k, k.len p]

/-- `scratch` (0), the stack (1), the key (2, and 4) and `prepared` (3). -/
def play (p : Params) (k : KeyKind) (STK : Nat) (σ : State) : Lay :=
  ⟨fun i => [aScr σ, σ.sp - BitVec.ofNat 64 STK, aKey σ, aOut σ, aKey σ].getD i 0, psz p k STK⟩

/-- The buffers written. -/
abbrev pWb : List Nat := [0, 1, 3]

theorem play_ok {p : Params} {k : KeyKind} {STK : Nat} {σ : State} (hp : PPre p k STK σ) : OkW (play p k STK σ) pWb := by
  have es : (⟨σ.sp - BitVec.ofNat 64 STK, STK⟩ : Region) = below σ.sp STK := rfl
  refine ⟨fun i hi => ?_, fun i hi j hj hij hw => ?_⟩
  · simp only [play, List.length_cons, List.length_nil] at hi
    rcases (by omega_using [hi] : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl
    · exact hp.f_c
    · show (σ.sp - BitVec.ofNat 64 STK).toNat + STK ≤ 2 ^ 64
      have := hp.stk; have := σ.sp.isLt; bv_omega
    · exact hp.f_k
    · exact hp.f_o
    · exact hp.f_k
  · simp only [play, List.length_cons, List.length_nil] at hi hj
    simp only [pWb, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases (by omega_using [hi] : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl <;>
    rcases (by omega_using [hj] : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with rfl | rfl | rfl | rfl | rfl <;>
    simp only [Lay.buf, play, Lay.size, List.getD_cons_zero, List.getD_cons_succ] <;>
    first | omega | (try rw [es])
    exacts [hp.b_c.symm, hp.d_kc.symm, hp.d_oc.symm, hp.d_kc.symm, hp.b_c, hp.b_k, hp.b_o, hp.b_k, hp.d_kc, hp.b_k.symm,
      hp.d_ko, hp.d_oc, hp.b_o.symm, hp.d_ko.symm, hp.d_ko.symm, hp.d_kc, hp.b_k.symm, hp.d_ko]

theorem play_pub {p : Params} {k : KeyKind} {STK : Nat} {σ₁ σ₂ : State} (h : PPub p k σ₁ σ₂) :
    play p k STK σ₁ = play p k STK σ₂ := by
  obtain ⟨e0, -, e1, e2, e3⟩ := h
  simp only [play, aKey, aOut, aScr] at *
  rw [e0, e1, e2, e3]

/-- `sepB`, of its parts. -/
theorem sepB_of {sz : List Nat} {i o l j o' l' : Nat} (hi : i < sz.length) (hj : j < sz.length)
    (h1 : o + l ≤ sz.getD i 0) (h2 : o' + l' ≤ sz.getD j 0) (h : i ≠ j ∨ o + l ≤ o' ∨ o' + l' ≤ o) :
    sepB sz (i, o, l) (j, o', l') = true := by
  simp only [sepB, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq]
  exact ⟨⟨⟨⟨hi, hj⟩, h1⟩, h2⟩, by rwa [or_assoc]⟩

section
variable (p : Params) (k : KeyKind)

/-- A region that the pieces write: in `scratch`, after our caller's registers; the stack; or a slot of `J`. -/
def Safe (STK : Nat) (J : Nat → Prop) (w : Nat × Nat × Nat) : Prop :=
  (w.1 = 0 ∧ 912 ≤ w.2.1 ∧ w.2.1 + w.2.2 ≤ 32768) ∨ w = (1, 0, STK) ∨
    ∃ j, J j ∧ w = (3, matrixKeyRows (k.len p) + 1024 * j, 1024) ∧ matrixKeyRows (k.len p) + 1024 * j + 1024 ≤ keyB p k

/-- A region that the pieces keep. -/
def Held (J : Nat → Prop) (w : Nat × Nat × Nat) : Prop :=
  w = (0, 840, 72) ∨ w = (2, 0, k.len p) ∨ w = (3, 0, k.len p) ∨
    ∃ j, ¬J j ∧ w = (3, matrixKeyRows (k.len p) + 1024 * j, 1024) ∧ matrixKeyRows (k.len p) + 1024 * j + 1024 ≤ keyB p k

variable {p k}

theorem safe_sep {STK : Nat} {J : Nat → Prop} (hscr : 32768 ≤ scrLen p) {w : Nat × Nat × Nat} (hw : Held p k J w)
    {W : List (Nat × Nat × Nat)} (h : ∀ v ∈ W, Safe p k STK J v) : sepAll (psz p k STK) w W = true := by
  have h1 : k.len p + 8 ≤ matrixKeyRows (k.len p) := MatrixKey.rows_ge _
  have h2 : k.len p + 8 ≤ keyB p k := MatrixKey.len_le p _
  refine List.all_eq_true.mpr fun ⟨j, o', l'⟩ hv => ?_
  have hj : j < 5 ∧ o' + l' ≤ (psz p k STK).getD j 0 := by
    rcases h _ hv with ⟨e, -, h⟩ | e | ⟨i, -, e, h⟩
    · obtain rfl : j = 0 := e
      exact ⟨by decide, Nat.le_trans h hscr⟩
    · cases e; exact ⟨by decide, Nat.le_of_eq (Nat.zero_add _)⟩
    · cases e; exact ⟨by decide, h⟩
  have hs := h _ hv
  rcases hw with rfl | rfl | rfl | ⟨i, hi, rfl, hle⟩
  · refine sepB_of (show 0 < 5 by decide) hj.1 (Nat.le_trans (by decide) hscr) hj.2 ?_
    rcases hs with ⟨-, h, -⟩ | e | ⟨i, -, e, -⟩
    · exact .inr (.inl h)
    · cases e; exact .inl (by decide)
    · cases e; exact .inl (by decide)
  · refine sepB_of (show 2 < 5 by decide) hj.1 (Nat.le_of_eq (Nat.zero_add _)) hj.2 (.inl ?_)
    rcases hs with ⟨e, -⟩ | e | ⟨i, -, e, -⟩
    · obtain rfl : j = 0 := e
      decide
    · cases e; decide
    · cases e; decide
  · refine sepB_of (show 3 < 5 by decide) hj.1 (show 0 + k.len p ≤ keyB p k by omega_using [h2]) hj.2 ?_
    rcases hs with ⟨e, -⟩ | e | ⟨i, -, e, -⟩
    · obtain rfl : j = 0 := e
      exact .inl (by decide)
    · cases e; exact .inl (by decide)
    · cases e; exact .inr (.inl (by omega_using [h1]))
  · refine sepB_of (show 3 < 5 by decide) hj.1 hle hj.2 ?_
    rcases hs with ⟨e, -⟩ | e | ⟨i', hi', e, -⟩
    · obtain rfl : j = 0 := e
      exact .inl (by decide)
    · cases e; exact .inl (by decide)
    · cases e
      have : i ≠ i' := fun e => hi (e ▸ hi')
      exact .inr (by omega_using [this])

theorem safe_wb {STK : Nat} {J : Nat → Prop} {w : Nat × Nat × Nat} (h : Safe p k STK J w) : w.1 ∈ pWb := by
  rcases h with ⟨h, -⟩ | h | ⟨j, -, h, -⟩ <;> rw [h]
  exacts [(by decide : 0 ∈ pWb), (by decide : 1 ∈ pWb), (by decide : 3 ∈ pWb)]

end

/-! ## What holds between the pieces -/

section
variable (p : Params) (k : KeyKind) (STK : Nat)

/-- What holds throughout. -/
structure PC (σ s : State) : Prop where
  site : Site (play p k STK σ) pWb STK s
  rd : s.rd = σ.rd
  wr : s.wr = σ.wr
  sp : s.sp = σ.sp
  pres : ∀ r ∈ preserved, r ∉ savedTop → s.gpr r = σ.gpr r
  sav : TopSaved s.mem (aScr σ) σ
  key : bytesAt s.mem ((play p k STK σ).A 2 0) (k.len p) = keyOf p k σ

/-- Polynomial `j` of the rows. -/
abbrev pA (σ : State) (j : Nat) : Addr := (play p k STK σ).A 3 (matrixKeyRows (k.len p) + 1024 * j)

/-- Between the pieces: the key copied, the first `t` polynomials of the key and `e` entries of `Â` in
their slots, and in `r24` whether those entries are sampled. -/
structure Core (t e : Nat) (σ s : State) : Prop where
  pc : PC p k STK σ s
  enc : bytesAt s.mem ((play p k STK σ).A 3 0) (k.len p) = keyOf p k σ
  r24 : s.gpr .r24 = bit (AllF p (keyOf p k σ) e)
  ht : t ≤ p.k
  he : e ≤ p.k * p.ℓ
  polys : ∀ r < t, PolyIs s.mem (pA p k STK σ ((p.ℓ + 1) * r)) (keyPoly p k (keyOf p k σ) r)
  mats : AllF p (keyOf p k σ) e → ∀ e' < e, PolyIs s.mem (pA p k STK σ (entrySlot p e')) (ent (eSeed p (keyOf p k σ) e'))

/-- The pieces. -/
abbrev PP := Piece (PPre p k STK) (PPub p k)

end

section
variable {p : Params} {k : KeyKind} (F : PF p k) {STK : Nat}
include F

omit F in
theorem inB_le {L : Lay} {q : Ptr} {l : Nat} (h : PtrIn L q l) : q.2 + l ≤ L.sizes.getD (ix q.1) 0 := (KeyGen.inB_bounds h.2).2.2

omit F in
theorem PC.keepW {σ s s' : State} (h : PC p k STK σ s) {W : List (Nat × Nat × Nat)}
    (h0 : sepAll (psz p k STK) (0, 840, 72) W = true) (h2 : sepAll (psz p k STK) (2, 0, k.len p) W = true)
    (hw : ∀ w ∈ W, w.1 ∈ pWb) (hk : Kept ((play p k STK σ).RL W) s s') : PC p k STK σ s' := by
  have hL := h.site.ok
  refine ⟨h.site.kept hk, hk.rd.trans h.rd, hk.wr.trans h.wr, hk.sp.trans h.sp,
    fun r hr hs => (hk.cs r hr).trans (h.pres r hr hs),
    h.sav.keep hk.frame (keepD hL (i := 0) (o := 840) (l := 72) h0 (by decide)), ?_⟩
  refine (Proof.MlKem.bytesAt_frame hk.frame (fun r hr => ?_) (Nat.le_trans (Nat.le_add_left _ _) (hL.fit 2 (show 2 < 5 by decide)))).trans h.key
  obtain ⟨w, hm, rfl⟩ := List.mem_map.mp hr
  exact disjW hL (i := 2) (o := 0) (l := k.len p) (List.all_eq_true.mp h2 w hm) (.inr (hw w hm))

theorem PC.keep {J : Nat → Prop} {σ s s' : State} (h : PC p k STK σ s) {W : List (Nat × Nat × Nat)}
    (hs : ∀ v ∈ W, Safe p k STK J v) (hk : Kept ((play p k STK σ).RL W) s s') : PC p k STK σ s' :=
  h.keepW (safe_sep F.scr (.inl rfl) hs) (safe_sep F.scr (.inr (.inl rfl)) hs) (fun w hw => safe_wb (hs w hw)) hk

omit F in
theorem sep1 {STK : Nat} {a b : Nat × Nat × Nat} (h : sepB (psz p k STK) a b = true) : sepAll (psz p k STK) a [b] = true := by
  simp only [sepAll, List.all_cons, List.all_nil, Bool.and_true]; exact h

omit F in
theorem PC.regs2 {σ s s' : State} (h : PC p k STK σ s) (hr : Regs2 s s') : PC p k STK σ s' :=
  ⟨h.site.regs2 hr, hr.rd.trans h.rd, hr.wr.trans h.wr, hr.sp.trans h.sp,
    fun r hp hs => by
      have : r ≠ .r3 ∧ r ≠ .r24 := ⟨fun e => by subst e; simp [preserved] at hp,
        fun e => by subst e; simp [savedTop] at hs⟩
      rw [hr.gpr r this.1 this.2]; exact h.pres r hp hs,
    by rw [hr.mem]; exact h.sav, by rw [hr.mem]; exact h.key⟩

omit F in
theorem rows_kb : k.len p + 8 ≤ matrixKeyRows (k.len p) ∧ k.len p + 8 ≤ keyB p k :=
  ⟨MatrixKey.rows_ge _, MatrixKey.len_le p _⟩

omit F in
theorem slot_le {r c : Nat} (hr : r < p.k) (hc : c ≤ p.ℓ) :
    matrixKeyRows (k.len p) + 1024 * ((p.ℓ + 1) * r + c) + 1024 ≤ keyB p k :=
  MatrixKey.poly_le p (k.len p) hr (Nat.lt_succ_of_le hc)

theorem ent_div {e : Nat} (he : e < p.k * p.ℓ) : e / p.ℓ < p.k ∧ e % p.ℓ < p.ℓ :=
  ⟨Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact he), Nat.mod_lt _ (by have := F.l7; omega_using [this])⟩

theorem ent_le {e : Nat} (he : e < p.k * p.ℓ) :
    matrixKeyRows (k.len p) + 1024 * entrySlot p e + 1024 ≤ keyB p k :=
  slot_le (ent_div F he).1 (ent_div F he).2

/-- An entry's slot is not a polynomial of the key's. -/
theorem ent_ne_key (e r : Nat) : entrySlot p e ≠ (p.ℓ + 1) * r := fun h => by
  have hl : e % p.ℓ < p.ℓ := Nat.mod_lt _ (by have := F.l7; omega_using [this])
  have h1 := (entry_eq (l := p.ℓ + 1) (r := e / p.ℓ) (Nat.succ_lt_succ hl)).2
  have h2 := (entry_eq (l := p.ℓ + 1) (r := r) (c := 0) (Nat.succ_pos _)).2
  rw [Nat.add_zero, ← h, h1] at h2
  exact absurd h2 (Nat.succ_ne_zero _)

/-- Entries have slots of their own. -/
theorem ent_inj {e e' : Nat} (h : entrySlot p e = entrySlot p e') : e = e' := by
  have h0 : 0 < p.ℓ := by have := F.l7; omega_using [this]
  have h1 := entry_eq (l := p.ℓ + 1) (r := e / p.ℓ) (Nat.succ_lt_succ (Nat.mod_lt e h0))
  have h2 := entry_eq (l := p.ℓ + 1) (r := e' / p.ℓ) (Nat.succ_lt_succ (Nat.mod_lt e' h0))
  have ed : e / p.ℓ = e' / p.ℓ := by rw [← h1.1, ← h2.1]; exact congrArg (· / (p.ℓ + 1)) h
  have em : e % p.ℓ = e' % p.ℓ := by
    refine Nat.succ.inj ?_
    rw [← h1.2, ← h2.2]; exact congrArg (· % (p.ℓ + 1)) h
  rw [← Nat.div_add_mod e p.ℓ, ← Nat.div_add_mod e' p.ℓ, ed, em]

theorem polyIs_held {J : Nat → Prop} {σ : State} (hL : OkW (play p k STK σ) pWb) {m m' : Mem} {W : List (Nat × Nat × Nat)}
    (hs : ∀ v ∈ W, Safe p k STK J v) (fr : Frame ((play p k STK σ).RL W) m m') {j : Nat} (hj : ¬J j)
    (hb : matrixKeyRows (k.len p) + 1024 * j + 1024 ≤ keyB p k) {f : Poly} (h : PolyIs m (pA p k STK σ j) f) :
    PolyIs m' (pA p k STK σ j) f :=
  polyIs_keepW hL fr (safe_sep F.scr (.inr (.inr (.inr ⟨j, hj, rfl, hb⟩))) hs) (by decide) rfl h

theorem Core.keep {J : Nat → Prop} {t e : Nat} {σ s s' : State} (h : Core p k STK t e σ s) {W : List (Nat × Nat × Nat)}
    (hs : ∀ v ∈ W, Safe p k STK J v) (hk : Kept ((play p k STK σ).RL W) s s') (hJ : ∀ r < t, ¬J ((p.ℓ + 1) * r))
    (hE : ∀ e' < e, ¬J (entrySlot p e')) : Core p k STK t e σ s' := by
  have hL := h.pc.site.ok
  obtain ⟨h1, h2⟩ := rows_kb (p := p) (k := k)
  refine ⟨h.pc.keep F hs hk, ?_, (hk.cs .r24 (by decide)).trans h.r24, h.ht, h.he, fun r hr => ?_, fun ha e' he => ?_⟩
  · exact (bytes_keepW hL hk.frame (i := 3) (o := 0) (l := k.len p) (safe_sep F.scr (.inr (.inr (.inl rfl))) hs)
      (by decide) (by have := F.kb; omega_using [h2, this])).trans h.enc
  · exact polyIs_held F hL hs hk.frame (hJ r hr) (slot_le (Nat.lt_of_lt_of_le hr h.ht) (c := 0) (Nat.zero_le _)) (h.polys r hr)
  · exact polyIs_held F hL hs hk.frame (hE e' he) (ent_le F (Nat.lt_of_lt_of_le he h.he)) (h.mats ha e' he)

/-! ## Two runs -/

omit F in
theorem two_of {σ₁ σ₂ x y : State} (pub : PPub p k σ₁ σ₂) (h₁ : PC p k STK σ₁ x) (h₂ : PC p k STK σ₂ y) :
    Two (play p k STK σ₁) pWb STK x y :=
  ⟨h₁.site, play_pub pub ▸ h₂.site, by rw [h₁.sp, h₂.sp, pub.1]⟩

omit F in
/-- A piece's constant time, from two runs with the same layout. -/
theorem rel2 {I : State → State → Prop} (hI : ∀ σ s, I σ s → PC p k STK σ s) {c : Prog isa}
    (h : ∀ σ, RelCT isa (Two (play p k STK σ) pWb STK) c fun _ _ => True) :
    RelCT isa (Rel2 (PPre p k STK) (PPub p k) I) c fun _ _ => True :=
  rel_of (RelCT.exists_ h) fun σ₁ _ _ _ _ _ pub h₁ h₂ => ⟨σ₁, two_of pub (hI _ _ h₁) (hI _ _ h₂)⟩

omit F in
theorem rel4 {I : State → State → Prop} (hI : ∀ σ s, I σ s → PC p k STK σ s) {c : Prog isa}
    {hc : VG.Taint.Hint VG.PPC64LE.taint.T}
    (h : (VG.PPC64LE.taint.check (Taint.ofRegs [.r28, .r29, .r30, .r31]) c hc).isSome = true) :
    RelCT isa (Rel2 (PPre p k STK) (PPub p k) I) c fun _ _ => True :=
  rel2 hI fun _ => taint4 (fun _ _ h => h) h

omit F in
theorem scr_in {o l : Nat} (hscr : 32768 ≤ scrLen p) (σ : State) (h : o + l ≤ 32768) : PtrIn (play p k STK σ) (sc o) l :=
  ⟨vptr_ok rfl (by omega_using [h]), by
    simp only [KeyGen.inB, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq]
    exact ⟨⟨by decide, show 0 < 5 by decide⟩, Nat.le_trans h hscr⟩⟩

theorem slot_in {j : Nat} (hj : matrixKeyRows (k.len p) + 1024 * j + 1024 ≤ keyB p k) (σ : State) :
    PtrIn (play p k STK σ) (slot p k j) 1024 :=
  ⟨vptr_ok rfl (by have := F.kb; omega_using [this, hj]), by
    simp only [KeyGen.inB, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq]
    exact ⟨⟨by decide, show 3 < 5 by decide⟩, hj⟩⟩

omit F in
theorem safe_slot {J : Nat → Prop} {j : Nat} (hJ : J j) (hj : matrixKeyRows (k.len p) + 1024 * j + 1024 ≤ keyB p k) :
    Safe p k STK J (tri (slot p k j) 1024) := .inr (.inr ⟨j, hJ, rfl, hj⟩)

omit F in
/-- The primitives' working space may be written. -/
theorem safe_sc {J : Nat → Prop} {o l : Nat} (h1 : 912 ≤ o) (h3 : o + l ≤ 32768) :
    Safe p k STK J (tri (sc o) l) := .inl ⟨rfl, h1, h3⟩

omit F in
theorem safe_stk {J : Nat → Prop} : Safe p k STK J (1, 0, STK) := .inr (.inl rfl)

/-! ## The prologue -/

omit F in
theorem pro_ok (F : PF p k) (hSTK : 48 ≤ STK) {σ : State} (hp : PPre p k STK σ) :
    WP isa (.block pro) σ fun s => PC p k STK σ s ∧ s.gpr .r24 = 1 := by
  have hL := play_ok hp
  have hscr := F.scr
  have w0 : (play p k STK σ).buf 0 ∈ σ.wr := by
    rw [show (play p k STK σ).buf 0 = reg (aScr σ) (scrLen p) from rfl, hp.wr]
    exact List.mem_cons_of_mem _ (List.mem_singleton_self _)
  have wS : ∀ {o n : Nat}, o + n ≤ 32768 → InRegions σ.wr (aScr σ + BitVec.ofNat 64 o) n := fun {o n} h =>
    Lay.covers (L := play p k STK σ) (o := o) (l := n) w0 (Nat.le_trans h hscr) _ _
      ⟨_, List.mem_singleton_self _, Region.contains_self _ _⟩
  have hsv : WP isa (.block (topSave .r5)) σ fun s' => TopSaved s'.mem (aScr σ) σ ∧ Frame [saveR (aScr σ)] σ.mem s'.mem ∧
      (∀ r, r ≠ .r0 → s'.gpr r = σ.gpr r) ∧ s'.lr = σ.lr ∧ s'.rd = σ.rd ∧ s'.wr = σ.wr ∧ s'.sp = σ.sp :=
    topSave_ok' (.inl rfl) rfl fun o _ h₂ => wS (by omega_using [h₂])
  rw [pro, WP.block_append_iff]
  refine WP.mono hsv fun s₁ ⟨sav, fr, g₁, lr₁, rd₁, wr₁, sp₁⟩ => ?_
  have g3 : s₁.gpr .r3 = aKey σ := g₁ _ (by decide)
  have g4 : s₁.gpr .r4 = aOut σ := g₁ _ (by decide)
  have g5 : s₁.gpr .r5 = aScr σ := g₁ _ (by decide)
  have hmv : WP isa (.block [mov .r30 .r3, mov .r29 .r4, mov .r28 .r3, mov .r31 .r5, .li .r24 1]) s₁ fun s =>
      s.gpr .r30 = aKey σ ∧ s.gpr .r29 = aOut σ ∧ s.gpr .r28 = aKey σ ∧ s.gpr .r31 = aScr σ ∧
      s.gpr .r24 = 1 ∧ (∀ r ∈ preserved, r ∉ savedTop → s.gpr r = s₁.gpr r) ∧
      s.mem = s₁.mem ∧ s.rd = s₁.rd ∧ s.wr = s₁.wr ∧ s.sp = s₁.sp := by
    prun [g3, g4, g5]
    and_intros
    all_goals first
      | exact trivial
      | rfl
      | (intro r hr hs
         simp only [savedTop, List.mem_cons, List.not_mem_nil, or_false, not_or] at hs
         obtain ⟨a24, a25, a26, a27, a28, a29, a30, a31⟩ := hs
         simp only [RegUpd.gpr_write, a24, a28, a29, a30, a31, ite_false])
  refine WP.mono hmv fun s ⟨g30, g29, g28, g31, g24, cs, m, rd, wr, sp⟩ => ⟨⟨⟨hL, rfl, by decide, by decide,
    Nat.le_trans (by decide) hscr, rfl, by rw [sp, sp₁]; rfl, hSTK, by rw [sp, sp₁]; exact hp.stk, g31, g30, g29, g28,
    fun i hi hi1 => ?_, fun i hi hi1 => ?_, fun i hi hi1 => ?_⟩, rd.trans rd₁, wr.trans wr₁, sp.trans sp₁,
    fun r hr hs => (cs r hr hs).trans (g₁ r (by rintro rfl; simp [preserved] at hr)), by rw [m]; exact sav, ?_⟩, g24⟩
  · show _ ∈ s.wr
    rw [wr, wr₁, hp.wr]
    simp only [pWb, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl
    · simp [Lay.buf, play, Lay.size]
    · exact absurd rfl hi1
    · simp [Lay.buf, play, Lay.size]
  · show _ ∈ s.rd ++ s.wr
    rw [rd, rd₁, wr, wr₁, hp.rd, hp.wr]
    rcases (by omega_using [hi, hi1] : i = 0 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl <;> simp [Lay.buf, play, Lay.size]
  · rw [sp, sp₁]
    rcases (by omega_using [hi, hi1] : i = 0 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl
    exacts [hp.l_c, hp.l_k, hp.l_o, hp.l_k]
  · rw [m]
    have e : (play p k STK σ).A 2 0 = aKey σ := BitVec.add_zero _
    rw [e]
    refine Proof.MlKem.bytesAt_frame fr (fun r hr => ?_) (by have := hp.f_k; omega_using [this])
    rw [List.mem_singleton] at hr; subst hr
    exact hp.d_kc.sub_right (Offset.sub_base _ (by omega_using [hscr]))

theorem pro_piece (hSTK : 48 ≤ STK) :
    PP p k STK (fun σ s => s = σ) (fun σ s => PC p k STK σ s ∧ s.gpr .r24 = 1) (.block pro) :=
  ⟨fun σ s hp hs => by subst hs; exact pro_ok F hSTK hp,
    Sample.taint_block [.r3, .r4, .r5] (fun x y ⟨σ₁, σ₂, _, _, pub, h₁, h₂⟩ => by
      subst h₁ h₂; exact pub.1)
      (fun x y ⟨σ₁, σ₂, _, _, pub, h₁, h₂⟩ r hr => by
      subst h₁ h₂
      obtain ⟨-, -, e0, e1, e2⟩ := pub
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      exacts [e0, e1, e2]) (by taint_decide)⟩

/-! ## The start -/

omit F in
/-- Bytes of the key. -/
theorem key_slice {σ s : State} (h : PC p k STK σ s) {o l : Nat} (hl : o + l ≤ k.len p) :
    bytesAt s.mem ((play p k STK σ).A 2 o) l = ((keyOf p k σ).drop o).take l := by
  have e := h.key
  simp only [Lay.A, BitVec.add_zero] at e ⊢
  rw [← e, Proof.MlKem.bytesAt_slice _ _ hl]

omit F in
theorem key_in {o l : Nat} (hl : o + l ≤ k.len p) (ho : o < 2 ^ 31) (σ : State) :
    PtrIn (play p k STK σ) (.r30, o) l :=
  ⟨vptr_ok rfl ho, by
    simp only [KeyGen.inB, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq]
    exact ⟨⟨by decide, show 2 < 5 by decide⟩, hl⟩⟩

theorem start_piece : PP p k STK (fun σ s => PC p k STK σ s ∧ s.gpr .r24 = 1) (Core p k STK 0 0)
    (copyW (.r30, 0) (.r29, 0) (k.len p / 8)) := by
  obtain ⟨h1, h2⟩ := rows_kb (p := p) (k := k)
  have hkl := F.kl
  have hdv := F.dv
  have hlt := F.lt
  have hn : k.len p / 8 < 2 ^ 31 := by omega_using [hdv, hlt]
  have po : ∀ σ, PtrIn (play p k STK σ) (.r29, 0) (k.len p) := fun σ => ⟨vptr_ok rfl (by decide), by
    simp only [KeyGen.inB, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq]
    exact ⟨⟨by decide, show 3 < 5 by decide⟩, by show 0 + k.len p ≤ keyB p k; omega_using [h2]⟩⟩
  have pk : ∀ σ, PtrIn (play p k STK σ) (.r30, 0) (k.len p) := key_in (Nat.le_of_eq (Nat.zero_add _)) (by decide)
  refine ⟨fun σ s _ ⟨h, h4⟩ => ?_, rel2 (fun _ _ h => h.1) fun σ => copyW_tr (by decide) (by decide) (by decide) (by decide)
    (by decide) hn fun x y ⟨hx, hy, hsp⟩ => ⟨hsp, by rw [hx.r30, hy.r30], by rw [hx.r29, hy.r29]⟩⟩
  have hs := h.site
  have cr := hs.crE (pk σ)
  have cw := hs.cwE (po σ) (show 3 ∈ pWb by decide)
  have hd := hs.dE (q := (.r30, 0)) (q' := (.r29, 0)) (l := k.len p) (l' := k.len p)
    (sepB_of (show 2 < 5 by decide) (show 3 < 5 by decide) (inB_le (pk σ)) (inB_le (po σ)) (.inl (show (2 : Nat) ≠ 3 by decide)))
    (.inr (show 3 ∈ pWb by decide))
  have e30 : s.gpr .r30 + BitVec.ofNat 64 0 = (play p k STK σ).A 2 0 := by rw [hs.r30]
  have e29 : s.gpr .r29 + BitVec.ofNat 64 0 = (play p k STK σ).A 3 0 := by rw [hs.r29]
  refine WP.mono (copyW_ok (sb := .r30) (db := .r29) (so := 0) (dO := 0) (by decide) (by decide) (by decide) (by decide) hn
    (by omega_using [hdv, hkl]) (by rw [hdv, e30]; exact cr) (by rw [hdv, e29]; exact cw) (by rw [hdv, e30, e29]; exact hd))
    fun s' ⟨hk, hb⟩ => ?_
  rw [hdv, e29] at hk hb
  rw [e30] at hb
  replace hk : Kept ((play p k STK σ).RL [(3, 0, k.len p)]) s s' := hk
  refine ⟨h.keepW (sep1 (sepB_of (show 0 < 5 by decide) (show 3 < 5 by decide) (Nat.le_trans (by decide) F.scr) (inB_le (po σ)) (.inl (by decide))))
    (sep1 (sepB_of (show 2 < 5 by decide) (show 3 < 5 by decide) (inB_le (pk σ)) (inB_le (po σ)) (.inl (by decide))))
    (fun w hw => by rw [List.mem_singleton.mp hw]; exact (by decide : 3 ∈ pWb)) hk, hb.trans h.key,
    by rw [hk.cs .r24 (by decide), h4, bit, ite_eq_left (allF_zero p _)], Nat.zero_le _, Nat.zero_le _,
    fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ h => absurd h (Nat.not_lt_zero _)⟩

/-! ## The polynomial a row begins with -/

section
variable {P : Prims} {S : Nat} (hP : VPrimsOk P S) (hS : S ≤ STK)
include hP hS

omit F hP hS in
theorem keys_ne {r : Nat} : ∀ r' < r, ¬(p.ℓ + 1) * r' = (p.ℓ + 1) * r := fun r' h e => by
  have := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos _) e
  omega_using [h, this]

/-- `Core`, and the polynomial `f` in slot `j`. -/
abbrev Made (p : Params) (k : KeyKind) (STK : Nat) (f : State → Poly) (t j : Nat) (σ s : State) : Prop :=
  Core p k STK t 0 σ s ∧ PolyIs s.mem (pA p k STK σ j) (f σ)

theorem unpack_piece {r : Nat} (hr : r < p.k) :
    PP p k STK (Core p k STK r 0) (Made p k STK (fun σ => keyPoly0 p k (keyOf p k σ) r) r ((p.ℓ + 1) * r)) (unpack P p k k r) := by
  have hj := slot_le (k := k) hr (c := 0) (Nat.zero_le _)
  have pB : ∀ σ, PtrIn (play p k STK σ) (slot p k ((p.ℓ + 1) * r)) 1024 := fun σ => slot_in F hj σ
  have sf : ∀ v ∈ [tri (slot p k ((p.ℓ + 1) * r)) 1024, (1, 0, STK)], Safe p k STK (· = (p.ℓ + 1) * r) v := fun v hv => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    exacts [safe_slot rfl hj, safe_stk]
  have hb := F.kb
  obtain ⟨-, h2⟩ := rows_kb (p := p) (k := k)
  cases k with
  | verifying =>
    have hv : 32 + 320 * r + 320 ≤ KeyKind.len p .verifying := by
      have := F.pk; show _ ≤ p.pkLen; omega_using [this, hr]
    have pv := fun σ => key_in (STK := STK) hv (by omega_using [hv, h2, hb]) σ
    have m : ∀ σ, KeyGen.T1Ok (play p .verifying STK σ) pWb (.r30, 32 + 320 * r) (slot p .verifying ((p.ℓ + 1) * r)) := fun σ =>
      ⟨pv σ, pB σ, show 3 ∈ pWb by decide, sepB_of (show 2 < 5 by decide) (show 3 < 5 by decide) (inB_le (pv σ)) (inB_le (pB σ)) (.inl (show (2 : Nat) ≠ 3 by decide))⟩
    refine ⟨fun σ s _ h => KeyGen.t1_ok hP.unpackT1 h.pc.site hS (m σ) fun s' hk out =>
        ⟨h.keep F sf hk (keys_ne) fun _ h => absurd h (Nat.not_lt_zero _), ?_⟩,
      rel2 (fun _ _ h => h.pc) fun σ => KeyGen.t1_tr hP.unpackT1 hS (m σ) fun _ _ h => h⟩
    have e : bytesAt s.mem (lpa (play p .verifying STK σ) (.r30, 32 + 320 * r)) 320 = _ := key_slice h.pc hv
    rw [e] at out
    exact out
  | signing =>
    have hv : t0Off p r + 416 ≤ KeyKind.len p .signing := by
      have := F.sk; show _ ≤ p.skLen; simp only [t0Off] at this ⊢; omega_using [this, hr]
    have pv := fun σ => key_in (STK := STK) hv (by omega_using [hv, h2, hb]) σ
    have m : ∀ σ, KeyGen.BuOk (play p .signing STK σ) pWb (.r30, t0Off p r) 416 4095 4096 (slot p .signing ((p.ℓ + 1) * r)) := fun σ =>
      ⟨pv σ, pB σ, show 3 ∈ pWb by decide, sepB_of (show 2 < 5 by decide) (show 3 < 5 by decide) (inB_le (pv σ)) (inB_le (pB σ)) (.inl (show (2 : Nat) ≠ 3 by decide)),
        by decide, by decide, by decide⟩
    refine ⟨fun σ s _ h => KeyGen.bu_ok hP.bitUnpack h.pc.site hS (m σ) fun s' hk out =>
        ⟨h.keep F sf hk (keys_ne) fun _ h => absurd h (Nat.not_lt_zero _), ?_⟩,
      rel2 (fun _ _ h => h.pc) fun σ => KeyGen.bu_tr hP.bitUnpack hS (m σ) fun _ _ h => h⟩
    have e : bytesAt s.mem (lpa (play p .signing STK σ) (.r30, t0Off p r)) 416 = _ := key_slice h.pc hv
    rw [e] at out
    exact out

theorem ntt_piece {r : Nat} (hr : r < p.k) :
    PP p k STK (Made p k STK (fun σ => keyPoly0 p k (keyOf p k σ) r) r ((p.ℓ + 1) * r)) (Core p k STK (r + 1) 0)
      (nttAt P (slot p k ((p.ℓ + 1) * r))) := by
  have hj := slot_le (k := k) hr (c := 0) (Nat.zero_le _)
  have m : ∀ σ, KeyGen.IpOk (play p k STK σ) pWb (slot p k ((p.ℓ + 1) * r)) (sc oSS) := fun σ =>
    ⟨slot_in F hj σ, scr_in F.scr σ (by decide), show 3 ∈ pWb by decide, show 0 ∈ pWb by decide,
      sepB_of (show 3 < 5 by decide) (show 0 < 5 by decide) (inB_le (slot_in F hj σ))
        (inB_le (scr_in F.scr σ (by decide))) (.inl (show (3 : Nat) ≠ 0 by decide))⟩
  refine ⟨fun σ s _ h => KeyGen.ip_ok hP.ntt h.1.pc.site hS (m σ) h.2.1 fun s' hk out => ?_,
    rel_of (Q := fun x y => ∃ σ, Two (play p k STK σ) pWb STK x y ∧ Reduced x.mem (pA p k STK σ ((p.ℓ + 1) * r)) ∧
        Reduced y.mem (pA p k STK σ ((p.ℓ + 1) * r)))
      (RelCT.exists_ fun σ => KeyGen.ip_tr hP.ntt hS (m σ) fun _ _ h => ⟨h.1.1, h.1.2.1, h.1.2.2, h.2⟩)
      fun σ₁ _ _ _ _ _ pub h₁ h₂ => ⟨σ₁, two_of pub h₁.1.pc h₂.1.pc, h₁.2.1, by rw [pA, play_pub pub]; exact h₂.2.1⟩⟩
  have h' := h.1.keep F (J := (· = (p.ℓ + 1) * r)) (fun v hv => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl
    exacts [safe_slot rfl hj, safe_sc (by decide) (by decide), safe_stk]) hk (keys_ne) fun _ h => absurd h (Nat.not_lt_zero _)
  refine { h' with ht := hr, polys := fun r' hr' => ?_ }
  rcases (by omega_using [hr'] : r' < r ∨ r' = r) with hlt | rfl
  · exact h'.polys r' hlt
  · have e : Proof.MlDsa.polyAt s.mem (lpa (play p k STK σ) (slot p k ((p.ℓ + 1) * r'))) = keyPoly0 p k (keyOf p k σ) r' := h.2.2
    rw [e, keyPoly_eq] at out
    exact out

end

/-! ## Two entries of `Â` -/

theorem sample_piece {i : Nat} (hi : 2 * i + 1 < p.k * p.ℓ) :
    PP p k STK (Core p k STK p.k (2 * i)) (Core p k STK p.k (2 * (i + 1))) (sample p k i) := by
  have hkl := F.kl
  have hk8 := F.k8
  have hl7 := F.l7
  obtain ⟨q0, r0⟩ := ent_div F (e := 2 * i) (Nat.lt_of_succ_lt hi)
  obtain ⟨q1, r1⟩ := ent_div F hi
  have j0 := ent_le F (Nat.lt_of_succ_lt hi)
  have j1 := ent_le F hi
  have hne : entrySlot p (2 * i) ≠ entrySlot p (2 * i + 1) := fun e => Nat.succ_ne_self _ (ent_inj F e).symm
  have pk : ∀ σ, PtrIn (play p k STK σ) (.r30, 0) 32 := key_in (by omega_using [hkl]) (by decide)
  have pw : ∀ σ, PtrIn (play p k STK σ) (pS 0) 4752 := fun σ => scr_in F.scr σ (by decide)
  have p0 := slot_in (STK := STK) F j0
  have p1 := slot_in (STK := STK) F j1
  have m : ∀ σ, KeyGen.R2Ok (play p k STK σ) pWb (.r30, 0) (slot p k (entrySlot p (2 * i))) (slot p k (entrySlot p (2 * i + 1)))
      (pS 0) (2 * i % p.ℓ) (2 * i / p.ℓ) ((2 * i + 1) % p.ℓ) ((2 * i + 1) / p.ℓ) := fun σ =>
    have b1 := inB_le (p0 σ)
    have b2 := inB_le (p1 σ)
    ⟨pk σ, p0 σ, p1 σ, pw σ, show 3 ∈ pWb by decide, show 3 ∈ pWb by decide, show 0 ∈ pWb by decide,
      by omega_using [r0, hl7], by omega_using [q0, hk8], by omega_using [r1, hl7], by omega_using [q1, hk8],
      sepB_of (show 2 < 5 by decide) (show 3 < 5 by decide) (inB_le (pk σ)) b1 (.inl (show (2 : Nat) ≠ 3 by decide)),
      sepB_of (show 2 < 5 by decide) (show 3 < 5 by decide) (inB_le (pk σ)) b2 (.inl (show (2 : Nat) ≠ 3 by decide)),
      sepB_of (show 2 < 5 by decide) (show 0 < 5 by decide) (inB_le (pk σ)) (inB_le (pw σ)) (.inl (show (2 : Nat) ≠ 0 by decide)),
      sepB_of (show 3 < 5 by decide) (show 3 < 5 by decide) b1 b2 (.inr (by
        show matrixKeyRows (k.len p) + 1024 * entrySlot p (2 * i) + 1024 ≤ matrixKeyRows (k.len p) + 1024 * entrySlot p (2 * i + 1) ∨
          matrixKeyRows (k.len p) + 1024 * entrySlot p (2 * i + 1) + 1024 ≤ matrixKeyRows (k.len p) + 1024 * entrySlot p (2 * i)
        generalize entrySlot p (2 * i) = a at hne ⊢
        generalize entrySlot p (2 * i + 1) = b at hne ⊢
        omega_using [hne])),
      sepB_of (show 3 < 5 by decide) (show 0 < 5 by decide) b1 (inB_le (pw σ)) (.inl (show (3 : Nat) ≠ 0 by decide)),
      sepB_of (show 3 < 5 by decide) (show 0 < 5 by decide) b2 (inB_le (pw σ)) (.inl (show (3 : Nat) ≠ 0 by decide))⟩
  have sd : ∀ {σ s : State}, PC p k STK σ s → bytesAt s.mem (lpa (play p k STK σ) (.r30, 0)) 32 = vRho (keyOf p k σ) := fun h => by
    refine (key_slice h (o := 0) (l := 32) (by omega_using [hkl])).trans ?_
    rw [List.drop_zero]; rfl
  refine Piece.seq (J := fun σ s => Core p k STK p.k (2 * i) σ s ∧
      (s.gpr .r3 = bit (Full (eSeed p (keyOf p k σ) (2 * i))) ∧ s.gpr .r4 = bit (Full (eSeed p (keyOf p k σ) (2 * i + 1)))) ∧
      (Full (eSeed p (keyOf p k σ) (2 * i)) → PolyIs s.mem (pA p k STK σ (entrySlot p (2 * i))) (ent (eSeed p (keyOf p k σ) (2 * i)))) ∧
      (Full (eSeed p (keyOf p k σ) (2 * i + 1)) →
        PolyIs s.mem (pA p k STK σ (entrySlot p (2 * i + 1))) (ent (eSeed p (keyOf p k σ) (2 * i + 1)))))
    ⟨fun σ s _ h => KeyGen.r2_ok h.pc.site (m σ) fun s' hk st₀ st₁ => ?_,
      rel_of (Q := fun x y => ∃ σ, Two (play p k STK σ) pWb STK x y ∧
          bytesAt x.mem (lpa (play p k STK σ) (.r30, 0)) 32 = bytesAt y.mem (lpa (play p k STK σ) (.r30, 0)) 32)
        (RelCT.exists_ fun σ => KeyGen.r2_tr (m σ) fun _ _ h => ⟨h.1.1, h.1.2.1, h.1.2.2, h.2⟩)
        fun σ₁ _ _ _ _ _ pub h₁ h₂ => ⟨σ₁, two_of pub h₁.pc h₂.pc, by rw [sd h₁.pc, play_pub pub, sd h₂.pc, pub.2.1]⟩⟩
    ⟨fun σ s _ ⟨h, ⟨b0, b1⟩, o0, o1⟩ => WP.mono (KeyGen.and2_ok s) fun s' ⟨e24, _, hr⟩ => ?_,
      rel2 (fun _ _ h => h.1.pc) fun _ => taint31 (fun _ _ h => h) Verify.vAnd2_taint⟩
  · rw [KeyGen.seedOf, sd h.pc] at st₀ st₁
    have es : ∀ e, vRho (keyOf p k σ) ++ [BitVec.ofNat 8 (e % p.ℓ), BitVec.ofNat 8 (e / p.ℓ)] = eSeed p (keyOf p k σ) e := fun e =>
      (Proof.MlDsa.KeyGen.seedA_eq (vRho (keyOf p k σ)) (e / p.ℓ) (e % p.ℓ)).symm
    rw [es] at st₀ st₁
    obtain ⟨b0, o0⟩ := str_bit st₀
    obtain ⟨b1, o1⟩ := str_bit st₁
    refine ⟨h.keep F (J := fun j => j = entrySlot p (2 * i) ∨ j = entrySlot p (2 * i + 1)) (fun v hv => ?_) hk
      (fun r _ hj => ?_) (fun e' he hj => ?_), ⟨b0, b1⟩, o0, o1⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl
      exacts [safe_slot (.inl rfl) j0, safe_slot (.inr rfl) j1, safe_sc (by decide) (by decide), safe_stk]
    · rcases hj with hj | hj <;> exact ent_ne_key F _ _ hj.symm
    · rcases hj with hj | hj <;> (have := ent_inj F hj; omega_using [he, this])
  · have hall : AllF p (keyOf p k σ) (2 * (i + 1)) → AllF p (keyOf p k σ) (2 * i) ∧ Full (eSeed p (keyOf p k σ) (2 * i)) ∧
        Full (eSeed p (keyOf p k σ) (2 * i + 1)) := fun ha =>
      have h1 := allF_succ.mpr (show AllF p (keyOf p k σ) (2 * i + 1 + 1) from ha)
      have h2 := allF_succ.mpr h1.1
      ⟨h2.1, h2.2, h1.2⟩
    refine ⟨h.pc.regs2 hr, by rw [hr.mem]; exact h.enc, ?_, h.ht, by omega_using [hi], by rw [hr.mem]; exact h.polys,
      fun ha e' he => ?_⟩
    · rw [e24, h.r24, b0, b1, bit_and (R := AllF p (keyOf p k σ) (2 * i + 1)) allF_succ]
      exact bit_and allF_succ
    · rw [hr.mem]
      obtain ⟨h0, f0, f1⟩ := hall ha
      rcases (by omega_using [he] : e' < 2 * i ∨ e' = 2 * i ∨ e' = 2 * i + 1) with hlt | rfl | rfl
      exacts [h.mats h0 e' hlt, o0 f0, o1 f1]

/-! ## The flag -/

/-- What the functions leave, before the epilogue: the matrix key. -/
structure Fin (p : Params) (k : KeyKind) (STK : Nat) (σ s : State) : Prop where
  pc : PC p k STK σ s
  done : Prepared p k (keyOf p k σ) s.mem ((play p k STK σ).A 3 0)

omit F in
theorem flag_taint (hp3 : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) : ∃ hc, (VG.PPC64LE.taint.check
    (Taint.ofRegs [.r28, .r29, .r30, .r31]) (.block [.store .d .r24 .r29 (k.len p)]) hc).isSome = true := by
  rcases hp3 with rfl | rfl | rfl <;> cases k <;> exact ⟨_, by taint_decide⟩

theorem flag_piece (hp3 : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) :
    PP p k STK (Core p k STK p.k (p.k * p.ℓ)) (Fin p k STK) (.block [.store .d .r24 .r29 (k.len p)]) := by
  obtain ⟨h1, h2⟩ := rows_kb (p := p) (k := k)
  have hkb := F.kb
  have hdv := F.dv
  refine ⟨fun σ s _ h => ?_, rel4 (fun _ _ h => h.pc) (flag_taint hp3).choose_spec⟩
  have hs := h.pc.site
  have hL := hs.ok
  have pf : PtrIn (play p k STK σ) (.r29, k.len p) 8 := ⟨vptr_ok rfl (by omega_using [h2, hkb]), by
    simp only [KeyGen.inB, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq]
    exact ⟨⟨by decide, show 3 < 5 by decide⟩, h2⟩⟩
  have ea : s.gpr .r29 + BitVec.ofNat 64 (k.len p) = (play p k STK σ).A 3 (k.len p) := by rw [hs.r29]
  refine WP.cons (exec_store_d (by decide) ⟨F.lt, by omega_using [hdv]⟩ (by
    rw [ea]
    exact hs.cwE pf (show 3 ∈ pWb by decide) _ _ ⟨_, List.mem_singleton_self _, Region.contains_self _ _⟩)) (WP.block_nil ?_)
  rw [ea]
  have hk : Kept ((play p k STK σ).RL [(3, k.len p, 8)]) s
      { s with mem := s.mem.writeW ((play p k STK σ).A 3 (k.len p)) (s.gpr .r24) } :=
    ⟨fun _ _ => rfl, rfl, rfl, rfl, Frame.writeW (Frame.refl _ _) (List.mem_singleton_self _) _ (Region.contains_self _ _)⟩
  have ad : ∀ o, (play p k STK σ).A 3 0 + BitVec.ofNat 64 o = (play p k STK σ).A 3 o := fun o => by
    simp only [Lay.A, BitVec.add_zero]
  have sp3 : ∀ {o l : Nat}, o + l ≤ keyB p k → o + l ≤ k.len p ∨ k.len p + 8 ≤ o →
      sepAll (psz p k STK) (3, o, l) [(3, k.len p, 8)] = true := fun h3 h4 =>
    sep1 (sepB_of (show 3 < 5 by decide) (show 3 < 5 by decide) h3 h2 (.inr h4))
  refine ⟨h.pc.keepW (sep1 (sepB_of (show 0 < 5 by decide) (show 3 < 5 by decide) (Nat.le_trans (by decide) F.scr) h2 (.inl (by decide))))
    (sep1 (sepB_of (show 2 < 5 by decide) (show 3 < 5 by decide) (Nat.le_of_eq (Nat.zero_add _)) h2 (.inl (by decide))))
    (fun w hw => by rw [List.mem_singleton.mp hw]; exact (by decide : 3 ∈ pWb)) hk,
    Prepared.of ?_ ?_ (fun r hr => ?_) fun ha r hr c hc => ?_⟩
  · exact (bytes_keepW hL hk.frame (i := 3) (o := 0) (l := k.len p) (sp3 (by omega_using [h2]) (.inl (by omega_using []))) (by decide)
      (by omega_using [h2, hkb])).trans h.enc
  · rw [matrixKeyFlag, ad]
    refine (Mem.readW_writeW_self64 _ _ _).trans ?_
    rw [h.r24, keyF]; rfl
  · rw [ad]
    exact polyIs_keepW hL hk.frame (sp3 (slot_le (k := k) hr (c := 0) (Nat.zero_le _)) (.inr (by omega_using [h1]))) (by decide) rfl
      (h.polys r hr)
  · rw [ad]
    have hm := h.mats ha (p.ℓ * r + c) (entry_lt hr hc)
    rw [entrySlot, eSeed, (entry_eq hc).1, (entry_eq hc).2] at hm
    exact polyIs_keepW hL hk.frame (sp3 (slot_le (k := k) hr (c := c + 1) hc) (.inr (by omega_using [h1]))) (by decide) rfl hm

/-! ## The epilogue -/

theorem end_piece : PP p k STK (Fin p k STK)
    (fun σ s => PPC64LE.target.abiPreserved σ s ∧ Prepared p k (keyOf p k σ) s.mem (aOut σ)) (.block topEnd) := by
  refine ⟨fun σ s _ ⟨h, hd⟩ => ?_, rel4 (fun _ _ h => h.pc) (by taint_decide)⟩
  have hs := h.site
  refine WP.mono (topEnd_ok hs.r31 h.sav (fun o h₁ h₂ => mem_rd_wr' ((hs.cwE (scr_in (l := 8) F.scr σ (o := o)
      (by omega_using [h₂])) (show 0 ∈ pWb by decide)) _ _ ⟨_, List.mem_singleton_self _, Region.contains_self _ _⟩)) h.pres)
    fun s' ⟨pr, lr, _, m, sp', _, _⟩ => ⟨⟨pr, sp'.trans h.sp, lr⟩, ?_⟩
  rw [m]
  have e : (play p k STK σ).A 3 0 = aOut σ := BitVec.add_zero _
  rw [← e]; exact hd

/-! ## The functions -/

theorem prepare_piece {P : Prims} {S : Nat} (hP : VPrimsOk P S) (hS : S ≤ STK) (hSTK : 48 ≤ STK)
    (hp3 : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) :
    PP p k STK (fun σ s => s = σ)
      (fun σ s => PPC64LE.target.abiPreserved σ s ∧ Prepared p k (keyOf p k σ) s.mem (aOut σ)) (prepare P p k) := by
  refine (pro_piece F hSTK).seq ((start_piece F).seq (Piece.seq ((Piece.seqR
    (I := fun r => Core p k STK r 0) p.k 0
    fun r _ hr => (unpack_piece F hP hS (by omega_using [hr])).seq (ntt_piece F hP hS (by omega_using [hr]))).mono
      (fun _ _ _ h => h) (J' := Core p k STK p.k (2 * 0)) fun _ _ _ h => ?_)
    (Piece.seq ((Piece.seqR (I := fun i => Core p k STK p.k (2 * i)) (p.k * p.ℓ / 2) 0
      fun i _ hi => sample_piece F (by omega_using [hi])).mono (fun _ _ _ h => h) fun _ _ _ h => ?_)
    ((flag_piece F hp3).seq (end_piece F)))))
  · rw [Nat.zero_add] at h; exact h
  · rw [Nat.zero_add, F.ev] at h; exact h

end

/-! ## The contracts -/

section
variable {p : Params}

theorem pub_pre_of {n : Nat} {σ : State} (h : (publicContract p PPC64LE.abi (n + 1)).pre σ) : PPre p .verifying (n + 1) σ := by
  sig_pre [publicContract, preparePublicKeyMatrixSig, PPC64LE.abi, PPC64LE.argRegs] at h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, l1, l2, l3, h9, h10, h11⟩ := h
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, l1, l2, l3, h9, h10, h11⟩

theorem sec_pre_of {n : Nat} {σ : State} (h : (secretContract p PPC64LE.abi (n + 1)).pre σ) : PPre p .signing (n + 1) σ := by
  sig_pre [secretContract, prepareSecretKeyMatrixSig, PPC64LE.abi, PPC64LE.argRegs] at h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, l1, l2, l3, h9, h10, h11⟩ := h
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, l1, l2, l3, h9, h10, h11⟩

theorem pub_pub_of {n : Nat} {σ₁ σ₂ : State} (h : (publicContract p PPC64LE.abi n).pub σ₁ σ₂) : PPub p .verifying σ₁ σ₂ := by
  sig_pub [publicContract, preparePublicKeyMatrixSig, PPC64LE.abi, PPC64LE.argRegs] at h
  obtain ⟨e₁, el, e₂, e₃, e₄⟩ := h
  exact ⟨e₁, congrArg vRho (Proof.MlDsa.KeyGen.leakBytes_inj el), e₂, e₃, e₄⟩

theorem sec_pub_of {n : Nat} {σ₁ σ₂ : State} (h : (secretContract p PPC64LE.abi n).pub σ₁ σ₂) : PPub p .signing σ₁ σ₂ := by
  sig_pub [secretContract, prepareSecretKeyMatrixSig, PPC64LE.abi, PPC64LE.argRegs] at h
  obtain ⟨e₁, el, e₂, e₃, e₄⟩ := h
  exact ⟨e₁, Proof.MlDsa.KeyGen.leakBytes_inj el, e₂, e₃, e₄⟩

/-- A state that satisfies the contracts' preconditions, with a key of `kl` bytes and `ol` of `prepared`. -/
def prepSat (p : Params) (kl ol : Nat) : State where
  gpr r := match r with
    | .r3 => 0x1000 | .r4 => 0x10000 | .r5 => 0x40000 | _ => 0
  sp := 0x80000
  lr := 0
  mem _ := 0
  rd := [⟨0x1000, kl⟩]
  wr := [⟨0x10000, ol⟩, ⟨0x40000, scratchWords p * 8⟩]

/-- `vg_mldsa{44,65,87}_prepare_verifying_key_matrix`, with the primitives `P`, is verified against `publicContract`. -/
theorem public_verified {P : Prims} (hP : VPrimsOk P 96) (hp3 : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) :
    Verified PPC64LE.target (prepare P p .verifying) (publicContract p PPC64LE.abi 96) := by
  have hk := prepare_piece (PF.of hp3 .verifying) hP (Nat.le_refl _) (by decide) hp3
  refine ⟨fun s hs => WP.mono (hk.ok s s (pub_pre_of hs) rfl) fun s' ⟨ha, h⟩ => ⟨ha, ?_⟩,
    fun s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hpub e₁ e₂ =>
      relStart hk.tr s₁ s₂ t₁ t₂ s₁' s₂' (pub_pre_of h₁) (pub_pre_of h₂) (pub_pub_of hpub) e₁ e₂,
    prepSat p p.pkLen (matrixPublicKeyBytes p), ?_⟩
  · sig_post [publicContract, preparePublicKeyMatrixSig, PPC64LE.abi, PPC64LE.argRegs]
    exact h
  · rcases hp3 with rfl | rfl | rfl <;>
      sig_sat_check [publicContract, preparePublicKeyMatrixSig, PPC64LE.abi, PPC64LE.argRegs, prepSat]

/-- `vg_mldsa{44,65,87}_prepare_signing_key_matrix`, with the primitives `P`, is verified against `secretContract`. -/
theorem secret_verified {P : Prims} (hP : VPrimsOk P 96) (hp3 : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) :
    Verified PPC64LE.target (prepare P p .signing) (secretContract p PPC64LE.abi 96) := by
  have hk := prepare_piece (PF.of hp3 .signing) hP (Nat.le_refl _) (by decide) hp3
  refine ⟨fun s hs => WP.mono (hk.ok s s (sec_pre_of hs) rfl) fun s' ⟨ha, h⟩ => ⟨ha, ?_⟩,
    fun s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hpub e₁ e₂ =>
      relStart hk.tr s₁ s₂ t₁ t₂ s₁' s₂' (sec_pre_of h₁) (sec_pre_of h₂) (sec_pub_of hpub) e₁ e₂,
    prepSat p p.skLen (matrixSecretKeyBytes p), ?_⟩
  · sig_post [secretContract, prepareSecretKeyMatrixSig, PPC64LE.abi, PPC64LE.argRegs]
    exact h
  · rcases hp3 with rfl | rfl | rfl <;>
      sig_sat_check [secretContract, prepareSecretKeyMatrixSig, PPC64LE.abi, PPC64LE.argRegs, prepSat]

end

end VG.Proof.MlDsa.PPC64LE.Prepare
