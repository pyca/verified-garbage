module

public import VerifiedGarbage.Proof.MlDsa.PPC64LE.Kernel
public import VerifiedGarbage.Proof.MlDsa.PPC64LE.KeyGen.Site
public import VerifiedGarbage.Proof.MlDsa.PPC64LE.Verify.SampA
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.PPC64LE.Exec
import VerifiedGarbage.Proof.Framework.PPC64LE.Inline
import VerifiedGarbage.Proof.MlDsa.PPC64LE.Pack.BitPack
import VerifiedGarbage.Proof.Framework.PPC64LE.RegUpd
import VerifiedGarbage.Proof.Framework.PPC64LE.Step
import VerifiedGarbage.Proof.Framework.PPC64LE.Taint
import VerifiedGarbage.Proof.MlDsa.KeyGen.Leak
import VerifiedGarbage.Proof.MlDsa.KeyGen.Rest
import VerifiedGarbage.Proof.MlDsa.PPC64LE.Copy
import VerifiedGarbage.Proof.MlDsa.PPC64LE.KeyGen.CallV
import VerifiedGarbage.Proof.MlDsa.PPC64LE.KeyGen.Seeds
import VerifiedGarbage.Proof.MlDsa.PPC64LE.KeyGen.Steps
import VerifiedGarbage.Proof.MlDsa.PPC64LE.KeyGen.Lay
import VerifiedGarbage.Proof.MlDsa.PPC64LE.KeyGen.Piece
import VerifiedGarbage.Proof.MlDsa.PreparedKey.Values
import VerifiedGarbage.Proof.MlDsa.Verify.Bounds
import VerifiedGarbage.Proof.MlDsa.Verify.Final
import VerifiedGarbage.Proof.MlDsa.Verify.Norm
import VerifiedGarbage.Proof.MlKem.KPke
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.MlKem.PPC64LE.CmpSel
import VerifiedGarbage.Proof.MlKem.PPC64LE.Common
import VerifiedGarbage.Proof.MlKem.PPC64LE.Sample
import VerifiedGarbage.Proof.Framework.PPC64LE.StackScratch
meta import VerifiedGarbage.Proof.Framework.PPC64LE.Taint
meta import VerifiedGarbage.Proof.MlDsa.KeyGen.Good
meta import VerifiedGarbage.Proof.MlDsa.KeyGen.Rest
meta import VerifiedGarbage.Proof.MlDsa.PPC64LE.KeyGen.Seeds
meta import VerifiedGarbage.Proof.MlDsa.PPC64LE.KeyGen.Site
meta import VerifiedGarbage.Proof.MlDsa.PPC64LE.KeyGen.Steps
meta import VerifiedGarbage.Proof.MlDsa.PPC64LE.Verify.SampA
meta import VerifiedGarbage.Proof.MlDsa.Verify.Bounds
meta import VerifiedGarbage.Proof.MlDsa.Verify.Final
meta import VerifiedGarbage.Proof.MlKem.KPke
meta import VerifiedGarbage.Proof.MlKem.Mem
public meta import VerifiedGarbage.Proof.Framework.TacticTemplate

/-! ### `MlDsa.PPC64LE.Verify.Hash`, which this module and modules that import it used -/

section

/-! ### `MlDsa.PPC64LE.Verify.Compute`, which this module and modules that import it used -/

section

/-!
# ML-DSA verification on PPC64LE: after `c`

Once `c` is sampled, the rest of the function computes `w′₁` from it, and
from the rows of `Â`, two in memory at a time, whatever the samplers gave:
`cc` and `A'`, with `r24` as `R` (`KC5`); which writes keep it (`K5Chk`,
`k5chks`); and the NTTs of `z` and `c`.
-/

@[expose] public section

namespace VG.Proof.MlDsa.PPC64LE.Verify

open VG VG.PPC64LE VG.Proof.MlKem.PPC64LE
open VG.Proof.MlDsa.PPC64LE.KeyGen (Site OkW ix tri lpa PtrIn Piece Two Rel2 rel_of relInv Callee ip_ok ip_tr
  polyIs_keepW polyAt_keepW reduced_keepW bytes_keepW keepD Regs2)
open VG.Impl.MlDsa.PPC64LE.Verify
open VG.Impl.MlDsa (KeyForm verifyWords)
open VG.Spec.MlDsa (Params toRq ntt simpleBitPack)
open VG.Proof.MlDsa (HintIs PolyIs polyAt Reduced)
open VG.Proof.MlDsa.Verify (vZ vRho zHat w1Row)
open VG.Proof.MlDsa.KeyGen (ifp ifn)
open VG.Spec.Sha3 (bytesAt)

variable {kf : KeyForm}

/-- What the samplers of `c` and of the entries of `Â` before `(ra, ca)` give,
with `R` their result: `A'` and `cc` those of the standard for some bounds if
`R` is 1, and a sampler failing within the least bounds if 0. -/
def Gd (p : Params) (σ : State) (ra ca : Nat) (A' : Nat → Nat → Spec.MlDsa.Poly) (cc : Spec.MlDsa.Poly)
    (R : BitVec 64) : Prop :=
  ∃ q : Bool, R = flag q ∧
    (q = true → (∀ r s', s' < p.ℓ → Dn ra ca r s' → ∃ b : Nat,
      Spec.MlDsa.rejNTTPoly b (Proof.MlDsa.Verify.aSeed (pkOf p σ) r s') = some (A' r s')) ∧
      ∃ b : Nat, (Spec.MlDsa.sampleInBall p.τ b (Proof.MlDsa.Verify.vCt p (sgOf p σ))).map toRq = some cc) ∧
    (q = false → (∃ r s', s' < p.ℓ ∧ Dn ra ca r s' ∧ Spec.MlDsa.rejNTTPoly Spec.MlDsa.minBounds.rejNTT
      (Proof.MlDsa.Verify.aSeed (pkOf p σ) r s') = none) ∨
      Spec.MlDsa.sampleInBall p.τ Spec.MlDsa.minBounds.ball (Proof.MlDsa.Verify.vCt p (sgOf p σ)) = none)

/-- The memory after `c`: `w′₁` from `A'` and `cc`, `nr` rows of it so far, and
the entries of `Â` from row `nr` on that are before `(ra, ca)`. -/
structure KM (p : Params) (kf : KeyForm) (STK : Nat) (σ : State) (A' : Nat → Nat → Spec.MlDsa.Poly) (cc : Spec.MlDsa.Poly)
    (h : List (Vector Bool Spec.MlDsa.n)) (nz : Nat) (nc : Bool) (nr ra ca : Nat) (s : State) : Prop where
  vc : VC p kf STK σ s
  hh : hintOf p σ = some h
  hint : HintIs s.mem ((vlay p kf STK σ).A 0 (oP 0)) p.k h
  rho : bytesAt s.mem ((vlay p kf STK σ).A 0 oSB) 32 = vRho (pkOf p σ)
  a : kf = .encoded → ∀ r s', s' < p.ℓ → nr ≤ r → Dn ra ca r s' → PolyIs s.mem (aA p kf STK σ r s') (A' r s')
  z : ∀ i < p.ℓ, PolyIs s.mem ((vlay p kf STK σ).A 0 (oP (8 + i)))
    (if i < nz then zHat p (sgOf p σ) i else toRq (vZ p (sgOf p σ) i))
  c : PolyIs s.mem ((vlay p kf STK σ).A 0 (oP 15)) (if nc then ntt cc else cc)
  rows : ∀ r < nr, bytesAt s.mem ((vlay p kf STK σ).A 0 (oB + w1Len p * r)) (w1Len p) =
    simpleBitPack (w1Row p (pkOf p σ) (sgOf p σ) A' (ntt cc) h r) (w1Max p)

/-- `KM`, with the samplers' result so far, `R`, in `r24`. -/
structure KC5 (p : Params) (kf : KeyForm) (STK : Nat) (σ : State) (A' : Nat → Nat → Spec.MlDsa.Poly) (cc : Spec.MlDsa.Poly)
    (h : List (Vector Bool Spec.MlDsa.n)) (R : BitVec 64) (nz : Nat) (nc : Bool) (nr ra ca : Nat) (s : State) : Prop
    extends KM p kf STK σ A' cc h nz nc nr ra ca s where
  r24 : s.gpr .r24 = R
  gd : Gd p σ ra ca A' cc R

/-- A part that writes `W` keeps what `KC5` says of the polynomials it does not write. -/
structure K5Chk (p : Params) (kf : KeyForm) (STK : Nat) (nr ra ca : Nat) (W : List (Nat × Nat × Nat)) : Prop where
  vc : vcChk p kf STK W = true
  hint : sepAll [scrLen p kf, STK, p.pkLen, 64, p.sigLen] (0, oP 0, 1024 * p.k) W = true
  rho : sepAll [scrLen p kf, STK, p.pkLen, 64, p.sigLen] (0, oSB, 32) W = true
  a : kf = .encoded → ∀ r s', s' < p.ℓ → nr ≤ r → r < ra ∨ r = ra ∧ s' < ca →
    sepAll [scrLen p kf, STK, p.pkLen, 64, p.sigLen] (0, oP (21 + 8 * (r % 2) + s'), 1024) W = true
  z : ∀ i < p.ℓ, sepAll [scrLen p kf, STK, p.pkLen, 64, p.sigLen] (0, oP (8 + i), 1024) W = true
  c : sepAll [scrLen p kf, STK, p.pkLen, 64, p.sigLen] (0, oP 15, 1024) W = true
  rows : ∀ r < nr, sepAll [scrLen p kf, STK, p.pkLen, 64, p.sigLen] (0, oB + w1Len p * r, w1Len p) W = true

/-- Proves a `K5Chk`, in each case of `w1Len`. -/
tactic_template "k5chk " hF:term:max : tactic => `(tactic| (
      rcases ($hF).w1l with hw1 | ⟨hw1, _⟩ <;>
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> vsep $hF [vcChk, hw1]))

theorem sepAll_append {sz : List Nat} {a : Nat × Nat × Nat} {W₁ W₂ : List (Nat × Nat × Nat)}
    (h₁ : sepAll sz a W₁ = true) (h₂ : sepAll sz a W₂ = true) : sepAll sz a (W₁ ++ W₂) = true := by
  simp only [sepAll, List.all_append, Bool.and_eq_true] at *
  exact ⟨h₁, h₂⟩

theorem vcChk_append {p : Params} {STK : Nat} {W₁ W₂ : List (Nat × Nat × Nat)} (h₁ : vcChk p kf STK W₁ = true)
    (h₂ : vcChk p kf STK W₂ = true) : vcChk p kf STK (W₁ ++ W₂) = true := by
  simp only [vcChk, List.all_append, Bool.and_eq_true] at *
  exact ⟨⟨⟨⟨sepAll_append h₁.1.1.1.1 h₂.1.1.1.1, h₁.1.1.1.2, h₂.1.1.1.2⟩, sepAll_append h₁.1.1.2 h₂.1.1.2⟩,
    sepAll_append h₁.1.2 h₂.1.2⟩, sepAll_append h₁.2 h₂.2⟩

/-- The checks of two parts of writes, for both. -/
theorem K5Chk.append {p : Params} {STK nr ra ca : Nat} {W₁ W₂ : List (Nat × Nat × Nat)} (h₁ : K5Chk p kf STK nr ra ca W₁)
    (h₂ : K5Chk p kf STK nr ra ca W₂) : K5Chk p kf STK nr ra ca (W₁ ++ W₂) :=
  ⟨vcChk_append h₁.vc h₂.vc, sepAll_append h₁.hint h₂.hint,
    sepAll_append h₁.rho h₂.rho,
    fun e r s hs hr hd => sepAll_append (h₁.a e r s hs hr hd) (h₂.a e r s hs hr hd), fun i hi => sepAll_append (h₁.z i hi) (h₂.z i hi),
    sepAll_append h₁.c h₂.c, fun r hr => sepAll_append (h₁.rows r hr) (h₂.rows r hr)⟩

/-! `K5Chk` of the writes of a part, from those of each region, each proved once for
any region (`k5chk` on a literal list of writes costs seconds). -/

theorem K5Chk.nil {p : Params} (_ : VFacts p kf) {STK nr ra ca : Nat} (_ : nr ≤ p.k) : K5Chk p kf STK nr ra ca [] :=
  ⟨rfl, rfl, rfl, fun _ _ _ _ _ _ => rfl, fun _ _ => rfl, rfl, fun _ _ => rfl⟩

theorem K5Chk.stk {p : Params} (hF : VFacts p kf) {STK nr ra ca : Nat} (hnr : nr ≤ p.k) : K5Chk p kf STK nr ra ca [(1, 0, STK)] := by
  k5chk hF

/-- A write to `scratch` apart from what `KC5` holds: within the first `oP 19` bytes, or, where the
rows of `Â` are sampled, within the first `oP 21`, or to the entries of `Â` that are not before `(ra, ca)`,
in the first of two rows. -/
theorem K5Chk.c0 {p : Params} (hF : VFacts p kf) {STK nr ra ca : Nat} (hnr : nr ≤ p.k) {o n : Nat}
    (h1 : o + n ≤ 840 ∨ 912 ≤ o ∧ o + n ≤ oSB ∨ oSB + 32 ≤ o) (h2 : o + n ≤ oB ∨ oB + w1Len p * nr ≤ o) (h3 : o + n ≤ oP 0 ∨ oP 8 ≤ o)
    (h4 : o + n ≤ oP 8 ∨ oP 16 ≤ o) (h5 : o + n ≤ oP 19 ∨ kf = .encoded ∧ (o + n ≤ oP 21 ∨
      nr % 2 = 0 ∧ nr ≤ ra ∧ ra ≤ nr + 1 ∧ oP (21 + 8 * (ra % 2) + ca) ≤ o ∧ o + n ≤ oP (29 + p.ℓ))) :
    K5Chk p kf STK nr ra ca [(0, o, n)] := by
  simp only [oB, oP, oSB] at h1 h2 h3 h4 h5
  rcases h5 with h5 | ⟨he, h5⟩ <;>
  rcases hF.w1l with hw1 | ⟨hw1, _⟩ <;> rw [hw1] at h2 <;>
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> vsep hF [vcChk, hw1]

theorem K5Chk.cons_w {p : Params} (hF : VFacts p kf) {STK nr ra ca : Nat} (hnr : nr ≤ p.k) {o n : Nat}
    {W : List (Nat × Nat × Nat)}
    (h1 : o + n ≤ 840 ∨ 912 ≤ o ∧ o + n ≤ oSB ∨ oSB + 32 ≤ o) (h2 : o + n ≤ oB ∨ oB + w1Len p * nr ≤ o ∨ oB + 1024 ≤ o)
    (h3 : o + n ≤ oP 0 ∨ oP 8 ≤ o) (h4 : o + n ≤ oP 8 ∨ oP 16 ≤ o) (h5 : o + n ≤ oP 19 ∨ kf = .encoded ∧ (o + n ≤ oP 21 ∨
      nr % 2 = 0 ∧ nr ≤ ra ∧ ra ≤ nr + 1 ∧ oP (21 + 8 * (ra % 2) + ca) ≤ o ∧ o + n ≤ oP (29 + p.ℓ)))
    (h : K5Chk p kf STK nr ra ca W) : K5Chk p kf STK nr ra ca ((0, o, n) :: W) := by
  have : w1Len p * nr ≤ 1024 := by
    have := Nat.mul_le_mul_left (w1Len p) hnr; rw [Nat.mul_comm (w1Len p) p.k] at this; have := hF.w1; omega_arith
  exact (K5Chk.c0 hF hnr h1 (by omega_using [h2, this]) h3 h4 h5).append (W₁ := [_]) h

theorem K5Chk.cons_c0 {p : Params} (hF : VFacts p kf) {STK nr ra ca : Nat} (hnr : nr ≤ p.k) {o n : Nat}
    {W : List (Nat × Nat × Nat)}
    (h1 : o + n ≤ 840 ∨ 912 ≤ o ∧ o + n ≤ oSB ∨ oSB + 32 ≤ o) (h2 : o + n ≤ oB ∨ oB + w1Len p * nr ≤ o ∨ oB + 1024 ≤ o)
    (h3 : o + n ≤ oP 0 ∨ oP 8 ≤ o) (h4 : o + n ≤ oP 8 ∨ oP 16 ≤ o) (h5 : o + n ≤ oP 19)
    (h : K5Chk p kf STK nr ra ca W) : K5Chk p kf STK nr ra ca ((0, o, n) :: W) :=
  K5Chk.cons_w hF hnr h1 h2 h3 h4 (.inl h5) h

/-- `K5Chk.cons_c0` where the rows of `Â` are sampled. -/
theorem K5Chk.cons_s {p : Params} (hF : VFacts p kf) {STK nr ra ca : Nat} (hnr : nr ≤ p.k) (he : kf = .encoded)
    {o n : Nat} {W : List (Nat × Nat × Nat)}
    (h1 : o + n ≤ 840 ∨ 912 ≤ o ∧ o + n ≤ oSB ∨ oSB + 32 ≤ o) (h2 : o + n ≤ oB ∨ oB + w1Len p * nr ≤ o ∨ oB + 1024 ≤ o)
    (h3 : o + n ≤ oP 0 ∨ oP 8 ≤ o) (h4 : o + n ≤ oP 8 ∨ oP 16 ≤ o) (h5 : o + n ≤ oP 21 ∨
      nr % 2 = 0 ∧ nr ≤ ra ∧ ra ≤ nr + 1 ∧ oP (21 + 8 * (ra % 2) + ca) ≤ o ∧ o + n ≤ oP (29 + p.ℓ))
    (h : K5Chk p kf STK nr ra ca W) : K5Chk p kf STK nr ra ca ((0, o, n) :: W) :=
  K5Chk.cons_w hF hnr h1 h2 h3 h4 (.inr ⟨he, h5⟩) h

/-- A write of `t̂₁[r]` of a sampled row. -/
theorem K5Chk.cons_pT {p : Params} (hF : VFacts p kf) (he : kf = .encoded) {STK r : Nat} (hr : r < p.k) {W : List (Nat × Nat × Nat)}
    (h : K5Chk p kf STK r (2 * (r / 2) + 2) 0 W) :
    K5Chk p kf STK r (2 * (r / 2) + 2) 0 ((0, oP (20 + 8 * (r % 2)), 1024) :: W) := by
  refine K5Chk.append (W₁ := [_]) ?_ h
  k5chk hF

theorem K5Chk.cons_stk {p : Params} (hF : VFacts p kf) {STK nr ra ca : Nat} (hnr : nr ≤ p.k) {W : List (Nat × Nat × Nat)}
    (h : K5Chk p kf STK nr ra ca W) : K5Chk p kf STK nr ra ca ((1, 0, STK) :: W) :=
  (K5Chk.stk hF hnr).append (W₁ := [_]) h

/-- Proves a `K5Chk` of writes to `scratch` and the stack, with `hnr : nr ≤ p.k`. -/
tactic_template "k5chks " hF:term:max hnr:term:max : tactic => `(tactic| (
                   repeat' (first
                     | with_reducible exact VG.Proof.MlDsa.PPC64LE.Verify.K5Chk.nil $hF $hnr
                     | apply VG.Proof.MlDsa.PPC64LE.Verify.K5Chk.cons_stk $hF $hnr
                     | apply VG.Proof.MlDsa.PPC64LE.Verify.K5Chk.cons_s $hF $hnr (by with_reducible assumption)
                     | apply VG.Proof.MlDsa.PPC64LE.Verify.K5Chk.cons_c0 $hF $hnr)
                   all_goals (
                     have := ($hF).w1.1; have := ($hF).k; have := ($hF).l
                     try simp only [VG.Impl.MlDsa.PPC64LE.Verify.oP, VG.Impl.MlDsa.PPC64LE.Verify.oB, VG.Impl.MlDsa.PPC64LE.Verify.oSS,
                       VG.Impl.MlDsa.PPC64LE.Verify.oSB, VG.Impl.MlDsa.PPC64LE.Verify.oCT]
                     omega_arith)))

section
variable {p : Params} {STK : Nat} {σ : State} {A' : Nat → Nat → Spec.MlDsa.Poly} {cc : Spec.MlDsa.Poly}
  {h : List (Vector Bool Spec.MlDsa.n)} {R : BitVec 64} {nz : Nat} {nc : Bool} {nr ra ca : Nat} {s s' : State}

theorem KM.keep (hF : VFacts p kf) (hk5 : KM p kf STK σ A' cc h nz nc nr ra ca s) {W : List (Nat × Nat × Nat)}
    (hk : Kept ((vlay p kf STK σ).RL W) s s') (hc : K5Chk p kf STK nr ra ca W) : KM p kf STK σ A' cc h nz nc nr ra ca s' := by
  have hL := hk5.vc.site.ok
  have hle : w1Len p ≤ 2 ^ 64 := by rcases hF.w1l with e | ⟨e, _⟩ <;> omega_using [e]
  exact ⟨hk5.vc.keep hk hc.vc, hk5.hh, hintIs_keepW hL hk.frame hc.hint (by decide) (by have := hF.k; omega_using [this]) hk5.hint,
    (bytes_keepW hL hk.frame hc.rho (by decide) (by decide)).trans hk5.rho,
    fun e r s' hs' hr hd => polyIs_keepW hL hk.frame (hc.a e r s' hs' hr hd) (by decide) rfl (hk5.a e r s' hs' hr hd),
    fun i hi => polyIs_keepW hL hk.frame (hc.z i hi) (by decide) rfl (hk5.z i hi),
    polyIs_keepW hL hk.frame hc.c (by decide) rfl hk5.c,
    fun r hr => by rw [bytes_keepW hL hk.frame (hc.rows r hr) (by decide) hle]; exact hk5.rows r hr⟩

theorem KM.regs2 (hk5 : KM p kf STK σ A' cc h nz nc nr ra ca s) (hr : Regs2 s s') : KM p kf STK σ A' cc h nz nc nr ra ca s' := by
  have hm := hr.mem
  exact ⟨hk5.vc.regs2 hr, hk5.hh, by rw [hm]; exact hk5.hint, by rw [hm]; exact hk5.rho,
    fun e r s' hs' hr hd => by rw [hm]; exact hk5.a e r s' hs' hr hd, fun i hi => by rw [hm]; exact hk5.z i hi,
    by rw [hm]; exact hk5.c, fun r hr' => by rw [hm]; exact hk5.rows r hr'⟩

theorem KC5.keep (hF : VFacts p kf) (hk5 : KC5 p kf STK σ A' cc h R nz nc nr ra ca s) {W : List (Nat × Nat × Nat)}
    (hk : Kept ((vlay p kf STK σ).RL W) s s') (hc : K5Chk p kf STK nr ra ca W) : KC5 p kf STK σ A' cc h R nz nc nr ra ca s' :=
  ⟨hk5.toKM.keep hF hk hc, (hk.cs .r24 (by decide)).trans hk5.r24, hk5.gd⟩

/-- A row of `w′₁` is computed from the same row of `Â`. -/
theorem w1Row_congr {pk sg : List Byte} {A B : Nat → Nat → Spec.MlDsa.Poly} {ch : Spec.MlDsa.Poly} {r : Nat}
    (e : ∀ s, B r s = A r s) : w1Row p pk sg B ch h r = w1Row p pk sg A ch h r := by
  have ed : ∀ j, Proof.MlDsa.Verify.dotAcc p sg B r j = Proof.MlDsa.Verify.dotAcc p sg A r j := fun j => by
    induction j with
    | zero => rfl
    | succ j ih => rw [Proof.MlDsa.Verify.dotAcc, Proof.MlDsa.Verify.dotAcc, ih, e j]
  simp only [w1Row, Proof.MlDsa.Verify.wRow, ed]

/-- With other entries of `Â` in memory. -/
theorem KM.entries (hk5 : KM p kf STK σ A' cc h nz nc nr ra ca s) {B : Nat → Nat → Spec.MlDsa.Poly} {c d : Nat}
    (e : ∀ r < nr, ∀ s, B r s = A' r s) (hb : kf = .encoded → ∀ r s', s' < p.ℓ → nr ≤ r → Dn c d r s' → PolyIs s.mem (aA p kf STK σ r s') (B r s')) :
    KM p kf STK σ B cc h nz nc nr c d s :=
  ⟨hk5.vc, hk5.hh, hk5.hint, hk5.rho, hb, hk5.z, hk5.c, fun r hr => by
    rw [w1Row_congr (e r hr)]; exact hk5.rows r hr⟩

end

/-- The states of `compute` with `nz`, `nc`, `nr`, `ra` and `ca`, for some `A'`, `cc`, `h` and `R`. -/
abbrev KA (p : Params) (kf : KeyForm) (STK : Nat) (nz : Nat) (nc : Bool) (nr ra ca : Nat) (σ s : State) : Prop :=
  ∃ A' cc h R, KC5 p kf STK σ A' cc h R nz nc nr ra ca s

/-- `KA` between rows: the rows of `Â` are sampled in pairs. -/
abbrev KX (p : Params) (kf : KeyForm) (STK : Nat) (nz : Nat) (nc : Bool) (nr : Nat) (σ s : State) : Prop :=
  KA p kf STK nz nc nr (2 * ((nr + 1) / 2)) 0 σ s

/-! ## The NTTs of `z` and `c` -/

section
variable {P : Prims} {S : Nat} (hP : VPrimsOk P S) {p : Params} (hF : VFacts p kf) {STK : Nat} (hS : S ≤ STK)
include hP hF hS

theorem nttZ_ok {j : Nat} (hj : j < p.ℓ) {σ : State} {A' cc h R} {s : State}
    (hk5 : KC5 p kf STK σ A' cc h R j false 0 0 0 s) : WP isa (nttAt P (pZ j)) s (KC5 p kf STK σ A' cc h R (j + 1) false 0 0 0) := by
  have hk := hF.k; have hl := hF.l
  have hs := hk5.vc.site
  have hL := hs.ok
  have hz := hk5.z j hj
  rw [ifn (Nat.lt_irrefl j)] at hz
  unfold nttAt
  refine ip_ok (t := ntt) hP.ntt hs hS (f := pZ j) (w := sc oSS) ⟨⟨vptr_ok rfl (by unfold oP; omega_using [hj, hl]), by vsep hF⟩,
    ⟨vptr_ok rfl (by decide), by vsep hF⟩, show ix Reg.r31 ∈ vWb by decide, show ix Reg.r31 ∈ vWb by decide,
    by vsep hF⟩ hz.1 fun s' k' hb => ?_
  refine ⟨⟨hk5.vc.keep k' (by vsep hF [vcChk]), hk5.hh,
    hintIs_keepW hL k'.frame (by vsep hF) (by decide) (by omega_using [hk]) hk5.hint,
    (bytes_keepW hL k'.frame (by vsep hF) (by decide) (by decide)).trans hk5.rho, fun _ _ _ _ _ hd => absurd hd (by omega),
    fun i hi => ?_, polyIs_keepW hL k'.frame (by vsep hF) (by decide) rfl hk5.c,
    fun _ h => absurd h (Nat.not_lt_zero _)⟩, (k'.cs .r24 (by decide)).trans hk5.r24, hk5.gd⟩
  by_cases e : i = j
  · subst e
    rw [ifp (Nat.lt_succ_self _)]
    show PolyIs s'.mem (lpa (vlay p kf STK σ) (pZ i)) _
    have e2 : polyAt s.mem (lpa (vlay p kf STK σ) (pZ i)) = _ := hz.2
    rw [e2] at hb
    exact hb
  · have := polyIs_keepW hL k'.frame (i := 0) (o := oP (8 + i)) (by vsep hF) (by decide) rfl (hk5.z i hi)
    by_cases hlt : i < j
    · rwa [ifp hlt, ← ifp (show i < j + 1 by omega_using [hlt]) (zHat p (sgOf p σ) i) (toRq (vZ p (sgOf p σ) i))] at this
    · rwa [ifn hlt, ← ifn (show ¬ i < j + 1 by omega_using [e, hlt]) (zHat p (sgOf p σ) i) (toRq (vZ p (sgOf p σ) i))] at this

theorem nttZ_piece {j : Nat} (hj : j < p.ℓ) :
    VPiece p kf STK (KX p kf STK j false 0) (KX p kf STK (j + 1) false 0) (nttAt P (pZ j)) := by
  have hl := hF.l
  refine ⟨fun _ _ _ ⟨A', cc, h, R, hk5⟩ => WP.mono (nttZ_ok hP hF hS hj hk5) fun _ h' => ⟨A', cc, h, R, h'⟩, ?_⟩
  unfold nttAt
  refine rel_of (Q := fun x y => ∃ σ, Two (vlay p kf STK σ) vWb STK x y ∧
    Reduced x.mem (lpa (vlay p kf STK σ) (pZ j)) ∧ Reduced y.mem (lpa (vlay p kf STK σ) (pZ j)))
    (RelCT.exists_ fun σ => ip_tr (t := ntt) hP.ntt hS (f := pZ j) (w := sc oSS)
      (⟨⟨vptr_ok rfl (by unfold oP; omega_using [hj, hl]), by vsep hF⟩, ⟨vptr_ok rfl (by decide), by vsep hF⟩,
        show ix Reg.r31 ∈ vWb by decide, show ix Reg.r31 ∈ vWb by decide, by vsep hF⟩ : KeyGen.IpOk (vlay p kf STK σ) vWb _ _)
      fun x y ⟨T, a, b⟩ => ⟨T.1, T.2.1, T.2.2, a, b⟩)
    fun σ₁ _ _ _ _ _ pub ⟨_, _, _, _, h₁⟩ ⟨_, _, _, _, h₂⟩ => ?_
  have r₂ : Reduced _ (lpa (vlay p kf STK _) (pZ j)) := (h₂.z j hj).1
  rw [← vlay_pub pub] at r₂
  exact ⟨σ₁, vc_twoL pub h₁.vc h₂.vc, (h₁.z j hj).1, r₂⟩

theorem nttC_ok {σ : State} {A' cc h R} {s : State} (hk5 : KC5 p kf STK σ A' cc h R p.ℓ false 0 0 0 s) :
    WP isa (nttAt P pC) s (KC5 p kf STK σ A' cc h R p.ℓ true 0 0 0) := by
  have hk := hF.k; have hl := hF.l
  have hs := hk5.vc.site
  have hL := hs.ok
  unfold nttAt
  refine ip_ok (t := ntt) hP.ntt hs hS (f := pC) (w := sc oSS) ⟨⟨vptr_ok rfl (by decide), by vsep hF⟩,
    ⟨vptr_ok rfl (by decide), by vsep hF⟩, show ix Reg.r31 ∈ vWb by decide, show ix Reg.r31 ∈ vWb by decide,
    by vsep hF⟩ hk5.c.1 fun s' k' hb => ?_
  refine ⟨⟨hk5.vc.keep k' (by vsep hF [vcChk]), hk5.hh,
    hintIs_keepW hL k'.frame (by vsep hF) (by decide) (by omega_using [hk]) hk5.hint,
    (bytes_keepW hL k'.frame (by vsep hF) (by decide) (by decide)).trans hk5.rho, fun _ _ _ _ _ hd => absurd hd (by omega),
    fun i hi => polyIs_keepW hL k'.frame (by vsep hF) (by decide) rfl (hk5.z i hi), ?_,
    fun _ h => absurd h (Nat.not_lt_zero _)⟩, (k'.cs .r24 (by decide)).trans hk5.r24, hk5.gd⟩
  show PolyIs s'.mem (lpa (vlay p kf STK σ) pC) _
  have e2 : polyAt s.mem (lpa (vlay p kf STK σ) pC) = cc := hk5.c.2
  rw [e2] at hb
  exact hb

theorem nttC_piece : VPiece p kf STK (KX p kf STK p.ℓ false 0) (KX p kf STK p.ℓ true 0) (nttAt P pC) := by
  refine ⟨fun _ _ _ ⟨A', cc, h, R, hk5⟩ => WP.mono (nttC_ok hP hF hS hk5) fun _ h' => ⟨A', cc, h, R, h'⟩, ?_⟩
  unfold nttAt
  refine rel_of (Q := fun x y => ∃ σ, Two (vlay p kf STK σ) vWb STK x y ∧
    Reduced x.mem (lpa (vlay p kf STK σ) pC) ∧ Reduced y.mem (lpa (vlay p kf STK σ) pC))
    (RelCT.exists_ fun σ => ip_tr (t := ntt) hP.ntt hS (f := pC) (w := sc oSS)
      (⟨⟨vptr_ok rfl (by decide), by vsep hF⟩, ⟨vptr_ok rfl (by decide), by vsep hF⟩,
        show ix Reg.r31 ∈ vWb by decide, show ix Reg.r31 ∈ vWb by decide, by vsep hF⟩ : KeyGen.IpOk (vlay p kf STK σ) vWb _ _)
      fun x y ⟨T, a, b⟩ => ⟨T.1, T.2.1, T.2.2, a, b⟩)
    fun σ₁ _ _ _ _ _ pub ⟨_, _, _, _, h₁⟩ ⟨_, _, _, _, h₂⟩ => ?_
  have r₂ : Reduced _ (lpa (vlay p kf STK _) pC) := h₂.c.1
  rw [← vlay_pub pub] at r₂
  exact ⟨σ₁, vc_twoL pub h₁.vc h₂.vc, h₁.c.1, r₂⟩

end

end VG.Proof.MlDsa.PPC64LE.Verify

end

end

/-!
# ML-DSA verification on PPC64LE: `c̃′`

As on 32-bit ARM (`Proof/MlDsa/Arm/Verify/Hash.lean`):
`c̃′ = H(μ ‖ w1Encode(w′₁), λ/4)` to `2048` (`vhash_piece`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.PPC64LE.Verify

open VG VG.PPC64LE VG.Proof.MlKem.PPC64LE
open VG.Proof.MlDsa.PPC64LE.KeyGen (Site OkW ix tri lpa PtrIn Piece Two Rel2 rel_of relInv hashLay hashLay_ptr
  hashS hashS_tr pieceS ix_ne1 shake31)
open VG.Impl.MlDsa.PPC64LE.Verify
open VG.Impl.MlDsa (KeyForm verifyWords)
open VG.Impl.MlKem.PPC64LE (hash)
open VG.Spec.MlDsa (Params toRq ntt simpleBitPack)
open VG.Proof.MlDsa (HintIs PolyIs polyAt Reduced)
open VG.Proof.MlDsa.Verify (vZ zHat w1Row)
open VG.Spec.Sha3 (bytesAt)

variable {kf : KeyForm}

/-- The buffers of the sponge: `mu` and `scratch`. -/
abbrev Kmu : Nat → Bool := fun i => i == 3

theorem kmu : ∀ i < 5, ∀ j < 5, i ≠ j → 2 ≤ i → 2 ≤ j → Kmu i = true → Kmu j = true → i ∈ vWb ∨ j ∈ vWb :=
  fun i _ j _ hij _ _ hi hj => by
    simp only [Kmu, beq_iff_eq] at hi hj; omega

/-- `w1Encode(w′₁)` of rows `A'`, `cc` and `h`. -/
abbrev w1Enc (p : Params) (σ : State) (A' : Nat → Nat → Spec.MlDsa.Poly) (cc : Spec.MlDsa.Poly)
    (h : List (Vector Bool Spec.MlDsa.n)) : List Byte :=
  (List.range p.k).flatMap fun r => simpleBitPack (w1Row p (pkOf p σ) (sgOf p σ) A' (ntt cc) h r) (w1Max p)

theorem flatMap_congr_mem' {α β : Type} {f g : α → List β} : ∀ {l : List α}, (∀ x ∈ l, f x = g x) →
    l.flatMap f = l.flatMap g
  | [], _ => rfl
  | x :: l, h => by
    rw [List.flatMap_cons, List.flatMap_cons, h x (List.mem_cons_self ..),
      flatMap_congr_mem' fun y hy => h y (List.mem_cons_of_mem _ hy)]

/-- After the hash. -/
abbrev KF (p : Params) (kf : KeyForm) (STK : Nat) (σ s : State) : Prop :=
  ∃ A' cc h R, KC5 p kf STK σ A' cc h R p.ℓ true p.k (2 * ((p.k + 1) / 2)) 0 s ∧
    bytesAt s.mem ((vlay p kf STK σ).A 0 oCT) p.ctildeLen = Spec.MlDsa.H (muOf σ ++ w1Enc p σ A' cc h) p.ctildeLen

theorem vhPieces {p : Params} (hF : VFacts p kf) {STK : Nat} {σ s : State} (hs : Site (vlay p kf STK σ) vWb STK s) :
    (∀ pc ∈ ([⟨.r29, 0, 64⟩, ⟨.r31, oB, p.k * w1Len p⟩] : List Impl.MlKem.PPC64LE.Piece),
      PieceOk (hashLay (vlay p kf STK σ) s Kmu) ix s false pc) ∧
    PieceOk (hashLay (vlay p kf STK σ) s Kmu) ix s true (⟨.r31, oCT, p.ctildeLen⟩ : Impl.MlKem.PPC64LE.Piece) := by
  have hk := hF.k
  obtain ⟨w1a, w1b⟩ := hF.w1
  refine ⟨fun pc hpc => ?_, pieceS hs rfl (show oCT < 32768 by decide)
    (show p.ctildeLen < 32768 by rcases hF.ct with e | e | e <;> omega_using [e])
    (show 0 < p.ctildeLen by rcases hF.ct with e | e | e <;> omega_using [e])
    (by rcases hF.ct with e | e | e <;> vsep hF [hashLay, Lay.size, e]) (.inl rfl)
    fun _ => show ix Reg.r31 ∈ vWb by decide⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpc
  rcases hpc with rfl | rfl
  · exact pieceS hs rfl (show (0 : Nat) < 32768 by decide) (show 64 < 32768 by decide) (by decide)
      (by vsep hF [hashLay, Lay.size]) (.inr rfl) fun h => absurd h (by decide)
  · exact pieceS hs rfl (show oB < 32768 by decide) (show p.k * w1Len p < 32768 by omega_using [w1a]) w1b
      (by rcases hF.w1l with e | ⟨e, _⟩ <;> vsep hF [hashLay, Lay.size, e]) (.inl rfl) fun h => absurd h (by decide)

theorem B_bytes {p : Params} {STK : Nat} {σ : State} {A' cc h R nz nc a b} {s : State}
    (hk5 : KC5 p kf STK σ A' cc h R nz nc p.k a b s) :
    bytesAt s.mem ((vlay p kf STK σ).A 0 oB) (p.k * w1Len p) = w1Enc p σ A' cc h := by
  rw [Nat.mul_comm, Lay.A, Proof.MlDsa.KeyGen.bytesAt_pieces s.mem _ oB (w1Len p) p.k]
  exact flatMap_congr_mem' fun r hr => hk5.rows r (List.mem_range.mp hr)

theorem vhash_ok {p : Params} (hF : VFacts p kf) {STK : Nat} {σ : State} {A' cc h R} {s : State}
    (hk5 : KC5 p kf STK σ A' cc h R p.ℓ true p.k (2 * ((p.k + 1) / 2)) 0 s) :
    WP isa (hash 136 0x1f [⟨.r29, 0, 64⟩, ⟨.r31, oB, p.k * w1Len p⟩] [⟨.r31, oCT, p.ctildeLen⟩]) s
      (KF p kf STK σ) := by
  have hk := hF.k
  have hs := hk5.vc.site
  obtain ⟨hin, hq⟩ := vhPieces hF hs
  refine WP.mono (hashS hs kmu (rate := 136) (sfx := 0x1f) (by decide) (by decide) (by simp) hin hq)
    fun s' ⟨k', o'⟩ => ⟨A', cc, h, R, hk5.keep hF k' ?_, ?_⟩
  · have : p.ctildeLen ≤ 64 := by rcases hF.ct with e | e | e <;> omega_using [e]
    k5chks hF (Nat.le_refl _)
  · have o₃ : bytesAt s'.mem ((vlay p kf STK σ).A 0 oCT) p.ctildeLen = _ := o'
    rw [o₃]
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil, Lay.pb,
      hashLay_ptr _ _ _ (ix_ne1 _)]
    have e1 : bytesAt s.mem ((vlay p kf STK σ).ptr (ix Reg.r29) + BitVec.ofNat 64 0) 64 = muOf σ :=
      hk5.vc.mu
    have e2 : bytesAt s.mem ((vlay p kf STK σ).ptr (ix Reg.r31) + BitVec.ofNat 64 oB) (p.k * w1Len p) =
        w1Enc p σ A' cc h := B_bytes hk5
    rw [e1, e2, shake31]
    exact (Proof.MlKem.shake256_eq _ _).symm

theorem vhash_piece {p : Params} (hF : VFacts p kf) {STK : Nat} :
    VPiece p kf STK (KX p kf STK p.ℓ true p.k) (KF p kf STK)
      (hash 136 0x1f [⟨.r29, 0, 64⟩, ⟨.r31, oB, p.k * w1Len p⟩] [⟨.r31, oCT, p.ctildeLen⟩]) :=
  ⟨fun _ _ _ ⟨_, _, _, _, h⟩ => vhash_ok hF h,
    rel_of (RelCT.exists_ fun σ => hashS_tr kmu (rate := 136) (sfx := 0x1f) (by decide) (by decide)
      (by simp) (fun s hs => (vhPieces hF (σ := σ) hs).1) (fun s hs => (vhPieces hF hs).2) fun _ _ h => h)
      fun σ₁ _ _ _ _ _ pub ⟨_, _, _, _, h₁⟩ ⟨_, _, _, _, h₂⟩ => ⟨σ₁, vc_twoL pub h₁.vc h₂.vc⟩⟩

end VG.Proof.MlDsa.PPC64LE.Verify

end

end

/-!
# ML-DSA verification on PPC64LE: `c̃′ = c̃`

As on 32-bit ARM (`Proof/MlDsa/Arm/Verify/Cmp.lean`): `r24 ← 0` unless
`c̃′ = c̃`, without a branch (`cmp_piece`), by ML-KEM's loop comparing two
buffers (`Proof/MlKem/PPC64LE/CmpSel.lean`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.PPC64LE.Verify

open VG VG.PPC64LE VG.Proof.MlKem.PPC64LE
open VG.Proof.MlDsa.PPC64LE.KeyGen (Site OkW ix tri lpa PtrIn Piece Two Rel2 rel_of relInv argOk arg_ok
  argOk_ne baseReg_of base_pres)
open VG.Impl.MlDsa.PPC64LE.Verify
open VG.Impl.MlDsa (KeyForm verifyWords)
open VG.Impl.MlDsa.PPC64LE.KeyGen (Ptr Arg)
open VG.Impl.MlKem.PPC64LE (cmpBody)
open VG.Spec.MlDsa (Params)
open VG.Spec.Sha3 (bytesAt)

variable {kf : KeyForm}

/-! ## A state that differs but in registers other than the layout's -/

theorem siteCongr {L : Lay} {Wb : List Nat} {STK : Nat} {s s' : State} (h : Site L Wb STK s)
    (hr : ∀ r ∈ [Reg.r28, .r29, .r30, .r31], s'.gpr r = s.gpr r) (hsp : s'.sp = s.sp) (hrd : s'.rd = s.rd)
    (hwr : s'.wr = s.wr) : Site L Wb STK s' :=
  ⟨h.ok, h.len, h.w0, h.w1, h.sz0, h.sz1, by rw [hsp]; exact h.p1, h.s48, by rw [hsp]; exact h.spk,
    by rw [hr _ (by decide)]; exact h.r31, by rw [hr _ (by decide)]; exact h.r30,
    by rw [hr _ (by decide)]; exact h.r29, by rw [hr _ (by decide)]; exact h.r28,
    by rw [hwr]; exact h.cw, by rw [hrd, hwr]; exact h.cr, by rw [hsp]; exact h.sl⟩

theorem VC.congr {p : Params} {STK : Nat} {σ s s' : State} (h : VC p kf STK σ s)
    (hr : ∀ r ∈ preserved, r ≠ .r24 → r ≠ .r26 → s'.gpr r = s.gpr r) (hm : s'.mem = s.mem) (hsp : s'.sp = s.sp)
    (hrd : s'.rd = s.rd) (hwr : s'.wr = s.wr) : VC p kf STK σ s' :=
  ⟨siteCongr h.site (fun r hr' => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
      rcases hr' with rfl | rfl | rfl | rfl <;> exact hr _ (by decide) (by decide) (by decide)) hsp hrd hwr,
    hrd.trans h.rd, hwr.trans h.wr, hsp.trans h.sp,
    fun r hp hs => by
      have : r ≠ .r24 ∧ r ≠ .r26 := ⟨fun e => by subst e; simp [savedTop] at hs,
        fun e => by subst e; simp [savedTop] at hs⟩
      rw [hr r hp this.1 this.2]; exact h.pres r hp hs,
    by rw [hm]; exact h.sav, by rw [hm]; exact h.pk, by rw [hm]; exact h.mu, by rw [hm]; exact h.sg,
    (hr .r27 (by decide) (by decide) (by decide)).trans h.r27, fun hc => by rw [hm]; exact h.rows hc⟩

/-! ## The comparison -/

theorem cmpPre_ok {a b : Ptr} (ha : argOk (.ptr a) = true) (hb : argOk (.ptr b) = true) {n : Nat} (hn : n < 2 ^ 31)
    (s : State) :
    WP isa (.block (Arg.instrs .r3 (.ptr a) ++ Arg.instrs .r4 (.ptr b) ++ Arg.instrs .r26 (.imm n) ++
      ([.li .r12 0] : List Instr))) s fun s' =>
      s'.gpr .r3 = s.gpr a.1 + BitVec.ofNat 64 a.2 ∧ s'.gpr .r4 = s.gpr b.1 + BitVec.ofNat 64 b.2 ∧
      s'.gpr .r26 = BitVec.ofNat 64 n ∧ s'.gpr .r12 = 0 ∧ (∀ r ∈ preserved, r ≠ .r26 → s'.gpr r = s.gpr r) ∧
      s'.mem = s.mem ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧ s'.sp = s.sp := by
  have pa := base_pres (baseReg_of ha)
  have pb := base_pres (baseReg_of hb)
  rw [WP.block_append_iff, WP.block_append_iff, WP.block_append_iff]
  refine WP.mono (arg_ok .r3 ha (argOk_ne (by decide) ha) s) fun s1 e1 => ?_
  refine WP.mono (arg_ok .r4 hb (argOk_ne (by decide) hb) s1) fun s2 e2 => ?_
  refine WP.mono (arg_ok .r26 (a := .imm n) (by simp only [argOk, decide_eq_true_eq]; exact hn)
    (fun _ e => by cases e) s2) fun s3 e3 => ?_
  subst e1 e2 e3
  prun []
  have nb3 : b.1 ≠ .r3 := fun e => by rw [e] at pb; simp [preserved] at pb
  refine ⟨rfl, by simp only [KeyGen.argVal, RegUpd.gpr_write_of_ne _ _ nb3], rfl, rfl, fun r hr hs => ?_, trivial⟩
  simp (disch := decide) only [RegUpd.gpr_write_of_ne _ _ hs, Sample.gpr_write_pres hr]

theorem shr63_eq : ∀ n < 256, (BitVec.ofNat 64 n - 1) >>> 63 = if n = 0 then (1 : BitVec 64) else 0 := by
  decide +kernel

theorem shr63_of {v : BitVec 64} (h : v.toNat < 256) : (v - 1) >>> 63 = if v = 0 then (1 : BitVec 64) else 0 := by
  have hv := shr63_eq v.toNat h
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at hv
  rw [hv]
  by_cases e : v = 0
  · subst e; rfl
  · have e' : ¬ v.toNat = 0 := fun h' => e (BitVec.eq_of_toNat_eq (by rw [h']; rfl))
    simp only [e, e', ↓reduceIte]

theorem cmpPost_ok (s : State) :
    WP isa (.block [.subi .r12 .r12 1, .lsr .d .r12 .r12 63, .logic .and .r24 .r24 .r12]) s
      fun s' => s'.gpr .r24 = s.gpr .r24 &&& ((s.gpr .r12 - 1) >>> 63) ∧
        (∀ r ∈ preserved, r ≠ .r24 → s'.gpr r = s.gpr r) ∧ s'.mem = s.mem ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧
        s'.sp = s.sp := by
  prun []
  refine ⟨rfl, fun r hr hs => ?_, trivial⟩
  simp (disch := decide) only [RegUpd.gpr_write_of_ne _ _ hs, Sample.gpr_write_pres hr]

/-- `r24 ← r24 ∧ (the `n` bytes at `a` and `b` are equal)`. -/
theorem cmpAnd_okS {L : Lay} {Wb : List Nat} {STK : Nat} {s : State} (hs : Site L Wb STK s) {a b : Ptr} {n : Nat}
    (pa : PtrIn L a n) (pb : PtrIn L b n) (hn : 0 < n) (hn' : n < 2 ^ 31) :
    WP isa (cmpAnd a b n) s fun s' =>
      s'.gpr .r24 = s.gpr .r24 &&& flag (decide (bytesAt s.mem (lpa L a) n = bytesAt s.mem (lpa L b) n)) ∧
      (∀ r ∈ preserved, r ≠ .r24 → r ≠ .r26 → s'.gpr r = s.gpr r) ∧ s'.mem = s.mem ∧ s'.rd = s.rd ∧
      s'.wr = s.wr ∧ s'.sp = s.sp := by
  have cr : Covers [⟨lpa L a, n⟩, ⟨lpa L b, n⟩] (s.rd ++ s.wr) :=
    Covers.cons (hs.crE pa) (Covers.cons (hs.crE pb) Covers.nil)
  unfold cmpAnd
  refine WP.seq (WP.mono (cmpPre_ok pa.1 pb.1 hn' s) fun s₁ ⟨g3, g4, g26, g12, cs, m, rd, wr, sp⟩ => ?_)
  rw [hs.base (baseReg_of pa.1)] at g3
  rw [hs.base (baseReg_of pb.1)] at g4
  refine WP.seq (wp_loop_nz (CmpInv (lpa L a) (lpa L b) n s₁) (N := n) hn
      (fun k hk s h => cmp_step (by omega_using [hn']) (by rw [rd, wr]; exact cr) hk h) (fun s₂ h => ?_)
    ⟨by rw [g3]; simp [lpa, Lay.A], by rw [g4]; simp [lpa, Lay.A], by rw [g26, Nat.sub_zero], fun _ _ _ => rfl,
      rfl, rfl, rfl, rfl, by rw [g12]; decide,
      by rw [g12]; exact ⟨fun _ _ h => absurd h (Nat.not_lt_zero _), fun _ => rfl⟩⟩)
  refine WP.mono (cmpPost_ok s₂) fun s' ⟨r24, rs, m', rd', wr', sp'⟩ => ⟨?_, fun r hr h24 h26 => ?_,
    m'.trans (h.mem.trans m), rd'.trans (h.rd.trans rd), wr'.trans (h.wr.trans wr), sp'.trans (h.sp.trans sp)⟩
  · have e24 : s₂.gpr .r24 = s.gpr .r24 := (h.cs .r24 (by decide) (by decide)).trans (cs .r24 (by decide) (by decide))
    rw [r24, shr63_of h.lt, e24]
    congr 1
    have key : s₂.gpr .r12 = 0 ↔ bytesAt s.mem (lpa L a) n = bytesAt s.mem (lpa L b) n := by
      rw [h.eq, m]
      constructor
      · intro he
        exact Proof.MlKem.bytesAt_eq (Proof.MlKem.bytesAt_length _ _ _) fun t ht => by
          rw [he t ht, Proof.MlKem.bytesAt_getElem]
      · intro he t ht
        have := congrArg (fun L : List Byte => L[t]!) he
        simp only [Proof.MlKem.bytesAt_getElem! _ _ ht] at this
        exact this
    by_cases e : s₂.gpr .r12 = 0
    · simp only [e, decide_eq_true (key.mp e), ↓reduceIte, flag]
    · simp only [e, decide_eq_false (fun h' => e (key.mpr h')), ↓reduceIte, flag, Bool.false_eq_true]
  · rw [rs r hr h24]
    exact (h.cs r hr h26).trans (cs r hr h26)

/-! ## After the comparison -/

/-- At the end of `compute`: `r24` is the samplers' result `R` and whether
`c̃′ = c̃`. -/
abbrev KE (p : Params) (kf : KeyForm) (STK : Nat) (σ s : State) : Prop :=
  ∃ A' cc h R, VC p kf STK σ s ∧ hintOf p σ = some h ∧ h.length = p.k ∧ Gd p σ p.k 0 A' cc R ∧
    s.gpr .r24 = R &&& flag (decide (Spec.MlDsa.H (muOf σ ++ w1Enc p σ A' cc h) p.ctildeLen =
      Proof.MlDsa.Verify.vCt p (sgOf p σ)))

theorem cmp_ok {p : Params} (hF : VFacts p kf) {STK : Nat} {σ s : State} (h : KF p kf STK σ s) :
    WP isa (cmpAnd (sc oCT) (.r28, 0) p.ctildeLen) s (KE p kf STK σ) := by
  obtain ⟨A', cc, hh, R, hk5, hb⟩ := h
  have hk := hF.k
  have ek : 2 * ((p.k + 1) / 2) = p.k := by have := hF.k2; omega_using [this]
  have hct := hF.ct
  have pa : PtrIn (vlay p kf STK σ) (sc oCT) p.ctildeLen := by
    refine ⟨vptr_ok rfl (by decide), ?_⟩; rcases hct with e | e | e <;> vsep hF [e]
  have pb : PtrIn (vlay p kf STK σ) (.r28, 0) p.ctildeLen := by
    refine ⟨vptr_ok rfl (by decide), ?_⟩; have := hF.sig; have := hF.hint; vsep hF
  refine WP.mono (cmpAnd_okS hk5.vc.site pa pb (by omega_using [hct]) (by omega_using [hct]))
    fun s' ⟨r24, rs, m, rd, wr, sp⟩ => ⟨A', cc, hh, R, hk5.vc.congr rs m sp rd wr, hk5.hh, hk5.hint.1, ek ▸ hk5.gd, ?_⟩
  have e4 : bytesAt s.mem (lpa (vlay p kf STK σ) (.r28, 0)) p.ctildeLen = Proof.MlDsa.Verify.vCt p (sgOf p σ) := by
    have := sig_slice hk5.vc (o := 0) (l := p.ctildeLen) (by have := hF.sig; have := hF.hint; omega_arith)
    rw [List.drop_zero] at this
    exact this
  have e0 : bytesAt s.mem (lpa (vlay p kf STK σ) (sc oCT)) p.ctildeLen = _ := hb
  rw [r24, e0, e4, hk5.r24]

theorem cmp_taint {n : Nat} (hn : n = 32 ∨ n = 48 ∨ n = 64) : ∃ hc, (VG.PPC64LE.taint.check
    (Taint.ofRegs [.r28, .r29, .r30, .r31]) (cmpAnd (sc oCT) (.r28, 0) n) hc).isSome = true := by
  rcases hn with rfl | rfl | rfl <;> exact ⟨_, by taint_decide⟩

theorem cmp_piece {p : Params} (hF : VFacts p kf) {STK : Nat} :
    VPiece p kf STK (KF p kf STK) (KE p kf STK) (cmpAnd (sc oCT) (.r28, 0) p.ctildeLen) :=
  ⟨fun _ _ _ h => cmp_ok hF h, rel_of (vtaint4 (cmp_taint hF.ct).choose_spec)
    fun σ₁ _ _ _ _ _ pub ⟨_, _, _, _, h₁, _⟩ ⟨_, _, _, _, h₂, _⟩ => ⟨σ₁, vc_twoL pub h₁.vc h₂.vc⟩⟩

end VG.Proof.MlDsa.PPC64LE.Verify

end

/-! ### `MlDsa.PPC64LE.Verify.SampC`, which only this module used -/

section

/-!
# ML-DSA verification on PPC64LE: `c`, and the rows of `Â`

`c = SampleInBall(c̃)` to polynomial 15, its result ANDed into `r24` and `c`
masked with it (`ball_piece`), after the checks of the signature and `ρ`
(`samples_piece`); and two rows of `Â` at a time, sampled or copied
(`aRow_piece`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.PPC64LE.Verify

open VG VG.PPC64LE VG.Proof.MlKem.PPC64LE
open VG.Proof.MlDsa.PPC64LE.KeyGen (Site OkW ix tri lpa PtrIn Piece Two Rel2 rel_of relInv Callee BallOk
  ball_tr polyIs_keepW polyAt_keepW reduced_keepW bytes_keepW keepD andMask_ok masked_poly taint31)
open VG.Impl.MlDsa.PPC64LE.Verify
open VG.Impl.MlDsa (KeyForm verifyWords)
open VG.Impl.MlDsa.PPC64LE.KeyGen (and24 mask setB seqR sampled)
open VG.Impl.MlKem.PPC64LE (copy)
open VG.Spec.MlDsa (Params toRq normRq rejNTTPoly minBounds Outcome sampleInBall)
open VG.Proof.MlDsa (HintIs PolyIs polyAt coeffAt Reduced)
open VG.Proof.MlDsa.Verify (vZ vRho aSeed vCt)
open VG.Proof.MlDsa.KeyGen (ifp ifn)
open VG.Spec.Sha3 (bytesAt)

variable {kf : KeyForm}

/-! ## A kernel's rows -/

/-- The precondition of a kernel's verification: with no rows, its key is not of the form `.matrix`. -/
structure RPre (p : Params) (kf : KeyForm) (STK : Nat) (σ : State) : Prop where
  pre : VPre p kf STK σ
  rows : VRows p kf STK σ
  enc : σ.gpr .r15 = 0 → kf = .encoded

/-- Its public data: `verifyContract`'s, and the rows' pointer and length. -/
def rPub (p : Params) (σ₁ σ₂ : State) : Prop :=
  vPub p σ₁ σ₂ ∧ σ₁.gpr .r14 = σ₂.gpr .r14 ∧ σ₁.gpr .r15 = σ₂.gpr .r15

/-- The pieces of a kernel's verification. -/
abbrev RPiece (p : Params) (kf : KeyForm) (STK : Nat) := Piece (RPre p kf STK) (rPub p)

theorem VPiece.kernel {p : Params} {STK : Nat} {I J : State → State → Prop} {c : Prog isa}
    (h : VPiece p kf STK I J c) : RPiece p kf STK I J c :=
  ⟨fun σ s hp hs => h.ok σ s hp.pre hs, RelCT.mono h.tr (fun _ _ ⟨σ₁, σ₂, p₁, p₂, pub, i₁, i₂⟩ =>
    ⟨σ₁, σ₂, p₁.pre, p₂.pre, pub.1, i₁, i₂⟩) fun _ _ h => h⟩

/-- A branch on the rows' length, which the entry states fix. -/
theorem ite15 {p : Params} {STK : Nat} {I J : State → State → Prop} {t e : Prog isa}
    (h15 : ∀ σ s, RPre p kf STK σ → I σ s → s.gpr .r15 = σ.gpr .r15)
    (ht : RPiece p kf STK (fun σ s => I σ s ∧ σ.gpr .r15 ≠ 0) J t)
    (he : RPiece p kf STK (fun σ s => I σ s ∧ σ.gpr .r15 = 0) J e) :
    RPiece p kf STK I J (.ite (.nonzero .d .r15) t e) := by
  refine ⟨fun σ s hp hs => WP.ite _ (eval_nonzero s .r15) (fun hb => ht.ok σ s hp ⟨hs, ?_⟩)
    fun hb => he.ok σ s hp ⟨hs, ?_⟩, ?_⟩
  · rw [← h15 σ s hp hs]; simpa using hb
  · rw [← h15 σ s hp hs]; simpa using hb
  · refine RelCT.ite (fun x y ⟨σ₁, σ₂, p₁, p₂, pub, i₁, i₂⟩ => by
      rw [eval_nonzero, eval_nonzero, h15 _ _ p₁ i₁, h15 _ _ p₂ i₂, pub.2.2]) ?_ ?_
    · exact RelCT.mono ht.tr (fun x y ⟨⟨σ₁, σ₂, p₁, p₂, pub, i₁, i₂⟩, hb⟩ => ⟨σ₁, σ₂, p₁, p₂, pub, ⟨i₁, by
        rw [eval_nonzero, h15 _ _ p₁ i₁] at hb; simpa using hb⟩, ⟨i₂, by
        rw [eval_nonzero, h15 _ _ p₁ i₁] at hb; rw [← pub.2.2]; simpa using hb⟩⟩) fun _ _ h => h
    · exact RelCT.mono he.tr (fun x y ⟨⟨σ₁, σ₂, p₁, p₂, pub, i₁, i₂⟩, hb⟩ => ⟨σ₁, σ₂, p₁, p₂, pub, ⟨i₁, by
        rw [eval_nonzero, h15 _ _ p₁ i₁] at hb; simpa using hb⟩, ⟨i₂, by
        rw [eval_nonzero, h15 _ _ p₁ i₁] at hb; rw [← pub.2.2]; simpa using hb⟩⟩) fun _ _ h => h

section
variable {P : Prims} {S : Nat} (hP : VPrimsOk P S) {p : Params} (hF : VFacts p kf) {STK : Nat} (hS : S ≤ STK)
include hP hF hS

omit hP hS in
theorem ball_m {σ : State} :
    BallOk (vlay p kf STK σ) vWb (.r28, 0) p.ctildeLen p.τ pC (sc oSS) := by
  have hk := hF.k
  exact ⟨⟨vptr_ok rfl (by decide), by vsep hF⟩, ⟨vptr_ok rfl (by decide), by vsep hF⟩,
    ⟨vptr_ok rfl (by decide), by vsep hF⟩, show ix Reg.r31 ∈ vWb by decide,
    show ix Reg.r31 ∈ vWb by decide, by vsep hF, by vsep hF, by vsep hF, hF.ball.1,
    ⟨by rcases hF.ct with e | e | e <;> omega_using [e], by rcases hF.ct with e | e | e <;> omega_using [e], hF.ball.2⟩⟩

theorem vball_ok {σ s : State} (h : VS p kf STK σ s) :
    WP isa (sampled (ballAt P (.r28, 0) p.ctildeLen p.τ pC) pC) s (KX p kf STK 0 false 0 σ) := by
  have hk := hF.k; have hl := hF.l
  have hs := h.vb.vc.site
  have hL := hs.ok
  unfold sampled ballAt
  refine WP.seq (KeyGen.ball_ok hP.ball hs hS (ball_m hF) fun s₃ k₃ hred hout => ?_)
  have eb : bytesAt s.mem (lpa (vlay p kf STK σ) (.r28, 0)) p.ctildeLen = vCt p (sgOf p σ) := by
    have := sig_slice h.vb.vc (o := 0) (l := p.ctildeLen) (by have := hF.sig; have := hF.hint; omega_arith)
    rw [List.drop_zero] at this
    exact this
  rw [eb] at hout
  have hr01 := Proof.MlDsa.KeyGen.outcome_01 hout
  have kv₃ := h.vb.keep hF k₃ (by vsep hF [vcChk]) (by vsep hF) (fun i hi => by vsep hF)
  have rho₃ := (bytes_keepW hL k₃.frame (i := 0) (o := oSB) (l := 32) (by vsep hF) (by decide) (by decide)).trans h.rho
  refine WP.mono (andMask_ok kv₃.vc.site (a := pC) ⟨vptr_ok rfl (by decide), by vsep hF⟩
    (show ix Reg.r31 ∈ vWb by decide) hr01) fun s₄ ⟨s₅, r₅, k₄, r₄, co⟩ => ?_
  obtain ⟨pi, p1, _⟩ := masked_poly hred co
  have kv₄ := (kv₃.regs2 r₅).keep hF k₄ (by vsep hF [vcChk]) (by vsep hF) (fun i hi => by vsep hF)
  have rho₄ : bytesAt s₄.mem ((vlay p kf STK σ).A 0 oSB) 32 = vRho (pkOf p σ) := (bytes_keepW hL k₄.frame (i := 0) (o := oSB) (l := 32) (by vsep hF) (by decide) (by decide)).trans
    (by rw [r₅.mem]; exact rho₃)
  obtain ⟨hh, e, hi⟩ := kv₄.hint
  refine ⟨fun _ _ => Spec.MlDsa.zero, polyAt s₄.mem (lpa (vlay p kf STK σ) pC), hh, s₄.gpr .r24,
    ⟨kv₄.vc, e, hi, rho₄, fun _ _ _ _ _ hd => absurd hd (by omega),
      fun i hi => by rw [Proof.MlDsa.KeyGen.ifn (Nat.not_lt_zero i)]; exact kv₄.z i hi, pi, fun _ h => absurd h (Nat.not_lt_zero _)⟩,
    rfl, decide ((s₃.gpr .r3).setWidth 32 = 1), ?_, fun hq => ⟨fun _ _ _ hd => absurd hd (by omega), ?_⟩,
    fun hq => .inr ?_⟩
  · rw [r₄, k₃.cs .r24 (by decide), h.r24]; exact flag_and01 true hr01
  · rw [p1 (of_decide_eq_true hq)]
    rcases hout with ⟨_, b, hb⟩ | ⟨h0, _⟩
    · exact ⟨b.ball, hb⟩
    · rw [h0] at hq; exact absurd hq (by decide)
  · rcases hout with ⟨h1, _⟩ | ⟨_, hn⟩
    · exact absurd h1 (of_decide_eq_false hq)
    · exact Option.map_eq_none_iff.mp hn

omit hP hF hS in
theorem ballTail_taint : (VG.PPC64LE.taint.check (Taint.ofRegs [.r31]) (.seq (.block and24) (mask (pS 15)))
    (VG.Taint.hintOf VG.PPC64LE.taint (Taint.ofRegs [.r31]) (.seq (.block and24) (mask (sc 0))))).isSome = true :=
  vAndMask_taint 15 (by decide)

theorem ball_piece :
    VPiece p kf STK (VS p kf STK) (KX p kf STK 0 false 0) (sampled (ballAt P (.r28, 0) p.ctildeLen p.τ pC) pC) := by
  have hk := hF.k
  refine ⟨fun _ _ _ h => vball_ok hP hF hS h, ?_⟩
  unfold sampled ballAt
  refine RelCT.seq (R := VTwo p kf STK) ?_ (vtaint31 ballTail_taint)
  refine RelCT.mono (M := isa) (P := fun (x y : State) => ∃ σ, Two (vlay p kf STK σ) vWb STK x y ∧
    bytesAt x.mem (lpa (vlay p kf STK σ) (.r28, 0)) p.ctildeLen = bytesAt y.mem (lpa (vlay p kf STK σ) (.r28, 0)) p.ctildeLen)
    (RelCT.exists_ fun σ => ?_) (fun _ _ ⟨σ₁, _, _, _, pub, h₁, h₂⟩ => ?_) fun _ _ h => h
  · have ok := fun x (hs : Site (vlay p kf STK σ) vWb STK x) => KeyGen.ball_ok hP.ball hs hS
      (name := "vg_mldsa_sample_in_ball") (ball_m hF (σ := σ)) (Q := fun x' => ∃ rs, Kept rs x x') fun _ k _ _ => ⟨_, k⟩
    exact (VG.Proof.MlDsa.PPC64LE.KeyGen.RelCT.two (fun _ _ h => h.1)
      (ball_tr hP.ball hS (ball_m hF) fun x y h => ⟨h.1.1, h.1.2.1, h.1.2.2, h.2⟩)
      fun x hs => ok x hs).mono (fun _ _ h => h) fun x y h => ⟨σ, h⟩
  · refine ⟨σ₁, vc_twoL pub h₁.vb.vc h₂.vb.vc, ?_⟩
    show bytesAt _ ((vlay p kf STK σ₁).A 4 0) _ = bytesAt _ ((vlay p kf STK σ₁).A 4 0) _
    rw [sig_slice h₁.vb.vc (by have := hF.sig; have := hF.hint; omega_arith), pub.2.2.2.2.2.2.2, vlay_pub pub,
      sig_slice h₂.vb.vc (by have := hF.sig; have := hF.hint; omega_arith)]

/-! ## `ρ`, and `c` -/

omit hP hS in
theorem rho_piece :
    VPiece p kf STK (fun σ s => V2 p kf STK p.ℓ σ s ∧ flag (zOk p σ p.ℓ) ≠ 0) (VS p kf STK) (copy .r30 0 .r31 oSB 32) := by
  refine ⟨fun σ s _ ⟨h, hn⟩ => ?_, rel_of (vtaint4 (by taint_decide)) fun σ₁ _ _ _ _ _ pub h₁ h₂ =>
    ⟨σ₁, vc_twoL pub h₁.1.vc h₂.1.vc⟩⟩
  have hz : zOk p σ p.ℓ = true := flag_ne.mp hn
  exact rho_ok hF ⟨h.vc, h.hint, h.z, hz⟩ (by rw [h.r24, hz]; rfl)

theorem samples_piece :
    VPiece p kf STK (fun σ s => V2 p kf STK p.ℓ σ s ∧ flag (zOk p σ p.ℓ) ≠ 0) (KX p kf STK 0 false 0) (samples P p) :=
  (rho_piece hF).seq (ball_piece hP hF hS)

end

/-! ## The entries of `Â` -/

/-- `A` with the entry `(r, c)` `v`. -/
def setE (A : Nat → Nat → Spec.MlDsa.Poly) (r c : Nat) (v : Spec.MlDsa.Poly) (r' s' : Nat) : Spec.MlDsa.Poly :=
  if r' = r ∧ s' = c then v else A r' s'

theorem setE_eq (A : Nat → Nat → Spec.MlDsa.Poly) (r c : Nat) (v : Spec.MlDsa.Poly) : setE A r c v r c = v :=
  ifp ⟨rfl, rfl⟩ _ _

theorem setE_ne {A : Nat → Nat → Spec.MlDsa.Poly} {r c : Nat} {v : Spec.MlDsa.Poly} {r' s' : Nat}
    (h : ¬ (r' = r ∧ s' = c)) : setE A r c v r' s' = A r' s' := ifn h _ _

/-- `A` with the row `r` of `B`. -/
def setR (A B : Nat → Nat → Spec.MlDsa.Poly) (r r' s' : Nat) : Spec.MlDsa.Poly := if r' = r then B r' s' else A r' s'

theorem setR_eq (A B : Nat → Nat → Spec.MlDsa.Poly) (r s' : Nat) : setR A B r r s' = B r s' := ifp rfl _ _

theorem setR_ne {A B : Nat → Nat → Spec.MlDsa.Poly} {r r' s' : Nat} (h : r' ≠ r) : setR A B r r' s' = A r' s' :=
  ifn h _ _

/-- Two entries sampled: their results ANDed into `r24`. -/
theorem Gd.step2 {p : Params} {σ : State} {r0 c0 r1 c1 ra ca : Nat} {A' B : Nat → Nat → Spec.MlDsa.Poly}
    {cc : Spec.MlDsa.Poly} {R x y : BitVec 64} (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1) (hc0 : c0 < p.ℓ)
    (hc1 : c1 < p.ℓ)
    (hiff : ∀ r' s', s' < p.ℓ → (Dn ra ca r' s' ↔ Dn r0 c0 r' s' ∨ (r' = r0 ∧ s' = c0) ∨ (r' = r1 ∧ s' = c1)))
    (h : Gd p σ r0 c0 A' cc R) (e : ∀ r' s', Dn r0 c0 r' s' → B r' s' = A' r' s')
    (h0 : x = 1 → ∃ b : Nat, rejNTTPoly b (aSeed (pkOf p σ) r0 c0) = some (B r0 c0))
    (h0' : x ≠ 1 → rejNTTPoly minBounds.rejNTT (aSeed (pkOf p σ) r0 c0) = none)
    (h1 : y = 1 → ∃ b : Nat, rejNTTPoly b (aSeed (pkOf p σ) r1 c1) = some (B r1 c1))
    (h1' : y ≠ 1 → rejNTTPoly minBounds.rejNTT (aSeed (pkOf p σ) r1 c1) = none) :
    Gd p σ ra ca B cc (R &&& x &&& y) := by
  obtain ⟨q, hq, hok, hbad⟩ := h
  refine ⟨q && decide (x = 1) && decide (y = 1), by rw [hq, flag_and2 q hx hy], fun hq' => ?_, fun hq' => ?_⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hq'
    obtain ⟨⟨hq1, h3⟩, h4⟩ := hq'
    refine ⟨fun r' s' hs' hd => ?_, (hok hq1).2⟩
    rcases (hiff r' s' hs').mp hd with hd | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [e r' s' hd]; exact (hok hq1).1 r' s' hs' hd
    · exact h0 h3
    · exact h1 h4
  · simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not] at hq'
    rcases hq' with (hq' | hq') | hq'
    · exact (hbad hq').imp_left fun ⟨r', s', hs', hd, hn⟩ => ⟨r', s', hs', (hiff r' s' hs').mpr (.inl hd), hn⟩
    · exact .inl ⟨r0, c0, hc0, (hiff r0 c0 hc0).mpr (.inr (.inl ⟨rfl, rfl⟩)), h0' hq'⟩
    · exact .inl ⟨r1, c1, hc1, (hiff r1 c1 hc1).mpr (.inr (.inr ⟨rfl, rfl⟩)), h1' hq'⟩

section
variable {p : Params} (hF : VFacts p kf) {STK : Nat}
include hF

/-- The entries `(r₀, c₀)` and `(r₁, c₁)`, the next two, of the rows `nr` and `nr + 1`. -/
theorem pairC_ok (he : kf = .encoded) {nr r0 c0 r1 c1 ra ca : Nat} (hr1 : r1 < p.k) (hc0 : c0 < p.ℓ) (hc1 : c1 < p.ℓ) (hev : nr % 2 = 0)
    (hn0 : nr ≤ r0) (hn1 : r1 ≤ nr + 1) (h01 : r0 < r1 ∨ r0 = r1 ∧ c0 < c1)
    (hiff : ∀ r' s', s' < p.ℓ → (Dn ra ca r' s' ↔ Dn r0 c0 r' s' ∨ (r' = r0 ∧ s' = c0) ∨ (r' = r1 ∧ s' = c1)))
    {σ s : State} (h : KA p kf STK p.ℓ true nr r0 c0 σ s) :
    WP isa (pairC r0 c0 r1 c1) s (KA p kf STK p.ℓ true nr ra ca σ) := by
  obtain ⟨A', cc, hh, R, h⟩ := h
  obtain hk := hF.k; have hl := hF.l
  have hr0 : r0 < p.k := by omega_arith
  have hnr : nr ≤ p.k := by omega_arith
  have h01' : 8 * (r0 % 2) + c0 < 8 * (r1 % 2) + c1 := by omega_arith
  have hs := h.vc.site
  have hL := hs.ok
  have pa0 : PtrIn (vlay p kf STK σ) (pA r0 c0) 1024 := ⟨vptr_ok rfl (by unfold oP; omega_arith), by vsep hF⟩
  have pa1 : PtrIn (vlay p kf STK σ) (pA r1 c1) 1024 := ⟨vptr_ok rfl (by unfold oP; omega_arith), by vsep hF⟩
  -- the call
  refine WP.seq (KeyGen.r2_ok hs (r2V_m hF he hr0 hc0 hr1 hc1 h01') fun s₃ k₃ st₀ st₁ => ?_)
  have e0 : KeyGen.seedOf s.mem (lpa (vlay p kf STK σ) (sc oSB)) c0 r0 = aSeed (pkOf p σ) r0 c0 := by
    show bytesAt s.mem ((vlay p kf STK σ).A 0 oSB) 32 ++ _ = _
    rw [h.rho]; exact (Proof.MlDsa.KeyGen.seedA_eq _ _ _).symm
  have e1 : KeyGen.seedOf s.mem (lpa (vlay p kf STK σ) (sc oSB)) c1 r1 = aSeed (pkOf p σ) r1 c1 := by
    show bytesAt s.mem ((vlay p kf STK σ).A 0 oSB) 32 ++ _ = _
    rw [h.rho]; exact (Proof.MlDsa.KeyGen.seedA_eq _ _ _).symm
  rw [e0] at st₀
  rw [e1] at st₁
  obtain ⟨-, red₀, w₀⟩ := st₀.outcome
  obtain ⟨-, red₁, w₁⟩ := st₁.outcome
  have kv₃ := h.toKM.keep hF k₃ (by k5chks hF hnr)
  have hs₃ := kv₃.vc.site
  -- the results
  refine WP.seq (WP.mono (KeyGen.and2_ok s₃) fun s₄ ⟨e24, e3, r₄⟩ => ?_)
  have hs₄ := hs₃.regs2 r₄
  have g4 : s₄.gpr .r4 = s₃.gpr .r4 := r₄.gpr _ (by decide) (by decide)
  -- the masks: `(r₁, c₁)` by `r4`, then `(r₀, c₀)` by `r3`
  refine WP.seq (WP.mono (KeyGen.maskR_ok hs₄ (res := .r4) (by decide) pa1 (show ix Reg.r31 ∈ vWb by decide)
    (by rw [g4]; exact st₁.r01)) fun s₅ ⟨k₅, e5, co₁⟩ => ?_)
  refine WP.mono (KeyGen.maskR_ok (hs₄.kept k₅) (res := .r3) (by decide) pa0 (show ix Reg.r31 ∈ vWb by decide)
    (by rw [e5, e3]; exact st₀.r01)) fun s₆ ⟨k₆, _, co₀⟩ => ?_
  have co₁' : ∀ t < 256, coeffAt s₅.mem (aA p kf STK σ r1 c1) t =
      if s₄.gpr .r4 = 1 then coeffAt s₄.mem (aA p kf STK σ r1 c1) t else 0 := co₁
  have co₀' : ∀ t < 256, coeffAt s₆.mem (aA p kf STK σ r0 c0) t =
      if s₅.gpr .r3 = 1 then coeffAt s₅.mem (aA p kf STK σ r0 c0) t else 0 := co₀
  obtain ⟨pi₁, p1₁, _⟩ := masked_poly (m := s₄.mem) (m' := s₅.mem) (q := aA p kf STK σ r1 c1)
    (r := (s₃.gpr .r4).setWidth 32) (fun e => by rw [r₄.mem]; exact red₁ e) fun t ht => by
      rw [co₁' t ht, g4]
      by_cases e : s₃.gpr .r4 = 1
      · rw [ifp e, ifp (w₁.mp e)]
      · rw [ifn e, ifn (fun e' => e (w₁.mpr e'))]
  obtain ⟨pi₀, p1₀, _⟩ := masked_poly (m := s₅.mem) (m' := s₆.mem) (q := aA p kf STK σ r0 c0)
    (r := (s₃.gpr .r3).setWidth 32)
    (fun e => reduced_keepW hL k₅.frame (i := 0) (o := oP (21 + 8 * (r0 % 2) + c0)) (by vsep hF) (by decide) rfl
      (by rw [r₄.mem]; exact red₀ e)) fun t ht => by
      rw [co₀' t ht, e5, e3]
      by_cases e : s₃.gpr .r3 = 1
      · rw [ifp e, ifp (w₀.mp e)]
      · rw [ifn e, ifn (fun e' => e (w₀.mpr e'))]
  have q₀ : polyAt s₅.mem (aA p kf STK σ r0 c0) = polyAt s₃.mem (aA p kf STK σ r0 c0) := by
    rw [polyAt_keepW hL k₅.frame (i := 0) (o := oP (21 + 8 * (r0 % 2) + c0)) (by vsep hF) (by decide) rfl, r₄.mem]
  have q₁ : polyAt s₆.mem (aA p kf STK σ r1 c1) = polyAt s₅.mem (aA p kf STK σ r1 c1) :=
    polyAt_keepW hL k₆.frame (i := 0) (o := oP (21 + 8 * (r1 % 2) + c1)) (by vsep hF) (by decide) rfl
  have h24 : s₆.gpr .r24 = R &&& s₃.gpr .r3 &&& s₃.gpr .r4 := by
    rw [k₆.cs .r24 (by decide), k₅.cs .r24 (by decide), e24, k₃.cs .r24 (by decide), h.r24]
  have kv₆ := ((kv₃.regs2 r₄).keep hF k₅ (by k5chks hF hnr)).keep hF k₆ (by k5chks hF hnr)
  have hne : ¬ (r0 = r1 ∧ c0 = c1) := by omega_arith
  refine ⟨setE (setE A' r0 c0 (polyAt s₆.mem (aA p kf STK σ r0 c0))) r1 c1 (polyAt s₆.mem (aA p kf STK σ r1 c1)), cc, hh, _,
    kv₆.entries (fun r' hr' s' => (setE_ne (by omega_arith)).trans (setE_ne (by omega_arith)))
      (fun _ r' s' hs' hr' hd => ?_), h24,
    Gd.step2 st₀.r01 st₁.r01 hc0 hc1 hiff h.gd
      (fun r' s' hd => (setE_ne (by omega)).trans (setE_ne (by omega))) (fun h3 => ?_)
      (fun h3 => st₀.bad (st₀.r01.resolve_right h3)) (fun h4 => ?_) fun h4 => st₁.bad (st₁.r01.resolve_right h4)⟩
  · rcases (hiff r' s' hs').mp hd with hd | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [setE_ne (by omega), setE_ne (by omega)]; exact kv₆.a he r' s' hs' hr' hd
    · rw [setE_ne hne, setE_eq]; exact pi₀
    · rw [setE_eq]
      exact ⟨reduced_keepW hL k₆.frame (i := 0) (o := oP (21 + 8 * (r' % 2) + s')) (by vsep hF) (by decide) rfl pi₁.1,
        rfl⟩
  · rw [setE_ne hne, setE_eq, p1₀ (w₀.mp h3), q₀]; exact st₀.some h3
  · rw [setE_eq, q₁, p1₁ (w₁.mp h4), r₄.mem]; exact st₁.some h4

theorem pairC_piece (he : kf = .encoded) {nr r0 c0 r1 c1 ra ca : Nat} (hr1 : r1 < p.k) (hc0 : c0 < p.ℓ) (hc1 : c1 < p.ℓ) (hev : nr % 2 = 0)
    (hn0 : nr ≤ r0) (hn1 : r1 ≤ nr + 1) (h01 : r0 < r1 ∨ r0 = r1 ∧ c0 < c1)
    (hiff : ∀ r' s', s' < p.ℓ → (Dn ra ca r' s' ↔ Dn r0 c0 r' s' ∨ (r' = r0 ∧ s' = c0) ∨ (r' = r1 ∧ s' = c1))) :
    VPiece p kf STK (KA p kf STK p.ℓ true nr r0 c0) (KA p kf STK p.ℓ true nr ra ca) (pairC r0 c0 r1 c1) :=
  have hl := hF.l
  ⟨fun _ _ _ h => pairC_ok hF he hr1 hc0 hc1 hev hn0 hn1 h01 hiff h,
    rel_of (Q := fun x y => ∃ σ, Two (vlay p kf STK σ) vWb STK x y ∧
      bytesAt x.mem ((vlay p kf STK σ).A 0 oSB) 32 = bytesAt y.mem ((vlay p kf STK σ).A 0 oSB) 32)
      (RelCT.exists_ fun σ => pairC_two hF he (by omega_arith) hc0 hr1 hc1 (by omega_arith) σ)
      fun σ₁ _ _ _ _ _ pub ⟨_, _, _, _, h₁⟩ ⟨_, _, _, _, h₂⟩ =>
        ⟨σ₁, vc_twoL pub h₁.vc h₂.vc, by rw [h₁.rho, vlay_pub pub, h₂.rho, pub.2.2.2.2.2.1]⟩⟩

theorem aPair_piece (he : kf = .encoded) {r i : Nat} (hev : r % 2 = 0) (hr : r + 1 < p.k) (h1 : p.ℓ * r ≤ 2 * i)
    (h2 : 2 * i + 1 < p.ℓ * (r + 2)) :
    VPiece p kf STK (KA p kf STK p.ℓ true r (2 * i / p.ℓ) (2 * i % p.ℓ))
      (KA p kf STK p.ℓ true r (2 * (i + 1) / p.ℓ) (2 * (i + 1) % p.ℓ)) (aPair p i) := by
  have hl := hF.l
  have hl0 : 0 < p.ℓ := by omega_using [hl]
  have b0 : r ≤ 2 * i / p.ℓ := (Nat.le_div_iff_mul_le hl0).mpr (by rw [Nat.mul_comm]; exact h1)
  have b1 : (2 * i + 1) / p.ℓ < r + 2 := Nat.div_lt_of_lt_mul h2
  rw [show 2 * (i + 1) = 2 * i + 2 by omega_using []]
  have d01 : Dn ((2 * i + 1) / p.ℓ) ((2 * i + 1) % p.ℓ) (2 * i / p.ℓ) (2 * i % p.ℓ) :=
    (dn_flat hl0 (Nat.mod_lt _ hl0)).mpr (by have := Nat.div_add_mod (2 * i) p.ℓ; omega_using [this])
  exact pairC_piece hF he (by omega_using [b1, hr]) (Nat.mod_lt _ hl0) (Nat.mod_lt _ hl0) hev b0 (by omega_using [b1]) d01
    fun r' s' hs' => dn_two hl0 hs'

/-! ## The rows of a matrix key -/

/-- The polynomials of the rows are within `64` of them. -/
theorem rows_size : 1024 * (p.k * (p.ℓ + 1)) ≤ 1024 * 64 := by
  have hk := hF.k; have hkl := hF.kl
  rw [Nat.mul_add, Nat.mul_one]; omega_using [hkl, hk]

/-- `KA` between rows, for a kernel with or without rows in the key: with them, no row of `Â`
is in `scratch`. -/
abbrev KY (p : Params) (kf : KeyForm) (STK : Nat) (nr : Nat) (σ s : State) : Prop :=
  KA p kf STK p.ℓ true nr (if σ.gpr .r15 = 0 then 2 * ((nr + 1) / 2) else nr) 0 σ s

/-- The rows `r` and `r + 1` of `Â`, sampled if `r` is even. -/
theorem samp_piece (he : kf = .encoded) {r : Nat} (hr : r < p.k) :
    VPiece p kf STK (KX p kf STK p.ℓ true r) (KA p kf STK p.ℓ true r (2 * (r / 2) + 2) 0)
      (if r % 2 = 0 then seqR (aPair p) (p.ℓ * (r / 2)) p.ℓ else .block []) := by
  have hk2 := hF.k2; have hl := hF.l
  have hl0 : 0 < p.ℓ := by omega_using [hl]
  by_cases hev : r % 2 = 0
  · obtain ⟨m, rfl⟩ : ∃ m, r = 2 * m := ⟨r / 2, by omega_using [hev]⟩
    rw [ifp hev, show 2 * m / 2 = m by omega_using []]
    have hr' : 2 * m + 1 < p.k := by omega_using [hk2, hr]
    have es : 2 * ((2 * m + 1) / 2) = 2 * m := by omega_using []
    have hx : ∀ {σ s}, KX p kf STK p.ℓ true (2 * m) σ s → KA p kf STK p.ℓ true (2 * m) (2 * m) 0 σ s := fun {σ s} h => by
      unfold KX at h; rwa [es] at h
    refine Piece.mono
        (Piece.seqR (I := fun i => KA p kf STK p.ℓ true (2 * m) (2 * i / p.ℓ) (2 * i % p.ℓ)) p.ℓ (p.ℓ * m)
          fun i h1 h2 => aPair_piece hF he hev hr' ?_ ?_) (fun σ s _ h => ?_) fun σ s _ h => ?_
    · rw [Nat.mul_left_comm]; omega_using [h1]
    · rw [Nat.mul_add, Nat.mul_left_comm]; omega_using [h2]
    · rw [Nat.mul_left_comm 2, Nat.mul_div_cancel_left _ hl0, Nat.mul_mod_right]; exact hx h
    · rwa [show 2 * (p.ℓ * m + p.ℓ) = p.ℓ * (2 * m + 2) by
        rw [Nat.mul_add, Nat.mul_add, Nat.mul_left_comm, Nat.mul_comm 2 p.ℓ], Nat.mul_div_cancel_left _ hl0,
        Nat.mul_mod_right] at h
  · rw [ifn hev]
    exact ⟨fun σ s _ h => WP.block_nil
      ((show 2 * ((r + 1) / 2) = 2 * (r / 2) + 2 by omega_using [hev]) ▸ h),
      vrel31 (fun _ _ ⟨_, _, _, _, h⟩ => h.vc) (by taint_decide)⟩

end

end VG.Proof.MlDsa.PPC64LE.Verify

end

end

/-! ### `MlDsa.PPC64LE.Verify.Row`, which only this module used -/

section

/-!
# ML-DSA verification on PPC64LE: a row of `w′₁`

As on 32-bit ARM (`Proof/MlDsa/Arm/Verify/Row.lean`): row `r` of
`w′ = NTT⁻¹(Â ẑ - ĉ t̂₁)`, then `w′₁ = UseHint(h[r], w′)`, packed to `B`
(`row_piece`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.PPC64LE.Verify

open VG VG.PPC64LE VG.Proof.MlKem.PPC64LE
open VG.Proof.MlDsa.PPC64LE.KeyGen (Site OkW ix tri lpa PtrIn Piece Two Rel2 rel_of relInv Callee ip_ok ip_tr
  mul_ok mul_tr mulAdd_ok mulAdd_tr sub_ok sub_tr MulOk AddOk IpOk T1Ok t1_ok t1_tr UhOk uh_ok uh_tr SbpOk sbp_ok
  sbp_tr polyIs_keepW polyAt_keepW reduced_keepW bytes_keepW keepD reg disjW)
open VG.PPC64LE.RegUpd (gpr_write_self gpr_write_of_ne)
open VG.Proof.MlDsa.PPC64LE.KeyGen (write_write)
open VG.Impl.MlDsa.PPC64LE.Verify
open VG.Impl.MlDsa (KeyForm verifyWords)
open VG.Impl.Sha3.PPC64LE.Stream (mov)
open VG.Impl.MlDsa.PPC64LE.KeyGen (seqR Ptr Arg.instrs)
open VG.Spec.MlDsa (Params toRq ntt nttInv multiplyNTT sub simpleBitPack useHint ofInt simpleBitUnpack t1Max d n q)
open VG.Proof.MlDsa (HintIs PolyIs NatPolyIs polyAt natPolyAt coeffAt Reduced)
open VG.Proof.MlDsa.Verify (vZ zHat w1Row wRow dotAcc t1Hat vT1)
open VG.Proof.MlDsa.KeyGen (ifp ifn)
open VG.Spec.Sha3 (bytesAt)

variable {kf : KeyForm}

/-! ## Runs that may access less memory -/

/-- A part that runs where only `rd` and `wr` may be accessed runs the same where more may be. -/
theorem wp_narrow {c : Prog isa} {s : State} {rd wr : List Region} {Q : State → Prop}
    (h : WP isa c (s.withRegions rd wr) Q) (hc : Covers (rd ++ wr) (s.rd ++ s.wr)) (hw : Covers wr s.wr) :
    WP isa c s fun s' => Q (s'.withRegions rd wr) ∧ s'.rd = s.rd ∧ s'.wr = s.wr := by
  obtain ⟨t, u, e, q⟩ := h
  have e' := VG.PPC64LE.Exec.widen e (rd := s.rd) (wr := s.wr) hc hw
  rw [State.withRegions_withRegions, State.withRegions_self] at e'
  obtain ⟨h1, h2, -⟩ := VG.PPC64LE.Exec.rdwr e
  refine ⟨t, _, e', ?_, rfl, rfl⟩
  rw [State.withRegions_withRegions]
  have : u.withRegions rd wr = u := by
    rw [show rd = u.rd from h1.symm, show wr = u.wr from h2.symm, State.withRegions_self]
  rwa [this]

theorem rel_pre {φ : Prop} {c : Prog isa} {P Q : State → State → Prop} (h : φ → RelCT isa P c Q) :
    RelCT isa (fun x y => φ ∧ P x y) c Q := fun _ _ _ _ _ _ ⟨hφ, p⟩ => h hφ _ _ _ _ _ _ p

/-- Two runs that leak the same where only some regions may be accessed, leak the same where more may be. -/
theorem tr_narrow {c : Prog isa} {P Q : State → State → Prop} (h : RelCT isa Q c fun _ _ => True)
    (hP : ∀ x y, P x y → ∃ rd wr rd' wr', (Covers (rd ++ wr) (x.rd ++ x.wr) ∧ Covers wr x.wr) ∧
      (Covers (rd' ++ wr') (y.rd ++ y.wr) ∧ Covers wr' y.wr) ∧ Q (x.withRegions rd wr) (y.withRegions rd' wr') ∧
      WP isa c (x.withRegions rd wr) (fun _ => True) ∧ WP isa c (y.withRegions rd' wr') fun _ => True) :
    RelCT isa P c fun _ _ => True := by
  intro x y t₁ t₂ x' y' p e₁ e₂
  obtain ⟨rd, wr, rd', wr', ⟨c₁, w₁⟩, ⟨c₂, w₂⟩, q, ⟨_, _, f₁, -⟩, ⟨_, _, f₂, -⟩⟩ := hP x y p
  obtain ⟨ht, -⟩ := h _ _ _ _ _ _ q f₁ f₂
  have g₁ := VG.PPC64LE.Exec.widen f₁ (rd := x.rd) (wr := x.wr) c₁ w₁
  have g₂ := VG.PPC64LE.Exec.widen f₂ (rd := y.rd) (wr := y.wr) c₂ w₂
  rw [State.withRegions_withRegions, State.withRegions_self] at g₁ g₂
  exact ⟨by rw [(Exec.det e₁ g₁).1, (Exec.det e₂ g₂).1, ht], trivial⟩

/-! ## The row in use

Row `r` of `t̂₁` and `Â` is where `r30` points while the row is used: in the
key, or in `scratch`, after all that the rest of the row writes. In both
cases it is a buffer of its own (`rlay`) beside the first `oP 19` bytes of
`scratch`, so the products are proven once. -/

section
variable (p : Params) (σ : State) (r : Nat)

/-- The length of a row. -/
abbrev rLen : Nat := 1024 * (p.ℓ + 1)

/-- Where row `r` is. -/
def rX : Addr :=
  if σ.gpr .r15 = 0 then vScr σ + BitVec.ofNat 64 (oP (20 + 8 * (r % 2)))
  else σ.gpr .r14 + BitVec.ofNat 64 (1024 * ((p.ℓ + 1) * r))

/-- The part of `scratch` below a sampled row, the stack, the row, `mu` and `sig`. -/
def rlay (STK : Nat) : Lay :=
  ⟨fun i => [vScr σ, σ.sp - BitVec.ofNat 64 STK, rX p σ r, vMu σ, vSg σ].getD i 0,
    [oP 19, STK, rLen p, 64, p.sigLen]⟩

theorem rlay_sizes (STK : Nat) : (rlay p σ r STK).sizes = [oP 19, STK, rLen p, 64, p.sigLen] := rfl

/-- What a row's products read, but for `scratch`. -/
abbrev rRd : List Region := [reg (rX p σ r) (rLen p), reg (vMu σ) 64, reg (vSg σ) p.sigLen]

/-- What they write. -/
abbrev rWr : List Region := [reg (vScr σ) (oP 19)]

/-- `s`, where only the buffers of `rlay` may be accessed. -/
abbrev rview (s : State) : State := s.withRegions (rRd p σ r) (rWr σ)

/-- `s` with `pk` in `r30` again. -/
abbrev back (s : State) : State := s.write .r30 (vPk σ)

end

theorem rlay_pub {p : Params} {STK r : Nat} {σ₁ σ₂ : State} (h : rPub p σ₁ σ₂) :
    rlay p σ₁ r STK = rlay p σ₂ r STK := by
  obtain ⟨⟨e0, -, e2, e3, e4, -⟩, e5, e6⟩ := h
  simp only [rlay, rX, vMu, vSg, vScr] at *
  rw [e0, e2, e3, e4, e5, e6]

section
variable {p : Params} (hF : VFacts p kf) {STK : Nat} {σ : State} (hp : RPre p kf STK σ) {r : Nat} (hr : r < p.k)
include hF hp hr

/-- A row is within the rows of the key, or in `scratch` from `oP 20`. -/
theorem rX_sub : (∃ o, oP 19 ≤ o ∧ o + rLen p ≤ scrLen p kf ∧ rX p σ r = vScr σ + BitVec.ofNat 64 o) ∨
    ∃ o, o + rLen p ≤ (σ.gpr .r15).toNat ∧ rX p σ r = σ.gpr .r14 + BitVec.ofNat 64 o := by
  by_cases h0 : σ.gpr .r15 = 0
  · refine .inl ⟨oP (20 + 8 * (r % 2)), by simp only [oP]; omega_using [], ?_, ifp h0 _ _⟩
    have := hF.scrE (hp.enc h0); simp only [oP, rLen]; omega_using [this]
  · refine .inr ⟨1024 * ((p.ℓ + 1) * r), ?_, ifn h0 _ _⟩
    rw [(hp.rows.rows.resolve_left h0).1]
    have := Proof.MlDsa.row_le (p := p) hr (i := 0) (n := p.ℓ + 1) (by omega_using [])
    simpa only [Nat.add_zero] using this

theorem rX_fit : (rX p σ r).toNat + rLen p ≤ 2 ^ 64 := by
  have h1 := hp.pre.f_c; have h2 := hp.rows.f
  rcases rX_sub hF hp hr with ⟨o, -, ho, e⟩ | ⟨o, ho, e⟩ <;>
    rw [e, BitVec.toNat_add, BitVec.toNat_ofNat] <;> omega_using [ho, h1, h2]

omit hp hr in
theorem scr_sub : Region.Sub (reg (vScr σ) (oP 19)) (reg (vScr σ) (scrLen p kf)) := by
  have := hF.scr
  have h := Offset.sub_base (vScr σ) (d := 0) (n := oP 19) (k := scrLen p kf) (by simp only [oP]; omega_using [this])
  rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h

/-- What is apart from `scratch` and the rows is apart from the row in use. -/
theorem rX_dis {R : Region} (h1 : R.Disjoint (reg (vScr σ) (scrLen p kf)))
    (h2 : R.Disjoint (reg (σ.gpr .r14) (σ.gpr .r15).toNat)) : R.Disjoint (reg (rX p σ r) (rLen p)) := by
  rcases rX_sub hF hp hr with ⟨o, -, ho, e⟩ | ⟨o, ho, e⟩ <;> rw [e]
  · exact h1.sub_right (Offset.sub_base _ ho)
  · exact h2.sub_right (Offset.sub_base _ ho)

theorem rX_scr : (reg (vScr σ) (oP 19)).Disjoint (reg (rX p σ r) (rLen p)) := by
  rcases rX_sub hF hp hr with ⟨o, h19, ho, e⟩ | ⟨o, ho, e⟩ <;> rw [e]
  · exact (Offset.disjoint_base _ h19 (by have := hp.pre.f_c; omega_using [this, ho])).symm
  · exact (hp.rows.d_c.symm.sub_left (scr_sub hF)).sub_right (Offset.sub_base _ ho)

theorem rX_stk : (below σ.sp STK).Disjoint (reg (rX p σ r) (rLen p)) :=
  rX_dis hF hp hr hp.pre.b_c hp.rows.b.symm

theorem rcov {s : State} (hrd : s.rd = σ.rd) (hwr : s.wr = σ.wr) :
    Covers (rRd p σ r ++ rWr σ) (s.rd ++ s.wr) ∧ Covers (rWr σ) s.wr := by
  have h19 : oP 19 ≤ scrLen p kf := by have := hF.scr; simp only [oP]; omega_using [this]
  have hw : Covers (rWr σ) s.wr := by
    rw [hwr, hp.pre.wr]
    exact Covers.of_sub fun x hx => by
      rw [List.mem_singleton] at hx; subst hx
      exact ⟨_, List.mem_singleton_self _, 0, by simp, by simpa using h19⟩
  refine ⟨Covers.append_left ?_ hw.right, hw⟩
  obtain ⟨X, hX⟩ := hp.pre.rd
  rw [hrd, hwr, hp.pre.wr]
  refine Covers.of_sub fun x hx => ?_
  simp only [rRd, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · rcases rX_sub hF hp hr with ⟨o, h19, ho, e⟩ | ⟨o, ho, e⟩
    · exact ⟨reg (vScr σ) (scrLen p kf), by simp, o, e, ho⟩
    · exact ⟨_, List.mem_append_left _ hp.rows.rd, o, e, ho⟩
  · exact ⟨reg (vMu σ) 64, by rw [hX]; simp, 0, by simp, by simp⟩
  · exact ⟨reg (vSg σ) p.sigLen, by rw [hX]; simp, 0, by simp, by simp⟩

theorem rlay_ok : OkW (rlay p σ r STK) vWb := by
  have es : (⟨σ.sp - BitVec.ofNat 64 STK, STK⟩ : Region) = below σ.sp STK := rfl
  have hs := scr_sub hF (σ := σ)
  have h19 : oP 19 ≤ scrLen p kf := by have := hF.scr; simp only [oP]; omega_using [this]
  refine ⟨fun i hi => ?_, fun i hi j hj hij hw => ?_⟩
  · simp only [rlay, List.length_cons, List.length_nil] at hi
    rcases (by omega_using [hi] : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl
    · show (vScr σ).toNat + oP 19 ≤ 2 ^ 64
      have := hp.pre.f_c; omega_using [this, h19]
    · show (σ.sp - BitVec.ofNat 64 STK).toNat + STK ≤ 2 ^ 64
      have := hp.pre.stk; have := σ.sp.isLt; bv_omega
    · exact rX_fit hF hp hr
    · exact hp.pre.f_m
    · exact hp.pre.f_s
  · simp only [rlay, List.length_cons, List.length_nil] at hi hj
    simp only [vWb, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases (by omega_using [hi] : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl <;>
    rcases (by omega_using [hj] : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with rfl | rfl | rfl | rfl | rfl <;>
    simp only [Lay.buf, rlay, Lay.size, List.getD_cons_zero, List.getD_cons_succ] <;>
    first | omega | skip
    · rw [es]; exact (hp.pre.b_c.sub_right hs).symm
    · exact rX_scr hF hp hr
    · exact (hp.pre.d_mc.sub_right hs).symm
    · exact (hp.pre.d_sc.sub_right hs).symm
    · rw [es]; exact hp.pre.b_c.sub_right hs
    · rw [es]; exact rX_stk hF hp hr
    · rw [es]; exact hp.pre.b_m
    · rw [es]; exact hp.pre.b_s
    · exact (rX_scr hF hp hr).symm
    · rw [es]; exact (rX_stk hF hp hr).symm
    · exact hp.pre.d_mc.sub_right hs
    · rw [es]; exact hp.pre.b_m.symm
    · exact hp.pre.d_sc.sub_right hs
    · rw [es]; exact hp.pre.b_s.symm

end

/-- The sampled entries in memory in row `r` are before this row. -/
def rM (σ : State) (r : Nat) : Nat := if σ.gpr .r15 = 0 then 2 * (r / 2) + 2 else r

/-- The entries of `Â` known in row `r` are before this row. -/
def rE (σ : State) (r : Nat) : Nat := if σ.gpr .r15 = 0 then 2 * (r / 2) + 2 else r + 1

/-- In row `r`, once `Â[r]` is computed or found in the key: `KC5` but for where `Â[r]` is. -/
structure KR (p : Params) (kf : KeyForm) (STK : Nat) (σ : State) (A' : Nat → Nat → Spec.MlDsa.Poly) (cc : Spec.MlDsa.Poly)
    (h : List (Vector Bool n)) (R : BitVec 64) (r : Nat) (s : State) : Prop
    extends KM p kf STK σ A' cc h p.ℓ true r (rM σ r) 0 s where
  r24 : s.gpr .r24 = R
  gd : Gd p σ (rE σ r) 0 A' cc R

/-- `KR`, with row `r` at `r30`. -/
structure RR (p : Params) (kf : KeyForm) (STK : Nat) (σ : State) (A' : Nat → Nat → Spec.MlDsa.Poly) (cc : Spec.MlDsa.Poly)
    (h : List (Vector Bool n)) (R : BitVec 64) (r : Nat) (s : State) : Prop where
  kr : KR p kf STK σ A' cc h R r (back σ s)
  site : Site (rlay p σ r STK) vWb STK (rview p σ r s)
  t : PolyIs s.mem ((rlay p σ r STK).A 2 (1024 * 0)) (t1Hat (pkOf p σ) r)
  a : ∀ j < p.ℓ, PolyIs s.mem ((rlay p σ r STK).A 2 (1024 * (j + 1))) (A' r j)

/-- In row `r`, with `f` holding of the memory. -/
abbrev RowI (p : Params) (kf : KeyForm) (STK : Nat) (r : Nat)
    (f : State → (Nat → Nat → Spec.MlDsa.Poly) → Spec.MlDsa.Poly → List (Vector Bool n) → State → Prop)
    (σ s : State) : Prop :=
  ∃ A' cc h R, KR p kf STK σ A' cc h R r s ∧ f σ A' cc h s

/-- `RowI`, with row `r` at `r30`. -/
abbrev RowR (p : Params) (kf : KeyForm) (STK : Nat) (r : Nat)
    (f : State → (Nat → Nat → Spec.MlDsa.Poly) → Spec.MlDsa.Poly → List (Vector Bool n) → State → Prop)
    (σ s : State) : Prop :=
  ∃ A' cc h R, RR p kf STK σ A' cc h R r s ∧ f σ A' cc h s

/-- The polynomial `j` of the working space is `f`. -/
abbrev PIs (p : Params) (kf : KeyForm) (STK : Nat) (σ : State) (j : Nat) (f : Spec.MlDsa.Poly) (s : State) : Prop :=
  PolyIs s.mem ((vlay p kf STK σ).A 0 (oP j)) f

theorem KM.zR {p : Params} {STK : Nat} {σ : State} {A' cc h nc nr ra na} {s : State}
    (hk : KM p kf STK σ A' cc h p.ℓ nc nr ra na s) {j : Nat} (hj : j < p.ℓ) :
    PIs p kf STK σ (8 + j) (zHat p (sgOf p σ) j) s := by
  have := hk.z j hj; rwa [ifp hj] at this

theorem KM.cR {p : Params} {STK : Nat} {σ : State} {A' cc h nr ra na} {s : State}
    (hk : KM p kf STK σ A' cc h p.ℓ true nr ra na s) : PIs p kf STK σ 15 (ntt cc) s := by
  have := hk.c; rwa [ifp rfl] at this

theorem KR.keep {p : Params} (hF : VFacts p kf) {STK : Nat} {σ s s' : State} {A' cc h R r}
    (hk : KR p kf STK σ A' cc h R r s) {W : List (Nat × Nat × Nat)} (k : Kept ((vlay p kf STK σ).RL W) s s')
    (hc : ∀ ra, K5Chk p kf STK r ra 0 W) : KR p kf STK σ A' cc h R r s' :=
  ⟨hk.toKM.keep hF k (hc _), (k.cs .r24 (by decide)).trans hk.r24, hk.gd⟩

/-- Writing a register's own value changes nothing. -/
theorem write_same {s : State} {r : Reg} {v : BitVec 64} (h : s.gpr r = v) : s.write r v = s := by
  subst h
  show ({ s with gpr := _ } : State) = s
  congr 1
  funext x; split
  · next e => rw [e]
  · rfl

/-- `s` with `r30` set, and set to `pk` again. -/
theorem back_write {σ s : State} (h : s.gpr .r30 = vPk σ) (v : BitVec 64) : back σ (s.write .r30 v) = s := by
  rw [back, write_write]; exact write_same h

section
variable {p : Params} (hF : VFacts p kf) {STK : Nat} {r : Nat} (hr : r < p.k)
include hF hr

theorem RR.cov {σ s : State} {A' cc h R} (hp : RPre p kf STK σ) (hk : RR p kf STK σ A' cc h R r s) :
    Covers (rRd p σ r ++ rWr σ) (s.rd ++ s.wr) ∧ Covers (rWr σ) s.wr :=
  rcov hF hp hr hk.kr.vc.rd hk.kr.vc.wr

/-- `r30` set to where row `r` is. -/
theorem RR.enter {σ s : State} {A' cc h R} (hp : RPre p kf STK σ) (hk : KR p kf STK σ A' cc h R r s)
    (ht : PolyIs s.mem ((rlay p σ r STK).A 2 (1024 * 0)) (t1Hat (pkOf p σ) r))
    (ha : ∀ j < p.ℓ, PolyIs s.mem ((rlay p σ r STK).A 2 (1024 * (j + 1))) (A' r j)) :
    RR p kf STK σ A' cc h R r (s.write .r30 (rX p σ r)) := by
  have hs := hk.vc.site
  have hsp : s.sp = σ.sp := hk.vc.sp
  have hc := scr_sub hF (σ := σ)
  refine ⟨by rw [back_write hs.r30]; exact hk, ?_, ht, ha⟩
  exact ⟨rlay_ok hF hp hr, rfl, by decide, by decide, by simp [Lay.size, rlay, oP], rfl, hs.p1, hs.s48, hs.spk,
    hs.r31, rfl, hs.r29, hs.r28, fun i hi hi1 => by
      simp only [vWb, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl
      · simp [Lay.buf, rlay, Lay.size]
      · exact absurd rfl hi1,
    fun i hi hi1 => by
      rcases (by omega_using [hi, hi1] : i = 0 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl <;>
        simp [Lay.buf, rlay, Lay.size],
    fun i hi hi1 => by
      show (⟨s.sp + 16, 8⟩ : Region).Disjoint _
      rw [hsp]
      rcases (by omega_using [hi, hi1] : i = 0 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl
      exacts [hp.pre.l_c.sub_right hc, rX_dis hF hp hr hp.pre.l_c hp.rows.l, hp.pre.l_m, hp.pre.l_s]⟩

omit hr in
/-- A call that writes `W` keeps `RR`. -/
theorem RR.step {σ s s' : State} {A' cc h R} (hk : RR p kf STK σ A' cc h R r s) {W : List (Nat × Nat × Nat)}
    (e : (rlay p σ r STK).RL W = (vlay p kf STK σ).RL W)
    (k : Kept ((rlay p σ r STK).RL W) (rview p σ r s) (rview p σ r s')) (hrd : s'.rd = s.rd) (hwr : s'.wr = s.wr)
    (hc : ∀ ra, K5Chk p kf STK r ra 0 W)
    (hx : ∀ j ≤ p.ℓ, sepAll (rlay p σ r STK).sizes (2, 1024 * j, 1024) W = true)
    (hW : W.all (fun w => w.1 == 0 || w.1 == 1) = true) : RR p kf STK σ A' cc h R r s' := by
  have hL := hk.site.ok
  have hp : ∀ j ≤ p.ℓ, ∀ {f}, PolyIs s.mem ((rlay p σ r STK).A 2 (1024 * j)) f →
      PolyIs s'.mem ((rlay p σ r STK).A 2 (1024 * j)) f := fun j hj f h =>
    Proof.MlDsa.Verify.polyIs_frame k.frame (fun x hx' => by
      obtain ⟨w, hw', rfl⟩ := List.mem_map.mp hx'
      refine disjW hL (List.all_eq_true.mp (hx j hj) w hw') (.inr ?_)
      have := List.all_eq_true.mp hW w hw'
      simp only [Bool.or_eq_true, beq_iff_eq] at this
      simp only [vWb, List.mem_cons, List.not_mem_nil, or_false]; exact this) h
  refine ⟨hk.kr.keep hF ⟨fun x hx => ?_, k.sp, hrd, hwr, by rw [← e]; exact k.frame⟩ hc, hk.site.kept k,
    hp 0 (Nat.zero_le _) hk.t, fun j hj => hp (j + 1) hj (hk.a j hj)⟩
  by_cases h10 : x = .r30
  · subst h10; rw [gpr_write_self, gpr_write_self]
  · rw [gpr_write_of_ne _ _ h10, gpr_write_of_ne _ _ h10]; exact k.cs x hx

omit hF hr in
/-- A piece that runs where only the buffers of `rlay` may be accessed. -/
theorem narrowPiece {I J : State → State → Prop} {c : Prog isa} {Q : State → State → Prop}
    (hcov : ∀ σ s, RPre p kf STK σ → I σ s → Covers (rRd p σ r ++ rWr σ) (s.rd ++ s.wr) ∧ Covers (rWr σ) s.wr)
    (hok : ∀ σ s, RPre p kf STK σ → I σ s → WP isa c (rview p σ r s) fun t =>
      ∀ s', rview p σ r s' = t → s'.rd = s.rd → s'.wr = s.wr → J σ s')
    (htr : RelCT isa Q c fun _ _ => True)
    (hQ : ∀ σ₁ σ₂ x y, RPre p kf STK σ₁ → RPre p kf STK σ₂ → rPub p σ₁ σ₂ → I σ₁ x → I σ₂ y →
      Q (rview p σ₁ r x) (rview p σ₂ r y)) : RPiece p kf STK I J c :=
  ⟨fun σ s hp h => WP.mono (wp_narrow (hok σ s hp h) (hcov σ s hp h).1 (hcov σ s hp h).2)
      fun s' ⟨hj, hrd, hwr⟩ => hj s' rfl hrd hwr,
    tr_narrow htr fun x y ⟨σ₁, σ₂, p₁, p₂, pub, i₁, i₂⟩ => ⟨_, _, _, _, hcov σ₁ x p₁ i₁, hcov σ₂ y p₂ i₂,
      hQ σ₁ σ₂ x y p₁ p₂ pub i₁ i₂, WP.mono (hok σ₁ x p₁ i₁) fun _ _ => trivial,
      WP.mono (hok σ₂ y p₂ i₂) fun _ _ => trivial⟩⟩

end

/-- `t₁[r]` unpacked. -/
abbrev t1Raw (pk : List Byte) (r : Nat) : Spec.MlDsa.Poly := (vT1 pk r).map fun c => ofInt (c * 2 ^ d : Nat)

section
variable {P : Prims} {S : Nat} (hP : VPrimsOk P S) {p : Params} (hF : VFacts p kf) {STK : Nat} (hS : S ≤ STK)
  {r : Nat} (hr : r < p.k)
include hP hF hS hr

/-! ## `Â[r]` and `t̂₁[r]`, sampled -/

/-- `KA`, with row `r` sampled and `f` holding of the memory. -/
abbrev RowA (p : Params) (kf : KeyForm) (STK : Nat) (r : Nat) (f : State → State → Prop) (σ s : State) : Prop :=
  ∃ A' cc h R, KC5 p kf STK σ A' cc h R p.ℓ true r (2 * (r / 2) + 2) 0 s ∧ f σ s

omit hP hS in
theorem t1_m (he : kf = .encoded) {σ : State} : T1Ok (vlay p kf STK σ) vWb (.r30, 32 + 320 * r) (pT r) := by
  have hk := hF.k; have hl := hF.l
  exact ⟨⟨vptr_ok rfl (by vlt hF), by vsep hF⟩, ⟨vptr_ok rfl (by vlt hF), by vsep hF⟩, show ix Reg.r31 ∈ vWb by decide, by vsep hF⟩

theorem t1_piece (he : kf = .encoded) :
    VPiece p kf STK (KA p kf STK p.ℓ true r (2 * (r / 2) + 2) 0) (RowA p kf STK r fun σ => PIs p kf STK σ (20 + 8 * (r % 2)) (t1Raw (pkOf p σ) r))
      (unpackT1At P (.r30, 32 + 320 * r) (pT r)) := by
  have hk := hF.k; have hl := hF.l
  refine ⟨fun σ s _ ⟨A', cc, h, R, hk5⟩ => ?_, ?_⟩
  · unfold unpackT1At
    refine t1_ok hP.unpackT1 hk5.vc.site hS (t1_m hF hr he) fun s' k' hb =>
      ⟨A', cc, h, R, hk5.keep hF k' (K5Chk.cons_pT hF he hr (by k5chks hF (Nat.le_of_lt hr))), ?_⟩
    have e : bytesAt s.mem (lpa (vlay p kf STK σ) (.r30, 32 + 320 * r)) 320 =
        ((pkOf p σ).drop (32 + 320 * r)).take 320 := pk_slice hk5.vc (by rw [hF.pk]; omega_using [hr])
    rw [e] at hb
    exact hb
  · unfold unpackT1At
    exact rel_of (RelCT.exists_ fun σ => t1_tr hP.unpackT1 hS (t1_m hF hr he (σ := σ)) fun x y h => h)
      fun σ₁ _ _ _ _ _ pub ⟨_, _, _, _, h₁⟩ ⟨_, _, _, _, h₂⟩ => ⟨σ₁, vc_twoL pub h₁.vc h₂.vc⟩

omit hP hS hr in
theorem nttT_m (he : kf = .encoded) {σ : State} : PtrIn (vlay p kf STK σ) (pT r) 1024 ∧ PtrIn (vlay p kf STK σ) (sc oSS) 1024 ∧
    sepB (vlay p kf STK σ).sizes (tri (pT r) 1024) (tri (sc oSS) 1024) = true := by
  have hk := hF.k
  exact ⟨⟨vptr_ok rfl (by vlt hF), by vsep hF⟩, ⟨vptr_ok rfl (by vlt hF), by vsep hF⟩, by vsep hF⟩

theorem nttT_piece (he : kf = .encoded) :
    VPiece p kf STK (RowA p kf STK r fun σ => PIs p kf STK σ (20 + 8 * (r % 2)) (t1Raw (pkOf p σ) r))
      (RowA p kf STK r fun σ => PIs p kf STK σ (20 + 8 * (r % 2)) (t1Hat (pkOf p σ) r)) (nttAt P (pT r)) := by
  have hk := hF.k; have hl := hF.l
  refine ⟨fun σ s _ ⟨A', cc, h, R, hk5, ht⟩ => ?_, ?_⟩
  · obtain ⟨m1, m2, m3⟩ := nttT_m hF he (STK := STK) (σ := σ)
    unfold nttAt
    refine ip_ok (t := ntt) hP.ntt hk5.vc.site hS ⟨m1, m2, show ix Reg.r31 ∈ vWb by decide,
      show ix Reg.r31 ∈ vWb by decide, m3⟩ ht.1 fun s' k' hb =>
        ⟨A', cc, h, R, hk5.keep hF k' (K5Chk.cons_pT hF he hr (by k5chks hF (Nat.le_of_lt hr))), ?_⟩
    have e : polyAt s.mem (lpa (vlay p kf STK σ) (pT r)) = t1Raw (pkOf p σ) r := ht.2
    rw [e] at hb
    exact hb
  · unfold nttAt
    refine rel_of (Q := fun x y => ∃ σ, Two (vlay p kf STK σ) vWb STK x y ∧
      Reduced x.mem (lpa (vlay p kf STK σ) (pT r)) ∧ Reduced y.mem (lpa (vlay p kf STK σ) (pT r)))
      (RelCT.exists_ fun σ => by
        obtain ⟨m1, m2, m3⟩ := nttT_m hF he (STK := STK) (σ := σ)
        exact ip_tr (t := ntt) hP.ntt hS ⟨m1, m2, show ix Reg.r31 ∈ vWb by decide,
          show ix Reg.r31 ∈ vWb by decide, m3⟩ fun x y ⟨T, a, b⟩ => ⟨T.1, T.2.1, T.2.2, a, b⟩)
      fun σ₁ _ _ _ _ _ pub ⟨_, _, _, _, h₁, t₁⟩ ⟨_, _, _, _, h₂, t₂⟩ => ?_
    have t₂' : Reduced _ (lpa (vlay p kf STK _) (pT r)) := t₂.1
    rw [← vlay_pub pub] at t₂'
    exact ⟨σ₁, vc_twoL pub h₁.vc h₂.vc, t₁.1, t₂'⟩

/-! ## Row `r`, at `r30` -/

omit hP hF hS hr in
/-- `r30` set to a pointer leaks nothing. -/
theorem set_tr {P' : State → State → Prop} (q : Ptr) :
    RelCT isa P' (.block (Arg.instrs .r30 (.ptr q))) fun _ _ => True :=
  Pack.relct_noMem rfl

omit hP hF hS hr in
/-- A pointer from a register other than the one it is loaded to. -/
theorem set_ok {b : Reg} (hb : b ≠ .r30) (_ : b ≠ .r0) {o : Nat} (ho : o < 2 ^ 31) (s : State) :
    WP isa (.block (Arg.instrs .r30 (.ptr (b, o)))) s (· = s.write .r30 (s.gpr b + BitVec.ofNat 64 o)) := by
  rw [Arg.instrs, WP.block_append_iff]
  refine WP.mono (KeyGen.loadImm_ok .r30 ho s) fun s1 e => ?_
  subst e
  refine WP.cons exec_add (WP.block_nil ?_)
  rw [gpr_write_self, gpr_write_of_ne _ _ hb, write_write, BitVec.add_comm]

omit hP hF hS hr in
/-- A fact about the entry state holds throughout. -/
theorem RPiece.entry {I J : State → State → Prop} {c : Prog isa} (φ : State → Prop) (h : RPiece p kf STK I J c) :
    RPiece p kf STK (fun σ s => I σ s ∧ φ σ) (fun σ s => J σ s ∧ φ σ) c :=
  ⟨fun σ s hp i => WP.mono (h.ok σ s hp i.1) fun _ j => ⟨j, i.2⟩,
    RelCT.mono h.tr (fun _ _ ⟨σ₁, σ₂, p₁, p₂, pub, i₁, i₂⟩ => ⟨σ₁, σ₂, p₁, p₂, pub, i₁.1, i₂.1⟩) fun _ _ h => h⟩

omit hP hS in
theorem ownSet_piece :
    RPiece p kf STK (fun σ s => RowA p kf STK r (fun σ => PIs p kf STK σ (20 + 8 * (r % 2)) (t1Hat (pkOf p σ) r)) σ s ∧
        σ.gpr .r15 = 0)
      (RowR p kf STK r fun _ _ _ _ _ => True) (.block (Arg.instrs .r30 (.ptr (pT r)))) := by
  refine ⟨fun σ s hp ⟨⟨A', cc, h, R, hk5, ht⟩, h0⟩ => ?_, set_tr _⟩
  refine WP.mono (set_ok (by decide) (by decide) (by simp only [oP]; omega_using []) s) fun s' e => ?_
  subst e
  have ex : rX p σ r = vScr σ + BitVec.ofNat 64 (oP (20 + 8 * (r % 2))) := ifp h0 _ _
  have ea : ∀ j, (rlay p σ r STK).A 2 (1024 * j) = (vlay p kf STK σ).A 0 (oP (20 + 8 * (r % 2) + j)) := fun j => by
    show rX p σ r + _ = vScr σ + _
    rw [ex, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact congrArg (fun x => vScr σ + BitVec.ofNat 64 x) (by simp only [oP]; omega_using [])
  have e11 : s.gpr .r31 = vScr σ := hk5.vc.site.r31
  rw [e11, ← ex]
  have eM : rM σ r = 2 * (r / 2) + 2 := ifp h0 _ _
  have eE : rE σ r = 2 * (r / 2) + 2 := ifp h0 _ _
  refine ⟨A', cc, h, R, RR.enter hF hr hp ⟨by rw [eM]; exact hk5.toKM, hk5.r24, by rw [eE]; exact hk5.gd⟩
    (by rw [ea]; exact ht) fun j hj => ?_, trivial⟩
  rw [ea, show 20 + 8 * (r % 2) + (j + 1) = 21 + 8 * (r % 2) + j by omega_using []]
  exact hk5.a (hp.enc h0) r j hj (Nat.le_refl _) (.inl (by omega_using []))

omit hP hS in
theorem rowsSet_piece :
    RPiece p kf STK (fun σ s => KY p kf STK r σ s ∧ σ.gpr .r15 ≠ 0)
      (RowR p kf STK r fun _ _ _ _ _ => True)
      (.block (Arg.instrs .r30 (.ptr (.r14, 1024 * ((p.ℓ + 1) * r))))) := by
  have hsz := rows_size hF
  refine ⟨fun σ s hp ⟨⟨A', cc, hh, R, h⟩, h0⟩ => ?_, set_tr _⟩
  rw [ifn h0] at h
  have hv := h.vc
  obtain ⟨hlen, hrows⟩ := hp.rows.rows.resolve_left h0
  have hoff := Proof.MlDsa.row0_le (p := p) hr
  refine WP.mono (set_ok (by decide) (by decide) (by omega_using [hoff, hsz]) s) fun s' e => ?_
  subst e
  have ex : rX p σ r = σ.gpr .r14 + BitVec.ofNat 64 (1024 * ((p.ℓ + 1) * r)) := ifn h0 _ _
  have hb : bytesAt s.mem (σ.gpr .r14) (1024 * (p.k * (p.ℓ + 1))) = bytesAt σ.mem (σ.gpr .r14)
      (1024 * (p.k * (p.ℓ + 1))) := by
    have := hv.rows hp.rows; unfold rowBytesOf at this; rwa [hlen] at this
  have eM : rM σ r = r := ifn h0 _ _
  have eE : rE σ r = r + 1 := ifn h0 _ _
  rw [hv.pres .r14 (by decide) (by decide), ← ex]
  refine ⟨setR A' (Proof.MlDsa.Sign.aF VG.Spec.MlDsa.maxBounds.rejNTT ((pkOf p σ).take 32)) r, cc, hh, R,
    RR.enter hF hr hp ⟨by
      rw [eM]
      exact h.toKM.entries (fun r' hr' s' => setR_ne (Nat.ne_of_lt hr')) (fun _ r' j _ h1 h2 => by omega),
      h.r24, ?_⟩ ?_ fun j hj => ?_, trivial⟩
  · rw [eE]
    obtain ⟨q, hq, hok, hbad⟩ := h.gd
    refine ⟨q, hq, fun hq' => ⟨fun r' s' hs' hd => ?_, (hok hq').2⟩, fun hq' => (hbad hq').imp_left
      fun ⟨r', s', hs', hd, hn⟩ => ⟨r', s', hs', by omega, hn⟩⟩
    rcases (by omega : r' < r ∨ r' = r) with hd | rfl
    · rw [setR_ne (Nat.ne_of_lt hd)]; exact (hok hq').1 r' s' hs' (.inl hd)
    · rw [setR_eq]; exact ⟨_, hrows.some r' hr s' hs'⟩
  · show PolyIs s.mem (rX p σ r + BitVec.ofNat 64 0) _
    rw [ex, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact Proof.MlDsa.PreparedKey.polyIs_of_copy (Proof.MlDsa.bytes_part hb hoff) (hrows.key r hr)
  · rw [setR_eq]
    show PolyIs s.mem (rX p σ r + _) _
    rw [ex, BitVec.add_assoc, ← BitVec.ofNat_add,
      show 1024 * ((p.ℓ + 1) * r) + 1024 * (j + 1) = 1024 * ((p.ℓ + 1) * r + 1 + j) by omega_using []]
    refine Proof.MlDsa.PreparedKey.polyIs_of_copy (Proof.MlDsa.bytes_part hb ?_) (hrows.mat r hr j hj)
    have := Proof.MlDsa.row_le (p := p) hr (i := 1 + j) (n := 1) (by omega_using [hj])
    simpa only [Nat.add_assoc, Nat.mul_one] using this

theorem aRow_piece : RPiece p kf STK (KY p kf STK r) (RowR p kf STK r fun _ _ _ _ _ => True) (aRow P p r) := by
  refine ite15 (fun σ s _ ⟨_, _, _, _, h⟩ => h.vc.pres .r15 (by decide) (by decide)) (rowsSet_piece hF hr) ?_
  by_cases he : kf = .encoded
  · exact Piece.mono (((samp_piece hF he hr).kernel.entry (fun σ => σ.gpr .r15 = 0)).seq
      (((t1_piece hP hF hS hr he).kernel.entry _).seq (((nttT_piece hP hF hS hr he).kernel.entry _).seq (ownSet_piece hF hr))))
      (fun σ s _ ⟨h, h0⟩ => ⟨by unfold KY at h; rwa [ifp h0] at h, h0⟩) fun _ _ _ h => h
  · exact ⟨fun σ _ hp ⟨_, h0⟩ => absurd (hp.enc h0) he,
      fun _ _ _ _ _ _ ⟨_, _, hp, _, _, ⟨_, h0⟩, _⟩ => absurd (hp.enc h0) he⟩

/-! ## `W = Σₛ Â[r, s] ẑ[s]` and `ĉ t̂₁[r]` -/

omit hP hF hS hr in
/-- Offsets up to `oP 19` in `scratch` are the same in both layouts. -/
theorem rA0 {σ : State} (o : Nat) : (rlay p σ r STK).A 0 o = (vlay p kf STK σ).A 0 o := rfl

omit hP hS hF hr in
theorem rtwo {σ₁ σ₂ x y : State} {A₁ A₂ c₁ c₂ h₁ h₂ R₁ R₂} (pub : rPub p σ₁ σ₂)
    (k₁ : RR p kf STK σ₁ A₁ c₁ h₁ R₁ r x) (k₂ : RR p kf STK σ₂ A₂ c₂ h₂ R₂ r y) :
    Two (rlay p σ₁ r STK) vWb STK (rview p σ₁ r x) (rview p σ₂ r y) :=
  ⟨k₁.site, rlay_pub pub ▸ k₂.site, by
    show x.sp = y.sp
    have e₁ : x.sp = σ₁.sp := k₁.kr.vc.sp
    have e₂ : y.sp = σ₂.sp := k₂.kr.vc.sp
    rw [e₁, e₂, pub.1.1]⟩

omit hP hS in
theorem mulW_m {σ : State} {j : Nat} (hj : j < p.ℓ) :
    MulOk (rlay p σ r STK) vWb pW (pR (j + 1)) (pZ j) := by
  have hk := hF.k; have hl := hF.l
  exact ⟨⟨vptr_ok rfl (by vlt hF), rfl⟩, ⟨vptr_ok rfl (by vlt hF), by vsep hF [rlay_sizes, rLen]⟩,
    ⟨vptr_ok rfl (by vlt hF), by vsep hF [rlay_sizes, rLen]⟩, show ix Reg.r31 ∈ vWb by decide,
    by vsep hF [rlay_sizes, rLen], by vsep hF [rlay_sizes, rLen]⟩

omit hP hS in
theorem mulT_m {σ : State} : MulOk (rlay p σ r STK) vWb pT2 pC (pR 0) := by
  have hk := hF.k; have hl := hF.l
  exact ⟨⟨vptr_ok rfl (by vlt hF), rfl⟩, ⟨vptr_ok rfl (by vlt hF), rfl⟩,
    ⟨vptr_ok rfl (by vlt hF), by vsep hF [rlay_sizes, rLen]⟩, show ix Reg.r31 ∈ vWb by decide,
    rfl, by vsep hF [rlay_sizes, rLen]⟩

theorem mulW_piece :
    RPiece p kf STK (RowR p kf STK r fun _ _ _ _ _ => True)
      (RowR p kf STK r fun σ A' _ _ => PIs p kf STK σ 18 (dotAcc p (sgOf p σ) A' r 1)) (mulAt P pW (pR 1) (pZ 0)) := by
  have hk := hF.k; have hl := hF.l
  refine narrowPiece (r := r) (Q := fun x y => ∃ σ, RPre p kf STK σ ∧ Two (rlay p σ r STK) vWb STK x y ∧
      (Reduced x.mem (lpa (rlay p σ r STK) (pR 1)) ∧ Reduced x.mem (lpa (rlay p σ r STK) (pZ 0))) ∧
      (Reduced y.mem (lpa (rlay p σ r STK) (pR 1)) ∧ Reduced y.mem (lpa (rlay p σ r STK) (pZ 0))))
    (fun σ s hp ⟨_, _, _, _, k, _⟩ => k.cov hF hr hp) (fun σ s hp ⟨A', cc, h, R, hk5, _⟩ => ?_) ?_ ?_
  · have ha := hk5.a 0 (by omega_using [hl])
    have hz := hk5.kr.zR (j := 0) (by omega_using [hl])
    refine mul_ok hP.mul hk5.site hS (mulW_m hF hr (by omega_using [hl])) ha.1 hz.1 fun t k' hb s' e hrd hwr => ?_
    subst e
    refine ⟨A', cc, h, R, hk5.step hF rfl k' hrd hwr (fun _ => by k5chks hF (Nat.le_of_lt hr))
      (fun j hj => by vsep hF [rlay_sizes, rLen]) rfl, ?_⟩
    show PolyIs s'.mem (lpa (rlay p σ r STK) pW) _
    rw [show dotAcc p (sgOf p σ) A' r 1 = _ from Proof.MlDsa.Verify.add_zero_left _]
    have e1 : polyAt s.mem (lpa (rlay p σ r STK) (pR (0 + 1))) = A' r 0 := ha.2
    have e2 : polyAt s.mem (lpa (rlay p σ r STK) (pZ 0)) = zHat p (sgOf p σ) 0 := hz.2
    simp only [State.withRegions_mem] at hb
    rw [e1, e2] at hb
    exact hb
  · exact RelCT.exists_ fun σ => rel_pre fun hp => mul_tr hP.mul hS (mulW_m hF hr (by omega_using [hl]))
        fun x y ⟨T, ⟨a, b⟩, ⟨c, d⟩⟩ => ⟨T.1, T.2.1, T.2.2, a, b, c, d⟩
  · intro σ₁ σ₂ x y p₁ _ pub ⟨_, _, _, _, h₁, _⟩ ⟨_, _, _, _, h₂, _⟩
    have a₂ : Reduced y.mem (lpa (rlay p σ₂ r STK) (pR 1)) := (h₂.a 0 (by omega_using [hl])).1
    have z₂ : Reduced y.mem (lpa (rlay p σ₂ r STK) (pZ 0)) := (h₂.kr.zR (j := 0) (by omega_using [hl])).1
    rw [← rlay_pub pub] at a₂ z₂
    exact ⟨σ₁, p₁, rtwo pub h₁ h₂,
      ⟨(h₁.a 0 (by omega_using [hl])).1, (h₁.kr.zR (j := 0) (by omega_using [hl])).1⟩, ⟨a₂, z₂⟩⟩

theorem mulAddW_piece {j : Nat} (hj : j < p.ℓ) :
    RPiece p kf STK (RowR p kf STK r fun σ A' _ _ => PIs p kf STK σ 18 (dotAcc p (sgOf p σ) A' r j))
      (RowR p kf STK r fun σ A' _ _ => PIs p kf STK σ 18 (dotAcc p (sgOf p σ) A' r (j + 1)))
      (mulAddAt P pW (pR (j + 1)) (pZ j)) := by
  have hk := hF.k; have hl := hF.l
  refine narrowPiece (r := r) (Q := fun x y => ∃ σ, RPre p kf STK σ ∧ Two (rlay p σ r STK) vWb STK x y ∧
      (Reduced x.mem (lpa (rlay p σ r STK) pW) ∧ Reduced x.mem (lpa (rlay p σ r STK) (pR (j + 1))) ∧
        Reduced x.mem (lpa (rlay p σ r STK) (pZ j))) ∧
      (Reduced y.mem (lpa (rlay p σ r STK) pW) ∧ Reduced y.mem (lpa (rlay p σ r STK) (pR (j + 1))) ∧
        Reduced y.mem (lpa (rlay p σ r STK) (pZ j))))
    (fun σ s hp ⟨_, _, _, _, k, _⟩ => k.cov hF hr hp) (fun σ s hp ⟨A', cc, h, R, hk5, hw⟩ => ?_) ?_ ?_
  · have ha := hk5.a j hj
    have hz := hk5.kr.zR hj
    refine mulAdd_ok hP.mulAdd hk5.site hS (mulW_m hF hr hj) hw.1 ha.1 hz.1 fun t k' hb s' e hrd hwr => ?_
    subst e
    refine ⟨A', cc, h, R, hk5.step hF rfl k' hrd hwr (fun _ => by k5chks hF (Nat.le_of_lt hr))
      (fun j hj => by vsep hF [rlay_sizes, rLen]) rfl, ?_⟩
    show PolyIs s'.mem (lpa (rlay p σ r STK) pW) _
    have e0 : polyAt s.mem (lpa (rlay p σ r STK) pW) = dotAcc p (sgOf p σ) A' r j := hw.2
    have e1 : polyAt s.mem (lpa (rlay p σ r STK) (pR (j + 1))) = A' r j := ha.2
    have e2 : polyAt s.mem (lpa (rlay p σ r STK) (pZ j)) = zHat p (sgOf p σ) j := hz.2
    simp only [State.withRegions_mem] at hb
    rw [e0, e1, e2] at hb
    exact hb
  · exact RelCT.exists_ fun σ => rel_pre fun hp => mulAdd_tr hP.mulAdd hS (mulW_m hF hr hj)
        fun x y ⟨T, ⟨a, b, c⟩, ⟨d, e, f⟩⟩ => ⟨T.1, T.2.1, T.2.2, a, b, c, d, e, f⟩
  · intro σ₁ σ₂ x y p₁ _ pub ⟨_, _, _, _, h₁, w₁⟩ ⟨_, _, _, _, h₂, w₂⟩
    have w₂' : Reduced y.mem (lpa (rlay p σ₂ r STK) pW) := w₂.1
    have a₂ : Reduced y.mem (lpa (rlay p σ₂ r STK) (pR (j + 1))) := (h₂.a j hj).1
    have z₂ : Reduced y.mem (lpa (rlay p σ₂ r STK) (pZ j)) := (h₂.kr.zR hj).1
    rw [← rlay_pub pub] at w₂' a₂ z₂
    exact ⟨σ₁, p₁, rtwo pub h₁ h₂, ⟨w₁.1, (h₁.a j hj).1, (h₁.kr.zR hj).1⟩, ⟨w₂', a₂, z₂⟩⟩

theorem dot_piece :
    RPiece p kf STK (RowR p kf STK r fun _ _ _ _ _ => True)
      (RowR p kf STK r fun σ A' _ _ => PIs p kf STK σ 18 (dotAcc p (sgOf p σ) A' r p.ℓ)) (dot P p) := by
  have hl := hF.l
  unfold dot
  refine (mulW_piece hP hF hS hr).seq (Piece.mono (Piece.seqR
    (I := fun j => RowR p kf STK r fun σ A' _ _ => PIs p kf STK σ 18 (dotAcc p (sgOf p σ) A' r j)) (p.ℓ - 1) 1
    fun j h1 h2 => mulAddW_piece hP hF hS hr (by omega_using [hl, h2])) (fun _ _ _ h => h) fun _ _ _ h => ?_)
  rwa [show 1 + (p.ℓ - 1) = p.ℓ by omega_using [hl]] at h

/-- After `ĉ t̂₁[r]`. -/
abbrev F4 (p : Params) (kf : KeyForm) (STK r : Nat) (σ : State) (A' : Nat → Nat → Spec.MlDsa.Poly) (cc : Spec.MlDsa.Poly)
    (_h : List (Vector Bool n)) (s : State) : Prop :=
  PIs p kf STK σ 18 (dotAcc p (sgOf p σ) A' r p.ℓ) s ∧ PIs p kf STK σ 17 (multiplyNTT (ntt cc) (t1Hat (pkOf p σ) r)) s

theorem mulT_piece :
    RPiece p kf STK (RowR p kf STK r fun σ A' _ _ => PIs p kf STK σ 18 (dotAcc p (sgOf p σ) A' r p.ℓ))
      (RowR p kf STK r (F4 p kf STK r)) (mulAt P pT2 pC (pR 0)) := by
  have hk := hF.k; have hl := hF.l
  refine narrowPiece (r := r) (Q := fun x y => ∃ σ, RPre p kf STK σ ∧ Two (rlay p σ r STK) vWb STK x y ∧
      (Reduced x.mem (lpa (rlay p σ r STK) pC) ∧ Reduced x.mem (lpa (rlay p σ r STK) (pR 0))) ∧
      (Reduced y.mem (lpa (rlay p σ r STK) pC) ∧ Reduced y.mem (lpa (rlay p σ r STK) (pR 0))))
    (fun σ s hp ⟨_, _, _, _, k, _⟩ => k.cov hF hr hp) (fun σ s hp ⟨A', cc, h, R, hk5, hw⟩ => ?_) ?_ ?_
  · have hc := hk5.kr.cR
    have ht := hk5.t
    refine mul_ok hP.mul hk5.site hS (mulT_m hF hr) hc.1 ht.1 fun t k' hb s' e hrd hwr => ?_
    subst e
    refine ⟨A', cc, h, R, hk5.step hF rfl k' hrd hwr (fun _ => by k5chks hF (Nat.le_of_lt hr))
      (fun j hj => by vsep hF [rlay_sizes, rLen]) rfl,
      polyIs_keepW (L := rlay p σ r STK) (i := 0) (o := oP 18) hk5.site.ok k'.frame (by vsep hF [rlay_sizes, rLen])
        (by decide) rfl hw, ?_⟩
    have e1 : polyAt s.mem (lpa (rlay p σ r STK) pC) = ntt cc := hc.2
    have e2 : polyAt s.mem (lpa (rlay p σ r STK) (pR 0)) = t1Hat (pkOf p σ) r := ht.2
    simp only [State.withRegions_mem] at hb
    rw [e1, e2] at hb
    exact hb
  · exact RelCT.exists_ fun σ => rel_pre fun hp => mul_tr hP.mul hS (mulT_m hF hr)
        fun x y ⟨T, ⟨a, b⟩, ⟨c, d⟩⟩ => ⟨T.1, T.2.1, T.2.2, a, b, c, d⟩
  · intro σ₁ σ₂ x y p₁ _ pub ⟨_, _, _, _, h₁, _⟩ ⟨_, _, _, _, h₂, _⟩
    have c₂ : Reduced y.mem (lpa (rlay p σ₂ r STK) pC) := h₂.kr.cR.1
    have t₂ : Reduced y.mem (lpa (rlay p σ₂ r STK) (pR 0)) := h₂.t.1
    rw [← rlay_pub pub] at c₂ t₂
    exact ⟨σ₁, p₁, rtwo pub h₁ h₂, ⟨h₁.kr.cR.1, h₁.t.1⟩, ⟨c₂, t₂⟩⟩

omit hP hF hS hr in
/-- `r30` holds `pk` again. -/
theorem back_piece : RPiece p kf STK (RowR p kf STK r (F4 p kf STK r)) (RowI p kf STK r (F4 p kf STK r)) (.block [mov .r30 .r27]) := by
  refine ⟨fun σ s _ ⟨A', cc, h, R, hk5, hf⟩ => ?_, Pack.relct_noMem rfl⟩
  have h5 : s.gpr .r27 = vPk σ := by
    have := hk5.kr.vc.r27; rwa [gpr_write_of_ne _ _ (by decide)] at this
  refine WP.cons (exec_addi (by decide) (by decide)) (WP.block_nil ⟨A', cc, h, R, ?_, hf⟩)
  rw [show s.gpr .r27 + 0#64 = vPk σ by rw [h5]; exact BitVec.add_zero _]
  exact hk5.kr

/-! ## `W = NTT⁻¹(W - ĉ t̂₁[r])` -/

omit hP hS hr in
theorem subW_m {σ : State} : AddOk (vlay p kf STK σ) vWb pW pT2 := by
  have hk := hF.k
  exact ⟨⟨vptr_ok rfl (by vlt hF), by vsep hF⟩, ⟨vptr_ok rfl (by vlt hF), by vsep hF⟩, show ix Reg.r31 ∈ vWb by decide, by vsep hF⟩

theorem subW_piece :
    VPiece p kf STK (RowI p kf STK r (F4 p kf STK r))
      (RowI p kf STK r fun σ A' cc _ => PIs p kf STK σ 18
        (sub (dotAcc p (sgOf p σ) A' r p.ℓ) (multiplyNTT (ntt cc) (t1Hat (pkOf p σ) r))))
      (subAt P pW pT2) := by
  have hk := hF.k; have hl := hF.l
  refine ⟨fun σ s _ ⟨A', cc, h, R, hk5, hw, ht⟩ => ?_, ?_⟩
  · refine sub_ok hP.sub hk5.vc.site hS (subW_m hF) hw.1 ht.1 fun s' k' hb =>
      ⟨A', cc, h, R, hk5.keep hF k' (fun _ => by k5chks hF (Nat.le_of_lt hr)), ?_⟩
    have e1 : polyAt s.mem (lpa (vlay p kf STK σ) pW) = dotAcc p (sgOf p σ) A' r p.ℓ := hw.2
    have e2 : polyAt s.mem (lpa (vlay p kf STK σ) pT2) = _ := ht.2
    rw [e1, e2] at hb
    exact hb
  · refine rel_of (Q := fun x y => ∃ σ, Two (vlay p kf STK σ) vWb STK x y ∧
      (Reduced x.mem (lpa (vlay p kf STK σ) pW) ∧ Reduced x.mem (lpa (vlay p kf STK σ) pT2)) ∧
      (Reduced y.mem (lpa (vlay p kf STK σ) pW) ∧ Reduced y.mem (lpa (vlay p kf STK σ) pT2)))
      (RelCT.exists_ fun σ => sub_tr hP.sub hS (subW_m hF (σ := σ))
        fun x y ⟨T, ⟨a, b⟩, ⟨c, d⟩⟩ => ⟨T.1, T.2.1, T.2.2, a, b, c, d⟩)
      fun σ₁ _ _ _ _ _ pub ⟨_, _, _, _, h₁, w₁, t₁⟩ ⟨_, _, _, _, h₂, w₂, t₂⟩ => ?_
    have w₂' : Reduced _ (lpa (vlay p kf STK _) pW) := w₂.1
    have t₂' : Reduced _ (lpa (vlay p kf STK _) pT2) := t₂.1
    rw [← vlay_pub pub] at w₂' t₂'
    exact ⟨σ₁, vc_twoL pub h₁.vc h₂.vc, ⟨w₁.1, t₁.1⟩, ⟨w₂', t₂'⟩⟩

omit hP hS hr in
theorem invW_m {σ : State} : PtrIn (vlay p kf STK σ) pW 1024 ∧ PtrIn (vlay p kf STK σ) (sc oSS) 1024 ∧
    sepB (vlay p kf STK σ).sizes (tri pW 1024) (tri (sc oSS) 1024) = true := by
  have hk := hF.k
  exact ⟨⟨vptr_ok rfl (by vlt hF), by vsep hF⟩, ⟨vptr_ok rfl (by vlt hF), by vsep hF⟩, by vsep hF⟩

theorem invW_piece :
    VPiece p kf STK (RowI p kf STK r fun σ A' cc _ => PIs p kf STK σ 18
        (sub (dotAcc p (sgOf p σ) A' r p.ℓ) (multiplyNTT (ntt cc) (t1Hat (pkOf p σ) r))))
      (RowI p kf STK r fun σ A' cc _ => PIs p kf STK σ 18 (wRow p (pkOf p σ) (sgOf p σ) A' (ntt cc) r))
      (invNttAt P pW) := by
  have hk := hF.k; have hl := hF.l
  refine ⟨fun σ s _ ⟨A', cc, h, R, hk5, hw⟩ => ?_, ?_⟩
  · obtain ⟨m1, m2, m3⟩ := invW_m hF (STK := STK) (σ := σ)
    unfold invNttAt
    refine ip_ok (t := nttInv) hP.invNtt hk5.vc.site hS ⟨m1, m2, show ix Reg.r31 ∈ vWb by decide,
      show ix Reg.r31 ∈ vWb by decide, m3⟩ hw.1 fun s' k' hb => ⟨A', cc, h, R, hk5.keep hF k' (fun _ => by k5chks hF (Nat.le_of_lt hr)), ?_⟩
    have e : polyAt s.mem (lpa (vlay p kf STK σ) pW) = _ := hw.2
    rw [e] at hb
    exact hb
  · unfold invNttAt
    refine rel_of (Q := fun x y => ∃ σ, Two (vlay p kf STK σ) vWb STK x y ∧
      Reduced x.mem (lpa (vlay p kf STK σ) pW) ∧ Reduced y.mem (lpa (vlay p kf STK σ) pW))
      (RelCT.exists_ fun σ => by
        obtain ⟨m1, m2, m3⟩ := invW_m hF (STK := STK) (σ := σ)
        exact ip_tr (t := nttInv) hP.invNtt hS ⟨m1, m2, show ix Reg.r31 ∈ vWb by decide,
          show ix Reg.r31 ∈ vWb by decide, m3⟩ fun x y ⟨T, a, b⟩ => ⟨T.1, T.2.1, T.2.2, a, b⟩)
      fun σ₁ _ _ _ _ _ pub ⟨_, _, _, _, h₁, w₁⟩ ⟨_, _, _, _, h₂, w₂⟩ => ?_
    have w₂' : Reduced _ (lpa (vlay p kf STK _) pW) := w₂.1
    rw [← vlay_pub pub] at w₂'
    exact ⟨σ₁, vc_twoL pub h₁.vc h₂.vc, w₁.1, w₂'⟩

/-! ## `w′₁[r]`, packed to `B` -/

omit hP hS in
theorem uh_m {σ : State} : UhOk (vlay p kf STK σ) vWb (pH r) pW p.γ₂ pW1 := by
  have hk := hF.k
  exact ⟨⟨vptr_ok rfl (by vlt hF), by vsep hF⟩, ⟨vptr_ok rfl (by vlt hF), by vsep hF⟩, ⟨vptr_ok rfl (by vlt hF), by vsep hF⟩, show ix Reg.r31 ∈ vWb by decide, by vsep hF,
    by vsep hF, hF.g2.1, hF.g2.2⟩

omit hP hF hS in
theorem hint_row {σ : State} {m : Mem} {h : List (Vector Bool n)}
    (hh : HintIs m ((vlay p kf STK σ).A 0 (oP 0)) p.k h) :
    (Proof.MlDsa.hintAt m (lpa (vlay p kf STK σ) (pH r)) 1).headD (Vector.replicate n false) =
      h.getD r (Vector.replicate n false) := by
  have e : lpa (vlay p kf STK σ) (pH r) = (vlay p kf STK σ).A 0 (oP 0) + BitVec.ofNat 64 (1024 * r) := by
    show (vlay p kf STK σ).A 0 (oP r) = _
    simp only [Lay.A, BitVec.add_assoc, ← BitVec.ofNat_add, show oP 0 + 1024 * r = oP r by simp only [oP]]
  rw [e]
  exact Proof.MlDsa.Verify.hintAt_row hh hr

theorem uh_piece :
    VPiece p kf STK (RowI p kf STK r fun σ A' cc _ => PIs p kf STK σ 18 (wRow p (pkOf p σ) (sgOf p σ) A' (ntt cc) r))
      (RowI p kf STK r fun σ A' cc h s => NatPolyIs s.mem ((vlay p kf STK σ).A 0 (oP 16))
        (w1Row p (pkOf p σ) (sgOf p σ) A' (ntt cc) h r))
      (useHintAt P (pH r) pW p.γ₂ pW1) := by
  have hk := hF.k; have hl := hF.l
  refine ⟨fun σ s _ ⟨A', cc, h, R, hk5, hw⟩ => ?_, ?_⟩
  · unfold useHintAt
    refine uh_ok hP.useHint hk5.vc.site hS (uh_m hF hr) hw.1 fun s' k' hb =>
      ⟨A', cc, h, R, hk5.keep hF k' (fun _ => by k5chks hF (Nat.le_of_lt hr)), ?_⟩
    have e : polyAt s.mem (lpa (vlay p kf STK σ) pW) = _ := hw.2
    rw [e, hint_row hr hk5.hint] at hb
    exact hb
  · unfold useHintAt
    refine rel_of (Q := fun x y => ∃ σ, Two (vlay p kf STK σ) vWb STK x y ∧
      Reduced x.mem (lpa (vlay p kf STK σ) pW) ∧ Reduced y.mem (lpa (vlay p kf STK σ) pW))
      (RelCT.exists_ fun σ => uh_tr hP.useHint hS (uh_m hF (σ := σ) hr)
        fun x y ⟨T, a, b⟩ => ⟨T.1, T.2.1, T.2.2, a, b⟩)
      fun σ₁ _ _ _ _ _ pub ⟨_, _, _, _, h₁, w₁⟩ ⟨_, _, _, _, h₂, w₂⟩ => ?_
    have w₂' : Reduced _ (lpa (vlay p kf STK _) pW) := w₂.1
    rw [← vlay_pub pub] at w₂'
    exact ⟨σ₁, vc_twoL pub h₁.vc h₂.vc, w₁.1, w₂'⟩

omit hP hS in
theorem sbpW_m {σ : State} : SbpOk (vlay p kf STK σ) vWb pW1 (w1Max p) (sc (oB + w1Len p * r)) (w1Len p) := by
  have hk := hF.k
  rcases hF.w1l with e | ⟨e, _⟩ <;>
  exact ⟨⟨vptr_ok rfl (by vlt hF), by vsep hF⟩, ⟨vptr_ok rfl (by simp only [e]; vlt hF), by vsep hF [e]⟩, show ix Reg.r31 ∈ vWb by decide, by vsep hF [e],
    hF.sbp.1, hF.sbp.2.1⟩

omit hP hS hr in
theorem w1_bound {σ : State} {m : Mem} {a : Addr} {A' : Nat → Nat → Spec.MlDsa.Poly} {ch : Spec.MlDsa.Poly}
    {h : List (Vector Bool n)} {r : Nat} (h1 : NatPolyIs m a (w1Row p (pkOf p σ) (sgOf p σ) A' ch h r)) :
    ∀ i < n, (coeffAt m a i).toNat ≤ w1Max p := fun i hi => by
  rw [show (coeffAt m a i).toNat = (w1Row p (pkOf p σ) (sgOf p σ) A' ch h r)[i]'hi from by
    rw [← h1]; simp only [natPolyAt, Vector.getElem_ofFn]]
  simp only [w1Row, Vector.getElem_zipWith]
  exact Proof.MlDsa.Verify.useHint_le hF.g2.1 _ _

theorem sbpW_piece :
    VPiece p kf STK (RowI p kf STK r fun σ A' cc h s => NatPolyIs s.mem ((vlay p kf STK σ).A 0 (oP 16))
        (w1Row p (pkOf p σ) (sgOf p σ) A' (ntt cc) h r))
      (KY p kf STK (r + 1)) (sbpAt P pW1 (w1Max p) (sc (oB + w1Len p * r)) (w1Len p)) := by
  have hk := hF.k; have hl := hF.l
  refine ⟨fun σ s _ ⟨A', cc, h, R, hk5, hw⟩ => ?_, ?_⟩
  · unfold sbpAt
    refine sbp_ok hP.simpleBitPack hk5.vc.site hS (sbpW_m hF hr) (w1_bound hF hw) fun s' k' hb =>
      ⟨A', cc, h, R, ?_⟩
    have hk' := hk5.keep hF k' (fun _ => by
      have : w1Len p * r + w1Len p ≤ p.k * w1Len p := by
        rw [← Nat.mul_succ, Nat.mul_comm p.k]; exact Nat.mul_le_mul_left _ hr
      k5chks hF (Nat.le_of_lt hr))
    have eE : (if σ.gpr .r15 = 0 then 2 * ((r + 1 + 1) / 2) else r + 1) = rE σ r := by
      unfold rE; split <;> omega_using []
    rw [eE]
    refine ⟨⟨hk'.vc, hk'.hh, hk'.hint, hk'.rho, fun e r' s' hs' hr' hd => hk'.a e r' s' hs' (Nat.le_of_succ_le hr') (by
        revert hd; unfold rE rM; split
        · exact id
        · intro hd; omega),
      hk'.z, hk'.c, fun r' hr' => ?_⟩, hk'.r24, hk'.gd⟩
    rcases (by omega_using [hr'] : r' < r ∨ r' = r) with hr' | rfl
    · exact hk'.rows r' hr'
    · show bytesAt s'.mem (lpa (vlay p kf STK σ) (sc (oB + w1Len p * r'))) (w1Len p) = _
      rw [hb]
      exact congrArg (simpleBitPack · (w1Max p)) hw
  · unfold sbpAt
    refine rel_of (Q := fun x y => ∃ σ, Two (vlay p kf STK σ) vWb STK x y ∧
      (∀ i < n, (coeffAt x.mem (lpa (vlay p kf STK σ) pW1) i).toNat ≤ w1Max p) ∧
      (∀ i < n, (coeffAt y.mem (lpa (vlay p kf STK σ) pW1) i).toNat ≤ w1Max p))
      (RelCT.exists_ fun σ => sbp_tr hP.simpleBitPack hS (sbpW_m hF (σ := σ) hr)
        fun x y ⟨T, a, b⟩ => ⟨T.1, T.2.1, T.2.2, a, b⟩)
      fun σ₁ _ _ _ _ _ pub ⟨_, _, _, _, h₁, w₁⟩ ⟨_, _, _, _, h₂, w₂⟩ => ?_
    have w₂' : ∀ i < n, (coeffAt _ (lpa (vlay p kf STK _) pW1) i).toNat ≤ w1Max p := w1_bound hF w₂
    rw [← vlay_pub pub] at w₂'
    exact ⟨σ₁, vc_twoL pub h₁.vc h₂.vc, w1_bound hF w₁, w₂'⟩

theorem row_piece : RPiece p kf STK (KY p kf STK r) (KY p kf STK (r + 1)) (row P p r) :=
  (aRow_piece hP hF hS hr).seq <| (dot_piece hP hF hS hr).seq ((mulT_piece hP hF hS hr).seq
    (back_piece.seq (VPiece.kernel ((subW_piece hP hF hS hr).seq ((invW_piece hP hF hS hr).seq
      ((uh_piece hP hF hS hr).seq (sbpW_piece hP hF hS hr)))))))

end

end VG.Proof.MlDsa.PPC64LE.Verify

end

end

/-!
# ML-DSA verification on PPC64LE: `vg_mldsa44_verify`, `vg_mldsa65_verify`, `vg_mldsa87_verify`

As on 32-bit ARM (`Proof/MlDsa/Arm/Verify/Top.lean`): the function, piece
by piece, for any parameter set of Table 1 and any verified implementations
of the primitives (`verify_piece`, `verify_verified`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.PPC64LE.Verify

open VG VG.PPC64LE VG.Proof.MlKem.PPC64LE
open VG.Proof.MlDsa.PPC64LE.KeyGen (Site OkW ix tri lpa PtrIn Piece Two Rel2 rel_of relInv relStart reg)
open VG.Proof.MlDsa.PPC64LE (kSt kSt_gpr kSt_r14 kSt_r15 kSt_sp kSt_rd kSt_wr kSt_mem kernel_wp kernel_tr)
open VG.Impl.MlKem.PPC64LE (topEnd)
open VG.Impl.MlDsa.PPC64LE.Verify
open VG.Impl.MlDsa (KeyForm verifyWords)
open VG.Impl.MlDsa.PPC64LE.KeyGen (seqR)
open VG.Spec.MlDsa (Params Bounds verifyMu minBounds toRq rejNTTPoly sampleInBall)
open VG.Proof.MlDsa (polyAt)
open VG.Proof.MlDsa.Verify (vZ vCt vHint aSeed common_bound verifyMu_rows verifyMu_norm verifyMu_hint_none
  verifyMu_rej_none verifyMu_ball_none verifyMu_mono bmax_left bmax_right normR_vZ_iff)
open VG.Proof.MlDsa.KeyGen (ifn)
open VG.Spec.Sha3 (bytesAt)

variable {kf : KeyForm}

/-- A piece keeps a fact about the entry state. -/
theorem pieceFrame {Pre : State → Prop} {Pub : State → State → Prop} {I J : State → State → Prop} {c : Prog isa}
    (h : Piece Pre Pub I J c) (F : State → Prop) :
    Piece Pre Pub (fun σ s => I σ s ∧ F σ) (fun σ s => J σ s ∧ F σ) c :=
  ⟨fun σ s hp ⟨hs, hf⟩ => WP.mono (h.ok σ s hp hs) fun _ h' => ⟨h', hf⟩,
    RelCT.mono h.tr (fun _ _ ⟨σ₁, σ₂, p₁, p₂, pub, i₁, i₂⟩ => ⟨σ₁, σ₂, p₁, p₂, pub, i₁.1, i₂.1⟩) fun _ _ h => h⟩

/-! ## The rest -/

section
variable {P : Prims} {S : Nat} (hP : VPrimsOk P S) {p : Params} (hF : VFacts p kf) {STK : Nat} (hS : S ≤ STK)
include hP hF hS

theorem compute_piece : RPiece p kf STK (KX p kf STK 0 false 0) (KE p kf STK) (compute P p) := by
  unfold compute
  refine Piece.seq (J := KX p kf STK p.ℓ false 0) ?_ ((nttC_piece hP hF hS).kernel.seq
    (Piece.seq (J := KX p kf STK p.ℓ true p.k) ?_ ((vhash_piece hF).kernel.seq (cmp_piece hF).kernel)))
  · refine Piece.mono (Piece.seqR (I := fun j => KX p kf STK j false 0) p.ℓ 0
      fun j _ hj => (nttZ_piece hP hF hS (by omega_using [hj])).kernel) (fun _ _ _ h => h) fun _ _ _ h => ?_
    simpa using h
  · refine Piece.mono (Piece.seqR (I := fun r => KY p kf STK r) p.k 0
      fun r _ hr => row_piece hP hF hS (by omega_using [hr])) (fun _ _ _ h => ?_) fun _ _ _ h => ?_
    · unfold KY; rw [ite_self]; exact h
    · rw [Nat.zero_add] at h
      have hk2 := hF.k2
      unfold KY at h; unfold KX
      split at h
      · exact h
      · rwa [show 2 * ((p.k + 1) / 2) = p.k by omega_using [hk2]]

end

/-! ## The result -/

/-- `verifyMu` of the inputs of a run from `σ`, with the bounds `b`. -/
abbrev vv (p : Params) (σ : State) (b : Bounds) : Option Bool := verifyMu p b (pkOf p σ) (muOf σ) (sgOf p σ)

/-- What the result `r` says of `verifyMu`, as `verifyContract` does. -/
abbrev VOut (p : Params) (σ : State) (r : BitVec 64) : Prop :=
  (r = 1 ∧ ∃ b, vv p σ b = some true) ∨ (r = 0 ∧ vv p σ minBounds ≠ some true)

/-- At the end, before the epilogue: the result in `r24`. -/
abbrev VFin (p : Params) (kf : KeyForm) (STK : Nat) (σ s : State) : Prop := VC p kf STK σ s ∧ VOut p σ (s.gpr .r24)

theorem false_ne {p : Params} {σ : State} {b : Bounds} (h : vv p σ b = some false) : vv p σ minBounds ≠ some true :=
  fun hm => by
    have e₁ := verifyMu_mono (bmax_left b minBounds).rejNTT (bmax_left b minBounds).ball h
    have e₂ := verifyMu_mono (bmax_right b minBounds).rejNTT (bmax_right b minBounds).ball hm
    rw [e₁] at e₂
    cases e₂

theorem ke_out {p : Params} (hF : VFacts p kf) {STK : Nat} {σ s : State} (h : KE p kf STK σ s)
    (hz : zOk p σ p.ℓ = true) : VFin p kf STK σ s := by
  obtain ⟨A', cc, hh, R, vc, e, hl, ⟨q, hR, hok, hbad⟩, r24⟩ := h
  refine ⟨vc, ?_⟩
  rw [r24, hR, flag_and]
  cases q with
  | false =>
    refine .inr ⟨rfl, ?_⟩
    rcases hbad rfl with ⟨r, c, hc, hd, hn'⟩ | hn'
    · show verifyMu p minBounds _ _ _ ≠ some true
      rw [verifyMu_rej_none minBounds _ _ e (show r < p.k by omega) hc hn']; nofun
    · show verifyMu p minBounds _ _ _ ≠ some true
      rw [verifyMu_ball_none minBounds _ _ e hn']; nofun
  | true =>
    obtain ⟨hA, hB⟩ := hok rfl
    obtain ⟨nA, hnA⟩ := common_bound (P := fun r n => ∀ c < p.ℓ, rejNTTPoly n (aSeed (pkOf p σ) r c) = some (A' r c))
      (fun _ _ _ hle h c hc => Proof.MlDsa.Verify.rejNTTPoly_mono hle (h c hc)) p.k fun r hr =>
        common_bound (P := fun c n => rejNTTPoly n (aSeed (pkOf p σ) r c) = some (A' r c))
          (fun _ _ _ hle h => Proof.MlDsa.Verify.rejNTTPoly_mono hle h) p.ℓ fun c hc => hA r c hc (.inl hr)
    obtain ⟨bB, hbB⟩ := hB
    obtain ⟨c, hc, hc'⟩ := Option.map_eq_some_iff.mp hbB
    have ev := verifyMu_rows p ⟨0, 0, nA, bB⟩ (pkOf p σ) (muOf σ) (sgOf p σ) e hl hnA hc
    have ew : ((List.range p.k).flatMap fun r => Spec.MlDsa.simpleBitPack
        (Proof.MlDsa.Verify.w1Row p (pkOf p σ) (sgOf p σ) A' (Spec.MlDsa.ntt cc) hh r)
        ((Spec.MlDsa.q - 1) / (2 * p.γ₂) - 1)) = w1Enc p σ A' cc hh := rfl
    rw [decide_eq_true ((normR_vZ_iff hF.nb.2 p hF.g1 _).mpr (of_decide_eq_true hz)), hc', Bool.true_and, ew] at ev
    by_cases hE : Spec.MlDsa.H (muOf σ ++ w1Enc p σ A' cc hh) p.ctildeLen = vCt p (sgOf p σ)
    · exact .inl ⟨by rw [decide_eq_true hE]; rfl, ⟨_, ev.trans (congrArg some (beq_iff_eq.mpr hE.symm))⟩⟩
    · exact .inr ⟨by rw [decide_eq_false hE]; rfl,
        false_ne (ev.trans (congrArg some (beq_eq_false_iff_ne.mpr (Ne.symm hE))))⟩

theorem flag_eq {b : Bool} (h : flag b = 0) : b = false := by
  cases b
  · rfl
  · exact absurd h (by decide)

/-! ## The body -/

section
variable {P : Prims} {S : Nat} (hP : VPrimsOk P S) {p : Params} (hF : VFacts p kf) {STK : Nat} (hS : S ≤ STK)
include hP hF hS

/-- The samplers and the rest, once `z` is small enough. -/
theorem inner_piece :
    RPiece p kf STK (V2 p kf STK p.ℓ) (VFin p kf STK) (ifOk (.seq (samples P p) (compute P p))) := by
  refine ifOk_piece (v := fun σ => flag (zOk p σ p.ℓ)) (fun _ _ _ h => h.r24) (fun σ₁ σ₂ _ _ pub => ?_)
    ?_ fun σ s _ h hv => ⟨h.vc, .inr ⟨h.r24.trans hv, ?_⟩⟩
  · have e : sgOf p σ₁ = sgOf p σ₂ := pub.1.2.2.2.2.2.2.2
    dsimp only [zOk]
    rw [e]
  · refine Piece.mono (pieceFrame ((samples_piece hP hF hS).kernel.seq (compute_piece hP hF hS)) fun σ => zOk p σ p.ℓ = true)
      (fun _ _ _ h => ⟨h, flag_ne.mp h.2⟩) fun _ _ _ ⟨h, hz⟩ => ke_out hF h hz
  · obtain ⟨hh, e, -⟩ := h.hint
    refine verifyMu_norm minBounds _ _ e fun hn => ?_
    have := flag_eq hv
    rw [zOk, decide_eq_false_iff_not] at this
    exact this ((normR_vZ_iff hF.nb.2 p hF.g1 _).mp hn)

omit hP hF hS in
theorem v1_v2 {σ s : State} (h : V1 p kf STK σ s) (hv : flag (hintOf p σ).isSome ≠ 0) : V2 p kf STK 0 σ s := by
  cases e : hintOf p σ with
  | none => rw [e] at hv; exact absurd rfl hv
  | some hh =>
    refine ⟨h.vc, ⟨hh, e, h.hint hh e⟩, fun _ h => absurd h (Nat.not_lt_zero _), ?_⟩
    rw [h.r24, e, show zOk p σ 0 = true from decide_eq_true fun _ h => absurd h (Nat.not_lt_zero _)]
    rfl

omit hP hF hS in
theorem v1_out {σ s : State} (h : V1 p kf STK σ s) (hv : flag (hintOf p σ).isSome = 0) : VFin p kf STK σ s := by
  refine ⟨h.vc, .inr ⟨h.r24.trans hv, ?_⟩⟩
  have e : hintOf p σ = none := Option.not_isSome_iff_eq_none.mp (by rw [flag_eq hv]; nofun)
  show verifyMu p minBounds _ _ _ ≠ some true
  rw [verifyMu_hint_none minBounds _ _ e]
  nofun

theorem body_piece : RPiece p kf STK (fun σ s => VC p kf STK σ s ∧ s.gpr .r24 = 1) (VFin p kf STK) (body P p) := by
  have hl := hF.l
  unfold body
  refine (hint_piece hP hF hS).kernel.seq (ifOk_piece (v := fun σ => flag (hintOf p σ).isSome) (fun _ _ _ h => h.r24)
    (fun σ₁ σ₂ _ _ pub => ?_) ?_ fun _ _ _ h hv => v1_out h hv)
  · have e : sgOf p σ₁ = sgOf p σ₂ := pub.1.2.2.2.2.2.2.2
    dsimp only [hintOf]
    rw [e]
  · refine Piece.seq (Piece.mono (Piece.seqR (I := fun j => V2 p kf STK j) p.ℓ 0
      fun j _ hj => (zOne_piece hP hF hS (by omega_using [hj])).kernel) (fun _ _ _ h => v1_v2 h.1 h.2) fun _ _ _ h => ?_)
      (inner_piece hP hF hS)
    rwa [Nat.zero_add] at h

end

/-! ## The return -/

theorem vepi_ok {p : Params} (hF : VFacts p kf) {STK : Nat} {σ s : State} (h : VFin p kf STK σ s) :
    WP isa (.block topEnd) s fun s' =>
      PPC64LE.target.abiPreserved σ s' ∧ (Spec.MlDsa.verifyContract p PPC64LE.abi STK).post σ s' := by
  obtain ⟨vc, hr⟩ := h
  have hs := vc.site
  have hscr := hF.scr
  have hk := hF.k
  have hin : ∀ o, 840 ≤ o → o + 8 ≤ 912 → InRegions (s.rd ++ s.wr) (vScr σ + BitVec.ofNat 64 o) 8 :=
    fun o h₁ h₂ => mem_rd_wr' (Lay.covers (L := vlay p kf STK σ) (o := o) (l := 8) (hs.cw 0 (by decide) (by decide))
      (by rw [vlay_size0]; omega_using [hscr, h₂]) _ _ ⟨_, List.mem_singleton_self _, Region.contains_self _ _⟩)
  refine WP.mono (topEnd_ok hs.r31 vc.sav hin vc.pres)
    fun s' ⟨pr, lr, r3, _, sp', _, _⟩ => ⟨⟨pr, sp'.trans vc.sp, lr⟩, ?_⟩
  sig_post [Spec.MlDsa.verifyContract, Spec.MlDsa.verifySig, PPC64LE.abi, PPC64LE.argRegs]
  rw [r3]
  rcases hr with ⟨e, h⟩ | ⟨e, h⟩ <;> rw [e]
  · exact .inl ⟨rfl, h⟩
  · exact .inr ⟨rfl, h⟩

theorem vepi_piece {p : Params} (hF : VFacts p kf) {STK : Nat} :
    VPiece p kf STK (VFin p kf STK)
      (fun σ s => PPC64LE.target.abiPreserved σ s ∧ (Spec.MlDsa.verifyContract p PPC64LE.abi STK).post σ s)
      (.block topEnd) :=
  ⟨fun _ _ _ h => vepi_ok hF h, vrel31 (fun _ _ h => h.1) (by taint_decide)⟩

/-! ## The function -/

theorem verify_piece {P : Prims} {S : Nat} (hP : VPrimsOk P S) {p : Params} (hF : VFacts p kf) {STK : Nat}
    (hS : S ≤ STK) (h48 : 48 ≤ STK) :
    RPiece p kf STK (fun σ s => s = σ)
      (fun σ s => PPC64LE.target.abiPreserved σ s ∧ (Spec.MlDsa.verifyContract p PPC64LE.abi STK).post σ s)
      (verify P p) :=
  (vpro_piece hF h48).kernel.seq ((body_piece hP hF hS).seq (vepi_piece hF).kernel)

/-! ## The kernel -/

/-- The precondition of `verifyWithRowsContract` with `K` bytes of stack. -/
structure KPre (p : Params) (kf : KeyForm) (K : Nat) (σ : State) : Prop where
  stk : K ≤ σ.sp.toNat
  rd : σ.rd = [reg (vPk σ) p.pkLen, reg (vMu σ) 64, reg (vSg σ) p.sigLen, reg (σ.gpr .r7) (σ.gpr .r8).toNat]
  wr : σ.wr = [reg (vScr σ) (scrLen p kf)]
  d_pc : (reg (vPk σ) p.pkLen).Disjoint (reg (vScr σ) (scrLen p kf))
  d_mc : (reg (vMu σ) 64).Disjoint (reg (vScr σ) (scrLen p kf))
  d_sc : (reg (vSg σ) p.sigLen).Disjoint (reg (vScr σ) (scrLen p kf))
  d_cx : (reg (vScr σ) (scrLen p kf)).Disjoint (reg (σ.gpr .r7) (σ.gpr .r8).toNat)
  b_p : (below σ.sp K).Disjoint (reg (vPk σ) p.pkLen)
  b_m : (below σ.sp K).Disjoint (reg (vMu σ) 64)
  b_s : (below σ.sp K).Disjoint (reg (vSg σ) p.sigLen)
  b_c : (below σ.sp K).Disjoint (reg (vScr σ) (scrLen p kf))
  b_x : (below σ.sp K).Disjoint (reg (σ.gpr .r7) (σ.gpr .r8).toNat)
  l_p : (⟨σ.sp + 16, 8⟩ : Region).Disjoint (reg (vPk σ) p.pkLen)
  l_m : (⟨σ.sp + 16, 8⟩ : Region).Disjoint (reg (vMu σ) 64)
  l_s : (⟨σ.sp + 16, 8⟩ : Region).Disjoint (reg (vSg σ) p.sigLen)
  l_c : (⟨σ.sp + 16, 8⟩ : Region).Disjoint (reg (vScr σ) (scrLen p kf))
  l_x : (⟨σ.sp + 16, 8⟩ : Region).Disjoint (reg (σ.gpr .r7) (σ.gpr .r8).toNat)
  f_p : (vPk σ).toNat + p.pkLen ≤ 2 ^ 64
  f_m : (vMu σ).toNat + 64 ≤ 2 ^ 64
  f_s : (vSg σ).toNat + p.sigLen ≤ 2 ^ 64
  f_c : (vScr σ).toNat + scrLen p kf ≤ 2 ^ 64
  f_x : (σ.gpr .r7).toNat + (σ.gpr .r8).toNat ≤ 2 ^ 64
  rows : RowsHeld p (Spec.MlDsa.pkDecode p (pkOf p σ)).1 (Spec.MlDsa.preparedPublicPolys p (pkOf p σ)) σ.mem
    (σ.gpr .r7) (σ.gpr .r8)
  key : kf = .matrix → σ.gpr .r8 ≠ 0

theorem kpre_of {p : Params} {k : Nat} {σ : State}
    (h : (Proof.MlDsa.verifyWithRowsContract p PPC64LE.abi (k + 1) kf).pre σ) : KPre p kf (k + 1) σ := by
  sig_pre [Proof.MlDsa.verifyWithRowsContract, Proof.MlDsa.verifyWithRowsSig, Spec.MlDsa.verifySig, PPC64LE.abi,
    PPC64LE.argRegs] at h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, l1, l2, l3, l4, l5, h12, h13, h14, h15, h16, h17, h18⟩ := h
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, l1, l2, l3, l4, l5, h12, h13, h14, h15, h16, h17, h18⟩

section
variable {p : Params} {STK : Nat} {σ : State} (h : KPre p kf (STK + 96) σ)
include h

theorem KPre.fit : STK + 96 < 2 ^ 64 := by have := h.stk; have := σ.sp.isLt; omega_arith

theorem KPre.b96 : Region.Sub (below σ.sp 96) (below σ.sp (STK + 96)) := below_sub (by omega_using []) h.fit

theorem KPre.bSTK : Region.Sub (below (kSt .r7 .r8 σ).sp STK) (below σ.sp (STK + 96)) := by
  rw [kSt_sp]
  intro x hx
  simp only [Region.Contains] at hx ⊢
  have := h.fit; have := h.stk
  bv_omega

/-- Bytes apart from the stack are as on entry, in the state verification starts in. -/
theorem KPre.bytes {a : Addr} {l : Nat} (hd : (below σ.sp (STK + 96)).Disjoint (reg a l)) (hl : l ≤ 2 ^ 64) :
    bytesAt (kSt .r7 .r8 σ).mem a l = bytesAt σ.mem a l :=
  Proof.MlKem.bytesAt_frame (kSt_mem σ) (fun r hr => by
    rw [List.mem_singleton] at hr; subst hr
    exact (hd.sub_left h.b96).symm) hl

theorem kSt_inputs : pkOf p (kSt .r7 .r8 σ) = pkOf p σ ∧ muOf (kSt .r7 .r8 σ) = muOf σ ∧
    sgOf p (kSt .r7 .r8 σ) = sgOf p σ := by
  simp only [pkOf, muOf, sgOf, vPk, vMu, vSg, kSt_gpr σ (show Reg.r3 ≠ .r14 by decide) (by decide),
    kSt_gpr σ (show Reg.r4 ≠ .r14 by decide) (by decide), kSt_gpr σ (show Reg.r5 ≠ .r14 by decide) (by decide)]
  exact ⟨h.bytes h.b_p (by have := h.f_p; omega_using [this]), h.bytes h.b_m (by decide), h.bytes h.b_s (by have := h.f_s; omega_using [this])⟩

/-- The state verification starts in satisfies `RPre`. -/
theorem kSt_rpre : RPre p kf STK (kSt .r7 .r8 σ) := by
  have e3 := kSt_gpr (a := .r7) (b := .r8) σ (r := .r3) (by decide) (by decide)
  have e4 := kSt_gpr (a := .r7) (b := .r8) σ (r := .r4) (by decide) (by decide)
  have e5 := kSt_gpr (a := .r7) (b := .r8) σ (r := .r5) (by decide) (by decide)
  have e6 := kSt_gpr (a := .r7) (b := .r8) σ (r := .r6) (by decide) (by decide)
  have e14 : (kSt .r7 .r8 σ).gpr .r14 = σ.gpr .r7 := kSt_r14 σ
  have e15 : (kSt .r7 .r8 σ).gpr .r15 = σ.gpr .r8 := kSt_r15 σ
  have bs := h.bSTK
  have hstk : STK ≤ (kSt .r7 .r8 σ).sp.toNat := by
    rw [kSt_sp]; have := h.stk; have := h.fit; bv_omega
  obtain ls : Region.Sub ⟨(kSt .r7 .r8 σ).sp + 16, 8⟩ (below σ.sp (STK + 96)) := by
    rw [kSt_sp]; exact slot_sub_below σ.sp (b := 96) (by decide) (by omega_using [])
  refine ⟨⟨hstk, ⟨[reg (σ.gpr .r7) (σ.gpr .r8).toNat], ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;>
    simp only [vPk, vMu, vSg, vScr, e3, e4, e5, e6, e14, e15, kSt_rd, kSt_wr]
  · rw [h.rd]; rfl
  · exact h.wr
  · exact h.d_pc
  · exact h.d_mc
  · exact h.d_sc
  · exact h.b_p.sub_left bs
  · exact h.b_m.sub_left bs
  · exact h.b_s.sub_left bs
  · exact h.b_c.sub_left bs
  · exact h.b_p.sub_left ls
  · exact h.b_m.sub_left ls
  · exact h.b_s.sub_left ls
  · exact h.b_c.sub_left ls
  · exact h.f_p
  · exact h.f_m
  · exact h.f_s
  · exact h.f_c
  · rcases h.rows with h0 | ⟨hl, hc⟩
    · exact .inl h0
    · refine .inr ⟨hl, ?_⟩
      rw [kSt_inputs h |>.1]
      exact (Rows.public hc).congr (by rw [← hl]; exact h.bytes h.b_x (by have := h.f_x; omega_using [this]))
  · rw [h.rd]; simp
  · exact h.d_cx.symm
  · exact h.b_x.symm.sub_right bs
  · exact h.b_x.sub_left ls
  · exact h.f_x
  · intro h0
    cases kf
    · rfl
    · exact absurd h0 (h.key rfl)

end

/-- The public data of two kernels' entry states give `rPub` of the states
verification starts in. -/
theorem kSt_rpub {p : Params} {STK : Nat} {σ₁ σ₂ : State} (h₁ : KPre p kf (STK + 96) σ₁) (h₂ : KPre p kf (STK + 96) σ₂)
    (hpub : (Proof.MlDsa.verifyWithRowsContract p PPC64LE.abi (STK + 96) kf).pub σ₁ σ₂) :
    rPub p (kSt .r7 .r8 σ₁) (kSt .r7 .r8 σ₂) := by
  sig_pub [Proof.MlDsa.verifyWithRowsContract, Proof.MlDsa.verifyWithRowsSig, Spec.MlDsa.verifySig, PPC64LE.abi,
    PPC64LE.argRegs] at hpub
  obtain ⟨hsp, hl, h3, h4, h5, h6, h7, h8⟩ := hpub
  obtain ⟨e12, e3⟩ := List.append_inj (Proof.MlDsa.KeyGen.leakBytes_inj hl)
    (by simp only [List.length_append, Proof.MlKem.bytesAt_length])
  obtain ⟨e1, e2⟩ := List.append_inj e12 (by simp only [Proof.MlKem.bytesAt_length])
  have g : ∀ {r : Reg}, r ≠ .r14 → r ≠ .r15 → σ₁.gpr r = σ₂.gpr r →
      (kSt .r7 .r8 σ₁).gpr r = (kSt .r7 .r8 σ₂).gpr r := fun a b e => by
    rw [kSt_gpr σ₁ a b, kSt_gpr σ₂ a b, e]
  obtain ⟨k₁, m₁, r₁⟩ := kSt_inputs h₁
  obtain ⟨k₂, m₂, r₂⟩ := kSt_inputs h₂
  refine ⟨⟨by rw [kSt_sp, kSt_sp, hsp], g (by decide) (by decide) h3, g (by decide) (by decide) h4,
    g (by decide) (by decide) h5, g (by decide) (by decide) h6, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [k₁, k₂]; exact e1
  · rw [m₁, m₂]; exact e2
  · rw [r₁, r₂]; exact e3
  · rw [kSt_r14, kSt_r14, h7]
  · rw [kSt_r15, kSt_r15, h8]

/-- `Verified`, but for a state that satisfies the precondition: the entries, which are verified, need none of the
kernel's. -/
def KernelOk (c : Prog isa) (k : Contract isa) : Prop :=
  (∀ s, k.pre s → ∃ t s', Exec isa c s t s' ∧ PPC64LE.target.abiPreserved s s' ∧ k.post s s') ∧
    ConstantTime isa k.pre k.pub c

/-- `vg_mldsa*_verify_with_rows` of the parameter set `p` meets its
contract with `S + 96` bytes of stack (the 96 of its frames), for any
verified implementations `P` of the primitives it calls with at most `S`
bytes of stack, `S` at least the 48 bytes the sponge needs, and
verification's frames within `S` bytes. -/
theorem withRows_ok {P : Prims} {S : Nat} (hP : VPrimsOk P S) (h48 : 48 ≤ S)
    (p : Spec.MlDsa.Params) (hp3 : p = Spec.MlDsa.mlDsa44 ∨ p = Spec.MlDsa.mlDsa65 ∨ p = Spec.MlDsa.mlDsa87)
    (hd : sdepth (verify P p) ≤ S) : KernelOk (withRows P p) (Proof.MlDsa.verifyWithRowsContract p PPC64LE.abi (S + 96) kf) := by
  have hF := vfacts (kf := kf) hp3
  have hv := verify_piece hP hF (Nat.le_refl S) h48
  have body (σ : State) (hk : KPre p kf (S + 96) σ) := hv.ok _ _ (kSt_rpre hk) rfl
  have hd96 (σ : State) (hk : KPre p kf (S + 96) σ) : ∀ X ∈ σ.wr, (below σ.sp 96).Disjoint X := fun X hX => by
    rw [hk.wr] at hX
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
    rcases hX with rfl
    exact hk.b_c.sub_left hk.b96
  have hn (σ : State) (hk : KPre p kf (S + 96) σ) : sdepth (verify P p) + 96 < 2 ^ 64 := by have := hk.fit; omega_using [hd, this]
  refine ⟨fun σ hs => ?_, fun s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hpub e₁ e₂ => ?_⟩
  · have hk := kpre_of (k := S + 95) hs
    refine WP.mono (kernel_wp (a := .r7) (b := .r8) (by decide) (by decide) (by decide)
      (by have := hk.stk; omega_using [this]) (hd96 σ hk) (hn σ hk)
      (R := fun _ r => (r.setWidth 32 = 1 ∧ ∃ b, vv p σ b = some true) ∨
        (r.setWidth 32 = 0 ∧ vv p σ Spec.MlDsa.minBounds ≠ some true))
      (WP.mono (body σ hk) fun s' ⟨ha, hq⟩ => ⟨ha, ?_⟩) (fun _ _ _ _ h => h)) fun s' ⟨ha, hq⟩ => ⟨ha, ?_⟩
    · generalize hτ : kSt .r7 .r8 σ = τ at hq
      sig_post [Spec.MlDsa.verifyContract, Spec.MlDsa.verifySig, PPC64LE.abi, PPC64LE.argRegs] at hq
      subst hτ
      obtain ⟨k₁, m₁, r₁⟩ := kSt_inputs hk
      simp only [pkOf, muOf, sgOf, vPk, vMu, vSg, kSt_gpr σ (show Reg.r3 ≠ .r14 by decide) (by decide),
        kSt_gpr σ (show Reg.r4 ≠ .r14 by decide) (by decide), kSt_gpr σ (show Reg.r5 ≠ .r14 by decide) (by decide)]
        at k₁ m₁ r₁
      rw [kSt_gpr σ (show Reg.r3 ≠ .r14 by decide) (by decide), kSt_gpr σ (show Reg.r4 ≠ .r14 by decide) (by decide),
        kSt_gpr σ (show Reg.r5 ≠ .r14 by decide) (by decide)] at hq
      rw [k₁, m₁, r₁] at hq
      exact hq
    · sig_post [Proof.MlDsa.verifyWithRowsContract, Proof.MlDsa.verifyWithRowsSig, Spec.MlDsa.verifySig,
        PPC64LE.abi, PPC64LE.argRegs]
      exact hq
  · have k₁ := kpre_of (k := S + 95) h₁
    have k₂ := kpre_of (k := S + 95) h₂
    refine (kernel_tr (a := .r7) (b := .r8) (by decide) (by decide) (by decide)
      (P := fun x y => KPre p kf (S + 96) x ∧ KPre p kf (S + 96) y ∧
        (Proof.MlDsa.verifyWithRowsContract p PPC64LE.abi (S + 96) kf).pub x y)
      (fun x y ⟨_, _, hp⟩ => by
        sig_pub [Proof.MlDsa.verifyWithRowsContract, Proof.MlDsa.verifyWithRowsSig, Spec.MlDsa.verifySig,
          PPC64LE.abi, PPC64LE.argRegs] at hp
        exact hp.1)
      (fun x y ⟨a, b, _⟩ => ⟨by have := a.stk; omega_using [this], by have := b.stk; omega_using [this], hd96 x a, hd96 y b⟩) (hn s₁ k₁)
      (fun x y ⟨a, b, _⟩ => ⟨⟨_, body x a⟩, ⟨_, body y b⟩⟩)
      (RelCT.mono hv.tr (fun u v ⟨x, y, ⟨a, b, hp⟩, eu, ev⟩ => by
        subst eu ev; exact ⟨_, _, kSt_rpre a, kSt_rpre b, kSt_rpub a b hp, rfl, rfl⟩) fun _ _ h => h)
      s₁ s₂ t₁ t₂ s₁' s₂' ⟨k₁, k₂, hpub⟩ e₁ e₂).1

end VG.Proof.MlDsa.PPC64LE.Verify
