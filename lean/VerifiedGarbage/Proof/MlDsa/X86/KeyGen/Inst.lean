module

public import VerifiedGarbage.Proof.MlDsa.X86.KeyGen.Seeds
public import VerifiedGarbage.Proof.Framework.X86.KeepFp
import VerifiedGarbage.Proof.MlDsa.X86.KeyGen.NoSp
import VerifiedGarbage.Proof.MlDsa.X86.KeyGen.Prim
import VerifiedGarbage.Proof.Framework.Sig
import VerifiedGarbage.Proof.Framework.Contract
public import VerifiedGarbage.Impl.MlDsa.X86.KeyGen.Inst
import VerifiedGarbage.Proof.MlDsa.X86.Arith.NttInv
import VerifiedGarbage.Proof.MlDsa.X86.Arith.Mul
import VerifiedGarbage.Proof.MlDsa.X86.Arith.Ntt
public import VerifiedGarbage.Proof.MlDsa.X86.Sample.RejNtt
import VerifiedGarbage.Proof.MlDsa.X86.Pack.BitPack
import VerifiedGarbage.Proof.Sha3.X86.Lit
public import VerifiedGarbage.Proof.MlDsa.X86.Round.Bits
import VerifiedGarbage.Proof.Framework.NativeTaintCore
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.MlDsa.X86.Round.Bits
meta import VerifiedGarbage.Proof.Framework.NativeTaintCore
meta import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.Framework.X86.NativeHintData
import VerifiedGarbage.Proof.MlDsa.Arith.Mem
meta import VerifiedGarbage.Proof.MlDsa.Arith.Mem
public import VerifiedGarbage.Impl.MlDsa.X86.Sample.RejBounded
import VerifiedGarbage.Proof.MlKem.X86.Common
import VerifiedGarbage.Proof.Framework.TacticTemplate
meta import VerifiedGarbage.Proof.MlDsa.X86.Sample.RejNtt
meta import VerifiedGarbage.Impl.MlDsa.X86.Sample.RejBounded
meta import VerifiedGarbage.Proof.MlKem.X86.Common
meta import VerifiedGarbage.Proof.Framework.TacticTemplate
public import VerifiedGarbage.Proof.MlDsa.Sample.HalfByte
meta import VerifiedGarbage.Proof.MlDsa.Sample.HalfByte
import VerifiedGarbage.Proof.MlDsa.X86.KeyGen.Samp
import VerifiedGarbage.Proof.MlDsa.DecideAt
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.MlKem.KPke
import VerifiedGarbage.Proof.Sha256.X86.Lit
meta import VerifiedGarbage.Proof.MlDsa.X86.KeyGen.NoSp
meta import VerifiedGarbage.Proof.MlDsa.X86.KeyGen.Samp
meta import VerifiedGarbage.Proof.MlDsa.X86.KeyGen.Seeds
meta import VerifiedGarbage.Proof.MlDsa.DecideAt
meta import VerifiedGarbage.Proof.Framework.KernelRfl
meta import VerifiedGarbage.Proof.MlKem.KPke
meta import VerifiedGarbage.Proof.Sha256.X86.Lit
meta import VerifiedGarbage.Proof.Sha3.X86.Lit
import VerifiedGarbage.Proof.MlKem.X86.TopLocal
meta import VerifiedGarbage.Proof.MlKem.X86.TopLocal
import VerifiedGarbage.Proof.MlDsa.KeyGen.Poly
import VerifiedGarbage.Proof.MlKem.X86.Pack
public import VerifiedGarbage.Proof.MlDsa.Contract
public import VerifiedGarbage.Proof.MlDsa.KeyGen.Rest
meta import VerifiedGarbage.Proof.MlDsa.KeyGen.Rest
meta import VerifiedGarbage.Proof.MlDsa.X86.KeyGen.Prim
meta import VerifiedGarbage.Proof.MlDsa.KeyGen.Poly
meta import VerifiedGarbage.Proof.MlKem.X86.Pack
meta import VerifiedGarbage.Proof.MlDsa.Contract

/-! ### `MlDsa.X86.KeyGen.Top`, which only this module used -/

section

/-! ### `MlDsa.X86.KeyGen.RestRow`, which only this module used -/

section

/-! ### `MlDsa.X86.KeyGen.RestPack`, which this module and modules that import it used -/

section

/-! ### `MlDsa.X86.KeyGen.RestBase`, which this module and modules that import it used -/

section

/-!
# ML-DSA key generation on x86 (32-bit): after the samplers

Once the samplers of `s₁ ‖ s₂` are done, with it in memory as `S`, the rest of
the function computes the keys from it and `Â`, as `A`, whatever they are
(`Good`) (`KR`): after the copies of `ρ` and `K` (`copies_piece`), the first
`np` entries of `s₁ ‖ s₂` packed to `sk`, the first `nj` of `s₁` in the NTT
domain, the first `nr` rows of `t` packed to `pk` and `sk`, and the first `nw`
entries of row `nr` of `Â` sampled.
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86.KeyGen

open VG VG.X86 VG.Impl.MlKem.X86
open VG.Proof.MlKem.X86 VG.Proof.MlKem.X86.Top
open VG.Impl.MlDsa.X86.KeyGen
open VG.Spec.MlDsa (Params Poly IPoly toRq ntt bitPack simpleBitPack keyGenSeeds)
open VG.Proof.MlDsa (polyAt coeffAt Reduced PolyIs)
open VG.Proof.MlDsa.KeyGen (tK t1K t0K Small Good)
open VG.Spec.Sha3 (bytesAt)

/-- After the samplers: the keys from `A` and `S`, so far. -/
structure KR (p : Params) (A : Nat → Poly) (S : Nat → IPoly) (np nj nr nw : Nat)
    (s₀ s : State) : Prop where
  kb : KB p s₀ s
  good : Good p (xiOf s₀) (p.ℓ * nr + nw) (p.ℓ + p.k) A S (accV s₀ s)
  small : ∀ r < p.ℓ + p.k, Small p.η (S r)
  aS : ∀ j < nw, PolyIs s.mem (Buf.addr s₀ (wB p j)) (A (p.ℓ * nr + j))
  s2 : ∀ i < p.k, PolyIs s.mem (Buf.addr s₀ (sB (p.ℓ + i))) (toRq (S (p.ℓ + i)))
  s1 : ∀ j < p.ℓ, PolyIs s.mem (Buf.addr s₀ (sB j)) (if j < nj then ntt (toRq (S j)) else toRq (S j))
  pk0 : bytesAt s.mem (Buf.addr s₀ ⟨1, 0, 32⟩) 32 = rhoOf p s₀
  sk0 : bytesAt s.mem (Buf.addr s₀ ⟨2, 0, 32⟩) 32 = rhoOf p s₀
  sk1 : bytesAt s.mem (Buf.addr s₀ ⟨2, 32, 32⟩) 32 = kOf p s₀
  packs : ∀ r < np, bytesAt s.mem (Buf.addr s₀ ⟨2, 128 + lenS p * r, lenS p⟩) (lenS p) = bitPack (S r) p.η p.η
  rows : ∀ i < nr, bytesAt s.mem (Buf.addr s₀ ⟨1, 32 + 320 * i, 320⟩) 320 = simpleBitPack (t1K p A S i) 1023 ∧
    bytesAt s.mem (Buf.addr s₀ ⟨2, oT0 p + 416 * i, 416⟩) 416 = bitPack (t0K p A S i) 4095 4096

theorem KR.ctx {p : Params} {A : Nat → Poly} {S : Nat → IPoly} {np nj nr nw : Nat} {s₀ s : State}
    (h : KR p A S np nj nr nw s₀ s) : Ctx (YK p) s₀ s := h.kb.ctx

/-- The buffers of `KR` but the polynomials of `s₁` and the AND of the results apart from `bs`. -/
structure SafeM (p : Params) (np nr nw : Nat) (bs : List Buf) : Prop where
  kb : safeKB p bs = true
  aS : ∀ j < nw, (YK p).apart (wB p j) bs = true
  s2 : ∀ i < p.k, (YK p).apart (sB (p.ℓ + i)) bs = true
  pk0 : (YK p).apart ⟨1, 0, 32⟩ bs = true
  sk0 : (YK p).apart ⟨2, 0, 32⟩ bs = true
  sk1 : (YK p).apart ⟨2, 32, 32⟩ bs = true
  packs : ∀ r < np, (YK p).apart ⟨2, 128 + lenS p * r, lenS p⟩ bs = true
  rows : ∀ i < nr, (YK p).apart ⟨1, 32 + 320 * i, 320⟩ bs = true ∧ (YK p).apart ⟨2, oT0 p + 416 * i, 416⟩ bs = true

/-- The buffers of `KR` but the polynomials of `s₁` apart from `bs`. -/
structure SafeR (p : Params) (np nr nw : Nat) (bs : List Buf) : Prop extends SafeM p np nr nw bs where
  acc : (YK p).apart (sb oACC 4) bs = true

/-- Proves a `SafeM`, with the facts of the parameter set `hF`: each check decided for each
parameter set if it can be (`layd`). -/
tactic_template "safeM " hF:term:max : tactic => `(tactic| (
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> (try refine ⟨?_, ?_⟩) <;> first | layd | layp $hF []))

theorem apart_append {Y : Lay} {b : Buf} {bs₁ bs₂ : List Buf} (h₁ : Y.apart b bs₁ = true)
    (h₂ : Y.apart b bs₂ = true) : Y.apart b (bs₁ ++ bs₂) = true := by
  simp only [Lay.apart, List.all_append, Bool.and_eq_true] at *
  exact ⟨h₁.1, h₁.2, h₂.2⟩

theorem safeKB_append {p : Params} {bs₁ bs₂ : List Buf} (h₁ : safeKB p bs₁ = true) (h₂ : safeKB p bs₂ = true) :
    safeKB p (bs₁ ++ bs₂) = true := by
  simp only [safeKB, Bool.and_eq_true] at *
  obtain ⟨⟨⟨a, b⟩, c⟩, d⟩ := h₁
  obtain ⟨⟨⟨a', b'⟩, c'⟩, d'⟩ := h₂
  exact ⟨⟨⟨apart_append a a', apart_append b b'⟩, apart_append c c'⟩, apart_append d d'⟩

/-- `SafeM` of two lists of buffers, for both. -/
theorem SafeM.append {p : Params} {np nr nw : Nat} {bs₁ bs₂ : List Buf} (h₁ : SafeM p np nr nw bs₁)
    (h₂ : SafeM p np nr nw bs₂) : SafeM p np nr nw (bs₁ ++ bs₂) :=
  ⟨safeKB_append h₁.kb h₂.kb, fun e he => apart_append (h₁.aS e he) (h₂.aS e he),
    fun i hi => apart_append (h₁.s2 i hi) (h₂.s2 i hi), apart_append h₁.pk0 h₂.pk0, apart_append h₁.sk0 h₂.sk0,
    apart_append h₁.sk1 h₂.sk1, fun r hr => apart_append (h₁.packs r hr) (h₂.packs r hr),
    fun i hi => ⟨apart_append (h₁.rows i hi).1 (h₂.rows i hi).1, apart_append (h₁.rows i hi).2 (h₂.rows i hi).2⟩⟩

/-- `SafeR` of two lists of buffers, for both. -/
theorem SafeR.append {p : Params} {np nr nw : Nat} {bs₁ bs₂ : List Buf} (h₁ : SafeR p np nr nw bs₁)
    (h₂ : SafeR p np nr nw bs₂) : SafeR p np nr nw (bs₁ ++ bs₂) :=
  ⟨h₁.toSafeM.append h₂.toSafeM, apart_append h₁.acc h₂.acc⟩

/-! `SafeR` of one buffer, proved once for any buffer: each check is about the
buffer and one other, apart from it or in another argument. -/

theorem apart_one_same {Y : Lay} {b c : Buf} (hb : Y.ok b = true) (hc : Y.ok c = true) (ha : b.arg = c.arg)
    (h : b.off + b.len ≤ c.off ∨ c.off + c.len ≤ b.off) : Y.apart b [c] = true := by
  simp only [Lay.apart, Lay.sep, List.all_cons, List.all_nil, hb, hc, ha, ↓reduceIte, Bool.true_and,
    Bool.and_true, Bool.or_eq_true, decide_eq_true_eq]
  exact h

theorem apart_one_diff {Y : Lay} {b c : Buf} (hb : Y.ok b = true) (hc : Y.ok c = true) (ha : b.arg ≠ c.arg)
    (hw : Y.awr c.arg = true) : Y.apart b [c] = true := by
  simp only [Lay.apart, Lay.sep, List.all_cons, List.all_nil, hb, hc, ha, ↓reduceIte, hw, Bool.or_true,
    Bool.and_true]

theorem ykOk {p : Params} {a o l : Nat} (ha : a < 4) (hl : 0 < l) (h : o + l ≤ (YK p).alen a) :
    (YK p).ok ⟨a, o, l⟩ = true := by
  simp only [Lay.ok, YK_n, ha, hl, h, decide_true, Bool.and_self]

/-- Closes the arithmetic of a check of one buffer, in each case of `η` if it needs it. -/
tactic_template "safe1 " hF:term:max : tactic => `(tactic| (
                   try simp only [VG.Impl.MlDsa.X86.KeyGen.oACC, VG.Impl.MlDsa.X86.KeyGen.oP, VG.Impl.MlDsa.X86.KeyGen.oT0]
                   first
                     | omega_arith
                     | rcases ($hF).eta with ⟨_, e⟩ | ⟨_, e⟩ <;> simp only [e] at * <;> omega_arith))

/-- A buffer of `scratch` apart from the accumulator, the seeds, the row of `Â` and `s₂`. -/
theorem SafeR.sc {p : Params} (hF : PFacts p) {np nr nw : Nat} (hnp : np ≤ p.ℓ + p.k) (hnr : nr ≤ p.k)
    {o l : Nat}
    (h0 : 0 < l) (h1 : o + l ≤ oACC ∨ (oSA + 32 ≤ o ∧ o + l ≤ oSB) ∨ oSB + 66 ≤ o)
    (h2 : o + l ≤ oP p.ℓ ∨ (oP (p.ℓ + p.k) ≤ o ∧ o + l ≤ oP (p.ℓ + p.k + 3)) ∨ oP (p.ℓ + p.k + 3 + nw) ≤ o)
    (h3 : o + l ≤ scrLen p) (hnw : nw ≤ p.ℓ := by omega_arith) : SafeR p np nr nw [sb o l] := by
  have hk := hF.k; have hl := hF.l
  have hs : 1024 * (p.k + p.ℓ + 27) ≤ scrLen p := by have := hF.sw; simp only [scrLen]; omega_arith
  have hpk := hF.pk; have hsk := hF.sk
  simp only [oT0] at hsk
  simp only [oACC, oSA, oSB, oP] at h1 h2
  have hc : (YK p).ok (sb o l) = true := ykOk (by decide) h0 h3
  have same : ∀ {o' l' : Nat}, 0 < l' → o' + l' ≤ scrLen p → (o' + l' ≤ o ∨ o + l ≤ o') →
      (YK p).apart (sb o' l') [sb o l] = true :=
    fun hl' h hs => apart_one_same (ykOk (by decide) hl' h) hc rfl hs
  have d1 : ∀ {o' l' : Nat}, 0 < l' → o' + l' ≤ p.pkLen → (YK p).apart ⟨1, o', l'⟩ [sb o l] = true :=
    fun hl' h => apart_one_diff (ykOk (by decide) hl' h) hc (by dsimp only; decide) rfl
  have d2 : ∀ {o' l' : Nat}, 0 < l' → o' + l' ≤ p.skLen → (YK p).apart ⟨2, o', l'⟩ [sb o l] = true :=
    fun hl' h => apart_one_diff (ykOk (by decide) hl' h) hc (by dsimp only; decide) rfl
  have kb : safeKB p [sb o l] = true := by
    simp only [safeKB, Bool.and_eq_true]
    refine ⟨⟨⟨same (by decide) ?_ ?_, same (by decide) ?_ ?_⟩, same (by decide) ?_ ?_⟩, same (by decide) ?_ ?_⟩
    all_goals simp only [oHX, oSA, oSB]; omega_arith
  refine ⟨⟨kb, fun e he => same (by decide) ?_ ?_, fun i hi => same (by decide) ?_ ?_,
    d1 (by decide) ?_, d2 (by decide) ?_, d2 (by decide) ?_, fun r hr => d2 ?_ ?_,
    fun i hi => ⟨d1 (by decide) ?_, d2 (by decide) ?_⟩⟩, same (by decide) ?_ ?_⟩
  all_goals safe1 hF

/-- A buffer of `pk` after the rows so far. -/
theorem SafeR.pk {p : Params} (hF : PFacts p) {np nr nw : Nat} (hnp : np ≤ p.ℓ + p.k) (hnr : nr ≤ p.k)
    {o l : Nat}
    (h0 : 0 < l) (h1 : 32 + 320 * nr ≤ o) (h2 : o + l ≤ p.pkLen)
    (hnw : nw ≤ p.ℓ := by omega_arith) : SafeR p np nr nw [⟨1, o, l⟩] := by
  have hk := hF.k; have hl := hF.l
  have hs : 1024 * (p.k + p.ℓ + 27) ≤ scrLen p := by have := hF.sw; simp only [scrLen]; omega_arith
  have hpk := hF.pk; have hsk := hF.sk
  simp only [oT0] at hsk
  have hc : (YK p).ok ⟨1, o, l⟩ = true := ykOk (by decide) h0 h2
  have sc : ∀ {o' l' : Nat}, 0 < l' → o' + l' ≤ scrLen p → (YK p).apart (sb o' l') [⟨1, o, l⟩] = true :=
    fun hl' h => apart_one_diff (ykOk (by decide) hl' h) hc (by dsimp only; decide) rfl
  have same : ∀ {o' l' : Nat}, 0 < l' → o' + l' ≤ p.pkLen → (o' + l' ≤ o ∨ o + l ≤ o') →
      (YK p).apart ⟨1, o', l'⟩ [⟨1, o, l⟩] = true :=
    fun hl' h hs => apart_one_same (ykOk (by decide) hl' h) hc rfl hs
  have d2 : ∀ {o' l' : Nat}, 0 < l' → o' + l' ≤ p.skLen → (YK p).apart ⟨2, o', l'⟩ [⟨1, o, l⟩] = true :=
    fun hl' h => apart_one_diff (ykOk (by decide) hl' h) hc (by dsimp only; decide) rfl
  have kb : safeKB p [⟨1, o, l⟩] = true := by
    simp only [safeKB, Bool.and_eq_true]
    refine ⟨⟨⟨sc (by decide) ?_, sc (by decide) ?_⟩, sc (by decide) ?_⟩, sc (by decide) ?_⟩
    all_goals simp only [oHX, oSA, oSB]; omega_arith
  refine ⟨⟨kb, fun e he => sc (by decide) ?_, fun i hi => sc (by decide) ?_,
    same (by decide) ?_ ?_, d2 (by decide) ?_, d2 (by decide) ?_, fun r hr => d2 ?_ ?_,
    fun i hi => ⟨same (by decide) ?_ ?_, d2 (by decide) ?_⟩⟩, sc (by decide) ?_⟩
  all_goals safe1 hF

/-- A buffer of `sk` after `ρ` and `K`, apart from the entries packed and the rows so far. -/
theorem SafeR.sk {p : Params} (hF : PFacts p) {np nr nw : Nat} (hnp : np ≤ p.ℓ + p.k) (hnr : nr ≤ p.k)
    {o l : Nat}
    (h0 : 0 < l) (h1 : 64 ≤ o) (hp : o + l ≤ 128 ∨ 128 + lenS p * np ≤ o) (hr : o + l ≤ oT0 p ∨ oT0 p + 416 * nr ≤ o)
    (h2 : o + l ≤ p.skLen) (hnw : nw ≤ p.ℓ := by omega_arith) : SafeR p np nr nw [⟨2, o, l⟩] := by
  have hk := hF.k; have hl := hF.l
  have hs : 1024 * (p.k + p.ℓ + 27) ≤ scrLen p := by have := hF.sw; simp only [scrLen]; omega_arith
  have hpk := hF.pk; have hsk := hF.sk
  have hc : (YK p).ok ⟨2, o, l⟩ = true := ykOk (by decide) h0 h2
  simp only [oT0] at hsk hr
  have sc : ∀ {o' l' : Nat}, 0 < l' → o' + l' ≤ scrLen p → (YK p).apart (sb o' l') [⟨2, o, l⟩] = true :=
    fun hl' h => apart_one_diff (ykOk (by decide) hl' h) hc (by dsimp only; decide) rfl
  have d1 : ∀ {o' l' : Nat}, 0 < l' → o' + l' ≤ p.pkLen → (YK p).apart ⟨1, o', l'⟩ [⟨2, o, l⟩] = true :=
    fun hl' h => apart_one_diff (ykOk (by decide) hl' h) hc (by dsimp only; decide) rfl
  have same : ∀ {o' l' : Nat}, 0 < l' → o' + l' ≤ p.skLen → (o' + l' ≤ o ∨ o + l ≤ o') →
      (YK p).apart ⟨2, o', l'⟩ [⟨2, o, l⟩] = true :=
    fun hl' h hs => apart_one_same (ykOk (by decide) hl' h) hc rfl hs
  have kb : safeKB p [⟨2, o, l⟩] = true := by
    simp only [safeKB, Bool.and_eq_true]
    refine ⟨⟨⟨sc (by decide) ?_, sc (by decide) ?_⟩, sc (by decide) ?_⟩, sc (by decide) ?_⟩
    all_goals simp only [oHX, oSA, oSB]; omega_arith
  refine ⟨⟨kb, fun e he => sc (by decide) ?_, fun i hi => sc (by decide) ?_,
    d1 (by decide) ?_, same (by decide) ?_ ?_, same (by decide) ?_ ?_, fun r hr => same ?_ ?_ ?_,
    fun i hi => ⟨d1 (by decide) ?_, same (by decide) ?_ ?_⟩⟩, sc (by decide) ?_⟩
  all_goals safe1 hF

/-- A piece that writes `bs` keeps `KR`, for any `A'` with the same rows so far. -/
theorem KR.keepA {p : Params} {A A' : Nat → Poly} {S : Nat → IPoly} {np nj nr nw : Nat} {s₀ s s' : State}
    (h : KR p A S np nj nr nw s₀ s) (hp : TPre (YK p) s₀) {bs : List Buf} {N : Nat} (hN : N + 16 ≤ 96)
    (hs : SafeM p np nr nw bs) (hs1 : ∀ j < p.ℓ, (YK p).apart (sB j) bs = true)
    (fr : Frame (FR s₀ bs N) s.mem s'.mem) (h' : Ctx (YK p) s₀ s')
    (old : ∀ j < nw, A (p.ℓ * nr + j) = A' (p.ℓ * nr + j)) (hrow : ∀ i < nr, tK p A S i = tK p A' S i)
    (hG : Good p (xiOf s₀) (p.ℓ * nr + nw) (p.ℓ + p.k) A' S (accV s₀ s')) : KR p A' S np nj nr nw s₀ s' where
  kb := h.kb.keep hp hN hs.kb fr h'
  good := hG
  small := h.small
  aS j hj := by rw [← old j hj]; exact keepPolyD hp hN (hs.aS j hj) fr (h.aS j hj)
  s2 i hi := keepPolyD hp hN (hs.s2 i hi) fr (h.s2 i hi)
  s1 j hj := keepPolyD hp hN (hs1 j hj) fr (h.s1 j hj)
  pk0 := by rw [keepBytes hp hN hs.pk0 fr]; exact h.pk0
  sk0 := by rw [keepBytes hp hN hs.sk0 fr]; exact h.sk0
  sk1 := by rw [keepBytes hp hN hs.sk1 fr]; exact h.sk1
  packs r hr := by rw [keepBytes hp hN (hs.packs r hr) fr]; exact h.packs r hr
  rows i hi := by
    rw [t1K, t0K, ← hrow i hi]
    exact ⟨by rw [keepBytes hp hN (hs.rows i hi).1 fr]; exact (h.rows i hi).1,
      by rw [keepBytes hp hN (hs.rows i hi).2 fr]; exact (h.rows i hi).2⟩

theorem KR.keep {p : Params} {A : Nat → Poly} {S : Nat → IPoly} {np nj nr nw : Nat} {s₀ s s' : State}
    (h : KR p A S np nj nr nw s₀ s) (hp : TPre (YK p) s₀) {bs : List Buf} {N : Nat} (hN : N + 16 ≤ 96)
    (hs : SafeR p np nr nw bs) (hs1 : ∀ j < p.ℓ, (YK p).apart (sB j) bs = true)
    (fr : Frame (FR s₀ bs N) s.mem s'.mem) (h' : Ctx (YK p) s₀ s') : KR p A S np nj nr nw s₀ s' :=
  h.keepA hp hN hs.toSafeM hs1 fr h' (fun _ _ => rfl) (fun _ _ => rfl)
    (by rw [acc_keep hp hN hs.acc fr]; exact h.good)

/-- The states after the copies, and the first `np` entries packed, `nj` in the NTT domain and `nr` rows. -/
abbrev KRx (p : Params) (np nj nr : Nat) (s₀ s : State) : Prop := ∃ A S, KR p A S np nj nr 0 s₀ s

/-! ## `ρ` and `K` to the keys -/

theorem KB.rho {p : Params} {s₀ s : State} (h : KB p s₀ s) :
    bytesAt s.mem (Buf.addr s₀ (sb oHX 32)) 32 = rhoOf p s₀ := by
  show _ = (keyGenSeeds p (xiOf s₀)).1
  rw [seeds_eq]
  show _ = (hxOf p s₀).take 32
  rw [← h.hx, Proof.MlKem.bytesAt_take _ _ (by decide)]

theorem KB.kk {p : Params} (hF : PFacts p) {s₀ s : State} (hp : TPre (YK p) s₀) (h : KB p s₀ s) :
    bytesAt s.mem (Buf.addr s₀ (sb (oHX + 96) 32)) 32 = kOf p s₀ := by
  show _ = (keyGenSeeds p (xiOf s₀)).2.2
  rw [seeds_eq]
  show _ = ((hxOf p s₀).drop 96).take 32
  rw [← h.hx, bytes_sub hp _ (k := 96) (c := 32) (L := 128) (by decide) (by layd) (by layd)]

theorem copies_piece {p : Params} (hF : PFacts p) :
    KP p (KSamp p (p.ℓ + p.k)) (KRx p 0 0 0) copies := by
  have hk := hF.k; have hl := hF.l
  unfold copies
  refine Piece.seq (B := fun s₀ s => KSamp p (p.ℓ + p.k) s₀ s ∧
      bytesAt s.mem (Buf.addr s₀ ⟨1, 0, 32⟩) 32 = rhoOf p s₀)
    (copyW_piece (Y := YK p) kS oHX 1 0 8 (by decide) (by decide) (by layd) (h₁ := .block []) (by kernel_rfl)
      (by native_taint_decide) (fun _ _ _ h => h.kb.ctx) fun s₀ s s' hp h h' fr cp => ⟨h.keep hp (N := 0) (by omega_using [])
        ⟨by layd, by layd, fun _ _ => by layd⟩ (fr1 fr) h', ?_⟩) ?_
  · show bytesAt s'.mem _ 32 = _
    rw [cp]; exact h.kb.rho
  refine Piece.seq (B := fun s₀ s => KSamp p (p.ℓ + p.k) s₀ s ∧
      bytesAt s.mem (Buf.addr s₀ ⟨1, 0, 32⟩) 32 = rhoOf p s₀ ∧ bytesAt s.mem (Buf.addr s₀ ⟨2, 0, 32⟩) 32 = rhoOf p s₀)
    (copyW_piece (Y := YK p) kS oHX 2 0 8 (by decide) (by decide) (by layd) (h₁ := .block []) (by kernel_rfl)
      (by native_taint_decide) (fun _ _ _ h => h.1.kb.ctx) fun s₀ s s' hp h h' fr cp => ⟨h.1.keep hp (N := 0) (by omega_using [])
        ⟨by layd, by layd, fun _ _ => by layd⟩ (fr1 fr) h',
        by rw [keepBytes hp (N := 0) (stkN (by omega_using [])) (b := ⟨1, 0, 32⟩) (by layd) (fr1 fr)]; exact h.2, ?_⟩) ?_
  · show bytesAt s'.mem _ 32 = _
    rw [cp]; exact h.1.kb.rho
  refine copyW_piece (Y := YK p) kS (oHX + 96) 2 32 8 (by decide) (by decide) (by layd) (h₁ := .block [])
    (by kernel_rfl) (by native_taint_decide) (fun _ _ _ h => h.1.kb.ctx) fun s₀ s s' hp h h' fr cp => ?_
  obtain ⟨⟨kb, A, S, hS, hG⟩, e1, e2⟩ := h
  have k : ∀ b : Buf, (YK p).apart b [⟨2, 32, 32⟩] = true →
      bytesAt s'.mem (Buf.addr s₀ b) b.len = bytesAt s.mem (Buf.addr s₀ b) b.len :=
    fun b hb => keepBytes hp (N := 0) (stkN (by omega_using [])) hb (fr1 fr)
  refine ⟨A, S, kb.keep hp (N := 0) (by omega_using []) (by layd) (fr1 fr) h', ?_, fun r hr => (hS r hr).2,
    fun _ h => absurd h (Nat.not_lt_zero _), fun i hi => keepPolyD hp (stkN (by omega_using [])) (by layd) (fr1 fr) (hS _ (by omega_using [hi])).1,
    fun j hj => ?_, by rw [k _ (by layd)]; exact e1, by rw [k _ (by layd)]; exact e2, ?_,
    fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _)⟩
  · rw [acc_keep hp (N := 0) (by omega_using []) (by layd) (fr1 fr)]; exact hG
  · rw [ifn (Nat.not_lt_zero j)]
    exact keepPolyD hp (stkN (by omega_using [])) (by layd) (fr1 fr) (hS _ (by omega_using [hj])).1
  · show bytesAt s'.mem _ 32 = _
    rw [cp]; exact kb.kk hF hp

end VG.Proof.MlDsa.X86.KeyGen

end

end

/-!
# ML-DSA key generation on x86 (32-bit): `s₁ ‖ s₂` packed, and `ŝ₁`

Each entry of `s₁ ‖ s₂`, `BitPack`ed to `sk` (`packS_piece`: its coefficients
are in `[-η, η]`), and `ŝ₁[j] = NTT(s₁[j])` (`nttS_piece`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86.KeyGen

open VG VG.X86 VG.Impl.MlKem.X86
open VG.Proof.MlKem.X86 VG.Proof.MlKem.X86.Top
open VG.Impl.MlDsa.X86.KeyGen
open VG.Spec.MlDsa (Params Poly IPoly toRq ntt bitPack simpleBitPack)
open VG.Proof.MlDsa (polyAt coeffAt Reduced PolyIs)
open VG.Proof.MlDsa.KeyGen (Small)
open VG.Spec.Sha3 (bytesAt)

theorem coeff_val {m : Mem} {q : Addr} {f : Poly} (h : PolyIs m q f) {i : Nat} (hi : i < 256) :
    (coeffAt m q i).toNat = (f[i]'hi).val := by
  have e := congrArg (fun g : Poly => (g[i]'hi).val) h.2
  simp only [polyAt, Vector.getElem_ofFn, Fin.val_ofNat] at e
  rw [← e, Nat.mod_eq_of_lt (h.1 i hi)]

theorem small_mem {η : Nat} {x : IPoly} (h : Small η x) {i : Nat} (hi : i < 256) :
    -(η : Int) ≤ x[i] ∧ x[i] ≤ η := h _ (Vector.mem_toList_iff.mpr (Vector.getElem_mem hi))

theorem small_big {η : Nat} (hη : η ≤ 4) {x : IPoly} (hs : Small η x) :
    ∀ c ∈ x.toList, -4190208 ≤ c ∧ c ≤ 4190208 := fun c hc => by
  have := hs c hc; omega_arith

theorem eta_le {p : Params} (hF : PFacts p) : p.η ≤ 4 := by rcases hF.eta with ⟨h, _⟩ | ⟨h, _⟩ <;> omega_using [h]

theorem eta_params {p : Params} (hF : PFacts p) : (p.η, p.η) ∈ Proof.MlDsa.bitPackParams := by
  rcases hF.eta with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> decide

theorem lenS_eq (p : Params) : lenS p = 32 * Spec.MlDsa.bitlen (p.η + p.η) := by
  rw [lenS, Nat.two_mul]

/-- The coefficients of a small polynomial are in `[-η, η]`, as `BitPack` needs. -/
theorem packIn {m : Mem} {q : Addr} {η : Nat} (hη : η ≤ 4) {x : IPoly} (h : PolyIs m q (toRq x)) (hs : Small η x) :
    ∀ i < Spec.MlDsa.n, -(η : Int) ≤ Spec.MlDsa.modPm (coeffAt m q i).toNat Spec.MlDsa.q ∧
      Spec.MlDsa.modPm (coeffAt m q i).toNat Spec.MlDsa.q ≤ η := fun i hi => by
  have hx := small_mem hs hi
  rw [coeff_val h hi]
  simp only [toRq, Vector.getElem_map]
  rw [Proof.MlDsa.KeyGen.modPm_ofInt (by omega) (by omega)]
  exact hx

/-- The entry `r` of `s₁ ‖ s₂`, before `NTT`. -/
theorem KR.sPoly {p : Params} {A : Nat → Poly} {S : Nat → IPoly} {np nr nw : Nat} {s₀ s : State}
    (h : KR p A S np 0 nr nw s₀ s) {r : Nat} (hr : r < p.ℓ + p.k) :
    PolyIs s.mem (Buf.addr s₀ (sB r)) (toRq (S r)) := by
  by_cases hl : r < p.ℓ
  · have := h.s1 r hl; rwa [ifn (Nat.not_lt_zero r)] at this
  · have := h.s2 (r - p.ℓ) (by omega_using [hr, hl]); rwa [show p.ℓ + (r - p.ℓ) = r by omega_using [hl]] at this

section
variable {P : Prims} (hP : PrimsOk P) {p : Params} (hF : PFacts p)
include hP hF

theorem packS_piece {r : Nat} (hr : r < p.ℓ + p.k) : KP p (KRx p r 0 0) (KRx p (r + 1) 0 0) (packS P p r) := by
  have hk := hF.k; have hl := hF.l; have hkl := hF.kl
  unfold packS
  refine Piece.mono (A := fun s₀ s => ∃ A S, KR p A S r 0 0 0 s₀ s ∧ PolyIs s.mem (Buf.addr s₀ (sB r)) (toRq (S r)))
    ?_ (fun s₀ s _ ⟨A, S, h⟩ => ⟨A, S, h, h.sPoly hr⟩) fun _ _ _ h => h
  refine bp_piece (Y := YK p) hP.bitPack kS (oP r) p.η p.η 2 (128 + lenS p * r) (lenS p)
    (eta_params hF) (lenS_eq p) (by layd) (Nat.le_of_eq (YK_stk p).symm) (ht := .block []) (by kernel_rfl)
    (fun s₀ s _ ⟨A, S, h, hs⟩ => ⟨h.ctx, hs.1, packIn (eta_le hF) hs (h.small r hr)⟩)
    fun s₀ s s' hp ⟨A, S, h, hs⟩ h' fr out => ⟨A, S, ?_⟩
  have hpos : 0 < lenS p := by rcases hF.eta with ⟨_, e⟩ | ⟨_, e⟩ <;> omega_using [e]
  have hle : 128 + lenS p * r + lenS p ≤ oT0 p := by
    simp only [oT0]; rw [Nat.add_assoc, ← Nat.mul_succ]; exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hr) _
  have hsf : SafeR p r 0 0 [⟨2, 128 + lenS p * r, lenS p⟩] := SafeR.sk hF (Nat.le_of_lt hr) (Nat.zero_le _) hpos
    (by omega_using []) (.inr (Nat.le_refl _)) (.inl hle) (by rw [hF.sk]; omega_using [hle])
  have k := h.keep hp (N := 80) (by omega_using []) hsf (fun _ _ => by layd) fr h'
  refine { k with packs := fun r' hr' => ?_ }
  rcases (by omega_using [hr'] : r' < r ∨ r' = r) with hr' | rfl
  · exact k.packs r' hr'
  · rw [out, hs.2, Proof.MlDsa.KeyGen.modPm_toRq (small_big (eta_le hF) (h.small r' hr))]

theorem nttS_piece {j : Nat} (hj : j < p.ℓ) :
    KP p (KRx p (p.ℓ + p.k) j 0) (KRx p (p.ℓ + p.k) (j + 1) 0) (nttS P j) := by
  have hk := hF.k; have hl := hF.l; have hsw := hF.sw
  unfold nttS
  refine Piece.mono (A := fun s₀ s => ∃ A S, KR p A S (p.ℓ + p.k) j 0 0 s₀ s)
    ?_ (fun _ _ _ h => h) fun _ _ _ h => h
  refine inPlace_piece (Y := YK p) hP.ntt kS (oP j) kS oSS (by layd) (Nat.le_of_eq (YK_stk p).symm)
    (ht := .block []) (by kernel_rfl)
    (fun s₀ s _ ⟨A, S, h⟩ => ⟨h.ctx, (h.s1 j hj).1⟩)
    fun s₀ s s' hp ⟨A, S, h⟩ h' fr out => ⟨A, S, ?_⟩
  have hS := h.s1 j hj
  rw [ifn (Nat.lt_irrefl j)] at hS
  have hs : SafeR p (p.ℓ + p.k) 0 0 [sB j, ssB 1024] :=
    (SafeR.sc hF (Nat.le_refl _) (Nat.zero_le _) (by decide) (.inr (.inr (by simp only [oSB, oP]; omega_arith)))
      (.inl (by simp only [oP]; omega_arith)) (by simp only [scrLen, oP]; omega_arith)).append (bs₁ := [_])
    (SafeR.sc (o := oSS) (l := 1024) hF (Nat.le_refl _) (Nat.zero_le _) (by decide) (.inr (.inr (by decide)))
      (.inl (by simp only [oSS, oP]; omega_arith)) (by simp only [scrLen, oSS]; omega_arith))
  exact { kb := h.kb.keep hp (N := 80) (by omega_using []) hs.kb fr h'
          good := by rw [acc_keep hp (N := 80) (by omega_using []) hs.acc fr]; exact h.good
          small := h.small
          aS := fun _ h => absurd h (Nat.not_lt_zero _)
          s2 := fun i hi => keepPolyD hp (stkN (by omega_using [])) (hs.s2 i hi) fr (h.s2 i hi)
          s1 := fun j' hj' => if e : j' = j then by
              subst e; rw [ifp (Nat.lt_succ_self j'), ← hS.2]; exact out
            else by
              have := keepPolyD hp (stkN (by omega_using [])) (by layd) fr (h.s1 j' hj')
              by_cases hlt : j' < j
              · rwa [ifp hlt, ← ifp (show j' < j + 1 by omega_using [hlt]) (ntt (toRq (S j'))) (toRq (S j'))] at this
              · rwa [ifn hlt, ← ifn (show ¬ j' < j + 1 by omega_using [e, hlt]) (ntt (toRq (S j'))) (toRq (S j'))] at this
          pk0 := by rw [keepBytes hp (stkN (by omega_using [])) hs.pk0 fr]; exact h.pk0
          sk0 := by rw [keepBytes hp (stkN (by omega_using [])) hs.sk0 fr]; exact h.sk0
          sk1 := by rw [keepBytes hp (stkN (by omega_using [])) hs.sk1 fr]; exact h.sk1
          packs := fun r hr => by rw [keepBytes hp (stkN (by omega_using [])) (hs.packs r hr) fr]; exact h.packs r hr
          rows := fun _ h => absurd h (Nat.not_lt_zero _) }

end

end VG.Proof.MlDsa.X86.KeyGen

end

end

/-!
# ML-DSA key generation on x86 (32-bit): the rows of `t`

Row `i` (`row_piece`): `t = Σⱼ Â[i, j] ŝ₁[j]` (`dotK`, a product then `ℓ - 1`
products added), `NTT⁻¹`, `s₂[i]` added (`tK`), `Power2Round`, and `t₁`
`SimpleBitPack`ed to `pk` and `t₀` `BitPack`ed to `sk`.
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86.KeyGen

open VG VG.X86 VG.Impl.MlKem.X86
open VG.Proof.MlKem.X86 VG.Proof.MlKem.X86.Top
open VG.Impl.MlDsa.X86.KeyGen
open VG.Spec.MlDsa (Params Poly IPoly toRq ntt nttInv bitPack simpleBitPack power2Round ofInt)
open VG.Proof.MlDsa (polyAt coeffAt Reduced PolyIs NatPolyIs)
open VG.Proof.MlDsa.KeyGen (dotK tK t1K t0K seedA Good)
open VG.Spec.Sha3 (bytesAt)

/-- In row `i`, with the first `nw` entries of its row of `Â` sampled. -/
abbrev KRw (p : Params) (i nw : Nat) (s₀ s : State) : Prop := ∃ A S, KR p A S (p.ℓ + p.k) p.ℓ i nw s₀ s

/-- During row `i`: the keys so far, and `t` holding `v`. -/
abbrev RowT (p : Params) (i : Nat) (v : (Nat → Poly) → (Nat → IPoly) → Poly) (s₀ s : State) : Prop :=
  ∃ A S, KR p A S (p.ℓ + p.k) p.ℓ i p.ℓ s₀ s ∧ PolyIs s.mem (Buf.addr s₀ (tB p)) (v A S)

theorem KR.nttS {p : Params} {A : Nat → Poly} {S : Nat → IPoly} {nr nw : Nat} {s₀ s : State}
    (h : KR p A S (p.ℓ + p.k) p.ℓ nr nw s₀ s) {j : Nat} (hj : j < p.ℓ) :
    PolyIs s.mem (Buf.addr s₀ (sB j)) (ntt (toRq (S j))) := by
  have := h.s1 j hj; rwa [ifp hj] at this

theorem t0_params : ((4095 : Nat), (4096 : Nat)) ∈ Proof.MlDsa.bitPackParams := by decide

theorem power2Round_fst' (c : Spec.MlDsa.Zq) : (power2Round c).1.toNat ≤ 1023 := by
  have := Proof.MlDsa.KeyGen.power2Round_fst c; omega_arith

/-! ## `SafeR` of the buffers a row writes, once each -/

theorem safe_poly {p : Params} (hF : PFacts p) {i : Nat} (hi : i < p.k) {j : Nat} (hj : j < 3) :
    SafeR p (p.ℓ + p.k) i p.ℓ [pB (p.ℓ + p.k + j)] := by
  have := hF.k; have := hF.l; have := hF.sw
  exact SafeR.sc hF (by omega_arith) (by omega_arith) (by decide) (.inr (.inr (by simp only [oSB, oP]; omega_arith)))
    (.inr (.inl ⟨by simp only [oP]; omega_arith, by simp only [oP]; omega_arith⟩)) (by simp only [scrLen, oP]; omega_arith)

theorem safe_t {p : Params} (hF : PFacts p) {i : Nat} (hi : i < p.k) : SafeR p (p.ℓ + p.k) i p.ℓ [tB p] := by
  have := safe_poly hF hi (j := 0) (by decide); rwa [Nat.add_zero] at this

theorem safe_inv {p : Params} (hF : PFacts p) {i : Nat} (hi : i < p.k) :
    SafeR p (p.ℓ + p.k) i p.ℓ [tB p, ssB 1024] := by
  have := hF.k; have := hF.l; have := hF.sw
  exact (safe_t hF hi).append (bs₁ := [_]) (SafeR.sc (o := oSS) (l := 1024) hF (by omega_arith) (by omega_arith) (by decide)
    (.inr (.inr (by decide))) (.inl (by simp only [oSS, oP]; omega_arith)) (by simp only [scrLen, oSS]; omega_arith))

theorem safe_p2r {p : Params} (hF : PFacts p) {i : Nat} (hi : i < p.k) :
    SafeR p (p.ℓ + p.k) i p.ℓ [t1B p, t0B p] :=
  (safe_poly hF hi (j := 1) (by decide)).append (bs₁ := [_]) (safe_poly hF hi (j := 2) (by decide))

theorem safe_sbp {p : Params} (hF : PFacts p) {i : Nat} (hi : i < p.k) :
    SafeR p (p.ℓ + p.k) i p.ℓ [⟨1, 32 + 320 * i, 320⟩] :=
  SafeR.pk hF (Nat.le_refl _) (Nat.le_of_lt hi) (by decide) (Nat.le_refl _) (by rw [hF.pk]; omega_arith)

theorem safe_bp {p : Params} (hF : PFacts p) {i : Nat} (hi : i < p.k) :
    SafeR p (p.ℓ + p.k) i p.ℓ [⟨2, oT0 p + 416 * i, 416⟩] := by
  have := hF.k; have := hF.l
  exact SafeR.sk hF (Nat.le_refl _) (Nat.le_of_lt hi) (by decide) (by simp only [oT0]; omega_arith)
    (.inr (by simp only [oT0]; omega_arith)) (.inr (Nat.le_refl _)) (by rw [hF.sk]; omega_arith)

theorem safe_seed {p : Params} (hF : PFacts p) {i nw o : Nat} (hi : i < p.k) (hnw : nw ≤ p.ℓ) (h1 : oSA + 32 ≤ o)
    (h2 : o + 1 ≤ oSB) : SafeR p (p.ℓ + p.k) i nw [sb o 1] := by
  have := hF.k; have := hF.sw
  simp only [oSB] at h2
  exact SafeR.sc hF (Nat.le_refl _) (Nat.le_of_lt hi) (by decide) (.inr (.inl ⟨h1, by simp only [oSB]; exact h2⟩))
    (.inl (by simp only [oP]; omega_arith)) (by simp only [scrLen]; omega_arith)

theorem safe_w {p : Params} (hF : PFacts p) {i j : Nat} (hi : i < p.k) (hj : j < p.ℓ) :
    SafeR p (p.ℓ + p.k) i j [wB p j] := by
  have := hF.k; have := hF.l; have := hF.sw
  exact SafeR.sc hF (Nat.le_refl _) (Nat.le_of_lt hi) (by decide) (.inr (.inr (by simp only [oSB, oP]; omega_arith)))
    (.inr (.inr (Nat.le_refl _))) (by simp only [scrLen, oP]; omega_arith)

theorem safe_rn {p : Params} (hF : PFacts p) {i j : Nat} (hi : i < p.k) (hj : j < p.ℓ) :
    SafeR p (p.ℓ + p.k) i j [wB p j, ssB 2048] := by
  have := hF.k; have := hF.l; have := hF.sw
  exact (safe_w hF hi hj).append (bs₁ := [_]) (SafeR.sc (o := oSS) (l := 2048) hF (Nat.le_refl _) (Nat.le_of_lt hi)
    (by decide) (.inr (.inr (by decide))) (.inl (by simp only [oSS, oP]; omega_arith))
    (by simp only [scrLen, oSS]; omega_arith))

theorem safe_mask {p : Params} (hF : PFacts p) {i j : Nat} (hi : i < p.k) (hj : j < p.ℓ) :
    SafeM p (p.ℓ + p.k) i j [sb oACC 4, wB p j] := by
  have a : SafeM p (p.ℓ + p.k) i j [sb oACC 4] := by safeM hF
  exact a.append (bs₁ := [_]) (safe_w hF hi hj).toSafeM

section
variable {P : Prims} (hP : PrimsOk P) {p : Params} (hF : PFacts p) {i : Nat} (hi : i < p.k)
include hP hF hi

/-! ## The row of `Â` -/

/-- Before the call of `RejNTTPoly` for entry `j`. -/
structure SA2 (p : Params) (i j : Nat) (s₀ s : State) : Prop where
  kr : KRw p i j s₀ s
  seed : bytesAt s.mem (Buf.addr s₀ (sb oSA 34)) 34 = seedA (rhoOf p s₀) i j

/-- After it. -/
structure SA3 (p : Params) (i j : Nat) (s₀ s : State) : Prop where
  kr : KRw p i j s₀ s
  red : s.gpr .eax = 1 → Reduced s.mem (Buf.addr s₀ (wB p j))
  out : Spec.MlDsa.Outcome (fun b => Spec.MlDsa.rejNTTPoly b.rejNTT (seedA (rhoOf p s₀) i j)) (s.gpr .eax)
    (polyAt s.mem (Buf.addr s₀ (wB p j)))

omit hP hF hi in
/-- A byte of a seed written. -/
theorem fr_seed {s₀ s s' : State} (o : Nat) {v : Byte}
    (m' : s'.mem = s.mem.writeW (Buf.addr s₀ ⟨(YK p).sc, o, 1⟩) v) : Frame (FR s₀ [sb o 1] 0) s.mem s'.mem := by
  rw [m']; exact frW8 (Y := YK p) (o := o) (m := s.mem) (v := v)

omit hP hF hi in
theorem KRw.ctx {i j : Nat} {s₀ s : State} (h : KRw p i j s₀ s) : Ctx (YK p) s₀ s := by
  obtain ⟨_, _, h⟩ := h; exact h.ctx

omit hP hF hi in
theorem KRw.kb {i j : Nat} {s₀ s : State} (h : KRw p i j s₀ s) : KB p s₀ s := by
  obtain ⟨_, _, h⟩ := h; exact h.kb

omit hP hF hi in
theorem KRw.keep {i j : Nat} {s₀ s s' : State} (h : KRw p i j s₀ s) (hp : TPre (YK p) s₀) {bs : List Buf} {N : Nat}
    (hN : N + 16 ≤ 96) (hs : SafeR p (p.ℓ + p.k) i j bs) (hs1 : ∀ j < p.ℓ, (YK p).apart (sB j) bs = true)
    (fr : Frame (FR s₀ bs N) s.mem s'.mem) (h' : Ctx (YK p) s₀ s') : KRw p i j s₀ s' := by
  obtain ⟨A, S, h⟩ := h; exact ⟨A, S, h.keep hp hN hs hs1 fr h'⟩

/-- An entry of row `i` of `Â`, over that of the row before. -/
theorem expA_piece {j : Nat} (hj : j < p.ℓ) : KP p (KRw p i j) (KRw p i (j + 1)) (expA P p i j) := by
  have hk := hF.k; have hl := hF.l
  unfold expA
  refine Piece.seq (B := fun s₀ s => KRw p i j s₀ s ∧
      bytesAt s.mem (Buf.addr s₀ (sb (oSA + 32) 1)) 1 = [BitVec.ofNat 8 j])
    (st8_piece (Y := YK p) (oSA + 32) j (by layd) (ht := .block []) (by kernel_rfl)
      (fun _ _ _ h => h.ctx) fun s₀ s s' hp h h' m' =>
        ⟨h.keep hp (bs := [sb (oSA + 32) 1]) (N := 0) (by omega_arith)
          (safe_seed hF hi (Nat.le_of_lt hj) (Nat.le_refl _) (by decide)) (fun _ _ => by layd) (fr_seed _ m') h',
            by rw [m', YK_sc]; exact st8_bytes _ _ _ _ _⟩) ?_
  refine Piece.seq (B := SA2 p i j)
    (st8_piece (Y := YK p) (oSA + 33) i (by layd) (ht := .block []) (by kernel_rfl)
      (fun _ _ _ h => h.1.ctx) fun s₀ s s' hp h h' m' =>
        ⟨h.1.keep hp (bs := [sb (oSA + 33) 1]) (N := 0) (by omega_arith)
          (safe_seed hF hi (Nat.le_of_lt hj) (by decide) (by decide)) (fun _ _ => by layd) (fr_seed _ m') h', ?_⟩) ?_
  · have k32 := keepBytes hp (N := 0) (stkN (by omega_arith)) (b := sb oSA 32) (by layd) (fr_seed _ m')
    have k1 := keepBytes hp (N := 0) (stkN (by omega_arith)) (b := sb (oSA + 32) 1) (by layd) (fr_seed _ m')
    rw [show (34 : Nat) = 32 + (1 + 1) from rfl, bytes_cat hp _ (l₁ := 32) (by layd) (by layd),
      bytes_cat hp _ (l₁ := 1) (l₂ := 1) (by layd) (by layd), k32, k1, h.1.kb.sa, h.2, seedA_eq, m', YK_sc,
      st8_bytes]
  refine Piece.seq (B := SA3 p i j) (rejNtt_piece (Y := YK p) hP.rejNtt kS oSA kS (oP (p.ℓ + p.k + 3 + j)) kS oSS
    (by layd) (Nat.le_of_eq (YK_stk p).symm) (ht := .block []) (by kernel_rfl) (fun _ _ _ h => h.kr.ctx)
    (fun s₀ s₀' s s' _ _ hq h h' => by rw [h.seed, h'.seed, (TPub.leak hq).1])
    fun s₀ s s' hp h h' fr red out => ⟨h.kr.keep hp (N := 80) (by omega_arith) (safe_rn hF hi hj) (fun _ _ => by layd)
      fr h', red, by rw [← h.seed]; exact out⟩) ?_
  refine maskA_piece (Y := YK p) oACC (oP (p.ℓ + p.k + 3 + j)) (by layd) (maskA_tt _) (fun _ _ _ h => h.kr.ctx)
    fun s₀ s s' hp h h' fr ha hc => ?_
  simp only [YK_sc] at fr ha hc
  obtain ⟨A, S, kr⟩ := h.kr
  have r01 : s.gpr .eax = 0 ∨ s.gpr .eax = 1 := Proof.MlDsa.KeyGen.outcome_01 h.out
  obtain ⟨m1, m0⟩ := Proof.MlDsa.KeyGen.masked r01 hc
  have ea : accV s₀ s' = accV s₀ s &&& s.gpr .eax := ha
  have hG := Proof.MlDsa.KeyGen.good_row hi hj kr.good h.out fun e1 => (m1 e1).2.1
  rw [← ea] at hG
  have old : ∀ {i' j'}, p.ℓ * i' + j' ≠ p.ℓ * i + j → A (p.ℓ * i' + j') =
      (fun e' => if e' = p.ℓ * i + j then polyAt s'.mem (Buf.addr s₀ (wB p j)) else A e') (p.ℓ * i' + j') :=
    fun hne => (ifn hne _ _).symm
  have k := kr.keepA hp (N := 0) (by omega_arith) (safe_mask hF hi hj) (fun _ _ => by layd) (fr2 fr) h'
    (fun j' hj' => old (by omega_arith))
    (fun i' hi' => Proof.MlDsa.KeyGen.tK_congr fun j' hj' => old (Proof.MlDsa.KeyGen.idx_ne hi' hj'))
    (hG.lower (Nat.le_succ _))
  refine ⟨_, S, { k with good := hG, aS := fun j' hj' => ?_ }⟩
  rcases (by omega_arith : j' < j ∨ j' = j) with hj' | rfl
  · exact k.aS j' hj'
  · rw [ifp rfl]
    refine ⟨?_, rfl⟩
    rcases r01 with e0 | e1
    · exact (m0 e0).1
    · exact (m1 e1).2.2 (h.red e1)

/-! ## The product, and the rest of the row -/

theorem mul_row : KP p (KRw p i p.ℓ) (RowT p i fun A S => dotK p A S i 1)
    (callP kS "vg_mldsa_multiply_ntt" P.mul [.buf (tB p), .buf (wB p 0), .buf (sB 0)]) := by
  have hk := hF.k; have hl := hF.l; have hsw := hF.sw
  refine mul_piece (Y := YK p) _ _ _ _ _ _ hP.mul (by layd) (Nat.le_of_eq (YK_stk p).symm)
    (ht := .block []) (by kernel_rfl)
    (fun s₀ s _ ⟨A, S, h⟩ => ⟨h.ctx, (h.aS 0 (by omega_arith)).1, (h.nttS (by omega_arith)).1⟩)
    fun s₀ s s' hp ⟨A, S, h⟩ h' fr out => ⟨A, S, h.keep hp (N := 80) (by omega_arith) (by exact safe_t hF hi)
      (fun _ _ => by layd) fr h', ?_⟩
  have hA := h.aS 0 (by omega_arith)
  rw [Nat.add_zero (p.ℓ * i)] at hA
  rw [hA.2, (h.nttS (by omega_arith)).2, ← Proof.MlDsa.KeyGen.dotK_one] at out
  exact out

theorem mulAdd_row {j : Nat} (_hj₁ : 1 ≤ j) (hj : j < p.ℓ) :
    KP p (RowT p i fun A S => dotK p A S i j) (RowT p i fun A S => dotK p A S i (j + 1)) (mulAddS P p j) := by
  have hk := hF.k; have hl := hF.l; have hsw := hF.sw
  refine mulAdd_piece (Y := YK p) _ _ _ _ _ _ hP.mulAdd (by layd) (Nat.le_of_eq (YK_stk p).symm)
    (ht := .block []) (by kernel_rfl)
    (fun s₀ s _ ⟨A, S, h, ht⟩ => ⟨h.ctx, ht.1, (h.aS _ hj).1, (h.nttS hj).1⟩)
    fun s₀ s s' hp ⟨A, S, h, ht⟩ h' fr out => ⟨A, S, h.keep hp (N := 80) (by omega_arith) (by exact safe_t hF hi)
      (fun _ _ => by layd) fr h', ?_⟩
  rw [ht.2, (h.aS _ hj).2, (h.nttS hj).2, ← Proof.MlDsa.KeyGen.dotK_succ] at out
  exact out

theorem inv_row : KP p (RowT p i fun A S => dotK p A S i p.ℓ) (RowT p i fun A S => nttInv (dotK p A S i p.ℓ))
    (callP kS "vg_mldsa_inv_ntt" P.invNtt [.buf (tB p), .buf (ssB 1024)]) := by
  have hk := hF.k; have hl := hF.l; have hsw := hF.sw
  refine inPlace_piece (Y := YK p) hP.invNtt _ _ _ _ (by layd) (Nat.le_of_eq (YK_stk p).symm)
    (ht := .block []) (by kernel_rfl) (fun s₀ s _ ⟨A, S, h, ht⟩ => ⟨h.ctx, ht.1⟩)
    fun s₀ s s' hp ⟨A, S, h, ht⟩ h' fr out => ⟨A, S, h.keep hp (N := 80) (by omega_arith) (by exact safe_inv hF hi)
      (fun _ _ => by layd) fr h', ?_⟩
  rw [ht.2] at out
  exact out

theorem add_row : KP p (RowT p i fun A S => nttInv (dotK p A S i p.ℓ)) (RowT p i fun A S => tK p A S i)
    (callP kS "vg_mldsa_add" P.add [.buf (tB p), .buf (sB (p.ℓ + i))]) := by
  have hk := hF.k; have hl := hF.l; have hsw := hF.sw
  refine acc_piece (Y := YK p) hP.add _ _ _ _ (by layd) (Nat.le_of_eq (YK_stk p).symm)
    (ht := .block []) (by kernel_rfl) (fun s₀ s _ ⟨A, S, h, ht⟩ => ⟨h.ctx, ht.1, (h.s2 i hi).1⟩)
    fun s₀ s s' hp ⟨A, S, h, ht⟩ h' fr out => ⟨A, S, h.keep hp (N := 80) (by omega_arith) (by exact safe_t hF hi)
      (fun _ _ => by layd) fr h', ?_⟩
  rw [ht.2, (h.s2 i hi).2] at out
  exact out

/-- After `Power2Round` of row `i`. -/
abbrev RowP (p : Params) (i : Nat) (s₀ s : State) : Prop :=
  ∃ A S, KR p A S (p.ℓ + p.k) p.ℓ i p.ℓ s₀ s ∧ NatPolyIs s.mem (Buf.addr s₀ (t1B p)) (t1K p A S i) ∧
    PolyIs s.mem (Buf.addr s₀ (t0B p)) ((tK p A S i).map fun c => ofInt (power2Round c).2)

theorem p2r_row : KP p (RowT p i fun A S => tK p A S i) (RowP p i)
    (callP kS "vg_mldsa_power2round" P.power2Round [.buf (tB p), .buf (t1B p), .buf (t0B p)]) := by
  have hk := hF.k; have hl := hF.l; have hsw := hF.sw
  refine p2r_piece (Y := YK p) _ _ _ _ _ _ hP.power2Round (by layd) (Nat.le_of_eq (YK_stk p).symm)
    (ht := .block []) (by kernel_rfl) (fun s₀ s _ ⟨A, S, h, ht⟩ => ⟨h.ctx, ht.1⟩)
    fun s₀ s s' hp ⟨A, S, h, ht⟩ h' fr o₁ o₂ => ⟨A, S, h.keep hp (N := 80) (by omega_arith) (by exact safe_p2r hF hi)
      (fun _ _ => by layd) fr h', ?_, ?_⟩
  · rw [ht.2] at o₁; exact o₁
  · rw [ht.2] at o₂; exact o₂

/-- After `t₁` is packed. -/
abbrev RowQ (p : Params) (i : Nat) (s₀ s : State) : Prop :=
  ∃ A S, KR p A S (p.ℓ + p.k) p.ℓ i p.ℓ s₀ s ∧
    PolyIs s.mem (Buf.addr s₀ (t0B p)) ((tK p A S i).map fun c => ofInt (power2Round c).2) ∧
    bytesAt s.mem (Buf.addr s₀ ⟨1, 32 + 320 * i, 320⟩) 320 = simpleBitPack (t1K p A S i) 1023

theorem sbp_row : KP p (RowP p i) (RowQ p i)
    (callP kS "vg_mldsa_simple_bit_pack" P.simpleBitPack
      [.buf (t1B p), .imm 1023, .buf ⟨1, 32 + 320 * i, 320⟩, .imm 320]) := by
  have hk := hF.k; have hl := hF.l; have hsw := hF.sw
  refine sbp_piece (Y := YK p) hP.simpleBitPack _ _ 1023 _ _ 320 (by decide) (by decide) (by layd)
    (Nat.le_of_eq (YK_stk p).symm) (ht := .block []) (by kernel_rfl)
    (fun s₀ s _ ⟨A, S, h, h1, _⟩ => ⟨h.ctx, fun j hj => ?_⟩)
    fun s₀ s s' hp ⟨A, S, h, h1, h0⟩ h' fr out => ⟨A, S, h.keep hp (N := 80) (by omega_arith) (by exact safe_sbp hF hi)
      (fun _ _ => by layd) fr h', keepPolyD hp (stkN (by omega_arith)) (by layd) fr h0, ?_⟩
  · have e := congrArg (fun v : Vector Nat 256 => v[j]'hj) h1
    simp only [Proof.MlDsa.natPolyAt, Vector.getElem_ofFn, t1K, Vector.getElem_map] at e
    rw [e]; exact power2Round_fst' _
  · rw [out, h1]

theorem bp_row : KP p (RowQ p i) (KRx p (p.ℓ + p.k) p.ℓ (i + 1))
    (callP kS "vg_mldsa_bit_pack" P.bitPack
      [.buf (t0B p), .imm 4095, .imm 4096, .buf ⟨2, oT0 p + 416 * i, 416⟩, .imm 416]) := by
  have hk := hF.k; have hl := hF.l; have hsw := hF.sw
  refine bp_piece (Y := YK p) hP.bitPack _ _ 4095 4096 _ _ 416 t0_params (by decide) (by layd)
    (Nat.le_of_eq (YK_stk p).symm) (ht := .block []) (by kernel_rfl)
    (fun s₀ s _ ⟨A, S, h, h0, _⟩ => ⟨h.ctx, h0.1, fun j hj => ?_⟩)
    fun s₀ s s' hp ⟨A, S, h, h0, hb⟩ h' fr out => ⟨A, S, ?_⟩
  · rw [coeff_val h0 hj]
    simp only [Vector.getElem_map]
    have := Proof.MlDsa.KeyGen.power2Round_snd ((tK p A S i)[j]'hj)
    rw [Proof.MlDsa.KeyGen.modPm_ofInt (by omega_arith) (by omega_arith)]
    omega_arith
  · have k := h.keep hp (N := 80) (by omega_arith) (by exact safe_bp hF hi) (fun _ _ => by layd) fr h'
    refine { k with good := k.good, aS := fun _ h => absurd h (Nat.not_lt_zero _), rows := fun i' hi' => ?_ }
    rcases (by omega_arith : i' < i ∨ i' = i) with hi' | rfl
    · exact k.rows i' hi'
    · refine ⟨by rw [keepBytes hp (stkN (by omega_arith)) (by layd) fr]; exact hb, ?_⟩
      rw [out, h0.2, Vector.map_map]
      congr 1
      refine Vector.map_congr_left fun c _ => ?_
      have := Proof.MlDsa.KeyGen.power2Round_snd c
      exact Proof.MlDsa.KeyGen.modPm_ofInt (by omega_arith) (by omega_arith)

theorem row_piece : KP p (KRx p (p.ℓ + p.k) p.ℓ i) (KRx p (p.ℓ + p.k) p.ℓ (i + 1)) (rowA P p i) := by
  have hl := hF.l
  unfold rowA row
  refine Piece.seq (B := KRw p i p.ℓ) (Piece.mono (seqR_piece (I := fun j => KRw p i j) p.ℓ 0
    fun j _ hj => expA_piece hP hF hi (by omega_arith)) (fun _ _ _ h => h) fun _ _ _ h => by rwa [Nat.zero_add] at h) ?_
  refine (mul_row hP hF hi).seq (Piece.seq ?_ ((inv_row hP hF hi).seq ((add_row hP hF hi).seq
    ((p2r_row hP hF hi).seq ((sbp_row hP hF hi).seq (bp_row hP hF hi))))))
  refine Piece.mono (seqR_piece (I := fun j => RowT p i fun A S => dotK p A S i j) (p.ℓ - 1) 1
    fun j h1 h2 => mulAdd_row hP hF hi h1 (by omega_arith)) (fun _ _ _ h => h) fun _ _ _ h => ?_
  rwa [show 1 + (p.ℓ - 1) = p.ℓ by omega_arith] at h

end

end VG.Proof.MlDsa.X86.KeyGen

end

end

/-!
# ML-DSA key generation on x86 (32-bit): `vg_mldsa44_keygen`, `vg_mldsa65_keygen`, `vg_mldsa87_keygen`

The body, piece by piece (`body_piece`), for any parameter set of Table 1 and
any verified implementations of the primitives: it returns 1 with
`KeyGen_internal(ξ)` in `pk` and `sk` if every sampler succeeded (for some
bounds), and 0 if key generation fails within the least bounds (`post`); it
leaks only the pointers, `ρ` and what `RejBoundedPoly` leaks; so the function
meets the shared contract (`keyGen_verified`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86.KeyGen

open VG VG.X86 VG.Impl.MlKem.X86
open VG.Proof.MlKem.X86 VG.Proof.MlKem.X86.Top
open VG.Impl.MlDsa.X86.KeyGen
open VG.Spec.MlDsa (Params Poly IPoly toRq ntt bitPack simpleBitPack keyGenInternal)
open VG.Proof.MlDsa (polyAt Reduced PolyIs)
open VG.Proof.MlDsa.KeyGen (dotK tK t1K t0K pkK skK)
open VG.Spec.Sha3 (bytesAt)

/-! ## `tr = H(pk, 64)`, and the value returned -/

/-- At the end: the keys, and the value returned. -/
structure KFin (p : Params) (s₀ s : State) : Prop where
  ex : ∃ A S, KR p A S (p.ℓ + p.k) p.ℓ p.k 0 s₀ s ∧
    bytesAt s.mem (Buf.addr s₀ ⟨2, 64, 64⟩) 64 = Spec.MlDsa.H (bytesAt s.mem (Buf.addr s₀ ⟨1, 0, p.pkLen⟩) p.pkLen) 64

theorem trHash_piece {p : Params} (hF : PFacts p) : KP p (KRx p (p.ℓ + p.k) p.ℓ p.k) (KFin p) (trHash p) := by
  have hk := hF.k; have hl := hF.l; have hsw := hF.sw
  refine hash1_piece (Y := YK p) 0 200 136 0x1f ⟨1, 0, p.pkLen⟩ ⟨2, 64, 64⟩ Proof.MlKem.rate136 (by layd)
    (by rw [YK_stk]; omega_using []) (by show p.pkLen < 2 ^ 32; rw [hF.pk]; omega_using [hk]) (by decide) (by native_taint_decide) (h₁ := .block [])
    (by kernel_rfl) (h₃ := .block []) (by kernel_rfl) (h₄ := .block []) (by kernel_rfl)
    (fun _ _ _ ⟨_, _, h⟩ => h.ctx) fun s₀ s s' hp ⟨A, S, h⟩ h' fr out => ⟨A, S, ?_, ?_⟩
  · have hs : SafeR p (p.ℓ + p.k) p.k 0 [sb 0 200, sb 200 640, ⟨2, 64, 64⟩] :=
      (SafeR.sc hF (Nat.le_refl _) (Nat.le_refl _) (by decide) (.inl (by decide)) (.inl (by simp only [oP]; omega_arith))
        (by simp only [scrLen]; omega_arith)).append (bs₁ := [_])
      ((SafeR.sc hF (Nat.le_refl _) (Nat.le_refl _) (by decide) (.inl (by decide)) (.inl (by simp only [oP]; omega_arith))
        (by simp only [scrLen]; omega_arith)).append (bs₁ := [_])
      (SafeR.sk hF (Nat.le_refl _) (Nat.le_refl _) (by decide) (by decide) (.inl (by decide))
        (.inl (by simp only [oT0]; omega_using [])) (by rw [hF.sk, oT0]; omega_using [])))
    exact h.keep hp (N := 40) (by omega_using []) hs (fun _ _ => by layd) fr h'
  · rw [out, sponge_H, keepBytes hp (N := 40) (stkN (by omega_using [])) (b := ⟨1, 0, p.pkLen⟩) (by layd) fr]

/-- The body's end: the keys, and `eax` the AND of the samplers' results. -/
structure Done (p : Params) (s₀ s : State) : Prop extends KFin p s₀ s where
  eax : s.gpr .eax = accV s₀ s

theorem ret_piece {p : Params} (hF : PFacts p) :
    KP p (KFin p) (fun s₀ s => Ctx (YK p) s₀ s ∧ Done p s₀ s) (.block [.mov .eax (.mem (at_ .esi oACC))]) := by
  refine ld32_piece (Y := YK p) oACC (by layd) (ht := .block []) (by kernel_rfl)
    (fun _ _ _ h => by obtain ⟨_, _, h, _⟩ := h.ex; exact h.ctx) fun s₀ s s' hp h h' m' e => ⟨h', ?_, ?_⟩
  · obtain ⟨A, S, hk, htr⟩ := h.ex
    exact ⟨A, S, hk.keep hp (bs := []) (N := 0) (by omega_using []) ⟨by safeM hF, by layd⟩ (fun _ _ => by layd) (by rw [m']; exact Frame.refl _ _)
      h', by rw [m']; exact htr⟩
  · rw [e, accV, m']; rfl

/-! ## The body -/

theorem body_piece {P : Prims} (hP : PrimsOk P) {p : Params} (hF : PFacts p) :
    KP p (fun s₀ s => s = P0 s₀) (fun s₀ s => Ctx (YK p) s₀ s ∧ Done p s₀ s) (body P p) := by
  have hk := hF.k; have hl := hF.l
  unfold body
  refine (ldsc_piece (Y := YK p) (ht := .block []) (by kernel_rfl)).seq ((seeds_piece hF).seq ?_)
  refine Piece.seq (B := KSamp p (p.ℓ + p.k)) (Piece.mono (seqR_piece
    (I := fun r => KSamp p r) (p.ℓ + p.k) 0 fun r _ hr => expS_piece hP hF (by omega_using [hr]))
    (fun s₀ s _ h => ⟨h.1, fun _ => Vector.replicate 256 0, fun _ => Vector.replicate 256 0,
      fun _ h => absurd h (Nat.not_lt_zero _), by rw [h.2]; exact Proof.MlDsa.KeyGen.good_zero _ _ _ _⟩) fun _ _ _ h => by simpa using h) ?_
  refine (copies_piece hF).seq ?_
  refine Piece.seq (B := KRx p (p.ℓ + p.k) 0 0) (Piece.mono (seqR_piece (I := fun r => KRx p r 0 0) (p.ℓ + p.k) 0
    fun r _ hr => packS_piece hP hF (by omega_using [hr])) (fun _ _ _ h => h) fun _ _ _ h => by simpa using h) ?_
  refine Piece.seq (B := KRx p (p.ℓ + p.k) p.ℓ 0) (Piece.mono (seqR_piece (I := fun j => KRx p (p.ℓ + p.k) j 0) p.ℓ 0
    fun j _ hj => nttS_piece hP hF (by omega_using [hj])) (fun _ _ _ h => h) fun _ _ _ h => by simpa using h) ?_
  refine Piece.seq (B := KRx p (p.ℓ + p.k) p.ℓ p.k) (Piece.mono (seqR_piece
    (I := fun i => KRx p (p.ℓ + p.k) p.ℓ i) p.k 0 fun i _ hi => row_piece hP hF (by omega_using [hi]))
    (fun _ _ _ h => h) fun _ _ _ h => by simpa using h) ?_
  exact (trHash_piece hF).seq (ret_piece hF)

theorem body_nosp {P : Prims} (hP : PrimsOk P) (p : Params) : NoSp (body P p) := by
  unfold body
  refine NoSp.seq (NoSp.of_all (by kernel_rfl)) (NoSp.seq (NoSp.of_all (by kernel_rfl)) (NoSp.seq
    (NoSp.seqR (fun r => ?_) _ _) (NoSp.seq (NoSp.of_all (by kernel_rfl))
    (NoSp.seq (NoSp.seqR (fun r => NoSp.callP hP.bitPack.nosp) _ _) (NoSp.seq (NoSp.seqR (fun j =>
      NoSp.callP hP.ntt.nosp) _ _) (NoSp.seq (NoSp.seqR (fun i => ?_) _ _) (NoSp.seq (NoSp.of_all (by kernel_rfl))
    (NoSp.of_all (by kernel_rfl)))))))))
  · unfold expS
    exact NoSp.seq (NoSp.of_all (by kernel_rfl)) (NoSp.seq (NoSp.callPR hP.rejBounded.nosp)
      (NoSp.of_all (by kernel_rfl)))
  · unfold rowA
    refine NoSp.seq (NoSp.seqR (fun j => ?_) _ _) ?_
    · unfold expA
      exact NoSp.seq (NoSp.of_all (by kernel_rfl)) (NoSp.seq (NoSp.of_all (by kernel_rfl))
        (NoSp.seq (NoSp.callPR hP.rejNtt.nosp) (NoSp.of_all (by kernel_rfl))))
    · unfold row
      exact NoSp.seq (NoSp.callP hP.mul.nosp) (NoSp.seq (NoSp.seqR (fun j => NoSp.callP hP.mulAdd.nosp) _ _)
        (NoSp.seq (NoSp.callP hP.invNtt.nosp) (NoSp.seq (NoSp.callP hP.add.nosp) (NoSp.seq
          (NoSp.callP hP.power2Round.nosp) (NoSp.seq (NoSp.callP hP.simpleBitPack.nosp) (NoSp.callP hP.bitPack.nosp))))))

theorem body_fp {P : Prims} (hP : PrimsOk P) (p : Params) : noFp (body P p) = true := by
  unfold body
  refine noFp_seq (by kernel_rfl) (noFp_seq (by kernel_rfl) (noFp_seq
    (Fp.seqR (fun r => ?_) _ _) (noFp_seq (by kernel_rfl)
    (noFp_seq (Fp.seqR (fun r => Fp.callP hP.bitPack.fp) _ _) (noFp_seq (Fp.seqR (fun j =>
      Fp.callP hP.ntt.fp) _ _) (noFp_seq (Fp.seqR (fun i => ?_) _ _) (noFp_seq (by kernel_rfl)
    (by kernel_rfl))))))))
  · unfold expS
    exact noFp_seq (by kernel_rfl) (noFp_seq (Fp.callPR hP.rejBounded.fp)
      (by kernel_rfl))
  · unfold rowA
    refine noFp_seq (Fp.seqR (fun j => ?_) _ _) ?_
    · unfold expA
      exact noFp_seq (by kernel_rfl) (noFp_seq (by kernel_rfl)
        (noFp_seq (Fp.callPR hP.rejNtt.fp) (by kernel_rfl)))
    · unfold row
      exact noFp_seq (Fp.callP hP.mul.fp) (noFp_seq (Fp.seqR (fun j => Fp.callP hP.mulAdd.fp) _ _)
        (noFp_seq (Fp.callP hP.invNtt.fp) (noFp_seq (Fp.callP hP.add.fp) (noFp_seq
          (Fp.callP hP.power2Round.fp) (noFp_seq (Fp.callP hP.simpleBitPack.fp) (Fp.callP hP.bitPack.fp))))))

/-! ## The keys in memory -/

theorem flatMap_congr_mem {α β : Type} {f g : α → List β} : ∀ {l : List α}, (∀ x ∈ l, f x = g x) →
    l.flatMap f = l.flatMap g
  | [], _ => rfl
  | x :: l, h => by
    rw [List.flatMap_cons, List.flatMap_cons, h x (List.mem_cons_self ..),
      flatMap_congr_mem fun y hy => h y (List.mem_cons_of_mem _ hy)]

theorem t1Max_eq : Spec.MlDsa.t1Max = 1023 := by decide

section
variable {p : Params} (hF : PFacts p) {s₀ s : State} (hp : TPre (YK p) s₀)
include hF hp

omit hF in
/-- A buffer of `pk` or `sk`, from the start of its argument. -/
theorem addr_arg {a o l : Nat} (h : (YK p).ok ⟨a, o, l⟩ = true) :
    Buf.addr s₀ ⟨a, o, l⟩ = (arg s₀ a).setWidth 64 + BitVec.ofNat 64 o := Buf.addr_eq hp h

theorem pk_bytes {A : Nat → Poly} {S : Nat → IPoly} {np nj nw : Nat} (h : KR p A S np nj p.k nw s₀ s) :
    bytesAt s.mem (Buf.addr s₀ ⟨1, 0, p.pkLen⟩) p.pkLen = pkK p A S (rhoOf p s₀) := by
  have hk := hF.k; have hl := hF.l; have hsw := hF.sw
  have e0 := addr_arg hp (a := 1) (o := 0) (l := p.pkLen) (by layd)
  have e1 := addr_arg hp (a := 1) (o := 0) (l := 32) (by layd)
  rw [BitVec.add_zero] at e0 e1
  rw [hF.pk] at e0 ⊢
  rw [e0, Proof.MlKem.bytesAt_add, ← e1, h.pk0, e1, Proof.MlDsa.KeyGen.bytesAt_pieces s.mem _ 32 320 p.k, pkK,
    t1Max_eq]
  refine congrArg _ (flatMap_congr_mem fun i hi => ?_)
  have hi := List.mem_range.mp hi
  rw [← addr_arg hp (a := 1) (o := 32 + 320 * i) (l := 320) (by layd)]
  exact (h.rows i hi).1

theorem sk_bytes {A : Nat → Poly} {S : Nat → IPoly} {nj nw : Nat}
    (h : KR p A S (p.ℓ + p.k) nj p.k nw s₀ s)
    (htr : bytesAt s.mem (Buf.addr s₀ ⟨2, 64, 64⟩) 64 = Spec.MlDsa.H (pkK p A S (rhoOf p s₀)) 64) :
    bytesAt s.mem (Buf.addr s₀ ⟨2, 0, p.skLen⟩) p.skLen = skK p A S (rhoOf p s₀) (kOf p s₀) := by
  have hk := hF.k; have hl := hF.l; have hsw := hF.sw
  have a0 := addr_arg hp (a := 2) (o := 0) (l := p.skLen) (by layd)
  have a1 := addr_arg hp (a := 2) (o := 0) (l := 32) (by layd)
  have a2 := addr_arg hp (a := 2) (o := 32) (l := 32) (by layd)
  have a3 := addr_arg hp (a := 2) (o := 64) (l := 64) (by layd)
  rw [BitVec.add_zero] at a0 a1
  have h0 : bytesAt s.mem ((arg s₀ 2).setWidth 64) 32 = rhoOf p s₀ := by rw [← a1]; exact h.sk0
  have h1 : bytesAt s.mem ((arg s₀ 2).setWidth 64 + BitVec.ofNat 64 32) 32 = kOf p s₀ := by rw [← a2]; exact h.sk1
  have h2 : bytesAt s.mem ((arg s₀ 2).setWidth 64 + BitVec.ofNat 64 (32 + 32)) 64 =
      Spec.MlDsa.H (pkK p A S (rhoOf p s₀)) 64 := by rw [← a3]; exact htr
  rw [a0, hF.sk, oT0, show 128 = 32 + 32 + 64 from rfl, Proof.MlKem.bytesAt_add, Proof.MlKem.bytesAt_add,
    Proof.MlKem.bytesAt_add, Proof.MlKem.bytesAt_add, h0, h1, h2]
  have p1 := Proof.MlDsa.KeyGen.bytesAt_pieces s.mem ((arg s₀ 2).setWidth 64) (32 + 32 + 64) (lenS p) (p.ℓ + p.k)
  have p2 := Proof.MlDsa.KeyGen.bytesAt_pieces s.mem ((arg s₀ 2).setWidth 64) (oT0 p) 416 p.k
  rw [oT0] at p2
  have q1 : (List.range (p.ℓ + p.k)).flatMap (fun i => bytesAt s.mem ((arg s₀ 2).setWidth 64 +
      BitVec.ofNat 64 (32 + 32 + 64 + lenS p * i)) (lenS p)) =
      (List.range (p.ℓ + p.k)).flatMap fun r => bitPack (S r) p.η p.η := flatMap_congr_mem fun r hr => by
    rw [← addr_arg hp (a := 2) (o := 32 + 32 + 64 + lenS p * r) (l := lenS p) (by have := List.mem_range.mp hr; layd)]
    exact h.packs r (List.mem_range.mp hr)
  have q2 : (List.range p.k).flatMap (fun i => bytesAt s.mem ((arg s₀ 2).setWidth 64 +
      BitVec.ofNat 64 (128 + lenS p * (p.ℓ + p.k) + 416 * i)) 416) =
      (List.range p.k).flatMap fun i => bitPack (t0K p A S i) 4095 4096 := flatMap_congr_mem fun i hi => by
    rw [show 128 + lenS p * (p.ℓ + p.k) = oT0 p from rfl,
      ← addr_arg hp (a := 2) (o := oT0 p + 416 * i) (l := 416) (by have := List.mem_range.mp hi; layd)]
    exact (h.rows i (List.mem_range.mp hi)).2
  rw [p1, p2, q1, q2, skK]
  rfl

end

/-! ## The return -/

theorem post {p : Params} (hF : PFacts p) {s₀ s : State} (hp : TPre (YK p) s₀) (h : Done p s₀ s) :
    Spec.MlDsa.Outcome (fun b => keyGenInternal p b (xiOf s₀)) (accV s₀ s)
      (bytesAt s.mem (Buf.addr s₀ ⟨1, 0, p.pkLen⟩) p.pkLen, bytesAt s.mem (Buf.addr s₀ ⟨2, 0, p.skLen⟩) p.skLen) := by
  obtain ⟨A, S, hk, htr⟩ := h.ex
  rw [pk_bytes hF hp hk] at htr
  rw [pk_bytes hF hp hk, sk_bytes hF hp hk htr]
  exact Proof.MlDsa.KeyGen.outcome_keyGen (by have := hF.l; omega_using [this])
    (by have := hk.good; rwa [Nat.add_zero, Nat.mul_comm] at this)

end VG.Proof.MlDsa.X86.KeyGen

end

end

/-! ### `MlDsa.X86.Sample.RejBounded`, which only this module used -/

section

/-! ### `MlDsa.Sample.HalfByteVal`, which only this module used -/

section

/-!
# ML-DSA: the coefficient of a half-byte, without a branch

An implementation can compute the coefficient `rbC η b` of an accepted
half-byte (`HalfByte.lean`) modulo `q` without a branch or a table (`hbVal`):
`b mod 5` by subtracting 10 and then 5 where they are no greater (`csubV`, a
subtraction plus the subtrahend masked by its borrow), and `(η - b') mod q` as
`η - b'` plus `q` masked by the borrow (`etaV`); `hbVal_eq` checks it on the
accepted half-bytes by evaluation.
-/

@[expose] public section

namespace VG.Proof.MlDsa.Sample

open VG.Spec.MlDsa

/-- `x - s` if `s ≤ x`: `x - s` plus `s` masked by the borrow. -/
def csubV (s x : BitVec 32) : BitVec 32 :=
  x - s + (0#32 - (BitVec.ofBool (decide (x.toNat < s.toNat))).setWidth 32 &&& s)

/-- `(η - x) mod q`: `η - x` plus `q` masked by the borrow. -/
def etaV (η x : BitVec 32) : BitVec 32 :=
  η - x + (0#32 - (BitVec.ofBool (decide (η.toNat < x.toNat))).setWidth 32 &&& 8380417#32)

/-- The coefficient of the half-byte `x`, modulo `q`, computed without a
branch: `η - (x mod 5)` for `η = 2`, `η - x` for `η = 4`. -/
def hbVal : Nat → BitVec 32 → BitVec 32
  | 2, x => etaV 2 (csubV 5 (csubV 10 x))
  | _, x => etaV 4 x

theorem hbVal_eq2 : ∀ b < 15, hbVal 2 (BitVec.ofNat 32 b) = zw (ofInt (rbC 2 b)) := by decide

theorem hbVal_eq4 : ∀ b < 9, hbVal 4 (BitVec.ofNat 32 b) = zw (ofInt (rbC 4 b)) := by decide

theorem hbVal_eq {η : Nat} (hη : η = 2 ∨ η = 4) {b : Nat} (hb : b < rbB η) :
    hbVal η (BitVec.ofNat 32 b) = zw (ofInt (rbC η b)) := by
  rcases hη with rfl | rfl
  · exact hbVal_eq2 b hb
  · exact hbVal_eq4 b hb

end VG.Proof.MlDsa.Sample

end

end

/-!
# ML-DSA on x86 (32-bit): `vg_mldsa_rej_bounded_poly`

A pass of `N` iterations (`rbPass N`, `N` = 272, then 544 if that keeps
fewer than 256 coefficients) is the SHAKE256 output of the seed, `N` bytes,
at `scratch + 840` (`sponge_piece'`), then a branch on the public `η` to its
loop, iteration `t` of which starts with the coefficients
`LA s₀ t = rbFold η [] ((H(ρ, 544)).take t)`
(`Proof/MlDsa/Sample/RejBounded.lean`; the first `N` bytes of `H(ρ, 544)` are
`H(ρ, N)`) stored at `a`, `edi` after them and `ecx` counting them
(`Loop N`). After the first pass the coefficients are those of 544 iterations
either way (`Done`): if it kept 256, the iterations after it change nothing
(`LA_full'`). The end returns whether there are 256. A
half-byte is tried (`try_piece`) as `hbTry` does: its coefficient, computed
without a branch (`hbVal`), is stored if it is accepted.

Constant time: two runs whose leaks (`rejBoundedLeak`) agree accept the
half-bytes of each byte alike (`oks_at`) and so have sampled as many
coefficients after each iteration (`LA_len`): the branches (whether to start
again among them), the counter
and the addresses of the stores agree; the coefficient is computed and
stored by code the taint analysis proves constant time from `edi` alone.
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86.Sample.RejBounded

open VG VG.X86 VG.Impl.MlKem.X86
open VG.Proof.MlKem.X86
open VG.Proof.MlDsa.X86.Sample
open VG.Proof.MlDsa.Sample
open VG.Impl.MlDsa.X86.Sample (argOp rbVal rbTry rbLoad rbHi rbEnd rbBody rbLoop rbPass rbBound retJ qImm sponge csub etaSub)
open VG.Spec.MlDsa (Zq q H n ofInt halfByteOk rejBoundedLeak)
open VG.Proof.MlDsa (coeffAt)
open VG.Spec.Sha3 (bytesAt)
open VG.Proof.MlKem.X86.Sample (cR E1)
open VG.Proof.MlDsa.X86.Sample.RejNtt (nil_piece zw_ofNat)

/-- The layout of a pass: `rejBounded(seed, eta, a, scratch)`, 66 bytes of
seed, `N` bytes of SHAKE256. -/
def LN (N : Nat) : Lay := { nA := 4, iA := 2, iS := 3, rate := 136, outlen := N, mlen := some 66 }

/-- The layout of the longest pass, which the proofs state the function's
facts in (they do not depend on the bytes squeezed). -/
def L : Lay := LN 544

theorem hLN {N : Nat} (hN : N = 272 ∨ N = 544) : (LN N).Ok := by
  rcases hN with rfl | rfl <;>
  exact ⟨by decide, by decide, by decide, by decide, by decide, fun k hk => by cases hk; decide,
    ⟨_, by native_taint_decide⟩, ⟨_, by native_taint_decide⟩, ⟨_, by native_taint_decide⟩, ⟨_, by native_taint_decide⟩⟩

theorem hL : L.Ok := hLN (.inr rfl)

/-- `η`. -/
abbrev η (s₀ : State) : Nat := (arg s₀ 1).toNat

/-- The precondition. -/
def BPre (s₀ : State) : Prop := Pre L s₀ ∧ (η s₀ = 2 ∨ η s₀ = 4)

/-- The pointers and `esp` agree, and so does the leak. -/
def BPub (s₀ s₀' : State) : Prop :=
  PubP L s₀ s₀' ∧ rejBoundedLeak (η s₀) (L.Msg s₀) = rejBoundedLeak (η s₀') (L.Msg s₀')

/-! ## The XOF output and the coefficients it gives -/

/-- The XOF output. -/
abbrev X (s₀ : State) : List Byte := L.out s₀

/-- Byte `t` of it. -/
abbrev zb (s₀ : State) (t : Nat) : Byte := (X s₀).getD t 0

/-- The coefficients sampled after `t` iterations. -/
abbrev LA (s₀ : State) (t : Nat) : List Zq := rbFold (η s₀) [] ((X s₀).take t)

theorem X_eq (s₀ : State) : X s₀ = H (L.Msg s₀) 544 := (H_eq _ _).symm

theorem X_length (s₀ : State) : (X s₀).length = 544 := by rw [X_eq]; exact H_length _ _

theorem LA_zero (s₀ : State) : LA s₀ 0 = [] := by simp [LA, rbFold]

/-- The output of a pass is the first `N` bytes of `X`. -/
theorem out_getD {N : Nat} (hN : N ≤ 544) (s₀ : State) {p : Nat} (hp : p < N) :
    ((LN N).out s₀).getD p 0 = zb s₀ p := by
  have e : (LN N).out s₀ = H (L.Msg s₀) N := (H_eq _ _).symm
  rw [e, zb, X_eq, ← H_take (L.Msg s₀) hN, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hp,
    ← List.getD_eq_getElem?_getD]

/-- 256 coefficients after the first pass are those of the whole loop. -/
theorem LA_full' (s₀ : State) (h : (LA s₀ 272).length = 256) : LA s₀ 544 = LA s₀ 272 := by
  have e : (X s₀).take 544 = (X s₀).take 272 ++ ((X s₀).take 544).drop 272 := by
    conv => lhs; rw [← List.take_append_drop 272 ((X s₀).take 544)]
    rw [List.take_take, Nat.min_eq_left (by decide : 272 ≤ 544)]
  simp only [LA]
  rw [e, rbFold_append]
  exact rbFold_full h _

theorem LA_succ (s₀ : State) {t : Nat} (ht : t < 544) : LA s₀ (t + 1) = rbStep (η s₀) (LA s₀ t) (zb s₀ t) := by
  simp only [LA]
  rw [List.take_add_one, List.getElem?_eq_getElem (by rw [X_length]; exact ht), Option.toList_some,
    rbFold_snoc]
  show _ = rbStep _ _ ((X s₀).getD t 0)
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [X_length]; exact ht), Option.getD_some]

namespace BPub
variable {s₀ s₀' : State} (hq : BPub s₀ s₀')
include hq

theorem eη : η s₀ = η s₀' := by rw [η, η, hq.1.2 1 (by decide)]

theorem oks : (X s₀).map (hbOks (η s₀)) = (X s₀').map (hbOks (η s₀)) := by
  have h := hq.2
  rw [← hq.eη] at h
  rw [X_eq, X_eq]
  exact leak_hbOks h (B := 544) (by decide)

theorem oks_at {t : Nat} (ht : t < 544) : hbOks (η s₀) (zb s₀ t) = hbOks (η s₀) (zb s₀' t) := by
  have := congrArg (fun l => l[t]?) hq.oks
  simp only [List.getElem?_map, List.getElem?_eq_getElem (show t < (X s₀).length by rw [X_length]; exact ht),
    List.getElem?_eq_getElem (show t < (X s₀').length by rw [X_length]; exact ht), Option.map_some,
    Option.some.injEq] at this
  simp only [zb, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (show t < (X s₀).length by rw [X_length]; exact ht),
    List.getElem?_eq_getElem (show t < (X s₀').length by rw [X_length]; exact ht), Option.getD_some]
  exact this

theorem LA_len (t : Nat) : (LA s₀ t).length = (LA s₀' t).length := by
  simp only [LA]
  rw [← hq.eη]
  exact rbFold_length_congr rfl (by rw [List.map_take, List.map_take, hq.oks])

end BPub

/-! ## The state of the loop -/

/-- The arguments are intact. -/
abbrev Args (s₀ s : State) : Prop := ∀ i < L.nA, s.mem.readW (argAddr s₀ i) 32 = arg s₀ i

/-- After `t` of the `N` iterations of a pass, with the coefficients `La`
stored. -/
structure Loop (N : Nat) (s₀ : State) (t : Nat) (La : List Zq) (s : State) : Prop extends Base L s₀ s where
  nle : N ≤ 544
  args : Args s₀ s
  out : ∀ p < N, s.mem (L.sA s₀ + BitVec.ofNat 64 (840 + p)) = zb s₀ p
  esi : s.gpr .esi = L.sP s₀ + BitVec.ofNat 32 (840 + t)
  len : La.length ≤ 256
  edi : s.gpr .edi = L.aP s₀ + BitVec.ofNat 32 (4 * La.length)
  ecx : s.gpr .ecx = BitVec.ofNat 32 La.length
  stored : Stored s.mem (L.aA s₀) La

theorem Loop.flags {N : Nat} {s₀ s s' : State} {t : Nat} {La : List Zq} (h : Loop N s₀ t La s)
    (hsp : s'.gpr .esp = s.gpr .esp) (hsi : s'.gpr .esi = s.gpr .esi)
    (hdi : s'.gpr .edi = s.gpr .edi) (hcx : s'.gpr .ecx = s.gpr .ecx)
    (hm : s'.mem = s.mem) (hr : s'.rd = s.rd) (hw : s'.wr = s.wr) : Loop N s₀ t La s' :=
  ⟨⟨by rw [hsp, h.esp], by rw [hr, h.rd], by rw [hw, h.wr], by rw [hm]; exact h.frame⟩, h.nle,
    fun i hi => by rw [hm]; exact h.args i hi, by rw [hm]; exact h.out, by rw [hsi, h.esi], h.len, by rw [hdi, h.edi], by rw [hcx, h.ecx],
    by rw [hm]; exact h.stored⟩

/-! ## A half-byte -/

/-- The coefficient of the half-byte in `edx`, into `ebx`. -/
theorem rbVal_run {e : Nat} (he : e = 2 ∨ e = 4) (s : State) :
    WP isa (.block (rbVal e)) s fun s' => s'.gpr .ebx = hbVal e (s.gpr .edx) ∧ s'.mem = s.mem ∧
      s'.rd = s.rd ∧ s'.wr = s.wr ∧ ∀ r, r ≠ .edx → r ≠ .ebx → s'.gpr r = s.gpr r := by
  have hqi : qImm = 8380417#32 := rfl
  apply WP.of_runBlock
  rcases he with rfl | rfl
  · simp only [reduceCtorEq, ↓reduceIte, Nat.reducePow, rbVal, Impl.MlDsa.X86.Sample.csub, etaSub, List.cons_append,
      List.nil_append, runBlock_cons, runStep_some, runBlock_nil, exec, execAlu, readSrc, State.setReg,
      arithFlags, State.setFlags, Option.bind_some, Option.map_some, BitVec.sub_self, hqi, 
      Option.some.injEq, exists_eq_left']
    refine ⟨by simp [hbVal, etaV, csubV], trivial, trivial, trivial, fun r h1 h2 => by simp [h1, h2]⟩
  · simp only [reduceCtorEq, ↓reduceIte, Nat.reducePow, rbVal, etaSub, runBlock_cons, runStep_some, runBlock_nil, exec,
      execAlu, readSrc, State.setReg,
      arithFlags, State.setFlags, Option.bind_some, Option.map_some, BitVec.sub_self, hqi, 
      Option.some.injEq, exists_eq_left']
    refine ⟨by simp [hbVal, etaV], trivial, trivial, trivial, fun r h1 h2 => by simp [h1, h2]⟩

/-- The store block: `a[j] ← ebx`, `j` incremented. -/
abbrev stBlk : List Instr := [.store (at_ .edi 0) .ebx, .alu .add .edi (.imm 4), .alu .add .ecx (.imm 1)]

theorem store_ok {N : Nat} {s₀ : State} (hp : BPre s₀) {t : Nat} {La : List Zq} (x : Zq) (hl : La.length < 256) {s : State}
    (h : Loop N s₀ t La s) (hbx : s.gpr .ebx = zw x) :
    WP isa (.block stBlk) s fun s' => Loop N s₀ t (La ++ [x]) s' ∧ s'.gpr .eax = s.gpr .eax := by
  have ha := hp.1.a_fit
  have ea : (L.aP s₀ + BitVec.ofNat 32 (4 * La.length) + BitVec.ofNat 32 0).setWidth 64 =
      coeffAddr (L.aA s₀) La.length := by
    rw [ea_add (by simp only [L, LN] at ha ⊢; omega_using [hl, ha])]; rfl
  have hin : InRegions s.wr (coeffAddr (L.aA s₀) La.length) 4 := hp.1.inA h.wr hl
  apply WP.of_runBlock
  simp only [reduceCtorEq, ↓reduceIte, Nat.reducePow, at_, runBlock_cons, runStep_some, runBlock_nil, exec, execAlu, readSrc,
    State.ea, State.store32, State.setReg, arithFlags, State.setFlags, Option.bind_some, h.edi, ea, hin,
    hbx, Option.some.injEq, exists_eq_left']
  have fa : Frame [L.aR s₀] s.mem (s.mem.writeW (coeffAddr (L.aA s₀) La.length) (zw x)) :=
    (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (coeff_contains _ hl)
  have hn := h.nle
  refine ⟨⟨⟨by simp [h.esp], h.rd, h.wr, h.frame.writeW (r := L.aR s₀) (by simp) _
    (coeff_contains _ hl)⟩, h.nle, args_frame hp.1 h.args fa fun r hr => ?_, fun p hp' => ?_, by simp [h.esi],
    (by simp only [List.length_append, List.length_singleton]; omega_using [hl]), ?_, ?_,
    stored_snoc h.stored hl x⟩, by simp⟩
  · simp only [List.mem_singleton] at hr; subst hr
    exact hp.1.a_g.symm
  · refine (fa _ fun r hr hc => ?_).trans (h.out p hp')
    simp only [List.mem_singleton] at hr; subst hr
    exact hp.1.a_s _ hc ((hp.1.sub_s (o := 840 + p) (n := 1) (by omega_using [hp', hn])) _ (Region.contains_self _ _))
  · simp only [ite_true, List.length_append, List.length_singleton]
    rw [show (4 : BitVec 32) = BitVec.ofNat 32 4 from rfl, add_ofNat_add]; congr 2
  · simp only [ite_true, h.ecx, List.length_append, List.length_singleton]
    rw [show (1 : BitVec 32) = BitVec.ofNat 32 1 from rfl, ofNat_add_ofNat]

/-- An accepted half-byte `b` in `edx`: its coefficient stored. -/
theorem acc_ok {e N : Nat} (he : e = 2 ∨ e = 4) {s₀ : State} (hp : BPre s₀) {t : Nat} {La : List Zq} {b : Nat}
    (hb : b < rbB e) (hl : La.length < 256) {s : State} (h : Loop N s₀ t La s)
    (hdx : s.gpr .edx = BitVec.ofNat 32 b) :
    WP isa (.block (rbVal e ++ stBlk)) s fun s' =>
      Loop N s₀ t (La ++ [ofInt (rbC e b)]) s' ∧ s'.gpr .eax = s.gpr .eax := by
  rw [WP.block_append_iff]
  refine (rbVal_run he s).mono fun s1 ⟨hbx, hm, hr, hw, hg⟩ => ?_
  refine (store_ok hp _ hl (h.flags (hg _ (by decide) (by decide)) (hg _ (by decide) (by decide))
    (hg _ (by decide) (by decide)) (hg _ (by decide) (by decide)) hm hr hw)
    (by rw [hbx, hdx, hbVal_eq he hb])).mono fun s2 ⟨h2, e2⟩ => ⟨h2, by rw [e2, hg _ (by decide) (by decide)]⟩

/-- A half-byte `hb s₀` in `edx` tried, with `eax = E s₀` and the facts `X s₀` kept. -/
theorem try_piece {e N : Nat} (he : e = 2 ∨ e = 4) (t : Nat) (La : State → List Zq) (hb E : State → Nat)
    (X : State → Prop)
    (hpub : ∀ s₀ s₀', BPre s₀ → BPre s₀' → BPub s₀ s₀' →
      (La s₀).length = (La s₀').length ∧ decide (hb s₀ < rbB (η s₀)) = decide (hb s₀' < rbB (η s₀')))
    (tc : TaintOk [] (.block [.alu .cmp .edx (.imm (rbBound e))]))
    (ts : TaintOk [.edi] (.block (rbVal e ++ stBlk))) :
    Piece BPre BPub
      (fun s₀ s => ((Loop N s₀ t (La s₀) s ∧ s.gpr .edx = BitVec.ofNat 32 (hb s₀) ∧
        s.gpr .eax = BitVec.ofNat 32 (E s₀) ∧ (La s₀).length < 256 ∧ hb s₀ < 16) ∧ η s₀ = e) ∧ X s₀)
      (fun s₀ s => ((Loop N s₀ t (hbTry (η s₀) (La s₀) (hb s₀)) s ∧ s.gpr .eax = BitVec.ofNat 32 (E s₀)) ∧
        η s₀ = e) ∧ X s₀)
      (rbTry e) := by
  obtain ⟨_, tc⟩ := tc
  obtain ⟨_, ts⟩ := ts
  have hbnd : (rbBound e).toNat = rbB e := by rcases he with rfl | rfl <;> rfl
  refine Piece.seq (B := fun s₀ s => (((Loop N s₀ t (La s₀) s ∧ s.gpr .edx = BitVec.ofNat 32 (hb s₀) ∧
      s.gpr .eax = BitVec.ofNat 32 (E s₀) ∧ (La s₀).length < 256 ∧ hb s₀ < 16) ∧ η s₀ = e) ∧ X s₀) ∧
      eval .b s = some (decide (hb s₀ < rbB (η s₀)))) ?_
    (Piece.ite (fun s₀ => decide (hb s₀ < rbB (η s₀))) (fun _ _ _ h => h.2)
      (fun s₀ s₀' h₀ h₀' hq => (hpub s₀ s₀' h₀ h₀' hq).2) ?_ ?_)
  · refine Piece.taint [] (fun s₀ s hp ha => ?_) (fun _ _ _ _ _ _ _ _ _ r hr => absurd hr (by simp)) tc
    obtain ⟨⟨⟨h, hdx, hax, hl, h16⟩, hη⟩, hx⟩ := ha
    apply WP.of_runBlock
    simp only [runBlock_cons, runStep_some, runBlock_nil, exec, execAlu, readSrc, arithFlags, State.setFlags,
      Option.bind_some, Option.some.injEq, exists_eq_left']
    refine ⟨⟨⟨⟨h.flags rfl rfl rfl rfl rfl rfl rfl, hdx, hax, hl, h16⟩, hη⟩, hx⟩, ?_⟩
    simp only [eval, hdx, hbnd, toNat_ofNat32 (show hb s₀ < 2 ^ 32 by omega_using [h16]), hη]
  · refine Piece.taint [.edi] (fun s₀ s hp ⟨⟨⟨⟨⟨h, hdx, hax, hl, _⟩, hη⟩, hx⟩, _⟩, hb'⟩ => ?_)
      (fun s₀ s₀' s s' h₀ h₀' hq ⟨⟨⟨⟨⟨h, _⟩, _⟩, _⟩, _⟩, _⟩ ⟨⟨⟨⟨⟨h', _⟩, _⟩, _⟩, _⟩, _⟩ r hr => ?_) ts
    · have hb2 : hb s₀ < rbB e := hη ▸ of_decide_eq_true hb'
      refine (acc_ok he hp hb2 hl h hdx).mono fun s' ⟨h1, h2⟩ => ⟨⟨⟨?_, by rw [h2, hax]⟩, hη⟩, hx⟩
      rw [hη, hbTry_eq he, ifT hb2]; exact h1
    · simp only [List.mem_singleton] at hr
      subst hr
      rw [h.edi, h'.edi, hq.1.aP hL, (hpub s₀ s₀' h₀ h₀' hq).1]
  · exact nil_piece fun s₀ s _ ⟨⟨⟨⟨⟨h, _, hax, _⟩, hη⟩, hx⟩, _⟩, hb'⟩ => by
      refine ⟨⟨⟨?_, hax⟩, hη⟩, hx⟩
      rw [hη, hbTry_eq he, ifF (hη ▸ of_decide_eq_false hb')]; exact h

/-! ## An iteration -/

/-- The half-bytes of byte `t`. -/
abbrev lo (s₀ : State) (t : Nat) : Nat := (zb s₀ t).toNat % 16
abbrev hi (s₀ : State) (t : Nat) : Nat := (zb s₀ t).toNat / 16

/-- The coefficients after the low half-byte of byte `t`. -/
abbrev L1 (s₀ : State) (t : Nat) : List Zq := hbTry (η s₀) (LA s₀ t) (lo s₀ t)

theorem ok_bound {s₀ : State} (hp : BPre s₀) (b : Nat) :
    halfByteOk (η s₀) b = if b < rbB (η s₀) then 1 else 0 := halfByteOk_eq hp.2 b

theorem lo_pub {s₀ s₀' : State} (hp : BPre s₀) (hq : BPub s₀ s₀') {t : Nat} (ht : t < 544) :
    decide (lo s₀ t < rbB (η s₀)) = decide (lo s₀' t < rbB (η s₀')) := by
  have h := congrArg Prod.fst (hq.oks_at ht)
  simp only [hbOks] at h
  rw [ok_bound hp, ok_bound hp] at h
  rw [← hq.eη]
  by_cases h1 : lo s₀ t < rbB (η s₀) <;> by_cases h2 : lo s₀' t < rbB (η s₀) <;>
    simp only [h1, h2, ↓reduceIte, decide_true, decide_false] at h ⊢ <;> omega

theorem hi_pub {s₀ s₀' : State} (hp : BPre s₀) (hq : BPub s₀ s₀') {t : Nat} (ht : t < 544) :
    decide (hi s₀ t < rbB (η s₀)) = decide (hi s₀' t < rbB (η s₀')) := by
  have h := congrArg Prod.snd (hq.oks_at ht)
  simp only [hbOks] at h
  rw [ok_bound hp, ok_bound hp] at h
  rw [← hq.eη]
  by_cases h1 : hi s₀ t < rbB (η s₀) <;> by_cases h2 : hi s₀' t < rbB (η s₀) <;>
    simp only [h1, h2, ↓reduceIte, decide_true, decide_false] at h ⊢ <;> omega

theorem L1_len {s₀ s₀' : State} (hq : BPub s₀ s₀') {t : Nat} (ht : t < 544) :
    (L1 s₀ t).length = (L1 s₀' t).length := by
  have h := congrArg Prod.fst (hq.oks_at ht)
  simp only [hbOks] at h
  simp only [L1]
  rw [hbTry_length, hbTry_length, hq.LA_len t, h, hq.eη]

theorem LA_step {s₀ : State} {t : Nat} (ht : t < 544) :
    LA s₀ (t + 1) = if (LA s₀ t).length < 256 then
      (if (L1 s₀ t).length < 256 then hbTry (η s₀) (L1 s₀ t) (hi s₀ t) else L1 s₀ t) else LA s₀ t := by
  rw [LA_succ s₀ ht, rbStep]

theorem load_ok {N : Nat} {s₀ : State} (hp : BPre s₀) {t : Nat} (ht : t < N) {s : State} (h : Loop N s₀ t (LA s₀ t) s) :
    WP isa (.block rbLoad) s fun s' => Loop N s₀ t (LA s₀ t) s' ∧ s'.gpr .edx = BitVec.ofNat 32 (lo s₀ t) ∧
      s'.gpr .eax = BitVec.ofNat 32 (zb s₀ t).toNat ∧ eval .b s' = some (decide ((LA s₀ t).length < 256)) := by
  have hs := hp.1.s_fit
  have hn := h.nle
  have e0 : (L.sP s₀ + BitVec.ofNat 32 (840 + t) + BitVec.ofNat 32 0).setWidth 64 =
      L.sA s₀ + BitVec.ofNat 64 (840 + t) := by
    rw [ea_add (by simp only [L, LN] at hs ⊢; omega_using [ht, hs, hn])]; rfl
  have i0 := hp.1.inS' h.wr (o := 840 + t) (n := 1) (by omega_using [ht, hn])
  have v0 := h.out t ht
  have hl := h.len
  apply WP.of_runBlock
  simp only [reduceCtorEq, ↓reduceIte, rbLoad, at_, runBlock_cons, runStep_some, runBlock_nil, exec,
    execAlu, readSrc, State.ea, State.load8, State.setReg, arithFlags, State.setFlags,
    Option.map_some, Option.bind_some, h.esi, e0, i0, v0, Option.some.injEq, exists_eq_left']
  refine ⟨h.flags (by simp) (by simp) (by simp) (by simp) rfl rfl rfl, ?_, ?_, ?_⟩
  · refine eq_ofNat_of_toNat ?_
    rw [show (15 : BitVec 32) = BitVec.ofNat 32 (2 ^ 4 - 1) from rfl, toNat_and_mask _ _ (by decide), toNat_byte32]
  · exact eq_ofNat_of_toNat (toNat_byte32 _)
  · simp only [eval, h.ecx, toNat_ofNat32 (show (LA s₀ t).length < 2 ^ 32 by omega_using [hl])]
    rfl

theorem hi_ok {N : Nat} {s₀ : State} {t : Nat} {La : List Zq} {s : State} (h : Loop N s₀ t La s)
    (hax : s.gpr .eax = BitVec.ofNat 32 (zb s₀ t).toNat) :
    WP isa (.block rbHi) s fun s' => Loop N s₀ t La s' ∧ s'.gpr .edx = BitVec.ofNat 32 (hi s₀ t) ∧
      s'.gpr .eax = BitVec.ofNat 32 (hi s₀ t) ∧ eval .b s' = some (decide (La.length < 256)) := by
  have hl := h.len
  have hz := (zb s₀ t).isLt
  have hv : s.gpr .eax >>> 4 = BitVec.ofNat 32 (hi s₀ t) := by
    rw [hax]; exact eq_ofNat_of_toNat (by rw [toNat_shr, toNat_ofNat32 (by omega_using [])])
  apply WP.of_runBlock
  simp only [reduceCtorEq, ↓reduceIte, Nat.reduceLeDiff, Nat.reduceEqDiff, Nat.reduceSub, and_self, rbHi, runBlock_cons, runStep_some, runBlock_nil, exec, execAlu,
    execShift, readSrc, State.setReg, arithFlags, State.setFlags, Option.map_some, Option.bind_some, hv,
    Option.some.injEq, exists_eq_left']
  refine ⟨h.flags (by simp) (by simp) (by simp) (by simp) rfl rfl rfl, by simp, by simp, ?_⟩
  simp only [eval, h.ecx, toNat_ofNat32 (show La.length < 2 ^ 32 by omega_using [hl])]
  rfl

/-- The end test: `esi - scratch` against `840 + N`. -/
theorem end_cmp {t N : Nat} (ht : t < N) (hN : N ≤ 544) (p : BitVec 32) :
    (p + BitVec.ofNat 32 (840 + t) + 1 - p - BitVec.ofNat 32 (840 + N) == 0) = decide (t + 1 = N) := by
  have e : p + BitVec.ofNat 32 (840 + t) + 1 - p - BitVec.ofNat 32 (840 + N) =
      BitVec.ofNat 32 (840 + t + 1) - BitVec.ofNat 32 (840 + N) := by
    rw [BitVec.add_assoc, BitVec.add_comm p, BitVec.add_sub_cancel, show (1 : BitVec 32) = BitVec.ofNat 32 1 from rfl,
      BitVec.ofNat_add_ofNat]
  rw [e]
  by_cases h : t + 1 = N
  · subst h; simp [Nat.add_assoc]
  · have ne : BitVec.ofNat 32 (840 + t + 1) ≠ BitVec.ofNat 32 (840 + N) := fun e => h (by
      have := congrArg BitVec.toNat e
      simp only [BitVec.toNat_ofNat] at this
      rw [Nat.mod_eq_of_lt (by omega_using [ht, hN]), Nat.mod_eq_of_lt (by omega_using [ht, hN])] at this
      omega_using [this])
    simp only [h, decide_false, beq_eq_false_iff_ne, ne_eq]
    intro z
    have h2 := congrArg (· + BitVec.ofNat 32 (840 + N)) z
    rw [BitVec.sub_add_cancel] at h2
    exact ne (h2.trans (by simp))

theorem end_ok {N : Nat} {s₀ : State} (hp : BPre s₀) {t : Nat} (ht : t < N) {La : List Zq} {s : State}
    (h : Loop N s₀ t La s) :
    WP isa (.block (rbEnd N)) s
      fun s' => Loop N s₀ (t + 1) La s' ∧ eval .ne s' = some (decide (t + 1 < N)) := by
  have hn := h.nle
  have a₃ := h.argEa (i := 3)
  have i₃ := h.argIn hp.1 (i := 3) (by decide)
  have v₃ := h.args 3 (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd] at a₃
  apply WP.of_runBlock
  simp only [reduceCtorEq, ↓reduceIte, Nat.reducePow, rbEnd, VG.Impl.MlDsa.X86.Sample.outOff, argOp, at_,
    runBlock_cons, runStep_some, runBlock_nil, exec, execAlu, readSrc, State.ea, State.load32, State.setReg,
    arithFlags, State.setFlags, Option.bind_some, Option.map_some, a₃, i₃, v₃, Option.some.injEq, exists_eq_left']
  refine ⟨⟨⟨by simp [h.esp], h.rd, h.wr, h.frame⟩, h.nle, h.args, h.out, ?_, h.len, by simp [h.edi], by simp [h.ecx],
    h.stored⟩, ?_⟩
  · simp only [ite_true, h.esi]
    rw [show (1 : BitVec 32) = BitVec.ofNat 32 1 from rfl, add_ofNat_add]; congr 2
  · simp only [eval, h.esi, Option.map_some]
    rw [show L.sP s₀ = arg s₀ 3 from rfl, end_cmp ht hn]
    simp only [Option.some.injEq]
    by_cases e : t + 1 = N
    · simp [e]
    · simp only [e, decide_false, Bool.not_false]
      exact (decide_eq_true (by omega_using [ht, e])).symm

theorem body_piece {e N : Nat} (he : e = 2 ∨ e = 4) (hN : N ≤ 544) (t : Nat) (ht' : t < N)
    (tc : TaintOk [] (.block [.alu .cmp .edx (.imm (rbBound e))]))
    (ts : TaintOk [.edi] (.block (rbVal e ++ stBlk))) (te : TaintOk [.esp] (.block (rbEnd N))) :
    Piece BPre BPub (fun s₀ s => Loop N s₀ t (LA s₀ t) s ∧ η s₀ = e)
      (fun s₀ s => (Loop N s₀ (t + 1) (LA s₀ (t + 1)) s ∧ η s₀ = e) ∧ eval .ne s = some (decide (t + 1 < N)))
      (rbBody e N) := by
  have ht : t < 544 := by omega_using [hN, ht']
  obtain ⟨hte, te⟩ := te
  refine Piece.seq (B := fun s₀ s => (Loop N s₀ t (LA s₀ t) s ∧ s.gpr .edx = BitVec.ofNat 32 (lo s₀ t) ∧
      s.gpr .eax = BitVec.ofNat 32 (zb s₀ t).toNat ∧ eval .b s = some (decide ((LA s₀ t).length < 256))) ∧
      η s₀ = e) ?_ (Piece.seq (B := fun s₀ s => Loop N s₀ t (LA s₀ (t + 1)) s ∧ η s₀ = e) ?_
        (Piece.taint (hc := hte) [.esp] (fun s₀ s hp ⟨h, hη⟩ => (end_ok hp ht' h).mono fun s' ⟨h', hc⟩ => ⟨⟨h', hη⟩, hc⟩)
          (fun s₀ s₀' s s' _ _ hq ⟨h, _⟩ ⟨h', _⟩ r hr => by
            simp only [List.mem_singleton] at hr
            subst hr
            rw [h.esp, h'.esp, hq.1.e1]) te))
  · refine Piece.taint [.esi] (fun s₀ s hp ⟨h, hη⟩ => (load_ok hp ht' h).mono fun s' h' => ⟨h', hη⟩)
      (fun s₀ s₀' s s' _ _ hq ⟨h, _⟩ ⟨h', _⟩ r hr => ?_) (by native_taint_decide)
    simp only [List.mem_singleton] at hr
    subst hr
    rw [h.esi, h'.esi, hq.1.sP hL]
  refine Piece.ite (fun s₀ => decide ((LA s₀ t).length < 256)) (fun _ _ _ h => h.1.2.2.2)
    (fun s₀ s₀' _ _ hq => by rw [hq.LA_len t]) ?_ ?_
  · -- the low half-byte, then the high one
    refine Piece.seq ((try_piece he t (fun s₀ => LA s₀ t) (fun s₀ => lo s₀ t) (fun s₀ => (zb s₀ t).toNat)
      (fun s₀ => (LA s₀ t).length < 256) (fun s₀ s₀' h₀ _ hq => ⟨hq.LA_len t, lo_pub h₀ hq ht⟩) tc ts).mono
        (fun s₀ s _ ⟨⟨⟨h, hdx, hax, _⟩, hη⟩, hb⟩ =>
          ⟨⟨⟨h, hdx, hax, of_decide_eq_true hb, Nat.mod_lt _ (by decide)⟩, hη⟩, of_decide_eq_true hb⟩)
        fun _ _ _ h => h) ?_
    refine Piece.seq (B := fun s₀ s => ((Loop N s₀ t (L1 s₀ t) s ∧ s.gpr .edx = BitVec.ofNat 32 (hi s₀ t) ∧
        s.gpr .eax = BitVec.ofNat 32 (hi s₀ t) ∧ eval .b s = some (decide ((L1 s₀ t).length < 256))) ∧
        η s₀ = e) ∧ (LA s₀ t).length < 256)
      (Piece.taint [] (fun s₀ s _ ⟨⟨⟨h, hax⟩, hη⟩, hx⟩ => (hi_ok h hax).mono fun s' h' => ⟨⟨h', hη⟩, hx⟩)
        (fun _ _ _ _ _ _ _ _ _ r hr => absurd hr (by simp)) (by native_taint_decide)) ?_
    refine Piece.ite (fun s₀ => decide ((L1 s₀ t).length < 256)) (fun _ _ _ h => h.1.1.2.2.2)
      (fun s₀ s₀' _ _ hq => by rw [L1_len hq ht]) ?_ ?_
    · refine (try_piece he t (fun s₀ => L1 s₀ t) (fun s₀ => hi s₀ t) (fun s₀ => hi s₀ t)
        (fun s₀ => (LA s₀ t).length < 256 ∧ (L1 s₀ t).length < 256)
        (fun s₀ s₀' h₀ _ hq => ⟨L1_len hq ht, hi_pub h₀ hq ht⟩) tc ts).mono
          (fun s₀ s _ ⟨⟨⟨⟨h, hdx, hax, _⟩, hη⟩, hx⟩, hb⟩ =>
            ⟨⟨⟨h, hdx, hax, of_decide_eq_true hb,
              show (zb s₀ t).toNat / 16 < 16 by have := (zb s₀ t).isLt; omega_using []⟩, hη⟩, hx, of_decide_eq_true hb⟩) ?_
      rintro s₀ s _ ⟨⟨⟨h, -⟩, hη⟩, hx, hx'⟩
      refine ⟨?_, hη⟩
      rw [LA_step ht, ifT hx, ifT hx']; exact h
    · exact nil_piece fun s₀ s _ ⟨⟨⟨⟨h, _⟩, hη⟩, hx⟩, hb⟩ => by
        refine ⟨?_, hη⟩
        rw [LA_step ht, ifT hx, ifF (of_decide_eq_false hb)]; exact h
  · exact nil_piece fun s₀ s _ ⟨⟨⟨h, _⟩, hη⟩, hb⟩ => by
      refine ⟨?_, hη⟩
      rw [LA_step ht, ifF (of_decide_eq_false hb)]; exact h

theorem loop_piece {e N : Nat} (he : e = 2 ∨ e = 4) (h0 : 0 < N) (hN : N ≤ 544)
    (tc : TaintOk [] (.block [.alu .cmp .edx (.imm (rbBound e))]))
    (ts : TaintOk [.edi] (.block (rbVal e ++ stBlk))) (te : TaintOk [.esp] (.block (rbEnd N))) :
    Piece BPre BPub (fun s₀ s => Loop N s₀ 0 (LA s₀ 0) s ∧ η s₀ = e)
      (fun s₀ s => Loop N s₀ N (LA s₀ N) s ∧ η s₀ = e) (.loop (rbBody e N) .ne) :=
  Piece.loop (fun t s₀ s => Loop N s₀ t (LA s₀ t) s ∧ η s₀ = e) h0 fun t ht => body_piece he hN t ht tc ts te

theorem preLN {N : Nat} {s₀ : State} (hp : Pre L s₀) : Pre (LN N) s₀ :=
  ⟨hp.sp, hp.sp', hp.rd, hp.wr, hp.d_a, hp.d_s, hp.d_g, hp.a_s, hp.a_g, hp.s_g, hp.ret_d, hp.ret_a, hp.ret_s,
    hp.ret_g, hp.stk_d, hp.stk_a, hp.stk_s, hp.stk_g, hp.d_fit, hp.a_fit, hp.s_fit, hp.ml_lt⟩

theorem baseLN {N : Nat} {s₀ s : State} (h : Base L s₀ s) : Base (LN N) s₀ s := ⟨h.esp, h.rd, h.wr, h.frame⟩

/-- Before the branch on `η`: `edi = a`, and whether `η = 2` in ZF. -/
def Sel (N : Nat) (s₀ s : State) : Prop :=
  Out (LN N) s₀ s ∧ s.gpr .edi = L.aP s₀ ∧ eval .e s = some (decide (η s₀ = 2))

theorem sel_piece {N : Nat} : Piece BPre BPub (Out (LN N)) (Sel N)
    (.block [.mov .edi (.mem (argOp 2)), .mov .eax (.mem (argOp 1)), .alu .cmp .eax (.imm 2)]) := by
  refine Piece.taint [.esp] (fun s₀ s hp h => ?_) (fun s₀ s₀' s s' _ _ hq h h' r hr => ?_)
    (by native_taint_decide)
  · have a₁ := h.argEa (i := 1)
    have i₁ := h.argIn (preLN hp.1) (i := 1) (by show 1 < 4; decide)
    have v₁ := h.args 1 (by show 1 < 4; decide)
    have a₂ := h.argEa (i := 2)
    have i₂ := h.argIn (preLN hp.1) (i := 2) (by show 2 < 4; decide)
    have v₂ := h.args 2 (by show 2 < 4; decide)
    simp only [Nat.mul_one, Nat.reduceMul, Nat.reduceAdd] at a₁ a₂
    apply WP.of_runBlock
    simp only [reduceCtorEq, ↓reduceIte, Nat.reduceAdd, Nat.reduceMul, argOp, at_, runBlock_cons, runStep_some, runBlock_nil,
      exec, execAlu, readSrc, State.ea, State.load32, State.setReg, arithFlags, State.setFlags, Option.map_some,
      Option.bind_some, a₁, i₁, v₁, a₂, i₂, v₂, Option.some.injEq, exists_eq_left']
    refine ⟨⟨⟨⟨by simp [h.esp], h.rd, h.wr, h.frame⟩, h.args, by simp [h.esi]⟩, h.out⟩, by simp; rfl, ?_⟩
    simp only [eval, sub_beq_zero]
    rfl
  · simp only [List.mem_singleton] at hr
    subst hr
    rw [h.esp, h'.esp, hq.1.e1]

theorem init_piece {N : Nat} (hN : N = 272 ∨ N = 544) (e : Nat) (b : Bool)
    (hb : ∀ s₀, BPre s₀ → decide (η s₀ = 2) = b → η s₀ = e) :
    Piece BPre BPub (fun s₀ s => Sel N s₀ s ∧ decide (η s₀ = 2) = b) (fun s₀ s => Loop N s₀ 0 (LA s₀ 0) s ∧ η s₀ = e)
    (.block [.alu .add .esi (.imm (BitVec.ofNat 32 840)), .mov .ecx (.imm 0)]) := by
  obtain ⟨hc, ht⟩ : ∃ hc, (VG.X86.taint.check (τr []) (.block [.alu .add .esi (.imm (BitVec.ofNat 32 840)),
      .mov .ecx (.imm 0)]) hc).isSome = true := by
    rcases hN with rfl | rfl <;> exact ⟨_, by native_taint_decide⟩
  have hN' : N ≤ 544 := by omega_using [hN]
  refine Piece.taint (hc := hc) [] (fun s₀ s hp ⟨⟨h, hdi, _⟩, e⟩ => ?_)
    (fun _ _ _ _ _ _ _ _ _ r hr => absurd hr (by simp)) ht
  apply WP.of_runBlock
  simp only [Nat.reducePow, runBlock_cons, runStep_some, runBlock_nil, exec, execAlu, readSrc,
    State.setReg, arithFlags, State.setFlags, Option.bind_some, Option.map_some, Option.some.injEq,
    exists_eq_left']
  rw [LA_zero]
  refine ⟨⟨⟨by simp [h.esp], h.rd, h.wr, h.frame⟩, hN', h.args, fun p hp' => (h.out p hp').trans (out_getD hN' s₀ hp'),
    by simp [h.esi]; rfl, by simp, by simp [hdi], by simp, stored_nil _ _⟩, hb s₀ hp e⟩

theorem branch_piece {N : Nat} (hN : N = 272 ∨ N = 544) :
    Piece BPre BPub (Sel N) (fun s₀ s => Loop N s₀ N (LA s₀ N) s) (.ite .e (rbLoop 2 N) (rbLoop 4 N)) := by
  have h0 : 0 < N := by omega_using [hN]
  have hN' : N ≤ 544 := by omega_using [hN]
  obtain te : TaintOk [.esp] (.block (rbEnd N)) := by rcases hN with rfl | rfl <;> exact ⟨_, by native_taint_decide⟩
  refine Piece.ite (fun s₀ => decide (η s₀ = 2)) (fun _ _ _ h => h.2.2)
    (fun s₀ s₀' _ _ hq => by rw [hq.eη]) ?_ ?_
  · exact (Piece.seq (init_piece hN 2 true fun s₀ _ e => of_decide_eq_true e)
      (loop_piece (Or.inl rfl) h0 hN' ⟨_, by native_taint_decide⟩ ⟨_, by native_taint_decide⟩ te)).mono
      (fun _ _ _ h => h) fun _ _ _ h => h.1
  · exact (Piece.seq (init_piece hN 4 false fun s₀ hp e => hp.2.resolve_left (of_decide_eq_false e))
      (loop_piece (Or.inr rfl) h0 hN' ⟨_, by native_taint_decide⟩ ⟨_, by native_taint_decide⟩ te)).mono
      (fun _ _ _ h => h) fun _ _ _ h => h.1

/-! ## A pass -/

theorem pass_piece {N : Nat} (hN : N = 272 ∨ N = 544) :
    Piece BPre BPub (fun s₀ s => Base L s₀ s ∧ Args s₀ s) (fun s₀ s => Loop N s₀ N (LA s₀ N) s) (rbPass N) :=
  Piece.seq (((sponge_piece' (hLN hN)).pre_mono (fun _ h => preLN h.1) fun _ _ _ _ h => h.1).mono
      (fun _ _ _ ⟨b, a⟩ => ⟨baseLN b, a⟩) fun _ _ _ h => h) <|
    Piece.seq sel_piece (branch_piece hN)

/-- After the passes: the coefficients of 544 iterations. -/
structure Done (s₀ s : State) : Prop extends Base L s₀ s where
  len : (LA s₀ 544).length ≤ 256
  ecx : s.gpr .ecx = BitVec.ofNat 32 (LA s₀ 544).length
  stored : Stored s.mem (L.aA s₀) (LA s₀ 544)

theorem Loop.done {s₀ s : State} (h : Loop 544 s₀ 544 (LA s₀ 544) s) : Done s₀ s :=
  ⟨h.toBase, h.len, h.ecx, h.stored⟩

/-- `ecx < 256`, after the first pass. -/
theorem test_piece : Piece BPre BPub (fun s₀ s => Loop 272 s₀ 272 (LA s₀ 272) s)
    (fun s₀ s => Loop 272 s₀ 272 (LA s₀ 272) s ∧ eval .b s = some (decide ((LA s₀ 272).length < 256)))
    (.block [.alu .cmp .ecx (.imm 256)]) := by
  refine Piece.taint [] (fun s₀ s _ h => ?_) (fun _ _ _ _ _ _ _ _ _ r hr => absurd hr (by simp))
    (by native_taint_decide)
  have hl := h.len
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, execAlu, readSrc, arithFlags, State.setFlags,
    Option.bind_some, Option.some.injEq, exists_eq_left']
  refine ⟨h.flags rfl rfl rfl rfl rfl rfl rfl, ?_⟩
  simp only [eval, h.ecx, toNat_ofNat32 (show (LA s₀ 272).length < 2 ^ 32 by omega_using [hl])]
  rfl

/-- The second pass, if the first kept fewer than 256 coefficients. -/
theorem retry_piece : Piece BPre BPub (fun s₀ s => Loop 272 s₀ 272 (LA s₀ 272) s ∧
      eval .b s = some (decide ((LA s₀ 272).length < 256)))
    Done (.ite .b (rbPass 544) (.block [])) := by
  refine Piece.ite (fun s₀ => decide ((LA s₀ 272).length < 256)) (fun _ _ _ h => h.2)
    (fun s₀ s₀' _ _ hq => by rw [hq.LA_len]) ?_ ?_
  · exact ((pass_piece (.inr rfl)).mono (fun _ _ _ ⟨⟨h, _⟩, _⟩ => ⟨h.toBase, h.args⟩) fun _ _ _ h => h.done)
  · refine nil_piece fun s₀ s _ ⟨⟨h, _⟩, hb⟩ => ?_
    have hl := h.len
    have e := LA_full' s₀ (by have := of_decide_eq_false hb; omega_using [hl, this])
    exact ⟨h.toBase, e ▸ h.len, e ▸ h.ecx, e ▸ h.stored⟩

/-- The end: 1 in `eax` if there are 256 coefficients, 0 if fewer. -/
structure Fin (s₀ s : State) : Prop extends Done s₀ s where
  eax : s.gpr .eax = BitVec.ofNat 32 ((LA s₀ 544).length / 256)

theorem fin_piece : Piece BPre BPub Done Fin (.block (retJ .ecx)) := by
  refine Piece.taint [] (fun s₀ s _ h => ?_) (fun _ _ _ _ _ _ _ _ _ r hr => absurd hr (by simp))
    (by native_taint_decide)
  have hl := h.len
  refine wp_movr (wp_shr (by decide) (by decide) fun s' o e => WP.block_nil_iff.mpr ?_)
  have g : ∀ r, r ≠ .eax → s'.gpr r = s.gpr r := fun r hr => by
    rw [o.gpr r (by simp [hr])]; simp [State.setReg, hr]
  refine ⟨⟨⟨by rw [g _ (by decide), h.esp], by rw [o.rd]; exact h.rd, by rw [o.wr]; exact h.wr,
    by rw [o.mem]; exact h.frame⟩, h.len, by rw [g _ (by decide), h.ecx], by rw [o.mem]; exact h.stored⟩, ?_⟩
  rw [e]
  simp only [State.setReg, ite_true, h.ecx]
  exact eq_ofNat_of_toNat (by rw [toNat_shr, toNat_ofNat32 (show (LA s₀ 544).length < 2 ^ 32 by omega_using [hl])])

end VG.Proof.MlDsa.X86.Sample.RejBounded

namespace VG.Proof.MlDsa.X86.Sample.RejBounded

open VG VG.X86 VG.Impl.MlKem.X86
open VG.Proof.MlKem.X86
open VG.Proof.MlDsa.X86.Sample
open VG.Proof.MlDsa.Sample
open VG.Impl.MlDsa.X86.Sample (rbPass retJ)
open VG.Spec.MlDsa (Zq H)

/-! ## The whole function -/

theorem main_piece : Piece BPre BPub (fun s₀ s => s = P0 s₀) Fin
    (.seq (rbPass 272) (.seq (.block [.alu .cmp .ecx (.imm 256)])
      (.seq (.ite .b (rbPass 544) (.block [])) (.block (retJ .ecx))))) :=
  Piece.seq ((pass_piece (.inl rfl)).mono (fun _ _ hp e => e ▸ ⟨⟨rfl, rfl, rfl, Frame.refl _ _⟩, args0 hp.1⟩)
      fun _ _ _ h => h) <|
    Piece.seq test_piece <| Piece.seq retry_piece fin_piece

theorem piece : Piece BPre BPub (fun s₀ s => s = s₀) (fun s₀ s' => LeafPost (Fin s₀) s₀ s')
    Impl.MlDsa.X86.Sample.rejBounded :=
  Piece.leaf L.W (NoSp.of_all (by decide +kernel)) (by lit_decide)
    (fun _ hp => ⟨by have := hp.1.sp; omega_using [this], by have := hp.1.sp'; omega_using [this]⟩)
    (fun _ hp => hp.1.hW) (fun _ _ _ _ hq => hq.1.1)
    (main_piece.mono (fun _ _ _ h => h) fun _ _ _ h => ⟨⟨h.frame, h.esp, h.rd, h.wr⟩, h⟩)

theorem BPre.of {s₀ : State} (h : (Proof.MlDsa.rejBoundedContract X86.abi 56).pre s₀) : BPre s₀ := by
  sig_pre [Proof.MlDsa.rejBoundedContract, Proof.MlDsa.rejBoundedSig, X86.abi, X86.argSlots, X86.argVal,
    X86.argBytes] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22⟩ := h
  exact ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21,
    show (66 : Nat) < 136 by decide⟩, h22⟩

theorem LA_all (s₀ : State) : LA s₀ 544 = rbFold (η s₀) [] (H (L.Msg s₀) 544) := by
  simp only [LA]; rw [List.take_of_length_le (by rw [X_length]), X_eq]

/-- Memory with the arguments `0`, `2`, `0x100` and `0x1000` at `0x5004`. -/
def satMem : Mem := fun a => if a = 0x5008 then 2 else if a = 0x500d then 1 else if a = 0x5011 then 0x10 else 0

theorem verified :
    Verified X86.target Impl.MlDsa.X86.Sample.rejBounded (Proof.MlDsa.rejBoundedContract X86.abi 56) := by
  refine Piece.verified ((piece.pre_mono (fun _ h => BPre.of h) fun s s' _ _ h => ?_).mono
    (fun _ _ _ h => h) fun s₀ s' h₀ hq => ?_) ?_
  · sig_pub [Proof.MlDsa.rejBoundedContract, Proof.MlDsa.rejBoundedSig, X86.abi, X86.argSlots, X86.argVal,
      X86.argBytes] at h
    obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆⟩ := h
    refine ⟨⟨e₁, fun i hi => ?_⟩, e₂⟩
    match i, hi with
    | 0, _ => exact e₃
    | 1, _ => exact e₄
    | 2, _ => exact e₅
    | 3, _ => exact e₆
  · obtain ⟨habi, -, -, s, hfin, hm, hax⟩ := hq
    refine ⟨habi, ?_⟩
    sig_post [Proof.MlDsa.rejBoundedContract, Proof.MlDsa.rejBoundedSig, X86.abi, X86.argSlots, X86.argVal,
      X86.argBytes]
    rw [setWidth_append32, hax, hfin.eax]
    have hl := hfin.len
    by_cases e : (LA s₀ 544).length = 256
    · have hp : Proof.MlDsa.PolyIs s.mem (L.aA s₀) (toPoly (LA s₀ 544)) := stored_polyIs hfin.stored e
      rw [LA_all] at e hp
      replace hp := Proof.MlDsa.Arith.polyIs_frame hm (fun r hr => by
        rw [List.mem_singleton.mp hr]; exact ((BPre.of h₀).1.hW _ List.mem_cons_self).1.symm) hp
      rw [LA_all, e]
      refine ⟨fun _ => hp.1, .inl ⟨rfl, { Spec.MlDsa.minBounds with rejBounded := 544 }, ?_⟩⟩
      show (Spec.MlDsa.rejBoundedPoly (η s₀) 544 (L.Msg s₀)).map Spec.MlDsa.toRq =
        some (Proof.MlDsa.polyAt s'.mem (L.aA s₀))
      rw [rejBounded_some _ e, hp.2]
    · rw [Nat.div_eq_of_lt (by omega_using [hl, e])]
      rw [LA_all] at e
      refine ⟨fun h => absurd (congrArg BitVec.toNat h) (by show ¬ (0 = 1); decide),
        .inr ⟨rfl, ?_⟩⟩
      show (Spec.MlDsa.rejBoundedPoly (η s₀) Spec.MlDsa.minBounds.rejBounded (L.Msg s₀)).map Spec.MlDsa.toRq = none
      rw [rejBounded_none _ (B := 544) (by decide) e]; rfl
  · let st := satState satMem [⟨0, 66⟩] [⟨0x100, 1024⟩, ⟨0x1000, 2048⟩, ⟨0x5004, 16⟩]
    refine ⟨st, ?_⟩
    sig_sat_check [Proof.MlDsa.rejBoundedContract, Proof.MlDsa.rejBoundedSig, X86.abi, X86.argSlots, X86.argVal,
      X86.argBytes]

end VG.Proof.MlDsa.X86.Sample.RejBounded

end

end

/-! ### `MlDsa.X86.Round.Power2Round`, which only this module used -/

section

/-!
# ML-DSA on x86 (32-bit): `vg_mldsa_power2round`

One loop over the coefficients (`p2r_step`): `x = a + 4095`, `t1 = x >> 13`
and `t0 = (x mod 2¹³) - 4095`, plus `q` if negative (`power2Round_eq`,
`power2Round_t0`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86.Round

open VG VG.X86 VG.X86.Wp VG.Impl.MlDsa.X86.Round
open VG.Impl.MlKem.X86 (at_ leaf)
open VG.Spec.MlDsa (q power2Round ofInt)
open VG.Proof.MlDsa (coeffAt Reduced polyAt PolyIs NatPolyIs power2RoundContract power2RoundSig)
open VG.Proof.MlDsa.Round (coeffAddr pR coeff_contains coeffAt_frame coeffAt_writeW coeffAt_writeW_disjoint
  n_eq q_eq polyAt_val natPolyIs_of_toNat polyIs_of_toNat map_get power2Round_eq power2Round_t0)
open VG.Proof.MlKem.X86 (Only E0 P0 P0_esp P0_wr frameR retR LeafPost LeafEnd Piece satState
  toNat_ofNat32 eq_ofNat_of_toNat ptr_next cnt_next cnt_ne)

structure P2Pre (s₀ : State) : Prop where
  sp : 16 ≤ (E0 s₀).toNat
  sp' : (E0 s₀).toNat + 4 + 12 ≤ 2 ^ 32
  rd : s₀.rd = [pR (pA s₀ 0)]
  wr : s₀.wr = [pR (pA s₀ 1), pR (pA s₀ 2), aR s₀ 3]
  t_1 : (pR (pA s₀ 0)).Disjoint (pR (pA s₀ 1))
  t_0 : (pR (pA s₀ 0)).Disjoint (pR (pA s₀ 2))
  t_a : (pR (pA s₀ 0)).Disjoint (aR s₀ 3)
  t1_t0 : (pR (pA s₀ 1)).Disjoint (pR (pA s₀ 2))
  t1_a : (pR (pA s₀ 1)).Disjoint (aR s₀ 3)
  t0_a : (pR (pA s₀ 2)).Disjoint (aR s₀ 3)
  ret_t : (retR s₀).Disjoint (pR (pA s₀ 0))
  ret_1 : (retR s₀).Disjoint (pR (pA s₀ 1))
  ret_0 : (retR s₀).Disjoint (pR (pA s₀ 2))
  ret_a : (retR s₀).Disjoint (aR s₀ 3)
  stk_t : (stkR s₀).Disjoint (pR (pA s₀ 0))
  stk_1 : (stkR s₀).Disjoint (pR (pA s₀ 1))
  stk_0 : (stkR s₀).Disjoint (pR (pA s₀ 2))
  stk_a : (stkR s₀).Disjoint (aR s₀ 3)
  t_fit : (arg s₀ 0).toNat + 1024 ≤ 2 ^ 32
  t1_fit : (arg s₀ 1).toNat + 1024 ≤ 2 ^ 32
  t0_fit : (arg s₀ 2).toNat + 1024 ≤ 2 ^ 32
  t_red : Reduced s₀.mem (pA s₀ 0)

theorem P2Pre.of {s₀ : State} (h : (power2RoundContract X86.abi 16).pre s₀) : P2Pre s₀ := by
  sig_pre [power2RoundContract, power2RoundSig, X86.abi, X86.argSlots, X86.argVal, X86.argBytes] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21,
    h22⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21,
    h22⟩

/-- The public data: the stack pointer and the pointers. -/
def P2Pub (s₀ s₀' : State) : Prop :=
  E0 s₀ = E0 s₀' ∧ arg s₀ 0 = arg s₀' 0 ∧ arg s₀ 1 = arg s₀' 1 ∧ arg s₀ 2 = arg s₀' 2

/-- The `r₁` of `Power2Round(a)`. -/
def p2r1 (a : Nat) : Nat := (a + 4095) / 8192

/-- The `r₀` of `Power2Round(a)`, modulo `q`. -/
def p2r0 (a : Nat) : Nat := condAddN ((a + 4095) % 8192) 4095 q

/-- After `k` coefficients. -/
structure P2Inv (s₀ : State) (k : Nat) (s : State) : Prop where
  esp : s.gpr .esp = (P0 s₀).gpr .esp
  rd : s.rd = (P0 s₀).rd
  wr : s.wr = (P0 s₀).wr
  esi : s.gpr .esi = arg s₀ 0 + BitVec.ofNat 32 (4 * k)
  edi : s.gpr .edi = arg s₀ 1 + BitVec.ofNat 32 (4 * k)
  ebx : s.gpr .ebx = arg s₀ 2 + BitVec.ofNat 32 (4 * k)
  ecx : s.gpr .ecx = BitVec.ofNat 32 (256 - k)
  frame : Frame [pR (pA s₀ 1), pR (pA s₀ 2)] (P0 s₀).mem s.mem
  out1 : ∀ i < k, coeffAt s.mem (pA s₀ 1) i = BitVec.ofNat 32 (p2r1 (coeffAt s₀.mem (pA s₀ 0) i).toNat)
  out0 : ∀ i < k, coeffAt s.mem (pA s₀ 2) i = BitVec.ofNat 32 (p2r0 (coeffAt s₀.mem (pA s₀ 0) i).toNat)

theorem p2rBody_eq : p2rBody =
    .mov .eax (.mem (at_ .esi 0)) :: .alu .add .eax (.imm 4095) :: .mov .edx (.reg .eax) :: .shift .shr .edx 13 ::
      .store (at_ .edi 0) .edx :: .alu .and .eax (.imm 8191) :: (condAdd .eax (.imm 4095) .edx qImm ++
      ([.store (at_ .ebx 0) .eax, .alu .add .esi (.imm 4), .alu .add .edi (.imm 4), .alu .add .ebx (.imm 4),
        .alu .sub .ecx (.imm 1)] : List Instr)) := by
  simp only [p2rBody, List.cons_append, List.nil_append]

theorem p2r_step {s₀ : State} (hp : P2Pre s₀) {k : Nat} (hk : k < 256) {s : State} (h : P2Inv s₀ k s) :
    WP isa (.block p2rBody) s fun s' => P2Inv s₀ (k + 1) s' ∧ eval .ne s' = some (decide (k + 1 < 256)) := by
  have hk' : k < VG.Spec.MlDsa.n := by rw [n_eq]; exact hk
  have hin : InRegions (s.rd ++ s.wr) (addr (arg s₀ 0 + BitVec.ofNat 32 (4 * k)) 0) 4 := by
    rw [addr_cf hp.t_fit hk, h.rd, h.wr, pushed_rd, P0_wr, hp.rd]
    exact ⟨_, by simp, coeff_contains _ hk'⟩
  have hkeep : coeffAt s.mem (pA s₀ 0) k = coeffAt s₀.mem (pA s₀ 0) k :=
    in_keep hp.sp h.frame hp.stk_t (by simp [hp.t_1, hp.t_0]) hk
  have ha := hp.t_red k hk'
  generalize ea : (coeffAt s₀.mem (pA s₀ 0) k).toNat = a at ha
  rw [q_eq] at ha
  rw [p2rBody_eq]
  refine wp_ldm h.esi hin fun s₁ u₁ => wp_addi fun s₂ u₂ => wp_mov fun s₃ u₃ =>
    wp_shr (by decide) fun s₄ u₄ _ => ?_
  have v₁ : (s₁.gpr .eax).toNat = a := by
    rw [u₁.gpr, addr_cf hp.t_fit hk, ← VG.Proof.MlDsa.Round.coeffAt_eq, hkeep, ea]
  have v₂ : (s₂.gpr .eax).toNat = a + 4095 := by
    rw [u₂.gpr, BitVec.toNat_add, v₁]; simp; omega_arith
  have v₄ : (s₄.gpr .edx).toNat = p2r1 a := by
    rw [u₄.gpr, u₃.gpr, BitVec.toNat_ushiftRight, v₂, Nat.shiftRight_eq_div_pow]; rfl
  have edi₄ : s₄.gpr .edi = arg s₀ 1 + BitVec.ofNat 32 (4 * k) := by
    rw [u₄.other _ (by decide), u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide), h.edi]
  have out₁ : InRegions s₄.wr (addr (arg s₀ 1 + BitVec.ofNat 32 (4 * k)) 0) 4 := by
    rw [addr_cf hp.t1_fit hk, u₄.wr, u₃.wr, u₂.wr, u₁.wr, h.wr, P0_wr, hp.wr]
    exact ⟨_, by simp, coeff_contains _ hk'⟩
  refine wp_stm edi₄ out₁ fun s₅ m₅ => wp_andi fun s₆ u₆ => ?_
  have v₆ : (s₆.gpr .eax).toNat = (a + 4095) % 8192 := by
    rw [u₆.gpr, m₅.gpr, u₄.other _ (by decide), u₃.other _ (by decide),
      show (8191 : BitVec 32) = BitVec.ofNat 32 (2 ^ 13 - 1) from rfl,
      VG.Proof.MlKem.X86.toNat_and_mask _ 13 (by decide), v₂]
  refine condAdd_spec (by decide) (X := 4095) rfl
    (by rw [v₆, show qImm.toNat = 8380417 from rfl, show (4095 : BitVec 32).toNat = 4095 from rfl]; omega_arith)
    fun s₇ o₇ v₇ => ?_
  have ebx₇ : s₇.gpr .ebx = arg s₀ 2 + BitVec.ofNat 32 (4 * k) := by
    rw [o₇.gpr _ (by decide), u₆.other _ (by decide), m₅.gpr, u₄.other _ (by decide), u₃.other _ (by decide),
      u₂.other _ (by decide), u₁.other _ (by decide), h.ebx]
  have out₀ : InRegions s₇.wr (addr (arg s₀ 2 + BitVec.ofNat 32 (4 * k)) 0) 4 := by
    rw [addr_cf hp.t0_fit hk, o₇.wr, u₆.wr, m₅.wr, u₄.wr, u₃.wr, u₂.wr, u₁.wr, h.wr, P0_wr, hp.wr]
    exact ⟨_, by simp, coeff_contains _ hk'⟩
  have g₇ : ∀ r, r ≠ .eax → r ≠ .edx → s₇.gpr r = s.gpr r := fun r h1 h2 => by
    rw [o₇.gpr r (by simp [h1, h2]), u₆.other r h1, m₅.gpr, u₄.other r h2, u₃.other r h2, u₂.other r h1,
      u₁.other r h1]
  have m₇ : s₇.mem = (s.mem.writeW (coeffAddr (pA s₀ 1) k) (s₄.gpr .edx)) := by
    rw [o₇.mem, u₆.mem, m₅.mem, addr_cf hp.t1_fit hk, u₄.mem, u₃.mem, u₂.mem, u₁.mem]
  refine wp_stm ebx₇ out₀ fun s₈ m₈ => wp_addi fun s₉ u₉ => wp_addi fun s₁₀ u₁₀ => wp_addi fun s₁₁ u₁₁ =>
    wp_subi fun s₁₂ u₁₂ _ z₁₂ => WP.block_nil_iff.mpr ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun i hi => ?_,
      fun i hi => ?_⟩, ?_⟩
  · rw [u₁₂.other _ (by decide), u₁₁.other _ (by decide), u₁₀.other _ (by decide), u₉.other _ (by decide),
      m₈.gpr, g₇ _ (by decide) (by decide), h.esp]
  · rw [u₁₂.rd, u₁₁.rd, u₁₀.rd, u₉.rd, m₈.rd, o₇.rd, u₆.rd, m₅.rd, u₄.rd, u₃.rd, u₂.rd, u₁.rd, h.rd]
  · rw [u₁₂.wr, u₁₁.wr, u₁₀.wr, u₉.wr, m₈.wr, o₇.wr, u₆.wr, m₅.wr, u₄.wr, u₃.wr, u₂.wr, u₁.wr, h.wr]
  · rw [u₁₂.other _ (by decide), u₁₁.other _ (by decide), u₁₀.other _ (by decide), u₉.gpr, m₈.gpr,
      g₇ _ (by decide) (by decide), h.esi]
    exact ptr_next _ _ 4
  · rw [u₁₂.other _ (by decide), u₁₁.other _ (by decide), u₁₀.gpr, u₉.other _ (by decide), m₈.gpr,
      g₇ _ (by decide) (by decide), h.edi]
    exact ptr_next _ _ 4
  · rw [u₁₂.other _ (by decide), u₁₁.gpr, u₁₀.other _ (by decide), u₉.other _ (by decide), m₈.gpr, ebx₇]
    exact ptr_next _ _ 4
  · rw [u₁₂.gpr, u₁₁.other _ (by decide), u₁₀.other _ (by decide), u₉.other _ (by decide), m₈.gpr,
      g₇ _ (by decide) (by decide), h.ecx]
    exact cnt_next hk
  · rw [u₁₂.mem, u₁₁.mem, u₁₀.mem, u₉.mem, m₈.mem, addr_cf hp.t0_fit hk, m₇]
    exact (h.frame.writeW (by simp) _ (coeff_contains _ hk')).writeW (by simp) _ (coeff_contains _ hk')
  · rw [u₁₂.mem, u₁₁.mem, u₁₀.mem, u₉.mem, m₈.mem, addr_cf hp.t0_fit hk, m₇, coeffAt_writeW_disjoint _ hp.t1_t0 (coeff_contains _ hk') (by rw [n_eq]; omega_arith),
      coeffAt_writeW _ _ (by rw [n_eq]; omega_arith) hk']
    by_cases e : k = i
    · subst e; rw [ite_eq_left rfl, ea]; exact eq_ofNat_of_toNat v₄
    · rw [ite_eq_right e]; exact h.out1 i (by omega_arith)
  · rw [u₁₂.mem, u₁₁.mem, u₁₀.mem, u₉.mem, m₈.mem, addr_cf hp.t0_fit hk, m₇, coeffAt_writeW _ _ (by rw [n_eq]; omega_arith) hk',
      coeffAt_writeW_disjoint _ hp.t1_t0.symm (coeff_contains _ hk') (by rw [n_eq]; omega_arith)]
    by_cases e : k = i
    · subst e; rw [ite_eq_left rfl, ea]
      refine eq_ofNat_of_toNat (v₇.trans ?_)
      rw [v₆]; rfl
    · rw [ite_eq_right e]; exact h.out0 i (by omega_arith)
  · simp only [eval, z₁₂, Option.map_some]
    rw [u₁₁.other _ (by decide), u₁₀.other _ (by decide), u₉.other _ (by decide), m₈.gpr,
      g₇ _ (by decide) (by decide), h.ecx]
    exact cnt_ne hk (by decide)

/-- After `p2rInit`. -/
structure P2S (s₀ s : State) : Prop where
  esp : s.gpr .esp = (P0 s₀).gpr .esp
  rd : s.rd = (P0 s₀).rd
  wr : s.wr = (P0 s₀).wr
  mem : s.mem = (P0 s₀).mem
  esi : s.gpr .esi = arg s₀ 0
  edi : s.gpr .edi = arg s₀ 1
  ebx : s.gpr .ebx = arg s₀ 2

theorem p2rInit_piece : Piece P2Pre P2Pub (fun s₀ s => s = P0 s₀) P2S (.block p2rInit) := by
  refine Piece.taint [.esp] (fun s₀ s hp e => ?_) (fun s₀ s₀' s s' _ _ hq e e' r hr => ?_) (by native_taint_decide)
  · subst e
    have hin : aR s₀ 3 ∈ s₀.rd ++ s₀.wr := by simp [hp.wr]
    obtain ⟨a₀, i₀, v₀⟩ := arg_P0 (i := 0) (by omega_arith) hp.sp hp.sp' hin hp.stk_a
    obtain ⟨a₁, i₁, v₁⟩ := arg_P0 (i := 1) (by omega_arith) hp.sp hp.sp' hin hp.stk_a
    obtain ⟨a₂, i₂, v₂⟩ := arg_P0 (i := 2) (by omega_arith) hp.sp hp.sp' hin hp.stk_a
    simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one, Nat.reduceAdd, Nat.reduceMul] at a₀ a₁ a₂
    apply WP.of_runBlock
    simp only [reduceCtorEq, ↓reduceIte, p2rInit, at_, runBlock_cons, runStep_some, runBlock_nil,
      exec, readSrc, State.ea, State.load32, State.setReg, Option.map_some, a₀, a₁, a₂, i₀, i₁, i₂, v₀, v₁, v₂,
      Option.some.injEq, exists_eq_left']
    exact ⟨by simp, rfl, rfl, rfl, by simp, by simp, by simp⟩
  · simp only [List.mem_singleton] at hr
    subst hr
    rw [e, e', P0_esp, P0_esp, hq.1]

theorem p2r_piece : Piece P2Pre P2Pub (fun s₀ s => s = s₀) (fun s₀ s' => LeafPost (P2Inv s₀ 256) s₀ s')
    power2Round := by
  refine Piece.leaf (fun s₀ => [pR (pA s₀ 1), pR (pA s₀ 2)]) (NoSp.of_all (by decide +kernel)) (by lit_decide)
    (fun _ hp => ⟨hp.sp, by have := hp.sp'; omega_arith⟩) (fun _ hp r hr => ?_) (fun _ _ _ _ hq => hq.1)
    ((Piece.seq p2rInit_piece (Piece.seq (B := (P2Inv · 0)) ?_ ?_)).mono (fun _ _ _ h => h)
      fun _ _ _ h => ⟨⟨h.frame, h.esp, h.rd, h.wr⟩, h⟩)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨by rw [← stk_eq hp.sp]; exact hp.stk_1, hp.ret_1⟩
    · exact ⟨by rw [← stk_eq hp.sp]; exact hp.stk_0, hp.ret_0⟩
  · refine Piece.taint [] (fun s₀ s hp h => ?_) (fun _ _ _ _ _ _ _ _ _ r hr => absurd hr (by simp))
      (by native_taint_decide)
    refine wp_movi fun s₁ u₁ => WP.block_nil_iff.mpr ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun i hi => absurd hi (by omega_arith),
      fun i hi => absurd hi (by omega_arith)⟩
    · rw [u₁.other _ (by decide), h.esp]
    · rw [u₁.rd, h.rd]
    · rw [u₁.wr, h.wr]
    · rw [u₁.other _ (by decide), h.esi]; simp
    · rw [u₁.other _ (by decide), h.edi]; simp
    · rw [u₁.other _ (by decide), h.ebx]; simp
    · rw [u₁.gpr]; rfl
    · rw [u₁.mem, h.mem]; exact Frame.refl _ _
  · exact Piece.countLoop (by decide) (fun k s₀ s => P2Inv s₀ k s) [.esp, .esi, .edi, .ebx, .ecx]
      (fun k hk s₀ s hp h => p2r_step hp hk h)
      (fun k _ s₀ s₀' s s' _ _ hq h h' r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl
        · rw [h.esp, h'.esp, P0_esp, P0_esp, hq.1]
        · rw [h.esi, h'.esi, hq.2.1]
        · rw [h.edi, h'.edi, hq.2.2.1]
        · rw [h.ebx, h'.ebx, hq.2.2.2]
        · rw [h.ecx, h'.ecx]) (by native_taint_decide)

theorem p2r0_lt {a : Nat} : p2r0 a < 2 ^ 32 := by
  have hq : q = 8380417 := rfl
  have := Nat.mod_lt (a + 4095) (show 8192 > 0 by decide)
  unfold p2r0 condAddN; split <;> omega_arith

theorem p2r_post {s₀ s : State} (hp : P2Pre s₀) (hinv : P2Inv s₀ 256 s) :
    NatPolyIs s.mem (pA s₀ 1) ((polyAt s₀.mem (pA s₀ 0)).map fun c => (power2Round c).1.toNat) ∧
      PolyIs s.mem (pA s₀ 2) ((polyAt s₀.mem (pA s₀ 0)).map fun c => ofInt (power2Round c).2) := by
  refine ⟨natPolyIs_of_toNat fun i hi => ?_, polyIs_of_toNat fun i hi => ?_⟩
  · rw [hinv.out1 i hi, map_get _ _ hi, power2Round_eq, polyAt_val hp.t_red hi,
      toNat_ofNat32 (by have := hp.t_red i hi; unfold p2r1; rw [q_eq] at this; omega_arith)]
    rfl
  · rw [hinv.out0 i hi, map_get _ _ hi, power2Round_t0, polyAt_val hp.t_red hi, toNat_ofNat32 p2r0_lt]
    rfl

/-- Memory with the arguments `0x400`, `0` and `0x800` at `0x5004`. -/
def p2rSatMem : Mem := fun a => if a = 0x5005 then 4 else if a = 0x500d then 8 else 0

theorem p2rSat_zero (a : Addr) (ha : a.toNat < 0x5000) : p2rSatMem a = 0 := by
  simp only [p2rSatMem]
  rw [ite_eq_right_iff.mpr fun h => absurd (congrArg BitVec.toNat h) (by simp; omega_arith),
    ite_eq_right_iff.mpr fun h => absurd (congrArg BitVec.toNat h) (by simp; omega_arith)]

theorem power2Round_verified : Verified X86.target power2Round (power2RoundContract X86.abi 16) := by
  refine Piece.verified ((p2r_piece.pre_mono (fun _ h => P2Pre.of h) fun s s' _ _ h => by
      sig_pub [power2RoundContract, power2RoundSig, X86.abi, X86.argSlots, X86.argVal, X86.argBytes] at h
      exact h).mono (fun _ _ _ h => h) fun s₀ s' h₀ hq => ?_) ?_
  · obtain ⟨habi, -, -, s, hinv, hm, -⟩ := hq
    refine ⟨habi, ?_⟩
    sig_post [power2RoundContract, power2RoundSig, X86.abi, X86.argSlots, X86.argVal, X86.argBytes]
    have hp := P2Pre.of h₀
    obtain ⟨q1, q2⟩ := p2r_post hp hinv
    exact ⟨Proof.MlDsa.Arith.natPolyIs_frame hm (fun r hr => by rw [List.mem_singleton.mp hr]; rw [← stk_eq hp.sp]; exact hp.stk_1.symm) q1,
      Proof.MlDsa.Arith.polyIs_frame hm (fun r hr => by rw [List.mem_singleton.mp hr]; rw [← stk_eq hp.sp]; exact hp.stk_0.symm) q2⟩
  · let st := satState p2rSatMem [⟨0x400, 1024⟩] [⟨0, 1024⟩, ⟨0x800, 1024⟩, ⟨0x5004, 12⟩]
    have a0 : arg st 0 = 0x400 := by decide
    have a1 : arg st 1 = 0 := by decide
    have a2 : arg st 2 = 0x800 := by decide
    have e : argAddr st 0 = 0x5004 := by decide
    refine ⟨st, ?_⟩
    sig_pre [power2RoundContract, power2RoundSig, X86.abi, X86.argSlots, X86.argVal, X86.argBytes]
    simp only [a0, a1, a2, e]
    refine ⟨by decide, by decide, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      by decide, by decide, by decide, reduced_zero p2rSat_zero 0x400 (by decide)⟩
    all_goals exact Region.disjoint_of_sep (by decide)

end VG.Proof.MlDsa.X86.Round

end

end

/-! ### `MlDsa.X86.KeyGen.Verified`, which only this module used -/

section

/-!
# ML-DSA key generation on x86 (32-bit): the contract

`vg_mldsa*_keygen` of the parameter sets of Table 1 meets `keyGenContract`
with 96 bytes of stack (`keyGen_verified`), for any verified implementations
of the primitives it calls (`PrimsOk`): the body, as a leaf (`topLeaf`), from
the contract's precondition and public data (`pre_of`, `pub_of`), to its
postcondition (`post`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86.KeyGen

open VG VG.X86 VG.Impl.MlKem.X86
open VG.Proof.MlKem.X86 VG.Proof.MlKem.X86.Top
open VG.Impl.MlDsa.X86.KeyGen
open VG.Spec.MlDsa (Params)

/-- Memory with the arguments `0`, `0x1000`, `0x3000` and `0x10000` at `0x5004`. -/
def satMem : Mem := fun a => if a = 0x5009 then 0x10 else if a = 0x500d then 0x30 else if a = 0x5012 then 1 else 0

/-- A state satisfying the precondition. -/
def keyGenSat (p : Params) : State :=
  satState satMem [⟨0, 32⟩] [⟨0x1000, p.pkLen⟩, ⟨0x3000, p.skLen⟩, ⟨0x10000, scrLen p⟩, ⟨0x5004, 16⟩]

theorem keyGen_verified {P : Prims} (hP : PrimsOk P) (p : Params)
    (hp : p = Spec.MlDsa.mlDsa44 ∨ p = Spec.MlDsa.mlDsa65 ∨ p = Spec.MlDsa.mlDsa87) :
    Verified X86.target (keyGen P p) (Spec.MlDsa.keyGenContract p X86.abi 96) := by
  have hF := pfacts hp
  refine Piece.verified (((topLeaf (body_nosp hP p) (body_fp hP p) (body_piece hP hF)).pre_mono (fun _ h => pre_of h)
    fun _ _ _ _ h => pub_of h).mono (fun _ _ _ h => h) fun s₀ s' h₀ hq => ?_) ?_
  · obtain ⟨habi, -, -, s, hd, hm, hax⟩ := hq
    refine ⟨habi, ?_⟩
    sig_post [Spec.MlDsa.keyGenContract, Spec.MlDsa.keyGenSig, X86.abi, X86.argSlots, X86.argVal, X86.argBytes]
    rw [sw_app, hax, hd.eax,
      argKeep (pre_of h₀) hm (k := 1) (l := p.pkLen) (by rcases hp with rfl | rfl | rfl <;> decide),
      argKeep (pre_of h₀) hm (k := 2) (l := p.skLen) (by rcases hp with rfl | rfl | rfl <;> decide)]
    have r := post hF (pre_of h₀) hd
    simp only [xiOf, addr0] at r
    exact r
  · rcases hp with rfl | rfl | rfl
    · exact ⟨keyGenSat Spec.MlDsa.mlDsa44, by sig_sat_check [Spec.MlDsa.keyGenContract, Spec.MlDsa.keyGenSig, X86.abi,
        X86.argSlots, X86.argVal, X86.argBytes, keyGenSat, satState, satMem]⟩
    · exact ⟨keyGenSat Spec.MlDsa.mlDsa65, by sig_sat_check [Spec.MlDsa.keyGenContract, Spec.MlDsa.keyGenSig, X86.abi,
        X86.argSlots, X86.argVal, X86.argBytes, keyGenSat, satState, satMem]⟩
    · exact ⟨keyGenSat Spec.MlDsa.mlDsa87, by sig_sat_check [Spec.MlDsa.keyGenContract, Spec.MlDsa.keyGenSig, X86.abi,
        X86.argSlots, X86.argVal, X86.argBytes, keyGenSat, satState, satMem]⟩

end VG.Proof.MlDsa.X86.KeyGen

end

end


/-!
# ML-DSA key generation on x86 (32-bit), with this library's primitives

The x86 primitives (`Impl.MlDsa.X86.KeyGen.prims`) are verified against their
contracts, use at most 56 bytes of stack and write `esp` only by frames and
calls (`prims_ok`), so `vg_mldsa{44,65,87}_keygen` meet theirs
(`keyGen44_verified`, …).
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86.KeyGen

open VG VG.X86
open VG.Impl.MlDsa.X86.KeyGen (prims keyGen44 keyGen65 keyGen87)

theorem prims_ok : PrimsOk prims where
  ntt := ⟨⟨15, by decide, Arith.NttFwd.verified⟩, by lit_decide, NoSp.of_all (by lit_decide), by lit_decide⟩
  invNtt := ⟨⟨15, by decide, Arith.NttInvP.verified⟩, by lit_decide, NoSp.of_all (by lit_decide), by lit_decide⟩
  mul := ⟨⟨15, by decide, Arith.mul_verified⟩, by lit_decide, NoSp.of_all (by lit_decide), by lit_decide⟩
  mulAdd := ⟨⟨15, by decide, Arith.mulAdd_verified⟩, by lit_decide, NoSp.of_all (by lit_decide), by lit_decide⟩
  add := ⟨⟨15, by decide, Arith.add_verified⟩, by lit_decide, NoSp.of_all (by lit_decide), by lit_decide⟩
  rejNtt := ⟨⟨55, by decide, Sample.RejNtt.verified⟩, by lit_decide, NoSp.of_all (by lit_decide), by lit_decide⟩
  rejBounded := ⟨⟨55, by decide, Sample.RejBounded.verified⟩, by lit_decide, NoSp.of_all (by lit_decide), by lit_decide⟩
  power2Round := ⟨⟨15, by decide, Round.power2Round_verified⟩, by lit_decide, NoSp.of_all (by lit_decide), by lit_decide⟩
  simpleBitPack := ⟨⟨15, by decide, Pack.SimpleBitPack.verified⟩, by lit_decide,
    NoSp.of_all (by lit_decide), by lit_decide⟩
  bitPack := ⟨⟨15, by decide, Pack.BitPack.verified⟩, by lit_decide, NoSp.of_all (by lit_decide), by lit_decide⟩

/-- `vg_mldsa{44,65,87}_keygen` never write `esp`. -/
theorem keyGen_nosp (p : Spec.MlDsa.Params) : NoSp (Impl.MlDsa.X86.KeyGen.keyGen prims p) := NoSp.leaf (body_nosp prims_ok p)

theorem keyGen44_verified :
    Verified X86.target keyGen44 (Spec.MlDsa.keyGenContract Spec.MlDsa.mlDsa44 X86.abi 96) :=
  keyGen_verified prims_ok _ (.inl rfl)

end VG.Proof.MlDsa.X86.KeyGen
