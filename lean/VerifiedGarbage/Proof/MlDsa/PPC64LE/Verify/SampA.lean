module

public import VerifiedGarbage.Impl.MlDsa.PPC64LE.Verify.Verify
public import VerifiedGarbage.Proof.Framework.OmegaAll
public import VerifiedGarbage.Proof.MlDsa.Contract
public import VerifiedGarbage.Proof.MlDsa.PPC64LE.KeyGen.CallPair
public import VerifiedGarbage.Proof.MlDsa.PPC64LE.KeyGen.CallV
public import VerifiedGarbage.Proof.MlDsa.PPC64LE.KeyGen.Lay
public import VerifiedGarbage.Proof.MlDsa.PPC64LE.KeyGen.Piece
public import VerifiedGarbage.Proof.MlDsa.PPC64LE.KeyGen.Samp
public import VerifiedGarbage.Proof.MlDsa.PPC64LE.KeyGen.Site
public import VerifiedGarbage.Proof.MlDsa.PPC64LE.KeyGen.StepsCT
public import VerifiedGarbage.Proof.MlDsa.PreparedKeyContract
public import VerifiedGarbage.Proof.MlDsa.Verify.Norm
public import VerifiedGarbage.Proof.MlDsa.Verify.Spec
public import VerifiedGarbage.Proof.MlKem.PPC64LE.TopSave
public import VerifiedGarbage.Spec.MlDsa
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.PPC64LE.Exec
import VerifiedGarbage.Proof.Framework.PPC64LE.RegUpd
import VerifiedGarbage.Proof.Framework.PPC64LE.Step
import VerifiedGarbage.Proof.Framework.PPC64LE.Taint
import VerifiedGarbage.Proof.Framework.RelCTAssoc
import VerifiedGarbage.Proof.MlDsa.PPC64LE.KeyGen.Steps
import VerifiedGarbage.Proof.MlDsa.Verify.Mem
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.MlKem.PPC64LE.Sample
import VerifiedGarbage.Proof.MlKem.PPC64LE.SampleCT
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.PPC64LE.Exec
meta import VerifiedGarbage.Proof.Framework.PPC64LE.RegUpd
meta import VerifiedGarbage.Proof.Framework.PPC64LE.Step
meta import VerifiedGarbage.Proof.Framework.PPC64LE.Taint
meta import VerifiedGarbage.Proof.Framework.RelCTAssoc
meta import VerifiedGarbage.Proof.MlDsa.Contract
meta import VerifiedGarbage.Proof.MlDsa.KeyGen.Good
meta import VerifiedGarbage.Proof.MlDsa.PPC64LE.KeyGen.CallV
meta import VerifiedGarbage.Proof.MlDsa.PPC64LE.KeyGen.Piece
meta import VerifiedGarbage.Proof.MlDsa.PPC64LE.KeyGen.Samp
meta import VerifiedGarbage.Proof.MlDsa.PPC64LE.KeyGen.Site
meta import VerifiedGarbage.Proof.MlDsa.PPC64LE.KeyGen.Steps
meta import VerifiedGarbage.Proof.MlDsa.PPC64LE.KeyGen.StepsCT
meta import VerifiedGarbage.Proof.MlDsa.PreparedKeyContract
meta import VerifiedGarbage.Proof.MlDsa.Verify.Final
meta import VerifiedGarbage.Proof.MlDsa.Verify.Mem
meta import VerifiedGarbage.Proof.MlDsa.Verify.Spec
meta import VerifiedGarbage.Proof.MlKem.Mem
meta import VerifiedGarbage.Proof.MlKem.PPC64LE.Sample
meta import VerifiedGarbage.Proof.MlKem.PPC64LE.SampleCT
meta import VerifiedGarbage.Proof.MlKem.PPC64LE.TopSave

/-!
# ML-DSA verification on PPC64LE: its parameters, precondition and buffers

As on 32-bit ARM (`Proof/MlDsa/Arm/Verify/Lay.lean`): the facts about the
parameter sets the proof uses (`VFacts`); the precondition of the shared
contract, evaluated (`VPre`, `vpre_of`); and the buffers of the function
(`vlay`): `scratch`, the stack, `pk`, `mu` and `sig`, of which only
`scratch` (and the stack) are written, and the inputs, only read, may overlap
each other. The prologue is key generation's, so `pk`, `mu` and `sig` are
kept in `r30`, `r29` and `r28`, the registers of buffers 2, 3 and 4 (`ix`).
`vsep` proves the facts about the offsets of pointers into them by `omega`,
for any parameter set.
-/

@[expose] public section

namespace VG.Proof.MlDsa.PPC64LE.Verify

open VG VG.PPC64LE VG.Proof.MlKem.PPC64LE
open VG.Proof.MlDsa.PPC64LE.KeyGen (Site OkW ix tri lpa scrLen PtrIn inB reg)
open VG.Impl.MlDsa.PPC64LE.Verify
open VG.Spec.MlDsa (Params scratchWords mlDsa44 mlDsa65 mlDsa87)
open VG.Spec.Sha3 (bytesAt)

/-! ## The parameter sets -/

/-- What the proof uses of a parameter set. -/
structure VFacts (p : Params) : Prop where
  k : 4 ≤ p.k ∧ p.k ≤ 8
  l : 4 ≤ p.ℓ ∧ p.ℓ ≤ 7
  kl : p.k * p.ℓ ≤ 56
  pk : p.pkLen = 32 + 320 * p.k
  sig : p.sigLen = oHint p + (p.ω + p.k)
  hint : oHint p = p.ctildeLen + lenZ p * p.ℓ
  ct : (p.ctildeLen = 32 ∨ p.ctildeLen = 48 ∨ p.ctildeLen = 64)
  lz : (lenZ p = 576 ∨ lenZ p = 640)
  om : 55 ≤ p.ω ∧ p.ω ≤ 80
  w1 : p.k * w1Len p ≤ 1024 ∧ 0 < p.k * w1Len p
  w1l : w1Len p = 128 ∨ (w1Len p = 192 ∧ p.k ≤ 5)
  scr : 8192 + 1024 * (20 + 8 * p.k) ≤ scrLen p ∧ scrLen p < 2 ^ 31
  hp : (p.ω, p.k) ∈ Proof.MlDsa.hintParams
  bu : (p.γ₁ - 1, p.γ₁) ∈ Proof.MlDsa.bitPackParams ∧ lenZ p = 32 * Spec.MlDsa.bitlen (p.γ₁ - 1 + p.γ₁) ∧
    p.γ₁ < 2 ^ 31
  ball : (p.ctildeLen, p.τ) ∈ Proof.MlDsa.ballParams ∧ p.τ < 2 ^ 31
  g2 : p.γ₂ ∈ Proof.MlDsa.gamma2s ∧ p.γ₂ < 2 ^ 31
  sbp : w1Max p ∈ Proof.MlDsa.simpleBitPackBounds ∧ w1Len p = 32 * Spec.MlDsa.bitlen (w1Max p) ∧ w1Max p < 2 ^ 31
  nb : p.γ₁ - p.β < 2 ^ 31 ∧ 0 < p.γ₁ - p.β
  g1 : p.γ₁ ∈ Proof.MlDsa.Verify.gamma1s
  kl2 : p.k * p.ℓ % 2 = 0

theorem vfacts {p : Params} (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) : VFacts p := by
  rcases hp with rfl | rfl | rfl <;>
    exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide⟩

/-! ## The precondition -/

section
variable (σ : State)

abbrev vPk : Addr := σ.gpr .r3
abbrev vMu : Addr := σ.gpr .r4
abbrev vSg : Addr := σ.gpr .r5
abbrev vScr : Addr := σ.gpr .r6

end

/-- The precondition of `verifyContract` with `STK` bytes of stack; there may
be more regions to read after the inputs (a kernel's cache). -/
structure VPre (p : Params) (STK : Nat) (σ : State) : Prop where
  stk : STK ≤ σ.sp.toNat
  rd : ∃ X, σ.rd = [reg (vPk σ) p.pkLen, reg (vMu σ) 64, reg (vSg σ) p.sigLen] ++ X
  wr : σ.wr = [reg (vScr σ) (scrLen p)]
  d_pc : (reg (vPk σ) p.pkLen).Disjoint (reg (vScr σ) (scrLen p))
  d_mc : (reg (vMu σ) 64).Disjoint (reg (vScr σ) (scrLen p))
  d_sc : (reg (vSg σ) p.sigLen).Disjoint (reg (vScr σ) (scrLen p))
  b_p : (below σ.sp STK).Disjoint (reg (vPk σ) p.pkLen)
  b_m : (below σ.sp STK).Disjoint (reg (vMu σ) 64)
  b_s : (below σ.sp STK).Disjoint (reg (vSg σ) p.sigLen)
  b_c : (below σ.sp STK).Disjoint (reg (vScr σ) (scrLen p))
  f_p : (vPk σ).toNat + p.pkLen ≤ 2 ^ 64
  f_m : (vMu σ).toNat + 64 ≤ 2 ^ 64
  f_s : (vSg σ).toNat + p.sigLen ≤ 2 ^ 64
  f_c : (vScr σ).toNat + scrLen p ≤ 2 ^ 64

theorem vpre_of {p : Params} {n : Nat} {σ : State} (h : (Spec.MlDsa.verifyContract p PPC64LE.abi (n + 1)).pre σ) :
    VPre p (n + 1) σ := by
  sig_pre [Spec.MlDsa.verifyContract, Spec.MlDsa.verifySig, PPC64LE.abi, PPC64LE.argRegs] at h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := h
  exact ⟨h0, ⟨[], h1.trans (List.append_nil _).symm⟩, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩

/-! ## The buffers -/

/-- `scratch` (0), the stack (1), `pk` (2), `mu` (3) and `sig` (4). -/
def vlay (p : Params) (STK : Nat) (σ : State) : Lay :=
  ⟨fun i => [vScr σ, σ.sp - BitVec.ofNat 64 STK, vPk σ, vMu σ, vSg σ].getD i 0,
    [scrLen p, STK, p.pkLen, 64, p.sigLen]⟩

theorem vlay_sizes (p : Params) (STK : Nat) (σ : State) :
    (vlay p STK σ).sizes = [scrLen p, STK, p.pkLen, 64, p.sigLen] := rfl

theorem vlay_size0 (p : Params) (STK : Nat) (σ : State) : (vlay p STK σ).size 0 = scrLen p := rfl

/-- The buffers written: `scratch` and the stack. -/
abbrev vWb : List Nat := [0, 1]

theorem vlay_ok {p : Params} {STK : Nat} {σ : State} (hp : VPre p STK σ) : OkW (vlay p STK σ) vWb := by
  have es : (⟨σ.sp - BitVec.ofNat 64 STK, STK⟩ : Region) = below σ.sp STK := rfl
  refine ⟨fun i hi => ?_, fun i hi j hj hij hw => ?_⟩
  · simp only [vlay, List.length_cons, List.length_nil] at hi
    rcases (by omega_using [hi] : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl
    · exact hp.f_c
    · show (σ.sp - BitVec.ofNat 64 STK).toNat + STK ≤ 2 ^ 64
      have := hp.stk; have := σ.sp.isLt; bv_omega
    · exact hp.f_p
    · exact hp.f_m
    · exact hp.f_s
  · simp only [vlay, List.length_cons, List.length_nil] at hi hj
    simp only [vWb, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases (by omega_using [hi] : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl <;>
    rcases (by omega_using [hj] : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with rfl | rfl | rfl | rfl | rfl <;>
    simp only [Lay.buf, vlay, Lay.size, List.getD_cons_zero, List.getD_cons_succ] <;>
    first | omega | skip
    · rw [es]; exact hp.b_c.symm
    · exact hp.d_pc.symm
    · exact hp.d_mc.symm
    · exact hp.d_sc.symm
    · rw [es]; exact hp.b_c
    · rw [es]; exact hp.b_p
    · rw [es]; exact hp.b_m
    · rw [es]; exact hp.b_s
    · exact hp.d_pc
    · rw [es]; exact hp.b_p.symm
    · exact hp.d_mc
    · rw [es]; exact hp.b_m.symm
    · exact hp.d_sc
    · rw [es]; exact hp.b_s.symm

/-- Decides a fact about offsets in the buffers, for any parameter set with
the facts `hF`. -/
syntax "vsep " term:max (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| vsep $hF) => `(tactic| vsep $hF [])
  | `(tactic| vsep $hF [$ls,*]) => `(tactic| plain_simp_names (
                       have := ($hF).k; have := ($hF).l; have := ($hF).kl; have := ($hF).scr; have := ($hF).pk
                       have := ($hF).sig; have := ($hF).hint; have := ($hF).ct; have := ($hF).lz; have := ($hF).om
                       have := ($hF).w1; have := ($hF).w1l
                       try dsimp only [$ls,*]
                       try dsimp only [sepB, sepAll, inB, tri, ix, sc, pS, pH, pZ, pC, pT, pT2, pW, pW1, pA, oP, oSS, oSB, oB, oCT]
                       set_option linter.unusedSimpArgs false in
                       simp (config := { decide := true }) only [sepB, sepAll, inB, vlay_sizes, List.getD_cons_zero,
                         List.getD_cons_succ, List.length_cons, List.length_nil, List.all_cons, List.all_nil, tri, ix,
                         Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, Bool.and_true, Bool.true_and,
                         true_and, and_true, true_or, or_true, Nat.zero_add, oP, oSS, oSB, oB, oCT, sc, pS, pH, pZ, pC, pT, pT2,
                         pW, pW1, pA, false_or, or_false, decide_eq_true_iff, $ls,*]
                       focus (and_intros; all_omega_arith)))

end VG.Proof.MlDsa.PPC64LE.Verify

end

/-! ### `MlDsa.PPC64LE.Verify.Z`, which only this module used -/

section

/-! ### `MlDsa.PPC64LE.Verify.Hint`, which only this module used -/

section

/-! ### `MlDsa.PPC64LE.Verify.Control`, which only this module used -/

section

/-! ### `MlDsa.PPC64LE.Verify.Inv`, which only this module used -/

section

/-!
# ML-DSA verification on PPC64LE: what holds throughout, and the prologue

As on 32-bit ARM (`Proof/MlDsa/Arm/Verify/Inv.lean`): what holds of the
state throughout (`VC`: the layout, the permissions and stack pointer of the
entry state, our caller's registers saved in `scratch` (ML-KEM's
`TopSaved`), the callee-saved registers we do not save as they were, and the
inputs), which a part keeps if it writes only `scratch` and the stack, apart
from the saved registers (`vcChk`); the pieces of verification (`VPiece`);
and the prologue, key generation's (`vpro_piece`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.PPC64LE.Verify

open VG VG.PPC64LE VG.Proof.MlKem.PPC64LE
open VG.Proof.MlDsa.PPC64LE.KeyGen (Site OkW ix tri lpa scrLen PtrIn Piece disjW disjW' reg)
open VG.Impl.MlDsa.PPC64LE.Verify
open VG.Impl.MlDsa.PPC64LE.KeyGen (pro)
open VG.Spec.MlDsa (Params)
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.Sha3.PPC64LE.Stream (mov)

/-! ## The inputs -/

section
variable (p : Params) (σ : State)

abbrev pkOf : List Byte := bytesAt σ.mem (vPk σ) p.pkLen
abbrev muOf : List Byte := bytesAt σ.mem (vMu σ) 64
abbrev sgOf : List Byte := bytesAt σ.mem (vSg σ) p.sigLen

end

/-- The public data of `verifyContract`. -/
def vPub (p : Params) (σ₁ σ₂ : State) : Prop :=
  σ₁.sp = σ₂.sp ∧ vPk σ₁ = vPk σ₂ ∧ vMu σ₁ = vMu σ₂ ∧ vSg σ₁ = vSg σ₂ ∧ vScr σ₁ = vScr σ₂ ∧
    pkOf p σ₁ = pkOf p σ₂ ∧ muOf σ₁ = muOf σ₂ ∧ sgOf p σ₁ = sgOf p σ₂

/-- The pieces of verification. -/
abbrev VPiece (p : Params) (STK : Nat) := Piece (VPre p STK) (vPub p)

theorem vlay_pub {p : Params} {STK : Nat} {σ₁ σ₂ : State} (h : vPub p σ₁ σ₂) : vlay p STK σ₁ = vlay p STK σ₂ := by
  obtain ⟨e0, e1, e2, e3, e4, -⟩ := h
  simp only [vlay, vPk, vMu, vSg, vScr] at *
  rw [e0, e1, e2, e3, e4]

/-! ## A kernel's cache -/

/-- What a kernel's entry state holds of its cache, the `r15` bytes at `r14`:
nothing, or the `k` polynomials `NTT(t₁ · 2ᵈ)` of `pk`; a region it may read,
apart from `scratch` and the stack. -/
structure VCache (p : Params) (STK : Nat) (σ : State) : Prop where
  polys : σ.gpr .r15 = 0 ∨ ((σ.gpr .r15).toNat = 4 * Spec.MlDsa.n * p.k ∧
    Proof.MlDsa.CachedPublicPolys p σ.mem (σ.gpr .r14) (pkOf p σ))
  rd : reg (σ.gpr .r14) (σ.gpr .r15).toNat ∈ σ.rd
  d_c : (reg (σ.gpr .r14) (σ.gpr .r15).toNat).Disjoint (reg (vScr σ) (scrLen p))
  b : (reg (σ.gpr .r14) (σ.gpr .r15).toNat).Disjoint (below σ.sp STK)

/-- The polynomials of a cache, kept by a change of memory apart from it. -/
theorem VCache.frame {p : Params} {STK : Nat} {σ : State} (hc : VCache p STK σ) (hne : σ.gpr .r15 ≠ 0)
    {rs : List Region} {m m' : Mem} (hf : Frame rs m m')
    (hd : ∀ r ∈ rs, (reg (σ.gpr .r14) (σ.gpr .r15).toNat).Disjoint r)
    (h : Proof.MlDsa.CachedPublicPolys p m (σ.gpr .r14) (pkOf p σ)) :
    Proof.MlDsa.CachedPublicPolys p m' (σ.gpr .r14) (pkOf p σ) := fun i hi => by
  obtain ⟨hl, -⟩ := hc.polys.resolve_left hne
  have hsub : Region.Sub (Proof.MlDsa.Verify.polyRegion (σ.gpr .r14 + BitVec.ofNat 64 (4 * Spec.MlDsa.n * i)))
      (reg (σ.gpr .r14) (σ.gpr .r15).toNat) :=
    Offset.sub_base _ (by rw [hl]; show 4 * 256 * i + 1024 ≤ 4 * 256 * p.k; omega_using [hi])
  exact Proof.MlDsa.Verify.polyIs_frame hf (fun r hr => (hd r hr).sub_left hsub) (h i hi)

/-! ## What holds throughout -/

/-- What holds throughout, from the entry state `σ`. -/
structure VC (p : Params) (STK : Nat) (σ s : State) : Prop where
  site : Site (vlay p STK σ) vWb STK s
  rd : s.rd = σ.rd
  wr : s.wr = σ.wr
  sp : s.sp = σ.sp
  pres : ∀ r ∈ preserved, r ∉ savedTop → s.gpr r = σ.gpr r
  sav : TopSaved s.mem (vScr σ) σ
  pk : bytesAt s.mem ((vlay p STK σ).A 2 0) p.pkLen = pkOf p σ
  mu : bytesAt s.mem ((vlay p STK σ).A 3 0) 64 = muOf σ
  sg : bytesAt s.mem ((vlay p STK σ).A 4 0) p.sigLen = sgOf p σ
  cache : VCache p STK σ → σ.gpr .r15 ≠ 0 → Proof.MlDsa.CachedPublicPolys p s.mem (σ.gpr .r14) (pkOf p σ)

theorem inputs_eq (p : Params) (STK : Nat) (σ : State) :
    bytesAt σ.mem ((vlay p STK σ).A 2 0) p.pkLen = pkOf p σ ∧ bytesAt σ.mem ((vlay p STK σ).A 3 0) 64 = muOf σ ∧
      bytesAt σ.mem ((vlay p STK σ).A 4 0) p.sigLen = sgOf p σ := by
  simp only [Lay.A, BitVec.add_zero]; exact ⟨rfl, rfl, rfl⟩

theorem saveR_vlay (p : Params) (STK : Nat) (σ : State) : saveR (vScr σ) = (vlay p STK σ).R 0 840 72 := rfl

/-- A part that writes the regions `W` keeps `VC`. -/
def vcChk (p : Params) (STK : Nat) (W : List (Nat × Nat × Nat)) : Bool :=
  sepAll [scrLen p, STK, p.pkLen, 64, p.sigLen] (0, 840, 72) W && W.all (fun w => w.1 == 0 || w.1 == 1) &&
    sepAll [scrLen p, STK, p.pkLen, 64, p.sigLen] (2, 0, p.pkLen) W &&
    sepAll [scrLen p, STK, p.pkLen, 64, p.sigLen] (3, 0, 64) W &&
    sepAll [scrLen p, STK, p.pkLen, 64, p.sigLen] (4, 0, p.sigLen) W

/-- Bytes of a buffer only read, kept by a part that writes only buffers of `vWb`. -/
theorem bytes_keepR {L : Lay} (hL : OkW L vWb) {W : List (Nat × Nat × Nat)} {m m' : Mem} (hf : Frame (L.RL W) m m')
    {i o l : Nat} (h : sepAll L.sizes (i, o, l) W = true) (hw : W.all (fun w => w.1 == 0 || w.1 == 1) = true)
    (hl : l ≤ 2 ^ 64) : bytesAt m' (L.A i o) l = bytesAt m (L.A i o) l :=
  Proof.MlKem.bytesAt_frame hf (fun r hr => by
    obtain ⟨w, hw', rfl⟩ := List.mem_map.mp hr
    refine disjW hL (List.all_eq_true.mp h w hw') (.inr ?_)
    have := List.all_eq_true.mp hw w hw'
    simp only [Bool.or_eq_true, beq_iff_eq] at this
    simp only [vWb, List.mem_cons, List.not_mem_nil, or_false]
    exact this) hl

theorem vfit {p : Params} {STK : Nat} {σ : State} (hL : OkW (vlay p STK σ) vWb) (i : Nat) (hi : i < 5) :
    (vlay p STK σ).size i ≤ 2 ^ 64 := by
  have := hL.fit i (by simp only [vlay, List.length_cons, List.length_nil]; omega_arith)
  omega_arith

theorem VC.keep {p : Params} {STK : Nat} {σ s s' : State} (h : VC p STK σ s) {W : List (Nat × Nat × Nat)}
    (hk : Kept ((vlay p STK σ).RL W) s s') (hc : vcChk p STK W = true) : VC p STK σ s' := by
  simp only [vcChk, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨h0, hw⟩, h2⟩, h3⟩, h4⟩ := hc
  have hL := h.site.ok
  have hd : ∀ r ∈ (vlay p STK σ).RL W, ((vlay p STK σ).R 0 840 72).Disjoint r :=
    fun r hr => by
      obtain ⟨w, hw', rfl⟩ := List.mem_map.mp hr
      exact disjW hL (List.all_eq_true.mp h0 w hw') (.inl (by decide))
  refine ⟨h.site.kept hk, hk.rd.trans h.rd, hk.wr.trans h.wr, hk.sp.trans h.sp,
    fun r hr hs => (hk.cs r hr).trans (h.pres r hr hs), h.sav.keep hk.frame (by rw [saveR_vlay p STK σ]; exact hd),
    ?_, ?_, ?_, ?_⟩
  · rw [bytes_keepR hL hk.frame h2 hw (vfit hL 2 (by decide))]; exact h.pk
  · rw [bytes_keepR hL hk.frame h3 hw (by decide)]; exact h.mu
  · rw [bytes_keepR hL hk.frame h4 hw (vfit hL 4 (by decide))]; exact h.sg
  · intro hc hne
    refine hc.frame hne hk.frame (fun r hr => ?_) (h.cache hc hne)
    obtain ⟨w, hw', rfl⟩ := List.mem_map.mp hr
    have hb := List.all_eq_true.mp h0 w hw'
    have h01 := List.all_eq_true.mp hw w hw'
    simp only [sepB, Bool.and_eq_true, decide_eq_true_eq] at hb
    obtain ⟨⟨⟨⟨-, -⟩, -⟩, hin⟩, -⟩ := hb
    simp only [Bool.or_eq_true, beq_iff_eq] at h01
    rcases h01 with e | e <;> rw [e] at hin ⊢
    · exact hc.d_c.sub_right (Lay.R_sub hin)
    · exact hc.b.sub_right (Lay.R_sub hin)

/-! ## The prologue -/

theorem vpro_ok {p : Params} (hF : VFacts p) {STK : Nat} (hSTK : 48 ≤ STK) {σ : State} (hp : VPre p STK σ) :
    WP isa (.block pro) σ fun s => VC p STK σ s ∧ s.gpr .r24 = 1 := by
  have hL := vlay_ok hp
  have fc := hp.f_c
  have hk := hF.k
  obtain ⟨hs1, -⟩ := hF.scr
  have w0 : (vlay p STK σ).buf 0 ∈ σ.wr := by
    rw [show (vlay p STK σ).buf 0 = reg (vScr σ) (scrLen p) from rfl, hp.wr]
    exact List.mem_singleton_self _
  have wS : ∀ {o n : Nat}, o + n ≤ 32768 → InRegions σ.wr (vScr σ + BitVec.ofNat 64 o) n := fun {o n} h =>
    Lay.covers (L := vlay p STK σ) (o := o) (l := n) w0 (by rw [vlay_size0]; omega_arith) _ _
      ⟨_, List.mem_singleton_self _, Region.contains_self _ _⟩
  rw [pro, WP.block_append_iff]
  refine WP.mono (topSave_ok (.inl rfl) rfl fun o _ h₂ => wS (by omega_arith))
    fun s₁ ⟨sav, fr, g₁, lr₁, rd₁, wr₁, sp₁⟩ => ?_
  have g3 : s₁.gpr .r3 = vPk σ := g₁ _ (by decide)
  have g4 : s₁.gpr .r4 = vMu σ := g₁ _ (by decide)
  have g5 : s₁.gpr .r5 = vSg σ := g₁ _ (by decide)
  have g6 : s₁.gpr .r6 = vScr σ := g₁ _ (by decide)
  have hmv : WP isa (.block [mov .r30 .r3, mov .r29 .r4, mov .r28 .r5, mov .r31 .r6, .li .r24 1]) s₁ fun s =>
      s.gpr .r30 = vPk σ ∧ s.gpr .r29 = vMu σ ∧ s.gpr .r28 = vSg σ ∧ s.gpr .r31 = vScr σ ∧
      s.gpr .r24 = 1 ∧ (∀ r ∈ preserved, r ∉ savedTop → s.gpr r = s₁.gpr r) ∧
      s.mem = s₁.mem ∧ s.rd = s₁.rd ∧ s.wr = s₁.wr ∧ s.sp = s₁.sp := by
    prun [g3, g4, g5, g6]
    and_intros
    all_goals first
      | exact trivial
      | rfl
      | (intro r hr hs
         simp only [savedTop, List.mem_cons, List.not_mem_nil, or_false, not_or] at hs
         obtain ⟨a24, a25, a26, a27, a28, a29, a30, a31⟩ := hs
         simp only [RegUpd.gpr_write, a24, a28, a29, a30, a31, ite_false])
  have hin : ∀ {i l : Nat}, i = 2 ∨ i = 3 ∨ i = 4 → l = (vlay p STK σ).size i →
      bytesAt s₁.mem ((vlay p STK σ).A i 0) l = bytesAt σ.mem ((vlay p STK σ).A i 0) l := fun {i l} hi hl => by
    refine Proof.MlKem.bytesAt_frame fr (fun r hr => ?_) (by rw [hl]; exact vfit hL i (by omega_arith))
    rw [List.mem_singleton] at hr; subst hr
    rw [saveR_vlay p STK σ]
    refine disjW' (i := i) (o := 0) (l := l) (j := 0) (o' := 840) (l' := 72) hL ?_ (.inr (.inl (by decide)))
    subst hl
    rcases hi with rfl | rfl | rfl <;> vsep hF [vlay, Lay.size]
  obtain ⟨ep, em, es⟩ := inputs_eq p STK σ
  refine WP.mono hmv fun s ⟨g30, g29, g28, g31, g24, cs, m, rd, wr, sp⟩ => ⟨⟨⟨hL, rfl, by decide, by decide,
    by rw [vlay_size0]; omega_arith, rfl, by rw [sp, sp₁]; rfl, hSTK, by rw [sp, sp₁]; exact hp.stk, g31, g30, g29, g28,
    fun i hi hi1 => ?_, fun i hi hi1 => ?_⟩, rd.trans rd₁, wr.trans wr₁, sp.trans sp₁,
    fun r hr hs => (cs r hr hs).trans (g₁ r (by rintro rfl; simp [preserved] at hr)), by rw [m]; exact sav,
    ?_, ?_, ?_, ?_⟩, g24⟩
  · show _ ∈ s.wr
    rw [wr, wr₁, hp.wr]
    simp only [vWb, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · simp [Lay.buf, vlay]
    · exact absurd rfl hi1
  · show _ ∈ s.rd ++ s.wr
    obtain ⟨X, hX⟩ := hp.rd
    rw [rd, rd₁, wr, wr₁, hX, hp.wr]
    rcases (by omega_arith : i = 0 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl <;> simp [Lay.buf, vlay]
  · rw [m, hin (i := 2) (l := p.pkLen) (.inl rfl) rfl]; exact ep
  · rw [m, hin (i := 3) (l := 64) (.inr (.inl rfl)) rfl]; exact em
  · rw [m, hin (i := 4) (l := p.sigLen) (.inr (.inr rfl)) rfl]; exact es
  · intro hc hne
    rw [m]
    refine hc.frame hne fr (fun r hr => ?_) (hc.polys.resolve_left hne).2
    rw [List.mem_singleton] at hr; subst hr
    exact hc.d_c.sub_right (Offset.sub_base _ (by have := hF.scr; omega_arith))

theorem vpro_piece {p : Params} (hF : VFacts p) {STK : Nat} (hSTK : 48 ≤ STK) :
    VPiece p STK (fun σ s => s = σ) (fun σ s => VC p STK σ s ∧ s.gpr .r24 = 1) (.block pro) :=
  ⟨fun σ s hp hs => by subst hs; exact vpro_ok hF hSTK hp,
    Sample.taint_block [.r3, .r4, .r5, .r6] (fun x y ⟨σ₁, σ₂, _, _, pub, h₁, h₂⟩ => by
      subst h₁ h₂; exact pub.1)
      (fun x y ⟨σ₁, σ₂, _, _, pub, h₁, h₂⟩ r hr => by
      subst h₁ h₂
      obtain ⟨-, e0, e1, e2, e3, -⟩ := pub
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      exacts [e0, e1, e2, e3]) (by taint_decide)⟩

end VG.Proof.MlDsa.PPC64LE.Verify

end

end

/-!
# ML-DSA verification on PPC64LE: two runs, and the branches on the result

As on 32-bit ARM (`Proof/MlDsa/Arm/Verify/Control.lean`): two runs with the
same layout (`VTwo`), the constant time of a piece without calls by the
taint analysis from the pointers (`vrel31`), what holds throughout kept by
writes of `r3` and `r24` (`VC.regs2`), and `ifOk c`, a branch on the result
so far in `r24` (`ifOk_piece`), which is a function of the public data.
-/

@[expose] public section

namespace VG.Proof.MlDsa.PPC64LE.Verify

open VG VG.PPC64LE VG.Proof.MlKem.PPC64LE
open VG.Proof.MlDsa.PPC64LE.KeyGen (Site OkW ix tri lpa scrLen PtrIn Piece Two Rel2 rel_of relInv taint31 taint4
  Regs2)
open VG.Impl.MlDsa.PPC64LE.Verify
open VG.Spec.MlDsa (Params)
open VG.Spec.Sha3 (bytesAt)

/-- 1 if `b`, 0 if not. -/
def flag (b : Bool) : BitVec 64 := if b then 1 else 0

theorem flag_ne {b : Bool} : flag b ≠ 0 ↔ b = true := by cases b <;> simp [flag]

theorem vptr_ok {r : Reg} (hr : KeyGen.baseReg r = true) {o : Nat} (h : o < 2 ^ 31) :
    KeyGen.argOk (.ptr (r, o)) = true := by
  simp only [KeyGen.argOk, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hr, h⟩

/-- Proves that an offset into the buffers is below `2³¹`, for any parameter
set with the facts `hF`. -/
syntax "vlt " term:max : tactic
macro_rules
  | `(tactic| vlt $hF) => `(tactic| (
      have := ($hF).k; have := ($hF).l; have := ($hF).w1; have := ($hF).w1l; have := ($hF).pk
      have := ($hF).hint; have := ($hF).ct; have := ($hF).lz
      try dsimp only [VG.Impl.MlDsa.PPC64LE.Verify.oP, VG.Impl.MlDsa.PPC64LE.Verify.oB,
        VG.Impl.MlDsa.PPC64LE.Verify.oSS, VG.Impl.MlDsa.PPC64LE.Verify.oSB, VG.Impl.MlDsa.PPC64LE.Verify.oCT]
      omega))

/-! ## Two runs -/

theorem vc_twoL {p : Params} {STK : Nat} {σ₁ σ₂ x y : State} (pub : vPub p σ₁ σ₂) (h₁ : VC p STK σ₁ x)
    (h₂ : VC p STK σ₂ y) : Two (vlay p STK σ₁) vWb STK x y :=
  ⟨h₁.site, vlay_pub pub ▸ h₂.site, by rw [h₁.sp, h₂.sp, pub.1]⟩

/-- Two runs whose entry states have the same layout. -/
def VTwo (p : Params) (STK : Nat) (x y : State) : Prop := ∃ σ, Two (vlay p STK σ) vWb STK x y

theorem vtaint31 {p : Params} {STK : Nat} {c : Prog isa} {hc : VG.Taint.Hint VG.PPC64LE.taint.T}
    (h : (VG.PPC64LE.taint.check (Taint.ofRegs [.r31]) c hc).isSome = true) :
    RelCT isa (VTwo p STK) c fun _ _ => True :=
  RelCT.exists_ fun _ => taint31 (fun _ _ h => h) h

theorem vtaint4 {p : Params} {STK : Nat} {c : Prog isa} {hc : VG.Taint.Hint VG.PPC64LE.taint.T}
    (h : (VG.PPC64LE.taint.check (Taint.ofRegs [.r28, .r29, .r30, .r31]) c hc).isSome = true) :
    RelCT isa (VTwo p STK) c fun _ _ => True :=
  RelCT.exists_ fun _ => taint4 (fun _ _ h => h) h

/-- A piece without calls, checked by the taint analysis from `scratch`. -/
theorem vrel31 {p : Params} {STK : Nat} {I : State → State → Prop} (hI : ∀ σ s, I σ s → VC p STK σ s)
    {c : Prog isa} {hc : VG.Taint.Hint VG.PPC64LE.taint.T}
    (h : (VG.PPC64LE.taint.check (Taint.ofRegs [.r31]) c hc).isSome = true) :
    RelCT isa (Rel2 (VPre p STK) (vPub p) I) c fun _ _ => True :=
  rel_of (vtaint31 h) fun σ₁ _ _ _ _ _ pub h₁ h₂ => ⟨σ₁, vc_twoL pub (hI _ _ h₁) (hI _ _ h₂)⟩

/-! ## The state, but for `r3` and `r24` -/

theorem VC.regs2 {p : Params} {STK : Nat} {σ s s' : State} (h : VC p STK σ s) (hr : Regs2 s s') :
    VC p STK σ s' :=
  ⟨h.site.regs2 hr, hr.rd.trans h.rd, hr.wr.trans h.wr, hr.sp.trans h.sp,
    fun r hp hs => by
      have : r ≠ .r3 ∧ r ≠ .r24 := ⟨fun e => by subst e; simp [preserved] at hp,
        fun e => by subst e; simp [savedTop] at hs⟩
      rw [hr.gpr r this.1 this.2]; exact h.pres r hp hs,
    by rw [hr.mem]; exact h.sav, by rw [hr.mem]; exact h.pk, by rw [hr.mem]; exact h.mu, by rw [hr.mem]; exact h.sg,
    fun hc hne => by rw [hr.mem]; exact h.cache hc hne⟩

/-! ## A branch on `r24` -/

/-- `ifOk c`: `c` if `r24 ≠ 0`, where `r24` is `v σ`, a function of the
public data. -/
theorem ifOk_piece {Pre : State → Prop} {Pub : State → State → Prop} {I J : State → State → Prop} {c : Prog isa}
    {v : State → BitVec 64}
    (hv : ∀ σ s, Pre σ → I σ s → s.gpr .r24 = v σ)
    (hpub : ∀ σ₁ σ₂, Pre σ₁ → Pre σ₂ → Pub σ₁ σ₂ → v σ₁ = v σ₂)
    (hc : Piece Pre Pub (fun σ s => I σ s ∧ v σ ≠ 0) J c)
    (he : ∀ σ s, Pre σ → I σ s → v σ = 0 → J σ s) :
    Piece Pre Pub I J (ifOk c) := by
  refine ⟨fun σ s hp hs => ?_, ?_⟩
  · have h24 := hv σ s hp hs
    refine WP.ite _ (eval_nonzero s .r24) (fun hb => hc.ok σ _ hp ⟨hs, ?_⟩) fun hb => ?_
    · rw [← h24]; simpa using hb
    · have : v σ = 0 := by rw [← h24]; simpa using hb
      exact WP.block_nil (he σ _ hp hs this)
  · refine RelCT.ite ?_ ?_ ?_
    · rintro _ _ ⟨σ₁, σ₂, p₁, p₂, pub, hx, hy⟩
      rw [eval_nonzero, eval_nonzero, hv _ _ p₁ hx, hv _ _ p₂ hy, hpub _ _ p₁ p₂ pub]
    · refine RelCT.mono hc.tr (fun _ _ ⟨⟨σ₁, σ₂, p₁, p₂, pub, hx, hy⟩, hb⟩ =>
        ⟨σ₁, σ₂, p₁, p₂, pub, ⟨hx, ?_⟩, ⟨hy, ?_⟩⟩) fun _ _ h => h
      · rw [eval_nonzero] at hb
        rw [← hv _ _ p₁ hx]; simpa using hb
      · rw [eval_nonzero] at hb
        rw [← hpub _ _ p₁ p₂ pub, ← hv _ _ p₁ hx]; simpa using hb
    · exact RelCT.block_nil fun _ _ _ => trivial

end VG.Proof.MlDsa.PPC64LE.Verify

end

end

/-!
# ML-DSA verification on PPC64LE: the primitives, and the hint

As on 32-bit ARM (`Proof/MlDsa/Arm/Verify/Hint.lean`): the primitives
verification calls, verified with at most `S` bytes of stack (`VPrimsOk`);
and the hint `h` of the signature, unpacked to polynomials `0, …, k - 1`,
with `r24` 1 if it is well formed and 0 if not (`hint_piece`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.PPC64LE.Verify

open VG VG.PPC64LE VG.Proof.MlKem.PPC64LE
open VG.Proof.MlDsa.PPC64LE.KeyGen (Site OkW ix tri lpa scrLen PtrIn Piece Two Rel2 rel_of relInv Callee HbuOk hbu_ok
  hbu_tr zx and24_ok)
open VG.Impl.MlDsa.PPC64LE.Verify
open VG.Impl.MlDsa.PPC64LE.KeyGen (and24)
open VG.Spec.MlDsa (Params hintBitUnpack)
open VG.Proof.MlDsa (HintIs)
open VG.Spec.Sha3 (bytesAt)

/-! ## The primitives -/

/-- The primitives, each verified against its contract with at most `S`
bytes of stack. -/
structure VPrimsOk (P : Prims) (S : Nat) : Prop where
  ntt : Callee P.ntt (fun stk => Proof.MlDsa.nttContract PPC64LE.abi stk) S
  invNtt : Callee P.invNtt (fun stk => Proof.MlDsa.nttInvContract PPC64LE.abi stk) S
  mul : Callee P.mul (fun stk => Proof.MlDsa.mulContract PPC64LE.abi stk) S
  mulAdd : Callee P.mulAdd (fun stk => Proof.MlDsa.mulAddContract PPC64LE.abi stk) S
  sub : Callee P.sub (fun stk => Proof.MlDsa.subContract PPC64LE.abi stk) S
  ball : Callee P.ball (fun stk => Proof.MlDsa.sampleInBallContract PPC64LE.abi stk) S
  useHint : Callee P.useHint (fun stk => Proof.MlDsa.useHintContract PPC64LE.abi stk) S
  simpleBitPack : Callee P.simpleBitPack (fun stk => Proof.MlDsa.simpleBitPackContract PPC64LE.abi stk) S
  bitUnpack : Callee P.bitUnpack (fun stk => Proof.MlDsa.bitUnpackContract PPC64LE.abi stk) S
  unpackT1 : Callee P.unpackT1 (fun stk => Proof.MlDsa.unpackT1Contract PPC64LE.abi stk) S
  hintUnpack : Callee P.hintUnpack (fun stk => Proof.MlDsa.hintBitUnpackContract PPC64LE.abi stk) S
  normLt : Callee P.normLt (fun stk => Proof.MlDsa.normLtContract PPC64LE.abi stk) S

/-! ## The signature -/

/-- `h`, or `⊥`, of the signature of a run from `σ`. -/
abbrev hintOf (p : Params) (σ : State) : Option (List (Vector Bool Spec.MlDsa.n)) :=
  Proof.MlDsa.Verify.vHint p (sgOf p σ)

/-- Bytes of the signature, from its bytes in memory. -/
theorem sig_slice {p : Params} {STK : Nat} {σ s : State} (h : VC p STK σ s) {o l : Nat} (hl : o + l ≤ p.sigLen) :
    bytesAt s.mem ((vlay p STK σ).A 4 o) l = ((sgOf p σ).drop o).take l := by
  have e := h.sg
  simp only [Lay.A, BitVec.add_zero] at e ⊢
  rw [← e, Proof.MlKem.bytesAt_slice _ _ hl]

/-- Bytes of the public key, from its bytes in memory. -/
theorem pk_slice {p : Params} {STK : Nat} {σ s : State} (h : VC p STK σ s) {o l : Nat} (hl : o + l ≤ p.pkLen) :
    bytesAt s.mem ((vlay p STK σ).A 2 o) l = ((pkOf p σ).drop o).take l := by
  have e := h.pk
  simp only [Lay.A, BitVec.add_zero] at e ⊢
  rw [← e, Proof.MlKem.bytesAt_slice _ _ hl]

/-! ## The hint -/

/-- After the hint. -/
structure V1 (p : Params) (STK : Nat) (σ s : State) : Prop where
  vc : VC p STK σ s
  r24 : s.gpr .r24 = flag (hintOf p σ).isSome
  hint : ∀ h, hintOf p σ = some h → HintIs s.mem ((vlay p STK σ).A 0 (oP 0)) p.k h

/-- After the call of `HintBitUnpack`: its result in `r3`. -/
structure H1 (p : Params) (STK : Nat) (σ s : State) : Prop where
  vc : VC p STK σ s
  r24 : s.gpr .r24 = 1
  r3 : zx (s.gpr .r3) = flag (hintOf p σ).isSome
  hint : ∀ h, hintOf p σ = some h → HintIs s.mem ((vlay p STK σ).A 0 (oP 0)) p.k h

section
variable {P : Prims} {S : Nat} (hP : VPrimsOk P S) {p : Params} (hF : VFacts p) {STK : Nat} (hS : S ≤ STK)
include hP hF hS

omit hP hS in
theorem hint_m {σ : State} :
    HbuOk (vlay p STK σ) vWb (.r28, oHint p) (p.ω + p.k) p.ω (pH 0) (256 * p.k) := by
  have hk := hF.k; have hom := hF.om; have hl := hF.l
  have ho : oHint p < 2 ^ 31 := by
    rw [hF.hint]; rcases hF.ct with h | h | h <;> rcases hF.lz with h' | h' <;> rw [h, h'] <;> omega_arith
  exact ⟨⟨vptr_ok rfl ho, by vsep hF⟩, ⟨vptr_ok rfl (by decide), by vsep hF⟩, show ix Reg.r31 ∈ vWb by decide,
    by vsep hF, by rw [Nat.add_sub_cancel_left]; exact hF.hp, by omega_arith, by rw [Nat.add_sub_cancel_left], by omega_arith⟩

omit hP hF hS in
theorem zx_of {x : BitVec 64} {b : Bool} (h : x.setWidth 32 = if b then 1 else 0) : zx x = flag b := by
  cases b <;> simp only [zx, h, flag] <;> decide

theorem hbu_ok' {σ s : State} (h : VC p STK σ s) (h24 : s.gpr .r24 = 1) :
    WP isa (hintUnpackAt P (.r28, oHint p) (p.ω + p.k) p.ω (pH 0) (256 * p.k)) s (H1 p STK σ) := by
  have hs := h.site
  unfold hintUnpackAt
  refine hbu_ok hP.hintUnpack hs hS (hint_m hF) fun s' k' hm => ?_
  have h' := h.keep k' (by vsep hF [vcChk])
  have eb : bytesAt s.mem (lpa (vlay p STK σ) (.r28, oHint p)) (p.ω + p.k) =
      ((sgOf p σ).drop (oHint p)).take (p.ω + p.k) := sig_slice h (by rw [hF.sig])
  rw [eb, Nat.add_sub_cancel_left] at hm
  refine ⟨h', by rw [k'.cs _ (by decide)]; exact h24, ?_, fun hh e => ?_⟩
  · show zx (s'.gpr .r3) = flag (hintBitUnpack p.ω p.k (((sgOf p σ).drop (oHint p)).take (p.ω + p.k))).isSome
    refine zx_of ?_
    split at hm
    · rename_i hh e; rw [e]; exact hm.1
    · rename_i e; rw [e]; exact hm
  · show HintIs s'.mem _ p.k hh
    have e' : hintBitUnpack p.ω p.k ((sgOf p σ).drop (oHint p) |>.take (p.ω + p.k)) = some hh := e
    rw [e'] at hm
    exact hm.2

theorem hbu_piece :
    VPiece p STK (fun σ s => VC p STK σ s ∧ s.gpr .r24 = 1) (H1 p STK)
      (hintUnpackAt P (.r28, oHint p) (p.ω + p.k) p.ω (pH 0) (256 * p.k)) := by
  refine ⟨fun σ s _ h => hbu_ok' hP hF hS h.1 h.2, ?_⟩
  unfold hintUnpackAt
  refine rel_of (Q := fun x y => ∃ σ, Two (vlay p STK σ) vWb STK x y ∧
    bytesAt x.mem (lpa (vlay p STK σ) (.r28, oHint p)) (p.ω + p.k) =
      bytesAt y.mem (lpa (vlay p STK σ) (.r28, oHint p)) (p.ω + p.k))
    (RelCT.exists_ fun σ => hbu_tr hP.hintUnpack hS (hint_m hF)
      fun x y ⟨T, e⟩ => ⟨T.1, T.2.1, T.2.2, e⟩) ?_
  intro σ₁ _ _ _ _ _ pub h₁ h₂
  refine ⟨σ₁, vc_twoL pub h₁.1 h₂.1, ?_⟩
  show bytesAt _ ((vlay p STK σ₁).A 4 (oHint p)) _ = bytesAt _ ((vlay p STK σ₁).A 4 (oHint p)) _
  rw [sig_slice h₁.1 (by rw [hF.sig]), pub.2.2.2.2.2.2.2, vlay_pub pub, sig_slice h₂.1 (by rw [hF.sig])]

omit hP hF hS in
theorem and24_piece : VPiece p STK (H1 p STK) (V1 p STK) (.block and24) := by
  refine ⟨fun σ s _ h => WP.mono (and24_ok s) fun s' ⟨_, e24, hr⟩ => ⟨h.vc.regs2 hr, ?_, ?_⟩,
    vrel31 (fun _ _ h => h.vc) (by taint_decide)⟩
  · rw [e24, h.r24, h.r3]; cases (hintOf p σ).isSome <;> decide
  · intro hh e; rw [hr.mem]; exact h.hint hh e

theorem hint_piece :
    VPiece p STK (fun σ s => VC p STK σ s ∧ s.gpr .r24 = 1) (V1 p STK) (hint P p) :=
  (hbu_piece hP hF hS).seq and24_piece

end

end VG.Proof.MlDsa.PPC64LE.Verify

end

end

/-!
# ML-DSA verification on PPC64LE: `z`

As on 32-bit ARM (`Proof/MlDsa/Arm/Verify/SampA.lean`): each `z[i]`, unpacked
from the signature to polynomial `8 + i`, and `r24 ← r24 ∧ (‖z[i]‖∞ < γ₁ - β)`
(`zOne_piece`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.PPC64LE.Verify

open VG VG.PPC64LE VG.Proof.MlKem.PPC64LE
open VG.Proof.MlDsa.PPC64LE.KeyGen (Site OkW ix tri lpa scrLen PtrIn Piece Two Rel2 rel_of relInv Callee BuOk bu_ok
  bu_tr nl_ok nl_tr polyIs_keepW keepD zx and24_ok)
open VG.Impl.MlDsa.PPC64LE.Verify
open VG.Impl.MlDsa.PPC64LE.KeyGen (and24)
open VG.Spec.MlDsa (Params toRq normRq)
open VG.Proof.MlDsa (HintIs PolyIs polyAt Reduced)
open VG.Proof.MlDsa.Verify (vZ)
open VG.Spec.Sha3 (bytesAt)

/-- `‖z[i]‖∞ < γ₁ - β` for every `i < j`. -/
abbrev zOk (p : Params) (σ : State) (j : Nat) : Bool :=
  decide (∀ i < j, normRq [toRq (vZ p (sgOf p σ) i)] < p.γ₁ - p.β)

/-- A hint kept by a part that writes apart from it. -/
theorem hintIs_keepW {L : Lay} {Wb : List Nat} (hL : OkW L Wb) {W : List (Nat × Nat × Nat)} {m m' : Mem}
    (hf : Frame (L.RL W) m m') {i o k : Nat} (h : sepAll L.sizes (i, o, 1024 * k) W = true) (hw : i ∈ Wb)
    (hk : 1024 * k ≤ 2 ^ 64) {hh : List (Vector Bool Spec.MlDsa.n)} (hi : HintIs m (L.A i o) k hh) :
    HintIs m' (L.A i o) k hh :=
  Proof.MlDsa.Verify.hintIs_frame hf hk (keepD hL h hw) hi

/-- After the hint and the first `j` of `z`. -/
structure V2 (p : Params) (STK : Nat) (j : Nat) (σ s : State) : Prop where
  vc : VC p STK σ s
  hint : ∃ h, hintOf p σ = some h ∧ HintIs s.mem ((vlay p STK σ).A 0 (oP 0)) p.k h
  z : ∀ i < j, PolyIs s.mem ((vlay p STK σ).A 0 (oP (8 + i))) (toRq (vZ p (sgOf p σ) i))
  r24 : s.gpr .r24 = flag (zOk p σ j)

theorem V2.keep {p : Params} (hF : VFacts p) {STK j : Nat} {σ s s' : State} (h : V2 p STK j σ s)
    {W : List (Nat × Nat × Nat)} (hk : Kept ((vlay p STK σ).RL W) s s') (hc : vcChk p STK W = true)
    (hh : sepAll [scrLen p, STK, p.pkLen, 64, p.sigLen] (0, oP 0, 1024 * p.k) W = true)
    (hz : ∀ i < j, sepAll [scrLen p, STK, p.pkLen, 64, p.sigLen] (0, oP (8 + i), 1024) W = true) :
    V2 p STK j σ s' := by
  have hL := h.vc.site.ok
  obtain ⟨hh', e, hi⟩ := h.hint
  exact ⟨h.vc.keep hk hc, ⟨hh', e, hintIs_keepW hL hk.frame hh (by decide) (by have := hF.k; omega_arith) hi⟩,
    fun i hi' => polyIs_keepW hL hk.frame (hz i hi') (by decide) rfl (h.z i hi'),
    by rw [hk.cs _ (by decide)]; exact h.r24⟩

theorem flag_and (a b : Bool) : flag a &&& flag b = flag (a && b) := by
  cases a <;> cases b <;> decide

theorem zOk_succ (p : Params) (σ : State) (j : Nat) :
    zOk p σ (j + 1) = (zOk p σ j && decide (normRq [toRq (vZ p (sgOf p σ) j)] < p.γ₁ - p.β)) := by
  simp only [zOk]
  rw [← Bool.decide_and]
  refine decide_eq_decide.mpr (Iff.intro (fun h => ⟨fun i hi => h i (by omega_arith), h j (by omega_arith)⟩) fun h i hi => ?_)
  rcases (by omega_arith : i < j ∨ i = j) with hi | rfl
  exacts [h.1 i hi, h.2]

/-! ## One `z[i]` -/

section
variable {P : Prims} {S : Nat} (hP : VPrimsOk P S) {p : Params} (hF : VFacts p) {STK : Nat} (hS : S ≤ STK)
include hP hF hS

omit hP hS in
theorem bu_m {σ : State} {j : Nat} (hj : j < p.ℓ) :
    BuOk (vlay p STK σ) vWb (.r28, p.ctildeLen + lenZ p * j) (lenZ p) (p.γ₁ - 1) p.γ₁ (pZ j) := by
  have hl := hF.l
  obtain ⟨hb, hlz, hg⟩ := hF.bu
  refine ⟨⟨vptr_ok rfl ?_, ?_⟩, ⟨vptr_ok rfl (by unfold oP; omega_arith), by vsep hF⟩, show ix Reg.r31 ∈ vWb by decide,
    ?_, hb, hlz, ?_⟩
  · rcases hF.ct with e | e | e <;> rcases hF.lz with e' | e' <;> rw [e, e'] <;> omega_arith
  · rcases hF.lz with e | e <;> vsep hF [hF.sig, hF.hint, e]
  · rcases hF.lz with e | e <;> vsep hF [hF.sig, hF.hint, e]
  · rcases hF.lz with e | e <;> rw [e] <;> omega_arith

/-- After `z[j]` is unpacked. -/
abbrev Z1 (p : Params) (STK j : Nat) (σ s : State) : Prop :=
  V2 p STK j σ s ∧ PolyIs s.mem ((vlay p STK σ).A 0 (oP (8 + j))) (toRq (vZ p (sgOf p σ) j))

theorem bu_piece {j : Nat} (hj : j < p.ℓ) :
    VPiece p STK (V2 p STK j) (Z1 p STK j)
      (bitUnpackAt P (.r28, p.ctildeLen + lenZ p * j) (lenZ p) (p.γ₁ - 1) p.γ₁ (pZ j)) := by
  have hl := hF.l
  refine ⟨fun σ s _ h => ?_, ?_⟩
  · unfold bitUnpackAt
    refine bu_ok hP.bitUnpack h.vc.site hS (bu_m hF hj) fun s' k' hz => ⟨h.keep hF k' ?_ ?_ ?_, ?_⟩
    · rcases hF.lz with e | e <;> vsep hF [vcChk, hF.sig, hF.hint, e]
    · vsep hF
    · intro i hi; vsep hF
    · have e : bytesAt s.mem (lpa (vlay p STK σ) (.r28, p.ctildeLen + lenZ p * j)) (lenZ p) =
          ((sgOf p σ).drop (p.ctildeLen + lenZ p * j)).take (lenZ p) :=
        sig_slice h.vc (by rw [hF.sig, hF.hint]; rcases hF.lz with e | e <;> rw [e] <;> omega_arith)
      rw [e] at hz
      exact hz
  · unfold bitUnpackAt
    exact rel_of (RelCT.exists_ fun σ => bu_tr hP.bitUnpack hS (bu_m hF hj) fun x y h => h)
      fun σ₁ _ _ _ _ _ pub h₁ h₂ => ⟨σ₁, vc_twoL pub h₁.vc h₂.vc⟩

/-- After the norm of `z[j]`. -/
abbrev Z2 (p : Params) (STK j : Nat) (σ s : State) : Prop :=
  Z1 p STK j σ s ∧ zx (s.gpr .r3) = flag (decide (normRq [toRq (vZ p (sgOf p σ) j)] < p.γ₁ - p.β))

theorem nl_piece {j : Nat} (hj : j < p.ℓ) :
    VPiece p STK (Z1 p STK j) (Z2 p STK j) (normLtAt P (pZ j) (p.γ₁ - p.β)) := by
  have hl := hF.l
  have pf : ∀ σ, PtrIn (vlay p STK σ) (pZ j) 1024 := fun σ => ⟨vptr_ok rfl (by unfold oP; omega_arith), by vsep hF⟩
  refine ⟨fun σ s _ h => ?_, ?_⟩
  · unfold normLtAt
    have hr0 : Reduced s.mem (lpa (vlay p STK σ) (pZ j)) := h.2.1
    have hb : p.γ₁ - p.β < 2 ^ 31 := hF.nb.1
    refine nl_ok hP.normLt h.1.vc.site hS (bd := p.γ₁ - p.β) (pf σ) hb hr0 fun s' k' hr => ⟨⟨h.1.keep hF k'
      (by vsep hF [vcChk]) (by vsep hF) (fun i hi => by vsep hF),
      polyIs_keepW h.1.vc.site.ok k'.frame (by vsep hF) (by decide) rfl h.2⟩, ?_⟩
    rw [show polyAt s.mem (lpa (vlay p STK σ) (pZ j)) = _ from h.2.2] at hr
    exact zx_of (by rw [hr]; simp only [decide_eq_true_eq])
  · unfold normLtAt
    refine rel_of (Q := fun x y => ∃ σ, Two (vlay p STK σ) vWb STK x y ∧
      Reduced x.mem (lpa (vlay p STK σ) (pZ j)) ∧ Reduced y.mem (lpa (vlay p STK σ) (pZ j)))
      (RelCT.exists_ fun σ => nl_tr hP.normLt hS (bd := p.γ₁ - p.β) (pf σ) hF.nb.1
        fun x y ⟨T, a, b⟩ => ⟨T.1, T.2.1, T.2.2, a, b⟩)
      fun σ₁ _ _ _ _ _ pub h₁ h₂ => ?_
    have r₂ : Reduced _ (lpa (vlay p STK _) (pZ j)) := h₂.2.1
    rw [← vlay_pub pub] at r₂
    exact ⟨σ₁, vc_twoL pub h₁.1.vc h₂.1.vc, h₁.2.1, r₂⟩

omit hP hF hS in
theorem and24z_piece {j : Nat} : VPiece p STK (Z2 p STK j) (V2 p STK (j + 1)) (.block and24) := by
  refine ⟨fun σ s _ h => WP.mono (and24_ok s) fun s' ⟨_, e24, hr⟩ => ?_,
    vrel31 (fun _ _ h => h.1.1.vc) (by taint_decide)⟩
  obtain ⟨hh, e, hi⟩ := h.1.1.hint
  refine ⟨h.1.1.vc.regs2 hr, ⟨hh, e, by rw [hr.mem]; exact hi⟩, fun i hi' => ?_, ?_⟩
  · rw [hr.mem]
    rcases (by omega_arith : i < j ∨ i = j) with hi' | rfl
    exacts [h.1.1.z i hi', h.1.2]
  · rw [e24, h.1.1.r24, h.2, flag_and, zOk_succ]

theorem zOne_piece {j : Nat} (hj : j < p.ℓ) : VPiece p STK (V2 p STK j) (V2 p STK (j + 1)) (zOne P p j) :=
  (bu_piece hP hF hS hj).seq ((nl_piece hP hF hS hj).seq and24z_piece)

end

end VG.Proof.MlDsa.PPC64LE.Verify

end

end

/-!
# ML-DSA verification on PPC64LE: `Â`

As on 32-bit ARM (`Proof/MlDsa/Arm/Verify/SampA.lean`): once the signature
is checked (`VB`), `ρ` to the seed `SB`, and each `Â[r, s]` sampled to
polynomial `20 + 8r + s`, two entries at a time in row-major order (one call
of `vg_mldsa_rej_ntt_x2`), its result ANDed into `r24` and the polynomial
masked with it (`rows_piece`). After the pair `2i`, `2i + 1`, the entries
before `(2i + 2) / ℓ, (2i + 2) % ℓ` are sampled (`dn_two`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.PPC64LE.Verify

open VG VG.PPC64LE VG.Proof.MlKem.PPC64LE
open VG.Proof.MlDsa.PPC64LE.KeyGen (Site OkW ix tri lpa scrLen PtrIn Piece Two Rel2 rel_of relInv Callee
  polyIs_keepW polyAt_keepW reduced_keepW bytes_keepW keepD setB_ok copyS andMask_ok masked_poly taint31
  zx zx_01 zx_one Regs2)
open VG.Impl.MlDsa.PPC64LE.Verify
open VG.Impl.MlDsa.PPC64LE.KeyGen (and24 mask setB seqR sampled)
open VG.Impl.MlKem.PPC64LE (copy)
open VG.Spec.MlDsa (Params toRq normRq rejNTTPoly minBounds Outcome)
open VG.Proof.MlDsa (HintIs PolyIs polyAt Reduced)
open VG.Proof.MlDsa.Verify (vZ vRho aSeed)
open VG.Proof.MlDsa.KeyGen (ifp ifn seedA_eq)
open VG.Spec.Sha3 (bytesAt)

/-! ## After the checks of the signature -/

/-- The hint well formed and `z` small, in memory. -/
structure VB (p : Params) (STK : Nat) (σ s : State) : Prop where
  vc : VC p STK σ s
  hint : ∃ h, hintOf p σ = some h ∧ HintIs s.mem ((vlay p STK σ).A 0 (oP 0)) p.k h
  z : ∀ i < p.ℓ, PolyIs s.mem ((vlay p STK σ).A 0 (oP (8 + i))) (toRq (vZ p (sgOf p σ) i))
  zok : zOk p σ p.ℓ = true

theorem VB.keep {p : Params} (hF : VFacts p) {STK : Nat} {σ s s' : State} (h : VB p STK σ s)
    {W : List (Nat × Nat × Nat)} (hk : Kept ((vlay p STK σ).RL W) s s') (hc : vcChk p STK W = true)
    (hh : sepAll [scrLen p, STK, p.pkLen, 64, p.sigLen] (0, oP 0, 1024 * p.k) W = true)
    (hz : ∀ i < p.ℓ, sepAll [scrLen p, STK, p.pkLen, 64, p.sigLen] (0, oP (8 + i), 1024) W = true) :
    VB p STK σ s' := by
  have hL := h.vc.site.ok
  obtain ⟨hh', e, hi⟩ := h.hint
  exact ⟨h.vc.keep hk hc, ⟨hh', e, hintIs_keepW hL hk.frame hh (by decide) (by have := hF.k; omega_arith) hi⟩,
    fun i hi' => polyIs_keepW hL hk.frame (hz i hi') (by decide) rfl (h.z i hi'), h.zok⟩

theorem VB.regs2 {p : Params} {STK : Nat} {σ s s' : State} (h : VB p STK σ s) (hr : Regs2 s s') :
    VB p STK σ s' := by
  obtain ⟨hh, e, hi⟩ := h.hint
  exact ⟨h.vc.regs2 hr, ⟨hh, e, by rw [hr.mem]; exact hi⟩, fun i hi' => by rw [hr.mem]; exact h.z i hi', h.zok⟩

/-- The entry `(r', s')` comes before `(r, c)`. -/
abbrev Dn (r c r' s' : Nat) : Prop := r' < r ∨ (r' = r ∧ s' < c)

/-- The address of `Â[r, s]`. -/
abbrev aA (p : Params) (STK : Nat) (σ : State) (r s : Nat) : Addr := (vlay p STK σ).A 0 (oP (20 + 8 * r + s))

/-- After the entries of `Â` before `(r, c)`. -/
structure VS (p : Params) (STK : Nat) (r c : Nat) (σ s : State) : Prop where
  vb : VB p STK σ s
  rho : bytesAt s.mem ((vlay p STK σ).A 0 oSB) 32 = vRho (pkOf p σ)
  red : ∀ r' s', s' < p.ℓ → Dn r c r' s' → Reduced s.mem (aA p STK σ r' s')
  ok : ∃ q : Bool, s.gpr .r24 = flag q ∧
    (q = true → ∀ r' s', s' < p.ℓ → Dn r c r' s' →
      ∃ b : Nat, rejNTTPoly b (aSeed (pkOf p σ) r' s') = some (polyAt s.mem (aA p STK σ r' s'))) ∧
    (q = false → ∃ r' s', s' < p.ℓ ∧ Dn r c r' s' ∧ rejNTTPoly minBounds.rejNTT (aSeed (pkOf p σ) r' s') = none)

theorem Dn.lt {r c r' s' : Nat} (hd : Dn r c r' s') (hs : s' < 8) (hc : c ≤ 8) : 8 * r' + s' < 8 * r + c ∧ r' ≤ r := by
  rcases hd with h | ⟨rfl, h⟩ <;> omega_arith

theorem flag_and01 (q : Bool) {x : BitVec 64} (hx : x.setWidth 32 = 0 ∨ x.setWidth 32 = 1) :
    flag q &&& zx x = flag (q && decide (x.setWidth 32 = 1)) := by
  rcases hx with h | h <;> simp only [zx, h] <;> cases q <;> decide

section
variable {P : Prims} {S : Nat} (hP : VPrimsOk P S) {p : Params} (hF : VFacts p) {STK : Nat} (hS : S ≤ STK)
include hP hF hS

/-! ## `ρ` to the seed -/

omit hP hS in
theorem rho_ok {σ s : State} (h : VB p STK σ s) (h24 : s.gpr .r24 = 1) :
    WP isa (copy .r30 0 .r31 oSB 32) s (VS p STK 0 0 σ) := by
  obtain hk := hF.k; have hl := hF.l
  refine WP.mono (copyS h.vc.site (sb := .r30) (so := 0) (db := .r31) (dO := oSB) (len := 32)
    ⟨vptr_ok rfl (by decide), by vsep hF⟩ ⟨vptr_ok rfl (by decide), by vsep hF⟩ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by vsep hF))
    fun s' ⟨k', b'⟩ => ⟨h.keep hF k' (by vsep hF [vcChk]) (by vsep hF) (fun i hi => by vsep hF), ?_,
      fun _ _ _ hd => absurd hd (by omega_arith), ⟨true, by rw [k'.cs .r24 (by decide), h24]; rfl,
        fun _ _ _ _ hd => absurd hd (by omega_arith), fun h => absurd h (by decide)⟩⟩
  show bytesAt s'.mem (lpa (vlay p STK σ) (.r31, oSB)) 32 = _
  rw [b', show lpa (vlay p STK σ) (.r30, 0) = (vlay p STK σ).A 2 0 from rfl, pk_slice h.vc (by rw [hF.pk]; omega_arith),
    List.drop_zero]
  rfl

end

/-! ## Two entries at a time, in row-major order -/

/-- The entries before `(g / ℓ, g % ℓ)` are those before `g` in row-major order. -/
theorem dn_flat {l g r' s' : Nat} (hl : 0 < l) (hs : s' < l) : Dn (g / l) (g % l) r' s' ↔ l * r' + s' < g := by
  have hg := Nat.div_add_mod g l
  have hm := Nat.mod_lt g hl
  generalize g / l = q at hg ⊢
  generalize g % l = m at hg hm ⊢
  subst hg
  constructor
  · rintro (h | ⟨rfl, h⟩)
    · have h' := Nat.mul_le_mul_left l (Nat.succ_le_of_lt h)
      rw [Nat.mul_succ] at h'
      omega_using [h', hs]
    · omega_using [h]
  · intro h
    rcases Nat.lt_trichotomy r' q with h' | rfl | h'
    · exact .inl h'
    · exact .inr ⟨rfl, by omega_using [h]⟩
    · have h'' := Nat.mul_le_mul_left l (Nat.succ_le_of_lt h')
      rw [Nat.mul_succ] at h''
      omega_using [h, h'', hm]

theorem flat_eq {l r' s' : Nat} (hs : s' < l) : (l * r' + s') / l = r' ∧ (l * r' + s') % l = s' := by
  have hl : 0 < l := Nat.lt_of_le_of_lt (Nat.zero_le _) hs
  refine ⟨?_, ?_⟩
  · rw [Nat.add_comm, Nat.add_mul_div_left _ _ hl, Nat.div_eq_of_lt hs, Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs]

/-- The entries before `f + 2` are those before `f`, and the entries `f` and `f + 1`. -/
theorem dn_two {l f r' s' : Nat} (hl : 0 < l) (hs : s' < l) :
    Dn ((f + 2) / l) ((f + 2) % l) r' s' ↔
      Dn (f / l) (f % l) r' s' ∨ (r' = f / l ∧ s' = f % l) ∨ (r' = (f + 1) / l ∧ s' = (f + 1) % l) := by
  rw [dn_flat hl hs, dn_flat hl hs]
  constructor
  · intro h
    rcases (by omega_using [h] : l * r' + s' < f ∨ l * r' + s' = f ∨ l * r' + s' = f + 1) with h | e | e
    · exact .inl h
    · exact .inr (.inl ⟨by rw [← e, (flat_eq hs).1], by rw [← e, (flat_eq hs).2]⟩)
    · exact .inr (.inr ⟨by rw [← e, (flat_eq hs).1], by rw [← e, (flat_eq hs).2]⟩)
  · rintro (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · omega_using [h]
    · have := Nat.div_add_mod f l; omega_using [this]
    · have := Nat.div_add_mod (f + 1) l; omega_using [this]

theorem flag_and2 (q : Bool) {x y : BitVec 64} (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1) :
    flag q &&& x &&& y = flag (q && decide (x = 1) && decide (y = 1)) := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> cases q <;> decide

/-- The check is the same for every offset: its hint is computed once. -/
theorem vAndMask_taint : ∀ j < 128, (VG.PPC64LE.taint.check (Taint.ofRegs [.r31])
    (.seq (.block and24) (mask (pS j)))
    (VG.Taint.hintOf VG.PPC64LE.taint (Taint.ofRegs [.r31]) (.seq (.block and24) (mask (sc 0))))).isSome = true := by
  decide +kernel

theorem vAnd2_taint : (VG.PPC64LE.taint.check (Taint.ofRegs [.r31]) (.block Impl.MlDsa.PPC64LE.KeyGen.and2) (.block [])).isSome = true := by
  taint_decide

/-- The check is the same for every offset: its hint is computed once. -/
theorem vMaskR_taint : ∀ j < 84,
    (VG.PPC64LE.taint.check (Taint.ofRegs [.r31]) (Impl.MlDsa.PPC64LE.KeyGen.maskR .r4 (pS j))
      (VG.Taint.hintOf VG.PPC64LE.taint (Taint.ofRegs [.r31]) (Impl.MlDsa.PPC64LE.KeyGen.maskR .r4 (sc 0)))).isSome = true ∧
    (VG.PPC64LE.taint.check (Taint.ofRegs [.r31]) (Impl.MlDsa.PPC64LE.KeyGen.maskR .r3 (pS j))
      (VG.Taint.hintOf VG.PPC64LE.taint (Taint.ofRegs [.r31]) (Impl.MlDsa.PPC64LE.KeyGen.maskR .r3 (sc 0)))).isSome = true := by
  decide +kernel

section
variable {p : Params} (hF : VFacts p) {STK : Nat}
include hF

/-- The arguments of the call of the pair `(r₀, c₀)`, `(r₁, c₁)`. -/
theorem r2V_m {σ : State} {r0 c0 r1 c1 : Nat} (hr0 : r0 < p.k) (hc0 : c0 < p.ℓ) (hr1 : r1 < p.k) (hc1 : c1 < p.ℓ)
    (h01 : 8 * r0 + c0 < 8 * r1 + c1) :
    KeyGen.R2Ok (vlay p STK σ) vWb (sc oSB) (pA r0 c0) (pA r1 c1) pC c0 r0 c1 r1 := by
  obtain hk := hF.k; have hl := hF.l
  exact ⟨⟨vptr_ok rfl (by decide), by vsep hF⟩, ⟨vptr_ok rfl (by unfold oP; omega_arith), by vsep hF⟩,
    ⟨vptr_ok rfl (by unfold oP; omega_arith), by vsep hF⟩, ⟨vptr_ok rfl (by decide), by vsep hF⟩,
    show ix Reg.r31 ∈ vWb by decide, show ix Reg.r31 ∈ vWb by decide, show ix Reg.r31 ∈ vWb by decide,
    by omega_arith, by omega_arith, by omega_arith, by omega_arith,
    by vsep hF, by vsep hF, by vsep hF, by vsep hF, by vsep hF, by vsep hF⟩

/-- The code of a pair. -/
abbrev pairC (r0 c0 r1 c1 : Nat) : Prog isa :=
  .seq (Impl.MlDsa.PPC64LE.KeyGen.pairAt (sc oSB) (pA r0 c0) (pA r1 c1) pC c0 r0 c1 r1) (Impl.MlDsa.PPC64LE.KeyGen.sampled2 (pA r0 c0) (pA r1 c1))

theorem pairC_ok {R0 C0 R1 C1 r0 c0 r1 c1 : Nat} (hr0 : r0 < p.k) (hc0 : c0 < p.ℓ) (hr1 : r1 < p.k)
    (hc1 : c1 < p.ℓ) (h01 : 8 * r0 + c0 < 8 * r1 + c1)
    (hold : ∀ r' s', s' < p.ℓ → Dn R0 C0 r' s' → 8 * r' + s' < 8 * r0 + c0)
    (hiff : ∀ r' s', s' < p.ℓ →
      (Dn R1 C1 r' s' ↔ Dn R0 C0 r' s' ∨ (r' = r0 ∧ s' = c0) ∨ (r' = r1 ∧ s' = c1)))
    {σ s : State} (h : VS p STK R0 C0 σ s) :
    WP isa (pairC r0 c0 r1 c1) s (VS p STK R1 C1 σ) := by
  obtain hk := hF.k; have hl := hF.l
  have hs := h.vb.vc.site
  have hL := hs.ok
  have pa0 : PtrIn (vlay p STK σ) (pA r0 c0) 1024 := ⟨vptr_ok rfl (by unfold oP; omega_arith), by vsep hF⟩
  have pa1 : PtrIn (vlay p STK σ) (pA r1 c1) 1024 := ⟨vptr_ok rfl (by unfold oP; omega_arith), by vsep hF⟩
  -- the call
  refine WP.seq (KeyGen.r2_ok hs (r2V_m hF hr0 hc0 hr1 hc1 h01) fun s₃ k₃ st₀ st₁ => ?_)
  have e0 : KeyGen.seedOf s.mem (lpa (vlay p STK σ) (sc oSB)) c0 r0 = aSeed (pkOf p σ) r0 c0 := by
    show bytesAt s.mem ((vlay p STK σ).A 0 oSB) 32 ++ _ = _
    rw [h.rho]; exact (seedA_eq _ _ _).symm
  have e1 : KeyGen.seedOf s.mem (lpa (vlay p STK σ) (sc oSB)) c1 r1 = aSeed (pkOf p σ) r1 c1 := by
    show bytesAt s.mem ((vlay p STK σ).A 0 oSB) 32 ++ _ = _
    rw [h.rho]; exact (seedA_eq _ _ _).symm
  rw [e0] at st₀
  rw [e1] at st₁
  obtain ⟨-, red₀, w₀⟩ := st₀.outcome
  obtain ⟨-, red₁, w₁⟩ := st₁.outcome
  obtain kv₃ := h.vb.keep hF k₃ (by vsep hF [vcChk]) (by vsep hF) (fun i hi => by vsep hF)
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
  have co₁' : ∀ t < 256, coeffAt s₅.mem (aA p STK σ r1 c1) t =
      if s₄.gpr .r4 = 1 then coeffAt s₄.mem (aA p STK σ r1 c1) t else 0 := co₁
  have co₀' : ∀ t < 256, coeffAt s₆.mem (aA p STK σ r0 c0) t =
      if s₅.gpr .r3 = 1 then coeffAt s₅.mem (aA p STK σ r0 c0) t else 0 := co₀
  obtain ⟨pi₁, p1₁, _⟩ := masked_poly (m := s₄.mem) (m' := s₅.mem) (q := aA p STK σ r1 c1)
    (r := (s₃.gpr .r4).setWidth 32) (fun e => by rw [r₄.mem]; exact red₁ e) fun t ht => by
      rw [co₁' t ht, g4]
      by_cases e : s₃.gpr .r4 = 1
      · rw [ifp e, ifp (w₁.mp e)]
      · rw [ifn e, ifn (fun e' => e (w₁.mpr e'))]
  obtain ⟨pi₀, p1₀, _⟩ := masked_poly (m := s₅.mem) (m' := s₆.mem) (q := aA p STK σ r0 c0)
    (r := (s₃.gpr .r3).setWidth 32)
    (fun e => reduced_keepW hL k₅.frame (i := 0) (o := oP (20 + 8 * r0 + c0)) (by vsep hF) (by decide) rfl
      (by rw [r₄.mem]; exact red₀ e)) fun t ht => by
      rw [co₀' t ht, e5, e3]
      by_cases e : s₃.gpr .r3 = 1
      · rw [ifp e, ifp (w₀.mp e)]
      · rw [ifn e, ifn (fun e' => e (w₀.mpr e'))]
  -- what the pair keeps of the entries before it
  obtain kept : ∀ r' s', s' < p.ℓ → Dn R0 C0 r' s' →
      polyAt s₆.mem (aA p STK σ r' s') = polyAt s.mem (aA p STK σ r' s') ∧
      (Reduced s.mem (aA p STK σ r' s') → Reduced s₆.mem (aA p STK σ r' s')) := fun r' s' hs' hd => by
    have := hold r' s' hs' hd
    refine ⟨(polyAt_keepW hL k₆.frame (by vsep hF) (by decide) rfl).trans
      ((polyAt_keepW hL k₅.frame (by vsep hF) (by decide) rfl).trans
        (by rw [r₄.mem]; exact polyAt_keepW hL k₃.frame (by vsep hF) (by decide) rfl)), fun hr => ?_⟩
    refine reduced_keepW hL k₆.frame (by vsep hF) (by decide) rfl
      (reduced_keepW hL k₅.frame (by vsep hF) (by decide) rfl ?_)
    rw [r₄.mem]; exact reduced_keepW hL k₃.frame (by vsep hF) (by decide) rfl hr
  have q₀ : polyAt s₅.mem (aA p STK σ r0 c0) = polyAt s₃.mem (aA p STK σ r0 c0) := by
    rw [polyAt_keepW hL k₅.frame (i := 0) (o := oP (20 + 8 * r0 + c0)) (by vsep hF) (by decide) rfl, r₄.mem]
  have q₁ : polyAt s₆.mem (aA p STK σ r1 c1) = polyAt s₅.mem (aA p STK σ r1 c1) :=
    polyAt_keepW hL k₆.frame (i := 0) (o := oP (20 + 8 * r1 + c1)) (by vsep hF) (by decide) rfl
  have rho₆ : bytesAt s₆.mem ((vlay p STK σ).A 0 oSB) 32 = vRho (pkOf p σ) := by
    rw [bytes_keepW hL k₆.frame (i := 0) (o := oSB) (l := 32) (by vsep hF) (by decide) (by decide),
      bytes_keepW hL k₅.frame (i := 0) (o := oSB) (l := 32) (by vsep hF) (by decide) (by decide), r₄.mem,
      bytes_keepW hL k₃.frame (i := 0) (o := oSB) (l := 32) (by vsep hF) (by decide) (by decide), h.rho]
  have h24 : s₆.gpr .r24 = s.gpr .r24 &&& s₃.gpr .r3 &&& s₃.gpr .r4 := by
    rw [k₆.cs .r24 (by decide), k₅.cs .r24 (by decide), e24, k₃.cs .r24 (by decide)]
  obtain ⟨q, hq, hok, hbad⟩ := h.ok
  refine ⟨((kv₃.regs2 r₄).keep hF k₅ (by vsep hF [vcChk]) (by vsep hF) (fun i hi => by vsep hF)).keep hF k₆
      (by vsep hF [vcChk]) (by vsep hF) (fun i hi => by vsep hF), rho₆, fun r' s' hs' hd => ?_,
    ⟨q && decide (s₃.gpr .r3 = 1) && decide (s₃.gpr .r4 = 1), ?_, fun hq' r' s' hs' hd => ?_, fun hq' => ?_⟩⟩
  · rcases (hiff r' s' hs').mp hd with hd | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (kept r' s' hs' hd).2 (h.red r' s' hs' hd)
    · exact pi₀.1
    · exact reduced_keepW hL k₆.frame (i := 0) (o := oP (20 + 8 * r' + s')) (by vsep hF) (by decide) rfl pi₁.1
  · rw [h24, hq, flag_and2 q st₀.r01 st₁.r01]
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hq'
    obtain ⟨⟨hq1, h3⟩, h4⟩ := hq'
    rcases (hiff r' s' hs').mp hd with hd | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨b, hb⟩ := hok hq1 r' s' hs' hd
      exact ⟨b, by rw [(kept r' s' hs' hd).1]; exact hb⟩
    · rw [p1₀ (w₀.mp h3), q₀]; exact st₀.some h3
    · rw [q₁, p1₁ (w₁.mp h4), r₄.mem]; exact st₁.some h4
  · simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not] at hq'
    rcases hq' with (hq' | hq') | hq'
    · obtain ⟨r', s', hs', hd, hn⟩ := hbad hq'
      exact ⟨r', s', hs', (hiff r' s' hs').mpr (.inl hd), hn⟩
    · exact ⟨r0, c0, hc0, (hiff r0 c0 hc0).mpr (.inr (.inl ⟨rfl, rfl⟩)),
        st₀.bad (st₀.r01.resolve_right hq')⟩
    · exact ⟨r1, c1, hc1, (hiff r1 c1 hc1).mpr (.inr (.inr ⟨rfl, rfl⟩)),
        st₁.bad (st₁.r01.resolve_right hq')⟩

omit hF in
/-- `and2` keeps two runs in the layout. -/
theorem and2_two (σ : State) :
    RelCT isa (Two (vlay p STK σ) vWb STK) (.block Impl.MlDsa.PPC64LE.KeyGen.and2) (Two (vlay p STK σ) vWb STK) :=
  (RelCT.wpDep (M := isa) (taint31 (fun _ _ h => h) vAnd2_taint) (F := fun x x' => Regs2 x x')
    fun x y _ => ⟨WP.mono (KeyGen.and2_ok x) fun _ h => h.2.2, WP.mono (KeyGen.and2_ok y) fun _ h => h.2.2⟩).mono
      (fun _ _ h => h) fun _ _ ⟨_, _, _, T, rx, ry⟩ => ⟨T.1.regs2 rx, T.2.1.regs2 ry, by rw [rx.sp, ry.sp]; exact T.2.2⟩

theorem pairC_two {r0 c0 r1 c1 : Nat} (hr0 : r0 < p.k) (hc0 : c0 < p.ℓ) (hr1 : r1 < p.k) (hc1 : c1 < p.ℓ)
    (h01 : 8 * r0 + c0 < 8 * r1 + c1) (σ : State) :
    RelCT isa (fun x y => Two (vlay p STK σ) vWb STK x y ∧
      bytesAt x.mem ((vlay p STK σ).A 0 oSB) 32 = bytesAt y.mem ((vlay p STK σ).A 0 oSB) 32) (pairC r0 c0 r1 c1)
      fun _ _ => True := by
  obtain hk := hF.k; have hl := hF.l
  have m := r2V_m hF (STK := STK) (σ := σ) hr0 hc0 hr1 hc1 h01
  have pa1 : PtrIn (vlay p STK σ) (pA r1 c1) 1024 := ⟨vptr_ok rfl (by unfold oP; omega_arith), by vsep hF⟩
  refine RelCT.seq (VG.Proof.MlDsa.PPC64LE.KeyGen.RelCT.two (fun _ _ h => h.1)
    (KeyGen.r2_tr m fun x y h => ⟨h.1.1, h.1.2.1, h.1.2.2, h.2⟩) fun x hs => KeyGen.r2_ok hs m fun _ k _ _ => ⟨_, k⟩) ?_
  refine RelCT.seq (and2_two σ) (RelCT.seq (VG.Proof.MlDsa.PPC64LE.KeyGen.RelCT.two (fun _ _ h => h)
    (taint31 (fun _ _ h => h) (vMaskR_taint _ (by omega_arith)).1)
    fun x hs => WP.mono (KeyGen.maskR_gen hs (by decide) pa1 (show ix Reg.r31 ∈ vWb by decide)) fun _ h => ⟨_, h.1⟩) ?_)
  exact taint31 (fun _ _ h => h) (vMaskR_taint _ (by omega_arith)).2

theorem pairC_piece {R0 C0 R1 C1 r0 c0 r1 c1 : Nat} (hr0 : r0 < p.k) (hc0 : c0 < p.ℓ) (hr1 : r1 < p.k)
    (hc1 : c1 < p.ℓ) (h01 : 8 * r0 + c0 < 8 * r1 + c1)
    (hold : ∀ r' s', s' < p.ℓ → Dn R0 C0 r' s' → 8 * r' + s' < 8 * r0 + c0)
    (hiff : ∀ r' s', s' < p.ℓ →
      (Dn R1 C1 r' s' ↔ Dn R0 C0 r' s' ∨ (r' = r0 ∧ s' = c0) ∨ (r' = r1 ∧ s' = c1))) :
    VPiece p STK (VS p STK R0 C0) (VS p STK R1 C1) (pairC r0 c0 r1 c1) :=
  ⟨fun _ _ _ h => pairC_ok hF hr0 hc0 hr1 hc1 h01 hold hiff h,
    rel_of (Q := fun x y => ∃ σ, Two (vlay p STK σ) vWb STK x y ∧
      bytesAt x.mem ((vlay p STK σ).A 0 oSB) 32 = bytesAt y.mem ((vlay p STK σ).A 0 oSB) 32)
      (RelCT.exists_ fun σ => pairC_two hF hr0 hc0 hr1 hc1 h01 σ) fun σ₁ _ _ _ _ _ pub h₁ h₂ =>
        ⟨σ₁, vc_twoL pub h₁.vb.vc h₂.vb.vc, by rw [h₁.rho, vlay_pub pub, h₂.rho, pub.2.2.2.2.2.1]⟩⟩

theorem aPair_piece {i : Nat} (hi : 2 * i + 1 < p.k * p.ℓ) :
    VPiece p STK (VS p STK (2 * i / p.ℓ) (2 * i % p.ℓ)) (VS p STK (2 * (i + 1) / p.ℓ) (2 * (i + 1) % p.ℓ))
      (aPair p i) := by
  obtain hk := hF.k; have hl := hF.l
  have hl0 : 0 < p.ℓ := by omega_using [hl]
  have lt : ∀ f, f < p.k * p.ℓ → f / p.ℓ < p.k := fun f hf =>
    Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm p.ℓ p.k]; exact hf)
  rw [show 2 * (i + 1) = 2 * i + 2 by omega_using []]
  have d01 : Dn ((2 * i + 1) / p.ℓ) ((2 * i + 1) % p.ℓ) (2 * i / p.ℓ) (2 * i % p.ℓ) :=
    (dn_flat hl0 (Nat.mod_lt _ hl0)).mpr (by have := Nat.div_add_mod (2 * i) p.ℓ; omega_using [this])
  exact pairC_piece hF (lt _ (by omega_using [hi])) (Nat.mod_lt _ hl0) (lt _ hi) (Nat.mod_lt _ hl0)
    (d01.lt (by have := Nat.mod_lt (2 * i) hl0; omega_using [this, hl]) (by have := Nat.mod_lt (2 * i + 1) hl0; omega_using [this, hl])).1
    (fun r' s' hs' hd => (hd.lt (by omega_using [hs', hl]) (by have := Nat.mod_lt (2 * i) hl0; omega_using [this, hl])).1)
    fun r' s' hs' => dn_two hl0 hs'

/-- `Â`, two entries at a time. -/
theorem rows_piece : VPiece p STK (VS p STK 0 0) (VS p STK p.k 0) (seqR (aPair p) 0 (p.k * p.ℓ / 2)) := by
  obtain hk := hF.k; have hl := hF.l; have e2 := hF.kl2
  have hl0 : 0 < p.ℓ := by omega_using [hl]
  refine Piece.mono (Piece.seqR (I := fun i => VS p STK (2 * i / p.ℓ) (2 * i % p.ℓ)) (p.k * p.ℓ / 2) 0
    fun i _ hi => aPair_piece hF (by omega_using [hi, e2])) (fun σ s _ h => by simpa using h) fun σ s _ h => ?_
  simp only [Nat.zero_add] at h
  rwa [Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero e2), Nat.mul_div_cancel _ hl0, Nat.mul_mod_left] at h

end

end VG.Proof.MlDsa.PPC64LE.Verify
