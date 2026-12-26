module

public import VerifiedGarbage.Proof.MlDsa.Sign.Setup
import VerifiedGarbage.Proof.MlDsa.KeyGen.Masked
import VerifiedGarbage.Proof.MlDsa.Sign.Bounds
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.Framework.PPC64LE.Taint
meta import VerifiedGarbage.Proof.Framework.PPC64LE.Taint
public import VerifiedGarbage.Proof.MlDsa.PPC64LE.KeyGen.StepsCT
public import VerifiedGarbage.Proof.MlDsa.PPC64LE.KeyGen.Samp
public import VerifiedGarbage.Proof.MlDsa.PPC64LE.KeyGen.CallSP
public import VerifiedGarbage.Proof.MlDsa.PPC64LE.KeyGen.Contracts
import VerifiedGarbage.Proof.Framework.Contract
public import VerifiedGarbage.Proof.MlDsa.PPC64LE.KeyGen.CallV
public import VerifiedGarbage.Proof.MlDsa.PPC64LE.KeyGen.CallPair
import VerifiedGarbage.Proof.Framework.Covers
public import VerifiedGarbage.Proof.MlDsa.Sign.Leak
import VerifiedGarbage.Proof.MlDsa.PPC64LE.KeyGen.ContractsV
import VerifiedGarbage.Proof.Framework.PPC64LE.Step
import VerifiedGarbage.Proof.Framework.PPC64LE.Inline
import VerifiedGarbage.Proof.Framework.PPC64LE.RelCT
import VerifiedGarbage.Proof.Framework.RelCTAssoc
public import VerifiedGarbage.Proof.MlDsa.PPC64LE.Sign.Lay
public import VerifiedGarbage.Proof.MlDsa.PPC64LE.Rows
public import VerifiedGarbage.Proof.MlDsa.PPC64LE.KeyGen.Piece
public import VerifiedGarbage.Proof.MlKem.PPC64LE.TopSave
import VerifiedGarbage.Proof.MlKem.PPC64LE.SampleCT
import VerifiedGarbage.Proof.MlKem.PPC64LE.Sample
import VerifiedGarbage.Proof.Framework.PPC64LE.RegUpd
import VerifiedGarbage.Proof.Framework.PPC64LE.Exec
meta import VerifiedGarbage.Proof.MlDsa.PPC64LE.Sign.Lay
meta import VerifiedGarbage.Proof.MlDsa.PPC64LE.KeyGen.Piece
meta import VerifiedGarbage.Proof.MlKem.PPC64LE.TopSave
meta import VerifiedGarbage.Proof.MlKem.PPC64LE.SampleCT
meta import VerifiedGarbage.Proof.MlKem.PPC64LE.Sample
meta import VerifiedGarbage.Proof.MlKem.Mem
meta import VerifiedGarbage.Proof.Framework.PPC64LE.RegUpd
meta import VerifiedGarbage.Proof.Framework.PPC64LE.Exec
meta import VerifiedGarbage.Proof.MlDsa.PPC64LE.KeyGen.StepsCT
meta import VerifiedGarbage.Proof.MlDsa.PPC64LE.KeyGen.Samp
meta import VerifiedGarbage.Proof.MlDsa.PPC64LE.KeyGen.CallSP
meta import VerifiedGarbage.Proof.MlDsa.PPC64LE.KeyGen.Contracts
meta import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.MlDsa.PPC64LE.KeyGen.CallV
meta import VerifiedGarbage.Proof.Framework.Covers
meta import VerifiedGarbage.Proof.MlDsa.Sign.Leak
meta import VerifiedGarbage.Proof.MlDsa.Sign.Setup
meta import VerifiedGarbage.Proof.MlDsa.PPC64LE.KeyGen.ContractsV
meta import VerifiedGarbage.Proof.Framework.PPC64LE.Step
meta import VerifiedGarbage.Proof.Framework.PPC64LE.Inline
meta import VerifiedGarbage.Proof.Framework.PPC64LE.RelCT
meta import VerifiedGarbage.Proof.Framework.RelCTAssoc

/-! ### `MlDsa.PPC64LE.Sign.Control`, which only this module used -/

section

/-! ### `MlDsa.PPC64LE.Sign.Inv`, which only this module used -/

section

/-!
# ML-DSA signing on PPC64LE: what holds throughout, and the prologue

As key generation's and verification's (`KeyGen/Inv.lean`, `Verify/Inv.lean`):
what holds of the state throughout, from the entry state: the layout, the
permissions and stack pointer of the entry state, our caller's registers
saved in `scratch` (ML-KEM's `TopSaved`), the callee-saved registers we do
not save as they were, and the inputs; until the hash of `ρ″` with `rnd` in
buffer 4 and `sig` stored at `SIG` (`SC1`), and then with `sig` in buffer 4
(`SC2`, from `SC1` by loading `sig` into `r28`, `toSC2`). Which writes keep
them (`sc1Chk`, `sc2Chk`); the pieces of signing (`SPiece`); and the
prologue (`spro_piece`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.PPC64LE.Sign

open VG VG.PPC64LE VG.Proof.MlKem.PPC64LE
open VG.Proof.MlDsa.PPC64LE.KeyGen (Site OkW ix tri lpa scrLen PtrIn Piece disjW disjW' reg)
open VG.Impl.MlDsa.PPC64LE.Sign
open VG.Spec.MlDsa (Params)
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.Sha3.PPC64LE.Stream (mov)

/-! ## The inputs -/

section
variable (p : Params) (σ : State)

abbrev skOf : List Byte := bytesAt σ.mem (sSk σ) p.skLen
abbrev muOf : List Byte := bytesAt σ.mem (sMu σ) 64
abbrev rndOf : List Byte := bytesAt σ.mem (sRnd σ) 32

end

/-- The public data of `signWithRowsContract`. -/
def sPub (p : Params) (σ₁ σ₂ : State) : Prop :=
  σ₁.sp = σ₂.sp ∧ sSk σ₁ = sSk σ₂ ∧ sMu σ₁ = sMu σ₂ ∧ sRnd σ₁ = sRnd σ₂ ∧ sSig σ₁ = sSig σ₂ ∧
    sScr σ₁ = sScr σ₂ ∧ Spec.MlDsa.signLeak p (skOf p σ₁) (muOf σ₁) (rndOf σ₁) =
      Spec.MlDsa.signLeak p (skOf p σ₂) (muOf σ₂) (rndOf σ₂) ∧ sRows σ₁ = sRows σ₂ ∧ σ₁.gpr .r15 = σ₂.gpr .r15

/-- The pieces of signing. -/
abbrev SPiece (p : Params) (STK : Nat) := Piece (SPre p STK) (sPub p)

theorem slay1_pub {p : Params} {STK : Nat} {σ₁ σ₂ : State} (h : sPub p σ₁ σ₂) : slay1 p STK σ₁ = slay1 p STK σ₂ := by
  obtain ⟨e0, e1, e2, e3, -, e5, -⟩ := h
  simp only [slay1, sSk, sMu, sRnd, sScr] at *
  rw [e0, e1, e2, e3, e5]

theorem slay2_pub {p : Params} {STK : Nat} {σ₁ σ₂ : State} (h : sPub p σ₁ σ₂) : slay2 p STK σ₁ = slay2 p STK σ₂ := by
  obtain ⟨e0, e1, e2, -, e4, e5, -⟩ := h
  simp only [slay2, sSk, sMu, sSig, sScr] at *
  rw [e0, e1, e2, e4, e5]

theorem saveR_slay1 (p : Params) (STK : Nat) (σ : State) : saveR (sScr σ) = (slay1 p STK σ).R 0 840 72 := rfl
theorem saveR_slay2 (p : Params) (STK : Nat) (σ : State) : saveR (sScr σ) = (slay2 p STK σ).R 0 840 72 := rfl

/-! ## What holds throughout -/

/-- What holds until the hash of `ρ″`, from the entry state `σ`. -/
structure SC1 (p : Params) (STK : Nat) (σ s : State) : Prop where
  site : Site (slay1 p STK σ) sWb1 STK s
  rd : s.rd = σ.rd
  wr : s.wr = σ.wr
  sp : s.sp = σ.sp
  pres : ∀ r ∈ preserved, r ∉ savedTop → s.gpr r = σ.gpr r
  sav : TopSaved s.mem (sScr σ) σ
  sig : s.mem.readW (sScr σ + BitVec.ofNat 64 oSIG) 64 = sSig σ
  sk : bytesAt s.mem ((slay1 p STK σ).A 2 0) p.skLen = skOf p σ
  mu : bytesAt s.mem ((slay1 p STK σ).A 3 0) 64 = muOf σ
  rnd : bytesAt s.mem ((slay1 p STK σ).A 4 0) 32 = rndOf σ
  pre : SPre p STK σ
  rows : bytesAt s.mem (sRows σ) (sRLen σ) = bytesAt σ.mem (sRows σ) (sRLen σ)

/-- What holds from the hash of `ρ″` on, from the entry state `σ`. -/
structure SC2 (p : Params) (STK : Nat) (σ s : State) : Prop where
  site : Site (slay2 p STK σ) sWb2 STK s
  rd : s.rd = σ.rd
  wr : s.wr = σ.wr
  sp : s.sp = σ.sp
  pres : ∀ r ∈ preserved, r ∉ savedTop → s.gpr r = σ.gpr r
  sav : TopSaved s.mem (sScr σ) σ
  sk : bytesAt s.mem ((slay2 p STK σ).A 2 0) p.skLen = skOf p σ
  mu : bytesAt s.mem ((slay2 p STK σ).A 3 0) 64 = muOf σ
  pre : SPre p STK σ
  rows : bytesAt s.mem (sRows σ) (sRLen σ) = bytesAt σ.mem (sRows σ) (sRLen σ)

theorem SC1.r15 {p : Params} {STK : Nat} {σ s : State} (h : SC1 p STK σ s) : s.gpr .r15 = σ.gpr .r15 :=
  h.pres .r15 (by decide) (by decide)
theorem SC1.r14 {p : Params} {STK : Nat} {σ s : State} (h : SC1 p STK σ s) : s.gpr .r14 = sRows σ :=
  h.pres .r14 (by decide) (by decide)
theorem SC2.r15 {p : Params} {STK : Nat} {σ s : State} (h : SC2 p STK σ s) : s.gpr .r15 = σ.gpr .r15 :=
  h.pres .r15 (by decide) (by decide)
theorem SC2.r14 {p : Params} {STK : Nat} {σ s : State} (h : SC2 p STK σ s) : s.gpr .r14 = sRows σ :=
  h.pres .r14 (by decide) (by decide)

/-- A part that writes the regions `W` before the hash of `ρ″` keeps `SC1`. -/
def sc1Chk (p : Params) (STK : Nat) (W : List (Nat × Nat × Nat)) : Bool :=
  sepAll [scrLen p, STK, p.skLen, 64, 32] (0, 840, 72) W && W.all (fun w => w.1 == 0 || w.1 == 1) &&
    sepAll [scrLen p, STK, p.skLen, 64, 32] (0, 912, 8) W &&
    sepAll [scrLen p, STK, p.skLen, 64, 32] (2, 0, p.skLen) W &&
    sepAll [scrLen p, STK, p.skLen, 64, 32] (3, 0, 64) W &&
    sepAll [scrLen p, STK, p.skLen, 64, 32] (4, 0, 32) W

/-- A part that writes the regions `W` after the hash of `ρ″` keeps `SC2`. -/
def sc2Chk (p : Params) (STK : Nat) (W : List (Nat × Nat × Nat)) : Bool :=
  sepAll [scrLen p, STK, p.skLen, 64, p.sigLen] (0, 840, 72) W &&
    W.all (fun w => w.1 == 0 || w.1 == 1 || w.1 == 4) &&
    sepAll [scrLen p, STK, p.skLen, 64, p.sigLen] (2, 0, p.skLen) W &&
    sepAll [scrLen p, STK, p.skLen, 64, p.sigLen] (3, 0, 64) W

/-- Bytes of a buffer only read, kept by a part that writes only buffers of `Wb`. -/
theorem bytes_keepR {L : Lay} {Wb : List Nat} (hL : OkW L Wb) {W : List (Nat × Nat × Nat)} {m m' : Mem}
    (hf : Frame (L.RL W) m m') {i o l : Nat} (h : sepAll L.sizes (i, o, l) W = true) (hw : ∀ w ∈ W, w.1 ∈ Wb)
    (hl : l ≤ 2 ^ 64) : bytesAt m' (L.A i o) l = bytesAt m (L.A i o) l :=
  Proof.MlKem.bytesAt_frame hf (fun r hr => by
    obtain ⟨w, hw', rfl⟩ := List.mem_map.mp hr
    exact disjW hL (List.all_eq_true.mp h w hw') (.inr (hw w hw'))) hl

/-- The bounds of a region apart from another. -/
theorem sepAll_bound {sz : List Nat} {a : Nat × Nat × Nat} {W : List (Nat × Nat × Nat)} (h : sepAll sz a W = true)
    {w : Nat × Nat × Nat} (hw : w ∈ W) : w.2.1 + w.2.2 ≤ sz.getD w.1 0 := by
  have := List.all_eq_true.mp h w hw
  simp only [sepB, Bool.and_eq_true, decide_eq_true_eq] at this
  exact this.1.2

/-- The rows, apart from the buffers that a part writes, are kept by it. -/
theorem rows_keep {L : Lay} {W : List (Nat × Nat × Nat)} {m m' : Mem} (hf : Frame (L.RL W) m m') {X : Region}
    (hl : X.len ≤ 2 ^ 64)
    (h : ∀ w ∈ W, w.2.1 + w.2.2 ≤ L.size w.1 ∧ (⟨L.ptr w.1, L.size w.1⟩ : Region).Disjoint X) :
    bytesAt m' X.base X.len = bytesAt m X.base X.len :=
  Proof.MlKem.bytesAt_frame hf (fun r hr => by
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hr
    exact ((h w hw).2.sub_left (Lay.R_sub (h w hw).1)).symm) hl

theorem sfit1 {p : Params} {STK : Nat} {σ : State} (hL : OkW (slay1 p STK σ) sWb1) (i : Nat) (hi : i < 5) :
    (slay1 p STK σ).size i ≤ 2 ^ 64 := by
  have := hL.fit i (by simp only [slay1, List.length_cons, List.length_nil]; omega_arith)
  omega_arith

theorem sfit2 {p : Params} {STK : Nat} {σ : State} (hL : OkW (slay2 p STK σ) sWb2) (i : Nat) (hi : i < 5) :
    (slay2 p STK σ).size i ≤ 2 ^ 64 := by
  have := hL.fit i (by simp only [slay2, List.length_cons, List.length_nil]; omega_arith)
  omega_arith

theorem SC1.keep {p : Params} {STK : Nat} {σ s s' : State} (h : SC1 p STK σ s) {W : List (Nat × Nat × Nat)}
    (hk : Kept ((slay1 p STK σ).RL W) s s') (hc : sc1Chk p STK W = true) : SC1 p STK σ s' := by
  simp only [sc1Chk, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨h0, hw⟩, h1⟩, h2⟩, h3⟩, h4⟩ := hc
  have hL := h.site.ok
  have hw' : ∀ w ∈ W, w.1 ∈ sWb1 := fun w hw'' => by
    have := List.all_eq_true.mp hw w hw''
    simp only [Bool.or_eq_true, beq_iff_eq] at this
    simp only [sWb1, List.mem_cons, List.not_mem_nil, or_false]; exact this
  have hd : ∀ r ∈ (slay1 p STK σ).RL W, ((slay1 p STK σ).R 0 840 72).Disjoint r :=
    fun r hr => by
      obtain ⟨w, hw'', rfl⟩ := List.mem_map.mp hr
      exact disjW hL (List.all_eq_true.mp h0 w hw'') (.inl (by decide))
  have hd8 : ∀ r ∈ (slay1 p STK σ).RL W, ((slay1 p STK σ).R 0 912 8).Disjoint r :=
    fun r hr => by
      obtain ⟨w, hw'', rfl⟩ := List.mem_map.mp hr
      exact disjW hL (List.all_eq_true.mp h1 w hw'') (.inl (by decide))
  refine ⟨h.site.kept hk, hk.rd.trans h.rd, hk.wr.trans h.wr, hk.sp.trans h.sp,
    fun r hr hs => (hk.cs r hr).trans (h.pres r hr hs), h.sav.keep hk.frame (by rw [saveR_slay1 p STK σ]; exact hd),
    ?_, ?_, ?_, ?_, h.pre, ?_⟩
  · rw [hk.frame.readW (r := (slay1 p STK σ).R 0 912 8) (Region.contains_self _ _) hd8 (by decide)]
    exact h.sig
  · rw [bytes_keepR hL hk.frame h2 hw' (sfit1 hL 2 (by decide))]; exact h.sk
  · rw [bytes_keepR hL hk.frame h3 hw' (by decide)]; exact h.mu
  · rw [bytes_keepR hL hk.frame h4 hw' (by decide)]; exact h.rnd
  · refine (rows_keep (X := reg (sRows σ) (sRLen σ)) hk.frame (by have := h.pre.f_x; show sRLen σ ≤ 2 ^ 64; omega_arith)
      fun w hw => ⟨sepAll_bound h0 hw, ?_⟩).trans h.rows
    have e := hw' w hw
    simp only [sWb1, List.mem_cons, List.not_mem_nil, or_false] at e
    rcases e with e | e <;> rw [e]
    · exact h.pre.d_cx
    · exact h.pre.b_x

theorem SC2.keep {p : Params} {STK : Nat} {σ s s' : State} (h : SC2 p STK σ s) {W : List (Nat × Nat × Nat)}
    (hk : Kept ((slay2 p STK σ).RL W) s s') (hc : sc2Chk p STK W = true) : SC2 p STK σ s' := by
  simp only [sc2Chk, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨h0, hw⟩, h2⟩, h3⟩ := hc
  have hL := h.site.ok
  have hw' : ∀ w ∈ W, w.1 ∈ sWb2 := fun w hw'' => by
    have := List.all_eq_true.mp hw w hw''
    simp only [Bool.or_eq_true, beq_iff_eq] at this
    simp only [sWb2, List.mem_cons, List.not_mem_nil, or_false]; omega_arith
  have hd : ∀ r ∈ (slay2 p STK σ).RL W, ((slay2 p STK σ).R 0 840 72).Disjoint r :=
    fun r hr => by
      obtain ⟨w, hw'', rfl⟩ := List.mem_map.mp hr
      exact disjW hL (List.all_eq_true.mp h0 w hw'') (.inl (by decide))
  refine ⟨h.site.kept hk, hk.rd.trans h.rd, hk.wr.trans h.wr, hk.sp.trans h.sp,
    fun r hr hs => (hk.cs r hr).trans (h.pres r hr hs), h.sav.keep hk.frame (by rw [saveR_slay2 p STK σ]; exact hd),
    ?_, ?_, h.pre, ?_⟩
  · rw [bytes_keepR hL hk.frame h2 hw' (sfit2 hL 2 (by decide))]; exact h.sk
  · rw [bytes_keepR hL hk.frame h3 hw' (by decide)]; exact h.mu
  · refine (rows_keep (X := reg (sRows σ) (sRLen σ)) hk.frame (by have := h.pre.f_x; show sRLen σ ≤ 2 ^ 64; omega_arith)
      fun w hw => ⟨sepAll_bound h0 hw, ?_⟩).trans h.rows
    have e := hw' w hw
    simp only [sWb2, List.mem_cons, List.not_mem_nil, or_false] at e
    rcases e with e | e | e <;> rw [e]
    · exact h.pre.d_cx
    · exact h.pre.b_x
    · exact h.pre.d_gx

theorem inputs_eq (p : Params) (STK : Nat) (σ : State) :
    bytesAt σ.mem ((slay1 p STK σ).A 2 0) p.skLen = skOf p σ ∧ bytesAt σ.mem ((slay1 p STK σ).A 3 0) 64 = muOf σ ∧
      bytesAt σ.mem ((slay1 p STK σ).A 4 0) 32 = rndOf σ := by
  simp only [Lay.A, BitVec.add_zero]; exact ⟨rfl, rfl, rfl⟩

/-! ## The prologue -/

theorem spro_ok {p : Params} (hF : SFacts p) {STK : Nat} (hSTK : 48 ≤ STK) {σ : State} (hp : SPre p STK σ) :
    WP isa (.block pro) σ fun s => SC1 p STK σ s ∧ s.gpr .r24 = 1 := by
  have hL := slay1_ok hp
  have fc := hp.f_c
  obtain ⟨hs1, hs2, -⟩ := hF.scr
  have w0 : (slay1 p STK σ).buf 0 ∈ σ.wr := by
    rw [show (slay1 p STK σ).buf 0 = reg (sScr σ) (scrLen p) from rfl, hp.wr]
    exact List.mem_cons_of_mem _ (List.mem_singleton_self _)
  have wS : ∀ {o n : Nat}, o + n ≤ 32768 → InRegions σ.wr (sScr σ + BitVec.ofNat 64 o) n := fun {o n} h =>
    Lay.covers (L := slay1 p STK σ) (o := o) (l := n) w0 (by rw [slay1_size0]; omega_arith) _ _
      ⟨_, List.mem_singleton_self _, Region.contains_self _ _⟩
  rw [pro, WP.block_append_iff]
  refine WP.mono (topSave_ok (.inr rfl) rfl fun o _ h₂ => wS (by omega_arith))
    fun s₁ ⟨sav, fr, g₁, lr₁, rd₁, wr₁, sp₁⟩ => ?_
  have g3 : s₁.gpr .r3 = sSk σ := g₁ _ (by decide)
  have g4 : s₁.gpr .r4 = sMu σ := g₁ _ (by decide)
  have g5 : s₁.gpr .r5 = sRnd σ := g₁ _ (by decide)
  have g6 : s₁.gpr .r6 = sSig σ := g₁ _ (by decide)
  have g7 : s₁.gpr .r7 = sScr σ := g₁ _ (by decide)
  have i912 : InRegions s₁.wr (sScr σ + BitVec.ofNat 64 oSIG) 8 := by rw [wr₁]; exact wS (by decide)
  have o912 : oSIG % 8 = 0 ∧ oSIG < 32768 := by decide
  have hmv : WP isa (.block [mov .r30 .r3, mov .r29 .r4, mov .r28 .r5, mov .r31 .r7, .store .d .r6 .r31 oSIG,
      .li .r24 1]) s₁ fun s =>
      s.gpr .r30 = sSk σ ∧ s.gpr .r29 = sMu σ ∧ s.gpr .r28 = sRnd σ ∧ s.gpr .r31 = sScr σ ∧
      s.gpr .r24 = 1 ∧ (∀ r ∈ preserved, r ∉ savedTop → s.gpr r = s₁.gpr r) ∧
      s.mem = s₁.mem.writeW (sScr σ + BitVec.ofNat 64 oSIG) (sSig σ) ∧ s.rd = s₁.rd ∧ s.wr = s₁.wr ∧
      s.sp = s₁.sp := by
    prun [g3, g4, g5, g6, g7, i912, o912, exec_std]
    and_intros
    all_goals first
      | exact trivial
      | rfl
      | (intro r hr hs
         simp only [savedTop, List.mem_cons, List.not_mem_nil, or_false, not_or] at hs
         obtain ⟨a24, a25, a26, a27, a28, a29, a30, a31⟩ := hs
         simp only [RegUpd.gpr_write, a24, a28, a29, a30, a31, ite_false])
  refine WP.mono hmv fun s ⟨g30, g29, g28, g31, g24, cs, m, rd, wr, sp⟩ => ?_
  have fr8 : Frame [(slay1 p STK σ).R 0 912 8] s₁.mem s.mem := by
    rw [m]
    exact (show Frame [(slay1 p STK σ).R 0 912 8] s₁.mem s₁.mem from fun _ _ => rfl).writeW
      (List.mem_singleton_self _) _ (Region.contains_self _ _)
  have hin : ∀ {i l : Nat}, i = 2 ∨ i = 3 ∨ i = 4 → l = (slay1 p STK σ).size i →
      bytesAt s.mem ((slay1 p STK σ).A i 0) l = bytesAt σ.mem ((slay1 p STK σ).A i 0) l := fun {i l} hi hl => by
    have hl' : l ≤ 2 ^ 64 := by rw [hl]; exact sfit1 hL i (by omega_arith)
    rw [Proof.MlKem.bytesAt_frame fr8 (fun r hr => ?_) hl', Proof.MlKem.bytesAt_frame fr (fun r hr => ?_) hl']
    · rw [List.mem_singleton] at hr; subst hr
      rw [saveR_slay1 p STK σ]
      refine disjW' (i := i) (o := 0) (l := l) (j := 0) (o' := 840) (l' := 72) hL ?_ (.inr (.inl (by decide)))
      subst hl
      rcases hi with rfl | rfl | rfl <;> ssep hF [slay1, Lay.size]
    · rw [List.mem_singleton] at hr; subst hr
      refine disjW' (i := i) (o := 0) (l := l) (j := 0) (o' := 912) (l' := 8) hL ?_ (.inr (.inl (by decide)))
      subst hl
      rcases hi with rfl | rfl | rfl <;> ssep hF [slay1, Lay.size]
  obtain ⟨ek, em, er⟩ := inputs_eq p STK σ
  refine ⟨⟨⟨hL, rfl, by decide, by decide, by rw [slay1_size0]; omega_arith, rfl, by rw [sp, sp₁]; rfl, hSTK,
    by rw [sp, sp₁]; exact hp.stk, g31, g30, g29, g28, fun i hi hi1 => ?_, fun i hi hi1 => ?_,
    fun i hi hi1 => ?_⟩, rd.trans rd₁, wr.trans wr₁, sp.trans sp₁,
    fun r hr hs => (cs r hr hs).trans (g₁ r (by rintro rfl; simp [preserved] at hr)),
    sav.keep fr8 (fun r hr => by
      rw [List.mem_singleton] at hr; subst hr
      exact disjW' (i := 0) (o := 840) (l := 72) (j := 0) (o' := 912) (l' := 8) hL (by ssep hF [slay1, Lay.size])
        (.inl (by decide))), ?_, ?_, ?_, ?_, hp, ?_⟩, g24⟩
  · show _ ∈ s.wr
    rw [wr, wr₁, hp.wr]
    simp only [sWb1, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · simp [Lay.buf, slay1]
    · exact absurd rfl hi1
  · show _ ∈ s.rd ++ s.wr
    rw [rd, rd₁, wr, wr₁, hp.rd, hp.wr]
    rcases (by omega_arith : i = 0 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl <;> simp [Lay.buf, slay1]
  · rw [sp, sp₁]
    rcases (by omega_arith : i = 0 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl
    exacts [hp.l_c, hp.l_k, hp.l_m, hp.l_r]
  · rw [m]; exact Mem.readW_writeW_self64 _ _ _
  · rw [hin (i := 2) (l := p.skLen) (.inl rfl) rfl]; exact ek
  · rw [hin (i := 3) (l := 64) (.inr (.inl rfl)) rfl]; exact em
  · rw [hin (i := 4) (l := 32) (.inr (.inr rfl)) rfl]; exact er
  · have hx : (sRLen σ) ≤ 2 ^ 64 := by have := hp.f_x; omega_arith
    have hsub : ∀ {o l : Nat}, o + l ≤ scrLen p →
        (Region.Disjoint (reg (sRows σ) (sRLen σ)) ((slay1 p STK σ).R 0 o l)) := fun h =>
      (hp.d_cx.sub_left (Lay.R_sub (L := slay1 p STK σ) (i := 0) h)).symm
    rw [Proof.MlKem.bytesAt_frame fr8 (fun r hr => ?_) hx, Proof.MlKem.bytesAt_frame fr (fun r hr => ?_) hx]
    · rw [List.mem_singleton] at hr; subst hr; rw [saveR_slay1 p STK σ]; exact hsub (by omega_arith)
    · rw [List.mem_singleton] at hr; subst hr; exact hsub (by omega_arith)

theorem spro_piece {p : Params} (hF : SFacts p) {STK : Nat} (hSTK : 48 ≤ STK) :
    SPiece p STK (fun σ s => s = σ) (fun σ s => SC1 p STK σ s ∧ s.gpr .r24 = 1) (.block pro) :=
  ⟨fun σ s hp hs => by subst hs; exact spro_ok hF hSTK hp,
    Sample.taint_block [.r3, .r4, .r5, .r6, .r7] (fun x y ⟨σ₁, σ₂, _, _, pub, h₁, h₂⟩ => by
      subst h₁ h₂; exact pub.1)
      (fun x y ⟨σ₁, σ₂, _, _, pub, h₁, h₂⟩ r hr => by
      subst h₁ h₂
      obtain ⟨-, e3, e4, e5, e6, e7, -⟩ := pub
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      exacts [e3, e4, e5, e6, e7]) (by taint_decide)⟩

end VG.Proof.MlDsa.PPC64LE.Sign

end

end

/-! ### `MlDsa.PPC64LE.KeyGen.CallS`, which only this module used -/

section

/-! ### `MlDsa.PPC64LE.KeyGen.ContractsS`, which only this module used -/

section

/-!
# ML-DSA on PPC64LE: the contracts of the primitives only signing calls, evaluated

As `Contracts.lean`, for `vg_mldsa_expand_mask_poly`, `vg_mldsa_high_bits`,
`vg_mldsa_low_bits`, `vg_mldsa_make_hint` and `vg_mldsa_hint_bit_pack`. A
`usize` argument is its whole register, and a `u32` argument or result the
low word of its register.
-/

@[expose] public section

namespace VG.Proof.MlDsa.PPC64LE.KeyGen

open VG VG.PPC64LE
open VG.Spec.MlDsa
open VG.Spec.Sha3 (bytesAt)

/-! ## `vg_mldsa_expand_mask_poly` -/

section
variable {stk : Nat} {x y : State} {sd a w : Addr} {g1 : BitVec 32}

theorem em_pre (g3 : x.gpr .r3 = sd) (g4 : (x.gpr .r4).setWidth 32 = g1) (g5 : x.gpr .r5 = a) (g6 : x.gpr .r6 = w)
    (hrd : x.rd = [reg sd 66]) (hwr : x.wr = [reg a 1024, reg w 2048]) (hsp : stk ≤ x.sp.toNat)
    (d1 : (reg sd 66).Disjoint (reg a 1024)) (d2 : (reg sd 66).Disjoint (reg w 2048))
    (d3 : (reg a 1024).Disjoint (reg w 2048))
    (k1 : (below x.sp stk).Disjoint (reg sd 66)) (k2 : (below x.sp stk).Disjoint (reg a 1024))
    (k3 : (below x.sp stk).Disjoint (reg w 2048))
    (lk1 : (⟨x.sp + 16, 8⟩ : Region).Disjoint (reg sd 66))
    (lk2 : (⟨x.sp + 16, 8⟩ : Region).Disjoint (reg a 1024))
    (lk3 : (⟨x.sp + 16, 8⟩ : Region).Disjoint (reg w 2048)) (f1 : sd.toNat + 66 ≤ 2 ^ 64) (f2 : a.toNat + 1024 ≤ 2 ^ 64)
    (f3 : w.toNat + 2048 ≤ 2 ^ 64) (hg : g1.toNat = 2 ^ 17 ∨ g1.toNat = 2 ^ 19) :
    (expandMaskContract PPC64LE.abi stk).pre x := by
  sig_pre [expandMaskContract, expandMaskSig, PPC64LE.abi, PPC64LE.argRegs]
  simp only [g3, g4, g5, g6]
  and_intros
  -- Only the reserved stack depends on `stk`: split on it in those goals alone.
  all_goals first
    | with_reducible assumption
    | (rcases stk with _ | n <;> simp only [Sig.conj, List.map_cons, List.map_nil, List.flatten_cons,
        List.flatten_nil, List.append_nil] <;> and_intros <;> first
        | with_reducible assumption | omega | skip)
    | omega
    | skip
  all_goals assumption

theorem em_post (hp : (expandMaskContract PPC64LE.abi stk).post x y) :
    PolyIs y.mem (x.gpr .r5) (toRq (bitUnpack (H (bytesAt x.mem (x.gpr .r3) 66)
      (32 * (1 + bitlen (((x.gpr .r4).setWidth 32).toNat - 1)))) (((x.gpr .r4).setWidth 32).toNat - 1)
      ((x.gpr .r4).setWidth 32).toNat)) := by
  sig_post [expandMaskContract, expandMaskSig, PPC64LE.abi, PPC64LE.argRegs] at hp
  exact hp

theorem em_pub (hsp : x.sp = y.sp) (h3 : x.gpr .r3 = y.gpr .r3) (h4 : x.gpr .r4 = y.gpr .r4)
    (h5 : x.gpr .r5 = y.gpr .r5) (h6 : x.gpr .r6 = y.gpr .r6) : (expandMaskContract PPC64LE.abi stk).pub x y := by
  sig_pub [expandMaskContract, expandMaskSig, PPC64LE.abi, PPC64LE.argRegs]
  exact ⟨hsp, h3, congrArg _ h4, h5, h6⟩

end

/-! ## `vg_mldsa_high_bits`, `vg_mldsa_low_bits` -/

section
variable {stk : Nat} {x y : State} {r o : Addr} {g2 : BitVec 32}

theorem hb_pre (g3 : x.gpr .r3 = r) (g4 : (x.gpr .r4).setWidth 32 = g2) (g5 : x.gpr .r5 = o)
    (hrd : x.rd = [reg r 1024]) (hwr : x.wr = [reg o 1024]) (hsp : stk ≤ x.sp.toNat)
    (d1 : (reg r 1024).Disjoint (reg o 1024))
    (k1 : (below x.sp stk).Disjoint (reg r 1024)) (k2 : (below x.sp stk).Disjoint (reg o 1024))
    (lk1 : (⟨x.sp + 16, 8⟩ : Region).Disjoint (reg r 1024))
    (lk2 : (⟨x.sp + 16, 8⟩ : Region).Disjoint (reg o 1024))
    (f1 : r.toNat + 1024 ≤ 2 ^ 64) (f2 : o.toNat + 1024 ≤ 2 ^ 64) (hg : g2.toNat ∈ gamma2s) (hr : Reduced x.mem r) :
    (highBitsContract PPC64LE.abi stk).pre x := by
  sig_pre [highBitsContract, bitsSig, PPC64LE.abi, PPC64LE.argRegs]
  simp only [g3, g4, g5]
  and_intros
  -- Only the reserved stack depends on `stk`: split on it in those goals alone.
  all_goals first
    | with_reducible assumption
    | (rcases stk with _ | n <;> simp only [Sig.conj, List.map_cons, List.map_nil, List.flatten_cons,
        List.flatten_nil, List.append_nil] <;> and_intros <;> first
        | with_reducible assumption | omega | skip)
    | omega
    | skip
  all_goals assumption

theorem hb_post (hp : (highBitsContract PPC64LE.abi stk).post x y) :
    NatPolyIs y.mem (x.gpr .r5)
      ((polyAt x.mem (x.gpr .r3)).map fun c => (highBits ((x.gpr .r4).setWidth 32).toNat c).toNat) := by
  sig_post [highBitsContract, bitsSig, PPC64LE.abi, PPC64LE.argRegs] at hp
  exact hp

theorem hb_pub (hsp : x.sp = y.sp) (h3 : x.gpr .r3 = y.gpr .r3) (h4 : x.gpr .r4 = y.gpr .r4)
    (h5 : x.gpr .r5 = y.gpr .r5) : (highBitsContract PPC64LE.abi stk).pub x y := by
  sig_pub [highBitsContract, bitsSig, PPC64LE.abi, PPC64LE.argRegs]
  exact ⟨hsp, h3, congrArg _ h4, h5⟩

theorem lb_pre (g3 : x.gpr .r3 = r) (g4 : (x.gpr .r4).setWidth 32 = g2) (g5 : x.gpr .r5 = o)
    (hrd : x.rd = [reg r 1024]) (hwr : x.wr = [reg o 1024]) (hsp : stk ≤ x.sp.toNat)
    (d1 : (reg r 1024).Disjoint (reg o 1024))
    (k1 : (below x.sp stk).Disjoint (reg r 1024)) (k2 : (below x.sp stk).Disjoint (reg o 1024))
    (lk1 : (⟨x.sp + 16, 8⟩ : Region).Disjoint (reg r 1024))
    (lk2 : (⟨x.sp + 16, 8⟩ : Region).Disjoint (reg o 1024))
    (f1 : r.toNat + 1024 ≤ 2 ^ 64) (f2 : o.toNat + 1024 ≤ 2 ^ 64) (hg : g2.toNat ∈ gamma2s) (hr : Reduced x.mem r) :
    (lowBitsContract PPC64LE.abi stk).pre x := by
  sig_pre [lowBitsContract, bitsSig, PPC64LE.abi, PPC64LE.argRegs]
  simp only [g3, g4, g5]
  and_intros
  -- Only the reserved stack depends on `stk`: split on it in those goals alone.
  all_goals first
    | with_reducible assumption
    | (rcases stk with _ | n <;> simp only [Sig.conj, List.map_cons, List.map_nil, List.flatten_cons,
        List.flatten_nil, List.append_nil] <;> and_intros <;> first
        | with_reducible assumption | omega | skip)
    | omega
    | skip
  all_goals assumption

theorem lb_post (hp : (lowBitsContract PPC64LE.abi stk).post x y) :
    PolyIs y.mem (x.gpr .r5)
      ((polyAt x.mem (x.gpr .r3)).map fun c => ofInt (lowBits ((x.gpr .r4).setWidth 32).toNat c)) := by
  sig_post [lowBitsContract, bitsSig, PPC64LE.abi, PPC64LE.argRegs] at hp
  exact hp

theorem lb_pub (hsp : x.sp = y.sp) (h3 : x.gpr .r3 = y.gpr .r3) (h4 : x.gpr .r4 = y.gpr .r4)
    (h5 : x.gpr .r5 = y.gpr .r5) : (lowBitsContract PPC64LE.abi stk).pub x y := by
  sig_pub [lowBitsContract, bitsSig, PPC64LE.abi, PPC64LE.argRegs]
  exact ⟨hsp, h3, congrArg _ h4, h5⟩

end

/-! ## `vg_mldsa_make_hint` -/

section
variable {stk : Nat} {x y : State} {z r h : Addr} {g2 : BitVec 32}

theorem mh_pre (g3 : x.gpr .r3 = z) (g4 : x.gpr .r4 = r) (gg : (x.gpr .r5).setWidth 32 = g2) (g6 : x.gpr .r6 = h)
    (hrd : x.rd = [reg z 1024, reg r 1024]) (hwr : x.wr = [reg h 1024]) (hsp : stk ≤ x.sp.toNat)
    (d1 : (reg z 1024).Disjoint (reg h 1024)) (d2 : (reg r 1024).Disjoint (reg h 1024))
    (k1 : (below x.sp stk).Disjoint (reg z 1024)) (k2 : (below x.sp stk).Disjoint (reg r 1024))
    (k3 : (below x.sp stk).Disjoint (reg h 1024))
    (lk1 : (⟨x.sp + 16, 8⟩ : Region).Disjoint (reg z 1024))
    (lk2 : (⟨x.sp + 16, 8⟩ : Region).Disjoint (reg r 1024))
    (lk3 : (⟨x.sp + 16, 8⟩ : Region).Disjoint (reg h 1024)) (f1 : z.toNat + 1024 ≤ 2 ^ 64) (f2 : r.toNat + 1024 ≤ 2 ^ 64)
    (f3 : h.toNat + 1024 ≤ 2 ^ 64) (hg : g2.toNat ∈ gamma2s) (hz : Reduced x.mem z) (hr : Reduced x.mem r) :
    (makeHintContract PPC64LE.abi stk).pre x := by
  sig_pre [makeHintContract, makeHintSig, PPC64LE.abi, PPC64LE.argRegs]
  simp only [g3, g4, gg, g6]
  and_intros
  -- Only the reserved stack depends on `stk`: split on it in those goals alone.
  all_goals first
    | with_reducible assumption
    | (rcases stk with _ | n <;> simp only [Sig.conj, List.map_cons, List.map_nil, List.flatten_cons,
        List.flatten_nil, List.append_nil] <;> and_intros <;> first
        | with_reducible assumption | omega | skip)
    | omega
    | skip
  all_goals assumption

theorem mh_post (hp : (makeHintContract PPC64LE.abi stk).post x y) :
    HintIs y.mem (x.gpr .r6) 1 [Vector.zipWith (makeHint ((x.gpr .r5).setWidth 32).toNat) (polyAt x.mem (x.gpr .r3))
      (polyAt x.mem (x.gpr .r4))] ∧
    ((y.gpr .r3).setWidth 32).toNat = hintOnes [Vector.zipWith (makeHint ((x.gpr .r5).setWidth 32).toNat)
      (polyAt x.mem (x.gpr .r3)) (polyAt x.mem (x.gpr .r4))] := by
  sig_post [makeHintContract, makeHintSig, PPC64LE.abi, PPC64LE.argRegs] at hp
  exact hp

theorem mh_pub (hsp : x.sp = y.sp) (h3 : x.gpr .r3 = y.gpr .r3) (h4 : x.gpr .r4 = y.gpr .r4)
    (h5 : x.gpr .r5 = y.gpr .r5) (h6 : x.gpr .r6 = y.gpr .r6) : (makeHintContract PPC64LE.abi stk).pub x y := by
  sig_pub [makeHintContract, makeHintSig, PPC64LE.abi, PPC64LE.argRegs]
  exact ⟨hsp, h3, h4, congrArg _ h5, h6⟩

end

/-! ## `vg_mldsa_hint_bit_pack` -/

section
variable {stk : Nat} {x y : State} {h o hl len : Addr} {om : BitVec 32}

theorem hbp_pre (g3 : x.gpr .r3 = h) (g4 : x.gpr .r4 = hl) (g5 : (x.gpr .r5).setWidth 32 = om) (g6 : x.gpr .r6 = o)
    (g7 : x.gpr .r7 = len)
    (hrd : x.rd = [reg h (hl.toNat * 4)]) (hwr : x.wr = [reg o len.toNat]) (hsp : stk ≤ x.sp.toNat)
    (d1 : (reg h (hl.toNat * 4)).Disjoint (reg o len.toNat))
    (k1 : (below x.sp stk).Disjoint (reg h (hl.toNat * 4))) (k2 : (below x.sp stk).Disjoint (reg o len.toNat))
    (lk1 : (⟨x.sp + 16, 8⟩ : Region).Disjoint (reg h (hl.toNat * 4)))
    (lk2 : (⟨x.sp + 16, 8⟩ : Region).Disjoint (reg o len.toNat))
    (f1 : h.toNat + hl.toNat * 4 ≤ 2 ^ 64) (f2 : o.toNat + len.toNat ≤ 2 ^ 64)
    (hp : (om.toNat, len.toNat - om.toNat) ∈ hintParams) (ho : om.toNat ≤ len.toNat)
    (hh : hl.toNat = 256 * (len.toNat - om.toNat))
    (hc : hintOnes (hintAt x.mem h (len.toNat - om.toNat)) ≤ om.toNat) :
    (hintBitPackContract PPC64LE.abi stk).pre x := by
  sig_pre [hintBitPackContract, hintBitPackSig, PPC64LE.abi, PPC64LE.argRegs]
  simp only [g3, g4, g5, g6, g7]
  and_intros
  -- Only the reserved stack depends on `stk`: split on it in those goals alone.
  all_goals first
    | with_reducible assumption
    | (rcases stk with _ | n <;> simp only [Sig.conj, List.map_cons, List.map_nil, List.flatten_cons,
        List.flatten_nil, List.append_nil] <;> and_intros <;> first
        | with_reducible assumption | omega | skip)
    | omega
    | skip
  all_goals assumption

theorem hbp_post (hp : (hintBitPackContract PPC64LE.abi stk).post x y) :
    bytesAt y.mem (x.gpr .r6) (x.gpr .r7).toNat =
      hintBitPack ((x.gpr .r5).setWidth 32).toNat ((x.gpr .r7).toNat - ((x.gpr .r5).setWidth 32).toNat)
        (hintAt x.mem (x.gpr .r3) ((x.gpr .r7).toNat - ((x.gpr .r5).setWidth 32).toNat)) := by
  sig_post [hintBitPackContract, hintBitPackSig, PPC64LE.abi, PPC64LE.argRegs] at hp
  exact hp

theorem hbp_pub (hsp : x.sp = y.sp) (h3 : x.gpr .r3 = y.gpr .r3) (h4 : x.gpr .r4 = y.gpr .r4)
    (h5 : x.gpr .r5 = y.gpr .r5) (h6 : x.gpr .r6 = y.gpr .r6) (h7 : x.gpr .r7 = y.gpr .r7)
    (hl : (List.range (x.gpr .r4).toNat).map (fun i => (coeffAt x.mem (x.gpr .r3) i).toNat) =
      (List.range (y.gpr .r4).toNat).map (fun i => (coeffAt y.mem (y.gpr .r3) i).toNat)) :
    (hintBitPackContract PPC64LE.abi stk).pub x y := by
  sig_pub [hintBitPackContract, hintBitPackSig, PPC64LE.abi, PPC64LE.argRegs]
  exact ⟨hsp, hl, h3, h4, congrArg _ h5, h6, h7⟩

end

end VG.Proof.MlDsa.PPC64LE.KeyGen

end

end


/-!
# ML-DSA on PPC64LE: calling the primitives only signing uses

As `ip_ok` and `ip_tr` (`Call.lean`), in the buffers of a `Site`:
`vg_mldsa_expand_mask_poly`, `vg_mldsa_high_bits`, `vg_mldsa_low_bits`,
`vg_mldsa_make_hint` and `vg_mldsa_hint_bit_pack`.
-/

@[expose] public section

namespace VG.Proof.MlDsa.PPC64LE.KeyGen

open VG VG.PPC64LE VG.Proof.MlKem.PPC64LE
open VG.Impl.MlDsa.PPC64LE.KeyGen
open VG.Spec.MlDsa
open VG.Spec.Sha3 (bytesAt)

/-! ## `vg_mldsa_expand_mask_poly` -/

section
variable {L : Lay} {Wb : List Nat} {STK S : Nat} {sd a w : Ptr} {g1 : Nat}

abbrev emArgs (sd : Ptr) (g1 : Nat) (a w : Ptr) : List (Reg × Arg) :=
  [(.r3, .ptr sd), (.r4, .imm g1), (.r5, .ptr a), (.r6, .ptr w)]

theorem em_hg (m : RbOk L Wb sd a w) (hg : g1 = 2 ^ 17 ∨ g1 = 2 ^ 19) : glueOk (emArgs sd g1 a w) = true := by
  have : argOk (.imm g1) = true := argOk_imm (by omega_arith)
  simp [glueOk, argReg, m.ps.1, m.pa.1, m.pw.1, this]

theorem emArgs_nodup : ((emArgs sd g1 a w).map Prod.fst).Nodup := by simp only [List.map_cons, List.map_nil]; decide

theorem em_vg {s : State} (hs : Site L Wb STK s) (m : RbOk L Wb sd a w) (hg : g1 = 2 ^ 17 ∨ g1 = 2 ^ 19)
    (rd wr : List Region) :
    (view (glueSt s (emArgs sd g1 a w)) rd wr).gpr .r3 = lpa L sd ∧
    (view (glueSt s (emArgs sd g1 a w)) rd wr).gpr .r4 = BitVec.ofNat 64 g1 ∧
    (view (glueSt s (emArgs sd g1 a w)) rd wr).gpr .r5 = lpa L a ∧
    (view (glueSt s (emArgs sd g1 a w)) rd wr).gpr .r6 = lpa L w :=
  ⟨hs.vG (em_hg m hg) emArgs_nodup (by simp) m.ps.1 (by decide) _ _,
    vI (em_hg m hg) emArgs_nodup (by simp) (by decide) _ _,
    hs.vG (em_hg m hg) emArgs_nodup (by simp) m.pa.1 (by decide) _ _,
    hs.vG (em_hg m hg) emArgs_nodup (by simp) m.pw.1 (by decide) _ _⟩

theorem em_preS {s : State} (hs : Site L Wb STK s) {stk : Nat} (hstk : stk ≤ STK) (m : RbOk L Wb sd a w)
    (hg : g1 = 2 ^ 17 ∨ g1 = 2 ^ 19) :
    (expandMaskContract PPC64LE.abi stk).pre (view (glueSt s (emArgs sd g1 a w)) (rbRd L sd) (rnWr L a w)) := by
  have hsp := view_glue_sp s (emArgs sd g1 a w) (rbRd L sd) (rnWr L a w)
  obtain ⟨g3, g4, g5, g6⟩ := em_vg hs m hg (rbRd L sd) (rnWr L a w)
  have e4 : ((view (glueSt s (emArgs sd g1 a w)) (rbRd L sd) (rnWr L a w)).gpr .r4).setWidth 32 =
      BitVec.ofNat 32 g1 := by
    rw [g4]; exact imm32 (by omega_arith)
  exact em_pre g3 e4 g5 g6 rfl rfl (by rw [hsp]; exact Nat.le_trans hstk hs.spk) (hs.dE m.d1 (.inr m.wa))
    (hs.dE m.d2 (.inr m.ww)) (hs.dE m.d3 (.inl m.wa)) (hs.kE m.ps hstk hsp) (hs.kE m.pa hstk hsp)
    (hs.kE m.pw hstk hsp) (hs.lE m.ps hsp) (hs.lE m.pa hsp) (hs.lE m.pw hsp) (hs.fitE m.ps (by decide)) (hs.fitE m.pa (by decide)) (hs.fitE m.pw (by decide))
    (by rw [imm32_toNat (by omega_arith)]; exact hg)

theorem em_ok {c : Prog isa} (hc : Callee c (fun stk => expandMaskContract PPC64LE.abi stk) S) {s : State}
    (hs : Site L Wb STK s) (hS : S ≤ STK) {name : String} (m : RbOk L Wb sd a w) (hg : g1 = 2 ^ 17 ∨ g1 = 2 ^ 19)
    {Q : State → Prop}
    (hQ : ∀ s', Kept (L.RL [tri a 1024, tri w 2048, (1, 0, STK)]) s s' →
      PolyIs s'.mem (lpa L a) (toRq (bitUnpack (H (bytesAt s.mem (lpa L sd) 66) (32 * (1 + bitlen (g1 - 1))))
        (g1 - 1) g1)) → Q s') :
    WP isa (callAt name c (emArgs sd g1 a w)) s Q := by
  obtain ⟨stk, hstk, hver⟩ := hc.verified
  obtain ⟨c1, c2⟩ := rb_cov hs m
  refine callV hver.1 (hs.depth hc.stack hS) (em_hg m hg) (em_preS hs (Nat.le_trans hstk hS) m hg) c1 c2
    fun s' hk hp => hQ s' (hs.keptW [tri a 1024, tri w 2048] (Nat.le_trans hc.stack hS) hk) ?_
  obtain ⟨g3, g4, g5, -⟩ := em_vg hs m hg (rbRd L sd) (rnWr L a w)
  have := em_post hp
  rwa [State.withRegions_mem, g3, g4, g5, view_glue_mem, imm32 (by omega_arith), imm32_toNat (by omega_arith)] at this

theorem em_tr {c : Prog isa} (hc : Callee c (fun stk => expandMaskContract PPC64LE.abi stk) S) (hS : S ≤ STK)
    {name : String} (m : RbOk L Wb sd a w) (hg : g1 = 2 ^ 17 ∨ g1 = 2 ^ 19) {P : State → State → Prop}
    (hP : ∀ x y, P x y → Site L Wb STK x ∧ Site L Wb STK y ∧ x.sp = y.sp) :
    RelCT isa P (callAt name c (emArgs sd g1 a w)) fun _ _ => True := by
  obtain ⟨stk, hstk, hver⟩ := hc.verified
  refine callV_tr hver.1 hver.2.1 (em_hg m hg) fun x y hxy => ?_
  obtain ⟨hx, hy, hsp⟩ := hP x y hxy
  obtain ⟨gx3, gx4, gx5, gx6⟩ := em_vg hx m hg (rbRd L sd) (rnWr L a w)
  obtain ⟨gy3, gy4, gy5, gy6⟩ := em_vg hy m hg (rbRd L sd) (rnWr L a w)
  exact ⟨rbRd L sd, rnWr L a w, em_preS hx (Nat.le_trans hstk hS) m hg, em_preS hy (Nat.le_trans hstk hS) m hg,
    em_pub (by rw [view_glue_sp, view_glue_sp, hsp]) (by rw [gx3, gy3]) (by rw [gx4, gy4]) (by rw [gx5, gy5])
      (by rw [gx6, gy6]), (rb_cov hx m).1, (rb_cov hx m).2, (rb_cov hy m).1, (rb_cov hy m).2⟩

end

/-! ## `vg_mldsa_high_bits`, `vg_mldsa_low_bits` -/

section
variable {L : Lay} {Wb : List Nat} {STK S : Nat} {r o : Ptr} {g2 : Nat}

abbrev bitsArgs (r : Ptr) (g2 : Nat) (o : Ptr) : List (Reg × Arg) := [(.r3, .ptr r), (.r4, .imm g2), (.r5, .ptr o)]
abbrev bitsRd (L : Lay) (r : Ptr) : List Region := [L.R (ix r.1) r.2 1024]
abbrev bitsWr (L : Lay) (o : Ptr) : List Region := [L.R (ix o.1) o.2 1024]

/-- The facts `vg_mldsa_high_bits` and `vg_mldsa_low_bits` need of their arguments. -/
structure BitsOk (L : Lay) (Wb : List Nat) (r : Ptr) (g2 : Nat) (o : Ptr) : Prop where
  pr : PtrIn L r 1024
  po : PtrIn L o 1024
  wo : ix o.1 ∈ Wb
  d1 : sepB L.sizes (tri r 1024) (tri o 1024) = true
  hg : g2 ∈ gamma2s
  lt : g2 < 2 ^ 31

theorem BitsOk.hg' (m : BitsOk L Wb r g2 o) : glueOk (bitsArgs r g2 o) = true := by
  have h1 : argOk (.imm g2) = true := argOk_imm m.lt
  simp [glueOk, argReg, m.pr.1, m.po.1, h1]

theorem bitsArgs_nodup : ((bitsArgs r g2 o).map Prod.fst).Nodup := by simp only [List.map_cons, List.map_nil]; decide

theorem bits_vg {s : State} (hs : Site L Wb STK s) (m : BitsOk L Wb r g2 o) (rd wr : List Region) :
    (view (glueSt s (bitsArgs r g2 o)) rd wr).gpr .r3 = lpa L r ∧
    (view (glueSt s (bitsArgs r g2 o)) rd wr).gpr .r4 = BitVec.ofNat 64 g2 ∧
    (view (glueSt s (bitsArgs r g2 o)) rd wr).gpr .r5 = lpa L o :=
  ⟨hs.vG m.hg' bitsArgs_nodup (by simp) m.pr.1 (by decide) _ _, vI m.hg' bitsArgs_nodup (by simp) (by decide) _ _,
    hs.vG m.hg' bitsArgs_nodup (by simp) m.po.1 (by decide) _ _⟩

theorem bits_cov {s : State} (hs : Site L Wb STK s) (m : BitsOk L Wb r g2 o) :
    Covers (bitsRd L r ++ bitsWr L o) (s.rd ++ s.wr) ∧ Covers (bitsWr L o) s.wr :=
  ⟨Covers.append_left (Covers.cons (hs.crE m.pr) Covers.nil) (Covers.right (Covers.cons (hs.cwE m.po m.wo) Covers.nil)),
    Covers.cons (hs.cwE m.po m.wo) Covers.nil⟩

theorem hb_preS {s : State} (hs : Site L Wb STK s) {stk : Nat} (hstk : stk ≤ STK) (m : BitsOk L Wb r g2 o)
    (hr : Reduced s.mem (lpa L r)) :
    (highBitsContract PPC64LE.abi stk).pre (view (glueSt s (bitsArgs r g2 o)) (bitsRd L r) (bitsWr L o)) := by
  have hsp := view_glue_sp s (bitsArgs r g2 o) (bitsRd L r) (bitsWr L o)
  obtain ⟨g3, g4, g5⟩ := bits_vg hs m (bitsRd L r) (bitsWr L o)
  have e4 : ((view (glueSt s (bitsArgs r g2 o)) (bitsRd L r) (bitsWr L o)).gpr .r4).setWidth 32 =
      BitVec.ofNat 32 g2 := by
    rw [g4]; exact imm32 (by have := m.lt; omega_arith)
  refine hb_pre g3 e4 g5 rfl rfl (by rw [hsp]; exact Nat.le_trans hstk hs.spk) (hs.dE m.d1 (.inr m.wo))
    (hs.kE m.pr hstk hsp) (hs.kE m.po hstk hsp) (hs.lE m.pr hsp) (hs.lE m.po hsp) (hs.fitE m.pr (by decide)) (hs.fitE m.po (by decide))
    (by rw [imm32_toNat (by have := m.lt; omega_arith)]; exact m.hg) ?_
  rw [view_glue_mem]; exact hr

theorem lb_preS {s : State} (hs : Site L Wb STK s) {stk : Nat} (hstk : stk ≤ STK) (m : BitsOk L Wb r g2 o)
    (hr : Reduced s.mem (lpa L r)) :
    (lowBitsContract PPC64LE.abi stk).pre (view (glueSt s (bitsArgs r g2 o)) (bitsRd L r) (bitsWr L o)) := by
  have hsp := view_glue_sp s (bitsArgs r g2 o) (bitsRd L r) (bitsWr L o)
  obtain ⟨g3, g4, g5⟩ := bits_vg hs m (bitsRd L r) (bitsWr L o)
  have e4 : ((view (glueSt s (bitsArgs r g2 o)) (bitsRd L r) (bitsWr L o)).gpr .r4).setWidth 32 =
      BitVec.ofNat 32 g2 := by
    rw [g4]; exact imm32 (by have := m.lt; omega_arith)
  refine lb_pre g3 e4 g5 rfl rfl (by rw [hsp]; exact Nat.le_trans hstk hs.spk) (hs.dE m.d1 (.inr m.wo))
    (hs.kE m.pr hstk hsp) (hs.kE m.po hstk hsp) (hs.lE m.pr hsp) (hs.lE m.po hsp) (hs.fitE m.pr (by decide)) (hs.fitE m.po (by decide))
    (by rw [imm32_toNat (by have := m.lt; omega_arith)]; exact m.hg) ?_
  rw [view_glue_mem]; exact hr

theorem hb_ok {c : Prog isa} (hc : Callee c (fun stk => highBitsContract PPC64LE.abi stk) S) {s : State}
    (hs : Site L Wb STK s) (hS : S ≤ STK) {name : String} (m : BitsOk L Wb r g2 o)
    (hr : Reduced s.mem (lpa L r)) {Q : State → Prop}
    (hQ : ∀ s', Kept (L.RL [tri o 1024, (1, 0, STK)]) s s' →
      NatPolyIs s'.mem (lpa L o) ((polyAt s.mem (lpa L r)).map fun c => (highBits g2 c).toNat) → Q s') :
    WP isa (callAt name c (bitsArgs r g2 o)) s Q := by
  obtain ⟨stk, hstk, hver⟩ := hc.verified
  obtain ⟨c1, c2⟩ := bits_cov hs m
  refine callV hver.1 (hs.depth hc.stack hS) m.hg' (hb_preS hs (Nat.le_trans hstk hS) m hr) c1 c2
    fun s' hk hp => hQ s' (hs.keptW [tri o 1024] (Nat.le_trans hc.stack hS) hk) ?_
  obtain ⟨g3, g4, g5⟩ := bits_vg hs m (bitsRd L r) (bitsWr L o)
  have := hb_post hp
  rwa [State.withRegions_mem, g3, g4, g5, view_glue_mem, imm32 (by have := m.lt; omega_arith),
    imm32_toNat (by have := m.lt; omega_arith)] at this

theorem lb_ok {c : Prog isa} (hc : Callee c (fun stk => lowBitsContract PPC64LE.abi stk) S) {s : State}
    (hs : Site L Wb STK s) (hS : S ≤ STK) {name : String} (m : BitsOk L Wb r g2 o)
    (hr : Reduced s.mem (lpa L r)) {Q : State → Prop}
    (hQ : ∀ s', Kept (L.RL [tri o 1024, (1, 0, STK)]) s s' →
      PolyIs s'.mem (lpa L o) ((polyAt s.mem (lpa L r)).map fun c => ofInt (lowBits g2 c)) → Q s') :
    WP isa (callAt name c (bitsArgs r g2 o)) s Q := by
  obtain ⟨stk, hstk, hver⟩ := hc.verified
  obtain ⟨c1, c2⟩ := bits_cov hs m
  refine callV hver.1 (hs.depth hc.stack hS) m.hg' (lb_preS hs (Nat.le_trans hstk hS) m hr) c1 c2
    fun s' hk hp => hQ s' (hs.keptW [tri o 1024] (Nat.le_trans hc.stack hS) hk) ?_
  obtain ⟨g3, g4, g5⟩ := bits_vg hs m (bitsRd L r) (bitsWr L o)
  have := lb_post hp
  rwa [State.withRegions_mem, g3, g4, g5, view_glue_mem, imm32 (by have := m.lt; omega_arith),
    imm32_toNat (by have := m.lt; omega_arith)] at this

theorem hb_tr {c : Prog isa} (hc : Callee c (fun stk => highBitsContract PPC64LE.abi stk) S) (hS : S ≤ STK)
    {name : String} (m : BitsOk L Wb r g2 o) {P : State → State → Prop}
    (hP : ∀ x y, P x y → Site L Wb STK x ∧ Site L Wb STK y ∧ x.sp = y.sp ∧ Reduced x.mem (lpa L r) ∧
      Reduced y.mem (lpa L r)) :
    RelCT isa P (callAt name c (bitsArgs r g2 o)) fun _ _ => True := by
  obtain ⟨stk, hstk, hver⟩ := hc.verified
  refine callV_tr hver.1 hver.2.1 m.hg' fun x y hxy => ?_
  obtain ⟨hx, hy, hsp, rx, ry⟩ := hP x y hxy
  obtain ⟨gx3, gx4, gx5⟩ := bits_vg hx m (bitsRd L r) (bitsWr L o)
  obtain ⟨gy3, gy4, gy5⟩ := bits_vg hy m (bitsRd L r) (bitsWr L o)
  exact ⟨bitsRd L r, bitsWr L o, hb_preS hx (Nat.le_trans hstk hS) m rx, hb_preS hy (Nat.le_trans hstk hS) m ry,
    hb_pub (by rw [view_glue_sp, view_glue_sp, hsp]) (by rw [gx3, gy3]) (by rw [gx4, gy4]) (by rw [gx5, gy5]),
    (bits_cov hx m).1, (bits_cov hx m).2, (bits_cov hy m).1, (bits_cov hy m).2⟩

theorem lb_tr {c : Prog isa} (hc : Callee c (fun stk => lowBitsContract PPC64LE.abi stk) S) (hS : S ≤ STK)
    {name : String} (m : BitsOk L Wb r g2 o) {P : State → State → Prop}
    (hP : ∀ x y, P x y → Site L Wb STK x ∧ Site L Wb STK y ∧ x.sp = y.sp ∧ Reduced x.mem (lpa L r) ∧
      Reduced y.mem (lpa L r)) :
    RelCT isa P (callAt name c (bitsArgs r g2 o)) fun _ _ => True := by
  obtain ⟨stk, hstk, hver⟩ := hc.verified
  refine callV_tr hver.1 hver.2.1 m.hg' fun x y hxy => ?_
  obtain ⟨hx, hy, hsp, rx, ry⟩ := hP x y hxy
  obtain ⟨gx3, gx4, gx5⟩ := bits_vg hx m (bitsRd L r) (bitsWr L o)
  obtain ⟨gy3, gy4, gy5⟩ := bits_vg hy m (bitsRd L r) (bitsWr L o)
  exact ⟨bitsRd L r, bitsWr L o, lb_preS hx (Nat.le_trans hstk hS) m rx, lb_preS hy (Nat.le_trans hstk hS) m ry,
    lb_pub (by rw [view_glue_sp, view_glue_sp, hsp]) (by rw [gx3, gy3]) (by rw [gx4, gy4]) (by rw [gx5, gy5]),
    (bits_cov hx m).1, (bits_cov hx m).2, (bits_cov hy m).1, (bits_cov hy m).2⟩

end

/-! ## `vg_mldsa_make_hint` -/

section
variable {L : Lay} {Wb : List Nat} {STK S : Nat} {z r h : Ptr} {g2 : Nat}

abbrev mhArgs (z r : Ptr) (g2 : Nat) (h : Ptr) : List (Reg × Arg) :=
  [(.r3, .ptr z), (.r4, .ptr r), (.r5, .imm g2), (.r6, .ptr h)]

theorem mh_vg {s : State} (hs : Site L Wb STK s) (m : UhOk L Wb z r g2 h) (rd wr : List Region) :
    (view (glueSt s (mhArgs z r g2 h)) rd wr).gpr .r3 = lpa L z ∧
    (view (glueSt s (mhArgs z r g2 h)) rd wr).gpr .r4 = lpa L r ∧
    (view (glueSt s (mhArgs z r g2 h)) rd wr).gpr .r5 = BitVec.ofNat 64 g2 ∧
    (view (glueSt s (mhArgs z r g2 h)) rd wr).gpr .r6 = lpa L h :=
  uh_vg hs m rd wr

theorem mh_preS {s : State} (hs : Site L Wb STK s) {stk : Nat} (hstk : stk ≤ STK) (m : UhOk L Wb z r g2 h)
    (hz : Reduced s.mem (lpa L z)) (hr : Reduced s.mem (lpa L r)) :
    (makeHintContract PPC64LE.abi stk).pre (view (glueSt s (mhArgs z r g2 h)) (uhRd L z r) (uhWr L h)) := by
  have hsp := view_glue_sp s (mhArgs z r g2 h) (uhRd L z r) (uhWr L h)
  obtain ⟨g3, g4, g5, g6⟩ := mh_vg hs m (uhRd L z r) (uhWr L h)
  have e5 : ((view (glueSt s (mhArgs z r g2 h)) (uhRd L z r) (uhWr L h)).gpr .r5).setWidth 32 =
      BitVec.ofNat 32 g2 := by
    rw [g5]; exact imm32 (by have := m.lt; omega_arith)
  refine mh_pre g3 g4 e5 g6 rfl rfl (by rw [hsp]; exact Nat.le_trans hstk hs.spk)
    (hs.dE m.d1 (.inr m.wo)) (hs.dE m.d2 (.inr m.wo)) (hs.kE m.ph hstk hsp) (hs.kE m.pr hstk hsp)
    (hs.kE m.po hstk hsp) (hs.lE m.ph hsp) (hs.lE m.pr hsp) (hs.lE m.po hsp) (hs.fitE m.ph (by decide)) (hs.fitE m.pr (by decide)) (hs.fitE m.po (by decide))
    (by rw [imm32_toNat (by have := m.lt; omega_arith)]; exact m.hg) ?_ ?_
  · rw [view_glue_mem]; exact hz
  · rw [view_glue_mem]; exact hr

theorem mh_ok {c : Prog isa} (hc : Callee c (fun stk => makeHintContract PPC64LE.abi stk) S) {s : State}
    (hs : Site L Wb STK s) (hS : S ≤ STK) {name : String} (m : UhOk L Wb z r g2 h)
    (hz : Reduced s.mem (lpa L z)) (hr : Reduced s.mem (lpa L r)) {Q : State → Prop}
    (hQ : ∀ s', Kept (L.RL [tri h 1024, (1, 0, STK)]) s s' →
      HintIs s'.mem (lpa L h) 1 [Vector.zipWith (makeHint g2) (polyAt s.mem (lpa L z)) (polyAt s.mem (lpa L r))] →
      ((s'.gpr .r3).setWidth 32).toNat =
        hintOnes [Vector.zipWith (makeHint g2) (polyAt s.mem (lpa L z)) (polyAt s.mem (lpa L r))] → Q s') :
    WP isa (callAt name c (mhArgs z r g2 h)) s Q := by
  obtain ⟨stk, hstk, hver⟩ := hc.verified
  obtain ⟨c1, c2⟩ := uh_cov hs m
  refine callV hver.1 (hs.depth hc.stack hS) m.hg' (mh_preS hs (Nat.le_trans hstk hS) m hz hr) c1 c2
    fun s' hk hp => hQ s' (hs.keptW [tri h 1024] (Nat.le_trans hc.stack hS) hk) ?_ ?_
  all_goals
    obtain ⟨g3, g4, g5, g6⟩ := mh_vg hs m (uhRd L z r) (uhWr L h)
    have := mh_post hp
    rw [g3, g4, g5, g6, view_glue_mem, State.withRegions_mem, State.withRegions_gpr, imm32 (by have := m.lt; omega_arith),
      imm32_toNat (by have := m.lt; omega_arith)] at this
  exacts [this.1, this.2]

theorem mh_tr {c : Prog isa} (hc : Callee c (fun stk => makeHintContract PPC64LE.abi stk) S) (hS : S ≤ STK)
    {name : String} (m : UhOk L Wb z r g2 h) {P : State → State → Prop}
    (hP : ∀ x y, P x y → Site L Wb STK x ∧ Site L Wb STK y ∧ x.sp = y.sp ∧ Reduced x.mem (lpa L z) ∧
      Reduced x.mem (lpa L r) ∧ Reduced y.mem (lpa L z) ∧ Reduced y.mem (lpa L r)) :
    RelCT isa P (callAt name c (mhArgs z r g2 h)) fun _ _ => True := by
  obtain ⟨stk, hstk, hver⟩ := hc.verified
  refine callV_tr hver.1 hver.2.1 m.hg' fun x y hxy => ?_
  obtain ⟨hx, hy, hsp, rxz, rxr, ryz, ryr⟩ := hP x y hxy
  obtain ⟨gx3, gx4, gx5, gx6⟩ := mh_vg hx m (uhRd L z r) (uhWr L h)
  obtain ⟨gy3, gy4, gy5, gy6⟩ := mh_vg hy m (uhRd L z r) (uhWr L h)
  exact ⟨uhRd L z r, uhWr L h, mh_preS hx (Nat.le_trans hstk hS) m rxz rxr,
    mh_preS hy (Nat.le_trans hstk hS) m ryz ryr,
    mh_pub (by rw [view_glue_sp, view_glue_sp, hsp]) (by rw [gx3, gy3]) (by rw [gx4, gy4]) (by rw [gx5, gy5])
      (by rw [gx6, gy6]), (uh_cov hx m).1, (uh_cov hx m).2, (uh_cov hy m).1, (uh_cov hy m).2⟩

end

/-! ## `vg_mldsa_hint_bit_pack` -/

section
variable {L : Lay} {Wb : List Nat} {STK S : Nat} {h y : Ptr} {hl om len : Nat}

abbrev hbpArgs (h : Ptr) (hl om : Nat) (y : Ptr) (len : Nat) : List (Reg × Arg) :=
  [(.r3, .ptr h), (.r4, .imm hl), (.r5, .imm om), (.r6, .ptr y), (.r7, .imm len)]
abbrev hbpRd (L : Lay) (h : Ptr) (hl : Nat) : List Region := [L.R (ix h.1) h.2 (hl * 4)]
abbrev hbpWr (L : Lay) (y : Ptr) (len : Nat) : List Region := [L.R (ix y.1) y.2 len]

/-- The facts `vg_mldsa_hint_bit_pack` needs of its arguments. -/
structure HbpOk (L : Lay) (Wb : List Nat) (h : Ptr) (hl om : Nat) (y : Ptr) (len : Nat) : Prop where
  ph : PtrIn L h (hl * 4)
  py : PtrIn L y len
  wy : ix y.1 ∈ Wb
  d1 : sepB L.sizes (tri h (hl * 4)) (tri y len) = true
  hp : (om, len - om) ∈ hintParams
  ho : om ≤ len
  hh : hl = 256 * (len - om)
  lt : 0 < len ∧ len < 2 ^ 31 ∧ om < 2 ^ 31 ∧ 0 < hl * 4 ∧ hl < 2 ^ 31

theorem HbpOk.hg (m : HbpOk L Wb h hl om y len) : glueOk (hbpArgs h hl om y len) = true := by
  obtain ⟨-, l1, l2, -, l4⟩ := m.lt
  have h1 : argOk (.imm hl) = true := argOk_imm l4
  have h2 : argOk (.imm om) = true := argOk_imm l2
  have h3 : argOk (.imm len) = true := argOk_imm l1
  simp [glueOk, argReg, m.ph.1, m.py.1, h1, h2, h3]

theorem hbpArgs_nodup : ((hbpArgs h hl om y len).map Prod.fst).Nodup := by
  simp only [List.map_cons, List.map_nil]; decide

theorem hbp_vg {s : State} (hs : Site L Wb STK s) (m : HbpOk L Wb h hl om y len) (rd wr : List Region) :
    (view (glueSt s (hbpArgs h hl om y len)) rd wr).gpr .r3 = lpa L h ∧
    (view (glueSt s (hbpArgs h hl om y len)) rd wr).gpr .r4 = BitVec.ofNat 64 hl ∧
    (view (glueSt s (hbpArgs h hl om y len)) rd wr).gpr .r5 = BitVec.ofNat 64 om ∧
    (view (glueSt s (hbpArgs h hl om y len)) rd wr).gpr .r6 = lpa L y ∧
    (view (glueSt s (hbpArgs h hl om y len)) rd wr).gpr .r7 = BitVec.ofNat 64 len :=
  ⟨hs.vG m.hg hbpArgs_nodup (by simp) m.ph.1 (by decide) _ _, vI m.hg hbpArgs_nodup (by simp) (by decide) _ _,
    vI m.hg hbpArgs_nodup (by simp) (by decide) _ _, hs.vG m.hg hbpArgs_nodup (by simp) m.py.1 (by decide) _ _,
    vI m.hg hbpArgs_nodup (by simp) (by decide) _ _⟩

theorem hbp_cov {s : State} (hs : Site L Wb STK s) (m : HbpOk L Wb h hl om y len) :
    Covers (hbpRd L h hl ++ hbpWr L y len) (s.rd ++ s.wr) ∧ Covers (hbpWr L y len) s.wr :=
  ⟨Covers.append_left (Covers.cons (hs.crE m.ph) Covers.nil) (Covers.right (Covers.cons (hs.cwE m.py m.wy) Covers.nil)),
    Covers.cons (hs.cwE m.py m.wy) Covers.nil⟩

theorem hbp_preS {s : State} (hs : Site L Wb STK s) {stk : Nat} (hstk : stk ≤ STK) (m : HbpOk L Wb h hl om y len)
    (hc : hintOnes (hintAt s.mem (lpa L h) (len - om)) ≤ om) :
    (hintBitPackContract PPC64LE.abi stk).pre
      (view (glueSt s (hbpArgs h hl om y len)) (hbpRd L h hl) (hbpWr L y len)) := by
  have hsp := view_glue_sp s (hbpArgs h hl om y len) (hbpRd L h hl) (hbpWr L y len)
  obtain ⟨g3, g4, g5, g6, g7⟩ := hbp_vg hs m (hbpRd L h hl) (hbpWr L y len)
  obtain ⟨l0, ll, lo, h0, lh⟩ := m.lt
  have e5 : ((view (glueSt s (hbpArgs h hl om y len)) (hbpRd L h hl) (hbpWr L y len)).gpr .r5).setWidth 32 =
      BitVec.ofNat 32 om := by
    rw [g5]; exact imm32 (by omega_arith)
  refine hbp_pre g3 g4 e5 g6 g7 (by rw [State.withRegions_rd, imm_toNat (by omega_arith)])
    (by rw [State.withRegions_wr, imm_toNat (by omega_arith)]) (by rw [hsp]; exact Nat.le_trans hstk hs.spk) ?_ ?_ ?_ (by rw [imm_toNat (by omega_arith)]; exact hs.lE m.ph hsp) (by rw [imm_toNat (by omega_arith)]; exact hs.lE m.py hsp)
    (by rw [imm_toNat (by omega_arith)]; exact hs.fitE m.ph h0) (by rw [imm_toNat (by omega_arith)]; exact hs.fitE m.py l0)
    (by rw [imm32_toNat (by omega_arith), imm_toNat (by omega_arith)]; exact m.hp)
    (by rw [imm32_toNat (by omega_arith), imm_toNat (by omega_arith)]; exact m.ho)
    (by rw [imm32_toNat (by omega_arith), imm_toNat (by omega_arith), imm_toNat (by omega_arith)]; exact m.hh)
    (by rw [imm32_toNat (by omega_arith), imm_toNat (by omega_arith), view_glue_mem]; exact hc)
  · rw [imm_toNat (by omega_arith), imm_toNat (by omega_arith)]; exact hs.dE m.d1 (.inr m.wy)
  · rw [imm_toNat (by omega_arith)]; exact hs.kE m.ph hstk hsp
  · rw [imm_toNat (by omega_arith)]; exact hs.kE m.py hstk hsp

theorem hbp_ok {c : Prog isa} (hc : Callee c (fun stk => hintBitPackContract PPC64LE.abi stk) S) {s : State}
    (hs : Site L Wb STK s) (hS : S ≤ STK) {name : String} (m : HbpOk L Wb h hl om y len)
    (hcn : hintOnes (hintAt s.mem (lpa L h) (len - om)) ≤ om) {Q : State → Prop}
    (hQ : ∀ s', Kept (L.RL [tri y len, (1, 0, STK)]) s s' →
      bytesAt s'.mem (lpa L y) len = hintBitPack om (len - om) (hintAt s.mem (lpa L h) (len - om)) → Q s') :
    WP isa (callAt name c (hbpArgs h hl om y len)) s Q := by
  obtain ⟨stk, hstk, hver⟩ := hc.verified
  obtain ⟨c1, c2⟩ := hbp_cov hs m
  obtain ⟨l0, ll, lo, h0, lh⟩ := m.lt
  refine callV hver.1 (hs.depth hc.stack hS) m.hg (hbp_preS hs (Nat.le_trans hstk hS) m hcn) c1 c2
    fun s' hk hp => hQ s' (hs.keptW [tri y len] (Nat.le_trans hc.stack hS) hk) ?_
  obtain ⟨g3, g4, g5, g6, g7⟩ := hbp_vg hs m (hbpRd L h hl) (hbpWr L y len)
  have := hbp_post hp
  rwa [g3, g5, g6, g7, view_glue_mem, State.withRegions_mem, imm32 (by omega_arith), imm32_toNat (by omega_arith),
    imm_toNat (by omega_arith)] at this

theorem hbp_tr {c : Prog isa} (hc : Callee c (fun stk => hintBitPackContract PPC64LE.abi stk) S) (hS : S ≤ STK)
    {name : String} (m : HbpOk L Wb h hl om y len) {P : State → State → Prop}
    (hP : ∀ x y', P x y' → Site L Wb STK x ∧ Site L Wb STK y' ∧ x.sp = y'.sp ∧
      hintOnes (hintAt x.mem (lpa L h) (len - om)) ≤ om ∧ hintOnes (hintAt y'.mem (lpa L h) (len - om)) ≤ om ∧
      (List.range hl).map (fun i => (coeffAt x.mem (lpa L h) i).toNat) =
        (List.range hl).map (fun i => (coeffAt y'.mem (lpa L h) i).toNat)) :
    RelCT isa P (callAt name c (hbpArgs h hl om y len)) fun _ _ => True := by
  obtain ⟨stk, hstk, hver⟩ := hc.verified
  obtain ⟨l0, ll, lo, h0, lh⟩ := m.lt
  refine callV_tr hver.1 hver.2.1 m.hg fun x y' hxy => ?_
  obtain ⟨hx, hy, hsp, cx, cy, hl'⟩ := hP x y' hxy
  obtain ⟨gx3, gx4, gx5, gx6, gx7⟩ := hbp_vg hx m (hbpRd L h hl) (hbpWr L y len)
  obtain ⟨gy3, gy4, gy5, gy6, gy7⟩ := hbp_vg hy m (hbpRd L h hl) (hbpWr L y len)
  refine ⟨hbpRd L h hl, hbpWr L y len, hbp_preS hx (Nat.le_trans hstk hS) m cx, hbp_preS hy (Nat.le_trans hstk hS) m cy,
    hbp_pub (by rw [view_glue_sp, view_glue_sp, hsp]) (by rw [gx3, gy3]) (by rw [gx4, gy4]) (by rw [gx5, gy5])
      (by rw [gx6, gy6]) (by rw [gx7, gy7]) ?_, (hbp_cov hx m).1, (hbp_cov hx m).2, (hbp_cov hy m).1,
    (hbp_cov hy m).2⟩
  rw [gx3, gy3, gx4, gy4, view_glue_mem, view_glue_mem, imm_toNat (by omega_arith)]
  exact hl'

end

end VG.Proof.MlDsa.PPC64LE.KeyGen

end

end


/-!
# ML-DSA signing on PPC64LE: the primitives, two runs, and the branches on the result

What the proofs need of the implementations of the primitives (`SPrimsOk`):
verified with at most `S` bytes of stack, and, as on 32-bit ARM
(`Proof/MlDsa/Arm/Sign/PhaseA.lean`), for `vg_mldsa_sample_in_ball`, whose
result the function branches on, that the result is a function of its public
data (`RetPub`) and that it succeeds only if the sampling finishes within
`maxBounds`. A call of such a sampler gives the same result in two runs
(`callVRet_tr`). Then: `ρ` is public (`pub_rho`); two runs with the same
layout (`STwo1`, `STwo2`) and the constant time of a piece without calls by
the taint analysis from the pointers.
-/

@[expose] public section

namespace VG.Proof.MlDsa.PPC64LE.Sign

open VG VG.PPC64LE VG.Proof.MlKem.PPC64LE
open VG.Proof.MlDsa.PPC64LE.KeyGen (Site OkW ix tri lpa scrLen PtrIn Piece Two Rel2 rel_of relInv taint31 taint4
  Regs2 Callee CallRel glueOk glueSt glue_ok glueSt_rd glueSt_wr glue_noMem)
open VG.Impl.MlDsa.PPC64LE.KeyGen (callAt)
open VG.Impl.MlDsa.PPC64LE.Sign
open VG.Spec.MlDsa
open VG.Spec.Sha3 (bytesAt)

/-! ## The primitives -/

/-- The result of `c` (the low word of `r3`) is the same in two runs from
states that satisfy `k.pre` and agree on `k.pub`. -/
def RetPub (k : Contract isa) (c : Prog isa) : Prop :=
  RelCT isa (fun s₁ s₂ => k.pre s₁ ∧ k.pre s₂ ∧ k.pub s₁ s₂) c
    fun s₁ s₂ => (s₁.gpr .r3).setWidth 32 = (s₂.gpr .r3).setWidth 32

/-- What the proofs need of the implementations `P` of the primitives: each
verified against its contract with at most `S` bytes of stack, and the facts
about the two samplers the function branches on. -/
structure SPrimsOk (P : Prims) (S : Nat) : Prop where
  ntt : Callee P.ntt (fun stk => nttContract PPC64LE.abi stk) S
  invNtt : Callee P.invNtt (fun stk => nttInvContract PPC64LE.abi stk) S
  mul : Callee P.mul (fun stk => mulContract PPC64LE.abi stk) S
  mulAdd : Callee P.mulAdd (fun stk => mulAddContract PPC64LE.abi stk) S
  add : Callee P.add (fun stk => addContract PPC64LE.abi stk) S
  sub : Callee P.sub (fun stk => subContract PPC64LE.abi stk) S
  expandMask : Callee P.expandMask (fun stk => expandMaskContract PPC64LE.abi stk) S
  ball : Callee P.ball (fun stk => sampleInBallContract PPC64LE.abi stk) S
  highBits : Callee P.highBits (fun stk => highBitsContract PPC64LE.abi stk) S
  lowBits : Callee P.lowBits (fun stk => lowBitsContract PPC64LE.abi stk) S
  normLt : Callee P.normLt (fun stk => normLtContract PPC64LE.abi stk) S
  makeHint : Callee P.makeHint (fun stk => makeHintContract PPC64LE.abi stk) S
  simpleBitPack : Callee P.simpleBitPack (fun stk => simpleBitPackContract PPC64LE.abi stk) S
  bitPack : Callee P.bitPack (fun stk => bitPackContract PPC64LE.abi stk) S
  bitUnpack : Callee P.bitUnpack (fun stk => bitUnpackContract PPC64LE.abi stk) S
  hintBitPack : Callee P.hintBitPack (fun stk => hintBitPackContract PPC64LE.abi stk) S
  /-- With some stack (at most `S`) it is verified with, `vg_mldsa_sample_in_ball`'s result depends
  only on its public data (`c̃`), and it succeeds only if `SampleInBall` finishes within `maxBounds`. -/
  ballX : ∃ stk, stk ≤ S ∧ Verified PPC64LE.target P.ball (sampleInBallContract PPC64LE.abi stk) ∧
    RetPub (sampleInBallContract PPC64LE.abi stk) P.ball ∧
    ∀ s t s', (sampleInBallContract PPC64LE.abi stk).pre s → Exec isa P.ball s t s' →
      (s'.gpr .r3).setWidth 32 = 1 →
      (sampleInBall ((s.gpr .r5).setWidth 32).toNat maxBounds.ball
        (bytesAt s.mem (s.gpr .r3) (s.gpr .r4).toNat)).isSome

/-! ## Calls whose results are public -/

/-- The run of a call narrowed to the regions its contract gives it: the
same trace, and the same registers. -/
theorem narrow_run {c : Prog isa} {k : Contract isa}
    (hv : ∀ s, k.pre s → ∃ t s', Exec isa c s t s' ∧ abiPreserved s s' ∧ k.post s s')
    {s : State} {rd wr : List Region} {t : List Leak} {s' : State}
    (hpre : k.pre (s.withRegions rd wr)) (hc : PPC64LE.Covers (rd ++ wr) (s.rd ++ s.wr)) (hw : PPC64LE.Covers wr s.wr)
    (he : Exec isa c s t s') : ∃ s'', Exec isa c (s.withRegions rd wr) t s'' ∧ s''.gpr = s'.gpr := by
  obtain ⟨t', s'', he', -⟩ := hv _ hpre
  have hw' := Exec.widen he' (rd := s.rd) (wr := s.wr) (by simpa using hc) (by simpa using hw)
  simp only [State.withRegions_withRegions, State.withRegions_self] at hw'
  obtain ⟨rfl, rfl⟩ := Exec.det he hw'
  exact ⟨_, he', rfl⟩

/-- A call of verified code whose result is public in its own runs gives the
same result in two runs whose narrowed entry states satisfy its precondition
and agree on its public data. -/
theorem RelCT.callRet {n : String} {c : Prog isa} {k : Contract isa}
    (hv : ∀ s, k.pre s → ∃ t s', Exec isa c s t s' ∧ abiPreserved s s' ∧ k.post s s')
    (hr : RetPub k c) {P : State → State → Prop} (rd wr : List Region)
    (hP : ∀ s₁ s₂, P s₁ s₂ →
      k.pre (s₁.callEntry.withRegions rd wr) ∧ k.pre (s₂.callEntry.withRegions rd wr) ∧
      k.pub (s₁.callEntry.withRegions rd wr) (s₂.callEntry.withRegions rd wr) ∧
      PPC64LE.Covers (rd ++ wr) (s₁.rd ++ s₁.wr) ∧ PPC64LE.Covers wr s₁.wr ∧
      PPC64LE.Covers (rd ++ wr) (s₂.rd ++ s₂.wr) ∧ PPC64LE.Covers wr s₂.wr) :
    RelCT isa P (.call n c) fun s₁ s₂ => (s₁.gpr .r3).setWidth 32 = (s₂.gpr .r3).setWidth 32 := by
  intro s₁ s₂ t₁ t₂ s₁' s₂' hp e₁ e₂
  obtain ⟨p₁, p₂, hpub, c₁, w₁, c₂, w₂⟩ := hP _ _ hp
  cases e₁ with
  | call h₁ b₁ r₁ =>
    cases e₂ with
    | call h₂ b₂ r₂ =>
      rw [call_callEntry, Option.some.injEq] at h₁ h₂
      subst h₁ h₂
      obtain ⟨n₁, x₁, g₁⟩ := narrow_run hv p₁ (by simpa using c₁) (by simpa using w₁) b₁
      obtain ⟨n₂, x₂, g₂⟩ := narrow_run hv p₂ (by simpa using c₂) (by simpa using w₂) b₂
      obtain ⟨ht, hrax⟩ := hr _ _ _ _ _ _ ⟨p₁, p₂, hpub⟩ x₁ x₂
      rw [ret_eq r₁, ret_eq r₂]
      exact ⟨by simp only [ht], show _ = _ by rw [← g₁, ← g₂]; exact hrax⟩

/-- `callV_tr`, with the result of a callee that is public (`RetPub`). -/
theorem callVRet_tr {name : String} {c : Prog isa} {k : Contract isa}
    (hv : ∀ s, k.pre s → ∃ t s', Exec isa c s t s' ∧ abiPreserved s s' ∧ k.post s s')
    (hr : RetPub k c) {as : List (Reg × Impl.MlDsa.PPC64LE.KeyGen.Arg)} (hg : glueOk as = true)
    {P : State → State → Prop}
    (hP : ∀ x y, P x y → ∃ rd wr, CallRel k rd wr x y (glueSt x as) (glueSt y as)) :
    RelCT isa P (callAt name c as) fun x y => (x.gpr .r3).setWidth 32 = (y.gpr .r3).setWidth 32 := by
  unfold callAt
  refine RelCT.seq (RelCT.wpDep (F := fun x x1 => x1 = glueSt x as) (relct_noMem (glue_noMem as))
    fun x y _ => ⟨glue_ok hg x, glue_ok hg y⟩) ?_
  refine RelCT.mono (P := fun (a b : State) => ∃ rw : List Region × List Region, ∃ x y : State,
      CallRel k rw.1 rw.2 x y a b ∧ x.rd = a.rd ∧ x.wr = a.wr ∧ y.rd = b.rd ∧ y.wr = b.wr)
    (RelCT.exists_ fun (rw : List Region × List Region) => RelCT.callRet hv hr rw.1 rw.2
      fun a b ⟨x, y, h, e1, e2, e3, e4⟩ => by
        obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
        exact ⟨h1, h2, h3, by rwa [← e1, ← e2], by rwa [← e2], by rwa [← e3, ← e4], by rwa [← e4]⟩) ?_
    fun _ _ h => h
  rintro a b ⟨-, x, y, hp, rfl, rfl⟩
  obtain ⟨rd, wr, h⟩ := hP x y hp
  exact ⟨(rd, wr), x, y, h, (glueSt_rd x as).symm, (glueSt_wr x as).symm, (glueSt_rd y as).symm,
    (glueSt_wr y as).symm⟩

/-! ## The call of `vg_mldsa_sample_in_ball`, with its bounds -/

section
variable {P : Prims} {S : Nat} (hP : SPrimsOk P S) {L : Lay} {Wb : List Nat} {STK : Nat}
include hP

/-- `ball_ok`, and the success of `SampleInBall` within `maxBounds` if the call succeeded. -/
theorem ball_okX {s : State} (hs : Site L Wb STK s) (hS : S ≤ STK) {name : String}
    {ct c w : Impl.MlDsa.PPC64LE.KeyGen.Ptr} {len tau : Nat} (m : KeyGen.BallOk L Wb ct len tau c w)
    {Q : State → Prop}
    (hQ : ∀ s', Kept (L.RL [tri c 1024, tri w 2048, (1, 0, STK)]) s s' →
      ((s'.gpr .r3).setWidth 32 = 1 → Reduced s'.mem (lpa L c)) →
      Outcome (fun b => (sampleInBall tau b.ball (bytesAt s.mem (lpa L ct) len)).map toRq)
        ((s'.gpr .r3).setWidth 32) (polyAt s'.mem (lpa L c)) →
      ((s'.gpr .r3).setWidth 32 = 1 → (sampleInBall tau maxBounds.ball (bytesAt s.mem (lpa L ct) len)).isSome) →
      Q s') :
    WP isa (callAt name P.ball (KeyGen.ballArgs ct len tau c w)) s Q := by
  obtain ⟨stk, hstk, hver, -, hmax⟩ := hP.ballX
  obtain ⟨c1, c2⟩ := KeyGen.ball_cov hs m
  obtain ⟨l0, ll, lt⟩ := m.lt
  have hv : ∀ s₀, (sampleInBallContract PPC64LE.abi stk).pre s₀ → ∃ t s', Exec isa P.ball s₀ t s' ∧
      abiPreserved s₀ s' ∧ ((sampleInBallContract PPC64LE.abi stk).post s₀ s' ∧
        ((s'.gpr .r3).setWidth 32 = 1 → (sampleInBall ((s₀.gpr .r5).setWidth 32).toNat maxBounds.ball
          (bytesAt s₀.mem (s₀.gpr .r3) (s₀.gpr .r4).toNat)).isSome)) := fun s₀ h₀ => by
    obtain ⟨t, s', e, ha, hp⟩ := hver.1 s₀ h₀
    exact ⟨t, s', e, ha, hp, hmax s₀ t s' h₀ e⟩
  refine KeyGen.callV (k := { sampleInBallContract PPC64LE.abi stk with
      post := fun s₀ s' => (sampleInBallContract PPC64LE.abi stk).post s₀ s' ∧
        ((s'.gpr .r3).setWidth 32 = 1 → (sampleInBall ((s₀.gpr .r5).setWidth 32).toNat maxBounds.ball
          (bytesAt s₀.mem (s₀.gpr .r3) (s₀.gpr .r4).toNat)).isSome) }) hv
    (hs.depth hP.ball.stack hS) m.hg (KeyGen.ball_preS hs (Nat.le_trans hstk hS) m) c1 c2
    fun s' hk ⟨hp, hx⟩ => hQ s' (hs.keptW [tri c 1024, tri w 2048] (Nat.le_trans hP.ball.stack hS) hk) ?_ ?_ ?_
  all_goals
    obtain ⟨g3, g4, g5, g6, -⟩ := KeyGen.ball_vg hs m (KeyGen.ballRd L ct len) (KeyGen.ballWr L c w)
    have := KeyGen.ball_post hp
    rw [State.withRegions_mem, State.withRegions_gpr, g3, g4, g5, g6, KeyGen.view_glue_mem,
      KeyGen.imm32 (by omega_arith), KeyGen.imm32_toNat (by omega_arith), KeyGen.imm_toNat (by omega_arith)] at this
    rw [g3, g4, g5, KeyGen.view_glue_mem, State.withRegions_gpr, KeyGen.imm32 (by omega_arith), KeyGen.imm32_toNat (by omega_arith),
      KeyGen.imm_toNat (by omega_arith)] at hx
  exacts [this.1, this.2, hx]

theorem ball_trRet (hS : S ≤ STK) {name : String} {ct c w : Impl.MlDsa.PPC64LE.KeyGen.Ptr} {len tau : Nat}
    (m : KeyGen.BallOk L Wb ct len tau c w) {Q : State → State → Prop}
    (hQ : ∀ x y, Q x y → Site L Wb STK x ∧ Site L Wb STK y ∧ x.sp = y.sp ∧
      bytesAt x.mem (lpa L ct) len = bytesAt y.mem (lpa L ct) len) :
    RelCT isa Q (callAt name P.ball (KeyGen.ballArgs ct len tau c w))
      fun x y => (x.gpr .r3).setWidth 32 = (y.gpr .r3).setWidth 32 := by
  obtain ⟨stk, hstk, hver, hret, -⟩ := hP.ballX
  obtain ⟨l0, ll, lt⟩ := m.lt
  refine callVRet_tr hver.1 hret m.hg fun x y hxy => ?_
  obtain ⟨hx, hy, hsp, hl⟩ := hQ x y hxy
  obtain ⟨gx3, gx4, gx5, gx6, gx7⟩ := KeyGen.ball_vg hx m (KeyGen.ballRd L ct len) (KeyGen.ballWr L c w)
  obtain ⟨gy3, gy4, gy5, gy6, gy7⟩ := KeyGen.ball_vg hy m (KeyGen.ballRd L ct len) (KeyGen.ballWr L c w)
  refine ⟨KeyGen.ballRd L ct len, KeyGen.ballWr L c w, KeyGen.ball_preS hx (Nat.le_trans hstk hS) m,
    KeyGen.ball_preS hy (Nat.le_trans hstk hS) m,
    KeyGen.ball_pub (by rw [KeyGen.view_glue_sp, KeyGen.view_glue_sp, hsp]) (by rw [gx3, gy3]) (by rw [gx4, gy4])
      (by rw [gx5, gy5]) (by rw [gx6, gy6]) (by rw [gx7, gy7]) ?_, (KeyGen.ball_cov hx m).1, (KeyGen.ball_cov hx m).2,
    (KeyGen.ball_cov hy m).1, (KeyGen.ball_cov hy m).2⟩
  rw [gx3, gy3, gx4, gy4, KeyGen.view_glue_mem, KeyGen.view_glue_mem, KeyGen.imm_toNat (by omega_arith)]
  exact hl

end

/-! ## Two runs related by more than their entry states -/

/-- Two runs, each satisfying `I` from its entry state, related by `E`. -/
def RR (p : Params) (STK : Nat) (I E : State → State → Prop) (x y : State) : Prop :=
  Rel2 (SPre p STK) (sPub p) I x y ∧ E x y

theorem WP.conj {c : Prog isa} {s : State} {Q₁ Q₂ : State → Prop} (h₁ : WP isa c s Q₁) (h₂ : WP isa c s Q₂) :
    WP isa c s fun s' => Q₁ s' ∧ Q₂ s' := by
  obtain ⟨t, s', e, q₁⟩ := h₁
  obtain ⟨_, _, e', q₂⟩ := h₂
  obtain ⟨-, rfl⟩ := Exec.det e e'
  exact ⟨t, _, e, q₁, q₂⟩

/-- A piece that takes each run from `I` to `J` and from `s` to `s'` with
`F s s'`, and leaks the same from runs related by `RR I E`, with `Q₀` of the
final states. -/
theorem stepRR {p : Params} {STK : Nat} {I J E E' Q₀ F : State → State → Prop} {c : Prog isa}
    (hw : ∀ σ s, SPre p STK σ → I σ s → WP isa c s fun s' => J σ s' ∧ F s s')
    (ht : RelCT isa (RR p STK I E) c Q₀)
    (hE : ∀ x y x' y', RR p STK I E x y → F x x' → F y y' → Q₀ x' y' → E' x' y') :
    RelCT isa (RR p STK I E) c (RR p STK J E') := by
  intro s₁ s₂ t₁ t₂ s₁' s₂' hr e₁ e₂
  obtain ⟨ht', hq⟩ := ht _ _ _ _ _ _ hr e₁ e₂
  obtain ⟨⟨σ₁, σ₂, p₁, p₂, hpub, i₁, i₂⟩, he⟩ := hr
  obtain ⟨_, u₁, f₁, g₁, k₁⟩ := hw σ₁ s₁ p₁ i₁
  obtain ⟨_, u₂, f₂, g₂, k₂⟩ := hw σ₂ s₂ p₂ i₂
  obtain ⟨-, rfl⟩ := Exec.det e₁ f₁
  obtain ⟨-, rfl⟩ := Exec.det e₂ f₂
  exact ⟨ht', ⟨σ₁, σ₂, p₁, p₂, hpub, g₁, g₂⟩, hE _ _ _ _ ⟨⟨σ₁, σ₂, p₁, p₂, hpub, i₁, i₂⟩, he⟩ k₁ k₂ hq⟩

/-! ## `ρ` -/

theorem signLeak_head (p : Params) (sk μ rnd : List Byte) :
    ∃ X, signLeak p sk μ rnd = leakBytes (sk.take 32) ++ X := by
  unfold signLeak
  rcases e : skDecode p sk with ⟨ρ, K, tr, s₁, s₂, t₀⟩
  have hρ : ρ = sk.take 32 := by rw [← Proof.MlDsa.Sign.skRho_eq p sk, e]
  subst hρ
  exact ⟨_, rfl⟩

theorem leak_rho {p : Params} {sk₁ sk₂ μ₁ μ₂ r₁ r₂ : List Byte} (h1 : sk₁.length = p.skLen)
    (h2 : sk₂.length = p.skLen) (h : signLeak p sk₁ μ₁ r₁ = signLeak p sk₂ μ₂ r₂) :
    sk₁.take 32 = sk₂.take 32 := by
  obtain ⟨X₁, e₁⟩ := signLeak_head p sk₁ μ₁ r₁
  obtain ⟨X₂, e₂⟩ := signLeak_head p sk₂ μ₂ r₂
  rw [e₁, e₂] at h
  refine Proof.MlDsa.Sign.leakBytes_inj (List.append_inj h ?_).1
  rw [Proof.MlDsa.Sign.leakBytes_length, Proof.MlDsa.Sign.leakBytes_length, List.length_take, List.length_take, h1, h2]

theorem pub_rho {p : Params} {σ₁ σ₂ : State} (h : sPub p σ₁ σ₂) : (skOf p σ₁).take 32 = (skOf p σ₂).take 32 :=
  leak_rho (Proof.MlKem.bytesAt_length _ _ _) (Proof.MlKem.bytesAt_length _ _ _) h.2.2.2.2.2.2.1

/-! ## The state, but for `r3` and `r24` -/

theorem SC1.regs2 {p : Params} {STK : Nat} {σ s s' : State} (h : SC1 p STK σ s) (hr : Regs2 s s') :
    SC1 p STK σ s' :=
  ⟨h.site.regs2 hr, hr.rd.trans h.rd, hr.wr.trans h.wr, hr.sp.trans h.sp,
    fun r hp hs => by
      have : r ≠ .r3 ∧ r ≠ .r24 := ⟨fun e => by subst e; simp [preserved] at hp,
        fun e => by subst e; simp [savedTop] at hs⟩
      rw [hr.gpr r this.1 this.2]; exact h.pres r hp hs,
    by rw [hr.mem]; exact h.sav, by rw [hr.mem]; exact h.sig, by rw [hr.mem]; exact h.sk, by rw [hr.mem]; exact h.mu,
    by rw [hr.mem]; exact h.rnd, h.pre, by rw [hr.mem]; exact h.rows⟩

theorem SC2.regs2 {p : Params} {STK : Nat} {σ s s' : State} (h : SC2 p STK σ s) (hr : Regs2 s s') :
    SC2 p STK σ s' :=
  ⟨h.site.regs2 hr, hr.rd.trans h.rd, hr.wr.trans h.wr, hr.sp.trans h.sp,
    fun r hp hs => by
      have : r ≠ .r3 ∧ r ≠ .r24 := ⟨fun e => by subst e; simp [preserved] at hp,
        fun e => by subst e; simp [savedTop] at hs⟩
      rw [hr.gpr r this.1 this.2]; exact h.pres r hp hs,
    by rw [hr.mem]; exact h.sav, by rw [hr.mem]; exact h.sk, by rw [hr.mem]; exact h.mu, h.pre,
    by rw [hr.mem]; exact h.rows⟩

/-! ## Two runs -/

section
variable {p : Params} {STK : Nat}

theorem sc1_twoL {σ₁ σ₂ x y : State} (pub : sPub p σ₁ σ₂) (h₁ : SC1 p STK σ₁ x) (h₂ : SC1 p STK σ₂ y) :
    Two (slay1 p STK σ₁) sWb1 STK x y :=
  ⟨h₁.site, slay1_pub pub ▸ h₂.site, by rw [h₁.sp, h₂.sp, pub.1]⟩

theorem sc2_twoL {σ₁ σ₂ x y : State} (pub : sPub p σ₁ σ₂) (h₁ : SC2 p STK σ₁ x) (h₂ : SC2 p STK σ₂ y) :
    Two (slay2 p STK σ₁) sWb2 STK x y :=
  ⟨h₁.site, slay2_pub pub ▸ h₂.site, by rw [h₁.sp, h₂.sp, pub.1]⟩

/-- A piece without calls before the hash of `ρ″`, checked by the taint
analysis from `scratch`. -/
theorem srel1 {I : State → State → Prop} (hI : ∀ σ s, I σ s → SC1 p STK σ s)
    {c : Prog isa} {hc : VG.Taint.Hint VG.PPC64LE.taint.T}
    (h : (VG.PPC64LE.taint.check (Taint.ofRegs [.r31]) c hc).isSome = true) :
    RelCT isa (Rel2 (SPre p STK) (sPub p) I) c fun _ _ => True :=
  rel_of (RelCT.exists_ fun _ => taint31 (fun _ _ h => h) h)
    fun σ₁ _ _ _ _ _ pub h₁ h₂ => ⟨σ₁, sc1_twoL pub (hI _ _ h₁) (hI _ _ h₂)⟩

/-- A piece without calls after the hash of `ρ″`, checked by the taint
analysis from `scratch`. -/
theorem srel2 {I : State → State → Prop} (hI : ∀ σ s, I σ s → SC2 p STK σ s)
    {c : Prog isa} {hc : VG.Taint.Hint VG.PPC64LE.taint.T}
    (h : (VG.PPC64LE.taint.check (Taint.ofRegs [.r31]) c hc).isSome = true) :
    RelCT isa (Rel2 (SPre p STK) (sPub p) I) c fun _ _ => True :=
  rel_of (RelCT.exists_ fun _ => taint31 (fun _ _ h => h) h)
    fun σ₁ _ _ _ _ _ pub h₁ h₂ => ⟨σ₁, sc2_twoL pub (hI _ _ h₁) (hI _ _ h₂)⟩

/-- `srel1`, from all the pointers. -/
theorem srel1p {I : State → State → Prop} (hI : ∀ σ s, I σ s → SC1 p STK σ s)
    {c : Prog isa} {hc : VG.Taint.Hint VG.PPC64LE.taint.T}
    (h : (VG.PPC64LE.taint.check (Taint.ofRegs [.r28, .r29, .r30, .r31]) c hc).isSome = true) :
    RelCT isa (Rel2 (SPre p STK) (sPub p) I) c fun _ _ => True :=
  rel_of (RelCT.exists_ fun _ => taint4 (fun _ _ h => h) h)
    fun σ₁ _ _ _ _ _ pub h₁ h₂ => ⟨σ₁, sc1_twoL pub (hI _ _ h₁) (hI _ _ h₂)⟩

/-- `srel2`, from all the pointers. -/
theorem srel2p {I : State → State → Prop} (hI : ∀ σ s, I σ s → SC2 p STK σ s)
    {c : Prog isa} {hc : VG.Taint.Hint VG.PPC64LE.taint.T}
    (h : (VG.PPC64LE.taint.check (Taint.ofRegs [.r28, .r29, .r30, .r31]) c hc).isSome = true) :
    RelCT isa (Rel2 (SPre p STK) (sPub p) I) c fun _ _ => True :=
  rel_of (RelCT.exists_ fun _ => taint4 (fun _ _ h => h) h)
    fun σ₁ _ _ _ _ _ pub h₁ h₂ => ⟨σ₁, sc2_twoL pub (hI _ _ h₁) (hI _ _ h₂)⟩

end

end VG.Proof.MlDsa.PPC64LE.Sign

end

end

/-!
# ML-DSA signing on PPC64LE: `Â`

`ρ` to `RS`, then the entries of `Â` two at a time: `vg_mldsa_rej_ntt_x2`
of entries `2i` and `2i + 1` to their slots, its two results ANDed into
`r24` (`IA`: after `e` entries, either every sampling so far finished within
`maxBounds` and the slots hold the entries, or one did not finish within
`minBounds`). The two results are functions of their seeds, and so the same
in two runs (`KeyGen.r2_trR`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.PPC64LE.Sign

open VG VG.PPC64LE VG.Proof.MlKem.PPC64LE
open VG.Proof.MlDsa.PPC64LE.KeyGen (Site OkW ix tri lpa scrLen PtrIn Piece Two Rel2 rel_of relInv taint31
  Regs2 Callee polyIs_keepW polyAt_keepW reduced_keepW bytes_keepW setB_ok copyS zx zx_01 and24_ok)
open VG.Impl.MlDsa.PPC64LE.Sign
open VG.Impl.MlDsa.PPC64LE.KeyGen (and24 setB seqR callAt)
open VG.Impl.MlKem.PPC64LE (copy)
open VG.Spec.MlDsa
open VG.Proof.MlDsa.Sign (aSeed aF rejNTTPoly_mono)
open VG.Proof.MlDsa.KeyGen (ifp ifn)
open VG.Spec.Sha3 (bytesAt)

section
variable (p : Params)

/-- `ρ`. -/
abbrev rhoOf (σ : State) : List Byte := (skOf p σ).take 32

/-- The seed of entry `e`. -/
abbrev seedE (σ : State) (e : Nat) : List Byte := aSeed (rhoOf p σ) (e / p.ℓ) (e % p.ℓ)

/-- Entry `e` of `Â`, within `maxBounds`. -/
abbrev aVal (σ : State) (e : Nat) : Poly := aF maxBounds.rejNTT (rhoOf p σ) (e / p.ℓ) (e % p.ℓ)

end

theorem aP_eq (p : Params) (e : Nat) : aP p (e / p.ℓ) (e % p.ℓ) = pS (aBase p + e) := by
  show sc (oP (5 + 4 * p.k + 3 * p.ℓ + p.ℓ * (e / p.ℓ) + e % p.ℓ)) = sc (oP (5 + 4 * p.k + 3 * p.ℓ + e))
  rw [Nat.add_assoc _ (p.ℓ * _), Nat.div_add_mod]

/-- `ExpandA` after `e` entries. -/
structure IA (p : Params) (STK : Nat) (σ : State) (e : Nat) (s : State) : Prop where
  sc : SC1 p STK σ s
  rs : bytesAt s.mem ((slay1 p STK σ).A 0 oRS) 32 = rhoOf p σ
  r01 : s.gpr .r24 = 0 ∨ s.gpr .r24 = 1
  ok : s.gpr .r24 = 1 → (∀ e' < e, (rejNTTPoly maxBounds.rejNTT (seedE p σ e')).isSome) ∧
    ∀ e' < e, PolyIs s.mem ((slay1 p STK σ).A 0 (oP (aBase p + e'))) (aVal p σ e')
  bad : s.gpr .r24 = 0 → ∃ e' < e, rejNTTPoly minBounds.rejNTT (seedE p σ e') = none

/-- The result of a `RejNTTPoly` sampler, if it succeeded within `maxBounds`. -/
theorem rej_val {x : List Byte} {r : BitVec 32} {out : Poly}
    (h : Outcome (fun b => rejNTTPoly b.rejNTT x) r out) (h1 : r = 1)
    (hm : (rejNTTPoly maxBounds.rejNTT x).isSome) : out = (rejNTTPoly maxBounds.rejNTT x).getD zero := by
  rcases h with ⟨_, b, hb⟩ | ⟨h0, _⟩
  · obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hm
    have e1 := rejNTTPoly_mono (Nat.le_max_left b.rejNTT maxBounds.rejNTT) hb
    have e2 := rejNTTPoly_mono (Nat.le_max_right b.rejNTT maxBounds.rejNTT) hy
    rw [e1] at e2
    rw [hy, Option.some.inj e2]; rfl
  · rw [h1] at h0; cases h0

theorem integerToBytes_one {x : Nat} : integerToBytes x 1 = [BitVec.ofNat 8 x] := by
  simp [integerToBytes]

theorem aSeed_eq (ρ : List Byte) (i j : Nat) : aSeed ρ i j = ρ ++ [BitVec.ofNat 8 j, BitVec.ofNat 8 i] := by
  simp only [aSeed, integerToBytes_one, List.append_assoc]; rfl

theorem and24_01 {a x : BitVec 64} (ha : a = 0 ∨ a = 1) (hx : x.setWidth 32 = 0 ∨ x.setWidth 32 = 1) :
    (a &&& zx x = 0 ∨ a &&& zx x = 1) ∧ (a &&& zx x = 1 ↔ a = 1 ∧ x.setWidth 32 = 1) := by
  rcases ha with rfl | rfl <;> rcases hx with h | h <;> simp only [zx, h] <;> decide

/-- `r24` is the same in two runs. -/
abbrev E24 (x y : State) : Prop := x.gpr .r24 = y.gpr .r24

theorem wp_seqR {f : Nat → Prog isa} {I : Nat → State → Prop} :
    ∀ (n a : Nat), (∀ k, a ≤ k → k < a + n → ∀ s, I k s → WP isa (f k) s (I (k + 1))) →
      ∀ s, I a s → WP isa (seqR f a n) s (I (a + n))
  | 0, a, _, s, hs => by rw [seqR, Nat.add_zero]; exact WP.block_nil hs
  | n + 1, a, h, s, hs => by
    rw [seqR, show a + (n + 1) = a + 1 + n by omega_using []]
    exact WP.seq (WP.mono (h a (Nat.le_refl _) (by omega_using []) s hs) fun s' hs' =>
      wp_seqR n (a + 1) (fun k h₁ h₂ => h k (by omega_using [h₁]) (by omega_using [h₂])) s' hs')

theorem rr_seqR {f : Nat → Prog isa} {R : Nat → State → State → Prop} :
    ∀ (n a : Nat), (∀ k, a ≤ k → k < a + n → RelCT isa (R k) (f k) (R (k + 1))) →
      RelCT isa (R a) (seqR f a n) (R (a + n))
  | 0, a, _ => by
    rw [seqR, Nat.add_zero]
    intro _ _ _ _ _ _ hr e₁ e₂
    rw [Exec.block_iff] at e₁ e₂
    simp only [execBlock, Option.some.injEq, Prod.mk.injEq] at e₁ e₂
    obtain ⟨rfl, rfl⟩ := e₁
    obtain ⟨rfl, rfl⟩ := e₂
    exact ⟨rfl, hr⟩
  | n + 1, a, h => by
    rw [seqR, show a + (n + 1) = a + 1 + n by omega_using []]
    exact RelCT.seq (h a (Nat.le_refl _) (by omega_using [])) (rr_seqR n (a + 1) fun k h₁ h₂ => h k (by omega_using [h₁]) (by omega_using [h₂]))

theorem and3_01 {a b c : BitVec 64} (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) (hc : c = 0 ∨ c = 1) :
    (a &&& b &&& c = 0 ∨ a &&& b &&& c = 1) ∧ (a &&& b &&& c = 1 ↔ a = 1 ∧ b = 1 ∧ c = 1) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> decide

section
variable {p : Params} (hF : SFacts p) {STK : Nat}
include hF

/-- The arguments of the call of the pair `2i`, `2i + 1`. -/
theorem r2E_m {σ : State} {i : Nat} (hi : 2 * i + 1 < p.k * p.ℓ) :
    KeyGen.R2Ok (slay1 p STK σ) sWb1 (sc oRS) (pS (aBase p + 2 * i)) (pS (aBase p + (2 * i + 1))) (pS 0)
      (2 * i % p.ℓ) (2 * i / p.ℓ) ((2 * i + 1) % p.ℓ) ((2 * i + 1) / p.ℓ) := by
  have hk := hF.k; have hl := hF.l; have hkl := hF.kl
  have q0 : 2 * i / p.ℓ < p.k := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm p.ℓ p.k]; omega_using [hi])
  have q1 : (2 * i + 1) / p.ℓ < p.k := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm p.ℓ p.k]; exact hi)
  have r0 : 2 * i % p.ℓ < p.ℓ := Nat.mod_lt _ (by omega_using [hl])
  have r1 : (2 * i + 1) % p.ℓ < p.ℓ := Nat.mod_lt _ (by omega_using [hl])
  exact ⟨⟨sptr_ok rfl (by decide), by ssep hF⟩, ⟨sptr_ok rfl (by slt hF), by ssep hF⟩,
    ⟨sptr_ok rfl (by slt hF), by ssep hF⟩, ⟨sptr_ok rfl (by decide), by ssep hF⟩,
    show ix Reg.r31 ∈ sWb1 by decide, show ix Reg.r31 ∈ sWb1 by decide, show ix Reg.r31 ∈ sWb1 by decide,
    by omega_using [r0, hl], by omega_using [q0, hk], by omega_using [r1, hl], by omega_using [q1, hk],
    by ssep hF, by ssep hF, by ssep hF, by ssep hF, by ssep hF, by ssep hF⟩

omit hF in
/-- The seed of entry `e`, from `ρ` at `RS`. -/
theorem seed_eq {σ s : State} {e₀ : Nat} (h : IA p STK σ e₀ s) (e : Nat) :
    KeyGen.seedOf s.mem (lpa (slay1 p STK σ) (sc oRS)) (e % p.ℓ) (e / p.ℓ) = seedE p σ e := by
  show bytesAt s.mem ((slay1 p STK σ).A 0 oRS) 32 ++ _ = _
  rw [h.rs, seedE, aSeed_eq]

/-- The call of the pair `2i`, `2i + 1` is done. -/
def JP (p : Params) (STK : Nat) (i : Nat) (σ s : State) : Prop :=
  ∃ s₀, IA p STK σ (2 * i) s₀ ∧
    Kept ((slay1 p STK σ).RL [tri (pS (aBase p + 2 * i)) 1024, tri (pS (aBase p + (2 * i + 1))) 1024,
      tri (pS 0) 4752, (1, 0, STK)]) s₀ s ∧
    KeyGen.Str (seedE p σ (2 * i)) (s.gpr .r3) s.mem ((slay1 p STK σ).A 0 (oP (aBase p + 2 * i))) ∧
    KeyGen.Str (seedE p σ (2 * i + 1)) (s.gpr .r4) s.mem ((slay1 p STK σ).A 0 (oP (aBase p + (2 * i + 1))))

/-- The call of the pair. -/
abbrev callP (p : Params) (i : Nat) : Prog isa :=
  Impl.MlDsa.PPC64LE.KeyGen.pairAt (sc oRS) (pS (aBase p + 2 * i)) (pS (aBase p + (2 * i + 1))) (pS 0)
    (2 * i % p.ℓ) (2 * i / p.ℓ) ((2 * i + 1) % p.ℓ) ((2 * i + 1) / p.ℓ)

omit hF in
theorem sampleP_eq (i : Nat) : sampleP p i = .seq (callP p i) (.block Impl.MlDsa.PPC64LE.KeyGen.and2) := by
  unfold sampleP; rw [aP_eq, aP_eq]

theorem callP_ok {i : Nat} (hi : 2 * i + 1 < p.k * p.ℓ) {σ s : State} (h : IA p STK σ (2 * i) s) :
    WP isa (callP p i) s fun s' => JP p STK i σ s' ∧ s'.gpr .r24 = s.gpr .r24 :=
  KeyGen.r2_ok h.sc.site (r2E_m hF hi) fun s' k' st₀ st₁ =>
    ⟨⟨s, h, k', by rw [seed_eq h] at st₀; exact st₀, by rw [seed_eq h] at st₁; exact st₁⟩, k'.cs .r24 (by decide)⟩

theorem andP_ok {i : Nat} (hi : 2 * i + 1 < p.k * p.ℓ) {σ s : State} (h : JP p STK i σ s) :
    WP isa (.block Impl.MlDsa.PPC64LE.KeyGen.and2) s (IA p STK σ (2 * i + 2)) := by
  have hk := hF.k; have hl := hF.l; have hkl := hF.kl
  obtain ⟨s₀, h, k, st₀, st₁⟩ := h
  have hL := h.sc.site.ok
  have sc₁ := h.sc.keep k (by ssep hF [sc1Chk])
  have h24 : s.gpr .r24 = s₀.gpr .r24 := k.cs .r24 (by decide)
  refine WP.mono (KeyGen.and2_ok s) fun s₂ ⟨e24, _, r₂⟩ => ?_
  obtain ⟨a01, aeq⟩ := and3_01 (a := s.gpr .r24) (by rw [h24]; exact h.r01) st₀.r01 st₁.r01
  rw [← e24] at a01 aeq
  refine ⟨sc₁.regs2 r₂, ?_, a01, fun h1 => ?_, fun h0 => ?_⟩
  · rw [r₂.mem]
    exact (bytes_keepW hL k.frame (i := 0) (o := oRS) (l := 32) (by ssep hF) (by decide) (by decide)).trans h.rs
  · obtain ⟨hs1, hr0, hr1⟩ := aeq.mp h1
    rw [h24] at hs1
    obtain ⟨ok1, fam⟩ := h.ok hs1
    obtain ⟨m0, p0⟩ := st₀.ok hr0
    obtain ⟨m1, p1⟩ := st₁.ok hr1
    refine ⟨fun e' he' => ?_, fun e' he' => ?_⟩
    · rcases (by omega_using [he'] : e' < 2 * i ∨ e' = 2 * i ∨ e' = 2 * i + 1) with he' | rfl | rfl
      exacts [ok1 e' he', m0, m1]
    · rw [r₂.mem]
      rcases (by omega_using [he'] : e' < 2 * i ∨ e' = 2 * i ∨ e' = 2 * i + 1) with he' | rfl | rfl
      · exact polyIs_keepW hL k.frame (by ssep hF) (by decide) rfl (fam e' he')
      · exact p0
      · exact p1
  · rcases h.r01 with e0 | e0
    · obtain ⟨e', he', hn⟩ := h.bad e0
      exact ⟨e', by omega_using [he'], hn⟩
    rcases st₀.r01 with e3 | e3
    · exact ⟨2 * i, by omega_using [], st₀.bad e3⟩
    rcases st₁.r01 with e4 | e4
    · exact ⟨2 * i + 1, by omega_using [], st₁.bad e4⟩
    rw [aeq.mpr ⟨by rw [h24]; exact e0, e3, e4⟩] at h0
    exact absurd h0 (by decide)

theorem sampleP_ok {i : Nat} (hi : 2 * i + 1 < p.k * p.ℓ) {σ s : State} (h : IA p STK σ (2 * i) s) :
    WP isa (sampleP p i) s (IA p STK σ (2 * (i + 1))) := by
  rw [sampleP_eq]
  exact WP.seq (WP.mono (callP_ok hF hi h) fun s1 ⟨h1, _⟩ => andP_ok hF hi h1)


/-! ## `ExpandA` -/

theorem sk_rho {σ s : State} (h : SC1 p STK σ s) : bytesAt s.mem ((slay1 p STK σ).A 2 0) 32 = rhoOf p σ := by
  have := hF.sk
  rw [rhoOf, ← h.sk, Proof.MlKem.bytesAt_take _ _ (by omega_using [this])]

theorem rho_ok {σ s : State} (h : SC1 p STK σ s) (h1 : s.gpr .r24 = 1) :
    WP isa (copy .r30 0 .r31 oRS 32) s fun s' => IA p STK σ 0 s' ∧ s'.gpr .r24 = 1 := by
  have hk := hF.k; have hl := hF.l; have hkl := hF.kl
  refine WP.mono (copyS h.site (sb := .r30) (so := 0) (db := .r31) (dO := oRS) (len := 32)
    ⟨sptr_ok rfl (by have := hF.sk; omega_using []), by ssep hF⟩ ⟨sptr_ok rfl (by decide), by ssep hF⟩ (by decide) (by decide)
    (by decide) (by decide) (by decide) (by ssep hF))
    fun s' ⟨k', b'⟩ => ?_
  have h24 : s'.gpr .r24 = 1 := by rw [k'.cs .r24 (by decide), h1]
  refine ⟨⟨h.keep k' (by ssep hF [sc1Chk]), ?_, .inr h24, fun _ => ⟨fun _ hd => absurd hd (by omega_using []),
    fun _ hd => absurd hd (by omega_using [])⟩, fun h0 => absurd (h0.symm.trans h24) (by decide)⟩, h24⟩
  show bytesAt s'.mem (lpa (slay1 p STK σ) (.r31, oRS)) 32 = _
  rw [b', show lpa (slay1 p STK σ) (.r30, 0) = (slay1 p STK σ).A 2 0 from rfl, sk_rho hF h]

theorem expandA_ok {σ s : State} (h : SC1 p STK σ s) (h1 : s.gpr .r24 = 1) :
    WP isa (expandA p) s (IA p STK σ (p.k * p.ℓ)) := by
  have e2 := hF.kl2
  unfold Impl.MlDsa.PPC64LE.Sign.expandA
  refine WP.seq (WP.mono (rho_ok hF h h1) fun s' h' => ?_)
  have := wp_seqR (I := fun i => IA p STK σ (2 * i)) (p.k * p.ℓ / 2) 0
    (fun i _ hi _ hs => sampleP_ok hF (by omega_using [hi, e2]) hs) s' h'.1
  rwa [Nat.zero_add, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero e2)] at this

omit hF in
theorem and24_taint : (VG.PPC64LE.taint.check (Taint.ofRegs [.r31]) (.block and24) (.block [])).isSome = true := by
  taint_decide

omit hF in
theorem and2_taint : (VG.PPC64LE.taint.check (Taint.ofRegs [.r31]) (.block Impl.MlDsa.PPC64LE.KeyGen.and2)
    (.block [])).isSome = true := by
  taint_decide

theorem sampleP_tr {i : Nat} (hi : 2 * i + 1 < p.k * p.ℓ) :
    RelCT isa (RR p STK (IA p STK · (2 * i)) E24) (sampleP p i) (RR p STK (IA p STK · (2 * (i + 1))) E24) := by
  rw [sampleP_eq]
  refine RelCT.seq (stepRR (J := JP p STK i) (F := fun s s' => s'.gpr .r24 = s.gpr .r24)
    (E' := fun x y => E24 x y ∧ x.gpr .r3 = y.gpr .r3 ∧ x.gpr .r4 = y.gpr .r4)
    (fun σ s _ h => callP_ok hF hi h) ?_
    fun x y x' y' hr fx fy q => ⟨by show _ = _; rw [fx, fy]; exact hr.2, q⟩) ?_
  · refine RelCT.mono (RelCT.exists_ fun σ => KeyGen.r2_trR (L := slay1 p STK σ) (Wb := sWb1) (STK := STK)
      (r2E_m hF hi)
      (P := fun x y => Site (slay1 p STK σ) sWb1 STK x ∧ Site (slay1 p STK σ) sWb1 STK y ∧ x.sp = y.sp ∧
        bytesAt x.mem (lpa (slay1 p STK σ) (sc oRS)) 32 = bytesAt y.mem (lpa (slay1 p STK σ) (sc oRS)) 32)
      fun _ _ h => h) ?_ fun _ _ h => h
    rintro x y ⟨⟨σ₁, σ₂, p₁, p₂, pub, h₁, h₂⟩, -⟩
    have T := sc1_twoL pub h₁.sc h₂.sc
    refine ⟨σ₁, T.1, T.2.1, T.2.2, ?_⟩
    show bytesAt x.mem ((slay1 p STK σ₁).A 0 oRS) 32 = bytesAt y.mem ((slay1 p STK σ₁).A 0 oRS) 32
    rw [h₁.rs, slay1_pub pub, h₂.rs, rhoOf, rhoOf, pub_rho pub]
  · refine stepRR (J := fun σ s => IA p STK σ (2 * i + 2) s)
      (F := fun s s' => s'.gpr .r24 = s.gpr .r24 &&& s.gpr .r3 &&& s.gpr .r4) (Q₀ := fun _ _ => True)
      (fun σ s _ h => WP.conj (andP_ok hF hi h) (WP.mono (KeyGen.and2_ok s) fun _ h => h.1))
      (RelCT.mono (srel1 (fun σ s h => ?_) and2_taint) (fun _ _ h => h.1) fun _ _ h => h)
      fun x y x' y' hr fx fy _ => ?_
    · obtain ⟨s₀, h, k, -⟩ := h
      exact h.sc.keep k (by ssep hF [sc1Chk])
    · show _ = _
      rw [fx, fy, hr.2.1, hr.2.2.1, hr.2.2.2]

theorem expandA_tr :
    RelCT isa (RR p STK (fun σ s => SC1 p STK σ s ∧ s.gpr .r24 = 1) fun _ _ => True) (expandA p)
      (RR p STK (IA p STK · (p.k * p.ℓ)) E24) := by
  have e2 := hF.kl2
  unfold Impl.MlDsa.PPC64LE.Sign.expandA
  refine RelCT.seq (stepRR (J := fun σ s => IA p STK σ 0 s) (F := fun _ s' => s'.gpr .r24 = 1) (E' := E24)
    (fun σ s _ h => rho_ok hF h.1 h.2)
    (RelCT.mono (srel1p (fun σ s h => h.1) (by taint_decide)) (fun _ _ h => h.1) fun _ _ h => h)
    fun x y x' y' _ fx fy _ => by show _ = _; rw [fx, fy]) ?_
  have := rr_seqR (R := fun i => RR p STK (IA p STK · (2 * i)) E24) (p.k * p.ℓ / 2) 0
    fun i _ hi => sampleP_tr hF (by omega_using [hi, e2])
  rwa [Nat.zero_add, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero e2)] at this

/-! ## `Â`, sampled or copied -/

/-- `Â` done: sampled, or copied from the rows. -/
structure MA (p : Params) (STK : Nat) (σ s : State) : Prop where
  sc : SC1 p STK σ s
  r01 : s.gpr .r24 = 0 ∨ s.gpr .r24 = 1
  ok : s.gpr .r24 = 1 → (∀ e < p.k * p.ℓ, (rejNTTPoly maxBounds.rejNTT (seedE p σ e)).isSome) ∧
    ∀ e < p.k * p.ℓ, PolyIs s.mem ((slay1 p STK σ).A 0 (oP (aBase p + e))) (aVal p σ e)
  bad : s.gpr .r24 = 0 → ∃ e < p.k * p.ℓ, rejNTTPoly minBounds.rejNTT (seedE p σ e) = none

/-- The first `r` rows of `Â` copied. -/
structure MR (p : Params) (STK r : Nat) (σ s : State) : Prop where
  sc : SC1 p STK σ s
  r24 : s.gpr .r24 = 1
  r15 : s.gpr .r15 ≠ 0
  A : ∀ e < p.ℓ * r, PolyIs s.mem ((slay1 p STK σ).A 0 (oP (aBase p + e))) (aVal p σ e)

omit hF in
/-- The rows, if there are any. -/
theorem sel_rows {σ : State} (h : SPre p STK σ) (h15 : σ.gpr .r15 ≠ 0) :
    sRLen σ = 1024 * (p.k * (p.ℓ + 1)) ∧
      Proof.MlDsa.Rows p (rhoOf p σ) (Proof.MlDsa.Sign.t0F p (skOf p σ)) σ.mem (sRows σ) :=
  h.rows.resolve_left h15

theorem restoreA_ok {r : Nat} (hr : r < p.k) {σ s : State} (h : MR p STK r σ s) :
    WP isa (restoreA p r) s (MR p STK (r + 1) σ) := by
  have hk := hF.k; have hl := hF.l; have hkl := hF.kl
  have hs := h.sc.site
  have hp := h.sc.pre
  have hL := hs.ok
  obtain ⟨hlen, hrows⟩ := sel_rows hp (by rw [← h.sc.r15]; exact h.r15)
  have hm : p.ℓ * (r + 1) ≤ p.k * p.ℓ := by rw [Nat.mul_comm p.k]; exact Nat.mul_le_mul_left _ hr
  rw [Nat.mul_succ] at hm
  have hoff := Proof.MlDsa.row_le (p := p) hr (i := 1) (n := p.ℓ) (by omega_using [])
  have hsz : 1024 * (p.k * (p.ℓ + 1)) ≤ 1024 * 64 := by
    rw [Nat.mul_add, Nat.mul_one]; omega_using [hkl, hk]
  unfold restoreA
  refine WP.mono (rowCopy_ok (len := 1024 * p.ℓ) (n := 128 * p.ℓ) hs (by omega_using []) (c := sRows σ) (N := 1024 * (p.k * (p.ℓ + 1)))
    (off := 1024 * ((p.ℓ + 1) * r + 1)) (o := oP (aBase p + p.ℓ * r))
    h.sc.r14 (by rw [h.sc.rd, hp.rd, ← hlen]; simp) (by rw [← hlen]; exact hp.d_cx)
    hoff (by omega_using [hoff, hsz])
    (by rw [slay1_size0]; have := hF.scr; simp only [oP, aBase]; omega_using [this, hm])
    (by simp only [oP, aBase]; omega_using [hm, hkl, hk, hl]) (by omega_using [hl])) fun s' ⟨k', hb⟩ => ?_
  refine ⟨h.sc.keep k' (by ssep hF [sc1Chk]), (k'.cs .r24 (by decide)).trans h.r24,
    by rw [k'.cs .r15 (by decide)]; exact h.r15, fun e he => ?_⟩
  rcases (by omega_using [] : e < p.ℓ * r ∨ p.ℓ * r ≤ e) with he' | he'
  · exact polyIs_keepW hL k'.frame (by ssep hF) (by decide) rfl (h.A e he')
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le he'
  have hj : j < p.ℓ := by rw [Nat.mul_succ] at he; omega_using [he]
  have hR := hrows.mat r hr j hj
  have hq := Proof.MlDsa.poly_of_copy (m := σ.mem) (src := sRows σ + BitVec.ofNat 64 (1024 * ((p.ℓ + 1) * r + 1))) (j := j)
    (hb.trans (Proof.MlDsa.bytes_part (hlen ▸ h.sc.rows) hoff))
    (by omega_using [hj])
    (by rw [BitVec.add_assoc, ← BitVec.ofNat_add, ← Nat.mul_add]; exact hR)
  have e1 : (p.ℓ * r + j) / p.ℓ = r := by
    rw [Nat.mul_add_div (by omega_using [hl]), Nat.div_eq_of_lt hj, Nat.add_zero]
  have e2 : (p.ℓ * r + j) % p.ℓ = j := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  rw [aVal, e1, e2]
  have ea : (slay1 p STK σ).A 0 (oP (aBase p + (p.ℓ * r + j))) =
      (slay1 p STK σ).A 0 (oP (aBase p + p.ℓ * r)) + BitVec.ofNat 64 (1024 * j) := by
    simp only [Lay.A, BitVec.add_assoc, ← BitVec.ofNat_add, oP]
    congr 2; omega_using []
  rw [ea]; exact hq

theorem restoreAll_ok {σ s : State} (h : SC1 p STK σ s) (h1 : s.gpr .r24 = 1) (h3 : s.gpr .r15 ≠ 0) :
    WP isa (seqR (restoreA p) 0 p.k) s fun s' => MA p STK σ s' ∧ s'.gpr .r24 = 1 := by
  have hl := hF.l
  obtain ⟨-, hrows⟩ := sel_rows h.pre (by rw [← h.r15]; exact h3)
  refine WP.mono (wp_seqR (I := fun r => MR p STK r σ) p.k 0
    (fun r _ hr _ hs => restoreA_ok hF (by omega_using [hr]) hs) s
    ⟨h, h1, h3, fun _ he => absurd he (by rw [Nat.mul_zero]; exact Nat.not_lt_zero _)⟩) fun s' h' => ?_
  rw [Nat.zero_add] at h'
  refine ⟨⟨h'.sc, .inr h'.r24, fun _ => ⟨fun e he => ?_, fun e he => h'.A e (by rw [Nat.mul_comm]; exact he)⟩,
    fun h0 => absurd (h0.symm.trans h'.r24) (by decide)⟩, h'.r24⟩
  have := hrows.some (e / p.ℓ) (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact he)) (e % p.ℓ)
    (Nat.mod_lt _ (by omega_using [hl]))
  rw [seedE, this]; rfl

omit hF in
theorem IA.ma {σ s : State} (h : IA p STK σ (p.k * p.ℓ) s) : MA p STK σ s := ⟨h.sc, h.r01, h.ok, h.bad⟩

theorem matrix_ok {σ s : State} (h : SC1 p STK σ s) (h1 : s.gpr .r24 = 1) : WP isa (matrix p) s (MA p STK σ) := by
  unfold matrix
  exact WP.ite _ (eval_nonzero s .r15)
    (fun hb => WP.mono (restoreAll_ok hF h h1 (by simpa using hb)) fun _ h => h.1)
    fun _ => WP.mono (expandA_ok hF h h1) fun _ h => h.ma

theorem restoreAll_tr :
    RelCT isa (fun x y : State => x.sp = y.sp ∧ x.gpr .r14 = y.gpr .r14 ∧ x.gpr .r31 = y.gpr .r31 ∧
        ∃ σ₁ σ₂, MR p STK 0 σ₁ x ∧ MR p STK 0 σ₂ y) (seqR (restoreA p) 0 p.k) fun _ _ => True := by
  have hk := hF.k; have hl := hF.l; have hkl := hF.kl
  have hsz : 1024 * (p.k * (p.ℓ + 1)) ≤ 1024 * 64 := by
    rw [Nat.mul_add, Nat.mul_one]; omega_using [hkl, hk]
  refine RelCT.mono (rr_seqR (R := fun r (x y : State) => x.sp = y.sp ∧ x.gpr .r14 = y.gpr .r14 ∧ x.gpr .r31 = y.gpr .r31 ∧
        ∃ σ₁ σ₂, MR p STK r σ₁ x ∧ MR p STK r σ₂ y) p.k 0 fun r _ hr => ?_) (fun _ _ h => h) fun _ _ _ => trivial
  have hr : r < p.k := by omega_using [hr]
  have hoff := Proof.MlDsa.row_le (p := p) hr (i := 1) (n := p.ℓ) (by omega_using [])
  have hm : p.ℓ * (r + 1) ≤ p.k * p.ℓ := by rw [Nat.mul_comm p.k]; exact Nat.mul_le_mul_left _ hr
  rw [Nat.mul_succ] at hm
  intro s₁ s₂ t₁ t₂ s₁' s₂' ⟨e0, e3, e11, σ₁, σ₂, h₁, h₂⟩ x₁ x₂
  obtain ⟨_, u₁, f₁, g₁⟩ := restoreA_ok hF hr h₁
  obtain ⟨_, u₂, f₂, g₂⟩ := restoreA_ok hF hr h₂
  obtain ⟨-, rfl⟩ := Exec.det x₁ f₁
  obtain ⟨-, rfl⟩ := Exec.det x₂ f₂
  refine ⟨(rowCopy_tr (len := 1024 * p.ℓ) (n := 128 * p.ℓ) (by omega_using [])
    (off := 1024 * ((p.ℓ + 1) * r + 1)) (o := oP (aBase p + p.ℓ * r))
    (by omega_using [hoff, hsz]) (by simp only [oP, aBase]; omega_using [hm, hkl, hk, hl])
    (P := fun x y => x.sp = y.sp ∧ x.gpr .r14 = y.gpr .r14 ∧ x.gpr .r31 = y.gpr .r31) (fun _ _ h => h)
    s₁ s₂ t₁ t₂ _ _ ⟨e0, e3, e11⟩ x₁ x₂).1, ?_, ?_, ?_, σ₁, σ₂, g₁, g₂⟩
  · rw [g₁.sc.sp, g₂.sc.sp, ← h₁.sc.sp, ← h₂.sc.sp, e0]
  · rw [g₁.sc.r14, g₂.sc.r14, ← h₁.sc.r14, ← h₂.sc.r14, e3]
  · rw [g₁.sc.site.r31, g₂.sc.site.r31, ← h₁.sc.site.r31, ← h₂.sc.site.r31, e11]

theorem matrix_tr :
    RelCT isa (RR p STK (fun σ s => SC1 p STK σ s ∧ s.gpr .r24 = 1) fun _ _ => True) (matrix p)
      (RR p STK (MA p STK) E24) := by
  unfold matrix
  refine RelCT.ite (fun x y ⟨⟨σ₁, σ₂, p₁, p₂, pub, h₁, h₂⟩, _⟩ => by
    rw [eval_nonzero, eval_nonzero, h₁.1.r15, h₂.1.r15, pub.2.2.2.2.2.2.2.2]) ?_ ?_
  · refine RelCT.mono (stepRR (I := fun σ s => (SC1 p STK σ s ∧ s.gpr .r24 = 1) ∧ s.gpr .r15 ≠ 0) (E := fun _ _ => True)
      (J := MA p STK) (F := fun _ s' => s'.gpr .r24 = 1) (E' := E24)
      (fun σ s _ h => restoreAll_ok hF h.1.1 h.1.2 h.2)
      (RelCT.mono (restoreAll_tr (STK := STK) hF) (fun x y ⟨⟨σ₁, σ₂, p₁, p₂, pub, h₁, h₂⟩, _⟩ => ?_) fun _ _ h => h)
      fun x y x' y' _ fx fy _ => by show _ = _; rw [fx, fy]) (fun x y ⟨⟨⟨σ₁, σ₂, p₁, p₂, pub, h₁, h₂⟩, _⟩, hb⟩ => ?_)
      fun _ _ h => h
    · rw [eval_nonzero] at hb
      have hx : x.gpr .r15 ≠ 0 := by simpa using hb
      exact ⟨⟨σ₁, σ₂, p₁, p₂, pub, ⟨h₁, hx⟩, h₂, by rw [h₂.1.r15, ← pub.2.2.2.2.2.2.2.2, ← h₁.1.r15]; exact hx⟩, trivial⟩
    · refine ⟨by rw [h₁.1.1.sp, h₂.1.1.sp, pub.1], by rw [h₁.1.1.r14, h₂.1.1.r14, pub.2.2.2.2.2.2.2.1],
        by rw [h₁.1.1.site.r31, h₂.1.1.site.r31, slay1_pub pub], σ₁, σ₂,
        ⟨h₁.1.1, h₁.1.2, h₁.2, fun _ he => absurd he (by rw [Nat.mul_zero]; exact Nat.not_lt_zero _)⟩,
        ⟨h₂.1.1, h₂.1.2, h₂.2, fun _ he => absurd he (by rw [Nat.mul_zero]; exact Nat.not_lt_zero _)⟩⟩
  · exact RelCT.mono (expandA_tr hF) (fun _ _ h => h.1)
      fun x y ⟨⟨σ₁, σ₂, p₁, p₂, pub, h₁, h₂⟩, e⟩ => ⟨⟨σ₁, σ₂, p₁, p₂, pub, h₁.ma, h₂.ma⟩, e⟩

end

end VG.Proof.MlDsa.PPC64LE.Sign
