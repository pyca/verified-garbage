module

public import VerifiedGarbage.Impl.MlDsa.PPC64LE.Sample.ExpandMask
public import VerifiedGarbage.Proof.MlDsa.PPC64LE.Pack.BitPack
public import VerifiedGarbage.Proof.MlDsa.PPC64LE.Sign.Decode
public import VerifiedGarbage.Proof.MlDsa.Sign.Iter
public import VerifiedGarbage.Proof.MlDsa.Sign.Mem
public import VerifiedGarbage.Proof.MlKem.PPC64LE.PairCT
import VerifiedGarbage.Proof.Framework.Covers
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.PPC64LE.Call
import VerifiedGarbage.Proof.Framework.PPC64LE.Exec
import VerifiedGarbage.Proof.Framework.PPC64LE.RegUpd
import VerifiedGarbage.Proof.Framework.PPC64LE.Taint
import VerifiedGarbage.Proof.Framework.WriteBytes
import VerifiedGarbage.Proof.MlDsa.KeyGen.Mono
import VerifiedGarbage.Proof.MlDsa.KeyGen.Rest
import VerifiedGarbage.Proof.MlDsa.PPC64LE.Copy
import VerifiedGarbage.Proof.MlDsa.PPC64LE.Pack.Unpack
import VerifiedGarbage.Proof.MlDsa.PPC64LE.Sample.Pro
import VerifiedGarbage.Proof.MlDsa.Verify.Bounds
import VerifiedGarbage.Proof.MlKem.KPke
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.MlKem.PPC64LE.Add
import VerifiedGarbage.Proof.MlKem.PPC64LE.Prf
import VerifiedGarbage.Proof.MlKem.PPC64LE.Sample
meta import VerifiedGarbage.Impl.MlDsa.PPC64LE.Sample.ExpandMask
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.PPC64LE.Exec
meta import VerifiedGarbage.Proof.Framework.PPC64LE.RegUpd
meta import VerifiedGarbage.Proof.Framework.PPC64LE.Taint
meta import VerifiedGarbage.Proof.Framework.WriteBytes
meta import VerifiedGarbage.Proof.MlDsa.KeyGen.Mono
meta import VerifiedGarbage.Proof.MlDsa.KeyGen.Rest
meta import VerifiedGarbage.Proof.MlDsa.PPC64LE.Copy
meta import VerifiedGarbage.Proof.MlDsa.PPC64LE.Pack.BitPack
meta import VerifiedGarbage.Proof.MlDsa.PPC64LE.Pack.Unpack
meta import VerifiedGarbage.Proof.MlDsa.PPC64LE.Sample.Pro
meta import VerifiedGarbage.Proof.MlDsa.PPC64LE.Sign.Decode
meta import VerifiedGarbage.Proof.MlDsa.Sign.Iter
meta import VerifiedGarbage.Proof.MlDsa.Sign.Mem
meta import VerifiedGarbage.Proof.MlKem.KPke
meta import VerifiedGarbage.Proof.MlKem.Mem
meta import VerifiedGarbage.Proof.MlKem.PPC64LE.Add
meta import VerifiedGarbage.Proof.MlKem.PPC64LE.PairCT
meta import VerifiedGarbage.Proof.MlKem.PPC64LE.Prf
meta import VerifiedGarbage.Proof.MlKem.PPC64LE.Sample

/-!
# ML-DSA on PPC64LE: `vg_mldsa_expand_mask_x2_{17,19}`

`vg_mldsa_expand_mask_from_g`'s contract (`kFrom g`): from the first 680
bytes of SHAKE256 of the seed, already at `scratch + 840`, the polynomial of
`ExpandMask` for `γ₁ = 2^g` (`maskOf`), by the loop of `BitUnpack`
(`body_ok`); so the sampler of ML-KEM's two-stream function that it is
(`maskF`), whose contract with the seeds secret is that function's
(`kPairS`). It reads the stream and writes the output only at addresses of
the pointers, so it is constant time with the pointers public, whatever the
seeds.
-/

@[expose] public section

namespace VG.Proof.MlDsa.PPC64LE.Sample.MaskPair

open VG VG.PPC64LE
open VG.Proof.MlKem.PPC64LE (mkK mkK_ok regsEq)
open VG.Proof.MlKem.PPC64LE.Pair (FromFn FromCT FPre FB kPairS kPairS_ok kPairS_ct out)
open VG.Proof.MlKem.PPC64LE.Sample (S A)
open VG.Impl.MlDsa.PPC64LE.Pack (unpackLoop buFin loadB)
open VG.Proof.MlDsa.PPC64LE.Pack (RB loadBVal loadB_ok Shape loopRegs)
open VG.Impl.Sha3.PPC64LE.Stream (mov)
open VG.Spec.MlDsa (H toRq bitUnpack bitlen)
open VG.Proof.MlDsa (PolyIs)
open VG.Spec.Sha3 (bytesAt)

/-- The polynomial of `ExpandMask` of the seed `B` for `γ₁ = 2^g`, as
`expandMaskContract` states it. -/
def maskOf (g : Nat) (B : List Byte) : Spec.MlDsa.Poly :=
  toRq (bitUnpack (H B (32 * (1 + bitlen (2 ^ g - 1)))) (2 ^ g - 1) (2 ^ g))

/-- SHAKE256 is the stream with the wide seeds. -/
theorem out_true (B : List Byte) (ℓ : Nat) : out true B ℓ = H B ℓ := rfl

/-- `vg_mldsa_expand_mask_from_g`'s contract. -/
def kFrom (g : Nat) : Contract isa := mkK
  (fun s => FPre true s ∧ bytesAt s.mem (S s + BitVec.ofNat 64 840) 680 = out true (FB true s) 680)
  (fun s₀ s => s.gpr .r3 = 1 ∧ PolyIs s.mem (A s₀) (maskOf g (FB true s₀)))
  (fun a b => regsEq [.r3, .r4, .r5] a b)

theorem preserved_not_loop : ∀ r ∈ preserved, r ∉ loopRegs := by decide

/-- The narrowed regions: the stream's `32 d` bytes and the output. -/
abbrev nRd (d : Nat) (s₀ : State) : List Region := [⟨S s₀ + BitVec.ofNat 64 840, 32 * d⟩]
abbrev nWr (s₀ : State) : List Region := [Proof.MlKem.polyRegion (A s₀)]

/-- The function, for `b = Bv`, the fields of `d` bits. -/
theorem body_ok {Bv d c nb : Nat} (hs : Shape d c nb) (hB19 : Bv ≤ 2 ^ 19) (hd : bitlen (Bv - 1 + Bv) = d)
    (h32 : 32 * d ≤ 680) (hl : loadBVal Bv = BitVec.ofNat 64 Bv) {s₀ : State} (hp : FPre true s₀)
    (hb : bytesAt s₀.mem (S s₀ + BitVec.ofNat 64 840) 680 = H (FB true s₀) 680) :
    WP isa (.seq (.block (([.addi .r10 .r5 840, mov .r11 .r4] : List Instr) ++ Impl.MlDsa.PPC64LE.Pack.loadQ ++
        loadB .r4 Bv)) (.seq (unpackLoop buFin d c nb) (.block [.li .r3 1]))) s₀ fun s =>
      (∀ r ∈ preserved, s.gpr r = s₀.gpr r) ∧ s.sp = s₀.sp ∧ s.gpr .r3 = 1 ∧
        PolyIs s.mem (A s₀) (toRq (bitUnpack (H (FB true s₀) (32 * d)) (Bv - 1) Bv)) := by
  suffices H' : WP isa (.seq (.block (([.addi .r10 .r5 840, mov .r11 .r4] : List Instr) ++
      Impl.MlDsa.PPC64LE.Pack.loadQ ++ loadB .r4 Bv)) (.seq (unpackLoop buFin d c nb) (.block [.li .r3 1]))) s₀
      fun s => (∀ r ∈ preserved, s.gpr r = s₀.gpr r) ∧ s.gpr .r3 = 1 ∧
        PolyIs s.mem (A s₀) (toRq (bitUnpack (H (FB true s₀) (32 * d)) (Bv - 1) Bv)) by
    obtain ⟨t, s', he, h1, h2, h3⟩ := H'
    exact ⟨t, s', he, h1, Exec.sp he, h2, h3⟩
  have hsub : Region.Sub ⟨S s₀ + BitVec.ofNat 64 840, 32 * d⟩ ⟨S s₀, 2048⟩ :=
    Offset.sub_base _ (by omega_using [h32])
  refine WP.narrow (rd := nRd d s₀) (wr := nWr s₀) (P := fun s => (∀ r ∈ preserved, s.gpr r = s₀.gpr r) ∧
      s.gpr .r3 = 1 ∧ PolyIs s.mem (A s₀) (toRq (bitUnpack (H (FB true s₀) (32 * d)) (Bv - 1) Bv))) ?_ ?_ ?_
    (fun s' _ _ _ _ hq => by
      simp only [State.withRegions_gpr, State.withRegions_mem] at hq
      exact hq) (by unfold unpackLoop; rfl)
  rotate_left
  · refine Covers.of_sub fun r hr => ?_
    simp only [nRd, nWr, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨⟨S s₀, 2048⟩, List.mem_append_right _ (by rw [hp.wr]; simp), 840, rfl,
        by show 840 + 32 * d ≤ 2048; omega_using [h32]⟩
    · exact ⟨Proof.MlKem.polyRegion (A s₀), List.mem_append_right _ (by rw [hp.wr]; simp), 0,
        (BitVec.add_zero _).symm, by simp⟩
  · refine Covers.of_sub fun r hr => ?_
    rw [List.mem_singleton] at hr
    subst hr
    exact ⟨Proof.MlKem.polyRegion (A s₀), by rw [hp.wr]; simp, 0, (BitVec.add_zero _).symm, by simp⟩
  have g4 : (s₀.withRegions (nRd d s₀) (nWr s₀)).gpr .r4 = A s₀ := rfl
  have g5 : (s₀.withRegions (nRd d s₀) (nWr s₀)).gpr .r5 = S s₀ := rfl
  have hk : WP isa (.block (([.addi .r10 .r5 840, mov .r11 .r4] : List Instr) ++
      Impl.MlDsa.PPC64LE.Pack.loadQ)) (s₀.withRegions (nRd d s₀) (nWr s₀)) fun s' =>
      s'.gpr .r10 = S s₀ + BitVec.ofNat 64 840 ∧ s'.gpr .r11 = A s₀ ∧ s'.gpr .r7 = BitVec.ofNat 64 8380417 ∧
      (∀ r ∈ preserved, s'.gpr r = s₀.gpr r) ∧ s'.mem = s₀.mem ∧ s'.rd = nRd d s₀ ∧ s'.wr = nWr s₀ := by
    prun [Impl.MlDsa.PPC64LE.Pack.loadQ, List.cons_append, List.nil_append, exec_lis, exec_ori,
      VG.Proof.MlDsa.PPC64LE.Sample.loadQ_val, g4, g5, State.withRegions_gpr, State.withRegions_mem,
      State.withRegions_rd, State.withRegions_wr]
    simp only [true_and, and_true]
    intro r hr
    simp (disch := decide) only [VG.Proof.MlKem.PPC64LE.Sample.gpr_write_pres hr, State.withRegions_gpr]
  refine WP.seq_iff.mpr ?_
  rw [WP.block_append_iff]
  refine WP.mono hk fun s₁ ⟨g10, g11, g7, gp, m, rd, wr⟩ => ?_
  refine WP.mono (loadB_ok .r4 hl s₁) fun s₂ ⟨⟨h4, m'⟩, k⟩ => ?_
  have e10 : s₂.gpr .r10 = S s₀ + BitVec.ofNat 64 840 := (k.gpr (by decide)).trans g10
  have e11 : s₂.gpr .r11 = A s₀ := (k.gpr (by decide)).trans g11
  refine WP.seq_iff.mpr (WP.mono (VG.Proof.MlDsa.PPC64LE.Pack.unpackLoop_buFin_ok (a := Bv - 1) hs hB19 hd
    ⟨h4, (k.gpr (by decide)).trans g7⟩ ?_ ?_ ?_) fun s₃ ⟨hpoly, _, k3⟩ => ?_)
  · rw [e10, k.2.1, rd]; simp
  · rw [e11, k.2.2, wr]; simp
  · rw [e10, e11]; exact (hp.a_s.sub_right hsub).symm
  have eb : bytesAt s₂.mem (s₂.gpr .r10) (32 * d) = H (FB true s₀) (32 * d) := by
    rw [m', m, e10, ← Proof.MlKem.bytesAt_take _ _ h32, hb, VG.Proof.MlDsa.Verify.H_take _ h32]
  rw [eb, e11] at hpoly
  refine wp_li (by decide) fun s₄ u => wp_nil ⟨fun r hr => ?_, u.gpr, by rw [u.mem]; exact hpoly⟩
  rw [u.other r (by rintro rfl; exact absurd hr (by decide)), k3.1 r (preserved_not_loop r hr),
    k.gpr (by rw [List.mem_singleton]; rintro rfl; exact absurd hr (by decide)), gp r hr]

/-- `γ₁`'s exponents. -/
abbrev GOk (g : Nat) : Prop := g = 17 ∨ g = 19

theorem kFrom_ok {g : Nat} (hg : GOk g) : ∀ s, (kFrom g).pre s →
    ∃ t s', Exec isa (Impl.MlDsa.PPC64LE.Sample.maskFrom g) s t s' ∧ abiPreserved s s' ∧ (kFrom g).post s s' := by
  intro s₀ ⟨hp, hb⟩
  rw [out_true] at hb
  rcases hg with rfl | rfl
  · obtain ⟨t, s', he, h1, h2, h3, h4⟩ := body_ok (Bv := 2 ^ 17) (d := 18) (c := 4) (nb := 9)
      (by constructor <;> decide) (by decide) (by decide) (by decide) (by decide) hp hb
    exact ⟨t, s', he, ⟨h1, h2, Exec.lr he rfl (by decide)⟩, h3, by
      rw [maskOf, show 32 * (1 + bitlen (2 ^ 17 - 1)) = 32 * 18 by decide]; exact h4⟩
  · obtain ⟨t, s', he, h1, h2, h3, h4⟩ := body_ok (Bv := 2 ^ 19) (d := 20) (c := 2) (nb := 5)
      (by constructor <;> decide) (by decide) (by decide) (by decide) (by decide) hp hb
    exact ⟨t, s', he, ⟨h1, h2, Exec.lr he rfl (by decide)⟩, h3, by
      rw [maskOf, show 32 * (1 + bitlen (2 ^ 19 - 1)) = 32 * 20 by decide]; exact h4⟩

theorem from_sdepth {g : Nat} (hg : GOk g) : sdepth (Impl.MlDsa.PPC64LE.Sample.maskFrom g) ≤ 48 := by
  rcases hg with rfl | rfl <;> decide

/-- `vg_mldsa_expand_mask_from_g`, on five blocks of each stream. -/
def maskF (g : Nat) (hg : GOk g) : FromFn true where
  name := Impl.MlDsa.PPC64LE.Sample.maskFromName g
  code := Impl.MlDsa.PPC64LE.Sample.maskFrom g
  nb := 5
  nb_pos := by decide
  nb_le := by decide
  R _ r := r = 1
  P B m O := PolyIs m O (maskOf g B)
  P_frame hf hd h := Sign.polyIs_frame hf hd h
  k := kFrom g
  k_ok := kFrom_ok hg
  depth := from_sdepth hg
  view _ hp hb := ⟨hp, hb⟩
  post _ _ _ h := h

theorem kFrom_ct {g : Nat} (hg : GOk g) :
    ConstantTime isa (kFrom g).pre (kFrom g).pub (Impl.MlDsa.PPC64LE.Sample.maskFrom g) := by
  rcases hg with rfl | rfl
  · exact MlKem.PPC64LE.Add.ctRegs (k := kFrom _) [.r4, .r5] (fun _ _ h r hr => h.2 r (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; rcases hr with rfl | rfl <;> simp))
      (fun _ _ h => h.1) (by taint_decide)
  · exact MlKem.PPC64LE.Add.ctRegs (k := kFrom _) [.r4, .r5] (fun _ _ h r hr => h.2 r (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; rcases hr with rfl | rfl <;> simp))
      (fun _ _ h => h.1) (by taint_decide)

theorem maskF_ct {g : Nat} (hg : GOk g) : FromCT (maskF g hg) fun _ _ => True :=
  ⟨kFrom_ct hg, fun _ _ hr _ => hr⟩

/-- `vg_mldsa_expand_mask_x2_g`'s contract: the polynomials of `ExpandMask`
of each seed, with the seeds secret. -/
abbrev kPair (g : Nat) (hg : GOk g) : Contract isa := kPairS (maskF g hg)

theorem kPair_ok {g : Nat} (hg : GOk g) : ∀ s, (kPair g hg).pre s →
    ∃ t s', Exec isa (Impl.MlDsa.PPC64LE.Sample.maskPair g) s t s' ∧ abiPreserved s s' ∧ (kPair g hg).post s s' :=
  kPairS_ok (maskF g hg)

theorem kPair_ct {g : Nat} (hg : GOk g) :
    ConstantTime isa (kPair g hg).pre (kPair g hg).pub (Impl.MlDsa.PPC64LE.Sample.maskPair g) :=
  kPairS_ct (maskF_ct hg)

theorem pair_sdepth {g : Nat} (hg : GOk g) : sdepth (Impl.MlDsa.PPC64LE.Sample.maskPair g) ≤ 48 := by
  rcases hg with rfl | rfl <;> lit_decide

end VG.Proof.MlDsa.PPC64LE.Sample.MaskPair

end

/-! ### `MlDsa.PPC64LE.Sign.Commit`, which only this module used -/

section

/-!
# ML-DSA signing on PPC64LE: the commitment of an iteration

As on 32-bit ARM (`Proof/MlDsa/Arm/Sign/PhaseCCT.lean`). At the head of
iteration `t` of the loop (`IL`): what decoding left (`IK`), `κ = ℓt` in
`r27`, `814 - t` in `r25`, and the `t` iterations before rejected (within
`maxBounds`). Then `y[r]` from `ExpandMask(ρ″, κ + r)` and `ŷ[r] = NTT(y[r])`,
`w[i] = NTT⁻¹(∑_j Â[i, j] ŷ[j])`, `w1Encode(HighBits(w[i]))` at `W1`, and
`c̃ = H(μ ‖ w1Encode(w₁), λ/4)` at `CT` (`commit_piece`), each with the
polynomials done so far (`IC`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.PPC64LE.Sign

open VG VG.PPC64LE VG.Proof.MlKem.PPC64LE
open VG.Proof.MlDsa.PPC64LE.KeyGen (Site OkW ix tri lpa scrLen PtrIn Piece Two Rel2 rel_of taint31 polyIs_keepW
  bytes_keepW hashLay hashLay_ptr hashS hashS_tr pieceS ix_ne1 shake31)
open VG.Impl.MlDsa.PPC64LE.Sign
open VG.Impl.MlDsa.PPC64LE (copyW)
open VG.Impl.MlDsa.PPC64LE.KeyGen (seqR callAt Ptr Arg)
open VG.Impl.MlKem.PPC64LE (hash)
open VG.Spec.MlDsa
open VG.Proof.MlDsa.Sign (aF s1F s2F t0F yF yhF wF w1F ctF amat Rej)
open VG.Spec.Sha3 (bytesAt)

/-- A part of a region apart from `W` is apart from `W`. -/
theorem sepAll_sub {sz : List Nat} {i o l o' l' : Nat} {W : List (Nat × Nat × Nat)} (h : sepAll sz (i, o, l) W = true)
    (h1 : o ≤ o') (h2 : o' + l' ≤ o + l) : sepAll sz (i, o', l') W = true :=
  List.all_eq_true.mpr fun w hw => by
    have := List.all_eq_true.mp h w hw
    obtain ⟨j, q, n⟩ := w
    simp only [sepB, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at this ⊢
    omega_using [h1, h2, this]

/-- A family of polynomials in consecutive slots of `scratch`, apart from what
a part writes, is kept. -/
theorem fam_keep {L : Lay} {Wb : List Nat} (hL : OkW L Wb) (h0 : 0 ∈ Wb) {W : List (Nat × Nat × Nat)} {m m' : Mem}
    (hf : Frame (L.RL W) m m') {b n : Nat} (h : sepAll L.sizes (0, oP b, 1024 * n) W = true) {F : Nat → Poly}
    (hp : ∀ j < n, PolyIs m (L.A 0 (oP (b + j))) (F j)) : ∀ j < n, PolyIs m' (L.A 0 (oP (b + j))) (F j) :=
  fun j hj => polyIs_keepW hL hf (sepAll_sub h (by unfold oP; omega_using []) (by unfold oP; omega_using [hj])) h0 rfl (hp j hj)

/-! ## What decoding left -/

section
variable (p : Params)

/-- The slots of `h`, `y`, `ŷ` and `w`. -/
abbrev yBase : Nat := 5 + p.k
abbrev yhBase : Nat := 5 + p.k + p.ℓ
abbrev wBase : Nat := 5 + p.k + 2 * p.ℓ

/-- The number of slots from `ŝ₁` to the end of `Â`. -/
abbrev nSec : Nat := p.ℓ + 2 * p.k + p.k * p.ℓ

/-- `Â[i, j]`, within `maxBounds`. -/
abbrev Am (σ : State) (i j : Nat) : Poly := aF maxBounds.rejNTT (rhoOf p σ) i j

/-- `y[r]`, `ŷ[r]`, `w[i]` and `c̃` of the iteration with counter `κ`. -/
abbrev Yv (σ : State) (κ r : Nat) : Poly := toRq (yF p (rppOf p σ) κ r)
abbrev YHv (σ : State) (κ r : Nat) : Poly := yhF p (rppOf p σ) κ r
abbrev Wv (σ : State) (κ i : Nat) : Poly := wF p (Am p σ) (rppOf p σ) κ i
abbrev CTv (σ : State) (κ : Nat) : List Byte := ctF p (Am p σ) (muOf σ) (rppOf p σ) κ

/-- The iterations before `t` were rejected, within `maxBounds`. -/
abbrev RejT (σ : State) (t : Nat) : Prop :=
  Rej p (amat p (Am p σ)) ((List.range p.ℓ).map (S1v p σ)) ((List.range p.k).map (S2v p σ))
    ((List.range p.k).map (T0v p σ)) (muOf σ) (rppOf p σ) maxBounds 0 t

end

/-- What decoding left: `Â`, `ρ″`, `ŝ₁`, `ŝ₂` and `t̂₀`. -/
structure IK (p : Params) (STK : Nat) (σ s : State) : Prop where
  sc : SC2 p STK σ s
  ok : ∀ e < p.k * p.ℓ, (rejNTTPoly maxBounds.rejNTT (seedE p σ e)).isSome
  A : ∀ e < p.k * p.ℓ, PolyIs s.mem ((slay2 p STK σ).A 0 (oP (aBase p + e))) (aVal p σ e)
  rpp : bytesAt s.mem ((slay2 p STK σ).A 0 oMS) 64 = rppOf p σ
  s1 : ∀ r < p.ℓ, PolyIs s.mem ((slay2 p STK σ).A 0 (oP (s1Base p + r))) (S1v p σ r)
  s2 : ∀ i < p.k, PolyIs s.mem ((slay2 p STK σ).A 0 (oP (s2Base p + i))) (S2v p σ i)
  t0 : ∀ i < p.k, PolyIs s.mem ((slay2 p STK σ).A 0 (oP (t0Base p + i))) (T0v p σ i)

theorem ID.ik {p : Params} {STK : Nat} {σ s : State} (h : ID p STK σ p.ℓ p.k p.k s) : IK p STK σ s :=
  ⟨h.sc, h.ok, h.A, h.rpp, h.s1, h.s2, h.t0⟩

/-- A part that writes `W`, apart from `ŝ₁`…`Â` and `ρ″`, keeps `IK`. -/
def ikChk (p : Params) (STK : Nat) (W : List (Nat × Nat × Nat)) : Bool :=
  sc2Chk p STK W && sepAll [scrLen p, STK, p.skLen, 64, p.sigLen] (0, oP (s1Base p), 1024 * nSec p) W &&
    sepAll [scrLen p, STK, p.skLen, 64, p.sigLen] (0, oMS, 64) W

theorem IK.keep {p : Params} {STK : Nat} {σ s s' : State} (h : IK p STK σ s) {W : List (Nat × Nat × Nat)}
    (hk : Kept ((slay2 p STK σ).RL W) s s') (hc : ikChk p STK W = true) : IK p STK σ s' := by
  simp only [ikChk, Bool.and_eq_true] at hc
  obtain ⟨⟨c1, c2⟩, c3⟩ := hc
  have hL := h.sc.site.ok
  have hb : ∀ {b n : Nat}, s1Base p ≤ b → b + n ≤ s1Base p + nSec p →
      sepAll (slay2 p STK σ).sizes (0, oP b, 1024 * n) W = true := fun {b n} h1 h2 =>
    sepAll_sub c2 (by unfold oP; omega_using [h1]) (by unfold oP; omega_using [h2])
  have h0 : 0 ∈ sWb2 := by decide
  refine ⟨h.sc.keep hk c1, h.ok, ?_, by rw [bytes_keepW hL hk.frame c3 h0 (by decide)]; exact h.rpp,
    fam_keep hL h0 hk.frame (hb (Nat.le_refl _) (by simp only [nSec]; omega_using [])) h.s1,
    fam_keep hL h0 hk.frame (hb (by simp only [s1Base, s2Base]; omega_using []) (by simp only [s1Base, s2Base, nSec]; omega_using [])) h.s2,
    fam_keep hL h0 hk.frame (hb (by simp only [s1Base, t0Base]; omega_using []) (by simp only [s1Base, t0Base, nSec]; omega_using [])) h.t0⟩
  exact fam_keep hL h0 hk.frame (hb (by simp only [s1Base, aBase]; omega_using []) (by simp only [aBase, s1Base, nSec]; omega_using [])) h.A

/-! ## The head of an iteration -/

/-- The head of iteration `t`. -/
structure IL (p : Params) (STK : Nat) (σ : State) (t : Nat) (s : State) : Prop where
  k : IK p STK σ s
  r27 : s.gpr .r27 = BitVec.ofNat 64 (p.ℓ * t)
  r25 : s.gpr .r25 = BitVec.ofNat 64 (814 - t)
  t_lt : t < 814
  rej : RejT p σ t

/-- Iteration `t`, with the first `ny` polynomials of `y`, `nyh` of `ŷ`, `nw`
of `w`, and the encodings of `nh` of `w₁` at `W1`. -/
structure IC (p : Params) (STK : Nat) (σ : State) (t ny nyh nw nh : Nat) (s : State) : Prop where
  l : IL p STK σ t s
  y : ∀ r < ny, PolyIs s.mem ((slay2 p STK σ).A 0 (oP (yBase p + r))) (Yv p σ (p.ℓ * t) r)
  yh : ∀ r < nyh, PolyIs s.mem ((slay2 p STK σ).A 0 (oP (yhBase p + r))) (YHv p σ (p.ℓ * t) r)
  w : ∀ i < nw, PolyIs s.mem ((slay2 p STK σ).A 0 (oP (wBase p + i))) (Wv p σ (p.ℓ * t) i)
  w1 : bytesAt s.mem ((slay2 p STK σ).A 0 oW1) (w1Len p * nh) =
    (List.range nh).flatMap fun j => simpleBitPack (w1F p (Am p σ) (rppOf p σ) (p.ℓ * t) j) (w1Max p)
  w1b : w1Len p * nh ≤ 1024

/-- A part that writes `W` keeps `IC`. -/
def icChk (p : Params) (STK : Nat) (W : List (Nat × Nat × Nat)) (ny nyh nw nh : Nat) : Bool :=
  ikChk p STK W && sepAll [scrLen p, STK, p.skLen, 64, p.sigLen] (0, oP (yBase p), 1024 * ny) W &&
    sepAll [scrLen p, STK, p.skLen, 64, p.sigLen] (0, oP (yhBase p), 1024 * nyh) W &&
    sepAll [scrLen p, STK, p.skLen, 64, p.sigLen] (0, oP (wBase p), 1024 * nw) W &&
    sepAll [scrLen p, STK, p.skLen, 64, p.sigLen] (0, oW1, w1Len p * nh) W

theorem IC.keep {p : Params} {STK : Nat} {σ : State} {t ny nyh nw nh : Nat} {s s' : State}
    (h : IC p STK σ t ny nyh nw nh s) {W : List (Nat × Nat × Nat)} (hk : Kept ((slay2 p STK σ).RL W) s s')
    (hc : icChk p STK W ny nyh nw nh = true) (h25 : s'.gpr .r25 = s.gpr .r25) (h27 : s'.gpr .r27 = s.gpr .r27) :
    IC p STK σ t ny nyh nw nh s' := by
  simp only [icChk, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨c0, c1⟩, c2⟩, c3⟩, c4⟩ := hc
  have hL := h.l.k.sc.site.ok
  have h0 : 0 ∈ sWb2 := by decide
  have hw1 : w1Len p * nh ≤ 2 ^ 64 := by have := h.w1b; omega_using [this]
  exact ⟨⟨h.l.k.keep hk c0, h27.trans h.l.r27, h25.trans h.l.r25, h.l.t_lt, h.l.rej⟩,
    fam_keep hL h0 hk.frame c1 h.y, fam_keep hL h0 hk.frame c2 h.yh, fam_keep hL h0 hk.frame c3 h.w,
    by rw [bytes_keepW hL hk.frame c4 h0 hw1]; exact h.w1, h.w1b⟩

/-! ## `κ + r` -/

theorem integerToBytes_two (x : Nat) : integerToBytes x 2 = [BitVec.ofNat 8 x, BitVec.ofNat 8 (x / 256)] := by
  simp [integerToBytes, List.range_succ]

theorem kappa_bytes {x : Nat} (hx : x < 2 ^ 16) :
    [(BitVec.ofNat 64 x).setWidth 8, (BitVec.ofNat 64 x >>> 8).setWidth 8] = integerToBytes x 2 := by
  rw [integerToBytes_two]
  congr 1
  · apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  · congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]
    omega

theorem add_one_ne (a : Addr) : a ≠ a + 1 := by
  intro h
  have := congrArg BitVec.toNat h
  have ha := a.isLt
  rw [BitVec.toNat_add] at this
  have e1 : (1 : BitVec 64).toNat = 1 := rfl
  rw [e1] at this
  omega_using [this]

theorem bytes2_write (m : Mem) (a : Addr) (v w : Byte) :
    bytesAt ((m.writeW a v).writeW (a + 1) w) a 2 = [v, w] := by
  show [((m.writeW a v).writeW (a + 1) w) (a + BitVec.ofNat 64 0),
    ((m.writeW a v).writeW (a + 1) w) (a + BitVec.ofNat 64 1)] = _
  have e0 : a + BitVec.ofNat 64 0 = a := BitVec.add_zero a
  have e1 : a + BitVec.ofNat 64 1 = a + 1 := rfl
  rw [e0, e1, VG.WriteBytes.writeW8_apply, VG.WriteBytes.writeW8_apply, VG.Proof.MlDsa.KeyGen.ifn (add_one_ne a),
    VG.Proof.MlDsa.KeyGen.ifp rfl, VG.WriteBytes.writeW8_apply, VG.Proof.MlDsa.KeyGen.ifp rfl]

section
variable {p : Params} (hF : SFacts p) {STK : Nat}
include hF

theorem setKappa_ok {σ s : State} {t ny nyh nw nh r : Nat} (h : IC p STK σ t ny nyh nw nh s) (hr : r < p.ℓ)
    (hc : icChk p STK [tri (sc (oMS + 64)) 2] ny nyh nw nh = true) :
    WP isa (.block (setKappa r)) s fun s' => IC p STK σ t ny nyh nw nh s' ∧
      bytesAt s'.mem ((slay2 p STK σ).A 0 (oMS + 64)) 2 = integerToBytes (p.ℓ * t + r) 2 := by
  have hl := hF.l
  have ht := h.l.t_lt
  have hs := h.l.k.sc.site
  have g31 : s.gpr .r31 = sScr σ := hs.r31
  have i64 : InRegions s.wr (sScr σ + BitVec.ofNat 64 (oMS + 64)) 1 :=
    hs.cwE (q := sc (oMS + 64)) (l := 1) ⟨sptr_ok rfl (by decide), by ssep hF⟩ (by decide) _ _
      ⟨_, List.mem_singleton_self _, Region.contains_self _ _⟩
  have i65 : InRegions s.wr (sScr σ + BitVec.ofNat 64 (oMS + 65)) 1 :=
    hs.cwE (q := sc (oMS + 65)) (l := 1) ⟨sptr_ok rfl (by decide), by ssep hF⟩ (by decide) _ _
      ⟨_, List.mem_singleton_self _, Region.contains_self _ _⟩
  have hmv : WP isa (.block (setKappa r)) s fun s' =>
      (∀ r ∈ preserved, s'.gpr r = s.gpr r) ∧
      s'.mem = (s.mem.writeW (sScr σ + BitVec.ofNat 64 (oMS + 64)) ((s.gpr .r27 + BitVec.ofNat 64 r).setWidth 8)).writeW
        (sScr σ + BitVec.ofNat 64 (oMS + 65)) (((s.gpr .r27 + BitVec.ofNat 64 r) >>> 8).setWidth 8) ∧
      s'.rd = s.rd ∧ s'.wr = s.wr ∧ s'.sp = s.sp := by
    have hr' : r < 2 ^ 15 := by omega_using [hr, hl]
    have o64 : oMS + 64 < 2 ^ 15 := by decide
    have o65 : oMS + 65 < 2 ^ 15 := by decide
    have hn : Reg.r31 ≠ Reg.r0 := by decide
    simp only [← g31] at i64 i65 ⊢
    prun [setKappa, exec_stb, hn, hr', o64, o65, i64, i65]
    and_intros
    all_goals first
      | exact trivial
      | rfl
      | (intro r hr
         have h0 : r ≠ .r3 := by rintro rfl; simp [preserved] at hr
         simp only [RegUpd.gpr_write, h0, ite_false])
  refine WP.mono hmv fun s' ⟨cs, m, rd, wr, sp⟩ => ?_
  have e65 : sScr σ + BitVec.ofNat 64 (oMS + 65) = sScr σ + BitVec.ofNat 64 (oMS + 64) + 1 := by
    rw [BitVec.add_assoc]; rfl
  have hk : Kept ((slay2 p STK σ).RL [tri (sc (oMS + 64)) 2]) s s' := by
    refine ⟨cs, sp, rd, wr, ?_⟩
    rw [m]
    exact ((Frame.refl _ _).writeW (List.mem_singleton_self _) _
      (VG.Offset.contains (sScr σ) (Nat.le_refl _) (by decide) (by decide))).writeW (List.mem_singleton_self _) _
      (VG.Offset.contains (sScr σ) (by decide) (by decide) (by decide))
  refine ⟨h.keep hk hc (cs .r25 (by decide)) (cs .r27 (by decide)), ?_⟩
  have hx : p.ℓ * t + r < 2 ^ 16 := by
    have := Nat.mul_le_mul_left p.ℓ (show t ≤ 813 by omega_using [ht]); omega_using [hr, hl, this]
  show bytesAt s'.mem (sScr σ + BitVec.ofNat 64 (oMS + 64)) 2 = _
  rw [m, e65, bytes2_write, h.l.r27, ← BitVec.ofNat_add, kappa_bytes hx]

end

/-! ## Copies of polynomials -/

/-- A polynomial (1024 bytes) copied by doublewords: what `copyS` says of a
copy by bytes. -/
theorem copyPS {L : Lay} {Wb : List Nat} {STK : Nat} {s : State} (hs : Site L Wb STK s) {sb db : Reg}
    {so dO : Nat} (ps : PtrIn L (sb, so) 1024) (pd : PtrIn L (db, dO) 1024) (wd : ix db ∈ Wb)
    (hse : so < 2 ^ 31) (hde : dO < 2 ^ 31) (hd : sepB L.sizes (tri (sb, so) 1024) (tri (db, dO) 1024) = true) :
    WP isa (copyW (sb, so) (db, dO) 128) s fun s' =>
      Kept (L.RL [tri (db, dO) 1024]) s s' ∧
        bytesAt s'.mem (lpa L (db, dO)) 1024 = bytesAt s.mem (lpa L (sb, so)) 1024 := by
  have hsb := KeyGen.baseReg_of ps.1
  have hdb := KeyGen.baseReg_of pd.1
  have cr := hs.crE ps
  have cw := hs.cwE pd wd
  have dj := hs.dE hd (.inr wd)
  have gs := hs.base hsb
  have gd := hs.base hdb
  refine WP.mono (copyW_ok (KeyGen.base_pres hsb) (KeyGen.base_pres hdb) hse hde (by decide) (by decide)
    (by rw [gs]; exact cr) (by rw [gd]; exact cw) (by rw [gs, gd]; exact dj)) fun s' ⟨k, b⟩ => ?_
  rw [gd] at k b
  rw [gs] at b
  exact ⟨k, b⟩

/-- Two runs of a copy of a polynomial within `scratch` leak the same. -/
theorem copyP_rel {p : Params} {STK : Nat} {I : State → State → Prop} (hI : ∀ σ s, I σ s → SC2 p STK σ s)
    {so dO : Nat} (hso : so < 2 ^ 31) (hdo : dO < 2 ^ 31) :
    RelCT isa (Rel2 (SPre p STK) (sPub p) I) (copyW (.r31, so) (.r31, dO) 128) fun _ _ => True :=
  rel_of (RelCT.exists_ fun σ => copyW_tr (by decide) (by decide) (by decide) hso hdo (by decide)
      (P := fun x y => Two (slay2 p STK σ) sWb2 STK x y) fun x y h =>
        ⟨h.2.2, h.r31 _ (List.mem_singleton_self _), h.r31 _ (List.mem_singleton_self _)⟩)
    fun σ₁ _ _ _ _ _ pub h₁ h₂ => ⟨σ₁, sc2_twoL pub (hI _ _ h₁) (hI _ _ h₂)⟩

/-! ## Taint checks for any offsets -/

theorem setKappa_taint (r : Nat) : (VG.PPC64LE.taint.check (Taint.ofRegs [.r31]) (.block (setKappa r))
    (VG.Taint.hintOf VG.PPC64LE.taint (Taint.ofRegs [.r31]) (.block (setKappa 0)))).isSome = true := rfl

/-! ## `vg_mldsa_expand_mask_x2_g` on the buffers of a `Site`

As `r2_ok` and `r2_tr` (`KeyGen/CallPair.lean`), for the two-stream
`ExpandMask`: its seeds are `ρ″ ‖ r7` and `ρ″ ‖ r8` (two bytes each, the
indices set before the call), and its public data are the pointers only. -/

section
variable {L : Lay} {Wb : List Nat} {STK : Nat} {rho a0 a1 w : Ptr}

abbrev m2Args (rho a0 a1 w : Ptr) : List (Reg × Arg) := [(.r3, .ptr rho), (.r4, .ptr a0), (.r5, .ptr a1), (.r6, .ptr w)]
abbrev m2Rd (L : Lay) (rho : Ptr) : List Region := [L.R (ix rho.1) rho.2 64]
abbrev m2Wr (L : Lay) (a0 a1 w : Ptr) : List Region :=
  [L.R (ix a0.1) a0.2 1024, L.R (ix a1.1) a1.2 1024, L.R (ix w.1) w.2 4816]

/-- The facts `vg_mldsa_expand_mask_x2_g` needs of its pointers. -/
structure M2Ok (L : Lay) (Wb : List Nat) (rho a0 a1 w : Ptr) : Prop where
  pr : PtrIn L rho 64
  p0 : PtrIn L a0 1024
  p1 : PtrIn L a1 1024
  pw : PtrIn L w 4816
  w0 : ix a0.1 ∈ Wb
  w1 : ix a1.1 ∈ Wb
  ww : ix w.1 ∈ Wb
  d1 : sepB L.sizes (tri rho 64) (tri a0 1024) = true
  d2 : sepB L.sizes (tri rho 64) (tri a1 1024) = true
  d3 : sepB L.sizes (tri rho 64) (tri w 4816) = true
  d4 : sepB L.sizes (tri a0 1024) (tri a1 1024) = true
  d5 : sepB L.sizes (tri a0 1024) (tri w 4816) = true
  d6 : sepB L.sizes (tri a1 1024) (tri w 4816) = true

theorem M2Ok.hg (m : M2Ok L Wb rho a0 a1 w) : KeyGen.glueOk (m2Args rho a0 a1 w) = true := by
  simp [KeyGen.glueOk, KeyGen.argReg, m.pr.1, m.p0.1, m.p1.1, m.pw.1]

theorem m2Args_nodup : ((m2Args rho a0 a1 w).map Prod.fst).Nodup := by
  simp only [List.map_cons, List.map_nil]; decide

theorem m2_vg {s : State} (hs : Site L Wb STK s) (m : M2Ok L Wb rho a0 a1 w) (rd wr : List Region) :
    (KeyGen.view (KeyGen.glueSt s (m2Args rho a0 a1 w)) rd wr).gpr .r3 = lpa L rho ∧
    (KeyGen.view (KeyGen.glueSt s (m2Args rho a0 a1 w)) rd wr).gpr .r4 = lpa L a0 ∧
    (KeyGen.view (KeyGen.glueSt s (m2Args rho a0 a1 w)) rd wr).gpr .r5 = lpa L a1 ∧
    (KeyGen.view (KeyGen.glueSt s (m2Args rho a0 a1 w)) rd wr).gpr .r6 = lpa L w ∧
    (KeyGen.view (KeyGen.glueSt s (m2Args rho a0 a1 w)) rd wr).gpr .r7 = s.gpr .r7 ∧
    (KeyGen.view (KeyGen.glueSt s (m2Args rho a0 a1 w)) rd wr).gpr .r8 = s.gpr .r8 :=
  ⟨hs.vG m.hg m2Args_nodup (by simp) m.pr.1 (by decide) _ _, hs.vG m.hg m2Args_nodup (by simp) m.p0.1 (by decide) _ _,
    hs.vG m.hg m2Args_nodup (by simp) m.p1.1 (by decide) _ _, hs.vG m.hg m2Args_nodup (by simp) m.pw.1 (by decide) _ _,
    by rw [KeyGen.view_gpr _ _ _ (by decide), KeyGen.glueSt_gpr' _ (by simp)],
    by rw [KeyGen.view_gpr _ _ _ (by decide), KeyGen.glueSt_gpr' _ (by simp)]⟩

theorem m2_cov {s : State} (hs : Site L Wb STK s) (m : M2Ok L Wb rho a0 a1 w) :
    Covers (m2Rd L rho ++ m2Wr L a0 a1 w) (s.rd ++ s.wr) ∧ Covers (m2Wr L a0 a1 w) s.wr :=
  ⟨Covers.append_left (Covers.cons (hs.crE m.pr) Covers.nil)
    (Covers.right (Covers.cons (hs.cwE m.p0 m.w0) (Covers.cons (hs.cwE m.p1 m.w1)
      (Covers.cons (hs.cwE m.pw m.ww) Covers.nil)))),
    Covers.cons (hs.cwE m.p0 m.w0) (Covers.cons (hs.cwE m.p1 m.w1) (Covers.cons (hs.cwE m.pw m.ww) Covers.nil))⟩

theorem m2_preS {g : Nat} (hg : Sample.MaskPair.GOk g) {s : State} (hs : Site L Wb STK s) (m : M2Ok L Wb rho a0 a1 w)
    (h7 : (s.gpr .r7).toNat < 65536) (h8 : (s.gpr .r8).toNat < 65536) :
    (Sample.MaskPair.kPair g hg).pre (KeyGen.view (KeyGen.glueSt s (m2Args rho a0 a1 w)) (m2Rd L rho) (m2Wr L a0 a1 w)) := by
  have hsp := KeyGen.view_glue_sp s (m2Args rho a0 a1 w) (m2Rd L rho) (m2Wr L a0 a1 w)
  obtain ⟨g3, g4, g5, g6, g7, g8⟩ := m2_vg hs m (m2Rd L rho) (m2Wr L a0 a1 w)
  have h48 := hs.s48
  refine ⟨by rw [hsp]; exact Nat.le_trans h48 hs.spk, by simp only [Pair.RHO, Impl.MlKem.PPC64LE.Pair.sw, g3]; rfl,
    by simp only [Pair.O0, Pair.O1, Pair.S, Impl.MlKem.PPC64LE.Pair.size, Impl.MlKem.PPC64LE.Pair.sw, g4, g5, g6]; rfl,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [Pair.RHO, Pair.O0, Pair.O1, Pair.S, Pair.STK, Impl.MlKem.PPC64LE.Pair.size, Impl.MlKem.PPC64LE.Pair.sw,
      g3, g4, g5, g6, g7, g8, Proof.MlKem.polyRegion, ite_true, Nat.reduceMul, Nat.reduceAdd]
  · exact hs.dE m.d1 (.inr m.w0)
  · exact hs.dE m.d2 (.inr m.w1)
  · exact hs.dE m.d3 (.inr m.ww)
  · exact hs.dE m.d4 (.inl m.w0)
  · exact hs.dE m.d5 (.inl m.w0)
  · exact hs.dE m.d6 (.inl m.w1)
  · exact hs.kE m.pr h48 hsp
  · exact hs.kE m.p0 h48 hsp
  · exact hs.kE m.p1 h48 hsp
  · exact hs.kE m.pw h48 hsp
  · exact hs.fitE m.pr (by decide)
  · exact hs.fitE m.p0 (by decide)
  · exact hs.fitE m.p1 (by decide)
  · exact hs.fitE m.pw (by decide)
  · exact h7
  · exact h8

/-- The seed `ρ″ ‖ x`, the index in two bytes. -/
abbrev seed2 (m : Mem) (rho : Addr) (x : BitVec 64) : List Byte := bytesAt m rho 64 ++ [x.setWidth 8, (x >>> 8).setWidth 8]

theorem m2_B {s : State} (hs : Site L Wb STK s) (m : M2Ok L Wb rho a0 a1 w) (rd wr : List Region) :
    Pair.B true (KeyGen.view (KeyGen.glueSt s (m2Args rho a0 a1 w)) rd wr) 0 = seed2 s.mem (lpa L rho) (s.gpr .r7) ∧
    Pair.B true (KeyGen.view (KeyGen.glueSt s (m2Args rho a0 a1 w)) rd wr) 1 = seed2 s.mem (lpa L rho) (s.gpr .r8) := by
  obtain ⟨g3, -, -, -, g7, g8⟩ := m2_vg hs m rd wr
  simp only [Pair.B, Pair.idx, Pair.RHO, Impl.MlKem.PPC64LE.Pair.sw, g3, g7, g8, KeyGen.view_glue_mem, ite_true,
    show (1 : Nat) ≠ 0 by decide, ite_false, Nat.reduceMul]
  and_intros <;> first | trivial | rfl

theorem m2_ok {g : Nat} (hg : Sample.MaskPair.GOk g) {s : State} (hs : Site L Wb STK s) (m : M2Ok L Wb rho a0 a1 w)
    (h7 : (s.gpr .r7).toNat < 65536) (h8 : (s.gpr .r8).toNat < 65536) {name : String} {Q : State → Prop}
    (hQ : ∀ s', Kept (L.RL [tri a0 1024, tri a1 1024, tri w 4816, (1, 0, STK)]) s s' →
      PolyIs s'.mem (lpa L a0) (Sample.MaskPair.maskOf g (seed2 s.mem (lpa L rho) (s.gpr .r7))) →
      PolyIs s'.mem (lpa L a1) (Sample.MaskPair.maskOf g (seed2 s.mem (lpa L rho) (s.gpr .r8))) → Q s') :
    WP isa (callAt name (Impl.MlDsa.PPC64LE.Sample.maskPair g) (m2Args rho a0 a1 w)) s Q := by
  obtain ⟨c1, c2⟩ := m2_cov hs m
  refine KeyGen.callV (Sample.MaskPair.kPair_ok hg) (hs.depth (Sample.MaskPair.pair_sdepth hg) hs.s48) m.hg
    (m2_preS hg hs m h7 h8) c1 c2 fun s' hk hp =>
      hQ s' (hs.keptW [tri a0 1024, tri a1 1024, tri w 4816] (Nat.le_trans (Sample.MaskPair.pair_sdepth hg) hs.s48) hk)
        ?_ ?_
  all_goals
    obtain ⟨-, g4, g5, -⟩ := m2_vg hs m (m2Rd L rho) (m2Wr L a0 a1 w)
    obtain ⟨b0, b1⟩ := m2_B hs m (m2Rd L rho) (m2Wr L a0 a1 w)
    obtain ⟨-, -, p0, p1⟩ := hp
    simp only [Pair.O0, Pair.O1, g4, g5, b0, b1, State.withRegions_mem] at p0 p1
  exacts [p0, p1]

theorem m2_tr {g : Nat} (hg : Sample.MaskPair.GOk g) (m : M2Ok L Wb rho a0 a1 w) {name : String}
    {P : State → State → Prop}
    (hP : ∀ x y, P x y → Site L Wb STK x ∧ Site L Wb STK y ∧ x.sp = y.sp ∧ (x.gpr .r7).toNat < 65536 ∧
      (x.gpr .r8).toNat < 65536 ∧ (y.gpr .r7).toNat < 65536 ∧ (y.gpr .r8).toNat < 65536) :
    RelCT isa P (callAt name (Impl.MlDsa.PPC64LE.Sample.maskPair g) (m2Args rho a0 a1 w)) fun _ _ => True := by
  refine KeyGen.callV_tr (Sample.MaskPair.kPair_ok hg) (Sample.MaskPair.kPair_ct hg) m.hg fun x y hxy => ?_
  obtain ⟨hx, hy, hsp, x7, x8, y7, y8⟩ := hP x y hxy
  obtain ⟨gx3, gx4, gx5, gx6, -⟩ := m2_vg hx m (m2Rd L rho) (m2Wr L a0 a1 w)
  obtain ⟨gy3, gy4, gy5, gy6, -⟩ := m2_vg hy m (m2Rd L rho) (m2Wr L a0 a1 w)
  refine ⟨m2Rd L rho, m2Wr L a0 a1 w, m2_preS hg hx m x7 x8, m2_preS hg hy m y7 y8, ⟨?_, fun r hr => ?_⟩,
    (m2_cov hx m).1, (m2_cov hx m).2, (m2_cov hy m).1, (m2_cov hy m).2⟩
  · rw [KeyGen.view_glue_sp, KeyGen.view_glue_sp, hsp]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    exacts [gx3.trans gy3.symm, gx4.trans gy4.symm, gx5.trans gy5.symm, gx6.trans gy6.symm]

end

/-- The indices of a pair of `ExpandMask`s, `κ + a` and `κ + b`. -/
theorem idx2_ok (s : State) {a b : Nat} (ha : a < 2 ^ 15) (hb : b < 2 ^ 15) :
    WP isa (.block [.addi .r7 .r27 a, .addi .r8 .r27 b]) s fun s' =>
      (∀ r ∈ preserved, s'.gpr r = s.gpr r) ∧ s'.gpr .r7 = s.gpr .r27 + BitVec.ofNat 64 a ∧
      s'.gpr .r8 = s.gpr .r27 + BitVec.ofNat 64 b ∧ s'.mem = s.mem ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧ s'.sp = s.sp := by
  have hn : Reg.r27 ≠ Reg.r0 := by decide
  prun [hn, ha, hb]
  and_intros
  all_goals first
    | exact trivial
    | rfl
    | (intro r hr
       have h7 : r ≠ .r7 := by rintro rfl; simp [preserved] at hr
       have h8 : r ≠ .r8 := by rintro rfl; simp [preserved] at hr
       simp only [RegUpd.gpr_write, h7, h8, ite_false])
    | simp [RegUpd.gpr_write]

theorem idx2_taint (i : Nat) : (VG.PPC64LE.taint.check (Taint.ofRegs [.r31])
    (.block [.addi .r7 .r27 (2 * i), .addi .r8 .r27 (2 * i + 1)])
    (VG.Taint.hintOf VG.PPC64LE.taint (Taint.ofRegs [.r31]) (.block [.addi .r7 .r27 0, .addi .r8 .r27 1]))).isSome =
      true := rfl

/-! ## `y` and `ŷ`, two at a time -/

section
variable {p : Params} (hF : SFacts p)
include hF

theorem gOk : Sample.MaskPair.GOk (gOf p) := by
  unfold gOf; rcases hF.g1 with h | h <;> simp [h, Sample.MaskPair.GOk]

theorem pow_gOf : 2 ^ gOf p = p.γ₁ := by
  unfold gOf; rcases hF.g1 with h | h <;> simp [h]

/-- `vg_mldsa_expand_mask_x2_g`'s polynomial of a seed is `y[r]`. -/
theorem maskOf_eq (σ : State) (κ r : Nat) :
    Sample.MaskPair.maskOf (gOf p) (rppOf p σ ++ integerToBytes (κ + r) 2) = Yv p σ κ r := by
  simp only [Sample.MaskPair.maskOf, Yv, yF, pow_gOf hF]

end

/-! ## `y` and `ŷ` -/

section
variable {P : Prims} {S : Nat} (hP : SPrimsOk P S) {p : Params} (hF : SFacts p) {STK : Nat} (hS : S ≤ STK)
include hP hF hS

/-- `κ + r` written. -/
abbrev M1 (p : Params) (STK t r : Nat) (σ s : State) : Prop :=
  IC p STK σ t r r 0 0 s ∧ bytesAt s.mem ((slay2 p STK σ).A 0 (oMS + 64)) 2 = integerToBytes (p.ℓ * t + r) 2

/-- `y[r]` copied to `ŷ[r]`. -/
abbrev M3 (p : Params) (STK t n r : Nat) (σ s : State) : Prop :=
  IC p STK σ t n r 0 0 s ∧ PolyIs s.mem ((slay2 p STK σ).A 0 (oP (yhBase p + r))) (Yv p σ (p.ℓ * t) r)

omit hP hS in
theorem em_m {σ : State} {r : Nat} (hr : r < p.ℓ) :
    KeyGen.RbOk (slay2 p STK σ) sWb2 (sc oMS) (yP p r) (sc oPS) := by
  have hk := hF.k; have hl := hF.l; have hkl := hF.kl
  exact ⟨⟨sptr_ok rfl (by decide), by ssep hF⟩, ⟨sptr_ok rfl (by slt hF), by ssep hF⟩,
    ⟨sptr_ok rfl (by decide), by ssep hF⟩, show ix Reg.r31 ∈ sWb2 by decide, show ix Reg.r31 ∈ sWb2 by decide,
    by ssep hF, by ssep hF, by ssep hF⟩

omit hP hS in
theorem nty_m {σ : State} {r : Nat} (hr : r < p.ℓ) : KeyGen.IpOk (slay2 p STK σ) sWb2 (yhP p r) (sc oPS) := by
  have hk := hF.k; have hl := hF.l; have hkl := hF.kl
  exact ⟨⟨sptr_ok rfl (by slt hF), by ssep hF⟩, ⟨sptr_ok rfl (by decide), by ssep hF⟩,
    show ix Reg.r31 ∈ sWb2 by decide, show ix Reg.r31 ∈ sWb2 by decide, by ssep hF⟩

omit hP hS in
theorem kappa_piece {t r : Nat} (hr : r < p.ℓ) :
    SPiece p STK (fun σ s => IC p STK σ t r r 0 0 s) (M1 p STK t r) (.block (setKappa r)) := by
  have hk := hF.k; have hl := hF.l; have hkl := hF.kl
  exact ⟨fun σ s _ h => setKappa_ok hF h hr (by ssep hF [icChk, ikChk, sc2Chk, yBase, yhBase, wBase, s1Base, nSec]),
    srel2 (fun σ s h => h.l.k.sc) (setKappa_taint r)⟩

theorem mask_piece {t r : Nat} (hr : r < p.ℓ) :
    SPiece p STK (M1 p STK t r) (fun σ s => IC p STK σ t (r + 1) r 0 0 s) (maskAt P p.γ₁ (yP p r)) := by
  have hk := hF.k; have hl := hF.l; have hkl := hF.kl
  refine ⟨fun σ s _ ⟨h, hb⟩ => ?_, rel_of (RelCT.exists_ fun σ => KeyGen.em_tr hP.expandMask hS
    (em_m hF (σ := σ) hr) hF.g1 fun _ _ h => ⟨h.1, h.2.1, h.2.2⟩)
    fun σ₁ _ _ _ _ _ pub h₁ h₂ => ⟨σ₁, sc2_twoL pub h₁.1.l.k.sc h₂.1.l.k.sc⟩⟩
  unfold maskAt
  refine KeyGen.em_ok hP.expandMask h.l.k.sc.site hS (em_m hF hr) hF.g1 fun s' k' hq => ?_
  have I := h.keep k' (by ssep hF [icChk, ikChk, sc2Chk, yBase, yhBase, wBase, s1Base, nSec])
    (k'.cs .r25 (by decide)) (k'.cs .r27 (by decide))
  have hms : bytesAt s.mem (lpa (slay2 p STK σ) (sc oMS)) 66 = rppOf p σ ++ integerToBytes (p.ℓ * t + r) 2 := by
    have e2 : bytesAt s.mem ((slay2 p STK σ).A 0 oMS + BitVec.ofNat 64 64) 2 = integerToBytes (p.ℓ * t + r) 2 := by
      simp only [Lay.A, BitVec.add_assoc, ← BitVec.ofNat_add] at hb ⊢; exact hb
    show bytesAt s.mem ((slay2 p STK σ).A 0 oMS) (64 + 2) = _
    rw [Proof.MlKem.bytesAt_add, h.l.k.rpp, e2]
  rw [hms] at hq
  refine ⟨I.l, fun r' hr' => ?_, I.yh, I.w, I.w1, I.w1b⟩
  rcases (by omega_using [hr'] : r' < r ∨ r' = r) with h' | rfl
  exacts [I.y r' h', hq]

omit hP hS in
theorem copyY_piece {t n r : Nat} (hrn : r < n) (hn : n ≤ p.ℓ) :
    SPiece p STK (fun σ s => IC p STK σ t n r 0 0 s) (M3 p STK t n r)
      (copyW (.r31, oP (5 + p.k + r)) (.r31, oP (5 + p.k + p.ℓ + r)) 128) := by
  have hk := hF.k; have hl := hF.l; have hkl := hF.kl
  have hr : r < p.ℓ := by omega_using [hrn, hn]
  have h1 : oP (5 + p.k + r) < 2 ^ 31 := Nat.lt_of_lt_of_le (show _ < 32768 by slt hF) (by decide)
  have h2 : oP (5 + p.k + p.ℓ + r) < 2 ^ 31 := Nat.lt_of_lt_of_le (show _ < 32768 by slt hF) (by decide)
  refine ⟨fun σ s _ h => ?_, copyP_rel (fun σ s h => h.l.k.sc) h1 h2⟩
  refine WP.mono (copyPS h.l.k.sc.site (sb := .r31) (so := oP (5 + p.k + r)) (db := .r31)
    (dO := oP (5 + p.k + p.ℓ + r)) ⟨sptr_ok rfl (by slt hF), by ssep hF⟩
    ⟨sptr_ok rfl (by slt hF), by ssep hF⟩ (by decide) h1 h2 (by ssep hF))
    fun s' ⟨k', b'⟩ => ⟨h.keep k' (by ssep hF [icChk, ikChk, sc2Chk, yBase, yhBase, wBase, s1Base, nSec])
      (k'.cs .r25 (by decide)) (k'.cs .r27 (by decide)), ?_⟩
  exact Proof.MlDsa.Sign.polyIs_of_bytes b' (h.y r hrn)

theorem nttY_piece {t n r : Nat} (hrn : r < n) (hn : n ≤ p.ℓ) :
    SPiece p STK (M3 p STK t n r) (fun σ s => IC p STK σ t n (r + 1) 0 0 s) (nttAt P (yhP p r)) := by
  have hk := hF.k; have hl := hF.l; have hkl := hF.kl
  have hr : r < p.ℓ := by omega_using [hrn, hn]
  refine ⟨fun σ s _ ⟨h, hy⟩ => ?_, rel_of (RelCT.exists_ fun σ => KeyGen.ip_tr (t := ntt) hP.ntt hS
    (nty_m hF (σ := σ) hr) (P := fun x y => Two (slay2 p STK σ) sWb2 STK x y ∧
      Reduced x.mem ((slay2 p STK σ).A 0 (oP (yhBase p + r))) ∧
      Reduced y.mem ((slay2 p STK σ).A 0 (oP (yhBase p + r))))
      fun _ _ h => ⟨h.1.1, h.1.2.1, h.1.2.2, h.2.1, h.2.2⟩)
    fun σ₁ _ _ _ _ _ pub h₁ h₂ => ⟨σ₁, sc2_twoL pub h₁.1.l.k.sc h₂.1.l.k.sc, h₁.2.1, by
      rw [slay2_pub pub]; exact h₂.2.1⟩⟩
  unfold nttAt
  refine KeyGen.ip_ok (t := ntt) hP.ntt h.l.k.sc.site hS (nty_m hF hr) hy.1 fun s' k' hq => ?_
  have I := h.keep k' (by ssep hF [icChk, ikChk, sc2Chk, yBase, yhBase, wBase, s1Base, nSec])
    (k'.cs .r25 (by decide)) (k'.cs .r27 (by decide))
  refine ⟨I.l, I.y, fun r' hr' => ?_, I.w, I.w1, I.w1b⟩
  rcases (by omega_using [hr'] : r' < r ∨ r' = r) with h' | rfl
  · exact I.yh r' h'
  · have e : polyAt s.mem (lpa (slay2 p STK σ) (yhP p r')) = Yv p σ (p.ℓ * t) r' := hy.2
    rw [e] at hq
    exact hq

/-- `ŷ[r]`, from `y[r]`. -/
theorem nttYR_piece {t n r : Nat} (hrn : r < n) (hn : n ≤ p.ℓ) :
    SPiece p STK (fun σ s => IC p STK σ t n r 0 0 s) (fun σ s => IC p STK σ t n (r + 1) 0 0 s) (nttYR P p r) :=
  (copyY_piece hF hrn hn).seq (nttY_piece hP hF hS hrn hn)

theorem maskR_piece {t r : Nat} (hr : r < p.ℓ) :
    SPiece p STK (fun σ s => IC p STK σ t r r 0 0 s) (fun σ s => IC p STK σ t (r + 1) (r + 1) 0 0 s)
      (maskR P p r) :=
  (kappa_piece hF hr).seq ((mask_piece hP hF hS hr).seq (nttYR_piece hP hF hS (Nat.lt_succ_self r) hr))

/-- The indices of the pair `2i`, `2i + 1` set. -/
abbrev MB (p : Params) (STK t i : Nat) (σ s : State) : Prop :=
  IC p STK σ t (2 * i) (2 * i) 0 0 s ∧ s.gpr .r7 = BitVec.ofNat 64 (p.ℓ * t + 2 * i) ∧
    s.gpr .r8 = BitVec.ofNat 64 (p.ℓ * t + (2 * i + 1))

omit hP hS in
theorem idx_piece {t i : Nat} (hi : 2 * i + 1 < p.ℓ) :
    SPiece p STK (fun σ s => IC p STK σ t (2 * i) (2 * i) 0 0 s) (MB p STK t i)
      (.block [.addi .r7 .r27 (2 * i), .addi .r8 .r27 (2 * i + 1)]) := by
  have hk := hF.k; have hl := hF.l; have hkl := hF.kl
  refine ⟨fun σ s _ h => WP.mono (idx2_ok s (by omega_using [hi, hl]) (by omega_using [hi, hl]))
    fun s' ⟨cs, e7, e8, em, rd, wr, sp⟩ => ⟨h.keep (W := []) ⟨cs, sp, rd, wr, by rw [em]; exact Frame.refl _ _⟩
      (by simp [icChk, ikChk, sc2Chk, sepAll]) (cs .r25 (by decide))
      (cs .r27 (by decide)), ?_, ?_⟩, srel2 (fun σ s h => h.l.k.sc) (idx2_taint i)⟩
  · rw [e7, h.l.r27, ← BitVec.ofNat_add]
  · rw [e8, h.l.r27, ← BitVec.ofNat_add]

omit hP hS in
theorem m2s_m {σ : State} {i : Nat} (hi : 2 * i + 1 < p.ℓ) :
    M2Ok (slay2 p STK σ) sWb2 (sc oMS) (yP p (2 * i)) (yP p (2 * i + 1)) (pS 0) := by
  have hk := hF.k; have hl := hF.l; have hkl := hF.kl
  exact ⟨⟨sptr_ok rfl (by decide), by ssep hF⟩, ⟨sptr_ok rfl (by slt hF), by ssep hF⟩,
    ⟨sptr_ok rfl (by slt hF), by ssep hF⟩, ⟨sptr_ok rfl (by decide), by ssep hF⟩,
    show ix Reg.r31 ∈ sWb2 by decide, show ix Reg.r31 ∈ sWb2 by decide, show ix Reg.r31 ∈ sWb2 by decide,
    by ssep hF, by ssep hF, by ssep hF, by ssep hF, by ssep hF, by ssep hF⟩

omit hP hS in
theorem mb_bounds {σ s : State} {t i : Nat} (hi : 2 * i + 1 < p.ℓ) (h : MB p STK t i σ s) :
    (s.gpr .r7).toNat < 65536 ∧ (s.gpr .r8).toNat < 65536 ∧ p.ℓ * t + (2 * i + 1) < 65536 := by
  have hl := hF.l
  have ht := h.1.l.t_lt
  have hb : p.ℓ * t + (2 * i + 1) < 65536 := by
    have := Nat.mul_le_mul_left p.ℓ (show t ≤ 813 by omega_using [ht]); omega_using [hi, hl, this]
  rw [h.2.1, h.2.2, KeyGen.imm_toNat (by omega_using [hb]), KeyGen.imm_toNat (by omega_using [hb])]
  exact ⟨by omega_using [hb], hb, hb⟩

omit hP hS in
theorem maskPair_piece {t i : Nat} (hi : 2 * i + 1 < p.ℓ) :
    SPiece p STK (MB p STK t i) (fun σ s => IC p STK σ t (2 * i + 2) (2 * i) 0 0 s)
      (callAt (Impl.MlDsa.PPC64LE.Sample.maskPairName (gOf p)) (Impl.MlDsa.PPC64LE.Sample.maskPair (gOf p))
        (m2Args (sc oMS) (yP p (2 * i)) (yP p (2 * i + 1)) (pS 0))) := by
  have hk := hF.k; have hl := hF.l; have hkl := hF.kl
  refine ⟨fun σ s _ h => ?_, rel_of (RelCT.exists_ fun σ => m2_tr (gOk hF) (m2s_m hF (STK := STK) (σ := σ) hi)
      (P := fun x y => Two (slay2 p STK σ) sWb2 STK x y ∧ ((x.gpr .r7).toNat < 65536 ∧ (x.gpr .r8).toNat < 65536) ∧
        ((y.gpr .r7).toNat < 65536 ∧ (y.gpr .r8).toNat < 65536))
      fun _ _ h => ⟨h.1.1, h.1.2.1, h.1.2.2, h.2.1.1, h.2.1.2, h.2.2.1, h.2.2.2⟩)
    fun σ₁ _ _ _ _ _ pub h₁ h₂ => ⟨σ₁, sc2_twoL pub h₁.1.l.k.sc h₂.1.l.k.sc,
      ⟨(mb_bounds hF hi h₁).1, (mb_bounds hF hi h₁).2.1⟩, ⟨(mb_bounds hF hi h₂).1, (mb_bounds hF hi h₂).2.1⟩⟩⟩
  obtain ⟨h7, h8, hb⟩ := mb_bounds hF hi h
  obtain ⟨h, e7, e8⟩ := h
  refine m2_ok (gOk hF) h.l.k.sc.site (m2s_m hF hi) h7 h8 fun s' k' q0 q1 => ?_
  have I := h.keep k' (by ssep hF [icChk, ikChk, sc2Chk, yBase, yhBase, wBase, s1Base, nSec])
    (k'.cs .r25 (by decide)) (k'.cs .r27 (by decide))
  have hrpp : bytesAt s.mem (lpa (slay2 p STK σ) (sc oMS)) 64 = rppOf p σ := h.l.k.rpp
  have s0 : seed2 s.mem (lpa (slay2 p STK σ) (sc oMS)) (s.gpr .r7) =
      rppOf p σ ++ integerToBytes (p.ℓ * t + 2 * i) 2 := by
    rw [seed2, hrpp, e7, kappa_bytes (by omega_using [hb])]
  have s1 : seed2 s.mem (lpa (slay2 p STK σ) (sc oMS)) (s.gpr .r8) =
      rppOf p σ ++ integerToBytes (p.ℓ * t + (2 * i + 1)) 2 := by
    rw [seed2, hrpp, e8, kappa_bytes (by omega_using [hb])]
  rw [s0, maskOf_eq hF] at q0
  rw [s1, maskOf_eq hF] at q1
  refine ⟨I.l, fun r' hr' => ?_, I.yh, I.w, I.w1, I.w1b⟩
  rcases (by omega_using [hr'] : r' < 2 * i ∨ r' = 2 * i ∨ r' = 2 * i + 1) with h' | rfl | rfl
  exacts [I.y r' h', q0, q1]

theorem maskP_piece {t i : Nat} (hi : 2 * i + 1 < p.ℓ) :
    SPiece p STK (fun σ s => IC p STK σ t (2 * i) (2 * i) 0 0 s)
      (fun σ s => IC p STK σ t (2 * (i + 1)) (2 * (i + 1)) 0 0 s) (maskP P p i) := by
  unfold maskP maskPairAt
  refine Piece.mono (((idx_piece hF hi).seq (maskPair_piece hF hi)).seq
    ((nttYR_piece hP hF hS (t := t) (n := 2 * i + 2) (r := 2 * i) (by omega_using []) (by omega_using [hi])).seq
      (nttYR_piece hP hF hS (t := t) (n := 2 * i + 2) (r := 2 * i + 1) (by omega_using []) (by omega_using [hi]))))
    (fun _ _ _ h => h) fun _ _ _ h => ?_
  rw [show 2 * (i + 1) = 2 * i + 1 + 1 by omega_using []]
  exact h

/-- `y` and `ŷ`. -/
theorem masks_piece {t : Nat} :
    SPiece p STK (fun σ s => IC p STK σ t 0 0 0 0 s) (fun σ s => IC p STK σ t p.ℓ p.ℓ 0 0 s) (masks P p) := by
  have hl := hF.l
  have h2 : Piece (SPre p STK) (sPub p) (fun σ s => IC p STK σ t 0 0 0 0 s)
      (fun σ s => IC p STK σ t (2 * (p.ℓ / 2)) (2 * (p.ℓ / 2)) 0 0 s) (seqR (maskP P p) 0 (p.ℓ / 2)) :=
    Piece.mono (Piece.seqR (I := fun i σ s => IC p STK σ t (2 * i) (2 * i) 0 0 s) (p.ℓ / 2) 0
      fun i _ hi => maskP_piece hP hF hS (by omega_using [hi])) (fun _ _ _ h => h) fun _ _ _ h => by simpa using h
  unfold masks
  split
  · next ho =>
    refine Piece.mono ((Piece.mono h2 (fun _ _ _ h => h) fun _ _ _ h => ?_).seq
      (maskR_piece hP hF hS (t := t) (r := p.ℓ - 1) (by omega_using [hl]))) (fun _ _ _ h => h) fun _ _ _ h => ?_
    · rwa [show 2 * (p.ℓ / 2) = p.ℓ - 1 by omega_using [ho, hl]] at h
    · rwa [show p.ℓ - 1 + 1 = p.ℓ by omega_using [hl]] at h
  · next ho =>
    exact Piece.mono (h2.seq (c₂ := .block []) (Piece.seqR (f := fun _ => .block []) (I := fun _ σ s =>
        IC p STK σ t (2 * (p.ℓ / 2)) (2 * (p.ℓ / 2)) 0 0 s) 0 0 fun _ _ h => absurd h (by omega_using []))) (fun _ _ _ h => h)
      fun _ _ _ h => by rwa [show 2 * (p.ℓ / 2) = p.ℓ by omega_using [ho]] at h

end

/-! ## `w` -/

theorem aVal_ij {p : Params} {σ : State} {i j : Nat} (hj : j < p.ℓ) : aVal p σ (p.ℓ * i + j) = Am p σ i j := by
  have hl : 0 < p.ℓ := by omega_using [hj]
  have e1 : (p.ℓ * i + j) / p.ℓ = i := by
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ hl, Nat.div_eq_of_lt hj, Nat.zero_add]
  have e2 : (p.ℓ * i + j) % p.ℓ = j := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]
  simp only [aVal, Am, e1, e2]

theorem aP_ij (p : Params) (i j : Nat) : aP p i j = pS (aBase p + (p.ℓ * i + j)) := by
  show pS (5 + 4 * p.k + 3 * p.ℓ + p.ℓ * i + j) = _
  rw [Nat.add_assoc (5 + 4 * p.k + 3 * p.ℓ)]

theorem ij_lt {p : Params} {i j : Nat} (hi : i < p.k) (hj : j < p.ℓ) : p.ℓ * i + j < p.k * p.ℓ := by
  have := Nat.mul_le_mul_left p.ℓ (show i + 1 ≤ p.k from hi)
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm p.ℓ p.k] at this; omega_using [hj, this]

/-- `∑_{j < m} Â[i, j] ŷ[j]`, summed from `j = 0` with `AddNTT`. -/
abbrev wAcc (p : Params) (σ : State) (κ i m : Nat) : Poly :=
  ((List.range m).map fun j => multiplyNTT (Am p σ i j) (YHv p σ κ j)).foldl add zero

theorem add_zero_left (x : Poly) : add zero x = x := by
  apply Vector.ext
  intro j hj
  simp [add, zero]

theorem wAcc_one (p : Params) (σ : State) (κ i : Nat) :
    wAcc p σ κ i 1 = multiplyNTT (Am p σ i 0) (YHv p σ κ 0) := by
  simp only [wAcc, List.range_one, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, add_zero_left]

theorem wAcc_succ (p : Params) (σ : State) (κ i m : Nat) :
    wAcc p σ κ i (m + 1) = add (wAcc p σ κ i m) (multiplyNTT (Am p σ i m) (YHv p σ κ m)) := by
  simp only [wAcc, List.range_succ, List.map_append, List.map_cons, List.map_nil, List.foldl_append,
    List.foldl_cons, List.foldl_nil]

/-- Row `i` of `w`, with `m` terms of its sum. -/
abbrev WA (p : Params) (STK t i m : Nat) (σ s : State) : Prop :=
  IC p STK σ t p.ℓ p.ℓ i 0 s ∧ PolyIs s.mem ((slay2 p STK σ).A 0 (oP (wBase p + i))) (wAcc p σ (p.ℓ * t) i m)

theorem IC.aij {p : Params} {STK : Nat} {σ : State} {t ny nyh nw nh : Nat} {s : State}
    (h : IC p STK σ t ny nyh nw nh s) {i j : Nat} (hi : i < p.k) (hj : j < p.ℓ) :
    PolyIs s.mem ((slay2 p STK σ).A 0 (oP (aBase p + (p.ℓ * i + j)))) (Am p σ i j) := by
  rw [← aVal_ij hj]; exact h.l.k.A _ (ij_lt hi hj)

section
variable {P : Prims} {S : Nat} (hP : SPrimsOk P S) {p : Params} (hF : SFacts p) {STK : Nat} (hS : S ≤ STK)
include hP hF hS

omit hP hS in
theorem mw_m {σ : State} {i j : Nat} (hi : i < p.k) (hj : j < p.ℓ) :
    KeyGen.MulOk (slay2 p STK σ) sWb2 (wP p i) (pS (aBase p + (p.ℓ * i + j))) (yhP p j) := by
  have hk := hF.k; have hl := hF.l; have hkl := hF.kl
  have he := ij_lt hi hj
  generalize p.ℓ * i + j = e at he ⊢
  exact ⟨⟨sptr_ok rfl (by slt hF), by ssep hF⟩, ⟨sptr_ok rfl (by slt hF), by ssep hF⟩,
    ⟨sptr_ok rfl (by slt hF), by ssep hF⟩, show ix Reg.r31 ∈ sWb2 by decide, by ssep hF, by ssep hF⟩

omit hP hS in
theorem ntw_m {σ : State} {i : Nat} (hi : i < p.k) : KeyGen.IpOk (slay2 p STK σ) sWb2 (wP p i) (sc oPS) := by
  have hk := hF.k; have hl := hF.l; have hkl := hF.kl
  exact ⟨⟨sptr_ok rfl (by slt hF), by ssep hF⟩, ⟨sptr_ok rfl (by decide), by ssep hF⟩,
    show ix Reg.r31 ∈ sWb2 by decide, show ix Reg.r31 ∈ sWb2 by decide, by ssep hF⟩

theorem mulW_piece {t i : Nat} (hi : i < p.k) :
    SPiece p STK (fun σ s => IC p STK σ t p.ℓ p.ℓ i 0 s) (WA p STK t i 1) (mulAt P (wP p i) (aP p i 0) (yhP p 0)) := by
  have hk := hF.k; have hl := hF.l; have hkl := hF.kl
  have h0 : 0 < p.ℓ := by omega_using [hl]
  rw [aP_ij]
  refine ⟨fun σ s _ h => ?_, rel_of (RelCT.exists_ fun σ => KeyGen.mul_tr hP.mul hS (mw_m hF (σ := σ) hi h0)
    (P := fun x y => Two (slay2 p STK σ) sWb2 STK x y ∧
      Reduced x.mem ((slay2 p STK σ).A 0 (oP (aBase p + (p.ℓ * i + 0)))) ∧
      Reduced x.mem ((slay2 p STK σ).A 0 (oP (yhBase p + 0))) ∧
      Reduced y.mem ((slay2 p STK σ).A 0 (oP (aBase p + (p.ℓ * i + 0)))) ∧
      Reduced y.mem ((slay2 p STK σ).A 0 (oP (yhBase p + 0))))
    fun _ _ h => ⟨h.1.1, h.1.2.1, h.1.2.2, h.2⟩)
    fun σ₁ _ _ _ _ _ pub h₁ h₂ => ⟨σ₁, sc2_twoL pub h₁.l.k.sc h₂.l.k.sc, (h₁.aij hi h0).1, (h₁.yh 0 h0).1,
      by rw [slay2_pub pub]; exact (h₂.aij hi h0).1, by rw [slay2_pub pub]; exact (h₂.yh 0 h0).1⟩⟩
  unfold mulAt
  refine KeyGen.mul_ok hP.mul h.l.k.sc.site hS (mw_m hF hi h0) (h.aij hi h0).1 (h.yh 0 h0).1 fun s' k' hq => ?_
  refine ⟨h.keep k' (by ssep hF [icChk, ikChk, sc2Chk, yBase, yhBase, wBase, s1Base, nSec])
    (k'.cs .r25 (by decide)) (k'.cs .r27 (by decide)), ?_⟩
  have e1 : polyAt s.mem (lpa (slay2 p STK σ) (pS (aBase p + (p.ℓ * i + 0)))) = Am p σ i 0 := (h.aij hi h0).2
  have e2 : polyAt s.mem (lpa (slay2 p STK σ) (yhP p 0)) = YHv p σ (p.ℓ * t) 0 := (h.yh 0 h0).2
  rw [e1, e2, ← wAcc_one] at hq
  exact hq

theorem mulAddW_piece {t i j : Nat} (hi : i < p.k) (hj : j < p.ℓ) :
    SPiece p STK (WA p STK t i j) (WA p STK t i (j + 1)) (mulAddAt P (wP p i) (aP p i j) (yhP p j)) := by
  have hk := hF.k; have hl := hF.l; have hkl := hF.kl
  rw [aP_ij]
  refine ⟨fun σ s _ ⟨h, hw⟩ => ?_, rel_of (RelCT.exists_ fun σ => KeyGen.mulAdd_tr hP.mulAdd hS
    (mw_m hF (σ := σ) hi hj)
    (P := fun x y => Two (slay2 p STK σ) sWb2 STK x y ∧
      Reduced x.mem ((slay2 p STK σ).A 0 (oP (wBase p + i))) ∧
      Reduced x.mem ((slay2 p STK σ).A 0 (oP (aBase p + (p.ℓ * i + j)))) ∧
      Reduced x.mem ((slay2 p STK σ).A 0 (oP (yhBase p + j))) ∧
      Reduced y.mem ((slay2 p STK σ).A 0 (oP (wBase p + i))) ∧
      Reduced y.mem ((slay2 p STK σ).A 0 (oP (aBase p + (p.ℓ * i + j)))) ∧
      Reduced y.mem ((slay2 p STK σ).A 0 (oP (yhBase p + j))))
    fun _ _ h => ⟨h.1.1, h.1.2.1, h.1.2.2, h.2⟩)
    fun σ₁ _ _ _ _ _ pub h₁ h₂ => ⟨σ₁, sc2_twoL pub h₁.1.l.k.sc h₂.1.l.k.sc, h₁.2.1, (h₁.1.aij hi hj).1,
      (h₁.1.yh j hj).1, by rw [slay2_pub pub]; exact h₂.2.1, by rw [slay2_pub pub]; exact (h₂.1.aij hi hj).1,
      by rw [slay2_pub pub]; exact (h₂.1.yh j hj).1⟩⟩
  unfold mulAddAt
  refine KeyGen.mulAdd_ok hP.mulAdd h.l.k.sc.site hS (mw_m hF hi hj) hw.1 (h.aij hi hj).1 (h.yh j hj).1
    fun s' k' hq => ?_
  refine ⟨h.keep k' (by ssep hF [icChk, ikChk, sc2Chk, yBase, yhBase, wBase, s1Base, nSec])
    (k'.cs .r25 (by decide)) (k'.cs .r27 (by decide)), ?_⟩
  have e0 : polyAt s.mem (lpa (slay2 p STK σ) (wP p i)) = wAcc p σ (p.ℓ * t) i j := hw.2
  have e1 : polyAt s.mem (lpa (slay2 p STK σ) (pS (aBase p + (p.ℓ * i + j)))) = Am p σ i j := (h.aij hi hj).2
  have e2 : polyAt s.mem (lpa (slay2 p STK σ) (yhP p j)) = YHv p σ (p.ℓ * t) j := (h.yh j hj).2
  rw [e0, e1, e2, ← wAcc_succ] at hq
  exact hq

theorem invW_piece {t i : Nat} (hi : i < p.k) :
    SPiece p STK (WA p STK t i p.ℓ) (fun σ s => IC p STK σ t p.ℓ p.ℓ (i + 1) 0 s) (invNttAt P (wP p i)) := by
  have hk := hF.k; have hl := hF.l; have hkl := hF.kl
  refine ⟨fun σ s _ ⟨h, hw⟩ => ?_, rel_of (RelCT.exists_ fun σ => KeyGen.ip_tr (t := nttInv) hP.invNtt hS
    (ntw_m hF (σ := σ) hi) (P := fun x y => Two (slay2 p STK σ) sWb2 STK x y ∧
      Reduced x.mem ((slay2 p STK σ).A 0 (oP (wBase p + i))) ∧
      Reduced y.mem ((slay2 p STK σ).A 0 (oP (wBase p + i))))
      fun _ _ h => ⟨h.1.1, h.1.2.1, h.1.2.2, h.2.1, h.2.2⟩)
    fun σ₁ _ _ _ _ _ pub h₁ h₂ => ⟨σ₁, sc2_twoL pub h₁.1.l.k.sc h₂.1.l.k.sc, h₁.2.1, by
      rw [slay2_pub pub]; exact h₂.2.1⟩⟩
  unfold invNttAt
  refine KeyGen.ip_ok (t := nttInv) hP.invNtt h.l.k.sc.site hS (ntw_m hF hi) hw.1 fun s' k' hq => ?_
  have I := h.keep k' (by ssep hF [icChk, ikChk, sc2Chk, yBase, yhBase, wBase, s1Base, nSec])
    (k'.cs .r25 (by decide)) (k'.cs .r27 (by decide))
  refine ⟨I.l, I.y, I.yh, fun i' hi' => ?_, I.w1, I.w1b⟩
  rcases (by omega_using [hi'] : i' < i ∨ i' = i) with h' | rfl
  · exact I.w i' h'
  · have e : polyAt s.mem (lpa (slay2 p STK σ) (wP p i')) = wAcc p σ (p.ℓ * t) i' p.ℓ := hw.2
    rw [e] at hq
    exact hq

theorem rowW_piece {t i : Nat} (hi : i < p.k) :
    SPiece p STK (fun σ s => IC p STK σ t p.ℓ p.ℓ i 0 s) (fun σ s => IC p STK σ t p.ℓ p.ℓ (i + 1) 0 s)
      (rowW P p i) := by
  have hl := hF.l
  unfold rowW
  refine (mulW_piece hP hF hS hi).seq ((Piece.mono (Piece.seqR (I := fun j => WA p STK t i j) (p.ℓ - 1) 1
    fun j h1 h2 => mulAddW_piece hP hF hS hi (by omega_using [hl, h2])) (fun _ _ _ h => h) fun _ _ _ h => ?_).seq
    (invW_piece hP hF hS hi))
  rwa [show 1 + (p.ℓ - 1) = p.ℓ by omega_using [hl]] at h

end

/-! ## `w₁` and `c̃` -/

theorem natPolyIs_coeff {m : Mem} {a : Addr} {f : Vector Nat n} (h : NatPolyIs m a f) {j : Nat} (hj : j < 256) :
    (coeffAt m a j).toNat = f[j] := by
  have := congrArg (·[j]) h
  simp only [natPolyAt, Vector.getElem_ofFn] at this
  exact this

/-- `w₁[i]` in `T1`. -/
abbrev H1 (p : Params) (STK t i : Nat) (σ s : State) : Prop :=
  IC p STK σ t p.ℓ p.ℓ p.k i s ∧ NatPolyIs s.mem ((slay2 p STK σ).A 0 (oP 1)) (w1F p (Am p σ) (rppOf p σ) (p.ℓ * t) i)

/-- The commitment: `y`, `ŷ`, `w`, and `c̃` at `CT`. -/
abbrev ICd (p : Params) (STK t : Nat) (σ s : State) : Prop :=
  IC p STK σ t p.ℓ p.ℓ p.k p.k s ∧ bytesAt s.mem ((slay2 p STK σ).A 0 oCT) (cLen p) = CTv p σ (p.ℓ * t)

/-- The buffers of the sponge: `mu` and `scratch`. -/
abbrev Kmu : Nat → Bool := fun i => i == 3

theorem kmu : ∀ i < 5, ∀ j < 5, i ≠ j → 2 ≤ i → 2 ≤ j → Kmu i = true → Kmu j = true → i ∈ sWb2 ∨ j ∈ sWb2 :=
  fun i _ j _ hij _ _ hi hj => by
    simp only [Kmu, beq_iff_eq] at hi hj; omega

section
variable {P : Prims} {S : Nat} (hP : SPrimsOk P S) {p : Params} (hF : SFacts p) {STK : Nat} (hS : S ≤ STK)
include hP hF hS

omit hP hS in
theorem hb_m {σ : State} {i : Nat} (hi : i < p.k) : KeyGen.BitsOk (slay2 p STK σ) sWb2 (wP p i) p.γ₂ t1P := by
  have hk := hF.k; have hl := hF.l; have hkl := hF.kl
  have hg := hF.g2
  exact ⟨⟨sptr_ok rfl (by slt hF), by ssep hF⟩, ⟨sptr_ok rfl (by decide), by ssep hF⟩,
    show ix Reg.r31 ∈ sWb2 by decide, by ssep hF, hg,
    by simp only [gamma2s, List.mem_cons, List.not_mem_nil, or_false] at hg; rcases hg with e | e <;> rw [e] <;> decide⟩

omit hP hS in
theorem w1_off {i : Nat} (hi : i < p.k) : w1Len p * i + w1Len p ≤ 1024 := by
  have hw := hF.w1
  have := Nat.mul_le_mul_left (w1Len p) (show i + 1 ≤ p.k from hi)
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm (w1Len p) p.k] at this; omega_using [hw, this]

omit hP hS in
theorem sbpW_m {σ : State} {i : Nat} (hi : i < p.k) :
    KeyGen.SbpOk (slay2 p STK σ) sWb2 t1P (w1Max p) (sc (oW1 + w1Len p * i)) (w1Len p) := by
  have hk := hF.k; have hl := hF.l; have hkl := hF.kl
  have := w1_off hF hi
  exact ⟨⟨sptr_ok rfl (by decide), by ssep hF⟩, ⟨sptr_ok rfl (by slt hF), by ssep hF⟩,
    show ix Reg.r31 ∈ sWb2 by decide, by ssep hF, hF.sbp, rfl⟩

theorem hbW_piece {t i : Nat} (hi : i < p.k) :
    SPiece p STK (fun σ s => IC p STK σ t p.ℓ p.ℓ p.k i s) (H1 p STK t i) (highBitsAt P (wP p i) p.γ₂ t1P) := by
  have hk := hF.k; have hl := hF.l; have hkl := hF.kl
  refine ⟨fun σ s _ h => ?_, rel_of (RelCT.exists_ fun σ => KeyGen.hb_tr hP.highBits hS (hb_m hF (σ := σ) hi)
    (P := fun x y => Two (slay2 p STK σ) sWb2 STK x y ∧
      Reduced x.mem ((slay2 p STK σ).A 0 (oP (wBase p + i))) ∧
      Reduced y.mem ((slay2 p STK σ).A 0 (oP (wBase p + i))))
      fun _ _ h => ⟨h.1.1, h.1.2.1, h.1.2.2, h.2.1, h.2.2⟩)
    fun σ₁ _ _ _ _ _ pub h₁ h₂ => ⟨σ₁, sc2_twoL pub h₁.l.k.sc h₂.l.k.sc, (h₁.w i hi).1, by
      rw [slay2_pub pub]; exact (h₂.w i hi).1⟩⟩
  have := w1_off hF hi
  unfold highBitsAt
  refine KeyGen.hb_ok hP.highBits h.l.k.sc.site hS (hb_m hF hi) (h.w i hi).1 fun s' k' hq => ?_
  refine ⟨h.keep k' (by ssep hF [icChk, ikChk, sc2Chk, yBase, yhBase, wBase, s1Base, nSec])
    (k'.cs .r25 (by decide)) (k'.cs .r27 (by decide)), ?_⟩
  have e : polyAt s.mem (lpa (slay2 p STK σ) (wP p i)) = Wv p σ (p.ℓ * t) i := (h.w i hi).2
  rw [e] at hq
  exact hq

theorem sbpW_piece {t i : Nat} (hi : i < p.k) :
    SPiece p STK (H1 p STK t i) (fun σ s => IC p STK σ t p.ℓ p.ℓ p.k (i + 1) s)
      (simpleBitPackAt P t1P (w1Max p) (sc (oW1 + w1Len p * i)) (w1Len p)) := by
  have hk := hF.k; have hl := hF.l; have hkl := hF.kl
  have hw := w1_off hF hi
  have hcf : ∀ {σ x : State}, H1 p STK t i σ x → ∀ j < n,
      (coeffAt x.mem ((slay2 p STK σ).A 0 (oP 1)) j).toNat ≤ w1Max p := fun h j hj => by
    rw [natPolyIs_coeff h.2 hj]
    simp only [w1F, Vector.getElem_map]
    exact Proof.MlDsa.Sign.highBits_le hF.g2 _
  refine ⟨fun σ s _ h => ?_, rel_of (RelCT.exists_ fun σ => KeyGen.sbp_tr hP.simpleBitPack hS (sbpW_m hF (σ := σ) hi)
    (P := fun x y => Two (slay2 p STK σ) sWb2 STK x y ∧
      (∀ j < n, (coeffAt x.mem ((slay2 p STK σ).A 0 (oP 1)) j).toNat ≤ w1Max p) ∧
      (∀ j < n, (coeffAt y.mem ((slay2 p STK σ).A 0 (oP 1)) j).toNat ≤ w1Max p))
      fun _ _ h => ⟨h.1.1, h.1.2.1, h.1.2.2, h.2.1, h.2.2⟩)
    fun σ₁ _ _ _ _ _ pub h₁ h₂ => ⟨σ₁, sc2_twoL pub h₁.1.l.k.sc h₂.1.l.k.sc, hcf h₁, by
      rw [slay2_pub pub]; exact hcf h₂⟩⟩
  unfold simpleBitPackAt
  refine KeyGen.sbp_ok hP.simpleBitPack h.1.l.k.sc.site hS (sbpW_m hF hi) (hcf h) fun s' k' hq => ?_
  have I := h.1.keep k' (by ssep hF [icChk, ikChk, sc2Chk, yBase, yhBase, wBase, s1Base, nSec])
    (k'.cs .r25 (by decide)) (k'.cs .r27 (by decide))
  refine ⟨I.l, I.y, I.yh, I.w, ?_, by rw [Nat.mul_succ]; exact hw⟩
  have e : natPolyAt s.mem (lpa (slay2 p STK σ) t1P) = w1F p (Am p σ) (rppOf p σ) (p.ℓ * t) i := h.2
  rw [e] at hq
  have b2 : bytesAt s'.mem ((slay2 p STK σ).A 0 oW1 + BitVec.ofNat 64 (w1Len p * i)) (w1Len p) =
      simpleBitPack (w1F p (Am p σ) (rppOf p σ) (p.ℓ * t) i) (w1Max p) := by
    simp only [lpa, Lay.A, ix, BitVec.add_assoc, ← BitVec.ofNat_add] at hq ⊢; exact hq
  rw [Nat.mul_succ, Proof.MlKem.bytesAt_add, I.w1, b2, List.range_succ, List.flatMap_append,
    List.flatMap_singleton]

omit hP hS in
theorem ctPieces {σ s : State} (hs : Site (slay2 p STK σ) sWb2 STK s) :
    (∀ pc ∈ ([⟨.r29, 0, 64⟩, ⟨.r31, oW1, p.k * w1Len p⟩] : List Impl.MlKem.PPC64LE.Piece),
      PieceOk (hashLay (slay2 p STK σ) s Kmu) ix s false pc) ∧
    PieceOk (hashLay (slay2 p STK σ) s Kmu) ix s true (⟨.r31, oCT, cLen p⟩ : Impl.MlKem.PPC64LE.Piece) := by
  have hk := hF.k
  obtain ⟨w1a, w1b⟩ := hF.w1
  refine ⟨fun pc hpc => ?_, pieceS hs rfl (show oCT < 32768 by decide)
    (show cLen p < 32768 by rcases hF.ct with e | e | e <;> omega_using [e])
    (show 0 < cLen p by rcases hF.ct with e | e | e <;> omega_using [e])
    (by rcases hF.ct with e | e | e <;> ssep hF [hashLay, Lay.size, e]) (.inl rfl)
    fun _ => show ix Reg.r31 ∈ sWb2 by decide⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpc
  rcases hpc with rfl | rfl
  · exact pieceS hs rfl (show (0 : Nat) < 32768 by decide) (show 64 < 32768 by decide) (by decide)
      (by ssep hF [hashLay, Lay.size]) (.inr rfl) fun h => absurd h (by decide)
  · exact pieceS hs rfl (show oW1 < 32768 by decide) (show p.k * w1Len p < 32768 by omega_using [w1a]) w1b
      (by rcases hF.w1l with e | ⟨e, _⟩ <;> ssep hF [hashLay, Lay.size, e]) (.inl rfl) fun h => absurd h (by decide)

omit hP hS in
theorem ctHash_piece {t : Nat} :
    SPiece p STK (fun σ s => IC p STK σ t p.ℓ p.ℓ p.k p.k s) (ICd p STK t)
      (hash 136 0x1f [⟨.r29, 0, 64⟩, ⟨.r31, oW1, p.k * w1Len p⟩] [⟨.r31, oCT, cLen p⟩]) := by
  have hk := hF.k; have hl := hF.l; have hkl := hF.kl
  refine ⟨fun σ s _ h => ?_, rel_of (RelCT.exists_ fun σ => hashS_tr kmu (rate := 136) (sfx := 0x1f) (by decide)
    (by decide) (by simp) (fun s hs => (ctPieces hF (σ := σ) hs).1) (fun s hs => (ctPieces hF hs).2) fun _ _ h => h)
    fun σ₁ _ _ _ _ _ pub h₁ h₂ => ⟨σ₁, sc2_twoL pub h₁.l.k.sc h₂.l.k.sc⟩⟩
  have hs := h.l.k.sc.site
  obtain ⟨hin, hq⟩ := ctPieces hF hs
  have hc : cLen p ≤ 64 := by rcases hF.ct with e | e | e <;> omega_using [e]
  have hb := h.w1b
  refine WP.mono (hashS hs kmu (rate := 136) (sfx := 0x1f) (by decide) (by decide) (by simp) hin hq)
    fun s' ⟨k', o'⟩ => ⟨h.keep k' (by ssep hF [icChk, ikChk, sc2Chk, yBase, yhBase, wBase, s1Base, nSec])
      (k'.cs .r25 (by decide)) (k'.cs .r27 (by decide)), ?_⟩
  have o₃ : bytesAt s'.mem ((slay2 p STK σ).A 0 oCT) (cLen p) = _ := o'
  rw [o₃]
  simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil, Lay.pb,
    hashLay_ptr _ _ _ (ix_ne1 _)]
  have e1 : bytesAt s.mem ((slay2 p STK σ).ptr (ix Reg.r29) + BitVec.ofNat 64 0) 64 = muOf σ := h.l.k.sc.mu
  have e2 : bytesAt s.mem ((slay2 p STK σ).ptr (ix Reg.r31) + BitVec.ofNat 64 oW1) (p.k * w1Len p) =
      w1Encode p ((List.range p.k).map (w1F p (Am p σ) (rppOf p σ) (p.ℓ * t))) := by
    rw [Nat.mul_comm]
    exact h.w1.trans (by simp only [w1Encode, List.flatMap_map])
  rw [e1, e2, shake31]
  exact (Proof.MlKem.shake256_eq _ _).symm

theorem w1R_piece {t i : Nat} (hi : i < p.k) :
    SPiece p STK (fun σ s => IC p STK σ t p.ℓ p.ℓ p.k i s) (fun σ s => IC p STK σ t p.ℓ p.ℓ p.k (i + 1) s)
      (w1R P p i) :=
  (hbW_piece hP hF hS hi).seq (sbpW_piece hP hF hS hi)

/-- The commitment of iteration `t`. -/
theorem commit_piece {t : Nat} :
    SPiece p STK (IL p STK · t) (ICd p STK t) (commit P p) := by
  unfold commit
  refine Piece.mono ((masks_piece hP hF hS).seq
    ((Piece.mono (Piece.seqR (I := fun i σ s => IC p STK σ t p.ℓ p.ℓ i 0 s) p.k 0
      fun i _ hi => rowW_piece hP hF hS (by omega_using [hi])) (fun _ _ _ h => h) fun _ _ _ h => by simpa using h).seq
    ((Piece.mono (Piece.seqR (I := fun i σ s => IC p STK σ t p.ℓ p.ℓ p.k i s) p.k 0
      fun i _ hi => w1R_piece hP hF hS (by omega_using [hi])) (fun _ _ _ h => h) fun _ _ _ h => by simpa using h).seq
      (ctHash_piece hF)))) (fun σ s _ h => ?_) fun _ _ _ h => h
  exact ⟨h, fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _),
    fun _ h => absurd h (Nat.not_lt_zero _), by simp only [Nat.mul_zero, List.range_zero, List.flatMap_nil]; rfl, by simp⟩

end

end VG.Proof.MlDsa.PPC64LE.Sign

end

end

/-!
# ML-DSA signing on PPC64LE: calls of the primitives, as pieces

Once `sig` is in `r28` (`slay2`), each call of a polynomial primitive on
slots of `scratch` as a piece (`SPiece`), for any invariant `I` that implies
`SC2` and that the call keeps: its correctness from the call's contract, and
its constant time from the callee's (`callV_tr`), as the checks and the
signature use them.
-/

@[expose] public section

namespace VG.Proof.MlDsa.PPC64LE.Sign

open VG VG.PPC64LE VG.Proof.MlKem.PPC64LE
open VG.Proof.MlDsa.PPC64LE.KeyGen (Site OkW ix tri lpa scrLen PtrIn Piece Two Rel2 rel_of polyIs_keepW Regs2
  zx and24_ok Callee)
open VG.Impl.MlDsa.PPC64LE.Sign
open VG.Impl.MlDsa.PPC64LE.KeyGen (callAt and24)
open VG.Spec.MlDsa
open VG.Spec.Sha3 (bytesAt)

section
variable {P : Prims} {S : Nat} (hP : SPrimsOk P S) {p : Params} {STK : Nat} (hS : S ≤ STK)
  {I : State → State → Prop} (hI : ∀ σ s, I σ s → SC2 p STK σ s)

/-- Slot `x` of `scratch`. -/
abbrev SL (p : Params) (STK : Nat) (σ : State) (x : Nat) : Addr := (slay2 p STK σ).A 0 (oP x)

theorem SL_pub {σ₁ σ₂ : State} (pub : sPub p σ₁ σ₂) (x : Nat) : SL p STK σ₁ x = SL p STK σ₂ x := by
  simp only [SL, slay2_pub pub]

include hP hS hI

theorem mulP_piece {x a b : Nat} (m : ∀ σ, KeyGen.MulOk (slay2 p STK σ) sWb2 (pS x) (pS a) (pS b))
    {F G : State → Poly} (hf : ∀ σ s, I σ s → PolyIs s.mem (SL p STK σ a) (F σ))
    (hg : ∀ σ s, I σ s → PolyIs s.mem (SL p STK σ b) (G σ))
    (hk : ∀ σ s s', I σ s → Kept ((slay2 p STK σ).RL [tri (pS x) 1024, (1, 0, STK)]) s s' → I σ s') :
    SPiece p STK I (fun σ s => I σ s ∧ PolyIs s.mem (SL p STK σ x) (multiplyNTT (F σ) (G σ)))
      (mulAt P (pS x) (pS a) (pS b)) := by
  refine ⟨fun σ s _ h => ?_, rel_of (RelCT.exists_ fun σ => KeyGen.mul_tr hP.mul hS (m σ)
    (P := fun x y => Two (slay2 p STK σ) sWb2 STK x y ∧ Reduced x.mem (SL p STK σ a) ∧ Reduced x.mem (SL p STK σ b) ∧
      Reduced y.mem (SL p STK σ a) ∧ Reduced y.mem (SL p STK σ b)) fun _ _ h => ⟨h.1.1, h.1.2.1, h.1.2.2, h.2⟩)
    fun σ₁ _ _ _ _ _ pub h₁ h₂ => ⟨σ₁, sc2_twoL pub (hI _ _ h₁) (hI _ _ h₂), (hf _ _ h₁).1, (hg _ _ h₁).1,
      by rw [SL_pub pub]; exact (hf _ _ h₂).1, by rw [SL_pub pub]; exact (hg _ _ h₂).1⟩⟩
  unfold mulAt
  refine KeyGen.mul_ok hP.mul (hI _ _ h).site hS (m σ) (hf _ _ h).1 (hg _ _ h).1 fun s' k' hq => ⟨hk _ _ _ h k', ?_⟩
  have e1 : polyAt s.mem (lpa (slay2 p STK σ) (pS a)) = F σ := (hf _ _ h).2
  have e2 : polyAt s.mem (lpa (slay2 p STK σ) (pS b)) = G σ := (hg _ _ h).2
  rw [e1, e2] at hq
  exact hq

omit hP in
theorem ipP_piece {name : String} {code : Prog isa} {t : Poly → Poly}
    (hc : Callee code (fun stk => inPlaceContract PPC64LE.abi t stk) S) {x : Nat}
    (m : ∀ σ, KeyGen.IpOk (slay2 p STK σ) sWb2 (pS x) (sc oPS)) {F : State → Poly}
    (hk : ∀ σ s s', I σ s → Kept ((slay2 p STK σ).RL [tri (pS x) 1024, tri (sc oPS) 1024, (1, 0, STK)]) s s' →
      I σ s') :
    SPiece p STK (fun σ s => I σ s ∧ PolyIs s.mem (SL p STK σ x) (F σ))
      (fun σ s => I σ s ∧ PolyIs s.mem (SL p STK σ x) (t (F σ))) (callAt name code [(.r3, .ptr (pS x)), (.r4, .ptr (sc oPS))]) := by
  refine ⟨fun σ s _ ⟨h, hx⟩ => ?_, rel_of (RelCT.exists_ fun σ => KeyGen.ip_tr (t := t) hc hS (m σ)
    (P := fun x' y => Two (slay2 p STK σ) sWb2 STK x' y ∧ Reduced x'.mem (SL p STK σ x) ∧ Reduced y.mem (SL p STK σ x))
      fun _ _ h => ⟨h.1.1, h.1.2.1, h.1.2.2, h.2.1, h.2.2⟩)
    fun σ₁ _ _ _ _ _ pub h₁ h₂ => ⟨σ₁, sc2_twoL pub (hI _ _ h₁.1) (hI _ _ h₂.1), h₁.2.1, by
      rw [SL_pub pub]; exact h₂.2.1⟩⟩
  refine KeyGen.ip_ok (t := t) hc (hI _ _ h).site hS (m σ) hx.1 fun s' k' hq => ⟨hk _ _ _ h k', ?_⟩
  have e : polyAt s.mem (lpa (slay2 p STK σ) (pS x)) = F σ := hx.2
  rw [e] at hq
  exact hq

theorem addP_piece {f g : Nat} (m : ∀ σ, KeyGen.AddOk (slay2 p STK σ) sWb2 (pS f) (pS g)) {F G : State → Poly}
    (hg : ∀ σ s, I σ s → PolyIs s.mem (SL p STK σ g) (G σ))
    (hk : ∀ σ s s', I σ s → Kept ((slay2 p STK σ).RL [tri (pS f) 1024, (1, 0, STK)]) s s' → I σ s') :
    SPiece p STK (fun σ s => I σ s ∧ PolyIs s.mem (SL p STK σ f) (F σ))
      (fun σ s => I σ s ∧ PolyIs s.mem (SL p STK σ f) (add (F σ) (G σ))) (addAt P (pS f) (pS g)) := by
  refine ⟨fun σ s _ ⟨h, hf⟩ => ?_, rel_of (RelCT.exists_ fun σ => KeyGen.add_tr hP.add hS (m σ)
    (P := fun x y => Two (slay2 p STK σ) sWb2 STK x y ∧ Reduced x.mem (SL p STK σ f) ∧ Reduced x.mem (SL p STK σ g) ∧
      Reduced y.mem (SL p STK σ f) ∧ Reduced y.mem (SL p STK σ g)) fun _ _ h => ⟨h.1.1, h.1.2.1, h.1.2.2, h.2⟩)
    fun σ₁ _ _ _ _ _ pub h₁ h₂ => ⟨σ₁, sc2_twoL pub (hI _ _ h₁.1) (hI _ _ h₂.1), h₁.2.1, (hg _ _ h₁.1).1,
      by rw [SL_pub pub]; exact h₂.2.1, by rw [SL_pub pub]; exact (hg _ _ h₂.1).1⟩⟩
  unfold addAt
  refine KeyGen.add_ok hP.add (hI _ _ h).site hS (m σ) hf.1 (hg _ _ h).1 fun s' k' hq => ⟨hk _ _ _ h k', ?_⟩
  have e1 : polyAt s.mem (lpa (slay2 p STK σ) (pS f)) = F σ := hf.2
  have e2 : polyAt s.mem (lpa (slay2 p STK σ) (pS g)) = G σ := (hg _ _ h).2
  rw [e1, e2] at hq
  exact hq

theorem subP_piece {f g : Nat} (m : ∀ σ, KeyGen.AddOk (slay2 p STK σ) sWb2 (pS f) (pS g)) {F G : State → Poly}
    (hg : ∀ σ s, I σ s → PolyIs s.mem (SL p STK σ g) (G σ))
    (hk : ∀ σ s s', I σ s → Kept ((slay2 p STK σ).RL [tri (pS f) 1024, (1, 0, STK)]) s s' → I σ s') :
    SPiece p STK (fun σ s => I σ s ∧ PolyIs s.mem (SL p STK σ f) (F σ))
      (fun σ s => I σ s ∧ PolyIs s.mem (SL p STK σ f) (sub (F σ) (G σ))) (subAt P (pS f) (pS g)) := by
  refine ⟨fun σ s _ ⟨h, hf⟩ => ?_, rel_of (RelCT.exists_ fun σ => KeyGen.sub_tr hP.sub hS (m σ)
    (P := fun x y => Two (slay2 p STK σ) sWb2 STK x y ∧ Reduced x.mem (SL p STK σ f) ∧ Reduced x.mem (SL p STK σ g) ∧
      Reduced y.mem (SL p STK σ f) ∧ Reduced y.mem (SL p STK σ g)) fun _ _ h => ⟨h.1.1, h.1.2.1, h.1.2.2, h.2⟩)
    fun σ₁ _ _ _ _ _ pub h₁ h₂ => ⟨σ₁, sc2_twoL pub (hI _ _ h₁.1) (hI _ _ h₂.1), h₁.2.1, (hg _ _ h₁.1).1,
      by rw [SL_pub pub]; exact h₂.2.1, by rw [SL_pub pub]; exact (hg _ _ h₂.1).1⟩⟩
  unfold subAt
  refine KeyGen.sub_ok hP.sub (hI _ _ h).site hS (m σ) hf.1 (hg _ _ h).1 fun s' k' hq => ⟨hk _ _ _ h k', ?_⟩
  have e1 : polyAt s.mem (lpa (slay2 p STK σ) (pS f)) = F σ := hf.2
  have e2 : polyAt s.mem (lpa (slay2 p STK σ) (pS g)) = G σ := (hg _ _ h).2
  rw [e1, e2] at hq
  exact hq

/-- The call of `vg_mldsa_norm_lt`, its result in `r3`. -/
theorem normP_piece {f B : Nat} (pf : ∀ σ, PtrIn (slay2 p STK σ) (pS f) 1024)
    (hfs : ∀ σ, sepAll (slay2 p STK σ).sizes (0, oP f, 1024) [(1, 0, STK)] = true) (hB : B < 2 ^ 31) {F : State → Poly}
    (hk : ∀ σ s s', I σ s → Kept ((slay2 p STK σ).RL [(1, 0, STK)]) s s' → I σ s') :
    SPiece p STK (fun σ s => I σ s ∧ PolyIs s.mem (SL p STK σ f) (F σ))
      (fun σ s => (I σ s ∧ PolyIs s.mem (SL p STK σ f) (F σ)) ∧
        (s.gpr .r3).setWidth 32 = (if normRq [F σ] < B then 1 else 0))
      (callAt "vg_mldsa_norm_lt" P.normLt (KeyGen.nlArgs (pS f) B)) := by
  refine ⟨fun σ s _ ⟨h, hf⟩ => ?_, rel_of (RelCT.exists_ fun σ => KeyGen.nl_tr hP.normLt hS (pf σ) hB
    (P := fun x y => Two (slay2 p STK σ) sWb2 STK x y ∧ Reduced x.mem (SL p STK σ f) ∧ Reduced y.mem (SL p STK σ f))
      fun _ _ h => ⟨h.1.1, h.1.2.1, h.1.2.2, h.2.1, h.2.2⟩)
    fun σ₁ _ _ _ _ _ pub h₁ h₂ => ⟨σ₁, sc2_twoL pub (hI _ _ h₁.1) (hI _ _ h₂.1), h₁.2.1, by
      rw [SL_pub pub]; exact h₂.2.1⟩⟩
  refine KeyGen.nl_ok hP.normLt (hI _ _ h).site hS (pf σ) hB hf.1 fun s' k' hq => ⟨⟨hk _ _ _ h k', ?_⟩, ?_⟩
  · exact polyIs_keepW (hI _ _ h).site.ok k'.frame (hfs σ) (by decide) rfl hf
  · have e : polyAt s.mem (lpa (slay2 p STK σ) (pS f)) = F σ := hf.2
    rw [e] at hq
    exact hq

theorem lbP_piece {r o g2 : Nat} (m : ∀ σ, KeyGen.BitsOk (slay2 p STK σ) sWb2 (pS r) g2 (pS o)) {F : State → Poly}
    (hr : ∀ σ s, I σ s → PolyIs s.mem (SL p STK σ r) (F σ))
    (hk : ∀ σ s s', I σ s → Kept ((slay2 p STK σ).RL [tri (pS o) 1024, (1, 0, STK)]) s s' → I σ s') :
    SPiece p STK I (fun σ s => I σ s ∧ PolyIs s.mem (SL p STK σ o) ((F σ).map fun c => ofInt (lowBits g2 c)))
      (lowBitsAt P (pS r) g2 (pS o)) := by
  refine ⟨fun σ s _ h => ?_, rel_of (RelCT.exists_ fun σ => KeyGen.lb_tr hP.lowBits hS (m σ)
    (P := fun x y => Two (slay2 p STK σ) sWb2 STK x y ∧ Reduced x.mem (SL p STK σ r) ∧ Reduced y.mem (SL p STK σ r))
      fun _ _ h => ⟨h.1.1, h.1.2.1, h.1.2.2, h.2.1, h.2.2⟩)
    fun σ₁ _ _ _ _ _ pub h₁ h₂ => ⟨σ₁, sc2_twoL pub (hI _ _ h₁) (hI _ _ h₂), (hr _ _ h₁).1, by
      rw [SL_pub pub]; exact (hr _ _ h₂).1⟩⟩
  unfold lowBitsAt
  refine KeyGen.lb_ok hP.lowBits (hI _ _ h).site hS (m σ) (hr _ _ h).1 fun s' k' hq => ⟨hk _ _ _ h k', ?_⟩
  have e : polyAt s.mem (lpa (slay2 p STK σ) (pS r)) = F σ := (hr _ _ h).2
  rw [e] at hq
  exact hq

end

/-! ## `r24 ← r24 ∧ r3` -/

/-- `1` if `a`, else `0`. -/
abbrev bit (a : Prop) [Decidable a] : BitVec 64 := if a then 1 else 0

theorem bit_and {a b : Prop} [Decidable a] [Decidable b] {x : BitVec 64}
    (hx : x.setWidth 32 = if b then 1 else 0) : bit a &&& zx x = bit (a ∧ b) := by
  by_cases ha : a <;> by_cases hb : b <;> simp only [bit, zx, hx, ha, hb, ite_true, ite_false, and_true,
    and_false] <;> decide

theorem bit_congr {a b : Prop} [Decidable a] [Decidable b] (h : a ↔ b) : bit a = bit b := by
  by_cases ha : a
  · rw [show bit a = 1 from VG.Proof.MlDsa.KeyGen.ifp ha _ _, show bit b = 1 from VG.Proof.MlDsa.KeyGen.ifp (h.mp ha) _ _]
  · rw [show bit a = 0 from VG.Proof.MlDsa.KeyGen.ifn ha _ _,
      show bit b = 0 from VG.Proof.MlDsa.KeyGen.ifn (fun hb => ha (h.mpr hb)) _ _]

theorem forall_lt_succ {Q : Nat → Prop} {r : Nat} : ((∀ j < r, Q j) ∧ Q r) ↔ ∀ j < r + 1, Q j :=
  ⟨fun ⟨h1, h2⟩ j hj => by
    rcases (by omega_using [hj] : j < r ∨ j = r) with hj | rfl
    exacts [h1 j hj, h2], fun h => ⟨fun j hj => h j (by omega_using [hj]), h r (by omega_using [])⟩⟩

section
variable {p : Params} {STK : Nat} {J J' : State → State → Prop} (hJ : ∀ σ s, J σ s → SC2 p STK σ s)
include hJ

/-- `and24`, from an invariant `J` that implies `SC2`. -/
theorem and24_piece
    (h : ∀ σ s s', J σ s → Regs2 s s' → s'.gpr .r24 = s.gpr .r24 &&& zx (s.gpr .r3) → J' σ s') :
    SPiece p STK J J' (.block and24) :=
  ⟨fun σ s _ hs => WP.mono (and24_ok s) fun s' ⟨_, e24, r⟩ => h σ s s' hs r e24,
    srel2 hJ and24_taint⟩

end

end VG.Proof.MlDsa.PPC64LE.Sign
