module

public import VerifiedGarbage.Impl.MlDsa.PPC64LE.Sample.ExpandMask
public import VerifiedGarbage.Proof.MlKem.PPC64LE.PairCT
public import VerifiedGarbage.Proof.MlDsa.Sign.Mem
import VerifiedGarbage.Proof.MlDsa.PPC64LE.PreparedKey
public import VerifiedGarbage.Proof.MlDsa.PPC64LE.Pack.BitPack
import VerifiedGarbage.Proof.MlDsa.PPC64LE.Sample.Pro
import VerifiedGarbage.Proof.MlDsa.Verify.Bounds
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.MlKem.PPC64LE.Sample
import VerifiedGarbage.Proof.MlKem.PPC64LE.Add
import VerifiedGarbage.Proof.Framework.PPC64LE.Call
import VerifiedGarbage.Proof.Framework.PPC64LE.Exec
import VerifiedGarbage.Proof.Framework.PPC64LE.RegUpd
import VerifiedGarbage.Proof.Framework.PPC64LE.Taint
import VerifiedGarbage.Proof.Framework.Covers
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Impl.MlDsa.PPC64LE.Sample.ExpandMask
meta import VerifiedGarbage.Proof.MlKem.PPC64LE.PairCT
meta import VerifiedGarbage.Proof.MlDsa.Sign.Mem
meta import VerifiedGarbage.Proof.MlDsa.PPC64LE.PreparedKey
meta import VerifiedGarbage.Proof.MlDsa.PPC64LE.Pack.BitPack
meta import VerifiedGarbage.Proof.MlDsa.PPC64LE.Sample.Pro
meta import VerifiedGarbage.Proof.MlKem.PPC64LE.Sample
meta import VerifiedGarbage.Proof.MlKem.PPC64LE.Add
meta import VerifiedGarbage.Proof.Framework.PPC64LE.Taint
meta import VerifiedGarbage.Proof.Framework.Lit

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
