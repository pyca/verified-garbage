module

public import VerifiedGarbage.Impl.MlDsa.PPC64LE.Sample.Pair
public import VerifiedGarbage.Proof.MlDsa.PPC64LE.KeyGen.CallSP
public import VerifiedGarbage.Proof.MlDsa.PPC64LE.KeyGen.Samp
public import VerifiedGarbage.Proof.MlDsa.PPC64LE.KeyGen.Site
public import VerifiedGarbage.Proof.MlDsa.Sample.RejNtt
public import VerifiedGarbage.Proof.MlDsa.Sign.Mem
public import VerifiedGarbage.Proof.MlKem.PPC64LE.PairCT
import VerifiedGarbage.Proof.Framework.Covers
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.PPC64LE.RegUpd
import VerifiedGarbage.Proof.Framework.PPC64LE.RelCT
import VerifiedGarbage.Proof.Framework.PPC64LE.Run
import VerifiedGarbage.Proof.MlDsa.PPC64LE.Sample.Pro
import VerifiedGarbage.Proof.MlDsa.PPC64LE.Sample.RejNttCT
import VerifiedGarbage.Proof.MlDsa.Sign.Bounds
meta import VerifiedGarbage.Impl.MlDsa.PPC64LE.Sample.Pair
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.MlDsa.PPC64LE.Sample.RejNttCT
meta import VerifiedGarbage.Proof.MlDsa.Sample.RejNtt
meta import VerifiedGarbage.Proof.MlKem.PPC64LE.PairCT

/-!
# ML-DSA on PPC64LE: `vg_mldsa_rej_ntt_x2`

`vg_mldsa_rej_ntt_from`'s contract (`kFrom`): `RejNTTPoly` of the seed,
from the first 840 bytes of the seed's XOF output already in its working
space, which `RejNtt.correctFrom` and `RejNtt.from_ct` prove; and so the
sampler of ML-KEM's two-stream function that it is (`mldsaFrom`), whose
contract and proofs are that function's for any such sampler (`kPair`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.PPC64LE.Sample.Pair

open VG VG.PPC64LE
open VG.Proof.MlKem.PPC64LE (mkK mkK_ok regsEq)
open VG.Proof.MlKem.PPC64LE.Pair (FromFn FromCT kPairOf kPairOf_ok kPairOf_ct)
open VG.Proof.MlDsa.Sample (rnFold toPoly)
open VG.Proof.MlDsa (PolyIs)
open VG.Spec.MlDsa (Zq G)

/-- The coefficients `vg_mldsa_rej_ntt_from` samples from the seed `B`:
those of the first 840 bytes of output if there are 256 of them, and those
of 1008 bytes otherwise. -/
def Lr (B : List Byte) : List Zq :=
  if (rnFold [] (G B (3 * 280))).length = 256 then rnFold [] (G B (3 * 280)) else rnFold [] (G B (3 * 336))

/-- Its result. -/
def R (B : List Byte) (r : BitVec 64) : Prop := r = if (Lr B).length = 256 then 1 else 0

/-- Its output. -/
def P (B : List Byte) (m : Mem) (O : Addr) : Prop := (Lr B).length = 256 → PolyIs m O (toPoly (Lr B))

/-- `vg_mldsa_rej_ntt_from`'s contract. -/
def kFrom : Contract isa := mkK
  (fun s => MlKem.PPC64LE.Sample.Pre s ∧
    Spec.Sha3.bytesAt s.mem (MlKem.PPC64LE.Sample.S s + BitVec.ofNat 64 840) 840 =
      Spec.MlKem.xof (MlKem.PPC64LE.Sample.B s) 840)
  (fun s₀ s => R (MlKem.PPC64LE.Sample.B s₀) (s.gpr .r3) ∧
    P (MlKem.PPC64LE.Sample.B s₀) s.mem (MlKem.PPC64LE.Sample.A s₀))
  (fun a b => regsEq [.r3, .r4, .r5] a b ∧ MlKem.PPC64LE.Sample.B a = MlKem.PPC64LE.Sample.B b)

private theorem spOk_of {s : State} (hp : MlKem.PPC64LE.Sample.Pre s) : SpOk (RejNtt.spOf s) s :=
  ⟨by rw [hp.rd]; exact List.mem_singleton_self _, hp.wr, hp.seed_a, hp.seed_s, hp.a_s, hp.b_seed, hp.b_a,
    hp.b_s, show (34 : Nat) < 2 ^ 64 by decide, hp.fa, hp.fs, hp.sp48⟩

theorem kFrom_ok : ∀ s, kFrom.pre s →
    ∃ t s', Exec isa Impl.MlDsa.PPC64LE.Sample.rejFrom s t s' ∧ abiPreserved s s' ∧ kFrom.post s s' :=
  mkK_ok fun _ ⟨hp, hb⟩ => WP.mono (RejNtt.correctFrom (spOk_of hp) hb) fun _ ⟨h3, hpoly, ha⟩ =>
    ⟨ha.1, ha.2.1, ha.2.2, h3, hpoly⟩

theorem from_sdepth : sdepth Impl.MlDsa.PPC64LE.Sample.rejFrom ≤ 48 := by lit_decide

/-- `vg_mldsa_rej_ntt_from`, on five blocks of each stream. -/
def mldsaFrom : FromFn false where
  name := Impl.MlDsa.PPC64LE.Sample.fromName
  code := Impl.MlDsa.PPC64LE.Sample.rejFrom
  nb := 5
  nb_pos := by decide
  nb_le := by decide
  R := R
  P := P
  P_frame hf hd h hl := Sign.polyIs_frame hf hd (h hl)
  k := kFrom
  k_ok := kFrom_ok
  depth := from_sdepth
  view _ hp hb := ⟨hp.pre, by rw [MlKem.PPC64LE.Pair.out_false] at hb; exact hb⟩
  post _ _ _ h := h

theorem kFrom_ct : ConstantTime isa kFrom.pre kFrom.pub Impl.MlDsa.PPC64LE.Sample.rejFrom :=
  fun s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ ⟨⟨hsp, hr⟩, hb⟩ e₁ e₂ =>
    (RejNtt.from_ct ⟨spOk_of h₁.1, spOk_of h₂.1, hsp, hr .r3 (by simp), hr .r4 (by simp), hr .r5 (by simp), hb⟩
      h₁.2 h₂.2 s₁ s₂ t₁ t₂ s₁' s₂' ⟨rfl, rfl⟩ e₁ e₂).1

theorem mldsaFrom_ct : FromCT mldsaFrom Eq := ⟨kFrom_ct, fun _ _ hr hb => ⟨hr, hb⟩⟩

/-- `vg_mldsa_rej_ntt_x2`'s contract: `RejNTTPoly` of each seed, as
`vg_mldsa_rej_ntt_from` samples it, whether each finished in `r3` and `r4`. -/
abbrev kPair : Contract isa := kPairOf mldsaFrom

theorem kPair_ok : ∀ s, kPair.pre s →
    ∃ t s', Exec isa Impl.MlDsa.PPC64LE.Sample.rejPair s t s' ∧ abiPreserved s s' ∧ kPair.post s s' :=
  kPairOf_ok mldsaFrom

theorem kPair_ct : ConstantTime isa kPair.pre kPair.pub Impl.MlDsa.PPC64LE.Sample.rejPair :=
  kPairOf_ct mldsaFrom_ct

theorem pair_sdepth : sdepth Impl.MlDsa.PPC64LE.Sample.rejPair ≤ 48 := by lit_decide

end VG.Proof.MlDsa.PPC64LE.Sample.Pair

end

/-!
# ML-DSA on PPC64LE: calling `vg_mldsa_rej_ntt_x2` on the buffers of a `Site`

As for the other primitives (`CallSP.lean`): a call of the two-stream
sampler with its arguments pointers into the buffers of a `Site` and the
two indices, `x + 256 y` for the seed `ρ ‖ x ‖ y`: its precondition from
the layout (`r2_preS`), what the call changes and what it leaves of each
stream (`Str`: its result 0 or 1, and `RejNTTPoly` of the seed within
`maxBounds` at the output if 1, or `RejNTTPoly` not finishing within
`minBounds` if 0; `r2_ok`), and that two runs of it with the same pointers
and `ρ` leak the same (`r2_tr`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.PPC64LE.KeyGen

open VG VG.PPC64LE VG.Proof.MlKem.PPC64LE
open VG.Impl.MlDsa.PPC64LE.KeyGen
open VG.Spec.MlDsa
open VG.Spec.Sha3 (bytesAt)

/-- What a stream leaves: its result `r` and the polynomial at `O`, for the
seed `B`. -/
structure Str (B : List Byte) (r : BitVec 64) (m : Mem) (O : Addr) : Prop where
  r01 : r = 0 ∨ r = 1
  ok : r = 1 → (rejNTTPoly maxBounds.rejNTT B).isSome ∧ PolyIs m O ((rejNTTPoly maxBounds.rejNTT B).getD zero)
  bad : r = 0 → rejNTTPoly minBounds.rejNTT B = none
  /-- The result is a function of the seed. -/
  det : r = if (Sample.Pair.Lr B).length = 256 then 1 else 0

theorem str_of {B : List Byte} {r : BitVec 64} {m : Mem} {O : Addr} (hR : Sample.Pair.R B r)
    (hP : Sample.Pair.P B m O) : Str B r m O := by
  unfold Sample.Pair.R at hR
  unfold Sample.Pair.P at hP
  by_cases h : (Sample.Pair.Lr B).length = 256
  · rw [ite_eq_left h] at hR
    subst hR
    obtain ⟨b, hb, e⟩ : ∃ b, b ≤ maxBounds.rejNTT ∧ rejNTTPoly b B = some (Proof.MlDsa.Sample.toPoly (Sample.Pair.Lr B)) := by
      unfold Sample.Pair.Lr at h ⊢
      by_cases h1 : (Proof.MlDsa.Sample.rnFold [] (G B (3 * 280))).length = 256
      · rw [ite_eq_left h1] at h ⊢; exact ⟨_, by decide, Proof.MlDsa.Sample.rejNTT_some h1⟩
      · rw [ite_eq_right h1] at h ⊢; exact ⟨_, by decide, Proof.MlDsa.Sample.rejNTT_some h⟩
    have em := Proof.MlDsa.Sign.rejNTTPoly_mono hb e
    refine ⟨.inr rfl, fun _ => ⟨by rw [em]; rfl, by rw [em]; exact hP h⟩, fun e0 => absurd e0 (by decide), (ite_eq_left h).symm⟩
  · rw [ite_eq_right h] at hR
    subst hR
    refine ⟨.inl rfl, fun e1 => absurd e1 (by decide), fun _ => ?_, (ite_eq_right h).symm⟩
    unfold Sample.Pair.Lr at h
    by_cases h1 : (Proof.MlDsa.Sample.rnFold [] (G B (3 * 280))).length = 256
    · rw [ite_eq_left h1] at h; exact absurd h1 h
    · rw [ite_eq_right h1] at h
      exact Proof.MlDsa.Sample.rejNTT_none (B := 3 * 336) (by decide) (by decide) h

/-- `r24 ← r24 ∧ r3 ∧ r4`. -/
theorem and2_ok (s : State) :
    WP isa (.block and2) s fun s' => s'.gpr .r24 = s.gpr .r24 &&& s.gpr .r3 &&& s.gpr .r4 ∧
      s'.gpr .r3 = s.gpr .r3 ∧ Regs2 s s' := by
  crun [and2]
  refine ⟨fun r _ h24 => ?_, rfl, rfl, rfl, rfl⟩
  simp [h24]

/-! ## `vg_mldsa_rej_ntt_x2` -/

section
variable {L : Lay} {Wb : List Nat} {STK : Nat} {rho a0 a1 w : Ptr} {x0 y0 x1 y1 : Nat}

/-- The index of the seed `ρ ‖ x ‖ y`. -/
abbrev idxOf (x y : Nat) : Nat := x + 256 * y

abbrev r2Args (rho a0 a1 w : Ptr) (x0 y0 x1 y1 : Nat) : List (Reg × Arg) := pairArgs rho a0 a1 w x0 y0 x1 y1
abbrev r2Rd (L : Lay) (rho : Ptr) : List Region := [L.R (ix rho.1) rho.2 32]
abbrev r2Wr (L : Lay) (a0 a1 w : Ptr) : List Region :=
  [L.R (ix a0.1) a0.2 1024, L.R (ix a1.1) a1.2 1024, L.R (ix w.1) w.2 4752]

/-- The facts `vg_mldsa_rej_ntt_x2` needs of its pointers and indices. -/
structure R2Ok (L : Lay) (Wb : List Nat) (rho a0 a1 w : Ptr) (x0 y0 x1 y1 : Nat) : Prop where
  pr : PtrIn L rho 32
  p0 : PtrIn L a0 1024
  p1 : PtrIn L a1 1024
  pw : PtrIn L w 4752
  w0 : ix a0.1 ∈ Wb
  w1 : ix a1.1 ∈ Wb
  ww : ix w.1 ∈ Wb
  x0 : x0 < 256
  y0 : y0 < 256
  x1 : x1 < 256
  y1 : y1 < 256
  d1 : sepB L.sizes (tri rho 32) (tri a0 1024) = true
  d2 : sepB L.sizes (tri rho 32) (tri a1 1024) = true
  d3 : sepB L.sizes (tri rho 32) (tri w 4752) = true
  d4 : sepB L.sizes (tri a0 1024) (tri a1 1024) = true
  d5 : sepB L.sizes (tri a0 1024) (tri w 4752) = true
  d6 : sepB L.sizes (tri a1 1024) (tri w 4752) = true

theorem R2Ok.hg (m : R2Ok L Wb rho a0 a1 w x0 y0 x1 y1) : glueOk (r2Args rho a0 a1 w x0 y0 x1 y1) = true := by
  have := m.x0; have := m.y0; have := m.x1; have := m.y1
  simp [pairArgs, glueOk, argReg, m.pr.1, m.p0.1, m.p1.1, m.pw.1, argOk_imm (show x0 + 256 * y0 < 2 ^ 31 by omega_using [m.x0, m.y0]),
    argOk_imm (show x1 + 256 * y1 < 2 ^ 31 by omega_using [m.x1, m.y1])]

theorem r2Args_nodup : ((r2Args rho a0 a1 w x0 y0 x1 y1).map Prod.fst).Nodup := by
  simp only [pairArgs, List.map_cons, List.map_nil]; decide

theorem r2_vg {s : State} (hs : Site L Wb STK s) (m : R2Ok L Wb rho a0 a1 w x0 y0 x1 y1) (rd wr : List Region) :
    (view (glueSt s (r2Args rho a0 a1 w x0 y0 x1 y1)) rd wr).gpr .r3 = lpa L rho ∧
    (view (glueSt s (r2Args rho a0 a1 w x0 y0 x1 y1)) rd wr).gpr .r4 = lpa L a0 ∧
    (view (glueSt s (r2Args rho a0 a1 w x0 y0 x1 y1)) rd wr).gpr .r5 = lpa L a1 ∧
    (view (glueSt s (r2Args rho a0 a1 w x0 y0 x1 y1)) rd wr).gpr .r6 = lpa L w ∧
    (view (glueSt s (r2Args rho a0 a1 w x0 y0 x1 y1)) rd wr).gpr .r7 = BitVec.ofNat 64 (idxOf x0 y0) ∧
    (view (glueSt s (r2Args rho a0 a1 w x0 y0 x1 y1)) rd wr).gpr .r8 = BitVec.ofNat 64 (idxOf x1 y1) :=
  ⟨hs.vG m.hg r2Args_nodup (by simp [pairArgs]) m.pr.1 (by decide) _ _, hs.vG m.hg r2Args_nodup (by simp [pairArgs]) m.p0.1 (by decide) _ _,
    hs.vG m.hg r2Args_nodup (by simp [pairArgs]) m.p1.1 (by decide) _ _, hs.vG m.hg r2Args_nodup (by simp [pairArgs]) m.pw.1 (by decide) _ _,
    vI m.hg r2Args_nodup (by simp [pairArgs]) (by decide) _ _, vI m.hg r2Args_nodup (by simp [pairArgs]) (by decide) _ _⟩

theorem r2_cov {s : State} (hs : Site L Wb STK s) (m : R2Ok L Wb rho a0 a1 w x0 y0 x1 y1) :
    Covers (r2Rd L rho ++ r2Wr L a0 a1 w) (s.rd ++ s.wr) ∧ Covers (r2Wr L a0 a1 w) s.wr :=
  ⟨Covers.append_left (Covers.cons (hs.crE m.pr) Covers.nil)
    (Covers.right (Covers.cons (hs.cwE m.p0 m.w0) (Covers.cons (hs.cwE m.p1 m.w1)
      (Covers.cons (hs.cwE m.pw m.ww) Covers.nil)))),
    Covers.cons (hs.cwE m.p0 m.w0) (Covers.cons (hs.cwE m.p1 m.w1) (Covers.cons (hs.cwE m.pw m.ww) Covers.nil))⟩

theorem r2_preS {s : State} (hs : Site L Wb STK s) (m : R2Ok L Wb rho a0 a1 w x0 y0 x1 y1) :
    Sample.Pair.kPair.pre (view (glueSt s (r2Args rho a0 a1 w x0 y0 x1 y1)) (r2Rd L rho) (r2Wr L a0 a1 w)) := by
  have hsp := view_glue_sp s (r2Args rho a0 a1 w x0 y0 x1 y1) (r2Rd L rho) (r2Wr L a0 a1 w)
  obtain ⟨g3, g4, g5, g6, g7, g8⟩ := r2_vg hs m (r2Rd L rho) (r2Wr L a0 a1 w)
  have h48 := hs.s48
  have := m.x0; have := m.y0; have := m.x1; have := m.y1
  refine ⟨by rw [hsp]; exact Nat.le_trans h48 hs.spk, by simp only [Pair.RHO, g3]; rfl,
    by simp only [Pair.O0, Pair.O1, Pair.S, g4, g5, g6]; rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩ <;> simp only [Pair.RHO, Pair.O0, Pair.O1, Pair.S, Pair.STK, Impl.MlKem.PPC64LE.Pair.size, Impl.MlKem.PPC64LE.Pair.sw, g3, g4, g5, g6,
      g7, g8, Proof.MlKem.polyRegion, idxOf]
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
  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [m.x0, m.y0])]; omega_using [m.x0, m.y0]
  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [m.x1, m.y1])]; omega_using [m.x1, m.y1]

/-- The seed of an index, as the function sees it. -/
theorem seed_idx {x y : Nat} (hx : x < 256) (hy : y < 256) :
    [(BitVec.ofNat 64 (idxOf x y)).setWidth 8, (BitVec.ofNat 64 (idxOf x y) >>> 8).setWidth 8] =
      [BitVec.ofNat 8 x, BitVec.ofNat 8 y] := by
  have e1 : (BitVec.ofNat 64 (idxOf x y)).setWidth 8 = BitVec.ofNat 8 x := by
    apply BitVec.eq_of_toNat_eq
    simp only [idxOf, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  have e2 : (BitVec.ofNat 64 (idxOf x y) >>> 8).setWidth 8 = BitVec.ofNat 8 y := by
    apply BitVec.eq_of_toNat_eq
    simp only [idxOf, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    omega
  rw [e1, e2]

/-- The seed `ρ ‖ x ‖ y`. -/
abbrev seedOf (m : Mem) (rho : Addr) (x y : Nat) : List Byte := bytesAt m rho 32 ++ [BitVec.ofNat 8 x, BitVec.ofNat 8 y]

theorem r2_B {s : State} (hs : Site L Wb STK s) (m : R2Ok L Wb rho a0 a1 w x0 y0 x1 y1) (rd wr : List Region) :
    Pair.B false (view (glueSt s (r2Args rho a0 a1 w x0 y0 x1 y1)) rd wr) 0 = seedOf s.mem (lpa L rho) x0 y0 ∧
    Pair.B false (view (glueSt s (r2Args rho a0 a1 w x0 y0 x1 y1)) rd wr) 1 = seedOf s.mem (lpa L rho) x1 y1 := by
  obtain ⟨g3, -, -, -, g7, g8⟩ := r2_vg hs m rd wr
  simp only [Pair.B, Pair.idx, Pair.RHO, g3, g7, g8, view_glue_mem, ite_true, show (1 : Nat) ≠ 0 by decide, ite_false]
  exact ⟨congrArg _ (seed_idx m.x0 m.y0), congrArg _ (seed_idx m.x1 m.y1)⟩

theorem r2_ok {s : State} (hs : Site L Wb STK s) (m : R2Ok L Wb rho a0 a1 w x0 y0 x1 y1)
    {Q : State → Prop}
    (hQ : ∀ s', Kept (L.RL [tri a0 1024, tri a1 1024, tri w 4752, (1, 0, STK)]) s s' →
      Str (seedOf s.mem (lpa L rho) x0 y0) (s'.gpr .r3) s'.mem (lpa L a0) →
      Str (seedOf s.mem (lpa L rho) x1 y1) (s'.gpr .r4) s'.mem (lpa L a1) → Q s') :
    WP isa (pairAt rho a0 a1 w x0 y0 x1 y1) s Q := by
  obtain ⟨c1, c2⟩ := r2_cov hs m
  refine callV Sample.Pair.kPair_ok (hs.depth Sample.Pair.pair_sdepth hs.s48) m.hg (r2_preS hs m) c1 c2
    fun s' hk hp => hQ s' (hs.keptW [tri a0 1024, tri a1 1024, tri w 4752] (Nat.le_trans Sample.Pair.pair_sdepth hs.s48) hk) ?_ ?_
  all_goals
    obtain ⟨-, g4, g5, -⟩ := r2_vg hs m (r2Rd L rho) (r2Wr L a0 a1 w)
    obtain ⟨b0, b1⟩ := r2_B hs m (r2Rd L rho) (r2Wr L a0 a1 w)
    obtain ⟨h3, h4, p0, p1⟩ := hp
    simp only [Pair.O0, Pair.O1, g4, g5, b0, b1, State.withRegions_gpr, State.withRegions_mem] at h3 h4 p0 p1
  exacts [str_of h3 p0, str_of h4 p1]

theorem r2_tr (m : R2Ok L Wb rho a0 a1 w x0 y0 x1 y1) {P : State → State → Prop}
    (hP : ∀ x y, P x y → Site L Wb STK x ∧ Site L Wb STK y ∧ x.sp = y.sp ∧
      bytesAt x.mem (lpa L rho) 32 = bytesAt y.mem (lpa L rho) 32) :
    RelCT isa P (pairAt rho a0 a1 w x0 y0 x1 y1) fun _ _ => True := by
  refine callV_tr Sample.Pair.kPair_ok Sample.Pair.kPair_ct m.hg fun x y hxy => ?_
  obtain ⟨hx, hy, hsp, hl⟩ := hP x y hxy
  obtain ⟨gx3, gx4, gx5, gx6, -⟩ := r2_vg hx m (r2Rd L rho) (r2Wr L a0 a1 w)
  obtain ⟨gy3, gy4, gy5, gy6, -⟩ := r2_vg hy m (r2Rd L rho) (r2Wr L a0 a1 w)
  obtain ⟨bx0, bx1⟩ := r2_B hx m (r2Rd L rho) (r2Wr L a0 a1 w)
  obtain ⟨by0, by1⟩ := r2_B hy m (r2Rd L rho) (r2Wr L a0 a1 w)
  refine ⟨r2Rd L rho, r2Wr L a0 a1 w, r2_preS hx m, r2_preS hy m, ⟨⟨?_, fun r hr => ?_⟩, ?_, ?_⟩,
    (r2_cov hx m).1, (r2_cov hx m).2, (r2_cov hy m).1, (r2_cov hy m).2⟩
  · rw [view_glue_sp, view_glue_sp, hsp]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    exacts [gx3.trans gy3.symm, gx4.trans gy4.symm, gx5.trans gy5.symm, gx6.trans gy6.symm]
  · rw [bx0, by0]; simp only [seedOf, hl]
  · rw [bx1, by1]; simp only [seedOf, hl]

/-- The result of a stream, a function of its seed. -/
abbrev resOf (B : List Byte) : BitVec 64 := if (Sample.Pair.Lr B).length = 256 then 1 else 0

/-- Two runs of the call with the same pointers and `ρ` give the same results. -/
theorem r2_trR (m : R2Ok L Wb rho a0 a1 w x0 y0 x1 y1) {P : State → State → Prop}
    (hP : ∀ x y, P x y → Site L Wb STK x ∧ Site L Wb STK y ∧ x.sp = y.sp ∧
      bytesAt x.mem (lpa L rho) 32 = bytesAt y.mem (lpa L rho) 32) :
    RelCT isa P (pairAt rho a0 a1 w x0 y0 x1 y1) fun x y => x.gpr .r3 = y.gpr .r3 ∧ x.gpr .r4 = y.gpr .r4 := by
  intro s₁ s₂ t₁ t₂ s₁' s₂' hp e₁ e₂
  obtain ⟨ht, -⟩ := r2_tr m hP _ _ _ _ _ _ hp e₁ e₂
  obtain ⟨hx, hy, -, hl⟩ := hP _ _ hp
  obtain ⟨_, u₁, f₁, g₁⟩ := r2_ok hx m (Q := fun s' => s'.gpr .r3 = resOf (seedOf s₁.mem (lpa L rho) x0 y0) ∧
    s'.gpr .r4 = resOf (seedOf s₁.mem (lpa L rho) x1 y1)) fun _ _ a b => ⟨a.det, b.det⟩
  obtain ⟨_, u₂, f₂, g₂⟩ := r2_ok hy m (Q := fun s' => s'.gpr .r3 = resOf (seedOf s₂.mem (lpa L rho) x0 y0) ∧
    s'.gpr .r4 = resOf (seedOf s₂.mem (lpa L rho) x1 y1)) fun _ _ a b => ⟨a.det, b.det⟩
  obtain ⟨-, rfl⟩ := Exec.det e₁ f₁
  obtain ⟨-, rfl⟩ := Exec.det e₂ f₂
  refine ⟨ht, ?_, ?_⟩
  · rw [g₁.1, g₂.1, seedOf, seedOf, hl]
  · rw [g₁.2, g₂.2, seedOf, seedOf, hl]

end

/-! ## Two entries of `Â` in key generation

`expP p i` samples the entries `2i` and `2i + 1` of `Â` with one call of
`vg_mldsa_rej_ntt_x2`, whose working space is that of `s₁ ‖ s₂`, not yet
sampled: after it, `KSamp` holds of `2i + 2` entries (`expP_ok`), and two
runs leak the same, the masks being arithmetic on the results
(`expP_tr`). -/

section
open VG.Proof.MlDsa (polyAt coeffAt Reduced PolyIs)
open VG.Proof.MlDsa.KeyGen (seedA Good ifp ifn seedA_eq)

/-- What a stream leaves, as a sampler's `Outcome`. -/
theorem Str.outcome {B : List Byte} {r : BitVec 64} {m : Mem} {O : Addr} (h : Str B r m O) :
    Outcome (fun b => rejNTTPoly b.rejNTT B) (r.setWidth 32) (polyAt m O) ∧
      (r.setWidth 32 = 1 → Reduced m O) ∧ (r = 1 ↔ r.setWidth 32 = 1) := by
  rcases h.r01 with h0 | h1
  · subst h0
    exact ⟨.inr ⟨rfl, h.bad rfl⟩, fun e => absurd e (by decide), by decide⟩
  · subst h1
    obtain ⟨hs, hp⟩ := h.ok rfl
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hs
    refine ⟨.inl ⟨rfl, maxBounds, ?_⟩, fun _ => hp.1, by decide⟩
    show rejNTTPoly maxBounds.rejNTT B = some (polyAt m O)
    rw [hp.2, hx]; rfl

/-- A stream that succeeded sampled `RejNTTPoly` of its seed. -/
theorem Str.some {B : List Byte} {r : BitVec 64} {m : Mem} {O : Addr} (h : Str B r m O) (h1 : r = 1) :
    ∃ b : Nat, rejNTTPoly b B = some (polyAt m O) := by
  obtain ⟨hs, hp⟩ := h.ok h1
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hs
  exact ⟨maxBounds.rejNTT, by rw [hp.2, hx]; rfl⟩

theorem and3_w {a b c : BitVec 64} (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) (hc : c = 0 ∨ c = 1) :
    (a &&& b &&& c = 0 ∨ a &&& b &&& c = 1) ∧
      (a &&& b &&& c).setWidth 32 = a.setWidth 32 &&& b.setWidth 32 &&& c.setWidth 32 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> decide

/-- The check is the same for every pair of polynomials: its hint is computed once. -/
theorem sampled2_taint : ∀ j < 56, (VG.PPC64LE.taint.check (Taint.ofRegs [.r31])
    (sampled2 (sc (oP j)) (sc (oP (j + 1))))
    (VG.Taint.hintOf VG.PPC64LE.taint (Taint.ofRegs [.r31]) (sampled2 (sc 0) (sc 0)))).isSome = true := by
  decide +kernel

variable {p : Params} (hF : PFacts p) {STK : Nat}
include hF

/-- The arguments of the call of the pair `2i`, `2i + 1`. -/
theorem r2K_m {σ : State} {i : Nat} (hi : 2 * i + 1 < p.k * p.ℓ) :
    R2Ok (lay p STK σ) kWb (sc oSA) (aP (2 * i)) (aP (2 * i + 1)) (sP p 0)
      (2 * i % p.ℓ) (2 * i / p.ℓ) ((2 * i + 1) % p.ℓ) ((2 * i + 1) / p.ℓ) := by
  have hk := hF.k; have hl := hF.l; have hkl := hF.kl
  have q0 : 2 * i / p.ℓ < p.k := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm p.ℓ p.k]; omega_using [hi])
  have q1 : (2 * i + 1) / p.ℓ < p.k := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm p.ℓ p.k]; exact hi)
  have r0 : 2 * i % p.ℓ < p.ℓ := Nat.mod_lt _ (by omega_using [hl])
  have r1 : (2 * i + 1) % p.ℓ < p.ℓ := Nat.mod_lt _ (by omega_using [hl])
  exact ⟨⟨sc_ok (by decide), by lsep hF⟩, ⟨sc_ok (oP_lt (by omega_arith)), by lsep hF⟩,
    ⟨sc_ok (oP_lt (by omega_arith)), by lsep hF⟩, ⟨sc_ok (oP_lt (by omega_arith)), by lsep hF⟩,
    show ix Reg.r31 ∈ kWb by decide, show ix Reg.r31 ∈ kWb by decide, show ix Reg.r31 ∈ kWb by decide,
    by omega_using [r0, hl], by omega_using [q0, hk], by omega_using [r1, hl], by omega_using [q1, hk],
    by lsep hF, by lsep hF, by lsep hF, by lsep hF, by lsep hF, by lsep hF⟩

omit hF in
/-- The seed of entry `e`, from `ρ` at `SA`. -/
theorem seedK_eq {σ s : State} (h : K1 p STK σ s) (e : Nat) :
    seedOf s.mem (lpa (lay p STK σ) (sc oSA)) (e % p.ℓ) (e / p.ℓ) = seedA (rhoOf p σ) (e / p.ℓ) (e % p.ℓ) := by
  show bytesAt s.mem ((lay p STK σ).A 0 oSA) 32 ++ _ = _
  rw [h.sa, seedA_eq]

theorem expP_ok {i : Nat} (hi : 2 * i + 1 < p.k * p.ℓ) {σ s : State} (h : KSamp p STK σ (2 * i) 0 s) :
    WP isa (expP p i) s (KSamp p STK σ (2 * (i + 1)) 0) := by
  have hkl := hF.kl; have hl := hF.l; have hk := hF.k
  rw [show 2 * (i + 1) = 2 * i + 1 + 1 by omega_using []]
  have hs := h.k1.kc.site
  have hL := hs.ok
  have ha0 : PtrIn (lay p STK σ) (aP (2 * i)) 1024 := ⟨sc_ok (oP_lt (by omega_arith)), by lsep hF⟩
  have ha1 : PtrIn (lay p STK σ) (aP (2 * i + 1)) 1024 := ⟨sc_ok (oP_lt (by omega_arith)), by lsep hF⟩
  unfold expP sampled2
  -- the call
  refine WP.seq (r2_ok hs (r2K_m hF hi) fun s₃ k₃ st₀ st₁ => ?_)
  rw [seedK_eq h.k1] at st₀ st₁
  obtain ⟨o₀, red₀, w₀⟩ := st₀.outcome
  obtain ⟨o₁, red₁, w₁⟩ := st₁.outcome
  obtain h₃ := h.keep k₃ (by lsep hF [k1Chk, kcChk]) (fun e' he' => by lsep hF)
    (fun _ h => absurd h (Nat.not_lt_zero _))
  have hs₃ := h₃.k1.kc.site
  -- the results
  refine WP.seq (WP.mono (and2_ok s₃) fun s₄ ⟨e24, e3, r₄⟩ => ?_)
  have hs₄ := hs₃.regs2 r₄
  have g4 : s₄.gpr .r4 = s₃.gpr .r4 := r₄.gpr _ (by decide) (by decide)
  -- the masks: `a1` by `r4`, then `a0` by `r3`
  refine WP.seq (WP.mono (maskR_ok hs₄ (res := .r4) (by decide) ha1 (show ix Reg.r31 ∈ kWb by decide)
    (by rw [g4]; exact st₁.r01)) fun s₅ ⟨k₅, e5, co₁⟩ => ?_)
  have hs₅ := hs₄.kept k₅
  refine WP.mono (maskR_ok hs₅ (res := .r3) (by decide) ha0 (show ix Reg.r31 ∈ kWb by decide)
    (by rw [e5, e3]; exact st₀.r01)) fun s₆ ⟨k₆, _, co₀⟩ => ?_
  obtain ⟨A, S', hA, _, hG⟩ := h₃.ex
  have co₁' : ∀ t < 256, coeffAt s₅.mem ((lay p STK σ).A 0 (oP (2 * i + 1))) t =
      if s₄.gpr .r4 = 1 then coeffAt s₄.mem ((lay p STK σ).A 0 (oP (2 * i + 1))) t else 0 := co₁
  have co₀' : ∀ t < 256, coeffAt s₆.mem ((lay p STK σ).A 0 (oP (2 * i))) t =
      if s₅.gpr .r3 = 1 then coeffAt s₅.mem ((lay p STK σ).A 0 (oP (2 * i))) t else 0 := co₀
  -- `a1`, masked from `s₄`
  obtain ⟨pi₁, p1₁, _⟩ := masked_poly (m := s₄.mem) (m' := s₅.mem) (q := (lay p STK σ).A 0 (oP (2 * i + 1)))
    (r := (s₃.gpr .r4).setWidth 32) (fun e => by rw [r₄.mem]; exact red₁ e) fun t ht => by
      rw [co₁' t ht, g4]
      by_cases e : s₃.gpr .r4 = 1
      · rw [ifp e, ifp (w₁.mp e)]
      · rw [ifn e, ifn (fun e' => e (w₁.mpr e'))]
  -- `a0`, masked from `s₅`
  obtain ⟨pi₀, p1₀, _⟩ := masked_poly (m := s₅.mem) (m' := s₆.mem) (q := (lay p STK σ).A 0 (oP (2 * i)))
    (r := (s₃.gpr .r3).setWidth 32)
    (fun e => reduced_keepW hL k₅.frame (i := 0) (o := oP (2 * i)) (by lsep hF) (by decide) rfl
      (by rw [r₄.mem]; exact red₀ e)) fun t ht => by
      rw [co₀' t ht, e5, e3]
      by_cases e : s₃.gpr .r3 = 1
      · rw [ifp e, ifp (w₀.mp e)]
      · rw [ifn e, ifn (fun e' => e (w₀.mpr e'))]
  have q₀ : polyAt s₅.mem ((lay p STK σ).A 0 (oP (2 * i))) = polyAt s₃.mem ((lay p STK σ).A 0 (oP (2 * i))) := by
    rw [polyAt_keepW hL k₅.frame (i := 0) (o := oP (2 * i)) (by lsep hF) (by decide) rfl, r₄.mem]
  have q₁ : polyAt s₄.mem ((lay p STK σ).A 0 (oP (2 * i + 1))) = polyAt s₃.mem ((lay p STK σ).A 0 (oP (2 * i + 1))) := by
    rw [r₄.mem]
  obtain ⟨a01, aeq⟩ := and3_w h₃.r24 st₀.r01 st₁.r01
  have h24 : s₆.gpr .r24 = s₃.gpr .r24 &&& s₃.gpr .r3 &&& s₃.gpr .r4 := by
    rw [k₆.cs .r24 (by decide), k₅.cs .r24 (by decide), e24]
  refine ⟨((h₃.k1.regs2 r₄).keep k₅ (by lsep hF [k1Chk, kcChk])).keep k₆ (by lsep hF [k1Chk, kcChk]),
    by rw [h24]; exact a01,
    fun e' => if e' = 2 * i + 1 then polyAt s₅.mem ((lay p STK σ).A 0 (oP (2 * i + 1))) else
      if e' = 2 * i then polyAt s₆.mem ((lay p STK σ).A 0 (oP (2 * i))) else A e', S', fun e' he' => ?_,
    fun _ h => absurd h (Nat.not_lt_zero _), ?_⟩
  · dsimp only
    rcases (by omega_using [he'] : e' < 2 * i ∨ e' = 2 * i ∨ e' = 2 * i + 1) with he' | rfl | rfl
    · rw [ifn (by omega_using [he']), ifn (by omega_using [he'])]
      refine polyIs_keepW hL k₆.frame (i := 0) (o := oP e') (by lsep hF) (by decide) rfl
        (polyIs_keepW hL k₅.frame (i := 0) (o := oP e') (by lsep hF) (by decide) rfl ?_)
      rw [r₄.mem]; exact hA e' he'
    · rw [ifn (by omega_using []), ifp rfl]; exact pi₀
    · rw [ifp rfl]
      exact polyIs_keepW hL k₆.frame (i := 0) (o := oP (2 * i + 1)) (by lsep hF) (by decide) rfl pi₁
  · rw [h24, aeq]
    exact Proof.MlDsa.KeyGen.good_A hi (Proof.MlDsa.KeyGen.good_A (by omega_using [hi]) hG o₀
      fun e => (p1₀ e).trans q₀) o₁ fun e => (p1₁ e).trans q₁

/-- Two runs of the pair leak the same, in the same layout and with the same `ρ`. -/
theorem expP_two {i : Nat} (hi : 2 * i + 1 < p.k * p.ℓ) (σ : State) :
    RelCT isa (fun x y => Two (lay p STK σ) kWb STK x y ∧
      bytesAt x.mem ((lay p STK σ).A 0 oSA) 32 = bytesAt y.mem ((lay p STK σ).A 0 oSA) 32) (expP p i)
      fun _ _ => True := by
  have hkl := hF.kl
  unfold expP
  refine RelCT.seq (RelCT.two (fun _ _ h => h.1) (r2_tr (r2K_m hF hi) fun x y h => ⟨h.1.1, h.1.2.1, h.1.2.2, h.2⟩)
    fun x hs => r2_ok hs (r2K_m hF hi) fun _ k _ _ => ⟨_, k⟩) ?_
  exact taint31 (fun _ _ h => h) (sampled2_taint _ (by omega_using [hi, hkl]))

theorem expP_tr {i : Nat} (hi : 2 * i + 1 < p.k * p.ℓ) :
    RelCT isa (Rel2 (Pre p STK) (kgPub p) fun σ s => KSamp p STK σ (2 * i) 0 s) (expP p i) fun _ _ => True :=
  rel_of (Q := fun x y => ∃ σ, Two (lay p STK σ) kWb STK x y ∧
      bytesAt x.mem ((lay p STK σ).A 0 oSA) 32 = bytesAt y.mem ((lay p STK σ).A 0 oSA) 32)
    (RelCT.exists_ fun σ => expP_two hF hi σ) fun σ₁ _ _ _ _ _ pub h₁ h₂ =>
      ⟨σ₁, kc_twoL pub h₁.k1.kc h₂.k1.kc, by rw [h₁.k1.sa, lay_pub pub, h₂.k1.sa, rho_pub pub]⟩

theorem expP_piece {i : Nat} (hi : 2 * i + 1 < p.k * p.ℓ) :
    KPiece p STK (fun σ s => KSamp p STK σ (2 * i) 0 s) (fun σ s => KSamp p STK σ (2 * (i + 1)) 0 s) (expP p i) :=
  ⟨fun _ _ _ h => expP_ok hF hi h, expP_tr hF hi⟩

/-- The entries of `Â`, two at a time. -/
theorem sampA_piece :
    KPiece p STK (fun σ s => K1 p STK σ s ∧ s.gpr .r24 = 1) (fun σ s => KSamp p STK σ (p.k * p.ℓ) 0 s)
      (seqR (expP p) 0 (p.k * p.ℓ / 2)) := by
  have hkl := hF.kl; have e2 := hF.kl2
  refine Piece.mono (Piece.seqR (I := fun i σ s => KSamp p STK σ (2 * i) 0 s) (p.k * p.ℓ / 2) 0
    fun i _ hi => expP_piece hF (by omega_using [hi, e2])) (fun σ s _ h => KSamp.zero h.1 h.2) fun σ s _ h => ?_
  simp only [Nat.zero_add] at h
  rwa [Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero e2)] at h

end

end VG.Proof.MlDsa.PPC64LE.KeyGen
