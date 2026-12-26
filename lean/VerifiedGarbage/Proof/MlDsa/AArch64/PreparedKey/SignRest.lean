module

public import VerifiedGarbage.Proof.MlDsa.AArch64.PreparedKey.ReadCache
public import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.OptimizedDecode
import VerifiedGarbage.Proof.MlDsa.PreparedKey.Values
public import VerifiedGarbage.Impl.MlDsa.AArch64.PreparedKey.Sign
import VerifiedGarbage.Proof.Framework.AArch64.Syms
public import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.OptimizedMasks
public import VerifiedGarbage.Proof.MlDsa.AArch64.Message.Depth
import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.PairedArtifactDepth
import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.OptimizedPairedChecksCorrect
import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.PhaseK
public import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.PhaseOCT
public import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.OptimizedLoopEnd
import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.CachedVerified
import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.Three
public import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.Inst
import VerifiedGarbage.Proof.MlDsa.AArch64.PreparedKey.Copy
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.MlKem.Mem

-- separate module: the matrix-expansion and bounded signing-loop refinements cost several seconds independently; keeping them separate spares rechecking them when the entry timing proof changes.

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Sign
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.Sign

theorem selectedPairedSignLoop_ok (v : Proof.Sha3.AArch64.Permutation)
    {p : Params} (hp : Ok3 p) {σ s : State}
    (h : LazyIK p 80 σ s) :
    WP isa (Impl.MlDsa.AArch64.Sign.Optimized.signLoopWith v.callee (primsWith v.callee) p
      (Impl.MlDsa.AArch64.Sign.Optimized.pairedChecks p)) s
      (LazyXS p 80 σ) := by
  apply pairedSignLoop_ok (keccak:=v) (prims_okWith (keccak:=v)) hp (bChk_ok hp)
    (checks:=Impl.MlDsa.AArch64.Sign.Optimized.pairedChecks p) _ h
  intro σ s t hi h1
  exact lazyPairedChecks_ok hp (ksChk_ok hp) hi h1

end VG.Proof.MlDsa.AArch64.Sign

/-! ## SignCopy -/
namespace VG.Proof.MlDsa.AArch64.PreparedKey
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.Call (Ptr seqR)
open VG.Impl.MlDsa.AArch64.Sign
open VG.Proof.MlDsa.AArch64.Sign
open VG.Proof.MlDsa.AArch64.Optimized

/-- The rows of the private matrix key at `x21`. -/
abbrev SecretCache (p : Params) (S : Nat) (σ s : State) : Prop :=
  ReadCache (MatrixOk p (rhoOf p σ)) (p.k * (p.ℓ + 1)) S (rowF p (T0v p σ) (Am p σ)) s

/-- Row `i` of `Â` is in `scratch`, apart from the rest of it and from `sig`. -/
def rowAChk (p : Params) (i : Nat) : Bool :=
  inB (sgR p ++ sgF p) (Impl.MlDsa.AArch64.Sign.aP p i 0) (1024 * p.ℓ) &&
    (sgW p).all fun b => sepB (sgR p) (sgF p) (Impl.MlDsa.AArch64.Sign.aP p i 0) (1024 * p.ℓ) (b.1, 0) b.2

theorem rowAChk_ok {p : Params} (hp : Ok3 p) : ∀ i < p.k, rowAChk p i = true := by
  rcases hp with rfl | rfl | rfl <;> decide +kernel

theorem entry_lt {p : Params} {i j : Nat} (hi : i < p.k) (hj : j < p.ℓ) : p.ℓ * i + j < p.k * p.ℓ := by
  have hl := Nat.mul_le_mul_left p.ℓ (show i + 1 ≤ p.k from hi)
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm p.ℓ p.k] at hl
  omega_using [hj, hl]

/-- The rows sampled into `scratch`. -/
theorem rowA_sampled {p : Params} (hp : Ok3 p) {S : Nat} {σ s : State} (L : Lay S (sgR p) (sgF p) s)
    (h : Fam s (aBase p) (p.k * p.ℓ) (aVal p σ)) {i : Nat} (hi : i < p.k) :
    RowA p S (Impl.MlDsa.AArch64.Sign.aP p i 0) (fun j => aVal p σ (p.ℓ * i + j)) s := by
  have hc := rowAChk_ok hp i hi
  simp only [rowAChk, Bool.and_eq_true, List.all_eq_true] at hc
  obtain ⟨hin, hsep⟩ := hc
  refine ⟨pS_bases _, L.inR hin, L.nwp hin, fun b hb => ?_, (L.stkD hin).symm, fun j hj => ?_⟩
  · have hd := L.disj (hsep b hb)
    rwa [show pa s (b.1, 0) = s.gpr b.1 from BitVec.add_zero _] at hd
  · have hv := h _ (entry_lt hi hj)
    change PolyIs s.mem (pa s (pS (aBase p + (p.ℓ * i + j)))) _ at hv
    rw [← Nat.add_assoc, dot_pS_addr] at hv
    simpa only [Impl.MlDsa.AArch64.Sign.aP, Nat.add_zero] using hv

/-- The rows of the matrix key. -/
theorem rowA_key {p : Params} (hl : 0 < p.ℓ) {S : Nat} {σ s : State} (L : Lay S (sgR p) (sgW p) s)
    (h : SecretCache p S σ s) {i : Nat} (hi : i < p.k) :
    RowA p S (Impl.MlDsa.AArch64.PreparedKey.rowP p i 1) (fun j => aVal p σ (p.ℓ * i + j)) s := by
  have hr : (p.ℓ + 1) * i + (p.ℓ + 1) ≤ p.k * (p.ℓ + 1) := rowIdx_lt hi (Nat.lt_succ_self _)
  have small := h.small
  have hle : 1024 * ((p.ℓ + 1) * i + 1) + 1024 * p.ℓ ≤ 1024 * (p.k * (p.ℓ + 1)) := by omega_using [hr]
  have hsub := Offset.sub_base (s.gpr .x21) hle
  refine ⟨show Reg.x21 ∈ keptRegs by decide,
    inRegions_sub (h.readable _ _ ⟨_, List.mem_singleton_self _, Region.contains_self _ _⟩) hle
      (by omega_using [small, hle]), ?_, fun b hb => ?_, h.stack.sub_left hsub, fun j hj => ?_⟩
  · have hf := h.fit
    have e : (pa s (Impl.MlDsa.AArch64.PreparedKey.rowP p i 1)).toNat =
        (s.gpr .x21).toNat + 1024 * ((p.ℓ + 1) * i + 1) := by
      show (s.gpr .x21 + BitVec.ofNat 64 (1024 * ((p.ℓ + 1) * i + 1))).toNat = _
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 1024 * _) (by omega_using [small, hle]),
        Nat.mod_eq_of_lt (by omega_using [hf, hle, hl])]
    rw [e]; omega_using [hf, hle]
  · exact (h.apart_write (L.wr b hb)).sub_left hsub
  · have hv := h.values _ (rowIdx_lt hi (show j + 1 < p.ℓ + 1 by omega_using [hj]))
    rw [rowF_succ p _ _ i hj, ← aVal_ij hj] at hv
    have es : pa s (.x21, 1024 * ((p.ℓ + 1) * i + (j + 1))) =
        pa s (Impl.MlDsa.AArch64.PreparedKey.rowP p i 1) + BitVec.ofNat 64 (1024 * j) := by
      have he : 1024 * ((p.ℓ + 1) * i + (j + 1)) = 1024 * ((p.ℓ + 1) * i + 1) + 1024 * j := by omega_using []
      simp only [pa, he, BitVec.ofNat_add, BitVec.add_assoc]
    rwa [es] at hv

/-- After `Â`, sampled or in the key: what `IA` has but for the seed. -/
structure MA (p : Params) (D : Nat) (σ s : State) : Prop where
  st : St p D σ s
  r01 : s.gpr .x24 = 0 ∨ s.gpr .x24 = 1
  x21 : s.gpr .x21 = σ.gpr .x5
  x22 : s.gpr .x22 = σ.gpr .x6
  ok : s.gpr .x24 = 1 → (∀ e < p.k * p.ℓ, (rejNTTPoly maxBounds.rejNTT (seedE p σ e)).isSome) ∧
    ∀ i < p.k, RowA p D (rowPtr p σ i) (fun j => aVal p σ (p.ℓ * i + j)) s
  bad : s.gpr .x24 = 0 → ∃ e < p.k * p.ℓ, rejNTTPoly minBounds.rejNTT (seedE p σ e) = none

/-- `Â`, in the key's rows or sampled. -/
theorem matrix_ok {P : Prims} {S : Nat} (hP : PrimsOk P S) {p : Params} (hp : Ok3 p) {σ s : State}
    (h : St p S σ s) (roots : StaticRoots S s) (h24 : s.gpr .x24 = 1)
    (e21 : s.gpr .x21 = σ.gpr .x5) (e22 : s.gpr .x22 = σ.gpr .x6)
    (cache : s.gpr .x22 ≠ 0 → SecretCache p S σ s) :
    WP isa (Impl.MlDsa.AArch64.PreparedKey.Sign.matrix P p) s
      fun t => MA p S σ t ∧ StaticRoots S t := by
  unfold Impl.MlDsa.AArch64.PreparedKey.Sign.matrix
  refine WP.ite (M := isa) (s.gpr .x22 != 0) rfl (fun hn => ?_) (fun hn => ?_)
  · have c := cache (bne_iff_ne.mp hn)
    have h0 : ¬σ.gpr .x6 = 0 := by rw [← e22]; exact bne_iff_ne.mp hn
    refine WP.block_nil ⟨⟨h, .inr h24, e21, e22, fun _ => ⟨fun e he => ?_, fun i hi => ?_⟩,
      fun h1 => absurd (h1.symm.trans h24) (by decide)⟩, roots⟩
    · have hl : 0 < p.ℓ := by rcases hp with rfl | rfl | rfl <;> decide
      have hv := c.fact (e / p.ℓ) (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact he)) (e % p.ℓ) (Nat.mod_lt _ hl)
      exact Option.isSome_iff_exists.mpr ⟨_, hv⟩
    · rw [rowPtr, ite_eq_right h0]; exact rowA_key (by rcases hp with rfl | rfl | rfl <;> decide) h.lay c hi
  · have h0 : σ.gpr .x6 = 0 := by rw [← e22]; simpa using hn
    refine WP.mono (rooted_expandA_ok hP hp (aChk_ok hp) ⟨h, roots⟩ h0 h24) fun t ⟨ht, hr⟩ => ?_
    have T := ht.st.st.top.cs
    refine ⟨⟨ht.st.st, ht.r01, ?_, ?_, fun h1 => ⟨(ht.ok h1).1, fun i hi => ?_⟩, ht.bad⟩, hr⟩
    · rw [T .x21 (by decide), ← h.top.cs .x21 (by decide), e21]
    · rw [T .x22 (by decide), ← h.top.cs .x22 (by decide), e22]
    · rw [rowPtr, ite_eq_left h0]; exact rowA_sampled hp ht.st.lay (ht.ok h1).2 hi

end VG.Proof.MlDsa.AArch64.PreparedKey

/-! ## SignRest -/
/-! ## SignInit -/
namespace VG.Proof.MlDsa.AArch64.PreparedKey
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.Sign
open VG.Proof.MlDsa.AArch64.Sign

variable {keccak : VG.Proof.Sha3.AArch64.Permutation}

theorem initialization_ok {P : Prims} {S : Nat} (hP : PrimsOk P S) {p : Params}
    (hp : Ok3 p) {σ s : State} (h : IM p S σ s) (roots : StaticRoots S s) :
    WP isa (Impl.MlDsa.AArch64.PreparedKey.Sign.initialization keccak.callee p) s
      (LazyIK p S σ) := by
  unfold Impl.MlDsa.AArch64.PreparedKey.Sign.initialization
  exact WP.seq (WP.mono (secretTables_ok (dChk_ok hp) ⟨h, roots, fun j hj => absurd hj (Nat.not_lt_zero _)⟩)
    fun a ha => lazySeed_ok hP hp ha)

end VG.Proof.MlDsa.AArch64.PreparedKey

/-! ## SignDepth -/
namespace VG.Proof.MlDsa.AArch64.PreparedKey
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.Call (Ptr)
open VG.Impl.MlDsa.AArch64.PreparedKey
open VG.Proof.MlDsa.AArch64.Message

theorem initialization_dle (v : VG.Proof.Sha3.AArch64.Permutation) {p : Spec.MlDsa.Params}
    (hp : VG.Proof.MlDsa.AArch64.Sign.Ok3 p) :
    DLe 5 (Sign.initialization v.callee p) :=
  .seq (secretTables_dle hp) (maskSeed_dle v)

theorem matrix_dle (v : VG.Proof.Sha3.AArch64.Permutation) (p : Spec.MlDsa.Params) :
    DLe 5 (Sign.matrix (VG.Proof.MlDsa.AArch64.Sign.primsWith v.callee) p) :=
  .ite (.block [] rfl)
    (.of_fd (VG.Proof.MlDsa.AArch64.Sign.expandA_depth (VG.Proof.MlDsa.AArch64.Sign.prims_okWith (keccak := v)) p)
      (VG.Proof.MlDsa.AArch64.Sign.expandA_noDit (VG.Proof.MlDsa.AArch64.Sign.prims_okWith (keccak := v)) p))

end VG.Proof.MlDsa.AArch64.PreparedKey

/-! ## SignRest -/
namespace VG.Proof.MlDsa.AArch64.PreparedKey
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.Sign
open VG.Proof.MlDsa.AArch64.Sign

def selectedLoop (v : VG.Proof.Sha3.AArch64.Permutation) (p : Params) : Prog isa :=
  if v.callee.pairedSha3 && v.callee.threeStates then
    Impl.MlDsa.AArch64.Sign.Three.signLoop v.callee (primsWith v.callee) p (Optimized.pairedChecks p)
  else if v.callee.pairedSha3 && p.k != 4 then
    Impl.MlDsa.AArch64.Sign.Cached.signLoop (primsWith v.callee) p (Optimized.pairedChecks p)
  else Optimized.signLoopWith v.callee (primsWith v.callee) p (Optimized.pairedChecks p)

theorem selectedLoop_ok (v : VG.Proof.Sha3.AArch64.Permutation) {p : Params} (hp : Ok3 p)
    {σ s : State} (h : LazyIK p 80 σ s) :
    WP isa (selectedLoop v p) s (LazyXS p 80 σ) := by
  unfold selectedLoop
  split
  · exact Three.signLoop_ok (prims_okWith (keccak := v)) hp h
  split
  · rename_i hpair
    simp only [Bool.and_eq_true] at hpair
    have hk : p.k ≠ 4 := bne_iff_ne.mp hpair.2
    have hp' : p = mlDsa65 ∨ p = mlDsa87 := by
      rcases hp with h44 | h65 | h87
      · subst p
        exact absurd rfl hk
      · exact .inl h65
      · exact .inr h87
    exact Cached.signLoop_concrete_ok (prims_okWith (keccak := v)) hp' h
  · exact selectedPairedSignLoop_ok v hp h

theorem afterInitialization_ok (v : VG.Proof.Sha3.AArch64.Permutation)
    {p : Params} (hp : Ok3 p) {σ s : State} (h : LazyIK p 80 σ s) :
    WP isa (.seq (selectedLoop v p) (ifOk (Optimized.output (primsWith v.callee) p))) s (FS p 80 σ) := by
  have hA := expandA_max h.d.im.ok
  refine WP.seq (WP.mono (selectedLoop_ok v hp h) fun b hb => ?_)
  unfold ifOk
  refine ifOkElse_ok (fun hne => ?_) fun he => ?_
  · have h1 := x24_one hb.r01 hne
    obtain ⟨t, hlt, hrej, hsampled, hpass, hct, hz, hh⟩ := hb.pass h1
    have ready : AcceptedConversion p 80 σ (p.ℓ * t) (-(q : Int) + 1) ((q : Int) - 1) 0 b :=
      ⟨⟨⟨hb.k.d.im.st, hb.k.d.roots⟩, by intro j hj; omega, fun j _ hj => hz j hj, h1⟩, hct, hh⟩
    refine WP.mono (optimizedOutput_ok (prims_okWith (keccak := v)) hp ready (by omega_using []) (by omega_using []) hpass)
      fun u ⟨hu, hbytes, hflag⟩ => ?_
    exact ⟨hu, .inr hflag,
      fun _ => by rw [hbytes]; exact signMu_max (paramsOk hp) hA hlt hrej hsampled hpass,
      fun h0 => absurd (h0.symm.trans hflag) (by decide)⟩
  · have h0 := x24_zero hb.r01 he
    exact WP.block_nil ⟨hb.k.d.im.st, .inl h0,
      fun h1 => absurd (h1.symm.trans h0) (by decide), fun _ => signMu_min_L hA (hb.fail h0)⟩

theorem rest_ok (v : VG.Proof.Sha3.AArch64.Permutation) {p : Params} (hp : Ok3 p)
    {σ s : State} (h : IM p 80 σ s) (roots : StaticRoots 80 s) :
    WP isa (.seq (Impl.MlDsa.AArch64.PreparedKey.Sign.initialization v.callee p)
      (.seq (selectedLoop v p) (ifOk (Optimized.output (primsWith v.callee) p)))) s (FS p 80 σ) := by
  exact WP.seq (WP.mono (initialization_ok (keccak := v) (prims_okWith (keccak := v)) hp h roots)
    fun t ht => afterInitialization_ok v hp ht)

end VG.Proof.MlDsa.AArch64.PreparedKey
