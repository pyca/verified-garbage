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
public import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.PairedRoots
public import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.OptimizedLoopEnd
import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.PairedRootsExec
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
    (h : PositiveIK p 80 σ s) (roots : PairedRoots 80 s) :
    WP isa (Impl.MlDsa.AArch64.Sign.Optimized.signLoopWith v.callee (primsWith v.callee) p
      (Impl.MlDsa.AArch64.Sign.Optimized.pairedChecks p)) s fun u=>
      PositiveXS p 80 σ u ∧ PairedRoots 80 u := by
  apply pairedSignLoop_ok (keccak:=v) (prims_okWith (keccak:=v)) hp (bChk_ok hp)
    (checks:=Impl.MlDsa.AArch64.Sign.Optimized.pairedChecks p) _ _ _ h roots
  · have hd := (Message.pairedCommit_dle v hp).le
    change 16 * _ ≤ 80
    omega_using [hd]
  · have hd := (Message.pairedBall_dle v p).le
    change 16 * _ ≤ 80
    omega_using [hd]
  · intro σ s t hi ri h1
    exact positivePairedChecks_ok hp (by rcases hp with rfl|rfl|rfl <;> decide)
      (by decide) (by decide) ri hi h1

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

theorem copy_t0 {p : Params} {S : Nat} {σ s : State} {i : Nat}
    (hc : dChk p = true) (hi : i < p.k)
    (h : PositiveID p S σ p.ℓ p.k i s) (cache : SecretCache p S σ s) :
    WP isa (Impl.MlDsa.AArch64.PreparedKey.copy (t0P p i) (Impl.MlDsa.AArch64.PreparedKey.rowP p i 0) 1024) s
      fun t => PositiveID p S σ p.ℓ p.k (i + 1) t ∧ SecretCache p S σ t := by
  obtain ⟨hd, _⟩ := (dChk_spec hc).2.2.1 i hi
  simp only [decChk, Bool.and_eq_true] at hd
  obtain ⟨⟨⟨hbu, _⟩, hid⟩, _⟩ := hd
  have hw := (rw_parts hbu).2.2
  refine WP.mono_syms (cache.copy_poly (pS_bases (t0Base p + i)) (h.im.st.lay.inW hw) (rowIdx_lt hi (Nat.succ_pos _)))
    fun t ⟨ht, _, hc', hv⟩ hy => ?_
  have hs := h.step ht hy hid (fun w hw' => by obtain rfl := List.mem_singleton.mp hw'; exact hw)
  rw [rowF_zero] at hv
  exact ⟨⟨hs.im, hs.roots, hs.s1, hs.s2, hs.t0.snoc (PosPolyIs.of_canonical hv)⟩, hc'⟩

theorem restoreT0_ok {p : Params} {S : Nat} {σ s : State}
    (hc : dChk p = true) (h : PositiveID p S σ p.ℓ p.k 0 s) (cache : SecretCache p S σ s) :
    WP isa (Impl.MlDsa.AArch64.PreparedKey.Sign.restoreT0 p) s (PositiveID p S σ p.ℓ p.k p.k) := by
  unfold Impl.MlDsa.AArch64.PreparedKey.Sign.restoreT0
  refine WP.mono (seqR_ok
    (I := fun i s => PositiveID p S σ p.ℓ p.k i s ∧ SecretCache p S σ s) p.k 0
    (fun i _ hi s hs => copy_t0 hc (by omega_using [hi]) hs.1 hs.2) s ⟨h, cache⟩) fun t ht => ?_
  simpa only [Nat.zero_add] using ht.1

/-- After the first `r` rows of `Â`, copied from the key's. -/
structure RestA (p : Params) (S : Nat) (σ : State) (r : Nat) (s : State) : Prop where
  st : St p S σ s
  roots : StaticRoots S s
  x24 : s.gpr .x24 = 1
  a : Fam s (aBase p) (p.ℓ * r) (aVal p σ)
  cache : SecretCache p S σ s

/-- Row `r` of `Â` is in the layout, and its copy keeps the rows before it. -/
def rowAChk (p : Params) (r : Nat) : Bool :=
  inB (sgW p) (Impl.MlDsa.AArch64.Sign.aP p r 0) (1024 * p.ℓ) &&
    stChk p [(Impl.MlDsa.AArch64.Sign.aP p r 0, 1024 * p.ℓ)] &&
    famChk (sgR p) (sgW p) [(Impl.MlDsa.AArch64.Sign.aP p r 0, 1024 * p.ℓ)] (aBase p) (p.ℓ * r)

theorem rowAChk_ok {p : Params} (hp : Ok3 p) : ∀ r < p.k, rowAChk p r = true := by
  rcases hp with rfl | rfl | rfl <;> decide +kernel

theorem copyA_ok {p : Params} (hp : Ok3 p) {S : Nat} {σ s : State} {r : Nat} (hr : r < p.k)
    (h : RestA p S σ r s) :
    WP isa (Impl.MlDsa.AArch64.PreparedKey.copy (Impl.MlDsa.AArch64.Sign.aP p r 0)
      (Impl.MlDsa.AArch64.PreparedKey.rowP p r 1) (1024 * p.ℓ)) s (RestA p S σ (r + 1)) := by
  have hck := rowAChk_ok hp r hr
  simp only [rowAChk, Bool.and_eq_true] at hck
  obtain ⟨⟨hin, hst⟩, hfam⟩ := hck
  have hl : 4 ≤ p.ℓ ∧ p.ℓ ≤ 7 := by rcases hp with rfl | rfl | rfl <;> decide
  have L := h.st.lay
  have hw := L.inW hin
  have hi : (p.ℓ + 1) * r + (p.ℓ + 1) ≤ p.k * (p.ℓ + 1) := rowIdx_lt hr (Nat.lt_succ_self _)
  have small := h.cache.small
  have hle : 1024 * ((p.ℓ + 1) * r + 1) + 1024 * p.ℓ ≤ 1024 * (p.k * (p.ℓ + 1)) := by omega_using [hi]
  have hrd : InRegions (s.rd ++ s.wr) (pa s (Impl.MlDsa.AArch64.PreparedKey.rowP p r 1)) (1024 * p.ℓ) :=
    inRegions_sub (h.cache.readable _ _ ⟨_, List.mem_singleton_self _, Region.contains_self _ _⟩) hle
      (by omega_using [small, hle])
  have hsep : (⟨pa s (Impl.MlDsa.AArch64.PreparedKey.rowP p r 1), 1024 * p.ℓ⟩ : Region).Disjoint
      ⟨pa s (Impl.MlDsa.AArch64.Sign.aP p r 0), 1024 * p.ℓ⟩ :=
    (h.cache.apart_write hw).sub_left (Offset.sub_base _ hle)
  have e : 16 * (64 * p.ℓ) = 1024 * p.ℓ := by omega_using []
  have hcopy := copy_core (n := 64 * p.ℓ) (dst := Impl.MlDsa.AArch64.Sign.aP p r 0)
    (src := Impl.MlDsa.AArch64.PreparedKey.rowP p r 1) (by omega_using [hl]) (by omega_using [hl])
    (pS_bases _) (show Reg.x21 ∈ keptRegs by decide) s
  rw [e] at hcopy
  refine WP.mono_syms (hcopy hrd hw hsep) fun t ⟨hb, hf, hk⟩ hy => ?_
  have ht : PPostB S s t [(Impl.MlDsa.AArch64.Sign.aP p r 0, 1024 * p.ℓ)] := postB_of_keep hk (by decide) hf
  have hws : ∀ w ∈ [(Impl.MlDsa.AArch64.Sign.aP p r 0, 1024 * p.ℓ)], inB (sgW p) w.1 w.2 = true := by simpa using hin
  refine ⟨h.st.step ht hst, h.roots.step_layout L ht hy hws, by rw [hk.get .x24]; exact h.x24, ?_,
    h.cache.step ht fun w hw' => L.inW (hws w hw')⟩
  have old := Fam.keep L ht hfam h.a
  intro j hj
  rcases Nat.lt_or_ge j (p.ℓ * r) with hlt | hge
  · exact old j hlt
  · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hge
    have hcl : c < p.ℓ := by rw [Nat.mul_succ] at hj; omega_using [hj]
    have hv := h.cache.values _ (rowIdx_lt hr (show c + 1 < p.ℓ + 1 by omega_using [hcl]))
    rw [rowF_succ p _ _ r hcl] at hv
    have hl0 : 0 < p.ℓ := by omega_using [hl]
    have ev : aVal p σ (p.ℓ * r + c) = Am p σ r c := by
      simp only [aVal, Am]
      rw [Nat.mul_add_div hl0, Nat.div_eq_of_lt hcl, Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hcl]
    show PolyIs t.mem (pa t (pS (aBase p + (p.ℓ * r + c)))) _
    rw [ev, ht.pa (pS_bases _)]
    have ed : pa s (pS (aBase p + (p.ℓ * r + c))) =
        pa s (Impl.MlDsa.AArch64.Sign.aP p r 0) + BitVec.ofNat 64 (1024 * c) := by
      have : aBase p + (p.ℓ * r + c) = 5 + 4 * p.k + 3 * p.ℓ + p.ℓ * r + 0 + c := by simp only [aBase]; omega_using []
      rw [this]
      exact dot_pS_addr s _ _
    have es : pa s (.x21, 1024 * ((p.ℓ + 1) * r + (c + 1))) =
        pa s (Impl.MlDsa.AArch64.PreparedKey.rowP p r 1) + BitVec.ofNat 64 (1024 * c) := by
      have he : 1024 * ((p.ℓ + 1) * r + (c + 1)) = 1024 * ((p.ℓ + 1) * r + 1) + 1024 * c := by omega_using []
      simp only [pa, he, BitVec.ofNat_add, BitVec.add_assoc]
    rw [es] at hv
    rw [ed]
    refine VG.Proof.MlDsa.PreparedKey.polyIs_of_copy ?_ hv
    have hc : 1024 * c + 1024 ≤ 1024 * p.ℓ := by omega_using [hcl]
    rw [← VG.Proof.MlKem.bytesAt_slice t.mem _ hc, ← VG.Proof.MlKem.bytesAt_slice s.mem _ hc, hb]

/-- After `Â`, sampled or copied: what `IA` has but for the seed. -/
structure MA (p : Params) (D : Nat) (σ s : State) : Prop where
  st : St p D σ s
  r01 : s.gpr .x24 = 0 ∨ s.gpr .x24 = 1
  ok : s.gpr .x24 = 1 → (∀ e < p.k * p.ℓ, (rejNTTPoly maxBounds.rejNTT (seedE p σ e)).isSome) ∧
    Fam s (aBase p) (p.k * p.ℓ) (aVal p σ)
  bad : s.gpr .x24 = 0 → ∃ e < p.k * p.ℓ, rejNTTPoly minBounds.rejNTT (seedE p σ e) = none

theorem ma_of_ia {p : Params} {D : Nat} {σ s : State} (h : IA p D σ (p.k * p.ℓ) s) : MA p D σ s :=
  ⟨h.st, h.r01, h.ok, h.bad⟩

theorem restoreA_rows {p : Params} (hp : Ok3 p) {S : Nat} {σ s : State}
    (h : St p S σ s) (roots : StaticRoots S s) (h24 : s.gpr .x24 = 1) (cache : SecretCache p S σ s) :
    WP isa (Impl.MlDsa.AArch64.PreparedKey.Sign.restoreA p) s (RestA p S σ p.k) := by
  unfold Impl.MlDsa.AArch64.PreparedKey.Sign.restoreA
  simpa only [Nat.zero_add] using seqR_ok (I := RestA p S σ) p.k 0
    (fun r _ hr s hs => copyA_ok hp (by omega_using [hr]) hs) s
    ⟨h, roots, h24, fun j hj => absurd hj (Nat.not_lt_zero _), cache⟩

theorem restoreA_ok {p : Params} (hp : Ok3 p) {S : Nat} {σ s : State}
    (h : St p S σ s) (roots : StaticRoots S s) (h24 : s.gpr .x24 = 1) (cache : SecretCache p S σ s) :
    WP isa (Impl.MlDsa.AArch64.PreparedKey.Sign.restoreA p) s
      fun t => (MA p S σ t ∧ StaticRoots S t) ∧ SecretCache p S σ t := by
  refine WP.mono (restoreA_rows hp h roots h24 cache) fun t ht => ?_
  refine ⟨⟨⟨ht.st, .inr ht.x24, fun _ => ⟨fun e he => ?_, by rw [Nat.mul_comm p.k]; exact ht.a⟩,
    fun h0 => absurd (h0.symm.trans ht.x24) (by decide)⟩, ht.roots⟩, ht.cache⟩
  have hl : 0 < p.ℓ := by rcases hp with rfl | rfl | rfl <;> decide
  have hv := ht.cache.fact (e / p.ℓ) (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact he)) (e % p.ℓ) (Nat.mod_lt _ hl)
  exact Option.isSome_iff_exists.mpr ⟨_, hv⟩

/-- `Â`, from the key's rows or sampled. -/
theorem matrix_ok {P : Prims} {S : Nat} (hP : PrimsOk P S) {p : Params} (hp : Ok3 p) {σ s : State}
    (h : St p S σ s) (roots : StaticRoots S s) (h24 : s.gpr .x24 = 1)
    (cache : s.gpr .x22 ≠ 0 → SecretCache p S σ s) :
    WP isa (Impl.MlDsa.AArch64.PreparedKey.Sign.matrix P p) s
      fun t => (MA p S σ t ∧ StaticRoots S t) ∧ (t.gpr .x22 ≠ 0 → SecretCache p S σ t) := by
  unfold Impl.MlDsa.AArch64.PreparedKey.Sign.matrix
  refine WP.ite (M := isa) (s.gpr .x22 != 0) rfl (fun hn => ?_) (fun hn => ?_)
  · exact WP.mono (restoreA_ok hp h roots h24 (cache (bne_iff_ne.mp hn))) fun t ht => ⟨ht.1, fun _ => ht.2⟩
  · have hz : s.gpr .x22 = 0 := by simpa using hn
    refine WP.mono (rooted_expandA_ok hP hp (aChk_ok hp) ⟨h, roots⟩ h24) fun t ht => ⟨⟨ma_of_ia ht.1, ht.2⟩, fun hne => ?_⟩
    exact absurd (((ht.1.st.top.cs .x22 (by decide)).trans (h.top.cs .x22 (by decide)).symm).trans hz) hne

end VG.Proof.MlDsa.AArch64.PreparedKey

/-! ## SignRest -/
/-! ## SignInit -/
namespace VG.Proof.MlDsa.AArch64.PreparedKey
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.Sign
open VG.Proof.MlDsa.AArch64.Sign

variable {keccak : VG.Proof.Sha3.AArch64.Permutation}

/-- After the tables of `s₁` and `s₂`, with the prepared key if there is one. -/
def CachedID (p : Params) (S : Nat) (σ s : State) : Prop :=
  PositiveID p S σ p.ℓ p.k 0 s ∧ (s.gpr .x22 ≠ 0 → SecretCache p S σ s)

theorem cachedTables_ok {S : Nat} {p : Params} (hp : Ok3 p) (hstk : 80 ≤ S) {σ s : State} (h : IM p S σ s)
    (roots : StaticRoots S s) (hcache : s.gpr .x22 ≠ 0 → SecretCache p S σ s) :
    WP isa (secretTables p) s (CachedID p S σ) := by
  have hd := (Message.secretTables_dle hp).le
  exact WP.optionalCache (secretTables_ok (dChk_ok hp)
    ⟨h, roots, by intro j hj; omega, by intro j hj; omega, by intro j hj; omega⟩) hcache
    (by omega_using [hd, hstk]) h.st.lay.s64
    (fun t ht => (ht.im.st.top.cs .x21 (by decide)).trans (h.st.top.cs .x21 (by decide)).symm)
    (fun t ht => (ht.im.st.top.cs .x22 (by decide)).trans (h.st.top.cs .x22 (by decide)).symm)

theorem initialization_ok {P : Prims} {S : Nat} (hP : PrimsOk P S) {p : Params}
    (hp : Ok3 p) (hstk : 80 ≤ S) {σ s : State} (h : IM p S σ s) (roots : StaticRoots S s)
    (hcache : s.gpr .x22 ≠ 0 → SecretCache p S σ s) :
    WP isa (Impl.MlDsa.AArch64.PreparedKey.Sign.initialization keccak.callee P p) s
      (PositiveIK p S σ) := by
  unfold Impl.MlDsa.AArch64.PreparedKey.Sign.initialization
  refine WP.seq (WP.mono (cachedTables_ok hp hstk h roots hcache) fun a ha => ?_)
  refine WP.seq (WP.mono ?_ fun t ht => positiveSeed_ok hP hp ht)
  exact WP.ite (M := isa) (a.gpr .x22 != 0) rfl
    (fun hne => restoreT0_ok (dChk_ok hp) ha.1 (ha.2 (bne_iff_ne.mp hne)))
    (fun _ => decodeT0_ok hP (dChk_ok hp) ha.1)

end VG.Proof.MlDsa.AArch64.PreparedKey

/-! ## SignDepth -/
namespace VG.Proof.MlDsa.AArch64.PreparedKey
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.Call (Ptr)
open VG.Impl.MlDsa.AArch64.PreparedKey
open VG.Proof.MlDsa.AArch64.Message

theorem copy_dle (dst src : Ptr) (bytes : Nat) : DLe 5 (copy dst src bytes) := by
  unfold copy
  split <;> dle_tac

theorem initialization_dle (v : VG.Proof.Sha3.AArch64.Permutation) {p : Spec.MlDsa.Params}
    (hp : VG.Proof.MlDsa.AArch64.Sign.Ok3 p) :
    DLe 5 (Sign.initialization v.callee (VG.Proof.MlDsa.AArch64.Sign.primsWith v.callee) p) :=
  .seq (secretTables_dle hp) (.seq (.ite (.seqR (fun _ => copy_dle _ _ _) _ _) (decodeT0_dle v p))
    (maskSeed_dle v))

theorem matrix_dle (v : VG.Proof.Sha3.AArch64.Permutation) (p : Spec.MlDsa.Params) :
    DLe 5 (Sign.matrix (VG.Proof.MlDsa.AArch64.Sign.primsWith v.callee) p) :=
  .ite (.seqR (fun _ => copy_dle _ _ _) _ _)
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
    {σ s : State} (h : PositiveIK p 80 σ s) (rp : PairedRoots 80 s) :
    WP isa (selectedLoop v p) s fun t => PositiveXS p 80 σ t ∧ PairedRoots 80 t := by
  unfold selectedLoop
  split
  · apply Three.signLoop_ok (prims_okWith (keccak := v)) hp _ h rp
    have hd := (Three.commit_dle (keccak := v) hp).le
    change 16 * _ ≤ 80
    omega_using [hd]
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
    apply Cached.signLoop_concrete_ok (prims_okWith (keccak := v)) hp' _ h rp
    have hd := (Message.cachedCommit_dle v hp').le
    change 16 * _ ≤ 80
    omega_using [hd]
  · exact selectedPairedSignLoop_ok v hp h rp

theorem afterInitialization_ok (v : VG.Proof.Sha3.AArch64.Permutation)
    {p : Params} (hp : Ok3 p) {σ s : State} (h : PositiveIK p 80 σ s) (rp : PairedRoots 80 s) :
    WP isa (.seq (selectedLoop v p) (ifOk (Optimized.output (primsWith v.callee) p))) s (FS p 80 σ) := by
  have hA := expandA_max h.d.im.ok
  refine WP.seq (WP.mono (selectedLoop_ok v hp h rp) fun b ⟨hb, _⟩ => ?_)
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
    {σ s : State} (h : IM p 80 σ s) (roots : StaticRoots 80 s) (rp : PairedRoots 80 s)
    (hcache : s.gpr .x22 ≠ 0 → SecretCache p 80 σ s) :
    WP isa (.seq (Impl.MlDsa.AArch64.PreparedKey.Sign.initialization v.callee (primsWith v.callee) p)
      (.seq (selectedLoop v p) (ifOk (Optimized.output (primsWith v.callee) p)))) s (FS p 80 σ) := by
  have hd : 16 * (Impl.MlDsa.AArch64.PreparedKey.Sign.initialization v.callee
      (primsWith v.callee) p).aarch64Depth ≤ 80 := by
    have := (initialization_dle v hp).le
    omega_using [this]
  refine WP.seq (WP.mono (WP.pairedRoots
    (initialization_ok (keccak := v) (prims_okWith (keccak := v)) hp (by decide) h roots hcache)
    rp hd (by decide)) fun t ⟨ht, rt⟩ => afterInitialization_ok v hp ht rt)

end VG.Proof.MlDsa.AArch64.PreparedKey
