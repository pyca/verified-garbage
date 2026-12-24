module

public import VerifiedGarbage.Impl.MlDsa.AArch64.Sign.OptimizedHints
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.T0
public import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.OptimizedHintState
public import VerifiedGarbage.Proof.MlDsa.Sparse
import VerifiedGarbage.Proof.Framework.AArch64.Syms
import VerifiedGarbage.Proof.Framework.GetElem
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.Sig
import VerifiedGarbage.Proof.MlDsa.AArch64.Call.Entry
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ResponseLowWord
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ResponseMath
import VerifiedGarbage.Proof.MlDsa.AArch64.Round.Arith
import VerifiedGarbage.Proof.MlDsa.Arith.Mem
import VerifiedGarbage.Proof.MlDsa.Arith.Negacyclic
import VerifiedGarbage.Proof.MlDsa.KeyGen.Poly
import VerifiedGarbage.Proof.MlDsa.Pack.Bits
import VerifiedGarbage.Proof.MlDsa.Round.Ones
import VerifiedGarbage.Proof.MlDsa.Verify.Norm

/-!
# ML-DSA signing on AArch64: the hints

One call of `vg_mldsa_hint_t0` for each polynomial of `t₀`, whose product by the challenge is a sum of
windows of its packed form in the secret key.
-/

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Optimized.Response
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Proof.MlDsa.AArch64.Round

theorem hint_cancel (r c : Zq) : r+c+(-c)=r := by
  apply Fin.ext
  rw [VG.Proof.MlDsa.Arith.val_add',VG.Proof.MlDsa.Arith.val_add',VG.Proof.MlDsa.Arith.val_neg]
  have hr := r.isLt
  have hc := c.isLt
  simp only [q] at *
  omega_using []

theorem hint_makeHint {g : Nat} (hg : IsG g) (r : Zq) (c : Int)
    (hc : -4202495≤c ∧ c≤4210685) :
    makeHint g (-ofInt c) (r+ofInt c)=
      decide (hintPredicate g (lowBits g r+c) (highBits g r)) := by
  unfold makeHint
  rw [hint_cancel]
  simp only [hint_high_change hg r c hc]

theorem small_signed_injective {a b : Int} (ha : -524288≤a ∧ a≤524288)
    (hb : -524288≤b ∧ b≤524288) (he : ofInt a=ofInt b) : a=b := by
  have h1 := VG.Proof.MlDsa.KeyGen.ofInt_val a
  have h2 := VG.Proof.MlDsa.KeyGen.ofInt_val b
  rw [he] at h1
  omega_using [ha, hb, h1, h2]

theorem hintLow_exact {m : Mem} {low : Addr} {g : Nat} {f : Poly} (hg : IsG g)
    (hl : SignedPolyIs m low (f.map fun r=>ofInt (lowBits g r)) (-(g:Int)) g) :
    ∀i<n,(coeffAt m low i).toInt=lowBits g f[i]! := by
  intro i hi
  have hb := hl.1 i hi
  have hv := hl.2 i hi
  have hr := lowBits_bounds hg f[i]!
  have hg' : g≤524288 := by rcases hg with rfl|rfl <;> decide
  rw [VG.Proof.MlDsa.Arith.getElem!_eq _ hi,Vector.getElem_map,
    ←VG.Proof.MlDsa.Arith.getElem!_eq f hi] at hv
  exact small_signed_injective (by omega_using [hb, hg']) (by omega_using [hr, hg']) hv

theorem hintHigh_exact {m : Mem} {high : Addr} {g : Nat} {f : Poly}
    (hh : NatPolyIs m high (f.map fun r=>(highBits g r).toNat)) :
    ∀i<n,(coeffAt m high i).toNat=(highBits g f[i]!).toNat := by
  intro i hi
  have he := congrArg (fun v : Vector Nat n=>v[i]) hh
  simp only [natPolyAt,Vector.getElem_ofFn,Vector.getElem_map] at he
  rw [VG.Proof.MlDsa.Arith.getElem!_eq f hi]
  exact he

theorem highBits_small {g : Nat} (hg : IsG g) (r : Zq) :
    0≤highBits g r ∧ highBits g r<44 := by
  rw [VG.Proof.MlDsa.Round.highBits_eq (mem_of_isG hg)]
  rcases hg with rfl | rfl <;>
    simp only [VG.Proof.MlDsa.Round.hbM,Impl.MlDsa.AArch64.Round.g32,Impl.MlDsa.AArch64.Round.g88,q] <;> omega_using []

end VG.Proof.MlDsa.AArch64.Optimized.Response

namespace VG.Proof.MlDsa.AArch64.Optimized.T0
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Proof.MlDsa VG.Proof.MlDsa.Arith VG.Proof.MlDsa.AArch64.Round
open VG.Spec.Sha3 (bytesAt)

/-- The table's windows are of the polynomial packed at `a + 3`. -/
theorem tV_win {m : Mem} {a : Addr} : WinFn (tV m a) 4096
    ((toRq (bitUnpack (bytesAt m (a + BitVec.ofNat 64 3) 416) 4095 4096))[·]!) := fun i hi => by
  have hk : i % 256 < 256 := Nat.mod_lt i (by decide)
  have hf := fld_lt m a (i % 256)
  have hv : (bitUnpack (bytesAt m (a + BitVec.ofNat 64 3) 416) 4095 4096)[i % 256]! = (4096 : Int) - fld m a (i % 256) := by
    rw [getElem!_pos (bitUnpack _ 4095 4096) _ hk, Pack.bitUnpack_get _ _ _ hk]
    rfl
  simp only [toRq_get _ hk, hv]
  unfold tV
  by_cases h : i / 256 = 1
  · rw [ite_eq_left h, ite_eq_right (by omega_using [h])]
    exact ofNat_int (by omega_using [hf])
  · rw [ite_eq_right h, ite_eq_left (by omega_using [h, hi]), ← ofInt_neg]
    exact ofNat_int (by omega_using [hf])

theorem prodAt_bounds (m : Mem) (p w : Addr) (τ j : Nat) : -(4096 * τ : Int) ≤ prodAt m p w τ j ∧ prodAt m p w τ j ≤ 4096 * τ := by
  have h : ∀ n, sumNat (fun k => tV m p ((coeffAt m w k).toNat + j)) n ≤ n * 8192 := fun n => by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      have := tV_le m p ((coeffAt m w n).toNat + j)
      rw [sumNat]
      omega_using [ih, this]
  have := h τ
  unfold prodAt
  omega_using [this]

/-- The sums of windows are `c · t₀`. -/
theorem prodAt_zq {m : Mem} {p w : Addr} {τ : Nat} {c : IPoly} (hc : Chal τ c) (hw : WinAt m w c) {j : Nat} (hj : j < 256) :
    ofInt (prodAt m p w τ j) = (nttInv (multiplyNTT (ntt (toRq c))
      (ntt (toRq (bitUnpack (bytesAt m (p + BitVec.ofNat 64 3) 416) 4095 4096)))))[j]! := by
  have h := winFn_get hc hw (tV_win (m := m) (a := p)) hj
  rw [inv_mul _ _ hj]
  have e := ofNat_int (N := sumNat (fun k => tV m p ((coeffAt m w k).toNat + j)) τ) (b := 4096 * τ) (v := prodAt m p w τ j)
    (by unfold prodAt; omega_using [])
  rw [e] at h
  grind

/-- What `vg_mldsa_hint_t0` gives of a row: `f` is `w - c s₂`, whose parts are at `l` and `h`. -/
theorem hintAt_eq {m : Mem} {p w l h : Addr} {τ γ : Nat} {c : IPoly} {f : Poly} (hg : IsG γ) (hτ : τ ≤ 61) (hc : Chal τ c)
    (hw : WinAt m w c) (hl : ∀ i < n, (coeffAt m l i).toInt = lowBits γ f[i]!)
    (hh : ∀ i < n, (coeffAt m h i).toNat = (highBits γ f[i]!).toNat) {j : Nat} (hj : j < 256) :
    hintAt m p w l h τ γ j = (Vector.zipWith (fun ci fi => makeHint γ (-ci) (fi + ci)) (nttInv (multiplyNTT (ntt (toRq c))
      (ntt (toRq (bitUnpack (bytesAt m (p + BitVec.ofNat 64 3) 416) 4095 4096))))) f)[j]!.toNat := by
  have hb := prodAt_bounds m p w τ j
  have hs := Response.highBits_small hg f[j]!
  have hhi : (coeffAt m h j).toInt = highBits γ f[j]! := by
    have := hh j hj
    rw [BitVec.toInt_eq_toNat_of_lt (by omega_using [this, hs])]
    omega_using [this, hs]
  rw [getElem!_pos _ j hj, Vector.getElem_zipWith, ← getElem!_pos _ j hj, ← getElem!_pos f j hj, ← prodAt_zq hc hw hj,
    Response.hint_makeHint hg _ _ (by omega_using [hb, hτ])]
  unfold hintAt
  rw [hl j hj, hhi]
  by_cases hp : Response.hintPredicate γ (lowBits γ f[j]! + prodAt m p w τ j) (highBits γ f[j]!)
  · rw [ite_eq_left hp, decide_eq_true hp]; rfl
  · rw [ite_eq_right hp, decide_eq_false hp]; rfl

theorem sumNat_ones (f : Vector Bool n) {g : Nat → Nat} (h : ∀ j < 256, g j = f[j]!.toNat) : sumNat g 256 = hintOnes [f] := by
  rw [Round.hintOnes_onesTo]
  have : ∀ i ≤ 256, sumNat g i = Round.onesTo f i := fun i hi => by
    induction i with
    | zero => rfl
    | succ i ih => rw [sumNat, Round.onesTo_succ, ih (by omega_using [hi]), h i (by omega_using [hi])]
  exact this 256 (Nat.le_refl _)

theorem prodsOk_iff {m : Mem} {p w : Addr} {τ γ : Nat} {c : IPoly} (hg : 0 < γ ∧ γ ≤ 524288) (hτ : τ ≤ 61) (hc : Chal τ c)
    (hw : WinAt m w c) : prodsOk m p w τ γ 256 ↔ normRq [nttInv (multiplyNTT (ntt (toRq c))
      (ntt (toRq (bitUnpack (bytesAt m (p + BitVec.ofNat 64 3) 416) 4095 4096))))] < γ := by
  rw [Verify.normRq_lt_iff hg.1]
  have key : ∀ j < 256, (-(γ : Int) < prodAt m p w τ j ∧ prodAt m p w τ j < γ ↔ normZq (nttInv (multiplyNTT (ntt (toRq c))
      (ntt (toRq (bitUnpack (bytesAt m (p + BitVec.ofNat 64 3) 416) 4095 4096)))))[j]! < γ) := fun j hj => by
    have hb := prodAt_bounds m p w τ j
    rw [← prodAt_zq hc hw hj]
    exact (Response.reduced_norm_iff _ γ (by omega_using [hb, hτ]) (by omega_using [hb, hτ]) hg.2).symm
  generalize nttInv _ = v at key ⊢
  constructor
  · intro h x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
    rw [Vector.length_toList] at hj
    rw [Vector.getElem_toList, ← getElem!_pos v j hj]
    exact (key j hj).mp (h j hj)
  · intro h j hj
    refine (key j hj).mpr (h _ ?_)
    rw [getElem!_pos v j hj]
    exact Vector.mem_toList_iff.mpr (Vector.getElem_mem hj)

end VG.Proof.MlDsa.AArch64.Optimized.T0

namespace VG.Proof.MlDsa.AArch64.Sign
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.Sign
open VG.Impl.MlDsa.AArch64.Call (Ptr Arg sc callAt seqR)
open VG.Proof.MlDsa.AArch64.Optimized
open VG.Spec.Sha3 (bytesAt)

/-- The response hint is unchanged when low/high decomposition is kept separately. -/
theorem hintRow_value (p : Params) (σ : State) (κ i : Nat) :
    Vector.zipWith (fun ci fi=>makeHint p.γ₂ (-ci) (fi+ci))
      (CT0v p σ κ i) (W'v p σ κ i) = Hv p σ κ i := by
  apply Vector.ext
  intro j hj
  simp only [Hv,VG.Proof.MlDsa.Sign.hF,VG.Proof.MlDsa.Sign.w''F,
    neg,add,Vector.getElem_zipWith,Vector.getElem_map]

/-! ## The call -/

theorem hintT0_callee (S : Nat) : CalleeOk S Impl.MlDsa.AArch64.Optimized.T0.hintT0 (T0.hintContract abi) :=
  CalleeOk.of_ct T0.hintT0_verified.1 T0.hintT0_verified.2.1 (by lit_decide) (fun _ _ h => h) (Nat.zero_le _)

/-- The packed `t₀[i]`, from the 3 bytes before it on. -/
abbrev t0Ptr (p : Params) (i : Nat) : Ptr := (.x25, skT0 p i - 3)

/-- The arguments of `vg_mldsa_hint_t0`. -/
abbrev hintArgs (p : Params) (i : Nat) : List (Reg × Arg) :=
  [(.x0, .ptr (t0Ptr p i)), (.x1, .ptr (sc oPS)), (.x2, .ptr t1P), (.x3, .imm p.τ), (.x4, .imm p.γ₂), (.x5, .ptr (hP i)), (.x6, .ptr (wP p i))]

theorem hintArgs_ok (p : Params) (i : Nat) : ∀ a ∈ hintArgs p i, a.2.Ok ∧ a.1 ∈ argRegs := by
  simp only [hintArgs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨⟨ptr_ok (by simp), by decide⟩, ⟨ptr_ok (by simp), by decide⟩, ⟨ptr_ok (by simp), by decide⟩, ⟨trivial, by decide⟩,
    ⟨trivial, by decide⟩, ⟨ptr_ok (by simp), by decide⟩, ptr_ok (by simp), by decide⟩

/-- What the hints of row `i` need of the layout. -/
def hintRowChk (p : Params) (i : Nat) : Bool :=
  inB (sgB p) (t0Ptr p i) 419 && inB (sgB p) (sc oPS) 244 && inB (sgB p) t1P 1536 && inB (sgB p) (hP i) 1024 && inB (sgB p) (wP p i) 1024 &&
    inB (sgW p) t1P 1536 && inB (sgW p) (hP i) 1024 &&
    sepB (sgR p) (sgW p) (t0Ptr p i) 419 t1P 1536 && sepB (sgR p) (sgW p) (t0Ptr p i) 419 (hP i) 1024 &&
    sepB (sgR p) (sgW p) (sc oPS) 244 t1P 1536 && sepB (sgR p) (sgW p) (sc oPS) 244 (hP i) 1024 &&
    sepB (sgR p) (sgW p) t1P 1536 (hP i) 1024 && sepB (sgR p) (sgW p) t1P 1536 (wP p i) 1024 &&
    sepB (sgR p) (sgW p) (hP i) 1024 (wP p i) 1024 &&
    decide (p.γ₂ ∈ gamma2s ∧ 0 < p.τ ∧ p.τ ≤ 60 ∧ 3 ≤ skT0 p i ∧ skT0 p i + 416 ≤ p.skLen)

theorem hintRowChk_ok {p : Params} (hp : Ok3 p) : ∀ i < p.k, hintRowChk p i = true := by
  rcases hp with rfl | rfl | rfl <;> decide

/-- What the call needs of the state. -/
structure HintRowIn (p : Params) (i : Nat) (c : IPoly) (f : Poly) (s : State) : Prop where
  chal : Chal p.τ c
  win : WinAt s.mem (pa s (sc oPS)) c
  low : ∀ j < n, (coeffAt s.mem (pa s (hP i)) j).toInt = lowBits p.γ₂ f[j]!
  high : ∀ j < n, (coeffAt s.mem (pa s (wP p i)) j).toNat = (highBits p.γ₂ f[j]!).toNat

private theorem nat64 {v : Nat} (h : v < 2 ^ 32) : (BitVec.ofNat 64 v).toNat = v := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [h])]

theorem gamma2_le {g : Nat} (h : g ∈ gamma2s) : 0 < g ∧ g ≤ 524288 := by
  rcases Round.isG_of_mem h with rfl | rfl <;> decide

theorem hintRow_pre {p : Params} {S : Nat} {s s1 : State} (L : Lay S (sgR p) (sgW p) s) {i : Nat} {c : IPoly} {f : Poly}
    (hc : hintRowChk p i = true) (h : HintRowIn p i c f s) (h1 : Args (hintArgs p i) s s1) :
    (T0.hintContract abi).pre (s1.callEntry.withRegions
      [⟨pa s (t0Ptr p i), 419⟩, ⟨pa s (sc oPS), 244⟩, ⟨pa s (wP p i), 1024⟩] [⟨pa s t1P, 1536⟩, ⟨pa s (hP i), 1024⟩]) := by
  simp only [hintRowChk, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨i1, i2⟩, i3⟩, i4⟩, i5⟩, _⟩, _⟩, d1⟩, d2⟩, d3⟩, d4⟩, d5⟩, d6⟩, d7⟩, hg, ht0, ht, _, _⟩ := hc
  have hgl := gamma2_le hg
  have h5 : s1.gpr .x5 = pa s (hP i) := h1.ptr (by simp)
  have h6 : s1.gpr .x6 = pa s (wP p i) := h1.ptr (by simp)
  sig_pre [T0.hintContract, T0.hintSig, abi, argRegs]
  rw [Args.r0 h1, Args.r1 h1, Args.r2 h1, Args.r3 h1, Args.r4 h1, h5, h6, Args.mem h1]
  simp only [Arg.val]
  rw [nat64 (by omega_using [ht]), nat64 (by omega_using [hgl])]
  sig_and_intros
  exacts [trivial, trivial, L.disj d1, L.disj d2, L.disj d3, L.disj d4, L.disj d5, L.disj d6, L.disj d7,
    L.nwp i1, L.nwp i2, L.nwp i3, L.nwp i4, L.nwp i5,
    ⟨ht0, by omega_using [ht], hgl.1, hgl.2, fun k hk => by
      have hk' := hk
      rw [← h.chal.len] at hk'
      rw [h.win k hk', List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk']
      exact winOffs_le _ 256 (Nat.le_refl _) _ (List.getElem_mem hk'),
      fun j hj => by
        rw [h.low j hj]
        have := Response.lowBits_bounds (Round.isG_of_mem hg) f[j]!
        omega_using [this, hgl]⟩]

theorem hintRowAt_ok {p : Params} {S : Nat} {s : State} (L : Lay S (sgR p) (sgW p) s) {i : Nat} {c : IPoly} {f : Poly}
    (hc : hintRowChk p i = true) (h : HintRowIn p i c f s) :
    WP isa (Impl.MlDsa.AArch64.Sign.Optimized.hintRow p i) s fun u =>
      let v := nttInv (multiplyNTT (ntt (toRq c)) (ntt (toRq (bitUnpack (bytesAt s.mem (pa s (.x25, skT0 p i)) 416) 4095 4096))))
      let g := Vector.zipWith (fun ci fi => makeHint p.γ₂ (-ci) (fi + ci)) v f
      PPostB S s u [(t1P, 1536), (hP i, 1024)] ∧ u.gpr .x24 = s.gpr .x24 ∧ HintIs u.mem (pa s (hP i)) 1 [g] ∧
      u.gpr .x0 = BitVec.ofNat 64 (hintOnes [g] + if normRq [v] < p.γ₂ then 4294967296 else 0) := by
  have hc' := hc
  simp only [hintRowChk, Bool.and_eq_true, decide_eq_true_eq] at hc'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨i1, i2⟩, i3⟩, i4⟩, i5⟩, w1⟩, w2⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hg, _, ht, h3, _⟩ := hc'
  have hgl := gamma2_le hg
  refine WP.mono (callAt_ok L.s64 (hintT0_callee S) (hintArgs_ok p i) (by simp) (fun s1 h1 => hintRow_pre L hc h h1)
    (Covers.cons (L.cR i1) (Covers.cons (L.cR i2) (Covers.cons (L.cR i5) (Covers.cons (L.cR i3) (L.cR i4))))) (Covers.cons (L.cW w1) (L.cW w2)))
    fun u ⟨hP, s1, h1, hq⟩ => ⟨hP.b, hP.cs .x24 (by decide) (by decide), ?_⟩
  have h5 : s1.gpr .x5 = pa s (Impl.MlDsa.AArch64.Sign.hP i) := h1.ptr (by simp)
  have h6 : s1.gpr .x6 = pa s (wP p i) := h1.ptr (by simp)
  sig_post [T0.hintContract, T0.hintSig, abi, argRegs] at hq
  rw [Args.r0 h1, Args.r1 h1, Args.r3 h1, Args.r4 h1, h5, h6, Args.mem h1] at hq
  simp only [Arg.val] at hq
  simp only [nat64 (show p.τ < 2 ^ 32 by omega_using [ht]), nat64 (show p.γ₂ < 2 ^ 32 by omega_using [hgl])] at hq
  have ep : pa s (.x25, skT0 p i) = pa s (t0Ptr p i) + BitVec.ofNat 64 3 := by
    rw [pa_add]
    exact congrArg (fun o => pa s (.x25, o)) (by omega_using [h3])
  have hv := fun j hj => T0.hintAt_eq (p := pa s (t0Ptr p i)) (Round.isG_of_mem hg) (by omega_using [ht]) h.chal h.win h.low h.high (j := j) hj
  rw [ep]
  refine ⟨⟨rfl, fun k hk j hj => ?_⟩, ?_⟩
  · obtain rfl : k = 0 := by omega_using [hk]
    simp only [Nat.mul_zero, Nat.zero_add, List.getD_cons_zero]
    rw [hq.1 j hj, hv j hj]
    rfl
  · rw [hq.2, T0.sumNat_ones _ hv]
    simp only [T0.prodsOk_iff hgl (by omega_using [ht] : p.τ ≤ 61) h.chal h.win]

/-- It leaks the offsets of the windows, which the challenge gives. -/
theorem hintRowAt_tr {p : Params} {S i : Nat} (hc : hintRowChk p i = true) {Q : State → State → Prop}
    (hQ : ∀ x y, Q x y → LRel S (sgR p) (sgW p) x y ∧ ∃ c f g, HintRowIn p i c f x ∧ HintRowIn p i c g y) :
    RelCT isa Q (Impl.MlDsa.AArch64.Sign.Optimized.hintRow p i) fun _ _ => True := by
  have hc' := hc
  simp only [hintRowChk, Bool.and_eq_true, decide_eq_true_eq] at hc'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨i1, i2⟩, i3⟩, i4⟩, i5⟩, w1⟩, w2⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _, _, ht, _, _⟩ := hc'
  refine callAt_tr (hintT0_callee S) (hintArgs_ok p i) (by simp) fun x y x1 y1 h h1 h2 => ?_
  obtain ⟨R, c, f, g, hx, hy⟩ := hQ x y h
  have e0 : pa x (t0Ptr p i) = pa y (t0Ptr p i) := R.pa (by show Reg.x25 ∈ bases; decide)
  have e1 : pa x (sc oPS) = pa y (sc oPS) := R.pa (by decide)
  have e2 : pa x t1P = pa y t1P := R.pa (by decide)
  have e5 : pa x (hP i) = pa y (hP i) := R.pa (by show Reg.x26 ∈ bases; decide)
  have e6 : pa x (wP p i) = pa y (wP p i) := R.pa (by show Reg.x26 ∈ bases; decide)
  refine ⟨_, _, hintRow_pre R.lx hc hx h1, ?_, ?_,
    Covers.cons (R.lx.cR i1) (Covers.cons (R.lx.cR i2) (Covers.cons (R.lx.cR i5) (Covers.cons (R.lx.cR i3) (R.lx.cR i4)))),
    Covers.cons (R.lx.cW w1) (R.lx.cW w2), ?_, ?_⟩
  · rw [e0, e1, e2, e5, e6]; exact hintRow_pre R.ly hc hy h2
  · have x5 : x1.gpr .x5 = pa x (hP i) := h1.ptr (by simp)
    have x6 : x1.gpr .x6 = pa x (wP p i) := h1.ptr (by simp)
    have y5 : y1.gpr .x5 = pa y (hP i) := h2.ptr (by simp)
    have y6 : y1.gpr .x6 = pa y (wP p i) := h2.ptr (by simp)
    have hw := hx.win
    rw [e1] at hw
    sig_pub [T0.hintContract, T0.hintSig, abi, argRegs]
    rw [Args.r0 h1, Args.r1 h1, Args.r2 h1, Args.r3 h1, Args.r4 h1, x5, x6, Args.mem h1, Args.sp h1,
      Args.r0 h2, Args.r1 h2, Args.r2 h2, Args.r3 h2, Args.r4 h2, y5, y6, Args.mem h2, Args.sp h2]
    simp only [Arg.val, e0, e1, e2, e5, e6, R.sp, nat64 (show p.τ < 2 ^ 32 by omega_using [ht])]
    rw [hw.bytes hx.chal (by omega_using [ht]) hy.win]
    simp only [and_self]
  · rw [e0, e1, e2, e5, e6]
    exact Covers.cons (R.ly.cR i1) (Covers.cons (R.ly.cR i2) (Covers.cons (R.ly.cR i5) (Covers.cons (R.ly.cR i3) (R.ly.cR i4))))
  · rw [e2, e5]; exact Covers.cons (R.ly.cW w1) (R.ly.cW w2)

/-! ## The rows -/

theorem hintRow_in {p : Params} {S : Nat} {σ s : State} {t i : Nat} (hc : hintRowChk p i = true) (hi : i < p.k)
    (h : LazyIH p S σ t i s) : HintRowIn p i (cV p σ (p.ℓ * t)) (W'v p σ (p.ℓ * t) i) s := by
  simp only [hintRowChk, Bool.and_eq_true, decide_eq_true_eq] at hc
  refine ⟨h.1.b.chal.1, h.1.b.win.win, Response.hintLow_exact (Round.isG_of_mem hc.2.1) ?_, Response.hintHigh_exact (h.1.high i hi)⟩
  have := h.1.low 0 (by omega_using [hi])
  simpa only [Nat.add_zero, R0v, W'v, VG.Proof.MlDsa.Sign.r0F] using this

theorem hintRow_ok {p : Params} {S : Nat} {σ s : State} {t i : Nat} (hc : hintRowChk p i = true) (hi : i < p.k)
    (h : LazyIH p S σ t i s) :
    WP isa (Impl.MlDsa.AArch64.Sign.Optimized.hintRow p i) s fun a =>
      PPostB S s a [(t1P, 1536), (hP i, 1024)] ∧ a.gpr .x24 = s.gpr .x24 ∧
      HintIs a.mem (pa s (hP i)) 1 [Hv p σ (p.ℓ * t) i] ∧
      a.gpr .x0 = BitVec.ofNat 64 (hintOnes [Hv p σ (p.ℓ * t) i] +
        if normRq [CT0v p σ (p.ℓ * t) i] < p.γ₂ then 4294967296 else 0) := by
  refine WP.mono (hintRowAt_ok h.1.b.l.st.lay hc (hintRow_in hc hi h)) fun a ⟨ha, h24, hints, ret⟩ => ?_
  simp only [hintRowChk, Bool.and_eq_true, decide_eq_true_eq] at hc
  have e : skT0 p i = 128 + VG.Proof.MlDsa.Sign.lenS p * p.ℓ + VG.Proof.MlDsa.Sign.lenS p * p.k + 32 * 13 * i := by
    unfold skT0 VG.Proof.MlDsa.Sign.lenS sLen; rw [Nat.mul_add]; omega_using []
  have et : nttInv (multiplyNTT (ntt (toRq (cV p σ (p.ℓ * t)))) (ntt (toRq (bitUnpack (bytesAt s.mem (pa s (.x25, skT0 p i)) 416) 4095 4096)))) =
      CT0v p σ (p.ℓ * t) i := by
    rw [sk_slice h.1.b.l.st hc.2.2.2.2.2, e]
    rfl
  rw [et, hintRow_value] at hints ret
  exact ⟨ha, h24, hints, ret⟩

/-- What the step of row `i` keeps. -/
def hintStepChk (p : Params) (i : Nat) : Bool :=
  let wr := [(t1P, 1536), (hP i, 1024)]
  let wf := [(sc oONES, 8)]
  kwChk p wr && famChk (sgR p) (sgW p) wr (yBase p) p.ℓ && famChk (sgR p) (sgW p) wr (wBase p) p.k &&
    famChk (sgR p) (sgW p) wr (5 + (i + 1)) (p.k - (i + 1)) && famChk (sgR p) (sgW p) wr 5 i && keepB (sgR p) (sgW p) wr (sc oONES) 8 &&
    wr.all (fun w => inB (sgW p) w.1 w.2) &&
    kwChk p wf && famChk (sgR p) (sgW p) wf (yBase p) p.ℓ && famChk (sgR p) (sgW p) wf (wBase p) p.k &&
    famChk (sgR p) (sgW p) wf (5 + (i + 1)) (p.k - (i + 1)) && famChk (sgR p) (sgW p) wf 5 (i + 1) &&
    inB (sgB p) (sc oONES) 8 && inB (sgW p) (sc oONES) 8 && decide (p.k ≤ 8)

theorem hintStepChk_ok {p : Params} (hp : Ok3 p) : ∀ i < p.k, hintStepChk p i = true := by
  rcases hp with rfl | rfl | rfl <;> decide

/-- The hints of row `i`, with their number and the check of `c t₀[i]`, and what its two parts write. -/
theorem hintStep_writes {p : Params} {S : Nat} {σ s : State} {t i : Nat} (hp : Ok3 p) (hi : i < p.k) (h : LazyIH p S σ t i s) :
    WP isa (Impl.MlDsa.AArch64.Sign.Optimized.hintStep p i) s fun u => LazyIH p S σ t (i + 1) u ∧ ∃ a,
      (PPostB S s a [(t1P, 1536), (hP i, 1024)] ∧ a.syms = s.syms) ∧ Lay S (sgR p) (sgW p) a ∧
      PPostB S a u [(sc oONES, 8)] ∧ u.syms = a.syms := by
  have hc := hintStepChk_ok hp i hi
  simp only [hintStepChk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨kr, zr⟩, hr⟩, lr⟩, fr⟩, orr⟩, wr⟩, kf⟩, zf⟩, hf⟩, lf⟩, ff⟩, ir⟩, iw⟩, hk⟩ := hc
  unfold Impl.MlDsa.AArch64.Sign.Optimized.hintStep
  refine WP.seq (WP.mono_syms (hintRow_ok (hintRowChk_ok hp i hi) hi h) fun a ⟨hpa, h24, hint, hret⟩ hsa => ?_)
  obtain ⟨h, hflag⟩ := h
  have L := h.b.l.st.lay
  have ba := h.b.step hpa hsa kr wr
  have za := h.z.keep L hpa zr
  have higha := h.high.keep L hpa hr
  have lowshift : SignedFam s (5 + (i + 1)) (p.k - (i + 1)) (fun j => R0v p σ (p.ℓ * t) (i + 1 + j)) (-(p.γ₂ : Int)) p.γ₂ := by
    intro j hj
    show SignedPl s (5 + (i + 1) + j) (R0v p σ (p.ℓ * t) (i + 1 + j)) _ _
    rw [show 5 + (i + 1) + j = 5 + i + (j + 1) by omega_using [], show i + 1 + j = i + (j + 1) by omega_using []]
    exact h.low (j + 1) (by omega_using [hj])
  have lowa := lowshift.keep L hpa lr
  have hintsa : HFam a 5 (i + 1) (Hv p σ (p.ℓ * t)) :=
    (HFam.keep L hpa fr h.h).snoc (by rw [hpa.pa (pS_bases _)]; exact hint)
  have onesa := (L.keepW hpa orr).trans h.ones
  have hbound : onesSum (Hv p σ (p.ℓ * t)) i + hintOnes [Hv p σ (p.ℓ * t) i] < 2 ^ 32 := by
    rw [← onesSum_succ]
    have := onesSum_le (Hv p σ (p.ℓ * t)) (i + 1)
    omega_using [hi, hk, this]
  have La := ba.l.st.lay
  refine WP.mono_syms (hintFinish_semantic (S := S) a _ _ _ _ (La.inR ir) (La.inW iw) hbound onesa hret (h24.trans hflag))
    fun b ⟨hpb, hmem, hflagb⟩ hsb => ?_
  refine ⟨⟨⟨ba.step hpb hsb kf (by simpa using iw), za.keep La hpb zf, higha.keep La hpb hf, lowa.keep La hpb lf,
    HFam.keep La hpb ff hintsa, ?_⟩, ?_⟩, a, ⟨hpa, hsa⟩, La, hpb, hsb⟩
  · rw [hpb.pa (sc_bases _), hmem, Mem.readW_writeW_self64, onesSum_succ]
  · rw [hflagb]
    apply bit_congr
    constructor
    · rintro ⟨⟨a, b⟩, c⟩
      refine ⟨a, fun j hj => ?_⟩
      rcases (by omega_using [hj] : j < i ∨ j = i) with hj | rfl
      · exact b j hj
      · exact c
    · rintro ⟨a, b⟩
      exact ⟨⟨a, fun j hj => b j (by omega_using [hj])⟩, b i (Nat.lt_succ_self i)⟩

theorem hintStep_ok {p : Params} {S : Nat} {σ s : State} {t i : Nat} (hp : Ok3 p) (hi : i < p.k) (h : LazyIH p S σ t i s) :
    WP isa (Impl.MlDsa.AArch64.Sign.Optimized.hintStep p i) s (LazyIH p S σ t (i + 1)) :=
  WP.mono (hintStep_writes hp hi h) fun _ h => h.1

theorem hintVector_ok {p : Params} {S : Nat} {σ s : State} {t : Nat} (hp : Ok3 p) (h : LazyIH p S σ t 0 s) :
    WP isa (Impl.MlDsa.AArch64.Sign.Optimized.hintVector p) s (LazyIH p S σ t p.k) := by
  unfold Impl.MlDsa.AArch64.Sign.Optimized.hintVector
  simpa only [Nat.zero_add] using seqR_ok (I := fun j s => LazyIH p S σ t j s) p.k 0
    (fun j _ hj s hs => hintStep_ok hp (by omega_using [hj]) hs) s h

end VG.Proof.MlDsa.AArch64.Sign
