module

public import VerifiedGarbage.Proof.MlDsa.X86_64.KeyGen.Seeds
public import VerifiedGarbage.Proof.MlDsa.KeyGen.Mono
import VerifiedGarbage.Proof.MlDsa.X86_64.KeyGen.Mask
import VerifiedGarbage.Proof.MlDsa.KeyGen.Leak
import VerifiedGarbage.Proof.MlDsa.DecideAt
import VerifiedGarbage.Proof.MlDsa.X86_64.KeyGen.Call
import VerifiedGarbage.Proof.MlDsa.KeyGen.Poly
import VerifiedGarbage.Proof.MlKem.X86_64.FragC
import VerifiedGarbage.Proof.MlKem.X86_64.SampleLoop

/-!
# ML-DSA key generation on x86-64: the samplers

The entries of `s₁ ‖ s₂` (`expS_piece`; those of `Â` are in `Samp8.lean`): after the
first `e` entries of `Â` and `r` of `s₁ ‖ s₂` (`KSamp`), each polynomial is
reduced (and those of `s₁ ‖ s₂` small), and `r15` is 1 if every sampler
succeeded, with the polynomials those of the standard for some bounds, or 0 if
key generation fails within the least bounds (`Good`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86_64.KeyGen

open VG VG.X86_64 VG.Proof.MlKem.X86_64
open VG.Impl.MlKem.X86_64 (Ptr sc setB seqR)
open VG.Impl.MlDsa.X86_64.KeyGen
open VG.Spec.MlDsa (Params keyGenSeeds integerToBytes Poly IPoly Bounds minBounds rejNTTPoly rejBoundedPoly keyGenInternal toRq)
open VG.Proof.MlDsa (polyAt coeffAt Reduced PolyIs)
open VG.Proof.MlDsa.KeyGen (seedA seedS Bounds.Le bmax)
open VG.Spec.Sha3 (bytesAt)

/-! ## Polynomials kept by a piece -/

section
variable {rbs wbs : List (Reg × Nat)} {s s' : State} (L : Lay rbs wbs s) {ws : List (Ptr × Nat)} (hP : PPostB s s' ws)
  {q : Ptr} (hc : keepB (rbs ++ wbs) ws q 1024 = true)
include L hP hc

theorem polyIs_frame' {f : Poly} (h : PolyIs s.mem (pa s q) f) : PolyIs s'.mem (pa s' q) f := by
  rw [hP.pa (keepB_cs hc)]
  have := L.keepBytes hP hc
  rw [hP.pa (keepB_cs hc)] at this
  exact Proof.MlDsa.KeyGen.polyIs_congr (Proof.MlDsa.KeyGen.bytes_of_bytesAt this) h

theorem formIs_frame' {F : Proof.MlDsa.Arith.Representation.Form} {f : Poly} (h : F.Is s.mem (pa s q) f) :
    F.Is s'.mem (pa s' q) f := by
  rw [hP.pa (keepB_cs hc)]
  have := L.keepBytes hP hc
  rw [hP.pa (keepB_cs hc)] at this
  exact h.congr fun _ hi => Proof.MlDsa.KeyGen.coeffAt_congr (Proof.MlDsa.KeyGen.bytes_of_bytesAt this) hi

end

/-! ## What the samplers leave -/

/-- The coefficients of `x` are in `[-η, η]`. -/
def Small (η : Nat) (x : IPoly) : Prop := ∀ c ∈ x.toList, -(η : Int) ≤ c ∧ c ≤ η

/-- `r15` after the first `e` entries of `Â` and `r` of `s₁ ‖ s₂`: 1 if they
are those of the standard, `A` and `S`, for some bounds; 0 if key generation
fails within the least bounds. -/
def Good (p : Params) (σ : State) (e r : Nat) (A : Nat → Poly) (S : Nat → IPoly) (v : BitVec 64) : Prop :=
  (v = 1 ∧ ∃ b : Bounds, (∀ e' < e, rejNTTPoly b.rejNTT (seedA (rhoOf p σ) (e' / p.ℓ) (e' % p.ℓ)) = some (A e')) ∧
      ∀ r' < r, rejBoundedPoly p.η b.rejBounded (seedS (rho'Of p σ) r') = some (S r')) ∨
    (v = 0 ∧ keyGenInternal p minBounds (xiOf σ) = none)

/-- After the first `e` entries of `Â` and `r` of `s₁ ‖ s₂`. -/
structure KSamp (p : Params) (σ : State) (e r : Nat) (s : State) : Prop where
  k1 : K1 p σ s
  ex : ∃ (A : Nat → Poly) (S : Nat → IPoly), (∀ e' < e, PolyIs s.mem (pa s (aP e')) (A e')) ∧
    (∀ r' < r, PolyIs s.mem (pa s (sP p r')) (toRq (S r')) ∧ Small p.η (S r')) ∧ Good p σ e r A S (s.gpr .r15)

theorem KSamp.keep {p : Params} (hF : PFacts p) {σ : State} (hp : (kgK p).pre σ) {e r : Nat} {s s' : State}
    (h : KSamp p σ e r s) {ws : List (Ptr × Nat)} (hP : PPostB s s' ws) (hx : MX s' = MX s)
    (hc : k1Chk p ws = true) (ha : ∀ e' < e, keepB (kgB p) ws (aP e') 1024 = true)
    (hs : ∀ r' < r, keepB (kgB p) ws (sP p r') 1024 = true) (h15 : s'.gpr .r15 = s.gpr .r15) :
    KSamp p σ e r s' := by
  obtain L := h.k1.kc.lay hF hp
  obtain ⟨A, S, hA, hS, hG⟩ := h.ex
  refine ⟨h.k1.step hF hp hP hx hc, A, S, fun e' he' => ?_, fun r' hr' => ?_, by rw [h15]; exact hG⟩
  · exact polyIs_frame' L hP (ha e' he') (hA e' he')
  · exact ⟨polyIs_frame' L hP (hs r' hr') (hS r' hr').1, (hS r' hr').2⟩

/-! ## A masked polynomial -/

theorem polyAt_coeff {m m' : Mem} {q : Addr} (h : ∀ i < 256, coeffAt m' q i = coeffAt m q i) :
    polyAt m' q = polyAt m q :=
  Vector.ext fun i hi => by simp only [polyAt, Vector.getElem_ofFn, h i hi]

/-- Kept if the sampler succeeded. -/
theorem masked_one {m m' : Mem} {q : Addr} {r : BitVec 32} (hr : r = 1)
    (h : ∀ i < 256, coeffAt m' q i = if r = 1 then coeffAt m q i else 0) :
    polyAt m' q = polyAt m q ∧ (Reduced m q → Reduced m' q) := by
  obtain h' : ∀ i < 256, coeffAt m' q i = coeffAt m q i := fun i hi => by rw [h i hi, ifp hr]
  exact ⟨polyAt_coeff h', fun hq i hi => by rw [h' i hi]; exact hq i hi⟩

/-- Zero if it failed. -/
theorem masked_zero {m m' : Mem} {q : Addr} {r : BitVec 32} (hr : r ≠ 1)
    (h : ∀ i < 256, coeffAt m' q i = if r = 1 then coeffAt m q i else 0) :
    PolyIs m' q (toRq (Vector.replicate 256 0)) := by
  obtain h' : ∀ i < 256, coeffAt m' q i = 0 := fun i hi => by rw [h i hi, ifn hr]
  refine ⟨fun i hi => by rw [h' i hi]; decide, Vector.ext fun i hi => ?_⟩
  simp only [polyAt, Vector.getElem_ofFn, h' i hi, toRq, Vector.getElem_map, Vector.getElem_replicate]
  rfl

theorem small_zero (η : Nat) : Small η (Vector.replicate 256 0) := fun c hc => by
  rw [Vector.mem_toList_iff, Vector.mem_replicate] at hc
  rw [hc.2]; omega_using []

theorem outcome_01 {α : Type} {f : Bounds → Option α} {r : BitVec 32} {out : α}
    (h : Spec.MlDsa.Outcome f r out) : r = 0 ∨ r = 1 := by
  rcases h with ⟨h, _⟩ | ⟨h, _⟩
  exacts [.inr h, .inl h]

theorem r15_and {v : BitVec 64} (hv : v = 0 ∨ v = 1) {r : BitVec 32} (hr : r = 0 ∨ r = 1) :
    BitVec.setWidth 64 (v.setWidth 32 &&& r) = if v = 1 ∧ r = 1 then 1 else 0 := by
  rcases hv with rfl | rfl <;> rcases hr with rfl | rfl <;> decide

theorem good_01 {p : Params} {σ : State} {e r : Nat} {A : Nat → Poly} {S : Nat → IPoly} {v : BitVec 64}
    (h : Good p σ e r A S v) : v = 0 ∨ v = 1 := by
  rcases h with ⟨h, _⟩ | ⟨h, _⟩
  exacts [.inr h, .inl h]

theorem sc1_bases (o n : Nat) : ∀ w ∈ [(sc o, n)], w.1.1 ∈ bases := fun w hw => by
  rw [List.mem_singleton] at hw; subst hw; exact rbx_bases

/-! ## An entry of `Â` -/

theorem seedA_eq (ρ : List Byte) (r s : Nat) :
    seedA ρ r s = ρ ++ [BitVec.ofNat 8 s, BitVec.ofNat 8 r] := by
  simp only [seedA, Proof.MlDsa.KeyGen.integerToBytes_one, List.append_assoc]; rfl

theorem k1_sP {p : Params} (hF : PFacts p) {r : Nat} (hr : r < p.ℓ + p.k) : k1Chk p [(sP p r, 1024)] = true := by
  have := hF.k; have := hF.l
  exact k1Chk_rbx (by simp only [oP, VG.Impl.MlKem.X86_64.oSS]; omega_using [])
    (by simp only [scrLen, Spec.MlDsa.keyGenScratchWords, oP]; omega_using [hr])

/-! ## Constant time -/

theorem rho_pub {p : Params} {σ₁ σ₂ : State} (pub : (kgK p).pub σ₁ σ₂) : rhoOf p σ₁ = rhoOf p σ₂ :=
  (Proof.MlDsa.KeyGen.keyGenLeak_split pub.2.2.2.2.2).1

theorem rej_pub {p : Params} {σ₁ σ₂ : State} (pub : (kgK p).pub σ₁ σ₂) {r : Nat} (hr : r < p.ℓ + p.k) :
    Spec.MlDsa.rejBoundedLeak p.η (seedS (rho'Of p σ₁) r) = Spec.MlDsa.rejBoundedLeak p.η (seedS (rho'Of p σ₂) r) :=
  (Proof.MlDsa.KeyGen.keyGenLeak_split pub.2.2.2.2.2).2 r hr

theorem Two.post {p : Params} {x y x' y' : State} (T : Two p x y) {W₁ W₂ : List Region} (hx : PostB x x' W₁)
    (hy : PostB y y' W₂) : Two p x' y' :=
  ⟨⟨T.sx.lay.post hx (kgB_bases p), by rw [hx.rsp]; exact T.sx.h32⟩,
    ⟨T.sy.lay.post hy (kgB_bases p), by rw [hy.rsp]; exact T.sy.h32⟩,
    fun r hr => by
      have hb : r ∈ bases := by simp only [kgRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
                                rcases hr with rfl | rfl | rfl <;> decide
      rw [hx.bs r hb, hy.bs r hb]; exact T.regs r hr, by rw [hx.rsp, hy.rsp]; exact T.rsp⟩

/-- A piece that leaks the same, and keeps the layout, leaves two runs in it. -/
theorem RelCT.two {p : Params} {c : Prog isa} {P : State → State → Prop} (hP : ∀ x y, P x y → Two p x y)
    (htr : RelCT isa P c fun _ _ => True)
    (hok : ∀ x y, P x y → WP isa c x (fun x' => ∃ W, PostB x x' W) ∧ WP isa c y (fun y' => ∃ W, PostB y y' W)) :
    RelCT isa P c (Two p) :=
  RelCT.postDep htr (F := fun x x' => ∃ W, PostB x x' W) hok fun x y _ _ h ⟨_, hx⟩ ⟨_, hy⟩ => (hP x y h).post hx hy

/-- `RelCT.two`, with what else relates the two runs after it. -/
theorem RelCT.twoAnd {p : Params} {c : Prog isa} {P Q : State → State → Prop} (hP : ∀ x y, P x y → Two p x y)
    (htr : RelCT isa P c Q)
    (hok : ∀ x y, P x y → WP isa c x (fun x' => ∃ W, PostB x x' W) ∧ WP isa c y (fun y' => ∃ W, PostB y y' W)) :
    RelCT isa P c fun x y => Two p x y ∧ Q x y :=
  fun _ _ _ _ _ _ hp e₁ e₂ => have h := htr _ _ _ _ _ _ hp e₁ e₂
    ⟨h.1, (RelCT.two hP (RelCT.mono htr (fun _ _ h => h) fun _ _ _ => trivial) hok _ _ _ _ _ _ hp e₁ e₂).2, h.2⟩

/-! ## An entry of `s₁ ‖ s₂` -/

theorem seedS_eq (ρ' : List Byte) {r : Nat} (hr : r < 256) : seedS ρ' r = ρ' ++ [BitVec.ofNat 8 r, 0] := by
  simp only [seedS, Proof.MlDsa.KeyGen.integerToBytes_two hr]

theorem eta_of {p : Params} (hF : PFacts p) : p.η = 2 ∨ p.η = 4 := by
  rcases hF.eta with ⟨h, _⟩ | ⟨h, _⟩
  exacts [.inl h, .inr h]

/-- The seed of `RejBoundedPoly`, once its index is set. -/
theorem sbSeed {p : Params} {s s' : State} (L : Lay kgR (kgW p) s) {r : Nat} (hr : r < 256)
    (hP : PPost s s' [(sc (oSB + 64), 1)]) (hb : bytesAt s'.mem (pa s (sc (oSB + 64))) 1 = [BitVec.ofNat 8 r])
    {ρ' : List Byte} (h64 : bytesAt s.mem (pa s (sc oSB)) 64 = ρ') (h65 : bytesAt s.mem (pa s (sc (oSB + 65))) 1 = [0]) :
    bytesAt s'.mem (pa s' (sc oSB)) 66 = seedS ρ' r := by
  obtain k64 := L.keepBytes hP.b (p := sc oSB) (l := 64) (by lay)
  obtain k65 := L.keepBytes hP.b (p := sc (oSB + 65)) (l := 1) (by lay)
  rw [hP.pa rbx_cs] at k64 k65 ⊢
  rw [show 66 = 64 + 1 + 1 from rfl, Proof.MlKem.bytesAt_add, Proof.MlKem.bytesAt_add, k64, h64,
    show pa s (sc oSB) + BitVec.ofNat 64 64 = pa s (sc (oSB + 64)) from off_add _ _ _, hb,
    show pa s (sc oSB) + BitVec.ofNat 64 (64 + 1) = pa s (sc (oSB + 65)) from off_add _ _ _, k65, h65, seedS_eq _ hr,
    List.append_assoc]
  rfl

theorem started_frame {p : Params} {s s' : State} (L : Lay kgR (kgW p) s) {ws : List (Ptr × Nat)} (hP : PPostB s s' ws)
    {q : Ptr} (hc : keepB (kgB p) ws q 1112 = true) {B : List Byte} (h : Sample.Started s.mem (pa s q) B) :
    Sample.Started s'.mem (pa s' q) B := by
  have hb := L.keepBytes hP hc
  rw [hP.pa (keepB_cs hc)] at hb ⊢
  refine h.congr fun k hk => ?_
  have : (bytesAt s'.mem (pa s q) 1112)[k]! = (bytesAt s.mem (pa s q) 1112)[k]! := by rw [hb]
  rwa [Proof.MlKem.bytesAt_getElem! _ _ hk, Proof.MlKem.bytesAt_getElem! _ _ hk] at this

theorem fours_12 (p : Params) (g : Nat) : fours p g = 1 ∨ fours p g = 2 := by
  unfold fours; split
  exacts [.inl rfl, .inr rfl]

/-- The working space of entry `8 g + j`: number `4 fours p g - 1 - j`. -/
theorem wP_eq {p : Params} {g j : Nat} (hj : j < 8) (hr : 8 * g + j < p.ℓ + p.k) :
    ∃ i < 8, i + j + 1 = 4 * fours p g ∧ wP p (8 * g + j) = sc (oR8 p + 1152 * i) := by
  have hf : j < 4 * fours p g := by
    unfold fours; split <;> rename_i h
    · omega_using [hr, h]
    · exact hj
  refine ⟨4 * fours p g - 1 - j, ?_, by omega_using [hf], ?_⟩
  · have := fours_12 p g
    omega_using [this]
  · rw [wP, show (8 * g + j) / 8 = g by omega_using [hj], show (8 * g + j) % 8 = j by omega_using [hj]]

/-- Before entry `r` of `s₁ ‖ s₂`, of group `g`: `r14d` is 1 if `v`, with the working space of each of the
group's samplers that are left started, and 0 otherwise. -/
structure KSt (v : Bool) (p : Params) (e : Nat) (σ : State) (g r : Nat) (s : State) : Prop where
  ks : KSamp p σ e r s
  r14 : (s.gpr .r14).setWidth 32 = (if v then 1 else 0 : BitVec 32)
  st : v = true → ∀ i k, i + k + 1 = 4 * fours p g → r ≤ 8 * g + k →
    Sample.Started s.mem (pa s (sc (oR8 p + 1152 * i))) (seedS (rho'Of p σ) (8 * g + k))

theorem k1_wP {p : Params} (hF : PFacts p) (r : Nat) : k1Chk p [(wP p r, 2048)] = true := by
  have := hF.k; have := hF.l
  have hf := fours_12 p (r / 8)
  exact k1Chk_rbx (by simp only [oR8, oP, VG.Impl.MlKem.X86_64.oSS]; omega_using [])
    (by simp only [scrLen, Spec.MlDsa.keyGenScratchWords, oR8, oP]; omega_using [hf])

theorem expS_ok {v : Bool} {P : Prims} (hP : PrimsOk P) {p : Params} (hF : PFacts p) {e : Nat} (he : e ≤ p.k * p.ℓ) {σ : State} (hp : (kgK p).pre σ)
    {g j : Nat} (hj : j < 8) (hr : 8 * g + j < p.ℓ + p.k) {s : State} (h' : KSt v p e σ g (8 * g + j) s) :
    WP isa (expS P p (8 * g + j)) s (KSt v p e σ g (8 * g + j + 1)) := by
  obtain ⟨i, hi, hij, hw⟩ := wP_eq hj hr
  obtain ⟨r, hrj⟩ : ∃ r, r = 8 * g + j := ⟨_, rfl⟩
  obtain h := h'.ks
  rw [← hrj] at hw
  rw [← hrj] at h hr ⊢
  obtain hkl := hF.kl; have hl := hF.l; have hk := hF.k
  obtain L := h.k1.kc.lay hF hp
  unfold expS
  refine WP.seq (WP.mono (WP.mx (noLd_spec (setB_noLd _ _)) (setB_okL L (p := sc (oSB + 64)) (v := r) (by decide) (by omega_using [hr, hl, hk])
    (by layd))) fun s₁ ⟨⟨hP₁, hb₁⟩, hx₁⟩ => ?_)
  obtain h₁ : KSamp p σ e r s₁ := by
    refine h.keep hF hp hP₁.b hx₁ ?_ (fun e' he' => ?_) (fun r' hr' => ?_) (hP₁.cs .r15 (by decide))
    · layd
    · obtain he' := Nat.lt_of_lt_of_le he' he; layd
    · layd
  obtain S₁ := h₁.k1.kc.site hF hp
  obtain hseed := sbSeed L (by omega_using [hr, hl, hk]) hP₁ hb₁ h.k1.sb h.k1.z
  obtain hR : Ready v (sc oSB) (wP p r) s₁ := ⟨by rw [hP₁.b.bs .r14 (by decide)]; exact h'.r14, fun hv => by
    rw [hseed, hw, hrj]
    exact started_frame L hP₁.b (by layd) (h'.st hv i j hij (Nat.le_refl _))⟩
  refine WP.seq (WP.mono (rejBAt_ok (sd := sc oSB) (a := sP p r) (w := wP p r) (eta_of hF) (sc_ok _ (by decide))
    (sc_ok _ (by simp only [oP]; omega_using [hr, hkl, hl, hk])) (by rw [hw]; exact sc_ok _ (by simp only [oR8, oP]; omega_using [hkl, hl, hk, hi]))
    (by layd) (by rw [hw]; layd) (by rw [hw]; layd) (by layd) (by rw [hw]; layd) hP.rejBounded S₁ hR)
    fun s₂ ⟨hP₂, hx₂, hred, hout⟩ => ?_)
  rw [hseed] at hout
  have hP₂' : PPostB s₁ s₂ [(sP p r, 1024), (wP p r, 2048)] := hP₂.b
  obtain L₂ := S₁.lay.post hP₂' (kgB_bases p)
  obtain hr01 := outcome_01 hout
  obtain h15₂ : s₂.gpr .r15 = s₁.gpr .r15 := hP₂.cs .r15 (by decide)
  obtain ⟨A, S, hA, hS, hG⟩ := h₁.ex
  refine WP.mono (maskPub_ok L₂ (a := sP p r) (N := 256) (sc_ok _ (by simp only [oP]; omega_using [hr, hkl, hl, hk]))
    (show Reg.rbx ≠ .r15 by decide) rbx_bases (by decide) (by decide) (by decide) (by layd) hr01
    (by rw [h15₂]; exact good_01 hG)) fun s₃ ⟨hP₃, hx₃, h15, hco⟩ => ?_
  have hP₃' : PPostB s₂ s₃ [(sP p r, 1024)] := hP₃
  obtain hP₁₃ := PPostB.app hP₂' hP₃' (sc1_bases _ _)
  have L₁ := S₁.lay
  obtain e₂ : pa s₂ (sP p r) = pa s₁ (sP p r) := hP₂'.pa rbx_bases
  obtain e₃ : pa s₃ (sP p r) = pa s₂ (sP p r) := hP₃'.pa rbx_bases
  rw [e₂] at hco
  rw [h15₂, r15_and (good_01 hG) hr01] at h15
  obtain k1 := h₁.k1.step hF hp hP₁₃ (hx₃.trans hx₂)
    (k1Chk_append (ws₁ := [_, _]) (k1Chk_append (ws₁ := [_]) (k1_sP hF hr) (k1_wP hF r)) (k1_sP hF hr))
  refine ⟨?_, by rw [hP₁₃.bs .r14 (by decide)]; exact hR.r14, fun hv i' k hk4 hrk => ?_⟩
  rotate_left
  · have hii : i' < i := by omega_using [hrk, hrj, hij, hk4]
    refine started_frame L₁ hP₁₃ ?_ (started_frame L hP₁.b ?_ (h'.st hv i' k hk4 (by omega_using [hrk, hrj])))
    · rw [hw]
      clear hij hk4 hj hrk
      layd
    · obtain hi' := Nat.lt_trans hii hi
      clear hij hk4 hii hj hrk
      layd
  obtain kA : ∀ e' < e, PolyIs s₃.mem (pa s₃ (aP e')) (A e') := fun e' he' =>
    polyIs_frame' L₁ hP₁₃ (by obtain he' := Nat.lt_of_lt_of_le he' he; rw [hw]; layk) (hA e' he')
  obtain kS : ∀ r' < r, PolyIs s₃.mem (pa s₃ (sP p r')) (toRq (S r')) ∧ Small p.η (S r') := fun r' hr' =>
    ⟨polyIs_frame' L₁ hP₁₃ (by layd) (hS r' hr').1, (hS r' hr').2⟩
  by_cases ho : (s₂.gpr .rax).setWidth 32 = 1
  · -- The sampler succeeded.
    obtain ⟨b', hb'⟩ : ∃ b' : Bounds, (rejBoundedPoly p.η b'.rejBounded (seedS (rho'Of p σ) r)).map toRq =
        some (polyAt s₂.mem (pa s₁ (sP p r))) := by
      rcases hout with ⟨_, h⟩ | ⟨h, _⟩
      · exact h
      · rw [h] at ho; exact absurd ho (by decide)
    obtain ⟨x, hx, htx⟩ := Option.map_eq_some_iff.mp hb'
    refine ⟨k1, A, fun r' => if r' = r then x else S r', kA, fun r' hr' => ?_, ?_⟩
    · dsimp only
      rcases (by omega_using [hr'] : r' < r ∨ r' = r) with hr' | rfl
      · rw [ifn (by omega_using [hr'])]; exact kS r' hr'
      · rw [ifp rfl, e₃, e₂, htx, ← (masked_one ho hco).1]
        exact ⟨⟨(masked_one ho hco).2 (hred ho), rfl⟩, Proof.MlDsa.KeyGen.rejBoundedPoly_range hx⟩
    · rw [h15]
      rcases hG with ⟨h1, b, hbA, hbS⟩ | ⟨h0, hn⟩
      · refine .inl ⟨by rw [ifp ⟨h1, ho⟩], bmax b b', fun e' he' =>
          Proof.MlDsa.KeyGen.rejNTTPoly_mono (Proof.MlDsa.KeyGen.Bounds.le_max_left b b').rejNTT (hbA e' he'),
          fun r' hr' => ?_⟩
        dsimp only
        rcases (by omega_using [hr'] : r' < r ∨ r' = r) with hr' | rfl
        · rw [ifn (by omega_using [hr'])]
          exact Proof.MlDsa.KeyGen.rejBoundedPoly_mono (Proof.MlDsa.KeyGen.Bounds.le_max_left b b').rejBounded
            (hbS r' hr')
        · rw [ifp rfl]
          exact Proof.MlDsa.KeyGen.rejBoundedPoly_mono (Proof.MlDsa.KeyGen.Bounds.le_max_right b b').rejBounded hx
      · rw [ifn (fun h => by rw [h.1] at h0; exact absurd h0 (by decide))]
        exact .inr ⟨rfl, hn⟩
  · -- It failed: the polynomial is zero.
    obtain hn : rejBoundedPoly p.η minBounds.rejBounded (seedS (rho'Of p σ) r) = none := by
      rcases hout with ⟨h, _⟩ | ⟨_, h⟩
      · exact absurd h ho
      · exact Option.map_eq_none_iff.mp h
    refine ⟨k1, A, fun r' => if r' = r then Vector.replicate 256 0 else S r', kA, fun r' hr' => ?_, ?_⟩
    · dsimp only
      rcases (by omega_using [hr'] : r' < r ∨ r' = r) with hr' | rfl
      · rw [ifn (by omega_using [hr'])]; exact kS r' hr'
      · rw [ifp rfl, e₃, e₂]
        exact ⟨masked_zero ho hco, small_zero _⟩
    · rw [h15, ifn (fun h => ho h.2)]
      exact .inr ⟨rfl, Proof.MlDsa.KeyGen.keyGenInternal_none_S hr hn⟩

theorem setS_taint : ∀ v < 16, (taint.check (X86_64.Taint.ofRegs [.rbx]) (.block (setB (sc (oSB + 64)) v))
    (.block [])).isSome = true := by decide +kernel

theorem expS_tr {v : Bool} {P : Prims} (hP : PrimsOk P) {p : Params} (hF : PFacts p) {e g j : Nat} (hj : j < 8)
    (hr : 8 * g + j < p.ℓ + p.k) : RelCT isa (R p (KSt v p e · g (8 * g + j))) (expS P p (8 * g + j)) fun _ _ => True := by
  obtain ⟨i, hi, hij, hw⟩ := wP_eq hj hr
  obtain ⟨r, hrj⟩ : ∃ r, r = 8 * g + j := ⟨_, rfl⟩
  rw [← hrj] at hw
  obtain hkl := hF.kl; have hl := hF.l; have hk := hF.k
  let B := fun (ρ : List Byte) (x : State) => bytesAt x.mem (pa x (sc oSB)) 64 = ρ ∧
      bytesAt x.mem (pa x (sc (oSB + 65))) 1 = [0] ∧ (x.gpr .r14).setWidth 32 = (if v then 1 else 0 : BitVec 32) ∧
      (v = true → Sample.Started x.mem (pa x (wP p r)) (seedS ρ r))
  refine rel_of (Q := fun x y => Two p x y ∧ ∃ ρ₁ ρ₂ : List Byte, B ρ₁ x ∧ B ρ₂ y ∧
      Spec.MlDsa.rejBoundedLeak p.η (seedS ρ₁ r) = Spec.MlDsa.rejBoundedLeak p.η (seedS ρ₂ r))
    ?_ fun _ _ _ _ p₁ p₂ pub h₁ h₂ => ⟨kc_two hF p₁ p₂ pub h₁.ks.k1.kc h₂.ks.k1.kc, _, _,
      ⟨h₁.ks.k1.sb, h₁.ks.k1.z, h₁.r14, fun hv => by rw [hw, hrj]; exact h₁.st hv i j hij (Nat.le_refl _)⟩,
      ⟨h₂.ks.k1.sb, h₂.ks.k1.z, h₂.r14, fun hv => by rw [hw, hrj]; exact h₂.st hv i j hij (Nat.le_refl _)⟩,
      rej_pub pub (by rw [hrj]; exact hr)⟩
  rw [← hrj] at hr ⊢
  unfold expS
  let F := fun (x x' : State) => (∃ W, PostB x x' W) ∧ ∀ ρ' : List Byte, B ρ' x →
    bytesAt x'.mem (pa x' (sc oSB)) 66 = seedS ρ' r ∧ Ready v (sc oSB) (wP p r) x'
  obtain hF1 : ∀ x, Site p x → WP isa (.block (setB (sc (oSB + 64)) r)) x (F x) := fun x S =>
    WP.mono (WP.mx (noLd_spec (setB_noLd _ _)) (setB_okL S.lay (p := sc (oSB + 64)) (v := r) (by decide) (by omega_using [hr, hl, hk])
      (by layd))) fun x' ⟨⟨hP₁, hb⟩, _⟩ => ⟨⟨_, hP₁.b⟩, fun _ ⟨h64, h65, h14, hst⟩ => by
        have hsd := sbSeed S.lay (by omega_using [hr, hl, hk]) hP₁ hb h64 h65
        exact ⟨hsd, by rw [hP₁.b.bs .r14 (by decide)]; exact h14, fun hv => by
          rw [hsd]; exact started_frame S.lay hP₁.b (by rw [hw]; layd) (hst hv)⟩⟩
  refine RelCT.seq (RelCT.postDep (taintRel [.rbx] (fun x y h => two_rbx h.1) (setS_taint _ (by omega_using [hr, hl, hk])))
    (F := F) (fun x y h => ⟨hF1 x h.1.sx, hF1 y h.1.sy⟩)
    (Q := fun x y => Two p x y ∧ Ready v (sc oSB) (wP p r) x ∧ Ready v (sc oSB) (wP p r) y ∧
      Spec.MlDsa.rejBoundedLeak p.η (bytesAt x.mem (pa x (sc oSB)) 66) =
      Spec.MlDsa.rejBoundedLeak p.η (bytesAt y.mem (pa y (sc oSB)) 66))
    fun x y x' y' ⟨T, _, _, a1, a2, a3⟩ ⟨⟨_, hx⟩, bx⟩ ⟨⟨_, hy⟩, by'⟩ =>
      ⟨T.post hx hy, (bx _ a1).2, (by' _ a2).2, by rw [(bx _ a1).1, (by' _ a2).1, a3]⟩) ?_
  obtain ow : PtrOk (wP p r) := by rw [hw]; exact sc_ok _ (by simp only [oR8, oP]; omega_using [hkl, hl, hk, hi])
  obtain ok := fun x (S : Site p x) (R : Ready v (sc oSB) (wP p r) x) =>
    WP.mono (rejBAt_ok (sd := sc oSB) (a := sP p r) (w := wP p r) (eta_of hF) (sc_ok _ (by decide))
    (sc_ok _ (by simp only [oP]; omega_using [hr, hkl, hl, hk])) ow (by layd) (by rw [hw]; layd) (by rw [hw]; layd) (by layd) (by rw [hw]; layd) hP.rejBounded S R)
    fun _ h => (⟨_, h.1.b⟩ : ∃ W, PostB x _ W)
  exact RelCT.seq (RelCT.twoAnd (fun _ _ h => h.1) (rejBAt_tr (eta_of hF) (sc_ok _ (by decide))
      (sc_ok _ (by simp only [oP]; omega_using [hr, hkl, hl, hk])) ow (by layd) (by rw [hw]; layd) (by rw [hw]; layd) (by layd) (by rw [hw]; layd) hP.rejBounded.mx hP.rejBoundedRet
      (show Reg.rbx ∈ kgRegs by decide) (show Reg.rbx ∈ kgRegs by decide) (show Reg.rbx ∈ kgRegs by decide))
      fun x y h => ⟨ok x h.1.sx h.2.1, ok y h.1.sy h.2.2.1⟩)
    (maskPub_tr (a := sP p r) (N := 256) (sc_ok _ (by simp only [oP]; omega_using [hr, hkl, hl, hk])) (show Reg.rbx ≠ .r15 by decide)
      (show Reg.rbx ≠ .rax by decide) (by decide) fun x y h => ⟨h.1.pa (show Reg.rbx ∈ kgRegs by decide), h.1.rsp, h.2⟩)

/-! ## The hashes of eight entries of `s₁ ‖ s₂` -/

/-- `KSamp` does not read `r14`. -/
theorem KSamp.r14 {p : Params} {σ : State} {e r : Nat} {s s' : State} (h : KSamp p σ e r s) (hrd : s'.rd = s.rd)
    (hwr : s'.wr = s.wr) (hm : s'.mem = s.mem) (hx : MX s' = MX s) (hg : ∀ q : Reg, q ≠ .r14 → s'.gpr q = s.gpr q) :
    KSamp p σ e r s' := by
  obtain hsc : ∀ o, pa s' (sc o) = pa s (sc o) := fun o => by
    show s'.gpr .rbx + _ = s.gpr .rbx + _; rw [hg _ (by decide)]
  obtain ⟨A, S, hA, hS, hG⟩ := h.ex
  obtain ⟨⟨T, mx⟩, h1, h2, h3, h4⟩ := h.k1
  refine ⟨⟨⟨⟨hrd.trans T.rd, hwr.trans T.wr, (hg _ (by decide)).trans T.rsp, fun q hq => ?_, fun k hk => ?_,
      (hg _ (by decide)).trans T.bp, by rw [hm]; exact T.ret⟩, hx.trans mx⟩, ?_, ?_, ?_, fun k hk => ?_⟩, A, S, fun e' he' => ?_,
    fun r' hr' => ?_, by rw [hg _ (by decide)]; exact hG⟩
  · rw [hg _ (by revert q; decide)]; exact T.regs q hq
  · rw [hm, hsc]; exact T.saved k hk
  · rw [hm, hsc]; exact h1
  · rw [hm, hsc]; exact h2
  · rw [hm, hsc]; exact h3
  · rw [hm, hsc]; exact h4 k hk
  · rw [hm, hsc]; exact hA e' he'
  · rw [hm, hsc]; exact hS r' hr'

theorem startS_piece {v : Bool} {P : Prims} (hv : Callee P.streams fun stk => Sample.streamsContract v X86_64.abi stk)
    {p : Params} (hF : PFacts p) {e : Nat} (he : e ≤ p.k * p.ℓ) {g : Nat} (hg : 8 * g < p.ℓ + p.k) :
    Piece p (KSamp p · e (8 * g)) (KSt v p e · g (8 * g)) (startS P p g) := by
  obtain hkl := hF.kl; have hl := hF.l; have hk := hF.k
  obtain hf := fours_12 p g
  obtain hr : 8 * g + 4 * fours p g - 1 < 256 ∧ (fours p g = 1 ∨ fours p g = 2) ∧ 4 * fours p g ≤ 8 * g + 4 * fours p g - 1 + 1 := by
    omega_using [hg, hl, hk, hf]
  obtain ow := sc_ok (oR8 p) (by simp only [oR8, oP]; omega_using [hkl, hl, hk])
  obtain h1 : sepB (kgB p) (sc oSB) 64 (sc (oR8 p)) 10912 = true := by layd
  obtain w1 : inB (kgW p) (sc (oR8 p)) 10912 = true := by layd
  refine ⟨fun σ s hp h => ?_, ?_⟩
  · have S := h.k1.kc.site hF hp
    unfold startS
    refine WP.seq (WP.mono (strAt_ok hr (sc_ok _ (by decide)) ow h1 w1 hv S) fun s₁ ⟨hP₀, hx₁, ha, hst⟩ => ?_)
    have hP₁ : PPost s s₁ [(sc (oR8 p), 10912)] := hP₀
    obtain h₁ : KSamp p σ e (8 * g) s₁ := by
      refine h.keep hF hp hP₁.b hx₁ ?_ (fun e' he' => ?_) (fun r' hr' => ?_) (hP₁.cs .r15 (by decide))
      · layd
      · obtain he' := Nat.lt_of_lt_of_le he' he; layd
      · layd
    refine WP.mono (WP.mx (c := .block [.mov32 .r14 (.reg .rax)]) (by simp [instrs, loadsMxcsr]) (WP.keep [.r14] (Q := fun s' => s'.mem = s₁.mem ∧
      s'.gpr .r14 = ((s₁.gpr .rax).setWidth 32).setWidth 64) (by xrun) (by decide))) fun s₂ ⟨⟨⟨hm, h14⟩, k⟩, hx⟩ => ?_
    have hsc : ∀ o, pa s₂ (sc o) = pa s₁ (sc o) := fun o => by
      show s₂.gpr .rbx + _ = s₁.gpr .rbx + _; rw [k.gpr (by decide)]
    refine ⟨h₁.r14 k.2.1 k.2.2 hm hx fun q hq => k.gpr (by simpa using hq), by rw [h14, w32_w64, ha],
      fun hv i k hik _ => ?_⟩
    rw [hm, hsc, hP₁.pa rbx_cs, seedS_eq _ (by omega_using [hr, hik])]
    have := hst hv i (by omega_using [hik])
    rw [h.k1.sb] at this
    rwa [show pa s (sc (oR8 p)) + BitVec.ofNat 64 (1152 * i) = pa s (sc (oR8 p + 1152 * i)) from off_add _ _ _,
      show 8 * g + 4 * fours p g - 1 - i = 8 * g + k by omega_using [hik]] at this
  · unfold startS
    refine rel_of (Q := Two p) (RelCT.seq (strAt_tr hr (sc_ok _ (by decide)) ow h1 w1 hv (show Reg.rbx ∈ kgRegs by decide)
      (show Reg.rbx ∈ kgRegs by decide)) (block_nomem_tr fun i hi _ => ?_))
      fun _ _ _ _ p₁ p₂ pub h₁ h₂ => kc_two hF p₁ p₂ pub h₁.k1.kc h₂.k1.kc
    simp only [List.mem_singleton] at hi; subst hi; rfl

/-! ## The pieces -/

theorem expS8_piece {P : Prims} (hP : PrimsOk P) {p : Params} (hF : PFacts p) {e : Nat} (he : e ≤ p.k * p.ℓ) {g : Nat} (hg : 8 * g < p.ℓ + p.k) :
    Piece p (KSamp p · e (8 * g)) (KSamp p · e (8 * g + min 8 (p.ℓ + p.k - 8 * g))) (expS8 P p g) := by
  obtain ⟨v, hv⟩ := hP.streams
  refine (startS_piece hv hF he hg).seq (Piece.mono (Piece.seqR (I := fun r σ s => KSt v p e σ g r s) _ _ fun r h₁ h₂ => ?_)
    (fun _ _ _ h => h) fun _ _ _ h => h.ks)
  obtain ⟨j, rfl⟩ : ∃ j, r = 8 * g + j := ⟨r - 8 * g, by omega_using [h₁]⟩
  exact ⟨fun _ _ hp h => expS_ok hP hF he hp (by omega_using [h₂]) (by omega_using [h₂]) h,
    expS_tr hP hF (by omega_using [h₂]) (by omega_using [h₂])⟩

theorem KSamp.zero {p : Params} {σ s : State} (h : K1 p σ s) (h15 : s.gpr .r15 = 1) : KSamp p σ 0 0 s :=
  ⟨h, fun _ => Vector.replicate 256 0, fun _ => Vector.replicate 256 0, fun _ h => absurd h (Nat.not_lt_zero _),
    fun _ h => absurd h (Nat.not_lt_zero _),
    .inl ⟨h15, ⟨0, 0, 0, 0⟩, fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _)⟩⟩

/-- The entries of `s₁ ‖ s₂`. -/
theorem sampS_piece {P : Prims} (hP : PrimsOk P) {p : Params} (hF : PFacts p) {e : Nat} (he : e ≤ p.k * p.ℓ) :
    Piece p (fun σ s => KSamp p σ e 0 s) (fun σ s => KSamp p σ e (p.ℓ + p.k) s)
      (seqR (expS8 P p ·) 0 ((p.ℓ + p.k + 7) / 8)) := by
  refine Piece.mono (Piece.seqR (I := fun g σ s => KSamp p σ e (min (8 * g) (p.ℓ + p.k)) s) ((p.ℓ + p.k + 7) / 8) 0
    fun g _ hg => Piece.mono (expS8_piece hP hF he (g := g) (by omega_using [hg])) (fun _ _ _ h => ?_) fun _ _ _ h => ?_)
    (fun _ _ _ h => ?_) fun σ s _ h => ?_
  · rwa [show min (8 * g) (p.ℓ + p.k) = 8 * g by omega_using [hg]] at h
  · rwa [show 8 * g + min 8 (p.ℓ + p.k - 8 * g) = min (8 * (g + 1)) (p.ℓ + p.k) by omega_using [hg]] at h
  · rwa [show min (8 * 0) (p.ℓ + p.k) = 0 by omega_using []]
  · rwa [show min (8 * (0 + (p.ℓ + p.k + 7) / 8)) (p.ℓ + p.k) = p.ℓ + p.k by omega_using []] at h

end VG.Proof.MlDsa.X86_64.KeyGen
