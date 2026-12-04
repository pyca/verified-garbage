module

public import VerifiedGarbage.Proof.MlDsa.X86_64.KeyGen.Samp
import VerifiedGarbage.Proof.Framework.X86_64.TaintErase
import VerifiedGarbage.Proof.MlDsa.X86_64.KeyGen.Mask
import VerifiedGarbage.Proof.MlDsa.DecideAt
import VerifiedGarbage.Proof.MlDsa.X86_64.KeyGen.Call
import VerifiedGarbage.Proof.MlKem.X86_64.FragC
import VerifiedGarbage.Proof.MlKem.X86_64.SampleLoop

/-!
# ML-DSA key generation on x86-64: eight entries of `Â` at a time

`expA8 e` sets the indices of entries `e, …, e + 7` of `Â` in the eight seeds
at `oSA8` (`slot_piece`), samples the eight polynomials with one call of
`vg_mldsa_rej_ntt_poly8`, and masks them with its result (`call_piece`): it
takes `KSamp e` to `KSamp (e + 8)` (`expA8_piece`), and `expAll`, the
groups and then the last eight entries again if there are any left, takes `K1`
to `KSamp (kℓ)` (`sampAll_piece`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86_64.KeyGen

open VG VG.X86_64 VG.Proof.MlKem.X86_64
open VG.Impl.MlKem.X86_64 (Ptr sc setB seqR)
open VG.Impl.MlDsa.X86_64.KeyGen
open VG.Spec.MlDsa (Params Poly rejNTTPoly minBounds)
open VG.Proof.MlDsa (coeffAt polyAt Reduced PolyIs poly4 seed4)
open VG.Proof.MlDsa.KeyGen (seedA)
open VG.Spec.Sha3 (bytesAt)

/-! ## The seeds -/

/-- After the first `e` entries of `Â`, with the seeds of entries `e, …, e + j - 1` at `oSA8`. -/
structure GS (p : Params) (σ : State) (e j : Nat) (s : State) : Prop where
  ks : KSamp p σ e 0 s
  done : ∀ k < j, bytesAt s.mem (pa s (sc (oSA8 + 34 * k))) 34 = seedA (rhoOf p σ) ((e + k) / p.ℓ) ((e + k) % p.ℓ)

theorem slot_ok {p : Params} (hF : PFacts p) {σ : State} (hp : (kgK p).pre σ) {e j : Nat} (he : e + 8 ≤ p.k * p.ℓ)
    (hj : j < 8) {s : State} (h : GS p σ e j s) : WP isa (.block (setSR p e j)) s (GS p σ e (j + 1)) := by
  have hkl := hF.kl; have hl := hF.l; have hk := hF.k
  have L := h.ks.k1.kc.lay hF hp
  have hq : (e + j) / p.ℓ < 256 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega_using [he, hj, hkl])
  have hr : (e + j) % p.ℓ < 256 := Nat.lt_of_lt_of_le (Nat.mod_lt _ (by omega_using [hl])) (by omega_using [hl])
  unfold setSR
  refine WP.mono (setTwo_ok L (o := oSA8 + 34 * j + 32) hr hq (by layd) (by layd) (by layd))
    fun s' ⟨hP, hx, hb⟩ => ⟨h.ks.keep hF hp hP.b hx (by layd) (fun e' he' => by layd)
      (fun _ h => absurd h (Nat.not_lt_zero _)) (hP.cs .r15 (by decide)), fun k hk => ?_⟩
  rcases (by omega_using [hk] : k < j ∨ k = j) with hk' | rfl
  · rw [L.keepBytes hP.b (by layd)]; exact h.done k hk'
  · rw [show 34 = 32 + 2 from rfl, Proof.MlKem.bytesAt_add, L.keepBytes hP.b (by layd), h.ks.k1.sa k hj,
      show pa s' (sc (oSA8 + 34 * k)) + BitVec.ofNat 64 32 = pa s' (sc (oSA8 + 34 * k + 32)) from off_add _ _ _,
      hP.pa rbx_cs, hb, seedA_eq]

theorem slot_piece {p : Params} (hF : PFacts p) {e j : Nat} (he : e + 8 ≤ p.k * p.ℓ) (hj : j < 8) :
    Piece p (GS p · e j) (GS p · e (j + 1)) (.block (setSR p e j)) :=
  ⟨fun _ _ hp h => slot_ok hF hp he hj h,
    rel_of (Q := Two p) (taintRel [.rbx] (fun x y h => two_rbx h) (hc := .block []) (by
      unfold setSR setB
      rcases VG.Proof.MlKem.X86_64.loadImm_cases .rax (BitVec.ofNat 32 ((e + j) % p.ℓ)) with h₁ | ⟨_, h₁⟩ <;>
        rcases VG.Proof.MlKem.X86_64.loadImm_cases .rax (BitVec.ofNat 32 ((e + j) / p.ℓ)) with h₂ | ⟨_, h₂⟩ <;> rw [h₁, h₂]
      all_goals
        refine (congrArg Option.isSome
          (taint_eraseInv.check _ (Taint.ofRegs [.rbx]) (.block []) rfl).1).symm.trans ?_
      · change (taint.check (Taint.ofRegs [.rbx]) (.block [.mov32 .rax (.imm 0), .store8 { base := .rbx, disp := 0 } .rax,
          .mov32 .rax (.imm 0), .store8 { base := .rbx, disp := 0 } .rax]) (.block [])).isSome = true
        decide +kernel
      · change (taint.check (Taint.ofRegs [.rbx]) (.block [.mov32 .rax (.imm 0), .store8 { base := .rbx, disp := 0 } .rax,
          .alu32 .xor .rax (.reg .rax), .store8 { base := .rbx, disp := 0 } .rax]) (.block [])).isSome = true
        decide +kernel
      · change (taint.check (Taint.ofRegs [.rbx]) (.block [.alu32 .xor .rax (.reg .rax), .store8 { base := .rbx, disp := 0 } .rax,
          .mov32 .rax (.imm 0), .store8 { base := .rbx, disp := 0 } .rax]) (.block [])).isSome = true
        decide +kernel
      · change (taint.check (Taint.ofRegs [.rbx]) (.block [.alu32 .xor .rax (.reg .rax), .store8 { base := .rbx, disp := 0 } .rax,
          .alu32 .xor .rax (.reg .rax), .store8 { base := .rbx, disp := 0 } .rax]) (.block [])).isSome = true
        decide +kernel))
      fun _ _ _ _ p₁ p₂ pub h₁ h₂ => kc_two hF p₁ p₂ pub h₁.ks.k1.kc h₂.ks.k1.kc⟩

theorem seed_eq {p : Params} {σ : State} {e : Nat} {s : State} (h : GS p σ e 8 s) {k : Nat} (hk : k < 8) :
    seed4 s.mem (pa s (sc oSA8)) k = seedA (rhoOf p σ) ((e + k) / p.ℓ) ((e + k) % p.ℓ) := by
  unfold seed4
  rw [show pa s (sc oSA8) + BitVec.ofNat 64 (34 * k) = pa s (sc (oSA8 + 34 * k)) from off_add _ _ _]
  exact h.done k hk

/-- The seeds are those of the entries, from `ρ`. -/
theorem GS.seeds {p : Params} {σ σ' : State} {e : Nat} {s s' : State} (h : GS p σ e 8 s) (h' : GS p σ' e 8 s')
    (hr : rhoOf p σ = rhoOf p σ') : bytesAt s.mem (pa s (sc oSA8)) 272 = bytesAt s'.mem (pa s' (sc oSA8)) 272 :=
  bytes272 fun _ hk => by rw [seed_eq h hk, seed_eq h' hk, hr]

/-! ## The eight polynomials -/

theorem coeffAt_poly4 (m : Mem) (a : Addr) (k j : Nat) : coeffAt m (poly4 a k) j = coeffAt m a (256 * k + j) := by
  unfold coeffAt poly4
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 1024 * k + 4 * j = 4 * (256 * k + j) by omega_using []]

theorem pa_poly4 (s : State) (e k : Nat) : poly4 (pa s (aP e)) k = pa s (aP (e + k)) := by
  unfold poly4
  rw [show pa s (aP e) + BitVec.ofNat 64 (1024 * k) = pa s (sc (oP e + 1024 * k)) from off_add _ _ _,
    show oP e + 1024 * k = oP (e + k) by simp only [oP]; omega_using []]

/-- One bound for several polynomials. -/
theorem bounds {ρ : Nat → List Byte} {x : Nat → Poly} : ∀ n : Nat, (∀ k < n, ∃ b : Spec.MlDsa.Bounds,
    rejNTTPoly b.rejNTT (ρ k) = some (x k)) → ∃ N : Nat, ∀ k < n, rejNTTPoly N (ρ k) = some (x k)
  | 0, _ => ⟨0, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | n + 1, h => by
    obtain ⟨N, hN⟩ := bounds n fun k hk => h k (Nat.lt_succ_of_lt hk)
    obtain ⟨b, hb⟩ := h n (Nat.lt_succ_self n)
    refine ⟨max N b.rejNTT, fun k hk => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
    · exact Proof.MlDsa.KeyGen.rejNTTPoly_mono (Nat.le_max_left _ _) (hN k hk)
    · exact Proof.MlDsa.KeyGen.rejNTTPoly_mono (Nat.le_max_right _ _) hb

theorem call_ok {P : Prims} (hP : PrimsOk P) {p : Params} (hF : PFacts p) {σ : State} (hp : (kgK p).pre σ)
    {e : Nat} (hg : e + 8 ≤ p.k * p.ℓ) {s : State} (h : GS p σ e 8 s) :
    WP isa (.seq (rej8At P.rej8 P.sfx (aP e) (sc (oR8 p))) (maskPub (aP e) 2048)) s
      (KSamp p σ (e + 8) 0) := by
  have hkl := hF.kl; have hl := hF.l; have hk := hF.k
  have S := h.ks.k1.kc.site hF hp
  have L := S.lay
  refine WP.seq (WP.mono (rej8At_ok (a := aP e) (w := sc (oR8 p)) (sc_ok _ (by simp only [oP]; omega_using [hg, hkl]))
    (sc_ok _ (by simp only [oR8, oP]; omega_using [hkl, hl, hk])) (by layd) (by layd) (by layd) (by layd) (by layd) hP.rej8 S)
    fun s₂ ⟨hP₂, hx₂, hred, hout⟩ => ?_)
  have hP₂' : PPostB s s₂ [(aP e, 8192), (sc (oR8 p), 9216)] := hP₂.b
  have L₂ := L.post hP₂' (kgB_bases p)
  have hr01 : (s₂.gpr .rax).setWidth 32 = 0 ∨ (s₂.gpr .rax).setWidth 32 = 1 := by
    rcases hout with ⟨h1, _⟩ | ⟨h0, _⟩
    exacts [.inr h1, .inl h0]
  obtain ⟨A, S', hA, _, hG⟩ := h.ks.ex
  have h15₂ : s₂.gpr .r15 = s.gpr .r15 := hP₂.cs .r15 (by decide)
  refine WP.mono (maskPub_ok L₂ (a := aP e) (N := 2048) (sc_ok _ (by simp only [oP]; omega_using [hg, hkl]))
    (show Reg.rbx ≠ .r15 by decide) rbx_bases (by decide) (by decide)
    (by decide) (by layd) hr01 (by rw [h15₂]; exact good_01 hG)) fun s₃ ⟨hP₃, hx₃, h15, hco⟩ => ?_
  have hP₃' : PPostB s₂ s₃ [(aP e, 4 * 2048)] := hP₃
  have hP₁₃ := PPostB.app hP₂' hP₃' (sc1_bases _ _)
  have e₂ : pa s₂ (aP e) = pa s (aP e) := hP₂'.pa rbx_bases
  rw [e₂] at hco
  have hco8 : ∀ k < 8, ∀ i < 256, coeffAt s₃.mem (poly4 (pa s (aP e)) k) i =
      if (s₂.gpr .rax).setWidth 32 = 1 then coeffAt s₂.mem (poly4 (pa s (aP e)) k) i else 0 :=
    fun k hk i hi => by rw [coeffAt_poly4, coeffAt_poly4]; exact hco _ (by omega_using [hk, hi])
  -- Entry `4g + k` is polynomial `k` from `aP (4g)`.
  have e₃ : ∀ k, pa s₃ (aP (e + k)) = poly4 (pa s (aP e)) k := fun k => by
    rw [pa_poly4]; exact hP₁₃.pa rbx_bases
  rw [h15₂, r15_and (good_01 hG) hr01] at h15
  have ka : k1Chk p [(aP e, 8192)] = true := k1Chk_rbx (by simp only [oP, VG.Impl.MlKem.X86_64.oSS]; omega_using [])
    (by simp only [scrLen, Spec.MlDsa.keyGenScratchWords, oP]; omega_using [hg])
  have kr : k1Chk p [(sc (oR8 p), 9216)] = true := k1Chk_rbx (by simp only [oR8, oP, VG.Impl.MlKem.X86_64.oSS]; omega_using [])
    (by simp only [scrLen, Spec.MlDsa.keyGenScratchWords, oR8, oP]; omega_using [])
  refine ⟨h.ks.k1.step hF hp hP₁₃ (hx₃.trans hx₂) (k1Chk_append (ws₁ := [_, _]) (k1Chk_append (ws₁ := [_]) ka kr) ka),
    fun e' => if e' < e then A e'
    else polyAt s₃.mem (pa s₃ (aP e')), S', fun e' he' => ?_, fun _ h => absurd h (Nat.not_lt_zero _), ?_⟩
  · dsimp only
    by_cases hlt : e' < e
    · rw [ifp hlt]
      exact polyIs_frame' L hP₁₃ (by layk) (hA e' hlt)
    · rw [ifn hlt]
      refine ⟨?_, rfl⟩
      obtain ⟨k, rfl⟩ : ∃ k, e' = e + k := ⟨e' - e, by omega_using [hlt]⟩
      rw [e₃]
      by_cases h1 : (s₂.gpr .rax).setWidth 32 = 1
      · exact (masked_one h1 (hco8 k (by omega_using [he']))).2 (hred h1 k (by omega_using [he']))
      · exact (masked_zero h1 (hco8 k (by omega_using [he']))).1
  · rw [h15]
    rcases hG with ⟨h1, b, hb, _⟩ | ⟨h0, hn⟩
    · rcases hout with ⟨ho, hb8⟩ | ⟨ho, k, hk, hn⟩
      · obtain ⟨n, hn⟩ := bounds 8 hb8
        refine .inl ⟨by rw [ifp ⟨h1, ho⟩], { b with rejNTT := max b.rejNTT n }, fun e' he' => ?_,
          fun _ h => absurd h (Nat.not_lt_zero _)⟩
        dsimp only
        by_cases hlt : e' < e
        · rw [ifp hlt]
          exact Proof.MlDsa.KeyGen.rejNTTPoly_mono (Nat.le_max_left _ _) (hb e' hlt)
        · rw [ifn hlt]
          obtain ⟨k, rfl⟩ : ∃ k, e' = e + k := ⟨e' - e, by omega_using [hlt]⟩
          have hk : k < 8 := by omega_using [he']
          rw [e₃, (masked_one ho (hco8 k hk)).1, ← seed_eq h hk]
          exact Proof.MlDsa.KeyGen.rejNTTPoly_mono (Nat.le_max_right _ _) (hn k hk)
      · rw [ifn (fun h => by rw [h.2] at ho; exact absurd ho (by decide))]
        rw [seed_eq h hk] at hn
        have hq : (e + k) / p.ℓ < p.k := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm p.ℓ p.k]; omega_using [hg, hk])
        exact .inr ⟨rfl, Proof.MlDsa.KeyGen.keyGenInternal_none_A hq (Nat.mod_lt _ (by omega_using [hl])) hn⟩
    · rw [ifn (fun h => by rw [h.1] at h0; exact absurd h0 (by decide))]
      exact .inr ⟨rfl, hn⟩

theorem call_piece {P : Prims} (hP : PrimsOk P) {p : Params} (hF : PFacts p) {e : Nat}
    (hg : e + 8 ≤ p.k * p.ℓ) :
    Piece p (GS p · e 8) (KSamp p · (e + 8) 0)
      (.seq (rej8At P.rej8 P.sfx (aP e) (sc (oR8 p))) (maskPub (aP e) 2048)) := by
  have hkl := hF.kl; have hl := hF.l; have hk := hF.k
  refine ⟨fun _ _ hp h => call_ok hP hF hp hg h, rel_of (Q := fun x y => Two p x y ∧
      bytesAt x.mem (pa x (sc oSA8)) 272 = bytesAt y.mem (pa y (sc oSA8)) 272) ?_
    fun _ _ _ _ p₁ p₂ pub h₁ h₂ => ⟨kc_two hF p₁ p₂ pub h₁.ks.k1.kc h₂.ks.k1.kc,
      h₁.seeds h₂ (rho_pub pub)⟩⟩
  have ok := fun x (S : Site p x) => WP.mono (rej8At_ok (a := aP e) (w := sc (oR8 p)) (sfx := P.sfx)
    (sc_ok _ (by simp only [oP]; omega_using [hg, hkl])) (sc_ok _ (by simp only [oR8, oP]; omega_using [hkl, hl, hk])) (by layd) (by layd) (by layd)
    (by layd) (by layd) hP.rej8 S) fun _ h => (⟨_, h.1.b⟩ : ∃ W, PostB x _ W)
  exact RelCT.seq (RelCT.twoAnd (fun _ _ h => h.1) (rej8At_tr (sfx := P.sfx) (sc_ok _ (by simp only [oP]; omega_using [hg, hkl]))
      (sc_ok _ (by simp only [oR8, oP]; omega_using [hkl, hl, hk])) (by layd) (by layd) (by layd) (by layd) (by layd) hP.rej8 hP.rej8Ret
      (show Reg.rbx ∈ kgRegs by decide) (show Reg.rbx ∈ kgRegs by decide))
      fun x y h => ⟨ok x h.1.sx, ok y h.1.sy⟩)
    (maskPub_tr (a := aP e) (N := 2048) (sc_ok _ (by simp only [oP]; omega_using [hg, hkl]))
      (show Reg.rbx ≠ .r15 by decide) (show Reg.rbx ≠ .rax by decide) (by decide)
      fun x y h => ⟨h.1.pa (show Reg.rbx ∈ kgRegs by decide), h.1.rsp, h.2⟩)

/-! ## The pieces -/

theorem expA8_piece {P : Prims} (hP : PrimsOk P) {p : Params} (hF : PFacts p) {e : Nat}
    (hg : e + 8 ≤ p.k * p.ℓ) :
    Piece p (KSamp p · e 0) (KSamp p · (e + 8) 0) (expA8 P p e) := by
  unfold expA8
  exact Piece.mono ((Piece.seqR (I := fun j σ s => GS p σ e j s) 8 0
      fun j _ hj => slot_piece hF hg (by omega_using [hj])).seq (call_piece hP hF hg))
    (fun _ _ _ h => ⟨h, fun _ h => absurd h (Nat.not_lt_zero _)⟩) fun _ _ _ h => h

/-- After more entries of `Â`, also after fewer. -/
theorem KSamp.le {p : Params} {σ : State} {d e : Nat} {s : State} (h : KSamp p σ d 0 s) (he : e ≤ d) :
    KSamp p σ e 0 s := by
  obtain ⟨A, S, hA, hS, hG⟩ := h.ex
  refine ⟨h.k1, A, S, fun e' he' => hA e' (Nat.lt_of_lt_of_le he' he), hS, ?_⟩
  rcases hG with ⟨h1, b, hb, hb'⟩ | h0
  exacts [.inl ⟨h1, b, fun e' he' => hb e' (Nat.lt_of_lt_of_le he' he), hb'⟩, .inr h0]

/-- The entries of `Â`. -/
theorem sampAll_piece {P : Prims} (hP : PrimsOk P) {p : Params} (hF : PFacts p) :
    Piece p (fun σ s => K1 p σ s ∧ s.gpr .r15 = 1) (fun σ s => KSamp p σ (p.k * p.ℓ) 0 s) (expAll P p) := by
  have h8 : 8 ≤ p.k * p.ℓ := by rcases hF.mem with rfl | rfl | rfl <;> decide
  unfold expAll
  refine Piece.seq (J := fun σ s => KSamp p σ (8 * (p.k * p.ℓ / 8)) 0 s) ?_ ?_
  · refine Piece.mono (Piece.seqR (I := fun g σ s => KSamp p σ (8 * g) 0 s) (p.k * p.ℓ / 8) 0
      fun g _ hg => Piece.mono (expA8_piece hP hF (e := 8 * g) (by omega_using [hg])) (fun _ _ _ h => h) fun _ _ _ h => ?_)
      (fun σ s _ h => KSamp.zero h.1 h.2) fun σ s _ h => ?_
    · rw [show 8 * (g + 1) = 8 * g + 8 by omega_using []]; exact h
    · simpa using h
  · generalize hn : (p.k * p.ℓ % 8 + 7) / 8 = n
    refine Piece.mono (Piece.seqR (I := fun k σ s => KSamp p σ (p.k * p.ℓ - 8 * n + 8 * k) 0 s) n 0 fun k _ hk' => ?_)
      (fun _ _ _ h => h.le (by omega_using [hn, h8])) fun σ s _ h => ?_
    · refine Piece.mono (expA8_piece hP hF (e := p.k * p.ℓ - 8) (by omega_using [h8])) (fun _ _ _ h => ?_) fun _ _ _ h => ?_
      · rwa [show p.k * p.ℓ - 8 * n + 8 * k = p.k * p.ℓ - 8 by omega_using [hn, hk']] at h
      · rwa [show p.k * p.ℓ - 8 * n + 8 * (k + 1) = p.k * p.ℓ - 8 + 8 by omega_using [hn, hk']]
    · rwa [show p.k * p.ℓ - 8 * n + 8 * (0 + n) = p.k * p.ℓ by omega_using [hn, h8]] at h

end VG.Proof.MlDsa.X86_64.KeyGen
