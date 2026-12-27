module

public import VerifiedGarbage.Proof.MlDsa.X86_64.KeyGen.Samp
import VerifiedGarbage.Proof.Framework.X86_64.TaintErase
import VerifiedGarbage.Proof.MlDsa.X86_64.KeyGen.Mask
import VerifiedGarbage.Proof.MlDsa.DecideAt
import VerifiedGarbage.Proof.MlDsa.X86_64.KeyGen.Call
import VerifiedGarbage.Proof.MlKem.X86_64.FragC
import VerifiedGarbage.Proof.MlKem.X86_64.SampleLoop

/-!
# ML-DSA key generation on x86-64: the seeds of eight entries of `Â`

Before the entries of `Â` are sampled (`RestRow.lean`), the indices of entries
`e, …, e + 7` are set in the eight seeds at `oSA8` (`slot_piece`), whatever
invariant holds that these writes keep (`SeedInv`).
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

/-- What setting the seeds needs of an invariant `I`: `ρ` in each, and that writes to their indices keep it. -/
structure SeedInv (p : Params) (I : State → State → Prop) : Prop where
  kc : ∀ {σ s}, I σ s → KC p σ s
  sa : ∀ {σ s}, I σ s → ∀ k < 8, bytesAt s.mem (pa s (sc (oSA8 + 34 * k))) 32 = rhoOf p σ
  keep : ∀ {σ s s'}, (kgK p).pre σ → I σ s → ∀ j < 8,
    PPost s s' [(sc (oSA8 + 34 * j + 32), 1), (sc (oSA8 + 34 * j + 32 + 1), 1)] → MX s' = MX s → I σ s'

/-- `I`, with the seeds of entries `e, …, e + j - 1` at `oSA8`. -/
structure GS (I : State → State → Prop) (p : Params) (σ : State) (e j : Nat) (s : State) : Prop where
  ks : I σ s
  done : ∀ k < j, bytesAt s.mem (pa s (sc (oSA8 + 34 * k))) 34 = seedA (rhoOf p σ) ((e + k) / p.ℓ) ((e + k) % p.ℓ)

theorem slot_ok {p : Params} (hF : PFacts p) {I : State → State → Prop} (hI : SeedInv p I) {σ : State} (hp : (kgK p).pre σ)
    {e j : Nat} (he : e + 8 ≤ p.k * p.ℓ) (hj : j < 8) {s : State} (h : GS I p σ e j s) :
    WP isa (.block (setSR p e j)) s (GS I p σ e (j + 1)) := by
  have hkl := hF.kl; have hl := hF.l; have hk := hF.k
  have L := (hI.kc h.ks).lay hF hp
  have hq : (e + j) / p.ℓ < 256 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega_using [he, hj, hkl])
  have hr : (e + j) % p.ℓ < 256 := Nat.lt_of_lt_of_le (Nat.mod_lt _ (by omega_using [hl])) (by omega_using [hl])
  unfold setSR
  refine WP.mono (setTwo_ok L (o := oSA8 + 34 * j + 32) hr hq (by layd) (by layd) (by layd))
    fun s' ⟨hP, hx, hb⟩ => ⟨hI.keep hp h.ks j hj hP hx, fun k hk => ?_⟩
  rcases (by omega_using [hk] : k < j ∨ k = j) with hk' | rfl
  · rw [L.keepBytes hP.b (by layd)]; exact h.done k hk'
  · rw [show 34 = 32 + 2 from rfl, Proof.MlKem.bytesAt_add, L.keepBytes hP.b (by layd), hI.sa h.ks k hj,
      show pa s' (sc (oSA8 + 34 * k)) + BitVec.ofNat 64 32 = pa s' (sc (oSA8 + 34 * k + 32)) from off_add _ _ _,
      hP.pa rbx_cs, hb, seedA_eq]

theorem slot_piece {p : Params} (hF : PFacts p) {I : State → State → Prop} (hI : SeedInv p I) {e j : Nat}
    (he : e + 8 ≤ p.k * p.ℓ) (hj : j < 8) : Piece p (GS I p · e j) (GS I p · e (j + 1)) (.block (setSR p e j)) :=
  ⟨fun _ _ hp h => slot_ok hF hI hp he hj h,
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
      fun _ _ _ _ p₁ p₂ pub h₁ h₂ => kc_two hF p₁ p₂ pub (hI.kc h₁.ks) (hI.kc h₂.ks)⟩

theorem seed_eq {I : State → State → Prop} {p : Params} {σ : State} {e : Nat} {s : State} (h : GS I p σ e 8 s) {k : Nat} (hk : k < 8) :
    seed4 s.mem (pa s (sc oSA8)) k = seedA (rhoOf p σ) ((e + k) / p.ℓ) ((e + k) % p.ℓ) := by
  unfold seed4
  rw [show pa s (sc oSA8) + BitVec.ofNat 64 (34 * k) = pa s (sc (oSA8 + 34 * k)) from off_add _ _ _]
  exact h.done k hk

/-- The seeds are those of the entries, from `ρ`. -/
theorem GS.seeds {I : State → State → Prop} {p : Params} {σ σ' : State} {e : Nat} {s s' : State} (h : GS I p σ e 8 s)
    (h' : GS I p σ' e 8 s')
    (hr : rhoOf p σ = rhoOf p σ') : bytesAt s.mem (pa s (sc oSA8)) 272 = bytesAt s'.mem (pa s' (sc oSA8)) 272 :=
  bytes272 fun _ hk => by rw [seed_eq h hk, seed_eq h' hk, hr]

/-! ## Several polynomials -/

theorem coeffAt_poly4 (m : Mem) (a : Addr) (k j : Nat) : coeffAt m (poly4 a k) j = coeffAt m a (256 * k + j) := by
  unfold coeffAt poly4
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 1024 * k + 4 * j = 4 * (256 * k + j) by omega_using []]

theorem pa_poly4 {p : Params} {r e : Nat} (h : p.ℓ * r ≤ e + 1) (s : State) (k : Nat) :
    poly4 (pa s (aP p r e)) k = pa s (aP p r (e + k)) := by
  unfold poly4 aP
  rw [show pa s (sc (oP (p.ℓ + p.k + (e + 1 - p.ℓ * r)))) + BitVec.ofNat 64 (1024 * k) =
      pa s (sc (oP (p.ℓ + p.k + (e + 1 - p.ℓ * r)) + 1024 * k)) from off_add _ _ _,
    show oP (p.ℓ + p.k + (e + 1 - p.ℓ * r)) + 1024 * k = oP (p.ℓ + p.k + (e + k + 1 - p.ℓ * r)) by
      simp only [oP]; omega_using [h]]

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

end VG.Proof.MlDsa.X86_64.KeyGen
