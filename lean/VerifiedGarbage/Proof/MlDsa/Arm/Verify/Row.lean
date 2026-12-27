module

public import VerifiedGarbage.Proof.MlDsa.Arm.Verify.Compute
import VerifiedGarbage.Proof.MlDsa.Arm.Verify.Control
import VerifiedGarbage.Proof.MlDsa.Arm.KeyGen.Piece
import VerifiedGarbage.Proof.MlDsa.Verify.Norm
import VerifiedGarbage.Proof.MlDsa.PreparedKey.Values
import VerifiedGarbage.Proof.MlDsa.MatrixKey
import VerifiedGarbage.Proof.MlDsa.RowsContract
import VerifiedGarbage.Proof.MlKem.Arm.Loops
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.Framework.NativeTaintCore
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Arm.Inline
import VerifiedGarbage.Proof.Framework.Arm.RegUpd
meta import VerifiedGarbage.Proof.Framework.NativeTaintCore
meta import VerifiedGarbage.Proof.MlDsa.Arm.Verify.Compute
meta import VerifiedGarbage.Proof.Framework.Arm.NativeHintData
meta import VerifiedGarbage.Proof.MlKem.Arm.Loops

/-!
# ML-DSA verification on 32-bit ARM: the rows of `w′₁`

Row `r`: `t̂₁[r]` and `Â[r]`, where they are in the key or computed in the
working space (`aRow_piece`); the sum of the products `Â[r, s] ẑ[s]` in `W`
(polynomial 18), `ĉ t̂₁[r]` (polynomial 17) subtracted from the sum, `NTT⁻¹`
of it, `w′₁[r]` (polynomial 16) by `UseHint`, and its `SimpleBitPack` to `B` (`row_piece`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.Arm.Verify

open VG VG.Arm VG.Arm.RegUpd VG.Proof.MlKem.Arm
open VG.Proof.MlDsa.Arm.KeyGen (Site OkW ix tri lpa PtrIn Piece Two Rel2 rel_of relInv Callee ip_ok ip_tr
  mul_ok mul_tr mulAdd_ok mulAdd_tr sub_ok sub_tr MulOk AccOk T1Ok t1_ok t1_tr UhOk uh_ok uh_tr SbpOk sbp_ok sbp_tr
  polyIs_keepW polyAt_keepW reduced_keepW bytes_keepW keepD inB_bounds)
open VG.Impl.MlDsa.Arm.Verify
open VG.Impl.MlDsa (KeyForm verifyWords)
open VG.Proof.MlDsa.Arm.KeyGen (disjW setReg_setReg)
open VG.Impl.MlDsa.Arm.KeyGen (seqR Ptr)
open VG.Impl.MlKem.Arm (ptrTo)
open VG.Spec.MlDsa (Params toRq ntt nttInv multiplyNTT sub simpleBitPack useHint ofInt simpleBitUnpack t1Max d n q)
open VG.Proof.MlDsa (HintIs PolyIs NatPolyIs polyAt natPolyAt coeffAt Reduced)
open VG.Proof.MlDsa.Verify (vZ zHat w1Row wRow dotAcc t1Hat vT1)
open VG.Proof.MlDsa.KeyGen (ifp ifn)
open VG.Spec.Sha3 (bytesAt)

variable {kf : KeyForm}

/-! ## Runs that may access less memory -/

/-- A part that runs where only `rd` and `wr` may be accessed runs the same where more may be. -/
theorem wp_narrow {c : Prog isa} {s : State} {rd wr : List Region} {Q : State → Prop}
    (h : WP isa c (s.withRegions rd wr) Q) (hc : Covers (rd ++ wr) (s.rd ++ s.wr)) (hw : Covers wr s.wr) :
    WP isa c s fun s' => Q (s'.withRegions rd wr) ∧ s'.rd = s.rd ∧ s'.wr = s.wr := by
  obtain ⟨t, u, e, q⟩ := h
  have e' := VG.Arm.Exec.widen e (rd := s.rd) (wr := s.wr) hc hw
  rw [State.withRegions_withRegions, State.withRegions_self] at e'
  obtain ⟨h1, h2, -⟩ := VG.Arm.Exec.rdwr e
  refine ⟨t, _, e', ?_, rfl, rfl⟩
  rw [State.withRegions_withRegions]
  have : u.withRegions rd wr = u := by
    rw [show rd = u.rd from h1.symm, show wr = u.wr from h2.symm, State.withRegions_self]
  rwa [this]

theorem rel_pre {φ : Prop} {c : Prog isa} {P Q : State → State → Prop} (h : φ → RelCT isa P c Q) :
    RelCT isa (fun x y => φ ∧ P x y) c Q := fun _ _ _ _ _ _ ⟨hφ, p⟩ => h hφ _ _ _ _ _ _ p

/-- Two runs that leak the same where only some regions may be accessed, leak the same where more may be. -/
theorem tr_narrow {c : Prog isa} {P Q : State → State → Prop} (h : RelCT isa Q c fun _ _ => True)
    (hP : ∀ x y, P x y → ∃ rd wr rd' wr', (Covers (rd ++ wr) (x.rd ++ x.wr) ∧ Covers wr x.wr) ∧
      (Covers (rd' ++ wr') (y.rd ++ y.wr) ∧ Covers wr' y.wr) ∧ Q (x.withRegions rd wr) (y.withRegions rd' wr') ∧
      WP isa c (x.withRegions rd wr) (fun _ => True) ∧ WP isa c (y.withRegions rd' wr') fun _ => True) :
    RelCT isa P c fun _ _ => True := by
  intro x y t₁ t₂ x' y' p e₁ e₂
  obtain ⟨rd, wr, rd', wr', ⟨c₁, w₁⟩, ⟨c₂, w₂⟩, q, ⟨_, _, f₁, -⟩, ⟨_, _, f₂, -⟩⟩ := hP x y p
  obtain ⟨ht, -⟩ := h _ _ _ _ _ _ q f₁ f₂
  have g₁ := VG.Arm.Exec.widen f₁ (rd := x.rd) (wr := x.wr) c₁ w₁
  have g₂ := VG.Arm.Exec.widen f₂ (rd := y.rd) (wr := y.wr) c₂ w₂
  rw [State.withRegions_withRegions, State.withRegions_self] at g₁ g₂
  exact ⟨by rw [(Exec.det e₁ g₁).1, (Exec.det e₂ g₂).1, ht], trivial⟩

/-! ## The row in use

Row `r` of `t̂₁` and `Â` is where `r4` points while the row is used: in the
key, or in `scratch`, after all that the rest of the row writes. In both
cases it is a buffer of its own (`rlay`) beside the first `oP 19` bytes of
`scratch`, so the products are proven once. -/

section
variable (p : Params) (σ : State) (r : Nat)

/-- The length of a row. -/
abbrev rLen : Nat := 1024 * (p.ℓ + 1)

/-- Where row `r` is. -/
def rX : BitVec 32 :=
  if stackArg σ 0 = 0 then vScr σ + BitVec.ofNat 32 (oP 19)
  else stackArg σ 0 + BitVec.ofNat 32 (1024 * ((p.ℓ + 1) * r))

/-- The part of `scratch` below a sampled row, the stack, the row, `mu` and `sig`. -/
def rlay (STK : Nat) : Lay :=
  ⟨fun i => [vScr σ, σ.sp - BitVec.ofNat 32 STK, rX p σ r, vMu σ, vSg σ].getD i 0,
    [oP 19, STK, rLen p, 64, p.sigLen]⟩

theorem rlay_sizes (STK : Nat) : (rlay p σ r STK).sizes = [oP 19, STK, rLen p, 64, p.sigLen] := rfl

/-- What a row's products read, but for `scratch`. -/
abbrev rRd : List Region := [regA (rX p σ r) (rLen p), regA (vMu σ) 64, regA (vSg σ) p.sigLen]

/-- What they write. -/
abbrev rWr : List Region := [regA (vScr σ) (oP 19)]

/-- `s`, where only the buffers of `rlay` may be accessed. -/
abbrev rview (s : State) : State := s.withRegions (rRd p σ r) (rWr σ)

/-- `s` with `pk` in `r4` again. -/
abbrev back (s : State) : State := s.setReg .r4 (vPk σ)

end

theorem rlay_pub {p : Params} {STK r : Nat} {σ₁ σ₂ : State} (h : vPub p σ₁ σ₂) :
    rlay p σ₁ r STK = rlay p σ₂ r STK := by
  obtain ⟨e0, -, e2, e3, e4, -, -, -, e5⟩ := h
  simp only [rlay, rX, e5]
  simp only [vMu, vSg, vScr] at *
  rw [e0, e2, e3, e4]

section
variable {p : Params} (hF : VFacts p kf) {STK : Nat} {σ : State} (hp : VPre p kf STK σ) {r : Nat} (hr : r < p.k)
include hF hp hr

omit hF hp in
theorem row_le : 1024 * ((p.ℓ + 1) * r) + rLen p ≤ rowB p := by
  have h : (p.ℓ + 1) * (r + 1) ≤ (p.ℓ + 1) * p.k := Nat.mul_le_mul_left _ hr
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm (p.ℓ + 1) p.k] at h
  unfold rowB rLen
  omega_using [h]

/-- A row is within the rows of the key, or in `scratch` from `oP 19`. -/
theorem rX_sub : (rX p σ r).toNat + rLen p ≤ 2 ^ 32 ∧
    ((∃ o, oP 19 ≤ o ∧ o + rLen p ≤ scrLen p kf ∧ State.addr (rX p σ r) = State.addr (vScr σ) + BitVec.ofNat 64 o) ∨
    ∃ o, o + rLen p ≤ rowB p ∧ stackArg σ 0 ≠ 0 ∧
      State.addr (rX p σ r) = State.addr (stackArg σ 0) + BitVec.ofNat 64 o) := by
  have hl : 0 < rLen p := by unfold rLen; omega_using []
  by_cases h0 : stackArg σ 0 = 0
  · have h1 := hF.scrE (hp.enc h0); have h2 := hp.f_c
    have h3 : oP 19 + rLen p ≤ scrLen p kf := by simp only [oP, rLen]; omega_using [h1]
    have ex : rX p σ r = vScr σ + BitVec.ofNat 32 (oP 19) := ifp h0 _ _
    refine ⟨?_, .inl ⟨oP 19, Nat.le_refl _, h3, ?_⟩⟩
    · rw [ex, BitVec.toNat_add, BitVec.toNat_ofNat]
      have h4 : oP 19 = 27648 := rfl
      rw [h4] at h3 ⊢; omega_using [h2, h3]
    · rw [ex]; exact addr_add (by omega_using [h2, h3, hl])
  · obtain ⟨-, -, cf, -⟩ := hp.cache h0
    have h3 := row_le (p := p) hr
    have ex : rX p σ r = stackArg σ 0 + BitVec.ofNat 32 (1024 * ((p.ℓ + 1) * r)) := ifn h0 _ _
    refine ⟨?_, .inr ⟨_, h3, h0, ?_⟩⟩
    · rw [ex, BitVec.toNat_add, BitVec.toNat_ofNat]; omega_using [cf, h3]
    · rw [ex]; exact addr_add (by omega_using [cf, h3, hl])

omit hp hr in
theorem scr_sub : Region.Sub (regA (vScr σ) (oP 19)) (regA (vScr σ) (scrLen p kf)) := by
  have := hF.scr.1
  have h := Offset.sub_base (State.addr (vScr σ)) (d := 0) (n := oP 19) (k := scrLen p kf)
    (by simp only [oP]; omega_using [this])
  rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h

theorem rX_scr : (regA (vScr σ) (oP 19)).Disjoint (regA (rX p σ r) (rLen p)) := by
  obtain ⟨-, ⟨o, h19, ho, e⟩ | ⟨o, ho, h0, e⟩⟩ := rX_sub hF hp hr <;> simp only [regA, e]
  · exact (Offset.disjoint_base _ h19 (by have := hF.scr.2; omega_using [this, ho])).symm
  · exact ((hp.cache h0).1.symm.sub_left (scr_sub hF)).sub_right (Offset.sub_base _ ho)

theorem rX_stk : (below σ STK).Disjoint (regA (rX p σ r) (rLen p)) := by
  obtain ⟨-, ⟨o, h19, ho, e⟩ | ⟨o, ho, h0, e⟩⟩ := rX_sub hF hp hr <;> simp only [regA, e]
  · exact hp.b_c.sub_right (Offset.sub_base _ ho)
  · exact (hp.cache h0).2.1.sub_right (Offset.sub_base _ ho)

theorem rcov {s : State} (hrd : s.rd = σ.rd) (hwr : s.wr = σ.wr) :
    Covers (rRd p σ r ++ rWr σ) (s.rd ++ s.wr) ∧ Covers (rWr σ) s.wr := by
  have h19 : oP 19 ≤ scrLen p kf := by have := hF.scr.1; simp only [oP]; omega_using [this]
  have hw : Covers (rWr σ) s.wr := by
    rw [hwr, hp.wr]
    exact Covers.of_sub fun x hx => by
      rw [List.mem_singleton] at hx; subst hx
      exact ⟨_, List.mem_singleton_self _, 0, by simp, by simpa using h19⟩
  refine ⟨Covers.append_left ?_ hw.right, hw⟩
  rw [hrd, hwr, hp.rd, hp.wr]
  refine Covers.of_sub fun x hx => ?_
  simp only [rRd, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · obtain ⟨-, ⟨o, h19, ho, e⟩ | ⟨o, ho, h0, e⟩⟩ := rX_sub hF hp hr
    · exact ⟨regA (vScr σ) (scrLen p kf), by simp, o, e, ho⟩
    · exact ⟨cacheRV p σ, List.mem_append_left _ (List.mem_append_right _ (by
        rw [cacheRdV, ifn h0]; exact List.mem_singleton_self _)), o, e, ho⟩
  · exact ⟨regA (vMu σ) 64, by simp, 0, by simp, by simp⟩
  · exact ⟨regA (vSg σ) p.sigLen, by simp, 0, by simp, by simp⟩

theorem rlay_ok : OkW (rlay p σ r STK) vWb := by
  have es : (⟨State.addr (σ.sp - BitVec.ofNat 32 STK), STK⟩ : Region) = below σ STK := by rw [addr_sub hp.stk]
  have hs := scr_sub hF (σ := σ)
  have h19 : oP 19 ≤ scrLen p kf := by have := hF.scr.1; simp only [oP]; omega_using [this]
  refine ⟨fun i hi => ?_, fun i hi j hj hij hw => ?_⟩
  · simp only [rlay, List.length_cons, List.length_nil] at hi
    rcases (by omega_using [hi] : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl
    · show (vScr σ).toNat + oP 19 ≤ 2 ^ 32
      have := hp.f_c; omega_using [this, h19]
    · show (σ.sp - BitVec.ofNat 32 STK).toNat + STK ≤ 2 ^ 32
      have := hp.stk; have := σ.sp.isLt; bv_omega
    · exact (rX_sub hF hp hr).1
    · exact hp.f_m
    · exact hp.f_s
  · simp only [rlay, List.length_cons, List.length_nil] at hi hj
    simp only [vWb, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases (by omega_using [hi] : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl <;>
    rcases (by omega_using [hj] : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with rfl | rfl | rfl | rfl | rfl <;>
    simp only [rlay, Lay.size, List.getD_cons_zero, List.getD_cons_succ] <;>
    first | omega | skip
    · rw [es]; exact (hp.b_c.sub_right hs).symm
    · exact rX_scr hF hp hr
    · exact (hp.d_mc.sub_right hs).symm
    · exact (hp.d_sc.sub_right hs).symm
    · rw [es]; exact hp.b_c.sub_right hs
    · rw [es]; exact rX_stk hF hp hr
    · rw [es]; exact hp.b_m
    · rw [es]; exact hp.b_s
    · exact (rX_scr hF hp hr).symm
    · rw [es]; exact (rX_stk hF hp hr).symm
    · exact hp.d_mc.sub_right hs
    · rw [es]; exact hp.b_m.symm
    · exact hp.d_sc.sub_right hs
    · rw [es]; exact hp.b_s.symm

end

/-- In row `r`, once `Â[r]` is computed or found in the key: `KC5` but for where `Â[r]` is. -/
structure KR (p : Params) (kf : KeyForm) (STK : Nat) (σ : State) (A' : Nat → Nat → Spec.MlDsa.Poly) (cc : Spec.MlDsa.Poly)
    (h : List (Vector Bool n)) (R : BitVec 32) (r : Nat) (s : State) : Prop
    extends KM p kf STK σ A' cc h p.ℓ true r 0 s where
  r11 : s.gpr .r11 = R
  gd : Gd p σ r p.ℓ A' cc R

/-- `KR`, with row `r` at `r4`. -/
structure RR (p : Params) (kf : KeyForm) (STK : Nat) (σ : State) (A' : Nat → Nat → Spec.MlDsa.Poly) (cc : Spec.MlDsa.Poly)
    (h : List (Vector Bool n)) (R : BitVec 32) (r : Nat) (s : State) : Prop where
  kr : KR p kf STK σ A' cc h R r (back σ s)
  site : Site (rlay p σ r STK) vWb STK (rview p σ r s)
  t : PolyIs s.mem ((rlay p σ r STK).A 2 (1024 * 0)) (t1Hat (pkOf p σ) r)
  a : ∀ j < p.ℓ, PolyIs s.mem ((rlay p σ r STK).A 2 (1024 * (j + 1))) (A' r j)

/-- In row `r`, with `f` holding of the memory. -/
abbrev RowI (p : Params) (kf : KeyForm) (STK : Nat) (r : Nat)
    (f : State → (Nat → Nat → Spec.MlDsa.Poly) → Spec.MlDsa.Poly → List (Vector Bool n) → State → Prop)
    (σ s : State) : Prop :=
  ∃ A' cc h R, KR p kf STK σ A' cc h R r s ∧ f σ A' cc h s

/-- `RowI`, with row `r` at `r4`. -/
abbrev RowR (p : Params) (kf : KeyForm) (STK : Nat) (r : Nat)
    (f : State → (Nat → Nat → Spec.MlDsa.Poly) → Spec.MlDsa.Poly → List (Vector Bool n) → State → Prop)
    (σ s : State) : Prop :=
  ∃ A' cc h R, RR p kf STK σ A' cc h R r s ∧ f σ A' cc h s

/-- The polynomial `j` of the working space is `f`. -/
abbrev PIs (p : Params) (kf : KeyForm) (STK : Nat) (σ : State) (j : Nat) (f : Spec.MlDsa.Poly) (s : State) : Prop :=
  PolyIs s.mem ((vlay p kf STK σ).A 0 (oP j)) f

theorem KM.zR {p : Params} {STK : Nat} {σ : State} {A' cc h nc nr na} {s : State}
    (hk : KM p kf STK σ A' cc h p.ℓ nc nr na s) {j : Nat} (hj : j < p.ℓ) :
    PIs p kf STK σ (8 + j) (zHat p (sgOf p σ) j) s := by
  have := hk.z j hj; rwa [ifp hj] at this

theorem KM.cR {p : Params} {STK : Nat} {σ : State} {A' cc h nr na} {s : State}
    (hk : KM p kf STK σ A' cc h p.ℓ true nr na s) : PIs p kf STK σ 15 (ntt cc) s := by
  have := hk.c; rwa [ifp rfl] at this

theorem KR.keep {p : Params} (hF : VFacts p kf) {STK : Nat} {σ s s' : State} {A' cc h R r}
    (hk : KR p kf STK σ A' cc h R r s) {W : List (Nat × Nat × Nat)} (k : Kept ((vlay p kf STK σ).RL W) s s')
    (hc : K5Chk p kf STK r 0 W) : KR p kf STK σ A' cc h R r s' :=
  ⟨hk.toKM.keep hF k hc, (k.cs .r11 (by decide) (by decide)).trans hk.r11, hk.gd⟩

/-- Writing a register's own value changes nothing. -/
theorem setReg_same (s : State) (r : Reg) : s.setReg r (s.gpr r) = s := by
  show ({ s with gpr := _ } : State) = s
  congr 1
  funext x; split
  · next e => rw [e]
  · rfl

/-- `s` with `r4` set, and set to `pk` again. -/
theorem back_set {σ s : State} (h : s.gpr .r4 = vPk σ) (v : BitVec 32) : back σ (s.setReg .r4 v) = s := by
  rw [back, setReg_setReg, ← h]; exact setReg_same _ _

section
variable {p : Params} (hF : VFacts p kf) {STK : Nat} {r : Nat} (hr : r < p.k)
include hF hr

theorem RR.cov {σ s : State} {A' cc h R} (hp : VPre p kf STK σ) (hk : RR p kf STK σ A' cc h R r s) :
    Covers (rRd p σ r ++ rWr σ) (s.rd ++ s.wr) ∧ Covers (rWr σ) s.wr :=
  rcov hF hp hr hk.kr.vc.rd hk.kr.vc.wr

/-- `r4` set to where row `r` is. -/
theorem RR.enter {σ s : State} {A' cc h R} (hp : VPre p kf STK σ) (hk : KR p kf STK σ A' cc h R r s)
    (ht : PolyIs s.mem ((rlay p σ r STK).A 2 (1024 * 0)) (t1Hat (pkOf p σ) r))
    (ha : ∀ j < p.ℓ, PolyIs s.mem ((rlay p σ r STK).A 2 (1024 * (j + 1))) (A' r j)) :
    RR p kf STK σ A' cc h R r (s.setReg .r4 (rX p σ r)) := by
  have hs := hk.vc.site
  refine ⟨by rw [back_set hs.r4]; exact hk, ?_, ht, ha⟩
  exact ⟨rlay_ok hF hp hr, rfl, by decide, by decide, by simp [Lay.size, rlay, oP], rfl, hs.p1, hs.s8, hs.spk, hs.r7,
    rfl, hs.r5, hs.r6, fun i hi hi1 => by
      simp only [vWb, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl
      · simp [Lay.buf, rlay, Lay.size]
      · exact absurd rfl hi1,
    fun i hi hi1 => by
      rcases (by omega_using [hi, hi1] : i = 0 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl <;>
        simp [Lay.buf, rlay, Lay.size]⟩

omit hr in
/-- A call that writes `W` keeps `RR`. -/
theorem RR.step {σ s s' : State} {A' cc h R} (hk : RR p kf STK σ A' cc h R r s) {W : List (Nat × Nat × Nat)}
    (e : (rlay p σ r STK).RL W = (vlay p kf STK σ).RL W)
    (k : Kept ((rlay p σ r STK).RL W) (rview p σ r s) (rview p σ r s')) (hrd : s'.rd = s.rd) (hwr : s'.wr = s.wr)
    (hc : K5Chk p kf STK r 0 W)
    (hx : ∀ j ≤ p.ℓ, sepAll (rlay p σ r STK).sizes (2, 1024 * j, 1024) W = true)
    (hW : W.all (fun w => w.1 == 0 || w.1 == 1) = true) : RR p kf STK σ A' cc h R r s' := by
  have hL := hk.site.ok
  have hp : ∀ j ≤ p.ℓ, ∀ {f}, PolyIs s.mem ((rlay p σ r STK).A 2 (1024 * j)) f →
      PolyIs s'.mem ((rlay p σ r STK).A 2 (1024 * j)) f := fun j hj f h =>
    Proof.MlDsa.Verify.polyIs_frame k.frame (fun x hx' => by
      obtain ⟨w, hw', rfl⟩ := List.mem_map.mp hx'
      refine disjW hL (List.all_eq_true.mp (hx j hj) w hw') (.inr ?_)
      have := List.all_eq_true.mp hW w hw'
      simp only [Bool.or_eq_true, beq_iff_eq] at this
      simp only [vWb, List.mem_cons, List.not_mem_nil, or_false]; exact this) h
  refine ⟨hk.kr.keep hF ⟨fun x hx hl => ?_, k.sp, hrd, hwr, by rw [← e]; exact k.frame⟩ hc, hk.site.kept k,
    hp 0 (Nat.zero_le _) hk.t, fun j hj => hp (j + 1) hj (hk.a j hj)⟩
  by_cases h10 : x = .r4
  · subst h10; rw [gpr_setReg_self, gpr_setReg_self]
  · rw [gpr_setReg_of_ne _ _ h10, gpr_setReg_of_ne _ _ h10]; exact k.cs x hx hl

omit hF hr in
/-- A piece that runs where only the buffers of `rlay` may be accessed. -/
theorem narrowPiece {I J : State → State → Prop} {c : Prog isa} {Q : State → State → Prop}
    (hcov : ∀ σ s, VPre p kf STK σ → I σ s → Covers (rRd p σ r ++ rWr σ) (s.rd ++ s.wr) ∧ Covers (rWr σ) s.wr)
    (hok : ∀ σ s, VPre p kf STK σ → I σ s → WP isa c (rview p σ r s) fun t =>
      ∀ s', rview p σ r s' = t → s'.rd = s.rd → s'.wr = s.wr → J σ s')
    (htr : RelCT isa Q c fun _ _ => True)
    (hQ : ∀ σ₁ σ₂ x y, VPre p kf STK σ₁ → VPre p kf STK σ₂ → vPub p σ₁ σ₂ → I σ₁ x → I σ₂ y →
      Q (rview p σ₁ r x) (rview p σ₂ r y)) : VPiece p kf STK I J c :=
  ⟨fun σ s hp h => WP.mono (wp_narrow (hok σ s hp h) (hcov σ s hp h).1 (hcov σ s hp h).2)
      fun s' ⟨hj, hrd, hwr⟩ => hj s' rfl hrd hwr,
    tr_narrow htr fun x y ⟨σ₁, σ₂, p₁, p₂, pub, i₁, i₂⟩ => ⟨_, _, _, _, hcov σ₁ x p₁ i₁, hcov σ₂ y p₂ i₂,
      hQ σ₁ σ₂ x y p₁ p₂ pub i₁ i₂, WP.mono (hok σ₁ x p₁ i₁) fun _ _ => trivial,
      WP.mono (hok σ₂ y p₂ i₂) fun _ _ => trivial⟩⟩

end

/-- `t₁[r]` unpacked. -/
abbrev t1Raw (pk : List Byte) (r : Nat) : Spec.MlDsa.Poly := (vT1 pk r).map fun c => ofInt (c * 2 ^ d : Nat)

section
variable {P : Prims} {S : Nat} (hP : VPrimsOk P S) {p : Params} (hF : VFacts p kf) {STK : Nat} (hS : S + 8 ≤ STK)
  {r : Nat} (hr : r < p.k)
include hP hF hS hr

/-! ## `Â[r]` and `t̂₁[r]`, sampled -/

/-- `KA`, with row `r` sampled and `f` holding of the memory. -/
abbrev RowA (p : Params) (kf : KeyForm) (STK : Nat) (r : Nat) (f : State → State → Prop) (σ s : State) : Prop :=
  ∃ A' cc h R, KC5 p kf STK σ A' cc h R p.ℓ true r p.ℓ s ∧ f σ s

omit hP hS in
theorem t1_m (he : kf = .encoded) {σ : State} : T1Ok (vlay p kf STK σ) vWb (.r4, 32 + 320 * r) pT := by
  have hk := hF.k; have hl := hF.l
  exact ⟨⟨rfl, by vsep hF⟩, ⟨rfl, by vsep hF⟩, show ix Reg.r7 ∈ vWb by decide, by vsep hF⟩

theorem t1_piece (he : kf = .encoded) :
    VPiece p kf STK (KA p kf STK p.ℓ true r p.ℓ) (RowA p kf STK r fun σ => PIs p kf STK σ 19 (t1Raw (pkOf p σ) r)) (unpackT1At P (.r4, 32 + 320 * r) pT) := by
  have hk := hF.k; have hl := hF.l
  refine ⟨fun σ s _ ⟨A', cc, h, R, hk5⟩ => ?_, ?_⟩
  · unfold unpackT1At
    refine t1_ok hP.unpackT1 hk5.vc.site (by omega_using [hS]) (t1_m hF hr he) fun s' k' hb =>
      ⟨A', cc, h, R, hk5.keep hF k' (by k5chks hF (Nat.le_of_lt hr) (Nat.le_refl _)), ?_⟩
    have e : bytesAt s.mem (lpa (vlay p kf STK σ) (.r4, 32 + 320 * r)) 320 =
        ((pkOf p σ).drop (32 + 320 * r)).take 320 := pk_slice hk5.vc (by rw [hF.pk]; omega_using [hr])
    rw [e] at hb
    exact hb
  · unfold unpackT1At
    exact rel_of (RelCT.exists_ fun σ => t1_tr hP.unpackT1 (by omega_using [hS]) (t1_m hF hr he (σ := σ)) fun x y h => h)
      fun σ₁ _ _ _ _ _ pub ⟨_, _, _, _, h₁⟩ ⟨_, _, _, _, h₂⟩ => ⟨σ₁, vc_twoL pub h₁.vc h₂.vc⟩

omit hP hS hr in
theorem nttT_m (he : kf = .encoded) {σ : State} : PtrIn (vlay p kf STK σ) pT 1024 ∧ PtrIn (vlay p kf STK σ) (sc oSS) 1024 ∧
    sepB (vlay p kf STK σ).sizes (tri pT 1024) (tri (sc oSS) 1024) = true := by
  have hk := hF.k
  exact ⟨⟨rfl, by vsep hF⟩, ⟨rfl, by vsep hF⟩, by vsep hF⟩

theorem nttT_piece (he : kf = .encoded) :
    VPiece p kf STK (RowA p kf STK r fun σ => PIs p kf STK σ 19 (t1Raw (pkOf p σ) r))
      (RowA p kf STK r fun σ => PIs p kf STK σ 19 (t1Hat (pkOf p σ) r)) (nttAt P pT) := by
  have hk := hF.k; have hl := hF.l
  refine ⟨fun σ s _ ⟨A', cc, h, R, hk5, ht⟩ => ?_, ?_⟩
  · obtain ⟨m1, m2, m3⟩ := nttT_m hF he (STK := STK) (σ := σ)
    unfold nttAt
    refine ip_ok (t := ntt) hP.ntt hk5.vc.site (by omega_using [hS]) m1 m2 (show ix Reg.r7 ∈ vWb by decide)
      (show ix Reg.r7 ∈ vWb by decide) m3 ht.1 fun s' k' hb => ⟨A', cc, h, R, hk5.keep hF k' (by k5chks hF (Nat.le_of_lt hr) (Nat.le_refl _)), ?_⟩
    have e : polyAt s.mem (lpa (vlay p kf STK σ) pT) = t1Raw (pkOf p σ) r := ht.2
    rw [e] at hb
    exact hb
  · unfold nttAt
    refine rel_of (Q := fun x y => ∃ σ, Two (vlay p kf STK σ) vWb STK x y ∧
      Reduced x.mem (lpa (vlay p kf STK σ) pT) ∧ Reduced y.mem (lpa (vlay p kf STK σ) pT))
      (RelCT.exists_ fun σ => by
        obtain ⟨m1, m2, m3⟩ := nttT_m hF he (STK := STK) (σ := σ)
        exact ip_tr (t := ntt) hP.ntt (by omega_using [hS]) m1 m2 (show ix Reg.r7 ∈ vWb by decide)
          (show ix Reg.r7 ∈ vWb by decide) m3 fun x y ⟨T, a, b⟩ => ⟨T.1, T.2.1, T.2.2, a, b⟩)
      fun σ₁ _ _ _ _ _ pub ⟨_, _, _, _, h₁, t₁⟩ ⟨_, _, _, _, h₂, t₂⟩ => ?_
    have t₂' : Reduced _ (lpa (vlay p kf STK _) pT) := t₂.1
    rw [← vlay_pub pub] at t₂'
    exact ⟨σ₁, vc_twoL pub h₁.vc h₂.vc, t₁.1, t₂'⟩

/-! ## Row `r`, at `r4` -/

omit hP hF hS hr in
/-- The offsets of polynomials are encodable. -/
theorem enc1024 : ∀ r < 96, encodable (BitVec.ofNat 32 (1024 * r)) = true := by decide

omit hP hF hS hr in
theorem rowB_le (hF : VFacts p kf) : rowB p ≤ 65536 := by
  have := hF.k; have := hF.kl
  unfold rowB
  rw [Nat.mul_add, Nat.mul_one]
  omega

omit hP hF hS hr in
/-- `r4` set to a pointer. -/
theorem set_ok (b : Reg) {o : Nat} (ho : encodable (BitVec.ofNat 32 o) = true) (s : State) :
    WP isa (.block [ptrTo .r4 b o]) s (· = s.setReg .r4 (s.gpr b + BitVec.ofNat 32 o)) := by
  apply WP.of_runBlock
  simp only [ptrTo, runBlock_cons, runStep_some, runBlock_nil, isa, exec, Op2.eval, ho, ↓reduceIte,
    Option.map_some, Option.some.injEq, exists_eq_left']

omit hP hS in
theorem ownSet_piece :
    VPiece p kf STK (fun σ s => RowA p kf STK r (fun σ => PIs p kf STK σ 19 (t1Hat (pkOf p σ) r)) σ s ∧ stackArg σ 0 = 0)
      (RowR p kf STK r fun _ _ _ _ _ => True) (.block [ptrTo .r4 .r7 (oP 19)]) := by
  refine ⟨fun σ s hp ⟨⟨A', cc, h, R, hk5, ht⟩, h0⟩ => ?_, relct_noMem rfl⟩
  refine WP.mono (set_ok .r7 (by decide) s) fun s' e => ?_
  subst e
  have ex : rX p σ r = vScr σ + BitVec.ofNat 32 (oP 19) := ifp h0 _ _
  have e19 : State.addr (vScr σ + BitVec.ofNat 32 (oP 19)) = State.addr (vScr σ) + BitVec.ofNat 64 (oP 19) :=
    addr_add (by have h1 := hp.f_c; have h2 := hF.scrE (hp.enc h0); simp only [oP]; omega_using [h1, h2])
  have ea : ∀ j, (rlay p σ r STK).A 2 (1024 * j) = (vlay p kf STK σ).A 0 (oP (19 + j)) := fun j => by
    show State.addr (rX p σ r) + _ = State.addr (vScr σ) + _
    rw [ex, e19, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact congrArg (fun x => State.addr (vScr σ) + BitVec.ofNat 64 x) (by simp only [oP]; omega_using [])
  have e7 : s.gpr .r7 = vScr σ := hk5.vc.site.r7
  rw [e7, ← ex]
  refine ⟨A', cc, h, R, RR.enter hF hr hp ⟨hk5.toKM.entries (nb := 0) (fun _ _ _ => rfl)
    fun _ _ h => absurd h (Nat.not_lt_zero _), hk5.r11, hk5.gd⟩ (by rw [ea]; exact ht) fun j hj => ?_, trivial⟩
  rw [ea, show 19 + (j + 1) = 20 + j by omega_using []]
  exact hk5.a (hp.enc h0) j hj

omit hP hS in
theorem rowsSet_piece :
    VPiece p kf STK (fun σ s => KX p kf STK p.ℓ true r σ s ∧ stackArg σ 0 ≠ 0) (RowR p kf STK r fun _ _ _ _ _ => True)
      (.block [ptrTo .r4 .r8 (1024 * ((p.ℓ + 1) * r))]) := by
  have hle := row_le (p := p) hr
  have hB := rowB_le hF
  have hrl : rLen p = 1024 * (p.ℓ + 1) := rfl
  refine ⟨fun σ s hp ⟨⟨A', cc, hh, R, h⟩, h0⟩ => ?_, relct_noMem rfl⟩
  refine WP.mono (set_ok .r8 (enc1024 _ (by omega_using [hle, hB, hrl])) s) fun s' e => ?_
  subst e
  obtain ⟨-, -, cf, hrows⟩ := hp.cache h0
  obtain ⟨-, -, -, hb⟩ := h.vc.ck h0
  obtain ⟨A, hA, hM⟩ := VG.Proof.MlDsa.MatrixKey.rows_of hrows
  have ex : rX p σ r = stackArg σ 0 + BitVec.ofNat 32 (1024 * ((p.ℓ + 1) * r)) := ifn h0 _ _
  have ea : State.addr (rX p σ r) = State.addr (stackArg σ 0) + BitVec.ofNat 64 (1024 * ((p.ℓ + 1) * r)) := by
    rw [ex]; exact addr_add (by omega_using [cf, hle, hrl])
  rw [h.vc.r8, ← ex]
  refine ⟨setR A' A r, cc, hh, R,
    RR.enter hF hr hp ⟨h.toKM.entries (nb := 0) (fun r' hr' s' => setR_ne (Nat.ne_of_lt hr'))
      (fun _ _ h => absurd h (Nat.not_lt_zero _)), h.r11, ?_⟩ ?_ fun j hj => ?_, trivial⟩
  · obtain ⟨q, hq, hok, hbad⟩ := h.gd
    refine ⟨q, hq, fun hq' => ⟨fun r' s' hs' hd => ?_, (hok hq').2⟩, fun hq' => (hbad hq').imp_left
      fun ⟨r', s', hs', hd, hn⟩ => ⟨r', s', hs', by omega, hn⟩⟩
    rcases (by omega : r' < r ∨ r' = r) with hd | rfl
    · rw [setR_ne (Nat.ne_of_lt hd)]; exact (hok hq').1 r' s' hs' (.inl hd)
    · rw [setR_eq]
      have := hA r' hr s' hs'
      rw [VG.Proof.MlDsa.MatrixKey.rho_public] at this
      exact ⟨_, this⟩
  · show PolyIs s.mem (State.addr (rX p σ r) + BitVec.ofNat 64 0) _
    rw [ea, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    have := (hM r hr).1
    dsimp only at this
    rw [VG.Proof.MlDsa.MatrixKey.public_poly _ _ hr] at this
    exact VG.Proof.MlDsa.PreparedKey.polyIs_of_copy (Proof.MlDsa.bytes_part hb (by omega_using [hle, hrl])) this
  · rw [setR_eq]
    show PolyIs s.mem (State.addr (rX p σ r) + _) _
    rw [ea, BitVec.add_assoc, ← BitVec.ofNat_add,
      show 1024 * ((p.ℓ + 1) * r) + 1024 * (j + 1) = 1024 * ((p.ℓ + 1) * r + 1 + j) by omega_using []]
    exact VG.Proof.MlDsa.PreparedKey.polyIs_of_copy
      (Proof.MlDsa.bytes_part hb (by omega_using [hle, hrl, hj])) ((hM r hr).2 j hj)

omit hP hF hS hr in
/-- A piece keeps a fact of the entry state. -/
theorem VPiece.fact {I J : State → State → Prop} {φ : State → Prop} {c : Prog isa} (h : VPiece p kf STK I J c) :
    VPiece p kf STK (fun σ s => I σ s ∧ φ σ) (fun σ s => J σ s ∧ φ σ) c :=
  ⟨fun σ s hp i => WP.mono (h.ok σ s hp i.1) fun _ j => ⟨j, i.2⟩,
    RelCT.mono h.tr (fun _ _ ⟨σ₁, σ₂, p₁, p₂, pub, i₁, i₂⟩ => ⟨σ₁, σ₂, p₁, p₂, pub, i₁.1, i₂.1⟩) fun _ _ h => h⟩

omit hP hF hS hr in
theorem cmp8_ok (s : State) :
    WP isa (.block [.cmp .r8 (.imm 0)]) s (· = subFlags s (s.gpr .r8) 0) := by
  have he : encodable 0 = true := by decide
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, isa, exec, Op2.eval, he, ↓reduceIte,
    Option.map_some, Option.some.injEq, exists_eq_left']

omit hP hF hS hr in
theorem eval_cmp8 (s : State) : isa.eval .ne (subFlags s (s.gpr .r8) 0) = some (decide (s.gpr .r8 ≠ 0)) := by
  show some (!(s.gpr .r8 - 0 == 0)) = _
  rw [show s.gpr .r8 - 0 = s.gpr .r8 from by simp]
  by_cases h : s.gpr .r8 = 0
  · simp [h]
  · rw [beq_eq_false_iff_ne.mpr h]; simp only [Bool.not_false, Option.some.injEq]; exact (decide_eq_true h).symm

omit hP hF hS hr in
/-- A branch on `r8` (`cache`), a function of the public data. -/
theorem ifR8_piece {I J : State → State → Prop} {c e : Prog isa}
    (hv : ∀ σ s, VPre p kf STK σ → I σ s → s.gpr .r8 = stackArg σ 0)
    (hI : ∀ σ s (a b : BitVec 32), I σ s → I σ (subFlags s a b))
    (hc : VPiece p kf STK (fun σ s => I σ s ∧ stackArg σ 0 ≠ 0) J c)
    (he : VPiece p kf STK (fun σ s => I σ s ∧ stackArg σ 0 = 0) J e) :
    VPiece p kf STK I J (ifRows c e) := by
  refine ⟨fun σ s hp hs => WP.seq (WP.mono (cmp8_ok s) fun s₁ e₁ => ?_), ?_⟩
  · subst e₁
    have h8 := hv σ s hp hs
    refine WP.ite _ (eval_cmp8 s) (fun hb => hc.ok σ _ hp ⟨hI σ s _ _ hs, ?_⟩) fun hb =>
      he.ok σ _ hp ⟨hI σ s _ _ hs, ?_⟩
    · rw [← h8]; exact of_decide_eq_true hb
    · rw [← h8]; simpa using hb
  · refine RelCT.seq (R := Rel2 (VPre p kf STK) (vPub p) fun σ s => ∃ s₀, I σ s₀ ∧ s = subFlags s₀ (s₀.gpr .r8) 0)
      ?_ (RelCT.ite ?_ ?_ ?_)
    · refine relInv (I' := fun σ s => ∃ s₀, I σ s₀ ∧ s = subFlags s₀ (s₀.gpr .r8) 0)
        (fun σ s _ hs => WP.mono (cmp8_ok s) fun s' e => ⟨s, hs, e⟩) ?_
      exact relct_noMem (by decide)
    · rintro _ _ ⟨σ₁, σ₂, p₁, p₂, pub, ⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩⟩
      rw [eval_cmp8, eval_cmp8, hv _ _ p₁ hx, hv _ _ p₂ hy, pub.2.2.2.2.2.2.2.2]
    · refine RelCT.mono hc.tr (fun _ _ ⟨⟨σ₁, σ₂, p₁, p₂, pub, ⟨x, hx, e₁⟩, ⟨y, hy, e₂⟩⟩, hb⟩ =>
        ⟨σ₁, σ₂, p₁, p₂, pub, ⟨e₁ ▸ hI _ _ _ _ hx, ?_⟩, ⟨e₂ ▸ hI _ _ _ _ hy, ?_⟩⟩) fun _ _ h => h
      · subst e₁; rw [eval_cmp8] at hb
        rw [← hv _ _ p₁ hx]; simpa using hb
      · subst e₁ e₂; rw [eval_cmp8] at hb
        rw [← pub.2.2.2.2.2.2.2.2, ← hv _ _ p₁ hx]; simpa using hb
    · refine RelCT.mono he.tr (fun _ _ ⟨⟨σ₁, σ₂, p₁, p₂, pub, ⟨x, hx, e₁⟩, ⟨y, hy, e₂⟩⟩, hb⟩ =>
        ⟨σ₁, σ₂, p₁, p₂, pub, ⟨e₁ ▸ hI _ _ _ _ hx, ?_⟩, ⟨e₂ ▸ hI _ _ _ _ hy, ?_⟩⟩) fun _ _ h => h
      · subst e₁; rw [eval_cmp8] at hb
        rw [← hv _ _ p₁ hx]; simpa using hb
      · subst e₁ e₂; rw [eval_cmp8] at hb
        rw [← pub.2.2.2.2.2.2.2.2, ← hv _ _ p₁ hx]; simpa using hb

omit hP hF hS hr in
theorem KC5.flags {σ s : State} {A' cc h R nz nc nr na} (hk5 : KC5 p kf STK σ A' cc h R nz nc nr na s) (a b : BitVec 32) :
    KC5 p kf STK σ A' cc h R nz nc nr na (subFlags s a b) :=
  ⟨⟨hk5.vc.congr (fun _ _ => rfl) rfl rfl rfl rfl, hk5.hh, hk5.hint, hk5.rho, hk5.a, hk5.z, hk5.c, hk5.rows⟩,
    hk5.r11, hk5.gd⟩

theorem aRow_piece : VPiece p kf STK (KX p kf STK p.ℓ true r) (RowR p kf STK r fun _ _ _ _ _ => True) (aRow P p r) := by
  unfold aRow
  refine ifR8_piece (fun σ s _ ⟨_, _, _, _, hk5⟩ => hk5.vc.r8)
    (fun σ s a b ⟨A', cc, h, R, hk5⟩ => ⟨A', cc, h, R, hk5.flags a b⟩) (rowsSet_piece hF hr) ?_
  by_cases he : kf = .encoded
  case neg =>
    exact ⟨fun σ s hp h => absurd (hp.enc h.2) he, fun _ _ _ _ _ _ ⟨_, _, hp, _, _, h, _⟩ => absurd (hp.enc h.2) he⟩
  have hA : VPiece p kf STK (KX p kf STK p.ℓ true r) (KA p kf STK p.ℓ true r p.ℓ) (seqR (aOne P r) 0 p.ℓ) :=
    Piece.mono (Piece.seqR (I := fun c => KA p kf STK p.ℓ true r c) p.ℓ 0
      fun c _ hc => aOne_piece hP hF hS he hr (by omega_using [hc])) (fun _ _ _ h => h) fun _ _ _ h => by
        rwa [Nat.zero_add] at h
  exact hA.fact.seq ((t1_piece hP hF hS hr he).fact.seq ((nttT_piece hP hF hS hr he).fact.seq (ownSet_piece hF hr)))

/-! ## `W = Σₛ Â[r, s] ẑ[s]` and `ĉ t̂₁[r]` -/

omit hP hF hS hr in
/-- Offsets up to `oP 19` in `scratch` are the same in both layouts. -/
theorem rA0 {σ : State} (o : Nat) : (rlay p σ r STK).A 0 o = (vlay p kf STK σ).A 0 o := rfl

omit hP hS hF hr in
theorem rtwo {σ₁ σ₂ x y : State} {A₁ A₂ c₁ c₂ h₁ h₂ R₁ R₂} (pub : vPub p σ₁ σ₂)
    (k₁ : RR p kf STK σ₁ A₁ c₁ h₁ R₁ r x) (k₂ : RR p kf STK σ₂ A₂ c₂ h₂ R₂ r y) :
    Two (rlay p σ₁ r STK) vWb STK (rview p σ₁ r x) (rview p σ₂ r y) :=
  ⟨k₁.site, rlay_pub pub ▸ k₂.site, by
    show x.sp = y.sp
    have e₁ : x.sp = σ₁.sp := k₁.kr.vc.sp
    have e₂ : y.sp = σ₂.sp := k₂.kr.vc.sp
    rw [e₁, e₂, pub.1]⟩

omit hP hS hr in
theorem mulW_m {σ : State} {j : Nat} (hj : j < p.ℓ) : MulOk (rlay p σ r STK) vWb pW (pR (j + 1)) (pZ j) := by
  have hk := hF.k; have hl := hF.l
  exact ⟨⟨rfl, rfl⟩, ⟨rfl, by vsep hF [rlay_sizes, rLen]⟩, ⟨rfl, by vsep hF [rlay_sizes, rLen]⟩,
    show ix Reg.r7 ∈ vWb by decide, by vsep hF [rlay_sizes, rLen], by vsep hF [rlay_sizes, rLen]⟩

omit hP hS hr in
theorem mulT_m {σ : State} : MulOk (rlay p σ r STK) vWb pT2 pC (pR 0) := by
  have hk := hF.k; have hl := hF.l
  exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, by vsep hF [rlay_sizes, rLen]⟩, show ix Reg.r7 ∈ vWb by decide,
    rfl, by vsep hF [rlay_sizes, rLen]⟩

theorem mulW_piece :
    VPiece p kf STK (RowR p kf STK r fun _ _ _ _ _ => True)
      (RowR p kf STK r fun σ A' _ _ => PIs p kf STK σ 18 (dotAcc p (sgOf p σ) A' r 1)) (mulAt P pW (pR 1) (pZ 0)) := by
  have hk := hF.k; have hl := hF.l
  refine narrowPiece (r := r) (Q := fun x y => ∃ σ, Two (rlay p σ r STK) vWb STK x y ∧
      (Reduced x.mem (lpa (rlay p σ r STK) (pR 1)) ∧ Reduced x.mem (lpa (rlay p σ r STK) (pZ 0))) ∧
      (Reduced y.mem (lpa (rlay p σ r STK) (pR 1)) ∧ Reduced y.mem (lpa (rlay p σ r STK) (pZ 0))))
    (fun σ s hp ⟨_, _, _, _, k, _⟩ => RR.cov hF hr hp k) (fun σ s _ ⟨A', cc, h, R, hk5, _⟩ => ?_) ?_ ?_
  · have ha := hk5.a 0 (by omega_using [hl])
    have hz := hk5.kr.zR (j := 0) (by omega_using [hl])
    refine mul_ok hP.mul hk5.site (by omega_using [hS]) (mulW_m hF (by omega_using [hl])) ha.1 hz.1 fun t k' hb s' e hrd hwr => ?_
    subst e
    refine ⟨A', cc, h, R, hk5.step hF rfl k' hrd hwr (by k5chks hF (Nat.le_of_lt hr) (Nat.zero_le _))
      (fun j hj => by vsep hF [rlay_sizes, rLen]) rfl, ?_⟩
    show PolyIs s'.mem (lpa (rlay p σ r STK) pW) _
    rw [show dotAcc p (sgOf p σ) A' r 1 = _ from Proof.MlDsa.Verify.add_zero_left _]
    have e1 : polyAt s.mem (lpa (rlay p σ r STK) (pR (0 + 1))) = A' r 0 := ha.2
    have e2 : polyAt s.mem (lpa (rlay p σ r STK) (pZ 0)) = zHat p (sgOf p σ) 0 := hz.2
    simp only [State.withRegions_mem] at hb
    rw [e1, e2] at hb
    exact hb
  · exact RelCT.exists_ fun σ => mul_tr hP.mul (by omega_using [hS]) (mulW_m hF (by omega_using [hl]))
        fun x y ⟨T, ⟨a, b⟩, ⟨c, d⟩⟩ => ⟨T.1, T.2.1, T.2.2, a, b, c, d⟩
  · intro σ₁ σ₂ x y _ _ pub ⟨_, _, _, _, h₁, _⟩ ⟨_, _, _, _, h₂, _⟩
    have a₂ : Reduced y.mem (lpa (rlay p σ₂ r STK) (pR 1)) := (h₂.a 0 (by omega_using [hl])).1
    have z₂ : Reduced y.mem (lpa (rlay p σ₂ r STK) (pZ 0)) := (h₂.kr.zR (j := 0) (by omega_using [hl])).1
    rw [← rlay_pub pub] at a₂ z₂
    exact ⟨σ₁, rtwo pub h₁ h₂,
      ⟨(h₁.a 0 (by omega_using [hl])).1, (h₁.kr.zR (j := 0) (by omega_using [hl])).1⟩, ⟨a₂, z₂⟩⟩

theorem mulAddW_piece {j : Nat} (hj : j < p.ℓ) :
    VPiece p kf STK (RowR p kf STK r fun σ A' _ _ => PIs p kf STK σ 18 (dotAcc p (sgOf p σ) A' r j))
      (RowR p kf STK r fun σ A' _ _ => PIs p kf STK σ 18 (dotAcc p (sgOf p σ) A' r (j + 1)))
      (mulAddAt P pW (pR (j + 1)) (pZ j)) := by
  have hk := hF.k; have hl := hF.l
  refine narrowPiece (r := r) (Q := fun x y => ∃ σ, Two (rlay p σ r STK) vWb STK x y ∧
      (Reduced x.mem (lpa (rlay p σ r STK) pW) ∧ Reduced x.mem (lpa (rlay p σ r STK) (pR (j + 1))) ∧
        Reduced x.mem (lpa (rlay p σ r STK) (pZ j))) ∧
      (Reduced y.mem (lpa (rlay p σ r STK) pW) ∧ Reduced y.mem (lpa (rlay p σ r STK) (pR (j + 1))) ∧
        Reduced y.mem (lpa (rlay p σ r STK) (pZ j))))
    (fun σ s hp ⟨_, _, _, _, k, _⟩ => RR.cov hF hr hp k) (fun σ s _ ⟨A', cc, h, R, hk5, hw⟩ => ?_) ?_ ?_
  · have ha := hk5.a j hj
    have hz := hk5.kr.zR hj
    refine mulAdd_ok hP.mulAdd hk5.site (by omega_using [hS]) (mulW_m hF hj) hw.1 ha.1 hz.1 fun t k' hb s' e hrd hwr => ?_
    subst e
    refine ⟨A', cc, h, R, hk5.step hF rfl k' hrd hwr (by k5chks hF (Nat.le_of_lt hr) (Nat.zero_le _))
      (fun j hj => by vsep hF [rlay_sizes, rLen]) rfl, ?_⟩
    show PolyIs s'.mem (lpa (rlay p σ r STK) pW) _
    have e0 : polyAt s.mem (lpa (rlay p σ r STK) pW) = dotAcc p (sgOf p σ) A' r j := hw.2
    have e1 : polyAt s.mem (lpa (rlay p σ r STK) (pR (j + 1))) = A' r j := ha.2
    have e2 : polyAt s.mem (lpa (rlay p σ r STK) (pZ j)) = zHat p (sgOf p σ) j := hz.2
    simp only [State.withRegions_mem] at hb
    rw [e0, e1, e2] at hb
    exact hb
  · exact RelCT.exists_ fun σ => mulAdd_tr hP.mulAdd (by omega_using [hS]) (mulW_m hF hj)
        fun x y ⟨T, ⟨a, b, c⟩, ⟨d, e, f⟩⟩ => ⟨T.1, T.2.1, T.2.2, a, b, c, d, e, f⟩
  · intro σ₁ σ₂ x y _ _ pub ⟨_, _, _, _, h₁, w₁⟩ ⟨_, _, _, _, h₂, w₂⟩
    have w₂' : Reduced y.mem (lpa (rlay p σ₂ r STK) pW) := w₂.1
    have a₂ : Reduced y.mem (lpa (rlay p σ₂ r STK) (pR (j + 1))) := (h₂.a j hj).1
    have z₂ : Reduced y.mem (lpa (rlay p σ₂ r STK) (pZ j)) := (h₂.kr.zR hj).1
    rw [← rlay_pub pub] at w₂' a₂ z₂
    exact ⟨σ₁, rtwo pub h₁ h₂, ⟨w₁.1, (h₁.a j hj).1, (h₁.kr.zR hj).1⟩, ⟨w₂', a₂, z₂⟩⟩

theorem dot_piece :
    VPiece p kf STK (RowR p kf STK r fun _ _ _ _ _ => True)
      (RowR p kf STK r fun σ A' _ _ => PIs p kf STK σ 18 (dotAcc p (sgOf p σ) A' r p.ℓ)) (dot P p) := by
  have hl := hF.l
  unfold dot
  refine (mulW_piece hP hF hS hr).seq (Piece.mono (Piece.seqR
    (I := fun j => RowR p kf STK r fun σ A' _ _ => PIs p kf STK σ 18 (dotAcc p (sgOf p σ) A' r j)) (p.ℓ - 1) 1
    fun j h1 h2 => mulAddW_piece hP hF hS hr (by omega_using [hl, h2])) (fun _ _ _ h => h) fun _ _ _ h => ?_)
  rwa [show 1 + (p.ℓ - 1) = p.ℓ by omega_using [hl]] at h

/-- After `ĉ t̂₁[r]`. -/
abbrev F4 (p : Params) (kf : KeyForm) (STK r : Nat) (σ : State) (A' : Nat → Nat → Spec.MlDsa.Poly) (cc : Spec.MlDsa.Poly)
    (_h : List (Vector Bool n)) (s : State) : Prop :=
  PIs p kf STK σ 18 (dotAcc p (sgOf p σ) A' r p.ℓ) s ∧ PIs p kf STK σ 17 (multiplyNTT (ntt cc) (t1Hat (pkOf p σ) r)) s

theorem mulT_piece :
    VPiece p kf STK (RowR p kf STK r fun σ A' _ _ => PIs p kf STK σ 18 (dotAcc p (sgOf p σ) A' r p.ℓ))
      (RowR p kf STK r (F4 p kf STK r)) (mulAt P pT2 pC (pR 0)) := by
  have hk := hF.k; have hl := hF.l
  refine narrowPiece (r := r) (Q := fun x y => ∃ σ, Two (rlay p σ r STK) vWb STK x y ∧
      (Reduced x.mem (lpa (rlay p σ r STK) pC) ∧ Reduced x.mem (lpa (rlay p σ r STK) (pR 0))) ∧
      (Reduced y.mem (lpa (rlay p σ r STK) pC) ∧ Reduced y.mem (lpa (rlay p σ r STK) (pR 0))))
    (fun σ s hp ⟨_, _, _, _, k, _⟩ => RR.cov hF hr hp k) (fun σ s _ ⟨A', cc, h, R, hk5, hw⟩ => ?_) ?_ ?_
  · have hc := hk5.kr.cR
    have ht := hk5.t
    refine mul_ok hP.mul hk5.site (by omega_using [hS]) (mulT_m hF) hc.1 ht.1 fun t k' hb s' e hrd hwr => ?_
    subst e
    refine ⟨A', cc, h, R, hk5.step hF rfl k' hrd hwr (by k5chks hF (Nat.le_of_lt hr) (Nat.zero_le _))
      (fun j hj => by vsep hF [rlay_sizes, rLen]) rfl,
      polyIs_keepW (L := rlay p σ r STK) (i := 0) (o := oP 18) hk5.site.ok k'.frame (by vsep hF [rlay_sizes, rLen])
        (by decide) rfl hw, ?_⟩
    have e1 : polyAt s.mem (lpa (rlay p σ r STK) pC) = ntt cc := hc.2
    have e2 : polyAt s.mem (lpa (rlay p σ r STK) (pR 0)) = t1Hat (pkOf p σ) r := ht.2
    simp only [State.withRegions_mem] at hb
    rw [e1, e2] at hb
    exact hb
  · exact RelCT.exists_ fun σ => mul_tr hP.mul (by omega_using [hS]) (mulT_m hF)
        fun x y ⟨T, ⟨a, b⟩, ⟨c, d⟩⟩ => ⟨T.1, T.2.1, T.2.2, a, b, c, d⟩
  · intro σ₁ σ₂ x y _ _ pub ⟨_, _, _, _, h₁, _⟩ ⟨_, _, _, _, h₂, _⟩
    have c₂ : Reduced y.mem (lpa (rlay p σ₂ r STK) pC) := h₂.kr.cR.1
    have t₂ : Reduced y.mem (lpa (rlay p σ₂ r STK) (pR 0)) := h₂.t.1
    rw [← rlay_pub pub] at c₂ t₂
    exact ⟨σ₁, rtwo pub h₁ h₂, ⟨h₁.kr.cR.1, h₁.t.1⟩, ⟨c₂, t₂⟩⟩

omit hP hF hS hr in
/-- `r4` holds `pk` again. -/
theorem back_piece :
    VPiece p kf STK (RowR p kf STK r (F4 p kf STK r)) (RowI p kf STK r (F4 p kf STK r)) (.block [.mov .r4 (.reg .r10)]) := by
  refine ⟨fun σ s _ ⟨A', cc, h, R, hk5, hf⟩ => ?_, relct_noMem rfl⟩
  have h10 : s.gpr .r10 = vPk σ := by
    have := hk5.kr.vc.r10; rwa [gpr_setReg_of_ne _ _ (by decide)] at this
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, isa, exec, Op2.eval, Option.map_some, Option.some.injEq,
    exists_eq_left', h10]
  exact ⟨A', cc, h, R, hk5.kr, hf⟩

/-! ## `W = NTT⁻¹(W - ĉ t̂₁[r])` -/

omit hP hS hr in
theorem subW_m {σ : State} : AccOk (vlay p kf STK σ) vWb pW pT2 := by
  have hk := hF.k
  exact ⟨⟨rfl, by vsep hF⟩, ⟨rfl, by vsep hF⟩, show ix Reg.r7 ∈ vWb by decide, by vsep hF⟩

theorem subW_piece :
    VPiece p kf STK (RowI p kf STK r (F4 p kf STK r))
      (RowI p kf STK r fun σ A' cc _ => PIs p kf STK σ 18
        (sub (dotAcc p (sgOf p σ) A' r p.ℓ) (multiplyNTT (ntt cc) (t1Hat (pkOf p σ) r))))
      (subAt P pW pT2) := by
  have hk := hF.k; have hl := hF.l
  refine ⟨fun σ s _ ⟨A', cc, h, R, hk5, hw, ht⟩ => ?_, ?_⟩
  · refine sub_ok hP.sub hk5.vc.site (by omega_using [hS]) (subW_m hF) hw.1 ht.1 fun s' k' hb =>
      ⟨A', cc, h, R, hk5.keep hF k' (by k5chks hF (Nat.le_of_lt hr) (Nat.zero_le _)), ?_⟩
    have e1 : polyAt s.mem (lpa (vlay p kf STK σ) pW) = dotAcc p (sgOf p σ) A' r p.ℓ := hw.2
    have e2 : polyAt s.mem (lpa (vlay p kf STK σ) pT2) = _ := ht.2
    rw [e1, e2] at hb
    exact hb
  · refine rel_of (Q := fun x y => ∃ σ, Two (vlay p kf STK σ) vWb STK x y ∧
      (Reduced x.mem (lpa (vlay p kf STK σ) pW) ∧ Reduced x.mem (lpa (vlay p kf STK σ) pT2)) ∧
      (Reduced y.mem (lpa (vlay p kf STK σ) pW) ∧ Reduced y.mem (lpa (vlay p kf STK σ) pT2)))
      (RelCT.exists_ fun σ => sub_tr hP.sub (by omega_using [hS]) (subW_m hF (σ := σ))
        fun x y ⟨T, ⟨a, b⟩, ⟨c, d⟩⟩ => ⟨T.1, T.2.1, T.2.2, a, b, c, d⟩)
      fun σ₁ _ _ _ _ _ pub ⟨_, _, _, _, h₁, w₁, t₁⟩ ⟨_, _, _, _, h₂, w₂, t₂⟩ => ?_
    have w₂' : Reduced _ (lpa (vlay p kf STK _) pW) := w₂.1
    have t₂' : Reduced _ (lpa (vlay p kf STK _) pT2) := t₂.1
    rw [← vlay_pub pub] at w₂' t₂'
    exact ⟨σ₁, vc_twoL pub h₁.vc h₂.vc, ⟨w₁.1, t₁.1⟩, ⟨w₂', t₂'⟩⟩

omit hP hS hr in
theorem invW_m {σ : State} : PtrIn (vlay p kf STK σ) pW 1024 ∧ PtrIn (vlay p kf STK σ) (sc oSS) 1024 ∧
    sepB (vlay p kf STK σ).sizes (tri pW 1024) (tri (sc oSS) 1024) = true := by
  have hk := hF.k
  exact ⟨⟨rfl, by vsep hF⟩, ⟨rfl, by vsep hF⟩, by vsep hF⟩

theorem invW_piece :
    VPiece p kf STK (RowI p kf STK r fun σ A' cc _ => PIs p kf STK σ 18
        (sub (dotAcc p (sgOf p σ) A' r p.ℓ) (multiplyNTT (ntt cc) (t1Hat (pkOf p σ) r))))
      (RowI p kf STK r fun σ A' cc _ => PIs p kf STK σ 18 (wRow p (pkOf p σ) (sgOf p σ) A' (ntt cc) r))
      (invNttAt P pW) := by
  have hk := hF.k; have hl := hF.l
  refine ⟨fun σ s _ ⟨A', cc, h, R, hk5, hw⟩ => ?_, ?_⟩
  · obtain ⟨m1, m2, m3⟩ := invW_m hF (STK := STK) (σ := σ)
    unfold invNttAt
    refine ip_ok (t := nttInv) hP.invNtt hk5.vc.site (by omega_using [hS]) m1 m2 (show ix Reg.r7 ∈ vWb by decide)
      (show ix Reg.r7 ∈ vWb by decide) m3 hw.1 fun s' k' hb => ⟨A', cc, h, R, hk5.keep hF k' (by k5chks hF (Nat.le_of_lt hr) (Nat.zero_le _)), ?_⟩
    have e : polyAt s.mem (lpa (vlay p kf STK σ) pW) = _ := hw.2
    rw [e] at hb
    exact hb
  · unfold invNttAt
    refine rel_of (Q := fun x y => ∃ σ, Two (vlay p kf STK σ) vWb STK x y ∧
      Reduced x.mem (lpa (vlay p kf STK σ) pW) ∧ Reduced y.mem (lpa (vlay p kf STK σ) pW))
      (RelCT.exists_ fun σ => by
        obtain ⟨m1, m2, m3⟩ := invW_m hF (STK := STK) (σ := σ)
        exact ip_tr (t := nttInv) hP.invNtt (by omega_using [hS]) m1 m2 (show ix Reg.r7 ∈ vWb by decide)
          (show ix Reg.r7 ∈ vWb by decide) m3 fun x y ⟨T, a, b⟩ => ⟨T.1, T.2.1, T.2.2, a, b⟩)
      fun σ₁ _ _ _ _ _ pub ⟨_, _, _, _, h₁, w₁⟩ ⟨_, _, _, _, h₂, w₂⟩ => ?_
    have w₂' : Reduced _ (lpa (vlay p kf STK _) pW) := w₂.1
    rw [← vlay_pub pub] at w₂'
    exact ⟨σ₁, vc_twoL pub h₁.vc h₂.vc, w₁.1, w₂'⟩

/-! ## `w′₁[r]`, packed to `B` -/

omit hP hS in
theorem uh_m {σ : State} : UhOk (vlay p kf STK σ) vWb (pH r) pW p.γ₂ pW1 := by
  have hk := hF.k
  exact ⟨⟨rfl, by vsep hF⟩, ⟨rfl, by vsep hF⟩, ⟨rfl, by vsep hF⟩, show ix Reg.r7 ∈ vWb by decide, by vsep hF,
    by vsep hF, hF.g2.1, hF.g2.2⟩

omit hP hF hS in
theorem hint_row {σ : State} {m : Mem} {h : List (Vector Bool n)}
    (hh : HintIs m ((vlay p kf STK σ).A 0 (oP 0)) p.k h) :
    (Proof.MlDsa.hintAt m (lpa (vlay p kf STK σ) (pH r)) 1).headD (Vector.replicate n false) =
      h.getD r (Vector.replicate n false) := by
  have e : lpa (vlay p kf STK σ) (pH r) = (vlay p kf STK σ).A 0 (oP 0) + BitVec.ofNat 64 (1024 * r) := by
    show (vlay p kf STK σ).A 0 (oP r) = _
    rw [Lay.A, Lay.A, add_ofNat_add, show oP 0 + 1024 * r = oP r by simp only [oP]]
  rw [e]
  exact Proof.MlDsa.Verify.hintAt_row hh hr

theorem uh_piece :
    VPiece p kf STK (RowI p kf STK r fun σ A' cc _ => PIs p kf STK σ 18 (wRow p (pkOf p σ) (sgOf p σ) A' (ntt cc) r))
      (RowI p kf STK r fun σ A' cc h s => NatPolyIs s.mem ((vlay p kf STK σ).A 0 (oP 16))
        (w1Row p (pkOf p σ) (sgOf p σ) A' (ntt cc) h r))
      (useHintAt P (pH r) pW p.γ₂ pW1) := by
  have hk := hF.k; have hl := hF.l
  refine ⟨fun σ s _ ⟨A', cc, h, R, hk5, hw⟩ => ?_, ?_⟩
  · unfold useHintAt
    refine uh_ok hP.useHint hk5.vc.site (by omega_using [hS]) (uh_m hF hr) hw.1 fun s' k' hb =>
      ⟨A', cc, h, R, hk5.keep hF k' (by k5chks hF (Nat.le_of_lt hr) (Nat.zero_le _)), ?_⟩
    have e : polyAt s.mem (lpa (vlay p kf STK σ) pW) = _ := hw.2
    rw [e, hint_row hr hk5.hint] at hb
    exact hb
  · unfold useHintAt
    refine rel_of (Q := fun x y => ∃ σ, Two (vlay p kf STK σ) vWb STK x y ∧
      Reduced x.mem (lpa (vlay p kf STK σ) pW) ∧ Reduced y.mem (lpa (vlay p kf STK σ) pW))
      (RelCT.exists_ fun σ => uh_tr hP.useHint (by omega_using [hS]) (uh_m hF (σ := σ) hr)
        fun x y ⟨T, a, b⟩ => ⟨T.1, T.2.1, T.2.2, a, b⟩)
      fun σ₁ _ _ _ _ _ pub ⟨_, _, _, _, h₁, w₁⟩ ⟨_, _, _, _, h₂, w₂⟩ => ?_
    have w₂' : Reduced _ (lpa (vlay p kf STK _) pW) := w₂.1
    rw [← vlay_pub pub] at w₂'
    exact ⟨σ₁, vc_twoL pub h₁.vc h₂.vc, w₁.1, w₂'⟩

omit hP hS in
theorem sbpW_m {σ : State} : SbpOk (vlay p kf STK σ) vWb pW1 (w1Max p) (sc (oB + w1Len p * r)) (w1Len p) := by
  have hk := hF.k
  rcases hF.w1l with e | ⟨e, _⟩ <;>
  exact ⟨⟨rfl, by vsep hF⟩, ⟨rfl, by vsep hF [e]⟩, show ix Reg.r7 ∈ vWb by decide, by vsep hF [e],
    hF.sbp.1, hF.sbp.2.1⟩

omit hP hS hr in
theorem w1_bound {σ : State} {m : Mem} {a : Addr} {A' : Nat → Nat → Spec.MlDsa.Poly} {ch : Spec.MlDsa.Poly}
    {h : List (Vector Bool n)} {r : Nat} (h1 : NatPolyIs m a (w1Row p (pkOf p σ) (sgOf p σ) A' ch h r)) :
    ∀ i < n, (coeffAt m a i).toNat ≤ w1Max p := fun i hi => by
  rw [show (coeffAt m a i).toNat = (w1Row p (pkOf p σ) (sgOf p σ) A' ch h r)[i]'hi from by
    rw [← h1]; simp only [natPolyAt, Vector.getElem_ofFn]]
  simp only [w1Row, Vector.getElem_zipWith]
  exact Proof.MlDsa.Verify.useHint_le hF.g2.1 _ _

theorem sbpW_piece :
    VPiece p kf STK (RowI p kf STK r fun σ A' cc h s => NatPolyIs s.mem ((vlay p kf STK σ).A 0 (oP 16))
        (w1Row p (pkOf p σ) (sgOf p σ) A' (ntt cc) h r))
      (KX p kf STK p.ℓ true (r + 1)) (sbpAt P pW1 (w1Max p) (sc (oB + w1Len p * r)) (w1Len p)) := by
  have hk := hF.k; have hl := hF.l
  refine ⟨fun σ s _ ⟨A', cc, h, R, hk5, hw⟩ => ?_, ?_⟩
  · unfold sbpAt
    refine sbp_ok hP.simpleBitPack hk5.vc.site (by omega_using [hS]) (sbpW_m hF hr) (w1_bound hF hw) fun s' k' hb =>
      ⟨A', cc, h, R, ?_⟩
    have hk' := hk5.keep hF k' (by
      have : w1Len p * r + w1Len p ≤ p.k * w1Len p := by
        rw [← Nat.mul_succ, Nat.mul_comm p.k]; exact Nat.mul_le_mul_left _ hr
      k5chks hF (Nat.le_of_lt hr) (Nat.zero_le _))
    refine ⟨⟨hk'.vc, hk'.hh, hk'.hint, hk'.rho, fun _ _ h => absurd h (Nat.not_lt_zero _), hk'.z, hk'.c,
      fun r' hr' => ?_⟩, hk'.r11, hk'.gd.next⟩
    rcases (by omega_using [hr'] : r' < r ∨ r' = r) with hr' | rfl
    · exact hk'.rows r' hr'
    · show bytesAt s'.mem (lpa (vlay p kf STK σ) (sc (oB + w1Len p * r'))) (w1Len p) = _
      rw [hb]
      exact congrArg (simpleBitPack · (w1Max p)) hw
  · unfold sbpAt
    refine rel_of (Q := fun x y => ∃ σ, Two (vlay p kf STK σ) vWb STK x y ∧
      (∀ i < n, (coeffAt x.mem (lpa (vlay p kf STK σ) pW1) i).toNat ≤ w1Max p) ∧
      (∀ i < n, (coeffAt y.mem (lpa (vlay p kf STK σ) pW1) i).toNat ≤ w1Max p))
      (RelCT.exists_ fun σ => sbp_tr hP.simpleBitPack (by omega_using [hS]) (sbpW_m hF (σ := σ) hr)
        fun x y ⟨T, a, b⟩ => ⟨T.1, T.2.1, T.2.2, a, b⟩)
      fun σ₁ _ _ _ _ _ pub ⟨_, _, _, _, h₁, w₁⟩ ⟨_, _, _, _, h₂, w₂⟩ => ?_
    have w₂' : ∀ i < n, (coeffAt _ (lpa (vlay p kf STK _) pW1) i).toNat ≤ w1Max p := w1_bound hF w₂
    rw [← vlay_pub pub] at w₂'
    exact ⟨σ₁, vc_twoL pub h₁.vc h₂.vc, w1_bound hF w₁, w₂'⟩

/-! ## Copies from the rows of a matrix key -/

theorem row_piece : VPiece p kf STK (KX p kf STK p.ℓ true r) (KX p kf STK p.ℓ true (r + 1)) (row P p r) :=
  (aRow_piece hP hF hS hr).seq <| (dot_piece hP hF hS hr).seq ((mulT_piece hP hF hS hr).seq
    (back_piece.seq ((subW_piece hP hF hS hr).seq ((invW_piece hP hF hS hr).seq
      ((uh_piece hP hF hS hr).seq (sbpW_piece hP hF hS hr))))))

end

end VG.Proof.MlDsa.Arm.Verify
