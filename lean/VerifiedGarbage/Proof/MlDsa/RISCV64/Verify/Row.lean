module
-- separate module: a row of w′₁, the largest piece of the proof, built in parallel with the others `Top` composes, as on PPC64LE

public import VerifiedGarbage.Proof.MlDsa.RISCV64.Verify.Compute
import VerifiedGarbage.Proof.MlDsa.Verify.Norm
import VerifiedGarbage.Proof.MlDsa.RISCV64.KeyGen.CallV
import VerifiedGarbage.Proof.MlDsa.RISCV64.CacheCopy
import VerifiedGarbage.Proof.MlDsa.PreparedKey.Values
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RISCV64.Inline
import VerifiedGarbage.Proof.Framework.RISCV64.RegUpd

/-!
# ML-DSA verification on RISC-V: a row of `w′₁`

As on PPC64LE (`Proof/MlDsa/PPC64LE/Verify/Row.lean`): row `r` of
`Â` (`aRow_piece`), of `w′ = NTT⁻¹(Â ẑ - ĉ t̂₁)`, then `w′₁ = UseHint(h[r], w′)`, packed to `B`
(`row_piece`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.RISCV64.Verify

open VG VG.RISCV64 VG.Proof.MlKem.RISCV64
open VG.Proof.MlDsa.RISCV64.KeyGen (Site OkW ix tri lpa PtrIn Piece Two Rel2 rel_of relInv Callee ip_ok ip_tr
  mul_ok mul_tr mulAdd_ok mulAdd_tr sub_ok sub_tr MulOk AddOk IpOk T1Ok t1_ok t1_tr UhOk uh_ok uh_tr SbpOk sbp_ok
  sbp_tr polyIs_keepW polyAt_keepW reduced_keepW bytes_keepW keepD reg disjW)
open VG.RISCV64.RegUpd (gpr_write_self gpr_write_of_ne write_write)
open VG.Impl.MlDsa.RISCV64.Verify
open VG.Impl.MlDsa (KeyForm verifyWords)
open VG.Impl.Sha3.RISCV64.Stream (mov)
open VG.Impl.MlDsa.RISCV64.KeyGen (seqR Ptr Arg.instrs)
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
  have e' := VG.RISCV64.Exec.widen e (rd := s.rd) (wr := s.wr) hc hw
  rw [State.withRegions_withRegions, State.withRegions_self] at e'
  obtain ⟨h1, h2, -⟩ := VG.RISCV64.Exec.rdwr e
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
  have g₁ := VG.RISCV64.Exec.widen f₁ (rd := x.rd) (wr := x.wr) c₁ w₁
  have g₂ := VG.RISCV64.Exec.widen f₂ (rd := y.rd) (wr := y.wr) c₂ w₂
  rw [State.withRegions_withRegions, State.withRegions_self] at g₁ g₂
  exact ⟨by rw [(Exec.det e₁ g₁).1, (Exec.det e₂ g₂).1, ht], trivial⟩

/-! ## The row in use

Row `r` of `t̂₁` and `Â` is where `s10` points while the row is used: in the
key, or in `scratch`, after all that the rest of the row writes. In both
cases it is a buffer of its own (`rlay`) beside the first `oP 19` bytes of
`scratch`, so the products are proven once. -/

section
variable (p : Params) (σ : State) (r : Nat)

/-- The length of a row. -/
abbrev rLen : Nat := 1024 * (p.ℓ + 1)

/-- Where row `r` is. -/
def rX : Addr :=
  if vSel σ = 0 then vScr σ + BitVec.ofNat 64 (oP 19) else vRows σ + BitVec.ofNat 64 (1024 * ((p.ℓ + 1) * r))

/-- The part of `scratch` below a sampled row, the stack, the row, `mu` and `sig`. -/
def rlay (STK : Nat) : Lay :=
  ⟨fun i => [vScr σ, σ.sp - BitVec.ofNat 64 STK, rX p σ r, vMu σ, vSg σ].getD i 0,
    [oP 19, STK, rLen p, 64, p.sigLen]⟩

theorem rlay_sizes (STK : Nat) : (rlay p σ r STK).sizes = [oP 19, STK, rLen p, 64, p.sigLen] := rfl

/-- What a row's products read, but for `scratch`. -/
abbrev rRd : List Region := [reg (rX p σ r) (rLen p), reg (vMu σ) 64, reg (vSg σ) p.sigLen]

/-- What they write. -/
abbrev rWr : List Region := [reg (vScr σ) (oP 19)]

/-- `s`, where only the buffers of `rlay` may be accessed. -/
abbrev rview (s : State) : State := s.withRegions (rRd p σ r) (rWr σ)

/-- `s` with `pk` in `s10` again. -/
abbrev back (s : State) : State := s.write .s10 (vPk σ)

end

theorem rlay_pub {p : Params} {STK r : Nat} {σ₁ σ₂ : State} (h : vPub p σ₁ σ₂) :
    rlay p σ₁ r STK = rlay p σ₂ r STK := by
  have es := vSel_pub h
  obtain ⟨e0, -, e2, e3, e4, -, -, -, e5, -⟩ := h
  simp only [rlay, rX, es]
  simp only [vMu, vSg, vScr, vRows] at *
  rw [e0, e2, e3, e4, e5]

theorem sel_len {σ : State} (h : vSel σ ≠ 0) : σ.gpr .a5 ≠ 0 := fun e => h (ifp e _ _)

section
variable {p : Params} (hF : VFacts p kf) {STK : Nat} {σ : State} (hp : VPre p kf STK σ) {r : Nat} (hr : r < p.k)
include hF hp hr

/-- A row is within the rows of the key, or in `scratch` from `oP 19`. -/
theorem rX_sub : (∃ o, oP 19 ≤ o ∧ o + rLen p ≤ scrLen p kf ∧ rX p σ r = vScr σ + BitVec.ofNat 64 o) ∨
    ∃ o, o + rLen p ≤ vRLen σ ∧ o % 8 = 0 ∧ (vRows σ).toNat % 8 = 0 ∧ rX p σ r = vRows σ + BitVec.ofNat 64 o := by
  by_cases h0 : vSel σ = 0
  · refine .inl ⟨oP 19, Nat.le_refl _, ?_, ifp h0 _ _⟩
    have := hF.scrE (hp.enc h0); simp only [oP, rLen]; omega_using [this]
  · have h5 := sel_len h0
    refine .inr ⟨1024 * ((p.ℓ + 1) * r), ?_, by omega_using [], hp.al_x.resolve_left h5, ifn h0 _ _⟩
    rw [(hp.rows.resolve_left h5).1]
    have := Proof.MlDsa.row_le (p := p) hr (i := 0) (n := p.ℓ + 1) (by omega_using [])
    simpa only [Nat.add_zero] using this

theorem rX_al : (rX p σ r).toNat % 8 = 0 := by
  rcases rX_sub hF hp hr with ⟨o, -, -, e⟩ | ⟨o, -, ho, ha, e⟩
  · by_cases h0 : vSel σ = 0
    · rw [rX, ifp h0, BitVec.toNat_add, BitVec.toNat_ofNat]
      have := hp.al_c; simp only [oP]; omega_using [this]
    · have ha := hp.al_x.resolve_left (sel_len h0)
      rw [rX, ifn h0, BitVec.toNat_add, BitVec.toNat_ofNat]; omega_using [ha]
  · rw [e, BitVec.toNat_add, BitVec.toNat_ofNat]; omega_using [ho, ha]

theorem rX_fit : (rX p σ r).toNat + rLen p ≤ 2 ^ 64 := by
  have h1 := hp.f_c; have h2 := hp.f_x
  rcases rX_sub hF hp hr with ⟨o, -, ho, e⟩ | ⟨o, ho, -, -, e⟩ <;>
    rw [e, BitVec.toNat_add, BitVec.toNat_ofNat] <;> omega_using [ho, h1, h2]

omit hp hr in
theorem scr_sub : Region.Sub (reg (vScr σ) (oP 19)) (reg (vScr σ) (scrLen p kf)) := by
  have := hF.scr.1
  have h := Offset.sub_base (vScr σ) (d := 0) (n := oP 19) (k := scrLen p kf) (by simp only [oP]; omega_using [this])
  rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h

theorem rX_scr : (reg (vScr σ) (oP 19)).Disjoint (reg (rX p σ r) (rLen p)) := by
  rcases rX_sub hF hp hr with ⟨o, h19, ho, e⟩ | ⟨o, ho, -, -, e⟩ <;> rw [e]
  · exact (Offset.disjoint_base _ h19 (by have := hp.f_c; omega_using [this, ho])).symm
  · exact (hp.d_cx.sub_left (scr_sub hF)).sub_right (Offset.sub_base _ ho)

theorem rX_stk : (below σ.sp STK).Disjoint (reg (rX p σ r) (rLen p)) := by
  rcases rX_sub hF hp hr with ⟨o, h19, ho, e⟩ | ⟨o, ho, -, -, e⟩ <;> rw [e]
  · exact hp.b_c.sub_right (Offset.sub_base _ ho)
  · exact hp.b_x.sub_right (Offset.sub_base _ ho)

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
  · rcases rX_sub hF hp hr with ⟨o, h19, ho, e⟩ | ⟨o, ho, -, -, e⟩
    · exact ⟨reg (vScr σ) (scrLen p kf), by simp, o, e, ho⟩
    · exact ⟨reg (vRows σ) (vRLen σ), by simp, o, e, ho⟩
  · exact ⟨reg (vMu σ) 64, by simp, 0, by simp, by simp⟩
  · exact ⟨reg (vSg σ) p.sigLen, by simp, 0, by simp, by simp⟩

theorem rlay_ok : OkW (rlay p σ r STK) vWb := by
  have es : (⟨σ.sp - BitVec.ofNat 64 STK, STK⟩ : Region) = below σ.sp STK := rfl
  have hs := scr_sub hF (σ := σ)
  have h19 : oP 19 ≤ scrLen p kf := by have := hF.scr.1; simp only [oP]; omega_using [this]
  refine ⟨fun i hi => ?_, fun i hi j hj hij hw => ?_⟩
  · simp only [rlay, List.length_cons, List.length_nil] at hi
    rcases (by omega_using [hi] : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl
    · show (vScr σ).toNat + oP 19 ≤ 2 ^ 64
      have := hp.f_c; omega_using [this, h19]
    · show (σ.sp - BitVec.ofNat 64 STK).toNat + STK ≤ 2 ^ 64
      have := hp.stk; have := σ.sp.isLt; bv_omega
    · exact rX_fit hF hp hr
    · exact hp.f_m
    · exact hp.f_s
  · simp only [rlay, List.length_cons, List.length_nil] at hi hj
    simp only [vWb, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases (by omega_using [hi] : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl <;>
    rcases (by omega_using [hj] : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with rfl | rfl | rfl | rfl | rfl <;>
    simp only [Lay.buf, rlay, Lay.size, List.getD_cons_zero, List.getD_cons_succ] <;>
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
    (h : List (Vector Bool n)) (R : BitVec 64) (r : Nat) (s : State) : Prop
    extends KM p kf STK σ A' cc h p.ℓ true r 0 s where
  s4 : s.gpr .s4 = R
  gd : Gd p σ r p.ℓ A' cc R

/-- `KR`, with row `r` at `s10`. -/
structure RR (p : Params) (kf : KeyForm) (STK : Nat) (σ : State) (A' : Nat → Nat → Spec.MlDsa.Poly) (cc : Spec.MlDsa.Poly)
    (h : List (Vector Bool n)) (R : BitVec 64) (r : Nat) (s : State) : Prop where
  kr : KR p kf STK σ A' cc h R r (back σ s)
  site : Site (rlay p σ r STK) vWb STK (rview p σ r s)
  t : PolyIs s.mem ((rlay p σ r STK).A 2 (1024 * 0)) (t1Hat (pkOf p σ) r)
  a : ∀ j < p.ℓ, PolyIs s.mem ((rlay p σ r STK).A 2 (1024 * (j + 1))) (A' r j)

/-- In row `r`, with `f` holding of the memory. -/
abbrev RowI (p : Params) (kf : KeyForm) (STK : Nat) (r : Nat)
    (f : State → (Nat → Nat → Spec.MlDsa.Poly) → Spec.MlDsa.Poly → List (Vector Bool n) → State → Prop)
    (σ s : State) : Prop :=
  ∃ A' cc h R, KR p kf STK σ A' cc h R r s ∧ f σ A' cc h s

/-- `RowI`, with row `r` at `s10`. -/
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
  ⟨hk.toKM.keep hF k hc, (k.cs .s4 (by decide)).trans hk.s4, hk.gd⟩

/-- Writing a register's own value changes nothing. -/
theorem write_same {s : State} {r : Reg} {v : BitVec 64} (h : s.gpr r = v) : s.write r v = s := by
  subst h
  show ({ s with gpr := _ } : State) = s
  congr 1
  funext x; split
  · next e => rw [e]
  · rfl

/-- `s` with `s10` set, and set to `pk` again. -/
theorem back_write {σ s : State} (h : s.gpr .s10 = vPk σ) (v : BitVec 64) : back σ (s.write .s10 v) = s := by
  rw [back, write_write]; exact write_same h

section
variable {p : Params} (hF : VFacts p kf) {STK : Nat} {r : Nat} (hr : r < p.k)
include hF hr

theorem RR.cov {σ s : State} {A' cc h R} (hk : RR p kf STK σ A' cc h R r s) :
    Covers (rRd p σ r ++ rWr σ) (s.rd ++ s.wr) ∧ Covers (rWr σ) s.wr :=
  rcov hF hk.kr.vc.pre hr hk.kr.vc.rd hk.kr.vc.wr

/-- `s10` set to where row `r` is. -/
theorem RR.enter {σ s : State} {A' cc h R} (hk : KR p kf STK σ A' cc h R r s)
    (ht : PolyIs s.mem ((rlay p σ r STK).A 2 (1024 * 0)) (t1Hat (pkOf p σ) r))
    (ha : ∀ j < p.ℓ, PolyIs s.mem ((rlay p σ r STK).A 2 (1024 * (j + 1))) (A' r j)) :
    RR p kf STK σ A' cc h R r (s.write .s10 (rX p σ r)) := by
  have hs := hk.vc.site
  have hp := hk.vc.pre
  refine ⟨by rw [back_write hs.s10]; exact hk, ?_, ht, ha⟩
  exact ⟨rlay_ok hF hp hr, rfl, by decide, by decide, by simp [Lay.size, rlay, oP], rfl, hs.p1, hs.s1168, hs.spk, hs.al,
    hs.al0, hs.s11, rfl, hs.s9, hs.s8, fun i hi hi1 => by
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
  refine ⟨hk.kr.keep hF ⟨fun x hx => ?_, k.sp, hrd, hwr, by rw [← e]; exact k.frame⟩ hc, hk.site.kept k,
    hp 0 (Nat.zero_le _) hk.t, fun j hj => hp (j + 1) hj (hk.a j hj)⟩
  by_cases h10 : x = .s10
  · subst h10; rw [gpr_write_self, gpr_write_self]
  · rw [gpr_write_of_ne _ _ h10, gpr_write_of_ne _ _ h10]; exact k.cs x hx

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
variable {P : Prims} {S : Nat} (hP : VPrimsOk P S) {p : Params} (hF : VFacts p kf) {STK : Nat} (hS : S ≤ STK)
  {r : Nat} (hr : r < p.k)
include hP hF hS hr

/-! ## `Â[r]` and `t̂₁[r]`, sampled -/

/-- `KA`, with row `r` sampled and `f` holding of the memory. -/
abbrev RowA (p : Params) (kf : KeyForm) (STK : Nat) (r : Nat) (f : State → State → Prop) (σ s : State) : Prop :=
  ∃ A' cc h R, KC5 p kf STK σ A' cc h R p.ℓ true r p.ℓ s ∧ f σ s

omit hP hS in
theorem t1_m (he : kf = .encoded) {σ : State} : T1Ok (vlay p kf STK σ) vWb (.s10, 32 + 320 * r) pT := by
  have hk := hF.k; have hl := hF.l
  exact ⟨⟨vptr_ok rfl (by vlt hF), by vsep hF⟩, ⟨vptr_ok rfl (by vlt hF), by vsep hF⟩, show ix Reg.s11 ∈ vWb by decide, by vsep hF, by valsep⟩

theorem t1_piece (he : kf = .encoded) :
    VPiece p kf STK (KA p kf STK p.ℓ true r p.ℓ) (RowA p kf STK r fun σ => PIs p kf STK σ 19 (t1Raw (pkOf p σ) r))
      (unpackT1At P (.s10, 32 + 320 * r) pT) := by
  have hk := hF.k; have hl := hF.l
  refine ⟨fun σ s _ ⟨A', cc, h, R, hk5⟩ => ?_, ?_⟩
  · unfold unpackT1At
    refine t1_ok hP.unpackT1 hk5.vc.site hS (t1_m hF hr he) fun s' k' hb =>
      ⟨A', cc, h, R, hk5.keep hF k' (by k5chks hF (Nat.le_of_lt hr) (Nat.le_refl _)), ?_⟩
    have e : bytesAt s.mem (lpa (vlay p kf STK σ) (.s10, 32 + 320 * r)) 320 =
        ((pkOf p σ).drop (32 + 320 * r)).take 320 := pk_slice hk5.vc (by rw [hF.pk]; omega_using [hr])
    rw [e] at hb
    exact hb
  · unfold unpackT1At
    exact rel_of (RelCT.exists_ fun σ => t1_tr hP.unpackT1 hS (t1_m hF hr he (σ := σ)) fun x y h => h)
      fun σ₁ _ _ _ _ _ pub ⟨_, _, _, _, h₁⟩ ⟨_, _, _, _, h₂⟩ => ⟨σ₁, vc_twoL pub h₁.vc h₂.vc⟩

omit hP hS hr in
theorem nttT_m (he : kf = .encoded) {σ : State} : PtrIn (vlay p kf STK σ) pT 1024 ∧ PtrIn (vlay p kf STK σ) (sc oSS) 1024 ∧
    sepB (vlay p kf STK σ).sizes (tri pT 1024) (tri (sc oSS) 1024) = true := by
  have hk := hF.k
  exact ⟨⟨vptr_ok rfl (by vlt hF), by vsep hF⟩, ⟨vptr_ok rfl (by vlt hF), by vsep hF⟩, by vsep hF⟩

theorem nttT_piece (he : kf = .encoded) :
    VPiece p kf STK (RowA p kf STK r fun σ => PIs p kf STK σ 19 (t1Raw (pkOf p σ) r))
      (RowA p kf STK r fun σ => PIs p kf STK σ 19 (t1Hat (pkOf p σ) r)) (nttAt P pT) := by
  have hk := hF.k; have hl := hF.l
  refine ⟨fun σ s _ ⟨A', cc, h, R, hk5, ht⟩ => ?_, ?_⟩
  · obtain ⟨m1, m2, m3⟩ := nttT_m hF he (STK := STK) (σ := σ)
    unfold nttAt
    refine ip_ok (t := ntt) hP.ntt hk5.vc.site hS ⟨m1, m2, show ix Reg.s11 ∈ vWb by decide,
      show ix Reg.s11 ∈ vWb by decide, m3, by valsep, by valsep⟩ ht.1 fun s' k' hb =>
        ⟨A', cc, h, R, hk5.keep hF k' (by k5chks hF (Nat.le_of_lt hr) (Nat.le_refl _)), ?_⟩
    have e : polyAt s.mem (lpa (vlay p kf STK σ) pT) = t1Raw (pkOf p σ) r := ht.2
    rw [e] at hb
    exact hb
  · unfold nttAt
    refine rel_of (Q := fun x y => ∃ σ, Two (vlay p kf STK σ) vWb STK x y ∧
      Reduced x.mem (lpa (vlay p kf STK σ) pT) ∧ Reduced y.mem (lpa (vlay p kf STK σ) pT))
      (RelCT.exists_ fun σ => by
        obtain ⟨m1, m2, m3⟩ := nttT_m hF he (STK := STK) (σ := σ)
        exact ip_tr (t := ntt) hP.ntt hS ⟨m1, m2, show ix Reg.s11 ∈ vWb by decide,
          show ix Reg.s11 ∈ vWb by decide, m3, by valsep, by valsep⟩ fun x y ⟨T, a, b⟩ => ⟨T.1, T.2.1, T.2.2, a, b⟩)
      fun σ₁ _ _ _ _ _ pub ⟨_, _, _, _, h₁, t₁⟩ ⟨_, _, _, _, h₂, t₂⟩ => ?_
    have t₂' : Reduced _ (lpa (vlay p kf STK _) pT) := t₂.1
    rw [← vlay_pub pub] at t₂'
    exact ⟨σ₁, vc_twoL pub h₁.vc h₂.vc, t₁.1, t₂'⟩

/-! ## Row `r`, at `s10` -/

omit hP hF hS hr in
/-- `s10` set to a pointer leaks nothing. -/
theorem set_tr {P' : State → State → Prop} (q : Ptr) :
    RelCT isa P' (.block (Arg.instrs .s10 (.ptr q))) fun _ _ => True :=
  Pack.relct_noMem rfl

omit hP hF hS hr in
/-- A pointer from a register other than the one it is loaded to. -/
theorem set_ok {b : Reg} (hb : b ≠ .s10) {o : Nat} (ho : o < 2 ^ 31 - 2048) (s : State) :
    WP isa (.block (Arg.instrs .s10 (.ptr (b, o)))) s (· = s.write .s10 (s.gpr b + BitVec.ofNat 64 o)) := by
  rw [Arg.instrs, WP.block_append_iff]
  refine WP.mono (KeyGen.loadImm_ok .s10 ho s) fun s1 e => ?_
  subst e
  refine Steps.WP.cons exec_add (WP.block_nil ?_)
  rw [gpr_write_self, gpr_write_of_ne _ _ hb, write_write, BitVec.add_comm]

omit hP hS in
theorem ownSet_piece :
    VPiece p kf STK (fun σ s => RowA p kf STK r (fun σ => PIs p kf STK σ 19 (t1Hat (pkOf p σ) r)) σ s ∧ s.gpr .s3 = 0)
      (RowR p kf STK r fun _ _ _ _ _ => True) (.block (Arg.instrs .s10 (.ptr pT))) := by
  refine ⟨fun σ s _ ⟨⟨A', cc, h, R, hk5, ht⟩, h3⟩ => ?_, set_tr _⟩
  refine WP.mono (set_ok (by decide) (by simp only [oP]; decide) s) fun s' e => ?_
  subst e
  have h0 : vSel σ = 0 := hk5.vc.s3 ▸ h3
  have ex : rX p σ r = vScr σ + BitVec.ofNat 64 (oP 19) := ifp h0 _ _
  have ea : ∀ j, (rlay p σ r STK).A 2 (1024 * j) = (vlay p kf STK σ).A 0 (oP (19 + j)) := fun j => by
    show rX p σ r + _ = vScr σ + _
    rw [ex, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact congrArg (fun x => vScr σ + BitVec.ofNat 64 x) (by simp only [oP]; omega_using [])
  have e11 : s.gpr .s11 = vScr σ := hk5.vc.site.s11
  rw [e11, ← ex]
  refine ⟨A', cc, h, R, RR.enter hF hr ⟨hk5.toKM.entries (nb := 0) (fun _ _ _ => rfl)
    fun _ _ h => absurd h (Nat.not_lt_zero _), hk5.s4, hk5.gd⟩ (by rw [ea]; exact ht) fun j hj => ?_, trivial⟩
  rw [ea, show 19 + (j + 1) = 20 + j by omega_using []]
  exact hk5.a (hk5.vc.pre.enc h0) j hj

omit hP hS in
theorem rowsSet_piece :
    VPiece p kf STK (fun σ s => KX p kf STK p.ℓ true r σ s ∧ s.gpr .s3 ≠ 0)
      (RowR p kf STK r fun _ _ _ _ _ => True)
      (.block (Arg.instrs .s10 (.ptr (.s3, 1024 * ((p.ℓ + 1) * r))))) := by
  have hsz := rows_size hF
  refine ⟨fun σ s _ ⟨⟨A', cc, hh, R, h⟩, h3⟩ => ?_, set_tr _⟩
  have hv := h.vc
  obtain ⟨hsel, hlen, hrows⟩ := vsel_rows hv h3
  have hoff := Proof.MlDsa.row0_le (p := p) hr
  refine WP.mono (set_ok (by decide) (by omega_using [hoff, hsz]) s) fun s' e => ?_
  subst e
  have h0 : vSel σ ≠ 0 := hv.s3 ▸ h3
  have ex : rX p σ r = vRows σ + BitVec.ofNat 64 (1024 * ((p.ℓ + 1) * r)) := ifn h0 _ _
  have hb := hlen ▸ hv.rows
  rw [hsel, ← ex]
  refine ⟨setR A' (Proof.MlDsa.Sign.aF VG.Spec.MlDsa.maxBounds.rejNTT ((pkOf p σ).take 32)) r, cc, hh, R,
    RR.enter hF hr ⟨h.toKM.entries (nb := 0) (fun r' hr' s' => setR_ne (Nat.ne_of_lt hr'))
      (fun _ _ h => absurd h (Nat.not_lt_zero _)), h.s4, ?_⟩ ?_ fun j hj => ?_, trivial⟩
  · obtain ⟨q, hq, hok, hbad⟩ := h.gd
    refine ⟨q, hq, fun hq' => ⟨fun r' s' hs' hd => ?_, (hok hq').2⟩, fun hq' => (hbad hq').imp_left
      fun ⟨r', s', hs', hd, hn⟩ => ⟨r', s', hs', by omega, hn⟩⟩
    rcases (by omega : r' < r ∨ r' = r) with hd | rfl
    · rw [setR_ne (Nat.ne_of_lt hd)]; exact (hok hq').1 r' s' hs' (.inl hd)
    · rw [setR_eq]; exact ⟨_, hrows.some r' hr s' hs'⟩
  · show PolyIs s.mem (rX p σ r + BitVec.ofNat 64 0) _
    rw [ex, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact Proof.MlDsa.PreparedKey.polyIs_of_copy (Proof.MlDsa.bytes_part hb hoff) (hrows.key r hr)
  · rw [setR_eq]
    show PolyIs s.mem (rX p σ r + _) _
    rw [ex, BitVec.add_assoc, ← BitVec.ofNat_add,
      show 1024 * ((p.ℓ + 1) * r) + 1024 * (j + 1) = 1024 * ((p.ℓ + 1) * r + 1 + j) by omega_using []]
    refine Proof.MlDsa.PreparedKey.polyIs_of_copy (Proof.MlDsa.bytes_part hb ?_) (hrows.mat r hr j hj)
    have := Proof.MlDsa.row_le (p := p) hr (i := 1 + j) (n := 1) (by omega_using [hj])
    simpa only [Nat.add_assoc, Nat.mul_one] using this

omit hP hF hS hr in
/-- A piece keeps a fact that every state's `s3` gives. -/
theorem VPiece.s3 {I J : State → State → Prop} {c : Prog isa} (h : VPiece p kf STK I J c)
    (hJ : ∀ σ s, J σ s → s.gpr .s3 = vSel σ) (hI : ∀ σ s, I σ s → s.gpr .s3 = vSel σ) :
    VPiece p kf STK (fun σ s => I σ s ∧ s.gpr .s3 = 0) (fun σ s => J σ s ∧ s.gpr .s3 = 0) c :=
  ⟨fun σ s hp i => WP.mono (h.ok σ s hp i.1) fun s' j => ⟨j, by rw [hJ σ s' j, ← hI σ s i.1]; exact i.2⟩,
    RelCT.mono h.tr (fun _ _ ⟨σ₁, σ₂, p₁, p₂, pub, i₁, i₂⟩ => ⟨σ₁, σ₂, p₁, p₂, pub, i₁.1, i₂.1⟩) fun _ _ h => h⟩

theorem aRow_piece : VPiece p kf STK (KX p kf STK p.ℓ true r) (RowR p kf STK r fun _ _ _ _ _ => True) (aRow P p r) := by
  refine CacheCopy.pieceIte (fun _ _ _ _ _ _ pub ⟨_, _, _, _, h₁⟩ ⟨_, _, _, _, h₂⟩ => by
      rw [h₁.vc.s3, h₂.vc.s3, vSel_pub pub]) (rowsSet_piece hF hr) ?_
  by_cases he : kf = .encoded
  case neg =>
    have e (σ s : State) (hp : VPre p kf STK σ) : ¬(KX p kf STK p.ℓ true r σ s ∧ s.gpr .s3 = 0) :=
      fun ⟨⟨_, _, _, _, h⟩, h3⟩ => he (hp.enc (h.vc.s3 ▸ h3))
    exact ⟨fun σ s hp h => absurd h (e σ s hp), fun _ _ _ _ _ _ ⟨_, _, hp, _, _, h, _⟩ => absurd h (e _ _ hp)⟩
  have hA : VPiece p kf STK (KX p kf STK p.ℓ true r) (KA p kf STK p.ℓ true r p.ℓ) (seqR (aOne P r) 0 p.ℓ) :=
    Piece.mono (Piece.seqR (I := fun c => KA p kf STK p.ℓ true r c) p.ℓ 0
      fun c _ hc => aOne_piece hP hF hS he hr (by omega_using [hc])) (fun _ _ _ h => h) fun _ _ _ h => by
        rwa [Nat.zero_add] at h
  exact (hA.s3 (fun _ _ ⟨_, _, _, _, h⟩ => h.vc.s3) fun _ _ ⟨_, _, _, _, h⟩ => h.vc.s3).seq <|
    ((t1_piece hP hF hS hr he).s3 (fun _ _ ⟨_, _, _, _, h, _⟩ => h.vc.s3) fun _ _ ⟨_, _, _, _, h⟩ => h.vc.s3).seq <|
    ((nttT_piece hP hF hS hr he).s3 (fun _ _ ⟨_, _, _, _, h, _⟩ => h.vc.s3) fun _ _ ⟨_, _, _, _, h, _⟩ => h.vc.s3).seq
      (ownSet_piece hF hr)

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

omit hP hS in
theorem mulW_m {σ : State} (hp : VPre p kf STK σ) {j : Nat} (hj : j < p.ℓ) :
    MulOk (rlay p σ r STK) vWb pW (pR (j + 1)) (pZ j) := by
  have hk := hF.k; have hl := hF.l
  exact ⟨⟨vptr_ok rfl (by vlt hF), rfl⟩, ⟨vptr_ok rfl (by vlt hF), by vsep hF [rlay_sizes, rLen]⟩,
    ⟨vptr_ok rfl (by vlt hF), by vsep hF [rlay_sizes, rLen]⟩, show ix Reg.s11 ∈ vWb by decide,
    by vsep hF [rlay_sizes, rLen], by vsep hF [rlay_sizes, rLen], by valsep,
    .key rfl (by show 1024 * (j + 1) % 8 = 0; omega_using []) (rX_al hF hp hr), .s11 (by valsep)⟩

omit hP hS in
theorem mulT_m {σ : State} (hp : VPre p kf STK σ) : MulOk (rlay p σ r STK) vWb pT2 pC (pR 0) := by
  have hk := hF.k; have hl := hF.l
  exact ⟨⟨vptr_ok rfl (by vlt hF), rfl⟩, ⟨vptr_ok rfl (by vlt hF), rfl⟩,
    ⟨vptr_ok rfl (by vlt hF), by vsep hF [rlay_sizes, rLen]⟩, show ix Reg.s11 ∈ vWb by decide,
    rfl, by vsep hF [rlay_sizes, rLen], by valsep, .s11 (by valsep),
    .key rfl rfl (rX_al hF hp hr)⟩

theorem mulW_piece :
    VPiece p kf STK (RowR p kf STK r fun _ _ _ _ _ => True)
      (RowR p kf STK r fun σ A' _ _ => PIs p kf STK σ 18 (dotAcc p (sgOf p σ) A' r 1)) (mulAt P pW (pR 1) (pZ 0)) := by
  have hk := hF.k; have hl := hF.l
  refine narrowPiece (r := r) (Q := fun x y => ∃ σ, VPre p kf STK σ ∧ Two (rlay p σ r STK) vWb STK x y ∧
      (Reduced x.mem (lpa (rlay p σ r STK) (pR 1)) ∧ Reduced x.mem (lpa (rlay p σ r STK) (pZ 0))) ∧
      (Reduced y.mem (lpa (rlay p σ r STK) (pR 1)) ∧ Reduced y.mem (lpa (rlay p σ r STK) (pZ 0))))
    (fun σ s _ ⟨_, _, _, _, k, _⟩ => k.cov hF hr) (fun σ s hp ⟨A', cc, h, R, hk5, _⟩ => ?_) ?_ ?_
  · have ha := hk5.a 0 (by omega_using [hl])
    have hz := hk5.kr.zR (j := 0) (by omega_using [hl])
    refine mul_ok hP.mul hk5.site hS (mulW_m hF hr hp (by omega_using [hl])) ha.1 hz.1 fun t k' hb s' e hrd hwr => ?_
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
  · exact RelCT.exists_ fun σ => rel_pre fun hp => mul_tr hP.mul hS (mulW_m hF hr hp (by omega_using [hl]))
        fun x y ⟨T, ⟨a, b⟩, ⟨c, d⟩⟩ => ⟨T.1, T.2.1, T.2.2, a, b, c, d⟩
  · intro σ₁ σ₂ x y p₁ _ pub ⟨_, _, _, _, h₁, _⟩ ⟨_, _, _, _, h₂, _⟩
    have a₂ : Reduced y.mem (lpa (rlay p σ₂ r STK) (pR 1)) := (h₂.a 0 (by omega_using [hl])).1
    have z₂ : Reduced y.mem (lpa (rlay p σ₂ r STK) (pZ 0)) := (h₂.kr.zR (j := 0) (by omega_using [hl])).1
    rw [← rlay_pub pub] at a₂ z₂
    exact ⟨σ₁, p₁, rtwo pub h₁ h₂,
      ⟨(h₁.a 0 (by omega_using [hl])).1, (h₁.kr.zR (j := 0) (by omega_using [hl])).1⟩, ⟨a₂, z₂⟩⟩

theorem mulAddW_piece {j : Nat} (hj : j < p.ℓ) :
    VPiece p kf STK (RowR p kf STK r fun σ A' _ _ => PIs p kf STK σ 18 (dotAcc p (sgOf p σ) A' r j))
      (RowR p kf STK r fun σ A' _ _ => PIs p kf STK σ 18 (dotAcc p (sgOf p σ) A' r (j + 1)))
      (mulAddAt P pW (pR (j + 1)) (pZ j)) := by
  have hk := hF.k; have hl := hF.l
  refine narrowPiece (r := r) (Q := fun x y => ∃ σ, VPre p kf STK σ ∧ Two (rlay p σ r STK) vWb STK x y ∧
      (Reduced x.mem (lpa (rlay p σ r STK) pW) ∧ Reduced x.mem (lpa (rlay p σ r STK) (pR (j + 1))) ∧
        Reduced x.mem (lpa (rlay p σ r STK) (pZ j))) ∧
      (Reduced y.mem (lpa (rlay p σ r STK) pW) ∧ Reduced y.mem (lpa (rlay p σ r STK) (pR (j + 1))) ∧
        Reduced y.mem (lpa (rlay p σ r STK) (pZ j))))
    (fun σ s _ ⟨_, _, _, _, k, _⟩ => k.cov hF hr) (fun σ s hp ⟨A', cc, h, R, hk5, hw⟩ => ?_) ?_ ?_
  · have ha := hk5.a j hj
    have hz := hk5.kr.zR hj
    refine mulAdd_ok hP.mulAdd hk5.site hS (mulW_m hF hr hp hj) hw.1 ha.1 hz.1 fun t k' hb s' e hrd hwr => ?_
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
  · exact RelCT.exists_ fun σ => rel_pre fun hp => mulAdd_tr hP.mulAdd hS (mulW_m hF hr hp hj)
        fun x y ⟨T, ⟨a, b, c⟩, ⟨d, e, f⟩⟩ => ⟨T.1, T.2.1, T.2.2, a, b, c, d, e, f⟩
  · intro σ₁ σ₂ x y p₁ _ pub ⟨_, _, _, _, h₁, w₁⟩ ⟨_, _, _, _, h₂, w₂⟩
    have w₂' : Reduced y.mem (lpa (rlay p σ₂ r STK) pW) := w₂.1
    have a₂ : Reduced y.mem (lpa (rlay p σ₂ r STK) (pR (j + 1))) := (h₂.a j hj).1
    have z₂ : Reduced y.mem (lpa (rlay p σ₂ r STK) (pZ j)) := (h₂.kr.zR hj).1
    rw [← rlay_pub pub] at w₂' a₂ z₂
    exact ⟨σ₁, p₁, rtwo pub h₁ h₂, ⟨w₁.1, (h₁.a j hj).1, (h₁.kr.zR hj).1⟩, ⟨w₂', a₂, z₂⟩⟩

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
  refine narrowPiece (r := r) (Q := fun x y => ∃ σ, VPre p kf STK σ ∧ Two (rlay p σ r STK) vWb STK x y ∧
      (Reduced x.mem (lpa (rlay p σ r STK) pC) ∧ Reduced x.mem (lpa (rlay p σ r STK) (pR 0))) ∧
      (Reduced y.mem (lpa (rlay p σ r STK) pC) ∧ Reduced y.mem (lpa (rlay p σ r STK) (pR 0))))
    (fun σ s _ ⟨_, _, _, _, k, _⟩ => k.cov hF hr) (fun σ s hp ⟨A', cc, h, R, hk5, hw⟩ => ?_) ?_ ?_
  · have hc := hk5.kr.cR
    have ht := hk5.t
    refine mul_ok hP.mul hk5.site hS (mulT_m hF hr hp) hc.1 ht.1 fun t k' hb s' e hrd hwr => ?_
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
  · exact RelCT.exists_ fun σ => rel_pre fun hp => mul_tr hP.mul hS (mulT_m hF hr hp)
        fun x y ⟨T, ⟨a, b⟩, ⟨c, d⟩⟩ => ⟨T.1, T.2.1, T.2.2, a, b, c, d⟩
  · intro σ₁ σ₂ x y p₁ _ pub ⟨_, _, _, _, h₁, _⟩ ⟨_, _, _, _, h₂, _⟩
    have c₂ : Reduced y.mem (lpa (rlay p σ₂ r STK) pC) := h₂.kr.cR.1
    have t₂ : Reduced y.mem (lpa (rlay p σ₂ r STK) (pR 0)) := h₂.t.1
    rw [← rlay_pub pub] at c₂ t₂
    exact ⟨σ₁, p₁, rtwo pub h₁ h₂, ⟨h₁.kr.cR.1, h₁.t.1⟩, ⟨c₂, t₂⟩⟩

omit hP hF hS hr in
/-- `s10` holds `pk` again. -/
theorem back_piece : VPiece p kf STK (RowR p kf STK r (F4 p kf STK r)) (RowI p kf STK r (F4 p kf STK r)) (.block [mov .s10 .s5]) := by
  refine ⟨fun σ s _ ⟨A', cc, h, R, hk5, hf⟩ => ?_, Pack.relct_noMem rfl⟩
  have h5 : s.gpr .s5 = vPk σ := by
    have := hk5.kr.vc.s5; rwa [gpr_write_of_ne _ _ (by decide)] at this
  refine Steps.WP.cons (exec_addi (by decide)) (WP.block_nil ⟨A', cc, h, R, ?_, hf⟩)
  rw [show s.gpr .s5 + BitVec.ofInt 64 0 = vPk σ by rw [h5]; exact BitVec.add_zero _]
  exact hk5.kr

/-! ## `W = NTT⁻¹(W - ĉ t̂₁[r])` -/

omit hP hS hr in
theorem subW_m {σ : State} : AddOk (vlay p kf STK σ) vWb pW pT2 := by
  have hk := hF.k
  exact ⟨⟨vptr_ok rfl (by vlt hF), by vsep hF⟩, ⟨vptr_ok rfl (by vlt hF), by vsep hF⟩, show ix Reg.s11 ∈ vWb by decide, by vsep hF, by valsep, by valsep⟩

theorem subW_piece :
    VPiece p kf STK (RowI p kf STK r (F4 p kf STK r))
      (RowI p kf STK r fun σ A' cc _ => PIs p kf STK σ 18
        (sub (dotAcc p (sgOf p σ) A' r p.ℓ) (multiplyNTT (ntt cc) (t1Hat (pkOf p σ) r))))
      (subAt P pW pT2) := by
  have hk := hF.k; have hl := hF.l
  refine ⟨fun σ s _ ⟨A', cc, h, R, hk5, hw, ht⟩ => ?_, ?_⟩
  · refine sub_ok hP.sub hk5.vc.site hS (subW_m hF) hw.1 ht.1 fun s' k' hb =>
      ⟨A', cc, h, R, hk5.keep hF k' (by k5chks hF (Nat.le_of_lt hr) (Nat.zero_le _)), ?_⟩
    have e1 : polyAt s.mem (lpa (vlay p kf STK σ) pW) = dotAcc p (sgOf p σ) A' r p.ℓ := hw.2
    have e2 : polyAt s.mem (lpa (vlay p kf STK σ) pT2) = _ := ht.2
    rw [e1, e2] at hb
    exact hb
  · refine rel_of (Q := fun x y => ∃ σ, Two (vlay p kf STK σ) vWb STK x y ∧
      (Reduced x.mem (lpa (vlay p kf STK σ) pW) ∧ Reduced x.mem (lpa (vlay p kf STK σ) pT2)) ∧
      (Reduced y.mem (lpa (vlay p kf STK σ) pW) ∧ Reduced y.mem (lpa (vlay p kf STK σ) pT2)))
      (RelCT.exists_ fun σ => sub_tr hP.sub hS (subW_m hF (σ := σ))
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
  exact ⟨⟨vptr_ok rfl (by vlt hF), by vsep hF⟩, ⟨vptr_ok rfl (by vlt hF), by vsep hF⟩, by vsep hF⟩

theorem invW_piece :
    VPiece p kf STK (RowI p kf STK r fun σ A' cc _ => PIs p kf STK σ 18
        (sub (dotAcc p (sgOf p σ) A' r p.ℓ) (multiplyNTT (ntt cc) (t1Hat (pkOf p σ) r))))
      (RowI p kf STK r fun σ A' cc _ => PIs p kf STK σ 18 (wRow p (pkOf p σ) (sgOf p σ) A' (ntt cc) r))
      (invNttAt P pW) := by
  have hk := hF.k; have hl := hF.l
  refine ⟨fun σ s _ ⟨A', cc, h, R, hk5, hw⟩ => ?_, ?_⟩
  · obtain ⟨m1, m2, m3⟩ := invW_m hF (STK := STK) (σ := σ)
    unfold invNttAt
    refine ip_ok (t := nttInv) hP.invNtt hk5.vc.site hS ⟨m1, m2, show ix Reg.s11 ∈ vWb by decide,
      show ix Reg.s11 ∈ vWb by decide, m3, by valsep, by valsep⟩ hw.1 fun s' k' hb => ⟨A', cc, h, R, hk5.keep hF k' (by k5chks hF (Nat.le_of_lt hr) (Nat.zero_le _)), ?_⟩
    have e : polyAt s.mem (lpa (vlay p kf STK σ) pW) = _ := hw.2
    rw [e] at hb
    exact hb
  · unfold invNttAt
    refine rel_of (Q := fun x y => ∃ σ, Two (vlay p kf STK σ) vWb STK x y ∧
      Reduced x.mem (lpa (vlay p kf STK σ) pW) ∧ Reduced y.mem (lpa (vlay p kf STK σ) pW))
      (RelCT.exists_ fun σ => by
        obtain ⟨m1, m2, m3⟩ := invW_m hF (STK := STK) (σ := σ)
        exact ip_tr (t := nttInv) hP.invNtt hS ⟨m1, m2, show ix Reg.s11 ∈ vWb by decide,
          show ix Reg.s11 ∈ vWb by decide, m3, by valsep, by valsep⟩ fun x y ⟨T, a, b⟩ => ⟨T.1, T.2.1, T.2.2, a, b⟩)
      fun σ₁ _ _ _ _ _ pub ⟨_, _, _, _, h₁, w₁⟩ ⟨_, _, _, _, h₂, w₂⟩ => ?_
    have w₂' : Reduced _ (lpa (vlay p kf STK _) pW) := w₂.1
    rw [← vlay_pub pub] at w₂'
    exact ⟨σ₁, vc_twoL pub h₁.vc h₂.vc, w₁.1, w₂'⟩

/-! ## `w′₁[r]`, packed to `B` -/

omit hP hS in
theorem uh_m {σ : State} : UhOk (vlay p kf STK σ) vWb (pH r) pW p.γ₂ pW1 := by
  have hk := hF.k
  exact ⟨⟨vptr_ok rfl (by vlt hF), by vsep hF⟩, ⟨vptr_ok rfl (by vlt hF), by vsep hF⟩, ⟨vptr_ok rfl (by vlt hF), by vsep hF⟩, show ix Reg.s11 ∈ vWb by decide, by vsep hF,
    by vsep hF, hF.g2.1, hF.g2.2, by valsep, by valsep, by valsep⟩

omit hP hF hS in
theorem hint_row {σ : State} {m : Mem} {h : List (Vector Bool n)}
    (hh : HintIs m ((vlay p kf STK σ).A 0 (oP 0)) p.k h) :
    (Proof.MlDsa.hintAt m (lpa (vlay p kf STK σ) (pH r)) 1).headD (Vector.replicate n false) =
      h.getD r (Vector.replicate n false) := by
  have e : lpa (vlay p kf STK σ) (pH r) = (vlay p kf STK σ).A 0 (oP 0) + BitVec.ofNat 64 (1024 * r) := by
    show (vlay p kf STK σ).A 0 (oP r) = _
    simp only [Lay.A, BitVec.add_assoc, ← BitVec.ofNat_add, show oP 0 + 1024 * r = oP r by simp only [oP]]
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
    refine uh_ok hP.useHint hk5.vc.site hS (uh_m hF hr) hw.1 fun s' k' hb =>
      ⟨A', cc, h, R, hk5.keep hF k' (by k5chks hF (Nat.le_of_lt hr) (Nat.zero_le _)), ?_⟩
    have e : polyAt s.mem (lpa (vlay p kf STK σ) pW) = _ := hw.2
    rw [e, hint_row hr hk5.hint] at hb
    exact hb
  · unfold useHintAt
    refine rel_of (Q := fun x y => ∃ σ, Two (vlay p kf STK σ) vWb STK x y ∧
      Reduced x.mem (lpa (vlay p kf STK σ) pW) ∧ Reduced y.mem (lpa (vlay p kf STK σ) pW))
      (RelCT.exists_ fun σ => uh_tr hP.useHint hS (uh_m hF (σ := σ) hr)
        fun x y ⟨T, a, b⟩ => ⟨T.1, T.2.1, T.2.2, a, b⟩)
      fun σ₁ _ _ _ _ _ pub ⟨_, _, _, _, h₁, w₁⟩ ⟨_, _, _, _, h₂, w₂⟩ => ?_
    have w₂' : Reduced _ (lpa (vlay p kf STK _) pW) := w₂.1
    rw [← vlay_pub pub] at w₂'
    exact ⟨σ₁, vc_twoL pub h₁.vc h₂.vc, w₁.1, w₂'⟩

omit hP hS in
theorem sbpW_m {σ : State} : SbpOk (vlay p kf STK σ) vWb pW1 (w1Max p) (sc (oB + w1Len p * r)) (w1Len p) := by
  have hk := hF.k
  rcases hF.w1l with e | ⟨e, _⟩ <;>
  exact ⟨⟨vptr_ok rfl (by vlt hF), by vsep hF⟩, ⟨vptr_ok rfl (by simp only [e]; vlt hF), by vsep hF [e]⟩, show ix Reg.s11 ∈ vWb by decide, by vsep hF [e],
    hF.sbp.1, hF.sbp.2.1, by valsep⟩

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
    refine sbp_ok hP.simpleBitPack hk5.vc.site hS (sbpW_m hF hr) (w1_bound hF hw) fun s' k' hb =>
      ⟨A', cc, h, R, ?_⟩
    have hk' := hk5.keep hF k' (by
      have : w1Len p * r + w1Len p ≤ p.k * w1Len p := by
        rw [← Nat.mul_succ, Nat.mul_comm p.k]; exact Nat.mul_le_mul_left _ hr
      k5chks hF (Nat.le_of_lt hr) (Nat.zero_le _))
    refine ⟨⟨hk'.vc, hk'.hh, hk'.hint, hk'.rho, fun _ _ h => absurd h (Nat.not_lt_zero _), hk'.z, hk'.c,
      fun r' hr' => ?_⟩, hk'.s4, hk'.gd.next⟩
    rcases (by omega_using [hr'] : r' < r ∨ r' = r) with hr' | rfl
    · exact hk'.rows r' hr'
    · show bytesAt s'.mem (lpa (vlay p kf STK σ) (sc (oB + w1Len p * r'))) (w1Len p) = _
      rw [hb]
      exact congrArg (simpleBitPack · (w1Max p)) hw
  · unfold sbpAt
    refine rel_of (Q := fun x y => ∃ σ, Two (vlay p kf STK σ) vWb STK x y ∧
      (∀ i < n, (coeffAt x.mem (lpa (vlay p kf STK σ) pW1) i).toNat ≤ w1Max p) ∧
      (∀ i < n, (coeffAt y.mem (lpa (vlay p kf STK σ) pW1) i).toNat ≤ w1Max p))
      (RelCT.exists_ fun σ => sbp_tr hP.simpleBitPack hS (sbpW_m hF (σ := σ) hr)
        fun x y ⟨T, a, b⟩ => ⟨T.1, T.2.1, T.2.2, a, b⟩)
      fun σ₁ _ _ _ _ _ pub ⟨_, _, _, _, h₁, w₁⟩ ⟨_, _, _, _, h₂, w₂⟩ => ?_
    have w₂' : ∀ i < n, (coeffAt _ (lpa (vlay p kf STK _) pW1) i).toNat ≤ w1Max p := w1_bound hF w₂
    rw [← vlay_pub pub] at w₂'
    exact ⟨σ₁, vc_twoL pub h₁.vc h₂.vc, w1_bound hF w₁, w₂'⟩

theorem row_piece : VPiece p kf STK (KX p kf STK p.ℓ true r) (KX p kf STK p.ℓ true (r + 1)) (row P p r) :=
  (aRow_piece hP hF hS hr).seq <| (dot_piece hP hF hS hr).seq ((mulT_piece hP hF hS hr).seq
    (back_piece.seq ((subW_piece hP hF hS hr).seq ((invW_piece hP hF hS hr).seq
      ((uh_piece hP hF hS hr).seq (sbpW_piece hP hF hS hr))))))

end

end VG.Proof.MlDsa.RISCV64.Verify
