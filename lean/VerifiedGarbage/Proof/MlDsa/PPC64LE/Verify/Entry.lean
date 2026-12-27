module
-- separate module: its proofs, generic over the kernel, build in parallel with those of the primitives, which `Inst` also imports

public import VerifiedGarbage.Proof.MlDsa.PPC64LE.Verify.Top
import VerifiedGarbage.Proof.MlDsa.KeyGen.Leak
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.MlDsa.Verify.Mem
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.PPC64LE.RegUpd
import VerifiedGarbage.Proof.Framework.PPC64LE.Exec
import VerifiedGarbage.Proof.Framework.PPC64LE.Step
import VerifiedGarbage.Proof.Framework.PPC64LE.StackScratch

/-!
# ML-DSA verification on PPC64LE: the entries

`verifyEntry p name code kf` (`Impl/MlDsa/PPC64LE/PreparedKey/Entry.lean`)
calls the kernel `code`, `vg_mldsa*_verify_with_rows`
(`verifyWithRowsContract`): with no rows (`vg_mldsa*_verify`, against
`verifyContract`, `verify_entry_verified`), or with those of a matrix key
(`vg_mldsa*_verify_prepared_matrix`, against `matrixVerifyContract`,
`matrix_entry_verified`), which returns 0 without the call if the key's flag
says that it has none: such a key verifies nothing
(`Verify.verifyMu_ne_flag`). Both have a key of a form
`kf` at `r3` and are otherwise the same (`EPre`); the kernel's precondition
holds of its entry state (`cs_kpre`), the bytes of the inputs are those our
caller gave (the entry's frame is on the stack), and the result is the
kernel's (`entryV_wp`). Two runs leak the same if their entry states agree on
what the contract makes public (`entryV_tr`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.PPC64LE.Verify

open VG VG.PPC64LE VG.Proof.MlKem.PPC64LE
open VG.Proof.MlDsa.PPC64LE (eSt eSt_gpr eSt_mem MvOk entryCode entry_wp entry_tr)
open VG.Proof.MlDsa.PPC64LE.KeyGen (reg)
open VG.Impl.MlDsa.PPC64LE.Verify
open VG.Impl.MlDsa (KeyForm)
open VG.Impl.MlDsa.PPC64LE
open VG.Impl.MlDsa.PPC64LE.PreparedKey (rowArgs rowBytes)
open VG.Spec.MlDsa
open VG.Spec.Sha3 (bytesAt)

/-- The precondition of the entry for a key of the form `kf`. -/
structure EPre (p : Params) (kf : KeyForm) (K : Nat) (σ : State) : Prop where
  stk : K ≤ σ.sp.toNat
  rd : σ.rd = [reg (vPk σ) (keySize p p.pkLen kf), reg (vMu σ) 64, reg (vSg σ) p.sigLen]
  wr : σ.wr = [reg (vScr σ) (scrLen p kf)]
  d_pc : (reg (vPk σ) (keySize p p.pkLen kf)).Disjoint (reg (vScr σ) (scrLen p kf))
  d_mc : (reg (vMu σ) 64).Disjoint (reg (vScr σ) (scrLen p kf))
  d_sc : (reg (vSg σ) p.sigLen).Disjoint (reg (vScr σ) (scrLen p kf))
  b_p : (below σ.sp K).Disjoint (reg (vPk σ) (keySize p p.pkLen kf))
  b_m : (below σ.sp K).Disjoint (reg (vMu σ) 64)
  b_s : (below σ.sp K).Disjoint (reg (vSg σ) p.sigLen)
  b_c : (below σ.sp K).Disjoint (reg (vScr σ) (scrLen p kf))
  f_p : (vPk σ).toNat + keySize p p.pkLen kf ≤ 2 ^ 64
  f_m : (vMu σ).toNat + 64 ≤ 2 ^ 64
  f_s : (vSg σ).toNat + p.sigLen ≤ 2 ^ 64
  f_c : (vScr σ).toNat + scrLen p kf ≤ 2 ^ 64
  key : PublicHolds p kf σ.mem (vPk σ)

theorem epre_verify {p : Params} {k : Nat} {σ : State} (h : (verifyContract p PPC64LE.abi (k + 1)).pre σ) :
    EPre p .encoded (k + 1) σ := by
  sig_pre [verifyContract, verifySig, PPC64LE.abi, PPC64LE.argRegs] at h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, -, -, -, -, h10, h11, h12, h13⟩ := h
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, trivial⟩

theorem epre_matrix {p : Params} {k : Nat} {σ : State} (h : (matrixVerifyContract p PPC64LE.abi (k + 1)).pre σ) :
    EPre p .matrix (k + 1) σ := by
  sig_pre [matrixVerifyContract, matrixVerifySig, PPC64LE.abi, PPC64LE.argRegs] at h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, -, -, -, -, h10, h11, h12, h13, h14⟩ := h
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩

theorem kpre_to {p : Params} {kf : KeyForm} {k : Nat} {σ : State} (h : KPre p kf (k + 1) σ) :
    (Proof.MlDsa.verifyWithRowsContract p PPC64LE.abi (k + 1) kf).pre σ := by
  sig_pre [Proof.MlDsa.verifyWithRowsContract, Proof.MlDsa.verifyWithRowsSig, Spec.MlDsa.verifySig, PPC64LE.abi,
    PPC64LE.argRegs]
  exact ⟨h.stk, h.rd, h.wr, h.d_pc, h.d_mc, h.d_sc, h.d_cx, h.b_p, h.b_m, h.b_s, h.b_c, h.b_x, h.l_p, h.l_m, h.l_s,
    h.l_c, h.l_x, h.f_p, h.f_m, h.f_s, h.f_c, h.f_x, h.rows, h.key⟩

/-! ## The call -/

theorem regs78 : ArgRegs .r7 .r8 := ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

section
variable (p : Params) (kf : KeyForm)

/-- The rows' pointer and length that the kernel is given. -/
abbrev eRows (σ : State) : Addr := vPk σ + BitVec.ofNat 64 (rowsOff p.pkLen kf)
abbrev eLen (σ : State) : BitVec 64 := rowsLen p (flagOf p.pkLen kf σ)

/-- The regions the kernel is given. -/
abbrev rdC (σ : State) : List Region :=
  [reg (vPk σ) p.pkLen, reg (vMu σ) 64, reg (vSg σ) p.sigLen, reg (eRows p kf σ) (eLen p kf σ).toNat]
abbrev wrC (σ : State) : List Region := [reg (vScr σ) (scrLen p kf)]

/-- The state the kernel starts in. -/
abbrev cs (σ : State) : State := (eF p .r7 .r8 p.pkLen kf (eSt σ)).callEntry.withRegions (rdC p kf σ) (wrC p kf σ)

end

section
variable {p : Params} {kf : KeyForm}

theorem cs_gpr (σ : State) {r : Reg} (h0 : r ≠ .r0) (h7 : r ≠ .r7) (h8 : r ≠ .r8) (h10 : r ≠ .r10) (h11 : r ≠ .r11)
    (h12 : r ≠ .r12) : (cs p kf σ).gpr r = σ.gpr r := by
  rw [State.withRegions_gpr, State.callEntry_gpr _ (by simp [linkRegs, h0, h11, h12]),
    eF_gpr _ _ h7 h8 h10, eSt_gpr _ h0]

theorem cs_r7 (σ : State) : (cs p kf σ).gpr .r7 = eRows p kf σ := by
  rw [State.withRegions_gpr, State.callEntry_gpr _ (by decide), eF_cp regs78, eSt_gpr _ (by decide)]

theorem cs_r8 (σ : State) : (cs p kf σ).gpr .r8 = rowsLen p (flagOf p.pkLen kf (eSt σ)) := by
  rw [State.withRegions_gpr, State.callEntry_gpr _ (by decide), eF_cl]

theorem cs_sp (σ : State) : (cs p kf σ).sp = σ.sp - 48 := (eF_ok regs78 kf).sp _

theorem cs_mem_eq (σ : State) : (cs p kf σ).mem = (eSt σ).mem := (eF_ok regs78 kf).mem _

theorem cs_mem (σ : State) : Frame [below σ.sp 48] σ.mem (cs p kf σ).mem := by rw [cs_mem_eq]; exact eSt_mem σ

end

section
variable {p : Params} {kf : KeyForm} {K : Nat} {σ : State} (h : EPre p kf (K + 1 + 48) σ) (hE : EFacts p p.pkLen)
include h

theorem EPre.fit : K + 1 + 48 < 2 ^ 64 := by have := h.stk; have := σ.sp.isLt; omega_arith

theorem EPre.b48 : Region.Sub (below σ.sp 48) (below σ.sp (K + 1 + 48)) := below_sub (by omega_using []) h.fit

theorem EPre.bK : Region.Sub (below (σ.sp - 48) (K + 1)) (below σ.sp (K + 1 + 48)) := by
  intro x hx
  simp only [Region.Contains] at hx ⊢
  have := h.fit; have := h.stk
  bv_omega

/-- Bytes apart from the stack are as on entry, for the kernel. -/
theorem EPre.bytes {a : Addr} {l : Nat} (hd : (below σ.sp (K + 1 + 48)).Disjoint (reg a l)) (hl : l ≤ 2 ^ 64) :
    bytesAt (cs p kf σ).mem a l = bytesAt σ.mem a l :=
  Proof.MlKem.bytesAt_frame (cs_mem σ) (fun r hr => by
    rw [List.mem_singleton] at hr; subst hr
    exact (hd.sub_left h.b48).symm) hl

theorem EPre.d48 : (below σ.sp 48).Disjoint (reg (vPk σ) (keySize p p.pkLen kf)) := h.b_p.sub_left h.b48

/-- The rows' length that the kernel is given. -/
theorem EPre.r8 : (cs p kf σ).gpr .r8 = eLen p kf σ := by rw [cs_r8, flag_eSt (p := p) h.f_p h.d48]

omit h in
theorem EPre.subK : Region.Sub (reg (vPk σ) p.pkLen) (reg (vPk σ) (keySize p p.pkLen kf)) := by
  have := Offset.sub_base (vPk σ) (d := 0) (n := p.pkLen) (k := keySize p p.pkLen kf)
    (by rw [Nat.zero_add]; exact len_le_size p p.pkLen kf)
  rwa [BitVec.add_zero] at this

include hE in
theorem EPre.subX : Region.Sub (reg (eRows p kf σ) (eLen p kf σ).toNat) (reg (vPk σ) (keySize p p.pkLen kf)) :=
  Offset.sub_base _ (rows_in hE h.key)

theorem EPre.inputs : pkOf p (cs p kf σ) = pkOf p σ ∧ muOf (cs p kf σ) = muOf σ ∧
    sgOf p (cs p kf σ) = sgOf p σ := by
  simp only [pkOf, muOf, sgOf, vPk, vMu, vSg, cs_gpr σ (r := .r3) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide), cs_gpr σ (r := .r4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    cs_gpr σ (r := .r5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  exact ⟨h.bytes (h.b_p.sub_right (EPre.subK)) (by have := h.f_p; have := len_le_size p p.pkLen kf; omega_arith),
    h.bytes h.b_m (by decide),
    h.bytes h.b_s (by have := h.f_s; simp only [vSg] at this; omega_using [this])⟩

include hE in
/-- The kernel's precondition holds of the state it starts in. -/
theorem cs_kpre (hz : kf = .matrix → flagOf p.pkLen kf σ ≠ 0) : KPre p kf (K + 1) (cs p kf σ) := by
  have e3 := cs_gpr (p := p) (kf := kf) σ (r := .r3) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
  have e4 := cs_gpr (p := p) (kf := kf) σ (r := .r4) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
  have e5 := cs_gpr (p := p) (kf := kf) σ (r := .r5) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
  have e6 := cs_gpr (p := p) (kf := kf) σ (r := .r6) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
  have e7 : (cs p kf σ).gpr .r7 = eRows p kf σ := cs_r7 σ
  have e8 : (cs p kf σ).gpr .r8 = eLen p kf σ := h.r8
  have sK : Region.Sub (reg (vPk σ) p.pkLen) (reg (vPk σ) (keySize p p.pkLen kf)) := EPre.subK
  have sX : Region.Sub (reg (eRows p kf σ) (eLen p kf σ).toNat) (reg (vPk σ) (keySize p p.pkLen kf)) :=
    h.subX hE
  have fk := h.f_p
  have fl := len_le_size p p.pkLen kf
  have bK := h.bK
  have fx : (eRows p kf σ).toNat + (eLen p kf σ).toNat ≤ 2 ^ 64 := by
    have := rows_in hE h.key
    have fk : (vPk σ).toNat + keySize p p.pkLen kf ≤ 2 ^ 64 := fk
    have a := Nat.mod_le ((vPk σ).toNat + rowsOff p.pkLen kf % 2 ^ 64) (2 ^ 64)
    have b := Nat.mod_le (rowsOff p.pkLen kf) (2 ^ 64)
    unfold eRows eLen
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega_using [this, a, b, fk]
  have hrows : RowsHeld p (pkDecode p (pkOf p (cs p kf σ))).1 (preparedPublicPolys p (pkOf p (cs p kf σ)))
      (cs p kf σ).mem (eRows p kf σ) (eLen p kf σ) := by
    rw [h.inputs.1, cs_mem_eq]
    exact rows_held hE h.f_p h.d48 h.key
  obtain lS : Region.Sub (⟨σ.sp - 48 + 16, 8⟩ : Region) (below σ.sp (K + 1 + 48)) :=
    slot_sub_below σ.sp (b := 48) (by decide) (by omega_using [])
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [vPk, vMu, vSg, vScr, e3, e4, e5, e6, e7, e8, cs_sp] at *
  · have := h.stk; have := h.fit; bv_omega
  · rfl
  · rfl
  · exact h.d_pc.sub_left sK
  · exact h.d_mc
  · exact h.d_sc
  · exact (h.d_pc.sub_left sX).symm
  · exact (h.b_p.sub_left bK).sub_right sK
  · exact h.b_m.sub_left bK
  · exact h.b_s.sub_left bK
  · exact h.b_c.sub_left bK
  · exact (h.b_p.sub_left bK).sub_right sX
  · exact (h.b_p.sub_left lS).sub_right sK
  · exact h.b_m.sub_left lS
  · exact h.b_s.sub_left lS
  · exact h.b_c.sub_left lS
  · exact (h.b_p.sub_left lS).sub_right sX
  · omega_using [fl, fk]
  · exact h.f_m
  · exact h.f_s
  · exact h.f_c
  · exact fx
  · exact hrows
  · exact fun e => rowsLen_ne hE h.key (hz e)

end

/-! ## The entries -/

section
variable {p : Params} {kf : KeyForm} {K : Nat} {name : String} {code : Prog isa}
  (hv : KernelOk code (Proof.MlDsa.verifyWithRowsContract p PPC64LE.abi (K + 1) kf))
  (hd : sdepth code ≤ K + 1) (hK : K + 1 + 48 < 2 ^ 64) (hE : EFacts p p.pkLen)
include hv hd hK hE

omit hv hd hK hE in
theorem EPre.hd96 {σ : State} (h : EPre p kf (K + 1 + 48) σ) :
    ∀ R ∈ σ.wr, Region.Disjoint ⟨σ.sp - 48 + 32, 16⟩ R := fun R hR => by
  have hs : Region.Sub ⟨σ.sp - 48 + 32, 16⟩ (below σ.sp (K + 1 + 48)) := by
    intro x hx
    simp only [Region.Contains] at hx ⊢
    have := h.fit; have := h.stk
    bv_omega
  rw [h.wr] at hR
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hR
  rcases hR with rfl
  exact h.b_c.sub_left hs

omit hv hd hK in
theorem EPre.covers {σ : State} (h : EPre p kf (K + 1 + 48) σ) :
    Covers (rdC p kf σ ++ wrC p kf σ) (σ.rd ++ σ.wr) ∧ Covers (wrC p kf σ) σ.wr := by
  rw [h.rd, h.wr]
  refine ⟨Covers.of_sub fun r hr => ?_, Covers.of_sub fun r hr => ?_⟩
  · simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact ⟨reg (vPk σ) (keySize p p.pkLen kf), by simp, 0, by simp, by simpa using len_le_size p p.pkLen kf⟩
    · exact ⟨reg (vMu σ) 64, by simp, 0, by simp, by simp⟩
    · exact ⟨reg (vSg σ) p.sigLen, by simp, 0, by simp, by simp⟩
    · exact ⟨reg (vPk σ) (keySize p p.pkLen kf), by simp, rowsOff p.pkLen kf, rfl, rows_in hE h.key⟩
    · exact ⟨reg (vScr σ) (scrLen p kf), by simp, 0, by simp, by simp⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl
    exact ⟨reg (vScr σ) (scrLen p kf), by simp, 0, by simp, by simp⟩

/-- An entry: the kernel's result, from the inputs our caller gave. -/
theorem entryV_wp {σ : State} (h : EPre p kf (K + 1 + 48) σ) (hz : kf = .matrix → flagOf p.pkLen kf σ ≠ 0) :
    WP isa (entryCode (rowArgs p .r7 .r8 p.pkLen kf) name code) σ fun s' => PPC64LE.target.abiPreserved σ s' ∧
      (((s'.gpr .r3).setWidth 32 = 1 ∧ ∃ b, vv p σ b = some true) ∨
        ((s'.gpr .r3).setWidth 32 = 0 ∧ vv p σ minBounds ≠ some true)) := by
  obtain ⟨cv, cw⟩ := h.covers hE
  refine entry_wp (name := name) (F := eF p .r7 .r8 p.pkLen kf) (R := fun _ r => (r.setWidth 32 = 1 ∧ ∃ b, vv p σ b = some true) ∨
      (r.setWidth 32 = 0 ∧ vv p σ minBounds ≠ some true)) hv.1 (by omega_using [hd, hK]) (eF_ok regs78 kf)
    (rowArgs_ok regs78 hE kf _ (flag_in (p := p) (by rw [eSt_rd, h.rd]; simp) h.f_p)) (by have := h.stk; omega_using [this]) h.hd96
    (kpre_to (cs_kpre h hE hz)) cv cw (fun s' hq => ?_)
    fun _ _ _ _ h => h
  have q := hq
  generalize hτ : cs p kf σ = τ at q
  sig_post [Proof.MlDsa.verifyWithRowsContract, Proof.MlDsa.verifyWithRowsSig, Spec.MlDsa.verifySig, PPC64LE.abi,
    PPC64LE.argRegs] at q
  subst hτ
  obtain ⟨k₁, m₁, r₁⟩ := h.inputs
  simp only [vv]
  rw [← k₁, ← m₁, ← r₁]
  exact q

/-- Two runs of an entry leak the same if their entry states agree on the
inputs' leakage, the pointers and the stack pointer. -/
theorem entryV_tr {P : State → State → Prop}
    (hP : ∀ x y, P x y → EPre p kf (K + 1 + 48) x ∧ EPre p kf (K + 1 + 48) y ∧
      (kf = .matrix → flagOf p.pkLen kf x ≠ 0) ∧ x.sp = y.sp ∧
      (∀ r ∈ [Reg.r3, .r4, .r5, .r6], x.gpr r = y.gpr r) ∧
      flagOf p.pkLen kf x = flagOf p.pkLen kf y ∧
      leakBytes (pkOf p x ++ muOf x ++ sgOf p x) =
        leakBytes (pkOf p y ++ muOf y ++ sgOf p y)) :
    RelCT isa P (entryCode (rowArgs p .r7 .r8 p.pkLen kf) name code) fun _ _ => True := by
  have hside : ∀ x : State, (∃ y, P x y ∨ P y x) → EPre p kf (K + 1 + 48) x ∧
      (kf = .matrix → flagOf p.pkLen kf x ≠ 0) := fun x ⟨y, h⟩ => by
    rcases h with h | h
    · exact ⟨(hP x y h).1, (hP x y h).2.2.1⟩
    · obtain ⟨-, a, hz, -, -, e, -⟩ := hP y x h
      exact ⟨a, e ▸ hz⟩
  refine entry_tr (name := name) (F := eF p .r7 .r8 p.pkLen kf) (rd := rdC p kf) (wr := wrC p kf) hv.1
    (by omega_using [hd, hK]) (eF_ok regs78 kf) hv.2
    (fun x h => rowArgs_ok regs78 hE kf _ (flag_in (p := p) (by rw [eSt_rd, (hside x h).1.rd]; simp) (hside x h).1.f_p))
    (rowArgs_tr kf fun u v ⟨x, y, h, eu, ev⟩ => by
      subst eu ev; rw [eSt_gpr _ (by decide), eSt_gpr _ (by decide)]; exact (hP x y h).2.2.2.2.1 _ (by simp))
    (fun x y h => (hP x y h).2.2.2.1) (fun x hx => ?_) (fun x y hxy => ?_)
  · obtain ⟨hx, hz⟩ := hside x hx
    obtain ⟨cv, cw⟩ := hx.covers hE
    exact ⟨by have := hx.stk; omega_using [this], hx.hd96,
      kpre_to (cs_kpre hx hE hz), cv, cw⟩
  · obtain ⟨hx, hy, -, hsp, hreg, hfl, hlk⟩ := hP x y hxy
    have g : ∀ {r : Reg}, r ∈ [Reg.r3, .r4, .r5, .r6] →
        (cs p kf x).gpr r = (cs p kf y).gpr r := fun {r} hr => by
      have : r ≠ .r0 ∧ r ≠ .r7 ∧ r ≠ .r8 ∧ r ≠ .r10 ∧ r ≠ .r11 ∧ r ≠ .r12 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl <;> decide
      rw [cs_gpr x this.1 this.2.1 this.2.2.1 this.2.2.2.1 this.2.2.2.2.1 this.2.2.2.2.2,
        cs_gpr y this.1 this.2.1 this.2.2.1 this.2.2.2.1 this.2.2.2.2.1 this.2.2.2.2.2, hreg r hr]
    obtain ⟨k₁, m₁, r₁⟩ := hx.inputs
    obtain ⟨k₂, m₂, r₂⟩ := hy.inputs
    have e7 : (cs p kf x).gpr .r7 = (cs p kf y).gpr .r7 := by
      rw [cs_r7, cs_r7]; unfold eRows; rw [show vPk x = vPk y from hreg .r3 (by simp)]
    have e8 : (cs p kf x).gpr .r8 = (cs p kf y).gpr .r8 := by rw [hx.r8, hy.r8]; unfold eLen; rw [hfl]
    have esp : (cs p kf x).sp = (cs p kf y).sp := by rw [cs_sp, cs_sp, hsp]
    have elk : leakBytes (pkOf p (cs p kf x) ++ muOf (cs p kf x) ++
        sgOf p (cs p kf x)) = leakBytes (pkOf p (cs p kf y) ++
        muOf (cs p kf y) ++ sgOf p (cs p kf y)) := by
      rw [k₁, m₁, r₁, k₂, m₂, r₂]; exact hlk
    have g3 := g (r := .r3) (by simp)
    have g4 := g (r := .r4) (by simp)
    have g5 := g (r := .r5) (by simp)
    have g6 := g (r := .r6) (by simp)
    show (Proof.MlDsa.verifyWithRowsContract p PPC64LE.abi (K + 1) kf).pub (cs p kf x) (cs p kf y)
    simp only [pkOf, muOf, sgOf, vPk, vMu, vSg] at elk
    generalize cs p kf x = X' at *
    generalize cs p kf y = Y' at *
    sig_pub [Proof.MlDsa.verifyWithRowsContract, Proof.MlDsa.verifyWithRowsSig, Spec.MlDsa.verifySig,
      PPC64LE.abi, PPC64LE.argRegs]
    exact ⟨esp, elk, g3, g4, g5, g6, e7, e8⟩

end

/-! ## `vg_mldsa*_verify` and `vg_mldsa*_verify_prepared_matrix` -/

/-- A state that satisfies `verifyContract`'s precondition, for the contract's satisfiability. -/
def verifySat (p : Params) : State where
  gpr r := match r with
    | .r3 => 0x1000 | .r4 => 0x2000 | .r5 => 0x3000 | .r6 => 0x10000 | _ => 0
  lr := 0
  sp := 0x80000
  mem _ := 0
  rd := [⟨0x1000, p.pkLen⟩, ⟨0x2000, 64⟩, ⟨0x3000, p.sigLen⟩]
  wr := [⟨0x10000, scrLen p .encoded⟩]

section
variable {p : Params} {K : Nat} {name : String} {code : Prog isa}

/-- `vg_mldsa*_verify`: the kernel with no rows. -/
theorem verify_entry_verified (hv : KernelOk code (Proof.MlDsa.verifyWithRowsContract p PPC64LE.abi (K + 1)))
    (hd : sdepth code ≤ K + 1) (hK : K + 1 + 48 < 2 ^ 64) (hE : EFacts p p.pkLen)
    (hsat : ∃ s, (verifyContract p PPC64LE.abi (K + 1 + 48)).pre s) :
    Verified PPC64LE.target (PreparedKey.verifyEntry p name code .encoded) (verifyContract p PPC64LE.abi (K + 1 + 48)) := by
  have hE' (σ : State) (h : (verifyContract p PPC64LE.abi (K + 1 + 48)).pre σ) : EPre p .encoded (K + 1 + 48) σ :=
    epre_verify (k := K + 48) h
  refine ⟨fun σ hs => ?_, fun s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hpub e₁ e₂ => ?_, hsat⟩
  · refine WP.mono (entryV_wp (name := name) hv hd hK hE (hE' σ hs) nofun) fun s' ⟨ha, hq⟩ => ⟨ha, ?_⟩
    sig_post [verifyContract, verifySig, PPC64LE.abi, PPC64LE.argRegs]
    exact hq
  · refine (entryV_tr (name := name) (kf := .encoded) hv hd hK hE
      (P := fun x y => (verifyContract p PPC64LE.abi (K + 1 + 48)).pre x ∧
        (verifyContract p PPC64LE.abi (K + 1 + 48)).pre y ∧ (verifyContract p PPC64LE.abi (K + 1 + 48)).pub x y)
      (fun x y ⟨a, b, c⟩ => ?_) s₁ s₂ t₁ t₂ s₁' s₂' ⟨h₁, h₂, hpub⟩ e₁ e₂).1
    sig_pub [verifyContract, verifySig, PPC64LE.abi, PPC64LE.argRegs] at c
    obtain ⟨hsp, hl, h3, h4, h5, h6⟩ := c
    refine ⟨hE' x a, hE' y b, nofun, hsp, fun r hr => ?_, rfl, hl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    exacts [h3, h4, h5, h6]

/-- The state once a matrix key's flag is in `r8`. -/
abbrev flagSt (p : Params) (σ : State) : State := σ.write .r8 (flagOf p.pkLen .matrix σ)

/-- The precondition does not mention `r8`. -/
theorem EPre.flag {σ : State} (h : EPre p .matrix K σ) : EPre p .matrix K (flagSt p σ) :=
  ⟨h.stk, h.rd, h.wr, h.d_pc, h.d_mc, h.d_sc, h.b_p, h.b_m, h.b_s, h.b_c, h.f_p, h.f_m, h.f_s, h.f_c, h.key⟩

theorem flag_ok (hE : EFacts p p.pkLen) {σ : State} (h : EPre p .matrix K σ) :
    WP isa (.block [.load .d .r8 .r3 p.pkLen]) σ (· = flagSt p σ) :=
  WP.cons (exec_load_d (by decide) hE.l
    ⟨reg (vPk σ) (keySize p p.pkLen .matrix), by rw [h.rd]; simp, flag_contains (p := p) h.f_p⟩) (WP.block_nil rfl)

/-- `vg_mldsa*_verify_prepared_matrix`: the kernel with the rows of a public matrix key, if it has them. -/
theorem matrix_entry_verified
    (hv : KernelOk code (Proof.MlDsa.verifyWithRowsContract p PPC64LE.abi (K + 1) .matrix))
    (hd : sdepth code ≤ K + 1) (hK : K + 1 + 48 < 2 ^ 64) (hE : EFacts p p.pkLen)
    (hsat : ∃ s, (matrixVerifyContract p PPC64LE.abi (K + 1 + 48)).pre s) :
    Verified PPC64LE.target (PreparedKey.verifyEntry p name code .matrix) (matrixVerifyContract p PPC64LE.abi (K + 1 + 48)) := by
  have hE' (σ : State) (h : (matrixVerifyContract p PPC64LE.abi (K + 1 + 48)).pre σ) : EPre p .matrix (K + 1 + 48) σ :=
    epre_matrix (k := K + 48) h
  have hb (σ : State) : isa.eval (.nonzero .d .r8) (flagSt p σ) = some (flagOf p.pkLen .matrix σ != 0) := by
    rw [eval_nonzero, RegUpd.gpr_write_self]
  refine ⟨fun σ hs => ?_, fun s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hpub e₁ e₂ => ?_, hsat⟩
  · have h := hE' σ hs
    refine WP.seq (WP.mono (flag_ok hE h) fun s₁ e => ?_)
    subst e
    refine WP.ite _ (hb σ) (fun hz => ?_) fun hz => ?_
    · have hz : flagOf p.pkLen .matrix σ ≠ 0 := by simpa using hz
      refine WP.mono (entryV_wp (name := name) hv hd hK hE h.flag fun _ => hz) fun s' ⟨ha, hq⟩ =>
        ⟨⟨fun r hr => (ha.1 r hr).trans (RegUpd.gpr_write_of_ne _ _ fun e => by subst e; simp [preserved] at hr), ha.2⟩, ?_⟩
      sig_post [matrixVerifyContract, matrixVerifySig, PPC64LE.abi, PPC64LE.argRegs]
      exact hq
    · have hz : flagOf p.pkLen .matrix σ = 0 := by simpa using hz
      refine WP.cons (exec_li (by decide)) (WP.block_nil ⟨⟨fun r hr => ?_, rfl, rfl⟩, ?_⟩)
      · rw [RegUpd.gpr_write_of_ne _ _ (fun e => by subst e; simp [preserved] at hr),
          RegUpd.gpr_write_of_ne _ _ (fun e => by subst e; simp [preserved] at hr)]
      · sig_post [matrixVerifyContract, matrixVerifySig, PPC64LE.abi, PPC64LE.argRegs]
        exact .inr ⟨rfl, Proof.MlDsa.Verify.verifyMu_ne_flag h.key hz⟩
  · have hP (x y : State) (h : (matrixVerifyContract p PPC64LE.abi (K + 1 + 48)).pub x y) : x.sp = y.sp ∧
        (∀ r ∈ [Reg.r3, .r4, .r5, .r6], x.gpr r = y.gpr r) ∧ flagOf p.pkLen .matrix x = flagOf p.pkLen .matrix y ∧
        leakBytes (pkOf p x ++ muOf x ++ sgOf p x) = leakBytes (pkOf p y ++ muOf y ++ sgOf p y) := by
      sig_pub [matrixVerifyContract, matrixVerifySig, PPC64LE.abi, PPC64LE.argRegs] at h
      obtain ⟨hsp, hl, h3, h4, h5, h6⟩ := h
      refine ⟨hsp, fun r hr => ?_, (matrixLeak_inj hl).1, (matrixLeak_inj hl).2⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      exacts [h3, h4, h5, h6]
    refine (RelCT.seq (P := fun x y => EPre p .matrix (K + 1 + 48) x ∧ EPre p .matrix (K + 1 + 48) y ∧
        (matrixVerifyContract p PPC64LE.abi (K + 1 + 48)).pub x y)
      (RelCT.wpDep (F := fun x x' : State => x' = flagSt p x)
        (relct_load (by rfl) fun x y ⟨_, _, c⟩ => (hP x y c).2.1 _ (by simp))
        fun x y ⟨a, b, _⟩ => ⟨flag_ok hE a, flag_ok hE b⟩)
      (RelCT.ite (fun x' y' ⟨_, x, y, ⟨_, _, c⟩, ex, ey⟩ => by
          subst ex ey; rw [hb, hb, (hP x y c).2.2.1])
        (entryV_tr (name := name) (kf := .matrix) hv hd hK hE fun x' y' ⟨⟨_, x, y, ⟨a, b, c⟩, ex, ey⟩, hz⟩ => by
          subst ex ey
          rw [hb] at hz
          have hz : flagOf p.pkLen .matrix x ≠ 0 := by simpa using hz
          obtain ⟨hsp, hr, hf, hl⟩ := hP x y c
          refine ⟨a.flag, b.flag, fun _ => hz, hsp, fun r h => ?_, hf, hl⟩
          have h8 : r ≠ .r8 := fun e => by subst e; simp at h
          rw [RegUpd.gpr_write_of_ne _ _ h8, RegUpd.gpr_write_of_ne _ _ h8]; exact hr r h)
        (VG.Proof.Sha3.PPC64LE.Pieces.relct_noMem rfl)) s₁ s₂ t₁ t₂ s₁' s₂' ⟨hE' _ h₁, hE' _ h₂, hpub⟩ e₁ e₂).1

end

end VG.Proof.MlDsa.PPC64LE.Verify
