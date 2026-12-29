module

import VerifiedGarbage.Proof.Framework.Arm.SavedFp
public import VerifiedGarbage.Proof.MlDsa.Arm.Verify.Top
public import VerifiedGarbage.Proof.MlDsa.Arm.Verify.Inst
public import VerifiedGarbage.Proof.Framework.Arm.CallF
public import VerifiedGarbage.Proof.Argon2.Arm.Push
import VerifiedGarbage.Proof.MlDsa.RowsContract
import VerifiedGarbage.Proof.Framework.RelCT
import VerifiedGarbage.Proof.MlDsa.Arm.Message.Layout
public import VerifiedGarbage.Proof.MlDsa.Arm.Sign.Blocks
import VerifiedGarbage.Proof.MlDsa.MatrixKey
import VerifiedGarbage.Proof.Framework.Arm.Steps
import VerifiedGarbage.Proof.Framework.Arm.Frame
import VerifiedGarbage.Proof.Framework.Arm.RelCT
import VerifiedGarbage.Proof.Framework.Arm.RegUpd
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.MdStream.Arm.Common
import VerifiedGarbage.Proof.MlKem.Arm.CallF
import VerifiedGarbage.Proof.MlDsa.Arm.Sign.Call
import VerifiedGarbage.Proof.Framework.Family

/-!
# ML-DSA verification on 32-bit ARM: the entries of the kernel

`vg_mldsa*_verify_with_cache` (`withCache`) is the kernel of `vg_mldsa*_verify`
and of the matrix keys' `vg_mldsa*_verify_prepared_matrix` (`verifyEntry`), which
call it with `cache` 0 or, for a matrix key that has them, where its rows are, in a frame saving `r4` and `lr`, with `lr` kept in `r4` across
the call, and `cache` pushed as its argument on the stack: 16 bytes of stack
above the kernel's 36.

The entries are verified against `verifyE`: `verifyK` without `cache`, for an
encoded key or a matrix key (`KeyForm`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.Arm.Verify

open VG VG.Arm VG.Impl.MlDsa.Arm.Verify
open VG.Proof.MlKem.Arm (regA below)
open VG.Proof.MlDsa.Arm.KeyGen (ldc_eq)
open VG.Proof.MlDsa.Message (Within within_off within_base within_self)
open VG.Proof.MlDsa.Arm.Sign (block_nomem_tr rowsV rowsTo_ok rowsTo_leak flag_01)
open VG.Impl.MlDsa (KeyForm verifyWords)
open VG.Impl.MlDsa.Arm.Sign (rowsTo)
open VG.Spec.MlDsa
open VG.Spec.Sha3 (bytesAt)

/-! ## The contract of the entries -/

/-- The stack the kernel uses. -/
abbrev kernStack : Nat := 36

/-- The stack an entry uses: its frames (16 bytes), and the kernel's. -/
abbrev entryStack : Nat := 52

/-- The value of `cache` an entry passes. -/
abbrev cacheV (p : Params) (kf : KeyForm) (s : State) : BitVec 32 := rowsV p.pkLen kf s.mem (s.gpr .r0)

/-- The precondition of `vg_mldsa*_verify` or `vg_mldsa*_verify_prepared_matrix`
(`pk = r0, mu = r1, sig = r2, scratch = r3`) with `D` bytes of stack:
`verifyContract`'s, for a key in the form `kf`. -/
structure VE (p : Params) (kf : KeyForm) (D : Nat) (s : State) : Prop where
  stk : D ≤ s.sp.toNat
  rd : s.rd = [regA (s.gpr .r0) (keySize p p.pkLen kf), regA (s.gpr .r1) 64, regA (s.gpr .r2) p.sigLen]
  wr : s.wr = [regA (s.gpr .r3) (scrLen p kf)]
  d_pc : (regA (s.gpr .r0) (keySize p p.pkLen kf)).Disjoint (regA (s.gpr .r3) (scrLen p kf))
  d_mc : (regA (s.gpr .r1) 64).Disjoint (regA (s.gpr .r3) (scrLen p kf))
  d_sc : (regA (s.gpr .r2) p.sigLen).Disjoint (regA (s.gpr .r3) (scrLen p kf))
  b_p : (below s D).Disjoint (regA (s.gpr .r0) (keySize p p.pkLen kf))
  b_m : (below s D).Disjoint (regA (s.gpr .r1) 64)
  b_s : (below s D).Disjoint (regA (s.gpr .r2) p.sigLen)
  b_c : (below s D).Disjoint (regA (s.gpr .r3) (scrLen p kf))
  f_p : (s.gpr .r0).toNat + keySize p p.pkLen kf ≤ 2 ^ 32
  f_m : (s.gpr .r1).toNat + 64 ≤ 2 ^ 32
  f_s : (s.gpr .r2).toNat + p.sigLen ≤ 2 ^ 32
  f_c : (s.gpr .r3).toNat + scrLen p kf ≤ 2 ^ 32
  key : PublicHolds p kf s.mem (State.addr (s.gpr .r0))

/-- `vg_mldsa*_verify` or `vg_mldsa*_verify_prepared_matrix` with `D` bytes of stack:
`VE`, `verifyContract`'s result, and its public data. -/
def verifyE (p : Params) (kf : KeyForm) (D : Nat) : Contract isa where
  pre := VE p kf D
  post := (verifyK p kf kernStack).post
  pub s₁ s₂ := s₁.sp = s₂.sp ∧ s₁.gpr .r0 = s₂.gpr .r0 ∧ s₁.gpr .r1 = s₂.gpr .r1 ∧ s₁.gpr .r2 = s₂.gpr .r2 ∧
    s₁.gpr .r3 = s₂.gpr .r3 ∧ pkOf p s₁ = pkOf p s₂ ∧ muOf s₁ = muOf s₂ ∧ sgOf p s₁ = sgOf p s₂ ∧
    keyFlag p.pkLen kf s₁.mem (State.addr (s₁.gpr .r0)) = keyFlag p.pkLen kf s₂.mem (State.addr (s₂.gpr .r0))

theorem matrix_size (p : Params) (len : Nat) : keySize p len .matrix = matrixKeyRows len + rowB p :=
  MatrixKey.bytes_eq p len

/-! ## Before the call -/

/-- The state the kernel is called from, after the push of `σ`'s `r4` and
`lr`: `lr` kept in `r4`, and `cache` in `r12`. -/
structure Mid (p : Params) (kf : KeyForm) (σ s : State) : Prop where
  gpr : ∀ r, r ≠ .r4 → r ≠ .r12 → r ≠ .lr → s.gpr r = σ.gpr r
  r4 : s.gpr .r4 = σ.gpr .lr
  r12 : s.gpr .r12 = cacheV p kf σ
  sp : s.sp = σ.sp - BitVec.ofNat 32 8
  mem : s.mem = (pushed [.r4, .lr] σ).mem
  rd : s.rd = σ.rd
  wr : s.wr = ⟨State.addr (σ.sp - BitVec.ofNat 32 8), 8⟩ :: σ.wr

theorem belowA_eq (sp : BitVec 32) (n : Nat) : belowA sp n = Argon2.Arm.stkR sp n := rfl

/-- The flag of the key, after the push of the entry's frame. -/
theorem pushed_flag {p : Params} {kf : KeyForm} {σ : State} (hpre : VE p kf entryStack σ) {m : Mem}
    (hf : Frame [Argon2.Arm.stkR σ.sp 16] σ.mem m) :
    keyFlag p.pkLen kf m (State.addr (σ.gpr .r0)) = keyFlag p.pkLen kf σ.mem (State.addr (σ.gpr .r0)) :=
  keyFlag_congr (p := p) (VG.Proof.MlKem.bytesAt_frame hf (fun R hR => by
    simp only [List.mem_singleton] at hR; subst hR
    exact hpre.b_p.symm.sub_right (belowA_eq _ _ ▸ Argon2.Arm.stkR_sub (by decide) hpre.stk))
    (by have := hpre.f_p; omega_using [this]))

theorem blockA_ok {p : Params} {kf : KeyForm} {σ : State} (hpre : VE p kf entryStack σ) :
    WP isa (.block (([.mov .r4 (.reg .lr)] : List Instr) ++ rowsTo .r12 .lr p.pkLen kf)) (pushed [.r4, .lr] σ)
      (Mid p kf σ) := by
  have hsp := hpre.stk
  have hσ : 16 ≤ σ.sp.toNat := by simp only [entryStack] at hsp; omega_using [hsp]
  have ef : keyFlag p.pkLen kf (pushed [.r4, .lr] σ).mem (State.addr (σ.gpr .r0)) =
      keyFlag p.pkLen kf σ.mem (State.addr (σ.gpr .r0)) :=
    pushed_flag hpre ((Argon2.Arm.pushed_stk (rs := [.r4, .lr]) (s := σ)
      (by simp only [List.length_cons, List.length_nil]; omega_using [hσ])).sub fun r hr => ⟨_, List.mem_singleton_self _, by
        simp only [List.mem_singleton] at hr; subst hr; exact Argon2.Arm.stkR_sub (by decide) hσ⟩)
  refine VG.Arm.Steps.wp_movr fun s₁ u₁ => ?_
  have e0 : s₁.gpr .r0 = σ.gpr .r0 := by rw [u₁.other _ (by decide), pushed_gpr]
  have em : keyFlag p.pkLen kf s₁.mem (State.addr (s₁.gpr .r0)) = keyFlag p.pkLen kf σ.mem (State.addr (σ.gpr .r0)) := by
    rw [e0, u₁.mem, ef]
  refine WP.mono (rowsTo_ok (by decide) (by decide) (by rw [em]; exact flag_01 hpre.key) (fun hk => ?_) (fun hk => ?_))
    fun s' ⟨g12, g, gm, grd, gwr, gsp⟩ => ?_
  · subst hk
    rw [e0]
    have := MatrixKey.len_le p p.pkLen
    have := hpre.f_p
    simp only [keySize] at this
    omega
  · subst hk
    rw [e0, u₁.rd, pushed_rd, hpre.rd]
    have hc := flag_contains (p := p) (len := p.pkLen) (key := State.addr (σ.gpr .r0)) (by
      have h1 := hpre.f_p
      have h2 : (State.addr (σ.gpr .r0)).toNat = (σ.gpr .r0).toNat := VG.Proof.MlKem.Arm.addr_toNat _
      simp only [keySize] at h1
      omega_using [h1, h2])
    exact ⟨_, List.mem_cons_self .., Nat.le_trans (Nat.add_le_add_left (by decide) _) hc⟩
  · refine ⟨fun r h4 h12 hl => by rw [g r h12 hl, u₁.other r h4, pushed_gpr], ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [g _ (by decide) (by decide), u₁.gpr, pushed_gpr]
    · rw [g12]; unfold cacheV rowsV; rw [em, e0]
    · rw [gsp, u₁.sp, pushed_sp]; rfl
    · rw [gm, u₁.mem]
    · rw [grd, u₁.rd, pushed_rd]
    · rw [gwr, u₁.wr, pushed_wr]; rfl

/-! ## The call -/

/-- The regions the kernel reads: the encoded key, `μ`, the signature, its
argument and the key's rows. -/
def kRd (p : Params) (kf : KeyForm) (σ : State) : List Region :=
  [regA (σ.gpr .r0) p.pkLen, regA (σ.gpr .r1) 64, regA (σ.gpr .r2) p.sigLen,
    ⟨(belowA (σ.sp - BitVec.ofNat 32 8) 8).base, 4⟩] ++
    (if cacheV p kf σ = 0 then [] else
      [⟨State.addr (cacheV p kf σ), rowB p⟩])

/-- The state the kernel is entered in. -/
abbrev kE (p : Params) (kf : KeyForm) (σ s : State) : State :=
  (pushed [.r12, .lr] s).callEntry.withRegions (kRd p kf σ) σ.wr

theorem sub_args {sp : BitVec 32} (h : entryStack ≤ sp.toNat) :
    Region.Sub (belowA (sp - BitVec.ofNat 32 8) 8) (belowA sp entryStack) := by
  rw [belowA_eq, belowA_eq]; exact Argon2.Arm.stkR_inner (by decide) h

theorem sub_kern {sp : BitVec 32} (h : entryStack ≤ sp.toNat) :
    Region.Sub (belowA (sp - BitVec.ofNat 32 8 - BitVec.ofNat 32 8) kernStack) (belowA sp entryStack) := by
  rw [belowA_eq, belowA_eq]
  have h8 : 8 ≤ sp.toNat := by simp only [entryStack] at h; omega_using [h]
  exact fun x hx => Argon2.Arm.stkR_inner (sp := sp) (a := 44) (k := 8) (b := entryStack) (by decide) h x
    (Argon2.Arm.stkR_inner (sp := sp - BitVec.ofNat 32 8) (a := kernStack) (k := 8) (b := 44) (by decide)
      (by rw [FrameStack.sub_toNat' h8]; simp only [entryStack] at h; omega_using [h]) x hx)

theorem sub_frames {sp : BitVec 32} (h : entryStack ≤ sp.toNat) :
    Region.Sub (Argon2.Arm.stkR sp 16) (belowA sp entryStack) := by
  rw [belowA_eq]; exact Argon2.Arm.stkR_sub (by decide) h

section
variable {p : Params} {kf : KeyForm} {σ s : State} (hpre : VE p kf entryStack σ)
  (hm : Mid p kf σ s)
include hpre hm

omit hpre in
theorem kE_gpr {r : Reg} (hr : r ∉ linkRegs) (h4 : r ≠ .r4) (h12 : r ≠ .r12) :
    (kE p kf σ s).gpr r = σ.gpr r := by
  rw [State.withRegions_gpr, State.callEntry_gpr _ hr, pushed_gpr, hm.gpr r h4 h12 (fun h => hr (h ▸ by decide))]

theorem kE_sp8 : 8 ≤ s.sp.toNat := by
  have hsp := hpre.stk
  rw [hm.sp, FrameStack.sub_toNat' (by simp only [entryStack] at hsp; omega_using [hsp])]
  simp only [entryStack] at hsp; omega_using [hsp]

theorem kE_arg0 : stackArg (kE p kf σ s) 0 = cacheV p kf σ := by
  rw [Argon2.Arm.pushed_arg (by simp only [List.length_cons, List.length_nil]; have := kE_sp8 hpre hm; omega_using [this])
    (by decide)]
  exact hm.r12

theorem kE_argAddr : stackArgAddr (kE p kf σ s) 0 = (belowA (σ.sp - BitVec.ofNat 32 8) 8).base := by
  rw [Argon2.Arm.pushed_argAddr (by simp only [List.length_cons, List.length_nil]; have := kE_sp8 hpre hm; omega_using [this]),
    hm.sp]
  rfl

omit hpre in
theorem kE_sp : (kE p kf σ s).sp = σ.sp - BitVec.ofNat 32 8 - BitVec.ofNat 32 8 := by
  simp only [State.withRegions_sp, State.callEntry_sp, pushed_sp, hm.sp]; rfl

/-- The pushes keep memory but within 16 bytes below `σ`'s stack pointer. -/
theorem kE_mem : Frame [Argon2.Arm.stkR σ.sp 16] σ.mem (kE p kf σ s).mem := by
  have hsp := hpre.stk
  have h8 := kE_sp8 hpre hm
  have hσ : 16 ≤ σ.sp.toNat := by simp only [entryStack] at hsp; omega_using [hsp]
  simp only [State.withRegions_mem, State.callEntry_mem]
  have f₁ := Argon2.Arm.pushed_stk (rs := [.r4, .lr]) (s := σ) (by simp only [List.length_cons, List.length_nil]; omega_arith)
  have f₂ := Argon2.Arm.pushed_stk (rs := [.r12, .lr]) (s := s) (by simp only [List.length_cons, List.length_nil]; omega_using [h8])
  rw [hm.mem] at f₂
  rw [hm.sp] at f₂
  refine Frame.trans (f₁.sub fun r hr => ⟨_, List.mem_singleton_self _, ?_⟩)
    (f₂.sub fun r hr => ⟨_, List.mem_singleton_self _, ?_⟩)
  · simp only [List.mem_singleton] at hr; subst hr; exact Argon2.Arm.stkR_sub (by decide) hσ
  · simp only [List.mem_singleton] at hr; subst hr
    exact Argon2.Arm.stkR_inner (by decide) hσ

/-- The kernel sees the entry's memory but for the frames. -/
theorem kE_bytes {a : Addr} {len : Nat} (hd : (belowA σ.sp entryStack).Disjoint ⟨a, len⟩) (hl : len ≤ 2 ^ 64) :
    bytesAt (kE p kf σ s).mem a len = bytesAt σ.mem a len :=
  VG.Proof.MlKem.bytesAt_frame (kE_mem hpre hm) (fun R hR => by
    simp only [List.mem_singleton] at hR; subst hR; exact (hd.symm.sub_right (sub_frames hpre.stk))) hl

theorem kE_pub : pkOf p (kE p kf σ s) = pkOf p σ ∧ muOf (kE p kf σ s) = muOf σ ∧
    sgOf p (kE p kf σ s) = sgOf p σ := by
  have e0 := kE_gpr hm (r := .r0) (by decide) (by decide) (by decide)
  have e1 := kE_gpr hm (r := .r1) (by decide) (by decide) (by decide)
  have e2 := kE_gpr hm (r := .r2) (by decide) (by decide) (by decide)
  have keySub : Region.Sub (regA (σ.gpr .r0) p.pkLen) (regA (σ.gpr .r0) (keySize p p.pkLen kf)) :=
    Region.sub_prefix (len_le_size _ _ _)
  have hl := hpre.f_p
  refine ⟨?_, ?_, ?_⟩
  · show bytesAt _ (State.addr ((kE p kf σ s).gpr .r0)) p.pkLen = _
    rw [e0]; exact kE_bytes hpre hm (hpre.b_p.sub_right keySub) (by have := len_le_size p p.pkLen kf; omega_using [hl, this])
  · show bytesAt _ (State.addr ((kE p kf σ s).gpr .r1)) 64 = _
    rw [e1]; exact kE_bytes hpre hm hpre.b_m (by decide)
  · show bytesAt _ (State.addr ((kE p kf σ s).gpr .r2)) p.sigLen = _
    rw [e2]; exact kE_bytes hpre hm hpre.b_s (by have := hpre.f_s; omega_using [this])

omit hm in
/-- Where the rows of a key that has them are. -/
theorem rows_in (hc : 0 < p.k) (hf : keyFlag p.pkLen kf σ.mem (State.addr (σ.gpr .r0)) ≠ 0) :
    State.addr (σ.gpr .r0 + BitVec.ofNat 32 (matrixKeyRows p.pkLen)) =
      State.addr (σ.gpr .r0) + BitVec.ofNat 64 (matrixKeyRows p.pkLen) ∧
    Region.Sub ⟨State.addr (σ.gpr .r0) + BitVec.ofNat 64 (matrixKeyRows p.pkLen), rowB p⟩
      (regA (σ.gpr .r0) (keySize p p.pkLen kf)) ∧
    (σ.gpr .r0 + BitVec.ofNat 32 (matrixKeyRows p.pkLen)).toNat + rowB p ≤ 2 ^ 32 := by
  cases kf with
  | encoded => exact absurd rfl hf
  | matrix =>
    have hl := hpre.f_p
    have hk : 0 < rowB p := by unfold rowB; exact Nat.mul_pos (by decide) (Nat.mul_pos hc (Nat.succ_pos _))
    rw [matrix_size] at hl ⊢
    refine ⟨addr_add (by omega_using [hk, hl]), Offset.sub_base _ (Nat.le_refl _), ?_⟩
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := matrixKeyRows p.pkLen) (by omega_using [hk, hl]),
      Nat.mod_eq_of_lt (by omega_using [hk, hl])]
    omega_using [hl]

/-- The kernel's precondition, on entry to it. -/
theorem kE_pre (hc : 0 < p.k) (hz : cacheV p kf σ = 0 → kf = .encoded) : VPre p kf kernStack (kE p kf σ s) := by
  have e0 := kE_gpr hm (r := .r0) (by decide) (by decide) (by decide)
  have e1 := kE_gpr hm (r := .r1) (by decide) (by decide) (by decide)
  have e2 := kE_gpr hm (r := .r2) (by decide) (by decide) (by decide)
  have e3 := kE_gpr hm (r := .r3) (by decide) (by decide) (by decide)
  have ea0 := kE_arg0 hpre hm
  have eaa := kE_argAddr hpre hm
  have esp := kE_sp hm
  have hσ : entryStack ≤ σ.sp.toNat := hpre.stk
  have keySub : Region.Sub (regA (σ.gpr .r0) p.pkLen) (regA (σ.gpr .r0) (keySize p p.pkLen kf)) :=
    Region.sub_prefix (len_le_size _ _ _)
  have kS : Region.Sub (below (kE p kf σ s) kernStack) (below σ entryStack) := by
    simp only [below]; rw [esp]; exact sub_kern hσ
  have aS : Region.Sub ⟨(belowA (σ.sp - BitVec.ofNat 32 8) 8).base, 4⟩ (below σ entryStack) :=
    fun x hx => sub_args hσ x (Region.sub_prefix (by decide) x hx)
  have espN : (σ.sp - BitVec.ofNat 32 8 - BitVec.ofNat 32 8).toNat = σ.sp.toNat - 16 := by
    have : 16 ≤ σ.sp.toNat := by simp only [entryStack] at hσ; omega_arith
    rw [FrameStack.sub_toNat' (by rw [FrameStack.sub_toNat' (by omega_using [this])]; omega_using [this]), FrameStack.sub_toNat' (by omega_using [this])]
    omega_using []
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try simp only [vPk, vMu, vSg, vScr, e0, e1, e2, e3, esp]
  · rw [espN]; simp only [entryStack, kernStack] at hσ ⊢; omega_arith
  · rw [State.withRegions_rd]
    simp only [kRd, cacheRdV, cacheRV, eaa, ea0]
  · rw [State.withRegions_wr]; exact hpre.wr
  · exact hpre.d_pc.sub_left keySub
  · exact hpre.d_mc
  · exact hpre.d_sc
  · exact (hpre.b_p.sub_left kS).sub_right keySub
  · exact hpre.b_m.sub_left kS
  · exact hpre.b_s.sub_left kS
  · exact hpre.b_c.sub_left kS
  · have := hpre.f_p; have h := len_le_size p p.pkLen kf; omega_using [this, h]
  · exact hpre.f_m
  · exact hpre.f_s
  · exact hpre.f_c
  · rw [espN]; have := σ.sp.isLt; omega_using []
  · rw [eaa]; exact hpre.b_c.sub_left aS
  · intro hne
    rw [ea0] at hne ⊢
    have hf : keyFlag p.pkLen kf σ.mem (State.addr (σ.gpr .r0)) ≠ 0 := fun h => hne (ite_eq_left h)
    obtain ⟨ec, cS, cb⟩ := rows_in hpre hc hf
    have ev : cacheV p kf σ = σ.gpr .r0 + BitVec.ofNat 32 (matrixKeyRows p.pkLen) := ite_eq_right hf
    simp only [cacheRV, ea0, ev, ec]
    refine ⟨hpre.d_pc.sub_left cS, (hpre.b_p.sub_left kS).sub_right cS, cb, ?_⟩
    have hP : PublicHolds p kf (kE p kf σ s).mem (State.addr (σ.gpr .r0)) :=
      PublicHolds.congr (kE_bytes hpre hm hpre.b_p (by have := hpre.f_p; omega_using [this])) hpre.key
    exact KeyHolds.rows hP (by rw [pushed_flag hpre (kE_mem hpre hm)]; exact hf)
  · rw [ea0]; exact hz

/-- The regions the kernel is given are the entry's, and its argument. -/
theorem kE_covers (hc : 0 < p.k) : Covers (kRd p kf σ ++ σ.wr) ((pushed [.r12, .lr] s).rd ++ (pushed [.r12, .lr] s).wr) ∧
    Covers σ.wr (pushed [.r12, .lr] s).wr := by
  have hrd := hpre.rd
  have n1 := hpre.f_p
  have h8 : 8 ≤ (σ.sp - BitVec.ofNat 32 8).toNat := by
    rw [← hm.sp]; exact kE_sp8 hpre hm
  refine ⟨VG.Proof.MlDsa.Arm.Message.covers_of_within fun r hr => ?_,
    fun a n ⟨R, hR, hc⟩ => ⟨R, by rw [pushed_wr, hm.wr]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hR), hc⟩⟩
  simp only [pushed_rd, pushed_wr, hm.rd, hm.wr, hm.sp, hrd]
  simp only [kRd, List.cons_append, List.mem_cons, List.mem_append] at hr
  rcases hr with rfl | rfl | rfl | rfl | hr | hr
  · exact ⟨regA (σ.gpr .r0) (keySize p p.pkLen kf), by simp, within_base _ (len_le_size _ _ _)⟩
  · exact ⟨_, by simp, within_self _⟩
  · exact ⟨_, by simp, within_self _⟩
  · refine ⟨⟨State.addr (σ.sp - BitVec.ofNat 32 8 - BitVec.ofNat 32 8), 8⟩, by simp, ?_⟩
    show Within ⟨State.addr (σ.sp - BitVec.ofNat 32 8) - BitVec.ofNat 64 8, 4⟩ _
    rw [FrameStack.addr_sub' h8]; exact within_base _ (by decide)
  · split at hr
    · rcases hr with hr | hr <;> cases hr
    rename_i hne
    have hf : keyFlag p.pkLen kf σ.mem (State.addr (σ.gpr .r0)) ≠ 0 := fun h => hne (ite_eq_left h)
    obtain ⟨ec, -, -⟩ := rows_in hpre hc hf
    have ev : cacheV p kf σ = σ.gpr .r0 + BitVec.ofNat 32 (matrixKeyRows p.pkLen) := ite_eq_right hf
    rcases hr with hr | hr
    · cases hr
    rw [ev, ec, List.mem_singleton] at hr
    subst hr
    refine ⟨regA (σ.gpr .r0) (keySize p p.pkLen kf), by simp, within_off _ ?_⟩
    cases kf
    · exact absurd rfl hf
    · exact Nat.le_of_eq (matrix_size p p.pkLen).symm
  · exact ⟨r, by simp [hr], within_self _⟩

end

/-! ## The entries -/

/-- One of the parameter sets of Table 1. -/
abbrev Ok3 (p : Params) : Prop := p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87

theorem withCache_fp {p : Params} (h3 : Ok3 p) : noFp (withCache prims p) = true := by
  family_decide (rcases h3 with rfl | rfl | rfl) => lit_decide

theorem withCache_stack {p : Params} (h3 : Ok3 p) : FrameStack.armStack (withCache prims p) ≤ kernStack := by
  rcases h3 with rfl | rfl | rfl <;> decide +kernel

/-- The word `r4` was pushed to, by the entry's frame, is kept by the call. -/
theorem r4_kept {p : Params} {kf : KeyForm} {σ s s₃ : State} (hpre : VE p kf entryStack σ)
    (hm : Mid p kf σ s) (hf : Frame (σ.wr ++ [Argon2.Arm.stkR s.sp 44]) s.mem s₃.mem) :
    s₃.mem.readW (State.addr (σ.sp - BitVec.ofNat 32 8)) 32 = σ.gpr .r4 := by
  have hsp := hpre.stk
  have h16 : 16 ≤ σ.sp.toNat := by simp only [entryStack] at hsp; omega_using [hsp]
  have h8 : 8 ≤ σ.sp.toNat := by omega_using [h16]
  have hsub : Region.Sub ⟨State.addr (σ.sp - BitVec.ofNat 32 8), 4⟩ (below σ entryStack) := by
    refine fun x hx => (Argon2.Arm.stkR_sub (a := 8) (b := entryStack) (by decide) hsp) x ?_
    rw [FrameStack.addr_sub' h8] at hx
    have := Offset.sub_base (State.addr σ.sp - BitVec.ofNat 64 8) (d := 0) (n := 4) (k := 8) (by omega_using []) x
      (by simpa using hx)
    exact this
  rw [hf.readW (Region.contains_self _ _) ?_ (by decide), hm.mem]
  · have := Argon2.Arm.storeWords_readW σ.mem (σ.sp - BitVec.ofNat 32 8) [σ.gpr .r4, σ.gpr .lr]
      (by rw [FrameStack.sub_toNat' h8]; have := σ.sp.isLt; simp; omega_using []) (i := 0) (by simp)
    simpa [pushed] using this
  · intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · rw [hpre.wr, List.mem_singleton] at hr
      subst hr
      exact hpre.b_c.sub_left hsub
    · rw [List.mem_singleton] at hr; subst hr
      rw [hm.sp]
      show Region.Disjoint ⟨State.addr (σ.sp - BitVec.ofNat 32 8), 4⟩
        ⟨State.addr (σ.sp - BitVec.ofNat 32 8) - BitVec.ofNat 64 44, 44⟩
      exact Offset.base_disjoint_below (State.addr (σ.sp - BitVec.ofNat 32 8)) (n := 44) (k := 4) (by omega_using [])

/-- A matrix key without a pointer to its rows has none. -/
theorem flag_of_cache {p : Params} {σ : State} (hc : 0 < p.k) (hpre : VE p .matrix entryStack σ)
    (h0 : cacheV p .matrix σ = 0) : matrixKeyFlag p.pkLen σ.mem (State.addr (σ.gpr .r0)) = 0 := by
  by_cases hf : keyFlag p.pkLen .matrix σ.mem (State.addr (σ.gpr .r0)) = 0
  · exact hf
  · have hl := hpre.f_p
    have hk : 0 < rowB p := by unfold rowB; exact Nat.mul_pos (by decide) (Nat.mul_pos hc (Nat.succ_pos _))
    have hr : 0 < matrixKeyRows p.pkLen := by unfold matrixKeyRows; omega_using []
    rw [matrix_size] at hl
    have h1 := congrArg BitVec.toNat ((ite_eq_right hf).symm.trans h0)
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := matrixKeyRows p.pkLen) (by omega_using [hk, hl]),
      Nat.mod_eq_of_lt (by omega_using [hk, hl]), show (0 : BitVec 32).toNat = 0 from rfl] at h1
    omega_using [h1, hr]

/-- The call of the kernel, for an encoded key or a key with rows. -/
theorem callCache_ok {p : Params} (h3 : Ok3 p) {kf : KeyForm} {σ s : State} (hpre : VE p kf entryStack σ)
    (hm : Mid p kf σ s) (hz : cacheV p kf σ = 0 → kf = .encoded) :
    WP isa (callCache prims p) s fun s₂ => Argon2.Arm.After 44 s σ.wr s₂ ∧ VOut p σ (s₂.gpr .r0) := by
  have hσ := hpre.stk
  have h16 : 16 ≤ σ.sp.toNat := by simp only [entryStack] at hσ; omega_arith
  have hF := vfacts (kf := kf) h3
  have hc : 0 < p.k := by have := hF.k; omega_using [this]
  have cov := kE_covers hpre hm hc
  refine Argon2.Arm.frameCall_ok (rs := [.r12, .lr]) (t := .r12) (by decide) (by decide) (by decide)
    (withCache_correct prims_ok hF (STK := kernStack) (by decide) (withCache_fp h3)) (K := 44) (by
      have := withCache_stack h3; simp only [List.length_cons, List.length_nil, kernStack] at this ⊢; omega_using [this])
    (by rw [hm.sp, FrameStack.sub_toNat' (by omega_using [h16])]; simp only [entryStack] at hσ; omega_arith)
    (kE_pre hpre hm hc hz) cov.1 cov.2 fun s₂ _ _ _ hA hpost => ⟨hA, ?_⟩
  obtain ⟨b0, b1, b2⟩ := kE_pub hpre hm
  have hpost' : VOut p (kE p kf σ s) ((s₂.withRegions (kRd p kf σ) σ.wr).gpr .r0) := hpost
  show VOut p σ ((popped .r12 (4 * [Reg.r12, .lr].length) s₂).gpr .r0)
  rw [popped_gpr (by decide)]
  rw [State.withRegions_gpr] at hpost'
  unfold VOut vv at hpost' ⊢
  rw [b0, b1, b2] at hpost'
  exact hpost'

/-- The comparison of `cache` with 0. -/
theorem cmp12_ok {p : Params} {kf : KeyForm} {σ s : State} (hm : Mid p kf σ s) :
    WP isa (.block [.cmp .r12 (.imm 0)]) s fun s₁ => s₁ = subFlags s (s.gpr .r12) 0 ∧ Mid p kf σ s₁ ∧
      isa.eval .ne s₁ = some (decide (cacheV p kf σ ≠ 0)) := by
  have he : encodable 0 = true := by decide
  refine WP.mono (Q := (· = subFlags s (s.gpr .r12) 0)) (WP.of_runBlock (by
    simp only [runBlock_cons, runStep_some, runBlock_nil, isa, exec, Op2.eval, he, ↓reduceIte,
      Option.map_some, Option.some.injEq, exists_eq_left'])) fun s₁ e => ⟨e, ?_⟩
  subst e
  refine ⟨⟨hm.gpr, hm.r4, hm.r12, hm.sp, hm.mem, hm.rd, hm.wr⟩, ?_⟩
  rw [← hm.r12]
  show some (!(s.gpr .r12 - 0 == 0)) = _
  rw [show s.gpr .r12 - 0 = s.gpr .r12 from by simp]
  by_cases h : s.gpr .r12 = 0
  · simp [h]
  · rw [beq_eq_false_iff_ne.mpr h]; simp only [Bool.not_false, Option.some.injEq]; exact (decide_eq_true h).symm

theorem callRows_ok {p : Params} (h3 : Ok3 p) {kf : KeyForm} {σ s : State} (hpre : VE p kf entryStack σ)
    (hm : Mid p kf σ s) :
    WP isa (callRows prims p kf) s fun s₂ => Argon2.Arm.After 44 s σ.wr s₂ ∧ VOut p σ (s₂.gpr .r0) := by
  cases kf with
  | encoded => exact callCache_ok h3 hpre hm fun _ => rfl
  | matrix =>
    have hc : 0 < p.k := by have := (vfacts (kf := .matrix) h3).k; omega_using [this]
    refine WP.seq (WP.mono (cmp12_ok hm) fun s₁ ⟨e, hm₁, hv⟩ => WP.ite _ hv (fun hb => ?_) fun hb => ?_)
    · refine WP.mono (callCache_ok h3 hpre hm₁ fun h => absurd h (of_decide_eq_true hb)) fun s₂ ⟨hA, ho⟩ => ⟨?_, ho⟩
      subst e
      exact ⟨hA.rd, hA.wr, hA.sp, hA.cs, hA.frame⟩
    · refine Steps.wp_movi (by decide) fun s₂ u₂ => WP.block_nil ⟨?_, ?_⟩
      · subst e
        exact ⟨u₂.rd, u₂.wr, u₂.sp, fun r hr _ => u₂.other r (fun h => by subst h; revert hr; decide),
          by rw [u₂.mem]; exact Frame.refl _ _⟩
      · rw [u₂.gpr]
        exact .inr ⟨rfl, Proof.MlDsa.Verify.verifyMu_ne_flag hpre.key
          (flag_of_cache hc hpre (Decidable.not_not.mp (of_decide_eq_false hb)))⟩

theorem entry_correct {p : Params} (h3 : Ok3 p) (kf : KeyForm) (σ : State)
    (hpre : (verifyE p kf entryStack).pre σ) :
    ∃ t s', Exec isa (verifyEntry prims p kf) σ t s' ∧ abiPreserved σ s' ∧
      (verifyE p kf entryStack).post σ s' := by
  have hpre' : VE p kf entryStack σ := hpre
  have hσ := hpre'.stk
  have h16 : 16 ≤ σ.sp.toNat := by simp only [entryStack] at hσ; omega_arith
  unfold verifyEntry
  refine (WP.frame (rs := [.r4, .lr]) (r := .r4) (by decide)
    (by simp only [List.length_cons, List.length_nil]; omega_using [h16]) (by decide) ?_).elim
    fun t ⟨s', he, hq⟩ => ⟨t, s', he, hq⟩
  refine WP.seq (WP.mono (blockA_ok hpre') fun s₁ hm => ?_)
  refine WP.seq (WP.mono (callRows_ok h3 hpre' hm) fun s₂ ⟨hA, ho⟩ => ?_)
  refine VG.Proof.MdStream.Arm.wp_mov (VG.Proof.MdStream.Arm.op2_reg _ _) fun σ₄ u₄ => WP.block_nil ?_
  intro _ _ _
  dsimp only
  have r4' : σ₄.gpr .lr = σ.gpr .lr := by rw [u₄.gpr, hA.cs .r4 (by decide) (by decide), hm.r4]
  have sp4 : σ₄.sp = σ.sp - BitVec.ofNat 32 8 := by rw [u₄.sp, hA.sp, hm.sp]
  have hw4 : σ₄.mem.readW (State.addr σ₄.sp) 32 = σ.gpr .r4 := by
    rw [sp4, u₄.mem]; exact r4_kept hpre' hm hA.frame
  refine ⟨⟨fun r hr => ?_, ?_⟩, ?_⟩
  · by_cases h4 : r = .r4
    · subst h4
      show (σ₄.setReg .r4 (σ₄.mem.readW (State.addr σ₄.sp) 32)).gpr .r4 = _
      rw [RegUpd.gpr_setReg_self]; exact hw4
    · rw [popped_gpr h4]
      by_cases hl : r = .lr
      · subst hl; exact r4'
      · have h12 : r ≠ .r12 := by rintro rfl; revert hr; decide
        rw [u₄.other r hl, hA.cs r hr hl, hm.gpr r h4 h12 hl]
  · rw [popped_sp, sp4]; exact BitVec.sub_add_cancel _ _
  · show VOut p σ ((popped .r4 (4 * [Reg.r4, .lr].length) σ₄).gpr .r0)
    rw [popped_gpr (by decide), u₄.other _ (by decide)]
    exact ho

/-! ## Constant time -/

theorem blockA_tr {p : Params} {kf : KeyForm} {P : State → State → Prop} (hP : ∀ x y, P x y → x.gpr .r0 = y.gpr .r0) :
    RelCT isa P (.block (([.mov .r4 (.reg .lr)] : List Instr) ++ rowsTo .r12 .lr p.pkLen kf)) fun _ _ => True := by
  intro s₁ s₂ t₁ t₂ s₁' s₂' hp e₁ e₂
  refine ⟨?_, trivial⟩
  rw [Exec.block_iff] at e₁ e₂
  have key : ∀ {s s' : State} {t : List Leak},
      execBlock isa (([.mov .r4 (.reg .lr)] : List Instr) ++ rowsTo .r12 .lr p.pkLen kf) s = some (s', t) →
      execBlock isa (rowsTo .r12 .lr p.pkLen kf) (s.setReg .r4 (s.gpr .lr)) = some (s', t) := by
    intro s s' t h
    simp only [List.cons_append, List.nil_append, execBlock] at h
    obtain ⟨⟨u, l⟩, h₁, eq⟩ := Option.map_eq_some_iff.mp h
    cases eq
    exact h₁
  rw [rowsTo_leak (by decide) (key e₁), rowsTo_leak (by decide) (key e₂)]
  cases kf <;> dsimp only
  rw [RegUpd.gpr_setReg_of_ne _ _ (by decide), RegUpd.gpr_setReg_of_ne _ _ (by decide), hP _ _ hp]

/-- Two runs at the call, from entries that agree on what is public. -/
abbrev Mids (p : Params) (kf : KeyForm) (σ₁ σ₂ x y : State) : Prop :=
  ((verifyE p kf entryStack).pre σ₁ ∧ (verifyE p kf entryStack).pre σ₂ ∧ (verifyE p kf entryStack).pub σ₁ σ₂) ∧
    Mid p kf σ₁ x ∧ Mid p kf σ₂ y

theorem cacheV_pub {p : Params} {kf : KeyForm} {σ₁ σ₂ : State} (h : (verifyE p kf entryStack).pub σ₁ σ₂) :
    cacheV p kf σ₁ = cacheV p kf σ₂ := by
  obtain ⟨_, p0, _, _, _, _, _, _, pf⟩ := h
  unfold cacheV rowsV; rw [pf, p0]

theorem callCache_tr {p : Params} (h3 : Ok3 p) {kf : KeyForm} {σ₁ σ₂ : State} (hz : cacheV p kf σ₁ = 0 → kf = .encoded) :
    RelCT isa (Mids p kf σ₁ σ₂) (callCache prims p) fun _ _ => True := by
  have hF := vfacts (kf := kf) h3
  have hc : 0 < p.k := by have := hF.k; omega_using [this]
  refine Argon2.Arm.frameCall_rel (rs := [.r12, .lr]) (t := .r12) (by decide)
    (withCache_correct prims_ok hF (STK := kernStack) (by decide) (withCache_fp h3)) (withCache_ct prims_ok hF (by decide))
    (kRd p kf σ₁) σ₁.wr fun x y ⟨⟨h₁, h₂, hp⟩, m₁, m₂⟩ => ?_
  have hp0 := hp
  obtain ⟨psp, p0, p1, p2, p3, -, -, -, -⟩ := hp0
  have h₁' : VE p kf entryStack σ₁ := h₁
  have h₂' : VE p kf entryStack σ₂ := h₂
  have ecv := cacheV_pub hp
  have erd : kRd p kf σ₂ = kRd p kf σ₁ := by simp only [kRd, ← ecv, p0, p1, p2, psp]
  have ewr : σ₂.wr = σ₁.wr := by rw [h₁'.wr, h₂'.wr, p3]
  have hEq : (pushed [.r12, .lr] y).callEntry.withRegions (kRd p kf σ₁) σ₁.wr = kE p kf σ₂ y := by
    simp only [kE, erd, ewr]
  have cov₂ := kE_covers h₂' m₂ hc
  rw [erd, ewr] at cov₂
  rw [hEq]
  refine ⟨by rw [m₁.sp, m₂.sp, psp], kE_pre h₁' m₁ hc hz, kE_pre h₂' m₂ hc (ecv ▸ hz), ?_, (kE_covers h₁' m₁ hc).1,
    (kE_covers h₁' m₁ hc).2, cov₂.1, cov₂.2⟩
  have g₁ : ∀ r, r ∉ linkRegs → r ≠ .r4 → r ≠ .r12 → (kE p kf σ₁ x).gpr r = σ₁.gpr r :=
    fun r a b c => kE_gpr m₁ a b c
  have g₂ : ∀ r, r ∉ linkRegs → r ≠ .r4 → r ≠ .r12 → (kE p kf σ₂ y).gpr r = σ₂.gpr r :=
    fun r a b c => kE_gpr m₂ a b c
  obtain ⟨b₁0, b₁1, b₁2⟩ := kE_pub h₁' m₁
  obtain ⟨b₂0, b₂1, b₂2⟩ := kE_pub h₂' m₂
  have hp' := hp
  obtain ⟨-, -, -, -, -, pk, mu, sg, -⟩ := hp'
  refine ⟨by rw [kE_sp m₁, kE_sp m₂, psp], ?_, ?_, ?_, ?_, by rw [b₁0, b₂0, pk], by rw [b₁1, b₂1, mu],
    by rw [b₁2, b₂2, sg], by rw [kE_arg0 h₁' m₁, kE_arg0 h₂' m₂, ecv]⟩
  all_goals simp only [vPk, vMu, vSg, vScr]
  all_goals rw [g₁ _ (by decide) (by decide) (by decide), g₂ _ (by decide) (by decide) (by decide)]
  exacts [p0, p1, p2, p3]

theorem callRows_tr {p : Params} (h3 : Ok3 p) {kf : KeyForm} {σ₁ σ₂ : State} :
    RelCT isa (Mids p kf σ₁ σ₂) (callRows prims p kf) fun _ _ => True := by
  cases kf with
  | encoded => exact callCache_tr h3 fun _ => rfl
  | matrix =>
    refine RelCT.seq (R := fun a b => Mids p .matrix σ₁ σ₂ a b ∧
        isa.eval .ne a = some (decide (cacheV p .matrix σ₁ ≠ 0)) ∧
        isa.eval .ne b = some (decide (cacheV p .matrix σ₂ ≠ 0))) ?_
      (RelCT.ite (fun a b ⟨h, e₁, e₂⟩ => by rw [e₁, e₂, cacheV_pub h.1.2.2]) ?_ (block_nomem_tr fun i hi s => by simp only [List.mem_singleton] at hi; subst hi; rfl))
    · refine RelCT.mono (RelCT.wp
        (F₁ := fun s => ((verifyE p .matrix entryStack).pre σ₁ ∧ (verifyE p .matrix entryStack).pre σ₂ ∧
          (verifyE p .matrix entryStack).pub σ₁ σ₂) ∧ Mid p .matrix σ₁ s ∧
          isa.eval .ne s = some (decide (cacheV p .matrix σ₁ ≠ 0)))
        (F₂ := fun s => Mid p .matrix σ₂ s ∧ isa.eval .ne s = some (decide (cacheV p .matrix σ₂ ≠ 0)))
        (P := Mids p .matrix σ₁ σ₂) (block_nomem_tr fun i hi s => by simp only [List.mem_singleton] at hi; subst hi; rfl) fun a b ⟨h, m₁, m₂⟩ =>
          ⟨WP.mono (cmp12_ok m₁) fun _ e => ⟨h, e.2⟩, WP.mono (cmp12_ok m₂) fun _ e => e.2⟩)
        (fun _ _ h => h) fun a b ⟨_, ⟨h, m₁, e₁⟩, m₂, e₂⟩ => ⟨⟨h, m₁, m₂⟩, e₁, e₂⟩
    · by_cases hz : cacheV p .matrix σ₁ = 0
      · intro _ _ _ _ _ _ ⟨⟨_, e, _⟩, h⟩
        rw [e, hz] at h; exact absurd h (by decide)
      · exact RelCT.mono (callCache_tr h3 fun h => absurd h hz) (fun _ _ h => h.1.1) fun _ _ h => h

theorem entry_ct {p : Params} (h3 : Ok3 p) (kf : KeyForm) :
    ConstantTime isa (verifyE p kf entryStack).pre (verifyE p kf entryStack).pub
      (verifyEntry prims p kf) := by
  unfold verifyEntry
  refine RelCT.constantTime (RelCT.frame (fun s₁ s₂ h => h.2.2.1) ?_)
  refine RelCT.mono (P := fun a b => ∃ q : State × State, ((verifyE p kf entryStack).pre q.1 ∧
      (verifyE p kf entryStack).pre q.2 ∧ (verifyE p kf entryStack).pub q.1 q.2) ∧
      a = pushed [.r4, .lr] q.1 ∧ b = pushed [.r4, .lr] q.2) ?_
    (fun a b ⟨s₁, s₂, hp, pa, pb⟩ => ⟨(s₁, s₂), hp, Argon2.Arm.push_eq (by decide) pa,
      Argon2.Arm.push_eq (by decide) pb⟩) (fun _ _ h => h)
  refine RelCT.exists_ fun ⟨σ₁, σ₂⟩ => ?_
  refine RelCT.seq (RelCT.wp (F₁ := fun s => ((verifyE p kf entryStack).pre σ₁ ∧
      (verifyE p kf entryStack).pre σ₂ ∧ (verifyE p kf entryStack).pub σ₁ σ₂) ∧ Mid p kf σ₁ s)
    (F₂ := Mid p kf σ₂) (blockA_tr fun a b ⟨h, ha, hb⟩ => by
      rw [ha, hb, pushed_gpr, pushed_gpr]; exact h.2.2.2.1)
    fun a b ⟨h, ha, hb⟩ => ⟨ha ▸ WP.mono (blockA_ok h.1) fun _ e => ⟨h, e⟩, hb ▸ blockA_ok h.2.1⟩) ?_
  exact RelCT.seq (RelCT.mono (callRows_tr h3) (fun x y ⟨_, ⟨h, m₁⟩, m₂⟩ => ⟨h, m₁, m₂⟩) fun _ _ h => h)
    (block_nomem_tr fun i hi s => by simp only [List.mem_singleton] at hi; subst hi; rfl)

end VG.Proof.MlDsa.Arm.Verify
