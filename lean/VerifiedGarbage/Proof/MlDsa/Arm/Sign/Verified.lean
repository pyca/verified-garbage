module

public import VerifiedGarbage.Proof.MlDsa.Arm.Sign.Inst
public import VerifiedGarbage.Proof.MlDsa.Arm.Sign.PhaseA
import VerifiedGarbage.Proof.MlDsa.Arm.Sign.SignCT
import VerifiedGarbage.Proof.MlDsa.Arm.Sign.PhaseOCT
public import VerifiedGarbage.Proof.Framework.Contract
public import VerifiedGarbage.Proof.Framework.Arm.CallF
import VerifiedGarbage.Proof.Framework.RelCT
import VerifiedGarbage.Proof.MlDsa.Arm.Message.Layout
import VerifiedGarbage.Proof.MlDsa.MatrixKey
import VerifiedGarbage.Proof.Framework.Arm.Steps
public import VerifiedGarbage.Proof.Argon2.Arm.Push
import VerifiedGarbage.Proof.Framework.Arm.Frame
import VerifiedGarbage.Proof.Framework.Arm.RelCT
import VerifiedGarbage.Proof.Framework.Arm.RegUpd
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.MdStream.Arm.Common
import VerifiedGarbage.Proof.MlDsa.Arith.Mem
import VerifiedGarbage.Proof.Framework.Arm.Scrub

/-! ### `MlDsa.Arm.Sign.Entry`, which this module and modules that import it used -/

section

/-!
# ML-DSA signing on ARMv7: the entries of the kernel

`vg_mldsa*_sign_with_cache` (`withCache`) is the kernel of `vg_mldsa*_sign`
and of the matrix keys' `vg_mldsa*_sign_prepared_matrix` (`signEntry`), which call
it with `cache` 0 or, for a matrix key that has them, where its rows are, in a frame saving `r4` and `lr`, with `lr` kept in `r4` across the call,
and `scratch` and `cache` pushed as its arguments on the stack: 16 bytes of
stack above the kernel's 28.

The entries are verified against `signE`: `signK` without `cache`, for an
encoded key or a matrix key (`KeyForm`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.Arm.Sign

open VG VG.Arm VG.Impl.MlDsa.Arm.Sign
open VG.Proof.MlDsa.Sign
open VG.Proof.MlDsa.Message (Within within_off within_base within_self)
open VG.Spec.MlDsa
open VG.Impl.MlDsa (KeyForm)
open VG.Spec.Sha3 (bytesAt)

/-! ## The key -/

theorem belowA_eq (sp : BitVec 32) (n : Nat) : belowA sp n = Argon2.Arm.stkR sp n := rfl

theorem matrix_size (p : Params) (len : Nat) : keySize p len .matrix = matrixKeyRows len + rowB p :=
  MatrixKey.bytes_eq p len

/-- The key, which the entry's stack is apart from, is kept by the pushes of its frames. -/
theorem key_kept {p : Params} {kf : KeyForm} {σ : State} (hpre : (signE p kf entryStack).pre σ) {m : Mem}
    (hf : Frame [Argon2.Arm.stkR σ.sp 16] σ.mem m) :
    bytesAt m (State.addr (σ.gpr .r0)) (keySize p p.skLen kf) = bytesAt σ.mem (State.addr (σ.gpr .r0)) (keySize p p.skLen kf) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, k1, -, -, -, -, n1, -, -, -, -, hsp, -⟩ := hpre
  exact VG.Proof.MlKem.bytesAt_frame hf (fun R hR => by
    simp only [List.mem_singleton] at hR; subst hR
    exact k1.symm.sub_right (belowA_eq _ _ ▸ Argon2.Arm.stkR_sub (by decide) hsp)) (by omega_using [n1])

/-! ## Before the call -/

/-- The state the kernel is called from, after the push of `σ`'s `r4` and
`lr`: `lr` kept in `r4`, `scratch` in `r12` and `cache` in `lr`. -/
structure Mid (p : Params) (kf : KeyForm) (σ s : State) : Prop where
  gpr : ∀ r, r ≠ .r4 → r ≠ .r12 → r ≠ .lr → s.gpr r = σ.gpr r
  r4 : s.gpr .r4 = σ.gpr .lr
  r12 : s.gpr .r12 = stackArg σ 0
  lr : s.gpr .lr = cacheV p kf σ
  sp : s.sp = σ.sp - BitVec.ofNat 32 8
  mem : s.mem = (pushed [.r4, .lr] σ).mem
  rd : s.rd = σ.rd
  wr : s.wr = ⟨State.addr (σ.sp - BitVec.ofNat 32 8), 8⟩ :: σ.wr

theorem blockA_ok {p : Params} {kf : KeyForm} {σ : State} (hpre : (signE p kf entryStack).pre σ) :
    WP isa (.block (([.mov .r4 (.reg .lr)] : List Instr) ++ (rowsTo .lr .r12 p.skLen kf ++ ([.ldrSp .r12 8] : List Instr))))
      (pushed [.r4, .lr] σ) (Mid p kf σ) := by
  have hpre' := hpre
  obtain ⟨hrd, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, n1, -, -, -, -, hsp, hsp4, hq⟩ := hpre'
  have h16 : 16 ≤ σ.sp.toNat := by simp only [entryStack] at hsp; omega_using [hsp]
  have h8 : 8 ≤ σ.sp.toNat := by omega_using [h16]
  have hst : Frame [Argon2.Arm.stkR σ.sp 8] σ.mem (pushed [.r4, .lr] σ).mem :=
    Argon2.Arm.pushed_stk (rs := [.r4, .lr]) (s := σ) (by simp only [List.length_cons, List.length_nil]; omega_using [h8])
  have ef : keyFlag p.skLen kf (pushed [.r4, .lr] σ).mem (State.addr (σ.gpr .r0)) =
      keyFlag p.skLen kf σ.mem (State.addr (σ.gpr .r0)) :=
    keyFlag_congr (p := p) (key_kept hpre (hst.sub fun r hr => ⟨_, List.mem_singleton_self _, by
      simp only [List.mem_singleton] at hr; subst hr; exact Argon2.Arm.stkR_sub (by decide) h16⟩))
  refine VG.Arm.Steps.wp_movr fun s₁ u₁ => ?_
  have e0 : s₁.gpr .r0 = σ.gpr .r0 := by rw [u₁.other _ (by decide), pushed_gpr]
  have em : keyFlag p.skLen kf s₁.mem (State.addr (s₁.gpr .r0)) = keyFlag p.skLen kf σ.mem (State.addr (σ.gpr .r0)) := by
    rw [e0, u₁.mem, ef]
  show WP isa (.block (rowsTo .lr .r12 p.skLen kf ++ ([.ldrSp .r12 8] : List Instr))) s₁ _
  refine WP.block_append_iff.mpr (WP.mono (rowsTo_ok (by decide) (by decide) (by rw [em]; exact flag_01 hq) (fun hk => ?_)
    (fun hk => ?_)) fun s₂ ⟨glr, g, gm, grd, gwr, gsp⟩ => ?_)
  · subst hk
    rw [e0]
    have := MatrixKey.len_le p p.skLen
    simp only [keySize] at n1
    omega
  · subst hk
    rw [e0, u₁.rd, pushed_rd, hrd]
    have hc := flag_contains (p := p) (len := p.skLen) (key := State.addr (σ.gpr .r0)) (by
      have h2 : (State.addr (σ.gpr .r0)).toNat = (σ.gpr .r0).toNat := VG.Proof.MlKem.Arm.addr_toNat _
      simp only [keySize] at n1
      omega_using [n1, h2])
    exact ⟨_, List.mem_cons_self .., Nat.le_trans (Nat.add_le_add_left (by decide) _) hc⟩
  have esp : s₂.sp + BitVec.ofNat 32 8 = σ.sp := by
    rw [gsp, u₁.sp, pushed_sp]; exact BitVec.sub_add_cancel _ _
  refine VG.Proof.MdStream.Arm.wp_ldrSp (a := State.addr σ.sp) (by decide) (by rw [esp]) ?_ fun s₃ u₃ => WP.block_nil ?_
  · rw [grd, u₁.rd, pushed_rd]
    refine ⟨⟨stackArgAddr σ 0, 4⟩, List.mem_append_left _ (by rw [hrd]; simp), ?_⟩
    simp [stackArgAddr, Region.Contains]
  refine ⟨fun r h4 h12 hl => by rw [u₃.other r h12, g r hl h12, u₁.other r h4, pushed_gpr], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [u₃.other _ (by decide), g _ (by decide) (by decide), u₁.gpr, pushed_gpr]
  · rw [u₃.gpr, gm, u₁.mem, stackArg, stackArgAddr, show 4 * 0 = 0 from rfl, BitVec.add_zero]
    refine hst.readW (Region.contains_self _ _) (fun R hR => ?_) (by decide)
    simp only [List.mem_singleton] at hR; subst hR
    exact Offset.base_disjoint_below _ (by omega_using [])
  · rw [u₃.other _ (by decide), glr]; unfold cacheV rowsV; rw [em, e0]
  · rw [u₃.sp, gsp, u₁.sp, pushed_sp]; rfl
  · rw [u₃.mem, gm, u₁.mem]
  · rw [u₃.rd, grd, u₁.rd, pushed_rd]
  · rw [u₃.wr, gwr, u₁.wr, pushed_wr]; rfl

/-! ## The call -/

/-- The regions the kernel reads: the encoded key, `μ`, `rnd`, its arguments
and the key's rows. -/
def kRd (p : Params) (kf : KeyForm) (σ : State) : List Region :=
  ⟨State.addr (σ.gpr .r0), p.skLen⟩ :: ⟨State.addr (σ.gpr .r1), 64⟩ :: ⟨State.addr (σ.gpr .r2), 32⟩ ::
    belowA (σ.sp - BitVec.ofNat 32 8) 8 ::
    (if cacheV p kf σ = 0 then [] else
      [⟨State.addr (cacheV p kf σ), rowB p⟩])

/-- The state the kernel is entered in. -/
abbrev kE (p : Params) (kf : KeyForm) (σ s : State) : State :=
  (pushed [.r12, .lr] s).callEntry.withRegions (kRd p kf σ) σ.wr

/-- The stack the entry uses, below `σ`'s stack pointer, holds the frames and the kernel's. -/
theorem sub_args {sp : BitVec 32} (h : entryStack ≤ sp.toNat) :
    Region.Sub (belowA (sp - BitVec.ofNat 32 8) 8) (belowA sp entryStack) := by
  rw [belowA_eq, belowA_eq]; exact Argon2.Arm.stkR_inner (by decide) h

theorem sub_kern {sp : BitVec 32} (h : entryStack ≤ sp.toNat) :
    Region.Sub (belowA (sp - BitVec.ofNat 32 8 - BitVec.ofNat 32 8) signStack) (belowA sp entryStack) := by
  rw [belowA_eq, belowA_eq]
  obtain h8 : 8 ≤ sp.toNat := by simp only [entryStack] at h; omega_using [h]
  exact fun x hx => Argon2.Arm.stkR_inner (sp := sp) (a := 36) (k := 8) (b := entryStack) (by decide) h x
    (Argon2.Arm.stkR_inner (sp := sp - BitVec.ofNat 32 8) (a := signStack) (k := 8) (b := 36) (by decide)
      (by rw [FrameStack.sub_toNat' h8]; simp only [entryStack] at h; omega_using [h]) x hx)

theorem sub_frames {sp : BitVec 32} (h : entryStack ≤ sp.toNat) :
    Region.Sub (Argon2.Arm.stkR sp 16) (belowA sp entryStack) := by
  rw [belowA_eq]; exact Argon2.Arm.stkR_sub (by decide) h

section
variable {p : Params} {kf : KeyForm} {σ s : State} (hpre : (signE p kf entryStack).pre σ)
  (hm : Mid p kf σ s)
include hpre hm

omit hpre in
theorem kE_gpr {r : Reg} (hr : r ∉ linkRegs) (h4 : r ≠ .r4) (h12 : r ≠ .r12) (hl : r ≠ .lr) :
    (kE p kf σ s).gpr r = σ.gpr r := by
  rw [State.withRegions_gpr, State.callEntry_gpr _ hr, pushed_gpr, hm.gpr r h4 h12 hl]

theorem kE_sp8 : 8 ≤ s.sp.toNat := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hsp, -⟩ := hpre
  rw [hm.sp, FrameStack.sub_toNat' (by simp only [entryStack] at hsp; omega_using [hsp])]
  simp only [entryStack] at hsp; omega_using [hsp]

theorem kE_arg0 : stackArg (kE p kf σ s) 0 = stackArg σ 0 := by
  rw [Argon2.Arm.pushed_arg (by simp only [List.length_cons, List.length_nil]; have := kE_sp8 hpre hm; omega_using [this])
    (by decide)]
  exact hm.r12

theorem kE_arg1 : stackArg (kE p kf σ s) 1 = cacheV p kf σ := by
  rw [Argon2.Arm.pushed_arg (by simp only [List.length_cons, List.length_nil]; have := kE_sp8 hpre hm; omega_using [this])
    (by decide)]
  exact hm.lr

theorem kE_argAddr : stackArgAddr (kE p kf σ s) 0 = (belowA (σ.sp - BitVec.ofNat 32 8) 8).base := by
  rw [Argon2.Arm.pushed_argAddr (by simp only [List.length_cons, List.length_nil]; have := kE_sp8 hpre hm; omega_using [this]),
    hm.sp]
  rfl

omit hpre in
theorem kE_sp : (kE p kf σ s).sp = σ.sp - BitVec.ofNat 32 8 - BitVec.ofNat 32 8 := by
  simp only [State.withRegions_sp, State.callEntry_sp, pushed_sp, hm.sp]; rfl

/-- The pushes keep memory but within 16 bytes below `σ`'s stack pointer. -/
theorem kE_mem : Frame [Argon2.Arm.stkR σ.sp 16] σ.mem (kE p kf σ s).mem := by
  have hpre' := hpre
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hsp, -⟩ := hpre'
  obtain h8 := kE_sp8 hpre hm
  obtain hσ : 16 ≤ σ.sp.toNat := by simp only [entryStack] at hsp; omega_using [hsp]
  simp only [State.withRegions_mem, State.callEntry_mem]
  obtain f₁ := Argon2.Arm.pushed_stk (rs := [.r4, .lr]) (s := σ) (by simp only [List.length_cons, List.length_nil]; omega_arith)
  obtain f₂ := Argon2.Arm.pushed_stk (rs := [.r12, .lr]) (s := s) (by simp only [List.length_cons, List.length_nil]; omega_using [h8])
  rw [hm.mem] at f₂
  rw [hm.sp] at f₂
  refine Frame.trans (f₁.sub fun r hr => ⟨_, List.mem_singleton_self _, ?_⟩)
    (f₂.sub fun r hr => ⟨_, List.mem_singleton_self _, ?_⟩)
  · simp only [List.mem_singleton] at hr; subst hr; exact Argon2.Arm.stkR_sub (by decide) hσ
  · simp only [List.mem_singleton] at hr; subst hr
    exact Argon2.Arm.stkR_inner (by decide) hσ

omit hm in
/-- Where the rows of a key that has them are. -/
theorem rows_in (hc : 0 < rowB p) (hf : keyFlag p.skLen kf σ.mem (State.addr (σ.gpr .r0)) ≠ 0) :
    State.addr (σ.gpr .r0 + BitVec.ofNat 32 (matrixKeyRows p.skLen)) =
      State.addr (σ.gpr .r0) + BitVec.ofNat 64 (matrixKeyRows p.skLen) ∧
    Region.Sub ⟨State.addr (σ.gpr .r0) + BitVec.ofNat 64 (matrixKeyRows p.skLen), rowB p⟩
      ⟨State.addr (σ.gpr .r0), keySize p p.skLen kf⟩ ∧
    (σ.gpr .r0 + BitVec.ofNat 32 (matrixKeyRows p.skLen)).toNat + rowB p ≤ 2 ^ 32 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hl, -⟩ := hpre
  cases kf with
  | encoded => exact absurd rfl hf
  | matrix =>
    rw [matrix_size] at hl ⊢
    refine ⟨addr_add (by omega_using [hc, hl]), Offset.sub_base _ (Nat.le_refl _), ?_⟩
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := matrixKeyRows p.skLen) (by omega_using [hc, hl]),
      Nat.mod_eq_of_lt (by omega_using [hc, hl])]
    omega_using [hl]

/-- The kernel's precondition, on entry to it. -/
theorem kE_pre (hc : 0 < rowB p) : (signK p signStack).pre (kE p kf σ s) := by
  have hpre' := hpre
  obtain ⟨hrd, hwr, d1, d2, d3, d4, d5, d6, d7, d8, d9, k1, k2, k3, k4, k5, n1, n2, n3, n4, n5, hsp, hsp4, hq⟩ :=
    hpre'
  obtain e0 := kE_gpr hm (r := .r0) (by decide) (by decide) (by decide) (by decide)
  obtain e1 := kE_gpr hm (r := .r1) (by decide) (by decide) (by decide) (by decide)
  obtain e2 := kE_gpr hm (r := .r2) (by decide) (by decide) (by decide) (by decide)
  obtain e3 := kE_gpr hm (r := .r3) (by decide) (by decide) (by decide) (by decide)
  obtain ea0 := kE_arg0 hpre hm
  obtain ea1 := kE_arg1 hpre hm
  obtain eaa := kE_argAddr hpre hm
  obtain esp := kE_sp hm
  have hσ : entryStack ≤ σ.sp.toNat := hsp
  obtain h16 : 16 ≤ σ.sp.toNat := by simp only [entryStack] at hσ; omega_arith
  obtain keySub : Region.Sub ⟨State.addr (σ.gpr .r0), p.skLen⟩ ⟨State.addr (σ.gpr .r0), keySize p p.skLen kf⟩ :=
    Region.sub_prefix (by have := len_le_size p p.skLen kf; omega_using [this])
  obtain kS := sub_kern hσ
  obtain aS := sub_args hσ
  obtain espN : (σ.sp - BitVec.ofNat 32 8 - BitVec.ofNat 32 8).toNat = σ.sp.toNat - 16 := by
    rw [FrameStack.sub_toNat' (by rw [FrameStack.sub_toNat' (by omega_using [h16])]; omega_using [h16]), FrameStack.sub_toNat' (by omega_using [h16])]
    omega_using []
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try simp only [e0, e1, e2, e3, ea0, esp]
  · rw [State.withRegions_rd]
    simp only [kRd, cacheRd, cacheR, eaa, ea1]
    rfl
  · rw [State.withRegions_wr]; exact hwr
  · exact d1.sub_left keySub
  · exact d2.sub_left keySub
  · exact d3
  · exact d4
  · exact d5
  · exact d6
  · exact d7
  · rw [eaa]; exact k4.symm.sub_right aS
  · rw [eaa]; exact k5.symm.sub_right aS
  · exact (k1.sub_left kS).sub_right keySub
  · exact k2.sub_left kS
  · exact k3.sub_left kS
  · exact k4.sub_left kS
  · exact k5.sub_left kS
  · have := len_le_size p p.skLen kf; omega_using [n1, this]
  · exact n2
  · exact n3
  · exact n4
  · exact n5
  · rw [espN]; simp only [entryStack, signStack] at hσ ⊢; omega_arith
  · rw [espN]; omega_using []
  · intro hne
    rw [ea1] at hne
    have hf : keyFlag p.skLen kf σ.mem (State.addr (σ.gpr .r0)) ≠ 0 := fun h => hne (ite_eq_left h)
    obtain ⟨ec, cS, cb⟩ := rows_in hpre hc hf
    have ev : cacheV p kf σ = σ.gpr .r0 + BitVec.ofNat 32 (matrixKeyRows p.skLen) := ite_eq_right hf
    simp only [cacheR, ea1, e0, e3, ea0, esp, ev, ec]
    refine ⟨d1.sub_left cS, d2.sub_left cS, (k1.sub_left kS).sub_right cS, cb, ?_⟩
    have hb := key_kept hpre (kE_mem hpre hm)
    exact KeyHolds.rows (SecretHolds.congr hb hq) (by rw [keyFlag_congr (p := p) hb]; exact hf)

/-- The regions the kernel is given are the entry's, and its arguments. -/
theorem kE_covers (hc : 0 < rowB p) : Covers (kRd p kf σ ++ σ.wr) ((pushed [.r12, .lr] s).rd ++ (pushed [.r12, .lr] s).wr) ∧
    Covers σ.wr (pushed [.r12, .lr] s).wr := by
  have hpre' := hpre
  obtain ⟨hrd, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, n1, -, -, -, -, hsp, -⟩ := hpre'
  obtain h8 : 8 ≤ (σ.sp - BitVec.ofNat 32 8).toNat := by
    rw [← hm.sp]; exact kE_sp8 hpre hm
  refine ⟨VG.Proof.MlDsa.Arm.Message.covers_of_within fun r hr => ?_,
    fun a n ⟨R, hR, hc⟩ => ⟨R, by rw [pushed_wr, hm.wr]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hR), hc⟩⟩
  simp only [pushed_rd, pushed_wr, hm.rd, hm.wr, hm.sp, hrd]
  simp only [kRd, List.cons_append, List.mem_cons, List.mem_append] at hr
  rcases hr with rfl | rfl | rfl | rfl | hr | hr
  · exact ⟨⟨State.addr (σ.gpr .r0), keySize p p.skLen kf⟩, by simp, within_base _ (by have := len_le_size p p.skLen kf; omega_using [this])⟩
  · exact ⟨_, by simp, within_self _⟩
  · exact ⟨_, by simp, within_self _⟩
  · refine ⟨⟨State.addr (σ.sp - BitVec.ofNat 32 8 - BitVec.ofNat 32 8), 8⟩, by simp, ?_⟩
    show Within ⟨State.addr (σ.sp - BitVec.ofNat 32 8) - BitVec.ofNat 64 8, 8⟩ _
    rw [FrameStack.addr_sub' h8]; exact within_self _
  · split at hr
    · cases hr
    rename_i hne
    have hf : keyFlag p.skLen kf σ.mem (State.addr (σ.gpr .r0)) ≠ 0 := fun h => hne (ite_eq_left h)
    obtain ⟨ec, -, -⟩ := rows_in hpre hc hf
    have ev : cacheV p kf σ = σ.gpr .r0 + BitVec.ofNat 32 (matrixKeyRows p.skLen) := ite_eq_right hf
    rw [ev, ec, List.mem_singleton] at hr
    subst hr
    refine ⟨⟨State.addr (σ.gpr .r0), keySize p p.skLen kf⟩, by simp, within_off _ ?_⟩
    cases kf
    · exact absurd rfl hf
    · exact Nat.le_of_eq (matrix_size p p.skLen).symm
  · exact ⟨r, by simp [hr], within_self _⟩

/-- The kernel sees the entry's key, `μ` and `rnd`. -/
theorem kE_bytes {a : Addr} {len : Nat} (hd : (belowA σ.sp entryStack).Disjoint ⟨a, len⟩) (hl : len ≤ 2 ^ 64) :
    bytesAt (kE p kf σ s).mem a len = bytesAt σ.mem a len := by
  have hpre' := hpre
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hsp, -⟩ := hpre'
  exact VG.Proof.MlKem.bytesAt_frame (kE_mem hpre hm) (fun R hR => by
    simp only [List.mem_singleton] at hR; subst hR; exact (hd.symm.sub_right (sub_frames hsp))) hl

end

/-! ## The entries -/

theorem withCache_stack {p : Params} (h3 : Ok3 p) : FrameStack.armStack (withCache prims p) ≤ signStack := by
  rcases h3 with rfl | rfl | rfl <;> decide +kernel

theorem rowB_pos {p : Params} (h3 : Ok3 p) : 0 < rowB p := by
  rcases h3 with rfl | rfl | rfl <;> decide

/-- The word `r4` was pushed to, by the entry's frame, is kept by the call. -/
theorem r4_kept {p : Params} {kf : KeyForm} {σ s s₃ : State} (hpre : (signE p kf entryStack).pre σ)
    (hm : Mid p kf σ s) (hf : Frame (σ.wr ++ [Argon2.Arm.stkR s.sp 36]) s.mem s₃.mem) :
    s₃.mem.readW (State.addr (σ.sp - BitVec.ofNat 32 8)) 32 = σ.gpr .r4 := by
  have hpre' := hpre
  obtain ⟨-, hwr, -, -, -, -, -, -, -, -, -, -, -, -, k4, k5, -, -, -, -, -, hsp, -⟩ := hpre'
  obtain h16 : 16 ≤ σ.sp.toNat := by simp only [entryStack] at hsp; omega_using [hsp]
  obtain h8 : 8 ≤ σ.sp.toNat := by omega_using [h16]
  obtain hsub : Region.Sub ⟨State.addr (σ.sp - BitVec.ofNat 32 8), 4⟩ (belowA σ.sp entryStack) := by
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
    · rw [hwr] at hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact k4.sub_left hsub
      · exact k5.sub_left hsub
    · rw [List.mem_singleton] at hr; subst hr
      rw [hm.sp]
      show Region.Disjoint ⟨State.addr (σ.sp - BitVec.ofNat 32 8), 4⟩
        ⟨State.addr (σ.sp - BitVec.ofNat 32 8) - BitVec.ofNat 64 36, 36⟩
      exact Offset.base_disjoint_below (State.addr (σ.sp - BitVec.ofNat 32 8)) (n := 36) (k := 4) (by omega_using [])

theorem entry_correct {p : Params} (h3 : Ok3 p) (kf : KeyForm) (σ : State)
    (hpre : (signE p kf entryStack).pre σ) :
    ∃ t s', Exec isa (signEntry prims p kf) σ t s' ∧ abiPreserved σ s' ∧
      (signE p kf entryStack).post σ s' := by
  have hpre' := hpre
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, k1, k2, k3, k4, -, n1, -, -, n4, -, hsp, -, -⟩ := hpre'
  have hσ : entryStack ≤ σ.sp.toNat := hsp
  obtain h16 : 16 ≤ σ.sp.toNat := by simp only [entryStack] at hσ; omega_arith
  unfold signEntry entry
  refine (WP.frame (rs := [.r4, .lr]) (r := .r4) (by decide)
    (by simp only [List.length_cons, List.length_nil]; omega_using [h16]) (by decide) ?_).elim
    fun t ⟨s', he, hq⟩ => ⟨t, s', he, hq⟩
  refine WP.seq (WP.mono (blockA_ok hpre) fun s₁ hm => ?_)
  obtain hc := rowB_pos h3
  obtain cov := kE_covers hpre hm hc
  refine WP.seq (Argon2.Arm.frameCall_ok (rs := [.r12, .lr]) (t := .r12) (by decide) (by decide) (by decide)
    (sign_correct prims_ok h3) (K := 36) (by have := withCache_stack h3; simp only [List.length_cons,
      List.length_nil, signStack] at this ⊢; omega_using [this])
    (by rw [hm.sp, FrameStack.sub_toNat' (by omega_using [h16])]; simp only [entryStack] at hσ; omega_arith)
    (kE_pre hpre hm hc) cov.1 cov.2 fun s₂ mL uL hfl hA hpost => ?_)
  refine VG.Proof.MdStream.Arm.wp_mov (VG.Proof.MdStream.Arm.op2_reg _ _) fun σ₄ u₄ => WP.block_nil ?_
  intro mO uO hfO
  -- The two released frames are in the stack below `σ.sp`, apart from the signature.
  obtain hdI : ∀ R ∈ [Argon2.Arm.stkR s₁.sp (4 * [Reg.r12, Reg.lr].length)],
      Region.Disjoint ⟨State.addr (σ.gpr .r3), p.sigLen⟩ R := fun R hR => by
    rw [List.mem_singleton.mp hR, hm.sp]
    exact k4.symm.sub_right (Argon2.Arm.stkR_inner (sp := σ.sp) (a := 8) (k := 8) (b := entryStack) (by decide) hσ)
  rw [FrameStack.addr_sub' (by simp only [List.length_cons, List.length_nil]; omega_using [h16])] at hfO
  obtain hdO : ∀ R ∈ [Argon2.Arm.stkR σ.sp (4 * [Reg.r4, Reg.lr].length)],
      Region.Disjoint ⟨State.addr (σ.gpr .r3), p.sigLen⟩ R := fun R hR => by
    rw [List.mem_singleton.mp hR]
    exact k4.symm.sub_right (Argon2.Arm.stkR_sub (by decide) hσ)
  dsimp only
  obtain r4' : σ₄.gpr .lr = σ.gpr .lr := by rw [u₄.gpr, hA.cs .r4 (by decide) (by decide), hm.r4]
  obtain sp4 : σ₄.sp = σ.sp - BitVec.ofNat 32 8 := by rw [u₄.sp, hA.sp, hm.sp]
  obtain hw4 : σ₄.mem.readW (State.addr σ₄.sp) 32 = σ.gpr .r4 := by
    rw [sp4, u₄.mem]; exact r4_kept hpre hm hA.frame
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
  · have e0 := kE_gpr hm (r := .r0) (by decide) (by decide) (by decide) (by decide)
    obtain e1 := kE_gpr hm (r := .r1) (by decide) (by decide) (by decide) (by decide)
    obtain e2 := kE_gpr hm (r := .r2) (by decide) (by decide) (by decide) (by decide)
    obtain e3 := kE_gpr hm (r := .r3) (by decide) (by decide) (by decide) (by decide)
    obtain keySub : Region.Sub ⟨State.addr (σ.gpr .r0), p.skLen⟩ ⟨State.addr (σ.gpr .r0), keySize p p.skLen kf⟩ :=
      Region.sub_prefix (by have := len_le_size p p.skLen kf; omega_using [this])
    obtain b0 : bytesAt (pushed [.r12, .lr] s₁).mem _ _ = _ :=
      kE_bytes hpre hm (k1.sub_right keySub) (by have := len_le_size p p.skLen kf; omega_using [n1, this])
    obtain b1 : bytesAt (pushed [.r12, .lr] s₁).mem _ _ = _ := kE_bytes hpre hm k2 (by decide)
    obtain b2 : bytesAt (pushed [.r12, .lr] s₁).mem _ _ = _ := kE_bytes hpre hm k3 (by decide)
    show Outcome _ _ _
    have hpost' : Outcome _ _ _ := hpost
    simp only [State.withRegions_gpr, e0, e1, e2, e3] at hpost'
    simp only [State.withRegions_mem, State.callEntry_mem, b0, b1, b2] at hpost'
    obtain g0 : (popped .r4 (4 * [Reg.r4, .lr].length) σ₄).gpr .r0 = s₂.gpr .r0 := by
      rw [popped_gpr (by decide), u₄.other _ (by decide), popped_gpr (by decide)]
    rw [g0, Proof.MlKem.bytesAt_frame hfO hdO (by omega_using [n4]), u₄.mem]
    dsimp only
    rw [Proof.MlKem.bytesAt_frame hfl hdI (by omega_using [n4])]
    exact hpost'

/-! ## Constant time -/

/-- The moves before the call leak only the pointers. -/
theorem blockA_tr {p : Params} {kf : KeyForm} {P : State → State → Prop}
    (hP : ∀ x y, P x y → x.sp = y.sp ∧ x.gpr .r0 = y.gpr .r0) :
    RelCT isa P (.block (([.mov .r4 (.reg .lr)] : List Instr) ++ (rowsTo .lr .r12 p.skLen kf ++ ([.ldrSp .r12 8] : List Instr))))
      fun _ _ => True := by
  intro s₁ s₂ t₁ t₂ s₁' s₂' hp e₁ e₂
  refine ⟨?_, trivial⟩
  have key : ∀ {s s' : State} {t : List Leak}, Exec isa (.block (([.mov .r4 (.reg .lr)] : List Instr) ++
      (rowsTo .lr .r12 p.skLen kf ++ ([.ldrSp .r12 8] : List Instr)))) s t s' →
      ∃ a, execBlock isa (rowsTo .lr .r12 p.skLen kf) (s.setReg .r4 (s.gpr .lr)) = some a ∧ a.1.sp = s.sp ∧
        t = a.2 ++ [Leak.addr (State.addr (a.1.sp + BitVec.ofNat 32 8))] := by
    intro s s' t h
    rw [Exec.block_iff] at h
    simp only [List.cons_append, List.nil_append, execBlock] at h
    obtain ⟨⟨u, l⟩, h₁, eq⟩ := Option.map_eq_some_iff.mp h
    cases eq
    rw [execBlock_append] at h₁
    obtain ⟨⟨u₁, a₁⟩, h₂, g₁⟩ := Option.bind_eq_some_iff.mp h₁
    obtain ⟨⟨v₁, b₁⟩, f₁, k₁⟩ := Option.map_eq_some_iff.mp g₁
    cases k₁
    refine ⟨_, h₂, ?_, by rw [ldrSp_leak f₁]; rfl⟩
    exact (rowsTo_sp h₂).trans rfl
  obtain ⟨a, ha, sa, rfl⟩ := key e₁
  obtain ⟨b, hb, sb, rfl⟩ := key e₂
  obtain ⟨hs, h0⟩ := hP _ _ hp
  rw [rowsTo_leak (by decide) ha, rowsTo_leak (by decide) hb, sa, sb, hs, RegUpd.gpr_setReg_of_ne _ _ (by decide),
    RegUpd.gpr_setReg_of_ne _ _ (by decide), h0]

theorem entry_ct {p : Params} (h3 : Ok3 p) (kf : KeyForm) :
    ConstantTime isa (signE p kf entryStack).pre (signE p kf entryStack).pub
      (signEntry prims p kf) := by
  unfold signEntry entry
  refine RelCT.constantTime (RelCT.frame (fun s₁ s₂ h => h.2.2.2.2.2.2.2.1) ?_)
  refine RelCT.mono (P := fun a b => ∃ q : State × State, ((signE p kf entryStack).pre q.1 ∧
      (signE p kf entryStack).pre q.2 ∧ (signE p kf entryStack).pub q.1 q.2) ∧
      a = pushed [.r4, .lr] q.1 ∧ b = pushed [.r4, .lr] q.2) ?_
    (fun a b ⟨s₁, s₂, hp, pa, pb⟩ => ⟨(s₁, s₂), hp, Argon2.Arm.push_eq (by decide) pa,
      Argon2.Arm.push_eq (by decide) pb⟩) (fun _ _ h => h)
  refine RelCT.exists_ fun ⟨σ₁, σ₂⟩ => ?_
  refine RelCT.seq (RelCT.wp (F₁ := fun s => ((signE p kf entryStack).pre σ₁ ∧
      (signE p kf entryStack).pre σ₂ ∧ (signE p kf entryStack).pub σ₁ σ₂) ∧ Mid p kf σ₁ s)
    (F₂ := Mid p kf σ₂) (blockA_tr fun a b ⟨h, ha, hb⟩ => by
      rw [ha, hb, pushed_sp, pushed_sp, pushed_gpr, pushed_gpr, h.2.2.2.2.2.2.2.1]; exact ⟨rfl, h.2.2.1⟩)
    fun a b ⟨h, ha, hb⟩ => ⟨ha ▸ WP.mono (blockA_ok h.1) fun _ e => ⟨h, e⟩,
      hb ▸ blockA_ok h.2.1⟩) ?_
  obtain hc := rowB_pos h3
  refine RelCT.seq (Argon2.Arm.frameCall_rel (rs := [.r12, .lr]) (t := .r12) (by decide)
    (sign_correct prims_ok h3) (sign_ct prims_ok h3) (kRd p kf σ₁) σ₁.wr
    fun x y ⟨_, ⟨⟨h₁, h₂, hp⟩, m₁⟩, m₂⟩ => ?_)
    (block_nomem_tr fun i hi s => by simp only [List.mem_singleton] at hi; subst hi; rfl)
  obtain ⟨p0, p1, p2, p3, pa, psp, pl, pf⟩ := hp
  have h₂' := h₂
  obtain ⟨-, hwr₂, -⟩ := h₂'
  have h₁' := h₁
  obtain ⟨-, hwr₁, -⟩ := h₁'
  have ecv : cacheV p kf σ₁ = cacheV p kf σ₂ := by unfold cacheV rowsV; rw [pf, p0]
  obtain erd : kRd p kf σ₂ = kRd p kf σ₁ := by simp only [kRd, ← ecv, p0, p1, p2, psp]
  obtain ewr : σ₂.wr = σ₁.wr := by rw [hwr₁, hwr₂, p3, pa]
  obtain hEq : (pushed [.r12, .lr] y).callEntry.withRegions (kRd p kf σ₁) σ₁.wr = kE p kf σ₂ y := by
    simp only [kE, erd, ewr]
  obtain cov₂ := kE_covers h₂ m₂ hc
  rw [erd, ewr] at cov₂
  rw [hEq]
  refine ⟨by rw [m₁.sp, m₂.sp, psp], kE_pre h₁ m₁ hc, kE_pre h₂ m₂ hc, ?_, (kE_covers h₁ m₁ hc).1,
    (kE_covers h₁ m₁ hc).2, cov₂.1, cov₂.2⟩
  obtain g₁ : ∀ r, r ∉ linkRegs → r ≠ .r4 → r ≠ .r12 → r ≠ .lr →
      (kE p kf σ₁ x).gpr r = σ₁.gpr r := fun r a b c d => kE_gpr m₁ a b c d
  obtain g₂ : ∀ r, r ∉ linkRegs → r ≠ .r4 → r ≠ .r12 → r ≠ .lr →
      (kE p kf σ₂ y).gpr r = σ₂.gpr r := fun r a b c d => kE_gpr m₂ a b c d
  obtain keyB : ∀ (σ s : State), (signE p kf entryStack).pre σ → Mid p kf σ s →
      bytesAt (kE p kf σ s).mem (State.addr (σ.gpr .r0)) p.skLen = bytesAt σ.mem (State.addr (σ.gpr .r0)) p.skLen ∧
      bytesAt (kE p kf σ s).mem (State.addr (σ.gpr .r1)) 64 = bytesAt σ.mem (State.addr (σ.gpr .r1)) 64 ∧
      bytesAt (kE p kf σ s).mem (State.addr (σ.gpr .r2)) 32 = bytesAt σ.mem (State.addr (σ.gpr .r2)) 32 :=
    fun σ s hpre hm => by
      have hpre' := hpre
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, k1, k2, k3, -⟩ := hpre'
      exact ⟨kE_bytes hpre hm (k1.sub_right (Region.sub_prefix (by have := len_le_size p p.skLen kf; omega_using [this])))
        (by have := len_le_size p p.skLen kf; have := h₁.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; omega_arith),
        kE_bytes hpre hm k2 (by decide), kE_bytes hpre hm k3 (by decide)⟩
  obtain ⟨b₁0, b₁1, b₁2⟩ := keyB σ₁ x h₁ m₁
  obtain ⟨b₂0, b₂1, b₂2⟩ := keyB σ₂ y h₂ m₂
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [g₁ _ (by decide) (by decide) (by decide) (by decide), g₂ _ (by decide) (by decide) (by decide) (by decide), p0]
  · rw [g₁ _ (by decide) (by decide) (by decide) (by decide), g₂ _ (by decide) (by decide) (by decide) (by decide), p1]
  · rw [g₁ _ (by decide) (by decide) (by decide) (by decide), g₂ _ (by decide) (by decide) (by decide) (by decide), p2]
  · rw [g₁ _ (by decide) (by decide) (by decide) (by decide), g₂ _ (by decide) (by decide) (by decide) (by decide), p3]
  · rw [kE_arg0 h₁ m₁, kE_arg0 h₂ m₂, pa]
  · rw [kE_sp m₁, kE_sp m₂, psp]
  · rw [g₁ _ (by decide) (by decide) (by decide) (by decide), g₂ _ (by decide) (by decide) (by decide) (by decide),
      g₁ _ (by decide) (by decide) (by decide) (by decide), g₂ _ (by decide) (by decide) (by decide) (by decide),
      g₁ _ (by decide) (by decide) (by decide) (by decide), g₂ _ (by decide) (by decide) (by decide) (by decide),
      b₁0, b₁1, b₁2, b₂0, b₂1, b₂2]
    exact pl
  · rw [kE_arg1 h₁ m₁, kE_arg1 h₂ m₂, ecv]

end VG.Proof.MlDsa.Arm.Sign

end

end

/-!
# ML-DSA signing on ARMv7: verified

The entry `vg_mldsa*_sign`, a call of the kernel for an encoded key
(`signEntry`), is verified against `signContract`, including the first failing polynomial permitted by its rejection leakage.
-/

@[expose] public section

namespace VG.Proof.MlDsa.Arm.Sign

open VG VG.Arm VG.Impl.MlDsa.Arm.Sign
open VG.Proof.MlDsa.Sign
open VG.Spec.MlDsa
open VG.Spec.Sha3 (bytesAt)

/-- A state satisfying `signContract`'s precondition: `scratch` at `0x10000`, on the stack. -/
def signSat (p : Params) : State where
  gpr r := match r with
    | .r0 => 0x1000 | .r1 => 0x3000 | .r2 => 0x3100 | .r3 => 0x4000
    | _ => 0
  sp := 0x80000
  n := false
  z := false
  c := false
  v := false
  mem a := if a = 0x80002 then 1 else 0
  rd := [⟨0x1000, p.skLen⟩, ⟨0x3000, 64⟩, ⟨0x3100, 32⟩, ⟨0x80000, 4⟩]
  wr := [⟨0x4000, p.sigLen⟩, ⟨0x10000, 8 * scratchWords p⟩]

theorem signE_implies_of {p : Params} (hsat : ∃ s, (signContract p Arm.abi entryStack).pre s) :
    (signE p .encoded entryStack).Implies (signContract p Arm.abi entryStack) where
  pre := by
    intro s h
    sig_pre [signContract, signSig, signE, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val] at h
    obtain ⟨hsp, hsp4, hrd, hwr, d1, d2, d3, d4, d5, d6, d7, d8, d9, k1, k2, k3, k4, k5, -, n1, n2, n3, n4, n5⟩ := h
    simp only [Nat.mul_comm (scratchWords p) 8] at hwr d2 d4 d6 d7 d9 k5 n5
    exact ⟨hrd, hwr, d1, d2, d3, d4, d5, d6, d7, d8, d9, k1, k2, k3, k4, k5, n1, n2, n3, n4, n5, hsp, hsp4,
      trivial⟩
  post := by
    intro s s' _ h
    sig_post [signContract, signSig, signE, signK, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val]
    rw [VG.Proof.MlKem.Arm.setWidth_append32]
    exact h
  pub := by
    intro s₁ s₂ _ _ h
    sig_pub [signContract, signSig, signE, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val] at h
    obtain ⟨hsp, hb, h0, h1, h2, h3, h4⟩ := h
    exact ⟨h0, h1, h2, h3, h4, hsp, hb, rfl⟩
  sat := hsat

/-- `signContract`'s precondition is satisfiable with 48 bytes of stack, the
frame size of the model after the entry's 44. -/
theorem sign_sat {p : Params} (h3 : Ok3 p) : ∃ s, (signContract p Arm.abi 48).pre s := by
  rcases h3 with rfl | rfl | rfl
  · sig_implies_sat [signContract, signSig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val] [signSat]
      using signSat mlDsa44
  · sig_implies_sat [signContract, signSig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val] [signSat]
      using signSat mlDsa65
  · sig_implies_sat [signContract, signSig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val] [signSat]
      using signSat mlDsa87

theorem signE_implies {p : Params} (h3 : Ok3 p) :
    (signE p .encoded entryStack).Implies (signContract p Arm.abi entryStack) :=
  signE_implies_of (Arm.Scrub.sat_stack_le (by decide) (sign_sat h3))

/-- `vg_mldsa*_sign` against the contract `sign_message` calls it with. -/
theorem signE_verified {p : Params} (h3 : Ok3 p) :
    Verified Arm.target (Impl.MlDsa.Arm.Sign.sign prims p) (signE p .encoded entryStack) :=
  ⟨entry_correct h3 .encoded, entry_ct h3 .encoded, (signE_implies h3).sat_left⟩

theorem sign_verified {p : Params} (h3 : Ok3 p) :
    Verified Arm.target (Impl.MlDsa.Arm.Sign.sign prims p) (signContract p Arm.abi entryStack) :=
  Verified.of_correct (entry_correct h3 .encoded) (entry_ct h3 .encoded) (signE_implies h3)

end VG.Proof.MlDsa.Arm.Sign
