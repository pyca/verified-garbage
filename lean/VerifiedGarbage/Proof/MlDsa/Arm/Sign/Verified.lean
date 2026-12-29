module

import VerifiedGarbage.Proof.Framework.Arm.SavedFp
public import VerifiedGarbage.Proof.MlDsa.Arm.Sign.Inst
public import VerifiedGarbage.Proof.MlDsa.Arm.Sign.Top
public import VerifiedGarbage.Impl.MlDsa.Arm.Sign.Entry
import VerifiedGarbage.Proof.MlDsa.Arm.Sign.PhaseA
import VerifiedGarbage.Proof.MlDsa.Arm.Sign.PhaseDCT
import VerifiedGarbage.Proof.MlDsa.Arm.Sign.BlockTr
public import VerifiedGarbage.Proof.MlDsa.Arm.PreparedKey.Verified
public import VerifiedGarbage.Proof.MlDsa.Prepare
import VerifiedGarbage.Proof.Framework.RelCTAssoc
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
import VerifiedGarbage.Proof.Framework.Family

section

/-!
# ML-DSA signing on ARMv7: the calls of the core

`coreCall`, of which `vg_mldsa*_sign_prepared_matrix` consists and with which
`vg_mldsa*_sign` ends, calls the core (`Sign.core`) in a frame saving `r4` and
`lr`, with `lr` kept in `r4` across the call, and `scratch` pushed as its
argument on the stack: 16 bytes of stack above the core's 28.

It is verified against the core's own contract, `signK`, with that stack
(`coreCall_correct`, `coreCall_ct`), and so in every state that permits more
memory than that contract asks for (`call_ok`, `call_rel`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.Arm.Sign

open VG VG.Arm VG.Impl.MlDsa.Arm.Sign
open VG.Proof.MlDsa.Sign
open VG.Proof.MlDsa.Message (Within within_off within_base within_self)
open VG.Spec.MlDsa
open VG.Impl.MlDsa (KeyForm)
open VG.Spec.Sha3 (bytesAt)

theorem belowA_eq (sp : BitVec 32) (n : Nat) : belowA sp n = Argon2.Arm.stkR sp n := rfl

/-- The stack of the core. -/
abbrev coreStack : Nat := 28

/-! ## Before the call -/

/-- The state the core is called from, after the push of `σ`'s `r4` and
`lr`: `lr` kept in `r4`, and `scratch` in `r12`. -/
structure Mid (σ s : State) : Prop where
  gpr : ∀ r, r ≠ .r4 → r ≠ .r12 → s.gpr r = σ.gpr r
  r4 : s.gpr .r4 = σ.gpr .lr
  r12 : s.gpr .r12 = stackArg σ 0
  sp : s.sp = σ.sp - BitVec.ofNat 32 8
  mem : s.mem = (pushed [.r4, .lr] σ).mem
  rd : s.rd = σ.rd
  wr : s.wr = ⟨State.addr (σ.sp - BitVec.ofNat 32 8), 8⟩ :: σ.wr

theorem blockA_ok {p : Params} {σ : State} (hpre : (signK p entryStack).pre σ) :
    WP isa (.block [.mov .r4 (.reg .lr), .ldrSp .r12 8]) (pushed [.r4, .lr] σ) (Mid σ) := by
  obtain ⟨hrd, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hsp, hsp4, -⟩ := hpre
  have h8 : 8 ≤ σ.sp.toNat := by simp only [entryStack] at hsp; omega_using [hsp]
  have hst : Frame [Argon2.Arm.stkR σ.sp 8] σ.mem (pushed [.r4, .lr] σ).mem :=
    Argon2.Arm.pushed_stk (rs := [.r4, .lr]) (s := σ) (by simp only [List.length_cons, List.length_nil]; omega_using [h8])
  refine VG.Arm.Steps.wp_movr fun s₁ u₁ => ?_
  have esp : s₁.sp + BitVec.ofNat 32 8 = σ.sp := by
    rw [u₁.sp, pushed_sp]; exact BitVec.sub_add_cancel _ _
  refine VG.Proof.MdStream.Arm.wp_ldrSp (a := State.addr σ.sp) (by decide) (by rw [esp]) ?_ fun s₃ u₃ => WP.block_nil ?_
  · rw [u₁.rd, pushed_rd]
    refine ⟨⟨stackArgAddr σ 0, 4⟩, List.mem_append_left _ (by rw [hrd]; simp), ?_⟩
    simp [stackArgAddr, Region.Contains]
  refine ⟨fun r h4 h12 => by rw [u₃.other r h12, u₁.other r h4, pushed_gpr], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [u₃.other _ (by decide), u₁.gpr, pushed_gpr]
  · rw [u₃.gpr, u₁.mem, stackArg, stackArgAddr, show 4 * 0 = 0 from rfl, BitVec.add_zero]
    refine hst.readW (Region.contains_self _ _) (fun R hR => ?_) (by decide)
    simp only [List.mem_singleton] at hR; subst hR
    exact Offset.base_disjoint_below _ (by omega_using [])
  · rw [u₃.sp, u₁.sp, pushed_sp]; rfl
  · rw [u₃.mem, u₁.mem]
  · rw [u₃.rd, u₁.rd, pushed_rd]
  · rw [u₃.wr, u₁.wr, pushed_wr]; rfl

/-! ## The call -/

/-- The regions the core reads: the key, `μ`, `rnd` and its argument. -/
def kRd (p : Params) (σ : State) : List Region :=
  [⟨State.addr (σ.gpr .r0), keySize p p.skLen .matrix⟩, ⟨State.addr (σ.gpr .r1), 64⟩, ⟨State.addr (σ.gpr .r2), 32⟩,
    ⟨(belowA (σ.sp - BitVec.ofNat 32 8) 8).base, 4⟩]

/-- The state the core is entered in. -/
abbrev kE (p : Params) (σ s : State) : State :=
  (pushed [.r12, .lr] s).callEntry.withRegions (kRd p σ) σ.wr

/-- The stack the call uses, below `σ`'s stack pointer, holds the frames and the core's. -/
theorem sub_args {sp : BitVec 32} (h : entryStack ≤ sp.toNat) :
    Region.Sub ⟨(belowA (sp - BitVec.ofNat 32 8) 8).base, 4⟩ (belowA sp entryStack) :=
  fun x hx => (belowA_eq _ _ ▸ belowA_eq sp _ ▸ Argon2.Arm.stkR_inner (by decide) h :
    Region.Sub (belowA (sp - BitVec.ofNat 32 8) 8) (belowA sp entryStack)) x (Region.sub_prefix (by omega_using []) x hx)

theorem sub_kern {sp : BitVec 32} (h : entryStack ≤ sp.toNat) :
    Region.Sub (belowA (sp - BitVec.ofNat 32 8 - BitVec.ofNat 32 8) coreStack) (belowA sp entryStack) := by
  rw [belowA_eq, belowA_eq]
  obtain h8 : 8 ≤ sp.toNat := by simp only [entryStack] at h; omega_using [h]
  exact fun x hx => Argon2.Arm.stkR_inner (sp := sp) (a := 36) (k := 8) (b := entryStack) (by decide) h x
    (Argon2.Arm.stkR_inner (sp := sp - BitVec.ofNat 32 8) (a := coreStack) (k := 8) (b := 36) (by decide)
      (by rw [FrameStack.sub_toNat' h8]; simp only [entryStack] at h; omega_using [h]) x hx)

theorem sub_frames {sp : BitVec 32} (h : entryStack ≤ sp.toNat) :
    Region.Sub (Argon2.Arm.stkR sp 16) (belowA sp entryStack) := by
  rw [belowA_eq]; exact Argon2.Arm.stkR_sub (by decide) h

section
variable {p : Params} {σ s : State} (hpre : (signK p entryStack).pre σ) (hm : Mid σ s)
include hpre hm

omit hpre in
theorem kE_gpr {r : Reg} (hr : r ∉ linkRegs) (h4 : r ≠ .r4) (h12 : r ≠ .r12) :
    (kE p σ s).gpr r = σ.gpr r := by
  rw [State.withRegions_gpr, State.callEntry_gpr _ hr, pushed_gpr, hm.gpr r h4 h12]

theorem kE_sp8 : 8 ≤ s.sp.toNat := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hsp, -⟩ := hpre
  rw [hm.sp, FrameStack.sub_toNat' (by simp only [entryStack] at hsp; omega_using [hsp])]
  simp only [entryStack] at hsp; omega_using [hsp]

theorem kE_arg0 : stackArg (kE p σ s) 0 = stackArg σ 0 := by
  rw [Argon2.Arm.pushed_arg (by simp only [List.length_cons, List.length_nil]; have := kE_sp8 hpre hm; omega_using [this])
    (by decide)]
  exact hm.r12

theorem kE_argAddr : stackArgAddr (kE p σ s) 0 = (belowA (σ.sp - BitVec.ofNat 32 8) 8).base := by
  rw [Argon2.Arm.pushed_argAddr (by simp only [List.length_cons, List.length_nil]; have := kE_sp8 hpre hm; omega_using [this]),
    hm.sp]
  rfl

omit hpre in
theorem kE_sp : (kE p σ s).sp = σ.sp - BitVec.ofNat 32 8 - BitVec.ofNat 32 8 := by
  simp only [State.withRegions_sp, State.callEntry_sp, pushed_sp, hm.sp]; rfl

/-- The pushes keep memory but within 16 bytes below `σ`'s stack pointer. -/
theorem kE_mem : Frame [Argon2.Arm.stkR σ.sp 16] σ.mem (kE p σ s).mem := by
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

/-- The core sees the memory that the call's stack is apart from. -/
theorem kE_bytes {a : Addr} {len : Nat} (hd : (belowA σ.sp entryStack).Disjoint ⟨a, len⟩) (hl : len ≤ 2 ^ 64) :
    bytesAt (kE p σ s).mem a len = bytesAt σ.mem a len := by
  have hpre' := hpre
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hsp, -⟩ := hpre'
  exact VG.Proof.MlKem.bytesAt_frame (kE_mem hpre hm) (fun R hR => by
    simp only [List.mem_singleton] at hR; subst hR; exact (hd.symm.sub_right (sub_frames hsp))) hl

/-- The key, `μ` and `rnd`, on entry to the core. -/
theorem kE_ins : bytesAt (kE p σ s).mem (State.addr (σ.gpr .r0)) (keySize p p.skLen .matrix) =
      bytesAt σ.mem (State.addr (σ.gpr .r0)) (keySize p p.skLen .matrix) ∧
    bytesAt (kE p σ s).mem (State.addr (σ.gpr .r1)) 64 = bytesAt σ.mem (State.addr (σ.gpr .r1)) 64 ∧
    bytesAt (kE p σ s).mem (State.addr (σ.gpr .r2)) 32 = bytesAt σ.mem (State.addr (σ.gpr .r2)) 32 := by
  have hpre' := hpre
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, k1, k2, k3, -, -, n1, -⟩ := hpre'
  exact ⟨kE_bytes hpre hm k1 (by omega_using [n1]), kE_bytes hpre hm k2 (by decide), kE_bytes hpre hm k3 (by decide)⟩

/-- The core's precondition, on entry to it. -/
theorem kE_pre : (signK p coreStack).pre (kE p σ s) := by
  have hpre' := hpre
  obtain ⟨hrd, hwr, d1, d2, d3, d4, d5, d6, d7, d8, d9, k1, k2, k3, k4, k5, n1, n2, n3, n4, n5, hsp, hsp4, hq⟩ :=
    hpre'
  obtain e0 := kE_gpr (p := p) hm (r := .r0) (by decide) (by decide) (by decide)
  obtain e1 := kE_gpr (p := p) hm (r := .r1) (by decide) (by decide) (by decide)
  obtain e2 := kE_gpr (p := p) hm (r := .r2) (by decide) (by decide) (by decide)
  obtain e3 := kE_gpr (p := p) hm (r := .r3) (by decide) (by decide) (by decide)
  obtain ea0 := kE_arg0 hpre hm
  obtain eaa := kE_argAddr hpre hm
  obtain esp := kE_sp (p := p) hm
  have hσ : entryStack ≤ σ.sp.toNat := hsp
  obtain h16 : 16 ≤ σ.sp.toNat := by simp only [entryStack] at hσ; omega_arith
  obtain kS := sub_kern hσ
  obtain aS := sub_args hσ
  obtain espN : (σ.sp - BitVec.ofNat 32 8 - BitVec.ofNat 32 8).toNat = σ.sp.toNat - 16 := by
    rw [FrameStack.sub_toNat' (by rw [FrameStack.sub_toNat' (by omega_using [h16])]; omega_using [h16]), FrameStack.sub_toNat' (by omega_using [h16])]
    omega_using []
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try simp only [e0, e1, e2, e3, ea0, esp]
  · rw [State.withRegions_rd, eaa]; rfl
  · rw [State.withRegions_wr]; exact hwr
  · exact d1
  · exact d2
  · exact d3
  · exact d4
  · exact d5
  · exact d6
  · exact d7
  · rw [eaa]; exact k4.symm.sub_right aS
  · rw [eaa]; exact k5.symm.sub_right aS
  · exact k1.sub_left kS
  · exact k2.sub_left kS
  · exact k3.sub_left kS
  · exact k4.sub_left kS
  · exact k5.sub_left kS
  · exact n1
  · exact n2
  · exact n3
  · exact n4
  · exact n5
  · rw [espN]; simp only [entryStack, coreStack] at hσ ⊢; omega_arith
  · rw [espN]; omega_using [h16]
  · exact SecretHolds.congr (kE_ins hpre hm).1 hq

/-- The regions the core is given are the function's, and its argument. -/
theorem kE_covers : Covers (kRd p σ ++ σ.wr) ((pushed [.r12, .lr] s).rd ++ (pushed [.r12, .lr] s).wr) ∧
    Covers σ.wr (pushed [.r12, .lr] s).wr := by
  have hpre' := hpre
  obtain ⟨hrd, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := hpre'
  obtain h8 : 8 ≤ (σ.sp - BitVec.ofNat 32 8).toNat := by
    rw [← hm.sp]; exact kE_sp8 hpre hm
  refine ⟨VG.Proof.MlDsa.Arm.Message.covers_of_within fun r hr => ?_,
    fun a n ⟨R, hR, hc⟩ => ⟨R, by rw [pushed_wr, hm.wr]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hR), hc⟩⟩
  simp only [pushed_rd, pushed_wr, hm.rd, hm.wr, hm.sp, hrd]
  simp only [kRd, List.cons_append, List.nil_append, List.mem_cons] at hr
  rcases hr with rfl | rfl | rfl | rfl | hr
  · exact ⟨_, by simp, within_self _⟩
  · exact ⟨_, by simp, within_self _⟩
  · exact ⟨_, by simp, within_self _⟩
  · refine ⟨⟨State.addr (σ.sp - BitVec.ofNat 32 8 - BitVec.ofNat 32 8), 8⟩, by simp, ?_⟩
    show Within ⟨State.addr (σ.sp - BitVec.ofNat 32 8) - BitVec.ofNat 64 8, 4⟩ _
    rw [FrameStack.addr_sub' h8]; exact within_base _ (by omega_using [])
  · exact ⟨r, by simp [hr], within_self _⟩

end

/-! ## The function -/

theorem core_fp {p : Params} (h3 : Ok3 p) : noFp (core prims p) = true := by
  family_decide (rcases h3 with rfl | rfl | rfl) => lit_decide

theorem core_stack {p : Params} (h3 : Ok3 p) : FrameStack.armStack (core prims p) ≤ coreStack := by
  rcases h3 with rfl | rfl | rfl <;> decide +kernel

/-- The word `r4` was pushed to, by the frame, is kept by the call. -/
theorem r4_kept {p : Params} {σ s s₃ : State} (hpre : (signK p entryStack).pre σ)
    (hm : Mid σ s) (hf : Frame (σ.wr ++ [Argon2.Arm.stkR s.sp 36]) s.mem s₃.mem) :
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

theorem coreCall_correct {p : Params} (h3 : Ok3 p) (σ : State) (hpre : (signK p entryStack).pre σ) :
    ∃ t s', Exec isa (coreCall prims p) σ t s' ∧ abiPreserved σ s' ∧ (signK p entryStack).post σ s' := by
  have hpre' := hpre
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, k1, k2, k3, k4, -, n1, -, -, n4, -, hsp, -, -⟩ := hpre'
  have hσ : entryStack ≤ σ.sp.toNat := hsp
  obtain h16 : 16 ≤ σ.sp.toNat := by simp only [entryStack] at hσ; omega_arith
  unfold coreCall
  refine (WP.frame (rs := [.r4, .lr]) (r := .r4) (by decide)
    (by simp only [List.length_cons, List.length_nil]; omega_using [h16]) (by decide) ?_).elim
    fun t ⟨s', he, hq⟩ => ⟨t, s', he, hq⟩
  refine WP.seq (WP.mono (blockA_ok hpre) fun s₁ hm => ?_)
  obtain cov := kE_covers hpre hm
  refine WP.seq (Argon2.Arm.frameCall_ok (rs := [.r12, .lr]) (t := .r12) (by decide) (by decide) (by decide)
    (sign_correct prims_ok h3 (core_fp h3)) (K := 36)
    (by have := core_stack h3; simp only [List.length_cons, List.length_nil, coreStack] at this ⊢; omega_using [this])
    (by rw [hm.sp, FrameStack.sub_toNat' (by omega_using [h16])]; simp only [entryStack] at hσ; omega_arith)
    (kE_pre hpre hm) cov.1 cov.2 fun s₂ mL uL hfl hA hpost => ?_)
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
        rw [u₄.other r hl, hA.cs r hr hl, hm.gpr r h4 h12]
  · rw [popped_sp, sp4]; exact BitVec.sub_add_cancel _ _
  · have e0 := kE_gpr (p := p) hm (r := .r0) (by decide) (by decide) (by decide)
    obtain e1 := kE_gpr (p := p) hm (r := .r1) (by decide) (by decide) (by decide)
    obtain e2 := kE_gpr (p := p) hm (r := .r2) (by decide) (by decide) (by decide)
    obtain e3 := kE_gpr (p := p) hm (r := .r3) (by decide) (by decide) (by decide)
    obtain ⟨b0, b1, b2⟩ := kE_ins hpre hm
    replace b0 := encoding_congr b0
    simp only [kE, State.withRegions_mem, State.callEntry_mem] at b0 b1 b2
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

/-- The moves before the call leak only the stack pointer. -/
theorem blockA_tr {P : State → State → Prop} (hP : ∀ x y, P x y → x.sp = y.sp) :
    RelCT isa P (.block [.mov .r4 (.reg .lr), .ldrSp .r12 8]) fun _ _ => True := by
  intro s₁ s₂ t₁ t₂ s₁' s₂' hp e₁ e₂
  refine ⟨?_, trivial⟩
  have key : ∀ {s s' : State} {t : List Leak}, Exec isa (.block [.mov .r4 (.reg .lr), .ldrSp .r12 8]) s t s' →
      t = [Leak.addr (State.addr (s.sp + BitVec.ofNat 32 8))] := by
    intro s s' t h
    rw [Exec.block_iff, show ([.mov .r4 (.reg .lr), .ldrSp .r12 8] : List Instr) =
      [.mov .r4 (.reg .lr)] ++ [.ldrSp .r12 8] from rfl, execBlock_append,
      show execBlock isa [.mov .r4 (.reg .lr)] s = some (s.setReg .r4 (s.gpr .lr), []) from rfl, Option.bind_some] at h
    obtain ⟨⟨v, b⟩, f, k⟩ := Option.map_eq_some_iff.mp h
    cases k
    rw [ldrSp_leak f]; rfl
  rw [key e₁, key e₂, hP _ _ hp]

theorem coreCall_ct {p : Params} (h3 : Ok3 p) :
    ConstantTime isa (signK p entryStack).pre (signK p entryStack).pub (coreCall prims p) := by
  unfold coreCall
  refine RelCT.constantTime (RelCT.frame (fun s₁ s₂ h => h.2.2.2.2.2.2.2.1) ?_)
  refine RelCT.mono (P := fun a b => ∃ q : State × State, ((signK p entryStack).pre q.1 ∧
      (signK p entryStack).pre q.2 ∧ (signK p entryStack).pub q.1 q.2) ∧
      a = pushed [.r4, .lr] q.1 ∧ b = pushed [.r4, .lr] q.2) ?_
    (fun a b ⟨s₁, s₂, hp, pa, pb⟩ => ⟨(s₁, s₂), hp, Argon2.Arm.push_eq (by decide) pa,
      Argon2.Arm.push_eq (by decide) pb⟩) (fun _ _ h => h)
  refine RelCT.exists_ fun ⟨σ₁, σ₂⟩ => ?_
  refine RelCT.seq (RelCT.wp (F₁ := fun s => ((signK p entryStack).pre σ₁ ∧
      (signK p entryStack).pre σ₂ ∧ (signK p entryStack).pub σ₁ σ₂) ∧ Mid σ₁ s)
    (F₂ := Mid σ₂) (blockA_tr fun a b ⟨h, ha, hb⟩ => by
      rw [ha, hb, pushed_sp, pushed_sp, h.2.2.2.2.2.2.2.1])
    fun a b ⟨h, ha, hb⟩ => ⟨ha ▸ WP.mono (blockA_ok h.1) fun _ e => ⟨h, e⟩,
      hb ▸ blockA_ok h.2.1⟩) ?_
  refine RelCT.seq (Argon2.Arm.frameCall_rel (rs := [.r12, .lr]) (t := .r12) (by decide)
    (sign_correct prims_ok h3 (core_fp h3)) (sign_ct prims_ok h3) (kRd p σ₁) σ₁.wr
    fun x y ⟨_, ⟨⟨h₁, h₂, hp⟩, m₁⟩, m₂⟩ => ?_)
    (block_nomem_tr fun i hi s => by simp only [List.mem_singleton] at hi; subst hi; rfl)
  obtain ⟨p0, p1, p2, p3, pa, psp, pl, pf⟩ := hp
  have h₂' := h₂
  obtain ⟨-, hwr₂, -⟩ := h₂'
  have h₁' := h₁
  obtain ⟨-, hwr₁, -⟩ := h₁'
  obtain erd : kRd p σ₂ = kRd p σ₁ := by simp only [kRd, p0, p1, p2, psp]
  obtain ewr : σ₂.wr = σ₁.wr := by rw [hwr₁, hwr₂, p3, pa]
  obtain hEq : (pushed [.r12, .lr] y).callEntry.withRegions (kRd p σ₁) σ₁.wr = kE p σ₂ y := by
    simp only [kE, erd, ewr]
  obtain cov₂ := kE_covers h₂ m₂
  rw [erd, ewr] at cov₂
  rw [hEq]
  refine ⟨by rw [m₁.sp, m₂.sp, psp], kE_pre h₁ m₁, kE_pre h₂ m₂, ?_, (kE_covers h₁ m₁).1,
    (kE_covers h₁ m₁).2, cov₂.1, cov₂.2⟩
  obtain g₁ : ∀ r, r ∉ linkRegs → r ≠ .r4 → r ≠ .r12 → (kE p σ₁ x).gpr r = σ₁.gpr r := fun r a b c => kE_gpr m₁ a b c
  obtain g₂ : ∀ r, r ∉ linkRegs → r ≠ .r4 → r ≠ .r12 → (kE p σ₂ y).gpr r = σ₂.gpr r := fun r a b c => kE_gpr m₂ a b c
  obtain ⟨b₁0, b₁1, b₁2⟩ := kE_ins h₁ m₁
  obtain ⟨b₂0, b₂1, b₂2⟩ := kE_ins h₂ m₂
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [g₁ _ (by decide) (by decide) (by decide), g₂ _ (by decide) (by decide) (by decide), p0]
  · rw [g₁ _ (by decide) (by decide) (by decide), g₂ _ (by decide) (by decide) (by decide), p1]
  · rw [g₁ _ (by decide) (by decide) (by decide), g₂ _ (by decide) (by decide) (by decide), p2]
  · rw [g₁ _ (by decide) (by decide) (by decide), g₂ _ (by decide) (by decide) (by decide), p3]
  · rw [kE_arg0 h₁ m₁, kE_arg0 h₂ m₂, pa]
  · rw [kE_sp m₁, kE_sp m₂, psp]
  · rw [g₁ _ (by decide) (by decide) (by decide), g₂ _ (by decide) (by decide) (by decide),
      g₁ _ (by decide) (by decide) (by decide), g₂ _ (by decide) (by decide) (by decide),
      g₁ _ (by decide) (by decide) (by decide), g₂ _ (by decide) (by decide) (by decide),
      encoding_congr b₁0, b₁1, b₁2, encoding_congr b₂0, b₂1, b₂2]
    exact pl
  · rw [g₁ _ (by decide) (by decide) (by decide), g₂ _ (by decide) (by decide) (by decide),
      keyFlag_congr b₁0, keyFlag_congr b₂0]
    exact pf

/-! ## With more memory -/

/-- Verified code run from a state that permits more memory than its contract asks for. -/
theorem call_ok {c : Prog isa} {k : Contract isa}
    (hv : ∀ s, k.pre s → ∃ t s', Exec isa c s t s' ∧ abiPreserved s s' ∧ k.post s s')
    {s : State} {rd wr : List Region} (hpre : k.pre (s.withRegions rd wr))
    (hc : Covers (rd ++ wr) (s.rd ++ s.wr)) (hw : Covers wr s.wr) :
    WP isa c s fun s' => abiPreserved s s' ∧ ∃ s'', s''.gpr = s'.gpr ∧ s''.mem = s'.mem ∧
      k.post (s.withRegions rd wr) s'' := by
  obtain ⟨t, s₁, he, habi, hpost⟩ := hv _ hpre
  have he' := Exec.widen he (rd := s.rd) (wr := s.wr) (by simpa using hc) (by simpa using hw)
  exact ⟨t, _, he', ⟨habi.1, habi.2⟩, s₁, rfl, rfl, hpost⟩

theorem call_rel {c : Prog isa} {k : Contract isa}
    (hv : ∀ s, k.pre s → ∃ t s', Exec isa c s t s' ∧ abiPreserved s s' ∧ k.post s s')
    (hct : ConstantTime isa k.pre k.pub c) {P : State → State → Prop} (rd wr : State → List Region)
    (hP : ∀ s₁ s₂, P s₁ s₂ → k.pre (s₁.withRegions (rd s₁) (wr s₁)) ∧ k.pre (s₂.withRegions (rd s₂) (wr s₂)) ∧
      k.pub (s₁.withRegions (rd s₁) (wr s₁)) (s₂.withRegions (rd s₂) (wr s₂)) ∧
      Covers (rd s₁ ++ wr s₁) (s₁.rd ++ s₁.wr) ∧ Covers (wr s₁) s₁.wr ∧
      Covers (rd s₂ ++ wr s₂) (s₂.rd ++ s₂.wr) ∧ Covers (wr s₂) s₂.wr) :
    RelCT isa P c fun _ _ => True := by
  intro s₁ s₂ t₁ t₂ s₁' s₂' hp e₁ e₂
  obtain ⟨p₁, p₂, hpub, c₁, w₁, c₂, w₂⟩ := hP _ _ hp
  obtain ⟨_, f₁⟩ := trace_narrow hv p₁ c₁ w₁ e₁
  obtain ⟨_, f₂⟩ := trace_narrow hv p₂ c₂ w₂ e₂
  exact ⟨hct _ _ _ _ _ _ p₁ p₂ hpub f₁ f₂, trivial⟩

end VG.Proof.MlDsa.Arm.Sign

end

end

/-!
# ML-DSA signing on ARMv7: the functions

`vg_mldsa*_sign_prepared_matrix` is the call of the core with its own arguments. `vg_mldsa*_sign`
first makes the matrix key of its encoded key in `scratch`, after the core's
working space (`makeKey_ok`, `makeKey_tr`), whose flag depends on `ρ` alone, and then calls the core
with it. Both are verified against `signE`, and `vg_mldsa*_sign` against `signContract`.
-/

@[expose] public section

namespace VG.Proof.MlDsa.Arm.Sign

open VG VG.Arm VG.Impl.MlDsa.Arm.Sign
open VG.Proof.MlDsa.Sign
open VG.Proof.MlDsa.Message (Within within_off within_base within_self)
open VG.Spec.MlDsa
open VG.Impl.MlDsa (KeyForm KeyKind)
open VG.Spec.Sha3 (bytesAt)
open VG.Proof.MlDsa.Prepare (Prepared keyB)
open VG.Proof.MlDsa.Verify (vRho)
open VG.Proof.MlDsa.Arm.PreparedKey (EntryPre Ent2 prepStack)

/-- What the core may read and write, from a function's state. -/
abbrev rdC (p : Params) (s : State) : List Region :=
  [⟨State.addr (s.gpr .r0), keySize p p.skLen .matrix⟩, ⟨State.addr (s.gpr .r1), 64⟩, ⟨State.addr (s.gpr .r2), 32⟩,
    ⟨stackArgAddr s 0, 4⟩]
abbrev wrC (p : Params) (s : State) : List Region :=
  [⟨State.addr (s.gpr .r3), p.sigLen⟩, ⟨State.addr (stackArg s 0), 8 * kWords p⟩]

/-- The matrix key, in `scratch`, fits after the core's working space; and the preparation's working
space, after the words saved, before it. -/
theorem key_fits {p : Params} (h3 : Ok3 p) : keyOff p + keyB p .signing ≤ 8 * scratchWords p ∧
    16 + 8 * prepareScratchWords ≤ keyOff p ∧ keyOff p = 8 * kWords p := by
  rcases h3 with rfl | rfl | rfl <;> decide

theorem mem_params {p : Params} (h3 : Ok3 p) : p ∈ PreparedKey.params := by
  rcases h3 with rfl | rfl | rfl <;> simp [PreparedKey.params]

/-! ## With a matrix key -/

theorem kWords_matrix {p : Params} (h3 : Ok3 p) : 8 * kWords p ≤ 8 * matrixScratchWords p := by
  rcases h3 with rfl | rfl | rfl <;> decide

theorem prep_pre {p : Params} (h3 : Ok3 p) {σ : State} (h : (signE p .matrix entryStack).pre σ) :
    (signK p entryStack).pre (σ.withRegions (rdC p σ) (wrC p σ)) := by
  obtain ⟨hrd, hwr, d1, d2, d3, d4, d5, d6, d7, d8, d9, k1, k2, k3, k4, k5, n1, n2, n3, n4, n5, hsp, hsp4, hq⟩ := h
  have hle : 8 * kWords p ≤ 8 * matrixScratchWords p := kWords_matrix h3
  have sS : Region.Sub ⟨State.addr (stackArg σ 0), 8 * kWords p⟩ ⟨State.addr (stackArg σ 0), 8 * matrixScratchWords p⟩ :=
    Region.sub_prefix hle
  exact ⟨rfl, rfl, d1, d2.sub_right sS, d3, d4.sub_right sS, d5, d6.sub_right sS, d7.sub_right sS, d8, d9.sub_left sS,
    k1, k2, k3, k4, k5.sub_right sS, n1, n2, n3, n4, Nat.le_trans (Nat.add_le_add_left hle _) n5, hsp, hsp4, hq⟩

theorem prep_covers {p : Params} (h3 : Ok3 p) {σ : State} (h : (signE p .matrix entryStack).pre σ) :
    Covers (rdC p σ ++ wrC p σ) (σ.rd ++ σ.wr) ∧ Covers (wrC p σ) σ.wr := by
  obtain ⟨hrd, hwr, -⟩ := h
  have hle : 8 * kWords p ≤ 8 * matrixScratchWords p := kWords_matrix h3
  have w : Covers (wrC p σ) σ.wr := by
    rw [hwr]
    refine VG.Proof.MlDsa.Arm.Message.covers_of_within fun r hr => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨_, List.mem_cons_self .., within_self _⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), within_base _ hle⟩
  exact ⟨Covers.append_left (hrd ▸ Covers.left (Covers.refl _)) (Covers.right w), w⟩

theorem signPrepared_correct {p : Params} (h3 : Ok3 p) (σ : State) (hpre : (signE p .matrix entryStack).pre σ) :
    ∃ t s', Exec isa (signPrepared prims p) σ t s' ∧ abiPreserved σ s' ∧ (signE p .matrix entryStack).post σ s' := by
  obtain ⟨c, w⟩ := prep_covers h3 hpre
  obtain ⟨t, s', he, ha, s'', g, m, hq⟩ := call_ok (coreCall_correct h3) (prep_pre h3 hpre) c w
  refine ⟨t, s', he, ha, ?_⟩
  have hq : Outcome _ (s''.gpr .r0) (bytesAt s''.mem _ _) := hq
  rw [g, m] at hq
  exact hq

theorem signPrepared_ct {p : Params} (h3 : Ok3 p) :
    ConstantTime isa (signE p .matrix entryStack).pre (signE p .matrix entryStack).pub (signPrepared prims p) :=
  RelCT.constantTime (call_rel (coreCall_correct h3) (coreCall_ct h3) (rdC p) (wrC p) fun _ _ ⟨h₁, h₂, hp⟩ =>
    ⟨prep_pre h3 h₁, prep_pre h3 h₂, hp, (prep_covers h3 h₁).1, (prep_covers h3 h₁).2, (prep_covers h3 h₂).1,
      (prep_covers h3 h₂).2⟩)

/-! ## Making the key -/

section
variable {p : Params} {σ : State} (h3 : Ok3 p) (hpre : (signE p .encoded entryStack).pre σ)

/-- `scratch`. -/
abbrev sA (σ : State) : BitVec 32 := stackArg σ 0

include hpre in
/-- An address in `scratch`. -/
theorem s_addr {o : Nat} (ho : o < 8 * scratchWords p) :
    State.addr (sA σ + BitVec.ofNat 32 o) = State.addr (sA σ) + BitVec.ofNat 64 o := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, n5, -⟩ := hpre
  have n5 : (sA σ).toNat + 8 * scratchWords p ≤ 2 ^ 32 := n5
  exact addr_add (by omega_using [n5, ho])

include hpre in
theorem s_sub {o l : Nat} (ho : o + l ≤ 8 * scratchWords p) (hl : 0 < l) :
    Region.Sub ⟨State.addr (sA σ + BitVec.ofNat 32 o), l⟩ ⟨State.addr (sA σ), 8 * scratchWords p⟩ := by
  rw [s_addr hpre (by omega_using [ho, hl])]; exact Offset.sub_base _ ho

/-- The words saved. -/
abbrev savedW (σ : State) : List (BitVec 32) := [σ.gpr .r1, σ.gpr .r2, σ.gpr .r3, σ.gpr .lr]

/-- Before the preparation. -/
structure PreS (p : Params) (σ s : State) : Prop where
  gpr : ∀ r, r ≠ .r1 → r ≠ .r2 → r ≠ .r12 → s.gpr r = σ.gpr r
  r1 : s.gpr .r1 = sA σ + BitVec.ofNat 32 (keyOff p)
  r2 : s.gpr .r2 = sA σ + BitVec.ofNat 32 16
  mem : s.mem = storeWords σ.mem (sA σ) (savedW σ)
  rd : s.rd = σ.rd
  wr : s.wr = σ.wr
  sp : s.sp = σ.sp

include hpre in
theorem arg_in {s : State} (hrd : s.rd = σ.rd) (hsp : s.sp = σ.sp) :
    InRegions (s.rd ++ s.wr) (State.addr (s.sp + BitVec.ofNat 32 0)) 4 := by
  obtain ⟨hr, -⟩ := hpre
  rw [hrd, hsp, hr]
  exact ⟨⟨stackArgAddr σ 0, 4⟩, by simp, Region.contains_self _ _⟩

include h3 hpre in
theorem makePre_ok : WP isa (.block (makePre p)) σ (PreS p σ) := by
  have hf := key_fits h3
  have hw : σ.wr = [⟨State.addr (σ.gpr .r3), p.sigLen⟩, ⟨State.addr (sA σ), 8 * scratchWords p⟩] := hpre.2.1
  have inw : ∀ {s : State} {o : Nat}, s.wr = σ.wr → o + 4 ≤ 16 → InRegions s.wr (State.addr (sA σ + BitVec.ofNat 32 o)) 4 :=
    fun {s o} h ho => ⟨⟨State.addr (sA σ), 8 * scratchWords p⟩, by rw [h, hw]; simp, by
      rw [s_addr hpre (by omega_using [hf, ho])]; exact Offset.contains_base _ (by omega_using [hf, ho]) (by omega_using [ho])⟩
  refine WP.block_append_iff.mpr ?_
  refine VG.Proof.MdStream.Arm.wp_ldrSp (by decide) rfl (arg_in hpre rfl rfl) fun s₁ u₁ => ?_
  have e12 : s₁.gpr .r12 = sA σ := u₁.gpr
  refine Steps.wp_str (by decide) (by rw [e12]) (inw (o := 0) u₁.wr (by decide)) fun s₂ u₂ =>
    Steps.wp_str (by decide) (by rw [u₂.gpr, e12]) (inw (o := 4) (u₂.wr.trans u₁.wr) (by decide)) fun s₃ u₃ =>
    Steps.wp_str (by decide) (by rw [u₃.gpr, u₂.gpr, e12]) (inw (o := 8) (u₃.wr.trans (u₂.wr.trans u₁.wr)) (by decide)) fun s₄ u₄ =>
    Steps.wp_str (by decide) (by rw [u₄.gpr, u₃.gpr, u₂.gpr, e12]) (inw (o := 12) (u₄.wr.trans (u₃.wr.trans (u₂.wr.trans u₁.wr))) (by decide))
      fun s₅ u₅ => WP.block_nil ?_
  have g5 : s₅.gpr = s₁.gpr := by rw [u₅.gpr, u₄.gpr, u₃.gpr, u₂.gpr]
  refine WP.block_append_iff.mpr (WP.mono (lea_ok .r1 (.r12, keyOff p) (show Reg.r12 ≠ .r1 by decide) s₅) fun s₆ ⟨g₆, k₆⟩ =>
    WP.mono (lea_ok .r2 (.r12, 16) (show Reg.r12 ≠ .r2 by decide) s₆) fun s₇ ⟨g₇, k₇⟩ => ?_)
  dsimp only at g₆ g₇
  refine ⟨fun r h1 h2 h12 => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [k₇.gpr r (by simpa using h2), k₆.gpr r (by simpa using h1), g5, u₁.other r h12]
  · rw [k₇.gpr .r1 (by decide), g₆, g5, e12]
  · rw [g₇, k₆.gpr .r12 (by decide), g5, e12]
  · rw [k₇.mem, k₆.mem, u₅.mem, u₄.mem, u₃.mem, u₂.mem, u₁.mem, u₄.gpr, u₃.gpr, u₂.gpr, u₁.other _ (by decide),
      u₁.other _ (by decide), u₁.other _ (by decide), u₁.other _ (by decide)]
    simp only [storeWords, BitVec.add_zero, BitVec.add_assoc]
    rfl
  · rw [k₇.rd, k₆.rd, u₅.rd, u₄.rd, u₃.rd, u₂.rd, u₁.rd]
  · rw [k₇.wr, k₆.wr, u₅.wr, u₄.wr, u₃.wr, u₂.wr, u₁.wr]
  · rw [k₇.sp, k₆.sp, u₅.sp, u₄.sp, u₃.sp, u₂.sp, u₁.sp]

/-- The preparation, as a contract. -/
def prepC (p : Params) : Contract isa where
  pre := EntryPre p .signing
  post s s' := Prepared p .signing (bytesAt s.mem (State.addr (s.gpr .r0)) p.skLen) s'.mem (State.addr (s.gpr .r1))
  pub x y := x.sp = y.sp ∧ x.gpr .r0 = y.gpr .r0 ∧ x.gpr .r1 = y.gpr .r1 ∧ x.gpr .r2 = y.gpr .r2 ∧
    vRho (bytesAt x.mem (State.addr (x.gpr .r0)) p.skLen) = vRho (bytesAt y.mem (State.addr (y.gpr .r0)) p.skLen)

abbrev prepCode (p : Params) : Prog isa := Impl.MlDsa.Arm.PreparedKey.prepare prims p .signing

include h3 in
theorem prepC_correct : ∀ s, (prepC p).pre s → ∃ t s', Exec isa (prepCode p) s t s' ∧ abiPreserved s s' ∧
    (prepC p).post s s' := fun _ h => PreparedKey.prepare_correct (mem_params h3) h

include h3 in
theorem prepC_ct : ConstantTime isa (prepC p).pre (prepC p).pub (prepCode p) :=
  RelCT.constantTime (RelCT.mono (PreparedKey.prepare_tr (mem_params h3) .signing) (fun _ _ h => h) fun _ _ h => h)

include h3 in
theorem prep_stack : FrameStack.armStack (prepCode p) ≤ entryStack := by
  rcases h3 with rfl | rfl | rfl <;> decide +kernel

/-- What the preparation may read and write. -/
abbrev rdP (p : Params) (σ : State) : List Region := [⟨State.addr (σ.gpr .r0), p.skLen⟩]
abbrev wrP (p : Params) (σ : State) : List Region :=
  [⟨State.addr (sA σ + BitVec.ofNat 32 (keyOff p)), keyB p .signing⟩,
    ⟨State.addr (sA σ + BitVec.ofNat 32 16), 8 * prepareScratchWords⟩]

theorem keyB_pos (p : Params) : 0 < keyB p .signing := by
  have : p.skLen + 8 ≤ keyB p .signing := MatrixKey.len_le p p.skLen
  omega_using [this]

section
include h3 hpre

theorem key_sub : Region.Sub ⟨State.addr (sA σ + BitVec.ofNat 32 (keyOff p)), keyB p .signing⟩
    ⟨State.addr (sA σ), 8 * scratchWords p⟩ :=
  s_sub hpre (key_fits h3).1 (keyB_pos p)

theorem tmp_sub : Region.Sub ⟨State.addr (sA σ + BitVec.ofNat 32 16), 8 * prepareScratchWords⟩
    ⟨State.addr (sA σ), 8 * scratchWords p⟩ :=
  s_sub hpre (by have := key_fits h3; omega_using [this]) (by decide)

/-- The stack does not wrap, and the key and the words saved are apart from it. -/
theorem prepE_pre {s : State} (h : PreS p σ s) : (prepC p).pre (s.callEntry.withRegions (rdP p σ) (wrP p σ)) := by
  have hf := key_fits h3
  have kS := key_sub h3 hpre
  have tS := tmp_sub h3 hpre
  have ka := s_addr hpre (o := keyOff p) (by have := keyB_pos p; omega_using [hf, this])
  have ta := s_addr hpre (o := 16) (by have := keyB_pos p; omega_using [hf, this])
  have hpre' := hpre
  obtain ⟨hrd, hwr, d1, d2, d3, d4, d5, d6, d7, d8, d9, k1, k2, k3, k4, k5, n1, n2, n3, n4, n5, hsp, hsp4, -⟩ := hpre'
  have n5 : (sA σ).toNat + 8 * scratchWords p ≤ 2 ^ 32 := n5
  have hB : 16 < 2 ^ 32 ∧ keyOff p < 2 ^ 32 := by have := keyB_pos p; omega_using [hf, n5, this]
  have tn : ∀ {o l : Nat}, o + l ≤ 8 * scratchWords p → 0 < l → (sA σ + BitVec.ofNat 32 o).toNat + l ≤ 2 ^ 32 := by
    intro o l ho hl
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := o) (by omega_using [n5, ho, hl]),
      Nat.mod_eq_of_lt (by omega_using [n5, ho, hl])]
    omega_using [n5, ho]
  have e0 : (s.callEntry.withRegions (rdP p σ) (wrP p σ)).gpr .r0 = σ.gpr .r0 := by
    rw [State.withRegions_gpr, State.callEntry_gpr _ (by decide), h.gpr .r0 (by decide) (by decide) (by decide)]
  have e1 : (s.callEntry.withRegions (rdP p σ) (wrP p σ)).gpr .r1 = sA σ + BitVec.ofNat 32 (keyOff p) := by
    rw [State.withRegions_gpr, State.callEntry_gpr _ (by decide), h.r1]
  have e2 : (s.callEntry.withRegions (rdP p σ) (wrP p σ)).gpr .r2 = sA σ + BitVec.ofNat 32 16 := by
    rw [State.withRegions_gpr, State.callEntry_gpr _ (by decide), h.r2]
  have es : (s.callEntry.withRegions (rdP p σ) (wrP p σ)).sp = σ.sp := by
    rw [State.withRegions_sp, State.callEntry_sp, h.sp]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp only [e0, e1, e2, es]
  · exact hsp
  · rfl
  · rfl
  · exact d2.sub_right kS
  · exact d2.sub_right tS
  · rw [ka, ta]
    have hp : 16 + 8 * prepareScratchWords ≤ 2 ^ 64 := by omega_using [hf, n5]
    exact Offset.disjoint _ (.inr hf.2.1) (by omega_using [hf, n5]) hp
  · exact k1
  · exact k5.sub_right kS
  · exact k5.sub_right tS
  · exact n1
  · exact tn hf.1 (keyB_pos p)
  · have hp : 16 + 8 * prepareScratchWords ≤ 8 * scratchWords p := by omega_using [hf]
    exact tn hp (by show 0 < 8 * prepareScratchWords; decide)

theorem prepE_covers {s : State} (h : PreS p σ s) :
    Covers (rdP p σ ++ wrP p σ) (s.rd ++ s.wr) ∧ Covers (wrP p σ) s.wr := by
  obtain ⟨hrd, hwr, -⟩ := id hpre
  have kS := key_sub h3 hpre
  have tS := tmp_sub h3 hpre
  have hf := key_fits h3
  have w : Covers (wrP p σ) s.wr := by
    rw [h.wr, hwr]
    simp only [wrP]
    rw [s_addr hpre (o := keyOff p) (by have := keyB_pos p; omega_using [hf, this]),
      s_addr hpre (o := 16) (by have := keyB_pos p; omega_using [hf, this])]
    refine VG.Proof.MlDsa.Arm.Message.covers_of_within fun r hr => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), within_off _ hf.1⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), within_off _ (by show _ ≤ 8 * scratchWords p; omega_using [hf])⟩
  refine ⟨Covers.append_left ?_ (Covers.right w), w⟩
  rw [h.rd, hrd]
  exact fun a n ⟨R, hR, hc⟩ => ⟨R, List.mem_append_left _ (by
    rw [List.mem_singleton.mp hR]; exact List.mem_cons_self ..), hc⟩

/-- What the words saved change. -/
theorem PreS.frame {s : State} (h : PreS p σ s) : Frame [⟨State.addr (sA σ), 16⟩] σ.mem s.mem := by
  have hf := key_fits h3
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, n5, -⟩ := id hpre
  have n5 : (sA σ).toNat + 8 * scratchWords p ≤ 2 ^ 32 := n5
  rw [h.mem]
  exact FrameStack.storeWords_frame (savedW σ) σ.mem (sA σ) (by simp only [List.length_cons, List.length_nil]; omega_using [hf, n5])

/-- What the preparation leaves. -/
structure CallS (p : Params) (σ s : State) : Prop where
  pres : ∀ r ∈ preserved, r ≠ .lr → s.gpr r = σ.gpr r
  rd : s.rd = σ.rd
  wr : s.wr = σ.wr
  sp : s.sp = σ.sp
  frame : Frame [⟨State.addr (sA σ), 8 * scratchWords p⟩, belowA σ.sp entryStack] σ.mem s.mem
  words : ∀ i (hi : i < 4), s.mem.readW (State.addr (sA σ + BitVec.ofNat 32 (4 * i))) 32 = (savedW σ)[i]'(by simpa using hi)
  key : Prepared p .signing (bytesAt σ.mem (State.addr (σ.gpr .r0)) p.skLen) s.mem
    (State.addr (sA σ + BitVec.ofNat 32 (keyOff p)))

theorem prepCall_of {n : String} {c : Prog isa} (hv : ∀ s, (prepC p).pre s → ∃ t s', Exec isa c s t s' ∧ abiPreserved s s' ∧
    (prepC p).post s s') (hst : FrameStack.armStack c ≤ entryStack) {s : State} (h : PreS p σ s) :
    WP isa (.call n c) s (CallS p σ) := by
  have hf := key_fits h3
  have kS := key_sub h3 hpre
  have tS := tmp_sub h3 hpre
  have hF := h.frame h3 hpre
  obtain ⟨hrd, hwr, d1, d2, d3, d4, d5, d6, d7, d8, d9, k1, k2, k3, k4, k5, n1, n2, n3, n4, n5, hsp, hsp4, -⟩ := id hpre
  have n5 : (sA σ).toNat + 8 * scratchWords p ≤ 2 ^ 32 := n5
  have hsp : entryStack ≤ σ.sp.toNat := hsp
  have sS : ∀ n, n ≤ entryStack → Region.Sub (FrameStack.belowA s.sp n) (belowA σ.sp entryStack) := fun n hn => by
    rw [h.sp, FrameStack.belowA, FrameStack.addr_sub' (Nat.le_trans hn hsp)]; exact Argon2.Arm.stkR_sub hn hsp
  replace sS := sS _ hst
  obtain ⟨cv, w⟩ := prepE_covers h3 hpre h
  refine FrameStack.WP.callF hv (prepE_pre h3 hpre h) cv w (by rw [h.sp]; exact Nat.le_trans hst hsp)
    fun s' gr gw gs gf gp hq => ?_
  have frW : ∀ R ∈ wrP p σ ++ [FrameStack.belowA s.sp (FrameStack.armStack c)],
      ∃ R' ∈ [(⟨State.addr (sA σ), 8 * scratchWords p⟩ : Region), belowA σ.sp entryStack], Region.Sub R R' := by
    intro R hR
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hR
    rcases hR with rfl | rfl | rfl
    · exact ⟨_, List.mem_cons_self .., kS⟩
    · exact ⟨_, List.mem_cons_self .., tS⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), sS⟩
  refine ⟨fun r hr hl => ?_, gr.trans h.rd, gw.trans h.wr, gs.trans h.sp, Frame.trans (hF.sub fun R hR => ?_) (gf.sub frW),
    fun i hi => ?_, ?_⟩
  · have : r ≠ .r1 ∧ r ≠ .r2 ∧ r ≠ .r12 := by revert hr; cases r <;> decide
    rw [gp r hr hl, h.gpr r this.1 this.2.1 this.2.2]
  · rw [List.mem_singleton.mp hR]
    exact ⟨_, List.mem_cons_self .., Region.sub_prefix (by omega_using [hf])⟩
  · have hW : Region.Sub ⟨State.addr (sA σ + BitVec.ofNat 32 (4 * i)), 4⟩ ⟨State.addr (sA σ), 8 * scratchWords p⟩ :=
      s_sub hpre (by omega_using [hf, hi]) (by decide)
    have ha := s_addr hpre (o := 4 * i) (by omega_using [hf, hi])
    rw [gf.readW (Region.contains_self _ _) (fun R hR => ?_) (by decide), h.mem]
    · exact Argon2.Arm.storeWords_readW _ _ _ (by simp only [List.length_cons, List.length_nil]; omega_using [hf, n5, keyB_pos p]) (by simpa using hi)
    · simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hR
      rcases hR with rfl | rfl | rfl
      · rw [ha, s_addr hpre (o := keyOff p) (by have := keyB_pos p; omega_using [hf, this])]
        exact Offset.disjoint _ (.inl (by omega_using [hf, hi])) (by omega_using [hi]) (by omega_using [hf, n5])
      · rw [ha, s_addr hpre (o := 16) (by have := keyB_pos p; omega_using [hf, this])]
        exact Offset.disjoint _ (.inl (by omega_using [hf, hi])) (by omega_using [hi]) (by omega_using [hf, n5])
      · exact (k5.symm.sub_left hW).sub_right sS
  · have q : Prepared p .signing (bytesAt s.mem _ p.skLen) s'.mem _ := hq
    have g0 : (s.callEntry.withRegions (rdP p σ) (wrP p σ)).gpr .r0 = σ.gpr .r0 := by
      rw [State.withRegions_gpr, State.callEntry_gpr _ (by decide), h.gpr .r0 (by decide) (by decide) (by decide)]
    have g1 : (s.callEntry.withRegions (rdP p σ) (wrP p σ)).gpr .r1 = sA σ + BitVec.ofNat 32 (keyOff p) := by
      rw [State.withRegions_gpr, State.callEntry_gpr _ (by decide), h.r1]
    rw [g0, g1, VG.Proof.MlKem.bytesAt_frame hF (fun R hR => by
      rw [List.mem_singleton.mp hR]; exact d2.sub_right (Region.sub_prefix (by show 16 ≤ 8 * scratchWords p; omega_using [hf]))) (by
      have := len_le_size p p.skLen .encoded; omega_using [n1, this])] at q
    exact q

theorem prepCall_ok {s : State} (h : PreS p σ s) : WP isa (.call (prepareName p) (prepCode p)) s (CallS p σ) :=
  prepCall_of h3 hpre (prepC_correct h3) (prep_stack h3) h

end

/-! ## The call with the key made -/

/-- With the matrix key made. -/
structure Made (p : Params) (σ s : State) : Prop where
  pres : ∀ r ∈ preserved, s.gpr r = σ.gpr r
  r0 : s.gpr .r0 = sA σ + BitVec.ofNat 32 (keyOff p)
  r1 : s.gpr .r1 = σ.gpr .r1
  r2 : s.gpr .r2 = σ.gpr .r2
  r3 : s.gpr .r3 = σ.gpr .r3
  rd : s.rd = σ.rd
  wr : s.wr = σ.wr
  sp : s.sp = σ.sp
  frame : Frame [⟨State.addr (sA σ), 8 * scratchWords p⟩, belowA σ.sp entryStack] σ.mem s.mem
  key : Prepared p .signing (bytesAt σ.mem (State.addr (σ.gpr .r0)) p.skLen) s.mem (State.addr (s.gpr .r0))

section

/-- Memory apart from `scratch` and the stack is kept. -/
theorem kept {m : Mem} (hF : Frame [⟨State.addr (sA σ), 8 * scratchWords p⟩, belowA σ.sp entryStack] σ.mem m) {a : Addr}
    {len : Nat} (h1 : Region.Disjoint ⟨a, len⟩ ⟨State.addr (sA σ), 8 * scratchWords p⟩)
    (h2 : (belowA σ.sp entryStack).Disjoint ⟨a, len⟩) (hl : len ≤ 2 ^ 64) : bytesAt m a len = bytesAt σ.mem a len :=
  VG.Proof.MlKem.bytesAt_frame hF (fun R hR => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hR
    rcases hR with rfl | rfl
    · exact h1
    · exact h2.symm) hl

include hpre in
theorem arg_kept {m : Mem} (hF : Frame [⟨State.addr (sA σ), 8 * scratchWords p⟩, belowA σ.sp entryStack] σ.mem m) :
    m.readW (State.addr (σ.sp + BitVec.ofNat 32 0)) 32 = sA σ := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, d9, -⟩ := hpre
  refine hF.readW (r := ⟨stackArgAddr σ 0, 4⟩) (Region.contains_self _ _) (fun R hR => ?_) (by decide)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hR
  rcases hR with rfl | rfl
  · exact d9.symm
  · rw [stackArgAddr, show 4 * 0 = 0 from rfl, BitVec.add_zero]
    exact Offset.base_disjoint_below _ (by decide)

end

include h3 hpre in
theorem makePost_ok {s : State} (h : CallS p σ s) : WP isa (.block (makePost p)) s (Made p σ) := by
  have hf := key_fits h3
  have hw : σ.wr = [⟨State.addr (σ.gpr .r3), p.sigLen⟩, ⟨State.addr (sA σ), 8 * scratchWords p⟩] := hpre.2.1
  have inr : ∀ {s : State} {o : Nat}, s.wr = σ.wr → o + 4 ≤ 16 →
      InRegions (s.rd ++ s.wr) (State.addr (sA σ + BitVec.ofNat 32 o)) 4 :=
    fun {s o} h ho => ⟨⟨State.addr (sA σ), 8 * scratchWords p⟩, List.mem_append_right _ (by rw [h, hw]; simp), by
      rw [s_addr hpre (by omega_using [hf, ho])]; exact Offset.contains_base _ (by omega_using [hf, ho]) (by omega_using [ho])⟩
  refine WP.block_append_iff.mpr ?_
  refine VG.Proof.MdStream.Arm.wp_ldrSp (by decide) rfl (arg_in hpre h.rd h.sp) fun s₁ u₁ => ?_
  have e12 : s₁.gpr .r12 = sA σ := by rw [u₁.gpr, h.sp]; exact arg_kept hpre h.frame
  have w1 := u₁.wr.trans h.wr
  refine Steps.wp_ldr (by decide) (by rw [e12]) (inr (o := 0) w1 (by decide)) fun s₂ u₂ =>
    Steps.wp_ldr (by decide) (by rw [u₂.other _ (by decide), e12]) (inr (o := 4) (u₂.wr.trans w1) (by decide)) fun s₃ u₃ =>
    Steps.wp_ldr (by decide) (by rw [u₃.other _ (by decide), u₂.other _ (by decide), e12])
      (inr (o := 8) (u₃.wr.trans (u₂.wr.trans w1)) (by decide)) fun s₄ u₄ =>
    Steps.wp_ldr (by decide) (by rw [u₄.other _ (by decide), u₃.other _ (by decide), u₂.other _ (by decide), e12])
      (inr (o := 12) (u₄.wr.trans (u₃.wr.trans (u₂.wr.trans w1))) (by decide)) fun s₅ u₅ => WP.block_nil ?_
  have m5 : s₅.mem = s.mem := by rw [u₅.mem, u₄.mem, u₃.mem, u₂.mem, u₁.mem]
  refine WP.mono (lea_ok .r0 (.r12, keyOff p) (show Reg.r12 ≠ .r0 by decide) s₅) fun s₆ ⟨g₆, k₆⟩ => ?_
  dsimp only at g₆
  have g0 : s₆.gpr .r0 = sA σ + BitVec.ofNat 32 (keyOff p) := by
    rw [g₆, u₅.other _ (by decide), u₄.other _ (by decide), u₃.other _ (by decide), u₂.other _ (by decide), e12]
  have w0 := h.words 0 (by decide)
  have w1' := h.words 1 (by decide)
  have w2 := h.words 2 (by decide)
  have w3 := h.words 3 (by decide)
  refine ⟨fun r hr => ?_, g0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hn : r ≠ .r0 ∧ r ≠ .r1 ∧ r ≠ .r2 ∧ r ≠ .r3 ∧ r ≠ .r12 := by revert hr; cases r <;> decide
    rw [k₆.gpr r (by simpa using hn.1)]
    by_cases hl : r = .lr
    · subst hl; rw [u₅.gpr, u₄.mem, u₃.mem, u₂.mem, u₁.mem]; exact w3
    · rw [u₅.other _ hl, u₄.other _ hn.2.2.2.1, u₃.other _ hn.2.2.1, u₂.other _ hn.2.1, u₁.other _ hn.2.2.2.2, h.pres r hr hl]
  · rw [k₆.gpr _ (by decide), u₅.other _ (by decide), u₄.other _ (by decide), u₃.other _ (by decide), u₂.gpr, u₁.mem]; exact w0
  · rw [k₆.gpr _ (by decide), u₅.other _ (by decide), u₄.other _ (by decide), u₃.gpr, u₂.mem, u₁.mem]; exact w1'
  · rw [k₆.gpr _ (by decide), u₅.other _ (by decide), u₄.gpr, u₃.mem, u₂.mem, u₁.mem]; exact w2
  · rw [k₆.rd, u₅.rd, u₄.rd, u₃.rd, u₂.rd, u₁.rd, h.rd]
  · rw [k₆.wr, u₅.wr, u₄.wr, u₃.wr, u₂.wr, u₁.wr, h.wr]
  · rw [k₆.sp, u₅.sp, u₄.sp, u₃.sp, u₂.sp, u₁.sp, h.sp]
  · rw [k₆.mem, m5]; exact h.frame
  · rw [g0, k₆.mem, m5]; exact h.key

include h3 hpre in
theorem makeKey_ok : WP isa (makeKey prims p) σ (Made p σ) :=
  WP.seq (WP.mono (makePre_ok h3 hpre) fun _ h₁ => WP.seq (WP.mono (prepCall_ok h3 hpre h₁) fun _ h₂ =>
    makePost_ok h3 hpre h₂))

section
include hpre

theorem made_arg {s : State} (h : Made p σ s) : stackArg s 0 = sA σ := by
  show s.mem.readW (State.addr (s.sp + BitVec.ofNat 32 0)) 32 = _
  rw [h.sp]; exact arg_kept hpre h.frame

theorem made_ins {s : State} (h : Made p σ s) :
    bytesAt s.mem (State.addr (s.gpr .r1)) 64 = bytesAt σ.mem (State.addr (σ.gpr .r1)) 64 ∧
    bytesAt s.mem (State.addr (s.gpr .r2)) 32 = bytesAt σ.mem (State.addr (σ.gpr .r2)) 32 := by
  obtain ⟨-, -, -, -, -, d4, -, d6, -, -, -, -, k2, k3, -⟩ := id hpre
  rw [h.r1, h.r2]
  exact ⟨kept h.frame d4 k2 (by decide), kept h.frame d6 k3 (by decide)⟩

end

section
include h3 hpre

theorem made_pre {s : State} (h : Made p σ s) : (signK p entryStack).pre (s.withRegions (rdC p s) (wrC p s)) := by
  have hf := key_fits h3
  have kS := key_sub h3 hpre
  have ea := made_arg hpre h
  obtain ⟨hrd, hwr, d1, d2, d3, d4, d5, d6, d7, d8, d9, k1, k2, k3, k4, k5, n1, n2, n3, n4, n5, hsp, hsp4, -⟩ := id hpre
  have n5 : (sA σ).toNat + 8 * scratchWords p ≤ 2 ^ 32 := n5
  have hle : 8 * kWords p ≤ 8 * scratchWords p := by omega_using [hf]
  have sS : Region.Sub ⟨State.addr (sA σ), 8 * kWords p⟩ ⟨State.addr (sA σ), 8 * scratchWords p⟩ := Region.sub_prefix hle
  have ka := s_addr hpre (o := keyOff p) (by have := keyB_pos p; omega_using [hf, this])
  have hs : SecretHolds p .matrix s.mem (State.addr (s.gpr .r0)) := (Prepare.Prepared.secret h.key).2
  have e4 : stackArgAddr s 0 = stackArgAddr σ 0 := by simp only [stackArgAddr, h.sp]
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hs⟩
  all_goals simp only [State.withRegions_gpr, State.withRegions_sp, stackArg_withRegions, stackArgAddr_withRegions, ea, e4,
    h.r0, h.r1, h.r2, h.r3, h.sp]
  · exact d7.symm.sub_left kS
  · rw [ka]; exact Offset.disjoint_base _ (Nat.le_refl _) (by
      show 8 * kWords p + keyB p .signing ≤ 2 ^ 64; omega_using [hf, n5])
  · exact d3
  · exact d4.sub_right sS
  · exact d5
  · exact d6.sub_right sS
  · exact d7.sub_right sS
  · exact d8
  · exact d9.sub_left sS
  · exact k5.sub_right kS
  · exact k2
  · exact k3
  · exact k4
  · exact k5.sub_right sS
  · have hl : 8 * kWords p + keyB p .signing ≤ 8 * scratchWords p := hf.1
    have hp := keyB_pos p
    show (sA σ + BitVec.ofNat 32 (8 * kWords p)).toNat + keyB p .signing ≤ 2 ^ 32
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 8 * kWords p) (by omega_using [n5, hl, hp]),
      Nat.mod_eq_of_lt (by omega_using [n5, hl, hp])]
    omega_using [n5, hl]
  · exact n2
  · exact n3
  · exact n4
  · omega_using [n5, hle]
  · exact hsp
  · exact hsp4

theorem made_covers {s : State} (h : Made p σ s) :
    Covers (rdC p s ++ wrC p s) (s.rd ++ s.wr) ∧ Covers (wrC p s) s.wr := by
  have hf := key_fits h3
  have ea := made_arg hpre h
  have ka := s_addr hpre (o := keyOff p) (by have := keyB_pos p; omega_using [hf, this])
  have e4 : stackArgAddr s 0 = stackArgAddr σ 0 := by simp only [stackArgAddr, h.sp]
  obtain ⟨hrd, hwr, -⟩ := id hpre
  have hwr : σ.wr = [⟨State.addr (σ.gpr .r3), p.sigLen⟩, ⟨State.addr (sA σ), 8 * scratchWords p⟩] := hwr
  rw [h.rd, h.wr, hrd, hwr]
  simp only [rdC, wrC, ea, e4, h.r0, h.r1, h.r2, h.r3, ka]
  constructor <;> refine VG.Proof.MlDsa.Arm.Message.covers_of_within fun r hr => ?_ <;>
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
  · rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨State.addr (sA σ), 8 * scratchWords p⟩, by simp, within_off _ hf.1⟩
    · exact ⟨_, by simp, within_self _⟩
    · exact ⟨_, by simp, within_self _⟩
    · exact ⟨_, by simp, within_self _⟩
    · exact ⟨_, by simp, within_self _⟩
    · exact ⟨⟨State.addr (sA σ), 8 * scratchWords p⟩, by simp, within_base _ (by omega_using [hf])⟩
  · rcases hr with rfl | rfl
    · exact ⟨_, by simp, within_self _⟩
    · exact ⟨⟨State.addr (sA σ), 8 * scratchWords p⟩, by simp, within_base _ (by omega_using [hf])⟩

end

end

theorem signPlain_correct {p : Params} (h3 : Ok3 p) (σ : State) (hpre : (signE p .encoded entryStack).pre σ) :
    ∃ t s', Exec isa (Impl.MlDsa.Arm.Sign.sign prims p) σ t s' ∧ abiPreserved σ s' ∧
      (signE p .encoded entryStack).post σ s' := by
  refine WP.seq (WP.mono (makeKey_ok h3 hpre) fun s h => ?_)
  obtain ⟨c, w⟩ := made_covers h3 hpre h
  refine WP.mono (call_ok (coreCall_correct h3) (made_pre h3 hpre h) c w) fun s' ⟨ha, s'', g, m, hq⟩ =>
    ⟨⟨fun r hr => (ha.1 r hr).trans (h.pres r hr), ha.2.trans h.sp⟩, ?_⟩
  obtain ⟨i1, i2⟩ := made_ins hpre h
  have hq : Outcome (fun b => signMu p b (bytesAt s.mem (State.addr (s.gpr .r0)) p.skLen)
    (bytesAt s.mem (State.addr (s.gpr .r1)) 64) (bytesAt s.mem (State.addr (s.gpr .r2)) 32)) (s''.gpr .r0)
      (bytesAt s''.mem (State.addr (s.gpr .r3)) p.sigLen) := hq
  rw [g, m, i1, i2, h.r3, h.key.1] at hq
  exact hq

/-! ## Constant time -/

/-- A block that loads `r12` from the stack and then only uses addresses from it leaks only the
stack pointer and what it loads. -/
theorem ldr12_tr {is : List Instr} (h : blockOk [.r12] is = true) {P : State → State → Prop}
    (hP : ∀ x y, P x y → x.sp = y.sp ∧ ∃ v : BitVec 32, WP isa (.block [.ldrSp .r12 0]) x (fun u => u.gpr .r12 = v) ∧
      WP isa (.block [.ldrSp .r12 0]) y fun u => u.gpr .r12 = v) :
    RelCT isa P (.block (.ldrSp .r12 0 :: is)) fun _ _ => True := by
  refine RelCT.block_append (M := isa) (l₁ := ([.ldrSp .r12 0] : List Instr)) (RelCT.seq (Q := fun _ _ => True) (R := fun (x y : State) => x.gpr .r12 = y.gpr .r12) ?_
    (block_tr h fun x y e r hr => by rw [List.mem_singleton.mp hr]; exact e))
  intro s₁ s₂ t₁ t₂ s₁' s₂' hp e₁ e₂
  obtain ⟨hs, v, w₁, w₂⟩ := hP _ _ hp
  refine ⟨(PreparedKey.ldrSp_tr (P := fun x y => x.sp = y.sp) (fun _ _ h => h) _ _ _ _ _ _ hs e₁ e₂).1, ?_⟩
  obtain ⟨_, _, f₁, g₁⟩ := w₁
  obtain ⟨_, _, f₂, g₂⟩ := w₂
  obtain ⟨-, rfl⟩ := Exec.det e₁ f₁
  obtain ⟨-, rfl⟩ := Exec.det e₂ f₂
  exact g₁.trans g₂.symm

theorem ldr12_ok {p : Params} {σ s : State} (hpre : (signE p .encoded entryStack).pre σ) (hrd : s.rd = σ.rd) (hsp : s.sp = σ.sp)
    (hF : Frame [⟨State.addr (sA σ), 8 * scratchWords p⟩, belowA σ.sp entryStack] σ.mem s.mem) :
    WP isa (.block [.ldrSp .r12 0]) s fun u => u.gpr .r12 = sA σ :=
  VG.Proof.MdStream.Arm.wp_ldrSp (by decide) rfl (arg_in hpre hrd hsp) fun _ u₁ => WP.block_nil (by
    rw [u₁.gpr, hsp]; exact arg_kept hpre hF)

/-- Two runs of `vg_mldsa*_sign`. -/
abbrev Two (p : Params) (σ₁ σ₂ : State) : Prop :=
  (signE p .encoded entryStack).pre σ₁ ∧ (signE p .encoded entryStack).pre σ₂ ∧ (signE p .encoded entryStack).pub σ₁ σ₂

/-- Two runs agree on `ρ`. -/
theorem Two.rho {p : Params} {σ₁ σ₂ : State} (h : Two p σ₁ σ₂) :
    vRho (bytesAt σ₁.mem (State.addr (σ₁.gpr .r0)) p.skLen) = vRho (bytesAt σ₂.mem (State.addr (σ₂.gpr .r0)) p.skLen) :=
  leak_rho (VG.Proof.MlKem.bytesAt_length _ _ _) (VG.Proof.MlKem.bytesAt_length _ _ _) h.2.2.2.2.2.2.2.2.1

theorem makeKey_tr {p : Params} (h3 : Ok3 p) {σ₁ σ₂ : State} (H : Two p σ₁ σ₂) :
    RelCT isa (fun a b => a = σ₁ ∧ b = σ₂) (makeKey prims p) fun _ _ => True := by
  obtain ⟨h₁, h₂, hp⟩ := id H
  obtain ⟨p0, p1, p2, p3, pa, psp, -, -⟩ := id hp
  have pa : sA σ₁ = sA σ₂ := pa
  refine RelCT.seq (RelCT.wp (F₁ := PreS p σ₁) (F₂ := PreS p σ₂) (ldr12_tr (by rfl) fun x y ⟨hx, hy⟩ => ?_)
    fun a b ⟨ha, hb⟩ => by subst ha hb; exact ⟨makePre_ok h3 h₁, makePre_ok h3 h₂⟩) ?_
  · subst hx hy
    exact ⟨psp, sA x, ldr12_ok h₁ rfl rfl (Frame.refl _ _), pa ▸ ldr12_ok h₂ rfl rfl (Frame.refl _ _)⟩
  refine RelCT.seq (RelCT.wp (F₁ := CallS p σ₁) (F₂ := CallS p σ₂)
    (RelCT.call (prepC_correct h3) (prepC_ct h3) (rdP p σ₁) (wrP p σ₁) fun x y ⟨_, k₁, k₂⟩ => ?_)
    fun x y ⟨_, k₁, k₂⟩ => ⟨prepCall_ok h3 h₁ k₁, prepCall_ok h3 h₂ k₂⟩) ?_
  · have er : rdP p σ₂ = rdP p σ₁ := by simp only [rdP, p0]
    have ew : wrP p σ₂ = wrP p σ₁ := by simp only [wrP, pa]
    have q₂ := prepE_pre h3 h₂ k₂
    have c₂ := prepE_covers h3 h₂ k₂
    rw [er, ew] at q₂ c₂
    refine ⟨prepE_pre h3 h₁ k₁, q₂, ?_, (prepE_covers h3 h₁ k₁).1, (prepE_covers h3 h₁ k₁).2, c₂.1, c₂.2⟩
    have kb : ∀ {σ s : State}, (signE p .encoded entryStack).pre σ → PreS p σ s →
        bytesAt s.mem (State.addr (σ.gpr .r0)) p.skLen = bytesAt σ.mem (State.addr (σ.gpr .r0)) p.skLen := by
      intro σ s hpre h
      have hf := key_fits h3
      obtain ⟨-, -, -, d2, -, -, -, -, -, -, -, -, -, -, -, -, n1, -⟩ := id hpre
      exact VG.Proof.MlKem.bytesAt_frame (h.frame h3 hpre) (fun R hR => by
        rw [List.mem_singleton.mp hR]; exact d2.sub_right (Region.sub_prefix (by show 16 ≤ 8 * scratchWords p; omega_using [hf]))) (by
        have := len_le_size p p.skLen .encoded; omega_using [n1, this])
    have g0 : ∀ {σ s : State}, PreS p σ s → s.gpr .r0 = σ.gpr .r0 := fun h => h.gpr .r0 (by decide) (by decide) (by decide)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [State.withRegions_sp, State.callEntry_sp, k₁.sp, k₂.sp, psp]
    · rw [State.withRegions_gpr, State.withRegions_gpr, State.callEntry_gpr _ (by decide), State.callEntry_gpr _ (by decide),
        g0 k₁, g0 k₂, p0]
    · rw [State.withRegions_gpr, State.withRegions_gpr, State.callEntry_gpr _ (by decide), State.callEntry_gpr _ (by decide),
        k₁.r1, k₂.r1, pa]
    · rw [State.withRegions_gpr, State.withRegions_gpr, State.callEntry_gpr _ (by decide), State.callEntry_gpr _ (by decide),
        k₁.r2, k₂.r2, pa]
    · rw [State.withRegions_gpr, State.withRegions_gpr, State.callEntry_gpr _ (by decide), State.callEntry_gpr _ (by decide),
        g0 k₁, g0 k₂, State.withRegions_mem, State.withRegions_mem, State.callEntry_mem, State.callEntry_mem,
        kb h₁ k₁, kb h₂ k₂]
      exact H.rho
  · refine ldr12_tr (by rfl) fun x y ⟨_, k₁, k₂⟩ => ⟨by rw [k₁.sp, k₂.sp, psp], sA σ₁, ldr12_ok h₁ k₁.rd k₁.sp k₁.frame,
      pa ▸ ldr12_ok h₂ k₂.rd k₂.sp k₂.frame⟩

theorem signPlain_ct {p : Params} (h3 : Ok3 p) :
    ConstantTime isa (signE p .encoded entryStack).pre (signE p .encoded entryStack).pub
      (Impl.MlDsa.Arm.Sign.sign prims p) := by
  refine RelCT.constantTime (Q := fun _ _ => True) ?_
  refine RelCT.mono (P := fun a b => ∃ q : State × State, Two p q.1 q.2 ∧ a = q.1 ∧ b = q.2) ?_
    (fun a b h => ⟨(a, b), h, rfl, rfl⟩) (fun _ _ h => h)
  refine RelCT.exists_ fun ⟨σ₁, σ₂⟩ => ?_
  refine RelCT.seq (RelCT.wp (Q := fun _ _ => Two p σ₁ σ₂) (F₁ := Made p σ₁) (F₂ := Made p σ₂) ?_
    fun a b ⟨H, ha, hb⟩ => by subst ha hb; exact ⟨makeKey_ok h3 H.1, makeKey_ok h3 H.2.1⟩)
    (call_rel (coreCall_correct h3) (coreCall_ct h3) (rdC p) (wrC p) fun x y ⟨H, k₁, k₂⟩ => ?_)
  · intro s₁ s₂ t₁ t₂ s₁' s₂' ⟨H, hp⟩ e₁ e₂
    exact ⟨(makeKey_tr h3 H _ _ _ _ _ _ hp e₁ e₂).1, H⟩
  · obtain ⟨h₁, h₂, hp⟩ := id H
    obtain ⟨p0, p1, p2, p3, pa, psp, pl, -⟩ := id hp
    have pa : sA σ₁ = sA σ₂ := pa
    refine ⟨made_pre h3 h₁ k₁, made_pre h3 h₂ k₂, ?_, (made_covers h3 h₁ k₁).1, (made_covers h3 h₁ k₁).2,
      (made_covers h3 h₂ k₂).1, (made_covers h3 h₂ k₂).2⟩
    obtain ⟨i1, i2⟩ := made_ins h₁ k₁
    obtain ⟨j1, j2⟩ := made_ins h₂ k₂
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact k₁.r0.trans ((congrArg (· + _) pa).trans k₂.r0.symm)
    · exact k₁.r1.trans (p1.trans k₂.r1.symm)
    · exact k₁.r2.trans (p2.trans k₂.r2.symm)
    · exact k₁.r3.trans (p3.trans k₂.r3.symm)
    · rw [stackArg_withRegions, stackArg_withRegions, made_arg h₁ k₁, made_arg h₂ k₂, pa]
    · exact k₁.sp.trans (psp.trans k₂.sp.symm)
    · simp only [State.withRegions_gpr, State.withRegions_mem]
      rw [i1, i2, j1, j2, show bytesAt x.mem (State.addr (x.gpr .r0)) p.skLen = _ from k₁.key.1,
        show bytesAt y.mem (State.addr (y.gpr .r0)) p.skLen = _ from k₂.key.1]
      exact pl
    · have f₁ := k₁.key.2.2
      have f₂ := k₂.key.2.2
      refine f₁.trans (Eq.trans ?_ f₂.symm)
      rw [Prepare.keyF, Prepare.keyF, ite_congr (propext (Prepare.allF_congr H.rho)) (fun _ => rfl) fun _ => rfl]

/-! ## The contracts -/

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
frame size of the model after the function's 44. -/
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
  ⟨signPlain_correct h3, signPlain_ct h3, (signE_implies h3).sat_left⟩

theorem sign_verified {p : Params} (h3 : Ok3 p) :
    Verified Arm.target (Impl.MlDsa.Arm.Sign.sign prims p) (signContract p Arm.abi entryStack) :=
  Verified.of_correct (signPlain_correct h3) (signPlain_ct h3) (signE_implies h3)

end VG.Proof.MlDsa.Arm.Sign

end
