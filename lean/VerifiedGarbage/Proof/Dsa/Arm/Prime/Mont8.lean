module

public import VerifiedGarbage.Impl.RsaKeyGen.Arm.Candidate
public import VerifiedGarbage.Proof.Bignum.Arm.CallOp
public import VerifiedGarbage.Proof.Bignum.Arm.DoubleBackend
public import VerifiedGarbage.Proof.Bignum.Arm.PrecomputeState
public import VerifiedGarbage.Proof.Dsa.Arm.Prime.Base
public import VerifiedGarbage.Proof.Dsa.Arm.Prime.Exp7
public import VerifiedGarbage.Proof.Dsa.Arm.Prime.Mont1
public import VerifiedGarbage.Proof.Dsa.Arm.Prime.Mont2
public import VerifiedGarbage.Proof.Dsa.Arm.Prime.St
public import VerifiedGarbage.Proof.Dsa.Arm.Prime.Taint0
public import VerifiedGarbage.Proof.Framework.Arm.Contract
public import VerifiedGarbage.Proof.Rsa.Arm.KeyOps
public import VerifiedGarbage.Proof.Rsa.Arm.PrivSetupCT
public import VerifiedGarbage.Proof.Rsa.Arm.Stage.VP
public import VerifiedGarbage.Proof.Rsa.MontContract
import VerifiedGarbage.Proof.Bignum.Arm.PcEntry
import VerifiedGarbage.Proof.Bignum.Arm.PrecomputeCT
import VerifiedGarbage.Proof.Bignum.Arm.PrecomputeInverse
import VerifiedGarbage.Proof.Bignum.Arm.R2With
import VerifiedGarbage.Proof.Bignum.Arm.Setup
import VerifiedGarbage.Proof.Bignum.Arm.SetupCT
import VerifiedGarbage.Proof.Bignum.Arm.SmallConst
import VerifiedGarbage.Proof.Bignum.Arm.Store64
import VerifiedGarbage.Proof.Dsa.Arm.Prime.Seqs
import VerifiedGarbage.Proof.Dsa.Arm.Prime.TaintD
import VerifiedGarbage.Proof.Dsa.Arm.Prime.Vals
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Arm.CallF
import VerifiedGarbage.Proof.Framework.Arm.Exec
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Rsa.Arm.RdTwos
import VerifiedGarbage.Proof.Rsa.Arm.Stage.Mont
import VerifiedGarbage.Proof.Rsa.Arm.Stage.Mont2
import VerifiedGarbage.Proof.Rsa.Arm.Stage.Tools
import VerifiedGarbage.Proof.Rsa.TwosMath
import VerifiedGarbage.Proof.RsaKeyGen.Arm.Key.St
meta import VerifiedGarbage.Impl.RsaKeyGen.Arm.Candidate
meta import VerifiedGarbage.Proof.Dsa.Arm.Prime.Taint0
meta import VerifiedGarbage.Proof.Framework.Mem
meta import VerifiedGarbage.Proof.Framework.RegionsSub

/-! ### `Dsa.Arm.Prime.Taint6`, which this module and modules that import it used -/

section

/-! # A candidate on ARMv7: the taint analysis of Montgomery multiplication's setup -/

@[expose] public section

namespace VG.Proof.Dsa.Arm.Prime
open VG VG.Arm VG.Impl.Rsa.Arm.Keys VG.Impl.RsaKeyGen.Arm.Candidate

theorem montHead_taint : Cert (.block (ptr .r0 mBase ++ ([.dp .sub .r0 .r0 (.imm 256)] : List Instr))) := ⟨_, by taint_decide⟩
theorem ctxW_taint : ∃ hc, (VG.Taint.check VG.Arm.taint (Taint.ofRegs [.r8]) (.block ctxW) hc).isSome = true :=
  ⟨_, by taint_decide⟩
theorem clrTopC_taint : Cert (.block (clrTop mBase)) := ⟨_, by taint_decide⟩
theorem strideW_taint : ∃ hc, (VG.Taint.check VG.Arm.taint (Taint.ofRegs [.r0, .r7]) (.block strideW) hc).isSome =
    true := ⟨_, by taint_decide⟩
theorem copy1One_taint : Cert (copy (mBase + 1) aOne) := ⟨_, by taint_decide⟩
theorem clrTop1_taint : Cert (.block (clrTop (mBase + 1))) := ⟨_, by taint_decide⟩
theorem copy9_taint : Cert (copy (mBase + 9) (mBase + 1)) := ⟨_, by taint_decide⟩
theorem sub10_taint : Cert (sub3 (mBase + 10) mBase (mBase + 9)) := ⟨_, by taint_decide⟩

end VG.Proof.Dsa.Arm.Prime

end

end

/-! ### `Dsa.Arm.Prime.Mont3`, which this module and modules that import it used -/

section

/-! # A candidate on ARMv7: tools for Montgomery multiplication's stages

`KS.of_outZ`: memory changed only outside the working space keeps a stage;
`VP.stk`: a piece of loads and stores relative to the stack;
`St.pctx`: the working space's context restored; `clrTopO_ok`: `clrTop j`
writes only the two words above the number of `[j]`.
-/

@[expose] public section

namespace VG.Proof.Dsa.Arm.Prime
open VG VG.Arm VG.Proof.Mont VG.Impl.Rsa.Arm.Keys VG.Impl.RsaKeyGen.Arm.Candidate VG.Proof.Rsa.Arm.Keys
open VG.Proof.X25519.Arm VG.Proof.Bignum.Arm
open VG.Proof.Rsa.Mont (arrAt numAt wOf wordAt Layout Keeps Operand)
open VG.Proof.Rsa.Arm.Recover (VP)

/-- Loads, stores and arithmetic relative to the stack pointer. -/
theorem VP.stk {F G : State → State → Prop} {code : List Instr}
    (keep : code.all (fun i => decide (clobbers i .r12 = false)) = true)
    (leak : code.all VG.Proof.Rsa.Arm.stackInstruction = true)
    (sp : ∀ σ₁ σ₂ s₁ s₂, F σ₁ s₁ → F σ₂ s₂ → s₁.sp = s₂.sp)
    (wp : ∀ σ s, F σ s → WP isa (.block (.addSp .r12 0 :: code)) s (G σ)) :
    VP F (.block (.addSp .r12 0 :: code)) G :=
  VP.of_ct (fun _ _ => (VG.Proof.Rsa.Arm.setupChecked_ct code keep leak).mono
    (fun _ _ h => sp _ _ _ _ h.1 h.2) fun _ _ _ => trivial) wp

section
variable {P : CP} {σ s t : State} {A : Nat → Nat} {live : List Nat} {V : Nat → Nat} {ls : List Nat}

/-- Memory that changed only in regions apart from the working space. -/
theorem outZ_of_frame {rs : List Region} {m m' : Mem} (f : Frame rs m m')
    (hd : ∀ r ∈ rs, P.rS.Disjoint r) : Outs (State.addr P.B) [(P.Z, 2 ^ 64)] m m' := by
  intro x hx
  have h := hx _ (List.mem_singleton_self _)
  have hz : (x - State.addr P.B).toNat < P.Z := by
    have := (x - State.addr P.B).isLt; simp only [ofs] at h; omega_arith
  refine f x fun r hr hc => ?_
  exact hd r hr x (by simp only [Region.Contains]; omega_arith) hc

/-- Memory that changed only outside the working space keeps a stage. -/
theorem KS.of_outZ (h : KS P σ A live V ls s) (o : Outs (State.addr P.B) [(P.Z, 2 ^ 64)] s.mem t.mem)
    (fr : Frame P.chg σ.mem t.mem) (sp : t.sp = s.sp) (rd : t.rd = s.rd) (wr : t.wr = s.wr) :
    KS P σ A live V ls t := by
  have pre := h.pre
  have hz := pre.hdr_Z
  have zl := pre.Z_le
  have sl : ∀ d, d + 4 ≤ hdr → slot t.mem P.B d = slot s.mem P.B d := fun d hd => by
    have := Outs.val32 (k := 1) (d := d) o (fun r hr => by simp at hr; subst hr; left; omega_arith) (by omega_arith)
    simpa only [val32, Nat.mul_zero, Nat.add_zero] using this
  refine ⟨pre, sp.trans h.sp, rd.trans h.rd, wr.trans h.wr, fr, (sl 16 (by decide)).trans h.cnt,
    fun j hj => ?_, fun d hd => (sl d (h.ls_ok d hd).1).trans (h.sl d hd), h.live_lt, h.ls_ok⟩
  have := pre.fitZ (h.live_lt j hj)
  have : S P.W = 4 * (P.W + 2) := rfl
  rw [← h.arrs j hj]
  exact Outs.val32 o (fun r hr => by simp at hr; subst hr; left; omega_arith) (by omega_arith)

/-- Frame word 0 written. -/
theorem KS.w0 (h : KS P σ A live V ls s) (v : BitVec 32) (ht : t.mem = s.mem.writeW (State.addr P.sp) v)
    (sp : t.sp = s.sp) (rd : t.rd = s.rd) (wr : t.wr = s.wr) : KS P σ A live V ls t := by
  have pre := h.pre
  have hc : P.rW0.Contains (State.addr P.sp) (32 / 8) := by
    simp only [Region.Contains, BitVec.sub_self, BitVec.toNat_zero]; decide
  have f0 : Frame [P.rW0] s.mem t.mem := by rw [ht]; exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ hc
  refine h.of_outZ (outZ_of_frame (P := P) f0 fun r hr => ?_) (by rw [ht]; exact h.frame.writeW (by simp) _ hc) sp rd wr
  simp only [List.mem_singleton] at hr; subst hr
  exact pre.sF.sub_right (Offset.sub_base (State.addr P.sp) (d := 0) (n := 4) (k := 88) (by decide) |>
    fun h => by simpa using h)

end

/-- `clrTop j`: the two top words of `[j]` cleared, and nothing else written. -/
theorem clrTopO_ok {s : State} {B : BitVec 32} {Z w N j : Nat} (h : Ws s B Z w N)
    (hj : j < N) (hN : N ≤ 256) (hw : 2 ≤ w) {rest : List Instr} {Q : State → Prop}
    (k : ∀ t, Ws t B Z w N → Outside (State.addr B) (arr w j + 4 * (w - 2)) 8 s.mem t.mem →
      num t.mem B w j = val32 s.mem (State.addr B) (arr w j) (w - 2) → Rest opRegs s t →
      WP isa (.block rest) t Q) :
    WP isa (.block (clrTop j ++ rest)) s Q := by
  have fit := h.arr_fit hj
  have hS : S w = 4 * (w + 2) := rfl
  have nw := h.nowrap
  have wl := h.wle
  unfold clrTop VG.Impl.Rsa.Arm.Recover.clrTop
  rw [List.append_assoc]
  refine ptr_ok h (by decide) (by omega_arith) fun s1 p1 r1 m1 h1 => ?_
  simp only [List.cons_append, List.nil_append]
  refine wp_dp (op2_lsl (by decide)) fun s2 u2 => ?_
  refine wp_dp (op2_imm (by decide)) fun s3 u3 => ?_
  have e3 : s3.gpr .r0 = B + BitVec.ofNat 32 (arr w j + 4 * (w - 2)) := by
    rw [u3.gpr, dpVal, u2.gpr, dpVal, p1, h1.r9]
    have : BitVec.ofNat 32 w <<< 2 = BitVec.ofNat 32 (4 * w) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega_arith
    rw [this, BitVec.add_assoc, ← BitVec.ofNat_add,
      show (8 : BitVec 32) = BitVec.ofNat 32 8 from rfl, VG.Proof.Rsa.Arm.Recover.add_ofNat_sub32 _ (by omega_arith)]
    congr 2; omega_arith
  refine wp_mov (op2_imm (by decide)) fun s4 u4 => ?_
  have h4 : Ws s4 B Z w N :=
    ((h1.of_upd u2 (by decide) (by decide) (by decide)).of_upd u3 (by decide) (by decide) (by decide)).of_upd u4
      (by decide) (by decide) (by decide)
  have a0 : State.addr (s4.gpr .r0 + BitVec.ofNat 32 0) = off (State.addr B) (arr w j + 4 * (w - 2)) := by
    rw [u4.other _ (by decide), e3, BitVec.add_zero]; exact h.addr (by omega_arith)
  refine wp_str (by decide) a0 (h4.write (by omega_arith)) fun s5 u5 => ?_
  have h5 := h4.of_mupd u5
  have a4 : State.addr (s5.gpr .r0 + BitVec.ofNat 32 4) = off (State.addr B) (arr w j + 4 * (w - 2) + 4) := by
    rw [u5.gpr, u4.other _ (by decide), e3, BitVec.add_assoc, ← BitVec.ofNat_add]; exact h.addr (by omega_arith)
  refine wp_str (by decide) a4 (h5.write (by omega_arith)) fun t u6 => ?_
  have ht := h5.of_mupd u6
  have z4 : s4.gpr .r1 = 0 := u4.gpr
  have mt : t.mem = (s.mem.writeW (off (State.addr B) (arr w j + 4 * (w - 2))) (0 : BitVec 32)).writeW
      (off (State.addr B) (arr w j + 4 * (w - 2) + 4)) (0 : BitVec 32) := by
    rw [u6.mem, u5.gpr, z4, u5.mem, z4, u4.mem, u3.mem, u2.mem, m1]
  have o1 := writeW32_outside s.mem (State.addr B) (d := arr w j + 4 * (w - 2)) (0 : BitVec 32) (by omega_arith)
  have o2 := writeW32_outside (s.mem.writeW (off (State.addr B) (arr w j + 4 * (w - 2))) (0 : BitVec 32))
    (State.addr B) (d := arr w j + 4 * (w - 2) + 4) (0 : BitVec 32) (by omega_arith)
  rw [← mt] at o2
  refine k t ht ((o1.mono (Nat.le_refl _) (by omega_arith)).trans (o2.mono (by omega_arith) (by omega_arith))) ?_
    ((r1.mono (by simp)).trans ((u2.rest (by simp)).trans ((u3.rest (by simp)).trans
    ((u4.rest (by simp)).trans ((u5.rest _).trans (u6.rest _))))))
  change val32 _ _ _ _ = _
  have e := val32_append t.mem (State.addr B) (arr w j) (w - 2) 2
  rw [show w - 2 + 2 = w by omega_arith] at e
  have t0 : w32 t.mem (State.addr B) (arr w j + 4 * (w - 2)) = 0 := by
    simp only [w32]
    rw [mt, Mem.readW_writeW_sep (w := 32) (w' := 32) (Offset.sep _ (d := arr w j + 4 * (w - 2)) (n := 4)
      (e := arr w j + 4 * (w - 2) + 4) (k := 4) (Or.inl (Nat.le_refl _)) (by omega_arith) (by omega_arith)) (by decide),
      Mem.readW_writeW_self32]; rfl
  have t1 : w32 t.mem (State.addr B) (arr w j + 4 * (w - 2) + 4) = 0 := by
    simp only [w32]; rw [mt, Mem.readW_writeW_self32]; rfl
  have top : val32 t.mem (State.addr B) (arr w j + 4 * (w - 2)) 2 = 0 := by
    simp only [val32, t0, t1]
  rw [e, top, Nat.mul_zero, Nat.add_zero]
  exact (o2.val32 (by omega_arith) (by omega_arith)).trans (o1.val32 (by omega_arith) (by omega_arith))

end VG.Proof.Dsa.Arm.Prime

end

end

/-! # A candidate on ARMv7: Montgomery multiplication's base and header

`montSet`: its base into frame word 0 and `r0`, `w` into `r7`
(`montSet_vp`); `setup` (`setup_vp`).
-/

@[expose] public section

namespace VG.Proof.Dsa.Arm.Prime
open VG VG.Arm VG.Proof.Mont VG.Impl.Rsa.Arm.Keys VG.Impl.RsaKeyGen.Arm.Candidate VG.Proof.Rsa.Arm.Keys
open VG.Proof.X25519.Arm VG.Proof.Bignum.Arm
open VG.Proof.Rsa.Mont (arrAt numAt wOf wordAt Layout Keeps Operand)
open VG.Proof.Rsa.Arm.Recover (VP)

/-- The stage of the exponent, as a stage of the key working space alone. -/
abbrev KX (P : CP) (E : State → Prop) (L : List Nat) (σ s : State) : Prop :=
  E σ ∧ KS P σ (AX P σ) L (V3 P σ) [sUsed] s

/-- Before `setup`. -/
abbrev SB (P : CP) (E : State → Prop) (σ s : State) : Prop :=
  KX P E LX σ s ∧ s.gpr .r0 = P.M0 ∧ s.gpr .r7 = BitVec.ofNat 32 P.w ∧ s.gpr .r3 = 0 ∧
    s.mem.readW (State.addr P.sp) 32 = P.M0

/-- After `setup`. -/
abbrev SC (P : CP) (E : State → Prop) (σ s : State) : Prop :=
  KX P E LX σ s ∧ Layout s.mem (State.addr P.M0) P.lenM ∧ wOf s.mem (State.addr P.M0) = P.w ∧
    s.gpr .r0 = P.M0 ∧ s.mem.readW (State.addr P.sp) 32 = P.M0

section
variable {P : CP}

theorem montSet_eq : montSet = (ptr .r0 mBase ++ ([.dp .sub .r0 .r0 (.imm 256)] : List Instr)) ++
    (.addSp .r12 0 :: [.str .r0 .r12 0, .ldrSp .r7 foL, .mov .r7 (.shifted .r7 .lsr 3), .mov .r3 (.imm 0)]) := rfl

theorem In.rW0_rS {σ : State} (pre : In P σ) : P.rS.Disjoint P.rW0 :=
  pre.sF.sub_right (Offset.sub_base (State.addr P.sp) (d := 0) (n := 4) (k := 88) (by decide) |>
    fun h => by simpa using h)

/-- `montSet`. -/
theorem montSet_vp {E : State → Prop} : VP (SX P E) (.block montSet) (SB P E) := by
  rw [montSet_eq]
  refine VP.block_append (G := fun σ s => SX P E σ s ∧ s.gpr .r0 = P.M0)
    (VP.kv montHead_taint (fun _ _ h => h.2.2) fun σ s ⟨e, h, hw⟩ => ?_) ?_
  · have pre := h.pre
    refine ptr_ok hw (r := .r0) (by decide) (by decide) fun s1 p1 r1 m1 hw1 => ?_
    refine wp_dp (op2_imm (by decide)) fun s2 u2 => WP.block_nil ⟨⟨e, ?_, ?_⟩, ?_⟩
    · exact h.of_rest ((r1.mono (by simp)).trans (u2.rest (ws := [.r0]) (by simp))) (u2.mem.trans m1)
    · exact hw1.of_upd u2 (by decide) (by decide) (by decide)
    · have e := pre.oM_eq
      have hm : arr P.W mBase - 256 = P.oM := by omega_using [e]
      rw [u2.gpr, dpVal, p1, show (256 : BitVec 32) = BitVec.ofNat 32 256 from rfl,
        VG.Proof.Rsa.Arm.Recover.add_ofNat_sub32 _ (by omega_using [e]), hm]
  · refine VP.stk (by decide) (by decide) (fun σ₁ σ₂ s₁ s₂ h₁ h₂ => ?_) fun σ s ⟨⟨e, h, hw⟩, r0⟩ => ?_
    · rw [h₁.1.2.1.sp, h₁.1.2.1.pre.sp, h₂.1.2.1.sp, h₂.1.2.1.pre.sp]
    have pre := h.pre
    have spf := pre.spFit
    have sp : s.sp = P.sp := h.sp.trans pre.sp
    refine wp_stackAddr (r := .r12) (d := 0) (by decide) fun u1 h1 => ?_
    refine wp_str (a := State.addr P.sp) (by decide)
      (by rw [h1.gpr, sp, BitVec.add_zero, BitVec.add_zero]) ⟨P.rFr,
        by rw [h1.wr, h.wr, pre.wr]; simp, by
          simp only [Region.Contains, BitVec.sub_self, BitVec.toNat_zero]; decide⟩ fun u2 m2 => ?_
    have v0 : u1.gpr .r0 = P.M0 := by rw [h1.other _ (by decide), r0]
    have h2 := h.w0 (P.M0) (by rw [m2.mem, h1.mem, v0]) (by rw [m2.sp, h1.sp]) (by rw [m2.rd, h1.rd])
      (by rw [m2.wr, h1.wr])
    have sv : u2.mem.readW (State.addr P.sp) 32 = P.M0 := by
      rw [m2.mem, Mem.readW_writeW_self32, v0]
    refine h2.ldrSp (o := foL) (by decide) fun u3 v3 => ?_
    rw [pre.wL] at v3
    refine wp_mov (op2_lsr (by decide)) fun u4 v4 => wp_mov (op2_imm (by decide)) fun t v5 => WP.block_nil ?_
    have r5 : Rest [.r7, .r3] u2 t := (v3.rest (by simp)).trans ((v4.rest (by simp)).trans (v5.rest (by simp)))
    have m5 : t.mem = u2.mem := by rw [v5.mem, v4.mem, v3.mem]
    refine ⟨⟨e, h2.of_rest r5 m5⟩, ?_, ?_, v5.gpr, by rw [m5]; exact sv⟩
    · rw [v5.other _ (by decide), v4.other _ (by decide), v3.other _ (by decide), m2.gpr, v0]
    · rw [v5.other _ (by decide), v4.gpr, v3.gpr]
      apply BitVec.eq_of_toNat_eq
      have := pre.k2
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      simp only [CP.w]; omega_using [this]

/-- `setup`. -/
theorem setup_vp {E : State → Prop} : VP (SB P E) VG.Impl.Bignum.Arm.setup (SC P E) := by
  refine VP.of_ct (fun σ₁ σ₂ s t tr1 tr2 u v h e1 e2 =>
    ⟨setup_ct s t tr1 tr2 u v trivial trivial (h.1.2.1.trans h.2.2.1.symm) e1 e2, trivial⟩)
    fun σ s ⟨⟨e, h⟩, r0, r7, r3, sv⟩ => ?_
  have pre := h.pre
  have hw := pre.w4
  refine WP.mono (setup_ok s (pre.workspaceM h.wr) (by omega_using [hw]) (by omega_using [hw])
    (by simp only [arrAt, Proof.Rsa.Mont.hdrBytes, CP.lenM]; omega_using []) r0 r7 r3)
    fun t ⟨lay, wd, t0, outs, rest⟩ => ⟨⟨e, ?_⟩, lay, wd, t0, ?_⟩
  · have f := frame_of_outs (n := 256) outs (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro r (rfl | rfl) <;> decide)
    have k := keep_of_frameH pre f
    refine h.core k (by simp only [List.mem_range'_1]; intro j hj; simp only [nArr]; omega_using [hj]) (by simp) rest.sp rest.rd
      rest.wr (h.arrs_keep k (fun j hj hj' => by
        simp only [List.mem_range'_1] at hj'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
        rcases hj with rfl | rfl | rfl | rfl | rfl <;> simp [mBase, aCm1, aTwo, aOne, aC] at hj' <;> omega)
        (by simp)) (h.sl_keep k (by simp) (by simp)) h.live_lt h.ls_ok
  · have f := frame_of_outs (n := 256) outs (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro r (rfl | rfl) <;> decide)
    rw [← sv]
    refine f.readW (r := P.rW0) (by simp only [Region.Contains, BitVec.sub_self, BitVec.toNat_zero]; decide)
      (fun r hr => ?_) (by decide)
    simp only [List.mem_singleton] at hr; subst hr
    refine pre.rW0_rM.sub_right ?_
    show Region.Sub ⟨State.addr P.M0, 256⟩ ⟨State.addr P.M0, 8 * P.lenM⟩
    have := Offset.sub_base (State.addr P.M0) (d := 0) (n := 256) (k := 8 * P.lenM) (by simp only [CP.lenM]; omega_using [])
    simpa only [BitVec.add_zero] using this

end

end VG.Proof.Dsa.Arm.Prime

end

/-! # A candidate on ARMv7: `−c⁻¹` and `R² mod c`

`precomputeInverse` (`pinv_vp`) and `r2` (`r2_vp`), from `c` in the key
array `mBase`, which is Montgomery multiplication's array 0.
-/

@[expose] public section

namespace VG.Proof.Dsa.Arm.Prime
open VG VG.Arm VG.Proof.Mont VG.Impl.Rsa.Arm.Keys VG.Impl.RsaKeyGen.Arm.Candidate VG.Proof.Rsa.Arm.Keys
open VG.Proof.X25519.Arm VG.Proof.Bignum.Arm
open VG.Proof.Rsa.Mont (arrAt numAt wOf wordAt Layout Keeps Operand)
open VG.Proof.Rsa.Arm.Recover (VP)

/-- The arrays of the exponent's stage but `c`. -/
abbrev LXm : List Nat := [mBase + 27, aCm1, aTwo, aOne]

/-- After `precomputeInverse`. -/
abbrev SD (P : CP) (E : State → Prop) (σ s : State) : Prop :=
  KX P E LXm σ s ∧ ArithmeticReady P.M0 P.lenM P.w s ∧ numAt s.mem (State.addr P.M0) P.w 0 = cv P σ

/-- After `r2`. -/
abbrev SE (P : CP) (E : State → Prop) (σ s : State) : Prop :=
  SD P E σ s ∧ numAt s.mem (State.addr P.M0) P.w 4 = r2v P σ

section
variable {P : CP}

theorem cv_lt {σ : State} (pre : In P σ) : cv P σ < 2 ^ (64 * P.w) := by
  have := (cv_shape (σ := σ) pre).2.2
  rwa [show 8 * P.L = 64 * P.w by have := pre.L_eq; omega_using [this]] at this

theorem cv_gt {σ : State} (pre : In P σ) : 1 < cv P σ := by
  have := (cv_shape (σ := σ) pre).2.1
  have sz := pre.sizes
  have : 2 ^ 1 ≤ 2 ^ (P.bits - 1) := Nat.pow_le_pow_right (by decide) (by omega_using [sz])
  omega_arith

/-- The number of Montgomery multiplication's array 0 is `c`. -/
theorem n0_of {σ s : State} (h : KS P σ (AX P σ) LX (V3 P σ) [sUsed] s) :
    numAt s.mem (State.addr P.M0) P.w 0 = cv P σ := by
  have pre := h.pre
  have e := h.arrs aC (by simp)
  have v : AX P σ aC = cv P σ := by simp (config := {decide := true}) only [AX, A3, A0, upd, ↓reduceIte]
  rw [v] at e
  have e' : num s.mem P.B P.W (mBase + 0) = cv P σ := e
  rw [pre.numAt_eq (by rw [e']; exact cv_lt pre), e']

theorem pmod_of {E : State → Prop} {σ s : State} (h : SC P E σ s) : PrecomputeModulus P.M0 P.lenM P.w s := by
  obtain ⟨⟨e, k⟩, lay, wd, r0, sv⟩ := h
  have pre := k.pre
  have sp : s.sp = P.sp := k.sp.trans pre.sp
  have n0 := n0_of k
  refine ⟨⟨pre.workspaceM k.wr, lay, wd, r0, ⟨P.rFr, by rw [k.rd, k.wr, pre.wr]; simp, ?_⟩, by rw [sp]; exact pre.rW0_rM,
    by rw [sp]; exact sv⟩, by rw [n0]; exact cv_gt pre, by rw [n0]; exact (cv_shape (σ := σ) pre).1⟩
  rw [sp]; simp only [Region.Contains, BitVec.sub_self, BitVec.toNat_zero]; decide

/-- `precomputeInverse`. -/
theorem pinv_vp {E : State → Prop} : VP (SC P E) VG.Impl.Bignum.Arm.precomputeInverse (SD P E) := by
  refine VP.of_ct (fun σ₁ σ₂ => precomputeInverse_ct.mono (fun s t h => ⟨pmod_of h.1, pmod_of h.2⟩)
    fun _ _ _ => trivial) fun σ s h => ?_
  have i := pmod_of h
  obtain ⟨⟨e, k⟩, lay, wd, r0, sv⟩ := h
  have pre := k.pre
  refine WP.mono (precomputeInverse_ok s i.workspace i.layout i.width i.ptr i.odd i.large i.stackRead i.stackSep
    i.saved) fun t ⟨ar, n0, f, rest⟩ => ⟨⟨e, ?_⟩, ar, by rw [n0]; exact n0_of k⟩
  have k' : KS P σ (AX P σ) LXm (V3 P σ) [sUsed] s :=
    k.mono (fun j hj => ⟨by simp only [List.mem_cons, List.not_mem_nil, or_false] at hj ⊢; omega_using [hj], rfl⟩)
      fun d hd => ⟨hd, rfl⟩
  have kp := keep_of_frameM pre f
  refine k'.core kp (by simp only [List.mem_range'_1]; intro j hj; simp only [nArr]; omega_using [hj]) (by simp) rest.sp rest.rd
    rest.wr (k'.arrs_keep kp (fun j hj hj' => by
      simp only [List.mem_range'_1] at hj'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl <;> simp [mBase, aCm1, aTwo, aOne] at hj' <;> omega) (by simp))
    (k'.sl_keep kp (by simp) (by simp)) k'.live_lt k'.ls_ok

theorem countFits {σ : State} (pre : In P σ) : 128 * P.w < 2 ^ 32 := by have := pre.w4; omega_using [this]

/-- `R² mod c` (`r2WithDbl`), its squarings by the product `A` and its doublings by `D`. -/
theorem r2_vp (A : CallOp) (D : CallDbl) {E : State → Prop} : VP (SD P E) (VG.Impl.Bignum.Arm.r2WithDbl A.op D.dbl) (SE P E) := by
  refine VP.ofImp (p := 128 * P.w < 2 ^ 32) (fun σ s h => countFits h.1.2.pre) fun cf => ?_
  have fitM : arrAt P.w 3 + 32 ≤ 8 * P.lenM := by simp only [arrAt, Proof.Rsa.Mont.hdrBytes, CP.lenM]; omega_arith
  rw [← A.mont_op P.M0 P.sp P.lenM P.w, ← D.doubling_dbl P.M0 P.sp P.lenM P.w]
  have spOf : ∀ {σ s : State}, SD P E σ s → s.sp = P.sp := fun h => h.1.2.sp.trans h.1.2.pre.sp
  refine VP.of_ct (fun σ₁ σ₂ => (r2WithDbl_ct (A.timing P.M0 P.sp P.lenM P.w fitM) (D.timing P.M0 P.sp P.lenM P.w) cf).mono
    (fun s t h => ⟨⟨h.1.2.1, h.1.1.2.pre.callStack (spOf h.1), spOf h.1⟩,
      ⟨h.2.2.1, h.2.1.2.pre.callStack (spOf h.2), spOf h.2⟩, ?_⟩) fun _ _ _ => trivial)
    fun σ s h => ?_
  · rw [spOf h.1, spOf h.2]
  have sp := spOf h
  obtain ⟨⟨e, k⟩, ar, n0⟩ := h
  have pre := k.pre
  refine WP.mono (r2WithDbl_ok (A.mont P.M0 P.sp P.lenM P.w) (D.doubling P.M0 P.sp P.lenM P.w) s ar ⟨pre.callStack sp, sp⟩ cf)
    fun t ⟨dl, v4, n0', _, f, rest⟩ => ⟨⟨⟨e, ?_⟩, ?_, by rw [n0', n0]⟩, by rw [v4, n0]⟩
  · have fr : Frame [P.rM, P.rC] s.mem t.mem := f.sub fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact ⟨P.rM, by simp, fun _ h => h⟩
      · exact ⟨P.rC, by simp, pre.below48⟩
    refine k.of_outJ (outs_of_mixC pre (keep_of_frameM pre (frame_mixC fr))) (fun j hj hj' => by
        simp only [List.mem_range'_1] at hj'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
        rcases hj with rfl | rfl | rfl | rfl <;> simp [mBase, aCm1, aTwo, aOne] at hj' <;> omega)
      (k.frame.trans (fr.sub fun r hr => ?_)) rest.sp rest.rd rest.wr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨P.rS, by simp, pre.rM_sub⟩
    · exact ⟨P.rC, by simp, fun _ h => h⟩
  · exact ⟨dl.workspace, dl.layout, dl.width, dl.ptr, dl.inverse, by rw [n0', n0]; exact cv_gt pre, dl.stackRead,
      dl.stackSep, dl.saved⟩

end

end VG.Proof.Dsa.Arm.Prime

end

/-! # A candidate on ARMv7: Montgomery multiplication modulo `c` ready (`montA_vp`)

After `r2`: the context, `c`'s top words cleared (`ctxClr_vp`), and the
stride in the header (`stride_vp`): the stage of the exponent, with `MS`.
-/

@[expose] public section

namespace VG.Proof.Dsa.Arm.Prime
open VG VG.Arm VG.Proof.Mont VG.Impl.Rsa.Arm.Keys VG.Impl.RsaKeyGen.Arm.Candidate VG.Proof.Rsa.Arm.Keys
open VG.Proof.X25519.Arm VG.Proof.Bignum.Arm
open VG.Proof.Rsa.Mont (arrAt numAt wOf wordAt Layout Keeps Operand)
open VG.Proof.Rsa.Arm.Recover (VP)

section
variable {P : CP}

theorem MSp.of_ar {σ s : State} (ar : ArithmeticReady P.M0 P.lenM P.w s)
    (n0 : numAt s.mem (State.addr P.M0) P.w 0 = cv P σ) (n4 : numAt s.mem (State.addr P.M0) P.w 4 = r2v P σ) :
    MSp P σ s :=
  ⟨ar.workspace, ar.layout, ar.width, ar.inverse, n0, n4, ar.stackRead, ar.stackSep, ar.saved⟩

/-- Memory of the working space changed only at offsets `[o, o + n)` past
array `mBase` that are no byte `MSp` reads. -/
theorem MSp.of_outside {σ s t : State} (pre : In P σ) (h : MSp P σ s) {o n : Nat}
    (out : Outside (State.addr P.B) (P.oM + o) n s.mem t.mem)
    (ho : ∀ d k, MRd P d k → d + k ≤ o ∨ o + n ≤ d)
    (h4 : arrAt P.w 4 + 8 * P.w ≤ o ∨ o + n ≤ arrAt P.w 4) (h5 : P.oM + arrAt P.w 5 ≤ P.Z)
    (sv : t.mem.readW (State.addr t.sp) 32 = s.mem.readW (State.addr s.sp) 32)
    (sp : t.sp = s.sp) (rd : t.rd = s.rd) (wr : t.wr = s.wr) : MSp P σ t := by
  have zl := pre.Z_le
  have a15 : mHd P ≤ arrAt P.w 5 := by simp only [mHd, arrAt]; omega_using []
  have a45 : arrAt P.w 4 + 8 * P.w ≤ arrAt P.w 5 := by simp only [arrAt]; omega_using []
  refine h.of_read (fun d k hd => ?_) ?_ sv sp rd wr
  · rw [pre.M0_off]
    refine Mem.read_congr fun i hi => out _ ?_
    have := ho d k hd
    have hdk : d + k ≤ mHd P := by
      rcases hd with h1 | ⟨_, h1⟩
      · have : 128 ≤ mHd P := by simp only [mHd, arrAt, Proof.Rsa.Mont.hdrBytes]; omega_using []
        omega_using [h1, this]
      · exact h1
    rw [ofs_off _ (by omega_using [h5, zl, a15, hi, hdk])]
    omega_using [hi, this]
  · unfold numAt
    rw [show State.addr P.M0 + BitVec.ofNat 64 (arrAt P.w 4) = off (State.addr P.M0) (arrAt P.w 4) from rfl,
      pre.M0_off]
    refine congrArg BitVec.toNat (Mem.read_congr fun i hi => out _ ?_)
    rw [ofs_off _ (by omega_using [h5, zl, a45, hi])]
    omega_using [h4, hi]

/-- `ctx` and `c`'s top words cleared. -/
theorem ctxClr_vp {E : State → Prop} :
    VP (SE P E) (.block (ctx ++ clrTop mBase)) (fun σ s => SX P E σ s ∧ MSp P σ s) := by
  rw [show ctx ++ clrTop mBase = [.ldrSp .r8 aoS] ++ (ctxW ++ clrTop mBase) from rfl]
  refine VP.block_append (G := fun σ s => SE P E σ s ∧ s.gpr .r8 = P.B) ?_ ?_
  · show VP _ (.block ([(Reg.r8, aoS)].map fun p => Instr.ldrSp p.1 p.2)) _
    refine VP.ldrSp (fun σ₁ σ₂ s₁ s₂ h₁ h₂ => ?_) fun σ s h => ?_
    · rw [h₁.1.1.2.sp, h₁.1.1.2.pre.sp, h₂.1.1.2.sp, h₂.1.1.2.pre.sp]
    obtain ⟨⟨⟨e, k⟩, ar, n0⟩, n4⟩ := h
    refine k.ldrSp (o := aoS) (by decide) fun t u => WP.block_nil ⟨⟨⟨⟨e, k.of_rest (u.rest (ws := [.r8])
      (by simp)) u.mem⟩, ar.of_mem u.mem (u.rest (ws := [.r8]) (by simp)) (by rw [u.other _ (by decide), ar.ptr]),
      by rw [u.mem]; exact n0⟩, by rw [u.mem]; exact n4⟩, by rw [u.gpr, k.pre.aS]⟩
  refine VP.block_append (G := fun σ s => (SE P E σ s ∧ Ws s P.B P.Z P.W nArr) ∧ s.gpr .r8 = P.B) ?_ ?_
  · refine VP.taint [.r8] ctxW_taint (fun σ₁ σ₂ s₁ s₂ h₁ h₂ r hr => ?_) fun σ s ⟨⟨⟨⟨e, k⟩, ar, n0⟩, n4⟩, r8⟩ => ?_
    · simp only [List.mem_singleton] at hr; subst hr; rw [h₁.2, h₂.2]
    have pre := k.pre
    have hz := pre.hdr_Z
    have hf := pre.fS
    have ea : State.addr (s.gpr .r8 + BitVec.ofNat 32 16) = off (State.addr P.B) 16 := by
      rw [r8]; exact addr_add (by simp only [hdr] at hz; omega_using [hz, hf])
    have rd : InRegions (s.rd ++ s.wr) (off (State.addr P.B) 16) 4 :=
      ⟨P.rS, List.mem_append_right _ (by rw [k.wr]; exact pre.rS_mem),
        Offset.contains_base _ (by simp only [hdr] at hz; omega_using [hz]) (by omega_using [])⟩
    simp only [ctxW, stride, List.cons_append, List.nil_append]
    refine wp_ldr (by decide) ea rd fun s2 u2 => ?_
    refine wp_dp (op2_imm (by decide)) fun s3 u3 => wp_mov (op2_lsl (by decide)) fun s4 u4 => WP.block_nil ?_
    have m4 : s4.mem = s.mem := by rw [u4.mem, u3.mem, u2.mem]
    have r4 : Rest [.r7, .r9] s s4 := (u2.rest (by simp)).trans ((u3.rest (by simp)).trans (u4.rest (by simp)))
    have wl := pre.wle
    have e9 : s4.gpr .r9 = BitVec.ofNat 32 P.W := by
      rw [u4.other _ (by decide), u3.other _ (by decide), u2.gpr]
      apply BitVec.eq_of_toNat_eq
      have := k.cnt
      simp only [slot, w32] at this
      rw [this, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [wl])]
    have e7 : s4.gpr .r7 = BitVec.ofNat 32 (S P.W) := by
      rw [u4.gpr, u3.gpr, dpVal, u2.gpr]
      apply BitVec.eq_of_toNat_eq
      have := k.cnt
      simp only [slot, w32] at this
      rw [BitVec.toNat_shiftLeft, BitVec.toNat_add, this, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
      simp only [show (2 : BitVec 32).toNat = 2 from rfl, S]
      omega_using []
    have e8 : s4.gpr .r8 = P.B := by rw [r4.gpr _ (by decide), r8]
    have k4 := k.of_rest r4 m4
    exact ⟨⟨⟨⟨⟨e, k4⟩, ar.of_mem m4 r4 (by rw [r4.gpr _ (by decide), ar.ptr]), by rw [m4]; exact n0⟩,
      by rw [m4]; exact n4⟩, k4.ws e7 e8 e9⟩, e8⟩
  · refine VP.kv clrTopC_taint (fun _ _ h => h.1.2) fun σ s ⟨⟨⟨⟨⟨e, k⟩, ar, n0⟩, n4⟩, hw⟩, _⟩ => ?_
    have pre := k.pre
    have hW := pre.W_eq
    rw [← List.append_nil (clrTop mBase)]
    refine clrTopO_ok hw (by decide) (by decide) (by omega_using [hW]) fun t ht out nt rest => WP.block_nil ?_
    have hS := pre.S_eq
    have fit := pre.fitZ (j := mBase) (by decide)
    have kp : Keep P.B P.W [mBase] [] s.mem t.mem :=
      Keep.of_arr (d := 4 * (P.W - 2)) out (by simp only [S]; omega_using []) (by simp)
    have v : num t.mem P.B P.W aC = cv P σ := by
      have e0 := pre.numAt_val32 s.mem 0
      simp only [Nat.add_zero] at e0
      show num t.mem P.B P.W mBase = _
      rw [nt, ← e0, n0]
    have k2 := k.write1 kp (by decide) (by simp) rest.sp rest.rd rest.wr v (by simp)
    refine ⟨⟨e, k2.mono (fun j hj => ⟨by mem_sub, ?_⟩) fun d hd => ⟨hd, rfl⟩, ht⟩, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl <;>
        simp (config := {decide := true}) only [upd, ↓reduceIte, AX, A3, A0]
    · have out' : Outside (State.addr P.B) (P.oM + (arrAt P.w 0 + 8 * P.w)) 8 s.mem t.mem := by
        have e0 := pre.oM_arrAt 0
        rw [show P.oM + (arrAt P.w 0 + 8 * P.w) = arr P.W mBase + 4 * (P.W - 2) by
          rw [← Nat.add_assoc, e0]; congr 1; omega_using [hW]]
        exact out
      refine (MSp.of_ar ar n0 n4).of_outside pre out' (fun d k hd => ?_) ?_ ?_ ?_ rest.sp rest.rd rest.wr
      · rcases hd with h1 | ⟨_, h1⟩
        · left; have : 128 ≤ arrAt P.w 0 := by simp only [arrAt, Proof.Rsa.Mont.hdrBytes]; omega_using []
          omega_using [h1, this]
        · left; simp only [mHd] at h1; omega_using [h1]
      · right; simp only [arrAt]; omega_using []
      · have := pre.oM_arrAt 5
        have := Nat.le_trans (arr_mono (w := P.W) (show mBase + 5 ≤ nArr by decide)) pre.fits
        omega_arith
      · have hc : P.rW0.Contains (State.addr P.sp) (32 / 8) := by
          simp only [Region.Contains, BitVec.sub_self, BitVec.toNat_zero]; decide
        rw [rest.sp, k.sp, pre.sp]
        exact ((Keep.frameS (P := P) kp (fun j hj => by simp at hj; subst hj; exact fit)
          (by simp)).readW hc (fun r hr => by simp at hr; subst hr; exact pre.rW0_rS.symm) (by decide))

end

end VG.Proof.Dsa.Arm.Prime

end

/-! ### `Dsa.Arm.Prime.Mont7`, which this module and modules that import it used -/

section

/-! # A candidate on ARMv7: Montgomery multiplication modulo `c` ready (`montA_vp`)

The base of the working space into `r0` (`mont0_vp`), and the stride into its
header word 28 (`strideW_vp`).
-/

@[expose] public section

namespace VG.Proof.Dsa.Arm.Prime
open VG VG.Arm VG.Proof.Mont VG.Impl.Rsa.Arm.Keys VG.Impl.RsaKeyGen.Arm.Candidate VG.Proof.Rsa.Arm.Keys
open VG.Proof.X25519.Arm VG.Proof.Bignum.Arm
open VG.Proof.Rsa.Mont (arrAt numAt wOf wordAt Layout Keeps Operand)
open VG.Proof.Rsa.Arm.Recover (VP)

section
variable {P : CP}

/-- Frame word 0 holds the base. -/
theorem MSp.fw0 {σ s : State} (h : MSp P σ s) (sp : s.sp = P.sp) : fw s.mem P 0 = P.M0 := by
  have := h.saved
  rw [sp] at this
  simpa only [fw, off, BitVec.add_zero] using this

/-- `mont0`: the base into `r0`. -/
theorem mont0_vp {E : State → Prop} {X : State → State → Prop} (hX : ∀ σ s, X σ s → MSp P σ s)
    (hXr : ∀ σ s t, X σ s → t.mem = s.mem → t.sp = s.sp → t.rd = s.rd → t.wr = s.wr → X σ t) :
    VP (fun σ s => SX P E σ s ∧ X σ s) (.block mont0)
      (fun σ s => (SX P E σ s ∧ X σ s) ∧ s.gpr .r0 = P.M0) := by
  show VP _ (.block ([(Reg.r0, 0)].map fun p => Instr.ldrSp p.1 p.2)) _
  refine VP.ldrSp (fun σ₁ σ₂ s₁ s₂ h₁ h₂ => ?_) fun σ s ⟨⟨e, h, hw⟩, x⟩ => ?_
  · rw [h₁.1.2.1.sp, h₁.1.2.1.pre.sp, h₂.1.2.1.sp, h₂.1.2.1.pre.sp]
  have sp : s.sp = P.sp := h.sp.trans h.pre.sp
  refine h.bk.ldrSpV (o := 0) (by decide) (by decide) ((hX σ s x).fw0 sp) fun t u => WP.block_nil ?_
  have r := u.rest (ws := [.r0]) (by simp)
  exact ⟨⟨⟨e, h.of_rest r u.mem, hw.of_upd u (by decide) (by decide) (by decide)⟩,
    hXr σ s t x u.mem u.sp u.rd u.wr⟩, u.gpr⟩

/-- `strideW`: the stride into Montgomery multiplication's header word 28. -/
theorem strideW_vp {E : State → Prop} :
    VP (fun σ s => (SX P E σ s ∧ MSp P σ s) ∧ s.gpr .r0 = P.M0) (.block strideW)
      (fun σ s => SX P E σ s ∧ MS P σ s) := by
  refine VP.taint [.r0, .r7] strideW_taint (fun σ₁ σ₂ s₁ s₂ h₁ h₂ => ?_) fun σ s ⟨⟨⟨e, h, hw⟩, m⟩, r0⟩ => ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl)
    · rw [h₁.2, h₂.2]
    · rw [h₁.1.1.2.2.r7, h₂.1.1.2.2.r7]
  have pre := h.pre
  have hf := pre.fS
  have zl := pre.Z_le
  have e1 := pre.oM_arrAt 1
  have fit1 := Nat.le_trans (arr_mono (w := P.W) (show mBase + 1 ≤ nArr by decide)) pre.fits
  have a1 : 256 ≤ arrAt P.w 1 := by simp only [arrAt, Proof.Rsa.Mont.hdrBytes]; omega_using []
  unfold strideW
  refine wp_mov (op2_imm (by decide)) fun u1 v1 => ?_
  have hw1 := hw.of_upd v1 (by decide) (by decide) (by decide)
  have ea : State.addr (u1.gpr .r0 + BitVec.ofNat 32 224) = off (State.addr P.B) (P.oM + 224) := by
    rw [v1.other _ (by decide), r0, ← pre.M0_off]; exact addr_add (by have := pre.M0_toNat; omega_using [hf, e1, fit1, a1, this])
  have eb : State.addr (u1.gpr .r0 + BitVec.ofNat 32 (224 + 4)) =
      off (State.addr P.B) (P.oM + 224) + BitVec.ofNat 64 4 := by
    rw [v1.other _ (by decide), r0, addr_add (by have := pre.M0_toNat; omega_using [hf, e1, fit1, a1, this]), pre.M0_addr, Offset.add_add,
      Offset.add_add]
  refine WP.mono (store64_ok u1 .r7 .r1 .r0 224 (off (State.addr P.B) (P.oM + 224)) (by decide) ea eb
    (hw1.write (by omega_using [e1, fit1, a1])) (by rw [Offset.add_add]; exact hw1.write (by omega_using [e1, fit1, a1]))) fun t ⟨mt, rt⟩ => ?_
  have v64 : (u1.gpr .r1 ++ u1.gpr .r7) = BitVec.ofNat 64 (8 * (P.w + 2)) := by
    rw [v1.gpr, v1.other _ (by decide), hw.r7, pre.S_eq]
    apply BitVec.eq_of_toNat_eq
    have := pre.w4
    rw [BitVec.toNat_append, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [this]),
      Nat.mod_eq_of_lt (by omega_using [this])]
    simp
  rw [v64] at mt
  have out := writeW_outside u1.mem (State.addr P.B) (d := P.oM + 224) (BitVec.ofNat 64 (8 * (P.w + 2)))
    (by omega_using [hf, e1, fit1])
  rw [← mt, v1.mem] at out
  -- Within the header.
  have fH : Frame [⟨State.addr P.M0, 256⟩] s.mem t.mem := by
    rw [mt, v1.mem, ← pre.M0_off]
    exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Offset.contains_base _ (by decide) (by
      have := pre.M0_toNat; omega_using []))
  have kp := keep_of_frameH pre fH
  have ht : KS P σ (AX P σ) LX (V3 P σ) [sUsed] t :=
    h.core kp (by simp only [List.mem_range'_1]; intro j hj; simp only [nArr]; omega_using [hj]) (by simp)
      (by rw [rt.sp, v1.sp]) (by rw [rt.rd, v1.rd]) (by rw [rt.wr, v1.wr]) (h.arrs_keep kp (fun j hj hj' => by
        simp only [List.mem_range'_1] at hj'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
        rcases hj with rfl | rfl | rfl | rfl | rfl <;> simp [mBase, aCm1, aTwo, aOne, aC] at hj' <;> omega)
        (by simp)) (h.sl_keep kp (by simp) (by simp)) h.live_lt h.ls_ok
  have sp : t.sp = s.sp := by rw [rt.sp, v1.sp]
  have a0 : 256 ≤ arrAt P.w 0 := by simp only [arrAt, Proof.Rsa.Mont.hdrBytes]; omega_using []
  have sv : t.mem.readW (State.addr t.sp) 32 = s.mem.readW (State.addr s.sp) 32 := by
    rw [sp, h.sp, pre.sp]
    refine fH.readW (r := P.rW0) (by simp only [Region.Contains, BitVec.sub_self, BitVec.toNat_zero]; decide)
      (fun r hr => ?_) (by decide)
    simp only [List.mem_singleton] at hr; subst hr
    refine pre.rW0_rM.sub_right ?_
    have := Offset.sub_base (State.addr P.M0) (d := 0) (n := 256) (k := 8 * P.lenM) (by simp only [CP.lenM]; omega_using [])
    simpa only [BitVec.add_zero] using this
  refine ⟨⟨e, ht, hw1.rest rt⟩, ⟨m.of_outside pre out (fun d k hd => ?_) (.inr (by simp only [arrAt, Proof.Rsa.Mont.hdrBytes]; omega_using []))
    (by have := pre.oM_arrAt 5; have := Nat.le_trans (arr_mono (w := P.W) (show mBase + 5 ≤ nArr by decide)) pre.fits
        omega_arith) sv sp (by rw [rt.rd, v1.rd]) (by rw [rt.wr, v1.wr]), ?_⟩⟩
  · rcases hd with h1 | ⟨h1, _⟩
    · left; omega_using [h1]
    · right; omega_using [a0, h1]
  · unfold wordAt
    rw [show State.addr P.M0 + BitVec.ofNat 64 (8 * 28) = off (State.addr P.M0) 224 from rfl, pre.M0_off, mt,
      Mem.readW_writeW_self64]

/-- `MSp` of the same memory. -/
theorem MSp.of_same {σ s t : State} (h : MSp P σ s) (mem : t.mem = s.mem) (sp : t.sp = s.sp) (rd : t.rd = s.rd)
    (wr : t.wr = s.wr) : MSp P σ t :=
  h.of_read (fun _ _ _ => by rw [mem]) (by rw [mem]) (by rw [mem, sp]) sp rd wr

/-- Montgomery multiplication modulo `c`: ready, with `R² mod c` in its array 4. -/
theorem montA_vp (A : CallOp) (D : CallDbl) {E : State → Prop} :
    VP (SX P E) (montA A.op D.dbl) (fun σ s => SX P E σ s ∧ MS P σ s) := by
  simp only [montA, seqs]
  exact montSet_vp.seq (setup_vp.seq (pinv_vp.seq ((r2_vp A D).seq (ctxClr_vp.seq
    ((mont0_vp (X := MSp P) (fun _ _ h => h) fun _ _ _ h m sp rd wr => h.of_same m sp rd wr).seq strideW_vp)))))

end

end VG.Proof.Dsa.Arm.Prime

end

end

/-! ### `Dsa.Arm.Prime.Mont9`, which the modules that import this one used -/

section

/-! # A candidate on ARMv7: the Montgomery forms of 1 and −1 (`montB_vp`)

`St.pctxClr`: after a multiplication, the context and the top words of its
result's key array cleared; `montB`: `R mod c` (from `1 · R²`) into the key
arrays `mBase + 1` and `mBase + 9`, and `c − R mod c` into `mBase + 10`.
-/

@[expose] public section

namespace VG.Proof.Dsa.Arm.Prime
open VG VG.Arm VG.Proof.Mont VG.Impl.Rsa.Arm.Keys VG.Impl.RsaKeyGen.Arm.Candidate VG.Proof.Rsa.Arm.Keys
open VG.Proof.X25519.Arm VG.Proof.Bignum.Arm
open VG.Proof.Rsa.Mont (arrAt numAt wOf wordAt Layout Keeps Operand)
open VG.Proof.Rsa.Arm.Recover (VP sub32)

section
variable {P : CP} {E : State → Prop} {A : State → Nat → Nat} {L : List Nat} {V : State → Nat → Nat}
  {LS : List Nat}

/-- After a multiplication into array `j`: the context, and `[mBase + j]`'s
top words cleared, so that its key number is Montgomery multiplication's. -/
theorem St.pctxClr {j : Nat} (cert : Cert (.block (clrTop (mBase + j)))) (hj : j < 8) (hjM : MOk (mBase + j))
    {x : State → Nat} :
    VP (fun σ s => (E σ ∧ KS P σ (A σ) L (V σ) LS s) ∧ MS P σ s ∧ numAt s.mem (State.addr P.M0) P.w j = x σ)
      (.block (ctx ++ clrTop (mBase + j)))
      (fun σ s => St P E (fun σ => upd (A σ) (mBase + j) (x σ)) ((mBase + j) :: L) V LS σ s ∧ MS P σ s) := by
  rw [show ctx ++ clrTop (mBase + j) = [.ldrSp .r8 aoS] ++ (ctxW ++ clrTop (mBase + j)) from rfl]
  refine VP.block_append (G := fun σ s => ((E σ ∧ KS P σ (A σ) L (V σ) LS s) ∧ MS P σ s ∧
    numAt s.mem (State.addr P.M0) P.w j = x σ) ∧ s.gpr .r8 = P.B) ?_ ?_
  · show VP _ (.block ([(Reg.r8, aoS)].map fun p => Instr.ldrSp p.1 p.2)) _
    refine VP.ldrSp (fun σ₁ σ₂ s₁ s₂ h₁ h₂ => ?_) fun σ s ⟨⟨e, k⟩, m, n⟩ => ?_
    · rw [h₁.1.2.sp, h₁.1.2.pre.sp, h₂.1.2.sp, h₂.1.2.pre.sp]
    refine k.ldrSp (o := aoS) (by decide) fun t u => WP.block_nil ⟨⟨⟨e, k.of_rest (u.rest (ws := [.r8])
      (by simp)) u.mem⟩, ⟨m.toMSp.of_same u.mem u.sp u.rd u.wr, by rw [u.mem]; exact m.stride⟩,
      by rw [u.mem]; exact n⟩, by rw [u.gpr, k.pre.aS]⟩
  refine VP.block_append (G := fun σ s => (((E σ ∧ KS P σ (A σ) L (V σ) LS s) ∧ MS P σ s ∧
    numAt s.mem (State.addr P.M0) P.w j = x σ) ∧ Ws s P.B P.Z P.W nArr) ∧ s.gpr .r8 = P.B) ?_ ?_
  · refine VP.taint [.r8] ctxW_taint (fun σ₁ σ₂ s₁ s₂ h₁ h₂ r hr => ?_) fun σ s ⟨⟨⟨e, k⟩, m, n⟩, r8⟩ => ?_
    · simp only [List.mem_singleton] at hr; subst hr; rw [h₁.2, h₂.2]
    have pre := k.pre
    have hz := pre.hdr_Z
    have hf := pre.fS
    have ea : State.addr (s.gpr .r8 + BitVec.ofNat 32 16) = off (State.addr P.B) 16 := by
      rw [r8]; exact addr_add (by simp only [hdr] at hz; omega_using [hz, hf])
    have rd : InRegions (s.rd ++ s.wr) (off (State.addr P.B) 16) 4 :=
      ⟨P.rS, List.mem_append_right _ (by rw [k.wr]; exact pre.rS_mem),
        Offset.contains_base _ (by simp only [hdr] at hz; omega_using [hz]) (by omega_using [])⟩
    simp only [ctxW, stride, List.cons_append, List.nil_append]
    refine wp_ldr (by decide) ea rd fun s2 u2 => ?_
    refine wp_dp (op2_imm (by decide)) fun s3 u3 => wp_mov (op2_lsl (by decide)) fun s4 u4 => WP.block_nil ?_
    have m4 : s4.mem = s.mem := by rw [u4.mem, u3.mem, u2.mem]
    have r4 : Rest [.r7, .r9] s s4 := (u2.rest (by simp)).trans ((u3.rest (by simp)).trans (u4.rest (by simp)))
    have wl := pre.wle
    have e9 : s4.gpr .r9 = BitVec.ofNat 32 P.W := by
      rw [u4.other _ (by decide), u3.other _ (by decide), u2.gpr]
      apply BitVec.eq_of_toNat_eq
      have := k.cnt
      simp only [slot, w32] at this
      rw [this, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [wl])]
    have e7 : s4.gpr .r7 = BitVec.ofNat 32 (S P.W) := by
      rw [u4.gpr, u3.gpr, dpVal, u2.gpr]
      apply BitVec.eq_of_toNat_eq
      have := k.cnt
      simp only [slot, w32] at this
      rw [BitVec.toNat_shiftLeft, BitVec.toNat_add, this, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
      simp only [show (2 : BitVec 32).toNat = 2 from rfl, S]
      omega_using []
    have e8 : s4.gpr .r8 = P.B := by rw [r4.gpr _ (by decide), r8]
    have k4 := k.of_rest r4 m4
    exact ⟨⟨⟨⟨e, k4⟩, ⟨m.toMSp.of_same m4 r4.sp r4.rd r4.wr, by rw [m4]; exact m.stride⟩, by rw [m4]; exact n⟩,
      k4.ws e7 e8 e9⟩, e8⟩
  · refine VP.kv cert (fun _ _ h => h.1.2) fun σ s ⟨⟨⟨⟨e, k⟩, m, n⟩, hw⟩, _⟩ => ?_
    have pre := k.pre
    have hW := pre.W_eq
    rw [← List.append_nil (clrTop (mBase + j))]
    refine clrTopO_ok hw (by simp only [mBase, nArr]; omega_using [hj]) (by decide) (by omega_using [hW]) fun t ht out nt rest => WP.block_nil ?_
    have hS := pre.S_eq
    have fit := pre.fitZ (j := mBase + j) (by simp only [mBase, nArr]; omega_using [hj])
    have kp : Keep P.B P.W [mBase + j] [] s.mem t.mem :=
      Keep.of_arr (d := 4 * (P.W - 2)) out (by simp only [S]; omega_using []) (by simp)
    have v : num t.mem P.B P.W (mBase + j) = x σ := by
      rw [nt, ← pre.numAt_val32, n]
    exact ⟨⟨e, k.write1 kp (by simp only [mBase, nArr]; omega_using [hj]) (by simp) rest.sp rest.rd rest.wr v (by simp), ht⟩,
      m.of_keep pre kp (by simp only [List.mem_singleton]; rintro _ rfl; exact hjM) (by simp) rest.sp rest.rd rest.wr
        (k.sp.trans pre.sp)⟩

end

end VG.Proof.Dsa.Arm.Prime

end

end

/-! # A candidate on ARMv7: Montgomery multiplications as pieces

`St.pmont0`: the base into `r0`; `St.pmontOp`: a Montgomery multiplication
modulo `c`, which keeps `MS` and the key arrays but its own two and its
result's; `St.pctxClr`: the context, and the top words of the result's key
array cleared.
-/

@[expose] public section

namespace VG.Proof.Dsa.Arm.Prime
open VG VG.Arm VG.Proof.Mont VG.Impl.Rsa.Arm.Keys VG.Impl.RsaKeyGen.Arm.Candidate VG.Proof.Rsa.Arm.Keys
open VG.Proof.X25519.Arm VG.Proof.Bignum.Arm
open VG.Proof.Rsa.Mont (arrAt numAt wOf wordAt Layout Keeps Operand)
open VG.Proof.Rsa.Arm.Recover (VP)

section
variable {P : CP} {E : State → Prop} {A' : State → Nat → Nat} {L : List Nat} {V : State → Nat → Nat}
  {LS : List Nat}

theorem MS.ready {σ s : State} (h : MS P σ s) (pre : In P σ) (r0 : s.gpr .r0 = P.M0) :
    ArithmeticReady P.M0 P.lenM P.w s :=
  ⟨h.workspace, h.layout, h.width, r0, h.inverse, by rw [h.n0]; exact cv_gt pre, h.stackRead, h.stackSep, h.saved⟩

/-- A Montgomery multiplication's frame keeps `MS`. -/
theorem MS.of_keeps {σ s t : State} (pre : In P σ) (h : MS P σ s) {o : Nat} (ho : o < 8) (ho0 : o ≠ 0)
    (ho4 : o ≠ 4) (k : Keeps (State.addr P.M0) P.lenM P.w o s.mem t.mem) (fr : Frame [P.rM, P.rC] s.mem t.mem)
    (spw : s.sp = P.sp) (sp : t.sp = s.sp) (rd : t.rd = s.rd) (wr : t.wr = s.wr) : MS P σ t := by
  have hw := pre.w4
  have a : ∀ j, arrAt P.w j = 256 + j * (8 * (P.w + 2)) := fun j => rfl
  have kb : ∀ i, i < 8 * P.lenM → (i < arrAt P.w 1 ∨ arrAt P.w 4 ≤ i ∧ i < arrAt P.w 4 + 8 * P.w) →
      t.mem (State.addr P.M0 + BitVec.ofNat 64 i) = s.mem (State.addr P.M0 + BitVec.ofNat 64 i) := by
    intro i hi hr
    refine k i hi fun j hj => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    have e1 := a 1; have e2 := a 2; have e3 := a 3; have e4 := a 4; have e5 := a 5; have eo := a o
    have m1 : o * (8 * (P.w + 2)) ≥ 1 * (8 * (P.w + 2)) := Nat.mul_le_mul_right _ (by omega)
    rcases hj with hj | hj | hj <;> rw [hj]
    · simp only [Proof.Rsa.Mont.aAcc]; omega_using [hr, e1, e2, e4]
    · simp only [Proof.Rsa.Mont.aTmp]; omega_using [hr, e1, e3, e4]
    · rcases (by omega_using [ho4] : o < 4 ∨ 4 < o) with c | c
      · have : (o + 1) * (8 * (P.w + 2)) ≤ 4 * (8 * (P.w + 2)) := Nat.mul_le_mul_right _ (by omega_using [c])
        rw [Nat.add_mul] at this; omega_using [hr, e1, e4, eo, m1, this]
      · have : 5 * (8 * (P.w + 2)) ≤ o * (8 * (P.w + 2)) := Nat.mul_le_mul_right _ (by omega_using [c])
        omega_using [hr, e1, e4, eo, this]
  have lm : arrAt P.w 8 = 8 * P.lenM := by simp only [arrAt, Proof.Rsa.Mont.hdrBytes, CP.lenM]; omega_using []
  have a28 : arrAt P.w 4 + 8 * P.w ≤ arrAt P.w 8 := by simp only [arrAt]; omega_using []
  refine h.of_read (fun d n hd => ?_) ?_ ?_ sp rd wr
  · have hb : d + n ≤ arrAt P.w 1 := by
      have : 232 ≤ arrAt P.w 0 := by simp only [arrAt, Proof.Rsa.Mont.hdrBytes]; omega_using []
      rcases hd with (h1 | ⟨_, h1⟩) | ⟨_, h1⟩ <;> simp only [mHd, arrAt] at * <;> omega_arith
    refine Mem.read_congr fun i hi => ?_
    simp only [off]; rw [Offset.add_add]
    exact kb _ (by simp only [arrAt] at *; omega_using [lm, hb, hi]) (.inl (by simp only [arrAt] at *; omega_using [hb, hi]))
  · unfold numAt
    exact congrArg BitVec.toNat (Mem.read_congr fun i hi => by
      rw [Offset.add_add]; exact kb _ (by omega_using [lm, a28, hi]) (.inr ⟨by omega_using [], by omega_using [hi]⟩))
  · rw [sp]
    have hc : (⟨State.addr s.sp, 4⟩ : Region).Contains (State.addr s.sp) (32 / 8) := by
      simp only [Region.Contains, BitVec.sub_self, BitVec.toNat_zero]; decide
    refine fr.readW hc (fun r hr => ?_) (by decide)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact h.stackSep
    · have spf := pre.spFit
      have lo := pre.spLo
      rw [spw]
      show (⟨State.addr P.sp, 4⟩ : Region).Disjoint ⟨State.addr (P.sp - BitVec.ofNat 32 104), 104⟩
      rw [FrameStack.addr_sub' lo]
      have := Offset.disjoint_below (State.addr P.sp) (n := 104) (d := 0) (k := 4) (by omega_arith)
      simpa using this

/-- `mont0`: the base into `r0`. -/
theorem St.pmont0 :
    VP (fun σ s => St P E A' L V LS σ s ∧ MS P σ s) (.block mont0)
      (fun σ s => (St P E A' L V LS σ s ∧ MS P σ s) ∧ s.gpr .r0 = P.M0) := by
  show VP _ (.block ([(Reg.r0, 0)].map fun p => Instr.ldrSp p.1 p.2)) _
  refine VP.ldrSp (fun σ₁ σ₂ s₁ s₂ h₁ h₂ => ?_) fun σ s ⟨⟨e, h, hw⟩, x⟩ => ?_
  · rw [h₁.1.2.1.sp, h₁.1.2.1.pre.sp, h₂.1.2.1.sp, h₂.1.2.1.pre.sp]
  have sp : s.sp = P.sp := h.sp.trans h.pre.sp
  refine h.bk.ldrSpV (o := 0) (by decide) (by decide) (x.toMSp.fw0 sp) fun t u => WP.block_nil ?_
  have r := u.rest (ws := [.r0]) (by simp)
  exact ⟨⟨⟨e, h.of_rest r u.mem, hw.of_upd u (by decide) (by decide) (by decide)⟩,
    ⟨x.toMSp.of_same u.mem u.sp u.rd u.wr, by rw [u.mem]; exact x.stride⟩⟩, u.gpr⟩

/-- A Montgomery multiplication modulo `c` by the product `A`, `[o] := [a] [b] R⁻¹` in its arrays. -/
theorem St.pmontOp (A : CallOp) {o a b : Nat} (ho : Operand o) (ha : Operand a) (hb : Operand b) (ho0 : o ≠ 0)
    (ho4 : o ≠ 4) {na nb : State → Nat}
    (hn : ∀ σ s, St P E A' L V LS σ s → MS P σ s →
      numAt s.mem (State.addr P.M0) P.w a = na σ ∧ numAt s.mem (State.addr P.M0) P.w b = nb σ)
    (hnb : ∀ σ, E σ → In P σ → nb σ < cv P σ) {L' : List Nat}
    (hL' : ∀ j ∈ L', j ∈ L ∧ j ≠ mBase + 2 ∧ j ≠ mBase + 3 ∧ j ≠ mBase + o) :
    VP (fun σ s => (St P E A' L V LS σ s ∧ MS P σ s) ∧ s.gpr .r0 = P.M0) (A.op o a b)
      (fun σ s => (E σ ∧ KS P σ (A' σ) L' (V σ) LS s) ∧ MS P σ s ∧
        numAt s.mem (State.addr P.M0) P.w o < cv P σ ∧
        numAt s.mem (State.addr P.M0) P.w o * 2 ^ (64 * P.w) % cv P σ = na σ * nb σ % cv P σ) := by
  have fitM : arrAt P.w 3 + 32 ≤ 8 * P.lenM := by simp only [arrAt, Proof.Rsa.Mont.hdrBytes, CP.lenM]; omega_arith
  refine VP.of_ct (fun σ₁ σ₂ => (A.op_ct (base := P.M0) (len := P.lenM) (w := P.w) ho ha hb fitM).mono
    (fun s t ⟨⟨⟨⟨e₁, h₁, w₁⟩, m₁⟩, r₁⟩, ⟨⟨⟨e₂, h₂, w₂⟩, m₂⟩, r₂⟩⟩ =>
      ⟨⟨m₁.ready h₁.pre r₁, h₁.pre.callStack (h₁.sp.trans h₁.pre.sp), ?_⟩,
        ⟨m₂.ready h₂.pre r₂, h₂.pre.callStack (h₂.sp.trans h₂.pre.sp), ?_⟩,
      by rw [h₁.sp, h₁.pre.sp, h₂.sp, h₂.pre.sp]⟩) fun _ _ _ => trivial) fun σ s ⟨⟨⟨e, h, hw⟩, m⟩, r0⟩ => ?_
  · rw [(hn σ₁ s ⟨e₁, h₁, w₁⟩ m₁).2, m₁.n0]; exact hnb σ₁ e₁ h₁.pre
  · rw [(hn σ₂ t ⟨e₂, h₂, w₂⟩ m₂).2, m₂.n0]; exact hnb σ₂ e₂ h₂.pre
  have pre := h.pre
  have spw : s.sp = P.sp := h.sp.trans pre.sp
  obtain ⟨va, vb⟩ := hn σ s ⟨e, h, hw⟩ m
  refine WP.mono (A.op_ok s (m.ready pre r0) (pre.callStack spw) ho ha hb ho0
    (by rw [vb, m.n0]; exact hnb σ e pre))
    fun t ⟨ar, n0, lt, val, keeps, f, rest⟩ => ⟨⟨e, ?_⟩, ?_, by rw [← m.n0]; exact lt,
      by rw [← m.n0, ← va, ← vb]; exact val⟩
  · have fr : Frame [P.rM, P.rC] s.mem t.mem := f.sub fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact ⟨P.rM, by simp, fun _ h => h⟩
      · exact ⟨P.rC, by simp, by rw [spw]; exact pre.below48⟩
    have kp := keep_of_mont pre (keeps_mixC pre keeps) (frame_mixC fr)
    refine (h.restrict fun j hj => (hL' j hj).1).of_outJ (outs_of_mixC pre kp) (fun j hj hj' => ?_)
      (h.frame.trans (fr.sub fun r hr => ?_)) rest.sp rest.rd rest.wr
    · obtain ⟨_, h2, h3, ho'⟩ := hL' j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj'
      rcases hj' with rfl | rfl | rfl <;> simp_all
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact ⟨P.rS, by simp, pre.rM_sub⟩
      · exact ⟨P.rC, by simp, fun _ h => h⟩
  · exact m.of_keeps pre ho.1 ho0 ho4 keeps (f.sub fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact ⟨P.rM, by simp, fun _ h => h⟩
      · exact ⟨P.rC, by simp, by rw [spw]; exact pre.below48⟩) spw rest.sp rest.rd rest.wr

end

end VG.Proof.Dsa.Arm.Prime
