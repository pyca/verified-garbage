module

import VerifiedGarbage.Proof.Ffdh.VettedTableFacts
public import VerifiedGarbage.Impl.Ffdh.RISCV64
public import VerifiedGarbage.Impl.Ffdh.RISCV64.Cached
public import VerifiedGarbage.Impl.Ffdh.RISCV64.CachedSearch
public import VerifiedGarbage.Impl.Ffdh.RISCV64.Derive
public import VerifiedGarbage.Impl.Ffdh.RISCV64.Fn
public import VerifiedGarbage.Proof.Bignum.RISCV64.PreCT
public import VerifiedGarbage.Proof.Ffdh.ParameterPublic
public import VerifiedGarbage.Proof.Ffdh.RISCV64.CT
public import VerifiedGarbage.Proof.Ffdh.RISCV64.Cached.AttemptCorrect
public import VerifiedGarbage.Proof.Ffdh.RISCV64.Cached.Front
public import VerifiedGarbage.Proof.Ffdh.RISCV64.Cached.PcCorrect
public import VerifiedGarbage.Proof.Ffdh.RISCV64.Cached.SearchProof.Data
public import VerifiedGarbage.Proof.Ffdh.RISCV64.CheckPrivate.Verified
public import VerifiedGarbage.Proof.Ffdh.RISCV64.Derive.Body
public import VerifiedGarbage.Proof.Ffdh.RISCV64.Derive.CT
public import VerifiedGarbage.Proof.Ffdh.RISCV64.Domain.Body
public import VerifiedGarbage.Proof.Ffdh.RISCV64.Generation.Init
public import VerifiedGarbage.Proof.Ffdh.RISCV64.Generation.Search.Verified
public import VerifiedGarbage.Proof.Ffdh.RISCV64.KeyGeneration.Init
public import VerifiedGarbage.Proof.Ffdh.RISCV64.Out
public import VerifiedGarbage.Proof.Ffdh.RISCV64.Power
public import VerifiedGarbage.Proof.Ffdh.RISCV64.VettedValidation.Verified
public import VerifiedGarbage.Proof.Framework.Contract
public import VerifiedGarbage.Proof.Framework.RISCV64.ScrubCall
public import VerifiedGarbage.Proof.Framework.RISCV64.Taint
public import VerifiedGarbage.Proof.Framework.RISCV64.TaintSym
public import VerifiedGarbage.Proof.Framework.RelCT
public import VerifiedGarbage.Proof.Variants.MillerRabin.RISCV64
public import VerifiedGarbage.Spec.Ffdh.CachedKeyGenerationContract
public import VerifiedGarbage.Spec.Ffdh.Contract
public import VerifiedGarbage.Spec.Ffdh.DerivePublicContract
public import VerifiedGarbage.Spec.Ffdh.KeyGenerationContract
public import VerifiedGarbage.TCB.RISCV64.Target
import VerifiedGarbage.Proof.Bignum.Math
import VerifiedGarbage.Proof.Bignum.Octets
import VerifiedGarbage.Proof.Bignum.RISCV64.PubCorrect
import VerifiedGarbage.Proof.Bignum.RISCV64.PubLoad
import VerifiedGarbage.Proof.Dsa.RISCV64.Ctx
import VerifiedGarbage.Proof.Ffdh.CachedSat
import VerifiedGarbage.Proof.Ffdh.ContextRows
import VerifiedGarbage.Proof.Ffdh.Domain
import VerifiedGarbage.Proof.Ffdh.RISCV64.Cached.SearchProof.CT
import VerifiedGarbage.Proof.Ffdh.RISCV64.Cached.SearchProof.Correct
import VerifiedGarbage.Proof.Ffdh.RISCV64.Derive.Correct
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.RelCTAssoc
import VerifiedGarbage.Proof.Rsa.RISCV64.Scrub
import VerifiedGarbage.Proof.Framework.RISCV64.FramedScrub
import VerifiedGarbage.Proof.Framework.RISCV64.FramedArgs
import VerifiedGarbage.Proof.Ffdh.Local
meta import VerifiedGarbage.Proof.Bignum.Octets
meta import VerifiedGarbage.Proof.Bignum.RISCV64.PubCorrect
meta import VerifiedGarbage.Proof.Ffdh.Domain
meta import VerifiedGarbage.Proof.Ffdh.RISCV64.Domain.Body
meta import VerifiedGarbage.Proof.Ffdh.RISCV64.Power
meta import VerifiedGarbage.Proof.Framework.AddrArith
meta import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.Omega
meta import VerifiedGarbage.Proof.Framework.RelCTAssoc
meta import VerifiedGarbage.Spec.Ffdh.CachedKeyGenerationContract
meta import VerifiedGarbage.Spec.Ffdh.Contract
meta import VerifiedGarbage.TCB.RISCV64.Target
public meta import VerifiedGarbage.Proof.Bignum.RISCV64.PreCT
public meta import VerifiedGarbage.Proof.Bignum.RISCV64.Run
public meta import VerifiedGarbage.Proof.Ffdh.RISCV64.CT
public meta import VerifiedGarbage.Proof.Ffdh.RISCV64.Cached.AttemptCorrect
public meta import VerifiedGarbage.Proof.Ffdh.RISCV64.Cached.Front
public meta import VerifiedGarbage.Proof.Ffdh.RISCV64.Cached.PcCorrect
public meta import VerifiedGarbage.Proof.Ffdh.RISCV64.Derive.CT
public meta import VerifiedGarbage.Proof.Framework.RISCV64.Taint
public meta import VerifiedGarbage.Proof.Framework.RISCV64.TaintSym
public meta import VerifiedGarbage.Proof.Framework.RelCT

/-!
# `vg_ffdh_generate_key_cached` on RISC-V: constant time

The public data `GData`: `vg_ffdh_derive_public`'s (`Derive.DD`), whose
range bit is that of the cut scalar (`cutC`, which the status reveals,
`cutC_eq`), `rand`'s and the context's addresses, the scalar's width and
g. The predicates carry `Derive.AR`, `rand` in `t1`, x's and `rand`'s facts
(`XR`), the range bit (`KPI`) and the context's (`CX`) to the scalar. In
range, the comb's predicates (`KG2`–`KG6`) carry what is left to run, from
its correctness, to what the mask of x needs (`KQ5`).
-/

@[expose] public section

namespace VG.Proof.Ffdh.RISCV64.Cached

open VG VG.RISCV64 VG.RISCV64.Taint VG.Proof.Mont VG.Impl.Bignum VG.Impl.Bignum.RISCV64
  VG.Impl.Ffdh.RISCV64 VG.Impl.Ffdh.RISCV64.Cached VG.Impl.Ffdh.RISCV64.Cached.Generate
open VG.Proof.Bignum.RISCV64
open VG.Proof.Ffdh.RISCV64
open VG.Proof.Ffdh.RISCV64.GenerateKey (XR maskPre_ok masked_ok)
open VG.Proof.Ffdh.RISCV64.Derive (AR bnd DD inRange Inv W Z4 RB)
open VG.Proof.Ffdh.KeyScalar (cut)
open VG.Proof.Bignum (slot)
open VG.Proof.Bignum.RISCV64.Pre (Two Pins two_post two_taint)

/-- Whether the cut scalar is within its bound. -/
def cutC (x : XD) (R : Addr) (bits : Nat) (m : Mem) : Bool :=
  decide (0 < Spec.Rsa.os2ip (cut (Spec.Rsa.bytesAt m R x.k) (x.k - (bits + 7) / 8) (ScalarWidth.mask bits)) ∧
    Spec.Rsa.os2ip (cut (Spec.Rsa.bytesAt m R x.k) (x.k - (bits + 7) / 8) (ScalarWidth.mask bits)) < bnd m x.D x.k x.L x.p)

/-- The public data of a run. -/
structure GData where
  d : DD
  R : Addr
  C : Addr
  bits : Nat
  G : Nat

def cgOf (s : State) : GData :=
  ⟨⟨cgx s, cutC (cgx s) (s.gpr .a7) (cgBits s) s.mem⟩, s.gpr .a7, stackArg s 3, cgBits s, (cgA s).g⟩

/-- The range bit, as the data has it. -/
def KPI (g : GData) (s : State) : Prop := cutC g.d.x g.R g.bits s.mem = g.d.v

theorem KPI.keep {g : GData} {s t u : State} {o n : Nat} (h : KPI g s) (hc : Ctx g.d.x u) (hx : XR g.d.x g.R u)
    (hm : Outside g.d.x.S o n s.mem t.mem) (hn : o + n ≤ g.d.x.Z) : KPI g t := by
  have hL := hc.hL
  have eR := Pub.bytes_apart hm hn hx.sepRS
  have eb : bnd t.mem g.d.x.D g.d.x.k g.d.x.L g.d.x.p = bnd s.mem g.d.x.D g.d.x.k g.d.x.L g.d.x.p := by
    unfold bnd
    by_cases hq : g.d.x.L = 3 * g.d.x.k
    · rw [ite_eq_left hq, ite_eq_left hq, Pub.bytes_apart hm hn fun i hi => by
        have h' := hc.sepD (2 * g.d.x.k + i) (by omega_arith); rw [← Derive.off_off] at h'; exact h']
    · rw [ite_eq_right hq, ite_eq_right hq]
  unfold KPI cutC
  rw [eR, eb]
  exact h

/-- `Φ` of the data, with the argument registers, `rand`, its facts, the
range bit and the context's facts. -/
def KU (Φ : XD → State → Prop) (g : GData) (s : State) : Prop :=
  Φ g.d.x s ∧ AR g.d.x s ∧ s.gpr .t1 = g.R ∧ XR g.d.x g.R s ∧ KPI g s ∧ CX g.d.x g.C g.bits g.G s ∧
    g.d.x.Y = off g.d.x.D g.d.x.k

theorem KU.keep {Φ Ψ : XD → State → Prop} {g : GData} {s t : State} (h : KU Φ g s) (hc : ∀ x s, Φ x s → Ctx x s)
    (h' : Ψ g.d.x t) (ha : Arr g.d.x s.mem t.mem) (k : Keep [.a0, .t6, .t3, .t4, .t5] s t) : KU Ψ g t := by
  have hZ := (hc _ _ h.1).hZ
  unfold slot hdrBytes at hZ
  exact ⟨h', h.2.1.keep k, (k.gpr (by decide)).trans h.2.2.1, h.2.2.2.1.keep k.2.1 k.2.2,
    h.2.2.2.2.1.keep (hc _ _ h.1) h.2.2.2.1 ha (by omega_arith),
    h.2.2.2.2.2.1.keep (hc _ _ h.1) k.2.1 k.2.2 ha, h.2.2.2.2.2.2⟩

/-- `KU Base` after the return address's store to the header's word at 224. -/
theorem KU.withRa {g : GData} {s : State} (h : KU Base g s) {m : Mem} (hm : Outside g.d.x.S 224 8 s.mem m) :
    KU Base g { s with mem := m } := by
  have hc := h.1.ctx
  have hZ := hc.hZ
  unfold slot hdrBytes at hZ
  exact ⟨Base.withRa h.1 hm, ⟨h.2.1.a2, h.2.1.a3, h.2.1.a4, h.2.1.a5, h.2.1.a6⟩, h.2.2.1, h.2.2.2.1.keep rfl rfl,
    h.2.2.2.2.1.keep hc h.2.2.2.1 hm (by omega_arith), h.2.2.2.2.2.1.keepO hc rfl rfl hm (by decide) (by omega_arith),
    h.2.2.2.2.2.2⟩

/-- The return address's store, in `KU Base`. -/
theorem GRa {g : GData} {s : State} (h : KU Base g s) :
    WP isa (.block [.store .d .ra .s6 PublicChecked.raOff]) s (KU Base g) := by
  have hc := h.1.ctx
  have hn := hc.scr.nowrap
  have hZ := hc.hZ
  unfold slot hdrBytes at hZ
  have e6 : s.gpr .s6 + BitVec.ofNat 64 PublicChecked.raOff = off g.d.x.S 224 := by rw [h.1.s6]; rfl
  exact Pub.raSave_ok e6 (hc.scr.al8 (d := 224) (by omega_arith) (by decide))
    (hc.scr.st (d := 224) (n := 8) (by omega_arith))
    (h.withRa (VG.Proof.Bignum.writeW_outside s.mem g.d.x.S (d := 224) (s.gpr .ra) (by omega_arith)))

/-! ## The predicates -/

def KP0 (g : GData) (s : State) : Prop := cgContract.pre s ∧ cgOf s = g

/-- The front after its first four instructions. -/
abbrev frontRest : List Instr :=
  PublicChecked.saveRegs ++ (ctxHdr ++ (GenerateKey.gkHdr ++ PublicChecked.setup))

/-- After the working space's and the context's addresses. -/
def KF1 (g : GData) (s : State) : Prop :=
  s.gpr .t0 = g.d.x.S ∧ s.gpr .t1 = g.C ∧ WP isa (.block frontRest) s (KU Base g)

/-- Before the scalar: p valid. -/
def KS4 (g : GData) (s : State) : Prop := KU X4 g s ∧ s.gpr .t6 = 0

/-- After the scalar. -/
def KQ4 (g : GData) (s : State) : Prop := Z4 g.d s ∧ XR g.d.x g.R s ∧ CX g.d.x g.C g.bits g.G s

/-- After x's range. -/
def KRB (g : GData) (s : State) : Prop := RB g.d s ∧ XR g.d.x g.R s ∧ CX g.d.x g.C g.bits g.G s

/-- After the branches: what the mask needs. -/
def KQ5 (g : GData) (s : State) : Prop :=
  s.gpr .s6 = g.d.x.S ∧ Scr s g.d.x.S g.d.x.Z ∧ 256 ≤ g.d.x.Z ∧ 64 ≤ g.d.x.k ∧ g.d.x.k ≤ 1024 ∧
    (∃ n < 4, s.gpr .a0 = BitVec.ofNat 64 n) ∧
    word s.mem g.d.x.S 8 = off g.d.x.X 0 ∧ word s.mem g.d.x.S 16 = BitVec.ofNat 64 g.d.x.k ∧ XR g.d.x g.R s

/-- Before the mask's loop. -/
def KM (g : GData) (s : State) : Prop :=
  s.gpr .s6 = g.d.x.S ∧ s.gpr .a1 = off g.d.x.X 0 ∧ s.gpr .t5 = BitVec.ofNat 64 g.d.x.k ∧
    (∃ c : Bool, s.gpr .s4 = BitVec.ofNat 64 0 - BitVec.ofNat 64 (if c then 1 else 0)) ∧ 64 ≤ g.d.x.k ∧
    g.d.x.k ≤ 1024 ∧ XR g.d.x g.R s

/-- After the branch. -/
def KCF (g : GData) (s : State) : Prop := CF g.d.x s

/-- Before the status. -/
def KG6 (g : GData) (s : State) : Prop := CF g.d.x s ∧ WP isa (.block Derive.status) s (KQ5 g)

/-- Before the output. -/
def KG5 (g : GData) (s : State) : Prop := R8 g.d.x s ∧ WP isa PublicChecked.output s (KG6 g)

/-- Before `out`'s load. -/
def KG4 (g : GData) (s : State) : Prop := RW g.d.x s ∧ WP isa (.block [.load .d .s10 .s6 0]) s (KG5 g)

/-- After the comb. -/
def KG3 (g : GData) (s : State) : Prop := RW g.d.x s ∧ WP isa zMask s (KG4 g)

/-- After the comb's first block. -/
def KG2 (g : GData) (s : State) : Prop :=
  RW g.d.x s ∧ s.gpr .s10 = g.C ∧ s.gpr .s8 = g.d.x.X ∧
    s.gpr .s7 = BitVec.ofNat 64 (Spec.Rsa.FixedBaseComb.rows g.bits) ∧ s.gpr .t2 = BitVec.ofNat 64 1 ∧
    WP isa combRest s (KG3 g)

/-! ## Pins -/

theorem pins_KU {Φ : XD → State → Prop} {rs : List Reg} (h : Pins Φ rs) : Pins (KU Φ) rs :=
  fun g _ _ h₁ h₂ => h g.d.x _ _ h₁.1 h₂.1

theorem pins_KP0 : Pins KP0 ([] : List Reg) := fun _ _ _ _ _ _ hr => absurd hr List.not_mem_nil

theorem pins_KF1 : Pins KF1 [.t0, .t1] :=
  pins_of (fun g r => if r = .t0 then g.d.x.S else g.C) fun g s h r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    exacts [h.1, h.2.1]

theorem pins_KS4 : Pins KS4 (baseRegs ++ ([.a2, .a3, .a4, .a5, .a6, .t1] : List Reg)) := by
  intro g s₁ s₂ h₁ h₂ r hr
  rcases List.mem_append.mp hr with hr | hr
  · exact pins_base (Φ := X4) (fun _ _ h => h.1) g.d.x s₁ s₂ h₁.1.1 h₂.1.1 r hr
  · refine pins_of (Φ := KS4) (fun g r => if r = .t1 then g.R else Derive.arVal g.d.x r) (fun g s h r hr => ?_)
      g s₁ s₂ h₁ h₂ r hr
    have ha := h.1.2.1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [ha.a2, ha.a3, ha.a4, ha.a5, ha.a6, h.1.2.2.1]

theorem pins_KQ4 : Pins KQ4 (baseRegs ++ ([.a2, .a3, .a4, .a5, .a6] : List Reg)) :=
  fun g s₁ s₂ h₁ h₂ => Derive.pins_Z4 g.d s₁ s₂ h₁.1 h₂.1

theorem pins_KRB : Pins KRB baseRegs :=
  fun g s₁ s₂ h₁ h₂ => pins_base (Φ := X4) (fun _ _ h => h.1) g.d.x s₁ s₂ h₁.1.1 h₂.1.1

theorem pins_KRB9 : Pins (fun g s => KRB g s ∧ s.gpr .s9 = 0) baseRegs :=
  fun g s₁ s₂ h₁ h₂ => pins_KRB g s₁ s₂ h₁.1 h₂.1

/-- The registers `KG2` fixes, as functions of the data. -/
def g2Val (g : GData) (r : Reg) : BitVec 64 :=
  if r = .s10 then g.C else if r = .s8 then g.d.x.X else
    if r = .s7 then BitVec.ofNat 64 (Spec.Rsa.FixedBaseComb.rows g.bits) else
      if r = .t2 then BitVec.ofNat 64 1 else rwVal g.d.x r

theorem pins_KG2 : Pins KG2 [.s10, .s8, .s7, .t2, .s6, .a7, .s5, .t0, .s11] := pins_of g2Val fun g s h r hr => by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | hr
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2.1
  · exact h.2.2.2.2.1
  · have e : g2Val g r = rwVal g.d.x r := by
      unfold g2Val; rcases hr with rfl | rfl | rfl | rfl | rfl <;> rfl
    rw [e]
    exact rw_vals h.1 r (by simpa using hr)

theorem pins_KG3 : Pins KG3 [.s6, .a7, .s5, .t0, .s11] := pins_of (fun g => rwVal g.d.x) fun _ _ h => rw_vals h.1

theorem pins_KG4 : Pins KG4 [.s6, .a7, .s5, .t0, .s11] := pins_of (fun g => rwVal g.d.x) fun _ _ h => rw_vals h.1

theorem pins_KG5 : Pins KG5 [.s10, .s6, .a7, .s5, .t0, .s11] :=
  pins_of (fun g r => if r = .s10 then off g.d.x.O 0 else rwVal g.d.x r) fun g s h r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | hr
    · exact h.1.1
    · have hne : r ≠ .s10 := by rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide
      rw [ite_eq_right_of_eq_false _ _ (eq_false hne)]
      exact rw_vals h.1.2 r (by simpa using hr)

theorem pins_KG6 : Pins KG6 [.s6] := pins_of (fun g _ => g.d.x.S) fun g s h r hr => by
  rw [List.mem_singleton] at hr; subst hr; exact h.1

theorem pins_KQ5 : Pins KQ5 [.s6] := pins_of (fun g _ => g.d.x.S) fun g s h r hr => by
  rw [List.mem_singleton] at hr; subst hr; exact h.1

theorem pins_KM : Pins KM [.s6, .a1, .t5] :=
  pins_of (fun g r => if r = .s6 then g.d.x.S else if r = .a1 then off g.d.x.X 0 else BitVec.ofNat 64 g.d.x.k)
    fun g s h r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      exacts [h.1, h.2.1, h.2.2.1]

theorem pins_KCF : Pins KCF [.s6] := fun g s₁ s₂ h₁ h₂ => pins_CF g.d.x s₁ s₂ h₁ h₂

theorem pins_KTI : Pins (fun g s => KU X4 g s ∧ s.gpr .t6 ≠ 0) baseRegs :=
  fun g s₁ s₂ h₁ h₂ => pins_base (Φ := X4) (fun _ _ h => h.1) g.d.x s₁ s₂ h₁.1.1 h₂.1.1

/-! ## The steps, by correctness -/

/-- The working space's and the context's addresses. -/
theorem front4_ok {s : State} (h : cgContract.pre s) :
    WP isa (.block ([.addSp .t0 8, .load .d .t0 .t0 0, .addSp .t1 24, .load .d .t1 .t1 0] : List Instr)) s
      fun t => t.gpr .t0 = stackArg s 1 ∧ t.gpr .t1 = stackArg s 3 := by
  obtain ⟨hrd, hwr, dXY, dXD, dXR, dXS, dXC, dXA, dYD, dYR, dYS, dYC, dYA, dDS, dRS, dSC, dSA, nwX, nwY, nwD,
    nwR, nwS, nwC, ⟨hk, hk'⟩, hL, hxl, hyl, hrl, hsl, hdv, hctx, alS, alC, alsp⟩ := h
  have hA : ∀ k < 5, InRegions (s.rd ++ s.wr) (stackArgAddr s k) 8 := fun k hk => by
    refine ⟨cgStack s, List.mem_append_left _ (by rw [hrd]; simp), ?_⟩
    show (⟨s.sp + BitVec.ofNat 64 (8 * 0), 40⟩ : Region).Contains (s.sp + BitVec.ofNat 64 (8 * k)) 8
    simp only [Nat.mul_zero, add_ofNat_zero]
    exact Offset.contains_base _ (by omega_arith) (by omega_arith)
  rw [show ([.addSp .t0 8, .load .d .t0 .t0 0, .addSp .t1 24, .load .d .t1 .t1 0] : List Instr) =
    ([.addSp .t0 8, .load .d .t0 .t0 0] : List Instr) ++ ([.addSp .t1 24, .load .d .t1 .t1 0] : List Instr) from rfl]
  refine WP.block_append (WP.mono (loadSk_ok s .t0 1 8 rfl (by decide) (hA 1 (by decide)) alsp)
    fun s₀ ⟨⟨a0', m0, p0⟩, k0⟩ => ?_)
  refine WP.mono (loadSk_ok s₀ .t1 3 24 rfl (by decide)
    (by rw [k0.2.1, k0.2.2, stackArgAddr, p0]; exact hA 3 (by decide)) (by rw [p0]; exact alsp))
    fun s₁ ⟨⟨a1', _, _⟩, k1⟩ => ⟨(k1.gpr (by decide)).trans a0', a1'.trans (by simp only [stackArg, stackArgAddr, p0, m0])⟩

theorem GL1 {g : GData} {s : State} (h : KP0 g s) :
    WP isa (.block ([.addSp .t0 8, .load .d .t0 .t0 0, .addSp .t1 24, .load .d .t1 .t1 0] : List Instr)) s (KF1 g) := by
  obtain ⟨hpre, rfl⟩ := h
  have hf := WP.rdwr (cgFront_ok hpre)
  unfold Generate.front at hf
  simp only [List.append_assoc] at hf
  rw [WP.block_append_iff] at hf
  refine WP.mono (WP.and (front4_ok hpre) hf) fun t ⟨⟨a0, a1⟩, w⟩ => ⟨a0, a1, ?_⟩
  refine WP.mono w fun u ⟨⟨hb, ha, h1, _, hch, _, o⟩, r, w', _⟩ => ?_
  have hZ := hb.ctx.hZ
  unfold slot hdrBytes at hZ
  have hx := cgXR hpre r w'
  have hn : 0 + 256 ≤ (cgx s).Z := by omega_arith
  have hi : KPI (cgOf s) s := rfl
  exact ⟨hb, ha, h1, hx, KPI.keep (s := s) (t := u) hi hb.ctx hx o hn,
    cx_of_pre hpre r (o.mono (Nat.le_refl _) (by change 256 ≤ (stackArg s 2).toNat * 8 at hn; omega_arith)) hch, rfl⟩

theorem TSc {g : GData} {s : State} (h : KS4 g s) : WP isa scalar s (KQ4 g) := by
  obtain ⟨⟨h4, ha, h1, hx, hpi, hcx, hYD⟩, hz⟩ := h
  refine WP.mono (WP.rdwr (scalarC_ok h4 hz ha hx h1 hcx.b1 hcx.bk hcx.hbw hcx.hyw))
    fun t ⟨⟨t4, t0, ta, tx, tb, to⟩, r, w, _⟩ => ⟨⟨⟨t4, ta, ?_⟩, t0⟩, tx, hcx.ofX h4.1.ctx hx r w to hYD⟩
  have hc := h4.1.ctx
  have hL := hc.hL
  have eb : bnd t.mem g.d.x.D g.d.x.k g.d.x.L g.d.x.p = bnd s.mem g.d.x.D g.d.x.k g.d.x.L g.d.x.p := by
    unfold bnd
    by_cases hq : g.d.x.L = 3 * g.d.x.k
    · rw [ite_eq_left hq, ite_eq_left hq, Pub.bytes_apart (Z := g.d.x.k) to (by omega_arith) fun i hi => by
        have h' := hx.sepDX (2 * g.d.x.k + i) (by omega_arith); rw [← Derive.off_off] at h'; exact h']
    · rw [ite_eq_right hq, ite_eq_right hq]
  show inRange g.d.x t.mem = g.d.v
  unfold inRange
  rw [hx.xl, tb, eb]
  exact hpi

theorem TX {g : GData} {s : State} (h : KQ4 g s) : WP isa Derive.xRange s (KRB g) := by
  obtain ⟨⟨⟨h4, ha, hi⟩, hz⟩, hx, hcx⟩ := h
  have hv := h4.2.2.mp hz
  refine WP.mono (WP.rdwr (Derive.xRange_ok h4 hv ha)) fun t ⟨⟨t4, t0, t9, am⟩, r, w, _⟩ =>
    ⟨⟨t4, t0, ?_⟩, hx.keep r w, hcx.keep h4.1.ctx r w am⟩
  rw [t9]
  have hi' : inRange g.d.x s.mem = g.d.v := hi
  unfold inRange at hi'
  rw [hi']
  cases g.d.v <;> decide

/-- `KQ5` from a run that changed only the arrays and `out`. -/
theorem q5_of {g : GData} {s t : State} (hc : Ctx g.d.x s) (hx : XR g.d.x g.R s) (hrd : t.rd = s.rd)
    (hwr : t.wr = s.wr) (h6 : t.gpr .s6 = g.d.x.S) (ha : ∃ n < 4, t.gpr .a0 = BitVec.ofNat 64 n)
    (hm : ∃ m, Arr g.d.x s.mem m ∧ Outside g.d.x.O 0 g.d.x.k m t.mem) : KQ5 g t := by
  obtain ⟨m, am, om⟩ := hm
  have hn := hc.scr.nowrap
  have hZ := hc.hZ
  unfold slot hdrBytes at hZ
  have hw : ∀ d, d + 8 ≤ 256 → word t.mem g.d.x.S d = word s.mem g.d.x.S d := fun d hd => by
    refine (Pub.Outside.word_apart om hx.sepSO (by omega_arith) (by omega_arith) hn).trans ?_
    show Mont.word m _ _ = _
    exact Outside.word am (Or.inl hd) (by omega_arith)
  exact ⟨h6, hc.scr.congr hwr, by omega_arith, hc.k64, hc.k1024, ha, by rw [hw 8 (by decide)]; exact hc.hX,
    by rw [hw 16 (by decide), hc.hXL, hx.xl], hx.keep hrd hwr⟩

theorem TBd {g : GData} {s : State} (h : KRB g s ∧ s.gpr .s9 = 0) : WP isa Derive.dpBad s (KQ5 g) :=
  WP.mono (WP.rdwr (Derive.bad_ok h.1.1.1.1 h.2)) fun _ ⟨⟨⟨_, ta⟩, t6, ot⟩, r, w, _⟩ =>
    q5_of h.1.1.1.1.ctx h.1.2.1 r w t6 ⟨2, by decide, ta⟩ ⟨s.mem, Outside.refl _ _ _ _, ot⟩

/-- In range: the comb's first block, then what is left of the branch. -/
theorem TG1 {g : GData} {s : State} (h : KRB g s) : WP isa (.block headBlock) s (KG2 g) := by
  obtain ⟨⟨h4, hz, -⟩, hx, hcx⟩ := h
  obtain ⟨hb, hp, h0⟩ := h4
  have hc := hb.ctx
  have hv := h0.mp hz
  have hf := VG.Proof.Bignum.valid_facts hv hc.k64
  have hk := hc.k64; have hk' := hc.k1024
  have hZ := hc.hZ
  have hn := hc.scr.nowrap
  have hpk : g.d.x.p < 256 ^ g.d.x.k := by
    have := VG.Proof.Bignum.os2ip_lt (g.d.x.db.take g.d.x.k)
    rwa [take_len hc.hL.1 hc] at this
  have hP : 0 < g.d.x.p := by omega_arith
  have hwd : g.d.x.w = (g.d.x.k + 7) / 8 := rfl
  have hxl : g.d.x.xl = g.d.x.k := hx.xl
  have hlen : (Spec.Rsa.bytesAt s.mem g.d.x.X g.d.x.k).length = g.d.x.k := VG.Proof.Bignum.bytesAt_length _ _ _
  have ci : CombIn s g.d.x.S g.C g.d.x.X g.d.x.Z g.d.x.w (Spec.Rsa.bytesAt s.mem g.d.x.X g.d.x.k) g.d.x.p g.G
      g.bits := by
    refine ⟨hc.scr, by omega_arith, by omega_arith, hZ, hb.a7, hb.s5, hb.t0, hb.s6, hc.hX.trans (BitVec.add_zero _),
      by rw [hlen]; exact hb.s11,
      hcx.hC, hcx.hRw, hcx.ctx, hcx.ents, hcx.r2, hp, fun n hn => hc.rdX n (by rw [hlen] at hn; omega_arith),
      fun n hn => hc.sepX n (by rw [hlen] at hn; omega_arith), fun n hn => by simp [Spec.Rsa.bytesAt, off],
      by rw [hlen]; omega_arith,
      ⟨hf.1, hf.2.1, (Rsa.FixedBaseComb.rows_small (show g.bits ≤ 8192 by have := hcx.bk; omega_arith)).1⟩,
      by have := hcx.b1; omega_arith⟩
  have hZ8 : 64 ≤ g.d.x.Z := by unfold slot hdrBytes at hZ; omega_arith
  refine WP.mono (head_ok hc.scr hZ8 hb.s6 ci.hX hcx.hC hcx.hRw) fun s₁ ⟨⟨a10, a8, a7, a2, m1⟩, k1⟩ => ?_
  have rw1 : RW g.d.x s₁ := ⟨(k1.gpr (by decide)).trans hb.s6, (k1.gpr (by decide)).trans hb.a7,
    (k1.gpr (by decide)).trans hb.s5, (k1.gpr (by decide)).trans hb.t0, (k1.gpr (by decide)).trans hb.s11⟩
  refine ⟨rw1, a10, a8, a7, a2, ?_⟩
  refine WP.mono (WP.rdwr (combRest_ok ci a10 a8 a7 a2 m1 k1)) fun s₂ ⟨⟨⟨z1, p1, o1⟩, k2⟩, r2, w2, _⟩ => ?_
  have ar1 : Arr g.d.x s.mem s₂.mem := arr_of o1 (by unfold slot hdrBytes; omega_arith) (by
    have := Win.slot24 g.d.x.w; unfold slot hdrBytes at hZ this ⊢; omega_arith)
  have hc1 := hc.keep k2.2.1 k2.2.2 ar1
  have rw2 : RW g.d.x s₂ := ⟨(k2.gpr (by decide)).trans hb.s6, (k2.gpr (by decide)).trans hb.a7,
    (k2.gpr (by decide)).trans hb.s5, (k2.gpr (by decide)).trans hb.t0, (k2.gpr (by decide)).trans hb.s11⟩
  have hzP : wordsVal s₂.mem g.d.x.S (slot g.d.x.w 4) g.d.x.w < g.d.x.p := by
    rw [show wordsVal s₂.mem g.d.x.S (slot g.d.x.w 4) g.d.x.w = _ from z1, VG.Proof.Bignum.powMod_eq]
    exact Nat.mod_lt _ hP
  refine ⟨rw2, WP.mono (WP.rdwr (exOut_split hc1 rw2 p1 hf.1 hzP hpk)) fun s₇ ⟨⟨r7, h7⟩, rr7, ww7, _⟩ =>
    ⟨r7, WP.mono (WP.rdwr h7) fun s₈ ⟨⟨r8, h8⟩, rr8, ww8, _⟩ =>
      ⟨r8, WP.mono (WP.rdwr h8) fun t ⟨op, rt, wt, _⟩ => ⟨op.s6, ?_⟩⟩⟩⟩
  obtain ⟨m, am, om⟩ := op.mem
  refine WP.mono (WP.keep [.a0, .t2] (Q := fun u => u.gpr .a0 = BitVec.ofNat 64 3 - (t.gpr .a0 <<< 1) ∧
    u.mem = t.mem) (by unfold Derive.status; brun [Proof.Dsa.RISCV64.exec_li_lit (show 3 < 2048 by decide)]) (by rfl) (by rfl))
    fun u ⟨⟨ua, um⟩, ku⟩ => q5_of hc hx ?_ ?_ ((ku.gpr (by decide)).trans op.s6) ?_
      ⟨m, ar1.trans am, by rw [um]; exact om⟩
  · rw [ku.2.1, rt, rr8, rr7, r2, k1.2.1]
  · rw [ku.2.2, wt, ww8, ww7, w2, k1.2.2]
  · rw [ua, op.a0, status_bv]
    exact ⟨_, by split <;> decide, rfl⟩

theorem TM {g : GData} {s : State} (h : KQ5 g s) : WP isa (.block GenerateKey.maskPre) s (KM g) := by
  obtain ⟨h6, hs, hZ, k1, k2, ⟨n, hn, h0⟩, hX, hK, hx⟩ := h
  exact WP.mono (WP.rdwr (maskPre_ok hs hZ h6 h0 hn hX hK)) fun t ⟨⟨⟨t4, t1, t5, _⟩, kt⟩, r, w, _⟩ =>
    ⟨(kt.gpr (by decide)).trans h6, t1, t5, ⟨decide (n = 1), by rw [t4]; simp⟩, k1, k2, hx.keep r w⟩

theorem TL {g : GData} {s : State} (h : KM g s) : WP isa GenerateKey.maskLoop s (KCF g) := by
  obtain ⟨h6, h1, h5, ⟨c, h4⟩, k1, k2, hx⟩ := h
  exact WP.mono (masked_ok (c := c) (by omega_arith) (by omega_arith) hx.nwX hx.wX h1 h4 h5)
    fun _ ⟨_, kt⟩ => (kt.gpr (by decide)).trans h6

/-! ## Constant time -/

/-- x in range: the comb, then as `vg_ffdh_derive_public`. -/
theorem good_rel : RelCT isa (Two KRB) good (Two KQ5) := by
  unfold good comb exOut
  exact RelCT.seq
    (RelCT.seq (two_post (two_taint _ pins_KRB (by taint_decide)) fun _ _ h => TG1 h)
      (two_post (two_taint _ pins_KG2 (by taint_decide)) fun _ _ h => h.2.2.2.2.2))
    (RelCT.seq
      (RelCT.seq (two_post (two_taint _ pins_KG3 (by taint_decide)) fun _ _ h => h.2)
        (RelCT.seq (two_post (two_taint _ pins_KG4 (by taint_decide)) fun _ _ h => h.2)
          (two_post (two_taint _ pins_KG5 (by taint_decide)) fun _ _ h => h.2)))
      (two_post (two_taint _ pins_KG6 (by taint_decide)) fun _ _ h => h.2))

/-- x's range and the branches. -/
theorem range_rel : RelCT isa (Two KQ4) (.seq Derive.xRange (.ite (.zero .s9) Derive.dpBad good)) (Two KQ5) := by
  refine RelCT.seq (R := Two KRB) (two_post (two_taint _ pins_KQ4 (by taint_decide)) fun _ _ h => TX h) ?_
  refine RelCT.ite (fun s₁ s₂ ⟨g, h₁, h₂, _⟩ => ?_)
    (RelCT.mono (two_post (Φ := fun g s => KRB g s ∧ s.gpr .s9 = 0) (two_taint _ pins_KRB9 (by taint_decide))
      (Ψ := KQ5) fun _ _ h => TBd h) (fun s₁ s₂ ⟨⟨g, h₁, h₂, hsp⟩, hc⟩ => ?_) fun _ _ h => h)
    (RelCT.mono good_rel (fun s₁ s₂ ⟨⟨g, h₁, h₂, hsp⟩, _⟩ => ⟨g, h₁, h₂, hsp⟩) fun _ _ h => h)
  · rw [Steps.eval_zero, Steps.eval_zero]
    congr 1
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, h₁.1.2.2, h₂.1.2.2]
  · rw [Steps.eval_zero] at hc
    have h9 : s₁.gpr .s9 = 0 := by simpa using hc
    exact ⟨g, ⟨h₁, h9⟩, ⟨h₂, h₂.1.2.2.mpr (h₁.1.2.2.mp h9)⟩, hsp⟩

/-- After p's check, for a valid p. -/
theorem body_rel : RelCT isa (Two KS4) body (Two KCF) := by
  unfold body GenerateKey.maskX
  exact RelCT.seq (two_post (two_taint _ pins_KS4 (by taint_decide)) fun _ _ h => TSc h)
    (RelCT.seq range_rel
      (RelCT.seq (two_post (two_taint _ pins_KQ5 (by taint_decide)) fun _ _ h => TM h)
        (two_post (two_taint _ pins_KM (by taint_decide)) fun _ _ h => TL h)))

theorem cg_rel : RelCT isa (Two KP0) Generate.code fun _ _ => True := by
  unfold Generate.code Generate.front
  simp only [List.append_assoc]
  refine RelCT.seq (R := Two (KU Base)) ?_ (RelCT.seq (R := Two (KU X4)) ?_
    (RelCT.seq (R := Two KCF) ?_ (two_taint _ pins_KCF (by taint_decide))))
  · exact RelCT.seq (R := Two (KU Base))
      (RelCT.block_append (RelCT.seq (two_post (two_taint _ pins_KP0 (by taint_decide)) fun _ _ h => GL1 h)
        (two_post (two_taint _ pins_KF1 (by taint_decide)) fun _ _ h => h.2.2)))
      (two_post (two_taint _ (pins_KU (pins_base fun _ _ h => h)) (by taint_decide)) fun _ _ h => GRa h)
  · unfold loadP Precompute.check
    exact RelCT.seq (two_post (two_taint _ (pins_KU (pins_base fun _ _ h => h)) (by taint_decide))
        fun _ _ h => WP.mono (WP.keep [.a0, .t6, .t3, .t4, .t5] (loadN_X h.1) (by rfl)) fun _ ⟨⟨h', a⟩, k⟩ =>
          h.keep (fun _ _ h => h.ctx) h' a k)
      (RelCT.seq (two_post (two_taint _ (pins_KU (pins_base (Φ := X2) fun _ _ h => h.1)) (by taint_decide))
          fun _ _ h => WP.mono (WP.keep [.a0, .t6, .t3, .t4, .t5] (check1_X h.1) (by rfl)) fun _ ⟨⟨h', m⟩, k⟩ =>
            h.keep (fun _ _ h => h.1.ctx) h' (by rw [m]; exact Outside.refl _ _ _ _) k)
        (two_post (two_taint _ (pins_KU pins_X3) (by taint_decide)) fun _ _ h =>
          WP.mono (WP.keep [.a0, .t6, .t3, .t4, .t5] (check2_X h.1) (by rfl)) fun _ ⟨⟨h', m⟩, k⟩ =>
            h.keep (fun _ _ h => h.1.ctx) h' (by rw [m]; exact Outside.refl _ _ _ _) k))
  · refine RelCT.ite (fun s₁ s₂ ⟨g, h₁, h₂, _⟩ => ?_)
      (RelCT.mono body_rel (fun s₁ s₂ ⟨⟨g, h₁, h₂, hsp⟩, hc⟩ => ?_) fun _ _ h => h)
      (RelCT.mono (two_post (Φ := fun g s => KU X4 g s ∧ s.gpr .t6 ≠ 0)
        (two_taint _ pins_KTI (by taint_decide)) (Ψ := KCF) fun _ _ h => TI ⟨h.1.1, h.2⟩)
        (fun s₁ s₂ ⟨⟨g, h₁, h₂, hsp⟩, hc⟩ => ?_) fun _ _ h => h)
    · rw [Steps.eval_zero, Steps.eval_zero]
      congr 1
      rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, h₁.1.2.2, h₂.1.2.2]
    · rw [Steps.eval_zero] at hc
      have h0 : s₁.gpr .t6 = 0 := by simpa using hc
      exact ⟨g, ⟨h₁, h0⟩, ⟨h₂, h₂.1.2.2.mpr (h₁.1.2.2.mp h0)⟩, hsp⟩
    · rw [Steps.eval_zero] at hc
      have h0 : s₁.gpr .t6 ≠ 0 := by simpa using hc
      exact ⟨g, ⟨h₁, h0⟩, ⟨h₂, fun e => h0 (h₁.1.2.2.mpr (h₂.1.2.2.mp e))⟩, hsp⟩

/-! ## The public data -/

/-- The range bit is whether the status is not 2. -/
theorem cutC_eq {s : State} (h : cgContract.pre s) :
    cutC (cgx s) (s.gpr .a7) (cgBits s) s.mem = decide (Spec.Ffdh.keyStatus (cgA s) (cgScalar s) ≠ 2) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ⟨hk, hk'⟩, hL, -, -, hrl, -, hdv,
    -⟩ := h
  have hLk : 2 * (s.gpr .a6).toNat ≤ (s.gpr .a5).toNat := by
    simp only [Spec.Ffdh.domainLenValid] at hL; omega_arith
  have hL' : (s.gpr .a5).toNat = 2 * (s.gpr .a6).toNat ∨ (s.gpr .a5).toNat = 3 * (s.gpr .a6).toNat := hL
  have hgb := ContextRows.genBits_facts hdv
  have hsc : Spec.Rsa.os2ip (cut (Spec.Rsa.bytesAt s.mem (s.gpr .a7) (cgx s).k)
      ((cgx s).k - (cgBits s + 7) / 8) (ScalarWidth.mask (cgBits s))) = cgScalar s := by
    rw [scalarC_value (k := (cgx s).k) (bits := cgBits s) (VG.Proof.Bignum.bytesAt_length _ _ _) hgb.1 hgb.2]
    show _ = Spec.Rsa.os2ip (Spec.Rsa.bytesAt s.mem (s.gpr .a7) (stackArg s 0).toNat) % 2 ^ cgBits s
    rw [hrl]
    rfl
  have hpD : Spec.Rsa.os2ip (Spec.Rsa.bytesAt s.mem (s.gpr .a4) (s.gpr .a6).toNat) = (cgx s).p := by
    rw [show (cgx s).p = (cgA s).p from rfl, Proof.Ffdh.domainOf_p _ _ hLk]
  have hst := Derive.keyStatus_dom (m := s.mem) (D := s.gpr .a4) (by omega_arith) hL' hdv (cgScalar s)
  change Spec.Ffdh.keyStatus (cgA s) (cgScalar s) = _ at hst
  rw [hpD] at hst
  unfold cutC
  rw [hsc, hst]
  show decide (0 < cgScalar s ∧ cgScalar s < bnd s.mem (s.gpr .a4) (s.gpr .a6).toNat (s.gpr .a5).toNat (cgx s).p) = _
  by_cases hr : 0 < cgScalar s ∧ cgScalar s < bnd s.mem (s.gpr .a4) (s.gpr .a6).toNat (s.gpr .a5).toNat (cgx s).p
  · simp only [hr, and_self, not_true_eq_false, ↓reduceIte, decide_true]
    split <;> decide
  · simp only [hr, not_false_eq_true, ↓reduceIte, decide_false]
    decide

theorem cgOf_eq {s t : State} (hs : cgContract.pre s) (ht : cgContract.pre t) (hp : cgContract.pub s t) :
    cgOf s = cgOf t := by
  obtain ⟨_, hb, h0, h1, h2, h3, h4, h5, h6, h7, a0, a1, a2, a3, a4⟩ := hp
  simp only [cgLeak] at hb
  obtain ⟨e1, e2⟩ := List.append_inj hb (by simp only [List.length_map, VG.Proof.Bignum.bytesAt_length, h5])
  have eb : Spec.Rsa.bytesAt s.mem (s.gpr .a4) (s.gpr .a5).toNat = Spec.Rsa.bytesAt t.mem (t.gpr .a4) (t.gpr .a5).toNat :=
    (List.map_inj_right (fun _ _ h => BitVec.eq_of_toNat_eq h)).mp e1
  have ex : cgx s = cgx t := by
    simp only [cgx]
    rw [eb]
    simp only [h0, h2, h4, h5, h6, a1, a2]
  have eA : cgA s = cgA t := by
    show Spec.Ffdh.domainOf (s.gpr .a6).toNat (Spec.Rsa.bytesAt s.mem (s.gpr .a4) (s.gpr .a5).toNat) = _
    rw [eb, h6]
  have ev : cutC (cgx s) (s.gpr .a7) (cgBits s) s.mem = cutC (cgx t) (t.gpr .a7) (cgBits t) t.mem := by
    rw [cutC_eq hs, cutC_eq ht, (List.cons.inj e2).1]
  have eB : cgBits s = cgBits t := congrArg Spec.Ffdh.generationScalarBits eA
  have eG : (cgA s).g = (cgA t).g := congrArg Spec.Ffdh.Parameters.g eA
  unfold cgOf
  rw [ev, ex, h7, a3, eB, eG]

theorem cg_ct : ConstantTime isa cgContract.pre cgContract.pub Generate.code :=
  RelCT.constantTime (cg_rel.mono (fun s _ ⟨hs, ht, hp⟩ =>
    ⟨cgOf s, ⟨hs, rfl⟩, ⟨ht, (cgOf_eq hs ht hp).symm⟩, hp.1⟩) fun _ _ h => h)

end VG.Proof.Ffdh.RISCV64.Cached

end

/-!
# `vg_ffdh_check_public` on RISC-V

`vg_ffdh_check_public(domain = a0, domain_len = a1, p_len = a2, y = a3,
y_len = a4, scratch = a5, scratch_len = a6)` (`cpContract`): `checkPublic`
saves the callee-saved registers, stores the domain, its length and y in the
header and sets up (`cpFront_ok`), loads and checks p (`loadP_P`), checks y's
range and, with q, its order (`checkY_ok`), and restores the registers
(`cp_correct`); then constant time (`cp_ct`) and the shared contract
(`cp_verified`).
-/

@[expose] public section

namespace VG.Proof.Ffdh.RISCV64.Domain

open VG VG.RISCV64 VG.RISCV64.RegUpd VG.Proof.Mont VG.Impl.Bignum VG.Impl.Bignum.RISCV64
  VG.Impl.Ffdh.RISCV64 VG.Impl.Ffdh.RISCV64.Domain
open VG.Proof.Bignum.RISCV64
open VG.Proof.Bignum (slot)

/-! ## The checks of y -/

/-- What `checkY` checks. -/
def cpCond (x : DD) : Prop := (1 < x.y ∧ x.y < x.p - 1) ∧ (x.L = 3 * x.k → x.y ^ x.q % x.p = 1)

instance (x : DD) : Decidable (cpCond x) := by unfold cpCond; infer_instance

/-- `a0 := 1`, for a condition that holds. -/
theorem pass_ok {x : DD} {s : State} (h : DBase x s) {c : Prop} [Decidable c] (hc : c) :
    WP isa (.block [.li .a0 1]) s fun t =>
      (DBase x t ∧ t.gpr .a0 = BitVec.ofNat 64 (if c then 1 else 0)) ∧ DArr x s.mem t.mem :=
  WP.mono (WP.keep [.a0] (Q := fun t => t.gpr .a0 = 1 ∧ t.mem = s.mem) (by brun [exec_li]; rfl) (by rfl) (by rfl))
    fun t ⟨⟨t0, tm⟩, kt⟩ => ⟨⟨h.same kt tm, by rw [t0, ite_eq_left hc]; rfl⟩, by rw [tm]; exact DArr.refl _ _⟩

/-- y's address, from the header's word 2. -/
theorem ldY_ok {x : DD} {s : State} (h : PV x s) (hY : word s.mem x.S 16 = x.Y) :
    WP isa (.block [.load .d .a6 .s6 16]) s fun t => PV x t ∧ t.gpr .a6 = x.Y ∧ t.mem = s.mem :=
  WP.mono (ldw_ok h.1.ctx h.1.s6 .a6 (d := 16) (by decide) (by decide)) fun t ⟨⟨a6, m⟩, k⟩ =>
    ⟨h.keep k (by rw [m]; exact DArr.refl _ _) (by rw [m]), by rw [a6, hY], m⟩

/-- `range` on y. -/
theorem range_y {x : DD} {s : State} (h : PV x s) (h6 : s.gpr .a6 = x.Y) :
    WP isa range s fun t => (RG x x.y t ∧ DArr x s.mem t.mem) ∧ Keep rangeRegs s t :=
  range_at h h6 h.1.ctx.rdY h.1.ctx.sepY h.1.ctx.bY

/-- After y's range: whether there is q, and the subgroup. -/
theorem cpTail_ok {x : DD} {s : State} (h : RG x x.y s) (hr : 1 < x.y ∧ x.y < x.p - 1) :
    WP isa (.seq (.block hasQ) (.ite (.zero .t3) subgroup (.block [.li .a0 1]))) s fun t =>
      (DBase x t ∧ t.gpr .a0 = BitVec.ofNat 64 (if cpCond x then 1 else 0)) ∧ DArr x s.mem t.mem := by
  refine WP.seq (WP.mono (hasQ_ok h.1.1) fun s₁ ⟨⟨a3, m1⟩, k1⟩ => ?_)
  have p1 : PV x s₁ := h.1.keep k1 (by rw [m1]; exact DArr.refl _ _) (by rw [m1])
  refine WP.ite _ (Steps.eval_zero _ _) (fun hb => ?_) (fun hb => ?_)
  · have hq : x.L = 3 * x.k := a3.mp (by simpa using hb)
    refine WP.mono (subgroup_ok (v := x.y) p1 (by rw [m1]; exact h.2.1) hq) fun t ⟨⟨ht, t0⟩, ar⟩ =>
      ⟨⟨ht, ?_⟩, by rw [m1] at ar; exact ar⟩
    rw [t0]
    have e : cpCond x ↔ x.y ^ x.q % x.p = 1 := by unfold cpCond; simp only [hr, hq, true_and, forall_const]
    simp only [e]
  · have hq : x.L ≠ 3 * x.k := fun e => by simp [a3.mpr e] at hb
    refine WP.mono (pass_ok p1.1 (c := cpCond x) ⟨hr, fun e => absurd e hq⟩) fun t ⟨ht, ar⟩ =>
      ⟨ht, by rw [m1] at ar; exact ar⟩

/-- `checkY`. -/
theorem checkY_ok {x : DD} {s : State} (h : PV x s) (hY : word s.mem x.S 16 = x.Y) :
    WP isa checkY s fun t =>
      (DBase x t ∧ t.gpr .a0 = BitVec.ofNat 64 (if cpCond x then 1 else 0)) ∧ DArr x s.mem t.mem := by
  unfold checkY
  refine WP.seq (WP.mono (ldY_ok h hY) fun s₁ ⟨p1, a6, m1⟩ => ?_)
  refine WP.seq (WP.mono (range_y p1 a6) fun s₂ ⟨⟨r2, a2⟩, _⟩ => ?_)
  rw [m1] at a2
  refine WP.ite _ (Steps.eval_zero _ _) (fun hb => ?_) (fun hb => ?_)
  · rw [beq_mask r2.2.2] at hb
    exact WP.mono (fail_ok r2.1.1 (c := cpCond x) fun hc => by simp [hc.1.1, hc.1.2] at hb) fun t ⟨ht, ar⟩ =>
      ⟨ht, a2.trans ar⟩
  · rw [beq_mask r2.2.2] at hb
    have hr : 1 < x.y ∧ x.y < x.p - 1 := by simpa using hb
    exact WP.mono (cpTail_ok r2 hr) fun t ⟨ht, ar⟩ => ⟨ht, a2.trans ar⟩

/-- After p's check. -/
theorem cpBranch_ok {x : DD} {s : State} (h : P4 x s) (hY : word s.mem x.S 16 = x.Y) :
    WP isa (.ite (.zero .t6) checkY (.block [.li .a0 0])) s fun t =>
      (DBase x t ∧ t.gpr .a0 = BitVec.ofNat 64
        (if Spec.Rsa.modulusValid x.p x.k = true ∧ cpCond x then 1 else 0)) ∧ DArr x s.mem t.mem := by
  obtain ⟨hb, hp, h0⟩ := h
  refine WP.ite _ (Steps.eval_zero _ _) (fun hz => ?_) (fun hz => ?_)
  · have hv := h0.mp (by simpa using hz)
    refine WP.mono (checkY_ok ⟨hb, hp, hv⟩ hY) fun t ⟨⟨ht, t0⟩, ar⟩ => ⟨⟨ht, ?_⟩, ar⟩
    rw [t0]; simp only [hv, true_and]
  · exact fail_ok hb fun hc => by simp [h0.mpr hc.1] at hz

/-! ## The function -/

abbrev cpDom (s : State) : Region := ⟨s.gpr .a0, (s.gpr .a1).toNat⟩
abbrev cpY (s : State) : Region := ⟨s.gpr .a3, (s.gpr .a4).toNat⟩
abbrev cpScr (s : State) : Region := ⟨s.gpr .a5, (s.gpr .a6).toNat * 8⟩

/-- `vg_ffdh_check_public`, on the registers. -/
def cpContract : Contract isa where
  pre s :=
    s.rd = [cpDom s, cpY s] ∧ s.wr = [cpScr s] ∧ (cpDom s).Disjoint (cpScr s) ∧ (cpY s).Disjoint (cpScr s) ∧
      (s.gpr .a0).toNat + (s.gpr .a1).toNat ≤ 2 ^ 64 ∧ (s.gpr .a3).toNat + (s.gpr .a4).toNat ≤ 2 ^ 64 ∧
      (s.gpr .a5).toNat + (s.gpr .a6).toNat * 8 ≤ 2 ^ 64 ∧ Spec.Ffdh.pLenValid (s.gpr .a2).toNat ∧
      Spec.Ffdh.domainLenValid (s.gpr .a2).toNat (s.gpr .a1).toNat ∧ (s.gpr .a4).toNat = (s.gpr .a2).toNat ∧
      Spec.Rsa.scratchWords (s.gpr .a2).toNat ≤ (s.gpr .a6).toNat ∧ (s.gpr .a5).toNat % 8 = 0
  post s t :=
    Spec.Ffdh.domainValid (s.gpr .a2).toNat (Spec.Rsa.bytesAt s.mem (s.gpr .a0) (s.gpr .a1).toNat) = true →
      ((t.gpr .a0).setWidth 32).toNat =
        if Spec.Ffdh.publicValid ⟨Spec.Ffdh.domainOf (s.gpr .a2).toNat
          (Spec.Rsa.bytesAt s.mem (s.gpr .a0) (s.gpr .a1).toNat),
          Spec.Rsa.os2ip (Spec.Rsa.bytesAt s.mem (s.gpr .a3) (s.gpr .a4).toNat)⟩ then 1 else 0
  pub s₁ s₂ :=
    s₁.sp = s₂.sp ∧ s₁.gpr .a0 = s₂.gpr .a0 ∧ s₁.gpr .a1 = s₂.gpr .a1 ∧ s₁.gpr .a2 = s₂.gpr .a2 ∧
      s₁.gpr .a3 = s₂.gpr .a3 ∧ s₁.gpr .a4 = s₂.gpr .a4 ∧ s₁.gpr .a5 = s₂.gpr .a5 ∧ s₁.gpr .a6 = s₂.gpr .a6 ∧
      (Spec.Rsa.bytesAt s₁.mem (s₁.gpr .a0) (s₁.gpr .a1).toNat).map (·.toNat) ++
          (Spec.Rsa.bytesAt s₁.mem (s₁.gpr .a3) (s₁.gpr .a4).toNat).map (·.toNat) =
        (Spec.Rsa.bytesAt s₂.mem (s₂.gpr .a0) (s₂.gpr .a1).toNat).map (·.toNat) ++
          (Spec.Rsa.bytesAt s₂.mem (s₂.gpr .a3) (s₂.gpr .a4).toNat).map (·.toNat)

/-- The public data of a run. -/
def cpData (s : State) : DD :=
  ⟨s.gpr .a0, (s.gpr .a1).toNat, (s.gpr .a2).toNat, s.gpr .a5, (s.gpr .a6).toNat * 8,
    Spec.Rsa.bytesAt s.mem (s.gpr .a0) (s.gpr .a1).toNat, s.gpr .a3,
    Spec.Rsa.bytesAt s.mem (s.gpr .a3) (s.gpr .a2).toNat⟩

/-- The registers the front writes. -/
def cpFrontRegs : List Reg := [.t2, .s6, .s7, .s8, .a1, .a7, .s5, .s10, .s11, .t0]

/-- The front: the registers saved, the domain, its length and y in the
header, `setup`. -/
theorem cpFront_ok {s : State} (h : cpContract.pre s) :
    WP isa (.block cpFront) s fun t => (P1 (cpData s) t ∧ word t.mem (s.gpr .a5) 16 = s.gpr .a3) ∧
      SavedAt (s.gpr .a5) t.mem s ∧
      Keep cpFrontRegs s t ∧ Outside (s.gpr .a5) 0 256 s.mem t.mem := by
  obtain ⟨hrd, hwr, dDS, dYS, nwD, nwY, nwS, ⟨hk, hk'⟩, hL, hyl, hsl, alS⟩ := h
  simp only [Spec.Rsa.scratchWords] at hsl
  have hLk : (s.gpr .a1).toNat = 2 * (s.gpr .a2).toNat ∨ (s.gpr .a1).toNat = 3 * (s.gpr .a2).toNat := hL
  have hs : Scr s (s.gpr .a5) ((s.gpr .a6).toNat * 8) := Scr.of_mem (by rw [hwr]; simp) nwS alS
  rw [show cpFront = ([.addi .t2 .a5 0] ++ Impl.Dsa.RISCV64.save .t2) ++ ([.store .d .a0 .s6 0] ++
      ([.store .d .a1 .s6 8] ++ ([.store .d .a3 .s6 16] ++ (args ++ PublicChecked.setup)))) by
    simp only [cpFront, List.append_assoc, List.cons_append, List.nil_append]]
  refine WP.block_append (WP.mono (pre_ok .a5 rfl hs (by omega_arith)) fun s₁ ⟨h61, sv1, k1, o1⟩ => ?_)
  refine WP.block_append (WP.mono (sth_ok (hs.congr k1.2.2) (by omega_arith) h61 .a0 (d := 0) (by decide)
    (by decide)) fun s₂ ⟨⟨w0, o2⟩, k2⟩ => ?_)
  refine WP.block_append (WP.mono (sth_ok (hs.congr (k1.trans k2).2.2) (by omega_arith)
    ((k2.gpr (by decide)).trans h61) .a1 (d := 8) (by decide) (by decide)) fun s₃ ⟨⟨w8, o3⟩, k3⟩ => ?_)
  refine WP.block_append (WP.mono (sth_ok (hs.congr ((k1.trans k2).trans k3).2.2) (by omega_arith)
    ((k3.gpr (by decide)).trans ((k2.gpr (by decide)).trans h61)) .a3 (d := 16) (by decide) (by decide))
    fun s₄ ⟨⟨w16, o4⟩, k4⟩ => ?_)
  have k14 := ((k1.trans k2).trans k3).trans k4
  refine WP.mono (tail_ok (k := (s.gpr .a2).toNat)
    ((k4.gpr (by decide)).trans ((k3.gpr (by decide)).trans ((k2.gpr (by decide)).trans h61)))
    (by rw [k14.gpr (by decide), ofNat_toNat']) hk') fun t ⟨⟨t7, t8, t11, t0, t5, ta7, t6, tm⟩, kt⟩ => ?_
  have hn := hs.nowrap
  have hZ : 256 + 128 * (s.gpr .a2).toNat ≤ (s.gpr .a6).toNat * 8 := by omega_arith
  have hO : Outside (s.gpr .a5) 0 256 s.mem t.mem := by
    rw [tm]
    exact ((o1.trans (o2.mono (Nat.le_refl _) (by omega_arith))).trans (o3.mono (by omega_arith) (by omega_arith))).trans
      (o4.mono (by omega_arith) (by omega_arith))
  have sepD := Pub.ne_of_disjoint dDS (Nat.le_of_lt (s.gpr .a1).isLt)
  have sepY := Pub.ne_of_disjoint dYS (Nat.le_of_lt (s.gpr .a4).isLt)
  have rdD : ∀ i < (s.gpr .a1).toNat, InRegions (t.rd ++ t.wr) (off (s.gpr .a0) i) 1 := by
    rw [(k14.trans kt).2.1, (k14.trans kt).2.2]
    exact rd_of_mem (by rw [hrd]; simp) (Nat.le_refl _) (BitVec.isLt _)
  have rdY : ∀ i < (s.gpr .a4).toNat, InRegions (t.rd ++ t.wr) (off (s.gpr .a3) i) 1 := by
    rw [(k14.trans kt).2.1, (k14.trans kt).2.2]
    exact rd_of_mem (by rw [hrd]; simp) (Nat.le_refl _) (BitVec.isLt _)
  have bD : Spec.Rsa.bytesAt t.mem (s.gpr .a0) (s.gpr .a1).toNat =
      Spec.Rsa.bytesAt s.mem (s.gpr .a0) (s.gpr .a1).toNat :=
    Pub.bytes_apart (o := 0) (n := 256) hO (by omega_arith) sepD
  have bY : Spec.Rsa.bytesAt t.mem (s.gpr .a3) (s.gpr .a4).toNat =
      Spec.Rsa.bytesAt s.mem (s.gpr .a3) (s.gpr .a4).toNat :=
    Pub.bytes_apart (o := 0) (n := 256) hO (by omega_arith) sepY
  rw [hyl] at rdY sepY bY
  have hw0 : word t.mem (s.gpr .a5) 0 = s.gpr .a0 := by
    rw [tm, Outside.word o4 (by omega_arith) (by omega_arith), Outside.word o3 (by omega_arith) (by omega_arith), w0,
      k1.gpr (by decide)]
  have hw8 : word t.mem (s.gpr .a5) 8 = BitVec.ofNat 64 (s.gpr .a1).toNat := by
    rw [tm, Outside.word o4 (by omega_arith) (by omega_arith), w8, k2.gpr (by decide), k1.gpr (by decide),
      ofNat_toNat']
  have hw16 : word t.mem (s.gpr .a5) 16 = s.gpr .a3 := by
    rw [tm, w16, k3.gpr (by decide), k2.gpr (by decide), k1.gpr (by decide)]
  refine ⟨⟨⟨⟨⟨hs.congr (k14.trans kt).2.2, hk, hk', hLk, ?_, rdD, sepD, bD, rdY, sepY, bY, hw0, hw8⟩,
      t6, ta7, by rw [t5, Nat.mul_add]; rfl, t0, t11⟩,
    by rw [t7, k14.gpr (by decide)]; exact (BitVec.add_zero _).symm, t8⟩, hw16⟩, ?_,
    (k14.trans kt).mono (by decide), hO⟩
  · show slot (((s.gpr .a2).toNat + 7) / 8) 24 ≤ (s.gpr .a6).toNat * 8
    unfold slot hdrBytes; omega_arith
  · rw [tm]; exact ((sv1.mono o2 (by decide)).mono o3 (by decide)).mono o4 (by decide)

/-- A word of the header is kept by changes to the arrays. -/
theorem DArr.hdr {x : DD} {s : State} (hc : DCtx x s) {m : Mem} (h : DArr x s.mem m) {d : Nat} (hd : d + 8 ≤ 256) :
    word m x.S d = word s.mem x.S d := by
  have hn := hc.scr.nowrap
  have hZ := hc.hZ
  have h24 : 256 ≤ slot x.w 24 := by unfold slot hdrBytes; omega_arith
  exact Outside.word h (Or.inl hd) (by omega_arith)

/-- `publicValid`, as `checkPublic` computes it, for a valid domain. -/
theorem pv_iff (x : DD) (hlen : x.db.length = x.L) (hL : x.L = 2 * x.k ∨ x.L = 3 * x.k) (hk : 64 ≤ x.k) :
    Spec.Ffdh.publicValid ⟨Spec.Ffdh.domainOf x.k x.db, x.y⟩ = true ↔ cpCond x := by
  rw [Proof.Ffdh.publicValid_eq]
  unfold cpCond
  simp only [Spec.Ffdh.domainOf, hlen]
  rcases hL with e | e
  · rw [ite_eq_right (show ¬x.L = 3 * x.k by omega)]
    simp only [reduceCtorEq, false_imp_iff, imp_true_iff, and_true, show ¬x.L = 3 * x.k by omega]
  · rw [ite_eq_left e]
    simp only [Option.some.injEq, forall_eq', e, true_imp_iff]

theorem cp_correct (s : State) (h : cpContract.pre s) :
    ∃ tr t, Exec isa checkPublic s tr t ∧ abiPreserved s t ∧ cpContract.post s t := by
  show WP isa checkPublic s fun t => abiPreserved s t ∧ cpContract.post s t
  refine abi_of (by lit_decide) ?_
  have hpre := h
  obtain ⟨hrd, hwr, dDS, dYS, nwD, nwY, nwS, ⟨hk, hk'⟩, hL, hyl, hsl, alS⟩ := h
  unfold checkPublic
  refine WP.seq (WP.mono (cpFront_ok hpre) fun s₃ ⟨⟨h1, hY⟩, hsv, _, _⟩ => ?_)
  refine WP.seq (WP.mono (loadP_P h1) fun s₄ ⟨h4, a4⟩ => ?_)
  have hY4 : word s₄.mem (cpData s).S 16 = (cpData s).Y := by rw [a4.hdr h1.1.ctx (by decide)]; exact hY
  refine WP.seq (WP.mono (cpBranch_ok h4 hY4) fun t₅ ⟨⟨b5, t0⟩, a5⟩ => ?_)
  have hc := b5.ctx
  have hZ := hc.hZ
  have h24 : 256 ≤ slot (cpData s).w 24 := by unfold slot hdrBytes; omega_arith
  refine WP.mono (restoreS_ok hc.scr (by omega_arith) b5.s6 ((hsv.mono a4 (Or.inr (by decide))).mono a5 (Or.inr (by decide))))
    fun u ⟨urs, u0, _⟩ => ⟨urs, fun hdv => ?_⟩
  · show ((u.gpr .a0).setWidth 32).toNat = _
    have hmod := Proof.Ffdh.domainValid_mod hdv
    have hv : Spec.Rsa.modulusValid (cpData s).p (cpData s).k = true := hmod
    rw [u0, t0, ret_bv32, hyl]
    refine ite_congr (propext ?_) (fun _ => rfl) (fun _ => rfl)
    have e := pv_iff (cpData s) (VG.Proof.Bignum.bytesAt_length _ _ _) hL hk
    simp only [hv, true_and]
    exact e.symm

/-! ## Constant time -/

open VG.Proof.Bignum.RISCV64.Pre (Two Pins two_post two_taint)

/-- On entry. -/
def CP0 (x : DD) (s : State) : Prop := cpContract.pre s ∧ cpData s = x

theorem pins_CP0 : Pins CP0 [.a0, .a1, .a2, .a3, .a4, .a5, .a6] := by
  rintro x s₁ s₂ ⟨p₁, h₁⟩ ⟨p₂, h₂⟩ r hr
  subst h₁
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  have e := congrArg DD.D h₂; have e1 := congrArg DD.L h₂; have e2 := congrArg DD.k h₂
  have e3 := congrArg DD.S h₂; have e4 := congrArg DD.Z h₂; have e5 := congrArg DD.Y h₂
  simp only [cpData] at e e1 e2 e3 e4 e5
  have y₁ := p₁.2.2.2.2.2.2.2.2.2.1
  have y₂ := p₂.2.2.2.2.2.2.2.2.2.1
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact e.symm
  · exact BitVec.eq_of_toNat_eq e1.symm
  · exact BitVec.eq_of_toNat_eq e2.symm
  · exact e5.symm
  · exact BitVec.eq_of_toNat_eq (by omega)
  · exact e3.symm
  · exact BitVec.eq_of_toNat_eq (by omega)

/-- The predicates at the cuts, with y's address in the header. -/
def Y1 (x : DD) (s : State) : Prop := P1 x s ∧ word s.mem x.S 16 = x.Y
def Y2 (x : DD) (s : State) : Prop := P2 x s ∧ word s.mem x.S 16 = x.Y
def Y3 (x : DD) (s : State) : Prop := P3 x s ∧ word s.mem x.S 16 = x.Y
def Y4 (x : DD) (s : State) : Prop := P4 x s ∧ word s.mem x.S 16 = x.Y
def YA (x : DD) (s : State) : Prop := PV x s ∧ s.gpr .a6 = x.Y
def YH (x : DD) (s : State) : Prop :=
  PV x s ∧ wordsVal s.mem x.S (slot x.w 4) x.w = x.y ∧ (s.gpr .t3 = 0 ↔ x.L = 3 * x.k)

theorem cpLoadP_rel : RelCT isa (Two Y1) loadP (Two Y4) := by
  unfold loadP Precompute.check
  exact RelCT.seq (two_post (Ψ := Y2) (loadN_rel (pins_and pins_P1)) fun x s h =>
      WP.mono (loadN_P h.1) fun _ g => ⟨g.1, by rw [g.2.1.hdr h.1.1.ctx (by decide)]; exact h.2⟩)
    (RelCT.seq (two_post (Ψ := Y3) (check1_rel (pins_and pins_P2)) fun x s h =>
        WP.mono (check1_P h.1) fun _ g => ⟨g.1, by rw [g.2]; exact h.2⟩)
      (two_post (Ψ := Y4) (check2_rel (pins_and pins_P3)) fun x s h =>
        WP.mono (check2_P h.1) fun _ g => ⟨g.1, by rw [g.2]; exact h.2⟩))

/-- After y's range. -/
theorem cpTail_rel :
    RelCT isa (Two fun x s => RG x x.y s ∧ (1 < x.y ∧ x.y < x.p - 1))
      (.seq (.block hasQ) (.ite (.zero .t3) subgroup (.block [.li .a0 1]))) (Two CF) := by
  refine RelCT.seq (two_post (Ψ := YH) (hasQ_rel (pins_base id fun (_ : DD) _ (h : RG _ _ _ ∧ _) => h.1.1.1))
      fun x s h => WP.mono (hasQ_ok h.1.1.1) fun t ⟨⟨a3, m⟩, k⟩ =>
        ⟨h.1.1.keep k (by rw [m]; exact DArr.refl _ _) (by rw [m]), by rw [m]; exact h.1.2.1, a3⟩)
    (two_ite (fun x : DD => decide (x.L = 3 * x.k)) (fun _ _ h => by
        rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]; exact h.2.2)
      (subgroup_rel (fun x => x.y) fun _ _ h => ⟨h.1.1, h.1.2.1, by simpa using h.2⟩)
      (two_post (two_taint _ pins_nil (by taint_decide)) fun x s h =>
        WP.mono (WP.keep [.a0] (Q := fun _ => True) (by brun [exec_li]; exact ⟨_, rfl⟩) (by rfl) (by rfl))
          fun _ ⟨_, k⟩ => (k.gpr (by decide)).trans h.1.1.1.s6))

theorem checkY_rel : RelCT isa (Two fun x s => PV x s ∧ word s.mem x.S 16 = x.Y) checkY (Two CF) := by
  unfold checkY
  have pA : Pins YA (.a6 :: dbaseRegs) :=
    pins_cons (pins_one .a6 (fun x => x.Y) fun _ _ h => h.2) (pins_base id fun _ _ h => h.1.1)
  refine RelCT.seq (two_post (Ψ := YA) (two_taint _ (pins_base id fun (_ : DD) _ (h : PV _ _ ∧ _) => h.1.1)
      (by taint_decide)) fun x s h => WP.mono (ldY_ok h.1 h.2) fun _ g => ⟨g.1, g.2.1⟩)
    (RelCT.seq (two_post (Ψ := fun x => RG x x.y) (range_rel pA) fun x s h =>
        WP.mono (range_y h.1 h.2) fun _ g => g.1.1)
      (two_ite (fun x : DD => !decide (1 < x.y ∧ x.y < x.p - 1)) (fun _ _ h => beq_mask h.2.2)
        (fail_CF fun _ _ h => h.1.1.1)
        (cpTail_rel.mono (fun _ _ ⟨x, ⟨h₁, c⟩, ⟨h₂, _⟩, sp⟩ => by
          have hr : 1 < x.y ∧ x.y < x.p - 1 := by simpa using c
          exact ⟨x, ⟨h₁, hr⟩, ⟨h₂, hr⟩, sp⟩) fun _ _ h => h)))

theorem cp_rel : RelCT isa (Two CP0) checkPublic fun _ _ => True := by
  unfold checkPublic
  refine RelCT.seq (two_post (Ψ := Y1) (two_taint _ pins_CP0 (by taint_decide)) fun x s h =>
      WP.mono (cpFront_ok h.1) fun _ g => h.2 ▸ g.1)
    (RelCT.seq cpLoadP_rel (RelCT.seq ?_ (restore_rel pins_CF)))
  refine two_ite (fun x : DD => Spec.Rsa.modulusValid x.p x.k) (fun _ _ h => ?_)
    (checkY_rel.mono (fun _ _ ⟨x, ⟨h₁, c⟩, ⟨h₂, _⟩, sp⟩ =>
      ⟨x, ⟨⟨h₁.1.1, h₁.1.2.1, c⟩, h₁.2⟩, ⟨⟨h₂.1.1, h₂.1.2.1, c⟩, h₂.2⟩, sp⟩) fun _ _ h => h)
    (fail_CF fun _ _ h => h.1.1.1)
  exact Bool.eq_iff_iff.mpr (by rw [beq_iff_eq]; exact h.1.2.2)

theorem cp_ct : ConstantTime isa cpContract.pre cpContract.pub checkPublic :=
  RelCT.constantTime (cp_rel.mono (fun s t ⟨hs, ht, hsp, h0, h1, h2, h3, h4, h5, h6, hb⟩ =>
    ⟨cpData s, ⟨hs, rfl⟩, ⟨ht, by
      obtain ⟨e1, e2⟩ := List.append_inj hb (by simp only [List.length_map, VG.Proof.Bignum.bytesAt_length, h1])
      have hb1 := (List.map_inj_right (fun _ _ h => BitVec.eq_of_toNat_eq h)).mp e1
      have hb2 := (List.map_inj_right (fun _ _ h => BitVec.eq_of_toNat_eq h)).mp e2
      rw [hs.2.2.2.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.2.2.1] at hb2
      simp only [cpData]
      rw [← hb1, ← hb2, ← h0, ← h1, ← h2, ← h3, ← h5, ← h6]⟩, hsp⟩) fun _ _ h => h)

/-! ## Verified -/

/-- A state meeting `cpContract.pre`: a 512-bit p without q, the domain at
`0x1000`, y at `0x2000` and the working space at `0x4000`. -/
def cpSatState : State where
  gpr r := match r with
    | .a0 => 0x1000 | .a1 => 128 | .a2 => 64 | .a3 => 0x2000 | .a4 => 64 | .a5 => 0x4000 | .a6 => 1056 | _ => 0
  sp := 0x8000
  mem _ := 0
  rd := [⟨0x1000, 128⟩, ⟨0x2000, 64⟩]
  wr := [⟨0x4000, 8448⟩]

theorem cp_implies : cpContract.Implies (Spec.Ffdh.checkPublicContract RISCV64.abi) := by
  sig_implies [Spec.Ffdh.checkPublicContract, Spec.Ffdh.checkPublicSig, RISCV64.abi, RISCV64.argRegs, cpContract,
    Spec.Ffdh.pLenValid, Spec.Ffdh.domainLenValid] [cpSatState] using cpSatState

/-- `vg_ffdh_check_public`. -/
theorem checkPublic_verified :
    Verified RISCV64.target checkPublic (Spec.Ffdh.checkPublicContract RISCV64.abi 0) :=
  Verified.of_correct cp_correct cp_ct cp_implies

end VG.Proof.Ffdh.RISCV64.Domain

end

/-!
# `vg_ffdh_generate_key_precompute` on RISC-V: constant time, and verified

The public data `PD`: the exchange's data of the precompute (`pcx`) and the
table's address. Each predicate (`At Φ`) says that the state is one of a run
from a state meeting the contract with that data, as `Φ` of that state says;
the registers the code uses as addresses or counts are functions of the
data there (`pins_*`), and where a piece computes from memory (`recognize`
the width, `bound` the bound's bit length) the next predicate fixes the
result, by correctness.
-/

@[expose] public section

namespace VG.Proof.Ffdh.RISCV64.Cached

open VG VG.RISCV64 VG.RISCV64.Taint VG.Proof.Mont VG.Impl.Bignum VG.Impl.Bignum.RISCV64
  VG.Impl.Ffdh.RISCV64.Cached VG.Impl.Ffdh.RISCV64.Cached.Precompute
open VG.Proof.Bignum.RISCV64
open VG.Proof.Bignum (ofNat_toNat64)
open VG.Proof.Ffdh.RISCV64
open VG.Proof.Bignum.RISCV64.Pre (Two Pins two_post two_taint)
open VG.Impl.Ffdh.RISCV64.VettedValidation (tableSym tableConsts)

/-- The public data of a precompute. -/
structure PD where
  x : XD
  sym : Addr

def pdOf (s : State) : PD := ⟨pcx s, s.syms tableSym⟩

/-- A state of a run from a state meeting the contract, with the data `d`. -/
def At (Φ : State → State → Prop) (d : PD) (t : State) : Prop :=
  ∃ s, pcContract.pre s ∧ pdOf s = d ∧ Φ s t

theorem At.step {Φ Ψ : State → State → Prop} {c : Prog isa} (h : ∀ s t, pcContract.pre s → Φ s t → WP isa c t (Ψ s))
    (d : PD) (t : State) (ht : At Φ d t) : WP isa c t (At Ψ d) :=
  let ⟨s, hs, hd, hΦ⟩ := ht
  WP.mono (h s t hs hΦ) fun _ hu => ⟨s, hs, hd, hu⟩

/-- `Pins` from registers that the predicate fixes as functions of the data. -/
theorem pins_at {Φ : State → State → Prop} {rs : List Reg} (f : PD → Reg → BitVec 64)
    (h : ∀ s t, pcContract.pre s → Φ s t → ∀ r ∈ rs, t.gpr r = f (pdOf s) r) : Pins (At Φ) rs :=
  pins_of f fun d t ⟨s, hs, hd, hΦ⟩ r hr => by rw [← hd]; exact h s t hs hΦ r hr

/-! ## The predicates -/

def Φ0 (s t : State) : Prop := t = s

def Φ2 (s t : State) : Prop := PF s t ∧ t.gpr .a5 = BitVec.ofNat 64 (pcCap s)

/-- The registers the body keeps from the front. -/
def Ex (s t : State) : Prop :=
  t.gpr .a2 = s.gpr .a2 ∧ t.gpr .a3 = s.gpr .a3 ∧ t.gpr .a4 = s.gpr .a4 ∧
    t.gpr .a5 = BitVec.ofNat 64 (pcCap s) ∧ t.wr = s.wr

theorem Ex.keep {s t u : State} (h : Ex s t) (k : Keep [.a0, .t6, .t3, .t4, .t5] t u) : Ex s u :=
  ⟨(k.gpr (by decide)).trans h.1, (k.gpr (by decide)).trans h.2.1, (k.gpr (by decide)).trans h.2.2.1,
    (k.gpr (by decide)).trans h.2.2.2.1, k.2.2.trans h.2.2.2.2⟩

def Φ3 (s t : State) : Prop := Base (pcx s) t ∧ Ex s t
def Φ4 (s t : State) : Prop := X2 (pcx s) t ∧ Ex s t
def Φ5 (s t : State) : Prop := X3 (pcx s) t ∧ Ex s t
def Φ6 (s t : State) : Prop := X4 (pcx s) t ∧ Ex s t
def ΦM (s t : State) : Prop := MP (pcx s) t
def Φ7 (s t : State) : Prop := MP (pcx s) t ∧ t.gpr .s3 = BitVec.ofNat 64 (blOf (pcx s))
def Φ8 (s t : State) : Prop := t.gpr .s6 = s.gpr .a5

/-! ## Pins -/

theorem pins_Φ0 : Pins (At Φ0) [.a5] := pins_at (fun d _ => d.x.S) fun s t _ h r hr => by
  rw [List.mem_singleton] at hr; subst hr; rw [h]; rfl

theorem pins_Φ1 : Pins (At PF) [.a0, .a1, .a2] :=
  pins_at (fun d r => if r = .a0 then d.x.D else if r = .a1 then BitVec.ofNat 64 d.x.L else BitVec.ofNat 64 d.x.k)
    fun s t _ h r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact h.a0
      · rw [h.a1]; exact (ofNat_toNat64 _).symm
      · rw [h.a2]; exact (ofNat_toNat64 _).symm

theorem sym_Φ1 : ∀ d t₁ t₂, At PF d t₁ → At PF d t₂ → t₁.syms tableSym = t₂.syms tableSym := by
  rintro d t₁ t₂ ⟨s₁, _, e₁, h₁⟩ ⟨s₂, _, e₂, h₂⟩
  rw [h₁.syms, h₂.syms]
  exact (congrArg PD.sym e₁).trans (congrArg PD.sym e₂).symm

theorem pins_Φ2 : Pins (At Φ2) [.s6] := pins_at (fun d _ => d.x.S) fun s t _ h r hr => by
  rw [List.mem_singleton] at hr; subst hr; exact h.1.s6

theorem pins_atBase {Φ : State → State → Prop} (h : ∀ s t, Φ s t → Base (pcx s) t) : Pins (At Φ) baseRegs :=
  fun d t₁ t₂ ⟨s₁, _, e₁, h₁⟩ ⟨s₂, _, e₂, h₂⟩ r hr => by
    have := pins_base (Φ := fun x t => Base x t) (fun _ _ h => h) d.x t₁ t₂
      (by rw [← e₁]; exact h _ _ h₁) (by rw [← e₂]; exact h _ _ h₂) r hr
    exact this

theorem pins_Φ5 : Pins (At Φ5) (baseRegs ++ ([.t4] : List Reg)) :=
  fun d t₁ t₂ ⟨s₁, _, e₁, h₁⟩ ⟨s₂, _, e₂, h₂⟩ r hr =>
    pins_X3 d.x t₁ t₂ (by rw [← e₁]; exact h₁.1) (by rw [← e₂]; exact h₂.1) r hr

theorem pins_ΦM : Pins (At ΦM) (baseRegs ++ ([.a2, .a3, .a4] : List Reg)) := by
  intro d t₁ t₂ h₁ h₂ r hr
  rcases List.mem_append.mp hr with hr | hr
  · exact pins_atBase (Φ := ΦM) (fun _ _ h => h.base) d t₁ t₂ h₁ h₂ r hr
  · refine pins_at (Φ := ΦM) (rs := [.a2, .a3, .a4])
      (fun d r => if r = .a2 then d.x.D else if r = .a3 then BitVec.ofNat 64 d.x.L else BitVec.ofNat 64 d.x.k)
      (fun s t _ h r hr => ?_) d t₁ t₂ h₁ h₂ r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    exacts [h.a2, h.a3, h.a4]

theorem pins_Φ7 : Pins (At Φ7) (baseRegs ++ ([.a5, .s3] : List Reg)) := by
  intro d t₁ t₂ h₁ h₂ r hr
  rcases List.mem_append.mp hr with hr | hr
  · exact pins_atBase (Φ := Φ7) (fun _ _ h => h.1.base) d t₁ t₂ h₁ h₂ r hr
  · refine pins_at (Φ := Φ7) (rs := [.a5, .s3])
      (fun d r => if r = .a5 then BitVec.ofNat 64
          (VG.Impl.Ffdh.VettedGroups.recognizeList VG.Impl.Ffdh.VettedGroups.groups d.x.k d.x.db)
        else BitVec.ofNat 64 (blOf d.x))
      (fun s t _ h r hr => ?_) d t₁ t₂ h₁ h₂ r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    exacts [h.1.a5, h.2]

theorem pins_Φ8 : Pins (At Φ8) [.s6] := pins_at (fun d _ => d.x.S) fun s t _ h r hr => by
  rw [List.mem_singleton] at hr; subst hr; exact h

/-! ## The steps, by correctness -/

theorem S0 (s t : State) (hs : pcContract.pre s) (h : Φ0 s t) :
    WP isa (.seq (.block front) (.block [.store .d .ra .s6 PublicChecked.raOff])) t (PF s) := by
  subst h; exact pcFrontRa_ok (pp_of hs)

theorem S1 (s t : State) (hs : pcContract.pre s) (h : PF s t) :
    WP isa VG.Impl.Ffdh.RISCV64.VettedValidation.recognize t (Φ2 s) := recog_ok (pp_of hs) h

theorem S2 (s t : State) (hs : pcContract.pre s) (h : Φ2 s t) : WP isa (.block post) t (Φ3 s) :=
  WP.mono (post_ok (pp_of hs) h.1) fun _ ⟨b, a2, a3, a4, a5, _, _, w⟩ => ⟨b, a2, a3, a4, a5.trans h.2, w⟩

theorem S3 (s t : State) (_ : pcContract.pre s) (h : Φ3 s t) : WP isa Precompute.loadN t (Φ4 s) :=
  WP.mono (WP.keep [.a0, .t6, .t3, .t4, .t5] (loadN_X h.1) (by rfl)) fun _ ⟨⟨h', _⟩, k⟩ => ⟨h', h.2.keep k⟩

theorem S4 (s t : State) (_ : pcContract.pre s) (h : Φ4 s t) : WP isa (.block Precompute.check1) t (Φ5 s) :=
  WP.mono (WP.keep [.a0, .t6, .t3, .t4, .t5] (check1_X h.1) (by rfl)) fun _ ⟨⟨h', _⟩, k⟩ => ⟨h', h.2.keep k⟩

theorem S5 (s t : State) (_ : pcContract.pre s) (h : Φ5 s t) : WP isa Precompute.check2 t (Φ6 s) :=
  WP.mono (WP.keep [.a0, .t6, .t3, .t4, .t5] (check2_X h.1) (by rfl)) fun _ ⟨⟨h', _⟩, k⟩ => ⟨h', h.2.keep k⟩

theorem valid_of {s : State} (hs : pcContract.pre s) : Spec.Rsa.modulusValid (pcx s).p (pcx s).k = true :=
  Proof.Ffdh.domainValid_mod (pp_of hs).dv

theorem SM (s t : State) (hs : pcContract.pre s) (h : Φ6 s t) : ΦM s t :=
  mp_of (pp_of hs) h.1 h.2.2.2.2.2 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1

theorem SB (s t : State) (_ : pcContract.pre s) (h : ΦM s t) : WP isa bound t (Φ7 s) :=
  WP.mono (bound_step h) fun _ ⟨h', _⟩ => h'

theorem SR (s t : State) (_ : pcContract.pre s) (h : Φ7 s t) :
    WP isa (.seq width (.seq (.block metadata) (.seq VG.Impl.Ffdh.RISCV64.r2 (.seq storePrefix
      (.seq table (.block [.li .a0 1])))))) t (Φ8 s) :=
  WP.mono (rest_ok h.1 h.2) fun _ ⟨_, _, h6, _⟩ => h6

/-! ## Constant time -/

/-- Code the taint analysis with the table's address public proves constant
time. -/
theorem two_taint_tbl {α : Type} {Φ : α → State → Prop} {c : Prog isa} (rs : List Reg) (hpin : Pins Φ rs)
    (hsym : ∀ a s₁ s₂, Φ a s₁ → Φ a s₂ → s₁.syms tableSym = s₂.syms tableSym) {hc : VG.Taint.Hint T}
    (h : (VG.Taint.check (taintSym [tableSym]) (ofRegs rs) c hc).isSome = true) :
    RelCT isa (Two Φ) c fun _ _ => True :=
  RelCT.taint (A := taintSym [tableSym]) (ofRegs rs) (fun _ _ ⟨a, h₁, h₂, hsp⟩ =>
    ⟨⟨hsp, fun r hr => hpin a _ _ h₁ h₂ r (mem_ofRegs.mp hr)⟩, fun n hn => by
      simp only [List.mem_singleton] at hn; subst hn; exact hsym a _ _ h₁ h₂⟩) h

theorem main_rel : RelCT isa (Two (At ΦM)) main (Two (At Φ8)) := by
  unfold main
  simp only [seqs]
  exact RelCT.seq (two_post (two_taint _ pins_ΦM (by taint_decide)) (At.step SB))
    (two_post (two_taint _ pins_Φ7 (by taint_decide)) (At.step SR))

theorem pc_rel : RelCT isa (Two (At Φ0)) Precompute.code fun _ _ => True := by
  unfold Precompute.code
  refine RelCT.seq (two_post (two_taint _ pins_Φ0 (by taint_decide)) (At.step S0))
    (RelCT.seq (two_post (two_taint_tbl _ pins_Φ1 sym_Φ1 (by taint_decide)) (At.step S1))
      (RelCT.seq (two_post (two_taint _ pins_Φ2 (by taint_decide)) (At.step S2))
        (RelCT.seq (R := Two (At Φ6)) ?_
          (RelCT.seq (R := Two (At Φ8)) ?_ (two_taint _ pins_Φ8 (by taint_decide))))))
  · unfold VG.Impl.Ffdh.RISCV64.loadP Precompute.check
    exact RelCT.seq (two_post (two_taint _ (pins_atBase (Φ := Φ3) fun _ _ h => h.1) (by taint_decide)) (At.step S3))
      (RelCT.seq (two_post (two_taint _ (pins_atBase (Φ := Φ4) fun _ _ h => h.1.1) (by taint_decide)) (At.step S4))
        (two_post (two_taint _ pins_Φ5 (by taint_decide)) (At.step S5)))
  · refine RelCT.ite (fun s₁ s₂ ⟨d, ⟨u₁, hu₁, _, h₁⟩, ⟨u₂, hu₂, _, h₂⟩, _⟩ => ?_)
      (RelCT.mono main_rel (fun s₁ s₂ ⟨⟨d, ⟨u₁, hu₁, e₁, h₁⟩, ⟨u₂, hu₂, e₂, h₂⟩, hsp⟩, _⟩ =>
        ⟨d, ⟨u₁, hu₁, e₁, SM u₁ s₁ hu₁ h₁⟩, ⟨u₂, hu₂, e₂, SM u₂ s₂ hu₂ h₂⟩, hsp⟩) fun _ _ h => h)
      (RelCT.of_false fun s₁ s₂ ⟨⟨d, ⟨u₁, hu₁, _, h₁⟩, _, _⟩, hc⟩ => by
        rw [Steps.eval_zero, h₁.1.2.2.mpr (valid_of hu₁)] at hc
        exact absurd hc (by decide))
    rw [Steps.eval_zero, Steps.eval_zero, h₁.1.2.2.mpr (valid_of hu₁), h₂.1.2.2.mpr (valid_of hu₂)]

theorem pdOf_eq {s t : State} (hp : pcContract.pub s t) : pdOf s = pdOf t := by
  obtain ⟨⟨_, hb, h0, h1, h2, h3, h4, h5, h6⟩, hsym⟩ := hp
  have eb : pcDom s = pcDom t := (List.map_inj_right (fun _ _ h => BitVec.eq_of_toNat_eq h)).mp hb
  unfold pdOf pcx
  simp only [pcDom] at eb
  rw [eb, h0, h2, h3, h4, h5, h6, hsym]

theorem pc_ct : ConstantTime isa pcContract.pre pcContract.pub Precompute.code :=
  RelCT.constantTime (pc_rel.mono (fun s t ⟨hs, ht, hp⟩ =>
    ⟨pdOf s, ⟨s, hs, rfl, rfl⟩, ⟨t, ht, (pdOf_eq hp).symm, rfl⟩, hp.1.1⟩) fun _ _ h => h)

/-- `vg_ffdh_generate_key_precompute`, with the vetted groups' table. -/
theorem pc_verified :
    Verified target Precompute.code (Spec.Ffdh.generationPrecomputeContract (abi.withConsts tableConsts)) :=
  Verified.of_correct pc_correct pc_ct pc_implies

end VG.Proof.Ffdh.RISCV64.Cached

end

/-! # The verified cached key search (RISC-V)

`keyContract` states the shared contract on the registers and the stack
(`key_implies`); with correctness (`key_correct`) and constant time
(`key_constantTime`), the cached key search is verified for any attempt that
uses no stack of its own (`key_verified_of`), and for
`vg_ffdh_generate_key_cached` (`cachedAttempt`, `search_verified`).
-/

@[expose] public section

namespace VG.Proof.Ffdh.RISCV64.Cached.SearchProof

open VG VG.RISCV64 VG.Spec.Ffdh

theorem stackArgs_seven (s : State) : List.map (stackArg s) (List.range 7) =
    [stackArg s 0, stackArg s 1, stackArg s 2, stackArg s 3, stackArg s 4, stackArg s 5, stackArg s 6] := rfl

private theorem args_nowrap {s : State} (h : s.sp.toNat + 56 ≤ 2 ^ 64) :
    (stackArgAddr s 0).toNat + 56 ≤ 2 ^ 64 := by
  simp only [stackArgAddr, Nat.mul_zero, BitVec.add_zero]
  exact h

theorem key_implies_pre (s : State) (h : (cachedKeySearchContract RISCV64.abi stackUse).pre s) : keyContract.pre s := by
  sig_pre [cachedKeySearchContract, cachedKeySearchSig, keySearchSig, Spec.Ffdh.generationContextAt, RISCV64.abi, argRegs, stackBelow, keyContract, keyPre,
    inReads, inWrites, inX, inY, inUsed, inDom, inRand, inScr, inCtl, inContext, inArgs, stackArgs_seven,
    List.append_eq] at h
  sig_pre [cachedKeySearchContract, cachedKeySearchSig, keySearchSig, Spec.Ffdh.generationContextAt, RISCV64.abi, argRegs, stackBelow, keyContract, keyPre,
    inReads, inWrites, inX, inY, inUsed, inDom, inRand, inScr, inCtl, inContext, inArgs, stackArgs_seven,
    List.append_eq] at h
  sig_split h
  sig_reduce [cachedKeySearchContract, cachedKeySearchSig, keySearchSig, Spec.Ffdh.generationContextAt, RISCV64.abi, argRegs, stackBelow, keyContract, keyPre,
    inReads, inWrites, inX, inY, inUsed, inDom, inRand, inScr, inCtl, inContext, inArgs, stackArgs_seven,
    List.append_eq]
  simp only [List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, List.pairwise_cons, List.Pairwise.nil, and_true, false_implies,
    implies_true]
  sig_and_intros
  sig_close
  all_goals first
    | (intro x hx; cases hx)
    | exact True.intro
    | with_reducible assumption
    | with_reducible rfl
    | omega
    | with_reducible exact Region.Disjoint.symm ‹_›
    | exact args_nowrap ‹_›

theorem key_implies_post : ∀ s t, (cachedKeySearchContract RISCV64.abi stackUse).pre s →
    keyContract.post s t → (cachedKeySearchContract RISCV64.abi stackUse).post s t := by
  sig_implies_post [cachedKeySearchContract, cachedKeySearchSig, keySearchSig, Spec.Ffdh.generationContextAt, RISCV64.abi, argRegs, keyContract, keyPost, keyResult,
    keyRand, keyA, keyDom, keyLen, keyRetries, stackArgs_seven, List.append_eq, BitVec.ofNat_toNat,
    BitVec.setWidth_eq]

theorem key_implies_pub (s t : State) (_hs : (cachedKeySearchContract RISCV64.abi stackUse).pre s)
    (_ht : (cachedKeySearchContract RISCV64.abi stackUse).pre t) (h : (cachedKeySearchContract RISCV64.abi stackUse).pub s t) :
    keyContract.pub s t := by
  sig_pub [cachedKeySearchContract, cachedKeySearchSig, keySearchSig, Spec.Ffdh.generationContextAt, RISCV64.abi, argRegs, stackArgs_seven, List.append_eq] at h
  simp only [List.getD_cons_succ, List.getD_cons_zero] at h
  obtain ⟨hsp, hleak, r0, r1, r2, r3, r4, r5, r6, r7, a0, a1, a2, a3, a4, a5, a6⟩ := h
  have hl1 : (List.map (fun x => BitVec.toNat x) (Spec.Rsa.bytesAt s.mem (s.gpr .a5) (s.gpr .a6).toNat)).length =
      (List.map (fun x => BitVec.toNat x) (Spec.Rsa.bytesAt t.mem (t.gpr .a5) (t.gpr .a6).toNat)).length := by
    simp only [List.length_map, Spec.Rsa.bytesAt, List.length_range, r6]
  have hl2 : (List.map (fun x => x.toNat) (Spec.Rsa.wordsAt s.mem (stackArg s 4) 4)).length =
      (List.map (fun x => x.toNat) (Spec.Rsa.wordsAt t.mem (stackArg t 4) 4)).length := by
    simp only [List.length_map, Spec.Rsa.wordsAt, List.length_range]
  obtain ⟨hab, hst⟩ := List.append_inj hleak (by simp only [List.length_append, hl1, hl2])
  obtain ⟨hdom, hw⟩ := List.append_inj hab hl1
  refine ⟨hsp, ?_, fun j hj => ?_,
    (List.map_inj_right (fun _ _ h => BitVec.toNat_inj.1 h)).1 hdom,
    (List.map_inj_right (fun _ _ h => BitVec.toNat_inj.1 h)).1 hw, hst⟩
  · simp only [argRegs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨r0, r1, r2, r3, r4, r5, r6, r7⟩
  match j, hj with
  | 0, _ => exact a0
  | 1, _ => exact a1
  | 2, _ => exact a2
  | 3, _ => exact a3
  | 4, _ => exact a4
  | 5, _ => exact a5
  | 6, _ => exact a6
  | _ + 7, h => omega

/-- The stack's bytes: `rand` `0x7000`, `rand_len` 0, `scratch` `0x8000`,
`scratch_len` 1056, `state` `0x4000`, `ctx` `0x100000` and `ctx_len` 275, at
`0x6000`; the state's width 64; the domain of `CachedSat` at `0x3000`. -/
private def keyBase (a : Addr) : Byte :=
  if a = 0x6001 then 0x70 else if a = 0x6011 then 0x80 else if a = 0x6018 then 0x20
  else if a = 0x6019 then 0x04 else if a = 0x6021 then 0x40 else if a = 0x602a then 0x10
  else if a = 0x6030 then 0x13 else if a = 0x6031 then 0x01 else if a = 0x4010 then 0x40
  else CachedSat.domainMem a

/-- A state meeting the contract, with an empty tape and the domain's
context at `0x100000`. -/
private def keySat : State where
  gpr r := match r with
    | .a0 => 0x1000 | .a1 => 64 | .a2 => 0x2000 | .a3 => 64 | .a4 => 0x5000 | .a5 => 0x3000
    | .a6 => 128 | .a7 => 64 | _ => 0
  sp := 0x6000
  mem := CachedSat.withContext keyBase
  rd := [⟨0x3000, 128⟩, ⟨0x7000, 0⟩, ⟨0x100000, 2200⟩, ⟨0x6000, 56⟩]
  wr := [⟨0x1000, 64⟩, ⟨0x2000, 64⟩, ⟨0x5000, 8⟩, ⟨0x8000, 1056 * 8⟩, ⟨0x4000, 128⟩]

private theorem key_arg (i : Nat) (hi : i < 7) :
    stackArg keySat i = Mem.readW keyBase (0x6000 + BitVec.ofNat 64 (8 * i)) 64 := by
  unfold stackArg stackArgAddr
  rw [show keySat.sp = 0x6000 from rfl]
  refine CachedSat.readW_outside _ ?_
  have small : ∀ i < 7, ((0x6000 : BitVec 64) + BitVec.ofNat 64 (8 * i)).toNat + 64 / 8 ≤ 0x100000 := by
    decide
  exact small i hi

private theorem a0 : stackArg keySat 0 = 0x7000 := by rw [key_arg 0 (by decide)]; decide
private theorem a1 : stackArg keySat 1 = 0 := by rw [key_arg 1 (by decide)]; decide
private theorem a2 : stackArg keySat 2 = 0x8000 := by rw [key_arg 2 (by decide)]; decide
private theorem a3 : stackArg keySat 3 = 1056 := by rw [key_arg 3 (by decide)]; decide
private theorem a4 : stackArg keySat 4 = 0x4000 := by rw [key_arg 4 (by decide)]; decide
private theorem a5 : stackArg keySat 5 = 0x100000 := by rw [key_arg 5 (by decide)]; decide
private theorem a6 : stackArg keySat 6 = 275 := by rw [key_arg 6 (by decide)]; decide

private theorem key_control (i : Nat) (hi : i < 3) : keySat.mem.readW (0x4000 + BitVec.ofNat 64 (8 * i)) 64 =
    Mem.readW keyBase (0x4000 + BitVec.ofNat 64 (8 * i)) 64 := by
  refine CachedSat.readW_outside _ ?_
  have small : ∀ i < 3, ((0x4000 : Addr) + BitVec.ofNat 64 (8 * i)).toNat + 64 / 8 ≤ 0x100000 := by decide
  exact small i hi

private theorem key_domain : Spec.Rsa.bytesAt keySat.mem 0x3000 128 = CachedSat.domain := by
  rw [show keySat.mem = CachedSat.withContext keyBase from rfl, CachedSat.domain_unchanged]
  apply CachedSat.bytesAt_eq
  have : ∀ i < 128, keyBase (0x3000 + BitVec.ofNat 64 i) = CachedSat.domainMem (0x3000 + BitVec.ofNat 64 i) := by
    decide
  exact this

private theorem key_pre : (cachedKeySearchContract RISCV64.abi stackUse).pre keySat := by
  sig_pre [cachedKeySearchContract, cachedKeySearchSig, keySearchSig, pLenValid, domainLenValid,
    Spec.Ffdh.generationContextAt, RISCV64.abi, argRegs, stackArgs_seven]
  simp only [a0, a1, a2, a3, a4, a5, a6]
  repeat' apply And.intro
  all_goals first
    | rfl
    | decide
    | (apply Region.disjoint_of_sep; decide)
    | (change Spec.Ffdh.domainValid 64 (Spec.Rsa.bytesAt keySat.mem 0x3000 128) = true
       rw [key_domain]; exact CachedSat.domain_valid)
    | (change Spec.Ffdh.generationPrecompute 64 (Spec.Rsa.bytesAt keySat.mem 0x3000 128) =
          some (Spec.Rsa.wordsAt keySat.mem 0x100000 275)
       rw [key_domain]; exact (CachedSat.canonical keyBase).2)
    | (change (keySat.mem.readW 0x4000 64).toNat ≤ 128
       rw [show (0x4000 : Addr) = 0x4000 + BitVec.ofNat 64 (8 * 0) from rfl, key_control 0 (by decide)]; decide)
    | (change (keySat.mem.readW (0x4000 + 8) 64).toNat ≤ 128
       rw [show (0x4000 + 8 : Addr) = 0x4000 + BitVec.ofNat 64 (8 * 1) from rfl, key_control 1 (by decide)]
       decide)
    | (change keySat.mem.readW (0x4000 + 16) 64 = BitVec.ofNat 64 64
       rw [show (0x4000 + 16 : Addr) = 0x4000 + BitVec.ofNat 64 (8 * 2) from rfl, key_control 2 (by decide)]
       decide)

theorem key_sat : ∃ s, (cachedKeySearchContract RISCV64.abi stackUse).pre s := ⟨_, key_pre⟩

/-- A state that meets `vg_ffdh_generate_key_search_cached`'s contract with the stack its frame record
and the copies of its stack arguments take. -/
theorem keyArgsSat : ∃ s, (cachedKeySearchContract RISCV64.abi 144).pre s :=
  ⟨_, pre_stack_grow key_pre (by decide) (by decide)⟩

theorem key_implies : keyContract.Implies (cachedKeySearchContract RISCV64.abi stackUse) where
  pre := key_implies_pre
  post := key_implies_post
  pub := key_implies_pub
  sat := key_sat

theorem key_verified_of (a : Attempt) :
    Verified RISCV64.target (Impl.Ffdh.RISCV64.Cached.Search.code a.call)
      (cachedKeySearchContract RISCV64.abi stackUse) :=
  Verified.of_correct (key_correct a) (key_constantTime a) key_implies

/-- `vg_ffdh_generate_key_cached`, which has no frames. -/
def cachedAttempt : Attempt where
  name := "vg_ffdh_generate_key_cached"
  code := Impl.Ffdh.RISCV64.Cached.Generate.code
  stack := by decide
  correct := Cached.cg_correct
  ct := Cached.cg_ct

/-- The cached key search calling it. -/
abbrev keyCode : Prog isa := Impl.Ffdh.RISCV64.Cached.Search.code cachedAttempt.call

theorem search_verified :
    Verified RISCV64.target keyCode (cachedKeySearchContract RISCV64.abi stackUse) :=
  key_verified_of cachedAttempt

end VG.Proof.Ffdh.RISCV64.Cached.SearchProof

end

/-!
# `vg_ffdh_derive_public` on RISC-V: verified against the shared contract

`dpContract` states the shared contract on the registers and the stack
(`dp_implies`); with correctness (`dp_correct`) and constant time (`dp_ct`),
`derivePublic` is verified (`derivePublic_verified`).
-/

@[expose] public section

namespace VG.Proof.Ffdh.RISCV64.Derive

open VG VG.RISCV64

theorem dpStackArgs_one (s : State) : List.map (stackArg s) (List.range 1) = [stackArg s 0] := rfl

/-- A state meeting `dpContract.pre`: a 512-bit p without q, `y` at `0x1000`,
the domain at `0x2000`, x at `0x3000`, the working space at `0x4000`, and the
stack argument at `0x9000`. -/
def dpSatState : State where
  gpr r := match r with
    | .a0 => 0x1000 | .a1 => 64 | .a2 => 0x2000 | .a3 => 128 | .a4 => 64 | .a5 => 0x3000 | .a6 => 1
    | .a7 => 0x4000 | _ => 0
  sp := 0x9000
  mem a := bif Nat.beq a.toNat 0x9000 then 0x20 else bif Nat.beq a.toNat 0x9001 then 0x04 else 0
  rd := [⟨0x2000, 128⟩, ⟨0x3000, 1⟩, ⟨0x9000, 8⟩]
  wr := [⟨0x1000, 64⟩, ⟨0x4000, 8448⟩]

theorem dp_implies : dpContract.Implies (Spec.Ffdh.derivePublicContract RISCV64.abi) where
  pre := by
    intro s h
    sig_pre [Spec.Ffdh.derivePublicContract, Spec.Ffdh.derivePublicSig, RISCV64.abi, RISCV64.argRegs, dpContract,
      dpStackArgs_one, List.getD_cons_succ, List.getD_cons_zero, Spec.Ffdh.pLenValid, Spec.Ffdh.domainLenValid,
      List.append_eq, List.filter_cons, List.filter_nil, List.map_cons, List.map_nil, List.filterMap_cons,
      List.filterMap_nil, Sig.pairFacts, Sig.conj_cons, Sig.conj_append, List.cons_append, List.nil_append,
      List.append_nil, Bool.not_true, Bool.not_false, Bool.cond_true, Bool.cond_false, Bool.or_true, Bool.or_false] at h
    sig_split h
    sig_reduce [Spec.Ffdh.derivePublicContract, Spec.Ffdh.derivePublicSig, RISCV64.abi, RISCV64.argRegs, dpContract,
      dpStackArgs_one, List.getD_cons_succ, List.getD_cons_zero, Spec.Ffdh.pLenValid, Spec.Ffdh.domainLenValid,
      List.append_eq, List.filter_cons, List.filter_nil, List.map_cons, List.map_nil, List.filterMap_cons,
      List.filterMap_nil, Sig.pairFacts, Sig.conj_cons, Sig.conj_append, List.cons_append, List.nil_append,
      List.append_nil, Bool.not_true, Bool.not_false, Bool.cond_true, Bool.cond_false, Bool.or_true, Bool.or_false]
    sig_and_intros
    sig_close
    all_goals first
      | with_reducible assumption
      | sig_disjoint_symm
      | omega
      | (sig_simp_only [Nat.mul_comm] at *
         first | with_reducible assumption | sig_disjoint_symm)
      | (simp only [Sig.pairFacts, List.filterMap_cons, List.filterMap_nil, Bool.or_false,
          Bool.cond_true, Sig.conj_cons, List.nil_append, List.cons_append] at *
         simp_all only [dpStack])
  post := by
    sig_implies_post [Spec.Ffdh.derivePublicContract, Spec.Ffdh.derivePublicSig, RISCV64.abi, RISCV64.argRegs,
      dpContract, dpStackArgs_one, List.getD_cons_succ, List.getD_cons_zero]
  pub := by
    sig_implies_pub [Spec.Ffdh.derivePublicContract, Spec.Ffdh.derivePublicSig, RISCV64.abi, RISCV64.argRegs,
      dpContract, dpStackArgs_one, dpLeak, List.getD_cons_succ, List.getD_cons_zero]
  sat := by
    sig_implies_sat [Spec.Ffdh.derivePublicContract, Spec.Ffdh.derivePublicSig, RISCV64.abi, RISCV64.argRegs,
      dpContract, dpStackArgs_one, List.append_eq, List.getD_cons_succ, List.getD_cons_zero, Sig.pairFacts,
      List.filterMap_cons, List.filterMap_nil, Bool.cond_true, Bool.cond_false, Bool.or_true, Bool.or_false,
      List.cons_append, List.nil_append, List.append_nil, Sig.conj_cons, Sig.conj_append, Spec.Ffdh.pLenValid,
      Spec.Ffdh.domainLenValid] [dpSatState, stackArg, stackArgAddr, Mem.readW, Mem.read] using dpSatState

/-- A state that meets `vg_ffdh_derive_public`'s contract with the stack its frame record and the
copy of its stack argument take. -/
theorem derivePublicArgsSat : ∃ s, (Spec.Ffdh.derivePublicContract RISCV64.abi 32).pre s := by
  sig_implies_sat [Spec.Ffdh.derivePublicContract, Spec.Ffdh.derivePublicSig, RISCV64.abi, RISCV64.argRegs,
      dpStackArgs_one, List.append_eq, List.getD_cons_succ, List.getD_cons_zero, Sig.pairFacts,
      List.filterMap_cons, List.filterMap_nil, Bool.cond_true, Bool.cond_false, Bool.or_true, Bool.or_false,
      List.cons_append, List.nil_append, List.append_nil, Sig.conj_cons, Sig.conj_append, Spec.Ffdh.pLenValid,
      Spec.Ffdh.domainLenValid] [dpSatState, stackArg, stackArgAddr, Mem.readW, Mem.read] using dpSatState

/-- `vg_ffdh_derive_public`. -/
theorem derivePublic_verified :
    Verified RISCV64.target Impl.Ffdh.RISCV64.Derive.derivePublic (Spec.Ffdh.derivePublicContract RISCV64.abi 0) :=
  Verified.of_correct dp_correct dp_ct dp_implies

end VG.Proof.Ffdh.RISCV64.Derive

end

/-!
# `vg_ffdh_exchange` on RISC-V: correctness

`exchange` runs the front (`front_ok`), loads and checks p (`loadP_X`), and
for a valid p computes `z = y^x mod p` (`exPre_split`) and writes it or
zeros (`exOut_split`); then it restores the registers
(`fn_correct`).
-/

@[expose] public section

namespace VG.Proof.Ffdh.RISCV64

open VG VG.RISCV64 VG.RISCV64.RegUpd VG.Proof.Mont VG.Impl.Bignum VG.Impl.Bignum.RISCV64
  VG.Impl.Ffdh.RISCV64
open VG.Proof.Bignum.RISCV64
open VG.Proof.Bignum (slot)
open VG.Impl.Dsa.RISCV64 (restore)

/-- What the branch leaves, from `s` after p's check. -/
def BrPost (x : XD) (s t : State) : Prop :=
  (Spec.Rsa.modulusValid x.p x.k = true →
    let z := Spec.Rsa.os2ip (Spec.Rsa.bytesAt s.mem x.Y x.k) ^ Spec.Rsa.os2ip (Spec.Rsa.bytesAt s.mem x.X x.xl) % x.p
    Spec.Rsa.bytesAt t.mem x.O x.k = (if 1 < z ∧ z < x.p - 1 then Spec.Rsa.i2osp z x.k else List.replicate x.k 0) ∧
      t.gpr .a0 = BitVec.ofNat 64 (if 1 < z ∧ z < x.p - 1 then 1 else 0)) ∧
  t.gpr .s6 = x.S ∧ ∃ m, Arr x s.mem m ∧ Outside x.O 0 x.k m t.mem

theorem branch_ok {x : XD} {s : State} (h : X4 x s) :
    WP isa (.ite (.zero .t6) (.seq exPre (.seq ModExp.powWinFn exOut)) (.block [.li .a0 0])) s (BrPost x s) := by
  refine WP.ite (s.gpr .t6 == 0) (Steps.eval_zero _ _) (fun hb => ?_) (fun hb => ?_)
  · have hz : s.gpr .t6 = 0 := by simpa using hb
    have hv := h.2.2.mp hz
    have hf := VG.Proof.Bignum.valid_facts hv h.1.ctx.k64
    have hpk : x.p < 256 ^ x.k := by
      have := VG.Proof.Bignum.os2ip_lt (x.db.take x.k)
      rwa [take_len h.1.ctx.hL.1 h.1.ctx] at this
    unfold exPre exOut
    refine WP.seq (WP.seq (WP.mono (exPre_split h hz) fun s₁ ⟨_, h1⟩ => WP.mono h1 fun s₅ ⟨_, h5⟩ =>
      WP.seq (WP.mono h5 fun s₆ pp => ?_)))
    refine WP.seq (WP.mono (exOut_split pp.ctx pp.regs pp.p hf.1 (by rw [pp.z]; exact Nat.mod_lt _ (by omega_arith))
      hpk) fun s₇ ⟨_, h7⟩ => WP.seq (WP.mono h7 fun s₈ ⟨_, h8⟩ => WP.mono h8 fun t op => ?_))
    obtain ⟨m, am, om⟩ := op.mem
    refine ⟨fun _ => ?_, op.s6, m, pp.arr.trans am, om⟩
    rw [op.out, op.a0, pp.z]
    exact ⟨rfl, rfl⟩
  · have hz : s.gpr .t6 ≠ 0 := by simpa using hb
    refine WP.mono (WP.keep [.a0] (Q := fun t => t.mem = s.mem) (by brun [exec_li]) (by rfl) (by rfl))
      fun t ⟨tm, kt⟩ => ⟨fun hv => absurd (h.2.2.mpr hv) hz, (kt.gpr (by decide)).trans h.1.s6, t.mem,
        by rw [tm]; exact Outside.refl _ _ _ _, Outside.refl _ _ _ _⟩

theorem ret_bv (c : Prop) [Decidable c] :
    (BitVec.ofNat 64 (if c then 1 else 0)).setWidth 32 = if c then 1 else 0 := by
  split <;> rfl

theorem fn_correct (s : State) (h : fnContract.pre s) :
    ∃ tr t, Exec isa exchange s tr t ∧ abiPreserved s t ∧ fnContract.post s t := by
  show WP isa exchange s fun t => abiPreserved s t ∧ fnContract.post s t
  refine abi_of (by lit_decide) ?_
  have hpre := h
  obtain ⟨hrd, hwr, dOD, dOX, dOP, dOS, dOA, dDS, dXS, dPS, dSA, nwO, nwD, nwX, nwP, nwS, ⟨hk, hk'⟩, hL,
    hol, hpl, hx1, hxk, hsl, alS, alsp⟩ := h
  simp only [Spec.Rsa.scratchWords] at hsl
  have hLk : 2 * (s.gpr .a4).toNat ≤ (s.gpr .a3).toNat ∧ (s.gpr .a3).toNat ≤ 3 * (s.gpr .a4).toNat := by
    simp only [Spec.Ffdh.domainLenValid] at hL; omega_arith
  have hZ : 256 + 128 * (s.gpr .a4).toNat ≤ (stackArg s 2).toNat * 8 := by omega_arith
  have sepSO : ∀ y, ofs (stackArg s 1) y < (stackArg s 2).toNat * 8 → (s.gpr .a1).toNat ≤ ofs (s.gpr .a0) y :=
    Pub.sep_of_disjoint dOS.symm
  rw [hol] at sepSO
  unfold exchange
  refine WP.seq (WP.mono (WP.rdwr (front_ok hpre)) fun s₃ ⟨⟨hb3, hsv, k3, o3⟩, r3, w3, _⟩ => ?_)
  refine WP.seq (WP.mono (WP.rdwr (loadP_X hb3)) fun s₄ ⟨⟨h4, a4⟩, r4, w4, _⟩ => ?_)
  refine WP.seq (WP.mono (WP.rdwr (branch_ok h4)) fun t₅ ⟨⟨tpost, t6, m, am, om⟩, r5, w5, _⟩ => ?_)
  have hc := hb3.ctx
  have hnS := hc.scr.nowrap
  change Outside (stackArg s 1) 256 ((stackArg s 2).toNat * 8 - 256) s₃.mem s₄.mem at a4
  change Outside (stackArg s 1) 256 ((stackArg s 2).toNat * 8 - 256) s₄.mem m at am
  change Outside (s.gpr .a0) 0 (s.gpr .a4).toNat m t₅.mem at om
  change (stackArg s 1).toNat + (stackArg s 2).toNat * 8 ≤ 2 ^ 64 at hnS
  -- The saved registers' words.
  have hsav : SavedAt (stackArg s 1) t₅.mem s := fun i hi => by
    have e := ((hsv.mono a4 (Or.inr (by decide))).mono am (Or.inr (by decide))) i hi
    rw [← e]
    exact Pub.Outside.word_apart om sepSO (by omega_arith) (by omega_arith) hnS
  have hs5 : Scr t₅ (stackArg s 1) ((stackArg s 2).toNat * 8) := hc.scr.congr (by rw [w5, w4])
  refine WP.mono (restoreS_ok hs5 (by omega_arith) t6 hsav) fun u ⟨urs, u0, um⟩ => ⟨urs, ?_⟩
  · intro hdv hpv
    -- The memory apart from the working space, before the output.
    have hOZ : Outside (stackArg s 1) 0 ((stackArg s 2).toNat * 8) s.mem s₄.mem :=
      (o3.mono (Nat.le_refl _) (by omega_arith)).trans (a4.mono (by omega_arith) (by omega_arith))
    have hZx : (xdOf s).Z = (stackArg s 2).toNat * 8 := rfl
    have bY : Spec.Rsa.bytesAt s₄.mem (xdOf s).Y (xdOf s).k =
        Spec.Rsa.bytesAt s.mem (s.gpr .a7) (stackArg s 0).toNat := by
      rw [show (stackArg s 0).toNat = (xdOf s).k from hpl]
      exact Pub.bytes_apart (o := 0) hOZ (by rw [hZx]; omega_arith) hc.sepY
    have bX : Spec.Rsa.bytesAt s₄.mem (xdOf s).X (xdOf s).xl =
        Spec.Rsa.bytesAt s.mem (s.gpr .a5) (s.gpr .a6).toNat :=
      Pub.bytes_apart (o := 0) hOZ (by rw [hZx]; omega_arith) hc.sepX
    have hmod := Proof.Ffdh.domainValid_mod hdv
    have hpe : (Spec.Ffdh.domainOf (s.gpr .a4).toNat (Spec.Rsa.bytesAt s.mem (s.gpr .a2) (s.gpr .a3).toNat)).p =
        (xdOf s).p := by
      rw [Proof.Ffdh.domainOf_p _ _ hLk.1]
      show _ = Spec.Rsa.os2ip ((Spec.Rsa.bytesAt s.mem (s.gpr .a2) (s.gpr .a3).toNat).take (s.gpr .a4).toNat)
      rw [Proof.Ffdh.take_bytesAt _ _ (by omega_arith)]
    rw [hpe] at hmod
    have hlo : 256 ^ ((s.gpr .a4).toNat - 1) ≤ (xdOf s).p := by
      simp only [Spec.Rsa.modulusValid, Bool.and_eq_true, decide_eq_true_eq] at hmod; exact hmod.2
    have hpk : (xdOf s).p < 256 ^ (s.gpr .a4).toNat := by
      have := VG.Proof.Bignum.os2ip_lt ((xdOf s).db.take (xdOf s).k)
      rwa [take_len hc.hL.1 hc] at this
    obtain ⟨tb, ta⟩ := tpost hmod
    rw [bY, bX, show (xdOf s).O = s.gpr .a0 from rfl, show (xdOf s).k = (s.gpr .a4).toNat from rfl] at tb
    rw [bY, bX] at ta
    show Spec.Rsa.written u.mem (s.gpr .a0) (s.gpr .a1).toNat ((u.gpr .a0).setWidth 32) _
    rw [Proof.Ffdh.exchangeOp_eq (k := (s.gpr .a4).toNat) hpv (by rw [hpe]; exact Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) hlo)
      (by rw [hpe]; exact Proof.Ffdh.octets_bitLength (by omega_arith) hlo hpk), hpe, um, u0, ta,
      ret_bv, hol]
    generalize Spec.Rsa.os2ip (Spec.Rsa.bytesAt s.mem (s.gpr .a7) (stackArg s 0).toNat) ^
      Spec.Rsa.os2ip (Spec.Rsa.bytesAt s.mem (s.gpr .a5) (s.gpr .a6).toNat) % (xdOf s).p = z at tb ⊢
    by_cases hcd : 1 < z ∧ z < (xdOf s).p - 1
    · simp only [hcd, and_self, ↓reduceIte, Spec.Rsa.written, true_and]
      rw [tb]; simp only [hcd, and_self, ↓reduceIte]
    · simp only [hcd, ↓reduceIte, Spec.Rsa.written, true_and]
      rw [tb]; simp only [hcd, ↓reduceIte]

end VG.Proof.Ffdh.RISCV64

/-!
## `vg_ffdh_exchange` on RISC-V: verified against the shared contract

`fnContract` states the shared contract on the registers and the stack
(`ex_implies`); with correctness (`fn_correct`) and constant time
(`ex_ct`), `exchange` is verified (`exchange_verified`).
-/

namespace VG.Proof.Ffdh.RISCV64

open VG VG.RISCV64

theorem stackArgs_three (s : State) :
    List.map (stackArg s) (List.range 3) = [stackArg s 0, stackArg s 1, stackArg s 2] := rfl

/-- A state meeting `fnContract.pre`: a 512-bit p without q, `out` at
`0x1000`, the domain at `0x2000`, x at `0x3000`, the peer at `0x3100`, the
working space at `0x4000`, and the stack arguments at `0x9000`. -/
def satState : State where
  gpr r := match r with
    | .a0 => 0x1000 | .a1 => 64 | .a2 => 0x2000 | .a3 => 128 | .a4 => 64 | .a5 => 0x3000 | .a6 => 1
    | .a7 => 0x3100 | _ => 0
  sp := 0x9000
  mem a := bif Nat.beq a.toNat 0x9000 then 64 else bif Nat.beq a.toNat 0x9009 then 0x40 else
    bif Nat.beq a.toNat 0x9010 then 0x20 else bif Nat.beq a.toNat 0x9011 then 0x04 else 0
  rd := [⟨0x2000, 128⟩, ⟨0x3000, 1⟩, ⟨0x3100, 64⟩, ⟨0x9000, 24⟩]
  wr := [⟨0x1000, 64⟩, ⟨0x4000, 8448⟩]

theorem ex_implies : fnContract.Implies (Spec.Ffdh.exchangeContract RISCV64.abi) where
  pre := by
    intro s h
    sig_pre [Spec.Ffdh.exchangeContract, Spec.Ffdh.exchangeSig, RISCV64.abi, RISCV64.argRegs, fnContract,
      stackArgs_three, List.getD_cons_succ, List.getD_cons_zero, Spec.Ffdh.pLenValid, Spec.Ffdh.domainLenValid,
      List.append_eq, List.filter_cons, List.filter_nil, List.map_cons, List.map_nil, List.filterMap_cons,
      List.filterMap_nil, Sig.pairFacts, Sig.conj_cons, Sig.conj_append, List.cons_append, List.nil_append,
      List.append_nil, Bool.not_true, Bool.not_false, Bool.cond_true, Bool.cond_false, Bool.or_true, Bool.or_false] at h
    sig_split h
    sig_reduce [Spec.Ffdh.exchangeContract, Spec.Ffdh.exchangeSig, RISCV64.abi, RISCV64.argRegs, fnContract,
      stackArgs_three, List.getD_cons_succ, List.getD_cons_zero, Spec.Ffdh.pLenValid, Spec.Ffdh.domainLenValid,
      List.append_eq, List.filter_cons, List.filter_nil, List.map_cons, List.map_nil, List.filterMap_cons,
      List.filterMap_nil, Sig.pairFacts, Sig.conj_cons, Sig.conj_append, List.cons_append, List.nil_append,
      List.append_nil, Bool.not_true, Bool.not_false, Bool.cond_true, Bool.cond_false, Bool.or_true, Bool.or_false]
    sig_and_intros
    sig_close
    all_goals first
      | with_reducible assumption
      | sig_disjoint_symm
      | omega
      | (sig_simp_only [Nat.mul_comm] at *
         first | with_reducible assumption | sig_disjoint_symm)
      | (simp only [Sig.pairFacts, List.filterMap_cons, List.filterMap_nil, Bool.or_true, Bool.or_false,
          Bool.cond_true, Bool.cond_false, Sig.conj_cons, List.nil_append, List.cons_append] at *
         simp_all only [stackArgs])
  post := by
    sig_implies_post [Spec.Ffdh.exchangeContract, Spec.Ffdh.exchangeSig, RISCV64.abi, RISCV64.argRegs, fnContract,
      stackArgs_three, List.getD_cons_succ, List.getD_cons_zero]
  pub := by
    sig_implies_pub [Spec.Ffdh.exchangeContract, Spec.Ffdh.exchangeSig, RISCV64.abi, RISCV64.argRegs, fnContract,
      stackArgs_three, exLeak, List.getD_cons_succ, List.getD_cons_zero]
  sat := by
    sig_implies_sat [Spec.Ffdh.exchangeContract, Spec.Ffdh.exchangeSig, RISCV64.abi, RISCV64.argRegs, fnContract,
      stackArgs_three, List.append_eq, List.getD_cons_succ, List.getD_cons_zero, Sig.pairFacts,
      List.filterMap_cons, List.filterMap_nil, Bool.cond_true, Bool.cond_false, Bool.or_true, Bool.or_false,
      List.cons_append, List.nil_append, List.append_nil, Sig.conj_cons, Sig.conj_append, Spec.Ffdh.pLenValid,
      Spec.Ffdh.domainLenValid] [satState, stackArg, stackArgAddr, Mem.readW, Mem.read] using satState

end VG.Proof.Ffdh.RISCV64

/-! ## Verified -/

namespace VG.Proof.Ffdh.RISCV64

open VG VG.RISCV64

/-- A state that meets `vg_ffdh_exchange`'s contract with the stack its frame record and the copies
of its stack arguments take. -/
theorem exchangeArgsSat : ∃ s, (Spec.Ffdh.exchangeContract RISCV64.abi 48).pre s := by
  sig_implies_sat [Spec.Ffdh.exchangeContract, Spec.Ffdh.exchangeSig, RISCV64.abi, RISCV64.argRegs,
      stackArgs_three, List.append_eq, List.getD_cons_succ, List.getD_cons_zero, Sig.pairFacts,
      List.filterMap_cons, List.filterMap_nil, Bool.cond_true, Bool.cond_false, Bool.or_true, Bool.or_false,
      List.cons_append, List.nil_append, List.append_nil, Sig.conj_cons, Sig.conj_append, Spec.Ffdh.pLenValid,
      Spec.Ffdh.domainLenValid] [satState, stackArg, stackArgAddr, Mem.readW, Mem.read] using satState

/-- `vg_ffdh_exchange`. -/
theorem exchange_verified :
    Verified RISCV64.target Impl.Ffdh.RISCV64.exchange (Spec.Ffdh.exchangeContract RISCV64.abi 0) :=
  Verified.of_correct fn_correct ex_ct ex_implies

end VG.Proof.Ffdh.RISCV64

end

/-!
# FFDH on RISC-V, without secret residue

The postconditions read the memory on return only within the outputs
(`RISCV64.Scrub.PostOut`): the checks not at all, the others the octets at
their outputs and the words at `ctx`, `used` and `state`.

Each function as emitted (`Impl.Ffdh.RISCV64.Fn`) meets its contract in
constant time and returns without secret residue (`VerifiedScrubbed`, by
`RISCV64.Scrub.verifiedScrubbedAll`). What the cleanups need of the code
(`Scrub.scrubSide`) is evaluated in one declaration (`sides`), so that the
kernel walks what the functions share once. The parameter search is generic
over the Miller–Rabin round (`Proof.Variants.MillerRabin.RISCV64`): its side
condition is evaluated with a stub of 96 bytes of stack in the round's place,
and the code with a round is that code filled (`Scrub.Fill`).
-/

@[expose] public section

namespace VG.Proof.Ffdh.RISCV64.Scrub

open VG.RISCV64 VG.RISCV64.Scrub
open VG.Proof.Rsa.RISCV64.Scrub (bytesAt_of wordsAt_of toNat_sw)
open VG.Proof.MillerRabin.RISCV64 (RoundImpl)

/-! ## Postconditions -/

theorem written_of {m₁ m₂ : Mem} {o : Addr} {n : Nat} {r : BitVec 32} {v : Option (List Byte)}
    (e : Spec.Rsa.bytesAt m₂ o n = Spec.Rsa.bytesAt m₁ o n) (h : Spec.Rsa.written m₁ o n r v) :
    Spec.Rsa.written m₂ o n r v := by
  cases v <;> simpa only [Spec.Rsa.written, e] using h

theorem parameterInitOut :
    PostOut (Proof.Ffdh.parameterInitAskedContract abi) (Spec.Ffdh.parameterInitSig.retBits 64) :=
  postOut_of_local ScrubAbi.plain fun
    | [_, _, _], m, m₁, m₂, r, _, hb, h => by
      simp only [Spec.Ffdh.parameterInitSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq, Elem.size] at hb
      change @Curry.apply (Mem → Mem → BitVec _ → Prop) [_, _, _] _ _ _ m₁ r at h
      change @Curry.apply (Mem → Mem → BitVec _ → Prop) [_, _, _] _ _ _ m₂ r
      dsimp only [Curry.apply, ArgWord.ofRaw] at h ⊢
      rw [wordsAt_of hb]
      exact h

theorem keyInitOut :
    PostOut (Spec.Ffdh.keyInitContract abi) (Spec.Ffdh.keyInitSig.retBits 64) :=
  postOut_of_local ScrubAbi.plain fun
    | [_, _], m, m₁, m₂, r, _, hb, h => by
      simp only [Spec.Ffdh.keyInitSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq, Elem.size] at hb
      change @Curry.apply (Mem → Mem → BitVec _ → Prop) [_, _] _ _ _ m₁ r at h
      change @Curry.apply (Mem → Mem → BitVec _ → Prop) [_, _] _ _ _ m₂ r
      dsimp only [Curry.apply, ArgWord.ofRaw] at h ⊢
      rw [wordsAt_of hb]
      exact h

theorem checkDomainOut (stack : Nat) (cs : List (String × List (BitVec 64)) := []) :
    PostOut (Spec.Ffdh.checkDomainContract (abi.withConsts cs) stack) (Spec.Ffdh.checkDomainSig.retBits 64) :=
  postOut_of_local (leak := some _) (ScrubAbi.consts cs) fun
    | [_, _, _, _, _], _, _, _, _, _, _, h => h

theorem checkPublicOut (stack : Nat) (cs : List (String × List (BitVec 64)) := []) :
    PostOut (Spec.Ffdh.checkPublicContract (abi.withConsts cs) stack) (Spec.Ffdh.checkPublicSig.retBits 64) :=
  postOut_of_local (leak := some _) (ScrubAbi.consts cs) fun
    | [_, _, _, _, _, _, _], _, _, _, _, _, _, h => h

theorem checkPrivateOut (stack : Nat) (cs : List (String × List (BitVec 64)) := []) :
    PostOut (Spec.Ffdh.checkPrivateContract (abi.withConsts cs) stack) (Spec.Ffdh.checkPrivateSig.retBits 64) :=
  postOut_of_local (leak := some _) (ScrubAbi.consts cs) fun
    | [_, _, _, _, _, _, _, _, _], _, _, _, _, _, _, h => h

theorem exchangeOut (stack : Nat) (cs : List (String × List (BitVec 64)) := []) :
    PostOut (Spec.Ffdh.exchangeContract (abi.withConsts cs) stack) (Spec.Ffdh.exchangeSig.retBits 64) :=
  postOut_of_local (leak := some _) (ScrubAbi.consts cs) fun
    | [out, outLen, _, _, _, _, _, _, _, _, _], m, m₁, m₂, r, _, hb, h => by
      simp only [Spec.Ffdh.exchangeSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Elem.size] at hb
      have e := bytesAt_of hb.1
      change @Curry.apply (Mem → Mem → BitVec _ → Prop) [_, _, _, _, _, _, _, _, _, _, _] _ _ _ m₁ r at h
      change @Curry.apply (Mem → Mem → BitVec _ → Prop) [_, _, _, _, _, _, _, _, _, _, _] _ _ _ m₂ r
      dsimp only [Curry.apply, ArgWord.ofRaw] at h ⊢
      exact fun hd hp => written_of (by rw [toNat_sw (ScrubAbi.consts cs)]; exact e) (h hd hp)

theorem derivePublicOut (stack : Nat) (cs : List (String × List (BitVec 64)) := []) :
    PostOut (Spec.Ffdh.derivePublicContract (abi.withConsts cs) stack) (Spec.Ffdh.derivePublicSig.retBits 64) :=
  postOut_of_local_pre (leak := some _) (ScrubAbi.consts cs) fun
    | [y, yLen, _, _, pLen, _, _, _, _], m, m₁, m₂, r, _, hp, hb, h => by
      simp only [Spec.Ffdh.derivePublicSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Elem.size] at hb
      change @Curry.apply (Mem → Prop) [_, _, _, _, _, _, _, _, _] _ _ m at hp
      change @Curry.apply (Mem → Mem → BitVec _ → Prop) [_, _, _, _, _, _, _, _, _] _ _ _ m₁ r at h
      change @Curry.apply (Mem → Mem → BitVec _ → Prop) [_, _, _, _, _, _, _, _, _] _ _ _ m₂ r
      dsimp only [Curry.apply, ArgWord.ofRaw] at hp h ⊢
      have e : ∀ X, X = yLen.toNat → Spec.Rsa.bytesAt m₂ y X = Spec.Rsa.bytesAt m₁ y X :=
        fun X hX => hX ▸ bytesAt_of hb.1
      rw [e _ (by rw [← hp.2.2.1]; exact toNat_sw (ScrubAbi.consts cs) yLen)]
      exact h

theorem generationPrecomputeOut (stack : Nat) (cs : List (String × List (BitVec 64)) := []) :
    PostOut (Spec.Ffdh.generationPrecomputeContract (abi.withConsts cs) stack)
      (Spec.Ffdh.generationPrecomputeSig.retBits 64) :=
  postOut_of_local (leak := some _) (ScrubAbi.consts cs) fun
    | [ctx, ctxLen, _, _, _, _, _], m, m₁, m₂, r, _, hb, h => by
      simp only [Spec.Ffdh.generationPrecomputeSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Elem.size] at hb
      change @Curry.apply (Mem → Mem → BitVec _ → Prop) [_, _, _, _, _, _, _] _ _ _ m₁ r at h
      change @Curry.apply (Mem → Mem → BitVec _ → Prop) [_, _, _, _, _, _, _] _ _ _ m₂ r
      dsimp only [Curry.apply, ArgWord.ofRaw] at h ⊢
      have e : ∀ X, X = ctxLen.toNat → Spec.Rsa.wordsAt m₂ ctx X = Spec.Rsa.wordsAt m₁ ctx X :=
        fun X hX => hX ▸ wordsAt_of hb.1
      rw [e _ (toNat_sw (ScrubAbi.consts cs) ctxLen)]
      exact h

theorem sievedParameterSearchOut (stack : Nat) (cs : List (String × List (BitVec 64)) := []) :
    PostOut (Proof.Ffdh.sievedParameterSearchAskedContract (abi.withConsts cs) stack)
      (Spec.Ffdh.parameterSearchSig.retBits 64) :=
  postOut_of_local (leak := some _) (ScrubAbi.consts cs) fun
    | [out, outLen, _, _, _, _, _, _, _, _], m, m₁, m₂, r, _, hb, h => by
      simp only [Spec.Ffdh.parameterSearchSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Elem.size] at hb
      change @Curry.apply (Mem → Mem → BitVec _ → Prop) [_, _, _, _, _, _, _, _, _, _] _ _ _ m₁ r at h
      change @Curry.apply (Mem → Mem → BitVec _ → Prop) [_, _, _, _, _, _, _, _, _, _] _ _ _ m₂ r
      dsimp only [Curry.apply, ArgWord.ofRaw] at h ⊢
      have e : ∀ X, X = outLen.toNat → Spec.Rsa.bytesAt m₂ out X = Spec.Rsa.bytesAt m₁ out X :=
        fun X hX => hX ▸ bytesAt_of hb.1
      rw [e _ ?hX, wordsAt_of hb.2.1, wordsAt_of hb.2.2.2.2]
      · exact h
      · exact toNat_sw (ScrubAbi.consts cs) outLen

theorem cachedKeySearchOut (stack : Nat) (cs : List (String × List (BitVec 64)) := []) :
    PostOut (Spec.Ffdh.cachedKeySearchContract (abi.withConsts cs) stack)
      (Spec.Ffdh.cachedKeySearchSig.retBits 64) :=
  postOut_of_local_pre (leak := some _) (ScrubAbi.consts cs) fun vs m m₁ m₂ r hlen hp hb h => by
    obtain ⟨x, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one (n := 14) hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨xLen, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨y, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨yLen, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨used, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    iterate 7
      obtain ⟨_, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
      replace hlen := Nat.succ.inj hlen
    obtain ⟨state, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    iterate 2
      obtain ⟨_, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
      replace hlen := Nat.succ.inj hlen
    obtain rfl := List.eq_nil_of_length_eq_zero hlen
    simp only [Spec.Ffdh.cachedKeySearchSig, Spec.Ffdh.keySearchSig, List.cons_append, List.nil_append,
      Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Elem.size] at hb
    change @Curry.apply (Mem → Prop) [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _] _ _ m at hp
    change @Curry.apply (Mem → Mem → BitVec _ → Prop) [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _] _ _ _ m₁ r at h
    change @Curry.apply (Mem → Mem → BitVec _ → Prop) [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _] _ _ _ m₂ r
    dsimp only [Curry.apply, ArgWord.ofRaw] at hp h ⊢
    have ex : ∀ X, X = xLen.toNat → Spec.Rsa.bytesAt m₂ x X = Spec.Rsa.bytesAt m₁ x X :=
      fun X hX => hX ▸ bytesAt_of hb.1
    have ey : ∀ X, X = yLen.toNat → Spec.Rsa.bytesAt m₂ y X = Spec.Rsa.bytesAt m₁ y X :=
      fun X hX => hX ▸ bytesAt_of hb.2.1
    rw [ex _ (by rw [← hp.2.2.1]; exact toNat_sw (ScrubAbi.consts cs) xLen), ey _ (by rw [← hp.2.2.2.1]; exact toNat_sw (ScrubAbi.consts cs) yLen),
      wordsAt_of hb.2.2.2.2.2.2.1, wordsAt_of hb.2.2.1]
    exact h

/-! ## The functions as emitted -/

/-- What the cleanups need of the code: of the parameter search, with a stub of 96 bytes of stack in the
place of the round. -/
theorem sides :
    scrubSide Impl.Ffdh.RISCV64.Generation.init 0 32 [] = true ∧
    scrubSide Impl.Ffdh.RISCV64.KeyGeneration.init 0 32 [] = true ∧
    scrubSide Impl.Ffdh.RISCV64.Domain.checkPublic 0 32 [] = true ∧
    scrubSide Impl.Ffdh.RISCV64.VettedValidation.code 0 32 [] = true ∧
    scrubSide Impl.Ffdh.RISCV64.exchange 0 32 [] = true ∧
    scrubSide Impl.Ffdh.RISCV64.Derive.derivePublic 0 32 [] = true ∧
    scrubSide Impl.Ffdh.RISCV64.CheckPrivate.checkPrivate 0 32 [] = true ∧
    scrubSide Impl.Ffdh.RISCV64.Cached.Precompute.code 0 32 [] = true ∧
    scrubSide Impl.Ffdh.RISCV64.Fn.cachedKeySearchBody 64 32 [] = true ∧
    (decide ((Impl.Ffdh.RISCV64.Fn.sievedParameterSearchBody "" (holeStub 96)).riscv64Depth ≤ 128) &&
      decide (128 < 2 ^ 64) && 128 % 16 == 0 &&
      tablesCall (Impl.Ffdh.RISCV64.Fn.sievedParameterSearchBody "" (holeStub 96)) [] && decide (32 ≤ 64)) = true := by
  lit_decide

theorem parameterInit_asked :
    VerifiedScrubbed target Impl.Ffdh.RISCV64.Fn.parameterInit
      (Proof.Ffdh.parameterInitAskedContract abi) 32 :=
  verifiedScrubbedAll (api := Proof.Ffdh.parameterInitAskedApi) (W := 0)
    { code := Impl.Ffdh.RISCV64.Generation.init
      verified := Proof.Ffdh.RISCV64.Generation.init_verified }
    parameterInitOut (by exact sides.1)

theorem parameterInit_scrubbed :
    VerifiedScrubbed target Impl.Ffdh.RISCV64.Fn.parameterInit (Spec.Ffdh.parameterInitContract abi) 32 :=
  Proof.Ffdh.parameterInit_imp parameterInit_asked id

theorem parameterInit_public :
    Spec.Ffdh.parameterInitOut.Of abi Impl.Ffdh.RISCV64.Fn.parameterInit (Spec.Ffdh.parameterInitContract abi) :=
  Proof.Ffdh.parameterInit_public parameterInit_asked

theorem keyInit_scrubbed :
    VerifiedScrubbed target Impl.Ffdh.RISCV64.Fn.keyInit
      (Spec.Ffdh.keyInitContract abi) 32 :=
  verifiedScrubbedAll (api := Spec.Ffdh.keyInitApi) (W := 0)
    { code := Impl.Ffdh.RISCV64.KeyGeneration.init
      verified := Proof.Ffdh.RISCV64.KeyGeneration.init_verified }
    keyInitOut (by exact sides.2.1)

theorem checkPublic_scrubbed :
    VerifiedScrubbed target Impl.Ffdh.RISCV64.Fn.checkPublic
      (Spec.Ffdh.checkPublicContract abi 16) 32 :=
  framedScrubbedAll (api := Spec.Ffdh.checkPublicApi) (W := 0)
    { code := Impl.Ffdh.RISCV64.Domain.checkPublic
      verified := Proof.Ffdh.RISCV64.Domain.checkPublic_verified }
    (checkPublicOut _) (by exact sides.2.2.1)
    (hsat := by frame_sat [0, 128, 64, 0, 64, 0, 2048] using
                  ⟨(by unfold Spec.Ffdh.pLenValid; decide), Or.inl rfl, rfl, (by unfold Spec.Rsa.scratchWords; decide)⟩)

theorem checkDomain_scrubbed :
    VerifiedScrubbed target Impl.Ffdh.RISCV64.Fn.checkDomain
      (Spec.Ffdh.checkDomainContract (abi.withConsts Impl.Ffdh.RISCV64.VettedValidation.tableConsts) 16) 32 :=
  framedScrubbedAll (api := Spec.Ffdh.checkDomainApi) (W := 0)
    { code := Impl.Ffdh.RISCV64.VettedValidation.code
      verified := Proof.Ffdh.RISCV64.VettedValidation.verified
      consts := Impl.Ffdh.RISCV64.VettedValidation.tableConsts }
    (checkDomainOut 0 Impl.Ffdh.RISCV64.VettedValidation.tableConsts) (by exact sides.2.2.2.1)
    (hsat := by frame_sat [0, 128, 64, 0, 2048]
                  tables (tablesOk_one VG.Proof.Ffdh.VettedTableFacts.tableWords_length (by decide)) using
                  ⟨(by unfold Spec.Ffdh.pLenValid; decide), Or.inl rfl, (by unfold Spec.Rsa.scratchWords; decide)⟩)

theorem exchange_scrubbed :
    VerifiedScrubbed target Impl.Ffdh.RISCV64.Fn.exchange
      (Spec.Ffdh.exchangeContract abi 48) 32 :=
  framedArgsScrubbedAll (ts := []) (Proof.Ffdh.exchange_local abi)
    (verifiedScrubbedAll (api := Spec.Ffdh.exchangeApi) (W := 0)
      { code := Impl.Ffdh.RISCV64.exchange
        verified := Proof.Ffdh.RISCV64.exchange_verified }
      (exchangeOut _) (by exact sides.2.2.2.2.1))
    (by exact sides.2.2.2.2.1) Proof.Ffdh.RISCV64.exchangeArgsSat

theorem derivePublic_scrubbed :
    VerifiedScrubbed target Impl.Ffdh.RISCV64.Fn.derivePublic
      (Spec.Ffdh.derivePublicContract abi 32) 32 :=
  framedArgsScrubbedAll (ts := []) (Proof.Ffdh.derivePublic_local abi)
    (verifiedScrubbedAll (api := Spec.Ffdh.derivePublicApi) (W := 0)
      { code := Impl.Ffdh.RISCV64.Derive.derivePublic
        verified := Proof.Ffdh.RISCV64.Derive.derivePublic_verified }
      (derivePublicOut _) (by exact sides.2.2.2.2.2.1))
    (by exact sides.2.2.2.2.2.1) Proof.Ffdh.RISCV64.Derive.derivePublicArgsSat

theorem checkPrivate_scrubbed :
    VerifiedScrubbed target Impl.Ffdh.RISCV64.Fn.checkPrivate
      (Spec.Ffdh.checkPrivateContract abi 32) 32 :=
  framedArgsScrubbedAll (ts := []) (Proof.Ffdh.checkPrivate_local abi)
    (verifiedScrubbedAll (api := Spec.Ffdh.checkPrivateApi) (W := 0)
      { code := Impl.Ffdh.RISCV64.CheckPrivate.checkPrivate
        verified := Proof.Ffdh.RISCV64.CheckPrivate.checkPrivate_verified }
      (checkPrivateOut _) (by exact sides.2.2.2.2.2.2.1))
    (by exact sides.2.2.2.2.2.2.1) Proof.Ffdh.RISCV64.CheckPrivate.checkPrivateArgsSat

theorem precompute_scrubbed :
    VerifiedScrubbed target Impl.Ffdh.RISCV64.Fn.precompute
      (Spec.Ffdh.generationPrecomputeContract (abi.withConsts Impl.Ffdh.RISCV64.VettedValidation.tableConsts) 16) 32 :=
  framedScrubbedAll (api := Spec.Ffdh.generationPrecomputeApi) (W := 0)
    { code := Impl.Ffdh.RISCV64.Cached.Precompute.code
      verified := Proof.Ffdh.RISCV64.Cached.pc_verified
      consts := Impl.Ffdh.RISCV64.VettedValidation.tableConsts }
    (generationPrecomputeOut 0 Impl.Ffdh.RISCV64.VettedValidation.tableConsts) (by exact sides.2.2.2.2.2.2.2.1)
    (hsat := by exact Proof.Ffdh.RISCV64.Cached.precompute_sat16)

theorem cachedKeySearch_scrubbed :
    VerifiedScrubbed target Impl.Ffdh.RISCV64.Fn.cachedKeySearch
      (Spec.Ffdh.cachedKeySearchContract abi 144) 32 :=
  framedArgsScrubbedAll (ts := []) (Proof.Ffdh.cachedKeySearch_local abi)
    (verifiedScrubbedAll (api := Spec.Ffdh.cachedKeySearchApi) (W := 64)
      { code := Impl.Ffdh.RISCV64.Fn.cachedKeySearchBody
        verified := Proof.Ffdh.RISCV64.Cached.SearchProof.search_verified }
      (cachedKeySearchOut _) (by exact sides.2.2.2.2.2.2.2.2.1))
    (by exact sides.2.2.2.2.2.2.2.2.1) Proof.Ffdh.RISCV64.Cached.SearchProof.keyArgsSat

/-- The parameter search with the round `round` is its code with the stub,
filled. -/
theorem sievedParameterSearch_fill {round : Prog isa} (suffix : String) (h : calleeSide round 96 = true) :
    Fill 0 [] (Impl.Ffdh.RISCV64.Fn.sievedParameterSearchBody "" (holeStub 96))
      (Impl.Ffdh.RISCV64.Fn.sievedParameterSearchBody suffix round) := by
  fill_calls

/-- `scrubSide_of_fill`, but for `noFp`, of code with a frame record. -/
theorem sideNF_of_fill {n m W rb : Nat} {N : List String} {ts₀ ts : List (String × List FnTable)}
    {a b : Prog isa} (hf : Fill n N a b)
    (ha : (decide (a.riscv64Depth ≤ m) && decide (m < 2 ^ 64) && m % 16 == 0 && tablesCall a ts₀ &&
      decide (rb ≤ 64)) = true)
    (h₀ : ∀ f ∈ tableFns ts₀, f ∈ tableFns ts) (hN : ∀ f ∈ N, f ∈ tableFns ts)
    (hW : m + n ≤ W ∧ W < 2 ^ 64 ∧ W % 16 = 0 := by decide) :
    (decide (b.riscv64Depth ≤ W) && decide (W < 2 ^ 64) && W % 16 == 0 && tablesCall b ts &&
      decide (rb ≤ 64)) = true := by
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ha
  obtain ⟨⟨⟨⟨hd, -⟩, -⟩, ht⟩, hrb⟩ := ha
  have hdb := hf.depth_le
  have ht' : tablesCall b ts = true := by
    simp only [tablesCall, List.all_eq_true, decide_eq_true_eq] at ht ⊢
    intro f hf'
    rcases hf.inames_sub f hf' with h | h
    · exact h₀ f (ht f h)
    · exact hN f h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  exact ⟨⟨⟨⟨by omega, hW.2.1⟩, hW.2.2⟩, ht'⟩, hrb⟩

/-- The search's loop, over the round `v`, writes no `s0`. -/
theorem searchLoop_noFp (v : RoundImpl) :
    noFp (.loop (Impl.Ffdh.RISCV64.Generation.Search.iteration
      (.call ("vg_ffdh_parameter_candidate_sieved" ++ v.suffix)
        (Impl.Ffdh.RISCV64.ParameterCandidate.code ("vg_ffdh_phase_run" ++ v.suffix)
          ("vg_miller_rabin_round" ++ v.suffix) v.code))) (.zero .t0) : Prog isa) = true := by
  have h : noFp (.loop (Impl.Ffdh.RISCV64.Generation.Search.iteration (.call "" (.block [])))
    (.zero .t0) : Prog isa) = true := by decide
  have hv := Proof.Ffdh.RISCV64.ParameterCandidate.code_noFp v ("vg_ffdh_phase_run" ++ v.suffix)
  simp only [noFp, Code.all, Impl.Ffdh.RISCV64.Generation.Search.iteration,
    Impl.Ffdh.RISCV64.Generation.Search.candidateRun, Bool.and_eq_true, List.all_nil, and_true]
    at h hv ⊢
  exact ⟨h.1, ⟨h.2.1.1, ⟨⟨h.2.1.2.1.1.1, h.2.1.2.1.1.2, hv⟩, h.2.1.2.1.2⟩, h.2.1.2.2⟩, h.2.2⟩

/-- The code of the search, over the round `v`, keeps the frame pointer but in its frame record's frame. -/
theorem searchBody_fpSafe (v : RoundImpl) :
    (Impl.Ffdh.RISCV64.Fn.sievedParameterSearchBody v.suffix v.code).fpSafe isa.KeepsFp isa.setsFp isa.savesFp
      false := by
  unfold Impl.Ffdh.RISCV64.Fn.sievedParameterSearchBody Impl.Ffdh.RISCV64.Generation.Search.code
    Impl.Ffdh.RISCV64.Generation.Search.search
  exact ⟨(fpSafe_of_noFp (k := Proof.Ffdh.sievedParameterSearchAskedContract abi) (by decide)).sets,
    framed_fpSafe (fpSafe_of_noFp (k := Proof.Ffdh.sievedParameterSearchAskedContract abi) (searchLoop_noFp v)).sets,
    (fpSafe_of_noFp (k := Proof.Ffdh.sievedParameterSearchAskedContract abi) (by decide)).sets⟩

theorem sievedParameterSearch_asked (v : RoundImpl) :
    VerifiedScrubbed target (Impl.Ffdh.RISCV64.Fn.sievedParameterSearch v.suffix v.code)
      (Proof.Ffdh.sievedParameterSearchAskedContract (abi.withConsts Generation.tables) 128) 32 :=
  verifiedScrubbedAllFp (api := Proof.Ffdh.sievedParameterSearchAskedApi)
    { suffix := v.suffix
      code := Impl.Ffdh.RISCV64.Fn.sievedParameterSearchBody v.suffix v.code
      verified := Proof.Ffdh.RISCV64.Generation.search_verified v }
    (sievedParameterSearchOut 128 Generation.tables)
    (sideNF_of_fill
      (sievedParameterSearch_fill v.suffix (calleeSide_of (depth_le_of_sdepth v.stack) v.icalls v.noFp))
      sides.2.2.2.2.2.2.2.2.2 (fun _ h => h) (fun _ h => absurd h List.not_mem_nil))
    (fpSafe_scrubAll_of (searchBody_fpSafe v) (Proof.Ffdh.RISCV64.Generation.search_verified v))

theorem sievedParameterSearch_scrubbed (v : RoundImpl) :
    VerifiedScrubbed target (Impl.Ffdh.RISCV64.Fn.sievedParameterSearch v.suffix v.code)
      (Spec.Ffdh.sievedParameterSearchContract (abi.withConsts Generation.tables) 128) 32 :=
  Proof.Ffdh.sievedParameterSearch_imp (sievedParameterSearch_asked v) id

theorem sievedParameterSearch_public (v : RoundImpl) :
    Spec.Ffdh.sievedParameterSearchOut.Of abi (Impl.Ffdh.RISCV64.Fn.sievedParameterSearch v.suffix v.code)
      (Spec.Ffdh.sievedParameterSearchContract (abi.withConsts Generation.tables) 128) :=
  Proof.Ffdh.sievedParameterSearch_public (sievedParameterSearch_asked v)

end VG.Proof.Ffdh.RISCV64.Scrub
