module

import VerifiedGarbage.Proof.Ecdsa.Arm.Main
import VerifiedGarbage.Proof.Ecdsa.Arm.BrainpoolP224r1.MulLit
meta import VerifiedGarbage.Proof.Ecdsa.Arm.BrainpoolP224r1.MulLit
import VerifiedGarbage.Proof.BrainpoolP224r1.Point
public import VerifiedGarbage.Proof.Framework.Arm.Taint
public import VerifiedGarbage.Proof.Ecdsa.Arm.Layout
public import VerifiedGarbage.Proof.Weierstrass.Law
public import VerifiedGarbage.Spec.Ecdsa.BrainpoolP224r1
import VerifiedGarbage.Proof.Framework.NativeTaintCore
import VerifiedGarbage.Proof.Ecdsa.Arm.BrainpoolP224r1.Lit
public import VerifiedGarbage.Impl.Ecdsa.BrainpoolP224r1.Arm
public import VerifiedGarbage.Proof.Ecdsa.Contract
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.Ecdsa.Arm.Main
meta import VerifiedGarbage.Proof.BrainpoolP224r1.Point
meta import VerifiedGarbage.Proof.Framework.Arm.Taint
meta import VerifiedGarbage.Proof.Ecdsa.Arm.Layout
meta import VerifiedGarbage.Proof.Weierstrass.Law
meta import VerifiedGarbage.Spec.Ecdsa.BrainpoolP224r1
meta import VerifiedGarbage.Proof.Ecdsa.Contract
meta import VerifiedGarbage.Proof.Framework.NativeTaintCore
meta import VerifiedGarbage.Proof.Ecdsa.Arm.BrainpoolP224r1.Lit
meta import VerifiedGarbage.Impl.Ecdsa.BrainpoolP224r1.Arm
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.Framework.Arm.NativeHintData
import VerifiedGarbage.Proof.Framework.Arm.TaintMono
meta import VerifiedGarbage.Proof.Framework.Arm.TaintMono
public import VerifiedGarbage.TCB.Arm.Target
public import VerifiedGarbage.Spec.BrainpoolP224r1
public import VerifiedGarbage.Spec.Ecdsa.Generic
public import VerifiedGarbage.Proof.Framework.PowLit
import VerifiedGarbage.Proof.Framework.GetElem
meta import VerifiedGarbage.TCB.Arm.Target
meta import VerifiedGarbage.Spec.BrainpoolP224r1
meta import VerifiedGarbage.Spec.Ecdsa.Generic
meta import VerifiedGarbage.Proof.Framework.PowLit
meta import VerifiedGarbage.Proof.Framework.GetElem
public import VerifiedGarbage.Proof.Weierstrass.Arm.MontFn
import VerifiedGarbage.Proof.Framework.Arm.Contract
meta import VerifiedGarbage.Proof.Framework.Arm.Contract
public meta import VerifiedGarbage.Proof.Weierstrass.Arm.MontFn

/-! ### `Weierstrass.Arm.MontBrainpoolP224r1`, which this module and modules that import it used -/

section

/-!
# Montgomery arithmetic modulo brainpoolP224r1's `p` and `n`, as functions, on 32-bit ARM: verified

brainpoolP224r1's moduli, in four 64-bit words, are ones the functions support
(`ModOk`), so each of their functions meets the contract of its `Api`, as
the other curves' do (`MontVerified.lean`). Apart from the other curves', so
that adding them rebuilds none of their proofs.
-/

@[expose] public section

namespace VG.Proof.Weierstrass.Arm.Mont

open VG VG.Arm VG.Impl.Weierstrass.Arm.Mont Impl.Weierstrass.Mont

theorem brainpoolp224r1p_ok : ModOk brainpoolp224r1p.k brainpoolp224r1p.m where
  n3 := by decide
  n9 := by decide
  m_lt := by decide +kernel
  inv := by decide +kernel
  red := by decide +kernel

theorem brainpoolp224r1n_ok : ModOk brainpoolp224r1n.k brainpoolp224r1n.m where
  n3 := by decide
  n9 := by decide
  m_lt := by decide +kernel
  inv := by decide +kernel
  red := by decide +kernel

end VG.Proof.Weierstrass.Arm.Mont

end

end

/-! ### `Ecdsa.Arm.BrainpoolP224r1.Contract`, which this module and modules that import it used -/

section

/-!
# ECDSA over brainpoolP224r1 on 32-bit ARM: the contract the proof is written against

The facts of `Proof.Ecdsa.Instance.signContract Spec.Ecdsa.BrainpoolP224r1.inst` for 32-bit ARM, by name:
`vg_ecdsa_brainpoolp224r1_sign(out, d, digest, k, scratch)`, with `out`, `d`, `digest`
and `k` in `r0`–`r3` and `scratch` on the stack (AAPCS), the result in `r0`
(the low word of `r1:r0`).
-/

@[expose] public section

namespace VG.Proof.Ecdsa.Arm.BrainpoolP224r1

open VG VG.Arm Spec.Weierstrass Spec.Ecdsa

/-- The signature of the arguments, as the specification computes it. -/
abbrev sig (m : Mem) (d digest k : Addr) : Option (Nat × Nat) :=
  signWith Spec.BrainpoolP224r1.curve (ofBytes (bytesAt m d 28)) (hashToInt Spec.BrainpoolP224r1.curve (bytesAt m digest 28))
    (ofBytes (bytesAt m k 28))

def signArm : Contract Arm.isa where
  pre s :=
    let out : Region := ⟨State.addr (s.gpr .r0), 56⟩
    let d : Region := ⟨State.addr (s.gpr .r1), 28⟩
    let digest : Region := ⟨State.addr (s.gpr .r2), 28⟩
    let k : Region := ⟨State.addr (s.gpr .r3), 28⟩
    let scratch : Region := ⟨State.addr (stackArg s 0), 8192⟩
    let args : Region := ⟨State.addr s.sp, 4⟩
    s.rd = [d, digest, k, args] ∧ s.wr = [out, scratch] ∧ out.Disjoint scratch ∧
      d.Disjoint scratch ∧ digest.Disjoint scratch ∧ k.Disjoint scratch ∧
      out.Disjoint args ∧ scratch.Disjoint args ∧
      (s.gpr .r0).toNat + 56 ≤ 2 ^ 32 ∧ (s.gpr .r1).toNat + 28 ≤ 2 ^ 32 ∧ (s.gpr .r2).toNat + 28 ≤ 2 ^ 32 ∧
      (s.gpr .r3).toNat + 28 ≤ 2 ^ 32 ∧ (stackArg s 0).toNat + 8192 ≤ 2 ^ 32 ∧ s.sp.toNat + 4 ≤ 2 ^ 32
  post s s' :=
    match sig s.mem (State.addr (s.gpr .r1)) (State.addr (s.gpr .r2)) (State.addr (s.gpr .r3)) with
    | some rs => BitVec.setWidth 32 (s'.gpr .r1 ++ s'.gpr .r0) = 1 ∧
      bytesAt s'.mem (State.addr (s.gpr .r0)) 56 = encode Spec.BrainpoolP224r1.curve rs
    | none => BitVec.setWidth 32 (s'.gpr .r1 ++ s'.gpr .r0) = 0 ∧
      bytesAt s'.mem (State.addr (s.gpr .r0)) 56 = List.replicate 56 0
  pub s₁ s₂ := s₁.sp = s₂.sp ∧ s₁.gpr .r0 = s₂.gpr .r0 ∧ s₁.gpr .r1 = s₂.gpr .r1 ∧
    s₁.gpr .r2 = s₂.gpr .r2 ∧ s₁.gpr .r3 = s₂.gpr .r3 ∧ stackArg s₁ 0 = stackArg s₂ 0

end VG.Proof.Ecdsa.Arm.BrainpoolP224r1

end

end

/-!
# ECDSA over brainpoolP224r1 on 32-bit ARM: `Verified`

brainpoolP224r1 is a curve the proof supports (`brainpoolp224r1_ok`, and `Law` for its group law,
which the registration file supplies: `Proof.BrainpoolP224r1.law`), so `sign_ok` gives
the contract's postcondition; `r4`–`r11` and `lr` are restored and `sp`
kept. Constant time by taint tracking: the only branches are on loop
counters, and every address is `r12` (the working space, from the stack
argument) or `lr` (`out`) plus a constant or a counter.
-/

@[expose] public section

namespace VG.Proof.Ecdsa.Arm.BrainpoolP224r1

open VG VG.Arm VG.Impl.Mont.Arm VG.Impl.Mont VG.Impl.Weierstrass.Arm VG.Impl.Weierstrass
open VG.Impl.Ecdsa.Arm
open VG.Proof.Mont.Arm VG.Proof.Mont VG.Proof.Weierstrass.Arm VG.Proof.Weierstrass Spec.Weierstrass

theorem brainpoolp224r1_nBits : Spec.Ecdsa.nBits brainpoolp224r1.C = 224 := by
  show Spec.BrainpoolP224r1.curve.n.log2 + 1 = 224
  have h1 : 223 ≤ Spec.BrainpoolP224r1.curve.n.log2 :=
    (Nat.le_log2 (by decide +kernel)).mpr (by decide +kernel)
  have h2 : Spec.BrainpoolP224r1.curve.n.log2 < 224 :=
    (Nat.log2_lt (by decide +kernel)).mpr (by decide +kernel)
  omega_using [h1, h2]

/-- No bit of a hash of `28` bytes is dropped. -/
theorem brainpoolp224r1_sh : brainpoolp224r1.sh = 0 := by
  unfold Cfg.sh
  rw [brainpoolp224r1_nBits]
  rfl

theorem brainpoolp224r1_ok : CfgOk brainpoolp224r1 where
  n0 := by decide
  n10 := by decide
  onG := Proof.BrainpoolP224r1.onCurve_G
  p_odd := by decide +kernel
  n_odd := by decide +kernel
  p_lt := by decide +kernel
  n_lt := by decide +kernel
  n_enc := by decide +kernel
  p_ge := by decide +kernel
  n_ge := by decide +kernel
  p_lt_2n := by decide +kernel
  minv_p := by decide +kernel
  minv_n := by decide +kernel
  len8 := by decide
  len_lo := by decide
  len_hi := by decide
  sh := by rw [brainpoolp224r1_sh]; decide
  fp := ⟨rfl, rfl, Mont.brainpoolp224r1p_ok, rfl⟩
  fn := ⟨rfl, rfl, Mont.brainpoolp224r1n_ok, rfl⟩
  mulNf := fun _ _ => Impl.Ecdsa.Arm.mulBrainpoolP224r1_noFrames
  pubNf := fun _ _ => Impl.Ecdsa.Arm.mulPubBrainpoolP224r1_noFrames


/-- brainpoolp224r1 with its field multiplications by `vg_brainpoolp224r1_mul_mod_<p|n>_umaal`:
what `brainpoolp224r1_ok` states. -/
theorem brainpoolp224r1u_ok : CfgOk (brainpoolp224r1With true) where
  n0 := brainpoolp224r1_ok.n0
  n10 := brainpoolp224r1_ok.n10
  onG := brainpoolp224r1_ok.onG
  p_odd := brainpoolp224r1_ok.p_odd
  n_odd := brainpoolp224r1_ok.n_odd
  p_lt := brainpoolp224r1_ok.p_lt
  n_lt := brainpoolp224r1_ok.n_lt
  n_enc := brainpoolp224r1_ok.n_enc
  p_ge := brainpoolp224r1_ok.p_ge
  n_ge := brainpoolp224r1_ok.n_ge
  p_lt_2n := brainpoolp224r1_ok.p_lt_2n
  minv_p := brainpoolp224r1_ok.minv_p
  minv_n := brainpoolp224r1_ok.minv_n
  len8 := brainpoolp224r1_ok.len8
  len_lo := brainpoolp224r1_ok.len_lo
  len_hi := brainpoolp224r1_ok.len_hi
  sh := brainpoolp224r1_ok.sh
  fp := brainpoolp224r1_ok.fp
  fn := brainpoolp224r1_ok.fn
  mulNf := fun _ _ => Impl.Ecdsa.Arm.mulBrainpoolP224r1U_noFrames
  pubNf := fun _ _ => Impl.Ecdsa.Arm.mulPubBrainpoolP224r1U_noFrames

/-- Either configuration. -/
theorem brainpoolp224r1With_ok (u : Bool) : CfgOk (brainpoolp224r1With u) := by
  cases u
  · exact brainpoolp224r1_ok
  · exact brainpoolp224r1u_ok

/-- The taint analysis starts with the register arguments public, the stack
argument too, and that word known to be the base address of `scratch`. -/
def τ₀ : VG.Arm.Taint.T :=
  { regs := .ofList [.r0, .r1, .r2, .r3], flags := false, lens := [56, 8192], argLen := 4,
    argBases := [(0, 1)] }

theorem wf₀_pre {u : Bool} {s : State} {extra : List Region} (hp : Pre (brainpoolp224r1With u) s extra) :
    VG.Arm.Taint.Wf τ₀ s := by
  refine ⟨fun _ => ⟨by simp [hp.wr, τ₀, brainpoolp224r1With, show Spec.BrainpoolP224r1.curve.len = 28 from rfl], ?_, ?_⟩,
    fun _ h => (List.not_mem_nil h).elim, fun _ => ⟨hp.sp_fit, ?_⟩, ?_⟩
  · simp only [hp.wr, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq,
      List.Pairwise.nil, false_implies, implies_true, and_true]
    exact hp.out_sc
  · simp only [hp.wr, List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl)
    · simpa only [State.addr, BitVec.toNat_setWidth_of_le (by decide : 32 ≤ 64)] using hp.out_fit
    · simpa only [State.addr, BitVec.toNat_setWidth_of_le (by decide : 32 ≤ 64)] using hp.sc_fit
  · simp only [hp.wr, List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl)
    · exact hp.out_args.symm
    · exact hp.sc_args.symm
  · intro p hm
    simp only [τ₀, List.mem_singleton] at hm
    subst hm
    refine ⟨by decide, ?_⟩
    simp only [VG.Arm.Taint.region, hp.wr]
    rfl

theorem argByte_eq (s : State) (k : Nat) :
    VG.Arm.Taint.argByte s k = stackArgAddr s 0 + BitVec.ofNat 64 k := by
  simp [VG.Arm.Taint.argByte, stackArgAddr]

theorem agree₀ {u : Bool} {s t : State} {extraS extraT : List Region}
    (hs : Pre (brainpoolp224r1With u) s extraS) (ht : Pre (brainpoolp224r1With u) t extraT) (pub : signArm.pub s t) :
    VG.Arm.Taint.Agree τ₀ s t := by
  obtain ⟨hsp, h0, h1, h2, h3, ha⟩ := pub
  refine ⟨⟨fun r hr => ?_, fun h => nomatch h⟩, fun _ => ?_, wf₀_pre hs, wf₀_pre ht,
    fun _ h => (List.not_mem_nil h).elim, fun _ h => (List.not_mem_nil h).elim,
    fun _ => hsp, fun k hk => ?_⟩
  · simp only [τ₀, RegSet.mem_ofList, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  · rw [hs.wr, ht.wr]; simp only [outR, scR, ptr, scPtr, h0, ha]
  · rw [argByte_eq, argByte_eq, Mem.readW_byte s.mem _ hk, Mem.readW_byte t.mem _ hk]
    exact congrArg (fun v : BitVec 32 => v.extractLsb' (8 * k) 8) ha

/-- `τ₀` without the regions, which the code's timing does not need (no address or branch is
read back from memory): the analysis from it does not track the public bytes of `scratch`. -/
def τ₁ : VG.Arm.Taint.T := { regs := .ofList [.r0, .r1, .r2, .r3], flags := false, argLen := 4 }

/-- `τ₁` says no more than `τ₀`. -/
theorem agree₁ {s t : State} (h : VG.Arm.Taint.Agree τ₀ s t) : VG.Arm.Taint.Agree τ₁ s t :=
  VG.Arm.Taint.leS_sound (σ := τ₀) ⟨RegSet.subset_refl _, id, .inr ⟨rfl, rfl⟩,
    fun _ h => (List.not_mem_nil h).elim, fun _ h => (List.not_mem_nil h).elim, .inl rfl,
    fun _ h => (List.not_mem_nil h).elim⟩ h

end VG.Proof.Ecdsa.Arm.BrainpoolP224r1
