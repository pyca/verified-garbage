module

import VerifiedGarbage.Proof.Framework.AArch64.FramedArgs
import VerifiedGarbage.Proof.Framework.AArch64.Recorded
import VerifiedGarbage.Proof.RsaPkcs1Sig.Local
public import VerifiedGarbage.Impl.RsaPkcs1Sig.AArch64.Fn
public import VerifiedGarbage.Proof.Framework.AArch64.SideFillT
public import VerifiedGarbage.Proof.Rsa.AArch64.Scrub
public import VerifiedGarbage.Proof.Rsa.PreKey
public import VerifiedGarbage.Proof.RsaPkcs1Sig.AArch64.Callees
public import VerifiedGarbage.Proof.RsaPkcs1Sig.AArch64.PrecomputedCorrect
public import VerifiedGarbage.Proof.RsaPkcs1Sig.AArch64.RecPcTail
public import VerifiedGarbage.Proof.RsaPkcs1Sig.AArch64.RecoverCorrect
public import VerifiedGarbage.Proof.RsaPkcs1Sig.AArch64.SignCT
public import VerifiedGarbage.Proof.RsaPkcs1Sig.AArch64.Two
public import VerifiedGarbage.Proof.RsaPkcs1Sig.AArch64.VerifyCall
public import VerifiedGarbage.TCB.Registration
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Rsa.BytesFrame
import VerifiedGarbage.Proof.RsaPkcs1Sig.AArch64.VerifyCorrect
import VerifiedGarbage.Proof.RsaPkcs1Sig.AArch64.VerifyFrame
import VerifiedGarbage.Proof.RsaPkcs1Sig.AArch64.Wp
import VerifiedGarbage.Proof.RsaPkcs1Sig.Mem
meta import VerifiedGarbage.Proof.Framework.Block
meta import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.Rsa.PreKey
meta import VerifiedGarbage.Proof.RsaPkcs1Sig.AArch64.PrecomputedCorrect
meta import VerifiedGarbage.Proof.RsaPkcs1Sig.AArch64.RecPcTail
meta import VerifiedGarbage.Proof.RsaPkcs1Sig.AArch64.RecoverCorrect
meta import VerifiedGarbage.Proof.RsaPkcs1Sig.AArch64.SignCT
meta import VerifiedGarbage.Proof.RsaPkcs1Sig.AArch64.Two
meta import VerifiedGarbage.Proof.RsaPkcs1Sig.AArch64.VerifyCall
meta import VerifiedGarbage.Proof.RsaPkcs1Sig.AArch64.VerifyCorrect
meta import VerifiedGarbage.Proof.RsaPkcs1Sig.AArch64.VerifyFrame
meta import VerifiedGarbage.Proof.RsaPkcs1Sig.AArch64.Wp
meta import VerifiedGarbage.Proof.RsaPkcs1Sig.Mem

/-!
# `vg_rsa_pkcs1_recover_precomputed` on AArch64: correctness

As `vg_rsa_pkcs1_recover`'s (`Rec.code_ok`), with the call of the
precomputed public operation (`callP_ok`) and the masked release
(`afterPub_ok`): the calling convention whatever `pre` holds, and
recovery's result if it holds the modulus' values.
-/

@[expose] public section

namespace VG.Proof.RsaPkcs1Sig.AArch64.RecPc

open VG VG.AArch64 VG.Impl.RsaPkcs1Sig.AArch64.RecoverPrecomputed
open VG.Impl.RsaPkcs1Sig.AArch64.Verify (frameBytes)
open VG.Proof.RsaPkcs1Sig.AArch64.Ver (stk)
open VG.Proof.RsaPkcs1Sig.AArch64 (PdChecked)
open VG.Proof.RsaPkcs1Sig.AArch64.Pc (stackArgs_five)

/-- What `vg_rsa_pkcs1_recover_precomputed` returns and writes if `pre`
holds the modulus' values, and the calling convention. -/
def Post (s s' : State) : Prop :=
  abiPreserved s s' ∧ (Consistent s → ∀ h, Spec.RsaPkcs1Sig.Hash.ofId ((s.gpr .x6).setWidth 32).toNat = some h →
    Spec.Rsa.written s'.mem (s.gpr .x0) (s.gpr .x1).toNat ((s'.gpr .x0).setWidth 32)
      (Spec.RsaPkcs1Sig.recover (Spec.Rsa.bytesAt s.mem (s.gpr .x2) (s.gpr .x3).toNat)
        (Spec.Rsa.bytesAt s.mem (s.gpr .x4) (s.gpr .x5).toNat) h
        (Spec.Rsa.bytesAt s.mem (s.gpr .x7) (stackArg s 0).toNat)))

theorem code_ok (c : PdChecked) {s : State} (hp : PrePR c.stack s) :
    WP isa (code c.name c.code) s (Post s) := by
  have hv := hp.r
  obtain ⟨h, hh, hol⟩ := hv.hh
  have hof : ∀ h', Spec.RsaPkcs1Sig.Hash.ofId ((s.gpr .x6).setWidth 32).toNat = some h' → h' = h :=
    fun h' e => Option.some.inj (e.symm.trans hh)
  unfold code
  refine WP.seq (WP.mono (Rec.lenCheck_ok hv) fun t₁ ⟨o₁, e₁⟩ => ?_)
  have hne := Rec.eval_len e₁
  by_cases hsig : stackArg s 0 = s.gpr .x3
  · refine WP.ite false (by rw [hne]; simp [hsig]) (by simp) fun _ => ?_
    refine WP.alloc (by decide) (by rw [o₁.sp]; have := hv.sp1; unfold stk at this; omega_using [this]) ?_
    unfold body
    refine WP.seq (WP.mono (pubArgs_okP hp (by simp [allocated, o₁.sp]) (by simp [allocated, o₁.rd])
      (by simp [allocated, o₁.sp, o₁.wr]) (by simp [allocated, o₁.mem]) (fun r hr => by
        simp only [allocated]; exact o₁.gpr r (by simpa using hr)) (fun r hr => o₁.vcs r hr))
      fun t₂ h₂ => ?_)
    refine WP.seq (WP.mono (callP_ok c hp h₂ hsig) fun t₃ h₃ => ?_)
    refine WP.seq (WP.mono (afterPub_ok hv hh hol h₃) fun t₄ ⟨m₄, r₄⟩ => ?_)
    refine WP.mono (Rec.restore_ok m₄) fun w ⟨habi, hx0, hmem⟩ mm uu fl =>
      ⟨⟨habi.1, habi.2.1, habi.2.2⟩, fun hq h' e => ?_⟩
    -- The output lies apart from the frame, whose bytes the `free` loses.
    rw [o₁.sp] at fl
    refine Proof.Rsa.written_of_bytesAt (m := (freed frameBytes w).mem) (List.map_congr_left fun i hi =>
      lost_byte (R := ⟨s.gpr .x0, (s.gpr .x1).toNat⟩) fl
        (hv.ko.symm.sub_right (Offset.sub_below s.sp (by unfold stk; omega_arith) (by unfold stk; omega_arith)))
        (List.mem_range.mp hi)) ?_
    show Spec.Rsa.written (freed frameBytes w).mem _ _ (((freed frameBytes w).gpr .x0).setWidth 32) _
    rw [hof h' e, Rec.recover_eq h hsig, hx0, hmem]; exact r₄ hq
  · refine WP.ite true (by rw [hne]; simp [hsig]) (fun _ => WP.mono (Rec.zeroArgs_ok hv o₁) fun w ⟨o, r⟩ =>
      ⟨⟨fun r hr => ?_, ?_, fun r hr => ?_⟩, fun _ h' _ => ?_⟩) (by simp)
    · have h8 : r ∉ [Reg.x8, .x14, .x13, .x15, .x13, .x14, .x0] := by
        simp only [preserved, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> decide
      exact o.gpr r h8
    · rw [o.sp]
    · rw [o.vcs r hr]
    · rw [Rec.recover_none h' hsig]; exact r

theorem code_correct (c : PdChecked) (s : State)
    (h : (Spec.RsaPkcs1Sig.recoverPrecomputedContract abi (stk c.stack)).pre s) :
    ∃ t s', Exec isa (code c.name c.code) s t s' ∧ abiPreserved s s' ∧
      (Spec.RsaPkcs1Sig.recoverPrecomputedContract abi (stk c.stack)).post s s' := by
  obtain ⟨t, s', he, habi, hr⟩ := code_ok c (prePR_of h)
  refine ⟨t, s', he, habi, ?_⟩
  sig_post [Spec.RsaPkcs1Sig.recoverPrecomputedContract, Spec.RsaPkcs1Sig.recoverPrecomputedSig, abi, argRegs,
    stackArgs_five, List.append_eq]
  exact hr

end VG.Proof.RsaPkcs1Sig.AArch64.RecPc

end

/-!
# `vg_rsa_pkcs1_sign` on AArch64: `Verified`

The shared contract (`Spec.RsaPkcs1Sig.signContract`, with the stack of the
frame and the callee, `stk`) from correctness (`code_ok`), constant time
(`code_ct`) and a state meeting the precondition (`sat`).
-/

@[expose] public section

namespace VG.Proof.RsaPkcs1Sig.AArch64.Sgn

open VG VG.AArch64 VG.Impl.RsaPkcs1Sig.AArch64.Sign
open VG.Proof.RsaPkcs1Sig (bytesAt_length)

theorem sigOut_eq (s : State) :
    sigOut s = Spec.RsaPkcs1Sig.signId (Spec.Rsa.bytesAt s.mem (s.gpr .x2) (s.gpr .x3).toNat)
      (Spec.Rsa.bytesAt s.mem (s.gpr .x4) (s.gpr .x5).toNat)
      (Spec.Rsa.bytesAt s.mem (stackArg s 1) (stackArg s 2).toNat)
      (Spec.Rsa.bytesAt s.mem (stackArg s 3) (stackArg s 4).toNat)
      (Spec.Rsa.bytesAt s.mem (stackArg s 5) (stackArg s 2).toNat)
      (Spec.Rsa.bytesAt s.mem (stackArg s 7) (stackArg s 4).toNat)
      (Spec.Rsa.bytesAt s.mem (stackArg s 9) (stackArg s 2).toNat) ((s.gpr .x6).setWidth 32).toNat
      (Spec.Rsa.bytesAt s.mem (s.gpr .x7) (stackArg s 0).toNat) := by
  rw [signId_eq, bytesAt_length]
  rfl

theorem code_correct (c : PrivChecked) (s : State)
    (h : (Spec.RsaPkcs1Sig.signContract abi (stk c.stack)).pre s) :
    ∃ t s', Exec isa (code c.name c.code) s t s' ∧ abiPreserved s s' ∧
      (Spec.RsaPkcs1Sig.signContract abi (stk c.stack)).post s s' := by
  obtain ⟨t, s', he, habi, hr⟩ := code_ok c (preS_of h)
  refine ⟨t, s', he, habi, ?_⟩
  sig_post [Spec.RsaPkcs1Sig.signContract, Spec.RsaPkcs1Sig.signSig, abi, argRegs, stackArgs_thirteen,
    List.append_eq]
  rw [← sigOut_eq]
  exact hr

theorem code_constantTime (c : PrivChecked) :
    ConstantTime isa (Spec.RsaPkcs1Sig.signContract abi (stk c.stack)).pre
      (Spec.RsaPkcs1Sig.signContract abi (stk c.stack)).pub (code c.name c.code) :=
  RelCT.constantTime ((code_ct c).mono (fun s₁ _ ⟨h₁, h₂, hp⟩ =>
    ⟨s₁, ⟨preS_of h₁, PubS.refl s₁, trivial⟩, preS_of h₂, pubS_of hp, trivial⟩) fun _ _ h => h)

/-- A state meeting the precondition: a 512-bit modulus, one-byte `e`, hash
value and key parts, a working space of 1056 words, and the stack pointer at
`2^40`, far above them. -/
def satState : State where
  gpr r := match r with
    | .x0 => 0x5000 | .x1 => 64 | .x2 => 0x1000 | .x3 => 64 | .x4 => 0x2000 | .x5 => 1 | .x7 => 0x3000
    | _ => 0
  sp := 0x10000000000
  mem a := bif Nat.beq a.toNat 0x10000000060 then 0x20
    else bif Nat.beq a.toNat 0x10000000000 then 1 else bif Nat.beq a.toNat 0x10000000009 then 0x60
    else bif Nat.beq a.toNat 0x10000000010 then 1 else bif Nat.beq a.toNat 0x10000000019 then 0x70
    else bif Nat.beq a.toNat 0x10000000020 then 1 else bif Nat.beq a.toNat 0x10000000029 then 0x80
    else bif Nat.beq a.toNat 0x10000000030 then 1 else bif Nat.beq a.toNat 0x10000000039 then 0x90
    else bif Nat.beq a.toNat 0x10000000040 then 1 else bif Nat.beq a.toNat 0x10000000049 then 0xA0
    else bif Nat.beq a.toNat 0x10000000050 then 1 else bif Nat.beq a.toNat 0x1000000005A then 1
    else bif Nat.beq a.toNat 0x10000000061 then 4 else 0
  rd := [⟨0x1000, 64⟩, ⟨0x2000, 1⟩, ⟨0x3000, 1⟩, ⟨0x6000, 1⟩, ⟨0x7000, 1⟩, ⟨0x8000, 1⟩, ⟨0x9000, 1⟩,
    ⟨0xA000, 1⟩, ⟨0x10000000000, 104⟩]
  wr := [⟨0x5000, 64⟩, ⟨0x10000, 8448⟩]

theorem sat_args : stackArg satState 0 = 1 ∧ stackArg satState 1 = 0x6000 ∧ stackArg satState 2 = 1 ∧
    stackArg satState 3 = 0x7000 ∧ stackArg satState 4 = 1 ∧ stackArg satState 5 = 0x8000 ∧
    stackArg satState 6 = 1 ∧ stackArg satState 7 = 0x9000 ∧ stackArg satState 8 = 1 ∧
    stackArg satState 9 = 0xA000 ∧ stackArg satState 10 = 1 ∧ stackArg satState 11 = 0x10000 ∧
    stackArg satState 12 = 1056 := by
  decide

theorem sat (K : Nat) (hK : K ≤ 2 ^ 20) : ∃ s, (Spec.RsaPkcs1Sig.signContract abi (stk K)).pre s := by
  refine ⟨satState, ?_⟩
  have e : stk K = (frameBytes + K - 1) + 1 := by unfold stk frameBytes; omega_using []
  rw [e]
  sig_pre [Spec.RsaPkcs1Sig.signContract, Spec.RsaPkcs1Sig.signSig, abi, argRegs, stackArgs_thirteen,
    List.append_eq]
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ := sat_args
  have hS : frameBytes + K - 1 + 1 = 1152 + K := by unfold frameBytes; omega_using []
  have hsp : (0x10000000000 : BitVec 64).toNat = 2 ^ 40 := by decide
  have hkb : ((0x10000000000 : BitVec 64) - BitVec.ofNat 64 (1152 + K)).toNat = 2 ^ 40 - (1152 + K) := by
    rw [BitVec.toNat_sub, hsp, BitVec.toNat_ofNat]; omega_using [hK]
  have ha : stackArgAddr satState 0 = 0x10000000000 := by decide
  simp only [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, hS, ha]
  have kd : ∀ (b : BitVec 64) (n : Nat), b.toNat + n ≤ 2 ^ 20 →
      Region.Disjoint ⟨0x10000000000 - BitVec.ofNat 64 (1152 + K), 1152 + K⟩ ⟨b, n⟩ := fun b n h =>
    Region.disjoint_of_le (.inr (by dsimp only; rw [hkb]; omega_using [hK, h])) (by dsimp only; rw [hkb]; omega_using [hK])
      (by dsimp only; omega_using [h])
  refine ⟨by rw [hsp]; omega_using [hK], by decide, by decide, by decide, ?_⟩
  refine ⟨Region.disjoint_of_sep (by decide), Region.disjoint_of_sep (by decide), Region.disjoint_of_sep (by decide), Region.disjoint_of_sep (by decide), Region.disjoint_of_sep (by decide), Region.disjoint_of_sep (by decide),
    Region.disjoint_of_sep (by decide), Region.disjoint_of_sep (by decide), Region.disjoint_of_sep (by decide), Region.disjoint_of_sep (by decide), ?_⟩
  refine ⟨Region.disjoint_of_sep (by decide), Region.disjoint_of_sep (by decide), Region.disjoint_of_sep (by decide), Region.disjoint_of_sep (by decide), Region.disjoint_of_sep (by decide), Region.disjoint_of_sep (by decide),
    Region.disjoint_of_sep (by decide), Region.disjoint_of_sep (by decide), Region.disjoint_of_sep (by decide), ?_⟩
  refine ⟨kd _ _ (by decide), kd _ _ (by decide), kd _ _ (by decide), kd _ _ (by decide), kd _ _ (by decide),
    kd _ _ (by decide), kd _ _ (by decide), kd _ _ (by decide), kd _ _ (by decide), kd _ _ (by decide), ?_⟩
  refine ⟨Region.disjoint_of_le (.inl (by dsimp only; rw [hkb, hsp]; omega_using [hK]))
      (by dsimp only; rw [hkb]; omega_using [hK]) (by dsimp only; rw [hsp]; omega_using []), ?_⟩
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, ?_⟩
  exact ⟨⟨by decide, by decide⟩, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide⟩

theorem code_verified (c : PrivChecked) :
    Verified AArch64.target (code c.name c.code) (Spec.RsaPkcs1Sig.signContract abi (stk c.stack)) :=
  ⟨code_correct c, code_constantTime c, sat c.stack c.le⟩

end VG.Proof.RsaPkcs1Sig.AArch64.Sgn

end

/-!
# `vg_rsa_pkcs1_verify` on AArch64: constant time
-/

@[expose] public section

namespace VG.Proof.RsaPkcs1Sig.AArch64.Ver

open VG VG.AArch64 VG.Impl.RsaPkcs1Sig.AArch64.Verify
open VG.Impl.RsaPkcs1Sig.AArch64 (encode compare)
open VG.Proof.RsaPkcs1Sig.AArch64 (Two Pins two_taint two_post two_map two_ite two_alloc)
open VG.Proof.MlKem.AArch64 (Only)

/-! ## The taint checks -/

section
variable {α : Type} {Φ : α → State → Prop}

theorem lenCheck_taint (h : Pins Φ []) : RelCT isa (Two Φ) (.block lenCheck) fun _ _ => True :=
  two_taint [] h (by taint_decide)

theorem ret0_taint (h : Pins Φ []) : RelCT isa (Two Φ) ret0 fun _ _ => True :=
  two_taint [] h (by taint_decide)

theorem restore_taint (h : Pins Φ []) : RelCT isa (Two Φ) (.block restore) fun _ _ => True :=
  two_taint [] h (by taint_decide)

end

/-! ## The public data -/

/-- The public data of an entry state `s` is the anchor `a`'s: the
pointers and lengths, `hash`, and the bytes of `n`, `e`, the hash value and
the signature. -/
structure PubV (a s : State) : Prop where
  sp : s.sp = a.sp
  g : ∀ r ∈ [Reg.x0, .x1, .x2, .x3, .x5, .x6, .x7], s.gpr r = a.gpr r
  h4 : (s.gpr .x4).setWidth 32 = (a.gpr .x4).setWidth 32
  args : ∀ i < 3, stackArg s i = stackArg a i
  bn : Spec.Rsa.bytesAt s.mem (s.gpr .x0) (s.gpr .x1).toNat = Spec.Rsa.bytesAt a.mem (a.gpr .x0) (a.gpr .x1).toNat
  be : Spec.Rsa.bytesAt s.mem (s.gpr .x2) (s.gpr .x3).toNat = Spec.Rsa.bytesAt a.mem (a.gpr .x2) (a.gpr .x3).toNat
  bd : Spec.Rsa.bytesAt s.mem (s.gpr .x5) (s.gpr .x6).toNat = Spec.Rsa.bytesAt a.mem (a.gpr .x5) (a.gpr .x6).toNat
  bg : Spec.Rsa.bytesAt s.mem (s.gpr .x7) (stackArg s 0).toNat =
    Spec.Rsa.bytesAt a.mem (a.gpr .x7) (stackArg a 0).toNat

theorem PubV.refl (s : State) : PubV s s :=
  ⟨rfl, fun _ _ => rfl, rfl, fun _ _ => rfl, rfl, rfl, rfl, rfl⟩

theorem leak_eq4 {a b c d a' b' c' d' : List Byte} (ha : a.length = a'.length) (hb : b.length = b'.length)
    (hc : c.length = c'.length)
    (h : (a ++ b ++ c ++ d).map (·.toNat) = (a' ++ b' ++ c' ++ d').map (·.toNat)) :
    a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
  have hi : a ++ b ++ c ++ d = a' ++ b' ++ c' ++ d' :=
    (List.map_inj_right (fun _ _ h => BitVec.toNat_inj.1 h)).1 h
  obtain ⟨h₁, rfl⟩ := List.append_inj hi (by simp [ha, hb, hc])
  obtain ⟨h₂, rfl⟩ := List.append_inj h₁ (by simp [ha, hb])
  obtain ⟨rfl, rfl⟩ := List.append_inj h₂ ha
  exact ⟨rfl, rfl, rfl, rfl⟩

end VG.Proof.RsaPkcs1Sig.AArch64.Ver

end

/-! ### `RsaPkcs1Sig.AArch64.RecoverCT`, which only this module used -/

section

/-!
# `vg_rsa_pkcs1_recover` on AArch64: constant time

Everything the function reads is public, but the taint analysis cannot see
it of the bytes it loads: the branches on the call's result, on `encode`'s
and on `compare`'s are pinned by correctness (`two_ite`), and the code
between them is checked by the taint analysis (`two_taint`).
-/

@[expose] public section

namespace VG.Proof.RsaPkcs1Sig.AArch64.Rec

open VG VG.AArch64 VG.Impl.RsaPkcs1Sig.AArch64.Recover
open VG.Impl.RsaPkcs1Sig.AArch64 (encode compare)
open VG.Impl.RsaPkcs1Sig.AArch64.Verify (frameBytes oEM1 oEM2 restore)
open VG.Proof.RsaPkcs1Sig.AArch64 (Two Pins two_taint two_post two_map two_ite two_alloc)
open VG.Proof.RsaPkcs1Sig.AArch64.Ver (stackArgs_three fb eval_zero' leak_eq4)
open VG.Proof.MlKem.AArch64 (Only eval_nonzero)
open VG.Proof.RsaPkcs1Sig (bytesAt_length)

/-! ## The taint checks -/

section
variable {α : Type} {Φ : α → State → Prop}

theorem lenCheck_taint (h : Pins Φ []) : RelCT isa (Two Φ) (.block lenCheck) fun _ _ => True :=
  two_taint [] h (by taint_decide)

theorem zeroArgs_taint (h : Pins Φ [.x0, .x1]) : RelCT isa (Two Φ) zeroArgs fun _ _ => True :=
  two_taint [.x0, .x1] h (by taint_decide)

theorem restore_taint (h : Pins Φ []) : RelCT isa (Two Φ) (.block restore) fun _ _ => True :=
  two_taint [] h (by taint_decide)

theorem zeroKept_taint (h : Pins Φ [.x19, .x20]) : RelCT isa (Two Φ) zeroKept fun _ _ => True :=
  two_taint [.x19, .x20] h (by taint_decide)

theorem encode_taint (h : Pins Φ [.x8, .x9, .x10, .x11, .x12]) : RelCT isa (Two Φ) encode fun _ _ => True :=
  two_taint [.x8, .x9, .x10, .x11, .x12] h (by taint_decide)

end

/-! ## The public data -/

/-- The public data of an entry state `s` is the anchor `a`'s: the
pointers and lengths, `hash`, and the bytes of `n`, `e` and the signature. -/
structure PubR (a s : State) : Prop where
  sp : s.sp = a.sp
  g : ∀ r ∈ [Reg.x0, .x1, .x2, .x3, .x4, .x5, .x7], s.gpr r = a.gpr r
  h6 : (s.gpr .x6).setWidth 32 = (a.gpr .x6).setWidth 32
  args : ∀ i < 3, stackArg s i = stackArg a i
  bn : Spec.Rsa.bytesAt s.mem (s.gpr .x2) (s.gpr .x3).toNat = Spec.Rsa.bytesAt a.mem (a.gpr .x2) (a.gpr .x3).toNat
  be : Spec.Rsa.bytesAt s.mem (s.gpr .x4) (s.gpr .x5).toNat = Spec.Rsa.bytesAt a.mem (a.gpr .x4) (a.gpr .x5).toNat
  bg : Spec.Rsa.bytesAt s.mem (s.gpr .x7) (stackArg s 0).toNat =
    Spec.Rsa.bytesAt a.mem (a.gpr .x7) (stackArg a 0).toNat

theorem PubR.refl (s : State) : PubR s s :=
  ⟨rfl, fun _ _ => rfl, rfl, fun _ _ => rfl, rfl, rfl, rfl⟩

theorem leak_eq3 {a b c a' b' c' : List Byte} (ha : a.length = a'.length) (hb : b.length = b'.length)
    (h : (a ++ b ++ c).map (·.toNat) = (a' ++ b' ++ c').map (·.toNat)) : a = a' ∧ b = b' ∧ c = c' := by
  have hi : a ++ b ++ c = a' ++ b' ++ c' := (List.map_inj_right (fun _ _ h => BitVec.toNat_inj.1 h)).1 h
  obtain ⟨h₁, rfl⟩ := List.append_inj hi (by simp [ha, hb])
  obtain ⟨rfl, rfl⟩ := List.append_inj h₁ ha
  exact ⟨rfl, rfl, rfl⟩

/-! ## The points of the code -/

/-- An entry state with the anchor's public data. -/
def E (K : Nat) (a s : State) : Prop := PreR K s ∧ PubR a s

theorem E.fb {K : Nat} {a s : State} (h : E K a s) : fb s = fb a := by
  show s.sp - _ = a.sp - _; rw [h.2.sp]

theorem E.gpr {K : Nat} {a s : State} (h : E K a s) {r : Reg} (hr : r ∈ [Reg.x0, .x1, .x2, .x3, .x4, .x5, .x7]) :
    s.gpr r = a.gpr r := h.2.g r hr

theorem E.valA {K : Nat} {a s : State} (h : E K a s) : valA s = valA a := by
  show Ver.fb s + _ = Ver.fb a + _; rw [h.fb, h.gpr (r := .x3) (by decide), h.gpr (r := .x1) (by decide)]

theorem pins_sub {α : Type} {Φ : α → State → Prop} {rs rs' : List Reg} (h : Pins Φ rs)
    (hs : ∀ r ∈ rs', r ∈ rs := by decide) : Pins Φ rs' := fun a s₁ s₂ h₁ h₂ =>
  ⟨(h a s₁ s₂ h₁ h₂).1, fun r hr => (h a s₁ s₂ h₁ h₂).2 r (hs r hr)⟩

theorem pins_and {α : Type} {Φ : α → State → Prop} {P : State → Prop} {rs : List Reg} (h : Pins Φ rs) :
    Pins (fun a s => Φ a s ∧ P s) rs := fun a s₁ s₂ h₁ h₂ => h a s₁ s₂ h₁.1 h₂.1

end VG.Proof.RsaPkcs1Sig.AArch64.Rec

end

end

/-!
# `vg_rsa_pkcs1_recover_precomputed` on AArch64: `Verified`

Constant time (`code_ct`): before the call as `vg_rsa_pkcs1_recover`
(`Rec.code_ct`); the call constant time for the precomputed public
operation's contract, whose public data are `pre`'s words with `e`
(`call_ct`); after it, whatever the call left, the blocks and loops are
checked by the taint analysis from the registers `Mid` fixes, and the one
branch, on whether `encode` succeeds, depends on `hash` and `n_len` alone
(`encode_isSome`), not on `EM₁`. With correctness (`code_correct`) and a
state meeting the precondition, the function is verified against the shared
contract (`code_verified`).
-/

@[expose] public section

namespace VG.Proof.RsaPkcs1Sig.AArch64.RecPc

open VG VG.AArch64 VG.Impl.RsaPkcs1Sig.AArch64.RecoverPrecomputed
open VG.Impl.RsaPkcs1Sig.AArch64 (encode compare)
open VG.Impl.RsaPkcs1Sig.AArch64.Verify (frameBytes oEM1 oEM2 restore)
open VG.Impl.RsaPkcs1Sig.AArch64.Recover (lenCheck zeroArgs zeroKept encArgs cmpArgs)
open VG.Proof.RsaPkcs1Sig.AArch64 (Two Pins two_taint two_post two_ite two_alloc PdChecked pdCallCT)
open VG.Proof.RsaPkcs1Sig.AArch64.Ver (stk fb sR kR frame_sub0 in_frame eval_zero' bytes_of_frame)
open VG.Proof.RsaPkcs1Sig.AArch64.Rec (PreR PubR Mid AtCall AtEnc AfterEnc encRes pins_sub pins_and)
open VG.Proof.RsaPkcs1Sig.AArch64.Pc (stackArgs_five words_of_frame)
open VG.Proof.MlKem.AArch64 (Only wp_nil wp_strx eval_nonzero)
open VG.Proof.RsaPkcs1Sig.AArch64 (wp_addSp)
open VG.Proof.RsaPkcs1Sig (bytesAt_length)

/-! ## The public data -/

/-- The public data: `vg_rsa_pkcs1_recover`'s, and the precomputed values. -/
structure PubPR (a s : State) : Prop where
  r : PubR a s
  a3 : stackArg s 3 = stackArg a 3
  a4 : stackArg s 4 = stackArg a 4
  w : Spec.Rsa.wordsAt s.mem (stackArg s 3) (stackArg s 4).toNat =
    Spec.Rsa.wordsAt a.mem (stackArg a 3) (stackArg a 4).toNat

theorem PubPR.refl (s : State) : PubPR s s := ⟨PubR.refl s, rfl, rfl, rfl⟩

theorem pubPR_of {S : Nat} {s₁ s₂ : State} (h : (Spec.RsaPkcs1Sig.recoverPrecomputedContract abi S).pub s₁ s₂) :
    PubPR s₁ s₂ := by
  sig_pub [Spec.RsaPkcs1Sig.recoverPrecomputedContract, Spec.RsaPkcs1Sig.recoverPrecomputedSig, abi, argRegs,
    stackArgs_five, List.append_eq] at h
  simp only [List.getD_cons_succ, List.getD_cons_zero] at h
  obtain ⟨hsp, hl, h0, h1, h2, h3, h4, h5, h6, h7, a0, a1, a2, a3, a4⟩ := h
  obtain ⟨hb, hq⟩ := List.append_inj hl (by simp [Spec.Rsa.bytesAt, h3, h5, a0])
  have hw := (List.map_inj_right (fun _ _ h => BitVec.toNat_inj.1 h)).1 hq
  obtain ⟨hn, he, hg⟩ := Rec.leak_eq3 (by rw [bytesAt_length, bytesAt_length, h3])
    (by rw [bytesAt_length, bytesAt_length, h5]) hb
  refine ⟨⟨hsp.symm, fun r hr => ?_, h6.symm, fun i hi => ?_, hn.symm, he.symm, hg.symm⟩, a3.symm, a4.symm,
    hw.symm⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [h0.symm, h1.symm, h2.symm, h3.symm, h4.symm, h5.symm, h7.symm]
  · rcases (by omega_arith : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    exacts [a0.symm, a1.symm, a2.symm]

/-! ## The points of the code -/

/-- An entry state with the anchor's public data. -/
def E (K : Nat) (a s : State) : Prop := PrePR K s ∧ PubPR a s

theorem E.rec {K : Nat} {a s : State} (h : E K a s) : Rec.E K a s := ⟨h.1.r, h.2.r⟩

/-- `J` at a point of the code, from an entry state with the anchor `a`'s
public data and a signature of `k` bytes. -/
def At (K : Nat) (J : State → State → Prop) (a t : State) : Prop :=
  ∃ s, E K a s ∧ stackArg s 0 = s.gpr .x3 ∧ J s t

theorem pins_mid {K : Nat} {J : State → State → Prop} (hJ : ∀ s t, J s t → Mid s t) :
    Pins (At K J) [.x19, .x20, .x21, .x22] := fun a t₁ t₂ ⟨s₁, h₁, _, j₁⟩ ⟨s₂, h₂, _, j₂⟩ => by
  have m₁ := hJ _ _ j₁; have m₂ := hJ _ _ j₂
  refine ⟨by rw [m₁.sp, m₂.sp, h₁.rec.fb, h₂.rec.fb], fun r hr => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · rw [m₁.x19, m₂.x19, h₁.rec.gpr (by decide), h₂.rec.gpr (by decide)]
  · rw [m₁.x20, m₂.x20, h₁.rec.gpr (by decide), h₂.rec.gpr (by decide)]
  · rw [m₁.x21, m₂.x21, h₁.rec.gpr (by decide), h₂.rec.gpr (by decide)]
  · rw [m₁.x22, m₂.x22, h₁.2.r.h6, h₂.2.r.h6]

/-- The hash function of an entry state. -/
def hS (s : State) : Spec.RsaPkcs1Sig.Hash :=
  (Spec.RsaPkcs1Sig.Hash.ofId ((s.gpr .x6).setWidth 32).toNat).getD .md5

theorem hS_eq {K : Nat} {s : State} (hp : PreR K s) :
    Spec.RsaPkcs1Sig.Hash.ofId ((s.gpr .x6).setWidth 32).toNat = some (hS s) ∧ (s.gpr .x1).toNat = (hS s).len := by
  obtain ⟨h, e, l⟩ := hp.hh
  unfold hS; rw [e]
  exact ⟨rfl, l⟩

theorem E.hash {K : Nat} {a s : State} (h : E K a s) : hS s = hS a := by
  unfold RecPc.hS; rw [h.2.r.h6]

/-! ## The call -/

theorem call_ct (c : PdChecked) :
    RelCT isa (Two (At c.stack AtCallP)) (.call c.name c.code) fun _ _ => True := by
  refine pdCallCT c fun t₁ t₂ ⟨a, ⟨s₁, h₁, g₁, c₁⟩, ⟨s₂, h₂, g₂, c₂⟩⟩ => ⟨pdOk_of c h₁.1 c₁ g₁,
    pdOk_of c h₂.1 c₂ g₂, ?_⟩
  obtain ⟨⟨u₁, b₁, o₁⟩, x2₁, x3₁⟩ := c₁
  obtain ⟨⟨u₂, b₂, o₂⟩, x2₂, x3₂⟩ := c₂
  have e : ∀ r ∈ [Reg.x0, .x1, .x2, .x3, .x4, .x5, .x7], s₁.gpr r = s₂.gpr r :=
    fun r hr => (h₁.rec.gpr hr).trans (h₂.rec.gpr hr).symm
  have g : ∀ {t u : State}, Only [.x2, .x3] u t → ∀ r ∈ [Reg.x0, .x1, .x4, .x5, .x6, .x7],
      t.gpr r = u.gpr r := fun o r hr =>
    o.gpr r (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
                rcases hr with h | h | h | h | h | h <;> subst h <;> decide)
  have sa : ∀ {t u : State} {s : State}, Only [.x2, .x3] u t → AtCall s u → ∀ i < 2,
      stackArg t i = stackArg s (i + 1) := fun o b i hi => by
    rcases (by omega_arith : i = 0 ∨ i = 1) with rfl | rfl
    · rw [← b.a0]; simp only [stackArg, stackArgAddr, o.sp, o.mem]
    · rw [← b.a1]; simp only [stackArg, stackArgAddr, o.sp, o.mem]
  refine ⟨⟨?_, fun r hr => ?_, fun i hi => ?_⟩, ?_, ?_⟩
  · rw [o₁.sp, o₂.sp, b₁.sp, b₂.sp, h₁.rec.fb, h₂.rec.fb]
  · simp only [argRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [g o₁ .x0 (by simp), g o₂ .x0 (by simp), b₁.x0, b₂.x0, h₁.rec.fb, h₂.rec.fb]
    · rw [g o₁ .x1 (by simp), g o₂ .x1 (by simp), b₁.x1, b₂.x1, e .x3 (by decide)]
    · rw [x2₁, x2₂, h₁.2.a3, h₂.2.a3]
    · rw [x3₁, x3₂, h₁.2.a4, h₂.2.a4]
    · rw [g o₁ .x4 (by simp), g o₂ .x4 (by simp), b₁.x4, b₂.x4, e .x4 (by decide)]
    · rw [g o₁ .x5 (by simp), g o₂ .x5 (by simp), b₁.x5, b₂.x5, e .x5 (by decide)]
    · rw [g o₁ .x6 (by simp), g o₂ .x6 (by simp), b₁.x6, b₂.x6, e .x7 (by decide)]
    · rw [g o₁ .x7 (by simp), g o₂ .x7 (by simp), b₁.x7, b₂.x7, e .x3 (by decide)]
  · rw [sa o₁ b₁ i hi, sa o₂ b₂ i hi, h₁.2.r.args (i + 1) (by omega_arith), h₂.2.r.args (i + 1) (by omega_arith)]
  · have fr : ∀ {s t u : State}, PrePR c.stack s → AtCall s u → Only [.x2, .x3] u t →
        Frame [kR c.stack s, sR s] s.mem t.mem := fun hp b o => by
      rw [o.mem]
      exact b.mem.sub fun r hr => by
        rw [List.mem_singleton.mp hr]; exact ⟨_, List.mem_cons_self .., frame_sub0 c.stack _⟩
    rw [x2₁, x2₂, x3₁, x3₂, words_of_frame (fr h₁.1 b₁ o₁) h₁.1.kp h₁.1.sp h₁.1.wp,
      words_of_frame (fr h₂.1 b₂ o₂) h₂.1.kp h₂.1.sp h₂.1.wp, h₁.2.w, h₂.2.w]
  · have b : ∀ {s t u : State}, PrePR c.stack s → AtCall s u → Only [.x2, .x3] u t →
        Spec.Rsa.bytesAt t.mem (t.gpr .x4) (t.gpr .x5).toNat =
          Spec.Rsa.bytesAt s.mem (s.gpr .x4) (s.gpr .x5).toNat := fun hp b o => by
      rw [g o .x4 (by simp), g o .x5 (by simp), b.x4, b.x5, o.mem]
      exact bytes_of_frame (b.mem.sub fun r hr => by
        rw [List.mem_singleton.mp hr]; exact ⟨_, List.mem_cons_self .., frame_sub0 c.stack _⟩) hp.r.ke
        hp.r.es.symm (by have := hp.r.we; omega_arith)
    rw [b h₁.1 b₁ o₁, b h₂.1 b₂ o₂, h₁.2.r.be, h₂.2.r.be]

/-! ## After the call -/

/-- `encode`'s status depends only on the length of the hash value. -/
theorem encode_isSome {h : Spec.RsaPkcs1Sig.Hash} {H H' : List Byte} {k : Nat} (hl : H.length = H'.length) :
    (Spec.RsaPkcs1Sig.encode h H k).isSome = (Spec.RsaPkcs1Sig.encode h H' k).isSome := by
  simp only [Spec.RsaPkcs1Sig.encode, Spec.RsaPkcs1Sig.digestInfo, List.length_append, hl]
  split <;> rfl

/-- Before `encode`, `EM₁` holding some `k` bytes. -/
def JE (s u : State) : Prop := ∃ em : List Byte, em.length = (s.gpr .x3).toNat ∧ AtEnc s em u

/-- After `encode`. -/
def JF (s w : State) : Prop := ∃ em : List Byte, em.length = (s.gpr .x3).toNat ∧ AfterEnc s (hS s) em w

theorem head_ok {K : Nat} {s t : State} (hp : PreR K s) (hm : Mid s t) :
    WP isa (.block (([.addSp .x16 0, .str .x .x0 .x16 oSt] : List Instr) ++ encArgs)) t (JE s) := by
  rw [WP.block_append_iff]
  refine wp_addSp (by decide) fun t₁ o₁ e₁ => wp_strx (a := fb s + BitVec.ofNat 64 oSt) (by decide)
    (by rw [e₁, hm.sp, BitVec.add_zero]) (by rw [o₁.wr, hm.wr]; exact in_frame _ _ (by decide))
    fun t₂ m₂ => wp_nil ?_
  have mid₂ : Mid s t₂ := slot_write (hm.only o₁) (d := oSt) (by decide) (by decide) m₂
  exact WP.mono (Rec.encArgs_ok hp mid₂) fun u ⟨O, x8, x9, x10, x12, x11⟩ =>
    ⟨_, bytesAt_length _ _ _, mid₂.only O, x8, x9, x10, x12, x11, by rw [O.mem]⟩

/-- Whether `encode` fails, from the entry state. -/
def stat (s : State) : Bool :=
  (Spec.RsaPkcs1Sig.encode (hS s)
    (List.replicate ((s.gpr .x3).toNat - ((s.gpr .x3).toNat - (hS s).len)) 0) (s.gpr .x3).toNat).isNone

theorem eval_stat {s w : State} (h : JF s w) : isa.eval (.zero .x .x0) w = some (stat s) := by
  obtain ⟨em, hl, hw⟩ := h
  have hr := hw.res
  have hst : stat s = (encRes s (hS s) em).isNone := by
    unfold stat encRes
    rw [← Option.not_isSome, ← Option.not_isSome,
      encode_isSome (by rw [List.length_drop, hl, List.length_replicate])]
  rw [eval_zero', hst]
  cases he : encRes s (hS s) em with
  | none => rw [he] at hr; rw [hr]; rfl
  | some em' => rw [he] at hr; rw [hr.1]; rfl

theorem afterPub_ct {K : Nat} : RelCT isa (Two (At K fun s t => AfterCallP s t)) afterPub fun _ _ => True := by
  unfold afterPub
  refine RelCT.seq (two_post (Ψ := At K JE)
    (two_taint [] (pins_sub (pins_mid fun _ _ h => h.toMid)) (by taint_decide))
    fun a t ⟨s, h, g, ht⟩ => WP.mono (head_ok h.1.r ht.toMid) fun u hu => ⟨s, h, g, hu⟩) ?_
  refine RelCT.seq (two_post (Ψ := At K JF)
    (Rec.encode_taint fun a u₁ u₂ ⟨s₁, h₁, _, em₁, _, j₁⟩ ⟨s₂, h₂, _, em₂, _, j₂⟩ =>
      ⟨by rw [j₁.mid.sp, j₂.mid.sp, h₁.rec.fb, h₂.rec.fb], fun r hr => ?_⟩)
    fun a u ⟨s, h, g, em, hl, hu⟩ => WP.mono (Rec.enc_ok h.1.r (hS_eq h.1.r).1 (hS_eq h.1.r).2 hu)
      fun w hw => ⟨s, h, g, em, hl, hw.1⟩) ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · rw [j₁.x8, j₂.x8, h₁.rec.fb, h₂.rec.fb]
    · rw [j₁.x9, j₂.x9, h₁.rec.gpr (r := .x3) (by decide), h₂.rec.gpr (r := .x3) (by decide)]
    · rw [j₁.x10, j₂.x10, h₁.2.r.h6, h₂.2.r.h6]
    · rw [j₁.x11, j₂.x11, h₁.rec.valA, h₂.rec.valA]
    · rw [j₁.x12, j₂.x12, h₁.rec.gpr (r := .x1) (by decide), h₂.rec.gpr (r := .x1) (by decide)]
  unfold tail
  refine two_ite (fun a w₁ w₂ ⟨s₁, h₁, _, j₁⟩ ⟨s₂, h₂, _, j₂⟩ => by
      rw [eval_stat j₁, eval_stat j₂]
      unfold stat
      rw [h₁.hash, h₂.hash, h₁.rec.gpr (r := .x3) (by decide), h₂.rec.gpr (r := .x3) (by decide)])
    (Rec.zeroKept_taint (pins_and (pins_sub (pins_mid fun _ _ ⟨_, _, h⟩ => h.mid))))
    (two_taint [.x19, .x20, .x21] (pins_and (pins_sub (pins_mid fun _ _ ⟨_, _, h⟩ => h.mid))) (by taint_decide))

/-! ## The whole function -/

theorem pubArgs_taint {α : Type} {Φ : α → State → Prop} (h : Pins Φ []) :
    RelCT isa (Two Φ) (.block pubArgs) fun _ _ => True :=
  two_taint [] h (by taint_decide)

theorem code_ct (c : PdChecked) :
    RelCT isa (Two (E c.stack)) (code c.name c.code) fun _ _ => True := by
  unfold code
  refine RelCT.seq (two_post (Ψ := fun a t => ∃ s, E c.stack a s ∧ Only [.x8] s t ∧
      t.gpr .x8 = stackArg s 0 - s.gpr .x3)
    (Rec.lenCheck_taint fun _ _ _ h₁ h₂ => ⟨by rw [h₁.2.r.sp, h₂.2.r.sp], fun _ h => absurd h List.not_mem_nil⟩)
    fun a s h => WP.mono (Rec.lenCheck_ok h.1.r) fun t ht => ⟨s, h, ht⟩) ?_
  refine two_ite (fun a t₁ t₂ ⟨s₁, h₁, _, e₁⟩ ⟨s₂, h₂, _, e₂⟩ => by
      rw [Rec.eval_len e₁, Rec.eval_len e₂, h₁.2.r.args 0 (by decide), h₂.2.r.args 0 (by decide),
        h₁.rec.gpr (r := .x3) (by decide), h₂.rec.gpr (r := .x3) (by decide)])
    (Rec.zeroArgs_taint fun _ _ _ ⟨⟨s₁, h₁, o₁, _⟩, _⟩ ⟨⟨s₂, h₂, o₂, _⟩, _⟩ =>
      ⟨by rw [o₁.sp, o₂.sp, h₁.2.r.sp, h₂.2.r.sp], fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · rw [o₁.get .x0, o₂.get .x0, h₁.rec.gpr (by decide), h₂.rec.gpr (by decide)]
        · rw [o₁.get .x1, o₂.get .x1, h₁.rec.gpr (by decide), h₂.rec.gpr (by decide)]⟩) ?_
  refine two_alloc (R := fun _ _ => True) ?_
  unfold body
  refine RelCT.seq (two_post (Ψ := At c.stack AtCallP)
    (pubArgs_taint fun _ _ _ ⟨u₁, ⟨⟨s₁, h₁, o₁, _⟩, _⟩, e₁⟩ ⟨u₂, ⟨⟨s₂, h₂, o₂, _⟩, _⟩, e₂⟩ =>
      ⟨by rw [e₁, e₂]; simp only [allocated, o₁.sp, o₂.sp, h₁.2.r.sp, h₂.2.r.sp],
        fun _ h => absurd h List.not_mem_nil⟩) fun a u ⟨t, ⟨⟨s, h, o, e⟩, hb⟩, hu⟩ => ?_) ?_
  · have hsig : stackArg s 0 = s.gpr .x3 := by
      rw [Rec.eval_len e] at hb; simpa using hb
    subst hu
    exact WP.mono (pubArgs_okP h.1 (by simp [allocated, o.sp]) (by simp [allocated, o.rd])
      (by simp [allocated, o.sp, o.wr]) (by simp [allocated, o.mem])
      (fun r hr => by simp only [allocated]; exact o.gpr r (by simpa using hr)) (fun r hr => o.vcs r hr))
      fun t ht => ⟨s, h, hsig, ht⟩
  refine RelCT.seq (two_post (Ψ := At c.stack fun s t => AfterCallP s t) (call_ct c) fun a t ⟨s, h, g, ht⟩ =>
    WP.mono (callP_ok c h.1 ht g) fun w hw => ⟨s, h, g, hw⟩) ?_
  refine RelCT.seq (two_post (Ψ := At c.stack Mid) afterPub_ct
    fun a t ⟨s, h, g, ht⟩ => WP.mono (afterPub_ok h.1.r (hS_eq h.1.r).1 (hS_eq h.1.r).2 ht)
      fun w hw => ⟨s, h, g, hw.1⟩) ?_
  exact Rec.restore_taint (pins_sub (pins_mid fun _ _ h => h))

theorem code_constantTime (c : PdChecked) :
    ConstantTime isa (Spec.RsaPkcs1Sig.recoverPrecomputedContract abi (stk c.stack)).pre
      (Spec.RsaPkcs1Sig.recoverPrecomputedContract abi (stk c.stack)).pub (code c.name c.code) :=
  RelCT.constantTime ((code_ct c).mono (fun s₁ _ ⟨h₁, h₂, hp⟩ =>
    ⟨s₁, ⟨prePR_of h₁, PubPR.refl s₁⟩, prePR_of h₂, pubPR_of hp⟩) fun _ _ h => h)

/-! ## A state meeting the precondition -/

/-- `vg_rsa_pkcs1_recover`'s (`Rec.satState`), with 16 precomputed words at
`0x6000`. -/
def satState : State where
  gpr r := match r with
    | .x0 => 0x5000 | .x1 => 32 | .x2 => 0x1000 | .x3 => 64 | .x4 => 0x2000 | .x5 => 1 | .x6 => 3
    | .x7 => 0x4000 | _ => 0
  sp := 0x10000000000
  mem a := bif Nat.beq a.toNat 0x10000000010 then 0x20
    else bif Nat.beq a.toNat 0x10000000000 then 1 else bif Nat.beq a.toNat 0x1000000000A then 1
    else bif Nat.beq a.toNat 0x10000000011 then 4 else bif Nat.beq a.toNat 0x10000000019 then 0x60
    else bif Nat.beq a.toNat 0x10000000020 then 16 else 0
  rd := [⟨0x1000, 64⟩, ⟨0x2000, 1⟩, ⟨0x4000, 1⟩, ⟨0x6000, 128⟩, ⟨0x10000000000, 40⟩]
  wr := [⟨0x5000, 32⟩, ⟨0x10000, 8448⟩]

theorem sat_args : stackArg satState 0 = 1 ∧ stackArg satState 1 = 0x10000 ∧ stackArg satState 2 = 1056 ∧
    stackArg satState 3 = 0x6000 ∧ stackArg satState 4 = 16 := by
  decide

theorem sat (K : Nat) (hK : K ≤ 2 ^ 20) :
    ∃ s, (Spec.RsaPkcs1Sig.recoverPrecomputedContract abi (stk K)).pre s := by
  refine ⟨satState, ?_⟩
  have e : stk K = (frameBytes + K - 1) + 1 := by unfold stk frameBytes; omega_arith
  rw [e]
  sig_pre [Spec.RsaPkcs1Sig.recoverPrecomputedContract, Spec.RsaPkcs1Sig.recoverPrecomputedSig, abi, argRegs,
    stackArgs_five, List.append_eq]
  obtain ⟨a0, a1, a2, a3, a4⟩ := sat_args
  have hS : frameBytes + K - 1 + 1 = 2128 + K := by unfold frameBytes; omega_arith
  have hsp : (0x10000000000 : BitVec 64).toNat = 2 ^ 40 := by decide
  have hkb : ((0x10000000000 : BitVec 64) - BitVec.ofNat 64 (2128 + K)).toNat = 2 ^ 40 - (2128 + K) := by
    rw [BitVec.toNat_sub, hsp, BitVec.toNat_ofNat]; omega_arith
  have ha : stackArgAddr satState 0 = 0x10000000000 := by decide
  simp only [a0, a1, a2, a3, a4, hS, ha]
  have kd : ∀ (b : BitVec 64) (n : Nat), b.toNat + n ≤ 2 ^ 20 →
      Region.Disjoint ⟨0x10000000000 - BitVec.ofNat 64 (2128 + K), 2128 + K⟩ ⟨b, n⟩ := fun b n h =>
    Region.disjoint_of_le (.inr (by dsimp only; rw [hkb]; omega_arith)) (by dsimp only; rw [hkb]; omega_arith)
      (by dsimp only; omega_arith)
  refine ⟨by rw [hsp]; omega_arith, by decide, by decide, by decide, Region.disjoint_of_sep (by decide),
    Region.disjoint_of_sep (by decide), Region.disjoint_of_sep (by decide), Region.disjoint_of_sep (by decide),
    Region.disjoint_of_sep (by decide), Region.disjoint_of_sep (by decide), Region.disjoint_of_sep (by decide),
    Region.disjoint_of_sep (by decide), Region.disjoint_of_sep (by decide), Region.disjoint_of_sep (by decide),
    Region.disjoint_of_sep (by decide), kd _ _ (by decide), kd _ _ (by decide), kd _ _ (by decide),
    kd _ _ (by decide), kd _ _ (by decide), kd _ _ (by decide),
    Region.disjoint_of_le (.inl (by dsimp only; rw [hkb, hsp]; omega_arith))
      (by dsimp only; rw [hkb]; omega_arith) (by dsimp only; rw [hsp]; omega_arith),
    by decide, by decide, by decide, by decide, by decide, by decide, ⟨by decide, by decide⟩, by decide,
    by decide, ⟨.sha256, by decide, by decide⟩, by decide, by decide⟩

theorem code_verified (c : PdChecked) :
    Verified AArch64.target (code c.name c.code)
      (Spec.RsaPkcs1Sig.recoverPrecomputedContract abi (stk c.stack)) :=
  ⟨code_correct c, code_constantTime c, sat c.stack c.le⟩

end VG.Proof.RsaPkcs1Sig.AArch64.RecPc

end

/-! # `vg_rsa_pkcs1_sign_precomputed` on AArch64

`vg_rsa_pkcs1_sign`'s code, passing on the key's precomputed values `pre`
to `vg_rsa_private_checked_precomputed` (`codeP`): the proofs of
`vg_rsa_pkcs1_sign` (`codeN_ok`, `codeN_ct`) with that call, given what the
contract says of `pre` (`PreX`), proven against
`vg_rsa_pkcs1_sign_precomputed`'s contract, with a state that meets it
(`satisfiablePre`), which holds a real key (`Proof/Rsa/PreKey.lean`).
-/

@[expose] public section
namespace VG.Proof.RsaPkcs1Sig.AArch64.Sgn
open VG VG.AArch64 VG.Impl.RsaPkcs1Sig.AArch64.Sign
open VG.Proof.Rsa.PreKey (keyIn keyMem key_pre_of)
open VG.Proof.RsaPkcs1Sig.AArch64 (Two Pins clob)
open VG.Proof.RsaPkcs1Sig (bytesAt_length)

/-! ## A state that meets the contract -/

/-- The stack arguments of `preState`; the key (`keyMem`) has `n` at
`0x2000`, `p` at `0x4200`, `q` at `0x4300` and `pre` at `0x4800`. -/
def preArgs : List Nat := [1, 0x4200, 32, 0x4300, 32, 0x4400, 32, 0x4500, 32, 0x4600, 32, 0x10000, 0x420, 0x4800, 24]

/-- The memory of `preState`: the stack arguments from `2^40`, and the key. -/
def preMem (a : Addr) : Byte :=
  let i := a.toNat
  bif Nat.ble 0x10000000000 i && Nat.blt i 0x10000000078 then
    BitVec.ofNat 8 (preArgs.getD ((i - 0x10000000000) / 8) 0 / 256 ^ ((i - 0x10000000000) % 8))
  else bif keyIn i then keyMem a else 0

/-- `satState` with the key and its precomputed values. -/
def preState : State where
  gpr r := match r with
    | .x0 => 0x5000 | .x1 => 64 | .x2 => 0x2000 | .x3 => 64 | .x4 => 0x2100 | .x5 => 1 | .x7 => 0x3000
    | _ => 0
  sp := 0x10000000000
  mem := preMem
  rd := [⟨0x2000, 64⟩, ⟨0x2100, 1⟩, ⟨0x3000, 1⟩, ⟨0x4200, 32⟩, ⟨0x4300, 32⟩, ⟨0x4400, 32⟩, ⟨0x4500, 32⟩,
    ⟨0x4600, 32⟩, ⟨0x4800, 192⟩, ⟨0x10000000000, 120⟩]
  wr := [⟨0x5000, 64⟩, ⟨0x10000, 8448⟩]

theorem preState_key : Spec.Rsa.privatePrecompute (Spec.Rsa.bytesAt preState.mem 0x2000 64)
    (Spec.Rsa.bytesAt preState.mem 0x4200 32) (Spec.Rsa.bytesAt preState.mem 0x4300 32) =
      some (Spec.Rsa.wordsAt preState.mem 0x4800 24) :=
  key_pre_of fun a ha => by
    have hs : (Nat.ble 0x10000000000 a.toNat && Nat.blt a.toNat 0x10000000078) = false := by
      simp only [keyIn, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at ha
      refine Bool.eq_false_iff.mpr fun h => ?_
      simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
      omega
    show (bif _ then _ else _) = _
    rw [hs, Bool.cond_false, ha, Bool.cond_true]

theorem pre_args : stackArg preState 0 = 1 ∧ stackArg preState 1 = 0x4200 ∧ stackArg preState 2 = 32 ∧ stackArg preState 3 = 0x4300 ∧ stackArg preState 4 = 32 ∧ stackArg preState 5 = 0x4400 ∧ stackArg preState 6 = 32 ∧ stackArg preState 7 = 0x4500 ∧ stackArg preState 8 = 32 ∧ stackArg preState 9 = 0x4600 ∧ stackArg preState 10 = 32 ∧ stackArg preState 11 = 0x10000 ∧ stackArg preState 12 = 0x420 ∧ stackArg preState 13 = 0x4800 ∧ stackArg preState 14 = 24 := by
  decide

theorem stackArgs_fifteen (s : State) :
    List.map (stackArg s) (List.range 15) = [stackArg s 0, stackArg s 1, stackArg s 2, stackArg s 3, stackArg s 4, stackArg s 5, stackArg s 6, stackArg s 7, stackArg s 8, stackArg s 9, stackArg s 10, stackArg s 11, stackArg s 12, stackArg s 13, stackArg s 14] := rfl

theorem satisfiablePre (K : Nat) (hK : K ≤ 2 ^ 20) :
    ∃ s, (Spec.RsaPkcs1Sig.signPrecomputedContract abi (stk K)).pre s := by
  refine ⟨preState, ?_⟩
  have e : stk K = (frameBytes + K - 1) + 1 := by unfold stk frameBytes; omega_using []
  rw [e]
  sig_pre [Spec.RsaPkcs1Sig.signPrecomputedContract, Spec.RsaPkcs1Sig.signPrecomputedSig, Spec.RsaPkcs1Sig.signSig,
    abi, argRegs, stackArgs_fifteen, List.append_eq]
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ := pre_args
  have hS : frameBytes + K - 1 + 1 = 1152 + K := by unfold frameBytes; omega_using []
  have hsp : (0x10000000000 : BitVec 64).toNat = 2 ^ 40 := by decide
  have hkb : ((0x10000000000 : BitVec 64) - BitVec.ofNat 64 (1152 + K)).toNat = 2 ^ 40 - (1152 + K) := by
    rw [BitVec.toNat_sub, hsp, BitVec.toNat_ofNat]; omega_using [hK]
  have ha : stackArgAddr preState 0 = 0x10000000000 := by decide
  simp only [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, hS, ha]
  have kd : ∀ (b : BitVec 64) (n : Nat), b.toNat + n ≤ 2 ^ 20 →
      Region.Disjoint ⟨0x10000000000 - BitVec.ofNat 64 (1152 + K), 1152 + K⟩ ⟨b, n⟩ := fun b n h =>
    Region.disjoint_of_le (.inr (by dsimp only; rw [hkb]; omega_using [hK, h])) (by dsimp only; rw [hkb]; omega_using [hK])
      (by dsimp only; omega_using [h])
  have kt : Region.Disjoint ⟨0x10000000000 - BitVec.ofNat 64 (1152 + K), 1152 + K⟩ ⟨0x10000000000, 120⟩ :=
    Region.disjoint_of_le (.inl (by dsimp only; rw [hkb, hsp]; omega_using [hK]))
      (by dsimp only; rw [hkb]; omega_using [hK]) (by dsimp only; rw [hsp]; omega_using [])
  sig_and_intros
  rotate_right
  · exact preState_key
  all_goals first
    | decide
    | exact Region.disjoint_of_sep (by decide)
    | exact kd _ _ (by decide)
    | exact kt
    | (rw [hsp]; omega_using [hK])
    | (simp only [Spec.Rsa.lenValid]; decide)

/-! ## What the contract says of `pre` -/

/-- `pre`, our stack arguments 13 and 14, and our 15 stack arguments. -/
abbrev preRs (s : State) : Region := ⟨stackArg s 13, (stackArg s 14).toNat * 8⟩
abbrev aRP (s : State) : Region := ⟨stackArgAddr s 0, 120⟩

/-- What the call of `vg_rsa_private_checked_precomputed` needs besides
`PreS`. -/
structure PreX (K : Nat) (s : State) : Prop where
  sp3 : s.sp.toNat + 120 ≤ 2 ^ 64
  hrd : Covers [preRs s, aRP s] s.rd
  oa : (oR s).Disjoint (aRP s)
  sa : (sR s).Disjoint (aRP s)
  ka : (kR K s).Disjoint (aRP s)
  opr : (oR s).Disjoint (preRs s)
  spr : (sR s).Disjoint (preRs s)
  kpr : (kR K s).Disjoint (preRs s)
  wpr : (stackArg s 13).toNat + (stackArg s 14).toNat * 8 ≤ 2 ^ 64
  prl : (stackArg s 14).toNat =
    Spec.Rsa.privatePrecomputedWords (s.gpr .x3).toNat (stackArg s 2).toNat (stackArg s 4).toNat
  key : Spec.Rsa.privatePrecompute (Spec.Rsa.bytesAt s.mem (s.gpr .x2) (s.gpr .x3).toNat)
      (Spec.Rsa.bytesAt s.mem (stackArg s 1) (stackArg s 2).toNat)
      (Spec.Rsa.bytesAt s.mem (stackArg s 3) (stackArg s 4).toNat) =
    some (Spec.Rsa.wordsAt s.mem (stackArg s 13) (stackArg s 14).toNat)

theorem a104_sub (s : State) : Region.Sub (aR s) (aRP s) := by
  simpa using Offset.sub_base (stackArgAddr s 0) (d := 0) (n := 104) (k := 120) (by decide)

theorem preSP_of {K : Nat} {s : State}
    (h : (Spec.RsaPkcs1Sig.signPrecomputedContract abi (stk K)).pre s) : PreS K s ∧ PreX K s := by
  have e : stk K = (frameBytes + K - 1) + 1 := by unfold stk frameBytes; omega_using []
  rw [e] at h
  sig_pre [Spec.RsaPkcs1Sig.signPrecomputedContract, Spec.RsaPkcs1Sig.signPrecomputedSig,
    Spec.RsaPkcs1Sig.signSig, abi, argRegs, stackArgs_fifteen, List.append_eq, List.range, List.range.loop] at h
  sig_pre [Spec.RsaPkcs1Sig.signPrecomputedContract, Spec.RsaPkcs1Sig.signPrecomputedSig,
    Spec.RsaPkcs1Sig.signSig, abi, argRegs, stackArgs_fifteen, List.append_eq, List.range, List.range.loop] at h
  sig_split h
  rename_i sp1 sp2 hrd hwr on oe od op oq odp odq oqi os opr oa ns es ds ps qs dps dqs qis spr sa ko kn ke kd
    kp kq kdp kdq kqi ks kpr ka wo wn we wd wp wq wdp wdq wqi ws wpr hsplit1 ol e1 e2 p1 p2 q1 q2 hdp hqi hdq hs
    prl
  obtain ⟨k1, k2⟩ := hsplit1
  rw [← e] at sp1 ko kn ke kd kp kq kdp kdq kqi ks kpr ka
  have s104 := a104_sub s
  have hc : Covers [nR s, eR s, dR s, pR s, qR s, dpR s, dqR s, qiR s, aR s] s.rd := by
    rw [hrd]
    refine Covers.of_sub fun r hr => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    iterate 8 exact ⟨_, by simp, 0, (BitVec.add_zero _).symm, by simp⟩
    exact ⟨⟨stackArgAddr s 0, 120⟩, by simp, 0, (BitVec.add_zero _).symm, by simp⟩
  exact ⟨⟨sp1, by omega_using [sp2], hc, by rw [hwr]; simp, by rw [hwr]; simp, on, oe, od, op, oq, odp, odq, oqi, os,
    oa.sub_right s104, ns, es, ds, ps, qs, dps, dqs, qis, sa.sub_right s104, ko, kn, ke, kd, kp, kq, kdp, kdq,
    kqi, ks, ka.sub_right s104, wo, wn, we, wd, wp, wq, wdp, wdq, wqi, ws, k1, k2, ol, e1, e2, p1, p2, q1, q2,
    hdp, hqi, hdq, by unfold Spec.Rsa.scratchWords at hs; omega_using [hs]⟩,
    ⟨sp2, by
      rw [hrd]
      refine Covers.of_mem fun r hr => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> simp, oa, sa, ka, opr, spr, kpr, wpr,
      prl, h⟩⟩

theorem argsOkP {K : Nat} {s : State} (hx : PreX K s) : ArgsOk K s 15 :=
  ⟨fun j hj => hx.hrd _ _ ⟨aRP s, by simp, by
      rw [stackArgAddr_eq s j]; exact Offset.contains_base _ (by omega_using [hj]) (by omega_using [hj])⟩,
    fun j hj => hx.ka.sub_right (by rw [stackArgAddr_eq s j]; exact Offset.sub_base _ (by omega_using [hj]))⟩

/-- Words of the caller's, in memory changed only in the frame. -/
theorem words_frame {K : Nat} {s : State} {m : Mem} (hf : Frame [⟨fb s, frameBytes⟩] s.mem m) {p : Addr}
    {n : Nat} (hk : (kR K s).Disjoint ⟨p, n * 8⟩) (hl : p.toNat + n * 8 ≤ 2 ^ 64) :
    Spec.Rsa.wordsAt m p n = Spec.Rsa.wordsAt s.mem p n := by
  simp only [Spec.Rsa.wordsAt]
  refine List.map_congr_left fun i hi => ?_
  have hi := List.mem_range.mp hi
  exact hf.readW (r := ⟨p, n * 8⟩) (Offset.contains_base _ (by omega_using [hi]) (by omega_using [hl, hi])) (keep_of_frame hk) (by decide)

theorem a112_sub (K : Nat) (s : State) : Region.Sub ⟨fb s, 112⟩ (kR K s) :=
  fun a h => frame_sub0 K s a (Region.sub_prefix (by decide) a h)

theorem privPOk_of (c : PrivPChecked) {s t : State} (hp : PreS c.stack s) (hx : PreX c.stack s)
    {em : List Byte} (ha : AtCall s em t) (he : ∀ i < 14, stackArg t i = stackArg s (i + 1)) :
    PrivPOk c.stack t := by
  have hfb := fb_toNat hp
  have hkb := kb_toNat hp
  have hcl := c.le
  have hfK : fb s - BitVec.ofNat 64 c.stack = kb c.stack s := by rw [fb_eq c.stack, BitVec.add_sub_cancel]
  have hkK : Region.Sub ⟨kb c.stack s, c.stack⟩ (kR c.stack s) := Region.sub_prefix (by unfold stk; omega_arith)
  have h112 : (⟨fb s, 112⟩ : Region) = ⟨kb c.stack s + BitVec.ofNat 64 c.stack, 112⟩ := by rw [fb_eq c.stack]
  have a10 := he 10 (by decide); have a11 := he 11 (by decide)
  have a12 := he 12 (by decide); have a13 := he 13 (by decide)
  have b1 := he 0 (by decide); have b3 := he 2 (by decide)
  have c1 := he 1 (by decide); have c3 := he 3 (by decide)
  simp only [Nat.reduceAdd, Nat.zero_add] at a10 a11 a12 a13 b1 b3 c1 c3
  have hpw := hx.wpr
  have hpr : VG.Proof.RsaPkcs1Sig.AArch64.preR t = preRs s := by
    simp only [VG.Proof.RsaPkcs1Sig.AArch64.preR, preRs, a12, a13]
  refine ⟨privOk_ofK c.pos c.le hp ha, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ha.sp]; unfold frameBytes at hfb; omega_arith
  · rw [ha.x0, ha.x1, ha.sp]; exact (hp.ko.sub_left (a112_sub c.stack s)).symm
  · rw [a10, a11, ha.sp]; exact (hp.ks.sub_left (a112_sub c.stack s)).symm
  · rw [ha.sp, hfK, h112]
    exact Offset.base_disjoint _ (by omega_arith) (by unfold stk at *; omega_arith)
  · rw [ha.x0, ha.x1, hpr]; exact hx.opr
  · rw [a10, a11, hpr]; exact hx.spr
  · rw [ha.sp, hfK, hpr]; exact hx.kpr.sub_left hkK
  · rw [a12, a13]; exact hpw
  · rw [ha.rd, ha.wr, hpr, ha.sp]
    refine Covers.cons (Covers.left (Covers.trans (Covers.of_mem fun r hr => by
      rw [List.mem_singleton.mp hr]; simp) hx.hrd)) (Covers.right (Covers.one ?_))
    simpa using in_frame s s.wr (d := 0) (n := 112) (by decide)
  · rw [a13, ha.x3, c1, c3]; exact hx.prl
  · have hl : ∀ {p : Addr} {len : Nat}, p.toNat + len ≤ 2 ^ 64 → len ≤ 2 ^ 64 := fun h => by omega_arith
    rw [ha.x2, ha.x3, b1, b3, c1, c3, a12, a13,
      bytes_frame ha.mem hp.kn (hl hp.wn), bytes_frame ha.mem hp.kp (hl hp.wp),
      bytes_frame ha.mem hp.kq (hl hp.wq), words_frame ha.mem hx.kpr hpw]
    exact hx.key

theorem callP_ok (c : PrivPChecked) {s t : State} (hp : PreS c.stack s) (hx : PreX c.stack s)
    {em : List Byte} (ha : AtCall s em t) (he : ∀ i < 14, stackArg t i = stackArg s (i + 1)) :
    WP isa (.call c.name c.code) t (AfterCall s em) :=
  privPCall c (privPOk_of c hp hx ha he) fun _ hrd' hwr' hsp' hf hpres hvs hpost =>
    afterCall_of c.le c.depth hp ha hrd' hwr' hsp' hf hpres hvs hpost

theorem codeP_correct (c : PrivPChecked) (s : State)
    (h : (Spec.RsaPkcs1Sig.signPrecomputedContract abi (stk c.stack)).pre s) :
    ∃ t s', Exec isa (codeP c.name c.code) s t s' ∧ abiPreserved s s' ∧
      (Spec.RsaPkcs1Sig.signPrecomputedContract abi (stk c.stack)).post s s' := by
  obtain ⟨hp, hx⟩ := preSP_of h
  obtain ⟨t, s', he, habi, hr⟩ := codeN_ok hp (argsOkP hx) (by decide) (by decide)
    fun _ _ ht he => callP_ok c hp hx ht he
  refine ⟨t, s', he, habi, ?_⟩
  sig_post [Spec.RsaPkcs1Sig.signPrecomputedContract, Spec.RsaPkcs1Sig.signPrecomputedSig,
    Spec.RsaPkcs1Sig.signSig, abi, argRegs, stackArgs_fifteen, List.append_eq]
  rw [← sigOut_eq]
  exact hr

/-! ## Constant time -/

/-- The public data of `pre`: its place and length, and `n`'s values. -/
def PubX (a s : State) : Prop :=
  stackArg s 13 = stackArg a 13 ∧ stackArg s 14 = stackArg a 14 ∧
    Spec.Rsa.wordsAt s.mem (stackArg s 13) (Spec.Rsa.precomputedWords (s.gpr .x3).toNat) =
      Spec.Rsa.wordsAt a.mem (stackArg a 13) (Spec.Rsa.precomputedWords (a.gpr .x3).toNat)

/-- What the precomputed call needs besides `PreS` and `PubS`. -/
def XP (K : Nat) (a s : State) : Prop := PreX K s ∧ PubX a s

theorem pubSP_of {S : Nat} {s₁ s₂ : State} (h : (Spec.RsaPkcs1Sig.signPrecomputedContract abi S).pub s₁ s₂) :
    PubS s₁ s₂ ∧ PubX s₁ s₂ := by
  sig_pub [Spec.RsaPkcs1Sig.signPrecomputedContract, Spec.RsaPkcs1Sig.signPrecomputedSig,
    Spec.RsaPkcs1Sig.signSig, abi, argRegs, stackArgs_fifteen, List.append_eq] at h
  simp only [List.getD_cons_succ, List.getD_cons_zero] at h
  obtain ⟨hsp, hl, h0, h1, h2, h3, h4, h5, h6, h7, a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13,
    a14⟩ := h
  obtain ⟨hl₁, hl₂⟩ := List.append_inj hl (by simp [bytesAt_length, h3, h5])
  obtain ⟨hn, he⟩ := leak_eq2 (by rw [bytesAt_length, bytesAt_length, h3]) hl₁
  have hw := (List.map_inj_right (fun _ _ h => BitVec.toNat_inj.1 h)).1 hl₂
  refine ⟨⟨hsp.symm, fun r hr => ?_, h6.symm, fun i hi => ?_, hn.symm, he.symm⟩, a13.symm, a14.symm, hw.symm⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [h0.symm, h1.symm, h2.symm, h3.symm, h4.symm, h5.symm, h7.symm]
  · rcases (by omega_using [hi] : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨
      i = 10 ∨ i = 11 ∨ i = 12) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [a0.symm, a1.symm, a2.symm, a3.symm, a4.symm, a5.symm, a6.symm, a7.symm, a8.symm, a9.symm,
      a10.symm, a11.symm, a12.symm]

/-- `n`'s values in `pre`, at the call, are the entry state's. -/
theorem preWords_call {K : Nat} {s t : State} (hx : PreX K s) {em : List Byte}
    (ha : AtCall s em t) (he : ∀ i < 14, stackArg t i = stackArg s (i + 1)) :
    Spec.Rsa.wordsAt t.mem (stackArg t 12) (Spec.Rsa.precomputedWords (t.gpr .x3).toNat) =
      Spec.Rsa.wordsAt s.mem (stackArg s 13) (Spec.Rsa.precomputedWords (s.gpr .x3).toNat) := by
  have hle : Spec.Rsa.precomputedWords (s.gpr .x3).toNat ≤ (stackArg s 14).toNat := by
    rw [hx.prl]; unfold Spec.Rsa.privatePrecomputedWords; omega_using []
  have hpw := hx.wpr
  have h12 := he 12 (by decide)
  simp only [Nat.reduceAdd] at h12
  rw [h12, ha.x3]
  exact words_frame ha.mem (hx.kpr.sub_right (by
    simpa using Offset.sub_base (stackArg s 13) (d := 0) (n := Spec.Rsa.precomputedWords (s.gpr .x3).toNat * 8)
      (k := (stackArg s 14).toNat * 8) (by omega_using [hle]))) (by omega_using [hle, hpw])

theorem callP_ct (c : PrivPChecked) :
    RelCT isa (Two (At c.stack (XP c.stack) (JC 14))) (.call c.name c.code) fun _ _ => True := by
  refine privPCallCT c fun t₁ t₂ ⟨a, ⟨s₁, h₁, em₁, c₁, x₁⟩, ⟨s₂, h₂, em₂, c₂, x₂⟩⟩ => ?_
  refine ⟨privPOk_of c h₁.1 h₁.2.2.1 c₁ x₁, privPOk_of c h₂.1 h₂.2.2.1 c₂ x₂,
    ⟨?_, fun r hr => ?_, fun i hi => ?_⟩, ?_, ?_, ?_⟩
  · rw [c₁.sp, c₂.sp, h₁.fb, h₂.fb]
  · have e : ∀ r ∈ [Reg.x0, .x1, .x2, .x3, .x4, .x5, .x7], s₁.gpr r = s₂.gpr r :=
      fun r hr => (h₁.gpr hr).trans (h₂.gpr hr).symm
    simp only [argRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [c₁.x0, c₂.x0, e .x0 (by decide)]
    · rw [c₁.x1, c₂.x1, e .x1 (by decide)]
    · rw [c₁.x2, c₂.x2, e .x2 (by decide)]
    · rw [c₁.x3, c₂.x3, e .x3 (by decide)]
    · rw [c₁.x4, c₂.x4, e .x4 (by decide)]
    · rw [c₁.x5, c₂.x5, e .x5 (by decide)]
    · rw [c₁.x6, c₂.x6, h₁.fb, h₂.fb]
    · rw [c₁.x7, c₂.x7, e .x3 (by decide)]
  · rw [x₁ i hi, x₂ i hi]
    rcases (by omega_using [hi] : i + 1 < 13 ∨ i = 12 ∨ i = 13) with h | rfl | rfl
    · rw [h₁.2.1.args (i + 1) h, h₂.2.1.args (i + 1) h]
    · exact h₁.2.2.2.1.trans h₂.2.2.2.1.symm
    · exact h₁.2.2.2.2.1.trans h₂.2.2.2.2.1.symm
  · rw [c₁.x2, c₁.x3, c₂.x2, c₂.x3, bytes_frame c₁.mem h₁.1.kn (by have := h₁.1.wn; omega_using []),
      bytes_frame c₂.mem h₂.1.kn (by have := h₂.1.wn; omega_using []), h₁.2.1.bn, h₂.2.1.bn]
  · rw [c₁.x4, c₁.x5, c₂.x4, c₂.x5, bytes_frame c₁.mem h₁.1.ke (by have := h₁.1.we; omega_using []),
      bytes_frame c₂.mem h₂.1.ke (by have := h₂.1.we; omega_using []), h₁.2.1.be, h₂.2.1.be]
  · rw [preWords_call h₁.2.2.1 c₁ x₁, preWords_call h₂.2.2.1 c₂ x₂]
    exact h₁.2.2.2.2.2.trans h₂.2.2.2.2.2.symm

theorem codeP_constantTime (c : PrivPChecked) :
    ConstantTime isa (Spec.RsaPkcs1Sig.signPrecomputedContract abi (stk c.stack)).pre
      (Spec.RsaPkcs1Sig.signPrecomputedContract abi (stk c.stack)).pub (codeP c.name c.code) :=
  RelCT.constantTime ((codeN_ct (X := XP c.stack) (fun _ _ h => argsOkP h.2.2.1) (by decide) (by decide)
    (fun _ _ h _ _ ht he => callP_ok c h.1 h.2.2.1 ht he) callArgsP_taint (callP_ct c)).mono
    (fun s₁ _ ⟨h₁, h₂, hp⟩ =>
      ⟨s₁, ⟨(preSP_of h₁).1, PubS.refl s₁, (preSP_of h₁).2, rfl, rfl, rfl⟩,
        (preSP_of h₂).1, (pubSP_of hp).1, (preSP_of h₂).2, (pubSP_of hp).2⟩) fun _ _ h => h)

theorem signPrecomputed_verified (c : PrivPChecked) :
    Verified AArch64.target (codeP c.name c.code) (Spec.RsaPkcs1Sig.signPrecomputedContract abi (stk c.stack)) :=
  ⟨codeP_correct c, codeP_constantTime c, satisfiablePre c.stack c.le⟩

end VG.Proof.RsaPkcs1Sig.AArch64.Sgn

end

/-!
# `vg_rsa_pkcs1_verify_precomputed` on AArch64: `Verified`

Correctness (`code_ok`), constant time (`code_ct`: as `vg_rsa_pkcs1_verify`'s,
with the precomputed operation's call, and the padding check and the mask
checked by the taint analysis at once, since no branch reads the status)
and a state meeting the precondition.
-/

@[expose] public section

namespace VG.Proof.RsaPkcs1Sig.AArch64.Pc

open VG VG.AArch64 VG.Impl.RsaPkcs1Sig.AArch64.Precomputed VG.Proof.RsaPkcs1Sig.AArch64.Ver
open VG.Impl.RsaPkcs1Sig.AArch64.Verify (frameBytes oEM1 restore lenCheck ret0)
open VG.Impl.RsaPkcs1Sig.AArch64 (encode)
open VG.Proof.MlKem.AArch64 (Only wp_nil)
open VG.Proof.RsaPkcs1Sig.AArch64 (Two Pins two_taint two_post two_ite two_alloc)

/-! ## Correctness -/

/-- The result, if `pre` holds the modulus' values, and the calling
convention. -/
def Post (s s' : State) : Prop :=
  abiPreserved s s' ∧
    (Spec.Rsa.publicPrecompute (Spec.Rsa.bytesAt s.mem (s.gpr .x0) (s.gpr .x1).toNat) =
        some (Spec.Rsa.wordsAt s.mem (stackArg s 3) (stackArg s 4).toNat) →
      (s'.gpr .x0).setWidth 32 = if verOut s then 1 else 0)

theorem code_ok (c : PdChecked) {s : State} (hp : PreP c.stack s) :
    WP isa (code c.name c.code) s (Post s) := by
  have hv := hp.v
  unfold code
  refine WP.seq (WP.mono (lenCheck_ok hv) fun t₁ ⟨o₁, e₁⟩ => ?_)
  have hne := eval_len e₁
  by_cases hsig : stackArg s 0 = s.gpr .x1
  · refine WP.ite false (by rw [hne]; simp [hsig]) (by simp) fun _ => ?_
    refine WP.alloc (by decide) (by rw [o₁.sp]; have := hv.sp1; unfold stk at this; omega_arith) ?_
    unfold body
    refine WP.seq (WP.mono (pubArgs_okP hp (by simp [allocated, o₁.sp]) (by simp [allocated, o₁.rd])
      (by simp [allocated, o₁.sp, o₁.wr]) (by simp [allocated, o₁.mem]) (fun r hr => by
        simp only [allocated]; exact o₁.gpr r (by simpa using hr)) (fun r hr => o₁.vcs r hr))
      fun t₂ h₂ => ?_)
    refine WP.seq (WP.mono (callP_ok c hp h₂ hsig) fun t₃ h₃ => ?_)
    refine WP.seq (WP.mono (afterPubP_ok hp hsig h₃) fun t₄ ⟨m₄, r₄⟩ => ?_)
    exact WP.mono (restore_ok m₄) fun w ⟨habi, hx0⟩ _ _ _ => ⟨⟨habi.1, habi.2.1, habi.2.2⟩, fun hc => by
      show ((freed frameBytes w).gpr .x0).setWidth 32 = _
      rw [hx0]; exact r₄ hc⟩
  · refine WP.ite true (by rw [hne]; simp [hsig]) (fun _ => WP.mono (ret0_ok t₁) fun w ⟨o, e⟩ =>
      ⟨⟨fun r hr => ?_, ?_, fun r hr => ?_⟩, fun _ => ?_⟩) (by simp)
    · have h8 : r ∉ [Reg.x8] ++ [Reg.x0] := by
        simp only [preserved, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> decide
      exact (o₁.trans o).gpr r h8
    · rw [o.sp, o₁.sp]
    · rw [o.vcs r hr, o₁.vcs r hr]
    · rw [e, verOut_len hsig]; rfl

theorem code_correct (c : PdChecked) (s : State)
    (h : (Spec.RsaPkcs1Sig.verifyPrecomputedContract abi (stk c.stack)).pre s) :
    ∃ t s', Exec isa (code c.name c.code) s t s' ∧ abiPreserved s s' ∧
      (Spec.RsaPkcs1Sig.verifyPrecomputedContract abi (stk c.stack)).post s s' := by
  obtain ⟨t, s', he, habi, hr⟩ := code_ok c (preP_of h)
  refine ⟨t, s', he, habi, ?_⟩
  sig_post [Spec.RsaPkcs1Sig.verifyPrecomputedContract, Spec.RsaPkcs1Sig.verifyPrecomputedSig, abi, argRegs,
    stackArgs_five, List.append_eq]
  exact hr

/-! ## Constant time -/

theorem pubArgs_taint {α : Type} {Φ : α → State → Prop} (h : Pins Φ []) :
    RelCT isa (Two Φ) (.block pubArgs) fun _ _ => True :=
  two_taint [] h (by taint_decide)

theorem afterPub_taint {α : Type} {Φ : α → State → Prop} (h : Pins Φ [.x19, .x20, .x21, .x22]) :
    RelCT isa (Two Φ) afterPub fun _ _ => True :=
  two_taint [.x19, .x20, .x21, .x22] h (by taint_decide)

/-- The public data: `vg_rsa_pkcs1_verify`'s, and the precomputed values. -/
structure PubP (a s : State) : Prop where
  v : PubV a s
  a3 : stackArg s 3 = stackArg a 3
  a4 : stackArg s 4 = stackArg a 4
  w : Spec.Rsa.wordsAt s.mem (stackArg s 3) (stackArg s 4).toNat =
    Spec.Rsa.wordsAt a.mem (stackArg a 3) (stackArg a 4).toNat

theorem PubP.refl (s : State) : PubP s s := ⟨PubV.refl s, rfl, rfl, rfl⟩

theorem leak_eqW {a b c d a' b' c' d' : List Byte} {w w' : List (BitVec 64)} (ha : a.length = a'.length)
    (hb : b.length = b'.length) (hc : c.length = c'.length) (hd : d.length = d'.length)
    (h : (a ++ b ++ c ++ d).map (·.toNat) ++ w.map (·.toNat) =
      (a' ++ b' ++ c' ++ d').map (·.toNat) ++ w'.map (·.toNat)) :
    a = a' ∧ b = b' ∧ c = c' ∧ d = d' ∧ w = w' := by
  obtain ⟨h₁, h₂⟩ := List.append_inj h (by simp [ha, hb, hc, hd])
  obtain ⟨e₁, e₂, e₃, e₄⟩ := leak_eq4 ha hb hc h₁
  exact ⟨e₁, e₂, e₃, e₄, (List.map_inj_right (fun _ _ h => BitVec.toNat_inj.1 h)).1 h₂⟩

theorem pubP_of {S : Nat} {s₁ s₂ : State}
    (h : (Spec.RsaPkcs1Sig.verifyPrecomputedContract abi S).pub s₁ s₂) : PubP s₁ s₂ := by
  sig_pub [Spec.RsaPkcs1Sig.verifyPrecomputedContract, Spec.RsaPkcs1Sig.verifyPrecomputedSig, abi, argRegs,
    stackArgs_five, List.append_eq] at h
  simp only [List.getD_cons_succ, List.getD_cons_zero] at h
  obtain ⟨hsp, hl, h0, h1, h2, h3, h4, h5, h6, h7, a0, a1, a2, a3, a4⟩ := h
  obtain ⟨hn, he, hd, hg, hw⟩ := leak_eqW (by simp [bytesAt_length, h1]) (by simp [bytesAt_length, h3])
    (by simp [bytesAt_length, h6]) (by simp [bytesAt_length, a0]) hl
  refine ⟨⟨hsp.symm, fun r hr => ?_, h4.symm, fun i hi => ?_, hn.symm, he.symm, hd.symm, hg.symm⟩,
    a3.symm, a4.symm, hw.symm⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [h0.symm, h1.symm, h2.symm, h3.symm, h5.symm, h6.symm, h7.symm]
  · rcases (by omega_arith : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    exacts [a0.symm, a1.symm, a2.symm]

/-- An entry state with the anchor's public data. -/
def E (K : Nat) (a s : State) : Prop := PreP K s ∧ PubP a s

theorem call_ct (c : PdChecked) :
    RelCT isa (Two fun a t => ∃ s, E c.stack a s ∧ stackArg s 0 = s.gpr .x1 ∧ AtCallP s t)
      (.call c.name c.code) fun _ _ => True := by
  refine pdCallCT c fun t₁ t₂ ⟨a, ⟨s₁, h₁, g₁, c₁⟩, ⟨s₂, h₂, g₂, c₂⟩⟩ => ⟨pdOk_of c h₁.1 c₁ g₁,
    pdOk_of c h₂.1 c₂ g₂, ?_⟩
  obtain ⟨⟨u₁, b₁, o₁⟩, x2₁, x3₁⟩ := c₁
  obtain ⟨⟨u₂, b₂, o₂⟩, x2₂, x3₂⟩ := c₂
  have e := fun r hr => (h₁.2.v.g r hr).trans (h₂.2.v.g r hr).symm
  have g : ∀ {t u : State}, Only [.x2, .x3] u t → ∀ r ∈ [Reg.x0, .x1, .x4, .x5, .x6, .x7],
      t.gpr r = u.gpr r := fun o r hr =>
    o.gpr r (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
                rcases hr with h | h | h | h | h | h <;> subst h <;> decide)
  have sa : ∀ {t u : State} {s : State}, Only [.x2, .x3] u t → AtCall s u → ∀ i < 2,
      stackArg t i = stackArg s (i + 1) := fun o b i hi => by
    rcases (by omega_arith : i = 0 ∨ i = 1) with rfl | rfl
    · rw [← b.a0]; simp only [stackArg, stackArgAddr, o.sp, o.mem]
    · rw [← b.a1]; simp only [stackArg, stackArgAddr, o.sp, o.mem]
  refine ⟨⟨?_, fun r hr => ?_, fun i hi => ?_⟩, ?_, ?_⟩
  · rw [o₁.sp, o₂.sp, b₁.sp, b₂.sp]; simp only [fb, h₁.2.v.sp, h₂.2.v.sp]
  · simp only [argRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [g o₁ .x0 (by simp), g o₂ .x0 (by simp), b₁.x0, b₂.x0]; simp only [fb, h₁.2.v.sp, h₂.2.v.sp]
    · rw [g o₁ .x1 (by simp), g o₂ .x1 (by simp), b₁.x1, b₂.x1, e .x1 (by decide)]
    · rw [x2₁, x2₂, h₁.2.a3, h₂.2.a3]
    · rw [x3₁, x3₂, h₁.2.a4, h₂.2.a4]
    · rw [g o₁ .x4 (by simp), g o₂ .x4 (by simp), b₁.x4, b₂.x4, e .x2 (by decide)]
    · rw [g o₁ .x5 (by simp), g o₂ .x5 (by simp), b₁.x5, b₂.x5, e .x3 (by decide)]
    · rw [g o₁ .x6 (by simp), g o₂ .x6 (by simp), b₁.x6, b₂.x6, e .x7 (by decide)]
    · rw [g o₁ .x7 (by simp), g o₂ .x7 (by simp), b₁.x7, b₂.x7, e .x1 (by decide)]
  · rw [sa o₁ b₁ i hi, sa o₂ b₂ i hi, h₁.2.v.args (i + 1) (by omega_arith), h₂.2.v.args (i + 1) (by omega_arith)]
  · have fr : ∀ {s t u : State}, PreP c.stack s → AtCall s u → Only [.x2, .x3] u t →
        Frame [kR c.stack s, sR s] s.mem t.mem := fun hp b o => by
      rw [o.mem]
      exact b.mem.sub fun r hr => by
        rw [List.mem_singleton.mp hr]; exact ⟨_, List.mem_cons_self .., frame_sub0 c.stack _⟩
    rw [x2₁, x2₂, x3₁, x3₂, words_of_frame (fr h₁.1 b₁ o₁) h₁.1.kp h₁.1.sp h₁.1.wp,
      words_of_frame (fr h₂.1 b₂ o₂) h₂.1.kp h₂.1.sp h₂.1.wp, h₁.2.w, h₂.2.w]
  · have b : ∀ {s t u : State}, PreP c.stack s → AtCall s u → Only [.x2, .x3] u t →
        Spec.Rsa.bytesAt t.mem (t.gpr .x4) (t.gpr .x5).toNat =
          Spec.Rsa.bytesAt s.mem (s.gpr .x2) (s.gpr .x3).toNat := fun hp b o => by
      rw [g o .x4 (by simp), g o .x5 (by simp), b.x4, b.x5, o.mem]
      exact bytes_of_frame (b.mem.sub fun r hr => by
        rw [List.mem_singleton.mp hr]; exact ⟨_, List.mem_cons_self .., frame_sub0 c.stack _⟩) hp.v.ke
        hp.v.es.symm (by have := hp.v.we; omega_arith)
    rw [b h₁.1 b₁ o₁, b h₂.1 b₂ o₂, h₁.2.v.be, h₂.2.v.be]

theorem code_ct (c : PdChecked) :
    RelCT isa (Two (E c.stack)) (code c.name c.code) fun _ _ => True := by
  unfold code
  refine RelCT.seq (two_post (Ψ := fun a t => ∃ s, E c.stack a s ∧ Only [.x8] s t ∧
      t.gpr .x8 = stackArg s 0 - s.gpr .x1)
    (lenCheck_taint fun _ _ _ h₁ h₂ => ⟨by rw [h₁.2.v.sp, h₂.2.v.sp], fun _ h => absurd h List.not_mem_nil⟩)
    fun a s h => WP.mono (lenCheck_ok h.1.v) fun t ht => ⟨s, h, ht⟩) ?_
  refine two_ite (fun a t₁ t₂ ⟨s₁, h₁, _, e₁⟩ ⟨s₂, h₂, _, e₂⟩ => by
      rw [eval_len e₁, eval_len e₂, h₁.2.v.args 0 (by decide), h₂.2.v.args 0 (by decide),
        h₁.2.v.g .x1 (by decide), h₂.2.v.g .x1 (by decide)])
    (ret0_taint fun _ _ _ ⟨⟨s₁, h₁, o₁, _⟩, _⟩ ⟨⟨s₂, h₂, o₂, _⟩, _⟩ =>
      ⟨by rw [o₁.sp, o₂.sp, h₁.2.v.sp, h₂.2.v.sp], fun _ h => absurd h List.not_mem_nil⟩) ?_
  refine two_alloc (R := fun _ _ => True) ?_
  unfold body
  refine RelCT.seq (two_post (Ψ := fun a t => ∃ s, E c.stack a s ∧ stackArg s 0 = s.gpr .x1 ∧ AtCallP s t)
    (pubArgs_taint fun _ _ _ ⟨u₁, ⟨⟨s₁, h₁, o₁, _⟩, _⟩, e₁⟩ ⟨u₂, ⟨⟨s₂, h₂, o₂, _⟩, _⟩, e₂⟩ =>
      ⟨by rw [e₁, e₂]; simp only [allocated, o₁.sp, o₂.sp, h₁.2.v.sp, h₂.2.v.sp],
        fun _ h => absurd h List.not_mem_nil⟩) fun a u ⟨t, ⟨⟨s, h, o, e⟩, hb⟩, hu⟩ => ?_) ?_
  · have hsig : stackArg s 0 = s.gpr .x1 := by
      rw [eval_len e] at hb; simpa using hb
    subst hu
    exact WP.mono (pubArgs_okP h.1 (by simp [allocated, o.sp]) (by simp [allocated, o.rd])
      (by simp [allocated, o.sp, o.wr]) (by simp [allocated, o.mem])
      (fun r hr => by simp only [allocated]; exact o.gpr r (by simpa using hr)) (fun r hr => o.vcs r hr))
      fun t ht => ⟨s, h, hsig, ht⟩
  refine RelCT.seq (two_post (Ψ := fun a t => ∃ s, E c.stack a s ∧ stackArg s 0 = s.gpr .x1 ∧
      AfterCallP c.stack s t) (call_ct c) fun a t ⟨s, h, g, ht⟩ =>
    WP.mono (callP_ok c h.1 ht g) fun w hw => ⟨s, h, g, hw⟩) ?_
  refine RelCT.seq (two_post (Ψ := fun a t => ∃ s, E c.stack a s ∧ Mid c.stack s t)
    (afterPub_taint fun _ _ _ ⟨s₁, h₁, _, a₁⟩ ⟨s₂, h₂, _, a₂⟩ => ⟨?_, fun r hr => ?_⟩)
    fun a t ⟨s, h, g, ht⟩ => WP.mono (afterPubP_ok h.1 g ht) fun w hw => ⟨s, h, hw.1⟩) ?_
  · rw [a₁.sp, a₂.sp]; simp only [fb, h₁.2.v.sp, h₂.2.v.sp]
  · have e := fun r hr => (h₁.2.v.g r hr).trans (h₂.2.v.g r hr).symm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · rw [a₁.x19, a₂.x19, e .x1 (by decide)]
    · rw [a₁.x20, a₂.x20, h₁.2.v.h4, h₂.2.v.h4]
    · rw [a₁.x21, a₂.x21, e .x5 (by decide)]
    · rw [a₁.x22, a₂.x22, e .x6 (by decide)]
  exact restore_taint fun _ _ _ ⟨s₁, h₁, m₁⟩ ⟨s₂, h₂, m₂⟩ =>
    ⟨by rw [m₁.sp, m₂.sp]; simp only [fb, h₁.2.v.sp, h₂.2.v.sp], fun _ h => absurd h List.not_mem_nil⟩

theorem code_constantTime (c : PdChecked) :
    ConstantTime isa (Spec.RsaPkcs1Sig.verifyPrecomputedContract abi (stk c.stack)).pre
      (Spec.RsaPkcs1Sig.verifyPrecomputedContract abi (stk c.stack)).pub (code c.name c.code) :=
  RelCT.constantTime ((code_ct c).mono (fun s₁ _ ⟨h₁, h₂, hp⟩ =>
    ⟨s₁, ⟨preP_of h₁, PubP.refl s₁⟩, preP_of h₂, pubP_of hp⟩) fun _ _ h => h)

/-! ## A state meeting the precondition -/

/-- `vg_rsa_pkcs1_verify`'s (`Ver.satState`), with 16 precomputed words. -/
def satState : State where
  gpr r := match r with
    | .x0 => 0x1000 | .x1 => 64 | .x2 => 0x2000 | .x3 => 1 | .x5 => 0x3000 | .x6 => 1 | .x7 => 0x4000
    | _ => 0
  sp := 0x10000000000
  mem a := bif Nat.beq a.toNat 0x10000000010 then 0x20
    else bif Nat.beq a.toNat 0x10000000000 then 1 else bif Nat.beq a.toNat 0x1000000000A then 1
    else bif Nat.beq a.toNat 0x10000000011 then 4 else bif Nat.beq a.toNat 0x10000000019 then 0x50
    else bif Nat.beq a.toNat 0x10000000020 then 16 else 0
  rd := [⟨0x1000, 64⟩, ⟨0x2000, 1⟩, ⟨0x3000, 1⟩, ⟨0x4000, 1⟩, ⟨0x5000, 128⟩, ⟨0x10000000000, 40⟩]
  wr := [⟨0x10000, 8448⟩]

theorem sat_args : stackArg satState 0 = 1 ∧ stackArg satState 1 = 0x10000 ∧ stackArg satState 2 = 1056 ∧
    stackArg satState 3 = 0x5000 ∧ stackArg satState 4 = 16 := by
  decide

theorem sat (K : Nat) (hK : K ≤ 2 ^ 20) :
    ∃ s, (Spec.RsaPkcs1Sig.verifyPrecomputedContract abi (stk K)).pre s := by
  refine ⟨satState, ?_⟩
  have e : stk K = (frameBytes + K - 1) + 1 := by unfold stk frameBytes; omega_arith
  rw [e]
  sig_pre [Spec.RsaPkcs1Sig.verifyPrecomputedContract, Spec.RsaPkcs1Sig.verifyPrecomputedSig, abi, argRegs,
    stackArgs_five, List.append_eq]
  obtain ⟨a0, a1, a2, a3, a4⟩ := sat_args
  have hS : frameBytes + K - 1 + 1 = 2128 + K := by unfold frameBytes; omega_arith
  have hsp : (0x10000000000 : BitVec 64).toNat = 2 ^ 40 := by decide
  have hkb : ((0x10000000000 : BitVec 64) - BitVec.ofNat 64 (2128 + K)).toNat = 2 ^ 40 - (2128 + K) := by
    rw [BitVec.toNat_sub, hsp, BitVec.toNat_ofNat]; omega_arith
  have ha : stackArgAddr satState 0 = 0x10000000000 := by decide
  simp only [a0, a1, a2, a3, a4, hS, ha]
  have kd : ∀ (b : BitVec 64) (n : Nat), b.toNat + n ≤ 2 ^ 20 →
      Region.Disjoint ⟨0x10000000000 - BitVec.ofNat 64 (2128 + K), 2128 + K⟩ ⟨b, n⟩ := fun b n h =>
    Region.disjoint_of_le (.inr (by dsimp only; rw [hkb]; omega_arith)) (by dsimp only; rw [hkb]; omega_arith)
      (by dsimp only; omega_arith)
  refine ⟨by rw [hsp]; omega_arith, by decide, by decide, by decide, Region.disjoint_of_sep (by decide),
    Region.disjoint_of_sep (by decide), Region.disjoint_of_sep (by decide), Region.disjoint_of_sep (by decide),
    Region.disjoint_of_sep (by decide), Region.disjoint_of_sep (by decide), kd _ _ (by decide),
    kd _ _ (by decide), kd _ _ (by decide), kd _ _ (by decide), kd _ _ (by decide), kd _ _ (by decide),
    Region.disjoint_of_le (.inl (by dsimp only; rw [hkb, hsp]; omega_arith)) (by dsimp only; rw [hkb]; omega_arith)
      (by dsimp only; rw [hsp]; omega_arith),
    by decide, by decide, by decide, by decide, by decide, by decide, ⟨by decide, by decide⟩, by decide,
    by decide, by decide, by decide⟩

theorem code_verified (c : PdChecked) :
    Verified AArch64.target (code c.name c.code) (Spec.RsaPkcs1Sig.verifyPrecomputedContract abi (stk c.stack)) :=
  ⟨code_correct c, code_constantTime c, sat c.stack c.le⟩

end VG.Proof.RsaPkcs1Sig.AArch64.Pc

end

/-! # RSASSA-PKCS1-v1_5 with a precomputed key on AArch64: the functions as emitted

Each function of `Impl.RsaPkcs1Sig.AArch64.Fn`, with any implementation of
the RSA operation it calls, meets its contract in constant time and returns
without secret residue (`VerifiedScrubbed`), which is what its registration
binds. What the cleanup needs of the code is its own instructions',
evaluated once with nothing in the place of the function it calls, and the
implementation's (`CrtImpl.crtPSide`, `PublicImpl.side`). -/

@[expose] public section

namespace VG.Proof.RsaPkcs1Sig.AArch64

open VG VG.AArch64 VG.AArch64.Scrub VG.Proof.Rsa.AArch64

/-- `vg_rsa_pkcs1_sign_precomputed` as emitted, cleanup included. -/
theorem signPrecomputed_scrubbed (v : CrtImpl) :
    VerifiedScrubbed target (Impl.RsaPkcs1Sig.AArch64.Fn.signPrecomputed v.toCrt)
      (Spec.RsaPkcs1Sig.signPrecomputedContract abi (4400 + 16 * 4 + 144)) 32 := by
  obtain ⟨hs, hd⟩ := side_depth_of_fill2 (c := Impl.RsaPkcs1Sig.AArch64.Sign.codeP v.privPName v.privP)
    (a := .call v.privPName v.privP) (b := .block []) (da := 203) (db := 0) (d := 275)
    (e := Impl.RsaPkcs1Sig.AArch64.Sign.codeP "" (.block [])) (by kernel_rfl) (privP_side v) (privP_depth v)
    (by kernel_rfl) (Nat.le_refl _) (by kernel_rfl) (Nat.le_of_ble_eq_true (by kernel_rfl))
  replace hd := Nat.le_trans (Nat.mul_le_mul_left 16 hd) (by decide : 16 * _ ≤ 4400)
  exact framedArgs_recorded (d := 4) (stack := 4400) (Proof.RsaPkcs1Sig.signPrecomputed_local _) (verifiedScrubbedOfLC (W := 4400) (Sgn.signPrecomputed_verified (privPOf v)) (Proof.Rsa.AArch64.Scrub.pkcs1SignOk _)
    (by decide) hd hs (.inr (.inl rfl)))
    (recordable_scrubOfLC (by decide) hd hs) (Sgn.satisfiablePre 3456 (by decide))

/-- `vg_rsa_pkcs1_verify_precomputed` as emitted, cleanup included. -/
theorem verifyPrecomputed_scrubbed (v : PublicImpl) :
    VerifiedScrubbed target (Impl.RsaPkcs1Sig.AArch64.Fn.verifyPrecomputed v.name v.code)
      (Spec.RsaPkcs1Sig.verifyPrecomputedContract abi (2144 + 16 * 2 + 64)) 32 := by
  obtain ⟨hs, hd⟩ := side_depth_of_fill2 (c := Impl.RsaPkcs1Sig.AArch64.Precomputed.code v.name v.code)
    (a := .call v.name v.code) (b := .block []) (da := 0) (db := 0) (d := 134)
    (e := Impl.RsaPkcs1Sig.AArch64.Precomputed.code "" (.block [])) (by kernel_rfl) v.side (Nat.le_of_eq v.depth)
    (by kernel_rfl) (Nat.le_refl _) (by kernel_rfl) (Nat.le_of_ble_eq_true (by kernel_rfl))
  replace hd := Nat.le_trans (Nat.mul_le_mul_left 16 hd) (by decide : 16 * _ ≤ 2144)
  exact framedArgs_recorded (d := 2) (stack := 2144) (Proof.RsaPkcs1Sig.verifyPrecomputed_local _) (verifiedScrubbedOfC (W := 2144) (Pc.code_verified (pdOf v)) (Proof.Rsa.AArch64.Scrub.pkcs1VerifyOk _)
    (by decide) hd hs (.inr (.inl rfl)))
    (recordable_scrubOfC hd hs) (Pc.sat 112 (by decide))

/-- `vg_rsa_pkcs1_recover_precomputed` as emitted, cleanup included. -/
theorem recoverPrecomputed_scrubbed (v : PublicImpl) :
    VerifiedScrubbed target (Impl.RsaPkcs1Sig.AArch64.Fn.recoverPrecomputed v.name v.code)
      (Spec.RsaPkcs1Sig.recoverPrecomputedContract abi (2144 + 16 * 2 + 64)) 32 := by
  obtain ⟨hs, hd⟩ := side_depth_of_fill2 (c := Impl.RsaPkcs1Sig.AArch64.RecoverPrecomputed.code v.name v.code)
    (a := .call v.name v.code) (b := .block []) (da := 0) (db := 0) (d := 134)
    (e := Impl.RsaPkcs1Sig.AArch64.RecoverPrecomputed.code "" (.block [])) (by kernel_rfl) v.side
    (Nat.le_of_eq v.depth) (by kernel_rfl) (Nat.le_refl _) (by kernel_rfl) (Nat.le_of_ble_eq_true (by kernel_rfl))
  replace hd := Nat.le_trans (Nat.mul_le_mul_left 16 hd) (by decide : 16 * _ ≤ 2144)
  exact framedArgs_recorded (d := 2) (stack := 2144) (Proof.RsaPkcs1Sig.recoverPrecomputed_local _) (verifiedScrubbedOfC (W := 2144) (RecPc.code_verified (pdOf v)) (Proof.Rsa.AArch64.Scrub.pkcs1RecoverOk _)
    (by decide) hd hs (.inr (.inl rfl)))
    (recordable_scrubOfC hd hs) (RecPc.sat 112 (by decide))

end VG.Proof.RsaPkcs1Sig.AArch64
