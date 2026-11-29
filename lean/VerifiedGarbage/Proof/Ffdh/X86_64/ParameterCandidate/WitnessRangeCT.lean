module

public import VerifiedGarbage.Impl.Ffdh.X86_64.ParameterCandidate.WitnessRange
public import VerifiedGarbage.Proof.Ffdh.X86_64.ChecksCT
import VerifiedGarbage.Proof.Bignum.X86_64.CTMain
import VerifiedGarbage.Proof.Bignum.X86_64.CrtSel
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Impl.Ffdh.X86_64.ParameterCandidate.WitnessRange
meta import VerifiedGarbage.Proof.Ffdh.X86_64.ChecksCT
meta import VerifiedGarbage.Proof.Bignum.X86_64.CTMain
meta import VerifiedGarbage.Proof.Bignum.X86_64.CrtSel
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.RegionsSub
public import VerifiedGarbage.Proof.Ffdh.X86_64.ParameterCandidate.Prepared
public import VerifiedGarbage.Proof.MillerRabin.X86_64.Kernel
import VerifiedGarbage.Proof.Framework.Omega
public import VerifiedGarbage.Proof.Ffdh.X86_64.ParameterCandidate.WitnessMont

/-! ### `Ffdh.X86_64.ParameterCandidate.WitnessRoundCT`, which the modules that import this one used -/

section

/-! # FFDH parameter generation on x86-64: timing of the shared prepared round -/

@[expose] public section

namespace VG.Proof.Ffdh.X86_64.ParameterCandidate

open VG VG.X86_64 VG.Proof.Bignum VG.Proof.Bignum.X86_64
open VG.Impl.Bignum.X86_64.Public VG.Impl.Ffdh.X86_64.ParameterCandidate
open VG.Impl.RsaKeyGen.X86_64.Candidate
open VG.Proof.RsaKeyGen.X86_64
open VG.Proof.MlKem.X86_64 VG.Proof.MillerRabin.X86_64

structure RoundPublic where
  ws : Ws
  N : Nat
  a : Nat
  sp : Addr

def BeforeRound (p : RoundPublic) (s : State) : Prop :=
  ∃ mi, ModulusReady s p.ws.B p.ws.Z p.ws.w mi p.N ∧ MrDims p.ws.B p.ws.Z p.ws.w ∧
    slot p.ws.w 28 ≤ p.ws.Z ∧ Caller.Room s p.ws.B p.ws.Z ∧ s.gpr .rsp = p.sp ∧
    p.N % 2 = 1 ∧ 3 ≤ p.N ∧ wv s.mem p.ws.B (slot p.ws.w aXm) p.ws.w = p.a

private theorem beforeRound_mont (U : Muls) (p : RoundPublic) (s : State) (h : BeforeRound p s) :
    WP isa (U.mm aXm aXm aR2) s (Caller.Before ⟨p.ws, p.sp⟩) := by
  obtain ⟨mi, hr, hd, hz, hroom, hsp, ho, h3, ha⟩ := h
  refine WP.mono (callMont_ok U hr hd hroom ho (by omega_using [h3]) ha) fun t ⟨ht, hxm, _, k⟩ => ?_
  have hc : VG.Proof.RsaKeyGen.X86_64.MrCtx t p.ws.B p.ws.Z p.ws.w mi p.N
      (wv t.mem p.ws.B (slot p.ws.w aB) p.ws.w) := ⟨ht.good, ht.inv, ht.n, rfl, ht.r1, ht.rm1⟩
  have hst : t.gpr .rsp = s.gpr .rsp := k.gpr (by decide)
  exact ⟨mi, p.N, _, p.a, hc, ht.exponent, hd, hz,
    ⟨by rw [hst]; exact hroom.size, by rw [hst]; exact hroom.disjoint⟩,
    hst.trans hsp, ho, h3, hxm⟩

/-- The narrowed workspace of a multiplication, for its timing. -/
private theorem beforeRound_in (U : Muls) {p : RoundPublic} {s : State} (h : BeforeRound p s) :
    Covers [⟨p.ws.B, p.ws.Z⟩] s.wr ∧ (∀ r ∈ [(⟨p.ws.B, p.ws.Z⟩ : Region)], r.Disjoint (hole (s.gpr .rsp))) ∧
    (∃ t s', Exec isa (U.mm aXm aXm aR2).inline (s.withRegions [] [⟨p.ws.B, p.ws.Z⟩]) t s') ∧
    GoodW p.ws (s.withRegions [] [⟨p.ws.B, p.ws.Z⟩]) := by
  obtain ⟨mi, hr, hd, hz, hroom, hsp, ho, h3, ha⟩ := h
  refine ⟨covers_scr hr.good.scr (dims_pos hd), List.forall_mem_singleton.mpr (room_hole hroom), ?_,
    mi, good_narrow hr.good, hd.z⟩
  rw [U.inline]
  obtain ⟨t, s', he, -⟩ := witnessMont_ok U.mont hr.narrow hd ho (by omega_using [h3]) ha
  exact ⟨t, s', he⟩

private theorem mont_ct (U : Muls) : RelCT isa (Two BeforeRound) (U.mm aXm aXm aR2) fun _ _ => True := by
  refine RelCT.of_inline_in (N := Two GoodW) (U.ok _ _ _) ?_
    (by rw [U.inline]; exact U.mont.ct (o := aXm) (a := aXm) (b := aR2) (by unfold MmUse; decide))
  rintro s₁ s₂ ⟨p, h₁, h₂⟩
  obtain ⟨c₁, d₁, e₁, g₁⟩ := beforeRound_in U h₁
  obtain ⟨c₂, d₂, e₂, g₂⟩ := beforeRound_in U h₂
  have hs₁ : s₁.gpr .rsp = p.sp := h₁.choose_spec.2.2.2.2.1
  have hs₂ : s₂.gpr .rsp = p.sp := h₂.choose_spec.2.2.2.2.1
  exact ⟨_, _, c₁, c₂, d₁, d₂, e₁, e₂, hs₁.trans hs₂.symm, p.ws, g₁, g₂⟩

theorem witnessRound_ct (U : Muls) (K : Kernel) :
    RelCT isa (Two BeforeRound) (witnessRound U.mm K.run) fun _ _ => True := by
  unfold witnessRound
  exact RelCT.seq
    (two_post (mont_ct U) (beforeRound_mont U))
    (two_map (fun p : RoundPublic => (⟨p.ws, p.sp⟩ : Caller.Public)) (fun _ _ h => h) K.ct)

end VG.Proof.Ffdh.X86_64.ParameterCandidate

end

end

/-! # FFDH parameter generation on x86-64: timing of the uniform witness interval -/

@[expose] public section

namespace VG.Proof.Ffdh.X86_64.ParameterCandidate

open VG VG.X86_64 VG.Proof.Bignum.X86_64 VG.Proof.MlKem.X86_64
open VG.Impl.Bignum.X86_64 VG.Impl.Bignum.X86_64.Public
open VG.Impl.Rsa.X86_64.Crt (copyArr)
open VG.Impl.Ffdh.X86_64.Domain
open VG.Impl.Ffdh.X86_64.ParameterCandidate

theorem witnessRange_ct : RelCT isa (Two GoodW1) witnessRange fun _ _ => True := by
  unfold witnessRange VG.Impl.Ffdh.X86_64.Domain.rangeTest
  refine RelCT.seqs_append (by simp [VG.Impl.Ffdh.X86_64.Domain.range, VG.Impl.Ffdh.X86_64.Domain.gt1,
    VG.Impl.Ffdh.X86_64.Domain.ltP, ltArr, cmpArr, copyArr]) (by simp) ?_
  refine RelCT.seq (VG.Proof.Ffdh.X86_64.range_ct (a := aXm) (by decide) (by decide)
    (by taint_decide) (by taint_decide) (by taint_decide)) ?_
  exact RelCT.taint (A := taint) (Taint.ofRegs [])
    (fun _ _ _ => Taint.agree_ofRegs (by intro r hr; simp at hr)) (by taint_decide)

end VG.Proof.Ffdh.X86_64.ParameterCandidate
