module

public import VerifiedGarbage.Impl.Dsa.X86_64.Generation.SeedSearch
public import VerifiedGarbage.Proof.Dsa.X86_64.Generation.Context
public import VerifiedGarbage.Proof.MlKem.X86_64.Wp
public import VerifiedGarbage.Proof.RsaOaep.X86_64.Basic
import VerifiedGarbage.Proof.Bignum.X86_64.Loop
import VerifiedGarbage.Proof.Dsa.X86_64.Generation.Memory
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.X86_64.Syms
import VerifiedGarbage.Proof.RsaOaep.X86_64.Mgf


/-! # Native phase chaining stops on retry or witness exhaustion -/

@[expose] public section
namespace VG.Proof.Dsa.X86_64.Generation
open VG VG.X86_64 VG.Proof.Bignum VG.Proof.Bignum.X86_64 VG.Proof.MlKem.X86_64
open VG.Proof.RsaOaep.X86_64 VG.Impl.RsaOaep.X86_64

theorem successStatus_ok {s : State} {F S : Addr} {V : Nat → Byte} {W : Nat → BitVec 64}
    (L : Lay s F S) (R : Rep s.mem F S V W) :
    WP isa (.block Impl.Dsa.X86_64.Generation.successStatus) s fun t =>
      t.zf = some (W 19 == 1) ∧ t.mem = s.mem ∧ Keep [.rax] s t := by
  refine WP.mono (WP.keep [.rax] (Q := fun t =>
      t.zf = some (W 19 == 1) ∧ t.mem = s.mem) (by
    xrun [Impl.Dsa.X86_64.Generation.successStatus, ea_sp, L.rsp, L.ld (d := 152) (by decide),
      R.slot (d := 152) (k := 19) rfl (by decide) rfl]
    rw [sub_beq_zero]) rfl) fun _ ⟨⟨hz, hm⟩, hk⟩ => ⟨hz, hm, hk⟩

theorem onSuccess_ok {s : State} {F S : Addr} {V : Nat → Byte} {W : Nat → BitVec 64}
    {next : Prog isa} {Q : State → Prop}
    (L : Lay s F S) (R : Rep s.mem F S V W)
    (accepted : ∀ t, t.mem = s.mem → Keep [.rax] s t → W 19 = 1 → t.syms = s.syms → WP isa next t Q)
    (rejected : ∀ t, t.mem = s.mem → Keep [.rax] s t → W 19 ≠ 1 → Q t) :
    WP isa (Impl.Dsa.X86_64.Generation.onSuccess next) s Q := by
  unfold Impl.Dsa.X86_64.Generation.onSuccess
  refine WP.seq (WP.mono_syms (successStatus_ok L R) fun t ⟨hz, hm, hk⟩ hy => ?_)
  by_cases h : W 19 = 1
  · refine WP.ite true (by simp only [eval, hz, h, beq_self_eq_true])
      (fun _ => accepted t hm hk h hy) (fun he => Bool.noConfusion he)
  · refine WP.ite false (by simp only [eval, hz, beq_eq_false_iff_ne.mpr h])
      (fun he => Bool.noConfusion he) (fun _ => WP.block_nil (rejected t hm hk h))

end VG.Proof.Dsa.X86_64.Generation

end

/-! # Phase dispatch retains the complete generation state -/

@[expose] public section
namespace VG.Proof.Dsa.X86_64.Generation
open VG VG.X86_64 VG.Proof.Bignum VG.Proof.Bignum.X86_64 VG.Proof.MlKem.X86_64
open VG.Proof.RsaOaep.X86_64

theorem GenerationMemory.congr {p : GenerationContext} {W : Nat → BitVec 64} {s t : State}
    (h : GenerationMemory p W s) (hm : t.mem = s.mem) (hk : Keep [.rax] s t) : GenerationMemory p W t := by
  obtain ⟨V, R⟩ := h.rep
  have Rt : Rep t.mem p.geo.F p.geo.hash V W := hm ▸ R
  have Lt := lay_of_rep h.layout R Rt rfl (hk.gpr (by decide)) hk.2.2
  exact h.frame Lt ⟨V, Rt⟩ (fun _ _ => rfl) (by rw [hm]; exact Frame.refl _ _) hk.2.1 hk.2.2

theorem onSuccess_generation_ok {p : GenerationContext} {W : Nat → BitVec 64} {s : State}
    {next : Prog isa} {Q : State → Prop} (h : GenerationMemory p W s)
    (accepted : ∀ t, GenerationMemory p W t → t.mem = s.mem → Keep [.rax] s t → W 19 = 1 →
      t.syms = s.syms → WP isa next t Q)
    (rejected : ∀ t, GenerationMemory p W t → t.mem = s.mem → Keep [.rax] s t → W 19 ≠ 1 → Q t) :
    WP isa (Impl.Dsa.X86_64.Generation.onSuccess next) s Q := by
  obtain ⟨V, R⟩ := h.rep
  exact onSuccess_ok h.layout R
    (fun t hm hk hs hy => accepted t (h.congr hm hk) hm hk hs hy)
    (fun t hm hk hs => rejected t (h.congr hm hk) hm hk hs)

end VG.Proof.Dsa.X86_64.Generation
