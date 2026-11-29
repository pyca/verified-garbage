module

public import VerifiedGarbage.Proof.Dsa.X86_64.Parameters
public import VerifiedGarbage.Proof.Dsa.X86_64.Generation.Arith
public import VerifiedGarbage.Proof.Framework.X86_64.CallInlineIn
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
public import VerifiedGarbage.Proof.Framework.X86_64.Call

/-! # Share the domain checker without changing its arithmetic -/

@[expose] public section
namespace VG.Proof.Dsa.X86_64.Generation
open VG VG.X86_64 VG.Proof.Bignum VG.Proof.Bignum.X86_64 VG.Proof.MlKem.X86_64
open VG.Impl.Dsa.Layout

abbrev domainReturn (s : State) : Region := below (s.gpr .rsp) 192

theorem domainEntry_frame (s : State) : Frame [domainReturn s] s.mem s.callEntry.mem := by
  exact (Frame.refl _ _).writeW (r := domainReturn s) (by simp) _ (below_call _ (by decide) (by decide))

/-- What the checker needs, within its working space and the parameters, at
its entry. -/
theorem parameters_narrow {p : ParametersInput} {s : State} (h : ParametersPre p s)
    (hs : (domainReturn s).Disjoint ⟨p.base, usedBytes⟩)
    (hp : (domainReturn s).Disjoint ⟨s.gpr .rdi, p.params.length⟩) :
    ParametersPre p (s.callEntry.withRegions (byteRegions (s.gpr .rdi) p.params.length) [⟨p.base, usedBytes⟩]) ∧
      Covers (byteRegions (s.gpr .rdi) p.params.length ++ [⟨p.base, usedBytes⟩]) (s.rd ++ s.wr) ∧
      Covers [⟨p.base, usedBytes⟩] s.wr ∧
      ∀ r ∈ byteRegions (s.gpr .rdi) p.params.length ++ [⟨p.base, usedBytes⟩],
        (below (s.gpr .rsp) 16).Disjoint r := by
  have hlen : p.params.length < 2 ^ 64 := by
    rw [p.paramsLength]
    have hl := p.lengths
    unfold Spec.Dsa.lengthsValid at hl
    omega_using [hl]
  have hw : Covers [⟨p.base, usedBytes⟩] s.wr := by
    have hc := h.scratch.region (d := 0) (n := usedBytes) (Nat.le_of_eq (Nat.zero_add _)) (by decide)
    rw [show off p.base 0 = p.base by simp [off]] at hc
    exact Covers.one hc
  have sub := below_sub (sp := s.gpr .rsp) (a := 16) (b := 192) (by decide) (by decide)
  refine ⟨⟨Scr.of_mem (List.mem_singleton_self _) h.scratch.nowrap, ?_, ?_, ?_, ?_⟩,
    Covers.append_left (covers_byteRegions h.paramsSource.rd) hw.right, hw, fun r hr => ?_⟩
  · exact (State.callEntry_gpr s (by decide)).trans h.base
  · exact (State.callEntry_gpr s (by decide)).trans h.pLength
  · exact (State.callEntry_gpr s (by decide)).trans h.qLength
  · rw [State.withRegions_gpr, State.callEntry_gpr s (by decide)]
    refine ⟨fun i hi => ?_, ?_, h.paramsSource.out⟩
    · obtain ⟨r, hr, hc⟩ := in_byteRegions (p := s.gpr .rdi) hi
      exact ⟨r, List.mem_append_left _ hr, hc⟩
    intro i hi
    rw [State.withRegions_mem, domainEntry_frame s _ (by
      intro r hr hrx
      obtain rfl := List.mem_singleton.mp hr
      exact hp _ hrx (Offset.contains_base _ (by omega_using [hi]) (by omega_using [hlen, hi]))) ]
    exact h.paramsSource.val i hi
  · rcases List.mem_append.mp hr with hr | hr
    · exact disjoint_byteRegions (hp.sub_left sub) r hr
    · obtain rfl := List.mem_singleton.mp hr
      exact hs.sub_left sub

theorem domainCall_ok (A : SearchArith) {name : String} {p : ParametersInput} {s : State}
    (h : ParametersPre p s)
    (hs : (domainReturn s).Disjoint ⟨p.base, usedBytes⟩)
    (hp : (domainReturn s).Disjoint ⟨s.gpr .rdi, p.params.length⟩) :
    WP isa (.call name A.check) s fun t =>
      t.gpr .rax = BitVec.ofNat 64 (if Spec.Dsa.checkParametersBytes p.pLen p.qLen p.params then 1 else 0) ∧
      Frame [⟨p.base, usedBytes⟩, domainReturn s] s.mem t.mem ∧ Keep coreRegs s t := by
  obtain ⟨hn, hr, hw, hd⟩ := parameters_narrow h hs hp
  have sub := below_sub (sp := s.gpr .rsp) (a := 16) (b := 192) (by decide) (by decide)
  refine WP.mono (WP.call_inline_in A.checkOk hr hw hd (Q := ParametersPost p
      (s.callEntry.withRegions (byteRegions (s.gpr .rdi) p.params.length) [⟨p.base, usedBytes⟩])) ?_) ?_
  · rw [A.checkIn]
    refine WP.mono (parametersMain_ok A.M A.Sq hn) fun u hu => ⟨hu, fun x hx => ?_⟩
    apply hu.2.2.1 x
    by_contra hc
    exact hs x (sub x hx) (by change ofs p.base x + 1 ≤ usedBytes; omega_using [hc])
  · rintro t ⟨b, ⟨result, _, frame, keep⟩, hg, hsp, hrd, hwr, hm⟩
    refine ⟨(hg _ (by decide)).trans result, fun a ha => ?_, ?_, hrd, hwr⟩
    · have hB := ha ⟨p.base, usedBytes⟩ (by simp)
      have hS := ha (domainReturn s) (by simp)
      change ¬ ofs p.base a < usedBytes at hB
      rw [hm a fun hc => hS (sub a hc), frame a (by omega_using [hB]), State.withRegions_mem]
      exact domainEntry_frame s a (by intro r hr; obtain rfl := List.mem_singleton.mp hr; exact hS)
    · intro r hr
      by_cases h : r = .rsp
      · subst r; exact hsp
      · rw [hg r h, keep.gpr hr, State.withRegions_gpr]
        exact State.callEntry_gpr s h

end VG.Proof.Dsa.X86_64.Generation
