module

public import VerifiedGarbage.Proof.Framework.X86_64.GoForwardTables
public import VerifiedGarbage.Proof.Framework.X86_64.StackScratchConsts
import VerifiedGarbage.Proof.Framework.Covers
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.X86_64.Call
import VerifiedGarbage.Proof.Framework.X86_64.Frame
import VerifiedGarbage.Proof.Framework.X86_64.Reduce
import VerifiedGarbage.Proof.Framework.X86_64.ScrubSelFramed
public import VerifiedGarbage.Proof.Framework.X86_64.ScrubClearAll
import VerifiedGarbage.Proof.Framework.X86_64.ReduceClobbers

/-!
# A forwarding call in Go's frame record, for a function that reads tables of constants (x86-64)

`Verified.forwardConstsG` is `Verified.forwardG` (`ForwardCallG.lean`) for
a callee whose contract is under `abi.withConsts K`: its readable regions
end with the tables `K`, which the forwarding keeps readable
(`narrowFCG`). The run of the forwarding (`forward_runGX`) is
`forward_runG`'s with those regions added to the caller's and the callee's
readable regions (`widenRd`). `goVerifiedScrubbedForwardConstsG` frames such
code inside Go's record, as `goVerifiedScrubbedForwardFillGE` does code
under `abi`.
-/

@[expose] public section

namespace VG.X86_64

open VG.Impl.StackScratch.X86_64 VG.Impl.ForwardCall.X86_64

/-- `s` with the regions `X` after its readable regions. -/
def widenRd (X : List Region) (s : State) : State := s.withRegions (s.rd ++ X) s.wr

@[simp] theorem widenRd_gpr (X : List Region) (s : State) : (widenRd X s).gpr = s.gpr := rfl
@[simp] theorem widenRd_mem (X : List Region) (s : State) : (widenRd X s).mem = s.mem := rfl
@[simp] theorem widenRd_syms (X : List Region) (s : State) : (widenRd X s).syms = s.syms := rfl

section
variable {g : Nat} {sig : Sig} {pre : Curry (sig.words 64) (Mem → Prop)} {post : sig.Post 64}
  {wa : Bool} {stack bytes : Nat} {leak : Option (Curry (sig.words 64) (Mem → List Nat))}

/-- `forward_runG`, with the regions `X` readable from the caller's state
and the callee's. -/
theorem forward_runGX {name : String} {body : Prog isa} (hk : 6 ≤ (sig.words abi.ptrBits).length)
    (hm : 0 < nStack sig) (hb : 8 * nStack sig ≤ bytes ∧ bytes < 4096 ∧ bytes % 8 = 0) (hg : g < 4096)
    (hst : stack + bytes + 16 ≤ 2 ^ 64) (hsafe : SpSafe body) (hd : body.x86_64Depth ≤ stack) {s : State}
    (hs : (sig.contract (abiG g) pre post wa (stack + bytes + 8) leak).pre s) (X : List Region)
    {t : List Leak} {s₃ : State}
    (he : Exec isa body (widenRd X (narrowFG g sig bytes s)) t s₃) (ha : abiPreserved (widenRd X (narrowFG g sig bytes s)) s₃) :
    Exec isa (forwardG bytes g (nStack sig) name body) (widenRd X s) (fwdTraceG bytes g (nStack sig) (s.gpr .rsp) t)
        (fwdFinal bytes (widenRd X s) s₃) ∧
      abiPreserved (widenRd X s) (fwdFinal bytes (widenRd X s) s₃) ∧
      (fwdFinal bytes (widenRd X s) s₃).mem = lose s₃.mem (s.gpr .rsp - BitVec.ofNat 64 bytes) bytes s₃.unknowns ∧
      (fwdFinal bytes (widenRd X s) s₃).gpr .rax = s₃.gpr .rax := by
  obtain ⟨hb, hb1, hb2⟩ := hb
  obtain ⟨hrun, hrd', hwr', -, -, hgw, hfw, -⟩ := fwdState_runG hs hk hb hb1 hg
  obtain ⟨hrsp, hg, hmx, -, hf⟩ := narrowF_factsG hk hb hb1 hg hs
  have hout := fwd_outG hk hs
  rw [pre_argsG hk] at hs
  obtain ⟨⟨hwf, -⟩, hrd, hwr, -, hres, -, -⟩ := hs
  have hsb : stack + bytes + 8 ≤ (s.gpr .rsp).toNat := by rcases hwf with h | h <;> omega_using [h]
  have hF : s.gpr .rsp - BitVec.ofNat 64 bytes - 8 = s.gpr .rsp - BitVec.ofNat 64 (bytes + 8) := by
    rw [BitVec.ofNat_add, BitVec.sub_sub]; rfl
  let w := fwdStateG g sig bytes s
  have hwrsp : w.gpr .rsp = s.gpr .rsp - BitVec.ofNat 64 bytes :=
    (hgw .rsp (by decide)).trans (allocState_rsp' _ _)
  -- The frame's push.
  have hpush : isa.push (.subRsp bytes) (widenRd X s) = some (allocState bytes (widenRd X s)) := by
    simp only [isa, push, allocState, widenRd_gpr]
    exact ite_eq_left ⟨by omega_using [hb, hm], (show bytes ≤ frameMax by unfold frameMax; omega_using [hb1]), hb2, by omega_using [hsb]⟩
  -- The callee's regions are within the caller's and the frame.
  have hbufR : ∀ a ∈ Sig.bufs sig.params (allArgsG g sig s), a.2 = false → a.1 ∈ s.rd := fun a ha h => by
    rw [hrd]
    exact List.mem_map.mpr ⟨a, List.mem_filter.mpr ⟨List.mem_append_left _ (List.mem_append_left _ ha),
      by simp [h]⟩, rfl⟩
  have hlistR : ∀ a ∈ (Sig.lists 64 s.mem sig.params (allArgsG g sig s)).map (fun r => (r, false)),
      a.1 ∈ s.rd := fun a ha => by
    rw [hrd]
    obtain ⟨r, -, rfl⟩ := List.mem_map.mp ha
    exact List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨List.mem_append_left _ (List.mem_append_right _ ha),
      rfl⟩, rfl⟩
  have hbufW : ∀ a ∈ Sig.bufs sig.params (allArgsG g sig s), a.2 = true → a.1 ∈ s.wr := fun a ha h => by
    rw [hwr]
    exact List.mem_map.mpr ⟨a, List.mem_filter.mpr ⟨List.mem_append_left _ (List.mem_append_left _ ha), h⟩,
      rfl⟩
  have hcovW : Covers (((fwdRegionsG g sig bytes s).filter (·.2)).map (·.1)) w.wr := by
    rw [hwr']
    refine Covers.of_forall fun r hr => ?_
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
    obtain ⟨ha, hf'⟩ := List.mem_filter.mp ha
    simp only [fwdRegionsG, bufRegionsG, List.mem_append, List.mem_singleton] at ha
    rcases ha with (ha | ha) | rfl
    · exact Covers.of_mem fun x hx => by
        simp only [List.mem_singleton] at hx; subst hx; exact List.mem_cons_of_mem _ (hbufW a ha hf')
    · obtain ⟨r, -, rfl⟩ := List.mem_map.mp ha; simp at hf'
    · simp at hf'
  have hcovR : Covers (((fwdRegionsG g sig bytes s).filter (!·.2)).map (·.1)) (w.rd ++ w.wr) := by
    rw [hrd', hwr']
    refine Covers.of_forall fun r hr => ?_
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
    obtain ⟨ha, hf'⟩ := List.mem_filter.mp ha
    simp only [fwdRegionsG, bufRegionsG, List.mem_append, List.mem_singleton] at ha
    rcases ha with (ha | ha) | rfl
    · exact Covers.left (Covers.of_mem fun x hx => by
        simp only [List.mem_singleton] at hx; subst hx; exact hbufR a ha (by simpa using hf'))
    · exact Covers.left (Covers.of_mem fun x hx => by
        simp only [List.mem_singleton] at hx; subst hx; exact hlistR a ha)
    · exact Covers.right (Covers.one ⟨_, List.mem_cons_self .., Offset.contains_below _ (a := bytes)
        (b := bytes) (Nat.le_refl _) (by omega_using [hb]) (by omega_using [hb1])⟩)
  -- The tables' regions `X` are readable from the caller's state too.
  let wX := w.withRegions (s.rd ++ X) (allocState bytes s).wr
  have hcovR' : Covers (((fwdRegionsG g sig bytes s).filter (!·.2)).map (·.1) ++ X) (wX.rd ++ wX.wr) := by
    refine Covers.append_left (Covers.trans hcovR (Covers.of_mem fun r hr => ?_))
      (Covers.of_mem fun r hr => List.mem_append_left _ (List.mem_append_right _ hr))
    show r ∈ (s.rd ++ X) ++ (allocState bytes s).wr
    rw [hrd', hwr'] at hr
    rcases List.mem_append.mp hr with hr | hr
    · exact List.mem_append_left _ (List.mem_append_left _ hr)
    · exact List.mem_append_right _ hr
  have hcovW' : Covers (((fwdRegionsG g sig bytes s).filter (·.2)).map (·.1)) wX.wr := by
    show Covers _ (allocState bytes s).wr
    rw [← hwr']; exact hcovW
  have hwXrsp : wX.gpr .rsp = s.gpr .rsp - BitVec.ofNat 64 bytes := hwrsp
  have hw := Exec.widen he (rd := wX.rd) (wr := wX.wr) (Covers.append_left hcovR' (Covers.right hcovW')) hcovW'
  rw [show (widenRd X (narrowFG g sig bytes s)).withRegions wX.rd wX.wr = wX.callEntry from rfl,
    show wX.rd = s.rd ++ X from rfl,
    show wX.wr = (⟨s.gpr .rsp - BitVec.ofNat 64 bytes, bytes⟩ :: s.wr) from rfl] at hw
  have hblk : Exec isa (.block (copies (bytes + g) (nStack sig))) (allocState bytes (widenRd X s))
      (copyDTrace (bytes + g) ((allocState bytes s).gpr .rsp) (nStack sig)) wX := by
    have h0 := Exec.widen (Exec.block (M := isa) hrun) (rd := s.rd ++ X) (wr := (allocState bytes s).wr)
      (Covers.append (Covers.of_mem fun r hr => List.mem_append_left _ hr) (Covers.refl _)) (Covers.refl _)
    rw [show (fwdStateG g sig bytes s).withRegions (s.rd ++ X) (allocState bytes s).wr = wX from rfl] at h0
    exact h0
  -- The return.
  have hrsp₃ : s₃.gpr .rsp = s.gpr .rsp - BitVec.ofNat 64 bytes - 8 :=
    (ha.1 .rsp (by simp [calleeSaved])).trans hrsp
  have hret : isa.ret wX.callEntry (s₃.withRegions (s.rd ++ X) (⟨s.gpr .rsp - BitVec.ofNat 64 bytes, bytes⟩ :: s.wr)) =
      some ((s₃.withRegions (s.rd ++ X) (⟨s.gpr .rsp - BitVec.ofNat 64 bytes, bytes⟩ :: s.wr)).setReg .rsp (s₃.gpr .rsp + 8)) := by
    simp only [isa, ret, State.withRegions_gpr, State.withRegions_mem]
    refine ite_eq_left ⟨by rw [hrsp₃, State.callEntry_rsp, hwXrsp], ?_⟩
    have := ha.2.1
    rw [hrsp₃]
    simp only [widenRd, narrowFG, State.withRegions_gpr, State.withRegions_mem, State.callEntry_rsp] at this
    rw [State.callEntry_rsp, hwXrsp]
    rw [hwrsp] at this
    exact this
  -- The pop.
  have hpop : isa.pop (.addRsp bytes) (allocState bytes (widenRd X s))
      (((s₃.withRegions (s.rd ++ X) (⟨s.gpr .rsp - BitVec.ofNat 64 bytes, bytes⟩ :: s.wr)).setReg .rsp (s₃.gpr .rsp + 8))) = some (fwdFinal bytes (widenRd X s) s₃) := by
    have h4 : ((s₃.withRegions (s.rd ++ X) (⟨s.gpr .rsp - BitVec.ofNat 64 bytes, bytes⟩ :: s.wr)).setReg .rsp (s₃.gpr .rsp + 8)).gpr .rsp =
        (allocState bytes (widenRd X s)).gpr .rsp := by
      simp only [State.setReg, ite_true, hrsp₃, allocState_rsp', BitVec.sub_add_cancel, widenRd_gpr]
    have h5 : ((s₃.withRegions (s.rd ++ X) (⟨s.gpr .rsp - BitVec.ofNat 64 bytes, bytes⟩ :: s.wr)).setReg .rsp (s₃.gpr .rsp + 8)).wr = (allocState bytes (widenRd X s)).wr := by
      rfl
    have h6 : (allocState bytes (widenRd X s)).wr.head? = some ⟨(allocState bytes (widenRd X s)).gpr .rsp, bytes⟩ := by
      simp [allocState, State.setReg, State.setFlags]
    simp only [isa, pop]
    rw [ite_eq_left ⟨by omega_using [hb, hm], (show bytes ≤ frameMax by unfold frameMax; omega_using [hb1]), hb2, h4, h5, h6⟩]
    simp only [fwdFinal, State.setReg, addRspFlags_gpr, State.withRegions, ite_true]
    rfl
  have hex : Exec isa (forwardG bytes g (nStack sig) name body) (widenRd X s) _ _ :=
    Exec.frame hpush (Exec.seq hblk (Exec.call (name := name) (call_callEntry wX) hw hret)) hpop
  have hwrsp' : (fwdStateG g sig bytes s).gpr .rsp = s.gpr .rsp - BitVec.ofNat 64 bytes := hwrsp
  simp only [isa, reduceAddrs, List.map_nil, List.nil_append, List.append_nil, allocState_rsp',
    List.map_cons, State.withRegions_gpr, hrsp₃, hwXrsp] at hex
  have h8 : s₃.gpr .rsp + 8 = s.gpr .rsp - BitVec.ofNat 64 bytes := by
    rw [hrsp₃, BitVec.sub_add_cancel]
  refine ⟨hex, ⟨fun q hq => ?_, ?_, ?_⟩, by show lose _ (s₃.gpr .rsp + 8) _ _ = _; rw [h8], ?_⟩
  · -- The callee-saved registers.
    simp only [fwdFinal, State.setReg, addRspFlags_gpr, State.withRegions_gpr, widenRd_gpr]
    by_cases hqs : q = .rsp
    · subst hqs; simp only [ite_true, hrsp₃]
      rw [BitVec.sub_add_cancel, BitVec.sub_add_cancel]
    · simp only [hqs, ite_false]
      have hqa : q ≠ .rax := fun h => by subst h; simp [calleeSaved] at hq
      rw [ha.1 q hq, widenRd_gpr, hg q hqa hqs]
  · -- The return address: the callee writes only its regions and below its `rsp`.
    have hfs := Exec.stackFrame hsafe he (by omega_using [hd, hst])
    show (lose s₃.mem (s₃.gpr .rsp + 8) bytes s₃.unknowns).readW (s.gpr .rsp) 64 = s.mem.readW (s.gpr .rsp) 64
    have hR : ∀ {x k : Nat}, x ≤ stack + bytes + 8 → stack + bytes + 8 - x + k ≤ stack + bytes + 8 →
        (⟨s.gpr .rsp, 8⟩ : Region).Disjoint ⟨s.gpr .rsp - BitVec.ofNat 64 x, k⟩ := fun hx hk' =>
      (Offset.base_disjoint_below _ (n := stack + bytes + 8) (k := 8) (by omega_using [hst])).sub_right
        (Offset.sub_below _ hx hk')
    rw [(lose_frame _ _ _ _).readW (r := ⟨s.gpr .rsp, 8⟩) (Region.contains_self _ _) (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; rw [h8]
      exact hR (by omega_using []) (by omega_using [hb])) (by decide)]
    rw [hfs.readW (r := ⟨s.gpr .rsp, 8⟩) (Region.contains_self _ _) ?_ (by decide)]
    · exact hf.readW (Region.contains_self _ _) (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr; rw [hF]
        exact hR (by omega_using []) (by omega_using [hb])) (by decide)
    · intro r hr
      rcases List.mem_append.mp hr with hr | hr
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
        obtain ⟨ha, hf'⟩ := List.mem_filter.mp ha
        simp only [fwdRegionsG, List.mem_append, List.mem_singleton] at ha
        rcases ha with ha | rfl
        · exact hres _ (List.mem_cons_self ..) a (List.mem_append_left _ ha)
        · simp at hf'
      · simp only [List.mem_singleton] at hr; subst hr
        rw [widenRd_gpr, hrsp, hF]
        show (⟨s.gpr .rsp, 8⟩ : Region).Disjoint
          ⟨s.gpr .rsp - BitVec.ofNat 64 (bytes + 8) - BitVec.ofNat 64 body.x86_64Depth, body.x86_64Depth⟩
        rw [BitVec.sub_sub, ← BitVec.ofNat_add]
        exact hR (by omega_using [hd]) (by omega_using [hd])
  · -- MXCSR.
    show s₃.mxcsr.extractLsb' 6 10 = s.mxcsr.extractLsb' 6 10
    rw [ha.2.2]
    show (narrowFG g sig bytes s).mxcsr.extractLsb' 6 10 = _
    rw [hmx]
  · simp [fwdFinal, State.setReg]



end

/-! ## Tables of constants under `abiG g` -/

theorem constRegs_length (K : List (String × List (BitVec 64))) (s : State) :
    (constRegs K s).length = K.length := by
  simp [constRegs, Abi.constRegions]

/-- `s` is `s` without the tables' regions, with them added back. -/
theorem widenRd_strip {K : List (String × List (BitVec 64))} {s : State}
    (h : s.rd.drop (s.rd.length - K.length) = constRegs K s) :
    widenRd (constRegs K s) (stripConsts K s) = s := by
  rw [← h]
  cases s
  simp only [widenRd, stripConsts, State.withRegions, List.take_append_drop]

theorem strip_widenRd {K : List (String × List (BitVec 64))} {X : List Region} (hX : X.length = K.length)
    (t : State) : stripConsts K (widenRd X t) = t := by
  cases t
  simp [stripConsts, widenRd, State.withRegions, hX]

section
variable {g : Nat} {sig : Sig} {c₀ : String × List (BitVec 64)} {cs : List (String × List (BitVec 64))}
  {pre : Curry (sig.words 64) (Mem → Prop)} {post : sig.Post 64} {wa : Bool}
  {st : Nat} {leak : Option (Curry (sig.words 64) (Mem → List Nat))}

theorem args_stripConstsG {K : List (String × List (BitVec 64))} {ws : List Nat} {vals : State → List (BitVec 64)}
    (h : (abiG g).args ws = some vals) (s : State) : vals (stripConsts K s) = vals s := by
  simp only [abiG] at h
  split at h
  · cases h; rfl
  · cases h; rfl

theorem withConstsG_ptrBits : ((abiG g).withConsts (c₀ :: cs)).ptrBits = 64 := rfl
theorem abiG_ptrBits64 : (abiG g).ptrBits = 64 := rfl
theorem withConstsG_args : ((abiG g).withConsts (c₀ :: cs)).args = (abiG g).args := rfl
theorem withConstsG_argArea : ((abiG g).withConsts (c₀ :: cs)).argArea = (abiG g).argArea := rfl
theorem withConstsG_reserved : ((abiG g).withConsts (c₀ :: cs)).reserved = (abiG g).reserved := rfl
theorem withConstsG_mem : ((abiG g).withConsts (c₀ :: cs)).mem = (abiG g).mem := rfl
theorem withConstsG_wr : ((abiG g).withConsts (c₀ :: cs)).wr = (abiG g).wr := rfl
theorem withConstsG_rd :
    ((abiG g).withConsts (c₀ :: cs)).rd = fun s => s.rd.take (s.rd.length - (c₀ :: cs).length) := rfl
theorem withConstsG_wf :
    ((abiG g).withConsts (c₀ :: cs)).wf = fun ws n s => (abiG g).wf ws n s ∧ ConstsOk (c₀ :: cs) n s := rfl
theorem withConstsG_pub : ((abiG g).withConsts (c₀ :: cs)).pub = fun s₁ s₂ =>
    (abiG g).pub s₁ s₂ ∧ ∀ c ∈ c₀ :: cs, s₁.syms c.1 = s₂.syms c.1 := rfl

/-- `pre_consts` under `abiG g`. -/
theorem pre_constsG {s : State} :
    (sig.contract ((abiG g).withConsts (c₀ :: cs)) pre post wa st leak).pre s ↔
      (sig.contract (abiG g) pre post wa st leak).pre (stripConsts (c₀ :: cs) s) ∧ ConstsOk (c₀ :: cs) st s := by
  dsimp only [Sig.contract, withConstsG_args, withConstsG_rd, withConstsG_wr, withConstsG_wf, withConstsG_mem,
    withConstsG_argArea, withConstsG_reserved, withConstsG_ptrBits, abiG_ptrBits64]
  cases h : (abiG g).args ((sig.words 64).map (·.bits 64)) with
  | none => simp
  | some vals =>
    dsimp only
    rw [args_stripConstsG h]
    constructor
    · rintro ⟨⟨hw, hd, hh, ht⟩, hrd, hwr, hpw, hres, hnw, hpr⟩
      exact ⟨⟨hw, hrd, hwr, hpw, hres, hnw, hpr⟩, hd, hh, ht⟩
    · rintro ⟨⟨hw, hrd, hwr, hpw, hres, hnw, hpr⟩, hd, hh, ht⟩
      exact ⟨⟨hw, hd, hh, ht⟩, hrd, hwr, hpw, hres, hnw, hpr⟩

theorem post_constsG {s s' : State} :
    (sig.contract ((abiG g).withConsts (c₀ :: cs)) pre post wa st leak).post s s' ↔
      (sig.contract (abiG g) pre post wa st leak).post s s' := Iff.rfl

/-- `pub_consts` under `abiG g`. -/
theorem pub_constsG {s₁ s₂ : State} :
    (sig.contract ((abiG g).withConsts (c₀ :: cs)) pre post wa st leak).pub s₁ s₂ ↔
      (sig.contract (abiG g) pre post wa st leak).pub s₁ s₂ ∧ ∀ c ∈ c₀ :: cs, s₁.syms c.1 = s₂.syms c.1 := by
  dsimp only [Sig.contract, withConstsG_args, withConstsG_pub, withConstsG_mem, withConstsG_ptrBits, abiG_ptrBits64]
  generalize (abiG g).args ((sig.words 64).map (·.bits 64)) = o
  cases o with
  | none => simp
  | some vals =>
    cases leak with
    | none =>
      constructor
      · rintro ⟨⟨hp, hs⟩, ha, hd⟩; exact ⟨⟨hp, ha, hd⟩, hs⟩
      · rintro ⟨⟨hp, ha, hd⟩, hs⟩; exact ⟨⟨hp, hs⟩, ha, hd⟩
    | some f =>
      constructor
      · rintro ⟨⟨⟨hp, hs⟩, hl⟩, ha, hd⟩; exact ⟨⟨⟨hp, hl⟩, ha, hd⟩, hs⟩
      · rintro ⟨⟨⟨hp, hl⟩, ha, hd⟩, hs⟩; exact ⟨⟨⟨hp, hs⟩, hl⟩, ha, hd⟩

end

namespace Scrub

theorem scrubAbiCore_abiG_consts (g : Nat) (K : List (String × List (BitVec 64))) :
    ScrubAbiCore ((abiG g).withConsts K) := by
  cases K with
  | nil => exact scrubAbiCore_abiG g
  | cons c cs =>
    refine ⟨rfl, rfl, fun _ => rfl, fun ws n s h => ?_, fun _ _ h => (scrubAbiCore_abiG g).pub _ _ h.1,
      fun _ => rfl, fun _ => rfl, fun _ _ h => List.mem_of_mem_take h, abiG_args_len g, abiG_argRo g⟩
    obtain ⟨hw, hdrop, -, hdis, -⟩ := h
    refine ⟨abiG_wf_stack hw, fun r hr hn q hq => ?_⟩
    have hr' : r ∈ ((abiG g).rd s).drop (((abiG g).rd s).length - (c :: cs).length) := by
      change r ∈ (abiG g).rd s at hr
      rw [← List.take_append_drop (((abiG g).rd s).length - (c :: cs).length) ((abiG g).rd s)] at hr
      rcases List.mem_append.mp hr with h | h
      · exact absurd h hn
      · exact h
    rw [hdrop] at hr'
    exact ((hdis r hr').2.2 q hq).symm

theorem scrubAbiCore_abiG_constsFns (g : Nat) (K : List (String × List (BitVec 64))) (x : String)
    (xs : List String) : ScrubAbiCore (((abiG g).withConsts K).withFns (x :: xs)) :=
  let h := scrubAbiCore_abiG_consts g K
  ⟨h.ptrBits, h.reserved, h.wr, h.wf, fun _ _ hp => h.pub _ _ hp.1, h.mem, h.ret, h.rdSub, h.argsLen, h.argRo⟩

end Scrub

/-! ## The forwarding call -/

section
variable {g : Nat} {sig : Sig} {c₀ : String × List (BitVec 64)} {cs : List (String × List (BitVec 64))}
  {pre : Curry (sig.words 64) (Mem → Prop)} {post : sig.Post 64}
  {wa : Bool} {stack bytes : Nat} {leak : Option (Curry (sig.words 64) (Mem → List Nat))}

/-- The state the callee runs from: `narrowFG` of the caller's state without
the tables' regions, with them readable again. -/
abbrev narrowFCG (g : Nat) (sig : Sig) (bytes : Nat) (K : List (String × List (BitVec 64))) (s : State) : State :=
  widenRd (constRegs K s) (narrowFG g sig bytes (stripConsts K s))

/-- The caller's precondition under `(abiG g).withConsts` gives the callee's
under `abi.withConsts` in `narrowFCG`: the copies and the return address
lie in the stack the caller's contract reserves, apart from the tables. -/
theorem narrowFC_preG (hk : 6 ≤ (sig.words abi.ptrBits).length) (hm : 0 < nStack sig)
    (hb : 8 * nStack sig ≤ bytes) (hb1 : bytes < 4096) (hg : g < 4096)
    (hpre : ∀ vs m₁ m₂, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      (∀ r ∈ Sig.lists abi.ptrBits m₁ sig.params vs, ∀ a, r.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) pre vs m₁ → Curry.apply (sig.words abi.ptrBits) pre vs m₂)
    {s : State} (hs : (sig.contract ((abiG g).withConsts (c₀ :: cs)) pre post wa (stack + bytes + 8) leak).pre s) :
    (sig.contract (abi.withConsts (c₀ :: cs)) pre post wa stack leak).pre (narrowFCG g sig bytes (c₀ :: cs) s) := by
  obtain ⟨hs0, hd, hh, ht, hal⟩ := pre_constsG.mp hs
  obtain ⟨hrsp, -, -, -, hF⟩ := narrowF_factsG hk hb hb1 hg hs0
  have hsb : stack + bytes + 8 ≤ (s.gpr .rsp).toNat := by
    have := ((pre_argsG hk).mp hs0).1.1
    simp only [stripConsts_gpr] at this
    rcases this with h | h <;> omega_using [h]
  have hR : below (s.gpr .rsp) (stack + bytes + 8) ∈ abi.reserved (stack + bytes + 8) s :=
    reserved_below (stack := stack + bytes) (bytes := 8) (by omega_using []) s
  have hsy : constRegs (c₀ :: cs) (narrowFCG g sig bytes (c₀ :: cs) s) = constRegs (c₀ :: cs) s := by
    simp only [constRegs, widenRd_syms, narrowF_symsG]; rfl
  have hE : s.gpr .rsp - BitVec.ofNat 64 bytes - 8 = s.gpr .rsp - BitVec.ofNat 64 (bytes + 8) := by
    rw [BitVec.ofNat_add, BitVec.sub_sub]; rfl
  simp only [stripConsts_gpr, stripConsts_mem] at hrsp hF
  -- The tables lie apart from the frame and the copies.
  have hout : ∀ t ∈ constRegs (c₀ :: cs) s, ∀ {x k : Nat}, x ≤ stack + bytes + 8 →
      stack + bytes + 8 - x + k ≤ stack + bytes + 8 →
      t.Disjoint ⟨s.gpr .rsp - BitVec.ofNat 64 x, k⟩ := fun t ht' _ _ hx hk' =>
    ((ht t ht').2.2 _ hR).sub_right (Offset.sub_below _ hx hk')
  refine pre_consts.mpr ⟨?_, ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [strip_widenRd (constRegs_length _ _)]
    exact narrowF_preG hk hm hb hb1 hg hpre hs0
  · rw [hsy]
    show ((narrowFG g sig bytes (stripConsts (c₀ :: cs) s)).rd ++ constRegs (c₀ :: cs) s).drop
      (((narrowFG g sig bytes (stripConsts (c₀ :: cs) s)).rd ++ constRegs (c₀ :: cs) s).length - (c₀ :: cs).length) = _
    rw [List.length_append, constRegs_length, Nat.add_sub_cancel]
    exact List.drop_left
  · intro c hc i hi
    have hct : (⟨s.syms c.1, 8 * c.2.length⟩ : Region) ∈ constRegs (c₀ :: cs) s :=
      List.mem_map.mpr ⟨c, hc, rfl⟩
    have h64 : 8 * c.2.length ≤ 2 ^ 64 := Nat.le_trans (Nat.le_add_left _ _) (ht _ hct).1
    show (narrowFG g sig bytes (stripConsts (c₀ :: cs) s)).mem.readW
      ((narrowFG g sig bytes (stripConsts (c₀ :: cs) s)).syms c.1 + BitVec.ofNat 64 (8 * i)) 64 = _
    rw [narrowF_symsG]
    show (narrowFG g sig bytes (stripConsts (c₀ :: cs) s)).mem.readW (s.syms c.1 + BitVec.ofNat 64 (8 * i)) 64 = _
    rw [hF.readW (r := ⟨s.syms c.1, 8 * c.2.length⟩)
      (Offset.contains_base _ (d := 8 * i) (n := 64 / 8) (by omega_using [hi]) (by omega_using [hi, h64]))
      (fun r hr => ?_) (by decide)]
    · exact hh c hc i hi
    · simp only [List.mem_singleton] at hr; subst hr
      rw [hE]
      exact hout _ hct (by omega_using []) (by omega_using [hb])
  · intro t ht'
    rw [hsy] at ht'
    refine ⟨(ht t ht').1, fun r hr => ?_, fun r hr => ?_⟩
    · -- The callee's writable regions are writable buffers of the caller.
      have hwr := ((pre_argsG hk).mp hs0).2.2.1
      show t.Disjoint r
      simp only [widenRd, State.withRegions, narrowFG] at hr
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
      obtain ⟨ha, hf'⟩ := List.mem_filter.mp ha
      simp only [fwdRegionsG, bufRegionsG, List.mem_append, List.mem_singleton] at ha
      rcases ha with (ha | ha) | rfl
      · refine (ht t ht').2.1 a.1 ?_
        show a.1 ∈ (stripConsts (c₀ :: cs) s).wr
        rw [hwr]
        exact List.mem_map.mpr ⟨a, List.mem_filter.mpr ⟨List.mem_append_left _ (List.mem_append_left _ ha), hf'⟩,
          rfl⟩
      · obtain ⟨r, -, rfl⟩ := List.mem_map.mp ha; simp at hf'
      · simp at hf'
    · -- The callee's reserved stack lies within the caller's.
      have hr' : r ∈ (⟨s.gpr .rsp - BitVec.ofNat 64 (bytes + 8), 8⟩ ::
          stackBelow (s.gpr .rsp - BitVec.ofNat 64 (bytes + 8)) stack : List Region) := by
        have : (narrowFCG g sig bytes (c₀ :: cs) s).gpr .rsp = s.gpr .rsp - BitVec.ofNat 64 (bytes + 8) := by
          rw [widenRd_gpr, hrsp, hE]
        simp only [abi] at hr; rw [this] at hr; exact hr
      rcases List.mem_cons.mp hr' with rfl | hr'
      · exact hout t ht' (by omega_using []) (by omega_using [])
      · rcases Nat.eq_zero_or_pos stack with h0 | h0
        · subst h0; simp [stackBelow] at hr'
        · rw [stackBelow_pos _ h0, List.mem_singleton] at hr'; subst hr'
          have hbb := below_below (s.gpr .rsp) (bytes + 8) stack
          rw [← Nat.add_assoc] at hbb
          exact ((ht t ht').2.2 _ hR).sub_right hbb
  · intro t ht'
    rw [hsy] at ht'
    exact hal t ht'


/-- `Verified.forwardG`, for a callee that reads the tables of constants
`c₀ :: cs` (`Abi.withConsts`): the forwarding keeps their regions readable
and writes only the stack below the caller's `rsp`, apart from them. -/
theorem Verified.forwardConstsG {name : String} {body : Prog isa}
    (h : Verified target body (sig.contract (abi.withConsts (c₀ :: cs)) pre post wa stack leak))
    (hk : 6 ≤ (sig.words abi.ptrBits).length) (hm : 0 < nStack sig)
    (hb : 8 * nStack sig ≤ bytes ∧ bytes < 4096 ∧ bytes % 8 = 0) (hg : g < 4096)
    (hst : stack + bytes + 16 ≤ 2 ^ 64)
    (hsp : body.all (fun i => !isa.writesSp i) = true) (hd : body.x86_64Depth ≤ stack)
    (hpre : ∀ vs m₁ m₂, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      (∀ r ∈ Sig.lists abi.ptrBits m₁ sig.params vs, ∀ a, r.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) pre vs m₁ → Curry.apply (sig.words abi.ptrBits) pre vs m₂)
    (hpost : ∀ vs m₁ m₂ m' r, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      (∀ r ∈ Sig.lists abi.ptrBits m₁ sig.params vs, ∀ a, r.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) pre vs m₁ → Curry.apply (sig.words abi.ptrBits) pre vs m₂ →
      Curry.apply (sig.words abi.ptrBits) post vs m₁ m' r →
        Curry.apply (sig.words abi.ptrBits) post vs m₂ m' r)
    (hpostOut : ∀ vs m m₁ m₂ r, vs.length = (sig.words abi.ptrBits).length →
      Curry.apply (sig.words abi.ptrBits) pre vs m →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      (∀ r ∈ Sig.lists abi.ptrBits m sig.params vs, ∀ a, r.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) post vs m m₁ r →
        Curry.apply (sig.words abi.ptrBits) post vs m m₂ r)
    (hsat : ∃ s, (sig.contract ((abiG g).withConsts (c₀ :: cs)) pre post wa (stack + bytes + 8) leak).pre s)
    (hleak : LeakLocalPre sig pre leak := by trivial) :
    Verified target (Impl.ForwardCall.X86_64.forwardG bytes g (nStack sig) name body)
      (sig.contract ((abiG g).withConsts (c₀ :: cs)) pre post wa (stack + bytes + 8) leak) := by
  obtain ⟨hcor, hct, -⟩ := h
  have hsafe := SpSafe.of_all hsp
  have hb0 := hb.1
  have hb1 := hb.2.1
  have hrun : ∀ s, (sig.contract ((abiG g).withConsts (c₀ :: cs)) pre post wa (stack + bytes + 8) leak).pre s →
      ∃ t s₃, Exec isa body (narrowFCG g sig bytes (c₀ :: cs) s) t s₃ ∧
      (sig.contract (abi.withConsts (c₀ :: cs)) pre post wa stack leak).post (narrowFCG g sig bytes (c₀ :: cs) s) s₃ ∧
      Exec isa (Impl.ForwardCall.X86_64.forwardG bytes g (nStack sig) name body) s
        (fwdTraceG bytes g (nStack sig) (s.gpr .rsp) t) (fwdFinal bytes s s₃) ∧
      abiPreserved s (fwdFinal bytes s s₃) ∧
      Frame [⟨s.gpr .rsp - BitVec.ofNat 64 bytes, bytes⟩] s₃.mem (fwdFinal bytes s s₃).mem ∧
      (fwdFinal bytes s s₃).gpr .rax = s₃.gpr .rax := by
    intro s hs
    have hs0 := (pre_constsG.mp hs).1
    obtain ⟨t, s₃, he, ha, hq⟩ := hcor _ (narrowFC_preG hk hm hb0 hb1 hg hpre hs)
    obtain ⟨hex, ha', hm', hr⟩ := forward_runGX hk hm hb hg hst hsafe hd hs0 _ he ha
    rw [widenRd_strip (pre_constsG.mp hs).2.1] at hex ha' hm' hr
    exact ⟨t, s₃, he, hq, hex, ha', by rw [hm']; exact lose_frame _ _ _ _, hr⟩
  refine ⟨fun s hs => ?_, fun s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hp e₁ e₂ => ?_, hsat⟩
  · obtain ⟨t, s₃, -, hq, hex, ha, hmem, hrax⟩ := hrun s hs
    have hs0 := (pre_constsG.mp hs).1
    refine ⟨_, _, hex, ha, ?_⟩
    refine post_constsG.mpr ?_
    rw [post_argsG hk]
    have hq0 := (post_args (pre := pre) (post := post) (leak := leak) hk).mp (post_consts.mp hq)
    obtain ⟨-, -, -, hargs, -⟩ := narrowF_factsG hk hb0 hb1 hg hs0
    rw [show allArgs sig (narrowFCG g sig bytes (c₀ :: cs) s) =
      allArgs sig (narrowFG g sig bytes (stripConsts (c₀ :: cs) s)) from rfl, hargs] at hq0
    rw [hrax]
    have hpn := ((pre_args (pre := pre) (post := post) (wa := wa) (stack := stack) (leak := leak) hk).mp
      (narrowF_preG hk hm hb0 hb1 hg hpre hs0)).2.2.2.2.2.2
    rw [hargs] at hpn
    have h₄ := hpost _ _ _ _ _ (allArgsG_length g sig _ hk) (narrowF_agreeG hk hb0 hb1 hg hs0)
      (fun r hr x hx => narrowF_agreeListsG hk hb0 hb1 hg hs0 r ((narrowF_listsG hk hb0 hb1 hg hs0) ▸ hr) x hx)
      hpn ((pre_argsG hk).mp hs0).2.2.2.2.2.2 hq0
    have hF : ∀ a ∈ bufRegionsG g sig (stripConsts (c₀ :: cs) s),
        a.1.Disjoint ⟨s.gpr .rsp - BitVec.ofNat 64 bytes, bytes⟩ :=
      fun a ha => fwd_outG hk hs0 a ha (by omega_using []) (by omega_using [])
    refine hpostOut _ _ _ _ _ (allArgsG_length g sig _ hk) ((pre_argsG hk).mp hs0).2.2.2.2.2.2
      (fun b hb' a ha' => ?_) (fun r hr a ha' => ?_) h₄
    · exact (hmem a fun r' hr' => by
        simp only [List.mem_singleton] at hr'; subst hr'
        exact hF b (List.mem_append_left _ hb') a ha').symm
    · exact (hmem a fun r' hr' => by
        simp only [List.mem_singleton] at hr'; subst hr'
        exact hF (r, false) (List.mem_append_right _ (List.mem_map.mpr ⟨r, hr, rfl⟩)) a ha').symm
  · obtain ⟨u₁, r₁, f₁, -, x₁, -⟩ := hrun s₁ h₁
    obtain ⟨u₂, r₂, f₂, -, x₂, -⟩ := hrun s₂ h₂
    have p₁ := (pre_constsG.mp h₁).1
    have p₂ := (pre_constsG.mp h₂).1
    obtain ⟨hp0, hsy⟩ := pub_constsG.mp hp
    have hp0' : (sig.contract (abiG g) pre post wa (stack + bytes + 8) leak).pub
        (stripConsts (c₀ :: cs) s₁) (stripConsts (c₀ :: cs) s₂) := by
      have := (pubL_argsG hk).mp hp0
      exact (pubL_argsG hk).mpr this
    have hpn := narrowF_pubGP hk hb0 hb1 hg p₁ p₂ hp0' hleak
    have hp8 : (sig.contract (abi.withConsts (c₀ :: cs)) pre post wa stack leak).pub
        (narrowFCG g sig bytes (c₀ :: cs) s₁) (narrowFCG g sig bytes (c₀ :: cs) s₂) := by
      refine pub_consts.mpr ⟨?_, fun c hc => ?_⟩
      · have := (pubL_args hk).mp hpn
        exact (pubL_args hk).mpr this
      show (narrowFG g sig bytes (stripConsts (c₀ :: cs) s₁)).syms c.1 =
        (narrowFG g sig bytes (stripConsts (c₀ :: cs) s₂)).syms c.1
      rw [narrowF_symsG, narrowF_symsG]; exact hsy c hc
    rw [(Exec.det e₁ x₁).1, (Exec.det e₂ x₂).1, ((pubL_argsG hk).mp hp0).1.1.1,
      hct _ _ _ _ _ _ (narrowFC_preG hk hm hb0 hb1 hg hpre h₁) (narrowFC_preG hk hm hb0 hb1 hg hpre h₂) hp8 f₁ f₂]

/-- `Verified.forwardConstsG`, for a callee that also calls the functions
`x :: xs` by their addresses (`Abi.withFns`), which the forwarding keeps. -/
theorem Verified.forwardConstsFnsG {name x : String} {xs : List String} {body : Prog isa}
    (h : Verified target body (sig.contract ((abi.withConsts (c₀ :: cs)).withFns (x :: xs)) pre post wa stack leak))
    (hk : 6 ≤ (sig.words abi.ptrBits).length) (hm : 0 < nStack sig)
    (hb : 8 * nStack sig ≤ bytes ∧ bytes < 4096 ∧ bytes % 8 = 0) (hg : g < 4096)
    (hst : stack + bytes + 16 ≤ 2 ^ 64)
    (hsp : body.all (fun i => !isa.writesSp i) = true) (hd : body.x86_64Depth ≤ stack)
    (hpre : ∀ vs m₁ m₂, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      (∀ r ∈ Sig.lists abi.ptrBits m₁ sig.params vs, ∀ a, r.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) pre vs m₁ → Curry.apply (sig.words abi.ptrBits) pre vs m₂)
    (hpost : ∀ vs m₁ m₂ m' r, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      (∀ r ∈ Sig.lists abi.ptrBits m₁ sig.params vs, ∀ a, r.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) pre vs m₁ → Curry.apply (sig.words abi.ptrBits) pre vs m₂ →
      Curry.apply (sig.words abi.ptrBits) post vs m₁ m' r →
        Curry.apply (sig.words abi.ptrBits) post vs m₂ m' r)
    (hpostOut : ∀ vs m m₁ m₂ r, vs.length = (sig.words abi.ptrBits).length →
      Curry.apply (sig.words abi.ptrBits) pre vs m →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      (∀ r ∈ Sig.lists abi.ptrBits m sig.params vs, ∀ a, r.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) post vs m m₁ r →
        Curry.apply (sig.words abi.ptrBits) post vs m m₂ r)
    (hsat : ∃ s, (sig.contract (((abiG g).withConsts (c₀ :: cs)).withFns (x :: xs)) pre post wa (stack + bytes + 8) leak).pre s)
    (hleak : LeakLocalPre sig pre leak := by trivial) :
    Verified target (Impl.ForwardCall.X86_64.forwardG bytes g (nStack sig) name body)
      (sig.contract (((abiG g).withConsts (c₀ :: cs)).withFns (x :: xs)) pre post wa (stack + bytes + 8) leak) := by
  obtain ⟨hcor, hct, -⟩ := h
  have hsafe := SpSafe.of_all hsp
  have hb0 := hb.1
  have hb1 := hb.2.1
  have hrun : ∀ s, (sig.contract ((abiG g).withConsts (c₀ :: cs)) pre post wa (stack + bytes + 8) leak).pre s →
      ∃ t s₃, Exec isa body (narrowFCG g sig bytes (c₀ :: cs) s) t s₃ ∧
      (sig.contract (abi.withConsts (c₀ :: cs)) pre post wa stack leak).post (narrowFCG g sig bytes (c₀ :: cs) s) s₃ ∧
      Exec isa (Impl.ForwardCall.X86_64.forwardG bytes g (nStack sig) name body) s
        (fwdTraceG bytes g (nStack sig) (s.gpr .rsp) t) (fwdFinal bytes s s₃) ∧
      abiPreserved s (fwdFinal bytes s s₃) ∧
      Frame [⟨s.gpr .rsp - BitVec.ofNat 64 bytes, bytes⟩] s₃.mem (fwdFinal bytes s s₃).mem ∧
      (fwdFinal bytes s s₃).gpr .rax = s₃.gpr .rax := by
    intro s hs
    have hs0 := (pre_constsG.mp hs).1
    obtain ⟨t, s₃, he, ha, hq⟩ := hcor _ (Abi.pre_withFns_iff.mpr (narrowFC_preG hk hm hb0 hb1 hg hpre hs))
    obtain ⟨hex, ha', hm', hr⟩ := forward_runGX hk hm hb hg hst hsafe hd hs0 _ he ha
    rw [widenRd_strip (pre_constsG.mp hs).2.1] at hex ha' hm' hr
    exact ⟨t, s₃, he, Abi.post_withFns_iff.mp hq, hex, ha', by rw [hm']; exact lose_frame _ _ _ _, hr⟩
  refine ⟨fun s hs => ?_, fun s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hp e₁ e₂ => ?_, hsat⟩
  · replace hs := Abi.pre_withFns_iff.mp hs
    obtain ⟨t, s₃, -, hq, hex, ha, hmem, hrax⟩ := hrun s hs
    have hs0 := (pre_constsG.mp hs).1
    refine ⟨_, _, hex, ha, ?_⟩
    refine Abi.post_withFns_iff.mpr (post_constsG.mpr ?_)
    rw [post_argsG hk]
    have hq0 := (post_args (pre := pre) (post := post) (leak := leak) hk).mp (post_consts.mp hq)
    obtain ⟨-, -, -, hargs, -⟩ := narrowF_factsG hk hb0 hb1 hg hs0
    rw [show allArgs sig (narrowFCG g sig bytes (c₀ :: cs) s) =
      allArgs sig (narrowFG g sig bytes (stripConsts (c₀ :: cs) s)) from rfl, hargs] at hq0
    rw [hrax]
    have hpn := ((pre_args (pre := pre) (post := post) (wa := wa) (stack := stack) (leak := leak) hk).mp
      (narrowF_preG hk hm hb0 hb1 hg hpre hs0)).2.2.2.2.2.2
    rw [hargs] at hpn
    have h₄ := hpost _ _ _ _ _ (allArgsG_length g sig _ hk) (narrowF_agreeG hk hb0 hb1 hg hs0)
      (fun r hr x hx => narrowF_agreeListsG hk hb0 hb1 hg hs0 r ((narrowF_listsG hk hb0 hb1 hg hs0) ▸ hr) x hx)
      hpn ((pre_argsG hk).mp hs0).2.2.2.2.2.2 hq0
    have hF : ∀ a ∈ bufRegionsG g sig (stripConsts (c₀ :: cs) s),
        a.1.Disjoint ⟨s.gpr .rsp - BitVec.ofNat 64 bytes, bytes⟩ :=
      fun a ha => fwd_outG hk hs0 a ha (by omega_using []) (by omega_using [])
    refine hpostOut _ _ _ _ _ (allArgsG_length g sig _ hk) ((pre_argsG hk).mp hs0).2.2.2.2.2.2
      (fun b hb' a ha' => ?_) (fun r hr a ha' => ?_) h₄
    · exact (hmem a fun r' hr' => by
        simp only [List.mem_singleton] at hr'; subst hr'
        exact hF b (List.mem_append_left _ hb') a ha').symm
    · exact (hmem a fun r' hr' => by
        simp only [List.mem_singleton] at hr'; subst hr'
        exact hF (r, false) (List.mem_append_right _ (List.mem_map.mpr ⟨r, hr, rfl⟩)) a ha').symm
  · replace h₁ := Abi.pre_withFns_iff.mp h₁
    replace h₂ := Abi.pre_withFns_iff.mp h₂
    obtain ⟨hpc, hfn⟩ : (sig.contract ((abiG g).withConsts (c₀ :: cs)) pre post wa (stack + bytes + 8) leak).pub s₁ s₂ ∧
        ∀ f ∈ x :: xs, s₁.syms f = s₂.syms f := Abi.pub_withFns_iff.mp hp
    obtain ⟨u₁, r₁, f₁, -, x₁, -⟩ := hrun s₁ h₁
    obtain ⟨u₂, r₂, f₂, -, x₂, -⟩ := hrun s₂ h₂
    have p₁ := (pre_constsG.mp h₁).1
    have p₂ := (pre_constsG.mp h₂).1
    obtain ⟨hp0, hsy⟩ := pub_constsG.mp hpc
    have hp0' : (sig.contract (abiG g) pre post wa (stack + bytes + 8) leak).pub
        (stripConsts (c₀ :: cs) s₁) (stripConsts (c₀ :: cs) s₂) := by
      have := (pubL_argsG hk).mp hp0
      exact (pubL_argsG hk).mpr this
    have hpn := narrowF_pubGP hk hb0 hb1 hg p₁ p₂ hp0' hleak
    have hp8 : (sig.contract ((abi.withConsts (c₀ :: cs)).withFns (x :: xs)) pre post wa stack leak).pub
        (narrowFCG g sig bytes (c₀ :: cs) s₁) (narrowFCG g sig bytes (c₀ :: cs) s₂) := by
      refine Abi.pub_withFns_iff.mpr ⟨pub_consts.mpr ⟨?_, fun c hc => ?_⟩, fun f hf => ?_⟩
      · have := (pubL_args hk).mp hpn
        exact (pubL_args hk).mpr this
      · show (narrowFG g sig bytes (stripConsts (c₀ :: cs) s₁)).syms c.1 =
          (narrowFG g sig bytes (stripConsts (c₀ :: cs) s₂)).syms c.1
        rw [narrowF_symsG, narrowF_symsG]; exact hsy c hc
      · show (narrowFG g sig bytes (stripConsts (c₀ :: cs) s₁)).syms f =
          (narrowFG g sig bytes (stripConsts (c₀ :: cs) s₂)).syms f
        rw [narrowF_symsG, narrowF_symsG]; exact hfn f hf
    rw [(Exec.det e₁ x₁).1, (Exec.det e₂ x₂).1, ((pubL_argsG hk).mp hp0).1.1.1,
      hct _ _ _ _ _ _ (Abi.pre_withFns_iff.mpr (narrowFC_preG hk hm hb0 hb1 hg hpre h₁))
        (Abi.pre_withFns_iff.mpr (narrowFC_preG hk hm hb0 hb1 hg hpre h₂)) hp8 f₁ f₂]

end

/-! ## Go's record -/

section
open Scrub VG.Impl.Scrub.X86_64 VG.Impl.Frame.X86_64 Framed GoFramed

variable {sig : Sig} {c₀ : String × List (BitVec 64)} {cs : List (String × List (BitVec 64))}
  {pre : Curry (sig.words 64) (Mem → Prop)} {post : sig.Post 64} {wa : Bool} {stack bytes : Nat}
  {leak : Option (Curry (sig.words 64) (Mem → List Nat))}

theorem goInner_strip (K : List (String × List (BitVec 64))) (s : State) :
    goInner (stripConsts K s) = stripConsts K (goInner s) := rfl

/-- `goPair_args` under `Abi.withConsts`: the record keeps the memory, the
readable regions and the tables' addresses, and lies in the stack the
contract reserves, apart from the tables. -/
theorem goPair_constsG (hk : 6 ≤ (sig.words abi.ptrBits).length) :
    GoPair (sig.contract (abi.withConsts (c₀ :: cs)) pre post wa (stack + 16) leak)
      (sig.contract ((abiG 16).withConsts (c₀ :: cs)) pre post wa stack leak) stack where
  pre s hs := by
    obtain ⟨hs0, hd, hh, ht, hal⟩ := pre_consts.mp hs
    obtain ⟨h₁, -, h₃⟩ := (goPair_args (pre := pre) (post := post) (wa := wa) (stack := stack)
      (leak := leak) hk).pre _ hs0
    obtain ⟨-, hcl⟩ := contract_pre_scrub (ScrubAbi.consts (c₀ :: cs)).core hs
    have hsy : constRegs (c₀ :: cs) (goInner s) = constRegs (c₀ :: cs) s := by
      simp only [constRegs, goInner_syms]
    refine ⟨h₁, fun r hr => ?_, pre_constsG.mpr ⟨by rw [← goInner_strip]; exact h₃, ?_, ?_, fun t ht' => ?_,
      fun t ht' => ?_⟩⟩
    · obtain ⟨h₁', h₂⟩ := hcl r hr
      have h₂ := h₂ (by omega)
      intro a ha hR
      simp only [recRegion, Region.Contains] at hR
      by_cases hlo : (a - (s.gpr .rsp - 8 - 8)).toNat < 16
      · exact h₂ a (by simp only [Region.Contains]; bv_omega) ha
      · exact h₁' a (by simp only [Region.Contains]; bv_omega) ha
    · rw [hsy]; exact hd
    · rw [goInner_mem, goInner_syms]; exact hh
    · rw [hsy] at ht'
      exact ⟨(ht t ht').1, fun r hr => (ht t ht').2.1 r hr,
        fun q hq => (reserved_goInner (r := t) (n := stack) (fun q hq => ((ht t ht').2.2 q hq).symm) q hq).symm⟩
    · rw [hsy] at ht'
      exact hal t ht'
  pub s₁ s₂ hp := by
    obtain ⟨hp0, hsy⟩ := pub_consts.mp hp
    obtain ⟨h₁, h₂⟩ := (goPair_args (pre := pre) (post := post) (wa := wa) (stack := stack)
      (leak := leak) hk).pub s₁ s₂ hp0
    exact ⟨h₁, pub_constsG.mpr ⟨h₂, fun c hc => by rw [goInner_syms, goInner_syms]; exact hsy c hc⟩⟩
  post s u := (goPair_args (pre := pre) (post := post) (wa := wa) (stack := stack) (leak := leak) hk).post s u

/-- A function under `abi.withConsts (c₀ :: cs)` that reads its stack
arguments where `abi` puts them, called by a forwarding call
(`forwardG bytes 16`) inside a Go-shaped record (`goFramed`), wiped whole on
return (`scrubAll`), as `goVerifiedScrubbedForwardFacts`: from the function
verified against its contract, its depth, and what the forwarding code's
instructions touch. -/
theorem goVerifiedScrubbedForwardConstsFacts {lm : Nat} {c : Prog isa} {name : String} (v : VecLevel) {rb : Nat}
    (h : Verified target c (sig.contract (abi.withConsts (c₀ :: cs)) pre post wa stack leak))
    (hk : 6 ≤ (sig.words abi.ptrBits).length) (hm : 0 < nStack sig)
    (hb : 8 * nStack sig ≤ bytes ∧ bytes < 4096 ∧ bytes % 8 = 0)
    (hsp : c.all (fun i => !isa.writesSp i) = true) (hdep : c.x86_64Depth ≤ stack)
    (hlv : (Impl.ForwardCall.X86_64.forwardG bytes 16 (nStack sig) name c).allInstrs
      (fun i => decide (i.vecLevelR ≤ v.level)) = true)
    (hmx : MxSame (Impl.ForwardCall.X86_64.forwardG bytes 16 (nStack sig) name c))
    (hin : (UpperLock.inames (Impl.ForwardCall.X86_64.forwardG bytes 16 (nStack sig) name c)).isEmpty = true)
    (hfp : noFp (Impl.ForwardCall.X86_64.forwardG bytes 16 (nStack sig) name c) = true)
    (hL : EntryLocal 64 sig pre post leak)
    (hsat : ∃ s, (sig.contract (abi.withConsts (c₀ :: cs)) pre post wa (stack + bytes + 8 + 16) leak).pre s)
    (hrb : sig.retBits 64 = rb)
    (hl : litSide (stack + bytes + 8) rb = true)
    (h64 : stack + bytes + 8 + 24 ≤ 2 ^ 64) :
    VerifiedScrubbed target
      (goFramed (scrubAll v rb (stack + bytes + 8)
        (Impl.ForwardCall.X86_64.forwardG bytes 16 (nStack sig) name c) (lm := lm)))
      (sig.contract (abi.withConsts (c₀ :: cs)) pre post wa (stack + bytes + 8 + 16) leak) rb := by
  subst hrb
  have hnil : ∀ f ∈ UpperLock.inames (Impl.ForwardCall.X86_64.forwardG bytes 16 (nStack sig) name c), False := by
    intro f hf'
    rw [List.isEmpty_iff.mp hin] at hf'
    exact absurd hf' List.not_mem_nil
  have hsatG : ∃ s, (sig.contract ((abiG 16).withConsts (c₀ :: cs)) pre post wa (stack + bytes + 8) leak).pre s :=
    let ⟨s, hs⟩ := hsat
    ⟨goInner s, ((goPair_constsG (pre := pre) (post := post) (wa := wa) (stack := stack + bytes + 8)
      (leak := leak) hk).pre s hs).2.2⟩
  have hV := Verified.forwardConstsG (g := 16) (name := name) h hk hm hb (by decide) (by omega) hsp hdep
    (fun vs m₁ m₂ hl hb hr hp => hL.onPre vs m₁ m₂ hl ⟨hb, hr⟩ hp)
    (fun vs m₁ m₂ m' r hl hb hr p₁ p₂ hq => hL.onPost vs m₁ m₂ m' r hl ⟨hb, hr⟩ p₁ p₂ hq)
    (fun vs m m₁ m₂ r hl hp hb _ => hL.onExit vs m m₁ m₂ r hl hb hp) hsatG hL.leakP
  have hpo := postOut_of_local_preC (scrubAbiCore_abiG_consts 16 (c₀ :: cs)) (pre := pre) (post := post)
    (wa := wa) (stack := stack + bytes + 8) (leak := leak)
    (fun vs m m₁ m₂ r hl hp hb => hL.onExit vs m m₁ m₂ r hl hb hp)
  have hS := verifiedScrubbedAllA (lm := lm) (scrubAbiCore_abiG_consts 16 (c₀ :: cs)) v hV hpo
    (forward_spSafeG hsp) (forwardG_depth hdep) hlv hmx (fun _ _ _ f hf' => (hnil f hf').elim) hfp rfl hl
  exact goFramed_scrubKsSP (goPair_constsG hk) hS hpo (forward_spSafeG hsp) (forwardG_depth hdep) (Nat.le_refl _)
    (fun _ _ _ f hf' => (hnil f hf').elim) hsat h64

/-- `goVerifiedScrubbedForwardConstsFacts`, its facts from the same code
with a stub for its callees (`hf`, `ha`), as `verifiedScrubbedAllFillG`. -/
theorem goVerifiedScrubbedForwardConstsFillGE {lm : Nat} {c a : Prog isa} {ks k : Nat} {nf : String → Nat}
    {name : String} (v : VecLevel) {rb : Nat}
    (h : Verified target c (sig.contract (abi.withConsts (c₀ :: cs)) pre post wa stack leak))
    (hk : 6 ≤ (sig.words abi.ptrBits).length) (hm : 0 < nStack sig)
    (hb : 8 * nStack sig ≤ bytes ∧ bytes < 4096 ∧ bytes % 8 = 0)
    (hsp : c.all (fun i => !isa.writesSp i) = true)
    (hf : FillG k nf a c) (hks : ks ≤ k) (hkv : k ≤ v.level)
    (hL : EntryLocal 64 sig pre post leak)
    (hsat : ∃ s, (sig.contract (abi.withConsts (c₀ :: cs)) pre post wa (stack + bytes + 8 + 16) leak).pre s)
    (hrb : sig.retBits 64 = rb := by rfl)
    (ha : stubSideG a ks nf stack [] = true := by lit_decide)
    (hl : litSide (stack + bytes + 8) rb = true := by decide)
    (h64 : stack + bytes + 8 + 24 ≤ 2 ^ 64 := by decide) :
    VerifiedScrubbed target
      (goFramed (scrubAll v rb (stack + bytes + 8)
        (Impl.ForwardCall.X86_64.forwardG bytes 16 (nStack sig) name c) (lm := lm)))
      (sig.contract (abi.withConsts (c₀ :: cs)) pre post wa (stack + bytes + 8 + 16) leak) rb := by
  simp only [stubSideG, ble_depthGK, lvAll_eq, Bool.and_eq_true, decide_eq_true_eq] at ha
  obtain ⟨⟨hd, hs⟩, ht⟩ := ha
  have hin : (UpperLock.inames c).isEmpty = true := by
    rw [hf.inames_eq]
    unfold tablesCall at ht
    cases h' : UpperLock.inames a with
    | nil => rfl
    | cons f fs =>
      rw [h'] at ht
      simp [tableFns] at ht
  have hIF := forwardG_allInstrs (bytes := bytes) (g := 16) (m := nStack sig) (name := name)
    (fun j => by simp [Impl.ForwardCall.X86_64.copyDown, Instr.vecLevelR, reduceVecLevel, loadsMxcsr, reduceClobbers, reduceDstOf])
    (by simp [Instr.vecLevelR, reduceVecLevel, loadsMxcsr, reduceClobbers])
    (by simp [Instr.vecLevelR, reduceVecLevel, loadsMxcsr, reduceClobbers]) (hf.side (side_mono hks hs))
  obtain ⟨hlv, hmx, hfp⟩ := allInstrs_level hkv hIF
  exact goVerifiedScrubbedForwardConstsFacts v h hk hm hb hsp (Nat.le_trans hf.depth_le hd) hlv
    (mxSame_of_noLoad hmx) (by rw [forwardG_inames]; exact hin) hfp hL hsat hrb hl h64

/-- `goVerifiedScrubbedForwardConstsFacts`, given the wipe's side check of the
forwarding code (`scrubSideG`, as `verifiedScrubbedAll` takes it). -/
theorem goVerifiedScrubbedForwardConstsSideE {lm : Nat} {c : Prog isa} {name : String} (v : VecLevel) {rb : Nat}
    (h : Verified target c (sig.contract (abi.withConsts (c₀ :: cs)) pre post wa stack leak))
    (hk : 6 ≤ (sig.words abi.ptrBits).length) (hm : 0 < nStack sig)
    (hb : 8 * nStack sig ≤ bytes ∧ bytes < 4096 ∧ bytes % 8 = 0)
    (hsp : c.all (fun i => !isa.writesSp i) = true) (hd : c.x86_64Depth ≤ stack)
    (hL : EntryLocal 64 sig pre post leak)
    (hsat : ∃ s, (sig.contract (abi.withConsts (c₀ :: cs)) pre post wa (stack + bytes + 8 + 16) leak).pre s)
    (hs : scrubSideG (Impl.ForwardCall.X86_64.forwardG bytes 16 (nStack sig) name c) (stack + bytes + 8) rb
      v true (wipeKs (chunksA (stack + bytes + 8))) (chunksA (stack + bytes + 8))
      (gsAll (wipeKs (chunksA (stack + bytes + 8)))) [] = true)
    (hrb : sig.retBits 64 = rb := by rfl)
    (h64 : stack + bytes + 8 + 24 ≤ 2 ^ 64 := by decide) :
    VerifiedScrubbed target
      (goFramed (scrubAll v rb (stack + bytes + 8)
        (Impl.ForwardCall.X86_64.forwardG bytes 16 (nStack sig) name c) (lm := lm)))
      (sig.contract (abi.withConsts (c₀ :: cs)) pre post wa (stack + bytes + 8 + 16) leak) rb := by
  obtain ⟨-, hin⟩ := scrubSideG_frameFacts hs
  simp only [scrubSideG, Bool.and_eq_true] at hs
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨-, h8⟩, hsum⟩, hcv⟩, hrb'⟩, hgs⟩, hgne⟩, -⟩, hall⟩ := hs
  have hl : litSide (stack + bytes + 8) rb = true := by
    simp only [litSide, Bool.and_eq_true]
    exact ⟨⟨⟨h8, hsum⟩, hcv⟩, hrb'⟩
  obtain ⟨hmx, hI, -⟩ := of_sidesB hall
  obtain ⟨-, -, -, hlv, hfp⟩ := sideI_facts rb hI hgs hgne
  exact goVerifiedScrubbedForwardConstsFacts v h hk hm hb hsp hd
    ((Code.allInstrs_eq _ _).trans (List.all_eq_true.mpr fun i hi => decide_eq_true (hlv i hi)))
    hmx hin hfp hL hsat hrb hl h64


/-- `goPair_constsG` for a function that also calls the functions `x :: xs`
by their addresses (`Abi.withFns`): the record keeps their addresses. -/
theorem goPair_constsFnsG {x : String} {xs : List String} (hk : 6 ≤ (sig.words abi.ptrBits).length) :
    GoPair (sig.contract ((abi.withConsts (c₀ :: cs)).withFns (x :: xs)) pre post wa (stack + 16) leak)
      (sig.contract (((abiG 16).withConsts (c₀ :: cs)).withFns (x :: xs)) pre post wa stack leak) stack where
  pre s hs := (goPair_constsG (pre := pre) (post := post) (wa := wa) (stack := stack) (leak := leak) hk).pre s
    (Abi.pre_withFns_iff.mp hs)
  pub s₁ s₂ hp := by
    obtain ⟨hp0, hfn⟩ := Abi.pub_withFns_iff.mp hp
    obtain ⟨h₁, h₂⟩ := (goPair_constsG (pre := pre) (post := post) (wa := wa) (stack := stack) (leak := leak)
      hk).pub s₁ s₂ hp0
    refine ⟨h₁, Abi.pub_withFns_iff.mpr ⟨h₂, fun f hf => ?_⟩⟩
    show (goInner s₁).syms f = (goInner s₂).syms f
    rw [goInner_syms, goInner_syms]; exact hfn f hf
  post s u := (goPair_constsG (c₀ := c₀) (cs := cs) (pre := pre) (post := post) (wa := wa) (stack := stack) (leak := leak) hk).post s u

open VG.X86_64.Scrub in
/-- `goVerifiedScrubbedForwardConstsFacts`, for a function that also calls
the functions `x :: xs` by their addresses (`Abi.withFns`), and only those
indirectly (`hin`), and shares its cleanup of `N` bytes of stack
(`scrubAllShared`), which may be more than it uses. -/
theorem goVerifiedScrubbedForwardConstsFnsShared {N : Nat} {c : Prog isa} {name x : String} {xs : List String}
    (v : VecLevel) {rb : Nat}
    (h : Verified target c (sig.contract ((abi.withConsts (c₀ :: cs)).withFns (x :: xs)) pre post wa stack leak))
    (hk : 6 ≤ (sig.words abi.ptrBits).length) (hm : 0 < nStack sig)
    (hb : 8 * nStack sig ≤ bytes ∧ bytes < 4096 ∧ bytes % 8 = 0)
    (hsp : c.all (fun i => !isa.writesSp i) = true) (hdep : c.x86_64Depth ≤ stack)
    (hlv : (Impl.ForwardCall.X86_64.forwardG bytes 16 (nStack sig) name c).allInstrs
      (fun i => decide (i.vecLevelR ≤ v.level)) = true)
    (hmx : MxSame (Impl.ForwardCall.X86_64.forwardG bytes 16 (nStack sig) name c))
    (hin : ∀ f ∈ UpperLock.inames c, f ∈ x :: xs)
    (hfp : noFp (Impl.ForwardCall.X86_64.forwardG bytes 16 (nStack sig) name c) = true)
    (hL : EntryLocal 64 sig pre post leak)
    (hsat : ∃ s, (sig.contract ((abi.withConsts (c₀ :: cs)).withFns (x :: xs)) pre post wa
      (N + 16) leak).pre s)
    (hrb : sig.retBits 64 = rb) (hN : stack + bytes + 8 ≤ N) (hs : clearAllSide N rb = true)
    (h64 : N + 24 ≤ 2 ^ 64) :
    VerifiedScrubbed target
      (goFramed (scrubAllShared v rb N
        (Impl.ForwardCall.X86_64.forwardG bytes 16 (nStack sig) name c)))
      (sig.contract ((abi.withConsts (c₀ :: cs)).withFns (x :: xs)) pre post wa (N + 16) leak) rb := by
  subst hrb
  have hin' : ∀ f ∈ UpperLock.inames (Impl.ForwardCall.X86_64.forwardG bytes 16 (nStack sig) name c),
      f ∈ x :: xs := fun f hf => hin f (forwardG_inames ▸ hf)
  have hA := scrubAbiCore_abiG_constsFns 16 (c₀ :: cs) x xs
  have hm' := ((StackMono.abiG 16).withConsts (scrubAbiCore_abiG 16) (c₀ :: cs)).withFns (x :: xs)
  have hsatG : ∃ s, (sig.contract (((abiG 16).withConsts (c₀ :: cs)).withFns (x :: xs)) pre post wa
      (stack + bytes + 8) leak).pre s :=
    let ⟨s, hs⟩ := hsat
    ⟨goInner s, contract_pre_mono hA hm' hN ((goPair_constsFnsG (pre := pre) (post := post) (wa := wa)
      (stack := N) (leak := leak) hk).pre s hs).2.2⟩
  have hV := Verified.forwardConstsFnsG (g := 16) (name := name) h hk hm hb (by decide) (by omega) hsp hdep
    (fun vs m₁ m₂ hl hb hr hp => hL.onPre vs m₁ m₂ hl ⟨hb, hr⟩ hp)
    (fun vs m₁ m₂ m' r hl hb hr p₁ p₂ hq => hL.onPost vs m₁ m₂ m' r hl ⟨hb, hr⟩ p₁ p₂ hq)
    (fun vs m m₁ m₂ r hl hp hb _ => hL.onExit vs m m₁ m₂ r hl hb hp) hsatG hL.leakP
  have hpo := postOut_of_local_preC hA (pre := pre)
    (post := post) (wa := wa) (stack := N) (leak := leak)
    (fun vs m m₁ m₂ r hl hp hb => hL.onExit vs m m₁ m₂ r hl hb hp)
  exact goFramed_sharedP (goPair_constsFnsG hk) hA hm' hV hpo (forward_spSafeG hsp) (forwardG_depth hdep) hlv hmx
    (fun _ _ hp f hf => (show _ ∧ ∀ g ∈ x :: xs, _ from hp).2 f (hin' f hf))
    (fun s₁ s₂ hp f hf => (Abi.pub_withFns_iff.mp hp).2 f (hin' f hf)) hfp hsat hN hs rfl h64

end

end VG.X86_64
