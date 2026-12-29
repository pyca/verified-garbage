module

public import VerifiedGarbage.Impl.Scrub.AArch64.Called
public import VerifiedGarbage.Proof.Framework.AArch64.ScrubProved
public import VerifiedGarbage.Proof.Framework.AArch64.Framed
import VerifiedGarbage.Proof.Framework.AArch64.GoFrames
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.AArch64.Reduce

/-!
# Clearing the stack by a call, proved (AArch64)

`Verified.scrubAllS` and `noResidue_scrubAllS`: as `Verified.scrubAllC` and
`noResidue_scrubAllC`, for the cleanup that also zeroes the stack by a call
(`scrubAllS`). Both follow from those of the same code with the stack zeroed in
place (`scrubTailLoop`): the call differs only in what it leaves in `x11`,
`x16`, `x17`, the flags and the bytes of the frame, which is the same in two
runs that agree on their return address and their unknowns.
-/

@[expose] public section

namespace VG.AArch64.Scrub

open VG VG.AArch64 VG.Impl.Scrub.AArch64 VG.AArch64.RTaintG VG.AArch64.RTaintF

/-- The state in which `scrubTailC`'s function runs from `u`, but for `x30`,
which is what it is after it. -/
def calledTail (u : State) : State :=
  { u with
    gpr := fun q => if q = .x11 then u.gpr .x30 else if q = .x16 then u.unknowns 1
      else if q = .x17 then u.unknowns 2 else u.gpr q
    c := (u.unknowns 3).getLsbD 0
    nf := (u.unknowns 3).getLsbD 1
    zf := (u.unknowns 3).getLsbD 2
    vf := (u.unknowns 3).getLsbD 3
    unknowns := fun n => u.unknowns (n + 4) }

/-- `x9` after `scrubTailLoop W`. -/
abbrev tail9 (W : Nat) (sp : Addr) : BitVec 64 :=
  sp - BitVec.ofNat 64 W + BitVec.ofNat 64 (16 * (4 * (W / 64)))

theorem tailC_run {W : Nat} (hW : 64 ≤ W ∧ W < 4096 ∧ W % 16 = 0) (u : State) (hsp : W ≤ u.sp.toNat) :
    ∃ u', Exec isa (scrubTailC W) u (tailLoopTr u.sp W) u' ∧
      TailRunF (tail9 W) (fun _ => 0) W (calledTail u) u' := by
  have hx : ∀ (d n : Reg) (s : State), execBlock isa [.addImm .x d n 0] s = some (s.write .x d (s.gpr n), []) :=
    fun d n s => by simp [execBlock, isa, reduceExec, addrs, State.read]
  let v : State := { calledTail u with
    gpr := fun q => if q = .x30 then u.unknowns 0 else (calledTail u).gpr q }
  have hcall : isa.call (u.write .x .x11 (u.gpr .x30)) = some v := by
    refine congrArg some ?_
    simp only [v, calledTail, State.write]
    congr 1
    funext q
    by_cases h30 : q = .x30
    · simp [h30]
    · by_cases h16 : q = .x16
      · simp [h16]
      · by_cases h17 : q = .x17
        · simp [h17]
        · by_cases h11 : q = .x11 <;> simp [h30, h16, h17, h11]
  obtain ⟨w, ew, rw'⟩ := tailLoop_run hW v hsp
  have h30 : w.gpr .x30 = v.gpr .x30 := by rw [rw'.gpr]; simp
  have h11 : w.gpr .x11 = u.gpr .x30 := by rw [rw'.gpr]; simp [v, calledTail]
  have hret : isa.ret v w = some w := by simp only [isa, ret, h30, ↓reduceIte]
  refine ⟨w.write .x .x30 (u.gpr .x30), ?_, ?_⟩
  · have := Exec.seq (Exec.block (hx .x11 .x30 u))
      (Exec.seq (Exec.call (name := s!"vg_zero_stack_{W}") hcall ew hret) (Exec.block (hx .x30 .x11 w)))
    rw [h11] at this
    simp only [List.map_nil, List.nil_append, List.append_nil] at this
    exact this
  · exact {
      gpr := by
        funext q
        simp only [State.write]
        by_cases h : q = .x30
        · simp [h, calledTail]
        · simp only [h, ↓reduceIte, rw'.gpr, v]
      v := rw'.v, sp := rw'.sp, rd := rw'.rd, wr := rw'.wr, c := rw'.c, nf := rw'.nf, zf := rw'.zf, vf := rw'.vf
      dit := rw'.dit, unknowns := rw'.unknowns, mem := rw'.mem }

/-- What `c`, its registers' clearing and the result's fix leave, and the ends
of the two ways to zero the stack from there. -/
theorem tails {A : Prog isa} {W : Nat} (hW : 64 ≤ W ∧ W < 4096 ∧ W % 16 = 0) {s s' : State} {t : List Leak}
    (hsp : W ≤ s.sp.toNat) (e : Exec isa (.seq A (scrubTailC W)) s t s') :
    ∃ t' m r, Exec isa A s t' m ∧ t = t' ++ tailLoopTr s.sp W ∧ m.sp = s.sp ∧
      Exec isa (.seq A (scrubTailLoop W)) s (t' ++ tailLoopTr s.sp W) r ∧
      TailRunF (tail9 W) (fun _ => 0) W (calledTail m) s' ∧ TailRunF (tail9 W) (fun _ => 0) W m r := by
  cases e with
  | seq a b =>
    have hm := (Exec.rdwr a).2.2
    obtain ⟨s₁, x₁, r₁⟩ := tailC_run hW _ (hm ▸ hsp)
    obtain ⟨r, x₂, r₂⟩ := tailLoop_run hW _ (hm ▸ hsp)
    obtain ⟨rfl, rfl⟩ := Exec.det b x₁
    rw [hm] at x₂ ⊢
    exact ⟨_, _, r, a, rfl, hm, a.seq x₂, r₁, r₂⟩

theorem Verified.scrubAllS {c : Prog isa} {k : Contract isa} {W rb : Nat} {cl : Clear} (hwf : cl.WF)
    (h : Verified target c k) (hW : 64 ≤ W ∧ W < 4096 ∧ W % 16 = 0) (hrb : rb = 0 ∨ rb = 32 ∨ rb = 64)
    (hk : ScrubAllOk k W rb) : Verified target (scrubAllS W rb cl c) k := by
  obtain ⟨hcor, hct, hsat⟩ := Verified.scrubAllT (b := true) hwf h (tailOk_loop hW) hrb hk
  refine ⟨fun s hs => ?_, fun s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hp e₁ e₂ => ?_, hsat⟩
  · obtain ⟨t, u, e, ha, hq⟩ := hcor s hs
    have hsp := hk.sp s hs
    cases e with
    | seq a b =>
      have hm := (Exec.rdwr a).2.2
      obtain ⟨r, x, r₂⟩ := tailLoop_run hW _ (hm ▸ hsp)
      obtain rfl := (Exec.det x b).2
      obtain ⟨s', x₁, r₁⟩ := tailC_run hW _ (hm ▸ hsp)
      have hg : ∀ q, q ≠ .x11 → q ≠ .x16 → q ≠ .x17 → s'.gpr q = r.gpr q := by
        intro q h1 h2 h3
        rw [r₁.gpr, r₂.gpr]; simp only [calledTail, h1, h2, h3, ↓reduceIte]
      refine ⟨_, s', a.seq x₁, ⟨fun q hq' => ?_, ?_, fun w hw => ?_⟩, ?_⟩
      · rw [hg q (by rintro rfl; simp [preserved] at hq') (by rintro rfl; simp [preserved] at hq')
          (by rintro rfl; simp [preserved] at hq')]
        exact ha.1 q hq'
      · rw [r₁.sp]; exact r₂.sp.symm.trans ha.2.1
      · rw [show s'.v = r.v by rw [r₁.v, r₂.v]; rfl]; exact ha.2.2 w hw
      · refine hk.post s r s' hs hq (fun a ha' => ?_) (by rw [hg .x0 (by decide) (by decide) (by decide)])
        rw [← hm] at ha'
        rw [r₁.mem, r₂.mem]
        exact (lose_out ha').trans ((zeroG_out range_ok _ ha').trans
          ((lose_out ha').trans (zeroG_out range_ok _ ha')).symm)
  · obtain ⟨_, _, _, -, rfl, -, x₁, -⟩ := tails hW (hk.sp _ h₁) e₁
    obtain ⟨_, _, _, -, rfl, -, x₂, -⟩ := tails hW (hk.sp _ h₂) e₂
    exact hct _ _ _ _ _ _ h₁ h₂ hp x₁ x₂

theorem noResidue_scrubAllS {c : Prog isa} {k : Contract isa} {W rb : Nat} {cl : Clear}
    (hwf : cl.WF) (hkp : cl.Keeps c) (hv : Verified target c k) (hW : 64 ≤ W ∧ W < 4096 ∧ W % 16 = 0)
    (hk : ScrubAllOk k W rb) (hd : 16 * c.aarch64Depth ≤ W)
    (hdit : recAll (fun i => !i.writesDit) c = true)
    (hsy : ∀ s₁ s₂, k.pub s₁ s₂ → ∀ n ∈ inames c, s₁.syms n = s₂.syms n)
    (hrb : rb = 0 ∨ rb = 32 ∨ rb = 64) : NoResidue (scrubAllS W rb cl c) k rb := by
  have hold := noResidue_scrubAllT (b := true) hwf hkp hv hW.2.2 (tailOk_loop hW) hk.room hd hdit hsy hrb
  have hct := (Verified.scrubAllT (b := true) hwf hv (tailOk_loop hW) hrb hk).2.1
  intro s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hp ho hu e₁ e₂
  obtain ⟨a₁, m₁, r₁, x₁, rfl, sp₁, y₁, c₁, p₁⟩ := tails hW (hk.sp _ h₁) e₁
  obtain ⟨a₂, m₂, r₂, x₂, rfl, sp₂, y₂, c₂, p₂⟩ := tails hW (hk.sp _ h₂) e₂
  have hsp := hk.pub _ _ hp
  have hin : inames (withRet rb (.seq c (clearCode true cl))) = inames c := by
    rw [inames_withRet, inames, inames_clearCode, List.append_nil]
  have hU : m₁.unknowns = m₂.unknowns :=
    (Exec.unknowns_agreeS x₁ _ _ x₂ (by rw [hin]; exact hsy _ _ hp) hsp hu
      (hct _ _ _ _ _ _ h₁ h₂ hp y₁ y₂)).2
  obtain ⟨hrd, hwr, hg, h0, -, -, -, -, -, hdi, hvv, hm⟩ := hold _ _ _ _ _ _ h₁ h₂ hp ho hu y₁ y₂
  have hmsp : m₁.sp = m₂.sp := by rw [sp₁, sp₂, hsp]
  have hgm : ∀ q, q ≠ .x0 → q ≠ .x9 → q ≠ .x10 → m₁.gpr q = m₂.gpr q := by
    intro q h h9 h10
    have := hg q h
    rw [p₁.gpr, p₂.gpr] at this
    simpa only [h9, h10, ↓reduceIte] using this
  refine ⟨by rw [c₁.rd, c₂.rd]; exact p₁.rd.symm.trans (hrd.trans p₂.rd),
    by rw [c₁.wr, c₂.wr]; exact p₁.wr.symm.trans (hwr.trans p₂.wr), fun q hq0 => ?_, ?_,
    by rw [c₁.sp, c₂.sp]; exact hmsp, ?_, ?_, ?_, ?_,
    by rw [c₁.dit, c₂.dit]; exact p₁.dit.symm.trans (hdi.trans p₂.dit), ?_, ?_⟩
  · rw [c₁.gpr, c₂.gpr]
    simp only [calledTail, hU, hmsp, hgm .x30 (by decide) (by decide) (by decide)]
    split
    · rfl
    · next h9 =>
      split
      · rfl
      · next h10 => rw [hgm q hq0 h9 h10]
  · rw [p₁.gpr, p₂.gpr] at h0
    rw [c₁.gpr, c₂.gpr]
    simpa only [calledTail, reduceCtorEq, ↓reduceIte] using h0
  · rw [c₁.c, c₂.c]; simp only [calledTail, hU]
  · rw [c₁.nf, c₂.nf]; simp only [calledTail, hU]
  · rw [c₁.zf, c₂.zf]; simp only [calledTail, hU]
  · rw [c₁.vf, c₂.vf]; simp only [calledTail, hU]
  · rw [c₁.v, c₂.v]; exact p₁.v.symm.trans (hvv.trans p₂.v)
  · intro x hx
    rw [c₁.rd, c₁.wr] at hx
    have hx' : ∀ r ∈ r₁.rd ++ r₁.wr, ¬ r.Contains x 1 := by rw [p₁.rd, p₁.wr]; exact hx
    have := hm x hx'
    rw [p₁.mem, p₂.mem] at this
    rw [c₁.mem, c₂.mem]
    simp only [calledTail, ← hmsp, ← hU] at this ⊢
    by_cases hi : (x - (m₁.sp - BitVec.ofNat 64 W)).toNat < W
    · exact lose_agree (by rw [zeroG_all hW.2.2 _ hi, zeroG_all hW.2.2 _ hi])
    · rw [lose_out hi, lose_out hi] at this ⊢
      exact this

theorem inames_scrubAllS {W rb : Nat} {cl : Clear} {c : Prog isa} : inames (scrubAllS W rb cl c) = inames c := by
  simp only [scrubAllS, scrubTailC, scrubTailLoop, scrubLoopBody, inames, inames_withRet, inames_clearCode,
    List.append_nil]

theorem recAll_scrubAllS {W rb : Nat} {cl : Clear} {c : Prog isa} (hc : recAll (fun i => !i.writesDit) c = true) :
    recAll (fun i => !i.writesDit) (scrubAllS W rb cl c) = true := by
  have h := recAll_scrubAllC (W := 0) (rb := rb) (cl := cl) hc
  rw [Impl.Scrub.AArch64.scrubAllC, ite_eq_left (by decide)] at h
  have ht : Code.all (fun i => !i.writesDit) (scrubTailC W) = true := by
    simp only [scrubTailC, scrubTailLoop, scrubLoopBody, Code.all, Bool.and_eq_true]
    refine ⟨rfl, ⟨⟨rfl, rfl, rfl, List.all_eq_true.mpr fun i hi => ?_⟩, rfl⟩, rfl⟩
    simp only [scrubStoresL, List.mem_map] at hi
    obtain ⟨k, -, rfl⟩ := hi
    rfl
  rw [scrubAllS, recAll, h, recAll_of_all ht]; rfl

theorem depth_scrubAllS {W rb : Nat} {cl : Clear} {c : Prog isa} (h : 16 * c.aarch64Depth ≤ W) :
    16 * (scrubAllS W rb cl c).aarch64Depth ≤ W := by
  simp only [scrubAllS, scrubTailC, scrubTailLoop, scrubLoopBody, withRet, Code.aarch64Depth, Instr.frameUnits,
    depth_clearCode, Nat.max_self, Nat.max_zero, Nat.zero_add, Nat.zero_max]
  omega

theorem fpSafe_scrubAllS {W rb : Nat} {cl : Clear} {c : Prog isa} {k : Contract isa}
    (hc : recAll (fun i => !i.writesDit) c = true) (hr : ∀ s, k.pre s → Room W s) (hd : 16 * c.aarch64Depth ≤ W) :
    FpSafe isa (scrubAllS W rb cl c) k :=
  fpSafe_of_recAll (recAll_scrubAllS hc) fun s hs => (hr s hs).mono (depth_scrubAllS hd)

/-- Code with its cleanup, both parts by calls (`scrubAllS`), as `verifiedScrubbedAllC`. -/
theorem verifiedScrubbedS {c : Prog isa} {k : Contract isa} {W rb : Nat} {cl : Clear} (hwf : cl.WF)
    (hkp : cl.Keeps c) (hv : Verified target c k) (hok : ScrubAllOk k W rb)
    (hW : 64 ≤ W ∧ W < 4096 ∧ W % 16 = 0) (hd : 16 * c.aarch64Depth ≤ W)
    (hdit : recAll (fun i => !i.writesDit) c = true)
    (hsy : ∀ s₁ s₂, k.pub s₁ s₂ → ∀ n ∈ inames c, s₁.syms n = s₂.syms n)
    (hrb : rb = 0 ∨ rb = 32 ∨ rb = 64) : VerifiedScrubbed target (scrubAllS W rb cl c) k rb :=
  ⟨Verified.scrubAllS hwf hv hW hrb hok, noResidue_scrubAllS hwf hkp hv hW hok hd hdit hsy hrb,
    (fun ty _ h => by cases ty <;> cases h), fpSafe_scrubAllS hdit hok.room hd⟩

end VG.AArch64.Scrub
