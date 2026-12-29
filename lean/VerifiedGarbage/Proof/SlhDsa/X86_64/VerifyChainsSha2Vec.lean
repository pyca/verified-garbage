module

import VerifiedGarbage.Proof.Framework.X86_64.CallInlineRel
import VerifiedGarbage.Proof.Framework.RelCTAssoc
public import VerifiedGarbage.Proof.SlhDsa.X86_64.VerifyChainsSha2Group
public import VerifiedGarbage.Proof.SlhDsa.X86_64.VerifyPkChains
public import VerifiedGarbage.Proof.SlhDsa.X86_64.VerifyPkChains4
public import VerifiedGarbage.Proof.SlhDsa.X86_64.VerifyPkPerm
import VerifiedGarbage.Proof.SlhDsa.X86_64.WotsSha2Out
import VerifiedGarbage.Proof.SlhDsa.X86_64.WotsCT
import VerifiedGarbage.Proof.Framework.X86_64.Avx
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.KernelRfl
public meta import VerifiedGarbage.Proof.SlhDsa.X86_64.VerifyChainsSha2Group
public meta import VerifiedGarbage.Proof.SlhDsa.X86_64.WotsCT
meta import VerifiedGarbage.Proof.Framework.KernelRfl

/-!
# SLH-DSA (SHA2) on x86-64: a signature's chains side by side, verified

`Vec.vchains` is what `xmssPk` needs of its chains (`ChainsOk`), for the
operations of AVX-512 and of AVX2 (`avx512_ok`, `avx2_ok`). What it computes is
`group_ok`, for each group. Two runs from the same signature and digits leak
the same trace: the taint analysis shows it for each block, from registers
that the invariants fix. Among them is the chain that a lane reads from the
table, which is the same in both runs since the digits are.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86_64.WotsSha2.Ver

open VG VG.X86_64 VG.X86_64.Steps
open VG.Spec.SlhDsa (sha2_128s)
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.X86_64 (Layout)
open VG.Impl.SlhDsa.X86_64.WotsSha2
open VG.Impl.Sha3.X86_64 (at_)
open VG.Proof.SlhDsa.X86_64.Wots4 (taintR nospB)
open VG.Proof.SlhDsa.X86_64.Levels (relSeq relLoop wpLoop)
open VG.Proof.SlhDsa.X86_64.XmssCT

variable {V : Vec} {S sig sp : Addr} {idx : Nat} {dg : Nat → Byte} {π : Nat → Nat} {pkSeed a16 : List Byte} {t₀ : State} {st : Nat}

/-! ## The groups -/

/-- The groups' loop, at the measure `35 - c₀`. -/
def LI (V : Vec) (S sig : Addr) (idx : Nat) (dg : Nat → Byte) (π : Nat → Nat) (pkSeed a16 : List Byte) (t₀ : State) (m : Nat) (u : State) : Prop :=
  ∃ c₀ < 35, m = 35 - c₀ ∧ GI V S sig idx dg π pkSeed a16 t₀ (dl S) c₀ u

/-- Whether the groups go on after the one at the measure `m`. -/
def more (V : Vec) (m : Nat) : Bool := decide (35 - m + 4 * V.G < 35)

/-- After the last group. -/
def Done (V : Vec) (S sig : Addr) (idx : Nat) (dg : Nat → Byte) (π : Nat → Nat) (pkSeed a16 : List Byte) (t₀ u : State) : Prop :=
  ∃ c, 35 ≤ c ∧ GI V S sig idx dg π pkSeed a16 t₀ (dl S) c u

theorem li_step (H : Ok V) (F : From S sig idx dg π pkSeed a16 t₀) (m : Nat) (u : State) (h : LI V S sig idx dg π pkSeed a16 t₀ m u) :
    WP isa V.vgroup.inline u fun u' => isa.eval .b u' = some (more V m) ∧
      (more V m = false → Done V S sig idx dg π pkSeed a16 t₀ u') ∧
      (more V m = true → m - 4 * V.G < m ∧ LI V S sig idx dg π pkSeed a16 t₀ (m - 4 * V.G) u') := by
  obtain ⟨c₀, hc, rfl, h⟩ := h
  have hG := rowsLen H
  have e : 35 - (35 - c₀) = c₀ := by omega_using [hc]
  refine WP.mono (group_ok H F hc h) fun u' ⟨h', cf⟩ => ⟨by rw [more, e]; exact cf, fun x => ?_, fun x => ?_⟩
  · have := of_decide_eq_false x; rw [e] at this
    exact ⟨_, by omega_using [this], h'⟩
  · have := of_decide_eq_true x; rw [e] at this
    exact ⟨by omega_using [hc, hG], _, this, by omega_using [], h'⟩

theorem start_ok (H : Ok V) (F : From S sig idx dg π pkSeed a16 t₀) :
    WP isa (.block V.vpro) t₀ (LI V S sig idx dg π pkSeed a16 t₀ 35) :=
  WP.mono (vpro_ok H F) fun _ h => ⟨0, by decide, rfl, h.vb.big, h.re, fun _ h => absurd h (Nat.not_lt_zero _)⟩

theorem wp_vzeroupper {is : List Instr} {s : State} {Q : State → Prop}
    (k : ∀ s', s'.gpr = s.gpr → s'.mem = s.mem → s'.rd = s.rd → s'.wr = s.wr → WP isa (.block is) s' Q) :
    WP isa (.block (.vop .vzeroupper :: is)) s Q :=
  WP.cons rfl (k _ (VG.X86_64.VOp.exec_gpr _ _) (VG.X86_64.VOp.exec_mem _ _) (VG.X86_64.VOp.exec_rd _ _) (VG.X86_64.VOp.exec_wr _ _))

/-- All the groups. -/
theorem groups_ok (H : Ok V) (F : From S sig idx dg π pkSeed a16 t₀) :
    WP isa (.seq (.block V.vpro) (.seq (.loop V.vgroup.inline .b) (.block [.vop .vzeroupper]))) t₀ fun u =>
      Big S t₀ u ∧ ∀ i < 35, bytesAt u.mem (at' S (3856 + π i * 16)) 16 = fin pkSeed a16 idx dg t₀ sig (π i) := by
  refine WP.seq <| WP.mono (start_ok H F) fun u h => WP.seq <| WP.mono (wpLoop (more V) (fun m => m - 4 * V.G) (li_step H F) _ h)
    fun v ⟨c, hc, h'⟩ => ?_
  refine wp_vzeroupper fun w hg hm hr hw => WP.block_nil ⟨⟨fun r hr' => ?_, hr.trans h'.big.rd, hw.trans h'.big.wr, by rw [hm]; exact h'.big.frame⟩,
    fun i hi => by rw [hm]; exact h'.ends i (by omega_using [hc, hi]) hi⟩
  rw [hg]; exact h'.big.gpr r hr'

/-! ## The table, and what the chains leave -/

theorem sum_128s : sha2_128s.len = 35 ∧ sha2_128s.n = 16 := ⟨rfl, rfl⟩

/-- After the table. -/
theorem from_perm (E : ChEnv sha2_128s st S sig sp idx dg) {t u : State} (h : XP sha2_128s S sig sp idx dg t)
    (henv : X86_64.Env sha2_128s t.mem S pkSeed a16) (hb : PB sha2_128s S (fun c => (dg c).toNat) t u)
    (hP : PermOk u.mem S (sortedBelow sha2_128s.len (fun c => (dg c).toNat) 16)) :
    From S sig idx dg (pmOf sha2_128s dg) pkSeed a16 u := by
  have hdj : ∀ {o l : Nat}, o + l ≤ 2 ^ 16 → (o + l ≤ 3040 ∨ 3168 ≤ o) →
      ∀ r ∈ [(⟨at' S 3040, 128⟩ : Region)], Region.Disjoint ⟨at' S o, l⟩ r := fun h₁ h₂ r hr => by
    rw [List.mem_singleton.mp hr]; exact Offset.disjoint S (by omega_using [h₂]) (by omega_using [h₁]) (by omega_using [])
  have hg : ∀ r ∈ [Reg.rbx, .r12, .r13], u.gpr r = t.gpr r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> exact hb.gpr _ (by decide) (by decide) (by decide) (by decide)
  have hL := sorted_length (len := sha2_128s.len) (dg := fun c => (dg c).toNat) E.hD
  refine ⟨hb.bx, (hg _ (by decide)).trans h.1.r12, (hg _ (by decide)).trans h.1.r13, hb.hw, by rw [hb.rd]; exact h.1.hsr, E.hS, E.hsfit,
    E.hss, Nat.lt_trans E.hidx' (by decide), E.hD, fun c hc => ?_, ?_, fun i hi => ?_, fun i hi => pmOf_lt (p := sha2_128s) E.hD hi⟩
  · rw [← h.1.dig c hc]
    exact frame_at hb.frame (hdj (l := 1) (by rw [oDigits_eq]; omega_using [hc, sum_128s]) (by rw [oDigits_eq]; omega_using []))
  · exact Env.of_frame (by decide) henv (hb.frame.sub fun r hr => by
      rw [List.mem_singleton.mp hr]
      exact sub_changes (by decide) S _ (Or.inr (Or.inr (Or.inr ⟨by decide, by decide⟩)))) E.hstk
  · rw [hP i (by rw [hL]; exact hi)]
    refine congrArg _ ?_
    rw [pmOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hL]; exact hi), Option.getD_some]

theorem vchains_ok (H : Ok V) (E : ChEnv sha2_128s st S sig sp idx dg) {t : State} (h : XP sha2_128s S sig sp idx dg t)
    (henv : X86_64.Env sha2_128s t.mem S pkSeed a16) :
    WP isa V.vchains.inline t (ChPost sha2_128s st S sig sp idx dg pkSeed a16 t) := by
  show WP isa (.seq (Impl.SlhDsa.X86_64.Verify.permTable sha2_128s) (.seq (.block V.vpro)
    (.seq (.loop V.vgroup.inline .b) (.block [.vop .vzeroupper])))) t _
  refine WP.seq (permTable_ok (dg := fun c => (dg c).toNat) (by decide) (by decide) h.1.bx h.1.hw
    (fun c hc => by rw [h.1.dig c hc]) E.hD fun u hb hP => ?_)
  refine WP.mono (groups_ok H (from_perm E h henv hb hP)) fun v ⟨B, e⟩ => ⟨fun r hr => (B.gpr r hr).trans ?_, B.rd.trans hb.rd,
    B.wr.trans hb.wr, fun c hc => ?_, (hb.frame.sub fun r hr => ?_).trans (B.frame.sub fun r hr => ?_)⟩
  · simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hb.gpr _ (by decide) (by decide) (by decide) (by decide)
  · obtain ⟨i, hi, x⟩ := (permAt_facts (by decide) E.hD hP).2 c hc
    have x' : pmOf sha2_128s dg i = c := by
      have hL := sorted_length (len := sha2_128s.len) (dg := fun c => (dg c).toNat) E.hD
      rw [← x, permAt, hP i (by rw [hL]; exact hi), pmOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hL]; exact hi),
        Option.getD_some, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (Nat.lt_trans (sorted_lt 16 (List.getElem_mem _)) (by decide))]
    have y := e i hi
    rw [x'] at y
    refine Eq.trans y ?_
    have s : sgv u sig c = bytesAt t.mem (sig + BitVec.ofNat 64 (c * 16)) 16 := bytesAt_frame hb.frame (fun r hr => by
      rw [List.mem_singleton.mp hr]
      exact (E.hss.sub_left (Offset.sub_base sig (by
        have : c < 35 := hc
        show c * 16 + 16 ≤ (35 + 9) * 16; omega_using [this]))).sub_right (Offset.sub_base S (by decide))) (by decide)
    rw [fin, val, s]; rfl
  · rw [List.mem_singleton.mp hr]; exact ⟨_, by simp [chainsFrame], fun _ h => h⟩
  · simp only [BF, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨⟨S, 1600⟩, by simp [chainsFrame, chFrame], fun _ h => h⟩
    · exact ⟨⟨at' S (Layout.laneB 0 + sha2_128s.n + 32), sha2_128s.len * sha2_128s.n⟩, by simp [chainsFrame], fun _ h => h⟩

/-! ## Constant time -/

/-- A run: what it has, for some state before the group, seed and addresses. -/
def Run (S sig : Addr) (idx : Nat) (dg : Nat → Byte) (π : Nat → Nat) (I : List Byte → List Byte → State → State → Prop) (u : State) : Prop :=
  ∃ pk a t₀, From S sig idx dg π pk a t₀ ∧ I pk a t₀ u

theorem Run.wp {I J : List Byte → List Byte → State → State → Prop} {R : State → Prop} {c : Prog isa}
    (h : ∀ {pk a t₀ u}, From S sig idx dg π pk a t₀ → I pk a t₀ u → WP isa c u fun u' => J pk a t₀ u' ∧ R u') {u : State}
    (hu : Run S sig idx dg π I u) : WP isa c u fun u' => Run S sig idx dg π J u' ∧ R u' := by
  obtain ⟨pk, a, t₀, F, hu⟩ := hu
  exact WP.mono (h F hu) fun _ h' => ⟨⟨pk, a, t₀, F, h'.1⟩, h'.2⟩

theorem Run.wp' {I J : List Byte → List Byte → State → State → Prop} {c : Prog isa}
    (h : ∀ {pk a t₀ u}, From S sig idx dg π pk a t₀ → I pk a t₀ u → WP isa c u (J pk a t₀)) {u : State}
    (hu : Run S sig idx dg π I u) : WP isa c u (Run S sig idx dg π J) := by
  obtain ⟨pk, a, t₀, F, hu⟩ := hu
  exact WP.mono (h F hu) fun _ h' => ⟨pk, a, t₀, F, h'⟩

/-- What a register that the code's addresses use holds in the groups. -/
def regv (S sig : Addr) (idx δ c₀ : Nat) : Reg → BitVec 64
  | .rbx => S
  | .r12 => BitVec.ofNat 64 idx
  | .r13 => sig
  | .r8 => S + BitVec.ofNat 64 δ
  | _ => BitVec.ofNat 64 c₀

theorem GG.regs (F : From S sig idx dg π pkSeed a16 t₀) {δ c₀ : Nat} {u : State} (h : GG V S a16 t₀ δ c₀ u) :
    ∀ r ∈ [Reg.rbx, .r12, .r13, .r8, .r11], u.gpr r = regv S sig idx δ c₀ r := fun r hr => by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · exact h.bx F
  · exact (h.vb.gpr _ (by decide)).trans F.r12
  · exact (h.vb.gpr _ (by decide)).trans F.r13
  · exact h.r8 F
  · exact h.r11

/-- The taint analysis proves `c` constant time from the registers `rs`. -/
def Checks (rs : List Reg) (c : Prog isa) : Prop := ∃ hc, (taint.check (Taint.ofRegs rs) c hc).isSome = true

theorem Checks.rel {P : State → State → Prop} {rs : List Reg} {c : Prog isa} (h : Checks rs c)
    (hr : ∀ x y, P x y → ∀ r ∈ rs, x.gpr r = y.gpr r) : RelCT isa P c fun _ _ => True := taintR rs hr h.choose_spec

/-- What the proof asks of the code of `V`. -/
structure VGroup (V : Vec) : Prop where
  ok : Ok V
  inl : V.vchains.InlineOk = true
  nosp : NoSp V.vchains
  nomx : V.vchains.allInstrs (fun i => !loadsMxcsr i) = true
  prep : Checks [Reg.rax, .rbx, .r12, .r13, .r8, .r10]
    (.block (V.vlaneAdrs ++ ([.shift .shl .rax 4, .alu .add .rax (.reg .r13)] ++
      ((List.range 4).flatMap (fun w => [.mov32 .rcx (.mem (at_ .rax (4 * w))), .bswap32 .rcx,
        .store32 (V.lane w) .rcx, .store32 (V.lane (16 + w)) .rcx]) ++
      [.alu .add .r10 (.imm 1), .alu .cmp .r10 (.imm (BitVec.ofNat 32 (4 * V.G)))]))))
  set : Checks [Reg.r8, .rsi]
    (.block V.setStep)
  step : Checks [Reg.rbx, .r8, .rsi]
    V.vstep.inline
  out₁ : Checks [Reg.r8, .r10]
    (.block [.mov32 .rax (.mem (V.lane 21))])
  out₂ : Checks [Reg.rax, .rbx, .r8, .r10]
    (.block ([.shift .shr .rax 12, .alu .add .rax (.reg .rbx)] ++
      ((List.range 4).flatMap (fun w => [.mov32 .rcx (.mem (V.lane w)), .bswap32 .rcx,
        .store32 (at_ .rax (Layout.laneB 0 + 48 + 4 * w)) .rcx]) ++
      [.alu .add .r10 (.imm 1), .alu .cmp .r10 (.imm (BitVec.ofNat 32 (4 * V.G)))])))
  next : Checks []
    (.block [.alu .add .r11 (.imm (BitVec.ofNat 32 (4 * V.G))), .alu .cmp .r11 (.imm 35)])
  pro : Checks [Reg.rbx]
    (.block V.vpro)

theorem chain_ct {P : State → State → Prop} (hr : ∀ x y, P x y → ∀ r ∈ [Reg.rbx, .r11, .r10], x.gpr r = y.gpr r) :
    RelCT isa P (.block vlaneChain) fun _ _ => True := taintR _ hr (by taint_decide)

/-- Code that uses no address. -/
theorem regs_ct {P : State → State → Prop} {l : List Instr} {hc : VG.Taint.Hint taint.T}
    (h : (taint.check (Taint.ofRegs []) (.block l) hc).isSome = true) : RelCT isa P (.block l) fun _ _ => True :=
  taintR [] (fun _ _ _ _ h => absurd h List.not_mem_nil) h

theorem zero_ct {P : State → State → Prop} : RelCT isa P (.block [.mov32 .rsi (.imm 15), .mov32 .r10 (.imm 0)]) fun _ _ => True :=
  regs_ct (by taint_decide)
theorem zero_ct' {P : State → State → Prop} : RelCT isa P (.block [.mov32 .r10 (.imm 0)]) fun _ _ => True :=
  regs_ct (by taint_decide)
theorem vzu_ct {P : State → State → Prop} : RelCT isa P (.block [.vop .vzeroupper]) fun _ _ => True :=
  regs_ct (by taint_decide)

/-- Two runs with the same values in the registers `rs`. -/
theorem same2 {P : State → State → Prop} {rs : List Reg} (f : Reg → BitVec 64) (h : ∀ x y, P x y → (∀ r ∈ rs, x.gpr r = f r) ∧ ∀ r ∈ rs, y.gpr r = f r) :
    ∀ x y, P x y → ∀ r ∈ rs, x.gpr r = y.gpr r := fun x y p r hr => ((h x y p).1 r hr).trans ((h x y p).2 r hr).symm

section
variable (G : VGroup V) {δ c₀ : Nat} (hc₀ : c₀ < 35)
include G

/-- A lane after its chain is known. -/
def AL (V : Vec) (S sig : Addr) (idx : Nat) (dg : Nat → Byte) (π : Nat → Nat) (δ c₀ n : Nat) (u : State) : Prop :=
  Run S sig idx dg π (fun _ a t₀ u => GG V S a t₀ δ c₀ u ∧ u.gpr .rax = BitVec.ofNat 64 (cOf π c₀ n) ∧ u.gpr .r10 = BitVec.ofNat 64 n) u

include hc₀ in
theorem prepLane_ct {n : Nat} (hn : n < 4 * V.G) :
    RelCT isa (fun a b => Run S sig idx dg π (fun _ a t₀ => PL V S sig idx dg π a t₀ δ c₀ n) a ∧
      Run S sig idx dg π (fun _ a t₀ => PL V S sig idx dg π a t₀ δ c₀ n) b) (.block V.vprepLane) fun _ _ => True := by
  unfold Vec.vprepLane
  refine RelCT.block_append ?_
  have w : ∀ u, Run S sig idx dg π (fun _ a t₀ => PL V S sig idx dg π a t₀ δ c₀ n) u → WP isa (.block vlaneChain) u (AL V S sig idx dg π δ c₀ n) :=
    fun u h => Run.wp' (fun F h => WP.mono (laneChain_ok G.ok F hc₀ hn h.gg h.r10) fun _ ⟨p, a, g, _⟩ =>
      ⟨p, a, (g _ (by decide) (by decide)).trans h.r10⟩) h
  refine relSeq (chain_ct ?_) w w (G.prep.rel ?_)
  · refine same2 (fun r => if r = .r10 then BitVec.ofNat 64 n else regv S sig idx δ c₀ r) fun x y ⟨hx, hy⟩ => ?_
    have k : ∀ {u}, Run S sig idx dg π (fun _ a t₀ => PL V S sig idx dg π a t₀ δ c₀ n) u →
        ∀ r ∈ [Reg.rbx, .r11, .r10], u.gpr r = if r = .r10 then BitVec.ofNat 64 n else regv S sig idx δ c₀ r := fun ⟨_, _, _, F, h⟩ r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      exacts [h.gg.regs F _ (by decide), h.gg.regs F _ (by decide), h.r10]
    exact ⟨k hx, k hy⟩
  · refine same2 (fun r => if r = .r10 then BitVec.ofNat 64 n else if r = .rax then BitVec.ofNat 64 (cOf π c₀ n) else regv S sig idx δ c₀ r)
      fun x y ⟨hx, hy⟩ => ?_
    have k : ∀ {u}, AL V S sig idx dg π δ c₀ n u → ∀ r ∈ [Reg.rax, .rbx, .r12, .r13, .r8, .r10], u.gpr r =
        if r = .r10 then BitVec.ofNat 64 n else if r = .rax then BitVec.ofNat 64 (cOf π c₀ n) else regv S sig idx δ c₀ r :=
      fun ⟨_, _, _, F, h, ha, ht⟩ r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
        exacts [ha, h.regs F _ (by decide), h.regs F _ (by decide), h.regs F _ (by decide), h.regs F _ (by decide), ht]
    exact ⟨k hx, k hy⟩

theorem outLane_ct {n : Nat} (hn : n < 4 * V.G) :
    RelCT isa (fun a b => Run S sig idx dg π (fun pk a t₀ => OL V S sig idx dg π pk a t₀ δ c₀ n) a ∧
      Run S sig idx dg π (fun pk a t₀ => OL V S sig idx dg π pk a t₀ δ c₀ n) b) (.block V.voutLane) fun _ _ => True := by
  unfold Vec.voutLane
  refine RelCT.block_append ?_
  have w : ∀ u, Run S sig idx dg π (fun pk a t₀ => OL V S sig idx dg π pk a t₀ δ c₀ n) u → WP isa (.block [.mov32 .rax (.mem (V.lane 21))]) u
      (Run S sig idx dg π fun pk a t₀ u' => OL V S sig idx dg π pk a t₀ δ c₀ n u' ∧
        u'.gpr .rax = (BitVec.ofNat 32 (cOf π c₀ n) <<< 16 : BitVec 32).setWidth 64) :=
    fun u h => Run.wp' (fun F h => outChain_ok G.ok F hn h) h
  have k : ∀ {pk a t₀ u}, From S sig idx dg π pk a t₀ → OL V S sig idx dg π pk a t₀ δ c₀ n u → ∀ r ∈ [Reg.rbx, .r8, .r10], u.gpr r =
      if r = .r10 then BitVec.ofNat 64 n else regv S sig idx δ c₀ r := fun F h r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    exacts [h.gg.regs (F.re h.big) _ (by decide), h.gg.regs (F.re h.big) _ (by decide), h.r10]
  refine relSeq (G.out₁.rel ?_) w w (G.out₂.rel ?_)
  · exact fun x y ⟨⟨_, _, _, F, h⟩, ⟨_, _, _, F', h'⟩⟩ r hr => (k F h r (.tail _ hr)).trans (k F' h' r (.tail _ hr)).symm
  · intro x y ⟨⟨_, _, _, F, h, a⟩, ⟨_, _, _, F', h', a'⟩⟩ r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact a.trans a'.symm
    · exact (k F h r hr).trans (k F' h' r hr).symm

include hc₀ in
theorem group_ct :
    RelCT isa (fun a b => Run S sig idx dg π (fun pk a t₀ => GI V S sig idx dg π pk a t₀ δ c₀) a ∧
      Run S sig idx dg π (fun pk a t₀ => GI V S sig idx dg π pk a t₀ δ c₀) b) V.vgroup.inline fun _ _ => True := by
  have H := G.ok
  have h0 : 0 < 4 * V.G := by have := rowsLen H; omega_using [this]
  -- the state before the group, and what it has, stay with the lanes and the steps
  let J (I : List Byte → List Byte → State → State → Prop) : State → Prop := Run S sig idx dg π fun pk a u₀ v =>
    ∃ t₀, From S sig idx dg π pk a t₀ ∧ GI V S sig idx dg π pk a t₀ δ c₀ u₀ ∧ I pk a u₀ v
  have jw : ∀ {I K : List Byte → List Byte → State → State → Prop} {c : Prog isa},
      (∀ {pk a t₀ u}, From S sig idx dg π pk a t₀ → I pk a t₀ u → WP isa c u (K pk a t₀)) → ∀ u, J I u → WP isa c u (J K) :=
    fun h u ⟨pk, a, u₀, F, t₀, F₀, g, i⟩ => WP.mono (h F i) fun _ k => ⟨pk, a, u₀, F, t₀, F₀, g, k⟩
  have jr : ∀ {I : List Byte → List Byte → State → State → Prop} {u}, J I u → Run S sig idx dg π I u :=
    fun ⟨pk, a, u₀, F, _, _, _, i⟩ => ⟨pk, a, u₀, F, i⟩
  have w₀ : ∀ u, Run S sig idx dg π (fun pk a t₀ => GI V S sig idx dg π pk a t₀ δ c₀) u →
      WP isa (.block [.mov32 .rsi (.imm 15), .mov32 .r10 (.imm 0)]) u (J fun _ a t₀ => PL V S sig idx dg π a t₀ δ c₀ 0) :=
    fun u ⟨pk, a, t₀, F, h⟩ => WP.mono (lane0_ok H (F.re h.big) h.gg) fun _ k => ⟨pk, a, u, F.re h.big, t₀, F, h, k⟩
  refine relSeq zero_ct w₀ w₀ ?_
  have w₁ := jw (I := fun _ a t₀ => PL V S sig idx dg π a t₀ δ c₀ 0) (K := fun _ a t₀ => PL V S sig idx dg π a t₀ δ c₀ (4 * V.G))
    (c := .loop (.block V.vprepLane) .ne) fun F h => count_wp (fun n hn s hs => prepLane_ok H F hc₀ hn hs) h0 h
  refine relSeq (RelCT.mono (count_rel (fun n hn => prepLane_ct G hc₀ hn)
    (fun n hn s hs => Run.wp (fun F h => prepLane_ok H F hc₀ hn h) hs) (fun n hn s hs => Run.wp (fun F h => prepLane_ok H F hc₀ hn h) hs) h0)
    (fun _ _ h => ⟨jr h.1, jr h.2⟩) fun _ _ h => h) w₁ w₁ ?_
  generalize hj : dmin dg π c₀ (4 * V.G) = j at *
  have hj' : j ≤ 15 := by rw [← hj]; exact dmin_le ..
  have w₂ := jw (I := fun _ a t₀ => PL V S sig idx dg π a t₀ δ c₀ (4 * V.G))
    (K := fun pk a t₀ u => VI V S sig idx dg π pk a t₀ δ c₀ j u ∧ u.cf = some (decide (j < 15)))
    (c := .block V.setStep) fun F h => by rw [← hj]; exact prepEnd_ok H F h
  refine relSeq (G.set.rel ?_) w₂ w₂ ?_
  · intro x y ⟨⟨_, _, _, F, _, _, _, h⟩, ⟨_, _, _, F', _, _, _, h'⟩⟩ r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact (h.gg.regs F _ (by decide)).trans (h'.gg.regs F' _ (by decide)).symm
    · exact h.rsi.trans h'.rsi.symm
  have w₃ := jw (I := fun pk a t₀ u => VI V S sig idx dg π pk a t₀ δ c₀ j u ∧ u.cf = some (decide (j < 15)))
    (K := fun pk a t₀ => VI V S sig idx dg π pk a t₀ δ c₀ 15) (c := .ite .b (.loop V.vstep.inline .ne) (.block []))
    fun F h => steps_ok H F hj' h.1 h.2
  refine relSeq (RelCT.ite (fun x y ⟨⟨_, _, _, _, _, _, _, h⟩, ⟨_, _, _, _, _, _, _, h'⟩⟩ => h.2.trans h'.2.symm) ?_
    (RelCT.block_nil fun _ _ _ => trivial)) w₃ w₃ ?_
  · by_cases c : j < 15
    swap
    · refine RelCT.of_false fun x y ⟨⟨⟨_, _, _, _, _, _, _, h⟩, _⟩, e⟩ => ?_
      have e' : x.cf = some true := e
      rw [h.2, decide_eq_false c] at e'; cases e'
    refine RelCT.mono (count_rel (I₁ := fun n => Run S sig idx dg π fun pk a t₀ => VI V S sig idx dg π pk a t₀ δ c₀ n)
      (I₂ := fun n => Run S sig idx dg π fun pk a t₀ => VI V S sig idx dg π pk a t₀ δ c₀ n) (fun n hn => G.step.rel ?_)
      (fun n hn s hs => Run.wp (fun F h => vstep_ok H F hn h) hs) (fun n hn s hs => Run.wp (fun F h => vstep_ok H F hn h) hs) c)
      (fun x y ⟨⟨⟨_, _, _, F, _, _, _, h⟩, ⟨_, _, _, F', _, _, _, h'⟩⟩, _⟩ => ⟨⟨_, _, _, F, h.1⟩, _, _, _, F', h'.1⟩) fun _ _ h => h
    intro x y ⟨⟨_, _, _, F, h⟩, ⟨_, _, _, F', h'⟩⟩ r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact (h.gg.regs F _ (by decide)).trans (h'.gg.regs F' _ (by decide)).symm
    · exact (h.gg.regs F _ (by decide)).trans (h'.gg.regs F' _ (by decide)).symm
    · exact h.rsi.trans h'.rsi.symm
  have w₄ : ∀ u, J (fun pk a t₀ => VI V S sig idx dg π pk a t₀ δ c₀ 15) u → WP isa (.block [.mov32 .r10 (.imm 0)]) u
      (Run S sig idx dg π fun pk a t₀ => OL V S sig idx dg π pk a t₀ δ c₀ 0) :=
    fun u ⟨pk, a, _, _, t₀, F₀, g, i⟩ => WP.mono (out0_ok H F₀ g i) fun _ k => ⟨pk, a, t₀, F₀, k⟩
  refine relSeq zero_ct' w₄ w₄ ?_
  have w₅ : ∀ u, Run S sig idx dg π (fun pk a t₀ => OL V S sig idx dg π pk a t₀ δ c₀ 0) u → WP isa (.loop (.block V.voutLane) .ne) u
      fun _ => True := fun u hu => WP.mono (Run.wp' (J := fun pk a t₀ => OL V S sig idx dg π pk a t₀ δ c₀ (4 * V.G))
        (fun F h => count_wp (fun n hn s hs => outLane_ok H F hn hs) h0 h) hu) fun _ _ => trivial
  exact relSeq (count_rel (fun n hn => outLane_ct G hn) (fun n hn s hs => Run.wp (fun F h => outLane_ok H F hn h) hs)
    (fun n hn s hs => Run.wp (fun F h => outLane_ok H F hn h) hs) h0) w₅ w₅ (G.next.rel fun _ _ _ _ h => absurd h List.not_mem_nil)

/-- All the groups, in two runs. -/
theorem groups_ct :
    RelCT isa (fun a b => Run S sig idx dg π (fun _ _ t₀ u => u = t₀) a ∧ Run S sig idx dg π (fun _ _ t₀ u => u = t₀) b)
      (.seq (.block V.vpro) (.seq (.loop V.vgroup.inline .b) (.block [.vop .vzeroupper]))) fun _ _ => True := by
  have H := G.ok
  have w₀ : ∀ u, Run S sig idx dg π (fun _ _ t₀ u => u = t₀) u → WP isa (.block V.vpro) u
      (Run S sig idx dg π fun pk a t₀ => LI V S sig idx dg π pk a t₀ 35) := fun u hu => Run.wp' (fun F h => by rw [h]; exact start_ok H F) hu
  have hI : ∀ m s, Run S sig idx dg π (fun pk a t₀ => LI V S sig idx dg π pk a t₀ m) s → WP isa V.vgroup.inline s fun s' =>
      isa.eval .b s' = some (more V m) ∧ (more V m = false → True) ∧
        (more V m = true → m - 4 * V.G < m ∧ Run S sig idx dg π (fun pk a t₀ => LI V S sig idx dg π pk a t₀ (m - 4 * V.G)) s') :=
    fun m s ⟨pk, a, t₀, F, h⟩ => WP.mono (li_step H F m s h) fun s' ⟨e, _, k⟩ =>
      ⟨e, fun _ => trivial, fun x => ⟨(k x).1, pk, a, t₀, F, (k x).2⟩⟩
  refine relSeq (G.pro.rel ?_) w₀ w₀ (relSeq (B₁ := fun _ => True) (B₂ := fun _ => True)
    (RelCT.mono (relLoop (more V) (fun m => m - 4 * V.G) (fun m => ?_) hI hI 35) (fun _ _ h => h) fun _ _ _ => trivial)
    (fun _ h => wpLoop (more V) (fun m => m - 4 * V.G) hI _ h) (fun _ h => wpLoop (more V) (fun m => m - 4 * V.G) hI _ h) vzu_ct)
  · intro x y ⟨⟨_, _, _, F, h⟩, ⟨_, _, _, F', h'⟩⟩ r hr
    rw [List.mem_singleton.mp hr, h, h']; exact F.bx.trans F'.bx.symm
  · by_cases hm : 1 ≤ m ∧ m ≤ 35
    swap
    · exact RelCT.of_false fun x y ⟨⟨_, _, _, _, c₀, hc, e, _⟩, _⟩ => hm ⟨by omega_using [hc, e], by omega_using [e]⟩
    refine RelCT.mono (group_ct (S := S) (sig := sig) (idx := idx) (dg := dg) (π := π) G (c₀ := 35 - m) (δ := dl S) (by omega_using [hm])) (fun x y ⟨⟨pk, a, t₀, F, c₀, hc, e, h⟩, ⟨pk', a', t₀', F', c₀', hc', e', h'⟩⟩ => ?_)
      fun _ _ h => h
    have x₁ : c₀ = 35 - m := by omega_using [hc, e]
    have x₂ : c₀' = 35 - m := by omega_using [hc', e']
    subst x₁; subst x₂
    exact ⟨⟨pk, a, t₀, F, h⟩, pk', a', t₀', F', h'⟩

end

/-! ## The function -/

/-- What the chains' code needs of the state for its calls to be inlined. -/
theorem xp_clear (E : ChEnv sha2_128s st S sig sp idx dg) (hst : 32 ≤ st) (hs62 : st < 2 ^ 62) {t : State} (h : XP sha2_128s S sig sp idx dg t) :
    Clear (hole (t.gpr .rsp)) t := fun r hr => by
  have hs : Region.Sub (hole sp) (below sp st) := fun x hx =>
    below_sub (a := 8) (b := st) (by omega_using [hst]) (by omega_using [hs62]) x (hole_sub (Nat.le_refl 8) (by decide) x hx)
  rw [h.1.rd, h.1.wr] at hr
  rw [h.1.sp]
  simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
  have dS := (E.hstk.sub_left hs).symm
  rcases hr with rfl | rfl | rfl
  · exact E.hsb.sub_right hs
  · exact dS
  · exact dS.sub_left (Region.sub_prefix (by decide))

/-- The chains side by side are what `xmssPk` needs of its chains. -/
theorem chainsOk (G : VGroup V) (hst : 32 ≤ st) (hs62 : st < 2 ^ 62) (hd : V.vchains.depth ≤ 4) : ChainsOk sha2_128s st V.vchains := by
  have hs : ∀ {sp : Addr}, Region.Sub (hole sp) (below sp st) := fun {sp} x hx =>
    below_sub (a := 8) (b := st) (by omega_using [hst]) (by omega_using [hs62]) x (hole_sub (Nat.le_refl 8) (by decide) x hx)
  refine ⟨fun {S sig sp idx dg} E {t} h {pk a} henv => ?_, fun {S sig sp idx dg} E => ?_, G.nosp, G.nomx, hd⟩
  · refine WP.mono (WP.of_inline G.inl (xp_clear E hst hs62 h) (vchains_ok G.ok E h henv)) fun _ ⟨b, hv, un, e, _, k⟩ => ?_
    subst e
    rw [h.1.sp]
    have hf : Frame [hole sp] b.mem (b.patch (hole sp) hv un).mem := fun x hx => State.patch_mem (hx _ (List.mem_singleton_self _))
    refine ⟨k.gpr, k.rd, k.wr, fun c hc => ?_, k.frame.trans (hf.sub fun r hr => ?_)⟩
    · refine (bytesAt_frame hf (fun r hr => ?_) (by decide)).trans (k.ends c hc)
      rw [List.mem_singleton.mp hr]
      refine ((E.hstk.sub_left hs).sub_right (Offset.sub_base S ?_)).symm
      have : c < 35 := hc
      show 3808 + 16 + 32 + c * 16 + 16 ≤ _; omega_using [this]
    · rw [List.mem_singleton.mp hr]; exact ⟨below sp st, by simp [chainsFrame, chFrame], hs⟩
  · refine RelCT.of_inline G.inl (fun x y ⟨hx, hy⟩ => ?_) (fun x y ⟨hx, hy⟩ => ⟨xp_clear E hst hs62 hx, xp_clear E hst hs62 hy⟩)
      (fun x y ⟨hx, hy⟩ => hx.1.sp.trans hy.1.sp.symm) ?_
    · obtain ⟨_, _, e₁⟩ := hx.1.env
      obtain ⟨_, _, e₂⟩ := hy.1.env
      obtain ⟨_, _, x₁, _⟩ := vchains_ok G.ok E hx e₁
      obtain ⟨_, _, x₂, _⟩ := vchains_ok G.ok E hy e₂
      exact ⟨⟨_, _, x₁⟩, _, _, x₂⟩
    · have w : ∀ t, XP sha2_128s S sig sp idx dg t → WP isa (Impl.SlhDsa.X86_64.Verify.permTable sha2_128s) t
          (Run S sig idx dg (pmOf sha2_128s dg) fun _ _ t₀ u => u = t₀) := fun t h => by
        obtain ⟨pk, a, e⟩ := h.1.env
        exact permTable_ok (dg := fun c => (dg c).toNat) (by decide) (by decide) h.1.bx h.1.hw
          (fun c hc => by rw [h.1.dig c hc]) E.hD fun u hb hP => ⟨pk, a, u, from_perm E h e hb hP, rfl⟩
      exact relSeq (pt_ct (.inl rfl) rfl E.hD) w w (groups_ct G)

/-! ## The implementations -/

theorem vgroup_avx512 : VGroup avx512 where
  ok := avx512_ok
  inl := by kernel_rfl
  nosp := nospB (by kernel_rfl)
  nomx := by kernel_rfl
  prep := ⟨_, by taint_decide⟩
  set := ⟨_, by taint_decide⟩
  step := ⟨_, by taint_decide⟩
  out₁ := ⟨_, by taint_decide⟩
  out₂ := ⟨_, by taint_decide⟩
  next := ⟨_, by taint_decide⟩
  pro := ⟨_, by taint_decide⟩

theorem vgroup_avx2 : VGroup avx2 where
  ok := avx2_ok
  inl := by kernel_rfl
  nosp := nospB (by kernel_rfl)
  nomx := by kernel_rfl
  prep := ⟨_, by taint_decide⟩
  set := ⟨_, by taint_decide⟩
  step := ⟨_, by taint_decide⟩
  out₁ := ⟨_, by taint_decide⟩
  out₂ := ⟨_, by taint_decide⟩
  next := ⟨_, by taint_decide⟩
  pro := ⟨_, by taint_decide⟩

theorem vdepth (V : Vec) : V.vchains.depth ≤ 3 := by
  simp [Vec.vchains, Vec.vgroup, Vec.vstep, Vec.hash, Vec.rounds8, Impl.SlhDsa.X86_64.Verify.permTable,
    Impl.SlhDsa.X86_64.Verify.permDigit, Code.depth]

end VG.Proof.SlhDsa.X86_64.WotsSha2.Ver
