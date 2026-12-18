module

public import VerifiedGarbage.Proof.SlhDsa.RISCV64.Blocks
public import VerifiedGarbage.Proof.SlhDsa.RISCV64.Contracts
public import VerifiedGarbage.Proof.SlhDsa.RISCV64.Sz
public import VerifiedGarbage.Proof.Framework.RISCV64.CallAny
public import VerifiedGarbage.Impl.SlhDsa.RISCV64.Wots
import VerifiedGarbage.Proof.Framework.Covers
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega

-- separate module: `WotsChain` builds on it; keeping the calls of `thash` and the setup here keeps each
-- module's proofs small.

/-!
# SLH-DSA on RISC-V: `wotsLeaves4`, its calls of `thash`, prologue and setup

As on AArch64 (`Proof/SlhDsa/AArch64/WotsBase.lean`). A call of a `thash`
of four lanes for `p`, any code `t4` that meets `thash4Contract (famOf p) 4
p.n` (`T4Ok`) and takes at most `t4Stack` bytes of stack, on four lanes of
`stride` bytes at `scratch + o`, with `work` at `scratch + oW` (`t4call_ok`):
each output, at `n + 32` in its lane, is the family's tweakable hash of its
message, with the key the first `n` bytes of lane 0, and the memory changes
only in the outputs, `work[0..workUsed)` and the stack below the stack
pointer. Then, for `wotsLeaves4`: the facts of the entry state the proof
uses (`Entry`), what holds at every point of the code (`Base`: the
registers that hold the arguments, the callee-saved registers the code does
not use, the caller's registers in frame 0, and the frame of what the
function may change), the prologue and the setup of the lanes' addresses,
and the calls of `thash` from a state with `Base` (`tcall_ok`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.RISCV64.Wots4

open VG VG.RISCV64 VG.RISCV64.Steps VG.Proof.SlhDsa.RISCV64.Blocks
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.RISCV64

/-- The contract of the `thash` of four lanes that `wotsLeaves4` calls. -/
abbrev t4K (p : Params) : Contract isa := thash4Contract (famOf p) 4 p.n

/-- Code that meets it, as `WP.callAny` takes it. -/
abbrev T4Ok (p : Params) (t4 : Prog isa) : Prop :=
  ∀ s, (t4K p).pre s → ∃ t s', Exec isa t4 s t s' ∧ abiPreserved s s' ∧ (t4K p).post s s'

/-- What the code needs of the family of a parameter set it is built for. -/
theorem _root_.VG.Proof.SlhDsa.RISCV64.Sz.fok {p : Params} (h : Sz p) : FamOk p := FamOk.of_fam7 h.fam

/-! ## Calling `thash` on the lanes of the working space -/

/-- What a call of `thash` on the lanes at `S + o` changes, from a state
whose stack pointer is `sp`. -/
def t4ch (n : Nat) (S : Addr) (o st : Nat) (sp : Addr) : List Region :=
  (List.range 4).map (fun j => ⟨at' S (o + j * st + n + 32), n⟩) ++
    [⟨at' S Layout.oW, workUsed⟩, below sp t4Stack]

/-- The regions a call of `thash` on the lanes at `S + o` is given: the lanes and `work`. -/
def t4wr (S : Addr) (o st : Nat) : List Region := [⟨at' S o, 4 * st⟩, ⟨at' S Layout.oW, workLen⟩]

/-- The lanes of `A` or of `B`. -/
def Lanes (o st : Nat) : Prop := (o = 1024 ∧ st = 128) ∨ (o = 3488 ∧ st = 2208)

theorem Lanes.facts {o st : Nat} (h : Lanes o st) :
    1024 ≤ o ∧ o + 4 * st ≤ 12320 ∧ (o + 4 * st ≤ 2048 ∨ 3488 ≤ o) ∧ o % 8 = 0 ∧ st % 8 = 0 ∧
      st < 2048 + 2048 ∧ o < 2048 + 2048 := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

theorem ce_gpr {s : State} (rd wr : List Region) {r : Reg} (h : r ∉ linkRegs) :
    (s.callEntry.withRegions rd wr).gpr r = s.gpr r := by
  rw [State.withRegions_gpr]; exact State.callEntry_gpr _ h

/-- The regions of the call are in the caller's writable regions. -/
theorem t4cov {s : State} {S : Addr} {o st : Nat} (hscr : (⟨S, 65536⟩ : Region) ∈ s.wr) (hl : Lanes o st) :
    Covers ([] ++ t4wr S o st) (s.rd ++ s.wr) ∧ Covers (t4wr S o st) s.wr := by
  obtain ⟨-, hol, -⟩ := hl.facts
  have h : Covers (t4wr S o st) s.wr := Covers.of_sub fun r hr => by
    simp only [t4wr, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨_, hscr, o, rfl, by show o + 4 * st ≤ 65536; omega_using [hol]⟩
    · exact ⟨_, hscr, Layout.oW, rfl, by show Layout.oW + workLen ≤ 65536; simp only [workLen, oW_eq]; decide⟩
  exact ⟨by rw [List.nil_append]; exact fun a n hi => InRegions.rdwr (h a n hi), h⟩

/-- The callee's precondition, at the entry of a call of `thash` on the lanes at `S + o`. -/
theorem t4pre {F : Thash4Fam} {n : Nat} {s : State} {S : Addr} {o st len : Nat}
    (hfit : S.toNat + 65536 ≤ 2 ^ 64) (hS : S.toNat % 8 = 0) (hl : Lanes o st)
    (h0 : s.gpr .a0 = at' S o) (h1 : s.gpr .a1 = BitVec.ofNat 64 st) (h2 : s.gpr .a2 = BitVec.ofNat 64 len)
    (h3 : s.gpr .a3 = at' S (o + n + 32)) (h4 : s.gpr .a4 = at' S Layout.oW)
    (hlp : 0 < len) (hlm : len % 8 = 0) (hll : len ≤ st) (hno : n + 32 + n ≤ st) (hlo : F.LenOk n len)
    (hspa : s.sp.toNat % 16 = 0) (hsp : t4Stack ≤ s.sp.toNat) (hstk : (below s.sp t4Stack).Disjoint ⟨S, 65536⟩)
    (hr : F.Ready s.mem (at' S Layout.oW) (bytesAt s.mem (at' S o) n)) :
    (thash4Contract F 4 n).pre (s.callEntry.withRegions [] (t4wr S o st)) := by
  obtain ⟨ho, hol, hdis, ho8, hs8, hst, -⟩ := hl.facts
  have hst' : (BitVec.ofNat 64 st).toNat = st := by rw [BitVec.toNat_ofNat]; omega_using [hst]
  have hlen' : (BitVec.ofNat 64 len).toNat = len := by rw [BitVec.toNat_ofNat]; omega_using [hst, hll]
  have g0 := ce_gpr (s := s) [] (t4wr S o st) (r := .a0) (by decide)
  have g1 := ce_gpr (s := s) [] (t4wr S o st) (r := .a1) (by decide)
  have g2 := ce_gpr (s := s) [] (t4wr S o st) (r := .a2) (by decide)
  have g3 := ce_gpr (s := s) [] (t4wr S o st) (r := .a3) (by decide)
  have g4 := ce_gpr (s := s) [] (t4wr S o st) (r := .a4) (by decide)
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp only [g0, g1, g2, g3, g4, h0, h1, h2, h3, h4, hst', hlen', State.withRegions_sp,
    State.callEntry_sp, State.withRegions_mem, State.callEntry_mem, oW_eq, workLen]
  · rfl
  · exact disj_scr S (by omega_using [hdis]) (by omega_using [hol]) (by decide)
  · rw [toNat_at (by omega_using [hfit, hol])]; omega_using [hfit, hol]
  · rw [toNat_at (by omega_using [hfit])]; omega_using [hfit]
  · exact al_at hS (by omega_using [hfit, hol]) ho8
  · exact hs8
  · exact al_at hS (by omega_using [hfit]) (by decide)
  · exact hlp
  · exact hlm
  · exact hll
  · rw [at_add, Nat.add_assoc]
  · exact hno
  · exact hspa
  · exact hsp
  · exact hstk.sub_right (sub_scr S (by omega_using [hol]))
  · exact hstk.sub_right (sub_scr S (by decide))
  · exact hlo
  · rw [← oW_eq]; exact hr

/-- A call of a `thash` on the lanes at `S + o`. -/
theorem t4call_ok {p : Params} {t4 : Prog isa} (hv : T4Ok p t4) (hd : sdepth t4 ≤ t4Stack) (name : String)
    {s : State} {S : Addr} {o st len : Nat}
    (hscr : (⟨S, 65536⟩ : Region) ∈ s.wr) (hfit : S.toNat + 65536 ≤ 2 ^ 64) (hS : S.toNat % 8 = 0)
    (hl : Lanes o st)
    (h0 : s.gpr .a0 = at' S o) (h1 : s.gpr .a1 = BitVec.ofNat 64 st) (h2 : s.gpr .a2 = BitVec.ofNat 64 len)
    (h3 : s.gpr .a3 = at' S (o + p.n + 32)) (h4 : s.gpr .a4 = at' S Layout.oW)
    (hlp : 0 < len) (hlm : len % 8 = 0) (hll : len ≤ st) (hno : p.n + 32 + p.n ≤ st)
    (hlo : (famOf p).LenOk p.n len)
    (hspa : s.sp.toNat % 16 = 0) (hsp : t4Stack ≤ s.sp.toNat) (hstk : (below s.sp t4Stack).Disjoint ⟨S, 65536⟩)
    (hr : (famOf p).Ready s.mem (at' S Layout.oW) (bytesAt s.mem (at' S o) p.n)) {Q : State → Prop}
    (k : ∀ s', s'.rd = s.rd → s'.wr = s.wr → s'.sp = s.sp → (∀ r ∈ preserved, s'.gpr r = s.gpr r) →
      (∀ j < 4, bytesAt s'.mem (at' S (o + j * st + p.n + 32)) p.n =
        (famOf p).th (bytesAt s.mem (at' S o) p.n) (bytesAt s.mem (at' S (o + j * st)) len) p.n) →
      Frame (t4ch p.n S o st s.sp) s.mem s'.mem → Q s') :
    WP isa (.call name t4) s Q := by
  obtain ⟨-, -, -, -, -, hst, -⟩ := hl.facts
  have hst' : (BitVec.ofNat 64 st).toNat = st := by rw [BitVec.toNat_ofNat]; omega_using [hst]
  have hlen' : (BitVec.ofNat 64 len).toNat = len := by rw [BitVec.toNat_ofNat]; omega_using [hst, hll]
  have hpre := t4pre (F := famOf p) (n := p.n) hfit hS hl h0 h1 h2 h3 h4 hlp hlm hll hno hlo hspa hsp hstk hr
  have hcov := t4cov (s := s) hscr hl
  refine WP.callAny (k := t4K p) hv hpre hcov.1 hcov.2 (fun s' hrd hwr hsp' _ hpr hpost =>
    k s' hrd hwr hsp' hpr ?_ ?_) (by unfold t4Stack at hd; omega_using [hd])
  · intro j hj
    obtain ⟨hout, _⟩ := hpost
    have e1 := hout j hj
    simp only [outAt, msg, key, ce_gpr _ _ (show Reg.a0 ∉ linkRegs by decide),
      ce_gpr _ _ (show Reg.a1 ∉ linkRegs by decide), ce_gpr _ _ (show Reg.a2 ∉ linkRegs by decide),
      ce_gpr _ _ (show Reg.a3 ∉ linkRegs by decide), h0, h1, h2, h3, hst', hlen', at_add,
      State.withRegions_mem, State.callEntry_mem] at e1
    rw [show o + j * st + p.n + 32 = o + p.n + 32 + j * st by omega_using [], e1]
  · obtain ⟨_, hfr⟩ := hpost
    simp only [State.withRegions_mem, State.callEntry_mem] at hfr
    refine hfr.sub fun r hr => ?_
    simp only [thash4Changes, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil,
      or_false, State.withRegions_sp, State.callEntry_sp] at hr
    rcases hr with ⟨j, hj, rfl⟩ | rfl | rfl
    · refine ⟨⟨at' S (o + j * st + p.n + 32), p.n⟩,
        List.mem_append_left _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩), ?_⟩
      simp only [outAt, ce_gpr _ _ (show Reg.a3 ∉ linkRegs by decide),
        ce_gpr _ _ (show Reg.a1 ∉ linkRegs by decide), h3, h1, hst', at_add]
      rw [show o + p.n + 32 + j * st = o + j * st + p.n + 32 by omega_using []]
      exact fun _ h => h
    · refine ⟨⟨at' S Layout.oW, workUsed⟩, by simp [t4ch], ?_⟩
      simp only [ce_gpr _ _ (show Reg.a4 ∉ linkRegs by decide), h4]; exact fun _ h => h
    · exact ⟨below s.sp t4Stack, by simp [t4ch], fun _ h => h⟩

/-! ## The layout, as numbers -/

theorem oFrame0_eq : Layout.oFrame 0 = 0 := rfl
theorem oDigits_eq : Layout.oDigits = 832 := rfl
theorem oSkSeed_eq : Layout.oSkSeed = 640 := rfl
theorem oSigTmp_eq : Layout.oSigTmp = 29984 := rfl
theorem nodeSlots_eq : Layout.nodeSlots = 520 := rfl
theorem strideA_eq : Layout.strideA = 128 := rfl
theorem strideB_eq : Layout.strideB = 2208 := rfl
theorem frameLen_eq : Layout.frameLen = 128 := rfl

/-! ## The entry state -/

variable (p : Params)

/-- The layout of `p`. -/
abbrev L : Layout := ⟨p.n, p.len⟩

/-- What the proof uses of the entry state `σ`: the arguments, and the
values of the working space. -/
structure Entry (σ : State) (S sig : Addr) (kp idx : Nat) (pkSeed a16 skSeed : List Byte) : Prop where
  a0 : σ.gpr .a0 = S
  a1 : σ.gpr .a1 = BitVec.ofNat 64 kp
  a2 : σ.gpr .a2 = BitVec.ofNat 64 idx
  a3 : σ.gpr .a3 = sig
  reg : Regions σ S [] ⟨sig, p.len * p.n⟩
  env : Env p σ.mem S pkSeed a16
  sk : SkAt p σ.mem S skSeed
  kp4 : kp % 4 = 0
  kpN : (kp + 4) * p.n ≤ 32 * Layout.nodeSlots
  idx32 : idx < 2 ^ 32
  dig : ∀ i < p.len, digitAt σ.mem S i < 16

/-- What `wotsLeaves4` may change: the contract's, and the signature. -/
abbrev wch (S sig : Addr) (kp : Nat) (sp : Addr) : List Region :=
  wotsChanges p S kp ++ [⟨sig, p.len * p.n⟩, below sp t4Stack]

/-- The callee-saved registers the code does not use. -/
abbrev KR : List Reg := [.s0, .s1, .s8, .s9, .s10, .s11]

/-- The callee-saved registers the code keeps fixed: `scratch`, `kp`,
`idx`, `sig`, and those it does not use. -/
abbrev BR : List Reg := [.s2, .s3, .s6, .s7, .s0, .s1, .s8, .s9, .s10, .s11]

/-- A register of `BR` is not one of `rs`, apart from `BR`. -/
theorem nBR {rs : List Reg} (h : ∀ r ∈ rs, r ∉ BR) {g : Reg} (hg : g ∈ BR) : g ∉ rs := fun h' => h g h' hg

theorem ne_of_mem {l : List Reg} {a b : Reg} (ha : a ∈ l) (hb : b ∉ l) : a ≠ b := fun e => hb (e ▸ ha)

variable {p} {σ : State} {S sig : Addr} {kp idx : Nat} {pkSeed a16 skSeed : List Byte}

/-- What holds at every point of the code, from the entry state `σ`. -/
structure Base (hE : Entry p σ S sig kp idx pkSeed a16 skSeed) (s : State) : Prop where
  rd : s.rd = σ.rd
  wr : s.wr = σ.wr
  sp : s.sp = σ.sp
  s2 : s.gpr .s2 = S
  s3 : s.gpr .s3 = BitVec.ofNat 64 kp
  s6 : s.gpr .s6 = BitVec.ofNat 64 idx
  s7 : s.gpr .s7 = sig
  keep : ∀ r ∈ KR, s.gpr r = σ.gpr r
  saved : ∀ i < 7, s.mem.readW (at' S (8 * i)) 64 = σ.gpr (Wots.saved.getD i .s2)
  frame : Frame (wch p S sig kp σ.sp) σ.mem s.mem

namespace Entry

variable (hE : Entry p σ S sig kp idx pkSeed a16 skSeed)
include hE

theorem scr_mem {s : State} (hw : s.wr = σ.wr) : (⟨S, 65536⟩ : Region) ∈ s.wr := by
  rw [hw]; exact regions_scr hE.reg

/-- A range of `scratch` is writable. -/
theorem inScr {s : State} (hw : s.wr = σ.wr) {o n : Nat} (h : o + n ≤ 65536) : InRegions s.wr (at' S o) n :=
  in_scr (hE.scr_mem hw) h

theorem inScr' {s : State} (hw : s.wr = σ.wr) {o n : Nat} (h : o + n ≤ 65536) :
    InRegions (s.rd ++ s.wr) (at' S o) n := InRegions.rdwr (hE.inScr hw h)

/-- A range of the signature is writable. -/
theorem inSig {s : State} (hw : s.wr = σ.wr) {o n : Nat} (h : o + n ≤ p.len * p.n) (hn : 0 < n) :
    InRegions s.wr (sig + BitVec.ofNat 64 o) n :=
  ⟨⟨sig, p.len * p.n⟩, by rw [hw]; exact regions_out hE.reg, Offset.contains_base sig h (by
    have hf := hE.reg.out_fit; simp only at hf; omega_using [hf, h, hn])⟩

theorem scr_fit : S.toNat + 65536 ≤ 2 ^ 64 := by have := hE.reg.scr_fit; simpa [scratchLen] using this

theorem scr_al : S.toNat % 8 = 0 := hE.reg.scr_al

/-- The stack the permutation uses is apart from `scratch`. -/
theorem stk : (below σ.sp t4Stack).Disjoint ⟨S, 65536⟩ := hE.reg.stk_scr

/-- A range of the signature and one of `scratch` below `oSigTmp`. -/
theorem dsig {o l a m : Nat} (hl : o + l ≤ p.len * p.n) (ha : a + m ≤ Layout.oSigTmp) :
    Region.Disjoint ⟨sig + BitVec.ofNat 64 o, l⟩ ⟨at' S a, m⟩ :=
  (hE.reg.out_scr.sub_left (Offset.sub_base sig hl)).sub_right (Offset.sub_base S ha)

end Entry

/-! ## The prologue -/

theorem frame_cat {rs rs' : List Region} {m₁ m₂ m₃ : Mem} (h₁ : Frame rs m₁ m₂) (h₂ : Frame rs' m₂ m₃) :
    Frame (rs ++ rs') m₁ m₃ :=
  (h₁.mono fun _ hr => List.mem_append_left _ hr).trans (h₂.mono fun _ hr => List.mem_append_right _ hr)

theorem tailA_mem (k : Nat) (hk : k < 4) (S sig : Addr) (kp : Nat) (sp : Addr) :
    (⟨at' S (Layout.laneA k + p.n + 16), Layout.strideA - p.n - 16⟩ : Region) ∈ wch p S sig kp sp := by
  simp only [wch, wotsChanges, laneTails, List.mem_append, List.mem_flatMap, List.mem_range]
  exact Or.inl (Or.inl (Or.inr ⟨k, hk, List.mem_cons_self ..⟩))

theorem tailB_mem (k : Nat) (hk : k < 4) (S sig : Addr) (kp : Nat) (sp : Addr) :
    (⟨at' S (Layout.laneB k + p.n + 16), Layout.strideB - p.n - 16⟩ : Region) ∈ wch p S sig kp sp := by
  simp only [wch, wotsChanges, laneTails, List.mem_append, List.mem_flatMap, List.mem_range]
  exact Or.inl (Or.inl (Or.inr ⟨k, hk, List.mem_cons_of_mem _ (List.mem_singleton_self _)⟩))

theorem work_mem (S sig : Addr) (kp : Nat) (sp : Addr) :
    (⟨at' S Layout.oW, workUsed⟩ : Region) ∈ wch p S sig kp sp := by
  simp [wch, wotsChanges]

theorem frame0_mem (S sig : Addr) (kp : Nat) (sp : Addr) :
    (⟨at' S (Layout.oFrame 0), Layout.frameLen⟩ : Region) ∈ wch p S sig kp sp := by
  simp [wch, wotsChanges]

theorem sig_mem (S sig : Addr) (kp : Nat) (sp : Addr) : (⟨sig, p.len * p.n⟩ : Region) ∈ wch p S sig kp sp := by
  simp [wch]

theorem stk_mem (S sig : Addr) (kp : Nat) (sp : Addr) : below sp t4Stack ∈ wch p S sig kp sp := by
  simp [wch]

theorem nodes_mem (S sig : Addr) (kp : Nat) (sp : Addr) :
    (⟨at' S (Layout.oN + kp * p.n), 4 * p.n⟩ : Region) ∈ wch p S sig kp sp := by
  simp [wch, wotsChanges]

/-- A range of `scratch` within a lane tail. -/
theorem sub_tailA {S : Addr} {k a l : Nat} (h₁ : p.n + 16 ≤ a) (h₂ : a + l ≤ Layout.strideA) :
    Region.Sub ⟨at' S (Layout.laneA k + a), l⟩ ⟨at' S (Layout.laneA k + p.n + 16), Layout.strideA - p.n - 16⟩ :=
  Offset.sub S (by omega_using [h₁]) (by omega_using [h₁, h₂])

theorem sub_tailB {S : Addr} {k a l : Nat} (h₁ : p.n + 16 ≤ a) (h₂ : a + l ≤ Layout.strideB) :
    Region.Sub ⟨at' S (Layout.laneB k + a), l⟩ ⟨at' S (Layout.laneB k + p.n + 16), Layout.strideB - p.n - 16⟩ :=
  Offset.sub S (by omega_using [h₁]) (by omega_using [h₁, h₂])

theorem keep_BR {r : Reg} (h : r ∈ KR) : r ∈ BR := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- `Base` through a change of memory in ranges of `wch` away from the saved
registers, and of registers not in `BR`. -/
theorem Base.step {hE : Entry p σ S sig kp idx pkSeed a16 skSeed} {t t' : State} (hb : Base hE t)
    (hrd : t'.rd = t.rd) (hwr : t'.wr = t.wr) (hsp : t'.sp = t.sp) (hg : ∀ r ∈ BR, t'.gpr r = t.gpr r)
    {rs : List Region} (hf : Frame rs t.mem t'.mem) (hs : ∀ r ∈ rs, ∃ R ∈ wch p S sig kp σ.sp, Region.Sub r R)
    (hsv : ∀ i < 7, t'.mem.readW (at' S (8 * i)) 64 = t.mem.readW (at' S (8 * i)) 64) : Base hE t' :=
  ⟨by rw [hrd, hb.rd], by rw [hwr, hb.wr], by rw [hsp, hb.sp], by rw [hg _ (by simp), hb.s2],
    by rw [hg _ (by simp), hb.s3], by rw [hg _ (by simp), hb.s6], by rw [hg _ (by simp), hb.s7],
    fun r hr => by rw [hg r (keep_BR hr), hb.keep r hr],
    fun i hi => by rw [hsv i hi, hb.saved i hi], hb.frame.trans (hf.sub hs)⟩

/-- `Base` through a change of registers only. -/
theorem Base.regs {hE : Entry p σ S sig kp idx pkSeed a16 skSeed} {t t' : State} (hb : Base hE t)
    (hm : t'.mem = t.mem) (hrd : t'.rd = t.rd) (hwr : t'.wr = t.wr) (hsp : t'.sp = t.sp)
    (hg : ∀ r ∈ BR, t'.gpr r = t.gpr r) : Base hE t' :=
  hb.step hrd hwr hsp hg (rs := []) (by rw [hm]; exact Frame.refl _ _) (fun _ h => absurd h List.not_mem_nil)
    fun i _ => by rw [hm]

/-- `Base` through `Only rs` with `rs` apart from `BR`. -/
theorem Base.only {hE : Entry p σ S sig kp idx pkSeed a16 skSeed} {t t' : State} (hb : Base hE t)
    {rs : List Reg} (h : Only rs t t') (hrs : ∀ r ∈ rs, r ∉ BR) : Base hE t' :=
  hb.regs h.mem h.rd h.wr h.sp fun r hr => h.gpr r fun h' => hrs r h' hr

/-- A write of `l` bytes from `a ≥ 56` keeps the saved registers. -/
theorem saved_keep {m m' : Mem} {S : Addr} {a l : Nat} (hf : Frame [⟨at' S a, l⟩] m m') (ha : 56 ≤ a)
    (ha' : a + l ≤ 65536) (i : Nat) (hi : i < 7) :
    m'.readW (at' S (8 * i)) 64 = m.readW (at' S (8 * i)) 64 :=
  readW_frame hf fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr
    exact disj_scr S (by omega_using [hi, ha]) (by omega_using [hi]) ha'

/-- A 4-byte range of a lane tail of `A` or `B`. -/
def InTail (p : Params) (a : Nat) : Prop :=
  ∃ k < 4, (Layout.laneA k + p.n + 16 ≤ a ∧ a + 4 ≤ Layout.laneA k + Layout.strideA) ∨
    (Layout.laneB k + p.n + 16 ≤ a ∧ a + 4 ≤ Layout.laneB k + Layout.strideB)

theorem InTail.sub {a : Nat} (h : InTail p a) (S sig : Addr) (kp : Nat) (sp : Addr) :
    ∃ R ∈ wch p S sig kp sp, Region.Sub ⟨at' S a, 4⟩ R := by
  obtain ⟨k, hk, hA | hB⟩ := h
  · exact ⟨_, tailA_mem k hk S sig kp sp, Offset.sub S (by omega_using [hA]) (by omega_using [hA])⟩
  · exact ⟨_, tailB_mem k hk S sig kp sp, Offset.sub S (by omega_using [hB]) (by omega_using [hB])⟩

theorem InTail.lo {a : Nat} (h : InTail p a) : 1024 ≤ a := by
  obtain ⟨k, hk, hA | hB⟩ := h
  · rw [laneA_eq] at hA; omega_using [hA]
  · rw [laneB_eq] at hB; omega_using [hB]

theorem InTail.hi {a : Nat} (h : InTail p a) : a + 4 ≤ 12320 := by
  obtain ⟨k, hk, hA | hB⟩ := h
  · rw [laneA_eq, strideA_eq] at hA; omega_using [hA, hk]
  · rw [laneB_eq, strideB_eq] at hB; omega_using [hB, hk]

variable {is : List Instr} {Q : State → Prop}

/-- `setFieldR` in a lane tail, with `Base`. -/
theorem setFieldR_base (hE : Entry p σ S sig kp idx pkSeed a16 skSeed) {t : State} (hb : Base hE t)
    {b r : Reg} (hb0 : b ≠ .t0) (hr0 : r ≠ .t0) {d a : Nat} (hd : d + 4 ≤ 2048)
    (hc : t.gpr b + BitVec.ofNat 64 d = at' S a) (ha : InTail p a)
    (k : ∀ t', Base hE t' → Keep [.t0] t t' →
      bytesAt t'.mem (at' S a) 4 = toByte (t.gpr r).toNat 4 → Frame [⟨at' S a, 4⟩] t.mem t'.mem →
      WP isa (.block is) t' Q) :
    WP isa (.block (setFieldR b d r ++ is)) t Q := by
  have hhi := ha.hi
  refine setFieldR_ok hb0 hr0 hd (by rw [hc]; exact hE.inScr hb.wr (by omega_using [hhi])) fun t' f => ?_
  rw [hc] at f
  obtain ⟨R, hR, hs⟩ := ha.sub S sig kp σ.sp
  have hf : Frame [⟨at' S a, 4⟩] t.mem t'.mem := f.frame
  exact k t' (hb.step f.keep.rd f.keep.wr f.keep.sp (fun g hg => f.keep.gpr g (nBR (by decide) hg))
    hf (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact ⟨R, hR, hs⟩)
    (saved_keep hf (by omega_using [ha.lo]) (by omega_using [hhi]))) f.keep f.bytes hf

/-- `setField` in a lane tail, with `Base`. -/
theorem setField_base (hE : Entry p σ S sig kp idx pkSeed a16 skSeed) {t : State} (hb : Base hE t)
    {b : Reg} (hb0 : b ≠ .t0) {d a v : Nat} (hd : d < 2048)
    (hc : t.gpr b + BitVec.ofNat 64 d = at' S a) (ha : InTail p a) (ha4 : a % 4 = 0)
    (k : ∀ t', Base hE t' → Keep [.t0] t t' →
      bytesAt t'.mem (at' S a) 4 = toByte v 4 → Frame [⟨at' S a, 4⟩] t.mem t'.mem →
      WP isa (.block is) t' Q) :
    WP isa (.block (setField b d v ++ is)) t Q := by
  have hhi := ha.hi
  refine setField_ok hb0 hd (by rw [hc]; exact al4_at hE.scr_al (by have := hE.scr_fit; omega_using [this, hhi]) ha4)
    (by rw [hc]; exact hE.inScr hb.wr (by omega_using [hhi])) fun t' f => ?_
  rw [hc] at f
  obtain ⟨R, hR, hs⟩ := ha.sub S sig kp σ.sp
  have hf : Frame [⟨at' S a, 4⟩] t.mem t'.mem := f.frame
  exact k t' (hb.step f.keep.rd f.keep.wr f.keep.sp (fun g hg => f.keep.gpr g (nBR (by decide) hg))
    hf (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact ⟨R, hR, hs⟩)
    (saved_keep hf (by omega_using [ha.lo]) (by omega_using [hhi]))) f.keep f.bytes hf

/-- Four bytes of `scratch` that writes of four bytes elsewhere leave. -/
theorem keep4 {m m' : Mem} {S : Addr} {as : List Nat} (hf : Frame (as.map fun a => ⟨at' S a, 4⟩) m m') {b : Nat}
    (h : ∀ a ∈ as, (a + 4 ≤ b ∨ b + 4 ≤ a) ∧ a + 4 ≤ 65536) (hb : b + 4 ≤ 65536) :
    bytesAt m' (at' S b) 4 = bytesAt m (at' S b) 4 :=
  bytesAt_frame hf (fun r hr => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
    exact disj_scr S (Or.symm (h a ha).1) hb (h a ha).2) (by decide)

theorem Entry.kp_lt (hE : Entry p σ S sig kp idx pkSeed a16 skSeed) (hz : Sz p) : kp + 4 ≤ 1040 := by
  have h2 : (kp + 4) * 16 ≤ (kp + 4) * p.n := Nat.mul_le_mul_left _ hz.n16
  have h3 := hE.kpN
  rw [nodeSlots_eq] at h3
  omega_using [h2, h3]

/-! ## The setup -/

/-- Field `off` (16, 20, 24 or 28 bytes after `PK.seed`) of the address of
lane `k` of `A`, and of `B`. -/
abbrev fA (p : Params) (m : Mem) (S : Addr) (k off : Nat) : List Byte :=
  bytesAt m (at' S (Layout.laneA k + p.n + off)) 4
abbrev fB (p : Params) (m : Mem) (S : Addr) (k off : Nat) : List Byte :=
  bytesAt m (at' S (Layout.laneB k + p.n + off)) 4

/-- Lane `k`'s fields after the setup. -/
structure LaneSet (p : Params) (m : Mem) (S : Addr) (kp k : Nat) : Prop where
  a20 : fA p m S k 20 = toByte (kp + k) 4
  b16 : fB p m S k 16 = toByte 1 4
  b20 : fB p m S k 20 = toByte (kp + k) 4
  b24 : fB p m S k 24 = toByte 0 4
  b28 : fB p m S k 28 = toByte 0 4

/-- The fields of lane `k` that the setup writes. -/
def setupOffs (p : Params) (k : Nat) : List Nat :=
  [Layout.laneA k + p.n + 20, Layout.laneB k + p.n + 20, Layout.laneB k + p.n + 16, Layout.laneB k + p.n + 24,
    Layout.laneB k + p.n + 28]

theorem setupOffs_tail (hz : Sz p) {k : Nat} (hk : k < 4) : ∀ a ∈ setupOffs p k, InTail p a ∧ a % 4 = 0 := by
  have := hz.n32
  have h8 := hz.n8
  intro a ha
  simp only [setupOffs, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl
  · exact ⟨⟨k, hk, Or.inl (by rw [strideA_eq]; omega_using [this])⟩, by rw [laneA_eq]; omega_using [h8]⟩
  all_goals exact ⟨⟨k, hk, Or.inr (by rw [strideB_eq]; omega_using [this])⟩, by rw [laneB_eq]; omega_using [h8]⟩

theorem setupOffs_far (hz : Sz p) {k k' : Nat} (hk : k < 4) (hk' : k' < k) :
    ∀ a ∈ setupOffs p k, ∀ off, 16 ≤ off → off ≤ 28 →
      ((a + 4 ≤ Layout.laneA k' + p.n + off ∨ Layout.laneA k' + p.n + off + 4 ≤ a) ∧ a + 4 ≤ 65536) ∧
      ((a + 4 ≤ Layout.laneB k' + p.n + off ∨ Layout.laneB k' + p.n + off + 4 ≤ a) ∧ a + 4 ≤ 65536) := by
  have := hz.n32
  intro a ha off h₁ h₂
  simp only [setupOffs, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl <;> simp only [laneA_eq, laneB_eq] <;>
    omega_using [this, hk, hk', h₁, h₂]

theorem LaneSet.keep {m m' : Mem} {k k' : Nat} (hz : Sz p) (hk : k < 4) (hk' : k' < k)
    (hl : LaneSet p m S kp k') (hf : Frame ((setupOffs p k).map fun a => ⟨at' S a, 4⟩) m m') :
    LaneSet p m' S kp k' := by
  have := hz.n32
  have hA : ∀ off, 16 ≤ off → off ≤ 28 → fA p m' S k' off = fA p m S k' off := fun off h₁ h₂ =>
    keep4 hf (fun a ha => (setupOffs_far hz hk hk' a ha off h₁ h₂).1)
      (by rw [laneA_eq]; omega_using [this, hk, hk', h₂])
  have hB : ∀ off, 16 ≤ off → off ≤ 28 → fB p m' S k' off = fB p m S k' off := fun off h₁ h₂ =>
    keep4 hf (fun a ha => (setupOffs_far hz hk hk' a ha off h₁ h₂).2)
      (by rw [laneB_eq]; omega_using [this, hk, hk', h₂])
  exact ⟨by rw [hA 20 (by decide) (by decide), hl.a20], by rw [hB 16 (by decide) (by decide), hl.b16],
    by rw [hB 20 (by decide) (by decide), hl.b20], by rw [hB 24 (by decide) (by decide), hl.b24],
    by rw [hB 28 (by decide) (by decide), hl.b28]⟩

/-- Ranges of lanes apart. -/
local macro "lane_far" : tactic => `(tactic| (simp only [List.mem_cons, List.not_mem_nil, or_false,
  forall_eq_or_imp, forall_eq, laneA_eq, laneB_eq]; omega))

local macro "lane_bnd" : tactic => `(tactic| (simp only [laneA_eq, laneB_eq]; omega))

theorem setupLane_ok (hE : Entry p σ S sig kp idx pkSeed a16 skSeed) (hz : Sz p) {k : Nat} (hk : k < 4)
    {t : State} (hb : Base hE t) (hl : ∀ k' < k, LaneSet p t.mem S kp k') :
    WP isa (.block (([.addi .t1 .s3 k] : List Instr) ++
      setFieldR .s2 (Layout.laneA k + (L p).adrsOff + 20) .t1 ++
      lea .t2 .s2 (Layout.laneB k + (L p).adrsOff) ++ setFieldR .t2 20 .t1 ++
      setField .t2 16 1 ++ setField .t2 24 0 ++ setField .t2 28 0)) t
      (fun t' => (Base hE t' ∧ ∀ k' < k + 1, LaneSet p t'.mem S kp k') ∧
        Frame ((setupOffs p k).map fun a => (⟨at' S a, 4⟩ : Region)) t.mem t'.mem) := by
  have hn := hz.n32
  have hkp := hE.kp_lt hz
  have ht := setupOffs_tail hz hk
  simp only [List.append_assoc, List.cons_append, List.nil_append, Layout.adrsOff]
  refine wp_addi (by omega_using [hk]) fun t₂ u₂ => ?_
  have hr1 : t₂.gpr .t1 = BitVec.ofNat 64 (kp + k) := by
    rw [u₂.gpr, hb.s3, ← BitVec.ofNat_add]
  have hb₂ : Base hE t₂ := hb.only (upd_only u₂) (by decide)
  have hv : (t₂.gpr .t1).toNat = kp + k := by
    rw [hr1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [hkp, hk])]
  rw [← List.append_nil (setField .t2 28 0)]
  refine setFieldR_base hE hb₂ (by decide) (by decide) (by rw [laneA_eq]; omega_using [hk, hn])
    (by rw [hb₂.s2]) (ht _ (by simp [setupOffs])).1 fun t₃ b₃ g₃ y₃ f₃ => ?_
  have hr3 : t₃.gpr .t1 = t₂.gpr .t1 := g₃.gpr _ (by decide)
  refine lea_ok (Or.inr (by decide)) (by rw [laneB_eq]; omega_using [hk, hn]) fun t₄ o₄ e₄ => ?_
  have hb₄ : Base hE t₄ := b₃.only o₄ (by decide)
  have hr4 : t₄.gpr .t1 = t₂.gpr .t1 := by rw [o₄.get _ (by decide), hr3]
  have hc : ∀ d, t₄.gpr .t2 + BitVec.ofNat 64 d = at' S (Layout.laneB k + p.n + d) := fun d => by
    rw [e₄, b₃.s2, at_add]
  refine setFieldR_base hE hb₄ (by decide) (by decide) (by decide) (hc 20) (ht _ (by simp [setupOffs])).1
    fun t₅ b₅ g₅ y₅ f₅ => ?_
  have hc5 : ∀ d, t₅.gpr .t2 + BitVec.ofNat 64 d = at' S (Layout.laneB k + p.n + d) := fun d => by
    rw [g₅.gpr _ (by decide), hc]
  refine setField_base hE b₅ (by decide) (by decide) (hc5 16) (ht _ (by simp [setupOffs])).1
    (ht _ (by simp [setupOffs])).2 fun t₆ b₆ g₆ y₆ f₆ => ?_
  have hc6 : ∀ d, t₆.gpr .t2 + BitVec.ofNat 64 d = at' S (Layout.laneB k + p.n + d) := fun d => by
    rw [g₆.gpr _ (by decide), hc5]
  refine setField_base hE b₆ (by decide) (by decide) (hc6 24) (ht _ (by simp [setupOffs])).1
    (ht _ (by simp [setupOffs])).2 fun t₇ b₇ g₇ y₇ f₇ => ?_
  have hc7 : ∀ d, t₇.gpr .t2 + BitVec.ofNat 64 d = at' S (Layout.laneB k + p.n + d) := fun d => by
    rw [g₇.gpr _ (by decide), hc6]
  refine setField_base hE b₇ (by decide) (by decide) (hc7 28) (ht _ (by simp [setupOffs])).1
    (ht _ (by simp [setupOffs])).2 fun t₈ b₈ _ y₈ f₈ => ?_
  rw [hr4, hv] at y₅
  rw [hv] at y₃
  have f₅' : Frame [⟨at' S (Layout.laneB k + p.n + 20), 4⟩] t₃.mem t₅.mem := by rw [← o₄.mem]; exact f₅
  have hf : Frame ((setupOffs p k).map fun a => (⟨at' S a, 4⟩ : Region)) t.mem t₈.mem := by
    have := frame_cat (frame_cat (frame_cat (frame_cat f₃ f₅') f₆) f₇) f₈
    rw [u₂.mem] at this; exact this
  refine WP.block_nil ⟨⟨b₈, ?_⟩, hf⟩
  intro k' hk'
  rcases Nat.lt_succ_iff_lt_or_eq.mp hk' with hlt' | rfl
  · exact (hl k' hlt').keep hz hk hlt' hf
  · have far : ∀ (as : List Nat) {m m' : Mem}, Frame (as.map fun a => (⟨at' S a, 4⟩ : Region)) m m' →
        ∀ b, (∀ a ∈ as, (a + 4 ≤ b ∨ b + 4 ≤ a) ∧ a + 4 ≤ 65536) → b + 4 ≤ 65536 →
        bytesAt m' (at' S b) 4 = bytesAt m (at' S b) 4 := fun _ _ _ hf' _ h hb' => keep4 hf' h hb'
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [fA, far [Layout.laneB k' + p.n + 20, Layout.laneB k' + p.n + 16, Layout.laneB k' + p.n + 24,
        Layout.laneB k' + p.n + 28] (frame_cat (frame_cat (frame_cat f₅' f₆) f₇) f₈) _
        (by lane_far) (by lane_bnd), y₃]
    · rw [fB, far [Layout.laneB k' + p.n + 24, Layout.laneB k' + p.n + 28] (frame_cat f₇ f₈) _ (by lane_far)
        (by lane_bnd), y₆]
    · rw [fB, far [Layout.laneB k' + p.n + 16, Layout.laneB k' + p.n + 24, Layout.laneB k' + p.n + 28]
        (frame_cat (frame_cat f₆ f₇) f₈) _ (by lane_far) (by lane_bnd), y₅]
    · rw [fB, far [Layout.laneB k' + p.n + 28] f₈ _ (by lane_far) (by lane_bnd), y₇]
    · rw [fB, y₈]

/-- What holds after the setup. -/
structure SetupPost (hE : Entry p σ S sig kp idx pkSeed a16 skSeed) (t : State) : Prop where
  base : Base hE t
  s4 : t.gpr .s4 = 0
  lanes : ∀ k < 4, LaneSet p t.mem S kp k
  scr : Frame [⟨S, Layout.oSigTmp⟩] σ.mem t.mem

theorem add0 (x : BitVec 64) : x + BitVec.ofNat 64 0 = x := by simp

theorem setup_ok (hE : Entry p σ S sig kp idx pkSeed a16 skSeed) (hz : Sz p) :
    WP isa (.block (Wots.pro ++ Wots.setup (L p))) σ (SetupPost hE) := by
  rw [Wots.pro, saveRegs, List.append_assoc, show Layout.oSave 0 0 = 0 from rfl]
  have hfit := hE.scr_fit
  refine saveRegsAt_ok (by decide) (by rw [hE.a0]; exact al_at hE.scr_al (by omega_using [hfit]) (by decide)) (by rw [hE.a0]; exact hE.inScr rfl (by decide)) fun t ht hsv hf => ?_
  simp only [Thash4.mov, List.cons_append, List.nil_append]
  refine wp_mv fun t₁ u₁ => wp_mv fun t₂ u₂ => wp_mv fun t₃ u₃ => wp_mv fun t₄ u₄ => ?_
  have hm : t₄.mem = t.mem := by rw [u₄.mem, u₃.mem, u₂.mem, u₁.mem]
  have hb : Base hE t₄ := by
    refine ⟨by rw [u₄.rd, u₃.rd, u₂.rd, u₁.rd, ht.rd], by rw [u₄.wr, u₃.wr, u₂.wr, u₁.wr, ht.wr],
      by rw [u₄.sp, u₃.sp, u₂.sp, u₁.sp, ht.sp],
      by rw [u₄.other _ (by decide), u₃.other _ (by decide), u₂.other _ (by decide), u₁.gpr,
        ht.gpr _ (by decide), hE.a0],
      by rw [u₄.other _ (by decide), u₃.other _ (by decide), u₂.gpr, u₁.other _ (by decide), ht.gpr _ (by decide), hE.a1],
      by rw [u₄.other _ (by decide), u₃.gpr, u₂.other _ (by decide), u₁.other _ (by decide),
        ht.gpr _ (by decide), hE.a2],
      by rw [u₄.gpr, u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide),
        ht.gpr _ (by decide), hE.a3],
      fun r hr => ?_, fun i hi => ?_, ?_⟩
    · rw [u₄.other _ (ne_of_mem hr (by decide)), u₃.other _ (ne_of_mem hr (by decide)),
        u₂.other _ (ne_of_mem hr (by decide)), u₁.other _ (ne_of_mem hr (by decide)), ht.gpr _ (by simp)]
    · rw [hm, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < Wots.saved.length from hi), Option.getD_some]
      have := hsv i (show i < Wots.saved.length from hi)
      rw [hE.a0, Nat.zero_add] at this
      exact this
    · rw [hm]
      refine hf.sub fun r hr => ?_
      simp only [List.mem_singleton] at hr; subst hr
      refine ⟨_, frame0_mem S sig kp _, ?_⟩
      rw [hE.a0]; exact Offset.sub S (by decide) (by decide)
  rw [Wots.setup]
  have hn := hz.n32
  have hsub : ∀ {a l : Nat}, a + l ≤ Layout.oSigTmp → Region.Sub ⟨at' S a, l⟩ ⟨S, Layout.oSigTmp⟩ :=
    fun h => Offset.sub_base S h
  refine WP.block_append (WP.mono (wp_range_flatMap 4
    (P := fun j t => (Base hE t ∧ ∀ k' < j, LaneSet p t.mem S kp k') ∧ Frame [⟨S, Layout.oSigTmp⟩] σ.mem t.mem)
    ⟨⟨hb, fun _ h => absurd h (by omega_using [])⟩, by
      rw [hm]
      exact hf.sub fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact ⟨_, List.mem_singleton_self _, by rw [hE.a0]; exact hsub (by decide)⟩⟩
    fun j hj t ht => WP.mono (setupLane_ok hE hz hj ht.1.1 ht.1.2) fun t' h => ⟨h.1, ht.2.trans (h.2.sub fun r hr => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
      refine ⟨_, List.mem_singleton_self _, hsub ?_⟩
      simp only [setupOffs, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl <;> simp only [laneA_eq, laneB_eq, oSigTmp_eq] <;>
        omega_using [hj, hn])⟩) fun t ht => ?_)
  refine wp_li (imm := 0) (by decide) fun t' u => WP.block_nil
    ⟨ht.1.1.only (upd_only u) (by decide), by rw [u.gpr]; rfl, by rw [u.mem]; exact ht.1.2, by rw [u.mem]; exact ht.2⟩

/-! ## What `wotsLeaves4` never changes -/

/-- A range of `scratch` outside what `wch` allows to change: frames 1 to 3,
the keys, the digest, the digits, the lanes' `PK.seed` and `a16`, what
`thash` keeps of its work. -/
def Out (p : Params) (a l : Nat) : Prop :=
  (128 ≤ a ∧ a + l ≤ 1024) ∨ (1024 ≤ a ∧ a + l ≤ 1536 ∧ (a - 1024) % 128 + l ≤ p.n + 16) ∨
    (1536 ≤ a ∧ a + l ≤ 2048) ∨ (3440 ≤ a ∧ a + l ≤ 3488) ∨
    (3488 ≤ a ∧ a + l ≤ 12320 ∧ (a - 3488) % 2208 + l ≤ p.n + 16)

theorem Out.disj (hE : Entry p σ S sig kp idx pkSeed a16 skSeed) (hz : Sz p) {a l : Nat} (h : Out p a l) :
    ∀ R ∈ wch p S sig kp σ.sp, Region.Disjoint ⟨at' S a, l⟩ R := by
  have hn := hz.n32
  have ha : a + l ≤ 12320 := by unfold Out at h; omega_using [h]
  intro R hR
  simp only [wch, wotsChanges, laneTails, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_range,
    List.not_mem_nil, or_false] at hR
  rcases hR with (((rfl | rfl) | ⟨k, hk, rfl | rfl⟩) | rfl) | rfl | rfl
  · exact disj_scr S (by simp only [workUsed, oW_eq]; unfold Out at h; omega_using [h]) (by omega_using [ha])
      (by decide)
  · exact disj_scr S (by rw [oFrame0_eq, frameLen_eq]; unfold Out at h; omega_using [h]) (by omega_using [ha])
      (by decide)
  · exact disj_scr S (by unfold Out at h; rw [laneA_eq, strideA_eq]; omega_using [h, hk, hn]) (by omega_using [ha])
      (by rw [laneA_eq, strideA_eq]; omega_using [hk, hn])
  · exact disj_scr S (by unfold Out at h; rw [laneB_eq, strideB_eq]; omega_using [h, hk, hn]) (by omega_using [ha])
      (by rw [laneB_eq, strideB_eq]; omega_using [hk, hn])
  · have hkp : kp * p.n + 4 * p.n ≤ 16640 := by have := hE.kpN; rw [nodeSlots_eq, Nat.add_mul] at this; exact this
    exact disj_scr S (by rw [oN_eq]; omega_using [ha, hkp]) (by omega_using [ha]) (by rw [oN_eq]; omega_using [hkp])
  · exact (hE.reg.out_scr.sub_right (Offset.sub_base S (by rw [oSigTmp_eq]; omega_using [ha]))).symm
  · exact (hE.stk.sub_right (sub_scr S (by omega_using [ha]))).symm

theorem Base.bytes {hE : Entry p σ S sig kp idx pkSeed a16 skSeed} (hz : Sz p) {t : State} (hb : Base hE t)
    {a l : Nat} (h : Out p a l) : bytesAt t.mem (at' S a) l = bytesAt σ.mem (at' S a) l :=
  bytesAt_frame hb.frame (h.disj hE hz) (by unfold Out at h; omega_using [h])

theorem Base.env {hE : Entry p σ S sig kp idx pkSeed a16 skSeed} (hz : Sz p) {t : State} (hb : Base hE t) :
    Env p t.mem S pkSeed a16 := by
  have hn := hz.n32
  refine env_frame hn hE.env hb.frame fun {o l} he => Out.disj hE hz ?_
  rcases he with ⟨k, hk, rfl, rfl⟩ | ⟨k, hk, rfl, rfl⟩ | ⟨rfl, rfl⟩
  · unfold Out; rw [laneA_eq]; right; left; omega_using [hk, hn]
  · unfold Out; rw [laneB_eq]; right; right; right; right; omega_using [hk, hn]
  · unfold Out; rw [oW_eq, oMid_eq]; right; right; right; left; decide

theorem Base.sk {hE : Entry p σ S sig kp idx pkSeed a16 skSeed} (hz : Sz p) {t : State} (hb : Base hE t) :
    SkAt p t.mem S skSeed := by
  have hn := hz.n32
  unfold SkAt; rw [hb.bytes hz (by unfold Out; rw [oSkSeed_eq]; left; omega_using [hn])]; exact hE.sk

theorem Base.digit {hE : Entry p σ S sig kp idx pkSeed a16 skSeed} (hz : Sz p) {t : State} (hb : Base hE t)
    {i : Nat} (hi : i < p.len) : t.mem (at' S (Layout.oDigits + i)) = σ.mem (at' S (Layout.oDigits + i)) := by
  have hn := hz.n32; have hl := hz.len
  have := hb.frame.bytes (R := ⟨at' S (Layout.oDigits + i), 1⟩)
    (Out.disj hE hz (by unfold Out; rw [oDigits_eq]; left; omega_using [hi, hn, hl])) (by show 1 ≤ 2 ^ 64; decide)
    (i := 0) (by show 0 < 1; decide)
  simpa using this

/-! ## The calls of `thash` -/

/-- The saved registers, in frame 0. -/
abbrev saveR (S : Addr) : Region := ⟨at' S 0, 56⟩

/-- `Base` through a change of memory in ranges of `wch` away from the saved registers. -/
theorem Base.ofFrame {hE : Entry p σ S sig kp idx pkSeed a16 skSeed} {t t' : State} (hb : Base hE t)
    (hrd : t'.rd = t.rd) (hwr : t'.wr = t.wr) (hsp : t'.sp = t.sp) (hg : ∀ r ∈ BR, t'.gpr r = t.gpr r)
    {rs : List Region} (hf : Frame rs t.mem t'.mem) (hs : ∀ r ∈ rs, ∃ R ∈ wch p S sig kp σ.sp, Region.Sub r R)
    (hsv : ∀ r ∈ rs, Region.Disjoint (saveR S) r) : Base hE t' :=
  hb.step hrd hwr hsp hg hf hs fun i hi =>
    readW_frame hf fun r hr => (hsv r hr).sub_left (Offset.sub S (by omega_using []) (by omega_using [hi]))

theorem Lanes.out_sub {o st : Nat} (h : Lanes o st) (hz : Sz p) {j : Nat} (hj : j < 4) (S sig : Addr) (kp : Nat)
    (sp : Addr) : ∃ R ∈ wch p S sig kp sp, Region.Sub ⟨at' S (o + j * st + p.n + 32), p.n⟩ R := by
  have hn := hz.n32
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨_, tailA_mem j hj S sig kp sp, Offset.sub S (by rw [laneA_eq]; omega_using [])
      (by rw [laneA_eq, strideA_eq]; omega_using [hn])⟩
  · exact ⟨_, tailB_mem j hj S sig kp sp, Offset.sub S (by rw [laneB_eq]; omega_using [])
      (by rw [laneB_eq, strideB_eq]; omega_using [hn])⟩

/-- What a call of `thash` changes is in `wch`, away from the saved registers. -/
theorem t4Changes_ok (hz : Sz p) {o st : Nat} (hl : Lanes o st) (S sig : Addr) (kp : Nat) {sp : Addr}
    (hstk : (below sp t4Stack).Disjoint ⟨S, 65536⟩) :
    ∀ r ∈ t4ch p.n S o st sp, (∃ R ∈ wch p S sig kp sp, Region.Sub r R) ∧ Region.Disjoint (saveR S) r := by
  have hn := hz.n32
  intro r hr
  simp only [t4ch, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with ⟨j, hj, rfl⟩ | rfl | rfl
  · refine ⟨hl.out_sub hz hj S sig kp sp, disj_scr S ?_ (by decide) ?_⟩ <;>
      rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega_using [hj, hn]
  · exact ⟨⟨_, work_mem S sig kp sp, fun _ h => h⟩, disj_scr S (by rw [oW_eq]; decide) (by decide) (by decide)⟩
  · exact ⟨⟨_, stk_mem S sig kp sp, fun _ h => h⟩, (hstk.sub_right (sub_scr S (by decide))).symm⟩

/-- The registers the arguments of a call of `thash` set. -/
abbrev AR : List Reg := [.a0, .a1, .a2, .a3, .a4]

/-- What the arguments of a call of `thash` on the lanes at `o` leave, from `t`. -/
structure ArgsPost (hE : Entry p σ S sig kp idx pkSeed a16 skSeed) (t u : State) (o st len : Nat) : Prop where
  base : Base hE u
  only : Only AR t u
  a0 : u.gpr .a0 = at' S o
  a1 : u.gpr .a1 = BitVec.ofNat 64 st
  a2 : u.gpr .a2 = BitVec.ofNat 64 len
  a3 : u.gpr .a3 = at' S (o + p.n + 32)
  a4 : u.gpr .a4 = at' S Layout.oW

/-- The arguments of a call of `thash` on the lanes at `o`, from a state with `Base`. -/
theorem targs_ok (hE : Entry p σ S sig kp idx pkSeed a16 skSeed) (hz : Sz p) {o st len : Nat} (hl : Lanes o st)
    (hll : len ≤ st) {t : State} (hb : Base hE t) :
    WP isa (.block (thashArgs (L p) o st len)) t (fun u => ArgsPost hE t u o st len) := by
  have hn := hz.n32
  obtain ⟨-, -, -, -, -, hst, ho⟩ := hl.facts
  simp only [thashArgs, List.append_assoc, List.cons_append, List.nil_append, Layout.msgOff]
  rw [← List.append_nil (lea .a4 .s2 Layout.oW)]
  refine lea_ok (Or.inr (by decide)) (by omega_using [ho]) fun t₁ o₁ e₁ => ?_
  refine movV_ok (by omega_using [hst]) fun t₂ o₂ e₂ => ?_
  refine movV_ok (by omega_using [hst, hll]) fun t₃ o₃ e₃ => ?_
  refine wp_addi (by omega_using [hn]) fun t₄ u₄ => ?_
  refine lea_ok (Or.inr (by decide)) (by rw [oW_eq]; decide) fun t₅ o₅ e₅ => WP.block_nil ?_
  have ho : Only AR t t₅ := ((((o₁.trans o₂).trans o₃).trans (upd_only u₄)).trans o₅).mono (by decide)
  refine ⟨hb.only ho (by decide), ho, ?_, ?_, ?_, ?_, ?_⟩
  · rw [o₅.get _ (by decide), u₄.other _ (by decide), o₃.get _ (by decide), o₂.get _ (by decide), e₁, hb.s2]
  · rw [o₅.get _ (by decide), u₄.other _ (by decide), o₃.get _ (by decide), e₂]
  · rw [o₅.get _ (by decide), u₄.other _ (by decide), e₃]
  · rw [o₅.get _ (by decide), u₄.gpr, o₃.get _ (by decide), o₂.get _ (by decide), e₁, hb.s2, at_add, Nat.add_assoc]
  · rw [e₅, u₄.other _ (by decide), o₃.get _ (by decide), o₂.get _ (by decide), o₁.get _ (by decide), hb.s2]

/-- A call of `thash` on the lanes at `o`, from a state with `Base`. -/
theorem tcall_ok (hE : Entry p σ S sig kp idx pkSeed a16 skSeed) (hz : Sz p) {t4 : Prog isa} (hv : T4Ok p t4)
    (hd : sdepth t4 ≤ t4Stack) (name : String)
    {o st len : Nat} (hl : Lanes o st) (hlp : 0 < len) (hlm : len % 8 = 0) (hll : len ≤ st)
    (hlo : (famOf p).LenOk p.n len)
    {t : State} (hb : Base hE t) {Q : State → Prop}
    (k : ∀ t', Base hE t' → (∀ r ∈ preserved, t'.gpr r = t.gpr r) →
      (∀ j < 4, bytesAt t'.mem (at' S (o + j * st + p.n + 32)) p.n =
        (famOf p).th (bytesAt t.mem (at' S o) p.n) (bytesAt t.mem (at' S (o + j * st)) len) p.n) →
      Frame (t4ch p.n S o st σ.sp) t.mem t'.mem → Q t') :
    WP isa (thashCall (L p) name t4 o st len) t Q := by
  have hn := hz.n32
  refine WP.seq (WP.mono (targs_ok hE hz hl hll hb) fun t₅ a => ?_)
  have hb₅ := a.base
  have hm := a.only.mem
  have he := hb₅.env hz
  have hkey : bytesAt t₅.mem (at' S o) p.n = pkSeed := by
    rcases hl with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact he.seedA 0 (by decide)
    · exact he.seedB 0 (by decide)
  refine t4call_ok hv hd name (s := t₅) (S := S) (o := o) (st := st) (len := len)
    (hE.scr_mem hb₅.wr) hE.scr_fit hE.scr_al hl a.a0 a.a1 a.a2 a.a3 a.a4
    hlp hlm hll (by rcases hl with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega_using [hn]) hlo
    (by rw [hb₅.sp]; exact hE.reg.sp_al) (by rw [hb₅.sp]; exact hE.reg.sp_le) (by rw [hb₅.sp]; exact hE.stk)
    (by rw [hkey]; exact he.ready) fun t' h₁ h₂ h₃ h₄ h₆ h₇ => ?_
  rw [hm] at h₆ h₇
  rw [hb₅.sp] at h₇
  have hc := t4Changes_ok hz hl S sig kp hE.stk
  have hpr : ∀ r ∈ preserved, t'.gpr r = t.gpr r := fun r hr => by
    rw [h₄ r hr]
    exact a.only.get _ (by revert hr; revert r; decide)
  exact k t' (hb₅.ofFrame h₁ h₂ h₃ (fun g hg' => h₄ g (by revert hg'; revert g; decide))
      (by rw [hm]; exact h₇) (fun r hr => (hc r hr).1) fun r hr => (hc r hr).2)
    hpr h₆ h₇

end VG.Proof.SlhDsa.RISCV64.Wots4
