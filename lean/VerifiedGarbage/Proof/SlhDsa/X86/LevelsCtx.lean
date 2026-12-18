module

public import VerifiedGarbage.Proof.SlhDsa.X86.Contracts
public import VerifiedGarbage.Proof.SlhDsa.X86.LevelsBase
public import VerifiedGarbage.Proof.MlKem.X86.Leaf
public import VerifiedGarbage.Proof.SlhDsa.LevelsSpec
import VerifiedGarbage.Proof.MlKem.X86.Common
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.OffsetBelow
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.SlhDsa.Lemmas

/-!
# SLH-DSA on x86 (32-bit), `levels`: the entry state, and what the body keeps

From the entry state `s₀` of `levels` (`levelsContract`'s precondition,
`Pre`): `scratch` (`SA`), the nodes (`ND`, `no` bytes into `scratch`), the
path (`AU`), the first height (`Z0`), the number of heights (`heightsOf`),
the variables of frame 4 (`V`), `PK.seed` and the tree's address (`pk0`,
`a0`, which `Env` determines), and the nodes of each height above the
caller's (`up`). In the leaf's body, `Core` holds throughout: `ebx` and
`esp`, the permissions, and memory changed only in the regions the contract
lets `levels` change, or in the stack below the leaf's frame (`Wr`). From it
follow the arguments in memory (`Core.arg`), `Env` (`Core.env`) and what a
call of `thash4` needs (`Core.tc`).
-/

-- separate module: the precondition's consequences, rebuilt without the scan's proofs.

@[expose] public section

namespace VG.Proof.SlhDsa.X86.Levels

open VG VG.X86 VG.X86.Wp
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.X86 (Layout)
open VG.Proof.MlKem.X86 (Piece P0 E0 frameR P0_esp)

variable (p : Params) (stack : Nat)

/-- The precondition. -/
abbrev Pre (s₀ : State) : Prop := (levelsContract p stack).pre s₀

section
variable (s₀ : State)

/-- `scratch`, the nodes, the path, the first height, as the entry state has them. -/
abbrev SA : Addr := scrA s₀
abbrev ND : Addr := (arg s₀ 0).setWidth 64
abbrev AU : Addr := (arg s₀ 3).setWidth 64
abbrev Z0 : Nat := (arg s₀ 2).toNat
abbrev Cn : Nat := (arg s₀ 1).toNat
/-- The nodes' offset into `scratch`. -/
def noOf : Nat := (arg s₀ 0).toNat - (s₀.gpr .ebx).toNat
/-- `esp` in the leaf's body. -/
abbrev E1 : BitVec 32 := E0 s₀ - 16

/-- Variable `i` of frame 4 at entry. -/
abbrev V (i : Nat) : Nat := varAt s₀.mem (SA s₀) 4 i
/-- Its word. -/
abbrev VW (i : Nat) : BitVec 32 := s₀.mem.readW (at' (SA s₀) (Layout.oVar 4 i)) 32

/-- `PK.seed` and the tree's address, from lane 0. -/
def pk0 : List Byte := bytesAt s₀.mem (at' (SA s₀) (Layout.laneA 0)) p.n
def a0 : List Byte := bytesAt s₀.mem (at' (SA s₀) (Layout.laneA 0 + p.n)) 16

/-- The nodes `k` heights above the entry's, for the first leaf `base`. -/
def up (base k : Nat) : List (List Byte) :=
  upNodes p (pk0 p s₀) (a0 p s₀) (V s₀ 7) (V s₀ 8) base (Z0 s₀) (nodesAt p s₀.mem (ND s₀) (Cn s₀)) k

/-- Node `r` of the path at entry. -/
def orig (r : Nat) : List Byte := bytesAt s₀.mem (AU s₀ + BitVec.ofNat 64 (r * p.n)) p.n

/-- What the body may change: `levels`'s regions, and the stack below its frame. -/
def Wr : List Region :=
  levelsChanges p (SA s₀) (ND s₀) (Cn s₀) ++ [⟨AU s₀, heightsOf s₀ * p.n⟩, below (E1 s₀) (stack - 16)]

end

/-- What holds throughout the body. -/
structure Core (s₀ s : State) : Prop where
  ebx : s.gpr .ebx = s₀.gpr .ebx
  esp : s.gpr .esp = E1 s₀
  rd : s.rd = s₀.rd
  wr : s.wr = (P0 s₀).wr
  fr : Frame (Wr p stack s₀) (P0 s₀).mem s.mem

/-! ## The precondition -/

section
variable {p : Params} {stack : Nat} {s₀ : State} (hp : Pre p stack s₀)
include hp

theorem Pre.regs : Regions 4 stack s₀ [] ⟨AU s₀, heightsOf s₀ * p.n⟩ := hp.1

theorem Pre.h1 : 1 ≤ heightsOf s₀ := hp.2.2.2.1
theorem Pre.hz : Z0 s₀ + heightsOf s₀ ≤ 14 := hp.2.2.2.2.1
theorem Pre.cnt : Cn s₀ = 2 ^ heightsOf s₀ := hp.2.2.2.2.2.1
theorem Pre.v0 : V s₀ 0 < 2 ^ 31 := hp.2.2.2.2.2.2.1
theorem Pre.v5 : V s₀ 5 + Cn s₀ ≤ 2 ^ 31 := hp.2.2.2.2.2.2.2.1

theorem Pre.env : Env p s₀.mem (SA s₀) (pk0 p s₀) (a0 p s₀) := by
  obtain ⟨pk, a, h⟩ := hp.2.1
  have e₁ : pk0 p s₀ = pk := by rw [pk0, ← h.seedA 0 (by decide)]
  have e₂ : a0 p s₀ = a := by rw [a0, ← h.adrsA 0 (by decide)]
  rw [e₁, e₂]; exact h

omit hp in
/-- `Env` determines `PK.seed` and the tree's address. -/
theorem Pre.env_eq {pk a : List Byte} (h : Env p s₀.mem (SA s₀) pk a) : pk = pk0 p s₀ ∧ a = a0 p s₀ :=
  ⟨by rw [pk0, ← h.seedA 0 (by decide)], by rw [a0, ← h.adrsA 0 (by decide)]⟩

omit hp in
theorem Pre.a0_len : (a0 p s₀).length = 16 := length_bytesAt _ _ _
omit hp in
theorem Pre.pk0_len : (pk0 p s₀).length = p.n := length_bytesAt _ _ _

/-- The nodes, `no` bytes into `scratch`, with room for 8 more. -/
theorem Pre.nodes : ∃ no, ND s₀ = at' (SA s₀) no ∧ 12640 ≤ no ∧ no + (Cn s₀ + 8) * p.n ≤ 30304 := by
  obtain ⟨_, _, hnd, _, _, _, _, _, hN, hR⟩ := hp
  rcases hnd with h | h
  · exact ⟨_, h, by decide, by
      have := hN h; simp only [Layout.nodeSlots] at this; simp only [Layout.oN, Cn]; omega_using [this]⟩
  · exact ⟨_, h, by decide, by
      have := hR h; simp only [Layout.oRoots, Layout.oN, Layout.nodeSlots, Cn]; omega_using [this]⟩

theorem Pre.scr_fit : (s₀.gpr .ebx).toNat + 65536 ≤ 2 ^ 32 := hp.regs.scr_fit

theorem Pre.au_fit : (arg s₀ 3).toNat + heightsOf s₀ * p.n ≤ 2 ^ 32 := by
  have h : (AU s₀).toNat + heightsOf s₀ * p.n ≤ 2 ^ 32 := hp.regs.out_fit
  rwa [AU, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (arg s₀ 3).isLt (by decide))] at h

/-- The nodes, `noOf` bytes into `scratch`, with room for 8 more. -/
theorem Pre.no : ND s₀ = at' (SA s₀) (noOf s₀) ∧ 12640 ≤ noOf s₀ ∧ noOf s₀ + (Cn s₀ + 8) * p.n ≤ 30304 := by
  obtain ⟨no, hno, h₁, h₂⟩ := hp.nodes
  have hf := hp.scr_fit
  have e : (arg s₀ 0).toNat = (s₀.gpr .ebx).toNat + no := by
    have := congrArg BitVec.toNat hno
    simp only [BitVec.toNat_setWidth, at', BitVec.toNat_add, BitVec.toNat_ofNat] at this
    rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (arg s₀ 0).isLt (by decide)),
      Nat.mod_eq_of_lt (a := (s₀.gpr .ebx).toNat) (Nat.lt_of_lt_of_le (BitVec.isLt _) (by decide)),
      Nat.mod_eq_of_lt (a := no) (by omega_using [h₂]), Nat.mod_eq_of_lt (by omega_using [h₂, hf])] at this
    exact this
  have : noOf s₀ = no := by simp only [noOf]; omega_using [e]
  rw [this]; exact ⟨hno, h₁, h₂⟩

theorem Pre.sp16 (hs : 16 ≤ stack) : 16 ≤ (E0 s₀).toNat := by
  have h := hp.regs.sp; simp only [E0]; omega_using [h, hs]

/-- The stack below the leaf's frame, within the contract's. -/
theorem Pre.below1 (hs : 16 ≤ stack) : Region.Sub (below (E1 s₀) (stack - 16)) (below (E0 s₀) stack) :=
  below_inner (by omega_using [hs]) hp.regs.sp

/-- The leaf's frame, within the contract's stack. -/
theorem Pre.frame_sub (hs : 16 ≤ stack) : Region.Sub (frameR s₀) (below (E0 s₀) stack) :=
  below_sub hs hp.regs.sp

/-- The regions of `scratch` that `levels` may change are below `oSigTmp`. -/
theorem Pre.chg_sub (hn : p.n ≤ 32) : ∀ r ∈ levelsChanges p (SA s₀) (ND s₀) (Cn s₀),
    Region.Sub r ⟨SA s₀, Layout.oSigTmp⟩ := by
  obtain ⟨no, hno, h₁, h₂⟩ := hp.nodes
  have eT : Layout.oSigTmp = 32160 := rfl
  intro r hr
  simp only [levelsChanges, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil,
    or_false] at hr
  rcases hr with ⟨k, hk, rfl⟩ | rfl | rfl | rfl | rfl | rfl
  · exact Offset.sub_base _ (by simp only [Layout.laneA, Layout.oA, Layout.strideA, eT]; omega_using [hk, hn])
  · exact Region.sub_prefix (by decide)
  · exact Offset.sub_base _ (by decide)
  · exact Offset.sub_base _ (by decide)
  · rw [hno]; exact Offset.sub_base _ (by rw [eT]; omega_using [h₂])
  · exact Offset.sub_base _ (by decide)

/-- A region apart from `scratch` below `oSigTmp`, from the path and from the
stack is apart from what the body changes. -/
theorem Pre.wr_disj (hn : p.n ≤ 32) {X : Region} (h₁ : X.Disjoint ⟨SA s₀, Layout.oSigTmp⟩)
    (h₂ : X.Disjoint ⟨AU s₀, heightsOf s₀ * p.n⟩) (h₃ : X.Disjoint (below (E1 s₀) (stack - 16))) :
    ∀ r ∈ Wr p stack s₀, X.Disjoint r := by
  intro r hr
  simp only [Wr, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with hr | rfl | rfl
  · exact h₁.sub_right (hp.chg_sub hn r hr)
  · exact h₂
  · exact h₃

omit hp in
/-- `scratch` below `oSigTmp`, within `scratch`. -/
theorem sigTmp_sub (S : Addr) : Region.Sub ⟨S, Layout.oSigTmp⟩ ⟨S, scratchLen⟩ := Region.sub_prefix (by decide)

/-- The arguments are apart from what the body changes. -/
theorem Pre.args_wr (hn : p.n ≤ 32) (hs : 16 ≤ stack) : ∀ r ∈ Wr p stack s₀, (argsR s₀ 4).Disjoint r :=
  hp.wr_disj hn (hp.regs.args_scr.sub_right (sigTmp_sub _)) hp.regs.args_out
    (hp.regs.stk_args.sub_left (hp.below1 hs)).symm

/-- A byte of `scratch` below `oSigTmp` is apart from the path and the stack. -/
theorem Pre.scr_disj (hs : 16 ≤ stack) {o l : Nat} (h : o + l ≤ Layout.oSigTmp) :
    Region.Disjoint ⟨at' (SA s₀) o, l⟩ ⟨AU s₀, heightsOf s₀ * p.n⟩ ∧
      Region.Disjoint ⟨at' (SA s₀) o, l⟩ (below (E1 s₀) (stack - 16)) ∧
      Region.Disjoint ⟨at' (SA s₀) o, l⟩ (frameR s₀) :=
  ⟨(hp.regs.out_scr.sub_right (Offset.sub_base _ h)).symm,
    (hp.regs.stk_scr.sub_left (hp.below1 hs) |>.sub_right fun a ha => sigTmp_sub _ a (Offset.sub_base _ h a ha)).symm,
    (hp.regs.stk_scr.sub_left (hp.frame_sub hs) |>.sub_right fun a ha => sigTmp_sub _ a (Offset.sub_base _ h a ha)).symm⟩

/-- The push of the leaf's frame keeps `scratch`. -/
theorem Pre.P0_scr (hs : 16 ≤ stack) {o : Nat} (h : o + 1 ≤ Layout.oSigTmp) :
    (P0 s₀).mem (at' (SA s₀) o) = s₀.mem (at' (SA s₀) o) := by
  have hf := pushed_frame (rs := Impl.MlKem.X86.saveRegs) (s := s₀) (by decide) (by
    simp only [Impl.MlKem.X86.saveRegs, List.length_cons, List.length_nil]; exact hp.sp16 hs)
  have e := hf.bytes (R := ⟨at' (SA s₀) o, 1⟩) (fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr; exact (hp.scr_disj hs h).2.2) (show 1 ≤ 2 ^ 64 by decide) (i := 0)
    (show 0 < 1 by decide)
  simpa using e

/-- The push of the leaf's frame keeps the path. -/
theorem Pre.P0_auth (hs : 16 ≤ stack) {i : Nat} (hi : i < heightsOf s₀ * p.n) :
    (P0 s₀).mem (AU s₀ + BitVec.ofNat 64 i) = s₀.mem (AU s₀ + BitVec.ofNat 64 i) := by
  have hf := pushed_frame (rs := Impl.MlKem.X86.saveRegs) (s := s₀) (by decide) (by
    simp only [Impl.MlKem.X86.saveRegs, List.length_cons, List.length_nil]; exact hp.sp16 hs)
  have hl := hp.regs.out_fit
  exact hf.bytes (R := ⟨AU s₀, heightsOf s₀ * p.n⟩) (fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr
    exact (hp.regs.stk_out.sub_left (hp.frame_sub hs)).symm) (by omega_using [hl]) hi

end

/-! ## Addresses -/

theorem scr_addr {S : BitVec 32} (hS : S.toNat + 65536 ≤ 2 ^ 32) {o : Nat} (ho : o < 65536) :
    addr S o = at' (S.setWidth 64) o := addr_eq (by omega_using [hS, ho])

/-- A 32-bit pointer `o` bytes into `scratch`. -/
theorem scr_ptr {S X : BitVec 32} (hS : S.toNat + 65536 ≤ 2 ^ 32) {o : Nat} (ho : o < 65536)
    (h : X.setWidth 64 = at' (S.setWidth 64) o) : X = S + BitVec.ofNat 32 o := by
  apply BitVec.eq_of_toNat_eq
  have e := congrArg BitVec.toNat h
  rw [← scr_addr hS ho] at e
  simp only [addr, BitVec.toNat_setWidth] at e
  rwa [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le X.isLt (by decide)),
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (BitVec.isLt _) (by decide))] at e

/-- `[S + o + d]`, `o + d` into `scratch`. -/
theorem scr_addr' {S : BitVec 32} (hS : S.toNat + 65536 ≤ 2 ^ 32) {o d : Nat} (h : o + d < 65536) :
    addr (S + BitVec.ofNat 32 o) d = at' (S.setWidth 64) (o + d) := by
  rw [Proof.MlKem.X86.addr_add (by omega_using [hS, h])]

/-! ## In the body -/

namespace Core

variable {p : Params} {stack : Nat} {s₀ s : State} (hp : Pre p stack s₀) (hc : Core p stack s₀ s)
include hp hc

theorem scr_wr : (⟨SA s₀, scratchLen⟩ : Region) ∈ s.wr := by
  rw [hc.wr, Proof.MlKem.X86.P0_wr, hp.regs.wr_eq]; simp

theorem auth_wr : (⟨AU s₀, heightsOf s₀ * p.n⟩ : Region) ∈ s.wr := by
  rw [hc.wr, Proof.MlKem.X86.P0_wr, hp.regs.wr_eq]; simp

/-- An access to `scratch`. -/
theorem scrW {o l : Nat} (h : o + l ≤ 65536) : ∃ r ∈ s.wr, r.Contains (at' (SA s₀) o) l :=
  ⟨_, hc.scr_wr hp, Offset.contains_base _ (by simp only [scratchLen]; omega_using [h]) (by omega_using [h])⟩

theorem scrR {o l : Nat} (h : o + l ≤ 65536) : ∃ r ∈ s.rd ++ s.wr, r.Contains (at' (SA s₀) o) l := by
  obtain ⟨r, hr, hc'⟩ := hc.scrW hp h
  exact ⟨r, List.mem_append_right _ hr, hc'⟩

theorem scrIn {o l : Nat} (h : o + l ≤ 65536) : InRegions (s.rd ++ s.wr) (at' (SA s₀) o) l := hc.scrR hp h

theorem scrInW {o l : Nat} (h : o + l ≤ 65536) : InRegions s.wr (at' (SA s₀) o) l := hc.scrW hp h

/-- `[ebx + o]`. -/
theorem ebx_addr {o : Nat} (ho : o < 65536) : addr (s.gpr .ebx) o = at' (SA s₀) o := by
  rw [hc.ebx]; exact scr_addr hp.scr_fit ho

omit hp in
/-- `[esp + 20 + 4i]`, argument `i`. -/
theorem arg_addr (i : Nat) : addr (s.gpr .esp) (20 + 4 * i) = argAddr s₀ i := by
  rw [hc.esp]; have := Proof.MlKem.X86.P0_argAddr s₀ i; rw [P0_esp] at this; exact this

theorem argIn {i : Nat} (hi : i < 4) : InRegions (s.rd ++ s.wr) (addr (s.gpr .esp) (20 + 4 * i)) 4 := by
  rw [hc.arg_addr, hc.rd, hp.regs.rd_eq]
  exact ⟨_, List.mem_append_left _ (List.mem_singleton_self _),
    Proof.MlKem.X86.arg_contains hi (by have := hp.regs.sp'; simp only [E0]; omega_using [this])⟩

theorem arg (hn : p.n ≤ 32) (hs : 16 ≤ stack) {i : Nat} (hi : i < 4) :
    s.mem.readW (addr (s.gpr .esp) (20 + 4 * i)) 32 = arg s₀ i := by
  rw [hc.arg_addr, hc.fr.readW (Proof.MlKem.X86.arg_contains hi (by have := hp.regs.sp'; simp only [E0]; omega_using [this]))
    (hp.args_wr hn hs) (by decide)]
  refine Proof.MlKem.X86.P0_arg (hp.sp16 hs) hi (by have := hp.regs.sp'; simp only [E0]; omega_using [this]) ?_
  have e : (⟨(E0 s₀).setWidth 64 - 16#64, 16⟩ : Region) = frameR s₀ := by
    simp only [frameR, below]; rw [Taint.sub_setWidth (hp.sp16 hs)]
  rw [e]; exact hp.regs.stk_args.sub_left (hp.frame_sub hs)

/-- A byte of `scratch` that the body does not change: in the table, or a
lane's `PK.seed` and `a16`. -/
theorem keep (hn : p.n ≤ 32) (hs : 16 ≤ stack) {q : Nat} (h₁ : 1600 ≤ q) (h₂ : q < 10480) (h₃ : q < 2368 ∨ 3296 ≤ q)
    (h₄ : ∀ k < 4, q < Layout.laneA k + p.n + 16 ∨ Layout.laneA k + 3 * p.n + 32 ≤ q) :
    s.mem (at' (SA s₀) q) = s₀.mem (at' (SA s₀) q) := by
  obtain ⟨no, hno, hn₁, hn₂⟩ := hp.nodes
  have eT : Layout.oSigTmp = 32160 := rfl
  have hd : ∀ r ∈ Wr p stack s₀, Region.Disjoint ⟨at' (SA s₀) q, 1⟩ r := by
    intro r hr
    simp only [Wr, levelsChanges, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil,
      or_false] at hr
    rcases hr with (⟨k, hk, rfl⟩ | rfl | rfl | rfl | rfl | rfl) | rfl | rfl
    · refine Offset.disjoint _ ?_ (by omega_using [h₂]) (by simp only [Layout.laneA, Layout.oA, Layout.strideA]; omega_using [hk, hn])
      have := h₄ k hk; omega_using [this]
    · exact Offset.disjoint_base _ (by omega_using [h₁]) (by omega_using [h₂])
    · exact Offset.disjoint _ (by omega_using [h₃]) (by omega_using [h₂]) (by decide)
    · exact Offset.disjoint _ (by simp only [Layout.oFrame, Layout.oVars]; omega_using [h₃]) (by omega_using [h₂]) (by decide)
    · rw [hno]; exact Offset.disjoint _ (by omega_using [h₂, hn₁]) (by omega_using [h₂]) (by omega_using [hn₂])
    · exact Offset.disjoint _ (by rw [show Layout.oKeccak = 31648 from rfl]; omega_using [h₂]) (by omega_using [h₂])
        (by decide)
    · exact (hp.scr_disj hs (by omega_using [h₂, eT])).1
    · exact (hp.scr_disj hs (by omega_using [h₂, eT])).2.1
  have e := hc.fr.bytes (R := ⟨at' (SA s₀) q, 1⟩) hd (show 1 ≤ 2 ^ 64 by decide) (i := 0) (show 0 < 1 by decide)
  simp only [BitVec.add_zero] at e
  rw [e, hp.P0_scr hs (by omega_using [h₂, eT])]

theorem env (hn : p.n ≤ 32) (hs : 16 ≤ stack) : Env p s.mem (SA s₀) (pk0 p s₀) (a0 p s₀) := by
  have hE := hp.env
  have hLA : ∀ k, Layout.laneA k = 3296 + 128 * k := fun _ => rfl
  have hLB : ∀ k, Layout.laneB k = 3808 + 2208 * k := fun _ => rfl
  have hb : ∀ o l, 3296 ≤ o → o + l ≤ 10480 →
      (∀ q, o ≤ q → q < o + l → ∀ k < 4, q < Layout.laneA k + p.n + 16 ∨ Layout.laneA k + 3 * p.n + 32 ≤ q) →
      bytesAt s.mem (at' (SA s₀) o) l = bytesAt s₀.mem (at' (SA s₀) o) l := fun o l h₁ h₂ h₄ =>
    bytesAt_congr fun i hi => by
      rw [add_add]
      exact hc.keep hp hn hs (by omega_using [h₁]) (by omega_using [h₂, hi]) (.inr (by omega_using [h₁]))
        (h₄ _ (by omega_using []) (by omega_using [hi]))
  refine ⟨(famOf p).tab_congr hE.rc fun q h₁ h₂ => ?_, fun k hk => ?_, fun k hk => ?_, fun k hk => ?_, fun k hk => ?_⟩
  · exact hc.keep hp hn hs h₁ (by omega_using [h₂]) (.inl h₂) (fun k _ => .inl (by rw [hLA]; omega_using [h₂]))
  · rw [← hE.seedA k hk, hb _ _ (by rw [hLA]; omega_using []) (by rw [hLA]; omega_using [hk, hn])
      (fun q a b k' _ => by rw [hLA] at a b ⊢; rcases Nat.lt_or_ge k' k with e | e <;> [right; left] <;> omega_using [a, b, e, hn])]
  · rw [← hE.seedB k hk, hb _ _ (by rw [hLB]; omega_using []) (by rw [hLB]; omega_using [hk, hn])
      (fun q a _ k' hk' => .inr (by rw [hLB] at a; rw [hLA]; omega_using [a, hk', hn]))]
  · rw [← hE.adrsA k hk, hb _ _ (by rw [hLA]; omega_using []) (by rw [hLA]; omega_using [hk, hn])
      (fun q a b k' _ => by rw [hLA] at a b ⊢; rcases Nat.lt_or_ge k' k with e | e <;> [right; left] <;> omega_using [a, b, e, hn])]
  · rw [← hE.adrsB k hk, hb _ _ (by rw [hLB]; omega_using []) (by rw [hLB]; omega_using [hk, hn])
      (fun q a _ k' hk' => .inr (by rw [hLB] at a; rw [hLA]; omega_using [a, hk', hn]))]

/-- A call of `thash4` can be made. -/
theorem tc (hn : p.n ≤ 32) {stk4 : Nat} (hs : stk4 + 36 ≤ stack) : TC (famOf p) stk4 s := by
  have hs16 : 16 ≤ stack := by omega_using [hs]
  refine ⟨by rw [hc.ebx]; exact hc.scr_wr hp, by rw [hc.ebx]; exact hp.scr_fit, ?_, ?_,
    by rw [hc.ebx]; exact ⟨_, (hc.env hp hn hs16).rc⟩⟩
  · rw [hc.esp, show E1 s₀ = E0 s₀ - BitVec.ofNat 32 16 from rfl, sub_toNat (hp.sp16 hs16)]; have := hp.regs.sp; simp only [E0]; omega_using [this, hs]
  · rw [hc.esp, hc.ebx]
    exact hp.regs.stk_scr.sub_left ((below_inner (by omega_using [hs]) hp.regs.sp))

omit hp in
/-- Code that keeps `ebx`, `esp` and the permissions, and writes memory only
within regions of `Wr`. -/
theorem next {s' : State} (hbx : s'.gpr .ebx = s.gpr .ebx) (hsp : s'.gpr .esp = s.gpr .esp) (hrd : s'.rd = s.rd)
    (hwr : s'.wr = s.wr) {rs : List Region} (hf : Frame rs s.mem s'.mem)
    (hrs : ∀ r ∈ rs, ∃ r' ∈ Wr p stack s₀, Region.Sub r r') : Core p stack s₀ s' :=
  ⟨hbx.trans hc.ebx, hsp.trans hc.esp, hrd.trans hc.rd, hwr.trans hc.wr, hc.fr.trans (hf.sub hrs)⟩

end Core

end VG.Proof.SlhDsa.X86.Levels
