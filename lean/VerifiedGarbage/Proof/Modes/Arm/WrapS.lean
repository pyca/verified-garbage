module

public import VerifiedGarbage.Proof.Modes.Arm.Core
public import VerifiedGarbage.Impl.Modes.Arm.WrapS
public import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Modes.Arm.Wrap
import VerifiedGarbage.Proof.Framework.Arm.CallWipe
import VerifiedGarbage.Proof.Framework.Arm.RelCT
import VerifiedGarbage.Proof.Framework.Arm.RegUpd
import VerifiedGarbage.Proof.Framework.Arm.Exec
import VerifiedGarbage.Proof.Framework.Arm.Frame
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Argon2.Arm.Push

-- separate module: the call of a core with a working space that only CAST5's
-- ECB functions use, kept apart from `Wrap.lean`, which every other cipher's
-- ECB functions import, so that it rebuilds only its user

/-!
# A block cipher's ECB function as a call of its core that takes a working space, on ARMv7

`c.wrapS` (`Impl/Modes/Arm/WrapS.lean`) meets what the core `c` does
(`CoreSpec`) for a core that takes its working space as its stack argument
and may read tables of constants (`c.stackScratch ≠ 0`, `S.consts`), with 8
bytes more of stack (`wrapSContract`): the precondition is the core's own
(`EcbPreS`), at the public function's entry, where the stack argument is at
`[sp]` as at the core's. The call pushes that argument (`ldr r12, [sp]`,
`push {r12, lr}`), so the core is entered as the modes enter it
(`Push.view`, `CallPre.ecbPreS`, for any number of blocks here): its stack
argument the pushed word, the other arguments the caller's, the tables where
they were. The push is below the stack pointer, apart from the schedule,
the blocks, the working space and the tables; `ldr lr, [sp, #4]` reloads the
return address from it. `wrapS_verified` gives it any contract that
`wrapSContract S` implies, as `wrap_verified` does for a core without a
working space.
-/

@[expose] public section

namespace VG.Proof.Modes.Arm

open VG VG.Arm VG.Arm.FrameStack VG.Impl.Modes.Arm
open VG.Spec.Aes (bytesAt)
open VG.Proof.Modes (blocksOf)

section

variable {c : Core} (S : CoreSpec c)

/-- What `c.wrapS` meets: the core's precondition with 8 bytes more of
stack, the blocks their images under the cipher, and the arguments, the
stack pointer and the tables' addresses public. -/
def wrapSContract : Contract isa where
  pre s := EcbPreS c S.keyLen (S.stack + 8) S.rok S.consts s
  post s s' :=
    blocksOf c.bs s'.mem (State.addr (s.gpr c.dReg)) (s.gpr c.nReg).toNat =
      (blocksOf c.bs s.mem (State.addr (s.gpr c.dReg)) (s.gpr c.nReg).toNat).map
        (S.ciphAt s.mem (State.addr (s.gpr .r0)) (s.gpr .r1))
  pub s₁ s₂ := s₁.sp = s₂.sp ∧ s₁.gpr .r0 = s₂.gpr .r0 ∧ s₁.gpr .r1 = s₂.gpr .r1 ∧
    s₁.gpr .r2 = s₂.gpr .r2 ∧ (c.r3Pub = true → s₁.gpr .r3 = s₂.gpr .r3) ∧ stackArg s₁ 0 = stackArg s₂ 0 ∧
    (∀ x ∈ S.consts, s₁.syms x.1 = s₂.syms x.1)

/-- The regions the core is given to read: the schedule, its stack argument
and the tables. -/
abbrev rdS (s : State) : List Region :=
  [⟨State.addr (s.gpr .r0), S.keyLen⟩, Push.argR s] ++ tabRegs S.consts s

end

/-- The regions the core is given to write: the blocks and its working space. -/
abbrev wrS (c : Core) (s : State) : List Region :=
  [⟨State.addr (s.gpr c.dReg), (s.gpr c.nReg).toNat * c.bs⟩, ⟨State.addr (stackArg s 0), c.stackScratch⟩]

/-- The state after `ldr r12, [sp]`. -/
def ldrS (s : State) : State := s.setReg .r12 (s.mem.readW (State.addr (s.sp + BitVec.ofNat 32 0)) 32)

theorem ldrS_r12 (s : State) : (ldrS s).gpr .r12 = stackArg s 0 := by
  rw [ldrS, RegUpd.gpr_setReg_self]; rfl

theorem ldrS_gpr (s : State) {r : Reg} (h : r ≠ .r12) : (ldrS s).gpr r = s.gpr r := by
  rw [ldrS, RegUpd.gpr_setReg_of_ne _ _ h]

theorem ldrS_run {s : State} (hin : InRegions (s.rd ++ s.wr) (State.addr (s.sp + BitVec.ofNat 32 0)) 4) :
    execBlock isa [.ldrSp .r12 0] s = some (ldrS s, [.addr (State.addr (s.sp + BitVec.ofNat 32 0))]) := by
  simp only [execBlock, isa, exec, Option.map_some, addrs, List.map_nil, show (0 : Nat) < 4096 by decide,
    ite_true, State.load32, hin, List.map_cons, List.nil_append, List.cons_append]
  rfl

/-- The state after `ldr lr, [sp, #4]`. -/
def ldrL (g : State) : State := g.setReg .lr (g.mem.readW (State.addr (g.sp + BitVec.ofNat 32 4)) 32)

theorem ldrL_run {g : State} (hin : InRegions (g.rd ++ g.wr) (State.addr (g.sp + BitVec.ofNat 32 4)) 4) :
    execBlock isa [.ldrSp .lr 4] g = some (ldrL g, [.addr (State.addr (g.sp + BitVec.ofNat 32 4))]) := by
  simp only [execBlock, isa, exec, Option.map_some, addrs, List.map_nil, show (4 : Nat) < 4096 by decide,
    ite_true, State.load32, hin, List.map_cons, List.nil_append, List.cons_append]
  rfl

theorem tabRegs_congr {K : List (String × List (BitVec 64))} {s₁ s₂ : State}
    (h : ∀ x ∈ K, s₁.syms x.1 = s₂.syms x.1) : tabRegs K s₁ = tabRegs K s₂ :=
  List.map_congr_left fun x hx => by simp only [h x hx]

section

variable {c : Core} {S : CoreSpec c} {s : State}

theorem wrapS_stk (hs : (wrapSContract S).pre s) : S.stack ≤ s.sp.toNat := by
  have := hs.stk; omega_arith

theorem wrapS_sp8 (hs : (wrapSContract S).pre s) (hsc : c.stackScratch ≠ 0) : 8 ≤ (ldrS s).sp.toNat := by
  have := S.depthS hsc; have := wrapS_stk hs; show 8 ≤ s.sp.toNat; omega_arith

theorem wrapS_in0 (hs : (wrapSContract S).pre s) :
    InRegions (s.rd ++ s.wr) (State.addr (s.sp + BitVec.ofNat 32 0)) 4 :=
  ⟨⟨stackArgAddr s 0, 4⟩, List.mem_append_left _ (by rw [hs.rd]; simp), Region.contains_self _ _⟩

theorem wrapS_e0 {r : Reg} (h1 : r ≠ .r12) (h2 : r ≠ .lr) (rd wr : List Region) :
    (Push.view (ldrS s) rd wr).gpr r = s.gpr r := by
  rw [Push.view_gpr _ _ _ _ (by simp [linkRegs, h1, h2]), ldrS_gpr s h1]

/-- The core's precondition, on the state it is entered in, with its
working space pushed. -/
theorem wrapS_ecbPreS (hs : (wrapSContract S).pre s) (hsc : c.stackScratch ≠ 0) :
    EcbPreS c S.keyLen S.stack S.rok S.consts (Push.view (ldrS s) (rdS S s) (wrS c s)) := by
  have h8 := wrapS_sp8 hs hsc
  have hst := wrapS_stk hs
  have dS := S.depthS hsc
  have hd := c.dReg_ne
  have hn := c.nReg_ne
  have aS := argSub (s := s) (st := S.stack) (by omega_arith)
  have cS := calleeSub (s := s) S.stack
  obtain ⟨-, -, hrd, hwr, kd, ks, ds, -, -, bk, bd, bs, -, fK, fD, fS, rr, held, tabs, tAl, a3⟩ := hs
  simp only [Nat.add_sub_cancel] at bk bd bs tabs
  have harg : ∀ rd wr, stackArg (Push.view (ldrS s) rd wr) 0 = stackArg s 0 := fun rd wr => by
    rw [Push.arg0 h8, ldrS_r12]
  have hbelow : ∀ rd wr, (⟨State.addr (Push.view (ldrS s) rd wr).sp - BitVec.ofNat 64 (S.stack - 8), S.stack - 8⟩ :
      Region) = ⟨State.addr s.sp - BitVec.ofNat 64 S.stack, S.stack - 8⟩ := fun rd wr => by
    rw [Push.view_addr h8, show (8 : Addr) = BitVec.ofNat 64 8 from rfl, BitVec.sub_sub,
      ← BitVec.ofNat_add, show 8 + (S.stack - 8) = S.stack by omega_arith]
    rfl
  have below_arg : Region.Disjoint ⟨State.addr s.sp - BitVec.ofNat 64 S.stack, S.stack - 8⟩ (Push.argR s) := by
    show Region.Disjoint _ ⟨State.addr s.sp - 8, 4⟩
    rw [show (8 : Addr) = BitVec.ofNat 64 8 from rfl, VG.Offset.sub_ofNat_eq (State.addr s.sp) (a := 8) (b := S.stack)
      (by omega_arith)]
    exact VG.Offset.base_disjoint _ (by omega_arith) (by omega_arith)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun hr => ?_, ?_, ?_, ?_, fun k hk => ?_⟩ <;>
    try simp only [wrapS_e0 (show Reg.r0 ≠ .r12 by decide) (by decide), wrapS_e0 hd.1 hd.2.1,
      wrapS_e0 hn.1 hn.2.1, State.withRegions_rd, State.withRegions_wr, harg, Push.sa0 h8, hbelow]
  · rw [Push.view_sp h8]; show S.stack - 8 ≤ s.sp.toNat - 8; omega_arith
  · rw [Push.view_sp h8]; have := s.sp.isLt; show s.sp.toNat - 8 + 4 ≤ 2 ^ 32; omega_arith
  · rfl
  · exact kd
  · exact ks
  · exact ds
  · exact (bd.sub_left aS).symm
  · exact (bs.sub_left aS).symm
  · exact bk.sub_left cS
  · exact bd.sub_left cS
  · exact bs.sub_left cS
  · exact below_arg
  · exact fK
  · exact fD
  · exact fS
  · rw [wrapS_e0 (show Reg.r1 ≠ .r12 by decide) (by decide)]; exact rr hr
  · intro x hx i hi
    have ht : (⟨State.addr (s.syms x.1), 8 * x.2.length⟩ : Region) ∈ tabRegs S.consts s :=
      List.mem_map_of_mem (f := fun x : String × List (BitVec 64) =>
        (⟨State.addr (s.syms x.1), 8 * x.2.length⟩ : Region)) hx
    have hf : (State.addr (s.syms x.1)).toNat + 8 * x.2.length ≤ 2 ^ 32 := (tabs _ ht).1
    rw [Push.view_mem]
    refine ((Push.fA h8).readW (r := ⟨State.addr (s.syms x.1), 8 * x.2.length⟩)
      (Offset.contains_base _ (d := 8 * i) (n := 64 / 8) (by omega_arith) (by omega_arith)) (fun r hr => ?_)
      (by decide)).trans (held x hx i hi)
    simp only [List.mem_singleton] at hr; subst hr
    rw [belowA, addr_sub' h8]
    exact ((tabs _ ht).2.2).sub_right (VG.Offset.sub_below (State.addr s.sp) (a := 8) (n := 8) (b := S.stack)
      (m := S.stack) (by omega_arith) (by omega_arith))
  · intro t ht
    refine ⟨(tabs t ht).1, fun r hr => (tabs t ht).2.1 r (by rw [hwr]; exact hr), ((tabs t ht).2.2).sub_right cS⟩
  · exact tAl
  · rw [wrapS_e0 (show Reg.r3 ≠ .r12 by decide) (by decide)]; exact a3 k hk

/-- The core's regions, which the frame covers with the caller's. -/
theorem wrapS_cov (hs : (wrapSContract S).pre s) (hsc : c.stackScratch ≠ 0) :
    Covers (rdS S s ++ wrS c s) ((pushed [.r12, .lr] (ldrS s)).rd ++ (pushed [.r12, .lr] (ldrS s)).wr) ∧
      Covers (wrS c s) (pushed [.r12, .lr] (ldrS s)).wr := by
  have h8 := wrapS_sp8 hs hsc
  have hwr : Covers (wrS c s) (ldrS s).wr := by
    show Covers _ s.wr; rw [hs.wr]; exact Covers.refl _
  have hK : Covers [⟨State.addr (s.gpr .r0), S.keyLen⟩] ((ldrS s).rd ++ (ldrS s).wr) :=
    Covers.left (Covers.of_mem fun x hx => by
      simp only [List.mem_singleton] at hx; subst hx; show _ ∈ s.rd; rw [hs.rd]; simp)
  have p : Covers ([⟨State.addr (s.gpr .r0), S.keyLen⟩] ++ Push.argR s :: wrS c s)
      ((pushed [.r12, .lr] (ldrS s)).rd ++ (pushed [.r12, .lr] (ldrS s)).wr) := Push.cov h8 hK (wr := wrS c s) hwr
  refine ⟨Covers.of_forall fun r hr => ?_, Push.covW hwr⟩
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with ((rfl | rfl) | ht) | rfl | rfl
  · exact covers_mem p (by simp)
  · exact covers_mem p (by simp)
  · exact Covers.left (Covers.of_mem fun x hx => by
      simp only [List.mem_singleton] at hx; subst hx; show _ ∈ s.rd; rw [hs.rd]; simp [ht])
  · exact covers_mem p (by simp)
  · exact covers_mem p (by simp)

/-- What the call of the core leaves, from the pushed state. -/
def AfterCallS (S : CoreSpec c) (s g : State) : Prop :=
  g.rd = (pushed [.r12, .lr] (ldrS s)).rd ∧ g.wr = (pushed [.r12, .lr] (ldrS s)).wr ∧
  g.sp = (pushed [.r12, .lr] (ldrS s)).sp ∧
  Frame (wrS c s ++ [belowA (pushed [.r12, .lr] (ldrS s)).sp (armStack c.code)])
    (pushed [.r12, .lr] (ldrS s)).mem g.mem ∧
  (∀ r ∈ preserved, r ≠ .lr → g.gpr r = (pushed [.r12, .lr] (ldrS s)).gpr r) ∧
  S.contract.post (Push.view (ldrS s) (rdS S s) (wrS c s)) (g.withRegions (rdS S s) (wrS c s))

theorem wrapS_call_wp (hs : (wrapSContract S).pre s) (hsc : c.stackScratch ≠ 0) :
    WP isa (.call c.name c.code) (pushed [.r12, .lr] (ldrS s)) (AfterCallS S s) := by
  have h8 := wrapS_sp8 hs hsc
  have dS := S.depthS hsc
  have hst := wrapS_stk hs
  have hspN : (pushed [.r12, .lr] (ldrS s)).sp.toNat = s.sp.toNat - 8 := sub_toNat' h8
  exact WP.callF S.correct (rd := rdS S s) (wr := wrS c s) (S.pre_ofS hsc _ (wrapS_ecbPreS hs hsc))
    (wrapS_cov hs hsc).1 (wrapS_cov hs hsc).2 (by rw [hspN]; omega_arith)
    fun g a b d e f h => ⟨a, b, d, e, f, h⟩

/-- The word the return address was pushed to is in the frame's region. -/
theorem wrapS_lrIn (h8 : 8 ≤ s.sp.toNat) {g : State} (hw : g.wr = (pushed [.r12, .lr] s).wr)
    (he : g.sp = (pushed [.r12, .lr] s).sp) :
    InRegions (g.rd ++ g.wr) (State.addr (g.sp + BitVec.ofNat 32 4)) 4 := by
  refine ⟨_, List.mem_append_right _ (by rw [hw, pushed_wr]; exact List.mem_cons_self ..), ?_⟩
  rw [he, pushed_sp, Push.e8, Push.hA4 h8, show (4 * [Reg.r12, Reg.lr].length) = 8 from rfl, Push.hA h8]
  exact Offset.contains_base _ (by decide) (by decide)

end

section

variable {c : Core} (S : CoreSpec c)

theorem wrapS_correct (hsc : c.stackScratch ≠ 0) (s : State) (hs : (wrapSContract S).pre s) :
    ∃ t s', Exec isa c.wrapS s t s' ∧ abiPreserved s s' ∧ (wrapSContract S).post s s' := by
  have h8 := wrapS_sp8 hs hsc
  have hst := wrapS_stk hs
  have dS := S.depthS hsc
  have hd := c.dReg_ne
  have hn := c.nReg_ne
  have pre₀ := wrapS_ecbPreS hs hsc
  -- The push's 8 bytes, apart from the schedule and the blocks.
  have fr8 : Region.Sub ⟨State.addr s.sp - 8, 8⟩ ⟨State.addr s.sp - BitVec.ofNat 64 S.stack, S.stack⟩ :=
    VG.Offset.sub_below (State.addr s.sp) (a := 8) (n := 8) (b := S.stack) (m := S.stack) (by omega_arith)
      (by omega_arith)
  have bk8 := hs.bk
  have bd8 := hs.bd
  simp only [Nat.add_sub_cancel] at bk8 bd8
  have dD : ∀ r ∈ [belowA (ldrS s).sp 8],
      Region.Disjoint ⟨State.addr (s.gpr c.dReg), (s.gpr c.nReg).toNat * c.bs⟩ r := fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr
    rw [belowA, addr_sub' h8]; exact (bd8.sub_left fr8).symm
  have fitD : (s.gpr c.nReg).toNat * c.bs ≤ 2 ^ 64 := by have := hs.fD; omega_arith
  have hblk : blocksOf c.bs (pushed [.r12, .lr] (ldrS s)).mem (State.addr (s.gpr c.dReg)) (s.gpr c.nReg).toNat =
      blocksOf c.bs s.mem (State.addr (s.gpr c.dReg)) (s.gpr c.nReg).toNat :=
    wrap_blocks fun i hi => (Push.fA h8).bytes (R := ⟨_, _⟩) dD fitD hi
  have hK : ∀ i < S.keyLen, (pushed [.r12, .lr] (ldrS s)).mem (State.addr (s.gpr .r0) + BitVec.ofNat 64 i) =
      s.mem (State.addr (s.gpr .r0) + BitVec.ofNat 64 i) := fun i hi =>
    (Push.fA h8).bytes (R := ⟨State.addr (s.gpr .r0), S.keyLen⟩) (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      rw [belowA, addr_sub' h8]; exact (bk8.sub_left fr8).symm)
      (by have := hs.fK; show S.keyLen ≤ 2 ^ 64; omega_arith) hi
  have hcph : S.ciphAt (pushed [.r12, .lr] (ldrS s)).mem (State.addr (s.gpr .r0)) (s.gpr .r1) =
      S.ciphAt s.mem (State.addr (s.gpr .r0)) (s.gpr .r1) := S.ciphAt_congr hK
  have hin0 := wrapS_in0 hs
  unfold Core.wrapS
  refine (WP.seq (WP.block ⟨_, ldrS_run hin0, ?_⟩)).elim fun t ⟨s', he, hq⟩ => ⟨t, s', he, hq⟩
  refine WP.frame (rs := [.r12, .lr]) (r := .r12) rfl (by simpa using h8) (by simp) ?_
  refine WP.seq (WP.mono (wrapS_call_wp hs hsc) fun g hg => ?_)
  obtain ⟨-, hwg, hspg, hfg, hcsg, hpost⟩ := hg
  refine WP.block ⟨_, ldrL_run (wrapS_lrIn h8 hwg hspg), ?_⟩
  intro ml ul hfl
  -- The return address, in the frame, which the core does not write.
  have hA4 : State.addr ((pushed [.r12, .lr] (ldrS s)).sp + BitVec.ofNat 32 4) =
      State.addr (ldrS s).sp - 8 + 4 := by
    rw [pushed_sp, Push.e8]; exact Push.hA4 h8
  have hlr : g.mem.readW (State.addr (g.sp + BitVec.ofNat 32 4)) 32 = s.gpr .lr := by
    rw [hspg, hA4, hfg.readW (r := ⟨State.addr (ldrS s).sp - 8 + 4, 4⟩) (Region.contains_self _ _) ?_ (by decide),
      Push.amem h8, Mem.readW_writeW_self32]
    · rw [ldrS_gpr s (by decide)]
    intro r hr
    have s4 : Region.Sub ⟨State.addr (ldrS s).sp - 8 + 4, 4⟩ ⟨State.addr s.sp - BitVec.ofNat 64 S.stack, S.stack⟩ :=
      fun x hx => fr8 x (Offset.sub_base (State.addr (ldrS s).sp - 8) (d := 4) (n := 4) (k := 8) (by decide) x hx)
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact bd8.sub_left s4
    · have bs8 := hs.bs; simp only [Nat.add_sub_cancel] at bs8; exact bs8.sub_left s4
    · have ha : State.addr ((ldrS s).sp - 8 - BitVec.ofNat 32 (armStack c.code)) =
          State.addr (ldrS s).sp - 8 - BitVec.ofNat 64 (armStack c.code) := by
        rw [addr_sub' (x := (ldrS s).sp - 8) ?_, Push.hA h8]
        rw [show ((ldrS s).sp - 8 : BitVec 32) = (ldrS s).sp - BitVec.ofNat 32 8 from rfl, sub_toNat' h8]
        show armStack c.code ≤ s.sp.toNat - 8
        omega_arith
      rw [belowA, pushed_sp, Push.e8, ha]
      exact Offset.disjoint_below _ (n := armStack c.code) (d := 4) (k := 4) (by omega_arith)
  have hfl' : Frame [⟨State.addr s.sp - 8, 8⟩] (ldrL g).mem ml := by
    have e := addr_sub' (x := s.sp) (k := 8) h8
    rw [show 4 * [Reg.r12, Reg.lr].length = 8 from rfl] at hfl
    rw [show (8 : Addr) = BitVec.ofNat 64 8 from rfl, ← e]; exact hfl
  refine ⟨⟨fun r hr => ?_, ?_⟩, ?_⟩ <;> dsimp only
  · have h12 : r ≠ .r12 := by rintro rfl; simp [preserved] at hr
    rw [popped_gpr h12]
    by_cases hl : r = .lr
    · subst hl; rw [ldrL, RegUpd.gpr_setReg_self, hlr]
    · rw [ldrL, RegUpd.gpr_setReg_of_ne _ _ hl, hcsg r hr hl, pushed_gpr, ldrS_gpr s h12]
  · rw [popped_sp]; show g.sp + BitVec.ofNat 32 8 = s.sp
    rw [hspg, pushed_sp, Push.e8]; exact BitVec.sub_add_cancel _ _
  · have e := S.post_ofS hsc _ _ pre₀ hpost
    simp only [wrapS_e0 (show Reg.r0 ≠ .r12 by decide) (by decide), wrapS_e0 hd.1 hd.2.1, wrapS_e0 hn.1 hn.2.1,
      wrapS_e0 (show Reg.r1 ≠ .r12 by decide) (by decide), State.withRegions_mem, State.callEntry_mem, hblk,
      hcph] at e
    show blocksOf c.bs ml _ _ = _
    rw [wrap_blocks fun i hi => hfl'.bytes (R := ⟨_, _⟩) (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr; exact (bd8.sub_left fr8).symm) fitD hi]
    rw [ldrL, RegUpd.mem_setReg]
    exact e

theorem wrapS_ct (hsc : c.stackScratch ≠ 0) :
    ConstantTime isa (wrapSContract S).pre (wrapSContract S).pub c.wrapS := by
  unfold Core.wrapS
  refine RelCT.constantTime (Q := fun _ _ => True) ?_
  refine RelCT.mono (P := fun a b => ∃ σ₁ σ₂, ((wrapSContract S).pre σ₁ ∧ (wrapSContract S).pre σ₂ ∧
      (wrapSContract S).pub σ₁ σ₂) ∧ a = σ₁ ∧ b = σ₂) ?_
    (fun a b hab => ⟨a, b, hab, rfl, rfl⟩) (fun _ _ h => h)
  refine RelCT.exists_ fun σ₁ => RelCT.exists_ fun σ₂ => ?_
  by_cases hP0 : (wrapSContract S).pre σ₁ ∧ (wrapSContract S).pre σ₂ ∧ (wrapSContract S).pub σ₁ σ₂
  swap
  · exact RelCT.of_false fun a b hab => hP0 hab.1
  obtain ⟨h₁, h₂, hp⟩ := hP0
  obtain ⟨psp, p0, p1, p2, p3, pa, psy⟩ := hp
  have h8₁ := wrapS_sp8 h₁ hsc
  have h8₂ := wrapS_sp8 h₂ hsc
  refine RelCT.mono (P := fun a b => a = σ₁ ∧ b = σ₂) ?_ (fun a b hab => hab.2) (fun _ _ h => h)
  -- `ldr r12, [sp]`.
  refine RelCT.seq (R := fun a b => a = ldrS σ₁ ∧ b = ldrS σ₂) (RelCT.block_of fun a b hab => ?_) ?_
  · obtain ⟨rfl, rfl⟩ := hab
    refine ⟨_, _, _, ldrS_run (wrapS_in0 h₁), ?_, rfl, rfl⟩
    rw [ldrS_run (wrapS_in0 h₂), psp]
  refine RelCT.frame (fun a b hab => by obtain ⟨rfl, rfl⟩ := hab; exact psp) ?_
  refine RelCT.mono (P := fun a b => a = pushed [.r12, .lr] (ldrS σ₁) ∧ b = pushed [.r12, .lr] (ldrS σ₂)) ?_
    (fun a b hab => ?_) (fun _ _ h => h)
  swap
  · obtain ⟨_, _, ⟨rfl, rfl⟩, e₁, e₂⟩ := hab
    exact ⟨Argon2.Arm.push_eq rfl e₁, Argon2.Arm.push_eq rfl e₂⟩
  -- The call.
  have hdn : σ₂.gpr c.dReg = σ₁.gpr c.dReg ∧ σ₂.gpr c.nReg = σ₁.gpr c.nReg := by
    unfold Core.dReg Core.nReg
    cases hr : c.rounds
    · exact ⟨p1.symm, p2.symm⟩
    · exact ⟨p2.symm, (p3 (by simp [Core.r3Pub, hr])).symm⟩
  have hrdS : rdS S σ₂ = rdS S σ₁ := by
    simp only [rdS, Push.argR, p0, psp, tabRegs_congr (K := S.consts) (fun x hx => (psy x hx).symm)]
  have hwrS : wrS c σ₂ = wrS c σ₁ := by simp only [wrS, hdn.1, hdn.2, pa]
  have pre₂ := wrapS_ecbPreS h₂ hsc
  rw [hrdS, hwrS] at pre₂
  have cov₂ := wrapS_cov h₂ hsc
  rw [hrdS, hwrS] at cov₂
  refine RelCT.seq (R := fun g₁ g₂ => AfterCallS S σ₁ g₁ ∧ AfterCallS S σ₂ g₂) ?_ ?_
  · refine RelCT.mono (RelCT.wp (F₁ := AfterCallS S σ₁) (F₂ := AfterCallS S σ₂)
      (RelCT.call S.correct S.ct (rdS S σ₁) (wrS c σ₁) fun a b hab => ?_) fun a b hab => ?_)
      (fun _ _ h => h) (fun _ _ h => h.2)
    · obtain ⟨rfl, rfl⟩ := hab
      refine ⟨S.pre_ofS hsc _ (wrapS_ecbPreS h₁ hsc), S.pre_ofS hsc _ pre₂, ?_, (wrapS_cov h₁ hsc).1,
        (wrapS_cov h₁ hsc).2, cov₂.1, cov₂.2⟩
      refine S.pub_ofS hsc _ _ ?_ ?_ ?_ ?_ (fun h => ?_) ?_ (fun x hx => psy x hx)
      · show (ldrS σ₁).sp - BitVec.ofNat 32 (4 * [Reg.r12, Reg.lr].length) =
          (ldrS σ₂).sp - BitVec.ofNat 32 (4 * [Reg.r12, Reg.lr].length)
        show σ₁.sp - _ = σ₂.sp - _; rw [psp]
      · rw [wrapS_e0 (by decide) (by decide), wrapS_e0 (by decide) (by decide), p0]
      · rw [wrapS_e0 (by decide) (by decide), wrapS_e0 (by decide) (by decide), p1]
      · rw [wrapS_e0 (by decide) (by decide), wrapS_e0 (by decide) (by decide), p2]
      · rw [wrapS_e0 (by decide) (by decide), wrapS_e0 (by decide) (by decide), p3 h]
      · rw [Push.arg0 h8₁, Push.arg0 h8₂, ldrS_r12, ldrS_r12, pa]
    · obtain ⟨rfl, rfl⟩ := hab
      exact ⟨wrapS_call_wp h₁ hsc, wrapS_call_wp h₂ hsc⟩
  -- `ldr lr, [sp, #4]`.
  · refine RelCT.block_of fun g₁ g₂ hg => ?_
    obtain ⟨⟨_, hw₁, e₁, _⟩, ⟨_, hw₂, e₂, _⟩⟩ := hg
    have hg : g₁.sp = g₂.sp := by
      rw [e₁, e₂, pushed_sp, pushed_sp]
      show σ₁.sp - BitVec.ofNat 32 (4 * [Reg.r12, Reg.lr].length) = σ₂.sp - BitVec.ofNat 32 (4 * [Reg.r12, Reg.lr].length)
      rw [psp]
    refine ⟨_, ldrL g₂, _, ldrL_run (wrapS_lrIn h8₁ hw₁ e₁), ?_, trivial⟩
    rw [hg]; exact ldrL_run (wrapS_lrIn h8₂ hw₂ e₂)

/-- `c.wrapS` meets any contract that `wrapSContract S` implies. -/
theorem wrapS_verified (hsc : c.stackScratch ≠ 0) {k : Contract isa} (hk : (wrapSContract S).Implies k) :
    Verified Arm.target c.wrapS k :=
  Verified.of_correct (wrapS_correct S hsc) (wrapS_ct S hsc) hk

end

end VG.Proof.Modes.Arm
