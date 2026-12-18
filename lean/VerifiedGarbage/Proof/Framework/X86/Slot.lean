module

public import VerifiedGarbage.Proof.Framework.X86.Call
import VerifiedGarbage.Proof.Framework.AddrArith

/-! # Stack below the return address

A callee that uses `n` bytes of stack below its return address (a `symPush`
frame for a table's address, `n = 4`) writes them, so its caller must not
keep anything it reads or writes there: `SlotFree n s`, which a contract adds
to its precondition with `withSlot`. With `n = 0` it always holds.

`symFrameTo_ok` runs the frame `symPush d name`, `pop ecx`, for any
destination `d` (`SymFrame.lean` has the frame into `eax`). -/

@[expose] public section

namespace VG.X86
open VG

/-- The `n` bytes below `esp` are on the stack and clear of the regions the
state may read or write. -/
def SlotFree (n : Nat) (s : State) : Prop :=
  n ≤ (s.gpr .esp).toNat ∧ ∀ r ∈ s.rd ++ s.wr, (below (s.gpr .esp) n).Disjoint r

/-- The contract `k`, whose caller also leaves the `n` bytes below the return
address clear (`SlotFree`). -/
abbrev withSlot (k : Contract isa) (n : Nat) : Contract isa :=
  { k with pre := fun s => k.pre s ∧ SlotFree n s }

theorem slotFree_zero (s : State) : SlotFree 0 s :=
  ⟨Nat.zero_le _, fun _ _ _ h => absurd h (Nat.not_succ_le_zero _)⟩

/-- The state after the frame's push into `d`. -/
def symPushedTo (d : Reg) (name : String) (s : State) : State :=
  let pc := s.unknowns 0
  let delta := s.syms name - pc
  let t := arithFlags s (s.syms name) (2^32 ≤ pc.toNat + delta.toNat)
    (addOverflow pc delta (s.syms name))
  { (t.setReg .esp (s.gpr .esp - 4)).setReg d (s.syms name) with
    mem := s.mem.writeW ((s.gpr .esp - 4).setWidth 64) (s.unknowns 0)
    unknowns := fun n => s.unknowns (n+1)
    wr := below (s.gpr .esp) 4 :: s.wr }

/-- The saved EIP is discarded into ECX, leaving the static's address in `d`;
the frame's word is then lost (`lose`). -/
def symPoppedTo (d : Reg) (name : String) (s : State) : State :=
  { popReg (symPushedTo d name s) .ecx 1 with
    wr := s.wr
    mem := lose (symPushedTo d name s).mem (((symPushedTo d name s).gpr .esp).setWidth 64) 4
      (symPushedTo d name s).unknowns
    unknowns := fun n => (symPushedTo d name s).unknowns (n + 2) }

/-- The address in `d`, the other registers but `ecx` kept, and the four
bytes below `esp` written. -/
structure SymAddrPostTo (d : Reg) (name : String) (s t : State) : Prop where
  addr : t.gpr d = s.syms name
  gpr : ∀ r, r ≠ d → r ≠ .ecx → t.gpr r = s.gpr r
  xmm : t.xmm = s.xmm
  rd : t.rd = s.rd
  wr : t.wr = s.wr
  frame : Frame [below (s.gpr .esp) 4] s.mem t.mem
  syms : t.syms = s.syms

theorem symFrameTo_ok (d : Reg) (hd : d ≠ .esp) (hc : d ≠ .ecx) (name : String) (s : State)
    (hsp : 4 ≤ (s.gpr .esp).toNat) :
    WP isa (.frame (.symPush d name) (.block []) (.pop .ecx 1)) s (SymAddrPostTo d name s) := by
  have hp : isa.push (.symPush d name) s = some (symPushedTo d name s) := by
    simp [isa, push, symPushedTo, hsp, hd, below]
  have hq : isa.pop (.pop .ecx 1) (symPushedTo d name s) (symPushedTo d name s) =
      some (symPoppedTo d name s) := by
    simp [isa, pop, symPushedTo, symPoppedTo, State.setReg, arithFlags, below, Ne.symm hd]
  refine ⟨_, _, Exec.frame hp (Exec.block rfl) hq, ⟨?_, ?_, ?_, rfl, rfl, ?_, rfl⟩⟩
  · simp [symPoppedTo, popReg, symPushedTo, State.setReg, arithFlags, hc, hd, Ne.symm hd]
  · intro r hr hr'
    by_cases h : r = .esp
    · subst r
      simp [symPoppedTo, popReg, symPushedTo, State.setReg, State.setFlags, arithFlags,
        BitVec.sub_add_cancel, Ne.symm hd]
    · simp [symPoppedTo, popReg, symPushedTo, State.setReg, State.setFlags, arithFlags, hr, hr', h]
  · simp [symPoppedTo, popReg, symPushedTo, State.setReg, State.setFlags, arithFlags]
  · have f₀ : Frame [below (s.gpr .esp) 4] s.mem (symPushedTo d name s).mem :=
      Frame.writeW (Frame.refl _ _) (List.mem_singleton_self _) _ (below_top (Nat.le_refl 4) hsp (by decide))
    refine f₀.trans ?_
    have e : ((symPushedTo d name s).gpr .esp).setWidth 64 = (below (s.gpr .esp) 4).base := by
      simp [symPushedTo, State.setReg, arithFlags, below, Ne.symm hd]
    show Frame _ (symPushedTo d name s).mem (lose (symPushedTo d name s).mem _ 4 _)
    rw [e]
    exact lose_frame _ _ _ _

end VG.X86
