module

public import VerifiedGarbage.Proof.Gcm.X86_64.Stitch.Enc
public import VerifiedGarbage.Proof.Gcm.X86_64.StitchR.SetupFin
import VerifiedGarbage.Proof.Gcm.Split
import VerifiedGarbage.Proof.Gcm.StreamTo
public import VerifiedGarbage.Proof.Gcm.Ctr
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.X86_64.Taint
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Aes.X86_64.CodeLit
import VerifiedGarbage.Proof.Framework.Contract

/-!
# The 256-bit loop in one pass over a source and then in place

Untrusted: everything here is checked by Lean. `StitchR.encN` runs the
out-of-place loop over the `nb` blocks at `src` (`StitchTo`, from a state
`s₀` meeting `SPreTo`), then the in-place loop (`Stitch`) over the blocks at
`dst` after them, `N` in all, as one loop: the in-place one goes on from the
group the out-of-place one encrypted last.

The in-place loop's lemmas are about a state `s₀'` it starts from; here that
is `nState s₀ N`: `s₀` with the data at `dst` (`r8`), `N` blocks (`r9`), and
the memory `nMem s₀` in which `dst` holds the plaintext at `src` in place of
its first `nb` blocks. Its key schedule, counter block, hash subkey and
`Y` are `s₀`'s (`sch_nState`, `cb_nState`, `hk_nState`, `y₀_nState`), and
its data is the plaintext at `src` and then the blocks at `dst` after it
(`blk_nState`). What the one loop needs and what it leaves are `NPre` and
`NPost`.
-/

@[expose] public section

namespace VG.Proof.Gcm.X86_64.StitchR

open VG VG.X86_64
open VG.Proof.Gcm.X86_64.Stitch (SPre SPreTo EPost CtxMode sp op sR oR nb nr kp cp yp pp cb ciph sch hk y₀ dp
  dR pR cR yR kR bAddr blk ctb EInv AInv loopE_from_ok final_ok)
open VG.Proof.Gcm.X86_64.Stitch renaming sch_frame → sch_frame'
open VG.Proof.Gcm.X86_64.StitchTo (EInvTo AInvTo)
open VG.Proof.Gcm.X86_64.StitchZTo (dst sAddr pblk ctbT oAddr)
open VG.Proof.Gcm.X86_64.Pclmul (toNat_ofNat_lt)
open VG.Spec.Gcm (Block blockAt blocksAt ghashFrom inc32)

section
variable (s₀ : State) (N : Nat)

/-- The output of `N` blocks. -/
abbrev nR : Region := ⟨op s₀, 16 * N⟩

/-- `s₀`'s memory with the plaintext at `src` in place of the first `nb`
blocks at `dst`. -/
def nMem : Mem := fun a =>
  if (a - op s₀).toNat < 16 * nb s₀ then s₀.mem (sp s₀ + (a - op s₀)) else s₀.mem a

/-- The state the in-place loop goes on as if from: the data at `dst`, `N`
blocks of it, in `nMem s₀`. -/
def nState : State := { (s₀.setReg .r8 (op s₀)).setReg .r9 (BitVec.ofNat 64 N) with mem := nMem s₀ }

end

/-- What `encN` needs besides `SPreTo`: `N` blocks at `dst`, a multiple of 16
from `nb` on, with `dst` in `rbx` and `N - nb` in `rbp`, and the output's
regions for all of them. -/
structure NPre (M : CtxMode) (s₀ : State) (N : Nat) : Prop where
  le : nb s₀ ≤ N
  m16 : N % 16 = 0
  rbx : s₀.gpr .rbx = op s₀
  rbp : s₀.gpr .rbp = BitVec.ofNat 64 (N - nb s₀)
  o_in : InRegions s₀.wr (op s₀) (16 * N)
  k_o : (⟨kp s₀, M.len⟩ : Region).Disjoint (nR s₀ N)
  o_c : (nR s₀ N).Disjoint (cR s₀)
  o_y : (nR s₀ N).Disjoint (yR s₀)
  o_p : (nR s₀ N).Disjoint (pR s₀)
  wrap : (op s₀).toNat + 16 * N ≤ 2 ^ 64

/-- What `encN` leaves: the `N` blocks, the plaintext at `src` and then the
blocks at `dst` after it, encrypted at `dst`, the counter advanced, `Y`
continued over the ciphertext, nothing else written but the working space. -/
structure NPost (s₀ : State) (N : Nat) (s : State) : Prop where
  data : blocksAt s.mem (op s₀) N = Spec.Gcm.ctr32 (ciph s₀) (cb s₀)
    (blocksAt s₀.mem (sp s₀) (nb s₀) ++ blocksAt s₀.mem (oAddr s₀ (nb s₀)) (N - nb s₀))
  ctr : blockAt s.mem (cp s₀) = Nat.repeat inc32 N (cb s₀)
  y : blockAt s.mem (yp s₀) = ghashFrom (hk s₀) (y₀ s₀) (blocksAt s.mem (op s₀) N)
  frame : Frame [cR s₀, yR s₀, nR s₀ N, pR s₀] s₀.mem s.mem
  gpr : ∀ r, r ≠ .rax → r ≠ .rdx → r ≠ .r8 → r ≠ .r9 → r ≠ .r10 → s.gpr r = s₀.gpr r
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr

/-! ## The memory -/

/-- `nMem s₀` is `s₀`'s memory outside the first `nb` blocks at `dst`. -/
theorem nMem_frame (s₀ : State) : Frame [oR s₀] s₀.mem (nMem s₀) := fun x hx => by
  have h := hx (oR s₀) List.mem_cons_self
  simp only [Region.Contains] at h
  simp only [nMem, show ¬ (x - op s₀).toNat < 16 * nb s₀ by omega_using [h], ite_false]

theorem toNat_oAddr_sub {s₀ : State} (hw : (op s₀).toNat + 16 * nb s₀ ≤ 2 ^ 64) {k i : Nat} (hk : k < nb s₀)
    (hi : i < 16) : (oAddr s₀ k + BitVec.ofNat 64 i - op s₀).toNat = 16 * k + i := by
  rw [BitVec.add_assoc, Offset.add_sub_cancel_left, ← BitVec.ofNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega_using [hw, hk, hi])]

/-- The first `nb` blocks at `dst` in `nMem s₀` are the plaintext's. -/
theorem blockAt_nMem_lo {s₀ : State} (hw : (op s₀).toNat + 16 * nb s₀ ≤ 2 ^ 64) {k : Nat} (hk : k < nb s₀) :
    blockAt (nMem s₀) (oAddr s₀ k) = pblk s₀ k := by
  simp only [pblk, blockAt, Spec.Aes.bytesAt]
  congr 1
  refine List.map_congr_left fun i hi => ?_
  have hi' : i < 16 := List.mem_range.mp hi
  simp only [nMem, toNat_oAddr_sub hw hk hi', show 16 * k + i < 16 * nb s₀ by omega_using [hk, hi'], ite_true]
  rw [BitVec.add_assoc, Offset.add_sub_cancel_left, ← BitVec.add_assoc]

/-- The blocks at `dst` after them are `s₀`'s. -/
theorem blockAt_nMem_hi {s₀ : State} {N : Nat} (hwN : (op s₀).toNat + 16 * N ≤ 2 ^ 64) {k : Nat}
    (hk : nb s₀ ≤ k) (hkN : k < N) : blockAt (nMem s₀) (oAddr s₀ k) = blockAt s₀.mem (oAddr s₀ k) :=
  VG.Proof.Aes.X86_64.AesNi.blockAt_frame (nMem_frame s₀) fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr
    exact Offset.disjoint_base _ (by omega_using [hk]) (by omega_using [hwN, hkN])

/-! ## The in-place view -/

section
variable {s₀ : State} {N : Nat}

theorem nState_gpr {r : Reg} (h8 : r ≠ .r8) (h9 : r ≠ .r9) : (nState s₀ N).gpr r = s₀.gpr r := by
  simp [nState, State.setReg, h8, h9]

theorem nState_r8 : (nState s₀ N).gpr .r8 = op s₀ := by simp [nState, State.setReg]
theorem nState_r9 : (nState s₀ N).gpr .r9 = BitVec.ofNat 64 N := by simp [nState, State.setReg]
theorem nState_mem : (nState s₀ N).mem = nMem s₀ := rfl
theorem nState_rd : (nState s₀ N).rd = s₀.rd := rfl
theorem nState_wr : (nState s₀ N).wr = s₀.wr := rfl

theorem nb_nState (h : N < 2 ^ 64) : nb (nState s₀ N) = N := by
  simp only [nb, nState_r9, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

/-- The memory of `nState s₀ N` against `s₀`'s, as the in-place view of the
out-of-place start sees it. -/
theorem nMem_frameD (s₀ : State) : Frame [dR (dst s₀), pR (dst s₀)] s₀.mem (nMem s₀) :=
  (nMem_frame s₀).mono fun r hr => by simp at hr ⊢; exact Or.inl hr

variable {M : CtxMode} (hp : SPreTo M s₀)
include hp

theorem sch_nState : sch (nState s₀ N) = sch s₀ := by
  have := sch_frame' hp.toD (nMem_frameD s₀)
  simpa only [sch, nr, kp, nState_mem, nState_gpr (r := .rdi) (by decide) (by decide),
    nState_gpr (r := .rsi) (by decide) (by decide), StitchZTo.dst_gpr_ne s₀ (r := .rdi) (by decide),
    StitchZTo.dst_gpr_ne s₀ (r := .rsi) (by decide), StitchZTo.dst_mem] using this

theorem ciph_nState : ciph (nState s₀ N) = ciph s₀ := by
  simp only [ciph, sch_nState hp, nr, nState_gpr (r := .rsi) (by decide) (by decide)]

theorem cb_nState : cb (nState s₀ N) = cb s₀ := by
  have hw := hp.wrap_o
  simp only [cb, cp, nState_mem, nState_gpr (r := .rdx) (by decide) (by decide)]
  exact VG.Proof.Aes.X86_64.AesNi.blockAt_frame (nMem_frame s₀) fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr; exact hp.o_c.symm

theorem hk_nState : hk (nState s₀ N) = hk s₀ := by
  have hw := hp.wrap_k
  have hge := M.ge
  simp only [hk, kp, nState_mem, nState_gpr (r := .rdi) (by decide) (by decide)]
  exact VG.Proof.Aes.X86_64.AesNi.blockAt_frame (nMem_frame s₀) fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr
    exact hp.k_o.sub_left (Offset.sub_base _ (by omega))

theorem y₀_nState : y₀ (nState s₀ N) = y₀ s₀ := by
  simp only [y₀, yp, nState_mem, nState_gpr (r := .rcx) (by decide) (by decide)]
  exact VG.Proof.Aes.X86_64.AesNi.blockAt_frame (nMem_frame s₀) fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr; exact hp.o_y.symm

/-- Block `k` of `nState s₀ N`'s data: the plaintext's, and then `s₀`'s at
`dst`. -/
theorem blk_nState (hwN : (op s₀).toNat + 16 * N ≤ 2 ^ 64) {k : Nat} (hk : k < N) :
    blk (nState s₀ N) k = if k < nb s₀ then pblk s₀ k else blockAt s₀.mem (oAddr s₀ k) := by
  simp only [blk, bAddr, dp, nState_r8, nState_mem]
  split
  · exact blockAt_nMem_lo hp.wrap_o (by omega_arith)
  · exact blockAt_nMem_hi hwN (by omega_arith) hk

theorem ctb_nState (hwN : (op s₀).toNat + 16 * N ≤ 2 ^ 64) {k : Nat} (hk : k < nb s₀) (hkN : k < N) :
    ctb (nState s₀ N) k = ctbT s₀ k := by
  simp only [ctb, blk_nState hp hwN hkN, hk, ite_true, ciph_nState hp, cb_nState hp]

end

end VG.Proof.Gcm.X86_64.StitchR
