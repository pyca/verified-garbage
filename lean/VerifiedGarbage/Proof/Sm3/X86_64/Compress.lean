module

import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Framework.X86_64.Reduce
import VerifiedGarbage.Proof.Framework.X86_64.StartTaint
import VerifiedGarbage.Proof.Framework.X86_64.Taint
public import VerifiedGarbage.Proof.Sm3.Spec
public import VerifiedGarbage.Impl.Sm3.X86_64
import VerifiedGarbage.Proof.Framework.Offset
public import VerifiedGarbage.Proof.Framework.X86_64.Abi
public import VerifiedGarbage.Proof.Framework.X86_64.Spill
import VerifiedGarbage.Proof.Framework.X86_64.Bswap
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Sm3.X86_64.Lit
import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.Framework.X86_64.Exec
meta import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
meta import VerifiedGarbage.Proof.Framework.X86_64.StartTaint
meta import VerifiedGarbage.Proof.Framework.X86_64.Taint
meta import VerifiedGarbage.Proof.Sm3.Spec
meta import VerifiedGarbage.Impl.Sm3.X86_64
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.X86_64.Abi
meta import VerifiedGarbage.Proof.Framework.X86_64.Spill
meta import VerifiedGarbage.Proof.Framework.X86_64.Bswap
meta import VerifiedGarbage.Proof.Framework.AddrArith
meta import VerifiedGarbage.Proof.Sm3.X86_64.Lit
meta import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.Framework.X86_64.Reduce
public import VerifiedGarbage.Spec.Sm3
public import VerifiedGarbage.TCB.Artifact
public import VerifiedGarbage.TCB.X86_64.Isa
meta import VerifiedGarbage.Spec.Sm3
meta import VerifiedGarbage.TCB.Artifact
meta import VerifiedGarbage.TCB.X86_64.Isa

/-! ### `Sm3.X86_64.Contract`, which this module and modules that import it used -/

section

/-!
# SM3: the x86-64 contracts

The contracts the proofs are written against; the artifacts are emitted with
the shared contracts of `Spec/`, which imply these (`Contract.Implies`). The
contracts of the x86-64 implementations of the compression function and the
streaming interface, in terms of `Spec/Sm3.lean`.
-/

@[expose] public section

namespace VG.Proof.Sm3

open Spec.Sm3

open X86_64 in
/-- x86-64 contract for
`vg_sm3_compress(state: *mut [u32; 8], blocks: *const [u8; 64], n: usize, scratch: *mut [u64; 72])`:
updates the hash value at `state` with the `n` 64-byte blocks at `blocks`.

The code may read `blocks` (`64 * n` bytes) and read and write `state`
(32 bytes) and `scratch` (112 bytes, whose contents on exit are unspecified).
These may not overlap each other, nor the return address on the stack.
The pointers and `n` are public; the hash value and the blocks are secret. -/
def compressX86_64 : Contract X86_64.isa where
  pre s :=
    let state : Region := ⟨s.gpr .rdi, 32⟩
    let blocks : Region := ⟨s.gpr .rsi, 64 * (s.gpr .rdx).toNat⟩
    let scratch : Region := ⟨s.gpr .rcx, 112⟩
    let ret : Region := ⟨s.gpr .rsp, 8⟩
    s.rd = [blocks] ∧ s.wr = [state, scratch] ∧
    state.Disjoint scratch ∧ blocks.Disjoint state ∧ blocks.Disjoint scratch ∧
    ret.Disjoint state ∧ ret.Disjoint scratch
  post s s' :=
    stateAt s'.mem (s.gpr .rdi) =
      compressBlocks (stateAt s.mem (s.gpr .rdi)) s.mem (s.gpr .rsi) (s.gpr .rdx).toNat
  pub s₁ s₂ :=
    s₁.gpr .rdi = s₂.gpr .rdi ∧ s₁.gpr .rsi = s₂.gpr .rsi ∧
    s₁.gpr .rdx = s₂.gpr .rdx ∧ s₁.gpr .rcx = s₂.gpr .rcx

open X86_64 in
/-- x86-64 contract for `vg_sm3_init(state: *mut [u8; 96])`: makes the
streaming state at `state` represent the empty message.

The code may write `state` (96 bytes), which may not overlap the return
address on the stack. The pointer is public. -/
def initX86_64 : Contract X86_64.isa where
  pre s :=
    let state : Region := ⟨s.gpr .rdi, 96⟩
    let ret : Region := ⟨s.gpr .rsp, 8⟩
    s.rd = [] ∧ s.wr = [state] ∧ ret.Disjoint state
  post s s' := Repr s'.mem (s.gpr .rdi) []
  pub s₁ s₂ := s₁.gpr .rdi = s₂.gpr .rdi

open X86_64 in
/-- x86-64 contract for `update(state = rdi, count = rsi, data = rdx, len =
rcx, scratch = r8)`, `vg_sm3_update` with its working space (160 bytes) passed
in `scratch`: if the streaming state at `state` represents a message `m` of
`count` bytes (modulo 2⁶⁴), then afterwards it represents `m` followed by the
`len` bytes at `data`.

The code may read `data` (`len` bytes) and read and write `state` (96
bytes) and `scratch` (whose contents on exit are unspecified). These may not
overlap each other, nor the return address on the stack, nor the 8 bytes
below it (where the call of `vg_sm3_compress` stores its return address).
The pointers, `count` and `len` are public; the state and the data are
secret. -/
def updateX86_64 : Contract X86_64.isa where
  pre s :=
    let state : Region := ⟨s.gpr .rdi, 96⟩
    let data : Region := ⟨s.gpr .rdx, (s.gpr .rcx).toNat⟩
    let scratch : Region := ⟨s.gpr .r8, 160⟩
    let ret : Region := ⟨s.gpr .rsp, 8⟩
    let stack : Region := ⟨s.gpr .rsp - 8, 8⟩
    s.rd = [data] ∧ s.wr = [state, scratch] ∧
    state.Disjoint scratch ∧ data.Disjoint state ∧ data.Disjoint scratch ∧
    ret.Disjoint state ∧ ret.Disjoint scratch ∧
    stack.Disjoint state ∧ stack.Disjoint data ∧ stack.Disjoint scratch
  post s s' := ∀ m, Repr s.mem (s.gpr .rdi) m → s.gpr .rsi = BitVec.ofNat 64 m.length →
    Repr s'.mem (s.gpr .rdi) (m ++ bytesAt s.mem (s.gpr .rdx) (s.gpr .rcx).toNat)
  pub s₁ s₂ :=
    s₁.gpr .rdi = s₂.gpr .rdi ∧ s₁.gpr .rsi = s₂.gpr .rsi ∧ s₁.gpr .rdx = s₂.gpr .rdx ∧
    s₁.gpr .rcx = s₂.gpr .rcx ∧ s₁.gpr .r8 = s₂.gpr .r8 ∧ s₁.gpr .rsp = s₂.gpr .rsp

open X86_64 in
/-- x86-64 contract for `finalize(state = rdi, count = rsi, out = rdx,
scratch = rcx)`, `vg_sm3_finalize` with its working space (160 bytes) passed
in `scratch`: if the streaming state at `state` represents a message `m` of
`count` bytes (modulo 2⁶⁴), writes the SM3 hash value of `m` to `out`.

The code may read and write `state` (96 bytes, whose contents on exit are
unspecified), `out` (32 bytes) and `scratch` (whose contents on exit are
unspecified). These may not overlap each other, nor the return address on
the stack, nor the 8 bytes below it (where the call of `vg_sm3_compress`
stores its return address). The pointers and `count` are public; the state
is secret. -/
def finalizeX86_64 : Contract X86_64.isa where
  pre s :=
    let state : Region := ⟨s.gpr .rdi, 96⟩
    let out : Region := ⟨s.gpr .rdx, 32⟩
    let scratch : Region := ⟨s.gpr .rcx, 160⟩
    let ret : Region := ⟨s.gpr .rsp, 8⟩
    let stack : Region := ⟨s.gpr .rsp - 8, 8⟩
    s.rd = [] ∧ s.wr = [state, out, scratch] ∧
    state.Disjoint out ∧ state.Disjoint scratch ∧ out.Disjoint scratch ∧
    ret.Disjoint state ∧ ret.Disjoint out ∧ ret.Disjoint scratch ∧
    stack.Disjoint state ∧ stack.Disjoint out ∧ stack.Disjoint scratch
  post s s' := ∀ m, Repr s.mem (s.gpr .rdi) m → s.gpr .rsi = BitVec.ofNat 64 m.length →
    bytesAt s'.mem (s.gpr .rdx) 32 = Spec.Sm3.hash m
  pub s₁ s₂ :=
    s₁.gpr .rdi = s₂.gpr .rdi ∧ s₁.gpr .rsi = s₂.gpr .rsi ∧ s₁.gpr .rdx = s₂.gpr .rdx ∧
    s₁.gpr .rcx = s₂.gpr .rcx ∧ s₁.gpr .rsp = s₂.gpr .rsp

end VG.Proof.Sm3

end

end

/-!
# SM3 compression function on x86-64: the message expansion and the iterations
-/

@[expose] public section

namespace VG.Proof.Sm3.X86_64

open VG VG.X86_64 VG.Impl.Sm3.X86_64
open VG.Spec.Sm3 (HashValue Word Block W p0 p1 ff gg)

/-- The registers `v` are in the registers of iteration `t`. -/
def Vars (t : Nat) (s : State) (v : HashValue) : Prop :=
  s.gpr (var t 0) = v[0].setWidth 64 ∧ s.gpr (var t 1) = v[1].setWidth 64 ∧
  s.gpr (var t 2) = v[2].setWidth 64 ∧ s.gpr (var t 3) = v[3].setWidth 64 ∧
  s.gpr (var t 4) = v[4].setWidth 64 ∧ s.gpr (var t 5) = v[5].setWidth 64 ∧
  s.gpr (var t 6) = v[6].setWidth 64 ∧ s.gpr (var t 7) = v[7].setWidth 64

/-- The registers that hold pointers and the count, and `rsp`: never written by the iterations. -/
def pubRegs : List Reg := [.rdi, .rsi, .rcx, .rsp, .rbp]

/-- `A … D` move one register along each iteration, and so do `E … H`:
the new `A` and `E` are written over `D` and `H`. -/
theorem var_succ (t : Nat) :
    var (t + 1) 0 = var t 3 ∧ var (t + 1) 1 = var t 0 ∧ var (t + 1) 2 = var t 1 ∧
    var (t + 1) 3 = var t 2 ∧ var (t + 1) 4 = var t 7 ∧ var (t + 1) 5 = var t 4 ∧
    var (t + 1) 6 = var t 5 ∧ var (t + 1) 7 = var t 6 := by
  simp only [var]
  rw [show (t + 1) % 4 = (t % 4 + 1) % 4 by omega_using []]
  have := Nat.mod_lt t (show 4 > 0 by decide)
  generalize t % 4 = c at *
  revert this; revert c; decide

/-! The registers an iteration reads are not those it writes after them
(`T0`, `T1`, `B`, `D`, `F`, `H`). In parts: `decide` cannot synthesize the
instance of one long conjunction. -/

theorem round_ne0 (t : Nat) :
    ¬var t 0 = .r13 ∧ ¬var t 0 = .r14 ∧ ¬var t 1 = .r13 ∧ ¬var t 1 = .r14 ∧
      ¬var t 2 = .r13 ∧ ¬var t 2 = .r14 ∧ ¬var t 3 = .r13 ∧ ¬var t 3 = .r14 ∧
      ¬var t 4 = .r13 ∧ ¬var t 4 = .r14 ∧ ¬var t 5 = .r13 ∧ ¬var t 5 = .r14 := by
  simp only [var]
  have := Nat.mod_lt t (show 4 > 0 by decide)
  generalize t % 4 = c at *
  revert this; revert c; decide

theorem round_ne1 (t : Nat) :
    ¬var t 6 = .r13 ∧ ¬var t 6 = .r14 ∧ ¬var t 7 = .r13 ∧ ¬var t 7 = .r14 ∧
      ¬Reg.r13 = var t 1 ∧ ¬Reg.r13 = var t 3 ∧ ¬Reg.r13 = var t 5 ∧ ¬Reg.r13 = var t 7 ∧
      ¬Reg.r14 = var t 1 ∧ ¬Reg.r14 = var t 3 ∧ ¬Reg.r14 = var t 5 ∧ ¬Reg.r14 = var t 7 := by
  simp only [var]
  have := Nat.mod_lt t (show 4 > 0 by decide)
  generalize t % 4 = c at *
  revert this; revert c; decide

theorem round_ne2 (t : Nat) :
    ¬Reg.rcx = var t 1 ∧ ¬Reg.rcx = var t 3 ∧ ¬Reg.rcx = var t 5 ∧ ¬Reg.rcx = var t 7 ∧
      ¬Reg.rdi = var t 1 ∧ ¬Reg.rdi = var t 3 ∧ ¬Reg.rdi = var t 5 ∧ ¬Reg.rdi = var t 7 ∧
      ¬Reg.rsi = var t 1 ∧ ¬Reg.rsi = var t 3 ∧ ¬Reg.rsi = var t 5 ∧ ¬Reg.rsi = var t 7 := by
  simp only [var]
  have := Nat.mod_lt t (show 4 > 0 by decide)
  generalize t % 4 = c at *
  revert this; revert c; decide

theorem round_ne3 (t : Nat) :
    ¬Reg.rbp = var t 1 ∧ ¬Reg.rbp = var t 3 ∧ ¬Reg.rbp = var t 5 ∧ ¬Reg.rbp = var t 7 ∧
      ¬Reg.rsp = var t 1 ∧ ¬Reg.rsp = var t 3 ∧ ¬Reg.rsp = var t 5 ∧ ¬Reg.rsp = var t 7 ∧
      ¬var t 0 = var t 1 ∧ ¬var t 0 = var t 3 ∧ ¬var t 0 = var t 5 ∧ ¬var t 0 = var t 7 := by
  simp only [var]
  have := Nat.mod_lt t (show 4 > 0 by decide)
  generalize t % 4 = c at *
  revert this; revert c; decide

theorem round_ne4 (t : Nat) :
    ¬var t 1 = var t 3 ∧ ¬var t 1 = var t 5 ∧ ¬var t 1 = var t 7 ∧ ¬var t 2 = var t 1 ∧
      ¬var t 2 = var t 3 ∧ ¬var t 2 = var t 5 ∧ ¬var t 2 = var t 7 ∧ ¬var t 3 = var t 1 ∧
      ¬var t 3 = var t 5 ∧ ¬var t 3 = var t 7 ∧ ¬var t 4 = var t 1 ∧ ¬var t 4 = var t 3 := by
  simp only [var]
  have := Nat.mod_lt t (show 4 > 0 by decide)
  generalize t % 4 = c at *
  revert this; revert c; decide

theorem round_ne5 (t : Nat) :
    ¬var t 4 = var t 5 ∧ ¬var t 4 = var t 7 ∧ ¬var t 5 = var t 1 ∧ ¬var t 5 = var t 3 ∧
      ¬var t 5 = var t 7 ∧ ¬var t 6 = var t 1 ∧ ¬var t 6 = var t 3 ∧ ¬var t 6 = var t 5 ∧
      ¬var t 6 = var t 7 ∧ ¬var t 7 = var t 1 ∧ ¬var t 7 = var t 3 ∧ ¬var t 7 = var t 5 := by
  simp only [var]
  have := Nat.mod_lt t (show 4 > 0 by decide)
  generalize t % 4 = c at *
  revert this; revert c; decide

/-- The address of `W[j mod 16]`. -/
abbrev slotAddr (scr : Addr) (j : Nat) : Addr := scr + BitVec.ofInt 64 ↑(4 * (j % 16))

set_option linter.unusedSimpArgs false in
/-- The symbolic execution of an iteration after its start (`const`, `constK`), of either shape (`t < 16` or not; one tactic for
both, written once, not as a macro, whose definition costs a second to elaborate; some simp arguments are
for one shape only): for any
registers `A … H` (which `round_ne0 … round_ne5` say are different where it matters), with the
register writes kept folded (`VG.X86_64.RegUpd`). -/
theorem round_ok (t : Nat) (s : State) (v : HashValue) (w w₄ : Word) (scr : Addr)
    (hv : Vars t s v) (hrcx : s.gpr .rcx = scr)
    (hin : InRegions (s.rd ++ s.wr) (slotAddr scr t) 4)
    (hin₄ : InRegions (s.rd ++ s.wr) (slotAddr scr (t + 4)) 4)
    (hw : s.mem.readW (slotAddr scr t) 32 = w) (hw₄ : s.mem.readW (slotAddr scr (t + 4)) 32 = w₄)
    (hk : (s.gpr T1).setWidth 32 = v[4] + tj t) :
    WP isa (.block (round t)) s fun s' =>
      Vars (t + 1) s' (roundW v t w w₄) ∧
      s'.mem = s.mem ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧ s'.xmm = s.xmm ∧ ∀ r ∈ pubRegs, s'.gpr r = s.gpr r := by
  obtain hc : ∀ x : Word, v[4] + (Spec.Sm3.T t).rotateLeft (t % 32) + x =
      x + v[4] + (Spec.Sm3.T t).rotateLeft (t % 32) := fun x => by
    rw [BitVec.add_comm _ x, BitVec.add_assoc]
  rw [T1] at hk
  by_cases ht : t < 16 <;> (
    obtain ⟨n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11⟩ := round_ne0 t
    obtain ⟨n12, n13, n14, n15, n16, n17, n18, n19, n20, n21, n22, n23⟩ := round_ne1 t
    obtain ⟨n24, n25, n26, n27, n28, n29, n30, n31, n32, n33, n34, n35⟩ := round_ne2 t
    obtain ⟨n36, n37, n38, n39, n40, n41, n42, n43, n44, n45, n46, n47⟩ := round_ne3 t
    obtain ⟨n48, n49, n50, n51, n52, n53, n54, n55, n56, n57, n58, n59⟩ := round_ne4 t
    obtain ⟨n60, n61, n62, n63, n64, n65, n66, n67, n68, n69, n70, n71⟩ := round_ne5 t
    obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := var_succ t
    simp only [Vars, e0, e1, e2, e3, e4, e5, e6, e7] at hv ⊢
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := hv
    simp only [slotAddr] at hin hin₄ hw hw₄
    generalize hkt : v[4] + tj t = kt at hk
    apply WP.of_runBlock
    simp only [Impl.Sm3.X86_64.round, ht, ite_true, ite_false, List.cons_append, List.nil_append]
    generalize var t 0 = a at *
    generalize var t 1 = b at *
    generalize var t 2 = c at *
    generalize var t 3 = d at *
    generalize var t 4 = e at *
    generalize var t 5 = f at *
    generalize var t 6 = g at *
    generalize var t 7 = h at *
    simp only [slot, at_, T0, T1,
      runBlock_cons, runStep_some, runBlock_nil, reduceExec, execAlu32, execShift32, readSrc32, isa,
      State.ea, State.load32, hrcx, hin, hin₄, hw, hw₄,
      State.setReg32, RegUpd.gpr_setReg_self, RegUpd.gpr_setReg_of_ne, RegUpd.mem_setReg,
      RegUpd.rd_setReg, RegUpd.wr_setReg, RegUpd.gpr_arithFlags, RegUpd.mem_arithFlags,
      RegUpd.rd_arithFlags, RegUpd.wr_arithFlags, RegUpd.gpr_setFlags, RegUpd.mem_setFlags,
      RegUpd.rd_setFlags, RegUpd.wr_setFlags, RegUpd.xmm_setReg, RegUpd.xmm_arithFlags, RegUpd.xmm_setFlags,
      and_self, Nat.reduceLeDiff, ite_true, ite_false, hk,
      Nat.reduceEqDiff, not_false_eq_true, reduceCtorEq,
      n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19, n20, n21, n22, n23, n24, n25, n26, n27, n28, n29, n30, n31, n32, n33, n34, n35, n36, n37, n38, n39, n40, n41, n42, n43, n44, n45, n46, n47, n48, n49, n50, n51, n52, n53, n54, n55, n56, n57, n58, n59, n60, n61, n62, n63, n64, n65, n66, n67, n68, n69, n70, n71,
      h0, h1, h2, h3, h4, h5, h6, h7, BitVec.setWidth_setWidth_of_le, BitVec.setWidth_eq,
      Option.bind_some, Option.map_some, Option.some.injEq, exists_eq_left']
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, trivial, trivial, trivial, trivial, fun r hr => ?_⟩
    rotate_right
    · have n : ¬r = .r13 ∧ ¬r = .r14 ∧ ¬r = b ∧ ¬r = d ∧ ¬r = f ∧ ¬r = h := by
        simp only [pubRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl <;>
          simp only [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19, n20, n21, n22, n23, n24, n25, n26, n27, n28, n29, n30, n31, n32, n33, n34, n35, n36, n37, n38, n39, n40, n41, n42, n43, n44, n45, n46, n47, n48, n49, n50, n51, n52, n53, n54, n55, n56, n57, n58, n59, n60, n61, n62, n63, n64, n65, n66, n67, n68, n69, n70, n71, not_false_eq_true, and_self, reduceCtorEq]
      simp only [RegUpd.gpr_setReg_of_ne, RegUpd.gpr_arithFlags, RegUpd.gpr_setFlags, n,
        not_false_eq_true]
    all_goals
      refine congrArg (BitVec.setWidth 64) ?_
      simp only [← hkt, hc, roundW_0, roundW_1, roundW_2, roundW_3, roundW_4, roundW_5, roundW_6, roundW_7,
        Spec.Sm3.ff, Spec.Sm3.gg, ht, ite_true, ite_false, maj_eq, ch_eq, tj, rotl9, rotl12, rotl7,
        rotl19] <;>
      first | exact tt1_eq _ _ _ _ _ | exact tt2_eq _ _ _ _)

theorem expand_ok (i : Nat) (s : State) (M : Block) (bp scr : Addr)
    (hrsi : s.gpr .rsi = bp) (hrcx : s.gpr .rcx = scr)
    (hin : ∀ j, InRegions (s.rd ++ s.wr) (slotAddr scr j) 4)
    (hout : ∀ j, InRegions s.wr (slotAddr scr j) 4)
    (hbin : i < 16 → InRegions (s.rd ++ s.wr) (bp + BitVec.ofInt 64 ↑(4 * i)) 4)
    (hblk : i < 16 → bswap32 (s.mem.readW (bp + BitVec.ofInt 64 ↑(4 * i)) 32) = W M i)
    (hwin : 16 ≤ i → ∀ j, j < i → i ≤ j + 16 → s.mem.readW (slotAddr scr j) 32 = W M j) :
    WP isa (.block (expand i)) s fun s' =>
      s'.mem = s.mem.writeW (slotAddr scr i) (W M i) ∧
      s'.rd = s.rd ∧ s'.wr = s.wr ∧ s'.xmm = s.xmm ∧ ∀ r, r ≠ T0 → r ≠ T1 → r ≠ T2 → s'.gpr r = s.gpr r := by
  simp only [slotAddr] at hin hout hwin ⊢
  apply WP.of_runBlock
  by_cases hi : i < 16
  · have hi' := hbin hi
    have hb := hblk hi
    simp only [Impl.Sm3.X86_64.expand, hi, ite_true, slot, at_, T0]
    simp only [runBlock_cons, runStep_some,
      runBlock_nil, reduceExec, readSrc32, isa, State.ea,
      State.load32, State.store32, State.setReg32, RegUpd.gpr_setReg_self, RegUpd.gpr_setReg_of_ne,
      RegUpd.mem_setReg, RegUpd.rd_setReg,
      RegUpd.wr_setReg, RegUpd.xmm_setReg, not_false_eq_true, reduceCtorEq,
      hrsi, hrcx, hi', hout, ite_true, RegUpd.setWidth_setWidth_32, hb,
      Option.map_some, Option.some.injEq, exists_eq_left']
    refine ⟨trivial, trivial, trivial, trivial, fun r h0 _ _ => ?_⟩
    simp only [RegUpd.gpr_setReg_of_ne, h0, not_false_eq_true]
  · have hw := hwin (by bdd_omega)
    have e16 := hw (i - 16) (by bdd_omega) (by bdd_omega)
    have e9 := hw (i - 9) (by bdd_omega) (by bdd_omega)
    have e3 := hw (i - 3) (by bdd_omega) (by bdd_omega)
    have e13 := hw (i - 13) (by bdd_omega) (by bdd_omega)
    have e6 := hw (i - 6) (by bdd_omega) (by bdd_omega)
    rw [show (i - 16) % 16 = i % 16 by bdd_omega] at e16
    rw [show (i - 9) % 16 = (i + 7) % 16 by bdd_omega] at e9
    rw [show (i - 3) % 16 = (i + 13) % 16 by bdd_omega] at e3
    rw [show (i - 13) % 16 = (i + 3) % 16 by bdd_omega] at e13
    rw [show (i - 6) % 16 = (i + 10) % 16 by bdd_omega] at e6
    simp only [Impl.Sm3.X86_64.expand, hi, ite_false, slot, at_, T0, T1, T2]
    simp only [runBlock_cons, runStep_some,
      runBlock_nil, reduceExec, execAlu32, execShift32, readSrc32,
      isa, State.ea, State.load32, State.store32, State.setReg32, RegUpd.gpr_setReg_self,
      RegUpd.gpr_setReg_of_ne, RegUpd.mem_setReg, RegUpd.rd_setReg,
      RegUpd.wr_setReg, RegUpd.gpr_arithFlags, RegUpd.mem_arithFlags, RegUpd.rd_arithFlags,
      RegUpd.wr_arithFlags, RegUpd.gpr_setFlags, RegUpd.mem_setFlags, RegUpd.rd_setFlags,
      RegUpd.wr_setFlags, RegUpd.xmm_setReg, RegUpd.xmm_arithFlags, RegUpd.xmm_setFlags, Nat.reduceLeDiff,
      Nat.reduceEqDiff, and_self, not_false_eq_true, reduceCtorEq, hrcx, hin, hout, ite_true,
      ite_false, BitVec.setWidth_setWidth_of_le,
      BitVec.setWidth_eq, e16, e9, e3, e13, e6,
      Option.bind_some, Option.map_some, Option.some.injEq, exists_eq_left']
    have hW := W_ge M (j := i) (by bdd_omega)
    rw [Spec.Sm3.p1, rotl15 (W M (i - 3)), rotl7, rotl15, rotl23] at hW
    refine ⟨by rw [hW], trivial, trivial, trivial, fun r h0 h1 h2 => ?_⟩
    simp only [RegUpd.gpr_setReg_of_ne, RegUpd.gpr_arithFlags, RegUpd.gpr_setFlags, h0,
      h1, h2, not_false_eq_true]

/-! ## The 64 iterations -/

theorem getD_mem (l : List Reg) (n : Nat) (h : Reg.rax ∈ l) : l.getD n .rax ∈ l := by
  unfold List.getD
  cases hn : l[n]?
  · exact h
  · exact List.mem_of_getElem? hn

theorem var_mem (t k : Nat) : var t k ∈ group₁ ++ group₂ := by
  unfold var
  split
  · exact List.mem_append_left _ (getD_mem _ _ (by decide))
  · refine List.mem_append_right _ ?_
    unfold List.getD
    cases hn : group₂[(k + 4 - t % 4) % 4]?
    · have := Nat.mod_lt (k + 4 - t % 4) (show 4 > 0 by decide)
      simp [group₂] at hn; omega
    · exact List.mem_of_getElem? hn

theorem work_ne {r : Reg} (h : r ∈ group₁ ++ group₂) : r ≠ T0 ∧ r ≠ T1 ∧ r ≠ T2 := by
  simp only [group₁, group₂, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
    or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem pubRegs_ne {r : Reg} (h : r ∈ pubRegs) : r ≠ T0 ∧ r ≠ T1 ∧ r ≠ T2 := by
  simp only [pubRegs, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> decide

theorem ofInt_natCast (n : Nat) : BitVec.ofInt 64 (n : Int) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toInt_eq; simp

/-- The window `⟨scr, 64⟩`. -/
abbrev winRegion (scr : Addr) : Region := ⟨scr, 64⟩

theorem win_contains (scr : Addr) (j : Nat) : (winRegion scr).Contains (slotAddr scr j) 4 := by
  simp only [Region.Contains, slotAddr, ofInt_natCast]
  have : j % 16 < 16 := Nat.mod_lt _ (by bdd_omega)
  generalize j % 16 = p at *
  rw [Offset.add_sub_cancel_left]
  simp only [BitVec.toNat_ofNat]
  omega_using [this]

theorem slot_sep (scr : Addr) {i j : Nat} (h : i % 16 ≠ j % 16) :
    Mem.Sep (slotAddr scr i) 4 (slotAddr scr j) 4 := by
  simp only [slotAddr, ofInt_natCast]
  exact Offset.sep _ (by bdd_omega) (by bdd_omega) (by bdd_omega)

/-- What holds during the iterations, relative to the state `sB` at their
start: the registers `V` are those of iteration `t`, and the window holds
`W_j` for the 16 words `j` before `i`. -/
structure Inv (V : HashValue) (M : Block) (scr : Addr) (sB : State) (t i : Nat) (s : State) : Prop where
  vars : Vars t s V
  pub : ∀ r ∈ pubRegs, s.gpr r = sB.gpr r
  rd : s.rd = sB.rd
  wr : s.wr = sB.wr
  xmm : s.xmm = sB.xmm
  frame : Frame [winRegion scr] sB.mem s.mem
  win : ∀ j < i, i ≤ j + 16 → s.mem.readW (slotAddr scr j) 32 = W M j

/-- After iteration `t`, the window holds `W_{t-12} … W_{t+3}`. -/
abbrev RInv (H : HashValue) (M : Block) (scr : Addr) (sB : State) (t : Nat) : State → Prop :=
  Inv (Spec.Sm3.rounds H M t) M scr sB t (t + 4)

variable {H : HashValue} {M : Block} {scr : Addr} {sB : State}

theorem expand_inv (hrcx : sB.gpr .rcx = scr)
    (hin : ∀ j, InRegions (sB.rd ++ sB.wr) (slotAddr scr j) 4) (hout : ∀ j, InRegions sB.wr (slotAddr scr j) 4)
    {i : Nat} (hbin : i < 16 → InRegions (sB.rd ++ sB.wr) (sB.gpr .rsi + BitVec.ofInt 64 ((4 * i : Nat) : Int)) 4)
    (hblk : i < 16 → ∀ m, Frame [winRegion scr] sB.mem m →
      bswap32 (m.readW (sB.gpr .rsi + BitVec.ofInt 64 ((4 * i : Nat) : Int)) 32) = W M i)
    {V : HashValue} {t : Nat} {s : State} (hs : Inv V M scr sB t i s) :
    WP isa (.block (expand i)) s (Inv V M scr sB t (i + 1)) := by
  refine WP.mono (expand_ok i s M (sB.gpr .rsi) scr (hs.pub .rsi (by decide))
    ((hs.pub .rcx (by decide)).trans hrcx)
    (by rw [hs.rd, hs.wr]; exact hin) (by rw [hs.wr]; exact hout)
    (fun h => by rw [hs.rd, hs.wr]; exact hbin h) (fun h => hblk h _ hs.frame)
    (fun _ => hs.win)) fun s₁ ⟨hm₁, hrd₁, hwr₁, hx₁, hr₁⟩ => ?_
  refine ⟨?_, fun r hr => ?_, by rw [hrd₁, hs.rd], by rw [hwr₁, hs.wr], by rw [hx₁, hs.xmm], ?_, ?_⟩
  · have hv := hs.vars
    have e : ∀ k, s₁.gpr (var t k) = s.gpr (var t k) := fun k =>
      have := work_ne (var_mem t k); hr₁ _ this.1 this.2.1 this.2.2
    simp only [Vars, e] at hv ⊢
    exact hv
  · have := pubRegs_ne hr
    rw [hr₁ r this.1 this.2.1 this.2.2, hs.pub r hr]
  · rw [hm₁]
    exact hs.frame.writeW (List.mem_singleton_self _) _ (win_contains scr i)
  · intro j hj hj'
    rw [hm₁]
    by_cases hji : j = i
    · subst hji; exact Mem.readW_writeW_self32 _ _ _
    · rw [Mem.readW_writeW_sep (slot_sep scr (by bdd_omega)) (by decide)]
      exact hs.win j (by bdd_omega) (by bdd_omega)

/-- What the start of iteration `t` does: `T1 := E + (T_t <<< t)`, in its low half. -/
def Start (t : Nat) (v : HashValue) (s s' : State) : Prop :=
  (s'.gpr T1).setWidth 32 = v[4] + tj t ∧ (∀ r, r ≠ T1 → r ≠ T2 → s'.gpr r = s.gpr r) ∧
  s'.mem = s.mem ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧ s'.xmm = s.xmm

theorem const_ok (t : Nat) {s : State} {v : HashValue} (hv : Vars t s v) :
    WP isa (.block (const t)) s (Start t v s) := by
  apply WP.of_runBlock
  simp only [Impl.Sm3.X86_64.const, runBlock_cons, runStep_some, runBlock_nil, reduceExec, execAlu32, readSrc32, isa,
    State.setReg32, RegUpd.gpr_setReg_self, Option.bind_some, Option.map_some, Option.some.injEq, exists_eq_left', hv.2.2.2.2.1,
    RegUpd.setWidth_setWidth_32]
  refine ⟨?_, fun r h1 _ => ?_, rfl, rfl, rfl, rfl⟩
  · simp only [RegUpd.gpr_setReg_self, RegUpd.setWidth_setWidth_32]
  · simp only [RegUpd.gpr_setReg_of_ne, RegUpd.gpr_arithFlags, h1, not_false_eq_true]

/-- One iteration, whose code is `st ++ round t`. -/
theorem round_inv (hrcx : sB.gpr .rcx = scr)
    (hin : ∀ j, InRegions (sB.rd ++ sB.wr) (slotAddr scr j) 4) {t : Nat} {st : List Instr} {s : State}
    (hs : Inv (Spec.Sm3.rounds H M t) M scr sB t (t + 5) s)
    (hst : WP isa (.block st) s (Start t (Spec.Sm3.rounds H M t) s)) :
    WP isa (.block (st ++ round t)) s (RInv H M scr sB (t + 1)) := by
  refine WP.block_append (WP.mono hst fun s₁ ⟨hk, hg, hm₁, hrd₁, hwr₁, hx₁⟩ => ?_)
  have hv₁ : Vars t s₁ (Spec.Sm3.rounds H M t) := by
    have hv := hs.vars
    have e : ∀ k, s₁.gpr (var t k) = s.gpr (var t k) := fun k =>
      have := work_ne (var_mem t k); hg _ this.2.1 this.2.2
    simp only [Vars, e] at hv ⊢
    exact hv
  have hp₁ : ∀ r ∈ pubRegs, s₁.gpr r = sB.gpr r := fun r hr =>
    (hg r (pubRegs_ne hr).2.1 (pubRegs_ne hr).2.2).trans (hs.pub r hr)
  refine WP.mono (round_ok t s₁ _ (W M t) (W M (t + 4)) scr hv₁ ((hp₁ .rcx (by decide)).trans hrcx)
    (by rw [hrd₁, hwr₁, hs.rd, hs.wr]; exact hin t) (by rw [hrd₁, hwr₁, hs.rd, hs.wr]; exact hin (t + 4))
    (by rw [hm₁]; exact hs.win t (by bdd_omega) (by bdd_omega))
    (by rw [hm₁]; exact hs.win (t + 4) (by bdd_omega) (by bdd_omega)) hk)
    fun s₂ ⟨hv₂, hm₂, hrd₂, hwr₂, hx₂, hr₂⟩ => ?_
  refine ⟨?_, fun r hr => by rw [hr₂ r hr, hp₁ r hr], by rw [hrd₂, hrd₁, hs.rd],
    by rw [hwr₂, hwr₁, hs.wr], by rw [hx₂, hx₁, hs.xmm], by rw [hm₂, hm₁]; exact hs.frame, fun j hj hj' => ?_⟩
  · rw [rounds_succ, round_eq]; exact hv₂
  · rw [hm₂, hm₁]; exact hs.win j (by bdd_omega) (by bdd_omega)

/-- The first iterations. -/
theorem rounds_ok (hrcx : sB.gpr .rcx = scr)
    (hin : ∀ j, InRegions (sB.rd ++ sB.wr) (slotAddr scr j) 4) (hout : ∀ j, InRegions sB.wr (slotAddr scr j) 4)
    (hbin : ∀ t : Nat, t < 16 → InRegions (sB.rd ++ sB.wr) (sB.gpr .rsi + BitVec.ofInt 64 ((4 * t : Nat) : Int)) 4)
    (hblk : ∀ m, Frame [winRegion scr] sB.mem m →
      ∀ t : Nat, t < 16 → bswap32 (m.readW (sB.gpr .rsi + BitVec.ofInt 64 ((4 * t : Nat) : Int)) 32) = W M t)
    (h0 : Vars 0 sB H) : ∀ t ≤ 16, WP isa (rounds t) sB (RInv H M scr sB t) := by
  obtain ex : ∀ {i : Nat} {V : HashValue} {t : Nat} {s : State}, Inv V M scr sB t i s →
      WP isa (.block (expand i)) s (Inv V M scr sB t (i + 1)) := fun {i _ _ _} hs =>
    expand_inv hrcx hin hout (hbin i) (fun h m hm => hblk m hm i h) hs
  intro t ht
  induction t with
  | zero =>
    have i₀ : Inv H M scr sB 0 0 sB :=
      ⟨h0, fun _ _ => rfl, rfl, rfl, rfl, Frame.refl _ _, fun j hj => absurd hj (by bdd_omega)⟩
    show WP isa (.block (expand 0 ++ expand 1 ++ expand 2 ++ expand 3)) sB _
    rw [WP.block_append_iff, WP.block_append_iff, WP.block_append_iff]
    exact WP.mono (ex i₀) fun s₁ h₁ => WP.mono (ex h₁) fun s₂ h₂ => WP.mono (ex h₂) fun s₃ h₃ => ex h₃
  | succ t ih =>
    refine WP.seq (WP.mono (ih (by bdd_omega)) fun s hs => ?_)
    rw [WP.block_append_iff]
    exact WP.mono (ex hs) fun s₁ h₁ => round_inv hrcx hin h₁ (const_ok t h₁.vars)

/-! ## The loop -/

/-- The loop's index the `j`th time. -/
abbrev idx (j : Nat) : BitVec 64 := BitVec.ofNat 64 (128 * j)

theorem Ks_length : Ks.length = 48 := by rw [Ks, List.length_map, List.length_range]

theorem Ks_getD {i : Nat} (hi : i < 48) : Ks.getD i 0 = (tj (16 + i)).setWidth 64 := by
  rw [Ks, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]; rfl

/-- Iteration `16 + 16 j + n` reads its constant. -/
theorem exec_kSlot (s : State) (h : Reg) {j : Nat} (n : Nat) (hrsi : s.gpr .rsi = idx j)
    (hb : s.gpr T2 = s.syms kSym) (hn : 16 * j + n < 48) :
    X86_64.exec (.aluTbl .add h (kSlot n) kSym Ks) s =
      execAluW .add h ((tj (16 + (16 * j + n))).setWidth 64) s := by
  obtain e : s.ea (kSlot n) - s.syms kSym = BitVec.ofNat 64 (8 * (16 * j + n)) := by
    rw [show s.ea (kSlot n) = s.gpr T2 + BitVec.ofNat 64 (8 * (16 * j + n)) by
      simp only [State.ea, kSlot, hrsi, ofInt_natCast, BitVec.mul_one]
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 128 * j + 8 * n = 8 * (16 * j + n) by omega_using []],
      hb, BitVec.add_comm, BitVec.add_sub_cancel]
  obtain e' : (BitVec.ofNat 64 (8 * (16 * j + n))).toNat = 8 * (16 * j + n) := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [hn])]
  obtain hl : 16 * j + n < Ks.length := by rw [Ks_length]; exact hn
  simp only [X86_64.exec, show (kSlot n).base = T2 from rfl, e, e', hb, Nat.mul_mod_right,
    Nat.mul_div_right (16 * j + n) (by decide : 0 < 8), hl, and_self, ↓reduceIte, Ks_getD hn]

theorem low_add (a b : Word) : (a.setWidth 64 + b.setWidth 64).setWidth 32 = a + b := by
  rw [BitVec.setWidth_add _ _ (by decide), RegUpd.setWidth_setWidth_32, RegUpd.setWidth_setWidth_32]

theorem var_mod {a b : Nat} (h : a % 4 = b % 4) (k : Nat) : var a k = var b k := by
  simp only [var, h]

theorem slot_mod {a b : Nat} (h : a % 16 = b % 16) : slot a = slot b := by
  simp only [slot, h]

theorem expand_shift {a b : Nat} (ha : 16 ≤ a) (hb : 16 ≤ b) (h : a % 16 = b % 16) : expand a = expand b := by
  simp only [Impl.Sm3.X86_64.expand, show ¬a < 16 by bdd_omega, show ¬b < 16 by bdd_omega, ite_false, slot_mod h,
    slot_mod (show (a + 7) % 16 = (b + 7) % 16 by bdd_omega), slot_mod (show (a + 13) % 16 = (b + 13) % 16 by bdd_omega),
    slot_mod (show (a + 3) % 16 = (b + 3) % 16 by bdd_omega), slot_mod (show (a + 10) % 16 = (b + 10) % 16 by bdd_omega)]

theorem round_shift {a b : Nat} (ha : 16 ≤ a) (hb : 16 ≤ b) (h : a % 16 = b % 16) : round a = round b := by
  simp only [Impl.Sm3.X86_64.round, show ¬a < 16 by bdd_omega, show ¬b < 16 by bdd_omega, ite_false, slot_mod h,
    slot_mod (show (a + 4) % 16 = (b + 4) % 16 by bdd_omega), var_mod (show a % 4 = b % 4 by bdd_omega)]

theorem constK_ok {j n : Nat} (hn : 16 * j + n < 48) {s : State} {v : HashValue}
    (hv : Vars (16 + (16 * j + n)) s v) (hrsi : s.gpr .rsi = idx j) :
    WP isa (.block (constK n)) s (Start (16 + (16 * j + n)) v s) := by
  have he : s.gpr (var n 4) = v[4].setWidth 64 := by
    rw [var_mod (show n % 4 = (16 + (16 * j + n)) % 4 by bdd_omega)]; exact hv.2.2.2.2.1
  have hne := work_ne (var_mem n 4)
  rw [Impl.Sm3.X86_64.constK]
  generalize var n 4 = e at he hne
  refine WP.block_cons_iff.mpr ⟨s.setReg T2 (s.syms kSym), rfl, WP.block_cons_iff.mpr
    ⟨(s.setReg T2 (s.syms kSym)).setReg T1 (v[4].setWidth 64), ?_, ?_⟩⟩
  · simp only [isa, reduceExec, readSrc32, State.setReg32, RegUpd.gpr_setReg_of_ne _ _ hne.2.2, he,
      RegUpd.setWidth_setWidth_32, Option.map_some]
  apply WP.of_runBlock
  rw [runBlock_cons, exec_kSlot (j := j) ((s.setReg T2 (s.syms kSym)).setReg T1 (v[4].setWidth 64)) T1 n hrsi rfl hn]
  simp only [execAluW, runStep_some, runBlock_nil, RegUpd.gpr_setReg_self, Option.some.injEq, exists_eq_left']
  refine ⟨?_, fun r h1 h2 => ?_, rfl, rfl, rfl, rfl⟩
  · rw [RegUpd.gpr_setReg_self, low_add]
  · simp only [RegUpd.gpr_setReg_of_ne, RegUpd.gpr_arithFlags, h1, h2, not_false_eq_true]

/-- The first `n` iterations of the loop's body, the `j`th time, from its start `sI`. -/
theorem iter_ok {sI : State} {j : Nat} (hj : j < 3) (hrcx : sI.gpr .rcx = scr)
    (hin : ∀ i, InRegions (sI.rd ++ sI.wr) (slotAddr scr i) 4) (hout : ∀ i, InRegions sI.wr (slotAddr scr i) 4)
    (hrsi : sI.gpr .rsi = idx j) (h0 : RInv H M scr sI (16 + 16 * j) sI) :
    ∀ n ≤ 16, WP isa (iter n) sI (RInv H M scr sI (16 + (16 * j + n))) := by
  intro n hn
  induction n with
  | zero => exact WP.block_nil (M := isa) h0
  | succ n ih =>
    refine WP.seq (WP.mono (ih (by bdd_omega)) fun s hs => ?_)
    rw [WP.block_append_iff, expand_shift (b := 16 + (16 * j + n) + 4) (by bdd_omega) (by bdd_omega) (by bdd_omega),
      round_shift (b := 16 + (16 * j + n)) (by bdd_omega) (by bdd_omega) (by bdd_omega)]
    refine WP.mono (expand_inv hrcx hin hout (fun h => absurd h (by bdd_omega)) (fun h => absurd h (by bdd_omega)) hs)
      fun s₁ h₁ => ?_
    exact round_inv hrcx hin h₁ (constK_ok (by bdd_omega) h₁.vars ((h₁.pub .rsi (by decide)).trans hrsi))

theorem toLoop_ok (s : State) :
    WP isa (.block toLoop) s fun s' =>
      s'.gpr .rsi = idx 0 ∧ (∀ r, r ≠ .rsi → s'.gpr r = s.gpr r) ∧
      (s'.xmm .xmm1).extractLsb' 0 64 = s.gpr .rsi ∧
      s'.mem = s.mem ∧ s'.rd = s.rd ∧ s'.wr = s.wr := by
  apply WP.of_runBlock
  refine ⟨(s.setXmm .xmm1 ((0 : BitVec 64) ++ s.gpr .rsi)).setReg .rsi (idx 0), rfl,
    RegUpd.gpr_setReg_self _ _ _, fun r h => RegUpd.gpr_setReg_of_ne _ _ h, ?_, rfl, rfl, rfl⟩
  rw [RegUpd.xmm_setReg, RegUpd.xmm_setXmm_self, BitVec.extractLsb'_append_eq_right]

theorem leave_ok (s : State) :
    WP isa (.block leave) s fun s' =>
      s'.gpr .rsi = (s.xmm .xmm1).extractLsb' 0 64 ∧
      (∀ r, r ≠ .rsi → s'.gpr r = s.gpr r) ∧ s'.mem = s.mem ∧ s'.rd = s.rd ∧ s'.wr = s.wr := by
  apply WP.of_runBlock
  exact ⟨s.setReg .rsi ((s.xmm .xmm1).extractLsb' 0 64), rfl,
    RegUpd.gpr_setReg_self _ _ _, fun r h => RegUpd.gpr_setReg_of_ne _ _ h, rfl, rfl, rfl⟩

theorem e128 : BitVec.signExtend 64 (128 : BitVec 32) = 128 := by decide

theorem step_ok (s : State) :
    WP isa (.block step) s fun s' =>
      eval .ne s' = some (!(s.gpr .rsi + 128 - BitVec.signExtend 64 (384 : BitVec 32) == 0)) ∧
      s'.gpr .rsi = s.gpr .rsi + 128 ∧ (∀ r, r ≠ .rsi → s'.gpr r = s.gpr r) ∧ s'.xmm = s.xmm ∧
      s'.mem = s.mem ∧ s'.rd = s.rd ∧ s'.wr = s.wr := by
  apply WP.of_runBlock
  simp only [step, ↓reduceIte, Nat.reducePow, and_self, runBlock_cons, runStep_some,
    runBlock_nil, exec, execAlu, readSrc, isa, State.setReg, arithFlags, State.setFlags, e128,
    Option.bind_some, Option.some.injEq, exists_eq_left']
  exact ⟨by simp [eval], trivial, fun r h => by simp [h], trivial⟩

/-- The loop stops after the third time. -/
theorem step_idx {j : Nat} (hj : j < 3) :
    (idx j + 128 - BitVec.signExtend 64 (384 : BitVec 32) == 0) = (j + 1 == 3) := by
  revert j; decide

theorem idx_succ (j : Nat) : idx j + 128 = idx (j + 1) := by
  simp only [idx]
  rw [show (128 : BitVec 64) = BitVec.ofNat 64 128 from rfl, ← BitVec.ofNat_add]
  congr 1

/-- The registers `A … H`, through code that keeps all registers but `rsi`, 16 iterations on. -/
theorem vars_step {s s' : State} {v : HashValue} {t t' : Nat} (ht : t % 4 = t' % 4) (hv : Vars t s v)
    (h : ∀ r, r ≠ .rsi → s'.gpr r = s.gpr r) : Vars t' s' v := by
  have e : ∀ k, s'.gpr (var t' k) = s.gpr (var t k) := fun k => by
    rw [var_mod ht.symm]
    refine h _ fun h' => ?_
    have := var_mem t k
    rw [h'] at this
    exact absurd this (by decide)
  simp only [Vars, e] at hv ⊢
  exact hv

/-- What holds each time around the loop, relative to the state `sL` before it. -/
structure LoopInv (H : HashValue) (M : Block) (scr : Addr) (sL : State) (t : Nat) (s : State) : Prop where
  vars : Vars t s (Spec.Sm3.rounds H M t)
  pub : ∀ r ∈ pubRegs, r ≠ .rsi → s.gpr r = sL.gpr r
  rd : s.rd = sL.rd
  wr : s.wr = sL.wr
  xmm : s.xmm = sL.xmm
  frame : Frame [winRegion scr] sL.mem s.mem
  win : ∀ j < t + 4, t + 4 ≤ j + 16 → s.mem.readW (slotAddr scr j) 32 = W M j

/-- Iterations 16–63. -/
theorem loop_ok {sL : State} (hrcx : sL.gpr .rcx = scr)
    (hin : ∀ i, InRegions (sL.rd ++ sL.wr) (slotAddr scr i) 4) (hout : ∀ i, InRegions sL.wr (slotAddr scr i) 4)
    (hrsi : sL.gpr .rsi = idx 0) (h0 : LoopInv H M scr sL 16 sL) :
    WP isa (.loop (.seq (iter 16) (.block step)) .ne) sL (LoopInv H M scr sL 64) := by
  let I : Nat → State → Prop := fun m s => ∃ j, m = 3 - j ∧ j < 3 ∧ s.gpr .rsi = idx j ∧
    LoopInv H M scr sL (16 + 16 * j) s
  refine WP.loop (M := isa) I ?_ 3 sL ⟨0, rfl, by decide, hrsi, h0⟩
  rintro m s ⟨j, rfl, hj, hrsi, hs⟩
  refine WP.seq (WP.mono (iter_ok (H := H) (M := M) (scr := scr) hj ((hs.pub .rcx (by decide) (by decide)).trans hrcx)
    (by rw [hs.rd, hs.wr]; exact hin) (by rw [hs.wr]; exact hout) hrsi
    ⟨hs.vars, fun _ _ => rfl, rfl, rfl, rfl, Frame.refl _ _, hs.win⟩ 16 (Nat.le_refl _)) fun s₁ h₁ => ?_)
  refine WP.mono (step_ok s₁) fun s₂ ⟨he, hrsi₂, hg, hx, hm, hrd, hwr⟩ => ?_
  have hrsi₁ : s₁.gpr .rsi = idx j := (h₁.pub .rsi (by decide)).trans hrsi
  rw [show 16 + (16 * j + 16) = 16 + 16 * (j + 1) by bdd_omega] at h₁
  have h₂ : LoopInv H M scr sL (16 + 16 * (j + 1)) s₂ :=
    ⟨vars_step rfl h₁.vars hg, fun r hr hr' => by rw [hg r hr', h₁.pub r hr, hs.pub r hr hr'],
      by rw [hrd, h₁.rd, hs.rd], by rw [hwr, h₁.wr, hs.wr], by rw [hx, h₁.xmm, hs.xmm],
      by rw [hm]; exact hs.frame.trans h₁.frame, by rw [hm]; exact h₁.win⟩
  rw [hrsi₁, step_idx hj] at he
  by_cases hl : j + 1 = 3
  · refine .inl ⟨by rw [show isa.eval = X86_64.eval from rfl, he, beq_iff_eq.mpr hl]; rfl, ?_⟩
    rw [hl] at h₂
    exact h₂
  · exact .inr ⟨by rw [show isa.eval = X86_64.eval from rfl, he, beq_eq_false_iff_ne.mpr hl]; rfl, _, by bdd_omega,
      j + 1, rfl, by bdd_omega, by rw [hrsi₂, hrsi₁, idx_succ], h₂⟩

end VG.Proof.Sm3.X86_64

/-!
# SM3 compression function on x86-64: the whole function
-/

namespace VG.Proof.Sm3.X86_64

open VG VG.X86_64 VG.Impl.Sm3.X86_64
open VG.Spec.Sm3 (HashValue Word Block W stateAt blockAt compressBlocks compress parseBlock)

/-! ## Addresses and regions -/

theorem contains_offset {base : Addr} {len off n : Nat} (h : off + n ≤ len) (ho : off < 2 ^ 64) :
    (⟨base, len⟩ : Region).Contains (base + BitVec.ofNat 64 off) n := Offset.contains_base base h ho

theorem contains_offset' {base : Addr} {len off n : Nat} (h : off + n ≤ len) (ho : off < 2 ^ 64) :
    (⟨base, len⟩ : Region).Contains (base + BitVec.ofInt 64 (off : Int)) n := by
  rw [ofInt_natCast]; exact contains_offset h ho

theorem word_sep (p : Addr) {j k : Nat} (hj : j < 8) (hk : k < 8) (h : j ≠ k) :
    Mem.Sep (p + BitVec.ofInt 64 ((4 * j : Nat) : Int)) 4 (p + BitVec.ofInt 64 ((4 * k : Nat) : Int)) 4 := by
  rw [ofInt_natCast, ofInt_natCast]
  exact Offset.sep p (by bdd_omega) (by bdd_omega) (by bdd_omega)

theorem readW_writeW_word (m : Mem) (p : Addr) (v : Word) {j k : Nat} (hj : j < 8) (hk : k < 8)
    (h : j ≠ k) :
    (m.writeW (p + BitVec.ofInt 64 ((4 * k : Nat) : Int)) v).readW
      (p + BitVec.ofInt 64 ((4 * j : Nat) : Int)) 32 =
    m.readW (p + BitVec.ofInt 64 ((4 * j : Nat) : Int)) 32 :=
  Mem.readW_writeW_sep (word_sep p hj hk h) (by decide)

theorem stateAt_eq {m : Mem} {p : Addr} {v : HashValue}
    (h : ∀ k : Nat, (hk : k < 8) → m.readW (p + BitVec.ofInt 64 ((4 * k : Nat) : Int)) 32 = v[k]) :
    stateAt m p = v := by
  apply Vector.ext
  intro k hk
  simp only [stateAt, Vector.getElem_ofFn]
  rw [← ofInt_natCast]; exact h k hk

theorem stateAt_get (m : Mem) (p : Addr) {k : Nat} (hk : k < 8) :
    (stateAt m p)[k] = m.readW (p + BitVec.ofInt 64 ((4 * k : Nat) : Int)) 32 := by
  simp only [stateAt, Vector.getElem_ofFn, ofInt_natCast]

theorem ea_at (s : State) (b : Reg) (d : Nat) :
    s.ea (at_ b d) = s.gpr b + BitVec.ofInt 64 (d : Int) := rfl

/-! ## The precondition -/

section
variable (s₀ : State)

abbrev st : Addr := s₀.gpr .rdi
abbrev bp : Addr := s₀.gpr .rsi
abbrev nb : Nat := (s₀.gpr .rdx).toNat
abbrev scr : Addr := s₀.gpr .rcx
abbrev stR : Region := ⟨st s₀, 32⟩
abbrev blR : Region := ⟨bp s₀, 64 * nb s₀⟩
abbrev scrR : Region := ⟨scr s₀, 112⟩
abbrev retR : Region := ⟨s₀.gpr .rsp, 8⟩
abbrev H₀ : HashValue := stateAt s₀.mem (st s₀)

/-- Block `i`, and where it starts. -/
abbrev blkAddr (i : Nat) : Addr := bp s₀ + BitVec.ofNat 64 (64 * i)
abbrev blk (i : Nat) : Block := blockAt s₀.mem (blkAddr s₀ i)

end

structure Pre (s₀ : State) : Prop where
  rd : s₀.rd = [blR s₀]
  wr : s₀.wr = [stR s₀, scrR s₀]
  st_scr : (stR s₀).Disjoint (scrR s₀)
  blk_st : (blR s₀).Disjoint (stR s₀)
  blk_scr : (blR s₀).Disjoint (scrR s₀)
  ret_st : (retR s₀).Disjoint (stR s₀)
  ret_scr : (retR s₀).Disjoint (scrR s₀)

theorem pre_of (s₀ : State) (h : Proof.Sm3.compressX86_64.pre s₀) : Pre s₀ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

namespace Pre
variable {s₀ : State} (h : Pre s₀)
include h

/-- The blocks fit in the address space (or they could not be disjoint from the state). -/
theorem nb_lt : 64 * nb s₀ < 2 ^ 64 := by
  by_contra hn
  refine h.blk_st (st s₀) ?_ (by simp [Region.Contains])
  simp only [Region.Contains]
  have := (st s₀ - bp s₀).isLt
  omega_using [hn]

theorem in_state {k : Nat} (hk : k < 8) :
    InRegions (s₀.rd ++ s₀.wr) (st s₀ + BitVec.ofInt 64 ((4 * k : Nat) : Int)) 4 :=
  ⟨stR s₀, by simp [h.wr], contains_offset' (by bdd_omega) (by bdd_omega)⟩

theorem out_state {k : Nat} (hk : k < 8) :
    InRegions s₀.wr (st s₀ + BitVec.ofInt 64 ((4 * k : Nat) : Int)) 4 :=
  ⟨stR s₀, by simp [h.wr], contains_offset' (by bdd_omega) (by bdd_omega)⟩

theorem in_slot (j : Nat) : InRegions (s₀.rd ++ s₀.wr) (slotAddr (scr s₀) j) 4 :=
  ⟨scrR s₀, by simp [h.wr], contains_offset' (by bdd_omega) (by bdd_omega)⟩

theorem out_slot (j : Nat) : InRegions s₀.wr (slotAddr (scr s₀) j) 4 :=
  ⟨scrR s₀, by simp [h.wr], contains_offset' (by bdd_omega) (by bdd_omega)⟩

theorem blk_contains {i t : Nat} (hi : i < nb s₀) (ht : t < 16) :
    (blR s₀).Contains (blkAddr s₀ i + BitVec.ofInt 64 ((4 * t : Nat) : Int)) 4 := by
  have := h.nb_lt
  rw [ofInt_natCast, show blkAddr s₀ i + BitVec.ofNat 64 (4 * t) =
    bp s₀ + BitVec.ofNat 64 (64 * i + 4 * t) from Offset.add_add _ _ _]
  exact contains_offset (by bdd_omega) (by bdd_omega)

theorem in_blk {i t : Nat} (hi : i < nb s₀) (ht : t < 16) :
    InRegions (s₀.rd ++ s₀.wr) (blkAddr s₀ i + BitVec.ofInt 64 ((4 * t : Nat) : Int)) 4 :=
  ⟨blR s₀, by simp [h.rd], h.blk_contains hi ht⟩

end Pre

/-! ## The loop invariant -/

/-- The callee-saved registers are saved in the scratch buffer. -/
abbrev Saved (s₀ : State) (m : Mem) : Prop := Spill.Saved m (scr s₀) s₀.gpr saved

theorem saved_bound : ∀ p ∈ saved, 64 ≤ p.2 ∧ p.2 + 8 ≤ 112 := by decide

/-- Where the number of blocks left is kept. -/
abbrev leftA (s₀ : State) : Addr := Spill.slot (scr s₀) 72

/-- What holds between blocks, after `i` of them. -/
structure Common (s₀ : State) (i : Nat) (s : State) : Prop where
  rdi : s.gpr .rdi = st s₀
  rcx : s.gpr .rcx = scr s₀
  rsp : s.gpr .rsp = s₀.gpr .rsp
  rbp : s.gpr .rbp = s₀.gpr .rbp
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr
  frame : Frame [stR s₀, scrR s₀] s₀.mem s.mem
  state : stateAt s.mem (st s₀) = compressBlocks (H₀ s₀) s₀.mem (bp s₀) i
  saved : Saved s₀ s.mem

/-- The loop invariant, at the start of block `i`. -/
structure LInv (s₀ : State) (i : Nat) (s : State) : Prop extends Common s₀ i s where
  rsi : s.gpr .rsi = blkAddr s₀ i
  left : s.mem.readW (leftA s₀) 64 = BitVec.ofNat 64 (nb s₀ - i)

/-! ## One block -/

theorem load_eq : load = [
    .mov32 .rax (.mem (at_ .rdi (4 * 0))), .mov32 .rbx (.mem (at_ .rdi (4 * 1))),
    .mov32 .rdx (.mem (at_ .rdi (4 * 2))), .mov32 .r8 (.mem (at_ .rdi (4 * 3))),
    .mov32 .r9 (.mem (at_ .rdi (4 * 4))), .mov32 .r10 (.mem (at_ .rdi (4 * 5))),
    .mov32 .r11 (.mem (at_ .rdi (4 * 6))), .mov32 .r12 (.mem (at_ .rdi (4 * 7)))] := by
  decide

theorem update_eq : update = [
    .alu32 .xor .rax (.mem (at_ .rdi (4 * 0))), .alu32 .xor .rbx (.mem (at_ .rdi (4 * 1))),
    .alu32 .xor .rdx (.mem (at_ .rdi (4 * 2))), .alu32 .xor .r8 (.mem (at_ .rdi (4 * 3))),
    .alu32 .xor .r9 (.mem (at_ .rdi (4 * 4))), .alu32 .xor .r10 (.mem (at_ .rdi (4 * 5))),
    .alu32 .xor .r11 (.mem (at_ .rdi (4 * 6))), .alu32 .xor .r12 (.mem (at_ .rdi (4 * 7))),
    .store32 (at_ .rdi (4 * 0)) .rax, .store32 (at_ .rdi (4 * 1)) .rbx,
    .store32 (at_ .rdi (4 * 2)) .rdx, .store32 (at_ .rdi (4 * 3)) .r8,
    .store32 (at_ .rdi (4 * 4)) .r9, .store32 (at_ .rdi (4 * 5)) .r10,
    .store32 (at_ .rdi (4 * 6)) .r11, .store32 (at_ .rdi (4 * 7)) .r12] := by
  decide

theorem vars0 (s : State) (v : HashValue) : Vars 0 s v ↔
    s.gpr .rax = v[0].setWidth 64 ∧ s.gpr .rbx = v[1].setWidth 64 ∧
    s.gpr .rdx = v[2].setWidth 64 ∧ s.gpr .r8 = v[3].setWidth 64 ∧
    s.gpr .r9 = v[4].setWidth 64 ∧ s.gpr .r10 = v[5].setWidth 64 ∧
    s.gpr .r11 = v[6].setWidth 64 ∧ s.gpr .r12 = v[7].setWidth 64 := Iff.rfl

theorem load_ok {s₀ : State} (hp : Pre s₀) {s : State} (hrdi : s.gpr .rdi = st s₀)
    (hrd : s.rd = s₀.rd) (hwr : s.wr = s₀.wr) :
    WP isa (.block load) s fun s₁ =>
      Vars 0 s₁ (stateAt s.mem (st s₀)) ∧ (∀ r ∈ pubRegs, s₁.gpr r = s.gpr r) ∧
      s₁.rd = s.rd ∧ s₁.wr = s.wr ∧ s₁.mem = s.mem := by
  have hin : ∀ k : Nat, k < 8 →
      InRegions (s.rd ++ s.wr) (st s₀ + BitVec.ofInt 64 ((4 * k : Nat) : Int)) 4 := by
    rw [hrd, hwr]; exact fun k hk => hp.in_state hk
  apply WP.of_runBlock
  rw [load_eq]
  have h0 := hin 0 (by decide); have h1 := hin 1 (by decide); have h2 := hin 2 (by decide)
  have h3 := hin 3 (by decide); have h4 := hin 4 (by decide); have h5 := hin 5 (by decide)
  have h6 := hin 6 (by decide); have h7 := hin 7 (by decide)
  simp only [vars0, runBlock_cons, runStep_some,
    runBlock_nil, reduceExec, readSrc32, isa, ea_at,
    State.load32, State.setReg32, RegUpd.gpr_setReg_self, RegUpd.gpr_setReg_of_ne, RegUpd.mem_setReg,
    RegUpd.rd_setReg, RegUpd.wr_setReg,
    not_false_eq_true, reduceCtorEq, hrdi, h0, h1, h2, h3, h4, h5, h6, h7, ite_true,
    Option.map_some, Option.some.injEq, exists_eq_left']
  simp only [stateAt_get _ _ (show 0 < 8 by decide), stateAt_get _ _ (show 1 < 8 by decide),
    stateAt_get _ _ (show 2 < 8 by decide), stateAt_get _ _ (show 3 < 8 by decide),
    stateAt_get _ _ (show 4 < 8 by decide), stateAt_get _ _ (show 5 < 8 by decide),
    stateAt_get _ _ (show 6 < 8 by decide), stateAt_get _ _ (show 7 < 8 by decide)]
  refine ⟨⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩, fun r hr => ?_,
    trivial, trivial, trivial⟩
  simp only [pubRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl <;>
    simp only [RegUpd.gpr_setReg_of_ne, not_false_eq_true, reduceCtorEq]

/-- Eight 32-bit words written to consecutive addresses. -/
def writeState (m : Mem) (p : Addr) (v : HashValue) : Mem :=
  ((((((((m.writeW (p + BitVec.ofInt 64 ((4 * 0 : Nat) : Int)) v[0]).writeW
    (p + BitVec.ofInt 64 ((4 * 1 : Nat) : Int)) v[1]).writeW
    (p + BitVec.ofInt 64 ((4 * 2 : Nat) : Int)) v[2]).writeW
    (p + BitVec.ofInt 64 ((4 * 3 : Nat) : Int)) v[3]).writeW
    (p + BitVec.ofInt 64 ((4 * 4 : Nat) : Int)) v[4]).writeW
    (p + BitVec.ofInt 64 ((4 * 5 : Nat) : Int)) v[5]).writeW
    (p + BitVec.ofInt 64 ((4 * 6 : Nat) : Int)) v[6]).writeW
    (p + BitVec.ofInt 64 ((4 * 7 : Nat) : Int)) v[7])

set_option simprocs false in
theorem stateAt_writeState (m : Mem) (p : Addr) (v : HashValue) : stateAt (writeState m p v) p = v := by
  apply stateAt_eq
  intro k hk
  simp only [writeState]
  rcases (by bdd_omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with h | h | h | h | h | h | h | h <;> subst h <;>
  simp (disch := decide) only [Mem.readW_writeW_self32, readW_writeW_word]

theorem frame_writeState {s₀ : State} {m m' : Mem} (h : Frame [stR s₀] m m') (v : HashValue) :
    Frame [stR s₀] m (writeState m' (st s₀) v) := by
  have c : ∀ k, k < 8 → (stR s₀).Contains (st s₀ + BitVec.ofInt 64 ((4 * k : Nat) : Int)) (32 / 8) :=
    fun k hk => contains_offset' (by bdd_omega) (by bdd_omega)
  simp only [writeState]
  refine (((((((h.writeW ?_ _ (c 0 ?_)).writeW ?_ _ (c 1 ?_)).writeW ?_ _ (c 2 ?_)).writeW ?_ _
    (c 3 ?_)).writeW ?_ _ (c 4 ?_)).writeW ?_ _ (c 5 ?_)).writeW ?_ _ (c 6 ?_)).writeW ?_ _ (c 7 ?_) <;>
  simp

theorem update_ok {s₀ : State} (hp : Pre s₀) {s : State} (V H : HashValue) (hv : Vars 0 s V)
    (hrdi : s.gpr .rdi = st s₀) (hrd : s.rd = s₀.rd) (hwr : s.wr = s₀.wr)
    (hH : ∀ k : Nat, (hk : k < 8) →
      s.mem.readW (st s₀ + BitVec.ofInt 64 ((4 * k : Nat) : Int)) 32 = H[k]) :
    WP isa (.block update) s fun s' =>
      s'.mem = writeState s.mem (st s₀) (Vector.zipWith (· ^^^ ·) V H) ∧
      (∀ r ∈ pubRegs, s'.gpr r = s.gpr r) ∧
      s'.rd = s.rd ∧ s'.wr = s.wr := by
  have hin : ∀ k : Nat, k < 8 →
      InRegions (s.rd ++ s.wr) (st s₀ + BitVec.ofInt 64 ((4 * k : Nat) : Int)) 4 := by
    rw [hrd, hwr]; exact fun k hk => hp.in_state hk
  have hout : ∀ k : Nat, k < 8 →
      InRegions s.wr (st s₀ + BitVec.ofInt 64 ((4 * k : Nat) : Int)) 4 := by
    rw [hwr]; exact fun k hk => hp.out_state hk
  have i0 := hin 0 (by decide); have i1 := hin 1 (by decide); have i2 := hin 2 (by decide)
  have i3 := hin 3 (by decide); have i4 := hin 4 (by decide); have i5 := hin 5 (by decide)
  have i6 := hin 6 (by decide); have i7 := hin 7 (by decide)
  have o0 := hout 0 (by decide); have o1 := hout 1 (by decide); have o2 := hout 2 (by decide)
  have o3 := hout 3 (by decide); have o4 := hout 4 (by decide); have o5 := hout 5 (by decide)
  have o6 := hout 6 (by decide); have o7 := hout 7 (by decide)
  have m0 := hH 0 (by decide); have m1 := hH 1 (by decide); have m2 := hH 2 (by decide)
  have m3 := hH 3 (by decide); have m4 := hH 4 (by decide); have m5 := hH 5 (by decide)
  have m6 := hH 6 (by decide); have m7 := hH 7 (by decide)
  rw [vars0] at hv
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7⟩ := hv
  apply WP.of_runBlock
  rw [update_eq]
  simp only [runBlock_cons, runStep_some,
    runBlock_nil, reduceExec, execAlu32, readSrc32,
    isa, ea_at, State.load32, State.store32, State.setReg32, RegUpd.gpr_setReg_self,
    RegUpd.gpr_setReg_of_ne, RegUpd.mem_setReg, RegUpd.rd_setReg, RegUpd.wr_setReg,
    RegUpd.gpr_arithFlags, RegUpd.mem_arithFlags, RegUpd.rd_arithFlags, RegUpd.wr_arithFlags,
    not_false_eq_true, reduceCtorEq, hrdi, i0, i1, i2, i3,
    i4, i5, i6, i7, o0, o1, o2, o3, o4, o5, o6, o7,
    m0, m1, m2, m3, m4, m5, m6, m7, v0, v1, v2, v3, v4, v5, v6, v7, ite_true,
    RegUpd.setWidth_setWidth_32,
    Option.bind_some, Option.some.injEq, exists_eq_left']
  refine ⟨?_, ?_, trivial, trivial⟩
  · simp only [writeState, Vector.getElem_zipWith]
  · intro r hr
    simp only [pubRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;>
      simp only [RegUpd.gpr_setReg_of_ne, RegUpd.gpr_arithFlags, not_false_eq_true, reduceCtorEq]

theorem advance_ok {s₀ : State} (hp : Pre s₀) {s : State} (hrcx : s.gpr .rcx = scr s₀)
    (hwr : s.wr = s₀.wr) {c : BitVec 64} (hc : s.mem.readW (leftA s₀) 64 = c) :
    WP isa (.block advance) s fun s' =>
      s'.mem = s.mem.writeW (leftA s₀) (c - 1) ∧ s'.gpr .rsi = s.gpr .rsi + 64 ∧
      s'.zf = some (c - 1 == 0) ∧
      s'.gpr .rdi = s.gpr .rdi ∧ s'.gpr .rcx = s.gpr .rcx ∧ s'.gpr .rsp = s.gpr .rsp ∧
      s'.gpr .rbp = s.gpr .rbp ∧ s'.rd = s.rd ∧ s'.wr = s.wr := by
  have hr : scrR s₀ ∈ s.wr := by simp [hwr, hp.wr]
  have hk : (scrR s₀).Contains (leftA s₀) 8 := Offset.contains_base _ (by decide) (by decide)
  have ho : InRegions s.wr (leftA s₀) 8 := ⟨_, hr, hk⟩
  have hi : InRegions (s.rd ++ s.wr) (leftA s₀) 8 := ⟨_, List.mem_append_right _ hr, hk⟩
  have ha : ∀ s' : State, s'.gpr .rcx = scr s₀ → s'.ea left = leftA s₀ := fun s' h => by
    rw [left, ea_at, ofInt_natCast, h]
  apply WP.of_runBlock
  simp only [advance, T0, runBlock_cons, runStep_some, runBlock_nil, reduceExec, execAlu, readSrc, isa, ha,
    State.load64, State.store64, RegUpd.gpr_setReg_self, RegUpd.gpr_setReg_of_ne, RegUpd.mem_setReg,
    RegUpd.rd_setReg, RegUpd.wr_setReg, RegUpd.gpr_arithFlags, RegUpd.mem_arithFlags, RegUpd.rd_arithFlags,
    RegUpd.wr_arithFlags, RegUpd.zf_setReg, RegUpd.zf_arithFlags, not_false_eq_true, reduceCtorEq, hrcx, hi, ho, hc,
    ite_true, Option.map_some, Option.bind_some, Option.some.injEq, exists_eq_left']
  have e64 : BitVec.signExtend 64 (64 : BitVec 32) = 64 := by decide
  have e1 : BitVec.signExtend 64 (1 : BitVec 32) = 1 := by decide
  exact ⟨by rw [e1], by rw [e64], by rw [e1], trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem saved_frame {s₀ : State} (hp : Pre s₀) {m m' : Mem} (h : Saved s₀ m)
    (hf : Frame [winRegion (scr s₀)] m m' ∨ Frame [stR s₀] m m') : Saved s₀ m' := by
  rcases hf with hf | hf <;> refine Spill.Saved.frame h hf fun p hp' r hr => ?_ <;>
    rw [List.mem_singleton.mp hr] <;> have := saved_bound p hp'
  · exact Offset.disjoint_base _ (by bdd_omega) (by bdd_omega)
  · exact Region.Disjoint.sub_left hp.st_scr.symm (Offset.sub_base _ (by bdd_omega))

theorem compressBlocks_succ (H : HashValue) (m : Mem) (p : Addr) (i : Nat) :
    compressBlocks H m p (i + 1) =
      compress (compressBlocks H m p i) (blockAt m (p + BitVec.ofNat 64 (64 * i))) := by
  simp [compressBlocks, List.range_succ, List.foldl_append]

theorem blk_word {s₀ : State} (i t : Nat) (ht : t < 16) :
    bswap32 (s₀.mem.readW (blkAddr s₀ i + BitVec.ofInt 64 ((4 * t : Nat) : Int)) 32) =
      W (blk s₀ i) t := by
  rw [W_lt _ ht, bswap32_readW, ofInt_natCast]
  simp only [blk, blockAt, parseBlock]
  rw [show blkAddr s₀ i + BitVec.ofNat 64 (4 * t) + 1 = blkAddr s₀ i + BitVec.ofNat 64 (4 * t + 1) from
      Offset.add_add _ _ 1,
    show blkAddr s₀ i + BitVec.ofNat 64 (4 * t + 1) + 1 = blkAddr s₀ i + BitVec.ofNat 64 (4 * t + 2) from
      Offset.add_add _ _ 1,
    show blkAddr s₀ i + BitVec.ofNat 64 (4 * t + 2) + 1 = blkAddr s₀ i + BitVec.ofNat 64 (4 * t + 3) from
      Offset.add_add _ _ 1]

theorem win_sub (p : Addr) : Region.Sub (winRegion p) ⟨p, 112⟩ := Region.sub_prefix (by bdd_omega)

/-- The state's new value, and the step to the next block, after the rounds have
left the working variables `V` in the registers. -/
theorem tail_ok {s₀ : State} (hp : Pre s₀) {i : Nat} (hi : i < nb s₀) {s s₂ : State}
    (hL : LInv s₀ i s) (V : HashValue) (hv : Vars 0 s₂ V) (hpub : ∀ r ∈ pubRegs, s₂.gpr r = s.gpr r)
    (hrd : s₂.rd = s.rd) (hwr : s₂.wr = s.wr) (hf : Frame [winRegion (scr s₀)] s.mem s₂.mem) :
    WP isa (.block (update ++ advance)) s₂ fun s₃ =>
      s₃.gpr .rdi = st s₀ ∧ s₃.gpr .rcx = scr s₀ ∧ s₃.gpr .rsp = s₀.gpr .rsp ∧
      s₃.gpr .rbp = s₀.gpr .rbp ∧ s₃.gpr .rsi = blkAddr s₀ i + 64 ∧ s₃.rd = s₀.rd ∧ s₃.wr = s₀.wr ∧
      s₃.mem = (writeState s₂.mem (st s₀) (Vector.zipWith (· ^^^ ·) V (stateAt s.mem (st s₀)))).writeW
        (leftA s₀) (BitVec.ofNat 64 (nb s₀ - (i + 1))) ∧
      s₃.zf = some (BitVec.ofNat 64 (nb s₀ - (i + 1)) == 0) := by
  have hst : ∀ r' ∈ [winRegion (scr s₀)], (stR s₀).Disjoint r' := by
    simpa using Region.Disjoint.sub_right hp.st_scr (win_sub _)
  have hcnt : ∀ r' ∈ [winRegion (scr s₀)], (⟨leftA s₀, 8⟩ : Region).Disjoint r' := by
    simpa using Offset.disjoint_base (scr s₀) (by decide) (by decide)
  have hcst : ∀ r' ∈ [stR s₀], (⟨leftA s₀, 8⟩ : Region).Disjoint r' := by
    simpa using Region.Disjoint.sub_left hp.st_scr.symm (Offset.sub_base _ (by decide))
  rw [WP.block_append_iff]
  refine WP.mono (update_ok hp V (stateAt s.mem (st s₀)) hv ((hpub .rdi (by decide)).trans hL.rdi)
    (hrd.trans hL.rd) (hwr.trans hL.wr) fun k hk => ?_) fun sᵤ ⟨hmᵤ, hpubᵤ, hrdᵤ, hwrᵤ⟩ => ?_
  · rw [hf.readW (contains_offset' (by bdd_omega) (by bdd_omega)) hst (by decide),
      stateAt_get _ _ hk]
  have pub : ∀ r ∈ pubRegs, sᵤ.gpr r = s.gpr r := fun r hr => (hpubᵤ r hr).trans (hpub r hr)
  have hleft : sᵤ.mem.readW (leftA s₀) 64 = BitVec.ofNat 64 (nb s₀ - i) := by
    rw [hmᵤ, (frame_writeState (Frame.refl _ _) _).readW (Region.contains_self _ _) hcst (by decide),
      hf.readW (Region.contains_self _ _) hcnt (by decide), hL.left]
  refine WP.mono (advance_ok hp ((pub .rcx (by decide)).trans hL.rcx)
    (hwrᵤ.trans (hwr.trans hL.wr)) hleft) fun s₃ h₃ => ?_
  rw [show BitVec.ofNat 64 (nb s₀ - i) - 1 = BitVec.ofNat 64 (nb s₀ - (i + 1)) by
    rw [show (1 : BitVec 64) = BitVec.ofNat 64 1 from rfl, Offset.ofNat_sub_ofNat (by bdd_omega),
      Nat.sub_sub]] at h₃
  obtain ⟨hm₃, hrsi₃, hzf₃, hrdi₃, hrcx₃, hrsp₃, hrbp₃, hrd₃, hwr₃⟩ := h₃
  exact ⟨hrdi₃.trans ((pub .rdi (by decide)).trans hL.rdi), hrcx₃.trans ((pub .rcx (by decide)).trans hL.rcx),
    hrsp₃.trans ((pub .rsp (by decide)).trans hL.rsp), hrbp₃.trans ((pub .rbp (by decide)).trans hL.rbp),
    by rw [hrsi₃, pub .rsi (by decide), hL.rsi], hrd₃.trans (hrdᵤ.trans (hrd.trans hL.rd)),
    hwr₃.trans (hwrᵤ.trans (hwr.trans hL.wr)), by rw [hm₃, hmᵤ], hzf₃⟩

/-- What the memory holds after a block. -/
theorem tail_mem {s₀ : State} (hp : Pre s₀) {m m₂ : Mem} (c : BitVec 64) (V : HashValue)
    (hm : Frame [stR s₀, scrR s₀] s₀.mem m) (hs : Saved s₀ m)
    (hf : Frame [winRegion (scr s₀)] m m₂) :
    Frame [stR s₀, scrR s₀] s₀.mem ((writeState m₂ (st s₀) V).writeW (leftA s₀) c) ∧
    stateAt ((writeState m₂ (st s₀) V).writeW (leftA s₀) c) (st s₀) = V ∧
    Saved s₀ ((writeState m₂ (st s₀) V).writeW (leftA s₀) c) := by
  have hw : Frame [stR s₀] m₂ (writeState m₂ (st s₀) V) := frame_writeState (Frame.refl _ _) V
  have hV := stateAt_writeState m₂ (st s₀) V
  generalize writeState m₂ (st s₀) V = m₃ at hw hV ⊢
  refine ⟨?_, ?_, ?_⟩
  · refine ((hm.trans (hf.sub fun r hr => ⟨scrR s₀, by simp, ?_⟩)).trans
      (hw.sub fun r hr => ⟨r, by simp [List.mem_singleton.mp hr], fun _ h => h⟩)).writeW
      (List.mem_cons_of_mem _ (List.mem_singleton_self _)) _ (Offset.contains_base _ (by decide) (by decide))
    rw [List.mem_singleton.mp hr]; exact win_sub _
  · have hc : Frame [⟨leftA s₀, 8⟩] m₃ (m₃.writeW (leftA s₀) c) :=
      (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Region.contains_self _ _)
    refine (stateAt_eq fun k hk => ?_).trans hV
    rw [hc.readW (contains_offset' (by bdd_omega) (by bdd_omega)) (r := stR s₀)
      (by simpa using Region.Disjoint.sub_right hp.st_scr (Offset.sub_base _ (by decide)))
      (by decide), stateAt_get _ _ hk]
  · exact Spill.Saved.writeW (saved_frame hp (saved_frame hp hs (.inl hf)) (.inr hw)) _
      (by decide) (by decide) (by decide)

theorem body_ok {s₀ : State} (hp : Pre s₀) {i : Nat} (hi : i < nb s₀) {s : State}
    (hL : LInv s₀ i s) :
    WP isa body s fun s' =>
      (eval .ne s' = some false ∧ Common s₀ (nb s₀) s') ∨
      (eval .ne s' = some true ∧ i + 1 < nb s₀ ∧ LInv s₀ (i + 1) s') := by
  refine WP.seq (WP.mono (load_ok hp hL.rdi hL.rd hL.wr) fun s₁ ⟨hv₁, hpub₁, hrd₁, hwr₁, hm₁⟩ => ?_)
  have hwin : ∀ r' ∈ [winRegion (scr s₀)], (blR s₀).Disjoint r' := by
    simpa using Region.Disjoint.sub_right hp.blk_scr (win_sub _)
  have hblk : ∀ m, Frame [winRegion (scr s₀)] s₁.mem m → ∀ t : Nat, t < 16 →
      bswap32 (m.readW (blkAddr s₀ i + BitVec.ofInt 64 ((4 * t : Nat) : Int)) 32) = W (blk s₀ i) t := by
    intro m hm t ht
    rw [hm.readW (hp.blk_contains hi ht) hwin (by decide), hm₁,
      hL.frame.readW (hp.blk_contains hi ht) (by simpa using ⟨hp.blk_st, hp.blk_scr⟩) (by decide)]
    exact blk_word i t ht
  have hrsi₁ : s₁.gpr .rsi = blkAddr s₀ i := (hpub₁ .rsi (by decide)).trans hL.rsi
  have hrcx₁ : s₁.gpr .rcx = scr s₀ := (hpub₁ .rcx (by decide)).trans hL.rcx
  rw [← hrsi₁] at hblk
  refine WP.seq (WP.mono (rounds_ok (H := stateAt s.mem (st s₀)) (M := blk s₀ i) (scr := scr s₀) (sB := s₁) hrcx₁
    (by rw [hrd₁, hwr₁, hL.rd, hL.wr]; exact hp.in_slot)
    (by rw [hwr₁, hL.wr]; exact hp.out_slot)
    (fun t ht => by rw [hrd₁, hwr₁, hL.rd, hL.wr, hrsi₁]; exact hp.in_blk hi ht) hblk hv₁ 16 (Nat.le_refl _))
    fun sF hF => ?_)
  -- the loop
  refine WP.seq (WP.mono (toLoop_ok sF) fun sL ⟨hrsiL, hgL, hxL, hmL, hrdL, hwrL⟩ => ?_)
  have hrdL' : sL.rd = s₀.rd := by rw [hrdL, hF.rd, hrd₁, hL.rd]
  have hwrL' : sL.wr = s₀.wr := by rw [hwrL, hF.wr, hwr₁, hL.wr]
  have hpubL : ∀ r ∈ pubRegs, r ≠ .rsi → sL.gpr r = s.gpr r := fun r hr h => by
    rw [hgL r h, hF.pub r hr, hpub₁ r hr]
  refine WP.seq (WP.mono (loop_ok (H := stateAt s.mem (st s₀)) (M := blk s₀ i) (scr := scr s₀)
    ((hpubL .rcx (by decide) (by decide)).trans hL.rcx)
    (by rw [hrdL', hwrL']; exact hp.in_slot) (by rw [hwrL']; exact hp.out_slot) hrsiL
    ⟨vars_step rfl hF.vars hgL, fun _ _ _ => rfl, rfl, rfl, rfl, Frame.refl _ _, by rw [hmL]; exact hF.win⟩)
    fun sR hR => ?_)
  -- the block's address back, the state's new value and the next block
  rw [WP.block_append_iff]
  refine WP.mono (leave_ok sR) fun s₂ ⟨hrsi₂, hg₂, hm₂, hrd₂, hwr₂⟩ => ?_
  have hf₂ : Frame [winRegion (scr s₀)] s.mem s₂.mem := by
    rw [hm₂, ← hm₁]; exact hF.frame.trans (hmL ▸ hR.frame)
  have hpub₂ : ∀ r ∈ pubRegs, s₂.gpr r = s.gpr r := fun r hr => by
    by_cases h : r = .rsi
    · rw [h, hrsi₂, hR.xmm, hxL, hF.pub .rsi (by decide), hpub₁ .rsi (by decide)]
    · rw [hg₂ r h, hR.pub r hr h, hpubL r hr h]
  refine WP.mono (tail_ok hp hi hL _ (vars_step rfl hR.vars hg₂) hpub₂
    (by rw [hrd₂, hR.rd, hrdL', hL.rd]) (by rw [hwr₂, hR.wr, hwrL', hL.wr]) hf₂) fun s₃ h₃ => ?_
  obtain ⟨hrdi, hrcx, hrsp, hrbp, hrsi, hrd, hwr, hm, hzf⟩ := h₃
  obtain ⟨hF, hS, hV⟩ := tail_mem hp (BitVec.ofNat 64 (nb s₀ - (i + 1))) _ hL.frame hL.saved hf₂
  rw [← hm] at hF hS hV
  have hcommon : Common s₀ (i + 1) s₃ := by
    refine ⟨hrdi, hrcx, hrsp, hrbp, hrd, hwr, hF, ?_, hV⟩
    rw [hS, compressBlocks_succ, ← hL.state]
    rfl
  have hev : eval .ne s₃ = some (!(BitVec.ofNat 64 (nb s₀ - (i + 1)) == 0)) := by
    simp [eval, hzf]
  by_cases hlast : i + 1 = nb s₀
  · left
    refine ⟨by rw [hev, hlast]; simp, hlast ▸ hcommon⟩
  · right
    have hne : nb s₀ - (i + 1) ≠ 0 := by bdd_omega
    refine ⟨?_, by bdd_omega, { hcommon with rsi := ?_, left := ?_ }⟩
    · rw [hev]
      have := hp.nb_lt
      have h0 : BitVec.ofNat 64 (nb s₀ - (i + 1)) ≠ 0 := by
        intro h
        have h' := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by bdd_omega)] at h'
        exact hne h'
      simpa using h0
    · rw [hrsi]
      exact (Offset.add_add _ _ 64).trans
        (congrArg (bp s₀ + ·) (congrArg (BitVec.ofNat 64) (by bdd_omega)))
    · rw [hm]; exact Mem.readW_writeW_self64 _ _ _

/-! ## Prologue and epilogue -/

/-- The memory after the prologue. -/
abbrev saveMem (s₀ : State) : Mem :=
  (Spill.saveMem s₀.mem (scr s₀) s₀.gpr saved).writeW (leftA s₀) (s₀.gpr .rdx)

theorem save_ok {s₀ : State} (hp : Pre s₀) :
    WP isa (.block (save ++ ([.store left .rdx, .alu .test .rdx (.reg .rdx)] : List Instr))) s₀ fun s₁ =>
      s₁.gpr = s₀.gpr ∧ s₁.rd = s₀.rd ∧ s₁.wr = s₀.wr ∧ s₁.mem = saveMem s₀ ∧
      s₁.zf = some (s₀.gpr .rdx &&& s₀.gpr .rdx == 0) := by
  rw [WP.block_append_iff]
  refine WP.mono (Spill.save_ok .rcx saved s₀ fun p hp' => ?_) fun s₁ ⟨hg, hrd, hwr, hm⟩ => ?_
  · have := saved_bound p hp'
    exact ⟨scrR s₀, by simp [hp.wr], Offset.contains_base _ (by bdd_omega) (by bdd_omega)⟩
  · have ho : InRegions s₁.wr (leftA s₀) 8 :=
      ⟨scrR s₀, by simp [hwr, hp.wr], Offset.contains_base _ (by decide) (by decide)⟩
    have ha : s₁.ea left = leftA s₀ := by rw [left, ea_at, ofInt_natCast, hg]
    apply WP.of_runBlock
    simp only [runBlock_cons, runStep_some, runBlock_nil, reduceExec, execAlu, readSrc, arithFlags, ha,
      State.store64, ho, ite_true, State.setFlags, Option.bind_some, Option.some.injEq, exists_eq_left']
    exact ⟨hg, hrd, hwr, by rw [hm, hg], by rw [hg]⟩

theorem saveMem_saved {s₀ : State} : Saved s₀ (saveMem s₀) :=
  (Spill.saveMem_saved _ _ _ _ (by decide)).writeW _ (by decide) (by decide) (by decide)

theorem saveMem_frame {s₀ : State} : Frame [scrR s₀] s₀.mem (saveMem s₀) :=
  (Spill.saveMem_frame_base _ _ _ _ (fun p hp => by have := saved_bound p hp; omega_using [this])
    (by decide)).writeW (List.mem_singleton_self _) _ (Offset.contains_base _ (by decide) (by decide))

theorem common_zero {s₀ : State} (hp : Pre s₀) {s₁ : State} (hg : s₁.gpr = s₀.gpr)
    (hrd : s₁.rd = s₀.rd) (hwr : s₁.wr = s₀.wr) (hm : s₁.mem = saveMem s₀) : Common s₀ 0 s₁ := by
  refine ⟨by rw [hg], by rw [hg], by rw [hg], by rw [hg], hrd, hwr, ?_, ?_, by rw [hm]; exact saveMem_saved⟩
  · rw [hm]; exact saveMem_frame.sub fun r hr => ⟨r, by simp at hr; simp [hr], fun _ h => h⟩
  · rw [hm]
    apply stateAt_eq
    intro k hk
    rw [saveMem_frame.readW (contains_offset' (off := 4 * k) (len := 32) (by bdd_omega) (by bdd_omega))
      (by simpa using hp.st_scr)
      (by decide), ← stateAt_get _ _ hk]
    rfl

theorem restore_ok {s₀ : State} (hp : Pre s₀) {s : State} (hc : Common s₀ (nb s₀) s) :
    WP isa (.block restore) s fun s' =>
      gprPreserved s₀ s' ∧ Proof.Sm3.compressX86_64.post s₀ s' := by
  have hret : s.mem.readW (s₀.gpr .rsp) 64 = s₀.mem.readW (s₀.gpr .rsp) 64 :=
    hc.frame.readW (Region.contains_self _ _) (by simpa using ⟨hp.ret_st, hp.ret_scr⟩) (by decide)
  refine WP.mono (Spill.restore_ok .rcx saved s₀.gpr s (by decide) (fun p hp' => ?_)
    (by rw [hc.rcx]; exact hc.saved)) fun s' ⟨h₁, h₂, hm, _⟩ => ?_
  · have := saved_bound p hp'
    rw [hc.rcx, hc.rd, hc.wr]
    exact ⟨scrR s₀, by simp [hp.wr], Offset.contains_base _ (by bdd_omega) (by bdd_omega)⟩
  · exact ⟨⟨Spill.calleeSaved_fp h₁ h₂ (by decide) hc.rsp hc.rbp, by rw [hm]; exact hret⟩,
      by show stateAt _ _ = _; rw [hm]; exact hc.state⟩

/-! ## The whole function -/

theorem correct {s₀ : State} (hp : Pre s₀) :
    WP isa compress s₀ fun s' => gprPreserved s₀ s' ∧ Proof.Sm3.compressX86_64.post s₀ s' := by
  refine WP.seq (WP.mono (save_ok hp) fun s₁ ⟨hg, hrd, hwr, hm, hzf⟩ => ?_)
  refine WP.seq (WP.mono (Q := Common s₀ (nb s₀)) ?_ fun s₂ hc => restore_ok hp hc)
  have hc₀ := common_zero hp hg hrd hwr hm
  refine WP.ite (s₀.gpr .rdx &&& s₀.gpr .rdx == 0) (by simp [eval, hzf]) (fun h => ?_) (fun h => ?_)
  · have h0 : nb s₀ = 0 := by simp at h; simp [nb, h]
    exact WP.block_nil (M := isa) (h0 ▸ hc₀)
  · have hpos : 0 < nb s₀ := by
      simp only [BitVec.and_self, beq_eq_false_iff_ne, ne_eq] at h
      exact Nat.pos_of_ne_zero fun h' => h (BitVec.eq_of_toNat_eq (by simpa using h'))
    let Inv : Nat → State → Prop := fun m s => ∃ i, m = nb s₀ - i ∧ i < nb s₀ ∧ LInv s₀ i s
    have hstep : ∀ m s, Inv m s → WP isa body s (fun s' =>
        (eval .ne s' = some false ∧ Common s₀ (nb s₀) s') ∨
        (eval .ne s' = some true ∧ ∃ m' < m, Inv m' s')) := by
      rintro m s ⟨i, rfl, hi, hL⟩
      refine WP.mono (body_ok hp hi hL) fun s' h => ?_
      rcases h with ⟨he, hc⟩ | ⟨he, hi', hL'⟩
      · exact .inl ⟨he, hc⟩
      · exact .inr ⟨he, nb s₀ - (i + 1), by bdd_omega, i + 1, rfl, hi', hL'⟩
    have hL₀ : LInv s₀ 0 s₁ :=
      { hc₀ with
        rsi := by rw [hg]; simp [blkAddr]
        left := by rw [hm]; exact (Mem.readW_writeW_self64 _ _ _).trans (by simp [nb]) }
    exact WP.loop (M := isa) Inv hstep (nb s₀) s₁ ⟨0, rfl, hpos, hL₀⟩

/-- A state satisfying the precondition (with no blocks). -/
def satState : State where
  gpr r := match r with
    | .rdi => 0x1000 | .rsi => 0x2000 | .rcx => 0x3000 | .rsp => 0x4000 | _ => 0
  cf := none
  zf := none
  sf := none
  of := none
  mem _ := 0
  rd := [⟨0x2000, 0⟩]
  wr := [⟨0x1000, 32⟩, ⟨0x3000, 112⟩]

theorem compress_verified :
    Verified X86_64.target Impl.Sm3.X86_64.compress Proof.Sm3.compressX86_64 := by
  refine ⟨fun s hs => ?_, ?_, ?_⟩
  · obtain ⟨t, s', he, h⟩ := correct (pre_of s hs)
    exact ⟨t, s', he, abiPreserved_of_exec (by lit_decide) he h.1, h.2⟩
  · exact VG.Taint.constantTime (A := taint) (X86_64.Taint.mdStart 32 112)
      (fun _ _ ⟨_, w₁, d₁, _⟩ ⟨_, w₂, d₂, _⟩ ⟨h1, h2, h3, h4⟩ =>
        X86_64.Taint.agree_mdStart (by decide) (by decide) w₁ d₁ w₂ d₂ h1 h2 h3 h4) (by taint_decide)
  · refine ⟨satState, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first
    | exact Offset.disjoint_of_le (by decide) (by decide)
    | exact Region.Disjoint.symm (Offset.disjoint_of_le (by decide) (by decide))

end VG.Proof.Sm3.X86_64
