module

public import VerifiedGarbage.Impl.TripleDes.X86_64.Common
public import VerifiedGarbage.Impl.TripleDes.X86_64.ExpandKey
public import VerifiedGarbage.Proof.Framework.Block
public import VerifiedGarbage.Proof.Framework.Mem
public import VerifiedGarbage.Proof.Framework.Semantics
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.PlainSimp
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Rc2.X86_64.Cbc.Steps
import VerifiedGarbage.Proof.Rc2.X86_64.Lit
import VerifiedGarbage.Proof.Rc2.X86_64.Lookup
import VerifiedGarbage.Proof.TripleDes.Schedule
import VerifiedGarbage.Proof.TripleDes.Word
import VerifiedGarbage.Proof.TripleDes.X86_64.Bytes
import VerifiedGarbage.Proof.TripleDes.X86_64.Key.Loop


/-! ## TripleDes.X86_64.Key.Copy -/

@[expose] public section

namespace VG.Proof.TripleDes.X86_64.Key

open VG VG.X86_64 VG.Impl.TripleDes.X86_64

 def copyCode (n : Nat) : List Instr :=
  (List.range n).flatMap fun j =>
    [.mov .rax (.mem (memOp .rdx (8 * j))), .store (memOp .rdx (256 + 8 * j)) .rax]

structure CopyPost (base : Addr) (s : State) (n : Nat) (s' : State) : Prop where
  keys : ∀ i < n, s'.mem.readW (base + BitVec.ofNat 64 (256 + 8 * i)) 64 =
    s.mem.readW (base + BitVec.ofNat 64 (8 * i)) 64
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr
  reg : ∀ r, r ≠ .rax → s'.gpr r = s.gpr r
  frame : Frame [⟨base + BitVec.ofNat 64 256, 128⟩] s.mem s'.mem

theorem copy_ok (s : State) (n : Nat) (hn : n ≤ 16)
    (hr : ∀ i < 16, InRegions (s.rd ++ s.wr) (s.gpr .rdx + BitVec.ofNat 64 (8 * i)) 8)
    (hw : ∀ i < 16, InRegions s.wr (s.gpr .rdx + BitVec.ofNat 64 (256 + 8 * i)) 8) :
    WP isa (.block (copyCode n)) s (CopyPost (s.gpr .rdx) s n) := by
  induction n with
  | zero =>
    apply WP.block_nil
    exact ⟨fun _ hi => by omega, rfl, rfl, fun _ _ => rfl, Frame.refl _ _⟩
  | succ n ih =>
    rw [copyCode, List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, WP.block_append_iff]
    apply WP.mono (ih (by omega_using [hn]))
    intro s₁ h₁
    have hbase : s₁.gpr .rdx = s.gpr .rdx := h₁.reg .rdx (by decide)
    have readable : InRegions (s₁.rd ++ s₁.wr) (s₁.gpr .rdx + BitVec.ofNat 64 (8 * n)) 8 := by
      rw [h₁.rd, h₁.wr, hbase]; exact hr n (by omega_using [hn])
    have writable : InRegions s₁.wr (s₁.gpr .rdx + BitVec.ofNat 64 (256 + 8 * n)) 8 := by
      rw [h₁.wr, hbase]; exact hw n (by omega_using [hn])
    obtain ⟨s₂, run₂, keep₂⟩ := VG.Proof.Rc2.X86_64.Cbc.copy64_ok s₁ .rdx .rdx
      (8 * n) (256 + 8 * n) (by decide) readable writable
    have source : s₁.mem.readW (s.gpr .rdx + BitVec.ofNat 64 (8 * n)) 64 =
        s.mem.readW (s.gpr .rdx + BitVec.ofNat 64 (8 * n)) 64 := by
      apply h₁.frame.readW (r := ⟨s.gpr .rdx + BitVec.ofNat 64 (8 * n), 8⟩)
        (Region.contains_self _ _) _ (by decide)
      intro r h
      obtain rfl := List.mem_singleton.mp h
      exact Offset.disjoint (s.gpr .rdx) (by omega_using [hn]) (by omega_using [hn]) (by decide)
    have mem₂ : s₂.mem = s₁.mem.writeW (s.gpr .rdx + BitVec.ofNat 64 (256 + 8 * n))
        (s.mem.readW (s.gpr .rdx + BitVec.ofNat 64 (8 * n)) 64) := by
      have hm := keep₂.mem
      rw [hbase, source] at hm
      exact hm
    refine WP.of_runBlock ⟨s₂, run₂, ⟨?_, keep₂.rd.trans h₁.rd, keep₂.wr.trans h₁.wr,
      fun r hr => (keep₂.reg r (by simpa only [List.mem_singleton] using hr)).trans (h₁.reg r hr), ?_⟩⟩
    · intro i hi
      rw [mem₂]
      by_cases he : i = n
      · subst i; exact Mem.readW_writeW_self64 _ _ _
      · rw [Mem.readW_writeW_sep (Offset.sep (s.gpr .rdx) (by omega_using [he]) (by omega_using [hn, hi]) (by omega_using [hn])) (by decide)]
        exact h₁.keys i (by omega_using [hi, he])
    · rw [mem₂]
      apply h₁.frame.writeW (List.mem_singleton_self _) _
      have hc := Offset.contains_base (s.gpr .rdx + BitVec.ofNat 64 256)
        (d := 8 * n) (n := 8) (k := 128) (by omega_using [hn]) (by omega_using [hn])
      rw [Offset.add_ofNat_add_ofNat] at hc
      exact hc

end VG.Proof.TripleDes.X86_64.Key

end

/-! ### `TripleDes.X86_64.Key.Load`, which only this module used -/

section

@[expose] public section

namespace VG.Proof.TripleDes.X86_64.Key

open VG VG.X86_64 VG.X86_64.RegUpd VG.Impl.TripleDes.X86_64
open VG.Proof.Rc2.X86_64 (offset_nat)

theorem readKey_ok (s : State) (offset : Nat)
    (hr : InRegions (s.rd ++ s.wr) (s.gpr .rdi + BitVec.ofNat 64 offset) 8) :
    ∃ s', runBlock isa [.mov .rax (.mem (memOp .rdi offset)), .bswap .rax] s = some s' ∧
      s'.gpr .rax = Spec.TripleDes.decodeBlock
        (Spec.TripleDes.blockAt s.mem (s.gpr .rdi + BitVec.ofNat 64 offset)) ∧
      s'.mem = s.mem ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧
      (∀ r, r ≠ .rax → s'.gpr r = s.gpr r) := by
  refine ⟨_, by
    simp only [runBlock_cons, runStep_some, runBlock_nil, exec, readSrc,
      State.load64, State.ea, memOp, offset_nat, hr, ite_true, Option.map_some,
      gpr_setReg_self]
    rfl, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [gpr_setReg_self]
    exact (decodeBlock_readW s.mem _).symm
  · simp only [mem_setReg]
  · simp only [rd_setReg]
  · simp only [wr_setReg]
  · intro r hr
    simp only [gpr_setReg, hr, ite_false]

def ptrCode (component : Nat) : List Instr :=
  [rr .r15 .rdx, .alu .add .r15 (.imm (BitVec.ofNat 32 (128 * component)))]

theorem componentOffset_word : ∀ c < 3,
    (BitVec.ofNat 32 (128 * c)).signExtend 64 = BitVec.ofNat 64 (128 * c) := by decide

theorem ptrCode_ok (s : State) (component : Nat) (hc : component < 3) :
    ∃ s', runBlock isa (ptrCode component) s = some s' ∧
      s'.gpr .r15 = s.gpr .rdx + BitVec.ofNat 64 (128 * component) ∧
      s'.mem = s.mem ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧
      (∀ r, r ≠ .r15 → s'.gpr r = s.gpr r) := by
  refine ⟨_, by
    simp only [ptrCode, rr, runBlock_cons, runStep_some, exec,
      readSrc, Option.map_some]
    rfl, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [gpr_setReg, gpr_arithFlags, ite_true]
    rw [componentOffset_word component hc]
  · simp only [mem_setReg, mem_arithFlags]
  · simp only [rd_setReg, rd_arithFlags]
  · simp only [wr_setReg, wr_arithFlags]
  · intro r hr
    simp only [gpr_setReg, gpr_arithFlags, hr, ite_false]

theorem split_ok (s : State) (x : BitVec 56) (hx : s.gpr .rbx = x.setWidth 64) :
    ∃ s', runBlock isa Impl.TripleDes.X86_64.Key.split s = some s' ∧
      s'.gpr .r12 = ((x >>> 28).setWidth 28).setWidth 64 ∧
      s'.gpr .r13 = (x.setWidth 28).setWidth 64 ∧ s'.gpr .r14 = 0 ∧
      s'.mem = s.mem ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧
      (∀ r, r ∉ [Reg.r12, .r13, .r14] → s'.gpr r = s.gpr r) := by
  refine ⟨_, by
    simp only [Impl.TripleDes.X86_64.Key.split, rr, imm, runBlock_cons, runStep_some, exec,
      execShift, readSrc, Option.map_some, gpr_setReg, ite_true]
    rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [gpr_setReg, gpr_arithFlags, gpr_setFlags, reduceCtorEq, ite_true, ite_false]
    rw [hx]
    exact VG.Proof.TripleDes.split28_upper x
  · simp only [gpr_setReg, gpr_arithFlags, gpr_setFlags, reduceCtorEq, ite_true, ite_false]
    rw [hx]
    change x.setWidth 64 &&& 0x0fffffff = _
    rw [VG.Proof.TripleDes.mask28]
    exact congrArg (BitVec.setWidth 64) (by simp only [BitVec.setWidth_setWidth_of_le x (by decide : 28 ≤ 64)])
  · simp only [gpr_setReg, gpr_arithFlags, reduceCtorEq, ite_true, ite_false]
    rfl
  · simp only [mem_setReg, mem_arithFlags, mem_setFlags]
  · simp only [rd_setReg, rd_arithFlags, rd_setFlags]
  · simp only [wr_setReg, wr_arithFlags, wr_setFlags]
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [gpr_setReg, gpr_arithFlags, gpr_setFlags, hr.1, hr.2.1, hr.2.2, ite_false]

/-- What a key's prefix (`Impl.TripleDes.X86_64.Key.keyPrefix`) leaves: the key's word and
the address of its schedule. -/
structure PrefixPost (key : BitVec 64) (component : Nat) (s s' : State) : Prop where
  key : s'.gpr .rax = key
  ptr : s'.gpr .r15 = s.gpr .rdx + BitVec.ofNat 64 (128 * component)
  mem : s'.mem = s.mem
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr
  reg : ∀ r ∈ [Reg.rdi, .rsi, .rdx, .rcx, .rsp], s'.gpr r = s.gpr r

theorem prefix_ok (s : State) (offset component : Nat) (hc : component < 3)
    (hr : InRegions (s.rd ++ s.wr) (s.gpr .rdi + BitVec.ofNat 64 offset) 8) :
    WP isa (.block (Impl.TripleDes.X86_64.Key.keyPrefix offset component)) s
      (PrefixPost (Spec.TripleDes.decodeBlock
        (Spec.TripleDes.blockAt s.mem (s.gpr .rdi + BitVec.ofNat 64 offset))) component s) := by
  have code : Impl.TripleDes.X86_64.Key.keyPrefix offset component =
      ([.mov .rax (.mem (memOp .rdi offset)), .bswap .rax] : List Instr) ++ ptrCode component := rfl
  rw [code, WP.block_append_iff]
  obtain ⟨s₁, run₁, key₁, mem₁, rd₁, wr₁, reg₁⟩ := readKey_ok s offset hr
  refine WP.of_runBlock ⟨s₁, run₁, ?_⟩
  obtain ⟨s₂, run₂, ptr₂, mem₂, rd₂, wr₂, reg₂⟩ := ptrCode_ok s₁ component hc
  refine WP.of_runBlock ⟨s₂, run₂, ⟨(reg₂ .rax (by decide)).trans key₁, ?_, mem₂.trans mem₁,
    rd₂.trans rd₁, wr₂.trans wr₁, ?_⟩⟩
  · rw [ptr₂, reg₁ .rdx (by decide)]
  · intro r hr
    have unused : ∀ r ∈ [Reg.rdi, .rsi, .rdx, .rcx, .rsp], r ≠ .r15 ∧ r ≠ .rax := by decide
    exact (reg₂ r (unused r hr).1).trans (reg₁ r (unused r hr).2)

/-- What the first block of a key's schedule leaves: C and D, the halves of PC-1 of the
key, and the round counter. -/
structure SplitPost (key : BitVec 64) (s s' : State) : Prop where
  c : s'.gpr .r12 =
    (((Spec.TripleDes.permute Spec.TripleDes.pc1 key) >>> 28).setWidth 28).setWidth 64
  d : s'.gpr .r13 = ((Spec.TripleDes.permute Spec.TripleDes.pc1 key).setWidth 28).setWidth 64
  counter : s'.gpr .r14 = 0
  mem : s'.mem = s.mem
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr
  ptr : s'.gpr .r15 = s.gpr .r15
  reg : ∀ r ∈ [Reg.rdi, .rsi, .rdx, .rcx, .rsp], s'.gpr r = s.gpr r

theorem pc1Split_ok (s : State) (key : BitVec 64) (hk : s.gpr .rax = key) :
    WP isa (.block (permuteCode Spec.TripleDes.pc1 64 .rbx .rax .rbp ++
      Impl.TripleDes.X86_64.Key.split)) s (SplitPost key s) := by
  rw [WP.block_append_iff]
  obtain ⟨s₁, run₁, word₁, rd₁, wr₁, mem₁, reg₁⟩ := pc1_ok s
  refine WP.of_runBlock ⟨s₁, run₁, ?_⟩
  rw [hk] at word₁
  obtain ⟨s₂, run₂, c₂, d₂, counter₂, mem₂, rd₂, wr₂, reg₂⟩ := split_ok s₁ _ word₁
  refine WP.of_runBlock ⟨s₂, run₂, ⟨c₂, d₂, counter₂, mem₂.trans mem₁, rd₂.trans rd₁,
    wr₂.trans wr₁, ?_, ?_⟩⟩
  · have hcheck : ((instrs keyPermutation1.lit).all fun op => op.dst != some .r15) = true := by
      lit_decide
    exact (reg₂ .r15 (by decide)).trans (reg₁ .r15 hcheck)
  · intro r hr
    have unused : ∀ r ∈ [Reg.rdi, .rsi, .rdx, .rcx, .rsp], r ∉ [Reg.r12, .r13, .r14] := by decide
    have hcheck : ∀ r ∈ [Reg.rdi, .rsi, .rdx, .rcx, .rsp],
        ((instrs keyPermutation1.lit).all fun op => op.dst != some r) = true := by lit_decide
    exact (reg₂ r (unused r hr)).trans (reg₁ r (hcheck r hr))

end VG.Proof.TripleDes.X86_64.Key

end

end

@[expose] public section

namespace VG.Proof.TripleDes.X86_64.Key

open VG VG.X86_64

structure ComponentPost (keys : Spec.TripleDes.DesSchedule) (base : Addr) (s s' : State) : Prop where
  keys : ∀ i < 16, s'.mem.readW (base + BitVec.ofNat 64 (8 * i)) 64 = (keys.getD i 0).setWidth 64
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr
  reg : ∀ r ∈ [Reg.rdi, .rsi, .rdx, .rcx, .rsp], s'.gpr r = s.gpr r
  frame : Frame [⟨base, 128⟩] s.mem s'.mem

theorem component_ok (s : State) (offset component : Nat) (hc : component < 3)
    (hr : InRegions (s.rd ++ s.wr) (s.gpr .rdi + BitVec.ofNat 64 offset) 8)
    (hw : ∀ j < 16, InRegions s.wr
      (s.gpr .rdx + BitVec.ofNat 64 (128 * component) + BitVec.ofNat 64 (8 * j)) 8) :
    WP isa (Impl.TripleDes.X86_64.Key.component offset component) s
      (ComponentPost (Spec.TripleDes.expandDesKey (Spec.TripleDes.decodeBlock
        (Spec.TripleDes.blockAt s.mem (s.gpr .rdi + BitVec.ofNat 64 offset))))
        (s.gpr .rdx + BitVec.ofNat 64 (128 * component)) s) := by
  rw [Impl.TripleDes.X86_64.Key.component, Impl.TripleDes.X86_64.Key.schedule]
  apply WP.seq
  apply WP.mono (prefix_ok s offset component hc hr)
  intro s₁ h₁
  apply WP.seq
  apply WP.mono (pc1Split_ok s₁ _ h₁.key)
  intro s₂ h₂
  have writes : ∀ j < 16, InRegions s₂.wr
      (s.gpr .rdx + BitVec.ofNat 64 (128 * component) + BitVec.ofNat 64 (8 * j)) 8 := by
    rw [h₂.wr, h₁.wr]; exact hw
  have ptr : s₂.gpr .r15 = s.gpr .rdx + BitVec.ofNat 64 (128 * component) :=
    h₂.ptr.trans h₁.ptr
  apply WP.mono (loop_ok _ _ s₂ writes h₂.c h₂.d h₂.counter ptr)
  intro s₃ h₃
  refine ⟨?_, h₃.rd.trans (h₂.rd.trans h₁.rd), h₃.wr.trans (h₂.wr.trans h₁.wr),
    fun r hr => (h₃.reg r hr).trans ((h₂.reg r hr).trans (h₁.reg r hr)), ?_⟩
  · intro i hi
    rw [VG.Proof.TripleDes.expandDesKey_prefix, VG.Proof.TripleDes.vector_getD _ i hi 0]
    exact h₃.keys i hi hi
  · rw [← h₁.mem, ← h₂.mem]
    exact h₃.frame

end VG.Proof.TripleDes.X86_64.Key
