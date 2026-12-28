module

public import VerifiedGarbage.Proof.Ffdh.X86.VettedValidation.State
import VerifiedGarbage.Proof.Framework.CallLay
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Mont.X86.Instr
public import VerifiedGarbage.Proof.RsaPkcs1Sig.X86.Compare
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.Framework.X86.Syms

/-! ### `Ffdh.X86.VettedValidation.Blocks`, which only this module used -/

section

/-! Public width checking and setup for the existing byte comparator. -/

@[expose] public section
namespace VG.Proof.Ffdh.X86.VettedValidation
open VG VG.X86 VG.X86.Wp VG.Proof.Mont.X86 VG.Proof.Bignum.X86
open VG.Impl.Ffdh.X86.VettedValidation VG.Impl.Ffdh.VettedGroups

theorem arg_read {base src sp table : BitVec 32} {k : Nat} {dom : List Byte} {o : Nat} {s : State}
    (h : Context base src sp table k dom o s) (i : Nat) (hi : i < 3) :
    InRegions (s.rd ++ s.wr) (addr (s.gpr .esp) (4 + 4 * i)) 4 := by
  have read := CallLay.inRegions_sub h.argsRead (off := 4 * i) (l := 4) (by omega_using [hi]) (by decide)
  have pointer : addr (s.gpr .esp) (4 + 4 * i) = argAddr s 0 + BitVec.ofNat 64 (4 * i) := by
    change addr (s.gpr .esp) (4 + 4 * i) = addr (s.gpr .esp) 4 + BitVec.ofNat 64 (4 * i)
    rw [addr_eq (x := s.gpr .esp) (k := 4 + 4 * i)
      (by rw [h.stack]; have := h.stackFits; omega_using [hi, this])]
    rw [addr_eq (x := s.gpr .esp) (k := 4) (by rw [h.stack]; have := h.stackFits; omega_using [this]),
      BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  rw [pointer]
  exact read

theorem header_ok {base src sp table : BitVec 32} {k : Nat} {dom : List Byte} {o : Nat} {s : State}
    (h : Context base src sp table k dom o s) (g : Group) (fit : g.len < 2 ^ 32) :
    WP isa (.block (header g)) s fun t =>
      t.zf = some (decide (g.len = k)) ∧ t.mem = s.mem ∧ Keeps clobbers s t := by
  unfold header
  have read := arg_read h 2 (by decide)
  refine wp_ldm rfl read fun u U => wp_cmpi fun t T _ zero => WP.block_nil ⟨?_, T.mem.trans U.mem,
    (U.keeps.mono (by decide)).trans (T.keeps clobbers)⟩
  have value : u.gpr .eax = BitVec.ofNat 32 k := U.gpr.trans h.width
  rw [zero, value]
  congr 1
  have hk : k < 2 ^ 32 := by have := h.upper; omega_using [this]
  simpa only [eq_comm] using sub_beq hk fit

theorem args_ok {base src sp table : BitVec 32} {k offset : Nat} {dom : List Byte} {o : Nat} {s : State}
    (h : Context base src sp table k dom o s) :
    WP isa (.block (compareArgs offset)) s fun t =>
      t.gpr .esi = src ∧ t.gpr .edi = table + BitVec.ofNat 32 (offset + 8) ∧
      t.gpr .ecx = BitVec.ofNat 32 dom.length ∧ t.mem = s.mem ∧ Keeps clobbers s t := by
  unfold compareArgs
  refine wp_ldm rfl (arg_read h 0 (by decide)) fun u U => ?_
  have read1 : InRegions (u.rd ++ u.wr) (addr (u.gpr .esp) 8) 4 := by
    rw [U.other .esp (by decide), U.rd, U.wr]; exact arg_read h 1 (by decide)
  refine wp_ldm rfl read1 fun v V => ?_
  have readT : InRegions (v.rd ++ v.wr) (addr (v.gpr .ebx) 16) 4 := by
    rw [V.other .ebx (by decide), U.other .ebx (by decide), h.baseReg, V.rd, V.wr, U.rd, U.wr]
    exact h.tableRead
  refine wp_ldm rfl readT fun w W => wp_addi fun t T => WP.block_nil ⟨?_, ?_, ?_,
    T.mem.trans (W.mem.trans (V.mem.trans U.mem)),
    (((U.keeps.mono (by decide)).widen V.keeps).widen W.keeps).widen T.keeps⟩
  · rw [T.other .esi (by decide), W.other .esi (by decide), V.other .esi (by decide), U.gpr]
    exact h.source
  · rw [T.gpr, W.gpr, V.other .ebx (by decide), U.other .ebx (by decide), h.baseReg,
      V.mem, U.mem, h.tableWord]
  · rw [T.other .ecx (by decide), W.other .ecx (by decide), V.gpr, U.other .esp (by decide), U.mem]
    exact h.length

/-- `reload` after the comparison, from `s` where the context held: ZF says whether the result was
zero, and `ebx` is the scratch again. -/
theorem reload_ok {base src sp table : BitVec 32} {k : Nat} {dom : List Byte} {o : Nat} {s u : State}
    (h : Context base src sp table k dom o s) (mem : u.mem = s.mem) (rest : Keeps (.ebx :: clobbers) s u) :
    WP isa (.block (reload o)) u fun t =>
      t.zf = some (u.gpr .ebx == 0) ∧ t.mem = s.mem ∧ Keeps clobbers s t := by
  unfold reload
  have stack : u.gpr .esp = s.gpr .esp := rest.1 .esp (by decide)
  refine wp_mov fun v V => ?_
  have read : InRegions (v.rd ++ v.wr) (addr (v.gpr .esp) o) 4 := by
    rw [V.other .esp (by decide), V.rd, V.wr, stack, rest.2.1, rest.2.2, h.stack]; exact h.scratchRead
  refine wp_ldm rfl read fun w W => wp_test fun t T zero => WP.block_nil ⟨?_, ?_, ?_⟩
  · rw [zero, BitVec.and_self, W.other .eax (by decide), V.gpr]
  · rw [T.mem, W.mem, V.mem, mem]
  · refine ⟨fun r hr => ?_, by rw [T.rd, W.rd, V.rd, rest.2.1], by rw [T.wr, W.wr, V.wr, rest.2.2]⟩
    rw [T.gpr]
    by_cases e : r = .ebx
    · subst e
      rw [W.gpr, V.mem, mem, V.other .esp (by decide), stack, h.stack, h.baseReg]
      exact h.scratch
    · rw [W.other r e, V.other r (by intro x; subst x; exact hr (by decide))]
      exact rest.1 r (by simp only [List.mem_cons, e, false_or]; exact hr)

end VG.Proof.Ffdh.X86.VettedValidation

end

end


/-! Exact full-encoding comparison, including the generator and optional subgroup order. -/

@[expose] public section
namespace VG.Proof.Ffdh.X86.VettedValidation
open VG VG.X86 VG.X86.Wp VG.Proof.Mont.X86 VG.Proof.Bignum.X86
open VG.Impl.Ffdh.X86.VettedValidation VG.Impl.Ffdh.VettedGroups

theorem recordPrefix {s : State} {ptr : Addr} {g : Group} {n : Nat}
    (h : RecordAt ptr g s) (size : n ≤ 3 * g.len) :
    Spec.Rsa.bytesAt s.mem (ptr + BitVec.ofNat 64 8) n = g.domain.take n := by
  have take := VG.Proof.MlKem.bytesAt_take s.mem (ptr + BitVec.ofNat 64 8) size
  change (Spec.Rsa.bytesAt s.mem _ (3 * g.len)).take n = Spec.Rsa.bytesAt s.mem _ n at take
  rw [h.bytes] at take
  exact take.symm

theorem compare_record {base src sp table : BitVec 32} {k offset : Nat} {dom : List Byte} {o : Nat} {s : State}
    (h : Context base src sp table k dom o s) (g : Group)
    (data : RecordAt (byteAddr table + BitVec.ofNat 64 offset) g s)
    (fit : offset + 8 + 3 * g.len ≤ 17744) (width : g.len = k) :
    WP isa (.seq (.block (compareArgs offset)) (VG.Impl.RsaPkcs1Sig.X86.compare .ebx)) s fun t =>
      (t.gpr .ebx = 0 ↔ dom = g.domain.take dom.length) ∧ t.mem = s.mem ∧ Keeps (.ebx :: clobbers) s t := by
  have size : dom.length ≤ 3 * g.len := by rw [width]; rcases h.shape with hh | hh <;> omega_arith
  have positive : 0 < dom.length := by rcases h.shape with hh | hh <;> have := h.lower <;> omega_arith
  have small : dom.length < 2 ^ 32 := by rcases h.shape with hh | hh <;> have := h.upper <;> omega_arith
  have ptr : (byteAddr table + BitVec.ofNat 64 offset) + BitVec.ofNat 64 8 =
      byteAddr (table + BitVec.ofNat 32 (offset + 8)) := by
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
    exact (addr_eq (by have := h.tableFits; omega_arith)).symm
  have refRead := CallLay.inRegions_sub data.read (off := 0) (l := dom.length)
    (by omega_arith) (by have := data.lenFit; omega_arith)
  simp only [BitVec.add_zero, ptr] at refRead
  rw [WP.seq_iff]
  refine WP.mono (args_ok h) ?_
  rintro u ⟨first, second, count, memU, restU⟩
  refine WP.mono (VG.Proof.RsaPkcs1Sig.X86.compare_ok u positive small h.sourceFits ?_ ?_ ?_
    first second count) ?_
  · have ht : table.toNat + (offset + 8) < 2 ^ 32 := by have := h.tableFits; omega_arith
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show offset + 8 < 2 ^ 32 by omega_arith),
      Nat.mod_eq_of_lt ht]
    have := h.tableFits
    omega_arith
  · rw [restU.2.1, restU.2.2]; exact h.read
  · rw [restU.2.1, restU.2.2]; exact refRead
  · rintro t ⟨result, memT, restT⟩
    refine ⟨?_, memT.trans memU, (restU.mono (by decide)).trans (restT.mono (by decide))⟩
    rw [memU, h.bytes] at result
    have ref := recordPrefix data size
    rw [ptr] at ref
    rw [ref] at result
    exact result

/-- A record's comparison or its miss, after the header: ZF is the match. -/
theorem choice_ok {base src sp table : BitVec 32} {k offset : Nat} {dom : List Byte} {o : Nat} {s : State}
    (h : Context base src sp table k dom o s) (g : Group)
    (data : RecordAt (byteAddr table + BitVec.ofNat 64 offset) g s)
    (fit : offset + 8 + 3 * g.len ≤ 17744) (zero : s.zf = some (decide (g.len = k))) :
    WP isa (.ite .e (.seq (.seq (.block (compareArgs offset)) (VG.Impl.RsaPkcs1Sig.X86.compare .ebx)) (.block (reload o)))
      (.block [.mov .eax (.imm 1), .alu .test .eax (.reg .eax)])) s fun t =>
      t.zf = some (decide (g.len = k ∧ dom = g.domain.take dom.length)) ∧
      t.mem = s.mem ∧ Keeps clobbers s t := by
  apply WP.ite (decide (g.len = k)) (by simpa only [isa, eval] using zero)
  · intro hit
    have width := of_decide_eq_true hit
    rw [WP.seq_iff]
    refine WP.mono (compare_record h g data fit width) ?_
    rintro u ⟨result, mem, rest⟩
    refine WP.mono (reload_ok h mem rest) ?_
    rintro t ⟨zeroT, memT, restT⟩
    refine ⟨?_, memT, restT⟩
    rw [zeroT]
    congr 1
    exact Bool.eq_iff_iff.mpr (by simpa only [beq_iff_eq, decide_eq_true_eq, width, true_and] using result)
  · intro miss
    refine wp_movi fun u U => wp_test fun t T zt => WP.block_nil ⟨?_, by rw [T.mem, U.mem],
      (U.keeps.mono (by decide)).trans (T.keeps _)⟩
    rw [zt, U.gpr]
    simp [of_decide_eq_false miss]

theorem record_ok {base src sp table : BitVec 32} {k offset : Nat} {dom : List Byte} {o : Nat} {s : State}
    (h : Context base src sp table k dom o s) (g : Group)
    (data : RecordAt (byteAddr table + BitVec.ofNat 64 offset) g s)
    (fit : offset + 8 + 3 * g.len ≤ 17744) :
    WP isa (record g offset o) s fun t =>
      t.zf = some (decide (g.len = k ∧ dom = g.domain.take dom.length)) ∧
      t.mem = s.mem ∧ Keeps clobbers s t := by
  rw [record, WP.seq_iff]
  refine WP.mono (header_ok h g data.lenFit) ?_
  rintro u ⟨zero, memU, restU⟩
  refine WP.mono (choice_ok (h.after memU restU) g (data.after memU restU) fit zero) ?_
  rintro t ⟨zt, memT, restT⟩
  exact ⟨zt, memT.trans memU, restU.trans restT⟩

end VG.Proof.Ffdh.X86.VettedValidation
