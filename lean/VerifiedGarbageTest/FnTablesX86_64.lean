module

import VerifiedGarbage.TCB.Rust
meta import VerifiedGarbage.TCB.Rust
import VerifiedGarbageTest.RenderOnly
meta import VerifiedGarbageTest.RenderOnly
import VerifiedGarbage.TCB.X86_64.Target
meta import VerifiedGarbage.TCB.X86_64.Target
import VerifiedGarbage.TCB.X86_64.Print
meta import VerifiedGarbage.TCB.X86_64.Print
import VerifiedGarbage.Spec.MdHashTable
meta import VerifiedGarbage.Spec.MdHashTable
import VerifiedGarbage.Spec.HmacTable
meta import VerifiedGarbage.Spec.HmacTable
import VerifiedGarbage.Proof.Framework.Semantics
meta import VerifiedGarbage.Proof.Framework.Semantics
import VerifiedGarbage.Proof.Framework.Sig
meta import VerifiedGarbage.Proof.Framework.Sig
import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.X86_64.Call
meta import VerifiedGarbage.Proof.Framework.X86_64.Call
import VerifiedGarbage.Proof.Framework.X86_64.Framed
meta import VerifiedGarbage.Proof.Framework.X86_64.Framed

/-!
# Tables of functions (`Artifact.tables`) on x86-64

A function `(t: &[usize; 2]) -> u64` that takes a table of the interface
`TestFns` (`Abi.withTables`), of one function and one word of data, and calls
the function through it: its code, `mov r11, [rdi]` then `call r11`
(`Code.icall`, of `vg_test_fn_a` or else `vg_test_fn_b`), in a frame that holds
its frame record (`Artifact.callsInRecord`), returns what the function returns.
The table `VG_TEST_FNS_A` holds `vg_test_fn_a`, which returns 1, and the data 1,
and `VG_TEST_FNS_B` holds `vg_test_fn_b`, which returns 2, and the data 2: the function is proven to return the table's word
of data, which needs the model to run the function the table holds. The
emitter renders the indirect call as the instruction alone, and the tables as
statics of the interface's type.
-/

namespace VG.Test.FnTablesX86_64
open VG VG.X86_64

/-- The interface `TestFns`: its tables' data is what their function returns. -/
def iface : TableIface where
  name := "TestFns"
  words := 2
  fns := 1
  tables := [("VG_TEST_FNS_A", [1]), ("VG_TEST_FNS_B", [2])]

/-- The function's signature, its table of the interface `I`. -/
def sigOf (I : TableIface) : Sig := { params := [("t", .table I)], ret := some .u64 }

def sig : Sig := sigOf iface

def tA : FnTable := { name := "VG_TEST_FNS_A", iface := "TestFns", fns := ["vg_test_fn_a"], data := [1] }
def tB : FnTable := { name := "VG_TEST_FNS_B", iface := "TestFns", fns := ["vg_test_fn_b"], data := [2] }
def tables : List (String × List FnTable) := [("t", [tA, tB])]

/-- The function returns the table's word of data, for code that uses `n` bytes of stack. -/
def contractOf (n : Nat) : Contract isa :=
  sig.contract (abi.withTables sig tables) (post := fun t m _ r => r = m.readW (t + 8) 64)
    (stack := n)

/-- The contract of the code in the frame, whose call stores a return address
below the stack pointer: 8 bytes of stack. -/
def bodyContract : Contract isa := contractOf 8

/-- The function's contract: the frame takes 16 bytes more. -/
def contract : Contract isa := contractOf 24

def fnA : Prog isa := .block [.mov32 .rax (.imm 1)]
def fnB : Prog isa := .block [.mov32 .rax (.imm 2)]

/-- `call r11`, of `vg_test_fn_a` or else `vg_test_fn_b`. -/
def calls : Prog isa :=
  .icall (.callr .r11) "vg_test_fn_a" fnA (.icall (.callr .r11) "vg_test_fn_b" fnB (.block []))

/-- The code in the frame. -/
def body : Prog isa := .seq (.block [.mov .r11 (.mem { base := .rdi })]) calls

/-- What the contract says of the entry state: the table is the only region,
holding the words of `VG_TEST_FNS_A` or of `VG_TEST_FNS_B`, whose functions
are at distinct addresses, and there is a quadword of stack. -/
theorem pre_facts {s : State} (h : bodyContract.pre s) :
    s.rd = [⟨s.gpr .rdi, 16⟩] ∧ s.wr = [] ∧ 8 ≤ (s.gpr .rsp).toNat ∧
      s.syms "vg_test_fn_a" ≠ s.syms "vg_test_fn_b" ∧
      ((s.mem.readW (s.gpr .rdi) 64 = s.syms "vg_test_fn_a" ∧
          s.mem.readW (s.gpr .rdi + 8) 64 = 1) ∨
        (s.mem.readW (s.gpr .rdi) 64 = s.syms "vg_test_fn_b" ∧
          s.mem.readW (s.gpr .rdi + 8) 64 = 2)) := by
  sig_pre [bodyContract, contractOf, sig, sigOf, iface, tables, Abi.withTables, abi, argRegs, stackBelow, tA, tB,
    FnTable.words, Abi.tableHeld, Sig.wordIndex, Sig.lists, Sig.tableRegion, BitVec.setWidth_eq] at h
  obtain ⟨hsp, ⟨p, hp, T, hT, hh⟩, hd, hrd, hwr, -⟩ := h
  simp only [Option.map_some, List.getD_cons_zero, Option.some.injEq] at hp
  subst hp
  refine ⟨hrd, hwr, hsp, hd (by decide), ?_⟩
  rcases hT with rfl | rfl
  · refine .inl ⟨?_, ?_⟩
    · simpa using hh 0 (by simp)
    · simpa using hh 1 (by simp)
  · refine .inr ⟨?_, ?_⟩
    · simpa using hh 0 (by simp)
    · simpa using hh 1 (by simp)

/-- The state after `mov r11, [rdi]`. -/
def s₁ (s : State) : State := s.setReg .r11 (s.mem.readW (s.gpr .rdi) 64)

/-- The state the function returns in, after a call of the function that
returns `v`. -/
def fin (s : State) (v : BitVec 32) : State :=
  let s₃ := (s₁ s).callEntry.setReg32 .rax v
  s₃.setReg .rsp (s₃.gpr .rsp + 8)

/-- The leakage: the table's first word's address, then the address called,
then the return address's, stored and loaded. -/
def tr (s : State) : List Leak :=
  [.addr (s.gpr .rdi), .addr (s.mem.readW (s.gpr .rdi) 64), .addr (s.gpr .rsp - 8),
    .addr (s.gpr .rsp - 8)]

theorem exec_load {s : State} (h : bodyContract.pre s) :
    Exec isa (.block [.mov .r11 (.mem { base := .rdi })]) s [.addr (s.gpr .rdi)] (s₁ s) := by
  obtain ⟨hrd, hwr, -⟩ := pre_facts h
  have hea : s.ea { base := .rdi } = s.gpr .rdi := by simp [State.ea]
  have hin : InRegions (s.rd ++ s.wr) (s.gpr .rdi) 8 :=
    ⟨_, by rw [hrd]; exact List.mem_append_left _ (List.mem_singleton_self _), by
      simp [Region.Contains]⟩
  refine .block ?_
  simp only [execBlock, isa, X86_64.exec, readSrc, State.load64, hea, hin, ite_true, Option.map_some,
    addrs, srcAddrs, List.map_cons, List.map_nil, List.append_nil, s₁]

/-- The function at the address `rdi` holds: `mov eax, v` and its return. -/
theorem exec_fn {s : State} (v : BitVec 32) :
    Exec isa (.block [.mov32 .rax (.imm v)]) (s₁ s).callEntry [] ((s₁ s).callEntry.setReg32 .rax v) := by
  refine .block ?_
  simp only [execBlock, isa, X86_64.exec, readSrc32, Option.map_some, addrs, srcAddrs, List.map_nil,
    List.append_nil]

theorem ret_fn {s : State} (v : BitVec 32) :
    isa.ret (s₁ s).callEntry ((s₁ s).callEntry.setReg32 .rax v) = some (fin s v) := by
  simp only [isa, ret, fin, State.setReg32, State.setReg, reduceCtorEq, ite_false, and_self, ite_true]

theorem run {s : State} (h : bodyContract.pre s) :
    ∃ v : BitVec 32, Exec isa body s (tr s) (fin s v) ∧
      v.setWidth 64 = s.mem.readW (s.gpr .rdi + 8) 64 := by
  obtain ⟨-, -, -, hd, hA | hB⟩ := pre_facts h
  · refine ⟨1, ?_, by rw [hA.2]; rfl⟩
    have hi : isa.icall (.callr .r11) (s₁ s) = some (isa.fnAddr (s₁ s) "vg_test_fn_a") := by
      simp only [icall, s₁, State.setReg, ite_true, hA.1]
    have e := Exec.seq (exec_load h)
      (Exec.icall (next := .icall (Instr.callr .r11) "vg_test_fn_b" fnB (.block [])) hi
        (call_callEntry _) (exec_fn 1) (ret_fn 1))
    have ht : [Leak.addr (s.gpr .rdi)] ++ ((isa.addrs (.callr .r11) (s₁ s)).map .addr ++
        .addr (isa.fnAddr (s₁ s) "vg_test_fn_a") :: ((isa.callAddrs (s₁ s)).map .addr ++ [] ++
          (isa.retAddrs ((s₁ s).callEntry.setReg32 .rax 1)).map .addr)) = tr s := by
      simp [tr, addrs, s₁, hA.1, State.setReg32, State.setReg, State.callEntry]
    rw [ht] at e; exact e
  · refine ⟨2, ?_, by rw [hB.2]; rfl⟩
    have hi : isa.icall (.callr .r11) (s₁ s) = some (isa.fnAddr (s₁ s) "vg_test_fn_b") := by
      simp only [icall, s₁, State.setReg, ite_true, hB.1]
    have hne : isa.fnAddr (s₁ s) "vg_test_fn_b" ≠ isa.fnAddr (s₁ s) "vg_test_fn_a" := by
      simp only [s₁, State.setReg]; exact fun e => hd e.symm
    have e := Exec.seq (exec_load h) (Exec.icallNext (i := Instr.callr .r11) (name := "vg_test_fn_a")
        (body := fnA) hi hne
        (Exec.icall (next := .block []) hi (call_callEntry _) (exec_fn 2) (ret_fn 2)))
    have ht : [Leak.addr (s.gpr .rdi)] ++ ((isa.addrs (.callr .r11) (s₁ s)).map .addr ++
        .addr (isa.fnAddr (s₁ s) "vg_test_fn_b") :: ((isa.callAddrs (s₁ s)).map .addr ++ [] ++
          (isa.retAddrs ((s₁ s).callEntry.setReg32 .rax 2)).map .addr)) = tr s := by
      simp [tr, addrs, s₁, hB.1, State.setReg32, State.setReg, State.callEntry]
    rw [ht] at e; exact e

/-- The address called, from the public data. -/
theorem pub_tr {s₁ s₂ : State} (h₁ : bodyContract.pre s₁) (_h₂ : bodyContract.pre s₂)
    (hp : bodyContract.pub s₁ s₂) : tr s₁ = tr s₂ := by
  sig_pub [bodyContract, contractOf, sig, sigOf, iface, tables, Abi.withTables, abi, argRegs, tA, tB,
    FnTable.words, Abi.tableHeld, Sig.wordIndex] at hp
  obtain ⟨hsp, ha, hb, ht, hdi⟩ := hp
  have ht := ht _ _ rfl rfl
  have w : s₁.mem.readW (s₁.gpr .rdi) 64 = s₂.mem.readW (s₂.gpr .rdi) 64 := by
    obtain ⟨-, -, -, -, hA | hB⟩ := pre_facts h₁
    · have := ht.1.mp (fun i hi => by
        rcases i with _ | _ | i
        · simpa using hA.1
        · simpa using hA.2
        · exact absurd hi (by simp)) 0 (by simp)
      simp only [Nat.mul_zero, BitVec.ofNat_eq_ofNat, BitVec.add_zero, List.getD_cons_zero] at this
      rw [hA.1, ha, this]
    · have := ht.2.mp (fun i hi => by
        rcases i with _ | _ | i
        · simpa using hB.1
        · simpa using hB.2
        · exact absurd hi (by simp)) 0 (by simp)
      simp only [Nat.mul_zero, BitVec.ofNat_eq_ofNat, BitVec.add_zero, List.getD_cons_zero] at this
      rw [hB.1, hb, this]
  simp only [tr]; rw [w, hsp, hdi]

/-- A state satisfying the precondition: `VG_TEST_FNS_A` at `0x1000`, its
function at `0x100` and the other at `0x200`, the stack at `0x10000`. -/
def sat : State where
  gpr r := if r = .rdi then 0x1000 else if r = .rsp then 0x10000 else 0
  cf := none
  zf := none
  sf := none
  of := none
  mem a := if a = 0x1001 then 1 else if a = 0x1008 then 1 else 0
  rd := [⟨0x1000, 16⟩]
  wr := []
  syms n := if n = "vg_test_fn_a" then 0x100 else if n = "vg_test_fn_b" then 0x200 else 0

theorem sat_pre {n : Nat} (hn : n = 8 ∨ n = 24) : ∃ s, (contractOf n).pre s := by
  refine ⟨sat, ?_⟩
  rcases hn with rfl | rfl <;>
  · sig_pre [contractOf, sig, sigOf, iface, tables, Abi.withTables, abi, argRegs, stackBelow, tA, tB, FnTable.words,
      Abi.tableHeld, Sig.wordIndex, Sig.lists, Sig.tableRegion, BitVec.setWidth_eq, sat]
    exact ⟨by decide, ⟨_, rfl, _, .inl rfl, by decide⟩, fun _ => by decide,
      Region.disjoint_of_sep (by decide), Region.disjoint_of_sep (by decide), by decide⟩

theorem bodyVerified : Verified target body bodyContract := by
  refine ⟨fun s h => ?_, .of_leakage tr (fun s t s' h e => ?_) (fun s₁ s₂ h₁ h₂ hp => pub_tr h₁ h₂ hp), ?_⟩
  · obtain ⟨v, e, hv⟩ := run h
    obtain ⟨-, -, hsp, -⟩ := pre_facts h
    refine ⟨_, _, e, ⟨fun r hr => ?_, ?_, rfl⟩, ?_⟩
    · simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [fin, s₁, State.setReg32, State.setReg, State.callEntry, BitVec.sub_add_cancel]
    · show (fin s v).mem.readW _ 64 = _
      simp only [fin, s₁, State.setReg32, State.setReg, State.callEntry, reduceCtorEq, ite_false]
      refine Mem.readW_writeW_sep (fun x hx hx' => ?_) (by decide)
      simp only [Nat.reduceDiv] at hx hx'
      bv_omega
    · sig_post [bodyContract, contractOf, sig, sigOf, iface, tables, Abi.withTables, abi, argRegs]
      exact hv
  · obtain ⟨v, e', -⟩ := run h
    exact (Exec.det e e').1
  · exact sat_pre (.inl rfl)

/-- The function's code: `body` in a frame that holds its record. -/
def code : Prog isa := Impl.Frame.X86_64.framed body

theorem verified : Verified target code contract :=
  Verified.framed (FrameAbi.plain.tables sig (by decide) tables) bodyVerified (by decide) (.of_all rfl) (by decide)
    (Scrub.postOut_of_local (FrameAbi.plain.tables sig (by decide) tables).toScrubAbi
      fun vs _ _ _ _ hl _ h => match vs, hl with | [_], _ => h)
    (sat_pre (.inr rfl))

/-- The artifact, for the signature whose table is of the interface `TestFns`
with another name, number of functions or tables: its contract, which none of
those is part of, is the same. -/
def artifactOf (name : String) (fns : Nat) (ifaceTables : List (String × List (BitVec 64))) :
    EmitArtifact where
  target := .of (renderOnly target) emitter
  api := { module := "test", name := "vg_test_fn_tables", safety := []
           sig := sigOf { name := name, words := 2, fns := fns, tables := ifaceTables }
           summary := "Returns the word of data of its table, which the table's function returns." }
  tables := tables
  code := code
  contract := contract
  verified := renderOnly_verified verified (hf := fpSafe_of_verified verified (by
    simp only [code, Impl.Frame.X86_64.framed, Code.fpSafe]
    exact ⟨trivial, trivial, fun h => absurd h (by decide), ⟨by simp only [ite_true],
      fun _ h => absurd h List.not_mem_nil⟩, trivial, trivial, fun _ => ⟨keepsFp_of rfl, keepsFp_of rfl⟩,
      (fpSafe_of_noFp (c := body) (k := bodyContract) rfl).sets⟩))
  stack := 24
  ofSig := ⟨fun _ _ => True, fun t m _ r => r = m.readW (t + 8) 64, none, rfl⟩

def artifact : EmitArtifact := artifactOf iface.name iface.fns iface.tables

/-- The contract of the empty function taking a table, of no tables: it says
nothing of the table. -/
def untabledContract : Contract isa := sig.contract abi (post := fun _ _ _ _ => True)

theorem untabledVerified : Verified target (.block []) untabledContract := by
  refine ⟨fun s h => ⟨[], s, .block rfl, ⟨fun _ _ => rfl, rfl, rfl⟩, trivial⟩,
    .of_leakage (fun _ => []) (fun s t s' _ e => by cases e with | block e => cases e; rfl)
      (fun _ _ _ _ _ => rfl), sat, ?_⟩
  sig_pre [untabledContract, sig, sigOf, iface, abi, argRegs, stackBelow, Sig.lists, Sig.tableRegion, sat]
  exact ⟨Region.disjoint_of_sep (by decide), by decide⟩

/-- An artifact that lists no tables for its table parameter. -/
def untabled : EmitArtifact where
  target := .of (renderOnly target) emitter
  api := { module := "test", name := "vg_test_fn_untabled", sig := sig, safety := []
           summary := "Does nothing." }
  code := .block []
  contract := untabledContract
  verified := renderOnly_verified untabledVerified

/-- The artifact `a`, and the internal functions its code calls. -/
def linked (a : EmitArtifact) : Rust.Linked a.target :=
  let ps : List (Rust.Prepared a.target) := [.of a.toArtifact]
  .of ps (Rust.internalsOf ps)

/-- `checkFnTables` of the artifact `a`, whose functions are `l`'s. -/
def checked (a : EmitArtifact) (l : Rust.Linked a.target) : Except String Unit := do
  Rust.checkFnTables l (← Rust.checkAllFnTables a.target.name [a]) (.of a.toArtifact)

/-- The rendering: the indirect call is its instruction alone (`call r11`,
`41 FF D3`, after `mov r11, [rdi]`, `4C 8B 1F`, in the frame), and the
documentation says what `t` must be. -/
def expected : String := "/// Returns the word of data of its table, which the table's function returns.
///
/// It returns without secret residue: what it leaves in the registers, the flags and the stack below the caller's stack pointer is determined by what its caller left there and by public data (`Target.noResidue`).
///
/// # Safety
///
/// * `t` must be valid for reads of `2 * size_of::<usize>()` bytes.
/// * `t` must not overlap the return address on the stack or the 24 bytes of stack below it, \
or wrap around the end of the address space (no Rust object does).
/// * `t` must be the `as_ptr()` of one of the `TestFns` tables of functions of this crate \
(`fn_tables`), and the CPU must support the features its constant `<TABLE>_FEATURES` gives, \
if it has one.
#[unsafe(naked)]
pub unsafe extern \"sysv64\" fn vg_test_fn_tables(t: *const [usize; 2]) -> u64 {
    core::arch::naked_asm!(
        r#\".base64 \"VUiJ5VNMix9B/9NbXcM=\"
.p2align 6\"#,
    )
}
"

#guard Rust.function artifact (fun n => s!"test::{n}") == expected

/-- Each table: the address of its function, as the internal function's
path, then its data. -/
def expectedA : String := "// @generated by lean/Emit.lean. DO NOT EDIT.
//! The table of functions `VG_TEST_FNS_A` of the verified functions for `x86_64` \
(`Artifact.tables`).
#![allow(dead_code)]

/// The table of functions `VG_TEST_FNS_A` of the interface `TestFns`: `vg_test_fn_a`, then the \
data 1.
pub static VG_TEST_FNS_A: super::TestFns = super::TestFns {
    fns: [crate::test::vg_test_fn_a::vg_test_fn_a as *const ()],
    data: [1],
};
"

#guard Rust.fnTableFile (.of target emitter) tA [] (fun n => s!"test::{n}") == expectedA
#guard ((Rust.fnTablesMod "x86_64" (Rust.fnTables [artifact]) fun _ => []).splitOn
  "pub struct TestFns {\n    fns: [*const (); 1],\n    data: [usize; 1],\n}").length == 2
-- Each table's items are re-exported by name: its static, and its features' constant if any.
#guard ((Rust.fnTablesMod "x86_64" [tA] fun _ => []).splitOn
  "mod vg_test_fns_a;\npub use vg_test_fns_a::VG_TEST_FNS_A;\n").length == 2
#guard ((Rust.fnTablesMod "x86_64" [tA] fun _ => ["avx2"]).splitOn
  "pub use vg_test_fns_a::{VG_TEST_FNS_A, VG_TEST_FNS_A_FEATURES};\n").length == 2

-- Both functions the indirect call may reach are emitted, as internal functions.
#guard (linked artifact).hs.map (·.name) == ["vg_test_fn_a", "vg_test_fn_b"]
#guard (Rust.checkCalls (linked artifact)) matches .ok _
#guard (checked artifact (linked artifact)) matches .ok _
#guard (Rust.checkFeatures (T := artifact.target) (.of artifact.toArtifact)) matches .ok _
-- Nor is the indirect call checked unless they are.
#guard (Rust.checkCalls (T := artifact.target) (.of [.of artifact.toArtifact] [])) matches .error _
-- A table naming a function that is not emitted is refused.
#guard (checked artifact (.of [.of artifact.toArtifact] [])) matches .error _

/-! ## The interface the signature names

The signature, not the registration, says which tables the function takes
(`TableIface`, `Rust.checkFnTable`). -/

/-- The error that `checkFnTables` reports of `a`, or nothing. -/
def refusal (a : EmitArtifact) : String :=
  match checked a (linked a) with
  | .ok _ => ""
  | .error e => e

#guard refusal artifact == ""
-- The registration's tables are of as many words, but of another interface.
#guard refusal (artifactOf "MdHash" 1 iface.tables) ==
  "x86_64: vg_test_fn_tables's parameter `t`: the table of functions VG_TEST_FNS_A is of the \
    interface TestFns, not MdHash"
-- They have another number of functions, so their data is elsewhere.
#guard refusal (artifactOf "TestFns" 0 iface.tables) ==
  "x86_64: vg_test_fn_tables's parameter `t`: the table of functions VG_TEST_FNS_A is not of the \
    2 words, the first 0 of them functions', of TestFns"
-- The data of one is not the interface's, or another of its tables'.
#guard refusal (artifactOf "TestFns" 1 [("VG_TEST_FNS_A", [1]), ("VG_TEST_FNS_B", [3])]) ==
  "x86_64: vg_test_fn_tables's parameter `t`: the data of the table of functions VG_TEST_FNS_B \
    does not start with that of a table of TestFns of its name"
#guard refusal (artifactOf "TestFns" 1 [("VG_TEST_FNS_A", [2]), ("VG_TEST_FNS_B", [1])]) ==
  "x86_64: vg_test_fn_tables's parameter `t`: the data of the table of functions VG_TEST_FNS_A \
    does not start with that of a table of TestFns of its name"
-- The interface has no table of the name of one, with a suffix or not.
#guard refusal (artifactOf "TestFns" 1 [("VG_TEST_FNS_A", [1])]) ==
  "x86_64: vg_test_fn_tables's parameter `t`: VG_TEST_FNS_B is not the name of a table of \
    functions of TestFns"
#guard refusal (artifactOf "TestFns" 1 []) ==
  "x86_64: vg_test_fn_tables's parameter `t`: VG_TEST_FNS_A is not the name of a table of \
    functions of TestFns"
-- The registration lists no tables for the parameter.
#guard refusal untabled ==
  "x86_64: vg_test_fn_untabled lists no tables of functions for its parameter `t`"

/-- Whether `T` is a table of the interface of the parameter `p`. -/
def isTableOf (p : Param) (T : FnTable) : Bool :=
  match p with
  | .table I => (Rust.checkFnTable I T).isOk
  | _ => false

def isMdHashTable : FnTable → Bool := isTableOf VG.Spec.MdHashTable.param
def isHmacTable : FnTable → Bool := isTableOf VG.Spec.HmacTable.param

/-- A table of no functions and of eleven words, as one of `MdHash`, that name
no hash function. -/
def opaqueTable (name iface : String) : FnTable where
  name := name
  iface := iface
  fns := []
  data := List.replicate 11 (-1)

/-- A table of `MdHash` named `name`, of the data of the hash function at the
index `i`, whose digest has `len` octets. -/
def mdTable (name : String) (i len : Nat) : FnTable where
  name := name
  iface := "MdHash"
  fns := ["init", "update", "finalize", "compress", "digest"]
  data := [i, len, 64, 8, 112, 1].map (BitVec.ofNat 64)

#guard isMdHashTable (mdTable "VG_MD_HASH_SHA256" 3 32) &&
  isMdHashTable (mdTable "VG_MD_HASH_SHA256_SHANI" 3 32) &&
  isMdHashTable (mdTable "VG_MD_HASH_SHA512" 5 64) &&
  isMdHashTable (mdTable "VG_MD_HASH_SHA512_SHA512" 5 64) &&
  isMdHashTable (mdTable "VG_MD_HASH_SHA512_256" 7 32) &&
  isMdHashTable (mdTable "VG_MD_HASH_SHA512_256_SHA512" 7 32)
-- An index out of range, that of another hash function, or another digest length.
#guard !isMdHashTable (mdTable "VG_MD_HASH_SHA256" (2 ^ 64 - 1) 32) &&
  !isMdHashTable (mdTable "VG_MD_HASH_SHA256" 14 32) &&
  !isMdHashTable (mdTable "VG_MD_HASH_SHA256" 2 32) &&
  !isMdHashTable (mdTable "VG_MD_HASH_SHA256" 3 28) &&
  !isMdHashTable (mdTable "VG_MD_HASH_SHA512_256" 5 64) &&
  !isMdHashTable (mdTable "VG_MD_HASH_SHA512_256_SHA512" 5 64)
-- A name of no hash function, and the shape or interface of another table.
#guard !isMdHashTable (mdTable "VG_MD_HASH_SHA257" 3 32) &&
  !isMdHashTable (mdTable "VG_MD_HASH_SHA256SHANI" 3 32) &&
  !isMdHashTable { mdTable "VG_MD_HASH_SHA256" 3 32 with iface := "Hmac" } &&
  !isMdHashTable { mdTable "VG_MD_HASH_SHA256" 3 32 with data := [3, 32] } &&
  !isMdHashTable (opaqueTable "VG_MD_HASH_SHA256" "MdHash") &&
  !isMdHashTable (opaqueTable "VG_OPAQUE_HASH" "OpaqueHash")

/-- A table of `Hmac` named `name`, of the data `data`. -/
def hmacTable (name : String) (data : List (BitVec 64)) : FnTable where
  name := name
  iface := "Hmac"
  fns := ["init", "update", "finalize"]
  data := data

#guard isHmacTable (hmacTable "VG_HMAC_SHA512_224" [6, 28, 128]) &&
  isHmacTable (hmacTable "VG_HMAC_SHA256_SHANI" [3, 32, 64])
-- Another block size, an index out of range, and a hash function without an HMAC.
#guard !isHmacTable (hmacTable "VG_HMAC_SHA256" [3, 32, 128]) &&
  !isHmacTable (hmacTable "VG_HMAC_SHA256" [14, 32, 64]) &&
  !isHmacTable (hmacTable "VG_HMAC_SHA3_256" [9, 32, 0]) &&
  !isHmacTable (mdTable "VG_MD_HASH_SHA256" 3 32)

/-! ## The instruction -/

#guard Instr.asm (.callr .r11) == ["call r11"]
#guard Instr.encode (.callr .r11) == some [[0x41, 0xFF, 0xD3]]
#guard Instr.encode (.callr .rax) == some [[0xFF, 0xD0]]
#guard (Instr.callr .rax).requires.isEmpty
#guard !isa.writesSp (.callr .rsp)
-- As a straight-line instruction it faults; as an indirect call's, it calls `r`.
#guard (X86_64.exec (.callr .rax) sat).isNone
#guard isa.icall (.callr .rdi) sat == some 0x1000
#guard isa.fnAddr sat "vg_test_fn_b" == 0x200

end VG.Test.FnTablesX86_64
