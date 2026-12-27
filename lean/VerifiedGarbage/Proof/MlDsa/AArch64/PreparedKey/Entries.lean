module

public import VerifiedGarbage.Impl.MlDsa.AArch64.Arith.Common
public import VerifiedGarbage.Impl.MlDsa.AArch64.Call
public import VerifiedGarbage.Impl.MlDsa.AArch64.Message
public import VerifiedGarbage.Impl.MlDsa.AArch64.Optimized.CachedVerify
public import VerifiedGarbage.Impl.MlDsa.AArch64.Optimized.MatrixMask
public import VerifiedGarbage.Impl.MlDsa.AArch64.PreparedKey.Sign
public import VerifiedGarbage.Impl.MlDsa.AArch64.PreparedKey.Verify
public import VerifiedGarbage.Impl.MlDsa.AArch64.Verify.Optimized
public import VerifiedGarbage.Proof.Framework.ConstMem
public import VerifiedGarbage.Proof.Framework.AArch64.VerifiedLr
public import VerifiedGarbage.Proof.Framework.Contract
public import VerifiedGarbage.Proof.MlDsa.AArch64.Arith.Neon.Lit
public import VerifiedGarbage.Proof.MlDsa.AArch64.Call.Base
public import VerifiedGarbage.Proof.MlDsa.AArch64.Call.Entry
public import VerifiedGarbage.Proof.MlDsa.AArch64.KeyGen.Lay
public import VerifiedGarbage.Proof.MlDsa.AArch64.Message.Depth
public import VerifiedGarbage.Proof.MlDsa.AArch64.Message.Layout
public import VerifiedGarbage.Proof.MlDsa.AArch64.Message.OptimizedPre
public import VerifiedGarbage.Proof.MlDsa.AArch64.Message.VerifyCall
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.BallResident
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.InverseRun
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.InverseTraversal
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.Traversal
public import VerifiedGarbage.Proof.MlDsa.AArch64.Pack.Lit
public import VerifiedGarbage.Proof.MlDsa.AArch64.PreparedKey.SignEntryTiming
public import VerifiedGarbage.Proof.MlDsa.AArch64.PreparedKey.SignRest
public import VerifiedGarbage.Proof.MlDsa.AArch64.PreparedKey.VerifyKeyRow
public import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.CachedVerified
public import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.Inst
public import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.Inv
public import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.OptimizedDecodeTiming
public import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.OptimizedMasks
public import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.OptimizedLoopEndTiming
public import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.OptimizedPairedSignTiming
public import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.OptimizedSat
public import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.OptimizedSignTiming
public import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.PhaseLCT
public import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.StaticRoots
public import VerifiedGarbage.Proof.MlDsa.AArch64.Verify.Compute
public import VerifiedGarbage.Proof.MlDsa.AArch64.Verify.Final
public import VerifiedGarbage.Proof.MlDsa.AArch64.Verify.Samp
public import VerifiedGarbage.Proof.MlDsa.KeyForm
import VerifiedGarbage.Proof.MlDsa.MatrixKey
public import VerifiedGarbage.Proof.MlDsa.Sign.Iter
public import VerifiedGarbage.Proof.Sha3.AArch64.Neon.X2Lit
public import VerifiedGarbage.Proof.Sha3.AArch64.Sha3.Lit
public import VerifiedGarbage.Spec.MlDsa
public import VerifiedGarbage.Spec.MlDsa.CachedVerify
import VerifiedGarbage.Impl.MlDsa.AArch64.KeyGen.Prims
import VerifiedGarbage.Impl.MlDsa.AArch64.PreparedKey.Copy
meta import VerifiedGarbage.Impl.MlDsa.AArch64.PreparedKey.Copy
meta import VerifiedGarbage.Impl.MlDsa.KeyForm
import VerifiedGarbage.Proof.Framework.AArch64.Call
import VerifiedGarbage.Proof.Framework.AArch64.Depth
import VerifiedGarbage.Proof.Framework.AArch64.RelCT
import VerifiedGarbage.Proof.Framework.AArch64.StackScratch
import VerifiedGarbage.Proof.Framework.AArch64.Syms
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Covers
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RelCT
import VerifiedGarbage.Proof.Framework.RelCTAssoc
import VerifiedGarbage.Proof.Framework.Sig
import VerifiedGarbage.Proof.MlDsa.AArch64.Call.Blocks
import VerifiedGarbage.Proof.MlDsa.AArch64.KeyGen.Blocks
import VerifiedGarbage.Proof.MlDsa.AArch64.KeyGen.Call3
import VerifiedGarbage.Proof.MlDsa.AArch64.KeyGen.Inst
import VerifiedGarbage.Proof.MlDsa.AArch64.KeyGen.Samp3
import VerifiedGarbage.Proof.MlDsa.AArch64.Message.Hash
import VerifiedGarbage.Proof.MlDsa.AArch64.Message.HashMu
import VerifiedGarbage.Proof.MlDsa.AArch64.Message.SignCorrect
import VerifiedGarbage.Proof.MlDsa.AArch64.Message.VerifyCT
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.AddSubVerified
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.InverseSpecPre
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.InverseTableWords
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.MatrixMask
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.NttCallTiming
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.NttCall
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.NttOutVerified
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ResidentRejVerified
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.RootedCachedVerifyCT
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.TableWords
import VerifiedGarbage.Proof.Sha3.AArch64.Link
import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.OptimizedCalls
import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.PairedArtifactDepth
import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.SignCT
import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.StaticRootsEntry
import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.StaticRootsExecution
import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.StaticRootsFrame
import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.Three
import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.Verified
import VerifiedGarbage.Proof.MlDsa.AArch64.Verify.Lay
import VerifiedGarbage.Proof.MlDsa.DecideAt
import VerifiedGarbage.Proof.MlDsa.KeyGen.Rest
import VerifiedGarbage.Proof.MlDsa.PreparedKey.Values
import VerifiedGarbage.Proof.MlDsa.Verify.Bounds
import VerifiedGarbage.Proof.MlDsa.Verify.Final
import VerifiedGarbage.Proof.MlDsa.Verify.Mem
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.Sha3.AArch64.Variant
meta import VerifiedGarbage.Proof.Framework.AArch64.Taint
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.Base
meta import VerifiedGarbage.Impl.MlDsa.AArch64.Sign.Frag
meta import VerifiedGarbage.TCB.Code
meta import VerifiedGarbage.TCB.AArch64.Isa

@[expose] public section

/-! ## Ordinary and prepared operation entry points -/

namespace VG.Proof.MlDsa.AArch64.PreparedKey
open VG.Impl.MlDsa (KeyForm signWords verifyWords)
open VG.Impl.MlDsa.AArch64.PreparedKey (keyArgs rowBytes callRows)
open VG.Impl.Frame.AArch64 (Frames)
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Proof.MlKem.AArch64
open VG.Impl.MlDsa.AArch64.Call (lea movV)

/-- Where the rows of a key of the form `key` are, from the key's address. -/
def rowsAt (len : Nat) : KeyForm → Nat
  | .encoded => 0
  | .matrix => matrixKeyRows len

/-- The size of the rows that the key at `a` has, as the entries compute it. -/
def rowsSize (p : Params) (len : Nat) (key : KeyForm) (m : Mem) (a : Addr) : BitVec 64 :=
  keyFlag len key m a * BitVec.ofNat 64 (rowBytes p)

/-- A key has no rows for the kernels, or those of a matrix key. -/
theorem rowsSize_cases {p : Params} (hp : Sign.Ok3 p) {len : Nat} {key : KeyForm} {ρ : List Byte} {ts : List Poly}
    {m : Mem} {a : Addr} (h : KeyHolds p len ρ ts key m a) :
    rowsSize p len key m a = 0 ∨ key = .matrix ∧ (rowsSize p len key m a).toNat = rowBytes p ∧
      MatrixRows p ρ ts m (a + BitVec.ofNat 64 (matrixKeyRows len)) := by
  unfold rowsSize
  cases key
  · exact .inl BitVec.zero_mul
  · rcases h with ⟨h, -⟩ | ⟨h, rows⟩
    · refine .inl ?_
      show matrixKeyFlag len m a * _ = 0
      rw [h]
      exact BitVec.zero_mul
    · refine .inr ⟨rfl, ?_, rows⟩
      show (matrixKeyFlag len m a * _).toNat = _
      rw [h, show (1 : BitVec 64) * BitVec.ofNat 64 (rowBytes p) = _ from BitVec.one_mul _, BitVec.toNat_ofNat]
      rcases hp with rfl | rfl | rfl <;> rfl

theorem movV_noWriteDit {d : Reg} (h29 : d ≠ .x29) (v : Nat) : ∀ i ∈ movV d v, i.writesDit = false := by
  intro i hi
  unfold movV Impl.Tbl.AArch64.const64 at hi
  (repeat' split at hi) <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hi <;>
    rcases hi with rfl | rfl | rfl | rfl <;> cases d <;> first | rfl | exact absurd rfl h29

theorem lea_noWriteDit {d : Reg} (h29 : d ≠ .x29) (b : Reg) (off : Nat) : ∀ i ∈ lea d b off, i.writesDit = false := by
  intro i hi
  unfold lea at hi
  split at hi
  · simp only [List.mem_singleton] at hi; subst hi; cases d <;> first | rfl | exact absurd rfl h29
  · rcases List.mem_append.mp hi with hi | hi
    · exact movV_noWriteDit h29 off i hi
    · simp only [List.mem_singleton] at hi; subst hi; cases d <;> first | rfl | exact absurd rfl h29

/-- The setup never writes PSTATE.DIT (`Exec.dit`). -/
theorem keyArgs_noWriteDit {rows size : Reg} (hr : rows ≠ .x29) (hs : size ≠ .x29) (p : Params) (len : Nat) (key : KeyForm) :
    (Code.block (keyArgs rows size p len key) : Prog isa).all (fun i => !i.writesDit) = true := by
  simp only [Code.all, List.all_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true]
  intro i hi
  cases key
  · rcases List.mem_append.mp hi with hi | hi
    · simp only [List.mem_singleton] at hi; subst hi; cases rows <;> first | rfl | exact absurd rfl hr
    · exact movV_noWriteDit hs _ i hi
  · rcases List.mem_append.mp hi with hi | hi
    · rcases List.mem_append.mp hi with hi | hi
      · exact movV_noWriteDit hr _ i hi
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl <;> cases size <;> first | rfl | exact absurd rfl hs
    · exact lea_noWriteDit hr _ _ i hi

theorem keyArgs_ok {rows size : Reg} (h0 : rows ≠ .x0) (h1 : size ≠ .x0) (h2 : rows ≠ size) {p : Params} {len : Nat}
    (hl : len % 8 = 0 ∧ len < 32768) (key : KeyForm) (s : State)
    (hin : key = .matrix → InRegions (s.rd ++ s.wr) (s.gpr .x0 + BitVec.ofNat 64 len) 8) :
    WP isa (.block (keyArgs rows size p len key)) s fun t =>
      Only [rows, size] s t ∧
      t.gpr rows = s.gpr .x0 + BitVec.ofNat 64 (rowsAt len key) ∧
      t.gpr size = rowsSize p len key s.mem (s.gpr .x0) := by
  cases key
  · refine wp_addImm (by decide) fun u hu h4 => ?_
    rw [← List.append_nil (movV size 0)]
    refine movV_ok size 0 fun t ht h5 => wp_nil ?_
    refine ⟨(hu.trans ht).mono (by simp), by rw [ht.get rows (by simpa using h2), h4]; rfl, ?_⟩
    rw [h5]
    exact BitVec.zero_mul.symm
  · unfold keyArgs
    rw [List.append_assoc]
    refine movV_ok rows (rowBytes p) fun u hu h4 => ?_
    have e0 := hu.get .x0 (by simpa using h0.symm)
    refine wp_ldrx hl (by rw [e0]) (by rw [hu.rd, hu.wr]; exact hin rfl) fun v ov hv => ?_
    refine wp_mul fun w hw h5 => ?_
    rw [← List.append_nil (lea rows .x0 (matrixKeyRows len))]
    refine lea_ok h0 (matrixKeyRows len) fun t ht h6 => wp_nil ?_
    refine ⟨(((hu.trans ov).trans hw).trans ht).mono (by intro r hr; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; rcases hr with ((h | h) | h) | h <;> simp [h]), ?_, ?_⟩
    · rw [h6, hw.get .x0 (by simpa using h1.symm), ov.get .x0 (by simpa using h1.symm), e0]
      rfl
    · rw [ht.get size (by simpa using h2.symm), h5, hv, ov.get rows (by simpa using h2), h4, hu.mem]
      rfl

theorem keyArgs_tr {p : Params} (hp : Sign.Ok3 p) (key : KeyForm) :
    RelCT isa (SameIn [.x0]) (.block (keyArgs .x4 .x5 p p.pkLen key)) (fun _ _ => True) ∧
    RelCT isa (SameIn [.x0]) (.block (keyArgs .x5 .x6 p p.skLen key)) (fun _ _ => True) := by
  constructor
  all_goals
    apply taintRel [.x0] (hc := .block []) (fun _ _ h => ⟨h.2, h.1⟩)
    rcases hp with rfl | rfl | rfl <;> cases key <;> taint_decide

theorem lens_ok {p : Params} (hp : Sign.Ok3 p) :
    (p.pkLen % 8 = 0 ∧ p.pkLen < 32768) ∧ p.skLen % 8 = 0 ∧ p.skLen < 32768 := by
  rcases hp with rfl | rfl | rfl <;> decide

theorem sign_withCacheMain_dle (v : VG.Proof.Sha3.AArch64.Permutation) {p : Params}
    (hp : Sign.Ok3 p) : Message.DLe 7
      (Impl.MlDsa.AArch64.PreparedKey.Sign.withCacheMain v.callee (Sign.primsWith v.callee) p) := by
  obtain hd := (core_dle v hp).le
  exact ⟨by simpa only [Impl.MlDsa.AArch64.PreparedKey.Sign.withCacheMain, Impl.StackScratch.AArch64.saving, Nat.max_zero,
    Code.aarch64Depth, Nat.zero_max, Instr.frameUnits] using Nat.add_le_add_right hd 2, by
    simp only [Impl.MlDsa.AArch64.PreparedKey.Sign.withCacheMain, Impl.StackScratch.AArch64.saving, Code.all, (core_dle v hp).nd, Bool.and_true]
    rfl⟩

theorem verify_withCacheMain_dle (v : VG.Proof.Sha3.AArch64.Permutation) (p : Params) : Message.DLe 7
      (Impl.MlDsa.AArch64.PreparedKey.Verify.withCacheMain v.callee
        (VG.Impl.MlDsa.AArch64.KeyGen.primsWith v.callee) p) := by
  obtain hd := (verify_core_dle v p).le
  exact ⟨by simpa only [Impl.MlDsa.AArch64.PreparedKey.Verify.withCacheMain, Impl.StackScratch.AArch64.saving, Nat.max_zero,
    Code.aarch64Depth, Nat.zero_max, Instr.frameUnits] using Nat.add_le_add_right hd 2, by
    simp only [Impl.MlDsa.AArch64.PreparedKey.Verify.withCacheMain, Impl.StackScratch.AArch64.saving, Code.all, (verify_core_dle v p).nd,
      Bool.and_true]
    rfl⟩

theorem framedData_dle {fr : Frames} {c : Prog isa} (h : Message.DLe 7 c) :
    Message.DLe 9 (Impl.Frame.AArch64.framedData fr c) :=
  ⟨by have := h.le; rw [Proof.Sha3.AArch64.depth_framedData]; split <;> omega_using [this],
    (Proof.Sha3.AArch64.noDit_framedData fr c).trans h.nd⟩

theorem sign_withCache_dle (v : VG.Proof.Sha3.AArch64.Permutation) (fr : Frames) {p : Params}
    (hp : Sign.Ok3 p) : Message.DLe 9
      (Impl.MlDsa.AArch64.PreparedKey.Sign.withCache fr v.callee (Sign.primsWith v.callee) p) :=
  framedData_dle (sign_withCacheMain_dle v hp)

theorem verify_withCache_dle (v : VG.Proof.Sha3.AArch64.Permutation) (fr : Frames) (p : Params) : Message.DLe 9
      (Impl.MlDsa.AArch64.PreparedKey.Verify.withCache fr v.callee
        (VG.Impl.MlDsa.AArch64.KeyGen.primsWith v.callee) p) :=
  framedData_dle (verify_withCacheMain_dle v p)

def verifyEntryRd (p : Params) (s : State) : List Region :=
  [⟨s.gpr .x0, p.pkLen⟩, ⟨s.gpr .x1, 64⟩, ⟨s.gpr .x2, p.sigLen⟩,
    ⟨s.gpr .x4, (s.gpr .x5).toNat⟩]

theorem empty_disjoint (a : Addr) (r : Region) : (⟨a, 0⟩ : Region).Disjoint r := by
  intro x hx _
  simp only [Region.Contains] at hx
  omega_using [hx]

theorem verify_args_ok {p : Params} (hp : Sign.Ok3 p) (key : KeyForm) (s : State)
    (hin : key = .matrix → InRegions (s.rd ++ s.wr) (s.gpr .x0 + BitVec.ofNat 64 p.pkLen) 8) :
    WP isa (.block (keyArgs .x4 .x5 p p.pkLen key)) s fun t =>
      Only [.x4, .x5] s t ∧
      t.gpr .x4 = s.gpr .x0 + BitVec.ofNat 64 (rowsAt p.pkLen key) ∧
      t.gpr .x5 = rowsSize p p.pkLen key s.mem (s.gpr .x0) :=
  keyArgs_ok (by decide) (by decide) (by decide) (lens_ok hp).1 key s hin

theorem sign_args_ok {p : Params} (hp : Sign.Ok3 p) (key : KeyForm) (s : State)
    (hin : key = .matrix → InRegions (s.rd ++ s.wr) (s.gpr .x0 + BitVec.ofNat 64 p.skLen) 8) :
    WP isa (.block (keyArgs .x5 .x6 p p.skLen key)) s fun t =>
      Only [.x5, .x6] s t ∧
      t.gpr .x5 = s.gpr .x0 + BitVec.ofNat 64 (rowsAt p.skLen key) ∧
      t.gpr .x6 = rowsSize p p.skLen key s.mem (s.gpr .x0) :=
  keyArgs_ok (by decide) (by decide) (by decide) (lens_ok hp).2 key s hin

theorem rowBytes_lt {p : Params} (hp : Sign.Ok3 p) : rowBytes p < 2 ^ 32 := by
  rcases hp with rfl | rfl | rfl <;> decide

/-- Where the rows of a matrix key are in it. -/
theorem rows_sub (a : Addr) (p : Params) (len : Nat) :
    Region.Sub (⟨a + BitVec.ofNat 64 (matrixKeyRows len), rowBytes p⟩ : Region) ⟨a, matrixKeyBytes p len⟩ :=
  Offset.sub_base _ (Nat.le_of_eq (MatrixKey.bytes_eq p len).symm)

theorem rows_fit {a : Addr} {p : Params} {len : Nat} (h : a.toNat + matrixKeyBytes p len ≤ 2 ^ 64) :
    (a + BitVec.ofNat 64 (matrixKeyRows len)).toNat + rowBytes p ≤ 2 ^ 64 := by
  obtain bound : (a + BitVec.ofNat 64 (matrixKeyRows len)).toNat ≤ a.toNat + matrixKeyRows len := by
    rw [Offset.toNat_add_ofNat]
    exact Nat.le_trans (Nat.mod_le _ _) (Nat.add_le_add_left (Nat.mod_le _ _) _)
  have e : matrixKeyBytes p len = matrixKeyRows len + rowBytes p := MatrixKey.bytes_eq p len
  rw [e] at h
  omega_using [bound, h]

def rawVerifyK (p : Params) (key : KeyForm) (A : Abi isa) (W : Nat := 144) : Contract isa :=
  match key with
  | .encoded => verifyContract p A W
  | .matrix => matrixVerifyContract p A W

/-- What the precondition of a verification entry says. -/
structure VerifyRaw (p : Params) (key : KeyForm) (σ : State) : Prop where
  sp : 144 ≤ σ.sp.toNat
  rd : σ.rd = [⟨σ.gpr .x0, keySize p p.pkLen key⟩, ⟨σ.gpr .x1, 64⟩, ⟨σ.gpr .x2, p.sigLen⟩]
  wr : σ.wr = [⟨σ.gpr .x3, verifyWords p key * 8⟩]
  d1 : Region.Disjoint ⟨σ.gpr .x0, keySize p p.pkLen key⟩ ⟨σ.gpr .x3, verifyWords p key * 8⟩
  d2 : Region.Disjoint ⟨σ.gpr .x1, 64⟩ ⟨σ.gpr .x3, verifyWords p key * 8⟩
  d3 : Region.Disjoint ⟨σ.gpr .x2, p.sigLen⟩ ⟨σ.gpr .x3, verifyWords p key * 8⟩
  k1 : (below σ.sp 144).Disjoint ⟨σ.gpr .x0, keySize p p.pkLen key⟩
  k2 : (below σ.sp 144).Disjoint ⟨σ.gpr .x1, 64⟩
  k3 : (below σ.sp 144).Disjoint ⟨σ.gpr .x2, p.sigLen⟩
  k4 : (below σ.sp 144).Disjoint ⟨σ.gpr .x3, verifyWords p key * 8⟩
  n1 : (σ.gpr .x0).toNat + keySize p p.pkLen key ≤ 2 ^ 64
  n2 : (σ.gpr .x1).toNat + 64 ≤ 2 ^ 64
  n3 : (σ.gpr .x2).toNat + p.sigLen ≤ 2 ^ 64
  n4 : (σ.gpr .x3).toNat + verifyWords p key * 8 ≤ 2 ^ 64
  key : PublicHolds p key σ.mem (σ.gpr .x0)

theorem verify_raw {p : Params} {key : KeyForm} {σ : State} (pre : (rawVerifyK p key abi).pre σ) : VerifyRaw p key σ := by
  cases key
  · sig_pre [rawVerifyK, verifyContract, verifySig, abi, VG.AArch64.argRegs] at pre
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ := pre
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, trivial⟩
  · sig_pre [rawVerifyK, matrixVerifyContract, matrixVerifySig, abi, VG.AArch64.argRegs] at pre
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15⟩ := pre
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15⟩

theorem VerifyRaw.flag {p : Params} {key : KeyForm} {σ : State} (h : VerifyRaw p key σ) (hk : key = .matrix) :
    InRegions (σ.rd ++ σ.wr) (σ.gpr .x0 + BitVec.ofNat 64 p.pkLen) 8 := by
  subst hk
  exact ⟨⟨σ.gpr .x0, matrixKeyBytes p p.pkLen⟩, by rw [h.rd]; exact List.mem_append_left _ List.mem_cons_self,
    flag_contains h.n1⟩

theorem verify_entry_pre {p : Params} (hp : Sign.Ok3 p) {key : KeyForm} {σ s : State}
    (pre : (rawVerifyK p key abi).pre σ)
    (o : Only [.x4, .x5] σ s)
    (h4 : s.gpr .x4 = σ.gpr .x0 + BitVec.ofNat 64 (rowsAt p.pkLen key))
    (h5 : s.gpr .x5 = rowsSize p p.pkLen key σ.mem (σ.gpr .x0)) (hz : key = .matrix → s.gpr .x5 ≠ 0) :
    (verifyWithRowsContract p abi 144 key).pre
      (s.callEntry.withRegions (verifyEntryRd p s) σ.wr) := by
  have r := verify_raw pre
  have e0 : s.gpr .x0 = σ.gpr .x0 := o.get .x0 (by decide)
  have e1 : s.gpr .x1 = σ.gpr .x1 := o.get .x1 (by decide)
  have e2 : s.gpr .x2 = σ.gpr .x2 := o.get .x2 (by decide)
  have e3 : s.gpr .x3 = σ.gpr .x3 := o.get .x3 (by decide)
  have ks : Region.Sub (below s.sp 144) (below σ.sp 144) := by
    rw [o.sp]
    exact fun _ h => h
  have sn : 144 ≤ s.sp.toNat := by rw [o.sp]; exact r.sp
  have kp : Region.Sub (⟨σ.gpr .x0, p.pkLen⟩ : Region) ⟨σ.gpr .x0, keySize p p.pkLen key⟩ :=
    Region.sub_prefix (len_le_size p p.pkLen key)
  have nk : (σ.gpr .x0).toNat + p.pkLen ≤ 2 ^ 64 := by
    have := len_le_size p p.pkLen key
    have := r.n1
    omega
  rcases rowsSize_cases hp r.key with h0 | ⟨rfl, h0, rows⟩
  · obtain rfl : key = .encoded := by
      cases key
      · rfl
      · exact absurd (h5.trans h0) (hz rfl)
    sig_pre [verifyWithRowsContract, verifyWithRowsSig, abi, VG.AArch64.argRegs]
    simp only [verifyEntryRd, h5, h0, e0, e1, e2, e3, show (0 : BitVec 64).toNat = 0 from rfl, Nat.add_zero]
    exact ⟨sn, True.intro, r.wr, r.d1.sub_left kp, r.d2, r.d3, (empty_disjoint _ _).symm,
      (r.k1.sub_left ks).sub_right kp, r.k2.sub_left ks, r.k3.sub_left ks, r.k4.sub_left ks,
      (empty_disjoint _ _).symm, nk, r.n2, r.n3, r.n4,
      by have := (s.gpr .x4).isLt; omega_using [this], Or.inl rfl, nofun⟩
  · have sub := rows_sub (σ.gpr .x0) p p.pkLen
    sig_pre [verifyWithRowsContract, verifyWithRowsSig, abi, VG.AArch64.argRegs]
    simp only [verifyEntryRd, h5, h4, h0, e0, e1, e2, e3, rowsAt]
    refine ⟨sn, True.intro, r.wr, r.d1.sub_left kp, r.d2, r.d3, (r.d1.sub_left sub).symm,
      (r.k1.sub_left ks).sub_right kp, r.k2.sub_left ks, r.k3.sub_left ks, r.k4.sub_left ks,
      (r.k1.sub_left ks).sub_right sub, nk, r.n2, r.n3, r.n4, rows_fit r.n1, Or.inr ⟨h0, ?_⟩, fun h => hz rfl (h5.trans h)⟩
    rw [o.mem]
    exact rows

def signEntryRd (p : Params) (s : State) : List Region :=
  [⟨s.gpr .x0, p.skLen⟩, ⟨s.gpr .x1, 64⟩, ⟨s.gpr .x2, 32⟩,
    ⟨s.gpr .x5, (s.gpr .x6).toNat⟩]

def rawSignK (p : Params) (key : KeyForm) (A : Abi isa) (W : Nat := 144) : Contract isa :=
  match key with
  | .encoded => signContract p A W
  | .matrix => matrixSignContract p A W

/-- What the precondition of a signing entry says. -/
structure SignRaw (p : Params) (key : KeyForm) (σ : State) : Prop where
  sp : 144 ≤ σ.sp.toNat
  rd : σ.rd = [⟨σ.gpr .x0, keySize p p.skLen key⟩, ⟨σ.gpr .x1, 64⟩, ⟨σ.gpr .x2, 32⟩]
  wr : σ.wr = [⟨σ.gpr .x3, p.sigLen⟩, ⟨σ.gpr .x4, signWords p key * 8⟩]
  d1 : Region.Disjoint ⟨σ.gpr .x0, keySize p p.skLen key⟩ ⟨σ.gpr .x3, p.sigLen⟩
  d2 : Region.Disjoint ⟨σ.gpr .x0, keySize p p.skLen key⟩ ⟨σ.gpr .x4, signWords p key * 8⟩
  d3 : Region.Disjoint ⟨σ.gpr .x1, 64⟩ ⟨σ.gpr .x3, p.sigLen⟩
  d4 : Region.Disjoint ⟨σ.gpr .x1, 64⟩ ⟨σ.gpr .x4, signWords p key * 8⟩
  d5 : Region.Disjoint ⟨σ.gpr .x2, 32⟩ ⟨σ.gpr .x3, p.sigLen⟩
  d6 : Region.Disjoint ⟨σ.gpr .x2, 32⟩ ⟨σ.gpr .x4, signWords p key * 8⟩
  d7 : Region.Disjoint ⟨σ.gpr .x3, p.sigLen⟩ ⟨σ.gpr .x4, signWords p key * 8⟩
  k1 : (below σ.sp 144).Disjoint ⟨σ.gpr .x0, keySize p p.skLen key⟩
  k2 : (below σ.sp 144).Disjoint ⟨σ.gpr .x1, 64⟩
  k3 : (below σ.sp 144).Disjoint ⟨σ.gpr .x2, 32⟩
  k4 : (below σ.sp 144).Disjoint ⟨σ.gpr .x3, p.sigLen⟩
  k5 : (below σ.sp 144).Disjoint ⟨σ.gpr .x4, signWords p key * 8⟩
  n1 : (σ.gpr .x0).toNat + keySize p p.skLen key ≤ 2 ^ 64
  n2 : (σ.gpr .x1).toNat + 64 ≤ 2 ^ 64
  n3 : (σ.gpr .x2).toNat + 32 ≤ 2 ^ 64
  n4 : (σ.gpr .x3).toNat + p.sigLen ≤ 2 ^ 64
  n5 : (σ.gpr .x4).toNat + signWords p key * 8 ≤ 2 ^ 64
  key : SecretHolds p key σ.mem (σ.gpr .x0)

theorem sign_raw {p : Params} {key : KeyForm} {σ : State} (pre : (rawSignK p key abi).pre σ) : SignRaw p key σ := by
  cases key
  · sig_pre [rawSignK, signContract, signSig, abi, VG.AArch64.argRegs] at pre
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20⟩ := pre
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, trivial⟩
  · sig_pre [rawSignK, matrixSignContract, matrixSignSig, abi, VG.AArch64.argRegs] at pre
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21⟩ := pre
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21⟩

theorem SignRaw.flag {p : Params} {key : KeyForm} {σ : State} (h : SignRaw p key σ) (hk : key = .matrix) :
    InRegions (σ.rd ++ σ.wr) (σ.gpr .x0 + BitVec.ofNat 64 p.skLen) 8 := by
  subst hk
  exact ⟨⟨σ.gpr .x0, matrixKeyBytes p p.skLen⟩, by rw [h.rd]; exact List.mem_append_left _ List.mem_cons_self,
    flag_contains h.n1⟩

theorem sign_entry_pre {p : Params} (hp : Sign.Ok3 p) {key : KeyForm} {σ s : State}
    (pre : (rawSignK p key abi).pre σ)
    (o : Only [.x5, .x6] σ s)
    (h5 : s.gpr .x5 = σ.gpr .x0 + BitVec.ofNat 64 (rowsAt p.skLen key))
    (h6 : s.gpr .x6 = rowsSize p p.skLen key σ.mem (σ.gpr .x0)) (hz : key = .matrix → s.gpr .x6 ≠ 0) :
    (signWithRowsContract p abi 144 key).pre
      (s.callEntry.withRegions (signEntryRd p s) σ.wr) := by
  have r := sign_raw pre
  have e0 : s.gpr .x0 = σ.gpr .x0 := o.get .x0 (by decide)
  have e1 : s.gpr .x1 = σ.gpr .x1 := o.get .x1 (by decide)
  have e2 : s.gpr .x2 = σ.gpr .x2 := o.get .x2 (by decide)
  have e3 : s.gpr .x3 = σ.gpr .x3 := o.get .x3 (by decide)
  have e4 : s.gpr .x4 = σ.gpr .x4 := o.get .x4 (by decide)
  have ks : Region.Sub (below s.sp 144) (below σ.sp 144) := by
    rw [o.sp]
    exact fun _ h => h
  have sn : 144 ≤ s.sp.toNat := by rw [o.sp]; exact r.sp
  have kp : Region.Sub (⟨σ.gpr .x0, p.skLen⟩ : Region) ⟨σ.gpr .x0, keySize p p.skLen key⟩ :=
    Region.sub_prefix (len_le_size p p.skLen key)
  have nk : (σ.gpr .x0).toNat + p.skLen ≤ 2 ^ 64 := by
    have := len_le_size p p.skLen key
    have := r.n1
    omega
  rcases rowsSize_cases hp r.key with h0 | ⟨rfl, h0, rows⟩
  · obtain rfl : key = .encoded := by
      cases key
      · rfl
      · exact absurd (h6.trans h0) (hz rfl)
    sig_pre [signWithRowsContract, signWithRowsSig, abi, VG.AArch64.argRegs]
    simp only [signEntryRd, h6, h0, e0, e1, e2, e3, e4, show (0 : BitVec 64).toNat = 0 from rfl, Nat.add_zero]
    exact ⟨sn, True.intro, r.wr, r.d1.sub_left kp, r.d2.sub_left kp, r.d3, r.d4, r.d5, r.d6, r.d7,
      (empty_disjoint _ _).symm, (empty_disjoint _ _).symm,
      (r.k1.sub_left ks).sub_right kp, r.k2.sub_left ks, r.k3.sub_left ks, r.k4.sub_left ks, r.k5.sub_left ks,
      (empty_disjoint _ _).symm, nk, r.n2, r.n3, r.n4, r.n5,
      by have := (s.gpr .x5).isLt; omega_using [this], Or.inl rfl, nofun⟩
  · have sub := rows_sub (σ.gpr .x0) p p.skLen
    sig_pre [signWithRowsContract, signWithRowsSig, abi, VG.AArch64.argRegs]
    simp only [signEntryRd, h5, h6, h0, e0, e1, e2, e3, e4, rowsAt]
    refine ⟨sn, True.intro, r.wr, r.d1.sub_left kp, r.d2.sub_left kp, r.d3, r.d4, r.d5, r.d6, r.d7,
      (r.d1.sub_left sub).symm, (r.d2.sub_left sub).symm,
      (r.k1.sub_left ks).sub_right kp, r.k2.sub_left ks, r.k3.sub_left ks, r.k4.sub_left ks, r.k5.sub_left ks,
      (r.k1.sub_left ks).sub_right sub, nk, r.n2, r.n3, r.n4, r.n5, rows_fit r.n1, Or.inr ⟨h0, ?_⟩, fun h => hz rfl (h6.trans h)⟩
    rw [o.mem]
    exact rows

theorem verify_entry_covers {p : Params} (hp : Sign.Ok3 p) {key : KeyForm} {σ s : State}
    (pre : (rawVerifyK p key abi).pre σ)
    (o : Only [.x4, .x5] σ s)
    (h4 : s.gpr .x4 = σ.gpr .x0 + BitVec.ofNat 64 (rowsAt p.pkLen key))
    (h5 : s.gpr .x5 = rowsSize p p.pkLen key σ.mem (σ.gpr .x0)) :
    Covers (verifyEntryRd p s ++ σ.wr) (s.rd ++ s.wr) := by
  have r := verify_raw pre
  have e0 : s.gpr .x0 = σ.gpr .x0 := o.get .x0 (by decide)
  have e1 : s.gpr .x1 = σ.gpr .x1 := o.get .x1 (by decide)
  have e2 : s.gpr .x2 = σ.gpr .x2 := o.get .x2 (by decide)
  have fit : rowsAt p.pkLen key + (rowsSize p p.pkLen key σ.mem (σ.gpr .x0)).toNat ≤ keySize p p.pkLen key := by
    rcases rowsSize_cases hp r.key with hz | ⟨rfl, hz, _⟩
    · rw [hz]
      cases key
      · exact Nat.zero_le _
      · exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq (MatrixKey.bytes_eq p p.pkLen).symm)
    · rw [hz]
      exact Nat.le_of_eq (MatrixKey.bytes_eq p p.pkLen).symm
  apply Covers.append
  · apply Covers.of_sub
    intro R hR
    simp only [verifyEntryRd, List.mem_cons, List.not_mem_nil, or_false] at hR
    rw [o.rd, r.rd]
    rcases hR with rfl | rfl | rfl | rfl
    · exact ⟨⟨σ.gpr .x0, keySize p p.pkLen key⟩, by simp, 0, by simpa using e0,
        by rw [Nat.zero_add]; exact len_le_size p p.pkLen key⟩
    · exact ⟨⟨σ.gpr .x1, 64⟩, by simp, 0, by simpa using e1, Nat.le_refl _⟩
    · exact ⟨⟨σ.gpr .x2, p.sigLen⟩, by simp, 0, by simpa using e2, by rw [Nat.zero_add]⟩
    · exact ⟨⟨σ.gpr .x0, keySize p p.pkLen key⟩, by simp, rowsAt p.pkLen key, h4, by rw [h5]; exact fit⟩
  · rw [o.wr]
    exact Covers.refl _

theorem operation_call_bounds {code : Prog isa} (hd : Message.DLe 9 code) :
    16 * code.aarch64Depth < 2 ^ 64 := by
  have bound := hd.le
  omega_using [bound]

theorem verify_entry_snapshots {p : Params} {σ s : State} (o : Only [.x4, .x5] σ s) :
    Spec.Sha3.bytesAt s.mem (s.gpr .x0) p.pkLen = Spec.Sha3.bytesAt σ.mem (σ.gpr .x0) p.pkLen ∧
    Spec.Sha3.bytesAt s.mem (s.gpr .x1) 64 = Spec.Sha3.bytesAt σ.mem (σ.gpr .x1) 64 ∧
    Spec.Sha3.bytesAt s.mem (s.gpr .x2) p.sigLen = Spec.Sha3.bytesAt σ.mem (σ.gpr .x2) p.sigLen := by
  rw [o.mem, o.get .x0 (by decide), o.get .x1 (by decide), o.get .x2 (by decide)]
  exact ⟨rfl, rfl, rfl⟩

theorem verify_entry_pub {p : Params} {key : KeyForm} {σ τ x y : State}
    (px : (rawVerifyK p key abi).pre σ) (py : (rawVerifyK p key abi).pre τ)
    (pub : (rawVerifyK p key abi).pub σ τ)
    (ox : Only [.x4, .x5] σ x)
    (oy : Only [.x4, .x5] τ y)
    (x4 : x.gpr .x4 = σ.gpr .x0 + BitVec.ofNat 64 (rowsAt p.pkLen key))
    (x5 : x.gpr .x5 = rowsSize p p.pkLen key σ.mem (σ.gpr .x0))
    (y4 : y.gpr .x4 = τ.gpr .x0 + BitVec.ofNat 64 (rowsAt p.pkLen key))
    (y5 : y.gpr .x5 = rowsSize p p.pkLen key τ.mem (τ.gpr .x0))
    (dx : x.dit = σ.dit) (dy : y.dit = τ.dit) :
    (verifyWithRowsContract p abi 144 key).pub
      (x.callEntry.withRegions (verifyEntryRd p x) σ.wr)
      (y.callEntry.withRegions (verifyEntryRd p y) τ.wr) := by
  obtain hd : σ.dit = τ.dit := by
    cases key
    all_goals
      simp only [rawVerifyK] at pub
      sig_pub_keep [verifyContract, verifySig, matrixVerifyContract, matrixVerifySig,
        abi, VG.AArch64.argRegs] at pub
      exact pub.2.1
  obtain snapsX := verify_entry_snapshots (p := p) ox
  obtain snapsY := verify_entry_snapshots (p := p) oy
  obtain base : σ.sp = τ.sp ∧
      leakBytes (Spec.Sha3.bytesAt σ.mem (σ.gpr .x0) p.pkLen ++
        Spec.Sha3.bytesAt σ.mem (σ.gpr .x1) 64 ++ Spec.Sha3.bytesAt σ.mem (σ.gpr .x2) p.sigLen) =
      leakBytes (Spec.Sha3.bytesAt τ.mem (τ.gpr .x0) p.pkLen ++
        Spec.Sha3.bytesAt τ.mem (τ.gpr .x1) 64 ++ Spec.Sha3.bytesAt τ.mem (τ.gpr .x2) p.sigLen) ∧
      σ.gpr .x0 = τ.gpr .x0 ∧ σ.gpr .x1 = τ.gpr .x1 ∧ σ.gpr .x2 = τ.gpr .x2 ∧ σ.gpr .x3 = τ.gpr .x3 ∧
      rowsSize p p.pkLen key σ.mem (σ.gpr .x0) = rowsSize p p.pkLen key τ.mem (τ.gpr .x0) := by
    cases key
    · sig_pub [rawVerifyK, verifyContract, verifySig, abi, VG.AArch64.argRegs] at pub
      obtain ⟨a1, a2, a3, a4, a5, a6⟩ := pub
      exact ⟨a1, a2, a3, a4, a5, a6, by unfold rowsSize keyFlag; rfl⟩
    · sig_pub [rawVerifyK, matrixVerifyContract, matrixVerifySig, abi, VG.AArch64.argRegs] at pub
      obtain ⟨a1, a2, a3, a4, a5, a6⟩ := pub
      obtain ⟨hf, a2⟩ := matrixLeak_inj a2
      exact ⟨a1, a2, a3, a4, a5, a6, congrArg (· * BitVec.ofNat 64 (rowBytes p)) hf⟩
  sig_pub [verifyWithRowsContract, verifyWithRowsSig, abi, VG.AArch64.argRegs]
  refine ⟨?_, dx.trans (hd.trans dy.symm), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ox.sp, oy.sp]
    exact base.1
  · rw [snapsX.1, snapsX.2.1, snapsX.2.2, snapsY.1, snapsY.2.1, snapsY.2.2]
    exact base.2.1
  · exact (ox.get .x0 (by decide)).trans (base.2.2.1.trans (oy.get .x0 (by decide)).symm)
  · exact (ox.get .x1 (by decide)).trans (base.2.2.2.1.trans (oy.get .x1 (by decide)).symm)
  · exact (ox.get .x2 (by decide)).trans (base.2.2.2.2.1.trans (oy.get .x2 (by decide)).symm)
  · exact (ox.get .x3 (by decide)).trans (base.2.2.2.2.2.1.trans (oy.get .x3 (by decide)).symm)
  · rw [x4, y4, base.2.2.1]
  · rw [x5, y5, base.2.2.2.2.2.2]

theorem verify_entry_bases {p : Params} {key : KeyForm} {x y : State}
    (h : (rawVerifyK p key abi).pub x y) : SameIn [.x0] x y := by
  cases key
  all_goals
    simp only [rawVerifyK] at h
    sig_pub [verifyContract, verifySig, matrixVerifyContract, matrixVerifySig,
      abi, VG.AArch64.argRegs] at h
    exact ⟨fun r hr => by obtain rfl := List.mem_singleton.mp hr; exact h.2.2.1, h.1⟩

def rawVerifySat (p : Params) (key : KeyForm) (m : Mem) : State where
  gpr r := match r with | .x0 => 0x200000 | .x1 => 0x20000 | .x2 => 0x30000 | .x3 => 0x40000 | _ => 0
  sp := 0x1000000
  mem := m
  rd := [⟨0x200000, keySize p p.pkLen key⟩, ⟨0x20000, 64⟩, ⟨0x30000, p.sigLen⟩]
  wr := [⟨0x40000, verifyWords p key * 8⟩]

theorem raw_verify_sat_pre {p : Params} (hp : Sign.Ok3 p) {m : Mem}
    (key : KeyForm) (cached : MatrixPublicKey p m 0x200000) :
    (rawVerifyK p key abi 320).pre (rawVerifySat p key m) := by
  cases key
  · rcases hp with rfl | rfl | rfl
    all_goals
      simp only [rawVerifyK]
      sig_pre [verifyContract, verifySig, abi, VG.AArch64.argRegs]
      sig_and_intros
      all_goals first | rfl | exact Region.disjoint_of_sep (by decide) | decide +kernel
  · rcases hp with rfl | rfl | rfl
    all_goals
      simp only [rawVerifyK]
      sig_pre [matrixVerifyContract, matrixVerifySig, abi, VG.AArch64.argRegs]
      sig_and_intros
      all_goals first | exact cached | rfl | exact Region.disjoint_of_sep (by decide) | decide +kernel

end VG.Proof.MlDsa.AArch64.PreparedKey

/-! ## Restoring constant-table preconditions at shared calls -/

namespace VG.Proof.MlDsa.AArch64.PreparedKey
open VG.Impl.MlDsa (KeyForm signWords verifyWords)
open VG.Impl.MlDsa.AArch64.PreparedKey (keyArgs rowBytes callRows)
open VG.Impl.Frame.AArch64 (Frames)
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Proof.MlDsa.AArch64.Optimized
open VG.Proof.MlDsa.AArch64.Sign

theorem sign_cache_pre_extend {p : Params} {key : KeyForm} {s : State}
    (h : (signWithRowsContract p abi 144 key).pre (s.withRegions (signEntryRd p s) s.wr))
    (hr : StaticRoots 144 s)
    (hd : s.rd = signEntryRd p s ++
      [⟨s.syms "VG_MLDSA_NTT_EXPANDED",3904⟩,⟨s.syms "VG_MLDSA_INV_FOLDED",3904⟩]) :
    (signWithRowsContract p (abi.withConsts signRootConsts) 144 key).pre s := by
  sig_pre [signWithRowsContract, signWithRowsSig, abi, VG.AArch64.argRegs] at h
  sig_pre [signWithRowsContract, signWithRowsSig, abi, VG.AArch64.argRegs,
    Abi.withConsts, signRootConsts_eq, Abi.constRegions, Abi.constsHeld,
    TableConstants.staticNttWords_length, InverseTable.expandedWords_length, stackBelow]
  obtain ⟨sp, _rd, wr, d1, d2, d3, d4, d5, d6, d7, dc1, dc2,
    k1, k2, k3, k4, k5, kc, n1, n2, n3, n4, n5, nc, cache⟩ := h
  exact ⟨sp,by rw [hd]; rfl,hr.forward.held,hr.inverse.held,
    hr.forward.fit,hr.forward.writable,hr.forward.stack,hr.inverse.fit,hr.inverse.writable,
    hr.inverse.stack,hr.forward.aligned,hr.inverse.aligned,by rw [hd]; rfl,wr,d1,d2,d3,d4,d5,d6,d7,dc1,dc2,
    k1,k2,k3,k4,k5,kc,n1,n2,n3,n4,n5,nc,cache⟩

theorem verify_cache_pre_extend {p : Params} {key : KeyForm} {s : State}
    (h : (verifyWithRowsContract p abi 144 key).pre (s.withRegions (verifyEntryRd p s) s.wr))
    (hr : StaticRoots 144 s)
    (hd : s.rd = verifyEntryRd p s ++
      [⟨s.syms "VG_MLDSA_NTT_EXPANDED",3904⟩,⟨s.syms "VG_MLDSA_INV_FOLDED",3904⟩]) :
    (verifyWithRowsContract p (abi.withConsts signRootConsts) 144 key).pre s := by
  sig_pre [verifyWithRowsContract, verifyWithRowsSig, abi, VG.AArch64.argRegs] at h
  sig_pre [verifyWithRowsContract, verifyWithRowsSig, abi, VG.AArch64.argRegs,
    Abi.withConsts, signRootConsts_eq, Abi.constRegions, Abi.constsHeld,
    TableConstants.staticNttWords_length, InverseTable.expandedWords_length, stackBelow]
  obtain ⟨sp, _rd, wr, d1, d2, d3, dc, k1, k2, k3, k4, kc, n1, n2, n3, n4, nc, cache⟩ := h
  exact ⟨sp,by rw [hd]; rfl,hr.forward.held,hr.inverse.held,hr.forward.fit,
    hr.forward.writable,hr.forward.stack,hr.inverse.fit,hr.inverse.writable,
    hr.inverse.stack,hr.forward.aligned,hr.inverse.aligned,by rw [hd]; rfl,
    wr,d1,d2,d3,dc,k1,k2,k3,k4,kc,n1,n2,n3,n4,nc,cache⟩
end VG.Proof.MlDsa.AArch64.PreparedKey

namespace VG.Proof.MlDsa.AArch64.PreparedKey
open VG.Impl.MlDsa (KeyForm signWords verifyWords)
open VG.Impl.MlDsa.AArch64.PreparedKey (keyArgs rowBytes callRows)
open VG.Impl.Frame.AArch64 (Frames)
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Proof.MlDsa.AArch64.Sign
open VG.Proof.MlKem.AArch64 (Only)

theorem operation_static_roots {R : List Reg} {σ s : State}
    (h : StaticRoots 144 σ) (o : Only R σ s) (hy : s.syms = σ.syms) :
    StaticRoots 144 s := by
  obtain stackSub : Region.Sub (below s.sp 144) (below σ.sp 144) := by
    rw [o.sp]
    exact fun _ h => h
  have pass {nm : String} {ws : List (BitVec 64)} (ht : StaticTable 144 nm ws σ) :
      StaticTable 144 nm ws s := by
    exact staticTable_reframe ht (o.mem ▸ Frame.refl [] _) (fun _ h => absurd h List.not_mem_nil) o.rd o.wr hy stackSub
  exact ⟨pass h.forward, pass h.inverse⟩

theorem operation_table_reborrow {S : Nat} {nm : String} {ws : List (BitVec 64)}
    {s : State} {rd wr : List Region} (h : StaticTable S nm ws s)
    (hm : (⟨s.syms nm, 3904⟩ : Region) ∈ rd) (hw : Covers wr s.wr) :
    StaticTable S nm ws (s.callEntry.withRegions rd wr) := by
  refine ⟨h.held, h.fit, ?_, ?_, h.stack, h.aligned⟩
  · exact Covers.one ⟨⟨s.syms nm, 3904⟩, List.mem_append_left _ hm, Region.contains_self _ _⟩
  · intro T hT
    exact h.apart_write (hw T.base T.len ⟨T, hT, Region.contains_self _ _⟩)

end VG.Proof.MlDsa.AArch64.PreparedKey

namespace VG.Proof.MlDsa.AArch64.PreparedKey
open VG.Impl.MlDsa (KeyForm signWords verifyWords)
open VG.Impl.MlDsa.AArch64.PreparedKey (keyArgs rowBytes callRows)
open VG.Impl.Frame.AArch64 (Frames)
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Proof.MlDsa.AArch64.Sign
open VG.Proof.MlDsa.AArch64.Optimized

def rawVerifyRd (p : Params) (key : KeyForm) (s : State) : List Region :=
  [⟨s.gpr .x0, keySize p p.pkLen key⟩, ⟨s.gpr .x1, 64⟩, ⟨s.gpr .x2, p.sigLen⟩]

def verifyRootRd (s : State) : List Region :=
  [⟨s.syms "VG_MLDSA_NTT_EXPANDED", 3904⟩, ⟨s.syms "VG_MLDSA_INV_FOLDED", 3904⟩]

theorem raw_verify_constants {p : Params} {key : KeyForm} {σ : State}
    (pre : (rawVerifyK p key (abi.withConsts signRootConsts)).pre σ) :
    (rawVerifyK p key abi).pre (σ.withRegions (rawVerifyRd p key σ) σ.wr) ∧
    StaticRoots 144 σ ∧ σ.rd = rawVerifyRd p key σ ++ verifyRootRd σ := by
  cases key
  all_goals
    simp only [rawVerifyK] at pre ⊢
    sig_pre [verifyContract, verifySig, matrixVerifyContract, matrixVerifySig,
      abi, VG.AArch64.argRegs, Abi.withConsts, signRootConsts_eq, Abi.constRegions,
      Abi.constsHeld, TableConstants.staticNttWords_length,
      InverseTable.expandedWords_length, stackBelow] at pre
    obtain ⟨sp, hd, hf, hi, hff, hfw, hfs, hif, hiw, his, hfa, hia, ht, hw,
      d1, d2, d3, k1, k2, k3, k4, n1, n2, n3, tail⟩ := pre
    obtain rd := (List.take_append_drop (σ.rd.length - 2) σ.rd).symm
    rw [ht, hd] at rd
    refine ⟨?_, ⟨⟨hf, hff, ?_, hfw, hfs, hfa⟩, ⟨hi, hif, ?_, hiw, his, hia⟩⟩, rd⟩
    · sig_pre [verifyContract, verifySig, matrixVerifyContract, matrixVerifySig,
        abi, VG.AArch64.argRegs]
      exact ⟨sp, rfl, hw, d1, d2, d3, k1, k2, k3, k4, n1, n2, n3, tail⟩
    · apply Covers.one
      exact ⟨⟨σ.syms "VG_MLDSA_NTT_EXPANDED", 3904⟩,
        List.mem_append_left _ (by rw [rd]; simp), Region.contains_self _ _⟩
    · apply Covers.one
      exact ⟨⟨σ.syms "VG_MLDSA_INV_FOLDED", 3904⟩,
        List.mem_append_left _ (by rw [rd]; simp), Region.contains_self _ _⟩

end VG.Proof.MlDsa.AArch64.PreparedKey

namespace VG.Proof.MlDsa.AArch64.PreparedKey
open VG.Impl.MlDsa (KeyForm signWords verifyWords)
open VG.Impl.MlDsa.AArch64.PreparedKey (keyArgs rowBytes callRows)
open VG.Impl.Frame.AArch64 (Frames)
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Proof.MlDsa.AArch64.Sign
open VG.Proof.MlKem.AArch64 (Only)

theorem verify_raw_flag {p : Params} {key : KeyForm} {σ : State}
    (pre : (rawVerifyK p key (abi.withConsts signRootConsts)).pre σ) (hk : key = .matrix) :
    InRegions (σ.rd ++ σ.wr) (σ.gpr .x0 + BitVec.ofNat 64 p.pkLen) 8 := by
  have c := raw_verify_constants pre
  obtain ⟨T, hT, hC⟩ := (verify_raw c.1).flag hk
  refine ⟨T, ?_, hC⟩
  rcases List.mem_append.mp hT with h | h
  · rw [c.2.2]
    exact List.mem_append_left _ (List.mem_append_left _ h)
  · exact List.mem_append_right _ h

theorem State.callEntry_withRegions (s : State) (rd wr : List Region) :
    (s.withRegions rd wr).callEntry = s.callEntry.withRegions rd wr := rfl

theorem operation_reset_rd {R : List Reg} {σ s : State}
    (o : Only R σ s) (rd : List Region) :
    Only R (σ.withRegions rd σ.wr) (s.withRegions rd σ.wr) :=
  ⟨o.gpr, o.mem, rfl, rfl, o.sp, o.vcs⟩

theorem verify_entry_constants_pre {p : Params} (hp : Ok3 p) {key : KeyForm} {σ s : State}
    (pre : (rawVerifyK p key (abi.withConsts signRootConsts)).pre σ)
    (o : Only [.x4, .x5] σ s) (hy : s.syms = σ.syms)
    (h4 : s.gpr .x4 = σ.gpr .x0 + BitVec.ofNat 64 (rowsAt p.pkLen key))
    (h5 : s.gpr .x5 = rowsSize p p.pkLen key σ.mem (σ.gpr .x0)) (hz : key = .matrix → s.gpr .x5 ≠ 0) :
    (verifyWithRowsContract p (abi.withConsts signRootConsts) 144 key).pre
      (s.callEntry.withRegions (verifyEntryRd p s ++ verifyRootRd s) σ.wr) := by
  obtain resources := raw_verify_constants pre
  obtain ob := operation_reset_rd o (rawVerifyRd p key σ)
  obtain base := verify_entry_pre hp resources.1 ob h4 h5 hz
  obtain roots := operation_static_roots resources.2.1 o hy
  obtain hw : Covers σ.wr s.wr := by rw [o.wr]; exact Covers.refl _
  obtain ntt : (⟨s.syms "VG_MLDSA_NTT_EXPANDED", 3904⟩ : Region) ∈
      verifyEntryRd p s ++ verifyRootRd s := by simp [verifyRootRd]
  obtain inv : (⟨s.syms "VG_MLDSA_INV_FOLDED", 3904⟩ : Region) ∈
      verifyEntryRd p s ++ verifyRootRd s := by simp [verifyRootRd]
  obtain borrowed : StaticRoots 144
      (s.callEntry.withRegions (verifyEntryRd p s ++ verifyRootRd s) σ.wr) :=
    ⟨operation_table_reborrow roots.forward ntt hw,
      operation_table_reborrow roots.inverse inv hw⟩
  apply verify_cache_pre_extend ?_ borrowed rfl
  simpa only [State.callEntry_withRegions, State.withRegions_withRegions,
    verifyEntryRd, State.withRegions_gpr, State.withRegions_wr,
    State.callEntry_gpr _ (r := .x0) (by decide),
    State.callEntry_gpr _ (r := .x1) (by decide),
    State.callEntry_gpr _ (r := .x2) (by decide),
    State.callEntry_gpr _ (r := .x4) (by decide),
    State.callEntry_gpr _ (r := .x5) (by decide)] using base

end VG.Proof.MlDsa.AArch64.PreparedKey

namespace VG.Proof.MlDsa.AArch64.PreparedKey
open VG.Impl.MlDsa (KeyForm signWords verifyWords)
open VG.Impl.MlDsa.AArch64.PreparedKey (keyArgs rowBytes callRows)
open VG.Impl.Frame.AArch64 (Frames)
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Proof.MlDsa.AArch64.Sign
open VG.Proof.MlKem.AArch64 (Only)

theorem verify_entry_constants_covers {p : Params} (hp : Ok3 p) {key : KeyForm} {σ s : State}
    (pre : (rawVerifyK p key (abi.withConsts signRootConsts)).pre σ)
    (o : Only [.x4, .x5] σ s) (hy : s.syms = σ.syms)
    (h4 : s.gpr .x4 = σ.gpr .x0 + BitVec.ofNat 64 (rowsAt p.pkLen key))
    (h5 : s.gpr .x5 = rowsSize p p.pkLen key σ.mem (σ.gpr .x0)) :
    Covers ((verifyEntryRd p s ++ verifyRootRd s) ++ σ.wr) (s.rd ++ s.wr) := by
  obtain resources := raw_verify_constants pre
  obtain ob := operation_reset_rd o (rawVerifyRd p key σ)
  obtain base := verify_entry_covers hp resources.1 ob h4 h5
  obtain lift : Covers (rawVerifyRd p key σ ++ σ.wr) (s.rd ++ s.wr) := by
    rw [o.rd, o.wr]
    change Covers (rawVerifyRd p key σ ++ σ.wr) (σ.rd ++ σ.wr)
    apply Covers.append
    · apply Covers.of_mem
      intro T hT
      rw [resources.2.2]
      exact List.mem_append_left _ hT
    · exact Covers.refl _
  obtain baseRead : Covers (verifyEntryRd p s) (s.rd ++ s.wr) := by
    intro a n ⟨T, hT, hC⟩
    apply lift a n
    exact base a n ⟨T, List.mem_append_left _ hT, hC⟩
  obtain rootRead : Covers (verifyRootRd s) (s.rd ++ s.wr) := by
    apply Covers.left
    apply Covers.of_mem
    intro T hT
    rw [o.rd, resources.2.2]
    apply List.mem_append_right
    simpa only [verifyRootRd, hy] using hT
  exact Covers.append_left (Covers.append_left baseRead rootRead)
    (Covers.right (by rw [o.wr]; exact Covers.refl _))

theorem rowBytes_ne {p : Params} (hp : Ok3 p) : (1 : BitVec 64) * BitVec.ofNat 64 (rowBytes p) ≠ 0 := by
  rcases hp with rfl | rfl | rfl <;> decide

/-- `callRows` calls, but with a matrix key without rows. -/
theorem callRows_ok {r : Reg} {name : String} {code : Prog isa} {key : KeyForm} {s : State} {Q : State → Prop}
    (h : (key = .matrix → s.gpr r ≠ 0) → WP isa (.call name code) s Q)
    (h0 : key = .matrix → s.gpr r = 0 → WP isa (.block [.movz .x .x0 0 0]) s Q) : WP isa (callRows r name code key) s Q := by
  cases key
  · exact h nofun
  · by_cases hz : s.gpr r = 0
    · exact VG.Proof.MlDsa.AArch64.Message.wp_ite_f ((VG.Proof.MlKem.AArch64.eval_nonzero _ _).trans (by simp [hz])) (h0 rfl hz)
    · exact VG.Proof.MlDsa.AArch64.Message.wp_ite_t ((VG.Proof.MlKem.AArch64.eval_nonzero _ _).trans (by simpa using hz)) (h fun _ => hz)

/-- Two runs of `callRows` that agree on the size of the rows. -/
theorem callRows_tr {r : Reg} {name : String} {code : Prog isa} {key : KeyForm} {P : State → State → Prop}
    (hs : ∀ x y, P x y → x.sp = y.sp) (hr : ∀ x y, P x y → x.gpr r = y.gpr r)
    (h : RelCT isa (fun x y => P x y ∧ (key = .matrix → x.gpr r ≠ 0) ∧ (key = .matrix → y.gpr r ≠ 0))
      (.call name code) fun _ _ => True) : RelCT isa P (callRows r name code key) fun _ _ => True := by
  cases key
  · exact RelCT.mono h (fun _ _ hp => ⟨hp, nofun, nofun⟩) fun _ _ h => h
  · refine RelCT.ite (fun x y hp => by rw [VG.Proof.MlKem.AArch64.eval_nonzero, VG.Proof.MlKem.AArch64.eval_nonzero, hr x y hp]) (RelCT.mono h (fun x y ⟨hp, hx⟩ => ?_) fun _ _ h => h) ?_
    · have hx' : x.gpr r ≠ 0 := by rw [VG.Proof.MlKem.AArch64.eval_nonzero] at hx; simpa using hx
      exact ⟨hp, fun _ => hx', fun _ => hr x y hp ▸ hx'⟩
    · exact AArch64.taintRel [] (fun _ _ ⟨hp, _⟩ => ⟨hs _ _ hp, by simp⟩) (by taint_decide)

theorem verify_entry_constants_correct {p : Params} (hp : Sign.Ok3 p) {name : String}
    {code : Prog isa} {key : KeyForm} (hv : ∀ σ, (verifyWithRowsContract p (abi.withConsts signRootConsts) 144 key).pre σ →
      ∃ tr t, Exec isa code σ tr t ∧ abiPreserved σ t ∧
        (verifyWithRowsContract p (abi.withConsts signRootConsts) 144 key).post σ t)
    (hd : Message.DLe 9 code) (σ : State)
    (pre : (rawVerifyK p key (abi.withConsts signRootConsts)).pre σ) :
    ∃ tr t, Exec isa (Impl.MlDsa.AArch64.PreparedKey.Verify.entry name code p key) σ tr t ∧
      abiPreservedLr σ t ∧ (rawVerifyK p key (abi.withConsts signRootConsts)).post σ t := by
  obtain main : WP isa (Impl.MlDsa.AArch64.PreparedKey.Verify.entry name code p key) σ
      fun t => abiPreservedLr σ t ∧ (rawVerifyK p key (abi.withConsts signRootConsts)).post σ t := by
    unfold Impl.MlDsa.AArch64.PreparedKey.Verify.entry
    change WP isa (.seq (.block (keyArgs .x4 .x5 p p.pkLen key)) (callRows .x5 name code key)) σ _
    refine WP.seq (WP.mono_syms (verify_args_ok hp key σ (verify_raw_flag pre)) fun s hs sy => ?_)
    have o := hs.1
    refine callRows_ok (fun hz => ?_) fun hk h0 => ?_
    rotate_left
    · subst hk
      refine VG.Proof.MlKem.AArch64.wp_movz (fun t ht h1 => VG.Proof.MlKem.AArch64.wp_nil ⟨⟨fun r hR _ => ?_, ht.sp.trans o.sp,
        fun r hR => (ht.vcs r hR).trans (o.vcs r hR)⟩, ?_⟩)
      · exact (ht.get r (by revert hR; cases r <;> decide)).trans (o.get r (by revert hR; cases r <;> decide))
      · have hkey := (verify_raw (raw_verify_constants pre).1).key
        have hf : matrixKeyFlag p.pkLen σ.mem (σ.gpr .x0) = 0 := by
          rcases hkey with ⟨h, -⟩ | ⟨h, -⟩
          · exact h
          · have e := hs.2.2.symm.trans h0
            change matrixKeyFlag p.pkLen σ.mem (σ.gpr .x0) * BitVec.ofNat 64 (rowBytes p) = 0 at e
            rw [show matrixKeyFlag p.pkLen σ.mem (σ.gpr .x0) = 1 from h] at e
            exact absurd e (rowBytes_ne hp)
        simp only [rawVerifyK]
        sig_post [matrixVerifyContract, matrixVerifySig, abi, VG.AArch64.argRegs, Abi.withConsts]
        rw [h1]
        exact .inr ⟨rfl, Verify.verifyMu_ne_flag hkey hf⟩
    obtain hc := verify_entry_constants_covers hp pre o sy hs.2.1 hs.2.2
    obtain hcpre := verify_entry_constants_pre hp pre o sy hs.2.1 hs.2.2 hz
    obtain hw : Covers σ.wr s.wr := by rw [o.wr]; exact Covers.refl _
    refine WP.callFV hv hcpre hc hw (fun t hr ht hsp hf hcs hvs post => ?_) (operation_call_bounds hd)
    refine ⟨⟨fun r hR h30 => ?_, hsp.trans o.sp, fun r hR => (hvs r hR).trans (o.vcs r hR)⟩, ?_⟩
    · exact (hcs r hR h30).trans (hs.1.get r (by revert hR h30; cases r <;> decide))
    · have e0 : s.gpr .x0 = σ.gpr .x0 := o.get .x0 (by decide)
      obtain e1 : s.gpr .x1 = σ.gpr .x1 := o.get .x1 (by decide)
      obtain e2 : s.gpr .x2 = σ.gpr .x2 := o.get .x2 (by decide)
      sig_post [verifyWithRowsContract, verifyWithRowsSig, abi, VG.AArch64.argRegs, Abi.withConsts] at post
      simp only [e0, e1, e2, o.mem] at post
      cases key
      all_goals
        simp only [rawVerifyK]
        sig_post [verifyContract, verifySig, matrixVerifyContract, matrixVerifySig,
          abi, VG.AArch64.argRegs, Abi.withConsts]
        exact post
  obtain ⟨tr, t, he, habi, hpost⟩ := main
  exact ⟨tr, t, he, habi, hpost⟩

end VG.Proof.MlDsa.AArch64.PreparedKey

namespace VG.Proof.MlDsa.AArch64.PreparedKey
open VG.Impl.MlDsa (KeyForm signWords verifyWords)
open VG.Impl.MlDsa.AArch64.PreparedKey (keyArgs rowBytes callRows)
open VG.Impl.Frame.AArch64 (Frames)
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Proof.MlDsa.AArch64.Sign
open VG.Proof.MlKem.AArch64 (Only)

theorem raw_verify_constants_pub {p : Params} {key : KeyForm} {x y : State}
    (h : (rawVerifyK p key (abi.withConsts signRootConsts)).pub x y) :
    (rawVerifyK p key abi).pub
      (x.withRegions (rawVerifyRd p key x) x.wr)
      (y.withRegions (rawVerifyRd p key y) y.wr) ∧
    x.syms "VG_MLDSA_NTT_EXPANDED" = y.syms "VG_MLDSA_NTT_EXPANDED" ∧
    x.syms "VG_MLDSA_INV_FOLDED" = y.syms "VG_MLDSA_INV_FOLDED" := by
  cases key
  all_goals
    simp only [rawVerifyK] at h ⊢
    sig_pub_keep [verifyContract, verifySig, matrixVerifyContract, matrixVerifySig,
      abi, VG.AArch64.argRegs, Abi.withConsts, signRootConsts_eq] at h
    obtain ⟨sp, hd, hf, hi, leak, h0, h1, h2, h3⟩ := h
    refine ⟨?_, hf, hi⟩
    sig_pub [verifyContract, verifySig, matrixVerifyContract, matrixVerifySig,
      abi, VG.AArch64.argRegs]
    exact ⟨sp, hd, leak, h0, h1, h2, h3⟩

theorem verify_entry_constants_pub {p : Params} {key : KeyForm} {σ τ x y : State}
    (px : (rawVerifyK p key (abi.withConsts signRootConsts)).pre σ)
    (py : (rawVerifyK p key (abi.withConsts signRootConsts)).pre τ)
    (pub : (rawVerifyK p key (abi.withConsts signRootConsts)).pub σ τ)
    (ox : Only [.x4, .x5] σ x)
    (oy : Only [.x4, .x5] τ y)
    (sx : x.syms = σ.syms) (sy : y.syms = τ.syms)
    (x4 : x.gpr .x4 = σ.gpr .x0 + BitVec.ofNat 64 (rowsAt p.pkLen key))
    (x5 : x.gpr .x5 = rowsSize p p.pkLen key σ.mem (σ.gpr .x0))
    (y4 : y.gpr .x4 = τ.gpr .x0 + BitVec.ofNat 64 (rowsAt p.pkLen key))
    (y5 : y.gpr .x5 = rowsSize p p.pkLen key τ.mem (τ.gpr .x0))
    (dx : x.dit = σ.dit) (dy : y.dit = τ.dit) :
    (verifyWithRowsContract p (abi.withConsts signRootConsts) 144 key).pub
      (x.callEntry.withRegions (verifyEntryRd p x ++ verifyRootRd x) σ.wr)
      (y.callEntry.withRegions (verifyEntryRd p y ++ verifyRootRd y) τ.wr) := by
  obtain pub0 := raw_verify_constants_pub pub
  obtain base := verify_entry_pub (raw_verify_constants px).1 (raw_verify_constants py).1
    pub0.1 (operation_reset_rd ox _) (operation_reset_rd oy _) x4 x5 y4 y5 dx dy
  sig_pub_keep [verifyWithRowsContract, verifyWithRowsSig, abi, VG.AArch64.argRegs] at base
  sig_pub [verifyWithRowsContract, verifyWithRowsSig, abi, VG.AArch64.argRegs,
    Abi.withConsts, signRootConsts_eq]
  obtain ⟨sp, hd, leak, h0, h1, h2, h3, h4, h5⟩ := base
  exact ⟨sp, hd, by simpa only [sx, sy] using pub0.2.1,
    by simpa only [sx, sy] using pub0.2.2, leak, h0, h1, h2, h3, h4, h5⟩

end VG.Proof.MlDsa.AArch64.PreparedKey

namespace VG.Proof.MlDsa.AArch64.PreparedKey
open VG.Impl.MlDsa (KeyForm signWords verifyWords)
open VG.Impl.MlDsa.AArch64.PreparedKey (keyArgs rowBytes callRows)
open VG.Impl.Frame.AArch64 (Frames)
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Proof.MlDsa.AArch64.Sign
open VG.Proof.MlKem.AArch64 (Only)

def RawVerifyConstRel (p : Params) (key : KeyForm) (x y : State) : Prop :=
  (rawVerifyK p key (abi.withConsts signRootConsts)).pre x ∧
  (rawVerifyK p key (abi.withConsts signRootConsts)).pre y ∧
  (rawVerifyK p key (abi.withConsts signRootConsts)).pub x y

/-- Two runs' keys have rows of the same size. -/
theorem verify_entry_rows {p : Params} {key : KeyForm} {σ τ : State} (h : RawVerifyConstRel p key σ τ) :
    rowsSize p p.pkLen key σ.mem (σ.gpr .x0) = rowsSize p p.pkLen key τ.mem (τ.gpr .x0) := by
  have pub := (raw_verify_constants_pub h.2.2).1
  cases key
  · unfold rowsSize keyFlag; rfl
  · sig_pub [rawVerifyK, matrixVerifyContract, matrixVerifySig, abi, VG.AArch64.argRegs] at pub
    exact congrArg (· * BitVec.ofNat 64 (rowBytes p)) (matrixLeak_inj pub.2.1).1

def VerifyConstCallRel (p : Params) (key : KeyForm) (x y : State) : Prop :=
  ∃ σ τ, RawVerifyConstRel p key σ τ ∧
    Only [.x4, .x5] σ x ∧ Only [.x4, .x5] τ y ∧
    x.gpr .x4 = σ.gpr .x0 + BitVec.ofNat 64 (rowsAt p.pkLen key) ∧
    x.gpr .x5 = rowsSize p p.pkLen key σ.mem (σ.gpr .x0) ∧
    y.gpr .x4 = τ.gpr .x0 + BitVec.ofNat 64 (rowsAt p.pkLen key) ∧
    y.gpr .x5 = rowsSize p p.pkLen key τ.mem (τ.gpr .x0) ∧
    x.syms = σ.syms ∧ y.syms = τ.syms ∧ x.dit = σ.dit ∧ y.dit = τ.dit

def VerifySetupOut (p : Params) (key : KeyForm) (s t : State) : Prop :=
  (Only [.x4, .x5] s t ∧
    t.gpr .x4 = s.gpr .x0 + BitVec.ofNat 64 (rowsAt p.pkLen key) ∧
    t.gpr .x5 = rowsSize p p.pkLen key s.mem (s.gpr .x0)) ∧ t.syms = s.syms

theorem verify_setup_syms_ok {p : Params} (hp : Ok3 p) (key : KeyForm) (s : State)
    (hin : key = .matrix → InRegions (s.rd ++ s.wr) (s.gpr .x0 + BitVec.ofNat 64 p.pkLen) 8) :
    WP isa (.block (keyArgs .x4 .x5 p p.pkLen key)) s (VerifySetupOut p key s) := by
  exact WP.mono_syms (verify_args_ok hp key s hin) (fun _ h hy => ⟨h, hy⟩)

theorem operation_region_syms (s : State) (rd wr : List Region) :
    (s.withRegions rd wr).syms = s.syms := rfl

theorem verify_entry_constants_ct {p : Params} (hp : Ok3 p) {name : String} {code : Prog isa} {key : KeyForm}
    (hv : ∀ σ, (verifyWithRowsContract p (abi.withConsts signRootConsts) 144 key).pre σ →
      ∃ tr t, Exec isa code σ tr t ∧ abiPreserved σ t ∧
        (verifyWithRowsContract p (abi.withConsts signRootConsts) 144 key).post σ t)
    (hct : ConstantTime isa (verifyWithRowsContract p (abi.withConsts signRootConsts) 144 key).pre
      (verifyWithRowsContract p (abi.withConsts signRootConsts) 144 key).pub code) :
    ConstantTime isa (rawVerifyK p key (abi.withConsts signRootConsts)).pre
      (rawVerifyK p key (abi.withConsts signRootConsts)).pub
      (Impl.MlDsa.AArch64.PreparedKey.Verify.entry name code p key) := by
  obtain hs : ∀ x y, RawVerifyConstRel p key x y → x.sp = y.sp :=
    fun _ _ h => (verify_entry_bases (raw_verify_constants_pub h.2.2).1).2
  obtain trace : RelCT isa (RawVerifyConstRel p key)
      (Impl.MlDsa.AArch64.PreparedKey.Verify.entry name code p key) (fun _ _ => True) := by
    unfold Impl.MlDsa.AArch64.PreparedKey.Verify.entry
    change RelCT isa (RawVerifyConstRel p key)
      (.seq (.block (keyArgs .x4 .x5 p p.pkLen key)) (callRows .x5 name code key)) (fun _ _ => True)
    refine RelCT.seq (R := VerifyConstCallRel p key) (RelCT.postDep
      (RelCT.mono ((keyArgs_tr hp key).1) (fun x y h => ?_) (fun _ _ _ => trivial))
      (fun x y h => ⟨WP.dit (keyArgs_noWriteDit (by decide) (by decide) _ _ _) (verify_setup_syms_ok hp key x (verify_raw_flag h.1)),
        WP.dit (keyArgs_noWriteDit (by decide) (by decide) _ _ _) (verify_setup_syms_ok hp key y (verify_raw_flag h.2.1))⟩)
      (fun x y x' y' h hx hy => ?_)) ?_
    · have b := verify_entry_bases (raw_verify_constants_pub h.2.2).1
      exact ⟨fun r hr => b.1 r hr, b.2⟩
    · exact ⟨x, y, h, hx.1.1.1, hy.1.1.1, hx.1.1.2.1, hx.1.1.2.2, hy.1.1.2.1, hy.1.1.2.2,
        hx.1.2, hy.1.2, hx.2, hy.2⟩
    · refine callRows_tr (fun x y ⟨σ, τ, h, ox, oy, _⟩ => ox.sp.trans ((hs σ τ h).trans oy.sp.symm))
        (fun x y ⟨σ, τ, h, _, _, _, x5, _, y5, _⟩ => x5.trans ((verify_entry_rows h).trans y5.symm)) ?_
      apply RelCT.callEx hv hct
      rintro x y ⟨⟨σ, τ, h, ox, oy, x4, x5, y4, y5, sx, sy, dx, dy⟩, hz, hz'⟩
      refine ⟨verifyEntryRd p x ++ verifyRootRd x, σ.wr,
        verifyEntryRd p y ++ verifyRootRd y, τ.wr, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · have px := verify_entry_constants_pre hp h.1 ox sx x4 x5 hz
        simpa only [State.callEntry_withRegions, State.withRegions_withRegions,
          verifyEntryRd, verifyRootRd, State.withRegions_gpr, operation_region_syms] using px
      · have py := verify_entry_constants_pre hp h.2.1 oy sy y4 y5 hz'
        simpa only [State.callEntry_withRegions, State.withRegions_withRegions,
          verifyEntryRd, verifyRootRd, State.withRegions_gpr, operation_region_syms] using py
      · have pub := verify_entry_constants_pub h.1 h.2.1 h.2.2 ox oy sx sy x4 x5 y4 y5 dx dy
        simpa only [State.callEntry_withRegions, State.withRegions_withRegions,
          verifyEntryRd, verifyRootRd, State.withRegions_gpr, operation_region_syms] using pub
      · have cover := verify_entry_constants_covers hp h.1 ox sx x4 x5
        exact cover
      · rw [ox.wr]; exact Covers.refl _
      · have cover := verify_entry_constants_covers hp h.2.1 oy sy y4 y5
        exact cover
      · rw [oy.wr]; exact Covers.refl _
  intro x y tx ty x' y' hx hy hpub ex ey
  exact (trace x y tx ty x' y' ⟨hx, hy, hpub⟩ ex ey).1

end VG.Proof.MlDsa.AArch64.PreparedKey

/-! ## Prepared verification entries have satisfiable layouts -/

namespace VG.Proof.MlDsa.AArch64.PreparedKey
open VG.Impl.MlDsa (KeyForm signWords verifyWords)
open VG.Impl.MlDsa.AArch64.PreparedKey (keyArgs rowBytes callRows)
open VG.Impl.Frame.AArch64 (Frames)
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Proof.MlDsa.AArch64.Sign
open VG.Proof.MlDsa.AArch64.Optimized

theorem raw_verify_pre_extend {p : Params} {key : KeyForm} {W : Nat} (hW : W = 256 ∨ W = 320) {s : State}
    (h : (rawVerifyK p key abi W).pre (s.withRegions (rawVerifyRd p key s) s.wr))
    (hr : StaticRoots W s) (hd : s.rd = rawVerifyRd p key s ++ verifyRootRd s) :
    (rawVerifyK p key (abi.withConsts signRootConsts) W).pre s := by
  rcases hW with rfl | rfl <;> cases key
  all_goals
    simp only [rawVerifyK] at h ⊢
    sig_pre [verifyContract, verifySig, matrixVerifyContract, matrixVerifySig,
      abi, VG.AArch64.argRegs] at h
    sig_pre [verifyContract, verifySig, matrixVerifyContract, matrixVerifySig,
      abi, VG.AArch64.argRegs, Abi.withConsts, signRootConsts_eq,
      Abi.constRegions, Abi.constsHeld, TableConstants.staticNttWords_length,
      InverseTable.expandedWords_length, stackBelow]
    obtain ⟨sp, _rd, wr, d1, d2, d3, k1, k2, k3, k4, n1, n2, n3, tail⟩ := h
    exact ⟨sp,by rw [hd]; rfl,hr.forward.held,hr.inverse.held,hr.forward.fit,
      hr.forward.writable,hr.forward.stack,hr.inverse.fit,hr.inverse.writable,
      hr.inverse.stack,hr.forward.aligned,hr.inverse.aligned,by rw [hd]; rfl,
      wr,d1,d2,d3,k1,k2,k3,k4,n1,n2,n3,tail⟩

def rawVerifyConstSat (p : Params) (key : KeyForm) (m : Mem) : State :=
  { rawVerifySat p key m with
    syms := fun name => if name = "VG_MLDSA_NTT_EXPANDED" then 1048576 else 1052480
    rd := (rawVerifySat p key m).rd ++ [⟨1048576,3904⟩,⟨1052480,3904⟩] }

theorem rawVerifyConstSat_roots (p : Params) (hp : Ok3 p) (key : KeyForm) (m : Mem)
   
    (hf : ∀ i < 488, m.readW (1048576 + BitVec.ofNat 64 (8 * i)) 64 =
      Impl.MlDsa.AArch64.Optimized.Ntt.staticNttWords.getD i 0)
    (hi : ∀ i < 488, m.readW (1052480 + BitVec.ofNat 64 (8 * i)) 64 =
      Impl.MlDsa.AArch64.Optimized.Inverse.expandedWords.getD i 0) :
    StaticRoots 320 (rawVerifyConstSat p key m) := by
  refine ⟨⟨hf, by dsimp [rawVerifyConstSat]; decide, ?_, ?_,
      by apply Region.disjoint_of_sep; dsimp [rawVerifyConstSat, rawVerifySat]; decide,
      by rw [show (rawVerifyConstSat p key m).syms "VG_MLDSA_NTT_EXPANDED" = 1048576 from rfl]; decide⟩,
    ⟨hi, by dsimp [rawVerifyConstSat]; decide, ?_, ?_,
      by apply Region.disjoint_of_sep; dsimp [rawVerifyConstSat, rawVerifySat]; decide,
      by rw [show (rawVerifyConstSat p key m).syms "VG_MLDSA_INV_FOLDED" = 1052480 from rfl]; decide⟩⟩
  · apply Covers.one
    exact ⟨⟨1048576,3904⟩, by simp [rawVerifyConstSat], Region.contains_self _ _⟩
  · rcases hp with rfl | rfl | rfl <;> cases key
    all_goals
      simp only [rawVerifyConstSat, rawVerifySat, List.mem_cons, List.not_mem_nil,
        or_false, forall_eq]
      exact Region.disjoint_of_sep (by decide)
  · apply Covers.one
    exact ⟨⟨1052480,3904⟩, by simp [rawVerifyConstSat], Region.contains_self _ _⟩
  · rcases hp with rfl | rfl | rfl <;> cases key
    all_goals
      simp only [rawVerifyConstSat, rawVerifySat, List.mem_cons, List.not_mem_nil,
        or_false, forall_eq]
      exact Region.disjoint_of_sep (by decide)

theorem rawVerifyConstSat_pre {p : Params} (hp : Ok3 p) (key : KeyForm) (m : Mem)
   
    (hf : ∀ i < 488, m.readW (1048576 + BitVec.ofNat 64 (8 * i)) 64 =
      Impl.MlDsa.AArch64.Optimized.Ntt.staticNttWords.getD i 0)
    (hi : ∀ i < 488, m.readW (1052480 + BitVec.ofNat 64 (8 * i)) 64 =
      Impl.MlDsa.AArch64.Optimized.Inverse.expandedWords.getD i 0)
    (cached : MatrixPublicKey p m 0x200000) :
    (rawVerifyK p key (abi.withConsts signRootConsts) 320).pre
      (rawVerifyConstSat p key m) := by
  apply raw_verify_pre_extend (.inr rfl) ?_ (rawVerifyConstSat_roots p hp key m hf hi) rfl
  obtain base := raw_verify_sat_pre hp key cached
  cases key
  all_goals
    simp only [rawVerifyK] at base ⊢
    sig_pre [verifyContract, verifySig, matrixVerifyContract, matrixVerifySig,
      abi, VG.AArch64.argRegs] at base ⊢
    exact base

theorem keys_fit {p : Params} (hp : Ok3 p) :
    (0x200000 : Addr).toNat + matrixKeyBytes p p.skLen ≤ 2 ^ 64 ∧
      (0x200000 : Addr).toNat + matrixKeyBytes p p.pkLen ≤ 2 ^ 64 := by
  rcases hp with rfl | rfl | rfl <;> decide

theorem table_low {base : Addr} (hb : base = 1048576 ∨ base = 1052480) {i j : Nat} (hi : i < 488) (hj : j < 8) :
    (base + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j).toNat < (0x200000 : Addr).toNat := by
  rcases hb with rfl | rfl <;> simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.reduceToNat] <;>
    omega_using [hi, hj]

/-- A matrix secret key at `0x200000` in `m`, which keeps the tables. -/
theorem secretMem_table {p : Params} (hp : Ok3 p) (m : Mem) :
    MatrixSecretKey p (secretMem p m 0x200000) 0x200000 ∧
      ∀ {base : Addr}, base = 1048576 ∨ base = 1052480 → ∀ {i : Nat}, i < 488 →
        (secretMem p m 0x200000).readW (base + BitVec.ofNat 64 (8 * i)) 64 = m.readW (base + BitVec.ofNat 64 (8 * i)) 64 :=
  ⟨secretMem_holds (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_left (by decide)) (keys_fit hp).1),
    fun hb _ hi => Mem.readW_congr fun _ hj => secretMem_low (keys_fit hp).1 (table_low hb hi hj)⟩

theorem publicMem_table {p : Params} (hp : Ok3 p) (m : Mem) :
    MatrixPublicKey p (publicMem p m 0x200000) 0x200000 ∧
      ∀ {base : Addr}, base = 1048576 ∨ base = 1052480 → ∀ {i : Nat}, i < 488 →
        (publicMem p m 0x200000).readW (base + BitVec.ofNat 64 (8 * i)) 64 = m.readW (base + BitVec.ofNat 64 (8 * i)) 64 :=
  ⟨publicMem_holds (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_left (by decide)) (keys_fit hp).2),
    fun hb _ hi => Mem.readW_congr fun _ hj => publicMem_low (keys_fit hp).2 (table_low hb hi hj)⟩

theorem raw_verify_constants_sat {p : Params} (hp : Ok3 p) (key : KeyForm) {W : Nat} (hW : W ≤ 320) :
    ∃ s, (rawVerifyK p key (abi.withConsts signRootConsts) W).pre s := by
  suffices h : ∃ s, (rawVerifyK p key (abi.withConsts signRootConsts) 320).pre s by
    cases key <;> simp only [rawVerifyK] at h ⊢ <;>
      exact (FrameAbi.abi.withConsts _).stackMono (Nat.le_of_ble_eq_true rfl) hW h
  obtain roots := (staticRoots_entry (by decide) rfl (optimizedSign_sat hp)).2
  let m := (optimizedSignSat p).mem
  have hf : ∀ i < 488, m.readW (1048576 + BitVec.ofNat 64 (8 * i)) 64 =
      Impl.MlDsa.AArch64.Optimized.Ntt.staticNttWords.getD i 0 := roots.forward.held
  have hi : ∀ i < 488, m.readW (1052480 + BitVec.ofNat 64 (8 * i)) 64 =
      Impl.MlDsa.AArch64.Optimized.Inverse.expandedWords.getD i 0 := roots.inverse.held
  have key' := publicMem_table hp m
  exact ⟨rawVerifyConstSat p key (publicMem p m 0x200000), rawVerifyConstSat_pre hp key _
    (fun i h => (key'.2 (.inl rfl) h).trans (hf i h)) (fun i h => (key'.2 (.inr rfl) h).trans (hi i h)) key'.1⟩

end VG.Proof.MlDsa.AArch64.PreparedKey

namespace VG.Proof.MlDsa.AArch64.PreparedKey
open VG.Impl.MlDsa (KeyForm signWords verifyWords)
open VG.Impl.MlDsa.AArch64.PreparedKey (keyArgs rowBytes callRows)
open VG.Impl.Frame.AArch64 (Frames)
open VG VG.AArch64 VG.Spec.MlDsa

theorem verify_entry_verified (v : Proof.Sha3.AArch64.Permutation) (fr : Frames) {p : Params} (hp : Sign.Ok3 p)
    (name : String) (key : KeyForm) :
    VerifiedLr
      (Impl.MlDsa.AArch64.PreparedKey.Verify.entry name
        (Impl.MlDsa.AArch64.PreparedKey.Verify.withCache fr v.callee
          (VG.Impl.MlDsa.AArch64.KeyGen.primsWith v.callee) p) p key)
      (rawVerifyK p key (Verify.OptimizedSelected.selectedAbi)) := by
  obtain ⟨shared, ct⟩ := verify_withCache_sound v fr p hp key
  obtain depth := verify_withCache_dle v fr p
  have habi : Verify.OptimizedSelected.selectedAbi = abi.withConsts Sign.signRootConsts := rfl
  rw [habi]
  exact ⟨verify_entry_constants_correct hp shared depth, verify_entry_constants_ct hp shared ct,
    raw_verify_constants_sat hp key (by decide)⟩

end VG.Proof.MlDsa.AArch64.PreparedKey

namespace VG.Proof.MlDsa.AArch64.PreparedKey
open VG.Impl.MlDsa (KeyForm signWords verifyWords)
open VG.Impl.MlDsa.AArch64.PreparedKey (keyArgs rowBytes callRows)
open VG.Impl.Frame.AArch64 (Frames)
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Proof.MlDsa.AArch64.Sign
open VG.Proof.MlDsa.AArch64.Optimized
open VG.Proof.MlKem.AArch64 (Only)

def rawSignRd (p : Params) (key : KeyForm) (s : State) : List Region :=
  [⟨s.gpr .x0, keySize p p.skLen key⟩, ⟨s.gpr .x1, 64⟩, ⟨s.gpr .x2, 32⟩]

def signRootRd (s : State) : List Region :=
  [⟨s.syms "VG_MLDSA_NTT_EXPANDED",3904⟩, ⟨s.syms "VG_MLDSA_INV_FOLDED",3904⟩]

theorem raw_sign_constants {p : Params} {key : KeyForm} {σ : State}
    (pre : (rawSignK p key (abi.withConsts signRootConsts)).pre σ) :
    (rawSignK p key abi).pre (σ.withRegions (rawSignRd p key σ) σ.wr) ∧
    StaticRoots 144 σ ∧ σ.rd = rawSignRd p key σ ++ signRootRd σ := by
  cases key
  all_goals
    simp only [rawSignK] at pre ⊢
    sig_pre [signContract, signSig, matrixSignContract, matrixSignSig,
      abi, VG.AArch64.argRegs, Abi.withConsts, signRootConsts_eq,
      Abi.constRegions, Abi.constsHeld, TableConstants.staticNttWords_length,
      InverseTable.expandedWords_length, stackBelow] at pre
    obtain ⟨sp, hd, hf, hi, hff, hfw, hfs, hif, hiw, his,
      hfa, hia, ht, hw, d1, d2, d3, d4, d5, d6, d7,
      k1, k2, k3, k4, k5, n1, n2, n3, n4, tail⟩ := pre
    obtain rd := (List.take_append_drop (σ.rd.length - 2) σ.rd).symm
    rw [ht, hd] at rd
    refine ⟨?_, ⟨⟨hf, hff, ?_, hfw, hfs, hfa⟩, ⟨hi, hif, ?_, hiw, his, hia⟩⟩, rd⟩
    · sig_pre [signContract, signSig, matrixSignContract, matrixSignSig,
        abi, VG.AArch64.argRegs]
      exact ⟨sp, rfl, hw, d1, d2, d3, d4, d5, d6, d7,
        k1, k2, k3, k4, k5, n1, n2, n3, n4, tail⟩
    · apply Covers.one
      exact ⟨⟨σ.syms "VG_MLDSA_NTT_EXPANDED",3904⟩,
        List.mem_append_left _ (by rw [rd]; simp), Region.contains_self _ _⟩
    · apply Covers.one
      exact ⟨⟨σ.syms "VG_MLDSA_INV_FOLDED",3904⟩,
        List.mem_append_left _ (by rw [rd]; simp), Region.contains_self _ _⟩

theorem sign_raw_flag {p : Params} {key : KeyForm} {σ : State}
    (pre : (rawSignK p key (abi.withConsts signRootConsts)).pre σ) (hk : key = .matrix) :
    InRegions (σ.rd ++ σ.wr) (σ.gpr .x0 + BitVec.ofNat 64 p.skLen) 8 := by
  have c := raw_sign_constants pre
  obtain ⟨T, hT, hC⟩ := (sign_raw c.1).flag hk
  refine ⟨T, ?_, hC⟩
  rcases List.mem_append.mp hT with h | h
  · rw [c.2.2]
    exact List.mem_append_left _ (List.mem_append_left _ h)
  · exact List.mem_append_right _ h

theorem sign_entry_constants_pre {p : Params} (hp : Ok3 p) {key : KeyForm} {σ s : State}
    (pre : (rawSignK p key (abi.withConsts signRootConsts)).pre σ)
    (o : Only [.x5, .x6] σ s) (hy : s.syms = σ.syms)
    (h5 : s.gpr .x5 = σ.gpr .x0 + BitVec.ofNat 64 (rowsAt p.skLen key))
    (h6 : s.gpr .x6 = rowsSize p p.skLen key σ.mem (σ.gpr .x0)) (hz : key = .matrix → s.gpr .x6 ≠ 0) :
    (signWithRowsContract p (abi.withConsts signRootConsts) 144 key).pre
      (s.callEntry.withRegions (signEntryRd p s ++ signRootRd s) σ.wr) := by
  obtain resources := raw_sign_constants pre
  obtain ob := operation_reset_rd o (rawSignRd p key σ)
  obtain base := sign_entry_pre hp resources.1 ob h5 h6 hz
  obtain roots := operation_static_roots resources.2.1 o hy
  obtain hw : Covers σ.wr s.wr := by rw [o.wr]; exact Covers.refl _
  obtain borrowed : StaticRoots 144
      (s.callEntry.withRegions (signEntryRd p s ++ signRootRd s) σ.wr) :=
    ⟨operation_table_reborrow roots.forward (by simp [signRootRd]) hw,
      operation_table_reborrow roots.inverse (by simp [signRootRd]) hw⟩
  apply sign_cache_pre_extend ?_ borrowed rfl
  simpa only [State.callEntry_withRegions, State.withRegions_withRegions,
    signEntryRd, State.withRegions_gpr, State.withRegions_wr,
    State.callEntry_gpr _ (r := .x0) (by decide), State.callEntry_gpr _ (r := .x1) (by decide),
    State.callEntry_gpr _ (r := .x2) (by decide), State.callEntry_gpr _ (r := .x5) (by decide),
    State.callEntry_gpr _ (r := .x6) (by decide)] using base

end VG.Proof.MlDsa.AArch64.PreparedKey

namespace VG.Proof.MlDsa.AArch64.PreparedKey
open VG.Impl.MlDsa (KeyForm signWords verifyWords)
open VG.Impl.MlDsa.AArch64.PreparedKey (keyArgs rowBytes callRows)
open VG.Impl.Frame.AArch64 (Frames)
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Proof.MlDsa.AArch64.Sign
open VG.Proof.MlKem.AArch64 (Only)

theorem sign_entry_covers {p : Params} (hp : Sign.Ok3 p) {key : KeyForm} {σ s : State}
    (pre : (rawSignK p key abi).pre σ)
    (o : Only [.x5, .x6] σ s)
    (h5 : s.gpr .x5 = σ.gpr .x0 + BitVec.ofNat 64 (rowsAt p.skLen key))
    (h6 : s.gpr .x6 = rowsSize p p.skLen key σ.mem (σ.gpr .x0)) :
    Covers (signEntryRd p s ++ σ.wr) (s.rd ++ s.wr) := by
  have r := sign_raw pre
  have e0 : s.gpr .x0 = σ.gpr .x0 := o.get .x0 (by decide)
  have e1 : s.gpr .x1 = σ.gpr .x1 := o.get .x1 (by decide)
  have e2 : s.gpr .x2 = σ.gpr .x2 := o.get .x2 (by decide)
  have fit : rowsAt p.skLen key + (rowsSize p p.skLen key σ.mem (σ.gpr .x0)).toNat ≤ keySize p p.skLen key := by
    rcases rowsSize_cases hp r.key with hz | ⟨rfl, hz, _⟩
    · rw [hz]
      cases key
      · exact Nat.zero_le _
      · exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq (MatrixKey.bytes_eq p p.skLen).symm)
    · rw [hz]
      exact Nat.le_of_eq (MatrixKey.bytes_eq p p.skLen).symm
  apply Covers.append
  · apply Covers.of_sub
    intro R hR
    simp only [signEntryRd, List.mem_cons, List.not_mem_nil, or_false] at hR
    rw [o.rd, r.rd]
    rcases hR with rfl | rfl | rfl | rfl
    · exact ⟨⟨σ.gpr .x0, keySize p p.skLen key⟩, by simp, 0, by simpa using e0,
        by rw [Nat.zero_add]; exact len_le_size p p.skLen key⟩
    · exact ⟨⟨σ.gpr .x1, 64⟩, by simp, 0, by simpa using e1, Nat.le_refl _⟩
    · exact ⟨⟨σ.gpr .x2, 32⟩, by simp, 0, by simpa using e2, by rw [Nat.zero_add]⟩
    · exact ⟨⟨σ.gpr .x0, keySize p p.skLen key⟩, by simp, rowsAt p.skLen key, h5, by rw [h6]; exact fit⟩
  · rw [o.wr]
    exact Covers.refl _

theorem sign_entry_snapshots {p : Params} {σ s : State} (o : Only [.x5, .x6] σ s) :
    Spec.Sha3.bytesAt s.mem (s.gpr .x0) p.skLen = Spec.Sha3.bytesAt σ.mem (σ.gpr .x0) p.skLen ∧
    Spec.Sha3.bytesAt s.mem (s.gpr .x1) 64 = Spec.Sha3.bytesAt σ.mem (σ.gpr .x1) 64 ∧
    Spec.Sha3.bytesAt s.mem (s.gpr .x2) 32 = Spec.Sha3.bytesAt σ.mem (σ.gpr .x2) 32 := by
  rw [o.mem, o.get .x0 (by decide), o.get .x1 (by decide), o.get .x2 (by decide)]
  exact ⟨rfl, rfl, rfl⟩

theorem sign_entry_constants_covers {p : Params} (hp : Ok3 p) {key : KeyForm} {σ s : State}
    (pre : (rawSignK p key (abi.withConsts signRootConsts)).pre σ)
    (o : Only [.x5, .x6] σ s) (hy : s.syms = σ.syms)
    (h5 : s.gpr .x5 = σ.gpr .x0 + BitVec.ofNat 64 (rowsAt p.skLen key))
    (h6 : s.gpr .x6 = rowsSize p p.skLen key σ.mem (σ.gpr .x0)) :
    Covers ((signEntryRd p s ++ signRootRd s) ++ σ.wr) (s.rd ++ s.wr) := by
  obtain resources := raw_sign_constants pre
  obtain ob := operation_reset_rd o (rawSignRd p key σ)
  obtain base := sign_entry_covers hp resources.1 ob h5 h6
  obtain lift : Covers (rawSignRd p key σ ++ σ.wr) (s.rd ++ s.wr) := by
    rw [o.rd, o.wr]
    change Covers (rawSignRd p key σ ++ σ.wr) (σ.rd ++ σ.wr)
    apply Covers.append
    · apply Covers.of_mem
      intro T hT
      rw [resources.2.2]
      exact List.mem_append_left _ hT
    · exact Covers.refl _
  obtain baseRead : Covers (signEntryRd p s) (s.rd ++ s.wr) := by
    intro a n ⟨T, hT, hC⟩
    apply lift a n
    exact base a n ⟨T, List.mem_append_left _ hT, hC⟩
  obtain rootRead : Covers (signRootRd s) (s.rd ++ s.wr) := by
    apply Covers.left
    apply Covers.of_mem
    intro T hT
    rw [o.rd, resources.2.2]
    apply List.mem_append_right
    simpa only [signRootRd, hy] using hT
  exact Covers.append_left (Covers.append_left baseRead rootRead)
    (Covers.right (by rw [o.wr]; exact Covers.refl _))

end VG.Proof.MlDsa.AArch64.PreparedKey

namespace VG.Proof.MlDsa.AArch64.PreparedKey
open VG.Impl.MlDsa (KeyForm signWords verifyWords)
open VG.Impl.MlDsa.AArch64.PreparedKey (keyArgs rowBytes callRows)
open VG.Impl.Frame.AArch64 (Frames)
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Proof.MlDsa.AArch64.Sign

theorem sign_entry_correct {p : Params} (hp : Ok3 p) {name : String}
    {code : Prog isa} {key : KeyForm}
    (hv : ∀ σ, (signWithRowsContract p (abi.withConsts signRootConsts) 144 key).pre σ →
      ∃ tr t, Exec isa code σ tr t ∧ abiPreserved σ t ∧
        (signWithRowsContract p (abi.withConsts signRootConsts) 144 key).post σ t)
    (hd : Message.DLe 9 code) (σ : State)
    (pre : (rawSignK p key (abi.withConsts signRootConsts)).pre σ) :
    ∃ tr t, Exec isa (Impl.MlDsa.AArch64.PreparedKey.Sign.entry name code p key) σ tr t ∧
      abiPreservedLr σ t ∧ (rawSignK p key (abi.withConsts signRootConsts)).post σ t := by
  obtain main : WP isa (Impl.MlDsa.AArch64.PreparedKey.Sign.entry name code p key) σ
      fun t => abiPreservedLr σ t ∧ (rawSignK p key (abi.withConsts signRootConsts)).post σ t := by
    unfold Impl.MlDsa.AArch64.PreparedKey.Sign.entry
    change WP isa (.seq (.block (keyArgs .x5 .x6 p p.skLen key)) (callRows .x6 name code key)) σ _
    refine WP.seq (WP.mono_syms (sign_args_ok hp key σ (sign_raw_flag pre)) fun s hs sy => ?_)
    have o := hs.1
    refine callRows_ok (fun hz => ?_) fun hk h0 => ?_
    rotate_left
    · subst hk
      refine VG.Proof.MlKem.AArch64.wp_movz (fun t ht h1 => VG.Proof.MlKem.AArch64.wp_nil ⟨⟨fun r hR _ => ?_, ht.sp.trans o.sp,
        fun r hR => (ht.vcs r hR).trans (o.vcs r hR)⟩, ?_⟩)
      · exact (ht.get r (by revert hR; cases r <;> decide)).trans (o.get r (by revert hR; cases r <;> decide))
      · have hkey := (sign_raw (raw_sign_constants pre).1).key
        have hf : matrixKeyFlag p.skLen σ.mem (σ.gpr .x0) = 0 := by
          rcases hkey with ⟨h, -⟩ | ⟨h, -⟩
          · exact h
          · have e := hs.2.2.symm.trans h0
            change matrixKeyFlag p.skLen σ.mem (σ.gpr .x0) * BitVec.ofNat 64 (rowBytes p) = 0 at e
            rw [show matrixKeyFlag p.skLen σ.mem (σ.gpr .x0) = 1 from h] at e
            exact absurd e (rowBytes_ne hp)
        simp only [rawSignK]
        sig_post [matrixSignContract, matrixSignSig, abi, VG.AArch64.argRegs, Abi.withConsts]
        rw [h1]
        exact .inr ⟨rfl, Sign.signMu_none_flag hkey hf⟩
    obtain hc := sign_entry_constants_covers hp pre o sy hs.2.1 hs.2.2
    obtain hcpre := sign_entry_constants_pre hp pre o sy hs.2.1 hs.2.2 hz
    obtain hw : Covers σ.wr s.wr := by rw [o.wr]; exact Covers.refl _
    refine WP.callFV hv hcpre hc hw (fun t hr ht hsp hf hcs hvs post => ?_) (operation_call_bounds hd)
    refine ⟨⟨fun r hR h30 => ?_, hsp.trans o.sp, fun r hR => (hvs r hR).trans (o.vcs r hR)⟩, ?_⟩
    · exact (hcs r hR h30).trans (hs.1.get r (by revert hR h30; cases r <;> decide))
    · obtain snaps := sign_entry_snapshots (p := p) o
      have sk : Spec.Sha3.bytesAt s.mem (s.gpr .x0) p.skLen = Spec.Sha3.bytesAt σ.mem (σ.gpr .x0) p.skLen := snaps.1
      have mu : Spec.Sha3.bytesAt s.mem (s.gpr .x1) 64 = Spec.Sha3.bytesAt σ.mem (σ.gpr .x1) 64 := snaps.2.1
      have rnd : Spec.Sha3.bytesAt s.mem (s.gpr .x2) 32 = Spec.Sha3.bytesAt σ.mem (σ.gpr .x2) 32 := snaps.2.2
      obtain e3 : s.gpr .x3 = σ.gpr .x3 := o.get .x3 (by decide)
      sig_post [signWithRowsContract, signWithRowsSig, abi, VG.AArch64.argRegs, Abi.withConsts] at post
      rw [sk, mu, rnd, e3] at post
      cases key
      all_goals
        simp only [rawSignK]
        sig_post [signContract, signSig, matrixSignContract, matrixSignSig,
          abi, VG.AArch64.argRegs, Abi.withConsts]
        exact post
  obtain ⟨tr, t, he, habi, hpost⟩ := main
  exact ⟨tr, t, he, habi, hpost⟩

end VG.Proof.MlDsa.AArch64.PreparedKey

namespace VG.Proof.MlDsa.AArch64.PreparedKey
open VG.Impl.MlDsa (KeyForm signWords verifyWords)
open VG.Impl.MlDsa.AArch64.PreparedKey (keyArgs rowBytes callRows)
open VG.Impl.Frame.AArch64 (Frames)
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Proof.MlDsa.AArch64.Sign
open VG.Proof.MlKem.AArch64 (Only)

theorem sign_entry_base_pub {p : Params} {key : KeyForm} {σ τ x y : State}
    (px : (rawSignK p key abi).pre σ) (py : (rawSignK p key abi).pre τ)
    (pub : (rawSignK p key abi).pub σ τ)
    (ox : Only [.x5, .x6] σ x)
    (oy : Only [.x5, .x6] τ y)
    (x5 : x.gpr .x5 = σ.gpr .x0 + BitVec.ofNat 64 (rowsAt p.skLen key))
    (x6 : x.gpr .x6 = rowsSize p p.skLen key σ.mem (σ.gpr .x0))
    (y5 : y.gpr .x5 = τ.gpr .x0 + BitVec.ofNat 64 (rowsAt p.skLen key))
    (y6 : y.gpr .x6 = rowsSize p p.skLen key τ.mem (τ.gpr .x0))
    (dx : x.dit = σ.dit) (dy : y.dit = τ.dit) :
    (signWithRowsContract p abi 144 key).pub
      (x.callEntry.withRegions (signEntryRd p x) σ.wr)
      (y.callEntry.withRegions (signEntryRd p y) τ.wr) := by
  obtain hd : σ.dit = τ.dit := by
    cases key
    all_goals
      simp only [rawSignK] at pub
      sig_pub_keep [signContract, signSig, matrixSignContract, matrixSignSig, abi,
        VG.AArch64.argRegs] at pub
      exact pub.2.1
  obtain snapsX := sign_entry_snapshots (p := p) ox
  obtain snapsY := sign_entry_snapshots (p := p) oy
  obtain base : σ.sp = τ.sp ∧
      signLeak p (Spec.Sha3.bytesAt σ.mem (σ.gpr .x0) p.skLen)
        (Spec.Sha3.bytesAt σ.mem (σ.gpr .x1) 64) (Spec.Sha3.bytesAt σ.mem (σ.gpr .x2) 32) =
      signLeak p (Spec.Sha3.bytesAt τ.mem (τ.gpr .x0) p.skLen)
        (Spec.Sha3.bytesAt τ.mem (τ.gpr .x1) 64) (Spec.Sha3.bytesAt τ.mem (τ.gpr .x2) 32) ∧
      σ.gpr .x0 = τ.gpr .x0 ∧ σ.gpr .x1 = τ.gpr .x1 ∧ σ.gpr .x2 = τ.gpr .x2 ∧
      σ.gpr .x3 = τ.gpr .x3 ∧ σ.gpr .x4 = τ.gpr .x4 ∧
      rowsSize p p.skLen key σ.mem (σ.gpr .x0) = rowsSize p p.skLen key τ.mem (τ.gpr .x0) := by
    cases key
    · sig_pub [rawSignK, signContract, signSig, abi, VG.AArch64.argRegs] at pub
      obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := pub
      exact ⟨a1, a2, a3, a4, a5, a6, a7, by unfold rowsSize keyFlag; rfl⟩
    · sig_pub [rawSignK, matrixSignContract, matrixSignSig, abi, VG.AArch64.argRegs] at pub
      obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := pub
      obtain ⟨hf, a2⟩ := matrixLeak_inj a2
      exact ⟨a1, a2, a3, a4, a5, a6, a7, congrArg (· * BitVec.ofNat 64 (rowBytes p)) hf⟩
  sig_pub [signWithRowsContract, signWithRowsSig, abi, VG.AArch64.argRegs]
  refine ⟨?_, dx.trans (hd.trans dy.symm), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ox.sp, oy.sp]
    exact base.1
  · rw [snapsX.1, snapsX.2.1, snapsX.2.2, snapsY.1, snapsY.2.1, snapsY.2.2]
    exact base.2.1
  · exact (ox.get .x0 (by decide)).trans (base.2.2.1.trans (oy.get .x0 (by decide)).symm)
  · exact (ox.get .x1 (by decide)).trans (base.2.2.2.1.trans (oy.get .x1 (by decide)).symm)
  · exact (ox.get .x2 (by decide)).trans (base.2.2.2.2.1.trans (oy.get .x2 (by decide)).symm)
  · exact (ox.get .x3 (by decide)).trans (base.2.2.2.2.2.1.trans (oy.get .x3 (by decide)).symm)
  · exact (ox.get .x4 (by decide)).trans (base.2.2.2.2.2.2.1.trans (oy.get .x4 (by decide)).symm)
  · rw [x5, y5, base.2.2.1]
  · rw [x6, y6, base.2.2.2.2.2.2.2]

theorem raw_sign_constants_pub {p : Params} {key : KeyForm} {x y : State}
    (h : (rawSignK p key (abi.withConsts signRootConsts)).pub x y) :
    (rawSignK p key abi).pub
      (x.withRegions (rawSignRd p key x) x.wr)
      (y.withRegions (rawSignRd p key y) y.wr) ∧
    x.syms "VG_MLDSA_NTT_EXPANDED" = y.syms "VG_MLDSA_NTT_EXPANDED" ∧
    x.syms "VG_MLDSA_INV_FOLDED" = y.syms "VG_MLDSA_INV_FOLDED" := by
  cases key
  all_goals
    simp only [rawSignK] at h ⊢
    sig_pub_keep [signContract, signSig, matrixSignContract, matrixSignSig,
      abi, VG.AArch64.argRegs, Abi.withConsts, signRootConsts_eq] at h
    obtain ⟨sp, hd, hf, hi, leak, h0, h1, h2, h3, h4⟩ := h
    refine ⟨?_, hf, hi⟩
    sig_pub [signContract, signSig, matrixSignContract, matrixSignSig,
      abi, VG.AArch64.argRegs]
    exact ⟨sp, hd, leak, h0, h1, h2, h3, h4⟩

theorem sign_entry_pub {p : Params} {key : KeyForm} {σ τ x y : State}
    (px : (rawSignK p key (abi.withConsts signRootConsts)).pre σ)
    (py : (rawSignK p key (abi.withConsts signRootConsts)).pre τ)
    (pub : (rawSignK p key (abi.withConsts signRootConsts)).pub σ τ)
    (ox : Only [.x5, .x6] σ x)
    (oy : Only [.x5, .x6] τ y)
    (sx : x.syms = σ.syms) (sy : y.syms = τ.syms)
    (x5 : x.gpr .x5 = σ.gpr .x0 + BitVec.ofNat 64 (rowsAt p.skLen key))
    (x6 : x.gpr .x6 = rowsSize p p.skLen key σ.mem (σ.gpr .x0))
    (y5 : y.gpr .x5 = τ.gpr .x0 + BitVec.ofNat 64 (rowsAt p.skLen key))
    (y6 : y.gpr .x6 = rowsSize p p.skLen key τ.mem (τ.gpr .x0))
    (dx : x.dit = σ.dit) (dy : y.dit = τ.dit) :
    (signWithRowsContract p (abi.withConsts signRootConsts) 144 key).pub
      (x.callEntry.withRegions (signEntryRd p x ++ signRootRd x) σ.wr)
      (y.callEntry.withRegions (signEntryRd p y ++ signRootRd y) τ.wr) := by
  obtain pub0 := raw_sign_constants_pub pub
  obtain base := sign_entry_base_pub (raw_sign_constants px).1 (raw_sign_constants py).1
    pub0.1 (operation_reset_rd ox _) (operation_reset_rd oy _) x5 x6 y5 y6 dx dy
  sig_pub_keep [signWithRowsContract, signWithRowsSig, abi, VG.AArch64.argRegs] at base
  sig_pub [signWithRowsContract, signWithRowsSig, abi, VG.AArch64.argRegs,
    Abi.withConsts, signRootConsts_eq]
  obtain ⟨sp, hd, leak, h0, h1, h2, h3, h4, h5, h6⟩ := base
  exact ⟨sp, hd, by simpa only [sx, sy] using pub0.2.1,
    by simpa only [sx, sy] using pub0.2.2,
    leak, h0, h1, h2, h3, h4, h5, h6⟩

end VG.Proof.MlDsa.AArch64.PreparedKey

namespace VG.Proof.MlDsa.AArch64.PreparedKey
open VG.Impl.MlDsa (KeyForm signWords verifyWords)
open VG.Impl.MlDsa.AArch64.PreparedKey (keyArgs rowBytes callRows)
open VG.Impl.Frame.AArch64 (Frames)
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Proof.MlDsa.AArch64.Sign
open VG.Proof.MlKem.AArch64 (Only)

theorem sign_entry_bases {p : Params} {key : KeyForm} {x y : State}
    (h : (rawSignK p key abi).pub x y) : SameIn [.x0] x y := by
  cases key
  all_goals
    simp only [rawSignK] at h
    sig_pub [signContract, signSig, matrixSignContract, matrixSignSig,
      abi, VG.AArch64.argRegs] at h
    exact ⟨fun r hr => by obtain rfl := List.mem_singleton.mp hr; exact h.2.2.1, h.1⟩

def RawSignEntryRel (p : Params) (key : KeyForm) (x y : State) : Prop :=
  (rawSignK p key (abi.withConsts signRootConsts)).pre x ∧
  (rawSignK p key (abi.withConsts signRootConsts)).pre y ∧
  (rawSignK p key (abi.withConsts signRootConsts)).pub x y

/-- Two runs' keys have rows of the same size. -/
theorem sign_entry_rows {p : Params} {key : KeyForm} {σ τ : State} (h : RawSignEntryRel p key σ τ) :
    rowsSize p p.skLen key σ.mem (σ.gpr .x0) = rowsSize p p.skLen key τ.mem (τ.gpr .x0) := by
  have pub := (raw_sign_constants_pub h.2.2).1
  cases key
  · unfold rowsSize keyFlag; rfl
  · sig_pub [rawSignK, matrixSignContract, matrixSignSig, abi, VG.AArch64.argRegs] at pub
    exact congrArg (· * BitVec.ofNat 64 (rowBytes p)) (matrixLeak_inj pub.2.1).1

def SignEntryCallRel (p : Params) (key : KeyForm) (x y : State) : Prop :=
  ∃ σ τ, RawSignEntryRel p key σ τ ∧
    Only [.x5, .x6] σ x ∧ Only [.x5, .x6] τ y ∧
    x.gpr .x5 = σ.gpr .x0 + BitVec.ofNat 64 (rowsAt p.skLen key) ∧
    x.gpr .x6 = rowsSize p p.skLen key σ.mem (σ.gpr .x0) ∧
    y.gpr .x5 = τ.gpr .x0 + BitVec.ofNat 64 (rowsAt p.skLen key) ∧
    y.gpr .x6 = rowsSize p p.skLen key τ.mem (τ.gpr .x0) ∧
    x.syms = σ.syms ∧ y.syms = τ.syms ∧ x.dit = σ.dit ∧ y.dit = τ.dit

def SignEntrySetupOut (p : Params) (key : KeyForm) (s t : State) : Prop :=
  (Only [.x5, .x6] s t ∧
    t.gpr .x5 = s.gpr .x0 + BitVec.ofNat 64 (rowsAt p.skLen key) ∧
    t.gpr .x6 = rowsSize p p.skLen key s.mem (s.gpr .x0)) ∧ t.syms = s.syms

theorem sign_entry_setup_syms_ok {p : Params} (hp : Ok3 p) (key : KeyForm) (s : State)
    (hin : key = .matrix → InRegions (s.rd ++ s.wr) (s.gpr .x0 + BitVec.ofNat 64 p.skLen) 8) :
    WP isa (.block (keyArgs .x5 .x6 p p.skLen key)) s (SignEntrySetupOut p key s) := by
  exact WP.mono_syms (sign_args_ok hp key s hin) (fun _ h hy => ⟨h, hy⟩)

theorem sign_entry_ct {p : Params} (hp : Ok3 p) {name : String} {code : Prog isa} {key : KeyForm}
    (hv : ∀ σ, (signWithRowsContract p (abi.withConsts signRootConsts) 144 key).pre σ →
      ∃ tr t, Exec isa code σ tr t ∧ abiPreserved σ t ∧
        (signWithRowsContract p (abi.withConsts signRootConsts) 144 key).post σ t)
    (hct : ConstantTime isa (signWithRowsContract p (abi.withConsts signRootConsts) 144 key).pre
      (signWithRowsContract p (abi.withConsts signRootConsts) 144 key).pub code) :
    ConstantTime isa (rawSignK p key (abi.withConsts signRootConsts)).pre
      (rawSignK p key (abi.withConsts signRootConsts)).pub
      (Impl.MlDsa.AArch64.PreparedKey.Sign.entry name code p key) := by
  obtain hs : ∀ x y, RawSignEntryRel p key x y → x.sp = y.sp :=
    fun _ _ h => (sign_entry_bases (raw_sign_constants_pub h.2.2).1).2
  obtain trace : RelCT isa (RawSignEntryRel p key)
      (Impl.MlDsa.AArch64.PreparedKey.Sign.entry name code p key) (fun _ _ => True) := by
    unfold Impl.MlDsa.AArch64.PreparedKey.Sign.entry
    change RelCT isa (RawSignEntryRel p key)
      (.seq (.block (keyArgs .x5 .x6 p p.skLen key)) (callRows .x6 name code key)) (fun _ _ => True)
    refine RelCT.seq (R := SignEntryCallRel p key) (RelCT.postDep
      (RelCT.mono ((keyArgs_tr hp key).2) (fun x y h => ?_) (fun _ _ _ => trivial))
      (fun x y h => ⟨WP.dit (keyArgs_noWriteDit (by decide) (by decide) _ _ _) (sign_entry_setup_syms_ok hp key x (sign_raw_flag h.1)),
        WP.dit (keyArgs_noWriteDit (by decide) (by decide) _ _ _) (sign_entry_setup_syms_ok hp key y (sign_raw_flag h.2.1))⟩)
      (fun x y x' y' h hx hy => ?_)) ?_
    · have b := sign_entry_bases (raw_sign_constants_pub h.2.2).1
      exact ⟨fun r hr => b.1 r hr, b.2⟩
    · exact ⟨x, y, h, hx.1.1.1, hy.1.1.1, hx.1.1.2.1, hx.1.1.2.2, hy.1.1.2.1, hy.1.1.2.2,
        hx.1.2, hy.1.2, hx.2, hy.2⟩
    · refine callRows_tr (fun x y ⟨σ, τ, h, ox, oy, _⟩ => ox.sp.trans ((hs σ τ h).trans oy.sp.symm)) (fun x y ⟨σ, τ, h, _, _, _, x6, _, y6, _⟩ => x6.trans ((sign_entry_rows h).trans y6.symm)) ?_
      apply RelCT.callEx hv hct
      rintro x y ⟨⟨σ, τ, h, ox, oy, x5, x6, y5, y6, sx, sy, dx, dy⟩, hz, hz'⟩
      refine ⟨signEntryRd p x ++ signRootRd x, σ.wr,
        signEntryRd p y ++ signRootRd y, τ.wr, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · have px := sign_entry_constants_pre hp h.1 ox sx x5 x6 hz
        simpa only [State.callEntry_withRegions, State.withRegions_withRegions,
          signEntryRd, signRootRd, State.withRegions_gpr, operation_region_syms] using px
      · have py := sign_entry_constants_pre hp h.2.1 oy sy y5 y6 hz'
        simpa only [State.callEntry_withRegions, State.withRegions_withRegions,
          signEntryRd, signRootRd, State.withRegions_gpr, operation_region_syms] using py
      · have pub := sign_entry_pub h.1 h.2.1 h.2.2 ox oy sx sy x5 x6 y5 y6 dx dy
        simpa only [State.callEntry_withRegions, State.withRegions_withRegions,
          signEntryRd, signRootRd, State.withRegions_gpr, operation_region_syms] using pub
      · have cover := sign_entry_constants_covers hp h.1 ox sx x5 x6
        exact cover
      · rw [ox.wr]; exact Covers.refl _
      · have cover := sign_entry_constants_covers hp h.2.1 oy sy y5 y6
        exact cover
      · rw [oy.wr]; exact Covers.refl _
  intro x y tx ty x' y' hx hy hpub ex ey
  exact (trace x y tx ty x' y' ⟨hx, hy, hpub⟩ ex ey).1

end VG.Proof.MlDsa.AArch64.PreparedKey

/-! ## Prepared signing entries have satisfiable layouts -/

namespace VG.Proof.MlDsa.AArch64.PreparedKey
open VG.Impl.MlDsa (KeyForm signWords verifyWords)
open VG.Impl.MlDsa.AArch64.PreparedKey (keyArgs rowBytes callRows)
open VG.Impl.Frame.AArch64 (Frames)
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Proof.MlDsa.AArch64.Sign
open VG.Proof.MlDsa.AArch64.Optimized

def rawSignSat (p : Params) (key : KeyForm) (m : Mem) : State where
  gpr r := match r with
    | .x0 => 0x200000 | .x1 => 0x20000 | .x2 => 0x30000 | .x3 => 0x40000 | .x4 => 0x400000 | _ => 0
  sp := 0x1000000
  mem := m
  rd := [⟨0x200000, keySize p p.skLen key⟩, ⟨0x20000,64⟩, ⟨0x30000,32⟩]
  wr := [⟨0x40000,p.sigLen⟩,⟨0x400000,signWords p key * 8⟩]

theorem raw_sign_sat_pre {p : Params} (hp : Ok3 p) {m : Mem}
    (key : KeyForm) (cached : MatrixSecretKey p m 0x200000) :
    (rawSignK p key abi 224).pre (rawSignSat p key m) := by
  cases key
  · rcases hp with rfl | rfl | rfl
    all_goals
      simp only [rawSignK]
      sig_pre [signContract, signSig, abi, VG.AArch64.argRegs]
      sig_and_intros
      all_goals first | exact Region.disjoint_of_sep (by decide) | decide +kernel
  · rcases hp with rfl | rfl | rfl
    all_goals
      simp only [rawSignK]
      sig_pre [matrixSignContract, matrixSignSig, abi, VG.AArch64.argRegs]
      sig_and_intros
      all_goals first | exact cached | exact Region.disjoint_of_sep (by decide) | decide +kernel

theorem raw_sign_pre_extend {p : Params} {key : KeyForm} {W : Nat} (hW : W = 160 ∨ W = 224) {s : State}
    (h : (rawSignK p key abi W).pre (s.withRegions (rawSignRd p key s) s.wr))
    (hr : StaticRoots W s)
    (hd : s.rd = rawSignRd p key s ++ signRootRd s) :
    (rawSignK p key (abi.withConsts signRootConsts) W).pre s := by
  rcases hW with rfl | rfl <;> cases key
  all_goals
    simp only [rawSignK] at h ⊢
    sig_pre [signContract, signSig, matrixSignContract, matrixSignSig,
      abi, VG.AArch64.argRegs] at h
    sig_pre [signContract, signSig, matrixSignContract, matrixSignSig,
      abi, VG.AArch64.argRegs, Abi.withConsts, signRootConsts_eq,
      Abi.constRegions, Abi.constsHeld, TableConstants.staticNttWords_length,
      InverseTable.expandedWords_length, stackBelow]
    obtain ⟨sp, _rd, wr, d1, d2, d3, d4, d5, d6, d7,
      k1, k2, k3, k4, k5, n1, n2, n3, n4, tail⟩ := h
    exact ⟨sp,by rw [hd]; rfl,hr.forward.held,hr.inverse.held,
      hr.forward.fit,hr.forward.writable,hr.forward.stack,hr.inverse.fit,
      hr.inverse.writable,hr.inverse.stack,
      hr.forward.aligned,hr.inverse.aligned,by rw [hd]; rfl,
      wr,d1,d2,d3,d4,d5,d6,d7,k1,k2,k3,k4,k5,n1,n2,n3,n4,tail⟩

def rawSignConstSat (p : Params) (key : KeyForm) (m : Mem) : State :=
  { rawSignSat p key m with
    syms := fun name => if name = "VG_MLDSA_NTT_EXPANDED" then 1048576 else 1052480
    rd := (rawSignSat p key m).rd ++ [⟨1048576,3904⟩,⟨1052480,3904⟩] }

theorem rawSignConstSat_roots (p : Params) (hp : Ok3 p) (key : KeyForm) (m : Mem)
    (hf : ∀ i < 488, m.readW (1048576 + BitVec.ofNat 64 (8 * i)) 64 =
      Impl.MlDsa.AArch64.Optimized.Ntt.staticNttWords.getD i 0)
    (hi : ∀ i < 488, m.readW (1052480 + BitVec.ofNat 64 (8 * i)) 64 =
      Impl.MlDsa.AArch64.Optimized.Inverse.expandedWords.getD i 0) :
    StaticRoots 224 (rawSignConstSat p key m) := by
  obtain forward : StaticTable 224 "VG_MLDSA_NTT_EXPANDED"
      Impl.MlDsa.AArch64.Optimized.Ntt.staticNttWords (rawSignConstSat p key m) := by
    refine ⟨hf, by dsimp [rawSignConstSat]; decide, ?_, ?_,
      by apply Region.disjoint_of_sep; dsimp [rawSignConstSat,rawSignSat]; decide,
      by rw [show (rawSignConstSat p key m).syms "VG_MLDSA_NTT_EXPANDED" = 1048576 from rfl]; decide⟩
    · exact Covers.one ⟨⟨1048576,3904⟩, by simp [rawSignConstSat], Region.contains_self _ _⟩
    · rcases hp with rfl | rfl | rfl <;> cases key
      all_goals
        simp only [rawSignConstSat,rawSignSat,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
        exact ⟨Region.disjoint_of_sep (by decide),Region.disjoint_of_sep (by decide)⟩
  obtain inverse : StaticTable 224 "VG_MLDSA_INV_FOLDED"
      Impl.MlDsa.AArch64.Optimized.Inverse.expandedWords (rawSignConstSat p key m) := by
    refine ⟨hi, by dsimp [rawSignConstSat]; decide, ?_, ?_,
      by apply Region.disjoint_of_sep; dsimp [rawSignConstSat,rawSignSat]; decide,
      by rw [show (rawSignConstSat p key m).syms "VG_MLDSA_INV_FOLDED" = 1052480 from rfl]; decide⟩
    · exact Covers.one ⟨⟨1052480,3904⟩, by simp [rawSignConstSat], Region.contains_self _ _⟩
    · rcases hp with rfl | rfl | rfl <;> cases key
      all_goals
        simp only [rawSignConstSat,rawSignSat,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
        exact ⟨Region.disjoint_of_sep (by decide),Region.disjoint_of_sep (by decide)⟩
  exact ⟨forward,inverse⟩

theorem rawSignConstSat_pre {p : Params} (hp : Ok3 p) (key : KeyForm) (m : Mem)
    (hf : ∀ i < 488, m.readW (1048576 + BitVec.ofNat 64 (8 * i)) 64 =
      Impl.MlDsa.AArch64.Optimized.Ntt.staticNttWords.getD i 0)
    (hi : ∀ i < 488, m.readW (1052480 + BitVec.ofNat 64 (8 * i)) 64 =
      Impl.MlDsa.AArch64.Optimized.Inverse.expandedWords.getD i 0)
    (cached : MatrixSecretKey p m 0x200000) :
    (rawSignK p key (abi.withConsts signRootConsts) 224).pre
      (rawSignConstSat p key m) := by
  obtain roots := rawSignConstSat_roots p hp key m hf hi
  apply raw_sign_pre_extend (.inr rfl) ?_ roots rfl
  obtain base := raw_sign_sat_pre hp key cached
  cases key
  all_goals
    simp only [rawSignK] at base ⊢
    sig_pre [signContract,signSig,matrixSignContract,matrixSignSig,
      abi,VG.AArch64.argRegs] at base ⊢
    exact base

theorem raw_sign_sat {p : Params} (hp : Ok3 p) (key : KeyForm) {W : Nat} (hW : W ≤ 224) :
    ∃ s, (rawSignK p key (abi.withConsts signRootConsts) W).pre s := by
  suffices h : ∃ s, (rawSignK p key (abi.withConsts signRootConsts) 224).pre s by
    cases key <;> simp only [rawSignK] at h ⊢ <;>
      exact (FrameAbi.abi.withConsts _).stackMono (Nat.le_of_ble_eq_true rfl) hW h
  obtain roots := (staticRoots_entry (by decide) rfl (optimizedSign_sat hp)).2
  let m := (optimizedSignSat p).mem
  have hf : ∀ i < 488, m.readW (1048576 + BitVec.ofNat 64 (8 * i)) 64 =
      Impl.MlDsa.AArch64.Optimized.Ntt.staticNttWords.getD i 0 := roots.forward.held
  have hi : ∀ i < 488, m.readW (1052480 + BitVec.ofNat 64 (8 * i)) 64 =
      Impl.MlDsa.AArch64.Optimized.Inverse.expandedWords.getD i 0 := roots.inverse.held
  have key' := secretMem_table hp m
  exact ⟨rawSignConstSat p key (secretMem p m 0x200000), rawSignConstSat_pre hp key _
    (fun i h => (key'.2 (.inl rfl) h).trans (hf i h)) (fun i h => (key'.2 (.inr rfl) h).trans (hi i h)) key'.1⟩

theorem sign_entry_verified (v : Proof.Sha3.AArch64.Permutation) (fr : Frames) {p : Params} (hp : Ok3 p)
    (name : String) (key : KeyForm) :
    VerifiedLr
      (Impl.MlDsa.AArch64.PreparedKey.Sign.entry name
        (Impl.MlDsa.AArch64.PreparedKey.Sign.withCache fr v.callee (primsWith v.callee) p) p key)
      (rawSignK p key (abi.withConsts signRootConsts)) :=
  ⟨sign_entry_correct hp (withCache_sound v fr p hp key).1 (sign_withCache_dle v fr hp),
    sign_entry_ct hp (withCache_sound v fr p hp key).1 (withCache_sound v fr p hp key).2,
    raw_sign_sat hp key (by decide)⟩
end VG.Proof.MlDsa.AArch64.PreparedKey
