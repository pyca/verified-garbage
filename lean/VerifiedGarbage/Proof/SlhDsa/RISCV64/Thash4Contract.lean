module

public import VerifiedGarbage.Spec.Sha3
public import VerifiedGarbage.Spec.Sha256
public import VerifiedGarbage.TCB.RISCV64.Target
public import VerifiedGarbage.Proof.Framework.Mem
public import VerifiedGarbage.Proof.Framework.RISCV64.Call
public import VerifiedGarbage.Proof.SlhDsa.Tweak
public import VerifiedGarbage.Impl.SlhDsa.RISCV64.Thash4Sha2
import VerifiedGarbage.Proof.Sha256.Stream

/-!
# SLH-DSA on RISC-V: the contract of `thash`

`thash(in = a0, stride = a1, len = a2, out = a3, work = a4)` of `L` lanes
(1 or 4) writes the tweakable hash of the family's `Thash4Fam` (`th`,
`Proof/SlhDsa/Tweak.lean`) of `Mₖ`, the `len` bytes at `in + k·stride`,
with the key `PK.seed`, the first `n` bytes at `in` (lane 0's), to the `n`
bytes at `out + k·stride`, for `k` below `L`: `SHAKE256(Mₖ, 8n)` for the
SHAKE parameter sets (`Impl/SlhDsa/RISCV64/Thash4.lean`), and SHA-256 from
the hash value after the key's block for SHA2's
(`Impl/SlhDsa/RISCV64/Thash4Sha2.lean`), which the caller has computed to
`work[MID]` (`Thash4Fam.Ready`) and the function only reads. As AArch64's
(`Proof/SlhDsa/AArch64/Thash4Contract.lean`), for any number of lanes, and
with `in`, `stride` and `work` 8-byte aligned, as the model's accesses must be.

The `L` lanes are one writable region of `L·stride` bytes from `in`, each
lane `PK.seed ‖ ADRS ‖ M` with its output over the start of `M`:
`out = in + n + 32`, and `n + 32 + n ≤ stride`; each message lies within its
lane (`len ≤ stride`). `work` is a writable region of `workLen` bytes, of
which the function writes the first `workUsed` (the states and the saved
registers): it may change those, and of the lanes only the outputs; the hash
value at `work[MID]` is past them. The SHAKE function's permutation takes a
frame of 608 bytes below the stack pointer (`t4Stack`), apart from the lanes
and `work`, which it may change too. The pointers, `stride` and `len` are
public; the messages are not.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.RISCV64

open VG VG.RISCV64
open VG.Spec.Sha3 (bytesAt)
open VG.Proof.SlhDsa (shakeTh sha2Th TweakOk shakeTh_ok)

/-- A family of tweakable hash functions, as `thash` computes them: the
output of `n` bytes for a lane's message with the key `pk` (`th`), the
lengths of the lanes' messages it takes for outputs of `n` bytes (`LenOk`),
and what it needs of `work`, at its address `w`, for the key `pk` in the
memory `m` (`Ready`), which depends only on its bytes from `oMid` on
(`ready_frame`). -/
structure Thash4Fam where
  th : List Byte → List Byte → Nat → List Byte
  LenOk : Nat → Nat → Prop
  Ready : Mem → Addr → List Byte → Prop
  ready_frame : ∀ {m m' : Mem} {w : Addr} {pk : List Byte},
    (∀ i < 32, m' (w + BitVec.ofNat 64 (Impl.SlhDsa.RISCV64.Thash4Sha2.oMid + i)) =
      m (w + BitVec.ofNat 64 (Impl.SlhDsa.RISCV64.Thash4Sha2.oMid + i))) →
    Ready m w pk → Ready m' w pk

/-- SHAKE's: `SHAKE256` of every message. -/
def shakeFam : Thash4Fam where
  th := shakeTh
  LenOk _ _ := True
  Ready _ _ _ := True
  ready_frame _ h := h

/-- The hash value of SHA-256 after the key's block, `pk ‖ toByte(0, 64 − |pk|)`. -/
def midOf (pk : List Byte) : Spec.Sha256.HashValue :=
  Spec.Sha256.compressList Spec.Sha256.H0 (pk ++ Spec.SlhDsa.toByte 0 (64 - pk.length)) 1

/-- SHA2's (security category 1): messages that hold an address and at most
560 bytes after it, which `thash` pads to at most 10 blocks after
`PK.seed`'s; `work[MID]` holds the hash value after `PK.seed`'s block. -/
def sha2Fam : Thash4Fam where
  th := sha2Th
  LenOk n len := n + 40 ≤ len ∧ len ≤ n + 592
  Ready m w pk := Spec.Sha256.stateAt m (w + BitVec.ofNat 64 Impl.SlhDsa.RISCV64.Thash4Sha2.oMid) = midOf pk
  ready_frame {m m' w pk} h hr := by
    refine Eq.trans (Proof.Sha256.Stream.stateAt_congr fun i hi => ?_) hr
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact h i hi

/-- The family of the parameter sets of a family of hash functions. -/
def Thash4Fam.of : Spec.SlhDsa.Family → Thash4Fam
  | .shake => shakeFam
  | .sha2 => sha2Fam

/-- The family of the parameter set `p`. -/
abbrev famOf (p : Spec.SlhDsa.Params) : Thash4Fam := Thash4Fam.of p.family

/-- What the code above `thash` needs of the family of the parameter set
`p`: that it computes `p`'s tweakable hash functions, and takes the lengths
of their lanes' messages (`F` and `PRF`, `H`, `T_len` and `T_k`). -/
structure FamOk (p : Spec.SlhDsa.Params) : Prop where
  tw : TweakOk (famOf p).th p
  lenF : (famOf p).LenOk p.n (2 * p.n + 32)
  lenH : (famOf p).LenOk p.n (3 * p.n + 32)
  lenT : (famOf p).LenOk p.n (p.n + 32 + p.len * p.n)
  lenK : (famOf p).LenOk p.n (p.n + 32 + p.k * p.n)

theorem famOf_shake {p : Spec.SlhDsa.Params} (hf : p.family = .shake) : famOf p = shakeFam := by
  simp only [famOf, hf, Thash4Fam.of]

theorem famOf_sha2 {p : Spec.SlhDsa.Params} (hf : p.family = .sha2) : famOf p = sha2Fam := by
  simp only [famOf, hf, Thash4Fam.of]

theorem FamOk.shake {p : Spec.SlhDsa.Params} (hf : p.family = .shake) : FamOk p := by
  have e : famOf p = shakeFam := famOf_shake hf
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [e]
  · exact shakeTh_ok hf
  all_goals exact trivial

theorem FamOk.of_fam7 {p : Spec.SlhDsa.Params} (h : Proof.SlhDsa.Fam7 p) : FamOk p := by
  rcases h with hf | rfl
  · exact FamOk.shake hf
  · have e : famOf Spec.SlhDsa.sha2_128s = sha2Fam := famOf_sha2 rfl
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [e]
    · exact Proof.SlhDsa.sha2Th_ok rfl rfl (by decide)
    all_goals exact ⟨by decide, by decide⟩

/-- The size of `work`. -/
def workLen : Nat := 1440

/-- The bytes of `work` that `thash` writes: the four states (800), the
permutation's working space (512) and the ten registers it saves (80), for
SHAKE; less for SHA2. -/
def workUsed : Nat := 1392

/-- The bytes below the stack pointer that `thash`'s permutation may use. -/
abbrev t4Stack : Nat := 608

/-- The arguments of `thash` of `L` lanes, for outputs of `n` bytes, at the
entry state `s`. -/
structure Thash4Pre (F : Thash4Fam) (L n : Nat) (s : State) : Prop where
  rd : s.rd = []
  wr : s.wr = [⟨s.gpr .a0, L * (s.gpr .a1).toNat⟩, ⟨s.gpr .a4, workLen⟩]
  lanes_work : Region.Disjoint ⟨s.gpr .a0, L * (s.gpr .a1).toNat⟩ ⟨s.gpr .a4, workLen⟩
  lanes_fit : (s.gpr .a0).toNat + L * (s.gpr .a1).toNat ≤ 2 ^ 64
  work_fit : (s.gpr .a4).toNat + workLen ≤ 2 ^ 64
  in_al : (s.gpr .a0).toNat % 8 = 0
  stride_al : (s.gpr .a1).toNat % 8 = 0
  work_al : (s.gpr .a4).toNat % 8 = 0
  len_pos : 0 < (s.gpr .a2).toNat
  len_mod : (s.gpr .a2).toNat % 8 = 0
  len_le : (s.gpr .a2).toNat ≤ (s.gpr .a1).toNat
  out_eq : s.gpr .a3 = s.gpr .a0 + BitVec.ofNat 64 (n + 32)
  out_fit : n + 32 + n ≤ (s.gpr .a1).toNat
  sp_al : s.sp.toNat % 16 = 0
  sp_le : t4Stack ≤ s.sp.toNat
  stk_lanes : (below s.sp t4Stack).Disjoint ⟨s.gpr .a0, L * (s.gpr .a1).toNat⟩
  stk_work : (below s.sp t4Stack).Disjoint ⟨s.gpr .a4, workLen⟩
  len_ok : F.LenOk n (s.gpr .a2).toNat
  ready : F.Ready s.mem (s.gpr .a4) (bytesAt s.mem (s.gpr .a0) n)

/-- Message `k` at the entry state `s`. -/
def msg (s : State) (k : Nat) : List Byte :=
  bytesAt s.mem (s.gpr .a0 + BitVec.ofNat 64 (k * (s.gpr .a1).toNat)) (s.gpr .a2).toNat

/-- The key, `PK.seed`: lane 0's first `n` bytes, at the entry state `s`. -/
def key (s : State) (n : Nat) : List Byte := bytesAt s.mem (s.gpr .a0) n

/-- Where output `k` goes, at the entry state `s`. -/
def outAt (s : State) (k : Nat) : Addr := s.gpr .a3 + BitVec.ofNat 64 (k * (s.gpr .a1).toNat)

/-- The regions `thash` may change: the outputs, the first `workUsed`
bytes of `work`, and the stack below the stack pointer. -/
def thash4Changes (L n : Nat) (s : State) : List Region :=
  (List.range L).map (fun k => ⟨outAt s k, n⟩) ++ [⟨s.gpr .a4, workUsed⟩, below s.sp t4Stack]

/-- The contract of `thash` of `L` lanes of the family `F` for outputs of
`n` bytes. -/
def thash4Contract (F : Thash4Fam) (L n : Nat) : Contract isa where
  pre := Thash4Pre F L n
  post s s' :=
    (∀ k < L, bytesAt s'.mem (outAt s k) n = F.th (key s n) (msg s k) n) ∧
      Frame (thash4Changes L n s) s.mem s'.mem
  pub s₁ s₂ := s₁.gpr .a0 = s₂.gpr .a0 ∧ s₁.gpr .a1 = s₂.gpr .a1 ∧ s₁.gpr .a2 = s₂.gpr .a2 ∧
    s₁.gpr .a3 = s₂.gpr .a3 ∧ s₁.gpr .a4 = s₂.gpr .a4 ∧ s₁.sp = s₂.sp

end VG.Proof.SlhDsa.RISCV64
