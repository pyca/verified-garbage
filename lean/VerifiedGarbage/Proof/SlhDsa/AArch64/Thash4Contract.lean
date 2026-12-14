module

public import VerifiedGarbage.Spec.Sha3
public import VerifiedGarbage.TCB.AArch64.Target
public import VerifiedGarbage.Proof.Framework.Mem
public import VerifiedGarbage.Proof.Framework.AArch64.Call
public import VerifiedGarbage.Proof.SlhDsa.Tweak

/-!
# SLH-DSA on AArch64: the contract of `thash4`

`thash4(in = x0, stride = x1, len = x2, out = x3, work = x4)` writes
the tweakable hash of the family's `Thash4Fam` (`th`, `Proof/SlhDsa/Tweak.lean`)
of `Mₖ`, the `len` bytes at `in + k·stride`, with the key `PK.seed`, the
first `n` bytes at `in` (lane 0's), to the `n` bytes at `out + k·stride`,
for `k` from 0 to 3: `SHAKE256(Mₖ, 8n)` for the SHAKE parameter sets
(`Impl/SlhDsa/AArch64/Thash4.lean`), as x86-64's
(`Proof/SlhDsa/X86_64/Thash4Contract.lean`), and SHA-256 from the hash value
after the key's block, which the code computes, for SHA2's
(`Impl/SlhDsa/AArch64/Thash4Sha2.lean`). Every implementation of it (over
each two-way Keccak-f[1600], `Proof/Variants/KeccakX2/AArch64.lean`, or each
SHA-256 compression function) is proven against this contract, and the code
above it against any of them, of its family. The message lengths are those
the family takes (`LenOk`).

The four lanes are one writable region of `4·stride` bytes from `in`, each
lane `PK.seed ‖ ADRS ‖ M` with its output over the start of `M`:
`out = in + n + 32`, and `n + 32 + n ≤ stride`; each message lies within its
lane (`len ≤ stride`). `work` is a writable region of `workLen` bytes, of
which the function writes the first `workUsed` (the four states, the
permutation's working space and return address, and the callee-saved
registers it saves): it may change those, and of the lanes only the outputs.
There is no table of round constants (the permutation reads its own). Its
calls (`bl`) store nothing on the stack, but the permutation may use the 32
bytes below the stack pointer (`t4Stack`), apart from the lanes and `work`,
which it may change too. The pointers, `stride` and `len` are public; the
messages are not.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.AArch64

open VG VG.AArch64
open VG.Spec.Sha3 (bytesAt)
open VG.Proof.SlhDsa (shakeTh sha2Th TweakOk shakeTh_ok)

/-- A family of tweakable hash functions, as `thash4` computes them: the
output of `n` bytes for a lane's message with the key `pk` (`th`), and the
lengths of the lanes' messages it takes for outputs of `n` bytes
(`LenOk`). -/
structure Thash4Fam where
  th : List Byte → List Byte → Nat → List Byte
  LenOk : Nat → Nat → Prop

/-- SHAKE's: `SHAKE256` of every message. -/
def shakeFam : Thash4Fam where
  th := shakeTh
  LenOk _ _ := True

/-- SHA2's (security category 1): messages that hold an address and at most
560 bytes after it, which `thash4` pads to at most 10 blocks after
`PK.seed`'s. -/
def sha2Fam : Thash4Fam where
  th := sha2Th
  LenOk n len := n + 40 ≤ len ∧ len ≤ n + 592

/-- The family of the parameter sets of a family of hash functions. -/
def Thash4Fam.of : Spec.SlhDsa.Family → Thash4Fam
  | .shake => shakeFam
  | .sha2 => sha2Fam

/-- The family of the parameter set `p`. -/
abbrev famOf (p : Spec.SlhDsa.Params) : Thash4Fam := Thash4Fam.of p.family

/-- What the code above `thash4` needs of the family of the parameter set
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
def workLen : Nat := 1024

/-- The bytes of `work` that `thash4` writes: the states (800), the
permutation's working space and the return address it keeps after it (136),
and the nine callee-saved registers it saves (72). -/
def workUsed : Nat := 1008

/-- The bytes below the stack pointer that `thash4`'s permutation may use. -/
abbrev t4Stack : Nat := 32

/-- The arguments of `thash4`, for outputs of `n` bytes, at the entry state
`s`. -/
structure Thash4Pre (F : Thash4Fam) (n : Nat) (s : State) : Prop where
  rd : s.rd = []
  wr : s.wr = [⟨s.gpr .x0, 4 * (s.gpr .x1).toNat⟩, ⟨s.gpr .x4, workLen⟩]
  lanes_work : Region.Disjoint ⟨s.gpr .x0, 4 * (s.gpr .x1).toNat⟩ ⟨s.gpr .x4, workLen⟩
  lanes_fit : (s.gpr .x0).toNat + 4 * (s.gpr .x1).toNat ≤ 2 ^ 64
  work_fit : (s.gpr .x4).toNat + workLen ≤ 2 ^ 64
  len_pos : 0 < (s.gpr .x2).toNat
  len_mod : (s.gpr .x2).toNat % 8 = 0
  len_le : (s.gpr .x2).toNat ≤ (s.gpr .x1).toNat
  out_eq : s.gpr .x3 = s.gpr .x0 + BitVec.ofNat 64 (n + 32)
  out_fit : n + 32 + n ≤ (s.gpr .x1).toNat
  sp_le : t4Stack ≤ s.sp.toNat
  stk_lanes : (below s.sp t4Stack).Disjoint ⟨s.gpr .x0, 4 * (s.gpr .x1).toNat⟩
  stk_work : (below s.sp t4Stack).Disjoint ⟨s.gpr .x4, workLen⟩
  len_ok : F.LenOk n (s.gpr .x2).toNat

/-- Message `k` at the entry state `s`. -/
def msg (s : State) (k : Nat) : List Byte :=
  bytesAt s.mem (s.gpr .x0 + BitVec.ofNat 64 (k * (s.gpr .x1).toNat)) (s.gpr .x2).toNat

/-- The key, `PK.seed`: lane 0's first `n` bytes, at the entry state `s`. -/
def key (s : State) (n : Nat) : List Byte := bytesAt s.mem (s.gpr .x0) n

/-- Where output `k` goes, at the entry state `s`. -/
def outAt (s : State) (k : Nat) : Addr := s.gpr .x3 + BitVec.ofNat 64 (k * (s.gpr .x1).toNat)

/-- The regions `thash4` may change: the outputs, the first `workUsed`
bytes of `work`, and the stack below the stack pointer. -/
def thash4Changes (n : Nat) (s : State) : List Region :=
  (List.range 4).map (fun k => ⟨outAt s k, n⟩) ++ [⟨s.gpr .x4, workUsed⟩, below s.sp t4Stack]

/-- The contract of `thash4` of the family `F` for outputs of `n` bytes. -/
def thash4Contract (F : Thash4Fam) (n : Nat) : Contract isa where
  pre := Thash4Pre F n
  post s s' :=
    (∀ k < 4, bytesAt s'.mem (outAt s k) n = F.th (key s n) (msg s k) n) ∧
      Frame (thash4Changes n s) s.mem s'.mem
  pub s₁ s₂ := s₁.gpr .x0 = s₂.gpr .x0 ∧ s₁.gpr .x1 = s₂.gpr .x1 ∧ s₁.gpr .x2 = s₂.gpr .x2 ∧
    s₁.gpr .x3 = s₂.gpr .x3 ∧ s₁.gpr .x4 = s₂.gpr .x4 ∧ s₁.sp = s₂.sp

end VG.Proof.SlhDsa.AArch64
