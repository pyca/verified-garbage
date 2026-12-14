module

public import VerifiedGarbage.Spec.Sha3
public import VerifiedGarbage.TCB.PPC64LE.Target
public import VerifiedGarbage.Proof.Framework.Mem
public import VerifiedGarbage.Proof.Framework.PPC64LE.Call
public import VerifiedGarbage.Proof.SlhDsa.Tweak

/-!
# SLH-DSA on PPC64LE: the contract of `thash4`

`thash4(in = r3, stride = r4, len = r5, out = r6, work = r7)` writes
the tweakable hash of the family's `Thash4Fam` (`th`, `Proof/SlhDsa/Tweak.lean`)
of `Mₖ`, the `len` bytes at `in + k·stride`, with the key `PK.seed`, the
first `n` bytes at `in` (lane 0's), to the `n` bytes at `out + k·stride`,
for `k` from 0 to 3: `SHAKE256(Mₖ, 8n)` for the SHAKE parameter sets
(`Impl/SlhDsa/PPC64LE/Thash4.lean`), as AArch64's
(`Proof/SlhDsa/AArch64/Thash4Contract.lean`), and SHA-256 from the hash value
after the key's block, which the code computes, for SHA2's
(`Impl/SlhDsa/PPC64LE/Thash4Sha2.lean`). Both implementations of it are proven against this contract, and the code
above it against either, of its family. The message lengths are those
the family takes (`LenOk`).

The four lanes are one writable region of `4·stride` bytes from `in`, each
lane `PK.seed ‖ ADRS ‖ M` with its output over the start of `M`:
`out = in + n + 32`, and `n + 32 + n ≤ stride`; each message lies within its
lane (`len ≤ stride`). `work` is a writable region of `workLen` bytes, of
which the function writes the first `workUsed` (the four states, the
permutation's working space and return address, and the callee-saved
registers it saves): it may change those, and of the lanes only the outputs.
Its calls (`bl`) store nothing on the stack, and the functions it calls
make no frame: the stack it may use below the stack pointer, `t4Stack`, is
empty, kept for the shape of the contracts above it. The pointers, `stride` and `len` are public; the
messages are not.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.PPC64LE

open VG VG.PPC64LE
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
permutation's working space (128), and the nine callee-saved registers it
saves and its return address (80). -/
def workUsed : Nat := 1008

/-- The bytes below the stack pointer that `thash4` may use: none. -/
abbrev t4Stack : Nat := 0

/-- The arguments of `thash4`, for outputs of `n` bytes, at the entry state
`s`. -/
structure Thash4Pre (F : Thash4Fam) (n : Nat) (s : State) : Prop where
  rd : s.rd = []
  wr : s.wr = [⟨s.gpr .r3, 4 * (s.gpr .r4).toNat⟩, ⟨s.gpr .r7, workLen⟩]
  lanes_work : Region.Disjoint ⟨s.gpr .r3, 4 * (s.gpr .r4).toNat⟩ ⟨s.gpr .r7, workLen⟩
  lanes_fit : (s.gpr .r3).toNat + 4 * (s.gpr .r4).toNat ≤ 2 ^ 64
  work_fit : (s.gpr .r7).toNat + workLen ≤ 2 ^ 64
  len_pos : 0 < (s.gpr .r5).toNat
  len_mod : (s.gpr .r5).toNat % 8 = 0
  len_le : (s.gpr .r5).toNat ≤ (s.gpr .r4).toNat
  out_eq : s.gpr .r6 = s.gpr .r3 + BitVec.ofNat 64 (n + 32)
  out_fit : n + 32 + n ≤ (s.gpr .r4).toNat
  sp_le : t4Stack ≤ s.sp.toNat
  stk_lanes : (below s.sp t4Stack).Disjoint ⟨s.gpr .r3, 4 * (s.gpr .r4).toNat⟩
  stk_work : (below s.sp t4Stack).Disjoint ⟨s.gpr .r7, workLen⟩
  len_ok : F.LenOk n (s.gpr .r5).toNat

/-- Message `k` at the entry state `s`. -/
def msg (s : State) (k : Nat) : List Byte :=
  bytesAt s.mem (s.gpr .r3 + BitVec.ofNat 64 (k * (s.gpr .r4).toNat)) (s.gpr .r5).toNat

/-- The key, `PK.seed`: lane 0's first `n` bytes, at the entry state `s`. -/
def key (s : State) (n : Nat) : List Byte := bytesAt s.mem (s.gpr .r3) n

/-- Where output `k` goes, at the entry state `s`. -/
def outAt (s : State) (k : Nat) : Addr := s.gpr .r6 + BitVec.ofNat 64 (k * (s.gpr .r4).toNat)

/-- The regions `thash4` may change: the outputs, the first `workUsed`
bytes of `work`, and the stack below the stack pointer. -/
def thash4Changes (n : Nat) (s : State) : List Region :=
  (List.range 4).map (fun k => ⟨outAt s k, n⟩) ++ [⟨s.gpr .r7, workUsed⟩, below s.sp t4Stack]

/-- The contract of `thash4` of the family `F` for outputs of `n` bytes. -/
def thash4Contract (F : Thash4Fam) (n : Nat) : Contract isa where
  pre := Thash4Pre F n
  post s s' :=
    (∀ k < 4, bytesAt s'.mem (outAt s k) n = F.th (key s n) (msg s k) n) ∧
      Frame (thash4Changes n s) s.mem s'.mem
  pub s₁ s₂ := s₁.gpr .r3 = s₂.gpr .r3 ∧ s₁.gpr .r4 = s₂.gpr .r4 ∧ s₁.gpr .r5 = s₂.gpr .r5 ∧
    s₁.gpr .r6 = s₂.gpr .r6 ∧ s₁.gpr .r7 = s₂.gpr .r7 ∧ s₁.sp = s₂.sp

end VG.Proof.SlhDsa.PPC64LE
