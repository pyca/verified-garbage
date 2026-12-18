module

public import VerifiedGarbage.Spec.Sha3
public import VerifiedGarbage.TCB.Arm.Target
public import VerifiedGarbage.Proof.Framework.Mem
public import VerifiedGarbage.Proof.SlhDsa.Tweak
public import VerifiedGarbage.Impl.SlhDsa.Arm.Layout

/-!
# SLH-DSA on ARMv7: the contract of `thash4`

`thash4(in = r0, stride = r1, len = r2, count = r3)`, with `work` in `r4`,
writes the tweakable hash of the family's `Thash4Fam` (`th`,
`Proof/SlhDsa/Tweak.lean`) of `Mₖ`, the `len` bytes at `in + k·stride`, with
the key `PK.seed`, the first `n` bytes at `in` (lane 0's), to the `n` bytes
at `in + k·stride + n + 32`, for each `k` below `count` (1 to 4):
`SHAKE256(Mₖ, 8n)` for the SHAKE parameter sets
(`Impl/SlhDsa/Arm/Thash4.lean`), and SHA-256 from the hash value after the
key's block, which the code computes, for SHA2's
(`Impl/SlhDsa/Arm/Thash4Sha2.lean`). As AArch64's
(`Proof/SlhDsa/AArch64/Thash4Contract.lean`), with `work` in `r4` and the
count in place of the first output's address. Each implementation is proven
against this contract, and the code above it against any implementation of
its family (`Thash4Impl`). The message lengths are those the family takes
(`LenOk`).

SHA2's reads the hash value of SHA-256 after the key's block at
`work + oMid` (`Impl/SlhDsa/Arm/Layout.lean`), past what it writes, where
the functions above it keep it with `PK.seed` in their lanes (`Env`): the
outputs are the hashes if those bytes are what the family needs with the
key (`Thash4Fam.Mid`, which says nothing for SHAKE's). Whatever they are,
the function keeps to its regions and runs in constant time, so its
precondition does not mention them.

The four lanes are one writable region of `4·stride` bytes from `in`, each
lane `PK.seed ‖ ADRS ‖ M` with its output over the start of `M`, at
`n + 32`, and `n + 32 + n ≤ stride`; each message lies within its lane
(`len ≤ stride`). `work` is a writable region of `workLen` bytes, of which
the function writes the first `workUsed`: it may change those, and of the
lanes only the outputs (of all four lanes, whatever `count`). It uses no
stack. The pointers, `stride`, `len` and `count` are public; the messages
are not. It keeps `r4`–`r11` and `lr`, as the calling convention says.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.Arm

open VG VG.Arm
open VG.Spec.Sha3 (bytesAt)
open VG.Proof.SlhDsa (shakeTh sha2Th TweakOk shakeTh_ok)

/-- A family of tweakable hash functions, as `thash4` computes them: the
output of `n` bytes for a lane's message with the key `pk` (`th`), the
lengths of the lanes' messages it takes for outputs of `n` bytes
(`LenOk`), and what it needs of the 32 bytes at `work + oMid` with the key
`pk` (`Mid`). -/
structure Thash4Fam where
  th : List Byte → List Byte → Nat → List Byte
  LenOk : Nat → Nat → Prop
  Mid : List Byte → List Byte → Prop

/-- SHAKE's: `SHAKE256` of every message. -/
def shakeFam : Thash4Fam where
  th := shakeTh
  LenOk _ _ := True
  Mid _ _ := True

/-- The hash value of SHA-256 after the block `pk ‖ toByte(0, 64 − |pk|)`,
as 32 bytes in memory: its words, each little-endian. -/
def sha2Mid (pk : List Byte) : List Byte :=
  let h := Spec.Sha256.compressList Spec.Sha256.H0 (pk ++ Spec.SlhDsa.toByte 0 (64 - pk.length)) 1
  (List.range 32).map fun j => (h.toList.getD (j / 4) 0).extractLsb' (8 * (j % 4)) 8

/-- SHA2's (security category 1): messages that hold an address and at most
560 bytes after it, which `thash4` pads to at most 10 blocks after
`PK.seed`'s, with the hash value after `PK.seed`'s block at `work + oMid`. -/
def sha2Fam : Thash4Fam where
  th := sha2Th
  LenOk n len := n + 40 ≤ len ∧ len ≤ n + 592
  Mid b pk := b = sha2Mid pk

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

/-- The bytes of `work` that `thash4` writes: SHAKE's state, its
permutation's working space and its saved registers (744 bytes), or SHA2's
blocks, hash values, compression function's working space and saved
registers (904). -/
def workUsed : Nat := 904

/-- The address `b + o` of 64 bits, for a 32-bit `b`. -/
abbrev at' (b : BitVec 32) (o : Nat) : Addr := State.addr b + BitVec.ofNat 64 o

/-- The arguments of `thash4`, for outputs of `n` bytes, at the entry state
`s`. -/
structure Thash4Pre (F : Thash4Fam) (n : Nat) (s : State) : Prop where
  rd : s.rd = []
  wr : s.wr = [⟨State.addr (s.gpr .r0), 4 * (s.gpr .r1).toNat⟩, ⟨State.addr (s.gpr .r4), workLen⟩]
  lanes_work : Region.Disjoint ⟨State.addr (s.gpr .r0), 4 * (s.gpr .r1).toNat⟩ ⟨State.addr (s.gpr .r4), workLen⟩
  lanes_fit : (s.gpr .r0).toNat + 4 * (s.gpr .r1).toNat ≤ 2 ^ 32
  work_fit : (s.gpr .r4).toNat + workLen ≤ 2 ^ 32
  len_pos : 0 < (s.gpr .r2).toNat
  len_mod : (s.gpr .r2).toNat % 8 = 0
  len_le : (s.gpr .r2).toNat ≤ (s.gpr .r1).toNat
  out_fit : n + 32 + n ≤ (s.gpr .r1).toNat
  count_pos : 0 < (s.gpr .r3).toNat
  count_le : (s.gpr .r3).toNat ≤ 4
  len_ok : F.LenOk n (s.gpr .r2).toNat

/-- Lane `k`'s address at the entry state `s`. -/
def laneAt (s : State) (k : Nat) : Addr := at' (s.gpr .r0) (k * (s.gpr .r1).toNat)

/-- Message `k` at the entry state `s`. -/
def msg (s : State) (k : Nat) : List Byte := bytesAt s.mem (laneAt s k) (s.gpr .r2).toNat

/-- The key, `PK.seed`: lane 0's first `n` bytes, at the entry state `s`. -/
def key (s : State) (n : Nat) : List Byte := bytesAt s.mem (State.addr (s.gpr .r0)) n

/-- The 32 bytes at `work + oMid`, at the entry state `s`. -/
def midAt (s : State) : List Byte := bytesAt s.mem (at' (s.gpr .r4) Impl.SlhDsa.Arm.Layout.oMid) 32

/-- Where output `k` goes, at the entry state `s`. -/
def outAt (s : State) (n k : Nat) : Addr := laneAt s k + BitVec.ofNat 64 (n + 32)

/-- The regions `thash4` may change: the outputs of the four lanes and the
first `workUsed` bytes of `work`. -/
def thash4Changes (n : Nat) (s : State) : List Region :=
  (List.range 4).map (fun k => ⟨outAt s n k, n⟩) ++ [⟨State.addr (s.gpr .r4), workUsed⟩]

/-- The contract of `thash4` of the family `F` for outputs of `n` bytes. -/
def thash4Contract (F : Thash4Fam) (n : Nat) : Contract isa where
  pre := Thash4Pre F n
  post s s' :=
    (F.Mid (midAt s) (key s n) → ∀ k < (s.gpr .r3).toNat, bytesAt s'.mem (outAt s n k) n = F.th (key s n) (msg s k) n) ∧
      Frame (thash4Changes n s) s.mem s'.mem
  pub s₁ s₂ := s₁.gpr .r0 = s₂.gpr .r0 ∧ s₁.gpr .r1 = s₂.gpr .r1 ∧ s₁.gpr .r2 = s₂.gpr .r2 ∧
    s₁.gpr .r3 = s₂.gpr .r3 ∧ s₁.gpr .r4 = s₂.gpr .r4 ∧ s₁.sp = s₂.sp

end VG.Proof.SlhDsa.Arm
