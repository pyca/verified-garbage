module

public import VerifiedGarbage.Spec.Sha3
public import VerifiedGarbage.TCB.X86.Target
public import VerifiedGarbage.Proof.Framework.Mem
public import VerifiedGarbage.Proof.Framework.X86.Call
public import VerifiedGarbage.Proof.SlhDsa.Tweak
public import VerifiedGarbage.Proof.Sha256.Md
import VerifiedGarbage.Proof.Framework.Omega

/-!
# SLH-DSA on x86 (32-bit): the contract of `thash4`

`thash4(lanes, stride, len, ks)`, cdecl, with `work` in `ebx`, writes the
tweakable hash of the family's `Thash4Fam` (`th`, `Proof/SlhDsa/Tweak.lean`)
of `Mₖ`, the `len` bytes at `lanes + k·stride`, to the `n` bytes at
`lanes + k·stride + n + 32`, for `k` from 0 to 3: `SHAKE256(Mₖ, 8n)` for the
SHAKE parameter sets (`Impl/SlhDsa/X86/Thash4.lean`). Every implementation
of it is proven against this contract, and the code above it against any of
them, of its family.

The four lanes are one writable region of `4·stride` bytes from `lanes`,
each lane `PK.seed ‖ ADRS ‖ M` with its output over the start of `M`:
`n + 32 + n ≤ stride`; each message lies within its lane
(`len ≤ stride`). `work` is a writable region of `workLen` bytes whose bytes
1600 to 2367 hold what the family needs for some key `PK.seed` (`Tab`):
nothing for SHAKE, for SHA2 the hash value of SHA-256 after the block
`PK.seed ‖ toByte(0, 64 − n)` (`MidTable`), which the function only reads:
it may change the rest of `work`, the 512 bytes at `ks` (the permutation's
working space, for SHAKE), and of the lanes only the outputs, each the
family's `th` of its message with that key. The arguments are the 16 bytes
above the return address, which it only reads: the first three, and the
fourth, in regions of their own, so that a caller may push `ks` in a frame
before the others. Its calls take at most `stack` bytes below the stack
pointer. The pointers, `stride` and `len` are public; the messages are not.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86

open VG VG.X86
open VG.Spec.Sha3 (bytesAt shake256)

/-- The size of `work`. -/
def workLen : Nat := 2400

/-- The hash value of SHA-256 after the block `pk ‖ toByte(0, 64 − |pk|)`,
at `work + 1600`. -/
def MidTable (pk : List Byte) (m : Mem) (work : Addr) : Prop :=
  Proof.Sha256.md.stateAt m (work + BitVec.ofNat 64 1600) =
    Proof.Sha256.md.compressList Spec.Sha256.H0 (pk ++ Spec.SlhDsa.toByte 0 (64 - pk.length)) 1

theorem midTable_congr {pk : List Byte} {m m' : Mem} {w : Addr} (h : MidTable pk m w)
    (hk : ∀ q, 1600 ≤ q → q < 2368 → m' (w + BitVec.ofNat 64 q) = m (w + BitVec.ofNat 64 q)) :
    MidTable pk m' w := by
  rw [MidTable, ← h]
  refine Proof.Sha256.md.stateAt_congr fun i hi => ?_
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact hk _ (by omega_using []) (by omega_using [hi])

/-- A family of tweakable hash functions, as `thash4` computes them: what
`work[1600..2368)` holds for the key `pk` (`Tab`, which depends only on
those bytes), the output of `n` bytes for a lane's message with that key
(`th`), and the lengths of the lanes' messages it takes for outputs of `n`
bytes (`LenOk`). -/
structure Thash4Fam where
  Tab : List Byte → Mem → Addr → Prop
  tab_congr : ∀ {pk : List Byte} {m m' : Mem} {w : Addr}, Tab pk m w →
    (∀ q, 1600 ≤ q → q < 2368 → m' (w + BitVec.ofNat 64 q) = m (w + BitVec.ofNat 64 q)) → Tab pk m' w
  th : List Byte → List Byte → Nat → List Byte
  LenOk : Nat → Nat → Prop

/-- SHAKE's: no table, `SHAKE256` of every message. -/
def shakeFam : Thash4Fam where
  Tab _ _ _ := True
  tab_congr _ _ := trivial
  th := shakeTh
  LenOk _ _ := True

/-- SHA2's (security category 1): the hash value after `PK.seed`'s block,
and messages that hold an address and at most 560 bytes after it, a whole
number of 16-byte rows (the code copies them 16 bytes at a time). -/
def sha2Fam : Thash4Fam where
  Tab := MidTable
  tab_congr h hk := midTable_congr h hk
  th := sha2Th
  LenOk n len := n + 40 ≤ len ∧ len ≤ n + 592 ∧ len % 16 = 0

/-- The family of the parameter sets of a family of hash functions. -/
def Thash4Fam.of : Spec.SlhDsa.Family → Thash4Fam
  | .shake => shakeFam
  | .sha2 => sha2Fam

/-- `F.Tab` through a frame of regions apart from the table's bytes. -/
theorem Thash4Fam.tab_frame (F : Thash4Fam) {pk : List Byte} {rs : List Region} {m m' : Mem} {w : Addr}
    (h : F.Tab pk m w) (hf : Frame rs m m')
    (hd : ∀ q, 1600 ≤ q → q < 2368 → ∀ r ∈ rs, Region.Disjoint ⟨w + BitVec.ofNat 64 q, 1⟩ r) : F.Tab pk m' w :=
  F.tab_congr h fun q h₁ h₂ => by
    have e := hf.bytes (R := ⟨w + BitVec.ofNat 64 q, 1⟩) (hd q h₁ h₂) (show 1 ≤ 2 ^ 64 by decide)
      (show 0 < 1 by decide)
    simpa using e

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
    all_goals exact ⟨by decide, by decide, by decide⟩

/-! ## The contract -/

section
variable (s : State)

/-- The lanes, `stride`, `len`, `ks` and `work`. -/
abbrev lanes : BitVec 32 := arg s 0
abbrev stride : Nat := (arg s 1).toNat
abbrev msgLen : Nat := (arg s 2).toNat
abbrev ks : BitVec 32 := arg s 3
abbrev work : BitVec 32 := s.gpr .ebx

/-- The regions: the lanes, `work`, `ks`, the arguments, the fourth
argument, the return address. -/
abbrev lanesR : Region := ⟨(lanes s).setWidth 64, 4 * stride s⟩
abbrev workR : Region := ⟨(work s).setWidth 64, workLen⟩
abbrev ksR : Region := ⟨(ks s).setWidth 64, 512⟩
abbrev argsR (k : Nat) : Region := ⟨argAddr s 0, 4 * k⟩
abbrev kargR : Region := ⟨argAddr s 3, 4⟩
abbrev retR : Region := ⟨(s.gpr .esp).setWidth 64, 4⟩
end

/-- The arguments of `thash4`, for outputs of `n` bytes, at the entry state
`s`, with `stack` bytes below the stack pointer for its calls. -/
structure Thash4Pre (F : Thash4Fam) (n stack : Nat) (s : State) : Prop where
  rd : s.rd = [argsR s 3, kargR s]
  wr : s.wr = [lanesR s, workR s, ksR s]
  sp : stack ≤ (s.gpr .esp).toNat
  sp' : (s.gpr .esp).toNat + 20 ≤ 2 ^ 32
  lanes_work : (lanesR s).Disjoint (workR s)
  lanes_ks : (lanesR s).Disjoint (ksR s)
  work_ks : (workR s).Disjoint (ksR s)
  args_lanes : (argsR s 4).Disjoint (lanesR s)
  args_work : (argsR s 4).Disjoint (workR s)
  args_ks : (argsR s 4).Disjoint (ksR s)
  ret_lanes : (retR s).Disjoint (lanesR s)
  ret_work : (retR s).Disjoint (workR s)
  ret_ks : (retR s).Disjoint (ksR s)
  stk_lanes : (below (s.gpr .esp) stack).Disjoint (lanesR s)
  stk_work : (below (s.gpr .esp) stack).Disjoint (workR s)
  stk_ks : (below (s.gpr .esp) stack).Disjoint (ksR s)
  stk_args : (below (s.gpr .esp) stack).Disjoint (argsR s 4)
  lanes_fit : (lanes s).toNat + 4 * stride s < 2 ^ 32
  work_fit : (work s).toNat + workLen ≤ 2 ^ 32
  ks_fit : (ks s).toNat + 512 ≤ 2 ^ 32
  len_pos : 0 < msgLen s
  len_mod : msgLen s % 8 = 0
  len_le : msgLen s ≤ stride s
  out_fit : n + 32 + n ≤ stride s
  tab : ∃ pk, F.Tab pk s.mem ((work s).setWidth 64)
  len_ok : F.LenOk n (msgLen s)

/-- Message `k` at the entry state `s`. -/
def msg (s : State) (k : Nat) : List Byte :=
  bytesAt s.mem ((lanes s).setWidth 64 + BitVec.ofNat 64 (k * stride s)) (msgLen s)

/-- Where output `k` goes, at the entry state `s`. -/
def outAt (n : Nat) (s : State) (k : Nat) : Addr :=
  (lanes s).setWidth 64 + BitVec.ofNat 64 (k * stride s + n + 32)

/-- The regions `thash4` may change: the outputs, `work` but its table, and
the `stack` bytes below the stack pointer its calls use. -/
def thash4Changes (n stack : Nat) (s : State) : List Region :=
  (List.range 4).map (fun k => ⟨outAt n s k, n⟩) ++
    [⟨(work s).setWidth 64, 1600⟩, ⟨(work s).setWidth 64 + BitVec.ofNat 64 2368, workLen - 2368⟩, ksR s,
      below (s.gpr .esp) stack]

/-- The contract of `thash4` of the family `F` for outputs of `n` bytes,
whose calls take at most `stack` bytes below the stack pointer. The caller
can use the first `count` outputs: `thash1`, which only verification's
hashes of one lane call, promises lane 0's (`count` 1), and may change
what `thash4` may. -/
def thash4Contract (F : Thash4Fam) (n stack : Nat) (count : Nat := 4) : Contract isa where
  pre := Thash4Pre F n stack
  post s s' :=
    (∀ pk, F.Tab pk s.mem ((work s).setWidth 64) → ∀ k < count, bytesAt s'.mem (outAt n s k) n = F.th pk (msg s k) n) ∧
      Frame (thash4Changes n stack s) s.mem s'.mem
  pub s₁ s₂ := s₁.gpr .esp = s₂.gpr .esp ∧ s₁.gpr .ebx = s₂.gpr .ebx ∧ arg s₁ 0 = arg s₂ 0 ∧
    arg s₁ 1 = arg s₂ 1 ∧ arg s₁ 2 = arg s₂ 2 ∧ arg s₁ 3 = arg s₂ 3

/-- A `thash4` is a `thash1`, or meets the contract for any fewer outputs. -/
theorem verified_thash1 {F : Thash4Fam} {n stack count : Nat} {c : Prog isa}
    (h : Verified X86.target c (thash4Contract F n stack)) (hc : count ≤ 4 := by decide) :
    Verified X86.target c (thash4Contract F n stack count) :=
  ⟨fun s hs => (h.1 s hs).imp fun _ ⟨s', e, a, ho, hf⟩ =>
    ⟨s', e, a, fun pk ht k hk => ho pk ht k (Nat.lt_of_lt_of_le hk hc), hf⟩, h.2.1, h.2.2⟩

end VG.Proof.SlhDsa.X86
