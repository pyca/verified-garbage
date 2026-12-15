module

public import VerifiedGarbage.Spec.Sha3
public import VerifiedGarbage.TCB.AArch64.Target
public import VerifiedGarbage.Proof.Framework.Mem
public import VerifiedGarbage.Proof.Framework.AArch64.Call
public import VerifiedGarbage.Proof.SlhDsa.Tweak
public import VerifiedGarbage.Proof.Sha256.Md

/-!
# SLH-DSA on AArch64: the contract of `thash4`

`thash4(in = x0, stride = x1, len = x2, out = x3, work = x4)` writes
the tweakable hash of the family's `Thash4Fam` (`th`, `Proof/SlhDsa/Tweak.lean`)
of `Mₖ`, the `len` bytes at `in + k·stride`, with the key `PK.seed`, the
first `n` bytes at `in` (lane 0's), to the `n` bytes at `out + k·stride`,
for `k` from 0 to 3: `SHAKE256(Mₖ, 8n)` for the SHAKE parameter sets
(`Impl/SlhDsa/AArch64/Thash4.lean`), as x86-64's
(`Proof/SlhDsa/X86_64/Thash4Contract.lean`), and SHA-256 from the hash value
after the key's block for SHA2's (`Impl/SlhDsa/AArch64/Thash4Sha2.lean`).
Every implementation of it (over each two-way Keccak-f[1600],
`Proof/Variants/KeccakX2/AArch64.lean`, or each SHA-256 compression
function) is proven against this contract, and the code above it against
any of them, of its family. The message lengths are those the family takes
(`LenOk`).

The four lanes are one writable region of `4·stride` bytes from `in`, each
lane `PK.seed ‖ ADRS ‖ M` with its output over the start of `M`:
`out = in + n + 32`, and `n + 32 + n ≤ stride`; each message lies within its
lane (`len ≤ stride`). `work` is a writable region of `workLen` bytes, of
which the function writes the first `workUsed` (the four states, the
permutation's working space and return address, and the callee-saved
registers it saves): it may change those, and of the lanes only the outputs.
What the family needs of the key besides is a table at `work + tabOff`, in
the read-only regions `rds work` (`Tab`): nothing for SHAKE (there is no
table of round constants: the permutation reads its own), and for SHA2 the
hash value of SHA-256 after the block `PK.seed ‖ toByte(0, 48)`, which the
caller computes once for the key (`MidTab`). The outputs are the family's
hashes when the table holds, which the precondition does not require: the
rest of the contract, and its constant time, are about the registers and the
regions alone. Its calls (`bl`) store nothing
on the stack, but the permutation may use the 32 bytes below the stack
pointer (`t4Stack`), apart from the lanes and `work`, which it may change
too. The pointers, `stride` and `len` are public; the messages are not.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.AArch64

open VG VG.AArch64
open VG.Spec.Sha3 (bytesAt)
open VG.Proof.SlhDsa (shakeTh sha2Th TweakOk shakeTh_ok)

/-- Where the family's table is, from `work`, and its size. -/
def tabOff : Nat := 3072
def tabLen : Nat := 32

/-- The region of the table, for `work` at `w`. -/
abbrev tabR (w : Addr) : Region := ⟨w + BitVec.ofNat 64 tabOff, tabLen⟩

/-- The byte of memory at `x` in a witness whose `work` is at `w`: the
table `tab` at `w + tabOff`, zeros elsewhere. -/
def tabMem (tab : Nat → Byte) (w x : Addr) : Byte :=
  if tabOff ≤ (x - w).toNat ∧ (x - w).toNat < tabOff + tabLen then tab ((x - w).toNat - tabOff) else 0

theorem tabMem_at (tab : Nat → Byte) (w : Addr) {q : Nat} (hq : q < 2 ^ 64) :
    tabMem tab w (w + BitVec.ofNat 64 q) = if tabOff ≤ q ∧ q < tabOff + tabLen then tab (q - tabOff) else 0 := by
  simp only [tabMem, Mem.sub_ofNat_toNat w hq]

/-- The bytes of a witness at offsets apart from the table are zeros. -/
theorem bytesAt_tabMem (tab : Nat → Byte) (w : Addr) {o l : Nat} (h : o + l ≤ tabOff ∨ tabOff + tabLen ≤ o)
    (hl : o + l < 2 ^ 64) : bytesAt (tabMem tab w) (w + BitVec.ofNat 64 o) l = List.replicate l 0 := by
  refine List.eq_replicate_iff.mpr ⟨by simp [bytesAt], fun b hb => ?_⟩
  simp only [bytesAt, List.mem_map, List.mem_range] at hb
  obtain ⟨i, hi, rfl⟩ := hb
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, tabMem_at tab w (by omega), ite_eq_right (by simp only [tabOff, tabLen] at h ⊢; omega)]

theorem read_tabMem (tab : Nat → Byte) (w : Addr) {o k : Nat} (h₁ : tabOff ≤ o) (h₂ : o + k ≤ tabOff + tabLen)
    {v : BitVec (8 * k)} (hv : ∀ i < k, tab (o - tabOff + i) = v.extractLsb' (8 * i) 8) :
    Mem.read (tabMem tab w) (w + BitVec.ofNat 64 o) k = v :=
  Mem.read_eq_of_bytes fun i hi => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, tabMem_at tab w (by simp only [tabOff, tabLen] at h₂; omega),
      ite_eq_left (by omega), show o + i - tabOff = o - tabOff + i by omega]
    exact hv i hi

/-- The hash value after the block of the key of `n` zero bytes. -/
def midHV0 (n : Nat) : Spec.Sha256.HashValue :=
  Proof.Sha256.md.compressList Spec.Sha256.H0
    (List.replicate n 0 ++ Spec.SlhDsa.toByte 0 (64 - (List.replicate n (0 : Byte)).length)) 1

/-- `midHV0 n` as its 32 bytes in memory (little-endian words). -/
def midBytes (n i : Nat) : Byte := ((midHV0 n).toList.getD (i / 4) 0).extractLsb' (8 * (i % 4)) 8

/-- A family of tweakable hash functions, as `thash4` computes them: the
output of `n` bytes for a lane's message with the key `pk` (`th`), the
lengths of the lanes' messages it takes for outputs of `n` bytes
(`LenOk`), what the table holds for the key `pk` with `work` at `w`
(`Tab`, which depends only on the table's bytes) and the read-only regions
the function is given for it (`rds`, none or the table's). -/
structure Thash4Fam where
  th : List Byte → List Byte → Nat → List Byte
  LenOk : Nat → Nat → Prop
  Tab : List Byte → Mem → Addr → Prop
  tab_congr : ∀ {pk : List Byte} {m m' : Mem} {w : Addr}, Tab pk m w →
    (∀ q < tabLen, m' (w + BitVec.ofNat 64 (tabOff + q)) = m (w + BitVec.ofNat 64 (tabOff + q))) → Tab pk m' w
  rds : Addr → List Region
  rds_tab : ∀ w, ∀ r ∈ rds w, r = tabR w
  /-- The table for the key of `n` zero bytes, for witnesses: `tabMem (sat n) w`
  holds it with `work` at `w`. -/
  sat : Nat → Nat → Byte
  sat_tab : ∀ n w, Tab (List.replicate n 0) (tabMem (sat n) w) w

/-- The hash value of SHA-256 after the block `pk ‖ toByte(0, 64 − |pk|)`,
at `work + tabOff`. -/
def MidTab (pk : List Byte) (m : Mem) (w : Addr) : Prop :=
  Proof.Sha256.md.stateAt m (w + BitVec.ofNat 64 tabOff) =
    Proof.Sha256.md.compressList Spec.Sha256.H0 (pk ++ Spec.SlhDsa.toByte 0 (64 - pk.length)) 1

theorem midTab_congr {pk : List Byte} {m m' : Mem} {w : Addr} (h : MidTab pk m w)
    (hk : ∀ q < tabLen, m' (w + BitVec.ofNat 64 (tabOff + q)) = m (w + BitVec.ofNat 64 (tabOff + q))) :
    MidTab pk m' w := by
  rw [MidTab, ← h]
  refine Proof.Sha256.md.stateAt_congr fun i hi => ?_
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact hk i (by simp only [tabLen]; omega)

/-- SHAKE's: `SHAKE256` of every message, and no table. -/
def shakeFam : Thash4Fam where
  th := shakeTh
  LenOk _ _ := True
  Tab _ _ _ := True
  tab_congr _ _ := trivial
  rds _ := []
  rds_tab _ _ h := nomatch h
  sat _ _ := 0
  sat_tab _ _ := trivial

theorem midTab_sat (n : Nat) (w : Addr) : MidTab (List.replicate n 0) (tabMem (midBytes n) w) w := by
  show Spec.Sha256.stateAt _ _ = midHV0 n
  apply Vector.ext
  intro j hj
  simp only [Spec.Sha256.stateAt, Vector.getElem_ofFn, Mem.readW, Nat.reduceDiv]
  rw [BitVec.add_assoc, ← BitVec.ofNat_add,
    read_tabMem (midBytes n) w (o := tabOff + 4 * j) (k := 4) (by omega) (by simp only [tabLen]; omega)
      (v := (midHV0 n)[j]) fun i hi => by
        simp only [midBytes]
        rw [show (tabOff + 4 * j - tabOff + i) / 4 = j by omega, show (tabOff + 4 * j - tabOff + i) % 4 = i by omega]
        simp [List.getD_eq_getElem?_getD, hj]]
  exact BitVec.setWidth_eq _

/-- SHA2's (security category 1): messages that hold an address and at most
560 bytes after it, which `thash4` pads to at most 10 blocks after
`PK.seed`'s, and the hash value after `PK.seed`'s block. -/
def sha2Fam : Thash4Fam where
  th := sha2Th
  LenOk n len := n + 40 ≤ len ∧ len ≤ n + 592
  Tab := MidTab
  tab_congr h hk := midTab_congr h hk
  rds w := [tabR w]
  rds_tab _ _ h := List.mem_singleton.mp h
  sat := midBytes
  sat_tab := midTab_sat

/-- `F.Tab` through a frame of regions apart from the table. -/
theorem Thash4Fam.tab_frame (F : Thash4Fam) {pk : List Byte} {rs : List Region} {m m' : Mem} {w : Addr}
    (h : F.Tab pk m w) (hf : Frame rs m m') (hd : ∀ r ∈ rs, Region.Disjoint (tabR w) r) : F.Tab pk m' w :=
  F.tab_congr h fun q hq => by
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    exact hf.bytes (R := tabR w) hd (by simp only [tabLen]; omega) hq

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

/-- Message `k` at the entry state `s`. -/
def msg (s : State) (k : Nat) : List Byte :=
  bytesAt s.mem (s.gpr .x0 + BitVec.ofNat 64 (k * (s.gpr .x1).toNat)) (s.gpr .x2).toNat

/-- The key, `PK.seed`: lane 0's first `n` bytes, at the entry state `s`. -/
def key (s : State) (n : Nat) : List Byte := bytesAt s.mem (s.gpr .x0) n

/-- The arguments of `thash4`, for outputs of `n` bytes, at the entry state
`s`. -/
structure Thash4Pre (F : Thash4Fam) (n : Nat) (s : State) : Prop where
  rd : s.rd = F.rds (s.gpr .x4)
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
  tab_fit : (s.gpr .x4).toNat + tabOff + tabLen ≤ 2 ^ 64

/-- Where output `k` goes, at the entry state `s`. -/
def outAt (s : State) (k : Nat) : Addr := s.gpr .x3 + BitVec.ofNat 64 (k * (s.gpr .x1).toNat)

/-- The regions `thash4` may change: the outputs, the first `workUsed`
bytes of `work`, and the stack below the stack pointer. -/
def thash4Changes (n : Nat) (s : State) : List Region :=
  (List.range 4).map (fun k => ⟨outAt s k, n⟩) ++ [⟨s.gpr .x4, workUsed⟩, below s.sp t4Stack]

/-- The contract of `thash4` of the family `F` for outputs of `n` bytes.
The caller can use the first `count` outputs. A two-state call in SHAKE
verification only promises the first pair. -/
def thash4Contract (F : Thash4Fam) (n : Nat) (count : Nat := 4) : Contract isa where
  pre := Thash4Pre F n
  post s s' :=
    (F.Tab (key s n) s.mem (s.gpr .x4) → ∀ k < count, bytesAt s'.mem (outAt s k) n = F.th (key s n) (msg s k) n) ∧
      Frame (thash4Changes n s) s.mem s'.mem
  pub s₁ s₂ := s₁.gpr .x0 = s₂.gpr .x0 ∧ s₁.gpr .x1 = s₂.gpr .x1 ∧ s₁.gpr .x2 = s₂.gpr .x2 ∧
    s₁.gpr .x3 = s₂.gpr .x3 ∧ s₁.gpr .x4 = s₂.gpr .x4 ∧ s₁.sp = s₂.sp

/-- The contract of `thash1` of the family `F`: `thash4`'s, but only lane
0's output; it may change what `thash4` may. -/
def thash1Contract (F : Thash4Fam) (n : Nat) : Contract isa where
  pre := Thash4Pre F n
  post s s' :=
    (F.Tab (key s n) s.mem (s.gpr .x4) → bytesAt s'.mem (outAt s 0) n = F.th (key s n) (msg s 0) n) ∧
      Frame (thash4Changes n s) s.mem s'.mem
  pub := (thash4Contract F n).pub

/-- A `thash4` is a `thash1`. -/
theorem verified_thash1 {F : Thash4Fam} {n : Nat} {c : Prog isa} (h : Verified AArch64.target c (thash4Contract F n)) :
    Verified AArch64.target c (thash1Contract F n) :=
  ⟨fun s hs => (h.1 s hs).imp fun _ ⟨s', e, a, ho, hf⟩ => ⟨s', e, a, fun ht => ho ht 0 (by decide), hf⟩, h.2.1, h.2.2⟩

end VG.Proof.SlhDsa.AArch64
