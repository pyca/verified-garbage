module

public import VerifiedGarbage.Spec.Sha3
public import VerifiedGarbage.TCB.X86_64.Target
public import VerifiedGarbage.Proof.Framework.Mem
public import VerifiedGarbage.Proof.Framework.X86_64.Call
public import VerifiedGarbage.Proof.SlhDsa.Tweak
public import VerifiedGarbage.Proof.Sha256.Md
import VerifiedGarbage.Proof.Framework.Omega

/-!
# SLH-DSA on x86-64: the contract of `thash4`

`thash4(in = rdi, stride = rsi, len = rdx, out = rcx, work = r8)` writes
the tweakable hash of the family's `Thash4Fam` (`th`, `Proof/SlhDsa/Tweak.lean`)
of `Mₖ`, the `len` bytes at `in + k·stride`, to the `n` bytes at
`out + k·stride`, for `k` from 0 to 3: `SHAKE256(Mₖ, 8n)` for the SHAKE
parameter sets (`Impl/SlhDsa/X86_64/Thash4.lean`). Every implementation of
it (the four hashes one after the other, or at once in vector registers) is
proven against this contract, and the code above it against any of them, of
its family.

The four lanes are one writable region of `4·stride` bytes from `in`, each
lane `PK.seed ‖ ADRS ‖ M` with its output over the start of `M`:
`out = in + n + 32`, and `n + 32 + n ≤ stride`; each message lies within its
lane (`len ≤ stride`). `work` is a writable region of
`workLen` bytes whose bytes 1600 to 2367 hold what the family needs for
some key `PK.seed` (`Tab`): for SHAKE the table of the round constants of the
four-way permutation (`RcTable`), for SHA2 the hash value of SHA-256 after
the block `PK.seed ‖ toByte(0, 64 − n)` (`MidTable`), which the function only
reads: it may change the rest of `work`, and of the lanes only the outputs,
each the family's `th` of its message with that key. The message lengths
are those the family takes (`LenOk`). Its calls take at most `stack` bytes
below the stack pointer. The pointers, `stride` and `len` are public; the
messages are not.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86_64

open VG VG.X86_64
open VG.Spec.Sha3 (bytesAt RC shake256)

/-- The size of `work`. -/
def workLen : Nat := 2400

/-- The table of the round constants in `work`: round constant `r` in each of
the four quadwords at `work + 1600 + 32 r`. -/
def RcTable (m : Mem) (work : Addr) : Prop :=
  ∀ r < 24, ∀ k < 4, m.readW (work + BitVec.ofNat 64 (1600 + 32 * r + 8 * k)) 64 = RC r

theorem rcTable_congr {m m' : Mem} {w : Addr} (h : RcTable m w)
    (hk : ∀ q, 1600 ≤ q → q < 2368 → m' (w + BitVec.ofNat 64 q) = m (w + BitVec.ofNat 64 q)) : RcTable m' w :=
  fun r hr k hk' => by
    rw [← h r hr k hk']
    refine Mem.readW_congr fun i hi => ?_
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hk _ (by omega_using []) (by omega_using [hr, hk', hi])

/-- The hash value of SHA-256 after the block `pk ‖ toByte(0, 64 − |pk|)`,
at `work + 1600`. -/
def MidTable (pk : List Byte) (m : Mem) (work : Addr) : Prop :=
  Proof.Sha256.md.stateAt m (work + BitVec.ofNat 64 1600) =
    Proof.Sha256.md.compressList Spec.Sha256.H0 (pk ++ Spec.SlhDsa.toByte 0 (64 - pk.length)) 1

theorem midTable_congr {pk : List Byte} {m m' : Mem} {w : Addr} (h : MidTable pk m w)
    (hk : ∀ q, 1600 ≤ q → q < 2368 → m' (w + BitVec.ofNat 64 q) = m (w + BitVec.ofNat 64 q)) : MidTable pk m' w := by
  rw [MidTable, ← h]
  refine Proof.Sha256.md.stateAt_congr fun i hi => ?_
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact hk _ (by omega_using []) (by omega_using [hi])

/-- The byte of `work` at `x` in a witness memory whose `work` is at `w`: the
`768`-byte table `tab` at `w + 1600`, zeros elsewhere. -/
def tabMem (tab : Nat → Byte) (w x : Addr) : Byte :=
  if 1600 ≤ (x - w).toNat ∧ (x - w).toNat < 2368 then tab ((x - w).toNat - 1600) else 0

theorem tabMem_at (tab : Nat → Byte) (w : Addr) {q : Nat} (hq : q < 2 ^ 64) :
    tabMem tab w (w + BitVec.ofNat 64 q) = if 1600 ≤ q ∧ q < 2368 then tab (q - 1600) else 0 := by
  simp only [tabMem, Mem.sub_ofNat_toNat w hq]

theorem read_tabMem (tab : Nat → Byte) (w : Addr) {o k : Nat} (h₁ : 1600 ≤ o) (h₂ : o + k ≤ 2368)
    {v : BitVec (8 * k)} (hv : ∀ i < k, tab (o - 1600 + i) = v.extractLsb' (8 * i) 8) :
    Mem.read (tabMem tab w) (w + BitVec.ofNat 64 o) k = v :=
  Mem.read_eq_of_bytes fun i hi => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, tabMem_at tab w (by omega_using [h₂, hi]),
      ite_eq_left (by omega_using [h₁, h₂, hi]), show o + i - 1600 = o - 1600 + i by omega_using [h₁]]
    exact hv i hi

/-- The hash value after the block of the key of `n` zero bytes. -/
def midHV (n : Nat) : Spec.Sha256.HashValue :=
  Proof.Sha256.md.compressList Spec.Sha256.H0
    (List.replicate n 0 ++ Spec.SlhDsa.toByte 0 (64 - (List.replicate n (0 : Byte)).length)) 1

/-- `midHV n` as its 32 bytes in memory (little-endian words), then zeros. -/
def midBytes (n i : Nat) : Byte :=
  if i < 32 then ((midHV n).toList.getD (i / 4) 0).extractLsb' (8 * (i % 4)) 8 else 0

theorem midTable_sat (n : Nat) (w : Addr) : MidTable (List.replicate n 0) (tabMem (midBytes n) w) w := by
  show Spec.Sha256.stateAt _ _ = midHV n
  apply Vector.ext
  intro j hj
  simp only [Spec.Sha256.stateAt, Vector.getElem_ofFn, Mem.readW, Nat.reduceDiv]
  rw [BitVec.add_assoc, ← BitVec.ofNat_add,
    read_tabMem (midBytes n) w (o := 1600 + 4 * j) (k := 4) (by omega_using []) (by omega_using [hj])
      (v := (midHV n)[j]) fun i hi => by
        simp only [midBytes]
        rw [ite_eq_left (by omega_using [hj, hi]), show (1600 + 4 * j - 1600 + i) / 4 = j by omega_using [hi],
          show (1600 + 4 * j - 1600 + i) % 4 = i by omega_using [hi]]
        simp [List.getD_eq_getElem?_getD, hj]]
  exact BitVec.setWidth_eq _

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
  /-- A table for the key of `n` zero bytes, for witnesses: `tabMem (sat n) w`
  holds it with `work` at `w`. -/
  sat : Nat → Nat → Byte
  sat_tab : ∀ n w, Tab (List.replicate n 0) (tabMem (sat n) w) w

/-- The table of the round constants: byte `i` of its 768. -/
def rcBytes (i : Nat) : Byte := (Spec.Sha3.RC (i / 32)).extractLsb' (8 * (i % 8)) 8

theorem rcTable_sat (w : Addr) : RcTable (tabMem rcBytes w) w := by
  intro r hr k hk
  simp only [Mem.readW, Nat.reduceDiv]
  rw [read_tabMem rcBytes w (o := 1600 + 32 * r + 8 * k) (k := 8) (by omega_using []) (by omega_using [hr, hk])
    (v := Spec.Sha3.RC r) fun i hi => by
      simp only [rcBytes]
      rw [show (1600 + 32 * r + 8 * k - 1600 + i) / 32 = r by omega_using [hk, hi],
        show (1600 + 32 * r + 8 * k - 1600 + i) % 8 = i by omega_using [hi]]]
  exact BitVec.setWidth_eq _

/-- SHAKE's: the round constants, `SHAKE256` of every message. -/
def shakeFam : Thash4Fam where
  Tab _ m w := RcTable m w
  tab_congr h hk := rcTable_congr h hk
  th := shakeTh
  LenOk _ _ := True
  sat _ := rcBytes
  sat_tab _ w := rcTable_sat w

/-- SHA2's (security category 1): the hash value after `PK.seed`'s block,
and messages that hold an address and at most 560 bytes after it, which
`thash4` pads to at most 10 blocks after `PK.seed`'s. -/
def sha2Fam : Thash4Fam where
  Tab := MidTable
  tab_congr h hk := midTable_congr h hk
  th := sha2Th
  LenOk n len := n + 40 ≤ len ∧ len ≤ n + 592
  sat n := midBytes n
  sat_tab n w := midTable_sat n w

/-- The family of the parameter sets of a family of hash functions. -/
def Thash4Fam.of : Spec.SlhDsa.Family → Thash4Fam
  | .shake => shakeFam
  | .sha2 => sha2Fam

/-- `F.Tab` through a frame of regions apart from the table's bytes. -/
theorem Thash4Fam.tab_frame (F : Thash4Fam) {pk : List Byte} {rs : List Region} {m m' : Mem} {w : Addr}
    (h : F.Tab pk m w) (hf : Frame rs m m')
    (hd : ∀ q, 1600 ≤ q → q < 2368 → ∀ r ∈ rs, Region.Disjoint ⟨w + BitVec.ofNat 64 q, 1⟩ r) : F.Tab pk m' w :=
  F.tab_congr h fun q h₁ h₂ => by
    have e := hf.bytes (R := ⟨w + BitVec.ofNat 64 q, 1⟩) (hd q h₁ h₂) (show 1 ≤ 2 ^ 64 by decide) (show 0 < 1 by decide)
    simpa using e

/-- `F.Tab` through a change that keeps the table's 96 words. -/
theorem Thash4Fam.tab_words (F : Thash4Fam) {pk : List Byte} {m m' : Mem} {w : Addr} (h : F.Tab pk m w)
    (hk : ∀ r < 24, ∀ k < 4, m'.readW (w + BitVec.ofNat 64 (1600 + 32 * r + 8 * k)) 64 =
      m.readW (w + BitVec.ofNat 64 (1600 + 32 * r + 8 * k)) 64) : F.Tab pk m' w :=
  F.tab_congr h fun q h₁ h₂ => by
    have e := congrArg (fun v : BitVec 64 => v.extractLsb' (8 * ((q - 1600) % 8)) 8)
      (hk ((q - 1600) / 32) (by omega_using [h₂]) ((q - 1600) % 32 / 8) (by omega_using []))
    simp only [Mem.readW, Nat.reduceDiv, BitVec.setWidth_eq] at e
    rw [Mem.extractLsb'_read _ _ (by omega_using []), Mem.extractLsb'_read _ _ (by omega_using []),
      BitVec.add_assoc, ← BitVec.ofNat_add] at e
    rwa [show 1600 + 32 * ((q - 1600) / 32) + 8 * ((q - 1600) % 32 / 8) + (q - 1600) % 8 = q by omega_using [h₁]] at e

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

/-- The return address's region. -/
abbrev retR (s : State) : Region := ⟨s.gpr .rsp, 8⟩

/-- The arguments of `thash4`, for outputs of `n` bytes, at the entry state
`s`, with `stack` bytes below the stack pointer for its calls. -/
structure Thash4Pre (F : Thash4Fam) (n stack : Nat) (s : State) : Prop where
  rd : s.rd = []
  wr : s.wr = [⟨s.gpr .rdi, 4 * (s.gpr .rsi).toNat⟩, ⟨s.gpr .r8, workLen⟩]
  lanes_work : Region.Disjoint ⟨s.gpr .rdi, 4 * (s.gpr .rsi).toNat⟩ ⟨s.gpr .r8, workLen⟩
  ret_lanes : (retR s).Disjoint ⟨s.gpr .rdi, 4 * (s.gpr .rsi).toNat⟩
  ret_work : (retR s).Disjoint ⟨s.gpr .r8, workLen⟩
  stk_lanes : (below (s.gpr .rsp) stack).Disjoint ⟨s.gpr .rdi, 4 * (s.gpr .rsi).toNat⟩
  stk_work : (below (s.gpr .rsp) stack).Disjoint ⟨s.gpr .r8, workLen⟩
  lanes_fit : (s.gpr .rdi).toNat + 4 * (s.gpr .rsi).toNat ≤ 2 ^ 64
  work_fit : (s.gpr .r8).toNat + workLen ≤ 2 ^ 64
  len_pos : 0 < (s.gpr .rdx).toNat
  len_mod : (s.gpr .rdx).toNat % 8 = 0
  len_le : (s.gpr .rdx).toNat ≤ (s.gpr .rsi).toNat
  out_eq : s.gpr .rcx = s.gpr .rdi + BitVec.ofNat 64 (n + 32)
  out_fit : n + 32 + n ≤ (s.gpr .rsi).toNat
  rc : ∃ pk, F.Tab pk s.mem (s.gpr .r8)
  len_ok : F.LenOk n (s.gpr .rdx).toNat

/-- Message `k` at the entry state `s`. -/
def msg (s : State) (k : Nat) : List Byte :=
  bytesAt s.mem (s.gpr .rdi + BitVec.ofNat 64 (k * (s.gpr .rsi).toNat)) (s.gpr .rdx).toNat

/-- Where output `k` goes, at the entry state `s`. -/
def outAt (s : State) (k : Nat) : Addr := s.gpr .rcx + BitVec.ofNat 64 (k * (s.gpr .rsi).toNat)

/-- The regions `thash4` may change: the outputs, `work` but its table of
round constants, and the `stack` bytes below the stack pointer its calls
use. -/
def thash4Changes (n stack : Nat) (s : State) : List Region :=
  (List.range 4).map (fun k => ⟨outAt s k, n⟩) ++
    [⟨s.gpr .r8, 1600⟩, ⟨s.gpr .r8 + BitVec.ofNat 64 2368, workLen - 2368⟩, below (s.gpr .rsp) stack]

/-- The contract of `thash4` of the family `F` for outputs of `n` bytes,
whose calls take at most `stack` bytes below the stack pointer. -/
def thash4Contract (F : Thash4Fam) (n stack : Nat) : Contract isa where
  pre := Thash4Pre F n stack
  post s s' :=
    (∀ pk, F.Tab pk s.mem (s.gpr .r8) → ∀ k < 4, bytesAt s'.mem (outAt s k) n = F.th pk (msg s k) n) ∧
      Frame (thash4Changes n stack s) s.mem s'.mem
  pub s₁ s₂ := s₁.gpr .rdi = s₂.gpr .rdi ∧ s₁.gpr .rsi = s₂.gpr .rsi ∧ s₁.gpr .rdx = s₂.gpr .rdx ∧
    s₁.gpr .rcx = s₂.gpr .rcx ∧ s₁.gpr .r8 = s₂.gpr .r8 ∧ s₁.gpr .rsp = s₂.gpr .rsp

end VG.Proof.SlhDsa.X86_64
