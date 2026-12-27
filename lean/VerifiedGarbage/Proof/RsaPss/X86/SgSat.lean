module

public import VerifiedGarbage.Proof.RsaPss.X86.SgVerified
import VerifiedGarbage.Proof.Framework.Contract

/-!
# RSASSA-PSS signing on x86: the contract is satisfiable

A state that meets `signMdTableContract` (`sign_sat`), with the hash
function's table that of any variant `w` of `vs` and MGF1's that of any
variant `wg` of `gs`: a modulus of 64 bytes, `e`, `p`, `q`, `dP`, `dQ` and
`qInv` of one byte, an empty salt, the working space it needs, the
arguments above `esp = 0x20000`, and the tables at `0x300000` and
`0x300100` (`withTabs`), written a word at a time (`putWs`).
-/

@[expose] public section

namespace VG.Proof.RsaPss.X86.Sg

open VG
open VG.X86 hiding frameBytes
open VG.Impl.RsaPss.X86 (frameBytes)
open VG.Proof.MdHashTable.X86 (MVar)
open VG.Proof.HashTable.X86 (TVar)
open VG.Proof.HashTable (symsOf32 symsOf32_distinct2 readW_sep32)

/-- The 32-bit words `ws` written from `p` on. -/
def putWs (m : Mem) (p : Addr) : List (BitVec 32) → Mem
  | [] => m
  | w :: ws => putWs (m.writeW p w) (p + 4) ws

theorem putWs_below {a : Addr} : ∀ {ws : List (BitVec 32)} {m : Mem} {p : Addr},
    a.toNat + 4 ≤ p.toNat → p.toNat + 4 * ws.length < 2 ^ 64 → (putWs m p ws).readW a 32 = m.readW a 32
  | [], _, _, _, _ => rfl
  | w :: ws, m, p, ha, hp => by
    obtain e : (p + 4).toNat = p.toNat + 4 := by
      rw [BitVec.toNat_add]; simp only [List.length_cons] at hp; simp; omega_using [hp]
    simp only [putWs]
    rw [putWs_below (by rw [e]; omega_using [ha]) (by rw [e]; simp only [List.length_cons] at hp; omega_using [hp]),
      readW_sep32 (.inl ha) (by simp only [List.length_cons] at hp; omega_using [ha]) (by simp only [List.length_cons] at hp; omega_using [hp])]

theorem putWs_at : ∀ {ws : List (BitVec 32)} {m : Mem} {p : Addr} {i : Nat}, i < ws.length →
    p.toNat + 4 * ws.length < 2 ^ 64 → (putWs m p ws).readW (p + BitVec.ofNat 64 (4 * i)) 32 = ws.getD i 0
  | [], _, _, _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | w :: ws, m, p, i, hi, hp => by
    obtain e : (p + 4).toNat = p.toNat + 4 := by
      rw [BitVec.toNat_add]; simp only [List.length_cons] at hp; simp; omega_using [hp]
    simp only [putWs, List.length_cons] at hi hp ⊢
    rcases i with _ | k
    · rw [show p + BitVec.ofNat 64 (4 * 0) = p by simp, putWs_below (by rw [e]) (by rw [e]; omega_using [hp]),
        Mem.readW_writeW_self32]; rfl
    · rw [show p + BitVec.ofNat 64 (4 * (k + 1)) = p + 4 + BitVec.ofNat 64 (4 * k) by
          rw [BitVec.add_assoc, show (4 : Addr) = BitVec.ofNat 64 4 from rfl, BitVec.ofNat_add_ofNat]; congr 2; omega_using [],
        putWs_at (by omega_using [hi]) (by rw [e]; omega_using [hp])]
      rfl

/-- The table of the words `ws`, written at `p`. -/
theorem putWs_held {m : Mem} {p : Addr} {ws : List (BitVec 64)} (hp : p.toNat + 4 * ws.length < 2 ^ 64) :
    Abi.tableHeld 32 (putWs m p (ws.map (·.setWidth 32))) p ws := by
  intro i hi
  rw [show (32 / 8 * i) = 4 * i from rfl, putWs_at (by simpa using hi) (by simpa using hp)]
  simp [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases ws[i]? <;> rfl

/-- The state, but for the tables, for a digest of `D` bytes. -/
def satState (D : Nat) : State where
  gpr r := if r = .esp then 0x20000 else 0
  cf := none
  zf := none
  sf := none
  of := none
  mem a := if a = 131144 then BitVec.ofNat 8 D else if a = 131077 then 0x10 else if a = 131080 then 0x40 else if a = 131085 then 0x20 else if a = 131088 then 0x40 else if a = 131093 then 0x21 else if a = 131096 then 0x1 else if a = 131101 then 0x31 else if a = 131104 then 0x1 else if a = 131109 then 0x32 else if a = 131112 then 0x1 else if a = 131117 then 0x33 else if a = 131120 then 0x1 else if a = 131125 then 0x34 else if a = 131128 then 0x1 else if a = 131133 then 0x35 else if a = 131136 then 0x1 else if a = 131141 then 0x30 else if a = 131149 then 0x36 else if a = 131158 then 0x1 else if a = 131160 then 0x20 else if a = 131161 then 0x8 else if a = 131166 then 0x30 else if a = 131169 then 0x1 else if a = 131170 then 0x30 else 0
  rd := [⟨0x2000, 64⟩, ⟨0x2100, 1⟩, ⟨0x3100, 1⟩, ⟨0x3200, 1⟩, ⟨0x3300, 1⟩, ⟨0x3400, 1⟩, ⟨0x3500, 1⟩,
    ⟨0x3000, D⟩, ⟨0x3600, 0⟩, ⟨0x300000, 44⟩, ⟨0x300100, 44⟩]
  wr := [⟨0x1000, 64⟩, ⟨0x10000, 2080 * 8⟩, ⟨0x20004, 96⟩]

/-- `s` with the table of `w` at `0x300000`, that of `wg` at `0x300100`,
and the functions of `vs` and `gs` at distinct addresses. -/
def withTabs (s : State) (vs : List MVar) (gs : List TVar) (w : MVar) (wg : TVar) : State :=
  let s' : State := { s with syms := symsOf32 (Proof.MdHashTable.X86.names vs ++ Proof.HashTable.X86.names gs) }
  { s' with
    mem := putWs (putWs s.mem 0x300000 ((FnTable.words isa s' (Proof.MdHashTable.X86.tableOf w)).map
      (·.setWidth 32))) 0x300100 ((FnTable.words isa s' (Proof.HashTable.X86.tableOf wg)).map (·.setWidth 32)) }

theorem withTabs_mem (s : State) (vs : List MVar) (gs : List TVar) (w : MVar) (wg : TVar) {a : Addr}
    (ha : a.toNat + 4 ≤ 0x300000) : (withTabs s vs gs w wg).mem.readW a 32 = s.mem.readW a 32 := by
  simp only [withTabs]
  rw [putWs_below (by simp; omega_using [ha]) (by simp [FnTable.words, Proof.HashTable.X86.tableOf, Proof.MdHashTable.X86.tableOf, Spec.MdHashTable.dataOf,
      Spec.HashTable.dataOf]),
    putWs_below (by simp; omega_using [ha]) (by simp [FnTable.words, Proof.MdHashTable.X86.tableOf, Spec.MdHashTable.dataOf,
      Spec.HashTable.dataOf])]

theorem withTabs_arg (s : State) (vs : List MVar) (gs : List TVar) (w : MVar) (wg : TVar) {j : Nat}
    (hj : (VG.X86.argAddr s j).toNat + 4 ≤ 0x300000) : VG.X86.arg (withTabs s vs gs w wg) j = VG.X86.arg s j :=
  withTabs_mem s vs gs w wg hj

theorem withTabs_heldH (s : State) (vs : List MVar) (gs : List TVar) (w : MVar) (wg : TVar) :
    Abi.tableHeld 32 (withTabs s vs gs w wg).mem ((0x300000 : BitVec 32).setWidth 64)
      (FnTable.words isa (withTabs s vs gs w wg) (Proof.MdHashTable.X86.tableOf w)) := by
  rw [show ((0x300000 : BitVec 32).setWidth 64) = 0x300000 by decide]
  intro i hi
  obtain hl : (FnTable.words isa (withTabs s vs gs w wg) (Proof.MdHashTable.X86.tableOf w)).length = 11 := by
    simp [FnTable.words, Proof.MdHashTable.X86.tableOf, Spec.MdHashTable.dataOf, Spec.HashTable.dataOf]
  rw [hl] at hi
  simp only [withTabs]
  rw [putWs_below (by rw [show (32 / 8 * i) = 4 * i from rfl]; simp; omega_using [hi])
    (by simp [FnTable.words, Proof.HashTable.X86.tableOf, Proof.MdHashTable.X86.tableOf, Spec.MdHashTable.dataOf,
      Spec.HashTable.dataOf])]
  exact putWs_held (by simp [FnTable.words, Proof.MdHashTable.X86.tableOf, Spec.MdHashTable.dataOf,
    Spec.HashTable.dataOf]) i (lt_of_lt_of_eq hi (by simp [FnTable.words, Proof.MdHashTable.X86.tableOf,
      Spec.MdHashTable.dataOf, Spec.HashTable.dataOf]))

theorem withTabs_held (s : State) (vs : List MVar) (gs : List TVar) (w : MVar) (wg : TVar) :
    Abi.tableHeld 32 (withTabs s vs gs w wg).mem ((0x300100 : BitVec 32).setWidth 64)
      (FnTable.words isa (withTabs s vs gs w wg) (Proof.HashTable.X86.tableOf wg)) := by
  rw [show ((0x300100 : BitVec 32).setWidth 64) = 0x300100 by decide]
  exact putWs_held (by simp [FnTable.words, Proof.HashTable.X86.tableOf, Proof.MdHashTable.X86.tableOf, Spec.MdHashTable.dataOf,
      Spec.HashTable.dataOf])

/-- The digest lengths of the hash functions with the sizes of an index. -/
theorem D_mem {w : MVar} (_hs : Proof.MdHashTable.X86.Shape w) : w.h.D ∈ [16, 20, 28, 32, 48, 64] := by
  rw [show w.h.D = w.h.H.D from rfl, ← w.h.glen]
  have hG : w.h.G ∈ Spec.Mgf1.hashes := List.mem_of_getElem? w.idx
  have hall : ∀ G ∈ Spec.Mgf1.hashes, G.len ∈ [16, 20, 28, 32, 48, 64] := by decide
  exact hall _ hG

end VG.Proof.RsaPss.X86.Sg
