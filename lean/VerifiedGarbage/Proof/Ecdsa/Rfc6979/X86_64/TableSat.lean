module

public import VerifiedGarbage.Proof.HashTable.Basic
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Sig
meta import VerifiedGarbage.Proof.HashTable.Basic
meta import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.Framework.Sig
public import VerifiedGarbage.Proof.Ecdsa.Rfc6979.X86_64.Table
meta import VerifiedGarbage.Proof.Ecdsa.Rfc6979.X86_64.Table

/-! ### `Ecdsa.Rfc6979.X86_64.TableSpec`, which only this module used -/

section

/-!
# Deterministic ECDSA on x86-64: the contract with the hash function as a table

What `TableInstance.signContract`, with the tables of `vs` for `hmac` and the
curve's tables of constants, says in the terms of `tabK`: the table `hmac`
points to is one of `vs`', with the contract the proof of the body is written
against (`PreFacts`); and two runs whose public data agree take the same table
(`PubFacts`). `Shared.lean` proves both of the contract of a shared driver's
wrapper, and that it implies `tabK`.
-/

@[expose] public section

namespace VG.Proof.Ecdsa.Rfc6979.X86_64

open VG VG.X86_64 VG.Impl.Ecdsa.Rfc6979.X86_64
open VG.Proof.Pbkdf2.Md.X86_64 (MdHash)
open VG.Proof.HmacTable.X86_64 (tables fnsOf names Coh tableOf mem_names tabOK_of held_tableOf hashAt_tableOf)

variable {R : RfcCurve} {T : Spec.Ecdsa.Rfc6979.TableInstance} {vs : List MdHash}

theorem tableRegion_eq (p : Addr) : Sig.tableRegion 64 p 6 = ⟨p, 48⟩ := rfl

theorem names_eq (vs : List MdHash) : (List.map (fun x => x.fns) (tables vs)).flatten = names vs := rfl

/-- The table `hmac` points to holds `w`'s. -/
abbrev HeldW (w : MdHash) (s : State) : Prop := Abi.tableHeld 64 s.mem (s.gpr .r9) (FnTable.words isa s (tableOf w))

/-- What the precondition says: the table is of one of `vs`, and with any
of them it holds, the contract on entry. -/
def PreFacts (R : RfcCurve) (T : Spec.Ecdsa.Rfc6979.TableInstance) (vs : List MdHash) (s : State) : Prop :=
  (∃ w ∈ vs, HeldW w s) ∧ ∀ w ∈ vs, HeldW w s → PreW R T vs w s

/-- What the public data say. -/
def PubFacts (R : RfcCurve) (T : Spec.Ecdsa.Rfc6979.TableInstance) (vs : List MdHash) (s₁ s₂ : State) : Prop :=
  (∀ w ∈ vs, HeldW w s₁ ↔ HeldW w s₂) ∧ (∀ r ∈ [Reg.rsp, .rdi, .rsi, .rdx, .r8, .r9], s₁.gpr r = s₂.gpr r) ∧
    T.tried 64 s₁.mem (s₁.gpr .rsi) (s₁.gpr .rdx) (s₁.gpr .r9) =
      T.tried 64 s₂.mem (s₂.gpr .rsi) (s₂.gpr .rdx) (s₂.gpr .r9) ∧
    (∀ c ∈ R.E.combConsts, s₁.syms c.1 = s₂.syms c.1) ∧ ∀ n ∈ names vs, s₁.syms n = s₂.syms n

theorem PreFacts.pre (hO : OK vs) {s : State} (h : PreFacts R T vs s) : (tabK R T vs).pre s :=
  let ⟨⟨w, hv, hh⟩, f⟩ := h; ⟨w, hv, hO.2.2.2 w hv, f w hv hh⟩

end VG.Proof.Ecdsa.Rfc6979.X86_64

end

end

/-!
# Deterministic ECDSA on x86-64: the contract with the table is satisfiable

A state meeting `TableInstance.signContract` with the tables of `vs`
(`satT`): the buffers at fixed addresses, the table of a variant `w` of
`vs` at `0x300000`, the functions of `vs` at distinct addresses
(`HashTable.symsOf`), and the curve's table of constants, if any, at
`0x100000`, where the memory `m₀` holds it, and a second at `0x200000`
(`satT2`). `Shared.lean` proves that they meet the contract of a shared
driver's wrapper (`sat_nilW`, `sat_oneW` and `sat_twoW`).
-/

@[expose] public section

namespace VG.Proof.Ecdsa.Rfc6979.X86_64

open VG VG.X86_64
open VG.Proof.Pbkdf2.Md.X86_64 (MdHash)
open VG.Proof.HmacTable.X86_64 (tables names tableOf held_tableOf hashAt_tableOf mem_names)
open VG.Proof.HashTable (symsOf symsOf_distinct readW_sep64)
open VG.Proof.HmacTable.X86_64 (put6 put6_held put6_below symT symT_distinct)

/-- A state meeting the contract, for scalars of `Q` bytes, with the table
of `w` and the memory `m₀` (the curve's tables of constants `Tr`), and `S`
words of working space. -/
def satT (vs : List MdHash) (w : MdHash) (m₀ : Mem) (Q : Nat) (Tr : List Region) (S : Nat) : State where
  gpr r := match r with
    | .rdi => 0x1000 | .rsi => 0x2000 | .rdx => 0x3000 | .rcx => BitVec.ofNat 64 w.H.D | .r8 => 0x8000
    | .r9 => 0x300000 | .rsp => 0x20000 | _ => 0
  cf := none
  zf := none
  sf := none
  of := none
  mem := put6 m₀ 0x300000 (symT vs w.H.hmacInitAnyN) (symT vs w.H.updN) (symT vs w.H.hmacFinN)
    (BitVec.ofNat 64 (Spec.HashTable.index w.mgf.G)) (BitVec.ofNat 64 w.mgf.G.len)
    (BitVec.ofNat 64 (Spec.HmacTable.blockSize w.mgf.G))
  rd := [⟨0x2000, Q⟩, ⟨0x3000, w.H.D⟩, ⟨0x300000, 48⟩] ++ Tr
  wr := [⟨0x1000, 2 * Q⟩, ⟨0x8000, S * 8⟩]
  syms := symT vs

theorem satT_held (vs : List MdHash) (w : MdHash) (m₀ : Mem) (Q : Nat) (Tr : List Region) (S : Nat) :
    Abi.tableHeld 64 (satT vs w m₀ Q Tr S).mem 0x300000 (FnTable.words isa (satT vs w m₀ Q Tr S) (tableOf w)) :=
  put6_held (ws := [symT vs w.H.hmacInitAnyN, symT vs w.H.updN, symT vs w.H.hmacFinN,
    BitVec.ofNat 64 (Spec.HashTable.index w.mgf.G), BitVec.ofNat 64 w.mgf.G.len,
    BitVec.ofNat 64 (Spec.HmacTable.blockSize w.mgf.G)]) rfl

theorem constRegions_symT (vs : List MdHash) (n : String) (W : List (BitVec 64)) (hna : n ∉ names vs) :
    Abi.constRegions (fun name => symT vs name) [(n, W)] = [⟨0x100000, 8 * W.length⟩] := by
  simp only [Abi.constRegions, List.map_cons, List.map_nil, symT, hna, ite_false]

/-- `symT`, but `n₂` at `0x200000`: the addresses of a second table of constants. -/
def symT2 (vs : List MdHash) (n₂ : String) (n : String) : Addr := if n = n₂ then 0x200000 else symT vs n

/-- `satT` with the symbols of `symT2`. -/
def satT2 (vs : List MdHash) (w : MdHash) (m₀ : Mem) (Q : Nat) (Tr : List Region) (n₂ : String) (S : Nat) : State where
  gpr r := match r with
    | .rdi => 0x1000 | .rsi => 0x2000 | .rdx => 0x3000 | .rcx => BitVec.ofNat 64 w.H.D | .r8 => 0x8000
    | .r9 => 0x300000 | .rsp => 0x20000 | _ => 0
  cf := none
  zf := none
  sf := none
  of := none
  mem := put6 m₀ 0x300000 (symT2 vs n₂ w.H.hmacInitAnyN) (symT2 vs n₂ w.H.updN) (symT2 vs n₂ w.H.hmacFinN)
    (BitVec.ofNat 64 (Spec.HashTable.index w.mgf.G)) (BitVec.ofNat 64 w.mgf.G.len)
    (BitVec.ofNat 64 (Spec.HmacTable.blockSize w.mgf.G))
  rd := [⟨0x2000, Q⟩, ⟨0x3000, w.H.D⟩, ⟨0x300000, 48⟩] ++ Tr
  wr := [⟨0x1000, 2 * Q⟩, ⟨0x8000, S * 8⟩]
  syms := symT2 vs n₂

theorem satT2_held (vs : List MdHash) (w : MdHash) (m₀ : Mem) (Q : Nat) (Tr : List Region) (n₂ : String) (S : Nat) :
    Abi.tableHeld 64 (satT2 vs w m₀ Q Tr n₂ S).mem 0x300000 (FnTable.words isa (satT2 vs w m₀ Q Tr n₂ S) (tableOf w)) :=
  put6_held (ws := [symT2 vs n₂ w.H.hmacInitAnyN, symT2 vs n₂ w.H.updN, symT2 vs n₂ w.H.hmacFinN,
    BitVec.ofNat 64 (Spec.HashTable.index w.mgf.G), BitVec.ofNat 64 w.mgf.G.len,
    BitVec.ofNat 64 (Spec.HmacTable.blockSize w.mgf.G)]) rfl

theorem symT2_distinct {vs : List MdHash} {n₂ : String} (hl : (names vs).length < 2 ^ 32) (hna : n₂ ∉ names vs) :
    (names vs).Pairwise fun f g => f ≠ g → symT2 vs n₂ f ≠ symT2 vs n₂ g :=
  (symT_distinct hl).imp_of_mem fun {f g} hf hg h hne => by
    have e1 : f ≠ n₂ := fun e => hna (e ▸ hf)
    have e2 : g ≠ n₂ := fun e => hna (e ▸ hg)
    simp only [symT2, e1, e2, ite_false]; exact h hne

theorem constRegions_symT2 (vs : List MdHash) (n n₂ : String) (W W₂ : List (BitVec 64)) (hna : n ∉ names vs)
    (hn : n ≠ n₂) :
    Abi.constRegions (fun name => symT2 vs n₂ name) [(n, W), (n₂, W₂)] =
      [⟨0x100000, 8 * W.length⟩, ⟨0x200000, 8 * W₂.length⟩] := by
  simp only [Abi.constRegions, List.map_cons, List.map_nil, symT2, symT, hna, hn, ite_false, ite_true]

end VG.Proof.Ecdsa.Rfc6979.X86_64
