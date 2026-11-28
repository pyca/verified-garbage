module

public import VerifiedGarbage.Impl.Ffdh.Arm.ParameterCandidate
public import VerifiedGarbage.Proof.Framework.Arm.StackScratchConsts
public import VerifiedGarbage.Proof.Bignum.Arm.RoundState
import VerifiedGarbage.Proof.Framework.ReadHalves
import VerifiedGarbage.Proof.Framework.Arm.Exec
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.RsaKeyGen.Table

/-! The read-only table contains one 32-bit prime per slot. -/

@[expose] public section
namespace VG.Proof.Ffdh.Arm.ParameterCandidate

open VG VG.Arm VG.Proof.Mont
open VG.Impl.Ffdh.Arm.ParameterCandidate (trialWords trialSym trialConsts)
open VG.Impl.RsaKeyGen (tabEntry)

theorem trialWords_length : trialWords.length = 512 := by
  simp only [trialWords, List.length_map, List.length_range]

theorem tableEntry_small {i : Nat} (bound : i < 1024) : tabEntry i < 2 ^ 16 := by
  have := (VG.Proof.RsaKeyGen.tabEntry_facts bound).2.2
  omega_using [this]

def TrialWordsHeld (base : BitVec 32) (m : Mem) : Prop :=
  ∀ j < trialWords.length,
    m.readW (State.addr base + BitVec.ofNat 64 (8 * j)) 64 = trialWords.getD j 0

theorem trialWords_of_consts {s : State} {stack : Nat} (h : ConstsOk trialConsts stack s) :
    TrialWordsHeld (s.syms trialSym) s.mem := by
  have held := h.2.1
  simp only [trialConsts, Abi.constsHeld, List.forall_mem_singleton] at held
  exact held

def TableData (base : BitVec 32) (m : Mem) : Prop :=
  ∀ i < 1024, w32 m (State.addr base) (4 * i) = tabEntry i

theorem tableData_of_consts {s : State} {stack : Nat} (h : ConstsOk trialConsts stack s) :
    TableData (s.syms trialSym) s.mem := by
  intro i hi
  have hj : i / 2 < 512 := by omega_using [hi]
  have q := trialWords_of_consts h (i / 2) (by rwa [trialWords_length])
  have v : trialWords.getD (i / 2) 0 =
      BitVec.ofNat 32 (tabEntry (2 * (i / 2) + 1)) ++ BitVec.ofNat 32 (tabEntry (2 * (i / 2))) := by
    simp only [trialWords, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj,
      Option.map_some, Option.getD_some]
  rw [v] at q
  change (s.mem.readW (State.addr (s.syms trialSym) + BitVec.ofNat 64 (4 * i)) 32).toNat = tabEntry i
  rcases (by omega_using [] : i % 2 = 0 ∨ i % 2 = 1) with h0 | h1
  · have he : 2 * (i / 2) = i := by omega_using [h0]
    rw [show 4 * i = 8 * (i / 2) by omega_using [he], Mem.readW_lo32 q, BitVec.setWidth_append_eq_right, he,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := tableEntry_small hi; omega_using [this])]
  · have he : 2 * (i / 2) + 1 = i := by omega_using [h1]
    rw [show 4 * i = 8 * (i / 2) + 4 by omega_using [he], ← BitVec.ofNat_add_ofNat, ← BitVec.add_assoc, Mem.readW_hi32 q,
      BitVec.extractLsb'_append_eq_left, he, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have := tableEntry_small hi; omega_using [this])]

def trialRegion (base : BitVec 32) : Region := ⟨State.addr base, 4096⟩

theorem trialRegions (s : State) : constRegs trialConsts s = [trialRegion (s.syms trialSym)] := by
  simp only [trialConsts, Abi.constRegions_cons, trialWords_length]
  rfl

theorem TrialWordsHeld.after_frame {base : BitVec 32} {m m' : Mem} {regions : List Region}
    (h : TrialWordsHeld base m) (frame : Frame regions m m')
    (sep : ∀ r ∈ regions, (trialRegion base).Disjoint r) : TrialWordsHeld base m' := by
  intro j hj
  have bound := hj
  rw [trialWords_length] at bound
  rw [frame.readW (r := trialRegion base) (Offset.contains_base _
    (by omega_using [bound]) (by omega_using [bound])) sep (by decide)]
  exact h j hj

structure TrialReady (base : BitVec 32) (s : State) : Prop where
  fit : base.toNat + 4096 ≤ 2 ^ 32
  read : trialRegion base ∈ s.rd
  table : TableData base s.mem

theorem TrialReady.after_frame {base : BitVec 32} {s t : State} {regions : List Region}
    (h : TrialReady base s) (frame : Frame regions s.mem t.mem) (rd : t.rd = s.rd)
    (sep : ∀ r ∈ regions, (trialRegion base).Disjoint r) : TrialReady base t := by
  refine ⟨h.fit, rd ▸ h.read, ?_⟩
  intro i hi
  unfold w32
  rw [frame.readW (r := trialRegion base) (Offset.contains_base _ (by omega_using [hi])
    (by omega_using [hi])) sep (by decide)]
  exact h.table i hi

end VG.Proof.Ffdh.Arm.ParameterCandidate
