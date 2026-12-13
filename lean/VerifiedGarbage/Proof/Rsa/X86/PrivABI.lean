module

public import VerifiedGarbage.Proof.Dsa.X86.VerifyingABI
public import VerifiedGarbage.Proof.Rsa.Contract
public import VerifiedGarbage.Proof.Rsa.X86.PrivFnInput
public import VerifiedGarbage.Proof.Rsa.X86.PrivImpl
import VerifiedGarbage.Proof.Bignum.X86.ByteOps
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Rsa.BytesFrame
import VerifiedGarbage.Proof.Rsa.X86.PrivRegions
import VerifiedGarbage.TCB.X86.State
import VerifiedGarbage.TCB.X86.Target


/-! # Entering the wrapper preserves all sources and incoming arguments -/

-- Formerly `VerifiedGarbage/Proof/Rsa/X86/PrivEntryInput.lean`, which only this module imported.
section

/-! # Native cdecl inputs before reserving the two wrapper frames -/

@[expose] public section
namespace VG.Proof.Rsa.X86.PrivChecked
open VG VG.X86 VG.Impl.Rsa.X86.PrivChecked VG.Proof.Bignum.X86
open VG.Proof.Dsa.X86 (allocated)

structure PrivEntryInput (g : PrivGeometry) (bs : Fin 8 → List Byte) (s : State) : Prop where
  valid : g.Valid
  stackFit : stackBytes ≤ (s.gpr .esp).toNat
  base : g.stack = s.gpr .esp - 16 - BitVec.ofNat 32 VG.Impl.Rsa.X86.PrivChecked.frameBytes
  source : ∀ i, PublicBytes (g.sources i) (g.sourceLength i) (bs i) s
  outputWrite : InRegions s.wr (byteAddr g.output) g.length
  workspaceWrite : InRegions s.wr (byteAddr g.workspace) (8 * g.scratchLength)
  argumentsRead : InRegions (s.rd ++ s.wr) g.argumentsRegion.base 80
  arguments : ∀ j < 20, s.mem.readW (byteAddr g.stack + BitVec.ofNat 64 (VG.Impl.Rsa.X86.PrivChecked.frameBytes + 20 + 4 * j)) 32 = g.argument j
  returnSeparate : ∀ r ∈ bodyWrites g, (⟨(s.gpr .esp).setWidth 64, 4⟩ : Region).Disjoint r

theorem PrivEntryInput.enteredSp {g : PrivGeometry} {bs : Fin 8 → List Byte} {s : State}
    (h : PrivEntryInput g bs s) : (entered s).gpr .esp = g.stack := by
  rw [entered, VG.Proof.Dsa.X86.allocated_esp, pushed_esp]
  exact h.base.symm

theorem PrivEntryInput.savedAddr {g : PrivGeometry} {bs : Fin 8 → List Byte} {s : State}
    (h : PrivEntryInput g bs s) : ((pushed savedRegisters s).gpr .esp).setWidth 64 = g.savedRegion.base := by
  have eq : (pushed savedRegisters s).gpr .esp = g.stack + BitVec.ofNat 32 VG.Impl.Rsa.X86.PrivChecked.frameBytes := by
    rw [← h.enteredSp]
    exact (BitVec.sub_add_cancel _ _).symm
  rw [eq]
  exact h.valid.offsetAddr (by decide)

theorem PrivEntryInput.enteredFrame {g : PrivGeometry} {bs : Fin 8 → List Byte} {s : State}
    (h : PrivEntryInput g bs s) : Frame [g.savedRegion] s.mem (entered s).mem := by
  have f := pushed_frame (rs := savedRegisters) (s := s) (by decide)
    (by change 16 ≤ _; have := h.stackFit; unfold stackBytes at this; omega_using [this])
  unfold below at f
  rw [← pushed_esp] at f
  change Frame [⟨((pushed savedRegisters s).gpr .esp).setWidth 64, 16⟩] s.mem (entered s).mem at f
  rw [h.savedAddr] at f
  exact f

theorem entered_read {s : State} {p : Addr} {n : Nat} (read : InRegions (s.rd ++ s.wr) p n) :
    InRegions ((entered s).rd ++ (entered s).wr) p n := by
  obtain ⟨r, hr, hc⟩ := read
  refine ⟨r, ?_, hc⟩
  rcases List.mem_append.mp hr with hr | hr
  · exact List.mem_append_left _ hr
  · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))

theorem entered_write {s : State} {p : Addr} {n : Nat} (write : InRegions s.wr p n) :
    InRegions (entered s).wr p n := by
  obtain ⟨r, hr, hc⟩ := write
  exact ⟨r, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr), hc⟩
end VG.Proof.Rsa.X86.PrivChecked
end

end

@[expose] public section
namespace VG.Proof.Rsa.X86.PrivChecked
open VG VG.X86 VG.Proof.Bignum.X86

theorem PrivEntryInput.enteredSource {g : PrivGeometry} {bs : Fin 8 → List Byte} {s : State}
    (h : PrivEntryInput g bs s) (i : Fin 8) :
    PublicBytes (g.sources i) (g.sourceLength i) (bs i) (entered s) := by
  refine ⟨(h.source i).fits, entered_read (h.source i).read, ?_⟩
  have sep : ∀ r ∈ [g.savedRegion], (g.sourceRegion i).Disjoint r := by
    intro r hr
    obtain rfl := List.mem_singleton.mp hr
    exact ((h.valid.stackSources i).sub_left h.valid.savedSub).symm
  exact (Rsa.rsa_bytes_frame h.enteredFrame (by have := (h.source i).fits; omega_using [this]) sep).trans (h.source i).bytes

theorem PrivEntryInput.enteredArguments {g : PrivGeometry} {bs : Fin 8 → List Byte} {s : State}
    (h : PrivEntryInput g bs s) (j : Nat) (hj : j < 20) :
    (entered s).mem.readW (byteAddr g.stack + BitVec.ofNat 64 (VG.Impl.Rsa.X86.PrivChecked.frameBytes + 20 + 4 * j)) 32 = g.argument j := by
  have sep : ∀ r ∈ [g.savedRegion], g.argumentsRegion.Disjoint r := by
    intro r hr
    obtain rfl := List.mem_singleton.mp hr
    exact (h.valid.stackArguments.sub_left h.valid.savedSub).symm
  have eq := h.enteredFrame.readW (r := g.argumentsRegion)
    (Offset.contains_base _ (by omega_using [hj] : 4 * j + 32 / 8 ≤ 80) (by omega_using [hj])) sep (by decide : 32 / 8 < 2 ^ 64)
  have address : g.argumentsRegion.base + BitVec.ofNat 64 (4 * j) =
      byteAddr g.stack + BitVec.ofNat 64 (VG.Impl.Rsa.X86.PrivChecked.frameBytes + 20 + 4 * j) :=
    Offset.add_add _ _ _
  change (entered s).mem.readW (g.argumentsRegion.base + BitVec.ofNat 64 (4 * j)) 32 =
    s.mem.readW (g.argumentsRegion.base + BitVec.ofNat 64 (4 * j)) 32 at eq
  rw [address] at eq
  exact eq.trans (h.arguments j hj)

theorem PrivEntryInput.ready {g : PrivGeometry} {bs : Fin 8 → List Byte} {s : State}
    (h : PrivEntryInput g bs s) : PrivFnInput g bs s := by
  refine ⟨h.stackFit, ⟨h.valid, h.enteredSp, ?_, h.enteredSource,
    entered_write h.outputWrite, entered_write h.workspaceWrite,
    entered_read h.argumentsRead, h.enteredArguments⟩, h.returnSeparate⟩
  refine ⟨by have := h.valid.stackHigh; omega_using [this], ?_⟩
  change (⟨byteAddr g.stack, VG.Impl.Rsa.X86.PrivChecked.frameBytes⟩ : Region) ∈
    ⟨byteAddr ((entered s).gpr .esp), VG.Impl.Rsa.X86.PrivChecked.frameBytes⟩ :: (pushed savedRegisters s).wr
  rw [h.enteredSp]
  exact List.mem_cons_self
end VG.Proof.Rsa.X86.PrivChecked

end

/-! # Resources provided by the shared private RSA contract on i686 -/

@[expose] public section
namespace VG.Proof.Rsa.X86.PrivChecked
open VG VG.X86 VG.Proof.Bignum.X86
open VG.Proof.Dsa.X86 (argumentPointer)

structure PrivABI (s : State) : Prop where
  stackLow : stackBytes ≤ (s.gpr .esp).toNat
  stackBound : (s.gpr .esp).toNat + 84 ≤ 2 ^ 32
  rd : ∀ r, r ∈ ([⟨argumentPointer s 2, (arg s 3).toNat⟩, ⟨argumentPointer s 4, (arg s 5).toNat⟩, ⟨argumentPointer s 6, (arg s 7).toNat⟩, ⟨argumentPointer s 8, (arg s 9).toNat⟩, ⟨argumentPointer s 10, (arg s 11).toNat⟩, ⟨argumentPointer s 12, (arg s 13).toNat⟩, ⟨argumentPointer s 14, (arg s 15).toNat⟩, ⟨argumentPointer s 16, (arg s 17).toNat⟩] : List Region) → r ∈ s.rd
  outW : (⟨argumentPointer s 0, (arg s 1).toNat⟩ : Region) ∈ s.wr
  wsW : (⟨argumentPointer s 18, (arg s 19).toNat * 8⟩ : Region) ∈ s.wr
  argsW : InRegions s.wr (argAddr s 0) 80
  outN : (⟨argumentPointer s 0, (arg s 1).toNat⟩ : Region).Disjoint ⟨argumentPointer s 2, (arg s 3).toNat⟩
  outE : (⟨argumentPointer s 0, (arg s 1).toNat⟩ : Region).Disjoint ⟨argumentPointer s 4, (arg s 5).toNat⟩
  outI : (⟨argumentPointer s 0, (arg s 1).toNat⟩ : Region).Disjoint ⟨argumentPointer s 6, (arg s 7).toNat⟩
  outP : (⟨argumentPointer s 0, (arg s 1).toNat⟩ : Region).Disjoint ⟨argumentPointer s 8, (arg s 9).toNat⟩
  outQ : (⟨argumentPointer s 0, (arg s 1).toNat⟩ : Region).Disjoint ⟨argumentPointer s 10, (arg s 11).toNat⟩
  outDP : (⟨argumentPointer s 0, (arg s 1).toNat⟩ : Region).Disjoint ⟨argumentPointer s 12, (arg s 13).toNat⟩
  outDQ : (⟨argumentPointer s 0, (arg s 1).toNat⟩ : Region).Disjoint ⟨argumentPointer s 14, (arg s 15).toNat⟩
  outQI : (⟨argumentPointer s 0, (arg s 1).toNat⟩ : Region).Disjoint ⟨argumentPointer s 16, (arg s 17).toNat⟩
  outWs : (⟨argumentPointer s 0, (arg s 1).toNat⟩ : Region).Disjoint ⟨argumentPointer s 18, (arg s 19).toNat * 8⟩
  outArgs : (⟨argumentPointer s 0, (arg s 1).toNat⟩ : Region).Disjoint ⟨argAddr s 0, 80⟩
  nWs : (⟨argumentPointer s 2, (arg s 3).toNat⟩ : Region).Disjoint ⟨argumentPointer s 18, (arg s 19).toNat * 8⟩
  eWs : (⟨argumentPointer s 4, (arg s 5).toNat⟩ : Region).Disjoint ⟨argumentPointer s 18, (arg s 19).toNat * 8⟩
  iWs : (⟨argumentPointer s 6, (arg s 7).toNat⟩ : Region).Disjoint ⟨argumentPointer s 18, (arg s 19).toNat * 8⟩
  pWs : (⟨argumentPointer s 8, (arg s 9).toNat⟩ : Region).Disjoint ⟨argumentPointer s 18, (arg s 19).toNat * 8⟩
  qWs : (⟨argumentPointer s 10, (arg s 11).toNat⟩ : Region).Disjoint ⟨argumentPointer s 18, (arg s 19).toNat * 8⟩
  dpWs : (⟨argumentPointer s 12, (arg s 13).toNat⟩ : Region).Disjoint ⟨argumentPointer s 18, (arg s 19).toNat * 8⟩
  dqWs : (⟨argumentPointer s 14, (arg s 15).toNat⟩ : Region).Disjoint ⟨argumentPointer s 18, (arg s 19).toNat * 8⟩
  qiWs : (⟨argumentPointer s 16, (arg s 17).toNat⟩ : Region).Disjoint ⟨argumentPointer s 18, (arg s 19).toNat * 8⟩
  wsArgs : (⟨argumentPointer s 18, (arg s 19).toNat * 8⟩ : Region).Disjoint ⟨argAddr s 0, 80⟩
  stackOut : (⟨(s.gpr .esp).setWidth 64 - BitVec.ofNat 64 stackBytes, stackBytes⟩ : Region).Disjoint ⟨argumentPointer s 0, (arg s 1).toNat⟩
  stackN : (⟨(s.gpr .esp).setWidth 64 - BitVec.ofNat 64 stackBytes, stackBytes⟩ : Region).Disjoint ⟨argumentPointer s 2, (arg s 3).toNat⟩
  stackE : (⟨(s.gpr .esp).setWidth 64 - BitVec.ofNat 64 stackBytes, stackBytes⟩ : Region).Disjoint ⟨argumentPointer s 4, (arg s 5).toNat⟩
  stackI : (⟨(s.gpr .esp).setWidth 64 - BitVec.ofNat 64 stackBytes, stackBytes⟩ : Region).Disjoint ⟨argumentPointer s 6, (arg s 7).toNat⟩
  stackP : (⟨(s.gpr .esp).setWidth 64 - BitVec.ofNat 64 stackBytes, stackBytes⟩ : Region).Disjoint ⟨argumentPointer s 8, (arg s 9).toNat⟩
  stackQ : (⟨(s.gpr .esp).setWidth 64 - BitVec.ofNat 64 stackBytes, stackBytes⟩ : Region).Disjoint ⟨argumentPointer s 10, (arg s 11).toNat⟩
  stackDP : (⟨(s.gpr .esp).setWidth 64 - BitVec.ofNat 64 stackBytes, stackBytes⟩ : Region).Disjoint ⟨argumentPointer s 12, (arg s 13).toNat⟩
  stackDQ : (⟨(s.gpr .esp).setWidth 64 - BitVec.ofNat 64 stackBytes, stackBytes⟩ : Region).Disjoint ⟨argumentPointer s 14, (arg s 15).toNat⟩
  stackQI : (⟨(s.gpr .esp).setWidth 64 - BitVec.ofNat 64 stackBytes, stackBytes⟩ : Region).Disjoint ⟨argumentPointer s 16, (arg s 17).toNat⟩
  stackWs : (⟨(s.gpr .esp).setWidth 64 - BitVec.ofNat 64 stackBytes, stackBytes⟩ : Region).Disjoint ⟨argumentPointer s 18, (arg s 19).toNat * 8⟩
  stackArgs : (⟨(s.gpr .esp).setWidth 64 - BitVec.ofNat 64 stackBytes, stackBytes⟩ : Region).Disjoint ⟨argAddr s 0, 80⟩
  retOut : (⟨(s.gpr .esp).setWidth 64, 4⟩ : Region).Disjoint ⟨argumentPointer s 0, (arg s 1).toNat⟩
  retWs : (⟨(s.gpr .esp).setWidth 64, 4⟩ : Region).Disjoint ⟨argumentPointer s 18, (arg s 19).toNat * 8⟩
  outFit : (arg s 0).toNat + (arg s 1).toNat ≤ 2 ^ 32
  nFit : (arg s 2).toNat + (arg s 3).toNat ≤ 2 ^ 32
  eFit : (arg s 4).toNat + (arg s 5).toNat ≤ 2 ^ 32
  iFit : (arg s 6).toNat + (arg s 7).toNat ≤ 2 ^ 32
  pFit : (arg s 8).toNat + (arg s 9).toNat ≤ 2 ^ 32
  qFit : (arg s 10).toNat + (arg s 11).toNat ≤ 2 ^ 32
  dpFit : (arg s 12).toNat + (arg s 13).toNat ≤ 2 ^ 32
  dqFit : (arg s 14).toNat + (arg s 15).toNat ≤ 2 ^ 32
  qiFit : (arg s 16).toNat + (arg s 17).toNat ≤ 2 ^ 32
  wsFit : (arg s 18).toNat + (arg s 19).toNat * 8 ≤ 2 ^ 32
  valid : Spec.Rsa.lenValid (arg s 3).toNat
  outLen : (arg s 1).toNat = (arg s 3).toNat
  inputLen : (arg s 7).toNat = (arg s 3).toNat
  ePositive : 1 ≤ (arg s 5).toNat
  eFits : (arg s 5).toNat ≤ (arg s 3).toNat
  pPositive : 1 ≤ (arg s 9).toNat
  pShort : (arg s 9).toNat < (arg s 3).toNat
  qPositive : 1 ≤ (arg s 11).toNat
  qShort : (arg s 11).toNat < (arg s 3).toNat
  dpLen : (arg s 13).toNat = (arg s 9).toNat
  qiLen : (arg s 17).toNat = (arg s 9).toNat
  dqLen : (arg s 15).toNat = (arg s 11).toNat
  space : Spec.Rsa.scratchWords (arg s 3).toNat ≤ (arg s 19).toNat

theorem privateABI_of {s : State} (h : (Proof.Rsa.privateCheckedContract abi stackBytes).pre s) : PrivABI s := by
  sig_pre [Proof.Rsa.privateCheckedContract, Proof.Rsa.privateCheckedSig, abi, argSlots, argVal, argBytes, stackBelow] at h
  sig_split h
  constructor <;> simp only [stackBytes] at *
  all_goals first
    | with_reducible assumption
    | (intro r hr; rw [‹s.rd = _›]; exact hr)
    | (rw [‹s.wr = _›]; simp)
    | (rw [‹s.wr = _›]; exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), Region.contains_self _ _⟩)
end VG.Proof.Rsa.X86.PrivChecked
