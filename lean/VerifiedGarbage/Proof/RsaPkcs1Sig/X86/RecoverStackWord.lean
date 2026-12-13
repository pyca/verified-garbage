module

public import VerifiedGarbage.Impl.RsaPkcs1Sig.X86.Verify
public import VerifiedGarbage.Proof.Bignum.X86.ReverseBytes
public import VerifiedGarbage.Proof.Framework.X86.Call
public import VerifiedGarbage.Proof.Rsa.X86.PrivWorkspace
public import VerifiedGarbage.Spec.Rsa.Contract
import VerifiedGarbage.Proof.Bignum.X86.ReverseRegion
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.CallLay
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Mont.X86.Instr


/-! ### `RsaPkcs1Sig.X86.RecoverGeometry`, which this module and modules that import it used -/

section

/-! # Public buffers and the two encoding buffers used by i686 verification -/

@[expose] public section
namespace VG.Proof.RsaPkcs1Sig.X86.Rcv
open VG VG.X86 VG.Proof.Bignum.X86 VG.Impl.RsaPkcs1Sig.X86.Verify

def recoverStack : Nat := 2228

structure Geometry where
  stack : BitVec 32
  output : BitVec 32
  outputLength : Nat
  workspace : BitVec 32
  sources : Fin 4 → BitVec 32
  length : Nat
  hash : BitVec 32
  exponentLength : Nat
  signatureLength : Nat
  preLength : Nat
  scratchLength : Nat

namespace Geometry

def sourceLength (g : Geometry) (i : Fin 4) : Nat :=
  match i.val with
  | 1 => g.exponentLength
  | 2 => g.signatureLength
  | 3 => 8 * g.preLength
  | _ => g.length

def sourceRegion (g : Geometry) (i : Fin 4) : Region := ⟨byteAddr (g.sources i), g.sourceLength i⟩
def outputRegion (g : Geometry) : Region := ⟨byteAddr g.output, g.outputLength⟩
def workspaceRegion (g : Geometry) : Region := ⟨byteAddr g.workspace, 8 * g.scratchLength⟩
def innerRegion (g : Geometry) : Region := ⟨byteAddr g.stack, VG.Impl.RsaPkcs1Sig.X86.Verify.frameBytes⟩
def savedRegion (g : Geometry) : Region := ⟨byteAddr g.stack + BitVec.ofNat 64 VG.Impl.RsaPkcs1Sig.X86.Verify.frameBytes, 16⟩
def calleeRegion (g : Geometry) : Region := VG.X86.below g.stack 100
def argumentsRegion (g : Geometry) : Region :=
  ⟨byteAddr g.stack + BitVec.ofNat 64 (VG.Impl.RsaPkcs1Sig.X86.Verify.frameBytes + 20), 52⟩
def wholeStack (g : Geometry) : Region := ⟨byteAddr (g.stack - 100), recoverStack⟩
def em1 (g : Geometry) : BitVec 32 := g.stack + BitVec.ofNat 32 em1Offset
def em2 (g : Geometry) : BitVec 32 := g.stack + BitVec.ofNat 32 em2Offset

def argument (g : Geometry) (j : Nat) : BitVec 32 :=
  match j with
  | 0 => g.output | 1 => BitVec.ofNat 32 g.outputLength
  | 2 => g.sources 0 | 3 => BitVec.ofNat 32 g.length
  | 4 => g.sources 1 | 5 => BitVec.ofNat 32 g.exponentLength
  | 6 => g.hash | 7 => g.sources 2 | 8 => BitVec.ofNat 32 g.signatureLength
  | 9 => g.workspace | 10 => BitVec.ofNat 32 g.scratchLength
  | 11 => g.sources 3 | _ => BitVec.ofNat 32 g.preLength

structure Valid (g : Geometry) : Prop where
  minLength : 64 ≤ g.length
  maxLength : g.length ≤ 1024
  exponentPositive : 0 < g.exponentLength
  exponentFits : g.exponentLength ≤ g.length
  hashValid : ∃ h, Spec.RsaPkcs1Sig.Hash.ofId g.hash.toNat = some h ∧ g.outputLength = h.len
  signatureBound : g.signatureLength < 2 ^ 32
  precomputed : g.preLength = Spec.Rsa.precomputedWords g.length
  space : Spec.Rsa.publicScratchWords g.length ≤ g.scratchLength
  stackLow : 100 ≤ g.stack.toNat
  stackHigh : g.stack.toNat + VG.Impl.RsaPkcs1Sig.X86.Verify.frameBytes + 20 + 52 ≤ 2 ^ 32
  outputFit : g.output.toNat + g.outputLength ≤ 2 ^ 32
  outputSources : ∀ i, g.outputRegion.Disjoint (g.sourceRegion i)
  outputWorkspace : g.outputRegion.Disjoint g.workspaceRegion
  outputArguments : g.outputRegion.Disjoint g.argumentsRegion
  stackOutput : g.wholeStack.Disjoint g.outputRegion
  sourceFits : ∀ i, (g.sources i).toNat + g.sourceLength i ≤ 2 ^ 32
  workspaceFit : g.workspace.toNat + 8 * g.scratchLength ≤ 2 ^ 32
  sourcesWorkspace : ∀ i, (g.sourceRegion i).Disjoint g.workspaceRegion
  workspaceArguments : g.workspaceRegion.Disjoint g.argumentsRegion
  stackSources : ∀ i, g.wholeStack.Disjoint (g.sourceRegion i)
  stackWorkspace : g.wholeStack.Disjoint g.workspaceRegion
  stackArguments : g.wholeStack.Disjoint g.argumentsRegion

end Geometry
end VG.Proof.RsaPkcs1Sig.X86.Rcv

end

end

/-! # Disjoint wrapper, callee, saved-register, and argument stack regions -/

@[expose] public section
namespace VG.Proof.RsaPkcs1Sig.X86.Rcv
open VG VG.X86 VG.Impl.RsaPkcs1Sig.X86.Verify VG.Proof.Bignum.X86
namespace Geometry

theorem Valid.stackBase {g : Geometry} (h : g.Valid) :
    byteAddr g.stack = byteAddr (g.stack - BitVec.ofNat 32 100) + BitVec.ofNat 64 100 := by
  change g.stack.setWidth 64 = (g.stack - BitVec.ofNat 32 100).setWidth 64 + BitVec.ofNat 64 100
  rw [VG.X86.Taint.sub_setWidth h.stackLow]
  exact (BitVec.sub_add_cancel _ _).symm

theorem Valid.innerSub {g : Geometry} (h : g.Valid) : g.innerRegion.Sub g.wholeStack := by
  unfold innerRegion wholeStack
  rw [h.stackBase]
  exact Offset.sub_base _ (by decide : 100 + VG.Impl.RsaPkcs1Sig.X86.Verify.frameBytes ≤ recoverStack)

theorem Valid.savedSub {g : Geometry} (h : g.Valid) : g.savedRegion.Sub g.wholeStack := by
  unfold savedRegion wholeStack
  rw [h.stackBase, Offset.add_add]
  exact Offset.sub_base _ (by decide : (100 + VG.Impl.RsaPkcs1Sig.X86.Verify.frameBytes) + 16 ≤ recoverStack)

theorem Valid.calleeSub {g : Geometry} (_h : g.Valid) : g.calleeRegion.Sub g.wholeStack :=
  Region.sub_prefix (by decide : 100 ≤ recoverStack)

theorem Valid.calleeInner {g : Geometry} (h : g.Valid) : g.calleeRegion.Disjoint g.innerRegion := by
  unfold calleeRegion VG.X86.below innerRegion
  rw [h.stackBase]
  exact (Offset.disjoint_base _ (by decide : 100 ≤ 100) (by decide : 100 + VG.Impl.RsaPkcs1Sig.X86.Verify.frameBytes ≤ 2 ^ 64)).symm

theorem Valid.innerSaved {g : Geometry} (_h : g.Valid) : g.innerRegion.Disjoint g.savedRegion :=
  (Offset.disjoint_base _ (by decide : VG.Impl.RsaPkcs1Sig.X86.Verify.frameBytes ≤ VG.Impl.RsaPkcs1Sig.X86.Verify.frameBytes) (by decide : VG.Impl.RsaPkcs1Sig.X86.Verify.frameBytes + 16 ≤ 2 ^ 64)).symm

theorem Valid.offsetAddr {g : Geometry} (h : g.Valid) {d : Nat} (fit : d < VG.Impl.RsaPkcs1Sig.X86.Verify.frameBytes + 20 + 52) :
    byteAddr (g.stack + BitVec.ofNat 32 d) = byteAddr g.stack + BitVec.ofNat 64 d :=
  byteAddr_add (by have := h.stackHigh; omega_using [fit, this])

theorem Valid.offsetNat {g : Geometry} (h : g.Valid) {d : Nat} (fit : d < VG.Impl.RsaPkcs1Sig.X86.Verify.frameBytes + 20 + 52) :
    (g.stack + BitVec.ofNat 32 d).toNat = g.stack.toNat + d := by
  have sum : g.stack.toNat + d < 2 ^ 32 := by have := h.stackHigh; omega_using [fit, this]
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [sum] : d < 2 ^ 32), Nat.mod_eq_of_lt sum]

theorem Valid.encodingFit {g : Geometry} (h : g.Valid) {d : Nat} (hd : d + g.length ≤ VG.Impl.RsaPkcs1Sig.X86.Verify.frameBytes) :
    (g.stack + BitVec.ofNat 32 d).toNat + g.length ≤ 2 ^ 32 := by
  rw [h.offsetNat (by omega_using [hd])]
  have := h.stackHigh
  omega_using [hd, this]

end Geometry
end VG.Proof.RsaPkcs1Sig.X86.Rcv

end

/-! ### `RsaPkcs1Sig.X86.RecoverContext`, which this module and modules that import it used -/

section

/-! # Immutable sources and incoming arguments survive calls and local frame writes -/

@[expose] public section
namespace VG.Proof.RsaPkcs1Sig.X86.Rcv
open VG VG.X86 VG.Impl.RsaPkcs1Sig.X86.Verify VG.Proof.Bignum.X86 VG.Proof.Mont.X86 VG.Proof.Rsa.X86.PrivChecked

/-- Includes the nested callee's frame, but excludes the wrapper's saved registers. -/
def bodyWrites (g : Geometry) : List Region :=
  [g.innerRegion, g.calleeRegion, g.outputRegion, g.workspaceRegion]

structure Context (g : Geometry) (bs : Fin 4 → List Byte) (s : State) : Prop where
  valid : g.Valid
  sp : s.gpr .esp = g.stack
  inner : Workspace s g.stack VG.Impl.RsaPkcs1Sig.X86.Verify.frameBytes
  sources : ∀ i, PublicBytes (g.sources i) (g.sourceLength i) (bs i) s
  outputWrite : InRegions s.wr (byteAddr g.output) g.outputLength
  workspaceWrite : InRegions s.wr (byteAddr g.workspace) (8 * g.scratchLength)
  argumentsRead : InRegions (s.rd ++ s.wr) g.argumentsRegion.base 52
  arguments : ∀ j < 13, s.mem.readW (byteAddr g.stack + BitVec.ofNat 64 (VG.Impl.RsaPkcs1Sig.X86.Verify.frameBytes + 20 + 4 * j)) 32 = g.argument j

theorem Context.sourceSeparate {g : Geometry} {bs : Fin 4 → List Byte} {s : State}
    (h : Context g bs s) (i : Fin 4) : ∀ r ∈ bodyWrites g, (g.sourceRegion i).Disjoint r := by
  intro r hr
  simp only [bodyWrites, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact ((h.valid.stackSources i).sub_left h.valid.innerSub).symm
  · exact ((h.valid.stackSources i).sub_left h.valid.calleeSub).symm
  · exact (h.valid.outputSources i).symm
  · exact h.valid.sourcesWorkspace i

theorem Context.argumentsSeparate {g : Geometry} {bs : Fin 4 → List Byte} {s : State}
    (h : Context g bs s) : ∀ r ∈ bodyWrites g, g.argumentsRegion.Disjoint r := by
  intro r hr
  simp only [bodyWrites, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact (h.valid.stackArguments.sub_left h.valid.innerSub).symm
  · exact (h.valid.stackArguments.sub_left h.valid.calleeSub).symm
  · exact h.valid.outputArguments.symm
  · exact h.valid.workspaceArguments.symm

theorem Context.after {g : Geometry} {bs : Fin 4 → List Byte} {s t : State} {rs : List Reg}
    (h : Context g bs s) (frame : Frame (bodyWrites g) s.mem t.mem) (rest : Keeps rs s t) (sp : t.gpr .esp = s.gpr .esp) : Context g bs t := by
  refine ⟨h.valid, sp.trans h.sp, h.inner.congr rest.2.2,
    fun i => (h.sources i).after_frame frame rest (h.sourceSeparate i),
    by rw [rest.2.2]; exact h.outputWrite, by rw [rest.2.2]; exact h.workspaceWrite,
    by rw [rest.2.1, rest.2.2]; exact h.argumentsRead, ?_⟩
  intro j hj
  have word := frame.readW (r := g.argumentsRegion)
    (Offset.contains_base _ (by omega_using [hj] : 4 * j + 32 / 8 ≤ 52) (by omega_using [hj] : 4 * j < 2 ^ 64))
    h.argumentsSeparate (by decide : 32 / 8 < 2 ^ 64)
  have address : g.argumentsRegion.base + BitVec.ofNat 64 (4 * j) =
      byteAddr g.stack + BitVec.ofNat 64 (VG.Impl.RsaPkcs1Sig.X86.Verify.frameBytes + 20 + 4 * j) :=
    Offset.add_add _ (VG.Impl.RsaPkcs1Sig.X86.Verify.frameBytes + 20) (4 * j)
  change t.mem.readW (g.argumentsRegion.base + BitVec.ofNat 64 (4 * j)) 32 =
    s.mem.readW (g.argumentsRegion.base + BitVec.ofNat 64 (4 * j)) 32 at word
  rw [address] at word
  exact word.trans (h.arguments j hj)

end VG.Proof.RsaPkcs1Sig.X86.Rcv

end

end

/-! ### `RsaPkcs1Sig.X86.RecoverLocal`, which the modules that import this one used -/

section

/-! # The two local encodings and the outgoing arguments are separate -/

@[expose] public section
namespace VG.Proof.RsaPkcs1Sig.X86.Rcv
open VG VG.X86 VG.Proof.Bignum.X86 VG.Impl.RsaPkcs1Sig.X86.Verify

def localRegion (g : Geometry) (d n : Nat) : Region := ⟨byteAddr g.stack + BitVec.ofNat 64 d, n⟩

theorem localSub {g : Geometry} {d n : Nat} (fit : d + n ≤ VG.Impl.RsaPkcs1Sig.X86.Verify.frameBytes) :
    (localRegion g d n).Sub g.innerRegion := Offset.sub_base _ fit

theorem Context.em2Fit {g : Geometry} {bs : Fin 4 → List Byte} {s : State}
    (h : Context g bs s) : g.em2.toNat + g.length ≤ 2 ^ 32 :=
  h.valid.encodingFit (by have := h.valid.maxLength; simp only [em2Offset, VG.Impl.RsaPkcs1Sig.X86.Verify.frameBytes]; omega_using [this])

theorem Context.em1Sub {g : Geometry} {bs : Fin 4 → List Byte} {s : State}
    (h : Context g bs s) : (⟨byteAddr g.em1, g.length⟩ : Region).Sub g.innerRegion := by
  rw [Geometry.em1, h.valid.offsetAddr (by decide)]
  exact localSub (by have := h.valid.maxLength; simp only [em1Offset, VG.Impl.RsaPkcs1Sig.X86.Verify.frameBytes]; omega_using [this])

theorem Context.em2Sub {g : Geometry} {bs : Fin 4 → List Byte} {s : State}
    (h : Context g bs s) : (⟨byteAddr g.em2, g.length⟩ : Region).Sub g.innerRegion := by
  rw [Geometry.em2, h.valid.offsetAddr (by decide)]
  exact localSub (by have := h.valid.maxLength; simp only [em2Offset, VG.Impl.RsaPkcs1Sig.X86.Verify.frameBytes]; omega_using [this])

theorem Context.em1Write {g : Geometry} {bs : Fin 4 → List Byte} {s : State}
    (h : Context g bs s) : InRegions s.wr (byteAddr g.em1) g.length := by
  rw [Geometry.em1, h.valid.offsetAddr (by decide)]
  exact h.inner.write (by have := h.valid.maxLength; simp only [em1Offset, VG.Impl.RsaPkcs1Sig.X86.Verify.frameBytes]; omega_using [this])

theorem Context.em2Write {g : Geometry} {bs : Fin 4 → List Byte} {s : State}
    (h : Context g bs s) : InRegions s.wr (byteAddr g.em2) g.length := by
  rw [Geometry.em2, h.valid.offsetAddr (by decide)]
  exact h.inner.write (by have := h.valid.maxLength; simp only [em2Offset, VG.Impl.RsaPkcs1Sig.X86.Verify.frameBytes]; omega_using [this])

theorem Context.em1Args {g : Geometry} {bs : Fin 4 → List Byte} {s : State}
    (h : Context g bs s) : (⟨byteAddr g.em1, g.length⟩ : Region).Disjoint ⟨byteAddr g.stack, 40⟩ := by
  rw [Geometry.em1, h.valid.offsetAddr (by decide)]
  exact Offset.disjoint_base _ (by decide : 40 ≤ em1Offset)
    (by have := h.valid.maxLength; simp only [em1Offset]; omega_using [this])

theorem Context.encodingsSeparate {g : Geometry} {bs : Fin 4 → List Byte} {s : State}
    (h : Context g bs s) : (⟨byteAddr g.em1, g.length⟩ : Region).Disjoint ⟨byteAddr g.em2, g.length⟩ := by
  rw [Geometry.em1, h.valid.offsetAddr (by decide), Geometry.em2, h.valid.offsetAddr (by decide)]
  exact Offset.disjoint _ (Or.inl (by have := h.valid.maxLength; simp only [em1Offset, em2Offset]; omega_using [this]))
    (by have := h.valid.maxLength; simp only [em1Offset]; omega_using [this])
    (by have := h.valid.maxLength; simp only [em2Offset]; omega_using [this])

end VG.Proof.RsaPkcs1Sig.X86.Rcv

end

end

/-! # Copying cdecl arguments into the local outgoing call area -/

@[expose] public section
namespace VG.Proof.RsaPkcs1Sig.X86.Rcv
open VG VG.X86 VG.X86.Wp VG.Impl.RsaPkcs1Sig.X86.Verify VG.Proof.Bignum.X86 VG.Proof.Mont.X86

theorem Context.address {g : Geometry} {bs : Fin 4 → List Byte} {s : State}
    (h : Context g bs s) {d : Nat} (hd : d < VG.Impl.RsaPkcs1Sig.X86.Verify.frameBytes + 20 + 52) :
    addr (s.gpr .esp) d = byteAddr g.stack + BitVec.ofNat 64 d := by
  rw [h.sp]
  exact h.valid.offsetAddr hd

theorem Context.readArg {g : Geometry} {bs : Fin 4 → List Byte} {s : State}
    (h : Context g bs s) {j : Nat} (hj : j < 13) :
    InRegions (s.rd ++ s.wr) (addr (s.gpr .esp) (VG.Impl.RsaPkcs1Sig.X86.Verify.frameBytes + 20 + 4 * j)) 4 := by
  rw [h.address (by omega_using [hj])]
  have read := CallLay.inRegions_sub (off := 4 * j) h.argumentsRead (l := 4) (by omega_using [hj]) (by decide)
  change InRegions (s.rd ++ s.wr)
    (byteAddr g.stack + BitVec.ofNat 64 (VG.Impl.RsaPkcs1Sig.X86.Verify.frameBytes + 20) + BitVec.ofNat 64 (4 * j)) 4 at read
  rw [Offset.add_add] at read
  exact read

theorem Context.argumentValue {g : Geometry} {bs : Fin 4 → List Byte} {s : State}
    (h : Context g bs s) {j : Nat} (hj : j < 13) :
    s.mem.readW (addr (s.gpr .esp) (VG.Impl.RsaPkcs1Sig.X86.Verify.frameBytes + 20 + 4 * j)) 32 = g.argument j := by
  rw [h.address (by omega_using [hj])]
  exact h.arguments j hj

theorem copyArgument_ok (s : State) {g : Geometry} {bs : Fin 4 → List Byte}
    (h : Context g bs s) {i j : Nat} (hi : i < 13) (hj : j < 10) :
    WP isa (.block (copyArgument i j)) s fun t =>
      Context g bs t ∧
      t.mem = s.mem.writeW (byteAddr g.stack + BitVec.ofNat 64 (4 * j)) (g.argument i) ∧
      Frame [⟨byteAddr g.stack + BitVec.ofNat 64 (4 * j), 4⟩] s.mem t.mem ∧ Keeps [.eax] s t := by
  unfold copyArgument incoming stackAt
  refine wp_ldm rfl (h.readArg hi) fun u U => ?_
  refine wp_stm (B := s.gpr .esp) (U.other .esp (by decide))
    (by rw [U.wr, h.address (by omega_using [hj])]; exact h.inner.write (by simp only [VG.Impl.RsaPkcs1Sig.X86.Verify.frameBytes]; omega_using [hj]))
    fun t T => WP.block_nil ?_
  have M : t.mem = s.mem.writeW (byteAddr g.stack + BitVec.ofNat 64 (4 * j)) (g.argument i) := by
    rw [T.mem, U.gpr, U.mem, h.argumentValue hi, h.address (by omega_using [hj])]
  have K : Keeps [.eax] s t := U.keeps.trans (T.keeps _)
  have F : Frame [⟨byteAddr g.stack + BitVec.ofNat 64 (4 * j), 4⟩] s.mem t.mem := by
    rw [M]
    exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Region.contains_self _ _)
  refine ⟨h.after (F.sub ?_) K (K.1 .esp (by decide)), M, F, K⟩
  intro r hr
  obtain rfl := List.mem_singleton.mp hr
  exact ⟨g.innerRegion, by simp [bodyWrites], Offset.sub_base _ (by simp only [VG.Impl.RsaPkcs1Sig.X86.Verify.frameBytes]; omega_using [hj])⟩

end VG.Proof.RsaPkcs1Sig.X86.Rcv
