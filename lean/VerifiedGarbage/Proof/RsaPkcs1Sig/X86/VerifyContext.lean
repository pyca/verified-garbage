module

public import VerifiedGarbage.Proof.Rsa.X86.PrivWorkspace
public import VerifiedGarbage.Proof.RsaPkcs1Sig.X86.VerifyGeometry
import VerifiedGarbage.Proof.Bignum.X86.ReverseRegion
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Offset


/-! # Disjoint wrapper, callee, saved-register, and argument stack regions -/

@[expose] public section
namespace VG.Proof.RsaPkcs1Sig.X86.Ver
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
  exact Offset.sub_base _ (by decide : 100 + VG.Impl.RsaPkcs1Sig.X86.Verify.frameBytes ≤ verifyStack)

theorem Valid.savedSub {g : Geometry} (h : g.Valid) : g.savedRegion.Sub g.wholeStack := by
  unfold savedRegion wholeStack
  rw [h.stackBase, Offset.add_add]
  exact Offset.sub_base _ (by decide : (100 + VG.Impl.RsaPkcs1Sig.X86.Verify.frameBytes) + 16 ≤ verifyStack)

theorem Valid.calleeSub {g : Geometry} (_h : g.Valid) : g.calleeRegion.Sub g.wholeStack :=
  Region.sub_prefix (by decide : 100 ≤ verifyStack)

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
end VG.Proof.RsaPkcs1Sig.X86.Ver

end

/-! # Immutable sources and incoming arguments survive calls and local frame writes -/

@[expose] public section
namespace VG.Proof.RsaPkcs1Sig.X86.Ver
open VG VG.X86 VG.Impl.RsaPkcs1Sig.X86.Verify VG.Proof.Bignum.X86 VG.Proof.Mont.X86 VG.Proof.Rsa.X86.PrivChecked

/-- Includes the nested callee's frame, but excludes the wrapper's saved registers. -/
def bodyWrites (g : Geometry) : List Region :=
  [g.innerRegion, g.calleeRegion, g.workspaceRegion]

structure Context (g : Geometry) (bs : Fin 5 → List Byte) (s : State) : Prop where
  valid : g.Valid
  sp : s.gpr .esp = g.stack
  inner : Workspace s g.stack VG.Impl.RsaPkcs1Sig.X86.Verify.frameBytes
  sources : ∀ i, PublicBytes (g.sources i) (g.sourceLength i) (bs i) s
  workspaceWrite : InRegions s.wr (byteAddr g.workspace) (8 * g.scratchLength)
  argumentsRead : InRegions (s.rd ++ s.wr) g.argumentsRegion.base 52
  arguments : ∀ j < 13, s.mem.readW (byteAddr g.stack + BitVec.ofNat 64 (VG.Impl.RsaPkcs1Sig.X86.Verify.frameBytes + 20 + 4 * j)) 32 = g.argument j

theorem Context.sourceSeparate {g : Geometry} {bs : Fin 5 → List Byte} {s : State}
    (h : Context g bs s) (i : Fin 5) : ∀ r ∈ bodyWrites g, (g.sourceRegion i).Disjoint r := by
  intro r hr
  simp only [bodyWrites, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact ((h.valid.stackSources i).sub_left h.valid.innerSub).symm
  · exact ((h.valid.stackSources i).sub_left h.valid.calleeSub).symm
  · exact h.valid.sourcesWorkspace i

theorem Context.argumentsSeparate {g : Geometry} {bs : Fin 5 → List Byte} {s : State}
    (h : Context g bs s) : ∀ r ∈ bodyWrites g, g.argumentsRegion.Disjoint r := by
  intro r hr
  simp only [bodyWrites, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact (h.valid.stackArguments.sub_left h.valid.innerSub).symm
  · exact (h.valid.stackArguments.sub_left h.valid.calleeSub).symm
  · exact h.valid.workspaceArguments.symm

theorem Context.after {g : Geometry} {bs : Fin 5 → List Byte} {s t : State} {rs : List Reg}
    (h : Context g bs s) (frame : Frame (bodyWrites g) s.mem t.mem) (rest : Keeps rs s t) (sp : t.gpr .esp = s.gpr .esp) : Context g bs t := by
  refine ⟨h.valid, sp.trans h.sp, h.inner.congr rest.2.2,
    fun i => (h.sources i).after_frame frame rest (h.sourceSeparate i),
    by rw [rest.2.2]; exact h.workspaceWrite,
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

end VG.Proof.RsaPkcs1Sig.X86.Ver
