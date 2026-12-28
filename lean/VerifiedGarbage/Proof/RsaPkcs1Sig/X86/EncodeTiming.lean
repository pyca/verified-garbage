module

public import VerifiedGarbage.Impl.RsaPkcs1Sig.X86.Encode
public import VerifiedGarbage.Proof.Framework.X86.Taint
public import VerifiedGarbage.Proof.Framework.RelCT
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.X86.CallBody
import VerifiedGarbage.Proof.Framework.X86.RelCT
public import VerifiedGarbage.Proof.Framework.X86.Call
import VerifiedGarbage.Proof.Framework.X86.CallWith
meta import VerifiedGarbage.Impl.RsaPkcs1Sig.X86.Encode
meta import VerifiedGarbage.Proof.Framework.X86.Taint
meta import VerifiedGarbage.Proof.Framework.RelCT
meta import VerifiedGarbage.Proof.Framework.RegionsSub

/-! # Encoding and comparison disclose only public lengths and addresses -/

@[expose] public section
namespace VG.Proof.RsaPkcs1Sig.X86
open VG VG.X86
open VG.Impl.RsaPkcs1Sig.X86

def encodeBodyTaint : VG.X86.Taint.T :=
  { regs := .ofList [.edi, .ecx, .edx, .esi, .eax], flags := false }

theorem encodeBody_relCT : RelCT isa (VG.X86.Taint.Agree encodeBodyTaint) encodeBody
    (fun _ _ => True) := by
  apply RelCT.taint (A := taint) encodeBodyTaint (fun _ _ h => h)
  taint_decide

/-- The call's taint: the stack pointer, where it writes the return address,
is public too. -/
def encodeTaint : VG.X86.Taint.T :=
  { regs := .ofList [.edi, .ecx, .edx, .esi, .eax, .esp], flags := false }

theorem encode_relCT : RelCT isa (VG.X86.Taint.Agree encodeTaint)
    VG.Impl.RsaPkcs1Sig.X86.encode (fun _ _ => True) := by
  have reg : ∀ {s t : State}, VG.X86.Taint.Agree encodeTaint s t → ∀ r,
      r ∈ [Reg.edi, .ecx, .edx, .esi, .eax, .esp] → s.gpr r = t.gpr r :=
    fun h r hr => h.rf.1 r (RegSet.mem_ofList.mpr hr)
  refine RelCT.callBody encodeBody_relCT (fun s t h => VG.X86.agree_regs fun r hr => ?_)
    (fun s t h => reg h .esp (by simp))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl <;>
    (rw [State.callEntry_gpr s (by decide), State.callEntry_gpr t (by decide)]; exact reg h _ (by simp))

/-- The call leaves the stack pointer as it found it; callers combine this
with their own code's (`NoSp.call'`). -/
theorem encodeBody_noSp : NoSp encodeBody := .of_all (by decide +kernel)

def compareTaint : VG.X86.Taint.T :=
  { regs := .ofList [.edi, .esi, .ecx], flags := false }

theorem compare_relCT {acc : Reg} (hacc : acc = .ebp ∨ acc = .ebx := by decide) :
    RelCT isa (VG.X86.Taint.Agree compareTaint) (compare acc) (fun _ _ => True) := by
  rcases hacc with rfl | rfl <;>
  · apply RelCT.taint (A := taint) compareTaint (fun _ _ h => h)
    taint_decide

end VG.Proof.RsaPkcs1Sig.X86
