module

public import VerifiedGarbage.Proof.Ed25519.X86.Field
public import VerifiedGarbage.Proof.X25519.Invert
public import VerifiedGarbage.Impl.X25519.X86.Field32
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RegionsSub

/-! Fixed-count squaring and compositional field exponentiation. -/

@[expose] public section

namespace VG.Proof.Ed25519.X86
open VG VG.X86 VG.Impl.Ed25519.X86
open VG.Impl.X25519.X86 (mul)
open VG.Proof.X25519 (sqn)

def opMul (o a b : Slot) (e : Env) : Env := Fun.update e o (e a * e b)
def opSqn (o a : Slot) (n : Nat) (e : Env) : Env := Fun.update e o (sqn (e a) n)

structure IKeep (x : BitVec 32) (s t : State) : Prop where
  edi : t.gpr .edi = s.gpr .edi
  esp : t.gpr .esp = s.gpr .esp
  rd : t.rd = s.rd
  wr : t.wr = s.wr
  frame : Frame [sub x 64 960, callStk s] s.mem t.mem

theorem IKeep.refl (x : BitVec 32) (s : State) : IKeep x s s :=
  ⟨rfl, rfl, rfl, rfl, Frame.refl _ _⟩

theorem IKeep.trans {x : BitVec 32} {s t u : State} (h : IKeep x s t) (k : IKeep x t u) :
    IKeep x s u := ⟨k.edi.trans h.edi, k.esp.trans h.esp, k.rd.trans h.rd,
      k.wr.trans h.wr, h.frame.trans (by rw [callStk, ← h.esp]; exact k.frame)⟩

theorem IKeep.ctx {x : BitVec 32} {s t : State} (h : IKeep x s t) (hc : Ctx x s) : Ctx x t :=
  hc.keep h.edi h.wr h.esp

theorem IKeep.of_call {x : BitVec 32} {s t : State} (h : CallKeep x s t) : IKeep x s t :=
  ⟨h.keep.edi, h.keep.esp, h.keep.rd, h.keep.wr, h.frame⟩

theorem IKeep.of_field {x : BitVec 32} {s t : State} (h : FieldKeep x s t) : IKeep x s t :=
  IKeep.of_call h.call

theorem IKeep.of_fieldE {x : BitVec 32} {s t : State} (h : FieldKeepE x s t) : IKeep x s t :=
  ⟨h.keep.edi, h.keep.esp, h.keep.rd, h.keep.wr, h.frame.sub fun r hr => by
    rw [List.mem_singleton.mp hr]; exact ⟨_, List.mem_cons_self .., Region.sub_prefix (by decide)⟩⟩

theorem IKeep.of_counter {x : BitVec 32} {s t : State} {v : BitVec 32}
    (h : Wp.Upd s t .esi v) : IKeep x s t :=
  ⟨h.other _ (by decide), h.other _ (by decide), h.rd, h.wr,
    by rw [h.mem]; exact Frame.refl _ _⟩

end VG.Proof.Ed25519.X86
