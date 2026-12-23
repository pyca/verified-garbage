module

public import VerifiedGarbage.Impl.MlDsa.X86_64.Sign.Frag
public import VerifiedGarbage.Proof.MlDsa.KeyForm
public import VerifiedGarbage.Proof.Framework.RelCT
public import VerifiedGarbage.Proof.Framework.X86_64.Abi
import VerifiedGarbage.Proof.MlDsa.X86_64.Sign.BlockTr
import VerifiedGarbage.Proof.MlKem.X86_64.Contracts
import VerifiedGarbage.Proof.MlKem.X86_64.Wp
import VerifiedGarbage.Proof.Framework.X86_64.Syms
import VerifiedGarbage.Proof.Framework.Offset

/-!
# ML-DSA on x86-64: loading a key's flag

The instructions that load the flag of a key of a form (`Impl.MlDsa.KeyForm`,
`Proof/MlDsa/KeyForm.lean`): `flagAt_ok`, `flagAt_tr`.
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86_64

open VG VG.X86_64
open VG.Impl.MlDsa (KeyForm)
open VG.Impl.MlDsa.X86_64 (flagAt)
open VG.Spec.MlDsa
open VG.Spec.Sha3 (bytesAt)

/-- What a block that writes only `d ← v` leaves. -/
structure Moved (d : Reg) (v : BitVec 64) (σ s : State) : Prop where
  gpr : ∀ r, r ≠ d → s.gpr r = σ.gpr r
  val : s.gpr d = v
  mem : s.mem = σ.mem
  rd : s.rd = σ.rd
  wr : s.wr = σ.wr
  mx : s.mxcsr = σ.mxcsr
  sy : s.syms = σ.syms

theorem flagAt_ok (d : Reg) {len : Nat} (k : KeyForm) (σ : State)
    (hin : k = .matrix → InRegions (σ.rd ++ σ.wr) (σ.gpr .rdi + BitVec.ofNat 64 len) 8) :
    WP isa (.block (flagAt d .rdi len k)) σ (Moved d (keyFlag len k σ.mem (σ.gpr .rdi)) σ) := by
  have fin : ∀ {is : List Instr} {v : BitVec 64}, WP isa (.block is) σ (fun s => (s.gpr d = v ∧ s.mem = σ.mem ∧
      s.mxcsr = σ.mxcsr) ∧ VG.Proof.MlKem.X86_64.Keep [d] σ s) → WP isa (.block is) σ (Moved d v σ) := fun h =>
    WP.mono_syms h fun s ⟨⟨h9, hm, hx⟩, k⟩ hy =>
      ⟨fun r hr => k.gpr (by simpa using hr), h9, hm, k.2.1, k.2.2, hx, hy⟩
  cases k
  · exact fin (VG.Proof.MlKem.X86_64.WP.keep [d] (Q := fun s => s.gpr d = 0 ∧ s.mem = σ.mem ∧ s.mxcsr = σ.mxcsr)
      (by unfold flagAt; xrun <;> rfl) (by cases d <;> rfl))
  · have h := hin rfl
    exact fin (VG.Proof.MlKem.X86_64.WP.keep [d] (Q := fun s => s.gpr d = σ.mem.readW (σ.gpr .rdi + BitVec.ofNat 64 len) 64 ∧
      s.mem = σ.mem ∧ s.mxcsr = σ.mxcsr) (by unfold flagAt; xrun [h]; rfl) (by cases d <;> rfl))

/-- Loading the flag leaks the key's address. -/
theorem flagAt_tr {d : Reg} (hd : d ≠ .rdi) {len : Nat} {k : KeyForm} {P : State → State → Prop}
    (hP : ∀ x y, P x y → x.gpr .rdi = y.gpr .rdi) :
    RelCT isa P (.block (flagAt d .rdi len k)) fun _ _ => True := by
  cases k
  · exact Sign.block_tr (rs := []) (by cases d <;> rfl) fun _ _ _ r hr => absurd hr List.not_mem_nil
  · exact Sign.block_tr (rs := [.rdi]) (by cases d <;> first | rfl | exact absurd rfl hd) fun x y h r hr => by
      simp only [List.mem_singleton] at hr; subst hr; exact hP x y h

end VG.Proof.MlDsa.X86_64
