module

public import VerifiedGarbage.Proof.Argon2.X86_64.DeriveVerified
public import VerifiedGarbage.Proof.Framework.X86_64.SlotCalls
import VerifiedGarbage.Proof.Framework.ForallLength
import VerifiedGarbage.Proof.Framework.Offset
public import VerifiedGarbage.Impl.Argon2.X86_64.Fn
import VerifiedGarbage.Proof.Argon2.X86_64.DeriveLit
import VerifiedGarbage.Proof.Blake2.X86_64.Lit
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.X86_64.ForwardSlotsG

/-!
# `vg_argon2_derive` without secret residue (x86-64)

`vg_argon2_derive` over any implementation of G (`CompressImpl`) and BLAKE2b
backend (`Blake2.X86_64.Backend`), followed by its cleanup, which wipes its
whole frame (`Impl.Argon2.X86_64.Fn.derive`). Its code is its code over a
stub (`stubCode`), with the implementations' code where it calls them
(`derive_fill`): the kernel evaluates what the cleanup needs of the stub
once (`stub_side`), and each implementation proves what it needs of its own
code where it is defined (`CompressImpl.side`, `Backend.side`).
-/

@[expose] public section

namespace VG.Proof.Argon2.X86_64.Derive

open VG.X86_64 VG.X86_64.Scrub VG.Impl.Scrub.X86_64

/-- A stub of G. -/
@[instance_reducible] def stubG : Impl.Argon2.X86_64.Compressor := ⟨"", .block []⟩

/-- BLAKE2b's streaming functions over a stub of its compression function. -/
def stubHash : Impl.Argon2.X86_64.HPrime.Hash where
  initName := "vg_blake2b_init_core"
  init := Impl.Blake2.X86_64.Stream.init Spec.Blake2.b
  updateName := ""
  update := Impl.Blake2.X86_64.Stream.update Spec.Blake2.b ⟨"", .block []⟩
  finalizeName := ""
  finalize := Impl.Blake2.X86_64.Stream.finalize Spec.Blake2.b ⟨"", .block []⟩

/-- `vg_argon2_derive`'s code over the stubs. -/
def stubCode : Prog isa := @Impl.Argon2.X86_64.Derive.code stubG .direct "" stubHash

theorem stub_side : stubCallee stubCode VecLevel.sse.level (fun _ => 0) 344 = true := by lit_decide

/-- `vg_argon2_derive`'s code over `c` and `v` is its code over the stubs,
with theirs where it calls them. -/
theorem derive_fill [c : CompressImpl] (v : Proof.Blake2.X86_64.Backend) (name : String) {k : Nat}
    (hc : calleeSide c.code k 0 = true) (hv : calleeSide v.code k 0 = true) :
    Fill k (fun _ => 0) stubCode (Impl.Argon2.X86_64.Derive.code name (HPrime.hash v)) := by
  unfold stubCode HPrime.hash stubHash Proof.Blake2.X86_64.Backend.update
    Proof.Blake2.X86_64.Backend.finalize Proof.Blake2.X86_64.Backend.init
    Proof.Blake2.X86_64.Backend.hashCallee
  fill_calls
  repeat' first
    | exact Fill.hole _ _ hc
    | (refine Fill.call _ _ ?_; fill_calls)

/-! ## The calls through slots -/

open VG.Impl.Argon2.X86_64 (Compressor Caller)
open VG.Impl.Argon2.X86_64.Fn (slots shared fns)

theorem body_slotted (c : Compressor) (name : String) (hash : Impl.Argon2.X86_64.HPrime.Hash) :
    Slotted (slotOffs 12 (fns name hash)) 320 (@Impl.Argon2.X86_64.Derive.body c .direct name hash)
      (@Impl.Argon2.X86_64.Derive.body c slots name hash) := by
  have h₀ : Slotted (slotOffs 12 (fns name hash)) 320 (Caller.direct.call 0 Compressor.name Compressor.code)
      (slots.call 0 Compressor.name Compressor.code) := .slot _ (.head _)
  have h₁ : ∀ b, Slotted (slotOffs 12 (fns name hash)) 320 (Caller.direct.call 1 name b) (slots.call 1 name b) :=
    fun _ => .slot _ (.tail _ (.head _))
  have h₂ : Slotted (slotOffs 12 (fns name hash)) 320 (Caller.direct.call 2 hash.updateName hash.update)
      (slots.call 2 hash.updateName hash.update) := .slot _ (.tail _ (.tail _ (.head _)))
  have h₃ : Slotted (slotOffs 12 (fns name hash)) 320 (Caller.direct.call 3 hash.finalizeName hash.finalize)
      (slots.call 3 hash.finalizeName hash.finalize) := .slot _ (.tail _ (.tail _ (.tail _ (.head _))))
  repeat' first
    | exact h₀ | exact h₁ _ | exact h₂ | exact h₃ | with_reducible exact .refl _
    | refine .seq ?_ ?_ | refine .ite _ ?_ ?_ | refine .loop _ ?_ | exact .refl _

theorem slotted (c : Compressor) (name : String) (hash : Impl.Argon2.X86_64.HPrime.Hash) :
    Slotted (slotOffs 12 (fns name hash)) 0 (Impl.Argon2.X86_64.Derive.code name hash) (shared name hash) :=
  .frame _ _ (.frame _ _ (.frame _ _ (.frame _ _ (.frame _ _ (.frame _ _ (.frame _ _ (body_slotted c name hash)))))))

/-! ## The contract reads memory only in the buffers -/

section
open Spec.Blake2 (bytesAt)

theorem bytes_in {m₁ m₂ : Mem} {p len : BitVec 64} (h : ∀ a, Region.Contains ⟨p, len.toNat * 1⟩ a 1 → m₁ a = m₂ a) :
    bytesAt m₂ p len.toNat = bytesAt m₁ p len.toNat := by
  simp only [bytesAt]
  refine List.map_congr_left fun i hi => ?_
  have := List.mem_range.mp hi
  have := len.isLt
  exact (h _ (Offset.contains_base _ (by omega) (by omega))).symm

/-- `deriveContract`'s parameters, of its arguments' words. -/
def par (kind iterations memoryCost lanes outLen : BitVec 64) : Spec.Argon2.Params :=
  Spec.Argon2.params (kind.setWidth 32).toNat (iterations.setWidth 32).toNat (memoryCost.setWidth 32).toNat
    (lanes.setWidth 32).toNat outLen.toNat

/-- `Spec.Argon2.deriveApi`'s function as emitted over `c` and `v`
(`Impl.Argon2.X86_64.Fn.derive`), its cleanup at the higher of their levels,
meets its contract in constant time and returns without secret residue. -/
theorem derive_scrubbed [c : CompressImpl] (v : Proof.Blake2.X86_64.Backend) (name : String) :
    VerifiedScrubbed target (Impl.Argon2.X86_64.Fn.derive (v.level.join c.level) name (HPrime.hash v))
      (Spec.Argon2.deriveApi.contract (X86_64.abi.withFns (fns name (HPrime.hash v))) 504) 0 := by
  refine goVerifiedScrubbedSlottedG (sig := Spec.Argon2.deriveSig) (stack := 344) (bytes := 136) (v.level.join c.level)
    (verified v name) (slotted _ name (HPrime.hash v)) (code_spSafe v name)
    (calleeSide_of_fill (derive_fill v name (calleeSide_mono (level_join_right v.level c.level) (Nat.le_refl _) c.side)
      (calleeSide_mono (level_join_left v.level c.level) (Nat.le_refl _) v.side)) (Nat.zero_le _) stub_side)
    (by decide) (by simp only [List.length_cons, List.length_nil]; decide) ?_ ?_ ?_ contract_sat160 ?_
  · intro vs m₁ m₂ hl _ _
    revert vs
    refine @(forall_length (n := 18) ?_)
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h
    exact h
  · intro vs m₁ m₂ m' r hl _ hb _ h
    revert vs
    refine @(forall_length (n := 18) ?_)
    intro kind pw pwLen salt saltLen it mc lanes threads sec secLen ad adLen mem blocks scr out outLen _ hb _ h
    simp only [Spec.Argon2.deriveSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, Elem.size] at hb
    obtain ⟨b1, b2, b3, b4, -⟩ := hb
    replace h : bytesAt m' out outLen.toNat = Spec.Argon2.derive (par kind it mc lanes outLen) (bytesAt m₁ pw pwLen.toNat)
      (bytesAt m₁ salt saltLen.toNat) (bytesAt m₁ sec secLen.toNat) (bytesAt m₁ ad adLen.toNat) := h
    show bytesAt m' out outLen.toNat = Spec.Argon2.derive (par kind it mc lanes outLen) (bytesAt m₂ pw pwLen.toNat)
      (bytesAt m₂ salt saltLen.toNat) (bytesAt m₂ sec secLen.toNat) (bytesAt m₂ ad adLen.toNat)
    rw [bytes_in b1, bytes_in b2, bytes_in b3, bytes_in b4]
    exact h
  · intro vs m m₁ m₂ r hl _ hb h
    revert vs
    refine @(forall_length (n := 18) ?_)
    intro kind pw pwLen salt saltLen it mc lanes threads sec secLen ad adLen mem blocks scr out outLen _ hb h
    simp only [Spec.Argon2.deriveSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, Elem.size] at hb
    replace h : bytesAt m₁ out outLen.toNat = Spec.Argon2.derive (par kind it mc lanes outLen) (bytesAt m pw pwLen.toNat)
      (bytesAt m salt saltLen.toNat) (bytesAt m sec secLen.toNat) (bytesAt m ad adLen.toNat) := h
    show bytesAt m₂ out outLen.toNat = Spec.Argon2.derive (par kind it mc lanes outLen) (bytesAt m pw pwLen.toNat)
      (bytesAt m salt saltLen.toNat) (bytesAt m sec secLen.toNat) (bytesAt m ad adLen.toNat)
    rw [bytes_in hb.2.2.2.2.2.2]
    exact h
  · intro f hf vs m₁ m₂ hl _ hb _
    obtain rfl := Option.some.inj hf
    revert vs
    refine @(forall_length (n := 18) ?_)
    intro kind pw pwLen salt saltLen it mc lanes threads sec secLen ad adLen mem blocks scr out outLen _ hb _
    simp only [Spec.Argon2.deriveSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, Elem.size] at hb
    obtain ⟨b1, b2, b3, b4, -⟩ := hb
    show Spec.Argon2.references (par kind it mc lanes outLen) (bytesAt m₁ pw pwLen.toNat)
        (bytesAt m₁ salt saltLen.toNat) (bytesAt m₁ sec secLen.toNat) (bytesAt m₁ ad adLen.toNat) =
      Spec.Argon2.references (par kind it mc lanes outLen) (bytesAt m₂ pw pwLen.toNat)
        (bytesAt m₂ salt saltLen.toNat) (bytesAt m₂ sec secLen.toNat) (bytesAt m₂ ad adLen.toNat)
    rw [bytes_in b1, bytes_in b2, bytes_in b3, bytes_in b4]

end

theorem derive_spSafe [CompressImpl] (v : Proof.Blake2.X86_64.Backend) (name : String) (lv : VecLevel) :
    (Impl.Argon2.X86_64.Fn.derive lv name (HPrime.hash v)).all (fun i => !isa.writesSp i) = true :=
  goFramed_spSafe <| scrubKs_spSafe (forwardS_spSafeG ((slotted _ name (HPrime.hash v)).all (fun _ => rfl) (code_spSafe v name)))

end VG.Proof.Argon2.X86_64.Derive
