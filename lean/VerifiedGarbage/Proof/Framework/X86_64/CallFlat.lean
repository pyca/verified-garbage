module

public import VerifiedGarbage.Proof.Framework.X86_64.CallInline
public import VerifiedGarbage.Proof.Framework.RelCT
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.Merge

/-!
# Straight-line code with calls, from the block it runs as (x86-64)

`c.straight` is the block of instructions that code of blocks and calls of
blocks runs, its calls inlined. `WP.of_straight`: what is proven of that block
holds of `c`, up to the 8 bytes below the stack pointer, where its calls
leave a return address (`State.patch`). So a piece of a block can become a
function's call without its proof being done again.
-/

@[expose] public section

namespace VG

/-- The instructions that code of blocks and calls runs, in order. -/
def Code.straight {I C : Type} : Code I C → List I
  | .block l => l
  | .seq a b => a.straight ++ b.straight
  | .call _ b => b.straight
  | _ => []

/-- Whether code is of blocks and calls alone. -/
def Code.isStraight {I C : Type} : Code I C → Bool
  | .block _ => true
  | .seq a b => a.isStraight && b.isStraight
  | .call _ (.block _) => true
  | _ => false

namespace X86_64

theorem _root_.VG.WP.inline_of_straight {c : Prog isa} (hc : c.isStraight = true) {s : State} {Q : State → Prop}
    (h : WP isa (.block c.straight) s Q) : WP isa c.inline s Q := by
  induction c generalizing s Q with
  | block l => exact h
  | seq a b iha ihb =>
    simp only [Code.isStraight, Bool.and_eq_true] at hc
    exact WP.seq (WP.mono (iha hc.1 (WP.block_append_iff.mp h)) fun _ h => ihb hc.2 h)
  | call _ b _ =>
    cases b with
    | block l => exact h
    | _ => cases hc
  | _ => cases hc

/-- What `c.straight` leaves, `c` leaves but for the bytes `hole` of its calls'
return addresses. -/
theorem WP.of_straight {c : Prog isa} (hf : c.isStraight = true) (hc : c.InlineOk = true) {s : State}
    (hs : Clear (hole (s.gpr .rsp)) s) {Q : State → Prop} (h : WP isa (.block c.straight) s Q) :
    WP isa c s fun s' => ∃ b hv u, s' = b.patch (hole (s.gpr .rsp)) hv u ∧ b.gpr .rsp = s.gpr .rsp ∧ Q b :=
  WP.of_inline hc hs (WP.inline_of_straight hf h)

/-- A patched memory differs in the patch alone. -/
theorem frame_overlay (H : Region) (hv m : Mem) : Frame [H] m (overlay H hv m) := by
  intro x hx
  have : ¬ H.Contains x 1 := hx H (List.mem_singleton_self _)
  simp only [overlay, this, ite_false]

end X86_64

/-- A block before other code, split. -/
theorem RelCT.block_seq {P Q : X86_64.State → X86_64.State → Prop} {l₁ l₂ : List X86_64.Instr} {c : Prog X86_64.isa}
    (h : RelCT X86_64.isa P (.seq (.block l₁) (.seq (.block l₂) c)) Q) :
    RelCT X86_64.isa P (.seq (.block (l₁ ++ l₂)) c) Q := by
  have run : ∀ {s s' t}, Exec X86_64.isa (.seq (.block (l₁ ++ l₂)) c) s t s' →
      Exec X86_64.isa (.seq (.block l₁) (.seq (.block l₂) c)) s t s' := fun h => by
    cases h with
    | seq h₁ h₂ =>
      cases Exec.block_append.mp h₁ with
      | seq a b => rw [List.append_assoc]; exact .seq a (.seq b h₂)
  exact fun s t ts tt s' t' hp es et => h s t ts tt s' t' hp (run es) (run et)

end VG
