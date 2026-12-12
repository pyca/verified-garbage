module

public import VerifiedGarbage.Proof.Sha3.AArch64.ViaS
public import VerifiedGarbage.Proof.Framework.AArch64.SelectGen
import VerifiedGarbage.Proof.Framework.AArch64.Syms

/-!
# Calls through selectors by the addresses in the caller's frame

The selector analogue of `Via` (`ViaS.lean`): code that calls the functions
`L` lists through their selectors, each of which loads the address from the
caller's frame (`ldr x16, [sp, #off]`), where `entryS` leaves it: `8 k` bytes
above the frame's base, for the `k`-th function of `L`, and `d` bytes more
under frames of `d` bytes (`slotSite`). The invariant is ViaS's (`SL`): the
frame holds the addresses, which code writes only through its writable
regions and below the stack pointer, so every code keeps it; with the
functions at addresses apart from the other candidates'. So code verified
against `k` is verified made so against `Contract.dS L k` (`Verified.viaSel`
of `slotSpec`, after `Verified.via` of the code itself).
-/

@[expose] public section

namespace VG.Proof.Sha3.AArch64

open VG VG.AArch64 VG.Impl.Select.AArch64

/-- The selector of a function called by its address in the caller's frame:
its symbol, for the offset it loads it from, and its functions. -/
structure SlotSel where
  name : Nat → String
  cands : List (String × Prog isa)

/-- The offset of `m`'s address under frames of `d` bytes. -/
def slotOff (L : List String) (d : Nat) (m : String) : Nat := d + 8 * L.idxOf m

/-- The call of `m` through its selector, at depth `d`, if `L` lists it and
its slot is in reach of `ldr`. -/
def slotSite (L : List String) (S : String → SlotSel) (d : Nat) (m : String) (b : Prog isa) :
    Option (Prog isa) :=
  if L.contains m ∧ slotOff L d m % 8 = 0 ∧ slotOff L d m < 32768 then
    some (selCall ((S m).name (slotOff L d m)) (.slot (slotOff L d m)) m (withBody m b (S m).cands))
  else none

/-- Where code calls through selectors by the addresses in the caller's frame. -/
def slotSpec (L : List String) (S : String → SlotSel) : SelSpec where
  site := slotSite L S
  push := pushBytes
  I d s := SL L d s ∧ ∀ m ∈ L, ∀ q ∈ (S m).cands, q.1 ≠ m → s.syms q.1 ≠ s.syms m
  K _ := True
  leak d m sp := [.addr (sp + BitVec.ofNat 64 (slotOff L d m))]

/-- Each function `L` lists is one of its selector's. -/
def SlotWf (L : List String) (S : String → SlotSel) : Prop :=
  ∀ m ∈ L, ∃ pre post b₀, (S m).cands = pre ++ (m, b₀) :: post ∧ ∀ q ∈ pre, q.1 ≠ m

theorem slotSpec_ok {L : List String} {S : String → SlotSel} (hw : SlotWf L S) : (slotSpec L S).Ok where
  K_seq _ := ⟨trivial, trivial⟩
  K_ite _ := ⟨trivial, trivial⟩
  K_loop _ := trivial
  K_call _ := trivial
  K_frame _ := trivial
  I_exec _ e hi := ⟨SL.exec e hi.1, by rw [Exec.syms e]; exact hi.2⟩
  I_withU _ hi := hi
  I_call hc hi := ⟨SL.call hc hi.1, by rw [call_syms hc]; exact hi.2⟩
  I_push hc hi := ⟨SL.push hc hi.1, by rw [push_syms hc]; exact hi.2⟩
  site_ok {d m b c'} hs := by
    simp only [slotSpec, slotSite] at hs
    split at hs
    · rename_i hc
      obtain ⟨hm, ho⟩ := hc
      cases hs
      have hm' : m ∈ L := by simpa using hm
      obtain ⟨pre, post, b₀, hcs, hp⟩ := hw m hm'
      refine ⟨_, _, pre, post, by rw [hcs, withBody_eq hp], hp, fun s ⟨hl, hd⟩ => ⟨fun q hq =>
        hd m hm' q (by rw [hcs]; exact List.mem_append_left _ hq) (hp q hq), ?_⟩⟩
      have hk : L[L.idxOf m]? = some m := by
        rw [List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem hm'), List.getElem_idxOf]
      obtain ⟨hin, hrd⟩ := SL.lookup (SL.call (call_callEntry s) hl) hk
      have := ldrSp_run (s := s.callEntry) ho hin
      rw [show slotOff L d m = d + 8 * L.idxOf m from rfl, hrd] at this
      exact this
    · cases hs

/-- **Code verified against `k` is verified made to call the functions `L`
lists through their selectors, by the addresses in the caller's frame**,
against `k` from states whose frame holds them (`Contract.dS`), at
addresses apart from their selectors' other functions'. -/
theorem Verified.viaSlot {L : List String} {S : String → SlotSel} {c : Prog isa} {k : Contract isa}
    (hw : SlotWf L S) (h : Verified target c k) (hc : VG.AArch64.Code.icallFree c = true) (hcI : Code.okI c = true)
    (hD : 16 * c.aarch64Depth + 8 * L.length ≤ 32768) (hsatS : ∃ s, (Contract.dS L k).pre s)
    (hpre : ∀ s u, k.pre s → k.pre (s.withU u))
    (hpost : ∀ s u s', k.post (s.withU u) s' → k.post s s')
    (hpub : ∀ s₁ s₂ u₁ u₂, k.pub s₁ s₂ → k.pub (s₁.withU u₁) (s₂.withU u₂))
    (hrefl : ∀ s u, k.pre s → k.pub (s.withU u) s)
    (hsat : ∃ s, (Contract.selG (slotSpec L S) (Contract.dS L k)).pre s) :
    Verified target (Code.viaSel (slotSite L S) pushBytes 0 c) (Contract.selG (slotSpec L S) (Contract.dS L k)) :=
  Verified.viaSel (P := slotSpec L S) (slotSpec_ok hw) (Verified.via h .refl hcI hD hsatS) hc trivial
    (fun _ u ⟨h₁, h₂, h₃⟩ => ⟨h₁, hpre _ u h₂, h₃⟩)
    (fun _ u _ hq => hpost _ u _ hq)
    (fun _ _ u₁ u₂ ⟨hp, hs, hy⟩ => ⟨hpub _ _ u₁ u₂ hp, hs, hy⟩)
    (fun _ u ⟨_, hp, _⟩ => ⟨hrefl _ u hp, rfl, fun _ _ => rfl⟩)
    (fun _ _ hp => hp.2.1) hsat

end VG.Proof.Sha3.AArch64
