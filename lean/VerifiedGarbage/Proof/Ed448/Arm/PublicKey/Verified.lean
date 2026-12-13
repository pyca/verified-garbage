module

public import VerifiedGarbage.Proof.Ed448.Arm.PublicKey.Base
public import VerifiedGarbage.Proof.Ed25519.Arm.Whole.CallCT
import VerifiedGarbage.Proof.Ed25519.Arm.Whole.WrapCT
import VerifiedGarbage.Proof.Ed25519.Arm.Whole.BlocksCT
public import VerifiedGarbage.Proof.Ed448.Arm.PublicKey.Hash
import VerifiedGarbage.Proof.Sha3.Arm.Stream.Absorb
import VerifiedGarbage.Proof.Sha3.Arm.Stream.Pad
import VerifiedGarbage.Proof.Ed25519.Arm.Whole.EntryCT
import VerifiedGarbage.Proof.Framework.Arm.Exec
public import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Sig
public import VerifiedGarbage.TCB.Registration
import VerifiedGarbage.Proof.Framework.Arm.StackScratchConsts

/-!
# Ed448 public-key derivation on ARMv7: constant time, and `Verified`

As Ed25519's on this target (`Proof/Ed25519/Arm/Scrub.lean`):
two runs from the same pointers and `sp` set up the same arguments for every
call (`setup_ct`), each callee is constant time under its own contract
(`call_ct`), and the blocks between the calls address memory only through
`sp`, `scratch` and the frame (`zero_ct`, `prune_ct`, `wipe_ct`).
`publicKey_verified` takes the reference comb's agreement with the
specification (`BaseCombOk`) as a hypothesis.
-/

@[expose] public section

namespace VG.Proof.Ed448.Arm.PublicKey

open VG VG.Arm VG.Impl.Ed448.Arm.PublicKey VG.Impl.Ed25519.Arm.Whole
open VG.Proof.Ed25519.Arm (Whole.rel_wp Whole.setup_ct Whole.callEx Whole.CallReady Whole.keepSym
  Whole.quiet_block_ct Whole.frame_store_ct
  Whole.block_cons_ct Whole.block_nil_ct Whole.zeroWords_ct Whole.wrap_ct Whole.base
  Whole.bodyRd Whole.bodyWr Whole.valid)
open VG.Proof.Ed448 (BaseCombOk)
open VG.Proof.Ed448.Arm (baseSlotLocal baseSlotR baseSlot_ok scalarBaseS_ok scalarBaseS_ct scalarBaseS_noFrames)
open VG.Proof.Arm (Contract.slot_pub)

variable {fv : Bool}

/-! ## Relational frame -/

abbrev Two (L : Lay) (g₁ g₂ : Reg → BitVec 32) (m₁ m₂ : Mem)
    (P : State → Prop) (a b : State) := (Ctx L g₁ m₁ a ∧ P a) ∧ (Ctx L g₂ m₂ b ∧ P b)

def Slots (L : Lay) (args : List (Reg × Value)) (stk : List Value) (s : State) :=
  (∀ p ∈ args, s.gpr p.1 = argValue L p.2) ∧ ∀ j (hj : j < stk.length), stackArg s j = argValue L (stk[j]'hj)

variable {L : Lay} {g₁ g₂ : Reg → BitVec 32} {m₁ m₂ : Mem}

theorem setup_ct (hL : L.Ok) (ha : Arguments L m₁) (hb : Arguments L m₂)
    (args : List (Reg × Value)) (stk : List Value)
    (hn : (args.map Prod.fst).Nodup) (hv : ∀ p ∈ args, Whole.valid p.2)
    (hi : ∀ p ∈ args, ∀ j d, p.2 = .caller j d → j < 3) (hr : ∀ p ∈ args, p.1 ∉ preserved)
    (hs : stk.length ≤ 6) (hvs : ∀ v ∈ stk, Whole.valid v)
    (his : ∀ v ∈ stk, ∀ j d, v = .caller j d → j < 3) :
    RelCT isa (Two L g₁ g₂ m₁ m₂ fun _ => True) (.block (setup args stk))
      (Two L g₁ g₂ m₁ m₂ (Slots L args stk)) := by
  refine Whole.rel_wp ((Whole.setup_ct args stk).mono
    (fun _ _ h => h.1.1.sp.trans h.2.1.sp.symm) (fun _ _ _ => trivial)) ?_ ?_
  · intro t ⟨hc, _⟩
    exact WP.mono (setup_ok hc hL ha hn hv hi hr hs hvs his) fun _ ⟨hc, _, hg, ht⟩ => ⟨hc, hg, ht⟩
  · intro t ⟨hc, _⟩
    exact WP.mono (setup_ok hc hL hb hn hv hi hr hs hvs his) fun _ ⟨hc, _, hg, ht⟩ => ⟨hc, hg, ht⟩

theorem call_ct {args : List (Reg × Value)} {stk : List Value} {k : Contract isa} {c : Prog isa} {name : String}
    (correct : ∀ s, k.pre s → ∃ tr s', Exec isa c s tr s' ∧ abiPreserved s s' ∧ k.post s s')
    (ct : ConstantTime isa k.pre k.pub c) (hn : c.noFrames = true)
    (ready : ∀ t, t.sp = L.E → Slots L args stk t → Whole.CallReady k L.E L.inputs L.outputs t)
    (kp : ∀ (a b : State) ar aw br bw, a.sp = b.sp →
      (∀ p ∈ args, a.callEntry.gpr p.1 = b.callEntry.gpr p.1) →
      (∀ j < stk.length, stackArg a j = stackArg b j) →
      k.pub (a.callEntry.withRegions ar aw) (b.callEntry.withRegions br bw))
    (hl : ∀ p ∈ args, p.1 ∉ linkRegs) :
    RelCT isa (Two L g₁ g₂ m₁ m₂ (Slots L args stk)) (.call name c)
      (Two L g₁ g₂ m₁ m₂ fun _ => True) := by
  refine Whole.rel_wp ?_ ?_ ?_
  · refine Whole.callEx correct ct fun a b h => ?_
    let ra := ready a h.1.1.sp h.1.2
    let rb := ready b h.2.1.sp h.2.2
    obtain ⟨ca, wa⟩ := ra.covers_state h.1.1
    obtain ⟨cb, wb⟩ := rb.covers_state h.2.1
    refine ⟨ra.reads, ra.writes, rb.reads, rb.writes, ra.pre, rb.pre,
      kp a b _ _ _ _ (h.1.1.sp.trans h.2.1.sp.symm) ?_ ?_, ca, wa, cb, wb⟩
    · intro p hp
      rw [State.callEntry_gpr _ (hl p hp), State.callEntry_gpr _ (hl p hp), h.1.2.1 p hp, h.2.2.1 p hp]
    · intro j hj
      exact (h.1.2.2 j hj).trans (h.2.2.2 j hj).symm
  · intro t ⟨hc, hs⟩
    exact WP.mono ((ready t hc.sp hs).wp hc correct hn) fun _ hu => ⟨hu, trivial⟩
  · intro t ⟨hc, hs⟩
    exact WP.mono ((ready t hc.sp hs).wp hc correct hn) fun _ hu => ⟨hu, trivial⟩

/-! ## The calls -/

section
variable {t : State}

def abs_ready (hL : L.Ok) (he : t.sp = L.E) (hs : Slots L absValues absStack t) :
    Whole.CallReady Proof.Sha3.absorbArm L.E L.inputs L.outputs t := by
  have h0 := hs.1 (.r0, .caller 2 0) (by simp [absValues])
  have h1 := hs.1 (.r1, .const 136) (by simp [absValues])
  have h2 := hs.1 (.r2, .const 0) (by simp [absValues])
  have h3 := hs.1 (.r3, .caller 1 0) (by simp [absValues])
  have a0 := hs.2 0 (by decide)
  have a1 := hs.2 1 (by decide)
  simp only [absStack, argValue, Lay.value, List.getElem_cons_zero, List.getElem_cons_succ,
    BitVec.add_zero] at h0 h1 h2 h3 a0 a1
  exact ⟨absRd L, kWr L, abs_pre hL he h0 h1 h2 h3 a0 a1, abs_covers L, kWr_writes L⟩

def pad_ready (hL : L.Ok) (he : t.sp = L.E) (hs : Slots L padValues padStack t) :
    Whole.CallReady Proof.Sha3.padArm L.E L.inputs L.outputs t := by
  have h0 := hs.1 (.r0, .caller 2 0) (by simp [padValues])
  have h1 := hs.1 (.r1, .const 136) (by simp [padValues])
  have h2 := hs.1 (.r2, .const 57) (by simp [padValues])
  have a0 := hs.2 0 (by decide)
  simp only [padStack, argValue, Lay.value, List.getElem_cons_zero, BitVec.add_zero] at h0 h1 h2 a0
  exact ⟨[kArgs L 4], kWr L, pad_pre hL he h0 h1 h2 a0, pad_covers L, kWr_writes L⟩

def sqz_ready (hL : L.Ok) (he : t.sp = L.E) (hs : Slots L sqzValues sqzStack t) :
    Whole.CallReady Proof.Sha3.squeezeArm L.E L.inputs L.outputs t := by
  have h0 := hs.1 (.r0, .caller 2 0) (by simp [sqzValues])
  have h1 := hs.1 (.r1, .const 136) (by simp [sqzValues])
  have h2 := hs.1 (.r2, .const 0) (by simp [sqzValues])
  have h3 := hs.1 (.r3, .frame HASH) (by simp [sqzValues])
  have a0 := hs.2 0 (by decide)
  have a1 := hs.2 1 (by decide)
  simp only [sqzStack, argValue, Lay.value, List.getElem_cons_zero, List.getElem_cons_succ,
    BitVec.add_zero] at h0 h1 h2 h3 a0 a1
  exact ⟨[kArgs L 8], sqzWr L, sqz_pre hL he h0 h1 h2 h3 a0 a1, sqz_covers L, sqz_writes L⟩

theorem base_args (hs : Slots L baseValues [] t) : BaseArgs L t := by
  have h0 := hs.1 (.r0, .caller 0 0) (by simp [baseValues])
  have h1 := hs.1 (.r1, .frame HASH) (by simp [baseValues])
  have h2 := hs.1 (.r2, .caller 2 0) (by simp [baseValues])
  simp only [argValue, Lay.value, BitVec.add_zero] at h0 h1 h2
  exact ⟨h0, h1, h2⟩

end

theorem abs_ct (hL : L.Ok) : RelCT isa (Two L g₁ g₂ m₁ m₂ (Slots L absValues absStack))
    (.call "vg_keccak_absorb_scratch" Impl.Sha3.Arm.Stream.absorb) (Two L g₁ g₂ m₁ m₂ fun _ => True) := by
  apply call_ct Proof.Sha3.Arm.Stream.Absorb.absorb_verified.1
    Proof.Sha3.Arm.Stream.Absorb.absorb_verified.2.1 absorb_noFrames (fun _ he h => abs_ready hL he h)
  · intro a b ar aw br bw hsp hg ht
    exact ⟨hsp, hg (.r0, .caller 2 0) (by simp [absValues]), hg (.r1, .const 136) (by simp [absValues]),
      hg (.r2, .const 0) (by simp [absValues]), hg (.r3, .caller 1 0) (by simp [absValues]),
      ht 0 (by decide), ht 1 (by decide)⟩
  · simp [absValues, linkRegs]

theorem pad_ct (hL : L.Ok) : RelCT isa (Two L g₁ g₂ m₁ m₂ (Slots L padValues padStack))
    (.call "vg_keccak_pad_scratch" Impl.Sha3.Arm.Stream.pad) (Two L g₁ g₂ m₁ m₂ fun _ => True) := by
  apply call_ct Proof.Sha3.Arm.Stream.Pad.pad_verified.1
    Proof.Sha3.Arm.Stream.Pad.pad_verified.2.1 pad_noFrames (fun _ he h => pad_ready hL he h)
  · intro a b ar aw br bw hsp hg ht
    exact ⟨hsp, hg (.r0, .caller 2 0) (by simp [padValues]), hg (.r1, .const 136) (by simp [padValues]),
      hg (.r2, .const 57) (by simp [padValues]), hg (.r3, .const 0x1f) (by simp [padValues]),
      ht 0 (by decide)⟩
  · simp [padValues, linkRegs]

theorem sqz_ct (hL : L.Ok) : RelCT isa (Two L g₁ g₂ m₁ m₂ (Slots L sqzValues sqzStack))
    (.call "vg_keccak_squeeze_scratch" Impl.Sha3.Arm.Stream.squeeze) (Two L g₁ g₂ m₁ m₂ fun _ => True) := by
  apply call_ct Proof.Sha3.Arm.Stream.Squeeze.squeeze_verified.1
    Proof.Sha3.Arm.Stream.Squeeze.squeeze_verified.2.1 squeeze_noFrames (fun _ he h => sqz_ready hL he h)
  · intro a b ar aw br bw hsp hg ht
    exact ⟨hsp, hg (.r0, .caller 2 0) (by simp [sqzValues]), hg (.r1, .const 136) (by simp [sqzValues]),
      hg (.r2, .const 0) (by simp [sqzValues]), hg (.r3, .frame HASH) (by simp [sqzValues]),
      ht 0 (by decide), ht 1 (by decide)⟩
  · simp [sqzValues, linkRegs]

/-- The multiplication's address in its slot of the frame, and the address `T`. -/
def SlotHeld (L : Lay) (fv : Bool) (T : BitVec 32) (t : State) : Prop :=
  t.mem.readW (State.addr L.E + BitVec.ofNat 64 Impl.Ed448.Arm.BASESLOT) 32 = t.syms (Impl.X448.Arm.mulName fv) ∧
    t.syms (Impl.X448.Arm.mulName fv) = T

theorem baseSlot_step (hL : L.Ok) {g : Reg → BitVec 32} {m : Mem} {T : BitVec 32} {t : State}
    (h : (Ctx L g m t ∧ Slots L baseValues [] t) ∧ t.syms (Impl.X448.Arm.mulName fv) = T) :
    WP isa (.block (Impl.Ed448.Arm.baseSlot fv)) t fun u =>
      Ctx L g m u ∧ Slots L baseValues [] u ∧ SlotHeld L fv T u :=
  WP.mono_syms (baseSlot_ok h.1.1 hL.top) fun u ⟨hu, _, hm, hg⟩ hyu => by
    refine ⟨hu, ⟨fun p hp => ?_, fun j hj => absurd hj (Nat.not_lt_zero _)⟩, hm, by rw [hyu]; exact h.2⟩
    have hr : p.1 ≠ .r3 ∧ p.1 ≠ .r12 := by
      simp only [baseValues, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;> decide
    rw [hg p.1 hr.1 hr.2]
    exact h.1.2.1 p hp

/-- The call of `vg_ed448_scalar_base`, the multiplication's address `T`
stored in the frame first. -/
theorem baseS_ct (hl : BaseCombOk) (hL : L.Ok) (T : BitVec 32) (hw₁ : Tbl L m₁) (hw₂ : Tbl L m₂) :
    RelCT isa (fun a b => (Two L g₁ g₂ m₁ m₂ (Slots L baseValues []) a b ∧
        a.syms (Impl.X448.Arm.mulName fv) = T ∧ b.syms (Impl.X448.Arm.mulName fv) = T) ∧
        a.syms VG.Impl.Ed448.Arm.combSym = L.T ∧ b.syms VG.Impl.Ed448.Arm.combSym = L.T)
      (.seq (.block (Impl.Ed448.Arm.baseSlot fv)) (.call "vg_ed448_scalar_base" (Impl.Ed448.Arm.scalarBaseSlot fv)))
      (Two L g₁ g₂ m₁ m₂ fun _ => True) := by
  have hb : RelCT isa (fun a b => a.sp = b.sp) (.block (Impl.Ed448.Arm.baseSlot fv)) (fun a b => a.sp = b.sp) :=
    VG.Proof.Ed25519.Arm.Whole.block_append_ct (xs := [.adrSym .r3 (Impl.X448.Arm.mulName fv)])
      (Whole.quiet_block_ct _ (fun i hi s => by rw [List.mem_singleton.mp hi]; rfl))
      (Whole.frame_store_ct Impl.Ed448.Arm.BASESLOT 0 .r3)
  have hm : RelCT isa (fun a b => ((Ctx L g₁ m₁ a ∧ Slots L baseValues [] a) ∧ a.syms (Impl.X448.Arm.mulName fv) = T) ∧
        ((Ctx L g₂ m₂ b ∧ Slots L baseValues [] b) ∧ b.syms (Impl.X448.Arm.mulName fv) = T))
      (.block (Impl.Ed448.Arm.baseSlot fv))
      (fun a b => (Ctx L g₁ m₁ a ∧ Slots L baseValues [] a ∧ SlotHeld L fv T a) ∧
        (Ctx L g₂ m₂ b ∧ Slots L baseValues [] b ∧ SlotHeld L fv T b)) :=
    Whole.rel_wp (hb.mono (fun _ _ h => h.1.1.1.sp.trans h.2.1.1.sp.symm) (fun _ _ _ => trivial))
      (fun _ h => baseSlot_step hL h) (fun _ h => baseSlot_step hL h)
  have get : ∀ {g : Reg → BitVec 32} {m : Mem} {a : State}, Tbl L m → a.syms VG.Impl.Ed448.Arm.combSym = L.T →
      Ctx L g m a ∧ Slots L baseValues [] a ∧ SlotHeld L fv T a →
      Whole.CallReady (baseSlotLocal fv) L.E L.inputs L.outputs a := fun hw hy ⟨ca, sa, sla⟩ =>
    ⟨_, _, baseS_pre hL ca (base_args sa) sla.1 hy (Ctx.tbl ca hL hw), baseS_covers L, base_writes L⟩
  have hc : RelCT isa (fun a b => ((Ctx L g₁ m₁ a ∧ Slots L baseValues [] a ∧ SlotHeld L fv T a) ∧
        a.syms VG.Impl.Ed448.Arm.combSym = L.T) ∧ ((Ctx L g₂ m₂ b ∧ Slots L baseValues [] b ∧ SlotHeld L fv T b) ∧
        b.syms VG.Impl.Ed448.Arm.combSym = L.T))
      (.call "vg_ed448_scalar_base" (Impl.Ed448.Arm.scalarBaseSlot fv)) (Two L g₁ g₂ m₁ m₂ fun _ => True) := by
    refine Whole.rel_wp ?_ (fun t h => WP.mono ((get hw₁ h.2 h.1).wp h.1.1 (scalarBaseS_ok hl)
      scalarBaseS_noFrames) fun _ hu => ⟨hu, trivial⟩) (fun t h => WP.mono ((get hw₂ h.2 h.1).wp h.1.1
      (scalarBaseS_ok hl) scalarBaseS_noFrames) fun _ hu => ⟨hu, trivial⟩)
    refine Whole.callEx (scalarBaseS_ok hl) (scalarBaseS_ct hl) fun a b h => ?_
    obtain ⟨⟨⟨ca, sa, sla⟩, ya⟩, ⟨⟨cb, sb, slb⟩, yb⟩⟩ := h
    have ea := base_args sa
    have eb := base_args sb
    obtain ⟨cva, wa⟩ := Whole.CallReady.covers_state ca
      (⟨[⟨hq L, 57⟩, L.TB] ++ [baseSlotR L.E], L.outputs, baseS_pre hL ca ea sla.1 ya (Ctx.tbl ca hL hw₁),
        baseS_covers L, base_writes L⟩ : Whole.CallReady (baseSlotLocal fv) L.E L.inputs L.outputs a)
    obtain ⟨cvb, wb⟩ := Whole.CallReady.covers_state cb
      (⟨[⟨hq L, 57⟩, L.TB] ++ [baseSlotR L.E], L.outputs, baseS_pre hL cb eb slb.1 yb (Ctx.tbl cb hL hw₂),
        baseS_covers L, base_writes L⟩ : Whole.CallReady (baseSlotLocal fv) L.E L.inputs L.outputs b)
    refine ⟨_, _, _, _, baseS_pre hL ca ea sla.1 ya (Ctx.tbl ca hL hw₁), baseS_pre hL cb eb slb.1 yb (Ctx.tbl cb hL hw₂),
      Contract.slot_pub (k := VG.Proof.Ed448.Arm.scalarBaseLocal) (rd := [⟨hq L, 57⟩, L.TB]) (wr := L.outputs)
        (rd' := [⟨hq L, 57⟩, L.TB]) (wr' := L.outputs) (r := baseSlotR L.E) (r' := baseSlotR L.E)
        ⟨?_, ?_, ?_, ?_, ?_⟩ ?_, cva, wa, cvb, wb⟩
    · show a.callEntry.gpr .r0 = b.callEntry.gpr .r0
      rw [State.callEntry_gpr _ (by decide), State.callEntry_gpr _ (by decide), ea.1, eb.1]
    · show a.callEntry.gpr .r1 = b.callEntry.gpr .r1
      rw [State.callEntry_gpr _ (by decide), State.callEntry_gpr _ (by decide), ea.2.1, eb.2.1]
    · show a.callEntry.gpr .r2 = b.callEntry.gpr .r2
      rw [State.callEntry_gpr _ (by decide), State.callEntry_gpr _ (by decide), ea.2.2, eb.2.2]
    · show a.callEntry.sp = b.callEntry.sp
      rw [State.callEntry_sp, State.callEntry_sp, ca.sp, cb.sp]
    · show a.callEntry.syms _ = b.callEntry.syms _
      rw [VG.Proof.Arm.call_syms (call_callEntry a), VG.Proof.Arm.call_syms (call_callEntry b), ya, yb]
    · show a.callEntry.syms _ = b.callEntry.syms _
      rw [VG.Proof.Arm.call_syms (call_callEntry a), VG.Proof.Arm.call_syms (call_callEntry b), sla.2, slb.2]
  exact RelCT.seq ((Whole.keepSym VG.Impl.Ed448.Arm.combSym L.T hm).mono
    (fun _ _ h => ⟨⟨⟨h.1.1.1, h.1.2.1⟩, ⟨h.1.1.2, h.1.2.2⟩⟩, h.2⟩)
    (fun _ _ h => ⟨⟨h.1.1, h.2.1⟩, ⟨h.1.2, h.2.2⟩⟩)) hc

/-! ## The blocks -/

/-- Stores through `r0`, which they leave alone. -/
theorem stores_ct (ks : List Nat) :
    RelCT isa (fun a b => a.gpr .r0 = b.gpr .r0) (.block (ks.map fun k => Instr.str .r1 .r0 (4 * k)))
      (fun a b => a.gpr .r0 = b.gpr .r0) := by
  induction ks with
  | nil => exact Whole.block_nil_ct
  | cons k ks ih =>
    refine Whole.block_cons_ct (fun a b a' b' hp ea eb => ⟨by simp only [addrs, hp], ?_⟩) ih
    rw [exec_gpr (by simp [clobbers, dstOf]) ea, exec_gpr (by simp [clobbers, dstOf]) eb, hp]

theorem zero_ct (hL : L.Ok) : RelCT isa (Two L g₁ g₂ m₁ m₂ (Slots L zeroValues []))
    (.block zeroStores) (Two L g₁ g₂ m₁ m₂ fun _ => True) := by
  have r0 : ∀ {s : State}, Slots L zeroValues [] s → s.gpr .r0 = L.scr := fun hs => by
    have h := hs.1 (.r0, .caller 2 0) (by simp [zeroValues])
    simpa only [argValue, Lay.value, BitVec.add_zero] using h
  have r1 : ∀ {s : State}, Slots L zeroValues [] s → s.gpr .r1 = 0 := fun hs => by
    have h := hs.1 (.r1, .const 0) (by simp [zeroValues])
    exact h
  refine Whole.rel_wp ((stores_ct (List.range 50)).mono
    (fun _ _ h => (r0 h.1.2).trans (r0 h.2.2).symm) (fun _ _ _ => trivial)) ?_ ?_
  · intro t ⟨hc, hs⟩
    exact WP.mono (zeroStores_step hc hL (r0 hs) (r1 hs)) fun _ ⟨hu, _⟩ => ⟨hu, trivial⟩
  · intro t ⟨hc, hs⟩
    exact WP.mono (zeroStores_step hc hL (r0 hs) (r1 hs)) fun _ ⟨hu, _⟩ => ⟨hu, trivial⟩

/-- Instructions that address memory only through `r12`, and leave it alone. -/
theorem r12_ct (is : List Instr) (hd : ∀ i ∈ is, clobbers i .r12 = false)
    (ha : ∀ i ∈ is, ∀ a b : State, a.gpr .r12 = b.gpr .r12 → addrs i a = addrs i b) :
    RelCT isa (fun a b => a.sp = b.sp ∧ a.gpr .r12 = b.gpr .r12) (.block is)
      (fun a b => a.sp = b.sp ∧ a.gpr .r12 = b.gpr .r12) := by
  induction is with
  | nil => exact Whole.block_nil_ct
  | cons i is ih =>
    refine Whole.block_cons_ct (fun a b a' b' hp ea eb => ⟨ha i List.mem_cons_self a b hp.2,
      (exec_sp ea).trans (hp.1.trans (exec_sp eb).symm), ?_⟩)
      (ih (fun j hj => hd j (List.mem_cons_of_mem _ hj)) (fun j hj => ha j (List.mem_cons_of_mem _ hj)))
    rw [exec_gpr (hd i List.mem_cons_self) ea, exec_gpr (hd i List.mem_cons_self) eb, hp.2]

theorem prune_sp_ct : RelCT isa (fun a b => a.sp = b.sp) prune (fun a b => a.sp = b.sp) := by
  unfold prune
  refine RelCT.seq (M := isa) (R := fun a b => a.sp = b.sp ∧ a.gpr .r12 = b.gpr .r12) ?_
    ((r12_ct pruneOps (by decide) ?_).mono (fun _ _ h => h) (fun _ _ h => h.1))
  · refine Whole.block_cons_ct (fun a b a' b' hp ea eb => ?_) Whole.block_nil_ct
    simp only [exec, HASH, show 24 < 256 from by decide, ite_true, Option.some.injEq] at ea eb
    subst a' b'
    exact ⟨rfl, hp, congrArg (· + BitVec.ofNat 32 24) hp⟩
  · intro i hi a b h
    simp only [pruneOps, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [addrs, h]

theorem prune_ct (hL : L.Ok) : RelCT isa (Two L g₁ g₂ m₁ m₂ fun _ => True) prune
    (Two L g₁ g₂ m₁ m₂ fun _ => True) := by
  refine Whole.rel_wp (prune_sp_ct.mono (fun _ _ h => h.1.1.sp.trans h.2.1.sp.symm)
    (fun _ _ _ => trivial)) ?_ ?_
  · intro t ⟨hc, _⟩
    exact WP.mono (prune_step hc hL) fun _ ⟨hu, _⟩ => ⟨hu, trivial⟩
  · intro t ⟨hc, _⟩
    exact WP.mono (prune_step hc hL) fun _ ⟨hu, _⟩ => ⟨hu, trivial⟩

theorem wipe_ct (hL : L.Ok) : RelCT isa (Two L g₁ g₂ m₁ m₂ fun _ => True) (.block wipe)
    (Two L g₁ g₂ m₁ m₂ fun _ => True) := by
  refine Whole.rel_wp ((Whole.zeroWords_ct 6 56).mono
    (fun _ _ h => h.1.1.sp.trans h.2.1.sp.symm) (fun _ _ _ => trivial)) ?_ ?_
  · intro t ⟨hc, _⟩; exact WP.mono (wipe_step hc hL) fun _ ⟨hu, _⟩ => ⟨hu, trivial⟩
  · intro t ⟨hc, _⟩; exact WP.mono (wipe_step hc hL) fun _ ⟨hu, _⟩ => ⟨hu, trivial⟩

/-! ## The whole function -/

theorem body_ct (hl : BaseCombOk) (hL : L.Ok) (ha : Arguments L m₁) (hb : Arguments L m₂) (T : BitVec 32)
    (hw₁ : Tbl L m₁) (hw₂ : Tbl L m₂) :
    RelCT isa (fun a b => (Two L g₁ g₂ m₁ m₂ (fun _ => True) a b ∧
      a.syms (Impl.X448.Arm.mulName fv) = T ∧ b.syms (Impl.X448.Arm.mulName fv) = T) ∧
      a.syms VG.Impl.Ed448.Arm.combSym = L.T ∧ b.syms VG.Impl.Ed448.Arm.combSym = L.T)
      (body fv) (Two L g₁ g₂ m₁ m₂ fun _ => True) := by
  have z := setup_ct (g₁ := g₁) (g₂ := g₂) hL ha hb zeroValues []
    (by decide) (by simp [zeroValues, Whole.valid]) (by simp [zeroValues])
    (by simp [zeroValues, preserved]) (by decide) (by simp) (by simp)
  have a := setup_ct (g₁ := g₁) (g₂ := g₂) hL ha hb absValues absStack
    (by decide) (by simp [absValues, Whole.valid]) (by simp [absValues])
    (by simp [absValues, preserved]) (by decide) (by simp [absStack, Whole.valid, KSCR])
    (by simp [absStack])
  have p := setup_ct (g₁ := g₁) (g₂ := g₂) hL ha hb padValues padStack
    (by decide) (by simp [padValues, Whole.valid]) (by simp [padValues])
    (by simp [padValues, preserved]) (by decide) (by simp [padStack, Whole.valid, KSCR])
    (by simp [padStack])
  have q := setup_ct (g₁ := g₁) (g₂ := g₂) hL ha hb sqzValues sqzStack
    (by decide) (by simp [sqzValues, Whole.valid, HASH]) (by simp [sqzValues])
    (by simp [sqzValues, preserved]) (by decide) (by simp [sqzStack, Whole.valid, KSCR])
    (by simp [sqzStack])
  have b := setup_ct (g₁ := g₁) (g₂ := g₂) hL ha hb baseValues []
    (by decide) (by simp [baseValues, Whole.valid, HASH]) (by simp [baseValues])
    (by simp [baseValues, preserved]) (by decide) (by simp) (by simp)
  let n := Impl.X448.Arm.mulName fv
  let c := VG.Impl.Ed448.Arm.combSym
  exact (Whole.keepSym c L.T (Whole.keepSym n T ((z.seq (zero_ct hL)).seq ((a.seq (abs_ct hL)).seq
    ((p.seq (pad_ct hL)).seq (q.seq (sqz_ct hL))))))).seq ((Whole.keepSym c L.T (Whole.keepSym n T (prune_ct hL))).seq
    (((Whole.keepSym c L.T (Whole.keepSym n T b)).seq (baseS_ct hl hL T hw₁ hw₂)).seq (wipe_ct hL)))

/-- `pkLocal`'s public relation, and the same field multiplication's
address, which `vg_ed448_scalar_base` calls by it. -/
def pkPub (fv : Bool) (s t : State) : Prop :=
  pkLocal.pub s t ∧ s.syms (Impl.X448.Arm.mulName fv) = t.syms (Impl.X448.Arm.mulName fv)

/-- `pkLocal`, for runs with the same multiplication's address. -/
def pkLocalF (fv : Bool) : Contract isa := { pkLocal with pub := pkPub fv }

theorem lay_eq {s t : State} (hp : pkLocal.pub s t) : lay s = lay t := by
  obtain ⟨sp, h0, h1, h2, hy⟩ := hp
  simp only [lay, Whole.base, sp, h0, h1, h2, hy]

theorem publicKey_ct (hl : BaseCombOk) : ConstantTime isa pkLocal.pre (pkPub fv) (code fv) := by
  refine Whole.wrap_ct (by decide : 3 ≤ 6) (fun _ _ hp => hp.1.1)
    (fun _ hs => entry_below hs) ?_ (by intro s hs j hj h4; omega) ?_ ?_
  · intro s _
    simp only [Nat.reduceSub, Nat.mul_zero, Nat.add_zero]
    exact Nat.le_of_lt s.sp.isLt
  · intro s hs p hp
    exact WP.mono (body_ok hl (entry_ctx hs hp) (lay_ok hs) (entry_args (entry_below hs) hp) (entry_tbl hs hp)
      (congrFun hp.step.syms _)) fun _ _ => trivial
  · intro s t hs ht ⟨hp, hy⟩
    rintro a b ta tb a' b' ⟨p, q, hpa, hqb, rfl, rfl⟩ ea eb
    have he := lay_eq hp
    have hq : Ctx (lay s) t.gpr q.mem (q.withRegions (Whole.bodyRd t) (Whole.bodyWr t)) :=
      he ▸ entry_ctx ht hqb
    have hqa : Arguments (lay s) q.mem := he ▸ entry_args (entry_below ht) hqb
    have hqw : Tbl (lay s) q.mem := he ▸ entry_tbl ht hqb
    exact ⟨(body_ct hl (lay_ok hs) (entry_args (entry_below hs) hpa) hqa (s.syms (Impl.X448.Arm.mulName fv))
      (entry_tbl hs hpa) hqw
      _ _ _ _ _ _ ⟨⟨⟨⟨entry_ctx hs hpa, trivial⟩, ⟨hq, trivial⟩⟩, by show p.syms _ = _; rw [hpa.step.syms]; rfl,
        by show q.syms _ = _; rw [hqb.step.syms, hy]; rfl⟩, congrFun hpa.step.syms _,
        (congrFun hqb.step.syms _).trans hp.2.2.2.2.symm⟩ ea eb).1, trivial⟩

/-- The contract, the comb's table at its static's address. -/
abbrev pkSpecC : Contract isa := Spec.Ed448.publicKeyContract (Arm.abi.withConsts VG.Impl.Ed448.Arm.combConsts) 280

theorem pk_pre {s : State} (h : pkSpecC.pre s) : pkLocal.pre s := by
  have hp : (Spec.Ed448.publicKeyContract Arm.abi 280).pre (stripConsts VG.Impl.Ed448.Arm.combConsts s) ∧
      ConstsOk VG.Impl.Ed448.Arm.combConsts 280 s := pre_consts.mp h
  have h1 := hp.1
  sig_pre [Spec.Ed448.publicKeyContract, Spec.Ed448.publicKeySig, Spec.Ed448.scratchWords, Arm.abi, Arm.argRegs,
    Arm.reduceClassify, Arm.Loc.val, Arm.State.addr, stackBelow] at h1
  obtain ⟨hb, _, rd, wr, os, oc, sc, ko, ks, kc, no, ns, nc⟩ := h1
  have hk := hp.2
  have mem : (VG.Impl.Ed448.Arm.combSym, VG.Impl.Ed448.Arm.combWords) ∈ VG.Impl.Ed448.Arm.combConsts :=
    List.mem_singleton_self _
  have fit := hk.fit mem
  rw [combWords_length] at fit
  have ht := hk.2.2.1 _ (by rw [combConsts_regs]; exact List.mem_singleton_self _)
  refine ⟨?_, wr, os, oc, sc, ko, ks, kc, no, ns, nc, hb, fit, fun j hj => ?_,
    ht.2.1 _ (by rw [wr]; exact List.mem_cons_self),
    ht.2.1 _ (by rw [wr]; exact List.mem_cons_of_mem _ List.mem_cons_self),
    ht.2.2 _ (by simp [Arm.abi, stackBelow])⟩
  · have e1 := hk.1
    rw [combConsts_regs] at e1
    have hl : VG.Impl.Ed448.Arm.combConsts.length = 1 := rfl
    rw [hl] at e1
    rw [← List.take_append_drop (s.rd.length - 1) s.rd, e1, rd, List.singleton_append]
    rfl
  · have hw := hk.2.1 _ mem j (by rw [combWords_length]; exact hj)
    dsimp only at hw
    rw [combWords_getD hj] at hw
    exact hw

def satState : State where
  gpr r := match r with | .r0 => 0x1000 | .r1 => 0x2000 | .r2 => 0x4000 | _ => 0
  sp := 0x9000
  n := false
  z := false
  c := false
  v := false
  mem := combSatMem
  rd := [⟨0x2000, 57⟩, ⟨0x100000, 1792⟩]
  wr := [⟨0x1000, 57⟩, ⟨0x4000, 8192⟩]
  syms _ := 0x100000

theorem pk_sat : pkSpecC.pre satState := by
  have held := combSatMem_held
  generalize eqs : satState = s
  sig_pre [Spec.Ed448.publicKeyContract, Spec.Ed448.publicKeySig, Spec.Ed448.scratchWords, Arm.abi, Arm.argRegs,
    Arm.reduceClassify, Arm.Loc.val, Arm.State.addr, combConsts_eq, Abi.withConsts,
    Abi.constRegions, Abi.constsHeld, stackBelow]
  subst s
  rw [combWords_length] at held ⊢
  refine ⟨by decide, by decide, by decide, held, by decide, ?_, Region.disjoint_of_sep (by decide), by decide,
    by decide, by decide, Region.disjoint_of_sep (by decide), Region.disjoint_of_sep (by decide),
    Region.disjoint_of_sep (by decide), Region.disjoint_of_sep (by decide), Region.disjoint_of_sep (by decide),
    Region.disjoint_of_sep (by decide), by decide, by decide, by decide⟩
  intro r hr
  change r ∈ [⟨0x1000, 57⟩, ⟨0x4000, 8192⟩] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl <;> exact Region.disjoint_of_sep (by decide)

theorem pk_implies : pkLocal.Implies pkSpecC where
  pre _ h := pk_pre h
  post := by
    intro s s' _ h
    sig_post [Spec.Ed448.publicKeyContract, Spec.Ed448.publicKeySig, Spec.Ed448.scratchWords, Arm.abi,
      Arm.argRegs, Arm.reduceClassify, Arm.Loc.val, Arm.State.addr, combConsts_eq, Abi.withConsts]
    exact h
  pub s₁ s₂ _ _ h := by
    sig_pub [Spec.Ed448.publicKeyContract, Spec.Ed448.publicKeySig, Spec.Ed448.scratchWords, Arm.abi,
      Arm.argRegs, Arm.reduceClassify, Arm.Loc.val, Arm.State.addr, combConsts_eq, Abi.withConsts] at h
    obtain ⟨hsp, hsy, h0, h1, h2⟩ := h
    exact ⟨hsp, h0, h1, h2, hsy⟩
  sat := ⟨satState, pk_sat⟩

theorem pk_implies_fns :
    (pkLocalF fv).Implies (Spec.Ed448.publicKeyContract
      ((Arm.abi.withConsts VG.Impl.Ed448.Arm.combConsts).withFns [Impl.X448.Arm.mulName fv]) 280) where
  pre := pk_implies.pre
  post := pk_implies.post
  pub s t hs ht h := by
    sig_pub [Spec.Ed448.publicKeyContract, Spec.Ed448.publicKeySig, Abi.withFns, combConsts_eq,
      Abi.withConsts, Spec.Ed448.scratchWords, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val,
      Arm.State.addr] at h
    obtain ⟨sp, sc, sm, h0, h1, h2⟩ := h
    exact ⟨⟨sp, h0, h1, h2, sc⟩, sm⟩
  sat := pk_implies.sat

/-- `vg_ed448_public_key` on ARMv7, given the reference comb's agreement
with the specification, whose multiplication's address is public. -/
theorem publicKey_verified (hl : BaseCombOk) :
    Verified Arm.target (code fv) (Spec.Ed448.publicKeyContract
      ((Arm.abi.withConsts VG.Impl.Ed448.Arm.combConsts).withFns [Impl.X448.Arm.mulName fv]) 280) := by
  have hk := pk_implies_fns (fv := fv)
  refine Verified.of_correct ?_ ?_ hk
  · intro s h; exact publicKey_ok hl h
  · exact publicKey_ct hl

end VG.Proof.Ed448.Arm.PublicKey
