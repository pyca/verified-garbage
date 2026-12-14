module

public import VerifiedGarbage.Proof.Dsa.X86.ShapeCall
public import VerifiedGarbage.Proof.Dsa.X86.CallTiming
public import VerifiedGarbage.Proof.Dsa.X86.OutputFrame
public import VerifiedGarbage.Proof.Framework.X86.Spill
public import VerifiedGarbage.Impl.Dsa.X86.Entry
public import VerifiedGarbage.Proof.Dsa.X86.SignLayout
public import VerifiedGarbage.Proof.Dsa.X86.ABIResources
public import VerifiedGarbage.Proof.Dsa.X86.Installed
import VerifiedGarbage.Proof.Dsa.X86.InstalledInputs
import VerifiedGarbage.Proof.Dsa.X86.SavedFrame
import VerifiedGarbage.Proof.Dsa.X86.LocalOperand
import VerifiedGarbage.Proof.Framework.X86.CallBody
import VerifiedGarbage.Proof.Framework.X86.RegUpd
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Dsa.X86.Layout
import VerifiedGarbage.Proof.Dsa.X86.TimingBlocks

/-! # Calls whose bodies call the arithmetic helpers

`Prevalidated.scalars`, `PrevalidatedSign.start` and `PrevalidatedSign.finish`
are calls whose bodies run stages that call `Pow.call`, `Arith.mulCall` and
`Arith.reduceCall`, from `esp - 4`. Those stages need 108 bytes below their
`esp` (`Pow.Room`, `callStack`), so the caller of such a call needs 112
(`Room4`), with its buffers apart from all of them (`DeepBuffer`); what it
writes outside the working space is within them (`StackOuts4`,
`Execution4`). -/

@[expose] public section
namespace VG.Proof.Dsa.X86
open VG VG.X86 VG.Proof.Mont VG.Proof.Mont.X86 VG.Proof.Mont.X86.Dynamic
open VG.Impl.Mont.X86.Dynamic VG.Impl.Dsa.Layout VG.Impl.Dsa.X86

/-- The 112 bytes below `sp`: a call's return address, and the 108 bytes
below it that the helpers its body calls use. -/
abbrev deepStack (sp : BitVec 32) : Region := below sp 112

/-- `Pow.Room` for a call's body: 112 bytes below `sp`, apart from the working space. -/
def Room4 (sp : BitVec 32) (base : Addr) (size : Nat) : Prop :=
  112 ≤ sp.toNat ∧ (sp.toNat ≤ base.toNat ∨ base.toNat + size + 112 ≤ sp.toNat)

theorem Room4.room {sp : BitVec 32} {base : Addr} {size : Nat} (h : Room4 sp base size) :
    Pow.Room sp base size := by
  obtain ⟨h₁, h₂⟩ := h
  exact ⟨by omega, by omega⟩

theorem Room4.inner {sp : BitVec 32} {base : Addr} {size : Nat} (h : Room4 sp base size) :
    Pow.Room (sp - 4) base size := by
  obtain ⟨h₁, h₂⟩ := h
  have e : (sp - 4).toNat = sp.toNat - 4 := VG.X86.sub_toNat (by omega)
  refine ⟨?_, ?_⟩ <;> rw [e] <;> omega

theorem callStack_deep {sp : BitVec 32} (h : 112 ≤ sp.toNat) : Region.Sub (callStack sp) (deepStack sp) :=
  VG.X86.below_sub (a := 108) (by decide) h

theorem callStack_inner_deep {sp : BitVec 32} (h : 112 ≤ sp.toNat) :
    Region.Sub (callStack (sp - 4)) (deepStack sp) :=
  VG.X86.below_inner (a := 108) (k := 4) (by decide) h

theorem ret_deep {sp : BitVec 32} (h : 112 ≤ sp.toNat) : Region.Sub (below sp 4) (deepStack sp) :=
  VG.X86.below_sub (by decide) h

/-- The bytes below `sp` that a caller of a call uses lie past its working space. -/
theorem zone4_ofs {sp : BitVec 32} {base : Addr} {size k : Nat}
    (H : Room4 sp base size) (hn : base.toNat + size ≤ 2 ^ 32) (hk : k ≤ 112)
    {x : Addr} (hx : (below sp k).Contains x 1) : size ≤ ofs base x := by
  obtain ⟨h32, hz⟩ := H
  have hsp := sp.isLt
  simp only [Region.Contains] at hx
  simp only [ofs]
  have e : ((sp - BitVec.ofNat 32 k).setWidth 64).toNat = sp.toNat - k := by
    rw [BitVec.toNat_setWidth, VG.X86.sub_toNat (by omega_using [hk, h32])]
    exact Nat.mod_eq_of_lt (by omega_using [])
  generalize ((sp - BitVec.ofNat 32 k).setWidth 64) = z at hx e
  bv_omega

/-- A return address the call stores at `sp - 4` is past the 108 bytes its body's helpers use. -/
theorem ret_inner {sp : BitVec 32} (h : 112 ≤ sp.toNat) {i : Nat} (hi : i < 4) :
    ¬ (callStack (sp - 4)).Contains ((sp - 4).setWidth 64 + BitVec.ofNat 64 i) 1 := by
  have e : (sp - 4).toNat = sp.toNat - 4 := VG.X86.sub_toNat (by omega)
  have e2 : (sp - 4 - 108#32).toNat = sp.toNat - 112 := by
    rw [VG.X86.sub_toNat (by rw [e]; omega), e]; omega
  have hsp := sp.isLt
  simp only [Region.Contains, callStack]
  intro hc
  have h1 : ((sp - 4).setWidth 64).toNat = sp.toNat - 4 := by
    rw [BitVec.toNat_setWidth, e]; exact Nat.mod_eq_of_lt (by omega)
  have h2 : ((sp - 4 - 108#32).setWidth 64).toNat = sp.toNat - 112 := by
    rw [BitVec.toNat_setWidth, e2]; exact Nat.mod_eq_of_lt (by omega)
  generalize (sp - 4).setWidth 64 = a at hc h1
  generalize (sp - 4 - 108#32).setWidth 64 = b at hc h2
  bv_omega

/-- A buffer of the caller apart from all 112 bytes below its `esp`. -/
def DeepBuffer (s : State) (base : Addr) (p : Pointer) (len : Nat) : Prop :=
  Region.Disjoint ⟨(pointerValue base s p).setWidth 64, len⟩ (deepStack (s.gpr .esp))

/-! ## Frames over 112 bytes of stack -/

def StackOuts4 (base : Addr) (sp : BitVec 32) (rs : List (Nat × Nat)) (m m' : Mem) : Prop :=
  ∀ x, (∀ r ∈ rs, ofs base x < r.1 ∨ r.1 + r.2 ≤ ofs base x) →
    (ofs base x < usedBytes ∨ ¬ (deepStack sp).Contains x 1) → m' x = m x

theorem StackOuts.deep {base : Addr} {sp : BitVec 32} {rs : List (Nat × Nat)} {m m' : Mem}
    (O : StackOuts base sp rs m m') (h : 112 ≤ sp.toNat) : StackOuts4 base sp rs m m' :=
  fun x hx hs => O x hx (hs.imp id fun h' c => h' (callStack_deep h x c))

theorem StackOuts.deepInner {base : Addr} {sp : BitVec 32} {rs : List (Nat × Nat)} {m m' : Mem}
    (O : StackOuts base (sp - 4) rs m m') (h : 112 ≤ sp.toNat) : StackOuts4 base sp rs m m' :=
  fun x hx hs => O x hx (hs.imp id fun h' c => h' (callStack_inner_deep h x c))

namespace StackOuts4

theorem trans {base sp rs m₁ m₂ m₃} (A : StackOuts4 base sp rs m₁ m₂)
    (B : StackOuts4 base sp rs m₂ m₃) : StackOuts4 base sp rs m₁ m₃ :=
  fun x h hs => (B x h hs).trans (A x h hs)

theorem workspace {base sp rs m m'} (O : StackOuts4 base sp rs m m') :
    Outs base (rs ++ [(usedBytes, 2 ^ 64 - usedBytes)]) m m' := by
  intro x hx
  apply O x (fun r hr => hx r (List.mem_append_left _ hr))
  have H := hx (usedBytes, 2 ^ 64 - usedBytes) (List.mem_append_right _ (List.mem_singleton_self _))
  have B : ofs base x < 2 ^ 64 := (x - base).isLt
  exact .inl (by change ofs base x < 15712 ∨ 18446744073709551616 ≤ ofs base x at H; change ofs base x < 15712; omega_using [B, H])

theorem val32 {base sp rs m m'} (O : StackOuts4 base sp rs m m') {d k : Nat}
    (H : ∀ r ∈ rs, d + 4 * k ≤ r.1 ∨ r.1 + r.2 ≤ d) (hb : d + 4 * k ≤ usedBytes) :
    VG.Proof.Mont.val32 m' base d k = VG.Proof.Mont.val32 m base d k := by
  apply O.workspace.val32
  · intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · exact H r hr
    · rw [List.mem_singleton.mp hr]; exact .inl hb
  · change d + 4 * k ≤ 15712 at hb
    omega_using [hb]

end StackOuts4

theorem runFrame4_field {s t : State} {base : Addr}
    (O : StackOuts4 base (s.gpr .esp) runRanges s.mem t.mem) {f : Field} (hf : f ≠ .mask) :
    t.mem.readW (off base (Layout.field f)) 32 = s.mem.readW (off base (Layout.field f)) 32 := by
  have lo := (VG.Proof.Dsa.X86.Layout.field_bounds f).1
  have hi : Layout.field f + 4 ≤ 8244 := by cases f <;> simp_all [Layout.field]
  apply BitVec.eq_of_toNat_eq
  have H : val32 t.mem base (Layout.field f) 1 = val32 s.mem base (Layout.field f) 1 := by
    apply O.val32
    · intro pair hp
      simp only [runRanges, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · change Layout.field f + 4 ≤ 0 ∨ 7048 ≤ Layout.field f
        omega_using [lo]
      · change Layout.field f + 4 ≤ 8244 ∨ 8248 ≤ Layout.field f
        omega_using [hi]
      · change Layout.field f + 4 ≤ 14720 ∨ 15712 ≤ Layout.field f
        omega_using [hi]
    · change _ ≤ 15712; omega_using [hi]
  simpa only [val32, Nat.mul_zero, Nat.add_zero] using H

theorem runFrame4_pointer {s t : State} {base : Addr} {rs : List Reg} {p : Pointer}
    (O : StackOuts4 base (s.gpr .esp) runRanges s.mem t.mem) (K : Keeps rs s t) (hdi : .edi ∉ rs)
    (hp : StablePointer p) : pointerValue base t p = pointerValue base s p := by
  cases p with
  | input f => exact runFrame4_field O hp
  | «local» offset => simp only [pointerValue, K.1 _ hdi]
  | signatureS =>
    simp only [pointerValue, runFrame4_field O (f := .signature) (by decide),
      runFrame4_field O (f := .qLen) (by decide)]

theorem runFrame4_bytes {s t : State} {base p : Addr} {size len : Nat}
    (O : StackOuts4 base (s.gpr .esp) runRanges s.mem t.mem) (hs : usedBytes ≤ size) (hl : len ≤ 2 ^ 64)
    (apart : Region.Disjoint ⟨p, len⟩ ⟨base, size⟩)
    (stack : Region.Disjoint ⟨p, len⟩ (deepStack (s.gpr .esp))) :
    Spec.Rsa.bytesAt t.mem p len = Spec.Rsa.bytesAt s.mem p len := by
  unfold Spec.Rsa.bytesAt
  apply List.map_congr_left
  intro i hi
  have hilt := List.mem_range.mp hi
  have inside : (⟨p, len⟩ : Region).Contains (p + BitVec.ofNat 64 i) 1 :=
    Offset.contains_base p (by omega_using [hilt]) (by omega_using [hl, hilt])
  apply O _ ?_ (.inr (stack _ inside))
  have far := apart _ inside
  change ¬ (ofs base (p + BitVec.ofNat 64 i) + 1 ≤ size) at far
  intro r hr
  right
  simp only [runRanges, List.mem_cons, List.not_mem_nil, or_false] at hr
  change 15712 ≤ size at hs
  rcases hr with rfl | rfl | rfl <;>
    simp only [VG.Impl.Mont.X86.Dynamic.contextBytes, VG.Impl.Mont.X86.Dynamic.slot,
      VG.Impl.Mont.X86.Dynamic.stride, Layout.field, VG.Impl.Dsa.Layout.r, usedBytes] <;> omega_using [hs, far]

/-- `Execution`, for code that may call a call of the helpers: what it
writes outside the working space is in the 112 bytes below `esp`. -/
structure Execution4 (base : Addr) (s t : State) : Prop where
  keeps : Keeps powerClob s t
  mem : StackOuts4 base (s.gpr .esp) runRanges s.mem t.mem

theorem Execution.deep {base : Addr} {s t : State} (E : Execution base s t) (h : 112 ≤ (s.gpr .esp).toNat) :
    Execution4 base s t := ⟨E.keeps, E.mem.deep h⟩

theorem Execution4.trans {base : Addr} {s t u : State} (A : Execution4 base s t) (B : Execution4 base t u) :
    Execution4 base s u := by
  refine ⟨A.keeps.trans B.keeps, A.mem.trans ?_⟩
  rw [← A.keeps.1 .esp (by decide)]
  exact B.mem

theorem Execution4.then {base : Addr} {s t u : State} (A : Execution4 base s t) (B : Execution base t u)
    (h : 112 ≤ (s.gpr .esp).toNat) : Execution4 base s u :=
  A.trans (B.deep (by rw [A.keeps.1 .esp (by decide)]; exact h))

theorem Execution4.pointer {base : Addr} {s t : State} {p : Pointer} (E : Execution4 base s t)
    (hp : StablePointer p) : pointerValue base t p = pointerValue base s p :=
  runFrame4_pointer E.mem E.keeps (by decide) hp

theorem Execution4.prefixLen {base : Addr} {s t : State} (E : Execution4 base s t) :
    pointerValue base t (.input .digestPrefixLen) = pointerValue base s (.input .digestPrefixLen) :=
  E.pointer (by decide)

theorem CallerBuffer.keep4 {s t : State} {base : Addr} {size len : Nat} {p : Pointer}
    (B : CallerBuffer s base size p len) (E : Execution4 base s t) (hp : StablePointer p) :
    CallerBuffer t base size p len := by
  have P := E.pointer hp
  have S := E.keeps.1 .esp (by decide)
  exact ⟨by rw [S]; exact B.room, by rw [P]; exact B.fits, by rw [P, E.keeps.2.1, E.keeps.2.2]; exact B.read,
    by rw [P]; exact B.apart, by rw [P, S]; exact B.stack⟩

theorem DeepBuffer.keep4 {s t : State} {base : Addr} {len : Nat} {p : Pointer}
    (D : DeepBuffer s base p len) (E : Execution4 base s t) (hp : StablePointer p) : DeepBuffer t base p len := by
  unfold DeepBuffer
  rw [E.pointer hp, E.keeps.1 .esp (by decide)]
  exact D

theorem DeepBuffer.keep {s t : State} {base : Addr} {len : Nat} {p : Pointer}
    (D : DeepBuffer s base p len) (E : Execution base s t) (hp : StablePointer p) : DeepBuffer t base p len := by
  unfold DeepBuffer
  rw [runFrame_pointer E.mem E.keeps (by decide) hp, E.keeps.1 .esp (by decide)]
  exact D

theorem DeepBuffer.keep_shapeS {s t : State} {base : Addr} {len : Nat} {p : Pointer} {regs : List Reg}
    (D : DeepBuffer s base p len) (O : StackOuts base (s.gpr .esp) shapeRanges s.mem t.mem)
    (K : Keeps regs s t) (hd : .edi ∉ regs) (hp : ShapePointer p) (hsp : .esp ∉ regs := by decide) :
    DeepBuffer t base p len := by
  unfold DeepBuffer
  rw [shapeFrameS_pointer O K hd hp, K.1 _ hsp]
  exact D

theorem Execution4.value {base : Addr} {s t : State} {size len : Nat} {p : Pointer}
    (E : Execution4 base s t) (B : CallerBuffer s base size p len) (D : DeepBuffer s base p len)
    (hp : StablePointer p) (hz : usedBytes ≤ size) :
    operandValue t base p len = operandValue s base p len := by
  unfold operandValue
  rw [E.pointer hp, runFrame4_bytes E.mem hz (by have := B.fits; omega_using [this]) B.apart D]

theorem Moduli.keep4 {base : Addr} {size pLen qLen p q : Nat} {s t : State}
    (M : Moduli base size pLen qLen p q s) (Dp : DeepBuffer s base (.input .p) pLen)
    (Dq : DeepBuffer s base (.input .q) qLen) (E : Execution4 base s t) : Moduli base size pLen qLen p q t := by
  refine ⟨M.scr.of_keeps E.keeps (by decide) (by decide), M.extent, M.widths,
    M.pBuffer.keep4 E (by decide), M.qBuffer.keep4 E (by decide), ?_, ?_, M.pLarge, M.qLarge, M.pOdd, M.qOdd⟩
  · rw [E.value M.pBuffer Dp (by decide) M.extent, M.pValue]
  · rw [E.value M.qBuffer Dq (by decide) M.extent, M.qValue]

theorem Execution4.saved {s t : State} {base : Addr} {g : Reg → BitVec 32}
    (E : Execution4 base s t) (S : VG.X86.Spill.Saved s.mem (off base) g Entry.savedRegisters) :
    VG.X86.Spill.Saved t.mem (off base) g Entry.savedRegisters := by
  intro p hp
  have B := saved_bounds hp
  have H : val32 t.mem base p.2 1 = val32 s.mem base p.2 1 := by
    apply E.mem.val32
    · intro pair hr
      simp only [runRanges, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · change p.2 + 4 ≤ 0 ∨ 7048 ≤ p.2; omega_using [B]
      · change p.2 + 4 ≤ 8244 ∨ 8248 ≤ p.2; omega_using [B]
      · change p.2 + 4 ≤ 14720 ∨ 15712 ≤ p.2; omega_using [B]
    · change p.2 + 4 * 1 ≤ 15712; omega_using [B]
  have V : t.mem.readW (off base p.2) 32 = s.mem.readW (off base p.2) 32 := by
    apply BitVec.eq_of_toNat_eq
    simpa only [val32, Nat.mul_zero, Nat.add_zero] using H
  exact V.trans (S p hp)

/-- `StackOutside` over the 112 bytes below `sp`. -/
def StackOutside4 (sp : BitVec 32) (base : Addr) (len : Nat) (m m' : Mem) : Prop :=
  ∀ a, len ≤ ofs base a → ¬ (deepStack sp).Contains a 1 → m' a = m a

/-- `StackOutputFrame` over the 112 bytes below `sp`. -/
def StackOutputFrame4 (sp : BitVec 32) (base out : Addr) (prefixSize len : Nat) (m m' : Mem) : Prop :=
  ∀ a, prefixSize ≤ ofs base a → len ≤ ofs out a → ¬ (deepStack sp).Contains a 1 → m' a = m a

theorem execution4_outside {base : Addr} {s t : State} (E : Execution4 base s t) :
    StackOutside4 (s.gpr .esp) base usedBytes s.mem t.mem := by
  intro a ha hstack
  apply E.mem a ?_ (.inr hstack)
  intro pair hp
  simp only [runRanges, List.mem_cons, List.not_mem_nil, or_false] at hp
  change 15712 ≤ ofs base a at ha
  rcases hp with rfl | rfl | rfl
  · change ofs base a < 0 ∨ 0 + 7048 ≤ ofs base a; omega_using [ha]
  · change ofs base a < 8244 ∨ 8244 + 4 ≤ ofs base a; omega_using [ha]
  · change ofs base a < 14720 ∨ 14720 + (15712 - 14720) ≤ ofs base a; omega_using [ha]

theorem return_deep_disjoint {sp : BitVec 32} (h : 112 ≤ sp.toNat) :
    Region.Disjoint ⟨sp.setWidth 64, 4⟩ (deepStack sp) := by
  intro x hx hc
  have hs := sp.isLt
  have e : ((sp - BitVec.ofNat 32 112).setWidth 64).toNat = sp.toNat - 112 := by
    rw [BitVec.toNat_setWidth, VG.X86.sub_toNat h]; exact Nat.mod_eq_of_lt (by omega)
  have e' : (sp.setWidth 64).toNat = sp.toNat := by
    rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by omega)
  simp only [Region.Contains] at hx hc
  generalize (sp - BitVec.ofNat 32 112).setWidth 64 = b at hc e
  generalize sp.setWidth 64 = a at hx e'
  bv_omega

theorem outside4_return {s t : State} {base : Addr} {size : Nat}
    (O : StackOutside4 (s.gpr .esp) base size s.mem t.mem)
    (apart : Region.Disjoint ⟨(s.gpr .esp).setWidth 64, 4⟩ ⟨base, size⟩) (hsp : 112 ≤ (s.gpr .esp).toNat) :
    t.mem.readW ((s.gpr .esp).setWidth 64) 32 = s.mem.readW ((s.gpr .esp).setWidth 64) 32 := by
  apply Mem.readW_congr
  intro i hi
  have c : (⟨(s.gpr .esp).setWidth 64, 4⟩ : Region).Contains ((s.gpr .esp).setWidth 64 + BitVec.ofNat 64 i) 1 :=
    Offset.contains_base _ (by omega_using [hi]) (by omega_using [hi])
  have H := apart _ c
  change ¬ (ofs base ((s.gpr .esp).setWidth 64 + BitVec.ofNat 64 i) + 1 ≤ size) at H
  exact O _ (by omega_using [H]) (return_deep_disjoint hsp _ c)

theorem outputFrame4_return {s t : State} {base out : Addr} {size len : Nat}
    (O : StackOutputFrame4 (s.gpr .esp) base out size len s.mem t.mem)
    (scratchApart : Region.Disjoint ⟨(s.gpr .esp).setWidth 64, 4⟩ ⟨base, size⟩)
    (outApart : Region.Disjoint ⟨(s.gpr .esp).setWidth 64, 4⟩ ⟨out, len⟩) (hsp : 112 ≤ (s.gpr .esp).toNat) :
    t.mem.readW ((s.gpr .esp).setWidth 64) 32 = s.mem.readW ((s.gpr .esp).setWidth 64) 32 := by
  apply Mem.readW_congr
  intro i hi
  have c : (⟨(s.gpr .esp).setWidth 64, 4⟩ : Region).Contains ((s.gpr .esp).setWidth 64 + BitVec.ofNat 64 i) 1 :=
    Offset.contains_base _ (by omega_using [hi]) (by omega_using [hi])
  have W := scratchApart _ c
  have B := outApart _ c
  change ¬ (ofs base ((s.gpr .esp).setWidth 64 + BitVec.ofNat 64 i) + 1 ≤ size) at W
  change ¬ (ofs out ((s.gpr .esp).setWidth 64 + BitVec.ofNat 64 i) + 1 ≤ len) at B
  exact O _ (by omega_using [W]) (by omega_using [B]) (return_deep_disjoint hsp _ c)

/-! ## A call's entry -/

theorem CallerBuffer.callEntry {s : State} {base : Addr} {size len : Nat} {p : Pointer}
    (B : CallerBuffer s base size p len) (room : Room4 (s.gpr .esp) base size) (D : DeepBuffer s base p len)
    (nw : base.toNat + size ≤ 2 ^ 32) (hz : 8256 ≤ size) : CallerBuffer s.callEntry base size p len := by
  have P := shapeEntry_pointer B.room nw hz p
  refine ⟨by rw [State.callEntry_esp]; exact room.inner, by rw [P]; exact B.fits,
    by rw [P, State.callEntry_rd, State.callEntry_wr]; exact B.read, by rw [P]; exact B.apart, ?_⟩
  rw [P, State.callEntry_esp]
  exact fun x hx hc => D x hx (callStack_inner_deep room.1 x hc)

theorem CallerBuffer.callEntry_value {s : State} {base : Addr} {size len : Nat} {p : Pointer}
    (B : CallerBuffer s base size p len) (nw : base.toNat + size ≤ 2 ^ 32) (hz : 8256 ≤ size) :
    operandValue s.callEntry base p len = operandValue s base p len := by
  unfold operandValue
  rw [B.shapeEntry_bytes nw hz]

theorem Moduli.callEntry {base : Addr} {size pLen qLen p q : Nat} {s : State}
    (M : Moduli base size pLen qLen p q s) (room : Room4 (s.gpr .esp) base size)
    (Dp : DeepBuffer s base (.input .p) pLen) (Dq : DeepBuffer s base (.input .q) qLen) :
    Moduli base size pLen qLen p q s.callEntry := by
  have nw := M.scr.nowrap
  have hz : 8256 ≤ size := M.saved
  refine ⟨shapeEntry_scr M.scr room.room, M.extent, M.widths, M.pBuffer.callEntry room Dp nw hz,
    M.qBuffer.callEntry room Dq nw hz, ?_, ?_, M.pLarge, M.qLarge, M.pOdd, M.qOdd⟩
  · rw [M.pBuffer.callEntry_value nw hz, M.pValue]
  · rw [M.qBuffer.callEntry_value nw hz, M.qValue]

theorem callEntry_local {s : State} {base : Addr} {size offset len : Nat} (hs : Scr s base size)
    (room : Pow.Room (s.gpr .esp) base size) (hlen : 0 < len) (hb : offset + len ≤ size) :
    operandValue s.callEntry base (.local offset) len = operandValue s base (.local offset) len := by
  have nw := hs.nowrap
  unfold operandValue
  rw [local_pointer (shapeEntry_scr hs room) hlen hb, local_pointer hs hlen hb]
  unfold Spec.Rsa.bytesAt
  refine congrArg Spec.Dsa.decodeBE (List.map_congr_left fun i hi => ?_)
  have hilt := List.mem_range.mp hi
  apply shapeEntry_keeps room nw (.inl ?_)
  rw [ofs_off base (by omega_using [hilt, hb, nw])]
  omega_using [hilt, hb]

theorem callEntry_flag {s : State} {base : Addr} {size d : Nat} (hs : Scr s base size)
    (room : Pow.Room (s.gpr .esp) base size) (hd : d + 4 ≤ size) :
    flagW base d s.callEntry = flagW base d s :=
  shapeEntry_word room hs.nowrap hd

/-! ## The call -/

theorem pointerValue_setEsp {base : Addr} (u : State) (v : BitVec 32) (p : Pointer) :
    pointerValue base (u.setReg .esp v) p = pointerValue base u p := by
  cases p <;> simp only [pointerValue, VG.X86.RegUpd.mem_setReg,
    VG.X86.RegUpd.gpr_setReg_of_ne _ _ (show ¬ Reg.edi = .esp by decide)]

theorem operandValue_setEsp {base : Addr} (u : State) (v : BitVec 32) (p : Pointer) (len : Nat) :
    operandValue (u.setReg .esp v) base p len = operandValue u base p len := by
  unfold operandValue
  rw [pointerValue_setEsp, VG.X86.RegUpd.mem_setReg]

/-- A call whose body keeps what `Execution` keeps from its entry: on
return, `Execution4` from the caller's state. -/
theorem wp_callDeep {name : String} {body : Prog isa} {s : State} {base : Addr} {size : Nat}
    {Q : State → Prop}
    (room : Room4 (s.gpr .esp) base size) (nw : base.toNat + size ≤ 2 ^ 32) (hu : usedBytes ≤ size)
    (h : WP isa body s.callEntry fun u => Execution base s.callEntry u ∧
      (Execution4 base s (u.setReg .esp (s.gpr .esp)) → Q (u.setReg .esp (s.gpr .esp)))) :
    WP isa (.call name body) s Q := by
  have sz : 15712 ≤ size := hu
  have r4 : 112 ≤ (s.gpr .esp).toNat := room.1
  have far {x : Addr} (hx : (below (s.gpr .esp) 4).Contains x 1) : size ≤ ofs base x :=
    zone4_ofs room nw (by decide) hx
  have entry : StackOuts4 base (s.gpr .esp) runRanges s.mem s.callEntry.mem := by
    intro x _ hx
    refine shapeEntry_frame s (by omega) x fun r hr hc => ?_
    obtain rfl := List.mem_singleton.mp hr
    rcases hx with h | h
    · have := far hc; change ofs base x < 15712 at h; omega
    · exact h (ret_deep r4 x hc)
  refine WP.callBody (WP.mono h fun u ⟨E, k⟩ => ⟨?_, ?_, k ?_⟩)
  · rw [E.keeps.1 _ (by decide), State.callEntry_esp]
  · have hr : u.mem.readW ((s.gpr .esp - 4).setWidth 64) 32 =
        s.callEntry.mem.readW ((s.gpr .esp - 4).setWidth 64) 32 := by
      apply Mem.readW_congr
      intro i hi
      have hi4 : i < 4 := hi
      have c : (below (s.gpr .esp) 4).Contains ((s.gpr .esp - 4).setWidth 64 + BitVec.ofNat 64 i) 1 :=
        Offset.contains_base _ (by omega) (by omega)
      have f := far c
      refine E.mem _ (fun r hr => .inr ?_) (.inr ?_)
      · simp only [runRanges, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl <;>
          simp only [VG.Impl.Mont.X86.Dynamic.contextBytes, VG.Impl.Mont.X86.Dynamic.slot,
            VG.Impl.Mont.X86.Dynamic.stride, Layout.field, VG.Impl.Dsa.Layout.r, usedBytes] <;> omega
      · rw [State.callEntry_esp]
        exact ret_inner r4 hi4
    rw [hr, State.callEntry_mem]
    exact Mem.readW_writeW_self32 _ _ _
  · refine ⟨⟨fun r hr => ?_, ?_, ?_⟩, ?_⟩
    · by_cases hre : r = .esp
      · subst hre; rw [VG.X86.RegUpd.gpr_setReg_self]
      · rw [VG.X86.RegUpd.gpr_setReg_of_ne _ _ hre, E.keeps.1 _ hr, State.callEntry_gpr s hre]
    · rw [VG.X86.RegUpd.rd_setReg, E.keeps.2.1, State.callEntry_rd]
    · rw [VG.X86.RegUpd.wr_setReg, E.keeps.2.2, State.callEntry_wr]
    · rw [VG.X86.RegUpd.mem_setReg]
      have I := E.mem
      rw [State.callEntry_esp] at I
      exact entry.trans (I.deepInner r4)

/-- A call whose body keeps what `Execution` keeps from its entry but for an
output buffer `out` it may write, apart from the 112 bytes below `esp`: on
return, `StackOutputFrame4` from the caller's state. -/
theorem wp_callOut {name : String} {body : Prog isa} {s : State} {base out : Addr} {size len : Nat}
    {Q : State → Prop}
    (room : Room4 (s.gpr .esp) base size) (nw : base.toNat + size ≤ 2 ^ 32) (hu : usedBytes ≤ size)
    (outDeep : Region.Disjoint ⟨out, len⟩ (deepStack (s.gpr .esp)))
    (h : WP isa body s.callEntry fun u => Keeps powerClob s.callEntry u ∧
      StackOutputFrame (s.callEntry.gpr .esp) base out usedBytes len s.callEntry.mem u.mem ∧
      (Keeps powerClob s (u.setReg .esp (s.gpr .esp)) →
        StackOutputFrame4 (s.gpr .esp) base out usedBytes len s.mem (u.setReg .esp (s.gpr .esp)).mem →
        Q (u.setReg .esp (s.gpr .esp)))) :
    WP isa (.call name body) s Q := by
  have sz : 15712 ≤ size := hu
  have r4 : 112 ≤ (s.gpr .esp).toNat := room.1
  have far {x : Addr} (hx : (below (s.gpr .esp) 4).Contains x 1) : size ≤ ofs base x :=
    zone4_ofs room nw (by decide) hx
  have outFar {x : Addr} (hx : (below (s.gpr .esp) 4).Contains x 1) : len ≤ ofs out x := by
    have H := outDeep x
    have c : ¬ (⟨out, len⟩ : Region).Contains x 1 := fun c => H c (ret_deep r4 x hx)
    change ¬ (ofs out x + 1 ≤ len) at c
    omega
  refine WP.callBody (WP.mono h fun u ⟨K, O, k⟩ => ⟨?_, ?_, k ?_ ?_⟩)
  · rw [K.1 _ (by decide), State.callEntry_esp]
  · have hr : u.mem.readW ((s.gpr .esp - 4).setWidth 64) 32 =
        s.callEntry.mem.readW ((s.gpr .esp - 4).setWidth 64) 32 := by
      apply Mem.readW_congr
      intro i hi
      have hi4 : i < 4 := hi
      have c : (below (s.gpr .esp) 4).Contains ((s.gpr .esp - 4).setWidth 64 + BitVec.ofNat 64 i) 1 :=
        Offset.contains_base _ (by omega) (by omega)
      have f := far c
      refine O _ (by omega) (outFar c) ?_
      rw [State.callEntry_esp]
      exact ret_inner r4 hi4
    rw [hr, State.callEntry_mem]
    exact Mem.readW_writeW_self32 _ _ _
  · refine ⟨fun r hr => ?_, ?_, ?_⟩
    · by_cases hre : r = .esp
      · subst hre; rw [VG.X86.RegUpd.gpr_setReg_self]
      · rw [VG.X86.RegUpd.gpr_setReg_of_ne _ _ hre, K.1 _ hr, State.callEntry_gpr s hre]
    · rw [VG.X86.RegUpd.rd_setReg, K.2.1, State.callEntry_rd]
    · rw [VG.X86.RegUpd.wr_setReg, K.2.2, State.callEntry_wr]
  · intro a ha hb hs
    rw [VG.X86.RegUpd.mem_setReg]
    refine (O a ha hb (by rw [State.callEntry_esp]; exact fun c => hs (callStack_inner_deep r4 a c))).trans ?_
    exact shapeEntry_frame s (by omega) a fun r hr hc => by
      obtain rfl := List.mem_singleton.mp hr
      exact hs (ret_deep r4 a hc)

theorem callEntry_saved {s : State} {base : Addr} {size : Nat} {g : Reg → BitVec 32}
    (room : Pow.Room (s.gpr .esp) base size) (nw : base.toNat + size ≤ 2 ^ 32) (hz : 8272 ≤ size)
    (S : VG.X86.Spill.Saved s.mem (off base) g Entry.savedRegisters) :
    VG.X86.Spill.Saved s.callEntry.mem (off base) g Entry.savedRegisters := by
  intro p hp
  have B := saved_bounds hp
  exact (shapeEntry_word room nw (by omega_using [B, hz])).trans (S p hp)

/-- A relation of two runs that each piece keeps, with what each run keeps of its own. -/
theorem RelCT.carry {P : State → State → Prop} {F : State → Prop} {c : Prog isa}
    (CT : RelCT isa P c P) (W₁ : ∀ s t, P s t → F s → WP isa c s F)
    (W₂ : ∀ s t, P s t → F t → WP isa c t F) :
    RelCT isa (fun s t => P s t ∧ F s ∧ F t) c (fun s t => P s t ∧ F s ∧ F t) := by
  intro s t tr ur sf tf ⟨H, A, B⟩ E G
  obtain ⟨T, H'⟩ := CT s t tr ur sf tf H E G
  exact ⟨T, H', wp_result (W₁ s t H A) E, wp_result (W₂ s t H B) G⟩

/-! ## Layouts for constant time -/

/-- The layout a call's body sees: its `esp` is 4 lower. -/
def CallLayout.inner (L : CallLayout) : CallLayout := { L with sp := L.sp - 4 }

/-- The layout's 112 bytes below `esp`, apart from its working space and every
caller buffer. -/
def CallLayout.Deep (L : CallLayout) : Prop :=
  Room4 L.sp L.base L.size ∧
    ∀ input ∈ L.inputs, Region.Disjoint ⟨(L.pointers input.1).setWidth 64, input.2⟩ (deepStack L.sp)

theorem CallReady.deep {L : CallLayout} {s : State} {p : Pointer} {len : Nat} (R : CallReady L s)
    (D : L.Deep) (hi : (p, len) ∈ L.inputs) : DeepBuffer s L.base p len := by
  unfold DeepBuffer
  rw [R.pointers _ hi, R.sp]
  exact D.2 _ hi

theorem CallReady.room4 {L : CallLayout} {s : State} (R : CallReady L s) (D : L.Deep) :
    Room4 (s.gpr .esp) L.base L.size := by
  rw [R.sp]; exact D.1

theorem CallReady.callEntry {L : CallLayout} {s : State} (R : CallReady L s) (D : L.Deep)
    (P : (.input .p, L.pLen) ∈ L.inputs) (Q : (.input .q, L.qLen) ∈ L.inputs) :
    CallReady L.inner s.callEntry := by
  have nw := R.moduli.scr.nowrap
  have hz : 8256 ≤ L.size := L.saved
  have room := R.room4 D
  have M := R.moduli.callEntry room (R.deep D P) (R.deep D Q)
  refine ⟨by rw [State.callEntry_esp, R.sp]; rfl, M, ?_, ?_, ?_⟩
  · intro input hi
    exact (R.buffers input hi).callEntry room (R.deep D (p := input.1) (len := input.2) hi) nw hz
  · intro input hi
    exact (shapeEntry_pointer room.room nw hz input.1).trans (R.pointers input hi)
  · exact (shapeEntry_pointer room.room nw hz _).trans R.prefixLen

theorem CallReady.keep4 {L : CallLayout} {s t : State} (R : CallReady L s) (D : L.Deep)
    (P : (.input .p, L.pLen) ∈ L.inputs) (Q : (.input .q, L.qLen) ∈ L.inputs) (E : Execution4 L.base s t) :
    CallReady L t := by
  refine ⟨(E.keeps.1 .esp (by decide)).trans R.sp, R.moduli.keep4 (R.deep D P) (R.deep D Q) E, ?_, ?_, ?_⟩
  · intro input hi
    exact (R.buffers input hi).keep4 E (L.stable input hi)
  · intro input hi
    exact (E.pointer (L.stable input hi)).trans (R.pointers input hi)
  · exact E.prefixLen.trans R.prefixLen

/-- A call that keeps `CallReady`, given its body's `Execution` from `CallReady`
at its entry. -/
theorem CallReady.call {L : CallLayout} {s : State} {name : String} {body : Prog isa}
    (R : CallReady L s) (D : L.Deep)
    (P : (.input .p, L.pLen) ∈ L.inputs) (Q : (.input .q, L.qLen) ∈ L.inputs)
    (W : ∀ u, CallReady L.inner u → WP isa body u (Execution L.base u)) :
    WP isa (.call name body) s (CallReady L) :=
  wp_callDeep (R.room4 D) R.moduli.scr.nowrap L.extent
    (WP.mono (W _ (R.callEntry D P Q)) fun _ E => ⟨E, fun E4 => R.keep4 D P Q E4⟩)

/-- A call's trace, from its body's, and what holds of each run on return. -/
theorem call_relCT {P R : State → State → Prop} {Q : State → Prop} {name : String} {body : Prog isa}
    (CT : RelCT isa R body (fun _ _ => True)) (hpre : ∀ s t, P s t → R s.callEntry t.callEntry)
    (hsp : ∀ s t, P s t → s.gpr .esp = t.gpr .esp)
    (W₁ : ∀ s t, P s t → WP isa (.call name body) s Q) (W₂ : ∀ s t, P s t → WP isa (.call name body) t Q) :
    RelCT isa P (.call name body) (fun s t => Q s ∧ Q t) := by
  intro s t tr ur sf tf H E F
  exact ⟨(RelCT.callBody CT hpre hsp s t tr ur sf tf H E F).1, wp_result (W₁ s t H) E, wp_result (W₂ s t H) F⟩

theorem callDeep_relCT (L : CallLayout) (D : L.Deep)
    (P : (.input .p, L.pLen) ∈ L.inputs) (Q : (.input .q, L.qLen) ∈ L.inputs) {name : String} {body : Prog isa}
    (CT : RelCT isa (CallPair L.inner) body (fun _ _ => True))
    (W : ∀ u, CallReady L.inner u → WP isa body u (Execution L.base u)) :
    RelCT isa (CallPair L) (.call name body) (CallPair L) :=
  call_relCT CT (fun _ _ H => ⟨H.1.callEntry D P Q, H.2.callEntry D P Q⟩)
    (fun _ _ H => H.1.sp.trans H.2.sp.symm)
    (fun _ _ H => H.1.call D P Q W) (fun _ _ H => H.2.call D P Q W)

end VG.Proof.Dsa.X86

/-! ## Deep buffers from the calling convention -/

@[expose] public section
namespace VG.Proof.Dsa.X86
open VG VG.X86 VG.Proof.Mont VG.Proof.Mont.X86 VG.Impl.Dsa.Layout VG.Impl.Dsa.X86

theorem DeepBuffer.prefix {s : State} {base : Addr} {len count : Nat} {p : Pointer}
    (D : DeepBuffer s base p len) (hc : count ≤ len) : DeepBuffer s base p count := by
  refine D.sub_left ?_
  intro x hx
  change (x - (pointerValue base s p).setWidth 64).toNat + 1 ≤ count at hx
  change (x - (pointerValue base s p).setWidth 64).toNat + 1 ≤ len
  omega_using [hc, hx]

theorem DeepBuffer.slice {s : State} {base : Addr} {size full offset count : Nat} {source dest : Pointer}
    (B : CallerBuffer s base size source full) (D : DeepBuffer s base source full)
    (hc : 0 < count) (hb : offset + count ≤ full)
    (hp : pointerValue base s dest = pointerValue base s source + BitVec.ofNat 32 offset) :
    DeepBuffer s base dest count := by
  have F := B.fits
  have fit : (pointerValue base s source).toNat + offset < 2 ^ 32 := by omega_using [hc, hb, F]
  have P : (pointerValue base s dest).setWidth 64 =
      (pointerValue base s source).setWidth 64 + BitVec.ofNat 64 offset := by
    rw [hp]
    exact addr_eq fit
  unfold DeepBuffer
  rw [P]
  exact D.sub_left (Offset.sub_base _ hb)

theorem deepStack_eq {sp : BitVec 32} (h : 112 ≤ sp.toNat) :
    deepStack sp = ⟨sp.setWidth 64 - 112#64, 112⟩ := by
  unfold deepStack below
  rw [VG.X86.Taint.sub_setWidth h]

theorem room4_of {sp : BitVec 32} {base : Addr} {size : Nat} (hsp : 112 ≤ sp.toNat)
    (hs : 0 < size)
    (hd : Region.Disjoint ⟨sp.setWidth 64 - 112#64, 112⟩ ⟨base, size⟩) : Room4 sp base size := by
  refine ⟨hsp, ?_⟩
  by_contra h
  simp only [not_or, Nat.not_le] at h
  have hb := sp.isLt
  by_cases hc : base.toNat + 112 ≤ sp.toNat
  · refine hd (sp.setWidth 64 - 112#64) ?_ ?_
    · simp only [Region.Contains, BitVec.sub_self, BitVec.toNat_zero]; omega_using []
    · simp only [Region.Contains]; bv_omega
  · refine hd base ?_ ?_
    · simp only [Region.Contains]; bv_omega
    · simp only [Region.Contains, BitVec.sub_self, BitVec.toNat_zero]; omega_using [hs]

theorem Installed.deep {base : Addr} {size keyArg pLenArg qLenArg : Nat}
    {args : List (Nat × Field)} {s t : State}
    (I : Installed base size args keyArg pLenArg qLenArg s t)
    {i len : Nat} {f : Field} (member : (i, f) ∈ args) (h : 112 ≤ (s.gpr .esp).toNat)
    (stack : Region.Disjoint ⟨(s.gpr .esp).setWidth 64 - 112#64, 112⟩ ⟨argumentPointer s i, len⟩) :
    DeepBuffer t base (.input f) len := by
  unfold DeepBuffer
  rw [I.arguments (i, f) member, I.keeps.1 .esp (by decide), deepStack_eq h]
  exact stack.symm

theorem ShapeCallReady.deep {L : CallLayout} {digestLen : Nat} {t : State} {p : Pointer} {len : Nat}
    (R : ShapeCallReady L digestLen t) (D : L.Deep) (hi : (p, len) ∈ L.inputs) :
    DeepBuffer t L.base p len := by
  unfold DeepBuffer
  rw [R.pointers _ hi, R.sp]
  exact D.2 _ hi

theorem CallLayout.deep_of {L : CallLayout} {digestLen : Nat} {t : State}
    (R : ShapeCallReady L digestLen t) (room : Room4 (t.gpr .esp) L.base L.size)
    (D : ∀ input ∈ L.inputs, DeepBuffer t L.base input.1 input.2) : L.Deep := by
  refine ⟨R.sp ▸ room, fun input hi => ?_⟩
  have H := D input hi
  unfold DeepBuffer at H
  rw [R.pointers _ hi, R.sp] at H
  exact H

/-- The calling convention's facts about the 112 bytes below `esp`, for the verifier. -/
structure VerifyingDeep (s : State) : Prop where
  stackLow : 112 ≤ (s.gpr .esp).toNat
  belowScratch : (⟨(s.gpr .esp).setWidth 64 - 112#64, 112⟩ : Region).Disjoint
    ⟨argumentPointer s 8, (arg s 9).toNat * 8⟩
  belowKey : (⟨(s.gpr .esp).setWidth 64 - 112#64, 112⟩ : Region).Disjoint
    ⟨argumentPointer s 0, (arg s 1).toNat⟩
  belowSignature : (⟨(s.gpr .esp).setWidth 64 - 112#64, 112⟩ : Region).Disjoint
    ⟨argumentPointer s 4, (arg s 5).toNat⟩
  belowDigest : (⟨(s.gpr .esp).setWidth 64 - 112#64, 112⟩ : Region).Disjoint
    ⟨argumentPointer s 6, (arg s 7).toNat⟩

/-- The calling convention's facts about the 112 bytes below `esp`, for the signer. -/
structure SigningDeep (s : State) : Prop where
  stackLow : 112 ≤ (s.gpr .esp).toNat
  belowOut : (⟨(s.gpr .esp).setWidth 64 - 112#64, 112⟩ : Region).Disjoint
    ⟨argumentPointer s 0, (arg s 1).toNat⟩
  belowScratch : (⟨(s.gpr .esp).setWidth 64 - 112#64, 112⟩ : Region).Disjoint
    ⟨argumentPointer s 9, (arg s 10).toNat * 8⟩
  belowKey : (⟨(s.gpr .esp).setWidth 64 - 112#64, 112⟩ : Region).Disjoint
    ⟨argumentPointer s 2, (arg s 3).toNat⟩
  belowNonce : (⟨(s.gpr .esp).setWidth 64 - 112#64, 112⟩ : Region).Disjoint
    ⟨argumentPointer s 5, (arg s 6).toNat⟩
  belowDigest : (⟨(s.gpr .esp).setWidth 64 - 112#64, 112⟩ : Region).Disjoint
    ⟨argumentPointer s 7, (arg s 8).toNat⟩

/-- 108 of the 112 bytes below `esp`. -/
theorem below108_of {sp : BitVec 32} {r : Region} (h : 112 ≤ sp.toNat)
    (d : Region.Disjoint ⟨sp.setWidth 64 - 112#64, 112⟩ r) :
    Region.Disjoint ⟨sp.setWidth 64 - 108#64, 108⟩ r := by
  have e1 := callStack_eq (sp := sp) (by omega)
  have e2 := deepStack_eq h
  rw [← e1]
  rw [← e2] at d
  exact d.sub_left (callStack_deep h)

theorem VerifyingDeep.room {s : State} (A : VerifyingABI s) (D : VerifyingDeep s) :
    Room4 (s.gpr .esp) (argumentPointer s 8) ((arg s 9).toNat * 8) :=
  room4_of D.stackLow (by have H : 15712 ≤ (arg s 9).toNat * 8 := A.used; omega_using [H]) D.belowScratch

theorem SigningDeep.room {s : State} (A : SigningABI s) (D : SigningDeep s) :
    Room4 (s.gpr .esp) (argumentPointer s 9) ((arg s 10).toNat * 8) :=
  room4_of D.stackLow (by have H : 15712 ≤ (arg s 10).toNat * 8 := A.used; omega_using [H]) D.belowScratch

/-- The verifier's buffers are deep, once its entry has installed them. -/
theorem verifyingInstalled_deep {s t : State} (A : VerifyingABI s) (A4 : VerifyingDeep s)
    (I : Installed (argumentPointer s 8) ((arg s 9).toNat * 8) Entry.verifyArguments 0 2 3 s t) :
    ∀ input ∈ verifyInputs (arg s 2).toNat (arg s 3).toNat (arg s 7).toNat,
      DeepBuffer t (argumentPointer s 8) input.1 input.2 := by
  have L : 0 < (arg s 2).toNat ∧ 0 < (arg s 3).toNat := by
    have H := A.lengths; unfold Spec.Dsa.lengthsValid at H; omega_using [H]
  obtain ⟨Key, _⟩ := I.input (by decide : (0, .p) ∈ Entry.verifyArguments) A.keyBound
    (by rw [A.rd, A.wr]; simp) A.keyScratch A.room
    (by rw [callStack_eq A.stackLow]; exact A.belowKey.symm)
  obtain ⟨Sig, _⟩ := I.input (by decide : (4, .signature) ∈ Entry.verifyArguments) A.signatureBound
    (by rw [A.rd, A.wr]; simp) A.signatureScratch A.room
    (by rw [callStack_eq A.stackLow]; exact A.belowSignature.symm)
  have DKey := I.deep (by decide : (0, .p) ∈ Entry.verifyArguments) A4.stackLow A4.belowKey
  have DSig := I.deep (by decide : (4, .signature) ∈ Entry.verifyArguments) A4.stackLow A4.belowSignature
  have DD := I.deep (by decide : (6, .digest) ∈ Entry.verifyArguments) A4.stackLow A4.belowDigest
  obtain ⟨Qptr, Gptr, Yptr, _⟩ := I.pointers (by decide)
  have kl := A.keyLength
  have sl := A.signatureLength
  have Sptr : pointerValue (argumentPointer s 8) t .signatureS =
      pointerValue (argumentPointer s 8) t (.input .signature) + BitVec.ofNat 32 (arg s 3).toNat := by
    change pointerValue (argumentPointer s 8) t (.input .signature) + pointerValue (argumentPointer s 8) t (.input .qLen) = _
    rw [I.arguments (3, .qLen) (by decide)]
    simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  intro input hi
  simp only [verifyInputs, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact DKey.prefix (by omega_using [kl])
  · exact DeepBuffer.slice Key DKey L.2 (by omega_using [kl]) Qptr
  · exact DeepBuffer.slice Key DKey L.1 (by omega_using [kl]) Gptr
  · exact DeepBuffer.slice Key DKey L.1 (by omega_using [kl]) Yptr
  · exact DSig.prefix (by omega_using [sl])
  · exact DeepBuffer.slice Sig DSig L.2 (by omega_using [sl]) Sptr
  · exact DD

/-- The signer's buffers are deep, once its entry has installed them. -/
theorem signingInstalled_deep {s t : State} (A : SigningABI s) (A4 : SigningDeep s)
    (I : Installed (argumentPointer s 9) ((arg s 10).toNat * 8) Entry.signArguments 2 4 6 s t) :
    ∀ input ∈ signInputs (arg s 4).toNat (arg s 6).toNat (arg s 8).toNat,
      DeepBuffer t (argumentPointer s 9) input.1 input.2 := by
  have L : 0 < (arg s 4).toNat ∧ 0 < (arg s 6).toNat := by
    have H := A.lengths; unfold Spec.Dsa.lengthsValid at H; omega_using [H]
  obtain ⟨Key, _⟩ := I.input (by decide : (2, .p) ∈ Entry.signArguments) A.keyBound
    (by rw [A.rd, A.wr]; simp) A.keyScratch A.room
    (by rw [callStack_eq A.stackLow]; exact A.belowKey.symm)
  have DKey := I.deep (by decide : (2, .p) ∈ Entry.signArguments) A4.stackLow A4.belowKey
  have DN := I.deep (by decide : (5, .nonce) ∈ Entry.signArguments) A4.stackLow A4.belowNonce
  have DD := I.deep (by decide : (7, .digest) ∈ Entry.signArguments) A4.stackLow A4.belowDigest
  obtain ⟨Qptr, Gptr, Yptr, Xptr⟩ := I.pointers (by decide)
  have kl := A.keyLength
  intro input hi
  simp only [signInputs, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact DKey.prefix (by omega_using [kl])
  · exact DeepBuffer.slice Key DKey L.2 (by omega_using [kl]) Qptr
  · exact DeepBuffer.slice Key DKey L.1 (by omega_using [kl]) Gptr
  · exact DeepBuffer.slice Key DKey L.1 (by omega_using [kl]) Yptr
  · exact DeepBuffer.slice Key DKey L.2 (by omega_using [kl]) Xptr
  · exact DN
  · exact DD

theorem verifyLayout_deep {s : State} (A : VerifyingABI s) (A4 : VerifyingDeep s) :
    (verifyLayout s A).Deep := by
  obtain ⟨_, t, _, I⟩ := verifyingEntry_ok A
  exact CallLayout.deep_of (verifyingInstalled_ready A I) (by rw [I.keeps.1 .esp (by decide)]; exact A4.room A)
    (verifyingInstalled_deep A A4 I)

theorem signLayout_deep {s : State} (A : SigningABI s) (A4 : SigningDeep s) :
    (signLayout s A).Deep := by
  obtain ⟨_, t, _, I⟩ := signingEntry_ok A
  exact CallLayout.deep_of (signingInstalled_ready A I) (by rw [I.keeps.1 .esp (by decide)]; exact A4.room A)
    (signingInstalled_deep A A4 I)

end VG.Proof.Dsa.X86
