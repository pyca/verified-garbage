module

public import VerifiedGarbage.Impl.Camellia.PPC64LE.Ecb
public import VerifiedGarbage.Impl.StackScratch.PPC64LE
public import VerifiedGarbage.Proof.Camellia.PPC64LE.Crypt
public import VerifiedGarbage.Proof.Camellia.Scratch
public import VerifiedGarbage.Proof.Framework.PPC64LE.SlotTaint
public import VerifiedGarbage.Proof.Framework.PPC64LE.Taint
public import VerifiedGarbage.Proof.Modes.PPC64LE.Core
public import VerifiedGarbage.TCB.PPC64LE.Target
import VerifiedGarbage.Proof.Camellia.PPC64LE.ModesLit
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.PPC64LE.CallOf
import VerifiedGarbage.Proof.Framework.PPC64LE.Exec
import VerifiedGarbage.Proof.Framework.PPC64LE.Keep
import VerifiedGarbage.Proof.Framework.PPC64LE.Lit
import VerifiedGarbage.Proof.Framework.PPC64LE.StackScratchWipe
import VerifiedGarbage.Proof.Framework.PPC64LE.Step
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.Taint
import VerifiedGarbage.Proof.Modes.PPC64LE.Seq
meta import VerifiedGarbage.Impl.StackScratch.PPC64LE
meta import VerifiedGarbage.Proof.Camellia.PPC64LE.ModesLit
meta import VerifiedGarbage.Proof.Camellia.Scratch
meta import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.Framework.PPC64LE.Lit
meta import VerifiedGarbage.Proof.Framework.PPC64LE.SlotTaint
meta import VerifiedGarbage.Proof.Framework.PPC64LE.StackScratchWipe
meta import VerifiedGarbage.Proof.Framework.PPC64LE.Taint
meta import VerifiedGarbage.Proof.Framework.RegSet
meta import VerifiedGarbage.Proof.Framework.Taint
meta import VerifiedGarbage.TCB.PPC64LE.Target

/-!
# Camellia ECB on PPC64LE meets its contracts

`call8_wp` and `call1_wp`: the calls of the block functions (`call8`,
`call1`, `Impl/Camellia/PPC64LE/Modes.lean`), which ECB and the modes make.
`ecb d` (`Impl/Camellia/PPC64LE/Ecb.lean`) saves the return address and the
caller's `r28`, `r30` and `r31` in its scratch buffer, and transforms the
blocks in place, eight at a time while eight are left (`loop8_wp`) and then
one at a time (`loop1_wp`): `EInv` after the first `j`.

It is constant time by the taint analysis (`VG.PPC64LE.slotTaint`): the
pointers, `rounds`, `n` and the stack pointer are public, and so is
everything the code computes from them, which it keeps in registers that
the calls keep. `ecb_framed` runs it with its working space on the stack,
zeroed on return: 64 bytes, for the 4 slots of the scratch buffer.
-/

@[expose] public section

namespace VG.Proof.Camellia.PPC64LE

open VG VG.PPC64LE VG.Impl.Camellia.PPC64LE
open VG.Spec.Camellia (Direction blockAt)

/-! ## The calls -/

/-- What the calls do to the `n` blocks at `r5`. -/
structure CallPost (d : Direction) (R : Nat) (S : Addr) (n : Nat) (s t : State) : Prop where
  gpr : ∀ r, r ∉ cgs → t.gpr r = s.gpr r
  rd : t.rd = s.rd
  wr : t.wr = s.wr
  frame : Frame [⟨s.gpr .r5, 16 * n⟩] s.mem t.mem
  blocks : ∀ i < n, blockAt t.mem (s.gpr .r5 + BitVec.ofNat 64 (16 * i)) =
    blockFn (Spec.Camellia.subkeysAt s.mem S R) d (blockAt s.mem (s.gpr .r5 + BitVec.ofNat 64 (16 * i)))

theorem call_wp {name : String} {c : Prog isa} {d : Direction} {R n : Nat} {S : Addr}
    (hc : ∀ s, CPre d R S n .r5 s → WP isa c s (CPost d R S n .r5 s)) {s : State}
    (hR : R = 18 ∨ R = 24) (h3 : s.gpr .r3 = S) (h28 : s.gpr .r28 = BitVec.ofNat 64 R) (hk : KeysOk s S (R / 6))
    (hd : ∀ i < n, InRegions s.wr (s.gpr .r5 + BitVec.ofNat 64 (16 * i)) 16) :
    WP isa (.seq (.block [.li .r4 (dirBit d)]) (.call name c)) s (CallPost d R S n s) := by
  refine WP.seq (wp_li (by cases d <;> decide) fun a u => wp_nil (WP.callOf ?_))
  have g : ∀ r, r ∉ cgs → a.callEntry.gpr r = s.gpr r := fun r hr => by
    rw [State.callEntry_gpr _ fun h => hr ((by decide : ∀ r ∈ linkRegs, r ∈ cgs) r h),
      u.other r fun e => hr (e ▸ by decide)]
  have m : a.callEntry.mem = s.mem := u.mem
  have w : a.callEntry.wr = s.wr := u.wr
  have r : a.callEntry.rd = s.rd := u.rd
  refine WP.mono (hc a.callEntry ⟨hR, (g _ (by decide)).trans h3, (g _ (by decide)).trans h28,
    (State.callEntry_gpr _ (by decide)).trans u.gpr, ?_, ?_⟩) fun t ⟨st, ft, bt⟩ => ⟨st.lr, ?_⟩
  · intro i hi; rw [r, w]; exact hk i hi
  · rw [w, g _ (by decide)]; exact hd
  · rw [g _ (by decide), m] at ft bt
    exact ⟨fun r hr => (st.gpr r hr).trans (g r hr), st.rd.trans r, st.wr.trans w, ft, bt⟩

theorem call8_wp {d : Direction} {R : Nat} {S : Addr} {s : State}
    (hR : R = 18 ∨ R = 24) (h3 : s.gpr .r3 = S) (h28 : s.gpr .r28 = BitVec.ofNat 64 R) (hk : KeysOk s S (R / 6))
    (hd : ∀ i < 8, InRegions s.wr (s.gpr .r5 + BitVec.ofNat 64 (16 * i)) 16) :
    WP isa (call8 d) s (CallPost d R S 8 s) :=
  call_wp (fun _ h => crypt8_wp (by decide) h) hR h3 h28 hk hd

theorem call1_wp {d : Direction} {R : Nat} {S : Addr} {s : State}
    (hR : R = 18 ∨ R = 24) (h3 : s.gpr .r3 = S) (h28 : s.gpr .r28 = BitVec.ofNat 64 R) (hk : KeysOk s S (R / 6))
    (hd : ∀ i < 1, InRegions s.wr (s.gpr .r5 + BitVec.ofNat 64 (16 * i)) 16) :
    WP isa (call1 d) s (CallPost d R S 1 s) :=
  call_wp (fun _ h => crypt1_wp (by decide) h) hR h3 h28 hk hd

/-- The schedule at `S`, readable, for either number of rounds. -/
theorem keysOk_of {s : State} {S : Addr} {R : Nat} (hR : R = 18 ∨ R = 24) (h : (⟨S, 272⟩ : Region) ∈ s.rd) :
    KeysOk s S (R / 6) := fun n hn =>
  ⟨_, List.mem_append_left _ h, VG.Offset.contains_base S (by omega) (by omega)⟩

/-! ## The contract -/

/-- ECB on PPC64LE with its working space at `r7`. -/
def ecbPPC64LE (dir : Direction) : Contract isa where
  pre s :=
    let sched : Region := ⟨s.gpr .r3, 272⟩
    let data : Region := ⟨s.gpr .r5, 16 * (s.gpr .r6).toNat⟩
    let scratch : Region := ⟨s.gpr .r7, 8 * ecbSlots⟩
    s.rd = [sched] ∧ s.wr = [data, scratch] ∧ sched.Disjoint data ∧ sched.Disjoint scratch ∧
      data.Disjoint scratch ∧
      (s.gpr .r3).toNat + 272 ≤ 2 ^ 64 ∧ (s.gpr .r5).toNat + 16 * (s.gpr .r6).toNat ≤ 2 ^ 64 ∧
      (s.gpr .r7).toNat + 8 * ecbSlots ≤ 2 ^ 64 ∧ ((s.gpr .r4).toNat = 18 ∨ (s.gpr .r4).toNat = 24)
  post s s' :=
    Spec.Camellia.blocksAt s'.mem (s.gpr .r5) (s.gpr .r6).toNat =
      Spec.Camellia.ecb (Spec.Camellia.subkeysAt s.mem (s.gpr .r3) (s.gpr .r4).toNat) dir
        (Spec.Camellia.blocksAt s.mem (s.gpr .r5) (s.gpr .r6).toNat)
  pub s₁ s₂ :=
    s₁.gpr .r3 = s₂.gpr .r3 ∧ s₁.gpr .r4 = s₂.gpr .r4 ∧ s₁.gpr .r5 = s₂.gpr .r5 ∧
      s₁.gpr .r6 = s₂.gpr .r6 ∧ s₁.gpr .r7 = s₂.gpr .r7 ∧ s₁.sp = s₂.sp

/-! ## Constant time -/

/-- The taint on entry: the arguments public, the data and the scratch
buffer the writable regions at `r5` and `r7`, the scratch buffer's whole
length known. -/
def ecbTaint : SlotTaint.T := SlotTaint.mk' [.r3, .r4, .r5, .r6, .r7] [0, 8 * ecbSlots] [(.r5, 0), (.r7, 1)]

theorem ecb_agree (dir : Direction) (s₁ s₂ : State) (h₁ : (ecbPPC64LE dir).pre s₁) (h₂ : (ecbPPC64LE dir).pre s₂)
    (hp : (ecbPPC64LE dir).pub s₁ s₂) : SlotTaint.Agree ecbTaint s₁ s₂ := by
  obtain ⟨-, hw₁, -, -, dDS, -, fD, fS, -⟩ := h₁
  obtain ⟨-, hw₂, -⟩ := h₂
  obtain ⟨r3, r4, r5, r6, r7, hsp⟩ := hp
  refine SlotTaint.agree_mk' hsp (fun r h => ?_) (by rw [hw₁, hw₂, r5, r6, r7]) ?_ ?_ ?_ ?_ ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> with_reducible assumption
  · rw [hw₁]
    exact .cons (Nat.zero_le _) (.cons (Nat.le_refl _) .nil)
  · rw [hw₁]
    refine .cons (fun r hr => ?_) (.cons (fun r hr => absurd hr List.not_mem_nil) .nil)
    simp only [List.mem_singleton] at hr; subst hr; exact dDS
  · rw [hw₁]
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> dsimp only <;> omega_arith
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> simp [SlotTaint.region, hw₁]
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> simp [SlotTaint.region, hw₂]

theorem ecb_ct (dir : Direction) : ConstantTime isa (ecbPPC64LE dir).pre (ecbPPC64LE dir).pub (ecb dir) := by
  cases dir
  · exact VG.Taint.constantTime (A := slotTaint) ecbTaint (ecb_agree .encrypt) (by taint_decide)
  · exact VG.Taint.constantTime (A := slotTaint) ecbTaint (ecb_agree .decrypt) (by taint_decide)

/-! ## Correctness -/

section

open VG.Proof.Modes.PPC64LE (readW_sep64 wp_mflr wp_mtlr WP.sp_intro)
open VG.Impl.Modes.PPC64LE (mov)

/-- The return address and the caller's `r28`, `r30` and `r31`, in ECB's slots. -/
structure SavedAt (s₀ : State) (m : Mem) : Prop where
  lr : m.readW (s₀.gpr .r7 + BitVec.ofNat 64 0) 64 = s₀.lr
  r28 : m.readW (s₀.gpr .r7 + BitVec.ofNat 64 8) 64 = s₀.gpr .r28
  r30 : m.readW (s₀.gpr .r7 + BitVec.ofNat 64 16) 64 = s₀.gpr .r30
  r31 : m.readW (s₀.gpr .r7 + BitVec.ofNat 64 24) 64 = s₀.gpr .r31

/-- The registers that ECB keeps throughout. -/
def ecbKept : List Reg := .r3 :: preserved.filter fun r => r ≠ .r28 ∧ r ≠ .r30 ∧ r ≠ .r31

/-- The state `s` of ECB of `s₀` after the first `j` blocks. -/
structure EInv (d : Direction) (s₀ : State) (j : Nat) (s : State) : Prop where
  le : j ≤ (s₀.gpr .r6).toNat
  r5 : s.gpr .r5 = s₀.gpr .r5 + BitVec.ofNat 64 (16 * j)
  r28 : s.gpr .r28 = s₀.gpr .r4
  r30 : s.gpr .r30 = BitVec.ofNat 64 ((s₀.gpr .r6).toNat - j)
  r31 : s.gpr .r31 = s₀.gpr .r7
  keep : ∀ r ∈ ecbKept, s.gpr r = s₀.gpr r
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr
  saved : SavedAt s₀ s.mem
  frame : Frame [⟨s₀.gpr .r7, 32⟩, ⟨s₀.gpr .r5, 16 * j⟩] s₀.mem s.mem
  blocks : ∀ i < j, blockAt s.mem (s₀.gpr .r5 + BitVec.ofNat 64 (16 * i)) =
    blockFn (Spec.Camellia.subkeysAt s₀.mem (s₀.gpr .r3) (s₀.gpr .r4).toNat) d
      (blockAt s₀.mem (s₀.gpr .r5 + BitVec.ofNat 64 (16 * i)))

theorem slot_mem {s₀ : State} (hw : (⟨s₀.gpr .r7, 32⟩ : Region) ∈ s₀.wr) {o : Nat} (ho : o + 8 ≤ 32) :
    InRegions s₀.wr (s₀.gpr .r7 + BitVec.ofNat 64 o) 8 := ⟨_, hw, VG.Offset.contains_base _ ho (by omega)⟩

theorem entry_wp {d : Direction} {s₀ : State} (hw : (⟨s₀.gpr .r7, 32⟩ : Region) ∈ s₀.wr) :
    WP isa (.block (ecbEntry ++ [groupsLeft])) s₀ fun s => EInv d s₀ 0 s ∧
      s.gpr .r4 = BitVec.ofNat 64 ((s₀.gpr .r6).toNat - 0) >>> 3 := by
  show WP isa (.block [_, _, _, _, _, _, _, _, _]) s₀ _
  refine wp_mflr fun a ua => ?_
  have a7 : a.gpr .r7 = s₀.gpr .r7 := ua.other _ (by decide)
  refine wp_std (a := s₀.gpr .r7 + BitVec.ofNat 64 0) (by decide) (by decide) (by rw [a7])
    (by rw [ua.wr]; exact slot_mem hw (by decide)) fun b ub => ?_
  refine wp_std (a := s₀.gpr .r7 + BitVec.ofNat 64 8) (by decide) (by decide) (by rw [ub.gpr, a7])
    (by rw [ub.wr, ua.wr]; exact slot_mem hw (by decide)) fun c uc => ?_
  refine wp_std (a := s₀.gpr .r7 + BitVec.ofNat 64 16) (by decide) (by decide) (by rw [uc.gpr, ub.gpr, a7])
    (by rw [uc.wr, ub.wr, ua.wr]; exact slot_mem hw (by decide)) fun e ue => ?_
  refine wp_std (a := s₀.gpr .r7 + BitVec.ofNat 64 24) (by decide) (by decide) (by rw [ue.gpr, uc.gpr, ub.gpr, a7])
    (by rw [ue.wr, uc.wr, ub.wr, ua.wr]; exact slot_mem hw (by decide)) fun f uf => ?_
  refine wp_mr fun g ug => wp_mr fun h uh => wp_mr fun i ui => wp_lsr (by decide) fun k uk => wp_nil ?_
  have F : ∀ r, r ≠ .r0 → f.gpr r = s₀.gpr r := fun r hr => by rw [uf.gpr, ue.gpr, uc.gpr, ub.gpr, ua.other r hr]
  have G : ∀ r, r ≠ .r0 → r ≠ .r28 → r ≠ .r30 → r ≠ .r31 → i.gpr r = s₀.gpr r := fun r h0 h1 h2 h3 => by
    rw [ui.other r h3, uh.other r h2, ug.other r h1, F r h0]
  have i30 : i.gpr .r30 = s₀.gpr .r6 := by
    rw [ui.other _ (by decide), uh.gpr, ug.other _ (by decide), F _ (by decide)]
  have M : k.mem = ((((s₀.mem.writeW (s₀.gpr .r7 + BitVec.ofNat 64 0) s₀.lr).writeW (s₀.gpr .r7 + BitVec.ofNat 64 8) (s₀.gpr .r28)).writeW
      (s₀.gpr .r7 + BitVec.ofNat 64 16) (s₀.gpr .r30)).writeW (s₀.gpr .r7 + BitVec.ofNat 64 24) (s₀.gpr .r31)) := by
    rw [uk.mem, ui.mem, uh.mem, ug.mem, uf.mem, ue.mem, uc.mem, ub.mem, ua.mem, ue.gpr, uc.gpr, ub.gpr, ua.gpr,
      ua.other _ (by decide), ua.other _ (by decide), ua.other _ (by decide)]
  have sep : ∀ {o o' : Nat}, o + 8 ≤ o' ∨ o' + 8 ≤ o → o + 8 ≤ 32 → o' + 8 ≤ 32 → ∀ (m : Mem) (v : BitVec 64),
      (m.writeW (s₀.gpr .r7 + BitVec.ofNat 64 o') v).readW (s₀.gpr .r7 + BitVec.ofNat 64 o) 64 =
        m.readW (s₀.gpr .r7 + BitVec.ofNat 64 o) 64 := fun h h1 h2 m v =>
    readW_sep64 (VG.Offset.disjoint _ h (by omega) (by omega))
  refine ⟨⟨Nat.zero_le _, ?_, ?_, ?_, ?_, fun r hr => ?_, ?_, ?_, ?_, ?_, fun _ h => absurd h (Nat.not_lt_zero _)⟩, ?_⟩
  · rw [uk.other _ (by decide), G _ (by decide) (by decide) (by decide) (by decide)]; exact (BitVec.add_zero _).symm
  · rw [uk.other _ (by decide), ui.other _ (by decide), uh.other _ (by decide), ug.gpr, F _ (by decide)]
  · rw [uk.other _ (by decide), i30]; simp
  · rw [uk.other _ (by decide), ui.gpr, uh.other _ (by decide), ug.other _ (by decide), F _ (by decide)]
  · obtain ⟨h0, h4, h28, h30, h31⟩ : r ≠ .r0 ∧ r ≠ .r4 ∧ r ≠ .r28 ∧ r ≠ .r30 ∧ r ≠ .r31 :=
      (by decide : ∀ r ∈ ecbKept, r ≠ .r0 ∧ r ≠ .r4 ∧ r ≠ .r28 ∧ r ≠ .r30 ∧ r ≠ .r31) r hr
    rw [uk.other _ h4, G r h0 h28 h30 h31]
  · rw [uk.rd, ui.rd, uh.rd, ug.rd, uf.rd, ue.rd, uc.rd, ub.rd, ua.rd]
  · rw [uk.wr, ui.wr, uh.wr, ug.wr, uf.wr, ue.wr, uc.wr, ub.wr, ua.wr]
  · rw [M]
    refine ⟨?_, ?_, ?_, Mem.readW_writeW_self64 _ _ _⟩
    · rw [sep (by decide) (by decide) (by decide), sep (by decide) (by decide) (by decide),
        sep (by decide) (by decide) (by decide), Mem.readW_writeW_self64]
    · rw [sep (by decide) (by decide) (by decide), sep (by decide) (by decide) (by decide), Mem.readW_writeW_self64]
    · rw [sep (by decide) (by decide) (by decide), Mem.readW_writeW_self64]
  · rw [M]
    have c : ∀ {o : Nat}, o + 8 ≤ 32 → (⟨s₀.gpr .r7, 32⟩ : Region).Contains (s₀.gpr .r7 + BitVec.ofNat 64 o) 8 :=
      fun h => VG.Offset.contains_base _ h (by omega)
    exact ((((Frame.refl _ _).writeW List.mem_cons_self _ (c (by decide))).writeW List.mem_cons_self _ (c (by decide))).writeW
      List.mem_cons_self _ (c (by decide))).writeW List.mem_cons_self _ (c (by decide))
  · rw [uk.gpr, i30]; simp

/-- What the loops need of the state ECB starts in. -/
structure EPre (s₀ : State) : Prop where
  rounds : (s₀.gpr .r4).toNat = 18 ∨ (s₀.gpr .r4).toNat = 24
  key : (⟨s₀.gpr .r3, 272⟩ : Region) ∈ s₀.rd
  data : (⟨s₀.gpr .r5, 16 * (s₀.gpr .r6).toNat⟩ : Region) ∈ s₀.wr
  keyData : Region.Disjoint ⟨s₀.gpr .r3, 272⟩ ⟨s₀.gpr .r5, 16 * (s₀.gpr .r6).toNat⟩
  keyScr : Region.Disjoint ⟨s₀.gpr .r3, 272⟩ ⟨s₀.gpr .r7, 32⟩
  dataScr : Region.Disjoint ⟨s₀.gpr .r5, 16 * (s₀.gpr .r6).toNat⟩ ⟨s₀.gpr .r7, 32⟩
  fit : (s₀.gpr .r5).toNat + 16 * (s₀.gpr .r6).toNat ≤ 2 ^ 64

/-- A block outside the regions written. -/
theorem blockAt_apart {rs : List Region} {m m' : Mem} (hf : Frame rs m m') {p : Addr}
    (hd : ∀ r ∈ rs, (⟨p, 16⟩ : Region).Disjoint r) : blockAt m' p = blockAt m p := by
  apply Vector.ext
  intro i hi
  simp only [blockAt, Vector.getElem_ofFn]
  exact hf.bytes (R := ⟨p, 16⟩) hd (by show 16 ≤ 2 ^ 64; decide) hi

/-- `n` more blocks: the call, and the pointer and the count moved on. -/
theorem EInv.next {d : Direction} {s₀ s t u : State} {j n : Nat} (hp : EPre s₀) (h : EInv d s₀ j s)
    (hj : j + n ≤ (s₀.gpr .r6).toNat)
    (q : CallPost d (s₀.gpr .r4).toNat (s₀.gpr .r3) n s t)
    (u5 : u.gpr .r5 = t.gpr .r5 + BitVec.ofNat 64 (16 * n)) (u30 : u.gpr .r30 = t.gpr .r30 - BitVec.ofNat 64 n)
    (ug : ∀ r, r ≠ .r4 → r ≠ .r5 → r ≠ .r30 → u.gpr r = t.gpr r) (um : u.mem = t.mem) (ur : u.rd = t.rd)
    (uw : u.wr = t.wr) : EInv d s₀ (j + n) u := by
  have hfit := hp.fit
  have hN := (s₀.gpr .r6).isLt
  have hn : 16 * (j + n) ≤ 2 ^ 64 := by omega
  obtain ⟨qg, qrd, qwr, qf, qb⟩ := q
  rw [h.r5] at qf qb
  have sub1 : Region.Sub ⟨s₀.gpr .r5 + BitVec.ofNat 64 (16 * j), 16 * n⟩ ⟨s₀.gpr .r5, 16 * (s₀.gpr .r6).toNat⟩ :=
    VG.Offset.sub_base _ (by omega)
  have fk : ∀ i < 272, s.mem (s₀.gpr .r3 + BitVec.ofNat 64 i) = s₀.mem (s₀.gpr .r3 + BitVec.ofNat 64 i) := fun i hi =>
    h.frame.bytes (R := ⟨s₀.gpr .r3, 272⟩) (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact hp.keyScr
      · exact hp.keyData.sub_right (Region.sub_prefix (by omega))) (by show 272 ≤ 2 ^ 64; decide) hi
  have sk : Spec.Camellia.subkeysAt s.mem (s₀.gpr .r3) (s₀.gpr .r4).toNat =
      Spec.Camellia.subkeysAt s₀.mem (s₀.gpr .r3) (s₀.gpr .r4).toNat :=
    subkeysAt_congr (by rcases hp.rounds with h | h <;> rw [h] <;> decide) fk
  have sl : ∀ o, o + 8 ≤ 32 → t.mem.readW (s₀.gpr .r7 + BitVec.ofNat 64 o) 64 = s.mem.readW (s₀.gpr .r7 + BitVec.ofNat 64 o) 64 :=
    fun o ho => qf.readW (Region.contains_self _ _) (fun r hr => by
      rw [List.mem_singleton.mp hr]
      exact ((hp.dataScr.sub_left sub1).sub_right (VG.Offset.sub_base _ ho)).symm) (by decide)
  refine ⟨hj, ?_, ?_, ?_, ?_, fun r hr => ?_, ur.trans (qrd.trans h.rd), uw.trans (qwr.trans h.wr), ?_, ?_, fun i hi => ?_⟩
  · rw [u5, qg _ (by decide), h.r5, VG.Offset.add_add, Nat.mul_add]
  · rw [ug _ (by decide) (by decide) (by decide), qg _ (by decide), h.r28]
  · rw [u30, qg _ (by decide), h.r30, VG.Offset.ofNat_sub_ofNat (by omega), Nat.sub_sub]
  · rw [ug _ (by decide) (by decide) (by decide), qg _ (by decide), h.r31]
  · obtain ⟨h4, h5, h30, hc⟩ : r ≠ .r4 ∧ r ≠ .r5 ∧ r ≠ .r30 ∧ r ∉ cgs :=
      (by decide : ∀ r ∈ ecbKept, r ≠ .r4 ∧ r ≠ .r5 ∧ r ≠ .r30 ∧ r ∉ cgs) r hr
    rw [ug r h4 h5 h30, qg r hc, h.keep r hr]
  · rw [um]
    exact ⟨(sl _ (by decide)).trans h.saved.lr, (sl _ (by decide)).trans h.saved.r28,
      (sl _ (by decide)).trans h.saved.r30, (sl _ (by decide)).trans h.saved.r31⟩
  · rw [um]
    refine (h.frame.sub fun r hr => ?_).trans (qf.sub fun r hr => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact ⟨_, List.mem_cons_self, fun _ h => h⟩
      · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, Region.sub_prefix (by omega)⟩
    · rw [List.mem_singleton.mp hr]
      exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, VG.Offset.sub_base _ (by omega)⟩
  · rw [um]
    by_cases hij : i < j
    · rw [← h.blocks i hij]
      exact blockAt_apart qf fun r hr => by
        rw [List.mem_singleton.mp hr]; exact VG.Offset.disjoint _ (.inl (by omega)) (by omega) (by omega)
    · obtain ⟨e, rfl⟩ : ∃ e, i = j + e := ⟨i - j, by omega⟩
      have q := qb e (by omega)
      rw [VG.Offset.add_add, ← Nat.mul_add, sk] at q
      rw [q]
      refine congrArg _ (blockAt_apart h.frame fun r hr => ?_)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact hp.dataScr.sub_left (VG.Offset.sub_base _ (by omega))
      · exact VG.Offset.disjoint_base _ (by omega) (by omega)

/-- What a call on `n` of the blocks left needs. -/
theorem EInv.pre {d : Direction} {s₀ s : State} {j n : Nat} (hp : EPre s₀) (h : EInv d s₀ j s)
    (hj : j + n ≤ (s₀.gpr .r6).toNat) :
    s.gpr .r3 = s₀.gpr .r3 ∧ s.gpr .r28 = BitVec.ofNat 64 (s₀.gpr .r4).toNat ∧
      KeysOk s (s₀.gpr .r3) ((s₀.gpr .r4).toNat / 6) ∧
      ∀ i < n, InRegions s.wr (s.gpr .r5 + BitVec.ofNat 64 (16 * i)) 16 :=
  ⟨h.keep _ (by decide), by rw [h.r28]; simp, keysOk_of hp.rounds (by rw [h.rd]; exact hp.key), fun i hi => by
    have := hp.fit
    rw [h.wr, h.r5, VG.Offset.add_add]
    exact ⟨_, hp.data, VG.Offset.contains_base _ (by omega) (by omega)⟩⟩

theorem lsr3_eq {k : Nat} (hk : k < 2 ^ 64) : BitVec.ofNat 64 k >>> 3 = BitVec.ofNat 64 (k / 8) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt (by omega)]

/-- The groups of eight. -/
theorem loop8_wp {d : Direction} {s₀ s : State} (hp : EPre s₀) (h : EInv d s₀ 0 s)
    (h4 : s.gpr .r4 = BitVec.ofNat 64 ((s₀.gpr .r6).toNat - 0) >>> 3) :
    WP isa (.ite (.zero .d .r4) (.block [])
        (.loop (.seq (call8 d) (.block [.addi .r5 .r5 128, .subi .r30 .r30 8, groupsLeft])) (.nonzero .d .r4))) s
      fun t => ∃ j, EInv d s₀ j t := by
  have hN := (s₀.gpr .r6).isLt
  have K : ∀ j, (s₀.gpr .r6).toNat - j < 2 ^ 64 := fun j => by omega
  rw [lsr3_eq (K 0)] at h4
  refine WP.ite _ (eval_zero_ofNat s .r4 (by omega) h4) (fun _ => wp_nil ⟨0, h⟩) (fun h0 => ?_)
  have h0 := of_decide_eq_false h0
  refine WP.loop (M := isa) (fun (n : Nat) (s : State) => ∃ j, n = (s₀.gpr .r6).toNat - j ∧ j + 8 ≤ (s₀.gpr .r6).toNat ∧ EInv d s₀ j s)
    ?_ _ s ⟨0, rfl, by omega, h⟩
  rintro n s ⟨j, hn, hj, hi⟩
  obtain ⟨p3, p28, pk, pd⟩ := hi.pre hp hj
  refine WP.seq (WP.mono (call8_wp hp.rounds p3 p28 pk pd) fun t q => ?_)
  refine wp_addi (by decide) (by decide) fun a ua => wp_subi (by decide) (by decide) fun b ub =>
    wp_lsr (by decide) fun u uu => wp_nil ?_
  have hu : EInv d s₀ (j + 8) u := hi.next hp hj q
    (by rw [uu.other _ (by decide), ub.other _ (by decide), ua.gpr])
    (by rw [uu.other _ (by decide), ub.gpr, ua.other _ (by decide)])
    (fun r h4 h5 h30 => by rw [uu.other r h4, ub.other r h30, ua.other r h5])
    (by rw [uu.mem, ub.mem, ua.mem]) (by rw [uu.rd, ub.rd, ua.rd]) (by rw [uu.wr, ub.wr, ua.wr])
  have u4 : u.gpr .r4 = BitVec.ofNat 64 (((s₀.gpr .r6).toNat - (j + 8)) / 8) := by
    rw [uu.gpr, ← uu.other .r30 (by decide), hu.r30, lsr3_eq (K _)]
  have ev := eval_nonzero_ofNat' u .r4 (by omega) u4
  by_cases hl : j + 8 + 8 ≤ (s₀.gpr .r6).toNat
  · exact .inr ⟨by rw [ev]; exact congrArg some (decide_eq_true (by omega)), _, by omega, j + 8, rfl, hl, hu⟩
  · exact .inl ⟨by rw [ev]; exact congrArg some (decide_eq_false (by omega)), j + 8, hu⟩

/-- The blocks left after them. -/
theorem loop1_wp {d : Direction} {s₀ s : State} (hp : EPre s₀) {j : Nat} (h : EInv d s₀ j s) :
    WP isa (.ite (.zero .d .r30) (.block [])
        (.loop (.seq (call1 d) (.block [.addi .r5 .r5 16, .subi .r30 .r30 1])) (.nonzero .d .r30))) s
      (EInv d s₀ (s₀.gpr .r6).toNat) := by
  have hN := (s₀.gpr .r6).isLt
  have hle := h.le
  refine WP.ite _ (eval_zero_ofNat s .r30 (by omega) h.r30) (fun h0 => wp_nil ?_) (fun h0 => ?_)
  · have h0 := of_decide_eq_true h0
    rw [show (s₀.gpr .r6).toNat = j by omega]; exact h
  have h0 := of_decide_eq_false h0
  refine WP.loop (M := isa) (fun (n : Nat) (s : State) => ∃ j, n = (s₀.gpr .r6).toNat - j ∧ j + 1 ≤ (s₀.gpr .r6).toNat ∧ EInv d s₀ j s)
    ?_ _ s ⟨j, rfl, by omega, h⟩
  rintro n s ⟨j, hn, hj, hi⟩
  obtain ⟨p3, p28, pk, pd⟩ := hi.pre hp hj
  refine WP.seq (WP.mono (call1_wp hp.rounds p3 p28 pk pd) fun t q => ?_)
  refine wp_addi (by decide) (by decide) fun a ua => wp_subi (by decide) (by decide) fun u ub => wp_nil ?_
  have hu : EInv d s₀ (j + 1) u := hi.next hp hj q
    (by rw [ub.other _ (by decide), ua.gpr]) (by rw [ub.gpr, ua.other _ (by decide)])
    (fun r _ h5 h30 => by rw [ub.other r h30, ua.other r h5])
    (by rw [ub.mem, ua.mem]) (by rw [ub.rd, ua.rd]) (by rw [ub.wr, ua.wr])
  have ev := eval_nonzero_ofNat' u .r30 (by omega) hu.r30
  by_cases hl : j + 1 + 1 ≤ (s₀.gpr .r6).toNat
  · exact .inr ⟨by rw [ev]; exact congrArg some (decide_eq_true (by omega)), _, by omega, j + 1, rfl, hl, hu⟩
  · refine .inl ⟨by rw [ev]; exact congrArg some (decide_eq_false (by omega)), ?_⟩
    rw [show (s₀.gpr .r6).toNat = j + 1 by omega]; exact hu

theorem exit_wp {d : Direction} {s₀ s : State} {j : Nat} (hw : (⟨s₀.gpr .r7, 32⟩ : Region) ∈ s₀.wr) (h : EInv d s₀ j s) :
    WP isa (.block ecbExit) s fun t => t.lr = s₀.lr ∧ (∀ r ∈ preserved, t.gpr r = s₀.gpr r) ∧ t.mem = s.mem := by
  have inR : ∀ {t : State}, t.rd = s.rd → t.wr = s.wr → ∀ {o : Nat}, o + 8 ≤ 32 →
      InRegions (t.rd ++ t.wr) (s₀.gpr .r7 + BitVec.ofNat 64 o) 8 := fun _ e _ ho => 
    inRegions_wr (by rw [e, h.wr]; exact slot_mem hw ho)
  refine wp_ld (a := s₀.gpr .r7 + BitVec.ofNat 64 8) (by decide) ⟨by decide, by decide⟩ (by rw [h.r31])
    (inR rfl rfl (by decide)) fun a ua => ?_
  refine wp_ld (a := s₀.gpr .r7 + BitVec.ofNat 64 16) (by decide) ⟨by decide, by decide⟩
    (by rw [ua.other _ (by decide), h.r31]) (inR ua.rd ua.wr (by decide)) fun b ub => ?_
  refine wp_ld (a := s₀.gpr .r7 + BitVec.ofNat 64 0) (by decide) ⟨by decide, by decide⟩
    (by rw [ub.other _ (by decide), ua.other _ (by decide), h.r31])
    (inR (ub.rd.trans ua.rd) (ub.wr.trans ua.wr) (by decide)) fun c uc => ?_
  refine wp_ld (a := s₀.gpr .r7 + BitVec.ofNat 64 24) (by decide) ⟨by decide, by decide⟩
    (by rw [uc.other _ (by decide), ub.other _ (by decide), ua.other _ (by decide), h.r31])
    (inR (uc.rd.trans (ub.rd.trans ua.rd)) (uc.wr.trans (ub.wr.trans ua.wr)) (by decide)) fun e ue => ?_
  refine wp_mtlr (wp_nil ⟨?_, fun r hr => ?_, ?_⟩)
  · show e.gpr .r0 = _
    rw [ue.other _ (by decide), uc.gpr, ub.mem, ua.mem, h.saved.lr]
  · show e.gpr r = _
    by_cases h28 : r = .r28
    · subst h28; rw [ue.other _ (by decide), uc.other _ (by decide), ub.other _ (by decide), ua.gpr, h.saved.r28]
    by_cases h30 : r = .r30
    · subst h30; rw [ue.other _ (by decide), uc.other _ (by decide), ub.gpr, ua.mem, h.saved.r30]
    by_cases h31 : r = .r31
    · subst h31; rw [ue.gpr, uc.mem, ub.mem, ua.mem, h.saved.r31]
    have h0 : r ≠ .r0 := fun e => absurd (e ▸ hr) (by decide)
    rw [ue.other _ h31, uc.other _ h0, ub.other _ h30, ua.other _ h28]
    exact h.keep r (List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hr, by simp [h28, h30, h31]⟩))
  · show e.mem = _
    rw [ue.mem, uc.mem, ub.mem, ua.mem]

theorem ecb_correct (d : Direction) (s : State) (hs : (ecbPPC64LE d).pre s) :
    ∃ t s', Exec isa (ecb d) s t s' ∧ abiPreserved s s' ∧ (ecbPPC64LE d).post s s' := by
  obtain ⟨hrd, hwr, kd, ks, ds, -, fd, -, hR⟩ := hs
  have hw : (⟨s.gpr .r7, 32⟩ : Region) ∈ s.wr := by rw [hwr]; exact List.mem_cons_of_mem _ List.mem_cons_self
  have hp : EPre s := ⟨hR, by rw [hrd]; exact List.mem_cons_self, by rw [hwr]; exact List.mem_cons_self, kd, ks, ds, fd⟩
  refine WP.sp_intro (WP.seq (WP.mono (entry_wp (d := d) hw) fun a ⟨ha, a4⟩ => WP.seq (WP.mono (loop8_wp hp ha a4) fun b ⟨j, hb⟩ =>
    WP.seq (WP.mono (loop1_wp hp hb) fun c hc => WP.mono (exit_wp hw hc) fun t ⟨tl, tg, tm⟩ hsp => ⟨⟨tg, hsp, tl⟩, ?_⟩))))
  show Spec.Camellia.blocksAt t.mem _ _ = _
  rw [ecb_eq]
  simp only [Spec.Camellia.blocksAt, List.map_map]
  exact List.map_congr_left fun i hi => by rw [tm]; exact hc.blocks i (List.mem_range.mp hi)

end

/-- A state satisfying the precondition (one block). -/
def ecbSat : State where
  gpr r := match r with
    | .r3 => 0x1000 | .r4 => 18 | .r5 => 0x3000 | .r6 => 1 | .r7 => 0x4000 | _ => 0
  lr := 0
  sp := 0x8000
  mem _ := 0
  rd := [⟨0x1000, 272⟩]
  wr := [⟨0x3000, 16⟩, ⟨0x4000, 8 * 4⟩]

theorem ecb_verified (dir : Direction) :
    Verified target (ecb dir) (Proof.Camellia.ecbScratchContract abi dir ecbSlots) :=
  Verified.of_correct (ecb_correct dir) (ecb_ct dir) (by
    cases dir <;>
    sig_implies [Proof.Camellia.ecbScratchContract, Proof.Camellia.ecbScratchSig, Spec.Camellia.ecbSig,
      Spec.Camellia.ecbPre, Proof.Camellia.ecbPostSk, ecbPPC64LE, abi, argRegs, ecbSlots] [ecbSat]
      using ecbSat)

/-- A state satisfying the ECB functions' precondition: the schedule at
`0x1000`, one block at `0x3000`, 18 rounds. -/
def ecbFrameSat : State where
  gpr r := match r with
    | .r3 => 0x1000 | .r4 => 18 | .r5 => 0x3000 | .r6 => 1 | _ => 0
  lr := 0
  sp := 0x8000
  mem _ := 0
  rd := [⟨0x1000, 272⟩]
  wr := [⟨0x3000, 16⟩]

theorem ecbFrameSat_pre (d : Direction) :
    ∃ s, (Proof.Camellia.ecbContractSk abi d 64).pre s := by
  implies_sat [Proof.Camellia.ecbContractSk, Spec.Camellia.ecbSig, Spec.Camellia.ecbPre, Proof.Camellia.ecbPostSk, abi,
    argRegs] [ecbFrameSat] using ecbFrameSat

/-- ECB in the direction `dir`, with its working space on the stack. -/
theorem ecb_framed (dir : Direction) :
    Verified target (Impl.StackScratch.PPC64LE.withStackScratchWiped 64 .r7 4 (ecb dir))
      (Spec.Camellia.ecbContract abi dir 64) :=
  Proof.Camellia.ecb_of_sk <|
  Verified.stackScratchWiped (sig := Spec.Camellia.ecbSig) (nm := "scratch") (e := .u64)
    (n := 4) (pre := Spec.Camellia.ecbPre abi.ptrBits)
    (post := Proof.Camellia.ecbPostSk dir abi.ptrBits) (wa := false) (stack := 0)
    (bytes := 64) (words := 4) (by rw [← Proof.Camellia.ecbScratchContract_eq]; exact ecb_verified dir)
    (by decide) (by decide) (by decide) (Proof.Camellia.ecbPre_local _) (Proof.Camellia.ecbPost_local _ _)
    (Proof.Camellia.ecbPostOut_local _ _) (ecbFrameSat_pre _)

end VG.Proof.Camellia.PPC64LE
