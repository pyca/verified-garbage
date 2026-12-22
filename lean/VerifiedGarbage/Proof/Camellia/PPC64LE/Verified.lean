module

public import VerifiedGarbage.Proof.Camellia.PPC64LE.ModeCore
public import VerifiedGarbage.Proof.Framework.PPC64LE.SlotTaint
import VerifiedGarbage.Proof.Modes.PPC64LE.Seq
import VerifiedGarbage.Proof.Framework.PPC64LE.Step
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Camellia.CtrCipher
meta import VerifiedGarbage.Proof.Framework.PPC64LE.SlotTaint
import VerifiedGarbage.Proof.Camellia.PPC64LE.ModesLit
meta import VerifiedGarbage.Proof.Camellia.PPC64LE.ModesLit
public import VerifiedGarbage.Proof.Camellia.Scratch
public import VerifiedGarbage.Impl.StackScratch.PPC64LE
public import VerifiedGarbage.Proof.Framework.PPC64LE.Taint
public import VerifiedGarbage.TCB.PPC64LE.Target
import VerifiedGarbage.Proof.Framework.PPC64LE.StackScratchWipe
import VerifiedGarbage.Proof.Framework.PPC64LE.Keep
import VerifiedGarbage.Proof.Framework.PPC64LE.Exec
import VerifiedGarbage.Proof.Camellia.PPC64LE.Lit
import VerifiedGarbage.Proof.Framework.PPC64LE.Lit
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Taint
import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.Camellia.PPC64LE.ModeCore
meta import VerifiedGarbage.Proof.Camellia.Scratch
meta import VerifiedGarbage.Impl.StackScratch.PPC64LE
meta import VerifiedGarbage.Proof.Framework.PPC64LE.Taint
meta import VerifiedGarbage.TCB.PPC64LE.Target
meta import VerifiedGarbage.Proof.Framework.PPC64LE.StackScratchWipe
meta import VerifiedGarbage.Proof.Framework.PPC64LE.Keep
meta import VerifiedGarbage.Proof.Framework.PPC64LE.Exec
meta import VerifiedGarbage.Proof.Camellia.PPC64LE.Lit
meta import VerifiedGarbage.Proof.Framework.PPC64LE.Lit
meta import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.Framework.Taint
meta import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.Framework.RegSet

/-!
# Camellia ECB on PPC64LE meets its contracts

`ecb dir` (`Impl/Camellia/PPC64LE/Modes.lean`) saves the return address and
the caller's `r28`–`r31` in its scratch buffer, has
`vg_camellia_modes_prepare` build the table of subkeys in the order `dir`
uses them (`prepare_wp`), and takes the blocks a group of up to eight at a
time: copied to the tail buffer, transformed there by
`vg_camellia_crypt_prepared` (`crypt_wp`), and copied back.

It is constant time by the taint analysis (`VG.PPC64LE.slotTaint`): the
pointers, `rounds`, `n` and the stack pointer are public, and so is
everything the code computes from them, which it keeps in registers that
the calls keep (`r28`, `r30`, `r31`, and `r5` around the calls), or
recomputes after them. `ecb_framed` runs it with its working space on the
stack, zeroed on return: 3408 bytes, for the 422 words of the scratch buffer.
-/

@[expose] public section

namespace VG.Proof.Camellia.PPC64LE

open VG VG.PPC64LE VG.Impl.Camellia.PPC64LE

/-- ECB on PPC64LE with its working space at `r7`. -/
def ecbPPC64LE (dir : Dir) : Contract isa where
  pre s :=
    let sched : Region := ⟨s.gpr .r3, 272⟩
    let data : Region := ⟨s.gpr .r5, 16 * (s.gpr .r6).toNat⟩
    let scratch : Region := ⟨s.gpr .r7, 8 * modeSlots⟩
    s.rd = [sched] ∧ s.wr = [data, scratch] ∧ sched.Disjoint data ∧ sched.Disjoint scratch ∧
      data.Disjoint scratch ∧
      (s.gpr .r3).toNat + 272 ≤ 2 ^ 64 ∧ (s.gpr .r5).toNat + 16 * (s.gpr .r6).toNat ≤ 2 ^ 64 ∧
      (s.gpr .r7).toNat + 8 * modeSlots ≤ 2 ^ 64 ∧ ((s.gpr .r4).toNat = 18 ∨ (s.gpr .r4).toNat = 24)
  post s s' :=
    Spec.Camellia.blocksAt s'.mem (s.gpr .r5) (s.gpr .r6).toNat =
      Spec.Camellia.ecb (Spec.Camellia.subkeysAt s.mem (s.gpr .r3) (s.gpr .r4).toNat) (specDir dir)
        (Spec.Camellia.blocksAt s.mem (s.gpr .r5) (s.gpr .r6).toNat)
  pub s₁ s₂ :=
    s₁.gpr .r3 = s₂.gpr .r3 ∧ s₁.gpr .r4 = s₂.gpr .r4 ∧ s₁.gpr .r5 = s₂.gpr .r5 ∧
      s₁.gpr .r6 = s₂.gpr .r6 ∧ s₁.gpr .r7 = s₂.gpr .r7 ∧ s₁.sp = s₂.sp

/-! ## Constant time -/

/-- The taint on entry: the arguments public, the data and the scratch
buffer the writable regions at `r5` and `r7`, the scratch buffer's whole
length known. -/
def ecbTaint : SlotTaint.T := SlotTaint.mk' [.r3, .r4, .r5, .r6, .r7] [0, 8 * modeSlots] [(.r5, 0), (.r7, 1)]

theorem ecb_agree (dir : Dir) (s₁ s₂ : State) (h₁ : (ecbPPC64LE dir).pre s₁) (h₂ : (ecbPPC64LE dir).pre s₂)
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

theorem ecb_ct (dir : Dir) : ConstantTime isa (ecbPPC64LE dir).pre (ecbPPC64LE dir).pub (ecb dir) := by
  cases dir
  · exact VG.Taint.constantTime (A := slotTaint) ecbTaint (ecb_agree .encrypt) (by taint_decide)
  · exact VG.Taint.constantTime (A := slotTaint) ecbTaint (ecb_agree .decrypt) (by taint_decide)

/-! ## Correctness -/

section

open VG.Proof.Modes.PPC64LE (ScrIn slotA kept KeptBut coreRegion blkRegion blkAddr slot_inW slot_in slot_sep
  readW_sep64 wp_mflr wp_mtlr WP.sp_intro)
open VG.Proof.Camellia.PPC64LE.Mode (Ready KeyArgs ready_frame dirCipher dirCipher_bytes)
open VG.Impl.Modes.PPC64LE (mov)
open VG.Proof.Camellia (DInv blocksAt_of_dinv blockFn schedWords bytesAt_eq_blockAt)

theorem modeSlots_val : modeSlots = 422 := rfl

/-- ECB's slots for the return address and the caller's `r28`–`r31`. -/
abbrev savedR (B : Addr) : Region := ⟨slotA B slots, 40⟩

/-- The return address and the caller's `r28`–`r31`, in ECB's slots. -/
structure SavedAt (s₀ : State) (B : Addr) (m : Mem) : Prop where
  lr : m.readW (slotA B ecbLrSlot) 64 = s₀.lr
  r28 : m.readW (slotA B (ecbSaveSlot 0)) 64 = s₀.gpr .r28
  r29 : m.readW (slotA B (ecbSaveSlot 1)) 64 = s₀.gpr .r29
  r30 : m.readW (slotA B (ecbSaveSlot 2)) 64 = s₀.gpr .r30
  r31 : m.readW (slotA B (ecbSaveSlot 3)) 64 = s₀.gpr .r31

theorem SavedAt.frame {s₀ : State} {B : Addr} {m m' : Mem} {rs : List Region} (h : SavedAt s₀ B m)
    (hf : Frame rs m m') (hd : ∀ r ∈ rs, Region.Disjoint (savedR B) r) : SavedAt s₀ B m' := by
  obtain k : ∀ i, i < 5 → m'.readW (slotA B (slots + i)) 64 = m.readW (slotA B (slots + i)) 64 := fun i hi =>
    hf.readW (Region.contains_self _ _)
      (fun r hr => (hd r hr).sub_left (VG.Offset.sub B (by omega_using []) (by omega_using [hi]))) (by decide)
  exact ⟨(k 0 (by decide)).trans h.lr, (k 1 (by decide)).trans h.r28, (k 2 (by decide)).trans h.r29,
    (k 3 (by decide)).trans h.r30, (k 4 (by decide)).trans h.r31⟩

theorem ht8 : 8 * modeSlots < 2 ^ 15 := by decide

/-- The entry: the return address and the caller's `r28`–`r31` saved, the
number of rounds in `r28`, `n` in `r30`, the data pointer in `r31` and the
scratch buffer's address in `r5`. -/
theorem entry_wp {s₀ : State} {B : Addr} (hB : s₀.gpr .r7 = B) (hS : ScrIn s₀ B modeSlots) :
    WP isa (.block ecbEntry) s₀ fun s => s.gpr .r5 = B ∧ s.gpr .r28 = s₀.gpr .r4 ∧ s.gpr .r30 = s₀.gpr .r6 ∧
      s.gpr .r31 = s₀.gpr .r5 ∧ (∀ r, r ≠ .r0 → r ≠ .r5 → r ≠ .r28 → r ≠ .r30 → r ≠ .r31 → s.gpr r = s₀.gpr r) ∧
      s.rd = s₀.rd ∧ s.wr = s₀.wr ∧ SavedAt s₀ B s.mem ∧ Frame [savedR B] s₀.mem s.mem := by
  simp only [ecbEntry, mov]
  refine wp_mflr fun s₁ u₁ => ?_
  refine wp_std (a := slotA B ecbLrSlot) (by decide) (by decide) (by rw [u₁.other _ (by decide), hB])
    (by rw [u₁.wr]; exact slot_inW hS ht8 (by decide)) fun s₂ u₂ => ?_
  refine wp_std (a := slotA B (ecbSaveSlot 0)) (by decide) (by decide) (by rw [u₂.gpr, u₁.other _ (by decide), hB])
    (by rw [u₂.wr, u₁.wr]; exact slot_inW hS ht8 (by decide)) fun s₃ u₃ => ?_
  refine wp_std (a := slotA B (ecbSaveSlot 1)) (by decide) (by decide)
    (by rw [u₃.gpr, u₂.gpr, u₁.other _ (by decide), hB])
    (by rw [u₃.wr, u₂.wr, u₁.wr]; exact slot_inW hS ht8 (by decide)) fun s₄ u₄ => ?_
  refine wp_std (a := slotA B (ecbSaveSlot 2)) (by decide) (by decide)
    (by rw [u₄.gpr, u₃.gpr, u₂.gpr, u₁.other _ (by decide), hB])
    (by rw [u₄.wr, u₃.wr, u₂.wr, u₁.wr]; exact slot_inW hS ht8 (by decide)) fun s₅ u₅ => ?_
  refine wp_std (a := slotA B (ecbSaveSlot 3)) (by decide) (by decide)
    (by rw [u₅.gpr, u₄.gpr, u₃.gpr, u₂.gpr, u₁.other _ (by decide), hB])
    (by rw [u₅.wr, u₄.wr, u₃.wr, u₂.wr, u₁.wr]; exact slot_inW hS ht8 (by decide)) fun s₆ u₆ => ?_
  refine wp_mr fun s₇ u₇ => wp_mr fun s₈ u₈ => wp_mr fun s₉ u₉ => wp_mr fun s₁₀ u₁₀ => wp_nil ?_
  obtain g₆ : s₆.gpr = s₁.gpr := by rw [u₆.gpr, u₅.gpr, u₄.gpr, u₃.gpr, u₂.gpr]
  have v₁ : ∀ r, r ≠ .r0 → s₁.gpr r = s₀.gpr r := u₁.other
  obtain m₆ : s₆.mem = ((((s₀.mem.writeW (slotA B ecbLrSlot) s₀.lr).writeW (slotA B (ecbSaveSlot 0))
      (s₀.gpr .r28)).writeW (slotA B (ecbSaveSlot 1)) (s₀.gpr .r29)).writeW (slotA B (ecbSaveSlot 2))
      (s₀.gpr .r30)).writeW (slotA B (ecbSaveSlot 3)) (s₀.gpr .r31) := by
    rw [u₆.mem, u₅.mem, u₄.mem, u₃.mem, u₂.mem, u₅.gpr, u₄.gpr, u₃.gpr, u₂.gpr, u₁.mem, u₁.gpr, v₁ .r28 (by decide), v₁ .r29 (by decide), v₁ .r30 (by decide),
      v₁ .r31 (by decide)]
  obtain m₁₀ : s₁₀.mem = s₆.mem := by rw [u₁₀.mem, u₉.mem, u₈.mem, u₇.mem]
  obtain sep : ∀ i j, i < modeSlots → j < modeSlots → i ≠ j →
      Region.Disjoint ⟨slotA B i, 8⟩ ⟨slotA B j, 8⟩ := fun i j hi hj hne => slot_sep ht8 hi hj hne
  obtain c : ∀ k, slots ≤ k → k < slots + 5 → (savedR B).Contains (slotA B k) (64 / 8) := fun k h1 h2 =>
    VG.Offset.contains B (by omega_using [h1]) (by omega_using [h2]) (by decide)
  refine ⟨?_, ?_, ?_, ?_, fun r h0 h5 h28 h30 h31 => ?_, by rw [u₁₀.rd, u₉.rd, u₈.rd, u₇.rd, u₆.rd, u₅.rd, u₄.rd,
      u₃.rd, u₂.rd, u₁.rd], by rw [u₁₀.wr, u₉.wr, u₈.wr, u₇.wr, u₆.wr, u₅.wr, u₄.wr, u₃.wr, u₂.wr, u₁.wr],
    ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [u₁₀.gpr, u₉.other _ (by decide), u₈.other _ (by decide), u₇.other _ (by decide), g₆, v₁ _ (by decide), hB]
  · rw [u₁₀.other _ (by decide), u₉.other _ (by decide), u₈.other _ (by decide), u₇.gpr, g₆, v₁ _ (by decide)]
  · rw [u₁₀.other _ (by decide), u₉.other _ (by decide), u₈.gpr, u₇.other _ (by decide), g₆, v₁ _ (by decide)]
  · rw [u₁₀.other _ (by decide), u₉.gpr, u₈.other _ (by decide), u₇.other _ (by decide), g₆, v₁ _ (by decide)]
  · rw [u₁₀.other r h5, u₉.other r h31, u₈.other r h30, u₇.other r h28, g₆, v₁ r h0]
  · rw [m₁₀, m₆, readW_sep64 (sep _ _ (by decide) (by decide) (by decide)),
      readW_sep64 (sep _ _ (by decide) (by decide) (by decide)), readW_sep64 (sep _ _ (by decide) (by decide) (by decide)),
      readW_sep64 (sep _ _ (by decide) (by decide) (by decide)), Mem.readW_writeW_self64]
  · rw [m₁₀, m₆, readW_sep64 (sep _ _ (by decide) (by decide) (by decide)),
      readW_sep64 (sep _ _ (by decide) (by decide) (by decide)), readW_sep64 (sep _ _ (by decide) (by decide) (by decide)),
      Mem.readW_writeW_self64]
  · rw [m₁₀, m₆, readW_sep64 (sep _ _ (by decide) (by decide) (by decide)),
      readW_sep64 (sep _ _ (by decide) (by decide) (by decide)), Mem.readW_writeW_self64]
  · rw [m₁₀, m₆, readW_sep64 (sep _ _ (by decide) (by decide) (by decide)), Mem.readW_writeW_self64]
  · rw [m₁₀, m₆, Mem.readW_writeW_self64]
  · rw [m₁₀, m₆]
    exact ((((((Frame.refl _ _).writeW List.mem_cons_self _ (c _ (by decide) (by decide))).writeW List.mem_cons_self _
      (c _ (by decide) (by decide))).writeW List.mem_cons_self _ (c _ (by decide) (by decide))).writeW
      List.mem_cons_self _ (c _ (by decide) (by decide))).writeW List.mem_cons_self _ (c _ (by decide) (by decide)))

/-! ### The groups -/

/-- Block `j` of the data at `D` in `m₀`, transformed. -/
def outB (d : Dir) (K : Spec.Camellia.Subkeys) (m₀ : Mem) (D : Addr) (j : Nat) : Spec.Camellia.Block :=
  blockFn K (specDir d) (Spec.Camellia.blockAt m₀ (D + BitVec.ofNat 64 (16 * j)))

/-- What the groups need of the arguments. -/
structure GPre (s₀ : State) (B D : Addr) (N : Nat) : Prop where
  scr : (⟨B, 8 * modeSlots⟩ : Region) ∈ s₀.wr
  dat : (⟨D, 16 * N⟩ : Region) ∈ s₀.wr
  sep : Region.Disjoint ⟨D, 16 * N⟩ ⟨B, 8 * modeSlots⟩
  fitB : B.toNat + 8 * modeSlots ≤ 2 ^ 64
  fitD : D.toNat + 16 * N ≤ 2 ^ 64

/-- The memory the groups keep: the scratch buffer's slots and the data. -/
structure GMem (d : Dir) (s₀ : State) (B D : Addr) (N R : Nat) (w : List (BitVec 64)) (j : Nat) (s : State) : Prop where
  ready : Ready d s B s₀.wr (R, w)
  saved : SavedAt s₀ B s.mem
  data : DInv s₀.mem s.mem D N j (outB d (Spec.Camellia.subkeysOfWords R w) s₀.mem D)
  frame : Frame [⟨B, 8 * modeSlots⟩, ⟨D, 16 * N⟩] s₀.mem s.mem
  keep : ∀ r ∈ kept, r ≠ .r28 → r ≠ .r30 → r ≠ .r31 → s.gpr r = s₀.gpr r
  b : s.gpr .r5 = B
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr

/-- Before a group, with `j` blocks done. -/
structure GInv (d : Dir) (s₀ : State) (B D : Addr) (N R : Nat) (w : List (BitVec 64)) (j : Nat) (s : State) : Prop
    extends GMem d s₀ B D N R w j s where
  r30 : s.gpr .r30 = BitVec.ofNat 64 (N - j)
  r31 : s.gpr .r31 = D + BitVec.ofNat 64 (16 * j)
  lt : j < N

theorem byte_of_bytesAt (m : Mem) (p : Addr) {u : Nat} (hu : u < 16) :
    m (p + BitVec.ofNat 64 u) = (Spec.Aes.bytesAt m p 16).getD u 0 := by
  simp [Spec.Aes.bytesAt, hu]

theorem block_getD (v : Spec.Camellia.Block) (u : Nat) : v.toList.getD u 0 = v.getD u 0 := by
  by_cases hu : u < 16
  · simp [Vector.getD, hu]
  · simp [Vector.getD, hu]


private theorem not_contains_offE (b : Addr) {t e n : Nat} (h : t < e ∨ e + n ≤ t) (ht : t < 2 ^ 64) (hn : 0 < n)
    (he : e + n ≤ 2 ^ 64) : ¬ (⟨b + BitVec.ofNat 64 e, n⟩ : Region).Contains (b + BitVec.ofNat 64 t) 1 := by
  simp only [Region.Contains]; intro hc
  rw [VG.Offset.add_sub_add_left] at hc
  exact VG.Offset.not_lt_sub_ofNat h ht hn he (by omega_using [hc])

theorem bytesAt_getD (m : Mem) (p : Addr) {u : Nat} (hu : u < 16) :
    (Spec.Aes.bytesAt m p 16).getD u 0 = m (p + BitVec.ofNat 64 u) := by
  simp [Spec.Aes.bytesAt, hu]

/-- A group's memory: its blocks copied to the tail buffer, transformed there,
and copied back. -/
theorem group_data (d : Dir) {K : Spec.Camellia.Subkeys} {m₀ m m₃ m₄ m₇ : Mem} {B D : Addr} {N j c : Nat}
    (hfD : D.toNat + 16 * N ≤ 2 ^ 64) (hjc : 16 * j + 16 * c ≤ 16 * N) (hc8 : c ≤ 8)
    (hsep : Region.Disjoint ⟨D, 16 * N⟩ ⟨B, 8 * modeSlots⟩)
    (hD : DInv m₀ m D N j (outB d K m₀ D))
    (f₃ : Frame [⟨slotA B tailSlot, 16 * c⟩] m m₃)
    (cp₃ : ∀ t < 16 * c, m₃ (slotA B tailSlot + BitVec.ofNat 64 t) = m (D + BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 t))
    (f₄ : Frame [coreRegion (dirCore d) B] m₃ m₄)
    (cr₄ : ∀ b < 8, Spec.Aes.bytesAt m₄ (slotA B tailSlot + BitVec.ofNat 64 (4 * 4 * b)) (4 * 4) =
      dirCipher d K (Spec.Aes.bytesAt m₃ (slotA B tailSlot + BitVec.ofNat 64 (4 * 4 * b)) (4 * 4)))
    (f₇ : Frame [⟨D + BitVec.ofNat 64 (16 * j), 16 * c⟩] m₄ m₇)
    (cp₇ : ∀ t < 16 * c, m₇ (D + BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 t) = m₄ (slotA B tailSlot + BitVec.ofNat 64 t)) :
    DInv m₀ m₇ D N (j + c) (outB d K m₀ D) := by
  intro i hin
  by_cases hin1 : 16 * j ≤ i ∧ i < 16 * j + 16 * c
  · obtain ⟨hl, hh⟩ := hin1
    let t := i - 16 * j
    obtain ht : t < 16 * c := by omega_arith
    obtain hb : t / 16 < 8 := by omega_arith
    obtain hu : t % 16 < 16 := Nat.mod_lt _ (by decide)
    rw [show D + BitVec.ofNat 64 i = D + BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 t by
        rw [VG.Offset.add_add, show 16 * j + t = i by omega_arith],
      cp₇ t ht, ite_eq_left (show i < 16 * (j + c) by omega_arith),
      show i / 16 = j + t / 16 by omega_arith, show i % 16 = t % 16 by omega_arith,
      show slotA B tailSlot + BitVec.ofNat 64 t =
        slotA B tailSlot + BitVec.ofNat 64 (4 * 4 * (t / 16)) + BitVec.ofNat 64 (t % 16) by
        simp only [slotA, VG.Offset.add_add]
        exact congrArg (fun x => B + BitVec.ofNat 64 x) (by omega_arith),
      ← bytesAt_getD m₄ (slotA B tailSlot + BitVec.ofNat 64 (4 * 4 * (t / 16))) hu, cr₄ _ hb, dirCipher_bytes, block_getD]
    simp only [outB]
    refine congrArg (fun b => (blockFn K (specDir d) b).getD (t % 16) 0) ?_
    apply Vector.ext; intro u hu'
    simp only [Spec.Camellia.blockAt, Vector.getElem_ofFn]
    rw [VG.Offset.add_add, cp₃ _ (by omega_arith), VG.Offset.add_add,
      hD _ (by omega_arith), ite_eq_right (by omega_arith), VG.Offset.add_add,
      show 16 * j + (4 * 4 * (t / 16) + u) = 16 * (j + t / 16) + u by omega_arith]
  · obtain hout : ∀ r ∈ [(⟨D + BitVec.ofNat 64 (16 * j), 16 * c⟩ : Region)], ¬ r.Contains (D + BitVec.ofNat 64 i) 1 :=
      fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        by_cases hc0 : c = 0
        · subst hc0; simp [Region.Contains]
        · exact not_contains_offE D (by omega_arith) (by omega_arith) (by omega_arith) (by omega_arith)
    obtain hT : Region.Sub ⟨slotA B tailSlot, 16 * c⟩ ⟨B, 8 * modeSlots⟩ :=
      VG.Offset.sub_base B (by rw [modeSlots_val, tailSlot_eq]; omega_arith)
    obtain hC : Region.Sub (coreRegion (dirCore d) B) ⟨B, 8 * modeSlots⟩ :=
      Region.sub_prefix (by show 8 * slots ≤ 8 * modeSlots; decide)
    rw [f₇ _ hout,
      f₄.bytes (R := ⟨D, 16 * N⟩) (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr; exact hsep.sub_right hC) (by simp only; omega_arith) hin,
      f₃.bytes (R := ⟨D, 16 * N⟩) (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr; exact hsep.sub_right hT) (by simp only; omega_arith) hin,
      hD i hin]
    by_cases h2 : i < 16 * j
    · rw [ite_eq_left h2, ite_eq_left (show i < 16 * (j + c) by omega_arith)]
    · rw [ite_eq_right h2, ite_eq_right (show ¬ i < 16 * (j + c) by omega_arith)]

theorem kept_groups : ∀ r ∈ kept, r ≠ .r4 ∧ r ≠ .r9 ∧ r ≠ .r10 ∧ r ≠ .r11 ∧ r ≠ .r12 := by decide

/-- One group: `c` blocks, eight or the last one to seven. -/
theorem ecbGroup_wp (d : Dir) {s₀ : State} {B D : Addr} {N R : Nat} {w : List (BitVec 64)} (hp : GPre s₀ B D N)
    {j : Nat} {s : State} (hi : GInv d s₀ B D N R w j s) :
    WP isa ecbGroup s fun s' => (N - j ≤ 8 ∧ s'.gpr .r30 = 0 ∧ GMem d s₀ B D N R w N s') ∨
      (8 < N - j ∧ s'.gpr .r30 ≠ 0 ∧ GInv d s₀ B D N R w (j + 8) s') := by
  obtain hfB : B.toNat + 8 * 422 ≤ 2 ^ 64 := hp.fitB
  obtain hfD := hp.fitD
  obtain hj := hi.lt
  let v := N - j
  let c := min v 8
  obtain hv : v < 2 ^ 64 := by omega_arith
  obtain hc0 : 0 < c := by omega_arith
  obtain hc8 : c ≤ 8 := by omega_arith
  obtain hjc : 16 * j + 16 * c ≤ 16 * N := by omega_arith
  let X := D + BitVec.ofNat 64 (16 * j)
  let T := slotA B tailSlot
  obtain hwS : (⟨B, 8 * modeSlots⟩ : Region) ∈ s.wr := by rw [hi.wr]; exact hp.scr
  obtain hwD : (⟨D, 16 * N⟩ : Region) ∈ s.wr := by rw [hi.wr]; exact hp.dat
  obtain inT : ∀ {t : State}, t.wr = s.wr → ∀ u, u < 16 → InRegions t.wr (T + BitVec.ofNat 64 (8 * u)) 8 :=
    fun e u hu => ⟨_, by rw [e]; exact hwS, by
      show (⟨B, 8 * modeSlots⟩ : Region).Contains (B + BitVec.ofNat 64 (8 * tailSlot) + BitVec.ofNat 64 (8 * u)) 8
      rw [VG.Offset.add_add, modeSlots_val, tailSlot_eq]
      exact VG.Offset.contains_base B (by omega_arith) (by omega_arith)⟩
  obtain inX : ∀ {t : State}, t.wr = s.wr → ∀ u, u < 2 * c → InRegions t.wr (X + BitVec.ofNat 64 (8 * u)) 8 :=
    fun e u hu => ⟨_, by rw [e]; exact hwD, by
      show (⟨D, 16 * N⟩ : Region).Contains (D + BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 (8 * u)) 8
      rw [VG.Offset.add_add]
      exact VG.Offset.contains_base D (by omega_arith) (by omega_arith)⟩
  obtain sepXT : Region.Disjoint ⟨X, 16 * c⟩ ⟨T, 16 * c⟩ :=
    (hp.sep.sub_left (VG.Offset.sub_base D (by omega_arith))).sub_right
      (VG.Offset.sub_base B (by rw [modeSlots_val, tailSlot_eq]; omega_arith))
  obtain tailSub : Region.Sub ⟨T, 16 * c⟩ (blkRegion (dirCore d) B) := Region.sub_prefix (by
    show 16 * c ≤ 4 * 4 * 8; omega_arith)
  obtain dataCore : Region.Disjoint (coreRegion (dirCore d) B) ⟨X, 16 * c⟩ :=
    (hp.sep.sub_left (VG.Offset.sub_base D (by omega_arith))).symm.sub_left
      (Region.sub_prefix (by show 8 * slots ≤ 8 * modeSlots; decide))
  unfold ecbGroup
  -- The group's blocks to the tail buffer.
  refine WP.seq (WP.mono (groupCount_wp hi.r30 hv) fun s₁ ⟨c₁, o₁, m₁, rd₁, wr₁⟩ => ?_)
  refine WP.seq (wp_mr fun s₂a u₂a => wp_addi (by decide) (by decide) fun s₂b u₂b => wp_mr fun s₂ u₂ => wp_nil ?_)
  obtain g₂ : ∀ r, r ≠ .r9 → r ≠ .r10 → r ≠ .r11 → r ≠ .r12 → r ≠ .r4 → s₂.gpr r = s.gpr r :=
    fun r h9 h10 h11 h12 h4 => by rw [u₂.other r h11, u₂b.other r h10, u₂a.other r h9, o₁ r h12 h4]
  obtain rd₂ : s₂.rd = s.rd := by rw [u₂.rd, u₂b.rd, u₂a.rd, rd₁]
  obtain wr₂ : s₂.wr = s.wr := by rw [u₂.wr, u₂b.wr, u₂a.wr, wr₁]
  obtain mem₂ : s₂.mem = s.mem := by rw [u₂.mem, u₂b.mem, u₂a.mem, m₁]
  refine WP.seq (WP.mono (copy_wp hc0 hc8
    (by rw [u₂.other _ (by decide), u₂b.other _ (by decide), u₂a.gpr, o₁ _ (by decide) (by decide), hi.r31])
    (by rw [u₂.other _ (by decide), u₂b.gpr, u₂a.other _ (by decide), o₁ _ (by decide) (by decide), hi.b])
    (by rw [u₂.gpr, u₂b.other _ (by decide), u₂a.other _ (by decide), c₁])
    (fun u hu => by obtain ⟨r, hr, hc⟩ := inX wr₂ u hu; exact ⟨r, List.mem_append_right _ hr, hc⟩)
    (fun u hu => inT wr₂ u (by omega_arith)) sepXT) fun s₃ ⟨cp₃, f₃, g₃, rd₃, wr₃⟩ => ?_)
  obtain k₃ : KeptBut s s₃ := fun r hr _ _ _ => by
    obtain ⟨h4, h9, h10, h11, h12⟩ := kept_groups r hr
    rw [g₃ r h9 h10 h11 h4, g₂ r h9 h10 h11 h12 h4]
  obtain f₃' : Frame [⟨T, 16 * c⟩] s.mem s₃.mem := by rw [← mem₂]; exact f₃
  obtain ready₃ : Ready d s₃ B s₀.wr (R, w) := ready_frame hi.ready k₃ f₃' fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr; exact .inr tailSub
  obtain b₃ : s₃.gpr .r5 = B := by rw [g₃ _ (by decide) (by decide) (by decide) (by decide), g₂ _ (by decide)
    (by decide) (by decide) (by decide) (by decide), hi.b]
  -- `vg_camellia_crypt_prepared`.
  refine WP.seq (WP.mono (Mode.crypt_wp d b₃ ⟨by rw [wr₃, wr₂]; exact hwS, hp.fitB⟩ ready₃)
    fun s₄ ⟨b₄, kp₄, ready₄, f₄, cr₄, rd₄, wr₄⟩ => ?_)
  obtain keep₃ : ∀ r ∈ kept, s₃.gpr r = s.gpr r := fun r hr => by
    obtain ⟨h4, h9, h10, h11, h12⟩ := kept_groups r hr
    rw [g₃ r h9 h10 h11 h4, g₂ r h9 h10 h11 h12 h4]
  obtain r30₄ : s₄.gpr .r30 = BitVec.ofNat 64 v := by rw [kp₄ _ (by decide), keep₃ _ (by decide), hi.r30]
  obtain r31₄ : s₄.gpr .r31 = X := by rw [kp₄ _ (by decide), keep₃ _ (by decide), hi.r31]
  -- The tail buffer back to the group's blocks.
  refine WP.seq (WP.mono (groupCount_wp r30₄ hv) fun s₅ ⟨c₅, o₅, m₅, rd₅, wr₅⟩ => ?_)
  refine WP.seq (wp_addi (by decide) (by decide) fun s₆a u₆a => wp_mr fun s₆b u₆b => wp_mr fun s₆ u₆ => wp_nil ?_)
  obtain wr₆ : s₆.wr = s.wr := by rw [u₆.wr, u₆b.wr, u₆a.wr, wr₅, wr₄, wr₃, wr₂]
  obtain mem₆ : s₆.mem = s₄.mem := by rw [u₆.mem, u₆b.mem, u₆a.mem, m₅]
  refine WP.seq (WP.mono (copy_wp (X := T) (Y := X) hc0 hc8
    (by rw [u₆.other _ (by decide), u₆b.other _ (by decide), u₆a.gpr, o₅ _ (by decide) (by decide), b₄])
    (by rw [u₆.other _ (by decide), u₆b.gpr, u₆a.other _ (by decide), o₅ _ (by decide) (by decide), r31₄])
    (by rw [u₆.gpr, u₆b.other _ (by decide), u₆a.other _ (by decide), c₅])
    (fun u hu => by obtain ⟨r, hr, hc⟩ := inT wr₆ u (by omega_arith); exact ⟨r, List.mem_append_right _ hr, hc⟩)
    (fun u hu => inX wr₆ u hu) sepXT.symm) fun s₇ ⟨cp₇, f₇, g₇, rd₇, wr₇⟩ => ?_)
  obtain keep₇ : ∀ r, r ≠ .r9 → r ≠ .r10 → r ≠ .r11 → r ≠ .r12 → r ≠ .r4 → s₇.gpr r = s₄.gpr r :=
    fun r h9 h10 h11 h12 h4 => by
      rw [g₇ r h9 h10 h11 h4, u₆.other r h11, u₆b.other r h10, u₆a.other r h9, o₅ r h12 h4]
  obtain r12₇ : s₇.gpr .r12 = BitVec.ofNat 64 c := by
    rw [g₇ _ (by decide) (by decide) (by decide) (by decide), u₆.other _ (by decide), u₆b.other _ (by decide),
      u₆a.other _ (by decide), c₅]
  -- On to the next group.
  refine wp_sub fun s₈a u₈a => wp_addi (by decide) (by decide) fun s₈ u₈ => wp_nil ?_
  obtain mem₈ : s₈.mem = s₇.mem := by rw [u₈.mem, u₈a.mem]
  obtain rd₈ : s₈.rd = s₀.rd := by rw [u₈.rd, u₈a.rd, rd₇, u₆.rd, u₆b.rd, u₆a.rd, rd₅, rd₄, rd₃, rd₂, hi.rd]
  obtain wr₈ : s₈.wr = s₀.wr := by rw [u₈.wr, u₈a.wr, wr₇, wr₆, hi.wr]
  obtain keep₈ : ∀ r, r ≠ .r9 → r ≠ .r10 → r ≠ .r11 → r ≠ .r12 → r ≠ .r4 → r ≠ .r30 → r ≠ .r31 →
      s₈.gpr r = s₄.gpr r := fun r h9 h10 h11 h12 h4 h30 h31 => by
    rw [u₈.other r h31, u₈a.other r h30, keep₇ r h9 h10 h11 h12 h4]
  obtain r30₈ : s₈.gpr .r30 = BitVec.ofNat 64 (v - c) := by
    rw [u₈.other _ (by decide), u₈a.gpr, r12₇, keep₇ _ (by decide) (by decide) (by decide) (by decide) (by decide),
      r30₄, VG.Offset.ofNat_sub_ofNat (by omega_arith)]
  obtain r31₈ : s₈.gpr .r31 = D + BitVec.ofNat 64 (16 * j + 128) := by
    rw [u₈.gpr, u₈a.other _ (by decide), keep₇ _ (by decide) (by decide) (by decide) (by decide) (by decide),
      r31₄, VG.Offset.add_add]
  obtain f₇' : Frame [⟨X, 16 * c⟩] s₄.mem s₈.mem := by rw [mem₈, ← mem₆]; exact f₇
  obtain hT : Region.Sub ⟨T, 16 * c⟩ ⟨B, 8 * modeSlots⟩ :=
    VG.Offset.sub_base B (by rw [modeSlots_val, tailSlot_eq]; omega_arith)
  obtain hC : Region.Sub (coreRegion (dirCore d) B) ⟨B, 8 * modeSlots⟩ :=
    Region.sub_prefix (by show 8 * slots ≤ 8 * modeSlots; decide)
  obtain hXD : Region.Sub ⟨X, 16 * c⟩ ⟨D, 16 * N⟩ := VG.Offset.sub_base D (by omega_arith)
  obtain hSv : Region.Sub (savedR B) ⟨B, 8 * modeSlots⟩ :=
    VG.Offset.sub_base B (by rw [modeSlots_val]; decide)
  obtain gm : GMem d s₀ B D N R w (j + c) s₈ :=
    { ready := ready_frame ready₄ (fun r hr _ h30 h31 => by
          obtain ⟨h4, h9, h10, h11, h12⟩ := kept_groups r hr
          exact keep₈ r h9 h10 h11 h12 h4 h30 h31) f₇' fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr; exact .inl dataCore
      saved := by
        refine ((hi.saved.frame f₃' fun r hr => ?_).frame f₄ fun r hr => ?_).frame f₇' fun r hr => ?_ <;>
          simp only [List.mem_singleton] at hr <;> subst hr
        · exact VG.Offset.disjoint B (Or.inr (by rw [slots_eq, tailSlot_eq]; omega_arith))
            (by rw [slots_eq]; omega_arith) (by rw [tailSlot_eq]; omega_arith)
        · exact VG.Offset.disjoint_base B (Nat.le_refl _) (by rw [slots_eq]; omega_arith)
        · exact (hp.sep.symm.sub_left hSv).sub_right hXD
      data := by
        rw [mem₈]
        exact group_data d hfD hjc hc8 hp.sep hi.data f₃' (fun t ht => by rw [cp₃ t ht, mem₂]) f₄ cr₄
          (by rw [← mem₆]; exact f₇) (fun t ht => by rw [cp₇ t ht, mem₆])
      frame := hi.frame.trans (by
        rw [mem₈]
        refine ((f₃'.sub fun r hr => ⟨_, List.mem_cons_self, ?_⟩).trans
          (f₄.sub fun r hr => ⟨_, List.mem_cons_self, ?_⟩)).trans
          ((show Frame [⟨X, 16 * c⟩] s₄.mem s₇.mem by rw [← mem₆]; exact f₇).sub
            fun r hr => ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩) <;>
          simp only [List.mem_singleton] at hr <;> subst hr
        exacts [hT, hC, hXD])
      keep := fun r hr h28 h30 h31 => by
        obtain ⟨h4, h9, h10, h11, h12⟩ := kept_groups r hr
        rw [keep₈ r h9 h10 h11 h12 h4 h30 h31, kp₄ r hr, keep₃ r hr, hi.keep r hr h28 h30 h31]
      b := by
        rw [u₈.other _ (by decide), u₈a.other _ (by decide),
          keep₇ _ (by decide) (by decide) (by decide) (by decide) (by decide), b₄]
      rd := rd₈
      wr := wr₈ }
  by_cases hlt : v ≤ 8
  · obtain hn : j + c = N := by omega_arith
    rw [hn] at gm
    exact .inl ⟨hlt, by rw [r30₈, show v - c = 0 by omega_arith]; rfl, gm⟩
  · obtain hc : j + c = j + 8 := by omega_arith
    rw [hc] at gm
    refine .inr ⟨by omega_arith, fun h => ?_, { gm with
      r30 := by rw [r30₈, show v - c = N - (j + 8) by omega_arith]
      r31 := by rw [r31₈, show 16 * j + 128 = 16 * (j + 8) by omega_arith]
      lt := by omega_arith }⟩
    have hne : v - c ≠ 0 := by omega_arith
    rw [r30₈] at h
    apply hne
    have := congrArg BitVec.toNat h
    rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_arith)] at this

/-! ### The whole function -/

theorem exit_wp {s₀ s : State} {B : Addr} (hB : s.gpr .r5 = B) (hS : ScrIn s B modeSlots)
    (hsv : SavedAt s₀ B s.mem) :
    WP isa (.block ecbExit) s fun t => t.lr = s₀.lr ∧ t.gpr .r28 = s₀.gpr .r28 ∧ t.gpr .r29 = s₀.gpr .r29 ∧
      t.gpr .r30 = s₀.gpr .r30 ∧ t.gpr .r31 = s₀.gpr .r31 ∧
      (∀ r, r ≠ .r0 → r ≠ .r28 → r ≠ .r29 → r ≠ .r30 → r ≠ .r31 → t.gpr r = s.gpr r) ∧ t.mem = s.mem := by
  simp only [ecbExit]
  refine wp_ld (a := slotA B (ecbSaveSlot 0)) (by decide) ⟨by decide, by decide⟩ (by rw [hB])
    (slot_in hS ht8 (by decide)) fun t₁ u₁ => ?_
  refine wp_ld (a := slotA B (ecbSaveSlot 1)) (by decide) ⟨by decide, by decide⟩
    (by rw [u₁.other _ (by decide), hB]) (by rw [u₁.rd, u₁.wr]; exact slot_in hS ht8 (by decide)) fun t₂ u₂ => ?_
  refine wp_ld (a := slotA B (ecbSaveSlot 2)) (by decide) ⟨by decide, by decide⟩
    (by rw [u₂.other _ (by decide), u₁.other _ (by decide), hB])
    (by rw [u₂.rd, u₂.wr, u₁.rd, u₁.wr]; exact slot_in hS ht8 (by decide)) fun t₃ u₃ => ?_
  refine wp_ld (a := slotA B (ecbSaveSlot 3)) (by decide) ⟨by decide, by decide⟩
    (by rw [u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide), hB])
    (by rw [u₃.rd, u₃.wr, u₂.rd, u₂.wr, u₁.rd, u₁.wr]; exact slot_in hS ht8 (by decide)) fun t₄ u₄ => ?_
  refine wp_ld (a := slotA B ecbLrSlot) (by decide) ⟨by decide, by decide⟩
    (by rw [u₄.other _ (by decide), u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide), hB])
    (by rw [u₄.rd, u₄.wr, u₃.rd, u₃.wr, u₂.rd, u₂.wr, u₁.rd, u₁.wr]; exact slot_in hS ht8 (by decide))
    fun t₅ u₅ => ?_
  refine wp_mtlr (wp_nil ?_)
  obtain m₄ : t₄.mem = s.mem := by rw [u₄.mem, u₃.mem, u₂.mem, u₁.mem]
  refine ⟨?_, ?_, ?_, ?_, ?_, fun r h0 h28 h29 h30 h31 => ?_, ?_⟩
  · show t₅.gpr .r0 = _
    rw [u₅.gpr, m₄, hsv.lr]
  · show t₅.gpr .r28 = _
    rw [u₅.other _ (by decide), u₄.other _ (by decide), u₃.other _ (by decide), u₂.other _ (by decide), u₁.gpr,
      hsv.r28]
  · show t₅.gpr .r29 = _
    rw [u₅.other _ (by decide), u₄.other _ (by decide), u₃.other _ (by decide), u₂.gpr, u₁.mem, hsv.r29]
  · show t₅.gpr .r30 = _
    rw [u₅.other _ (by decide), u₄.other _ (by decide), u₃.gpr, u₂.mem, u₁.mem, hsv.r30]
  · show t₅.gpr .r31 = _
    rw [u₅.other _ (by decide), u₄.gpr, u₃.mem, u₂.mem, u₁.mem, hsv.r31]
  · show t₅.gpr r = _
    rw [u₅.other r h0, u₄.other r h31, u₃.other r h30, u₂.other r h29, u₁.other r h28]
  · show t₅.mem = _
    rw [u₅.mem, m₄]

/-- The groups, if there are any blocks. -/
theorem loops_wp (d : Dir) {s₀ : State} {B D : Addr} {N R : Nat} {w : List (BitVec 64)} (hp : GPre s₀ B D N)
    {s : State} (h0 : GMem d s₀ B D N R w 0 s) (r30 : s.gpr .r30 = BitVec.ofNat 64 N) (r31 : s.gpr .r31 = D)
    (hN : N < 2 ^ 64) :
    WP isa (.ite (.zero .d .r30) (.block []) (.loop ecbGroup (.nonzero .d .r30))) s
      (GMem d s₀ B D N R w N) := by
  refine WP.ite (decide (N = 0)) (eval_zero_ofNat s .r30 hN r30) (fun h => wp_nil ?_) (fun h => ?_)
  · obtain hz : N = 0 := of_decide_eq_true h
    subst hz; exact h0
  · obtain hN0 : N ≠ 0 := of_decide_eq_false h
    refine WP.loop (fun n s => ∃ j, n = N - j ∧ GInv d s₀ B D N R w j s)
      (fun n s ⟨j, hn, hi⟩ => WP.mono (ecbGroup_wp d hp hi) fun s' h' => ?_) N s
      ⟨0, rfl, { h0 with r30 := by rw [r30, Nat.sub_zero], r31 := by rw [r31]; simp, lt := by omega_arith }⟩
    rcases h' with ⟨_, hz, gm⟩ | ⟨hlt, hnz, gi⟩
    · exact .inl ⟨by rw [eval_nonzero, hz]; rfl, gm⟩
    · exact .inr ⟨by rw [eval_nonzero]; exact congrArg some (bne_iff_ne.mpr hnz), N - (j + 8), by omega_arith, j + 8, rfl, gi⟩

theorem ofNat_toNat64 (x : BitVec 64) : BitVec.ofNat 64 x.toNat = x := by simp

theorem ecb_wp (d : Dir) {s₀ : State} (hs : (ecbPPC64LE d).pre s₀) :
    WP isa (ecb d) s₀ fun s' => abiPreserved s₀ s' ∧ (ecbPPC64LE d).post s₀ s' := by
  obtain ⟨hrd, hwr, dKD, dKS, dDS, fK, fD, fB, hR4⟩ := hs
  obtain hfB : (s₀.gpr .r7).toNat + 8 * 422 ≤ 2 ^ 64 := fB
  obtain hS₀ : ScrIn s₀ (s₀.gpr .r7) modeSlots := ⟨by rw [hwr]; exact List.mem_cons_of_mem _ List.mem_cons_self, fB⟩
  obtain hp : GPre s₀ (s₀.gpr .r7) (s₀.gpr .r5) (s₀.gpr .r6).toNat :=
    ⟨hS₀.wr, by rw [hwr]; exact List.mem_cons_self, dDS, fB, fD⟩
  obtain hC : Region.Sub (coreRegion (dirCore d) (s₀.gpr .r7)) ⟨s₀.gpr .r7, 8 * modeSlots⟩ :=
    Region.sub_prefix (by show 8 * slots ≤ 8 * modeSlots; decide)
  obtain hSv : Region.Sub (savedR (s₀.gpr .r7)) ⟨s₀.gpr .r7, 8 * modeSlots⟩ :=
    VG.Offset.sub_base _ (by rw [modeSlots_val]; decide)
  refine WP.sp_intro ?_
  unfold ecb
  refine WP.seq (WP.mono (entry_wp rfl hS₀) fun s₁ ⟨b₁, r28₁, r30₁, r31₁, o₁, rd₁, wr₁, sv₁, f₁⟩ => ?_)
  refine WP.seq (WP.mono (Mode.prepare_wp d (rs := s₀.wr) (k := ((s₀.gpr .r4).toNat,
      schedWords s₁.mem (s₀.gpr .r3) (s₀.gpr .r4).toNat)) b₁
    ⟨by rw [wr₁]; exact hS₀.wr, fB⟩ hS₀.wr
    ⟨s₀.gpr .r3, by rw [o₁ _ (by decide) (by decide) (by decide) (by decide) (by decide)],
      by rw [r28₁, ofNat_toNat64], hR4, rfl, by rw [rd₁, hrd]; exact List.mem_cons_self, fK, fun r hr => by
        rw [hwr] at hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact dKD
        · exact dKS⟩) fun s₂ ⟨ready₂, b₂, kp₂, f₂, rd₂, wr₂⟩ => ?_)
  obtain keep₂ : ∀ r ∈ kept, r ≠ .r28 → r ≠ .r30 → r ≠ .r31 → s₂.gpr r = s₀.gpr r := fun r hr h28 h30 h31 => by
    obtain h0 : r ≠ .r0 := fun e => by subst e; exact absurd hr (by decide)
    obtain h5 : r ≠ .r5 := fun e => by subst e; exact absurd hr (by decide)
    rw [kp₂ r hr, o₁ r h0 h5 h28 h30 h31]
  obtain gm₀ : GMem d s₀ (s₀.gpr .r7) (s₀.gpr .r5) (s₀.gpr .r6).toNat (s₀.gpr .r4).toNat
      (schedWords s₁.mem (s₀.gpr .r3) (s₀.gpr .r4).toNat) 0 s₂ :=
    { ready := ready₂
      saved := sv₁.frame f₂ fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact VG.Offset.disjoint_base _ (Nat.le_refl _) (by rw [slots_eq]; omega_arith)
      data := fun i hi => by
        rw [ite_eq_right (by omega_arith),
          f₂.bytes (R := ⟨s₀.gpr .r5, 16 * (s₀.gpr .r6).toNat⟩) (fun r hr => by
            simp only [List.mem_singleton] at hr; subst hr; exact dDS.sub_right hC) (by simp only; omega_arith) hi,
          f₁.bytes (R := ⟨s₀.gpr .r5, 16 * (s₀.gpr .r6).toNat⟩) (fun r hr => by
            simp only [List.mem_singleton] at hr; subst hr; exact dDS.sub_right hSv) (by simp only; omega_arith) hi]
      frame := (f₁.sub fun r hr => ⟨_, List.mem_cons_self, by
          simp only [List.mem_singleton] at hr; subst hr; exact hSv⟩).trans
        (f₂.sub fun r hr => ⟨_, List.mem_cons_self, by
          simp only [List.mem_singleton] at hr; subst hr; exact hC⟩)
      keep := keep₂
      b := b₂
      rd := by rw [rd₂, rd₁]
      wr := by rw [wr₂, wr₁] }
  refine WP.seq (WP.mono (loops_wp d hp gm₀
    (by rw [kp₂ _ (by decide), r30₁, ofNat_toNat64]) (by rw [kp₂ _ (by decide), r31₁]) (s₀.gpr .r6).isLt)
    fun s₃ g₃ => ?_)
  refine WP.mono (exit_wp g₃.b ⟨by rw [g₃.wr]; exact hS₀.wr, fB⟩ g₃.saved)
    fun t ⟨lr, t28, t29, t30, t31, to, tm⟩ hsp => ⟨⟨fun r hr => ?_, hsp, lr⟩, ?_⟩
  · by_cases e28 : r = .r28
    · subst e28; exact t28
    by_cases e29 : r = .r29
    · subst e29; exact t29
    by_cases e30 : r = .r30
    · subst e30; exact t30
    by_cases e31 : r = .r31
    · subst e31; exact t31
    obtain h0 : r ≠ .r0 := fun e => by subst e; exact absurd hr (by decide)
    rw [to r h0 e28 e29 e30 e31, g₃.keep r (List.mem_cons_of_mem _ hr) e28 e30 e31]
  · obtain hK : Spec.Camellia.subkeysOfWords (s₀.gpr .r4).toNat
        (schedWords s₁.mem (s₀.gpr .r3) (s₀.gpr .r4).toNat) =
        Spec.Camellia.subkeysAt s₀.mem (s₀.gpr .r3) (s₀.gpr .r4).toNat :=
      Proof.Camellia.subkeysAt_congr (by rcases hR4 with h | h <;> rw [h] <;> decide) fun i hi =>
        f₁.bytes (R := ⟨s₀.gpr .r3, 272⟩) (fun r hr => by
          simp only [List.mem_singleton] at hr; subst hr; exact dKS.sub_right hSv) (by simp only; omega_arith) hi
    show Spec.Camellia.blocksAt t.mem _ _ = _
    rw [tm, blocksAt_of_dinv g₃.data, Proof.Camellia.ecb_eq, ← hK]
    simp only [Spec.Camellia.blocksAt, List.map_map]
    exact List.map_congr_left fun i _ => rfl

end

theorem ecb_correct (dir : Dir) (s : State) (hs : (ecbPPC64LE dir).pre s) :
    ∃ t s', Exec isa (ecb dir) s t s' ∧ abiPreserved s s' ∧ (ecbPPC64LE dir).post s s' :=
  ecb_wp dir hs

/-- A state satisfying the precondition (one block). -/
def ecbSat : State where
  gpr r := match r with
    | .r3 => 0x1000 | .r4 => 18 | .r5 => 0x3000 | .r6 => 1 | .r7 => 0x4000 | _ => 0
  lr := 0
  sp := 0x8000
  mem _ := 0
  rd := [⟨0x1000, 272⟩]
  wr := [⟨0x3000, 16⟩, ⟨0x4000, 8 * 422⟩]

theorem ecb_verified (dir : Dir) :
    Verified target (ecb dir) (Proof.Camellia.ecbScratchContract abi (specDir dir) modeSlots) :=
  Verified.of_correct (ecb_correct dir) (ecb_ct dir) (by
    cases dir <;>
    sig_implies [Proof.Camellia.ecbScratchContract, Proof.Camellia.ecbScratchSig, Spec.Camellia.ecbSig,
      Spec.Camellia.ecbPre, Proof.Camellia.ecbPostSk, ecbPPC64LE, specDir, abi, argRegs, modeSlots, slots] [ecbSat]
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

theorem ecbFrameSat_pre (d : Spec.Camellia.Direction) :
    ∃ s, (Proof.Camellia.ecbContractSk abi d 3408).pre s := by
  implies_sat [Proof.Camellia.ecbContractSk, Spec.Camellia.ecbSig, Spec.Camellia.ecbPre, Proof.Camellia.ecbPostSk, abi,
    argRegs] [ecbFrameSat] using ecbFrameSat

/-- ECB in the direction `dir`, with its working space on the stack. -/
theorem ecb_framed (dir : Dir) :
    Verified target (Impl.StackScratch.PPC64LE.withStackScratchWiped 3408 .r7 422 (ecb dir))
      (Spec.Camellia.ecbContract abi (specDir dir) 3408) :=
  Proof.Camellia.ecb_of_sk <|
  Verified.stackScratchWiped (sig := Spec.Camellia.ecbSig) (nm := "scratch") (e := .u64)
    (n := 422) (pre := Spec.Camellia.ecbPre abi.ptrBits)
    (post := Proof.Camellia.ecbPostSk (specDir dir) abi.ptrBits) (wa := false) (stack := 0)
    (bytes := 3408) (words := 422) (by rw [← Proof.Camellia.ecbScratchContract_eq]; exact ecb_verified dir)
    (by decide) (by decide) (by decide) (Proof.Camellia.ecbPre_local _) (Proof.Camellia.ecbPost_local _ _)
    (Proof.Camellia.ecbPostOut_local _ _) (ecbFrameSat_pre _)

end VG.Proof.Camellia.PPC64LE
