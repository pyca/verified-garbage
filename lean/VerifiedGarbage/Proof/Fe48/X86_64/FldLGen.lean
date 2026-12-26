module

public import VerifiedGarbage.Proof.Fe48.X86_64.FldL
import VerifiedGarbage.Proof.Framework.X86_64.Reduce

-- separate module: the generic lane block generator's checks, which build in parallel with the plane's other parts

/-!
# FldL's blocks of the generator, and what the phases between them keep

`LanesK.genLinK`'s blocks as `BlkL.lin` (`BlkL.gen`: their masks and body), slots kept by `VsL`, and scalar arithmetic
(`alu`, `mov32`) that keeps the opmask registers, for loop counters between blocks.
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64

open VG VG.X86_64
open VG.Proof.P256.X86_64.Ifma
open VG.Impl.Fe48.X86_64
open VG.Impl.Fe48.X86_64.Lanes (OutV)

/-! ## The generator's blocks -/

/-- `genLinK mb ins outs` as a block with outputs `o`. -/
def BlkL.gen (o : List Out) (ins : List Nat) (outs : List OutV) : BlkL := .lin o (LanesK.genM6 ins outs) (LanesK.genM7 ins outs) (LanesK.genBody ins outs)

theorem genLinK_eq (mb : Nat) (ins : List Nat) (outs : List OutV) :
    LanesK.genLinK mb ins outs = kpre (LanesK.genM6 ins outs) (LanesK.genM7 ins outs) ++ LanesK.genBody ins outs := by
  rw [LanesK.genLinK, kpre, List.append_assoc]

/-! ## Slots kept -/

theorem HdS.keepL {m : Nat} [NeZero m] {P : Par} {U n : Nat} {zs : List (Nat × Nat)} {s₀ s : State} {a : EntS} {x : Fin m}
    (h : VsL { P with zs } s₀ s) (ha : Slot P.al n zs a.ent) (H : HdS U P.al n s₀ a x) : HdS U P.al n s a x := by
  have e : ∀ j < n, pl P.al s (a.b + j) a.k = pl P.al s₀ (a.b + j) a.k := by
    intro j hj
    obtain ⟨h1, h2, hz, h3⟩ := ha
    have h1 : 32 ≤ a.b := h1
    have h3 : a.k < 4 := h3
    unfold pl leafP
    rw [show Nat.blt (a.b + j) 32 = false from Bool.eq_false_iff.mpr fun hb => by have := Nat.blt_eq.mp hb; omega]
    show (s.mem.readW (s.gpr .rdi + BitVec.ofNat 64 (P.al + 32 * (a.b + j - 32) + 8 * a.k)) 64).toInt =
      (s₀.mem.readW (s₀.gpr .rdi + BitVec.ofNat 64 (P.al + 32 * (a.b + j - 32) + 8 * a.k)) 64).toInt
    rw [h.rdi]
    congr 1
    refine Mem.readW_congr fun i hi => h.mem _ fun w hw => ?_
    have hz := hz w hw
    have h2 : P.al + 32 * (a.b + n - 32) ≤ 2 ^ 20 := h2
    rw [VG.Proof.Mont.ofs, BitVec.add_assoc, ← BitVec.ofNat_add, Mem.sub_ofNat_toNat _ (by omega)]
    simp only [EntS.ent] at hz
    omega
  refine ⟨fun j hj => ?_, ?_⟩
  · rw [e j hj]; exact H.bd j hj
  · rw [← H.val]; exact congrArg _ (sumL_congr fun j hj => e j (List.mem_range.1 hj))

/-- Elements in slots outside the parts written are kept. -/
theorem HoldsS.keepL {m : Nat} [NeZero m] {P : Par} {U n : Nat} {zs : List (Nat × Nat)} {s₀ s : State} {K : List EntS}
    {x : Nat → Fin m} (h : VsL { P with zs } s₀ s) (hK : ∀ a ∈ K, Slot P.al n zs a.ent) (H : HoldsS U P.al n s₀ K x) :
    HoldsS U P.al n s K x := fun i hi =>
  HdS.keepL h (hK _ (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]; exact List.getElem_mem hi))
    (H i hi)

theorem VsL.mono {P : Par} {zs : List (Nat × Nat)} (hl : SubZ P.zs zs) {s₀ s : State} (h : VsL { P with zs } s₀ s) :
    VsL P s₀ s := by
  refine ⟨h.eq, h.gpr, h.kreg, fun x hx => h.mem x fun w hw => ?_⟩
  obtain ⟨z, hz, h1⟩ := hl w hw
  have := hx z hz
  omega

/-! ## Scalar arithmetic keeps the opmask registers -/

/-- Instructions of `alu` (general-purpose arithmetic). -/
def aluI : Instr → Bool
  | .alu .. | .mov32 .. | .mov .. | .store .. | .shift .. => true
  | _ => false

theorem exec_kreg {i : Instr} (hi : aluI i = true) {s t : State} (h : exec i s = some t) : t.kreg = s.kreg := by
  cases i <;> simp only [aluI, Bool.false_eq_true] at hi
  all_goals simp only [reduceExec, Option.map_eq_some_iff] at h
  all_goals first
    | (obtain ⟨v, -, rfl⟩ := h; rfl)
    | (simp only [Option.some.injEq] at h; subst h; rfl)
    | (unfold State.store64 at h; split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h; subst h; rfl)
    | (unfold execAlu at h
       simp only [Option.bind_eq_some_iff] at h
       obtain ⟨b, -, h⟩ := h
       split at h <;> (try simp only [Option.map_eq_some_iff] at h) <;> obtain ⟨v, -, rfl⟩ := h <;> rfl)
    | (unfold execShift at h
       split at h
       · split at h <;> simp only [Option.some.injEq] at h <;> subst h <;> rfl
       · simp only [reduceCtorEq] at h)

theorem execBlock_kreg : ∀ {is : List Instr}, is.all aluI = true → ∀ {s s' : State} {t : List Leak},
    execBlock isa is s = some (s', t) → s'.kreg = s.kreg
  | [], _, _, _, _, h => by simp only [execBlock, Option.some.injEq, Prod.mk.injEq] at h; rw [h.1]
  | i :: is, hs, s, s', t, h => by
    simp only [List.all_cons, Bool.and_eq_true] at hs
    simp only [execBlock] at h
    split at h
    · cases h
    · rename_i s₁ he
      simp only [Option.map_eq_some_iff, Prod.exists] at h
      obtain ⟨s₂, t₂, h, he'⟩ := h
      simp only [Prod.mk.injEq] at he'
      rw [← he'.1, execBlock_kreg hs.2 h, exec_kreg hs.1 he]

/-- A block of `alu` instructions keeps the opmask registers. -/
theorem WP.kregAlu {is : List Instr} (hc : is.all aluI = true) {s : State} {Q : State → Prop} (h : WP isa (.block is) s Q) :
    WP isa (.block is) s fun t => Q t ∧ t.kreg = s.kreg := by
  obtain ⟨t, s', e, q⟩ := h
  refine ⟨t, s', e, q, ?_⟩
  cases e with
  | block e => exact execBlock_kreg hc e

theorem KOk.kreg {km : List (KReg × Nat)} {s t : State} (h : KOk km s) (e : t.kreg = s.kreg) : KOk km t := by
  unfold KOk at h ⊢
  intro k m hk
  rw [e]; exact h k m hk

/-! ## Selections write only `k1` among the opmask registers -/

/-- The instructions of a selection: loads, broadcasts, blends, vector subtractions and masks set in `k1`. -/
def selI : Instr → Bool
  | .evBroadcastLoad .. | .vpblendmq .. | .movzx8 .. | .kmovwK .k1 _ | .evLoad .. | .evStore .. | .eop (.bin ..) => true
  | _ => false

theorem exec_kreg1 {i : Instr} (hi : selI i = true) {s t : State} (h : exec i s = some t) :
    ∀ k, k ≠ .k1 → t.kreg k = s.kreg k := by
  intro k hk
  cases i with
  | kmovwK d r =>
    cases d <;> simp only [selI, Bool.false_eq_true] at hi
    simp only [reduceExec, Option.some.injEq] at h
    subst h
    simp only [State.setK]
    split <;> simp_all
  | eop op =>
    cases op <;> simp only [selI, Bool.false_eq_true] at hi
    simp only [reduceExec, Option.some.injEq] at h
    subst h
    rename_i d _ _
    cases d <;> rfl
  | vpblendmq d m a b =>
    cases m <;> simp only [reduceExec, Option.some.injEq, reduceCtorEq] at h <;> (subst h; cases d <;> rfl)
  | evStore m r =>
    simp only [reduceExec] at h
    simp only [State.store256] at h
    split at h <;> [(cases h; rfl); cases h]
  | _ =>
    simp only [selI, Bool.false_eq_true] at hi
    all_goals simp only [reduceExec, Option.map_eq_some_iff] at h
    all_goals obtain ⟨v, -, rfl⟩ := h
    all_goals first | rfl | (rename_i d _; cases d <;> rfl)

theorem execBlock_kreg1 : ∀ {is : List Instr}, is.all selI = true → ∀ {s s' : State} {t : List Leak},
    execBlock isa is s = some (s', t) → ∀ k, k ≠ .k1 → s'.kreg k = s.kreg k
  | [], _, _, _, _, h => by simp only [execBlock, Option.some.injEq, Prod.mk.injEq] at h; rw [h.1]; exact fun _ _ => rfl
  | i :: is, hs, s, s', t, h => by
    simp only [List.all_cons, Bool.and_eq_true] at hs
    simp only [execBlock] at h
    split at h
    · cases h
    · rename_i s₁ he
      simp only [Option.map_eq_some_iff, Prod.exists] at h
      obtain ⟨s₂, t₂, h, he'⟩ := h
      simp only [Prod.mk.injEq] at he'
      intro k hk
      rw [← he'.1, execBlock_kreg1 hs.2 h k hk, exec_kreg1 hs.1 he k hk]

/-- A selection's block keeps the fixed masks. -/
theorem WP.kOkSel {is : List Instr} (hc : is.all selI = true) {s : State} {Q : State → Prop} (hk : KOk kFix s)
    (h : WP isa (.block is) s Q) : WP isa (.block is) s fun t => Q t ∧ KOk kFix t := by
  obtain ⟨t, s', e, q⟩ := h
  refine ⟨t, s', e, q, ?_⟩
  cases e with
  | block e =>
    unfold KOk at hk ⊢
    intro k m hm
    have hk1 : k ≠ .k1 := by rintro rfl; simp only [kFix, kmOf, reduceCtorEq, ↓reduceIte] at hm
    rw [execBlock_kreg1 hc e k hk1]; exact hk k m hm

theorem WP.of_seq_assoc {a b c : Prog isa} {s : State} {Q : State → Prop} (h : WP isa (.seq a (.seq b c)) s Q) :
    WP isa (.seq (.seq a b) c) s Q := by
  rw [WP.seq_iff] at h
  rw [WP.seq_iff, WP.seq_iff]
  exact WP.mono h fun _ h => WP.seq_iff.1 h

end VG.Proof.Fe48.X86_64
