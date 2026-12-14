module

public import VerifiedGarbage.Proof.SlhDsa.AArch64.Thash4Sha2Build
public import VerifiedGarbage.Proof.Sha256.AArch64.Variant
public import VerifiedGarbage.Proof.Framework.AArch64.Call
public import VerifiedGarbage.Proof.SlhDsa.AArch64.TreeBase
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Covers
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.SlhDsa.Lemmas

/-!
# SLH-DSA on AArch64: the table of SHA2's `thash4`

`Thash4Sha2.midPrep key C.name C.code`, from a state with `scratch` (`work`)
at `x19`, writes to `work + tabOff` the hash value of SHA-256 after the
block of the 16-byte key at `work + key` and 48 zeros (`MidTab`, what SHA2's
`thash4` reads, `Proof/SlhDsa/AArch64/Thash4Contract.lean`), over any
SHA-256 compression function `C`, keeping the calling convention's
registers, and changes memory only in `work`'s first 1024 bytes and the
table (`midPrep_ok`). The proof follows the code: the key's block
(`keyBlk_ok`), SHA-256's initial hash value (`h0_ok`) and the call of the
compression function (`call_ok`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.AArch64.Sha2Mid

open VG VG.AArch64
open VG.Impl.SlhDsa.AArch64.Thash4Sha2
open VG.Proof.SlhDsa.AArch64.Thash4Sha2 (Cont cont_zero add_ofNat cont_writeW64 byte_readW64 not_contains_off wp_movk
  hvB stateAt_of_cont)
open VG.Proof.Sha3.AArch64 (Upd Mupd wp_addImm wp_movz wp_ldr wp_str)
open VG.Proof.SlhDsa.AArch64 (MidTab tabR tabOff tabLen)
open VG.Proof.Sha256 (md)

/-! ## The initial hash value, as the code stores it -/

/-- SHA-256's initial hash value as the code stores it: two words to a quadword. -/
theorem h0q_byte : ∀ i < 4, ∀ b < 8, (h0q i).extractLsb' (8 * b) 8 = hvB Spec.Sha256.H0 (8 * i + b) := by
  decide

/-- What `movQ` builds. -/
def movQv (v : BitVec 64) : BitVec 64 :=
  let m (x : BitVec 64) (imm : BitVec 16) (hw : Nat) :=
    (x &&& ~~~((0xFFFF : BitVec 64) <<< (16 * hw))) ||| (imm.setWidth 64 <<< (16 * hw))
  m (m (m ((v.extractLsb' 0 16).setWidth 64) (v.extractLsb' 16 16) 1) (v.extractLsb' 32 16) 2) (v.extractLsb' 48 16) 3

theorem movQv_h0q : ∀ i < 4, movQv (h0q i) = h0q i := by decide

theorem movQ_ok {is : List Instr} {s : State} {Q : State → Prop} (v : BitVec 64)
    (k : ∀ s', Upd s s' .x9 (movQv v) → WP isa (.block is) s' Q) :
    WP isa (.block (movQ v ++ is)) s Q :=
  wp_movz fun s₁ u₁ => wp_movk (by decide) fun s₂ u₂ => wp_movk (by decide) fun s₃ u₃ => wp_movk (by decide)
    fun s₄ u₄ => k s₄ (by
      have e : s₄.gpr .x9 = movQv v := by rw [u₄.gpr, u₃.gpr, u₂.gpr, u₁.gpr]; rfl
      exact ⟨e, fun r h => by rw [u₄.other r h, u₃.other r h, u₂.other r h, u₁.other r h],
        by rw [u₄.mem, u₃.mem, u₂.mem, u₁.mem], by rw [u₄.rd, u₃.rd, u₂.rd, u₁.rd], by rw [u₄.wr, u₃.wr, u₂.wr, u₁.wr],
        by rw [u₄.sp, u₃.sp, u₂.sp, u₁.sp], by rw [u₄.vec, u₃.vec, u₂.vec, u₁.vec]⟩)

/-! ## What the block keeps -/

variable {s : State} {S : Addr} {key : Nat}

/-- What the block's instructions keep, from `s`: the registers but those
it sets, the regions, the stack pointer and the vector registers; and memory
changes only in `work`'s first 1024 bytes and the table. -/
structure MK (s : State) (S : Addr) (t : State) : Prop where
  gpr : ∀ r, r ≠ .x0 → r ≠ .x1 → r ≠ .x2 → r ≠ .x3 → r ≠ .x9 → t.gpr r = s.gpr r
  rd : t.rd = s.rd
  wr : t.wr = s.wr
  sp : t.sp = s.sp
  vec : t.v = s.v
  frame : Frame [⟨S, 1024⟩, tabR S] s.mem t.mem

theorem MK.upd {t t' : State} (h : MK s S t) {d : Reg} {v : BitVec 64} (u : Upd t t' d v)
    (hd : d = .x0 ∨ d = .x1 ∨ d = .x2 ∨ d = .x3 ∨ d = .x9) : MK s S t' :=
  ⟨fun r a b c e f => by
      rw [u.other r (by rcases hd with rfl | rfl | rfl | rfl | rfl <;> with_reducible assumption), h.gpr r a b c e f],
    by rw [u.rd, h.rd], by rw [u.wr, h.wr], by rw [u.sp, h.sp], by rw [u.vec, h.vec], by rw [u.mem]; exact h.frame⟩

theorem MK.store (hfit : S.toNat + 65536 ≤ 2 ^ 64) {t t' : State} (h : MK s S t) {d : Nat} {v : BitVec 64}
    (hd : d + 8 ≤ 1024 ∨ (tabOff ≤ d ∧ d + 8 ≤ tabOff + tabLen))
    (u : Mupd t t' (t.mem.writeW (S + BitVec.ofNat 64 d) v)) : MK s S t' := by
  refine ⟨fun r a b c e f => by rw [u.gpr, h.gpr r a b c e f], by rw [u.rd, h.rd], by rw [u.wr, h.wr],
    by rw [u.sp, h.sp], by rw [u.vec, h.vec], ?_⟩
  rw [u.mem]
  rcases hd with hd | hd
  · exact h.frame.writeW (r := ⟨S, 1024⟩) (List.mem_cons_self ..) _ (Offset.contains_base _ hd (by omega))
  · exact h.frame.writeW (r := tabR S) (List.mem_cons_of_mem _ (List.mem_cons_self ..)) _
      (Offset.contains S (e := tabOff) (d := d) (n := 64 / 8) (k := tabLen) (by simp only [tabOff] at hd ⊢; omega)
        (by simp only [tabOff, tabLen] at hd ⊢; omega) (by simp only [tabOff, tabLen]; omega))

/-- The key's block: the key's 16 bytes, then zeros. -/
abbrev keyB (m : Mem) (S : Addr) (key : Nat) (j : Nat) : Byte := if j < 16 then m (S + BitVec.ofNat 64 (key + j)) else 0

section
variable (hw : (⟨S, 65536⟩ : Region) ∈ s.wr) (hfit : S.toNat + 65536 ≤ 2 ^ 64)
include hw hfit

omit hfit in
theorem in_wr {t : State} (hk : MK s S t) {d : Nat} (hd : d + 8 ≤ 65536) : InRegions t.wr (S + BitVec.ofNat 64 d) 8 :=
  ⟨_, by rw [hk.wr]; exact hw, Offset.contains_base _ hd (by omega)⟩

omit hfit in
theorem in_rw {t : State} (hk : MK s S t) {d : Nat} (hd : d + 8 ≤ 65536) :
    InRegions (t.rd ++ t.wr) (S + BitVec.ofNat 64 d) 8 :=
  let ⟨r, hr, hc⟩ := in_wr hw hk hd; ⟨r, List.mem_append_right _ hr, hc⟩

theorem keyZeros_ok {t : State} (hk : MK s S t) (h19 : t.gpr .x19 = S)
    (h9 : t.gpr .x9 = 0) (hc : Cont t.mem (S + BitVec.ofNat 64 oKey) (keyB s.mem S key) 16) : ∀ i ≤ 6,
    WP isa (.block ((List.range i).map fun i => .str .x .x9 .x19 (oKey + 16 + 8 * i))) t
      (fun u => (∀ r, u.gpr r = t.gpr r) ∧ MK s S u ∧
        Cont u.mem (S + BitVec.ofNat 64 oKey) (keyB s.mem S key) (16 + 8 * i) ∧
        Frame [⟨S + BitVec.ofNat 64 oKey, 64⟩] t.mem u.mem) := by
  have o : oKey = 640 := rfl
  intro i
  induction i with
  | zero => intro _; exact WP.block_nil ⟨fun _ => rfl, hk, hc, Frame.refl _ _⟩
  | succ i ih =>
    intro hi
    rw [List.range_succ, List.map_append, List.map_singleton]
    refine WP.block_append (WP.mono (ih (by omega)) fun u ⟨g, k, c, f⟩ => ?_)
    refine wp_str (a := S + BitVec.ofNat 64 oKey + BitVec.ofNat 64 (16 + 8 * i)) ⟨by omega, by omega⟩
      (by rw [g, h19, add_ofNat, Nat.add_assoc]) (by rw [add_ofNat]; exact in_wr hw k (by omega)) fun u₁ v₁ =>
      WP.block_nil ?_
    refine ⟨fun r => by rw [v₁.gpr, g], k.store hfit (d := oKey + (16 + 8 * i)) (.inl (by omega))
      (by rw [← add_ofNat]; exact v₁), ?_, ?_⟩
    · rw [v₁.mem, show 16 + 8 * (i + 1) = 16 + 8 * i + 8 by omega]
      refine cont_writeW64 c (by omega) (by omega) (by omega) fun j hj _ => ?_
      rw [g, h9, keyB, ite_eq_right (by omega)]; simp
    · rw [v₁.mem]
      exact f.writeW (List.mem_singleton_self _) _ (by
        rw [add_ofNat]
        exact Offset.contains S (e := oKey) (d := oKey + (16 + 8 * i)) (n := 64 / 8) (k := 64) (by omega) (by omega)
          (by omega))

theorem h0_ok {t : State} (hk : MK s S t) (h19 : t.gpr .x19 = S) : ∀ i ≤ 4,
    WP isa (.block ((List.range i).flatMap fun i => movQ (h0q i) ++ ([.str .x .x9 .x19 (oTab + 8 * i)] : List Instr))) t
      (fun u => (∀ r, r ≠ .x9 → u.gpr r = t.gpr r) ∧ MK s S u ∧
        Cont u.mem (S + BitVec.ofNat 64 oTab) (hvB Spec.Sha256.H0) (8 * i) ∧
        Frame [tabR S] t.mem u.mem) := by
  have o : oTab = 3072 := rfl
  have tO : tabOff = 3072 := rfl
  have tL : tabLen = 32 := rfl
  intro i
  induction i with
  | zero => intro _; exact WP.block_nil ⟨fun _ _ => rfl, hk, cont_zero _ _ _, Frame.refl _ _⟩
  | succ i ih =>
    intro hi
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    refine WP.block_append (WP.mono (ih (by omega)) fun u ⟨g, k, c, f⟩ => ?_)
    refine movQ_ok (h0q i) fun u₁ v₁ => ?_
    have k₁ := k.upd v₁ (by simp)
    refine wp_str (a := S + BitVec.ofNat 64 oTab + BitVec.ofNat 64 (8 * i)) ⟨by omega, by omega⟩
      (by rw [v₁.other _ (by decide), g _ (by decide), h19, add_ofNat])
      (by rw [add_ofNat]; exact in_wr hw k₁ (by omega)) fun u₂ v₂ => WP.block_nil ?_
    refine ⟨fun r hr => by rw [v₂.gpr, v₁.other r hr, g r hr],
      k₁.store hfit (d := oTab + 8 * i) (.inr ⟨by omega, by omega⟩) (by rw [← add_ofNat]; exact v₂), ?_, ?_⟩
    · rw [v₂.mem, v₁.mem, show 8 * (i + 1) = 8 * i + 8 by omega]
      refine cont_writeW64 c (by omega) (by omega) (by omega) fun j hj _ => ?_
      rw [v₁.gpr, movQv_h0q i (by omega), h0q_byte i (by omega) j hj]
    · rw [v₂.mem, v₁.mem]
      exact f.writeW (List.mem_singleton_self _) _ (by
        rw [add_ofNat]
        exact Offset.contains S (e := tabOff) (d := oTab + 8 * i) (n := 64 / 8) (k := tabLen) (by omega) (by omega)
          (by omega))

omit hw hfit in
/-- The key's block from the key's bytes. -/
theorem keyB_getD {m : Mem} {j : Nat} (hj : j < 64) :
    (Spec.Sha3.bytesAt m (S + BitVec.ofNat 64 key) 16 ++
        Spec.SlhDsa.toByte 0 (64 - (Spec.Sha3.bytesAt m (S + BitVec.ofNat 64 key) 16).length)).getD j 0 =
      keyB m S key j := by
  have hk : (Spec.Sha3.bytesAt m (S + BitVec.ofNat 64 key) 16).length = 16 := by simp [Spec.Sha3.bytesAt]
  simp only [keyB]
  by_cases c : j < 16
  · rw [ite_eq_left c, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]
    simp [Spec.Sha3.bytesAt, c, add_ofNat]
  · rw [ite_eq_right c, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), ← List.getD_eq_getElem?_getD,
      Proof.SlhDsa.getD_toByte_zero]

omit hw hfit in
theorem ce_gpr {s : State} (rd wr : List Region) {r : Reg} (h : r ∉ linkRegs) :
    (s.callEntry.withRegions rd wr).gpr r = s.gpr r := by
  rw [State.withRegions_gpr]; exact State.callEntry_gpr _ h

/-- What `midBlock` leaves: the call's arguments, the key's block and
SHA-256's initial hash value. -/
def MB (s : State) (S : Addr) (key : Nat) (t : State) : Prop :=
  MK s S t ∧ t.gpr .x0 = S + BitVec.ofNat 64 oTab ∧
    t.gpr .x1 = S + BitVec.ofNat 64 oKey ∧ t.gpr .x2 = 1 ∧ t.gpr .x3 = S + BitVec.ofNat 64 oScr ∧
    Cont t.mem (S + BitVec.ofNat 64 oKey) (keyB s.mem S key) 64 ∧
    Cont t.mem (S + BitVec.ofNat 64 oTab) (hvB Spec.Sha256.H0) 32

theorem midBlock_ok (h19 : s.gpr .x19 = S) (hk1 : 1024 ≤ key) (hk2 : key + 16 ≤ tabOff) (hk8 : key % 8 = 0) :
    WP isa (.block (midBlock key)) s (MB s S key) := by
  have oK : oKey = 640 := rfl
  have oT : oTab = 3072 := rfl
  have oS : oScr = 768 := rfl
  have tO : tabOff = 3072 := rfl
  have tL : tabLen = 32 := rfl
  have k₀ : MK s S s := ⟨fun _ _ _ _ _ _ => rfl, rfl, rfl, rfl, rfl, Frame.refl _ _⟩
  unfold midBlock
  rw [List.append_assoc, List.append_assoc]
  refine wp_ldr (a := S + BitVec.ofNat 64 key) ⟨hk8, by omega⟩ (by rw [h19]) (in_rw hw k₀ (by omega)) fun t₁ u₁ => ?_
  have k₁ := k₀.upd u₁ (by simp)
  refine wp_str (a := S + BitVec.ofNat 64 oKey) ⟨by omega, by omega⟩ (by rw [u₁.other _ (by decide), h19])
    (in_wr hw k₁ (by omega)) fun t₂ u₂ => ?_
  have k₂ := k₁.store hfit (d := oKey) (.inl (by omega)) u₂
  refine wp_ldr (a := S + BitVec.ofNat 64 (key + 8)) ⟨by omega, by omega⟩
    (by rw [u₂.gpr, u₁.other _ (by decide), h19]) (in_rw hw k₂ (by omega)) fun t₃ u₃ => ?_
  have k₃ := k₂.upd u₃ (by simp)
  refine wp_str (a := S + BitVec.ofNat 64 (oKey + 8)) ⟨by omega, by omega⟩
    (by rw [u₃.other _ (by decide), u₂.gpr, u₁.other _ (by decide), h19]) (in_wr hw k₃ (by omega)) fun t₄ u₄ => ?_
  have k₄ := k₃.store hfit (d := oKey + 8) (.inl (by omega)) u₄
  refine wp_movz fun t₅ u₅ => ?_
  have k₅ := k₄.upd u₅ (by simp)
  have g₅ : ∀ r, r ≠ .x9 → t₅.gpr r = s.gpr r := fun r h => by
    rw [u₅.other _ h, u₄.gpr, u₃.other _ h, u₂.gpr, u₁.other _ h]
  -- the key's first sixteen bytes
  have e8 : ∀ v : BitVec 64, (s.mem.writeW (S + BitVec.ofNat 64 oKey) v).readW (S + BitVec.ofNat 64 (key + 8)) 64 =
      s.mem.readW (S + BitVec.ofNat 64 (key + 8)) 64 := fun _ =>
    Mem.readW_writeW_sep (Offset.sep _ (by omega) (by omega) (by omega)) (by decide)
  have c₅ : Cont t₅.mem (S + BitVec.ofNat 64 oKey) (keyB s.mem S key) 16 := by
    rw [u₅.mem, u₄.mem, u₃.gpr, u₃.mem, u₂.mem, u₁.gpr, u₁.mem, e8, ← add_ofNat]
    have c₂ : Cont (s.mem.writeW (S + BitVec.ofNat 64 oKey) (s.mem.readW (S + BitVec.ofNat 64 key) 64))
        (S + BitVec.ofNat 64 oKey) (keyB s.mem S key) 8 := by
      have := cont_writeW64 (m := s.mem) (B := S + BitVec.ofNat 64 oKey) (f := keyB s.mem S key) (o := 0) (k := 8)
        (v := s.mem.readW (S + BitVec.ofNat 64 key) 64) (cont_zero _ _ _) (by omega) (by omega) (by omega)
        fun i hi _ => by rw [byte_readW64 _ _ hi, add_ofNat, keyB, ite_eq_left (by omega), Nat.zero_add]
      simpa using this
    refine cont_writeW64 (o := 8) c₂ (by omega) (by omega) (by omega) fun i hi _ => ?_
    rw [byte_readW64 _ _ hi, add_ofNat, keyB, ite_eq_left (by omega), Nat.add_assoc]
  show WP isa (.block (List.map _ (List.range 6) ++ _)) t₅ _
  refine WP.block_append (WP.mono (keyZeros_ok hw hfit k₅ (by rw [g₅ _ (by decide), h19]) (by rw [u₅.gpr]; rfl) c₅ 6
    (Nat.le_refl _)) fun t₆ ⟨g₆, k₆, c₆, f₆⟩ => ?_)
  refine WP.block_append (WP.mono (h0_ok hw hfit k₆ (by rw [g₆, g₅ _ (by decide), h19]) 4 (Nat.le_refl _))
    fun t₇ ⟨g₇, k₇, c₇, f₇⟩ => ?_)
  have x19₇ : t₇.gpr .x19 = S := by rw [g₇ _ (by decide), g₆, g₅ _ (by decide), h19]
  refine wp_addImm (by decide) fun t₈ u₈ => wp_addImm (by decide) fun t₉ u₉ => wp_movz fun t₁₀ u₁₀ =>
    wp_addImm (by decide) fun t₁₁ u₁₁ => WP.block_nil ?_
  have k₁₁ := (((k₇.upd u₈ (by simp)).upd u₉ (by simp)).upd u₁₀ (by simp)).upd u₁₁ (by simp)
  have hm : t₁₁.mem = t₇.mem := by rw [u₁₁.mem, u₁₀.mem, u₉.mem, u₈.mem]
  refine ⟨k₁₁, by rw [u₁₁.other _ (by decide), u₁₀.other _ (by decide), u₉.other _ (by decide), u₈.gpr, x19₇],
    by rw [u₁₁.other _ (by decide), u₁₀.other _ (by decide), u₉.gpr, u₈.other _ (by decide), x19₇],
    by rw [u₁₁.other _ (by decide), u₁₀.gpr]; rfl,
    by rw [u₁₁.gpr, u₁₀.other _ (by decide), u₉.other _ (by decide), u₈.other _ (by decide), x19₇], ?_, by rw [hm]; exact c₇⟩
  rw [hm]
  intro j hj
  rw [← c₆ j hj]
  refine f₇ _ fun r hr hc => ?_
  simp only [List.mem_singleton] at hr; subst hr
  rw [add_ofNat] at hc
  exact not_contains_off S (a := tabOff) (n := tabLen) (q := oKey + j) (by omega) (by omega) (by omega) (by omega) hc

/-- `midPrep`: the table for the key at `work + key`. -/
theorem midPrep_ok (C : Proof.Sha256.AArch64.Compress) (h19 : s.gpr .x19 = S) (hk1 : 1024 ≤ key)
    (hk2 : key + 16 ≤ tabOff) (hk8 : key % 8 = 0) :
    WP isa (midPrep key C.name C.code) s fun t => t.rd = s.rd ∧ t.wr = s.wr ∧ t.sp = s.sp ∧
      (∀ r ∈ preserved, r ≠ .x30 → t.gpr r = s.gpr r) ∧
      (∀ r ∈ preservedV, (t.v r).extractLsb' 0 64 = (s.v r).extractLsb' 0 64) ∧
      MidTab (Spec.Sha3.bytesAt s.mem (S + BitVec.ofNat 64 key) 16) t.mem S ∧
      Frame [⟨S, 1024⟩, tabR S] s.mem t.mem := by
  have oK : oKey = 640 := rfl
  have oT : oTab = 3072 := rfl
  have oS : oScr = 768 := rfl
  have tO : tabOff = 3072 := rfl
  have tL : tabLen = 32 := rfl
  unfold midPrep
  refine WP.seq (WP.mono (midBlock_ok hw hfit h19 hk1 hk2 hk8) fun t ⟨k, h0, h1, h2, h3, ck, ct⟩ => ?_)
  · have hl : (1 : BitVec 64).toNat = 1 := rfl
    let rd : List Region := [⟨S + BitVec.ofNat 64 oKey, 64 * 1⟩]
    let wr : List Region := [⟨S + BitVec.ofNat 64 oTab, 32⟩, ⟨S + BitVec.ofNat 64 oScr, 112⟩]
    have hpre : Proof.Sha256.compressAArch64.pre (t.callEntry.withRegions rd wr) := by
      simp only [Proof.Sha256.compressAArch64, ce_gpr rd wr (show Reg.x0 ∉ linkRegs by decide),
        ce_gpr rd wr (show Reg.x1 ∉ linkRegs by decide), ce_gpr rd wr (show Reg.x2 ∉ linkRegs by decide),
        ce_gpr rd wr (show Reg.x3 ∉ linkRegs by decide), h0, h1, h2, h3, hl, State.withRegions_rd, State.withRegions_wr]
      refine ⟨rfl, rfl, Offset.disjoint _ (by omega) (by omega) (by omega),
        Offset.disjoint _ (by omega) (by omega) (by omega), Offset.disjoint _ (by omega) (by omega) (by omega)⟩
    have hcov : ∀ r ∈ rd ++ wr, ∃ r' ∈ t.wr, ∃ off, r.base = r'.base + BitVec.ofNat 64 off ∧ off + r.len ≤ r'.len := by
      intro r hr
      simp only [rd, wr, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact ⟨⟨S, 65536⟩, by rw [k.wr]; exact hw, oKey, rfl, by show oKey + 64 * 1 ≤ 65536; omega⟩
      · exact ⟨⟨S, 65536⟩, by rw [k.wr]; exact hw, oTab, rfl, by show oTab + 32 ≤ 65536; omega⟩
      · exact ⟨⟨S, 65536⟩, by rw [k.wr]; exact hw, oScr, rfl, by show oScr + 112 ≤ 65536; omega⟩
    refine WP.callV C.verified.1 hpre (Covers.of_sub fun r hr => by
        obtain ⟨r', hr', off, e, h⟩ := hcov r hr; exact ⟨r', List.mem_append_right _ hr', off, e, h⟩)
      (Covers.of_sub fun r hr => hcov r (List.mem_append_right _ hr))
      (fun u hrd hwr hsp hf hcs _ hv hpost => ?_) C.noFrames
    have hpost' : md.stateAt u.mem (S + BitVec.ofNat 64 oTab) =
        md.compressBlocks (md.stateAt t.mem (S + BitVec.ofNat 64 oTab)) t.mem (S + BitVec.ofNat 64 oKey) 1 := by
      have h := hpost
      simp only [Proof.Sha256.compressAArch64, ce_gpr rd wr (show Reg.x0 ∉ linkRegs by decide),
        ce_gpr rd wr (show Reg.x1 ∉ linkRegs by decide), ce_gpr rd wr (show Reg.x2 ∉ linkRegs by decide), h0, h1, h2,
        hl, State.withRegions_mem, State.callEntry_mem] at h
      exact h
    refine ⟨by rw [hrd, k.rd], by rw [hwr, k.wr], by rw [hsp, k.sp],
      fun r hr h30 => by rw [hcs r hr h30, k.gpr r (by revert r; decide) (by revert r; decide) (by revert r; decide)
        (by revert r; decide) (by revert r; decide)],
      fun r hr => by rw [hv r hr, k.vec], ?_, ?_⟩
    · show md.stateAt u.mem (S + BitVec.ofNat 64 tabOff) = _
      rw [show tabOff = oTab from rfl, hpost', show md.stateAt t.mem (S + BitVec.ofNat 64 oTab) = Spec.Sha256.H0 from stateAt_of_cont ct]
      exact md.compressBlocks_eq fun j hj => by rw [ck j (by omega), keyB_getD (by omega)]
    · refine k.frame.trans (hf.sub fun r hr => ?_)
      simp only [wr, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact ⟨tabR S, by simp, fun _ h => h⟩
      · exact ⟨⟨S, 1024⟩, by simp, Offset.sub_base _ (by omega)⟩

end

/-! ## `prep` -/

/-- `prep`: `thash4`'s table of `PK.seed`, keeping `x0`–`x2`. -/
theorem prep_ok (C : Proof.Sha256.AArch64.Compress) {p : Spec.SlhDsa.Params} (hf : p.family = .sha2)
    (hn : p.n = 16) : TreeBase.PrepOk p (prep Impl.SlhDsa.AArch64.Layout.oPkSeed C.name C.code) := by
  intro u S h19 hw hfit
  have oA : oArgs = 3104 := rfl
  have oP : Impl.SlhDsa.AArch64.Layout.oPkSeed = 1728 := rfl
  have tO : tabOff = 3072 := rfl
  have tL : tabLen = 32 := rfl
  have hin : ∀ (t : State) (d : Nat), t.wr = u.wr → oArgs ≤ d → d + 8 ≤ oArgs + 24 →
      InRegions t.wr (S + BitVec.ofNat 64 d) 8 :=
    fun t d ht h₁ h₂ => ⟨⟨S, 65536⟩, by rw [ht]; exact hw, Offset.contains_base _ (by omega) (by omega)⟩
  unfold prep
  refine WP.seq (WP.mono (Q := fun (t : State) => t.gpr = u.gpr ∧ t.rd = u.rd ∧ t.wr = u.wr ∧ t.sp = u.sp ∧
      t.v = u.v ∧ t.mem.readW (S + BitVec.ofNat 64 oArgs) 64 = u.gpr .x0 ∧
      t.mem.readW (S + BitVec.ofNat 64 (oArgs + 8)) 64 = u.gpr .x1 ∧
      t.mem.readW (S + BitVec.ofNat 64 (oArgs + 16)) 64 = u.gpr .x2 ∧
      Frame [⟨S + BitVec.ofNat 64 oArgs, 24⟩] u.mem t.mem) ?_ fun t₃ ⟨g₃, r₃, w₃, sp₃, v₃, a0, a1, a2, f₃⟩ => ?_)
  · refine wp_str (a := S + BitVec.ofNat 64 oArgs) ⟨by omega, by omega⟩ (by rw [h19]) (hin u _ rfl (by omega) (by omega))
      fun t₁ u₁ => ?_
    refine wp_str (a := S + BitVec.ofNat 64 (oArgs + 8)) ⟨by omega, by omega⟩ (by rw [u₁.gpr, h19])
      (hin t₁ _ u₁.wr (by omega) (by omega)) fun t₂ u₂ => ?_
    refine wp_str (a := S + BitVec.ofNat 64 (oArgs + 16)) ⟨by omega, by omega⟩ (by rw [u₂.gpr, u₁.gpr, h19])
      (hin t₂ _ (by rw [u₂.wr, u₁.wr]) (by omega) (by omega)) fun t₃ u₃ => WP.block_nil ?_
    have sep : ∀ i j : Nat, i ≤ 16 → j ≤ 16 → i % 8 = 0 → j % 8 = 0 → i ≠ j →
        Mem.Sep (S + BitVec.ofNat 64 (oArgs + i)) (64 / 8) (S + BitVec.ofNat 64 (oArgs + j)) (64 / 8) :=
      fun i j hi hj hi8 hj8 hij => Offset.sep _ (by omega) (by omega) (by omega)
    have e0 : S + BitVec.ofNat 64 oArgs = S + BitVec.ofNat 64 (oArgs + 0) := rfl
    refine ⟨by rw [u₃.gpr, u₂.gpr, u₁.gpr], by rw [u₃.rd, u₂.rd, u₁.rd], by rw [u₃.wr, u₂.wr, u₁.wr],
      by rw [u₃.sp, u₂.sp, u₁.sp], by rw [u₃.vec, u₂.vec, u₁.vec], ?_, ?_, ?_, ?_⟩
    · rw [u₃.mem, u₂.mem, u₁.mem, e0, Mem.readW_writeW_sep (sep 0 16 (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide),
        Mem.readW_writeW_sep (sep 0 8 (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide), ← e0,
        Mem.readW_writeW_self64]
    · rw [u₃.mem, u₂.mem, Mem.readW_writeW_sep (sep 8 16 (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide),
        Mem.readW_writeW_self64, u₁.gpr]
    · rw [u₃.mem, Mem.readW_writeW_self64, u₂.gpr, u₁.gpr]
    · rw [u₃.mem, u₂.mem, u₁.mem]
      have c : ∀ d, oArgs ≤ d → d + 8 ≤ oArgs + 24 →
          (⟨S + BitVec.ofNat 64 oArgs, 24⟩ : Region).Contains (S + BitVec.ofNat 64 d) (64 / 8) :=
        fun d h₁ h₂ => Offset.contains S (e := oArgs) (d := d) (n := 64 / 8) (k := 24) h₁ (by omega) (by omega)
      exact (((Frame.refl _ _).writeW (List.mem_singleton_self _) _ (c _ (by omega) (by omega))).writeW
        (List.mem_singleton_self _) _ (c _ (by omega) (by omega))).writeW (List.mem_singleton_self _) _
          (c _ (by omega) (by omega))
  have h19₃ : t₃.gpr .x19 = S := by rw [g₃, h19]
  refine WP.seq (WP.mono (midPrep_ok (key := Impl.SlhDsa.AArch64.Layout.oPkSeed) (by rw [w₃]; exact hw) hfit C h19₃
    (by omega) (by omega) (by omega)) fun t₄ ⟨r₄, w₄, sp₄, g₄, v₄, m₄, f₄⟩ => ?_)
  have h19₄ : t₄.gpr .x19 = S := by rw [g₄ _ (by decide) (by decide), h19₃]
  have keep : ∀ d, oArgs ≤ d → d + 8 ≤ oArgs + 24 →
      t₄.mem.readW (S + BitVec.ofNat 64 d) 64 = t₃.mem.readW (S + BitVec.ofNat 64 d) 64 := fun d h₁ h₂ =>
    Mem.readW_congr fun j hj => f₄ _ fun r hr hc => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rw [add_ofNat] at hc
      rcases hr with rfl | rfl
      · exact not_contains_off S (a := 0) (n := 1024) (q := d + j) (by omega) (by omega) (by omega)
          (by omega) (by simpa using hc)
      · exact not_contains_off S (a := tabOff) (n := tabLen) (q := d + j) (by omega) (by omega) (by omega)
          (by omega) hc
  have hin₄ : ∀ (t : State) (d : Nat), t.rd = u.rd → t.wr = u.wr → oArgs ≤ d → d + 8 ≤ oArgs + 24 →
      InRegions (t.rd ++ t.wr) (S + BitVec.ofNat 64 d) 8 := fun t d hr ht h₁ h₂ =>
    let ⟨r, hr', hc⟩ := hin t d ht h₁ h₂; ⟨r, List.mem_append_right _ hr', hc⟩
  refine wp_ldr (a := S + BitVec.ofNat 64 oArgs) ⟨by omega, by omega⟩ (by rw [h19₄])
    (hin₄ t₄ _ (by rw [r₄, r₃]) (by rw [w₄, w₃]) (by omega) (by omega)) fun t₅ u₅ => ?_
  refine wp_ldr (a := S + BitVec.ofNat 64 (oArgs + 8)) ⟨by omega, by omega⟩ (by rw [u₅.other _ (by decide), h19₄])
    (hin₄ t₅ _ (by rw [u₅.rd, r₄, r₃]) (by rw [u₅.wr, w₄, w₃]) (by omega) (by omega)) fun t₆ u₆ => ?_
  refine wp_ldr (a := S + BitVec.ofNat 64 (oArgs + 16)) ⟨by omega, by omega⟩
    (by rw [u₆.other _ (by decide), u₅.other _ (by decide), h19₄])
    (hin₄ t₆ _ (by rw [u₆.rd, u₅.rd, r₄, r₃]) (by rw [u₆.wr, u₅.wr, w₄, w₃]) (by omega) (by omega)) fun t₇ u₇ =>
    WP.block_nil ?_
  have hm : t₇.mem = t₄.mem := by rw [u₇.mem, u₆.mem, u₅.mem]
  have ek : Spec.Sha3.bytesAt t₃.mem (S + BitVec.ofNat 64 Impl.SlhDsa.AArch64.Layout.oPkSeed) 16 =
      Spec.Sha3.bytesAt u.mem (at' S Impl.SlhDsa.AArch64.Layout.oPkSeed) p.n := by
    rw [hn]
    refine TreeBase.bytesAt_frame f₃ (fun r hr => ?_) (by omega)
    simp only [List.mem_singleton] at hr; subst hr
    exact Offset.disjoint S (by omega) (by omega) (by omega)
  refine ⟨by rw [u₇.rd, u₆.rd, u₅.rd, r₄, r₃], by rw [u₇.wr, u₆.wr, u₅.wr, w₄, w₃], by rw [u₇.sp, u₆.sp, u₅.sp, sp₄, sp₃],
    fun r hr h30 => ?_, fun r hr => ?_, fun r hr => by rw [u₇.vec, u₆.vec, u₅.vec, v₄ r hr, v₃], ?_, ?_⟩
  · have h0 : r ≠ .x0 ∧ r ≠ .x1 ∧ r ≠ .x2 := by
      simp only [preserved, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    rw [u₇.other _ h0.2.2, u₆.other _ h0.2.1, u₅.other _ h0.1, g₄ r hr h30, g₃]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · rw [u₇.other _ (by decide), u₆.other _ (by decide), u₅.gpr, keep _ (by omega) (by omega), a0]
    · rw [u₇.other _ (by decide), u₆.gpr, u₅.mem, keep _ (by omega) (by omega), a1]
    · rw [u₇.gpr, u₆.mem, u₅.mem, keep _ (by omega) (by omega), a2]
  · rw [famOf_sha2 hf, hm, ← ek]
    exact m₄
  · rw [hm]
    refine (f₃.sub fun r hr => ?_).trans (f₄.sub fun r hr => ?_)
    · simp only [List.mem_singleton] at hr; subst hr
      exact ⟨⟨at' S tabOff, 64⟩, by simp, Offset.sub S (by omega) (by omega)⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact ⟨⟨S, 1024⟩, by simp, fun _ h => h⟩
      · exact ⟨⟨at' S tabOff, 64⟩, by simp, Offset.sub S (by omega) (by omega)⟩

end VG.Proof.SlhDsa.AArch64.Sha2Mid
