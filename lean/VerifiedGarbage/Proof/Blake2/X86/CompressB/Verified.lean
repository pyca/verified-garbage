module

import VerifiedGarbage.Proof.Framework.X86.KeepFp
public import VerifiedGarbage.Proof.Blake2.Contract
public import VerifiedGarbage.Proof.Blake2.X86.CompressB.Body
public import VerifiedGarbage.Proof.Framework.X86.Spill
public import VerifiedGarbage.Spec.Blake2.Contract
import VerifiedGarbage.Proof.Blake2.X86.CompressB.Lit
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.PlainSimp
import VerifiedGarbage.Proof.Framework.X86.Reduce
import VerifiedGarbage.Proof.Framework.X86.RegUpd
import VerifiedGarbage.Proof.Framework.X86.SseRegUpd
import VerifiedGarbage.Proof.Framework.X86.SseTaint
import VerifiedGarbage.Proof.Framework.X86.Wp
meta import VerifiedGarbage.Proof.Blake2.X86.CompressB.Lit
meta import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.Framework.X86.RegUpd
meta import VerifiedGarbage.Proof.Framework.X86.SseTaint
meta import VerifiedGarbage.Spec.Blake2.Contract

/-!
# BLAKE2b compression function on x86 (32-bit): one block and the loop

`body_ok`: one block, from the invariant `Common` after `i` blocks to `Common`
after `i + 1`; `correct`: the whole function.
-/

@[expose] public section

namespace VG.Proof.Blake2.X86.CompressB

open VG VG.X86 VG.X86.Qwords VG.Impl.Blake2.X86.CompressB
open VG.Impl.Sha512.X86 (at_ sc)
open VG.Spec.Blake2 (HashValue Work Block stateAt blockAt compressBlocks)
open VG.Proof.Sha512.X86 (Acc rd64 write64 mem_rd readSrc_mem ea_of lo_rd64 hi_rd64 rd64_frame)
open VG.Proof.Sha512.Word64 (lo hi readW64 lo_append hi_append hi_append_lo)
open VG.Proof.Sha256.X86.Stream (contains_addr Upd Mupd wp_movm wp_store readW_writeW_addr)

/-! ## Regions within the 32-bit address space -/

theorem addr_contains {x : BitVec 32} {d n e k : Nat} (hfit : x.toNat + e + k ≤ 2 ^ 32)
    (hn : 0 < n) (h₁ : e ≤ d) (h₂ : d + n ≤ e + k) : (⟨addr x e, k⟩ : Region).Contains (addr x d) n := by
  rw [addr_eq (by omega_arith), addr_eq (by omega_arith)]
  exact Offset.contains _ h₁ h₂ (by omega_arith)

theorem addr_sub {x : BitVec 32} {d n k : Nat} (h : d + n ≤ k) (hfit : x.toNat + k ≤ 2 ^ 32) :
    Region.Sub ⟨addr x d, n⟩ ⟨x.setWidth 64, k⟩ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · intro a ha; simp [Region.Contains] at ha
  rw [addr_eq (by omega_arith)]
  exact Offset.sub_base _ h

theorem Region.Sub.trans' {a b c : Region} (h₁ : Region.Sub a b) (h₂ : Region.Sub b c) :
    Region.Sub a c := fun x h => h₂ x (h₁ x h)

/-! ## The compression function, in the order of the code -/

/-- The final block flag as a word. -/
def flagW (f : Bool) : BitVec 64 := if f then BitVec.allOnes 64 else 0

/-- The work vector before the rounds (RFC 7693 §3.2). -/
def V0 (h : HashValue 64) (t : Nat) (f : Bool) : Work 64 :=
  let v : Work 64 := h ++ Spec.Blake2.b.IV
  let v := v.set 12 (v[12] ^^^ BitVec.ofNat 64 t)
  let v := v.set 13 (v[13] ^^^ BitVec.ofNat 64 (t / 2 ^ 64))
  if f then v.set 14 (v[14] ^^^ BitVec.allOnes 64) else v

theorem F_eq (h : HashValue 64) (m : Block 64) (t : Nat) (f : Bool) :
    Spec.Blake2.F Spec.Blake2.b h m t f = Vector.ofFn fun i : Fin 8 =>
      (h[i]'(by omega_arith)) ^^^ ((List.range 12).foldl (Spec.Blake2.round Spec.Blake2.b m) (V0 h t f))[i] ^^^
        ((List.range 12).foldl (Spec.Blake2.round Spec.Blake2.b m) (V0 h t f))[i.val + 8] := rfl

theorem V0_get (h : HashValue 64) (t : Nat) (f : Bool) (k : Nat) (hk : k < 16) :
    (V0 h t f)[k] =
      if hk8 : k < 8 then (h[k]'(by omega_arith)) else if k = 12 then Spec.Blake2.b.IV[4] ^^^ BitVec.ofNat 64 t
      else if k = 13 then Spec.Blake2.b.IV[5] ^^^ BitVec.ofNat 64 (t / 2 ^ 64)
      else if k = 14 then Spec.Blake2.b.IV[6] ^^^ flagW f else Spec.Blake2.b.IV[k - 8]'(by omega_arith) := by
  obtain base : ((h ++ Spec.Blake2.b.IV : Work 64))[k] =
      if hk8 : k < 8 then (h[k]'(by omega_arith)) else Spec.Blake2.b.IV[k - 8]'(by omega_arith) := by
    simp only [Vector.getElem_append]
  obtain e12 : (h ++ Spec.Blake2.b.IV : Work 64)[12] = Spec.Blake2.b.IV[4] := by
    simp only [Vector.getElem_append]; rfl
  obtain e13 : (h ++ Spec.Blake2.b.IV : Work 64)[13] = Spec.Blake2.b.IV[5] := by
    simp only [Vector.getElem_append]; rfl
  obtain e14 : (h ++ Spec.Blake2.b.IV : Work 64)[14] = Spec.Blake2.b.IV[6] := by
    simp only [Vector.getElem_append]; rfl
  by_cases k14 : k = 14
  · subst k14; cases f <;> simp [V0, flagW, e14]
  by_cases k13 : k = 13
  · subst k13; cases f <;> simp [V0, e13]
  by_cases k12 : k = 12
  · subst k12; cases f <;> simp [V0, e12]
  obtain n14 : ¬14 = k := Ne.symm k14
  obtain n13 : ¬13 = k := Ne.symm k13
  obtain n12 : ¬12 = k := Ne.symm k12
  cases f <;> simp only [V0, Vector.getElem_set, n14, n13, n12, k14, k13, k12, ite_false, base,
    Bool.false_eq_true, ite_true]

/-! ## The loop invariant -/

/-- The callee-saved registers are saved in `scratch`. -/
abbrev Saved (s₀ : State) (m : Mem) : Prop := Spill.Saved m (addr (scr s₀)) s₀.gpr saved

theorem saved_fits : Spill.Fits 304 saved := by decide

theorem saved_bounds : ∀ p ∈ saved, 288 ≤ p.2 ∧ p.2 + 4 ≤ 512 := by decide

/-- What holds between blocks, after `i` of them. -/
structure Common (s₀ : State) (i : Nat) (s : State) : Prop where
  esi : s.gpr .esi = scr s₀
  esp : s.gpr .esp = esp₀ s₀
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr
  frame : Frame [stR s₀, scrR s₀] s₀.mem s.mem
  state : stateAt 64 s.mem ((st s₀).setWidth 64) =
    compressBlocks Spec.Blake2.b (H₀ s₀) s₀.mem ((bp s₀).setWidth 64) i (t₀ s₀) (fl s₀)
  saved : Saved s₀ s.mem
  bl : s.mem.readW (addr (scr s₀) blOff) 32 = blkAddr s₀ i
  n : s.mem.readW (addr (scr s₀) nOff) 32 = BitVec.ofNat 32 (nb s₀ - i)
  tlo : rd64 s.mem (scr s₀) tOff = BitVec.ofNat 64 (t₀ s₀ + i * Spec.Blake2.blockBytes 64)
  thi : rd64 s.mem (scr s₀) (tOff + 8) =
    BitVec.ofNat 64 ((t₀ s₀ + i * Spec.Blake2.blockBytes 64) / 2 ^ 64)
  f : rd64 s.mem (scr s₀) fOff = flagW (fl s₀)

/-- What holds between blocks survives writes to the first 256 bytes of `scratch`. -/
theorem Common.low {s₀ : State} (hp : Pre s₀) {i : Nat} {s t : State} (hc : Common s₀ i s)
    (hsi : t.gpr .esi = s.gpr .esi) (hsp : t.gpr .esp = s.gpr .esp) (hrd : t.rd = s.rd) (hwr : t.wr = s.wr)
    (hf : Frame [⟨(scr s₀).setWidth 64, 256⟩] s.mem t.mem) : Common s₀ i t := by
  have h32 : ∀ d, 256 ≤ d → d + 4 ≤ 512 → _ := fun d h1 h2 => hp.high_frame (d := d) (.inl hf) h1 h2
  have h64 : ∀ d, 256 ≤ d → d + 8 ≤ 512 → _ := fun d h1 h2 => hp.high_frame64 (d := d) (.inl hf) h1 h2
  refine ⟨hsi.trans hc.esi, hsp.trans hc.esp, hrd.trans hc.rd, hwr.trans hc.wr,
    hc.frame.trans (hf.sub fun r hr => ⟨scrR s₀, by simp, by
      simp only [List.mem_singleton] at hr; subst hr; exact Region.sub_prefix (by decide)⟩), ?_, fun p h => ?_,
    (h32 _ (by decide) (by decide)).trans hc.bl, (h32 _ (by decide) (by decide)).trans hc.n,
    (h64 _ (by decide) (by decide)).trans hc.tlo, (h64 _ (by decide) (by decide)).trans hc.thi,
    (h64 _ (by decide) (by decide)).trans hc.f⟩
  · rw [← hc.state]
    apply Vector.ext; intro j hj
    rw [stateAt_rd64 hp.st_fits _ hj, stateAt_rd64 hp.st_fits _ hj]
    exact rd64_frame hf (by simpa using hp.st_scr.sub_right (Region.sub_prefix (by decide))) hp.st_fits (by omega_arith)
  · have := saved_bounds p h
    exact (h32 _ (by omega_arith) this.2).trans (hc.saved p h)

theorem blk_rd64 {s₀ : State} (hp : Pre s₀) {i : Nat} (hi : i < nb s₀) (j : Fin 16) :
    blk s₀ i j = rd64 s₀.mem (blkAddr s₀ i) (8 * j) := by
  have := hp.blk_fit hi
  have hj := j.2
  rw [rd64_eq (by omega_arith), hp.blk_addr hi]
  exact Proof.Blake2.blockAt_word _ _ _ hj

/-! ## Pairs of words in memory -/

theorem readW_rd64 (m : Mem) {x : BitVec 32} {o : Nat} (h : x.toNat + o + 8 ≤ 2 ^ 32) :
    m.readW (addr x o) 64 = rd64 m x o := by
  rw [rd64_eq h, addr_eq (by omega_arith)]

theorem rd64_wd (m : Mem) {x : BitVec 32} {k : Nat} (h : x.toNat + 8 * k + 8 ≤ 2 ^ 32) :
    rd64 m x (8 * k) = wd m (x.setWidth 64) k := rd64_eq h

theorem readW_pair (m : Mem) {x : BitVec 32} {o k : Nat} (ho : o = 8 * k) (h : x.toNat + o + 16 ≤ 2 ^ 32) :
    m.readW (addr x o) 128 = pr (rd64 m x o, rd64 m x (o + 8)) := by
  subst ho
  rw [show 8 * k + 8 = 8 * (k + 1) from rfl, rd64_wd _ (by omega_arith), rd64_wd _ (by omega_arith),
    addr_eq (by omega_arith), readW_two]

/-- The IV is in `scratch`. -/
def IVs (p : BitVec 32) (m : Mem) : Prop := ∀ k (hk : k < 8), rd64 m p (ivOff k) = Spec.Blake2.b.IV[k]

theorem IVs.mono {p : BitVec 32} {m m' : Mem} (h : IVs p m)
    (e : ∀ d, 128 ≤ d → d + 8 ≤ 192 → rd64 m' p d = rd64 m p d) : IVs p m' := fun k hk => by
  rw [e _ (by simp only [ivOff]; omega_arith) (by simp only [ivOff]; omega_arith)]; exact h k hk

namespace Pre
variable {s₀ : State} (hp : Pre s₀)
include hp

theorem acc16 {s : State} (hw : s.wr = s₀.wr) {d : Nat} (hd : d + 16 ≤ 512) : InRegions s.wr (addr (scr s₀) d) 16 :=
  ⟨scrR s₀, by simp [hw, hp.wr], contains_addr hd (by decide) hp.scr_fits⟩

theorem st16 {s : State} (hw : s.wr = s₀.wr) {d : Nat} (hd : d + 16 ≤ 64) : InRegions s.wr (addr (st s₀) d) 16 :=
  ⟨stR s₀, by simp [hw, hp.wr], contains_addr hd (by decide) hp.st_fits⟩

/-- `scratch` from offset 32 on is unchanged by the rounds and by writes of the state. -/
theorem rounds_frame {m m' : Mem} (hf : Frame [⟨(scr s₀).setWidth 64, 32⟩] m m' ∨ Frame [stR s₀] m m') {d : Nat}
    (hd : 32 ≤ d) (hd' : d + 8 ≤ 512) : rd64 m' (scr s₀) d = rd64 m (scr s₀) d := by
  have := hp.scr_fits
  have r : ∀ d, 32 ≤ d → d + 4 ≤ 512 → m'.readW (addr (scr s₀) d) 32 = m.readW (addr (scr s₀) d) 32 := by
    intro d hd hd'
    have hc : (⟨addr (scr s₀) d, 4⟩ : Region).Contains (addr (scr s₀) d) (32 / 8) := Region.contains_self _ _
    rcases hf with hf | hf
    · refine hf.readW hc ?_ (by decide)
      simp only [List.mem_singleton, forall_eq]
      rw [addr_eq (by omega_arith)]
      exact Offset.disjoint_base _ hd (by omega_arith)
    · refine hf.readW hc ?_ (by decide)
      simp only [List.mem_singleton, forall_eq]
      refine Region.Disjoint.sub_left hp.st_scr.symm ?_
      rw [addr_eq (by omega_arith)]
      exact Offset.sub_base _ (by omega_arith)
  simp only [rd64]
  rw [r _ hd (by omega_arith), r _ (by omega_arith) (by omega_arith)]

/-- The state is unchanged while only `scratch` is written. -/
theorem st_frame {m m' : Mem} {n : Nat} (hn : n ≤ 512) (hf : Frame [⟨(scr s₀).setWidth 64, n⟩] m m') {d : Nat}
    (hd : d + 8 ≤ 64) : rd64 m' (st s₀) d = rd64 m (st s₀) d :=
  rd64_frame hf (by simpa using hp.st_scr.sub_right (Region.sub_prefix hn)) hp.st_fits hd

end Pre

/-! ## The IV -/

theorem storeIV_ok {B : BitVec 32} (hfit : B.toNat + 512 ≤ 2 ^ 32) {s : State} (hD : s.gpr .esi = B)
    (hA : Acc s.wr B 512) :
    WP isa (.block storeIV) s fun t => (∀ r, r ≠ .eax → t.gpr r = s.gpr r) ∧ t.rd = s.rd ∧ t.wr = s.wr ∧
      Frame [⟨B.setWidth 64, 256⟩] s.mem t.mem ∧ IVs B t.mem := by
  unfold storeIV
  rw [← List.append_nil (ivWord 7 _)]
  refine ivWord_ok hD hA (by decide) _ fun s₀ g₀ d₀ w₀ m₀ => ?_
  refine ivWord_ok ((g₀ _ (by decide)).trans hD) (w₀ ▸ hA) (by decide) _ fun s₁ g₁ d₁ w₁ m₁ => ?_
  have G₁ : ∀ r, r ≠ .eax → s₁.gpr r = s.gpr r := fun r h => (g₁ r h).trans (g₀ r h)
  have W₁ := w₁.trans w₀
  refine ivWord_ok ((G₁ _ (by decide)).trans hD) (W₁ ▸ hA) (by decide) _ fun s₂ g₂ d₂ w₂ m₂ => ?_
  have G₂ : ∀ r, r ≠ .eax → s₂.gpr r = s.gpr r := fun r h => (g₂ r h).trans (G₁ r h)
  have W₂ := w₂.trans W₁
  refine ivWord_ok ((G₂ _ (by decide)).trans hD) (W₂ ▸ hA) (by decide) _ fun s₃ g₃ d₃ w₃ m₃ => ?_
  have G₃ : ∀ r, r ≠ .eax → s₃.gpr r = s.gpr r := fun r h => (g₃ r h).trans (G₂ r h)
  have W₃ := w₃.trans W₂
  refine ivWord_ok ((G₃ _ (by decide)).trans hD) (W₃ ▸ hA) (by decide) _ fun s₄ g₄ d₄ w₄ m₄ => ?_
  have G₄ : ∀ r, r ≠ .eax → s₄.gpr r = s.gpr r := fun r h => (g₄ r h).trans (G₃ r h)
  have W₄ := w₄.trans W₃
  refine ivWord_ok ((G₄ _ (by decide)).trans hD) (W₄ ▸ hA) (by decide) _ fun s₅ g₅ d₅ w₅ m₅ => ?_
  have G₅ : ∀ r, r ≠ .eax → s₅.gpr r = s.gpr r := fun r h => (g₅ r h).trans (G₄ r h)
  have W₅ := w₅.trans W₄
  refine ivWord_ok ((G₅ _ (by decide)).trans hD) (W₅ ▸ hA) (by decide) _ fun s₆ g₆ d₆ w₆ m₆ => ?_
  have G₆ : ∀ r, r ≠ .eax → s₆.gpr r = s.gpr r := fun r h => (g₆ r h).trans (G₅ r h)
  have W₆ := w₆.trans W₅
  refine ivWord_ok ((G₆ _ (by decide)).trans hD) (W₆ ▸ hA) (by decide) _ fun s₇ g₇ d₇ w₇ m₇ => WP.block_nil ?_
  refine ⟨fun r h => (g₇ r h).trans (G₆ r h), by rw [d₇, d₆, d₅, d₄, d₃, d₂, d₁, d₀], w₇.trans W₆, ?_, ?_⟩
  · have hm := List.mem_singleton_self (⟨B.setWidth 64, 256⟩ : Region)
    have fw : ∀ {m m' : Mem} {o : Nat} (v : BitVec 64), o + 8 ≤ 256 → Frame [⟨B.setWidth 64, 256⟩] m m' →
        Frame [⟨B.setWidth 64, 256⟩] m (write64 m' B o v) :=
      fun v ho h => Proof.Sha512.X86.frame_write64 h hm (by omega_arith) ho v
    rw [m₇, m₆, m₅, m₄, m₃, m₂, m₁, m₀]
    exact fw _ (by decide) (fw _ (by decide) (fw _ (by decide) (fw _ (by decide) (fw _ (by decide)
      (fw _ (by decide) (fw _ (by decide) (fw _ (by decide) (Frame.refl _ _))))))))
  · have n := rw64_ne hfit; have e := rw64_self hfit
    intro k hk
    match k with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp (disch := decide) only [m₇, m₆, m₅, m₄, m₃, m₂, m₁, m₀, n, e]
    | k + 8 => exact absurd hk (by omega_arith)

/-! ## Initializing the work vector -/

theorem initStore_ok {s₀ : State} (hp : Pre s₀) {i : Nat} {s : State} (hc : Common s₀ i s)
    (hiv : IVs (scr s₀) s.mem) {h : HashValue 64} (hh : stateAt 64 s.mem ((st s₀).setWidth 64) = h) :
    WP isa (.block initStore) s fun t => t.gpr .edi = blkAddr s₀ i ∧ t.gpr .ecx = st s₀ ∧
      t.gpr .esi = scr s₀ ∧ t.gpr .esp = esp₀ s₀ ∧ t.rd = s.rd ∧ t.wr = s.wr ∧
      Frame [⟨(scr s₀).setWidth 64, 32⟩] s.mem t.mem ∧
      t.mem.readW (addr (scr s₀) (16 * 0)) 128 = pr (h[6], h[7]) ∧
      t.mem.readW (addr (scr s₀) (16 * 1)) 128 = pr (Spec.Blake2.b.IV[6] ^^^ flagW (fl s₀), Spec.Blake2.b.IV[7]) := by
  have fV := hp.scr_fits
  have fS := hp.st_fits
  have a16 : ∀ d, d + 16 ≤ 512 → InRegions (s.rd ++ s.wr) (addr (scr s₀) d) 16 := fun d h => mem_rd (hp.acc16 hc.wr h)
  have c16 : ∀ d, d + 16 ≤ 64 → InRegions (s.rd ++ s.wr) (addr (st s₀) d) 16 := fun d h => mem_rd (hp.st16 hc.wr h)
  have a8 : InRegions (s.rd ++ s.wr) (addr (scr s₀) 280) 8 :=
    ⟨scrR s₀, by simp [hc.wr, hp.wr], contains_addr (by decide) (by decide) fV⟩
  have o16 : ∀ d, d + 16 ≤ 512 → InRegions s.wr (addr (scr s₀) d) 16 := fun d h => hp.acc16 hc.wr h
  have ib := hp.in_scr (s := s) hc.wr (d := 256) (by decide)
  have ia := hp.in_arg (s := s) hc.rd (d := 4) (by decide) (by decide)
  have ea : s.mem.readW (addr (esp₀ s₀) 4) 32 = st s₀ := hp.arg_frame hc.frame (i := 0) (by decide)
  have eb : s.mem.readW (addr (scr s₀) 256) 32 = blkAddr s₀ i := hc.bl
  have ef : s.mem.readW (addr (scr s₀) 280) 64 = flagW (fl s₀) := (readW_rd64 _ (by omega_arith)).trans hc.f
  -- The words of the state.
  have hS : ∀ k (hk : k < 8), rd64 s.mem (st s₀) (8 * k) = h[k] := fun k hk => by
    rw [← stateAt_rd64 fS _ hk]; simp only [hh]
  have i₆ : rd64 s.mem (scr s₀) 176 = Spec.Blake2.b.IV[6] := hiv 6 (by decide)
  have i₇ : rd64 s.mem (scr s₀) (176 + 8) = Spec.Blake2.b.IV[7] := hiv 7 (by decide)
  have e₇ : XBinOp.eval .pxor (s.mem.readW (addr (scr s₀) 176) 128)
      ((0 : BitVec 64) ++ flagW (fl s₀)) = pr (Spec.Blake2.b.IV[6] ^^^ flagW (fl s₀), Spec.Blake2.b.IV[7]) := by
    rw [readW_pair _ (o := 176) (k := 22) rfl (by omega_arith), zero_append, pr_pxor, i₆, i₇]
    exact congrArg pr (Prod.ext rfl BitVec.xor_zero)
  generalize hm₁ : s.mem.writeW (addr (scr s₀) 16) (pr (Spec.Blake2.b.IV[6] ^^^ flagW (fl s₀), Spec.Blake2.b.IV[7])) = m₁
  generalize hm₂ : m₁.writeW (addr (scr s₀) 0) (pr (h[6], h[7])) = m₂
  have hm := List.mem_singleton_self (⟨(scr s₀).setWidth 64, 32⟩ : Region)
  have F₁ : Frame [⟨(scr s₀).setWidth 64, 32⟩] s.mem m₁ :=
    hm₁ ▸ (Frame.refl _ _).writeW hm _ (contains_addr (by decide) (by decide) (by omega_arith))
  have F₂ : Frame [⟨(scr s₀).setWidth 64, 32⟩] s.mem m₂ :=
    hm₂ ▸ F₁.writeW hm _ (contains_addr (by decide) (by decide) (by omega_arith))
  have e₃ : m₁.readW (addr (st s₀) 48) 128 = pr (h[6], h[7]) := by
    rw [readW_pair _ (o := 48) (k := 6) rfl (by omega_arith), hp.st_frame (by decide) F₁ (by decide),
      hp.st_frame (by decide) F₁ (by decide)]
    exact congrArg pr (Prod.ext (hS 6 (by decide)) (hS 7 (by decide)))
  have f₀ : m₂.readW (addr (scr s₀) (16 * 0)) 128 = pr (h[6], h[7]) := by
    rw [← hm₂]; exact Mem.readW_writeW_self m₁ _ 16 _ (by decide)
  have f₁ : m₂.readW (addr (scr s₀) (16 * 1)) 128 =
      pr (Spec.Blake2.b.IV[6] ^^^ flagW (fl s₀), Spec.Blake2.b.IV[7]) := by
    rw [← hm₂]
    refine (Mem.readW_writeW_sep (Proof.Sha256.X86.Stream.addr_sep (n := 16) (k := 16) (by omega_arith)
      (by omega_arith) (by omega_arith)) (by decide)).trans ?_
    rw [← hm₁]
    exact Mem.readW_writeW_self s.mem _ 16 _ (by decide)
  apply WP.of_runBlock
  simp only [initStore, blOff, fOff, ivOff, xb, at_, sc, runBlock_cons, runStep_some, runBlock_nil, reduceExec,
    XOp.exec, State.load32, State.load64, State.load128, State.store128, ea_mk, readSrc, hc.esi, hc.esp, ia, ib, ea, eb, ef,
    a8, a16, c16, o16, Nat.reduceMul, Nat.reduceAdd, Nat.reduceLeDiff, ite_true, Option.map_some, Option.some.injEq,
    exists_eq_left', RegUpd.gpr_setReg, RegUpd.mem_setReg, RegUpd.rd_setReg, RegUpd.wr_setReg, RegUpd.gpr_setXmm,
    RegUpd.mem_setXmm, RegUpd.rd_setXmm, RegUpd.wr_setXmm, RegUpd.xmm_setXmm_self, RegUpd.xmm_setXmm_of_ne,
    reduceCtorEq, not_false_eq_true, ite_false, e₇, hm₁, e₃, hm₂, true_and]
  exact ⟨F₂, f₀, f₁⟩

theorem initLoad_ok {s₀ : State} (hp : Pre s₀) {i : Nat} {s t : State} (hc : Common s₀ i s)
    (hiv : IVs (scr s₀) s.mem) {h : HashValue 64} (hh : stateAt 64 s.mem ((st s₀).setWidth 64) = h)
    (tcx : t.gpr .ecx = st s₀) (tsi : t.gpr .esi = scr s₀) (twr : t.wr = s₀.wr)
    (F₂ : Frame [⟨(scr s₀).setWidth 64, 32⟩] s.mem t.mem)
    (f₀ : t.mem.readW (addr (scr s₀) (16 * 0)) 128 = pr (h[6], h[7]))
    (f₁ : t.mem.readW (addr (scr s₀) (16 * 1)) 128 =
      pr (Spec.Blake2.b.IV[6] ^^^ flagW (fl s₀), Spec.Blake2.b.IV[7])) :
    WP isa (.block initLoad) t fun u =>
      Is (pairsOf (scr s₀) u) (V0 h (t₀ s₀ + i * Spec.Blake2.blockBytes 64) (fl s₀)) ∧
      u.mem = t.mem ∧ u.gpr .edx = 2 ∧ (∀ r, r ≠ .edx → u.gpr r = t.gpr r) ∧ u.rd = t.rd ∧ u.wr = t.wr := by
  have fV := hp.scr_fits
  have fS := hp.st_fits
  have a16 : ∀ d, d + 16 ≤ 512 → InRegions (t.rd ++ t.wr) (addr (scr s₀) d) 16 := fun d h => mem_rd (hp.acc16 twr h)
  have c16 : ∀ d, d + 16 ≤ 64 → InRegions (t.rd ++ t.wr) (addr (st s₀) d) 16 := fun d h => mem_rd (hp.st16 twr h)
  have hS : ∀ k (hk : k < 8), rd64 s.mem (st s₀) (8 * k) = h[k] := fun k hk => by
    rw [← stateAt_rd64 fS _ hk]; simp only [hh]
  have r : ∀ (d k : Nat), 32 ≤ d → d + 16 ≤ 512 → d = 8 * k →
      t.mem.readW (addr (scr s₀) d) 128 = pr (rd64 s.mem (scr s₀) d, rd64 s.mem (scr s₀) (d + 8)) := by
    intro d k h1 h2 h3
    rw [readW_pair _ h3 (by omega_arith), hp.rounds_frame (.inl F₂) h1 (by omega_arith),
      hp.rounds_frame (.inl F₂) (by omega_arith) (by omega_arith)]
  have r' : ∀ (d k : Nat), d + 16 ≤ 64 → d = 8 * k →
      t.mem.readW (addr (st s₀) d) 128 = pr (rd64 s.mem (st s₀) d, rd64 s.mem (st s₀) (d + 8)) := by
    intro d k h2 h3
    rw [readW_pair _ h3 (by omega_arith), hp.st_frame (by decide) F₂ (by omega_arith),
      hp.st_frame (by decide) F₂ (by omega_arith)]
  have v₂ : t.mem.readW (addr (scr s₀) 128) 128 = pr (Spec.Blake2.b.IV[0], Spec.Blake2.b.IV[1]) :=
    (r 128 16 (by decide) (by decide) rfl).trans (congrArg pr (Prod.ext (hiv 0 (by decide)) (hiv 1 (by decide))))
  have v₇ : t.mem.readW (addr (scr s₀) 144) 128 = pr (Spec.Blake2.b.IV[2], Spec.Blake2.b.IV[3]) :=
    (r 144 18 (by decide) (by decide) rfl).trans (congrArg pr (Prod.ext (hiv 2 (by decide)) (hiv 3 (by decide))))
  have v₃ : t.mem.readW (addr (scr s₀) 160) 128 = pr (Spec.Blake2.b.IV[4], Spec.Blake2.b.IV[5]) :=
    (r 160 20 (by decide) (by decide) rfl).trans (congrArg pr (Prod.ext (hiv 4 (by decide)) (hiv 5 (by decide))))
  have vt : t.mem.readW (addr (scr s₀) 264) 128 = pr (BitVec.ofNat 64 (t₀ s₀ + i * Spec.Blake2.blockBytes 64),
      BitVec.ofNat 64 ((t₀ s₀ + i * Spec.Blake2.blockBytes 64) / 2 ^ 64)) :=
    (r 264 33 (by decide) (by decide) rfl).trans (congrArg pr (Prod.ext hc.tlo hc.thi))
  have u₀ : t.mem.readW (addr (st s₀) 0) 128 = pr (h[0], h[1]) :=
    (r' 0 0 (by decide) rfl).trans (congrArg pr (Prod.ext (hS 0 (by decide)) (hS 1 (by decide))))
  have u₂ : t.mem.readW (addr (st s₀) 16) 128 = pr (h[2], h[3]) :=
    (r' 16 2 (by decide) rfl).trans (congrArg pr (Prod.ext (hS 2 (by decide)) (hS 3 (by decide))))
  have u₄ : t.mem.readW (addr (st s₀) 32) 128 = pr (h[4], h[5]) :=
    (r' 32 4 (by decide) rfl).trans (congrArg pr (Prod.ext (hS 4 (by decide)) (hS 5 (by decide))))
  apply WP.of_runBlock
  simp only [initLoad, tOff, ivOff, xb, at_, runBlock_cons, runStep_some, runBlock_nil, reduceExec, XOp.exec,
    State.load128, ea_mk, readSrc, tsi, tcx, a16, c16, Nat.reduceMul, Nat.reduceAdd, Nat.reduceLeDiff, ite_true,
    Option.map_some, Option.some.injEq, exists_eq_left', RegUpd.gpr_setXmm, RegUpd.mem_setXmm, RegUpd.rd_setXmm,
    RegUpd.wr_setXmm, RegUpd.xmm_setXmm_self, RegUpd.xmm_setXmm_of_ne, reduceCtorEq, not_false_eq_true,
    v₂, v₃, v₇, vt, u₀, u₂, u₄, pr_pxor]
  refine ⟨?_, by simp only [RegUpd.mem_setReg, RegUpd.mem_setXmm], ?_, fun r hr => ?_,
    by simp only [RegUpd.rd_setReg, RegUpd.rd_setXmm], by simp only [RegUpd.wr_setReg, RegUpd.wr_setXmm]⟩
  · constructor <;>
    simp only [pairsOf, RegUpd.xmm_setReg, RegUpd.mem_setReg, RegUpd.mem_setXmm, RegUpd.xmm_setXmm_self,
      RegUpd.xmm_setXmm_of_ne, reduceCtorEq, not_false_eq_true, qword_pr_0, qword_pr_1, f₀, f₁, V0_get,
      Nat.reduceLT, Nat.reduceEqDiff, Nat.reduceSub, dite_true, dite_false, ite_true, ite_false]
  · simp only [RegUpd.gpr_setReg, ite_true]
  · simp only [RegUpd.gpr_setReg, RegUpd.gpr_setXmm, hr, ite_false]

theorem init_ok {s₀ : State} (hp : Pre s₀) {i : Nat} {s : State} (hc : Common s₀ i s)
    (hiv : IVs (scr s₀) s.mem) :
    WP isa (.block (initStore ++ initLoad)) s fun t =>
      RI (scr s₀) t (V0 (stateAt 64 s.mem ((st s₀).setWidth 64)) (t₀ s₀ + i * Spec.Blake2.blockBytes 64) (fl s₀)) t ∧
      Frame [⟨(scr s₀).setWidth 64, 32⟩] s.mem t.mem ∧ t.gpr .edx = 2 ∧ t.gpr .edi = blkAddr s₀ i ∧
      t.gpr .ecx = st s₀ ∧ t.gpr .esi = scr s₀ ∧ t.gpr .esp = esp₀ s₀ ∧ t.rd = s₀.rd ∧ t.wr = s₀.wr := by
  refine WP.block_append ((initStore_ok hp hc hiv rfl).mono fun t ⟨tdi, tcx, tsi, tsp, trd, twr, F, f₀, f₁⟩ => ?_)
  refine (initLoad_ok hp hc hiv rfl tcx tsi (twr.trans hc.wr) F f₀ f₁).mono
    fun u ⟨hv, m, dx, g, rd, wr⟩ => ?_
  exact ⟨⟨hv, fun _ _ => rfl, rfl, rfl, Frame.refl _ _⟩, m ▸ F, dx, (g _ (by decide)).trans tdi,
    (g _ (by decide)).trans tcx, (g _ (by decide)).trans tsi, (g _ (by decide)).trans tsp,
    rd.trans (trd.trans hc.rd), wr.trans (twr.trans hc.wr)⟩

/-! ## XORing the work vector into the state -/

theorem finishPair_ok {r q : XReg} (hr : r ≠ .xmm5) {c : BitVec 32} {o : Nat} {s : State}
    (hc : s.gpr .ecx = c) (hw : InRegions s.wr (addr c o) 16) {A B H : Two} (hA : s.xmm r = pr A)
    (hB : s.xmm q = pr B) (hH : s.mem.readW (addr c o) 128 = pr H) :
    WP isa (.block (finishPair r q o)) s fun t =>
      t.mem = s.mem.writeW (addr c o) (pr (H.1 ^^^ (A.1 ^^^ B.1), H.2 ^^^ (A.2 ^^^ B.2))) ∧
      (∀ x, x ≠ r → x ≠ .xmm5 → t.xmm x = s.xmm x) ∧ t.gpr = s.gpr ∧ t.rd = s.rd ∧ t.wr = s.wr := by
  have hd := mem_rd hw
  apply WP.of_runBlock
  simp only [finishPair, xb, at_, runBlock_cons, runStep_some, runBlock_nil, reduceExec, XOp.exec, State.load128,
    State.store128, ea_mk, hc, hd, hw, ite_true, Option.map_some, Option.some.injEq, exists_eq_left',
    RegUpd.gpr_setXmm, RegUpd.mem_setXmm, RegUpd.rd_setXmm, RegUpd.wr_setXmm, RegUpd.xmm_setXmm_self,
    RegUpd.xmm_setXmm_of_ne, hr, not_false_eq_true, hA, hB, hH, pr_pxor, true_and, and_true]
  exact fun x h1 h2 => by simp only [RegUpd.xmm_setXmm_of_ne, h1, h2, not_false_eq_true]

theorem finish_ok {s₀ : State} (hp : Pre s₀) {s : State} (hcx : s.gpr .ecx = st s₀) (hsi : s.gpr .esi = scr s₀)
    (hw : s.wr = s₀.wr) {v : Work 64} (hv : Is (pairsOf (scr s₀) s) v) :
    WP isa (.block finish) s fun t =>
      (∀ k (hk : k < 8), rd64 t.mem (st s₀) (8 * k) =
        rd64 s.mem (st s₀) (8 * k) ^^^ v[k]'(by omega_arith) ^^^ v[k + 8]'(by omega_arith)) ∧
      t.gpr = s.gpr ∧ t.rd = s.rd ∧ t.wr = s.wr ∧ Frame [stR s₀] s.mem t.mem := by
  have fV := hp.scr_fits
  have fS := hp.st_fits
  have xq : ∀ {r : XReg} {w : Two}, (pairsOf (scr s₀) s).x r = w → s.xmm r = pr w := fun h => by
    rw [← h]; exact (pr_qword _).symm
  have fq : ∀ {i : Nat} {w : Two}, (pairsOf (scr s₀) s).f i = w →
      s.mem.readW (addr (scr s₀) (16 * i)) 128 = pr w := fun h => by rw [← h]; exact (pr_qword _).symm
  have a₀ := xq hv.a₀; have a₂ := xq hv.a₂; have b₀ := xq hv.b₀; have c₀ := xq hv.c₀; have c₂ := xq hv.c₂
  have d₀ := xq hv.d₀; have b₂ := fq hv.b₂; have d₂ := fq hv.d₂
  have hm := List.mem_singleton_self (stR s₀)
  have ct : ∀ d, d + 16 ≤ 64 → (stR s₀).Contains (addr (st s₀) d) (128 / 8) := fun d h => contains_addr h (by decide) fS
  have R : ∀ (m : Mem) (k : Nat), k < 7 → m.readW (addr (st s₀) (8 * k)) 128 =
      pr (rd64 m (st s₀) (8 * k), rd64 m (st s₀) (8 * (k + 1))) := fun m k h =>
    readW_pair m rfl (by omega_arith)
  have W : ∀ (m : Mem) (i k : Nat) (w : Two), i < 7 → k < 8 →
      rd64 (m.writeW (addr (st s₀) (8 * i)) (pr w)) (st s₀) (8 * k) =
        if k = i then w.1 else if k = i + 1 then w.2 else rd64 m (st s₀) (8 * k) := by
    intro m i k w hi hk
    rw [rd64_wd _ (by omega_arith), rd64_wd _ (by omega_arith), addr_eq (by omega_arith)]
    exact wd_write m _ w (by omega_arith) (by omega_arith)
  unfold finish
  refine WP.block_append ((finishPair_ok (by decide) hcx (hp.st16 hw (by decide)) a₀ c₀
    (R s.mem 0 (by decide))).mono fun s₁ ⟨m₁, x₁, g₁, rd₁, wr₁⟩ => ?_)
  refine WP.block_append ((finishPair_ok (by decide) ((congrFun g₁ _).trans hcx)
    (hp.st16 (wr₁.trans hw) (by decide)) ((x₁ _ (by decide) (by decide)).trans a₂)
    ((x₁ _ (by decide) (by decide)).trans c₂) (R s₁.mem 2 (by decide))).mono fun s₂ ⟨m₂, x₂, g₂, rd₂, wr₂⟩ => ?_)
  have G₂ := g₂.trans g₁; have W₂ := wr₂.trans wr₁
  refine WP.block_append ((finishPair_ok (by decide) ((congrFun G₂ _).trans hcx)
    (hp.st16 (W₂.trans hw) (by decide))
    ((x₂ _ (by decide) (by decide)).trans ((x₁ _ (by decide) (by decide)).trans b₀))
    ((x₂ _ (by decide) (by decide)).trans ((x₁ _ (by decide) (by decide)).trans d₀))
    (R s₂.mem 4 (by decide))).mono fun s₃ ⟨m₃, x₃, g₃, rd₃, wr₃⟩ => ?_)
  have G₃ := g₃.trans G₂; have W₃ := wr₃.trans W₂
  have F₃ : Frame [stR s₀] s.mem s₃.mem := by
    rw [m₃, m₂, m₁]
    exact (((Frame.refl _ _).writeW hm _ (ct 0 (by decide))).writeW hm _ (ct 16 (by decide))).writeW hm _
      (ct 32 (by decide))
  have K : ∀ d, d + 16 ≤ 512 → s₃.mem.readW (addr (scr s₀) d) 128 = s.mem.readW (addr (scr s₀) d) 128 := fun d hd =>
    F₃.readW (contains_addr (len := 512) hd (by decide) fV) (by simpa using hp.st_scr.symm) (by decide)
  have i₀ := mem_rd (hp.acc16 (s := s₃) (W₃.trans hw) (d := 0) (by decide))
  have i₁ := mem_rd (hp.acc16 (s := s₃) (W₃.trans hw) (d := 16) (by decide))
  refine WP.block_append (WP.mono (Q := fun (t : State) => t.xmm .xmm1 = pr (v[6], v[7]) ∧
    t.xmm .xmm3 = pr (v[14], v[15]) ∧ t.gpr = s₃.gpr ∧ t.rd = s₃.rd ∧ t.wr = s₃.wr ∧ t.mem = s₃.mem) ?_
    fun s₄ ⟨b₄, d₄, g₄, rd₄, wr₄, m₄⟩ => ?_)
  · apply WP.of_runBlock
    simp only [at_, runBlock_cons, runStep_some, runBlock_nil, reduceExec, State.load128, ea_mk, G₃, hsi, i₀, i₁,
      ite_true, Option.map_some, Option.some.injEq, exists_eq_left', RegUpd.gpr_setXmm, RegUpd.mem_setXmm,
      RegUpd.rd_setXmm, RegUpd.wr_setXmm, RegUpd.xmm_setXmm_self, RegUpd.xmm_setXmm_of_ne, reduceCtorEq,
      not_false_eq_true, and_self, and_true]
    exact ⟨(K 0 (by decide)).trans b₂, (K 16 (by decide)).trans d₂⟩
  refine (finishPair_ok (by decide) ((congrFun (g₄.trans G₃) _).trans hcx)
    (hp.st16 ((wr₄.trans W₃).trans hw) (by decide)) b₄ d₄ (R s₄.mem 6 (by decide))).mono
    fun s₅ ⟨m₅, _, g₅, rd₅, wr₅⟩ => ?_
  refine ⟨fun k hk => ?_, g₅.trans (g₄.trans G₃), by rw [rd₅, rd₄, rd₃, rd₂, rd₁], wr₅.trans (wr₄.trans W₃), ?_⟩
  · rw [m₅, m₄, m₃, m₂, m₁]
    match k with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp (disch := decide) only [W, Nat.reduceEqDiff, Nat.reduceAdd, ite_true, ite_false, BitVec.xor_assoc]
    | k + 8 => exact absurd hk (by omega_arith)
  · rw [m₅, m₄]
    exact F₃.writeW hm _ (ct 48 (by decide))

/-! ## The parameters after `advance` -/

theorem advMem_frame {s₀ : State} (hp : Pre s₀) (m : Mem) : Frame [scrR s₀] m (advMem (scr s₀) m) := by
  obtain c : ∀ d, d + 4 ≤ 512 → (scrR s₀).Contains (addr (scr s₀) d) (32 / 8) :=
    fun d hd => contains_addr hd (by omega_arith) hp.scr_fits
  obtain hm := List.mem_singleton_self (scrR s₀)
  simp only [advMem]
  exact ((((((Frame.refl _ _).writeW hm _ (c _ (by decide))).writeW hm _ (c _ (by decide))).writeW
    hm _ (c _ (by decide))).writeW hm _ (c _ (by decide))).writeW hm _ (c _ (by decide))).writeW hm _
    (c _ (by decide))

/-- A 64-bit addition of a 32-bit constant, by `add` and `adc` of the halves. -/
theorem add_halves (L H : BitVec 32) (y : BitVec 32) :
    (H + 0 + (BitVec.ofBool (decide (2 ^ 32 ≤ L.toNat + y.toNat))).setWidth 32) ++ (L + y) =
      (H ++ L) + y.setWidth 64 := by
  apply Proof.Sha512.Word64.eq_of_lo_hi
  · rw [lo_append, Proof.Sha512.Word64.lo_add, lo_append]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp [lo]
    exact (Nat.mod_eq_of_lt y.isLt).symm
  · rw [hi_append, Proof.Sha512.Word64.hi_add, hi_append, lo_append, Proof.Sha512.X86.carry_eq]
    obtain e1 : hi (y.setWidth 64) = 0 := by
      apply BitVec.eq_of_toNat_eq
      rw [Proof.Sha512.Word64.hi_toNat]; simp; omega_arith
    obtain e2 : (lo (y.setWidth 64)).toNat = y.toNat := by
      rw [Proof.Sha512.Word64.lo_toNat]; simp; exact y.isLt
    rw [e1, e2]

/-- The carry out of `add_halves`. -/
theorem carry_halves (L H : BitVec 32) (y : BitVec 32) :
    (2 ^ 32 ≤ H.toNat + (0 : BitVec 32).toNat +
      (decide (2 ^ 32 ≤ L.toNat + y.toNat)).toNat) ↔ 2 ^ 64 ≤ (H ++ L).toNat + y.toNat := by
  obtain hL := L.isLt; have hH := H.isLt; have hy := y.isLt
  obtain e : (H ++ L).toNat = H.toNat * 2 ^ 32 + L.toNat := by
    have := Proof.Sha512.Word64.hi_toNat (H ++ L)
    have := Proof.Sha512.Word64.lo_toNat (H ++ L)
    rw [hi_append] at *; rw [lo_append] at *
    omega_arith
  rw [e]
  by_cases h : 2 ^ 32 ≤ L.toNat + y.toNat <;> simp [h] <;> omega_arith

/-- The carry into the high 64 bits of the counter, by `adc` of their halves. -/
theorem adc_halves (L H : BitVec 32) (c : Bool) :
    (H + 0 + (BitVec.ofBool (decide (2 ^ 32 ≤ L.toNat + (0 : BitVec 32).toNat + c.toNat))).setWidth 32) ++
      (L + 0 + (BitVec.ofBool c).setWidth 32) = (H ++ L) + (BitVec.ofBool c).setWidth 64 := by
  apply Proof.Sha512.Word64.eq_of_lo_hi
  · rw [lo_append, Proof.Sha512.Word64.lo_add, lo_append]
    apply BitVec.eq_of_toNat_eq
    cases c <;> simp [lo]
  · rw [hi_append, Proof.Sha512.Word64.hi_add, hi_append, lo_append]
    obtain e1 : hi ((BitVec.ofBool c).setWidth 64) = 0 := by cases c <;> decide
    obtain e2 : (lo ((BitVec.ofBool c).setWidth 64)).toNat = c.toNat := by cases c <;> decide
    rw [e1, e2]
    by_cases h : 2 ^ 32 ≤ L.toNat + c.toNat <;> simp [h]

theorem carry_ofNat (T : Nat) : BitVec.ofNat 64 (T / 2 ^ 64) +
    (BitVec.ofBool (decide (2 ^ 64 ≤ (BitVec.ofNat 64 T).toNat + 128))).setWidth 64 =
    BitVec.ofNat 64 ((T + 128) / 2 ^ 64) := by
  apply BitVec.eq_of_toNat_eq
  by_cases h : 2 ^ 64 ≤ T % 2 ^ 64 + 128
  · simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_setWidth, BitVec.toNat_ofBool, h,
      decide_true, Bool.toNat_true]
    omega_arith
  · simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_setWidth, BitVec.toNat_ofBool, h,
      decide_false, Bool.toNat_false]
    omega_arith

theorem advMem_reads {B : BitVec 32} (hfit : B.toNat + 512 ≤ 2 ^ 32) (m : Mem) :
    (advMem B m).readW (addr B blOff) 32 = m.readW (addr B blOff) 32 + 128 ∧
    (advMem B m).readW (addr B nOff) 32 = m.readW (addr B nOff) 32 - 1 ∧
    rd64 (advMem B m) B tOff = rd64 m B tOff + 128 ∧
    rd64 (advMem B m) B (tOff + 8) = rd64 m B (tOff + 8) +
      (BitVec.ofBool (decide (2 ^ 64 ≤ (rd64 m B tOff).toNat + 128))).setWidth 64 ∧
    ∀ d, (d + 4 ≤ 256 ∨ 280 ≤ d ∧ d + 4 ≤ 512) → (advMem B m).readW (addr B d) 32 = m.readW (addr B d) 32 := by
  obtain r32 := rw32_ne hfit
  refine ⟨?_, ?_, ?_, ?_, fun d h1 => ?_⟩
  · simp (disch := decide) only [advMem, r32, Mem.readW_writeW_self32]
  · simp (disch := decide) only [advMem, Mem.readW_writeW_self32]
  · simp (disch := decide) only [advMem, rd64, r32, Mem.readW_writeW_self32]
    exact add_halves _ _ 128
  · simp only [rd64]
    rw [show tOff + 8 + 4 = tOff + 12 from rfl]
    simp (disch := decide) only [advMem, r32, Mem.readW_writeW_self32]
    rw [adc_halves, decide_eq_decide.mpr (carry_halves _ _ 128)]
    rfl
  · simp only [advMem]
    have h2 : d + 4 ≤ 512 := by omega_arith
    rw [r32 _ _ (by decide) h2 (by simp only [nOff]; omega_arith), r32 _ _ (by decide) h2 (by simp only [tOff]; omega_arith),
      r32 _ _ (by decide) h2 (by simp only [tOff]; omega_arith), r32 _ _ (by decide) h2 (by simp only [tOff]; omega_arith),
      r32 _ _ (by decide) h2 (by simp only [tOff]; omega_arith), r32 _ _ (by decide) h2 (by simp only [blOff]; omega_arith)]

/-! ## One block -/

theorem body_ok {s₀ : State} (hp : Pre s₀) {i : Nat} (hi : i < nb s₀) {s : State}
    (hc : Common s₀ i s) (hiv : IVs (scr s₀) s.mem) :
    WP isa body s fun s' => (Common s₀ (i + 1) s' ∧ IVs (scr s₀) s'.mem) ∧
      s'.zf = some (BitVec.ofNat 32 (nb s₀ - (i + 1)) == 0) := by
  have fV := hp.scr_fits
  have fS := hp.st_fits
  have fB := hp.blk_fit hi
  refine WP.seq (WP.mono (init_ok hp hc hiv) fun sb ⟨hR, fb, dxb, dib, cxb, esib, espb, rdb, wrb⟩ => ?_)
  have sub32 : ∀ r ∈ [(⟨(scr s₀).setWidth 64, 32⟩ : Region)], ∃ r' ∈ [stR s₀, scrR s₀],
      Region.Sub r r' := fun r hr => ⟨scrR s₀, by simp, by
        simp only [List.mem_singleton] at hr; subst hr; exact Region.sub_prefix (by omega_arith)⟩
  have hM : Msg (blkAddr s₀ i) (blk s₀ i) sb := by
    refine ⟨fun j => ?_, fun j => ?_⟩
    · have hj := j.2
      rw [readW_rd64 _ (by omega_arith), blk_rd64 hp hi j]
      exact rd64_frame (hc.frame.trans (fb.sub sub32)) (hp.blk_disj hi) fB (by omega_arith)
    · have hj := j.2
      rw [rdb, wrb]
      refine ⟨blR s₀, by simp [hp.rd], ?_⟩
      rw [show addr (blkAddr s₀ i) (8 * j) = addr (bp s₀) (128 * i + 8 * j) by
        simp only [addr, blkAddr, BitVec.add_assoc, BitVec.ofNat_add]]
      exact contains_addr (by have : i + 1 ≤ nb s₀ := hi; omega_arith) (by decide) hp.blk_fits
  refine WP.seq (WP.mono (rounds_ok esib dib (by omega_arith) hM fB
    (hp.blk_scr.sub_left (hp.blk_sub hi) |>.sub_right (Region.sub_prefix (by decide)))
    (fun j hj => hp.acc16 wrb (by omega_arith)) hR dxb) fun sc hR' => ?_)
  generalize hvR : (List.range 12).foldl (Spec.Blake2.round Spec.Blake2.b (blk s₀ i))
    (V0 (stateAt 64 s.mem ((st s₀).setWidth 64)) (t₀ s₀ + i * Spec.Blake2.blockBytes 64)
      (fl s₀)) = vR at hR'
  have esic : sc.gpr .esi = scr s₀ := (hR'.gpr _ (by decide)).trans esib
  have espc : sc.gpr .esp = esp₀ s₀ := (hR'.gpr _ (by decide)).trans espb
  have rdc : sc.rd = s₀.rd := hR'.rd.trans rdb
  have wrc : sc.wr = s₀.wr := hR'.wr.trans wrb
  have Fc : Frame [⟨(scr s₀).setWidth 64, 32⟩] s.mem sc.mem := fb.trans hR'.frame
  -- XOR the work vector into the state.
  refine WP.block_append (WP.mono (finish_ok hp ((hR'.gpr _ (by decide)).trans cxb) esic wrc hR'.is)
    fun se ⟨hst, ge, rde, wre', Fe⟩ => ?_)
  have esie : se.gpr .esi = scr s₀ := (congrFun ge _).trans esic
  have wre : se.wr = s₀.wr := wre'.trans wrc
  -- Advance.
  refine WP.mono (advance_ok fV esie (hp.acc wre)) fun sf ⟨mf, zf, gf, rdf, wrf⟩ => ?_
  obtain ⟨ab, an, at', ah, ao⟩ := advMem_reads fV se.mem
  rw [← mf] at ab an at' ah ao
  have hs64 : ∀ d, 32 ≤ d → d + 8 ≤ 512 → rd64 se.mem (scr s₀) d = rd64 s.mem (scr s₀) d := fun d h1 h2 =>
    (hp.rounds_frame (.inr Fe) h1 h2).trans (hp.rounds_frame (.inl Fc) h1 h2)
  have hs32 : ∀ d, 256 ≤ d → d + 4 ≤ 512 →
      se.mem.readW (addr (scr s₀) d) 32 = s.mem.readW (addr (scr s₀) d) 32 := fun d h1 h2 => by
    rw [hp.high_frame (.inr Fe) h1 h2, hp.high_frame (.inl (Fc.sub fun r hr => ⟨_, List.mem_singleton_self _, by
      simp only [List.mem_singleton] at hr; subst hr; exact Region.sub_prefix (by decide)⟩)) h1 h2]
  have hnb : nb s₀ < 2 ^ 32 := (arg s₀ 2).isLt
  have hn : se.mem.readW (addr (scr s₀) nOff) 32 - 1 = BitVec.ofNat 32 (nb s₀ - (i + 1)) := by
    rw [hs32 _ (by decide) (by decide), hc.n, show (1 : BitVec 32) = BitVec.ofNat 32 1 from rfl,
      Offset.ofNat_sub_ofNat (by omega_arith), Nat.sub_sub]
  have Ff : Frame [stR s₀, scrR s₀] s₀.mem sf.mem := by
    refine ((hc.frame.trans (Fc.sub sub32)).trans (Fe.mono (by simp))).trans ?_
    rw [mf]; exact (advMem_frame hp _).mono (by simp)
  refine ⟨⟨⟨?_, ?_, ?_, ?_, Ff, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩, by rw [zf, hn]⟩
  · rw [gf _ (by decide), esie]
  · rw [gf _ (by decide), ge, espc]
  · rw [rdf, rde, rdc]
  · rw [wrf, wre]
  · rw [Proof.Blake2.compressBlocks_succ, ← hc.state, F_eq, hvR]
    apply Vector.ext; intro j hj
    rw [stateAt_rd64 fS _ hj, Vector.getElem_ofFn, mf,
      rd64_frame (advMem_frame hp _) (by simpa using hp.st_scr) fS (by omega_arith), hst j hj,
      hp.st_frame (by decide) Fc (by omega_arith), ← stateAt_rd64 fS _ hj]
    rfl
  · intro p hp'
    have := saved_bounds p hp'
    rw [ao _ (.inr ⟨by omega_arith, this.2⟩), hs32 _ (by omega_arith) this.2]
    exact hc.saved p hp'
  · rw [ab, hs32 _ (by decide) (by decide), hc.bl]
    simp only [blkAddr]
    rw [BitVec.add_assoc, show (128 : BitVec 32) = BitVec.ofNat 32 128 from rfl,
      BitVec.ofNat_add_ofNat]
    rfl
  · rw [an, hn]
  · rw [at', hs64 _ (by decide) (by decide), hc.tlo, show (128 : BitVec 64) = BitVec.ofNat 64 128 from rfl,
      BitVec.ofNat_add_ofNat]
    congr 1
    simp only [Spec.Blake2.blockBytes]; omega_arith
  · rw [ah, hs64 _ (by decide) (by decide), hs64 _ (by decide) (by decide), hc.thi, hc.tlo,
      carry_ofNat]
    congr 2
    simp only [Spec.Blake2.blockBytes]; omega_arith
  · rw [show fOff = 280 from rfl]
    simp only [rd64]
    rw [ao _ (.inr (by decide)), ao _ (.inr (by decide)), hs32 _ (by decide) (by decide),
      hs32 _ (by decide) (by decide)]
    exact hc.f
  · refine (hiv.mono fun d h1 h2 => hs64 d (by omega_arith) (by omega_arith)).mono fun d h1 h2 => ?_
    simp only [rd64]
    rw [ao _ (.inl (by omega_arith)), ao _ (.inl (by omega_arith))]

end VG.Proof.Blake2.X86.CompressB

end

/-!
# BLAKE2b compression function on x86 (32-bit): the whole function

The prologue and epilogue, `correct` (the loop over the blocks), constant time,
and `compress_verified` against `compressX86 b`
(`Proof/Blake2/X86/Contract.lean`).
-/

@[expose] public section

namespace VG.Proof.Blake2.X86.CompressB

open VG VG.X86 VG.Impl.Blake2.X86.CompressB
open VG.Spec.Blake2 (HashValue stateAt compressBlocks)
open VG.Proof.Sha512.X86 (Acc rd64 rd64_frame)
open VG.Proof.Sha256.X86.Stream (contains_addr)

/-! ## The prologue -/

theorem pro_eq : prologue = (.mov .eax (.mem ⟨.esp, 28⟩) :: (Spill.saveCode .eax saved ++
      ([.mov .esi (.reg .eax)] : List Instr))) ++
    (([.mov .eax (.mem ⟨.esp, 8⟩), .store ⟨.esi, 256⟩ .eax,
      .mov .eax (.mem ⟨.esp, 16⟩), .store ⟨.esi, 264⟩ .eax,
      .mov .eax (.mem ⟨.esp, 20⟩), .store ⟨.esi, 268⟩ .eax,
      .mov .eax (.imm 0), .store ⟨.esi, 272⟩ .eax, .store ⟨.esi, 276⟩ .eax] : List Instr) ++
    (([.mov .eax (.mem ⟨.esp, 24⟩), .mov .ecx (.imm 0), .alu .cmp .ecx (.reg .eax),
      .alu .sbb .ecx (.reg .ecx), .store ⟨.esi, 280⟩ .ecx, .store ⟨.esi, 284⟩ .ecx] : List Instr) ++
    ([.mov .eax (.mem ⟨.esp, 12⟩), .store ⟨.esi, 260⟩ .eax, .alu .test .eax (.reg .eax)] :
      List Instr))) := rfl

/-- The final block flag as the prologue computes it: `0 - 0 - (0 < x)`. -/
def flag32 (x : BitVec 32) : BitVec 32 :=
  0 - 0 - (BitVec.ofBool (decide ((0 : BitVec 32).toNat < x.toNat))).setWidth 32

theorem flag32_eq (x : BitVec 32) : flag32 x ++ flag32 x = flagW (x != 0) := by
  by_cases h : x = 0
  · subst h; decide
  · have : 0 < x.toNat := by
      rcases Nat.eq_zero_or_pos x.toNat with h' | h'
      · exact absurd (BitVec.eq_of_toNat_eq h') h
      · exact h'
    have h' : decide ((0 : BitVec 32).toNat < x.toNat) = true := decide_eq_true this
    simp only [flag32, h', flagW, bne_iff_ne, ne_eq, h, not_false_eq_true, ite_true]
    decide

/-- The memory after saving the callee-saved registers. -/
abbrev proMem₁ (s₀ : State) : Mem := Spill.saveMem s₀.mem (addr (scr s₀)) s₀.gpr saved

/-- And the block's address and the counter. -/
def proMem₂ (s₀ : State) : Mem :=
  (((((proMem₁ s₀).writeW (addr (scr s₀) 256) (bp s₀)).writeW (addr (scr s₀) 264)
    (arg s₀ 3)).writeW (addr (scr s₀) 268) (arg s₀ 4)).writeW (addr (scr s₀) 272)
    (0 : BitVec 32)).writeW (addr (scr s₀) 276) (0 : BitVec 32)

/-- And the flag. -/
def proMem₃ (s₀ : State) : Mem :=
  ((proMem₂ s₀).writeW (addr (scr s₀) 280) (flag32 (arg s₀ 5))).writeW (addr (scr s₀) 284)
    (flag32 (arg s₀ 5))

/-- The memory after the prologue. -/
def proMem (s₀ : State) : Mem := (proMem₃ s₀).writeW (addr (scr s₀) 260) (arg s₀ 2)

theorem save_ok {s₀ : State} (hp : Pre s₀) :
    WP isa (.block prologue) s₀ fun s₁ =>
      s₁.gpr .esi = scr s₀ ∧ s₁.gpr .esp = esp₀ s₀ ∧ s₁.rd = s₀.rd ∧ s₁.wr = s₀.wr ∧
      s₁.mem = proMem s₀ ∧ s₁.zf = some (arg s₀ 2 &&& arg s₀ 2 == 0) := by
  have hsa : ∀ (m : Mem) (v : BitVec 32) {d e : Nat}, d + 4 ≤ 512 → 4 ≤ e → e + 4 ≤ 32 →
      (m.writeW (addr (scr s₀) d) v).readW (addr (esp₀ s₀) e) 32 = m.readW (addr (esp₀ s₀) e) 32 :=
    fun m v d e hd he he' => Mem.readW_writeW_sep (hp.arg_scr.sep (hp.arg_contains he he')
      (contains_addr hd (by omega_using []) hp.scr_fits)) (by decide)
  have i8 := hp.in_arg (s := s₀) rfl (d := 8) (by omega_using []) (by omega_using [])
  have i12 := hp.in_arg (s := s₀) rfl (d := 12) (by omega_using []) (by omega_using [])
  have i16 := hp.in_arg (s := s₀) rfl (d := 16) (by omega_using []) (by omega_using [])
  have i20 := hp.in_arg (s := s₀) rfl (d := 20) (by omega_using []) (by omega_using [])
  have i24 := hp.in_arg (s := s₀) rfl (d := 24) (by omega_using []) (by omega_using [])
  have i28 := hp.in_arg (s := s₀) rfl (d := 28) (by omega_using []) (by omega_using [])
  have a8 : s₀.mem.readW (addr (esp₀ s₀) 8) 32 = bp s₀ := rfl
  have a12 : s₀.mem.readW (addr (esp₀ s₀) 12) 32 = arg s₀ 2 := rfl
  have a16 : s₀.mem.readW (addr (esp₀ s₀) 16) 32 = arg s₀ 3 := rfl
  have a20 : s₀.mem.readW (addr (esp₀ s₀) 20) 32 = arg s₀ 4 := rfl
  have a24 : s₀.mem.readW (addr (esp₀ s₀) 24) 32 = arg s₀ 5 := rfl
  have a28 : s₀.mem.readW (addr (esp₀ s₀) 28) 32 = scr s₀ := rfl
  have hout : ∀ d, d + 4 ≤ 512 → InRegions s₀.wr (addr (scr s₀) d) 4 := hp.acc (s := s₀) rfl
  -- The arguments, read after writes to `scratch`.
  have r₁ : ∀ e, 4 ≤ e → e + 4 ≤ 32 →
      (proMem₁ s₀).readW (addr (esp₀ s₀) e) 32 = s₀.mem.readW (addr (esp₀ s₀) e) 32 := by
    intro e h1 h2
    exact Spill.saveMem_readW_of_sep _ _ (by decide) _ _ fun p h => hp.arg_scr.sep (hp.arg_contains h1 h2)
      (contains_addr (by have := saved_bounds p h; omega_using [this]) (by omega_using []) hp.scr_fits)
  have r₂ : ∀ e, 4 ≤ e → e + 4 ≤ 32 →
      (proMem₂ s₀).readW (addr (esp₀ s₀) e) 32 = s₀.mem.readW (addr (esp₀ s₀) e) 32 := by
    intro e h1 h2; simp (disch := omega_arith) only [proMem₂, hsa, r₁]
  have r₃ : ∀ e, 4 ≤ e → e + 4 ≤ 32 →
      (proMem₃ s₀).readW (addr (esp₀ s₀) e) 32 = s₀.mem.readW (addr (esp₀ s₀) e) 32 := by
    intro e h1 h2; simp (disch := omega_arith) only [proMem₃, hsa, r₂]
  rw [pro_eq, WP.block_append_iff]
  refine WP.mono (Q := fun (s : State) => s.gpr .esi = scr s₀ ∧ s.gpr .esp = esp₀ s₀ ∧ s.rd = s₀.rd ∧
    s.wr = s₀.wr ∧ s.mem = proMem₁ s₀) ?_ fun s₁ ⟨e₁, p₁, d₁, w₁, m₁⟩ => ?_
  · refine Wp.wp_ldm rfl i28 fun s₁ u₁ => ?_
    refine Spill.save_ok saved (fun p h => by
        rw [u₁.gpr, u₁.wr]; exact hout _ (by have := saved_bounds p h; omega_using [this]))
      fun s₂ u₂ => Wp.wp_mov fun s₃ u₃ => WP.block_nil ⟨by rw [u₃.gpr, u₂.gpr, u₁.gpr]; rfl,
        by rw [u₃.other _ (by decide), u₂.gpr, u₁.other _ (by decide)], by rw [u₃.rd, u₂.rd, u₁.rd],
        by rw [u₃.wr, u₂.wr, u₁.wr], ?_⟩
    rw [u₃.mem, u₂.mem, u₁.gpr, u₁.mem]
    exact Spill.saveMem_congr _ _ (fun _ _ => rfl) fun p h => u₁.other _ (by revert p h; decide)
  rw [WP.block_append_iff]
  refine WP.mono (Q := fun (s : State) => s.gpr .esi = scr s₀ ∧ s.gpr .esp = esp₀ s₀ ∧ s.rd = s₀.rd ∧
    s.wr = s₀.wr ∧ s.mem = proMem₂ s₀) ?_ fun s₂ ⟨e₂, p₂, d₂, w₂, m₂⟩ => ?_
  · apply WP.of_runBlock
    simp (config := {decide := true}) (disch := decide) only [runBlock_cons, runBlock_nil,
      runStep_some, exec, readSrc, ea_mk, RegUpd.gpr_setReg, RegUpd.mem_setReg, RegUpd.rd_setReg,
      RegUpd.wr_setReg, State.load32, State.store32, e₁, p₁, d₁, w₁, m₁, i8, i16, i20, a8, a16, a20,
      hout, r₁, hsa, ite_true, ite_false, Option.map_some, Option.some.injEq, exists_eq_left', proMem₂]
  rw [WP.block_append_iff]
  refine WP.mono (Q := fun (s : State) => s.gpr .esi = scr s₀ ∧ s.gpr .esp = esp₀ s₀ ∧ s.rd = s₀.rd ∧
    s.wr = s₀.wr ∧ s.mem = proMem₃ s₀) ?_ fun s₃ ⟨e₃, p₃, d₃, w₃, m₃⟩ => ?_
  · apply WP.of_runBlock
    simp (config := {decide := true}) (disch := decide) only [runBlock_cons, runBlock_nil,
      runStep_some, exec, execAlu, readSrc, ea_mk, RegUpd.gpr_setReg, RegUpd.mem_setReg,
      RegUpd.rd_setReg, RegUpd.wr_setReg, RegUpd.cf_arithFlags, RegUpd.gpr_arithFlags,
      RegUpd.mem_arithFlags, RegUpd.rd_arithFlags, RegUpd.wr_arithFlags, State.load32,
      State.store32, e₂, p₂, d₂, w₂, m₂, i24, a24, hout, r₂, ite_true, ite_false, Option.map_some,
      Option.bind_some, Option.some.injEq, exists_eq_left', proMem₃, flag32]
  · apply WP.of_runBlock
    simp (config := {decide := true}) (disch := decide) only [runBlock_cons, runBlock_nil,
      runStep_some, exec, execAlu, readSrc, ea_mk, RegUpd.gpr_setReg, RegUpd.mem_setReg,
      RegUpd.rd_setReg, RegUpd.wr_setReg, RegUpd.zf_arithFlags, RegUpd.gpr_arithFlags,
      RegUpd.mem_arithFlags, RegUpd.rd_arithFlags, RegUpd.wr_arithFlags, State.load32,
      State.store32, e₃, p₃, d₃, w₃, m₃, i12, a12, hout, r₃, ite_true, ite_false, Option.map_some,
      Option.bind_some, Option.some.injEq, exists_eq_left', proMem]

theorem proMem_frame {s₀ : State} (hp : Pre s₀) : Frame [scrR s₀] s₀.mem (proMem s₀) := by
  have c : ∀ d : Nat, d + 4 ≤ 512 → (scrR s₀).Contains (addr (scr s₀) d) (32 / 8) :=
    fun d hd => contains_addr hd (by omega_using []) hp.scr_fits
  have m := List.mem_singleton_self (scrR s₀)
  simp only [proMem, proMem₃, proMem₂]
  exact (((((((((Spill.saveMem_frame m _ _ _ _ fun p h => c _ (by have := saved_bounds p h; omega_using [this])).writeW
    m _ (c 256 (by omega_using []))).writeW m _
    (c 264 (by omega_using []))).writeW m _ (c 268 (by omega_using []))).writeW m _ (c 272 (by omega_using []))).writeW m _
    (c 276 (by omega_using []))).writeW m _ (c 280 (by omega_using []))).writeW m _ (c 284 (by omega_using []))).writeW m _
    (c 260 (by omega_using [])))

theorem common_zero {s₀ : State} (hp : Pre s₀) {s₁ : State} (hesi : s₁.gpr .esi = scr s₀)
    (hesp : s₁.gpr .esp = esp₀ s₀) (hrd : s₁.rd = s₀.rd) (hwr : s₁.wr = s₀.wr)
    (hm : s₁.mem = proMem s₀) : Common s₀ 0 s₁ := by
  have r32 := rw32_ne hp.scr_fits
  have hF : Frame [scrR s₀] s₀.mem s₁.mem := hm ▸ proMem_frame hp
  have rd : ∀ d, s₁.mem.readW (addr (scr s₀) d) 32 = (proMem s₀).readW (addr (scr s₀) d) 32 := by
    intro d; rw [hm]
  refine ⟨hesi, hesp, hrd, hwr, hF.mono (by simp), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Proof.Blake2.compressBlocks_zero]
    apply Vector.ext; intro j hj
    rw [stateAt_rd64 hp.st_fits _ hj, stateAt_rd64 hp.st_fits _ hj]
    exact rd64_frame hF (by simpa using hp.st_scr) hp.st_fits (by omega_using [hj])
  · have w : ∀ {m : Mem} (e : Nat), Saved s₀ m → e + 4 ≤ 512 → (∀ p ∈ saved, p.2 + 4 ≤ e ∨ e + 4 ≤ p.2) →
        ∀ v : BitVec 32, Saved s₀ (m.writeW (addr (scr s₀) e) v) :=
      fun e h he hsep v => h.writeW_addr (w := 32) hp.scr_fits (fun p hp' => by have := saved_bounds p hp'; omega_using [this]) he hsep v
    rw [hm]
    exact w _ (w _ (w _ (w _ (w _ (w _ (w _ (w _ (Spill.saveMem_saved_addr s₀.mem _ saved_fits (by have := hp.scr_fits; omega_using [this])) (by decide) (by decide) _) (by decide) (by decide) _) (by decide) (by decide) _) (by decide) (by decide) _) (by decide) (by decide) _) (by decide) (by decide) _) (by decide) (by decide) _) (by decide) (by decide) _
  · simp (disch := decide) only [rd, proMem, proMem₃, proMem₂, proMem₁, r32, Mem.readW_writeW_self32, blOff, blkAddr,
      Nat.mul_zero]
    exact (BitVec.add_zero _).symm
  · simp (disch := decide) only [rd, proMem, proMem₃, proMem₂, proMem₁, Mem.readW_writeW_self32, nOff, Nat.sub_zero,
      BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · simp (disch := decide) only [rd64, rd, proMem, proMem₃, proMem₂, proMem₁, r32, Mem.readW_writeW_self32, tOff,
      Nat.zero_mul, Nat.add_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · simp (disch := decide) only [rd64, rd, proMem, proMem₃, proMem₂, proMem₁, r32, Mem.readW_writeW_self32, tOff,
      Nat.zero_mul, Nat.add_zero, Nat.reduceAdd]
    rw [Nat.div_eq_of_lt (BitVec.isLt _)]
    rfl
  · simp (disch := decide) only [rd64, rd, proMem, proMem₃, proMem₂, proMem₁, r32, Mem.readW_writeW_self32, fOff,
      Nat.reduceAdd]
    exact flag32_eq _

/-! ## The epilogue -/

theorem epilogue_eq :
    epilogue = Spill.restoreCode .esi ([(.edi, 296)] ++ [(.esi, 292)]) ++ [] := rfl

theorem restore_ok {s₀ : State} (hp : Pre s₀) {s : State} (hc : Common s₀ (nb s₀) s) :
    WP isa (.block epilogue) s fun s' =>
      (s'.gpr .ebp = s₀.gpr .ebp → s'.gpr .ebx = s₀.gpr .ebx → ∀ r ∈ calleeSaved, s'.gpr r = s₀.gpr r) ∧
        s'.mem = s.mem := by
  rw [epilogue_eq]
  refine Spill.restoreBase_ok _ (by decide)
    (fun p h => by rw [hc.esi]; exact hp.in_scr hc.wr (saved_bounds p (by revert p h; decide)).2)
    (by rw [hc.esi]; exact hc.saved.sub (by decide)) fun s' r' =>
      WP.block_nil ⟨?_, r'.mem⟩
  intro hbp hbx r hr
  simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · exact hbx
  · exact r'.regs _ (by decide)
  · exact r'.regs _ (by decide)
  · exact hbp
  · rw [r'.other _ (by decide), hc.esp]

/-! ## The whole function -/

theorem correct {s₀ : State} (hp : Pre s₀) :
    WP isa compress s₀ fun s' => abiPreserved s₀ s' ∧ (compressX86 Spec.Blake2.b).post s₀ s' := by
  refine WP.of_fp (show noFp compress = true by lit_decide) ?_
  refine WP.mono (WP.gpr (r := .ebx) (Q := fun (s' : State) => s'.gpr .ebx = s₀.gpr .ebx →
    s'.gpr .ebp = s₀.gpr .ebp → abiPreserved s₀ s' ∧ (compressX86 Spec.Blake2.b).post s₀ s') ?_ (by lit_decide))
    fun _ ⟨f, e⟩ => f e
  refine WP.seq (WP.mono (save_ok hp) fun s₁ ⟨hesi, hesp, hrd, hwr, hm, hz⟩ => ?_)
  refine WP.seq (WP.mono (Q := Common s₀ (nb s₀)) ?_ fun s₂ hc =>
    WP.mono (restore_ok hp hc) fun s' ⟨hr, hm'⟩ hbx hbp => ⟨⟨hr hbp hbx, ?_⟩, ?_⟩)
  rotate_left
  · rw [hm']
    refine hc.frame.readW (Region.contains_self _ _) ?_ (by decide)
    simpa using ⟨hp.ret_st, hp.ret_scr⟩
  · show stateAt 64 s'.mem _ = _
    rw [hm']; exact hc.state
  have hc₀ := common_zero hp hesi hesp hrd hwr hm
  refine WP.ite (arg s₀ 2 &&& arg s₀ 2 == 0) (by simp [eval, hz]) (fun h => ?_) (fun h => ?_)
  · have h0 : nb s₀ = 0 := by simp only [BitVec.and_self, beq_iff_eq] at h; simp [nb, h]
    exact WP.block_nil (M := isa) (h0 ▸ hc₀)
  · refine WP.seq ((storeIV_ok hp.scr_fits hesi (hp.acc hwr)).mono fun s₂ ⟨g₂, rd₂, wr₂, F₂, hiv⟩ => ?_)
    have hc₂ := hc₀.low hp (g₂ _ (by decide)) (g₂ _ (by decide)) rd₂ wr₂ F₂
    have hpos : 0 < nb s₀ := by
      simp only [BitVec.and_self, beq_eq_false_iff_ne, ne_eq] at h
      exact Nat.pos_of_ne_zero fun h' => h (BitVec.eq_of_toNat_eq (by simpa using h'))
    let Inv : Nat → State → Prop := fun m s => ∃ i, m = nb s₀ - i ∧ i < nb s₀ ∧ Common s₀ i s ∧ IVs (scr s₀) s.mem
    have hstep : ∀ m s, Inv m s → WP isa body s (fun s' =>
        (eval .ne s' = some false ∧ Common s₀ (nb s₀) s') ∨
        (eval .ne s' = some true ∧ ∃ m' < m, Inv m' s')) := by
      rintro m s ⟨i, rfl, hi, hc, hiv⟩
      refine WP.mono (body_ok hp hi hc hiv) fun s' ⟨⟨hc', hiv'⟩, hz'⟩ => ?_
      have hnb : nb s₀ < 2 ^ 32 := (arg s₀ 2).isLt
      by_cases hlast : i + 1 = nb s₀
      · left
        refine ⟨?_, hlast ▸ hc'⟩
        rw [Proof.Sha256.X86.Stream.eval_ne, hz', ← hlast, Nat.sub_self]; rfl
      · right
        have hne : nb s₀ - (i + 1) ≠ 0 := by omega_using [hi, hlast]
        have h0 : (BitVec.ofNat 32 (nb s₀ - (i + 1)) == 0) = false := by
          rw [beq_eq_false_iff_ne]
          intro h'
          have h'' := congrArg BitVec.toNat h'
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [hnb])] at h''
          exact hne h''
        refine ⟨?_, nb s₀ - (i + 1), by omega_using [hi], i + 1, rfl, by omega_using [hi, hlast], hc', hiv'⟩
        rw [Proof.Sha256.X86.Stream.eval_ne, hz', h0]; rfl
    exact WP.loop (M := isa) Inv hstep (nb s₀) s₂ ⟨0, rfl, hpos, hc₂, hiv⟩

/-! ## Constant time -/

/-- The taint analysis starts with the stack arguments public, and the words
holding `state` and `scratch` known to be the base addresses of the writable
regions. -/
def τ₀ : VG.X86.Taint.T :=
  { regs := .ofList [.esp], flags := false, lens := [64, 512], argLen := 32,
    argBases := [(4, 0), (28, 1)] }

theorem wf₀ {s : State} (hp : Pre s) : VG.X86.Taint.Wf τ₀ s := by
  have hst := hp.st_fits; have hsc := hp.scr_fits; have hs := hp.esp_fits
  refine VG.X86.Taint.Wf.entry rfl rfl ⟨fun _ => ⟨by simp [hp.wr, τ₀], by simpa [hp.wr] using hp.st_scr, ?_⟩,
    fun _ h => (List.not_mem_nil h).elim, fun _ h => (List.not_mem_nil h).elim,
    fun _ => ⟨hs, ?_⟩, ?_⟩
  · simp only [hp.wr, List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl) <;> simp only [BitVec.toNat_setWidth] <;> omega_arith
  · simp only [hp.wr, List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl)
    · exact VG.X86.Taint.frame_disjoint (n := 28) (by omega) hp.ret_st hp.arg_st
    · exact VG.X86.Taint.frame_disjoint (n := 28) (by omega) hp.ret_scr hp.arg_scr
  · intro p hp'
    simp only [τ₀, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl <;> refine ⟨by decide, ?_⟩ <;>
      simp [VG.X86.Taint.region, hp.wr, addr, arg, argAddr]

theorem agree₀ {s₁ s₂ : State} (h₁ : (compressX86 Spec.Blake2.b).pre s₁)
    (h₂ : (compressX86 Spec.Blake2.b).pre s₂) (hpub : (compressX86 Spec.Blake2.b).pub s₁ s₂) : VG.X86.Taint.Agree τ₀ s₁ s₂ := by
  obtain ⟨hesp, ha⟩ := hpub
  have hp₁ := pre_of _ h₁; have hp₂ := pre_of _ h₂
  refine ⟨⟨fun r hr => ?_, fun h => nomatch h⟩, fun _ => ?_, wf₀ hp₁, wf₀ hp₂,
    VG.X86.Taint.slotsOk_empty, VG.X86.Taint.slotsAgree_empty, fun _ => hesp,
    fun k h4 hk => ?_⟩
  · simp only [τ₀, RegSet.mem_ofList, List.mem_cons, List.not_mem_nil, or_false] at hr
    subst hr; exact hesp
  · rw [hp₁.wr, hp₂.wr]; simp only [stR, scrR, st, scr, ha 0 (by decide), ha 6 (by decide)]
  · simp only [τ₀] at hk
    rw [show VG.X86.Taint.depth τ₀.stk = 0 from rfl, Nat.zero_add]
    rw [VG.X86.Taint.argByte_eq (by have := hp₁.esp_fits; omega) h4 hk,
      VG.X86.Taint.argByte_eq (by have := hp₂.esp_fits; omega) h4 hk,
      Mem.readW_byte s₁.mem _ (Nat.mod_lt _ (by omega_using [])), Mem.readW_byte s₂.mem _ (Nat.mod_lt _ (by omega_using []))]
    exact congrArg _ (ha _ (by omega_using [hk]))

/-! ## Results -/

/-- Memory holding the arguments `0x1000, 0x2000, 0, 0, 0, 0, 0x3000` at `0x4004`. -/
def satMem : Mem := fun a =>
  bif Nat.beq a.toNat 0x4005 then 0x10 else bif Nat.beq a.toNat 0x4009 then 0x20 else bif Nat.beq a.toNat 0x401D then 0x30 else 0

/-- A state satisfying the precondition (with no blocks). -/
def satState : State where
  gpr r := match r with
    | .esp => 0x4000 | _ => 0
  cf := none
  zf := none
  sf := none
  of := none
  mem := satMem
  rd := [⟨0x2000, 0⟩, ⟨0x4004, 28⟩]
  wr := [⟨0x1000, 64⟩, ⟨0x3000, 512⟩]

theorem sat_pre : (compressX86 Spec.Blake2.b).pre satState := by
  have a0 : arg satState 0 = 0x1000 := by decide
  have a1 : arg satState 1 = 0x2000 := by decide
  have a2 : arg satState 2 = 0 := by decide
  have a6 : arg satState 6 = 0x3000 := by decide
  have e : argAddr satState 0 = 0x4004 := by decide
  simp only [compressX86, Spec.Blake2.blockBytes, a0, a1, a2, a6, e]
  refine ⟨by decide, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide, by decide, by decide⟩ <;>
  exact Region.disjoint_of_sep (by decide)

theorem compress_verified : Verified X86.target compress (compressX86 Spec.Blake2.b) :=
  ⟨fun s hs => correct (pre_of s hs),
    VG.Taint.constantTime (A := sseTaint) τ₀ (fun _ _ h₁ h₂ hpub => agree₀ h₁ h₂ hpub) (by taint_decide),
    ⟨satState, sat_pre⟩⟩

end VG.Proof.Blake2.X86.CompressB
