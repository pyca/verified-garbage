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
import VerifiedGarbage.Proof.Framework.X86.RegUpd
meta import VerifiedGarbage.Proof.Blake2.X86.CompressB.Lit
meta import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.Framework.X86.RegUpd
meta import VerifiedGarbage.Spec.Blake2.Contract

/-!
# BLAKE2b compression function on x86 (32-bit): one block and the loop

`body_ok`: one block, from the invariant `Common` after `i` blocks to `Common`
after `i + 1`; `correct`: the whole function.
-/

@[expose] public section

namespace VG.Proof.Blake2.X86.CompressB

open VG VG.X86 VG.Impl.Blake2.X86.CompressB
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

/-! ## Copies of 32-bit words as 64-bit words -/

theorem rd64_of_copy {m m' : Mem} {D S : BitVec 32} {d so n : Nat}
    (h : ∀ j < n, m'.readW (addr D (d + 4 * j)) 32 = m.readW (addr S (so + 4 * j)) 32) {k : Nat}
    (hk : 2 * k + 1 < n) {d' so' : Nat} (hd : d' = d + 8 * k) (hs : so' = so + 8 * k) :
    rd64 m' D d' = rd64 m S so' := by
  obtain e₀ := h (2 * k) (by omega_arith)
  obtain e₁ := h (2 * k + 1) (by omega_arith)
  rw [show d + 4 * (2 * k) = d' by omega_arith, show so + 4 * (2 * k) = so' by omega_arith] at e₀
  rw [show d + 4 * (2 * k + 1) = d' + 4 by omega_arith, show so + 4 * (2 * k + 1) = so' + 4 by omega_arith] at e₁
  simp only [rd64]; rw [e₀, e₁]

theorem blk_rd64 {s₀ : State} (hp : Pre s₀) {i : Nat} (hi : i < nb s₀) (j : Fin 16) :
    blk s₀ i j = rd64 s₀.mem (blkAddr s₀ i) (8 * j) := by
  have := hp.blk_fit hi
  have hj := j.2
  rw [rd64_eq (by omega_arith), hp.blk_addr hi]
  exact Proof.Blake2.blockAt_word _ _ _ hj

/-! ## Copying the block and initializing the work vector -/

theorem stage1_ok {s₀ : State} (hp : Pre s₀) {i : Nat} (hi : i < nb s₀) {s : State}
    (hc : Common s₀ i s) :
    WP isa (.block (copy ++ init)) s fun s' =>
      RI (scr s₀) (blk s₀ i)
        (V0 (stateAt 64 s.mem ((st s₀).setWidth 64)) (t₀ s₀ + i * Spec.Blake2.blockBytes 64)
          (fl s₀)) s' s' ∧
      Frame [⟨(scr s₀).setWidth 64, 256⟩] s.mem s'.mem ∧ s'.rd = s₀.rd ∧ s'.wr = s₀.wr ∧
      s'.gpr .esi = scr s₀ ∧ s'.gpr .esp = esp₀ s₀ := by
  have fV := hp.scr_fits
  have fS := hp.st_fits
  obtain fB := hp.blk_fit hi
  obtain hm₁ : (⟨(scr s₀).setWidth 64, 128⟩ : Region) ∈ [(⟨(scr s₀).setWidth 64, 128⟩ : Region)] :=
    List.mem_singleton_self _
  rw [WP.block_append_iff]
  -- The block.
  unfold copy
  refine wp_movm (ea_of hc.esi _) (hp.in_scr hc.wr (by decide)) fun s₁ u₁ => ?_
  rw [hc.bl] at u₁
  refine WP.mono (copyWords_ok (src := .edi) (R := ⟨(scr s₀).setWidth 64, 128⟩) (by decide) u₁.gpr
    (by rw [u₁.other _ (by decide), hc.esi]) (by omega_arith)
    (fun j hj => by rw [u₁.rd, u₁.wr, hc.rd, hc.wr]; exact hp.blk_rd hi (by omega_arith))
    (fun j hj => by rw [u₁.wr, hc.wr]; exact hp.acc rfl _ (by omega_arith))
    (fun j hj => contains_addr (by omega_arith) (by omega_arith) (by omega_arith))
    (fun j hj => (hp.blk_scr.sub_left (Region.Sub.trans' (addr_sub (by omega_arith) fB)
      (hp.blk_sub hi))).sub_right (Region.sub_prefix (by omega_arith))))
    fun s₂ ⟨g₂, rd₂, wr₂, f₂, c₂⟩ => ?_
  obtain hmsg₂ : Msg (scr s₀) (blk s₀ i) s₂.mem := fun j => by
    have hj := j.2
    rw [blk_rd64 hp hi j, rd64_of_copy c₂ (k := j) (by omega_arith) (by simp only [msgOff]; omega_arith) rfl,
      u₁.mem, Nat.zero_add]
    exact rd64_frame hc.frame (hp.blk_disj hi) fB (by omega_arith)
  obtain F₂ : Frame [⟨(scr s₀).setWidth 64, 256⟩] s.mem s₂.mem := by
    rw [← u₁.mem]
    exact f₂.sub fun r hr => ⟨_, List.mem_singleton_self _, by
      simp only [List.mem_singleton] at hr; subst hr; exact Region.sub_prefix (by omega_arith)⟩
  obtain hrd₂ : s₂.rd = s₀.rd := by rw [rd₂, u₁.rd, hc.rd]
  obtain hwr₂ : s₂.wr = s₀.wr := by rw [wr₂, u₁.wr, hc.wr]
  obtain hesi₂ : s₂.gpr .esi = scr s₀ := by rw [g₂ _ (by decide), u₁.other _ (by decide), hc.esi]
  obtain hesp₂ : s₂.gpr .esp = esp₀ s₀ := by rw [g₂ _ (by decide), u₁.other _ (by decide), hc.esp]
  obtain hF₂ : Frame [stR s₀, scrR s₀] s₀.mem s₂.mem :=
    hc.frame.trans (F₂.sub fun r hr => ⟨scrR s₀, by simp, by
      simp only [List.mem_singleton] at hr; subst hr; exact Region.sub_prefix (by omega_arith)⟩)
  -- The state.
  unfold init
  refine wp_movm (ea_of hesp₂ _) (hp.in_arg hrd₂ (by decide) (by decide)) fun s₃ u₃ => ?_
  obtain ecx₃ : s₃.gpr .ecx = st s₀ := by rw [u₃.gpr]; exact hp.arg_frame hF₂ (i := 0) (by decide)
  rw [List.append_eq, WP.block_append_iff]
  obtain hR₃ : ∀ j < 16, (⟨addr (scr s₀) 128, 128⟩ : Region).Contains (addr (scr s₀) (vOff 0 + 4 * j)) 4 :=
    fun j hj => addr_contains (by omega_arith) (by decide) (by simp only [vOff]; omega_arith)
      (by simp only [vOff]; omega_arith)
  refine WP.mono (copyWords_ok (src := .ecx) (S := st s₀) (D := scr s₀) (so := 0) (d := vOff 0)
    (n := 16) (R := ⟨addr (scr s₀) 128, 128⟩) (by decide) ecx₃ (by rw [u₃.other _ (by decide), hesi₂])
    (by simp only [vOff]; omega_arith)
    (fun j hj => by rw [u₃.rd, u₃.wr]; exact hp.in_st hwr₂ (by omega_arith))
    (fun j hj => by rw [u₃.wr, hwr₂]; exact hp.acc rfl _ (by simp only [vOff]; omega_arith)) hR₃
    (fun j hj => (hp.st_scr.sub_left (addr_sub (by omega_arith) fS)).sub_right
      (Region.Sub.trans' (addr_sub (by omega_arith) fV) (Region.sub_prefix (Nat.le_refl _)))))
    fun s₄ ⟨g₄, rd₄, wr₄, f₄, c₄⟩ => ?_
  obtain hesi₄ : s₄.gpr .esi = scr s₀ := by rw [g₄ _ (by decide), u₃.other _ (by decide), hesi₂]
  obtain hwr₄ : s₄.wr = s₀.wr := by rw [wr₄, u₃.wr, hwr₂]
  obtain hA := hp.acc hwr₄
  -- The rest of the work vector.
  rw [← List.append_nil (ivWord 15 _)]
  refine ivWord_ok hesi₄ hA (by decide) _ fun s₅ g₅ rd₅ wr₅ m₅ => ?_
  refine ivWord_ok (by rw [g₅ _ (by decide), hesi₄]) (by rw [wr₅]; exact hA) (by decide) _
    fun s₆ g₆ rd₆ wr₆ m₆ => ?_
  refine ivWord_ok (by rw [g₆ _ (by decide), g₅ _ (by decide), hesi₄]) (by rw [wr₆, wr₅]; exact hA)
    (by decide) _ fun s₇ g₇ rd₇ wr₇ m₇ => ?_
  refine ivWord_ok (by rw [g₇ _ (by decide), g₆ _ (by decide), g₅ _ (by decide), hesi₄])
    (by rw [wr₇, wr₆, wr₅]; exact hA) (by decide) _ fun s₈ g₈ rd₈ wr₈ m₈ => ?_
  obtain e₈ : s₈.gpr .esi = scr s₀ := by
    rw [g₈ _ (by decide), g₇ _ (by decide), g₆ _ (by decide), g₅ _ (by decide), hesi₄]
  obtain w₈ : s₈.wr = s₄.wr := by rw [wr₈, wr₇, wr₆, wr₅]
  refine ivXor_ok e₈ (by rw [w₈]; exact hA) fV (by decide) (by decide) (by decide) _
    fun s₉ g₉ rd₉ wr₉ m₉ => ?_
  refine ivXor_ok (by rw [g₉ _ (by decide), e₈]) (by rw [wr₉, w₈]; exact hA) fV (by decide)
    (by decide) (by decide) _ fun s₁₀ g₁₀ rd₁₀ wr₁₀ m₁₀ => ?_
  refine ivXor_ok (by rw [g₁₀ _ (by decide), g₉ _ (by decide), e₈]) (by rw [wr₁₀, wr₉, w₈]; exact hA)
    fV (by decide) (by decide) (by decide) _ fun s₁₁ g₁₁ rd₁₁ wr₁₁ m₁₁ => ?_
  refine ivWord_ok (by rw [g₁₁ _ (by decide), g₁₀ _ (by decide), g₉ _ (by decide), e₈])
    (by rw [wr₁₁, wr₁₀, wr₉, w₈]; exact hA) (by decide) _
    fun s₁₂ g₁₂ rd₁₂ wr₁₂ m₁₂ => WP.block_nil ?_
  -- Frames.
  obtain hm : (⟨(scr s₀).setWidth 64, 256⟩ : Region) ∈ [(⟨(scr s₀).setWidth 64, 256⟩ : Region)] :=
    List.mem_singleton_self _
  obtain fw : ∀ {m m' : Mem} {o : Nat} (v : BitVec 64), o + 8 ≤ 256 →
      Frame [⟨(scr s₀).setWidth 64, 256⟩] m m' →
      Frame [⟨(scr s₀).setWidth 64, 256⟩] m (write64 m' (scr s₀) o v) :=
    fun v ho h => Proof.Sha512.X86.frame_write64 h hm (by omega_arith) ho v
  obtain F₄ : Frame [⟨(scr s₀).setWidth 64, 256⟩] s.mem s₄.mem := by
    refine F₂.trans ?_
    rw [← u₃.mem]
    exact f₄.sub fun r hr => ⟨_, hm, by
      simp only [List.mem_singleton] at hr; subst hr
      exact addr_sub (by omega_arith) (by omega_arith)⟩
  obtain F₁₂ : Frame [⟨(scr s₀).setWidth 64, 256⟩] s.mem s₁₂.mem := by
    rw [m₁₂, m₁₁, m₁₀, m₉, m₈, m₇, m₆, m₅]
    exact fw _ (by decide) (fw _ (by decide) (fw _ (by decide) (fw _ (by decide) (fw _ (by decide)
      (fw _ (by decide) (fw _ (by decide) (fw _ (by decide) F₄)))))))
  -- The parameters, read through the copies.
  obtain hi₄ : ∀ d, 256 ≤ d → d + 8 ≤ 512 → rd64 s₄.mem (scr s₀) d = rd64 s.mem (scr s₀) d :=
    fun d h1 h2 => hp.high_frame64 (.inl F₄) h1 h2
  obtain tl₄ := (hi₄ tOff (by decide) (by decide)).trans hc.tlo
  obtain th₄ := (hi₄ (tOff + 8) (by decide) (by decide)).trans hc.thi
  obtain fl₄ := (hi₄ fOff (by decide) (by decide)).trans hc.f
  obtain r₅ := rw64_ne fV; have r₆ := rw64_self fV
  -- The work vector.
  obtain hold : Holds (scr s₀)
      (V0 (stateAt 64 s.mem ((st s₀).setWidth 64)) (t₀ s₀ + i * Spec.Blake2.blockBytes 64)
        (fl s₀)) s₁₂.mem := by
    intro k hk
    rw [V0_get _ _ _ k hk]
    by_cases hk8 : k < 8
    · simp only [hk8, dite_true]
      obtain sp : ∀ j, 8 ≤ j → j < 16 → Sep8 (vOff j) (vOff k) := fun j h1 h2 => by
        simp only [Sep8, vOff]; omega_arith
      obtain vk : vOff k + 8 ≤ 512 := by simp only [vOff]; omega_arith
      rw [m₁₂, r₅ _ _ (by decide) vk (sp 15 (by decide) (by decide)), m₁₁,
        r₅ _ _ (by decide) vk (sp 14 (by decide) (by decide)), m₁₀,
        r₅ _ _ (by decide) vk (sp 13 (by decide) (by decide)), m₉,
        r₅ _ _ (by decide) vk (sp 12 (by decide) (by decide)), m₈,
        r₅ _ _ (by decide) vk (sp 11 (by decide) (by decide)), m₇,
        r₅ _ _ (by decide) vk (sp 10 (by decide) (by decide)), m₆,
        r₅ _ _ (by decide) vk (sp 9 (by decide) (by decide)), m₅,
        r₅ _ _ (by decide) vk (sp 8 (by decide) (by decide)),
        rd64_of_copy c₄ (k := k) (by omega_arith) (by unfold vOff; omega_arith) rfl, u₃.mem, Nat.zero_add,
        stateAt_rd64 fS _ hk8]
      exact rd64_frame F₂ (by simpa using hp.st_scr.sub_right (Region.sub_prefix (by omega_arith))) fS
        (by omega_arith)
    · -- The eight words at once, so that `simp` shares its work on the writes.
      obtain hk' : k ∈ ([8, 9, 10, 11, 12, 13, 14, 15] : List Nat) := by
        simp only [List.mem_cons, List.not_mem_nil, or_false]; omega_arith
      revert hk hk8
      revert hk'
      revert k
      simp (disch := decide) only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, not_false_eq_true, imp_self, and_self,
        m₁₂, m₁₁, m₁₀, m₉, m₈, m₇, m₆, m₅, r₅, r₆, tl₄, th₄, fl₄,
        dite_false, ite_true, ite_false, Nat.reduceSub, Nat.lt_irrefl, Nat.reduceLT,
        Nat.reduceEqDiff]
  obtain hmsg : Msg (scr s₀) (blk s₀ i) s₁₂.mem := fun j => by
    have hj := j.2
    obtain mj : msgOff j + 8 ≤ 512 := by simp only [msgOff]; omega_arith
    obtain sp : ∀ k, Sep8 (vOff k) (msgOff j) := fun k => (msg_vOff j).symm
    rw [m₁₂, r₅ _ _ (by decide) mj (sp _), m₁₁, r₅ _ _ (by decide) mj (sp _), m₁₀,
      r₅ _ _ (by decide) mj (sp _), m₉, r₅ _ _ (by decide) mj (sp _), m₈,
      r₅ _ _ (by decide) mj (sp _), m₇, r₅ _ _ (by decide) mj (sp _), m₆,
      r₅ _ _ (by decide) mj (sp _), m₅, r₅ _ _ (by decide) mj (sp _),
      rd64_frame f₄ (N := 128) (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        rw [addr_eq (by omega_arith)]; exact Offset.base_disjoint _ (by decide) (by decide))
        (by omega_arith) (by simp only [msgOff]; omega_arith), u₃.mem]
    exact hmsg₂ j
  refine ⟨⟨hold, hmsg, Keep.refl _, Frame.refl _ _⟩, F₁₂, ?_, ?_, ?_, ?_⟩
  · rw [rd₁₂, rd₁₁, rd₁₀, rd₉, rd₈, rd₇, rd₆, rd₅, rd₄, u₃.rd, hrd₂]
  · rw [wr₁₂, wr₁₁, wr₁₀, wr₉, w₈, hwr₄]
  · rw [g₁₂ _ (by decide), g₁₁ _ (by decide), g₁₀ _ (by decide), g₉ _ (by decide), e₈]
  · rw [g₁₂ _ (by decide), g₁₁ _ (by decide), g₁₀ _ (by decide), g₉ _ (by decide),
      g₈ _ (by decide), g₇ _ (by decide), g₆ _ (by decide), g₅ _ (by decide), g₄ _ (by decide),
      u₃.other _ (by decide), hesp₂]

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
    ∀ d, 280 ≤ d → d + 4 ≤ 512 → (advMem B m).readW (addr B d) 32 = m.readW (addr B d) 32 := by
  obtain r32 := rw32_ne hfit
  refine ⟨?_, ?_, ?_, ?_, fun d h1 h2 => ?_⟩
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
    rw [r32 _ _ (by decide) h2 (by simp only [nOff]; omega_arith), r32 _ _ (by decide) h2 (by simp only [tOff]; omega_arith),
      r32 _ _ (by decide) h2 (by simp only [tOff]; omega_arith), r32 _ _ (by decide) h2 (by simp only [tOff]; omega_arith),
      r32 _ _ (by decide) h2 (by simp only [tOff]; omega_arith), r32 _ _ (by decide) h2 (by simp only [blOff]; omega_arith)]

/-! ## One block -/

theorem body_ok {s₀ : State} (hp : Pre s₀) {i : Nat} (hi : i < nb s₀) {s : State}
    (hc : Common s₀ i s) :
    WP isa body s fun s' =>
      Common s₀ (i + 1) s' ∧ s'.zf = some (BitVec.ofNat 32 (nb s₀ - (i + 1)) == 0) := by
  have fV := hp.scr_fits
  have fS := hp.st_fits
  refine WP.seq (WP.mono (stage1_ok hp hi hc) fun sb ⟨hR, fb, rdb, wrb, esib, espb⟩ => ?_)
  refine WP.seq (WP.mono (rounds_ok fV esib (hp.acc wrb) hR 12) fun sc hR' => ?_)
  generalize hvR : (List.range 12).foldl (Spec.Blake2.round Spec.Blake2.b (blk s₀ i))
    (V0 (stateAt 64 s.mem ((st s₀).setWidth 64)) (t₀ s₀ + i * Spec.Blake2.blockBytes 64)
      (fl s₀)) = vR at hR'
  obtain esic : sc.gpr .esi = scr s₀ := hR'.keep.esi esib
  obtain espc : sc.gpr .esp = esp₀ s₀ := (hR'.keep.gpr _ (by decide)).trans espb
  obtain rdc : sc.rd = s₀.rd := hR'.keep.rd.trans rdb
  obtain wrc : sc.wr = s₀.wr := hR'.keep.wr.trans wrb
  obtain Fc : Frame [⟨(scr s₀).setWidth 64, 256⟩] s.mem sc.mem := fb.trans hR'.frame
  obtain sub256 : ∀ r ∈ [(⟨(scr s₀).setWidth 64, 256⟩ : Region)], ∃ r' ∈ [stR s₀, scrR s₀],
      Region.Sub r r' := fun r hr => ⟨scrR s₀, by simp, by
        simp only [List.mem_singleton] at hr; subst hr; exact Region.sub_prefix (by omega_arith)⟩
  obtain hFc : Frame [stR s₀, scrR s₀] s₀.mem sc.mem := hc.frame.trans (Fc.sub sub256)
  -- XOR the work vector into the state.
  rw [WP.block_append_iff]
  unfold finish
  refine wp_movm (ea_of espc _) (hp.in_arg rdc (by decide) (by decide)) fun sd ud => ?_
  obtain ecxd : sd.gpr .ecx = st s₀ := by rw [ud.gpr]; exact hp.arg_frame hFc (i := 0) (by decide)
  refine WP.mono (finishWords_ok hp ecxd (by rw [ud.other _ (by decide), esic]) (by rw [ud.rd, rdc])
    (by rw [ud.wr, wrc])) fun se hF => ?_
  obtain esie : se.gpr .esi = scr s₀ := by rw [hF.gpr _ (by decide), ud.other _ (by decide), esic]
  obtain wre : se.wr = s₀.wr := by rw [hF.wr, ud.wr, wrc]
  obtain Fe : Frame [stR s₀] sc.mem se.mem := by rw [← ud.mem]; exact hF.frame
  -- Advance.
  refine WP.mono (advance_ok fV esie (hp.acc wre)) fun sf ⟨mf, zf, gf, rdf, wrf⟩ => ?_
  obtain ⟨ab, an, at', ah, ao⟩ := advMem_reads fV se.mem
  rw [← mf] at ab an at' ah ao
  obtain hs32 : ∀ d, 256 ≤ d → d + 4 ≤ 512 →
      se.mem.readW (addr (scr s₀) d) 32 = s.mem.readW (addr (scr s₀) d) 32 := fun d h1 h2 => by
    rw [hp.high_frame (.inr Fe) h1 h2, hp.high_frame (.inl Fc) h1 h2]
  obtain hs64 : ∀ d, 256 ≤ d → d + 8 ≤ 512 → rd64 se.mem (scr s₀) d = rd64 s.mem (scr s₀) d :=
    fun d h1 h2 => by simp only [rd64]; rw [hs32 _ h1 (by omega_arith), hs32 _ (by omega_arith) h2]
  obtain hnb : nb s₀ < 2 ^ 32 := (arg s₀ 2).isLt
  obtain hn : se.mem.readW (addr (scr s₀) nOff) 32 - 1 = BitVec.ofNat 32 (nb s₀ - (i + 1)) := by
    rw [hs32 _ (by decide) (by decide), hc.n, show (1 : BitVec 32) = BitVec.ofNat 32 1 from rfl,
      Offset.ofNat_sub_ofNat (by omega_arith), Nat.sub_sub]
  obtain Ff : Frame [stR s₀, scrR s₀] s₀.mem sf.mem := by
    refine (hFc.trans (Fe.mono (by simp))).trans ?_
    rw [mf]; exact (advMem_frame hp _).mono (by simp)
  refine ⟨⟨?_, ?_, ?_, ?_, Ff, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, by rw [zf, hn]⟩
  · rw [gf _ (by decide), esie]
  · rw [gf _ (by decide), hF.gpr _ (by decide), ud.other _ (by decide), espc]
  · rw [rdf, hF.rd, ud.rd, rdc]
  · rw [wrf, wre]
  · rw [Proof.Blake2.compressBlocks_succ, ← hc.state, F_eq, hvR]
    apply Vector.ext; intro j hj
    obtain hst : ∀ r ∈ [scrR s₀], Region.Disjoint ⟨(st s₀).setWidth 64, 64⟩ r := by
      simpa using hp.st_scr
    obtain hst' : ∀ r ∈ [(⟨(scr s₀).setWidth 64, 256⟩ : Region)],
        Region.Disjoint ⟨(st s₀).setWidth 64, 64⟩ r := by
      simpa using hp.st_scr.sub_right (Region.sub_prefix (by omega_arith))
    rw [stateAt_rd64 fS _ hj, Vector.getElem_ofFn, mf,
      rd64_frame (advMem_frame hp _) hst fS (by omega_arith), FI.state hF hj, ud.mem,
      hR'.holds j (by omega_arith), hR'.holds (j + 8) (by omega_arith), rd64_frame Fc hst' fS (by omega_arith),
      ← stateAt_rd64 fS _ hj]
    rfl
  · intro p hp'
    have := saved_bounds p hp'
    rw [ao _ (by omega_arith) this.2, hs32 _ (by omega_arith) this.2]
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
    rw [ao _ (by decide) (by decide), ao _ (by decide) (by decide), hs32 _ (by decide) (by decide),
      hs32 _ (by decide) (by decide)]
    exact hc.f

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
    epilogue = Spill.restoreCode .esi ([(.ebx, 288), (.edi, 296)] ++ [(.esi, 292)]) ++ [] := rfl

theorem restore_ok {s₀ : State} (hp : Pre s₀) {s : State} (hc : Common s₀ (nb s₀) s) :
    WP isa (.block epilogue) s fun s' =>
      (s'.gpr .ebp = s₀.gpr .ebp → ∀ r ∈ calleeSaved, s'.gpr r = s₀.gpr r) ∧ s'.mem = s.mem := by
  rw [epilogue_eq]
  exact Spill.restoreBase_ok _ (by decide)
    (fun p h => by rw [hc.esi]; exact hp.in_scr hc.wr (saved_bounds p (by revert p h; decide)).2)
    (by rw [hc.esi]; exact hc.saved.sub (by decide)) fun s' r' =>
      WP.block_nil ⟨r'.abiFp (by decide) (by decide) hc.esp, r'.mem⟩

/-! ## The whole function -/

theorem correct {s₀ : State} (hp : Pre s₀) :
    WP isa compress s₀ fun s' => abiPreserved s₀ s' ∧ (compressX86 Spec.Blake2.b).post s₀ s' := by
  refine WP.of_fp (show noFp compress = true by lit_decide) ?_
  refine WP.seq (WP.mono (save_ok hp) fun s₁ ⟨hesi, hesp, hrd, hwr, hm, hz⟩ => ?_)
  refine WP.seq (WP.mono (Q := Common s₀ (nb s₀)) ?_ fun s₂ hc =>
    WP.mono (restore_ok hp hc) fun s' ⟨hr, hm'⟩ hbp => ⟨⟨hr hbp, ?_⟩, ?_⟩)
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
  · have hpos : 0 < nb s₀ := by
      simp only [BitVec.and_self, beq_eq_false_iff_ne, ne_eq] at h
      exact Nat.pos_of_ne_zero fun h' => h (BitVec.eq_of_toNat_eq (by simpa using h'))
    let Inv : Nat → State → Prop := fun m s => ∃ i, m = nb s₀ - i ∧ i < nb s₀ ∧ Common s₀ i s
    have hstep : ∀ m s, Inv m s → WP isa body s (fun s' =>
        (eval .ne s' = some false ∧ Common s₀ (nb s₀) s') ∨
        (eval .ne s' = some true ∧ ∃ m' < m, Inv m' s')) := by
      rintro m s ⟨i, rfl, hi, hc⟩
      refine WP.mono (body_ok hp hi hc) fun s' ⟨hc', hz'⟩ => ?_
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
        refine ⟨?_, nb s₀ - (i + 1), by omega_using [hi], i + 1, rfl, by omega_using [hi, hlast], hc'⟩
        rw [Proof.Sha256.X86.Stream.eval_ne, hz', h0]; rfl
    exact WP.loop (M := isa) Inv hstep (nb s₀) s₁ ⟨0, rfl, hpos, hc₀⟩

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
    VG.Taint.constantTime (A := taint) τ₀ (fun _ _ h₁ h₂ hpub => agree₀ h₁ h₂ hpub) (by taint_decide),
    ⟨satState, sat_pre⟩⟩

end VG.Proof.Blake2.X86.CompressB
