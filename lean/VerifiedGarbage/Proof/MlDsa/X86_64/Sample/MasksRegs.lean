module

public import VerifiedGarbage.Impl.MlDsa.X86_64.Sample.MasksRegs
public import VerifiedGarbage.Proof.MlDsa.X86_64.Sample.MasksWide
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Range
import VerifiedGarbage.Proof.Framework.X86_64.CallInline
import VerifiedGarbage.Proof.Framework.X86_64.Steps
import VerifiedGarbage.Proof.Framework.X86_64.Reduce
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.Sha3.Stream
import VerifiedGarbage.Proof.Sha3.Arith
meta import VerifiedGarbage.Impl.MlDsa.X86_64.Sample.MasksRegs
meta import VerifiedGarbage.Proof.MlDsa.X86_64.Sample.MasksWide
meta import VerifiedGarbage.Proof.Framework.X86_64.Reduce

/-!
# ML-DSA on x86-64: `vg_mldsa_masks_ahead4` and `5` with AVX-512, proven

A state is named by its mask, 0 for the message or 9 for the challenge's hash, and how many permutations it has had (`Nm`),
and is then `V`.
`Gh` says which states the registers hold, which are parked where, which block each output pointer is at and what
the blocks written hold. `J` is what holds of a state of the machine by it, and each step
of the code has a lemma from `J` of one `Gh` to `J` of the next. The side conditions, and that the last
one has all of the blocks, are decided.
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86_64.Sample.Regs

open VG VG.X86_64 VG.Impl.MlDsa.X86_64.Sample.Regs
open VG.Impl.Sha3.X86_64 (at_)
open VG.Impl.Sha3.X86_64.X4R (lreg rcInit)
open VG.Impl.Sha3.X86_64.Shake34 (xorBlockK saveK shufK)
open VG.Proof.MlKem.X86_64 (Keep WP.keep sub_b8 ifp ifn)
open VG.Proof.MlKem.X86_64.S4 (sx_ofNat)
open VG.Proof.Sha3 (byteOf iterF iterF_succ byteOf_eq getElem!_eq absorbN absorbN_succ absorb_eq)
open VG.Proof.Sha3.Seed66 (A0 sByte sByte_A0)
open VG.Proof.Sha3.X86_64 (Upd ea_at wp_mov wp_movm wp_movi64 wp_store wp_nil wp_addi wp_mov32i wp_test)
open VG.Proof.Sha3.X86_64.X4 (la_eq)
open VG.Proof.Sha3.X86_64.X4R (qz Same YUpd wp_range_map wp_evst wp_evld readW_evst lreg_ne qz_lane)
open VG.Proof.Sha3.X86_64.Shake66 (vz_ok)
open VG.Proof.Sha3.X86_64.Shake34 (SvK TU wp_shufK wp_e5st quad_wr lreg_tmp keep_upd tmps wp_scal xorK_regs XK_block saveK_regs)
open VG.Spec.Sha3 (keccakF xorBytes stateAt)
open VG.Proof.MlDsa.X86_64.Sample.Ahead (kapOf B B_length vol X)
open VG.Proof.MlDsa.X86_64.Sample.Lanes (aheadL aheadB Res)
open VG.Proof.MlDsa.X86_64.Sample.Wide (Mid1 rhoR msgR oR sR cR kR sc dis in_c sub_c)
open VG.Proof.MlDsa.X86_64.Sample.Wide.Split (msgs wp_blend wp_quads shuf_val)

/-! ## The states -/

/-- A state: a mask, 0 for the message or 9 for the challenge, and the permutations it has had. -/
abbrev Nm : Type := Nat × Nat

/-- The first 48 bytes of a state, a challenge's hash, and the padding after them. -/
def cut (A : Spec.Sha3.State) : Spec.Sha3.State :=
  Vector.ofFn fun i => if i.val < 6 then A[i] else if i.val = 6 then 0x1f else if i.val = 16 then 0x8000000000000000 else 0

def V (σ : State) (d : Nm) : Spec.Sha3.State :=
  if d.1 = 0 then absorbN 136 (msgs σ) d.2 else iterF d.2 (if d.1 = 9 then cut (absorbN 136 (msgs σ) 7) else A0 (B σ d.1))

/-- Whether it is a mask. -/
abbrev Nm.IsMask (d : Nm) : Prop := d.1 ≠ 0 ∧ d.1 ≠ 9

theorem V_mask {σ : State} {d : Nm} (h : d.IsMask) : V σ d = iterF d.2 (A0 (B σ d.1)) := by rw [V, ifn h.1, ifn h.2]

theorem cut_get (A : Spec.Sha3.State) {i : Nat} (hi : i < 25) :
    (cut A)[i]! = if i < 6 then A[i]! else if i = 6 then 0x1f else if i = 16 then 0x8000000000000000 else 0 := by
  rw [getElem!_pos _ i hi, getElem!_pos A i hi, cut, Vector.getElem_ofFn]; rfl

theorem cut_byte (A : Spec.Sha3.State) {i : Nat} (hi : i < 25) {j : Nat} (hj : j < 8) :
    byteOf (cut A) (8 * i + j) = if 8 * i + j < 48 then byteOf A (8 * i + j) else if 8 * i + j = 48 then 0x1f else if 8 * i + j = 135 then 0x80 else 0 := by
  rw [byteOf_eq _ hi hj, byteOf_eq _ hi hj, ← getElem!_eq _ hi, ← getElem!_eq _ hi, cut_get A hi]
  by_cases h1 : i < 6
  · rw [ifp h1, ifp (show 8 * i + j < 48 by omega_using [h1, hj])]
  rw [ifn h1, ifn (show ¬ 8 * i + j < 48 by omega_using [h1])]
  by_cases h2 : i = 6
  · subst h2
    exact (by decide : ∀ j < 8, (if 6 = 6 then (0x1f : BitVec 64) else if 6 = 16 then 0x8000000000000000 else 0).extractLsb' (8 * j) 8 =
      if 8 * 6 + j = 48 then (0x1f : Byte) else if 8 * 6 + j = 135 then 0x80 else 0) j hj
  rw [ifn h2, ifn (show ¬ 8 * i + j = 48 by omega_using [h1, h2])]
  by_cases h3 : i = 16
  · subst h3
    exact (by decide : ∀ j < 8, (if 16 = 16 then (0x8000000000000000 : BitVec 64) else 0).extractLsb' (8 * j) 8 =
      if 8 * 16 + j = 135 then (0x80 : Byte) else 0) j hj
  · rw [ifn h3, ifn (show ¬ 8 * i + j = 135 by omega_using [h3, hj])]
    exact BitVec.extractLsb'_zero

/-- Its permutation has absorbed them. -/
theorem cut_perm (A : Spec.Sha3.State) : VG.Proof.MlKem.padded 136 Spec.Sha3.shakeSuffix (Spec.Sha3.squeeze 136 A 48) = keccakF (cut A) := by
  have hl : (Spec.Sha3.squeeze 136 A 48).length = 48 := VG.Proof.Sha3.length_squeeze (by decide) (by decide) A 48
  generalize e : Spec.Sha3.squeeze 136 A 48 = Bs at hl ⊢
  have hb : ∀ q < 48, Bs.getD q 0 = byteOf A q := fun q hq => by
    subst e
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hl]; exact hq), Option.getD_some, VG.Proof.Sha3.squeeze_getElem (by decide) (by decide) _ hq,
      Nat.div_eq_of_lt (Nat.lt_trans hq (by decide)), Nat.mod_eq_of_lt (Nat.lt_trans hq (by decide))]
    rfl
  rw [VG.Proof.MlKem.padded, VG.Proof.Sha3.absorb_pad (by decide) (by decide), hl]
  refine congrArg keccakF (VG.Proof.Sha3.ext_bytes fun q hq => ?_)
  have hz : byteOf Spec.Sha3.zero q = 0 := by
    simp only [byteOf, Spec.Sha3.zero, getElem!_pos (Vector.replicate 25 (0 : BitVec 64)) (q / 8) (by omega_using [hq]), Vector.getElem_replicate]
    apply BitVec.eq_of_getLsbD_eq; intro j _; simp
  have ha : Spec.Sha3.absorb 136 Bs = Spec.Sha3.zero := by simp [Spec.Sha3.absorb, hl]
  have hr : byteOf (VG.Proof.Sha3.Rep 136 Bs) q = Bs.getD q 0 := by
    rw [VG.Proof.Sha3.Rep, ha, VG.Proof.Sha3.byteOf_xorBytes _ _ hq, hz, hl, show 136 * (48 / 136) = 0 from rfl, List.drop_zero]
    exact BitVec.zero_xor
  rw [← Nat.div_add_mod q 8, cut_byte A (by omega_using [hq]) (Nat.mod_lt _ (by decide)), Nat.div_add_mod]
  refine (VG.Proof.Sha3.byteOf_xorByte _ _ _ hq).trans ?_
  rw [VG.Proof.Sha3.byteOf_xorByte _ _ _ hq, hr]
  by_cases e1 : q < 48
  · rw [ifp e1, hb q e1]
    exact (ite_eq_right (show ¬ q = 135 by omega_using [e1])).trans (ite_eq_right (show ¬ q = 48 by omega_using [e1]))
  · rw [ifn e1, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega_using [hl, e1]), Option.getD_none]
    by_cases e2 : q = 48
    · subst e2; rfl
    · by_cases e3 : q = 135
      · subst e3; rfl
      · rw [ifn e2, ifn e3]
        exact ((ite_eq_right e2).trans (ite_eq_right e3)).symm

/-- `l k` is the state in place `k` of the registers, whose next output is block `p k` of `out`, and `q` the blocks of the message read;
of `pk`, a state with its first lane that far from `scratch`, and of `out`, a block of `out` and
the state that its bytes were the output of the next permutation of; `sv` is whether the message's last state is saved. -/
structure Gh where
  l : Nat → Nm
  p : Nat → Nat
  q : Nat
  pk : List (Nat × Nm)
  out : List (Nat × Nm)
  sv : Bool := false

/-- What may change before the end. -/
abbrev regs : List Reg := [.rax, .rdx, .rdi, .rsi, .r9, .r10, .r11]

/-- All of `J` but the states in the registers. -/
structure Bs (σ : State) (g : Gh) (s : State) : Prop where
  keep : Keep regs σ s
  ptr : ∀ k < 4, s.gpr (ptr k) = σ.gpr .rdx + BitVec.ofNat 64 (136 * g.p k)
  r11 : s.gpr .r11 = σ.gpr .rsi + BitVec.ofNat 64 (136 * g.q)
  pk : ∀ e ∈ g.pk, ∀ i < 25, s.mem.readW (sc σ (e.1 + 32 * i)) 64 = (V σ e.2)[i]!
  out : ∀ e ∈ g.out, e.2.IsMask → ∀ r < 136, s.mem (σ.gpr .rdx + BitVec.ofNat 64 (136 * e.1 + r)) = sByte (B σ e.2.1) (136 * e.2.2 + r)
  fr : Frame [oR σ, sR σ, cR σ, kR σ] σ.mem s.mem
  sv : g.sv = true → stateAt s.mem (σ.gpr .rcx) = absorbN 136 (msgs σ) 7

/-- The states `S` in the registers. -/
def Rg (S : Nat → Spec.Sha3.State) (s : State) : Prop := ∀ i < 25, ∀ k < 4, qz s (lreg i) k = (S k)[i]!

/-- What holds between two steps. -/
def J (σ : State) (g : Gh) (s : State) : Prop := Bs σ g s ∧ Rg (fun k => V σ (g.l k)) s

theorem J.reg {σ : State} {g : Gh} {s : State} (h : J σ g s) {i : Nat} (hi : i < 25) {k : Nat} (hk : k < 4) : qz s (lreg i) k = (V σ (g.l k))[i]! := h.2 i hi k hk

theorem ptr_mem : ∀ k < 4, ptr k ∈ regs := by decide
theorem ptr_ne : ∀ k < 4, ptr k ∉ [Reg.rax, .rdx, .r11, .r8] := by decide
theorem ptr_inj : ∀ k < 4, ∀ j < 4, k ≠ j → ptr k ≠ ptr j := by decide

variable {σ : State} {g : Gh}

/-- After a change of `rax` and `rdx` alone. -/
theorem Bs.upd {s s' : State} (h : Bs σ g s) (hm : s'.mem = s.mem) {rs : List Reg} (hk : Keep rs s s') (hrs : ∀ r ∈ rs, r ∈ [Reg.rax, .rdx]) : Bs σ g s' :=
  ⟨(h.keep.trans hk).mono fun r hr => (List.mem_append.mp hr).elim id fun hr => (by decide : ∀ r ∈ [Reg.rax, .rdx], r ∈ regs) r (hrs r hr),
    fun k h' => (hk.gpr fun e => ptr_ne k h' ((by decide : ∀ r ∈ [Reg.rax, .rdx], r ∈ [Reg.rax, .rdx, .r11, .r8]) _ (hrs _ e))).trans (h.ptr k h'),
    (hk.gpr fun e => absurd (hrs _ e) (by decide)).trans h.r11, by rw [hm]; exact h.pk, by rw [hm]; exact h.out, by rw [hm]; exact h.fr, by rw [hm]; exact h.sv⟩

/-- `stateAt` after a change elsewhere. -/
theorem stateAt_frame {M M' : Mem} {a : Addr} {rs : List Region} (h : Frame rs M M') (hd : ∀ r ∈ rs, (⟨a, 200⟩ : Region).Disjoint r) : stateAt M' a = stateAt M a := by
  refine Vector.ext fun i hi => ?_
  rw [stateAt, stateAt, Vector.getElem_ofFn, Vector.getElem_ofFn]
  exact h.readW (r := ⟨a, 200⟩) (Offset.contains_base _ (by omega_using [hi]) (by omega_using [hi])) hd (by decide)

/-! ## The outputs of a permutation -/

/-- The blocks of `out` that the pointers are at. -/
abbrev blkP (O : Addr) (p : Nat → Nat) : List Region := (List.range 4).map fun k => ⟨O + BitVec.ofNat 64 (136 * p k), 136⟩

structure OutP (O : Addr) (p : Nat → Nat) (s : State) : Prop where
  ptr : ∀ k < 4, s.gpr (ptr k) = O + BitVec.ofNat 64 (136 * p k)
  wr : ∀ a, a + 64 ≤ 6528 → InRegions s.wr (O + BitVec.ofNat 64 a) 64
  lt : ∀ k < 4, p k < 48
  ne : ∀ k < 4, ∀ j < 4, k ≠ j → p k ≠ p j

/-- While the lanes `G` of the states `F` in the registers are written. -/
structure XP (O : Addr) (p : Nat → Nat) (F : Nat → Nat → BitVec 64) (s₀ : State) (G : Nat → Nat → Prop) (s : State) : Prop where
  keep : Keep [] s₀ s
  regs : ∀ i < 25, ∀ k < 4, qz s (lreg i) k = F k i
  fr : Frame (blkP O p) s₀.mem s.mem
  row : ∀ k < 4, ∀ i < 17, G k i → s.mem.readW (O + BitVec.ofNat 64 (136 * p k + 8 * i)) 64 = F k i

section
variable {O : Addr} {p : Nat → Nat} {F : Nat → Nat → BitVec 64} {s₀ s : State} {G : Nat → Nat → Prop} {is : List Instr} {P : State → Prop}

theorem XP.tu {s' : State} (h : XP O p F s₀ G s) {ts : List XReg} (hts : ∀ t ∈ ts, t ∈ tmps) (hu : TU ts s s') : XP O p F s₀ G s' :=
  ⟨(h.keep.trans (rs' := []) ⟨fun _ _ => by rw [hu.same.gpr], hu.same.rd, hu.same.wr⟩).mono (by simp),
    fun i hi k hk => (hu.other _ (fun t ht => lreg_tmp i hi t (hts t ht)) k (Nat.lt_trans hk (by decide))).trans (h.regs i hi k hk),
    by rw [hu.same.mem]; exact h.fr, by rw [hu.same.mem]; exact h.row⟩

theorem wp_out (ho : OutP O p s₀) (h : XP O p F s₀ G s) {b k : Nat} (hk : k < 4) (hb : b + 8 ≤ 17) {r : XReg}
    (hv : ∀ j < 8, qz s (.lo r) j = F k (b + j))
    (kont : ∀ s', XP O p F s₀ (fun k' i => G k' i ∨ k' = k ∧ b ≤ i ∧ i < b + 8) s' → (∀ r j, qz s' r j = qz s r j) → WP isa (.block is) s' P) :
    WP isa (.block (out b k r :: is)) s P := by
  have hl := ho.lt k hk
  have ha : s.ea (at_ (ptr k) (8 * b)) = O + BitVec.ofNat 64 (136 * p k + 8 * b) := by rw [ea_at, h.keep.gpr (by simp), ho.ptr k hk, Offset.add_add]
  have hin : InRegions s.wr (O + BitVec.ofNat 64 (136 * p k + 8 * b)) 64 := by
    rw [h.keep.2.2]; exact ho.wr _ (by omega_using [hl, hb])
  refine wp_e5st ha hin fun s' g hm r' w' hq => kont s' ⟨(h.keep.trans (rs' := []) ⟨fun _ _ => by rw [g], r', w'⟩).mono (by simp),
    fun i hi k hk => (hq _ _).trans (h.regs i hi k hk), ?_, ?_⟩ hq
  · rw [hm]
    refine h.fr.writeW (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩) _ ?_
    exact Offset.contains _ (by omega_using []) (by omega_using [hb]) (by omega_using [hb, hl])
  · intro k' hk' i hi hG
    by_cases e : k' = k ∧ b ≤ i ∧ i < b + 8
    · obtain ⟨rfl, h1, h2⟩ := e
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h1
      have hj : j < 8 := by omega_using [h2]
      rw [hm, ← hv j hj, show 136 * p k' + 8 * (b + j) = 136 * p k' + 8 * b + 8 * j by omega_using [], ← Offset.add_add _ (136 * p k' + 8 * b) (8 * j)]
      exact quad_wr _ _ (s.vz (.lo r)) hj
    · have hl' := ho.lt k' hk'
      have hs : 136 * p k' + 8 * i + 8 ≤ 136 * p k + 8 * b ∨ 136 * p k + 8 * b + 64 ≤ 136 * p k' + 8 * i := by
        by_cases e' : k' = k
        · subst e'; omega_using [e]
        · have := ho.ne k' hk' k hk e'
          omega_using [this, hi, hb]
      rw [hm, Mem.readW_writeW_sep (Offset.sep _ (n := 8) (k := 64) hs (by omega_using [hl', hi]) (by omega_using [hl, hb])) (by decide)]
      exact h.row k' hk' i hi (hG.resolve_right e)

/-- Eight lanes of the states to their outputs. -/
theorem rows_ok (hO : OutP O p s₀) (h : XP O p F s₀ G s) {b : Nat} (hb : b + 8 ≤ 17) :
    WP isa (.block (rows b)) s (XP O p F s₀ fun k i => G k i ∨ b ≤ i ∧ i < b + 8) := by
  unfold rows
  refine wp_quads hb h.regs fun s₈ t8 x₁ x₂ x₃ w₈ => ?_
  have h₈ := h.tu (fun _ h => h) t8
  refine wp_shufK fun t₁ a₁ => wp_out hO (h₈.tu (by decide) (.of a₁)) (by decide) hb
    (fun j hj => (a₁.val j hj).trans (shuf_val false false x₁ x₂ j hj)) fun t₂ h₂ q₂ => ?_
  have y : ∀ r, r ≠ .xmm12 → ∀ j < 8, qz t₂ (.lo r) j = qz s₈ (.lo r) j := fun r hr j hj =>
    (q₂ _ _).trans (a₁.other _ (fun e => hr (VReg.lo.inj e)) j hj)
  refine wp_shufK fun t₃ a₃ => wp_out hO (h₂.tu (by decide) (.of a₃)) (by decide) hb
    (fun j hj => (a₃.val j hj).trans (shuf_val true false (fun j hj => (y _ (by decide) j hj).trans (x₃ j hj))
      (fun j hj => (y _ (by decide) j hj).trans (w₈ j hj)) j hj)) fun t₄ h₄ q₄ => ?_
  replace y : ∀ r, r ≠ .xmm12 → ∀ j < 8, qz t₄ (.lo r) j = qz s₈ (.lo r) j := fun r hr j hj =>
    (q₄ _ _).trans ((a₃.other _ (fun e => hr (VReg.lo.inj e)) j hj).trans (y r hr j hj))
  refine wp_shufK fun t₅ a₅ => wp_out hO (h₄.tu (by decide) (.of a₅)) (by decide) hb
    (fun j hj => (a₅.val j hj).trans (shuf_val false true (fun j hj => (y _ (by decide) j hj).trans (x₁ j hj))
      (fun j hj => (y _ (by decide) j hj).trans (x₂ j hj)) j hj)) fun t₆ h₆ q₆ => ?_
  replace y : ∀ r, r ≠ .xmm12 → ∀ j < 8, qz t₆ (.lo r) j = qz s₈ (.lo r) j := fun r hr j hj =>
    (q₆ _ _).trans ((a₅.other _ (fun e => hr (VReg.lo.inj e)) j hj).trans (y r hr j hj))
  refine wp_shufK fun t₇ a₇ => wp_out hO (h₆.tu (by decide) (.of a₇)) (by decide) hb
    (fun j hj => (a₇.val j hj).trans (shuf_val true true (fun j hj => (y _ (by decide) j hj).trans (x₃ j hj))
      (fun j hj => (y _ (by decide) j hj).trans (w₈ j hj)) j hj)) fun t₈ h₈ _ => wp_nil ?_
  refine ⟨h₈.keep, h₈.regs, h₈.fr, fun k hk i hi hG => h₈.row k hk i hi ?_⟩
  rcases hG with hG | hG
  · exact .inl (.inl (.inl (.inl hG)))
  · rcases (by omega_using [hk] : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with e | e | e | e
    · exact .inl (.inl (.inl (.inr ⟨e, hG⟩)))
    · exact .inl (.inl (.inr ⟨e, hG⟩))
    · exact .inl (.inr ⟨e, hG⟩)
    · exact .inr ⟨e, hG⟩

theorem ext_ok (hO : OutP O p s) (hF : ∀ i < 25, ∀ k < 4, qz s (lreg i) k = F k i) : WP isa (.block ([0, 8, 9].flatMap rows)) s (XP O p F s fun _ _ => True) := by
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [WP.block_append_iff]
  refine WP.mono (rows_ok (G := fun _ _ => False) hO ⟨Keep.refl _ _, hF, Frame.refl _ _, fun _ _ _ _ h => h.elim⟩ (by decide)) fun s₁ h₁ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (rows_ok hO h₁ (by decide)) fun s₂ h₂ => ?_
  refine WP.mono (rows_ok hO h₂ (by decide)) fun s₃ h₃ => ⟨h₃.keep, h₃.regs, h₃.fr, fun k hk i hi _ => h₃.row k hk i hi ?_⟩
  omega_using [hi]

theorem next_ok (s : State) : WP isa (.block next) s fun t => ((t.mem = s.mem ∧ Keep [.rdi, .r9, .r10, .rsi] s t) ∧
    ∀ k < 4, t.gpr (ptr k) = s.gpr (ptr k) + BitVec.ofNat 64 136) ∧ ∀ r k, qz t r k = qz s r k := by
  rw [show next = [.alu .add .rdi (.imm 136), .alu .add .r9 (.imm 136), .alu .add .r10 (.imm 136), .alu .add .rsi (.imm 136)] from rfl]
  refine wp_scal (by rfl) (by rfl) (wp_addi fun s₁ u₁ => wp_addi fun s₂ u₂ => wp_addi fun s₃ u₃ => wp_addi fun s₄ u₄ => wp_nil
    ⟨⟨u₄.mem.trans (u₃.mem.trans (u₂.mem.trans u₁.mem)), fun r hr => ?_, u₄.rd.trans (u₃.rd.trans (u₂.rd.trans u₁.rd)), u₄.wr.trans (u₃.wr.trans (u₂.wr.trans u₁.wr))⟩, fun k hk => ?_⟩)
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [u₄.other r hr.2.2.2, u₃.other r hr.2.2.1, u₂.other r hr.2.1, u₁.other r hr.1]
  · rcases (by omega_using [hk] : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
    · show s₄.gpr .rdi = s.gpr .rdi + _
      rw [u₄.other _ (by decide), u₃.other _ (by decide), u₂.other _ (by decide), u₁.gpr]; rfl
    · show s₄.gpr .r9 = s.gpr .r9 + _
      rw [u₄.other _ (by decide), u₃.other _ (by decide), u₂.gpr, u₁.other _ (by decide)]; rfl
    · show s₄.gpr .r10 = s.gpr .r10 + _
      rw [u₄.other _ (by decide), u₃.gpr, u₂.other _ (by decide), u₁.other _ (by decide)]; rfl
    · show s₄.gpr .rsi = s.gpr .rsi + _
      rw [u₄.gpr, u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide)]; rfl

end

/-! ## A permutation -/

/-- After a permutation. -/
def Gh.perm (g : Gh) : Gh := { g with
  l := fun k => ((g.l k).1, (g.l k).2 + 1), p := fun k => g.p k + 1, out := (List.range 4).map (fun k => (g.p k, g.l k)) ++ g.out }

/-- The outputs are in `out`, apart and not on what is there, and the parked states are in the working space. -/
abbrev Gh.Ok (g : Gh) : Prop := (∀ k < 4, g.p k < 48) ∧ (∀ k < 4, ∀ j < 4, k ≠ j → g.p k ≠ g.p j) ∧
  (∀ e ∈ g.out, e.1 < 48 ∧ ∀ k < 4, e.1 ≠ g.p k) ∧ ∀ e ∈ g.pk, e.1 ≤ 3800

section
variable {m : Nat} (hp : (aheadL 7 m).pre σ)
include hp

omit hp in
theorem pk_contains {a : Nat} (ha : a ≤ 3800) {i : Nat} (hi : i < 25) : (cR σ).Contains (sc σ (a + 32 * i)) (64 / 8) :=
  Offset.contains_base _ (by omega_using [ha, hi]) (by omega_using [ha, hi])

theorem permute4_ok (hg : g.Ok) {S : Nat → Spec.Sha3.State} (hS : ∀ k < 4, keccakF (S k) = V σ ((g.l k).1, (g.l k).2 + 1)) {s : State}
    (h : Bs σ g s) (hr : Rg S s) : WP isa permute4 s (J σ g.perm) := by
  obtain ⟨g1, g2, g3, g4⟩ := hg
  refine WP.seq (WP.mono (Proof.Sha3.X86_64.X4R.init_ok (w := false) (A := S) (Same.refl s) hr) fun s₁ ⟨st, r⟩ =>
    WP.seq (WP.mono (Proof.Sha3.X86_64.X4R.rounds_ok st r) fun s₂ h' => ?_))
  have h₂ : Bs σ g s₂ := h.upd h'.st.mem (rs := [.rax, .rdx]) ⟨fun g hg => h'.st.rest g (fun e => hg (by simp [e])) (fun e => hg (by simp [e])), h'.st.rd, h'.st.wr⟩ fun _ h => h
  have r₂ : Rg (fun k => V σ ((g.l k).1, (g.l k).2 + 1)) s₂ := fun i hi k hk => by
    show _ = (V σ _)[i]!
    rw [← hS k hk]
    exact (h'.regs i hi k hk).trans rfl
  clear h' st r hr h
  have hO : OutP (σ.gpr .rdx) g.p s₂ := ⟨h₂.ptr, fun a ha => by
    rw [h₂.keep.2.2, hp.2.1]
    exact ⟨oR σ, by simp, Offset.contains_base _ ha (by omega_using [ha])⟩, g1, g2⟩
  rw [WP.block_append_iff]
  refine WP.mono (ext_ok hO (F := fun k i => (V σ ((g.l k).1, (g.l k).2 + 1))[i]!) r₂) fun s₃ u => WP.mono (next_ok s₃) fun s₄ ⟨⟨⟨m₄, k₄⟩, p₄⟩, q₄⟩ => ?_
  have hR : ∀ r ∈ blkP (σ.gpr .rdx) g.p, ∃ k, k < 4 ∧ r = ⟨σ.gpr .rdx + BitVec.ofNat 64 (136 * g.p k), 136⟩ := fun r hr => by
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hr
    exact ⟨k, List.mem_range.mp hk, rfl⟩
  have hf : Frame [oR σ] s₂.mem s₃.mem := u.fr.sub fun r hr => by
    obtain ⟨k, hk, rfl⟩ := hR r hr
    exact ⟨oR σ, by simp, Offset.sub_base _ (by have := g1 k hk; omega_using [this])⟩
  refine ⟨⟨((h₂.keep.trans u.keep).trans k₄).mono (by decide), fun k hk => ?_, ?_, fun e he i hi => ?_, fun e he h0 r hr => ?_, ?_, fun e => ?_⟩, fun i hi k hk => (q₄ _ _).trans (u.regs i hi k hk)⟩
  · rw [p₄ k hk, u.keep.gpr (by simp), h₂.ptr k hk, Offset.add_add]; rfl
  · rw [k₄.gpr (by decide), u.keep.gpr (by simp), h₂.r11]; rfl
  · rw [m₄, hf.readW (pk_contains (g4 e he) hi) (fun r hr => by rw [List.mem_singleton.mp hr]; exact hp.2.2.2.2.2.2.1.symm) (by decide)]
    exact h₂.pk e he i hi
  · rw [m₄]
    rcases List.mem_append.mp he with he | he
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp he
      have hk := List.mem_range.mp hk
      have hj : r % 8 < 8 := Nat.mod_lt _ (by decide)
      have hb := congrArg (fun x => x.extractLsb' (8 * (r % 8)) 8) (u.row k hk (r / 8) (by omega_using [hr]) trivial)
      rw [byte_readW _ _ (by omega_using [hj]), Offset.add_add, V_mask (d := ((g.l k).1, (g.l k).2 + 1)) h0, getElem!_eq _ (show r / 8 < 25 by omega_using [hr]),
        ← byteOf_eq _ (show r / 8 < 25 by omega_using [hr]) hj, Nat.div_add_mod] at hb
      rw [show 136 * g.p k + r = 136 * g.p k + 8 * (r / 8) + r % 8 by omega_using [], hb, sByte_A0 (B_length _) hr]
    · obtain ⟨hl, hn⟩ := g3 e he
      have := u.fr.bytes (R := ⟨σ.gpr .rdx + BitVec.ofNat 64 (136 * e.1 + r), 1⟩) (fun r' hr' => by
        obtain ⟨k, hk, rfl⟩ := hR r' hr'
        have h1 := g1 k hk
        have h2 := hn k hk
        exact Offset.disjoint _ (by omega_using [h2, hr]) (by omega_using [hl, hr]) (by omega_using [h1])) (show 1 ≤ 2 ^ 64 by decide) (i := 0) (show 0 < 1 by decide)
      rw [BitVec.add_zero] at this
      rw [this]
      exact h₂.out e he h0 r hr
  · rw [m₄]; exact h₂.fr.trans (hf.sub fun r hr => ⟨r, List.mem_cons.mpr (.inl (List.mem_singleton.mp hr)), fun _ h => h⟩)
  · rw [m₄, stateAt_frame hf fun r hr => by rw [List.mem_singleton.mp hr]; exact hp.2.2.2.2.2.2.2.1.symm]
    exact h₂.sv e

/-- Without a message, or once it is absorbed. -/
theorem perm_ok (hg : g.Ok) (h0 : ∀ k < 4, (g.l k).1 ≠ 0) {s : State} (h : J σ g s) : WP isa permute4 s (J σ g.perm) :=
  permute4_ok hp hg (fun k hk => by rw [V, V, ifn (h0 k hk), ifn (h0 k hk), iterF_succ]) h.1 h.2

/-! ## A permutation after a block of the message -/

/-- After a block of the message and a permutation. -/
def Gh.step (g : Gh) : Gh := { g.perm with q := g.q + 1 }

theorem step_ok (hg : g.Ok) (hq : g.q < 7 ∧ g.l 0 = (0, g.q) ∧ ∀ k < 4, k ≠ 0 → (g.l k).1 ≠ 0) {s : State} (h : J σ g s) : WP isa step.inline s (J σ g.step) := by
  obtain ⟨hq, h0, hn⟩ := hq
  refine WP.seq (show WP isa absorb4 s _ from ?_)
  unfold absorb4
  rw [WP.block_append_iff]
  have hb := h.1
  refine WP.mono (xorK_regs (F := fun k i => qz s (lreg i) k) (fun _ _ _ _ => rfl) hb.r11 fun i hi => by
    rw [Offset.add_add, hb.keep.2.1, hp.1]
    exact ⟨msgR σ 7, by simp, Offset.contains_base _ (by omega_using [hq, hi]) (by omega_using [hq, hi])⟩) fun s₁ ⟨r, hm, hk⟩ => ?_
  have hd : ∀ r ∈ [oR σ, sR σ, cR σ, kR σ], (msgR σ 7).Disjoint r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    exacts [(dis hp (by simp)).2.1, (dis hp (by simp)).2.1, (dis hp (by simp)).2.1, hp.2.2.2.2.2.1]
  have r₁ : Rg (fun k => if k = 0 then xorBytes (absorbN 136 (msgs σ) g.q) (Spec.Sha3.block 136 (msgs σ) g.q) else V σ (g.l k)) s₁ := fun i hi k hk => by
    rw [r i hi k (Nat.lt_trans hk (by decide)), XK_block (A := absorbN 136 (msgs σ) g.q) (M := σ.mem) (N := 952) (by omega_using [hq]) hi
      (fun e => by rw [h.reg hi hk, e, h0, V, ifp rfl]) fun i hi => hb.fr.readW (Offset.contains_base _ (show 136 * g.q + 8 * i + 8 ≤ 952 by omega_using [hq, hi])
        (by omega_using [hq, hi])) hd (by decide)]
    show _ = (if k = 0 then xorBytes (absorbN 136 (msgs σ) g.q) (Spec.Sha3.block 136 (msgs σ) g.q) else V σ (g.l k))[i]!
    by_cases e : k = 0
    · rw [ifp e, ifp e]
    · rw [ifn e, ifn e, h.reg hi hk]
  refine WP.mono (wp_scal (by rfl) (by rfl) (Q := fun t : State => (t.mem = s₁.mem ∧ Keep [.r11] s₁ t) ∧ t.gpr .r11 = s₁.gpr .r11 + BitVec.ofNat 64 136)
    (wp_addi fun s₂ u => wp_nil ⟨⟨u.mem, fun r hr => u.other r (by simpa using hr), u.rd, u.wr⟩, u.gpr⟩)) fun s₂ ⟨⟨⟨m₂, k₂⟩, e₂⟩, q₂⟩ => ?_
  have hk' := hk.trans k₂
  refine permute4_ok hp (g := { g with q := g.q + 1 }) hg (S := fun k => if k = 0 then xorBytes (absorbN 136 (msgs σ) g.q) (Spec.Sha3.block 136 (msgs σ) g.q) else V σ (g.l k))
    (fun k hk => ?_) ⟨(hb.keep.trans hk').mono (by decide), fun k hk => (hk'.gpr fun e => ptr_ne k hk ((by decide : ∀ r ∈ ([] ++ [Reg.r11] : List Reg), r ∈ [Reg.rax, .rdx, .r11, .r8]) _ e)).trans (hb.ptr k hk),
      by rw [e₂, hk.gpr (by simp), hb.r11, Offset.add_add]; rfl, by rw [m₂, hm]; exact hb.pk, by rw [m₂, hm]; exact hb.out, by rw [m₂, hm]; exact hb.fr, by rw [m₂, hm]; exact hb.sv⟩
    fun i hi k hk => (q₂ _ _).trans (r₁ i hi k hk)
  by_cases e : k = 0
  · subst e
    show keccakF (if 0 = 0 then _ else _) = V σ ((g.l 0).1, (g.l 0).2 + 1)
    rw [ifp rfl, h0, V, ifp rfl, absorbN_succ]
  · show keccakF (if k = 0 then _ else _) = V σ ((g.l k).1, (g.l k).2 + 1)
    rw [ifn e, V, V, ifn (hn k hk e), ifn (hn k hk e), iterF_succ]

/-! ## Parking the states -/

/-- With the states at `a`, instead of what was there. -/
def Gh.park (g : Gh) (a : Nat) : Gh := { g with
  pk := (List.range 4).map (fun k => (a + 8 * k, g.l k)) ++ g.pk.filter fun e => decide (e.1 + 776 ≤ a ∨ a + 800 ≤ e.1) }

theorem parkAt_ok {a : Nat} (ha : a + 800 ≤ 4000 ∧ (∀ e ∈ g.pk, e.1 ≤ 3800) ∧ ∀ e ∈ g.out, e.1 < 48) {s : State} (h : J σ g s) : WP isa (parkAt a).inline s (J σ (g.park a)) := by
  obtain ⟨hb, hr⟩ := h
  obtain ⟨ha, hpk, hout⟩ := ha
  refine WP.seq (WP.mono (wp_scal (by rfl) (by rfl) (Q := fun t : State => (t.mem = s.mem ∧ Keep [.rax] s t) ∧ t.gpr .rax = sc σ a)
    (wp_mov fun s₁ u₁ => wp_addi fun s₂ u₂ => wp_nil ⟨⟨u₂.mem.trans u₁.mem, fun r hr => ?_, u₂.rd.trans u₁.rd, u₂.wr.trans u₁.wr⟩, ?_⟩)) fun s₂ ⟨⟨⟨m₂, k₂⟩, e₂⟩, q₂⟩ => ?_)
  · have hr : r ≠ .rax := by simpa using hr
    rw [u₂.other r hr, u₁.other r hr]
  · rw [u₂.gpr, u₁.gpr, hb.keep.gpr (by decide), sx_ofNat (by omega_using [ha])]
  have hb₂ := hb.upd m₂ k₂ (by decide)
  refine WP.mono (Q := fun t : State => Keep [] s₂ t ∧ (∀ r k, qz t r k = qz s₂ r k) ∧ Frame [⟨sc σ a, 800⟩] s₂.mem t.mem ∧
      ∀ i < 25, ∀ k < 4, t.mem.readW (sc σ (a + (32 * i + 8 * k))) 64 = qz s₂ (lreg i) k)
    (wp_range_map (fun n (t : State) => Keep [] s₂ t ∧ (∀ r k, qz t r k = qz s₂ r k) ∧ Frame [⟨sc σ a, 800⟩] s₂.mem t.mem ∧
      ∀ i < n, ∀ k < 4, t.mem.readW (sc σ (a + (32 * i + 8 * k))) 64 = qz s₂ (lreg i) k) (fun i t hi ⟨kt, qt, ft, lt⟩ => ?_) s₂
      ⟨Keep.refl _ _, fun _ _ => rfl, Frame.refl _ _, fun _ h => absurd h (Nat.not_lt_zero _)⟩) fun t ⟨kt, qt, ft, lt⟩ => ?_
  · refine wp_evst (a := sc σ (a + 32 * i)) (by rw [ea_at, kt.gpr (by simp), e₂, Offset.add_add]) (by
      rw [kt.2.2, hb₂.keep.2.2]; exact in_c hp (by omega_using [ha, hi])) (wp_nil ⟨kt, qt, ?_, fun j hj k hk => ?_⟩)
    · refine ft.writeW (List.mem_singleton_self _) _ ?_
      exact Offset.contains _ (Nat.le_add_right _ _) (by omega_using [hi]) (by omega_using [ha, hi])
    · show (t.mem.writeW _ _).readW (σ.gpr .r8 + BitVec.ofNat 64 (a + (32 * j + 8 * k))) 64 = _
      by_cases e : j = i
      · subst e
        rw [← Nat.add_assoc, ← Offset.add_add _ (a + 32 * j) (8 * k), readW_evst _ _ _ _ hk, qt]
      · rw [readW_writeW_off t.mem _ (t.vy (lreg i)) (d := a + (32 * j + 8 * k)) (e := a + 32 * i) (n := 8)
          (by omega_using [ha, hi, hj, hk]) (by omega_using [ha, hi]) (by omega_using [hk, e])]
        exact lt j (by omega_using [hj, e]) k hk
  · have hs : Region.Sub ⟨sc σ a, 800⟩ (cR σ) := sub_c (by omega_using [ha])
    have ho := hp.2.2.2.2.2.2.1
    refine ⟨⟨(hb₂.keep.trans kt).mono (by decide), fun k hk => (kt.gpr (by simp)).trans (hb₂.ptr k hk), (kt.gpr (by simp)).trans hb₂.r11, fun e he i hi => ?_, fun e he h0 r hr' => ?_,
      hb₂.fr.trans (ft.sub fun r hr => ⟨cR σ, by simp, by rw [List.mem_singleton.mp hr]; exact hs⟩), fun e => by
        rw [stateAt_frame ft fun r hr => by rw [List.mem_singleton.mp hr]; exact hp.2.2.2.2.2.2.2.2.sub_right hs]; exact hb₂.sv e⟩, fun i hi k hk => by rw [qt, q₂]; exact hr i hi k hk⟩
    · rcases List.mem_append.mp he with he | he
      · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp he
        have hk := List.mem_range.mp hk
        rw [show a + 8 * k + 32 * i = a + (32 * i + 8 * k) by omega_using [], lt i hi k hk, q₂]
        exact hr i hi k hk
      · obtain ⟨he, hd⟩ := List.mem_filter.mp he
        have hd := of_decide_eq_true hd
        have h38 := hpk e he
        rw [ft.readW (Region.contains_self _ _) (fun r hr => by
          rw [List.mem_singleton.mp hr]; exact Offset.disjoint _ (by omega_using [hd, hi]) (by omega_using [h38, hi]) (by omega_using [ha])) (by decide)]
        exact hb₂.pk e he i hi
    · have hl := hout e he
      have := ft.bytes (R := ⟨σ.gpr .rdx + BitVec.ofNat 64 (136 * e.1 + r), 1⟩) (fun r' hr => by
          rw [List.mem_singleton.mp hr]; exact (ho.sub_right hs).sub_left (Offset.sub_base _ (by omega_using [hl, hr']))) (show 1 ≤ 2 ^ 64 by decide) (i := 0) (show 0 < 1 by decide)
      rw [BitVec.add_zero] at this
      rw [this]
      exact hb₂.out e he h0 r hr'

/-! ## A parked state in place of another -/

omit hp in
theorem quad4 (x : BitVec 256) (i : Nat) : qword (lane256 x (i / 2)) (i % 2) = x.extractLsb' (64 * i) 64 := by
  refine BitVec.eq_of_getLsbD_eq fun j hj => ?_
  simp only [qword, lane256, BitVec.getLsbD_extractLsb', hj, show 64 * (i % 2) + j < 128 by omega_using [hj], decide_true, Bool.true_and]
  exact congrArg _ (by omega_using [])

omit hp in
theorem pick4 (l : Nat → BitVec 64) {i : Nat} (hi : i < 4) : (l 3 ++ l 2 ++ l 1 ++ l 0).extractLsb' (64 * i) 64 = l i := by
  refine BitVec.eq_of_getLsbD_eq fun j hj => ?_
  simp only [BitVec.getLsbD_extractLsb', hj, decide_true, Bool.true_and, BitVec.getLsbD_append]
  rcases (by omega_using [hi] : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
    simp [hj, show 128 + j - 64 - 64 = j by omega_using [], show 192 + j - 64 - 64 - 64 = j by omega_using [], show ¬ 128 + j < 64 by omega_using [], show ¬ 128 + j - 64 < 64 by omega_using [],
      show ¬ 192 + j < 64 by omega_using [], show ¬ 192 + j - 64 < 64 by omega_using [], show ¬ 192 + j - 64 - 64 < 64 by omega_using []]

omit hp in
/-- `vpaddq d{k1}, z, m`, with `k1` place `c` and `z` 0: a lane to place `c`. -/
theorem wp_bc {is : List Instr} {s : State} {P : State → Prop} {d z : VReg} {m : MemOp} {a : Addr} {c : Nat} (hc : c < 4) (hk : s.kreg .k1 = BitVec.ofNat 64 (2 ^ c))
    (hz : ∀ i < 4, qz s z i = 0) (ha : s.ea m = a) (hin : InRegions (s.rd ++ s.wr) a 8)
    (k : ∀ s', YUpd false s s' d (fun i => if i = c then s.mem.readW a 64 else qz s d i) → s'.kreg = s.kreg → WP isa (.block is) s' P) :
    WP isa (.block (.kAddSubBcst false d .k1 z m :: is)) s P := by
  generalize hq : s.mem.readW a 64 = q at k
  have hv : ∀ r, ∀ i < 4, (s.vy r).extractLsb' (64 * i) 64 = qz s r i := fun r i hi => by rw [← quad4, qz_lane _ _ hi]
  refine VG.X86_64.Steps.WP.cons (s' := s.setVy d (maskArithQ false (s.kreg .k1) (s.vy d) (s.vy z) (q ++ q ++ q ++ q)))
    (by simp only [exec, ha, State.load64, hin, ite_true, Option.map_some, hq])
    (k _ (YUpd.setVy s d _ fun i hi => ?_) (by cases d <;> rfl))
  have hb : ∀ c < 4, ∀ n < 4, (BitVec.ofNat 64 (2 ^ c)).getLsbD n = decide (n = c) := by decide
  rw [quad4, maskArithQ, pick4 (fun j => if (s.kreg .k1).getLsbD j then (if false then (s.vy z).extractLsb' (64 * j) 64 - (q ++ q ++ q ++ q).extractLsb' (64 * j) 64
    else (s.vy z).extractLsb' (64 * j) 64 + (q ++ q ++ q ++ q).extractLsb' (64 * j) 64) else (s.vy d).extractLsb' (64 * j) 64) hi]
  rw [hk, hb _ hc _ hi, hv _ i hi, hv _ i hi, hz i hi, pick4 (fun _ => q) hi]
  by_cases h : i = c
  · rw [ifp h, ifp (decide_eq_true h)]; exact BitVec.zero_add q
  · rw [ifn h, ifn (by simp [h])]

omit hp in
/-- `vpxorq d, d, d`. -/
theorem wp_z {is : List Instr} {s : State} {P : State → Prop} {d : VReg}
    (k : ∀ s', YUpd false s s' d (fun _ => 0) → s'.kreg = s.kreg → WP isa (.block is) s' P) : WP isa (.block (.eop (.bin .vpxorq d d d) :: is)) s P :=
  VG.X86_64.Steps.WP.cons rfl (k _ (YUpd.setVy2 s d (fun i => lane256 (s.vy d) i ^^^ lane256 (s.vy d) i) fun i _ => by rw [BitVec.xor_self]; simp [qword]) (by cases d <;> rfl))

/-- With `d` in place `k`, whose next output is `n` blocks further. -/
def Gh.pull (g : Gh) (k : Nat) (d : Nm) (n : Nat) : Gh := { g with
  l := fun j => if j = k then d else g.l j, p := fun j => if j = k then g.p j + n else g.p j }

theorem pullAt_ok {k a j n : Nat} (d : Nm) (hc : k < 4 ∧ n < 48 ∧ a + 8 * j ≤ 3800 ∧ (a + 8 * j, d) ∈ g.pk) {s : State} (h : J σ g s) :
    WP isa (pullAt k a j n).inline s (J σ (g.pull k d n)) := by
  obtain ⟨hb, hr⟩ := h
  obtain ⟨hk, hn, ha, hd⟩ := hc
  have hx := ptr_ne k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
  refine WP.seq (WP.mono (Q := fun t : State => (t.mem = s.mem ∧ Keep [.rax, ptr k] s t) ∧ t.gpr .rax = s.gpr .r8 + (BitVec.ofNat 32 (a + 8 * j)).signExtend 64 ∧
      t.gpr (ptr k) = s.gpr (ptr k) + (BitVec.ofNat 32 (136 * n)).signExtend 64 ∧ t.kreg .k1 = kmovw ((BitVec.ofNat 32 (2 ^ k)).setWidth 64) ∧ ∀ r k, qz t r k = qz s r k)
    (VG.X86_64.Steps.WP.cons rfl (VG.X86_64.Steps.WP.cons rfl (VG.X86_64.Steps.WP.cons rfl (VG.X86_64.Steps.WP.cons rfl (VG.X86_64.Steps.WP.cons rfl
      (wp_nil ⟨⟨rfl, fun r hr => ?_, rfl, rfl⟩, ?_, ?_, rfl, fun r k => ?_⟩)))))) fun s₀ ⟨⟨m₀, k₀⟩, ea, ep, ek, z₀⟩ => ?_)
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    exact (ite_eq_right hr.2).trans ((ite_eq_right hr.1).trans ((ite_eq_right hr.1).trans (ite_eq_right hr.1)))
  · exact (ite_eq_right (Ne.symm hx.1)).trans rfl
  · exact (ite_eq_left rfl).trans (congrArg (· + _) ((ite_eq_right hx.1).trans ((ite_eq_right hx.1).trans (ite_eq_right hx.1))))
  · cases r <;> rfl
  rw [show kmovw ((BitVec.ofNat 32 (2 ^ k)).setWidth 64) = BitVec.ofNat 64 (2 ^ k) from (by decide : ∀ k < 4, kmovw ((BitVec.ofNat 32 (2 ^ k)).setWidth 64) = BitVec.ofNat 64 (2 ^ k)) k hk] at ek
  rw [hb.keep.gpr (by decide), sx_ofNat (by omega_using [ha])] at ea
  rw [sx_ofNat (by omega_using [hn])] at ep
  refine wp_z fun s₁ u₁ ek₁ => ?_
  have m₁ := u₁.mem.trans m₀
  have k₁ : Keep [.rax, ptr k] s s₁ := (k₀.trans (keep_upd u₁)).mono (by simp)
  have z₁ : ∀ i < 25, ∀ k < 4, qz s₁ (lreg i) k = qz s (lreg i) k := fun i hi k hk => (u₁.other _ (lreg_tmp i hi _ (by decide)) k hk).trans (z₀ _ _)
  rw [← ek₁] at ek
  rw [← u₁.gpr] at ea ep
  refine WP.mono (wp_range_map (fun c (t : State) => (t.mem = s₁.mem ∧ Keep [] s₁ t) ∧ (t.kreg .k1 = BitVec.ofNat 64 (2 ^ k) ∧ ∀ i < 4, qz t (.lo .xmm10) i = 0) ∧
      ∀ i < 25, ∀ k' < 4, qz t (lreg i) k' = if k' = k ∧ i < c then (V σ d)[i]! else (V σ (g.l k'))[i]!) (fun i t hi ⟨⟨mt, kt⟩, ⟨ekt, zt⟩, rt⟩ => ?_) s₁
      ⟨⟨rfl, Keep.refl _ _⟩, ⟨ek, u₁.val⟩, fun i hi k' hk' => by rw [ifn (fun h => absurd h.2 (Nat.not_lt_zero _)), z₁ i hi k' hk']; exact hr i hi k' hk'⟩) fun t ⟨⟨mt, kt⟩, _, rt⟩ => ?_
  · refine wp_bc (a := sc σ (a + 8 * j + 32 * i)) hk ekt zt (by rw [ea_at, kt.gpr (by simp), ea, Offset.add_add]) (by
      rw [kt.2.1, kt.2.2, k₁.2.1, k₁.2.2, hb.keep.2.1, hb.keep.2.2]
      obtain ⟨r, hr, hc⟩ := in_c hp (a := a + 8 * j + 32 * i) (n := 8) (by omega_using [hi, ha])
      exact ⟨r, List.mem_append_right _ hr, hc⟩) fun t' u e => wp_nil ⟨⟨u.mem.trans mt, (kt.trans (keep_upd u)).mono (by simp)⟩, ⟨by rw [e, ekt], fun j hj => (u.other _ (Ne.symm (lreg_tmp i hi _ (by decide))) j hj).trans (zt j hj)⟩, fun i' hi' k' hk' => ?_⟩
    by_cases e' : i' = i
    · subst e'
      rw [u.val k' hk']
      by_cases e0 : k' = k
      · rw [ifp e0, ifp ⟨e0, Nat.lt_succ_self _⟩, mt, m₁]
        exact hb.pk _ hd i' hi'
      · rw [ifn e0, ifn (fun h => e0 h.1), rt i' hi' k' hk', ifn (fun h => e0 h.1)]
    · rw [u.other _ (lreg_ne hi' hi e') k' hk', rt i' hi' k' hk']
      by_cases e0 : k' = k ∧ i' < i
      · rw [ifp e0, ifp ⟨e0.1, Nat.lt_succ_of_lt e0.2⟩]
      · rw [ifn e0, ifn (show ¬ (k' = k ∧ i' < i + 1) by omega_using [e0, e'])]
  · have k₂ := k₁.trans kt
    refine ⟨⟨(hb.keep.trans k₂).mono fun r hr => ?_, fun k' hk' => ?_, ?_, by rw [mt, m₁]; exact hb.pk, by rw [mt, m₁]; exact hb.out, by rw [mt, m₁]; exact hb.fr, by rw [mt, m₁]; exact hb.sv⟩, fun i hi k' hk' => ?_⟩
    · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
      rcases hr with hr | rfl | rfl
      · exact hr
      · exact .inl rfl
      · exact (by decide : ∀ k < 4, ptr k ∈ regs) k hk |> fun h => by simpa only [List.mem_cons, List.not_mem_nil, or_false] using h
    · show t.gpr (ptr k') = _ + BitVec.ofNat 64 (136 * if k' = k then g.p k' + n else g.p k')
      by_cases e : k' = k
      · subst e
        rw [ifp rfl, kt.gpr (by simp), ep, hb.ptr k' hk', Offset.add_add, Nat.mul_add]
      · rw [ifn e, kt.gpr (by simp), k₁.gpr (by
          have := ptr_ne k' hk'
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at this ⊢
          exact ⟨this.1, ptr_inj k' hk' k hk e⟩)]
        exact hb.ptr k' hk'
    · rw [kt.gpr (by simp), k₁.gpr (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨by decide, Ne.symm hx.2.2.1⟩)]
      exact hb.r11
    · show _ = (V σ (if k' = k then d else g.l k'))[i]!
      rw [rt i hi k' hk']
      by_cases e : k' = k
      · rw [ifp ⟨e, hi⟩, ifp e]
      · rw [ifn (fun h => e h.1), ifn e]

/-! ## The state of the message -/

omit hp in
theorem zeros_ok (L : List Nat) : ∀ s : State, (∀ i ∈ L, i < 25) → s.kreg .k1 = 1 → qz s (.lo .xmm10) 0 = 0 →
    WP isa (.block (L.map fun i => .vpblendmq (lreg i) .k1 (lreg i) (.lo .xmm10))) s fun t => ((t.mem = s.mem ∧ Keep [] s t) ∧
      t.kreg .k1 = 1 ∧ ∀ i < 4, qz t (.lo .xmm10) i = qz s (.lo .xmm10) i) ∧
      ∀ i < 25, ∀ k < 4, qz t (lreg i) k = if k = 0 ∧ i ∈ L then 0 else qz s (lreg i) k := by
  induction L with
  | nil => exact fun s _ hk _ => wp_nil ⟨⟨⟨rfl, Keep.refl _ _⟩, hk, fun _ _ => rfl⟩, fun i _ k _ => by rw [ifn (fun h => absurd h.2 List.not_mem_nil)]⟩
  | cons a L ih =>
    intro s hL hk h0
    have ha := hL a List.mem_cons_self
    refine wp_blend hk fun s₁ u e => WP.mono (ih s₁ (fun i hi => hL i (List.mem_cons_of_mem _ hi)) (by rw [e, hk])
      ((u.other _ (Ne.symm (lreg_tmp a ha _ (by decide))) 0 (by decide)).trans h0)) fun t ⟨⟨⟨m, k⟩, ek, z⟩, r⟩ => ⟨⟨⟨m.trans u.mem, ((keep_upd u).trans k).mono (by simp)⟩, ek,
        fun i hi => (z i hi).trans (u.other _ (Ne.symm (lreg_tmp a ha _ (by decide))) i (Nat.lt_trans hi (by decide)))⟩, fun i hi k hk => ?_⟩
    have hk8 : k < 8 := Nat.lt_trans hk (by decide)
    rw [r i hi k hk]
    by_cases e1 : k = 0 ∧ i ∈ L
    · rw [ifp e1, ifp ⟨e1.1, List.mem_cons_of_mem _ e1.2⟩]
    · rw [ifn e1]
      by_cases e2 : i = a
      · subst e2
        rw [u.val k hk8]
        by_cases e3 : k = 0
        · rw [ifp e3, ifp ⟨e3, List.mem_cons_self⟩, e3, h0]
        · rw [ifn e3, ifn (fun h => e3 h.1)]
      · rw [u.other _ (lreg_ne hi ha e2) k hk8, ifn (fun h => (List.mem_cons.mp h.2).elim e2 fun h' => e1 ⟨h.1, h'⟩)]

/-- With the message in place 0. -/
def Gh.zero (g : Gh) : Gh := { g with l := fun j => if j = 0 then (0, 0) else g.l j }

omit hp in
theorem V_zero {i : Nat} (hi : i < 25) : (V σ (0, 0))[i]! = 0 := by
  rw [V, ifp rfl]; exact VG.Proof.MlDsa.X86_64.Sample.Ahead.zero_get hi

omit hp in
/-- A lane of a seed. -/
theorem V_seed {m i : Nat} (h0 : m ≠ 0 ∧ m ≠ 9) : (V σ (m, 0))[i]! = Lanes.T σ m i := by
  rw [V_mask (d := (m, 0)) h0, Lanes.T, ifn h0.1]; rfl

omit hp in
theorem zero0_ok (h0 : (g.l 0).IsMask ∧ (g.l 0).2 = 0) {s : State} (h : J σ g s) : WP isa (.block zero0) s (J σ g.zero) := by
  unfold zero0
  refine Proof.Sha3.X86_64.X4R.wp_exor (w := false) fun s₁ u₁ => ?_
  refine VG.X86_64.Steps.WP.cons rfl (VG.X86_64.Steps.WP.cons rfl ?_)
  refine WP.mono (zeros_ok [0, 1, 2, 3, 4, 5, 6, 7, 8, 16] _ (by decide) rfl
    ((show qz s₁ (.lo .xmm10) 0 = 0 from (u₁.val 0 (by decide)).trans (BitVec.xor_self)))) fun t ⟨⟨⟨m, k⟩, _⟩, r⟩ => ?_
  have hz : ∀ i < 25, ∀ j < 4, qz t (lreg i) j = if j = 0 ∧ i ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 16] then 0 else qz s (lreg i) j := fun i hi j hj => by
    rw [r i hi j hj, ← u₁.other _ (lreg_tmp i hi _ (by decide)) j hj]
    exact congrArg (fun x => if j = 0 ∧ i ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 16] then (0 : BitVec 64) else x) (by cases lreg i <;> rfl)
  have k' : Keep [.rax] s t := ⟨fun r hr => (k.gpr (by simp)).trans ((ite_eq_right (by simpa using hr)).trans (congrFun u₁.gpr r)), k.2.1.trans u₁.rd, k.2.2.trans u₁.wr⟩
  have hb := h.1.upd (m.trans u₁.mem) k' (by decide)
  refine ⟨⟨hb.keep, hb.ptr, hb.r11, hb.pk, hb.out, hb.fr, hb.sv⟩, fun i hi j hj => ?_⟩
  show _ = (V σ (if j = 0 then (0, 0) else g.l j))[i]!
  rw [hz i hi j hj]
  by_cases e : j = 0
  · rw [ifp e, V_zero hi]
    by_cases e' : i ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 16]
    · rw [ifp ⟨e, e'⟩]
    · rw [ifn (fun h => e' h.2), h.reg hi hj, e, show g.l 0 = ((g.l 0).1, 0) from Prod.ext rfl h0.2, V_seed h0.1]
      exact Lanes.T_zero hi ((by decide : ∀ i < 25, i ∉ [0, 1, 2, 3, 4, 5, 6, 7, 8, 16] → 9 ≤ i) i hi e') ((by decide : ∀ i < 25, i ∉ [0, 1, 2, 3, 4, 5, 6, 7, 8, 16] → i ≠ 16) i hi e')
  · rw [ifn (fun h => e h.1), ifn e]
    exact h.2 i hi j hj

/-! ## The seeds -/

omit hp in
/-- `vpbroadcastq ymm d, m`. -/
theorem wp_ebc {is : List Instr} {s : State} {P : State → Prop} {d : VReg} {m : MemOp} {a : Addr} (ha : s.ea m = a) (hin : InRegions (s.rd ++ s.wr) a 8)
    (k : ∀ s', YUpd false s s' d (fun _ => s.mem.readW a 64) → WP isa (.block is) s' P) : WP isa (.block (.evBroadcastLoad d m :: is)) s P := by
  generalize hq : s.mem.readW a 64 = q at k
  refine VG.X86_64.Steps.WP.cons (s' := s.setVy d (q ++ q ++ q ++ q)) (by simp only [exec, ha, State.load64, hin, ite_true, Option.map_some, hq])
    (k _ (YUpd.setVy s d _ fun i hi => ?_))
  rw [quad4]; exact pick4 (fun _ => q) hi

/-! Scalar instructions, which keep the vector registers. -/

section
variable {is : List Instr} {s : State} {P : State → Prop}

omit hp in
theorem wp_movmQ {d : Reg} {m : MemOp} {a : Addr} (ha : s.ea m = a) (hin : InRegions (s.rd ++ s.wr) a 8)
    (k : ∀ s', Upd s s' d (s.mem.readW a 64) → (∀ r k, qz s' r k = qz s r k) → WP isa (.block is) s' P) : WP isa (.block (.mov d (.mem m) :: is)) s P :=
  VG.X86_64.Steps.WP.cons (s' := s.setReg d (s.mem.readW a 64)) (by simp [reduceExec, readSrc, State.load64, ha, hin]) (k _ (Upd.setReg _ _ _) fun r _ => by cases r <;> rfl)

omit hp in
theorem wp_addiQ {d : Reg} {v : BitVec 32} (k : ∀ s', Upd s s' d (s.gpr d + v.signExtend 64) → (∀ r k, qz s' r k = qz s r k) → WP isa (.block is) s' P) :
    WP isa (.block (.alu .add d (.imm v) :: is)) s P :=
  VG.X86_64.Steps.WP.cons rfl (k _ (Upd.flags _ _ _ _ _ _) fun r _ => by cases r <;> rfl)

omit hp in
theorem wp_movi64Q {d : Reg} {v : BitVec 64} (k : ∀ s', Upd s s' d v → (∀ r k, qz s' r k = qz s r k) → WP isa (.block is) s' P) :
    WP isa (.block (.movImm64 d v :: is)) s P :=
  VG.X86_64.Steps.WP.cons rfl (k _ (Upd.setReg _ _ _) fun r _ => by cases r <;> rfl)

omit hp in
theorem wp_mov32iQ {d : Reg} {v : BitVec 32} (k : ∀ s', Upd s s' d (v.setWidth 64) → (∀ r k, qz s' r k = qz s r k) → WP isa (.block is) s' P) :
    WP isa (.block (.mov32 d (.imm v) :: is)) s P :=
  VG.X86_64.Steps.WP.cons rfl (k _ (Upd.setReg _ _ _) fun r _ => by cases r <;> rfl)

omit hp in
theorem wp_subiQ {d : Reg} {v : BitVec 32} (k : ∀ s', Upd s s' d (s.gpr d - v.signExtend 64) → (∀ r k, qz s' r k = qz s r k) → WP isa (.block is) s' P) :
    WP isa (.block (.alu .sub d (.imm v) :: is)) s P :=
  VG.X86_64.Steps.WP.cons rfl (k _ (Upd.flags _ _ _ _ _ _) fun r _ => by cases r <;> rfl)

omit hp in
theorem wp_storeQ {m : MemOp} {r : Reg} {a : Addr} (ha : s.ea m = a) (hout : InRegions s.wr a 8)
    (k : ∀ s', s'.gpr = s.gpr → s'.mem = s.mem.writeW a (s.gpr r) → s'.rd = s.rd → s'.wr = s.wr → (∀ r k, qz s' r k = qz s r k) → WP isa (.block is) s' P) :
    WP isa (.block (.store m r :: is)) s P :=
  VG.X86_64.Steps.WP.cons (s' := { s with mem := s.mem.writeW a (s.gpr r) }) (by simp [reduceExec, State.store64, ha, hout]) (k _ rfl rfl rfl rfl fun _ _ => rfl)

end

omit hp in
/-- Lanes made 0. -/
theorem clear_ok (L : List Nat) : ∀ s : State, (∀ i ∈ L, i < 25) →
    WP isa (.block (L.map fun i => .eop (.bin .vpxorq (lreg i) (lreg i) (lreg i)))) s fun t => Same s t ∧
      ∀ i < 25, ∀ k < 4, qz t (lreg i) k = if i ∈ L then 0 else qz s (lreg i) k := by
  induction L with
  | nil => exact fun s _ => wp_nil ⟨Same.refl _, fun i _ k _ => by rw [ifn List.not_mem_nil]⟩
  | cons a L ih =>
    intro s hL
    have ha := hL a List.mem_cons_self
    refine Proof.Sha3.X86_64.X4R.wp_exor (w := false) fun s₁ u => WP.mono (ih s₁ fun i hi => hL i (List.mem_cons_of_mem _ hi)) fun t ⟨e, r⟩ => ⟨u.same.trans e, fun i hi k hk => ?_⟩
    rw [r i hi k hk]
    by_cases e1 : i ∈ L
    · rw [ifp e1, ifp (List.mem_cons_of_mem _ e1)]
    · rw [ifn e1]
      by_cases e2 : i = a
      · rw [e2, ifp List.mem_cons_self, u.val k hk]; exact BitVec.xor_self
      · rw [u.other _ (lreg_ne hi ha e2) k hk, ifn (fun h => (List.mem_cons.mp h).elim e2 e1)]

/-- The mask of place `k`. -/
def sd (k : Nat) : Nat := if k = 0 then 4 else k

omit hp in
theorem sd_ne (k : Nat) : sd k ≠ 0 := by unfold sd; split <;> omega_arith

omit hp in
theorem sd_mask {k : Nat} (hk : k < 4) : sd k ≠ 0 ∧ sd k ≠ 9 := ⟨sd_ne k, by unfold sd; split <;> omega_using [hk]⟩

omit hp in
theorem fr_sc {M M' : Mem} (h : Frame [cR σ] M M') {a : Nat} (ha : a + 8 ≤ 4648) (v : BitVec 64) : Frame [cR σ] M (M'.writeW (sc σ a) v) :=
  h.writeW (List.mem_singleton_self _) v (Offset.contains_base _ ha (by omega_using [ha]))

omit hp in
/-- The counters, of masks 1 to 4. -/
theorem ctrs_ok {s : State} (h8 : s.gpr .r8 = σ.gpr .r8) (h7 : s.gpr .rdi = σ.gpr .rdi) (hm : s.mem = σ.mem) (hw : ∀ a, a + 8 ≤ 4648 → InRegions s.wr (sc σ a) 8)
    (hr : InRegions (s.rd ++ s.wr) (σ.gpr .rdi + BitVec.ofNat 64 64) 8) : WP isa (.block ctrs) s fun t => (Keep [.rax] s t ∧ Frame [cR σ] σ.mem t.mem ∧
      ∀ k < 4, t.mem.readW (sc σ (8 * k)) 64 = BitVec.ofNat 64 (kapOf σ + (sd k - 1) + 0x1f0000)) ∧ ∀ r k, qz t r k = qz s r k := by
  have ea : ∀ {t : State} {a : Nat}, t.gpr .r8 = σ.gpr .r8 → t.ea (at_ .r8 a) = sc σ a := fun e => by rw [ea_at, e]
  have hv : ∀ n, BitVec.ofNat 64 (kapOf σ + n + 0x1f0000) + (1 : BitVec 32).signExtend 64 = BitVec.ofNat 64 (kapOf σ + (n + 1) + 0x1f0000) := fun n => by
    rw [show (1 : BitVec 32).signExtend 64 = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]; exact congrArg _ (by omega_using [])
  unfold ctrs
  refine wp_movmQ (a := σ.gpr .rdi + BitVec.ofNat 64 64) (by rw [ea_at, h7]) hr fun s₁ u₁ q₁ => wp_addiQ fun s₂ u₂ q₂ => ?_
  replace q₂ : ∀ r k, qz s₂ r k = qz s r k := fun r k => (q₂ r k).trans (q₁ r k)
  have k₂ : Keep [.rax] s s₂ := ⟨fun r hr => by have hr : r ≠ .rax := by simpa using hr
                                                rw [u₂.other r hr, u₁.other r hr], u₂.rd.trans u₁.rd, u₂.wr.trans u₁.wr⟩
  have v₂ : s₂.gpr .rax = BitVec.ofNat 64 (kapOf σ + 0 + 0x1f0000) := by
    rw [u₂.gpr, u₁.gpr, hm, show (0x1f0000 : BitVec 32).signExtend 64 = BitVec.ofNat 64 0x1f0000 from rfl, BitVec.ofNat_add,
      Nat.add_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have m₂ := (u₂.mem.trans u₁.mem).trans hm
  clear u₁ u₂ q₁
  -- A store and the next counter.
  have stp : ∀ {t : State} {a n : Nat} {is : List Instr} {P : State → Prop}, Keep [.rax] s t → a + 8 ≤ 4648 → t.gpr .rax = BitVec.ofNat 64 (kapOf σ + n + 0x1f0000) →
      (∀ t', Keep [.rax] s t' → t'.mem = t.mem.writeW (sc σ a) (BitVec.ofNat 64 (kapOf σ + n + 0x1f0000)) → t'.gpr .rax = BitVec.ofNat 64 (kapOf σ + (n + 1) + 0x1f0000) → (∀ r k, qz t' r k = qz t r k) → WP isa (.block is) t' P) →
      WP isa (.block (.store (at_ .r8 a) .rax :: .alu .add .rax (.imm 1) :: is)) t P := fun {t a n is P} k ha v kont =>
    wp_storeQ (ea ((k.gpr (by decide)).trans h8)) (by rw [k.2.2]; exact hw _ ha) fun t₁ g₁ m₁ r₁ w₁ q₁ => wp_addiQ fun t₂ u₂ q₂ => kont t₂
      ⟨fun r hr => by have hr' : r ≠ .rax := by simpa using hr
                      rw [u₂.other r hr', g₁, k.gpr hr], (u₂.rd.trans r₁).trans k.2.1, (u₂.wr.trans w₁).trans k.2.2⟩ (by rw [u₂.mem, m₁, v]) (by rw [u₂.gpr, g₁, v, hv]) fun r k => (q₂ r k).trans (q₁ r k)
  refine stp (n := 0) k₂ (by decide) v₂ fun s₃ k₃ m₃ v₃ q₃ => stp (n := 1) k₃ (by decide) v₃ fun s₄ k₄ m₄ v₄ q₄ => stp (n := 2) k₄ (by decide) v₄ fun s₅ k₅ m₅ v₅ q₅ => ?_
  refine wp_storeQ (a := sc σ 0) (ea ((k₅.gpr (by decide)).trans h8)) (by rw [k₅.2.2]; exact hw _ (by decide)) fun s₆ g₆ m₆ r₆ w₆ q₆ => wp_nil
    ⟨⟨⟨fun r hr => by rw [g₆, k₅.gpr hr], r₆.trans k₅.2.1, w₆.trans k₅.2.2⟩, ?_, fun k hk => ?_⟩, fun r k => (q₆ r k).trans ((q₅ r k).trans ((q₄ r k).trans ((q₃ r k).trans (q₂ r k))))⟩
  all_goals rw [m₆, m₅, m₄, m₃, m₂, v₅]
  · exact fr_sc (fr_sc (fr_sc (fr_sc (Frame.refl _ _) (by decide) _) (by decide) _) (by decide) _) (by decide) _
  · rcases (by omega_using [hk] : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;>
      simp (disch := omega_using []) only [Mem.readW_writeW_self64, VG.Proof.MlDsa.X86_64.Sample.Wide.sc_off, Nat.reduceMul, Nat.mul_zero] <;> rfl

theorem seeds_ok : WP isa (.block seeds) σ fun s => Keep [.rax] σ s ∧ Frame [cR σ] σ.mem s.mem ∧ Rg (fun k => V σ (sd k, 0)) s := by
  have hκ := hp.2.2.1
  have hw : ∀ a, a + 8 ≤ 4648 → InRegions σ.wr (sc σ a) 8 := fun a h => in_c hp h
  have hin : ∀ a, a + 8 ≤ 72 → InRegions (σ.rd ++ σ.wr) (σ.gpr .rdi + BitVec.ofNat 64 a) 8 := fun a h =>
    ⟨rhoR σ, by rw [hp.1]; simp, VG.Proof.MlDsa.X86_64.Sample.Ahead.in_rho h⟩
  unfold seeds
  rw [WP.block_append_iff]
  refine WP.mono (wp_range_map (fun n (t : State) => Same σ t ∧ ∀ i < n, ∀ k < 4, qz t (lreg i) k = σ.mem.readW (σ.gpr .rdi + BitVec.ofNat 64 (8 * i)) 64)
    (fun i t hi ⟨e, r⟩ => wp_ebc (a := σ.gpr .rdi + BitVec.ofNat 64 (8 * i)) (by rw [ea_at, e.gpr]) (by rw [e.rd, e.wr]; exact hin _ (by omega_using [hi])) fun t' u =>
      wp_nil ⟨e.trans u.same, fun j hj k hk => ?_⟩) σ ⟨Same.refl _, fun _ h => absurd h (Nat.not_lt_zero _)⟩) fun s₁ ⟨e₁, r₁⟩ => ?_
  · by_cases ej : j = i
    · rw [ej, u.val k hk, e.mem]
    · rw [u.other _ (lreg_ne (by omega_using [hi, hj]) (by omega_using [hi]) ej) k hk]; exact r j (by omega_using [hj, ej]) k hk
  rw [WP.block_append_iff]
  refine WP.mono (ctrs_ok (congrFun e₁.gpr _) (congrFun e₁.gpr _) e₁.mem (by rw [e₁.wr]; exact hw) (by rw [e₁.rd, e₁.wr]; exact hin 64 (by decide))) fun s₂ ⟨⟨k₂, f₂, c₂⟩, q₂⟩ => ?_
  have h8 : s₂.gpr .r8 = σ.gpr .r8 := (k₂.gpr (by decide)).trans (congrFun e₁.gpr _)
  have w₂ : s₂.wr = σ.wr := k₂.2.2.trans e₁.wr
  refine wp_evld (a := sc σ 0) (by rw [ea_at, h8]) (by rw [w₂]; exact Proof.Sha3.X86_64.X4.in_append (in_c hp (by decide))) fun s₃ u₃ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (Q := fun t : State => (Keep [.rax] s₃ t ∧ t.mem = s₃.mem.writeW (sc σ 0) (0x8000000000000000 : BitVec 64)) ∧ ∀ r k, qz t r k = qz s₃ r k)
    (wp_movi64Q fun t₁ u q => wp_storeQ (a := sc σ 0) (by rw [ea_at, u.other _ (by decide), u₃.gpr, h8]) (by rw [u.wr, u₃.wr, w₂]; exact hw _ (by decide)) fun t₂ g m r w q' => wp_nil
      ⟨⟨⟨fun r' hr => by rw [g]; exact u.other r' (by simpa using hr), r.trans u.rd, w.trans u.wr⟩, by rw [m, u.mem, u.gpr]⟩, fun r k => (q' r k).trans (q r k)⟩) fun s₄ ⟨⟨k₄, m₄⟩, q₄⟩ => ?_
  refine wp_ebc (a := sc σ 0) (by rw [ea_at, k₄.gpr (by decide), u₃.gpr, h8]) (by
    rw [k₄.2.2, u₃.wr, w₂]
    obtain ⟨r, hr, hc⟩ := hw 0 (by decide)
    exact ⟨r, List.mem_append_right _ hr, hc⟩) fun s₅ u₅ => ?_
  refine WP.mono (clear_ok _ s₅ (by decide)) fun s₆ ⟨e₆, r₆⟩ => ⟨?_, ?_, fun i hi k hk => ?_⟩
  · exact ((((show Keep [] σ s₁ from ⟨fun _ _ => congrFun e₁.gpr _, e₁.rd, e₁.wr⟩).trans k₂).trans (keep_upd u₃)).trans k₄ |>.trans (keep_upd u₅) |>.trans
      (show Keep [] s₅ s₆ from ⟨fun _ _ => congrFun e₆.gpr _, e₆.rd, e₆.wr⟩)).mono (by decide)
  · rw [e₆.mem, u₅.mem, m₄, u₃.mem]
    exact fr_sc f₂ (by decide) _
  · show _ = (V σ (sd k, 0))[i]!
    rw [V_seed (sd_mask hk), r₆ i hi k hk]
    by_cases e : i ∈ [9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24]
    · rw [ifp e]
      exact (Lanes.T_zero hi ((by decide : ∀ i ∈ [9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24], 9 ≤ i) i e)
        ((by decide : ∀ i ∈ [9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24], i ≠ 16) i e)).symm
    · rw [ifn e]
      by_cases e16 : i = 16
      · subst e16
        rw [u₅.val k hk, m₄, Mem.readW_writeW_self64, Lanes.T_last (sd_ne k)]
      · rw [u₅.other _ (lreg_ne hi (by decide) e16) k hk, q₄]
        by_cases e8 : i = 8
        · subst e8
          rw [u₃.val k hk, Offset.add_add, Nat.zero_add]
          have := Lanes.T_ctr (σ := σ) hκ (k := sd k - 1) (by unfold sd; split <;> omega_using [hk])
          rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (sd_ne k))] at this
          rw [this]; exact c₂ k hk
        · have h8 : i < 8 := (by decide : ∀ i < 25, i ∉ [9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24] → i ≠ 16 → i ≠ 8 → i < 8) i hi e e16 e8
          rw [u₃.other _ (lreg_ne hi (by decide) e8) k hk, q₂, r₁ i h8 k hk, Lanes.T_rho h8 (sd_ne k)]
end

/-! ## The function -/

/-- Before the first permutation, with place 0's outputs from block `b` on. -/
def g0 (b : Nat) : Gh := ⟨fun k => (sd k, 0), fun k => if k = 0 then b else 5 * k, 0, [], [], false⟩

theorem ptrs_ok {b : Nat} (hb : b < 48) {s : State} (k : Keep [.rax] σ s) (f : Frame [cR σ] σ.mem s.mem) (r : Rg (fun k => V σ (sd k, 0)) s) :
    WP isa (.block (ptrs b)) s (J σ (g0 b)) := by
  refine WP.mono (wp_scal (by rfl) (by rfl) (WP.keep [.rdi, .rsi, .r9, .r10, .r11] (Q := fun t => t.mem = s.mem ∧ t.gpr .r11 = s.gpr .rsi ∧
      t.gpr .rdi = s.gpr .rdx + (BitVec.ofNat 32 (136 * b)).signExtend 64 ∧ t.gpr .r9 = s.gpr .rdx + BitVec.ofNat 64 680 ∧ t.gpr .r10 = s.gpr .rdx + BitVec.ofNat 64 1360 ∧
      t.gpr .rsi = s.gpr .rdx + BitVec.ofNat 64 2040) (by unfold ptrs; xrun; exact ⟨rfl, rfl, rfl⟩) (by rfl))) fun t ⟨⟨⟨m, e11, e0, e1, e2, e3⟩, kt⟩, q⟩ => ?_
  rw [sx_ofNat (by omega_using [hb])] at e0
  have hd := k.gpr (r := .rdx) (by decide)
  refine ⟨⟨(k.trans kt).mono (by decide), fun j hj => ?_, by rw [e11, k.gpr (by decide)]; exact (BitVec.add_zero _).symm, fun _ h => absurd h List.not_mem_nil,
    fun _ h => absurd h List.not_mem_nil, by rw [m]; exact f.sub fun r hr => ⟨cR σ, by simp, by rw [List.mem_singleton.mp hr]; exact fun _ h => h⟩, fun h => nomatch h⟩, fun i hi j hj => (q _ _).trans (r i hi j hj)⟩
  rcases (by omega_using [hj] : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
  · rw [← hd]; exact e0
  · rw [← hd]; exact e1
  · rw [← hd]; exact e2
  · rw [← hd]; exact e3

/-- What the inlined code does, for `n` masks. -/
structure Fin (n : Nat) (σ t : State) : Prop where
  keep : Keep regs σ t
  fr : Frame [oR σ, sR σ, cR σ, kR σ] σ.mem t.mem
  out : ∀ k < n, ∀ p < 680, t.mem (σ.gpr .rdx + BitVec.ofNat 64 (680 * (k + 1) + p)) = sByte (B σ (k + 1)) p
  st : σ.gpr .r9 ≠ 0 → stateAt t.mem (σ.gpr .rcx) = Spec.Sha3.absorb 136 (msgs σ)

/-- All of the outputs of `n` masks. -/
abbrev Gh.Full (g : Gh) (n : Nat) : Prop := ∀ k < n, k < 8 ∧ ∀ i < 5, (5 * (k + 1) + i, (k + 1, i)) ∈ g.out

theorem absorb_msgs : Spec.Sha3.absorb 136 (msgs σ) = absorbN 136 (msgs σ) 7 := by rw [absorb_eq, VG.Proof.Sha3.bytesAt_length]

/-- The end. -/
theorem J.fin {n : Nat} {s : State} (h : J σ g s) (hg : g.Full n) (hs : g.sv = true ∨ σ.gpr .r9 = 0) : Fin n σ s := by
  refine ⟨h.1.keep, h.1.fr, fun k hk p hp' => ?_, fun h9 => ?_⟩
  · obtain ⟨h8, hg⟩ := hg k hk
    have := h.1.out _ (hg (p / 136) (by omega_using [hp'])) ⟨Nat.succ_ne_zero _, show k + 1 ≠ 9 by omega_using [h8]⟩ (p % 136) (Nat.mod_lt _ (by decide))
    rw [Nat.div_add_mod, show 136 * (5 * (k + 1) + p / 136) + p % 136 = 680 * (k + 1) + p by omega_using []] at this
    exact this
  · rw [absorb_msgs]; exact h.1.sv (hs.resolve_right h9)

section
variable {m : Nat} (hp : (aheadL 7 m).pre σ)
include hp

/-- The message's state saved. -/
def Gh.save (g : Gh) : Gh := { g with sv := true }

theorem save_ok (hg : g.l 0 = (0, 7) ∧ (∀ e ∈ g.out, e.1 < 48) ∧ ∀ e ∈ g.pk, e.1 ≤ 3800) {s : State} (h : J σ g s) : WP isa (.block (saveK .rcx)) s (J σ g.save) := by
  have hb := h.1
  have hsc : (sR σ).Disjoint (cR σ) := hp.2.2.2.2.2.2.2.2
  have hso : (oR σ).Disjoint (sR σ) := hp.2.2.2.2.2.2.2.1
  obtain ⟨hg0, hg1⟩ := hg
  have ha : ∀ i < 25, InRegions s.wr (σ.gpr .rcx + BitVec.ofNat 64 (8 * i)) 8 := fun i hi => by
    rw [hb.keep.2.2, hp.2.1]; exact ⟨sR σ, by simp, Offset.contains_base _ (by omega_using [hi]) (by omega_using [hi])⟩
  refine WP.mono ((saveK_regs (F := fun k i => qz s (lreg i) k) (fun _ _ _ _ => rfl) (hb.keep.gpr (by decide)) ha)) fun t u =>
    ⟨⟨(hb.keep.trans u.keep).mono (by decide), fun k hk => (u.keep.gpr (by simp)).trans (hb.ptr k hk), (u.keep.gpr (by simp)).trans hb.r11, fun e he i hi => ?_, fun e he h0 r hr => ?_,
      hb.fr.trans (u.fr.sub fun r hr => ⟨sR σ, by simp, by rw [List.mem_singleton.mp hr]; exact fun _ h => h⟩), fun _ => ?_⟩, fun i hi k hk => (u.regs i hi k (Nat.lt_trans hk (by decide))).trans (h.2 i hi k hk)⟩
  · rw [u.fr.readW (pk_contains (hg1.2 e he) hi) (fun r hr => by rw [List.mem_singleton.mp hr]; exact hsc.symm) (by decide)]
    exact hb.pk e he i hi
  · have hl := hg1.1 e he
    have := u.fr.bytes (R := ⟨σ.gpr .rdx + BitVec.ofNat 64 (136 * e.1 + r), 1⟩) (fun r' hr' => by
        rw [List.mem_singleton.mp hr']; exact hso.sub_left (Offset.sub_base _ (by omega_using [hl, hr]))) (show 1 ≤ 2 ^ 64 by decide) (i := 0) (show 0 < 1 by decide)
    rw [BitVec.add_zero] at this
    rw [this]
    exact hb.out e he h0 r hr
  · refine Vector.ext fun i hi => ?_
    rw [stateAt, Vector.getElem_ofFn, u.row i hi, h.reg hi (by decide), hg0, V, ifp rfl, getElem!_eq _ hi]

theorem hash_ok {s : State} (k : Keep [.rax] σ s) (f : Frame [cR σ] σ.mem s.mem) (r : Rg (fun k => V σ (sd k, 0)) s) : WP isa withHash.inline s (Fin 4 σ) := by
  simp only [withHash, times, Code.inline]
  refine WP.seq (WP.mono (ptrs_ok (by decide) k f r) fun s₁ h => ?_)
  refine WP.seq (WP.mono (parkAt_ok hp (by decide) h) fun s₂ h => ?_)
  refine WP.seq (WP.mono (zero0_ok (by decide) h) fun s₃ h => ?_)
  refine WP.seq (WP.mono (step_ok hp (by decide) (by decide) h) fun s₄ h => ?_)
  refine WP.seq (WP.mono (parkAt_ok hp (by decide) h) fun s₅ h => ?_)
  refine WP.seq (WP.mono (pullAt_ok hp (4, 0) (by decide) h) fun s₆ h => ?_)
  refine WP.seq (WP.mono (WP.seq (WP.mono (step_ok hp (by decide) (by decide) h) fun s₇ h => step_ok hp (by decide) (by decide) h)) fun s₈ h => ?_)
  refine WP.seq (WP.mono (parkAt_ok hp (by decide) h) fun s₉ h => ?_)
  refine WP.seq (WP.mono (pullAt_ok hp (3, 1) (by decide) h) fun s₁₀ h => ?_)
  refine WP.seq (WP.mono (WP.seq (WP.mono (step_ok hp (by decide) (by decide) h) fun s₁₁ h => step_ok hp (by decide) (by decide) h)) fun s₁₂ h => ?_)
  refine WP.seq (WP.mono (pullAt_ok hp (2, 3) (by decide) h) fun s₁₃ h => ?_)
  refine WP.seq (WP.mono (WP.seq (WP.mono (step_ok hp (by decide) (by decide) h) fun s₁₄ h => step_ok hp (by decide) (by decide) h)) fun s₁₅ h => ?_)
  exact WP.mono (save_ok hp (by decide) h) fun s₁₆ h => h.fin (by decide) (.inl rfl)

theorem nohash_ok (h9 : σ.gpr .r9 = 0) {s : State} (k : Keep [.rax] σ s) (f : Frame [cR σ] σ.mem s.mem) (r : Rg (fun k => V σ (sd k, 0)) s) :
    WP isa (Code.seq (.block (ptrs 20)) (times 5 permute4C)).inline s (Fin 4 σ) := by
  simp only [times, permute4C, Code.inline]
  refine WP.seq (WP.mono (ptrs_ok (by decide) k f r) fun s₁ h => ?_)
  refine WP.seq (WP.mono (perm_ok hp (by decide) (by decide) h) fun s₂ h => ?_)
  refine WP.seq (WP.mono (perm_ok hp (by decide) (by decide) h) fun s₃ h => ?_)
  refine WP.seq (WP.mono (perm_ok hp (by decide) (by decide) h) fun s₄ h => ?_)
  refine WP.seq (WP.mono (perm_ok hp (by decide) (by decide) h) fun s₅ h => ?_)
  exact WP.mono (perm_ok hp (by decide) (by decide) h) fun s₆ h => h.fin (by decide) (.inr h9)

theorem inline_ok : WP isa masksRegs.inline σ (Fin 4 σ) := by
  simp only [masksRegs, Code.inline]
  refine WP.seq ?_
  rw [WP.block_append_iff]
  refine WP.mono (seeds_ok hp) fun s ⟨k, f, r⟩ => WP.mono (wp_scal (by rfl) (by rfl) (Q := fun t : State => t.gpr = s.gpr ∧ t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr ∧
      t.zf = some (s.gpr .r9 &&& s.gpr .r9 == 0)) (wp_test fun t g m r w z => wp_nil ⟨g, m, r, w, z⟩)) fun t ⟨⟨g, m, r', w, z⟩, q⟩ => ?_
  have k' : Keep [.rax] σ t := ⟨fun r hr => (congrFun g r).trans (k.gpr hr), r'.trans k.2.1, w.trans k.2.2⟩
  have f' : Frame [cR σ] σ.mem t.mem := by rw [m]; exact f
  have r'' : Rg (fun k => V σ (sd k, 0)) t := fun i hi k hk => (q _ _).trans (r i hi k hk)
  have hz : isa.eval .ne t = some !(σ.gpr .r9 == 0) := by
    show t.zf.map _ = _
    rw [z, BitVec.and_self, k.gpr (by decide)]; rfl
  refine WP.seq (WP.mono (WP.ite _ hz (fun _ => hash_ok hp k' f' r'') fun hb => nohash_ok hp (eq_of_beq (by simpa only [Bool.not_eq_false'] using hb)) k' f' r'') fun t' h => ?_)
  exact WP.mono (vz_ok t') fun t'' ⟨m, k⟩ => ⟨(h.keep.trans k).mono (by decide), by rw [m]; exact h.fr, by rw [m]; exact h.out, by rw [m]; exact h.st⟩

/-- `of_inline`, for code that leaves `Fin`. -/
theorem fin_ok {n : Nat} (hn : n < 7) {c : Prog isa} (hc : c.InlineOk = true) {s : State} (hs : s.gpr .rsp = σ.gpr .rsp ∧ s.rd = σ.rd ∧ s.wr = σ.wr) {Q : State → Prop}
    (h : WP isa c.inline s fun t => Fin n σ t ∧ Q t) :
    WP isa c s fun t => Fin n σ t ∧ ∃ b, Q b ∧ Frame [hole (σ.gpr .rsp)] b.mem t.mem := by
  have hh : ∀ r ∈ [oR σ, sR σ, cR σ], (hole (σ.gpr .rsp)).Disjoint r := fun r hr => (dis hp hr).2.2.2.sub_left (sub_b8 _)
  rw [← hs.1]
  refine WP.mono (WP.of_inline hc (fun r hr => ?_) h) fun t ⟨b, hv, u, e, _, h, q⟩ => ?_
  · rw [hs.1]
    rw [hs.2.1, hs.2.2, hp.1, hp.2.1] at hr
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact hp.2.2.2.2.1.sub_right (sub_b8 _)
    · exact hp.2.2.2.2.2.1.sub_right (sub_b8 _)
    · exact (hh _ (by simp)).symm
    · exact (hh _ (by simp)).symm
    · exact (hh _ (by simp)).symm
  have fh : Frame [hole (s.gpr .rsp)] b.mem t.mem := fun x hx => by rw [e]; exact State.patch_mem (u := u) (hx _ (List.mem_singleton_self _))
  refine ⟨⟨⟨fun r hr => ?_, ?_, ?_⟩, h.fr.trans (fh.sub fun r hr => ⟨kR σ, by simp, by rw [List.mem_singleton.mp hr, hs.1]; exact sub_b8 _⟩), fun k hk p hp' => ?_, fun h0 => ?_⟩, b, q, fh⟩
  · rw [e]; exact h.keep.gpr hr
  · rw [e]; exact h.keep.2.1
  · rw [e]; exact h.keep.2.2
  · rw [hs.1] at fh
    have := fh.bytes (R := ⟨σ.gpr .rdx + BitVec.ofNat 64 (680 * (k + 1) + p), 1⟩) (fun r hr => by
      rw [List.mem_singleton.mp hr]; exact (hh (oR σ) (by simp)).symm.sub_left (Offset.sub_base _ (by omega_using [hk, hn, hp']))) (show 1 ≤ 2 ^ 64 by decide) (i := 0) (show 0 < 1 by decide)
    rw [BitVec.add_zero] at this
    rw [this]
    exact h.out k hk p hp'
  · rw [hs.1] at fh
    rw [stateAt_frame fh fun r hr => by rw [List.mem_singleton.mp hr]; exact (hh _ (by simp)).symm]
    exact h.st h0

omit hp in
theorem Fin.res {n : Nat} {t : State} (h : Fin n σ t) (hm : m ≤ n) : Res 7 m σ t :=
  ⟨⟨fun k hk p hp' => by rw [h.out k (Nat.lt_of_lt_of_le hk hm) p hp', B, Nat.add_sub_cancel], h.st⟩,
    h.keep.mono (by decide), h.fr⟩

theorem masksRegs_ok (hm : m ≤ 4) : WP isa masksRegs σ (Res 7 m σ) :=
  WP.mono (fin_ok hp (by decide) (by lit_decide) ⟨rfl, rfl, rfl⟩ (Q := fun _ => True) (WP.mono (inline_ok hp) fun _ h => ⟨h, trivial⟩)) fun _ h => h.1.res hm

end

theorem verified : Verified X86_64.target masksRegs (aheadL 7 4) :=
  ⟨fun σ hp => by
      obtain ⟨t, s', he, h⟩ := masksRegs_ok hp (by decide)
      exact ⟨t, s', he, abiPreserved_of_exec (by lit_decide) he (h.gpr hp), h.post⟩,
    VG.Taint.constantTime (A := X86_64.taint) _ Lanes.agree (by taint_decide), Lanes.sat (.inl rfl) _⟩

/-! ## `vg_mldsa_masks_ahead5` -/

section
variable {m : Nat} (hp : (aheadL 7 m).pre σ)
include hp

/-- After the eight states' permutation. -/
def g5 : Gh := ⟨fun k => (k, 1), fun k => if k = 0 then 30 else 5 * k + 1, 1,
  (List.range 8).map fun k => (800 * (k / 4) + 8 * (k % 4), (k, 1)), (List.range 5).map fun k => (5 * (k + 1), (k + 1, 0)), false⟩

omit hp in
theorem X_V {k : Nat} (hk : k < 8) : X σ 1 k = V σ (k, 1) := by
  rw [X, V]
  by_cases e : k = 0
  · rw [ifp e, ifp e, msgs, show (952 : Nat) = 680 + 272 from rfl, VG.Proof.MlKem.bytesAt_add, VG.Proof.Sha3.absorbN_append _ (by rw [VG.Proof.Sha3.bytesAt_length]; exact (by decide : 136 * 1 ≤ 680))]
  · rw [ifn e, ifn e, ifn (show k ≠ 9 by omega_using [hk])]

theorem enter_ok {s : State} (h : Mid1 .rdx 1 σ s) : WP isa (.block (epi5 ++ (ptrs5 ++ load0))) s (J σ g5) := by
  have hin : ∀ a, a + 8 ≤ 4648 → InRegions (s.rd ++ s.wr) (sc σ a) 8 := fun a ha => by
    rw [h.mid.rd, h.mid.wr]
    obtain ⟨r, hr, hc⟩ := in_c hp (a := a) (n := 8) ha
    exact ⟨r, List.mem_append_right _ hr, hc⟩
  rw [WP.block_append_iff, show epi5 = [.mov .r8 (.reg .rbx), .mov .rcx (.reg .r12), .mov .rsi (.reg .r13), .mov .rdx (.reg .r14), .mov .rbx (.mem (Impl.MlKem.X86_64.at_ .r8 2368)),
    .mov .r12 (.mem (Impl.MlKem.X86_64.at_ .r8 2376)), .mov .r13 (.mem (Impl.MlKem.X86_64.at_ .r8 2384)), .mov .r14 (.mem (Impl.MlKem.X86_64.at_ .r8 2392))] from rfl]
  refine WP.mono (WP.keep [.r8, .rcx, .rsi, .rdx, .rbx, .r12, .r13, .r14] (Q := fun s' => s'.mem = s.mem ∧ s'.gpr .r8 = σ.gpr .r8 ∧ s'.gpr .rcx = σ.gpr .rcx ∧ s'.gpr .rsi = σ.gpr .rsi ∧ s'.gpr .rdx = σ.gpr .rdx ∧
      s'.gpr .rbx = s.mem.readW (sc σ 2368) 64 ∧ s'.gpr .r12 = s.mem.readW (sc σ 2376) 64 ∧ s'.gpr .r13 = s.mem.readW (sc σ 2384) 64 ∧ s'.gpr .r14 = s.mem.readW (sc σ 2392) 64)
    (by xrun [hin 2368 (by decide), hin 2376 (by decide), hin 2384 (by decide), hin 2392 (by decide), h.mid.rbx, h.mid.r12, h.mid.r13, h.mid.r14]) (by decide)) fun s₁ ⟨⟨m₁, h8, hcx, hsi, hdx, hbx, h12, h13, h14⟩, k₁⟩ => ?_
  have K₁ : Keep regs σ s₁ := ⟨fun r hr => by
    cases r
    all_goals first
      | exact absurd (by decide) hr
      | exact h8
      | exact hcx
      | exact hbx.trans (h.mid.sv 0 (by decide))
      | exact h12.trans (h.mid.sv 1 (by decide))
      | exact h13.trans (h.mid.sv 2 (by decide))
      | exact h14.trans (h.mid.sv 3 (by decide))
      | exact (k₁.gpr (by decide)).trans (h.mid.same _ (by simp)), k₁.2.1.trans h.mid.rd, k₁.2.2.trans h.mid.wr⟩
  rw [WP.block_append_iff]
  refine WP.mono (WP.keep [.rdi, .rsi, .r9, .r10, .r11] (Q := fun t => t.mem = s₁.mem ∧ t.gpr .r11 = σ.gpr .rsi + BitVec.ofNat 64 136 ∧
      t.gpr .rdi = σ.gpr .rdx + BitVec.ofNat 64 4080 ∧ t.gpr .r9 = σ.gpr .rdx + BitVec.ofNat 64 816 ∧ t.gpr .r10 = σ.gpr .rdx + BitVec.ofNat 64 1496 ∧
      t.gpr .rsi = σ.gpr .rdx + BitVec.ofNat 64 2176) (by unfold ptrs5; xrun [hsi, hdx]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩) (by rfl)) fun s₂ ⟨⟨m₂, e11, e0, e1, e2, e3⟩, k₂⟩ => ?_
  have K₂ : Keep regs σ s₂ := (K₁.trans k₂).mono (by decide)
  replace m₂ := m₂.trans m₁
  refine WP.mono (wp_range_map (fun n (t : State) => Same s₂ t ∧ ∀ i < n, ∀ k < 4, qz t (lreg i) k = (V σ (k, 1))[i]!)
    (fun i t hi ⟨e, r⟩ => wp_evld (a := sc σ (32 * i)) (by rw [ea_at, e.gpr, K₂.gpr (by decide)]) (by
        rw [e.rd, e.wr, K₂.2.1, K₂.2.2]; exact Proof.Sha3.X86_64.X4.in_append (in_c hp (by omega_using [hi]))) fun t' u =>
      wp_nil ⟨e.trans u.same, fun j hj k hk => ?_⟩) s₂ ⟨Same.refl _, fun _ h => absurd h (Nat.not_lt_zero _)⟩) fun t ⟨e, r⟩ =>
    ⟨⟨(K₂.trans (rs' := []) ⟨fun _ _ => congrFun e.gpr _, e.rd, e.wr⟩).mono (by simp), fun k hk => ?_, ?_, fun e' he i hi => ?_, fun e' he _ r hr => ?_, by rw [e.mem, m₂]; exact h.mid.frame, fun h => nomatch h⟩, r⟩
  · by_cases ej : j = i
    · subst ej
      have := h.lanes k (Nat.lt_trans hk (by decide)) j hi
      rw [show 800 * (k / 4) + (32 * j + 8 * (k % 4)) = 32 * j + 8 * k by omega_using [hk], X_V (Nat.lt_trans hk (by decide))] at this
      rw [u.val k hk, e.mem, m₂, Offset.add_add]
      exact this
    · rw [u.other _ (lreg_ne (by omega_using [hi, hj]) (by omega_using [hi]) ej) k hk]; exact r j (by omega_using [hj, ej]) k hk
  · rw [e.gpr]
    rcases (by omega_using [hk] : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
    exacts [e0, e1, e2, e3]
  · rw [e.gpr]; exact e11
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp he
    have hk := List.mem_range.mp hk
    rw [e.mem, m₂, ← X_V hk, show 800 * (k / 4) + 8 * (k % 4) + 32 * i = 800 * (k / 4) + (32 * i + 8 * (k % 4)) by omega_using []]
    exact h.lanes k hk i hi
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp he
    have hk := List.mem_range.mp hk
    have := h.out k (Nat.lt_trans hk (by decide)) r hr
    rw [e.mem, m₂]
    show s.mem (σ.gpr .rdx + BitVec.ofNat 64 (136 * (5 * (k + 1)) + r)) = sByte (B σ (k + 1)) (136 * 0 + r)
    rw [show 136 * (5 * (k + 1)) + r = 680 * (k + 1) + r by omega_using [], this, B, Nat.add_sub_cancel, Nat.mul_zero, Nat.zero_add]

/-- With the challenge in place 0, and place 1's outputs out of the way. -/
def Gh.ball (g : Gh) : Gh := { g with l := fun j => if j = 0 then (9, 0) else g.l j, p := fun j => if j = 1 then g.p j + 17 else g.p j, pk := [] }

omit hp in
theorem V_ball : V σ (9, 0) = cut (absorbN 136 (msgs σ) 7) := by rw [V, ifn (show ¬ (9 : Nat) = 0 by decide), ifp rfl]; rfl

theorem ball_ok (h0 : g.l 0 = (0, 7) ∧ ∀ e ∈ g.out, e.1 < 48) {s : State} (h : J σ g s) : WP isa (.block ball0) s (J σ g.ball) := by
  obtain ⟨hb, hr⟩ := h
  obtain ⟨h0, hout⟩ := h0
  have h8 : s.gpr .r8 = σ.gpr .r8 := hb.keep.gpr (by decide)
  have hw : ∀ a, a + 8 ≤ 4648 → InRegions s.wr (sc σ a) 8 := fun a h => by rw [hb.keep.2.2]; exact in_c hp h
  unfold ball0
  rw [WP.block_append_iff]
  refine WP.mono (Q := fun t : State => (Keep [.rax] s t ∧ t.mem = (s.mem.writeW (sc σ 0) (0x1f : BitVec 64)).writeW (sc σ 8) (0x8000000000000000 : BitVec 64)) ∧ (t.kreg .k1 = 1 ∧ ∀ i < 4, qz t (.lo .xmm10) i = 0) ∧
      ∀ i < 25, ∀ k < 4, qz t (lreg i) k = qz s (lreg i) k)
    (wp_mov32iQ fun s₁ u₁ q₁ => wp_storeQ (a := sc σ 0) (by rw [ea_at, u₁.other _ (by decide), h8]) (by rw [u₁.wr]; exact hw _ (by decide)) fun s₂ g₂ m₂ r₂ w₂ q₂ =>
      wp_movi64Q fun s₃ u₃ q₃ => wp_storeQ (a := sc σ 8) (by rw [ea_at, u₃.other _ (by decide), g₂, u₁.other _ (by decide), h8]) (by rw [u₃.wr, w₂, u₁.wr]; exact hw _ (by decide)) fun s₄ g₄ m₄ r₄ w₄ q₄ =>
        wp_mov32iQ fun s₅ u₅ q₅ => VG.X86_64.Steps.WP.cons rfl (wp_z fun s₆ u₆ e₆ => wp_nil ⟨⟨⟨fun r hr => ?_, ?_, ?_⟩, ?_⟩, ⟨?_, u₆.val⟩, fun i hi k hk => ?_⟩)) fun t ⟨⟨k₁, m₁⟩, ⟨ek, z⟩, q⟩ => ?_
  · have hr : r ≠ .rax := by simpa using hr
    rw [u₆.gpr]
    exact (u₅.other r hr).trans ((congrFun g₄ r).trans ((u₃.other r hr).trans ((congrFun g₂ r).trans (u₁.other r hr))))
  · exact u₆.rd.trans (u₅.rd.trans (r₄.trans (u₃.rd.trans (r₂.trans u₁.rd))))
  · exact u₆.wr.trans (u₅.wr.trans (w₄.trans (u₃.wr.trans (w₂.trans u₁.wr))))
  · refine u₆.mem.trans (u₅.mem.trans ?_)
    rw [m₄, u₃.mem, u₃.gpr, m₂, u₁.mem, u₁.gpr]; rfl
  · rw [e₆]
    show kmovw (s₅.gpr .rax) = 1
    rw [u₅.gpr]; decide
  · refine (u₆.other _ (lreg_tmp i hi _ (by decide)) k hk).trans (Eq.trans ?_ ((q₅ _ _).trans ((q₄ _ _).trans ((q₃ _ _).trans ((q₂ _ _).trans (q₁ _ _))))))
    cases lreg i <;> rfl
  rw [WP.block_append_iff]
  have hl : ((List.range 19).map fun i => Instr.vpblendmq (lreg (i + 6)) .k1 (lreg (i + 6)) (.lo .xmm10)) =
      ((List.range 19).map (· + 6)).map fun i => Instr.vpblendmq (lreg i) .k1 (lreg i) (.lo .xmm10) := by rw [List.map_map]; rfl
  rw [hl]
  refine WP.mono (zeros_ok ((List.range 19).map (· + 6)) t (by decide) ek (z 0 (by decide))) fun t₁ ⟨⟨⟨m₂, k₂⟩, ek₂, z₂⟩, q₂⟩ => ?_
  replace z₂ : ∀ i < 4, qz t₁ (.lo .xmm10) i = 0 := fun i hi => (z₂ i hi).trans (z i hi)
  have hc8 : t₁.gpr .r8 = σ.gpr .r8 := (k₂.gpr (by simp)).trans ((k₁.gpr (by decide)).trans h8)
  have hin : ∀ a, a + 8 ≤ 4648 → InRegions (t₁.rd ++ t₁.wr) (sc σ a) 8 := fun a ha => by
    rw [k₂.2.1, k₂.2.2, k₁.2.1, k₁.2.2, hb.keep.2.1, hb.keep.2.2]
    obtain ⟨r, hr, hc⟩ := in_c hp (a := a) (n := 8) ha
    exact ⟨r, List.mem_append_right _ hr, hc⟩
  replace m₂ := m₂.trans m₁
  have v0 : t₁.mem.readW (sc σ 0) 64 = 0x1f := by
    rw [m₂, VG.Proof.MlDsa.X86_64.Sample.Wide.sc_off (by decide) (by decide) (by decide), Mem.readW_writeW_self64]
  have v1 : t₁.mem.readW (sc σ 8) 64 = 0x8000000000000000 := by rw [m₂, Mem.readW_writeW_self64]
  refine wp_bc (c := 0) (a := sc σ 0) (by decide) ek₂ z₂ (by rw [ea_at, hc8]) (hin _ (by decide)) fun t₂ u₃ e₃ => ?_
  have z₃ : ∀ i < 4, qz t₂ (.lo .xmm10) i = 0 := fun i hi => (u₃.other _ (Ne.symm (lreg_tmp 6 (by decide) _ (by decide))) i hi).trans (z₂ i hi)
  refine wp_bc (c := 0) (a := sc σ 8) (by decide) (by rw [e₃, ek₂]; rfl) z₃ (by rw [ea_at, u₃.gpr, hc8]) (by rw [u₃.rd, u₃.wr]; exact hin _ (by decide)) fun t₃ u₄ e₄ => ?_
  refine wp_addiQ fun t₄ u₅ q₅ => wp_nil ?_
  have K : Keep ([.rax] ++ ([] ++ ([] ++ ([] ++ [Reg.r9])))) s t₄ := k₁.trans (k₂.trans ((keep_upd u₃).trans ((keep_upd u₄).trans (rs' := [.r9]) ⟨fun r hr => u₅.other r (by simpa using hr), u₅.rd, u₅.wr⟩)))
  have hm : t₄.mem = (s.mem.writeW (sc σ 0) (0x1f : BitVec 64)).writeW (sc σ 8) (0x8000000000000000 : BitVec 64) := u₅.mem.trans (u₄.mem.trans (u₃.mem.trans m₂))
  have hf : Frame [cR σ] s.mem t₄.mem := by rw [hm]; exact fr_sc (fr_sc (Frame.refl _ _) (by decide) _) (by decide) _
  refine ⟨⟨(hb.keep.trans K).mono (by decide), fun k hk => ?_, ?_, fun e he => absurd he List.not_mem_nil, fun e he h1 r hr' => ?_,
    hb.fr.trans (hf.sub fun r hr => ⟨cR σ, by simp, by rw [List.mem_singleton.mp hr]; exact fun _ h => h⟩), fun e => ?_⟩, fun i hi k hk => ?_⟩
  · show t₄.gpr (ptr k) = _ + BitVec.ofNat 64 (136 * if k = 1 then g.p k + 17 else g.p k)
    by_cases e : k = 1
    · subst e
      rw [ifp rfl, Nat.mul_add, ← Offset.add_add, ← hb.ptr 1 hk]
      refine u₅.gpr.trans (congrArg (· + _) ?_)
      rw [u₄.gpr, u₃.gpr, k₂.gpr (by simp), k₁.gpr (by decide)]; rfl
    · rw [ifn e, K.gpr ((by decide : ∀ k < 4, k ≠ 1 → ptr k ∉ ([.rax] ++ ([] ++ ([] ++ ([] ++ [Reg.r9]))) : List Reg)) k hk e)]
      exact hb.ptr k hk
  · exact (K.gpr (by decide)).trans hb.r11
  · have hl := hout e he
    have := hf.bytes (R := ⟨σ.gpr .rdx + BitVec.ofNat 64 (136 * e.1 + r), 1⟩) (fun r' hr => by
        rw [List.mem_singleton.mp hr]; exact hp.2.2.2.2.2.2.1.sub_left (Offset.sub_base _ (by omega_using [hl, hr']))) (show 1 ≤ 2 ^ 64 by decide) (i := 0) (show 0 < 1 by decide)
    rw [BitVec.add_zero] at this
    rw [this]
    exact hb.out e he h1 r hr'
  · rw [stateAt_frame hf fun r hr => by rw [List.mem_singleton.mp hr]; exact hp.2.2.2.2.2.2.2.2]
    exact hb.sv e
  · show _ = (V σ (if k = 0 then (9, 0) else g.l k))[i]!
    have q6 : ∀ i < 25, i ≠ 6 → i ≠ 16 → ∀ k < 4, qz t₄ (lreg i) k = qz t₁ (lreg i) k := fun i hi h6 h16 k hk =>
      (q₅ _ _).trans ((u₄.other _ (lreg_ne hi (by decide) h16) k hk).trans (u₃.other _ (lreg_ne hi (by decide) h6) k hk))
    by_cases e6 : i = 6
    · subst e6
      rw [q₅, u₄.other _ (lreg_ne (by decide) (by decide) (by decide)) k hk, u₃.val k hk]
      by_cases e : k = 0
      · rw [ifp e, ifp e, V_ball, cut_get _ (by decide), v0]; rfl
      · rw [ifn e, ifn e, q₂ 6 hi k hk, ifn (fun h => e h.1), q 6 hi k hk]; exact hr 6 hi k hk
    by_cases e16 : i = 16
    · subst e16
      rw [q₅, u₄.val k hk]
      by_cases e : k = 0
      · rw [ifp e, ifp e, V_ball, cut_get _ (by decide), u₃.mem, v1]; rfl
      · rw [ifn e, ifn e, u₃.other _ (lreg_ne (by decide) (by decide) (by decide)) k hk, q₂ 16 hi k hk, ifn (fun h => e h.1), q 16 hi k hk]; exact hr 16 hi k hk
    rw [q6 i hi e6 e16 k hk, q₂ i hi k hk, q i hi k hk]
    by_cases e : k = 0
    · subst e
      rw [ifp rfl, V_ball, cut_get _ hi]
      by_cases hl : i < 6
      · rw [ifp hl, ifn (fun h => by obtain ⟨j, _, e⟩ := List.mem_map.mp h.2; omega_using [hl, e]), hr i hi 0 hk]
        show (V σ (g.l 0))[i]! = _
        rw [h0, V, ifp rfl]
      · rw [ifn hl, ifn e6, ifn e16, ifp ⟨rfl, List.mem_map.mpr ⟨i - 6, List.mem_range.mpr (by omega_using [hi]), Nat.sub_add_cancel (Nat.le_of_not_lt hl)⟩⟩]
    · rw [ifn e, ifn (fun h => e h.1)]; exact hr i hi k hk

/-- The challenge's state, after the masks. -/
def Ball (σ t : State) : Prop := stateAt t.mem (σ.gpr .rdx + BitVec.ofNat 64 4080) = V σ (9, 1)

theorem last_ok {n : Nat} (hn : n ≤ 5) (hg : g.l 0 = (9, 1) ∧ g.p 0 = 37 ∧ g.sv = true ∧ g.Full n) {s : State} (h : J σ g s) :
    WP isa (.block ((.alu .sub .rdi (.imm 952) :: saveK .rdi) ++ ([.vop .vzeroupper] : List Instr))) s fun t => Fin n σ t ∧ Ball σ t := by
  obtain ⟨hl, hq, hsv, hf⟩ := hg
  have hfin := h.fin hf (.inl hsv)
  rw [WP.block_append_iff]
  refine wp_subiQ fun s₁ u₁ q₁ => ?_
  have e7 : s₁.gpr .rdi = σ.gpr .rdx + BitVec.ofNat 64 4080 := by
    rw [u₁.gpr, show s.gpr .rdi = _ from h.1.ptr 0 (by decide), hq]
    rw [show (952 : BitVec 32).signExtend 64 = BitVec.ofNat 64 952 from rfl, BitVec.sub_eq_iff_eq_add, Offset.add_add]
  have k₁ : Keep [.rdi] s s₁ := ⟨fun r hr => u₁.other r (by simpa using hr), u₁.rd, u₁.wr⟩
  refine WP.mono (saveK_regs (F := fun k i => qz s₁ (lreg i) k) (fun _ _ _ _ => rfl) e7 fun i hi => by
    rw [k₁.2.2, h.1.keep.2.2, hp.2.1, Offset.add_add]; exact ⟨oR σ, by simp, Offset.contains_base _ (by omega_using [hi]) (by omega_using [hi])⟩) fun t u => ?_
  have hs : Region.Sub ⟨σ.gpr .rdx + BitVec.ofNat 64 4080, 200⟩ (oR σ) := Offset.sub_base _ (by decide)
  refine WP.mono (vz_ok t) fun t' ⟨m, k⟩ => ⟨⟨(hfin.keep.trans (k₁.trans (u.keep.trans k))).mono (by decide), ?_, fun k hk p hp' => ?_, fun h9 => ?_⟩, ?_⟩
  · rw [m]
    refine hfin.fr.trans ?_
    rw [← u₁.mem]
    exact u.fr.sub fun r hr => ⟨oR σ, by simp, by rw [List.mem_singleton.mp hr]; exact hs⟩
  · have := u.fr.bytes (R := ⟨σ.gpr .rdx + BitVec.ofNat 64 (680 * (k + 1) + p), 1⟩) (fun r' hr => by
        rw [List.mem_singleton.mp hr]; exact Offset.disjoint _ (.inl (by omega_using [hk, hn, hp'])) (by omega_using [hk, hn, hp']) (by decide)) (show 1 ≤ 2 ^ 64 by decide) (i := 0) (show 0 < 1 by decide)
    rw [BitVec.add_zero] at this
    rw [m, this, u₁.mem]
    exact hfin.out k hk p hp'
  · rw [m, stateAt_frame u.fr fun r hr => by rw [List.mem_singleton.mp hr]; exact (hp.2.2.2.2.2.2.2.1.sub_left hs).symm, u₁.mem]
    exact hfin.st h9
  · refine Vector.ext fun i hi => ?_
    rw [stateAt, Vector.getElem_ofFn, m, u.row i hi, q₁, h.reg hi (by decide), hl, getElem!_eq _ hi]

theorem hash5_ok {s : State} (h : Mid1 .rdx 1 σ s) : WP isa (Code.seq (.block (epi5 ++ (ptrs5 ++ load0))) rest5).inline s fun t => Fin 5 σ t ∧ Ball σ t := by
  simp only [rest5, times, permute4C, Code.inline]
  refine WP.seq (WP.mono (enter_ok hp h) fun s₁ h => ?_)
  refine WP.seq (WP.mono (WP.seq (WP.mono (step_ok hp (by decide) (by decide) h) fun s₂ h => WP.seq (WP.mono (step_ok hp (by decide) (by decide) h) fun s₃ h => step_ok hp (by decide) (by decide) h))) fun s₄ h => ?_)
  refine WP.seq (WP.mono (parkAt_ok hp (by decide) h) fun s₅ h => ?_)
  refine WP.seq (WP.mono (pullAt_ok hp (4, 1) (by decide) h) fun s₆ h => ?_)
  refine WP.seq (WP.mono (pullAt_ok hp (5, 1) (by decide) h) fun s₇ h => ?_)
  refine WP.seq (WP.mono (step_ok hp (by decide) (by decide) h) fun s₈ h => ?_)
  refine WP.seq (WP.mono (pullAt_ok hp (2, 4) (by decide) h) fun s₉ h => ?_)
  refine WP.seq (WP.mono (step_ok hp (by decide) (by decide) h) fun s₁₀ h => ?_)
  refine WP.seq (WP.mono (pullAt_ok hp (3, 4) (by decide) h) fun s₁₁ h => ?_)
  refine WP.seq (WP.mono (step_ok hp (by decide) (by decide) h) fun s₁₂ h => ?_)
  refine WP.seq ?_
  rw [WP.block_append_iff]
  refine WP.mono (save_ok hp (by decide) h) fun s₁₃ h => WP.mono (ball_ok hp (by decide) h) fun s₁₄ h => ?_
  refine WP.seq (WP.mono (perm_ok hp (by decide) (by decide) h) fun s₁₅ h => ?_)
  exact last_ok hp (by decide) (by decide) h

theorem withHash5_ok (hm : m ≤ 5) : WP isa withHash5 σ fun t => Res 7 m σ t ∧ Ball σ t := by
  refine WP.seq (WP.mono (Wide.pro_ok hp (.inr rfl) (n := 1) (by decide)) fun s₀ h₀ => WP.seq (WP.mono (Wide.call1_ok hp (by decide) (by decide) (by decide) (by decide) h₀) fun s₁ h₁ => ?_))
  refine WP.mono (fin_ok hp (by decide) (by lit_decide) ⟨h₁.mid.same _ (by simp), h₁.mid.rd, h₁.mid.wr⟩ (hash5_ok hp h₁)) fun t ⟨h, b, hb, f⟩ => ⟨h.res hm, ?_⟩
  rw [Ball, stateAt_frame f fun r hr => by
    rw [List.mem_singleton.mp hr]; exact ((dis hp (r := oR σ) (by simp)).2.2.2.sub_left (sub_b8 _)).symm.sub_left (Offset.sub_base _ (by decide))]
  exact hb

omit hp in
theorem Ball.eq {t : State} (h : Ball σ t) : stateAt t.mem (σ.gpr .rdx + BitVec.ofNat 64 4080) =
    VG.Proof.MlKem.padded 136 Spec.Sha3.shakeSuffix (Spec.Sha3.squeeze 136 (Spec.Sha3.absorb 136 (msgs σ)) 48) := by
  rw [cut_perm, absorb_msgs]
  exact h.trans (by rw [V, ifn (show ¬ (9 : Nat) = 0 by decide), ifp rfl]; rfl)

theorem masksRegs5_ok (hm : m ≤ 5) : WP isa masksRegs5 σ fun s' => (aheadB true 7 m).post σ s' ∧ gprPreserved σ s' := by
  refine WP.seq (wp_test fun s₁ g m₁ r w z => wp_nil ?_)
  have hz : isa.eval .ne s₁ = some !(σ.gpr .r9 == 0) := by
    show s₁.zf.map _ = _
    rw [z, BitVec.and_self]; rfl
  refine WP.ite _ hz (fun _ => ?_) fun hb => WP.seq (wp_mov32i fun s₂ u => wp_nil (WP.mono (Wide.Split.call8_ok hp (Nat.le_trans hm (by decide)) (fun r hr => (u.other r hr).trans (by rw [g]))
    u.gpr (u.mem.trans m₁) (u.rd.trans r) (u.wr.trans w) (eq_of_beq (by simpa only [Bool.not_eq_false'] using hb))) fun s' h => ⟨⟨h.post, fun _ h9 => absurd (eq_of_beq (by simpa only [Bool.not_eq_false'] using hb)) h9⟩, h.gpr hp⟩))
  cases σ; cases s₁
  dsimp only at g m₁ r w
  subst g m₁ r w
  exact WP.mono (withHash5_ok (m := m) hp hm) fun s' h => ⟨⟨h.1.post, fun _ _ => h.2.eq⟩, h.1.gpr hp⟩
end

theorem verified5 : Verified X86_64.target masksRegs5 (aheadB true 7 5) :=
  ⟨fun σ hp => by
      obtain ⟨t, s', he, h, hg⟩ := masksRegs5_ok (m := 5) hp (by decide)
      exact ⟨t, s', he, abiPreserved_of_exec (by lit_decide) he hg, h⟩,
    VG.Taint.constantTime (A := X86_64.taint) _ (Lanes.agree (H := 7) (m := 5)) (by taint_decide), Lanes.sat (.inl rfl) 5⟩

end VG.Proof.MlDsa.X86_64.Sample.Regs
