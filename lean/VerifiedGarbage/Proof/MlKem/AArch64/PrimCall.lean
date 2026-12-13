module

public import VerifiedGarbage.Proof.MlKem.AArch64.Cbd16.Base
public import VerifiedGarbage.Proof.MlKem.AArch64.Codec16.DecBase
public import VerifiedGarbage.Proof.MlKem.AArch64.Common
public import VerifiedGarbage.Proof.MlKem.AArch64.CompressEncode
public import VerifiedGarbage.Proof.MlKem.AArch64.DecodeDecompress
public import VerifiedGarbage.Proof.MlKem.AArch64.NttCommon
public import VerifiedGarbage.Proof.MlKem.AArch64.Sample
public import VerifiedGarbage.Proof.MlKem.AArch64.Vec
public import VerifiedGarbage.Proof.MlKem.Arith
import VerifiedGarbage.Impl.MlKem.AArch64.Encode
import VerifiedGarbage.Impl.MlKem.AArch64.Ntt16
import VerifiedGarbage.Proof.Framework.AArch64.RelCT
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.MlKem.AArch64.HashProof
import VerifiedGarbage.Proof.MlKem.AArch64.Ntt16.Halves
import VerifiedGarbage.Proof.MlKem.AArch64.NttVec
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.TCB.AArch64.Isa
import VerifiedGarbage.TCB.AArch64.Target
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.MlKem.AArch64.Common
meta import VerifiedGarbage.Proof.MlKem.AArch64.NttVec
meta import VerifiedGarbage.Proof.MlKem.AArch64.Vec
meta import VerifiedGarbage.Proof.MlKem.Arith

/-!
# ML-KEM on AArch64: `vg_mlkem_add` and `vg_mlkem_sub`

Both are `mapLoop` around an arithmetic step; the loop is proven once for any
step that computes a function `F` of the two coefficients (`OpSpec`).
-/

@[expose] public section

namespace VG.Proof.MlKem

open VG VG.AArch64 VG.Spec.MlKem

/-- The contract the proofs are written against (and verified callers use);
the artifacts' are the shared contracts of `Spec/`, which imply it.
AArch64 contract for `f = x0, g = x1` (both `[u32; 256]`): if the
polynomials at `f` and `g` are reduced, `f` becomes `op (f, g)`, reduced.
The code may read `g` and read and write `f`, which do not overlap. -/
def accAArch64 (op : Poly → Poly → Poly) : Contract AArch64.isa where
  pre s :=
    s.rd = [⟨s.gpr .x1, 1024⟩] ∧ s.wr = [⟨s.gpr .x0, 1024⟩] ∧
    Region.Disjoint ⟨s.gpr .x0, 1024⟩ ⟨s.gpr .x1, 1024⟩ ∧
    Reduced s.mem (s.gpr .x0) ∧ Reduced s.mem (s.gpr .x1)
  post s s' :=
    PolyIs s'.mem (s.gpr .x0) (op (polyAt s.mem (s.gpr .x0)) (polyAt s.mem (s.gpr .x1)))
  pub s₁ s₂ := s₁.gpr .x0 = s₂.gpr .x0 ∧ s₁.gpr .x1 = s₂.gpr .x1 ∧ s₁.sp = s₂.sp

end VG.Proof.MlKem

namespace VG.Proof.MlKem.AArch64

open VG VG.AArch64 VG.Impl.MlKem.AArch64
open VG.Spec.MlKem

/-- `op` computes `F a b` in the lanes of `v2` from those of `v0 = a` and
`v1 = b`, with `q` in the lanes of `v16`, changing only `v2` and `v3`. -/
def VOpSpec (op : List Instr) (F : Nat → Nat → Nat) : Prop :=
  ∀ (is : List Instr) (s : State) (Q : State → Prop) (A B : Nat → Nat), (∀ e < 4, A e < q) →
    (∀ e < 4, B e < q) → Lanes (s.v .v0) A → Lanes (s.v .v1) B → Lanes (s.v .v16) (fun _ => 3329) →
    (∀ s', VChg [.v2, .v3] s s' → Lanes (s'.v .v2) (fun e => F (A e) (B e)) → WP isa (.block is) s' Q) →
    WP isa (.block (op ++ is)) s Q

theorem vaddOp_spec : VOpSpec vaddOp fun a b => condSub (a + b) := by
  intro is s Q A B hA hB lA lB hq k
  have q_ : q = 3329 := rfl
  refine wp_vop (d := .v2) rfl fun s₁ h₁ => ?_
  have l₁ := lanes_add lA lB
  rw [← h₁.v] at l₁
  refine vcsub_ok (by decide) (by rw [h₁.get .v16]; exact hq) (f := fun e => (A e + B e) % 2 ^ 32) l₁
    (fun e he => by have := hA e he; have := hB e he; omega_arith) fun s₂ h₂ l₂ =>
    k s₂ (h₁.chg.trans h₂ |>.mono) (l₂.congr fun e he => ?_)
  have := hA e he; have := hB e he
  simp only [condSub]; split <;> omega_arith

theorem vsubOp_spec : VOpSpec vsubOp fun a b => condSub (a + q - b) := by
  intro is s Q A B hA hB lA lB hq k
  have q_ : q = 3329 := rfl
  refine wp_vop (d := .v2) rfl fun s₁ h₁ => wp_vop (d := .v3) rfl fun s₂ h₂ =>
    wp_vop (d := .v2) rfl fun s₃ h₃ => k s₃ ((h₁.chg.trans h₂.chg).trans h₃.chg |>.mono) ?_
  have l₁ := lanes_sub lA lB
  rw [← h₁.v] at l₁
  have q₁ : Lanes (s₁.v .v16) fun _ => 3329 := by rw [h₁.get .v16]; exact hq
  have l₂ := lanes_add l₁ q₁
  rw [← h₂.v] at l₂
  have a₂ : Lanes (s₂.v .v2) fun e => (2 ^ 32 - B e + A e) % 2 ^ 32 := by rw [h₂.get .v2]; exact l₁
  have l₃ := lanes_umin a₂ l₂
  rw [← h₃.v] at l₃
  refine l₃.congr fun e he => ?_
  have := hA e he; have := hB e he
  show min _ _ = _
  simp only [condSub]; split <;> omega_arith

/-! ## The loop -/

section
variable (F : Nat → Nat → Nat) (s₀ : State)

abbrev fP : Addr := s₀.gpr .x0
abbrev gP : Addr := s₀.gpr .x1

/-- The new value of coefficient `i`. -/
def newC (i : Nat) : BitVec 32 :=
  BitVec.ofNat 32 (F (coeffAt s₀.mem (fP s₀) i).toNat (coeffAt s₀.mem (gP s₀) i).toNat)

end

structure AccPre (s₀ : State) : Prop where
  rd : s₀.rd = [polyRegion (gP s₀)]
  wr : s₀.wr = [polyRegion (fP s₀)]
  disj : (polyRegion (fP s₀)).Disjoint (polyRegion (gP s₀))
  f : Reduced s₀.mem (fP s₀)
  g : Reduced s₀.mem (gP s₀)

/-- After `k` vectors of four coefficients. -/
structure MapInv (F : Nat → Nat → Nat) (s₀ : State) (k : Nat) (s : State) : Prop where
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr
  sp : s.sp = s₀.sp
  x0 : s.gpr .x0 = coeffAddr (fP s₀) (4 * k)
  x1 : s.gpr .x1 = coeffAddr (gP s₀) (4 * k)
  x10 : (s.gpr .x10).toNat = 64 - k
  q16 : Lanes (s.v .v16) fun _ => 3329
  f : CoeffsUpTo s.mem (fP s₀) (4 * k) (newC F s₀) (coeffAt s₀.mem (fP s₀))
  g : ∀ i < 256, coeffAt s.mem (gP s₀) i = coeffAt s₀.mem (gP s₀) i

theorem map_step {op : List Instr} {F : Nat → Nat → Nat} (hop : VOpSpec op F) {s₀ : State}
    (hp : AccPre s₀) {k : Nat} (hk : k < 64) {s : State} (h : MapInv F s₀ k s) :
    WP isa (.block (vmapBody op)) s fun s' =>
      MapInv F s₀ (k + 1) s' ∧ ((s'.gpr .x10).toNat ≠ 0 ↔ k + 1 ≠ 64) := by
  show WP isa (.block (.ldrq .v0 .x0 0 :: .ldrq .v1 .x1 0 :: (op ++
    (.strq .v2 .x0 0 :: (([.addImm .x .x0 .x0 16, .addImm .x .x1 .x1 16, .subImm .x .x10 .x10 1] : List Instr) ++
      []))))) s _
  have hj : 4 * k + 4 ≤ 256 := by omega_arith
  refine wp_ldrq (a := coeffAddr (fP s₀) (4 * k)) (by decide) (by rw [h.x0, ptr_zero]) ?_
    fun s₁ h₁ => ?_
  · rw [h.rd, h.wr, hp.rd, hp.wr]
    exact in_rd_wr (in_regions (List.mem_singleton_self _) (contains_off (by omega_arith) (by decide)))
  refine wp_ldrq (a := coeffAddr (gP s₀) (4 * k)) (by decide) (by rw [h₁.gpr, h.x1, ptr_zero]) ?_
    fun s₂ h₂ => ?_
  · rw [h₁.rd, h₁.wr, h.rd, h.wr, hp.rd, hp.wr]
    exact in_rd (in_regions (List.mem_singleton_self _) (contains_off (by omega_arith) (by decide)))
  have lA : Lanes (s₂.v .v0) fun e => (coeffAt s₀.mem (fP s₀) (4 * k + e)).toNat := by
    rw [h₂.get .v0, h₁.v]
    exact lanes_coeffs fun e he => by rw [h.f _ (by omega_arith), ite_eq_right (by omega_arith)]
  have lB : Lanes (s₂.v .v1) fun e => (coeffAt s₀.mem (gP s₀) (4 * k + e)).toNat := by
    rw [h₂.v, h₁.mem]
    exact lanes_coeffs fun e he => by rw [h.g _ (by omega_arith)]
  have q₂ : Lanes (s₂.v .v16) fun _ => 3329 := by rw [h₂.get .v16, h₁.get .v16]; exact h.q16
  refine hop _ s₂ _ _ _ (fun e _ => hp.f _ (by rw [n_eq]; omega_arith))
    (fun e _ => hp.g _ (by rw [n_eq]; omega_arith)) lA lB q₂ fun s₃ h₃ l₃ => ?_
  have g₃ : s₃.gpr = s.gpr := by rw [h₃.gpr, h₂.gpr, h₁.gpr]
  refine wp_strq (a := coeffAddr (fP s₀) (4 * k)) (by decide) (by rw [g₃, h.x0, ptr_zero]) ?_
    fun s₄ h₄ => ?_
  · rw [h₃.wr, h₂.wr, h₁.wr, h.wr, hp.wr]
    exact in_regions (List.mem_singleton_self _) (contains_off (by omega_arith) (by decide))
  refine WP.mono (WP.keepV (Q := fun w' => Keep [.x0, .x1, .x10] s₄ w' ∧ w'.mem = s₄.mem ∧
      w'.gpr .x0 = s₄.gpr .x0 + BitVec.ofNat 64 16 ∧ w'.gpr .x1 = s₄.gpr .x1 + BitVec.ofNat 64 16 ∧
      w'.gpr .x10 = s₄.gpr .x10 - BitVec.ofNat 64 1) (by decide)
    (wp_addImm (by decide) fun s₅ h₅ e₅ => wp_addImm (by decide) fun s₆ h₆ e₆ =>
      wp_subImm (by decide) fun s₇ h₇ e₇ => wp_nil ⟨((h₅.keep.trans h₆.keep).trans h₇.keep).mono,
        by rw [h₇.mem, h₆.mem, h₅.mem], by rw [h₇.get .x0, h₆.get .x0, e₅],
        by rw [h₇.get .x1, e₆, h₅.get .x1], by rw [e₇, h₆.get .x10, h₅.get .x10]⟩))
    fun s' ⟨⟨k', m', e0, e1, e10⟩, hv⟩ => ?_
  have g₄ : s₄.gpr = s.gpr := by rw [h₄.gpr, g₃]
  have c10 : (s₄.gpr .x10).toNat = 64 - k := by rw [g₄, h.x10]
  have v10 : (s'.gpr .x10).toNat = 64 - (k + 1) := by
    rw [e10, toNat_sub_n (by rw [c10]; simp; omega_arith), c10]; simp; omega_arith
  have mm : s'.mem = s.mem.write (coeffAddr (fP s₀) (4 * k)) 16 (s₃.v .v2) := by
    rw [m', h₄.mem, h₃.mem, h₂.mem, h₁.mem]
  have k₄ := ((((h₁.keep.trans h₂.keep).trans h₃.keep).trans h₄.keep).trans k')
  refine ⟨⟨by rw [k₄.rd, h.rd], by rw [k₄.wr, h.wr], by rw [k₄.sp, h.sp], ?_, ?_, v10, ?_, ?_,
    fun i hi => ?_⟩, by rw [v10]; omega_arith⟩
  · rw [e0, g₄, h.x0, coeffAddr_step, show 4 * k + 4 = 4 * (k + 1) by omega_arith]
  · rw [e1, g₄, h.x1, coeffAddr_step, show 4 * k + 4 = 4 * (k + 1) by omega_arith]
  · rw [hv, h₄.v, h₃.get .v16, h₂.get .v16, h₁.get .v16]; exact h.q16
  · rw [mm, show 4 * (k + 1) = 4 * k + 4 by omega_arith]
    refine CoeffsUpTo.write16 h.f hj fun e he => BitVec.eq_of_toNat_eq ?_
    rw [l₃ e he, newC, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (l₃.lt he)]
  · rw [mm, coeffAt_frame (frame16 (Frame.refl _ _) hj _) (fun r hr => by
      rw [List.mem_singleton.mp hr]; exact hp.disj.symm) hi, h.g i hi]

theorem map_loop {op : List Instr} {F : Nat → Nat → Nat} (hop : VOpSpec op F) {s₀ : State}
    (hp : AccPre s₀) : WP isa (vmapLoop op) s₀ (MapInv F s₀ 64) := by
  refine WP.seq ?_
  show WP isa (.block ([Instr.movz .x .x9 3329 0] ++ (.vop (.dup .s4 .v16 .x9) ::
    (([.movz .x .x10 64 0] : List Instr) ++ [])))) s₀ _
  refine wp_scalar (by decide) (P := fun s₁ => Keep [.x9] s₀ s₁ ∧ s₁.mem = s₀.mem ∧
      (s₁.gpr .x9).toNat = 3329)
    (wp_movz fun s₁ h₁ e₁ => wp_nil ⟨h₁.keep, h₁.mem, by rw [e₁]; rfl⟩) fun s₁ ⟨k₁, m₁, e9⟩ _ => ?_
  refine wp_vop (d := .v16) rfl fun s₂ h₂ => ?_
  refine wp_scalar (by decide) (P := fun s₃ => Keep [.x10] s₂ s₃ ∧ s₃.mem = s₂.mem ∧
      (s₃.gpr .x10).toNat = 64)
    (wp_movz fun s₃ h₃ e₃ => wp_nil ⟨h₃.keep, h₃.mem, by rw [e₃]; rfl⟩) fun s₃ ⟨k₃, m₃, e10⟩ hv₃ =>
    wp_nil ?_
  refine count_loop (by decide) (MapInv F s₀) (fun k hk s h => map_step hop hp hk h) ?_
  have k₃ := (k₁.trans h₂.keep).trans k₃
  have m : s₃.mem = s₀.mem := by rw [m₃, h₂.mem, m₁]
  refine ⟨k₃.rd, k₃.wr, k₃.sp, by rw [k₃.get .x0, coeffAddr]; exact (BitVec.add_zero _).symm,
    by rw [k₃.get .x1, coeffAddr]; exact (BitVec.add_zero _).symm, by rw [e10], ?_, fun i hi => ?_,
    fun i hi => by rw [m]⟩
  · rw [hv₃, h₂.v]
    exact lanes_dup.congr fun _ _ => by rw [BitVec.toNat_setWidth, e9]
  · rw [m, ite_eq_right (by omega_arith)]

theorem map_correct {op : List Instr} {F : Nat → Nat → Nat} (hop : VOpSpec op F)
    {G : Poly → Poly → Poly}
    (hG : ∀ P R : Poly, ∀ i < n, ((G P R)[i]!).val = F (P[i]!).val (R[i]!).val)
    (hpres : (vmapLoop op).allInstrs (keeps (RegSet.ofList preserved)) = true)
    (s : State) (hs : (accAArch64 G).pre s)
    (hv : (vmapLoop op).allInstrs keepsV = true := by decide +kernel) :
    ∃ t s', Exec isa (vmapLoop op) s t s' ∧ abiPreserved s s' ∧ (accAArch64 G).post s s' := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hs
  have hp : AccPre s := ⟨h1, h2, h3, h4, h5⟩
  obtain ⟨t, s', he, hI⟩ := map_loop (F := F) hop hp
  refine ⟨t, s', he, abi_of rfl hpres he hv, ?_⟩
  show PolyIs s'.mem (fP s) (G (polyAt s.mem (fP s)) (polyAt s.mem (gP s)))
  refine polyIs_of_coeffAt fun i hi => ?_
  rw [hI.f i hi, ite_eq_left (by rw [n_eq] at hi; omega_arith), newC, hG _ _ i hi, polyAt_val hp.f hi,
    polyAt_val hp.g hi]

/-! ## `add` and `sub` -/

theorem add_correct : ∀ s, (accAArch64 Spec.MlKem.add).pre s →
    ∃ t s', Exec isa Impl.MlKem.AArch64.add s t s' ∧ abiPreserved s s' ∧
      (accAArch64 Spec.MlKem.add).post s s' :=
  map_correct vaddOp_spec (fun P R i hi => by rw [add_get _ _ hi, val_add]) (by decide +kernel)

theorem sub_correct : ∀ s, (accAArch64 Spec.MlKem.sub).pre s →
    ∃ t s', Exec isa Impl.MlKem.AArch64.sub s t s' ∧ abiPreserved s s' ∧
      (accAArch64 Spec.MlKem.sub).post s s' :=
  map_correct vsubOp_spec (fun P R i hi => by rw [sub_get _ _ hi, val_sub]) (by decide +kernel)

end VG.Proof.MlKem.AArch64

end

/-!
# ML-KEM-768 on AArch64: calling the primitives

Each call of a verified polynomial primitive, from its proof (with `WP.call`;
`sample_ntt` with `WP.callF`, as its Keccak calls have frames): what it needs
of the state it is called from, and what holds when it returns (`Kept`).
-/

@[expose] public section

namespace VG.Proof.MlKem.AArch64

open VG VG.AArch64 VG.Impl.MlKem.AArch64
open VG.Spec.MlKem
open VG.Spec.Sha3 (bytesAt)

theorem entry (s : State) {r : Reg} (h : r ∉ linkRegs := by decide) : s.callEntry.gpr r = s.gpr r :=
  State.callEntry_gpr s h

/-- `vg_mlkem_add(f, g)` or `vg_mlkem_sub(f, g)`. -/
theorem acc_call {op : Poly → Poly → Poly} {c : Prog isa} {name : String}
    (hv : ∀ s, (accAArch64 op).pre s →
      ∃ tr s', Exec isa c s tr s' ∧ abiPreserved s s' ∧ (accAArch64 op).post s s')
    (hn : c.noFrames = true) {s : State} {f g : Addr} (h0 : s.gpr .x0 = f) (h1 : s.gpr .x1 = g)
    (hd : Region.Disjoint ⟨f, 1024⟩ ⟨g, 1024⟩) (hrf : Reduced s.mem f) (hrg : Reduced s.mem g)
    (hc : Covers [⟨g, 1024⟩, ⟨f, 1024⟩] (s.rd ++ s.wr)) (hw : Covers [⟨f, 1024⟩] s.wr)
    {Q : State → Prop}
    (hQ : ∀ s', Kept [⟨f, 1024⟩] s s' → PolyIs s'.mem f (op (polyAt s.mem f) (polyAt s.mem g)) → Q s') :
    WP isa (.call name c) s Q := by
  have c0 : s.callEntry.gpr .x0 = f := (entry s).trans h0
  have c1 : s.callEntry.gpr .x1 = g := (entry s).trans h1
  refine WP.callV (k := accAArch64 op) hv (rd := [⟨g, 1024⟩]) (wr := [⟨f, 1024⟩]) ?_ hc hw ?_ hn
  · simp only [accAArch64, State.withRegions_gpr, State.withRegions_rd, State.withRegions_wr,
      State.withRegions_mem, State.callEntry_mem, c0, c1]
    exact ⟨trivial, trivial, hd, hrf, hrg⟩
  · intro s' hrd hwr hsp hf hcs _ hvec hpost
    simp only [accAArch64, State.withRegions_gpr, State.withRegions_mem, State.callEntry_mem, c0, c1]
      at hpost
    exact hQ s' ⟨hcs, hsp, hrd, hwr, hf, hvec⟩ hpost

theorem add_call {s : State} {f g : Addr} (h0 : s.gpr .x0 = f) (h1 : s.gpr .x1 = g)
    (hd : Region.Disjoint ⟨f, 1024⟩ ⟨g, 1024⟩) (hrf : Reduced s.mem f) (hrg : Reduced s.mem g)
    (hc : Covers [⟨g, 1024⟩, ⟨f, 1024⟩] (s.rd ++ s.wr)) (hw : Covers [⟨f, 1024⟩] s.wr)
    {Q : State → Prop}
    (hQ : ∀ s', Kept [⟨f, 1024⟩] s s' → PolyIs s'.mem f (add (polyAt s.mem f) (polyAt s.mem g)) → Q s') :
    WP isa (.call "vg_mlkem_add" Impl.MlKem.AArch64.add) s Q :=
  acc_call add_correct (by decide +kernel) h0 h1 hd hrf hrg hc hw hQ

theorem sub_call {s : State} {f g : Addr} (h0 : s.gpr .x0 = f) (h1 : s.gpr .x1 = g)
    (hd : Region.Disjoint ⟨f, 1024⟩ ⟨g, 1024⟩) (hrf : Reduced s.mem f) (hrg : Reduced s.mem g)
    (hc : Covers [⟨g, 1024⟩, ⟨f, 1024⟩] (s.rd ++ s.wr)) (hw : Covers [⟨f, 1024⟩] s.wr)
    {Q : State → Prop}
    (hQ : ∀ s', Kept [⟨f, 1024⟩] s s' → PolyIs s'.mem f (sub (polyAt s.mem f) (polyAt s.mem g)) → Q s') :
    WP isa (.call "vg_mlkem_sub" Impl.MlKem.AArch64.sub) s Q :=
  acc_call sub_correct (by decide +kernel) h0 h1 hd hrf hrg hc hw hQ

/-- `vg_mlkem_compress_encode(f, d, out, 32 d)`. -/
theorem compressEncode_call {s : State} {f o : Addr} {d : Nat} (h0 : s.gpr .x0 = f)
    (h1 : ((s.gpr .x1).setWidth 32).toNat = d) (h2 : s.gpr .x2 = o) (h3 : (s.gpr .x3).toNat = 32 * d)
    (hdw : d ∈ compressWidths) (hd : Region.Disjoint ⟨f, 1024⟩ ⟨o, 32 * d⟩) (hr : Reduced s.mem f)
    (hc : Covers [⟨f, 1024⟩, ⟨o, 32 * d⟩] (s.rd ++ s.wr)) (hw : Covers [⟨o, 32 * d⟩] s.wr)
    {Q : State → Prop}
    (hQ : ∀ s', Kept [⟨o, 32 * d⟩] s s' → bytesAt s'.mem o (32 * d) = compressEncode d (polyAt s.mem f) →
      Q s') :
    WP isa (.call "vg_mlkem_compress_encode" Impl.MlKem.AArch64.compressEncode) s Q := by
  have c0 : s.callEntry.gpr .x0 = f := (entry s).trans h0
  have c1 : ((s.callEntry.gpr .x1).setWidth 32).toNat = d := by rw [entry s]; exact h1
  have c2 : s.callEntry.gpr .x2 = o := (entry s).trans h2
  have c3 : (s.callEntry.gpr .x3).toNat = 32 * d := by rw [entry s]; exact h3
  refine WP.callV (k := compressEncodeAArch64) CE.correct (rd := [⟨f, 1024⟩]) (wr := [⟨o, 32 * d⟩]) ?_
    hc hw ?_
  · simp only [compressEncodeAArch64, State.withRegions_gpr, State.withRegions_rd, State.withRegions_wr,
      State.withRegions_mem, State.callEntry_mem, c0, c1, c2, c3]
    exact ⟨trivial, trivial, hd, hdw, trivial, hr⟩
  · intro s' hrd hwr hsp hf hcs _ hvec hpost
    simp only [compressEncodeAArch64, State.withRegions_gpr, State.withRegions_mem, State.callEntry_mem,
      c0, c1, c2, c3] at hpost
    exact hQ s' ⟨hcs, hsp, hrd, hwr, hf, hvec⟩ hpost

/-- `vg_mlkem_decode_decompress(b, 32 d, d, f)`. -/
theorem decodeDecompress_call {s : State} {b f : Addr} {d : Nat} (h0 : s.gpr .x0 = b)
    (h1 : (s.gpr .x1).toNat = 32 * d) (h2 : ((s.gpr .x2).setWidth 32).toNat = d) (h3 : s.gpr .x3 = f)
    (hdw : d ∈ compressWidths) (hd : Region.Disjoint ⟨b, 32 * d⟩ ⟨f, 1024⟩)
    (hc : Covers [⟨b, 32 * d⟩, ⟨f, 1024⟩] (s.rd ++ s.wr)) (hw : Covers [⟨f, 1024⟩] s.wr)
    {Q : State → Prop}
    (hQ : ∀ s', Kept [⟨f, 1024⟩] s s' →
      PolyIs s'.mem f (decodeDecompress d (bytesAt s.mem b (32 * d))) → Q s') :
    WP isa (.call "vg_mlkem_decode_decompress" Impl.MlKem.AArch64.decodeDecompress) s Q := by
  have c0 : s.callEntry.gpr .x0 = b := (entry s).trans h0
  have c1 : (s.callEntry.gpr .x1).toNat = 32 * d := by rw [entry s]; exact h1
  have c2 : ((s.callEntry.gpr .x2).setWidth 32).toNat = d := by rw [entry s]; exact h2
  have c3 : s.callEntry.gpr .x3 = f := (entry s).trans h3
  refine WP.callV (k := decodeDecompressAArch64) DD.correct (rd := [⟨b, 32 * d⟩]) (wr := [⟨f, 1024⟩]) ?_
    hc hw ?_
  · simp only [decodeDecompressAArch64, State.withRegions_gpr, State.withRegions_rd,
      State.withRegions_wr, c0, c1, c2, c3]
    exact ⟨trivial, trivial, hd, hdw, trivial⟩
  · intro s' hrd hwr hsp hf hcs _ hvec hpost
    simp only [decodeDecompressAArch64, State.withRegions_gpr, State.withRegions_mem,
      State.callEntry_mem, c0, c1, c2, c3] at hpost
    exact hQ s' ⟨hcs, hsp, hrd, hwr, hf, hvec⟩ hpost

end VG.Proof.MlKem.AArch64
