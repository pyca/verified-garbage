module

public import VerifiedGarbage.Impl.Fe48.X86_64.P384C6
public import VerifiedGarbage.Proof.Fe48.X86_64.P384Plane
import VerifiedGarbage.Proof.Framework.KernelRfl
import all Init.Data.Nat.Bitwise.Basic

-- separate module: the 320 doublings of the plane, built in parallel with the window's other phases

/-!
# P-384's six-base comb: the plane's phase

From the entry (`P384C6.entCode`), the plane's state is stored after 0, 1, 64, 128, 192, 256 and 320
doublings, at places 102, 110, 118, 126, 135, 143 and 151 (`c6plane_ok`): the states of `2^e P` the table
phase starts from.
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.P384C6

open VG VG.X86_64
open VG.Proof.P256.X86_64.Ifma
open VG.Proof.Fe48.X86_64 VG.Proof.Fe48.X86_64.P384N VG.Proof.Fe48.X86_64.P384Plane
open VG.Impl.Fe48.X86_64.P384Plane VG.Impl.Fe48.X86_64.P384N
open VG.Impl.Fe48.X86_64
open VG.Impl.Fe48.X86_64.P384C6 (entCode entOut0 entOut1 entOut2 entOut3 entOut4)
open VG.Proof.Weierstrass (Unch)

/-- What the phase writes: the doublings' slots and the saved states. -/
def zS : List (Nat × Nat) := zQ ++ [(2496, 1600)]

def parS : Par := { parC with zs := zS }

theorem parS_sub : SubZ parS.zs zN := by decide

theorem prodsS6 : ProdsS parS Spec.P384.p 8 8 U 7 14 0 zN sqrNI mulNI := prodsC parS_sub

theorem parL_S : ParL parS := ⟨by decide +kernel, rfl, fun _ _ => rfl⟩

/-! ## Entry into the plane -/

/-- The entry's blocks of linear combinations, loops over the limbs. -/
def entLoop (o : List Out) (ins : List Nat) (outs : List Lanes.OutV) : BlkL :=
  .loop o (LanesK.loopM6 0 0 0 ins outs) (LanesK.loopM7 0 0 0 ins outs) (LanesK.loopBody 0 0 0 ins outs)

def eo0 : List Out := [⟨102, 0, [⟨0, 1, false⟩]⟩, ⟨102, 1, [⟨1, 1, false⟩]⟩, ⟨102, 2, []⟩, ⟨102, 3, []⟩, ⟨110, 0, [⟨2, 1, false⟩]⟩,
  ⟨110, 1, [⟨2, 1, false⟩]⟩, ⟨110, 2, []⟩, ⟨110, 3, []⟩, ⟨68, 0, [⟨0, 1, false⟩]⟩, ⟨68, 1, [⟨1, 1, false⟩]⟩,
  ⟨68, 2, [⟨2, 1, false⟩]⟩, ⟨68, 3, [⟨3, 1, false⟩]⟩, ⟨52, 0, [⟨4, 1, false⟩]⟩, ⟨52, 1, [⟨5, 1, false⟩]⟩,
  ⟨52, 2, [⟨6, 1, false⟩]⟩, ⟨52, 3, [⟨7, 1, false⟩]⟩]

def eo1 : List Out := [⟨102, 0, [⟨1, 2, false⟩]⟩, ⟨102, 1, [⟨0, 1, false⟩, ⟨7, 1, true⟩, ⟨9, 1, false⟩]⟩, ⟨102, 2, []⟩, ⟨102, 3, []⟩,
  ⟨110, 0, [⟨1, 2, false⟩]⟩, ⟨110, 1, [⟨0, 3, false⟩, ⟨7, 3, false⟩]⟩, ⟨110, 2, []⟩, ⟨110, 3, []⟩,
  ⟨84, 0, [⟨0, 1, false⟩]⟩, ⟨84, 1, [⟨1, 1, false⟩]⟩, ⟨52, 0, [⟨8, 1, false⟩]⟩, ⟨52, 1, [⟨9, 1, false⟩]⟩,
  ⟨52, 2, [⟨10, 1, false⟩]⟩, ⟨52, 3, [⟨11, 1, false⟩]⟩]

def eo2 : List Out := [⟨102, 0, [⟨4, 3, false⟩]⟩, ⟨102, 1, [⟨1, 1, false⟩]⟩, ⟨102, 2, [⟨0, 1, false⟩]⟩, ⟨102, 3, []⟩,
  ⟨110, 0, [⟨0, 1, false⟩]⟩, ⟨110, 1, [⟨1, 1, false⟩]⟩, ⟨110, 2, [⟨0, 1, false⟩]⟩, ⟨110, 3, []⟩,
  ⟨84, 1, [⟨5, 1, false⟩]⟩, ⟨84, 2, [⟨1, 1, false⟩]⟩, ⟨52, 0, [⟨6, 1, false⟩]⟩, ⟨52, 1, [⟨7, 1, false⟩]⟩,
  ⟨52, 2, [⟨8, 1, false⟩]⟩, ⟨52, 3, [⟨9, 1, false⟩]⟩]

def eo3 : List Out := [⟨102, 0, [⟨5, 1, false⟩]⟩, ⟨102, 1, [⟨0, 1, false⟩, ⟨1, 1, true⟩, ⟨7, 1, false⟩]⟩, ⟨102, 2, []⟩, ⟨102, 3, []⟩,
  ⟨110, 0, [⟨0, 1, false⟩, ⟨1, 1, true⟩, ⟨6, 1, false⟩]⟩, ⟨110, 1, [⟨0, 1, false⟩, ⟨1, 1, true⟩, ⟨7, 1, false⟩]⟩,
  ⟨110, 2, []⟩, ⟨110, 3, []⟩, ⟨84, 0, [⟨0, 1, false⟩, ⟨1, 1, true⟩, ⟨6, 1, false⟩]⟩, ⟨84, 1, [⟨4, 1, false⟩]⟩,
  ⟨84, 3, [⟨2, 1, false⟩]⟩, ⟨52, 0, [⟨6, 1, false⟩]⟩, ⟨52, 1, [⟨7, 1, false⟩]⟩, ⟨52, 2, [⟨8, 1, false⟩]⟩,
  ⟨52, 3, [⟨9, 1, false⟩]⟩]

def eo4 : List Out := [⟨102, 0, [⟨1, 1, false⟩]⟩, ⟨102, 1, [⟨5, 2, false⟩]⟩, ⟨102, 2, [⟨0, 2, false⟩, ⟨6, 1, true⟩, ⟨9, 1, false⟩]⟩,
  ⟨102, 3, [⟨0, 2, false⟩, ⟨6, 1, true⟩, ⟨10, 1, false⟩]⟩, ⟨110, 0, [⟨4, 1, false⟩]⟩,
  ⟨110, 1, [⟨0, 2, false⟩, ⟨6, 1, true⟩, ⟨8, 1, false⟩]⟩, ⟨110, 2, [⟨0, 2, false⟩, ⟨6, 1, true⟩, ⟨9, 1, false⟩]⟩,
  ⟨110, 3, [⟨6, 1, false⟩]⟩, ⟨52, 0, [⟨7, 1, false⟩]⟩, ⟨52, 1, [⟨8, 1, false⟩]⟩, ⟨52, 2, [⟨9, 1, false⟩]⟩,
  ⟨52, 3, [⟨10, 1, false⟩]⟩]

/-- The state from its slot into the registers, the bias kept. -/
def eo5 : List Out := aO 0 ++ (List.range 4).map fun k => ⟨pB, k, [⟨4 + k, 1, false⟩]⟩

def entL : List BlkL := [entLoop eo0 [68, 52] entOut0, .prod false 2240 2496 2752,
  entLoop eo1 [118, 68, 52] entOut1, .prod false 2240 2496 2752,
  entLoop eo2 [118, 84, 52] entOut2, .prod false 2240 2496 2752,
  entLoop eo3 [118, 84, 52] entOut3, .prod false 2240 2496 2752,
  entLoop eo4 [118, 84, 52] entOut4, .prod false 2240 2496 2752, .gen eo5 [118] [⟨0, idLanes 0⟩]]

theorem ent_run : RunL parS 8 7 14 0 16 zN P384Plane.entK entL ptK := by decide +kernel

theorem entX {m : Nat} [NeZero m] (X Y Ri : Fin m) : ∀ i < 8, seqX (entV X Y Ri) (entL.map BlkL.blk) i = psV (entPS (X * Ri) (Y * Ri)) i := by
  intro i hi
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [entL, entLoop, List.map_cons, List.map_nil, BlkL.blk, BlkL.gen, seqX, Blk.val, outX, eo0, eo1, eo2, eo3, eo4, eo5, aO, List.range, List.range.loop,
      List.cons_append, List.nil_append,
      evF, ml4, List.getD_cons_zero, List.getD_cons_succ, psV, entPS, entV, Bool.cond_true, Bool.cond_false, Nat.reduceLT, ite_true, ite_false,
      Nat.reduceSub, Nat.reduceAdd, fin1, Fin.zero_add, Fin.one_mul]
  all_goals grind -lia

/-- The entry's code is the blocks'. -/
theorem entCode_eq : entCode.inlineAll = seqCL sqrNI mulNI entL := by kernel_rfl

/-! ## The states saved -/

/-- Where the states go, and after how many doublings. -/
def svP : List Nat := [102, 110, 118, 126, 135, 143, 151]
def svN : List Nat := [0, 1, 64, 128, 192, 256, 320]

/-- The states saved before the `j`-th save. -/
def svPre (j : Nat) : List EntS := (List.range j).flatMap fun i => P384Plane.stK (svP.getD i 0)

/-- Their values, from the entry's state `S`. -/
def svVal {m : Nat} [NeZero m] (S : PS m) (i : Nat) : Fin m := psV (S.dbls (svN.getD (i / 4) 0)) (i % 4)

/-- A save's block. -/
def blkS (p : Nat) (pre : List EntS) : BlkL := .gen (idOuts (ptK ++ pre) ++ aO p) [0] [⟨p, idLanes 0⟩]

theorem sv_run : ∀ j < 7, RunL parS 8 7 14 0 16 zN (ptK ++ svPre j) [blkS (svP.getD j 0) (svPre j)]
    (ptK ++ (svPre j ++ P384Plane.stK (svP.getD j 0))) := by decide +kernel

theorem sv_slot : ∀ a ∈ svPre 7, Slot 0 8 zP a.ent := by decide +kernel

theorem stK_len (p : Nat) : (P384Plane.stK p).length = 4 := by simp [P384Plane.stK]

theorem svPre_succ (j : Nat) : svPre (j + 1) = svPre j ++ P384Plane.stK (svP.getD j 0) := by
  simp only [svPre, List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]

theorem svPre_length (j : Nat) : (svPre j).length = 4 * j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [svPre_succ, List.length_append, ih]; rw [stK_len]; omega

theorem svPre_sub {j : Nat} (hj : j ≤ 7) : ∀ a ∈ svPre j, a ∈ svPre 7 := by
  intro a ha
  simp only [svPre, List.mem_flatMap, List.mem_range] at ha ⊢
  obtain ⟨i, hi, h⟩ := ha
  exact ⟨i, by omega, h⟩

/-- A block that keeps its elements `K` and adds `Kn`. -/
theorem keepAppS {K Kn : List EntS} {nw : List Out} {m6 m7 : Nat} {code : List Instr}
    (r : RunL parS 8 7 14 0 16 zN K [.lin (idOuts K ++ nw) m6 m7 code] (K ++ Kn)) {s₀ : State} (hc : Ctx parS s₀)
    (hk : KOk kFix s₀) {x y : Nat → Fin Spec.P384.p} (hH : HoldsS U 0 8 s₀ K x) (hy : ∀ i < Kn.length, outX x nw i = y i) :
    WP isa (.block (kpre m6 m7 ++ code)) s₀ fun s => VsL parS s₀ s ∧ Ctx parS s ∧ KOk kFix s ∧ HoldsS U 0 8 s K x ∧
      HoldsS U 0 8 s Kn y := by
  refine WP.mono (run_okL parL_S (by decide) (by decide) prodsS6 r hc hk hH
    (y := fun i => if i < K.length then x i else y (i - K.length)) fun i hi => ?_) fun s ⟨v, c, k, H⟩ => ⟨v, c, k, ?_⟩
  · show outX x (idOuts K ++ nw) i = _
    rw [outX_idOuts]
    by_cases h : i < K.length
    · simp only [h, ↓reduceIte]
    · simp only [h, ↓reduceIte]
      rw [List.length_append] at hi
      exact hy _ (by omega)
  · obtain ⟨h1, h2⟩ := H.app
    refine ⟨h1.congr fun i hi => by simp only [hi, ↓reduceIte], h2.congr fun i _ => ?_⟩
    simp only [show ¬(K.length + i < K.length) by omega, ↓reduceIte, Nat.add_sub_cancel_left]

/-- What the phase keeps: the context, the memory outside `zS`, and every general register but the scratch ones
and `rbx`. -/
structure PF (s₀ s : State) : Prop where
  ctx : Ctx parS s
  kk : KOk kFix s
  mem : Unch (s₀.gpr .rdi) zS s₀.mem s.mem
  gpr : ∀ r, scr r = false → r ≠ .rbx → s.gpr r = s₀.gpr r
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr

theorem PF.trans {s₀ s₁ s₂ : State} (h : PF s₀ s₁) (h' : PF s₁ s₂) : PF s₀ s₂ := by
  have hd : s₁.gpr .rdi = s₀.gpr .rdi := h.gpr _ rfl (by decide)
  refine ⟨h'.ctx, h'.kk, fun x hx => ?_, fun r hs hr => by rw [h'.gpr r hs hr, h.gpr r hs hr], by rw [h'.rd, h.rd],
    by rw [h'.wr, h.wr]⟩
  rw [h'.mem x (by rw [hd]; exact hx), h.mem x hx]

theorem PF.of_vs {s₀ s : State} (hc : Ctx parS s₀) (hk : KOk kFix s) (v : VsL parS s₀ s) : PF s₀ s :=
  ⟨Ctx.vsL parL_S hc v, hk, v.mem, fun r h _ => v.gpr r h, v.rd, v.wr⟩

theorem PF.of_loop {s₀ s : State} (hc : Ctx parS s₀) (L : LoopK s₀ s) : PF s₀ s := by
  have hm : Unch (s₀.gpr .rdi) zS s₀.mem s.mem := L.mem.mono fun w hw => List.mem_append_left _ hw
  have hc' : Ctx parS (vm s₀ s) := hc.vs parL_S.cst ⟨rfl, hm⟩
  refine ⟨ctx_congr hc' (by rw [L.rd]; rfl) (by rw [L.wr]; rfl) rfl fun b hb => ?_, L.kk, hm,
    L.gpr, L.rd, L.wr⟩
  rcases hb with rfl | rfl | hb
  · exact L.gpr _ rfl (by decide)
  · exact L.gpr _ rfl (by decide)
  · exact absurd rfl hb

theorem ctxQ_of {s : State} (hc : Ctx parS s) : Ctx parQ s := Ctx.zs (P := parS) (zs := zQ) (by decide) (by decide) hc

theorem vsS_of {s₀ s : State} (h : VsL parQ s₀ s) : VsL parS s₀ s := VsL.mono (P := parS) (zs := zQ) (by decide) h

/-- The `j`-th save, after the states before it. -/
theorem save_ok {j : Nat} (hj : j < 7) {S : PS Spec.P384.p} {s₀ : State} (hc : Ctx parS s₀) (hk : KOk kFix s₀)
    (hH : HoldsS U 0 8 s₀ ptK (psV (S.dbls (svN.getD j 0)))) (hP : HoldsS U 0 8 s₀ (svPre j) (svVal S)) :
    WP isa (.block (saveSt (svP.getD j 0))) s₀ fun s => PF s₀ s ∧
      HoldsS U 0 8 s ptK (psV (S.dbls (svN.getD j 0))) ∧ HoldsS U 0 8 s (svPre (j + 1)) (svVal S) := by
  have hA := holdsS_cat hH hP
  rw [ptK_length] at hA
  refine WP.mono (keepAppS (sv_run j hj) hc hk hA (y := psV (S.dbls (svN.getD j 0))) fun i hi => ?_)
    fun s ⟨v, c, k, H, A⟩ => ⟨PF.of_vs hc k v, ?_⟩
  · rw [outX_aO _ _ i (by rw [stK_len] at hi; exact hi)]; simp only [cat, show i < 8 by rw [stK_len] at hi; omega, ↓reduceIte]
  obtain ⟨H₁, P₁⟩ := holdsS_uncat (ptK_length ▸ H)
  refine ⟨H₁, ?_⟩
  rw [svPre_succ]
  refine (holdsS_cat P₁ A).congr fun i hi => ?_
  rw [List.length_append, svPre_length] at hi
  have hl := stK_len (svP.getD j 0)
  rw [hl] at hi
  simp only [cat, svPre_length, svVal]
  by_cases h : i < 4 * j
  · simp only [h, ↓reduceIte]
  · simp only [h, ↓reduceIte]
    rw [show i / 4 = j by omega, show (i - 4 * j) = i % 4 by omega]

theorem sl_of {j : Nat} (hj : j ≤ 7) : ∀ a ∈ svPre j, Slot 0 8 zP a.ent := fun a ha => sv_slot a (svPre_sub hj a ha)

/-- `n` doublings after a save, then the next save. -/
theorem loopSave {j n : Nat} (hj : j + 1 < 7) (hn : 1 ≤ n) (hn' : n < 2 ^ 31)
    (he : svN.getD (j + 1) 0 = svN.getD j 0 + n) {S : PS Spec.P384.p} {s₀ : State} (hc : Ctx parS s₀) (hk : KOk kFix s₀)
    (hH : HoldsS U 0 8 s₀ ptK (psV (S.dbls (svN.getD j 0)))) (hP : HoldsS U 0 8 s₀ (svPre (j + 1)) (svVal S))
    {c : Prog isa} {Q : State → Prop}
    (k : ∀ s, PF s₀ s → HoldsS U 0 8 s ptK (psV (S.dbls (svN.getD (j + 1) 0))) →
      HoldsS U 0 8 s (svPre (j + 2)) (svVal S) → WP isa c s Q) :
    WP isa (.seq (dblLoop n).inlineAll (.seq (.block (saveSt (svP.getD (j + 1) 0))) c)) s₀ Q := by
  refine WP.seq (WP.mono (dblLoop_ok hn hn' (sl_of (by omega)) (ctxQ_of hc) hk hH hP) fun s₁ ⟨L₁, H₁, P₁⟩ => ?_)
  rw [PS.dbls_add, ← he] at H₁
  have F₁ := PF.of_loop hc L₁
  refine WP.seq (WP.mono (save_ok hj F₁.ctx F₁.kk H₁ P₁) fun s ⟨F, H, P⟩ => k s (F₁.trans F) H P)

/-- The plane's phase, from `x R`, `y R`, `R⁻¹` and 1 in the slot at `pC`, and the bias: the states of `2^e` times
the entry's point for `e` = 0, 1, 64, 128, 192, 256, 320. -/
theorem c6plane_ok {X Y Ri : Fin Spec.P384.p} {s₀ : State} (hc : Ctx parS s₀) (hk : KOk kFix s₀)
    (hE : HoldsS U 0 8 s₀ P384Plane.entK (entV X Y Ri)) :
    WP isa Impl.Fe48.X86_64.P384C6.plane.inlineAll s₀ fun s => PF s₀ s ∧ HoldsS U 0 8 s (svPre 7) (svVal (entPS (X * Ri) (Y * Ri))) := by
  show WP isa (.seq entCode.inlineAll <| .seq (.block (saveSt 102)) <| .seq dblP.inlineAll <|
    .seq (.block (saveSt 110)) <| .seq (dblLoop 63).inlineAll <| .seq (.block (saveSt 118)) <|
    .seq (dblLoop 64).inlineAll <| .seq (.block (saveSt 126)) <| .seq (dblLoop 64).inlineAll <|
    .seq (.block (saveSt 135)) <| .seq (dblLoop 64).inlineAll <| .seq (.block (saveSt 143)) <|
    .seq (dblLoop 64).inlineAll (.block (saveSt 151))) s₀ _
  rw [entCode_eq]
  refine WP.seq (WP.mono (run_okL parL_S (by decide) (by decide) prodsS6 ent_run hc hk hE
    fun i hi => entX X Y Ri i hi) fun s₁ ⟨v₁, _, k₁, H₁⟩ => ?_)
  have F₁ := PF.of_vs hc k₁ v₁
  generalize entPS (X * Ri) (Y * Ri) = S at H₁ ⊢
  refine WP.seq (WP.mono (save_ok (j := 0) (S := S) (by decide) F₁.ctx F₁.kk H₁ holdsS_nil) fun s₂ ⟨F₂, H₂, P₂⟩ => ?_)
  refine WP.seq (WP.mono (dbl_okF (sl_of (j := 1) (by decide)) (ctxQ_of F₂.ctx) F₂.kk H₂ P₂)
    fun s₃ ⟨v₃, c₃, k₃, H₃, P₃⟩ => ?_)
  have F₃ := PF.of_vs F₂.ctx k₃ (vsS_of v₃)
  refine WP.seq (WP.mono (save_ok (j := 1) (S := S) (by decide) F₃.ctx F₃.kk H₃ P₃) fun s₄ ⟨F₄, H₄, P₄⟩ => ?_)
  have G := (F₁.trans F₂).trans (F₃.trans F₄)
  refine loopSave (j := 1) (by decide) (by decide) (by decide) rfl F₄.ctx F₄.kk H₄ P₄ fun s₅ F₅ H₅ P₅ => ?_
  refine loopSave (j := 2) (by decide) (by decide) (by decide) rfl F₅.ctx F₅.kk H₅ P₅ fun s₆ F₆ H₆ P₆ => ?_
  refine loopSave (j := 3) (by decide) (by decide) (by decide) rfl F₆.ctx F₆.kk H₆ P₆ fun s₇ F₇ H₇ P₇ => ?_
  refine loopSave (j := 4) (by decide) (by decide) (by decide) rfl F₇.ctx F₇.kk H₇ P₇ fun s₈ F₈ H₈ P₈ => ?_
  show WP isa (.seq (dblLoop 64).inlineAll (.block (saveSt (svP.getD 6 0)))) s₈ _
  refine WP.seq (WP.mono (dblLoop_ok (by decide) (by decide) (sl_of (j := 6) (by decide)) (ctxQ_of F₈.ctx) F₈.kk H₈ P₈)
    fun s₉ ⟨L₉, H₉, P₉⟩ => ?_)
  rw [PS.dbls_add] at H₉
  have F₉ := PF.of_loop F₈.ctx L₉
  refine WP.mono (save_ok (j := 6) (S := S) (by decide) F₉.ctx F₉.kk H₉ P₉) fun s ⟨F, _, P⟩ =>
    ⟨G.trans (F₅.trans (F₆.trans (F₇.trans (F₈.trans (F₉.trans F))))), P⟩

end VG.Proof.Fe48.X86_64.P384C6
