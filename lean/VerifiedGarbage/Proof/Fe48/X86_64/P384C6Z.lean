module

public import VerifiedGarbage.Proof.Fe48.X86_64.P384C6Win
public import VerifiedGarbage.Proof.Fe48.X86_64.P384ZMul
public import VerifiedGarbage.Impl.Fe48.X86_64.P384C6Z
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.Framework.CallLay
import VerifiedGarbage.Proof.X25519.X86_64.Iter

-- separate module: the plane's kernel checks with 512-bit products, which build in parallel with the comb's other
-- proofs (`Comb` needs only their statement)

/-!
# P-384's six-base comb with 512-bit products in its doublings

The plane's phase `P384C6Z.planeZ` is `P384C6.plane` with the doublings' products `P384Z.mulZI` (`plane_okZ`), so
the comb with it is the comb (`combWin_okCZ`). Those products read constants after the comb's lookup words: in
the window's static (`P384EcdhWin.ConstsAt`) they are at `r10` too (`ctxFZ`), and scalar code, the doublings and
the comb's other phases keep them. The entry and the saves are `P384C6`'s, under the constants they read
(`ctx_pre`).
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.P384C6Z

open VG VG.X86_64
open VG.Proof.P256.X86_64.Ifma
open VG.Proof.Fe48.X86_64 VG.Proof.Fe48.X86_64.P384N VG.Proof.Fe48.X86_64.P384Plane VG.Proof.Fe48.X86_64.P384C6
open VG.Impl.Fe48.X86_64.P384Plane VG.Impl.Fe48.X86_64.P384N VG.Impl.Fe48.X86_64.P384C6Z
open VG.Impl.Fe48.X86_64.P384Z (mulZI wordsZ)
open VG.Impl.Fe48.X86_64.P384C6 (entCode)
open VG.Impl.Fe48.X86_64.P384EcdhWin (constsWords)
open VG.Proof.Fe48.X86_64.P384Z (parZ kwLitZ prodsZ kwLitZ_eq)
open VG.Proof.Fe48.X86_64.P384EcdhWin (ConstsAt ctxF sep_far constsWords_small)
open VG.Proof.Mont.X86_64 (Scr)
open VG.Proof.X25519.X86_64 (Keeps)
open VG.Proof.Weierstrass (Unch)

/-! ## The constants -/

theorem kwLitZ_pre : kwLitZ = kwLitP ++ kwLitZ.drop kwLitP.length := by decide +kernel

theorem kwLitZ_len : kwLitP.length ≤ kwLitZ.length := by
  rw [kwLitZ_pre, List.length_append]; omega

theorem kwLitZ_getD {i : Nat} (hi : i < kwLitP.length) : kwLitZ.getD i 0 = kwLitP.getD i 0 := by
  rw [kwLitZ_pre, List.getD_eq_getElem?_getD, List.getElem?_append_left hi, ← List.getD_eq_getElem?_getD]

/-- A context with the 512-bit products' constants is one with the comb's. -/
theorem ctx_pre {zs : List (Nat × Nat)} {s : State} (h : Ctx { parZ with zs } s) : Ctx { parC with zs } s where
  win := h.win
  small := h.small
  rd := h.rd
  sep := h.sep
  crd d hd := h.crd d (show d + 32 ≤ 8 * kwLitZ.length by have : d + 32 ≤ 8 * kwLitP.length := hd; have := kwLitZ_len; omega)
  csep d hd := h.csep d (show d + 32 ≤ 8 * kwLitZ.length by
    have : d + 32 ≤ 8 * kwLitP.length := hd; have := kwLitZ_len; omega)
  cst i hi := (h.cst i (Nat.lt_of_lt_of_le hi kwLitZ_len)).trans (congrArg (BitVec.ofNat 64) (kwLitZ_getD hi))
  cb := h.cb

theorem kwLitZ_length : kwLitZ.length = constsWords.length := by rw [kwLitZ_eq, wordsZ, List.length_map]

theorem constsWords_getDZ {i : Nat} : constsWords.getD i 0 = BitVec.ofNat 64 (kwLitZ.getD i 0) := by
  rw [kwLitZ_eq, wordsZ, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases constsWords[i]? with
  | none => rfl
  | some w => exact ((BitVec.ofNat_toNat _ w).trans (BitVec.setWidth_eq w)).symm

/-- The whole working space, written, with the 512-bit products' constants. -/
def parFZ : Par := { parZ with zs := [(0, 8192)] }

theorem parFZ_cst : parFZ.cst = kwLitZ := rfl

/-- The context of the comb's vector phases, with the 512-bit products' constants. -/
theorem ctxFZ {base T : Addr} {s : State} (hs : Scr s base 8192) (h10 : s.gpr .r10 = T) (hC : ConstsAt base T s) :
    Ctx parFZ s where
  win := (ctxF hs h10 hC).win
  small := by decide
  rd b d _ _ h := absurd h (by show ¬ d + 32 ≤ 0; omega)
  sep b d _ _ h := absurd h (by show ¬ d + 32 ≤ 0; omega)
  crd d hd := by
    have hd' : d + 32 ≤ 8 * kwLitZ.length := parFZ_cst ▸ hd
    replace hd : d + 32 ≤ 8 * constsWords.length := by rw [← kwLitZ_length]; exact hd'
    show InRegions _ (s.gpr .r10 + _) 32
    rw [h10]
    exact CallLay.inRegions_sub hC.mem.rd hd (by have := constsWords_small; omega)
  csep d hd z hz := by
    have hd' : d + 32 ≤ 8 * kwLitZ.length := parFZ_cst ▸ hd
    replace hd : d + 32 ≤ 8 * constsWords.length := by rw [← kwLitZ_length]; exact hd'
    have hz : z = (0, 8192) := List.mem_singleton.1 hz
    subst hz
    show Mem.Sep (s.gpr .r10 + _) 32 (s.gpr .rdi + _) 8192
    rw [h10, hs.rdi]
    exact sep_far hC.nowrap hs.nowrap hC.far hd (by decide)
  cst i hi := by
    have hi' : i < kwLitZ.length := parFZ_cst ▸ hi
    show s.mem.readW (s.gpr .r10 + _) 64 = BitVec.ofNat 64 (kwLitZ.getD i 0)
    rw [h10, hC.mem.val i (by rw [← kwLitZ_length]; exact hi'), constsWords_getDZ]
  cb := by decide

/-! ## The doubling -/

/-- The working space's parts of `P384Plane` and `P384C6Plane`, with the 512-bit products' constants. -/
def parPZ : Par := { parZ with zs := zP }
def parQZ : Par := { parZ with zs := zQ }
def parSZ : Par := { parZ with zs := zS }

theorem kwLitZ_four : 4 ≤ kwLitZ.length := Nat.le_trans (by decide +kernel : 4 ≤ kwLitP.length) kwLitZ_len

theorem parL_PZ : ParL parPZ := ⟨kwLitZ_four, rfl, fun _ _ => rfl⟩
theorem parL_QZ : ParL parQZ := ⟨kwLitZ_four, rfl, fun _ _ => rfl⟩
theorem parL_SZ : ParL parSZ := ⟨kwLitZ_four, rfl, fun _ _ => rfl⟩

/-- A step's effects on the working space are those on its parts, whatever the constants. -/
theorem vsL_cst {P Q : Par} (hz : P.zs = Q.zs) {s₀ s : State} (h : VsL P s₀ s) : VsL Q s₀ s :=
  ⟨h.eq, h.gpr, h.kreg, hz ▸ h.mem⟩

theorem prodsPZ : ProdsS parPZ Spec.P384.p 8 8 U 7 14 0 zN sqrNI mulZI := prodsZ (by decide)

theorem dbl_runZ : RunL parPZ 8 7 14 0 16 zN ptK dblL ptK := by decide +kernel

theorem dblCodeZ_eq : dblPZ.inlineAll = seqCL sqrNI mulZI dblL := by kernel_rfl

/-- One doubling. -/
theorem dblZ_ok {S : PS Spec.P384.p} {s₀ : State} (hc : Ctx parPZ s₀) (hk : KOk kFix s₀)
    (hH : HoldsS U 0 8 s₀ ptK (psV S)) :
    WP isa dblPZ.inlineAll s₀ fun s => VsL parPZ s₀ s ∧ Ctx parPZ s ∧ KOk kFix s ∧ HoldsS U 0 8 s ptK (psV S.dbl) := by
  rw [dblCodeZ_eq]
  exact run_okL parL_PZ (by decide) (by decide) prodsPZ dbl_runZ hc hk hH fun i hi => P384Plane.dblX S i hi

theorem ctxPZ_of {s : State} (hc : Ctx parQZ s) : Ctx parPZ s :=
  Ctx.zs (P := parQZ) (zs := zP) (by decide) (by decide) hc

theorem vsQZ_of {s₀ s : State} (h : VsL parPZ s₀ s) : VsL parQZ s₀ s := VsL.mono (P := parQZ) (zs := zP) (by decide) h

/-- One doubling, keeping other elements in slots and the 512-bit products' constants. -/
theorem dblZ_okF {S : PS Spec.P384.p} {s₀ : State} {Sv : List EntS} (hS : ∀ a ∈ Sv, Slot 0 8 zP a.ent)
    {sv : Nat → Fin Spec.P384.p} (he : Ctx parQZ s₀) (hc : Ctx parQ s₀) (hk : KOk kFix s₀)
    (hH : HoldsS U 0 8 s₀ ptK (psV S)) (hV : HoldsS U 0 8 s₀ Sv sv) :
    WP isa dblPZ.inlineAll s₀ fun s => VsL parQ s₀ s ∧ Ctx parQ s ∧ KOk kFix s ∧ HoldsS U 0 8 s ptK (psV S.dbl) ∧
      HoldsS U 0 8 s Sv sv ∧ Ctx parQZ s :=
  WP.mono (dblZ_ok (ctxPZ_of he) hk hH) fun _ ⟨v, _, k, H⟩ =>
    ⟨vsQ_of (vsL_cst (P := parPZ) (Q := P384Plane.parP) rfl v), Ctx.vsL parL_Q hc (vsQ_of (vsL_cst (P := parPZ) (Q := P384Plane.parP) rfl v)), k, H, keepS (vsL_cst (P := parPZ) (Q := P384Plane.parP) rfl v) hS hV,
      Ctx.vsL parL_QZ he (vsQZ_of v)⟩

/-- Scalar code that keeps all but `rbx` keeps the context. -/
theorem ctxZ_keeps {s t : State} (hc : Ctx parQZ s) (k : Keeps [.rbx] s t) : Ctx parQZ t :=
  ctx_of_cst (fun _ => rfl) hc (k.1 _ (by decide)) (k.1 _ (by decide)) k.2.2.1 k.2.2.2 fun _ _ => by rw [k.2.1]

/-- `n` doublings, keeping other elements in slots and the 512-bit products' constants. -/
theorem dblLoopZ_ok {n : Nat} (hn : 1 ≤ n) (hn' : n < 2 ^ 31) {S : PS Spec.P384.p} {s₀ : State} {Sv : List EntS}
    (hS : ∀ a ∈ Sv, Slot 0 8 zP a.ent) {sv : Nat → Fin Spec.P384.p} (he : Ctx parQZ s₀) (hc : Ctx parQ s₀)
    (hk : KOk kFix s₀) (hH : HoldsS U 0 8 s₀ ptK (psV S)) (hV : HoldsS U 0 8 s₀ Sv sv) :
    WP isa (dblLoopG dblPZ n).inlineAll s₀ fun s =>
      LoopK s₀ s ∧ HoldsS U 0 8 s ptK (psV (S.dbls n)) ∧ HoldsS U 0 8 s Sv sv ∧ Ctx parQZ s :=
  dblLoopG_ok (E := Ctx parQZ) ctxZ_keeps (fun he hc hk hH hV => dblZ_okF hS he hc hk hH hV) hn hn' he hc hk hH hV

/-! ## The plane -/

theorem ctxSZ_of_pf {s₀ s : State} (hc : Ctx parSZ s₀) (F : PF s₀ s) : Ctx parSZ s := by
  have hc' : Ctx parSZ (vm s₀ s) := hc.vs parL_SZ.cst ⟨rfl, F.mem⟩
  refine ctx_congr hc' (by rw [F.rd]; rfl) (by rw [F.wr]; rfl) rfl fun b hb => ?_
  rcases hb with rfl | rfl | hb
  · exact F.gpr _ rfl (by decide)
  · exact F.gpr _ rfl (by decide)
  · exact absurd rfl hb

theorem ctxQZ_of {s : State} (hc : Ctx parSZ s) : Ctx parQZ s :=
  Ctx.zs (P := parSZ) (zs := zQ) (by decide) (by decide) hc

/-- `n` doublings after a save, then the next save. -/
theorem loopSaveZ {j n : Nat} (hj : j + 1 < 7) (hn : 1 ≤ n) (hn' : n < 2 ^ 31)
    (he : svN.getD (j + 1) 0 = svN.getD j 0 + n) {S : PS Spec.P384.p} {s₀ : State} (hz : Ctx parSZ s₀)
    (hc : Ctx parS s₀) (hk : KOk kFix s₀) (hH : HoldsS U 0 8 s₀ ptK (psV (S.dbls (svN.getD j 0))))
    (hP : HoldsS U 0 8 s₀ (svPre (j + 1)) (svVal S)) {c : Prog isa} {Q : State → Prop}
    (k : ∀ s, PF s₀ s → Ctx parSZ s → HoldsS U 0 8 s ptK (psV (S.dbls (svN.getD (j + 1) 0))) →
      HoldsS U 0 8 s (svPre (j + 2)) (svVal S) → WP isa c s Q) :
    WP isa (.seq (dblLoopG dblPZ n).inlineAll (.seq (.block (saveSt (svP.getD (j + 1) 0))) c)) s₀ Q := by
  refine WP.seq (WP.mono (dblLoopZ_ok hn hn' (sl_of (by omega)) (ctxQZ_of hz) (ctxQ_of hc) hk hH hP)
    fun s₁ ⟨L₁, H₁, P₁, _⟩ => ?_)
  rw [PS.dbls_add, ← he] at H₁
  have F₁ := PF.of_loop hc L₁
  have Z₁ := ctxSZ_of_pf hz F₁
  refine WP.seq (WP.mono (VG.Proof.Fe48.X86_64.P384C6.save_ok hj F₁.ctx F₁.kk H₁ P₁) fun s ⟨F, H, P⟩ =>
    k s (F₁.trans F) (ctxSZ_of_pf Z₁ F) H P)

/-- The plane's phase with 512-bit products: `c6plane_ok`'s states. -/
theorem c6planeZ_ok {X Y Ri : Fin Spec.P384.p} {s₀ : State} (hz : Ctx parSZ s₀) (hc : Ctx parS s₀)
    (hk : KOk kFix s₀) (hE : HoldsS U 0 8 s₀ P384Plane.entK (entV X Y Ri)) :
    WP isa planeZ.inlineAll s₀ fun s => PF s₀ s ∧ HoldsS U 0 8 s (svPre 7) (svVal (entPS (X * Ri) (Y * Ri))) := by
  show WP isa (.seq entCode.inlineAll <| .seq (.block (saveSt 102)) <| .seq dblPZ.inlineAll <|
    .seq (.block (saveSt 110)) <| .seq (dblLoopG dblPZ 63).inlineAll <| .seq (.block (saveSt 118)) <|
    .seq (dblLoopG dblPZ 64).inlineAll <| .seq (.block (saveSt 126)) <| .seq (dblLoopG dblPZ 64).inlineAll <|
    .seq (.block (saveSt 135)) <| .seq (dblLoopG dblPZ 64).inlineAll <| .seq (.block (saveSt 143)) <|
    .seq (dblLoopG dblPZ 64).inlineAll (.block (saveSt 151))) s₀ _
  rw [entCode_eq]
  refine WP.seq (WP.mono (run_okL parL_S (by decide) (by decide) prodsS6 ent_run hc hk hE
    fun i hi => entX X Y Ri i hi) fun s₁ ⟨v₁, _, k₁, H₁⟩ => ?_)
  have F₁ := PF.of_vs hc k₁ v₁
  have Z₁ := ctxSZ_of_pf hz F₁
  generalize entPS (X * Ri) (Y * Ri) = S at H₁ ⊢
  refine WP.seq (WP.mono (VG.Proof.Fe48.X86_64.P384C6.save_ok (j := 0) (S := S) (by decide) F₁.ctx F₁.kk H₁ holdsS_nil) fun s₂ ⟨F₂, H₂, P₂⟩ => ?_)
  have Z₂ := ctxSZ_of_pf Z₁ F₂
  refine WP.seq (WP.mono (dblZ_okF (sl_of (j := 1) (by decide)) (ctxQZ_of Z₂) (ctxQ_of F₂.ctx) F₂.kk H₂ P₂)
    fun s₃ ⟨v₃, c₃, k₃, H₃, P₃, _⟩ => ?_)
  have F₃ := PF.of_vs F₂.ctx k₃ (vsS_of v₃)
  have Z₃ := ctxSZ_of_pf Z₂ F₃
  refine WP.seq (WP.mono (VG.Proof.Fe48.X86_64.P384C6.save_ok (j := 1) (S := S) (by decide) F₃.ctx F₃.kk H₃ P₃) fun s₄ ⟨F₄, H₄, P₄⟩ => ?_)
  have Z₄ := ctxSZ_of_pf Z₃ F₄
  have G := (F₁.trans F₂).trans (F₃.trans F₄)
  refine loopSaveZ (j := 1) (by decide) (by decide) (by decide) rfl Z₄ F₄.ctx F₄.kk H₄ P₄ fun s₅ F₅ Z₅ H₅ P₅ => ?_
  refine loopSaveZ (j := 2) (by decide) (by decide) (by decide) rfl Z₅ F₅.ctx F₅.kk H₅ P₅ fun s₆ F₆ Z₆ H₆ P₆ => ?_
  refine loopSaveZ (j := 3) (by decide) (by decide) (by decide) rfl Z₆ F₆.ctx F₆.kk H₆ P₆ fun s₇ F₇ Z₇ H₇ P₇ => ?_
  refine loopSaveZ (j := 4) (by decide) (by decide) (by decide) rfl Z₇ F₇.ctx F₇.kk H₇ P₇ fun s₈ F₈ Z₈ H₈ P₈ => ?_
  show WP isa (.seq (dblLoopG dblPZ 64).inlineAll (.block (saveSt (svP.getD 6 0)))) s₈ _
  refine WP.seq (WP.mono (dblLoopZ_ok (by decide) (by decide) (sl_of (j := 6) (by decide)) (ctxQZ_of Z₈)
    (ctxQ_of F₈.ctx) F₈.kk H₈ P₈) fun s₉ ⟨L₉, H₉, P₉, _⟩ => ?_)
  rw [PS.dbls_add] at H₉
  have F₉ := PF.of_loop F₈.ctx L₉
  refine WP.mono (VG.Proof.Fe48.X86_64.P384C6.save_ok (j := 6) (S := S) (by decide) F₉.ctx F₉.kk H₉ P₉) fun s ⟨F, _, P⟩ =>
    ⟨G.trans (F₅.trans (F₆.trans (F₇.trans (F₈.trans (F₉.trans F))))), P⟩

theorem plane_okZ : PlaneOk planeZ := fun hT hc hk hE =>
  c6planeZ_ok (Ctx.zs (P := parFZ) (zs := zS) (by decide) (by decide) (ctxFZ hT.scr hT.r10 hT.cs)) hc hk hE

end VG.Proof.Fe48.X86_64.P384C6Z
