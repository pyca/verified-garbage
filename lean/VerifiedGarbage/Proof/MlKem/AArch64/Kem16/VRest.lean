module

public import VerifiedGarbage.Proof.MlKem.AArch64.VecCodec.Codecs
public import VerifiedGarbage.Proof.MlKem.AArch64.Optimized.PrfUsing
public import VerifiedGarbage.Impl.MlKem.AArch64.Kem16
public import VerifiedGarbage.Proof.MlKem.AArch64.Optimized.DotSpec
public import VerifiedGarbage.Proof.MlKem.AArch64.Optimized.TransformTables
import VerifiedGarbage.Proof.Framework.AArch64.Syms
public import VerifiedGarbage.Proof.MlKem.AArch64.Noise.Layout
public import VerifiedGarbage.Proof.MlKem.AArch64.KemEnc
public import VerifiedGarbage.Impl.MlKem.AArch64.NoiseWith
public import VerifiedGarbage.Impl.MlKem.AArch64.Ntt16.ReadonlyCalls
public import VerifiedGarbage.Proof.MlKem.AArch64.Dot.Table
public import VerifiedGarbage.Impl.MlKem.AArch64.Noise
public import VerifiedGarbage.Proof.MlKem.AArch64.Lay
import VerifiedGarbage.Proof.MlKem.AArch64.KemCommon
public import VerifiedGarbage.Proof.MlKem.AArch64.Coeff16
import VerifiedGarbage.Proof.Rc4.AArch64.Vec
import VerifiedGarbage.Proof.Sha3.AArch64.Sums
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.MlKem.AArch64.NttVec
public import VerifiedGarbage.Proof.MlKem.Kpke16Contract
import VerifiedGarbage.Proof.MlKem.AArch64.Ntt16.Halves
import VerifiedGarbage.Proof.MlKem.PolyW
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.MlKem.Arith
public import VerifiedGarbage.Proof.MlKem.AArch64.Wp
public import VerifiedGarbage.Proof.MlKem.Mem
public import VerifiedGarbage.Proof.MlKem.AArch64.KemOps
public import VerifiedGarbage.Impl.MlKem.AArch64.Hybrid
public import VerifiedGarbage.Impl.MlKem.AArch64.Ops16
public import VerifiedGarbage.Proof.Sha3.AArch64.Neon.X2Lit
public import Init.Data.List.Basic
public import VerifiedGarbage.Impl.MlKem.AArch64.Kem
public import VerifiedGarbage.Proof.MlKem.KPke

/-! ### `MlKem.AArch64.Optimized.Lists`, which this module and modules that import it used -/

section

/-! # Symbol preservation through lists of sequential operations -/

@[expose] public section
namespace VG.Proof.MlKem.AArch64.WPs
open VG VG.AArch64

theorem mono_syms : ∀{cs : List (Prog isa)} {s : State} {Q R : State → Prop},
    WPs cs s Q → (∀t, Q t → t.syms=s.syms → R t) → WPs cs s R
  | [],s,_,_,h,k => k s h rfl
  | _::_,_,_,_,h,k => WP.mono_syms h fun _ ht hs =>
      mono_syms ht (fun u hu hu' => k u hu (hu'.trans hs))

end VG.Proof.MlKem.AArch64.WPs

end

end

/-! ### `MlKem.AArch64.Optimized.KemReady`, which this module and modules that import it used -/

section

/-! # The terms of the fused dot product of `ŝ` and `û'` and their sum -/

@[expose] public section
namespace VG.Proof.MlKem.AArch64.Kem
open VG VG.AArch64 VG.Impl.MlKem.AArch64 VG.Impl.MlKem.AArch64.KEM VG.Proof.MlKem.AArch64
open VG.Spec.MlKem
variable {P : KemLay} {L : Layout}

def decodedTerms (P : KemLay) : List (Nat × Nat) :=
  (List.range P.k).map fun j => (aOff P 0 j,yOff P j)

theorem decodedTerms_eq (P : KemLay) :
    decodedTerms P = (DotW.rowTerms P.k 544 544).map fun fg => (aOff P 0 0 + fg.1, yOff P 0 + fg.2) := by
  simp only [decodedTerms, DotW.rowTerms, List.map_map]
  refine List.map_congr_left fun j _ => ?_
  simp only [Function.comp, aOff, yOff, Prod.mk.injEq]
  constructor <;> omega

def decodedF (T : Nat → Poly) (fg : Nat × Nat) : Poly := T ((fg.1-AH)/544)
def decodedG (P : KemLay) (Y : Nat → Poly) (fg : Nat × Nat) : Poly := Y ((fg.2-YH P)/544)

theorem decoded_sum (T Y : Nat → Poly) :
    Dot.polySum (decodedTerms P) (decodedF T) (decodedG P Y)=KPke.dotK T Y P.k := by
  apply Optimized.polySum_dotK
  · intro j hj; simp [decodedF,aOff]
  · intro j hj; simp [decodedG,yOff]

end VG.Proof.MlKem.AArch64.Kem

end

end

/-! ### `MlKem.AArch64.Optimized.KemVDecode`, which this module and modules that import it used -/

section

/-! ### `MlKem.AArch64.Optimized.KemVInv`, which this module and modules that import it used -/

section

/-! # Encryption after the consumed matrix may be reused for decoded keys -/

@[expose] public section
namespace VG.Proof.MlKem.AArch64.Kem
open VG VG.AArch64 VG.Impl.MlKem.AArch64 VG.Impl.MlKem.AArch64.KEM VG.Proof.MlKem.AArch64
open VG.Spec.MlKem
open VG.Spec.Sha3 (bytesAt)
variable {P : KemLay} {L : Layout}

/-- A region apart from what `VInv` describes. -/
def VFar (P : KemLay) (L : Layout) (s₀ : State) (kC co nY nU : Nat) (r : Region) : Prop :=
  (R (kA s₀) L.sc RB 32).Disjoint r ∧ (R (kA s₀) L.sc MB 32).Disjoint r ∧
    (R (kA s₀) L.sc (YH P) (544 * nY)).Disjoint r ∧
    (R (kA s₀) (L.slot kC) co (32 * P.du * nU)).Disjoint r ∧ ∃ r' ∈ encW P L s₀ kC co, Region.Sub r r'

theorem Far.vfar {s₀ : State} {kC co nY nU : Nat} {r : Region}
    (h : Far P L s₀ kC co nY nU r) : VFar P L s₀ kC co nY nU r :=
  ⟨h.1,h.2.1,h.2.2.2⟩

end VG.Proof.MlKem.AArch64.Kem

end

end

/-! # Decode the public vector after the matrix has been consumed -/

@[expose] public section
namespace VG.Proof.MlKem.AArch64.Kem
open VG VG.AArch64 VG.Impl.MlKem.AArch64 VG.Impl.MlKem.AArch64.KEM VG.Proof.MlKem.AArch64
open VG.Spec.MlKem
open VG.Spec.Sha3 (bytesAt)
variable {P : KemLay} {L : Layout}

theorem firstRow_vfar {s₀ : State} (hp : Pre P L s₀) {kE eo kC co : Nat}
    (A : EncArgs P L kE eo kC co) :
    VFar P L s₀ kC co P.k P.k (R (kA s₀) L.sc AH (544*P.k)) := by
  have hw := hp.wf
  have hkk := Nat.mul_le_mul_right P.k hw.facts.1
  simp only [Nat.one_mul] at hkk
  have fit : AH+544*P.k≤SV P+48 := by lom
  refine ⟨sdisj hp (by lom) fit (.inl (by lom)),sdisj hp (by lom) fit (.inl (by lom)),
    sdisj hp (by lom) fit (.inr (by lom)),?_,?_⟩
  · have fc : co+32*P.du*P.k≤L.len (L.slot kC) := by
      have := A.fC; have := Nat.mul_assoc 32 P.du P.k; lom
    refine hp.args.rdisj (hp.lt A.hkC) hp.scb fc (hp.fs fit) (.inr (.inr hp.scw)) ?_
    rcases A.sC with hh | hh
    · exact .inl hh
    · exact .inr (.inr (by rw [hh]; lom))
  · exact ⟨R (kA s₀) L.sc PB (SV P-PB),by simp [encW],R.sub2 (by lom) (by lom)⟩

end VG.Proof.MlKem.AArch64.Kem

end

end

/-! ### `MlKem.AArch64.Kem16.URow`, which this module and modules that import it used -/

section

/-! ### `MlKem.AArch64.Kem16.Ops`, which this module and modules that import it used -/

section

/-! # The building blocks of the 16-bit `encaps` and `decaps`

As `KemOps.lean`, for the blocks of `Impl.MlKem.AArch64.Kem16` on polynomials
stored with 16 bits in the first half of a buffer of `scratch`: the fused dot
product (`fusedW_ok`), the transforms (`nttW_ok`, `invW_ok`), the sum (`addW_read_ok`),
and the codecs that write bytes (`encOut_at`) and polynomials (`decOut_at`). Each keeps `KB` and
`x24` and changes only its whole 544-byte buffers, or the bytes written. -/

@[expose] public section

namespace VG.Proof.MlKem.AArch64.Kem

open VG VG.AArch64 VG.Impl.MlKem.AArch64 VG.Impl.MlKem.AArch64.KEM VG.Proof.MlKem.AArch64
open VG.Spec.MlKem
open VG.Spec.Sha3 (bytesAt)
open VG.Proof.MlKem.AArch64.DotW (half_sub)

variable {P : KemLay} {L : Layout}

theorem fusedW_ok {s₀ s : State} (hp : Pre P L s₀) {off : Nat} (ho : PO P off)
    (hk : KB P L s₀ s) (terms : List (Nat × Nat)) {f0 g0 k sf sg : Nat} (hf0 : f0 < 65536) (hg0 : g0 < 65536)
    (hT : terms = (DotW.rowTerms k sf sg).map fun fg => (f0 + fg.1, g0 + fg.2)) {F G : (Nat × Nat) → Poly}
    (hd : DotW.LoopDataW s .x27 .x27 (s.gpr .x27+BitVec.ofNat 64 off) (s.syms "VG_MLKEM_GAMMA") terms
      F G) :
    WP isa (DotW.rowDot .x27 .x27 .x27 off f0 g0 k sf sg terms) s fun t =>
      KB P L s₀ t ∧ Frame [R (kA s₀) L.sc off 544] s.mem t.mem ∧
      PolyIsDot t.mem (sA L s₀ off) (Dot.polySum terms F G) ∧ t.gpr .x24 = s.gpr .x24 := by
  have hw := hp.wf
  have hoff := ho.le
  refine WP.mono (DotW.rowDot_ok (by decide) (by simp [DotW.Bases]) (by decide) (by decide) (by decide) (by kom) hf0 hg0 hT hd) fun t ⟨kt,ft,pt⟩ => ?_
  rw [e28 hk] at ft pt
  obtain ft' : Frame [R (kA s₀) L.sc off 544] s.mem t.mem :=
    ft.sub fun r hr => ⟨_, List.mem_singleton_self _, by rw [List.mem_singleton.mp hr]; exact half_sub _⟩
  exact ⟨hk.frame kt ft' (by decide) (fun r hr => by
    rw [List.mem_singleton.mp hr]; exact ho.safe hp),ft',pt,kt.get .x24 (by decide)⟩

/-- `fusedW_ok` with the first factors at a base register `bf`. -/
theorem fusedWB_ok {s₀ s : State} (hp : Pre P L s₀) {off : Nat} (ho : PO P off)
    (hk : KB P L s₀ s) {bf : Reg} (hbf : bf = .x27 ∨ bf = .x19) (terms : List (Nat × Nat)) {f0 g0 k sf sg : Nat}
    (hf0 : f0 < 65536) (hg0 : g0 < 65536)
    (hT : terms = (DotW.rowTerms k sf sg).map fun fg => (f0 + fg.1, g0 + fg.2)) {F G : (Nat × Nat) → Poly}
    (hd : DotW.LoopDataW s bf .x27 (s.gpr .x27+BitVec.ofNat 64 off) (s.syms "VG_MLKEM_GAMMA") terms
      F G) :
    WP isa (DotW.rowDot .x27 bf .x27 off f0 g0 k sf sg terms) s fun t =>
      KB P L s₀ t ∧ Frame [R (kA s₀) L.sc off 544] s.mem t.mem ∧
      PolyIsDot t.mem (sA L s₀ off) (Dot.polySum terms F G) ∧ t.gpr .x24 = s.gpr .x24 := by
  have hw := hp.wf
  have hoff := ho.le
  refine WP.mono (DotW.rowDot_ok (by decide) (by rcases hbf with rfl | rfl <;> simp [DotW.Bases])
    (by rcases hbf with rfl | rfl <;> decide) (by decide) (by decide) (by kom) hf0 hg0 hT hd) fun t ⟨kt,ft,pt⟩ => ?_
  rw [e28 hk] at ft pt
  obtain ft' : Frame [R (kA s₀) L.sc off 544] s.mem t.mem :=
    ft.sub fun r hr => ⟨_, List.mem_singleton_self _, by rw [List.mem_singleton.mp hr]; exact half_sub _⟩
  exact ⟨hk.frame kt ft' (by decide) (fun r hr => by
    rw [List.mem_singleton.mp hr]; exact ho.safe hp),ft',pt,kt.get .x24 (by decide)⟩

theorem nttW_ok {s₀ s : State} (hp : Pre P L s₀) {off : Nat} (ho : PO P off)
    (hk : KB P L s₀ s) {F : Poly} (pf : PolyIsW 16 s.mem (sA L s₀ off) F) (ht : Optimized.TransformTables s) :
    WP isa (Ntt16.Readonly.nttAtWithW off NS) s fun t =>
      KB P L s₀ t ∧ Frame [R (kA s₀) L.sc off 544,R (kA s₀) L.sc NS 544] s.mem t.mem ∧
      PolyIsNtt t.mem (sA L s₀ off) (ntt F) ∧ t.gpr .x24 = s.gpr .x24 := by
  have hw := hp.wf
  obtain hc := covers_cons (cov_s hp hk ho.le) (cov_s hp hk (o:=NS) (l:=544) (by kom))
  obtain hc' := cov_s hp hk (o:=off) (l:=512) (by have := ho.le; omega_using [this])
  refine WP.mono (Ntt16.nttAtWithW_ok (by obtain ⟨_,hh⟩:=ho; kom)
    (by rw [e28 hk]) pf hc' (ht.forward.ready hc)) fun t ⟨kt,pt⟩ => ?_
  obtain kt' : Kept [R (kA s₀) L.sc off 544,R (kA s₀) L.sc NS 544] s t := kt.sub fun r hh => by
    rw [List.mem_singleton.1 hh]
    exact ⟨_, List.mem_cons_self .., half_sub _⟩
  refine ⟨hk.call kt' ?_,kt'.frame,pt,kt.cs _ (by decide) (by decide)⟩
  intro r hh
  rcases mem2' hh with rfl|rfl
  · exact ho.safe hp
  · exact safe_scr hp (by kom)

theorem invW_ok {s₀ s : State} (hp : Pre P L s₀) {off : Nat} (ho : PO P off)
    (hk : KB P L s₀ s) {F : Poly} (pf : PolyIsDot s.mem (sA L s₀ off) F) (ht : Optimized.TransformTables s) :
    WP isa (Ntt16.Readonly.nttInvAtWithW off NS) s fun t =>
      KB P L s₀ t ∧ Frame [R (kA s₀) L.sc off 544,R (kA s₀) L.sc NS 544] s.mem t.mem ∧
      PolyIsInv t.mem (sA L s₀ off) (nttInv F) ∧
      t.gpr .x24 = s.gpr .x24 := by
  have hw := hp.wf
  obtain hc := covers_cons (cov_s hp hk ho.le) (cov_s hp hk (o:=NS) (l:=544) (by kom))
  obtain hc' := cov_s hp hk (o:=off) (l:=512) (by have := ho.le; omega_using [this])
  refine WP.mono (Ntt16.nttInvAtWithW_ok (by obtain ⟨_,hh⟩:=ho; kom)
    (by rw [e28 hk]) pf hc' (ht.inverse.ready hc)) fun t ⟨kt,pt⟩ => ?_
  obtain kt' : Kept [R (kA s₀) L.sc off 544,R (kA s₀) L.sc NS 544] s t := kt.sub fun r hh => by
    rw [List.mem_singleton.1 hh]
    exact ⟨_, List.mem_cons_self .., half_sub _⟩
  refine ⟨hk.call kt' ?_,kt'.frame,pt,kt.cs _ (by decide) (by decide)⟩
  intro r hh
  rcases mem2' hh with rfl|rfl
  · exact ho.safe hp
  · exact safe_scr hp (by kom)

theorem addW_read_ok {s₀ : State} (hp : Pre P L s₀) {f g : Nat} (hf : PO P f) (hg : g+544 ≤ P.scl)
    (d : f + 544 ≤ g ∨ g + 544 ≤ f) {s : State} (hk : KB P L s₀ s)
    {F G : Poly} {l u l' u' : Int} (pf : PolyIsS l u s.mem (sA L s₀ f) F) (pg : PolyIsS l' u' s.mem (sA L s₀ g) G)
    (hl : -32768 ≤ l + l') (hu : u + u' < 32768) :
    WP isa (Kem16.addWAt f g) s fun s' => KB P L s₀ s' ∧ Frame [R (kA s₀) L.sc f 544] s.mem s'.mem ∧
      PolyIsS (l + l') (u + u') s'.mem (sA L s₀ f) (add F G) ∧
      s'.gpr .x24 = s.gpr .x24 := by
  have ff := hf.le
  obtain fg : g+544 ≤ L.len L.sc := by rw [hp.scl]; exact hg
  refine WP.seq (wp_ptrTo (by decide) (by kom) fun s₁ h₁ e₁ => wp_ptrTo' (by decide) (by kom)
    fun s₂ h₂ e₂ => ?_)
  obtain kb₂ := hk.block (h₁.trans h₂).keep (by rw [h₂.mem, h₁.mem]) (by decide)
  obtain m₂ : s₂.mem = s.mem := by rw [h₂.mem, h₁.mem]
  obtain x0 : s₂.gpr .x0 = sA L s₀ f := by rw [h₂.get .x0, e₁, e28 hk]
  obtain x1 : s₂.gpr .x1 = sA L s₀ g := by rw [e₂, h₁.get .x27, e28 hk]
  obtain cw := cov_s hp kb₂ ff
  obtain cr := cov_r hp kb₂ hp.scb fg
  refine WP.mono (AddSubW.addW_ok (F := F) (G := G) ⟨fun j hj => ?_, fun j hj => ?_, ?_, ?_, ?_, hl, hu⟩) fun s₃ ⟨k₃,f₃,p₃⟩ => ?_
  · rw [x0]; exact cw _ _ (in_regions (List.mem_singleton_self _) (contains_off (by omega_using [hj]) (by decide)))
  · rw [x1]; exact cr _ _ (in_regions (List.mem_singleton_self _) (contains_off (by omega_using [hj]) (by decide)))
  · rw [x0, x1]
    exact ((hp.args.rdisj hp.scb hp.scb (hp.fs ff) fg (.inl rfl) (.inr d)).sub_left (half_sub _)).sub_right
      (half_sub _)
  · rw [x0, m₂]; exact pf
  · rw [x1, m₂]; exact pg
  rw [x0] at p₃
  rw [x0] at f₃
  obtain f₃' : Frame [R (kA s₀) L.sc f 544] s₂.mem s₃.mem :=
    f₃.sub fun r hr => ⟨_, List.mem_singleton_self _, by rw [List.mem_singleton.mp hr]; exact half_sub _⟩
  refine ⟨kb₂.frame k₃ f₃' (by decide) fun r hr => by rw [List.mem_singleton.mp hr]; exact hf.safe hp,
    by rw [← m₂]; exact f₃', p₃, by rw [k₃.get .x24 (by decide), h₂.get .x24, h₁.get .x24]⟩

/-- The bytes `[o, o + 32d)` that a codec writes in the buffer of `slot k`. -/
theorem encOut_at {s₀ : State} (hp : Pre P L s₀) {code : Prog isa} {name : String} {B : List Byte} {F G : Poly}
    {N f g k o : Nat} {h : Int → Int → Int} {l u l' u' : Int}
    (hc : ∀ {s : State}, VecCodec.Enc2 h s F G N → WP isa (.call name code) s (VecCodec.Wrote N s (s.gpr .x2) B))
    (hf : PO P f) (hg : g + 544 ≤ P.scl) (hk4 : k < 4) (hw : L.nrd ≤ L.slot k) (fo : o + N ≤ L.len (L.slot k))
    (hs : L.slot k ≠ L.sc ∨ (o + N ≤ SV P ∧ (o + N ≤ f ∨ f + 544 ≤ o) ∧ (o + N ≤ g ∨ g + 544 ≤ o))) {s : State}
    (hk : KB P L s₀ s) (pf : PolyIsS l u s.mem (sA L s₀ f) F) (pg : PolyIsS l' u' s.mem (sA L s₀ g) G)
    (hlu : ∀ a b, l ≤ a → a ≤ u → l' ≤ b → b ≤ u' → VecCodec.InSum (h a b))
    {r : Reg} {c : Nat} (hrr : ∀ q ∈ [Reg.x0, .x1, .x2, .x3], q ≠ r) (hc16 : c < 65536)
    (hx : s.gpr r + BitVec.ofNat 64 c = kA s₀ (L.slot k) + BitVec.ofNat 64 o) :
    WP isa (.seq (.block (ptrTo .x0 .x27 f ++ (ptrTo .x1 .x27 g ++ ptrTo .x2 r c))) (.call name code)) s fun s' =>
      KB P L s₀ s' ∧ Frame [R (kA s₀) (L.slot k) o N] s.mem s'.mem ∧
      bytesAt s'.mem (kA s₀ (L.slot k) + BitVec.ofNat 64 o) N = B ∧ s'.gpr .x24 = s.gpr .x24 := by
  have ff := hf.le
  have hb := hp.lt hk4
  obtain fg : g+544 ≤ L.len L.sc := by rw [hp.scl]; exact hg
  have q : ∀ {q : Reg}, q ∈ [Reg.x0, .x1, .x2, .x3] → r ∉ [q] := fun hr h =>
    hrr _ hr (List.mem_singleton.mp h).symm
  refine WP.seq (wp_ptrTo (by decide) (by kom) fun s₁ h₁ e₁ => wp_ptrTo (by decide) (by kom)
    fun s₂ h₂ e₂ => wp_ptrTo' (hrr .x2 (by decide)) hc16 fun s₃ h₃ e₃ => ?_)
  obtain kb₃ := hk.block ((h₁.trans h₂).trans h₃).keep (by rw [h₃.mem, h₂.mem, h₁.mem]) (by decide)
  obtain m₃ : s₃.mem = s.mem := by rw [h₃.mem, h₂.mem, h₁.mem]
  obtain x0 : s₃.gpr .x0 = sA L s₀ f := by rw [h₃.get .x0, h₂.get .x0, e₁, e28 hk]
  obtain x1 : s₃.gpr .x1 = sA L s₀ g := by rw [h₃.get .x1, e₂, h₁.get .x27, e28 hk]
  obtain x2 : s₃.gpr .x2 = kA s₀ (L.slot k) + BitVec.ofNat 64 o := by
    rw [e₃, h₂.get _ (q (by decide)), h₁.get _ (q (by decide)), hx]
  obtain c0 := cov_sr hp kb₃ ff
  obtain c1 := cov_r hp kb₃ hp.scb fg
  obtain c2 := cov_w hp kb₃ ⟨hw, hb⟩ fo
  have lo : N < 2 ^ 64 := by have := hp.args.len _ hb; omega_using [fo, this]
  refine WP.mono (hc ⟨by rw [x0, m₃]; exact fun i hi => (pf i hi).mod, by rw [x1, m₃]; exact fun i hi => (pg i hi).mod,
    by rw [x0, x1, m₃]; exact fun i hi => hlu _ _ (pf i hi).lo (pf i hi).hi (pg i hi).lo (pg i hi).hi, fun j n hj => ?_, fun j n hj => ?_,
    fun j n hj => ?_, ?_, ?_⟩) fun s₄ ⟨k₄, b₄⟩ => ?_
  · rw [x0]; exact c0 _ _ (in_regions (List.mem_singleton_self _) (contains_off (by omega_using [hj]) (by decide)))
  · rw [x1]; exact c1 _ _ (in_regions (List.mem_singleton_self _) (contains_off (by omega_using [hj]) (by decide)))
  · rw [x2]; exact c2 _ _ (in_regions (List.mem_singleton_self _) (contains_off hj lo))
  · rw [x0, x2]
    refine (hp.args.rdisj hp.scb hb (hp.fs ff) fo (.inr (.inl hp.scw)) ?_).sub_left (half_sub _)
    rcases hs with hs | ⟨-, hs, -⟩
    · exact .inl (Ne.symm hs)
    · exact .inr hs.symm
  · rw [x1, x2]
    refine (hp.args.rdisj hp.scb hb fg fo (.inr (.inl hp.scw)) ?_).sub_left (half_sub _)
    rcases hs with hs | ⟨-, -, hs⟩
    · exact .inl (Ne.symm hs)
    · exact .inr hs.symm
  rw [x2] at k₄ b₄
  refine ⟨kb₃.call k₄ fun r hr => by
      rw [List.mem_singleton.mp hr]
      exact safe_R hp ⟨hw, hb⟩ fo (by
        rcases hs with hs | ⟨hs, -⟩
        · exact .inl hs
        · exact .inr (.inr hs)),
    by rw [← m₃]; exact k₄.frame, b₄,
    by rw [k₄.cs _ (by decide) (by decide), h₃.get .x24, h₂.get .x24, h₁.get .x24]⟩

/-- The polynomial that a codec writes at `off`, from bytes `[o, o + M)` of the buffer of `slot k`. -/
theorem decOut_at {s₀ : State} (hp : Pre P L s₀) {code : Prog isa} {name : String} {D : List Byte → Poly} {M : Nat}
    (hc : ∀ {s : State}, VecCodec.Op1 s M 512 →
      WP isa (.call name code) s (VecCodec.WrotePoly s (D (bytesAt s.mem (s.gpr .x0) M))))
    {k o off : Nat} (hk4 : k < 4)
    (f : o + M ≤ L.len (L.slot k)) (ho : PO P off) (hs : L.slot k ≠ L.sc ∨ o + M ≤ off ∨ off + 544 ≤ o)
    {s : State} (hk : KB P L s₀ s) {r : Reg} {c : Nat} (hrr : Reg.x0 ≠ r) (hc16 : c < 65536)
    (hx : s.gpr r + BitVec.ofNat 64 c = kA s₀ (L.slot k) + BitVec.ofNat 64 o) :
    WP isa (.seq (.block (ptrTo .x0 r c ++ ptrTo .x1 .x27 off)) (.call name code)) s fun s' =>
      KB P L s₀ s' ∧ Frame [R (kA s₀) L.sc off 544] s.mem s'.mem ∧
      PolyIsW 16 s'.mem (sA L s₀ off) (D (bytesAt s.mem (kA s₀ (L.slot k) + BitVec.ofNat 64 o) M)) ∧
      s'.gpr .x24 = s.gpr .x24 := by
  have fo := ho.le
  obtain hb := hp.lt hk4
  refine WP.seq (wp_ptrTo hrr hc16 fun s₁ h₁ e₁ =>
    wp_ptrTo' (by decide) (by obtain ⟨-, h⟩ := ho; kom) fun s₂ h₂ e₂ => ?_)
  obtain kb₂ := hk.block (h₁.trans h₂).keep (by rw [h₂.mem, h₁.mem]) (by decide)
  obtain m₂ : s₂.mem = s.mem := by rw [h₂.mem, h₁.mem]
  obtain x0 : s₂.gpr .x0 = kA s₀ (L.slot k) + BitVec.ofNat 64 o := by rw [h₂.get .x0, e₁, hx]
  obtain x1 : s₂.gpr .x1 = sA L s₀ off := by rw [e₂, h₁.get .x27, e28 hk]
  obtain cw := cov_s hp kb₂ fo
  obtain cr := cov_r hp kb₂ hb f
  have lo : M < 2 ^ 64 := by have := hp.args.len _ hb; omega_using [f, this]
  refine WP.mono (hc ⟨fun j n hj => ?_, fun j n hj => ?_, ?_⟩) fun s₃ ⟨k₃,p₃⟩ => ?_
  · rw [x0]; exact cr _ _ (in_regions (List.mem_singleton_self _) (contains_off hj lo))
  · rw [x1]; exact cw _ _ (in_regions (List.mem_singleton_self _) (contains_off (by omega_using [hj]) (by decide)))
  · rw [x0, x1]
    exact (hp.args.rdisj hb hp.scb f (hp.fs fo) (.inr (.inr hp.scw)) hs).sub_right (half_sub _)
  rw [x1] at k₃ p₃
  rw [x0, m₂] at p₃
  obtain k₃' : Kept [R (kA s₀) L.sc off 544] s₂ s₃ :=
    k₃.sub fun r hr => ⟨_, List.mem_singleton_self _, by rw [List.mem_singleton.mp hr]; exact half_sub _⟩
  refine ⟨kb₂.call k₃' fun r hr => by rw [List.mem_singleton.mp hr]; exact ho.safe hp,
    by rw [← m₂]; exact k₃'.frame, p₃,
    by rw [k₃.cs _ (by decide) (by decide), h₂.get .x24, h₁.get .x24]⟩

end VG.Proof.MlKem.AArch64.Kem

end

end

/-! ### `MlKem.AArch64.Optimized.KemTransformFrames`, which this module and modules that import it used -/

section

@[expose] public section
namespace VG.Proof.MlKem.AArch64.Kem
open VG VG.AArch64 VG.Impl.MlKem.AArch64 VG.Impl.MlKem.AArch64.KEM VG.Proof.MlKem.AArch64
open Optimized
variable {P : KemLay} {L : Layout}

theorem transform_enc_far {s₀ s : State} (hp : Pre P L s₀) {kE eo kC co : Nat}
    (A : EncArgs P L kE eo kC co) (hk : KB P L s₀ s) (ht : TransformTables s) :
    ∀r∈encW P L s₀ kC co,
      (Ntt16.fwdRegion s).Disjoint r ∧ (Ntt16.invRegion s).Disjoint r := by
  have hw := hp.wf
  have cover {o n : Nat} (h : o+n≤SV P+48) : Covers [R (kA s₀) L.sc o n] s.wr :=
    cov_w hp hk ⟨hp.scw,hp.scb⟩ (hp.fs h)
  have far {r : Region} (hc : Covers [r] s.wr) :=
    And.intro (ht.forward.apart hc) (ht.inverse.apart hc)
  intro r hr
  simp only [encW,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl
  · exact far (cover (by lom))
  · exact far (cover (by lom))
  · exact far (cover (by lom))
  · simpa only [hk.sp] using And.intro ht.forwardStack ht.inverseStack
  · exact far (cov_w hp hk ⟨A.wC,hp.slots _ A.hkC⟩ A.fC)

theorem transform_enc_frame {s₀ s t : State} (hp : Pre P L s₀) {kE eo kC co : Nat}
    (A : EncArgs P L kE eo kC co) (hk : KB P L s₀ s) (hk' : KB P L s₀ t)
    (ht : TransformTables s) (hs : t.syms=s.syms)
    (hf : Frame (encW P L s₀ kC co) s.mem t.mem) : TransformTables t :=
  ht.frameFar hs (hk'.rd.trans hk.rd.symm) (hk'.wr.trans hk.wr.symm)
    (hk'.sp.trans hk.sp.symm) hf (transform_enc_far hp A hk ht)
end VG.Proof.MlKem.AArch64.Kem

end

end

/-! ### `MlKem.AArch64.Optimized.KemURow`, which this module and modules that import it used -/

section

/-! # One fused ciphertext row using retained noise -/

@[expose] public section
namespace VG.Proof.MlKem.AArch64.Kem
open VG VG.AArch64 VG.Impl.MlKem.AArch64 VG.Impl.MlKem.AArch64.KEM VG.Proof.MlKem.AArch64
open VG.Spec.MlKem
open VG.Impl.MlKem.AArch64.Noise (noiseOff)
variable {P : KemLay} {L : Layout}

def uTerms (P : KemLay) (Ma : Kem16.MatAt) (i : Nat) : List (Nat × Nat) :=
  (List.range P.k).map fun j => (Ma.off P j i,yOff P j)

theorem uTerms_eq (P : KemLay) (Ma : Kem16.MatAt) (i : Nat) :
    uTerms P Ma i = (DotW.rowTerms P.k (Ma.stride P) 544).map fun fg => (Ma.off P 0 i + fg.1, yOff P 0 + fg.2) := by
  simp only [uTerms, DotW.rowTerms, List.map_map]
  refine List.map_congr_left fun j _ => ?_
  cases Ma <;> simp only [Function.comp, Kem16.MatAt.off, Kem16.MatAt.stride, aOff, yOff, Prod.mk.injEq] <;>
    constructor <;> simp only [Nat.mul_add, Nat.mul_zero, Nat.zero_add, Nat.mul_assoc] <;> omega

end VG.Proof.MlKem.AArch64.Kem

end

end

/-! ### `MlKem.AArch64.Optimized.KemUContext`, which this module and modules that import it used -/

section

/-! # Readonly data and retained errors survive ciphertext rows -/

@[expose] public section
namespace VG.Proof.MlKem.AArch64.Kem
open VG VG.AArch64 VG.Impl.MlKem.AArch64 VG.Impl.MlKem.AArch64.KEM VG.Proof.MlKem.AArch64
open VG.Spec.MlKem
open VG.Impl.MlKem.AArch64.Noise (noiseOff)
variable {P : KemLay} {L : Layout}

theorem encW_noise_far {s₀ : State} (hp : Pre P L s₀) (hr : Noise.Room P)
    {kE eo kC co : Nat} (A : EncArgs P L kE eo kC co) {j : Nat} (hj : j<P.k) :
    ∀r∈encW P L s₀ kC co, (slotRegion (sA L s₀ (noiseOff P j))).Disjoint r := by
  have hw := hp.wf
  have hn := Noise.noise_past_kem hr j
  have fits : noiseOff P j+544≤L.len L.sc := by rw [hp.scl]; exact Noise.noise_fits hr hj
  intro r hh
  rcases mem5 hh with rfl | rfl | rfl | rfl | rfl
  · exact hp.args.rdisj hp.scb hp.scb fits (hp.fs (by lom)) (.inl rfl) (.inr (.inr (by lom)))
  · exact hp.args.rdisj hp.scb hp.scb fits (hp.fs (by lom)) (.inl rfl) (.inr (.inr (by lom)))
  · exact hp.args.rdisj hp.scb hp.scb fits (hp.fs (by lom)) (.inl rfl) (.inr (.inr (by lom)))
  · exact below_R hp hp.scb fits
  · apply hp.args.rdisj hp.scb (hp.lt A.hkC) fits A.fC (.inr (.inl hp.scw))
    rcases A.sC with hc | hc
    · exact .inl (Ne.symm hc)
    · have bound := hp.scl
      have hcfit := A.fC
      have hct : CB P+P.ctLen≤SV P := by lom
      exact .inr (.inr (by rw [hc]; omega_using [hn, hct]))

theorem gamma_frame {m m' : Mem} {p : Addr} {W : List Region}
    (h : Dot.GammaArtifact m p) (hf : Frame W m m')
    (hd : ∀r∈W, (⟨p,512⟩ : Region).Disjoint r) : Dot.GammaArtifact m' p := by
  intro j hj
  rw [←h j hj]
  exact hf.readW (r := ⟨p,512⟩) (contains_off (by omega_using [hj]) (by decide)) hd (by decide)

end VG.Proof.MlKem.AArch64.Kem

end

end

/-! ### `MlKem.AArch64.Kem16.Noise`, which this module and modules that import it used -/

section

/-! # The 16-bit encryption noise

The noise of the 16-bit encryption, stored with 16 bits:
`ŷ` into `YH`, and `e₁` and `e₂` past the KEM's buffers (`ErrorsW`). -/

@[expose] public section
namespace VG.Proof.MlKem.AArch64.Kem
open VG VG.AArch64 VG.Impl.MlKem.AArch64 VG.Impl.MlKem.AArch64.KEM VG.Proof.MlKem.AArch64
open VG.Spec.MlKem
variable {P : KemLay} {L : Layout}

/-- `e₁` and `e₂`, stored with 16 bits past the KEM's buffers. -/
def ErrorsW (P : KemLay) (L : Layout) (s₀ : State) (rv : List Byte) (s : State) : Prop :=
  ∀j<P.k, PolyIsW 16 s.mem (sA L s₀ (Impl.MlKem.AArch64.Noise.noiseOff P j)) (cbd rv (P.k+j))

end VG.Proof.MlKem.AArch64.Kem

end

end

/-! # The 16-bit ciphertext rows

What the rows of `u` of the 16-bit encryption (`Kem16P/Encrypt.lean`) need of `Â` and `ŷ`
stored with 16 bits (`EInvW`) and the errors `e₁` (`ErrorsW`). -/

@[expose] public section
namespace VG.Proof.MlKem.AArch64.Kem
open VG VG.AArch64 VG.Impl.MlKem.AArch64 VG.Impl.MlKem.AArch64.KEM VG.Proof.MlKem.AArch64
open VG.Spec.MlKem
open VG.Impl.MlKem.AArch64.Noise (noiseOff)
variable {P : KemLay} {L : Layout}

theorem fused_readyW {s₀ s : State} (hp : Pre P L s₀) (hk : KB P L s₀ s)
    {off : Nat} (ho : PO P off) {terms : List (Nat × Nat)} {F G : (Nat × Nat) → Poly}
    (hn : terms.length≤4)
    (hf : ∀ fg∈terms, PO P fg.1) (hg : ∀ fg∈terms, PO P fg.2)
    (hF : ∀ fg∈terms, PolyIsW 16 s.mem (sA L s₀ fg.1) (F fg))
    (hG : ∀ fg∈terms, PolyIsNtt s.mem (sA L s₀ fg.2) (G fg))
    (df : ∀ fg∈terms, off+544≤fg.1 ∨ fg.1+544≤off)
    (dg : ∀ fg∈terms, off+544≤fg.2 ∨ fg.2+544≤off)
    (ht : Dot.GammaArtifact s.mem (s.syms "VG_MLKEM_GAMMA"))
    (hc : Covers [⟨s.syms "VG_MLKEM_GAMMA",512⟩] (s.rd++s.wr))
    (ha : (slotRegion (sA L s₀ off)).Disjoint ⟨s.syms "VG_MLKEM_GAMMA",512⟩) :
    DotW.ReadyW s (s.gpr .x27+BitVec.ofNat 64 off) (s.syms "VG_MLKEM_GAMMA") terms F G := by
  refine ⟨hn,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,hc,ht⟩
  · intro fg hh; have := (hf fg hh).le; kom
  · intro fg hh; have := (hg fg hh).le; kom
  · intro fg hh; rw [e28 hk]; exact hF fg hh
  · intro fg hh; rw [e28 hk]; exact hG fg hh
  · intro fg hh; rw [e28 hk,e28 hk]; exact papart hp ho (hf fg hh) (df fg hh)
  · intro fg hh; rw [e28 hk,e28 hk]; exact papart hp ho (hg fg hh) (dg fg hh)
  · intro fg hh; rw [e28 hk]; exact cov_sr hp hk (hf fg hh).le
  · intro fg hh; rw [e28 hk]; exact cov_sr hp hk (hg fg hh).le
  · rw [e28 hk]; exact cov_s hp hk ho.le
  · rwa [e28 hk]

/-- Where the code reads `Â` (`Ma`: a base register and offsets) holds it at `M`. -/
structure MatBase (P : KemLay) (L : Layout) (s₀ : State) (M : MatLoc) (Ma : Kem16.MatAt) : Prop where
  base : Ma.base ∉ Dot.clob
  off : ∀ i < P.k, ∀ j < P.k, Ma.off P i j < 65536
  pos : ∀ s, KB P L s₀ s → ∀ i < P.k, ∀ j < P.k, s.gpr Ma.base + BitVec.ofNat 64 (Ma.off P i j) = M.pos i j

/-- `Â` in its slots of `scratch`. -/
theorem matBase_scratch {s₀ : State} (hp : Pre P L s₀) : MatBase P L s₀ (sM P L s₀) .scratch := by
  have hw := hp.wf
  refine ⟨by decide, fun i hi j hj => ?_, fun s hk i _ j _ => e28 hk _⟩
  have := (po_a hw hi hj).le; simp only [Kem16.MatAt.off]; kom

def uFW (Ma : Kem16.MatAt) (s : State) (fg : Nat × Nat) : Poly :=
  polyAtW 16 s.mem (s.gpr Ma.base + BitVec.ofNat 64 fg.1)

theorem u_sumW {s₀ s : State} {M : MatLoc} {Ma : Kem16.MatAt} (hb : MatBase P L s₀ M Ma)
    {kC co : Nat} {mE mB : Mem} {v : BitVec 64}
    {rv mv : List Byte} {i : Nat} (hi : i<P.k)
    (h : EInvW P L s₀ M kC co mE mB v rv mv P.k i s) :
    Dot.polySum (uTerms P Ma i) (uFW Ma s) (decodedG P (encY rv))=
      KPke.dotK (fun j => aMW M mB j i) (encY rv) P.k := by
  apply Optimized.polySum_dotK
  · intro j hj; simp only [uFW]; rw [hb.pos s h.kb j hj i hi]; exact (h.a j hj i hi).2
  · intro j hj; simp [decodedG,yOff]

theorem u_readyW {s₀ s : State} (hp : Pre P L s₀) {M : MatLoc} {Ma : Kem16.MatAt} (hb : MatBase P L s₀ M Ma)
    {kE eo kC co : Nat} (A : EncArgs P L kE eo kC co)
    {mE mB : Mem} {v : BitVec 64} {rv mv : List Byte} {i : Nat} (hi : i<P.k)
    (h : EInvW P L s₀ M kC co mE mB v rv mv P.k i s)
    (ht : Dot.GammaArtifact s.mem (s.syms "VG_MLKEM_GAMMA"))
    (hc : Covers [⟨s.syms "VG_MLKEM_GAMMA",512⟩] (s.rd++s.wr))
    (ha : (slotRegion (sA L s₀ (TP P))).Disjoint ⟨s.syms "VG_MLKEM_GAMMA",512⟩) :
    DotW.ReadyWB s Ma.base (s.gpr .x27+BitVec.ofNat 64 (TP P)) (s.syms "VG_MLKEM_GAMMA")
      (uTerms P Ma i) (uFW Ma s) (decodedG P (encY rv)) := by
  have hw := hp.wf
  have term : ∀fg∈uTerms P Ma i, ∃j<P.k, fg=(Ma.off P j i,yOff P j) := by
    intro fg hh
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hh
    exact ⟨j,List.mem_range.mp hj,rfl⟩
  obtain far := far_one hp A (Nat.le_refl _) (Nat.le_of_lt hi) (off := TP P) (by lom) (by lom) _
    (List.mem_singleton_self _)
  refine ⟨hb.base,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,hc,ht⟩
  · simpa only [uTerms,List.length_map,List.length_range] using hw.facts.2.1
  · intro fg hh; obtain ⟨j,hj,rfl⟩ := term fg hh; exact hb.off j hj i hi
  · intro fg hh; obtain ⟨j,hj,rfl⟩ := term fg hh; have := (po_y hw hj).le; kom
  · intro fg hh; obtain ⟨j,hj,rfl⟩ := term fg hh
    refine ⟨?_,rfl⟩; dsimp only; rw [hb.pos s h.kb j hj i hi]; exact (h.a j hj i hi).1
  · intro fg hh; obtain ⟨j,hj,rfl⟩ := term fg hh
    dsimp only; rw [e28 h.kb]
    simpa only [decodedG,yOff,Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ (by decide : 0<544)] using h.y j hj
  · intro fg hh; obtain ⟨j,hj,rfl⟩ := term fg hh
    dsimp only; rw [e28 h.kb, hb.pos s h.kb j hj i hi]; exact (h.ok.far far hj hi).symm
  · intro fg hh; obtain ⟨j,hj,rfl⟩ := term fg hh
    dsimp only; rw [e28 h.kb, e28 h.kb]; exact papart hp (po_TP hw) (po_y hw hj) (.inr (by lom))
  · intro fg hh; obtain ⟨j,hj,rfl⟩ := term fg hh
    dsimp only; rw [hb.pos s h.kb j hj i hi, h.kb.rd, h.kb.wr]; exact h.ok.cov j hj i hi
  · intro fg hh; obtain ⟨j,hj,rfl⟩ := term fg hh
    dsimp only; rw [e28 h.kb]; exact cov_sr hp h.kb (po_y hw hj).le
  · rw [e28 h.kb]; exact cov_s hp h.kb (po_TP hw).le
  · rw [e28 h.kb]; exact ha

theorem ErrorsW.frame_enc {s₀ s t : State} (hp : Pre P L s₀) (hr : Noise.Room P)
    {kE eo kC co : Nat} (A : EncArgs P L kE eo kC co) {rv : List Byte}
    (h : ErrorsW P L s₀ rv s) (hf : Frame (encW P L s₀ kC co) s.mem t.mem) : ErrorsW P L s₀ rv t := by
  intro j hj
  exact polyIsW_frame_poly hf (encW_noise_far hp hr A hj) (h j hj)

end VG.Proof.MlKem.AArch64.Kem

end

end

/-! # The 16-bit ciphertext component `v`

`v_decodeW`: `t̂` decoded from `ek` with 16 bits into the consumed first row of the
matrix, and what its fused dot product with `ŷ` needs (`decoded_readyW`); the rest of
`v` is in `Kem16P/Encrypt.lean`. -/

@[expose] public section
namespace VG.Proof.MlKem.AArch64.Kem
open VG VG.AArch64 VG.Impl.MlKem.AArch64 VG.Impl.MlKem.AArch64.KEM VG.Proof.MlKem.AArch64
open VG.Spec.MlKem
open VG.Spec.Sha3 (bytesAt)
variable {P : KemLay} {L : Layout} {M : MatLoc}

/-- `VInv` with `ŷ` and `Â` stored with 16 bits. -/
structure VInvW (P : KemLay) (L : Layout) (s₀ : State) (M : MatLoc) (kC co : Nat) (mE mB : Mem) (v : BitVec 64)
    (rv mv : List Byte) (nY nU : Nat) (s : State) : Prop where
  kb : KB P L s₀ s
  x24 : s.gpr .x24 = v
  r : bytesAt s.mem (sA L s₀ RB) 32 = rv
  m : bytesAt s.mem (sA L s₀ MB) 32 = mv
  y : ∀ j < nY, PolyIsNtt s.mem (sA L s₀ (yOff P j)) (encY rv j)
  u : ∀ i < nU, bytesAt s.mem (kA s₀ (L.slot kC) + BitVec.ofNat 64 (co + 32 * P.du * i)) (32 * P.du) =
    compressEncode P.du (KPke.encU P.params (aMW M mB) rv i)
  fr : Frame (encW P L s₀ kC co) mE s.mem

theorem VInvW.frame {s₀ : State} (hp : Pre P L s₀) {kC co : Nat} {mE mB : Mem} {v : BitVec 64}
    {rv mv : List Byte} {nY nU : Nat} {s s' : State} (h : VInvW P L s₀ M kC co mE mB v rv mv nY nU s)
    (hk : KB P L s₀ s') (hx : s'.gpr .x24 = s.gpr .x24) {W : List Region} (hf : Frame W s.mem s'.mem)
    (hW : ∀ r ∈ W, VFar P L s₀ kC co nY nU r) : VInvW P L s₀ M kC co mE mB v rv mv nY nU s' := by
  have hw := hp.wf
  refine ⟨hk, by rw [hx, h.x24], ?_, ?_, fun j hj => ?_, fun i hi => ?_,
    h.fr.trans (hf.sub fun r hr => (hW r hr).2.2.2.2)⟩
  · rw [bytesAt_frame hf (fun r hr => (hW r hr).1) (by decide)]; exact h.r
  · rw [bytesAt_frame hf (fun r hr => (hW r hr).2.1) (by decide)]; exact h.m
  · exact polyIsS_frame_poly hf (fun r hr => (hW r hr).2.2.1.sub_left
      (R.sub2 (by simp only [yOff]; omega_arith) (by simp only [yOff]; omega_arith))) (h.y j hj)
  · rw [bytesAt_frame hf (fun r hr => (hW r hr).2.2.2.1.sub_left
      (R.sub2 (by omega_arith) (by have := mul_succ_le (a := 32 * P.du) hi; omega_arith))) (by kom)]
    exact h.u i hi

theorem VInvW.frame_far {s₀ : State} (hp : Pre P L s₀) {kC co : Nat} {mE mB : Mem} {v : BitVec 64}
    {rv mv : List Byte} {nY nU : Nat} {s s' : State} (h : VInvW P L s₀ M kC co mE mB v rv mv nY nU s)
    (hk : KB P L s₀ s') (hx : s'.gpr .x24=s.gpr .x24) {W : List Region} (hf : Frame W s.mem s'.mem)
    (hW : ∀r∈W, Far P L s₀ kC co nY nU r) : VInvW P L s₀ M kC co mE mB v rv mv nY nU s' :=
  h.frame hp hk hx hf (fun r hr => (hW r hr).vfar)

theorem EInvW.vinv {s₀ s : State} {kC co : Nat} {mE mB : Mem} {v : BitVec 64}
    {rv mv : List Byte} {nY nU : Nat} (h : EInvW P L s₀ M kC co mE mB v rv mv nY nU s) :
    VInvW P L s₀ M kC co mE mB v rv mv nY nU s :=
  ⟨h.kb,h.x24,h.r,h.m,h.y,h.u,h.fr⟩

/-- `DecodeInv` with 16 bits. -/
structure DecodeInvW (P : KemLay) (L : Layout) (s₀ : State) (mD : Mem)
    (T Y : Nat → Poly) (v : BitVec 64) (n : Nat) (s : State) : Prop where
  kb : KB P L s₀ s
  x24 : s.gpr .x24=v
  decoded : ∀ j<n, PolyIsW 16 s.mem (sA L s₀ (aOff P 0 j)) (T j)
  y : ∀ j<P.k, PolyIsNtt s.mem (sA L s₀ (yOff P j)) (Y j)
  frame : Frame [R (kA s₀) L.sc AH (544*n)] mD s.mem

theorem decode_stepW {s₀ s : State} (hp : Pre P L s₀) {kE eo : Nat}
    (hkE : kE<4) (hread : L.slot kE<L.nrd) (hfit : eo+384*P.k≤L.len (L.slot kE))
    {mD : Mem} {T Y : Nat → Poly} {v : BitVec 64} {j : Nat} (hj : j<P.k)
    (ht : ∀ i<P.k, decode12 (bytesAt s₀.mem (kA s₀ (L.slot kE)+BitVec.ofNat 64 (eo+384*i)) 384)=T i)
    (h : DecodeInvW P L s₀ mD T Y v j s) {r : Reg} {c : Nat} (hrr : Reg.x0 ≠ r) (hc16 : c < 65536)
    (hx : s.gpr r + BitVec.ofNat 64 c = kA s₀ (L.slot kE) + BitVec.ofNat 64 (eo+384*j)) :
    WP isa (Kem16.dec12WAt r c (aOff P 0 j)) s (DecodeInvW P L s₀ mD T Y v (j+1)) := by
  have hw := hp.wf
  have h0 : 0<P.k := hw.facts.1
  have hs : L.slot kE ≠ L.sc := by have := hp.scw; omega_arith
  have hmul := mul_succ_le (a := 384) hj
  refine WP.mono (decOut_at hp VecCodec.decode12_call (k := kE) (o := eo+384*j) hkE (by omega_arith)
    (po_a hw h0 hj) (.inl hs) h.kb hrr hc16 hx) fun t ⟨kt,ft,pt,xt⟩ => ?_
  rw [h.kb.ro_bytes hread (by omega_arith),ht j hj] at pt
  refine ⟨kt,xt.trans h.x24,?_,?_,?_⟩
  · intro i hi
    rcases (by omega_arith : i<j ∨ i=j) with hi | rfl
    · exact polyIsW_frame_poly ft (fun r hh => by
        rw [List.mem_singleton.mp hh]
        exact papart hp (po_a hw h0 (by omega_arith)) (po_a hw h0 hj) (.inl (by lom))) (h.decoded i hi)
    · exact pt
  · intro i hi
    exact polyIsS_frame_poly ft (fun r hh => by
      rw [List.mem_singleton.mp hh]
      exact papart hp (po_y hw hi) (po_a hw h0 hj) (.inr (by
        have := Nat.mul_le_mul_right P.k hw.facts.1
        lom))) (h.y i hi)
  · exact (h.frame.sub (fun r hh => by
      rw [List.mem_singleton.mp hh]
      exact ⟨_,List.mem_singleton_self _,R.sub2 (by omega_arith) (by omega_arith)⟩)).trans
      (ft.sub (fun r hh => by
        rw [List.mem_singleton.mp hh]
        exact ⟨_,List.mem_singleton_self _,R.sub2 (by simp [aOff]) (by simp [aOff]; omega_arith)⟩))

theorem v_decodeW {s₀ s : State} (hp : Pre P L s₀) {kE eo kC co : Nat}
    (A : EncArgs P L kE eo kC co) {mE mB : Mem} {v : BitVec 64} {rv mv : List Byte} {T : Nat → Poly}
    (B : EncPtr L s₀ kE eo kC co v)
    (ht : ∀j<P.k, decode12 (bytesAt s₀.mem (kA s₀ (L.slot kE)+BitVec.ofNat 64 (eo+384*j)) 384)=T j)
    (h : VInvW P L s₀ M kC co mE mB v rv mv P.k P.k s) :
    WPs ((List.range P.k).map fun j => Kem16.dec12WAt .x19 (0+384*j) (aOff P 0 j)) s fun t =>
      VInvW P L s₀ M kC co mE mB v rv mv P.k P.k t ∧
      DecodeInvW P L s₀ s.mem T (encY rv) v P.k t := by
  have hd : DecodeInvW P L s₀ s.mem T (encY rv) v 0 s :=
    ⟨h.kb,h.x24,fun _ hj => by omega_arith,h.y,Frame.refl _ _⟩
  exact WPs.mono (WPs.range (fun j hj _ h => decode_stepW hp A.hkE A.rE A.fE hj ht h (r := .x19) (by decide)
      (by have := hp.args.len _ (hp.lt A.hkE); have := A.fE; have := mul_succ_le (a := 384) hj; omega_arith)
      (by rw [h.kb.cs .x19 (by decide) (by decide), B.x19, ptr_add, Nat.zero_add])) hd) fun t dt =>
    ⟨h.frame hp dt.kb (dt.x24.trans h.x24.symm) dt.frame (fun r hh => by
      rw [List.mem_singleton.mp hh]; exact firstRow_vfar hp A),dt⟩

theorem decoded_readyW {s₀ s : State} (hp : Pre P L s₀)
    {mD : Mem} {T Y : Nat → Poly} {v : BitVec 64}
    (h : DecodeInvW P L s₀ mD T Y v P.k s)
    (ht : Dot.GammaArtifact s.mem (s.syms "VG_MLKEM_GAMMA"))
    (hc : Covers [⟨s.syms "VG_MLKEM_GAMMA",512⟩] (s.rd++s.wr))
    (ha : (slotRegion (sA L s₀ (TP P))).Disjoint ⟨s.syms "VG_MLKEM_GAMMA",512⟩) :
    DotW.ReadyW s (s.gpr .x27+BitVec.ofNat 64 (TP P)) (s.syms "VG_MLKEM_GAMMA")
      (decodedTerms P) (decodedF T) (decodedG P Y) := by
  have hw := hp.wf
  have h0 : 0<P.k := hw.facts.1
  have term : ∀ fg∈decodedTerms P, ∃ j<P.k, fg=(aOff P 0 j,yOff P j) := by
    intro fg hh
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hh
    exact ⟨j,List.mem_range.mp hj,rfl⟩
  refine fused_readyW hp h.kb (po_TP hw) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ht hc ha
  · simpa only [decodedTerms,List.length_map,List.length_range] using hw.facts.2.1
  · intro fg hh; obtain ⟨j,hj,rfl⟩ := term fg hh; exact po_a hw h0 hj
  · intro fg hh; obtain ⟨j,hj,rfl⟩ := term fg hh; exact po_y hw hj
  · intro fg hh; obtain ⟨j,hj,rfl⟩ := term fg hh
    simpa only [decodedF,aOff,Nat.mul_zero,Nat.zero_add,Nat.add_sub_cancel_left,
      Nat.mul_div_cancel_left _ (by decide : 0<544)] using h.decoded j hj
  · intro fg hh; obtain ⟨j,hj,rfl⟩ := term fg hh
    simpa only [decodedG,yOff,Nat.add_sub_cancel_left,
      Nat.mul_div_cancel_left _ (by decide : 0<544)] using h.y j hj
  · intro fg hh; obtain ⟨j,hj,rfl⟩ := term fg hh
    have := ij_lt h0 hj
    exact .inr (by lom)
  · intro fg hh; obtain ⟨j,hj,rfl⟩ := term fg hh
    exact .inr (by lom)

end VG.Proof.MlKem.AArch64.Kem
