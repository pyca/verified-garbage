module

public import VerifiedGarbage.Proof.Fe48.X86_64.P521Leaf8
public import VerifiedGarbage.Proof.Fe48.X86_64.Halves
public import VerifiedGarbage.Proof.Fe48.X86_64.P521HalfRun
public import VerifiedGarbage.Proof.Fe48.X86_64.P521TreeComb
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.MlKem.X86_64.Wp
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.X86_64.Syms

/-!
# The P-521 comb of eight lanes: a part of the halves' code

A part of the halves' code (`P521Comb8.halfZ`) does in each half's view (`Halves.hview`, working space `W8`) what its
four-lane code does (`P521Half.run0`–`run2`): from the elements `K` holding the combinations `S` of a half's atoms, it
leaves the elements `K'` holding `S'` (`seg_ok`). Also: what a half's view holds of the real working space
(`hmem_word`, `leafAt_view`, `unch_view`, `unch_halves`).
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.P521Comb8

open VG VG.X86_64 VG.Impl.Fe48.X86_64
open VG.Proof.Mont VG.Proof.Mont.X86_64 VG.Proof.Weierstrass VG.Proof.Weierstrass.X86_64
open VG.Proof.Fe48.X86_64 VG.Proof.P256.X86_64.Ifma VG.Proof.Fe48.X86_64.Wide
open VG.Proof.Fe48.X86_64.Halves (At Fr hview hmem hs hmem_off Sim wideC_ok)
open VG.Proof.Fe48.X86_64.P521.HComb (LeafAt kwN kwN_words)
open VG.Proof.Fe48.X86_64.P521W (UW)
open VG.Impl.Rsa.X86_64.CrtIfma (at_)
open VG.Spec.P521 (p)

attribute [local irreducible] VG.Spec.P521.p

/-- Each half's working space: half of 24 KiB. -/
def W8 : Nat := 12288

section View
variable {base : Addr}

theorem hmem_word {W h : Nat} {m : Mem} {o : Nat} (ho : o % 32 + 8 ≤ 32) (hoW : o + 8 ≤ W) (hW : 2 * W ≤ 2 ^ 64) :
    word (hmem base W h m) base o = word m base (hs h o) :=
  VG.Proof.Fe48.X86_64.Wide.readW_congr2 fun i hi => by
    rw [off, off, Offset.add_add, Offset.add_add]
    refine (hmem_off (by omega) (by omega)).trans ?_
    rw [show hs h (o + i) = hs h o + i by unfold hs; omega]

/-- A leaf of eight lanes, seen from half `h`: a leaf of four, from digit `j + 44 h`. -/
theorem leafAt_view {xy : Nat → Nat → Fin p × Fin p} {B : Nat} {m : Mem} {v j h : Nat}
    (hl : LeafAt8 xy B base m (2 * v) j) (hh : h < 2) (hv : v % 32 = 0) (hvW : v + 704 ≤ W8) :
    LeafAt xy B base (hmem base W8 h m) v (j + 44 * h) := by
  obtain ⟨G, hG, hw⟩ := hl
  refine ⟨fun l => G (l + 4 * h), fun l hl' => ?_, fun l hl' i hi => ?_⟩
  · have := hG (l + 4 * h) (by omega)
    rwa [show dg j (l + 4 * h) = j + 44 * h + l by
      simp only [dg, show l + 4 * h < 8 by omega, ↓reduceIte]; omega] at this
  · rw [hmem_word (by omega) (by unfold W8 at hvW ⊢; omega) (by decide),
      hmem_word (by omega) (by unfold W8 at hvW ⊢; omega) (by decide)]
    have e1 : hs h (v + 32 * i + 8 * l) = 2 * v + 64 * i + 8 * (l + 4 * h) := by unfold hs; omega
    have e2 : hs h (v + 352 + 32 * i + 8 * l) = 2 * v + 704 + 64 * i + 8 * (l + 4 * h) := by unfold hs; omega
    rw [e1, e2]
    exact hw (l + 4 * h) (by omega) i hi

/-- Writes to the real working space, seen from half `h`: outside the halves `Wv` of the regions `Wr` written. -/
theorem unch_view {W h : Nat} (hh : h < 2) (hW : 2 * W ≤ 2 ^ 64) {m m' : Mem} {Wr Wv : List (Nat × Nat)} (hU : Unch base Wr m m')
    (hc : ∀ o < W, (∀ w ∈ Wv, o < w.1 ∨ w.1 + w.2 ≤ o) → ∀ w ∈ Wr, hs h o < w.1 ∨ w.1 + w.2 ≤ hs h o) :
    Unch base Wv (hmem base W h m) (hmem base W h m') := fun x hx => by
  unfold hmem
  split
  · rename_i ho
    refine hU _ fun w hw => ?_
    have : hs h (ofs base x) < 2 ^ 64 := by unfold hs; omega
    rw [ofs_off' _ this]
    exact hc _ ho hx w hw
  · rfl

/-- Writes seen from both halves, as writes to the real working space: the regions `Wv` of each half are the regions
twice as far and as long in the real one. -/
theorem unch_halves {W : Nat} (hW : 2 * W ≤ 2 ^ 64) (hW32 : W % 32 = 0) {m m' : Mem} {Wv : List (Nat × Nat)}
    (hv : ∀ w ∈ Wv, w.1 % 32 = 0 ∧ w.2 % 32 = 0)
    (h0 : Unch base Wv (hmem base W 0 m) (hmem base W 0 m')) (h1 : Unch base Wv (hmem base W 1 m) (hmem base W 1 m'))
    (hout : Unch base [(0, 2 * W)] m m') : Unch base (Wv.map fun w => (2 * w.1, 2 * w.2)) m m' := fun x hx => by
  have hlt : ofs base x < 2 ^ 64 := (x - base).isLt
  by_cases hin : ofs base x < 2 * W
  · generalize hr : ofs base x = r at hx hin hlt
    have hxr : x = off base r := by rw [← hr]; exact (off_ofs base x).symm
    have hsr : hs ((r / 32) % 2) (32 * (r / 64) + r % 32) = r := by unfold hs; omega
    have hoW : 32 * (r / 64) + r % 32 < W := by omega
    have hc : ∀ w ∈ Wv, 32 * (r / 64) + r % 32 < w.1 ∨ w.1 + w.2 ≤ 32 * (r / 64) + r % 32 := fun w hw => by
      have := hx _ (List.mem_map.2 ⟨w, hw, rfl⟩)
      have := hv w hw
      dsimp only at *; omega
    have hx' : ∀ w ∈ Wv, ofs base (off base (32 * (r / 64) + r % 32)) < w.1 ∨
        w.1 + w.2 ≤ ofs base (off base (32 * (r / 64) + r % 32)) := by
      rw [ofs_off' _ (by omega)]; exact hc
    have e : ∀ hh < 2, hmem base W hh m' (off base (32 * (r / 64) + r % 32)) = hmem base W hh m (off base (32 * (r / 64) + r % 32)) →
        hh = (r / 32) % 2 → m' x = m x := fun hh _ e he => by
      rw [Halves.hmem_off hoW (by omega), Halves.hmem_off hoW (by omega), he, hsr] at e
      rw [hxr]; exact e
    rcases Nat.mod_two_eq_zero_or_one (r / 32) with h2 | h2
    · exact e 0 (by decide) (h0 _ hx') h2.symm
    · exact e 1 (by decide) (h1 _ hx') h2.symm
  · exact hout x fun w hw => by simp only [List.mem_singleton] at hw; subst hw; dsimp only; omega

end View

/-! ## A part of the halves' code, in a half -/

section Part
variable {base : Addr}

theorem leaR10_ok (s : State) (d : Nat) :
    WP isa (.block [.lea .r10 (at_ .rdi d)]) s fun t => (t.gpr .r10 = s.gpr .rdi + BitVec.ofNat 64 d ∧ t.mem = s.mem ∧
      ∀ r k, (envOf t).v r k = (envOf s).v r k) ∧ KeepRegs [.r10] s t := by
  refine wpk _ ?_ rfl
  xrun
  exact ⟨Fe48.X86_64.ea_at _ _ _, fun _ _ => rfl⟩

/-- The part's first block: the products' constants' pointer and the masks. -/
theorem hblk_ok (s : State) :
    WP isa (.block (.lea .r10 (at_ .rdi P521Half.KT) :: VG.Impl.Fe48.X86_64.LanesK.kInit)) s fun t =>
      t.gpr .r10 = s.gpr .rdi + BitVec.ofNat 64 P521Half.KT ∧ t.mem = s.mem ∧ KeepRegs [.r10, .rax] s t ∧
      KOk kFix t ∧ t.syms = s.syms ∧ (∀ r k, (envOf t).v r k = (envOf s).v r k) := by
  rw [show (.lea .r10 (at_ .rdi P521Half.KT) :: VG.Impl.Fe48.X86_64.LanesK.kInit : List Instr) =
    [.lea .r10 (at_ .rdi P521Half.KT)] ++ VG.Impl.Fe48.X86_64.LanesK.kInit from rfl, WP.block_append_iff]
  refine WP.mono_syms (leaR10_ok s P521Half.KT) fun a ⟨⟨a10, am, va⟩, ka⟩ sa => ?_
  refine WP.mono (VG.Proof.Fe48.X86_64.P384EcdhWin.kInit_ok a) fun t ⟨⟨g, c, z, sg, o, kk, ht, hd⟩, hg, hk⟩ => ?_
  subst ht
  refine ⟨by rw [hg _ (by decide), a10], am, (ka.mono (by decide)).trans
    (⟨fun r hr => hg r (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr; exact hr.2), rfl, rfl⟩ :
      KeepRegs [.r10, .rax] a _), hk, sa, fun r k => ?_⟩
  rw [← va r k]; rfl

open VG.Proof.Fe48.X86_64.P521Half (parH zH) in
/-- A half's products' context: its constants at `P521Half.KT`, in a working space of `W8` bytes. -/
theorem ctxH {t : State} (hS : Scr t base W8) (h10 : t.gpr .r10 = base + BitVec.ofNat 64 P521Half.KT)
    (hk : ∀ j < 60, word t.mem base (P521Half.KT + 8 * j) = BitVec.ofNat 64 (kwN >>> (64 * j))) : Ctx parH t := by
  have hn := hS.nowrap
  have hl : parH.cst.length = 60 := by
    show P521K.kwordsK.lit.length = 60
    rw [← P521K.kwordsK.lit_eq]; exact P521C6.kwK_len
  refine ⟨fun d hd => ?_, (by decide : 12288 < 2 ^ 62), fun b d _ _ hd => absurd (show d + 32 ≤ 0 from hd) (by omega),
    fun b d _ _ hd => absurd (show d + 32 ≤ 0 from hd) (by omega), fun d hd => ?_, fun d hd z hz => ?_, fun i hi => ?_,
    (by decide : Reg.r10 ≠ .rdi)⟩
  · rw [hS.rdi]; exact in_wr hS (by have : d + 32 ≤ 12288 := hd; unfold W8; omega) (by decide)
  · rw [hl] at hd
    show InRegions _ (t.gpr .r10 + _) 32
    rw [h10, Offset.add_add]
    exact in_rd hS (by unfold P521Half.KT W8; omega) (by decide)
  · rw [hl] at hd
    show Mem.Sep (t.gpr .r10 + _) 32 (t.gpr .rdi + BitVec.ofNat 64 z.1) z.2
    rw [h10, hS.rdi, Offset.add_add]
    simp only [parH, zH, List.mem_cons, List.not_mem_nil, or_false] at hz
    unfold W8 at hn
    rcases hz with rfl | rfl | rfl <;> exact Offset.sep base (by unfold P521Half.KT; omega) (by unfold P521Half.KT; omega) (by omega)
  · rw [hl] at hi
    show t.mem.readW (t.gpr .r10 + _) 64 = _
    rw [h10, Offset.add_add]
    show word t.mem base (P521Half.KT + 8 * i) = _
    rw [hk i hi, kwN_words i hi]
    show _ = BitVec.ofNat 64 (P521K.kwordsK.lit.getD i 0)
    rw [← P521K.kwordsK.lit_eq]

open VG.Proof.Fe48.X86_64.P521Half (parH zH TI) in
open VG.Impl.Fe48.X86_64.P521Comb8 (half zName) in
/-- A part of the halves' code: from the elements `K` holding the combinations `S` of each half's atoms `E h`, to `K'`
holding `S'`, as its four-lane code does in each half (`hrun`). -/
theorem seg_ok {l : List P521C6.Step} {Z : Prog isa} (hz : Halves.wideC zName (half l) = some Z)
    {E : Nat → Nat → Fin p} {K K' : List EntS} {S S' : List (List Tm)}
    (hrun : ∀ h < 2, ∀ {t : State}, TI (E h) t K S t →
      WP isa (P521Half.steps P521Half.CS P521Half.mulKLit l).inlineAll t (TI (E h) t K' S'))
    {s : State} (hA : At W8 base s)
    (hK : ∀ h < 2, HoldsW UW 0 11 (hview base W8 h s) K fun i => evF (E h) (S.getD i []))
    (hkw : ∀ h < 2, ∀ j < 60, word (hmem base W8 h s.mem) base (P521Half.KT + 8 * j) = BitVec.ofNat 64 (kwN >>> (64 * j))) :
    WP isa Z.inlineAll s fun t => At W8 base t ∧ Fr W8 base s t ∧ ∀ h < 2,
      HoldsW UW 0 11 (hview base W8 h t) K' (fun i => evF (E h) (S'.getD i [])) ∧
      Unch base zH (hmem base W8 h s.mem) (hmem base W8 h t.mem) := by
  refine WP.mono (wideC_ok (W := W8) (base := base) (by decide) (by decide) zName hz hA (Q := fun h u => HoldsW UW 0 11 u K' (fun i => evF (E h) (S'.getD i [])) ∧
      Unch base zH (hmem base W8 h s.mem) u.mem) fun h hh => ?_) fun t ⟨a, f, q⟩ => ⟨a, f, q⟩
  have udi : (hview base W8 h s).gpr .rdi = base := hA.scr.rdi
  have nw := hA.scr.nowrap
  show WP isa (.seq (.block (.lea .r10 (at_ .rdi P521Half.KT) :: VG.Impl.Fe48.X86_64.LanesK.kInit))
    (P521Half.steps P521Half.CS P521Half.mulKLit l).inlineAll) _ _
  refine WP.seq (WP.mono (hblk_ok _) fun t ⟨t10, tm, kt, kk, _, vt⟩ => ?_)
  have tdi : t.gpr .rdi = base := (kt.gpr .rdi (by decide)).trans udi
  have St : Scr t base W8 := ⟨tdi, by rw [kt.wr]; exact List.mem_singleton.2 rfl, by unfold W8 at nw ⊢; omega⟩
  have T0 : TI (E h) t K S t := ⟨VsL.refl _ _, ctxH St (by rw [t10, udi]) (by rw [tm]; exact hkw h hh), kk,
    holdsW_vk vt tm (kt.gpr .rdi (by decide)) (hK h hh)⟩
  refine WP.mono (hrun h hh T0) fun t' ⟨V, _, _, H⟩ => ⟨H, ?_⟩
  have := V.mem
  rw [tdi, tm] at this
  exact this

end Part

end VG.Proof.Fe48.X86_64.P521Comb8
