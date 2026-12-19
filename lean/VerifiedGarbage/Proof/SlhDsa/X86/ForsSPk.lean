module

-- separate module: a stage of `forsSign`'s proof, so that a change to one stage rebuilds only the stages after it

public import VerifiedGarbage.Proof.SlhDsa.X86.ForsSTopB
import VerifiedGarbage.Proof.SlhDsa.X86.ForsSLane
import VerifiedGarbage.Proof.SlhDsa.X86.ForsSThash
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.MlKem.X86.Common

/-!
# SLH-DSA (SHAKE) on x86 (32-bit): `forsSign`, the public key

`pkFors`: the address of `T_k` in lane 0 of the lanes `B` (`bP1_wp`), the
call of `thash4` on them (`PK2_of`), its output to `oMsg` (`bP2_wp`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86.ForsS

open VG VG.X86 VG.X86.Wp
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.X86 (Layout)
open VG.Proof.MlKem.X86 (E0 P0 frameR)

section
variable (p stack) (s₀ : State)

/-- The roots of the trees, `T_k`'s message. -/
def rootsS : List Byte := (List.range p.k).flatMap fun t => nd p s₀ t p.a

/-- With the address of `T_k`. -/
structure PK1 (s : State) : Prop extends RB s₀ s where
  gf : GF p stack s₀ s.mem
  trees : TreesF p s₀ p.k s.mem
  roots : RootsF p s₀ p.k s.mem
  fields : bytesAt s.mem (at' (Sa s₀) (Layout.laneB 0 + p.n + 16)) 16 =
    toByte 4 4 ++ (toByte (KP s₀) 4 ++ (toByte 0 4 ++ toByte 0 4))

/-- After `T_k`. -/
structure PK2 (s : State) : Prop extends RB s₀ s where
  gf : GF p stack s₀ s.mem
  trees : TreesF p s₀ p.k s.mem
  out : bytesAt s.mem (at' (Sa s₀) (Layout.laneB 0 + p.n + 32)) p.n =
    T p (pkS p s₀) (Proof.SlhDsa.fld (a16S p s₀) 4 (KP s₀) 0 0) (rootsS p s₀)

/-- With the public key at `oMsg`. -/
structure PKE (s : State) : Prop extends RB s₀ s where
  gf : GF p stack s₀ s.mem
  trees : TreesF p s₀ p.k s.mem
  msg : bytesAt s.mem (at' (Sa s₀) Layout.oMsg) p.n =
    T p (pkS p s₀) (Proof.SlhDsa.fld (a16S p s₀) 4 (KP s₀) 0 0) (rootsS p s₀)

end

section
variable {p stack} {s₀ : State} (hp : PF p) (hst : 36 ≤ stack) (h₀ : FP p stack s₀)
include hp hst h₀

/-- The address of `T_k`: type `FORS_ROOTS`, the key pair, 0, 0. -/
theorem bP1_wp {s : State} (h : TI p stack s₀ p.k s) : WP isa (.block (bP1 p)) s (PK1 p stack s₀) := by
  have hn32 : p.n ≤ 32 := by rcases hp.n with h | h <;> omega_using [h]
  have fit : (Sb s₀).toNat + 65536 ≤ 2 ^ 32 := h₀.R.scr_fit
  have hscr : (⟨(Sb s₀).setWidth 64, scratchLen⟩ : Region) ∈ s.wr := h.scr h₀
  have hB : Layout.laneB 0 + p.n + 32 ≤ 3808 + 64 := by rw [laneB_eq]; omega_using [hn32]
  have hB' : 3808 ≤ Layout.laneB 0 := by rw [laneB_eq]
  have h64 : (65536 : Nat) ≤ 2 ^ 64 := by decide
  have ea : ∀ d, d < 65536 → addr (Sb s₀) d = at' (Sa s₀) d := fun d hd => addr_scr fit hd
  have inS : ∀ d, d + 4 ≤ 65536 → InRegions s.wr (addr (Sb s₀) d) 4 := fun d hd => in_scr hscr fit hd (by decide)
  simp only [bP1, LL, Impl.SlhDsa.X86.Shake.layout, Layout.adrsOff, List.append_assoc]
  generalize hA16 : Layout.laneB 0 + p.n = a0 at hB hB' ⊢
  -- the type
  refine setField_wp (b := .ebx) (by decide) h.ebx (inS _ (by omega_using [hB])) fun u₁ g₁ m₁ r₁ w₁ => ?_
  rw [ea _ (by omega_using [hB])] at m₁
  -- the key pair
  have hc := Proof.MlKem.X86.arg_contains (s₀ := s₀) (by decide : 1 < 2) h₀.R.sp'
  have dA : Region.Disjoint ⟨argAddr s₀ 1, 4⟩ ⟨Sa s₀, 65536⟩ :=
    (h₀.R.args_scr.sub_left (Proof.MlKem.X86.sub_of_contains hc))
  have kK : u₁.mem.readW (addr (Eb s₀) (20 + 4 * 1)) 32 = arg s₀ 1 := by
    rw [m₁, addr_arg, ← h.kt.gf.arg hp hst h₀ (by decide : 1 < 2)]
    refine (wframe s.mem _ _).readW (r := ⟨argAddr s₀ 1, 4⟩) (Region.contains_self _ _) (fun r hr => ?_) (by decide)
    simp only [List.mem_singleton] at hr; subst hr
    exact dA.sub_right (Offset.sub_base _ (by omega_using [hB]))
  refine setFieldM_wp (b := .ebx) (s := .esp) (by decide) (by rw [g₁ _ (by decide), h.ebx])
    (by rw [g₁ _ (by decide), h.esp]) (by rw [r₁, w₁]; exact h.argIn h₀ (by decide))
    (by rw [w₁]; exact inS _ (by omega_using [hB])) fun u₂ g₂ m₂ r₂ w₂ => ?_
  rw [ea _ (by omega_using [hB]), kK] at m₂
  -- the zeros
  refine setField_wp (b := .ebx) (by decide) (by rw [g₂ _ (by decide), g₁ _ (by decide), h.ebx])
    (by rw [w₂, w₁]; exact inS _ (by omega_using [hB])) fun u₃ g₃ m₃ r₃ w₃ => ?_
  rw [ea _ (by omega_using [hB])] at m₃
  rw [← List.append_nil (Impl.SlhDsa.X86.setField _ _ _)]
  refine setField_wp (b := .ebx) (by decide) (by rw [g₃ _ (by decide), g₂ _ (by decide), g₁ _ (by decide), h.ebx])
    (by rw [w₃, w₂, w₁]; exact inS _ (by omega_using [hB])) fun u₄ g₄ m₄ r₄ w₄ => WP.block_nil ?_
  rw [ea _ (by omega_using [hB])] at m₄
  -- the frame
  have sub : ∀ o, 16 ≤ o → o + 4 ≤ 32 → Region.Sub ⟨at' (Sa s₀) (a0 + o), 4⟩ ⟨at' (Sa s₀) (a0 + 16), 16⟩ :=
    fun o h₁ h₂ => Offset.sub (Sa s₀) (by omega_using [h₁]) (by omega_using [h₂])
  have s1 : ∀ {m m' : Mem} {o : Nat}, 16 ≤ o → o + 4 ≤ 32 → Frame [⟨at' (Sa s₀) (a0 + o), 4⟩] m m' →
      Frame [⟨at' (Sa s₀) (a0 + 16), 16⟩] m m' := fun h₁ h₂ f => f.sub fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr
    exact ⟨_, List.mem_singleton_self _, sub _ h₁ h₂⟩
  have fr : Frame [⟨at' (Sa s₀) (a0 + 16), 16⟩] s.mem u₄.mem :=
    (s1 (Nat.le_refl _) (by omega_using []) (m₁ ▸ wframe _ _ _)).trans
      ((s1 (by omega_using []) (by omega_using []) (m₂ ▸ wframe _ _ _)).trans
      ((s1 (by omega_using []) (by omega_using []) (m₃ ▸ wframe _ _ _)).trans
      (s1 (by omega_using []) (by omega_using []) (m₄ ▸ wframe _ _ _))))
  have fr' : Frame ([Pt.s (a0 + 16) 16].map (Pt.reg (lay p stack s₀))) s.mem u₄.mem := fr
  have hok : ∀ x ∈ [Pt.s (a0 + 16) 16], x.Ok (lay p stack s₀) := fun x hx => by
    simp only [List.mem_singleton] at hx; subst hx; simp only [Pt.Ok, oSigTmp_eq]; omega_using [hB]
  have gs : ∀ r, r ≠ .eax → u₄.gpr r = s.gpr r := fun r hr => by rw [g₄ _ hr, g₃ _ hr, g₂ _ hr, g₁ _ hr]
  have hkn := hp.kn
  refine ⟨⟨by rw [gs _ (by decide), h.esp], by rw [gs _ (by decide), h.ebx], by rw [r₄, r₃, r₂, r₁, h.rd],
      by rw [w₄, w₃, w₂, w₁, h.wr]⟩, h.kt.gf.trans (Frame.pts fr' fun x hx => by
        simp only [List.mem_singleton] at hx; subst hx
        exact ⟨_, gW_laneB (k := 0) (by decide), Pt.sub_s _ (by omega_using [hA16]) (by
          rw [strideB_eq]; omega_using [hA16, hn32])⟩), fun t ht => ?_, fun t ht => ?_, ?_⟩
  · have hD : t * D p + D p ≤ p.forsSigLen := by rw [sigLen_eq, ← Nat.succ_mul]; exact Nat.mul_le_mul_right _ ht
    rw [← h.trees t ht]
    exact keepRG h₀ fr' hok (by omega_using [hD]) (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; trivial)
  · have h1 : t * p.n + p.n ≤ p.k * p.n := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ ht
    rw [← h.roots t ht]
    exact keepR h₀ fr' hok (by rw [laneB_eq, oSigTmp_eq]; omega_using [h1, hkn, hn32])
      (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; simp only [Pt.apS]; omega_using [hA16])
  · -- the fields
    have kw : ∀ (m : Mem) (v : BitVec 32) (d o : Nat), (o + 4 ≤ d ∨ d + 4 ≤ o) → d + 4 ≤ 40 → o + 4 ≤ 40 →
        bytesAt (m.writeW (at' (Sa s₀) (a0 + d)) v) (at' (Sa s₀) (a0 + o)) 4 = bytesAt m (at' (Sa s₀) (a0 + o)) 4 :=
      fun m v d o h h₁ h₂ => keep1 (wframe _ _ _) (by omega_using [h]) (by omega_using [hB, h64, h₁])
        (by omega_using [hB, h64, h₂])
    have hKP : KP s₀ < 2 ^ 32 := (arg s₀ 1).isLt
    rw [show Layout.laneB 0 + p.n + 16 = a0 + 16 by omega_using [hA16], bytes16, Offset.add_add, Offset.add_add,
      Offset.add_add, show a0 + 16 + 4 = a0 + 20 by omega_using [],
      show a0 + 16 + 8 = a0 + 24 by omega_using [], show a0 + 16 + 12 = a0 + 28 by omega_using [], m₄,
      kw _ _ _ _ (by omega_using []) (by omega_using []) (by omega_using []),
      kw _ _ _ _ (by omega_using []) (by omega_using []) (by omega_using []),
      kw _ _ _ _ (by omega_using []) (by omega_using []) (by omega_using []), bytes_bswap, m₃,
      kw _ _ _ _ (by omega_using []) (by omega_using []) (by omega_using []),
      kw _ _ _ _ (by omega_using []) (by omega_using []) (by omega_using []), bytes_bswap, m₂,
      kw _ _ _ _ (by omega_using []) (by omega_using []) (by omega_using []), bytes_bswap, m₁, bytes_bswap,
      toNat_ofNat32 (by decide), toNat_ofNat32 (by decide)]

end

/-! ## `T_k` and its output -/

section
variable {p stack} {s₀ : State} {stk4 : Nat} (hp : PF p) (hst : 36 + stk4 ≤ stack) (h₀ : FP p stack s₀)
include hp hst h₀

/-- `thash4`'s parts on the lanes `B`, within `gW`. -/
theorem thB_gW : ∀ x ∈ thP p s₀ stk4 Layout.oB Layout.strideB, ∃ y ∈ gW p stack s₀,
    Region.Sub (x.reg (lay p stack s₀)) (y.reg (lay p stack s₀)) := by
  have hn32 : p.n ≤ 32 := by rcases hp.n with h | h <;> omega_using [h]
  have hE := h₀.E16 (by omega_using [hst])
  have eE : (Eb s₀).toNat = (E0 s₀).toNat - 16 := sub_toNat hE
  have hsp : stack ≤ (E0 s₀).toNat := h₀.R.sp
  intro x hx
  simp only [thP, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with ⟨k, hk, rfl⟩ | rfl | rfl | rfl | rfl
  · refine ⟨_, gW_laneB hk, Pt.sub_s _ ?_ ?_⟩
    · rw [laneB_eq, show Layout.oB = 3808 from rfl, strideB_eq]; omega_using []
    · rw [laneB_eq, show Layout.oB = 3808 from rfl, strideB_eq]; omega_using [hn32]
  · exact ⟨.s 0 1600, by simp [gW], fun _ h => h⟩
  · exact ⟨.s 2368 32, by simp [gW], fun _ h => h⟩
  · exact ⟨.s Layout.oKeccak 512, by simp [gW], fun _ h => h⟩
  · exact ⟨stkP stack s₀, by simp [gW, stkP], below_sub (by omega_using [hst]) (by rw [eE]; omega_using [hsp, hst])⟩

/-- What `T_k` gives. -/
theorem PK2_of {s s' : State} (h : PK1 p stack s₀ s)
    (tp : TPost (famOf p) p.n Layout.oB Layout.strideB (p.n + 32 + p.k * p.n) stk4 s s') : PK2 p stack s₀ s' := by
  have hn32 : p.n ≤ 32 := by rcases hp.n with h | h <;> omega_using [h]
  have hst' : 36 ≤ stack := by omega_using [hst]
  have hkn := hp.kn
  have fr := thP_frame (stack := stack) (stk4 := stk4) h.toRB tp.frame
  have hok := thP_ok hst h₀ (o := Layout.oB) (stride := Layout.strideB)
    (by simp only [Layout.oB, Layout.strideB]; rw [oSigTmp_eq]; omega_using [hn32])
  have cs : ∀ r ∈ calleeSaved, s'.gpr r = s.gpr r := tp.cs
  have hE := h.gf.env hp hst' h₀
  refine ⟨⟨by rw [cs _ (by decide), h.esp], by rw [cs _ (by decide), h.ebx], by rw [tp.rd, h.rd], by rw [tp.wr, h.wr]⟩,
    h.gf.trans (Frame.pts fr (thB_gW hp hst h₀)), fun t ht => ?_, ?_⟩
  · have hD : t * D p + D p ≤ p.forsSigLen := by rw [sigLen_eq, ← Nat.succ_mul]; exact Nat.mul_le_mul_right _ ht
    rw [← h.trees t ht]
    exact keepRG h₀ fr hok (by omega_using [hD]) (fun x hx => by
      simp only [thP, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with ⟨_, _, rfl⟩ | rfl | rfl | rfl | rfl <;> trivial)
  · have hout := tp.out (pkS p s₀) (by rw [h.ebx]; exact hE.rc) 0 (by decide)
    have hR : bytesAt s.mem (at' (Sa s₀) (Layout.laneB 0 + p.n + 32)) (p.k * p.n) = rootsS p s₀ := by
      rw [bytesAt_flat, rootsS]
      refine Proof.SlhDsa.flatMap_range_congr fun t ht => ?_
      rw [← h.roots t ht, at', at', BitVec.add_assoc, BitVec.ofNat_add_ofNat]
    have hL := lane_bytes (hE.seedB 0 (by decide)) (hE.adrsB 0 (by decide)) h.fields hR
    rw [h.ebx] at hout
    rw [show Layout.oB + 0 * Layout.strideB + p.n + 32 = Layout.laneB 0 + p.n + 32 from rfl] at hout
    rw [show Layout.oB + 0 * Layout.strideB = Layout.laneB 0 from rfl] at hout
    refine hout.trans ?_
    have := (FamOk.of_fam7 hp.fam).tw.T (pkS p s₀) (Proof.SlhDsa.fld (a16S p s₀) 4 (KP s₀) 0 0) (rootsS p s₀)
      pk_length (Proof.SlhDsa.fld_length a16_length _ _ _ _)
    rw [← this]
    exact congrArg (fun L => (famOf p).th (pkS p s₀) L p.n) hL

omit hst in
/-- The public key to `oMsg`. -/
theorem bP2_wp {s : State} (h : PK2 p stack s₀ s) : WP isa (.block (bP2 p)) s (PKE p stack s₀) := by
  have hn32 : p.n ≤ 32 := by rcases hp.n with h | h <;> omega_using [h]
  have e4 : 4 * (p.n / 4) = p.n := by rcases hp.n with h | h <;> omega_using [h]
  have fit : (Sb s₀).toNat + 65536 ≤ 2 ^ 32 := h₀.R.scr_fit
  have hscr : (⟨(Sb s₀).setWidth 64, scratchLen⟩ : Region) ∈ s.wr := h.scr h₀
  have hB : Layout.laneB 0 + p.n + 32 + p.n ≤ 3808 + 96 := by rw [laneB_eq]; omega_using [hn32]
  have eM : addr (Sb s₀) Layout.oMsg = at' (Sa s₀) Layout.oMsg := addr_scr fit (by rw [oMsg_eq]; omega_using [])
  have eL : addr (Sb s₀) (Layout.laneB 0 + (p.n + 32)) = at' (Sa s₀) (Layout.laneB 0 + p.n + 32) := by
    rw [addr_scr fit (by omega_using [hB])]; rfl
  simp only [bP2, LL, Impl.SlhDsa.X86.Shake.layout, Layout.msgOff]
  rw [← List.append_nil (Impl.SlhDsa.X86.copyWords _ _ _ _ _)]
  refine copy_wp (t := .ebx) (sr := .ebx) (d₂ := Layout.oMsg) (d₁ := Layout.laneB 0 + (p.n + 32)) (w := p.n / 4)
    (by decide) (by decide) h.ebx h.ebx (by rw [oMsg_eq]; omega_using [fit, e4, hn32]) (by omega_using [fit, e4, hB])
    (inR_app (in_scr hscr fit (by omega_using [e4, hB]) (by rw [e4]; rcases hp.n with h | h <;> omega_using [h])))
    (in_scr hscr fit (by rw [oMsg_eq]; omega_using [e4, hn32]) (by rw [e4]; rcases hp.n with h | h <;> omega_using [h]))
    (by
      rw [eM, eL, e4]
      exact Offset.disjoint _ (.inr (by rw [oMsg_eq]; omega_using [hB])) (by rw [oMsg_eq]; omega_using [hn32])
        (by omega_using [hB]))
    fun v g r w f c => WP.block_nil ?_
  rw [eM, e4] at f
  rw [eM, eL, e4] at c
  have fr : Frame ([Pt.s Layout.oMsg p.n].map (Pt.reg (lay p stack s₀))) s.mem v.mem := f
  have hok : ∀ x ∈ [Pt.s Layout.oMsg p.n], x.Ok (lay p stack s₀) := fun x hx => by
    simp only [List.mem_singleton] at hx; subst hx; simp only [Pt.Ok, oMsg_eq, oSigTmp_eq]; omega_using [hn32]
  refine ⟨⟨by rw [g _ (by decide), h.esp], by rw [g _ (by decide), h.ebx], by rw [r, h.rd], by rw [w, h.wr]⟩,
    h.gf.trans (Frame.pts fr fun x hx => by
      simp only [List.mem_singleton] at hx; subst hx
      exact ⟨.s Layout.oMsg 64, by simp [gW], Pt.sub_s _ (Nat.le_refl _) (by omega_using [hn32])⟩),
    fun t ht => ?_, by rw [c]; exact h.out⟩
  have hD : t * D p + D p ≤ p.forsSigLen := by rw [sigLen_eq, ← Nat.succ_mul]; exact Nat.mul_le_mul_right _ ht
  rw [← h.trees t ht]
  exact keepRG h₀ fr hok (by omega_using [hD]) (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; trivial)

end

end VG.Proof.SlhDsa.X86.ForsS
