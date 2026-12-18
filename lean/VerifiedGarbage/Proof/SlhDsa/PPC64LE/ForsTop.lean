module

-- separate module: the heights of a FORS tree above its subtrees, a stage of `forsSign`'s proof rebuilt only when it changes

public import VerifiedGarbage.Proof.SlhDsa.PPC64LE.ForsSubLoop
import VerifiedGarbage.Proof.SlhDsa.Lemmas
import VerifiedGarbage.Proof.Framework.Omega

/-!
# SLH-DSA on PPC64LE: `forsSign`, the heights above the subtrees

`topHeights` (`Impl/SlhDsa/PPC64LE/Fors.lean`): for `s < a`, the subtree
roots copied to `oN` and `levels`'s parameters and arguments (`tb_ok`), its
precondition (`tbc_ok`), the call; then the tree's root to lane 0 of the
lanes `B` (`rootB_ok`). The whole of it from the subtrees' loop's end
(`top_ok`). As x86-64's `ForsTop.lean`.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.PPC64LE.Fors

open VG VG.PPC64LE
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.PPC64LE (Layout)
open VG.Impl.SlhDsa.PPC64LE.Fors (s)
open VG.Proof.SlhDsa.PPC64LE.TreeBase
open VG.Proof.SlhDsa.X86_64.Fors (node sib acc up_node pick_eq)
open VG.Proof.X25519.PPC64LE (Upd Mupd wp_add wp_li wp_addi)
open VG.Proof.SlhDsa.PPC64LE.Blocks (wp_std wp_mov)

variable {p : Params}

/-- The first block of `topHeights` for `s < a`. -/
abbrev tbList (n a : Nat) : List Instr :=
  Impl.SlhDsa.PPC64LE.copyWords .r19 Layout.oN .r19 Layout.oRoots (2 ^ (a - s a) * n / 8) ++
    ([.addi .r10 .r24 (n + s a * n)] : List Instr) ++
    Impl.SlhDsa.PPC64LE.Tree.setParams (.imm 0) (.reg .r27) (.imm 3) (.reg .r20) ++
    ([Impl.SlhDsa.PPC64LE.Thash4.mov .r3 .r19] : List Instr) ++ Impl.SlhDsa.PPC64LE.lea .r4 .r19 Layout.oN ++
    Impl.SlhDsa.PPC64LE.movV .r5 (2 ^ (a - s a)) ++
    ([.li .r6 (s a), Impl.SlhDsa.PPC64LE.Thash4.mov .r7 .r10, Impl.SlhDsa.PPC64LE.Thash4.mov .r8 .r21] : List Instr)

/-- The registers the first block writes. -/
abbrev tbRegs : List Reg := [.r3, .r4, .r5, .r6, .r7, .r8, .r9, .r10]

/-- After the first block of `topHeights`, before the call of `levels`. -/
structure TB (u v : State) (S : Addr) (n a : Nat) : Prop where
  r3 : v.gpr .r3 = S
  r4 : v.gpr .r4 = at' S Layout.oN
  r5 : v.gpr .r5 = BitVec.ofNat 64 (2 ^ (a - s a))
  r6 : v.gpr .r6 = BitVec.ofNat 64 (s a)
  r7 : v.gpr .r7 = u.gpr .r24 + BitVec.ofNat 64 (n + s a * n)
  r8 : v.gpr .r8 = u.gpr .r21
  keep : Keep tbRegs u v
  v0 : varAt v.mem S 3 0 = BitVec.ofNat 64 0
  v1 : varAt v.mem S 3 1 = u.gpr .r27
  v2 : varAt v.mem S 3 2 = BitVec.ofNat 64 3
  v3 : varAt v.mem S 3 3 = u.gpr .r20
  nodes : bytesAt v.mem (at' S Layout.oN) (2 ^ (a - s a) * n) = bytesAt u.mem (at' S Layout.oRoots) (2 ^ (a - s a) * n)
  frame : Frame [⟨at' S Layout.oN, 2 ^ (a - s a) * n⟩, ⟨at' S (Layout.oVar 3 0), 32⟩] u.mem v.mem

theorem pow_as_le {a : Nat} (ha : a ≤ 14) : 2 ^ (a - s a) ≤ 32 :=
  calc 2 ^ (a - s a) ≤ 2 ^ 5 := Nat.pow_le_pow_right (by decide) (by simp only [Impl.SlhDsa.PPC64LE.Fors.s]; omega)
    _ = 32 := rfl

theorem tb_ok (hz : Sz p) (ha : p.a ≤ 14) {u : State} {S : Addr} (h19 : u.gpr .r19 = S)
    (hwS : (⟨S, 65536⟩ : Region) ∈ u.wr) {Q : State → Prop} (k : ∀ v, TB u v S p.n p.a → Q v) :
    WP isa (.block (tbList p.n p.a)) u Q := by
  have hn32 := hz.n32
  have hs9 := s_le9 p.a
  have hU := pow_as_le ha
  have hsn : s p.a * p.n ≤ 9 * 32 := Nat.mul_le_mul hs9 hn32
  have hUn : 2 ^ (p.a - s p.a) * p.n ≤ 1024 := by have := Nat.mul_le_mul hU hn32; omega
  have e8 : 8 * (2 ^ (p.a - s p.a) * p.n / 8) = 2 ^ (p.a - s p.a) * p.n :=
    Nat.mul_div_cancel' (Nat.dvd_mul_left_of_dvd (by have := hz.n8; omega) _)
  have eN : Layout.oN = 12560 := rfl
  have eR : Layout.oRoots = 29200 := rfl
  rw [tbList]
  generalize hMV : Impl.SlhDsa.PPC64LE.movV .r5 (2 ^ (p.a - s p.a)) = MV
  generalize hLE : Impl.SlhDsa.PPC64LE.lea .r4 .r19 Layout.oN = LE
  simp only [Impl.SlhDsa.PPC64LE.Tree.setParams, Impl.SlhDsa.PPC64LE.Tree.Src.mov, Impl.SlhDsa.PPC64LE.Tree.var,
    List.append_assoc, List.cons_append, List.nil_append]
  refine copyW (by decide) (by decide) (by decide) (by decide) (by rw [eR]; omega) (by rw [eN]; omega)
    (by rw [h19, e8]; exact in_scr' hwS (by rw [eR]; omega))
    (by rw [h19, e8]; exact in_scr hwS (by rw [eN]; omega))
    (by rw [h19, e8]; exact disj_scr S (by rw [eN, eR]; omega) (by rw [eN]; omega) (by rw [eR]; omega))
    fun t₁ k₁ f₁ c₁ => ?_
  rw [h19, e8] at f₁ c₁
  have g19₁ : t₁.gpr .r19 = S := by rw [k₁.get .r19, h19]
  have hw₁ : (⟨S, 65536⟩ : Region) ∈ t₁.wr := by rw [k₁.wr]; exact hwS
  refine wp_addi (imm := p.n + s p.a * p.n) (by decide) (by omega) fun t₂ o₂ =>
    movV_ok (by decide) fun t₃ o₃ e₃ => ?_
  have g19 : t₃.gpr .r19 = S := by rw [o₃.get .r19 (by decide), o₂.other _ (by decide), g19₁]
  have hw₂ : (⟨S, 65536⟩ : Region) ∈ t₃.wr := by rw [o₃.wr, o₂.wr]; exact hw₁
  refine wp_std (a := at' S (Layout.oVar 3 0)) (by decide) (by decide) (by rw [g19])
    (in_scr hw₂ (by rw [var3_eq]; omega)) fun t₄ m₄ => ?_
  refine wp_mov (by decide) fun t₅ o₅ => wp_std (a := at' S (Layout.oVar 3 1)) (by decide) (by decide)
    (by rw [o₅.other _ (by decide), m₄.gpr, g19])
    (by rw [o₅.wr, m₄.wr]; exact in_scr hw₂ (by rw [var3_eq]; omega)) fun t₆ m₆ => ?_
  refine movV_ok (by decide) fun t₇ o₇ e₇ => wp_std (a := at' S (Layout.oVar 3 2)) (by decide) (by decide)
    (by rw [o₇.get .r19 (by decide), m₆.gpr, o₅.other _ (by decide), m₄.gpr, g19])
    (by rw [o₇.wr, m₆.wr, o₅.wr, m₄.wr]; exact in_scr hw₂ (by rw [var3_eq]; omega)) fun t₈ m₈ => ?_
  refine wp_mov (by decide) fun t₉ o₉ => wp_std (a := at' S (Layout.oVar 3 3)) (by decide) (by decide)
    (by rw [o₉.other _ (by decide), m₈.gpr, o₇.get .r19 (by decide), m₆.gpr, o₅.other _ (by decide), m₄.gpr, g19])
    (by rw [o₉.wr, m₈.wr, o₇.wr, m₆.wr, o₅.wr, m₄.wr]; exact in_scr hw₂ (by rw [var3_eq]; omega))
    fun t₁₀ m₁₀ => ?_
  have K₁₀ : Keep [.r9, .r10] t₁ t₁₀ := ((((((((upK o₂).trans (Keep.ofOnly o₃)).trans (muK m₄)).trans
    (upK o₅)).trans (muK m₆)).trans (Keep.ofOnly o₇)).trans (muK m₈)).trans ((upK o₉).trans (muK m₁₀))).mono
  have a1 : t₄.gpr .r27 = u.gpr .r27 := by
    rw [m₄.gpr, o₃.get .r27 (by decide), o₂.other _ (by decide), k₁.get .r27]
  have a2 : t₈.gpr .r20 = u.gpr .r20 := by
    rw [m₈.gpr, o₇.get .r20 (by decide), m₆.gpr, o₅.other _ (by decide), m₄.gpr, o₃.get .r20 (by decide),
      o₂.other _ (by decide), k₁.get .r20]
  have hm₁₀ : t₁₀.mem = (((t₁.mem.writeW (at' S (Layout.oVar 3 0)) (BitVec.ofNat 64 0)).writeW
      (at' S (Layout.oVar 3 1)) (u.gpr .r27)).writeW (at' S (Layout.oVar 3 2)) (BitVec.ofNat 64 3)).writeW
      (at' S (Layout.oVar 3 3)) (u.gpr .r20) := by
    rw [m₁₀.mem, o₉.gpr, o₉.mem, m₈.mem, e₇, o₇.mem, m₆.mem, o₅.gpr, o₅.mem, m₄.mem, e₃, o₃.mem, o₂.mem, a1, a2]
  have hc : ∀ i < 4, (⟨at' S (Layout.oVar 3 0), 32⟩ : Region).Contains (at' S (Layout.oVar 3 i)) (64 / 8) :=
    fun i hi => Offset.contains S (by rw [var3_eq, var3_eq]; omega) (by rw [var3_eq, var3_eq]; omega)
      (by rw [var3_eq]; omega)
  have hfw : Frame [⟨at' S (Layout.oVar 3 0), 32⟩] t₁.mem t₁₀.mem := by
    rw [hm₁₀]
    exact ((((Frame.refl _ _).writeW (List.mem_singleton_self _) _ (hc 0 (by decide))).writeW
      (List.mem_singleton_self _) _ (hc 1 (by decide))).writeW (List.mem_singleton_self _) _
      (hc 2 (by decide))).writeW (List.mem_singleton_self _) _ (hc 3 (by decide))
  -- the arguments
  refine wp_mov (by decide) fun t₁₁ o₁₁ => ?_
  subst hLE hMV
  refine lea_ok (off := Layout.oN) (by decide) (.inl (by decide)) (by decide) fun t₁₂ o₁₂ e₁₂ => ?_
  refine movV_ok (by omega) fun t₁₃ o₁₃ e₁₃ => ?_
  refine wp_li (by omega) fun t₁₄ o₁₄ => wp_mov (by decide) fun t₁₅ o₁₅ => wp_mov (by decide) fun t₁₆ o₁₆ =>
    WP.block_nil (k t₁₆ ?_)
  have O : Keep [.r3, .r4, .r5, .r6, .r7, .r8] t₁₀ t₁₆ :=
    (((((upK o₁₁).trans (Keep.ofOnly o₁₂)).trans (Keep.ofOnly o₁₃)).trans (upK o₁₄)).trans
      ((upK o₁₅).trans (upK o₁₆))).mono
  have hmO : t₁₆.mem = t₁₀.mem := by rw [o₁₆.mem, o₁₅.mem, o₁₄.mem, o₁₃.mem, o₁₂.mem, o₁₁.mem]
  have g10 : t₁₀.gpr .r10 = u.gpr .r24 + BitVec.ofNat 64 (p.n + s p.a * p.n) := by
    rw [m₁₀.gpr, o₉.other _ (by decide), m₈.gpr, o₇.get .r10 (by decide), m₆.gpr, o₅.other _ (by decide), m₄.gpr,
      o₃.get .r10 (by decide), o₂.gpr, k₁.get .r24]
  have g19' : t₁₀.gpr .r19 = S := by rw [K₁₀.get .r19, g19₁]
  have hsep : ∀ i j, i < 4 → j < 4 → i ≠ j → Mem.Sep (at' S (Layout.oVar 3 i)) 8 (at' S (Layout.oVar 3 j)) 8 :=
    fun i j hi hj hij => Offset.sep S (by rw [var3_eq, var3_eq]; omega) (by rw [var3_eq]; omega) (by rw [var3_eq]; omega)
  have hv : ∀ i, varAt t₁₆.mem S 3 i = t₁₀.mem.readW (at' S (Layout.oVar 3 i)) 64 := fun i => by
    simp only [varAt]; rw [hmO]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [o₁₆.other _ (by decide), o₁₅.other _ (by decide), o₁₄.other _ (by decide), o₁₃.get .r3 (by decide),
      o₁₂.get .r3 (by decide), o₁₁.gpr, g19']
  · rw [o₁₆.other _ (by decide), o₁₅.other _ (by decide), o₁₄.other _ (by decide), o₁₃.get .r4 (by decide), e₁₂,
      o₁₁.other _ (by decide), g19']
  · rw [o₁₆.other _ (by decide), o₁₅.other _ (by decide), o₁₄.other _ (by decide), e₁₃]
  · rw [o₁₆.other _ (by decide), o₁₅.other _ (by decide), o₁₄.gpr]
  · rw [o₁₆.other _ (by decide), o₁₅.gpr, o₁₄.other _ (by decide), o₁₃.get .r10 (by decide), o₁₂.get .r10 (by decide),
      o₁₁.other _ (by decide), g10]
  · rw [o₁₆.gpr, o₁₅.other _ (by decide), o₁₄.other _ (by decide), o₁₃.get .r21 (by decide), o₁₂.get .r21 (by decide),
      o₁₁.other _ (by decide), K₁₀.get .r21, k₁.get .r21]
  · exact ((k₁.trans K₁₀).trans O).mono
  · rw [hv, hm₁₀, readW_write_other' _ _ (hsep 0 3 (by decide) (by decide) (by decide)),
      readW_write_other' _ _ (hsep 0 2 (by decide) (by decide) (by decide)),
      readW_write_other' _ _ (hsep 0 1 (by decide) (by decide) (by decide)), Mem.readW_writeW_self64]
  · rw [hv, hm₁₀, readW_write_other' _ _ (hsep 1 3 (by decide) (by decide) (by decide)),
      readW_write_other' _ _ (hsep 1 2 (by decide) (by decide) (by decide)), Mem.readW_writeW_self64]
  · rw [hv, hm₁₀, readW_write_other' _ _ (hsep 2 3 (by decide) (by decide) (by decide)), Mem.readW_writeW_self64]
  · rw [hv, hm₁₀, Mem.readW_writeW_self64]
  · rw [hmO, bytesAt_frame hfw (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact disj_scr S (by rw [var3_eq, eN]; omega) (by rw [eN]; omega) (by rw [var3_eq]; omega)) (by omega)]
    exact c₁
  · rw [hmO]
    exact (f₁.mono fun r hr => by simp at hr ⊢; simp [hr]).trans (hfw.mono fun r hr => by simp at hr ⊢; simp [hr])

/-- The regions of the call of `levels` above the subtrees. -/
abbrev tbW (n a : Nat) (S AU : Addr) : List Region :=
  [⟨S, scratchLen⟩, ⟨AU + BitVec.ofNat 64 (n + s a * n), (a - s a) * n⟩]

/-- The state before the call of `levels` above the subtrees. -/
structure TBC (p : Params) (S AU : Addr) (pk a16 : List Byte) (u v : State) : Prop where
  tb : TB u v S p.n p.a
  env : Env p v.mem S pk a16
  pre : (levelsContract p).pre (v.callEntry.withRegions [] (tbW p.n p.a S AU))
  c₁ : Covers ([] ++ tbW p.n p.a S AU) (v.rd ++ v.wr)
  c₂ : Covers (tbW p.n p.a S AU) v.wr

/-- The first block of `topHeights` for `s < a`, and `levels`'s precondition after it. -/
theorem tbc_ok (hz : Sz p) (ha : p.a ≤ 14) (hsa : s p.a < p.a) {S SG AU : Addr} {L dA V4 idx : Nat}
    {pk a16 : List Byte} {u : State}
    (h19 : u.gpr .r19 = S) (hKP : (u.gpr .r20).toNat < 2 ^ 32) (h21 : u.gpr .r21 = BitVec.ofNat 64 idx)
    (hidx : idx < 2 ^ 32) (h24 : u.gpr .r24 = AU) (h27 : u.gpr .r27 = BitVec.ofNat 64 V4) (hV : V4 < 2 ^ 32)
    (hw : (⟨S, 65536⟩ : Region) ∈ u.wr) (hwG : (⟨SG, L⟩ : Region) ∈ u.wr) (hAU : AU = SG + BitVec.ofNat 64 dA)
    (hdA : dA + (p.a + 1) * p.n ≤ L) (hGf : SG.toNat + L ≤ 2 ^ 64) (hfit : S.toNat + 65536 ≤ 2 ^ 64)
    (hGd : Region.Disjoint ⟨SG, L⟩ ⟨S, Layout.oSigTmp⟩) (hE : Env p u.mem S pk a16)
    (hsp : t4Stack ≤ u.sp.toNat) (hstk : (below u.sp t4Stack).Disjoint ⟨S, scratchLen⟩)
    (hstkG : (below u.sp t4Stack).Disjoint ⟨SG, L⟩) :
    WP isa (.block (tbList p.n p.a)) u (TBC p S AU pk a16 u) := by
  have hn32 := hz.n32
  have hs9 := s_le9 p.a
  have hU := pow_as_le ha
  have eN : Layout.oN = 12560 := rfl
  refine tb_ok hz ha h19 hw fun v hv => ?_
  have hve : Env p v.mem S pk a16 := env_keep hn32 hE hv.frame (fun r hr k hk => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · have := Nat.mul_le_mul hU hn32
      exact ⟨disj_scr S (by rw [laneA_eq, eN]; omega) (by rw [laneA_eq]; omega) (by rw [eN]; omega),
        disj_scr S (by rw [laneB_eq, eN]; omega) (by rw [laneB_eq]; omega) (by rw [eN]; omega)⟩
    · exact var3_lanes hn32 S _ (List.mem_singleton_self _) k hk) fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · have := Nat.mul_le_mul hU hn32
      exact disj_scr S (by rw [eN]; simp only [tabOff, tabLen]; omega) (by simp only [tabOff, tabLen]; omega)
        (by rw [eN]; omega)
    · exact var3_tab S _ (List.mem_singleton_self _)
  have h2h : (BitVec.ofNat 64 (2 ^ (p.a - s p.a))).toNat = 2 ^ (p.a - s p.a) := by rw [BitVec.toNat_ofNat]; omega
  have hlog : heightsOf (v.callEntry.withRegions [] (tbW p.n p.a S AU)) = p.a - s p.a := by
    simp only [heightsOf]; rw [entry_gpr _ _ _ (by decide), hv.r5, h2h, Nat.log2_two_pow]
  have han : (p.a + 1) * p.n = p.n + s p.a * p.n + (p.a - s p.a) * p.n := by
    rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_cancel' (Nat.le_of_lt hsa), Nat.add_mul, Nat.one_mul, Nat.add_comm]
  have hsn : 1 ≤ (p.a - s p.a) * p.n := Nat.mul_pos (by omega) (by have := hz.n16; omega)
  have hdA' : dA + (p.n + s p.a * p.n) + (p.a - s p.a) * p.n ≤ L := by rw [han] at hdA; omega
  have hAUn : AU + BitVec.ofNat 64 (p.n + s p.a * p.n) = at' SG (dA + (p.n + s p.a * p.n)) := by
    rw [hAU, at', BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  have hsub : Region.Sub ⟨AU + BitVec.ofNat 64 (p.n + s p.a * p.n), (p.a - s p.a) * p.n⟩ ⟨SG, L⟩ := by
    rw [hAUn]; exact Offset.sub_base SG (by omega)
  have hx0 : (v.callEntry.withRegions [] (tbW p.n p.a S AU)).gpr .r3 = S := by
    rw [entry_gpr _ _ _ (by decide), hv.r3]
  have hx4 : (v.callEntry.withRegions [] (tbW p.n p.a S AU)).gpr .r7 = AU + BitVec.ofNat 64 (p.n + s p.a * p.n) := by
    rw [entry_gpr _ _ _ (by decide), hv.r7, h24]
  have hvm : ∀ i, varAt (v.callEntry.withRegions [] (tbW p.n p.a S AU)).mem S 3 i = varAt v.mem S 3 i := fun _ => rfl
  have hc : Covers (tbW p.n p.a S AU) v.wr := Covers.of_sub fun r hr => by
    rw [hv.keep.wr]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨_, hw, 0, scr0 S, by simp [scratchLen]⟩
    · exact ⟨_, hwG, dA + (p.n + s p.a * p.n), hAUn, hdA'⟩
  refine ⟨hv, hve, ⟨?_, ⟨pk, a16, by rw [hx0]; exact hve⟩,
    by rw [hx0, entry_gpr _ _ _ (by decide), hv.r4], by rw [hlog]; omega,
    by rw [hlog, entry_gpr _ _ _ (by decide), hv.r6, BitVec.toNat_ofNat]; omega,
    by rw [hlog, entry_gpr _ _ _ (by decide), hv.r5, h2h],
    by rw [entry_gpr _ _ _ (by decide), hv.r5, h2h, show Layout.nodeSlots = 520 from rfl]
       have := Nat.mul_le_mul (show 2 ^ (p.a - s p.a) + 8 ≤ 520 by omega) hn32; omega,
    by rw [entry_gpr _ _ _ (by decide), hv.r8, h21, BitVec.toNat_ofNat]; omega,
    by rw [hx0, hvm, hv.v0]; decide,
    by rw [hx0, hvm, hv.v1, h27, BitVec.toNat_ofNat]; omega,
    by rw [hx0, hvm, hv.v2]; decide,
    by rw [hx0, hvm, hv.v3]; exact hKP⟩, by rw [List.nil_append]; exact Covers.right hc, hc⟩
  rw [hx0, hx4, hlog]
  have hvs : (v.callEntry.withRegions [] (tbW p.n p.a S AU)).sp = u.sp := by
    rw [State.withRegions_sp, State.callEntry_sp, hv.keep.sp]
  refine ⟨rfl, rfl, hfit, ?_, hGd.sub_left hsub, fun _ h => absurd h List.not_mem_nil,
    fun _ h => absurd h List.not_mem_nil, by rw [hvs]; exact hsp, by rw [hvs]; exact hstk,
    by rw [hvs]; exact hstkG.sub_right hsub, fun _ h => absurd h List.not_mem_nil⟩
  show (AU + BitVec.ofNat 64 (p.n + s p.a * p.n)).toNat + (p.a - s p.a) * p.n ≤ 2 ^ 64
  rw [hAUn, toNat_at (by omega)]; omega

/-! ## The tree's root to lane 0 of the lanes `B` -/

/-- The last block of `topHeights`, from `R`. -/
abbrev rbList (n : Nat) (R : Nat) : List Instr :=
  ([Impl.SlhDsa.PPC64LE.Thash4.mov .r10 .r23] : List Instr) ++ Impl.SlhDsa.PPC64LE.mulN n .r10 .r11 ++
    ([.add .r10 .r10 .r19] : List Instr) ++
    Impl.SlhDsa.PPC64LE.copyWords .r10 (Layout.laneB 0 + (n + 32)) .r19 R (n / 8)

/-- Where tree `tt`'s root goes. -/
abbrev rootAt (n tt : Nat) : Nat := Layout.laneB 0 + n + 32 + tt * n

theorem rootB_ok (hz : Sz p) {S : Addr} {tt R : Nat} {u : State} (h19 : u.gpr .r19 = S)
    (h23 : u.gpr .r23 = BitVec.ofNat 64 tt) (htk : (tt + 1) * p.n ≤ 1120) (hR : R % 8 = 0)
    (hR' : 4912 ≤ R) (hR'' : R + p.n ≤ 30224)
    (hw : (⟨S, 65536⟩ : Region) ∈ u.wr) {Q : State → Prop}
    (k : ∀ u', Keep [.r10, .r11, .r7] u u' →
      bytesAt u'.mem (at' S (rootAt p.n tt)) p.n = bytesAt u.mem (at' S R) p.n →
      Frame [⟨at' S (rootAt p.n tt), p.n⟩] u.mem u'.mem → Q u') :
    WP isa (.block (rbList p.n R)) u Q := by
  have hn32 := hz.n32
  have e8 : 8 * (p.n / 8) = p.n := by have := hz.n8; omega
  have eB : Layout.laneB 0 = 3728 := rfl
  have htn : tt * p.n + p.n ≤ 1120 := by rw [Nat.add_mul, Nat.one_mul] at htk; omega
  have hn8 := hz.n8
  rw [← List.append_nil (rbList p.n R)]
  simp only [rbList, List.append_assoc, List.cons_append, List.nil_append]
  refine wp_mov (by decide) fun t₁ u₁ => mulNK hz.nv (by decide) (x := tt) (by rw [u₁.gpr, h23])
    fun t₂ o₂ m₂ e₂ => wp_add fun t₃ u₃ => ?_
  have k₃ : Keep [.r10, .r11] u t₃ := (((upK u₁).trans o₂).trans (upK u₃)).mono
  have hm₃ : t₃.mem = u.mem := by rw [u₃.mem, m₂, u₁.mem]
  have g19 : t₃.gpr .r19 = S := by rw [k₃.get .r19, h19]
  have hx₃ : t₃.gpr .r10 = at' S (tt * p.n) := by
    rw [u₃.gpr, e₂, o₂.get .r19, u₁.other _ (by decide), h19, at', BitVec.add_comm]
  have hw₃ : (⟨S, 65536⟩ : Region) ∈ t₃.wr := by rw [k₃.wr]; exact hw
  have hdst : t₃.gpr .r10 + BitVec.ofNat 64 (Layout.laneB 0 + (p.n + 32)) = at' S (rootAt p.n tt) := by
    rw [hx₃, at_add, show tt * p.n + (Layout.laneB 0 + (p.n + 32)) = rootAt p.n tt by simp only [rootAt]; omega]
  have hin : InRegions t₃.wr (at' S (rootAt p.n tt)) p.n := in_scr hw₃ (by simp only [rootAt]; rw [eB]; omega)
  have hdis : Region.Disjoint ⟨at' S (rootAt p.n tt), p.n⟩ ⟨at' S R, p.n⟩ :=
    disj_scr S (.inl (by simp only [rootAt]; rw [eB]; omega)) (by simp only [rootAt]; rw [eB]; omega) (by omega)
  refine copyW (d₂ := Layout.laneB 0 + (p.n + 32)) (d₁ := R) (w := p.n / 8) (by decide) (by decide) hR
    (by rw [eB]; omega) (by omega) (by rw [eB]; omega) (by rw [g19, e8]; exact in_scr' hw₃ (by omega))
    (by rw [hdst, e8]; exact hin) (by rw [hdst, g19, e8]; exact hdis)
    fun u' k' f' c' => WP.block_nil (k u' ((k₃.trans k').mono) ?_ ?_)
  · rw [hdst, e8] at c'; rw [c', g19, hm₃]
  · rw [hdst, e8, hm₃] at f'; exact f'

end VG.Proof.SlhDsa.PPC64LE.Fors
