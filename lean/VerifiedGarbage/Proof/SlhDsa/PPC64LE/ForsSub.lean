module

-- separate module: the heights of a FORS subtree, a stage of `forsSign`'s proof rebuilt only when it changes

public import VerifiedGarbage.Proof.SlhDsa.PPC64LE.ForsLeaves
import VerifiedGarbage.Proof.SlhDsa.Lemmas
import VerifiedGarbage.Proof.Framework.Omega

/-!
# SLH-DSA on PPC64LE: `forsSign`, the parameters of `levels` in a subtree

As AArch64's (`Proof/SlhDsa/AArch64/ForsSub.lean`): the first block of
`subtreeHeights` (`Impl/SlhDsa/PPC64LE/Fors.lean`): `levels`'s parameters in
frame 3 (`capBase = u·2^s`, `adrsBase = t·2^a + u·2^s`, the type
`FORS_TREE`, `kp`) and its arguments (`sb_ok`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.PPC64LE.Fors

open VG VG.PPC64LE
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.PPC64LE (Layout)
open VG.Proof.SlhDsa.PPC64LE.TreeBase
open VG.Proof.X25519.PPC64LE (Upd Mupd wp_add wp_li wp_addi)
open VG.Proof.SlhDsa.PPC64LE.Blocks (wp_std wp_mov)

variable {p : Params}

/-- The first block of `subtreeHeights`. -/
abbrev sbList (n a : Nat) : List Instr :=
  ([.addi .r10 .r24 n, .add .r11 .r27 .r25] : List Instr) ++
    Impl.SlhDsa.PPC64LE.Tree.setParams (.reg .r25) (.reg .r11) (.imm 3) (.reg .r20) ++
    ([Impl.SlhDsa.PPC64LE.Thash4.mov .r3 .r19] : List Instr) ++ Impl.SlhDsa.PPC64LE.lea .r4 .r19 Layout.oN ++
    Impl.SlhDsa.PPC64LE.movV .r5 (2 ^ Impl.SlhDsa.PPC64LE.Fors.s a) ++
    ([.li .r6 0, Impl.SlhDsa.PPC64LE.Thash4.mov .r7 .r10, Impl.SlhDsa.PPC64LE.Thash4.mov .r8 .r21] : List Instr)

/-- The registers the first block writes. -/
abbrev sbRegs : List Reg := [.r3, .r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11]

/-- After the first block of `subtreeHeights`, before the call of `levels`. -/
structure SB (u v : State) (S : Addr) (n a : Nat) : Prop where
  r3 : v.gpr .r3 = S
  r4 : v.gpr .r4 = at' S Layout.oN
  r5 : v.gpr .r5 = BitVec.ofNat 64 (2 ^ Impl.SlhDsa.PPC64LE.Fors.s a)
  r6 : v.gpr .r6 = BitVec.ofNat 64 0
  r7 : v.gpr .r7 = u.gpr .r24 + BitVec.ofNat 64 n
  r8 : v.gpr .r8 = u.gpr .r21
  keep : Keep sbRegs u v
  v0 : varAt v.mem S 3 0 = u.gpr .r25
  v1 : varAt v.mem S 3 1 = u.gpr .r27 + u.gpr .r25
  v2 : varAt v.mem S 3 2 = BitVec.ofNat 64 3
  v3 : varAt v.mem S 3 3 = u.gpr .r20
  frame : Frame [⟨at' S (Layout.oVar 3 0), 32⟩] u.mem v.mem

theorem var3_eq (i : Nat) : Layout.oVar 3 i = 1496 + 8 * i := rfl

theorem readW_write_other' (m : Mem) {a b : Addr} (v : BitVec 64) (h : Mem.Sep a 8 b 8) :
    (m.writeW b v).readW a 64 = m.readW a 64 :=
  Mem.readW_writeW_sep h (by decide)

theorem sb_ok (hz : Sz p) {u : State} {S : Addr} (h19 : u.gpr .r19 = S) (hwS : (⟨S, 65536⟩ : Region) ∈ u.wr)
    {Q : State → Prop} (k : ∀ v, SB u v S p.n p.a → Q v) :
    WP isa (.block (sbList p.n p.a)) u Q := by
  have hn32 := hz.n32
  have hP := pow_s_le p.a
  rw [sbList]
  generalize hMV : Impl.SlhDsa.PPC64LE.movV .r5 (2 ^ Impl.SlhDsa.PPC64LE.Fors.s p.a) = MV
  generalize hLE : Impl.SlhDsa.PPC64LE.lea .r4 .r19 Layout.oN = LE
  simp only [Impl.SlhDsa.PPC64LE.Tree.setParams, Impl.SlhDsa.PPC64LE.Tree.Src.mov, Impl.SlhDsa.PPC64LE.Tree.var,
    List.append_assoc, List.cons_append, List.nil_append]
  refine wp_addi (imm := p.n) (by decide) (by omega) fun t₁ o₁ => wp_add fun t₂ o₂ => ?_
  have g19 : t₂.gpr .r19 = S := by rw [o₂.other _ (by decide), o₁.other _ (by decide), h19]
  have hw₂ : (⟨S, 65536⟩ : Region) ∈ t₂.wr := by rw [o₂.wr, o₁.wr]; exact hwS
  refine wp_mov (by decide) fun t₃ o₃ => wp_std (a := at' S (Layout.oVar 3 0)) (by decide) (by decide)
    (by rw [o₃.other _ (by decide), g19]) (by rw [o₃.wr]; exact in_scr hw₂ (by rw [var3_eq]; omega))
    fun t₄ m₄ => ?_
  refine wp_mov (by decide) fun t₅ o₅ => wp_std (a := at' S (Layout.oVar 3 1)) (by decide) (by decide)
    (by rw [o₅.other _ (by decide), m₄.gpr, o₃.other _ (by decide), g19])
    (by rw [o₅.wr, m₄.wr, o₃.wr]; exact in_scr hw₂ (by rw [var3_eq]; omega)) fun t₆ m₆ => ?_
  refine movV_ok (by decide) fun t₇ o₇ e₇ => wp_std (a := at' S (Layout.oVar 3 2)) (by decide) (by decide)
    (by rw [o₇.get .r19 (by decide), m₆.gpr, o₅.other _ (by decide), m₄.gpr, o₃.other _ (by decide), g19])
    (by rw [o₇.wr, m₆.wr, o₅.wr, m₄.wr, o₃.wr]; exact in_scr hw₂ (by rw [var3_eq]; omega)) fun t₈ m₈ => ?_
  refine wp_mov (by decide) fun t₉ o₉ => wp_std (a := at' S (Layout.oVar 3 3)) (by decide) (by decide)
    (by rw [o₉.other _ (by decide), m₈.gpr, o₇.get .r19 (by decide), m₆.gpr, o₅.other _ (by decide), m₄.gpr,
      o₃.other _ (by decide), g19])
    (by rw [o₉.wr, m₈.wr, o₇.wr, m₆.wr, o₅.wr, m₄.wr, o₃.wr]; exact in_scr hw₂ (by rw [var3_eq]; omega))
    fun t₁₀ m₁₀ => ?_
  have K₁₀ : Keep [.r9] t₂ t₁₀ := (((((((upK o₃).trans (muK m₄)).trans (upK o₅)).trans (muK m₆)).trans
    (Keep.ofOnly o₇)).trans (muK m₈)).trans ((upK o₉).trans (muK m₁₀))).mono
  have a0 : t₂.gpr .r25 = u.gpr .r25 := by rw [o₂.other _ (by decide), o₁.other _ (by decide)]
  have a1 : t₄.gpr .r11 = u.gpr .r27 + u.gpr .r25 := by
    rw [m₄.gpr, o₃.other _ (by decide), o₂.gpr, o₁.other _ (by decide), o₁.other _ (by decide)]
  have a2 : t₈.gpr .r20 = u.gpr .r20 := by
    rw [m₈.gpr, o₇.get .r20 (by decide), m₆.gpr, o₅.other _ (by decide), m₄.gpr, o₃.other _ (by decide),
      o₂.other _ (by decide), o₁.other _ (by decide)]
  have hm₁₀ : t₁₀.mem = (((t₂.mem.writeW (at' S (Layout.oVar 3 0)) (u.gpr .r25)).writeW
      (at' S (Layout.oVar 3 1)) (u.gpr .r27 + u.gpr .r25)).writeW (at' S (Layout.oVar 3 2)) (BitVec.ofNat 64 3)).writeW
      (at' S (Layout.oVar 3 3)) (u.gpr .r20) := by
    rw [m₁₀.mem, o₉.gpr, o₉.mem, m₈.mem, e₇, o₇.mem, m₆.mem, o₅.gpr, o₅.mem, m₄.mem, o₃.gpr, o₃.mem, a0, a1, a2]
  have hc : ∀ i < 4, (⟨at' S (Layout.oVar 3 0), 32⟩ : Region).Contains (at' S (Layout.oVar 3 i)) (64 / 8) :=
    fun i hi => Offset.contains S (by rw [var3_eq, var3_eq]; omega) (by rw [var3_eq, var3_eq]; omega)
      (by rw [var3_eq]; omega)
  have hfw : Frame [⟨at' S (Layout.oVar 3 0), 32⟩] t₂.mem t₁₀.mem := by
    rw [hm₁₀]
    exact ((((Frame.refl _ _).writeW (List.mem_singleton_self _) _ (hc 0 (by decide))).writeW
      (List.mem_singleton_self _) _ (hc 1 (by decide))).writeW (List.mem_singleton_self _) _
      (hc 2 (by decide))).writeW (List.mem_singleton_self _) _ (hc 3 (by decide))
  -- the arguments
  refine wp_mov (by decide) fun t₁₁ o₁₁ => ?_
  subst hLE hMV
  refine lea_ok (off := Layout.oN) (by decide) (.inl (by decide)) (by decide) fun t₁₂ o₁₂ e₁₂ => ?_
  refine movV_ok (by omega) fun t₁₃ o₁₃ e₁₃ => ?_
  refine wp_li (by decide) fun t₁₄ o₁₄ => wp_mov (by decide) fun t₁₅ o₁₅ => wp_mov (by decide) fun t₁₆ o₁₆ =>
    WP.block_nil (k t₁₆ ?_)
  have O : Keep [.r3, .r4, .r5, .r6, .r7, .r8] t₁₀ t₁₆ :=
    (((((upK o₁₁).trans (Keep.ofOnly o₁₂)).trans (Keep.ofOnly o₁₃)).trans (upK o₁₄)).trans
      ((upK o₁₅).trans (upK o₁₆))).mono
  have hmO : t₁₆.mem = t₁₀.mem := by rw [o₁₆.mem, o₁₅.mem, o₁₄.mem, o₁₃.mem, o₁₂.mem, o₁₁.mem]
  have g10 : t₁₀.gpr .r10 = u.gpr .r24 + BitVec.ofNat 64 p.n := by rw [K₁₀.get .r10, o₂.other _ (by decide), o₁.gpr]
  have g19' : t₁₀.gpr .r19 = S := by rw [K₁₀.get .r19, g19]
  have hsep : ∀ i j, i < 4 → j < 4 → i ≠ j → Mem.Sep (at' S (Layout.oVar 3 i)) 8 (at' S (Layout.oVar 3 j)) 8 :=
    fun i j hi hj hij => Offset.sep S (by rw [var3_eq, var3_eq]; omega) (by rw [var3_eq]; omega) (by rw [var3_eq]; omega)
  have hv : ∀ i, varAt t₁₆.mem S 3 i = t₁₀.mem.readW (at' S (Layout.oVar 3 i)) 64 := fun i => by
    simp only [varAt]; rw [hmO]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [o₁₆.other _ (by decide), o₁₅.other _ (by decide), o₁₄.other _ (by decide), o₁₃.get .r3 (by decide),
      o₁₂.get .r3 (by decide), o₁₁.gpr, g19']
  · rw [o₁₆.other _ (by decide), o₁₅.other _ (by decide), o₁₄.other _ (by decide), o₁₃.get .r4 (by decide), e₁₂,
      o₁₁.other _ (by decide), g19']
  · rw [o₁₆.other _ (by decide), o₁₅.other _ (by decide), o₁₄.other _ (by decide), e₁₃]
  · rw [o₁₆.other _ (by decide), o₁₅.other _ (by decide), o₁₄.gpr]
  · rw [o₁₆.other _ (by decide), o₁₅.gpr, o₁₄.other _ (by decide), o₁₃.get .r10 (by decide), o₁₂.get .r10 (by decide),
      o₁₁.other _ (by decide), g10]
  · rw [o₁₆.gpr, o₁₅.other _ (by decide), o₁₄.other _ (by decide), o₁₃.get .r21 (by decide), o₁₂.get .r21 (by decide),
      o₁₁.other _ (by decide), K₁₀.get .r21, o₂.other _ (by decide), o₁.other _ (by decide)]
  · exact ((((upK o₁).trans (upK o₂)).trans K₁₀).trans O).mono
  · rw [hv, hm₁₀, readW_write_other' _ _ (hsep 0 3 (by decide) (by decide) (by decide)),
      readW_write_other' _ _ (hsep 0 2 (by decide) (by decide) (by decide)),
      readW_write_other' _ _ (hsep 0 1 (by decide) (by decide) (by decide)), Mem.readW_writeW_self64]
  · rw [hv, hm₁₀, readW_write_other' _ _ (hsep 1 3 (by decide) (by decide) (by decide)),
      readW_write_other' _ _ (hsep 1 2 (by decide) (by decide) (by decide)), Mem.readW_writeW_self64]
  · rw [hv, hm₁₀, readW_write_other' _ _ (hsep 2 3 (by decide) (by decide) (by decide)), Mem.readW_writeW_self64]
  · rw [hv, hm₁₀, Mem.readW_writeW_self64]
  · rw [hmO, show u.mem = t₂.mem by rw [o₂.mem, o₁.mem]]; exact hfw

end VG.Proof.SlhDsa.PPC64LE.Fors
