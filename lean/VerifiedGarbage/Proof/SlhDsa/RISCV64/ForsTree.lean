module

-- separate module: the heights of a FORS tree, a stage of `forsSign`'s proof rebuilt only when it changes

public import VerifiedGarbage.Proof.SlhDsa.RISCV64.ForsLeaf
public import VerifiedGarbage.Proof.SlhDsa.ForsSpec
import VerifiedGarbage.Proof.SlhDsa.Lemmas
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega

/-!
# SLH-DSA on RISC-V: `forsSign`, the heights of a tree

`levels`'s parameters in frame 3 (`setParams_ok`) and its arguments
(`largs_ok`), its call (`lcall_ok`); `subtreeHeights`
(`Impl/SlhDsa/RISCV64/Fors.lean`): `levels` over a subtree's leaves, its
root to the subtree roots (`subH_ok`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.RISCV64.ForsSign

open VG VG.RISCV64 VG.RISCV64.Steps VG.Proof.SlhDsa.RISCV64.Blocks
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.RISCV64
open VG.Proof.SlhDsa (fld)
open VG.Proof.SlhDsa.X86_64.Fors (node sib up_node pick_eq)

variable {p : Params}

theorem ovar3_eq (i : Nat) : Layout.oVar 3 i = 472 + 8 * i := rfl

/-! ## `levels`'s parameters and arguments -/

/-- The value `Tree.Src.mov` puts in `t0`. -/
def srcv (s : State) : Tree.Src → BitVec 64
  | .reg r => s.gpr r
  | .imm v => BitVec.ofNat 64 v

/-- What a source needs: an immediate below `2³¹`, a register other than `t0`. -/
def SrcOk : Tree.Src → Prop
  | .reg r => r ≠ .t0
  | .imm v => v < 2 ^ 31

theorem srcv_keep {s s' : State} (hk : Keep [.t0] s s') {c : Tree.Src} (hc : SrcOk c) : srcv s' c = srcv s c := by
  cases c with
  | reg r => exact hk.get r (by simpa [SrcOk] using hc)
  | imm v => rfl

theorem src_ok {s : State} {c : Tree.Src} (hc : SrcOk c) {is : List Instr} {Q : State → Prop}
    (k : ∀ s', Only [.t0] s s' → s'.gpr .t0 = srcv s c → WP isa (.block is) s' Q) :
    WP isa (.block (c.mov ++ is)) s Q := by
  cases c with
  | reg r =>
    simp only [Tree.Src.mov, List.cons_append, List.nil_append]
    exact wp_mv fun s' u => k s' (upd_only u) u.gpr
  | imm v => exact movV_ok hc k

theorem readW_other (m : Mem) {a b : Addr} (v : BitVec 64) (h : Mem.Sep a 8 b 8) :
    (m.writeW b v).readW a 64 = m.readW a 64 :=
  Mem.readW_writeW_sep h (by decide)

/-- `Tree.setParams`: frame 3's variables `capBase`, `adrsBase`, `type` and `kp`. -/
theorem setParams_ok {s : State} {S : Addr} (h2 : s.gpr .s2 = S) (hal : S.toNat % 8 = 0)
    (hfit : S.toNat + 65536 ≤ 2 ^ 64) (hw : (⟨S, 65536⟩ : Region) ∈ s.wr) {c₀ c₁ c₂ c₃ : Tree.Src}
    (o₀ : SrcOk c₀) (o₁ : SrcOk c₁) (o₂ : SrcOk c₂) (o₃ : SrcOk c₃) {is : List Instr} {Q : State → Prop}
    (k : ∀ s', Keep [.t0] s s' → varAt s'.mem S 3 0 = srcv s c₀ → varAt s'.mem S 3 1 = srcv s c₁ →
      varAt s'.mem S 3 2 = srcv s c₂ → varAt s'.mem S 3 3 = srcv s c₃ →
      Frame [⟨at' S (Layout.oVar 3 0), 32⟩] s.mem s'.mem → WP isa (.block is) s' Q) :
    WP isa (.block (Tree.setParams c₀ c₁ c₂ c₃ ++ is)) s Q := by
  have hal' : ∀ i < 4, (at' S (Layout.oVar 3 i)).toNat % 8 = 0 := fun i hi =>
    al_at hal (by rw [ovar3_eq]; omega_using [hfit, hi]) (by rw [ovar3_eq]; omega_using [])
  have hin : ∀ {t : State}, t.wr = s.wr → ∀ i < 4, InRegions t.wr (at' S (Layout.oVar 3 i)) 8 := fun w i hi => by
    rw [w]; exact in_scr hw (by rw [ovar3_eq]; omega_using [hi])
  simp only [Tree.setParams, Tree.var, List.append_assoc, List.cons_append, List.nil_append]
  refine src_ok o₀ fun t₁ q₁ e₁ => wp_sd (a := at' S (Layout.oVar 3 0)) (by decide)
    (by rw [q₁.get _ (by decide), h2]) (hal' 0 (by decide)) (hin q₁.wr 0 (by decide)) fun t₂ m₂ => ?_
  have K₂ : Keep [.t0] s t₂ := q₁.keep.trans (mupd_keep m₂)
  refine src_ok o₁ fun t₃ q₃ e₃ => wp_sd (a := at' S (Layout.oVar 3 1)) (by decide)
    (by rw [q₃.get _ (by decide), K₂.get _ (by decide), h2]) (hal' 1 (by decide))
    (hin (by rw [q₃.wr, K₂.wr]) 1 (by decide)) fun t₄ m₄ => ?_
  have K₄ : Keep [.t0] s t₄ := ((K₂.trans q₃.keep).trans (mupd_keep m₄)).mono (by simp)
  refine src_ok o₂ fun t₅ q₅ e₅ => wp_sd (a := at' S (Layout.oVar 3 2)) (by decide)
    (by rw [q₅.get _ (by decide), K₄.get _ (by decide), h2]) (hal' 2 (by decide))
    (hin (by rw [q₅.wr, K₄.wr]) 2 (by decide)) fun t₆ m₆ => ?_
  have K₆ : Keep [.t0] s t₆ := ((K₄.trans q₅.keep).trans (mupd_keep m₆)).mono (by simp)
  refine src_ok o₃ fun t₇ q₇ e₇ => wp_sd (a := at' S (Layout.oVar 3 3)) (by decide)
    (by rw [q₇.get _ (by decide), K₆.get _ (by decide), h2]) (hal' 3 (by decide))
    (hin (by rw [q₇.wr, K₆.wr]) 3 (by decide)) fun t₈ m₈ => ?_
  have K₈ : Keep [.t0] s t₈ := ((K₆.trans q₇.keep).trans (mupd_keep m₈)).mono (by simp)
  have hm : t₈.mem = (((s.mem.writeW (at' S (Layout.oVar 3 0)) (srcv s c₀)).writeW
      (at' S (Layout.oVar 3 1)) (srcv s c₁)).writeW (at' S (Layout.oVar 3 2)) (srcv s c₂)).writeW
      (at' S (Layout.oVar 3 3)) (srcv s c₃) := by
    rw [m₈.mem, q₇.mem, m₆.mem, q₅.mem, m₄.mem, q₃.mem, m₂.mem, q₁.mem, e₁, e₃, e₅, e₇, srcv_keep K₂ o₁,
      srcv_keep K₄ o₂, srcv_keep K₆ o₃]
  have hsep : ∀ i j, i < 4 → j < 4 → i ≠ j → Mem.Sep (at' S (Layout.oVar 3 i)) 8 (at' S (Layout.oVar 3 j)) 8 :=
    fun i j hi hj hij => Offset.sep S (by rw [ovar3_eq, ovar3_eq]; omega_using [hij])
      (by rw [ovar3_eq]; omega_using [hi]) (by rw [ovar3_eq]; omega_using [hj])
  have hc : ∀ i < 4, (⟨at' S (Layout.oVar 3 0), 32⟩ : Region).Contains (at' S (Layout.oVar 3 i)) (64 / 8) :=
    fun i hi => Offset.contains S (by rw [ovar3_eq, ovar3_eq]; omega_using [])
      (by rw [ovar3_eq, ovar3_eq]; omega_using [hi]) (by rw [ovar3_eq]; omega_using [])
  refine k t₈ K₈ ?_ ?_ ?_ ?_ ?_
  · simp only [varAt]
    rw [hm, readW_other _ _ (hsep 0 3 (by decide) (by decide) (by decide)),
      readW_other _ _ (hsep 0 2 (by decide) (by decide) (by decide)),
      readW_other _ _ (hsep 0 1 (by decide) (by decide) (by decide)), Mem.readW_writeW_self64]
  · simp only [varAt]
    rw [hm, readW_other _ _ (hsep 1 3 (by decide) (by decide) (by decide)),
      readW_other _ _ (hsep 1 2 (by decide) (by decide) (by decide)), Mem.readW_writeW_self64]
  · simp only [varAt]
    rw [hm, readW_other _ _ (hsep 2 3 (by decide) (by decide) (by decide)), Mem.readW_writeW_self64]
  · simp only [varAt]
    rw [hm, Mem.readW_writeW_self64]
  · rw [hm]
    exact ((((Frame.refl _ _).writeW (List.mem_singleton_self _) _ (hc 0 (by decide))).writeW
      (List.mem_singleton_self _) _ (hc 1 (by decide))).writeW (List.mem_singleton_self _) _
      (hc 2 (by decide))).writeW (List.mem_singleton_self _) _ (hc 3 (by decide))

/-- The arguments of `levels`: `scratch`, the nodes, `count`, `z₀`, the path
from `t2`, the index from `s4`. -/
theorem largs_ok {s : State} {C z : Nat} (hC : C < 2 ^ 31) (hz : z < 2048) {is : List Instr} {Q : State → Prop}
    (k : ∀ s', Only [.a0, .a1, .a2, .a3, .a4, .a5] s s' → s'.gpr .a0 = s.gpr .s2 →
      s'.gpr .a1 = s.gpr .s2 + BitVec.ofNat 64 Layout.oN → s'.gpr .a2 = BitVec.ofNat 64 C →
      s'.gpr .a3 = BitVec.ofNat 64 z → s'.gpr .a4 = s.gpr .t2 → s'.gpr .a5 = s.gpr .s4 → WP isa (.block is) s' Q) :
    WP isa (.block (Thash4.mov .a0 .s2 :: (lea .a1 .s2 Layout.oN ++ (movV .a2 C ++
      (.li .a3 (z : Int) :: Thash4.mov .a4 .t2 :: Thash4.mov .a5 .s4 :: is))))) s Q := by
  refine wp_mv fun t₁ u₁ => lea_ok (.inr (by decide)) (by decide) fun t₂ o₂ e₂ => movV_ok hC fun t₃ o₃ e₃ => ?_
  refine wp_li hz fun t₄ u₄ => wp_mv fun t₅ u₅ => wp_mv fun t₆ u₆ => k t₆ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact ((((((upd_only u₁).trans o₂).trans o₃).trans (upd_only u₄)).trans (upd_only u₅)).trans
      (upd_only u₆)).mono (by simp)
  · rw [u₆.other _ (by decide), u₅.other _ (by decide), u₄.other _ (by decide), o₃.get _ (by decide),
      o₂.get _ (by decide), u₁.gpr]
  · rw [u₆.other _ (by decide), u₅.other _ (by decide), u₄.other _ (by decide), o₃.get _ (by decide), e₂,
      u₁.other _ (by decide)]
  · rw [u₆.other _ (by decide), u₅.other _ (by decide), u₄.other _ (by decide), e₃]
  · rw [u₆.other _ (by decide), u₅.other _ (by decide), u₄.gpr]
  · rw [u₆.other _ (by decide), u₅.gpr, u₄.other _ (by decide), o₃.get _ (by decide), o₂.get _ (by decide),
      u₁.other _ (by decide)]
  · rw [u₆.gpr, u₅.other _ (by decide), u₄.other _ (by decide), o₃.get _ (by decide), o₂.get _ (by decide),
      u₁.other _ (by decide)]

/-! ## The call of `levels` -/

/-- The regions of a call on `scratch` and the part `O'` of `σ`'s buffer. -/
theorem regions_callF {σ v : State} {S : Addr} {O O' : Region} (hR : Regions σ S [] O)
    (hsub : Region.Sub O' O) (hfit : O'.base.toNat + O'.len ≤ 2 ^ 64) (hsp : v.sp = σ.sp) :
    Regions (v.callEntry.withRegions [] [⟨S, scratchLen⟩, O']) S [] O' := by
  have e : (v.callEntry.withRegions [] [⟨S, scratchLen⟩, O']).sp = σ.sp := by
    rw [State.withRegions_sp, State.callEntry_sp, hsp]
  exact ⟨rfl, rfl, hR.scr_fit, hR.scr_al, by rw [e]; exact hR.sp_al, hfit, hR.out_scr.sub_left hsub,
    fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil, by rw [e]; exact hR.sp_le,
    by rw [e]; exact hR.stk_scr, by rw [e]; exact hR.stk_out.sub_right hsub, fun _ h => absurd h List.not_mem_nil⟩

section
variable {σ : State} {S SIG : Addr} {kp : Nat} {pkSeed a16 skSeed : List Byte}
  {hE : Entry p σ S SIG kp pkSeed a16 skSeed} {t₀ : State}

/-- `levels`'s precondition at a call on the `2^h` nodes at `oN`, the path at `SIG + dA`. -/
theorem lpre_ok (hF : Front p σ S SIG kp t₀) {v : State} (hb : Base hE t₀ v) {h z₀ idx dA : Nat}
    (e0 : v.gpr .a0 = S) (e1 : v.gpr .a1 = at' S Layout.oN) (e2 : v.gpr .a2 = BitVec.ofNat 64 (2 ^ h))
    (e3 : v.gpr .a3 = BitVec.ofNat 64 z₀) (e4 : v.gpr .a4 = SIG + BitVec.ofNat 64 dA)
    (e5 : v.gpr .a5 = BitVec.ofNat 64 idx) (hh : 1 ≤ h) (hh9 : h ≤ 9) (hz : z₀ + h ≤ 14) (hidx : idx < 2 ^ 32)
    (hdA : dA + h * p.n ≤ p.forsSigLen) (hvars : ∀ i < 4, (varAt v.mem S 3 i).toNat < 2 ^ 32) :
    (levelsContract p).pre (v.callEntry.withRegions [] [⟨S, scratchLen⟩, ⟨SIG + BitVec.ofNat 64 dA, h * p.n⟩]) ∧
      Covers [⟨S, scratchLen⟩, ⟨SIG + BitVec.ofNat 64 dA, h * p.n⟩] v.wr := by
  have hz8 := hE.hz
  have hn32 := hz8.n32
  have hn16 := hz8.n16
  have h512 : 2 ^ h ≤ 512 := Nat.pow_le_pow_right (by decide) hh9
  have hSf := hE.sig_fit
  have hhn : 1 ≤ h * p.n := Nat.mul_pos hh (by omega_using [hn16])
  have h2h : (BitVec.ofNat 64 (2 ^ h)).toNat = 2 ^ h := by rw [BitVec.toNat_ofNat]; omega_using [h512]
  let W : List Region := [⟨S, scratchLen⟩, ⟨SIG + BitVec.ofNat 64 dA, h * p.n⟩]
  have E : ∀ r, r ∉ linkRegs → (v.callEntry.withRegions [] W).gpr r = v.gpr r := fun r hr => Levels.ce_gpr _ _ hr
  have hlog : heightsOf (v.callEntry.withRegions [] W) = h := by
    simp only [heightsOf]; rw [E _ (by decide), e2, h2h, Nat.log2_two_pow]
  have hsub : Region.Sub ⟨SIG + BitVec.ofNat 64 dA, h * p.n⟩ ⟨SIG, p.forsSigLen⟩ := Offset.sub_base SIG hdA
  have henv := hb.env hF
  have hvm : ∀ i, varAt (v.callEntry.withRegions [] W).mem S 3 i = varAt v.mem S 3 i := fun _ => rfl
  have hc : Covers W v.wr := Covers.of_sub fun r hr => by
    simp only [W, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨_, hE.scr_mem hb.wr, 0, scr0 S, by simp [scratchLen]⟩
    · exact ⟨_, hE.sig_mem hb.wr, dA, rfl, hdA⟩
  have hpre : (levelsContract p).pre (v.callEntry.withRegions [] W) := by
    refine ⟨?_, ⟨pkSeed, a16, ?_⟩, by rw [E _ (by decide), E _ (by decide), e0, e1], by rw [hlog]; exact hh,
      by rw [hlog, E _ (by decide), e3, BitVec.toNat_ofNat]; omega_using [hz],
      by rw [hlog, E _ (by decide), e2, h2h],
      by rw [E _ (by decide), e2, h2h, show Layout.nodeSlots = 520 from rfl]
         have := Nat.mul_le_mul (show 2 ^ h + 8 ≤ 520 by omega_using [h512]) hn32; omega_using [this],
      by rw [E _ (by decide), e5, BitVec.toNat_ofNat]; omega_using [hidx], ?_, ?_, ?_, ?_⟩
    · rw [E _ (by decide), E _ (by decide), e0, e4, hlog]
      exact regions_callF hE.reg hsub (by
        show (SIG + BitVec.ofNat 64 dA).toNat + h * p.n ≤ 2 ^ 64
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show dA < 2 ^ 64 by omega_using [hSf, hdA, hhn]),
          Nat.mod_eq_of_lt (show SIG.toNat + dA < 2 ^ 64 by omega_using [hSf, hdA, hhn])]
        omega_using [hSf, hdA]) hb.sp
    · rw [E _ (by decide), e0, State.withRegions_mem, State.callEntry_mem]; exact henv
    all_goals rw [E _ (by decide), e0, hvm]; exact hvars _ (by decide)
  exact ⟨hpre, hc⟩

/-- A call of `levels` on the `2^h` nodes at `oN`, the path at `SIG + dA`. -/
theorem lcall_ok (hF : Front p σ S SIG kp t₀) {t4 : Prog isa}
    (hv : Verified RISCV64.target t4 (thash4Contract (famOf p) 4 p.n)) (hd : sdepth t4 ≤ t4Stack) (name ln : String)
    {v : State} (hb : Base hE t₀ v) {h z₀ idx dA : Nat}
    (e0 : v.gpr .a0 = S) (e1 : v.gpr .a1 = at' S Layout.oN) (e2 : v.gpr .a2 = BitVec.ofNat 64 (2 ^ h))
    (e3 : v.gpr .a3 = BitVec.ofNat 64 z₀) (e4 : v.gpr .a4 = SIG + BitVec.ofNat 64 dA)
    (e5 : v.gpr .a5 = BitVec.ofNat 64 idx) (hh : 1 ≤ h) (hh9 : h ≤ 9) (hz : z₀ + h ≤ 14) (hidx : idx < 2 ^ 32)
    (hdA : dA + h * p.n ≤ p.forsSigLen) (hvars : ∀ i < 4, (varAt v.mem S 3 i).toNat < 2 ^ 32) {Q : State → Prop}
    (k : ∀ s', Base hE t₀ s' → (∀ r ∈ preserved, s'.gpr r = v.gpr r) →
      bytesAt s'.mem (at' S Layout.oN) p.n =
        (upNodes p pkSeed a16 (varAt v.mem S 3 2).toNat (varAt v.mem S 3 3).toNat (varAt v.mem S 3 1).toNat z₀
          (nodesAt p v.mem (at' S Layout.oN) (2 ^ h)) h).getD 0 [] →
      (∀ r < h, bytesAt s'.mem (SIG + BitVec.ofNat 64 (dA + r * p.n)) p.n =
        xorB (bytesAt v.mem (SIG + BitVec.ofNat 64 (dA + r * p.n)) p.n)
          (pick p.n (upNodes p pkSeed a16 (varAt v.mem S 3 2).toNat (varAt v.mem S 3 3).toNat
            (varAt v.mem S 3 1).toNat z₀ (nodesAt p v.mem (at' S Layout.oN) (2 ^ h)) r)
            ((varAt v.mem S 3 0).toNat / 2 ^ (z₀ + r)) idx (z₀ + r))) →
      Frame (levelsChanges p S (at' S Layout.oN) (2 ^ h) ++ [⟨SIG + BitVec.ofNat 64 dA, h * p.n⟩,
        below σ.sp t4Stack]) v.mem s'.mem → Q s') :
    WP isa (.call ln (Tree.levels ⟨p.n, p.len⟩ name t4)) v Q := by
  have hz8 := hE.hz
  have hn32 := hz8.n32
  have hn16 := hz8.n16
  have h512 : 2 ^ h ≤ 512 := Nat.pow_le_pow_right (by decide) hh9
  have hSf := hE.sig_fit
  have hhn : 1 ≤ h * p.n := Nat.mul_pos hh (by omega_using [hn16])
  have h2h : (BitVec.ofNat 64 (2 ^ h)).toNat = 2 ^ h := by rw [BitVec.toNat_ofNat]; omega_using [h512]
  obtain ⟨hpre, hc⟩ := lpre_ok hF hb e0 e1 e2 e3 e4 e5 hh hh9 hz hidx hdA hvars
  obtain ⟨W, hW⟩ : ∃ W : List Region, W = [⟨S, scratchLen⟩, ⟨SIG + BitVec.ofNat 64 dA, h * p.n⟩] := ⟨_, rfl⟩
  rw [← hW] at hpre hc
  have E : ∀ r, r ∉ linkRegs → (v.callEntry.withRegions [] W).gpr r = v.gpr r := fun r hr => Levels.ce_gpr _ _ hr
  have hlog : heightsOf (v.callEntry.withRegions [] W) = h := by
    simp only [heightsOf]; rw [E _ (by decide), e2, h2h, Nat.log2_two_pow]
  have hsub : Region.Sub ⟨SIG + BitVec.ofNat 64 dA, h * p.n⟩ ⟨SIG, p.forsSigLen⟩ := Offset.sub_base SIG hdA
  have henv := hb.env hF
  refine WP.callAny (k := levelsContract p) (Levels.levels_correct hz8 hv hd name) hpre
    (by rw [List.nil_append]; exact Covers.right hc) hc (fun s' h₁ h₂ h₃ _ h₅ hpost => ?_)
    (by rw [Levels.levels_sdepth]; unfold t4Stack at hd; omega_using [hd])
  have E0 : (v.callEntry.withRegions [] W).gpr .a0 = S := by rw [E _ (by decide), e0]
  have E1 : (v.callEntry.withRegions [] W).gpr .a1 = at' S Layout.oN := by rw [E _ (by decide), e1]
  have E2 : ((v.callEntry.withRegions [] W).gpr .a2).toNat = 2 ^ h := by rw [E _ (by decide), e2, h2h]
  have E3 : ((v.callEntry.withRegions [] W).gpr .a3).toNat = z₀ := by
    rw [E _ (by decide), e3, BitVec.toNat_ofNat]; omega_using [hz]
  have E4 : (v.callEntry.withRegions [] W).gpr .a4 = SIG + BitVec.ofNat 64 dA := by rw [E _ (by decide), e4]
  have E5 : ((v.callEntry.withRegions [] W).gpr .a5).toNat = idx := by
    rw [E _ (by decide), e5, BitVec.toNat_ofNat]; omega_using [hidx]
  have hvsp : v.sp = σ.sp := hb.sp
  simp only [levelsContract, E0, E1, E2, E3, E4, E5, hlog, State.withRegions_mem, State.callEntry_mem,
    State.withRegions_sp, State.callEntry_sp, hvsp] at hpost
  obtain ⟨-, root₂, auth₂, fr₂⟩ := hpost pkSeed a16 henv
  have hsub' : ∀ r ∈ levelsChanges p S (at' S Layout.oN) (2 ^ h) ++ [⟨SIG + BitVec.ofNat 64 dA, h * p.n⟩,
      below σ.sp t4Stack], ∃ R ∈ allw p S SIG σ.sp, Region.Sub r R := by
    intro r hr
    simp only [levelsChanges, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil,
      or_false] at hr
    rcases hr with (⟨j, hj, rfl⟩ | (rfl | rfl | rfl)) | (rfl | rfl)
    · exact lR_allw hz8 S SIG σ.sp hj
    · exact ⟨_, by simp [allw], fun _ h => h⟩
    · exact ⟨⟨at' S 384, 128⟩, by simp [allw], fun _ h => h⟩
    · exact ⟨⟨at' S Layout.oN, 32 * Layout.nodeSlots⟩, by simp [allw], Region.sub_prefix (by
        rw [show Layout.nodeSlots = 520 from rfl]; have := Nat.mul_le_mul (show 2 ^ h + 8 ≤ 520 by omega_using [h512]) hn32
        omega_using [this])⟩
    · exact ⟨⟨SIG, p.forsSigLen⟩, by simp [allw], hsub⟩
    · exact ⟨_, by simp [allw], fun _ h => h⟩
  have hb' : Base hE t₀ s' := hb.ofFrame' h₁ h₂ h₃ (fun r hr => h₅ r (lr_pres r hr)) fr₂ hsub'
  refine k s' hb' h₅ root₂ (fun r hr => ?_) fr₂
  have := auth₂ r hr
  rwa [addr_add] at this

end

/-! ## The root of a subtree to the subtree roots -/

theorem ushr_ofNat {x : Nat} (hx : x < 2 ^ 64) (k : Nat) :
    BitVec.ofNat 64 x >>> k = BitVec.ofNat 64 (x / 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx,
    Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hx)]

/-- The last block of `subtreeHeights`: node 0 at `oN` to subtree root `U / 2^s`. -/
theorem rc_ok (hz : Sz p) {S : Addr} {U : Nat} {u : State} (h2 : u.gpr .s2 = S)
    (h7 : u.gpr .s7 = BitVec.ofNat 64 U) (hU : U < 2 ^ 32) (hR : U / 2 ^ Fors.s p.a < 32)
    (hw : (⟨S, 65536⟩ : Region) ∈ u.wr) (hal : S.toNat % 8 = 0) (hfit : S.toNat + 65536 ≤ 2 ^ 64)
    {Q : State → Prop}
    (k : ∀ u', Keep [.t2, .t3, .t4, .t6] u u' →
      bytesAt u'.mem (at' S (Layout.oRoots + U / 2 ^ Fors.s p.a * p.n)) p.n = bytesAt u.mem (at' S Layout.oN) p.n →
      Frame [⟨at' S (Layout.oRoots + U / 2 ^ Fors.s p.a * p.n), p.n⟩] u.mem u'.mem → Q u') :
    WP isa (.block (([.shift .srl .d .t2 .s7 (Fors.s p.a)] : List Instr) ++ mulN (⟨p.n, p.len⟩ : Layout).n .t2 .t3 ++
      ([.add .t2 .t2 .s2] : List Instr) ++ lea .t3 .t2 Layout.oRoots ++ lea .t4 .s2 Layout.oN ++
      copyWords .t3 0 .t4 0 ((⟨p.n, p.len⟩ : Layout).n / 8))) u Q := by
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  have hn32 := hz.n32
  have e8 : 8 * (p.n / 8) = p.n := by have := hz.n8; omega_using [this]
  have hRn : U / 2 ^ Fors.s p.a * p.n + p.n ≤ 1024 := by
    have := Nat.mul_le_mul (show U / 2 ^ Fors.s p.a + 1 ≤ 32 by omega_using [hR]) hn32
    rw [Nat.add_mul, Nat.one_mul] at this; omega_using [this]
  have hR8 : (U / 2 ^ Fors.s p.a * p.n) % 8 = 0 := by
    rw [Nat.mul_mod, hz.n8, Nat.mul_zero, Nat.zero_mod]
  rw [← List.append_nil (copyWords _ _ _ _ _)]
  refine wp_srl (by have := s_le9 p.a; omega_using [this]) fun t₁ u₁ => mulN_ok hz.nv (by decide) fun t₂ o₂ e₂ =>
    wp_add fun t₃ u₃ => lea_ok (.inr (by decide)) (by decide) fun t₄ o₄ e₄ =>
    lea_ok (.inr (by decide)) (by decide) fun t₅ o₅ e₅ => ?_
  have O₅ : Only [.t2, .t3, .t4] u t₅ :=
    (((((upd_only u₁).trans o₂).trans (upd_only u₃)).trans o₄).trans o₅).mono (by simp)
  have K₅ : Keep [.t2, .t3, .t4] u t₅ := O₅.keep
  have g2 : t₅.gpr .s2 = S := by rw [K₅.get _ (by decide), h2]
  have hx₃ : t₃.gpr .t2 = at' S (U / 2 ^ Fors.s p.a * p.n) := by
    rw [u₃.gpr, e₂, u₁.gpr, o₂.get .s2 (by decide), u₁.other _ (by decide), h2, h7, ushr_ofNat (by omega_using [hU]),
      BitVec.ofNat_mul_ofNat, at', BitVec.add_comm]
  have hdst : t₅.gpr .t3 + BitVec.ofNat 64 0 = at' S (Layout.oRoots + U / 2 ^ Fors.s p.a * p.n) := by
    rw [BitVec.add_zero, o₅.get _ (by decide), e₄, hx₃, at_add, Nat.add_comm]
  have hsrc : t₅.gpr .t4 + BitVec.ofNat 64 0 = at' S Layout.oN := by
    rw [BitVec.add_zero, e₅, o₄.get _ (by decide), u₃.other _ (by decide), o₂.get _ (by decide),
      u₁.other _ (by decide), h2]
  have hw₅ : (⟨S, 65536⟩ : Region) ∈ t₅.wr := by rw [K₅.wr]; exact hw
  have hdis : Region.Disjoint ⟨at' S (Layout.oRoots + U / 2 ^ Fors.s p.a * p.n), p.n⟩ ⟨at' S Layout.oN, p.n⟩ :=
    disj_scr S (.inr (by rw [oN_eq, oRoots_eq]; omega_using [hn32])) (by rw [oRoots_eq]; omega_using [hRn])
      (by rw [oN_eq]; omega_using [hn32])
  refine copyWords_ok (d₁ := 0) (d₂ := 0) (w := p.n / 8) (by decide) (by decide) (by omega_using [e8, hn32])
    (by omega_using [e8, hn32])
    (by rw [hsrc]; exact al_at hal (by rw [oN_eq]; omega_using [hfit]) (by rw [oN_eq]))
    (by rw [hdst]; exact al_at hal (by rw [oRoots_eq]; omega_using [hfit, hRn]) (by rw [oRoots_eq]; omega_using [hR8]))
    ⟨by rw [hsrc, e8]; exact in_scr' hw₅ (by rw [oN_eq]; omega_using [hn32]),
      by rw [hdst, e8]; exact in_scr hw₅ (by rw [oRoots_eq]; omega_using [hRn]),
      by rw [hdst, hsrc, e8]; exact hdis, by omega_using [e8, hn32]⟩
    fun u' k' f' c' => WP.block_nil (k u' ((K₅.trans k').mono (by simp)) ?_ ?_)
  · rw [hdst, hsrc, e8] at c'; rw [c', O₅.mem]
  · rw [hdst, e8, O₅.mem] at f'; exact f'

/-! ## The heights of a subtree -/

theorem div_add_dvd {a b c : Nat} (h : c ∣ a) : (a + b) / c = a / c + b / c := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · simp
  obtain ⟨d, rfl⟩ := h
  rw [Nat.mul_add_div hc, Nat.mul_div_cancel_left _ hc]

/-- A leaf, as the code computes it, is the specification's. -/
theorem leafv_node {pk a16 sk : List Byte} (h16 : a16.length = 16) {kp : Nat} (hkp : kp < 2 ^ 32) (x : Nat) :
    leafv p pk a16 sk kp x = node p sk pk a16 kp x 0 := by
  rw [node, forsNode_zero, X86_64.Fors.node_adrs h16, forsSkGen, X86_64.Fors.sk_adrs h16 kp hkp]
  rfl

theorem nodesAt_getD (m : Mem) (a : Addr) {c i : Nat} (hi : i < c) :
    (nodesAt p m a c).getD i [] = bytesAt m (a + BitVec.ofNat 64 (i * p.n)) p.n := by
  simp [nodesAt, List.getD_eq_getElem?_getD, hi]

theorem nodesAt_length (m : Mem) (a : Addr) (c : Nat) : (nodesAt p m a c).length = c := by
  simp [nodesAt]

section
variable {σ : State} {S SIG : Addr} {kp : Nat} {pkSeed a16 skSeed : List Byte}
  {hE : Entry p σ S SIG kp pkSeed a16 skSeed} {t₀ : State}

/-- What a subtree's heights leave, from the state `u` before them. -/
structure SubHP (hE : Entry p σ S SIG kp pkSeed a16 skSeed) (t₀ u : State) (V U idx d : Nat) (u' : State) : Prop where
  base : Base hE t₀ u'
  regs : ∀ r ∈ [Reg.s4, .s5, .s6, .s7, .s9], u'.gpr r = u.gpr r
  root : bytesAt u'.mem (at' S (Layout.oRoots + U / 2 ^ Fors.s p.a * p.n)) p.n =
    node p skSeed pkSeed a16 kp ((V + U) / 2 ^ Fors.s p.a) (Fors.s p.a)
  auth : ∀ r < Fors.s p.a, bytesAt u'.mem (SIG + BitVec.ofNat 64 (d + p.n + r * p.n)) p.n =
    xorB (bytesAt u.mem (SIG + BitVec.ofNat 64 (d + p.n + r * p.n)) p.n)
      (if U / 2 ^ r ≤ sib idx r ∧ sib idx r < U / 2 ^ r + 2 ^ (Fors.s p.a - r) then
        node p skSeed pkSeed a16 kp (V / 2 ^ r + sib idx r) r else toByte 0 p.n)
  frame : Frame (levelsChanges p S (at' S Layout.oN) (2 ^ Fors.s p.a) ++
    [⟨SIG + BitVec.ofNat 64 (d + p.n), Fors.s p.a * p.n⟩, ⟨at' S (Layout.oVar 3 0), 32⟩,
      ⟨at' S (Layout.oRoots + U / 2 ^ Fors.s p.a * p.n), p.n⟩, below σ.sp t4Stack]) u.mem u'.mem

theorem var3_allw (S SIG sp : Addr) : ∃ R ∈ allw p S SIG sp, Region.Sub ⟨at' S (Layout.oVar 3 0), 32⟩ R :=
  ⟨⟨at' S 384, 128⟩, by simp [allw], Offset.sub S (by rw [ovar3_eq]; omega_using []) (by rw [ovar3_eq]; omega_using [])⟩

/-- The state before `levels` in a subtree's heights, from `u`. -/
structure SHB (hE : Entry p σ S SIG kp pkSeed a16 skSeed) (t₀ u : State) (V U idx d : Nat) (v : State) : Prop where
  base : Base hE t₀ v
  keep : Keep [.t2, .t3, .t0, .a0, .a1, .a2, .a3, .a4, .a5] u v
  frame : Frame [⟨at' S (Layout.oVar 3 0), 32⟩] u.mem v.mem
  a0 : v.gpr .a0 = S
  a1 : v.gpr .a1 = at' S Layout.oN
  a2 : v.gpr .a2 = BitVec.ofNat 64 (2 ^ Fors.s p.a)
  a3 : v.gpr .a3 = BitVec.ofNat 64 0
  a4 : v.gpr .a4 = SIG + BitVec.ofNat 64 (d + p.n)
  a5 : v.gpr .a5 = BitVec.ofNat 64 idx
  v0 : (varAt v.mem S 3 0).toNat = U
  v1 : (varAt v.mem S 3 1).toNat = V + U
  v2 : (varAt v.mem S 3 2).toNat = FORS_TREE
  v3 : (varAt v.mem S 3 3).toNat = kp

/-- The first block of `subtreeHeights`: `levels`'s parameters and arguments. -/
theorem shb_ok {V U idx d : Nat} {u : State} (hb : Base hE t₀ u)
    (h4 : u.gpr .s4 = BitVec.ofNat 64 idx) (h6 : u.gpr .s6 = SIG + BitVec.ofNat 64 d)
    (h7 : u.gpr .s7 = BitVec.ofNat 64 U) (h9 : u.gpr .s9 = BitVec.ofNat 64 V) (hX : V + U + 2 ^ Fors.s p.a ≤ 2 ^ 32) :
    WP isa (.block (([.addi .t2 .s6 (⟨p.n, p.len⟩ : Layout).n, .add .t3 .s9 .s7] : List Instr) ++
      Tree.setParams (.reg .s7) (.reg .t3) (.imm 3) (.reg .s3) ++
      [Thash4.mov .a0 .s2] ++ lea .a1 .s2 Layout.oN ++ movV .a2 (2 ^ Fors.s p.a) ++
      ([.li .a3 0, Thash4.mov .a4 .t2, Thash4.mov .a5 .s4] : List Instr))) u (SHB hE t₀ u V U idx d) := by
  have hz := hE.hz
  have hn32 := hz.n32
  have hP := pow_s_le p.a
  have hkp := hE.kp32
  have hfit := hE.scr_fit
  have hp2 := Nat.two_pow_pos (Fors.s p.a)
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  refine wp_addi (imm := p.n) (by omega_using [hn32]) fun t₁ u₁ => wp_add fun t₂ u₂ => ?_
  have g2 : t₂.gpr .s2 = S := by rw [u₂.other _ (by decide), u₁.other _ (by decide), hb.s2]
  refine setParams_ok g2 hE.reg.scr_al hfit (by rw [u₂.wr, u₁.wr]; exact hE.scr_mem hb.wr)
    (by unfold SrcOk; decide) (by unfold SrcOk; decide) (by unfold SrcOk; decide)
    (by unfold SrcOk; decide) fun t₃ K₃ v₀ v₁ v₂ v₃ f₃ => ?_
  simp only [srcv] at v₀ v₁ v₂ v₃
  refine largs_ok (C := 2 ^ Fors.s p.a) (z := 0) (is := []) (by omega_using [hP]) (by decide)
    fun t₄ O₄ a₀ a₁ a₂ a₃ a₄ a₅ => WP.block_nil ?_
  -- the state before the call
  have K₄ : Keep [.t2, .t3, .t0, .a0, .a1, .a2, .a3, .a4, .a5] u t₄ :=
    ((((upd_only u₁).trans (upd_only u₂)).keep.trans K₃).trans O₄.keep).mono (by simp)
  have hm₄ : t₄.mem = t₃.mem := O₄.mem
  have f₄ : Frame [⟨at' S (Layout.oVar 3 0), 32⟩] u.mem t₄.mem := by
    rw [hm₄]; rw [u₂.mem, u₁.mem] at f₃; exact f₃
  have hb₄ : Base hE t₀ t₄ := hb.ofFrame K₄ (by decide) f₄
    (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact var3_allw S SIG σ.sp)
  have g₄ : ∀ r ∈ [Reg.s2, .s3, .s4, .s5, .s6, .s7, .s8, .s9], t₄.gpr r = u.gpr r := fun r hr =>
    K₄.get r (by revert hr; revert r; decide)
  have gt2 : t₃.gpr .t2 = SIG + BitVec.ofNat 64 (d + p.n) := by
    rw [K₃.get _ (by decide), u₂.other _ (by decide), u₁.gpr, h6, addr_add]
  have hV0 : (varAt t₄.mem S 3 0).toNat = U := by
    rw [hm₄, v₀, u₂.other _ (by decide), u₁.other _ (by decide), h7, BitVec.toNat_ofNat]; omega_using [hX]
  have hV1 : (varAt t₄.mem S 3 1).toNat = V + U := by
    rw [hm₄, v₁, u₂.gpr, u₁.other _ (by decide), u₁.other _ (by decide), h9, h7, BitVec.ofNat_add_ofNat,
      BitVec.toNat_ofNat]; omega_using [hX]
  have hV2 : (varAt t₄.mem S 3 2).toNat = FORS_TREE := by rw [hm₄, v₂]; rfl
  have hV3 : (varAt t₄.mem S 3 3).toNat = kp := by
    rw [hm₄, v₃, u₂.other _ (by decide), u₁.other _ (by decide), hb.s3, BitVec.toNat_ofNat]; omega_using [hkp]
  exact ⟨hb₄, K₄, f₄, by rw [a₀, K₃.get _ (by decide), g2], by rw [a₁, K₃.get _ (by decide), g2], a₂, a₃,
    by rw [a₄, gt2], by rw [a₅, K₃.get _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide), h4],
    hV0, hV1, hV2, hV3⟩

/-- `subtreeHeights`: `levels` over the subtree's `2^s` leaves, its root to the
subtree roots. -/
theorem subH_ok (hF : Front p σ S SIG kp t₀) {t4 : Prog isa}
    (hv : Verified RISCV64.target t4 (thash4Contract (famOf p) 4 p.n)) (hd : sdepth t4 ≤ t4Stack) (name ln : String)
    {V U idx d : Nat} {u : State} (hb : Base hE t₀ u)
    (h4 : u.gpr .s4 = BitVec.ofNat 64 idx) (h6 : u.gpr .s6 = SIG + BitVec.ofNat 64 d)
    (h7 : u.gpr .s7 = BitVec.ofNat 64 U) (h9 : u.gpr .s9 = BitVec.ofNat 64 V)
    (hidx : idx < 2 ^ 32) (hX : V + U + 2 ^ Fors.s p.a ≤ 2 ^ 32) (hdl : d + (p.a + 1) * p.n ≤ p.forsSigLen)
    (hdvV : 2 ^ Fors.s p.a ∣ V) (hdvU : 2 ^ Fors.s p.a ∣ U) (hR : U / 2 ^ Fors.s p.a < 32)
    (hN : ∀ i < 2 ^ Fors.s p.a, bytesAt u.mem (at' S (Layout.oN + i * p.n)) p.n =
      leafv p pkSeed a16 skSeed kp (V + U + i)) :
    WP isa (Fors.subtreeHeights ⟨p.n, p.len⟩ p.a name ln t4) u (SubHP hE t₀ u V U idx d) := by
  have hz := hE.hz
  have hn32 := hz.n32
  have hn16 := hz.n16
  obtain ⟨ha6, ha14, -, -, -, -⟩ := hE.as.facts
  have hs9 := s_le9 p.a
  have hsa := s_le p.a
  have hs6 := s_ge ha6
  have hP := pow_s_le p.a
  have hkp := hE.kp32
  have hfit := hE.scr_fit
  have h16 : a16.length = 16 := env_a16 (hb.env hF)
  have hsn : Fors.s p.a * p.n ≤ p.a * p.n := Nat.mul_le_mul_right _ hsa
  have han : (p.a + 1) * p.n = p.a * p.n + p.n := Nat.succ_mul _ _
  have hp2 := Nat.two_pow_pos (Fors.s p.a)
  unfold Fors.subtreeHeights
  refine WP.seq (WP.mono (shb_ok hb h4 h6 h7 h9 hX) fun t₄ H => ?_)
  have hb₄ := H.base
  have f₄ := H.frame
  have hV0 := H.v0
  have hV1 := H.v1
  have hV2 := H.v2
  have hV3 := H.v3
  have g₄ : ∀ r ∈ [Reg.s2, .s3, .s4, .s5, .s6, .s7, .s8, .s9], t₄.gpr r = u.gpr r := fun r hr =>
    H.keep.get r (by revert hr; revert r; decide)
  refine WP.seq (lcall_ok hF hv hd name ln hb₄ (h := Fors.s p.a) (z₀ := 0) (idx := idx) (dA := d + p.n)
    H.a0 H.a1 H.a2 H.a3 H.a4 H.a5
    (by omega_using [hs6]) hs9 (by omega_using [hs9]) hidx (by omega_using [hdl, han, hsn])
    (fun i hi => by
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega_using [hi]) with rfl | rfl | rfl | rfl
      · rw [hV0]; omega_using [hX, hp2]
      · rw [hV1]; omega_using [hX, hp2]
      · rw [hV2]; decide
      · rw [hV3]; exact hkp)
    fun s' hb' hpres root₂ auth₂ fr₂ => ?_)
  simp only [hV0, hV1, hV2, hV3] at root₂ auth₂
  -- the leaves `levels` started from
  have hL0 : ∀ j < 2 ^ Fors.s p.a, (nodesAt p t₄.mem (at' S Layout.oN) (2 ^ Fors.s p.a)).getD j [] =
      node p skSeed pkSeed a16 kp ((V + U) / 2 ^ 0 + j) 0 := fun j hj => by
    have hjn : j * p.n + p.n ≤ 512 * 32 := by
      have := Nat.mul_le_mul (show j + 1 ≤ 512 by omega_using [hj, hP]) hn32
      rw [Nat.add_mul, Nat.one_mul] at this; omega_using [this]
    rw [nodesAt_getD _ _ hj, at_add, bytesAt_frame f₄ (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact disj_scr S (.inr (by rw [ovar3_eq, oN_eq]; omega_using [])) (by rw [oN_eq]; omega_using [hjn])
          (by rw [ovar3_eq]; omega_using [])) (by omega_using [hn32]),
      hN j hj, leafv_node h16 hkp, Nat.pow_zero, Nat.div_one, Nat.add_assoc]
  have hup := up_node p skSeed pkSeed a16 kp (L := nodesAt p t₄.mem (at' S Layout.oN) (2 ^ Fors.s p.a))
    (nodesAt_length _ _ _) (by rw [Nat.zero_add]; exact Nat.dvd_add hdvV hdvU) hL0
  have hU32 : U < 2 ^ 32 := by have := Nat.two_pow_pos (Fors.s p.a); omega_using [hX, this]
  refine rc_ok hz hb'.s2 (by rw [hpres _ (by decide), g₄ _ (by decide), h7]) hU32 hR
    (hE.scr_mem hb'.wr) hE.reg.scr_al hfit fun w kw cw fw => ?_
  have hRn : U / 2 ^ Fors.s p.a * p.n + p.n ≤ 1024 := by
    have := Nat.mul_le_mul (show U / 2 ^ Fors.s p.a + 1 ≤ 32 by omega_using [hR]) hn32
    rw [Nat.add_mul, Nat.one_mul] at this; omega_using [this]
  have hslot : ∀ {o l : Nat}, o + l ≤ p.forsSigLen →
      ∀ r ∈ [(⟨at' S (Layout.oRoots + U / 2 ^ Fors.s p.a * p.n), p.n⟩ : Region)],
        Region.Disjoint ⟨SIG + BitVec.ofNat 64 o, l⟩ r := fun h r hr => by
    simp only [List.mem_singleton] at hr; subst hr
    exact hE.dSig h (by rw [oRoots_eq, oSigTmp_eq]; omega_using [hRn])
  refine ⟨hb'.ofFrame kw (by decide) fw (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact ⟨⟨at' S Layout.oRoots, 1024⟩, by simp [allw], Offset.sub S (by omega_using []) (by omega_using [hRn])⟩),
    fun r hr => by
      rw [kw.get r (by revert hr; revert r; decide), hpres r (by revert hr; revert r; decide),
        g₄ r (by revert hr; revert r; decide)], ?_, fun r hr => ?_, ?_⟩
  · rw [cw, root₂]
    have e := (hup (Fors.s p.a) (Nat.le_refl _)).2 0 (by simp)
    rw [Nat.zero_add, Nat.add_zero] at e
    exact e
  · have hrn : d + p.n + r * p.n + p.n ≤ p.forsSigLen := by
      have := Nat.mul_le_mul_right p.n (show r + 1 ≤ p.a by omega_using [hr, hsa])
      rw [Nat.add_mul, Nat.one_mul] at this; omega_using [this, hdl, han]
    rw [bytesAt_frame fw (hslot hrn) (by omega_using [hn32]), auth₂ r hr, Nat.zero_add,
      bytesAt_frame f₄ (fun x hx => by
        simp only [List.mem_singleton] at hx; subst hx
        exact hE.dSig hrn (by rw [ovar3_eq, oSigTmp_eq]; omega_using [])) (by omega_using [hn32])]
    congr 1
    obtain ⟨hlen, hget⟩ := hup r (by omega_using [hr])
    have hdr : 2 ^ r ∣ V := Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega_using [hr])) hdvV
    exact pick_eq hlen (fun x => node p skSeed pkSeed a16 kp (V / 2 ^ r + x) r) fun j hj => by
      rw [Nat.zero_add] at hget
      rw [hget j hj, div_add_dvd hdr, Nat.add_assoc]
  · refine (f₄.mono fun x hx => ?_).trans ((fr₂.mono fun x hx => ?_).trans (fw.mono fun x hx => ?_))
    · simp only [List.mem_singleton] at hx; subst hx; simp
    · rcases List.mem_append.mp hx with hx | hx
      · exact List.mem_append_left _ hx
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> simp
    · simp only [List.mem_singleton] at hx; subst hx; simp

end

/-! ## The subtrees of a tree -/

theorem mul_pow_div (u : Nat) {s r : Nat} (h : r ≤ s) : u * 2 ^ s / 2 ^ r = u * 2 ^ (s - r) := by
  rw [show 2 ^ s = 2 ^ (s - r) * 2 ^ r by rw [← Nat.pow_add, Nat.sub_add_cancel h], ← Nat.mul_assoc,
    Nat.mul_div_cancel _ (Nat.two_pow_pos r)]

theorem pow_int (n : Nat) : (2 : Int) ^ n = ((2 ^ n : Nat) : Int) := (Int.natCast_pow 2 n).symm

theorem xor_zero8 (x : Byte) : x ^^^ (0 : Byte) = x := BitVec.xor_zero

/-- What the loops of tree `tt` need: its index `idx`, its signature `d`
bytes into `forsSign`'s. -/
structure TC (p : Params) (tt idx d : Nat) : Prop where
  tt : (tt + 1) * 2 ^ p.a ≤ 2 ^ 32
  idx : idx < 2 ^ p.a
  d : d + (p.a + 1) * p.n ≤ p.forsSigLen

/-- What the subtrees of a tree change, its signature at `SIG + d`. -/
abbrev subW (p : Params) (S SIG : Addr) (d : Nat) (sp : Addr) : List Region :=
  [⟨at' S Layout.oW, workUsed⟩, ⟨at' S 384, 128⟩, ⟨at' S Layout.oN, 32 * Layout.nodeSlots⟩,
    ⟨at' S Layout.oRoots, 1024⟩, ⟨SIG + BitVec.ofNat 64 d, (p.a + 1) * p.n⟩] ++
  (List.range 4).map (Levels.lR p S) ++ [below sp t4Stack]

section
variable {σ : State} {S SIG : Addr} {kp : Nat} {pkSeed a16 skSeed : List Byte}
  {hE : Entry p σ S SIG kp pkSeed a16 skSeed} {t₀ : State}

/-- Before subtree `u` of tree `tt`, from the state `v₀` before the first. -/
structure ST (hE : Entry p σ S SIG kp pkSeed a16 skSeed) (t₀ v₀ : State) (tt idx d u : Nat) (w : State) :
    Prop where
  base : Base hE t₀ w
  s4 : w.gpr .s4 = BitVec.ofNat 64 idx
  s5 : w.gpr .s5 = BitVec.ofNat 64 tt
  s6 : w.gpr .s6 = SIG + BitVec.ofNat 64 d
  s7 : w.gpr .s7 = BitVec.ofNat 64 (u * 2 ^ Fors.s p.a)
  s9 : w.gpr .s9 = BitVec.ofNat 64 (tt * 2 ^ p.a)
  skp : ∀ q < p.n, w.mem (SIG + BitVec.ofNat 64 (d + q)) =
    if idx < u * 2 ^ Fors.s p.a then skv p pkSeed a16 skSeed kp (tt * 2 ^ p.a + idx) q else 0
  auth : ∀ r < Fors.s p.a, bytesAt w.mem (SIG + BitVec.ofNat 64 (d + p.n + r * p.n)) p.n =
    X86_64.Fors.acc p skSeed pkSeed a16 kp tt idx (Fors.s p.a) p.a r u
  high : ∀ r, Fors.s p.a ≤ r → r < p.a → bytesAt w.mem (SIG + BitVec.ofNat 64 (d + p.n + r * p.n)) p.n =
    toByte 0 p.n
  roots : ∀ u' < u, bytesAt w.mem (at' S (Layout.oRoots + u' * p.n)) p.n =
    node p skSeed pkSeed a16 kp (tt * 2 ^ (p.a - Fors.s p.a) + u') (Fors.s p.a)
  frame : Frame (subW p S SIG d σ.sp) v₀.mem w.mem

/-- A range of the signature against the regions of the loop of leaves. -/
theorem sig_lw (hE : Entry p σ S SIG kp pkSeed a16 skSeed) {d x l : Nat} (hl : x + l ≤ p.forsSigLen)
    (h : x + l ≤ d ∨ d + p.n ≤ x) (hd : d + p.n ≤ p.forsSigLen) :
    ∀ r ∈ loopW p S SIG d σ.sp, Region.Disjoint ⟨SIG + BitVec.ofNat 64 x, l⟩ r := by
  have hn := hE.hz.n32
  have hf := hE.sig_fit
  intro r hr
  simp only [loopW, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil,
    or_false] at hr
  rcases hr with ((rfl | rfl | rfl) | ⟨k, hk, rfl⟩) | rfl
  · exact hE.dSig hl (by rw [oW_eq, workUsed_eq, oSigTmp_eq]; decide)
  · exact hE.dSig hl (by rw [oN_eq, show Layout.nodeSlots = 520 from rfl, oSigTmp_eq]; decide)
  · exact Offset.disjoint SIG h (by omega_using [hl, hf]) (by omega_using [hd, hf])
  · exact hE.dSig hl (by rw [laneA_eq, oSigTmp_eq]; omega_using [hk, hn])
  · exact (hE.reg.stk_out.sub_right (Offset.sub_base SIG hl)).symm

/-- A range of the signature against what a subtree's heights change. -/
theorem sig_hp (hE : Entry p σ S SIG kp pkSeed a16 skSeed) {d x l U : Nat} (hl : x + l ≤ p.forsSigLen)
    (h : x + l ≤ d + p.n ∨ d + p.n + Fors.s p.a * p.n ≤ x) (hd : d + p.n + Fors.s p.a * p.n ≤ p.forsSigLen)
    (hU : U / 2 ^ Fors.s p.a * p.n + p.n ≤ 1024) :
    ∀ r ∈ levelsChanges p S (at' S Layout.oN) (2 ^ Fors.s p.a) ++
      [⟨SIG + BitVec.ofNat 64 (d + p.n), Fors.s p.a * p.n⟩, ⟨at' S (Layout.oVar 3 0), 32⟩,
        ⟨at' S (Layout.oRoots + U / 2 ^ Fors.s p.a * p.n), p.n⟩, below σ.sp t4Stack],
      Region.Disjoint ⟨SIG + BitVec.ofNat 64 x, l⟩ r := by
  have hn := hE.hz.n32
  have hf := hE.sig_fit
  have hP := pow_s_le p.a
  intro r hr
  simp only [levelsChanges, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil,
    or_false] at hr
  rcases hr with (⟨k, hk, rfl⟩ | (rfl | rfl | rfl)) | (rfl | rfl | rfl | rfl)
  · exact hE.dSig hl (by rw [laneA_eq, oSigTmp_eq]; omega_using [hk, hn])
  · exact hE.dSig hl (by rw [oW_eq, workUsed_eq, oSigTmp_eq]; decide)
  · exact hE.dSig hl (by simp only [Layout.oFrame, Layout.oVars, Layout.frameLen]; rw [oSigTmp_eq]; decide)
  · exact hE.dSig hl (by
      rw [oN_eq, oSigTmp_eq]; have := Nat.mul_le_mul (show 2 ^ Fors.s p.a + 8 ≤ 520 by omega_using [hP]) hn
      omega_using [this])
  · exact Offset.disjoint SIG h (by omega_using [hl, hf]) (by omega_using [hd, hf])
  · exact hE.dSig hl (by rw [ovar3_eq, oSigTmp_eq]; decide)
  · exact hE.dSig hl (by rw [oRoots_eq, oSigTmp_eq]; omega_using [hU])
  · exact (hE.reg.stk_out.sub_right (Offset.sub_base SIG hl)).symm

/-- A subtree root against the regions of the loop of leaves. -/
theorem root_lw (hE : Entry p σ S SIG kp pkSeed a16 skSeed) {d u' : Nat} (hu : u' * p.n + p.n ≤ 1024)
    (hd : d + p.n ≤ p.forsSigLen) :
    ∀ r ∈ loopW p S SIG d σ.sp, Region.Disjoint ⟨at' S (Layout.oRoots + u' * p.n), p.n⟩ r := by
  have hn := hE.hz.n32
  intro r hr
  simp only [loopW, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil,
    or_false] at hr
  rcases hr with ((rfl | rfl | rfl) | ⟨k, hk, rfl⟩) | rfl
  · exact disj_scr S (.inr (by rw [oW_eq, workUsed_eq, oRoots_eq]; omega_using []))
      (by rw [oRoots_eq]; omega_using [hu]) (by rw [oW_eq, workUsed_eq]; decide)
  · exact disj_scr S (.inr (by rw [oN_eq, oRoots_eq, show Layout.nodeSlots = 520 from rfl]; omega_using []))
      (by rw [oRoots_eq]; omega_using [hu]) (by rw [oN_eq, show Layout.nodeSlots = 520 from rfl]; decide)
  · exact (hE.dSig hd (by rw [oRoots_eq, oSigTmp_eq]; omega_using [hu])).symm
  · exact disj_scr S (.inr (by rw [laneA_eq, oRoots_eq]; omega_using [hk, hn]))
      (by rw [oRoots_eq]; omega_using [hu]) (by rw [laneA_eq]; omega_using [hk, hn])
  · exact (hE.stk.sub_right (Offset.sub_base S (by rw [oRoots_eq]; omega_using [hu]))).symm

/-- A subtree root against what another subtree's heights change. -/
theorem root_hp (hE : Entry p σ S SIG kp pkSeed a16 skSeed) {d u' U : Nat} (hu : u' * p.n + p.n ≤ 1024)
    (hd : d + p.n + Fors.s p.a * p.n ≤ p.forsSigLen)
    (hU : U / 2 ^ Fors.s p.a * p.n + p.n ≤ u' * p.n ∨ u' * p.n + p.n ≤ U / 2 ^ Fors.s p.a * p.n)
    (hUb : U / 2 ^ Fors.s p.a * p.n + p.n ≤ 1024) :
    ∀ r ∈ levelsChanges p S (at' S Layout.oN) (2 ^ Fors.s p.a) ++
      [⟨SIG + BitVec.ofNat 64 (d + p.n), Fors.s p.a * p.n⟩, ⟨at' S (Layout.oVar 3 0), 32⟩,
        ⟨at' S (Layout.oRoots + U / 2 ^ Fors.s p.a * p.n), p.n⟩, below σ.sp t4Stack],
      Region.Disjoint ⟨at' S (Layout.oRoots + u' * p.n), p.n⟩ r := by
  have hn := hE.hz.n32
  have hP := pow_s_le p.a
  intro r hr
  simp only [levelsChanges, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil,
    or_false] at hr
  rcases hr with (⟨k, hk, rfl⟩ | (rfl | rfl | rfl)) | (rfl | rfl | rfl | rfl)
  · exact disj_scr S (.inr (by rw [laneA_eq, oRoots_eq]; omega_using [hk, hn]))
      (by rw [oRoots_eq]; omega_using [hu]) (by rw [laneA_eq]; omega_using [hk, hn])
  · exact disj_scr S (.inr (by rw [oW_eq, workUsed_eq, oRoots_eq]; omega_using []))
      (by rw [oRoots_eq]; omega_using [hu]) (by rw [oW_eq, workUsed_eq]; decide)
  · exact disj_scr S (.inr (by simp only [Layout.oFrame, Layout.oVars, Layout.frameLen]; rw [oRoots_eq]; omega_using []))
      (by rw [oRoots_eq]; omega_using [hu]) (by simp only [Layout.oFrame, Layout.oVars, Layout.frameLen]; decide)
  · have := Nat.mul_le_mul (show 2 ^ Fors.s p.a + 8 ≤ 520 by omega_using [hP]) hn
    exact disj_scr S (.inr (by rw [oN_eq, oRoots_eq]; omega_using [this]))
      (by rw [oRoots_eq]; omega_using [hu]) (by rw [oN_eq]; omega_using [this])
  · exact (hE.dSig hd (by rw [oRoots_eq, oSigTmp_eq]; omega_using [hu])).symm
  · exact disj_scr S (.inr (by rw [ovar3_eq, oRoots_eq]; omega_using []))
      (by rw [oRoots_eq]; omega_using [hu]) (by rw [ovar3_eq]; decide)
  · rcases hU with h | h
    · exact disj_scr S (.inr (by omega_using [h])) (by rw [oRoots_eq]; omega_using [hu])
        (by rw [oRoots_eq]; omega_using [h, hu])
    · exact disj_scr S (.inl (by omega_using [h])) (by rw [oRoots_eq]; omega_using [hu])
        (by rw [oRoots_eq]; omega_using [hUb])
  · exact (hE.stk.sub_right (Offset.sub_base S (by rw [oRoots_eq]; omega_using [hu]))).symm

/-- A subtree of tree `tt`: its leaves, its heights, the next. -/
theorem sub_ok (hF : Front p σ S SIG kp t₀) {t4 : Prog isa}
    (hv : Verified RISCV64.target t4 (thash4Contract (famOf p) 4 p.n)) (hd : sdepth t4 ≤ t4Stack) (name ln : String)
    {tt idx d : Nat} (C : TC p tt idx d) {v₀ : State} {u : Nat} {w : State} (hu : u < 2 ^ (p.a - Fors.s p.a))
    (hI : ST hE t₀ v₀ tt idx d u w) :
    WP isa (Fors.subtreeBody ⟨p.n, p.len⟩ p.a name ln t4) w fun w' =>
      w'.gpr .t0 = BitVec.ofNat 64 ((u + 1) * 2 ^ Fors.s p.a) - BitVec.ofNat 64 (2 ^ p.a) ∧
      ST hE t₀ v₀ tt idx d (u + 1) w' := by
  have hz := hE.hz
  have hn32 := hz.n32
  have hn16 := hz.n16
  obtain ⟨ha6, ha14, -, -, -, -⟩ := hE.as.facts
  have hs9 := s_le9 p.a
  have hsa := s_le p.a
  have hs6 := s_ge ha6
  have hP := pow_s_le p.a
  have hp2 := Nat.two_pow_pos (Fors.s p.a)
  have h2a : 2 ^ p.a ≤ 2 ^ 14 := Nat.pow_le_pow_right (by decide) ha14
  have h14 : (2 : Nat) ^ 14 = 16384 := rfl
  have hUs : 2 ^ (p.a - Fors.s p.a) * 2 ^ Fors.s p.a = 2 ^ p.a := by rw [← Nat.pow_add, Nat.sub_add_cancel hsa]
  have hu1 : u * 2 ^ Fors.s p.a + 2 ^ Fors.s p.a ≤ 2 ^ p.a := by
    rw [← Nat.succ_mul, ← hUs]; exact Nat.mul_le_mul_right _ hu
  have has : p.a - Fors.s p.a ≤ 5 := by unfold Fors.s; omega_using [ha14]
  have hU32 : 2 ^ (p.a - Fors.s p.a) ≤ 32 :=
    calc 2 ^ (p.a - Fors.s p.a) ≤ 2 ^ 5 := Nat.pow_le_pow_right (by decide) has
      _ = 32 := rfl
  have htt := C.tt
  rw [Nat.succ_mul] at htt
  have hX : tt * 2 ^ p.a + u * 2 ^ Fors.s p.a + 2 ^ Fors.s p.a ≤ 2 ^ 32 := by omega_using [htt, hu1]
  have hidx32 : idx < 2 ^ 32 := by have := C.idx; omega_using [this, h2a, h14]
  have han : (p.a + 1) * p.n = p.a * p.n + p.n := Nat.succ_mul _ _
  have hsn : Fors.s p.a * p.n ≤ p.a * p.n := Nat.mul_le_mul_right _ hsa
  have hdl := C.d
  have hdvV : 2 ^ Fors.s p.a ∣ tt * 2 ^ p.a := Nat.dvd_mul_left_of_dvd (Nat.pow_dvd_pow 2 hsa) _
  have hdvU : 2 ^ Fors.s p.a ∣ u * 2 ^ Fors.s p.a := Nat.dvd_mul_left _ _
  have hR : u * 2 ^ Fors.s p.a / 2 ^ Fors.s p.a = u := Nat.mul_div_cancel _ hp2
  have hu32 : u < 32 := by omega_using [hu, hU32]
  have hRn : ∀ u' < 32, u' * p.n + p.n ≤ 1024 := fun u' hu' => by
    have := Nat.mul_le_mul (show u' + 1 ≤ 32 by omega_using [hu']) hn32
    rw [Nat.add_mul, Nat.one_mul] at this; omega_using [this]
  unfold Fors.subtreeBody
  refine WP.seq (wp_li (imm := 0) (by decide) fun w₁ u₁ => WP.block_nil ?_)
  have hb₁ : Base hE t₀ w₁ := hI.base.only (upd_only u₁) (by decide)
  refine WP.seq (WP.mono (leaves_ok hF hv hd name (V := tt * 2 ^ p.a) (U := u * 2 ^ Fors.s p.a) (idx := idx)
    (d := d) hb₁ (by rw [u₁.other _ (by decide), hI.s4]) (by rw [u₁.other _ (by decide), hI.s6])
    (by rw [u₁.other _ (by decide), hI.s7]) (by rw [u₁.gpr]; rfl) (by rw [u₁.other _ (by decide), hI.s9])
    hidx32 hX (by omega_using [hdl, han])) fun w₂ L => ?_)
  have g₂ : ∀ r ∈ [Reg.s4, .s5, .s6, .s7, .s9], w₂.gpr r = w.gpr r := fun r hr => by
    rw [L.regs r hr, u₁.other r (by revert hr; revert r; decide)]
  refine WP.seq (WP.mono (subH_ok hF hv hd name ln (V := tt * 2 ^ p.a) (U := u * 2 ^ Fors.s p.a) (idx := idx)
    (d := d) L.base (by rw [g₂ _ (by simp), hI.s4]) (by rw [g₂ _ (by simp), hI.s6])
    (by rw [g₂ _ (by simp), hI.s7]) (by rw [g₂ _ (by simp), hI.s9]) hidx32 (by omega_using [hX]) hdl hdvV hdvU
    (by rw [hR]; exact hu32) (fun i hi => L.nodes i hi)) fun w₃ H => ?_)
  have g₃ : ∀ r ∈ [Reg.s4, .s5, .s6, .s7, .s9], w₃.gpr r = w.gpr r := fun r hr => by rw [H.regs r hr, g₂ r hr]
  simp only [List.cons_append, List.nil_append]
  rw [pow_int]
  refine wp_addi (imm := 2 ^ Fors.s p.a) (by omega_using [hP]) fun w₄ u₄ =>
    movV_ok (by omega_using [h2a, h14]) fun w₅ o₅ e₅ => wp_sub fun w₆ u₆ => WP.block_nil ?_
  have O : Only [.s7, .t2, .t0] w₃ w₆ := (((upd_only u₄).trans o₅).trans (upd_only u₆)).mono (by simp)
  have hm : w₆.mem = w₃.mem := O.mem
  have h7₄ : w₄.gpr .s7 = BitVec.ofNat 64 ((u + 1) * 2 ^ Fors.s p.a) := by
    rw [u₄.gpr, g₃ _ (by simp), hI.s7, BitVec.ofNat_add_ofNat, Nat.succ_mul]
  have g₆ : ∀ r ∈ [Reg.s4, .s5, .s6, .s9], w₆.gpr r = w.gpr r := fun r hr => by
    rw [O.get r (by revert hr; revert r; decide), g₃ r (by revert hr; revert r; decide)]
  have hdn : d + p.n + Fors.s p.a * p.n ≤ p.forsSigLen := by omega_using [hdl, han, hsn]
  have hRu : u * 2 ^ Fors.s p.a / 2 ^ Fors.s p.a * p.n + p.n ≤ 1024 := by rw [hR]; exact hRn u hu32
  refine ⟨by rw [u₆.gpr, o₅.get _ (by decide), h7₄, e₅], ⟨H.base.only O (by decide), by rw [g₆ _ (by simp), hI.s4],
    by rw [g₆ _ (by simp), hI.s5], by rw [g₆ _ (by simp), hI.s6], by rw [u₆.other _ (by decide), o₅.get _ (by decide), h7₄],
    by rw [g₆ _ (by simp), hI.s9], fun q hq => ?_, fun r hr => ?_, fun r h₁ h₂ => ?_, fun u' hu' => ?_, ?_⟩⟩
  · -- the private key value
    have hq' : d + q + 1 ≤ p.forsSigLen := by omega_using [hq, hdl, han]
    rw [hm, byte_frame H.frame (sig_hp hE (x := d + q) (l := 1) hq' (.inl (by omega_using [hq])) hdn hRu),
      ← addr_add, L.sk q hq, u₁.mem, addr_add, hI.skp q hq, Nat.succ_mul]
    by_cases e₁ : u * 2 ^ Fors.s p.a ≤ idx ∧ idx < u * 2 ^ Fors.s p.a + 2 ^ Fors.s p.a
    · rw [ite_eq_left e₁, ite_eq_right (by omega_using [e₁]), ite_eq_left (by omega_using [e₁]), xor_zero8]
    · rw [ite_eq_right e₁, zero_xor8]
      by_cases e₂ : idx < u * 2 ^ Fors.s p.a
      · rw [ite_eq_left e₂, ite_eq_left (by omega_using [e₂])]
      · rw [ite_eq_right e₂, ite_eq_right (by omega_using [e₁, e₂])]
  · -- the path below height `s`
    have hrn : d + p.n + r * p.n + p.n ≤ p.forsSigLen := by
      have := Nat.mul_le_mul_right p.n (show r + 1 ≤ p.a by omega_using [hr, hsa])
      rw [Nat.add_mul, Nat.one_mul] at this; omega_using [this, hdl, han]
    rw [hm, H.auth r hr, bytesAt_frame L.frame (sig_lw hE hrn (.inr (by omega_using [])) (by omega_using [hdl, han]))
      (by omega_using [hn32]), u₁.mem, hI.auth r hr, mul_pow_div u (Nat.le_of_lt hr),
      mul_pow_div tt (show r ≤ p.a by omega_using [hr, hsa])]
    exact X86_64.Fors.acc_succ p skSeed pkSeed a16 kp hn32 tt idx (Fors.s p.a) p.a r u
  · -- the path above it, still zero
    have hrn : d + p.n + r * p.n + p.n ≤ p.forsSigLen := by
      have := Nat.mul_le_mul_right p.n (show r + 1 ≤ p.a by omega_using [h₂])
      rw [Nat.add_mul, Nat.one_mul] at this; omega_using [this, hdl, han]
    have hsr : Fors.s p.a * p.n ≤ r * p.n := Nat.mul_le_mul_right _ h₁
    rw [hm, bytesAt_frame H.frame (sig_hp hE hrn (.inr (by omega_using [hsr])) hdn hRu) (by omega_using [hn32]),
      bytesAt_frame L.frame (sig_lw hE hrn (.inr (by omega_using [])) (by omega_using [hdl, han]))
      (by omega_using [hn32]), u₁.mem]
    exact hI.high r h₁ h₂
  · -- the subtree roots
    rw [hm]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hu' with hlt | rfl
    · have hul : u' * p.n + p.n ≤ u * p.n := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hlt
      rw [bytesAt_frame H.frame (root_hp hE (hRn u' (by omega_using [hlt, hu32])) hdn (.inr (by rw [hR]; exact hul)) hRu)
          (by omega_using [hn32]),
        bytesAt_frame L.frame (root_lw hE (hRn u' (by omega_using [hlt, hu32])) (by omega_using [hdl, han]))
          (by omega_using [hn32]), u₁.mem]
      exact hI.roots u' hlt
    · have hroot := H.root
      rw [hR, div_add_dvd hdvV, hR, mul_pow_div tt hsa] at hroot
      exact hroot
  · -- the frame
    have F₂ : Frame (subW p S SIG d σ.sp) w.mem w₂.mem := by
      rw [← u₁.mem]
      exact L.frame.sub fun x hx => by
        simp only [loopW, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil,
          or_false] at hx
        rcases hx with ((rfl | rfl | rfl) | ⟨k, hk, rfl⟩) | rfl
        · exact ⟨_, by simp [subW], fun _ h => h⟩
        · exact ⟨_, by simp [subW], fun _ h => h⟩
        · exact ⟨⟨SIG + BitVec.ofNat 64 d, (p.a + 1) * p.n⟩, by simp [subW], Region.sub_prefix (by omega_using [han])⟩
        · exact ⟨_, List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩)),
            fun _ h => h⟩
        · exact ⟨_, by simp [subW], fun _ h => h⟩
    have F₃ : Frame (subW p S SIG d σ.sp) w₂.mem w₃.mem := H.frame.sub fun x hx => by
      simp only [levelsChanges, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil,
        or_false] at hx
      rcases hx with (⟨k, hk, rfl⟩ | (rfl | rfl | rfl)) | (rfl | rfl | rfl | rfl)
      · exact ⟨_, List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩)),
          fun _ h => h⟩
      · exact ⟨_, by simp [subW], fun _ h => h⟩
      · exact ⟨⟨at' S 384, 128⟩, by simp [subW], by
          rw [show Layout.oFrame 3 = 384 from rfl, show Layout.frameLen = 128 from rfl]; exact fun _ h => h⟩
      · exact ⟨⟨at' S Layout.oN, 32 * Layout.nodeSlots⟩, by simp [subW], Region.sub_prefix (by
          rw [show Layout.nodeSlots = 520 from rfl]
          have := Nat.mul_le_mul (show 2 ^ Fors.s p.a + 8 ≤ 520 by omega_using [hP]) hn32; omega_using [this])⟩
      · exact ⟨⟨SIG + BitVec.ofNat 64 d, (p.a + 1) * p.n⟩, by simp [subW],
          Offset.sub SIG (by omega_using []) (by omega_using [han, hsn])⟩
      · exact ⟨⟨at' S 384, 128⟩, by simp [subW], Offset.sub S (by rw [ovar3_eq]; omega_using [])
          (by rw [ovar3_eq]; omega_using [])⟩
      · exact ⟨⟨at' S Layout.oRoots, 1024⟩, by simp [subW], Offset.sub S (by omega_using []) (by omega_using [hRu])⟩
      · exact ⟨_, by simp [subW], fun _ h => h⟩
    rw [hm]
    exact hI.frame.trans (F₂.trans F₃)

/-- The loop of subtrees' invariant at the measure `m` (the passes left). -/
abbrev SI (hE : Entry p σ S SIG kp pkSeed a16 skSeed) (t₀ v₀ : State) (tt idx d m : Nat) (w : State) : Prop :=
  ∃ u, u + m = 2 ^ (p.a - Fors.s p.a) ∧ 0 < m ∧ ST hE t₀ v₀ tt idx d u w

/-- A pass of the loop of the subtrees of a tree. -/
theorem subs_step (hF : Front p σ S SIG kp t₀) {t4 : Prog isa}
    (hv : Verified RISCV64.target t4 (thash4Contract (famOf p) 4 p.n)) (hd : sdepth t4 ≤ t4Stack) (name ln : String)
    {tt idx d : Nat} (C : TC p tt idx d) {v₀ : State} :
    ∀ m w, SI hE t₀ v₀ tt idx d m w → WP isa (Fors.subtreeBody ⟨p.n, p.len⟩ p.a name ln t4) w fun w' =>
      isa.eval (.nonzero .t0) w' = some (!decide (m = 1)) ∧
      ((!decide (m = 1)) = false → ST hE t₀ v₀ tt idx d (2 ^ (p.a - Fors.s p.a)) w') ∧
      ((!decide (m = 1)) = true → m - 1 < m ∧ SI hE t₀ v₀ tt idx d (m - 1) w') := by
  obtain ⟨-, ha14, -, -, -, -⟩ := hE.as.facts
  have hsa := s_le p.a
  have hUs : 2 ^ (p.a - Fors.s p.a) * 2 ^ Fors.s p.a = 2 ^ p.a := by rw [← Nat.pow_add, Nat.sub_add_cancel hsa]
  have h2a : 2 ^ p.a ≤ 2 ^ 14 := Nat.pow_le_pow_right (by decide) ha14
  have h14 : (2 : Nat) ^ 14 = 16384 := rfl
  intro m w ⟨u, hu, hm, hI⟩
  refine WP.mono (sub_ok hF hv hd name ln C (by omega_using [hu, hm]) hI) fun w' ⟨h0, hI'⟩ => ?_
  have hle : (u + 1) * 2 ^ Fors.s p.a ≤ 2 ^ p.a := by rw [← hUs]; exact Nat.mul_le_mul_right _ (by omega_using [hu, hm])
  have hiff : (u + 1) * 2 ^ Fors.s p.a = 2 ^ p.a ↔ m = 1 := by
    rw [← hUs]
    constructor
    · intro e; have := Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos _) e; omega_using [this, hu]
    · intro e; rw [show u + 1 = 2 ^ (p.a - Fors.s p.a) by omega_using [e, hu]]
  have ev := Levels.eval_nz h0 (by omega_using [hle, h2a, h14]) (by omega_using [h2a, h14])
  rw [show decide ((u + 1) * 2 ^ Fors.s p.a = 2 ^ p.a) = decide (m = 1) from decide_eq_decide.mpr hiff] at ev
  refine ⟨ev, fun hc => ?_, fun hc => ?_⟩
  · have : m = 1 := by simpa using hc
    rwa [show 2 ^ (p.a - Fors.s p.a) = u + 1 by omega_using [this, hu]]
  · have : m ≠ 1 := by simpa using hc
    exact ⟨by omega_using [hm], u + 1, by omega_using [hu, hm, this], by omega_using [hm, this], hI'⟩

/-- The loop of the `2^(a-s)` subtrees of a tree. -/
theorem subs_ok (hF : Front p σ S SIG kp t₀) {t4 : Prog isa}
    (hv : Verified RISCV64.target t4 (thash4Contract (famOf p) 4 p.n)) (hd : sdepth t4 ≤ t4Stack) (name ln : String)
    {tt idx d : Nat} (C : TC p tt idx d) {v₀ : State} (hI : ST hE t₀ v₀ tt idx d 0 v₀) :
    WP isa (.loop (Fors.subtreeBody ⟨p.n, p.len⟩ p.a name ln t4) (.nonzero .t0)) v₀
      (ST hE t₀ v₀ tt idx d (2 ^ (p.a - Fors.s p.a))) :=
  wpLoop (I := SI hE t₀ v₀ tt idx d) (fun m => !decide (m = 1)) (fun m => m - 1) (subs_step hF hv hd name ln C)
    (2 ^ (p.a - Fors.s p.a)) ⟨0, by omega_using [], Nat.two_pow_pos _, hI⟩

end

/-! ## The heights above the subtrees, the tree's root to lane 0 of `B` -/

/-- Where tree `tt`'s root goes: the `tt`-th string of `T_k`'s message in lane 0 of `B`. -/
abbrev rootAt (n tt : Nat) : Nat := Layout.laneB 0 + n + 32 + tt * n

theorem bytesAt_chunk {m m' : Mem} {a b : Addr} {X i l : Nat} (h : bytesAt m a X = bytesAt m' b X)
    (hi : i + l ≤ X) : bytesAt m (a + BitVec.ofNat 64 i) l = bytesAt m' (b + BitVec.ofNat 64 i) l := by
  refine bytesAt_ext fun q hq => ?_
  have := congrArg (·.getD (i + q) 0) h
  simp only [bytesAt_getD _ _ (show i + q < X by omega_using [hi, hq])] at this
  rw [addr_add, addr_add]
  exact this

/-- The loop of `copyLoopW`, with `m` of the `w` doublewords left. -/
structure CopyW (s : State) (A D : Addr) (w m : Nat) (st : State) : Prop where
  pos : 0 < m
  le : m ≤ w
  keep : Keep [.t6, .t4, .t3] s st
  src : st.gpr .t4 = A + BitVec.ofNat 64 (8 * (w - m))
  dst : st.gpr .t3 = D + BitVec.ofNat 64 (8 * (w - m))
  frame : Frame [⟨D, 8 * w⟩] s.mem st.mem
  done : ∀ q < 8 * (w - m), st.mem (D + BitVec.ofNat 64 q) = s.mem (A + BitVec.ofNat 64 q)

/-- `copyLoopW`: the `8w` bytes at `A` (in `t4`) copied to the `8w` bytes at
`D` (in `t3`, with `t5 = D + 8w`), both 8-byte aligned and apart; only `t6`,
`t4` and `t3` change. -/
theorem copyLoopW_ok {s : State} {A D : Addr} {w : Nat} (hw0 : 0 < w) (hw : 8 * w < 2048)
    (hA : s.gpr .t4 = A) (hD : s.gpr .t3 = D) (hE : s.gpr .t5 = D + BitVec.ofNat 64 (8 * w))
    (hAl : A.toNat % 8 = 0) (hDl : D.toNat % 8 = 0)
    (hin : InRegions (s.rd ++ s.wr) A (8 * w)) (hout : InRegions s.wr D (8 * w))
    (hdis : Region.Disjoint ⟨D, 8 * w⟩ ⟨A, 8 * w⟩) {Q' : State → Prop}
    (k : ∀ s', Keep [.t6, .t4, .t3] s s' → Frame [⟨D, 8 * w⟩] s.mem s'.mem →
      bytesAt s'.mem D (8 * w) = bytesAt s.mem A (8 * w) → Q' s') :
    WP isa Fors.copyLoopW s Q' := by
  refine wpLoop (I := fun m st => CopyW s A D w m st) (fun m => !decide (m = 1)) (fun m => m - 1)
    (fun m st hI => ?_) w ⟨hw0, Nat.le_refl _, Keep.refl _ _,
      by rw [Nat.sub_self, Nat.mul_zero, BitVec.add_zero, hA], by rw [Nat.sub_self, Nat.mul_zero, BitVec.add_zero, hD],
      Frame.refl _ _, fun q hq => absurd hq (by omega_using [])⟩
  obtain ⟨j, hjd⟩ : ∃ j, j = w - m := ⟨_, rfl⟩
  have hj : j < w := by omega_using [hjd, hI.pos, hI.le]
  have hw8 : 8 * j + 8 ≤ 8 * w := by omega_using [hj]
  have g₀s : st.gpr .t4 = A + BitVec.ofNat 64 (8 * j) := by rw [hI.src, hjd]
  have g₀d : st.gpr .t3 = D + BitVec.ofNat 64 (8 * j) := by rw [hI.dst, hjd]
  refine wp_ld (a := A + BitVec.ofNat 64 (8 * j)) (by decide) (by rw [g₀s, BitVec.add_zero]) (al8_add hAl _)
    (by rw [hI.keep.rd, hI.keep.wr]; exact InRegions.sub hin (by omega_using [hw8])) fun s₁ u₁ => ?_
  refine wp_sd (a := D + BitVec.ofNat 64 (8 * j)) (by decide)
    (by rw [u₁.other .t3 (by decide), g₀d, BitVec.add_zero]) (al8_add hDl _)
    (by rw [u₁.wr, hI.keep.wr]; exact InRegions.sub hout (by omega_using [hw8])) fun s₂ u₂ => ?_
  refine wp_addi (imm := 8) (by decide) fun s₃ u₃ => wp_addi (imm := 8) (by decide) fun s₄ u₄ =>
    WP.block_nil ?_
  have m₄ : s₄.mem = st.mem.writeW (D + BitVec.ofNat 64 (8 * j)) (st.mem.readW (A + BitVec.ofNat 64 (8 * j)) 64) := by
    rw [u₄.mem, u₃.mem, u₂.mem, u₁.gpr, u₁.mem]
  have K : Keep [.t6, .t4, .t3] s s₄ :=
    ((((hI.keep.trans (upd_only u₁).keep).trans (mupd_keep u₂)).trans (upd_only u₃).keep).trans
      (upd_only u₄).keep).mono (by simp)
  have g₄s : s₄.gpr .t4 = A + BitVec.ofNat 64 (8 * j + 8) := by
    rw [u₄.other .t4 (by decide), u₃.gpr, u₂.gpr, u₁.other .t4 (by decide), g₀s, addr_add]
  have g₄d : s₄.gpr .t3 = D + BitVec.ofNat 64 (8 * j + 8) := by
    rw [u₄.gpr, u₃.other .t3 (by decide), u₂.gpr, u₁.other .t3 (by decide), g₀d, addr_add]
  have g₄e : s₄.gpr .t5 = D + BitVec.ofNat 64 (8 * w) := by rw [K.get .t5 (by decide), hE]
  have hF : Frame [⟨D, 8 * w⟩] s.mem s₄.mem := by
    rw [m₄]
    exact hI.frame.writeW (List.mem_singleton_self _) _ (Offset.contains_base _ hw8 (by omega_using [hw8, hw]))
  have hdone : ∀ q < 8 * j + 8, s₄.mem (D + BitVec.ofNat 64 q) = s.mem (A + BitVec.ofNat 64 q) := fun q hq => by
    rw [m₄]
    by_cases c : q < 8 * j
    · rw [writeW64_out _ _ _ (.inl c) (by omega_using [hw8, hw]) (by omega_using [hq, hw8, hw])]
      exact hI.done q (by omega_using [c, hjd])
    · rw [byte_split D (j := j) (q := q) (by omega_using [c]), writeW64_in _ _ _ (by omega_using [c, hq]),
        byte_readW64 _ _ (by omega_using [c, hq]), ← byte_split A (by omega_using [c])]
      exact src_byte hI.frame hdis (by omega_using [hw]) (by omega_using [hq, hw8])
  have hc : (s₄.gpr .t3 != s₄.gpr .t5) = !decide (m = 1) := by
    rw [g₄d, g₄e]
    by_cases e1 : m = 1
    · subst e1; rw [show 8 * j + 8 = 8 * w by omega_using [hjd, hI.le]]; simp
    · have := Offset.add_ofNat_ne D (a := 8 * j + 8) (b := 8 * w) (by omega_using [hw8, hw]) (by omega_using [hw])
        (by omega_using [hjd, hI.pos, hI.le, e1])
      simp [this, e1]
  refine ⟨congrArg some hc, fun hc' => ?_, fun hc' => ⟨by omega_using [hI.pos], ?_⟩⟩
  · have hm : m = 1 := by simpa using hc'
    have e' : 8 * j + 8 = 8 * w := by omega_using [hjd, hm, hI.le]
    rw [e'] at hdone
    exact k s₄ K hF (bytesAt_ext fun q hq => hdone q hq)
  · have hm : m ≠ 1 := by simpa using hc'
    have e' : 8 * (w - (m - 1)) = 8 * j + 8 := by omega_using [hjd, hI.pos, hI.le, hm]
    exact ⟨by omega_using [hI.pos, hm], by omega_using [hI.le], K, by rw [e', g₄s], by rw [e', g₄d], hF,
      by rw [e']; exact hdone⟩

theorem cast_ns (n s : Nat) : ((n : Int) + (s : Int) * (n : Int)) = ((n + s * n : Nat) : Int) := by
  rw [Int.natCast_add, Int.natCast_mul]

section
variable {σ : State} {S SIG : Addr} {kp : Nat} {pkSeed a16 skSeed : List Byte}
  {hE : Entry p σ S SIG kp pkSeed a16 skSeed} {t₀ : State}

/-- Before the root's copy to lane `B`: tree `tt`'s private key value and
path in its signature. -/
structure TopIn (hE : Entry p σ S SIG kp pkSeed a16 skSeed) (t₀ v₀ : State) (tt idx d : Nat) (w : State) :
    Prop where
  base : Base hE t₀ w
  s5 : w.gpr .s5 = BitVec.ofNat 64 tt
  s6 : w.gpr .s6 = SIG + BitVec.ofNat 64 d
  s9 : w.gpr .s9 = BitVec.ofNat 64 (tt * 2 ^ p.a)
  skp : ∀ q < p.n, w.mem (SIG + BitVec.ofNat 64 (d + q)) = skv p pkSeed a16 skSeed kp (tt * 2 ^ p.a + idx) q
  auth : ∀ r < p.a, bytesAt w.mem (SIG + BitVec.ofNat 64 (d + p.n + r * p.n)) p.n =
    node p skSeed pkSeed a16 kp (tt * 2 ^ (p.a - r) + sib idx r) r
  frame : Frame (subW p S SIG d σ.sp) v₀.mem w.mem

/-- What tree `tt`'s heights above its subtrees leave. -/
structure TopP (hE : Entry p σ S SIG kp pkSeed a16 skSeed) (t₀ v₀ : State) (tt idx d : Nat) (w : State) :
    Prop where
  base : Base hE t₀ w
  s5 : w.gpr .s5 = BitVec.ofNat 64 tt
  s6 : w.gpr .s6 = SIG + BitVec.ofNat 64 d
  s9 : w.gpr .s9 = BitVec.ofNat 64 (tt * 2 ^ p.a)
  skp : ∀ q < p.n, w.mem (SIG + BitVec.ofNat 64 (d + q)) = skv p pkSeed a16 skSeed kp (tt * 2 ^ p.a + idx) q
  auth : ∀ r < p.a, bytesAt w.mem (SIG + BitVec.ofNat 64 (d + p.n + r * p.n)) p.n =
    node p skSeed pkSeed a16 kp (tt * 2 ^ (p.a - r) + sib idx r) r
  root : bytesAt w.mem (at' S (rootAt p.n tt)) p.n = node p skSeed pkSeed a16 kp tt p.a
  frame : Frame (subW p S SIG d σ.sp ++ [⟨at' S (rootAt p.n tt), p.n⟩]) v₀.mem w.mem

theorem rootAt_le (hz : Sz p) (hA : As p) {tt : Nat} (htt : tt < p.k) :
    rootAt p.n tt + p.n ≤ Layout.laneB 0 + Layout.strideB ∧ Layout.laneB 0 + p.n + 32 ≤ rootAt p.n tt := by
  have hn := hz.n32
  obtain ⟨-, -, -, hk35, -, -⟩ := hA.facts
  have := Nat.mul_le_mul (show tt + 1 ≤ 35 by omega_using [htt, hk35]) hn
  rw [Nat.add_mul, Nat.one_mul] at this
  simp only [rootAt]; rw [laneB_eq, strideB_eq]; omega_using [this, hn]

/-- The root, at `S + R`, to lane 0 of the lanes `B`. -/
theorem topFin {tt idx d : Nat} (htt : tt < p.k) (hdl : d + (p.a + 1) * p.n ≤ p.forsSigLen) {R : Nat}
    (hR : R = Layout.oN ∨ R = Layout.oRoots) {v₀ w : State} (hI : TopIn hE t₀ v₀ tt idx d w)
    (hroot : bytesAt w.mem (at' S R) p.n = node p skSeed pkSeed a16 kp tt p.a) :
    WP isa (.block (Thash4.mov .t2 .s5 :: (mulN p.n .t2 .t3 ++ .add .t2 .t2 .s2 ::
      (lea .t3 .t2 (Layout.laneB 0 + (⟨p.n, p.len⟩ : Layout).msgOff) ++ (lea .t4 .s2 R ++
        copyWords .t3 0 .t4 0 (p.n / 8)))))) w (TopP hE t₀ v₀ tt idx d) := by
  have hz := hE.hz
  have hn32 := hz.n32
  have h8 := hz.n8
  have e8 : 8 * (p.n / 8) = p.n := by omega_using [h8]
  have hfit := hE.scr_fit
  obtain ⟨hrt₁, hrt₂⟩ := rootAt_le hz hE.as htt
  have hRv : R + p.n ≤ Layout.oSigTmp ∧ R % 8 = 0 ∧ Layout.oN ≤ R := by
    rcases hR with rfl | rfl <;> (rw [oN_eq]; try rw [oRoots_eq]) <;> rw [oSigTmp_eq] <;> omega_using [hn32]
  rw [← List.append_nil (copyWords _ _ _ _ _)]
  refine wp_mv fun t₁ u₁ => mulN_ok hz.nv (by decide) fun t₂ o₂ e₂ => wp_add fun t₃ u₃ =>
    lea_ok (.inr (by decide)) (by show Layout.laneB 0 + (p.n + 32) < 2 ^ 31; rw [laneB_eq]; omega_using [hn32])
      fun t₄ o₄ e₄ => lea_ok (.inr (by decide)) (by rcases hR with rfl | rfl <;> decide) fun t₅ o₅ e₅ => ?_
  have O₅ : Only [.t2, .t3, .t4] w t₅ :=
    (((((upd_only u₁).trans o₂).trans (upd_only u₃)).trans o₄).trans o₅).mono (by simp)
  have hb := hI.base
  have hx₃ : t₃.gpr .t2 = at' S (tt * p.n) := by
    rw [u₃.gpr, e₂, u₁.gpr, o₂.get .s2 (by decide), u₁.other _ (by decide), hb.s2, hI.s5,
      BitVec.ofNat_mul_ofNat, at', BitVec.add_comm]
  have hdst : t₅.gpr .t3 + BitVec.ofNat 64 0 = at' S (rootAt p.n tt) := by
    rw [BitVec.add_zero, o₅.get _ (by decide), e₄, hx₃, at_add]
    show at' S (tt * p.n + (Layout.laneB 0 + (p.n + 32))) = _
    rw [show tt * p.n + (Layout.laneB 0 + (p.n + 32)) = rootAt p.n tt by simp only [rootAt]; omega_using []]
  have hsrc : t₅.gpr .t4 + BitVec.ofNat 64 0 = at' S R := by
    rw [BitVec.add_zero, e₅, o₄.get _ (by decide), u₃.other _ (by decide), o₂.get _ (by decide),
      u₁.other _ (by decide), hb.s2]
  have hw₅ : (⟨S, 65536⟩ : Region) ∈ t₅.wr := hE.scr_mem (by rw [O₅.wr, hb.wr])
  have hdis : Region.Disjoint ⟨at' S (rootAt p.n tt), p.n⟩ ⟨at' S R, p.n⟩ :=
    disj_scr S (.inl (by rw [strideB_eq, laneB_eq] at hrt₁; rw [oN_eq] at hRv; omega_using [hrt₁, hRv]))
      (by rw [strideB_eq, laneB_eq] at hrt₁; omega_using [hrt₁]) (by rw [oSigTmp_eq] at hRv; omega_using [hRv])
  have hal₂ : (at' S (rootAt p.n tt)).toNat % 8 = 0 :=
    hE.al (by rw [strideB_eq, laneB_eq] at hrt₁; omega_using [hrt₁]) (by
      simp only [rootAt]; rw [laneB_eq, Nat.add_mod, Nat.add_mod (3488 + p.n), Nat.add_mod 3488, Nat.mul_mod, h8]
      omega_using [])
  refine copyWords_ok (d₁ := 0) (d₂ := 0) (w := p.n / 8) (by decide) (by decide) (by omega_using [e8, hn32])
    (by omega_using [e8, hn32]) (by rw [hsrc]; exact hE.al (by rw [oSigTmp_eq] at hRv; omega_using [hRv]) hRv.2.1)
    (by rw [hdst]; exact hal₂)
    ⟨by rw [hsrc, e8]; exact in_scr' hw₅ (by rw [oSigTmp_eq] at hRv; omega_using [hRv]),
      by rw [hdst, e8]; exact in_scr hw₅ (by rw [strideB_eq, laneB_eq] at hrt₁; omega_using [hrt₁]),
      by rw [hdst, hsrc, e8]; exact hdis, by omega_using [e8, hn32]⟩
    fun w' k' f' c' => WP.block_nil ?_
  rw [hdst, e8, O₅.mem] at f'
  rw [hdst, hsrc, e8, O₅.mem] at c'
  have K : Keep [.t2, .t3, .t4, .t6] w w' := (O₅.keep.trans k').mono (by simp)
  have dsl : ∀ {o l : Nat}, o + l ≤ p.forsSigLen →
      ∀ r ∈ [(⟨at' S (rootAt p.n tt), p.n⟩ : Region)], Region.Disjoint ⟨SIG + BitVec.ofNat 64 o, l⟩ r :=
    fun h r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact hE.dSig h (by rw [oSigTmp_eq]; rw [strideB_eq, laneB_eq] at hrt₁; omega_using [hrt₁])
  have han : (p.a + 1) * p.n = p.a * p.n + p.n := Nat.succ_mul _ _
  refine ⟨hb.ofFrame K (by decide) f' (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact ⟨⟨at' S (Layout.laneB 0 + p.n + 16), Layout.strideB - p.n - 16⟩, by simp [allw],
        Offset.sub S (by omega_using [hrt₂]) (by rw [strideB_eq]; rw [strideB_eq] at hrt₁; omega_using [hrt₁, hn32])⟩),
    by rw [K.get _ (by decide), hI.s5], by rw [K.get _ (by decide), hI.s6], by rw [K.get _ (by decide), hI.s9],
    fun q hq => ?_, fun r hr => ?_, by rw [c', hroot], ?_⟩
  · rw [byte_frame f' (dsl (o := d + q) (l := 1) (by omega_using [hq, hdl, han])), hI.skp q hq]
  · have hrn : d + p.n + r * p.n + p.n ≤ p.forsSigLen := by
      have := Nat.mul_le_mul_right p.n (show r + 1 ≤ p.a by omega_using [hr])
      rw [Nat.add_mul, Nat.one_mul] at this; omega_using [this, hdl, han]
    rw [bytesAt_frame f' (dsl hrn) (by omega_using [hn32]), hI.auth r hr]
  · exact (hI.frame.mono fun r hr => List.mem_append_left _ hr).trans (f'.mono fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; simp)

/-- A range of the signature against what a call of `levels` changes. -/
theorem sig_lv (hE : Entry p σ S SIG kp pkSeed a16 skSeed) {c e k x l : Nat} (hl : x + l ≤ p.forsSigLen)
    (h : x + l ≤ e ∨ e + k ≤ x) (he : e + k ≤ p.forsSigLen) (hc : (c + 8) * p.n ≤ 32 * Layout.nodeSlots) :
    ∀ r ∈ levelsChanges p S (at' S Layout.oN) c ++ [⟨SIG + BitVec.ofNat 64 e, k⟩, below σ.sp t4Stack],
      Region.Disjoint ⟨SIG + BitVec.ofNat 64 x, l⟩ r := by
  have hn := hE.hz.n32
  have hf := hE.sig_fit
  intro r hr
  simp only [levelsChanges, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil,
    or_false] at hr
  rcases hr with (⟨j, hj, rfl⟩ | (rfl | rfl | rfl)) | (rfl | rfl)
  · exact hE.dSig hl (by rw [laneA_eq, oSigTmp_eq]; omega_using [hj, hn])
  · exact hE.dSig hl (by rw [oW_eq, workUsed_eq, oSigTmp_eq]; decide)
  · exact hE.dSig hl (by simp only [Layout.oFrame, Layout.oVars, Layout.frameLen]; rw [oSigTmp_eq]; decide)
  · exact hE.dSig hl (by rw [oN_eq, oSigTmp_eq]; rw [show Layout.nodeSlots = 520 from rfl] at hc; omega_using [hc])
  · exact Offset.disjoint SIG h (by omega_using [hl, hf]) (by omega_using [he, hf])
  · exact (hE.reg.stk_out.sub_right (Offset.sub_base SIG hl)).symm

theorem pow_as_le {a : Nat} (ha : a ≤ 14) : 2 ^ (a - Fors.s a) ≤ 32 :=
  calc 2 ^ (a - Fors.s a) ≤ 2 ^ 5 := Nat.pow_le_pow_right (by decide) (by unfold Fors.s; omega_using [ha])
    _ = 32 := rfl

/-- `topHeights` for `s = a`: the one subtree root is the tree's. -/
theorem top_eq {t4 : Prog isa} (name ln : String) {tt idx d : Nat} (C : TC p tt idx d) (htt : tt < p.k)
    {v₀ w : State} (hc : ¬ Fors.s p.a < p.a) (hI : ST hE t₀ v₀ tt idx d (2 ^ (p.a - Fors.s p.a)) w) :
    WP isa (Fors.topHeights ⟨p.n, p.len⟩ p.a name ln t4) w (TopP hE t₀ v₀ tt idx d) := by
  have hsa := s_le p.a
  have he : Fors.s p.a = p.a := by omega_using [hc, hsa]
  have hUs : 2 ^ (p.a - Fors.s p.a) * 2 ^ Fors.s p.a = 2 ^ p.a := by rw [← Nat.pow_add, Nat.sub_add_cancel hsa]
  unfold Fors.topHeights
  rw [ite_eq_right hc, show Fors.rootOff p.a = Layout.oRoots from ite_eq_right hc]
  refine WP.seq (WP.block_nil ?_)
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  refine topFin htt C.d (.inr rfl) ⟨hI.base, hI.s5, hI.s6, hI.s9, fun q hq => by rw [hI.skp q hq, hUs, ite_eq_left C.idx],
    fun r hr => by rw [hI.auth r (by omega_using [hr, he])]
                   exact X86_64.Fors.acc_all p skSeed pkSeed a16 kp C.idx hsa (by omega_using [hr, he]),
    hI.frame⟩ ?_
  have := hI.roots 0 (Nat.two_pow_pos _)
  rw [Nat.zero_mul, Nat.add_zero, Nat.add_zero, he, Nat.sub_self, Nat.pow_zero, Nat.mul_one] at this
  exact this

/-- `topHeights` for `s < a`: `levels` over the subtree roots. -/
theorem top_lt (hF : Front p σ S SIG kp t₀) {t4 : Prog isa}
    (hv : Verified RISCV64.target t4 (thash4Contract (famOf p) 4 p.n)) (hd : sdepth t4 ≤ t4Stack) (name ln : String)
    {tt idx d : Nat} (C : TC p tt idx d) (htt : tt < p.k) {v₀ w : State} (hc : Fors.s p.a < p.a)
    (hI : ST hE t₀ v₀ tt idx d (2 ^ (p.a - Fors.s p.a)) w) :
    WP isa (Fors.topHeights ⟨p.n, p.len⟩ p.a name ln t4) w (TopP hE t₀ v₀ tt idx d) := by
  have hz := hE.hz
  have hn32 := hz.n32
  have hn16 := hz.n16
  have h8 := hz.n8
  obtain ⟨ha6, ha14, -, -, -, -⟩ := hE.as.facts
  have hs9 := s_le9 p.a
  have hsa := s_le p.a
  have hP := pow_s_le p.a
  have hU := pow_as_le ha14
  have hkp := hE.kp32
  have hfit := hE.scr_fit
  have hb := hI.base
  have h2a : 2 ^ p.a ≤ 2 ^ 14 := Nat.pow_le_pow_right (by decide) ha14
  have h14 : (2 : Nat) ^ 14 = 16384 := rfl
  have hUs : 2 ^ (p.a - Fors.s p.a) * 2 ^ Fors.s p.a = 2 ^ p.a := by rw [← Nat.pow_add, Nat.sub_add_cancel hsa]
  have hUn : 2 ^ (p.a - Fors.s p.a) * p.n ≤ 1024 := by have := Nat.mul_le_mul hU hn32; omega_using [this]
  have e8W : 8 * (2 ^ (p.a - Fors.s p.a) * p.n / 8) = 2 ^ (p.a - Fors.s p.a) * p.n :=
    Nat.mul_div_cancel' (Nat.dvd_mul_left_of_dvd (Nat.dvd_of_mod_eq_zero h8) _)
  have han : (p.a + 1) * p.n = p.n + Fors.s p.a * p.n + (p.a - Fors.s p.a) * p.n := by
    rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_cancel' hsa, Nat.add_mul, Nat.one_mul, Nat.add_comm]
  have hdl := C.d
  have htt2 := C.tt
  rw [Nat.succ_mul] at htt2
  have hidx32 : idx < 2 ^ 32 := by have := C.idx; omega_using [this, h2a, h14]
  have hcnt : (2 ^ (p.a - Fors.s p.a) + 8) * p.n ≤ 32 * Layout.nodeSlots := by
    rw [show Layout.nodeSlots = 520 from rfl]
    have := Nat.mul_le_mul (show 2 ^ (p.a - Fors.s p.a) + 8 ≤ 520 by omega_using [hU]) hn32; omega_using [this]
  have hsn : Fors.s p.a * p.n ≤ 288 := by have := Nat.mul_le_mul hs9 hn32; omega_using [this]
  unfold Fors.topHeights
  rw [ite_eq_left hc, show Fors.rootOff p.a = Layout.oN from ite_eq_left hc]
  refine WP.seq (WP.seq (WP.seq ?_))
  -- the subtree roots to the nodes
  rw [List.append_assoc, ← List.append_nil (lea .t5 .t3 _)]
  refine lea_ok (.inr (by decide)) (by decide) fun t₁ o₁ e₁ => lea_ok (.inr (by decide)) (by decide) fun t₂ o₂ e₂ => ?_
  refine lea_ok (off := 2 ^ (p.a - Fors.s p.a) * p.n) (.inl (by omega_using [hUn])) (by omega_using [hUn])
    fun t₂' o₂' e₂' => WP.block_nil (WP.seq ?_)
  have hdst : t₂.gpr .t3 + BitVec.ofNat 64 0 = at' S Layout.oN := by
    rw [BitVec.add_zero, o₂.get _ (by decide), e₁, hb.s2]
  have hsrc : t₂.gpr .t4 + BitVec.ofNat 64 0 = at' S Layout.oRoots := by
    rw [BitVec.add_zero, e₂, o₁.get _ (by decide), hb.s2]
  have hw₂ : (⟨S, 65536⟩ : Region) ∈ t₂.wr := hE.scr_mem (by rw [o₂.wr, o₁.wr, hb.wr])
  have hdisNR : Region.Disjoint ⟨at' S Layout.oN, 2 ^ (p.a - Fors.s p.a) * p.n⟩
      ⟨at' S Layout.oRoots, 2 ^ (p.a - Fors.s p.a) * p.n⟩ :=
    disj_scr S (.inl (by rw [oN_eq, oRoots_eq]; omega_using [hUn])) (by rw [oN_eq]; omega_using [hUn])
      (by rw [oRoots_eq]; omega_using [hUn])
  have hd0 : t₂.gpr .t3 = at' S Layout.oN := by rw [← hdst, BitVec.add_zero]
  have hs0 : t₂.gpr .t4 = at' S Layout.oRoots := by rw [← hsrc, BitVec.add_zero]
  have hpos : 0 < 2 ^ (p.a - Fors.s p.a) * p.n := Nat.mul_pos (Nat.two_pow_pos _) (by omega_using [hn16])
  refine WP.mono (copyLoopW_ok (A := at' S Layout.oRoots) (D := at' S Layout.oN)
    (w := 2 ^ (p.a - Fors.s p.a) * p.n / 8) (Q' := fun t₃ => Keep [.t6, .t4, .t3] t₂' t₃ ∧
      Frame [⟨at' S Layout.oN, 8 * (2 ^ (p.a - Fors.s p.a) * p.n / 8)⟩] t₂'.mem t₃.mem ∧
      bytesAt t₃.mem (at' S Layout.oN) (8 * (2 ^ (p.a - Fors.s p.a) * p.n / 8)) =
        bytesAt t₂'.mem (at' S Layout.oRoots) (8 * (2 ^ (p.a - Fors.s p.a) * p.n / 8)))
    (by omega_using [e8W, hpos]) (by omega_using [e8W, hUn]) (by rw [o₂'.get _ (by decide), hs0])
    (by rw [o₂'.get _ (by decide), hd0]) (by rw [e₂', hd0, e8W])
    (hE.al (by rw [oRoots_eq]; decide) (by rw [oRoots_eq])) (hE.al (by rw [oN_eq]; decide) (by rw [oN_eq]))
    (by rw [o₂'.rd, o₂'.wr, e8W]; exact in_scr' hw₂ (by rw [oRoots_eq]; omega_using [hUn]))
    (by rw [o₂'.wr, e8W]; exact in_scr hw₂ (by rw [oN_eq]; omega_using [hUn]))
    (by rw [e8W]; exact hdisNR) fun t₃ k₃ f₃ c₃ => ⟨k₃, f₃, c₃⟩) fun t₃ ⟨k₃, f₃, c₃⟩ => ?_
  rw [e8W] at f₃ c₃
  have O₂ : Only [.t3, .t4, .t5] w t₂' := ((o₁.trans o₂).trans o₂').mono (by simp)
  rw [O₂.mem] at f₃ c₃
  -- the parameters and arguments
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  rw [cast_ns]
  refine wp_addi (imm := p.n + Fors.s p.a * p.n) (by omega_using [hn32, hsn]) fun t₄ u₄ => ?_
  have K₄ : Keep [.t3, .t4, .t5, .t6, .t2] w t₄ := ((O₂.keep.trans k₃).trans (upd_only u₄).keep).mono (by simp)
  refine setParams_ok (by rw [K₄.get _ (by decide), hb.s2]) hE.reg.scr_al hfit (hE.scr_mem (by rw [K₄.wr, hb.wr]))
    (by unfold SrcOk; decide) (by unfold SrcOk; decide) (by unfold SrcOk; decide) (by unfold SrcOk; decide)
    fun t₅ K₅ v₀' v₁ v₂ v₃ f₅ => ?_
  simp only [srcv] at v₀' v₁ v₂ v₃
  refine largs_ok (C := 2 ^ (p.a - Fors.s p.a)) (z := Fors.s p.a) (is := []) (by omega_using [hU])
    (by omega_using [hs9]) fun t₆ O₆ a₀ a₁ a₂ a₃ a₄ a₅ => WP.block_nil ?_
  have K₆ : Keep [.t3, .t4, .t5, .t6, .t2, .t0, .a0, .a1, .a2, .a3, .a4, .a5] w t₆ :=
    ((K₄.trans K₅).trans O₆.keep).mono (by simp)
  have hm₆ : t₆.mem = t₅.mem := O₆.mem
  have hm₄ : t₄.mem = t₃.mem := u₄.mem
  have f₆ : Frame [⟨at' S Layout.oN, 2 ^ (p.a - Fors.s p.a) * p.n⟩, ⟨at' S (Layout.oVar 3 0), 32⟩] w.mem t₆.mem := by
    rw [hm₆]; rw [hm₄] at f₅
    exact (f₃.mono fun r hr => by simp at hr ⊢; simp [hr]).trans (f₅.mono fun r hr => by simp at hr ⊢; simp [hr])
  have hb₆ : Base hE t₀ t₆ := hb.ofFrame K₆ (by decide) f₆ fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨⟨at' S Layout.oN, 32 * Layout.nodeSlots⟩, by simp [allw], Region.sub_prefix (by
        rw [show Layout.nodeSlots = 520 from rfl]; omega_using [hUn])⟩
    · exact var3_allw S SIG σ.sp
  have g₆ : ∀ r ∈ [Reg.s2, .s3, .s4, .s5, .s6, .s7, .s8, .s9], t₆.gpr r = w.gpr r := fun r hr =>
    K₆.get r (by revert hr; revert r; decide)
  have gt2 : t₅.gpr .t2 = SIG + BitVec.ofNat 64 (d + p.n + Fors.s p.a * p.n) := by
    rw [K₅.get _ (by decide), u₄.gpr, (O₂.keep.trans k₃).get .s6 (by decide), hI.s6, addr_add, Nat.add_assoc]
  have hV0 : (varAt t₆.mem S 3 0).toNat = 0 := by rw [hm₆, v₀']; rfl
  have hV1 : (varAt t₆.mem S 3 1).toNat = tt * 2 ^ p.a := by
    rw [hm₆, v₁, K₄.get _ (by decide), hI.s9, BitVec.toNat_ofNat]; omega_using [htt2, Nat.two_pow_pos p.a]
  have hV2 : (varAt t₆.mem S 3 2).toNat = FORS_TREE := by rw [hm₆, v₂]; rfl
  have hV3 : (varAt t₆.mem S 3 3).toNat = kp := by
    rw [hm₆, v₃, K₄.get _ (by decide), hb.s3, BitVec.toNat_ofNat]; omega_using [hkp]
  refine lcall_ok hF hv hd name ln hb₆ (h := p.a - Fors.s p.a) (z₀ := Fors.s p.a) (idx := idx)
    (dA := d + p.n + Fors.s p.a * p.n) (by rw [a₀, K₅.get _ (by decide), K₄.get _ (by decide), hb.s2])
    (by rw [a₁, K₅.get _ (by decide), K₄.get _ (by decide), hb.s2]) a₂ a₃ (by rw [a₄, gt2])
    (by rw [a₅, K₅.get _ (by decide), K₄.get _ (by decide), hI.s4]) (by omega_using [hc])
    (by unfold Fors.s; omega_using [ha14]) (by omega_using [hsa, ha14]) hidx32 (by omega_using [hdl, han])
    (fun i hi => by
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega_using [hi]) with rfl | rfl | rfl | rfl
      · rw [hV0]; decide
      · rw [hV1]; omega_using [htt2, Nat.two_pow_pos p.a]
      · rw [hV2]; decide
      · rw [hV3]; exact hkp)
    fun s' hb' hpres root₂ auth₂ fr₂ => ?_
  simp only [hV0, hV1, hV2, hV3, Nat.zero_div] at root₂ auth₂
  -- the subtree roots `levels` started from
  have hL0 : ∀ j < 2 ^ (p.a - Fors.s p.a), (nodesAt p t₆.mem (at' S Layout.oN) (2 ^ (p.a - Fors.s p.a))).getD j [] =
      node p skSeed pkSeed a16 kp (tt * 2 ^ p.a / 2 ^ Fors.s p.a + j) (Fors.s p.a) := fun j hj => by
    have hjn : j * p.n + p.n ≤ 2 ^ (p.a - Fors.s p.a) * p.n := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hj
    rw [nodesAt_getD _ _ hj, hm₆, bytesAt_frame f₅ (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        rw [at_add]
        exact disj_scr S (.inr (by rw [ovar3_eq, oN_eq]; omega_using [])) (by rw [oN_eq]; omega_using [hjn, hUn])
          (by rw [ovar3_eq]; omega_using [])) (by omega_using [hn32]), hm₄,
      bytesAt_chunk c₃ hjn, at_add, mul_pow_div tt hsa, ← hI.roots j hj]
  have hup := up_node p skSeed pkSeed a16 kp (L := nodesAt p t₆.mem (at' S Layout.oN) (2 ^ (p.a - Fors.s p.a)))
    (nodesAt_length _ _ _) (by rw [Nat.add_sub_cancel' hsa]; exact Nat.dvd_mul_left _ _) hL0
  -- what the block and the call change, against the signature
  have hd6 : ∀ {x l : Nat}, x + l ≤ p.forsSigLen →
      ∀ r ∈ [(⟨at' S Layout.oN, 2 ^ (p.a - Fors.s p.a) * p.n⟩ : Region), ⟨at' S (Layout.oVar 3 0), 32⟩],
        Region.Disjoint ⟨SIG + BitVec.ofNat 64 x, l⟩ r := fun h r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact hE.dSig h (by rw [oN_eq, oSigTmp_eq]; omega_using [hUn])
    · exact hE.dSig h (by rw [ovar3_eq, oSigTmp_eq]; decide)
  have hdA : d + p.n + Fors.s p.a * p.n + (p.a - Fors.s p.a) * p.n ≤ p.forsSigLen := by omega_using [hdl, han]
  refine topFin htt hdl (.inl rfl) ⟨hb', ?_, ?_, ?_, fun q hq => ?_, fun r hr => ?_, ?_⟩ ?_
  · rw [hpres _ (by decide), g₆ _ (by simp), hI.s5]
  · rw [hpres _ (by decide), g₆ _ (by simp), hI.s6]
  · rw [hpres _ (by decide), g₆ _ (by simp), hI.s9]
  · have hq' : d + q + 1 ≤ p.forsSigLen := by omega_using [hq, hdl, han]
    rw [byte_frame fr₂ (sig_lv hE (x := d + q) (l := 1) hq' (.inl (by omega_using [hq])) hdA hcnt),
      byte_frame f₆ (hd6 hq'), hI.skp q hq, hUs, ite_eq_left C.idx]
  · have hrn : d + p.n + r * p.n + p.n ≤ p.forsSigLen := by
      have := Nat.mul_le_mul_right p.n (show r + 1 ≤ p.a by omega_using [hr])
      have han' : (p.a + 1) * p.n = p.a * p.n + p.n := Nat.succ_mul _ _
      rw [Nat.add_mul, Nat.one_mul] at this; omega_using [this, hdl, han']
    by_cases hrs : r < Fors.s p.a
    · have hrs' : d + p.n + r * p.n + p.n ≤ d + p.n + Fors.s p.a * p.n := by
        have := Nat.mul_le_mul_right p.n (show r + 1 ≤ Fors.s p.a by omega_using [hrs])
        rw [Nat.add_mul, Nat.one_mul] at this; omega_using [this]
      rw [bytesAt_frame fr₂ (sig_lv hE hrn (.inl hrs') hdA hcnt) (by omega_using [hn32]),
        bytesAt_frame f₆ (hd6 hrn) (by omega_using [hn32]), hI.auth r hrs]
      exact X86_64.Fors.acc_all p skSeed pkSeed a16 kp C.idx hsa hrs
    · obtain ⟨r', rfl⟩ : ∃ r', r = Fors.s p.a + r' := ⟨r - Fors.s p.a, by omega_using [hrs]⟩
      have hr' : r' < p.a - Fors.s p.a := by omega_using [hr]
      have e₁ : d + p.n + (Fors.s p.a + r') * p.n = d + p.n + Fors.s p.a * p.n + r' * p.n := by
        rw [Nat.add_mul]; omega_using []
      rw [e₁, auth₂ r' hr', ← e₁, bytesAt_frame f₆ (hd6 hrn) (by omega_using [hn32]),
        hI.high (Fors.s p.a + r') (by omega_using []) hr]
      obtain ⟨hlen, hget⟩ := hup r' (by omega_using [hr'])
      rw [pick_eq hlen (fun x => node p skSeed pkSeed a16 kp (tt * 2 ^ (p.a - (Fors.s p.a + r')) + x) (Fors.s p.a + r'))
        (fun j hj => by rw [hget j hj, mul_pow_div tt (by omega_using [hr]), Nat.zero_add]),
        ite_eq_left ⟨Nat.zero_le _, by
          rw [Nat.zero_add, Nat.sub_sub]; exact X86_64.Fors.sib_lt C.idx (by omega_using [hr])⟩]
      exact X86_64.Fors.xorB_zero_left (forsNode_length hn32 _ _ _ _ _)
  · refine hI.frame.trans ((f₆.sub fun x hx => ?_).trans (fr₂.sub fun x hx => ?_))
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact ⟨⟨at' S Layout.oN, 32 * Layout.nodeSlots⟩, by simp [subW], Region.sub_prefix (by
          rw [show Layout.nodeSlots = 520 from rfl]; omega_using [hUn])⟩
      · exact ⟨⟨at' S 384, 128⟩, by simp [subW], Offset.sub S (by rw [ovar3_eq]; omega_using [])
          (by rw [ovar3_eq]; omega_using [])⟩
    · simp only [levelsChanges, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil,
        or_false] at hx
      rcases hx with (⟨k, hk, rfl⟩ | (rfl | rfl | rfl)) | (rfl | rfl)
      · exact ⟨_, List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩)),
          fun _ h => h⟩
      · exact ⟨_, by simp [subW], fun _ h => h⟩
      · exact ⟨⟨at' S 384, 128⟩, by simp [subW], by
          rw [show Layout.oFrame 3 = 384 from rfl, show Layout.frameLen = 128 from rfl]; exact fun _ h => h⟩
      · exact ⟨⟨at' S Layout.oN, 32 * Layout.nodeSlots⟩, by simp [subW], Region.sub_prefix hcnt⟩
      · exact ⟨⟨SIG + BitVec.ofNat 64 d, (p.a + 1) * p.n⟩, by simp [subW],
          Offset.sub SIG (by omega_using []) (by omega_using [han])⟩
      · exact ⟨_, by simp [subW], fun _ h => h⟩
  · rw [root₂]
    have e := (hup (p.a - Fors.s p.a) (Nat.le_refl _)).2 0 (by simp)
    rw [Nat.add_sub_cancel' hsa, Nat.mul_div_cancel _ (Nat.two_pow_pos _), Nat.add_zero] at e
    exact e

/-- `topHeights`, from the end of the subtrees' loop. -/
theorem top_ok (hF : Front p σ S SIG kp t₀) {t4 : Prog isa}
    (hv : Verified RISCV64.target t4 (thash4Contract (famOf p) 4 p.n)) (hd : sdepth t4 ≤ t4Stack) (name ln : String)
    {tt idx d : Nat} (C : TC p tt idx d) (htt : tt < p.k) {v₀ w : State}
    (hI : ST hE t₀ v₀ tt idx d (2 ^ (p.a - Fors.s p.a)) w) :
    WP isa (Fors.topHeights ⟨p.n, p.len⟩ p.a name ln t4) w (TopP hE t₀ v₀ tt idx d) := by
  by_cases hc : Fors.s p.a < p.a
  · exact top_lt hF hv hd name ln C htt hc hI
  · exact top_eq name ln C htt hc hI

end

/-! ## The trees -/

/-- The length of a tree's signature. -/
abbrev tsl (p : Params) : Nat := (p.a + 1) * p.n

theorem sigLen_eq (p : Params) : p.forsSigLen = p.k * tsl p := by
  simp only [Params.forsSigLen, tsl]; rw [Nat.add_comm 1 p.a, Nat.mul_assoc]

theorem shl3 (x : Nat) : BitVec.ofNat 64 x <<< 3 = BitVec.ofNat 64 (x * 8) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow, show BitVec.twoPow 64 3 = BitVec.ofNat 64 8 from rfl, BitVec.ofNat_mul_ofNat]

theorem ixv_lt (m : Mem) (S : Addr) (a i : Nat) : ixv m S a i < 2 ^ a := Nat.mod_lt _ (Nat.two_pow_pos _)

/-- Zeroed bytes, a run at a time. -/
theorem zero_run {m : Mem} {A : Addr} {L : Nat} (hz : bytesAt m A L = List.replicate L 0) {o l : Nat}
    (h : o + l ≤ L) : bytesAt m (A + BitVec.ofNat 64 o) l = toByte 0 l := by
  refine bytesAt_eq_of (toByte_length _ _) fun i hi => ?_
  have := congrArg (·.getD (o + i) 0) hz
  simp only [bytesAt_getD _ _ (show o + i < L by omega_using [h, hi])] at this
  rw [addr_add, this, VG.Proof.SlhDsa.toByte_zero]; simp [hi, show o + i < L by omega_using [h, hi]]

section
variable {σ : State} {S SIG : Addr} {kp : Nat} {pkSeed a16 skSeed : List Byte}
  {hE : Entry p σ S SIG kp pkSeed a16 skSeed} {t₀ : State}

/-- Before tree `tt`. -/
structure TL (hE : Entry p σ S SIG kp pkSeed a16 skSeed) (t₀ : State) (tt : Nat) (w : State) : Prop where
  base : Base hE t₀ w
  s5 : w.gpr .s5 = BitVec.ofNat 64 tt
  s6 : w.gpr .s6 = SIG + BitVec.ofNat 64 (tt * tsl p)
  s9 : w.gpr .s9 = BitVec.ofNat 64 (tt * 2 ^ p.a)
  skp : ∀ t' < tt, ∀ q < p.n, w.mem (SIG + BitVec.ofNat 64 (t' * tsl p + q)) =
    skv p pkSeed a16 skSeed kp (t' * 2 ^ p.a + ixv σ.mem S p.a t') q
  auth : ∀ t' < tt, ∀ r < p.a, bytesAt w.mem (SIG + BitVec.ofNat 64 (t' * tsl p + p.n + r * p.n)) p.n =
    node p skSeed pkSeed a16 kp (t' * 2 ^ (p.a - r) + sib (ixv σ.mem S p.a t') r) r
  roots : ∀ t' < tt, bytesAt w.mem (at' S (rootAt p.n t')) p.n = node p skSeed pkSeed a16 kp t' p.a

theorem tsl_le (hz : Sz p) (hA : As p) : tsl p ≤ 480 := by
  obtain ⟨-, ha14, -, -, -, -⟩ := hA.facts
  exact Nat.mul_le_mul (show p.a + 1 ≤ 15 by omega_using [ha14]) hz.n32

/-- Tree `tt`'s index, its signature zeroed: the subtrees' loop's entry. -/
theorem tree0_ok (hF : Front p σ S SIG kp t₀) {tt : Nat} (htt : tt < p.k) {w : State} (hI : TL hE t₀ tt w)
    {Q : State → Prop}
    (k : ∀ v₀, ST hE t₀ v₀ tt (ixv σ.mem S p.a tt) (tt * tsl p) 0 v₀ →
      Frame [⟨SIG + BitVec.ofNat 64 (tt * tsl p), tsl p⟩] w.mem v₀.mem → Q v₀) :
    WP isa (.block (([.shift .sll .d .t0 .s5 3, .add .t0 .t0 .s2, .load .d .s4 .t0 Layout.oFidx] : List Instr) ++
      zeroBytesU .s6 0 ((p.a + 1) * p.n) ++ ([.li .s7 0] : List Instr))) w Q := by
  have hz := hE.hz
  have hn16 := hz.n16
  obtain ⟨-, -, -, hk35, -, -⟩ := hE.as.facts
  have hT := tsl_le hz hE.as
  have hL := sigLen_eq p
  have hkt : (tt + 1) * tsl p ≤ p.k * tsl p := Nat.mul_le_mul_right _ htt
  rw [Nat.succ_mul] at hkt
  have hT1 : p.n ≤ tsl p := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hb := hI.base
  have hT' : (p.a + 1) * p.n ≤ 480 := hT
  simp only [List.cons_append, List.nil_append]
  refine wp_sll (by decide) fun w₁ u₁ => wp_add fun w₂ u₂ => ?_
  have hfi : w₂.gpr .t0 + BitVec.ofNat 64 Layout.oFidx = at' S (Layout.oFidx + 8 * tt) := by
    rw [u₂.gpr, u₁.gpr, u₁.other _ (by decide), hI.s5, hb.s2, shl3, BitVec.add_comm (BitVec.ofNat 64 (tt * 8)) S,
      addr_add, show tt * 8 + Layout.oFidx = Layout.oFidx + 8 * tt by omega_using []]
  refine wp_ld (a := at' S (Layout.oFidx + 8 * tt)) (by decide) hfi
    (hE.al (by rw [oFidx_eq]; omega_using [htt, hk35]) (by rw [oFidx_eq]; omega_using []))
    (hE.inScr' (by rw [u₂.wr, u₁.wr, hb.wr]) (by rw [oFidx_eq]; omega_using [htt, hk35])) fun w₃ u₃ => ?_
  have O₃ : Only [.t0, .s4] w w₃ := (((upd_only u₁).trans (upd_only u₂)).trans (upd_only u₃)).mono (by simp)
  have h6 : w₃.gpr .s6 + BitVec.ofNat 64 0 = SIG + BitVec.ofNat 64 (tt * tsl p) := by
    rw [BitVec.add_zero, O₃.get _ (by decide), hI.s6]
  have hin : InRegions w₃.wr (SIG + BitVec.ofNat 64 (tt * tsl p)) (tsl p) :=
    hE.inSig (by rw [O₃.wr, hb.wr]) (by rw [hL]; exact hkt) (by omega_using [hT1, hn16])
  refine zeroBytesU_ok (t := .s6) (d := 0) (b := (p.a + 1) * p.n) (by decide) (by omega_using [hT'])
    (by omega_using [hT']) (by rw [h6]; exact hin) fun w₄ k₄ f₄ z₄ => ?_
  rw [h6] at f₄ z₄
  refine wp_li (imm := 0) (by decide) fun w₅ u₅ => WP.block_nil ?_
  have K : Keep [.t0, .s4, .a5, .s7] w w₅ := ((O₃.keep.trans k₄).trans (upd_only u₅).keep).mono (by simp)
  have hm : w₅.mem = w₄.mem := u₅.mem
  rw [O₃.mem] at f₄
  have F : Frame [⟨SIG + BitVec.ofNat 64 (tt * tsl p), tsl p⟩] w.mem w₅.mem := by rw [hm]; exact f₄
  have hzr := fun {o l : Nat} (h : o + l ≤ tsl p) => zero_run z₄ (o := o) (l := l) h
  refine k w₅ ⟨hb.ofFrame K (by decide) F (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact ⟨⟨SIG, p.forsSigLen⟩, by simp [allw], Offset.sub_base SIG (by rw [hL]; exact hkt)⟩),
    by rw [u₅.other _ (by decide), k₄.get _ (by decide), u₃.gpr, u₂.mem, u₁.mem, Base.ix hF hb htt], by rw [K.get _ (by decide), hI.s5],
    by rw [K.get _ (by decide), hI.s6], by rw [u₅.gpr, Nat.zero_mul], by rw [K.get _ (by decide), hI.s9],
    fun q hq => ?_, fun r hr => ?_, fun r h₁ h₂ => ?_, fun _ h => absurd h (Nat.not_lt_zero _), Frame.refl _ _⟩ F
  · rw [Nat.zero_mul, ite_eq_right (Nat.not_lt_zero _), hm]
    have := hzr (o := q) (l := 1) (by omega_using [hq, hT1])
    simp only [bytesAt, List.range_one, List.map_cons, List.map_nil, addr_add] at this
    rw [VG.Proof.SlhDsa.toByte_zero] at this
    simpa using this
  · have hrn : p.n + r * p.n + p.n ≤ tsl p := by
      have := Nat.mul_le_mul_right p.n (show r + 1 ≤ p.a by have := s_le p.a; omega_using [hr, this])
      simp only [tsl]; rw [Nat.add_mul, Nat.one_mul] at this ⊢; omega_using [this]
    rw [X86_64.Fors.acc_zero, hm, ← addr_add, ← addr_add, addr_add (SIG + _), hzr hrn]
  · have hrn : p.n + r * p.n + p.n ≤ tsl p := by
      have := Nat.mul_le_mul_right p.n (show r + 1 ≤ p.a by omega_using [h₂])
      simp only [tsl]; rw [Nat.add_mul, Nat.one_mul] at this ⊢; omega_using [this]
    rw [hm, ← addr_add, ← addr_add, addr_add (SIG + _), hzr hrn]

/-- An earlier tree's signature against what a tree's subtrees and heights change. -/
theorem sig_sw (hE : Entry p σ S SIG kp pkSeed a16 skSeed) {tt x l : Nat} (htt : tt < p.k)
    (h : x + l ≤ tt * tsl p) :
    ∀ r ∈ subW p S SIG (tt * tsl p) σ.sp ++ [⟨at' S (rootAt p.n tt), p.n⟩],
      Region.Disjoint ⟨SIG + BitVec.ofNat 64 x, l⟩ r := by
  have hn := hE.hz.n32
  have hf := hE.sig_fit
  have hL := sigLen_eq p
  have hkt : (tt + 1) * tsl p ≤ p.k * tsl p := Nat.mul_le_mul_right _ htt
  rw [Nat.succ_mul] at hkt
  have hl : x + l ≤ p.forsSigLen := by rw [hL]; omega_using [h, hkt]
  obtain ⟨hrt₁, -⟩ := rootAt_le hE.hz hE.as htt
  intro r hr
  simp only [subW, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map, List.mem_range] at hr
  rcases hr with (((rfl | rfl | rfl | rfl | rfl) | ⟨k, hk, rfl⟩) | rfl) | rfl
  · exact hE.dSig hl (by rw [oW_eq, workUsed_eq, oSigTmp_eq]; decide)
  · exact hE.dSig hl (by decide)
  · exact hE.dSig hl (by decide)
  · exact hE.dSig hl (by decide)
  · have htsl : tsl p = (p.a + 1) * p.n := rfl
    exact Offset.disjoint SIG (.inl h) (by omega_using [hl, hf]) (by rw [hL] at hf; omega_using [hkt, hf, htsl])
  · exact hE.dSig hl (by rw [laneA_eq, oSigTmp_eq]; omega_using [hk, hn])
  · exact (hE.reg.stk_out.sub_right (Offset.sub_base SIG hl)).symm
  · exact hE.dSig hl (by rw [oSigTmp_eq]; rw [laneB_eq, strideB_eq] at hrt₁; omega_using [hrt₁])

/-- An earlier tree's root against what a tree's subtrees and heights change. -/
theorem root_sw (hE : Entry p σ S SIG kp pkSeed a16 skSeed) {tt t' : Nat} (htt : tt < p.k) (ht : t' < tt) :
    ∀ r ∈ subW p S SIG (tt * tsl p) σ.sp ++ [⟨at' S (rootAt p.n tt), p.n⟩],
      Region.Disjoint ⟨at' S (rootAt p.n t'), p.n⟩ r := by
  have hn := hE.hz.n32
  have hL := sigLen_eq p
  have hkt : (tt + 1) * tsl p ≤ p.k * tsl p := Nat.mul_le_mul_right _ htt
  obtain ⟨hrt₁, hrt₂⟩ := rootAt_le hE.hz hE.as htt
  have hlt : rootAt p.n t' + p.n ≤ rootAt p.n tt := by
    have := Nat.mul_le_mul_right p.n (show t' + 1 ≤ tt by omega_using [ht])
    rw [Nat.add_mul, Nat.one_mul] at this; simp only [rootAt]; omega_using [this]
  rw [laneB_eq, strideB_eq] at hrt₁
  rw [laneB_eq] at hrt₂
  have hlo : 3488 + p.n + 32 ≤ rootAt p.n t' := by simp only [rootAt]; rw [laneB_eq]; omega_using []
  intro r hr
  simp only [subW, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map, List.mem_range] at hr
  rcases hr with (((rfl | rfl | rfl | rfl | rfl) | ⟨k, hk, rfl⟩) | rfl) | rfl
  · exact disj_scr S (.inr (by rw [oW_eq, workUsed_eq]; omega_using [hlo])) (by omega_using [hlt, hrt₁])
      (by rw [oW_eq, workUsed_eq]; decide)
  · exact disj_scr S (.inr (by omega_using [hlo])) (by omega_using [hlt, hrt₁]) (by decide)
  · exact disj_scr S (.inl (by rw [oN_eq]; omega_using [hlt, hrt₁])) (by omega_using [hlt, hrt₁])
      (by rw [oN_eq, show Layout.nodeSlots = 520 from rfl]; decide)
  · exact disj_scr S (.inl (by rw [oRoots_eq]; omega_using [hlt, hrt₁])) (by omega_using [hlt, hrt₁])
      (by rw [oRoots_eq]; decide)
  · exact (hE.dSig (by rw [hL]; rw [Nat.succ_mul] at hkt; omega_using [hkt])
      (by rw [oSigTmp_eq]; omega_using [hlt, hrt₁])).symm
  · exact disj_scr S (.inr (by rw [laneA_eq]; omega_using [hk, hn, hlo])) (by omega_using [hlt, hrt₁])
      (by rw [laneA_eq]; omega_using [hk, hn])
  · exact (hE.stk.sub_right (Offset.sub_base S (by omega_using [hlt, hrt₁]))).symm
  · exact disj_scr S (.inl hlt) (by omega_using [hlt, hrt₁]) (by omega_using [hrt₁])

/-- Tree `tt`. -/
theorem tree_ok (hF : Front p σ S SIG kp t₀) {t4 : Prog isa}
    (hv : Verified RISCV64.target t4 (thash4Contract (famOf p) 4 p.n)) (hd : sdepth t4 ≤ t4Stack) (name ln : String)
    {tt : Nat} (htt : tt < p.k) {w : State} (hI : TL hE t₀ tt w) :
    WP isa (Fors.treeBody ⟨p.n, p.len⟩ p.a p.k name ln t4) w fun w' =>
      w'.gpr .t0 = BitVec.ofNat 64 (tt + 1) - BitVec.ofNat 64 p.k ∧ TL hE t₀ (tt + 1) w' := by
  have hz := hE.hz
  have hn32 := hz.n32
  obtain ⟨-, ha14, -, hk35, -, hk19⟩ := hE.as.facts
  have hT := tsl_le hz hE.as
  have hT' : (p.a + 1) * p.n ≤ 480 := hT
  have hL := sigLen_eq p
  have hkt : (tt + 1) * tsl p ≤ p.k * tsl p := Nat.mul_le_mul_right _ htt
  have htsl : tsl p = (p.a + 1) * p.n := rfl
  have h2a : 2 ^ p.a ≤ 2 ^ 14 := Nat.pow_le_pow_right (by decide) ha14
  have h14 : (2 : Nat) ^ 14 = 16384 := rfl
  have h19 : (2 : Nat) ^ 19 = 524288 := rfl
  have hka : (tt + 1) * 2 ^ p.a ≤ p.k * 2 ^ p.a := Nat.mul_le_mul_right _ htt
  have C : TC p tt (ixv σ.mem S p.a tt) (tt * tsl p) :=
    ⟨by omega_using [hka, hk19, h19], ixv_lt _ _ _ _, by rw [hL]; rw [Nat.succ_mul] at hkt; exact hkt⟩
  unfold Fors.treeBody
  refine WP.seq (tree0_ok hF htt hI fun v₀ H0 F0 => ?_)
  refine WP.seq (WP.mono (subs_ok hF hv hd name ln C H0) fun w₂ H2 => ?_)
  refine WP.seq (WP.mono (top_ok hF hv hd name ln C htt H2) fun w₃ P => ?_)
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  refine lea_ok (.inl (by omega_using [hT'])) (by omega_using [hT']) fun w₄ o₄ e₄ => wp_mv fun w₅ u₅ =>
    movV_ok (by omega_using [h2a, h14]) fun w₆ o₆ e₆ => wp_add fun w₇ u₇ => wp_addi (imm := 1) (by decide)
    fun w₈ u₈ => wp_subi (imm := p.k) (by omega_using [hk35]) fun w₉ u₉ => WP.block_nil ?_
  have O : Only [.t2, .s6, .s9, .s5, .t0] w₃ w₉ :=
    (((((o₄.trans (upd_only u₅)).trans o₆).trans (upd_only u₇)).trans (upd_only u₈)).trans (upd_only u₉)).mono
      (by simp)
  have hm : w₉.mem = w₃.mem := O.mem
  have h5 : w₈.gpr .s5 = BitVec.ofNat 64 (tt + 1) := by
    rw [u₈.gpr, u₇.other _ (by decide), o₆.get _ (by decide), u₅.other _ (by decide), o₄.get _ (by decide), P.s5,
      BitVec.ofNat_add_ofNat]
  have Pf := P.frame
  refine ⟨by rw [u₉.gpr, h5], ⟨P.base.only O (by decide), by rw [u₉.other _ (by decide), h5], ?_, ?_,
    fun t' ht' q hq => ?_, fun t' ht' r hr => ?_, fun t' ht' => ?_⟩⟩
  · rw [u₉.other _ (by decide), u₈.other _ (by decide), u₇.other _ (by decide), o₆.get _ (by decide), u₅.gpr, e₄,
      P.s6, addr_add, show tt * tsl p + (p.a + 1) * p.n = (tt + 1) * tsl p from (Nat.succ_mul _ _).symm]
  · rw [u₉.other _ (by decide), u₈.other _ (by decide), u₇.gpr, e₆, o₆.get _ (by decide), u₅.other _ (by decide),
      o₄.get _ (by decide), P.s9, BitVec.ofNat_add_ofNat, Nat.succ_mul]
  · rw [hm]
    rcases Nat.lt_succ_iff_lt_or_eq.mp ht' with ht' | rfl
    · have hle : t' * tsl p + q + 1 ≤ tt * tsl p := by
        have := Nat.mul_le_mul_right (tsl p) (show t' + 1 ≤ tt by omega_using [ht'])
        have hT1 : p.n ≤ tsl p := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
        rw [Nat.succ_mul] at this; omega_using [this, hq, hT1]
      rw [byte_frame Pf (sig_sw hE htt (x := t' * tsl p + q) (l := 1) hle),
        byte_frame F0 (fun r hr => by
          simp only [List.mem_singleton] at hr; subst hr
          exact Offset.disjoint SIG (.inl hle) (by have := hE.sig_fit; rw [hL] at this; rw [Nat.succ_mul] at hkt; omega_using [this, hle, hkt])
            (by have := hE.sig_fit; rw [hL] at this; rw [Nat.succ_mul] at hkt; omega_using [this, hkt, htsl]))]
      exact hI.skp t' ht' q hq
    · exact P.skp q hq
  · rw [hm]
    rcases Nat.lt_succ_iff_lt_or_eq.mp ht' with ht' | rfl
    · have hle : t' * tsl p + p.n + r * p.n + p.n ≤ tt * tsl p := by
        have h1 := Nat.mul_le_mul_right (tsl p) (show t' + 1 ≤ tt by omega_using [ht'])
        have h2 := Nat.mul_le_mul_right p.n (show r + 1 ≤ p.a by omega_using [hr])
        rw [Nat.succ_mul] at h1 h2
        have h3 : tsl p = p.a * p.n + p.n := Nat.succ_mul _ _
        omega_using [h1, h2, h3]
      rw [bytesAt_frame Pf (sig_sw hE htt hle) (by omega_using [hn32]),
        bytesAt_frame F0 (fun x hx => by
          simp only [List.mem_singleton] at hx; subst hx
          exact Offset.disjoint SIG (.inl hle) (by have := hE.sig_fit; rw [hL] at this; rw [Nat.succ_mul] at hkt; omega_using [this, hle, hkt])
            (by have := hE.sig_fit; rw [hL] at this; rw [Nat.succ_mul] at hkt; omega_using [this, hkt, htsl])) (by omega_using [hn32])]
      exact hI.auth t' ht' r hr
    · exact P.auth r hr
  · rw [hm]
    rcases Nat.lt_succ_iff_lt_or_eq.mp ht' with ht' | rfl
    · obtain ⟨hrt₁, -⟩ := rootAt_le hz hE.as (show t' < p.k by omega_using [ht', htt])
      rw [bytesAt_frame Pf (root_sw hE htt ht') (by omega_using [hn32]),
        bytesAt_frame F0 (fun x hx => by
          simp only [List.mem_singleton] at hx; subst hx
          exact (hE.dSig (by rw [hL]; rw [Nat.succ_mul] at hkt; omega_using [hkt])
            (by rw [oSigTmp_eq]; rw [laneB_eq, strideB_eq] at hrt₁; omega_using [hrt₁])).symm) (by omega_using [hn32])]
      exact hI.roots t' ht'
    · exact P.root

/-- The loop of trees' invariant at the measure `m` (the passes left). -/
abbrev TI (hE : Entry p σ S SIG kp pkSeed a16 skSeed) (t₀ : State) (m : Nat) (w : State) : Prop :=
  ∃ tt, tt + m = p.k ∧ 0 < m ∧ TL hE t₀ tt w

/-- A pass of the loop of trees. -/
theorem trees_step (hF : Front p σ S SIG kp t₀) {t4 : Prog isa}
    (hv : Verified RISCV64.target t4 (thash4Contract (famOf p) 4 p.n)) (hd : sdepth t4 ≤ t4Stack) (name ln : String) :
    ∀ m w, TI hE t₀ m w → WP isa (Fors.treeBody ⟨p.n, p.len⟩ p.a p.k name ln t4) w fun w' =>
      isa.eval (.nonzero .t0) w' = some (!decide (m = 1)) ∧
      ((!decide (m = 1)) = false → TL hE t₀ p.k w') ∧
      ((!decide (m = 1)) = true → m - 1 < m ∧ TI hE t₀ (m - 1) w') := by
  obtain ⟨-, -, -, hk35, -, -⟩ := hE.as.facts
  intro m w ⟨tt, ht, hm, hI⟩
  refine WP.mono (tree_ok hF hv hd name ln (by omega_using [ht, hm]) hI) fun w' ⟨h0, hI'⟩ => ?_
  have ev := Levels.eval_nz h0 (by omega_using [ht, hk35]) (by omega_using [hk35])
  rw [show decide (tt + 1 = p.k) = decide (m = 1) from
    decide_eq_decide.mpr ⟨fun h => by omega_using [h, ht], fun h => by omega_using [h, ht]⟩] at ev
  refine ⟨ev, fun hc => ?_, fun hc => ?_⟩
  · have : m = 1 := by simpa using hc
    rwa [show p.k = tt + 1 by omega_using [this, ht]]
  · have : m ≠ 1 := by simpa using hc
    exact ⟨by omega_using [hm], tt + 1, by omega_using [ht, hm, this], by omega_using [hm, this], hI'⟩

/-- The loop of the `k` trees. -/
theorem trees_ok (hF : Front p σ S SIG kp t₀) {t4 : Prog isa}
    (hv : Verified RISCV64.target t4 (thash4Contract (famOf p) 4 p.n)) (hd : sdepth t4 ≤ t4Stack) (name ln : String)
    (hI : TL hE t₀ 0 t₀) :
    WP isa (.loop (Fors.treeBody ⟨p.n, p.len⟩ p.a p.k name ln t4) (.nonzero .t0)) t₀ (TL hE t₀ p.k) := by
  obtain ⟨-, -, hk1, -, -, -⟩ := hE.as.facts
  exact wpLoop (I := TI hE t₀) (fun m => !decide (m = 1)) (fun m => m - 1) (trees_step hF hv hd name ln) p.k
    ⟨0, by omega_using [], by omega_using [hk1], hI⟩

end

end VG.Proof.SlhDsa.RISCV64.ForsSign
