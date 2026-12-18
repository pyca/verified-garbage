module

-- separate module: the correctness of `xmssTree`, rebuilt without its constant-time proof's taint checks

public import VerifiedGarbage.Proof.SlhDsa.PPC64LE.XmssLeaves
import VerifiedGarbage.Proof.SlhDsa.Lemmas
import VerifiedGarbage.Proof.Framework.Omega

/-!
# SLH-DSA on PPC64LE: `xmssTree`, the whole function

After the leaves (`XmssLeaves.lean`): the authentication path zeroed and
`levels`'s parameters set (`hblock_ok`), the call of `levels` on the
`2^h′` leaves (`heights_ok`), the root copied to `oMsg`, the return address
and the callee-saved registers restored (`xmss_wp`), and so
`xmssContract`'s postcondition (`xmss_correct`), as on AArch64
(`Proof/SlhDsa/AArch64/XmssMain.lean`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.PPC64LE.Xmss

open VG VG.PPC64LE
open VG.Proof.X25519.PPC64LE (Upd Mupd Rest wp_addi wp_li)
open VG.Proof.SlhDsa.PPC64LE.Blocks (wp_mov wp_std copyWords_ok)
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.PPC64LE (Layout)
open VG.Impl.SlhDsa.PPC64LE.Thash4 (mov)
open VG.Proof.SlhDsa.PPC64LE.TreeBase
open VG.Proof.SlhDsa.X86_64.XmssTree (leaf upNodes_xmss pick_xmss xorB_zero)

variable {p : Params}

/-! ## The heights block -/

/-- The heights block, as `heights` has it. -/
abbrev hbList (n len hp : Nat) : Prog isa :=
  .seq (.block ([.addi .r10 .r21 (len * n)] : List Instr))
    (.seq (Impl.SlhDsa.PPC64LE.zeroLoop .r10 (hp * n / 8)) (.block (
      Impl.SlhDsa.PPC64LE.Tree.setParams (.imm 0) (.imm 0) (.imm 2) (.imm 0) ++
      ([mov .r3 .r19] : List Instr) ++ Impl.SlhDsa.PPC64LE.lea .r4 .r19 Layout.oN ++
      Impl.SlhDsa.PPC64LE.movV .r5 (2 ^ hp) ++ ([.li .r6 0, mov .r7 .r10, mov .r8 .r20] : List Instr))))

abbrev hbCode (p : Params) : Prog isa := hbList p.n p.len p.hp

/-- The registers the heights block writes. -/
abbrev hbRegs : List Reg := [.r3, .r4, .r5, .r6, .r7, .r8, .r9, .r10]

/-- After the heights block, before the call of `levels`. -/
structure HB (p : Params) (u v : State) (S AU : Addr) : Prop where
  r3 : v.gpr .r3 = S
  r4 : v.gpr .r4 = at' S Layout.oN
  r5 : v.gpr .r5 = BitVec.ofNat 64 (2 ^ p.hp)
  r6 : v.gpr .r6 = 0
  r7 : v.gpr .r7 = AU
  r8 : v.gpr .r8 = u.gpr .r20
  keep : Keep hbRegs u v
  zero : bytesAt v.mem AU (p.hp * p.n) = List.replicate (p.hp * p.n) 0
  vars : ∀ i < 4, varAt v.mem S 3 i = if i = 2 then 2 else 0
  frame : Frame [⟨AU, p.hp * p.n⟩, ⟨at' S (Layout.oVar 3 0), 32⟩] u.mem v.mem

theorem var_eq (i : Nat) : Layout.oVar 3 i = 1496 + 8 * i := rfl

theorem readW_write_other (m : Mem) {a b : Addr} (v : BitVec 64) (h : Mem.Sep a 8 b 8) :
    (m.writeW b v).readW a 64 = m.readW a 64 :=
  Mem.readW_writeW_sep h (by decide)

/-- The heights block: the authentication path zeroed, `levels`'s parameters
and arguments. -/
theorem hblock_ok (hz : Sz p) (hhp1 : 1 ≤ p.hp) (hhp9 : p.hp ≤ 9) {u : State} {S sig : Addr}
    (h19 : u.gpr .r19 = S) (h21 : u.gpr .r21 = sig) (hwS : (⟨S, 65536⟩ : Region) ∈ u.wr)
    (hws : (⟨sig, p.xmssSigLen⟩ : Region) ∈ u.wr) (hf : sig.toNat + p.xmssSigLen ≤ 2 ^ 64)
    (hAd : Region.Disjoint ⟨sig, p.xmssSigLen⟩ ⟨S, Layout.oSigTmp⟩) {Q : State → Prop}
    (k : ∀ v, HB p u v S (sig + BitVec.ofNat 64 (p.len * p.n)) → Q v) :
    WP isa (hbCode p) u Q := by
  have hn32 := hz.n32
  have hn8 := hz.n8
  have hln : p.len * p.n ≤ 2144 := by rw [hz.len]; rcases hz.nv with e | e | e <;> rw [e] <;> decide
  have h512 := pow_le512 hhp9
  have hpn : p.hp * p.n ≤ 288 := Nat.mul_le_mul hhp9 hn32
  have hw8 : 8 * (p.hp * p.n / 8) = p.hp * p.n := by
    have : p.hp * p.n % 8 = 0 := by rw [Nat.mul_mod, hn8, Nat.mul_zero]
    omega
  obtain ⟨AU, hAU⟩ : ∃ AU, AU = sig + BitVec.ofNat 64 (p.len * p.n) := ⟨_, rfl⟩
  rw [← hAU] at k
  have hSL := xmssSigLen_eq (p := p)
  have hpn16 : 16 ≤ p.hp * p.n := Nat.mul_le_mul hhp1 hz.n16
  rw [hbCode, hbList]
  refine WP.seq (wp_addi (by decide) (by omega) fun t₁ o₁ => WP.block_nil ?_)
  have h10 : t₁.gpr .r10 = AU := by rw [o₁.gpr, h21, hAU]
  refine WP.seq (WP.mono (zeroLoop_ok (t := .r10) ⟨by decide, by decide, by decide⟩ (by omega) (by omega) (by
      rw [o₁.wr, h10, hw8]
      refine ⟨_, hws, ?_⟩
      rw [hAU]
      exact Offset.contains_base sig (by rw [hSL]) (by omega))) fun t₂ ⟨k₂, f₂, z₂⟩ => ?_)
  rw [h10, hw8] at f₂ z₂
  generalize hMV : Impl.SlhDsa.PPC64LE.movV .r5 (2 ^ p.hp) = MV
  generalize hLE : Impl.SlhDsa.PPC64LE.lea .r4 .r19 Layout.oN = LE
  have h19₂ : t₂.gpr .r19 = S := by rw [k₂.gpr .r19 (by decide), o₁.other .r19 (by decide), h19]
  have hwS₂ : (⟨S, 65536⟩ : Region) ∈ t₂.wr := by rw [k₂.wr, o₁.wr]; exact hwS
  -- `setParams`
  simp only [Impl.SlhDsa.PPC64LE.Tree.setParams, Impl.SlhDsa.PPC64LE.Tree.Src.mov, Impl.SlhDsa.PPC64LE.Tree.var,
    List.append_assoc, List.cons_append, List.nil_append]
  refine movV_ok (by decide) fun t₃ o₃ e₃ => wp_std (a := at' S (Layout.oVar 3 0)) (by decide) (by decide)
    (by rw [o₃.get .r19 (by decide), h19₂]) (by rw [o₃.wr]; exact in_scr hwS₂ (by rw [var_eq]; omega)) fun t₄ m₄ => ?_
  refine movV_ok (by decide) fun t₅ o₅ e₅ => wp_std (a := at' S (Layout.oVar 3 1)) (by decide) (by decide)
    (by rw [o₅.get .r19 (by decide), m₄.gpr, o₃.get .r19 (by decide), h19₂])
    (by rw [o₅.wr, m₄.wr, o₃.wr]; exact in_scr hwS₂ (by rw [var_eq]; omega)) fun t₆ m₆ => ?_
  refine movV_ok (by decide) fun t₇ o₇ e₇ => wp_std (a := at' S (Layout.oVar 3 2)) (by decide) (by decide)
    (by rw [o₇.get .r19 (by decide), m₆.gpr, o₅.get .r19 (by decide), m₄.gpr, o₃.get .r19 (by decide), h19₂])
    (by rw [o₇.wr, m₆.wr, o₅.wr, m₄.wr, o₃.wr]; exact in_scr hwS₂ (by rw [var_eq]; omega)) fun t₈ m₈ => ?_
  refine movV_ok (by decide) fun t₉ o₉ e₉ => wp_std (a := at' S (Layout.oVar 3 3)) (by decide) (by decide)
    (by rw [o₉.get .r19 (by decide), m₈.gpr, o₇.get .r19 (by decide), m₆.gpr, o₅.get .r19 (by decide), m₄.gpr,
      o₃.get .r19 (by decide), h19₂])
    (by rw [o₉.wr, m₈.wr, o₇.wr, m₆.wr, o₅.wr, m₄.wr, o₃.wr]; exact in_scr hwS₂ (by rw [var_eq]; omega))
    fun t₁₀ m₁₀ => ?_
  have K₁₀ : Keep [.r9] t₂ t₁₀ :=
    Rest.trans (Rest.trans (Rest.trans (Rest.trans (Rest.trans (Rest.trans (Rest.trans o₃.keep (m₄.rest _))
      o₅.keep) (m₆.rest _)) o₇.keep) (m₈.rest _)) o₉.keep) (m₁₀.rest _)
  have hm₁₀ : t₁₀.mem = (((t₂.mem.writeW (at' S (Layout.oVar 3 0)) (BitVec.ofNat 64 0)).writeW
      (at' S (Layout.oVar 3 1)) (BitVec.ofNat 64 0)).writeW (at' S (Layout.oVar 3 2)) (BitVec.ofNat 64 2)).writeW
      (at' S (Layout.oVar 3 3)) (BitVec.ofNat 64 0) := by
    rw [m₁₀.mem, e₉, o₉.mem, m₈.mem, e₇, o₇.mem, m₆.mem, e₅, o₅.mem, m₄.mem, e₃, o₃.mem]
  have hc : ∀ i < 4, (⟨at' S (Layout.oVar 3 0), 32⟩ : Region).Contains (at' S (Layout.oVar 3 i)) (64 / 8) :=
    fun i hi => Offset.contains S (by rw [var_eq, var_eq]; omega) (by rw [var_eq, var_eq]; omega) (by rw [var_eq]; omega)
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
  refine wp_li (by decide) fun t₁₄ o₁₄ => wp_mov (by decide) fun t₁₅ o₁₅ =>
    wp_mov (by decide) fun t₁₆ o₁₆ => WP.block_nil (k t₁₆ ?_)
  have O : Only [.r3, .r4, .r5, .r6, .r7, .r8] t₁₀ t₁₆ :=
    (((((Only.ofUpd o₁₁).mono (by decide)).trans (o₁₂.mono (by decide))).trans (o₁₃.mono (by decide))).trans
      (((Only.ofUpd o₁₄).mono (by decide)).trans (((Only.ofUpd o₁₅).mono (by decide)).trans
        ((Only.ofUpd o₁₆).mono (by decide)))))
  have g10 : t₁₀.gpr .r10 = AU := by rw [K₁₀.gpr .r10 (by decide), k₂.gpr .r10 (by decide), h10]
  have g19 : t₁₀.gpr .r19 = S := by rw [K₁₀.gpr .r19 (by decide), h19₂]
  have hsep : ∀ i j, i < 4 → j < 4 → i ≠ j → Mem.Sep (at' S (Layout.oVar 3 i)) 8 (at' S (Layout.oVar 3 j)) 8 :=
    fun i j hi hj hij => Offset.sep S (by rw [var_eq, var_eq]; omega) (by rw [var_eq]; omega) (by rw [var_eq]; omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun i hi => ?_, ?_⟩
  · rw [o₁₆.other _ (by decide), o₁₅.other _ (by decide), o₁₄.other _ (by decide), o₁₃.get .r3 (by decide),
      o₁₂.get .r3 (by decide), o₁₁.gpr, g19]
  · rw [o₁₆.other _ (by decide), o₁₅.other _ (by decide), o₁₄.other _ (by decide), o₁₃.get .r4 (by decide), e₁₂,
      o₁₁.other _ (by decide), g19]
  · rw [o₁₆.other _ (by decide), o₁₅.other _ (by decide), o₁₄.other _ (by decide), e₁₃]
  · rw [o₁₆.other _ (by decide), o₁₅.other _ (by decide), o₁₄.gpr]; rfl
  · rw [o₁₆.other _ (by decide), o₁₅.gpr, o₁₄.other _ (by decide), o₁₃.get .r10 (by decide),
      o₁₂.get .r10 (by decide), o₁₁.other _ (by decide), g10]
  · rw [o₁₆.gpr, o₁₅.other _ (by decide), o₁₄.other _ (by decide), o₁₃.get .r20 (by decide),
      o₁₂.get .r20 (by decide), o₁₁.other _ (by decide), K₁₀.gpr .r20 (by decide), k₂.gpr .r20 (by decide),
      o₁.other _ (by decide)]
  · exact Rest.trans (Rest.trans (o₁.rest (show Reg.r10 ∈ hbRegs by decide)) (Rest.mono k₂ (by decide)))
      (Rest.trans (Rest.mono K₁₀ (by decide)) (Rest.mono O.keep (by decide)))
  · rw [O.mem, bytesAt_frame hfw (fun r hr => ?_) (by omega), z₂]
    simp only [List.mem_singleton] at hr; subst hr
    rw [hAU]
    exact (hAd.sub_left (Offset.sub_base sig (by rw [hSL]))).sub_right
      (Offset.sub_base S (by rw [var_eq, show Layout.oSigTmp = 30224 from rfl]; omega))
  · simp only [varAt]
    rw [O.mem, hm₁₀]
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl
    · rw [readW_write_other _ _ (hsep 0 3 (by decide) (by decide) (by decide)),
        readW_write_other _ _ (hsep 0 2 (by decide) (by decide) (by decide)),
        readW_write_other _ _ (hsep 0 1 (by decide) (by decide) (by decide)), Mem.readW_writeW_self64]; rfl
    · rw [readW_write_other _ _ (hsep 1 3 (by decide) (by decide) (by decide)),
        readW_write_other _ _ (hsep 1 2 (by decide) (by decide) (by decide)), Mem.readW_writeW_self64]; rfl
    · rw [readW_write_other _ _ (hsep 2 3 (by decide) (by decide) (by decide)), Mem.readW_writeW_self64]; rfl
    · rw [Mem.readW_writeW_self64]; rfl
  · rw [O.mem]
    have f₁ : Frame [⟨AU, p.hp * p.n⟩, ⟨at' S (Layout.oVar 3 0), 32⟩] u.mem t₂.mem := by
      rw [← o₁.mem]; exact f₂.mono fun r hr => by simp at hr ⊢; simp [hr]
    exact f₁.trans (hfw.mono fun r hr => by simp at hr ⊢; simp [hr])

theorem bytesAt_app (m : Mem) (a : Addr) (x y : Nat) :
    bytesAt m a (x + y) = bytesAt m a x ++ bytesAt m (a + BitVec.ofNat 64 x) y := by
  simp only [bytesAt, List.range_add, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp, BitVec.add_assoc, BitVec.ofNat_add]

/-- `levels`'s precondition at a call from `v`: the `2^h′` leaves at `oN`,
the authentication path at `AU`. -/
theorem levels_pre (hz : Sz p) (hhp : 1 ≤ p.hp) (hhp9 : p.hp ≤ 9) {σ u v : State} {S sig AU : Addr}
    (hR : Regions σ S [] ⟨sig, p.xmssSigLen⟩) (hAU : AU = sig + BitVec.ofNat 64 (p.len * p.n))
    (hv : HB p u v S AU) (h8 : (v.gpr .r8).toNat < 2 ^ 32) (hwr : v.wr = σ.wr) (hsp : v.sp = σ.sp)
    {pk a : List Byte} (he : Env p v.mem S pk a) :
    (levelsContract p).pre (v.callEntry.withRegions [] [⟨S, scratchLen⟩, ⟨AU, p.hp * p.n⟩]) ∧
      Covers ([] ++ [⟨S, scratchLen⟩, ⟨AU, p.hp * p.n⟩]) (v.rd ++ v.wr) ∧
      Covers [⟨S, scratchLen⟩, ⟨AU, p.hp * p.n⟩] v.wr := by
  have hn32 := hz.n32
  have h512 := pow_le512 hhp9
  have hSL := xmssSigLen_eq (p := p)
  have h2h : (BitVec.ofNat 64 (2 ^ p.hp)).toNat = 2 ^ p.hp := by rw [BitVec.toNat_ofNat]; omega
  have hlog : heightsOf (v.callEntry.withRegions [] [⟨S, scratchLen⟩, ⟨AU, p.hp * p.n⟩]) = p.hp := by
    simp only [heightsOf]; rw [ce_gpr _ _ _ (by decide), hv.r5, h2h, Nat.log2_two_pow]
  have hsub : Region.Sub ⟨AU, p.hp * p.n⟩ ⟨sig, p.xmssSigLen⟩ := by
    rw [hAU]; exact Offset.sub_base sig (by rw [hSL])
  have hvm : ∀ i < 4, varAt (v.callEntry.withRegions [] [⟨S, scratchLen⟩, ⟨AU, p.hp * p.n⟩]).mem S 3 i =
      varAt v.mem S 3 i := fun i _ => rfl
  refine ⟨⟨?_, ⟨pk, a, ?_⟩, by rw [ce_gpr _ _ _ (by decide), ce_gpr _ _ _ (by decide), hv.r3, hv.r4],
    by rw [hlog]; exact hhp, by rw [hlog, ce_gpr _ _ _ (by decide), hv.r6]; simp; omega,
    by rw [hlog, ce_gpr _ _ _ (by decide), hv.r5, h2h],
    by rw [ce_gpr _ _ _ (by decide), hv.r5, h2h, show Layout.nodeSlots = 520 from rfl]
       have := Nat.mul_le_mul (show 2 ^ p.hp + 8 ≤ 520 by omega) hn32; omega,
    by rw [ce_gpr _ _ _ (by decide)]; exact h8, ?_, ?_, ?_, ?_⟩,
    covers_call hR hwr (d := p.len * p.n) hAU (by rw [hSL])⟩
  · rw [ce_gpr _ _ _ (by decide), ce_gpr _ _ _ (by decide), hv.r3, hv.r7, hlog]
    exact regions_call hR hsub (by
      have := hR.out_fit
      simp only at this ⊢
      rw [hAU, BitVec.toNat_add, BitVec.toNat_ofNat]; rw [hSL] at this
      have : sig.toNat + p.len * p.n < 2 ^ 64 := by
        have h16 : 1 ≤ p.hp * p.n := Nat.mul_pos hhp (by have := hz.n16; omega)
        omega
      rw [Nat.mod_eq_of_lt (by omega : p.len * p.n < 2 ^ 64), Nat.mod_eq_of_lt this]; omega) hsp
  · rw [ce_gpr _ _ _ (by decide), hv.r3, State.withRegions_mem, State.callEntry_mem]; exact he
  all_goals rw [ce_gpr _ _ _ (by decide), hv.r3, hvm _ (by decide), hv.vars _ (by decide)]; decide

/-- After the heights. -/
structure HPost (p : Params) (σ : State) (S sig : Addr) (pk a sk M : List Byte) (w : State) : Prop where
  r19 : w.gpr .r19 = S
  kept : ∀ r ∈ kept, w.gpr r = σ.gpr r
  sp : w.sp = σ.sp
  rd : w.rd = σ.rd
  wr : w.wr = σ.wr
  env : Env p w.mem S pk a
  saved : Saved1 σ S w.mem
  root : bytesAt w.mem (at' S Layout.oN) p.n = xmssNode p sk 0 p.hp pk (treeAdrs a)
  xsig : (σ.gpr .r4).toNat < 2 ^ p.hp →
    bytesAt w.mem sig p.xmssSigLen = xmssSign p M sk (σ.gpr .r4).toNat pk (treeAdrs a)
  frame : Frame (changes p S ++ [⟨sig, p.xmssSigLen⟩, below σ.sp t4Stack]) σ.mem w.mem

/-- The code of the heights. -/
abbrev heightsCode (p : Params) (T : Thash4Impl p.family p.n) (t4name ln : String) : Prog isa :=
  Impl.SlhDsa.PPC64LE.Xmss.heights ⟨p.n, p.len⟩ p.hp t4name ln T.code

/-- The heights: the call of `levels` on the leaves. -/
theorem heights_ok (hz : Sz p) (T : Thash4Impl p.family p.n) (t4name ln : String) (hC : Callees p T t4name)
    (hhp : 2 ≤ p.hp) (hhp9 : p.hp ≤ 9) {σ : State} {S sig : Addr} {pk a sk M : List Byte}
    (hR : Regions σ S [] ⟨sig, p.xmssSigLen⟩) (hidx : (σ.gpr .r4).toNat < 2 ^ 32)
    {u : State} (hI : LInv p σ S sig pk a sk M (2 ^ (p.hp - 2)) u) :
    WP isa (heightsCode p T t4name ln) u (HPost p σ S sig pk a sk M) := by
  have hn32 := hz.n32
  have hln : p.len * p.n ≤ 2144 := by rw [hz.len]; rcases hz.nv with e | e | e <;> rw [e] <;> decide
  have h512 := pow_le512 hhp9
  have h4 := pow_hp hhp
  have ha : a.length = 16 := env_a16 hI.env
  have eN : Layout.oN = 12560 := rfl
  have eT : Layout.oSigTmp = 30224 := rfl
  have hwS := regions_scr hR
  have hws := regions_out hR
  have hsigd : Region.Disjoint ⟨sig, p.xmssSigLen⟩ ⟨S, Layout.oSigTmp⟩ := hR.out_scr
  have hSL := xmssSigLen_eq (p := p)
  have hpn : p.hp * p.n ≤ 288 := Nat.mul_le_mul hhp9 hn32
  have hcap : (2 ^ p.hp + 8) * p.n ≤ 16640 := by
    have := Nat.mul_le_mul (show 2 ^ p.hp + 8 ≤ 520 by omega) hn32; omega
  obtain ⟨AU, hAU⟩ : ∃ AU, AU = sig + BitVec.ofNat 64 (p.len * p.n) := ⟨_, rfl⟩
  unfold heightsCode Impl.SlhDsa.PPC64LE.Xmss.heights
  refine WP.seq (hblock_ok hz (by omega) hhp9 hI.r19 hI.r21 (by rw [hI.wr]; exact hwS) (by rw [hI.wr]; exact hws) hR.out_fit
    hsigd fun v hv => ?_)
  rw [← hAU] at hv
  have hvfr : ∀ {o l : Nat}, o + l ≤ Layout.oVar 3 0 ∨ Layout.oVar 3 0 + 32 ≤ o → o + l ≤ Layout.oSigTmp →
      ∀ r ∈ [(⟨AU, p.hp * p.n⟩ : Region), ⟨at' S (Layout.oVar 3 0), 32⟩], Region.Disjoint ⟨at' S o, l⟩ r := by
    intro o l h₁ h₂ r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · rw [hAU]
      exact ((hsigd.sub_left (Offset.sub_base sig (by rw [hSL]))).sub_right (Offset.sub_base S h₂)).symm
    · exact disj_scr S h₁ (by rw [eT] at h₂; omega) (by rw [var_eq]; omega)
  have hvenv : Env p v.mem S pk a := env_frame hn32 hI.env hv.frame fun h₁ h₂ =>
    hvfr (by rw [var_eq]; simp only [tabOff] at h₁; omega) (by rw [eT]; simp only [Layout.oN] at h₂; omega)
  have h8 : v.gpr .r8 = σ.gpr .r4 := by rw [hv.r8, hI.r20]
  have hvsp : v.sp = σ.sp := by rw [hv.keep.sp, hI.sp]
  obtain ⟨hpre, hc, hw⟩ := levels_pre hz (by omega) hhp9 hR hAU hv (by rw [h8]; exact hidx)
    (by rw [hv.keep.wr, hI.wr]) hvsp hvenv
  refine WP.call hC.levels.1 hpre hc hw (fun s' h₁ h₂ h₃ _ h₅ _ hpost => ?_) hC.levelsF
  -- what the call did
  have E3 : (v.callEntry.withRegions [] [⟨S, scratchLen⟩, ⟨AU, p.hp * p.n⟩]).gpr .r3 = S := by
    rw [ce_gpr _ _ _ (by decide), hv.r3]
  have E4 : (v.callEntry.withRegions [] [⟨S, scratchLen⟩, ⟨AU, p.hp * p.n⟩]).gpr .r4 = at' S Layout.oN := by
    rw [ce_gpr _ _ _ (by decide), hv.r4]
  have h2h : (BitVec.ofNat 64 (2 ^ p.hp)).toNat = 2 ^ p.hp := by rw [BitVec.toNat_ofNat]; omega
  have E5 : ((v.callEntry.withRegions [] [⟨S, scratchLen⟩, ⟨AU, p.hp * p.n⟩]).gpr .r5).toNat = 2 ^ p.hp := by
    rw [ce_gpr _ _ _ (by decide), hv.r5, h2h]
  have E6 : ((v.callEntry.withRegions [] [⟨S, scratchLen⟩, ⟨AU, p.hp * p.n⟩]).gpr .r6).toNat = 0 := by
    rw [ce_gpr _ _ _ (by decide), hv.r6]; rfl
  have E7 : (v.callEntry.withRegions [] [⟨S, scratchLen⟩, ⟨AU, p.hp * p.n⟩]).gpr .r7 = AU := by
    rw [ce_gpr _ _ _ (by decide), hv.r7]
  have E8 : ((v.callEntry.withRegions [] [⟨S, scratchLen⟩, ⟨AU, p.hp * p.n⟩]).gpr .r8).toNat = (σ.gpr .r4).toNat := by
    rw [ce_gpr _ _ _ (by decide), h8]
  have hlog : heightsOf (v.callEntry.withRegions [] [⟨S, scratchLen⟩, ⟨AU, p.hp * p.n⟩]) = p.hp := by
    simp only [heightsOf]; rw [E5, Nat.log2_two_pow]
  have hV0 : (varAt v.mem S 3 0).toNat = 0 := by rw [hv.vars 0 (by decide)]; rfl
  have hV1 : (varAt v.mem S 3 1).toNat = 0 := by rw [hv.vars 1 (by decide)]; rfl
  have hV2 : (varAt v.mem S 3 2).toNat = TREE := by rw [hv.vars 2 (by decide)]; rfl
  have hV3 : (varAt v.mem S 3 3).toNat = 0 := by rw [hv.vars 3 (by decide)]; rfl
  simp only [levelsContract, E3, E4, E5, E6, E7, E8, hlog, State.withRegions_mem, State.callEntry_mem,
    hV0, hV1, hV2, hV3, State.withRegions_sp, State.callEntry_sp, hvsp] at hpost
  obtain ⟨env₂, root₂, auth₂, fr₂⟩ := hpost pk a hvenv
  -- the regions, and what each frame keeps
  have hAUs : Region.Sub ⟨AU, p.hp * p.n⟩ ⟨sig, p.xmssSigLen⟩ := by rw [hAU]; exact Offset.sub_base sig (by rw [hSL])
  have hW0 : Region.Sub ⟨sig, p.len * p.n⟩ ⟨sig, p.xmssSigLen⟩ := Region.sub_prefix (by omega)
  have hWA : Region.Disjoint ⟨sig, p.len * p.n⟩ ⟨AU, p.hp * p.n⟩ := by
    have h := Offset.disjoint sig (d := 0) (n := p.len * p.n) (e := p.len * p.n) (k := p.hp * p.n) (.inl (by omega))
      (by have := hR.out_fit; simp only at this; omega) (by have := hR.out_fit; simp only at this; omega)
    rwa [← scr0 sig, ← hAU] at h
  have FU : Frame (levelsChanges p S (at' S Layout.oN) (2 ^ p.hp) ++
      [⟨AU, p.hp * p.n⟩, ⟨at' S (Layout.oVar 3 0), 32⟩, below σ.sp t4Stack]) u.mem s'.mem := by
    refine (hv.frame.sub fun r hr => ?_).trans (fr₂.sub fun r hr => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> exact ⟨_, by simp, fun _ h => h⟩
    · rcases List.mem_append.mp hr with hr | hr
      · exact ⟨r, List.mem_append_left _ hr, fun _ h => h⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl <;> exact ⟨_, by simp, fun _ h => h⟩
  -- the parts of `scratch` the heights keep
  have hkeep : ∀ {o l : Nat}, 1008 ≤ o → o + l ≤ Layout.oVar 3 0 - 88 →
      ∀ r ∈ levelsChanges p S (at' S Layout.oN) (2 ^ p.hp) ++ [⟨AU, p.hp * p.n⟩, ⟨at' S (Layout.oVar 3 0), 32⟩,
        below σ.sp t4Stack], Region.Disjoint ⟨at' S o, l⟩ r := by
    intro o l h₁ h₂ r hr
    rw [var_eq] at h₂
    simp only [levelsChanges, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil,
      or_false] at hr
    rcases hr with (⟨k, hk, rfl⟩ | (rfl | rfl | rfl)) | (rfl | rfl | rfl)
    · exact disj_scr S (by rw [laneA_eq]; omega) (by omega) (by rw [laneA_eq]; omega)
    · have h : Region.Disjoint ⟨at' S o, l⟩ ⟨at' S 0, workUsed⟩ :=
        disj_scr S (by simp only [workUsed]; omega) (by omega) (by simp only [workUsed]; omega)
      rwa [show at' S 0 = S from (scr0 S).symm] at h
    · exact disj_scr S (by simp only [Layout.oFrame, Layout.oVars, Layout.frameLen]; omega) (by omega)
        (by simp only [Layout.oFrame, Layout.oVars, Layout.frameLen]; omega)
    · exact disj_scr S (by rw [eN]; omega) (by omega) (by rw [eN]; omega)
    · rw [hAU]
      exact ((hsigd.sub_left (Offset.sub_base sig (by rw [hSL]))).sub_right (Offset.sub_base S (by rw [eT]; omega))).symm
    · exact disj_scr S (by rw [var_eq]; omega) (by omega) (by rw [var_eq]; omega)
    · exact (hR.stk_scr.sub_right (Offset.sub_base S (by simp only [scratchLen]; omega))).symm
  -- the WOTS⁺ signature, outside what the heights change
  have hsigK : bytesAt s'.mem sig (p.len * p.n) = bytesAt u.mem sig (p.len * p.n) := by
    refine bytesAt_frame FU (fun r hr => ?_) (by omega)
    simp only [levelsChanges, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil,
      or_false] at hr
    have hlow : ∀ {o l : Nat}, o + l ≤ Layout.oSigTmp → Region.Disjoint ⟨sig, p.len * p.n⟩ ⟨at' S o, l⟩ :=
      fun h => (hsigd.sub_left hW0).sub_right (Offset.sub_base S h)
    rcases hr with (⟨k, hk, rfl⟩ | (rfl | rfl | rfl)) | (rfl | rfl | rfl)
    · exact hlow (by rw [laneA_eq, eT]; omega)
    · have h := hlow (o := 0) (l := workUsed) (by rw [eT]; simp only [workUsed]; omega)
      rwa [show at' S 0 = S from (scr0 S).symm] at h
    · exact hlow (by rw [eT]; simp only [Layout.oFrame, Layout.oVars, Layout.frameLen]; omega)
    · exact hlow (by rw [eT, eN]; omega)
    · exact hWA
    · exact hlow (by rw [eT, var_eq]; omega)
    · exact (hR.stk_out.sub_right hW0).symm
  -- the leaves, as `levels` read them
  have hL : nodesAt p v.mem (at' S Layout.oN) (2 ^ p.hp) =
      (List.range (2 ^ p.hp)).map fun j => xmssNode p sk j 0 pk (treeAdrs a) := by
    simp only [nodesAt]
    refine List.map_congr_left fun i hi => ?_
    have hi' := List.mem_range.mp hi
    have hin : (i + 1) * p.n ≤ 16384 := by have := Nat.mul_le_mul (show i + 1 ≤ 512 by omega) hn32; omega
    rw [at_add, bytesAt_frame hv.frame (hvfr (by rw [var_eq, eN]; omega)
      (by rw [eT, eN]; rw [Nat.add_mul, Nat.one_mul] at hin; omega)) (by omega)]
    exact hI.nodes i (by omega)
  have hup : ∀ r ≤ p.hp, upNodes p pk a TREE 0 0 0 (nodesAt p v.mem (at' S Layout.oN) (2 ^ p.hp)) r =
      (List.range (2 ^ (p.hp - r))).map fun j => xmssNode p sk j (0 + r) pk (treeAdrs a) := fun r hr => by
    rw [hL, show (List.range (2 ^ p.hp)).map (fun j => xmssNode p sk j 0 pk (treeAdrs a)) =
      (List.range (2 ^ (p.hp - r + r))).map (fun j => xmssNode p sk j 0 pk (treeAdrs a)) by
        rw [Nat.sub_add_cancel hr], upNodes_xmss ha sk pk r 0 (p.hp - r)]
  have hcs : ∀ r ∈ preserved, s'.gpr r = u.gpr r := fun r hr => by
    rw [h₅ r hr, hv.keep.gpr r (by revert r; decide)]
  have hsub : ∀ r ∈ levelsChanges p S (at' S Layout.oN) (2 ^ p.hp) ++ [⟨AU, p.hp * p.n⟩, ⟨at' S (Layout.oVar 3 0), 32⟩,
      below σ.sp t4Stack], ∃ R ∈ changes p S ++ [⟨sig, p.xmssSigLen⟩, below σ.sp t4Stack], Region.Sub r R := by
    intro r hr
    simp only [levelsChanges, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil,
      or_false] at hr
    rcases hr with (⟨k, hk, rfl⟩ | (rfl | rfl | rfl)) | (rfl | rfl | rfl)
    · refine ⟨⟨at' S (Layout.laneA k + p.n + 16), Layout.strideA - p.n - 16⟩, ?_, Region.sub_prefix (by
        simp only [Layout.strideA]; omega)⟩
      simp only [changes, laneTails, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons]
      exact .inl (.inl (.inr ⟨k, hk, .inl rfl⟩))
    · exact ⟨_, by simp [changes], fun _ h => h⟩
    · exact ⟨⟨at' S Layout.oVars, 4 * Layout.frameLen⟩, by simp [changes],
        Offset.sub S (by simp [Layout.oFrame]) (by simp [Layout.oFrame, Layout.oVars, Layout.frameLen])⟩
    · exact ⟨⟨at' S Layout.oN, 32 * Layout.nodeSlots⟩, by simp [changes], Region.sub_prefix (by
        rw [show Layout.nodeSlots = 520 from rfl]; omega)⟩
    · exact ⟨⟨sig, p.xmssSigLen⟩, by simp, hAUs⟩
    · exact ⟨⟨at' S Layout.oVars, 4 * Layout.frameLen⟩, by simp [changes],
        Offset.sub S (by rw [var_eq]; simp [Layout.oVars]) (by rw [var_eq]; simp [Layout.oVars, Layout.frameLen])⟩
    · exact ⟨_, by simp, fun _ h => h⟩
  refine ⟨by rw [hcs _ (by decide), hI.r19], fun r hr => by rw [hcs r (kept_pres r hr), hI.kept r hr],
    by rw [h₃, hv.keep.sp, hI.sp], by rw [h₁, hv.keep.rd, hI.rd], by rw [h₂, hv.keep.wr, hI.wr],
    env₂, saved_keep hI.saved FU fun r hr => hkeep (by omega) (by rw [var_eq]; omega) r hr, ?_, fun hidx' => ?_,
    hI.frame.trans (FU.sub hsub)⟩
  · rw [root₂, hup p.hp (Nat.le_refl _), Nat.sub_self, Nat.pow_zero, List.range_one, List.map_cons, List.map_nil,
      List.getD_cons_zero, Nat.zero_add]
  · rw [hSL, bytesAt_app, ← hAU, bytesAt_flat s'.mem AU p.n p.hp, Proof.SlhDsa.xmssSign_eq, hsigK, hI.wsig (by omega)]
    refine congrArg _ (Proof.SlhDsa.flatMap_range_congr fun r hr => ?_)
    have hz0 : bytesAt v.mem (AU + BitVec.ofNat 64 (r * p.n)) p.n = List.replicate p.n 0 := by
      refine bytesAt_eq (by simp) fun i hi => ?_
      have hrn : r * p.n + i < p.hp * p.n := by
        have := Nat.mul_le_mul_right p.n (show r + 1 ≤ p.hp by omega); rw [Nat.add_mul, Nat.one_mul] at this; omega
      have := congrArg (·.getD (r * p.n + i) 0) hv.zero
      rw [getD_bytesAt _ _ hrn] at this
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, this]
      simp [hi, hrn]
    rw [auth₂ r hr, hz0, hup r (by omega), pick_xmss hr hidx', xorB_zero (Proof.SlhDsa.xmssNode_length hn32 _ _ _ _ _),
      Nat.zero_add]

/-! ## The whole function -/

/-- `xmssTree`'s code. -/
abbrev xmssCode (p : Params) (T : Thash4Impl p.family p.n) (t4name wn ln : String) : Prog isa :=
  Impl.SlhDsa.PPC64LE.Xmss.xmssTree ⟨p.n, p.len⟩ p.hp t4name wn ln T.code

theorem restore1_eq : Impl.SlhDsa.PPC64LE.restoreRegs 1 Impl.SlhDsa.PPC64LE.Xmss.saved =
    Impl.SlhDsa.PPC64LE.restoreRegsAt 1152 Impl.SlhDsa.PPC64LE.Xmss.saved := rfl

/-- `xmssTree`, from its precondition: its postcondition and the calling convention. -/
theorem xmss_wp (hz : Sz p) (T : Thash4Impl p.family p.n) (t4name wn ln : String) (hC : Callees p T t4name)
    (hhp : 2 ≤ p.hp) (hhp9 : p.hp ≤ 9) {s : State} (hpre : (xmssContract p).pre s) :
    WP isa (xmssCode p T t4name wn ln) s fun s' => abiPreserved s s' ∧ (xmssContract p).post s s' := by
  have hn32 := hz.n32
  have hn8 := hz.n8
  have eN : Layout.oN = 12560 := rfl
  have eM : Layout.oMsg = 1984 := rfl
  have eT : Layout.oSigTmp = 30224 := rfl
  obtain ⟨hR, ⟨pk, a, hE⟩, hidx⟩ := hpre
  generalize hS : s.gpr .r3 = S at hR hE
  have hwS := regions_scr hR
  have hsk : SkAt p s.mem S (bytesAt s.mem (at' S Layout.oSkSeed) p.n) := rfl
  unfold xmssCode Impl.SlhDsa.PPC64LE.Xmss.xmssTree
  refine WP.seq (WP.mono (entry_ok hz hS hR hE hsk) fun u hu => ?_)
  refine WP.seq (WP.mono (leaves_ok hz T t4name wn hC hhp hhp9 hR hidx hu) fun u' hu' => ?_)
  refine WP.seq (WP.mono (heights_ok hz T t4name ln hC hhp hhp9 hR hidx hu') fun w hw => ?_)
  have hw8 : 8 * (p.n / 8) = p.n := by omega
  have hwS' : (⟨S, 65536⟩ : Region) ∈ w.wr := by rw [hw.wr]; exact hwS
  rw [restore1_eq, ← List.append_nil (Impl.SlhDsa.PPC64LE.restoreRegsAt _ _)]
  refine WP.block_append (WP.mono (copyWords_ok (t := .r19) (sr := .r19) (d₂ := Layout.oMsg) (d₁ := Layout.oN)
    (w := p.n / 8) ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by rw [eN]) (by rw [eM])
    (by rw [hw.r19, hw8]; exact in_scr' hwS' (by omega)) (by rw [hw.r19, hw8]; exact in_scr hwS' (by omega))
    (by rw [hw.r19, hw8]; exact disj_scr S (by omega) (by omega) (by omega)) (by omega) (by omega)) fun w₁ c => ?_)
  rw [hw.r19, hw8] at c
  have h19₁ : w₁.gpr .r19 = S := by rw [c.gpr .r19 (by decide), hw.r19]
  refine restoreRegsAt_ok (by decide) (by decide)
    (by rw [h19₁, c.rd, c.wr]; exact in_scr' hwS' (by decide)) fun t' o' hl' hg' => WP.block_nil ?_
  -- the saved registers
  have hsv : Saved1 s S w₁.mem := saved_keep hw.saved c.frame fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr
    exact disj_scr S (by omega) (by omega) (by omega)
  have hg : ∀ (i : Nat) (h : i < 4), t'.gpr Impl.SlhDsa.PPC64LE.Xmss.saved[i] =
      s.gpr Impl.SlhDsa.PPC64LE.Xmss.saved[i] := fun i h => by
    rw [hg' i h, h19₁, hsv i (by omega)]
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;> rfl
  have hF : Frame (changes p S ++ [⟨s.gpr .r5, p.xmssSigLen⟩, below s.sp t4Stack]) s.mem t'.mem := by
    rw [o'.mem]
    exact hw.frame.trans (c.frame.sub fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact ⟨⟨at' S Layout.oMsg, 64⟩, by simp [changes], Region.sub_prefix (by omega)⟩)
  refine ⟨⟨fun r hr => ?_, by rw [o'.sp, c.sp, hw.sp], by rw [hl', h19₁]; exact hsv 4 (by decide)⟩,
    fun pk' a' sk' hE' hsk' => ?_⟩
  · by_cases hk : r ∈ kept
    · rw [o'.get _ (by revert r; decide), c.gpr _ (by revert r; decide), hw.kept r hk]
    · have : r = .r19 ∨ r = .r20 ∨ r = .r21 ∨ r = .r22 := by revert r; decide
      rcases this with rfl | rfl | rfl | rfl
      · exact hg 0 (by decide)
      · exact hg 1 (by decide)
      · exact hg 2 (by decide)
      · exact hg 3 (by decide)
  -- the postcondition
  simp only [hS] at hE' hsk' ⊢
  obtain ⟨rfl, rfl⟩ := env_unique hE hE'
  have e₃ : sk' = bytesAt s.mem (at' S Layout.oSkSeed) p.n := hsk'.symm
  subst e₃
  refine ⟨?_, ?_, fun hi => ?_, hF⟩
  · rw [o'.mem]
    exact env_frame hn32 hw.env c.frame fun h₁ h₂ r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact disj_scr S (by simp only [tabOff] at h₁; omega) (by simp only [Layout.oN] at h₂; omega) (by omega)
  · rw [o'.mem, ← hw.root]
    exact bytesAt_ext fun i hi => c.bytes i (by omega)
  · rw [o'.mem, bytesAt_frame c.frame (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact hR.out_scr.sub_right (Offset.sub_base S (by omega))) (by have := hR.out_fit; simp only at this; omega)]
    exact hw.xsig hi

/-- The first part of `Verified`. -/
theorem xmss_correct (hz : Sz p) (T : Thash4Impl p.family p.n) (t4name wn ln : String) (hC : Callees p T t4name)
    (hhp : 2 ≤ p.hp) (hhp9 : p.hp ≤ 9) :
    ∀ s, (xmssContract p).pre s → ∃ t s',
      Exec isa (xmssCode p T t4name wn ln) s t s' ∧ abiPreserved s s' ∧ (xmssContract p).post s s' :=
  fun s h => by
    obtain ⟨t, s', e, abi, post⟩ := xmss_wp hz T t4name wn ln hC hhp hhp9 h
    exact ⟨t, s', e, abi, post⟩

end VG.Proof.SlhDsa.PPC64LE.Xmss
