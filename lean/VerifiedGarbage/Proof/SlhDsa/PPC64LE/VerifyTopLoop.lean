module

-- separate module: the hypertree's layers, rebuilt only when xmssPk's contract or the lanes' blocks change

public import VerifiedGarbage.Proof.SlhDsa.PPC64LE.VerifyTopFors
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset

/-!
# SLH-DSA on PPC64LE, `verify`: the hypertree's layers

Before layer `j` (`LI`): the layer's XMSS signature's place in `r20`, `j`
in `r21`, its tree and leaf index in `r22` and `r23`, and the root below at
`oMsg`, as `htFold` gives them (`htV`). The block after FORS gives `LI` of
layer 0 (`init_wp`); a layer, its lanes' addresses (`lb_wp`, to `LB`) and
the call of `xmssPk` (from its correctness, a hypothesis), the next
(`layer_ok`), and the loop all `d` (`loop_ok`). As AArch64's
(`Proof/SlhDsa/AArch64/VerifyTopLoop.lean`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.PPC64LE.VerifyTop

open VG VG.PPC64LE
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.PPC64LE (Layout movV lea)
open VG.Proof.SlhDsa (layerTree treeAdrs)
open VG.Proof.SlhDsa.X86_64.VerifyTop (VPar htFold htStep htFold_succ)
open VG.Proof.X25519.PPC64LE (Upd wp_li eval_nonzero)
open VG.Proof.SlhDsa.PPC64LE.Blocks (wp_mov bytesAt_frame)
open VG.Proof.SlhDsa.PPC64LE.Top (adrsRegions treeLanes_ok)

/-- Before layer `j`, from the entry state `σ`. -/
structure LI (p : Params) (σ : State) (j : Nat) (t : State) : Prop where
  ctx : Ctx p σ t
  r20 : t.gpr .r20 = σ.gpr .r8 + BitVec.ofNat 64 (p.n + p.forsSigLen + j * p.xmssSigLen)
  r21 : t.gpr .r21 = BitVec.ofNat 64 j
  r22 : t.gpr .r22 = BitVec.ofNat 64 (htV p σ j).2.1
  r23 : t.gpr .r23 = BitVec.ofNat 64 (htV p σ j).2.2
  msg : bytesAt t.mem (at' (σ.gpr .r10) Layout.oMsg) p.n = (htV p σ j).1
  env : ∃ a16, Env p t.mem (σ.gpr .r10) (PKs p σ) a16

theorem xsl_lt {p : Params} (hp : VPar p) : p.xmssSigLen < 4096 := by
  have h1 := hp.len
  have h2 := hp.hp9
  have h3 := (Sz.of_vpar hp).n32
  simp only [Params.xmssSigLen]
  rw [h1]
  calc (2 * p.n + 3 + p.hp) * p.n ≤ (2 * 32 + 3 + 9) * 32 := Nat.mul_le_mul (by omega) h3
    _ < 4096 := by decide

theorem htV_tree {p : Params} (σ : State) : ∀ j, (htV p σ j).2.1 ≤ Tv p σ
  | 0 => Nat.le_refl _
  | j + 1 => by
    simp only [htV] at *
    rw [htFold_succ]
    exact Nat.le_trans (Nat.shiftRight_le _ _) (htV_tree σ j)

theorem htV_leaf {p : Params} (hp : VPar p) (σ : State) : ∀ j, (htV p σ j).2.2 < 2 ^ p.hp
  | 0 => Iv_lt hp σ
  | j + 1 => by
    simp only [htV]
    rw [htFold_succ]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)

/-- The block after FORS. -/
theorem init_wp {p : Params} (hp : VPar p) {σ t : State} (hK : VG p σ) (ht : FP p σ t) :
    WP isa (.block (([.li .r21 0] : List Instr) ++ lea .r20 .r24 (p.n + p.forsSigLen))) t (LI p σ 0) := by
  have hsl := hp.fsl
  rw [← List.append_nil (([.li .r21 0] : List Instr) ++ lea .r20 .r24 (p.n + p.forsSigLen)),
    List.append_assoc, List.cons_append, List.nil_append]
  refine wp_li (by decide) fun t₁ u₁ => lea_ok (by decide) (.inr (by decide)) (by omega) fun t₂ o₂ e₂ =>
    WP.block_nil ?_
  have o : Only [.r21, .r20] t t₂ := ((Only.ofUpd u₁).mono (by decide)).trans (o₂.mono (by decide))
  exact ⟨ht.ctx.of_only (Sz.of_vpar hp).n32 hK o (by decide) (by decide) (by decide) (by decide),
    by rw [e₂, u₁.other _ (by decide), ht.ctx.r24, Nat.zero_mul, Nat.add_zero],
    by rw [o₂.get .r21 (by decide), u₁.gpr],
    by rw [o.get .r22 (by decide), ht.r22]; rfl, by rw [o.get .r23 (by decide), ht.r23]; rfl,
    by rw [o.mem, ht.msg]; rfl, by obtain ⟨a, he⟩ := ht.env; exact ⟨a, by rw [o.mem]; exact he⟩⟩

/-- The block before a layer's call: the lanes' addresses and the call's arguments. -/
theorem lblock_ok {p : Params} (hz : Sz p) (hh : p.hp < 2 ^ 15) {σ t : State} (hK : VG p σ) (hc : Ctx p σ t)
    {pk a : List Byte}
    (he : Env p t.mem (σ.gpr .r10) pk a) (hL : (t.gpr .r21).toNat < 2 ^ 32) {Q : State → Prop}
    (k : ∀ u, Ctx p σ u → Env p u.mem (σ.gpr .r10) pk (layerTree (t.gpr .r21).toNat (t.gpr .r22).toNat) →
      (∀ r, r ∉ [.r7, .r9, .r3, .r4, .r5, .r6] → u.gpr r = t.gpr r) → u.gpr .r3 = σ.gpr .r10 →
      u.gpr .r4 = t.gpr .r23 → u.gpr .r5 = t.gpr .r20 → u.gpr .r6 = BitVec.ofNat 64 p.hp →
      Frame (adrsRegions p.n (σ.gpr .r10)) t.mem u.mem → Q u) :
    WP isa (.block (Impl.SlhDsa.PPC64LE.Shake.treeLanes p .r21 .r22 ++
      ([Impl.SlhDsa.PPC64LE.Thash4.mov .r3 .r19, Impl.SlhDsa.PPC64LE.Thash4.mov .r4 .r23,
        Impl.SlhDsa.PPC64LE.Thash4.mov .r5 .r20, .li .r6 p.hp] : List Instr))) t Q := by
  have hw : (⟨σ.gpr .r10, scratchLen⟩ : Region) ∈ t.wr := by rw [hc.wr, hK.wr]; simp
  refine treeLanes_ok (p := p) hz.nv (by decide) (by decide) hc.r19 hw hL fun u₁ k₁ f₁ a₁ => ?_
  refine wp_mov (by decide) fun u₂ v₂ => wp_mov (by decide) fun u₃ v₃ => wp_mov (by decide) fun u₄' v₄' =>
    wp_li hh fun u₄ v₄ => WP.block_nil ?_
  have k₄ : Keep [.r7, .r9, .r3, .r4, .r5, .r6] t u₄ :=
    (k₁.mono (by decide)).trans ((v₂.rest (by decide)).trans ((v₃.rest (by decide)).trans
      ((v₄'.rest (by decide)).trans (v₄.rest (by decide)))))
  have hm : u₄.mem = u₁.mem := by rw [v₄.mem, v₄'.mem, v₃.mem, v₂.mem]
  refine k u₄ ?_ ?_ (fun r hr => k₄.gpr r hr) ?_ ?_ ?_ v₄.gpr (by rw [hm]; exact f₁)
  · exact hc.of_frame hz.n32 hK k₄.rd k₄.wr k₄.sp (k₄.gpr .r19 (by decide)) (k₄.gpr .r24 (by decide))
      (k₄.gpr .r28 (by decide)) (fun r hr => k₄.gpr r (by revert r; decide)) (by rw [hm]; exact f₁)
      (adrs_free hz.n32 σ)
  · rw [hm]; exact Sign.env_adrs hz.n32 he.seedA he.seedB he.tab f₁ a₁
  · rw [v₄.other _ (by decide), v₄'.other _ (by decide), v₃.other _ (by decide), v₂.gpr, k₁.gpr .r19 (by decide),
      hc.r19]
  · rw [v₄.other _ (by decide), v₄'.other _ (by decide), v₃.gpr, v₂.other _ (by decide), k₁.gpr .r23 (by decide)]
  · rw [v₄.other _ (by decide), v₄'.gpr, v₃.other _ (by decide), v₂.other _ (by decide), k₁.gpr .r20 (by decide)]

/-- At a layer's call of `xmssPk`. -/
structure LB (p : Params) (σ : State) (j : Nat) (u : State) : Prop where
  ctx : Ctx p σ u
  env : Env p u.mem (σ.gpr .r10) (PKs p σ) (layerTree j (htV p σ j).2.1)
  r3 : u.gpr .r3 = σ.gpr .r10
  r4 : u.gpr .r4 = BitVec.ofNat 64 (htV p σ j).2.2
  r5 : u.gpr .r5 = σ.gpr .r8 + BitVec.ofNat 64 (p.n + p.forsSigLen + j * p.xmssSigLen)
  r6 : u.gpr .r6 = BitVec.ofNat 64 p.hp
  r20 : u.gpr .r20 = σ.gpr .r8 + BitVec.ofNat 64 (p.n + p.forsSigLen + j * p.xmssSigLen)
  r21 : u.gpr .r21 = BitVec.ofNat 64 j
  r22 : u.gpr .r22 = BitVec.ofNat 64 (htV p σ j).2.1
  msg : bytesAt u.mem (at' (σ.gpr .r10) Layout.oMsg) p.n = (htV p σ j).1

theorem lb_wp {p : Params} (hp : VPar p) {σ t : State} (hK : VG p σ) {j : Nat} (hj : j < p.d)
    (hL : LI p σ j t) :
    WP isa (.block (Impl.SlhDsa.PPC64LE.Shake.treeLanes p .r21 .r22 ++
      ([Impl.SlhDsa.PPC64LE.Thash4.mov .r3 .r19, Impl.SlhDsa.PPC64LE.Thash4.mov .r4 .r23,
        Impl.SlhDsa.PPC64LE.Thash4.mov .r5 .r20, .li .r6 p.hp] : List Instr))) t (LB p σ j) := by
  have hz := Sz.of_vpar hp
  have hn := hz.n32
  have hd := hp.d22
  obtain ⟨a, he⟩ := hL.env
  have hT' : (htV p σ j).2.1 < 2 ^ 64 := Nat.lt_of_le_of_lt (htV_tree σ j) (Tv_lt hp σ)
  refine lblock_ok hz (by have := hp.hp9; omega) hK hL.ctx he (by rw [hL.r21, BitVec.toNat_ofNat]; omega)
    fun u hcu heu hgu h3 h4 h5 h6 hfu => ⟨hcu, ?_, h3, by rw [h4, hL.r23], by rw [h5, hL.r20], h6,
      by rw [hgu .r20 (by decide), hL.r20], by rw [hgu .r21 (by decide), hL.r21],
      by rw [hgu .r22 (by decide), hL.r22], ?_⟩
  · rw [hL.r21, hL.r22, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt hT'] at heu
    exact heu
  · rw [bytesAt_frame hfu (fun r hr => ?_) (by omega)]
    · exact hL.msg
    exact lane_disj hn (.inr hr) (by simp only [Layout.oMsg]; omega)

theorem xoff {p : Params} (hp : VPar p) {j : Nat} (hj : j < p.d) :
    p.n + p.forsSigLen + j * p.xmssSigLen + p.xmssSigLen ≤ p.sigLen := by
  rw [hp.sigLen]; have := Nat.mul_le_mul_right p.xmssSigLen (show j + 1 ≤ p.d by omega)
  rw [Nat.add_mul, Nat.one_mul] at this; omega

/-- The call of `xmssPk`: its precondition, narrowed to the layer's XMSS
signature and `scratch`. -/
theorem xmss_pre {p : Params} (hp : VPar p) {σ u : State} (hK : VG p σ) (hsl : (σ.gpr .r9).toNat = p.sigLen)
    {j : Nat} (hj : j < p.d) (hu : LB p σ j u) :
    (xmssPkContract p).pre (u.callEntry.withRegions
      [⟨σ.gpr .r8 + BitVec.ofNat 64 (p.n + p.forsSigLen + j * p.xmssSigLen), p.xmssSigLen⟩]
      [⟨σ.gpr .r10, scratchLen⟩, ⟨σ.gpr .r10, 0⟩]) ∧
    Covers ([⟨σ.gpr .r8 + BitVec.ofNat 64 (p.n + p.forsSigLen + j * p.xmssSigLen), p.xmssSigLen⟩] ++
      [⟨σ.gpr .r10, scratchLen⟩, ⟨σ.gpr .r10, 0⟩]) (u.rd ++ u.wr) ∧
    Covers [⟨σ.gpr .r10, scratchLen⟩, ⟨σ.gpr .r10, 0⟩] u.wr := by
  have hI' := htV_leaf hp σ j
  have hpow : 2 ^ p.hp ≤ 2 ^ 9 := Nat.pow_le_pow_right (by decide) hp.hp9
  obtain ⟨hcv, hcw, -, -⟩ := part_ok hK hu.ctx hsl (xoff hp hj) hp.xpos
  have hg : ∀ r, r ∉ linkRegs → (u.callEntry.withRegions
      [⟨σ.gpr .r8 + BitVec.ofNat 64 (p.n + p.forsSigLen + j * p.xmssSigLen), p.xmssSigLen⟩]
      [⟨σ.gpr .r10, scratchLen⟩, ⟨σ.gpr .r10, 0⟩]).gpr r = u.gpr r :=
    fun r h => by rw [State.withRegions_gpr, State.callEntry_gpr _ h]
  exact ⟨⟨regions_ok hK hu.ctx hsl (xoff hp hj) hp.xpos (by decide) (by decide) hu.r3 hu.r5,
    ⟨_, _, by rw [hg _ (by decide), hu.r3]; exact hu.env⟩,
    by rw [hg _ (by decide), hu.r4, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hI',
    by rw [hg _ (by decide), hu.r6]⟩, hcv, hcw⟩

/-- The layer's XMSS signature, at the call of `xmssPk`. -/
theorem xmss_sig {p : Params} (hp : VPar p) {σ u : State} (hK : VG p σ) (hsl : (σ.gpr .r9).toNat = p.sigLen)
    {j : Nat} (hj : j < p.d) (hu : LB p σ j u) :
    bytesAt u.mem (σ.gpr .r8 + BitVec.ofNat 64 (p.n + p.forsSigLen + j * p.xmssSigLen)) p.xmssSigLen =
      chunk (sigH p σ) p.xmssSigLen j := by
  have hsl31 := hp.sigLt
  have hoff := xoff hp hj
  obtain ⟨-, -, -, hdo⟩ := part_ok hK hu.ctx hsl hoff hp.xpos
  rw [hu.ctx.bytes_out (by omega) hdo
    (hK.stk_sig.sub_right (Offset.sub_base _ (by rw [hsl]; exact hoff))).symm, sigH,
    KeyGen.chunk_bytesAt _ _ hj, KeyGen.addr_add, Nat.mul_comm p.xmssSigLen j]

/-- `xmssPk` makes no frames, if its `thash4` and `thash1` make none. -/
theorem xmssPk_noFrames (p : Params) {f : Impl.SlhDsa.PPC64LE.Shake.Fns} (h : f.t4.noFrames = true)
    (h1 : f.t1.noFrames = true) :
    (Impl.SlhDsa.PPC64LE.Verify.xmssPk p f).noFrames = true := by
  simp [Impl.SlhDsa.PPC64LE.Verify.xmssPk, Impl.SlhDsa.PPC64LE.Xmss.digits, Impl.SlhDsa.PPC64LE.Verify.chainGroup,
    Impl.SlhDsa.PPC64LE.Verify.stepBody, Impl.SlhDsa.PPC64LE.Verify.restoreLane,
    Impl.SlhDsa.PPC64LE.Verify.wotsPk, Impl.SlhDsa.PPC64LE.Verify.pathBody, Impl.SlhDsa.PPC64LE.Verify.permTable,
    Impl.SlhDsa.PPC64LE.Verify.sortChains, Impl.SlhDsa.PPC64LE.Verify.scanStep, Impl.SlhDsa.PPC64LE.thashCall,
    Code.noFrames, h, h1]

/-- One layer. -/
theorem layer_ok {p : Params} (hp : VPar p) {f : Impl.SlhDsa.PPC64LE.Shake.Fns}
    (hxp : Verified PPC64LE.target (Impl.SlhDsa.PPC64LE.Verify.xmssPk p f) (xmssPkContract p))
    (hxn : (Impl.SlhDsa.PPC64LE.Verify.xmssPk p f).noFrames = true)
    (g : Impl.SlhDsa.PPC64LE.Verify.VFns) {σ t : State} (hK : VG p σ) (hsl : (σ.gpr .r9).toNat = p.sigLen)
    {j : Nat} (hj : j < p.d) (hL : LI p σ j t) :
    WP isa (Impl.SlhDsa.PPC64LE.Verify.layerBody p f g) t fun w =>
      LI p σ (j + 1) w ∧ w.gpr .r9 = BitVec.ofNat 64 (j + 1) - BitVec.ofNat 64 p.d := by
  have hz := Sz.of_vpar hp
  have hn := hz.n32
  have hd := hp.d22
  have hT' : (htV p σ j).2.1 < 2 ^ 64 := Nat.lt_of_le_of_lt (htV_tree σ j) (Tv_lt hp σ)
  unfold Impl.SlhDsa.PPC64LE.Verify.layerBody
  refine WP.seq (WP.mono (lb_wp hp hK hj hL) fun u hu => ?_)
  obtain ⟨hpre, hcv, hcw⟩ := xmss_pre hp hK hsl hj hu
  refine WP.seq (WP.call hxp.1 hpre hcv hcw (fun s' hrd hwr hsp hfr hpres _ hpost => ?_) hxn)
  dsimp only [xmssPkContract] at hpost
  simp only [State.withRegions_gpr, State.withRegions_mem, State.callEntry_mem,
    State.callEntry_gpr _ (show Reg.r3 ∉ linkRegs by decide), State.callEntry_gpr _ (show Reg.r4 ∉ linkRegs by decide),
    State.callEntry_gpr _ (show Reg.r5 ∉ linkRegs by decide), hu.r3, hu.r4, hu.r5,
    State.withRegions_sp, State.callEntry_sp, hu.ctx.sp] at hpost
  obtain ⟨he', hroot, hF⟩ := hpost _ _ hu.env
  have hcs : Ctx p σ s' := hu.ctx.of_cs hn hK hrd hwr hsp hpres hF (changes_free' hz)
  have gs : ∀ r ∈ [Reg.r20, .r21, .r22], s'.gpr r = u.gpr r := fun r hr => hpres r (by revert r; decide)
  rw [← List.append_nil (([.addi .r20 .r20 p.xmssSigLen] : List Instr) ++ movV .r11 (2 ^ p.hp - 1) ++
    ([.logic .and .r23 .r22 .r11, .lsr .d .r22 .r22 p.hp, .addi .r21 .r21 1, .subi .r9 .r21 p.d] :
      List Instr))]
  refine Sign.next_ok (is := []) (by have := xsl_lt hp; omega) hp.hp9 (by omega) fun w o e20 e23 e22 e21 e9 =>
    WP.block_nil ⟨⟨hcs.of_only hn hK o (by decide) (by decide) (by decide) (by decide), ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [e20, gs .r20 (by decide), hu.r20, KeyGen.addr_add, Nat.add_mul, Nat.one_mul, Nat.add_assoc]
  · rw [e21, gs .r21 (by decide), hu.r21, BitVec.ofNat_add]
  · rw [e22, gs .r22 (by decide), hu.r22]
    simp only [htV] at hT' ⊢
    rw [htFold_succ]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, htStep, Nat.mod_eq_of_lt hT',
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) hT')]
  · simp only [htV] at hT' ⊢
    rw [htFold_succ]
    apply BitVec.eq_of_toNat_eq
    have hmod := Nat.mod_lt (htFold p (pkF p σ) (sigH p σ) (PKs p σ) (Tv p σ) (Iv p σ) j).2.1 (Nat.two_pow_pos p.hp)
    have hpow : 2 ^ p.hp ≤ 2 ^ 9 := Nat.pow_le_pow_right (by decide) hp.hp9
    rw [e23, gs .r22 (by decide), hu.r22, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hT']
    simp only [htStep]
    exact (Nat.mod_eq_of_lt (by omega)).symm
  · have hI' := htV_leaf hp σ j
    have hpow : 2 ^ p.hp ≤ 2 ^ 9 := Nat.pow_le_pow_right (by decide) hp.hp9
    rw [o.mem, hroot, hu.msg, xmss_sig hp hK hsl hj hu, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    simp only [htV]
    rw [htFold_succ]
    rfl
  · exact ⟨_, by rw [o.mem]; exact he'⟩
  · rw [e9, gs .r21 (by decide), hu.r21, BitVec.ofNat_add]

/-- The layers. -/
theorem loop_ok {p : Params} (hp : VPar p) {f : Impl.SlhDsa.PPC64LE.Shake.Fns}
    (hxp : Verified PPC64LE.target (Impl.SlhDsa.PPC64LE.Verify.xmssPk p f) (xmssPkContract p))
    (hxn : (Impl.SlhDsa.PPC64LE.Verify.xmssPk p f).noFrames = true)
    (g : Impl.SlhDsa.PPC64LE.Verify.VFns) {σ t : State} (hK : VG p σ) (hsl : (σ.gpr .r9).toNat = p.sigLen)
    (hL : LI p σ 0 t) :
    WP isa (.loop (Impl.SlhDsa.PPC64LE.Verify.layerBody p f g) (.nonzero .d .r9)) t (LI p σ p.d) := by
  have hd := hp.d22
  have hd1 := hp.d1
  refine WP.loop (M := isa) (Inv := fun (n : Nat) (u : State) => ∃ j, j < p.d ∧ n = p.d - j ∧ LI p σ j u)
    (fun n s hs => ?_) p.d t (show ∃ j, j < p.d ∧ p.d = p.d - j ∧ LI p σ j t from ⟨0, by omega, by omega, hL⟩)
  obtain ⟨j, hj, hn, hs⟩ := hs
  refine WP.mono (layer_ok hp hxp hxn g hK hsl hj hs) fun s' ⟨hs', h9⟩ => ?_
  rw [eval_nonzero, h9]
  by_cases e : j + 1 = p.d
  · left
    rw [e, BitVec.sub_self]
    exact ⟨rfl, e ▸ hs'⟩
  · right
    refine ⟨by rw [Option.some.injEq]; exact bne_iff_ne.mpr (Sign.sub_ne_zero (show j + 1 < p.d by omega) (by omega)),
      p.d - (j + 1), by omega, j + 1, by omega, rfl, hs'⟩

end VG.Proof.SlhDsa.PPC64LE.VerifyTop
