module

-- separate module: the hypertree's layers, rebuilt only when xmssPk's contract or the loop changes

public import VerifiedGarbage.Proof.SlhDsa.RISCV64.VerifyTopFors
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset

/-!
# SLH-DSA on RISC-V, `verify`: the hypertree

The block after FORS (`init_wp`) and the loop over the `d` layers
(`loop_ok`): before layer `j` (`LI`), `s3` is the layer's XMSS signature,
`s4` the layer, `s5` and `s6` the tree and leaf indices and `oMsg` the root
of the layer below, those of `htFold` (`htV`); each layer writes its tree's
address to the lanes, calls `xmssPk` and computes the next indices
(`layer_ok`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.RISCV64.VerifyTop

open VG VG.RISCV64 VG.RISCV64.Steps VG.Proof.SlhDsa.RISCV64.Blocks VG.Proof.SlhDsa.RISCV64.Top
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.RISCV64
open VG.Proof.SlhDsa (layerTree treeAdrs)
open VG.Proof.SlhDsa.X86_64.VerifyTop (VPar htFold htStep htFold_succ)

/-- Before layer `j`, from the entry state `σ`. -/
structure LI (p : Params) (W : Nat) (σ : State) (S : Addr) (j : Nat) (t : State) : Prop where
  db : DB p W σ S t
  s3 : t.gpr .s3 = σ.gpr .a5 + BitVec.ofNat 64 (p.n + p.forsSigLen + j * p.xmssSigLen)
  s4 : t.gpr .s4 = BitVec.ofNat 64 j
  s5 : t.gpr .s5 = BitVec.ofNat 64 (htV p σ j).2.1
  s6 : t.gpr .s6 = BitVec.ofNat 64 (htV p σ j).2.2
  msg : bytesAt t.mem (at' S Layout.oMsg) p.n = (htV p σ j).1
  env : ∃ a16, Env p t.mem S (PKs p σ) a16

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

section
variable {p : Params} {W : Nat} {σ : State} {S : Addr}

/-- The block after FORS. -/
theorem init_wp (hp : VPar p) {t : State} (ht : FP p W σ S t) :
    WP isa (.block (([.li .s4 0] : List Instr) ++ lea .s3 .s7 (p.n + p.forsSigLen))) t (LI p W σ S 0) := by
  have hsl := hp.fsl
  rw [← List.append_nil (([.li .s4 0] : List Instr) ++ lea .s3 .s7 (p.n + p.forsSigLen)),
    List.append_assoc, List.cons_append, List.nil_append]
  refine wp_li (imm := 0) (by decide) fun t₁ u₁ => lea_ok (.inr (by decide)) (by omega) fun t₂ o₂ e₂ =>
    WP.block_nil ?_
  have o : Only [.s4, .s3] t t₂ := ((upd_only u₁).trans o₂).mono (by simp)
  have hz : Sz p := ⟨hp.n, hp.len, hp.w4, hp.fam⟩
  refine ⟨ht.db.of_frame hz.n32 hp.m64 o.rd o.wr o.sp (fun r hr => o.get r (by revert hr; revert r; decide))
      (by rw [o.mem]; exact Frame.refl [] _) (fun _ h => absurd h List.not_mem_nil), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e₂, u₁.other _ (by decide), ht.db.s7, Nat.zero_mul, Nat.add_zero]
  · rw [o₂.get .s4 (by decide), u₁.gpr]
  · rw [o.get .s5 (by decide), ht.s5]; rfl
  · rw [o.get .s6 (by decide), ht.s6]; rfl
  · rw [o.mem, ht.msg]; rfl
  · obtain ⟨a, he⟩ := ht.env; exact ⟨a, by rw [o.mem]; exact he⟩

theorem xsl_lt (hp : VPar p) : p.xmssSigLen < 4096 := by
  have h1 := hp.len
  have h2 := hp.hp9
  have h3 : p.n ≤ 32 := by rcases hp.n with e | e | e <;> omega
  simp only [Params.xmssSigLen]
  rw [h1]
  calc (2 * p.n + 3 + p.hp) * p.n ≤ (2 * 32 + 3 + 9) * 32 := Nat.mul_le_mul (by omega) h3
    _ < 4096 := by decide

/-- The block after a layer's call: the next signature, leaf, tree and layer,
and `t0 = (j + 1) - d`. -/
theorem next_ok (hp : VPar p) {t : State} {is : List Instr} {Q : State → Prop}
    (k : ∀ w, Only [.t2, .s3, .t3, .s6, .s5, .s4, .t0] t w →
      w.gpr .s3 = t.gpr .s3 + BitVec.ofNat 64 p.xmssSigLen →
      w.gpr .s6 = t.gpr .s5 &&& BitVec.ofNat 64 (2 ^ p.hp - 1) → w.gpr .s5 = t.gpr .s5 >>> p.hp →
      w.gpr .s4 = t.gpr .s4 + BitVec.ofNat 64 1 → w.gpr .t0 = (t.gpr .s4 + BitVec.ofNat 64 1) - BitVec.ofNat 64 p.d →
      WP isa (.block is) w Q) :
    WP isa (.block (movV .t2 p.xmssSigLen ++ ([.add .s3 .s3 .t2] : List Instr) ++ movV .t3 (2 ^ p.hp - 1) ++
      ([.logic .and .s6 .s5 .t3, .shift .srl .d .s5 .s5 p.hp, .addi .s4 .s4 1, .addi .t0 .s4 (-(p.d : Int))] :
        List Instr) ++ is)) t Q := by
  have hx := xsl_lt hp
  have hp9 := hp.hp9
  have hd := hp.d22
  simp only [List.append_assoc]
  refine movV_ok (by omega) fun w₁ o₁ e₁ => ?_
  simp only [List.cons_append, List.nil_append]
  refine wp_add fun w₂ u₂ => movV_ok (by
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) hp9; omega) fun w₃ o₃ e₃ => ?_
  refine wp_and fun w₄ u₄ => wp_srl (by omega) fun w₅ u₅ => wp_addi (imm := 1) (by decide) fun w₆ u₆ =>
    wp_subi (imm := p.d) (by omega) fun w₇ u₇ => k w₇ ?_ ?_ ?_ ?_ ?_ ?_
  · exact ((((((o₁.trans (upd_only u₂)).trans o₃).trans (upd_only u₄)).trans (upd_only u₅)).trans (upd_only u₆)).trans
      (upd_only u₇)).mono (by simp)
  · rw [u₇.other _ (by decide), u₆.other _ (by decide), u₅.other _ (by decide), u₄.other _ (by decide),
      o₃.get _ (by decide), u₂.gpr, o₁.get _ (by decide), e₁]
  · rw [u₇.other _ (by decide), u₆.other _ (by decide), u₅.other _ (by decide), u₄.gpr, e₃, o₃.get _ (by decide),
      u₂.other _ (by decide), o₁.get _ (by decide)]
  · rw [u₇.other _ (by decide), u₆.other _ (by decide), u₅.gpr, u₄.other _ (by decide), o₃.get _ (by decide),
      u₂.other _ (by decide), o₁.get _ (by decide)]
  · rw [u₇.other _ (by decide), u₆.gpr, u₅.other _ (by decide), u₄.other _ (by decide), o₃.get _ (by decide),
      u₂.other _ (by decide), o₁.get _ (by decide)]
  · rw [u₇.gpr, u₆.gpr, u₅.other _ (by decide), u₄.other _ (by decide), o₃.get _ (by decide),
      u₂.other _ (by decide), o₁.get _ (by decide)]

theorem sub_ne_zero' {a b : Nat} (h : a ≠ b) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b ≠ 0 := by
  intro e
  have e' := congrArg BitVec.toNat e
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at e'
  simp at e'
  omega

/-- At a layer's call of `xmssPk`. -/
structure LB (p : Params) (W : Nat) (σ : State) (S : Addr) (j : Nat) (u : State) : Prop where
  db : DB p W σ S u
  env : Env p u.mem S (PKs p σ) (layerTree j (htV p σ j).2.1)
  a0 : u.gpr .a0 = S
  a1 : u.gpr .a1 = BitVec.ofNat 64 (htV p σ j).2.2
  a2 : u.gpr .a2 = σ.gpr .a5 + BitVec.ofNat 64 (p.n + p.forsSigLen + j * p.xmssSigLen)
  s3 : u.gpr .s3 = σ.gpr .a5 + BitVec.ofNat 64 (p.n + p.forsSigLen + j * p.xmssSigLen)
  s4 : u.gpr .s4 = BitVec.ofNat 64 j
  s5 : u.gpr .s5 = BitVec.ofNat 64 (htV p σ j).2.1
  msg : bytesAt u.mem (at' S Layout.oMsg) p.n = (htV p σ j).1

/-- The block before a layer's call: the lanes' addresses and the call's arguments. -/
abbrev lblock (p : Params) : List Instr :=
  Shake.treeLanes p .s4 .s5 ++ ([Thash4.mov .a0 .s2, Thash4.mov .a1 .s6, Thash4.mov .a2 .s3] : List Instr)

theorem lb_wp (hp : VPar p) (hK : VG p W σ) (hS : σ.gpr .a7 = S) {j : Nat} (hj : j < p.d) {t : State}
    (hL : LI p W σ S j t) : WP isa (.block (lblock p)) t (LB p W σ S j) := by
  have hz : Sz p := ⟨hp.n, hp.len, hp.w4, hp.fam⟩
  have hn := hz.n32
  have hd := hp.d22
  have hfit : S.toNat + 65536 ≤ 2 ^ 64 := by rw [← hS]; exact hK.f_scr
  have hal : S.toNat % 8 = 0 := by rw [← hS]; exact hK.al_scr
  obtain ⟨a, he⟩ := hL.env
  have hT' : (htV p σ j).2.1 < 2 ^ 64 := Nat.lt_of_le_of_lt (htV_tree σ j) (Tv_lt hp σ)
  have hw : (⟨S, 65536⟩ : Region) ∈ t.wr := by rw [hL.db.wr, hK.wr, hS]; simp
  refine treeLanes_ok hz.nv (layer := .s4) (tree := .s5) (by decide) (by decide) hL.db.s2 hw hfit hal
    fun u₁ k₁ f₁ a₁ => ?_
  rw [hL.s4, hL.s5, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt hT'] at a₁
  refine wp_mv fun u₂ v₂ => wp_mv fun u₃ v₃ => wp_mv fun u₄ v₄ => WP.block_nil ?_
  have k₄ : Keep ([.t0, .t1, .t2] ++ [.a0] ++ [.a1] ++ [.a2]) t u₄ :=
    ((k₁.trans (upd_only v₂).keep).trans (upd_only v₃).keep).trans (upd_only v₄).keep
  have m₄ : u₄.mem = u₁.mem := by rw [v₄.mem, v₃.mem, v₂.mem]
  have F₁ : Frame (adrsRegions p.n S) t.mem u₄.mem := by rw [m₄]; exact f₁
  have hseed : ∀ j < 4, ∀ k < 4, ∀ b < 2,
      (Layout.laneA j + p.n ≤ laneAdrs p.n k b ∨ laneAdrs p.n k b + 16 ≤ Layout.laneA j) ∧
      (Layout.laneB j + p.n ≤ laneAdrs p.n k b ∨ laneAdrs p.n k b + 16 ≤ Layout.laneB j) := by
    intro j hj k hk b hb
    simp only [laneAdrs, laneA_eq, laneB_eq]; split <;> omega
  refine ⟨hL.db.of_frame hn hp.m64 k₄.rd k₄.wr k₄.sp (fun r hr => k₄.get r (by revert hr; revert r; decide)) F₁
    (adrs_free2 hn), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine env_of (fun i hi => ?_) (fun i hi b hb => by rw [m₄]; exact a₁ i hi b hb) ?_
    · have dj : ∀ {o : Nat}, (o = Layout.laneA i ∨ o = Layout.laneB i) →
          bytesAt u₄.mem (at' S o) p.n = bytesAt t.mem (at' S o) p.n := fun {o} ho => by
        rw [bytesAt_frame F₁ (adrsRegions_disj hn hfit (by rcases ho with rfl | rfl <;>
            simp only [laneA_eq, laneB_eq] <;> omega_using [hi, hn])
          (fun k hk b hb => by rcases ho with rfl | rfl
                               · exact (hseed i hi k hk b hb).1
                               · exact (hseed i hi k hk b hb).2)) (by omega_using [hn])]
      rw [dj (.inl rfl), dj (.inr rfl)]
      exact ⟨he.seedA i hi, he.seedB i hi⟩
    · refine ready_frame' he.ready F₁ fun r hr => adrsRegions_disj hn hfit (by decide) (fun k hk b hb => by
        simp only [laneAdrs, laneA_eq, laneB_eq, Layout.oW, Thash4Sha2.oMid]; split <;> omega) r hr
  · rw [v₄.other _ (by decide), v₃.other _ (by decide), v₂.gpr, k₁.get _ (by decide), hL.db.s2]
  · rw [v₄.other _ (by decide), v₃.gpr, v₂.other _ (by decide), k₁.get _ (by decide), hL.s6]
  · rw [v₄.gpr, v₃.other _ (by decide), v₂.other _ (by decide), k₁.get _ (by decide), hL.s3]
  · rw [k₄.get _ (by decide), hL.s3]
  · rw [k₄.get _ (by decide), hL.s4]
  · rw [k₄.get _ (by decide), hL.s5]
  · rw [bytesAt_frame F₁ (adrsRegions_disj hn hfit (by simp only [Layout.oMsg]; omega) fun k hk b hb => by
      simp only [laneAdrs, laneA_eq, laneB_eq, Layout.oMsg]; split <;> omega) (by omega)]
    exact hL.msg

theorem xoff (hp : VPar p) {j : Nat} (hj : j < p.d) :
    p.n + p.forsSigLen + j * p.xmssSigLen + p.xmssSigLen ≤ p.sigLen := by
  rw [hp.sigLen]; have := Nat.mul_le_mul_right p.xmssSigLen (show j + 1 ≤ p.d by omega)
  rw [Nat.add_mul, Nat.one_mul] at this; omega

/-- The regions of `xmssPk`'s call of layer `j`. -/
abbrev xrd (p : Params) (σ : State) (j : Nat) : List Region :=
  [⟨σ.gpr .a5 + BitVec.ofNat 64 (p.n + p.forsSigLen + j * p.xmssSigLen), p.xmssSigLen⟩]

/-- The call of `xmssPk`: its precondition, narrowed to the layer's XMSS
signature and `scratch`. -/
theorem xmss_pre (hp : VPar p) (hK : VG p W σ) (hW : 608 ≤ W) (hW' : W < 2 ^ 64) (hS : σ.gpr .a7 = S)
    (hsl : (σ.gpr .a6).toNat = p.sigLen) {j : Nat} (hj : j < p.d) {u : State} (hu : LB p W σ S j u) :
    (xmssPkContract p).pre (u.callEntry.withRegions (xrd p σ j) [⟨S, 65536⟩, ⟨S, 0⟩]) ∧
      Covers (xrd p σ j ++ [⟨S, 65536⟩, ⟨S, 0⟩]) (u.rd ++ u.wr) ∧ Covers [⟨S, 65536⟩, ⟨S, 0⟩] u.wr := by
  have hfit : S.toNat + 65536 ≤ 2 ^ 64 := by rw [← hS]; exact hK.f_scr
  have hal : S.toNat % 8 = 0 := by rw [← hS]; exact hK.al_scr
  have hI' := htV_leaf hp σ j
  have hpow : 2 ^ p.hp ≤ 2 ^ 9 := Nat.pow_le_pow_right (by decide) hp.hp9
  obtain ⟨hcv, hcw, hfo, hdo, hso⟩ := part_ok hK hS hu.db.toBase hsl (xoff hp hj)
  have g : ∀ r, r ∉ linkRegs → (u.callEntry.withRegions (xrd p σ j) [⟨S, 65536⟩, ⟨S, 0⟩]).gpr r = u.gpr r :=
    fun r h => by rw [State.withRegions_gpr, State.callEntry_gpr _ h]
  have esp : (u.callEntry.withRegions (xrd p σ j) [⟨S, 65536⟩, ⟨S, 0⟩]).sp = σ.sp := by
    rw [State.withRegions_sp, State.callEntry_sp, hu.db.sp]
  have hs : Region.Sub (below σ.sp t4Stack) (below σ.sp W) := below_sub hW hW'
  refine ⟨?_, hcv, hcw⟩
  simp only [xmssPkContract]
  rw [g .a0 (by decide), g .a1 (by decide), g .a2 (by decide), hu.a0, hu.a1, hu.a2]
  refine ⟨⟨rfl, rfl, hfit, hal, by rw [esp]; exact hK.sp_al, by show S.toNat + 0 ≤ 2 ^ 64; omega, empty_disj _ _,
    fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact hfo,
    fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact hdo,
    by rw [esp]; have := hK.sp; unfold t4Stack; omega, by rw [esp, ← hS]; exact hK.stk_scr.sub_left hs,
    (empty_disj _ _).symm,
    fun r hr => by simp only [List.mem_singleton] at hr; subst hr; rw [esp]; exact hso.sub_left hs⟩,
    ⟨_, _, by rw [State.withRegions_mem, State.callEntry_mem]; exact hu.env⟩, ?_⟩
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hI'

/-- The layer's XMSS signature, at the call of `xmssPk`. -/
theorem xmss_sig (hp : VPar p) (hK : VG p W σ) (hS : σ.gpr .a7 = S) (hsl : (σ.gpr .a6).toNat = p.sigLen)
    {j : Nat} (hj : j < p.d) {u : State} (hu : LB p W σ S j u) :
    bytesAt u.mem (σ.gpr .a5 + BitVec.ofNat 64 (p.n + p.forsSigLen + j * p.xmssSigLen)) p.xmssSigLen =
      chunk (sigH p σ) p.xmssSigLen j := by
  have hsl31 := hp.sigLt
  have hoff := xoff hp hj
  obtain ⟨-, -, -, hdo, hso⟩ := part_ok hK hS hu.db.toBase hsl hoff
  rw [hu.db.bytes_in (by omega) hdo hso.symm, sigH, chunk_bytesAt' _ _ hj, addr_add, Nat.mul_comm p.xmssSigLen j]

/-- After a layer's call of `xmssPk`. -/
structure LC (p : Params) (W : Nat) (σ : State) (S : Addr) (j : Nat) (w : State) : Prop where
  db : DB p W σ S w
  s3 : w.gpr .s3 = σ.gpr .a5 + BitVec.ofNat 64 (p.n + p.forsSigLen + j * p.xmssSigLen)
  s4 : w.gpr .s4 = BitVec.ofNat 64 j
  s5 : w.gpr .s5 = BitVec.ofNat 64 (htV p σ j).2.1
  msg : bytesAt w.mem (at' S Layout.oMsg) p.n = (htV p σ (j + 1)).1
  env : ∃ a16, Env p w.mem S (PKs p σ) a16

theorem xmss_wp {f : Shake.Fns} (h : VOk p f) (fn : String) (hK : VG p W σ) (hW : 608 ≤ W) (hW' : W < 2 ^ 64)
    (hS : σ.gpr .a7 = S) (hsl : (σ.gpr .a6).toNat = p.sigLen) {j : Nat} (hj : j < p.d) {u : State}
    (hu : LB p W σ S j u) : WP isa (.call fn (Verify.xmssPk p f)) u (LC p W σ S j) := by
  have hp := h.par
  have hz := h.sz
  have hn := hz.n32
  have hI' := htV_leaf hp σ j
  have hpow : 2 ^ p.hp ≤ 2 ^ 9 := Nat.pow_le_pow_right (by decide) hp.hp9
  obtain ⟨hpre, hcv, hcw⟩ := xmss_pre hp hK hW hW' hS hsl hj hu
  have g : ∀ r, r ∉ linkRegs → (u.callEntry.withRegions (xrd p σ j) [⟨S, 65536⟩, ⟨S, 0⟩]).gpr r = u.gpr r :=
    fun r h => by rw [State.withRegions_gpr, State.callEntry_gpr _ h]
  refine WP.callAny (k := xmssPkContract p) (XmssPk.xmssPk_correct hz h.t1 h.t1d hp.hp1 hp.hp9) hpre hcv
    hcw (fun s' hrd hwr hsp _ hpres hpost => ?_) (by have := XmssPk.xmssPk_sdepth_le (p := p) h.t1d; omega)
  simp only [xmssPkContract] at hpost
  rw [g .a0 (by decide), g .a1 (by decide), g .a2 (by decide), hu.a0, hu.a1, hu.a2] at hpost
  simp only [State.withRegions_mem, State.callEntry_mem, State.withRegions_sp, State.callEntry_sp, hu.db.sp] at hpost
  obtain ⟨he', hroot, hF⟩ := hpost _ _ hu.env
  refine ⟨hu.db.of_frame hn hp.m64 hrd hwr hsp (fun r hr => hpres r (by revert hr; revert r; decide)) hF
    (changes_free2 hz hK hS hW hW'), by rw [hpres _ (by decide), hu.s3], by rw [hpres _ (by decide), hu.s4],
    by rw [hpres _ (by decide), hu.s5], ?_, ⟨_, he'⟩⟩
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show (htV p σ j).2.2 < 2 ^ 64 by omega)] at hroot
  rw [hroot, hu.msg, xmss_sig hp hK hS hsl hj hu]
  simp only [htV]
  rw [htFold_succ]
  rfl

/-- The block after a layer's call. -/
abbrev nblock (p : Params) : List Instr :=
  movV .t2 p.xmssSigLen ++ ([.add .s3 .s3 .t2] : List Instr) ++ movV .t3 (2 ^ p.hp - 1) ++
    ([.logic .and .s6 .s5 .t3, .shift .srl .d .s5 .s5 p.hp, .addi .s4 .s4 1, .addi .t0 .s4 (-(p.d : Int))] :
      List Instr)

theorem nblock_wp (hp : VPar p) {j : Nat} {w : State} (hw : LC p W σ S j w) :
    WP isa (.block (nblock p)) w fun w' =>
      LI p W σ S (j + 1) w' ∧ w'.gpr .t0 = BitVec.ofNat 64 (j + 1) - BitVec.ofNat 64 p.d := by
  have hz : Sz p := ⟨hp.n, hp.len, hp.w4, hp.fam⟩
  have hn := hz.n32
  have hT' : (htV p σ j).2.1 < 2 ^ 64 := Nat.lt_of_le_of_lt (htV_tree σ j) (Tv_lt hp σ)
  have hpow : 2 ^ p.hp ≤ 2 ^ 9 := Nat.pow_le_pow_right (by decide) hp.hp9
  rw [← List.append_nil (nblock p)]
  refine next_ok hp fun w' o e3 e6 e5 e4 e0' => WP.block_nil ⟨⟨hw.db.of_frame hn hp.m64 o.rd o.wr o.sp
    (fun r hr => o.get r (by revert hr; revert r; decide)) (by rw [o.mem]; exact Frame.refl [] _)
    (fun _ h => absurd h List.not_mem_nil), ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [e3, hw.s3, addr_add, Nat.add_mul, Nat.one_mul, Nat.add_assoc]
  · rw [e4, hw.s4, BitVec.ofNat_add]
  · rw [e5, hw.s5]
    simp only [htV] at hT' ⊢
    rw [htFold_succ]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, htStep, Nat.mod_eq_of_lt hT',
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) hT')]
  · simp only [htV] at hT' ⊢
    rw [htFold_succ]
    apply BitVec.eq_of_toNat_eq
    have hmod := Nat.mod_lt (htFold p (pkF p σ) (sigH p σ) (PKs p σ) (Tv p σ) (Iv p σ) j).2.1 (Nat.two_pow_pos p.hp)
    have hp' : 2 ^ p.hp - 1 < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.lt_of_le_of_lt hpow (by decide))
    rw [e6, hw.s5, BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hT', Nat.mod_eq_of_lt hp', Nat.and_two_pow_sub_one_eq_mod]
    simp only [htStep]
    exact (Nat.mod_eq_of_lt (by omega)).symm
  · rw [o.mem, hw.msg]
  · obtain ⟨a, he⟩ := hw.env; exact ⟨a, by rw [o.mem]; exact he⟩
  · rw [e0', hw.s4, BitVec.ofNat_add]

/-- One layer. -/
theorem layer_ok {f : Shake.Fns} (h : VOk p f) (g : Verify.VFns) (hK : VG p W σ) (hW : 608 ≤ W) (hW' : W < 2 ^ 64)
    (hS : σ.gpr .a7 = S) (hsl : (σ.gpr .a6).toNat = p.sigLen) {j : Nat} (hj : j < p.d) {t : State}
    (hL : LI p W σ S j t) :
    WP isa (Verify.layerBody p f g) t fun w =>
      LI p W σ S (j + 1) w ∧ w.gpr .t0 = BitVec.ofNat 64 (j + 1) - BitVec.ofNat 64 p.d := by
  unfold Verify.layerBody
  exact WP.seq (WP.mono (lb_wp h.par hK hS hj hL) fun u hu =>
    WP.seq (WP.mono (xmss_wp h g.xmssPkName hK hW hW' hS hsl hj hu) fun w hw => nblock_wp h.par hw))

/-- The layers. -/
theorem loop_ok {f : Shake.Fns} (h : VOk p f) (g : Verify.VFns) (hK : VG p W σ) (hW : 608 ≤ W) (hW' : W < 2 ^ 64)
    (hS : σ.gpr .a7 = S) (hsl : (σ.gpr .a6).toNat = p.sigLen) {t : State} (hL : LI p W σ S 0 t) :
    WP isa (.loop (Verify.layerBody p f g) (.nonzero .t0)) t (LI p W σ S p.d) := by
  have hp := h.par
  have hd := hp.d22
  have hd1 := hp.d1
  refine WP.loop (M := isa) (Inv := fun (n : Nat) (u : State) => ∃ j, j < p.d ∧ n = p.d - j ∧ LI p W σ S j u)
    (fun n s hs => ?_) p.d t (show ∃ j, j < p.d ∧ p.d = p.d - j ∧ LI p W σ S j t from ⟨0, by omega, by omega, hL⟩)
  obtain ⟨j, hj, hn, hs⟩ := hs
  refine WP.mono (layer_ok h g hK hW hW' hS hsl hj hs) fun s' ⟨hs', h0⟩ => ?_
  rw [eval_nonzero, h0]
  by_cases e : j + 1 = p.d
  · left
    rw [e, BitVec.sub_self]
    exact ⟨rfl, e ▸ hs'⟩
  · right
    refine ⟨by rw [Option.some.injEq]; exact bne_iff_ne.mpr (sub_ne_zero' e (by omega) (by omega)),
      p.d - (j + 1), by omega, j + 1, by omega, rfl, hs'⟩

end

end VG.Proof.SlhDsa.RISCV64.VerifyTop
