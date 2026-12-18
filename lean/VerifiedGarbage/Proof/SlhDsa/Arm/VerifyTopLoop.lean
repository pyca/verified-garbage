module

-- separate module: the hypertree's layers, rebuilt only when xmssPk's contract or the lanes' blocks change

public import VerifiedGarbage.Proof.SlhDsa.Arm.VerifyTopFors
import VerifiedGarbage.Proof.Framework.Arm.RelCT
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset

/-!
# SLH-DSA on ARMv7, `verify`: the hypertree's layers

Before layer `j` (`LI`): the layer's XMSS signature's place in `r5`, `j` in
`r6`, its tree in `r8:r7` and its leaf index in `r9`, and the root below at
`oMsg`, as `htFold` gives them (`htV`). The block after FORS gives `LI` of
layer 0 (`init_ok`); a layer, its lanes' addresses (`lblock_ok`), the call
of `xmssPk` (`xmss_ok`, for any implementation verified against its
contract) and the next indices (`next_ok`: the pair shifted right by `h′`,
the leaf its low `h′` bits), the next (`layer_ok`), and the loop all `d`
(`loop_ok`). As AArch64's (`Proof/SlhDsa/AArch64/VerifyTopLoop.lean`); the
SHAKE and SHA2 parameter sets share it.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.Arm.VerifyTop

open VG VG.Arm VG.Arm.Steps
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.Arm (Layout mov addI)
open VG.Proof.SlhDsa (layerTree treeAdrs)
open VG.Proof.SlhDsa.X86_64.VerifyTop (VPar htFold htStep htFold_succ)
open VG.Proof.SlhDsa.Arm (at' scratchLen changes Env xmssPkContract)
open VG.Proof.SlhDsa.Arm.Top
open VG.Proof.SlhDsa.Arm.Blocks
open VG.Proof.SlhDsa.Arm.Sign (scrB SCR STK pairOf low_mask pair_shr)

/-- Before layer `j`, from the entry state `σ`. -/
structure LI (p : Params) (σ : State) (j : Nat) (t : State) : Prop where
  ctx : Ctx p σ t
  r5 : t.gpr .r5 = sigV σ + BitVec.ofNat 32 (p.n + p.forsSigLen + j * p.xmssSigLen)
  r6 : t.gpr .r6 = BitVec.ofNat 32 j
  pair : pairOf t = (htV p σ j).2.1
  r9 : (t.gpr .r9).toNat = (htV p σ j).2.2
  msg : bytesAt t.mem (at' (scrB σ) Layout.oMsg) p.n = (htV p σ j).1
  env : ∃ a16, Env p t.mem (scrB σ) (PKs p σ) a16

theorem htV_leaf {p : Params} (hp : VPar p) (σ : State) : ∀ j, (htV p σ j).2.2 < 2 ^ p.hp
  | 0 => Iv_lt hp σ
  | j + 1 => by
    simp only [htV]
    rw [htFold_succ]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)

theorem xoff {p : Params} (hp : VPar p) {j : Nat} (hj : j < p.d) :
    p.n + p.forsSigLen + j * p.xmssSigLen + p.xmssSigLen ≤ p.sigLen := by
  rw [hp.sigLen]; have := Nat.mul_le_mul_right p.xmssSigLen (show j + 1 ≤ p.d by omega_using [hj])
  rw [Nat.add_mul, Nat.one_mul] at this; omega_using [this]

/-- The block after FORS. -/
theorem init_ok {p : Params} (hp : VS p) {σ t : State} (ht : FP p σ t) :
    WP isa (.block (([.mov .r6 (.imm 0), mov .r5 .r10] : List Instr) ++ addI .r5 (p.n + p.forsSigLen) .r0)) t
      (LI p σ 0) := by
  rw [List.cons_append, List.cons_append, ← List.append_nil (addI .r5 (p.n + p.forsSigLen) .r0)]
  refine wp_mov (eval_imm (by decide)) fun t₁ u₁ => wp_movr fun t₂ u₂ => addI_ok (by decide) fun t₃ a₃ => WP.block_nil ?_
  have k₃ : Keep t t₃ := (upd_keep u₁).trans ((upd_keep u₂).trans a₃.keep)
  have hm : t₃.mem = t.mem := by rw [a₃.mem, u₂.mem, u₁.mem]
  have g : ∀ r ∈ [Reg.r4, .r7, .r8, .r9], t₃.gpr r = t.gpr r := fun r hr => by
    rw [a₃.other r (by revert r; decide) (by revert r; decide), u₂.other r (by revert r; decide),
      u₁.other r (by revert r; decide)]
  refine ⟨ht.ctx.of_regs k₃.rd k₃.wr k₃.sp (g .r4 (by decide)) hm, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [a₃.gpr, u₂.gpr, u₁.other _ (by decide), ht.r10, Nat.zero_mul, Nat.add_zero]
  · rw [a₃.other _ (by decide) (by decide), u₂.other _ (by decide), u₁.gpr]; rfl
  · simp only [pairOf]; rw [g .r7 (by decide), g .r8 (by decide)]; exact ht.pair
  · rw [g .r9 (by decide), ht.r9, Iv_val hp.vp]; rfl
  · rw [hm, ht.msg]; rfl
  · obtain ⟨a, he⟩ := ht.env; exact ⟨a, by rw [hm]; exact he⟩

/-! ## A layer -/

section
variable {p : Params} {σ t : State}

/-- The block before a layer's call: the lanes' addresses and the call's arguments. -/
theorem lblock_ok (hn : NOk p.n) (hK : VG p σ) (hc : Ctx p σ t) {pk a : List Byte}
    (he : Env p t.mem (scrB σ) pk a) {Q : State → Prop}
    (k : ∀ u, Ctx p σ u → Env p u.mem (scrB σ) pk (layerTree (t.gpr .r6).toNat (pairOf t)) →
      (∀ r, r ≠ .r0 → r ≠ .r1 → r ≠ .r2 → r ≠ .r3 → r ≠ .lr → u.gpr r = t.gpr r) → u.gpr .r0 = scrB σ →
      u.gpr .r1 = t.gpr .r9 → u.gpr .r2 = t.gpr .r5 → Frame (adrsRegions p.n (scrB σ)) t.mem u.mem → Q u) :
    WP isa (.block (Impl.SlhDsa.Arm.Shake.treeLanes p .r6 .r8 .r7 ++ [mov .r0 .r4, mov .r1 .r9, mov .r2 .r5])) t Q := by
  refine wp_app (treeLanes_ok hn (layer := .r6) (hi := .r8) (lo := .r7) (by decide) (by decide) (by decide)
    (hc.scr hK)) fun u₁ t₁ => ?_
  refine wp_movr fun u₂ v₂ => wp_movr fun u₃ v₃ => wp_movr fun u₄ v₄ => WP.block_nil ?_
  have hm : u₄.mem = u₁.mem := by rw [v₄.mem, v₃.mem, v₂.mem]
  have g : ∀ r, r ≠ .r0 → r ≠ .r1 → r ≠ .r2 → r ≠ .r3 → r ≠ .lr → u₄.gpr r = t.gpr r := fun r h0 h1 h2 h3 hl => by
    rw [v₄.other _ h2, v₃.other _ h1, v₂.other _ h0, t₁.gpr r h0 h1 h2 h3 hl]
  have kk : Keep t u₄ := t₁.keep.trans ((upd_keep v₂).trans ((upd_keep v₃).trans (upd_keep v₄)))
  refine k u₄ (hc.of_frame hn.le hK kk.rd kk.wr kk.sp (g _ (by decide) (by decide) (by decide) (by decide) (by decide))
      (by rw [hm]; exact t₁.frame) (adrs_free hn.le σ))
    ?_ g ?_ ?_ ?_ (by rw [hm]; exact t₁.frame)
  · rw [hm]; exact env_of hn (fun k hk => ⟨he.seedA k hk, he.seedB k hk⟩) he.mid t₁.frame t₁.lanes
  · rw [v₄.other _ (by decide), v₃.other _ (by decide), v₂.gpr, t₁.gpr _ (by decide) (by decide) (by decide)
      (by decide) (by decide), hc.r4]
  · rw [v₄.other _ (by decide), v₃.gpr, v₂.other _ (by decide), t₁.gpr _ (by decide) (by decide) (by decide)
      (by decide) (by decide)]
  · rw [v₄.gpr, v₃.other _ (by decide), v₂.other _ (by decide), t₁.gpr _ (by decide) (by decide) (by decide)
      (by decide) (by decide)]

end

/-- What the block after a layer's call leaves: the next signature's place,
the pair shifted right by `h′`, the next leaf, the counter and Z. -/
structure NextPost (p : Params) (u w : State) : Prop where
  gpr : ∀ r, r ≠ .r0 → r ≠ .r5 → r ≠ .r6 → r ≠ .r7 → r ≠ .r8 → r ≠ .r9 → w.gpr r = u.gpr r
  mem : w.mem = u.mem
  sp : w.sp = u.sp
  rd : w.rd = u.rd
  wr : w.wr = u.wr
  r5 : w.gpr .r5 = u.gpr .r5 + BitVec.ofNat 32 p.xmssSigLen
  pair : pairOf w = pairOf u / 2 ^ p.hp
  r9 : (w.gpr .r9).toNat = pairOf u % 2 ^ p.hp
  r6 : w.gpr .r6 = u.gpr .r6 + 1
  z : w.z = (u.gpr .r6 + 1 - BitVec.ofNat 32 p.d == 0)

/-- The block after a layer's call. -/
theorem next_ok {p : Params} (h1 : 1 ≤ p.hp) (h9 : p.hp ≤ 9) (hd : encodable (BitVec.ofNat 32 p.d) = true) {u : State} :
    WP isa (.block (addI .r5 p.xmssSigLen .r0 ++
      ([.mov .r9 (.shifted .r7 .lsl (32 - p.hp)), .mov .r9 (.shifted .r9 .lsr (32 - p.hp)),
        .mov .r7 (.shifted .r7 .lsr p.hp), .dp .orr .r7 .r7 (.shifted .r8 .lsl (32 - p.hp)),
        .mov .r8 (.shifted .r8 .lsr p.hp), .dp .add .r6 .r6 (.imm 1), .cmp .r6 (.imm (BitVec.ofNat 32 p.d))] :
          List Instr))) u
      (NextPost p u) := by
  have hk : 1 ≤ 32 - p.hp ∧ 32 - p.hp ≤ 31 := by omega_using [h1, h9]
  have hk' : 1 ≤ p.hp ∧ p.hp ≤ 31 := by omega_using [h1, h9]
  refine addI_ok (by decide) fun s₁ a₁ => ?_
  refine wp_mov (eval_lsl hk) fun s₂ u₂ => wp_mov (eval_lsr hk) fun s₃ u₃ => wp_mov (eval_lsr hk') fun s₄ u₄ =>
    wp_dp (op := .orr) (eval_lsl hk) fun s₅ u₅ => wp_mov (eval_lsr hk') fun s₆ u₆ =>
    wp_dp (op := .add) (eval_imm (by decide)) fun s₇ u₇ => wp_cmp (eval_imm hd) fun s₈ g₈ f₈ => WP.block_nil ?_
  have L := (u.gpr .r7).isLt
  have e7 : (u.gpr .r7).toNat = pairOf u % 2 ^ 32 := by
    simp only [pairOf]; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt L]
  have g7 : s₁.gpr .r7 = u.gpr .r7 := a₁.other _ (by decide) (by decide)
  have g8 : s₁.gpr .r8 = u.gpr .r8 := a₁.other _ (by decide) (by decide)
  obtain ⟨p₁, p₂⟩ := pair_shr (u.gpr .r8) (u.gpr .r7) hk'
  refine ⟨fun r h0 h5 h6 h7 h8 h9 => ?_, by rw [f₈.mem, u₇.mem, u₆.mem, u₅.mem, u₄.mem, u₃.mem, u₂.mem, a₁.mem],
    by rw [f₈.sp, u₇.sp, u₆.sp, u₅.sp, u₄.sp, u₃.sp, u₂.sp, a₁.keep.sp],
    by rw [f₈.rd, u₇.rd, u₆.rd, u₅.rd, u₄.rd, u₃.rd, u₂.rd, a₁.keep.rd],
    by rw [f₈.wr, u₇.wr, u₆.wr, u₅.wr, u₄.wr, u₃.wr, u₂.wr, a₁.keep.wr], ?_, ?_, ?_, ?_, ?_⟩
  · rw [g₈, u₇.other _ h6, u₆.other _ h8, u₅.other _ h7, u₄.other _ h7, u₃.other _ h9, u₂.other _ h9,
      a₁.other _ h5 h0]
  · rw [g₈, u₇.other _ (by decide), u₆.other _ (by decide), u₅.other _ (by decide), u₄.other _ (by decide),
      u₃.other _ (by decide), u₂.other _ (by decide), a₁.gpr]
  · have r8' : s₈.gpr .r8 = u.gpr .r8 >>> p.hp := by
      rw [g₈, u₇.other _ (by decide), u₆.gpr, u₅.other _ (by decide), u₄.other _ (by decide), u₃.other _ (by decide),
        u₂.other _ (by decide), g8]
    have r7' : s₈.gpr .r7 = (u.gpr .r7 >>> p.hp) ||| (u.gpr .r8 <<< (32 - p.hp)) := by
      rw [g₈, u₇.other _ (by decide), u₆.other _ (by decide), u₅.gpr]
      simp only [dpAp]
      rw [u₄.gpr, u₄.other (r := .r8) (by decide), u₃.other (r := .r7) (by decide), u₃.other (r := .r8) (by decide),
        u₂.other (r := .r7) (by decide), u₂.other (r := .r8) (by decide), g7, g8]
    simp only [pairOf]
    rw [r8', r7', p₁, p₂]
    exact Nat.div_add_mod' _ _
  · rw [g₈, u₇.other _ (by decide), u₆.other _ (by decide), u₅.other _ (by decide), u₄.other _ (by decide), u₃.gpr,
      u₂.gpr, g7, low_mask _ hk', e7, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega_using [h9]))]
  · rw [g₈, u₇.gpr, u₆.other _ (by decide), u₅.other _ (by decide), u₄.other _ (by decide), u₃.other _ (by decide),
      u₂.other _ (by decide), a₁.other _ (by decide) (by decide)]
    rfl
  · rw [f₈.z, u₇.gpr, u₆.other _ (by decide), u₅.other _ (by decide), u₄.other _ (by decide), u₃.other _ (by decide),
      u₂.other _ (by decide), a₁.other _ (by decide) (by decide)]
    rfl

/-- `ofNat a - ofNat b` is zero just when `a = b`, below `2³²`. -/
theorem sub_beq' {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    (BitVec.ofNat 32 a - BitVec.ofNat 32 b == 0) = decide (a = b) := by
  rw [sub_beq_zero, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  constructor
  · intro e; have := congrArg BitVec.toNat e
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this; exact this
  · intro e; rw [e]

theorem ofNat_succ32 (j : Nat) : BitVec.ofNat 32 j + 1 = BitVec.ofNat 32 (j + 1) := by
  rw [BitVec.ofNat_add]; rfl

/-! ## The call of `xmssPk` -/

/-- At a layer's call of `xmssPk`. -/
structure LB (p : Params) (σ : State) (j : Nat) (u : State) : Prop where
  ctx : Ctx p σ u
  env : Env p u.mem (scrB σ) (PKs p σ) (layerTree j (htV p σ j).2.1)
  r0 : u.gpr .r0 = scrB σ
  r1 : (u.gpr .r1).toNat = (htV p σ j).2.2
  r2 : u.gpr .r2 = sigV σ + BitVec.ofNat 32 (p.n + p.forsSigLen + j * p.xmssSigLen)
  r5 : u.gpr .r5 = sigV σ + BitVec.ofNat 32 (p.n + p.forsSigLen + j * p.xmssSigLen)
  r6 : u.gpr .r6 = BitVec.ofNat 32 j
  pair : pairOf u = (htV p σ j).2.1
  msg : bytesAt u.mem (at' (scrB σ) Layout.oMsg) p.n = (htV p σ j).1

theorem lb_ok {p : Params} (hp : VS p) {σ t : State} (hK : VG p σ) {j : Nat} (hj : j < p.d) (hL : LI p σ j t) :
    WP isa (.block (Impl.SlhDsa.Arm.Shake.treeLanes p .r6 .r8 .r7 ++ [mov .r0 .r4, mov .r1 .r9, mov .r2 .r5])) t
      (LB p σ j) := by
  have hn := hp.nv
  have hd := hp.vp.d22
  obtain ⟨a, he⟩ := hL.env
  refine lblock_ok hn hK hL.ctx he fun u hcu heu hgu h0 h1 h2 hfu => ?_
  have g : ∀ r ∈ [Reg.r5, .r6, .r7, .r8], u.gpr r = t.gpr r := fun r hr =>
    hgu r (by revert r; decide) (by revert r; decide) (by revert r; decide) (by revert r; decide) (by revert r; decide)
  rw [hL.r6, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [hj, hd]), hL.pair] at heu
  refine ⟨hcu, heu, h0, by rw [h1, hL.r9], by rw [h2, hL.r5], by rw [g .r5 (by decide), hL.r5],
    by rw [g .r6 (by decide), hL.r6], by simp only [pairOf]; rw [g .r7 (by decide), g .r8 (by decide)]; exact hL.pair, ?_⟩
  rw [bytesAt_frame hfu (adrsRegions_disj hn.le _ (by rw [oMsg_eq, oA_eq]; omega_using [hn.le])) (by omega_using [hn.le])]
  exact hL.msg

/-- The call of `xmssPk`: its precondition, narrowed to the layer's XMSS
signature and `scratch`. -/
theorem xmss_pre {p : Params} (hp : VS p) {σ u : State} (hK : VG p σ) (hsl : sigL σ = p.sigLen)
    {j : Nat} (hj : j < p.d) (hu : LB p σ j u) :
    (xmssPkContract p).pre (u.callEntry.withRegions
      [⟨at' (sigV σ) (p.n + p.forsSigLen + j * p.xmssSigLen), p.xmssSigLen⟩] (wrs σ)) ∧
    Covers ([⟨at' (sigV σ) (p.n + p.forsSigLen + j * p.xmssSigLen), p.xmssSigLen⟩] ++ wrs σ) (u.rd ++ u.wr) ∧
    Covers (wrs σ) u.wr := by
  have hg : ∀ r, r ∉ linkRegs → (u.callEntry.withRegions
      [⟨at' (sigV σ) (p.n + p.forsSigLen + j * p.xmssSigLen), p.xmssSigLen⟩] (wrs σ)).gpr r = u.gpr r :=
    fun r h => by rw [State.withRegions_gpr, State.callEntry_gpr _ h]
  obtain ⟨hcv, hcw, -⟩ := part_ok hK hu.ctx hsl (xoff hp.vp hj) hp.vp.xpos
  refine ⟨⟨?_, ⟨_, _, by rw [State.withRegions_mem, State.callEntry_mem, hg _ (by decide), hu.r0]; exact hu.env⟩,
    by rw [hg _ (by decide), hu.r1]; exact htV_leaf hp.vp σ j⟩, hcv, hcw⟩
  rw [hg _ (by decide), hu.r0]
  exact regions_of hK hu.ctx hsl (xoff hp.vp hj) hp.vp.xpos (by rw [hg _ (by decide), hu.r2])

/-- The layer's XMSS signature, at the call of `xmssPk`. -/
theorem xmss_sig {p : Params} (hp : VS p) {σ u : State} (hK : VG p σ) (hsl : sigL σ = p.sigLen)
    {j : Nat} (hj : j < p.d) (hu : LB p σ j u) :
    bytesAt u.mem (State.addr (u.gpr .r2)) p.xmssSigLen = chunk (sigH p σ) p.xmssSigLen j := by
  have hsl31 := hp.vp.sigLt
  have hoff := xoff hp.vp hj
  obtain ⟨-, -, -, hdo, hao, hst⟩ := part_ok hK hu.ctx hsl hoff hp.vp.xpos
  rw [hu.r2, hao, hu.ctx.bytes_out (by omega_using [hsl31, hoff]) hdo hst.symm, sigH,
    Sign.chunk_bytesAt _ _ hj, ofNat_add', Nat.mul_comm p.xmssSigLen j]

/-- After a layer's call of `xmssPk`. -/
structure LC (p : Params) (σ : State) (j : Nat) (w : State) : Prop where
  ctx : Ctx p σ w
  r5 : w.gpr .r5 = sigV σ + BitVec.ofNat 32 (p.n + p.forsSigLen + j * p.xmssSigLen)
  r6 : w.gpr .r6 = BitVec.ofNat 32 j
  pair : pairOf w = (htV p σ j).2.1
  msg : bytesAt w.mem (at' (scrB σ) Layout.oMsg) p.n = (htV p σ (j + 1)).1
  env : ∃ a16, Env p w.mem (scrB σ) (PKs p σ) a16

/-- The call of `xmssPk`, for any implementation verified against its contract. -/
theorem xmss_ok {p : Params} (hp : VS p) {c : Prog isa} (hv : Verified Arm.target c (xmssPkContract p))
    (hcn : c.noFrames = true) (fn : String) {σ u : State} (hK : VG p σ) (hsl : sigL σ = p.sigLen)
    {j : Nat} (hj : j < p.d) (hu : LB p σ j u) : WP isa (.call fn c) u (LC p σ j) := by
  have hn32 := hp.nv.le
  obtain ⟨hpre, hcv, hcw⟩ := xmss_pre hp hK hsl hj hu
  refine WP.callCalls hv.1 hpre hcv hcw (fun s' hrd hwr hsp _ hpres _ hpost => ?_) hcn
  simp only [xmssPkContract, State.withRegions_mem, State.callEntry_mem, State.withRegions_gpr] at hpost
  rw [State.callEntry_gpr u (r := .r0) (by decide), State.callEntry_gpr u (r := .r1) (by decide),
    State.callEntry_gpr u (r := .r2) (by decide), hu.r0] at hpost
  obtain ⟨he, hroot, hF⟩ := hpost _ _ hu.env
  rw [xmss_sig hp hK hsl hj hu, hu.r1, hu.msg] at hroot
  have g : ∀ r ∈ [Reg.r4, .r5, .r6, .r7, .r8], s'.gpr r = u.gpr r := fun r hr =>
    hpres r (by revert r; decide) (by revert r; decide)
  refine ⟨hu.ctx.of_frame hn32 hK hrd hwr hsp (g .r4 (by decide)) hF (changes_free hn32),
    by rw [g .r5 (by decide), hu.r5], by rw [g .r6 (by decide), hu.r6],
    by simp only [pairOf]; rw [g .r7 (by decide), g .r8 (by decide)]; exact hu.pair, ?_, ⟨_, he⟩⟩
  rw [hroot]
  simp only [htV]
  rw [htFold_succ]
  rfl

/-! ## The layers -/

/-- What the layers need of the parameter set beyond `VS`. -/
theorem enc_d {p : Params} (hp : p = shake_128s ∨ p = shake_128f ∨ p = shake_256s ∨ p = sha2_128s) :
    encodable (BitVec.ofNat 32 p.d) = true := by
  rcases hp with rfl | rfl | rfl | rfl <;> decide

/-- One layer. -/
theorem layer_ok {p : Params} (hp : VS p) (hd : encodable (BitVec.ofNat 32 p.d) = true) {f : Impl.SlhDsa.Arm.Shake.Fns}
    (g : Impl.SlhDsa.Arm.Verify.VFns)
    (hv : Verified Arm.target (Impl.SlhDsa.Arm.Verify.xmssPk p f) (xmssPkContract p))
    (hcn : (Impl.SlhDsa.Arm.Verify.xmssPk p f).noFrames = true) {σ t : State} (hK : VG p σ)
    (hsl : sigL σ = p.sigLen) {j : Nat} (hj : j < p.d) (hL : LI p σ j t) :
    WP isa (Impl.SlhDsa.Arm.Verify.layerBody p f g) t fun w => LI p σ (j + 1) w ∧ w.z = decide (j + 1 = p.d) := by
  have hd22 := hp.vp.d22
  unfold Impl.SlhDsa.Arm.Verify.layerBody
  refine WP.seq (WP.mono (lb_ok hp hK hj hL) fun u hu => ?_)
  refine WP.seq (WP.mono (xmss_ok hp hv hcn _ hK hsl hj hu) fun s' hs' => ?_)
  refine WP.mono (next_ok hp.vp.hp1 hp.vp.hp9 hd) fun w hw => ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact hs'.ctx.of_regs hw.rd hw.wr hw.sp (hw.gpr _ (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)) hw.mem
  · rw [hw.r5, hs'.r5, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_mul, Nat.one_mul, ← Nat.add_assoc]
  · rw [hw.r6, hs'.r6, ofNat_succ32]
  · rw [hw.pair, hs'.pair]
    simp only [htV]
    rw [htFold_succ]
    simp only [htStep, Nat.shiftRight_eq_div_pow]
  · rw [hw.r9, hs'.pair]
    simp only [htV]
    rw [htFold_succ]
    rfl
  · rw [hw.mem]; exact hs'.msg
  · obtain ⟨a, he⟩ := hs'.env; exact ⟨a, by rw [hw.mem]; exact he⟩
  · rw [hw.z, hs'.r6, ofNat_succ32, sub_beq' (by omega_using [hj, hd22]) (by omega_using [hd22])]

/-- The layers. -/
theorem loop_ok {p : Params} (hp : VS p) (hd : encodable (BitVec.ofNat 32 p.d) = true) {f : Impl.SlhDsa.Arm.Shake.Fns}
    (g : Impl.SlhDsa.Arm.Verify.VFns)
    (hv : Verified Arm.target (Impl.SlhDsa.Arm.Verify.xmssPk p f) (xmssPkContract p))
    (hcn : (Impl.SlhDsa.Arm.Verify.xmssPk p f).noFrames = true) {σ t : State} (hK : VG p σ)
    (hsl : sigL σ = p.sigLen) (hL : LI p σ 0 t) :
    WP isa (.loop (Impl.SlhDsa.Arm.Verify.layerBody p f g) .ne) t (LI p σ p.d) := by
  have hd1 := hp.vp.d1
  refine WP.loop (M := isa) (Inv := fun (n : Nat) (u : State) => ∃ j, j < p.d ∧ n = p.d - j ∧ LI p σ j u)
    (fun n s hs => ?_) p.d t ⟨0, by omega_using [hd1], by omega_using [], hL⟩
  obtain ⟨j, hj, hn, hs⟩ := hs
  refine WP.mono (layer_ok hp hd g hv hcn hK hsl hj hs) fun s' ⟨hs', hz⟩ => ?_
  by_cases e : j + 1 = p.d
  · left
    refine ⟨by show some (!s'.z) = some false; rw [hz, decide_eq_true e]; rfl, e ▸ hs'⟩
  · right
    refine ⟨by show some (!s'.z) = some true; rw [hz, decide_eq_false e]; rfl, p.d - (j + 1),
      by omega_using [hn, hj], j + 1, by omega_using [hj, e], rfl, hs'⟩

end VG.Proof.SlhDsa.Arm.VerifyTop
