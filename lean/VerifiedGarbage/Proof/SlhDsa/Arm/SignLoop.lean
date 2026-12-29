module

-- separate module: the hypertree's layers, rebuilt only when xmssTree's contract or the lanes' blocks change

import VerifiedGarbage.Proof.Framework.Arm.KeepFp
public import VerifiedGarbage.Proof.SlhDsa.Arm.SignCalls
public import VerifiedGarbage.Proof.SlhDsa.Arm.SignIdx
public import VerifiedGarbage.Proof.SlhDsa.SignTopSpec
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset

/-!
# SLH-DSA on ARMv7, `sign`: the hypertree's layers

Layer `j` (`Shake.layerBody`, in `r6`) of the hypertree, from `LI`: the
lanes' layer and tree addresses, of the tree `r8:r7` (`lblock_ok`); the call
of `xmssTree`, signing the root of the layer below (at `oMsg`) by the leaf
`r9` to the next XMSS signature (`r5`), its root to `oMsg`; then the next
signature's place, the next layer's indices (the pair shifted right by
`h′`, the leaf its low `h′` bits) and the counter, with Z set after the last
(`next_ok`): `LI` of layer `j + 1` (`layer_ok`), and the loop (`loop_ok`).
Then the epilogue (`epi_ok`). As AArch64's (`Proof/SlhDsa/AArch64/SignLoop.lean`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.Arm.Sign

open VG VG.Arm VG.Arm.Steps
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.Arm (Layout mov addI)
open VG.Proof.SlhDsa (layerTree treeAdrs)
open VG.Proof.SlhDsa.Arm (at' scratchLen changes Env xmssContract)
open VG.Proof.SlhDsa.Arm.Top
open VG.Proof.SlhDsa.Arm.Blocks
open VG.Proof.SlhDsa.X86_64.SignTop (hsFold hsSig hsStep hsFold_succ hsFold_leaf)

/-- What the layers need of the parameter set. -/
structure LP (p : Params) : Prop where
  nv : NOk p.n
  hp1 : 1 ≤ p.hp
  hp9 : p.hp ≤ 9
  d1 : 1 ≤ p.d
  d22 : p.d ≤ 22
  xpos : 0 < p.xmssSigLen
  sigLen : p.sigLen = p.n + p.forsSigLen + p.d * p.xmssSigLen
  sigLt : p.sigLen < 2 ^ 31

/-- A value below 256 is an immediate. -/
theorem enc_small {v : Nat} (h : v < 256) : encodable (BitVec.ofNat 32 v) = true := by
  have := encodable_chunk (c := v) (sh := 0) h rfl (by omega_using [h])
  rwa [Nat.pow_zero, Nat.mul_one] at this

/-! ## The lanes' addresses -/

theorem adrs_free {p : Params} (hn : p.n ≤ 32) (σ : State) : ∀ r ∈ adrsRegions p.n (scrB σ), Free p σ r := by
  intro r hr
  simp only [adrsRegions, List.mem_flatMap, List.mem_range, List.mem_map] at hr
  obtain ⟨k, hk, b, hb, rfl⟩ := hr
  have := laneAdrs_lt (n := p.n) hn hk hb
  exact .inl ⟨Scr.sub _ (by omega_using [this]),
    Offset.disjoint _ (by rw [oTop_eq]; omega_using [this]) (by omega_using [this]) (by rw [oTop_eq]; omega_using [])⟩

section
variable {p : Params} {σ t : State}

/-- The block before a layer's call: the lanes' addresses and the call's arguments. -/
theorem lblock_ok (hn : NOk p.n) (hK : SG p σ) (hc : Ctx p σ t) {pk a : List Byte}
    (he : Env p t.mem (scrB σ) pk a) {Q : State → Prop}
    (k : ∀ u, Ctx p σ u → Env p u.mem (scrB σ) pk (layerTree (t.gpr .r6).toNat (pairOf t)) →
      (∀ r, r ≠ .r0 → r ≠ .r1 → r ≠ .r2 → r ≠ .r3 → r ≠ .r12 → r ≠ .lr → u.gpr r = t.gpr r) → u.gpr .r0 = scrB σ →
      u.gpr .r1 = t.gpr .r9 → u.gpr .r2 = t.gpr .r5 → Frame (adrsRegions p.n (scrB σ)) t.mem u.mem → Q u) :
    WP isa (Impl.SlhDsa.Arm.Shake.layerArgs p) t Q := by
  refine WP.seq (WP.mono (treeLanes_ok hn (layer := .r6) (hi := .r8) (lo := .r7) (by decide) (by decide) (by decide)
    (hc.scr hK)) fun u₁ t₁ => ?_)
  refine wp_movr fun u₂ v₂ => wp_movr fun u₃ v₃ => wp_movr fun u₄ v₄ => WP.block_nil ?_
  have hm : u₄.mem = u₁.mem := by rw [v₄.mem, v₃.mem, v₂.mem]
  have g : ∀ r, r ≠ .r0 → r ≠ .r1 → r ≠ .r2 → r ≠ .r3 → r ≠ .r12 → r ≠ .lr → u₄.gpr r = t.gpr r :=
    fun r h0 h1 h2 h3 h12 hl => by rw [v₄.other _ h2, v₃.other _ h1, v₂.other _ h0, t₁.gpr r h0 h1 h2 h3 h12 hl]
  have kk : Kp t u₄ := t₁.keep.trans (Kp.of ((upd_keep v₂).trans ((upd_keep v₃).trans (upd_keep v₄))))
  refine k u₄ (hc.of_frame hn.le hK kk.rd kk.wr kk.sp (g _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (g _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by rw [hm]; exact t₁.frame) (adrs_free hn.le σ))
    ?_ g ?_ ?_ ?_ (by rw [hm]; exact t₁.frame)
  · rw [hm]; exact env_of hn (fun k hk => ⟨he.seedA k hk, he.seedB k hk⟩) he.mid t₁.frame t₁.lanes
  · rw [v₄.other _ (by decide), v₃.other _ (by decide), v₂.gpr, t₁.gpr _ (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), hc.r4]
  · rw [v₄.other _ (by decide), v₃.gpr, v₂.other _ (by decide), t₁.gpr _ (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)]
  · rw [v₄.gpr, v₃.other _ (by decide), v₂.other _ (by decide), t₁.gpr _ (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)]

end

/-! ## The block after a layer's call -/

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

theorem next_ok {p : Params} (hp : LP p) (hd : encodable (BitVec.ofNat 32 p.d) = true) {u : State} :
    WP isa (.block (addI .r5 p.xmssSigLen .r0 ++
      ([.mov .r9 (.shifted .r7 .lsl (32 - p.hp)), .mov .r9 (.shifted .r9 .lsr (32 - p.hp)),
        .mov .r7 (.shifted .r7 .lsr p.hp), .dp .orr .r7 .r7 (.shifted .r8 .lsl (32 - p.hp)),
        .mov .r8 (.shifted .r8 .lsr p.hp), .dp .add .r6 .r6 (.imm 1), .cmp .r6 (.imm (BitVec.ofNat 32 p.d))] : List Instr))) u
      (NextPost p u) := by
  have h1 := hp.hp1
  have h9 := hp.hp9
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

/-! ## The layers -/

theorem adrs_sub {n : Nat} (hn : n ≤ 32) (σ : State) : ∀ r ∈ adrsRegions n (scrB σ), Region.Sub r (SCR σ) := by
  intro r hr
  simp only [adrsRegions, List.mem_flatMap, List.mem_range, List.mem_map] at hr
  obtain ⟨k, hk, b, hb, rfl⟩ := hr
  have := laneAdrs_lt (n := n) hn hk hb
  exact Scr.sub _ (by omega_using [this])

/-- `ofNat a - ofNat b` is zero just when `a = b`, below `2³²`. -/
theorem sub_beq {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    (BitVec.ofNat 32 a - BitVec.ofNat 32 b == 0) = decide (a = b) := by
  by_cases e : a = b
  · subst e; simp
  · have : BitVec.ofNat 32 a - BitVec.ofNat 32 b ≠ 0 := by
      intro h
      have h' : BitVec.ofNat 32 a = BitVec.ofNat 32 b := by
        have := congrArg (· + BitVec.ofNat 32 b) h
        simpa [BitVec.sub_add_cancel] using this
      have := congrArg BitVec.toNat h'
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
      exact e this
    simp only [e, decide_false]
    exact beq_eq_false_iff_ne.mpr this

theorem ofNat_succ32 (j : Nat) : BitVec.ofNat 32 j + 1 = BitVec.ofNat 32 (j + 1) := by
  rw [BitVec.ofNat_add]; rfl

/-- `SK.seed` and `PK.seed` of the entry state. -/
abbrev sk0 (p : Params) (σ : State) : List Byte := chunk (skB p σ) p.n 0
abbrev pk2 (p : Params) (σ : State) : List Byte := chunk (skB p σ) p.n 2

/-- Before layer `j`, from the entry state `σ`, with FORS's public key `M₀`,
the indices `T₀` and `I₀`, and the signature so far `pre` (`R` and FORS's). -/
structure LI (p : Params) (σ : State) (pre M₀ : List Byte) (T₀ I₀ j : Nat) (t : State) : Prop where
  ctx : Ctx p σ t
  r5 : t.gpr .r5 = sigB σ + BitVec.ofNat 32 (p.n + p.forsSigLen + j * p.xmssSigLen)
  r6 : t.gpr .r6 = BitVec.ofNat 32 j
  pair : pairOf t = (hsFold p M₀ (sk0 p σ) (pk2 p σ) T₀ I₀ j).2.1
  r9 : (t.gpr .r9).toNat = (hsFold p M₀ (sk0 p σ) (pk2 p σ) T₀ I₀ j).2.2
  msg : bytesAt t.mem (at' (scrB σ) Layout.oMsg) p.n = (hsFold p M₀ (sk0 p σ) (pk2 p σ) T₀ I₀ j).1
  sig : bytesAt t.mem (State.addr (sigB σ)) (p.n + p.forsSigLen + j * p.xmssSigLen) =
    pre ++ (List.range j).flatMap (hsSig p M₀ (sk0 p σ) (pk2 p σ) T₀ I₀)
  env : ∃ a16, Env p t.mem (scrB σ) (pk2 p σ) a16

section
variable {p : Params} {σ t : State}

/-- One layer. -/
theorem layer_ok (hP : LP p) (hd : encodable (BitVec.ofNat 32 p.d) = true) {f : Impl.SlhDsa.Arm.Shake.Fns}
    (hx : Verified Arm.target (Impl.SlhDsa.Arm.Shake.xmssCode p f) (xmssContract p))
    (hxn : (Impl.SlhDsa.Arm.Shake.xmssCode p f).noFrames = true)
    (hK : SG p σ) {pre M₀ : List Byte} {T₀ I₀ j : Nat} (hI : I₀ < 2 ^ p.hp) (hj : j < p.d)
    (hL : LI p σ pre M₀ T₀ I₀ j t) :
    WP isa (Impl.SlhDsa.Arm.Shake.layerBody p f) t fun w =>
      LI p σ pre M₀ T₀ I₀ (j + 1) w ∧ w.z = decide (j + 1 = p.d) := by
  have hn := hP.nv
  have hn32 := hn.le
  have hd22 := hP.d22
  have hsl := hP.sigLt
  have hf := hK.f_sig
  obtain ⟨a, he⟩ := hL.env
  have hI' := hsFold_leaf p (M := M₀) (skSeed := sk0 p σ) (pkSeed := pk2 p σ) (idxTree := T₀) hI j
  have hpow : 2 ^ p.hp ≤ 2 ^ 9 := Nat.pow_le_pow_right (by decide) hP.hp9
  have hoff : p.n + p.forsSigLen + j * p.xmssSigLen + p.xmssSigLen ≤ p.sigLen := by
    rw [hP.sigLen]; have := Nat.mul_le_mul_right p.xmssSigLen (show j + 1 ≤ p.d by omega_using [hj])
    rw [Nat.add_mul, Nat.one_mul] at this; omega_using [this]
  have hj32 : j < 2 ^ 32 := by omega_using [hj, hd22]
  unfold Impl.SlhDsa.Arm.Shake.layerBody
  refine WP.seq (lblock_ok hn hK hL.ctx he fun u hcu heu hgu h0 h1 h2 hfu => ?_)
  rw [hL.r6, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hj32, hL.pair] at heu
  have hu1 : (u.gpr .r1).toNat = (hsFold p M₀ (sk0 p σ) (pk2 p σ) T₀ I₀ j).2.2 := by rw [h1, hL.r9]
  refine WP.seq (xmssCall_ok hn32 hx hxn hK hcu h0 (by rw [hu1]; omega_using [hI', hpow])
    (off := p.n + p.forsSigLen + j * p.xmssSigLen) (by rw [h2, hL.r5]) hoff hP.xpos heu
    fun s' hcs hpres he' hroot hsig hF => ?_)
  have g : ∀ r ∈ [Reg.r5, .r6, .r7, .r8, .r9], s'.gpr r = t.gpr r := fun r hr => by
    rw [hpres r (by revert r; decide) (by revert r; decide), hgu r (by revert r; decide) (by revert r; decide)
      (by revert r; decide) (by revert r; decide) (by revert r; decide) (by revert r; decide)]
  have pt : pairOf s' = pairOf t := by simp only [pairOf, g .r7 (by decide), g .r8 (by decide)]
  refine WP.mono (next_ok hP hd) fun w hw => ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact hcs.of_regs hw.rd hw.wr hw.sp (hw.gpr _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (hw.gpr _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) hw.mem
  · rw [hw.r5, g .r5 (by decide), hL.r5, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_mul, Nat.one_mul,
      ← Nat.add_assoc]
  · rw [hw.r6, g .r6 (by decide), hL.r6, ofNat_succ32]
  · rw [hw.pair, pt, hL.pair, hsFold_succ]
    simp only [hsStep, Nat.shiftRight_eq_div_pow]
  · rw [hw.r9, pt, hL.pair, hsFold_succ]; rfl
  · rw [hw.mem, hroot, hsFold_succ]; rfl
  · -- the signature
    have hpre : Region.Sub ⟨State.addr (sigB σ), p.n + p.forsSigLen + j * p.xmssSigLen⟩ (SIG p σ) :=
      Region.sub_prefix (by omega_using [hoff])
    have hsg1 : bytesAt s'.mem (State.addr (sigB σ)) (p.n + p.forsSigLen + j * p.xmssSigLen) =
        pre ++ (List.range j).flatMap (hsSig p M₀ (sk0 p σ) (pk2 p σ) T₀ I₀) := by
      rw [bytesAt_frame hF (fun r hr => ?_) (by omega_using [hoff, hsl]),
        bytesAt_frame hfu (fun r hr => (hK.sig_scr.sub_left hpre).sub_right (adrs_sub hn32 σ r hr))
          (by omega_using [hoff, hsl]), hL.sig]
      rcases List.mem_append.mp hr with hr | hr
      · exact (hK.sig_scr.sub_left hpre).sub_right (changes_in hn32 r hr).1
      · simp only [List.mem_singleton] at hr; subst hr
        exact Offset.base_disjoint _ (Nat.le_refl _) (by omega_using [hoff, hsl])
    have hsg2 : bytesAt s'.mem (at' (sigB σ) (p.n + p.forsSigLen + j * p.xmssSigLen)) p.xmssSigLen =
        hsSig p M₀ (sk0 p σ) (pk2 p σ) T₀ I₀ j := by
      have hmu : bytesAt u.mem (at' (scrB σ) Layout.oMsg) p.n = (hsFold p M₀ (sk0 p σ) (pk2 p σ) T₀ I₀ j).1 := by
        rw [bytesAt_frame hfu (fun r hr => ?_) (by omega_using [hn32])]
        · exact hL.msg
        simp only [adrsRegions, List.mem_flatMap, List.mem_range, List.mem_map] at hr
        obtain ⟨k, hk, b, hb, rfl⟩ := hr
        have := laneAdrs_lt (n := p.n) hn32 hk hb
        exact Offset.disjoint _ (by rw [oMsg_eq]; omega_using [this, hn32]) (by rw [oMsg_eq]; omega_using [hn32])
          (by omega_using [this])
      rw [hsig (by rw [hu1]; exact hI'), hu1, hmu]
      rfl
    rw [hw.mem, Nat.add_mul, Nat.one_mul, ← Nat.add_assoc, bytesAt_add, hsg1]
    rw [show State.addr (sigB σ) + BitVec.ofNat 64 (p.n + p.forsSigLen + j * p.xmssSigLen) =
      at' (sigB σ) (p.n + p.forsSigLen + j * p.xmssSigLen) from rfl, hsg2, List.range_succ, List.flatMap_append,
      List.flatMap_singleton, List.append_assoc]
  · exact ⟨_, by rw [hw.mem]; exact he'⟩
  · rw [hw.z, g .r6 (by decide), hL.r6, ofNat_succ32,
      sub_beq (by omega_using [hj, hd22]) (by omega_using [hd22])]

/-- The layers. -/
theorem loop_ok (hP : LP p) (hd : encodable (BitVec.ofNat 32 p.d) = true) {f : Impl.SlhDsa.Arm.Shake.Fns}
    (hx : Verified Arm.target (Impl.SlhDsa.Arm.Shake.xmssCode p f) (xmssContract p))
    (hxn : (Impl.SlhDsa.Arm.Shake.xmssCode p f).noFrames = true)
    (hK : SG p σ) {pre M₀ : List Byte} {T₀ I₀ : Nat} (hI : I₀ < 2 ^ p.hp) (hL : LI p σ pre M₀ T₀ I₀ 0 t) :
    WP isa (.loop (Impl.SlhDsa.Arm.Shake.layerBody p f) .ne) t (LI p σ pre M₀ T₀ I₀ p.d) := by
  have hd1 := hP.d1
  refine WP.loop (M := isa) (Inv := fun (n : Nat) (u : State) => ∃ j, j < p.d ∧ n = p.d - j ∧ LI p σ pre M₀ T₀ I₀ j u)
    (fun n s hs => ?_) p.d t ⟨0, by omega_using [hd1], by omega_using [], hL⟩
  obtain ⟨j, hj, hn, hs⟩ := hs
  refine WP.mono (layer_ok hP hd hx hxn hK hI hj hs) fun s' ⟨hs', hz⟩ => ?_
  by_cases e : j + 1 = p.d
  · left
    refine ⟨by show some (!s'.z) = some false; rw [hz, decide_eq_true e]; rfl, e ▸ hs'⟩
  · right
    refine ⟨by show some (!s'.z) = some true; rw [hz, decide_eq_false e]; rfl, p.d - (j + 1),
      by omega_using [hn, hj], j + 1, by omega_using [hj, e], rfl, hs'⟩

/-- The epilogue: the caller's registers back, and 1. -/
theorem epi_ok (hK : SG p σ) (hc : Ctx p σ t) :
    WP isa (.block (Impl.SlhDsa.Arm.restoreRegsAt Layout.oTop Impl.SlhDsa.Arm.Shake.topSaved ++
      ([.mov .r0 (.imm 1)] : List Instr))) t fun w => abiPreserved σ w ∧ w.gpr .r0 = 1 ∧ w.mem = t.mem := by
  refine wp_app (restoreTop_ok (hc.scr hK) hc.saved) fun u ⟨cs, other, hm, kk⟩ => ?_
  refine wp_mov (eval_imm (by decide)) fun w uw => WP.block_nil ⟨⟨regs_fp (fun r hr h11 => ?_) ?_, by rw [uw.sp, kk.sp, hc.sp]⟩,
    uw.gpr, by rw [uw.mem, hm]⟩
  · rw [uw.other r (by rintro rfl; revert hr; decide), cs r hr h11]
  · rw [uw.other _ (by decide), other _ (by decide), hc.r11]

end

end VG.Proof.SlhDsa.Arm.Sign
