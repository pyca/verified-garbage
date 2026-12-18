module

public import VerifiedGarbage.Proof.SlhDsa.RISCV64.SignLoop
public import VerifiedGarbage.Proof.SlhDsa.RISCV64.VerifyTopFors
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset

/-!
# SLH-DSA on RISC-V, `sign`: the body

The layers as a loop (`loop_ok`) and the epilogue (`epi_ok`); `prepCall`
after the hashes (`prep_step`); the block after it: `PK.seed` to the lanes,
the digest's indices and layer 0's tree address in the lanes, and FORS's
arguments (`fblock_ok`); the call of FORS (`fors_ok`); then the body as a
whole (`bodyWith_ok`), for any hashes `hR` and `hD` that compute `R` and
the digest: `slh_sign_internal` of the formatted message to `sig`
(`SignTopSpec.signInternal_eq`), and 1, as on AArch64
(`Proof/SlhDsa/AArch64/SignBody.lean`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.RISCV64.Sign

open VG VG.RISCV64 VG.RISCV64.Steps VG.Proof.SlhDsa.RISCV64.Blocks VG.Proof.SlhDsa.RISCV64.Top
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.RISCV64
open VG.Impl.SlhDsa.RISCV64.Shake (topSaved)
open VG.Proof.SlhDsa (layerTree treeAdrs forsAdrs)
open VG.Proof.SlhDsa.X86_64.VerifyTop (VPar)
open VG.Proof.SlhDsa.X86_64.SignTop (hsFold hsSig hsFold_succ hsFold_leaf)

section
variable {p : Params} {W : Nat}

/-! ## The layers and the epilogue -/

theorem sub_bne {a b : Nat} (hb : b < 2 ^ 64) (ha : a < 2 ^ 64) :
    (BitVec.ofNat 64 a - BitVec.ofNat 64 b != 0) = decide (a ≠ b) := by
  by_cases e : a = b
  · subst e; simp
  · have : BitVec.ofNat 64 a - BitVec.ofNat 64 b ≠ 0 := by
      intro h
      have h' : BitVec.ofNat 64 a = BitVec.ofNat 64 b := by
        have := congrArg (· + BitVec.ofNat 64 b) h
        simpa [BitVec.sub_add_cancel] using this
      have := congrArg BitVec.toNat h'
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
      exact e this
    rw [show (BitVec.ofNat 64 a - BitVec.ofNat 64 b != 0) = true from bne_iff_ne.mpr this]
    simp [e]

/-- The layers. -/
theorem loop_ok {f : Shake.Fns} (h : SgOk p f) (hW : t4Stack ≤ W) {σ t : State} (hK : SG p W σ)
    {pre M₀ : List Byte} {T₀ I₀ : Nat} (hT : T₀ < 2 ^ 64) (hI : I₀ < 2 ^ p.hp)
    (hL : LI p W σ pre M₀ T₀ I₀ 0 t) :
    WP isa (.loop (Shake.layerBody p f) (.nonzero .t0)) t (LI p W σ pre M₀ T₀ I₀ p.d) := by
  have hd1 := h.vp.d1
  have hd := h.vp.d22
  refine wpLoop (I := fun m u => 1 ≤ m ∧ m ≤ p.d ∧ LI p W σ pre M₀ T₀ I₀ (p.d - m) u) (fun m => m != 1)
    (fun m => m - 1) (fun m u ⟨h1, h2, hu⟩ => WP.mono (layer_ok h hW hK hT hI (by omega) hu)
      fun w ⟨hw, h0⟩ => ⟨?_, fun hc => ?_, fun hc => ?_⟩) p.d ⟨hd1, Nat.le_refl _, by rw [Nat.sub_self]; exact hL⟩
  · rw [eval_nonzero, h0, sub_bne (by omega) (by omega)]
    congr 1
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq, bne_iff_ne, ne_eq]
    omega
  · have e : m = 1 := by simpa using hc
    subst e
    rwa [show p.d - 1 + 1 = p.d by omega] at hw
  · have e : m ≠ 1 := by simpa using hc
    refine ⟨by omega, by omega, by omega, ?_⟩
    rwa [show p.d - m + 1 = p.d - (m - 1) by omega] at hw

/-- The epilogue: the caller's registers back, and 1. -/
theorem epi_ok {σ t : State} (hK : SG p W σ) (hc : Ctx p W σ t) :
    WP isa (.block (restoreRegsAt Layout.oTop topSaved ++ ([.li .a0 1] : List Instr))) t fun w =>
      abiPreserved σ w ∧ (w.gpr .a0).setWidth 32 = 1 ∧ w.mem = t.mem := by
  have hw : (⟨σ.gpr .a7, 65536⟩ : Region) ∈ t.wr := by rw [hc.wr, hK.wr]; simp
  have hfit := hK.f_scr
  have eT : Layout.oTop = 512 := rfl
  have hlen : topSaved.length = 8 := rfl
  refine restoreRegsAt_ok KeyGen.topSaved_nodup (by rw [eT, hlen]; decide)
    (by rw [hc.s2]; exact al_at hK.al_scr (by omega_using [hfit, eT]) (by decide))
    (by rw [hc.s2, hlen]; exact in_scr' hw (by rw [eT]; decide)) fun u o v => ?_
  rw [hc.s2] at v
  have hsv : ∀ i (h : i < topSaved.length), u.gpr topSaved[i] = σ.gpr topSaved[i] := fun i h => by
    rw [v i h, hc.saved i h]
  refine wp_li (imm := 1) (by decide) fun w e => WP.block_nil ⟨⟨fun r hr => ?_, by rw [e.sp, o.sp, hc.sp], ?_⟩,
    by rw [e.gpr]; rfl, by rw [e.mem, o.mem]⟩
  · rw [e.other r (by revert hr; revert r; decide)]
    by_cases hr' : r ∈ topSaved
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr'; exact hsv i hi
    · have hk : r ∈ kept := by revert hr hr'; revert r; decide
      rw [o.get r hr', hc.keep r hk]
  · obtain ⟨i, hi, eq⟩ := List.getElem_of_mem (show Reg.ra ∈ topSaved by decide)
    rw [e.other _ (by decide), ← eq]; exact hsv i hi

/-! ## `prepCall` -/

/-- `prepCall`: `work` ready for `PK.seed`, keeping what the body's hashes left. -/
theorem prep_step (hz : Sz p) {f : Shake.Fns} (hprep : PrepOk p f) (hm : p.m ≤ 64) {σ t : State} (hK : SG p W σ)
    (hc : Ctx p W σ t) {R D : List Byte} (hR : bytesAt t.mem (σ.gpr .a6) p.n = R)
    (hD : bytesAt t.mem (at' (σ.gpr .a7) Layout.oDigest) p.m = D) :
    WP isa (Shake.prepCall f) t fun t' => Ctx p W σ t' ∧ bytesAt t'.mem (σ.gpr .a6) p.n = R ∧
      bytesAt t'.mem (at' (σ.gpr .a7) Layout.oDigest) p.m = D ∧
      (famOf p).Ready t'.mem (at' (σ.gpr .a7) Layout.oW) (chunk (skB p σ) p.n 2) := by
  have hn := hz.n32
  have hw : (⟨σ.gpr .a7, 65536⟩ : Region) ∈ t.wr := by rw [hc.wr, hK.wr]; simp
  have eW : Layout.oW = 2048 := rfl
  have wl : workLen = 1440 := rfl
  have hfr : Free p W σ ⟨at' (σ.gpr .a7) Layout.oW, workLen⟩ :=
    free_scr σ (by rw [eW, wl]; decide) (.inr (by rw [eW]; decide)) hK.f_scr
  refine WP.mono (hprep t _ hc.s2 hw hK.f_scr hK.al_scr) fun t' ht => ⟨?_, ?_, ?_, ?_⟩
  · exact hc.of_frame hn ht.rd ht.wr ht.sp (fun r hr => ht.cs r (by revert hr; revert r; decide)) ht.frame
      fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact hfr
  · rw [bytesAt_frame ht.frame (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact (hK.sig_scr.sub_left (Region.sub_prefix (n_le_sig p))).sub_right
        (Offset.sub_base _ (by rw [eW, wl]; decide))) (by omega_using [hn]), hR]
  · rw [bytesAt_frame ht.frame (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact Offset.disjoint _ (.inl (by simp only [Layout.oDigest, Layout.oW]; omega_using [hm]))
        (by have := hK.f_scr; simp only [Layout.oDigest]; omega_using [this, hm])
        (by have := hK.f_scr; rw [eW, wl]; omega_using [this])) (by omega_using [hm]), hD]
  · have e := ht.ready
    rwa [show Layout.oPkSeed = Layout.oKeys + 32 * 2 from rfl, hc.keys 2 (by decide), key_chunk p σ (by decide)] at e

/-! ## The block after the hashes -/

/-- The block after the hashes. -/
abbrev fblock (p : Params) : List Instr :=
  Shake.seedLanes p ++ Shake.parseIdx p ++ ([.li .t3 0] : List Instr) ++ Shake.treeLanes p .t3 .s5 ++
    ([Thash4.mov .a0 .s2, .addi .a1 .s8 p.n, Thash4.mov .a2 .s6] : List Instr)

/-- What holds at FORS's call, with the digest `D`. -/
structure FPre (p : Params) (W : Nat) (σ : State) (R D : List Byte) (u : State) : Prop where
  ctx : Ctx p W σ u
  env : Env p u.mem (σ.gpr .a7) (chunk (skB p σ) p.n 2) (layerTree 0 (splitDigest p D).2.1)
  a0 : u.gpr .a0 = σ.gpr .a7
  a1 : u.gpr .a1 = σ.gpr .a6 + BitVec.ofNat 64 p.n
  a2 : u.gpr .a2 = BitVec.ofNat 64 (splitDigest p D).2.2
  s5 : u.gpr .s5 = BitVec.ofNat 64 (splitDigest p D).2.1
  s6 : u.gpr .s6 = BitVec.ofNat 64 (splitDigest p D).2.2
  r : bytesAt u.mem (σ.gpr .a6) p.n = R
  dig : bytesAt u.mem (at' (σ.gpr .a7) Layout.oDigest) p.m = D

theorem seed_in (hn : p.n ≤ 32) {σ : State} (hK : SG p W σ) : ∀ r ∈ seedRegions p.n (σ.gpr .a7),
    Region.Sub r ⟨σ.gpr .a7, 65536⟩ ∧ Region.Disjoint (PROT σ) r := by
  intro r hr
  simp only [seedRegions, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hr
  obtain ⟨k, hk, rfl | rfl⟩ := hr
  · exact scr_in σ (by rw [laneA_eq]; omega) (.inr (by rw [laneA_eq]; simp only [Layout.oTop]; omega)) hK.f_scr
  · exact scr_in σ (by rw [laneB_eq]; omega) (.inr (by rw [laneB_eq]; simp only [Layout.oTop]; omega)) hK.f_scr

theorem fblock_ok (hp : VPar p) (hz : Sz p) {σ t : State} (hK : SG p W σ) (hc : Ctx p W σ t) {R D : List Byte}
    (hR : bytesAt t.mem (σ.gpr .a6) p.n = R) (hD : bytesAt t.mem (at' (σ.gpr .a7) Layout.oDigest) p.m = D)
    (hrdy : (famOf p).Ready t.mem (at' (σ.gpr .a7) Layout.oW) (chunk (skB p σ) p.n 2)) :
    WP isa (.block (fblock p)) t (FPre p W σ R D) := by
  have hn := hz.n32
  have hm := hp.m64
  have hfit := hK.f_scr
  have hw : (⟨σ.gpr .a7, 65536⟩ : Region) ∈ t.wr := by rw [hc.wr, hK.wr]; simp
  have hsig := n_le_sig p
  have sD : ∀ r, (r ∈ seedRegions p.n (σ.gpr .a7) ∨ r ∈ adrsRegions p.n (σ.gpr .a7)) →
      Region.Disjoint ⟨at' (σ.gpr .a7) Layout.oDigest, p.m⟩ r := fun r h => by
    rcases h with h | h
    · exact seedRegions_disj hn hfit (by simp only [Layout.oDigest]; omega)
        (fun k hk => by simp only [laneA_eq, laneB_eq, Layout.oDigest]; omega) r h
    · exact adrsRegions_disj hn hfit (by simp only [Layout.oDigest]; omega)
        (fun k hk b hb => by simp only [laneAdrs, laneA_eq, laneB_eq, Layout.oDigest]; split <;> omega) r h
  have sR : ∀ r, (r ∈ seedRegions p.n (σ.gpr .a7) ∨ r ∈ adrsRegions p.n (σ.gpr .a7)) →
      Region.Disjoint ⟨σ.gpr .a6, p.n⟩ r := fun r h => by
    have hs : Region.Sub r ⟨σ.gpr .a7, 65536⟩ := by
      rcases h with h | h
      · exact (seed_in hn hK r h).1
      · exact (adrs_in hn hK r h).1
    exact (hK.sig_scr.sub_left (Region.sub_prefix hsig)).sub_right hs
  simp only [fblock, List.append_assoc]
  refine seedLanes_ok (p := p) hz.nv hc.s2 hw hfit hK.al_scr fun s₁ k₁ f₁ v₁ => ?_
  have c₁ : Ctx p W σ s₁ := hc.of_frame hn k₁.rd k₁.wr k₁.sp (fun r hr => k₁.get r (by revert hr; revert r; decide))
    f₁ fun r hr => ⟨(seed_in hn hK r hr).2, .inl (seed_in hn hK r hr).1⟩
  have hD₁ : bytesAt s₁.mem (at' (σ.gpr .a7) Layout.oDigest) p.m = D := by
    rw [bytesAt_frame f₁ (fun r hr => sD r (.inl hr)) (by omega), hD]
  refine VerifyTop.parseIdx_ok hp c₁.s2 (by rw [c₁.wr, hK.wr]; simp) fun s₂ o₂ e5 e6 => ?_
  rw [hD₁] at e5 e6
  simp only [List.cons_append, List.nil_append]
  refine wp_li (imm := 0) (by decide) fun s₃ u₃ => ?_
  have hT : (splitDigest p D).2.1 < 2 ^ 64 := by
    have := hp.tb; have := hp.tb'; simp only [splitDigest]
    exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.pow_le_pow_right (by decide) (by omega))
  have g₃ : s₃.gpr .s2 = σ.gpr .a7 := by rw [u₃.other _ (by decide), o₂.get _ (by decide), c₁.s2]
  have hw₃ : (⟨σ.gpr .a7, 65536⟩ : Region) ∈ s₃.wr := by rw [u₃.wr, o₂.wr, c₁.wr, hK.wr]; simp
  refine treeLanes_ok (p := p) hz.nv (layer := .t3) (tree := .s5) (by decide) (by decide) g₃ hw₃ hfit hK.al_scr
    fun s₄ k₄ f₄ a₄ => ?_
  rw [u₃.gpr, u₃.other _ (by decide), e5, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hT] at a₄
  refine wp_mv fun s₅ u₅ => wp_addi (imm := p.n) (by omega) fun s₆ u₆ => wp_mv fun s₇ u₇ => WP.block_nil ?_
  have m₃ : s₃.mem = s₁.mem := by rw [u₃.mem, o₂.mem]
  have m₇ : s₇.mem = s₄.mem := by rw [u₇.mem, u₆.mem, u₅.mem]
  have K : Keep ([.t2, .t0, .s5, .t3, .s6] ++ [.t3] ++ [.t0, .t1, .t2] ++ [.a0] ++ [.a1] ++ [.a2]) s₁ s₇ :=
    ((((o₂.keep.trans (upd_only u₃).keep).trans k₄).trans (upd_only u₅).keep).trans (upd_only u₆).keep).trans
      (upd_only u₇).keep
  have hlow : ∀ {a : Addr} {l : Nat}, l ≤ 2 ^ 64 →
      (∀ r, (r ∈ seedRegions p.n (σ.gpr .a7) ∨ r ∈ adrsRegions p.n (σ.gpr .a7)) → Region.Disjoint ⟨a, l⟩ r) →
      bytesAt s₇.mem a l = bytesAt t.mem a l := fun hl h => by
    rw [m₇, bytesAt_frame f₄ (fun r hr => h r (.inr hr)) hl, m₃, bytesAt_frame f₁ (fun r hr => h r (.inl hr)) hl]
  have pk : bytesAt t.mem (at' (σ.gpr .a7) Layout.oPkSeed) p.n = chunk (skB p σ) p.n 2 := by
    rw [show Layout.oPkSeed = Layout.oKeys + 32 * 2 from rfl, hc.keys 2 (by decide), key_chunk p σ (by decide)]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine c₁.of_frame hn K.rd K.wr K.sp (fun r hr => K.get r (by revert hr; revert r; decide))
      (by rw [m₇, ← m₃]; exact f₄) (adrs_free hn hK)
  · rw [m₇]
    refine env_of (fun j hj => ?_) a₄ ?_
    · have dj : ∀ {o : Nat}, (o = Layout.laneA j ∨ o = Layout.laneB j) →
          bytesAt s₄.mem (at' (σ.gpr .a7) o) p.n = bytesAt s₁.mem (at' (σ.gpr .a7) o) p.n := fun {o} ho => by
        rw [bytesAt_frame f₄ (adrsRegions_disj hn hfit (by rcases ho with rfl | rfl <;>
            simp only [laneA_eq, laneB_eq] <;> omega_using [hj, hn])
          (fun k hk b hb => by rcases ho with rfl | rfl <;> simp only [laneAdrs, laneA_eq, laneB_eq] <;>
            split <;> omega)) (by omega_using [hn]), m₃]
      rw [dj (.inl rfl), dj (.inr rfl), (v₁ j hj).1, (v₁ j hj).2, pk]
      exact ⟨rfl, rfl⟩
    · refine ready_frame' (ready_frame' hrdy f₁ (seedRegions_disj hn hfit (by decide) (fun k hk => by
          simp only [laneA_eq, laneB_eq, Layout.oW, Thash4Sha2.oMid]; omega))) (by rw [← m₃]; exact f₄)
        (adrsRegions_disj hn hfit (by decide) (fun k hk b hb => by
          simp only [laneAdrs, laneA_eq, laneB_eq, Layout.oW, Thash4Sha2.oMid]; split <;> omega))
  · rw [u₇.other _ (by decide), u₆.other _ (by decide), u₅.gpr, k₄.get _ (by decide), g₃]
  · rw [u₇.other _ (by decide), u₆.gpr, u₅.other _ (by decide), k₄.get _ (by decide), u₃.other _ (by decide),
      o₂.get _ (by decide), c₁.s8]
  · rw [u₇.gpr, u₆.other _ (by decide), u₅.other _ (by decide), k₄.get _ (by decide), u₃.other _ (by decide), e6]
  · rw [u₇.other _ (by decide), u₆.other _ (by decide), u₅.other _ (by decide), k₄.get _ (by decide),
      u₃.other _ (by decide), e5]
  · rw [u₇.other _ (by decide), u₆.other _ (by decide), u₅.other _ (by decide), k₄.get _ (by decide),
      u₃.other _ (by decide), e6]
  · rw [hlow (by omega) fun r h => sR r h, hR]
  · rw [hlow (by omega) fun r h => sD r h, hD]

/-! ## FORS -/

/-- FORS's signature and public key, for the private key of `σ` and the digest `D`. -/
abbrev sigFv (p : Params) (σ : State) (D : List Byte) : List Byte :=
  forsSign p (splitDigest p D).1 (chunk (skB p σ) p.n 0) (chunk (skB p σ) p.n 2)
    (forsAdrs (layerTree 0 (splitDigest p D).2.1) (splitDigest p D).2.2)
abbrev pkFv (p : Params) (σ : State) (D : List Byte) : List Byte :=
  forsPkFromSig p (sigFv p σ D) (splitDigest p D).1 (chunk (skB p σ) p.n 2)
    (forsAdrs (layerTree 0 (splitDigest p D).2.1) (splitDigest p D).2.2)

/-- After FORS. -/
structure FP (p : Params) (W : Nat) (σ : State) (R D : List Byte) (s' : State) : Prop where
  ctx : Ctx p W σ s'
  s5 : s'.gpr .s5 = BitVec.ofNat 64 (splitDigest p D).2.1
  s6 : s'.gpr .s6 = BitVec.ofNat 64 (splitDigest p D).2.2
  msg : bytesAt s'.mem (at' (σ.gpr .a7) Layout.oMsg) p.n = pkFv p σ D
  sig : bytesAt s'.mem (σ.gpr .a6) (p.n + p.forsSigLen) = R ++ sigFv p σ D
  env : ∃ a16, Env p s'.mem (σ.gpr .a7) (chunk (skB p σ) p.n 2) a16

theorem Iv_lt (hp : VPar p) (D : List Byte) : (splitDigest p D).2.2 < 2 ^ p.hp := by
  simp only [splitDigest, hp.hd]; exact Nat.mod_lt _ (Nat.two_pow_pos _)

theorem Tv_lt (hp : VPar p) (D : List Byte) : (splitDigest p D).2.1 < 2 ^ 64 := by
  have := hp.tb; have := hp.tb'; simp only [splitDigest]
  exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.pow_le_pow_right (by decide) (by omega))

theorem bytesAt_take (m : Mem) (a : Addr) {k L : Nat} (h : k ≤ L) : (bytesAt m a L).take k = bytesAt m a k := by
  apply List.ext_getElem (by simp [bytesAt]; omega)
  intro i h₁ h₂
  simp [bytesAt]

/-- The call of FORS. -/
theorem fors_ok {f : Shake.Fns} (h : SgOk p f) (hW : t4Stack ≤ W) {σ u : State} (hK : SG p W σ) {R D : List Byte}
    (hu : FPre p W σ R D u) :
    WP isa (.call f.forsName (Shake.forsCode p f)) u (FP p W σ R D) := by
  have hz := h.sz
  have hp := h.vp
  have hn := hz.n32
  have hsl := hp.sigLt
  have hfsl : p.n + p.forsSigLen ≤ p.sigLen := by rw [hp.sigLen]; omega
  have hI := Iv_lt hp D
  have hpow : 2 ^ p.hp ≤ 2 ^ 9 := Nat.pow_le_pow_right (by decide) hp.hp9
  have hstW : Region.Sub (below σ.sp t4Stack) (below σ.sp W) :=
    VG.RISCV64.below_sub hW (by have h1 := σ.sp.isLt; have h2 := hK.sp; omega_using [h1, h2])
  refine forsCall_ok h hW hK hu.ctx hu.a0 (by rw [hu.a2, BitVec.toNat_ofNat]; omega) hu.a1
    (by omega) hu.env fun s' hcs hpres he hsig hpk hF => ?_
  have hmd : mdAt p u.mem (σ.gpr .a7) = (splitDigest p D).1 := by
    simp only [mdAt, splitDigest]
    rw [← hu.dig, bytesAt_take _ _ (by rw [hp.m]; omega)]
  rw [hmd, hu.a2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), key_chunk p σ (by decide)] at hsig hpk
  have hR' : bytesAt s'.mem (σ.gpr .a6) p.n = R := by
    have hsub : Region.Sub ⟨σ.gpr .a6, p.n⟩ ⟨σ.gpr .a6, p.sigLen⟩ := Region.sub_prefix (n_le_sig p)
    rw [bytesAt_frame hF (fun r hr => ?_) (by omega), hu.r]
    rcases List.mem_append.mp hr with hr | hr
    · exact (hK.sig_scr.sub_left hsub).sub_right (changes_in hz hK r hr).1
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact Offset.base_disjoint _ (Nat.le_refl _) (by omega)
      · exact ((hK.stk_sig.sub_left hstW).sub_right hsub).symm
  exact ⟨hcs, by rw [hpres _ (by decide), hu.s5], by rw [hpres _ (by decide), hu.s6], hpk,
    by rw [Top.bytesAt_add, hR', hsig], ⟨_, he⟩⟩

/-- The block after FORS. -/
theorem init_wp (hp : VPar p) (hn : p.n ≤ 32) {σ t : State} {R D : List Byte} (ht : FP p W σ R D t) :
    WP isa (.block (([.li .s4 0] : List Instr) ++ lea .s3 .s8 (p.n + p.forsSigLen))) t
      (LI p W σ (R ++ sigFv p σ D) (pkFv p σ D) (splitDigest p D).2.1 (splitDigest p D).2.2 0) := by
  rw [← List.append_nil (([.li .s4 0] : List Instr) ++ lea .s3 .s8 (p.n + p.forsSigLen)), List.append_assoc,
    List.cons_append, List.nil_append]
  refine wp_li (imm := 0) (by decide) fun w₁ u₁ => lea_ok (.inr (by decide)) (by have := hp.fsl; omega)
    fun w o e => WP.block_nil ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ht.ctx.of_frame hn (by rw [o.rd, u₁.rd]) (by rw [o.wr, u₁.wr]) (by rw [o.sp, u₁.sp])
      (fun r hr => by rw [o.get r (by revert hr; revert r; decide), u₁.other r (by revert hr; revert r; decide)])
      (rs := []) (by rw [o.mem, u₁.mem]; exact Frame.refl _ _) (fun _ h => absurd h List.not_mem_nil)
  · rw [e, u₁.other _ (by decide), ht.ctx.s8, Nat.zero_mul, Nat.add_zero]
  · rw [o.get _ (by decide), u₁.gpr]
  · rw [o.get _ (by decide), u₁.other _ (by decide), ht.s5]; rfl
  · rw [o.get _ (by decide), u₁.other _ (by decide), ht.s6]; rfl
  · rw [o.mem, u₁.mem, ht.msg]; rfl
  · rw [o.mem, u₁.mem, Nat.zero_mul, Nat.add_zero, ht.sig]; simp
  · obtain ⟨a, he⟩ := ht.env; exact ⟨a, by rw [o.mem, u₁.mem]; exact he⟩

theorem signBodyWith_eq (p : Params) (f : Shake.Fns) (hR hD : Prog isa) :
    Shake.signBodyWith p f hR hD =
      .seq (.block (proCode p)) (.seq hR (.seq hD (.seq (Shake.prepCall f)
          (.seq (.block (fblock p))
            (.seq (.call f.forsName (Shake.forsCode p f))
              (.seq (.block (([.li .s4 0] : List Instr) ++ lea .s3 .s8 (p.n + p.forsSigLen)))
                (.seq (.loop (Shake.layerBody p f) (.nonzero .t0))
                  (.block (restoreRegsAt Layout.oTop topSaved ++ ([.li .a0 1] : List Instr)))))))))) := by
  simp only [Shake.signBodyWith, fblock, proCode, List.append_assoc]

/-- The body of `sign` with the hashes `hR` and `hD`, for any functions
`SgOk` holds of. -/
theorem bodyWith_ok {f : Shake.Fns} (h : SgOk p f) (hW : t4Stack ≤ W)
    {σ s : State} (hK : SG p W σ) (hs : Only [.t0] σ s) {hR hD : Prog isa}
    (hRok : ∀ t, Ctx p W σ t → HRegs σ t →
      WP isa hR t fun t' => Ctx p W σ t' ∧ HRegs σ t' ∧ bytesAt t'.mem (σ.gpr .a6) p.n = Rv p σ)
    (hDok : ∀ t, Ctx p W σ t → HRegs σ t → bytesAt t.mem (σ.gpr .a6) p.n = Rv p σ →
      WP isa hD t fun t' => Ctx p W σ t' ∧ bytesAt t'.mem (σ.gpr .a6) p.n = Rv p σ ∧
        bytesAt t'.mem (at' (σ.gpr .a7) Layout.oDigest) p.m = Dv p σ) :
    WP isa (Shake.signBodyWith p f hR hD) s (BodyPost p σ) := by
  have hz := h.sz
  have hp := h.vp
  rw [signBodyWith_eq]
  refine WP.seq (WP.mono (pro_ok hz hK hs) fun t₁ ⟨c₁, r₁⟩ => ?_)
  refine WP.seq (WP.mono (hRok t₁ c₁ r₁) fun t₂ ⟨c₂, r₂, R₂⟩ => ?_)
  refine WP.seq (WP.mono (hDok t₂ c₂ r₂ R₂) fun t₃ ⟨c₃, R₃, D₃⟩ => ?_)
  refine WP.seq (WP.mono (prep_step hz h.prep hp.m64 hK c₃ R₃ D₃) fun t₄ ⟨c₄, R₄, D₄, T₄⟩ => ?_)
  refine WP.seq (WP.mono (fblock_ok hp hz hK c₄ R₄ D₄ T₄) fun u hu => ?_)
  refine WP.seq (WP.mono (fors_ok h hW hK hu) fun s' hs' => ?_)
  refine WP.seq (WP.mono (init_wp hp hz.n32 hs') fun w hw => ?_)
  refine WP.seq (WP.mono (loop_ok h hW hK (Tv_lt hp _) (Iv_lt hp _) hw) fun t₅ h₅ => ?_)
  refine WP.mono (epi_ok hK h₅.ctx) fun w ⟨habi, hret, hm⟩ => ⟨habi, hret, ?_⟩
  rw [hm, hp.sigLen, h₅.sig, X86_64.SignTop.signInternal_eq hp]

end

end VG.Proof.SlhDsa.RISCV64.Sign
