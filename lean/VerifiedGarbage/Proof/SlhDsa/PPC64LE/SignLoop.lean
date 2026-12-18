module

-- separate module: the hypertree's layers, rebuilt only when xmssTree's contract or the lanes' blocks change

public import VerifiedGarbage.Proof.SlhDsa.PPC64LE.SignCalls
public import VerifiedGarbage.Proof.SlhDsa.PPC64LE.SignPro
public import VerifiedGarbage.Proof.SlhDsa.PPC64LE.TopLanes
public import VerifiedGarbage.Proof.SlhDsa.SignTopSpec
import VerifiedGarbage.Proof.Framework.PPC64LE.Exec
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset

/-!
# SLH-DSA (SHAKE) on PPC64LE, `sign`: the hypertree's layers

The block after FORS (`init_ok`): the first layer and the first XMSS
signature's place; the block before each layer's call, the lanes' addresses
and the call's arguments (`lblock_ok`); the block after each layer's XMSS
signature, the next signature's place, the next layer's indices and the
layer counter (`next_ok`); the layers (`loop_ok`) and the epilogue
(`epi_ok`), which restores the return address and the caller's registers.
As AArch64's (`Proof/SlhDsa/AArch64/SignLoop.lean`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.PPC64LE.Sign

open VG VG.PPC64LE
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.PPC64LE (Layout movV lea)
open VG.Proof.SlhDsa (layerTree treeAdrs)
open VG.Proof.X25519.PPC64LE (Upd WP.cons wp_li wp_addi wp_subi wp_and wp_lsr eval_nonzero)
open VG.Proof.SlhDsa.PPC64LE.Blocks (wp_mov bytesAt_frame)
open VG.Proof.SlhDsa.PPC64LE.Top (adrsRegions laneAdrs laneAdrs_lt treeLanes_ok)
open VG.Proof.SlhDsa.PPC64LE.TreeBase (laneA_eq laneB_eq)
open VG.Proof.SlhDsa.PPC64LE.KeyGen (untouched preserved_split topSaved_nodup topSaved_len)

section
variable {is : List Instr} {u : State} {Q : State → Prop}

theorem and_mask (x : BitVec 64) {k : Nat} (hk : k ≤ 9) :
    (x &&& BitVec.ofNat 64 (2 ^ k - 1)).toNat = x.toNat % 2 ^ k := by
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := Nat.pow_le_pow_right (show 0 < 2 by decide) hk; omega)]
  exact Nat.and_two_pow_sub_one_eq_mod _ _

/-- The block after FORS. -/
theorem init_ok {p : Params} (hfl : p.n + p.forsSigLen < 2 ^ 32)
    (k : ∀ t, Only [.r21, .r20, .r11] u t → t.gpr .r21 = 0 → t.gpr .r20 = u.gpr .r25 + BitVec.ofNat 64 (p.n + p.forsSigLen) →
      WP isa (.block is) t Q) :
    WP isa (.block ((([.li .r21 0] : List Instr) ++ lea .r20 .r25 (p.n + p.forsSigLen)) ++ is)) u Q := by
  rw [List.append_assoc, List.cons_append, List.nil_append]
  refine wp_li (by decide) fun t₁ u₁ => lea_ok (by decide) (.inr (by decide)) hfl fun t₂ o₂ e₂ =>
    k t₂ (((Only.ofUpd u₁).mono (by decide)).trans (o₂.mono (by decide))) (by rw [o₂.get .r21 (by decide), u₁.gpr]; rfl)
      (by rw [e₂, u₁.other _ (by decide)])

/-- The block after a layer's XMSS signature. -/
theorem next_ok {p : Params} (hxs : p.xmssSigLen < 2 ^ 15) (hp9 : p.hp ≤ 9) (hd : p.d < 2 ^ 15)
    (k : ∀ t, Only [.r20, .r11, .r23, .r22, .r21, .r9] u t → t.gpr .r20 = u.gpr .r20 + BitVec.ofNat 64 p.xmssSigLen →
      (t.gpr .r23).toNat = (u.gpr .r22).toNat % 2 ^ p.hp → t.gpr .r22 = u.gpr .r22 >>> p.hp →
      t.gpr .r21 = u.gpr .r21 + BitVec.ofNat 64 1 → t.gpr .r9 = u.gpr .r21 + BitVec.ofNat 64 1 - BitVec.ofNat 64 p.d →
      WP isa (.block is) t Q) :
    WP isa (.block ((([.addi .r20 .r20 p.xmssSigLen] : List Instr) ++ movV .r11 (2 ^ p.hp - 1) ++
      ([.logic .and .r23 .r22 .r11, .lsr .d .r22 .r22 p.hp, .addi .r21 .r21 1, .subi .r9 .r21 p.d] :
        List Instr)) ++ is))
      u Q := by
  have hm : 2 ^ p.hp - 1 < 2 ^ 32 := by have := Nat.pow_le_pow_right (show 0 < 2 by decide) hp9; omega
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  refine wp_addi (by decide) hxs fun t₁ u₁ => movV_ok hm fun t₂ o₂ e₂ => wp_and fun t₃ u₃ =>
    wp_lsr (by omega) fun t₄ u₄ => wp_addi (by decide) (by decide) fun t₅ u₅ =>
    wp_subi (by decide) (by omega) fun t₆ u₆ => k t₆ ?_ ?_ ?_ ?_ ?_ ?_
  · have M : ∀ {rs : List Reg} {a b : State}, Only rs a b → (∀ r ∈ rs, r ∈ [Reg.r20, .r11, .r23, .r22, .r21, .r9]) →
        Only [.r20, .r11, .r23, .r22, .r21, .r9] a b := fun h hs => h.mono hs
    exact (M (Only.ofUpd u₁) (by decide)).trans ((M o₂ (by decide)).trans ((M (Only.ofUpd u₃) (by decide)).trans
      ((M (Only.ofUpd u₄) (by decide)).trans ((M (Only.ofUpd u₅) (by decide)).trans (M (Only.ofUpd u₆) (by decide))))))
  · rw [u₆.other _ (by decide), u₅.other _ (by decide), u₄.other _ (by decide), u₃.other _ (by decide),
      o₂.get .r20 (by decide), u₁.gpr]
  · rw [u₆.other _ (by decide), u₅.other _ (by decide), u₄.other _ (by decide), u₃.gpr, o₂.get .r22 (by decide),
      u₁.other _ (by decide), e₂, and_mask _ hp9]
  · rw [u₆.other _ (by decide), u₅.other _ (by decide), u₄.gpr, u₃.other _ (by decide), o₂.get .r22 (by decide),
      u₁.other _ (by decide)]
  · rw [u₆.other _ (by decide), u₅.gpr, u₄.other _ (by decide), u₃.other _ (by decide), o₂.get .r21 (by decide),
      u₁.other _ (by decide)]
  · rw [u₆.gpr, u₅.gpr, u₄.other _ (by decide), u₃.other _ (by decide), o₂.get .r21 (by decide),
      u₁.other _ (by decide)]

end

/-! ## The lanes' addresses -/

/-- `Env` with the lanes' addresses rewritten. -/
theorem env_adrs {p : Params} (hn : p.n ≤ 32) {m m' : Mem} {S : Addr} {pk a' : List Byte}
    (hsA : ∀ k < 4, bytesAt m (at' S (Layout.laneA k)) p.n = pk) (hsB : ∀ k < 4, bytesAt m (at' S (Layout.laneB k)) p.n = pk)
    (ht : (famOf p).Tab pk m S) (hf : Frame (adrsRegions p.n S) m m')
    (ha : ∀ j < 4, ∀ b < 2, bytesAt m' (at' S (laneAdrs p.n j b)) 16 = a') : Env p m' S pk a' := by
  have hsd : ∀ {k b : Nat}, k < 4 → b < 2 → ∀ r ∈ adrsRegions p.n S,
      Region.Disjoint ⟨at' S (if b = 0 then Layout.laneA k else Layout.laneB k), p.n⟩ r := fun {k b} hk hb r hr => by
    simp only [adrsRegions, List.mem_flatMap, List.mem_range, List.mem_map] at hr
    obtain ⟨k', hk', b', hb', rfl⟩ := hr
    have h1 := laneAdrs_lt (n := p.n) hn hk' hb'
    have h2 := laneAdrs_lt (n := p.n) hn hk hb
    refine Offset.disjoint S ?_ (by split <;> simp only [laneA_eq, laneB_eq] <;> omega) (by omega)
    simp only [laneAdrs] at h1 h2 ⊢
    split <;> split <;> simp only [laneA_eq, laneB_eq] at * <;> omega
  refine ⟨fun k hk => ?_, fun k hk => ?_, fun k hk => ?_, fun k hk => ?_, (famOf p).tab_frame ht hf fun r hr => ?_⟩
  rotate_left 4
  · simp only [adrsRegions, List.mem_flatMap, List.mem_range, List.mem_map] at hr
    obtain ⟨k', hk', b', hb', rfl⟩ := hr
    have h1 := laneAdrs_lt (n := p.n) hn hk' hb'
    refine Offset.disjoint S ?_ (by simp only [tabOff, tabLen]; omega) (by omega)
    simp only [laneAdrs] at h1 ⊢
    split <;> simp only [laneA_eq, laneB_eq, tabOff, tabLen] at * <;> omega
  · have := hsd (b := 0) hk (by decide); simp only [ite_true] at this
    rw [bytesAt_frame hf this (by omega)]; exact hsA k hk
  · have := hsd (b := 1) hk (by decide); simp only [show (1 : Nat) ≠ 0 by decide, ite_false] at this
    rw [bytesAt_frame hf this (by omega)]; exact hsB k hk
  · simpa [laneAdrs] using ha k hk 0 (by decide)
  · simpa [laneAdrs] using ha k hk 1 (by decide)

/-! ## The layers -/

open VG.Proof.SlhDsa.X86_64.SignTop (hsFold hsSig hsFold_succ hsFold_leaf)

theorem hsFold_tree {p : Params} {M skSeed pkSeed : List Byte} {T I : Nat} :
    ∀ j, (hsFold p M skSeed pkSeed T I j).2.1 ≤ T
  | 0 => Nat.le_refl _
  | j + 1 => by
    rw [hsFold_succ]
    exact Nat.le_trans (Nat.shiftRight_le _ _) (hsFold_tree j)

/-- Before layer `j`, from the entry state `σ`, with FORS's public key `M₀`, the
indices `T₀` and `I₀`, and the signature so far `pre` (`R` and FORS's). -/
structure LI (p : Params) (σ : State) (pre M₀ : List Byte) (T₀ I₀ j : Nat) (t : State) : Prop where
  ctx : Ctx p σ t
  r20 : t.gpr .r20 = σ.gpr .r9 + BitVec.ofNat 64 (p.n + p.forsSigLen + j * p.xmssSigLen)
  r21 : t.gpr .r21 = BitVec.ofNat 64 j
  r22 : t.gpr .r22 = BitVec.ofNat 64 (hsFold p M₀ (chunk (skB p σ) p.n 0) (chunk (skB p σ) p.n 2) T₀ I₀ j).2.1
  r23 : t.gpr .r23 = BitVec.ofNat 64 (hsFold p M₀ (chunk (skB p σ) p.n 0) (chunk (skB p σ) p.n 2) T₀ I₀ j).2.2
  msg : bytesAt t.mem (at' (σ.gpr .r10) Layout.oMsg) p.n =
    (hsFold p M₀ (chunk (skB p σ) p.n 0) (chunk (skB p σ) p.n 2) T₀ I₀ j).1
  sig : bytesAt t.mem (σ.gpr .r9) (p.n + p.forsSigLen + j * p.xmssSigLen) =
    pre ++ (List.range j).flatMap (hsSig p M₀ (chunk (skB p σ) p.n 0) (chunk (skB p σ) p.n 2) T₀ I₀)
  env : ∃ a16, Env p t.mem (σ.gpr .r10) (chunk (skB p σ) p.n 2) a16

theorem adrs_free {p : Params} (hn : p.n ≤ 32) (σ : State) : ∀ r ∈ adrsRegions p.n (σ.gpr .r10), Free p σ r := by
  intro r hr
  simp only [adrsRegions, List.mem_flatMap, List.mem_range, List.mem_map] at hr
  obtain ⟨k, hk, b, hb, rfl⟩ := hr
  have := laneAdrs_lt (n := p.n) hn hk hb
  exact .inl ⟨Offset.sub_base _ (by simp only [scratchLen]; omega),
    Offset.disjoint _ (by simp only [Layout.oTop]; omega) (by omega) (by simp only [Layout.oTop]; omega)⟩

/-- The block before a layer's call: the lanes' addresses and the call's arguments. -/
theorem lblock_ok {p : Params} (hz : Sz p) {σ t : State} (hK : SG p σ) (hc : Ctx p σ t) {pk a : List Byte}
    (he : Env p t.mem (σ.gpr .r10) pk a) (hL : (t.gpr .r21).toNat < 2 ^ 32) {Q : State → Prop}
    (k : ∀ u, Ctx p σ u → Env p u.mem (σ.gpr .r10) pk (layerTree (t.gpr .r21).toNat (t.gpr .r22).toNat) →
      (∀ r, r ∉ [.r7, .r9, .r3, .r4, .r5] → u.gpr r = t.gpr r) → u.gpr .r3 = σ.gpr .r10 →
      u.gpr .r4 = t.gpr .r23 → u.gpr .r5 = t.gpr .r20 →
      Frame (adrsRegions p.n (σ.gpr .r10)) t.mem u.mem → Q u) :
    WP isa (.block (Impl.SlhDsa.PPC64LE.Shake.treeLanes p .r21 .r22 ++
      ([Impl.SlhDsa.PPC64LE.Thash4.mov .r3 .r19, Impl.SlhDsa.PPC64LE.Thash4.mov .r4 .r23,
        Impl.SlhDsa.PPC64LE.Thash4.mov .r5 .r20] : List Instr))) t Q := by
  have hw : (⟨σ.gpr .r10, scratchLen⟩ : Region) ∈ t.wr := by rw [hc.wr, hK.wr]; simp
  refine treeLanes_ok (p := p) hz.nv (by decide) (by decide) hc.r19 hw hL fun u₁ k₁ f₁ a₁ => ?_
  refine wp_mov (by decide) fun u₂ v₂ => wp_mov (by decide) fun u₃ v₃ => wp_mov (by decide) fun u₄ v₄ =>
    WP.block_nil ?_
  have k₄ : Keep [.r7, .r9, .r3, .r4, .r5] t u₄ :=
    (k₁.mono (by decide)).trans ((v₂.rest (by decide)).trans ((v₃.rest (by decide)).trans (v₄.rest (by decide))))
  have hm : u₄.mem = u₁.mem := by rw [v₄.mem, v₃.mem, v₂.mem]
  refine k u₄ ?_ ?_ (fun r hr => k₄.gpr r hr) ?_ ?_ ?_ (by rw [hm]; exact f₁)
  · exact hc.of_frame hz.n32 hK k₄.rd k₄.wr k₄.sp (k₄.gpr .r19 (by decide)) (k₄.gpr .r28 (by decide))
      (fun r hr => k₄.gpr r (by revert r; decide)) (by rw [hm]; exact f₁) (adrs_free hz.n32 σ)
  · rw [hm]; exact env_adrs hz.n32 he.seedA he.seedB he.tab f₁ a₁
  · rw [v₄.other _ (by decide), v₃.other _ (by decide), v₂.gpr, k₁.gpr .r19 (by decide), hc.r19]
  · rw [v₄.other _ (by decide), v₃.gpr, v₂.other _ (by decide), k₁.gpr .r23 (by decide)]
  · rw [v₄.gpr, v₃.other _ (by decide), v₂.other _ (by decide), k₁.gpr .r20 (by decide)]

/-- What the layers need of the parameter set. -/
structure LP (p : Params) : Prop where
  sz : Sz p
  hp9 : p.hp ≤ 9
  d22 : p.d ≤ 22
  xsl : p.xmssSigLen < 2 ^ 15
  xpos : 0 < p.xmssSigLen
  sigLen : p.sigLen = p.n + p.forsSigLen + p.d * p.xmssSigLen
  sigLt : p.sigLen < 2 ^ 31

theorem bytesAt_add'' (m : Mem) (a : Addr) (x y : Nat) :
    bytesAt m a (x + y) = bytesAt m a x ++ bytesAt m (a + BitVec.ofNat 64 x) y := KeyGen.bytesAt_add' m a x y

/-- One layer. -/
theorem layer_ok {p : Params} (hP : LP p) {f : Impl.SlhDsa.PPC64LE.Shake.Fns}
    (hx : Verified PPC64LE.target (Impl.SlhDsa.PPC64LE.Shake.xmssCode p f) (xmssContract p))
    (hxn : (Impl.SlhDsa.PPC64LE.Shake.xmssCode p f).noFrames = true)
    {σ t : State} (hK : SG p σ) {pre M₀ : List Byte} {T₀ I₀ j : Nat} (hT : T₀ < 2 ^ 64) (hI : I₀ < 2 ^ p.hp)
    (hj : j < p.d) (hL : LI p σ pre M₀ T₀ I₀ j t) :
    WP isa (Impl.SlhDsa.PPC64LE.Shake.layerBody p f) t fun w =>
      LI p σ pre M₀ T₀ I₀ (j + 1) w ∧ w.gpr .r9 = BitVec.ofNat 64 (j + 1) - BitVec.ofNat 64 p.d := by
  have hz := hP.sz
  have hn := hz.n32
  have hd := hP.d22
  have hsl := hP.sigLt
  obtain ⟨a, he⟩ := hL.env
  have hT' : (hsFold p M₀ (chunk (skB p σ) p.n 0) (chunk (skB p σ) p.n 2) T₀ I₀ j).2.1 < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (hsFold_tree j) hT
  have hI' := hsFold_leaf p (M := M₀) (skSeed := chunk (skB p σ) p.n 0) (pkSeed := chunk (skB p σ) p.n 2)
    (idxTree := T₀) hI j
  have hpow : 2 ^ p.hp ≤ 2 ^ 9 := Nat.pow_le_pow_right (by decide) hP.hp9
  have hoff : p.n + p.forsSigLen + j * p.xmssSigLen + p.xmssSigLen ≤ p.sigLen := by
    rw [hP.sigLen]; have := Nat.mul_le_mul_right p.xmssSigLen (show j + 1 ≤ p.d by omega)
    rw [Nat.add_mul, Nat.one_mul] at this; omega
  unfold Impl.SlhDsa.PPC64LE.Shake.layerBody
  refine WP.seq (lblock_ok hz hK hL.ctx he (by rw [hL.r21, BitVec.toNat_ofNat]; omega)
    fun u hcu heu hgu h3 h4 h5 hfu => ?_)
  rw [hL.r21, hL.r22, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt hT'] at heu
  have hu4 : (u.gpr .r4).toNat < 2 ^ p.hp := by rw [h4, hL.r23, BitVec.toNat_ofNat]; omega
  refine WP.seq (xmssCall_ok hz (by omega) hx hxn hK hcu h3 (by omega)
    (off := p.n + p.forsSigLen + j * p.xmssSigLen) (by rw [h5, hL.r20]) hoff hP.xpos heu
    fun s' hcs hpres he' hroot hsig hF => ?_)
  have g : ∀ r ∈ [Reg.r20, .r21, .r22, .r23], s'.gpr r = t.gpr r := fun r hr => by
    rw [hpres r (by revert r; decide), hgu r (by revert r; decide)]
  rw [← List.append_nil (([.addi .r20 .r20 p.xmssSigLen] : List Instr) ++ movV .r11 (2 ^ p.hp - 1) ++
    ([.logic .and .r23 .r22 .r11, .lsr .d .r22 .r22 p.hp, .addi .r21 .r21 1, .subi .r9 .r21 p.d] :
      List Instr))]
  refine next_ok (is := []) hP.xsl hP.hp9 (by omega) fun w o e20 e23 e22 e21 e9 =>
    WP.block_nil ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact hcs.of_frame hn hK o.rd o.wr o.sp (o.get .r19 (by decide)) (o.get .r28 (by decide))
      (fun r hr => o.get r (by revert r; decide))
      (rs := []) (fun x _ => by rw [o.mem]) (fun _ h => absurd h List.not_mem_nil)
  · rw [e20, g .r20 (by decide), hL.r20, KeyGen.addr_add, Nat.add_mul, Nat.one_mul, Nat.add_assoc]
  · rw [e21, g .r21 (by decide), hL.r21, BitVec.ofNat_add]
  · rw [e22, g .r22 (by decide), hL.r22, hsFold_succ]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, X86_64.SignTop.hsStep, Nat.mod_eq_of_lt hT',
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) hT')]
  · rw [hsFold_succ]
    apply BitVec.eq_of_toNat_eq
    have hmod := Nat.mod_lt (hsFold p M₀ (chunk (skB p σ) p.n 0) (chunk (skB p σ) p.n 2) T₀ I₀ j).2.1 (Nat.two_pow_pos p.hp)
    rw [e23, g .r22 (by decide), hL.r22, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hT']
    simp only [X86_64.SignTop.hsStep]
    exact (Nat.mod_eq_of_lt (by omega)).symm
  · rw [o.mem, hroot, hsFold_succ, key_chunk p σ (by decide)]
    rfl
  · have hsg1 : bytesAt s'.mem (σ.gpr .r9) (p.n + p.forsSigLen + j * p.xmssSigLen) =
        pre ++ (List.range j).flatMap (hsSig p M₀ (chunk (skB p σ) p.n 0) (chunk (skB p σ) p.n 2) T₀ I₀) := by
      rw [bytesAt_frame hF (fun r hr => ?_) (by omega)]
      · rw [bytesAt_frame hfu (fun r hr => ?_) (by omega)]
        · exact hL.sig
        simp only [adrsRegions, List.mem_flatMap, List.mem_range, List.mem_map] at hr
        obtain ⟨k, hk, b, hb, rfl⟩ := hr
        have := laneAdrs_lt (n := p.n) hn hk hb
        exact (hK.sig_scr.sub_left (Region.sub_prefix (base := σ.gpr .r9)
          (len := p.n + p.forsSigLen + j * p.xmssSigLen) (len' := p.sigLen) (by omega))).sub_right
          (Offset.sub_base _ (by simp only [scratchLen]; omega))
      rcases List.mem_append.mp hr with hr | hr
      · exact (hK.sig_scr.sub_left (Region.sub_prefix (base := σ.gpr .r9)
          (len := p.n + p.forsSigLen + j * p.xmssSigLen) (len' := p.sigLen) (by omega))).sub_right
          (changes_in hz r hr).1
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact Offset.base_disjoint _ (by omega) (by omega)
        · exact (KeyGen.stk0 _ _).symm
    have hsg2 : bytesAt s'.mem (σ.gpr .r9 + BitVec.ofNat 64 (p.n + p.forsSigLen + j * p.xmssSigLen)) p.xmssSigLen =
        hsSig p M₀ (chunk (skB p σ) p.n 0) (chunk (skB p σ) p.n 2) T₀ I₀ j := by
      have hmu : bytesAt u.mem (at' (σ.gpr .r10) Layout.oMsg) p.n =
          (hsFold p M₀ (chunk (skB p σ) p.n 0) (chunk (skB p σ) p.n 2) T₀ I₀ j).1 := by
        rw [bytesAt_frame hfu (fun r hr => ?_) (by omega)]
        · exact hL.msg
        simp only [adrsRegions, List.mem_flatMap, List.mem_range, List.mem_map] at hr
        obtain ⟨k, hk, b, hb, rfl⟩ := hr
        have := laneAdrs_lt (n := p.n) hn hk hb
        exact Offset.disjoint _ (by simp only [Layout.oMsg]; omega) (by simp only [Layout.oMsg]; omega) (by omega)
      rw [hsig hu4, h4, hL.r23, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), key_chunk p σ (by decide), hmu]
      rfl
    rw [o.mem, Nat.add_mul, Nat.one_mul, ← Nat.add_assoc, bytesAt_add'', hsg1, hsg2, List.range_succ,
      List.flatMap_append, List.flatMap_singleton, List.append_assoc]
  · exact ⟨_, by rw [o.mem]; exact he'⟩
  · rw [e9, g .r21 (by decide), hL.r21, BitVec.ofNat_add]

theorem sub_ne_zero {a b : Nat} (ha : a < b) (hb : b < 2 ^ 64) : BitVec.ofNat 64 a - BitVec.ofNat 64 b ≠ 0 := by
  intro h
  have h' : BitVec.ofNat 64 a = BitVec.ofNat 64 b := by
    have := congrArg (· + BitVec.ofNat 64 b) h
    simpa [BitVec.sub_add_cancel] using this
  have := congrArg BitVec.toNat h'
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show a < 2 ^ 64 by omega), Nat.mod_eq_of_lt hb] at this
  omega

/-- The layers. -/
theorem loop_ok {p : Params} (hP : LP p) {f : Impl.SlhDsa.PPC64LE.Shake.Fns}
    (hx : Verified PPC64LE.target (Impl.SlhDsa.PPC64LE.Shake.xmssCode p f) (xmssContract p))
    (hxn : (Impl.SlhDsa.PPC64LE.Shake.xmssCode p f).noFrames = true) (hd1 : 1 ≤ p.d)
    {σ t : State} (hK : SG p σ) {pre M₀ : List Byte} {T₀ I₀ : Nat} (hT : T₀ < 2 ^ 64) (hI : I₀ < 2 ^ p.hp)
    (hL : LI p σ pre M₀ T₀ I₀ 0 t) :
    WP isa (.loop (Impl.SlhDsa.PPC64LE.Shake.layerBody p f) (.nonzero .d .r9)) t (LI p σ pre M₀ T₀ I₀ p.d) := by
  have hd := hP.d22
  refine WP.loop (M := isa) (Inv := fun (n : Nat) (u : State) => ∃ j, j < p.d ∧ n = p.d - j ∧ LI p σ pre M₀ T₀ I₀ j u)
    (fun n s hs => ?_)
    p.d t (show ∃ j, j < p.d ∧ p.d = p.d - j ∧ LI p σ pre M₀ T₀ I₀ j t from ⟨0, by omega, by omega, hL⟩)
  obtain ⟨j, hj, hn, hs⟩ := hs
  refine WP.mono (layer_ok hP hx hxn hK hT hI hj hs) fun s' ⟨hs', h9⟩ => ?_
  rw [eval_nonzero, h9]
  by_cases e : j + 1 = p.d
  · left
    rw [e, BitVec.sub_self]
    exact ⟨rfl, e ▸ hs'⟩
  · right
    refine ⟨by rw [Option.some.injEq]; exact bne_iff_ne.mpr (sub_ne_zero (show j + 1 < p.d by omega) (by omega)),
      p.d - (j + 1), by omega, j + 1, by omega, rfl, hs'⟩

/-- `li d imm`, the link register kept. -/
theorem wp_liL {is : List Instr} {s : State} {Q : State → Prop} {d : Reg} {imm : Nat} (h : imm < 2 ^ 15)
    (k : ∀ s', Upd s s' d (BitVec.ofNat 64 imm) → s'.lr = s.lr → WP isa (.block is) s' Q) :
    WP isa (.block (.li d imm :: is)) s Q :=
  WP.cons (exec_li h) (k _ (Upd.write _ _ _) rfl)

/-- The epilogue: the return address and the caller's registers back, and 1. -/
theorem epi_ok {p : Params} {σ t : State} (hK : SG p σ) (hc : Ctx p σ t) :
    WP isa (.block (Impl.SlhDsa.PPC64LE.restoreRegsAt Layout.oTop Impl.SlhDsa.PPC64LE.Shake.topSaved ++
      ([.li .r3 1] : List Instr))) t fun w =>
      abiPreserved σ w ∧ (w.gpr .r3).setWidth 32 = 1 ∧ w.mem = t.mem := by
  have hw : (⟨σ.gpr .r10, scratchLen⟩ : Region) ∈ t.wr := by rw [hc.wr, hK.wr]; simp
  refine restoreRegsAt_ok topSaved_nodup ⟨by decide, by decide⟩
    (by rw [hc.r19]; exact KeyGen.in_scr' hw (by decide)) fun u o l v => ?_
  refine wp_liL (by decide) fun w u' l' => WP.block_nil ⟨⟨fun r hr => ?_, by rw [u'.sp, o.sp, hc.sp], ?_⟩,
    by rw [u'.gpr]; rfl, by rw [u'.mem, o.mem]⟩
  · rw [u'.other r (by revert r hr; decide)]
    rcases preserved_split r hr with h | hu
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
      rw [v i hi, hc.r19, hc.saved i (by rw [topSaved_len] at hi; omega),
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    · rw [o.get r (by revert r hu; decide), hc.cs r hu]
  · rw [l', l, hc.r19, topSaved_len]
    exact hc.lr

end VG.Proof.SlhDsa.PPC64LE.Sign
