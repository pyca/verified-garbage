module

-- separate module: a stage of xmssPk's proof, rebuilt only when it changes

public import VerifiedGarbage.Proof.SlhDsa.Arm.VerifyXmssChain
import VerifiedGarbage.Proof.SlhDsa.Lemmas
import VerifiedGarbage.Proof.Framework.Arm.Exec
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega

/-!
# SLH-DSA on ARMv7, `xmssPk`: the WOTS⁺ public key and the path

`T_len` of the chains' ends in lane 0 of `B`, to lane 0 of `A`'s message
(`wotsPk_ok`); then each height `z` of the path (`Impl.SlhDsa.Arm.Verify.pathBody`):
the node and the authentication path's node `z` in the order bit `z` of
`idx` says (`pp1_ok`, `pp2_ok`), the address (`pp3_ok`), one `H`
(`path_ok`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.Arm.VerifyXmss

open VG VG.Arm VG.Arm.Steps
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.Arm (Layout setField setFieldR copyWords)
open VG.Proof.SlhDsa (adrsOf path)
open VG.Proof.SlhDsa.Arm.Blocks
open VG.Proof.SlhDsa.Arm.VerifyBase
open VG.Proof.SlhDsa.Arm.VerifyFors (fA mA rB at'_shift toNat_add32 InCh inCh_laneA0 inCh_laneB0 inCh_tchA
  inCh_tchB low low_disj tch_low adrsA_eq msgA_eq zf_eq zf_bit eval_ne_dec ushr1)

variable {p : Params}

/-! ## The WOTS⁺ public key -/

theorem wotsPk_ok (hP : VP p) {σ : State} (c : Ctx p σ) {pk a : List Byte}
    (T : Thash4Impl p.family p.n) {f : Impl.SlhDsa.Arm.Shake.Fns} (ht4 : f.t4 = T.code) {u : State}
    (hu : CI p σ pk a p.len u) :
    WP isa (Impl.SlhDsa.Arm.Verify.wotsPk p f) u fun w =>
      XB p σ pk a w ∧ bytesAt w.mem (at' (σ.gpr .r0) (mA p)) p.n = wpk p σ pk a := by
  have hn := hP.n32
  have hn16 := hP.n16
  have hn4 := hP.n4
  have hl := hP.len
  have hln : p.len * p.n ≤ 67 * 32 := Nat.mul_le_mul (by omega) hn
  have hfit := c.fit
  have hLB0 : Layout.laneB 0 = 3264 := rfl
  have hw4 : 4 * (p.n / 4) = p.n := hP.nw
  have hfb := hu.xb
  have hwu : (⟨State.addr (σ.gpr .r0), 65536⟩ : Region) ∈ u.wr := by rw [hfb.wr]; exact c.scr
  have hao : (Impl.SlhDsa.Arm.Shake.layout p).adrsOff = p.n := rfl
  have hmo : (Impl.SlhDsa.Arm.Shake.layout p).msgOff = p.n + 32 := rfl
  have hB : (σ.gpr .r0).toNat + Layout.laneB 0 < 2 ^ 32 := by omega
  unfold Impl.SlhDsa.Arm.Verify.wotsPk
  simp only [hao, hmo, List.append_assoc]
  refine WP.seq (lea_ok (.inl (by decide)) fun u₁ v₁ => ?_)
  have e1 : u₁.gpr .r1 = σ.gpr .r0 + BitVec.ofNat 32 (Layout.laneB 0) := by rw [v₁.gpr, hfb.r4]
  have hw1 : (⟨State.addr (σ.gpr .r0), 65536⟩ : Region) ∈ u₁.wr := by rw [v₁.wr]; exact hwu
  refine setField_ok (by decide) (by omega) (by decide) (by rw [e1, toNat_add32 hB]; omega)
    (by rw [e1, at'_shift hB]; exact in_scr hw1 (by omega)) fun u₂ v₂ => ?_
  rw [e1, at'_shift hB, show Layout.laneB 0 + (p.n + 16) = Layout.laneB 0 + p.n + 16 by omega] at v₂
  have e2 : u₂.gpr .r1 = σ.gpr .r0 + BitVec.ofNat 32 (Layout.laneB 0) := by rw [v₂.gpr _ (by decide), e1]
  refine setFieldR_ok (by decide) (by omega) (by rw [e2, toNat_add32 hB]; omega)
    (by rw [e2, at'_shift hB, v₂.keep.wr]; exact in_scr hw1 (by omega)) fun u₃ v₃ => ?_
  rw [e2, at'_shift hB, v₂.gpr _ (by decide), v₁.other _ (by decide), hfb.r5,
    show Layout.laneB 0 + (p.n + 20) = Layout.laneB 0 + p.n + 20 by omega] at v₃
  have e3 : u₃.gpr .r1 = σ.gpr .r0 + BitVec.ofNat 32 (Layout.laneB 0) := by rw [v₃.gpr _ (by decide), e2]
  refine setField_ok (by decide) (by omega) (by decide) (by rw [e3, toNat_add32 hB]; omega)
    (by rw [e3, at'_shift hB, v₃.keep.wr, v₂.keep.wr]; exact in_scr hw1 (by omega)) fun u₄ v₄ => ?_
  rw [e3, at'_shift hB, show Layout.laneB 0 + (p.n + 24) = Layout.laneB 0 + p.n + 24 by omega] at v₄
  have e4 : u₄.gpr .r1 = σ.gpr .r0 + BitVec.ofNat 32 (Layout.laneB 0) := by rw [v₄.gpr _ (by decide), e3]
  rw [← List.append_nil (Impl.SlhDsa.Arm.setField .r1 (p.n + 28) 0)]
  refine setField_ok (by decide) (by omega) (by decide) (by rw [e4, toNat_add32 hB]; omega)
    (by rw [e4, at'_shift hB, v₄.keep.wr, v₃.keep.wr, v₂.keep.wr]; exact in_scr hw1 (by omega))
    fun u₅ v₅ => WP.block_nil ?_
  rw [e4, at'_shift hB, show Layout.laneB 0 + (p.n + 28) = Layout.laneB 0 + p.n + 28 by omega] at v₅
  have r4₅ : u₅.gpr .r4 = σ.gpr .r0 := by
    rw [v₅.gpr _ (by decide), v₄.gpr _ (by decide), v₃.gpr _ (by decide), v₂.gpr _ (by decide),
      v₁.other _ (by decide), hfb.r4]
  have g5 : ∀ r, r ≠ .r1 → r ≠ .r12 → u₅.gpr r = u.gpr r := fun r h1 h12 => by
    rw [v₅.gpr _ h12, v₄.gpr _ h12, v₃.gpr _ h12, v₂.gpr _ h12, v₁.other _ h1]
  have k5 : Keep u u₅ := (upd_keep v₁).trans (v₂.keep.trans (v₃.keep.trans (v₄.keep.trans v₅.keep)))
  have fF : Frame [⟨at' (σ.gpr .r0) (Layout.laneB 0 + p.n + 16), 16⟩] u.mem u₅.mem := by
    have f2 := frame_widen (y := Layout.laneB 0 + p.n + 16) (L := 16) v₂.frame (by xlay) (by xlay)
    have f3 := frame_widen (y := Layout.laneB 0 + p.n + 16) (L := 16) v₃.frame (by xlay) (by xlay)
    have f4 := frame_widen (y := Layout.laneB 0 + p.n + 16) (L := 16) v₄.frame (by xlay) (by xlay)
    have f5 := frame_widen (y := Layout.laneB 0 + p.n + 16) (L := 16) v₅.frame (by xlay) (by xlay)
    rw [v₁.mem] at f2
    exact f2.trans (f3.trans (f4.trans f5))
  have ci5 : CI p σ pk a p.len u₅ := hu.mono hP k5.sp k5.rd k5.wr
    (fun r hr => g5 r (by rcases hr with h | h | h | h | h <;> subst h <;> decide)
      (by rcases hr with h | h | h | h | h <;> subst h <;> decide)) fF
    (fun r hr => by rw [List.mem_singleton.mp hr]; exact inCh_laneB0 hP _ (by xlay) (by xlay))
    (fun r hr => by rw [List.mem_singleton.mp hr]; exact low_disj _ (.inl (by xlay)) (by xlay))
    (fun r hr => by rw [List.mem_singleton.mp hr]; exact disj_scr _ (.inr (by simp only [rB]; xlay)) (by xlay) (by xlay))
  have b16 : bytesAt u₅.mem (at' (σ.gpr .r0) (Layout.laneB 0 + p.n + 16)) 4 = toByte 1 4 := by
    rw [keepB v₅.frame (by xlay) (by xlay) (by xlay), keepB v₄.frame (by xlay) (by xlay) (by xlay),
      keepB v₃.frame (by xlay) (by xlay) (by xlay), v₂.bytes]
  have b20 : bytesAt u₅.mem (at' (σ.gpr .r0) (Layout.laneB 0 + p.n + 20)) 4 = toByte (idxOf σ) 4 := by
    rw [keepB v₅.frame (by xlay) (by xlay) (by xlay), keepB v₄.frame (by xlay) (by xlay) (by xlay), v₃.bytes]
  have b24 : bytesAt u₅.mem (at' (σ.gpr .r0) (Layout.laneB 0 + p.n + 24)) 4 = toByte 0 4 := by
    rw [keepB v₅.frame (by xlay) (by xlay) (by xlay), v₄.bytes]
  have b28 : bytesAt u₅.mem (at' (σ.gpr .r0) (Layout.laneB 0 + p.n + 28)) 4 = toByte 0 4 := v₅.bytes
  have hw5 : (⟨State.addr (σ.gpr .r0), 65536⟩ : Region) ∈ u₅.wr := by rw [k5.wr]; exact hwu
  have hlen : (p.n + 32 + p.len * p.n) % 8 = 0 := by
    rcases hP.n with e | e <;> rw [hl, e]
  have hlB : p.n + 32 + p.len * p.n ≤ Layout.strideB := by xlay
  refine WP.seq ?_
  rw [ht4]
  refine tcall_wp (o := Layout.oB) (st := Layout.strideB) (len := p.n + 32 + p.len * p.n) (by xlay) (by xlay)
    (by omega) hlen hlB (by xlay) hP.fam.lenT hfit T f.t4name r4₅ hw5 (ci5.xb.env.midAt (ci5.xb.env.seedB 0 (by decide))) fun w hrd hwr hsp hpres hfr hout => ?_
  have hLB : Layout.oB = Layout.laneB 0 := rfl
  rw [hLB] at hout hfr
  have e₁ := ci5.xb.env.seedB 0 (by decide)
  have e₂ := ci5.xb.env.adrsB 0 (by decide)
  have hends : bytesAt u₅.mem (at' (σ.gpr .r0) (Layout.laneB 0 + p.n + 32)) (p.len * p.n) =
      (List.range p.len).flatMap fun i => cEnd p σ pk a i := by
    rw [bytesAt_flat]
    refine Proof.SlhDsa.flatMap_range_congr fun i hi => ?_
    rw [← at'_add, ← ci5.ends i hi]
  rw [lane_msg e₁ e₂ b16 b20 b24 b28, hends, e₁,
    hP.fam.tw.T _ _ _ (env_pk_len ci5.xb.env) (Proof.SlhDsa.adrsOf_length (env_a_len ci5.xb.env) _ _ _ _)] at hout
  have r4w : w.gpr .r4 = σ.gpr .r0 := by rw [hpres _ (by decide) (by decide), r4₅]
  have fbw : XB p σ pk a w := ci5.xb.mono hP hsp hrd hwr (hpres _ (by decide) (by decide))
    (hpres _ (by decide) (by decide)) (hpres _ (by decide) (by decide)) hfr (inCh_tchB hP _)
    (tch_low _ (by xlay) (by xlay) (by xlay))
  have hB' : (σ.gpr .r0).toNat + (Layout.laneB 0 + p.n + 32) < 2 ^ 32 := by xlay
  refine lea_ok (.inl (by decide)) fun w₁ x₁ => ?_
  have e0 : w₁.gpr .r0 = σ.gpr .r0 + BitVec.ofNat 32 (Layout.laneB 0 + p.n + 32) := by
    rw [x₁.gpr, r4w, Nat.add_assoc]
  have r4₁ : w₁.gpr .r4 = σ.gpr .r0 := by rw [x₁.other _ (by decide), r4w]
  have hww : (⟨State.addr (σ.gpr .r0), 65536⟩ : Region) ∈ w₁.wr := by
    rw [x₁.wr, hwr, k5.wr]; exact hwu
  have esrc : at' (w₁.gpr .r0) 0 = at' (σ.gpr .r0) (Layout.laneB 0 + p.n + 32) := by
    rw [e0, at'_shift hB', Nat.add_zero]
  refine WP.mono (copyWords_ok (t := .r4) (sr := .r0) (d₁ := 0) (d₂ := mA p) (w := p.n / 4) (by decide)
    (by decide) (by omega) (by xlay) (by rw [e0, toNat_add32 hB']; omega) (by rw [r4₁]; xlay)
    (by rw [esrc, hw4]; exact in_scr' hww (by xlay)) (by rw [r4₁, hw4]; exact in_scr hww (by xlay))
    (by rw [r4₁, esrc, hw4]; exact disj_scr _ (.inl (by xlay)) (by xlay) (by xlay))) fun y hy => ?_
  rw [r4₁, esrc, hw4] at hy
  have fb₁ : XB p σ pk a w₁ := fbw.mono hP x₁.sp x₁.rd x₁.wr (by rw [x₁.other _ (by decide)])
    (by rw [x₁.other _ (by decide)]) (by rw [x₁.other _ (by decide)]) (W := []) (by rw [x₁.mem]; exact Frame.refl _ _)
    (fun _ h => absurd h List.not_mem_nil) (fun _ h => absurd h List.not_mem_nil)
  refine ⟨fb₁.mono hP hy.keep.sp hy.keep.rd hy.keep.wr (hy.gpr _ (by decide) (by decide))
    (hy.gpr _ (by decide) (by decide)) (hy.gpr _ (by decide) (by decide)) hy.frame
    (fun r hr => by rw [List.mem_singleton.mp hr]; exact inCh_laneA0 hP _ (by xlay) (by xlay))
    (fun r hr => by rw [List.mem_singleton.mp hr]; exact low_disj _ (.inl (by xlay)) (by xlay)), ?_⟩
  rw [bytesAt_ext hy.bytes, x₁.mem, hout]
  rfl

/-! ## The path -/

/-- At height `z` of the path: the node in lane 0 of `A`'s message, `z` in
`r10`, `⌊idx / 2^z⌋` in `r11`. -/
structure PI (p : Params) (σ : State) (pk a : List Byte) (z : Nat) (u : State) : Prop where
  xb : XB p σ pk a u
  zh : z ≤ p.hp
  r10 : u.gpr .r10 = BitVec.ofNat 32 z
  r11 : u.gpr .r11 = BitVec.ofNat 32 (idxOf σ / 2 ^ z)
  nd : bytesAt u.mem (at' (σ.gpr .r0) (mA p)) p.n = pnode p σ pk a z

/-- The authentication path's node `z`. -/
abbrev authZ (p : Params) (σ : State) (z : Nat) : List Byte := bytesAt σ.mem (sigX p σ (p.len + z)) p.n

/-- The message of height `z`: the node and the authentication path's node
`z`, in the order bit `z` of `idx` says. -/
def pMsg (p : Params) (σ : State) (pk a : List Byte) (z : Nat) : List Byte :=
  if idxOf σ / 2 ^ z % 2 = 0 then pnode p σ pk a z ++ authZ p σ z else authZ p σ z ++ pnode p σ pk a z

/-- The bytes of the authentication path's node `z < h′` are in the signature. -/
theorem sig_auth {z : Nat} (hz : z < p.hp) : (p.len + z) * p.n + p.n ≤ p.xmssSigLen := by
  have := Nat.mul_le_mul_right p.n (show p.len + z + 1 ≤ p.len + p.hp by omega)
  simp only [Params.xmssSigLen]; rw [Nat.succ_mul] at this; exact this

theorem idx_lt (hP : VP p) {σ : State} (c : Ctx p σ) : idxOf σ < 2 ^ 9 :=
  Nat.lt_of_lt_of_le c.idx (Nat.pow_le_pow_right (by decide) hP.hp)

/-- The first block of a height: the authentication path's node's address
to `r2`, and Z the bit's complement. -/
theorem pp1_ok (hP : VP p) {σ : State} (c : Ctx p σ) {pk a : List Byte} {z : Nat} (hz : z < p.hp) {u : State}
    (hu : PI p σ pk a z u) :
    WP isa (.block (([Impl.SlhDsa.Arm.mov .r2 .r10] : List Instr) ++ Impl.SlhDsa.Arm.mulN p.n .r2 ++
      ([.dp .add .r2 .r2 (.reg .r6)] : List Instr) ++ Impl.SlhDsa.Arm.addI .r2 (p.len * p.n) .r3 ++
      ([.dp .and .r0 .r11 (.imm 1), .cmp .r0 (.imm 0)] : List Instr))) u fun v =>
      (∀ r, r ≠ .r0 → r ≠ .r2 → r ≠ .r3 → v.gpr r = u.gpr r) ∧ v.mem = u.mem ∧ v.sp = u.sp ∧ v.rd = u.rd ∧
      v.wr = u.wr ∧ v.gpr .r2 = σ.gpr .r2 + BitVec.ofNat 32 ((p.len + z) * p.n) ∧
      v.z = decide (idxOf σ / 2 ^ z % 2 = 0) := by
  have hn := hP.n32
  have hl := hP.len
  have hh := hP.hp
  have hi := idx_lt hP c
  simp only [List.append_assoc]
  refine wp_movr fun u₁ v₁ => mulN_ok hP.nn fun u₂ v₂ => wp_addr fun u₃ v₃ => addI_ok (by decide) fun u₄ v₄ => ?_
  refine wp_dp (op := .and) (eval_imm (by decide)) fun u₅ v₅ => wp_cmp (eval_imm (by decide)) fun u₆ e₆ f₆ => ?_
  refine WP.block_nil ⟨fun r h0 h2 h3 => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e₆, v₅.other _ h0, v₄.other _ h2 h3, v₃.other _ h2, v₂.other _ h2, v₁.other _ h2]
  · rw [f₆.mem, v₅.mem, v₄.mem, v₃.mem, v₂.mem, v₁.mem]
  · rw [f₆.sp, v₅.sp, v₄.keep.sp, v₃.sp, v₂.sp, v₁.sp]
  · rw [f₆.rd, v₅.rd, v₄.keep.rd, v₃.rd, v₂.rd, v₁.rd]
  · rw [f₆.wr, v₅.wr, v₄.keep.wr, v₃.wr, v₂.wr, v₁.wr]
  · have hsl : (p.len + z) * p.n < 2 ^ 32 := by
      have := Nat.mul_le_mul (show p.len + z ≤ 76 by omega) hn; omega
    rw [e₆, v₅.other _ (by decide), v₄.gpr, v₃.gpr, v₂.gpr, v₁.gpr, v₂.other _ (by decide), v₁.other _ (by decide),
      hu.r10, hu.xb.r6, toNat32 (by omega)]
    rw [BitVec.add_comm (BitVec.ofNat 32 (z * p.n)), BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2
    rw [Nat.add_mul]; omega
  · rw [f₆.z, v₅.gpr]
    simp only [dpAp]
    rw [v₄.other _ (by decide) (by decide), v₃.other _ (by decide), v₂.other _ (by decide), v₁.other _ (by decide),
      hu.r11]
    exact zf_bit (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))

/-- The node and the authentication path's node to the message, in the order
the bit says (Z set if it is 0). -/
theorem pp2_ok (hP : VP p) {σ : State} (c : Ctx p σ) {pk a : List Byte} {z : Nat}
    (hz : z < p.hp) {v : State} (h4 : v.gpr .r4 = σ.gpr .r0)
    (h2 : v.gpr .r2 = σ.gpr .r2 + BitVec.ofNat 32 ((p.len + z) * p.n))
    (hw : (⟨State.addr (σ.gpr .r0), 65536⟩ : Region) ∈ v.wr) (hrd : v.rd = σ.rd)
    (hnd : bytesAt v.mem (at' (σ.gpr .r0) (mA p)) p.n = pnode p σ pk a z)
    (hf : Frame (changes p (σ.gpr .r0)) σ.mem v.mem) (hzf : v.z = decide (idxOf σ / 2 ^ z % 2 = 0)) :
    WP isa (.ite .eq (.block (copyWords .r4 (Impl.SlhDsa.Arm.Verify.msgA p + p.n) .r2 0 (p.n / 4)))
      (.block (copyWords .r4 (Impl.SlhDsa.Arm.Verify.msgA p + p.n) .r4 (Impl.SlhDsa.Arm.Verify.msgA p) (p.n / 4) ++
        copyWords .r4 (Impl.SlhDsa.Arm.Verify.msgA p) .r2 0 (p.n / 4)))) v fun w =>
      (∀ r, r ≠ .r12 → w.gpr r = v.gpr r) ∧ Keep v w ∧
      Frame [⟨at' (σ.gpr .r0) (mA p), 2 * p.n⟩] v.mem w.mem ∧
      bytesAt w.mem (at' (σ.gpr .r0) (mA p)) (2 * p.n) = pMsg p σ pk a z := by
  have hn := hP.n32
  have hn16 := hP.n16
  have hn4 := hP.n4
  have hfit := c.fit
  have hsl := c.sig_fit
  have hLA0 : Layout.laneA 0 = 2752 := rfl
  have hpc := sig_auth (p := p) hz
  have hG : (σ.gpr .r2).toNat + (p.len + z) * p.n < 2 ^ 32 := by omega
  have esrc : at' (v.gpr .r2) 0 = sigX p σ (p.len + z) := by rw [h2, at'_shift hG, Nat.add_zero]; rfl
  have hw4 : 4 * (p.n / 4) = p.n := hP.nw
  have hsrc : InRegions (v.rd ++ v.wr) (at' (v.gpr .r2) 0) (4 * (p.n / 4)) := by
    rw [esrc, hrd, hw4]
    exact ⟨_, List.mem_append_left _ c.sig_rd, Offset.contains_base _ (by omega) (by omega)⟩
  have hsd : Region.Disjoint ⟨sigX p σ (p.len + z), p.n⟩ ⟨State.addr (σ.gpr .r0), 65536⟩ :=
    (c.reg.rd_scr _ List.mem_cons_self).sub_left (Offset.sub_base _ (by omega))
  have auth : ∀ (m : Mem), Frame (changes p (σ.gpr .r0)) σ.mem m → ∀ (m' : Mem) (y l : Nat), y + l ≤ 65536 →
      Frame [⟨at' (σ.gpr .r0) y, l⟩] m m' →
      bytesAt m' (sigX p σ (p.len + z)) p.n = authZ p σ z := fun m hm m' y l hyl hm' => by
    rw [bytesAt_keep hm' (fun r hr => by rw [List.mem_singleton.mp hr]; exact disj_of_scr hsd hyl) (by omega),
      sigX, sig_keep hP c hm (VerifyFors.changes_sub hP _) hpc]
    rfl
  have dS : Region.Disjoint ⟨at' (σ.gpr .r0) (mA p + p.n), p.n⟩ ⟨sigX p σ (p.len + z), p.n⟩ :=
    (disj_of_scr hsd (by xlay)).symm
  have dS' : Region.Disjoint ⟨at' (σ.gpr .r0) (mA p), p.n⟩ ⟨sigX p σ (p.len + z), p.n⟩ :=
    (disj_of_scr hsd (by xlay)).symm
  have dM : Region.Disjoint ⟨at' (σ.gpr .r0) (mA p + p.n), p.n⟩ ⟨at' (σ.gpr .r0) (mA p), p.n⟩ :=
    disj_scr _ (.inr (by xlay)) (by xlay) (by xlay)
  have hr2 : (v.gpr .r2).toNat + 0 + 4 * (p.n / 4) ≤ 2 ^ 32 := by rw [h2, toNat_add32 hG]; omega
  simp only [msgA_eq]
  refine WP.ite v.z (eval_eq v) (fun hb => ?_) (fun hb => ?_)
  · rw [hb] at hzf
    have hbit : idxOf σ / 2 ^ z % 2 = 0 := of_decide_eq_true hzf.symm
    have c1 := copyWords_ok (s := v) (t := .r4) (sr := .r2) (d₁ := 0) (d₂ := mA p + p.n) (w := p.n / 4)
      (by decide) (by decide) (by omega) (by xlay) hr2 (by rw [h4]; xlay) hsrc
      (by rw [h4, hw4]; exact in_scr hw (by xlay)) (by rw [h4, esrc, hw4]; exact dS)
    refine WP.mono c1 fun w hc => ?_
    rw [h4, esrc, hw4] at hc
    have fw : Frame [⟨at' (σ.gpr .r0) (mA p), 2 * p.n⟩] v.mem w.mem := frame_widen hc.frame (by xlay) (by xlay)
    refine ⟨fun r h => hc.gpr r h h, hc.keep, fw, ?_⟩
    rw [Nat.two_mul, bytesAt_add, ← at'_add, keepB hc.frame (by xlay) (by xlay) (by xlay), hnd, bytesAt_ext hc.bytes,
      auth v.mem hf v.mem 0 0 (by omega) (Frame.refl _ _)]
    simp only [pMsg, hbit, ↓reduceIte]
  · rw [hb] at hzf
    have hbit : ¬ idxOf σ / 2 ^ z % 2 = 0 := of_decide_eq_false hzf.symm
    have c1 := copyWords_ok (s := v) (t := .r4) (sr := .r4) (d₁ := mA p) (d₂ := mA p + p.n) (w := p.n / 4)
      (by decide) (by decide) (by xlay) (by xlay) (by rw [h4]; xlay) (by rw [h4]; xlay)
      (by rw [h4, hw4]; exact in_scr' hw (by xlay)) (by rw [h4, hw4]; exact in_scr hw (by xlay))
      (by rw [h4, hw4]; exact dM)
    refine WP.block_append (WP.mono c1 fun w₁ c₁ => ?_)
    rw [h4, hw4] at c₁
    have g₁ : w₁.gpr .r2 = v.gpr .r2 := c₁.gpr _ (by decide) (by decide)
    have g₄ : w₁.gpr .r4 = v.gpr .r4 := c₁.gpr _ (by decide) (by decide)
    have c2 := copyWords_ok (s := w₁) (t := .r4) (sr := .r2) (d₁ := 0) (d₂ := mA p) (w := p.n / 4)
      (by decide) (by decide) (by omega) (by xlay) (by rw [g₁]; exact hr2) (by rw [g₄, h4]; xlay)
      (by rw [g₁, c₁.keep.rd, c₁.keep.wr]; exact hsrc)
      (by rw [g₄, h4, hw4, c₁.keep.wr]; exact in_scr hw (by xlay))
      (by rw [g₄, g₁, h4, esrc, hw4]; exact dS')
    refine WP.mono c2 fun w hc => ?_
    rw [g₄, g₁, h4, esrc, hw4] at hc
    have fw : Frame [⟨at' (σ.gpr .r0) (mA p), 2 * p.n⟩] v.mem w.mem :=
      (frame_widen c₁.frame (by xlay) (by xlay)).trans (frame_widen hc.frame (by xlay) (by xlay))
    refine ⟨fun r h => by rw [hc.gpr r h h, c₁.gpr r h h], c₁.keep.trans hc.keep, fw, ?_⟩
    rw [Nat.two_mul, bytesAt_add, ← at'_add, bytesAt_ext hc.bytes, keepB hc.frame (by xlay) (by xlay) (by xlay),
      bytesAt_ext c₁.bytes, hnd, auth v.mem hf w₁.mem (mA p + p.n) p.n (by xlay)
        (frame_widen c₁.frame (by xlay) (by xlay))]
    simp only [pMsg, hbit, ↓reduceIte]

/-- The address of height `z + 1`: the type `TREE`, the height, the index. -/
theorem pp3_ok {S : BitVec 32} {v : State} {z L : Nat} (hL : L < 2 ^ 32) (hz : z < 15) (hn : p.n ≤ 32)
    (hfit : S.toNat + 65536 ≤ 2 ^ 32) (h4 : v.gpr .r4 = S) (h10 : v.gpr .r10 = BitVec.ofNat 32 z)
    (h11 : v.gpr .r11 = BitVec.ofNat 32 (L / 2 ^ z)) (hw : (⟨State.addr S, 65536⟩ : Region) ∈ v.wr) :
    WP isa (.block (setField .r4 (Impl.SlhDsa.Arm.Verify.adrsA p 16) 2 ++
      setField .r4 (Impl.SlhDsa.Arm.Verify.adrsA p 20) 0 ++ ([.dp .add .r0 .r10 (.imm 1)] : List Instr) ++
      setFieldR .r4 (Impl.SlhDsa.Arm.Verify.adrsA p 24) .r0 ++ ([.mov .r11 (.shifted .r11 .lsr 1)] : List Instr) ++
      setFieldR .r4 (Impl.SlhDsa.Arm.Verify.adrsA p 28) .r11))
      v fun w => (∀ r, r ≠ .r0 → r ≠ .r11 → r ≠ .r12 → w.gpr r = v.gpr r) ∧
        w.gpr .r11 = BitVec.ofNat 32 (L / 2 ^ (z + 1)) ∧ Keep v w ∧ Frame [⟨at' S (fA p 16), 16⟩] v.mem w.mem ∧
        bytesAt w.mem (at' S (fA p 16)) 4 = toByte 2 4 ∧
        bytesAt w.mem (at' S (fA p 20)) 4 = toByte 0 4 ∧
        bytesAt w.mem (at' S (fA p 24)) 4 = toByte (z + 1) 4 ∧
        bytesAt w.mem (at' S (fA p 28)) 4 = toByte (L / 2 ^ (z + 1)) 4 := by
  have hLA0 : Layout.laneA 0 = 2752 := rfl
  have hq : L / 2 ^ z < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hL
  simp only [List.cons_append, List.nil_append, List.append_assoc, adrsA_eq]
  refine setField_ok (by decide) (by xlay) (by decide) (by rw [h4]; xlay) (by rw [h4]; exact in_scr hw (by xlay))
    fun v₁ u₁ => ?_
  rw [h4] at u₁
  have r4₁ : v₁.gpr .r4 = S := by rw [u₁.gpr _ (by decide), h4]
  refine setField_ok (by decide) (by xlay) (by decide) (by rw [r4₁]; xlay)
    (by rw [r4₁, u₁.keep.wr]; exact in_scr hw (by xlay)) fun v₂ u₂ => ?_
  rw [r4₁] at u₂
  have r4₂ : v₂.gpr .r4 = S := by rw [u₂.gpr _ (by decide), r4₁]
  refine wp_dp (op := .add) (eval_imm (by decide)) fun v₃ u₃ => ?_
  have e0 : v₃.gpr .r0 = BitVec.ofNat 32 (z + 1) := by
    rw [u₃.gpr, u₂.gpr _ (by decide), u₁.gpr _ (by decide), h10]; simp only [dpAp]
    exact (BitVec.ofNat_add z 1).symm
  have r4₃ : v₃.gpr .r4 = S := by rw [u₃.other _ (by decide), r4₂]
  have w₃ : (⟨State.addr S, 65536⟩ : Region) ∈ v₃.wr := by rw [u₃.wr, u₂.keep.wr, u₁.keep.wr]; exact hw
  refine setFieldR_ok (by decide) (by xlay) (by rw [r4₃]; xlay) (by rw [r4₃]; exact in_scr w₃ (by xlay))
    fun v₄ u₄ => ?_
  rw [r4₃, e0, toNat32 (by omega)] at u₄
  have r4₄ : v₄.gpr .r4 = S := by rw [u₄.gpr _ (by decide), r4₃]
  refine wp_mov (eval_lsr (by decide)) fun v₅ u₅ => ?_
  have e11 : v₅.gpr .r11 = BitVec.ofNat 32 (L / 2 ^ (z + 1)) := by
    rw [u₅.gpr, u₄.gpr _ (by decide), u₃.other _ (by decide), u₂.gpr _ (by decide), u₁.gpr _ (by decide), h11,
      ushr1 hq, Proof.SlhDsa.div_two_pow_succ]
  have r4₅ : v₅.gpr .r4 = S := by rw [u₅.other _ (by decide), r4₄]
  rw [← List.append_nil (setFieldR .r4 (fA p 28) .r11)]
  refine setFieldR_ok (by decide) (by xlay) (by rw [r4₅]; xlay)
    (by rw [r4₅, u₅.wr, u₄.keep.wr]; exact in_scr w₃ (by xlay)) fun v₆ u₆ => WP.block_nil ?_
  rw [r4₅, e11, toNat32 (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hL)] at u₆
  refine ⟨fun r h0 h11 h12 => by
    rw [u₆.gpr _ h12, u₅.other _ h11, u₄.gpr _ h12, u₃.other _ h0, u₂.gpr _ h12, u₁.gpr _ h12], ?_,
    u₁.keep.trans (u₂.keep.trans ((upd_keep u₃).trans (u₄.keep.trans ((upd_keep u₅).trans u₆.keep)))), ?_,
    ?_, ?_, ?_, u₆.bytes⟩
  · rw [u₆.gpr _ (by decide), e11]
  · have f1 := frame_widen (y := fA p 16) (L := 16) u₁.frame (by xlay) (by xlay)
    have f2 := frame_widen (y := fA p 16) (L := 16) u₂.frame (by xlay) (by xlay)
    have f4 := frame_widen (y := fA p 16) (L := 16) u₄.frame (by xlay) (by xlay)
    have f6 := frame_widen (y := fA p 16) (L := 16) u₆.frame (by xlay) (by xlay)
    rw [u₃.mem] at f4
    rw [u₅.mem] at f6
    exact f1.trans (f2.trans (f4.trans f6))
  · rw [keepB u₆.frame (by xlay) (by xlay) (by xlay), u₅.mem, keepB u₄.frame (by xlay) (by xlay) (by xlay), u₃.mem,
      keepB u₂.frame (by xlay) (by xlay) (by xlay), u₁.bytes]
  · rw [keepB u₆.frame (by xlay) (by xlay) (by xlay), u₅.mem, keepB u₄.frame (by xlay) (by xlay) (by xlay), u₃.mem,
      u₂.bytes]
  · rw [keepB u₆.frame (by xlay) (by xlay) (by xlay), u₅.mem, u₄.bytes]

/-- Node `z + 1` of the path, from node `z`. -/
theorem pnode_succ (hP : VP p) {σ : State} {pk a : List Byte} {z : Nat} (hz : z < p.hp) :
    pnode p σ pk a (z + 1) =
      H p pk (adrsOf a 2 0 (z + 1) (idxOf σ / 2 ^ (z + 1))) (pMsg p σ pk a z) := by
  have hn := hP.n32
  have hc : chunk (bytesAt σ.mem (sigX p σ p.len) (p.hp * p.n)) p.n z = authZ p σ z := by
    rw [chunk_bytesAt _ _ (by
      have := Nat.mul_le_mul_right p.n (show z + 1 ≤ p.hp by omega); rw [Nat.succ_mul, Nat.mul_comm z] at this
      exact this)]
    simp only [sigX, authZ]
    rw [ofNat_add', Nat.add_mul, Nat.mul_comm p.n z]
  simp only [pnode, path, pMsg, hc]

end VG.Proof.SlhDsa.Arm.VerifyXmss
