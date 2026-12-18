module

-- separate module: FORS's block and call, rebuilt only when forsPk's contract or the lanes' blocks change

public import VerifiedGarbage.Proof.SlhDsa.RISCV64.VerifyTopCtx
public import VerifiedGarbage.Proof.SlhDsa.RISCV64.VerifyForsMain
public import VerifiedGarbage.Proof.SlhDsa.RISCV64.VerifyXmss
public import VerifiedGarbage.Proof.Framework.RISCV64.CallAny
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset

/-!
# SLH-DSA on RISC-V, `verify`: FORS

After the digest (`DB`, `Base` with the digest at `oDigest`): `prepCall`
(`prep_step`); the block that copies `PK.seed` to the lanes, reads the
digest's indices (`parseIdx_ok`, the big-endian bytes a byte at a time,
`loadBE_ok`), writes layer 0's tree address to the lanes and sets
`forsPk`'s arguments (`fblock_ok`, to `FPre`); and the call of `forsPk`
(`fors_ok`), which leaves FORS's public key `pkF` at `oMsg` (`FP`). What the
callees change is free (`Free2`: apart from `oTop` to the digest's end).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.RISCV64.VerifyTop

open VG VG.RISCV64 VG.RISCV64.Steps VG.Proof.SlhDsa.RISCV64.Blocks VG.Proof.SlhDsa.RISCV64.Top
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.RISCV64
open VG.Proof.SlhDsa (layerTree treeAdrs forsAdrs)
open VG.Proof.SlhDsa.X86_64.VerifyTop (VPar os2ip_take os2ip_lt toInt_eq)

/-! ## What `verify` needs of its parameter set and functions -/

/-- The parameter set and functions `verify` is proved for: the sizes, the
heights, `thash` of four lanes and of one verified with the stack they take,
and `prepCall`. -/
structure VOk (p : Params) (f : Shake.Fns) : Prop where
  par : VPar p
  sz : Sz p
  fa : ForsPk.FA p
  hh : p.hp = 3 ∨ p.hp = 4 ∨ p.hp = 8 ∨ p.hp = 9
  t4 : Verified RISCV64.target f.t4 (thash4Contract (famOf p) 4 p.n)
  t4d : sdepth f.t4 ≤ 608
  t1 : Verified RISCV64.target f.t1 (thash4Contract (famOf p) 1 p.n)
  t1d : sdepth f.t1 ≤ 608
  prep : PrepOk p f

/-! ## Past the digest -/

/-- `Base`, with the digest at `oDigest`. -/
structure DB (p : Params) (W : Nat) (σ : State) (S : Addr) (u : State) : Prop extends Base p W σ S u where
  dig : bytesAt u.mem (at' S Layout.oDigest) p.m = Dv p σ

/-- A region a step after the digest may change: apart from `oTop` to the
digest's end, in `scratch` or in the `W` bytes below the stack pointer. -/
def Free2 (σ : State) (W : Nat) (S : Addr) (r : Region) : Prop :=
  Region.Disjoint ⟨at' S Layout.oTop, 320⟩ r ∧ (Region.Sub r ⟨S, 65536⟩ ∨ Region.Sub r (below σ.sp W))

section
variable {p : Params} {W : Nat} {σ : State} {S : Addr}

theorem DB.of_frame (hn : p.n ≤ 32) (hm : p.m ≤ 64) {u t : State} (h : DB p W σ S u) (hrd : t.rd = u.rd)
    (hwr : t.wr = u.wr) (hsp : t.sp = u.sp) (hg : ∀ r ∈ baseRegs, t.gpr r = u.gpr r) {rs : List Region}
    (hf : Frame rs u.mem t.mem) (hd : ∀ r ∈ rs, Free2 σ W S r) : DB p W σ S t :=
  ⟨h.toBase.of_frame hn hrd hwr hsp hg hf fun r hr =>
      ⟨(hd r hr).1.sub_left (Offset.sub S (Nat.le_refl _) (by decide)), (hd r hr).2⟩,
    by rw [bytesAt_frame hf (fun r hr => (hd r hr).1.sub_left (Offset.sub S (by decide)
      (by simp only [Layout.oDigest, Layout.oTop]; omega))) (by omega), h.dig]⟩

/-- What a callee on `scratch` changes, the stack `thash`'s permutation uses included. -/
theorem changes_free2 (hz : Sz p) (hK : VG p W σ) (hS : σ.gpr .a7 = S) (hW : 608 ≤ W) (hW' : W < 2 ^ 64) :
    ∀ r ∈ changes p S ++ [below σ.sp 608], Free2 σ W S r := by
  have hn := hz.n32
  have hfit : S.toNat + 65536 ≤ 2 ^ 64 := by rw [← hS]; exact hK.f_scr
  have eT : Layout.oTop = 512 := rfl
  have hT : (512 : Nat) + 320 ≤ 2 ^ 64 := by decide
  have one : ∀ {o l : Nat}, (o + l ≤ 512 ∨ 832 ≤ o) → o + l ≤ 65536 → Free2 σ W S ⟨at' S o, l⟩ := fun h h' =>
    ⟨Offset.disjoint S (by rw [eT]; omega) hT (by omega), .inl (Offset.sub_base S h')⟩
  intro r hr
  simp only [changes, laneTails, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_range, List.not_mem_nil,
    or_false] at hr
  rcases hr with (((h | h) | ⟨k, hk, h | h⟩) | (h | h | h | h | h)) | h <;> subst h
  · exact one (by simp only [Layout.oW]; omega) (by simp only [Layout.oW, workUsed]; omega)
  · exact one (by simp only [Layout.oVars, Layout.frameLen]; omega) (by simp only [Layout.oVars, Layout.frameLen]; omega)
  · exact one (by simp only [Layout.laneA, Layout.oA, Layout.strideA]; omega)
      (by simp only [Layout.laneA, Layout.oA, Layout.strideA]; omega)
  · exact one (by simp only [Layout.laneB, Layout.oB, Layout.oW, Layout.workLen, Layout.strideB]; omega)
      (by simp only [Layout.laneB, Layout.oB, Layout.oW, Layout.workLen, Layout.strideB]; omega)
  · exact one (by simp only [Layout.oDigits]; omega) (by simp only [Layout.oDigits]; omega)
  · exact one (by simp only [Layout.oN, Layout.oB, Layout.oW, Layout.workLen, Layout.strideB]; omega)
      (by simp only [Layout.oN, Layout.oB, Layout.oW, Layout.workLen, Layout.strideB, Layout.nodeSlots]; omega)
  · exact one (by simp only [Layout.oRoots, Layout.oN, Layout.oB, Layout.oW, Layout.workLen, Layout.strideB,
      Layout.nodeSlots]; omega) (by simp only [Layout.oRoots, Layout.oN, Layout.oB, Layout.oW, Layout.workLen,
        Layout.strideB, Layout.nodeSlots]; omega)
  · exact one (by simp only [Layout.oMsg]; omega) (by simp only [Layout.oMsg]; omega)
  · exact one (by simp only [Layout.oFidx]; omega) (by simp only [Layout.oFidx]; omega)
  · have hs : Region.Sub (below σ.sp 608) (below σ.sp W) := below_sub hW hW'
    exact ⟨((hK.stk_scr.sub_left hs).sub_right (by rw [hS]; exact Offset.sub_base S (by decide))).symm, .inr hs⟩

theorem seed_free2 (hn : p.n ≤ 32) :
    ∀ r ∈ seedRegions p.n S, Free2 σ W S r := by
  intro r hr
  simp only [seedRegions, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hr
  obtain ⟨k, hk, rfl | rfl⟩ := hr
  · exact ⟨Offset.disjoint S (.inl (by simp only [laneA_eq, Layout.oTop]; omega)) (by decide)
      (by simp only [laneA_eq]; omega), .inl (Offset.sub_base S (by simp only [laneA_eq]; omega))⟩
  · exact ⟨Offset.disjoint S (.inl (by simp only [laneB_eq, Layout.oTop]; omega)) (by decide)
      (by simp only [laneB_eq]; omega), .inl (Offset.sub_base S (by simp only [laneB_eq]; omega))⟩

theorem adrs_free2 (hn : p.n ≤ 32) :
    ∀ r ∈ adrsRegions p.n S, Free2 σ W S r := by
  intro r hr
  simp only [adrsRegions, List.mem_flatMap, List.mem_range, List.mem_map] at hr
  obtain ⟨k, hk, b, hb, rfl⟩ := hr
  have := laneAdrs_lt (n := p.n) hn hk hb
  have h1 : 1024 ≤ laneAdrs p.n k b := by simp only [laneAdrs, laneA_eq, laneB_eq]; split <;> omega
  exact ⟨Offset.disjoint S (.inl (by simp only [Layout.oTop]; omega)) (by decide) (by omega),
    .inl (Offset.sub_base S (by omega))⟩

/-! ## `prepCall` -/

/-- `prepCall`: `work` ready for `PK.seed`, keeping `DB`. -/
theorem prep_step (hz : Sz p) (hm : p.m ≤ 64) {f : Shake.Fns} (hprep : PrepOk p f) (hK : VG p W σ)
    (hS : σ.gpr .a7 = S) {u : State} (hu : DB p W σ S u) :
    WP isa (Shake.prepCall f) u fun t => DB p W σ S t ∧ (famOf p).Ready t.mem (at' S Layout.oW) (PKs p σ) := by
  have hfit : S.toNat + 65536 ≤ 2 ^ 64 := by rw [← hS]; exact hK.f_scr
  have hw : (⟨S, 65536⟩ : Region) ∈ u.wr := by rw [hu.wr, hK.wr, hS]; simp
  refine WP.mono (hprep u S hu.s2 hw hfit (by rw [← hS]; exact hK.al_scr)) fun t ht => ⟨hu.of_frame hz.n32 hm ht.rd
    ht.wr ht.sp (fun r hr => ht.cs r (by revert hr; revert r; decide)) ht.frame fun r hr => ?_, ?_⟩
  · simp only [List.mem_singleton] at hr; subst hr
    exact ⟨Offset.disjoint S (.inl (by decide)) (by decide) (by simp only [Layout.oW, workLen]; omega),
      .inl (Offset.sub_base S (by decide))⟩
  · have e : bytesAt u.mem (at' S Layout.oPkSeed) p.n = PKs p σ := by
      have := hu.keys 0 (by decide)
      rwa [Nat.mul_zero, Nat.add_zero, Nat.mul_zero, BitVec.add_zero] at this
    rw [← e]; exact ht.ready

end

/-! ## The indices of the digest -/

theorem shl_or_byte (x : BitVec 64) (b : BitVec 8) (hx : x.toNat < 2 ^ 56) :
    ((x <<< 8) ||| b.setWidth 64).toNat = x.toNat * 256 + b.toNat := by
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (a := b.toNat) (by have := b.isLt; omega), Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega),
    ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt b.isLt, Nat.shiftLeft_eq]

theorem os2ip_snoc' (l : List Byte) (b : Byte) : Spec.Rsa.os2ip (l ++ [b]) = Spec.Rsa.os2ip l * 256 + b.toNat := by
  rw [X86_64.VerifyTop.os2ip_append]
  simp [Spec.Rsa.os2ip]

section
variable {is : List Instr} {s : State} {Q : State → Prop}

/-- `loadBE d o w`: the `w ≤ 8` bytes at `scratch + o`, big-endian, to `d`, through `t0`. -/
theorem loadBE_ok {d : Reg} (hd : d ∉ [Reg.t0, .s2]) {o w : Nat} (hw : w ≤ 8) (ho : o + w ≤ 2048) {S : Addr}
    (hS : s.gpr .s2 = S) (hin : ∀ j < w, InRegions (s.rd ++ s.wr) (at' S (o + j)) 1)
    (k : ∀ s', Only [d, .t0] s s' → s'.gpr d = BitVec.ofNat 64 (Spec.Rsa.os2ip (bytesAt s.mem (at' S o) w)) →
      WP isa (.block is) s' Q) :
    WP isa (.block (Shake.loadBE d o w ++ is)) s Q := by
  unfold Shake.loadBE
  rw [List.cons_append]
  refine wp_li (imm := 0) (by decide) fun s₀ u₀ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (wp_range_flatMap (P := fun j t => Only [d, .t0] s t ∧
      t.gpr d = BitVec.ofNat 64 (Spec.Rsa.os2ip (bytesAt s.mem (at' S o) j))) w
    ⟨(upd_only u₀).mono (by simp), by rw [u₀.gpr]; rfl⟩ fun j hj t ⟨ot, et⟩ => ?_) fun t ⟨ot, et⟩ => k t ot et
  have hds : d ≠ .s2 := fun e => hd (by simp [e])
  have hd0 : d ≠ .t0 := fun e => hd (by simp [e])
  have hS' : t.gpr .s2 = S := by rw [ot.get .s2 (by simp [Ne.symm hds]), hS]
  rw [← List.append_nil [Instr.shift .sll .d d d 8, .load .b .t0 .s2 (o + j), .logic .or d d .t0]]
  simp only [List.cons_append, List.nil_append]
  refine wp_sll (by decide) fun t₁ u₁ => wp_lbu (a := at' S (o + j)) (by omega) (by rw [u₁.other _ (Ne.symm hds), hS'])
    (by rw [u₁.rd, u₁.wr, ot.rd, ot.wr]; exact hin j hj) fun t₂ u₂ => wp_or fun t₃ u₃ => WP.block_nil ⟨?_, ?_⟩
  · exact (((ot.trans (upd_only u₁)).trans (upd_only u₂)).trans (upd_only u₃)).mono (by simp)
  · have hlt : Spec.Rsa.os2ip (bytesAt s.mem (at' S o) j) < 2 ^ 56 := by
      have := os2ip_lt (bytesAt s.mem (at' S o) j)
      rw [bytesAt_length] at this
      exact Nat.lt_of_lt_of_le this (by
        calc 256 ^ j ≤ 256 ^ 7 := Nat.pow_le_pow_right (by decide) (by omega)
          _ = 2 ^ 56 := by decide)
    rw [u₃.gpr, u₂.other _ hd0, u₂.gpr, u₁.gpr, et, u₁.mem, ot.mem]
    refine ofNat_of_toNat ?_
    rw [shl_or_byte _ _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hlt),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Top.bytesAt_add,
      show bytesAt s.mem (at' S o + BitVec.ofNat 64 j) 1 = [s.mem (at' S (o + j))] by
        simp only [bytesAt, List.range_one, List.map_cons, List.map_nil, at_add, Nat.add_zero],
      os2ip_snoc']

end

theorem toNat_shl_shr (x : BitVec 64) {k : Nat} (hk : k ≤ 64) : ((x <<< k) >>> k).toNat = x.toNat % 2 ^ (64 - k) := by
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  rw [show (2 : Nat) ^ 64 = 2 ^ (64 - k) * 2 ^ k by rw [← Nat.pow_add]; congr 1; omega_using [hk],
    Nat.mul_mod_mul_right, Nat.mul_div_cancel _ (Nat.pow_pos (by decide))]

theorem bytesAt_take' (m : Mem) (a : Addr) {k L : Nat} (h : k ≤ L) : (bytesAt m a L).take k = bytesAt m a k := by
  have e := Top.bytesAt_add m a k (L - k)
  rw [Nat.add_sub_cancel' h] at e
  rw [e, List.take_left' (by simp [bytesAt])]

theorem bytesAt_drop_take (m : Mem) (a : Addr) {d k L : Nat} (h : d + k ≤ L) :
    ((bytesAt m a L).drop d).take k = bytesAt m (a + BitVec.ofNat 64 d) k := by
  have e := Top.bytesAt_add m a d (L - d)
  rw [Nat.add_sub_cancel' (by omega_using [h])] at e
  rw [e, List.drop_left' (by simp [bytesAt]), bytesAt_take' _ _ (by omega_using [h])]

section
variable {is : List Instr} {s : State} {Q : State → Prop}

theorem wp_ifMask {c : Prop} [Decidable c] {d : Reg} {k : Nat} (hk : c → k < 64)
    (h : ∀ s', Only [d] s s' → s'.gpr d = (if c then (s.gpr d <<< k) >>> k else s.gpr d) →
      WP isa (.block is) s' Q) :
    WP isa (.block ((if c then [Instr.shift .sll .d d d k, .shift .srl .d d d k] else []) ++ is)) s Q := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte, List.cons_append, List.nil_append]
    exact wp_sll (hk hc) fun s₁ u₁ => wp_srl (hk hc) fun s₂ u₂ =>
      h s₂ (((upd_only u₁).trans (upd_only u₂)).mono (by simp)) (by rw [u₂.gpr, u₁.gpr]; simp [hc])
  · simp only [hc, ↓reduceIte, List.nil_append]
    exact h s (Only.refl _ _) (by simp [hc])

/-- `parseIdx`: `idx_tree` and `idx_leaf` of the digest at `oDigest` to `s5`
and `s6`. -/
theorem parseIdx_ok {p : Params} (hp : VPar p) {S : Addr} (hS : s.gpr .s2 = S)
    (hw : (⟨S, 65536⟩ : Region) ∈ s.wr)
    (k : ∀ s', Only [.t2, .t0, .s5, .t3, .s6] s s' →
      s'.gpr .s5 = BitVec.ofNat 64 (splitDigest p (bytesAt s.mem (at' S Layout.oDigest) p.m)).2.1 →
      s'.gpr .s6 = BitVec.ofNat 64 (splitDigest p (bytesAt s.mem (at' S Layout.oDigest) p.m)).2.2 →
      WP isa (.block is) s' Q) :
    WP isa (.block (Shake.parseIdx p ++ is)) s Q := by
  have rd := hp.rd
  have hm := hp.m
  have hti := hp.ti8
  have hli := hp.li
  have htb := hp.tb
  have htb' := hp.tb'
  have hhd := hp.hd
  have hp9 := hp.hp9
  have eD : Layout.oDigest = 768 := rfl
  simp only [Shake.parseIdx, List.append_assoc]
  refine loadBE_ok (d := .t2) (by decide) hti (o := Layout.oDigest + p.mdLen) (by rw [eD]; omega_using [rd]) hS
    (fun j hj => in_scr' hw (by rw [eD]; omega_using [rd, hj, hti])) fun s₁ o₁ e₁ => ?_
  refine wp_ifMask (c := p.h - p.h / p.d < 64) (k := 64 - (p.h - p.h / p.d)) (fun _ => by
    have h1 := hp.hgt; have h2 := hp.hp1; omega_using [htb, htb', hhd, h1, h2]) fun s₂ o₂ e₂ => ?_
  simp only [List.cons_append, List.nil_append]
  refine wp_mv fun s₃ u₃ => ?_
  have g2 : s₃.gpr .s2 = S := by rw [u₃.other _ (by decide), o₂.get .s2 (by decide), o₁.get .s2 (by decide), hS]
  refine loadBE_ok (d := .t2) (by decide) (show p.leafIdxLen ≤ 8 by omega_using [hli])
    (o := Layout.oDigest + p.mdLen + p.treeIdxLen) (by rw [eD]; omega_using [rd, hli]) g2
    (fun j hj => by
      rw [u₃.rd, u₃.wr, o₂.rd, o₂.wr, o₁.rd, o₁.wr]
      exact in_scr' hw (by rw [eD]; omega_using [rd, hj, hli])) fun s₄ o₄ e₄ => ?_
  refine movV_ok (d := .t3) (v := 2 ^ p.hp - 1) (by
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) hp9; omega_using [this]) fun s₅ o₅ e₅ => ?_
  refine wp_and fun s₆ u₆ => k s₆ ?_ ?_ ?_
  · exact (((((o₁.trans o₂).trans (upd_only u₃)).trans o₄).trans o₅).trans (upd_only u₆)).mono (by simp)
  · have hm₂ : s₂.mem = s.mem := by rw [o₂.mem, o₁.mem]
    refine ofNat_of_toNat ?_
    rw [u₆.other _ (by decide), o₅.get .s5 (by decide), o₄.get .s5 (by decide), u₃.gpr, e₂, e₁]
    have hX := os2ip_lt (bytesAt s.mem (at' S (Layout.oDigest + p.mdLen)) p.treeIdxLen)
    rw [bytesAt_length] at hX
    have hX' : Spec.Rsa.os2ip (bytesAt s.mem (at' S (Layout.oDigest + p.mdLen)) p.treeIdxLen) < 2 ^ 64 :=
      Nat.lt_of_lt_of_le hX (by
        calc 256 ^ p.treeIdxLen ≤ 256 ^ 8 := Nat.pow_le_pow_right (by decide) hti
          _ = 2 ^ 64 := by decide)
    have hv : (if p.h - p.h / p.d < 64 then (BitVec.ofNat 64 (Spec.Rsa.os2ip (bytesAt s.mem
        (at' S (Layout.oDigest + p.mdLen)) p.treeIdxLen)) <<< (64 - (p.h - p.h / p.d))) >>> (64 - (p.h - p.h / p.d))
        else BitVec.ofNat 64 (Spec.Rsa.os2ip (bytesAt s.mem (at' S (Layout.oDigest + p.mdLen)) p.treeIdxLen))).toNat =
        Spec.Rsa.os2ip (bytesAt s.mem (at' S (Layout.oDigest + p.mdLen)) p.treeIdxLen) % 2 ^ (p.h - p.h / p.d) := by
      split
      · rename_i hc
        rw [toNat_shl_shr _ (by omega_using []), BitVec.toNat_ofNat, Nat.mod_eq_of_lt hX',
          show 64 - (64 - (p.h - p.h / p.d)) = p.h - p.h / p.d by omega_using [hc]]
      · rename_i hc
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hX', show p.h - p.h / p.d = 64 by omega_using [htb, htb', hc],
          Nat.mod_eq_of_lt hX']
    rw [hv]
    simp only [splitDigest, toInt_eq, List.take_take, Nat.min_self]
    rw [bytesAt_drop_take _ _ (by omega_using [hm, rd]), at_add]
  · refine ofNat_of_toNat ?_
    have hm₄ : s₃.mem = s.mem := by rw [u₃.mem, o₂.mem, o₁.mem]
    have hY := os2ip_lt (bytesAt s₃.mem (at' S (Layout.oDigest + p.mdLen + p.treeIdxLen)) p.leafIdxLen)
    rw [bytesAt_length] at hY
    have hY' : Spec.Rsa.os2ip (bytesAt s₃.mem (at' S (Layout.oDigest + p.mdLen + p.treeIdxLen)) p.leafIdxLen) <
        2 ^ 64 := Nat.lt_of_lt_of_le hY (by
          calc 256 ^ p.leafIdxLen ≤ 256 ^ 8 := Nat.pow_le_pow_right (by decide) (by omega_using [hli])
            _ = 2 ^ 64 := by decide)
    have hp' : 2 ^ p.hp - 1 < 2 ^ 64 := by
      have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show p.hp ≤ 64 by omega_using [hp9]); omega_using [this]
    rw [u₆.gpr, o₅.get .t2 (by decide), e₄, e₅, BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hY', Nat.mod_eq_of_lt hp', Nat.and_two_pow_sub_one_eq_mod, hm₄]
    simp only [splitDigest, toInt_eq, List.take_take, Nat.min_self, hhd]
    rw [bytesAt_drop_take _ _ (by omega_using [hm, rd, hli]), at_add, Nat.add_assoc]

end

/-! ## The block after the digest -/

/-- The block after the digest. -/
abbrev fblock (p : Params) : List Instr :=
  Shake.seedLanes p ++ Shake.parseIdx p ++ ([.li .t3 0] : List Instr) ++ Shake.treeLanes p .t3 .s5 ++
    ([Thash4.mov .a0 .s2, .addi .a1 .s7 p.n, Thash4.mov .a2 .s6] : List Instr)

/-- What holds at `forsPk`'s call. -/
structure FPre (p : Params) (W : Nat) (σ : State) (S : Addr) (u : State) : Prop where
  db : DB p W σ S u
  env : Env p u.mem S (PKs p σ) (layerTree 0 (Tv p σ))
  a0 : u.gpr .a0 = S
  a1 : u.gpr .a1 = σ.gpr .a5 + BitVec.ofNat 64 p.n
  a2 : u.gpr .a2 = BitVec.ofNat 64 (Iv p σ)
  s5 : u.gpr .s5 = BitVec.ofNat 64 (Tv p σ)
  s6 : u.gpr .s6 = BitVec.ofNat 64 (Iv p σ)

theorem Tv_lt {p : Params} (hp : VPar p) (σ : State) : Tv p σ < 2 ^ 64 := by
  have := hp.tb; have := hp.tb'; simp only [Tv, splitDigest]
  exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.pow_le_pow_right (by decide) (by omega))

theorem Iv_lt {p : Params} (hp : VPar p) (σ : State) : Iv p σ < 2 ^ p.hp := by
  simp only [Iv, splitDigest, hp.hd]; exact Nat.mod_lt _ (Nat.two_pow_pos _)

theorem fblock_ok {p : Params} (hp : VPar p) {W : Nat} {σ : State} {S : Addr} (hK : VG p W σ) (hS : σ.gpr .a7 = S)
    {t : State} (hu : DB p W σ S t) (hr : (famOf p).Ready t.mem (at' S Layout.oW) (PKs p σ)) :
    WP isa (.block (fblock p)) t (FPre p W σ S) := by
  have hz : Sz p := ⟨hp.n, hp.len, hp.w4, hp.fam⟩
  have hn32 := hz.n32
  have hm := hp.m64
  have hfit : S.toNat + 65536 ≤ 2 ^ 64 := by rw [← hS]; exact hK.f_scr
  have hal : S.toNat % 8 = 0 := by rw [← hS]; exact hK.al_scr
  have hw : (⟨S, 65536⟩ : Region) ∈ t.wr := by rw [hu.wr, hK.wr, hS]; simp
  have pk : bytesAt t.mem (at' S Layout.oPkSeed) p.n = PKs p σ := by
    have := hu.keys 0 (by decide)
    rwa [Nat.mul_zero, Nat.add_zero, Nat.mul_zero, BitVec.add_zero] at this
  simp only [fblock, List.append_assoc]
  refine seedLanes_ok hz.nv hu.s2 hw hfit hal fun s₁ k₁ f₁ v₁ => ?_
  have d₁ : DB p W σ S s₁ := hu.of_frame hn32 hm k₁.rd k₁.wr k₁.sp (fun r hr => k₁.get r (by revert hr; revert r; decide))
    f₁ (seed_free2 hn32)
  have hw₁ : (⟨S, 65536⟩ : Region) ∈ s₁.wr := by rw [k₁.wr]; exact hw
  refine parseIdx_ok hp d₁.s2 hw₁ fun s₂ o₂ e5 e6 => ?_
  rw [d₁.dig] at e5 e6
  simp only [List.cons_append, List.nil_append]
  refine wp_li (imm := 0) (by decide) fun s₃ u₃ => ?_
  have g₃ : s₃.gpr .s2 = S := by rw [u₃.other _ (by decide), o₂.get .s2 (by decide), d₁.s2]
  have hw₃ : (⟨S, 65536⟩ : Region) ∈ s₃.wr := by rw [u₃.wr, o₂.wr]; exact hw₁
  refine treeLanes_ok hz.nv (layer := .t3) (tree := .s5) (by decide) (by decide) g₃ hw₃ hfit hal
    fun s₄ k₄ f₄ v₄ => ?_
  have hT := Tv_lt hp σ
  have L3 : (s₃.gpr .t3).toNat = 0 := by rw [u₃.gpr]; rfl
  have L5 : (s₃.gpr .s5).toNat = Tv p σ := by
    rw [u₃.other _ (by decide), e5, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hT]
  rw [L3, L5] at v₄
  refine wp_mv fun s₅ u₅ => wp_addi (imm := p.n) (by omega) fun s₆ u₆ => wp_mv fun s₇ u₇ => WP.block_nil ?_
  have m₃ : s₃.mem = s₁.mem := by rw [u₃.mem, o₂.mem]
  have m₇ : s₇.mem = s₄.mem := by rw [u₇.mem, u₆.mem, u₅.mem]
  have K : Keep ([.t2, .t0, .s5, .t3, .s6] ++ [.t3] ++ [.t0, .t1, .t2] ++ [.a0] ++ [.a1] ++ [.a2]) s₁ s₇ :=
    ((((o₂.keep.trans (upd_only u₃).keep).trans k₄).trans (upd_only u₅).keep).trans (upd_only u₆).keep).trans
      (upd_only u₇).keep
  have F₄ : Frame (adrsRegions p.n S) s₁.mem s₇.mem := by rw [m₇, ← m₃]; exact f₄
  have hseed : ∀ j < 4, ∀ k < 4, ∀ b < 2,
      (Layout.laneA j + p.n ≤ laneAdrs p.n k b ∨ laneAdrs p.n k b + 16 ≤ Layout.laneA j) ∧
      (Layout.laneB j + p.n ≤ laneAdrs p.n k b ∨ laneAdrs p.n k b + 16 ≤ Layout.laneB j) := by
    intro j hj k hk b hb
    simp only [laneAdrs, laneA_eq, laneB_eq]; split <;> omega
  refine ⟨d₁.of_frame hn32 hm K.rd K.wr K.sp (fun r hr => K.get r (by revert hr; revert r; decide)) F₄
    (adrs_free2 hn32), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine env_of (fun j hj => ?_) (fun j hj b hb => by rw [m₇]; exact v₄ j hj b hb) ?_
    · have dj : ∀ {o : Nat}, (o = Layout.laneA j ∨ o = Layout.laneB j) →
          bytesAt s₇.mem (at' S o) p.n = bytesAt s₁.mem (at' S o) p.n := fun {o} ho => by
        rw [bytesAt_frame F₄ (adrsRegions_disj hn32 hfit (by rcases ho with rfl | rfl <;>
            simp only [laneA_eq, laneB_eq] <;> omega_using [hj, hn32])
          (fun k hk b hb => by rcases ho with rfl | rfl
                               · exact (hseed j hj k hk b hb).1
                               · exact (hseed j hj k hk b hb).2)) (by omega_using [hn32])]
      rw [dj (.inl rfl), dj (.inr rfl), (v₁ j hj).1, (v₁ j hj).2, pk]
      exact ⟨rfl, rfl⟩
    · have F : Frame (seedRegions p.n S ++ adrsRegions p.n S) t.mem s₇.mem :=
        Frame.trans (f₁.mono fun r h => List.mem_append_left _ h) (F₄.mono fun r h => List.mem_append_right _ h)
      refine ready_frame' hr F fun r hr => ?_
      rcases List.mem_append.mp hr with hr | hr
      · exact seedRegions_disj hn32 hfit (by decide) (fun k hk => by
          simp only [laneA_eq, laneB_eq, Layout.oW, Thash4Sha2.oMid]; omega) r hr
      · exact adrsRegions_disj hn32 hfit (by decide) (fun k hk b hb => by
          simp only [laneAdrs, laneA_eq, laneB_eq, Layout.oW, Thash4Sha2.oMid]; split <;> omega) r hr
  · rw [u₇.other _ (by decide), u₆.other _ (by decide), u₅.gpr, k₄.get _ (by decide), g₃]
  · rw [u₇.other _ (by decide), u₆.gpr, u₅.other _ (by decide), k₄.get _ (by decide), u₃.other _ (by decide),
      o₂.get _ (by decide), d₁.s7]
  · rw [u₇.gpr, u₆.other _ (by decide), u₅.other _ (by decide), k₄.get _ (by decide), u₃.other _ (by decide), e6]
  · rw [u₇.other _ (by decide), u₆.other _ (by decide), u₅.other _ (by decide), k₄.get _ (by decide),
      u₃.other _ (by decide), e5]
  · rw [u₇.other _ (by decide), u₆.other _ (by decide), u₅.other _ (by decide), k₄.get _ (by decide),
      u₃.other _ (by decide), e6]

/-! ## The call of `forsPk` -/

theorem empty_disj (S : Addr) (r : Region) : Region.Disjoint ⟨S, 0⟩ r := fun _ h _ => by
  simp [Region.Contains] at h

section
variable {p : Params} {W : Nat} {σ : State} {S : Addr}

/-- A part of the signature and `scratch`, as the regions of a callee. -/
theorem part_ok (hK : VG p W σ) (hS : σ.gpr .a7 = S) {u : State} (hb : Base p W σ S u)
    (hsl : (σ.gpr .a6).toNat = p.sigLen) {off l : Nat} (hl : off + l ≤ p.sigLen) :
    Covers ([⟨σ.gpr .a5 + BitVec.ofNat 64 off, l⟩] ++ [⟨S, 65536⟩, ⟨S, 0⟩]) (u.rd ++ u.wr) ∧
      Covers [⟨S, 65536⟩, ⟨S, 0⟩] u.wr ∧
      (σ.gpr .a5 + BitVec.ofNat 64 off).toNat + l ≤ 2 ^ 64 ∧
      Region.Disjoint ⟨σ.gpr .a5 + BitVec.ofNat 64 off, l⟩ ⟨S, 65536⟩ ∧
      (below σ.sp W).Disjoint ⟨σ.gpr .a5 + BitVec.ofNat 64 off, l⟩ := by
  have hf := hK.f_sig
  rw [hsl] at hf
  have hw : Covers [⟨S, 65536⟩, ⟨S, 0⟩] u.wr := by
    rw [hb.wr, hK.wr, hS]
    refine Covers.of_sub fun r hr => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨_, List.mem_cons_self .., 0, by simp, by simp⟩
    · exact ⟨_, List.mem_cons_self .., 0, by simp, by simp⟩
  refine ⟨?_, hw, ?_, by rw [← hS]; exact hK.sig_scr.sub_left (Offset.sub_base _ (by rw [hsl]; omega)),
    hK.stk_sig.sub_right (Offset.sub_base _ (by rw [hsl]; omega))⟩
  · refine Covers.append_left ?_ (Covers.right hw)
    rw [hb.rd, hK.rd]
    exact Covers.left (Covers.of_sub fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact ⟨⟨σ.gpr .a5, (σ.gpr .a6).toNat⟩, by simp, off, rfl, by simp only; omega⟩)
  · rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show off < 2 ^ 64 by omega)]
    have := Nat.mod_le ((σ.gpr .a5).toNat + off) (2 ^ 64)
    omega

/-- After `forsPk`. -/
structure FP (p : Params) (W : Nat) (σ : State) (S : Addr) (s' : State) : Prop where
  db : DB p W σ S s'
  s5 : s'.gpr .s5 = BitVec.ofNat 64 (Tv p σ)
  s6 : s'.gpr .s6 = BitVec.ofNat 64 (Iv p σ)
  msg : bytesAt s'.mem (at' S Layout.oMsg) p.n = pkF p σ
  env : ∃ a16, Env p s'.mem S (PKs p σ) a16

/-- `forsPk`'s precondition at its call, with its regions. -/
theorem fors_pre {f : Shake.Fns} (h : VOk p f) (hK : VG p W σ) (hW : 608 ≤ W) (hS : σ.gpr .a7 = S)
    (hsl : (σ.gpr .a6).toNat = p.sigLen) {u : State} (hu : FPre p W σ S u) :
    (forsPkContract p).pre (u.callEntry.withRegions [⟨σ.gpr .a5 + BitVec.ofNat 64 p.n, p.forsSigLen⟩]
        [⟨S, 65536⟩, ⟨S, 0⟩]) ∧
      Covers ([⟨σ.gpr .a5 + BitVec.ofNat 64 p.n, p.forsSigLen⟩] ++ [⟨S, 65536⟩, ⟨S, 0⟩]) (u.rd ++ u.wr) ∧
      Covers [⟨S, 65536⟩, ⟨S, 0⟩] u.wr := by
  have hp := h.par
  have hfsl : p.n + p.forsSigLen ≤ p.sigLen := by rw [hp.sigLen]; omega
  have hI := Iv_lt hp σ
  have hpow : 2 ^ p.hp ≤ 2 ^ 9 := Nat.pow_le_pow_right (by decide) hp.hp9
  have hfit : S.toNat + 65536 ≤ 2 ^ 64 := by rw [← hS]; exact hK.f_scr
  obtain ⟨hcv, hcw, hfo, hdo, hso⟩ := part_ok hK hS hu.db.toBase hsl (off := p.n) (l := p.forsSigLen) hfsl
  have g : ∀ r, r ∉ linkRegs → (u.callEntry.withRegions [⟨σ.gpr .a5 + BitVec.ofNat 64 p.n, p.forsSigLen⟩]
      [⟨S, 65536⟩, ⟨S, 0⟩]).gpr r = u.gpr r := fun r h => by rw [State.withRegions_gpr, State.callEntry_gpr _ h]
  have esp : (u.callEntry.withRegions [⟨σ.gpr .a5 + BitVec.ofNat 64 p.n, p.forsSigLen⟩]
      [⟨S, 65536⟩, ⟨S, 0⟩]).sp = σ.sp := by rw [State.withRegions_sp, State.callEntry_sp, hu.db.sp]
  have hs : Region.Sub (below σ.sp t4Stack) (below σ.sp W) := below_sub hW (by have := hK.sp; omega)
  refine ⟨?_, hcv, hcw⟩
  simp only [forsPkContract]
  rw [g .a0 (by decide), g .a1 (by decide), g .a2 (by decide), hu.a0, hu.a1, hu.a2]
  refine ⟨⟨rfl, rfl, hfit, by rw [← hS]; exact hK.al_scr, by rw [esp]; exact hK.sp_al, by show S.toNat + 0 ≤ 2 ^ 64; omega, empty_disj _ _,
    fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact hfo,
    fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact hdo,
    by rw [esp]; have := hK.sp; unfold t4Stack; omega, by rw [esp, ← hS]; exact hK.stk_scr.sub_left hs,
    (empty_disj _ _).symm,
    fun r hr => by simp only [List.mem_singleton] at hr; subst hr; rw [esp]; exact hso.sub_left hs⟩,
    ⟨_, _, by rw [State.withRegions_mem, State.callEntry_mem]; exact hu.env⟩, ?_⟩
  rw [BitVec.toNat_ofNat]; omega

/-- The call of `forsPk`. -/
theorem fors_ok {f : Shake.Fns} (h : VOk p f) (fn : String) (hK : VG p W σ) (hW : 608 ≤ W) (hW' : W < 2 ^ 64)
    (hS : σ.gpr .a7 = S) (hsl : (σ.gpr .a6).toNat = p.sigLen) {u : State} (hu : FPre p W σ S u) :
    WP isa (.call fn (Verify.forsPk p f)) u (FP p W σ S) := by
  have hp := h.par
  have hz := h.sz
  have hn := hz.n32
  have hfsl : p.n + p.forsSigLen ≤ p.sigLen := by rw [hp.sigLen]; omega
  have hI := Iv_lt hp σ
  have hpow : 2 ^ p.hp ≤ 2 ^ 9 := Nat.pow_le_pow_right (by decide) hp.hp9
  obtain ⟨hpre, hc, hw⟩ := fors_pre h hK hW hS hsl hu
  obtain ⟨-, -, -, hdo, hso⟩ := part_ok hK hS hu.db.toBase hsl (off := p.n) (l := p.forsSigLen) hfsl
  have g : ∀ r, r ∉ linkRegs → (u.callEntry.withRegions [⟨σ.gpr .a5 + BitVec.ofNat 64 p.n, p.forsSigLen⟩]
      [⟨S, 65536⟩, ⟨S, 0⟩]).gpr r = u.gpr r := fun r h => by rw [State.withRegions_gpr, State.callEntry_gpr _ h]
  refine WP.callAny (k := forsPkContract p) (ForsPk.forsPk_correct hz h.fa h.t4 h.t4d h.t1 h.t1d) hpre hc hw
    (fun s' hrd hwr hsp _ hpres hpost => ?_) (by have := ForsPk.forsPk_sdepth_le (p := p) h.t4d h.t1d; omega)
  simp only [forsPkContract] at hpost
  rw [g .a0 (by decide), g .a1 (by decide), g .a2 (by decide), hu.a0, hu.a1, hu.a2] at hpost
  simp only [State.withRegions_mem, State.callEntry_mem, State.withRegions_sp, State.callEntry_sp, hu.db.sp] at hpost
  obtain ⟨he, hpk, hF⟩ := hpost _ _ hu.env
  have hmd : mdAt p u.mem S = (splitDigest p (Dv p σ)).1 := by
    simp only [mdAt, splitDigest]
    rw [← hu.db.dig, bytesAt_take' _ _ (by rw [hp.m]; omega)]
  have hsF : bytesAt u.mem (σ.gpr .a5 + BitVec.ofNat 64 p.n) p.forsSigLen = sigF p σ :=
    hu.db.bytes_in (by omega) hdo hso.symm
  rw [hmd, hsF, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hpk
  refine ⟨hu.db.of_frame hn hp.m64 hrd hwr hsp (fun r hr => hpres r (by revert hr; revert r; decide)) hF
      (changes_free2 hz hK hS hW hW'), by rw [hpres _ (by decide), hu.s5], by rw [hpres _ (by decide), hu.s6], hpk,
    ⟨_, he⟩⟩

end

end VG.Proof.SlhDsa.RISCV64.VerifyTop
