module

public import VerifiedGarbage.Proof.SlhDsa.Arm.TopHash
public import VerifiedGarbage.Proof.SlhDsa.VerifyTopSpec
import VerifiedGarbage.Proof.SlhDsa.SignTopSpec
import VerifiedGarbage.Proof.SlhDsa.Lemmas
import VerifiedGarbage.Proof.Framework.Arm.Bytes
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset

/-!
# SLH-DSA on ARMv7: the indices of the digest, in two words

`idx_tree` has up to 64 bits: the code keeps it in two registers, the high
and low words (`r8:r7`), the value `H·2³² + L`. `Shake.parseIdx p` reads the
digest's `tmp_idx_tree` as two big-endian words (`ldr` and `rev`), shifts
the pair right past the bytes after it and masks the high word, and reads
`tmp_idx_leaf` a byte at a time (`parseIdx_ok`): `idx_tree` and `idx_leaf`
of `splitDigest`. Each layer of the hypertree shifts the pair right by `h′`
and takes the next leaf index from the low word (`pair_shr`, `low_mask`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.Arm.Sign

open VG VG.Arm VG.Arm.Steps
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.Arm (Layout)
open VG.Proof.SlhDsa.Arm (at' scratchLen)
open VG.Proof.SlhDsa.Arm.Top
open VG.Proof.SlhDsa.Arm.Blocks
open VG.Proof.SlhDsa.X86_64.VerifyTop (VPar os2ip_append os2ip_lt toInt_eq)

/-! ## Arithmetic -/

theorem or_mul_pow (a b i : Nat) (hb : b < 2 ^ i) : a * 2 ^ i ||| b = a * 2 ^ i + b := by
  rw [← Nat.shiftLeft_eq, Nat.shiftLeft_add_eq_or_of_lt hb]

/-- `(x · 2^(32-k)) mod 2³² / 2^(32-k) = x mod 2^k`: the low `k` bits. -/
theorem low_mask (x : BitVec 32) {k : Nat} (hk : 1 ≤ k ∧ k ≤ 31) :
    ((x <<< (32 - k)) >>> (32 - k)).toNat = x.toNat % 2 ^ k := by
  have hP : 2 ^ k * 2 ^ (32 - k) = 2 ^ 32 := by rw [← Nat.pow_add]; congr 1; omega_using [hk]
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, ← hP,
    Nat.mul_mod_mul_right, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]

/-- `(H·2³² + L) mod 2^(32+e) = (H mod 2^e)·2³² + L`. -/
theorem mod_pair (H L e : Nat) (hL : L < 2 ^ 32) :
    (H * 2 ^ 32 + L) % 2 ^ (32 + e) = H % 2 ^ e * 2 ^ 32 + L := by
  have hP : 2 ^ (32 + e) = 2 ^ e * 2 ^ 32 := by rw [Nat.pow_add, Nat.mul_comm]
  have hH := Nat.div_add_mod H (2 ^ e)
  have hr : H % 2 ^ e * 2 ^ 32 + L < 2 ^ e * 2 ^ 32 := by
    have h1 : H % 2 ^ e + 1 ≤ 2 ^ e := Nat.mod_lt _ (Nat.two_pow_pos _)
    have h2 := Nat.mul_le_mul_right (2 ^ 32) h1
    rw [Nat.add_mul, Nat.one_mul] at h2
    omega_using [h2, hL]
  rw [hP]
  conv => lhs; rw [← hH]
  rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc, show 2 ^ e * (H / 2 ^ e * 2 ^ 32) = 2 ^ e * 2 ^ 32 * (H / 2 ^ e) by
    rw [Nat.mul_assoc, Nat.mul_comm (2 ^ 32)], Nat.mul_add_mod, Nat.mod_eq_of_lt hr]

/-- The pair `H·2³² + L` shifted right by `k`, as the code shifts it: the
low word `(L >> k) | (H << (32 - k))`, the high word `H >> k`. -/
theorem pair_shr (H L : BitVec 32) {k : Nat} (hk : 1 ≤ k ∧ k ≤ 31) :
    ((L >>> k) ||| (H <<< (32 - k))).toNat = (H.toNat * 2 ^ 32 + L.toNat) / 2 ^ k % 2 ^ 32 ∧
    (H >>> k).toNat = (H.toNat * 2 ^ 32 + L.toNat) / 2 ^ k / 2 ^ 32 := by
  have hP : 2 ^ k * 2 ^ (32 - k) = 2 ^ 32 := by rw [← Nat.pow_add]; congr 1; omega_using [hk]
  have hQ : 0 < 2 ^ k := Nat.two_pow_pos k
  have hL : L.toNat / 2 ^ k < 2 ^ (32 - k) := by
    rw [Nat.div_lt_iff_lt_mul hQ, Nat.mul_comm, hP]; exact L.isLt
  -- the remainder
  have hr : H.toNat % 2 ^ k * 2 ^ (32 - k) + L.toNat / 2 ^ k < 2 ^ 32 := by
    have h1 : H.toNat % 2 ^ k + 1 ≤ 2 ^ k := Nat.mod_lt _ hQ
    have h2 := Nat.mul_le_mul_right (2 ^ (32 - k)) h1
    rw [Nat.add_mul, Nat.one_mul, hP] at h2
    omega_using [h2, hL]
  have eT : (H.toNat * 2 ^ 32 + L.toNat) / 2 ^ k =
      H.toNat / 2 ^ k * 2 ^ 32 + (H.toNat % 2 ^ k * 2 ^ (32 - k) + L.toNat / 2 ^ k) := by
    have e1 : H.toNat * 2 ^ 32 + L.toNat = 2 ^ k * (H.toNat * 2 ^ (32 - k)) + L.toNat := by
      rw [← hP, Nat.mul_left_comm]
    rw [e1, Nat.mul_add_div hQ]
    conv => lhs; rw [← Nat.div_add_mod H.toNat (2 ^ k)]
    rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_left_comm, hP, Nat.add_assoc]
  refine ⟨?_, ?_⟩
  · rw [BitVec.toNat_or, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
      Nat.shiftRight_eq_div_pow, ← hP, Nat.mul_mod_mul_right, hP, Nat.or_comm, or_mul_pow _ _ _ hL, eT,
      Nat.mul_comm (H.toNat / 2 ^ k), Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  · rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, eT, Nat.mul_comm, Nat.mul_add_div (Nat.two_pow_pos _),
      Nat.div_eq_of_lt hr, Nat.add_zero]


/-! ## The digest's bytes -/

/-- A word read and byte-reversed is the big-endian number of its bytes. -/
theorem rev_read (m : Mem) (a : Addr) : (rev (m.readW a 32)).toNat = Spec.Rsa.os2ip (bytesAt m a 4) := by
  have e : bytesAt m a 4 = toByte (rev (m.readW a 32)).toNat 4 := by
    rw [← rev_bytes, rev_rev]
    exact List.map_congr_left fun i hi => Mem.readW_byte m a (List.mem_range.mp hi)
  have hl : (toByte (rev (m.readW a 32)).toNat 4).length = 4 := by simp [toByte]
  rw [e, show Spec.Rsa.os2ip (toByte (rev (m.readW a 32)).toNat 4) =
      toInt (toByte (rev (m.readW a 32)).toNat 4) 4 by rw [toInt_eq, List.take_of_length_le (by rw [hl])],
    Proof.SlhDsa.toInt_toByte4, Nat.mod_eq_of_lt (BitVec.isLt _)]

theorem bytesAt_take' (m : Mem) (a : Addr) {k L : Nat} (h : k ≤ L) : (bytesAt m a L).take k = bytesAt m a k := by
  have e := bytesAt_add m a k (L - k)
  rw [Nat.add_sub_cancel' h] at e
  rw [e, List.take_left' (by simp [bytesAt])]

theorem bytesAt_drop_take (m : Mem) (a : Addr) {d k L : Nat} (h : d + k ≤ L) :
    ((bytesAt m a L).drop d).take k = bytesAt m (a + BitVec.ofNat 64 d) k := by
  have e := bytesAt_add m a d (L - d)
  rw [Nat.add_sub_cancel' (by omega_using [h])] at e
  rw [e, List.drop_left' (by simp [bytesAt]), bytesAt_take' _ _ (by omega_using [h])]

/-- What signing's indices need of a parameter set. -/
structure IP (p : Params) : Prop where
  vp : VPar p
  tb33 : 33 ≤ p.h - p.hp
  tb64 : p.h - p.hp < 64

section
variable {is : List Instr} {Q : State → Prop}

/-- The pair `r8:r7` of a state. -/
abbrev pairOf (s : State) : Nat := (s.gpr .r8).toNat * 2 ^ 32 + (s.gpr .r7).toNat

/-- The shift of the pair past the bytes after `idx_tree`'s, if any. -/
theorem treeShift_ok {tl : Nat} (h7 : 7 ≤ tl) (h8 : tl ≤ 8) {s : State}
    (k : ∀ s', Hash.Only [.r7, .r8] s s' → pairOf s' = pairOf s / 2 ^ (64 - 8 * tl) → WP isa (.block is) s' Q) :
    WP isa (.block ((if tl < 8 then
      [Instr.mov .r7 (.shifted .r7 .lsr (64 - 8 * tl)), .dp .orr .r7 .r7 (.shifted .r8 .lsl (32 - (64 - 8 * tl))),
        .mov .r8 (.shifted .r8 .lsr (64 - 8 * tl))] else []) ++ is)) s Q := by
  by_cases htl : tl < 8
  · obtain rfl : tl = 7 := by omega_using [h7, htl]
    rw [ite_eq_left htl, List.cons_append, List.cons_append, List.cons_append, List.nil_append]
    refine wp_mov (eval_lsr (by decide)) fun s₁ u₁ => wp_dp (op := .orr) (eval_lsl (by decide)) fun s₂ u₂ =>
      wp_mov (eval_lsr (by decide)) fun s₃ u₃ => k s₃ ⟨fun r hr => ?_, (upd_keep u₁).trans ((upd_keep u₂).trans
        (upd_keep u₃)), by rw [u₃.mem, u₂.mem, u₁.mem]⟩ ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      rw [u₃.other _ hr.2, u₂.other _ hr.1, u₁.other _ hr.1]
    · obtain ⟨e₁, e₂⟩ := pair_shr (s.gpr .r8) (s.gpr .r7) (k := 64 - 8 * 7) (by decide)
      simp only [pairOf]
      rw [u₃.gpr, u₃.other _ (by decide), u₂.gpr, u₂.other _ (by decide), u₁.gpr, u₁.other _ (by decide)]
      simp only [dpAp]
      rw [e₁, e₂]
      exact Nat.div_add_mod' _ _
  · obtain rfl : tl = 8 := by omega_using [h8, htl]
    rw [ite_eq_right (h := _) htl, List.nil_append]
    exact k s (Hash.Only.refl _ _) (by simp)

/-- The mask of the high word, to `tb` bits of the pair. -/
theorem treeMask_ok {tb : Nat} (h33 : 33 ≤ tb) (h64 : tb < 64) {s : State}
    (k : ∀ s', Hash.Only [.r8] s s' → pairOf s' = pairOf s % 2 ^ tb → WP isa (.block is) s' Q) :
    WP isa (.block ((if tb < 64 then
      [Instr.mov .r8 (.shifted .r8 .lsl (64 - tb)), .mov .r8 (.shifted .r8 .lsr (64 - tb))] else []) ++ is)) s Q := by
  rw [ite_eq_left h64, List.cons_append, List.cons_append, List.nil_append]
  have hk : 1 ≤ 64 - tb ∧ 64 - tb ≤ 31 := by omega_using [h33, h64]
  refine wp_mov (eval_lsl hk) fun s₁ u₁ => wp_mov (eval_lsr hk) fun s₂ u₂ =>
    k s₂ ⟨fun r hr => ?_, (upd_keep u₁).trans (upd_keep u₂), by rw [u₂.mem, u₁.mem]⟩ ?_
  · simp only [List.mem_singleton] at hr
    rw [u₂.other _ hr, u₁.other _ hr]
  · have e := low_mask (s.gpr .r8) (k := tb - 32) (by omega_using [h33, h64])
    rw [show 32 - (tb - 32) = 64 - tb by omega_using [h33, h64]] at e
    simp only [pairOf]
    rw [u₂.gpr, u₂.other _ (by decide), u₁.gpr, u₁.other _ (by decide), e,
      ← mod_pair _ _ _ (s.gpr .r7).isLt, show 32 + (tb - 32) = tb by omega_using [h33]]

/-- `idx_leaf`'s bytes, a byte at a time, masked to `hp` bits. -/
theorem leaf_ok {ll hp ol : Nat} (hll : ll = 1 ∨ ll = 2) (hp1 : 1 ≤ hp) (hp9 : hp ≤ 9) (hol : ol + 2 ≤ 4096)
    {s : State} {S : BitVec 32} (hs : Scr s S)
    (k : ∀ s', Hash.Only [.r0, .r9] s s' →
      (s'.gpr .r9).toNat = Spec.Rsa.os2ip (bytesAt s.mem (at' S ol) ll) % 2 ^ hp → WP isa (.block is) s' Q) :
    WP isa (.block ((if ll = 2 then [Instr.ldrb .r9 .r4 ol, .ldrb .r0 .r4 (ol + 1), .dp .orr .r9 .r0 (.shifted .r9 .lsl 8)]
      else [.ldrb .r9 .r4 ol]) ++ ([Instr.mov .r9 (.shifted .r9 .lsl (32 - hp)), .mov .r9 (.shifted .r9 .lsr (32 - hp))] ++
      is))) s Q := by
  have hf := hs.fit
  rw [scratchLen_eq] at hf
  have hk : 1 ≤ 32 - hp ∧ 32 - hp ≤ 31 := by omega_using [hp1, hp9]
  have a0 : State.addr (s.gpr .r4 + BitVec.ofNat 32 ol) = at' S ol := by rw [hs.r4]; exact addr_at' (by omega_using [hf, hol])
  have i0 : InRegions (s.rd ++ s.wr) (at' S ol) 1 := hs.rdIn (by omega_using [hol])
  -- the mask, after the bytes
  have mask : ∀ (t : State), Hash.Only [.r0, .r9] s t →
      (t.gpr .r9).toNat = Spec.Rsa.os2ip (bytesAt s.mem (at' S ol) ll) →
      WP isa (.block ([Instr.mov .r9 (.shifted .r9 .lsl (32 - hp)), .mov .r9 (.shifted .r9 .lsr (32 - hp))] ++ is)) t
        Q := by
    intro t ot ht
    rw [List.cons_append, List.cons_append, List.nil_append]
    refine wp_mov (eval_lsl hk) fun t₁ u₁ => wp_mov (eval_lsr hk) fun t₂ u₂ =>
      k t₂ (ot.trans ⟨fun r hr => ?_, (upd_keep u₁).trans (upd_keep u₂), by rw [u₂.mem, u₁.mem]⟩) ?_
    · have h9 : r ≠ .r9 := fun e => hr (by rw [e]; decide)
      rw [u₂.other _ h9, u₁.other _ h9]
    · rw [u₂.gpr, u₁.gpr, low_mask _ (by omega_using [hp1, hp9]), ht]
  have b8 : ∀ b : Byte, (b.setWidth 32).toNat = b.toNat := fun b => by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le b.isLt (by decide))]
  rcases hll with rfl | rfl
  · rw [ite_eq_right (by decide), List.cons_append, List.nil_append]
    refine wp_ldrb (by omega_using [hol]) a0 i0 fun t u => mask t (Hash.Only.of_upd u (by decide)) ?_
    rw [u.gpr, b8]
    simp [bytesAt, Spec.Rsa.os2ip]
  · rw [ite_eq_left rfl, List.cons_append, List.cons_append, List.cons_append, List.nil_append]
    refine wp_ldrb (by omega_using [hol]) a0 i0 fun t₁ u₁ => ?_
    have a1 : State.addr (t₁.gpr .r4 + BitVec.ofNat 32 (ol + 1)) = at' S ol + BitVec.ofNat 64 1 := by
      rw [u₁.other _ (by decide), hs.r4, ← at'_add]; exact addr_at' (by omega_using [hf, hol])
    refine wp_ldrb (by omega_using [hol]) a1
      (by rw [u₁.rd, u₁.wr, ← at'_add]; exact hs.rdIn (by omega_using [hol])) fun t₂ u₂ => ?_
    refine wp_dp (op := .orr) (eval_lsl (by decide)) fun t₃ u₃ => mask t₃
      ((Hash.Only.of_upd u₁ (by decide)).trans ((Hash.Only.of_upd u₂ (by decide)).trans (Hash.Only.of_upd u₃ (by decide))))
      ?_
    have hb₁ := (s.mem (at' S ol + BitVec.ofNat 64 1)).isLt
    rw [u₃.gpr]
    simp only [dpAp]
    rw [u₂.gpr, u₂.other _ (by decide), u₁.gpr, u₁.mem, BitVec.toNat_or, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
      b8, b8, Nat.mod_eq_of_lt (by have := (s.mem (at' S ol)).isLt; omega_using [this]), Nat.or_comm,
      or_mul_pow _ _ 8 hb₁]
    simp [bytesAt, Spec.Rsa.os2ip, List.range_succ]
    omega_using []

end

/-- `parseIdx`: `idx_tree` of the digest at `oDigest` to `r8:r7`, `idx_leaf` to `r9`. -/
theorem parseIdx_ok {p : Params} (hp : IP p) {s : State} {S : BitVec 32} (hs : Scr s S) {is : List Instr}
    {Q : State → Prop}
    (k : ∀ s', Hash.Only [.r0, .r7, .r8, .r9] s s' →
      pairOf s' = (splitDigest p (bytesAt s.mem (at' S Layout.oDigest) p.m)).2.1 →
      (s'.gpr .r9).toNat = (splitDigest p (bytesAt s.mem (at' S Layout.oDigest) p.m)).2.2 →
      WP isa (.block is) s' Q) :
    WP isa (.block (Impl.SlhDsa.Arm.Shake.parseIdx p ++ is)) s Q := by
  have vp := hp.vp
  have rd := vp.rd
  have hm := vp.m
  have hti := vp.ti8
  have hti7 := vp.ti7
  have hli := vp.li
  have hp9 := vp.hp9
  have hp1 := vp.hp1
  have hf := hs.fit
  rw [scratchLen_eq] at hf
  have eD : Layout.oDigest = 1472 := rfl
  have hfo : ∀ {d : Nat}, d ≤ Layout.oDigest + 64 → (s.gpr .r4).toNat + d < 2 ^ 32 := fun h => by
    rw [hs.r4]; rw [eD] at h; omega_using [h, hf]
  simp only [Impl.SlhDsa.Arm.Shake.parseIdx, vp.tb', List.append_assoc, List.cons_append, List.nil_append]
  -- the eight bytes after `md`, as two words
  refine wp_ldr' (by rw [eD]; omega_using [rd]) (hfo (by omega_using [rd]))
    (by rw [hs.r4]; exact hs.rdIn (by rw [eD]; omega_using [rd])) fun s₁ u₁ => ?_
  have g₁ : s₁.gpr .r4 = S := by rw [u₁.other _ (by decide), hs.r4]
  refine wp_ldr' (by rw [eD]; omega_using [rd]) (by rw [g₁, ← hs.r4]; exact hfo (by omega_using [rd]))
    (by rw [g₁, u₁.rd, u₁.wr]; exact hs.rdIn (by rw [eD]; omega_using [rd])) fun s₂ u₂ => ?_
  refine wp_rev fun s₃ u₃ => wp_rev fun s₄ u₄ => ?_
  rw [hs.r4] at u₁
  rw [g₁, u₁.mem] at u₂
  have W8 : bytesAt s.mem (at' S (Layout.oDigest + p.mdLen)) 8 =
      bytesAt s.mem (at' S (Layout.oDigest + p.mdLen)) 4 ++ bytesAt s.mem (at' S (Layout.oDigest + p.mdLen + 4)) 4 :=
    bytesAt_at'_add _ _ _ 4 4
  have P0 : pairOf s₄ = Spec.Rsa.os2ip (bytesAt s.mem (at' S (Layout.oDigest + p.mdLen)) 8) := by
    simp only [pairOf]
    rw [u₄.gpr, u₄.other _ (by decide), u₃.gpr, u₃.other _ (by decide), u₂.gpr, u₂.other _ (by decide), u₁.gpr,
      rev_read, rev_read, W8, os2ip_append]
    simp only [Hash.bytesAt_length]
  have O₄ : Hash.Only [.r0, .r7, .r8, .r9] s s₄ :=
    (Hash.Only.of_upd u₁ (by decide)).trans ((Hash.Only.of_upd u₂ (by decide)).trans
      ((Hash.Only.of_upd u₃ (by decide)).trans (Hash.Only.of_upd u₄ (by decide))))
  refine treeShift_ok hti7 hti fun s₅ o₅ e₅ => treeMask_ok hp.tb33 hp.tb64 fun s₆ o₆ e₆ => ?_
  have O₆ : Hash.Only [.r0, .r7, .r8, .r9] s s₆ := O₄.trans ((o₅.mono (by decide)).trans (o₆.mono (by decide)))
  have hs₆ : Scr s₆ S := ⟨by rw [O₆.gpr _ (by decide), hs.r4], by rw [O₆.keep.wr]; exact hs.wr, hs.fit⟩
  refine leaf_ok hli (by omega_using [hp1]) hp9 (by rw [eD]; omega_using [rd]) hs₆ fun s₇ o₇ e₇ => k s₇
    (O₆.trans (o₇.mono (by decide))) ?_ ?_
  · rw [show pairOf s₇ = pairOf s₆ by simp only [pairOf, o₇.gpr .r7 (by decide), o₇.gpr .r8 (by decide)], e₆, e₅, P0]
    have hWD : (bytesAt s.mem (at' S (Layout.oDigest + p.mdLen)) 8).take p.treeIdxLen =
        ((bytesAt s.mem (at' S Layout.oDigest) p.m).drop p.mdLen).take p.treeIdxLen := by
      rw [bytesAt_take' _ _ hti, bytesAt_drop_take _ _ (by omega_using [hm]), ← at'_add]
    rw [X86_64.SignTop.idxTree_code vp (by simp [bytesAt]) hWD]
  · rw [e₇, O₆.mem]
    simp only [splitDigest, toInt_eq, vp.hd, List.take_take, Nat.min_self]
    rw [bytesAt_drop_take _ _ (by omega_using [hm]), ← at'_add, Nat.add_assoc]

end VG.Proof.SlhDsa.Arm.Sign
