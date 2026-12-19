module

public import VerifiedGarbage.Proof.SlhDsa.PPC64LE.TopShared
public import VerifiedGarbage.Proof.SlhDsa.VerifyTopSpec
import VerifiedGarbage.Proof.Bignum.ByteDigits
import VerifiedGarbage.Proof.SlhDsa.PPC64LE.TopLanes
import VerifiedGarbage.Proof.Framework.PPC64LE.Exec
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega

-- separate module: the indices of the digest, which SHA2's signing reads too

/-!
# SLH-DSA on PPC64LE: the indices of the digest

`Shake.parseIdx p` reads the digest's `tmp_idx_tree` and `tmp_idx_leaf` as
big-endian doublewords (`ldbrx`) and leaves `idx_tree` and `idx_leaf` of
`splitDigest` in `r22` and `r23` (`parseIdx_ok`), as AArch64's
(`Proof/SlhDsa/AArch64/TopIdx.lean`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.PPC64LE.Top

open VG VG.PPC64LE
open VG.Proof.X25519.PPC64LE (Upd wp_li wp_lsl wp_lsr wp_and)
open VG.Proof.SlhDsa.PPC64LE.Blocks (wp_ldbrx wp_mov byte_readW64)
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.PPC64LE
open VG.Proof.SlhDsa.X86_64.VerifyTop (VPar os2ip_take os2ip_lt toInt_eq)

/-- A doubleword read and byte-reversed is the big-endian number of its bytes. -/
theorem rev_read (m : Mem) (a : Addr) : rev64 (m.readW a 64) = BitVec.ofNat 64 (Spec.Rsa.os2ip (bytesAt m a 8)) := by
  refine Proof.Bignum.ByteDigits.eq_of_bytes fun j hj => ?_
  have hl : (bytesAt m a 8).length = 8 := by simp [bytesAt]
  have hb := Proof.Bignum.ByteDigits.os2ip_byte (bytesAt m a 8) (i := 7 - j) (by omega_using [hl, hj])
  rw [hl, show 8 - 1 - (7 - j) = j by omega_using [hj]] at hb
  rw [rev64_byteT _ hj, byte_readW64 _ _ (by omega_using [hj]),
    Proof.Bignum.ByteDigits.extract_nat _ hj, ← hb]
  simp [bytesAt]

theorem rev_read_toNat (m : Mem) (a : Addr) :
    (rev64 (m.readW a 64)).toNat = Spec.Rsa.os2ip (bytesAt m a 8) := by
  rw [rev_read, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  have := os2ip_lt (bytesAt m a 8)
  rw [show (bytesAt m a 8).length = 8 by simp [bytesAt]] at this
  exact Nat.lt_of_lt_of_le this (by decide)

theorem toNat_shl_shr (x : BitVec 64) {k : Nat} (hk : k ≤ 64) : ((x <<< k) >>> k).toNat = x.toNat % 2 ^ (64 - k) := by
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  rw [show (2 : Nat) ^ 64 = 2 ^ (64 - k) * 2 ^ k by rw [← Nat.pow_add]; congr 1; omega_using [hk],
    Nat.mul_mod_mul_right, Nat.mul_div_cancel _ (Nat.pow_pos (by decide))]

theorem tree_val {X : List Byte} (hX : X.length = 8) {tl tb : Nat} (h2 : tl ≤ 8) (h4 : tb ≤ 64)
    (x : BitVec 64) (hx : x.toNat = Spec.Rsa.os2ip X) :
    (if tb < 64 then ((if tl < 8 then x >>> (64 - 8 * tl) else x) <<< (64 - tb)) >>> (64 - tb)
      else (if tl < 8 then x >>> (64 - 8 * tl) else x)).toNat = Spec.Rsa.os2ip (X.take tl) % 2 ^ tb := by
  have hy : (if tl < 8 then x >>> (64 - 8 * tl) else x).toNat = Spec.Rsa.os2ip (X.take tl) := by
    split
    · rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hx, ← os2ip_take X tl, hX,
        show 64 - 8 * tl = 8 * (8 - tl) by omega_using [h2], Nat.pow_mul]
    · rename_i hc
      rw [List.take_of_length_le (by omega_using [hX, h2, hc]), hx]
  split
  · rename_i hc
    rw [toNat_shl_shr _ (by omega_using []), hy, show 64 - (64 - tb) = tb by omega_using [h4, hc]]
  · rename_i hc
    rw [hy, show tb = 64 by omega_using [h4, hc], Nat.mod_eq_of_lt]
    have := os2ip_lt (X.take tl)
    rw [List.length_take, hX] at this
    have hm : min tl 8 ≤ 8 := Nat.min_le_right _ _
    exact Nat.lt_of_lt_of_le this (Nat.le_trans (Nat.pow_le_pow_right (by decide) hm) (by decide))

theorem leaf_val {X : List Byte} (hX : X.length = 8) {ll hp : Nat} (h2 : ll ≤ 8) (h3 : hp ≤ 63)
    (x : BitVec 64) (hx : x.toNat = Spec.Rsa.os2ip X) :
    ((x >>> (64 - 8 * ll)) &&& BitVec.ofNat 64 (2 ^ hp - 1)).toNat = Spec.Rsa.os2ip (X.take ll) % 2 ^ hp := by
  have hp' : 2 ^ hp - 1 < 2 ^ 64 := by
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show hp ≤ 64 by omega_using [h3]); omega_using [this]
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hx,
    ← os2ip_take X ll, hX, show 64 - 8 * ll = 8 * (8 - ll) by omega_using [h2], Nat.pow_mul, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hp', Nat.and_two_pow_sub_one_eq_mod]

section
variable {is : List Instr} {s : State} {Q : State → Prop}

theorem wp_ifLsr {c : Prop} [Decidable c] {d : Reg} {k : Nat} (hk : c → k < 64)
    (h : ∀ s', Only [d] s s' → s'.gpr d = (if c then s.gpr d >>> k else s.gpr d) → WP isa (.block is) s' Q) :
    WP isa (.block ((if c then [Instr.lsr .d d d k] else []) ++ is)) s Q := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte, List.singleton_append]
    exact wp_lsr (hk hc) fun s' u => h s' (Only.ofUpd u) (by simp [hc, u.gpr])
  · simp only [hc, ↓reduceIte, List.nil_append]
    exact h s (Only.refl _ _) (by simp [hc])

theorem wp_ifMask {c : Prop} [Decidable c] {d : Reg} {k : Nat} (hk : c → k < 64)
    (h : ∀ s', Only [d] s s' → s'.gpr d = (if c then (s.gpr d <<< k) >>> k else s.gpr d) →
      WP isa (.block is) s' Q) :
    WP isa (.block ((if c then [Instr.lsl d d k, .lsr .d d d k] else []) ++ is)) s Q := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte, List.cons_append, List.nil_append]
    exact wp_lsl (hk hc) fun s₁ u₁ => wp_lsr (hk hc) fun s₂ u₂ =>
      h s₂ ((Only.ofUpd u₁).trans (Only.ofUpd u₂) |>.mono (by simp)) (by rw [u₂.gpr, u₁.gpr]; simp [hc])
  · simp only [hc, ↓reduceIte, List.nil_append]
    exact h s (Only.refl _ _) (by simp [hc])

end

theorem bytesAt_take' (m : Mem) (a : Addr) {k L : Nat} (h : k ≤ L) : (bytesAt m a L).take k = bytesAt m a k := by
  have e := bytesAt_add m a k (L - k)
  rw [Nat.add_sub_cancel' h] at e
  rw [e, List.take_left' (by simp [bytesAt])]

theorem bytesAt_drop_take (m : Mem) (a : Addr) {d k L : Nat} (h : d + k ≤ L) :
    ((bytesAt m a L).drop d).take k = bytesAt m (a + BitVec.ofNat 64 d) k := by
  have e := bytesAt_add m a d (L - d)
  rw [Nat.add_sub_cancel' (by omega_using [h])] at e
  rw [e, List.drop_left' (by simp [bytesAt]), bytesAt_take' _ _ (by omega_using [h])]

theorem os2ip_three (x₀ x₁ x₂ : Byte) :
    Spec.Rsa.os2ip [x₀, x₁, x₂] = x₀.toNat * 65536 + x₁.toNat * 256 + x₂.toNat := by
  simp only [Spec.Rsa.os2ip, List.foldl_cons, List.foldl_nil]; omega

/-- Bits `r` to `r + a - 1` of the eight bytes at `at' S o`, read
big-endian (`ldbrx`), are those of its first three bytes. -/
theorem idx_be (m : Mem) (S : Addr) (o : Nat) {r a : Nat} (hra : r + a ≤ 24) (ha : 1 ≤ a) :
    (rev64 (m.readW (at' S o) 64) >>> (64 - r - a)) &&& BitVec.ofNat 64 (2 ^ a - 1) =
      BitVec.ofNat 64 (((m (at' S o)).toNat * 65536 + (m (at' S (o + 1))).toNat * 256 +
        (m (at' S (o + 2))).toNat) / 2 ^ (24 - r - a) % 2 ^ a) := by
  have hm : 2 ^ a - 1 < 2 ^ 64 := by
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show a ≤ 24 by omega); omega
  have hlt : ∀ x, x % 2 ^ a < 2 ^ 64 := fun x => Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos a))
    (Nat.pow_le_pow_right (by decide) (by omega))
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, rev_read_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm,
    Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hlt _)]
  have e3 : Spec.Rsa.os2ip (bytesAt m (at' S o) 8) / 256 ^ 5 = (m (at' S o)).toNat * 65536 +
      (m (at' S (o + 1))).toNat * 256 + (m (at' S (o + 2))).toNat := by
    have := os2ip_take (bytesAt m (at' S o) 8) 3
    rw [show (bytesAt m (at' S o) 8).length = 8 by simp [bytesAt], bytesAt_take' _ _ (by decide)] at this
    rw [this, ← os2ip_three]
    congr 1
    simp only [bytesAt, List.range, List.range.loop, List.map_cons, List.map_nil, Blocks.ofNat_add',
      Nat.add_zero]
  rw [← e3, Nat.div_div_eq_div_mul, show 256 ^ 5 * 2 ^ (24 - r - a) = 2 ^ (64 - r - a) by
    rw [show (256 : Nat) ^ 5 = 2 ^ 40 by decide, ← Nat.pow_add]; congr 1; omega]

theorem oDigest_eq : Layout.oDigest = 1792 := rfl

theorem ofNat_of_toNat {x : BitVec 64} {n : Nat} (h : x.toNat = n) : x = BitVec.ofNat 64 n := by
  rw [← h, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- `parseIdx`: `idx_tree` and `idx_leaf` of the digest at `oDigest` to `r22`
and `r23`. -/
theorem parseIdx_ok {p : Params} (hp : VPar p) {s : State} {S : Addr} (hS : s.gpr .r19 = S)
    (hw : (⟨S, scratchLen⟩ : Region) ∈ s.wr) {is : List Instr} {Q : State → Prop}
    (k : ∀ s', Only [.r9, .r10, .r22, .r11, .r23] s s' →
      s'.gpr .r22 = BitVec.ofNat 64 (splitDigest p (bytesAt s.mem (at' S Layout.oDigest) p.m)).2.1 →
      s'.gpr .r23 = BitVec.ofNat 64 (splitDigest p (bytesAt s.mem (at' S Layout.oDigest) p.m)).2.2 →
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
  simp only [Shake.parseIdx, List.append_assoc, List.cons_append, List.nil_append]
  refine wp_li (by rw [oDigest_eq]; omega_using [rd]) fun s₁ u₁ => ?_
  refine wp_ldbrx (ea := at' S (Layout.oDigest + p.mdLen)) (by decide)
    (by rw [u₁.gpr, u₁.other _ (by decide), hS])
    (by rw [u₁.rd, u₁.wr]; exact TreeBase.in_scr' hw (by rw [oDigest_eq]; omega_using [rd])) fun s₂ u₂ => ?_
  have o₁ := Only.ofUpd u₁
  have o₂ := Only.ofUpd u₂
  refine wp_ifLsr (c := p.treeIdxLen < 8) (k := 64 - 8 * p.treeIdxLen) (fun _ => by omega_using [hp.ti7])
    fun s₄ o₄ e₄ => ?_
  refine wp_ifMask (c := p.h - p.h / p.d < 64) (k := 64 - (p.h - p.h / p.d)) (fun _ => by
    have h1 := hp.hgt; have h2 := hp.hp1; omega_using [htb, htb', hhd, h1, h2]) fun s₅ o₅ e₅ => ?_
  refine wp_mov (by decide) fun s₆ u₆ => ?_
  have o₆ := Only.ofUpd u₆
  have g19 : s₆.gpr .r19 = S := by
    rw [o₆.get .r19 (by simp), o₅.get .r19 (by simp), o₄.get .r19 (by simp), o₂.get .r19 (by simp),
      o₁.get .r19 (by simp), hS]
  refine wp_li (by rw [oDigest_eq]; omega_using [rd]) fun s₇ u₇ => ?_
  have o₇ := Only.ofUpd u₇
  have m₇ : s₇.mem = s.mem := by rw [o₇.mem, o₆.mem, o₅.mem, o₄.mem, o₂.mem, o₁.mem]
  refine wp_ldbrx (ea := at' S (Layout.oDigest + p.mdLen + p.treeIdxLen)) (by decide)
    (by rw [u₇.gpr, u₇.other _ (by decide), g19])
    (by rw [o₇.rd, o₇.wr, o₆.rd, o₆.wr, o₅.rd, o₅.wr, o₄.rd, o₄.wr, o₂.rd, o₂.wr, o₁.rd, o₁.wr]
        exact TreeBase.in_scr' hw (by rw [oDigest_eq]; omega_using [rd]))
    fun s₈ u₈ => wp_lsr (by omega_using [hli]) fun s₁₀ u₁₀ => ?_
  have o₈ := Only.ofUpd u₈
  have o₁₀ := Only.ofUpd u₁₀
  refine movV_ok (d := .r11) (v := 2 ^ p.hp - 1) (by
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) hp9; omega_using [this]) fun s₁₁ o₁₁ e₁₁ =>
    wp_and fun s₁₂ u₁₂ => k s₁₂ ?_ ?_ ?_
  · have M : ∀ {rs : List Reg} {a b : State}, Only rs a b → (∀ r ∈ rs, r ∈ [Reg.r9, .r10, .r22, .r11, .r23]) →
        Only [.r9, .r10, .r22, .r11, .r23] a b := fun h hs => h.mono hs
    exact (M o₁ (by decide)).trans ((M o₂ (by decide)).trans ((M o₄ (by decide)).trans ((M o₅ (by decide)).trans
      ((M o₆ (by decide)).trans ((M o₇ (by decide)).trans ((M o₈ (by decide)).trans ((M o₁₀ (by decide)).trans
      ((M o₁₁ (by decide)).trans (M (Only.ofUpd u₁₂) (by decide))))))))))
  · refine ofNat_of_toNat ?_
    rw [u₁₂.other _ (by decide), o₁₁.get .r22 (by simp), o₁₀.get .r22 (by simp), o₈.get .r22 (by simp),
      o₇.get .r22 (by simp), u₆.gpr, e₅, e₄, u₂.gpr, o₁.mem,
      tree_val (by simp [bytesAt]) hti (by omega_using [htb, htb']) _ (rev_read_toNat _ _), bytesAt_take' _ _ hti]
    simp only [splitDigest, toInt_eq]
    rw [bytesAt_drop_take _ _ (by omega_using [hm, rd]), Blocks.ofNat_add',
      List.take_of_length_le (by simp [bytesAt])]
  · refine ofNat_of_toNat ?_
    rw [u₁₂.gpr, e₁₁, o₁₁.get .r10 (by simp), u₁₀.gpr, u₈.gpr, m₇,
      leaf_val (by simp [bytesAt]) (by omega_using [hli]) (by omega_using [hp9]) _ (rev_read_toNat _ _),
      bytesAt_take' _ _ (by omega_using [hli])]
    simp only [splitDigest, toInt_eq, hhd]
    rw [bytesAt_drop_take _ _ (by omega_using [hm, rd, hli]), Blocks.ofNat_add', ← Nat.add_assoc,
      List.take_of_length_le (by simp [bytesAt])]

end VG.Proof.SlhDsa.PPC64LE.Top
