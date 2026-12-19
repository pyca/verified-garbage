module

public import VerifiedGarbage.Proof.SlhDsa.RISCV64.Blocks
public import VerifiedGarbage.Impl.SlhDsa.RISCV64.Fors
import VerifiedGarbage.Proof.Framework.RISCV64.RegUpd
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega

/-! # SLH-DSA on RISC-V 64: FORS's indices

The `k` indices of `a` bits that `forsSign` and `forsPk` read from the
digest (`Fors.indices`, a loop of `Fors.index`), as `ixv`. -/

@[expose] public section

namespace VG.Proof.SlhDsa.RISCV64

open VG VG.RISCV64 VG.RISCV64.Steps VG.Proof.SlhDsa.RISCV64.Blocks
open VG.Impl.SlhDsa.RISCV64

private theorem oFidxEq : Layout.oFidx = 1536 := rfl
private theorem oDigestEq : Layout.oDigest = 768 := rfl

/-- The value of index `t` from the digest's bytes in `m`. -/
abbrev ixv (m : Mem) (S : Addr) (a t : Nat) : Nat :=
  ((m (at' S (Layout.oDigest + t * a / 8))).toNat * 65536 + (m (at' S (Layout.oDigest + t * a / 8 + 1))).toNat * 256 +
    (m (at' S (Layout.oDigest + t * a / 8 + 2))).toNat) / 2 ^ (24 - t * a % 8 - a) % 2 ^ a

/-- Three bytes, most significant first, shifted and masked. -/
theorem idx_val (x₀ x₁ x₂ : Byte) {sh a : Nat} (ha : a ≤ 14) :
    ((((x₀.setWidth 64 <<< 16) ||| (x₁.setWidth 64 <<< 8)) ||| x₂.setWidth 64) >>> sh) &&&
        BitVec.ofNat 64 (2 ^ a - 1) =
      BitVec.ofNat 64 ((x₀.toNat * 65536 + x₁.toNat * 256 + x₂.toNat) / 2 ^ sh % 2 ^ a) := by
  have h₀ := x₀.isLt
  have h₁ := x₁.isLt
  have h₂ := x₂.isLt
  have hm : 2 ^ a ≤ 2 ^ 14 := Nat.pow_le_pow_right (by decide) ha
  apply BitVec.eq_of_toNat_eq
  have e : (x₀.toNat <<< 16 ||| x₁.toNat <<< 8) ||| x₂.toNat = x₀.toNat * 65536 + x₁.toNat * 256 + x₂.toNat := by
    rw [show 16 = 8 + 8 from rfl, Nat.shiftLeft_add, ← Nat.shiftLeft_or_distrib, ← Nat.shiftLeft_add_eq_or_of_lt h₁,
      ← Nat.shiftLeft_add_eq_or_of_lt h₂, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
    omega_using []
  have b₀ : x₀.toNat <<< 16 < 2 ^ 64 := by rw [Nat.shiftLeft_eq]; omega_using [h₀]
  have b₁ : x₁.toNat <<< 8 < 2 ^ 64 := by rw [Nat.shiftLeft_eq]; omega_using [h₁]
  simp only [BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth,
    BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show x₀.toNat < 2 ^ 64 by omega_using [h₀]),
    Nat.mod_eq_of_lt (show x₁.toNat < 2 ^ 64 by omega_using [h₁]),
    Nat.mod_eq_of_lt (show x₂.toNat < 2 ^ 64 by omega_using [h₂]), Nat.mod_eq_of_lt b₀, Nat.mod_eq_of_lt b₁, e,
    Nat.mod_eq_of_lt (show 2 ^ a - 1 < 2 ^ 64 by omega_using [hm]), Nat.shiftRight_eq_div_pow,
    Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_eq_of_lt (show (x₀.toNat * 65536 + x₁.toNat * 256 + x₂.toNat) / 2 ^ sh % 2 ^ a < 2 ^ 64 by
      have := Nat.mod_lt ((x₀.toNat * 65536 + x₁.toNat * 256 + x₂.toNat) / 2 ^ sh) (Nat.two_pow_pos a)
      omega_using [this, hm])]

/-- `ixv` reads only the digest. -/
theorem ixv_frame {m m' : Mem} {S : Addr} {rs : List Region} (hf : Frame rs m m') (a t : Nat)
    (hd : ∀ r ∈ rs, Region.Disjoint ⟨at' S Layout.oDigest, 64⟩ r) (ht : t * a / 8 + 3 ≤ 64) :
    ixv m' S a t = ixv m S a t := by
  have e : ∀ e < 3, m' (at' S (Layout.oDigest + t * a / 8 + e)) = m (at' S (Layout.oDigest + t * a / 8 + e)) :=
    fun e he => by
      have := hf.bytes (R := ⟨at' S Layout.oDigest, 64⟩) hd (by show 64 ≤ 2 ^ 64; decide) (i := t * a / 8 + e)
        (by show _ < 64; omega_using [ht, he])
      rwa [at_add, ← Nat.add_assoc] at this
  simp only [ixv]
  have e₀ := e 0 (by decide)
  rw [Nat.add_zero] at e₀
  rw [e₀, e 1 (by decide), e 2 (by decide)]

/-- `srl d, n, m`: by the low 6 bits of `m`. -/
theorem wp_srlv {s : State} {is : List Instr} {Q : State → Prop} {d n m : Reg}
    (k : ∀ s', Upd s s' d (s.gpr n >>> ((s.gpr m).toNat % 64)) → WP isa (.block is) s' Q) :
    WP isa (.block (.shiftReg .srl .d d n m :: is)) s Q :=
  WP.cons (s' := s.write d (s.gpr n >>> ((s.gpr m).toNat % 64))) rfl (k _ (Upd.write _ _ _))

/-- `x &&& 7`. -/
theorem and7 (x : BitVec 64) : x &&& BitVec.ofInt 64 7 = BitVec.ofNat 64 (x.toNat % 8) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (BitVec.ofInt 64 7).toNat = 2 ^ 3 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat]
  omega_using []

/-- The indices' loop with `m` of the `k` indices left. -/
structure IxI (a k : Nat) (S : Addr) (u : State) (m : Nat) (v : State) : Prop where
  pos : 0 < m
  le : m ≤ k
  keep : Keep [.t0, .t1, .t2, .t3, .t4, .t5] u v
  t1 : v.gpr .t1 = BitVec.ofNat 64 ((k - m) * a)
  t3 : v.gpr .t3 = at' S (Layout.oFidx + 8 * (k - m))
  t5 : v.gpr .t5 = BitVec.ofNat 64 m
  done : ∀ i < k - m, v.mem.readW (at' S (Layout.oFidx + 8 * i)) 64 = BitVec.ofNat 64 (ixv u.mem S a i)
  fr : Frame [⟨at' S Layout.oFidx, 8 * (k - m)⟩] u.mem v.mem

/-- `indices a k`: the `k` indices of `a` bits from the digest (`s2` is
`scratch`) to `oFidx`, in a loop; only `t0`–`t5` change. -/
theorem indices_loop_ok {a k : Nat} (ha14 : a ≤ 14) (hk0 : 0 < k) (hk35 : k ≤ 35)
    (hka : ∀ t < k, t * a / 8 + 3 ≤ 64) {S : Addr} (hfit : S.toNat + 65536 ≤ 2 ^ 64) (hS : S.toNat % 8 = 0)
    {u : State} (h2 : u.gpr .s2 = S) (hw : (⟨S, 65536⟩ : Region) ∈ u.wr) :
    WP isa (Fors.indices a k) u fun v => Keep [.t0, .t1, .t2, .t3, .t4, .t5] u v ∧
      (∀ i < k, v.mem.readW (at' S (Layout.oFidx + 8 * i)) 64 = BitVec.ofNat 64 (ixv u.mem S a i)) ∧
      Frame [⟨at' S Layout.oFidx, 8 * k⟩] u.mem v.mem := by
  have h2a : 2 ^ a - 1 < 2 ^ 31 := by
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) ha14; omega_using [this]
  unfold Fors.indices
  refine WP.seq (wp_li (imm := 0) (by decide) fun u₁ e₁ =>
    wp_addi (imm := Layout.oFidx) (by rw [oFidxEq]; decide) fun u₂ e₂ =>
    wp_li (imm := k) (by omega_using [hk35]) fun u₃ e₃ => WP.block_nil ?_)
  have O₃ : Only [.t1, .t3, .t5] u u₃ := (((upd_only e₁).trans (upd_only e₂)).trans (upd_only e₃)).mono (by simp)
  have i1 : u₃.gpr .t1 = BitVec.ofNat 64 ((k - k) * a) := by
    rw [e₃.other _ (by decide), e₂.other _ (by decide), e₁.gpr, Nat.sub_self, Nat.zero_mul]
  have i3 : u₃.gpr .t3 = at' S (Layout.oFidx + 8 * (k - k)) := by
    rw [e₃.other _ (by decide), e₂.gpr, e₁.other _ (by decide), h2, Nat.sub_self, Nat.mul_zero, Nat.add_zero]
  have i5 : u₃.gpr .t5 = BitVec.ofNat 64 k := by rw [e₃.gpr]
  have iF : Frame [⟨at' S Layout.oFidx, 8 * (k - k)⟩] u.mem u₃.mem := by
    rw [O₃.mem, Nat.sub_self, Nat.mul_zero]; exact Frame.refl _ _
  refine wpLoop (I := IxI a k S u) (fun m => !decide (m = 1)) (fun m => m - 1) (fun m v hv => ?_) k
    ⟨hk0, Nat.le_refl _, O₃.keep.mono (by simp), i1, i3, i5, fun i hi => absurd hi (by omega_using []), iF⟩
  -- index `c`
  obtain ⟨c, hc⟩ : ∃ c, c = k - m := ⟨_, rfl⟩
  have hck : c < k := by omega_using [hc, hv.pos, hv.le]
  have hta := hka c hck
  have hq := Nat.mod_lt (c * a) (show 0 < 8 by decide)
  have g2 : v.gpr .s2 = S := by rw [hv.keep.get _ (by decide), h2]
  have hwv : (⟨S, 65536⟩ : Region) ∈ v.wr := by rw [hv.keep.wr]; exact hw
  have hca : c * a < 2 ^ 64 := by have := Nat.mul_le_mul (Nat.le_of_lt hck) ha14; omega_using [this, hk35]
  simp only [Fors.index, List.cons_append]
  refine wp_srl (by decide) fun v₁ e₁ => wp_add fun v₂ e₂ => ?_
  have hb : ∀ e < 3, v₂.gpr .t4 + BitVec.ofNat 64 (Layout.oDigest + e) = at' S (Layout.oDigest + c * a / 8 + e) :=
    fun e he => by
      rw [e₂.gpr, e₁.gpr, e₁.other _ (by decide), g2, hv.t1, ← hc]
      have : BitVec.ofNat 64 (c * a) >>> 3 = BitVec.ofNat 64 (c * a / 8) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hca,
          Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega_using [hca])]
      rw [this, BitVec.add_comm (BitVec.ofNat 64 (c * a / 8)) S, addr_add, show c * a / 8 + (Layout.oDigest + e) =
        Layout.oDigest + c * a / 8 + e by omega_using []]
  have hin : ∀ {w : State}, w.rd = v.rd → w.wr = v.wr → ∀ e < 3,
      InRegions (w.rd ++ w.wr) (at' S (Layout.oDigest + c * a / 8 + e)) 1 := fun hr hw' e he => by
    rw [hr, hw']; exact in_scr' hwv (by rw [oDigestEq]; omega_using [hta, he])
  refine wp_lbu (a := at' S (Layout.oDigest + c * a / 8)) (by rw [oDigestEq]; decide)
    (by have := hb 0 (by decide); simpa only [Nat.add_zero] using this)
    (by have := hin (w := v₂) (by rw [e₂.rd, e₁.rd]) (by rw [e₂.wr, e₁.wr]) 0 (by decide)
        simpa only [Nat.add_zero] using this)
    fun v₃ e₃ => wp_sll (by decide) fun v₄ e₄ => ?_
  have g4 : v₄.gpr .t4 = v₂.gpr .t4 := by rw [e₄.other _ (by decide), e₃.other _ (by decide)]
  refine wp_lbu (by rw [oDigestEq]; decide) (by rw [g4]; exact hb 1 (by decide))
    (hin (by rw [e₄.rd, e₃.rd, e₂.rd, e₁.rd]) (by rw [e₄.wr, e₃.wr, e₂.wr, e₁.wr]) 1 (by decide))
    fun v₅ e₅ => wp_sll (by decide) fun v₆ e₆ => wp_or fun v₇ e₇ => ?_
  have g7 : v₇.gpr .t4 = v₂.gpr .t4 := by
    rw [e₇.other _ (by decide), e₆.other _ (by decide), e₅.other _ (by decide), g4]
  refine wp_lbu (by rw [oDigestEq]; decide) (by rw [g7]; exact hb 2 (by decide))
    (hin (by rw [e₇.rd, e₆.rd, e₅.rd, e₄.rd, e₃.rd, e₂.rd, e₁.rd]) (by rw [e₇.wr, e₆.wr, e₅.wr, e₄.wr, e₃.wr, e₂.wr, e₁.wr])
      2 (by decide)) fun v₈ e₈ => wp_or fun v₉ e₉ => ?_
  refine wp_andi (by decide) fun v₁₀ e₁₀ => wp_li (imm := 24 - a) (by omega_using []) fun v₁₁ e₁₁ =>
    wp_sub fun v₁₂ e₁₂ => wp_srlv fun v₁₃ e₁₃ => movV_ok h2a fun v₁₄ o₁₄ e₁₄ => wp_and fun v₁₅ e₁₅ => ?_
  have hsh : (v₁₂.gpr .t4).toNat % 64 = 24 - c * a % 8 - a := by
    have t1₉ : v₉.gpr .t1 = BitVec.ofNat 64 (c * a) := by
      rw [e₉.other _ (by decide), e₈.other _ (by decide), e₇.other _ (by decide), e₆.other _ (by decide),
        e₅.other _ (by decide), e₄.other _ (by decide), e₃.other _ (by decide), e₂.other _ (by decide),
        e₁.other _ (by decide), hv.t1, ← hc]
    rw [e₁₂.gpr, e₁₁.gpr, e₁₁.other _ (by decide), e₁₀.gpr, t1₉, and7, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hca,
      BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show 24 - a < 2 ^ 64 by omega_using []),
      Nat.mod_eq_of_lt (show c * a % 8 < 2 ^ 64 by omega_using [hq])]
    omega_using [hq, ha14]
  have hdg : ∀ e < 3, v.mem (at' S (Layout.oDigest + c * a / 8 + e)) = u.mem (at' S (Layout.oDigest + c * a / 8 + e)) :=
    fun e he => byte_frame hv.fr fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact disj_scr S (.inl (by rw [oDigestEq, oFidxEq]; omega_using [hta, he]))
        (by rw [oDigestEq]; omega_using [hta, he]) (by rw [oFidxEq]; omega_using [hc, hv.le, hk35])
  have m₂ : v₂.mem = v.mem := by rw [e₂.mem, e₁.mem]
  have m₄ : v₄.mem = v.mem := by rw [e₄.mem, e₃.mem, m₂]
  have m₇ : v₇.mem = v.mem := by rw [e₇.mem, e₆.mem, e₅.mem, m₄]
  have hval : v₁₅.gpr .t0 = BitVec.ofNat 64 (ixv u.mem S a c) := by
    have d₀ := hdg 0 (by decide)
    rw [Nat.add_zero] at d₀
    rw [e₁₅.gpr, e₁₄, o₁₄.get _ (by decide), e₁₃.gpr, hsh, e₁₂.other _ (by decide), e₁₁.other _ (by decide),
      e₁₀.other _ (by decide), e₉.gpr, e₈.gpr, e₈.other .t0 (by decide), e₇.gpr, e₆.gpr, e₆.other .t0 (by decide),
      e₅.gpr, e₅.other .t0 (by decide), e₄.gpr, e₃.gpr, m₇, m₄, m₂, d₀, hdg 1 (by decide), hdg 2 (by decide),
      idx_val _ _ _ ha14]
  have O₁₅ : Only [.t4, .t0, .t2] v v₁₅ :=
    ((upd_only e₁).trans ((upd_only e₂).trans ((upd_only e₃).trans ((upd_only e₄).trans ((upd_only e₅).trans
      ((upd_only e₆).trans ((upd_only e₇).trans ((upd_only e₈).trans ((upd_only e₉).trans ((upd_only e₁₀).trans
      ((upd_only e₁₁).trans ((upd_only e₁₂).trans ((upd_only e₁₃).trans (o₁₄.trans (upd_only e₁₅))))))))))))))).mono
      (by decide)
  have g3 : v₁₅.gpr .t3 = at' S (Layout.oFidx + 8 * c) := by rw [O₁₅.get _ (by decide), hv.t3, ← hc]
  refine wp_sd (a := at' S (Layout.oFidx + 8 * c)) (by decide) (by rw [g3, BitVec.add_zero])
    (al_at hS (by rw [oFidxEq]; omega_using [hck, hk35, hfit]) (by rw [oFidxEq]; omega_using []))
    (in_scr (by rw [O₁₅.wr, hv.keep.wr]; exact hw) (by rw [oFidxEq]; omega_using [hck, hk35])) fun v₁₆ m₁₆ => ?_
  refine wp_addi (imm := 8) (by decide) fun v₁₇ e₁₇ => wp_addi (imm := a) (by omega_using [ha14]) fun v₁₈ e₁₈ =>
    wp_subi (imm := 1) (by decide) fun v₁₉ e₁₉ => WP.block_nil ?_
  have O' : Only [.t3, .t1, .t5] v₁₆ v₁₉ :=
    (((upd_only e₁₇).trans (upd_only e₁₈)).trans (upd_only e₁₉)).mono (by simp)
  have hmem : v₁₉.mem = v.mem.writeW (at' S (Layout.oFidx + 8 * c)) (BitVec.ofNat 64 (ixv u.mem S a c)) := by
    rw [O'.mem, m₁₆.mem, hval, O₁₅.mem]
  have K : Keep [.t0, .t1, .t2, .t3, .t4, .t5] u v₁₉ :=
    ((hv.keep.trans ((O₁₅.keep.trans (mupd_keep m₁₆)).trans O'.keep))).mono (by simp)
  have h5 : v₁₉.gpr .t5 = BitVec.ofNat 64 (m - 1) := by
    rw [e₁₉.gpr, e₁₈.other _ (by decide), e₁₇.other _ (by decide), m₁₆.gpr, O₁₅.get _ (by decide), hv.t5]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    have := hv.le; omega_using [hv.pos, this, hk35]
  have hfr : Frame [⟨at' S Layout.oFidx, 8 * (c + 1)⟩] u.mem v₁₉.mem := by
    rw [hmem]
    refine (hv.fr.sub fun r hr => ?_).trans (((Frame.refl _ _).writeW (List.mem_singleton_self _) _
      (Region.contains_self _ _)).sub fun r hr => ?_)
    · simp only [List.mem_singleton] at hr; subst hr
      exact ⟨_, List.mem_singleton_self _, Region.sub_prefix (by omega_using [hc])⟩
    · simp only [List.mem_singleton] at hr; subst hr
      exact ⟨_, List.mem_singleton_self _, Offset.sub S (by omega_using []) (by omega_using [])⟩
  have hdone : ∀ i < c + 1, v₁₉.mem.readW (at' S (Layout.oFidx + 8 * i)) 64 = BitVec.ofNat 64 (ixv u.mem S a i) :=
    fun i hi => by
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl
      · rw [hmem, Mem.readW_writeW_sep (Offset.sep S (by omega_using [hi']) (by rw [oFidxEq]; omega_using [hi', hck, hk35])
          (by rw [oFidxEq]; omega_using [hck, hk35])) (by decide)]
        exact hv.done i (by omega_using [hi', hc])
      · rw [hmem, Mem.readW_writeW_self64]
  have hcont : isa.eval (.nonzero .t5) v₁₉ = some (!decide (m = 1)) := by
    rw [eval_nonzero_ofNat _ _ (by omega_using [hv.le, hk35]) h5]
    by_cases e : m = 1
    · subst e; rfl
    · rw [decide_eq_true (show m - 1 ≠ 0 by omega_using [hv.pos, e]), decide_eq_false e]; rfl
  refine ⟨hcont, fun hc' => ?_, fun hc' => ⟨by omega_using [hv.pos], ?_⟩⟩
  · have hm : m = 1 := by simpa using hc'
    have e' : c + 1 = k := by omega_using [hc, hm, hv.le]
    rw [e'] at hdone hfr
    exact ⟨K, hdone, hfr⟩
  · have hm : m ≠ 1 := by simpa using hc'
    have e' : k - (m - 1) = c + 1 := by omega_using [hc, hv.pos, hv.le, hm]
    refine ⟨by omega_using [hv.pos, hm], by omega_using [hv.le], K, ?_, ?_, h5, by rw [e']; exact hdone,
      by rw [e']; exact hfr⟩
    · rw [e', e₁₉.other _ (by decide), e₁₈.gpr, e₁₇.other _ (by decide), m₁₆.gpr, O₁₅.get _ (by decide), hv.t1,
        ← hc, ← BitVec.ofNat_add, Nat.succ_mul]
    · rw [e', e₁₉.other _ (by decide), e₁₈.other _ (by decide), e₁₇.gpr, m₁₆.gpr, g3, at_add, Nat.mul_succ,
        Nat.add_assoc]

end VG.Proof.SlhDsa.RISCV64
