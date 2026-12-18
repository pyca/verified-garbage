module

-- separate module: verify's correctness, which the constant-time proof's states use, rebuilt apart from its taint analysis

public import VerifiedGarbage.Proof.SlhDsa.RISCV64.VerifyTopLoop
public import VerifiedGarbage.Proof.SlhDsa.RISCV64.VerifyTopHash
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Bignum.ByteDigits

/-!
# SLH-DSA on RISC-V, `verify`: the body

The comparison of the root with `PK.root` (`cmp_ok`, the words' differences
ORed, then `1 - ((t0 ∨ -t0) ≫ 63)`) and the epilogue (`tail_ok`); the body
with any hash `hD` of the digest that keeps `Ctx` as `DB` (`bodyWith_ok`);
SHAKE's, by `hash_ok` (`body_ok`); and `verify` against `vgK` with the
1168 bytes of stack of the sponge functions (`verify_correct`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.RISCV64.VerifyTop

open VG VG.RISCV64 VG.RISCV64.Steps VG.Proof.SlhDsa.RISCV64.Blocks
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.RISCV64
open VG.Impl.SlhDsa.RISCV64.Shake (topSaved)
open VG.Proof.SlhDsa.X86_64.VerifyTop (VPar)

/-! ## Words and bytes -/

theorem bytes8_eq (m : Mem) (A B : Addr) : bytesAt m A 8 = bytesAt m B 8 ↔ m.readW A 64 = m.readW B 64 := by
  constructor
  · intro h
    apply Proof.Bignum.ByteDigits.eq_of_bytes
    intro j hj
    rw [byte_readW64 m A hj, byte_readW64 m B hj]
    have := congrArg (fun l : List Byte => l[j]?) h
    simpa [bytesAt, hj] using this
  · intro h
    simp only [bytesAt]
    refine List.map_congr_left fun j hj => ?_
    have hj' := List.mem_range.mp hj
    rw [← byte_readW64 m A hj', ← byte_readW64 m B hj', h]

theorem bytes_eq_words (m : Mem) (A B : Addr) : ∀ w, bytesAt m A (8 * w) = bytesAt m B (8 * w) ↔
    ∀ i < w, m.readW (A + BitVec.ofNat 64 (8 * i)) 64 = m.readW (B + BitVec.ofNat 64 (8 * i)) 64
  | 0 => by simp [bytesAt]
  | w + 1 => by
    rw [show 8 * (w + 1) = 8 * w + 8 by omega, Top.bytesAt_add, Top.bytesAt_add]
    have iff : bytesAt m A (8 * w) ++ bytesAt m (A + BitVec.ofNat 64 (8 * w)) 8 =
        bytesAt m B (8 * w) ++ bytesAt m (B + BitVec.ofNat 64 (8 * w)) 8 ↔
        bytesAt m A (8 * w) = bytesAt m B (8 * w) ∧
          bytesAt m (A + BitVec.ofNat 64 (8 * w)) 8 = bytesAt m (B + BitVec.ofNat 64 (8 * w)) 8 :=
      ⟨fun h => List.append_inj h (by rw [bytesAt_length, bytesAt_length]), fun ⟨h1, h2⟩ => by rw [h1, h2]⟩
    rw [iff, bytes_eq_words m A B w, bytes8_eq]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · exact h1 i hi
      · exact h2
    · intro h
      exact ⟨fun i hi => h i (by omega), h w (by omega)⟩

theorem nz_bit (x : BitVec 64) : ((0 - x) ||| x) >>> 63 = if x = 0 then 0 else 1 := by
  by_cases h : x = 0
  · subst h; rfl
  · simp only [h, ↓reduceIte]
    obtain hx : x.toNat ≠ 0 := fun h' => h (BitVec.eq_of_toNat_eq h')
    have hlt := x.isLt
    obtain hneg : (0 - x).toNat = 2 ^ 64 - x.toNat := by
      rw [BitVec.toNat_sub, show (0 : BitVec 64).toNat = 0 from rfl]; omega
    obtain h1 : 2 ^ 63 ≤ ((0 - x) ||| x).toNat := by
      rw [BitVec.toNat_or]
      rcases Nat.lt_or_ge x.toNat (2 ^ 63) with h2 | h2
      · exact Nat.le_trans (by omega) (Nat.left_le_or (m := x.toNat))
      · exact Nat.le_trans h2 Nat.right_le_or
    obtain h2 := ((0 - x) ||| x).isLt
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, show (1 : BitVec 64).toNat = 1 from rfl]
    omega

theorem or_xor_zero (a b c : BitVec 64) : (a ||| (b ^^^ c)) = 0 ↔ a = 0 ∧ b = c := by
  rw [← BitVec.xor_eq_zero_iff (x := b)]
  exact BitVec.or_eq_zero_iff

/-! ## The comparison and the epilogue -/

/-- After `w` words of the comparison. -/
def CI (S : Addr) (t : State) (w : Nat) (u : State) : Prop :=
  Only [.t0, .t2, .t3] t u ∧ (u.gpr .t0 = 0 ↔
    ∀ i < w, t.mem.readW (at' S Layout.oMsg + BitVec.ofNat 64 (8 * i)) 64 =
      t.mem.readW (at' S Layout.oPkRoot + BitVec.ofNat 64 (8 * i)) 64)

section
variable {p : Params} {W : Nat} {σ : State} {S : Addr}

theorem cmp_ok (hz : Sz p) {t : State} (hS : t.gpr .s2 = S) (hw : (⟨S, 65536⟩ : Region) ∈ t.wr)
    (hal : S.toNat % 8 = 0) (hfit : S.toNat + 65536 ≤ 2 ^ 64) {is : List Instr} {Q : State → Prop}
    (k : ∀ u, Only [.t0, .t2, .t3] t u → u.gpr .t0 = (if bytesAt t.mem (at' S Layout.oMsg) p.n =
        bytesAt t.mem (at' S Layout.oPkRoot) p.n then 1 else 0) → WP isa (.block is) u Q) :
    WP isa (.block (Verify.compareRoot p ++ is)) t Q := by
  have hn := hz.n32
  have h8 := hz.n8
  unfold Verify.compareRoot
  simp only [List.cons_append, List.append_assoc]
  refine wp_li (imm := 0) (by decide) fun t₀ u₀ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (wp_range_flatMap (P := CI S t) (p.n / 8)
    ⟨(upd_only u₀).mono (by simp), by rw [u₀.gpr]; exact ⟨fun _ _ h => absurd h (by omega), fun _ => rfl⟩⟩
    fun w hw' u ⟨hu, hz9⟩ => ?_) fun u ⟨hu, hz9⟩ => ?_
  · have hs2 : u.gpr .s2 = S := by rw [hu.get .s2 (by decide), hS]
    have hin : ∀ {o : Nat}, o + 8 ≤ 65536 → InRegions (u.rd ++ u.wr) (at' S o) 8 :=
      fun h => by rw [hu.rd, hu.wr]; exact in_scr' hw h
    refine wp_ldo (a := at' S (Layout.oMsg + 8 * w)) (by simp only [Layout.oMsg]; omega) (by rw [hs2])
      (al_at hal (by simp only [Layout.oMsg]; omega) (by simp only [Layout.oMsg]; omega))
      (hin (by simp only [Layout.oMsg]; omega)) fun u₁ o₁ e₁ => ?_
    refine wp_ldo (a := at' S (Layout.oPkRoot + 8 * w)) (by simp only [Layout.oPkRoot, Layout.oKeys]; omega)
      (by rw [o₁.get .s2 (by decide), hs2])
      (al_at hal (by simp only [Layout.oPkRoot, Layout.oKeys]; omega) (by simp only [Layout.oPkRoot, Layout.oKeys]; omega))
      (by rw [o₁.rd, o₁.wr]; exact hin (by simp only [Layout.oPkRoot, Layout.oKeys]; omega)) fun u₂ o₂ e₂ =>
      wp_xor fun u₃ v₃ => wp_or fun u₄ v₄ => WP.block_nil ⟨?_, ?_⟩
    · exact ((((hu.trans o₁).trans o₂).trans (upd_only v₃)).trans (upd_only v₄)).mono (by simp)
    · rw [v₄.gpr, v₃.other _ (by decide), v₃.gpr, o₂.get .t0 (by decide), o₁.get .t0 (by decide),
        o₂.get .t2 (by decide), e₁, e₂, o₁.mem, hu.mem]
      rw [or_xor_zero, hz9]
      rw [← at_add, ← at_add]
      constructor
      · rintro ⟨h1, h2⟩ i hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
        · exact h1 i hi
        · exact h2
      · intro h
        exact ⟨fun i hi => h i (by omega), h w (by omega)⟩
  · refine wp_li (imm := 0) (by decide) fun u₁ v₁ => wp_sub fun u₂ v₂ => wp_or fun u₃ v₃ => wp_srl (by decide)
      fun u₄ v₄ => wp_li (imm := 1) (by decide) fun u₅ v₅ => wp_sub fun u₆ v₆ => k u₆ ?_ ?_
    · exact ((((((hu.trans (upd_only v₁)).trans (upd_only v₂)).trans (upd_only v₃)).trans (upd_only v₄)).trans
        (upd_only v₅)).trans (upd_only v₆)).mono (by simp)
    · have e8 : 8 * (p.n / 8) = p.n := by omega
      have hw' := bytes_eq_words t.mem (at' S Layout.oMsg) (at' S Layout.oPkRoot) (p.n / 8)
      rw [e8] at hw'
      rw [v₆.gpr, v₅.gpr, v₅.other _ (by decide), v₄.gpr, v₃.gpr, v₂.gpr, v₁.gpr, v₂.other _ (by decide),
        v₁.other _ (by decide)]
      rw [show (BitVec.ofNat 64 0 : BitVec 64) = 0 from rfl, nz_bit]
      by_cases hb : bytesAt t.mem (at' S Layout.oMsg) p.n = bytesAt t.mem (at' S Layout.oPkRoot) p.n
      · have h0 : u.gpr .t0 = 0 := hz9.mpr (hw'.mp hb)
        simp only [hb, h0, ↓reduceIte]; rfl
      · have h0 : u.gpr .t0 ≠ 0 := fun h => hb (hw'.mpr (hz9.mp h))
        simp only [hb, h0, ↓reduceIte]; rfl

theorem topSaved_nodup' : topSaved.Nodup := by decide

/-- The comparison and the epilogue: the caller's registers back, and the result. -/
theorem tail_ok (hz : Sz p) (hK : VG p W σ) (hS : σ.gpr .a7 = S) {t : State} (hb : Base p W σ S t) :
    WP isa (.block (Verify.compareRoot p ++ restoreRegsAt Layout.oTop topSaved ++ [Thash4.mov .a0 .t0])) t fun w =>
      abiPreserved σ w ∧ w.gpr .a0 = (if bytesAt t.mem (at' S Layout.oMsg) p.n =
        bytesAt t.mem (at' S Layout.oPkRoot) p.n then 1 else 0) := by
  have hfit : S.toNat + 65536 ≤ 2 ^ 64 := by rw [← hS]; exact hK.f_scr
  have hal : S.toNat % 8 = 0 := by rw [← hS]; exact hK.al_scr
  have hw : (⟨S, 65536⟩ : Region) ∈ t.wr := by rw [hb.wr, hK.wr, hS]; simp
  have eT : Layout.oTop = 512 := rfl
  have hlen : topSaved.length = 8 := rfl
  rw [List.append_assoc]
  refine cmp_ok hz hb.s2 hw hal hfit fun u o e => ?_
  have gS : u.gpr .s2 = S := by rw [o.get .s2 (by decide), hb.s2]
  refine restoreRegsAt_ok topSaved_nodup' (by rw [eT, hlen]; decide)
    (by rw [gS]; exact al_at hal (by omega) (by decide))
    (by rw [gS, hlen, o.rd, o.wr]; exact in_scr' hw (by rw [eT]; decide)) fun u' o' v => ?_
  refine wp_mv fun w u'' => WP.block_nil ⟨⟨fun r hr => ?_, by rw [u''.sp, o'.sp, o.sp, hb.sp], ?_⟩, ?_⟩
  · rw [u''.other r (by revert hr; revert r; decide)]
    by_cases h : r ∈ topSaved
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
      rw [v i hi, gS, o.mem, hb.saved i hi]
    · have hk : r ∈ kept := by revert hr h; revert r; decide
      rw [o'.get r h, o.get r (by revert hk; revert r; decide), hb.keep r hk]
  · obtain ⟨i, hi, e'⟩ := List.getElem_of_mem (show Reg.ra ∈ topSaved by decide)
    rw [u''.other _ (by decide), ← e', v i hi, gS, o.mem, hb.saved i hi]
  · rw [u''.gpr, o'.get .t0 (by decide), e]

/-! ## The body -/

/-- The body of `verify` with the digest's hash `hD`, for the functions `f`
that `VOk` holds of. -/
theorem bodyWith_ok {f : Shake.Fns} (h : VOk p f) (g : Verify.VFns) (hW : 608 ≤ W) (hW' : W < 2 ^ 64)
    {s : State} (hK : VG p W σ) (hsl : (σ.gpr .a6).toNat = p.sigLen) (hs : Only [.t0, .t2] σ s) {hD : Prog isa}
    (hDok : ∀ t, Ctx p W σ (σ.gpr .a7) t → WP isa hD t (DB p W σ (σ.gpr .a7))) :
    WP isa (Verify.verifyBodyWith p f g hD) s (BodyPost p σ) := by
  have hp := h.par
  have hz := h.sz
  unfold Verify.verifyBodyWith
  have e7 : s.gpr .a7 = σ.gpr .a7 := hs.get _ (by decide)
  refine WP.seq (WP.mono (pro_ok hz (hK.of_only hs)) fun t₁ c₁ => ?_)
  rw [e7] at c₁
  refine WP.seq (WP.mono (hDok t₁ (c₁.of_only hs)) fun t₂ d₂ => ?_)
  refine WP.seq (WP.mono (prep_step hz hp.m64 h.prep hK rfl d₂) fun t₃ ⟨d₃, r₃⟩ => ?_)
  refine WP.seq (WP.mono (fblock_ok hp hK rfl d₃ r₃) fun u hu => ?_)
  refine WP.seq (WP.mono (fors_ok h g.forsPkName hK hW hW' rfl hsl hu) fun s' hs' => ?_)
  refine WP.seq (WP.mono (init_wp hp hs') fun w hw => ?_)
  refine WP.seq (WP.mono (loop_ok h g hK hW hW' rfl hsl hw) fun t₄ h₄ => ?_)
  refine WP.mono (tail_ok hz hK rfl h₄.db.toBase) fun w ⟨habi, hret⟩ => ⟨habi, ?_⟩
  have hk1 := h₄.db.keys 1 (by decide)
  rw [show Layout.oPkSeed + 32 * 1 = Layout.oPkRoot from rfl, Nat.mul_one] at hk1
  rw [hret, h₄.msg, hk1]
  by_cases e : (htV p σ p.d).1 = PKr p σ
  · simp only [vOk, e, beq_self_eq_true, ↓reduceIte]; rfl
  · simp only [vOk, e, ↓reduceIte, beq_iff_eq]; rfl

end

/-! ## SHAKE -/

/-- The body of `verify` (SHAKE). -/
theorem body_ok {p : Params} (hsh : p.family = .shake) {f : Shake.Fns} (h : VOk p f) (g : Verify.VFns)
    {σ s : State} (hK : VG p 1168 σ) (hsl : (σ.gpr .a6).toNat = p.sigLen) (hs : Only [.t0, .t2] σ s) :
    WP isa (Verify.verifyBody p f g) s (BodyPost p σ) :=
  bodyWith_ok h g (by decide) (by decide) hK hsl hs fun _ c =>
    WP.mono (hash_ok h.sz hsh h.par.m64 hK rfl hsl c) fun _ ⟨b, d⟩ => ⟨b, d⟩

/-- `verify` (SHAKE) meets `vgK` with the sponge functions' 1168 bytes of stack. -/
theorem verify_correct {p : Params} (hsh : p.family = .shake) {f : Shake.Fns} (h : VOk p f) (g : Verify.VFns) :
    ∀ s, (vgK p 1168).pre s → ∃ t s', Exec isa (Verify.verify p f g) s t s' ∧
      abiPreserved s s' ∧ (vgK p 1168).post s s' := fun _ hK => by
  obtain ⟨t, s', e, hq⟩ := verifyWith_wp h.par (fun σ s hK _ h6 hs => body_ok hsh h g hK h6 hs) hK
  exact ⟨t, s', e, hq.1, hq.2⟩

end VG.Proof.SlhDsa.RISCV64.VerifyTop
