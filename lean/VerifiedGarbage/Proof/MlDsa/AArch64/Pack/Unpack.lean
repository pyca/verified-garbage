module

public import VerifiedGarbage.Proof.MlDsa.AArch64.Pack.BitPack
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ResidentMaskBytes
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ResidentUnpackConst
import VerifiedGarbage.Proof.MlDsa.AArch64.Arith.Neon.Mem
import VerifiedGarbage.Proof.Framework.AArch64.Simd
import VerifiedGarbage.Proof.Framework.AArch64.SimdMem
import VerifiedGarbage.Proof.MlKem.AArch64.Vec
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ResidentParse
import VerifiedGarbage.Proof.MlDsa.AArch64.Pack.Lit
import VerifiedGarbage.Proof.Framework.CallLay
import VerifiedGarbage.Proof.MlDsa.Pack.Arith
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Pack.BitPack
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Pack.Lit
meta import VerifiedGarbage.Proof.MlDsa.Pack.Arith
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.RegionsSub

/-!
# ML-DSA on AArch64: `vg_mldsa_bit_unpack` and `vg_mldsa_unpack_t1`

The coefficient of a field `y` is `b - y` in 64 bits, plus `q` times its sign
bit (`subModQ`), which is `b - y` in `ℤ_q` (`Pack/Arith.lean`), or `y · 2¹³`,
computed in vector registers (`t1Group_ok`).
The scalar loop is proven once for every width (`unpackLoop_ok`), the vector
one (`buVec_ok`) is the masks' (`Optimized/ResidentParse.lean`), and
`vg_mldsa_bit_unpack` is proven by its five cases, which the length chooses.
-/

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Pack

open VG VG.AArch64 VG.Impl.MlDsa.AArch64.Pack
open VG.Spec.MlDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Proof.MlKem (digits_bit bytesAt_getD map_bytes_lt)
open VG.Proof.MlKem.AArch64 (Only Keep wp_sub wp_lsr wp_madd wp_addImm wp_subImm wp_movz wp_movImm wp_strw wp_vop wp_ldrq wp_strq wp_scalar
  wp_nil abi_of agree_of)
open VG.Proof.MlDsa.AArch64.Arith.Neon (coeffAt_write16 vector_contains)
open VG.Proof.MlDsa.AArch64.Optimized.ResidentMask (bytesValue vectorValue vword_and byteIndices_ok vectorConst_ok splatConst_ok)
open VG.Proof.MlDsa.Pack

/-- The word `buFin` stores for the field `y`, for `b = B`. -/
abbrev buWord (B y : Nat) : BitVec 32 := (subModQ (BitVec.ofNat 64 B) (BitVec.ofNat 64 y)).setWidth 32

theorem buFin_ok (B d : Nat) : FinOk buFin d (buWord B) (BitVec.ofNat 64 B) (BitVec.ofNat 64 q) :=
  fun j s h12 h13 hj hout _ =>
  wp_sub fun s₁ o₁ e₁ => wp_lsr (by decide) fun s₂ o₂ e₂ => wp_madd fun s₃ o₃ e₃ =>
    wp_strw ⟨by omega_using [], by omega_using [hj]⟩ (by rw [o₃.get .x4, o₂.get .x4, o₁.get .x4])
      (by rw [o₃.wr, o₂.wr, o₁.wr]; exact hout) fun s₄ h₄ => wp_nil ⟨by
        rw [h₄.mem, o₃.mem, o₂.mem, o₁.mem, e₃, e₂, o₂.get .x10, o₂.get .x13, e₁, o₁.get .x13, h12, h13,
          buWord, BitVec.ofNat_toNat, BitVec.setWidth_eq]; rfl,
        (((o₁.keep.trans o₂.keep).trans o₃.keep).trans h₄.keep).mono⟩

/-- A field of `d ≤ 20` bits of the input. -/
theorem field_lt (X d k : Nat) (hd : d ≤ 20) : X / 2 ^ (d * k) % 2 ^ d < 2 ^ 20 :=
  Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos d)) (Nat.pow_le_pow_right (by decide) hd)

/-- The fields of 18 or 20 bits, in vector registers. -/
theorem buVec_ok {s : State} {d : Nat} (hd : d = 18 ∨ d = 20)
    (hin : InRegions (s.rd ++ s.wr) (s.gpr .x0) (32 * d)) (hout : InRegions s.wr (s.gpr .x4) 1024)
    (hsep : (Region.mk (s.gpr .x0) (32 * d)).Disjoint (polyRegion (s.gpr .x4))) :
    WP isa (buVec d) s fun t =>
      PolyIs t.mem (s.gpr .x4) (toRq (bitUnpack (bytesAt s.mem (s.gpr .x0) (32 * d)) (2 ^ (d - 1) - 1) (2 ^ (d - 1)))) ∧
      Frame [polyRegion (s.gpr .x4)] s.mem t.mem ∧ Keep [.x0, .x4, .x9, .x11] s t := by
  refine WP.seq (WP.mono (Optimized.ResidentMask.init_ok s hd) ?_)
  intro a ⟨hc, hx, h11, hg, hv, hm, hr, hw, hsp⟩
  have g0 := hg .x0 (by decide) (by decide)
  have g4 := hg .x4 (by decide) (by decide)
  obtain hb : ∀ j < 16, 2 * d * j + 2 * d ≤ 32 * d ∧ 32 ≤ 2 * d ∧ 32 * d ≤ 640 := by
    intro j hj
    rcases hd with rfl | rfl <;> omega_using [hj]
  refine WP.mono (Optimized.ResidentMask.parser_loop_ok (s₀ := a) (a := s.gpr .x0) (o := s.gpr .x4) (start := 0) hd
    (by decide) ⟨by decide, ⟨hc, hx⟩, fun i hi => by omega_using [hi], Frame.refl _ _, ?_, ?_, h11,
      fun _ _ _ _ _ => rfl, fun _ _ => rfl, rfl, rfl, rfl⟩ hsep ?_ ?_ ?_ ?_) ?_
  · rw [g0, Nat.mul_zero, BitVec.add_zero]
  · rw [g4, Nat.mul_zero, BitVec.add_zero]
  · intro j hj
    rw [hr, hw]
    exact CallLay.inRegions_sub hin (by omega_using [hb j hj]) (by omega_using [hb j hj])
  · intro j hj
    rw [hr, hw, VG.Offset.add_add]
    exact CallLay.inRegions_sub hin (by omega_using [hb j hj]) (by omega_using [hb j hj])
  · intro j hj
    rw [hr, hw, VG.Offset.add_add]
    exact CallLay.inRegions_sub hin (by omega_using [hb j hj]) (by omega_using [hb j hj])
  · intro j hj g hg'
    rw [hw, VG.Offset.add_add]
    exact CallLay.inRegions_sub hout (by omega_using [hj, hg']) (by decide)
  · intro t ht
    refine ⟨hm ▸ ht.values.poly hd, hm ▸ ht.frame, ?_, ht.rd.trans hr, ht.wr.trans hw, ht.sp.trans hsp, ?_⟩
    · intro r hn
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
      exact (ht.gpr r hn.1 hn.2.1 hn.2.2.1 hn.2.2.2).trans (hg r hn.2.2.1 hn.2.2.2)
    · intro r hn
      obtain h : ∀ r ∈ preservedV, r ∉ Optimized.ResidentMask.bodyTemps ∧ r ∉ Optimized.ResidentMask.initVectors := by
        decide
      rw [ht.vec r (h r hn).1, hv r (h r hn).2]

theorem bu_wp {s₀ : State} (hp : bitUnpackK.pre s₀) :
    WP isa Impl.MlDsa.AArch64.Pack.bitUnpack s₀ fun s' => bitUnpackK.post s₀ s' := by
  obtain ⟨hrd, hwr, hsep, hab, hlen⟩ := hp
  obtain hc := bp_cases hab hlen
  obtain hm := mem_bitPackParams hab
  obtain go : ∀ {d c nb B : Nat}, Shape d c nb → wArg s₀ .x3 = B → bitlen (wArg s₀ .x2 + wArg s₀ .x3) = d →
      ∀ s : State, s.gpr .x0 = s₀.gpr .x0 → s.gpr .x4 = s₀.gpr .x4 → s.gpr .x13 = BitVec.ofNat 64 q →
      s.rd = s₀.rd → s.wr = s₀.wr → s.mem = s₀.mem →
      WP isa (buWidth B d c nb) s fun s' => bitUnpackK.post s₀ s' := by
    intro d c nb B hs hB hd s h0 h4 h13 h3 h5 h6
    rw [hd] at hlen
    have hq : q = 8380417 := rfl
    obtain hB19 : B ≤ 2 ^ 19 := by omega
    refine WP.seq ?_
    rw [← List.append_nil (Impl.MlKem.AArch64.movImm _ _)]
    refine wp_movImm fun s₁ o₁ e₁ => wp_nil ?_
    refine WP.mono (unpackLoop_ok (buFin_ok B d) hs (v := s₀.gpr .x0) (p := s₀.gpr .x4) (s₀ := s₀)
      (by rw [hrd, hlen]; exact List.mem_append_left _ (List.mem_singleton_self _))
      (by rw [hwr]; exact List.mem_singleton_self _) (by rw [← hlen]; exact hsep)
      (by rw [o₁.get .x0, h0]) (by rw [o₁.get .x4, h4]) e₁ (by rw [o₁.get .x13, h13])
      (by rw [o₁.rd, h3]) (by rw [o₁.wr, h5]) (by rw [o₁.mem, h6]))
      fun s' ⟨hc', _, _⟩ => ?_
    show PolyIs s'.mem (s₀.gpr .x4) (toRq (bitUnpack (bytesAt s₀.mem (s₀.gpr .x0) (s₀.gpr .x1).toNat) _ _))
    refine polyIs_of_toNat fun i hi => ?_
    obtain hy := field_lt (inNum s₀.mem (s₀.gpr .x0) d) d i hs.d20
    have hy' := hy
    unfold inNum at hy'
    rw [hc' i hi, buWord, BitVec.toNat_setWidth, subModQ_toNat (by omega_using [hq, hB19]) (by omega_using [hq, hy]),
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (show 0 < q by decide)) (by decide)),
      toRq, Vector.getElem_map, bitUnpack_get _ _ _ hi, hlen, hd, hB, ofInt_sub (by omega_using [hq, hy'])]
  obtain vec : ∀ {d : Nat}, (d = 18 ∨ d = 20) → (wArg s₀ .x2 = 2 ^ (d - 1) - 1 ∧ wArg s₀ .x3 = 2 ^ (d - 1)) →
      (s₀.gpr .x1).toNat = 32 * d → ∀ s : State, ∀ {rs : List Reg}, Only rs s₀ s →
      s.gpr .x0 = s₀.gpr .x0 → s.gpr .x4 = s₀.gpr .x4 →
      WP isa (buVec d) s fun s' => bitUnpackK.post s₀ s' := by
    intro d hd hB hl s rs o h0 h4
    rw [hl] at hsep
    refine WP.mono (buVec_ok hd ?_ ?_ ?_) fun t ht => ?_
    · rw [o.rd, o.wr, h0, hrd, hl]
      exact ⟨_, List.mem_append_left _ (List.mem_singleton_self _), Region.contains_self _ _⟩
    · rw [o.wr, h4, hwr]
      exact ⟨_, List.mem_singleton_self _, Region.contains_self _ _⟩
    · rw [h0, h4]; exact hsep
    · have hp := ht.1
      rw [h0, h4, o.mem] at hp
      show PolyIs t.mem (s₀.gpr .x4) (toRq (bitUnpack (bytesAt s₀.mem (s₀.gpr .x0) (s₀.gpr .x1).toNat) _ _))
      rw [hl, hB.1, hB.2]
      exact hp
  unfold Impl.MlDsa.AArch64.Pack.bitUnpack
  refine WP.seq ?_
  rw [← List.append_nil (Impl.MlKem.AArch64.movImm _ _)]
  refine wp_movImm fun s₂ o₂ e₂ => wp_nil ?_
  obtain h0 : s₂.gpr .x0 = s₀.gpr .x0 := o₂.get .x0
  obtain h1 : s₂.gpr .x1 = s₀.gpr .x1 := o₂.get .x1
  obtain h4 : s₂.gpr .x4 = s₀.gpr .x4 := o₂.get .x4
  have h13 : s₂.gpr .x13 = BitVec.ofNat 64 q := e₂
  refine sel_ok (by decide) (fun s₃ o₃ h => ?_) (fun s₃ o₃ h => ?_)
  · rw [h1] at h
    exact go (d := 3) (c := 8) (nb := 3) ⟨by decide, by decide, rfl, by decide, by decide, rfl, rfl⟩
      (by omega_using [hc, h]) (by omega_using [hlen, h]) s₃ (by rw [o₃.get .x0, h0]) (by rw [o₃.get .x4, h4]) (by rw [o₃.get .x13, h13])
      (by rw [o₃.rd, o₂.rd]) (by rw [o₃.wr, o₂.wr]) (by rw [o₃.mem, o₂.mem])
  obtain k₃ := o₂.trans o₃
  rw [h1] at h
  refine sel_ok (by decide) (fun s₄ o₄ h' => ?_) (fun s₄ o₄ h' => ?_)
  · rw [o₃.get .x1, h1] at h'
    exact go (d := 4) (c := 2) (nb := 1) ⟨by decide, by decide, rfl, by decide, by decide, rfl, rfl⟩
      (by omega_using [hc, h']) (by omega_using [hlen, h']) s₄ (by rw [o₄.get .x0, k₃.get .x0]) (by rw [o₄.get .x4, k₃.get .x4])
      (by rw [o₄.get .x13, o₃.get .x13, h13]) (by rw [o₄.rd, k₃.rd]) (by rw [o₄.wr, k₃.wr])
      (by rw [o₄.mem, k₃.mem])
  obtain k₄ := k₃.trans o₄
  rw [o₃.get .x1, h1] at h'
  refine sel_ok (by decide) (fun s₅ o₅ h'' => ?_) (fun s₅ o₅ h'' => ?_)
  · rw [o₄.get .x1, o₃.get .x1, h1] at h''
    exact go (d := 13) (c := 8) (nb := 13) ⟨by decide, by decide, rfl, by decide, by decide, rfl, rfl⟩
      (by omega_using [hc, h'']) (by omega_using [hlen, h'']) s₅ (by rw [o₅.get .x0, k₄.get .x0]) (by rw [o₅.get .x4, k₄.get .x4])
      (by rw [o₅.get .x13, o₄.get .x13, o₃.get .x13, h13]) (by rw [o₅.rd, k₄.rd]) (by rw [o₅.wr, k₄.wr])
      (by rw [o₅.mem, k₄.mem])
  obtain k₅ := k₄.trans o₅
  rw [o₄.get .x1, o₃.get .x1, h1] at h''
  refine sel_ok (by decide) (fun s₆ o₆ h''' => ?_) (fun s₆ o₆ h''' => ?_)
  · rw [o₅.get .x1, o₄.get .x1, o₃.get .x1, h1] at h'''
    exact vec (.inl rfl) (by omega_using [hm, hc, h''']) (by omega_using [hlen, h''']) s₆ (k₅.trans o₆)
      (by rw [o₆.get .x0, k₅.get .x0]) (by rw [o₆.get .x4, k₅.get .x4])
  · rw [o₅.get .x1, o₄.get .x1, o₃.get .x1, h1] at h'''
    exact vec (.inr rfl) (by omega_using [hm, hc, h, h', h'', h''']) (by omega_using [hc, h, h', h'', h''']) s₆ (k₅.trans o₆)
      (by rw [o₆.get .x0, k₅.get .x0]) (by rw [o₆.get .x4, k₅.get .x4])

theorem bitUnpack_correct (s : State) (hs : bitUnpackK.pre s) :
    ∃ t s', Exec isa Impl.MlDsa.AArch64.Pack.bitUnpack s t s' ∧ abiPreserved s s' ∧ bitUnpackK.post s s' := by
  obtain ⟨t, s', he, hb⟩ := bu_wp hs
  exact ⟨t, s', he, abi_of rfl (by lit_decide) he, hb⟩

theorem bitUnpack_ct : ConstantTime isa bitUnpackK.pre bitUnpackK.pub Impl.MlDsa.AArch64.Pack.bitUnpack :=
  VG.Taint.constantTime (A := taint) (Taint.ofRegs [.x0, .x1, .x4])
    (fun _ _ _ _ ⟨h0, h1, h4, hsp⟩ => agree_of hsp (by simp [h0, h1, h4])) (by taint_decide)

/-- A state satisfying the precondition. -/
def bitUnpackSat : State where
  gpr r := match r with
    | .x0 => 0x1000 | .x1 => 96 | .x2 => 2 | .x3 => 2 | .x4 => 0x2000 | _ => 0
  sp := 0x10000
  mem _ := 0
  rd := [⟨0x1000, 96⟩]
  wr := [⟨0x2000, 1024⟩]

theorem bitUnpack_verified :
    Verified AArch64.target Impl.MlDsa.AArch64.Pack.bitUnpack (bitUnpackContract AArch64.abi) :=
  Verified.of_correct bitUnpack_correct bitUnpack_ct
    { pre := by sig_implies_pre [bitUnpackContract, bitUnpackSig, bitUnpackK, AArch64.abi, AArch64.argRegs]
      post := by sig_implies_post [bitUnpackContract, bitUnpackSig, bitUnpackK, AArch64.abi, AArch64.argRegs]
      pub := by sig_implies_pub [bitUnpackContract, bitUnpackSig, bitUnpackK, AArch64.abi, AArch64.argRegs]
      sat := by
        refine ⟨bitUnpackSat, ?_⟩
        sig_pre [bitUnpackContract, bitUnpackSig, AArch64.abi, AArch64.argRegs]
        and_intros
        all_goals first
          | rfl
          | exact Region.disjoint_of_sep (by decide)
          | (simp only [bitPackParams]; decide)
          | decide }

/-! ## `vg_mldsa_unpack_t1` -/

theorem t1Idx_byte : ∀ g < 4, ∀ i < 16, (vbyte (bytesValue (t1Idx g)) i).toNat =
    if i % 4 < 2 then (if g = 3 then 11 else 5 * g) + i / 4 + i % 4 else 255 := by
  decide +kernel

/-- What `tbl` gathers. -/
def t1Gather (x : BitVec 128) (g : Nat) : BitVec 128 :=
  ofVBytes fun i => if (vbyte (bytesValue (t1Idx g)) i).toNat < 16 then vbyte x (vbyte (bytesValue (t1Idx g)) i).toNat else 0

/-- The two bytes that hold field `e` of group `g`. -/
theorem t1Gather_bit {m : Mem} {A : Addr} {g e j : Nat} (hg : g < 4) (he : e < 4) (hj : j < 16) :
    (vword (t1Gather (m.read (A + BitVec.ofNat 64 (if g = 3 then 4 else 0)) 16) g) e).getLsbD j =
      (m (A + BitVec.ofNat 64 (5 * g + e + j / 8))).getLsbD (j % 8) := by
  have hb : (if g = 3 then 11 else 5 * g) + (if g = 3 then 4 else 0) = 5 * g ∧ (if g = 3 then 11 else 5 * g) ≤ 11 := by
    split <;> omega
  simp only [vword, BitVec.getLsbD_extractLsb', t1Gather]
  rw [decide_eq_true (by omega_using [hj]), Bool.true_and, show 32 * e + j = 8 * (4 * e + j / 8) + j % 8 by omega_using [],
    getLsbD_ofVBytes _ (by omega_using [he, hj]) (by omega_using []), t1Idx_byte g hg _ (by omega_using [he, hj])]
  generalize (if g = 3 then 11 else 5 * g) = b at hb
  generalize (if g = 3 then 4 else 0) = o at hb
  rw [show (4 * e + j / 8) / 4 = e by omega_using [hj], show (4 * e + j / 8) % 4 = j / 8 by omega_using [hj],
    ite_eq_left (c := j / 8 < 2) (by omega_using [hj]), ite_eq_left (by omega_using [hb, he, hj]),
    vbyte, Mem.extractLsb'_read m _ (by omega_using [hb, he, hj]), Offset.add_add,
    show o + (b + e + j / 8) = 5 * g + e + j / 8 by omega_using [hb]]

/-- A field, moved to bit 13. -/
theorem t1_word {m : Mem} {a : Addr} {w : BitVec 32} {i e : Nat} (hi : i < 256) (he : i % 4 = e)
    (h : ∀ j < 16, w.getLsbD j = (m (a + BitVec.ofNat 64 (10 * i / 8 + j / 8))).getLsbD (j % 8)) :
    (w * BitVec.ofNat 32 (2 ^ (13 - 2 * e)) &&& BitVec.ofNat 32 (1023 * 8192)).toNat = inNum m a 10 / 2 ^ (10 * i) % 2 ^ 10 * 2 ^ 13 := by
  rw [show BitVec.ofNat 32 (2 ^ (13 - 2 * e)) = BitVec.twoPow 32 (13 - 2 * e) by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, BitVec.toNat_twoPow], ← BitVec.shiftLeft_eq_mul_twoPow]
  have hw : (w <<< (13 - 2 * e) &&& BitVec.ofNat 32 (1023 * 8192)) =
      (BitVec.ofNat 10 (inNum m a 10 / 2 ^ (10 * i))).setWidth 32 <<< 13 := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    have hm : (BitVec.ofNat 32 (1023 * 8192)).getLsbD j = (decide (13 ≤ j) && decide (j < 23)) :=
      (by decide +kernel : ∀ j < 32, (BitVec.ofNat 32 (1023 * 8192)).getLsbD j = (decide (13 ≤ j) && decide (j < 23))) j hj
    simp only [BitVec.getLsbD_and, hm, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_ofNat]
    by_cases h1 : 13 ≤ j ∧ j < 23
    · simp (disch := omega) only [decide_eq_true, decide_eq_false, Bool.true_and, Bool.and_true, Bool.not_false, Nat.testBit_div_two_pow]
      rw [h _ (by omega_using [he, h1])]
      simp only [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
      rw [digits_bit (by decide) (map_bytes_lt _), getD_map_toNat, bytesAt_getD _ _ (by omega_using [h1, hi])]
      rw [show 10 * i / 8 + (j - (13 - 2 * e)) / 8 = (j - 13 + 10 * i) / 8 by omega_using [h1, he],
        show (j - (13 - 2 * e)) % 8 = (j - 13 + 10 * i) % 8 by omega_using [h1, he]]
    · by_cases h2 : 13 ≤ j
      · simp (disch := omega) only [decide_eq_true, decide_eq_false, Bool.false_and, Bool.and_false]
      · simp (disch := omega) only [decide_eq_true, decide_eq_false, Bool.false_and, Bool.and_false, Bool.not_true]
  rw [hw, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  have := Nat.mod_lt (inNum m a 10 / 2 ^ (10 * i)) (show 0 < 2 ^ 10 by decide)
  omega_using [this]

/-- The constants of the loop. -/
structure T1C (s : State) : Prop where
  t0 : s.v .v5 = bytesValue (t1Idx 0)
  t1 : s.v .v6 = bytesValue (t1Idx 1)
  t2 : s.v .v7 = bytesValue (t1Idx 2)
  t3 : s.v .v16 = bytesValue (t1Idx 3)
  fac : ∀ e < 4, vword (s.v .v18) e = BitVec.ofNat 32 (2 ^ (13 - 2 * e))
  msk : ∀ e < 4, vword (s.v .v17) e = BitVec.ofNat 32 (1023 * 8192)

/-- Coefficient `i`. -/
abbrev t1Val (m : Mem) (a : Addr) (i : Nat) : Nat := inNum m a 10 / 2 ^ (10 * i) % 2 ^ 10 * 2 ^ 13

/-- After `j` iterations and `n` groups, of `a` to `p`. -/
structure T1G (s₀ : State) (a p : Addr) (j n : Nat) (s : State) : Prop where
  c : T1C s
  fr : Frame [polyRegion p] s₀.mem s.mem
  out : ∀ i < 16 * j + 4 * n, (coeffAt s.mem p i).toNat = t1Val s₀.mem a i
  x0 : s.gpr .x0 = a + BitVec.ofNat 64 (20 * j)
  x1 : s.gpr .x1 = p + BitVec.ofNat 64 (64 * j)
  x11 : s.gpr .x11 = BitVec.ofNat 64 (16 - j)
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr

/-- The two vectors that an iteration loads. -/
structure T1L (s₀ : State) (a : Addr) (j : Nat) (s : State) : Prop where
  v0 : s.v .v0 = s₀.mem.read (a + BitVec.ofNat 64 (20 * j)) 16
  v1 : s.v .v1 = s₀.mem.read (a + BitVec.ofNat 64 (20 * j) + BitVec.ofNat 64 4) 16

theorem t1Group_ok {s₀ s : State} {a p : Addr} {j g : Nat} {r t : VReg} (hj : j < 16) (hg : g < 4)
    (hw : polyRegion p ∈ s₀.wr) (h : T1G s₀ a p j g s) (l : T1L s₀ a j s)
    (hr : s.v r = s₀.mem.read (a + BitVec.ofNat 64 (20 * j) + BitVec.ofNat 64 (if g = 3 then 4 else 0)) 16)
    (ht : s.v t = bytesValue (t1Idx g)) :
    WP isa (.block (t1Group g r t)) s fun s' => T1G s₀ a p j (g + 1) s' ∧ T1L s₀ a j s' := by
  refine wp_vop (d := .v4) (x := t1Gather (s.v r) g) (by simp only [VOp.eval, ht]; rfl) fun s1 u1 => ?_
  refine wp_vop (d := .v4) rfl fun s2 u2 => wp_vop (d := .v4) rfl fun s3 u3 => ?_
  have e : s3.gpr .x1 + BitVec.ofNat 64 (16 * g) = Arith.coeffAddr p (16 * j + 4 * g) := by
    rw [u3.gpr, u2.gpr, u1.gpr, h.x1, Offset.add_add, Arith.coeffAddr]
    congr 2; omega_using []
  refine wp_strq ⟨by omega_using [], by omega_using [hg]⟩ e (by
    rw [u3.wr, u2.wr, u1.wr, h.wr]; exact ⟨_, hw, vector_contains p (by omega_using [hj, hg])⟩) fun s4 u4 => wp_nil ?_
  have v (x : VReg) (hx : x ≠ .v4) : s4.v x = s.v x := by rw [u4.v, u3.other _ hx, u2.other _ hx, u1.other _ hx]
  have m4 : s4.mem = s.mem.write (Arith.coeffAddr p (16 * j + 4 * g)) 16 (s3.v .v4) := by rw [u4.mem, u3.mem, u2.mem, u1.mem]
  refine ⟨⟨⟨by rw [v _ (by decide), h.c.t0], by rw [v _ (by decide), h.c.t1], by rw [v _ (by decide), h.c.t2],
    by rw [v _ (by decide), h.c.t3], by rw [v _ (by decide)]; exact h.c.fac, by rw [v _ (by decide)]; exact h.c.msk⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨by rw [v _ (by decide), l.v0], by rw [v _ (by decide), l.v1]⟩⟩
  · rw [m4]
    exact h.fr.write (List.mem_singleton_self _) _ (vector_contains p (by omega_using [hj, hg]))
  · intro i hi
    rw [m4, coeffAt_write16 _ _ (by omega_using [hj, hg]) _ (by omega_using [hi, hj, hg])]
    split
    · rename_i hc
      obtain ⟨e, he, rfl⟩ : ∃ e < 4, i = 16 * j + 4 * g + e := ⟨i - (16 * j + 4 * g), by omega_using [hc], by omega_using [hc]⟩
      rw [show 16 * j + 4 * g + e - (16 * j + 4 * g) = e by omega_using [], u3.v]
      show (vword (s2.v .v4 &&& s2.v .v17) e).toNat = _
      rw [vword_and, u2.v, vword_map2 _ _ _ he, u1.v, u2.other _ (by decide), u1.other _ (by decide),
        u1.other _ (by decide), h.c.fac e he, h.c.msk e he]
      refine t1_word (by omega_using [hj, hg, he]) (by omega_using [he]) fun b hb => ?_
      rw [hr, t1Gather_bit hg he hb, Offset.add_add,
        show 20 * j + (5 * g + e + b / 8) = 10 * (16 * j + 4 * g + e) / 8 + b / 8 by omega_using [he]]
    · exact h.out i (by omega)
  · rw [u4.gpr, u3.gpr, u2.gpr, u1.gpr, h.x0]
  · rw [u4.gpr, u3.gpr, u2.gpr, u1.gpr, h.x1]
  · rw [u4.gpr, u3.gpr, u2.gpr, u1.gpr, h.x11]
  · rw [u4.rd, u3.rd, u2.rd, u1.rd, h.rd]
  · rw [u4.wr, u3.wr, u2.wr, u1.wr, h.wr]

theorem t1Body_ok {s₀ s : State} {a p : Addr} {j : Nat} (hj : j < 16) (hr : ⟨a, 320⟩ ∈ s₀.rd ++ s₀.wr)
    (hw : polyRegion p ∈ s₀.wr) (hd : (Region.mk a 320).Disjoint (polyRegion p)) (h : T1G s₀ a p j 0 s) :
    WP isa (.block t1Body) s (T1G s₀ a p (j + 1) 0) := by
  have ld (o : Nat) (ho : o + 16 ≤ 20) : InRegions (s.rd ++ s.wr) (a + BitVec.ofNat 64 (20 * j) + BitVec.ofNat 64 o) 16 ∧
      s.mem.read (a + BitVec.ofNat 64 (20 * j) + BitVec.ofNat 64 o) 16 =
        s₀.mem.read (a + BitVec.ofNat 64 (20 * j) + BitVec.ofNat 64 o) 16 := by
    rw [Offset.add_add, h.rd, h.wr]
    obtain hc : (Region.mk a 320).Contains (a + BitVec.ofNat 64 (20 * j + o)) 16 :=
      Offset.contains_base a (by omega_using [hj, ho]) (by omega_using [hj, ho])
    exact ⟨⟨_, hr, hc⟩, h.fr.read hc (by simpa using hd) (by decide)⟩
  unfold t1Body
  simp only [List.append_assoc]
  rw [WP.block_append_iff]
  have l0 := ld 0 (by decide)
  rw [BitVec.add_zero] at l0
  refine WP.mono (Q := fun t => T1G s₀ a p j 0 t ∧ T1L s₀ a j t) ?_ fun t ⟨ht, l⟩ => ?_
  · refine wp_ldrq (by decide) (by rw [BitVec.add_zero, h.x0]) l0.1 fun s1 u1 => ?_
    refine wp_scalar (is := [.addImm .x .x9 .x0 4]) (by decide) (P := fun t => Only [.x9] s1 t ∧ t.gpr .x9 = s1.gpr .x0 + BitVec.ofNat 64 4)
      (wp_addImm (by decide) fun s2 o2 e2 => wp_nil ⟨o2, e2⟩) fun s2 ⟨o2, e2⟩ v2 => ?_
    refine wp_ldrq (by decide) (by rw [BitVec.add_zero, e2, u1.gpr, h.x0]) (by rw [o2.rd, o2.wr, u1.rd, u1.wr]; exact (ld 4 (by decide)).1)
      fun s3 u3 => wp_nil ?_
    have v (x : VReg) (h0 : x ≠ .v0) (h1 : x ≠ .v1) : s3.v x = s.v x := by rw [u3.other _ h1, v2, u1.other _ h0]
    have m3 : s3.mem = s.mem := by rw [u3.mem, o2.mem, u1.mem]
    have g3 (r : Reg) (hr : r ≠ .x9) : s3.gpr r = s.gpr r := by rw [u3.gpr, o2.gpr r (by simpa using hr), u1.gpr]
    refine ⟨⟨⟨by rw [v _ (by decide) (by decide), h.c.t0], by rw [v _ (by decide) (by decide), h.c.t1],
      by rw [v _ (by decide) (by decide), h.c.t2], by rw [v _ (by decide) (by decide), h.c.t3],
      by rw [v _ (by decide) (by decide)]; exact h.c.fac, by rw [v _ (by decide) (by decide)]; exact h.c.msk⟩,
      m3 ▸ h.fr, m3 ▸ h.out, (g3 _ (by decide)).trans h.x0, (g3 _ (by decide)).trans h.x1, (g3 _ (by decide)).trans h.x11,
      by rw [u3.rd, o2.rd, u1.rd, h.rd], by rw [u3.wr, o2.wr, u1.wr, h.wr]⟩, ?_, ?_⟩
    · rw [u3.other _ (by decide), v2, u1.v, l0.2]
    · rw [u3.v, o2.mem, u1.mem, (ld 4 (by decide)).2]
  rw [WP.block_append_iff]
  refine WP.mono (t1Group_ok hj (g := 0) (by decide) hw ht l
    (by rw [l.v0]; exact congrArg (s₀.mem.read · 16) (BitVec.add_zero _).symm) ht.c.t0) fun t ⟨ht, l⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (t1Group_ok hj (g := 1) (by decide) hw ht l
    (by rw [l.v0]; exact congrArg (s₀.mem.read · 16) (BitVec.add_zero _).symm) ht.c.t1) fun t ⟨ht, l⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (t1Group_ok hj (g := 2) (by decide) hw ht l
    (by rw [l.v0]; exact congrArg (s₀.mem.read · 16) (BitVec.add_zero _).symm) ht.c.t2) fun t ⟨ht, l⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (t1Group_ok hj (g := 3) (by decide) hw ht l l.v1 ht.c.t3) fun t ⟨ht, l⟩ => ?_
  refine WP.mono (MlKem.AArch64.WP.keepV (by decide) (wp_addImm (by decide) fun s1 o1 e1 => wp_addImm (by decide) fun s2 o2 e2 =>
    wp_subImm (by decide) fun s3 o3 e3 => wp_nil (Q := fun u => u.mem = t.mem ∧ u.rd = t.rd ∧ u.wr = t.wr ∧
      u.gpr .x0 = t.gpr .x0 + BitVec.ofNat 64 20 ∧ u.gpr .x1 = t.gpr .x1 + BitVec.ofNat 64 64 ∧ u.gpr .x11 = t.gpr .x11 - 1)
      ⟨by rw [o3.mem, o2.mem, o1.mem], by rw [o3.rd, o2.rd, o1.rd], by rw [o3.wr, o2.wr, o1.wr], by rw [o3.get .x0, o2.get .x0, e1],
        by rw [o3.get .x1, e2, o1.get .x1], by rw [e3, o2.get .x11, o1.get .x11]; rfl⟩)) fun u ⟨⟨m, r, w, x0, x1, x11⟩, v⟩ => ?_
  refine ⟨⟨by rw [v, ht.c.t0], by rw [v, ht.c.t1], by rw [v, ht.c.t2], by rw [v, ht.c.t3], by rw [v]; exact ht.c.fac,
    by rw [v]; exact ht.c.msk⟩, m ▸ ht.fr, fun i hi => m ▸ ht.out i (by omega_using [hi]), ?_, ?_, ?_, r.trans ht.rd, w.trans ht.wr⟩
  · rw [x0, ht.x0, Offset.add_add, Nat.mul_succ]
  · rw [x1, ht.x1, Offset.add_add, Nat.mul_succ]
  · rw [x11, ht.x11]; bv_omega

theorem t1Fac : ∀ e < 4, vword (vectorValue [8192, 2048, 512, 128]) e =
    BitVec.ofNat 32 (2 ^ (13 - 2 * e)) := by decide +kernel

theorem t1_wp {s₀ : State} (hp : unpackT1K.pre s₀) :
    WP isa Impl.MlDsa.AArch64.Pack.unpackT1 s₀ fun s' => unpackT1K.post s₀ s' := by
  obtain ⟨hrd, hwr, hsep⟩ := hp
  unfold Impl.MlDsa.AArch64.Pack.unpackT1
  refine WP.seq ?_
  refine WP.mono (Q := T1G s₀ (s₀.gpr .x0) (s₀.gpr .x1) 0 0) ?_ fun s h => ?_
  · unfold t1Init
    simp only [List.append_assoc]
    rw [WP.block_append_iff]
    refine WP.mono (byteIndices_ok _ _ _) fun s1 ⟨k1, v1⟩ => ?_
    rw [WP.block_append_iff]
    refine WP.mono (byteIndices_ok _ _ _) fun s2 ⟨k2, v2⟩ => ?_
    rw [WP.block_append_iff]
    refine WP.mono (byteIndices_ok _ _ _) fun s3 ⟨k3, v3⟩ => ?_
    rw [WP.block_append_iff]
    refine WP.mono (byteIndices_ok _ _ _) fun s4 ⟨k4, v4⟩ => ?_
    rw [WP.block_append_iff]
    refine WP.mono (vectorConst_ok _ _ _) fun s5 ⟨k5, v5⟩ => ?_
    rw [WP.block_append_iff]
    refine WP.mono (splatConst_ok _ _ _) fun s6 ⟨k6, v6⟩ => ?_
    refine WP.mono (MlKem.AArch64.WP.keepV (by decide) (wp_movz fun s7 o7 e7 =>
      wp_nil (Q := fun u => Only [.x11] s6 u ∧ u.gpr .x11 = 16) ⟨o7, e7⟩))
      fun s7 ⟨⟨o7, e7⟩, v7⟩ => ?_
    have g (r : Reg) (h9 : r ≠ .x9) (h11 : r ≠ .x11) : s7.gpr r = s₀.gpr r := by
      rw [o7.gpr r (by simpa using h11), k6.gpr r h9, k5.gpr r h9, k4.gpr r h9, k3.gpr r h9, k2.gpr r h9, k1.gpr r h9]
    have m : s7.mem = s₀.mem := by rw [o7.mem, k6.mem, k5.mem, k4.mem, k3.mem, k2.mem, k1.mem]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, m ▸ Frame.refl _ _, fun i hi => absurd hi (by omega_using []), ?_, ?_, e7, ?_, ?_⟩
    · rw [v7, k6.vec _ (by decide), k5.vec _ (by decide), k4.vec _ (by decide), k3.vec _ (by decide), k2.vec _ (by decide), v1]
    · rw [v7, k6.vec _ (by decide), k5.vec _ (by decide), k4.vec _ (by decide), k3.vec _ (by decide), v2]
    · rw [v7, k6.vec _ (by decide), k5.vec _ (by decide), k4.vec _ (by decide), v3]
    · rw [v7, k6.vec _ (by decide), k5.vec _ (by decide), v4]
    · rw [v7, k6.vec _ (by decide), v5]; exact t1Fac
    · rw [v7]; exact v6
    · rw [g _ (by decide) (by decide)]; exact (BitVec.add_zero _).symm
    · rw [g _ (by decide) (by decide)]; exact (BitVec.add_zero _).symm
    · rw [o7.rd, k6.rd, k5.rd, k4.rd, k3.rd, k2.rd, k1.rd]
    · rw [o7.wr, k6.wr, k5.wr, k4.wr, k3.wr, k2.wr, k1.wr]
  refine WP.loop (M := isa) (fun l t => ∃ j, j < 16 ∧ l = 16 - j ∧ T1G s₀ (s₀.gpr .x0) (s₀.gpr .x1) j 0 t)
    (fun l t ⟨j, hj, hl, ht⟩ => ?_) 16 s ⟨0, by decide, rfl, h⟩
  refine WP.mono (t1Body_ok hj (by rw [hrd]; exact List.mem_append_left _ (List.mem_singleton_self _))
    (by rw [hwr]; exact List.mem_singleton_self _) hsep ht) fun u hu => ?_
  by_cases he : j + 1 = 16
  · refine .inl ⟨?_, ?_⟩
    · simp only [eval, State.read, Size.bits, BitVec.setWidth_eq, hu.x11, he, Nat.sub_self]; rfl
    · refine polyIs_of_toNat fun i hi => ?_
      rw [hu.out i (by have : i < 256 := hi; omega_using [this, he]), Vector.getElem_map, simpleBitUnpack_get _ _ hi,
        show bitlen t1Max = 10 by decide, ofInt_t1 (Nat.mod_lt _ (by decide))]
  · refine .inr ⟨?_, 16 - (j + 1), by omega_using [hl, hj], j + 1, by omega_using [hj, he], rfl, hu⟩
    simp only [eval, State.read, Size.bits, BitVec.setWidth_eq, hu.x11, Option.some.injEq, bne_iff_ne]
    bv_omega

theorem unpackT1_correct (s : State) (hs : unpackT1K.pre s) :
    ∃ t s', Exec isa Impl.MlDsa.AArch64.Pack.unpackT1 s t s' ∧ abiPreserved s s' ∧ unpackT1K.post s s' := by
  obtain ⟨t, s', he, hb⟩ := t1_wp hs
  exact ⟨t, s', he, abi_of rfl (by lit_decide) he, hb⟩

theorem unpackT1_ct : ConstantTime isa unpackT1K.pre unpackT1K.pub Impl.MlDsa.AArch64.Pack.unpackT1 :=
  VG.Taint.constantTime (A := taint) (Taint.ofRegs [.x0, .x1])
    (fun _ _ _ _ ⟨h0, h1, hsp⟩ => agree_of hsp (by simp [h0, h1])) (by taint_decide)

/-- A state satisfying the precondition. -/
def unpackT1Sat : State where
  gpr r := match r with
    | .x0 => 0x1000 | .x1 => 0x2000 | _ => 0
  sp := 0x10000
  mem _ := 0
  rd := [⟨0x1000, 320⟩]
  wr := [⟨0x2000, 1024⟩]

theorem unpackT1_verified :
    Verified AArch64.target Impl.MlDsa.AArch64.Pack.unpackT1 (unpackT1Contract AArch64.abi) :=
  Verified.of_correct unpackT1_correct unpackT1_ct
    { pre := by sig_implies_pre [unpackT1Contract, unpackT1Sig, unpackT1K, AArch64.abi, AArch64.argRegs]
      post := by sig_implies_post [unpackT1Contract, unpackT1Sig, unpackT1K, AArch64.abi, AArch64.argRegs]
      pub := by sig_implies_pub [unpackT1Contract, unpackT1Sig, unpackT1K, AArch64.abi, AArch64.argRegs]
      sat := by
        refine ⟨unpackT1Sat, ?_⟩
        sig_pre [unpackT1Contract, unpackT1Sig, AArch64.abi, AArch64.argRegs]
        and_intros
        all_goals first
          | rfl
          | exact Region.disjoint_of_sep (by decide)
          | decide }

end VG.Proof.MlDsa.AArch64.Pack
