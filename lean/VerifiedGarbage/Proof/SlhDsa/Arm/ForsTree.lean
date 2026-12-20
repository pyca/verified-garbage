module

-- separate module: the loop of the trees, apart from the whole function so that the parts of FORS's proof build in parallel.

public import VerifiedGarbage.Proof.SlhDsa.Arm.ForsTop
import VerifiedGarbage.Proof.SlhDsa.Lemmas
import VerifiedGarbage.Proof.Framework.Arm.Exec
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Arm.ZeroLoop

/-!
# SLH-DSA on ARMv7: `forsSign`, the trees

`topHeights` whichever `s` (`topH_ok`), tree `t` (`tree_step`: its index to
`r6`, its part of the signature zeroed, its subtrees, its heights above
them, the next tree with Z set after the last), and the trees' loop
(`trees_ok`), with what holds before tree `t` (`TL`: the parts of the
signature and the roots of the trees before it).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.Arm.Fors

open VG VG.Arm VG.Arm.Steps
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.Arm (Layout)
open VG.Proof.SlhDsa.Arm.Blocks
open VG.Proof.SlhDsa.Arm.VerifyBase
open VG.Proof.SlhDsa.Arm.VerifyFors (rB)
open VG.Proof.SlhDsa.X86_64.Fors (node sib acc)

variable {p : Params} {σ : State} {S SG : BitVec 32} {KP : Nat} {pk a16 sk : List Byte}

/-! ## Regions -/

/-- What tree `t` changes. -/
abbrev treeW (p : Params) (S SG : BitVec 32) (t : Nat) : List Region := subW p S SG t ++ topW p S SG t

/-- Root `i`'s slot, in lane 0 of `B`. -/
theorem rB_le (hP : FP p) {i : Nat} (hi : i < p.k) : rB p i + p.n ≤ Layout.laneB 0 + 2208 := by
  have h₁ := Nat.mul_le_mul_right p.n (show i + 1 ≤ p.k by omega_using [hi]); rw [Nat.succ_mul] at h₁
  have h₂ := hP.kb
  simp only [rB]; omega_using [h₁, h₂]

section
variable (hP : FP p) (hE : Entry p σ S SG KP pk a16 sk) {t : Nat} (ht : t < p.k)
include hP hE ht

omit hE in
/-- What tree `t` writes in `scratch` is below `oSigTmp`, and what it writes in
the signature is in tree `t`'s part. -/
theorem treeW_parts : ∀ q ∈ treeW p S SG t, (∃ o l, q = ⟨at' S o, l⟩ ∧ o + l ≤ Layout.oSigTmp ∧
      ((o + l ≤ Layout.laneB 0 + p.n + 32 ∨ Layout.laneB 0 + 2208 ≤ o) ∨ (o = rB p t ∧ l = p.n))) ∨
    ∃ o l, q = ⟨at' SG (t * tsl p + o), l⟩ ∧ o + l ≤ tsl p := by
  have hn := hP.n32
  have hs := hP.pow_s
  have hpas := hP.pow_as
  intro q hq
  simp only [treeW, subW, topW, levelsChanges, List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false] at hq
  rcases hq with (⟨k, hk, rfl⟩ | rfl | rfl | rfl | rfl | rfl) | ((⟨k, hk, rfl⟩ | rfl | rfl | rfl) | rfl | rfl)
  · exact .inl ⟨_, _, rfl, by flay, .inl (.inl (by flay))⟩
  · exact .inl ⟨0, workUsed, by rw [at0], by flay, .inl (.inl (by flay))⟩
  · exact .inl ⟨_, _, rfl, by flay, .inl (.inl (by flay))⟩
  · exact .inl ⟨_, _, rfl, by flay, .inl (.inr (by flay))⟩
  · exact .inl ⟨_, _, rfl, by flay, .inl (.inr (by flay))⟩
  · exact .inr ⟨0, tsl p, by rw [Nat.add_zero], by omega_using []⟩
  · exact .inl ⟨_, _, rfl, by flay, .inl (.inl (by flay))⟩
  · exact .inl ⟨0, workUsed, by rw [at0], by flay, .inl (.inl (by flay))⟩
  · exact .inl ⟨_, _, rfl, by flay, .inl (.inl (by flay))⟩
  · have := Nat.mul_le_mul (show 2 ^ (p.a - sh p.a) + 8 ≤ 520 by omega_using [hpas]) hn
    exact .inl ⟨_, _, rfl, by flay, .inl (.inr (by flay))⟩
  · refine .inr ⟨p.n + sh p.a * p.n, (p.a - sh p.a) * p.n, by rw [Nat.add_assoc], ?_⟩
    have e : sh p.a * p.n + (p.a - sh p.a) * p.n = p.a * p.n := by rw [← Nat.add_mul, Nat.add_sub_cancel' hP.sa]
    simp only [tsl]; rw [Nat.add_mul, Nat.one_mul]; omega_using [e]
  · have := rB_le hP ht
    simp only [rB, Layout.laneB, Layout.oB, Layout.strideB] at this
    exact .inl ⟨_, _, rfl, by flay, .inr ⟨rfl, rfl⟩⟩

/-- A range of another tree's part of the signature is apart from what tree
`t` writes. -/
theorem sig_treeW {i o l : Nat} (hi : i < p.k) (hne : i ≠ t) (hol : o + l ≤ tsl p) :
    ∀ q ∈ treeW p S SG t, Region.Disjoint ⟨at' SG (i * tsl p + o), l⟩ q := by
  have hin := part_in hi hol
  have hsf := hE.sig_fit
  have hT := part_le ht
  have hI := part_le hi
  intro q hq
  rcases treeW_parts hP ht q hq with ⟨o', l', rfl, h, -⟩ | ⟨o', l', rfl, h⟩
  · exact hE.dsig hin h
  · refine Offset.disjoint _ ?_ (by omega_using [hin, hsf]) (by rw [sigLen_eq] at hsf; omega_using [hT, h, hsf])
    rcases Nat.lt_or_ge i t with h' | h'
    · left; have := Nat.mul_le_mul_right (tsl p) (show i + 1 ≤ t by omega_using [h']); rw [Nat.succ_mul] at this
      omega_using [this, hol]
    · right; have := Nat.mul_le_mul_right (tsl p) (show t + 1 ≤ i by omega_using [h', hne]); rw [Nat.succ_mul] at this
      omega_using [this, h]

/-- Another tree's root slot is apart from what tree `t` writes. -/
theorem root_treeW {i : Nat} (hi : i < p.k) (hne : i ≠ t) :
    ∀ q ∈ treeW p S SG t, Region.Disjoint ⟨at' S (rB p i), p.n⟩ q := by
  have hn := hP.n32
  have hri := rB_le hP hi
  have hri' := hri
  simp only [rB, Layout.laneB, Layout.oB, Layout.strideB] at hri'
  intro q hq
  rcases treeW_parts hP ht q hq with ⟨o', l', rfl, h, h'⟩ | ⟨o', l', rfl, h⟩
  · simp only [rB, Layout.laneB, Layout.oB, Layout.strideB] at h'
    rw [Wots4.oSigTmp_eq] at h
    refine disj_scr S ?_ (by flay) (by omega_using [h])
    rcases h' with (h' | h') | ⟨rfl, rfl⟩
    · right; flay
    · left; flay
    · rcases Nat.lt_or_ge i t with h₁ | h₁
      · left; have := Nat.mul_le_mul_right p.n (show i + 1 ≤ t by omega_using [h₁]); rw [Nat.succ_mul] at this
        flay
      · right; have := Nat.mul_le_mul_right p.n (show t + 1 ≤ i by omega_using [h₁, hne]); rw [Nat.succ_mul] at this
        flay
  · exact (hE.dsig (part_in ht h) (by flay)).symm

/-- The private key value part and the path's nodes below `s` of tree `t`
are apart from what its heights above the subtrees write. -/
theorem low_topW {o l : Nat} (h : o + l ≤ p.n + sh p.a * p.n) :
    ∀ q ∈ topW p S SG t, Region.Disjoint ⟨at' SG (t * tsl p + o), l⟩ q := by
  have hps := part_s hP ht
  have hsf := hE.sig_fit
  intro q hq
  have hn := hP.n32
  have hpas := hP.pow_as
  have hin : t * tsl p + o + l ≤ p.forsSigLen := by omega_using [hps, h]
  simp only [topW, levelsChanges, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil,
    or_false] at hq
  rcases hq with (⟨k, hk, rfl⟩ | rfl | rfl | rfl) | rfl | rfl
  · exact hE.dsig hin (by flay)
  · rw [← at0]; exact hE.dsig hin (by flay)
  · exact hE.dsig hin (by flay)
  · have := Nat.mul_le_mul (show 2 ^ (p.a - sh p.a) + 8 ≤ 520 by omega_using [hpas]) hn
    exact hE.dsig hin (by flay)
  · have e : sh p.a * p.n + (p.a - sh p.a) * p.n = p.a * p.n := by rw [← Nat.add_mul, Nat.add_sub_cancel' hP.sa]
    have hp2 := part_in (p := p) (o := p.n + sh p.a * p.n) (l := (p.a - sh p.a) * p.n) ht (by
      simp only [tsl]; rw [Nat.add_mul, Nat.one_mul]; omega_using [e])
    exact Offset.disjoint _ (.inl (by omega_using [h])) (by omega_using [hin, hsf]) (by omega_using [hp2, hsf])
  · have := rB_le hP ht
    simp only [rB, Layout.laneB, Layout.oB, Layout.strideB] at this
    exact hE.dsig hin (by flay)

end


/-! ## The heights above the subtrees, whichever `s` -/

/-- After the heights above the subtrees of tree `t`, from `x`. -/
structure TopP (hE : Entry p σ S SG KP pk a16 sk) (t : Nat) (x z : State) : Prop where
  tr : TR hE t z
  regs : ∀ g ∈ trRegs, z.gpr g = x.gpr g
  root : bytesAt z.mem (at' S (rB p t)) p.n = node p sk pk a16 KP t p.a
  top : ∀ r, sh p.a ≤ r → r < p.a → bytesAt z.mem (authR p SG t r).base p.n =
    node p sk pk a16 KP (t * 2 ^ (p.a - r) + sib (ixOf σ S p t) r) r
  frame : Frame (topW p S SG t) x.mem z.mem

theorem topH_ok (hP : FP p) (hE : Entry p σ S SG KP pk a16 sk) (T : Thash4Impl p.family p.n) (t4name ln : String)
    {t : Nat} (ht : t < p.k) {x₀ x : State} (hI : SI hE t (2 ^ (p.a - sh p.a)) x₀ x) :
    WP isa (Impl.SlhDsa.Arm.Fors.topHeights ⟨p.n, p.len⟩ p.a t4name ln T.code) x (TopP hE t x) := by
  have hn := hP.n32
  have hx : TR hE t x := ⟨hI.base, hI.r6, hI.r7, hI.r8, hI.r11⟩
  have rframe : ∀ {z z' : State}, Frame [⟨at' S (rB p t), p.n⟩] z.mem z'.mem → Frame (topW p S SG t) z.mem z'.mem :=
    fun hf => hf.mono fun r hr => by
      rw [List.mem_singleton.mp hr]; exact List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have rsig : ∀ {z z' : State} {o l : Nat}, Frame [⟨at' S (rB p t), p.n⟩] z.mem z'.mem → o + l ≤ p.forsSigLen →
      bytesAt z'.mem (at' SG o) l = bytesAt z.mem (at' SG o) l := fun hf h => by
    have := rB_le hP ht
    simp only [rB, Layout.laneB, Layout.oB, Layout.strideB] at this
    exact bytesAt_frame hf (fun r hr => by rw [List.mem_singleton.mp hr]; exact hE.dsig h (by flay))
      (by have := hP.sigLen; omega_using [h, this])
  unfold Impl.SlhDsa.Arm.Fors.topHeights Impl.SlhDsa.Arm.Fors.rootOff
  by_cases hsa : sh p.a < p.a
  · rw [ite_eq_left hsa, ite_eq_left hsa]
    refine WP.seq (WP.seq (WP.mono (topA_ok hP hE ht hx) fun y ha => WP.mono (topC_ok hP hE T t4name ln ht hsa ha
      hI.roots) fun z hc => ?_))
    refine WP.mono (topR_ok hP hE ht (.inl rfl) hc.tr) fun z' ⟨tr', g', r', f'⟩ => ⟨tr',
      fun g hg => by rw [g' g hg, hc.regs g hg], by rw [r', hc.root], fun r h₁ h₂ => ?_,
      hc.frame.trans (rframe f')⟩
    have hin := auth_in ht h₂
    rw [rsig f' hin]
    obtain ⟨r', rfl⟩ : ∃ r', r = sh p.a + r' := ⟨r - sh p.a, by omega_using [h₁]⟩
    rw [hc.auth r' (by omega_using [h₂]), hI.top _ h₁ h₂]
    exact X86_64.Fors.xorB_zero_left (forsNode_length hn _ _ _ _ _)
  · rw [ite_eq_right hsa, ite_eq_right hsa]
    have hs : sh p.a = p.a := by have := hP.sa; omega_using [this, hsa]
    refine WP.seq (WP.block_nil (WP.mono (topR_ok hP hE ht (.inr rfl) hx) fun z' ⟨tr', g', r', f'⟩ => ⟨tr', g', ?_,
      fun r h₁ h₂ => absurd h₂ (by omega_using [h₁, hs]), rframe f'⟩))
    have := hI.roots 0 (Nat.two_pow_pos _)
    rw [Nat.zero_mul, Nat.add_zero, Nat.add_zero, hs, Nat.sub_self, Nat.pow_zero, Nat.mul_one] at this
    rw [r', this]


/-! ## A tree -/

/-- Before tree `t`: the parts of the signature and the roots of the trees
before it. -/
structure TL (hE : Entry p σ S SG KP pk a16 sk) (t : Nat) (u : State) : Prop where
  base : Base hE u
  r7 : u.gpr .r7 = BitVec.ofNat 32 t
  r8 : u.gpr .r8 = SG + BitVec.ofNat 32 (t * tsl p)
  r11 : u.gpr .r11 = BitVec.ofNat 32 (t * 2 ^ p.a)
  skp : ∀ i < t, bytesAt u.mem (at' SG (i * tsl p)) p.n = skv p sk pk a16 KP (i * 2 ^ p.a + ixOf σ S p i)
  auth : ∀ i < t, ∀ r < p.a, bytesAt u.mem (authR p SG i r).base p.n =
    node p sk pk a16 KP (i * 2 ^ (p.a - r) + sib (ixOf σ S p i) r) r
  roots : ∀ i < t, bytesAt u.mem (at' S (rB p i)) p.n = node p sk pk a16 KP i p.a

/-- `n` zero bytes. -/
theorem bytesAt_zeros {m : Mem} {a : Addr} {n : Nat} (h : ∀ q < n, m (a + BitVec.ofNat 64 q) = 0) :
    bytesAt m a n = toByte 0 n := by
  refine Levels.bytesAt_eq (by rw [Proof.SlhDsa.toByte_length]) fun q hq => ?_
  rw [h q hq, Proof.SlhDsa.toByte_zero, List.getD_eq_getElem?_getD, List.getElem?_replicate_of_lt hq]
  rfl

/-- Tree `t`'s index, its part of the signature zeroed, the first subtree. -/
theorem tree0_ok (hP : FP p) (hE : Entry p σ S SG KP pk a16 sk) {t : Nat} (ht : t < p.k) {u : State}
    (hl : TL hE t u) :
    WP isa (.seq (.block ([.dp .add .r0 .r4 (.shifted .r7 .lsl 2), .ldr .r6 .r0 Layout.oFidx,
      Impl.SlhDsa.Arm.mov .r0 .r8] : List Instr))
      (.seq (Impl.Words.Arm.zeroLoop .r12 .r0 .r1 (p.n / 4) (p.a + 1)) (.block ([.mov .r9 (.imm 0)] : List Instr)))) u
      (fun x => SI hE t 0 x x ∧ (∀ g ∈ [Reg.r7, .r8, .r11], x.gpr g = u.gpr g) ∧
        Frame [⟨at' SG (t * tsl p), tsl p⟩] u.mem x.mem) := by
  have hn := hP.n32
  have hk := hP.k33
  have hf := hE.scr_fit
  have hsf := hE.sig_fit
  have hw : 4 * ((p.a + 1) * p.n / 4) = tsl p :=
    Nat.mul_div_cancel' (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero hP.vp.n4) (Nat.dvd_mul_left _ _))
  have hT := part_le ht
  have htl := hP.tsl_le
  have hpos : 0 < tsl p := Nat.mul_pos (by omega_using []) (by have := hP.n16; omega_using [this])
  have hw4 : 4 * (p.n / 4 * (p.a + 1)) = tsl p := by
    simp only [tsl]; rw [← Nat.mul_assoc, hP.n4, Nat.mul_comm]
  refine WP.seq ?_
  refine wp_dp (op := .add) (eval_lsl (by decide)) fun x₁ v₁ => ?_
  have e0 : x₁.gpr .r0 = S + BitVec.ofNat 32 (4 * t) := by
    rw [v₁.gpr]; simp only [dpAp]
    rw [hl.base.r4, hl.r7, shl_val, Wots4.toNat_small (a := t) (by omega_using [ht, hk])]
    rw [Nat.mul_comm]
  refine wp_ldr' (by flay) (by rw [e0, hE.scr_toNat (by omega_using [ht, hk])]; flay)
    (by rw [e0, hE.scr_at (by flay)]; exact in_scr' (by rw [v₁.wr, hl.base.wr]; exact hE.scr_mem rfl) (by flay))
    fun x₂ v₂ => ?_
  have hb₂ := (hl.base.upd v₁ (by decide) (by decide)).upd v₂ (by decide) (by decide)
  have e6 : x₂.gpr .r6 = BitVec.ofNat 32 (ixOf σ S p t) := by
    rw [v₂.gpr, e0, hE.scr_at (by flay), v₁.mem, Nat.add_comm (4 * t), ← hl.base.fidx t ht]
    rfl
  have e8 : x₂.gpr .r8 = SG + BitVec.ofNat 32 (t * tsl p) := by
    rw [v₂.other _ (by decide), v₁.other _ (by decide), hl.r8]
  have a8 : at' (x₂.gpr .r8) 0 = at' SG (t * tsl p) := by
    rw [e8, hE.sig_at (by rw [sigLen_eq]; omega_using [hT, hpos]), Nat.add_zero]
  have t8 : (x₂.gpr .r8).toNat = SG.toNat + t * tsl p := by
    rw [e8, hE.sig_toNat (by rw [sigLen_eq]; omega_using [hT, hpos])]
  have hsf' := hsf
  rw [sigLen_eq] at hsf'
  refine wp_movr fun x₂' v₂' => WP.block_nil ?_
  have e0' : State.addr (x₂'.gpr .r0) = at' SG (t * tsl p) := by rw [v₂'.gpr, ← a8, at0]
  have hb₂' := hb₂.upd v₂' (by decide) (by decide)
  have hnw : p.n / 4 = 4 ∨ p.n / 4 = 8 := by rcases hP.vp.n with e | e <;> rw [e] <;> decide
  have ha1 : p.a + 1 = 13 ∨ p.a + 1 = 7 ∨ p.a + 1 = 15 := by rcases hP.vp.ah with e | e | e <;> rw [e] <;> decide
  refine WP.seq (WP.mono (VG.Arm.ZeroLoop.zeroLoop_ok (s := x₂') (z := .r12) (p := .r0) (c := .r1) (w := p.n / 4)
    (n := p.a + 1) (by decide) (by decide) (by decide) (by omega) (by omega)
    (by rcases hnw with e | e <;> rw [e] <;> decide) (by omega)
    (by rcases ha1 with e | e | e <;> rw [e] <;> decide)
    (by rw [v₂'.gpr, hw4, t8]; omega_using [hT, hsf'])
    fun j hj => by
      rw [e0', v₂'.wr]
      exact inRegions_off (hE.inSig hb₂.wr (by rw [sigLen_eq]; omega_using [hT]) hpos) (by rw [← hw4]; omega))
    fun x₃ ⟨_, ku, rdu, wru, spu, _, fu, zu⟩ => ?_)
  rw [e0', hw4] at fu
  rw [e0'] at zu
  have hb₃ := hb₂'.mono hP rdu wru spu (ku _ (by decide) (by decide) (by decide))
    (ku _ (by decide) (by decide) (by decide)) fu fun r hr => by
      rw [List.mem_singleton.mp hr]; exact wok_sig hE (by rw [sigLen_eq]; omega_using [hT])
  refine wp_mov (eval_imm (by decide)) fun x₄ v₄ => WP.block_nil ?_
  have hb₄ := hb₃.upd v₄ (by decide) (by decide)
  have g4 : ∀ g, g ≠ .r0 → g ≠ .r1 → g ≠ .r6 → g ≠ .r9 → g ≠ .r12 → x₄.gpr g = u.gpr g := fun g h0 h1' h6 h9 h12 => by
    rw [v₄.other _ h9, ku _ h12 h0 (by rintro rfl; exact absurd rfl h1'), v₂'.other _ h0, v₂.other _ h6,
      v₁.other _ h0]
  have m4 : x₄.mem = x₃.mem := v₄.mem
  have z : ∀ q < tsl p, x₄.mem (at' SG (t * tsl p) + BitVec.ofNat 64 q) = 0 := fun q hq => by
    rw [m4]; exact bytes_of_words zu (by rw [hw4]; exact hq)
  have zr : ∀ {o : Nat}, o + p.n ≤ tsl p → bytesAt x₄.mem (at' SG (t * tsl p + o)) p.n = toByte 0 p.n := fun ho =>
    bytesAt_zeros fun q hq => by rw [at'_add, ofNat_add']; exact z _ (by omega_using [ho, hq])
  have hra : ∀ r < p.a, p.n + r * p.n + p.n ≤ tsl p := fun r hr => by
    have := Nat.mul_le_mul_right p.n (show r + 1 ≤ p.a by omega_using [hr])
    simp only [tsl]; rw [Nat.succ_mul] at this; rw [Nat.add_mul, Nat.one_mul]; omega_using [this]
  refine ⟨⟨hb₄, by rw [v₄.other _ (by decide), ku _ (by decide) (by decide) (by decide), v₂'.other _ (by decide), e6],
    by rw [g4 _ (by decide) (by decide) (by decide) (by decide) (by decide), hl.r7], by rw [g4 _ (by decide) (by decide)
      (by decide) (by decide) (by decide), hl.r8], by rw [v₄.gpr, Nat.zero_mul]; rfl, by rw [g4 _ (by decide) (by decide)
      (by decide) (by decide) (by decide), hl.r11], fun q hq => ?_, fun r hr => ?_, fun r _ h₂ => ?_,
    fun _ h => absurd h (Nat.not_lt_zero _), Frame.refl _ _⟩, fun g hg => g4 g (by revert hg; revert g; decide)
      (by revert hg; revert g; decide) (by revert hg; revert g; decide) (by revert hg; revert g; decide)
      (by revert hg; revert g; decide), ?_⟩
  · rw [Nat.zero_mul, ite_eq_right (Nat.not_lt_zero _)]
    exact z q (by simp only [tsl]; rw [Nat.add_mul, Nat.one_mul]; omega_using [hq])
  · rw [X86_64.Fors.acc_zero]
    have := zr (hra r (by have := hP.sa; omega_using [hr, this]))
    rwa [← Nat.add_assoc] at this
  · have := zr (hra r h₂)
    rwa [← Nat.add_assoc] at this
  · have : x₂'.mem = u.mem := by rw [v₂'.mem, v₂.mem, v₁.mem]
    rw [m4, ← this]; exact fu


/-- The next tree's counters, and Z set after the last. -/
theorem treeEnd_ok (hP : FP p) (hE : Entry p σ S SG KP pk a16 sk) {t : Nat} (ht : t < p.k) {z : State}
    (hz : TR hE t z) :
    WP isa (.block (Impl.SlhDsa.Arm.addI .r8 ((p.a + 1) * p.n) .r0 ++ Impl.SlhDsa.Arm.addI .r11 (2 ^ p.a) .r0 ++
      ([.dp .add .r7 .r7 (.imm 1), .cmp .r7 (.imm (BitVec.ofNat 32 p.k))] : List Instr))) z (fun u => Base hE u ∧ u.mem = z.mem ∧
      u.gpr .r7 = BitVec.ofNat 32 (t + 1) ∧ u.gpr .r8 = SG + BitVec.ofNat 32 ((t + 1) * tsl p) ∧
      u.gpr .r11 = BitVec.ofNat 32 ((t + 1) * 2 ^ p.a) ∧ u.z = decide (t + 1 = p.k)) := by
  have hk := hP.k33
  rw [List.append_assoc]
  refine addI_ok (by decide) fun z₁ u₁ => addI_ok (by decide) fun z₂ u₂ => ?_
  refine wp_dp (op := .add) (eval_imm (by decide)) fun z₃ u₃ => wp_cmp (eval_imm (Wots4.enc_small (by omega_using [hk])))
    fun z₄ g₄ f₄ => WP.block_nil ?_
  have e7 : z₃.gpr .r7 = BitVec.ofNat 32 (t + 1) := by
    rw [u₃.gpr]; simp only [dpAp]
    rw [u₂.other _ (by decide) (by decide), u₁.other _ (by decide) (by decide), hz.r7,
      show (1 : BitVec 32) = BitVec.ofNat 32 1 from rfl, ← BitVec.ofNat_add]
  refine ⟨((hz.base.same u₁.keep.rd u₁.keep.wr u₁.keep.sp u₁.mem (u₁.other _ (by decide) (by decide))
      (u₁.other _ (by decide) (by decide))).same u₂.keep.rd u₂.keep.wr u₂.keep.sp u₂.mem
      (u₂.other _ (by decide) (by decide)) (u₂.other _ (by decide) (by decide))).upd u₃ (by decide) (by decide)
      |>.same f₄.rd f₄.wr f₄.sp f₄.mem (by rw [g₄]) (by rw [g₄]),
    by rw [f₄.mem, u₃.mem, u₂.mem, u₁.mem], by rw [g₄, e7], ?_, ?_, ?_⟩
  · rw [g₄, u₃.other _ (by decide), u₂.other _ (by decide) (by decide), u₁.gpr, hz.r8, BitVec.add_assoc,
      ← BitVec.ofNat_add, show t * tsl p + (p.a + 1) * p.n = (t + 1) * tsl p from (Nat.succ_mul t (tsl p)).symm]
  · rw [g₄, u₃.other _ (by decide), u₂.gpr, u₁.other _ (by decide) (by decide), hz.r11, ← BitVec.ofNat_add,
      Nat.succ_mul]
  · rw [f₄.z, e7, Levels.z_sub (by omega_using [ht, hk]) (by omega_using [hk])]

/-- Tree `t`. -/
theorem tree_step (hP : FP p) (hE : Entry p σ S SG KP pk a16 sk) (T : Thash4Impl p.family p.n) (t4name ln : String)
    {t : Nat} (ht : t < p.k) {u : State} (hl : TL hE t u) :
    WP isa (Impl.SlhDsa.Arm.Fors.treeBody ⟨p.n, p.len⟩ p.a p.k t4name ln T.code) u
      (fun u' => TL hE (t + 1) u' ∧ u'.z = decide (t + 1 = p.k)) := by
  have hn := hP.n32
  have hsa := hP.sa
  unfold Impl.SlhDsa.Arm.Fors.treeBody
  refine WP.seq (WP.mono (tree0_ok hP hE ht hl) fun x ⟨hI0, g0, f0⟩ => ?_)
  refine WP.seq (WP.mono (subs_ok hP hE T t4name ln ht hI0) fun x₂ hI₂ => ?_)
  refine WP.seq (WP.mono (topH_ok hP hE T t4name ln ht hI₂) fun z hz => ?_)
  have Fall : Frame (treeW p S SG t) u.mem z.mem :=
    ((f0.sub fun r hr => ⟨r, by rw [List.mem_singleton.mp hr]; simp, fun _ h => h⟩).trans
      (hI₂.frame.mono fun r hr => List.mem_append_left _ hr)).trans (hz.frame.mono fun r hr => List.mem_append_right _ hr)
  have hI := VerifyFors.ix_lt p σ.mem S t
  have hra : ∀ r < p.a, p.n + r * p.n + p.n ≤ tsl p := fun r hr => by
    have := Nat.mul_le_mul_right p.n (show r + 1 ≤ p.a by omega_using [hr])
    simp only [tsl]; rw [Nat.succ_mul] at this; rw [Nat.add_mul, Nat.one_mul]; omega_using [this]
  have hnt : p.n ≤ tsl p := by simp only [tsl]; rw [Nat.add_mul, Nat.one_mul]; omega_using []
  refine WP.mono (treeEnd_ok hP hE ht hz.tr) fun u' ⟨hb', m', r7', r8', r11', z'⟩ => ⟨⟨hb', r7', r8', r11', ?_, ?_, ?_⟩, z'⟩
  · intro i hi
    rw [m']
    by_cases e : i = t
    · subst e
      have hlen : (skv p sk pk a16 KP (i * 2 ^ p.a + ixOf σ S p i)).length = p.n := by
        rw [skv, forsSkGen]; exact Proof.SlhDsa.prf_length hn _ _ _
      have hd := low_topW hP hE ht (o := 0) (l := p.n) (by omega_using [])
      rw [Nat.add_zero] at hd
      rw [bytesAt_frame hz.frame hd (by omega_using [hn])]
      refine Levels.bytesAt_eq hlen fun q hq => ?_
      rw [hI₂.skp q hq, ← pow_split p hsa, ite_eq_left hI]
    · have hd := sig_treeW hP hE ht (o := 0) (l := p.n) (by omega_using [hi, e, ht]) e (by omega_using [hnt])
      rw [Nat.add_zero] at hd
      rw [bytesAt_frame Fall hd (by omega_using [hn])]
      exact hl.skp i (by omega_using [hi, e])
  · intro i hi r hr
    rw [m']
    show bytesAt z.mem (at' SG (i * tsl p + p.n + r * p.n)) p.n = _
    by_cases e : i = t
    · subst e
      by_cases hrs : r < sh p.a
      · have hrn : r * p.n + p.n ≤ sh p.a * p.n := by
          have := Nat.mul_le_mul_right p.n (show r + 1 ≤ sh p.a by omega_using [hrs]); rwa [Nat.succ_mul] at this
        have hd := low_topW hP hE ht (o := p.n + r * p.n) (l := p.n) (by omega_using [hrn])
        rw [← Nat.add_assoc] at hd
        rw [bytesAt_frame hz.frame hd (by omega_using [hn])]
        exact (hI₂.auth r hrs).trans (X86_64.Fors.acc_all p sk pk a16 KP hI hsa hrs)
      · exact hz.top r (by omega_using [hrs]) hr
    · have hd := sig_treeW hP hE ht (o := p.n + r * p.n) (l := p.n) (by omega_using [hi, e, ht]) e (by
        have := hra r hr; omega_using [this])
      rw [← Nat.add_assoc] at hd
      rw [bytesAt_frame Fall hd (by omega_using [hn])]
      exact hl.auth i (by omega_using [hi, e]) r hr
  · intro i hi
    rw [m']
    by_cases e : i = t
    · subst e; exact hz.root
    · rw [bytesAt_frame Fall (root_treeW hP hE ht (by omega_using [hi, e, ht]) e) (by omega_using [hn])]
      exact hl.roots i (by omega_using [hi, e])

/-- The trees. -/
theorem trees_ok (hP : FP p) (hE : Entry p σ S SG KP pk a16 sk) (T : Thash4Impl p.family p.n) (t4name ln : String)
    {u : State} (h0 : TL hE 0 u) :
    WP isa (.loop (Impl.SlhDsa.Arm.Fors.treeBody ⟨p.n, p.len⟩ p.a p.k t4name ln T.code) .ne) u (TL hE p.k) := by
  have hk1 := hP.vp.k1
  refine wpLoop (I := fun m u => ∃ t, t + m = p.k ∧ 0 < m ∧ TL hE t u)
    (fun m => !decide (m = 1)) (fun m => m - 1) (fun m u ⟨t, htm, hm, hl⟩ => ?_) p.k
    ⟨0, by omega_using [], by omega_using [hk1], h0⟩
  refine WP.mono (tree_step hP hE T t4name ln (by omega_using [htm, hm]) hl) fun u' ⟨hl', hz⟩ => ⟨?_, ?_, ?_⟩
  · rw [eval_ne, hz]
    by_cases e : m = 1
    · rw [decide_eq_true (by omega_using [e, htm]), decide_eq_true e]
    · rw [decide_eq_false (by omega_using [e, htm]), decide_eq_false e]
  · intro hc
    have e : m = 1 := by simpa using hc
    rw [show p.k = t + 1 by omega_using [e, htm]]; exact hl'
  · intro hc
    have e : m ≠ 1 := by simpa using hc
    exact ⟨by omega_using [e, hm], t + 1, by omega_using [e, hm, htm], by omega_using [e, hm], hl'⟩

end VG.Proof.SlhDsa.Arm.Fors
