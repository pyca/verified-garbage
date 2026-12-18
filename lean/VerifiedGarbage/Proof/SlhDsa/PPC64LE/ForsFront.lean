module

-- separate module: the indices block and `pkFors`, which forsSign and forsPk share

public import VerifiedGarbage.Proof.SlhDsa.PPC64LE.TreeBase
public import VerifiedGarbage.Impl.SlhDsa.PPC64LE.Fors
public import VerifiedGarbage.Proof.SlhDsa.PPC64LE.TopShared
public import VerifiedGarbage.Proof.SlhDsa.PPC64LE.WotsBase
import VerifiedGarbage.Proof.Framework.PPC64LE.Exec
import VerifiedGarbage.Proof.Framework.Omega

/-!
# SLH-DSA on PPC64LE: FORS's indices, and `T_k` of the roots

As AArch64's (`Proof/SlhDsa/AArch64/ForsFront.lean`): `index a t`
(`Impl/SlhDsa/PPC64LE/Fors.lean`): index `t` of `base_2b(md, a, k)`, from
the three bytes of the digest from byte `⌊t·a / 8⌋` (`r19 = S`), to
`oFidx + 8t` (`index_ok`); the block of all `k` of them (`indices_ok`); and
`pkFors`, `T_k` of the roots in lane 0 of the lanes `B` to `oMsg`
(`pk_ok`), which `forsSign` and `forsPk` share. The value of an index is
`ixv`, which `Proof/SlhDsa/ForsSpec.lean`'s `index_eq` relates to `base_2b`.

What a block changes is stated with `Keep` (the registers it may change,
and the memory), which composes along a block (`Keep.trans`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.PPC64LE.Fors

open VG VG.PPC64LE
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.PPC64LE (Layout)
open VG.Proof.SlhDsa.PPC64LE.TreeBase
open VG.Proof.X25519.PPC64LE (Upd Mupd Rest wp_li wp_addi wp_lsl wp_lsr wp_and wp_lbz)
open VG.Proof.SlhDsa.PPC64LE.Blocks (wp_std wp_or FieldPost setField_ok setFieldR_ok CopyPost)

/-! ## What a block keeps -/

/-- `s'` is `s` but for the registers `rs` and the memory. -/
structure Keep (rs : List Reg) (s s' : State) : Prop where
  gpr : ∀ r, r ∉ rs → s'.gpr r = s.gpr r
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr
  sp : s'.sp = s.sp

namespace Keep

theorem refl (rs : List Reg) (s : State) : Keep rs s s := ⟨fun _ _ => rfl, rfl, rfl, rfl⟩

theorem trans {rs rs' : List Reg} {s₁ s₂ s₃ : State} (h₁ : Keep rs s₁ s₂) (h₂ : Keep rs' s₂ s₃) :
    Keep (rs ++ rs') s₁ s₃ :=
  ⟨fun r hr => by
    rw [List.mem_append, not_or] at hr
    rw [h₂.gpr r hr.2, h₁.gpr r hr.1],
   h₂.rd.trans h₁.rd, h₂.wr.trans h₁.wr, h₂.sp.trans h₁.sp⟩

theorem mono {rs rs' : List Reg} {s s' : State} (h : Keep rs s s')
    (hs : ∀ r ∈ rs, r ∈ rs' := by decide) : Keep rs' s s' :=
  ⟨fun r hr => h.gpr r fun h' => hr (hs r h'), h.rd, h.wr, h.sp⟩

/-- A register not in `rs` is kept. -/
theorem get {rs : List Reg} {s s' : State} (h : Keep rs s s') (r : Reg) (hr : r ∉ rs := by decide) :
    s'.gpr r = s.gpr r := h.gpr r hr

theorem ofRest {rs : List Reg} {s s' : State} (h : Rest rs s s') : Keep rs s s' := ⟨h.gpr, h.rd, h.wr, h.sp⟩

theorem ofOnly {rs : List Reg} {s s' : State} (h : Only rs s s') : Keep rs s s' := ⟨h.gpr, h.rd, h.wr, h.sp⟩

theorem ofField {s s' : State} {a : Addr} {v : Nat} (h : FieldPost s s' a v) : Keep [.r9] s s' :=
  ⟨fun r hr => h.gpr r (by simpa using hr), h.rd, h.wr, h.sp⟩

end Keep

theorem upK {s s' : State} {d : Reg} {x : BitVec 64} (h : Upd s s' d x) : Keep [d] s s' :=
  ⟨fun r hr => h.other r (by simpa using hr), h.rd, h.wr, h.sp⟩

theorem muK {s s' : State} {m : Mem} (h : Mupd s s' m) : Keep [] s s' :=
  ⟨fun r _ => by rw [h.gpr], h.rd, h.wr, h.sp⟩

theorem addr_add (p : Addr) (a b : Nat) : p + BitVec.ofNat 64 a + BitVec.ofNat 64 b = p + BitVec.ofNat 64 (a + b) :=
  Blocks.ofNat_add' p a b

theorem notin_of {r : Reg} {L l : List Reg} (hr : r ∉ L) (hl : ∀ x ∈ l, x ∈ L := by decide) : r ∉ l :=
  fun h => hr (hl r h)

section
variable {is : List Instr} {s : State} {Q : State → Prop}

/-- `copyWords t d₂ sr d₁ w`, then `is`: only `r7` changes. -/
theorem copyW {t sr : Reg} {d₁ d₂ w : Nat} (ht : t ≠ .r7 ∧ t ≠ .r0) (hs : sr ≠ .r7 ∧ sr ≠ .r0)
    (hd₁ : d₁ % 8 = 0) (hd₂ : d₂ % 8 = 0) (hf₁ : d₁ + 8 * w ≤ 32768) (hf₂ : d₂ + 8 * w ≤ 32768)
    (hsrc : InRegions (s.rd ++ s.wr) (s.gpr sr + BitVec.ofNat 64 d₁) (8 * w))
    (hdst : InRegions s.wr (s.gpr t + BitVec.ofNat 64 d₂) (8 * w))
    (hdis : Region.Disjoint ⟨s.gpr t + BitVec.ofNat 64 d₂, 8 * w⟩ ⟨s.gpr sr + BitVec.ofNat 64 d₁, 8 * w⟩)
    (k : ∀ s', Keep [.r7] s s' → Frame [⟨s.gpr t + BitVec.ofNat 64 d₂, 8 * w⟩] s.mem s'.mem →
      bytesAt s'.mem (s.gpr t + BitVec.ofNat 64 d₂) (8 * w) = bytesAt s.mem (s.gpr sr + BitVec.ofNat 64 d₁) (8 * w) →
      WP isa (.block is) s' Q) :
    WP isa (.block (Impl.SlhDsa.PPC64LE.copyWords t d₂ sr d₁ w ++ is)) s Q :=
  WP.block_append (WP.mono (Blocks.copyWords_ok ht hs hd₁ hd₂ hsrc hdst hdis hf₁ hf₂) fun s' c =>
    k s' ⟨fun r hr => c.gpr r (by simpa using hr), c.rd, c.wr, c.sp⟩ c.frame (Blocks.bytesAt_ext c.bytes))

end

/-! ## The indices -/

/-- Three bytes, most significant first, shifted and masked. -/
theorem idx_val (x₀ x₁ x₂ : Byte) {sh a : Nat} (ha : a ≤ 14) :
    ((((BitVec.ofNat 64 x₀.toNat <<< 16) ||| (BitVec.ofNat 64 x₁.toNat <<< 8)) ||| BitVec.ofNat 64 x₂.toNat) >>> sh) &&&
        BitVec.ofNat 64 (2 ^ a - 1) =
      BitVec.ofNat 64 ((x₀.toNat * 65536 + x₁.toNat * 256 + x₂.toNat) / 2 ^ sh % 2 ^ a) := by
  have h₀ := x₀.isLt
  have h₁ := x₁.isLt
  have h₂ := x₂.isLt
  have hm : 2 ^ a - 1 < 2 ^ 16 := by
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) ha; omega
  apply BitVec.eq_of_toNat_eq
  have e : (x₀.toNat <<< 16 ||| x₁.toNat <<< 8) ||| x₂.toNat = x₀.toNat * 65536 + x₁.toNat * 256 + x₂.toNat := by
    rw [show 16 = 8 + 8 from rfl, Nat.shiftLeft_add, ← Nat.shiftLeft_or_distrib, ← Nat.shiftLeft_add_eq_or_of_lt h₁,
      ← Nat.shiftLeft_add_eq_or_of_lt h₂, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
    omega
  have b₀ : x₀.toNat <<< 16 < 2 ^ 64 := by rw [Nat.shiftLeft_eq]; omega
  have b₁ : x₁.toNat <<< 8 < 2 ^ 64 := by rw [Nat.shiftLeft_eq]; omega
  simp only [BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_or, BitVec.toNat_shiftLeft,
    BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show x₀.toNat < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show x₁.toNat < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show x₂.toNat < 2 ^ 64 by omega), Nat.mod_eq_of_lt b₀, Nat.mod_eq_of_lt b₁, e,
    Nat.mod_eq_of_lt (show 2 ^ a - 1 < 2 ^ 64 by omega), Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_eq_of_lt (show (x₀.toNat * 65536 + x₁.toNat * 256 + x₂.toNat) / 2 ^ sh % 2 ^ a < 2 ^ 64 by
      have := Nat.mod_lt ((x₀.toNat * 65536 + x₁.toNat * 256 + x₂.toNat) / 2 ^ sh) (Nat.two_pow_pos a)
      have : 2 ^ a ≤ 2 ^ 14 := Nat.pow_le_pow_right (by decide) ha
      omega)]

/-- The value of index `t` from the digest's bytes in `m`. -/
abbrev ixv (m : Mem) (S : Addr) (a t : Nat) : Nat :=
  ((m (at' S (Layout.oDigest + t * a / 8))).toNat * 65536 + (m (at' S (Layout.oDigest + t * a / 8 + 1))).toNat * 256 +
    (m (at' S (Layout.oDigest + t * a / 8 + 2))).toNat) / 2 ^ (24 - t * a % 8 - a) % 2 ^ a

/-- Index `t`: its value to `oFidx + 8t`; only `r9` and `r10` change. -/
theorem index_ok {S : Addr} {a t : Nat} {u : State} (ha : a ≤ 14) (ht : t * a / 8 + 3 ≤ 64) (ht' : t < 40)
    (h19 : u.gpr .r19 = S) (hw : (⟨S, 65536⟩ : Region) ∈ u.wr) :
    WP isa (.block (Impl.SlhDsa.PPC64LE.Fors.index a t)) u fun u' =>
      (∀ g, g ≠ .r9 → g ≠ .r10 → u'.gpr g = u.gpr g) ∧ u'.sp = u.sp ∧ u'.rd = u.rd ∧ u'.wr = u.wr ∧
      u'.mem.readW (at' S (Layout.oFidx + 8 * t)) 64 = BitVec.ofNat 64 (ixv u.mem S a t) ∧
      Frame [⟨at' S (Layout.oFidx + 8 * t), 8⟩] u.mem u'.mem := by
  have eD : Layout.oDigest = 1792 := rfl
  have eF : Layout.oFidx = 2048 := rfl
  have h2a : 2 ^ a - 1 < 2 ^ 15 := by have := Nat.pow_le_pow_right (show 0 < 2 by decide) ha; omega
  simp only [Impl.SlhDsa.PPC64LE.Fors.index]
  refine wp_lbz (a := at' S (Layout.oDigest + t * a / 8)) (by decide) (by rw [eD]; omega) (by rw [h19])
    (in_scr' hw (by rw [eD]; omega)) fun u₁ e₁ => wp_lsl (by decide) fun u₂ e₂ => ?_
  refine wp_lbz (a := at' S (Layout.oDigest + t * a / 8 + 1)) (by decide) (by rw [eD]; omega)
    (by rw [e₂.other _ (by decide), e₁.other _ (by decide), h19])
    (by rw [e₂.rd, e₂.wr, e₁.rd, e₁.wr]; exact in_scr' hw (by rw [eD]; omega)) fun u₃ e₃ => ?_
  refine wp_lsl (by decide) fun u₄ e₄ => wp_or fun u₅ e₅ => ?_
  refine wp_lbz (a := at' S (Layout.oDigest + t * a / 8 + 2)) (by decide) (by rw [eD]; omega)
    (by rw [e₅.other _ (by decide), e₄.other _ (by decide), e₃.other _ (by decide), e₂.other _ (by decide),
      e₁.other _ (by decide), h19])
    (by rw [e₅.rd, e₅.wr, e₄.rd, e₄.wr, e₃.rd, e₃.wr, e₂.rd, e₂.wr, e₁.rd, e₁.wr]
        exact in_scr' hw (by rw [eD]; omega)) fun u₆ e₆ => ?_
  refine wp_or fun u₇ e₇ => wp_lsr (by omega) fun u₈ e₈ => wp_li h2a fun u₉ e₉ => wp_and fun u₁₀ e₁₀ => ?_
  have h19₁₀ : u₁₀.gpr .r19 = S := by
    rw [e₁₀.other _ (by decide), e₉.other _ (by decide), e₈.other _ (by decide), e₇.other _ (by decide),
      e₆.other _ (by decide), e₅.other _ (by decide), e₄.other _ (by decide), e₃.other _ (by decide),
      e₂.other _ (by decide), e₁.other _ (by decide), h19]
  refine wp_std (a := at' S (Layout.oFidx + 8 * t)) (by decide) ⟨by rw [eF]; omega, by rw [eF]; omega⟩
    (by rw [h19₁₀])
    (by rw [e₁₀.wr, e₉.wr, e₈.wr, e₇.wr, e₆.wr, e₅.wr, e₄.wr, e₃.wr, e₂.wr, e₁.wr]
        exact in_scr hw (by rw [eF]; omega)) fun u' m' => WP.block_nil ?_
  have hm : u₁₀.mem = u.mem := by
    rw [e₁₀.mem, e₉.mem, e₈.mem, e₇.mem, e₆.mem, e₅.mem, e₄.mem, e₃.mem, e₂.mem, e₁.mem]
  have hx9 : u₁₀.gpr .r9 = BitVec.ofNat 64 (ixv u.mem S a t) := by
    rw [e₁₀.gpr, e₉.gpr, e₉.other .r9 (by decide), e₈.gpr, e₇.gpr, e₆.other .r9 (by decide), e₆.gpr, e₅.gpr,
      e₄.other .r9 (by decide), e₄.gpr, e₃.gpr, e₃.other .r9 (by decide), e₂.gpr, e₁.gpr,
      e₅.mem, e₄.mem, e₃.mem, e₂.mem, e₁.mem, idx_val _ _ _ ha]
  refine ⟨fun g h₀ h₁ => by
      rw [m'.gpr, e₁₀.other _ h₀, e₉.other _ h₁, e₈.other _ h₀, e₇.other _ h₀, e₆.other _ h₁, e₅.other _ h₀,
        e₄.other _ h₁, e₃.other _ h₁, e₂.other _ h₀, e₁.other _ h₀],
    by rw [m'.sp, e₁₀.sp, e₉.sp, e₈.sp, e₇.sp, e₆.sp, e₅.sp, e₄.sp, e₃.sp, e₂.sp, e₁.sp],
    by rw [m'.rd, e₁₀.rd, e₉.rd, e₈.rd, e₇.rd, e₆.rd, e₅.rd, e₄.rd, e₃.rd, e₂.rd, e₁.rd],
    by rw [m'.wr, e₁₀.wr, e₉.wr, e₈.wr, e₇.wr, e₆.wr, e₅.wr, e₄.wr, e₃.wr, e₂.wr, e₁.wr],
    by rw [m'.mem, Mem.readW_writeW_self64, hx9], ?_⟩
  rw [m'.mem, hm]; exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Region.contains_self _ _)

/-- The blocks of a `flatMap` over `range K` followed by `is`, one at a time. -/
theorem wp_flatRange {f : Nat → List Instr} {P : Nat → State → Prop} {Q : State → Prop} :
    ∀ (K : Nat) {s : State} {is : List Instr}, P 0 s →
      (∀ j < K, ∀ t (is' : List Instr), P j t → (∀ t', P (j + 1) t' → WP isa (.block is') t' Q) →
        WP isa (.block (f j ++ is')) t Q) →
      (∀ t, P K t → WP isa (.block is) t Q) →
      WP isa (.block ((List.range K).flatMap f ++ is)) s Q
  | 0, _, _, h0, _, k => by simpa using k _ h0
  | K + 1, _, is, h0, hs, k => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.append_assoc]
    exact wp_flatRange K h0 (fun j hj => hs j (by omega)) fun t ht => hs K (by omega) t is ht k

/-- What the indices block leaves, from `u`. -/
structure IxPost (S : Addr) (a k : Nat) (u v : State) : Prop where
  gpr : ∀ g, g ≠ .r9 → g ≠ .r10 → v.gpr g = u.gpr g
  sp : v.sp = u.sp
  rd : v.rd = u.rd
  wr : v.wr = u.wr
  idx : ∀ i < k, v.mem.readW (at' S (Layout.oFidx + 8 * i)) 64 = BitVec.ofNat 64 (ixv u.mem S a i)
  frame : Frame [⟨at' S Layout.oFidx, 8 * k⟩] u.mem v.mem

/-- The block of the indices: all `k`. -/
theorem indices_ok {S : Addr} {a k : Nat} {u : State} {is : List Instr} {Q : State → Prop} (ha : a ≤ 14) (hk : k ≤ 40)
    (hka : k * a ≤ 8 * 61) (h19 : u.gpr .r19 = S) (hw : (⟨S, 65536⟩ : Region) ∈ u.wr)
    (K : ∀ v, IxPost S a k u v → WP isa (.block is) v Q) :
    WP isa (.block (Impl.SlhDsa.PPC64LE.Fors.indices a k ++ is)) u Q := by
  have eF : Layout.oFidx = 2048 := rfl
  have eD : Layout.oDigest = 1792 := rfl
  let P : Nat → State → Prop := fun c v =>
    (∀ g, g ≠ .r9 → g ≠ .r10 → v.gpr g = u.gpr g) ∧ v.sp = u.sp ∧ v.rd = u.rd ∧ v.wr = u.wr ∧
    (∀ i < c, v.mem.readW (at' S (Layout.oFidx + 8 * i)) 64 = BitVec.ofNat 64 (ixv u.mem S a i)) ∧
    Frame [⟨at' S Layout.oFidx, 8 * c⟩] u.mem v.mem
  unfold Impl.SlhDsa.PPC64LE.Fors.indices
  refine wp_flatRange (P := P) k ⟨fun _ _ _ => rfl, rfl, rfl, rfl, fun _ h => absurd h (by omega),
    Frame.refl _ _⟩ (fun c hc v is' ⟨g, sp, r, w, fi, f⟩ k' => ?_) fun v ⟨g, sp, r, w, fi, f⟩ =>
      K v ⟨g, sp, r, w, fi, f⟩
  have hca : c * a / 8 + 3 ≤ 64 := by
    have := Nat.mul_le_mul_right a (show c ≤ k by omega); omega
  refine WP.block_append (WP.mono (index_ok (S := S) ha hca (by omega) (by rw [g _ (by decide) (by decide), h19])
    (by rw [w]; exact hw)) fun v' ⟨g', sp', r', w', e', f'⟩ => k' v' ?_)
  have hkd : ∀ q, q < Layout.oFidx → v.mem (at' S q) = u.mem (at' S q) := fun q hq =>
    byte_frame f fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact disj_scr S (by omega) (by rw [eF] at hq; omega) (by rw [eF]; omega)
  have hix : ixv v.mem S a c = ixv u.mem S a c := by
    simp only [ixv]
    rw [hkd _ (by rw [eD, eF]; omega), hkd _ (by rw [eD, eF]; omega), hkd _ (by rw [eD, eF]; omega)]
  refine ⟨fun g'' h₀ h₁ => by rw [g' _ h₀ h₁, g _ h₀ h₁], by rw [sp', sp], by rw [r', r], by rw [w', w],
    fun i hi => ?_, ?_⟩
  · by_cases e : i = c
    · subst e; rw [e', hix]
    · rw [← fi i (by omega)]
      exact readW_frame f' fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact disj_scr S (by omega) (by rw [eF]; omega) (by rw [eF]; omega)
  · exact (f.sub fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact ⟨_, List.mem_singleton_self _, Region.sub_prefix (by omega)⟩).trans (f'.sub fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact ⟨_, List.mem_singleton_self _, Offset.sub S (by omega) (by omega)⟩)

/-! ## `pkFors`: `T_k` of the roots -/

theorem laneB0 : Layout.laneB 0 = 3728 := rfl

theorem bytesAt_cat (m : Mem) (S : Addr) (a x y : Nat) :
    bytesAt m (at' S a) (x + y) = bytesAt m (at' S a) x ++ bytesAt m (at' S (a + x)) y := by
  simp only [bytesAt, List.range_add, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp, at_add, Nat.add_assoc]

/-- Bytes of `scratch` a write of `4` bytes elsewhere in it keeps. -/
theorem keep4w {S : Addr} {m m' : Mem} {o : Nat} (hf : Frame [⟨at' S o, 4⟩] m m') (q q' : Nat)
    (h : q + q' ≤ o ∨ o + 4 ≤ q) (h₁ : q + q' ≤ 65536) (h₂ : o + 4 ≤ 65536) :
    bytesAt m' (at' S q) q' = bytesAt m (at' S q) q' :=
  TreeBase.bytesAt_frame hf (fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr; exact disj_scr S h h₁ h₂) (by omega)

/-- The fields of lane 0 of the lanes `B` for `T_k`: `FORS_ROOTS`, `kp`, 0, 0. -/
theorem pkFields_ok {p : Params} (hn32 : p.n ≤ 32) {S : Addr} {t : State} {is : List Instr} {Q : State → Prop}
    (h19 : t.gpr .r19 = S) (hKP : (t.gpr .r20).toNat < 2 ^ 32) (hw : (⟨S, 65536⟩ : Region) ∈ t.wr)
    (K : ∀ t', Keep [.r9] t t' →
      bytesAt t'.mem (at' S (Layout.laneB 0 + p.n + 16)) 16 =
        toByte 4 4 ++ (toByte (t.gpr .r20).toNat 4 ++ (toByte 0 4 ++ toByte 0 4)) →
      Frame [⟨at' S (Layout.laneB 0 + p.n + 16), 16⟩] t.mem t'.mem → WP isa (.block is) t' Q) :
    WP isa (.block (Impl.SlhDsa.PPC64LE.setField .r19 (Layout.laneB 0 + (⟨p.n, p.len⟩ : Layout).adrsOff + 16) 4 ++
        Impl.SlhDsa.PPC64LE.setFieldR .r19 (Layout.laneB 0 + (⟨p.n, p.len⟩ : Layout).adrsOff + 20) .r20 ++
        Impl.SlhDsa.PPC64LE.setField .r19 (Layout.laneB 0 + (⟨p.n, p.len⟩ : Layout).adrsOff + 24) 0 ++
        Impl.SlhDsa.PPC64LE.setField .r19 (Layout.laneB 0 + (⟨p.n, p.len⟩ : Layout).adrsOff + 28) 0 ++ is)) t Q := by
  have hB := laneB0
  simp only [Layout.adrsOff, List.append_assoc]
  refine setField_ok (by decide) (by rw [hB]; omega) (by decide) (by rw [h19]; exact in_scr hw (by rw [hB]; omega))
    fun t₁ f₁ => ?_
  have k₁ := Keep.ofField f₁
  have hb₁ : t₁.gpr .r19 = S := by rw [k₁.get .r19, h19]
  refine setFieldR_ok (r := .r20) (by decide) (by decide) (by rw [hB]; omega) (by rw [k₁.get .r20]; exact hKP)
    (by rw [hb₁]; exact in_scr (by rw [k₁.wr]; exact hw) (by rw [hB]; omega)) fun t₂ f₂ => ?_
  have k₂ := Keep.ofField f₂
  have hb₂ : t₂.gpr .r19 = S := by rw [k₂.get .r19, hb₁]
  refine setField_ok (by decide) (by rw [hB]; omega) (by decide)
    (by rw [hb₂]; exact in_scr (by rw [k₂.wr, k₁.wr]; exact hw) (by rw [hB]; omega)) fun t₃ f₃ => ?_
  have k₃ := Keep.ofField f₃
  have hb₃ : t₃.gpr .r19 = S := by rw [k₃.get .r19, hb₂]
  refine setField_ok (by decide) (by rw [hB]; omega) (by decide)
    (by rw [hb₃]; exact in_scr (by rw [k₃.wr, k₂.wr, k₁.wr]; exact hw) (by rw [hB]; omega))
    fun t₄ f₄ => ?_
  have k₄ := Keep.ofField f₄
  have e₁ := f₁.frame; have e₂ := f₂.frame; have e₃ := f₃.frame; have e₄ := f₄.frame
  rw [h19] at e₁
  rw [hb₁] at e₂
  rw [hb₂] at e₃
  rw [hb₃] at e₄
  refine K t₄ (((k₁.trans k₂).trans (k₃.trans k₄)).mono) ?_ ?_
  · have b₁ := f₁.bytes
    have b₂ := f₂.bytes
    have b₃ := f₃.bytes
    have b₄ := f₄.bytes
    rw [h19] at b₁
    rw [hb₁, k₁.get .r20] at b₂
    rw [hb₂] at b₃
    rw [hb₃] at b₄
    rw [show (16 : Nat) = 4 + (4 + (4 + 4)) from rfl, bytesAt_cat, bytesAt_cat, bytesAt_cat]
    rw [keep4w e₄ _ _ (by omega) (by rw [hB]; omega) (by rw [hB]; omega),
      keep4w e₃ _ _ (by omega) (by rw [hB]; omega) (by rw [hB]; omega),
      keep4w e₂ _ _ (by omega) (by rw [hB]; omega) (by rw [hB]; omega), b₁,
      keep4w e₄ _ _ (by omega) (by rw [hB]; omega) (by rw [hB]; omega),
      keep4w e₃ _ _ (by omega) (by rw [hB]; omega) (by rw [hB]; omega),
      show Layout.laneB 0 + p.n + 16 + 4 = Layout.laneB 0 + p.n + 20 by omega, b₂,
      keep4w e₄ _ _ (by omega) (by rw [hB]; omega) (by rw [hB]; omega),
      show Layout.laneB 0 + p.n + 20 + 4 = Layout.laneB 0 + p.n + 24 by omega, b₃,
      show Layout.laneB 0 + p.n + 24 + 4 = Layout.laneB 0 + p.n + 28 by omega, b₄]
  · have sub : ∀ o, o + 4 ≤ 16 → ∀ r ∈ [(⟨at' S (Layout.laneB 0 + p.n + 16 + o), 4⟩ : Region)],
        ∃ R ∈ [(⟨at' S (Layout.laneB 0 + p.n + 16), 16⟩ : Region)], Region.Sub r R := fun o ho r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact ⟨_, List.mem_singleton_self _, Offset.sub S (by omega) (by omega)⟩
    rw [show Layout.laneB 0 + p.n + 16 = Layout.laneB 0 + p.n + 16 + 0 from rfl] at e₁
    rw [show Layout.laneB 0 + p.n + 20 = Layout.laneB 0 + p.n + 16 + 4 by omega] at e₂
    rw [show Layout.laneB 0 + p.n + 24 = Layout.laneB 0 + p.n + 16 + 8 by omega] at e₃
    rw [show Layout.laneB 0 + p.n + 28 = Layout.laneB 0 + p.n + 16 + 12 by omega] at e₄
    exact (((e₁.sub (sub 0 (by decide))).trans (e₂.sub (sub 4 (by decide)))).trans
      (e₃.sub (sub 8 (by decide)))).trans (e₄.sub (sub 12 (by decide)))

/-- What `pkFors` changes. -/
abbrev pkW (n : Nat) (S : Addr) (sp : Addr) : List Region :=
  [⟨at' S (Layout.laneB 0 + n + 16), 16⟩] ++ Wots4.t4ch n S Layout.oB Layout.strideB sp ++ [⟨at' S Layout.oMsg, n⟩]

/-- The fields `pkFors` gives lane 0 of the lanes `B`. -/
abbrev pkF (kp : Nat) : List Byte := toByte 4 4 ++ (toByte kp 4 ++ (toByte 0 4 ++ toByte 0 4))

/-- `pkFors`: `T_k` of the `k` roots in lane 0's message to `oMsg`. -/
theorem pk_ok {p : Params} (hz : Sz p) (T : Thash4Impl p.family p.n) (name : String) {S : Addr} {t : State}
    {Q : State → Prop} (hk : p.k * p.n + p.n + 32 ≤ Layout.strideB) (hk0 : 0 < p.k)
    (h19 : t.gpr .r19 = S) (hKP : (t.gpr .r20).toNat < 2 ^ 32) (hw : (⟨S, 65536⟩ : Region) ∈ t.wr)
    (hfit : S.toNat + 65536 ≤ 2 ^ 64) (hsp : t4Stack ≤ t.sp.toNat) (hstk : (below t.sp t4Stack).Disjoint ⟨S, 65536⟩)
    (K : ∀ t', t'.rd = t.rd → t'.wr = t.wr → t'.sp = t.sp → (∀ r ∈ preserved, t'.gpr r = t.gpr r) →
      ((famOf p).Tab (bytesAt t.mem (at' S (Layout.laneB 0)) p.n) t.mem S → bytesAt t'.mem (at' S Layout.oMsg) p.n =
        (famOf p).th (bytesAt t.mem (at' S (Layout.laneB 0)) p.n)
          (bytesAt t.mem (at' S (Layout.laneB 0)) (p.n + 16) ++ pkF (t.gpr .r20).toNat ++
          bytesAt t.mem (at' S (Layout.laneB 0 + p.n + 32)) (p.k * p.n)) p.n) →
      Frame (pkW p.n S t.sp) t.mem t'.mem → Q t') :
    WP isa (Impl.SlhDsa.PPC64LE.Fors.pkFors ⟨p.n, p.len⟩ p.k name T.code) t Q := by
  have hn32 := hz.n32
  have hn8 := hz.n8
  have hB := laneB0
  have eM : Layout.oMsg = 1984 := rfl
  have eSB : Layout.strideB = 2208 := rfl
  unfold Impl.SlhDsa.PPC64LE.Fors.pkFors Impl.SlhDsa.PPC64LE.thashCall
  have hb : WP isa (.block (Impl.SlhDsa.PPC64LE.setField .r19 (Layout.laneB 0 + (⟨p.n, p.len⟩ : Layout).adrsOff + 16) 4 ++
        Impl.SlhDsa.PPC64LE.setFieldR .r19 (Layout.laneB 0 + (⟨p.n, p.len⟩ : Layout).adrsOff + 20) .r20 ++
        Impl.SlhDsa.PPC64LE.setField .r19 (Layout.laneB 0 + (⟨p.n, p.len⟩ : Layout).adrsOff + 24) 0 ++
        Impl.SlhDsa.PPC64LE.setField .r19 (Layout.laneB 0 + (⟨p.n, p.len⟩ : Layout).adrsOff + 28) 0)) t
      (fun t₁ => Keep [.r9] t t₁ ∧ bytesAt t₁.mem (at' S (Layout.laneB 0 + p.n + 16)) 16 = pkF (t.gpr .r20).toNat ∧
        Frame [⟨at' S (Layout.laneB 0 + p.n + 16), 16⟩] t.mem t₁.mem) := by
    rw [← List.append_nil (_ ++ Impl.SlhDsa.PPC64LE.setField _ _ 0)]
    exact pkFields_ok hn32 h19 hKP hw fun t₁ k₁ b₁ f₁ => WP.block_nil ⟨k₁, b₁, f₁⟩
  refine WP.seq (WP.mono hb fun t₁ ⟨k₁, b₁, f₁⟩ => ?_)
  have h19₁ : t₁.gpr .r19 = S := by rw [k₁.get .r19, h19]
  refine WP.seq (WP.seq ?_)
  rw [Wots4.thashArgs_eq ⟨p.n, p.len⟩ (o := Layout.oB) (by decide)]
  refine wp_addi (imm := Layout.oB) (by decide) (by decide) fun t₂ e₂ => wp_li (by rw [eSB]; decide) fun t₃ e₃ =>
    wp_li (by show p.n + 32 + p.k * p.n < 2 ^ 15; rw [eSB] at hk; omega) fun t₄ e₄ =>
    wp_addi (imm := p.n + 32) (by decide) (by omega) fun t₅ e₅ =>
    wp_addi (imm := 0) (by decide) (by decide) fun t₆ e₆ => WP.block_nil ?_
  have g3 : t₆.gpr .r3 = at' S Layout.oB := by
    rw [e₆.other _ (by decide), e₅.other _ (by decide), e₄.other _ (by decide), e₃.other _ (by decide), e₂.gpr, h19₁]
  refine Wots4.t4call_ok' T name (s := t₆) (S := S) (o := Layout.oB) (st := Layout.strideB) (len := p.n + 32 + p.k * p.n)
    (by rw [e₆.wr, e₅.wr, e₄.wr, e₃.wr, e₂.wr, k₁.wr]; exact hw) hfit (by decide) (by decide) g3
    (by rw [e₆.other _ (by decide), e₅.other _ (by decide), e₄.other _ (by decide), e₃.gpr])
    (by rw [e₆.other _ (by decide), e₅.other _ (by decide), e₄.gpr])
    (by rw [e₆.other _ (by decide), e₅.gpr, e₄.other _ (by decide), e₃.other _ (by decide), e₂.gpr, h19₁, at_add,
        Nat.add_assoc])
    (by rw [e₆.gpr, e₅.other _ (by decide), e₄.other _ (by decide), e₃.other _ (by decide), e₂.other _ (by decide),
        h19₁, Wots4.add0])
    (by omega) (by rw [Nat.add_mod, Nat.add_mod p.n, hn8, Nat.mul_mod, hn8]; simp) (by omega) (by rw [eSB]; omega)
    hz.fok.lenK
    (by rw [e₆.sp, e₅.sp, e₄.sp, e₃.sp, e₂.sp, k₁.sp]; exact hsp)
    (by rw [e₆.sp, e₅.sp, e₄.sp, e₃.sp, e₂.sp, k₁.sp]; exact hstk) fun t₇ r₇ w₇ sp₇ g₇ o₇ f₇ => ?_
  have hm₆ : t₆.mem = t₁.mem := by rw [e₆.mem, e₅.mem, e₄.mem, e₃.mem, e₂.mem]
  have h19₆ : t₆.gpr .r19 = S := by
    rw [e₆.other _ (by decide), e₅.other _ (by decide), e₄.other _ (by decide), e₃.other _ (by decide),
      e₂.other _ (by decide), h19₁]
  have h19₇ : t₇.gpr .r19 = S := by rw [g₇ _ (by decide), h19₆]
  have hw₇ : (⟨S, 65536⟩ : Region) ∈ t₇.wr := by rw [w₇, e₆.wr, e₅.wr, e₄.wr, e₃.wr, e₂.wr, k₁.wr]; exact hw
  rw [← List.append_nil (Impl.SlhDsa.PPC64LE.copyWords _ _ _ _ _)]
  refine copyW (t := .r19) (sr := .r19) (d₂ := Layout.oMsg) (d₁ := Layout.laneB 0 + (p.n + 32)) (w := p.n / 8)
    (by decide) (by decide) (by rw [hB]; omega) (by decide) (by rw [hB]; omega) (by rw [eM]; omega)
    (by rw [h19₇]; exact in_scr' hw₇ (by rw [hB]; omega)) (by rw [h19₇]; exact in_scr hw₇ (by rw [eM]; omega))
    (by rw [h19₇]; exact disj_scr S (by rw [hB, eM]; omega) (by rw [eM]; omega) (by rw [hB]; omega))
    fun t₈ k₈ f₈ c₈ => WP.block_nil ?_
  rw [h19₇, show 8 * (p.n / 8) = p.n by omega] at f₈ c₈
  have hlane : bytesAt t₁.mem (at' S (Layout.laneB 0)) (p.n + 32 + p.k * p.n) =
      bytesAt t.mem (at' S (Layout.laneB 0)) (p.n + 16) ++ pkF (t.gpr .r20).toNat ++
        bytesAt t.mem (at' S (Layout.laneB 0 + p.n + 32)) (p.k * p.n) := by
    rw [show p.n + 32 + p.k * p.n = p.n + 16 + (16 + p.k * p.n) by omega,
      bytesAt_cat t₁.mem S (Layout.laneB 0) (p.n + 16) (16 + p.k * p.n),
      bytesAt_cat t₁.mem S (Layout.laneB 0 + (p.n + 16)) 16 (p.k * p.n),
      show Layout.laneB 0 + (p.n + 16) = Layout.laneB 0 + p.n + 16 by omega, b₁,
      show Layout.laneB 0 + p.n + 16 + 16 = Layout.laneB 0 + p.n + 32 by omega, List.append_assoc]
    have hk1 : ∀ {o l : Nat}, o + l ≤ Layout.laneB 0 + p.n + 16 ∨ Layout.laneB 0 + p.n + 32 ≤ o → o + l ≤ 65536 →
        bytesAt t₁.mem (at' S o) l = bytesAt t.mem (at' S o) l := fun h₁ h₂ =>
      TreeBase.bytesAt_frame f₁ (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr; exact disj_scr S h₁ h₂ (by rw [hB]; omega)) (by omega)
    rw [hk1 (by omega) (by rw [hB]; omega), hk1 (by omega) (by rw [eSB] at hk; rw [hB]; omega)]
    simp only [pkF, List.append_assoc]
  have hkey : bytesAt t₁.mem (at' S (Layout.laneB 0)) p.n = bytesAt t.mem (at' S (Layout.laneB 0)) p.n :=
    TreeBase.bytesAt_frame f₁ (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; exact disj_scr S (.inl (by rw [hB]; omega)) (by rw [hB]; omega)
        (by rw [hB]; omega)) (by omega)
  refine K t₈ (by rw [k₈.rd, r₇, e₆.rd, e₅.rd, e₄.rd, e₃.rd, e₂.rd, k₁.rd])
    (by rw [k₈.wr, w₇, e₆.wr, e₅.wr, e₄.wr, e₃.wr, e₂.wr, k₁.wr])
    (by rw [k₈.sp, sp₇, e₆.sp, e₅.sp, e₄.sp, e₃.sp, e₂.sp, k₁.sp]) (fun r hr => ?_) (fun htab => ?_) ?_
  · have hr' : r ∉ [Reg.r3, .r4, .r5, .r6, .r7, .r9] := by revert r; decide
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr'
    rw [k₈.gpr r (by simpa using hr'.2.2.2.2.1), g₇ r hr, e₆.other _ hr'.2.2.2.2.1, e₅.other _ hr'.2.2.2.1,
      e₄.other _ hr'.2.2.1, e₃.other _ hr'.2.1, e₂.other _ hr'.1, k₁.gpr r (by simpa using hr'.2.2.2.2.2)]
  · have ht₆ : (famOf p).Tab (bytesAt t₆.mem (at' S Layout.oB) p.n) t₆.mem S := by
      rw [hm₆]
      refine tabKey_frame htab f₁ (fun r hr => ?_) (by omega)
      simp only [List.mem_singleton] at hr; subst hr
      exact ⟨disj_scr S (by rw [hB]; simp only [tabOff, tabLen]; omega) (by simp only [tabOff, tabLen]; omega)
          (by rw [hB]; omega),
        disj_scr S (by rw [hB]; simp only [Layout.oB]; omega) (by simp only [Layout.oB]; omega)
          (by rw [hB]; omega)⟩
    rw [show Layout.laneB 0 + (p.n + 32) = Layout.oB + 0 * Layout.strideB + p.n + 32 by
      rw [hB, Nat.zero_mul, Nat.add_zero, show Layout.oB = 3728 from rfl]; omega] at c₈
    rw [c₈, o₇ ht₆ 0 (by decide), hm₆, Nat.zero_mul, Nat.add_zero, show Layout.oB = Layout.laneB 0 from rfl, hkey, hlane]
  · rw [hm₆, e₆.sp, e₅.sp, e₄.sp, e₃.sp, e₂.sp, k₁.sp] at f₇
    refine ((f₁.mono fun r hr => ?_).trans (f₇.mono fun r hr => ?_)).trans (f₈.mono fun r hr => ?_)
    · simp only [List.mem_singleton] at hr; subst hr; simp [pkW]
    · simp only [pkW, List.mem_append]; exact .inl (.inr hr)
    · simp only [List.mem_singleton] at hr; subst hr; simp [pkW]

end VG.Proof.SlhDsa.PPC64LE.Fors
