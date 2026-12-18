module

-- separate module: four leaves, apart from the leaves' loop so that the parts of FORS's proof build in parallel.

public import VerifiedGarbage.Proof.SlhDsa.Arm.ForsLeaf
public import VerifiedGarbage.Proof.SlhDsa.Arm.LevelsBase
import VerifiedGarbage.Proof.SlhDsa.Lemmas
import VerifiedGarbage.Proof.Framework.Arm.Exec
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega

/-!
# SLH-DSA on ARMv7: `forsSign`, four leaves

`leafBody` (`Impl/SlhDsa/Arm/Fors.lean`) for leaves `j` to `j + 3` of
subtree `u` of tree `t` (`LR`: the registers): the lanes `A` set up for the
private key values (`setup_ok`), `thash4` (`PRF`), the private key value of
the tree's index XORed into the signature's under a mask (`capture_ok`; the
signature's value `SkP`), the lanes' type `FORS_TREE` (`types_ok`), `thash4`
(`F`), the leaves to the nodes, and the next `j` with Z set after the last
(`out_ok`): `leaf_ok`.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.Arm.Fors

open VG VG.Arm VG.Arm.Steps
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.Arm (Layout thashCall thashArgs)
open VG.Proof.SlhDsa.Arm.Blocks
open VG.Proof.SlhDsa.Arm.VerifyBase
open VG.Proof.SlhDsa.Arm.VerifyFors (Ix ix_lt)
open VG.Proof.SlhDsa.Arm.Wots4 (LaneA la laneR la_sub t4ch)
open VG.Proof.SlhDsa.X86_64.Fors (node)

variable {p : Params} {σ : State} {S SG : BitVec 32} {KP : Nat} {pk a16 sk : List Byte}

/-! ## The values -/

/-- The private key value of leaf `i` of the FORS trees. -/
abbrev skv (p : Params) (sk pk a16 : List Byte) (KP i : Nat) : List Byte := forsSkGen p sk pk (forsAdrs a16 KP) i

/-- The index of tree `t`. -/
abbrev ixOf (σ : State) (S : BitVec 32) (p : Params) (t : Nat) : Nat := Ix p σ.mem S t

/-- The lanes of `A`. -/
abbrev lanesR (p : Params) (S : BitVec 32) : List Region := (List.range 4).map (laneR p S)

theorem prf_out (hP : FP p) (hE : Entry p σ S SG KP pk a16 sk) (i : Nat) :
    (famOf p).th pk (pk ++ fld a16 FORS_PRF KP 0 i ++ sk) p.n = skv p sk pk a16 KP i := by
  have h16 := Wots4.Env.a16_len hE.env
  rw [skv, forsSkGen, X86_64.Fors.sk_adrs h16 KP hE.kp i]
  exact hP.vp.fam.tw.prf _ _ _ (Wots4.Env.pk_len hE.env) (Proof.SlhDsa.fld_length h16 _ _ _ _)

theorem F_out (hP : FP p) (hE : Entry p σ S SG KP pk a16 sk) (i : Nat) :
    (famOf p).th pk (pk ++ fld a16 FORS_TREE KP 0 i ++ skv p sk pk a16 KP i) p.n = node p sk pk a16 KP i 0 := by
  have h16 := Wots4.Env.a16_len hE.env
  rw [node, forsNode_zero, X86_64.Fors.node_adrs h16 KP 0 i]
  exact hP.vp.fam.tw.F _ _ _ (Wots4.Env.pk_len hE.env) (Proof.SlhDsa.fld_length h16 _ _ _ _)

/-! ## The registers of a leaf -/

/-- The registers at leaf `j` of subtree `u` of tree `t`. -/
structure LR (hE : Entry p σ S SG KP pk a16 sk) (t u j : Nat) (w : State) : Prop where
  base : Base hE w
  r6 : w.gpr .r6 = BitVec.ofNat 32 (ixOf σ S p t)
  r7 : w.gpr .r7 = BitVec.ofNat 32 t
  r8 : w.gpr .r8 = SG + BitVec.ofNat 32 (t * tsl p)
  r9 : w.gpr .r9 = BitVec.ofNat 32 (u * 2 ^ sh p.a)
  r10 : w.gpr .r10 = BitVec.ofNat 32 j
  r11 : w.gpr .r11 = BitVec.ofNat 32 (t * 2 ^ p.a)

/-- The registers `LR` fixes. -/
abbrev lrRegs : List Reg := [.r6, .r7, .r8, .r9, .r10, .r11]

theorem LR.of {hE : Entry p σ S SG KP pk a16 sk} {t u j : Nat} {w w' : State} (h : LR hE t u j w) (hb : Base hE w')
    (hg : ∀ g ∈ lrRegs, w'.gpr g = w.gpr g) : LR hE t u j w' :=
  ⟨hb, by rw [hg _ (by decide), h.r6], by rw [hg _ (by decide), h.r7], by rw [hg _ (by decide), h.r8],
    by rw [hg _ (by decide), h.r9], by rw [hg _ (by decide), h.r10], by rw [hg _ (by decide), h.r11]⟩

/-- The private key value part of tree `t`'s signature, once the leaves
below `c` have been captured. -/
def SkP (_hE : Entry p σ S SG KP pk a16 sk) (t c : Nat) (m : Mem) : Prop :=
  ∀ q < p.n, m (at' SG (t * tsl p) + BitVec.ofNat 64 q) =
    if ixOf σ S p t < c then (skv p sk pk a16 KP (t * 2 ^ p.a + ixOf σ S p t)).getD q 0 else 0

/-! ## The lanes for the private key values -/

/-- The lanes of `A` for `PRF` of leaves `X` to `X + 3`. -/
theorem setup_ok (hP : FP p) (hE : Entry p σ S SG KP pk a16 sk) {t u j : Nat}
    (hX : t * 2 ^ p.a + u * 2 ^ sh p.a + j + 4 < 2 ^ 32) {w : State} (hl : LR hE t u j w) :
    WP isa (.block (([.dp .add .r0 .r11 (.reg .r9), .dp .add .r0 .r0 (.reg .r10)] : List Instr) ++
      (List.range 4).flatMap (fun k' => Impl.SlhDsa.Arm.Fors.leafAdrs ⟨p.n, p.len⟩ 6 k' ++
        Impl.SlhDsa.Arm.copyWords .r4 (Layout.laneA k' + (Wots4.L p).msgOff) .r4 Layout.oSkSeed (p.n / 4)))) w
      (fun w' => Base hE w' ∧ (∀ g, g ≠ .r0 → g ≠ .r1 → g ≠ .r12 → w'.gpr g = w.gpr g) ∧
        (∀ k < 4, LaneA p w'.mem S k 6 KP 0 (t * 2 ^ p.a + u * 2 ^ sh p.a + j + k) sk) ∧
        Frame (lanesR p S) w.mem w'.mem) := by
  have hz := hP.sz
  rw [List.cons_append, List.cons_append, List.nil_append]
  refine wp_addr fun w₁ v₁ => wp_addr fun w₂ v₂ => ?_
  have hb₂ := (hl.base.upd v₁ (by decide) (by decide)).upd v₂ (by decide) (by decide)
  have e0 : w₂.gpr .r0 = BitVec.ofNat 32 (t * 2 ^ p.a + u * 2 ^ sh p.a + j) := by
    rw [v₂.gpr, v₁.gpr, v₁.other _ (by decide), hl.r11, hl.r9, hl.r10, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
  let X := t * 2 ^ p.a + u * 2 ^ sh p.a + j
  let P : Nat → State → Prop := fun i v => Base hE v ∧ v.gpr .r0 = BitVec.ofNat 32 X ∧
    (∀ g, g ≠ .r0 → g ≠ .r1 → g ≠ .r12 → v.gpr g = w.gpr g) ∧ (∀ k < i, LaneA p v.mem S k 6 KP 0 (X + k) sk) ∧
    Frame (lanesR p S) w.mem v.mem
  refine WP.mono (wp_range_flatMap (P := P) 4 ⟨hb₂, e0, fun g h0 _ _ => by rw [v₂.other _ h0, v₁.other _ h0],
    fun _ h => absurd h (Nat.not_lt_zero _), by rw [v₂.mem, v₁.mem]; exact Frame.refl _ _⟩
    fun i hi v ⟨hbv, h0v, hgv, hlv, hfv⟩ => ?_) fun v ⟨hbv, _, hgv, hlv, hfv⟩ => ⟨hbv, hgv, hlv, hfv⟩
  refine WP.mono (laneSet_ok hP hE hi hX hbv h0v) fun v' ⟨hb', hg', hl', hf'⟩ => ?_
  refine ⟨hb', by rw [hg' _ (by decide) (by decide), h0v], fun g h0 h1 h12 => by rw [hg' g h1 h12, hgv g h0 h1 h12],
    fun k hk => ?_, hfv.trans (hf'.mono fun r hr => ?_)⟩
  · by_cases e : k = i
    · subst e; exact hl'
    · exact (hlv k (by omega_using [hk, e])).keep hz hf' hi (by omega_using [hk, hi]) (Ne.symm e)
  · rw [List.mem_singleton.mp hr]; exact List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩


/-! ## The lanes of four leaves -/

/-- The leaf of lane 0: `X = t·2^a + u·2^s + j`. -/
abbrev lX (p : Params) (t u j : Nat) : Nat := t * 2 ^ p.a + u * 2 ^ sh p.a + j

/-- What four leaves change. -/
abbrev leafW (p : Params) (S SG : BitVec 32) (t j : Nat) : List Region :=
  lanesR p S ++ [⟨State.addr S, workUsed⟩, ⟨at' SG (t * tsl p), p.n⟩, ⟨at' S (Layout.oN + j * p.n), 4 * p.n⟩]

theorem wok_leafW (hP : FP p) (hE : Entry p σ S SG KP pk a16 sk) {t j : Nat} (ht : t < p.k)
    (hj : j + 4 ≤ 2 ^ sh p.a) : ∀ r ∈ leafW p S SG t j, WOk p S SG r := by
  have hn := hP.n32
  have hs := hP.pow_s
  intro r hr
  simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with ⟨k, hk, rfl⟩ | rfl | rfl | rfl
  · simp only [laneR]; rw [Nat.add_assoc]; exact wok_laneA hP S SG hk (Nat.le_refl _) (by omega_using [hn])
  · rw [← at0]; exact wok_work S SG (Nat.le_refl _)
  · exact wok_sig hE (sk_in ht)
  · refine wok_nodes S SG (by flay) ?_
    have : (j + 4) * p.n ≤ 512 * 32 := Nat.mul_le_mul (by omega_using [hj, hs]) hn
    rw [Nat.add_mul] at this; flay

/-- The leaves' lanes: `LR`, lane `k` with the address `ty`, `kp`, 0,
`X + k` and the message `M k`, the private key value part `SkP` after `c`,
and what changed since `w₀`. -/
structure LS (hE : Entry p σ S SG KP pk a16 sk) (t u j : Nat) (w₀ : State) (ty : Nat) (M : Nat → List Byte)
    (c : Nat) (w : State) : Prop where
  lr : LR hE t u j w
  lanes : ∀ k < 4, LaneA p w.mem S k ty KP 0 (lX p t u j + k) (M k)
  sk : SkP hE t c w.mem
  frame : Frame (leafW p S SG t j) w₀.mem w.mem

/-- The private key value part outside a frame. -/
theorem SkP.keep {hE : Entry p σ S SG KP pk a16 sk} (hP : FP p) {t c : Nat} {m m' : Mem}
    (h : SkP hE t c m) {W : List Region} (hf : Frame W m m')
    (hd : ∀ r ∈ W, Region.Disjoint ⟨at' SG (t * tsl p), p.n⟩ r) : SkP hE t c m' := by
  have hn := hP.n32
  intro q hq
  rw [← h q hq]
  exact hf.bytes (R := ⟨at' SG (t * tsl p), p.n⟩) hd (by show p.n ≤ 2 ^ 64; omega_using [hn]) hq

/-- `thash4`'s changes on the lanes `A` are apart from the signature. -/
theorem sig_t4A (hP : FP p) (hE : Entry p σ S SG KP pk a16 sk) {o l : Nat} (h : o + l ≤ p.forsSigLen) :
    ∀ r ∈ t4ch p.n S Layout.oA Layout.strideA, Region.Disjoint ⟨at' SG o, l⟩ r := by
  have hn := hP.n32
  intro r hr
  simp only [t4ch, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with ⟨j, hj, rfl⟩ | rfl
  · exact hE.dsig h (by flay)
  · rw [← at0]; exact hE.dsig h (by flay)

/-- A call of `thash4` on the leaves' lanes. -/
theorem lcall_ok (hP : FP p) (hE : Entry p σ S SG KP pk a16 sk) (T : Thash4Impl p.family p.n) (name : String)
    {t u j ty c : Nat} (ht : t < p.k) {M : Nat → List Byte} {w₀ w : State} (h : LS hE t u j w₀ ty M c w) :
    WP isa (thashCall name T.code Layout.oA Layout.strideA (2 * p.n + 32)) w
      (LS hE t u j w₀ ty (fun k => (famOf p).th pk (pk ++ fld a16 ty KP 0 (lX p t u j + k) ++ M k) p.n) c) := by
  have hn := hP.n32
  have hz := hP.sz
  refine acall_ok hP hE T name (by omega_using []) (by have := hP.vp.n; omega_using [this])
    (by omega_using [hn]) hP.vp.fam.lenF h.lr.base fun w' hb' hpr hout hf => ?_
  have henv := h.lr.base.env
  refine ⟨h.lr.of hb' fun g hg => hpr g (by revert g; decide) (by revert hg; revert g; decide), fun k hk => ?_,
    h.sk.keep hP hf (sig_t4A hP hE (sk_in ht)), h.frame.trans (hf.sub fun r hr => ?_)⟩
  · have hl := h.lanes k hk
    have fl := fun {o : Nat} (h₁ : 16 ≤ o) (h₂ : o ≤ 28) => Wots4.t4_fields hz (S := S) hf hk h₁ h₂
    refine ⟨by rw [fl (by decide) (by decide)]; exact hl.f16, by rw [fl (by decide) (by decide)]; exact hl.f20,
      by rw [fl (by decide) (by decide)]; exact hl.f24, by rw [fl (by decide) (by decide)]; exact hl.f28, ?_⟩
    show bytesAt _ _ _ = _
    rw [hout k hk, henv.seedA 0 (by decide), Wots4.laneA_msg henv hk hl]
  · simp only [t4ch, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with ⟨j', hj', rfl⟩ | rfl
    · refine ⟨laneR p S j', List.mem_append_left _ (List.mem_map.mpr ⟨j', List.mem_range.mpr hj', rfl⟩), ?_⟩
      rw [laneA_eq']; exact la_sub (o := 32) (by omega_using []) (by omega_using [])
    · exact ⟨_, List.mem_append_right _ List.mem_cons_self, fun _ h => h⟩

/-- The setup of the lanes, from `LR` and the private key value part: `LS`. -/
theorem setupS_ok (hP : FP p) (hE : Entry p σ S SG KP pk a16 sk) {t u j : Nat} (ht : t < p.k)
    (hX : lX p t u j + 4 < 2 ^ 32) {w : State} (hl : LR hE t u j w)
    (hsk : SkP hE t (u * 2 ^ sh p.a + j) w.mem) :
    WP isa (.block (([.dp .add .r0 .r11 (.reg .r9), .dp .add .r0 .r0 (.reg .r10)] : List Instr) ++
      (List.range 4).flatMap (fun k' => Impl.SlhDsa.Arm.Fors.leafAdrs ⟨p.n, p.len⟩ 6 k' ++
        Impl.SlhDsa.Arm.copyWords .r4 (Layout.laneA k' + (Wots4.L p).msgOff) .r4 Layout.oSkSeed (p.n / 4)))) w
      (LS hE t u j w 6 (fun _ => sk) (u * 2 ^ sh p.a + j)) := by
  have hn := hP.n32
  refine WP.mono (setup_ok hP hE hX hl) fun w' ⟨hb, hg, hla, hf⟩ => ⟨hl.of hb fun g hg' => hg g
    (by revert hg'; revert g; decide) (by revert hg'; revert g; decide) (by revert hg'; revert g; decide), hla,
    hsk.keep hP hf fun r hr => ?_, hf.mono fun r hr => List.mem_append_left _ hr⟩
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hr
  have hk := List.mem_range.mp hk
  exact hE.dsig (sk_in ht) (by flay)


/-! ## The capture of the tree's private key value -/

theorem captureSk_eq (L : Layout) (k : Nat) : Impl.SlhDsa.Arm.Fors.captureSk L k =
    ([.dp .add .r2 .r1 (.imm (BitVec.ofNat 32 k)), .dp .eor .r2 .r2 (.reg .r6)] : List Instr) ++ Impl.SlhDsa.Arm.maskZero .r2 ++
      (List.range (L.n / 4)).flatMap (fun w => xorWord .r8 .r4 .r3 .r2 (Layout.laneA k + L.msgOff + 4 * w) (4 * w)) :=
  rfl

/-- The mask of lane `k'`'s capture: whether `c + k'` is the index. -/
theorem cap_mask {c k' I : Nat} (hc : c + k' < 2 ^ 14) (hI : I < 2 ^ 14) :
    (BitVec.ofNat 32 (c + k') ^^^ BitVec.ofNat 32 I).toNat < 2 ^ 31 ∧
      (BitVec.ofNat 32 (c + k') ^^^ BitVec.ofNat 32 I = 0 ↔ c + k' = I) := by
  have e₁ : (BitVec.ofNat 32 (c + k')).toNat = c + k' := Wots4.toNat_small (by omega_using [hc])
  have e₂ : (BitVec.ofNat 32 I).toNat = I := Wots4.toNat_small (by omega_using [hI])
  refine ⟨?_, ?_⟩
  · rw [BitVec.toNat_xor, e₁, e₂]
    exact Nat.lt_of_lt_of_le (Nat.xor_lt_two_pow hc hI) (by decide)
  · show _ = 0#32 ↔ _
    rw [BitVec.xor_eq_zero_iff, Wots4.ofNat_eq_iff (by omega_using [hc]) (by omega_using [hI])]

/-- Lane `k'`'s capture: its message XORed into the private key value part of
the signature if `c + k'` is the tree's index. -/
theorem cap1_ok (hP : FP p) (hE : Entry p σ S SG KP pk a16 sk) {t c k' : Nat} (ht : t < p.k) (hk : k' < 4)
    (hc : c + 4 ≤ 2 ^ 14) {v : State} (hb : Base hE v) (h1 : v.gpr .r1 = BitVec.ofNat 32 c)
    (h6 : v.gpr .r6 = BitVec.ofNat 32 (ixOf σ S p t)) (h8 : v.gpr .r8 = SG + BitVec.ofNat 32 (t * tsl p)) :
    WP isa (.block (Impl.SlhDsa.Arm.Fors.captureSk ⟨p.n, p.len⟩ k')) v (fun v' => Base hE v' ∧
      (∀ g, g ≠ .r2 → g ≠ .r3 → g ≠ .r12 → v'.gpr g = v.gpr g) ∧
      (∀ q < p.n, v'.mem (at' SG (t * tsl p) + BitVec.ofNat 64 q) =
        if c + k' = ixOf σ S p t then
          v.mem (at' SG (t * tsl p) + BitVec.ofNat 64 q) ^^^ v.mem (at' S (Layout.laneA k' + p.n + 32) + BitVec.ofNat 64 q)
        else v.mem (at' SG (t * tsl p) + BitVec.ofNat 64 q)) ∧
      Frame [⟨at' SG (t * tsl p), p.n⟩] v.mem v'.mem) := by
  have hn := hP.n32
  have h4 := hP.n4
  have hf := hE.scr_fit
  have hI : ixOf σ S p t < 2 ^ 14 := Nat.lt_of_lt_of_le (ix_lt p σ.mem S t) hP.pow_a
  have hsk := sk_in (p := p) ht
  obtain ⟨mlt, meq⟩ := cap_mask (c := c) (k' := k') (by omega_using [hc, hk]) hI
  rw [captureSk_eq, List.append_assoc, List.cons_append, List.cons_append, List.nil_append]
  refine wp_dp (op := .add) (eval_imm (Wots4.enc_small (by omega_using [hk]))) fun v₁ u₁ =>
    wp_dp (op := .eor) (eval_reg _ _) fun v₂ u₂ => ?_
  have e2 : v₂.gpr .r2 = BitVec.ofNat 32 (c + k') ^^^ BitVec.ofNat 32 (ixOf σ S p t) := by
    rw [u₂.gpr]; simp only [dpAp]
    rw [u₁.gpr, u₁.other _ (by decide), h1, h6]; simp only [dpAp]; rw [← BitVec.ofNat_add]
  refine maskZero_ok (by rw [e2]; exact mlt) fun v₃ u₃ => ?_
  have g3 : ∀ g, g ≠ .r2 → v₃.gpr g = v.gpr g := fun g h => by
    rw [u₃.other _ h, u₂.other _ h, u₁.other _ h]
  have m3 : v₃.mem = v.mem := by rw [u₃.mem, u₂.mem, u₁.mem]
  have k3 : Keep v v₃ := (upd_keep u₁).trans ((upd_keep u₂).trans (upd_keep u₃))
  have hm : v₃.gpr .r2 = if decide (c + k' = ixOf σ S p t) then BitVec.allOnes 32 else 0 := by
    rw [u₃.gpr, e2]
    by_cases hq : c + k' = ixOf σ S p t
    · rw [ite_eq_left (meq.mpr hq), decide_eq_true hq, ite_eq_left rfl]
    · rw [ite_eq_right (fun h => hq (meq.mp h)), decide_eq_false hq, ite_eq_right Bool.false_ne_true]
  have r4 : v₃.gpr .r4 = S := by rw [g3 _ (by decide), hb.r4]
  have r8 : v₃.gpr .r8 = SG + BitVec.ofNat 32 (t * tsl p) := by rw [g3 _ (by decide), h8]
  have a8 : at' (v₃.gpr .r8) 0 = at' SG (t * tsl p) := by
    rw [r8, hE.sig_at (by omega_using [hsk, hn, hP.n16]), Nat.add_zero]
  have t8 : (v₃.gpr .r8).toNat = SG.toNat + t * tsl p := by
    rw [r8, hE.sig_toNat (by omega_using [hsk, hn, hP.n16])]
  have hsf := hE.sig_fit
  have lb : Layout.laneA k' + (p.n + 32) + p.n ≤ 3264 := by flay
  refine WP.mono (xorWords_ok (s := v₃) (dst := .r8) (src := .r4) (ty := .r3) (m := .r2)
    ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩ hm
    (d₁ := Layout.laneA k' + (Wots4.L p).msgOff) (d₂ := 0) (W := p.n / 4) (fun _ => rfl)
    (fun w => (Nat.zero_add _).symm) (by simp only [Layout.msgOff]; omega_using [lb, h4])
    (by omega_using [h4, hn]) (by rw [r4]; simp only [Layout.msgOff]; omega_using [lb, h4, hf])
    (by rw [t8]; omega_using [hsk, hsf, h4])
    (by rw [r4, h4]; exact in_scr' (hE.scr_mem (by rw [k3.wr, hb.wr])) (by simp only [Layout.msgOff]; omega_using [lb]))
    (by rw [a8, h4]; exact hE.inSig (by rw [k3.wr, hb.wr]) hsk (by have := hP.n16; omega_using [this]))
    (by rw [a8, r4, h4]; exact hE.dsig hsk (by simp only [Layout.msgOff]; flay))) fun v' x => ?_
  rw [a8, r4, h4] at x
  have xf := x.frame
  rw [m3] at xf
  refine ⟨(hb.same k3.rd k3.wr k3.sp m3 (g3 _ (by decide)) (g3 _ (by decide))).mono hP x.keep.rd x.keep.wr
      x.keep.sp (x.gpr _ (by decide) (by decide)) (x.gpr _ (by decide) (by decide)) x.frame
      (fun r hr => by rw [List.mem_singleton.mp hr]; exact wok_sig hE hsk),
    fun g h2 h3 h12 => by rw [x.gpr g h12 h3, g3 g h2], fun q hq => ?_, xf⟩
  rw [x.bytes q hq, m3]
  simp only [decide_eq_true_eq]
  rfl


/-- The four captures, from `r1 = c`, the lanes' messages the private key
values of `t·2^a + c` to `t·2^a + c + 3`. -/
theorem caps_ok (hP : FP p) (hE : Entry p σ S SG KP pk a16 sk) {t c : Nat} (ht : t < p.k) (hc : c + 4 ≤ 2 ^ 14)
    {v : State} (hb : Base hE v) (h1 : v.gpr .r1 = BitVec.ofNat 32 c)
    (h6 : v.gpr .r6 = BitVec.ofNat 32 (ixOf σ S p t)) (h8 : v.gpr .r8 = SG + BitVec.ofNat 32 (t * tsl p))
    (hmsg : ∀ k < 4, la p v.mem S k 32 p.n = skv p sk pk a16 KP (t * 2 ^ p.a + c + k))
    (hsk : SkP hE t c v.mem) :
    WP isa (.block ((List.range 4).flatMap (Impl.SlhDsa.Arm.Fors.captureSk ⟨p.n, p.len⟩))) v (fun v' =>
      Base hE v' ∧ (∀ g, g ≠ .r2 → g ≠ .r3 → g ≠ .r12 → v'.gpr g = v.gpr g) ∧ SkP hE t (c + 4) v'.mem ∧
      Frame [⟨at' SG (t * tsl p), p.n⟩] v.mem v'.mem) := by
  have hn := hP.n32
  have hsk' := sk_in (p := p) ht
  let P : Nat → State → Prop := fun i v' => Base hE v' ∧ (∀ g, g ≠ .r2 → g ≠ .r3 → g ≠ .r12 → v'.gpr g = v.gpr g) ∧
    SkP hE t (c + i) v'.mem ∧ Frame [⟨at' SG (t * tsl p), p.n⟩] v.mem v'.mem
  refine wp_range_flatMap (P := P) 4 ⟨hb, fun _ _ _ _ => rfl, hsk, Frame.refl _ _⟩ fun i hi v₁ ⟨hb₁, g₁, s₁, f₁⟩ => ?_
  refine WP.mono (cap1_ok hP hE ht hi hc hb₁ (by rw [g₁ _ (by decide) (by decide) (by decide), h1])
    (by rw [g₁ _ (by decide) (by decide) (by decide), h6]) (by rw [g₁ _ (by decide) (by decide) (by decide), h8]))
    fun v₂ ⟨hb₂, g₂, x₂, f₂⟩ => ⟨hb₂, fun g h2 h3 h12 => by rw [g₂ g h2 h3 h12, g₁ g h2 h3 h12], fun q hq => ?_,
      f₁.trans f₂⟩
  have hmk : v₁.mem (at' S (Layout.laneA i + p.n + 32) + BitVec.ofNat 64 q) =
      (skv p sk pk a16 KP (t * 2 ^ p.a + c + i)).getD q 0 := by
    have e := hmsg i hi
    have hl : la p v₁.mem S i 32 p.n = la p v.mem S i 32 p.n := by
      refine bytesAt_frame f₁ (fun r hr => ?_) (by omega_using [hn])
      rw [List.mem_singleton.mp hr]
      exact (hE.dsig hsk' (by flay)).symm
    rw [← e, ← hl, Levels.getD_bytesAt _ _ hq]
  rw [x₂ q hq, s₁ q hq]
  by_cases e : c + i = ixOf σ S p t
  · rw [ite_eq_left e, ite_eq_right (by omega_using [e]), ite_eq_left (by omega_using [e]), hmk, ← e,
      Nat.add_assoc]
    exact BitVec.zero_xor
  · rw [ite_eq_right e]
    by_cases e' : ixOf σ S p t < c + i
    · rw [ite_eq_left e', ite_eq_left (by omega_using [e'])]
    · rw [ite_eq_right e', ite_eq_right (by omega_using [e', e])]

/-- The lanes' type, `FORS_TREE`. -/
theorem types_ok (hP : FP p) (hE : Entry p σ S SG KP pk a16 sk) {X : Nat} {M : Nat → List Byte} {v : State}
    (hb : Base hE v) (hl : ∀ k < 4, LaneA p v.mem S k 6 KP 0 (X + k) (M k)) :
    WP isa (.block ((List.range 4).flatMap fun k' =>
      Impl.SlhDsa.Arm.setField .r4 (Layout.laneA k' + (Wots4.L p).adrsOff + 16) 3)) v (fun v' =>
      Base hE v' ∧ (∀ g, g ≠ .r12 → v'.gpr g = v.gpr g) ∧ (∀ k < 4, LaneA p v'.mem S k 3 KP 0 (X + k) (M k)) ∧
      Frame (lanesR p S) v.mem v'.mem) := by
  have hn := hP.n32
  have hz := hP.sz
  let P : Nat → State → Prop := fun i v' => Base hE v' ∧ (∀ g, g ≠ .r12 → v'.gpr g = v.gpr g) ∧
    (∀ k < 4, LaneA p v'.mem S k (if k < i then 3 else 6) KP 0 (X + k) (M k)) ∧ Frame (lanesR p S) v.mem v'.mem
  refine WP.mono (wp_range_flatMap (P := P) 4 ⟨hb, fun _ _ => rfl, fun k hk => by
      rw [ite_eq_right (Nat.not_lt_zero k)]; exact hl k hk, Frame.refl _ _⟩ fun i hi v₁ ⟨hb₁, g₁, l₁, f₁⟩ => ?_)
    fun v' ⟨hb', g', l', f'⟩ => ⟨hb', g', fun k hk => by have := l' k hk; rwa [ite_eq_left hk] at this, f'⟩
  rw [← List.append_nil (Impl.SlhDsa.Arm.setField _ _ _)]
  have lb : Layout.laneA i + 128 ≤ 3264 := by flay
  refine fieldS_ok hP hE hb₁ (d := Layout.laneA i + (Wots4.L p).adrsOff + 16) (v := 3)
    (by simp only [Layout.adrsOff]; omega_using [lb, hn]) (by decide)
    (by simp only [Layout.adrsOff]; rw [Nat.add_assoc]; exact wok_laneA hP S SG hi (Nat.le_refl _) (by omega_using [hn]))
    fun v₂ hb₂ g₂ y₂ f₂ => WP.block_nil ⟨hb₂, fun g h => by rw [g₂ g h, g₁ g h], fun k hk => ?_,
      f₁.trans (f₂.sub fun r hr => ?_)⟩
  · simp only [Layout.adrsOff] at f₂ y₂
    by_cases e : k = i
    · subst e
      have := (l₁ k hk).set16 hz hk f₂ y₂
      rwa [ite_eq_left (Nat.lt_succ_self k)]
    · rw [show (if k < i + 1 then 3 else 6) = (if k < i then 3 else 6) by
        by_cases h' : k < i
        · rw [ite_eq_left h', ite_eq_left (by omega_using [h'])]
        · rw [ite_eq_right h', ite_eq_right (by omega_using [h', e])]]
      exact (l₁ k hk).keep' hz f₂ hi hk (Ne.symm e) (by omega_using []) (by omega_using [])
  · rw [List.mem_singleton.mp hr]
    exact ⟨laneR p S i, List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩,
      by simp only [Layout.adrsOff]; exact la_sub (by omega_using []) (by omega_using [])⟩


/-- A lane of `A` is kept by writes apart from it. -/
theorem laneA_disj (hP : FP p) {m m' : Mem} {k ty κ c h : Nat} {M : List Byte} (hl : LaneA p m S k ty κ c h M)
    {W : List Region} (hf : Frame W m m') (hd : ∀ r ∈ W, Region.Disjoint (laneR p S k) r) :
    LaneA p m' S k ty κ c h M := by
  have hn := hP.n32
  have e : ∀ o l, 16 ≤ o → o + l ≤ p.n + 32 → la p m' S k o l = la p m S k o l := fun o l h₁ h₂ =>
    bytesAt_frame hf (fun r hr => (hd r hr).sub_left (la_sub h₁ h₂)) (by
      have : l ≤ 64 := by omega_using [h₂, hn, h₁]
      omega_using [this])
  exact ⟨by rw [e 16 4 (by omega_using []) (by omega_using [hn]), hl.f16],
    by rw [e 20 4 (by omega_using []) (by omega_using [hn]), hl.f20],
    by rw [e 24 4 (by omega_using []) (by omega_using [hn]), hl.f24],
    by rw [e 28 4 (by omega_using []) (by omega_using [hn]), hl.f28],
    by rw [e 32 p.n (by omega_using []) (by omega_using []), hl.msg]⟩

/-- The lanes are apart from the signature. -/
theorem laneR_sig (hP : FP p) (hE : Entry p σ S SG KP pk a16 sk) {k : Nat} (hk : k < 4) {o l : Nat}
    (h : o + l ≤ p.forsSigLen) : Region.Disjoint (laneR p S k) ⟨at' SG o, l⟩ := by
  have hn := hP.n32
  exact (hE.dsig h (by flay)).symm

/-- The captures and the lanes' type `FORS_TREE`. -/
theorem capT_ok (hP : FP p) (hE : Entry p σ S SG KP pk a16 sk) {t u j : Nat} (ht : t < p.k)
    (hc : u * 2 ^ sh p.a + j + 4 ≤ 2 ^ 14) {w₀ w : State}
    (h : LS hE t u j w₀ 6 (fun k => skv p sk pk a16 KP (lX p t u j + k)) (u * 2 ^ sh p.a + j) w) :
    WP isa (.block (([.dp .add .r1 .r9 (.reg .r10)] : List Instr) ++ (List.range 4).flatMap (Impl.SlhDsa.Arm.Fors.captureSk ⟨p.n, p.len⟩) ++
      (List.range 4).flatMap (fun k' => Impl.SlhDsa.Arm.setField .r4 (Layout.laneA k' + (Wots4.L p).adrsOff + 16) 3))) w
      (LS hE t u j w₀ 3 (fun k => skv p sk pk a16 KP (lX p t u j + k)) (u * 2 ^ sh p.a + j + 4)) := by
  have hsk' := sk_in (p := p) ht
  refine WP.block_append (WP.block_append (wp_addr fun v₁ u₁ => WP.block_nil ?_))
  have hb₁ := h.lr.base.upd u₁ (by decide) (by decide)
  have e1 : v₁.gpr .r1 = BitVec.ofNat 32 (u * 2 ^ sh p.a + j) := by
    rw [u₁.gpr, h.lr.r9, h.lr.r10, ← BitVec.ofNat_add]
  have g1 : ∀ g, g ≠ .r1 → v₁.gpr g = w.gpr g := fun g hg => u₁.other g hg
  refine WP.mono (caps_ok hP hE ht hc hb₁ e1 (by rw [g1 _ (by decide), h.lr.r6]) (by rw [g1 _ (by decide), h.lr.r8])
    (fun k hk => by rw [u₁.mem, (h.lanes k hk).msg, show lX p t u j + k = t * 2 ^ p.a + (u * 2 ^ sh p.a + j) + k by
      simp only [lX]; omega_using []]) (by rw [u₁.mem]; exact h.sk)) fun v₂ ⟨hb₂, g₂, s₂, f₂⟩ => ?_
  have hl₂ : ∀ k < 4, LaneA p v₂.mem S k 6 KP 0 (lX p t u j + k) (skv p sk pk a16 KP (lX p t u j + k)) :=
    fun k hk => by
      rw [u₁.mem] at f₂
      exact laneA_disj hP (h.lanes k hk) f₂ fun r hr => by rw [List.mem_singleton.mp hr]; exact laneR_sig hP hE hk hsk'
  refine WP.mono (types_ok hP hE hb₂ hl₂) fun v₃ ⟨hb₃, g₃, l₃, f₃⟩ => ⟨h.lr.of hb₃ fun g hg => ?_, l₃,
    s₂.keep hP f₃ fun r hr => ?_, ?_⟩
  · rw [g₃ g (by revert hg; revert g; decide), g₂ g (by revert hg; revert g; decide) (by revert hg; revert g; decide)
      (by revert hg; revert g; decide), g1 g (by revert hg; revert g; decide)]
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hr
    exact (laneR_sig hP hE (List.mem_range.mp hk) hsk').symm
  · rw [u₁.mem] at f₂
    exact (h.frame.trans (f₂.sub fun r hr => ⟨_, by rw [List.mem_singleton.mp hr]; simp [leafW], fun _ h => h⟩)).trans
      (f₃.mono fun r hr => List.mem_append_left _ hr)


/-! ## The leaves to the nodes -/

/-- The copies of the lanes' messages to nodes `j` to `j + 3`, from
`r0 = scratch + oN + j·n`. -/
theorem outs_ok (hP : FP p) (hE : Entry p σ S SG KP pk a16 sk) {t j : Nat} (ht : t < p.k) (hj : j + 4 ≤ 512)
    {ty X c : Nat} {M : Nat → List Byte} {v : State} (hb : Base hE v)
    (h0 : v.gpr .r0 = S + BitVec.ofNat 32 (Layout.oN + j * p.n))
    (hl : ∀ k < 4, LaneA p v.mem S k ty KP 0 (X + k) (M k)) (hsk : SkP hE t c v.mem) :
    WP isa (.block ((List.range 4).flatMap fun k' =>
      Impl.SlhDsa.Arm.copyWords .r0 (p.n * k') .r4 (Layout.laneA k' + (Wots4.L p).msgOff) (p.n / 4))) v (fun v' =>
      Base hE v' ∧ (∀ g, g ≠ .r12 → v'.gpr g = v.gpr g) ∧ SkP hE t c v'.mem ∧
      (∀ k < 4, bytesAt v'.mem (at' S (Layout.oN + (j + k) * p.n)) p.n = M k) ∧
      Frame [⟨at' S (Layout.oN + j * p.n), 4 * p.n⟩] v.mem v'.mem) := by
  have hn := hP.n32
  have h4 := hP.n4
  have hf := hE.scr_fit
  have hsk' := sk_in (p := p) ht
  have hjn : (j + 4) * p.n ≤ 512 * 32 := Nat.mul_le_mul hj hn
  rw [Nat.add_mul] at hjn
  let P : Nat → State → Prop := fun i v' => Base hE v' ∧ (∀ g, g ≠ .r12 → v'.gpr g = v.gpr g) ∧
    (∀ k < 4, LaneA p v'.mem S k ty KP 0 (X + k) (M k)) ∧ SkP hE t c v'.mem ∧
    (∀ k < i, bytesAt v'.mem (at' S (Layout.oN + (j + k) * p.n)) p.n = M k) ∧
    Frame [⟨at' S (Layout.oN + j * p.n), 4 * p.n⟩] v.mem v'.mem
  refine WP.mono (wp_range_flatMap (P := P) 4 ⟨hb, fun _ _ => rfl, hl, hsk, fun _ h => absurd h (Nat.not_lt_zero _),
    Frame.refl _ _⟩ fun i hi v₁ ⟨hb₁, g₁, l₁, s₁, n₁, f₁⟩ => ?_) fun v' ⟨hb', g', _, s', n', f'⟩ => ⟨hb', g', s', n', f'⟩
  have r0 : v₁.gpr .r0 = S + BitVec.ofNat 32 (Layout.oN + j * p.n) := by rw [g₁ _ (by decide), h0]
  have r4 : v₁.gpr .r4 = S := hb₁.r4
  have hi4 : p.n * i + p.n ≤ 4 * p.n := by
    have := Nat.mul_le_mul_left p.n (show i + 1 ≤ 4 by omega_using [hi]); rw [Nat.mul_add, Nat.mul_one] at this
    omega_using [this]
  have a0 : at' (v₁.gpr .r0) (p.n * i) = at' S (Layout.oN + (j + i) * p.n) := by
    rw [r0, hE.scr_at (by flay), Nat.add_mul, Nat.mul_comm i p.n, Nat.add_assoc]
  have lb : Layout.laneA i + (p.n + 32) + p.n ≤ 3264 := by flay
  have dW : WOk p S SG ⟨at' S (Layout.oN + (j + i) * p.n), p.n⟩ := by
    refine wok_nodes S SG (by flay) ?_
    rw [Nat.add_mul, Nat.mul_comm i p.n]; flay
  refine WP.mono (copyWords_ok (s := v₁) (t := .r0) (sr := .r4) (d₁ := Layout.laneA i + (Wots4.L p).msgOff)
    (d₂ := p.n * i) (w := p.n / 4) (by decide) (by decide) (by simp only [Layout.msgOff]; omega_using [lb, h4])
    (by omega_using [h4, hi4, hn]) (by rw [r4]; simp only [Layout.msgOff]; omega_using [lb, h4, hf])
    (by rw [r0, hE.scr_toNat (by flay)]; rw [Nat.mul_comm p.n i] at hi4 ⊢; flay)
    (by rw [r4, h4]; exact in_scr' (hE.scr_mem hb₁.wr) (by simp only [Layout.msgOff]; omega_using [lb]))
    (by rw [a0, h4]; exact in_scr (hE.scr_mem hb₁.wr) (by rw [Nat.add_mul, Nat.mul_comm i p.n]; flay))
    (by rw [a0, r4, h4]; exact disj_scr S (.inr (by simp only [Layout.msgOff]; flay)) (by
      rw [Nat.add_mul, Nat.mul_comm i p.n]; flay) (by simp only [Layout.msgOff]; omega_using [lb]))) fun v₂ c => ?_
  rw [a0, r4, h4] at c
  have dl : ∀ k < 4, Region.Disjoint (laneR p S k) ⟨at' S (Layout.oN + (j + i) * p.n), p.n⟩ := fun k hk =>
    disj_scr S (.inl (by flay)) (by flay) (by rw [Nat.add_mul, Nat.mul_comm i p.n]; flay)
  refine ⟨hb₁.mono hP c.keep.rd c.keep.wr c.keep.sp (c.gpr _ (by decide) (by decide))
      (c.gpr _ (by decide) (by decide)) c.frame (fun r hr => by rw [List.mem_singleton.mp hr]; exact dW),
    fun g hg => by rw [c.gpr g hg hg, g₁ g hg], fun k hk => laneA_disj hP (l₁ k hk) c.frame fun r hr => by
      rw [List.mem_singleton.mp hr]; exact dl k hk,
    s₁.keep hP c.frame fun r hr => by
      rw [List.mem_singleton.mp hr]; exact hE.dsig hsk' (by rw [Nat.add_mul, Nat.mul_comm i p.n]; flay),
    fun k hk => ?_, f₁.trans (c.frame.sub fun r hr => ⟨_, List.mem_singleton_self _, by
      rw [List.mem_singleton.mp hr]; exact sub_scr S (by rw [Nat.add_mul]; omega_using [])
        (by rw [Nat.add_mul, Nat.mul_comm i p.n]; omega_using [hi4])⟩)⟩
  by_cases e : k = i
  · subst e
    rw [bytesAt_ext fun q hq => c.bytes q hq]
    show bytesAt v₁.mem (at' S (Layout.laneA k + (p.n + 32))) p.n = M k
    rw [← Nat.add_assoc]; exact (l₁ k hi).msg
  · rw [bytesAt_frame c.frame (fun r hr => by
      rw [List.mem_singleton.mp hr]
      have hk' : k < i := by omega_using [hk, e]
      exact disj_scr S (.inl (by
        have := Nat.mul_le_mul_right p.n (show j + k + 1 ≤ j + i by omega_using [hk']); rw [Nat.add_mul (j + k) 1, Nat.one_mul] at this
        omega_using [this])) (by
        have := Nat.mul_le_mul_right p.n (show j + k + 1 ≤ j + 4 by omega_using [hk', hi]); rw [Nat.add_mul (j + k) 1, Nat.one_mul, Nat.add_mul j 4] at this
        flay) (by rw [Nat.add_mul, Nat.mul_comm i p.n]; flay)) (by omega_using [hn])]
    exact n₁ k (by omega_using [hk, e])


/-- The leaves to nodes `j` to `j + 3`, and the next `j`, with Z set after the
last. -/
theorem out_ok (hP : FP p) (hE : Entry p σ S SG KP pk a16 sk) {t u j c : Nat} (ht : t < p.k)
    (hj : j + 4 ≤ 2 ^ sh p.a) {M : Nat → List Byte} {w₀ w : State} (h : LS hE t u j w₀ 3 M c w) :
    WP isa (.block (([Impl.SlhDsa.Arm.mov .r0 .r10] : List Instr) ++ Impl.SlhDsa.Arm.mulN p.n .r0 ++ ([.dp .add .r0 .r0 (.reg .r4)] : List Instr) ++
      Impl.SlhDsa.Arm.addI .r0 Layout.oN .r1 ++
      (List.range 4).flatMap (fun k' =>
        Impl.SlhDsa.Arm.copyWords .r0 (p.n * k') .r4 (Layout.laneA k' + (Wots4.L p).msgOff) (p.n / 4)) ++
      ([.dp .add .r10 .r10 (.imm 4)] : List Instr) ++ Impl.SlhDsa.Arm.subsI .r1 .r10 (2 ^ sh p.a) .r2)) w
    (fun w' => LR hE t u (j + 4) w' ∧ w'.z = decide (j + 4 = 2 ^ sh p.a) ∧ SkP hE t c w'.mem ∧
      (∀ k < 4, bytesAt w'.mem (at' S (Layout.oN + (j + k) * p.n)) p.n = M k) ∧
      Frame (leafW p S SG t j) w₀.mem w'.mem) := by
  have hn := hP.n32
  have hs := hP.pow_s
  have hl := h.lr
  rw [← List.append_nil (Impl.SlhDsa.Arm.subsI .r1 .r10 (2 ^ sh p.a) .r2)]
  simp only [List.append_assoc, List.singleton_append, Impl.SlhDsa.Arm.mov]
  refine wp_movr fun v₁ u₁ => mulN_ok hP.vp.nn fun v₂ u₂ => wp_addr fun v₃ u₃ => addI_ok (by decide) fun v₄ u₄ => ?_
  have hb₄ := (((hl.base.upd u₁ (by decide) (by decide)).upd u₂ (by decide) (by decide)).upd u₃ (by decide)
    (by decide)).same u₄.keep.rd u₄.keep.wr u₄.keep.sp u₄.mem (u₄.other _ (by decide) (by decide))
    (u₄.other _ (by decide) (by decide))
  have g4 : ∀ g, g ≠ .r0 → g ≠ .r1 → v₄.gpr g = w.gpr g := fun g h0 h1 => by
    rw [u₄.other _ h0 h1, u₃.other _ h0, u₂.other _ h0, u₁.other _ h0]
  have m4 : v₄.mem = w.mem := by rw [u₄.mem, u₃.mem, u₂.mem, u₁.mem]
  have e0 : v₄.gpr .r0 = S + BitVec.ofNat 32 (Layout.oN + j * p.n) := by
    rw [u₄.gpr, u₃.gpr, u₂.gpr, u₂.other _ (by decide), u₁.gpr, u₁.other _ (by decide),
      hl.r10, hl.base.r4, Wots4.toNat_small (by omega_using [hj, hs])]
    rw [BitVec.add_comm (BitVec.ofNat 32 (j * p.n)) S, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm (j * p.n)]
  refine WP.block_append (WP.mono (outs_ok (ty := 3) (X := lX p t u j) (c := c) (M := M) hP hE ht
    (by omega_using [hj, hs]) hb₄ e0
    (fun k hk => by rw [m4]; exact h.lanes k hk) (by rw [m4]; exact h.sk)) fun v₅ ⟨hb₅, g₅, s₅, n₅, f₅⟩ => ?_)
  refine wp_dp (op := .add) (eval_imm (by decide)) fun v₆ u₆ => subsI_ok (by decide) fun v₇ u₇ => WP.block_nil ?_
  have hb₆ := hb₅.upd u₆ (by decide) (by decide)
  have hb₇ := hb₆.same u₇.fl.rd u₇.fl.wr u₇.fl.sp u₇.fl.mem (u₇.other _ (by decide) (by decide))
    (u₇.other _ (by decide) (by decide))
  have e10 : v₆.gpr .r10 = BitVec.ofNat 32 (j + 4) := by
    rw [u₆.gpr]; simp only [dpAp]
    rw [g₅ _ (by decide), g4 _ (by decide) (by decide), hl.r10, show (4 : BitVec 32) = BitVec.ofNat 32 4 from rfl,
      ← BitVec.ofNat_add]
  have g7 : ∀ g ∈ [Reg.r6, .r7, .r8, .r9, .r11], v₇.gpr g = w.gpr g := fun g hg => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rw [u₇.other _ (by rcases hg with rfl | rfl | rfl | rfl | rfl <;> decide)
      (by rcases hg with rfl | rfl | rfl | rfl | rfl <;> decide),
      u₆.other _ (by rcases hg with rfl | rfl | rfl | rfl | rfl <;> decide),
      g₅ _ (by rcases hg with rfl | rfl | rfl | rfl | rfl <;> decide),
      g4 _ (by rcases hg with rfl | rfl | rfl | rfl | rfl <;> decide) (by rcases hg with rfl | rfl | rfl | rfl | rfl <;> decide)]
  have m7 : v₇.mem = v₅.mem := by rw [u₇.fl.mem, u₆.mem]
  refine ⟨⟨hb₇, by rw [g7 _ (by decide), hl.r6], by rw [g7 _ (by decide), hl.r7], by rw [g7 _ (by decide), hl.r8],
    by rw [g7 _ (by decide), hl.r9], by rw [u₇.other _ (by decide) (by decide), e10], by rw [g7 _ (by decide), hl.r11]⟩,
    ?_, by rw [m7]; exact s₅, fun k hk => by rw [m7]; exact n₅ k hk, ?_⟩
  · rw [u₇.fl.z, e10]
    exact Levels.z_sub (by omega_using [hj, hs]) (by omega_using [hs])
  · rw [m4] at f₅
    rw [m7]
    exact h.frame.trans (f₅.mono fun r hr => by
      rw [List.mem_singleton.mp hr]; simp only [leafW, List.mem_append, List.mem_cons]; simp)


/-! ## Four leaves -/

theorem LS.congr {hE : Entry p σ S SG KP pk a16 sk} {t u j ty c : Nat} {M M' : Nat → List Byte} {w₀ w : State}
    (h : LS hE t u j w₀ ty M c w) (e : ∀ k < 4, M k = M' k) : LS hE t u j w₀ ty M' c w :=
  ⟨h.lr, fun k hk => by rw [← e k hk]; exact h.lanes k hk, h.sk, h.frame⟩

/-- Leaves `j` to `j + 3` of subtree `u` are in tree `t`. -/
theorem leaf_bound (hP : FP p) {u j : Nat} (hu : u < 2 ^ (p.a - sh p.a)) (hj : j + 4 ≤ 2 ^ sh p.a) :
    u * 2 ^ sh p.a + j + 4 ≤ 2 ^ p.a := by
  have := Nat.mul_le_mul_right (2 ^ sh p.a) (show u + 1 ≤ 2 ^ (p.a - sh p.a) by omega_using [hu])
  rw [Nat.succ_mul, ← pow_split p hP.sa] at this
  omega_using [this, hj]

theorem lX_bound (hP : FP p) {t u j : Nat} (ht : t < p.k) (hu : u < 2 ^ (p.a - sh p.a)) (hj : j + 4 ≤ 2 ^ sh p.a) :
    lX p t u j + 4 ≤ p.k * 2 ^ p.a := by
  have h1 := leaf_bound hP hu hj
  have := Nat.mul_le_mul_right (2 ^ p.a) (show t + 1 ≤ p.k by omega_using [ht])
  rw [Nat.succ_mul] at this
  simp only [lX]; omega_using [this, h1]

/-- Leaves `j` to `j + 3` of subtree `u` of tree `t`. -/
theorem leaf_ok (hP : FP p) (hE : Entry p σ S SG KP pk a16 sk) (T : Thash4Impl p.family p.n) (name : String)
    {t u j : Nat} (ht : t < p.k) (hu : u < 2 ^ (p.a - sh p.a)) (hj : j + 4 ≤ 2 ^ sh p.a) {w : State}
    (hl : LR hE t u j w) (hsk : SkP hE t (u * 2 ^ sh p.a + j) w.mem) :
    WP isa (Impl.SlhDsa.Arm.Fors.leafBody ⟨p.n, p.len⟩ p.a name T.code) w (fun w' =>
      LR hE t u (j + 4) w' ∧ w'.z = decide (j + 4 = 2 ^ sh p.a) ∧ SkP hE t (u * 2 ^ sh p.a + j + 4) w'.mem ∧
      (∀ k < 4, bytesAt w'.mem (at' S (Layout.oN + (j + k) * p.n)) p.n = node p sk pk a16 KP (lX p t u j + k) 0) ∧
      Frame (leafW p S SG t j) w.mem w'.mem) := by
  have hb1 := leaf_bound hP hu hj
  have hb2 := lX_bound hP ht hu hj
  have hka := hP.ka
  have ha := hP.pow_a
  unfold Impl.SlhDsa.Arm.Fors.leafBody
  refine WP.seq (WP.mono (setupS_ok hP hE ht (by omega_using [hb2, hka]) hl hsk) fun w₁ h₁ => ?_)
  refine WP.seq (WP.mono (lcall_ok hP hE T name ht h₁) fun w₂ h₂ => ?_)
  have h₂' := h₂.congr (M' := fun k => skv p sk pk a16 KP (lX p t u j + k)) fun k _ => prf_out hP hE _
  refine WP.seq (WP.mono (capT_ok hP hE ht (by omega_using [hb1, ha]) h₂') fun w₃ h₃ => ?_)
  refine WP.seq (WP.mono (lcall_ok hP hE T name ht h₃) fun w₄ h₄ => ?_)
  have h₄' := h₄.congr (M' := fun k => node p sk pk a16 KP (lX p t u j + k) 0) fun k _ => F_out hP hE _
  exact out_ok hP hE ht hj h₄'

end VG.Proof.SlhDsa.Arm.Fors
