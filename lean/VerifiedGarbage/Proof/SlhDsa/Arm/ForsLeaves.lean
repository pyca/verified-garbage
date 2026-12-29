module

-- separate module: four leaves, apart from the leaves' loop so that the parts of FORS's proof build in parallel.

public import VerifiedGarbage.Proof.SlhDsa.Arm.ForsLeaf
public import VerifiedGarbage.Proof.SlhDsa.Arm.LevelsBase
import VerifiedGarbage.Proof.SlhDsa.Lemmas
import VerifiedGarbage.Proof.Framework.Arm.Exec
import VerifiedGarbage.Proof.Framework.Arm.ZeroLoop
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

theorem FP.a31 (h : FP p) : 1 ≤ p.a ∧ p.a ≤ 31 := by
  have h₁ := h.s6; have h₂ := h.s9; have h₃ := h.sa; have h₄ := h.as5
  omega_using [h₁, h₂, h₃, h₄]

/-- `t·2^a`, from the tree `t`, as an offset from the leaf `x` of the tree. -/
theorem treeLeaf (x t a : Nat) :
    BitVec.ofNat 32 x + BitVec.ofNat 32 t <<< a = BitVec.ofNat 32 (t * 2 ^ a + x) := by
  rw [Nat.add_comm, BitVec.ofNat_add]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mod_mul_mod]

/-- The registers at leaf `j` of subtree `u` of tree `t`. -/
structure LR (hE : Entry p σ S SG KP pk a16 sk) (t u j : Nat) (w : State) : Prop where
  base : Base hE w
  r6 : w.gpr .r6 = BitVec.ofNat 32 (ixOf σ S p t)
  r7 : w.gpr .r7 = BitVec.ofNat 32 t
  r8 : w.gpr .r8 = SG + BitVec.ofNat 32 (t * tsl p)
  r9 : w.gpr .r9 = BitVec.ofNat 32 (u * 2 ^ sh p.a)
  r10 : w.gpr .r10 = BitVec.ofNat 32 j

/-- The registers `LR` fixes. -/
abbrev lrRegs : List Reg := [.r6, .r7, .r8, .r9, .r10]

theorem LR.of {hE : Entry p σ S SG KP pk a16 sk} {t u j : Nat} {w w' : State} (h : LR hE t u j w) (hb : Base hE w')
    (hg : ∀ g ∈ lrRegs, w'.gpr g = w.gpr g) : LR hE t u j w' :=
  ⟨hb, by rw [hg _ (by decide), h.r6], by rw [hg _ (by decide), h.r7], by rw [hg _ (by decide), h.r8],
    by rw [hg _ (by decide), h.r9], by rw [hg _ (by decide), h.r10]⟩

/-- The private key value part of tree `t`'s signature, once the leaves
below `c` have been captured. -/
def SkP (_hE : Entry p σ S SG KP pk a16 sk) (t c : Nat) (m : Mem) : Prop :=
  ∀ q < p.n, m (at' SG (t * tsl p) + BitVec.ofNat 64 q) =
    if ixOf σ S p t < c then (skv p sk pk a16 KP (t * 2 ^ p.a + ixOf σ S p t)).getD q 0 else 0

/-! ## The lanes for the private key values -/

/-- The setup's code. -/
abbrev setupCode (p : Params) : Prog isa :=
  .seq (.block (([.dp .add .r0 .r9 (.shifted .r7 .lsl p.a), .dp .add .r0 .r0 (.reg .r10)] : List Instr) ++
      Impl.SlhDsa.Arm.lea .r2 .r4 (Layout.laneA 0) ++ ([.mov .r3 (.imm 4)] : List Instr)))
    (.loop (.block (Impl.SlhDsa.Arm.Fors.setupStep ⟨p.n, p.len⟩)) .ne)

/-- Before step `i` of the setup's loop. -/
structure SetI (hE : Entry p σ S SG KP pk a16 sk) (w : State) (X i : Nat) (v : State) : Prop where
  base : Base hE v
  gpr : ∀ g, g ≠ .r0 → g ≠ .r2 → g ≠ .r3 → g ≠ .r12 → v.gpr g = w.gpr g
  lanes : ∀ k < i, LaneA p v.mem S k 6 KP 0 (X + k) sk
  frame : Frame (lanesR p S) w.mem v.mem
  r0 : v.gpr .r0 = BitVec.ofNat 32 (X + i)
  r2 : v.gpr .r2 = S + BitVec.ofNat 32 (Layout.laneA i)
  r3 : v.gpr .r3 = BitVec.ofNat 32 (4 - i)

/-- The lanes of `A` for `PRF` of leaves `X` to `X + 3`, a lane a step. -/
theorem setup_ok (hP : FP p) (hE : Entry p σ S SG KP pk a16 sk) {t u j : Nat}
    (hX : t * 2 ^ p.a + u * 2 ^ sh p.a + j + 4 < 2 ^ 32) {w : State} (hl : LR hE t u j w) :
    WP isa (setupCode p) w
      (fun w' => Base hE w' ∧ (∀ g, g ≠ .r0 → g ≠ .r2 → g ≠ .r3 → g ≠ .r12 → w'.gpr g = w.gpr g) ∧
        (∀ k < 4, LaneA p w'.mem S k 6 KP 0 (t * 2 ^ p.a + u * 2 ^ sh p.a + j + k) sk) ∧
        Frame (lanesR p S) w.mem w'.mem) := by
  have hz := hP.sz
  have hn := hP.n32
  refine WP.seq ?_
  simp only [List.cons_append, List.nil_append]
  refine wp_dp (op := .add) (eval_lsl hP.a31) fun w₁ v₁ => wp_addr fun w₂ v₂ => lea_ok (d := .r2) (b := .r4) (.inl (by decide)) fun w₃ v₃ =>
    wp_mov (eval_imm (by decide)) fun w₄ v₄ => WP.block_nil ?_
  have hb₄ := (((hl.base.upd v₁ (by decide) (by decide)).upd v₂ (by decide) (by decide)).upd v₃ (by decide)
    (by decide)).upd v₄ (by decide) (by decide)
  let X := t * 2 ^ p.a + u * 2 ^ sh p.a + j
  have e0 : w₄.gpr .r0 = BitVec.ofNat 32 (X + 0) := by
    rw [v₄.other _ (by decide), v₃.other _ (by decide), v₂.gpr, v₁.gpr, v₁.other _ (by decide)]
    simp only [dpAp]
    rw [hl.r9, hl.r7, treeLeaf, hl.r10, ← BitVec.ofNat_add]
    rfl
  refine WP.loop (M := isa) (fun m v => ∃ i, i < 4 ∧ m = 4 - i ∧ SetI hE w X i v) ?_ 4 w₄
    ⟨0, by decide, rfl, ⟨hb₄, fun g h0 h2 h3 _ => by rw [v₄.other _ h3, v₃.other _ h2, v₂.other _ h0, v₁.other _ h0],
      fun _ h => absurd h (Nat.not_lt_zero _), by rw [v₄.mem, v₃.mem, v₂.mem, v₁.mem]; exact Frame.refl _ _, e0,
      by rw [v₄.other _ (by decide), v₃.gpr, v₂.other _ (by decide), v₁.other _ (by decide), hl.base.r4],
      by rw [v₄.gpr]; rfl⟩⟩
  rintro m v ⟨i, hi, rfl, hv⟩
  refine WP.mono (setStep_ok hP hE hi hX hv.base hv.r0 hv.r2 hv.r3) fun v' ⟨hb', hg', hl', hf', r0', r2', r3', z'⟩ => ?_
  have S' : SetI hE w X (i + 1) v' := by
    refine ⟨hb', fun g h0 h2 h3 h12 => by rw [hg' g h0 h2 h3 h12, hv.gpr g h0 h2 h3 h12], fun k hk => ?_,
      hv.frame.trans (hf'.mono fun r hr => ?_), r0', r2', r3'⟩
    · by_cases e : k = i
      · subst e; exact hl'
      · exact (hv.lanes k (by omega_using [hk, e])).keep hz hf' hi (by omega_using [hk, hi]) (Ne.symm e)
    · rw [List.mem_singleton.mp hr]; exact List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
  by_cases e : i + 1 = 4
  · refine .inl ⟨by show some (!v'.z) = some false; rw [z', decide_eq_true e]; rfl, ?_⟩
    rw [e] at S'
    exact ⟨S'.base, S'.gpr, S'.lanes, S'.frame⟩
  · exact .inr ⟨by show some (!v'.z) = some true; rw [z', decide_eq_false e]; rfl, 4 - (i + 1), by omega_using [hi],
      i + 1, by omega_using [hi, e], rfl, S'⟩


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
    WP isa (setupCode p) w (LS hE t u j w 6 (fun _ => sk) (u * 2 ^ sh p.a + j)) := by
  have hn := hP.n32
  refine WP.mono (setup_ok hP hE hX hl) fun w' ⟨hb, hg, hla, hf⟩ => ⟨hl.of hb fun g hg' => hg g
    (by revert hg'; revert g; decide) (by revert hg'; revert g; decide) (by revert hg'; revert g; decide)
    (by revert hg'; revert g; decide), hla,
    hsk.keep hP hf fun r hr => ?_, hf.mono fun r hr => List.mem_append_left _ hr⟩
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hr
  have hk := List.mem_range.mp hk
  exact hE.dsig (sk_in ht) (by flay)


/-! ## The capture of the tree's private key value -/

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
theorem capStep_eq (L : Layout) : Impl.SlhDsa.Arm.Fors.capStep L =
    ([.dp .eor .r2 .r1 (.reg .r6)] : List Instr) ++ Impl.SlhDsa.Arm.maskZero .r2 ++
      ((List.range (L.n / 4)).flatMap (fun w => xorWord .r8 .lr .r3 .r2 (L.msgOff + 4 * w) (4 * w)) ++
      (Impl.SlhDsa.Arm.setField .lr (L.adrsOff + 16) 3 ++
      ([.dp .add .r1 .r1 (.imm 1), .dp .add .lr .lr (.imm (BitVec.ofNat 32 Layout.strideA)),
        .subs .r0 .r0 (.imm 1)] : List Instr))) := by
  simp only [Impl.SlhDsa.Arm.Fors.capStep, List.append_assoc]; rfl

/-- A step of the capture: lane `k'` (at `lr`) XORed into the private key
value part of the signature if `c + k'` (`r1`) is the tree's index, and the
lane's type `FORS_TREE`; then `r1`, `lr` and the count `r0` to lane `k' + 1`. -/
theorem capStepF_ok (hP : FP p) (hE : Entry p σ S SG KP pk a16 sk) {t c k' : Nat} (ht : t < p.k) (hk : k' < 4)
    (hc : c + 4 ≤ 2 ^ 14) {v : State} (hb : Base hE v) (h1 : v.gpr .r1 = BitVec.ofNat 32 (c + k'))
    (h6 : v.gpr .r6 = BitVec.ofNat 32 (ixOf σ S p t)) (h8 : v.gpr .r8 = SG + BitVec.ofNat 32 (t * tsl p))
    (hlr : v.gpr .lr = S + BitVec.ofNat 32 (Layout.laneA k')) (h0 : v.gpr .r0 = BitVec.ofNat 32 (4 - k'))
    {X : Nat} {M : List Byte} (hl : LaneA p v.mem S k' 6 KP 0 X M) :
    WP isa (.block (Impl.SlhDsa.Arm.Fors.capStep ⟨p.n, p.len⟩)) v (fun v' => Base hE v' ∧
      (∀ g, g ≠ .r0 → g ≠ .r1 → g ≠ .r2 → g ≠ .r3 → g ≠ .r12 → g ≠ .lr → v'.gpr g = v.gpr g) ∧
      (∀ q < p.n, v'.mem (at' SG (t * tsl p) + BitVec.ofNat 64 q) =
        if c + k' = ixOf σ S p t then
          v.mem (at' SG (t * tsl p) + BitVec.ofNat 64 q) ^^^ v.mem (at' S (Layout.laneA k' + p.n + 32) + BitVec.ofNat 64 q)
        else v.mem (at' SG (t * tsl p) + BitVec.ofNat 64 q)) ∧
      LaneA p v'.mem S k' 3 KP 0 X M ∧
      Frame [⟨at' SG (t * tsl p), p.n⟩, ⟨at' S (Layout.laneA k' + p.n + 16), 4⟩] v.mem v'.mem ∧
      v'.gpr .r1 = BitVec.ofNat 32 (c + (k' + 1)) ∧ v'.gpr .lr = S + BitVec.ofNat 32 (Layout.laneA (k' + 1)) ∧
      v'.gpr .r0 = BitVec.ofNat 32 (4 - (k' + 1)) ∧ v'.z = decide (k' + 1 = 4)) := by
  have hn := hP.n32
  have hz := hP.sz
  have h4 := hP.n4
  have hf := hE.scr_fit
  have hI : ixOf σ S p t < 2 ^ 14 := Nat.lt_of_lt_of_le (ix_lt p σ.mem S t) hP.pow_a
  have hsk := sk_in (p := p) ht
  have lb : Layout.laneA k' + 128 ≤ 3264 := by flay
  obtain ⟨mlt, meq⟩ := cap_mask (c := c) (k' := k') (by omega_using [hc, hk]) hI
  rw [capStep_eq, List.append_assoc, List.cons_append, List.nil_append]
  refine wp_dp (op := .eor) (eval_reg _ _) fun v₂ u₂ => ?_
  have e2 : v₂.gpr .r2 = BitVec.ofNat 32 (c + k') ^^^ BitVec.ofNat 32 (ixOf σ S p t) := by
    rw [u₂.gpr]; simp only [dpAp]; rw [h1, h6]
  refine maskZero_ok (by rw [e2]; exact mlt) fun v₃ u₃ => ?_
  have g3 : ∀ g, g ≠ .r2 → v₃.gpr g = v.gpr g := fun g h => by rw [u₃.other _ h, u₂.other _ h]
  have m3 : v₃.mem = v.mem := by rw [u₃.mem, u₂.mem]
  have k3 : Keep v v₃ := (upd_keep u₂).trans (upd_keep u₃)
  have hm : v₃.gpr .r2 = if decide (c + k' = ixOf σ S p t) then BitVec.allOnes 32 else 0 := by
    rw [u₃.gpr, e2]
    by_cases hq : c + k' = ixOf σ S p t
    · rw [ite_eq_left (meq.mpr hq), decide_eq_true hq, ite_eq_left rfl]
    · rw [ite_eq_right (fun h => hq (meq.mp h)), decide_eq_false hq, ite_eq_right Bool.false_ne_true]
  have rl : v₃.gpr .lr = S + BitVec.ofNat 32 (Layout.laneA k') := by rw [g3 _ (by decide), hlr]
  have r8 : v₃.gpr .r8 = SG + BitVec.ofNat 32 (t * tsl p) := by rw [g3 _ (by decide), h8]
  have a8 : at' (v₃.gpr .r8) 0 = at' SG (t * tsl p) := by
    rw [r8, hE.sig_at (by omega_using [hsk, hn, hP.n16]), Nat.add_zero]
  have t8 : (v₃.gpr .r8).toNat = SG.toNat + t * tsl p := by
    rw [r8, hE.sig_toNat (by omega_using [hsk, hn, hP.n16])]
  have al : at' (v₃.gpr .lr) (Wots4.L p).msgOff = at' S (Layout.laneA k' + p.n + 32) := by
    rw [rl, hE.scr_at (by simp only [Layout.msgOff]; omega_using [lb, hn])]; simp only [Layout.msgOff, Nat.add_assoc]
  have hsf := hE.sig_fit
  have hb₃ : Base hE v₃ := hb.same k3.rd k3.wr k3.sp m3 (g3 _ (by decide)) (g3 _ (by decide))
  refine WP.block_append (WP.mono (xorWords_ok (s := v₃) (dst := .r8) (src := .lr) (ty := .r3) (m := .r2)
    ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩ hm
    (d₁ := (Wots4.L p).msgOff) (d₂ := 0) (W := p.n / 4) (fun _ => rfl)
    (fun w => (Nat.zero_add _).symm) (by simp only [Layout.msgOff]; omega_using [h4, hn])
    (by omega_using [h4, hn]) (by rw [rl, hE.scr_toNat (by omega_using [lb])]; simp only [Layout.msgOff]
                                  omega_using [lb, h4, hf, hn])
    (by rw [t8]; omega_using [hsk, hsf, h4])
    (by rw [al, h4]; exact in_scr' (hE.scr_mem (by rw [k3.wr, hb.wr])) (by omega_using [lb, hn]))
    (by rw [a8, h4]; exact hE.inSig (by rw [k3.wr, hb.wr]) hsk (by have := hP.n16; omega_using [this]))
    (by rw [a8, al, h4]; exact hE.dsig hsk (by flay))) fun v₄ x => ?_)
  rw [a8, al, h4] at x
  have xf := x.frame
  rw [m3] at xf
  have hb₄ : Base hE v₄ := hb₃.mono hP x.keep.rd x.keep.wr x.keep.sp (x.gpr _ (by decide) (by decide))
    (x.gpr _ (by decide) (by decide)) x.frame (fun r hr => by rw [List.mem_singleton.mp hr]; exact wok_sig hE hsk)
  have g4 : ∀ g, g ≠ .r2 → g ≠ .r3 → g ≠ .r12 → v₄.gpr g = v.gpr g := fun g h2 h3 h12 => by
    rw [x.gpr g h12 h3, g3 g h2]
  have hl₄ : LaneA p v₄.mem S k' 6 KP 0 X M :=
    laneA_disj hP hl xf fun r hr => by rw [List.mem_singleton.mp hr]; exact laneR_sig hP hE hk hsk
  have rl₄ : v₄.gpr .lr = S + BitVec.ofNat 32 (Layout.laneA k') := by
    rw [g4 _ (by decide) (by decide) (by decide), hlr]
  simp only [Layout.adrsOff]
  refine fieldP_ok hP hE hb₄ (b := .lr) (o := Layout.laneA k') (d := p.n + 16) (v := 3) (by decide) rl₄
    (by omega_using [hn]) (by omega_using [lb, hn]) (by decide)
    (wok_laneA hP S SG hk (Nat.le_refl _) (by omega_using [hn])) fun v₅ hb₅ g₅ y₅ f₅ => ?_
  simp only [← Nat.add_assoc] at y₅ f₅
  have hl₅ : LaneA p v₅.mem S k' 3 KP 0 X M := hl₄.set16 hz hk f₅ y₅
  refine wp_addi (by decide) fun v₆ u₆ => wp_addi (by decide) fun v₇ u₇ => wp_subs (eval_imm (by decide))
    fun v₈ u₈ => WP.block_nil ?_
  have m₈ : v₈.mem = v₅.mem := by rw [u₈.fl.mem, u₇.mem, u₆.mem]
  have g₅' : ∀ g, g ≠ .r2 → g ≠ .r3 → g ≠ .r12 → v₅.gpr g = v.gpr g := fun g h2 h3 h12 => by
    rw [g₅ g h12, g4 g h2 h3 h12]
  refine ⟨hb₅.same (by rw [u₈.fl.rd, u₇.rd, u₆.rd]) (by rw [u₈.fl.wr, u₇.wr, u₆.wr]) (by rw [u₈.fl.sp, u₇.sp, u₆.sp])
      m₈ (by rw [u₈.other _ (by decide), u₇.other _ (by decide), u₆.other _ (by decide)])
      (by rw [u₈.other _ (by decide), u₇.other _ (by decide), u₆.other _ (by decide)]),
    fun g h0 h1 h2 h3 h12 hl' => by rw [u₈.other _ h0, u₇.other _ hl', u₆.other _ h1, g₅' g h2 h3 h12],
    fun q hq => ?_, by rw [m₈]; exact hl₅, ?_, ?_, ?_, ?_, ?_⟩
  · have hq' : v₅.mem (at' SG (t * tsl p) + BitVec.ofNat 64 q) = v₄.mem (at' SG (t * tsl p) + BitVec.ofNat 64 q) :=
      f₅.bytes (R := ⟨at' SG (t * tsl p), p.n⟩) (fun r hr => by rw [List.mem_singleton.mp hr]; exact hE.dsig hsk (by flay))
        (by show p.n ≤ 2 ^ 64; omega_using [hn]) hq
    rw [m₈, hq', x.bytes q hq, m3]
    simp only [decide_eq_true_eq]
  · rw [m₈]
    exact Wots4.frame_cat xf f₅ |>.mono fun r hr => by
      simp only [List.mem_append, List.mem_singleton] at hr
      rcases hr with rfl | rfl
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ List.mem_cons_self
  · rw [u₈.other _ (by decide), u₇.other _ (by decide), u₆.gpr, g₅' _ (by decide) (by decide) (by decide), h1,
      ← Nat.add_assoc, BitVec.ofNat_add (c + k') 1]
    rfl
  · rw [u₈.other _ (by decide), u₇.gpr, u₆.other _ (by decide), g₅ _ (by decide), rl₄, BitVec.add_assoc,
      ← BitVec.ofNat_add, ← laneA_eq', ← laneA_eq', Nat.add_mul, Nat.one_mul, Nat.add_assoc]
  · rw [u₈.gpr, u₇.other _ (by decide), u₆.other _ (by decide), g₅' _ (by decide) (by decide) (by decide), h0]
    exact VG.Arm.ZeroLoop.count_pred hk
  · rw [u₈.fl.z, u₇.other _ (by decide), u₆.other _ (by decide), g₅' _ (by decide) (by decide) (by decide), h0,
      VG.Arm.ZeroLoop.count_pred hk]
    exact VG.Arm.ZeroLoop.count_z (by decide) hk


/-- The capture's code. -/
abbrev capCode (p : Params) : Prog isa :=
  .seq (.block (([.dp .add .r1 .r9 (.reg .r10)] : List Instr) ++ Impl.SlhDsa.Arm.lea .lr .r4 (Layout.laneA 0) ++
      ([.mov .r0 (.imm 4)] : List Instr)))
    (.loop (.block (Impl.SlhDsa.Arm.Fors.capStep ⟨p.n, p.len⟩)) .ne)

/-- Before step `i` of the capture's loop. -/
structure CapI (hE : Entry p σ S SG KP pk a16 sk) (t u j : Nat) (w₀ w : State) (i : Nat) (v : State) : Prop where
  base : Base hE v
  lr : ∀ g ∈ lrRegs, v.gpr g = w.gpr g
  lanes : ∀ k < 4, LaneA p v.mem S k (if k < i then 3 else 6) KP 0 (lX p t u j + k) (skv p sk pk a16 KP (lX p t u j + k))
  sk : SkP hE t (u * 2 ^ sh p.a + j + i) v.mem
  frame : Frame (leafW p S SG t j) w₀.mem v.mem
  r1 : v.gpr .r1 = BitVec.ofNat 32 (u * 2 ^ sh p.a + j + i)
  rlr : v.gpr .lr = S + BitVec.ofNat 32 (Layout.laneA i)
  r0 : v.gpr .r0 = BitVec.ofNat 32 (4 - i)

theorem capT_ok (hP : FP p) (hE : Entry p σ S SG KP pk a16 sk) {t u j : Nat} (ht : t < p.k)
    (hc : u * 2 ^ sh p.a + j + 4 ≤ 2 ^ 14) {w₀ w : State}
    (h : LS hE t u j w₀ 6 (fun k => skv p sk pk a16 KP (lX p t u j + k)) (u * 2 ^ sh p.a + j) w) :
    WP isa (capCode p) w
      (LS hE t u j w₀ 3 (fun k => skv p sk pk a16 KP (lX p t u j + k)) (u * 2 ^ sh p.a + j + 4)) := by
  have hn := hP.n32
  have hz := hP.sz
  have hsk' := sk_in (p := p) ht
  let c := u * 2 ^ sh p.a + j
  refine WP.seq ?_
  simp only [List.cons_append, List.nil_append]
  refine wp_addr fun v₁ u₁ => lea_ok (d := .lr) (b := .r4) (.inl (by decide)) fun v₂ u₂ =>
    wp_mov (eval_imm (by decide)) fun v₃ u₃ => WP.block_nil ?_
  have hb₃ := ((h.lr.base.upd u₁ (by decide) (by decide)).upd u₂ (by decide) (by decide)).upd u₃ (by decide)
    (by decide)
  have m₃ : v₃.mem = w.mem := by rw [u₃.mem, u₂.mem, u₁.mem]
  refine WP.loop (M := isa) (fun m v => ∃ i, i < 4 ∧ m = 4 - i ∧ CapI hE t u j w₀ w i v) ?_ 4 v₃
    ⟨0, by decide, rfl, ⟨hb₃, fun g hg => by
        rw [u₃.other _ (by revert hg; revert g; decide), u₂.other _ (by revert hg; revert g; decide),
          u₁.other _ (by revert hg; revert g; decide)],
      fun k hk => by rw [m₃, ite_eq_right (Nat.not_lt_zero k)]; exact h.lanes k hk, by rw [m₃]; exact h.sk,
      by rw [m₃]; exact h.frame,
      by rw [u₃.other _ (by decide), u₂.other _ (by decide), u₁.gpr, h.lr.r9, h.lr.r10, ← BitVec.ofNat_add]; rfl,
      by rw [u₃.other _ (by decide), u₂.gpr, u₁.other _ (by decide), h.lr.base.r4], by rw [u₃.gpr]; rfl⟩⟩
  rintro m v ⟨i, hi, rfl, hv⟩
  have h6 : v.gpr .r6 = BitVec.ofNat 32 (ixOf σ S p t) := by rw [hv.lr _ (by decide), h.lr.r6]
  have h8 : v.gpr .r8 = SG + BitVec.ofNat 32 (t * tsl p) := by rw [hv.lr _ (by decide), h.lr.r8]
  have hli := hv.lanes i hi
  rw [ite_eq_right (Nat.lt_irrefl i)] at hli
  refine WP.mono (capStepF_ok hP hE (c := c) ht hi hc hv.base hv.r1 h6 h8 hv.rlr hv.r0 hli)
    fun v' ⟨hb', g', x', l', f', r1', rl', r0', z'⟩ => ?_
  have C' : CapI hE t u j w₀ w (i + 1) v' := by
    refine ⟨hb', fun g hg => by
        rw [g' g (by revert hg; revert g; decide) (by revert hg; revert g; decide) (by revert hg; revert g; decide)
          (by revert hg; revert g; decide) (by revert hg; revert g; decide) (by revert hg; revert g; decide),
          hv.lr g hg],
      fun k hk => ?_, fun q hq => ?_, hv.frame.trans (f'.sub fun r hr => ?_), r1', rl', r0'⟩
    · by_cases e : k = i
      · subst e; rw [ite_eq_left (Nat.lt_succ_self k)]; exact l'
      · rw [show (if k < i + 1 then 3 else 6) = (if k < i then 3 else 6) by
          by_cases h' : k < i
          · rw [ite_eq_left h', ite_eq_left (by omega_using [h'])]
          · rw [ite_eq_right h', ite_eq_right (by omega_using [h', e])]]
        refine laneA_disj hP (hv.lanes k hk) f' fun r hr => ?_
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact laneR_sig hP hE hk hsk'
        · rcases Nat.lt_or_gt_of_ne e with h' | h'
          · exact disj_scr S (.inl (by flay)) (by flay) (by flay)
          · exact disj_scr S (.inr (by flay)) (by flay) (by flay)
    · have hmk : v.mem (at' S (Layout.laneA i + p.n + 32) + BitVec.ofNat 64 q) =
          (skv p sk pk a16 KP (t * 2 ^ p.a + c + i)).getD q 0 := by
        rw [← Levels.getD_bytesAt v.mem (at' S (Layout.laneA i + p.n + 32)) hq]
        show (la p v.mem S i 32 p.n).getD q 0 = _
        rw [hli.msg, show lX p t u j + i = t * 2 ^ p.a + c + i by simp only [lX, c]; omega_using []]
      rw [x' q hq, hv.sk q hq]
      by_cases e : c + i = ixOf σ S p t
      · rw [ite_eq_left e, ite_eq_right (by omega_using [e]), ite_eq_left (by omega_using [e]), hmk, ← e,
          Nat.add_assoc]
        exact BitVec.zero_xor
      · rw [ite_eq_right e]
        by_cases e' : ixOf σ S p t < c + i
        · rw [ite_eq_left e', ite_eq_left (by omega_using [e'])]
        · rw [ite_eq_right e', ite_eq_right (by omega_using [e', e])]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact ⟨_, by simp [leafW], fun _ h => h⟩
      · exact ⟨laneR p S i, List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩),
          la_sub (by omega_using []) (by omega_using [hn])⟩
  by_cases e : i + 1 = 4
  · refine .inl ⟨by show some (!v'.z) = some false; rw [z', decide_eq_true e]; rfl, ?_⟩
    rw [e] at C'
    exact ⟨h.lr.of C'.base C'.lr, fun k hk => by have := C'.lanes k hk; rwa [ite_eq_left hk] at this, C'.sk,
      C'.frame⟩
  · exact .inr ⟨by show some (!v'.z) = some true; rw [z', decide_eq_false e]; rfl, 4 - (i + 1), by omega_using [hi],
      i + 1, by omega_using [hi, e], rfl, C'⟩


/-! ## The leaves to the nodes -/

/-- A step of the copy of the leaves: lane `i`'s message (at `r1`) to node
`j + i` (at `r0`); then `r0`, `r1` and the count `r2` to lane `i + 1`. -/
theorem outStepF_ok (hP : FP p) (hE : Entry p σ S SG KP pk a16 sk) {t j i : Nat} (ht : t < p.k) (hj : j + 4 ≤ 512)
    (hi : i < 4) {ty X c : Nat} {M : Nat → List Byte} {v : State} (hb : Base hE v)
    (h0 : v.gpr .r0 = S + BitVec.ofNat 32 (Layout.oN + (j + i) * p.n))
    (h1 : v.gpr .r1 = S + BitVec.ofNat 32 (Layout.laneA i + (Wots4.L p).msgOff)) (h2 : v.gpr .r2 = BitVec.ofNat 32 (4 - i))
    (hl : ∀ k < 4, LaneA p v.mem S k ty KP 0 (X + k) (M k)) (hsk : SkP hE t c v.mem) :
    WP isa (.block (Impl.SlhDsa.Arm.Fors.outStep ⟨p.n, p.len⟩)) v (fun v' =>
      Base hE v' ∧ (∀ g, g ≠ .r0 → g ≠ .r1 → g ≠ .r2 → g ≠ .r12 → v'.gpr g = v.gpr g) ∧
      (∀ k < 4, LaneA p v'.mem S k ty KP 0 (X + k) (M k)) ∧ SkP hE t c v'.mem ∧
      bytesAt v'.mem (at' S (Layout.oN + (j + i) * p.n)) p.n = M i ∧
      Frame [⟨at' S (Layout.oN + (j + i) * p.n), p.n⟩] v.mem v'.mem ∧
      v'.gpr .r0 = S + BitVec.ofNat 32 (Layout.oN + (j + (i + 1)) * p.n) ∧
      v'.gpr .r1 = S + BitVec.ofNat 32 (Layout.laneA (i + 1) + (Wots4.L p).msgOff) ∧
      v'.gpr .r2 = BitVec.ofNat 32 (4 - (i + 1)) ∧ v'.z = decide (i + 1 = 4)) := by
  have hn := hP.n32
  have h4 := hP.n4
  have hf := hE.scr_fit
  have hsk' := sk_in (p := p) ht
  have hjn : (j + 4) * p.n ≤ 512 * 32 := Nat.mul_le_mul hj hn
  have hji : (j + i) * p.n + p.n ≤ (j + 4) * p.n := by
    have := Nat.mul_le_mul_right p.n (show j + i + 1 ≤ j + 4 by omega_using [hi])
    rw [Nat.add_mul (j + i) 1, Nat.one_mul] at this; exact this
  have lb : Layout.laneA i + (p.n + 32) + p.n ≤ 3264 := by flay
  have a0 : at' (v.gpr .r0) 0 = at' S (Layout.oN + (j + i) * p.n) := by
    rw [h0, hE.scr_at (by flay), Nat.add_zero]
  have a1 : at' (v.gpr .r1) 0 = at' S (Layout.laneA i + (p.n + 32)) := by
    rw [h1, hE.scr_at (by simp only [Layout.msgOff]; omega_using [lb]), Nat.add_zero]; simp only [Layout.msgOff]
  have dW : WOk p S SG ⟨at' S (Layout.oN + (j + i) * p.n), p.n⟩ := wok_nodes S SG (by flay) (by flay)
  have hdis : Region.Disjoint ⟨at' S (Layout.oN + (j + i) * p.n), p.n⟩ ⟨at' S (Layout.laneA i + (p.n + 32)), p.n⟩ :=
    disj_scr S (.inr (by flay)) (by flay) (by omega_using [lb])
  simp only [Impl.SlhDsa.Arm.Fors.outStep]
  refine WP.block_append (WP.mono (copyWords_ok (s := v) (t := .r0) (sr := .r1) (d₁ := 0) (d₂ := 0) (w := p.n / 4)
    (by decide) (by decide) (by omega_using [h4, hn]) (by omega_using [h4, hn])
    (by rw [h1, hE.scr_toNat (by simp only [Layout.msgOff]; omega_using [lb])]; simp only [Layout.msgOff]
        omega_using [lb, h4, hf])
    (by rw [h0, hE.scr_toNat (by flay)]; flay)
    (by rw [a1, h4]; exact in_scr' (hE.scr_mem hb.wr) (by omega_using [lb]))
    (by rw [a0, h4]; exact in_scr (hE.scr_mem hb.wr) (by flay))
    (by rw [a0, a1, h4]; exact hdis)) fun v₂ cp => ?_)
  rw [a0, a1, h4] at cp
  have dl : ∀ k < 4, Region.Disjoint (laneR p S k) ⟨at' S (Layout.oN + (j + i) * p.n), p.n⟩ := fun k hk =>
    disj_scr S (.inl (by flay)) (by flay) (by flay)
  have hb₂ : Base hE v₂ := hb.mono hP cp.keep.rd cp.keep.wr cp.keep.sp (cp.gpr _ (by decide) (by decide))
    (cp.gpr _ (by decide) (by decide)) cp.frame (fun r hr => by rw [List.mem_singleton.mp hr]; exact dW)
  have g₂ : ∀ g, g ≠ .r12 → v₂.gpr g = v.gpr g := fun g h => cp.gpr g h h
  have hli : la p v.mem S i 32 p.n = M i := (hl i hi).msg
  refine wp_addi (enc_small (show p.n < 256 by omega_using [hn])) fun v₃ u₃ => wp_addi (by decide) fun v₄ u₄ =>
    wp_subs (eval_imm (by decide)) fun v₅ u₅ => WP.block_nil ?_
  have m₅ : v₅.mem = v₂.mem := by rw [u₅.fl.mem, u₄.mem, u₃.mem]
  have L₂ : ∀ k < 4, LaneA p v₂.mem S k ty KP 0 (X + k) (M k) := fun k hk =>
    laneA_disj hP (hl k hk) cp.frame fun r hr => by rw [List.mem_singleton.mp hr]; exact dl k hk
  have S₂ : SkP hE t c v₂.mem := hsk.keep hP cp.frame fun r hr => by
    rw [List.mem_singleton.mp hr]; exact hE.dsig hsk' (by flay)
  refine ⟨hb₂.same (by rw [u₅.fl.rd, u₄.rd, u₃.rd]) (by rw [u₅.fl.wr, u₄.wr, u₃.wr]) (by rw [u₅.fl.sp, u₄.sp, u₃.sp])
      m₅ (by rw [u₅.other _ (by decide), u₄.other _ (by decide), u₃.other _ (by decide)])
      (by rw [u₅.other _ (by decide), u₄.other _ (by decide), u₃.other _ (by decide)]),
    fun g h0' h1' h2' h12 => by rw [u₅.other _ h2', u₄.other _ h1', u₃.other _ h0', g₂ g h12],
    fun k hk => by rw [m₅]; exact L₂ k hk, by rw [m₅]; exact S₂, ?_, by rw [m₅]; exact cp.frame, ?_, ?_, ?_, ?_⟩
  · rw [m₅, bytesAt_ext fun q hq => cp.bytes q hq]
    show la p v.mem S i 32 p.n = M i
    exact hli
  · rw [u₅.other _ (by decide), u₄.other _ (by decide), u₃.gpr, g₂ _ (by decide), h0, BitVec.add_assoc,
      ← BitVec.ofNat_add, show Layout.oN + (j + i) * p.n + (Wots4.L p).n = Layout.oN + (j + (i + 1)) * p.n by
        rw [show (Wots4.L p).n = p.n from rfl, ← Nat.add_assoc j i 1, Nat.add_mul (j + i) 1, Nat.one_mul]
        omega_using []]
  · rw [u₅.other _ (by decide), u₄.gpr, u₃.other _ (by decide), g₂ _ (by decide), h1, BitVec.add_assoc,
      ← BitVec.ofNat_add, show Layout.laneA i + (Wots4.L p).msgOff + Layout.strideA =
        Layout.laneA (i + 1) + (Wots4.L p).msgOff by
        rw [← laneA_eq', ← laneA_eq', Nat.add_mul, Nat.one_mul]; omega_using []]
  · rw [u₅.gpr, u₄.other _ (by decide), u₃.other _ (by decide), g₂ _ (by decide), h2]
    exact VG.Arm.ZeroLoop.count_pred hi
  · rw [u₅.fl.z, u₄.other _ (by decide), u₃.other _ (by decide), g₂ _ (by decide), h2,
      VG.Arm.ZeroLoop.count_pred hi]
    exact VG.Arm.ZeroLoop.count_z (by decide) hi

/-- Before step `i` of the copy's loop. -/
structure OutI (hE : Entry p σ S SG KP pk a16 sk) (t j : Nat) (w₄ : State) (ty X c : Nat) (M : Nat → List Byte)
    (i : Nat) (v : State) : Prop where
  base : Base hE v
  gpr : ∀ g, g ≠ .r0 → g ≠ .r1 → g ≠ .r2 → g ≠ .r12 → v.gpr g = w₄.gpr g
  lanes : ∀ k < 4, LaneA p v.mem S k ty KP 0 (X + k) (M k)
  sk : SkP hE t c v.mem
  nodes : ∀ k < i, bytesAt v.mem (at' S (Layout.oN + (j + k) * p.n)) p.n = M k
  frame : Frame [⟨at' S (Layout.oN + j * p.n), 4 * p.n⟩] w₄.mem v.mem
  r0 : v.gpr .r0 = S + BitVec.ofNat 32 (Layout.oN + (j + i) * p.n)
  r1 : v.gpr .r1 = S + BitVec.ofNat 32 (Layout.laneA i + (Wots4.L p).msgOff)
  r2 : v.gpr .r2 = BitVec.ofNat 32 (4 - i)

/-- The copy's code and the step after it. -/
abbrev outCode (p : Params) : Prog isa :=
  .seq (.block (([Impl.SlhDsa.Arm.mov .r0 .r10] : List Instr) ++ Impl.SlhDsa.Arm.mulN p.n .r0 ++
      ([.dp .add .r0 .r0 (.reg .r4)] : List Instr) ++ Impl.SlhDsa.Arm.addI .r0 Layout.oN .r1 ++
      Impl.SlhDsa.Arm.lea .r1 .r4 (Layout.laneA 0 + (Wots4.L p).msgOff) ++ ([.mov .r2 (.imm 4)] : List Instr)))
    (.seq (.loop (.block (Impl.SlhDsa.Arm.Fors.outStep ⟨p.n, p.len⟩)) .ne)
      (.block (([.dp .add .r10 .r10 (.imm 4)] : List Instr) ++ Impl.SlhDsa.Arm.subsI .r1 .r10 (2 ^ sh p.a) .r2)))

/-- The leaves to nodes `j` to `j + 3`, a lane a step, and the next `j`, with
Z set after the last. -/
theorem out_ok (hP : FP p) (hE : Entry p σ S SG KP pk a16 sk) {t u j c : Nat} (ht : t < p.k)
    (hj : j + 4 ≤ 2 ^ sh p.a) {M : Nat → List Byte} {w₀ w : State} (h : LS hE t u j w₀ 3 M c w) :
    WP isa (outCode p) w
    (fun w' => LR hE t u (j + 4) w' ∧ w'.z = decide (j + 4 = 2 ^ sh p.a) ∧ SkP hE t c w'.mem ∧
      (∀ k < 4, bytesAt w'.mem (at' S (Layout.oN + (j + k) * p.n)) p.n = M k) ∧
      Frame (leafW p S SG t j) w₀.mem w'.mem) := by
  have hn := hP.n32
  have hs := hP.pow_s
  have hl := h.lr
  refine WP.seq ?_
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
  refine lea_ok (d := .r1) (b := .r4) (.inl (by decide)) fun v₅ u₅ => wp_mov (eval_imm (by decide)) fun v₆ u₆ =>
    WP.block_nil ?_
  have hb₆ := (hb₄.upd u₅ (by decide) (by decide)).upd u₆ (by decide) (by decide)
  have m6 : v₆.mem = w.mem := by rw [u₆.mem, u₅.mem, m4]
  have fin : ∀ v, OutI hE t j v₆ 3 (lX p t u j) c M 4 v →
      WP isa (.block (([.dp .add .r10 .r10 (.imm 4)] : List Instr) ++ Impl.SlhDsa.Arm.subsI .r1 .r10 (2 ^ sh p.a) .r2)) v
        (fun w' => LR hE t u (j + 4) w' ∧ w'.z = decide (j + 4 = 2 ^ sh p.a) ∧ SkP hE t c w'.mem ∧
          (∀ k < 4, bytesAt w'.mem (at' S (Layout.oN + (j + k) * p.n)) p.n = M k) ∧
          Frame (leafW p S SG t j) w₀.mem w'.mem) := fun v hv => by
    rw [← List.append_nil (Impl.SlhDsa.Arm.subsI .r1 .r10 (2 ^ sh p.a) .r2), List.singleton_append]
    refine wp_dp (op := .add) (eval_imm (by decide)) fun v₇ u₇ => subsI_ok (by decide) fun v₈ u₈ => WP.block_nil ?_
    have hb₇ := hv.base.upd u₇ (by decide) (by decide)
    have hb₈ := hb₇.same u₈.fl.rd u₈.fl.wr u₈.fl.sp u₈.fl.mem (u₈.other _ (by decide) (by decide))
      (u₈.other _ (by decide) (by decide))
    have gv : ∀ g, g ≠ .r0 → g ≠ .r1 → g ≠ .r2 → g ≠ .r12 → v.gpr g = w.gpr g := fun g h0 h1 h2 h12 => by
      rw [hv.gpr g h0 h1 h2 h12, u₆.other _ h2, u₅.other _ h1, g4 g h0 h1]
    have e10 : v₇.gpr .r10 = BitVec.ofNat 32 (j + 4) := by
      rw [u₇.gpr]; simp only [dpAp]
      rw [gv _ (by decide) (by decide) (by decide) (by decide), hl.r10,
        show (4 : BitVec 32) = BitVec.ofNat 32 4 from rfl, ← BitVec.ofNat_add]
    have g8 : ∀ g ∈ [Reg.r6, .r7, .r8, .r9], v₈.gpr g = w.gpr g := fun g hg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rw [u₈.other _ (by rcases hg with rfl | rfl | rfl | rfl <;> decide)
        (by rcases hg with rfl | rfl | rfl | rfl <;> decide),
        u₇.other _ (by rcases hg with rfl | rfl | rfl | rfl <;> decide),
        gv _ (by rcases hg with rfl | rfl | rfl | rfl <;> decide) (by rcases hg with rfl | rfl | rfl | rfl <;> decide)
          (by rcases hg with rfl | rfl | rfl | rfl <;> decide) (by rcases hg with rfl | rfl | rfl | rfl <;> decide)]
    have m8 : v₈.mem = v.mem := by rw [u₈.fl.mem, u₇.mem]
    refine ⟨⟨hb₈, by rw [g8 _ (by decide), hl.r6], by rw [g8 _ (by decide), hl.r7], by rw [g8 _ (by decide), hl.r8],
      by rw [g8 _ (by decide), hl.r9], by rw [u₈.other _ (by decide) (by decide), e10]⟩,
      ?_, by rw [m8]; exact hv.sk, fun k hk => by rw [m8]; exact hv.nodes k hk, ?_⟩
    · rw [u₈.fl.z, e10]
      exact Levels.z_sub (by omega_using [hj, hs]) (by omega_using [hs])
    · have f := hv.frame
      rw [m6] at f
      rw [m8]
      exact h.frame.trans (f.mono fun r hr => by
        rw [List.mem_singleton.mp hr]; simp only [leafW, List.mem_append, List.mem_cons]; simp)
  refine WP.seq (WP.loop (M := isa) (fun m v => ∃ i, i < 4 ∧ m = 4 - i ∧ OutI hE t j v₆ 3 (lX p t u j) c M i v) ?_ 4 v₆
    ⟨0, by decide, rfl, ⟨hb₆, fun _ _ _ _ _ => rfl, fun k hk => by rw [m6]; exact h.lanes k hk,
      by rw [m6]; exact h.sk, fun _ h' => absurd h' (Nat.not_lt_zero _), Frame.refl _ _,
      by rw [u₆.other _ (by decide), u₅.other _ (by decide), e0, Nat.add_zero],
      by rw [u₆.other _ (by decide), u₅.gpr, hb₄.r4], by rw [u₆.gpr]; rfl⟩⟩)
  rintro m v ⟨i, hi, rfl, hv⟩
  refine WP.mono (outStepF_ok hP hE ht (by omega_using [hj, hs]) hi hv.base hv.r0 hv.r1 hv.r2 hv.lanes hv.sk)
    fun v' ⟨hb', g', l', s', n', f', r0', r1', r2', z'⟩ => ?_
  have hn4 : (j + i) * p.n + p.n ≤ j * p.n + 4 * p.n := by
    have := Nat.mul_le_mul_right p.n (show j + i + 1 ≤ j + 4 by omega_using [hi])
    rw [Nat.add_mul (j + i) 1, Nat.one_mul, Nat.add_mul j 4] at this; exact this
  have O' : OutI hE t j v₆ 3 (lX p t u j) c M (i + 1) v' := by
    refine ⟨hb', fun g h0 h1 h2 h12 => by rw [g' g h0 h1 h2 h12, hv.gpr g h0 h1 h2 h12], l', s', fun k hk => ?_,
      hv.frame.trans (f'.sub fun r hr => ⟨_, List.mem_singleton_self _, by
        rw [List.mem_singleton.mp hr]; exact sub_scr S (by rw [Nat.add_mul]; omega_using []) (by omega_using [hn4])⟩),
      r0', r1', r2'⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk' | rfl
    · rw [bytesAt_frame f' (fun r hr => by
        rw [List.mem_singleton.mp hr]
        exact disj_scr S (.inl (by
          have := Nat.mul_le_mul_right p.n (show j + k + 1 ≤ j + i by omega_using [hk']); rw [Nat.add_mul (j + k) 1, Nat.one_mul] at this
          omega_using [this])) (by
          have := Nat.mul_le_mul_right p.n (show j + k + 1 ≤ j + 4 by omega_using [hk', hi]); rw [Nat.add_mul (j + k) 1, Nat.one_mul, Nat.add_mul j 4] at this
          have hjn : (j + 4) * p.n ≤ 512 * 32 := Nat.mul_le_mul (show j + 4 ≤ 512 by omega_using [hj, hs]) hn
          rw [Nat.add_mul j 4] at hjn
          flay) (by
          have hjn : (j + 4) * p.n ≤ 512 * 32 := Nat.mul_le_mul (show j + 4 ≤ 512 by omega_using [hj, hs]) hn
          rw [Nat.add_mul j 4] at hjn
          flay)) (by omega_using [hn])]
      exact hv.nodes k hk'
    · exact n'
  by_cases e : i + 1 = 4
  · refine .inl ⟨by show some (!v'.z) = some false; rw [z', decide_eq_true e]; rfl, fin v' ?_⟩
    rw [e] at O'; exact O'
  · exact .inr ⟨by show some (!v'.z) = some true; rw [z', decide_eq_false e]; rfl, 4 - (i + 1), by omega_using [hi],
      i + 1, by omega_using [hi, e], rfl, O'⟩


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
