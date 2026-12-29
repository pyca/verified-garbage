module

-- separate module: a subtree's heights, apart from the loop of the subtrees so that the parts of FORS's proof build in parallel.

public import VerifiedGarbage.Proof.SlhDsa.Arm.ForsSub
import VerifiedGarbage.Proof.SlhDsa.Lemmas
import VerifiedGarbage.Proof.Framework.Arm.Exec
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega

/-!
# SLH-DSA on ARMv7: `forsSign`, the heights of a subtree

`subtreeHeights` (`Impl/SlhDsa/Arm/Fors.lean`) for subtree `u` of tree `t`,
once its `2^s` leaves are at `oN`: `levels`' parameters (`subA_ok`: the
path at `sig + t·tsl + n`, the first leaf `u·2^s` and its number
`t·2^a + u·2^s` among the trees' leaves, `FORS_TREE`, `kp`, the tree's
index), `levels` (`subC_ok`: the subtree's root, node `t·2^(a-s) + u` of
height `s`, at `oN`, and the nodes of the tree's authentication path in the
subtree XORed into the signature's, `ForsSpec.acc_succ`'s form), and the root
to the subtree roots at `oRoots` (`subR_ok`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.Arm.Fors

open VG VG.Arm VG.Arm.Steps
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.Arm (Layout)
open VG.Proof.SlhDsa.Arm.Blocks
open VG.Proof.SlhDsa.Arm.VerifyBase
open VG.Proof.SlhDsa.X86_64.Fors (node sib)

variable {p : Params} {σ : State} {S SG : BitVec 32} {KP : Nat} {pk a16 sk : List Byte}

theorem nodesAt_getD (m : Mem) (a : Addr) {c i : Nat} (hi : i < c) :
    (nodesAt p m a c).getD i [] = bytesAt m (a + BitVec.ofNat 64 (i * p.n)) p.n := by
  simp [nodesAt, List.getD_eq_getElem?_getD, hi]

theorem nodesAt_length (m : Mem) (a : Addr) (c : Nat) : (nodesAt p m a c).length = c := by
  simp [nodesAt]

/-- What the heights of subtree `u` of tree `t` change. -/
abbrev subHW (p : Params) (S SG : BitVec 32) (t u : Nat) : List Region :=
  levelsChanges p S (2 ^ sh p.a) ++
    [⟨at' SG (t * tsl p + p.n), sh p.a * p.n⟩, ⟨at' S (Layout.oRoots + u * p.n), p.n⟩]

/-- The node of tree `t`'s authentication path of height `r` that subtree
`u` holds, if it holds it. -/
abbrev accPart (p : Params) (sk pk a16 : List Byte) (KP t I r u : Nat) : List Byte :=
  if u * 2 ^ (sh p.a - r) ≤ sib I r ∧ sib I r < u * 2 ^ (sh p.a - r) + 2 ^ (sh p.a - r) then
    node p sk pk a16 KP (t * 2 ^ (p.a - r) + sib I r) r else toByte 0 p.n

/-! ## `levels`' parameters -/

/-- After `levels`' arguments, from `x`. -/
structure SA (hE : Entry p σ S SG KP pk a16 sk) (t u : Nat) (x y : State) : Prop where
  base : Base hE y
  regs : ∀ g ∈ lrRegs, y.gpr g = x.gpr g
  r0 : y.gpr .r0 = S
  r1 : y.gpr .r1 = BitVec.ofNat 32 (2 ^ sh p.a)
  r2 : y.gpr .r2 = BitVec.ofNat 32 0
  r3 : y.gpr .r3 = SG + BitVec.ofNat 32 (t * tsl p + p.n)
  v0 : varAt y.mem S 3 0 = BitVec.ofNat 32 (u * 2 ^ sh p.a)
  v1 : varAt y.mem S 3 1 = BitVec.ofNat 32 (lX p t u 0)
  v2 : varAt y.mem S 3 2 = BitVec.ofNat 32 3
  v3 : varAt y.mem S 3 3 = BitVec.ofNat 32 KP
  v4 : varAt y.mem S 3 4 = BitVec.ofNat 32 (ixOf σ S p t)
  frame : Frame [⟨at' S 1256, 20⟩] x.mem y.mem

theorem subA_ok (hP : FP p) (hE : Entry p σ S SG KP pk a16 sk) {t u j : Nat} (ht : t < p.k) {x : State}
    (hl : LR hE t u j x) :
    WP isa (.block (([.dp .add .r3 .r8 (.imm (BitVec.ofNat 32 p.n)), .dp .add .r0 .r9 (.shifted .r7 .lsl p.a)] : List Instr) ++
      Impl.SlhDsa.Arm.Tree.setParams (.reg .r9) (.reg .r0) (.imm 3) (.reg .r5) (.reg .r6) ++
      ([Impl.SlhDsa.Arm.mov .r0 .r4] : List Instr) ++ Impl.SlhDsa.Arm.movI .r1 (2 ^ sh p.a) ++ ([.mov .r2 (.imm 0)] : List Instr))) x
      (SA hE t u x) := by
  have hn := hP.n32
  have hsk := sk_in (p := p) ht
  simp only [List.append_assoc, List.cons_append, List.nil_append, Impl.SlhDsa.Arm.mov]
  refine wp_dp (op := .add) (eval_imm (Wots4.enc_small (by omega_using [hn]))) fun y₁ u₁ =>
    wp_dp (op := .add) (eval_lsl hP.a31) fun y₂ u₂ => ?_
  have hb₂ := (hl.base.upd u₁ (by decide) (by decide)).upd u₂ (by decide) (by decide)
  refine params_ok hP hE hb₂ _ _ _ _ _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
    (by intro h; cases h) fun y₃ hb₃ g₃ e₀ e₁ e₂ e₃ e₄ f₃ => ?_
  refine wp_movr fun y₄ u₄ => movI_ok fun y₅ u₅ => wp_mov (eval_imm (by decide)) fun y₆ u₆ => WP.block_nil ?_
  have hb₆ := ((hb₃.upd u₄ (by decide) (by decide)).upd u₅ (by decide) (by decide)).upd u₆ (by decide) (by decide)
  have m6 : y₆.mem = y₃.mem := by rw [u₆.mem, u₅.mem, u₄.mem]
  have g6 : ∀ g, g ≠ .r0 → g ≠ .r1 → g ≠ .r2 → g ≠ .r3 → g ≠ .r12 → y₆.gpr g = x.gpr g :=
    fun g h0 h1 h2 h3 h12 => by
      rw [u₆.other _ h2, u₅.other _ h1, u₄.other _ h0, g₃ _ h12, u₂.other _ h0, u₁.other _ h3]
  have v2r0 : y₂.gpr .r0 = BitVec.ofNat 32 (lX p t u 0) := by
    simp only [lX, Nat.add_zero]
    rw [u₂.gpr, u₁.other _ (by decide), u₁.other _ (by decide)]
    simp only [dpAp]
    rw [hl.r9, hl.r7, treeLeaf]
  refine ⟨hb₆, fun g hg => g6 g (by revert hg; revert g; decide) (by revert hg; revert g; decide)
    (by revert hg; revert g; decide) (by revert hg; revert g; decide) (by revert hg; revert g; decide), ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [u₆.other _ (by decide), u₅.other _ (by decide), u₄.gpr, hb₃.r4]
  · rw [u₆.other _ (by decide), u₅.gpr]
  · rw [u₆.gpr]; rfl
  · rw [u₆.other _ (by decide), u₅.other _ (by decide), u₄.other _ (by decide), g₃ _ (by decide),
      u₂.other _ (by decide), u₁.gpr]
    simp only [dpAp]
    rw [hl.r8, BitVec.add_assoc, ← BitVec.ofNat_add]
  · rw [m6, e₀]; simp only [srcVal]; rw [u₂.other _ (by decide), u₁.other _ (by decide), hl.r9]
  · rw [m6, e₁]; simp only [srcVal]; rw [v2r0]
  · rw [m6, e₂]; rfl
  · rw [m6, e₃]; simp only [srcVal]; rw [u₂.other _ (by decide), u₁.other _ (by decide), hl.base.r5]
  · rw [m6, e₄]; simp only [srcVal]; rw [u₂.other _ (by decide), u₁.other _ (by decide), hl.r6]
  · have : y₂.mem = x.mem := by rw [u₂.mem, u₁.mem]
    rw [m6, ← this]; exact f₃


/-! ## `levels` over the subtree -/

theorem mul_pow_div (u : Nat) {s r : Nat} (h : r ≤ s) : u * 2 ^ s / 2 ^ r = u * 2 ^ (s - r) := by
  rw [show 2 ^ s = 2 ^ (s - r) * 2 ^ r by rw [← Nat.pow_add, Nat.sub_add_cancel h], ← Nat.mul_assoc,
    Nat.mul_div_cancel _ (Nat.two_pow_pos r)]

/-- The leaf number of subtree `u`'s first leaf, at height `r ≤ s`. -/
theorem lX_div (hP : FP p) (t u : Nat) {r : Nat} (hr : r ≤ sh p.a) :
    lX p t u 0 / 2 ^ r = t * 2 ^ (p.a - r) + u * 2 ^ (sh p.a - r) := by
  simp only [lX, Nat.add_zero]
  rw [Proof.SlhDsa.div_two_pow_of_le (by have := hP.sa; omega_using [hr, this]), mul_pow_div u hr]

/-- After `levels`, from `x`. -/
structure SC (hE : Entry p σ S SG KP pk a16 sk) (t u : Nat) (x z : State) : Prop where
  base : Base hE z
  regs : ∀ g ∈ lrRegs, z.gpr g = x.gpr g
  root : bytesAt z.mem (at' S Layout.oN) p.n = node p sk pk a16 KP (t * 2 ^ (p.a - sh p.a) + u) (sh p.a)
  auth : ∀ r < sh p.a, bytesAt z.mem (at' SG (t * tsl p + p.n + r * p.n)) p.n =
    xorB (bytesAt x.mem (at' SG (t * tsl p + p.n + r * p.n)) p.n) (accPart p sk pk a16 KP t (ixOf σ S p t) r u)
  frame : Frame (subHW p S SG t u) x.mem z.mem

theorem lt_part (hP : FP p) {o : Nat} (h : o + sh p.a * p.n ≤ p.forsSigLen) : o < p.forsSigLen := by
  have := Nat.mul_pos (show 0 < sh p.a by have := hP.s6; omega_using [this])
    (show 0 < p.n by have := hP.n16; omega_using [this])
  omega_using [h, this]

theorem subC_ok (hP : FP p) (hE : Entry p σ S SG KP pk a16 sk) (T : Thash4Impl p.family p.n) (t4name ln : String)
    {t u : Nat} (ht : t < p.k) (hu : u < 2 ^ (p.a - sh p.a)) {x y : State}
    (hn : ∀ i < 2 ^ sh p.a, bytesAt x.mem (at' S (Layout.oN + i * p.n)) p.n = node p sk pk a16 KP (lX p t u 0 + i) 0)
    (ha : SA hE t u x y) :
    WP isa (.call ln (Impl.SlhDsa.Arm.Tree.levels ⟨p.n, p.len⟩ t4name T.code)) y (SC hE t u x) := by
  have hn32 := hP.n32
  have hs := hP.pow_s
  have hsa := hP.sa
  have hs6 := hP.s6
  have hs9 := hP.s9
  have ha14 := hP.a14
  have hpa := hP.pow_a
  have hka := hP.ka
  have hsk := sk_in (p := p) ht
  have hpart := part_in (p := p) (o := p.n) (l := sh p.a * p.n) ht (by
    simp only [tsl]; rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hsa) _)
  have hb1 := leaf_bound hP hu (j := 0) (by have := hP.pow_s64; omega_using [this])
  have hbX := lX_bound hP ht hu (j := 0) (by have := hP.pow_s64; omega_using [this])
  have hI : ixOf σ S p t < 2 ^ p.a := VerifyFors.ix_lt p σ.mem S t
  have hc : (2 ^ sh p.a + 8) * p.n ≤ 32 * Layout.nodeSlots := by
    have := Nat.mul_le_mul (show 2 ^ sh p.a + 8 ≤ 520 by omega_using [hs]) hn32
    simp only [Layout.nodeSlots]; omega_using [this]
  have key : ∀ {o l : Nat}, o + l ≤ p.forsSigLen →
      bytesAt y.mem (at' SG o) l = bytesAt x.mem (at' SG o) l := fun h =>
    bytesAt_frame ha.frame (fun r hr => by
      rw [List.mem_singleton.mp hr]; exact hE.dsig h (by flay)) (by have := hP.sigLen; omega_using [h, this])
  refine lvcall_ok hP hE T t4name ln ha.base (h := sh p.a) (z₀ := 0) (o := t * tsl p + p.n) (by omega_using [hs6])
    (by omega_using [hs9]) hc (by omega_using [hpart]) (lt_part hP hpart) ha.r0 ha.r1 ha.r2
    (by rw [ha.r3]) (by rw [ha.v0, Wots4.toNat_small (by omega_using [hb1, hpa])]; omega_using [hb1, hpa])
    (by rw [ha.v1, Wots4.toNat_small (by omega_using [hbX, hka])]; omega_using [hbX, hka])
    (by rw [ha.v4, Wots4.toNat_small (by omega_using [hI, hpa])]; omega_using [hI, hpa])
    fun z hb hpr hnode hauth hf => ?_
  have t0 : (BitVec.ofNat 32 (u * 2 ^ sh p.a)).toNat = u * 2 ^ sh p.a :=
    Wots4.toNat_small (by omega_using [hb1, hpa])
  have t1 : (BitVec.ofNat 32 (lX p t u 0)).toNat = lX p t u 0 := Wots4.toNat_small (by omega_using [hbX, hka])
  have t2 : (BitVec.ofNat 32 3).toNat = 3 := rfl
  have t3 : (BitVec.ofNat 32 KP).toNat = KP := Wots4.toNat_small hE.kp
  have t4 : (BitVec.ofNat 32 (ixOf σ S p t)).toNat = ixOf σ S p t := Wots4.toNat_small (by omega_using [hI, hpa])
  rw [ha.v0, ha.v1, ha.v2, ha.v3, ha.v4, t0, t1, t2, t3, t4] at hauth
  rw [ha.v1, ha.v2, ha.v3, t1, t2, t3] at hnode
  have key' : ∀ j < 2 ^ sh p.a, bytesAt y.mem (at' S (Layout.oN + j * p.n)) p.n =
      bytesAt x.mem (at' S (Layout.oN + j * p.n)) p.n := fun j hj => by
    have : j * p.n + p.n ≤ 512 * 32 := by
      have := Nat.mul_le_mul (show j + 1 ≤ 512 by omega_using [hj, hs]) hn32; rw [Nat.succ_mul] at this; exact this
    exact bytesAt_frame ha.frame (fun r hr => by
      rw [List.mem_singleton.mp hr]; exact disj_scr S (.inr (by flay)) (by flay) (by decide)) (by omega_using [hn32])
  have e3 : upNodes p pk a16 3 = upNodes p pk a16 FORS_TREE := rfl
  rw [e3] at hnode hauth
  -- the heights above the leaves
  have hup := X86_64.Fors.up_node p sk pk a16 KP (base := lX p t u 0) (z := 0) (m := sh p.a)
    (L := nodesAt p y.mem (at' S Layout.oN) (2 ^ sh p.a)) (nodesAt_length _ _ _)
    (by rw [Nat.zero_add]; simp only [lX, Nat.add_zero]
        exact Nat.dvd_add (Nat.dvd_trans (Nat.pow_dvd_pow 2 hsa) (Nat.dvd_mul_left _ _)) (Nat.dvd_mul_left _ _))
    (fun j hj => by
      rw [nodesAt_getD _ _ hj, ← at'_add, key' j hj, Nat.pow_zero, Nat.div_one]
      exact hn j hj)
  have hX : lX p t u 0 / 2 ^ sh p.a = t * 2 ^ (p.a - sh p.a) + u := by
    rw [lX_div hP t u (Nat.le_refl _), Nat.sub_self, Nat.pow_zero, Nat.mul_one]
  refine ⟨hb, fun g hg => by rw [hpr g (by revert hg; revert g; decide) (by revert hg; revert g; decide), ha.regs g hg],
    ?_, fun r hr => ?_, ?_⟩
  · rw [hnode, (hup (sh p.a) (Nat.le_refl _)).2 0 (by rw [Nat.sub_self, Nat.pow_zero]; decide), Nat.zero_add,
      Nat.add_zero, hX]
  · obtain ⟨hlen, hget⟩ := hup r (Nat.le_of_lt hr)
    have hrn : r * p.n + p.n ≤ sh p.a * p.n := by
      have := Nat.mul_le_mul_right p.n (show r + 1 ≤ sh p.a by omega_using [hr]); rwa [Nat.succ_mul] at this
    rw [hauth r hr, key (by omega_using [hpart, hrn]), Nat.zero_add, mul_pow_div u (Nat.le_of_lt hr),
      X86_64.Fors.pick_eq hlen (fun i => node p sk pk a16 KP (t * 2 ^ (p.a - r) + i) r) (fun j hj => by
        rw [hget j hj, Nat.zero_add, lX_div hP t u (Nat.le_of_lt hr), Nat.add_assoc])]
  · refine (ha.frame.sub fun r hr => ⟨⟨at' S (Layout.oFrame 3), Layout.frameLen⟩, by simp [levelsChanges], ?_⟩).trans
      (hf.mono fun r hr => ?_)
    · rw [List.mem_singleton.mp hr]; exact sub_scr S (by flay) (by flay)
    · rcases List.mem_append.mp hr with hr | hr
      · exact List.mem_append_left _ hr
      · rw [List.mem_singleton.mp hr]; exact List.mem_append_right _ List.mem_cons_self


/-! ## The root to the subtree roots -/

theorem shr_mul {u s : Nat} (h : u * 2 ^ s < 2 ^ 32) :
    BitVec.ofNat 32 (u * 2 ^ s) >>> s = BitVec.ofNat 32 u := by
  apply BitVec.eq_of_toNat_eq
  have hu : u < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos s)) h
  rw [BitVec.toNat_ushiftRight, Wots4.toNat_small h, Wots4.toNat_small hu, Nat.shiftRight_eq_div_pow,
    Nat.mul_div_cancel _ (Nat.two_pow_pos s)]

/-- After the subtree's heights, from `x`. -/
structure SH (hE : Entry p σ S SG KP pk a16 sk) (t u : Nat) (x z : State) : Prop where
  base : Base hE z
  regs : ∀ g ∈ lrRegs, z.gpr g = x.gpr g
  root : bytesAt z.mem (at' S (Layout.oRoots + u * p.n)) p.n =
    node p sk pk a16 KP (t * 2 ^ (p.a - sh p.a) + u) (sh p.a)
  auth : ∀ r < sh p.a, bytesAt z.mem (at' SG (t * tsl p + p.n + r * p.n)) p.n =
    xorB (bytesAt x.mem (at' SG (t * tsl p + p.n + r * p.n)) p.n) (accPart p sk pk a16 KP t (ixOf σ S p t) r u)
  frame : Frame (subHW p S SG t u) x.mem z.mem

theorem subR_ok (hP : FP p) (hE : Entry p σ S SG KP pk a16 sk) {t u : Nat} (ht : t < p.k)
    (hu : u < 2 ^ (p.a - sh p.a)) {x z : State} (h9 : x.gpr .r9 = BitVec.ofNat 32 (u * 2 ^ sh p.a))
    (hc : SC hE t u x z) :
    WP isa (.block (([.mov .r0 (.shifted .r9 .lsr (sh p.a))] : List Instr) ++ Impl.SlhDsa.Arm.mulN p.n .r0 ++
      ([.dp .add .r0 .r0 (.reg .r4)] : List Instr) ++ Impl.SlhDsa.Arm.addI .r0 Layout.oRoots .r1 ++ Impl.SlhDsa.Arm.lea .r1 .r4 Layout.oN ++
      Impl.SlhDsa.Arm.copyWords .r0 0 .r1 0 (p.n / 4))) z (SH hE t u x) := by
  have hn := hP.n32
  have h4 := hP.n4
  have hf := hE.scr_fit
  have hpas := hP.pow_as
  have hb1 := leaf_bound hP hu (j := 0) (by have := hP.pow_s64; omega_using [this])
  have hpa := hP.pow_a
  have hun : u * p.n + p.n ≤ 1024 := by
    have := Nat.mul_le_mul (show u + 1 ≤ 32 by omega_using [hu, hpas]) hn; rw [Nat.succ_mul] at this; exact this
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  refine wp_mov (eval_lsr (by have h₁ := hP.s6; have h₂ := hP.s9; omega_using [h₁, h₂])) fun z₁ u₁ => mulN_ok hP.vp.nn fun z₂ u₂ =>
    wp_addr fun z₃ u₃ => addI_ok (by decide) fun z₄ u₄ => lea_ok (.inl (by decide)) fun z₅ u₅ => ?_
  have hb₅ := ((((hc.base.upd u₁ (by decide) (by decide)).upd u₂ (by decide) (by decide)).upd u₃ (by decide)
    (by decide)).same u₄.keep.rd u₄.keep.wr u₄.keep.sp u₄.mem (u₄.other _ (by decide) (by decide))
    (u₄.other _ (by decide) (by decide))).upd u₅ (by decide) (by decide)
  have g5 : ∀ g, g ≠ .r0 → g ≠ .r1 → z₅.gpr g = z.gpr g := fun g h0 h1 => by
    rw [u₅.other _ h1, u₄.other _ h0 h1, u₃.other _ h0, u₂.other _ h0, u₁.other _ h0]
  have m5 : z₅.mem = z.mem := by rw [u₅.mem, u₄.mem, u₃.mem, u₂.mem, u₁.mem]
  have e1 : z₅.gpr .r1 = S + BitVec.ofNat 32 Layout.oN := by
    rw [u₅.gpr, u₄.other _ (by decide) (by decide), u₃.other _ (by decide), u₂.other _ (by decide),
      u₁.other _ (by decide), hc.base.r4]
  have e0 : z₅.gpr .r0 = S + BitVec.ofNat 32 (Layout.oRoots + u * p.n) := by
    rw [u₅.other _ (by decide), u₄.gpr, u₃.gpr, u₂.gpr, u₂.other _ (by decide), u₁.gpr, u₁.other _ (by decide),
      hc.regs _ (by decide), h9, shr_mul (by omega_using [hb1, hpa]),
      Wots4.toNat_small (a := u) (by omega_using [hu, hpas]), hc.base.r4, BitVec.add_comm (BitVec.ofNat 32 (u * p.n)) S,
      BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm (u * p.n)]
  have a0 : at' (z₅.gpr .r0) 0 = at' S (Layout.oRoots + u * p.n) := by
    rw [e0, hE.scr_at (by flay), Nat.add_zero]
  have a1 : at' (z₅.gpr .r1) 0 = at' S Layout.oN := by rw [e1, hE.scr_at (by flay), Nat.add_zero]
  refine WP.mono (copyWords_ok (s := z₅) (t := .r0) (sr := .r1) (d₁ := 0) (d₂ := 0) (w := p.n / 4) (by decide)
    (by decide) (by omega_using [h4, hn]) (by omega_using [h4, hn])
    (by rw [e1, hE.scr_toNat (by flay)]; flay) (by rw [e0, hE.scr_toNat (by flay)]; flay)
    (by rw [a1, h4]; exact in_scr' (hE.scr_mem hb₅.wr) (by flay))
    (by rw [a0, h4]; exact in_scr (hE.scr_mem hb₅.wr) (by flay))
    (by rw [a0, a1, h4]; exact disj_scr S (.inr (by flay)) (by flay) (by flay))) fun z' c => ?_
  rw [a0, a1, h4] at c
  have dW : WOk p S SG ⟨at' S (Layout.oRoots + u * p.n), p.n⟩ := wok_roots S SG (by flay) (by flay)
  refine ⟨hb₅.mono hP c.keep.rd c.keep.wr c.keep.sp (c.gpr _ (by decide) (by decide))
      (c.gpr _ (by decide) (by decide)) c.frame (fun r hr => by rw [List.mem_singleton.mp hr]; exact dW),
    fun g hg => by rw [c.gpr g (by revert hg; revert g; decide) (by revert hg; revert g; decide),
      g5 g (by revert hg; revert g; decide) (by revert hg; revert g; decide), hc.regs g hg], ?_, fun r hr => ?_, ?_⟩
  · rw [bytesAt_ext fun q hq => c.bytes q hq, m5]; exact hc.root
  · have hrn : r * p.n + p.n ≤ sh p.a * p.n := by
      have := Nat.mul_le_mul_right p.n (show r + 1 ≤ sh p.a by omega_using [hr]); rwa [Nat.succ_mul] at this
    have hpart := part_in (p := p) (o := p.n) (l := sh p.a * p.n) ht (by
      simp only [tsl]; rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hP.sa) _)
    rw [bytesAt_frame c.frame (fun q hq => by
      rw [List.mem_singleton.mp hq]; exact hE.dsig (by omega_using [hpart, hrn]) (by flay)) (by omega_using [hn]), m5]
    exact hc.auth r hr
  · have cf := c.frame
    rw [m5] at cf
    exact hc.frame.trans (cf.mono fun r hr => by
      rw [List.mem_singleton.mp hr]; exact List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))

/-- `subtreeHeights`, once the subtree's leaves are at `oN`. -/
theorem subH_ok (hP : FP p) (hE : Entry p σ S SG KP pk a16 sk) (T : Thash4Impl p.family p.n) (t4name ln : String)
    {t u j : Nat} (ht : t < p.k) (hu : u < 2 ^ (p.a - sh p.a)) {x : State} (hl : LR hE t u j x)
    (hn : ∀ i < 2 ^ sh p.a, bytesAt x.mem (at' S (Layout.oN + i * p.n)) p.n = node p sk pk a16 KP (lX p t u 0 + i) 0) :
    WP isa (Impl.SlhDsa.Arm.Fors.subtreeHeights ⟨p.n, p.len⟩ p.a t4name ln T.code) x (SH hE t u x) := by
  unfold Impl.SlhDsa.Arm.Fors.subtreeHeights
  refine WP.seq (WP.mono (subA_ok hP hE ht hl) fun y ha => WP.seq (WP.mono (subC_ok hP hE T t4name ln ht hu hn ha)
    fun z hc => subR_ok hP hE ht hu hl.r9 hc))

end VG.Proof.SlhDsa.Arm.Fors
