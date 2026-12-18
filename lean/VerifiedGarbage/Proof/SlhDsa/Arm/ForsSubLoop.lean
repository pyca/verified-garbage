module

-- separate module: the loop of the subtrees, apart from the heights above them so that the parts of FORS's proof build in parallel.

public import VerifiedGarbage.Proof.SlhDsa.Arm.ForsSubH
import VerifiedGarbage.Proof.SlhDsa.Lemmas
import VerifiedGarbage.Proof.Framework.Arm.Exec
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega

/-!
# SLH-DSA on ARMv7: `forsSign`, the subtrees of a tree

The loop of the `2^(a-s)` subtrees of tree `t` (`SI`: before subtree `u`,
the private key value part captured if the index is below `u·2^s`, the
authentication path's nodes below height `s` that the subtrees before `u`
hold (`ForsSpec.acc`), those from `s` still zero, the subtree roots before
`u`): a subtree (`sub_step`: its leaves, `leaves_ok`; its heights,
`subH_ok`; the next `u`, with Z set after the last), and the loop
(`subs_ok`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.Arm.Fors

open VG VG.Arm VG.Arm.Steps
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.Arm (Layout)
open VG.Proof.SlhDsa.Arm.Blocks
open VG.Proof.SlhDsa.Arm.VerifyBase
open VG.Proof.SlhDsa.Arm.Wots4 (laneR)
open VG.Proof.SlhDsa.X86_64.Fors (node sib acc)

variable {p : Params} {σ : State} {S SG : BitVec 32} {KP : Nat} {pk a16 sk : List Byte}

/-- What the subtrees of tree `t` change. -/
abbrev subW (p : Params) (S SG : BitVec 32) (t : Nat) : List Region :=
  (List.range 4).map (fun k => (⟨at' S (Layout.laneA k + p.n + 16), 16 + 2 * p.n⟩ : Region)) ++
    [⟨State.addr S, workUsed⟩, ⟨at' S 1216, 64⟩, ⟨at' S Layout.oN, 32 * Layout.nodeSlots⟩,
    ⟨at' S Layout.oRoots, 1024⟩, ⟨at' SG (t * tsl p), tsl p⟩]

/-- Node `r` of tree `t`'s authentication path in the signature. -/
abbrev authR (p : Params) (SG : BitVec 32) (t r : Nat) : Region := ⟨at' SG (t * tsl p + p.n + r * p.n), p.n⟩

/-- Before subtree `u` of tree `t`, from the state `x₀` before the first. -/
structure SI (hE : Entry p σ S SG KP pk a16 sk) (t u : Nat) (x₀ x : State) : Prop where
  base : Base hE x
  r6 : x.gpr .r6 = BitVec.ofNat 32 (ixOf σ S p t)
  r7 : x.gpr .r7 = BitVec.ofNat 32 t
  r8 : x.gpr .r8 = SG + BitVec.ofNat 32 (t * tsl p)
  r9 : x.gpr .r9 = BitVec.ofNat 32 (u * 2 ^ sh p.a)
  r11 : x.gpr .r11 = BitVec.ofNat 32 (t * 2 ^ p.a)
  skp : SkP hE t (u * 2 ^ sh p.a) x.mem
  auth : ∀ r < sh p.a, bytesAt x.mem (authR p SG t r).base p.n =
    acc p sk pk a16 KP t (ixOf σ S p t) (sh p.a) p.a r u
  top : ∀ r, sh p.a ≤ r → r < p.a → bytesAt x.mem (authR p SG t r).base p.n = toByte 0 p.n
  roots : ∀ v < u, bytesAt x.mem (at' S (Layout.oRoots + v * p.n)) p.n =
    node p sk pk a16 KP (t * 2 ^ (p.a - sh p.a) + v) (sh p.a)
  frame : Frame (subW p S SG t) x₀.mem x.mem

section
variable (hP : FP p) (hE : Entry p σ S SG KP pk a16 sk) {t : Nat} (ht : t < p.k)
include hP hE ht

omit hP hE in
/-- Node `r < a` of the path is in tree `t`'s part. -/
theorem auth_in {r : Nat} (hr : r < p.a) : t * tsl p + p.n + r * p.n + p.n ≤ p.forsSigLen := by
  have := part_in (p := p) (o := p.n + r * p.n) (l := p.n) ht (by
    have := Nat.mul_le_mul_right p.n (show r + 1 ≤ p.a by omega_using [hr])
    simp only [tsl]; rw [Nat.succ_mul] at this; rw [Nat.add_mul, Nat.one_mul]; omega_using [this])
  omega_using [this]

/-- The path's nodes are apart from what the leaves write. -/
theorem auth_loopW {r : Nat} (hr : r < p.a) : ∀ q ∈ loopW p S SG t, Region.Disjoint (authR p SG t r) q := by
  have hin := auth_in ht hr
  have hn := hP.n32
  have hsf := hE.sig_fit
  intro q hq
  simp only [loopW, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with ⟨k, hk, rfl⟩ | rfl | rfl | rfl
  · exact hE.dsig hin (by flay)
  · rw [← at0]; exact hE.dsig hin (by flay)
  · exact Offset.disjoint _ (.inr (by omega_using [])) (by omega_using [hin, hsf]) (by omega_using [hin, hsf])
  · have := hP.pow_s
    have := Nat.mul_le_mul_right p.n (show 2 ^ sh p.a ≤ 512 by omega_using [this])
    exact hE.dsig hin (by have := hP.n32; flay)

omit hE in
/-- The path's heights above `s` are in tree `t`'s part. -/
theorem part_s : t * tsl p + p.n + sh p.a * p.n ≤ p.forsSigLen :=
  part_in (p := p) (o := p.n) (l := sh p.a * p.n) ht (by
    simp only [tsl]; rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hP.sa) _)

/-- A part of tree `t`'s part of the signature is apart from what the heights
of subtree `u` write in `scratch`. -/
theorem sig_subHW {u o l : Nat} (hu : u < 2 ^ (p.a - sh p.a)) (h : o + l ≤ p.forsSigLen)
    (hd : o + l ≤ t * tsl p + p.n ∨ t * tsl p + p.n + sh p.a * p.n ≤ o) :
    ∀ q ∈ subHW p S SG t u, Region.Disjoint ⟨at' SG o, l⟩ q := by
  have hn := hP.n32
  have hs := hP.pow_s
  have hpas := hP.pow_as
  have hps := part_s hP ht
  intro q hq
  simp only [subHW, levelsChanges, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil,
    or_false] at hq
  rcases hq with ((⟨k, hk, rfl⟩ | rfl | rfl | rfl) | rfl | rfl)
  · exact hE.dsig h (by flay)
  · rw [← at0]; exact hE.dsig h (by flay)
  · exact hE.dsig h (by flay)
  · have := Nat.mul_le_mul (show 2 ^ sh p.a + 8 ≤ 520 by omega_using [hs]) hn
    exact hE.dsig h (by flay)
  · exact Offset.disjoint _ (by omega_using [hd]) (by have := hE.sig_fit; omega_using [h, this])
      (by have := hE.sig_fit; omega_using [hps, this])
  · have := Nat.mul_le_mul (show u + 1 ≤ 32 by omega_using [hu, hpas]) hn
    rw [Nat.succ_mul] at this
    exact hE.dsig h (by flay)

/-- The subtree roots are apart from what the leaves write. -/
theorem roots_loopW {v : Nat} (hv : v < 32) : ∀ q ∈ loopW p S SG t, Region.Disjoint ⟨at' S (Layout.oRoots + v * p.n), p.n⟩ q := by
  have hn := hP.n32
  have hs := hP.pow_s
  have hsk := sk_in (p := p) ht
  have : v * p.n + p.n ≤ 1024 := by
    have := Nat.mul_le_mul (show v + 1 ≤ 32 by omega_using [hv]) hn; rwa [Nat.succ_mul] at this
  intro q hq
  simp only [loopW, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with ⟨k, hk, rfl⟩ | rfl | rfl | rfl
  · exact disj_scr S (.inr (by flay)) (by flay) (by flay)
  · rw [← at0]; exact disj_scr S (.inr (by flay)) (by flay) (by flay)
  · exact (hE.dsig hsk (by flay)).symm
  · have := Nat.mul_le_mul (show 2 ^ sh p.a ≤ 512 by omega_using [hs]) hn
    exact disj_scr S (.inr (by flay)) (by flay) (by flay)


/-- The subtree roots but `u`'s are apart from what the heights of subtree `u` write. -/
theorem roots_subHW {v u : Nat} (hv : v < 32) (hu : u < 32) (hvu : v ≠ u) :
    ∀ q ∈ subHW p S SG t u, Region.Disjoint ⟨at' S (Layout.oRoots + v * p.n), p.n⟩ q := by
  have hn := hP.n32
  have hs := hP.pow_s
  have hps := part_s hP ht
  have hv' : v * p.n + p.n ≤ 1024 := by
    have := Nat.mul_le_mul (show v + 1 ≤ 32 by omega_using [hv]) hn; rwa [Nat.succ_mul] at this
  have hu' : u * p.n + p.n ≤ 1024 := by
    have := Nat.mul_le_mul (show u + 1 ≤ 32 by omega_using [hu]) hn; rwa [Nat.succ_mul] at this
  intro q hq
  simp only [subHW, levelsChanges, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil,
    or_false] at hq
  rcases hq with ((⟨k, hk, rfl⟩ | rfl | rfl | rfl) | rfl | rfl)
  · exact disj_scr S (.inr (by flay)) (by flay) (by flay)
  · rw [← at0]; exact disj_scr S (.inr (by flay)) (by flay) (by flay)
  · exact disj_scr S (.inr (by flay)) (by flay) (by flay)
  · have := Nat.mul_le_mul (show 2 ^ sh p.a + 8 ≤ 520 by omega_using [hs]) hn
    exact disj_scr S (.inr (by flay)) (by flay) (by flay)
  · exact (hE.dsig hps (by flay)).symm
  · refine disj_scr S ?_ (by flay) (by flay)
    rcases Nat.lt_or_ge v u with h | h
    · left; have := Nat.mul_le_mul_right p.n (show v + 1 ≤ u by omega_using [h]); rw [Nat.succ_mul] at this
      omega_using [this]
    · right; have := Nat.mul_le_mul_right p.n (show u + 1 ≤ v by omega_using [h, hvu]); rw [Nat.succ_mul] at this
      omega_using [this]

omit hE ht in
/-- What the leaves and the heights of a subtree write is in `subW`. -/
theorem loopW_sub : ∀ r ∈ loopW p S SG t, ∃ R ∈ subW p S SG t, Region.Sub r R := by
  have hn := hP.n32
  have hs := hP.pow_s
  intro r hr
  simp only [loopW, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with ⟨k, hk, rfl⟩ | rfl | rfl | rfl
  · exact ⟨_, List.mem_append_left _ (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩),
      sub_scr S (by omega_using []) (by omega_using [hn])⟩
  · exact ⟨⟨State.addr S, workUsed⟩, by simp [subW], fun _ h => h⟩
  · exact ⟨⟨at' SG (t * tsl p), tsl p⟩, by simp [subW], Offset.sub _ (Nat.le_refl _)
      (by simp only [tsl]; rw [Nat.add_mul, Nat.one_mul]; omega_using [])⟩
  · refine ⟨⟨at' S Layout.oN, 32 * Layout.nodeSlots⟩, by simp [subW], sub_scr S (Nat.le_refl _) ?_⟩
    have := Nat.mul_le_mul (show 2 ^ sh p.a ≤ 520 by omega_using [hs]) hn
    simp only [Layout.nodeSlots]; omega_using [this]

omit hE in
theorem subHW_sub {u : Nat} (hu : u < 32) : ∀ r ∈ subHW p S SG t u, ∃ R ∈ subW p S SG t, Region.Sub r R := by
  have hn := hP.n32
  have hs := hP.pow_s
  have hps := part_s hP ht
  intro r hr
  simp only [subHW, levelsChanges, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil,
    or_false] at hr
  rcases hr with ((⟨k, hk, rfl⟩ | rfl | rfl | rfl) | rfl | rfl)
  · exact ⟨_, List.mem_append_left _ (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩), fun _ h => h⟩
  · exact ⟨⟨State.addr S, workUsed⟩, by simp [subW], fun _ h => h⟩
  · exact ⟨⟨at' S 1216, 64⟩, by simp [subW], fun _ h => h⟩
  · refine ⟨⟨at' S Layout.oN, 32 * Layout.nodeSlots⟩, by simp [subW], sub_scr S (Nat.le_refl _) ?_⟩
    have := Nat.mul_le_mul (show 2 ^ sh p.a + 8 ≤ 520 by omega_using [hs]) hn
    simp only [Layout.nodeSlots]; omega_using [this]
  · refine ⟨⟨at' SG (t * tsl p), tsl p⟩, by simp [subW], Offset.sub _ (by omega_using []) ?_⟩
    have := Nat.mul_le_mul_right p.n hP.sa
    simp only [tsl]; rw [Nat.add_mul, Nat.one_mul]; omega_using [this]
  · have := Nat.mul_le_mul (show u + 1 ≤ 32 by omega_using [hu]) hn; rw [Nat.succ_mul] at this
    exact ⟨⟨at' S Layout.oRoots, 1024⟩, by simp [subW], sub_scr S (by flay) (by flay)⟩

end


/-! ## A subtree -/

/-- The counter of the subtrees and its flags. -/
theorem nextSub_ok (hP : FP p) (hE : Entry p σ S SG KP pk a16 sk) {u : Nat} (hu : u < 2 ^ (p.a - sh p.a))
    {x : State} (hb : Base hE x) (h9 : x.gpr .r9 = BitVec.ofNat 32 (u * 2 ^ sh p.a)) :
    WP isa (.block (Impl.SlhDsa.Arm.addI .r9 (2 ^ sh p.a) .r0 ++ Impl.SlhDsa.Arm.subsI .r0 .r9 (2 ^ p.a) .r1)) x
      (fun x' => Base hE x' ∧ (∀ g, g ≠ .r0 → g ≠ .r1 → g ≠ .r9 → x'.gpr g = x.gpr g) ∧ x'.mem = x.mem ∧
        x'.gpr .r9 = BitVec.ofNat 32 ((u + 1) * 2 ^ sh p.a) ∧ x'.z = decide (u + 1 = 2 ^ (p.a - sh p.a))) := by
  have hb1 : (u + 1) * 2 ^ sh p.a ≤ 2 ^ p.a := by
    have := Nat.mul_le_mul_right (2 ^ sh p.a) (show u + 1 ≤ 2 ^ (p.a - sh p.a) by omega_using [hu])
    rwa [← pow_split p hP.sa] at this
  have hpa := hP.pow_a
  rw [← List.append_nil (Impl.SlhDsa.Arm.subsI .r0 .r9 (2 ^ p.a) .r1)]
  refine addI_ok (by decide) fun x₁ u₁ => subsI_ok (by decide) fun x₂ u₂ => WP.block_nil ?_
  have e9 : x₁.gpr .r9 = BitVec.ofNat 32 ((u + 1) * 2 ^ sh p.a) := by
    rw [u₁.gpr, h9, ← BitVec.ofNat_add, Nat.succ_mul]
  refine ⟨(hb.same u₁.keep.rd u₁.keep.wr u₁.keep.sp u₁.mem (u₁.other _ (by decide) (by decide))
      (u₁.other _ (by decide) (by decide))).same u₂.fl.rd u₂.fl.wr u₂.fl.sp u₂.fl.mem
      (u₂.other _ (by decide) (by decide)) (u₂.other _ (by decide) (by decide)),
    fun g h0 h1 h9' => by rw [u₂.other _ h0 h1, u₁.other _ h9' h0], by rw [u₂.fl.mem, u₁.mem],
    by rw [u₂.other _ (by decide) (by decide), e9], ?_⟩
  rw [u₂.fl.z, e9, Levels.z_sub (by omega_using [hb1, hpa]) (by omega_using [hpa]),
    pow_split p hP.sa]
  exact decide_eq_decide.mpr ⟨fun h => Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos _) h, fun h => by rw [h]⟩

/-- Subtree `u` of tree `t`. -/
theorem sub_step (hP : FP p) (hE : Entry p σ S SG KP pk a16 sk) (T : Thash4Impl p.family p.n) (t4name ln : String)
    {t u : Nat} (ht : t < p.k) (hu : u < 2 ^ (p.a - sh p.a)) {x₀ x : State} (hI : SI hE t u x₀ x) :
    WP isa (Impl.SlhDsa.Arm.Fors.subtreeBody ⟨p.n, p.len⟩ p.a t4name ln T.code) x
      (fun x' => SI hE t (u + 1) x₀ x' ∧ x'.z = decide (u + 1 = 2 ^ (p.a - sh p.a))) := by
  have hn := hP.n32
  have hpas := hP.pow_as
  have hsa := hP.sa
  unfold Impl.SlhDsa.Arm.Fors.subtreeBody
  refine WP.seq (wp_mov (eval_imm (by decide)) fun x₁ v₁ => WP.block_nil ?_)
  have hl₁ : LI hE t u 0 x₁ x₁ := ⟨⟨hI.base.upd v₁ (by decide) (by decide), by rw [v₁.other _ (by decide), hI.r6],
    by rw [v₁.other _ (by decide), hI.r7], by rw [v₁.other _ (by decide), hI.r8], by rw [v₁.other _ (by decide), hI.r9],
    by rw [v₁.gpr]; rfl, by rw [v₁.other _ (by decide), hI.r11]⟩, by rw [v₁.mem, Nat.add_zero]; exact hI.skp,
    fun _ h => absurd h (Nat.not_lt_zero _), Frame.refl _ _, rfl, Nat.zero_le _⟩
  refine WP.seq (WP.mono (leaves_ok hP hE T t4name ht hu hl₁) fun x₂ hl₂ => ?_)
  refine WP.seq (WP.mono (subH_ok hP hE T t4name ln ht hu hl₂.lr hl₂.nodes) fun x₃ hs₃ => ?_)
  have h9₃ : x₃.gpr .r9 = BitVec.ofNat 32 (u * 2 ^ sh p.a) := by rw [hs₃.regs _ (by decide), hl₂.lr.r9]
  refine WP.mono (nextSub_ok hP hE hu hs₃.base h9₃) fun x₄ ⟨hb₄, g₄, m₄, r9₄, z₄⟩ => ⟨?_, z₄⟩
  have f₂ : Frame (loopW p S SG t) x.mem x₂.mem := by rw [← v₁.mem]; exact hl₂.frame
  have hu32 : u < 32 := by omega_using [hu, hpas]
  have g : ∀ g ∈ [Reg.r6, .r7, .r8, .r11], x₄.gpr g = x₂.gpr g := fun g hg => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rw [g₄ g (by rcases hg with rfl | rfl | rfl | rfl <;> decide) (by rcases hg with rfl | rfl | rfl | rfl <;> decide)
      (by rcases hg with rfl | rfl | rfl | rfl <;> decide), hs₃.regs g (by rcases hg with rfl | rfl | rfl | rfl <;> decide)]
  have hsk := sk_in (p := p) ht
  refine ⟨hb₄, by rw [g _ (by decide), hl₂.lr.r6], by rw [g _ (by decide), hl₂.lr.r7], by rw [g _ (by decide), hl₂.lr.r8],
    r9₄, by rw [g _ (by decide), hl₂.lr.r11], ?_, fun r hr => ?_, fun r h₁ h₂ => ?_, fun v hv => ?_, ?_⟩
  · rw [m₄, Nat.succ_mul]
    exact hl₂.skp.keep hP hs₃.frame (sig_subHW hP hE ht hu hsk (.inl (by omega_using [])))
  · have hra : r < p.a := by omega_using [hr, hsa]
    rw [m₄]
    show bytesAt x₃.mem (at' SG (t * tsl p + p.n + r * p.n)) p.n = _
    rw [hs₃.auth r hr, bytesAt_frame f₂ (auth_loopW hP hE ht hra) (by omega_using [hn]), hI.auth r hr]
    exact X86_64.Fors.acc_succ p sk pk a16 KP hn t _ _ _ r u
  · have hin := auth_in ht h₂
    have : sh p.a * p.n ≤ r * p.n := Nat.mul_le_mul_right _ h₁
    rw [m₄, bytesAt_frame hs₃.frame (sig_subHW hP hE ht hu hin (.inr (by omega_using [this]))) (by omega_using [hn]),
      bytesAt_frame f₂ (auth_loopW hP hE ht h₂) (by omega_using [hn])]
    exact hI.top r h₁ h₂
  · rw [m₄]
    by_cases e : v = u
    · subst e; exact hs₃.root
    · have hv32 : v < 32 := by omega_using [hv, hu32]
      rw [bytesAt_frame hs₃.frame (roots_subHW hP hE ht hv32 hu32 e) (by omega_using [hn]),
        bytesAt_frame f₂ (roots_loopW hP hE ht hv32) (by omega_using [hn])]
      exact hI.roots v (by omega_using [hv, e])
  · rw [m₄]
    exact hI.frame.trans ((f₂.sub (loopW_sub hP)).trans (hs₃.frame.sub (subHW_sub hP ht hu32)))

/-- The subtrees of tree `t`. -/
theorem subs_ok (hP : FP p) (hE : Entry p σ S SG KP pk a16 sk) (T : Thash4Impl p.family p.n) (t4name ln : String)
    {t : Nat} (ht : t < p.k) {x₀ : State} (h0 : SI hE t 0 x₀ x₀) :
    WP isa (.loop (Impl.SlhDsa.Arm.Fors.subtreeBody ⟨p.n, p.len⟩ p.a t4name ln T.code) .ne) x₀
      (SI hE t (2 ^ (p.a - sh p.a)) x₀) := by
  refine wpLoop (I := fun m x => ∃ u, u + m = 2 ^ (p.a - sh p.a) ∧ 0 < m ∧ SI hE t u x₀ x)
    (fun m => !decide (m = 1)) (fun m => m - 1) (fun m x ⟨u, hum, hm, hI⟩ => ?_) (2 ^ (p.a - sh p.a))
    ⟨0, by omega_using [], Nat.two_pow_pos _, h0⟩
  refine WP.mono (sub_step hP hE T t4name ln ht (by omega_using [hum, hm]) hI) fun x' ⟨hI', hz⟩ => ⟨?_, ?_, ?_⟩
  · rw [eval_ne, hz]
    by_cases e : m = 1
    · rw [decide_eq_true (by omega_using [e, hum]), decide_eq_true e]
    · rw [decide_eq_false (by omega_using [e, hum]), decide_eq_false e]
  · intro hc
    have e : m = 1 := by simpa using hc
    rw [show 2 ^ (p.a - sh p.a) = u + 1 by omega_using [e, hum]]; exact hI'
  · intro hc
    have e : m ≠ 1 := by simpa using hc
    exact ⟨by omega_using [e, hm], u + 1, by omega_using [e, hm, hum], by omega_using [e, hm], hI'⟩

end VG.Proof.SlhDsa.Arm.Fors
