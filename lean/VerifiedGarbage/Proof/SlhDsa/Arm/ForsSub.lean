module

-- separate module: the leaves' loop and the call of `levels`, apart from the subtree's heights so that the parts of FORS's proof build in parallel.

public import VerifiedGarbage.Proof.SlhDsa.Arm.ForsLeaves
public import VerifiedGarbage.Proof.SlhDsa.Arm.LevelsCT
import VerifiedGarbage.Proof.SlhDsa.Lemmas
import VerifiedGarbage.Proof.Framework.Arm.Exec
import VerifiedGarbage.Proof.Framework.Arm.Call
import VerifiedGarbage.Proof.Framework.Arm.Inline
import VerifiedGarbage.Proof.Framework.Covers
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega

/-!
# SLH-DSA on ARMv7: `forsSign`, the leaves of a subtree and `levels`

The loop of the leaves of subtree `u` of tree `t` (`leaves_ok`: the
leaves to the nodes, the private key value of the tree's index captured if
it is in the subtree, `LI`), and a call of `levels` from a state with `Base`
(`lvcall_ok`, by `Levels.levelscall_ok`), with its parameters in frame 3's
variables (`params_ok`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.Arm.Fors

open VG VG.Arm VG.Arm.Steps
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.Arm (Layout thashCall thashArgs)
open VG.Proof.SlhDsa.Arm.Blocks
open VG.Proof.SlhDsa.Arm.VerifyBase
open VG.Proof.SlhDsa.Arm.Wots4 (LaneA la laneR la_sub t4ch)
open VG.Proof.SlhDsa.X86_64.Fors (node)

variable {p : Params} {σ : State} {S SG : BitVec 32} {KP : Nat} {pk a16 sk : List Byte}

/-! ## The loop of the leaves -/

/-- What the leaves of a subtree change. -/
abbrev loopW (p : Params) (S SG : BitVec 32) (t : Nat) : List Region :=
  lanesR p S ++ [⟨State.addr S, workUsed⟩, ⟨at' SG (t * tsl p), p.n⟩, ⟨at' S Layout.oN, 2 ^ sh p.a * p.n⟩]

/-- Before leaf `j` of subtree `u` of tree `t`, from the state `w₀` before
the first. -/
structure LI (hE : Entry p σ S SG KP pk a16 sk) (t u j : Nat) (w₀ w : State) : Prop where
  lr : LR hE t u j w
  skp : SkP hE t (u * 2 ^ sh p.a + j) w.mem
  nodes : ∀ i < j, bytesAt w.mem (at' S (Layout.oN + i * p.n)) p.n = node p sk pk a16 KP (lX p t u 0 + i) 0
  frame : Frame (loopW p S SG t) w₀.mem w.mem
  j4 : j % 4 = 0
  jle : j ≤ 2 ^ sh p.a

theorem leaf_step (hP : FP p) (hE : Entry p σ S SG KP pk a16 sk) (T : Thash4Impl p.family p.n) (name : String)
    {t u j : Nat} (ht : t < p.k) (hu : u < 2 ^ (p.a - sh p.a)) (hj : j < 2 ^ sh p.a) {w₀ w : State}
    (hI : LI hE t u j w₀ w) :
    WP isa (Impl.SlhDsa.Arm.Fors.leafBody ⟨p.n, p.len⟩ p.a name T.code) w (fun w' =>
      LI hE t u (j + 4) w₀ w' ∧ w'.z = decide (j + 4 = 2 ^ sh p.a)) := by
  have hn := hP.n32
  have hs := hP.pow_s
  have hj4 : j + 4 ≤ 2 ^ sh p.a := by
    have h₁ := hP.pow_s4; have h₂ := hI.j4; omega_using [hj, h₁, h₂]
  have hsk' := sk_in (p := p) ht
  refine WP.mono (leaf_ok hP hE T name ht hu hj4 hI.lr hI.skp) fun w' ⟨hl', hz', hs', hn', hf'⟩ => ⟨⟨hl', ?_, ?_,
    hI.frame.trans (hf'.sub fun r hr => ?_), by omega_using [hI.j4], hj4⟩, hz'⟩
  · rw [show u * 2 ^ sh p.a + (j + 4) = u * 2 ^ sh p.a + j + 4 by omega_using []]; exact hs'
  · intro i hi
    by_cases e : j ≤ i
    · have := hn' (i - j) (by omega_using [hi, e])
      rw [show j + (i - j) = i by omega_using [e], show lX p t u j + (i - j) = lX p t u 0 + i by
        simp only [lX]; omega_using [e]] at this
      exact this
    · have hij : i * p.n + p.n ≤ j * p.n := by
        have := Nat.mul_le_mul_right p.n (show i + 1 ≤ j by omega_using [e]); rw [Nat.succ_mul] at this; exact this
      have hjn : (j + 4) * p.n ≤ 512 * 32 := Nat.mul_le_mul (by omega_using [hj4, hs]) hn
      rw [Nat.add_mul] at hjn
      rw [bytesAt_frame hf' (fun r hr => ?_) (by omega_using [hn])]
      · exact hI.nodes i (by omega_using [e])
      simp only [leafW, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil,
        or_false] at hr
      rcases hr with ⟨k, hk, rfl⟩ | rfl | rfl | rfl
      · exact disj_scr S (.inr (by flay)) (by flay) (by flay)
      · rw [← at0]; exact disj_scr S (.inr (by flay)) (by flay) (by flay)
      · exact (hE.dsig hsk' (by flay)).symm
      · exact disj_scr S (.inl (by omega_using [hij])) (by flay) (by flay)
  · simp only [leafW, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil,
      or_false] at hr
    rcases hr with ⟨k, hk, rfl⟩ | rfl | rfl | rfl
    · exact ⟨laneR p S k, List.mem_append_left _ (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩), fun _ h => h⟩
    · exact ⟨_, List.mem_append_right _ List.mem_cons_self, fun _ h => h⟩
    · exact ⟨_, List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self), fun _ h => h⟩
    · refine ⟨_, List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)), ?_⟩
      have : (j + 4) * p.n ≤ 2 ^ sh p.a * p.n := Nat.mul_le_mul_right _ hj4
      rw [Nat.add_mul] at this
      exact sub_scr S (by omega_using []) (by omega_using [this])

/-- The loop of the leaves. -/
theorem leaves_ok (hP : FP p) (hE : Entry p σ S SG KP pk a16 sk) (T : Thash4Impl p.family p.n) (name : String)
    {t u : Nat} (ht : t < p.k) (hu : u < 2 ^ (p.a - sh p.a)) {w₀ : State} (h0 : LI hE t u 0 w₀ w₀) :
    WP isa (.loop (Impl.SlhDsa.Arm.Fors.leafBody ⟨p.n, p.len⟩ p.a name T.code) .ne) w₀
      (LI hE t u (2 ^ sh p.a) w₀) := by
  have hs4 := hP.pow_s4
  have hs64 := hP.pow_s64
  refine wpLoop (I := fun m w => ∃ j, j + 4 * m = 2 ^ sh p.a ∧ 0 < m ∧ LI hE t u j w₀ w)
    (fun m => !decide (m = 1)) (fun m => m - 1) (fun m w ⟨j, hjm, hm, hI⟩ => ?_) (2 ^ sh p.a / 4)
    ⟨0, by omega_using [hs4], by omega_using [hs64], h0⟩
  refine WP.mono (leaf_step hP hE T name ht hu (by omega_using [hjm, hm]) hI) fun w' ⟨hI', hz⟩ => ⟨?_, ?_, ?_⟩
  · rw [eval_ne, hz]
    by_cases e : m = 1
    · rw [decide_eq_true (by omega_using [e, hjm]), decide_eq_true e]
    · rw [decide_eq_false (by omega_using [e, hjm]), decide_eq_false e]
  · intro hc
    have e : m = 1 := by simpa using hc
    rw [show 2 ^ sh p.a = j + 4 by omega_using [e, hjm]]; exact hI'
  · intro hc
    have e : m ≠ 1 := by simpa using hc
    exact ⟨by omega_using [e, hm], j + 4, by omega_using [e, hm, hjm], by omega_using [e, hm], hI'⟩


/-! ## A call of `levels` -/

/-- What `levels` changes is allowed. -/
theorem wok_lch (hP : FP p) (S SG : BitVec 32) {h : Nat} (hc : (2 ^ h + 8) * p.n ≤ 32 * Layout.nodeSlots) :
    ∀ r ∈ levelsChanges p S (2 ^ h), WOk p S SG r := by
  have hn := hP.n32
  intro r hr
  simp only [levelsChanges, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil,
    or_false] at hr
  rcases hr with ⟨k, hk, rfl⟩ | rfl | rfl | rfl
  · rw [Nat.add_assoc]; exact wok_laneA hP S SG hk (Nat.le_refl _) (by omega_using [hn])
  · rw [← at0]; exact wok_work S SG (Nat.le_refl _)
  · exact wok_frame3 S SG (by flay) (by flay)
  · exact wok_nodes S SG (by flay) (by simp only [Layout.nodeSlots] at hc; flay)

/-- A call of `levels` from a state with `Base`: `count = 2^h` nodes of
height `z₀` at `oN`, the path at `sig + o`, the parameters in frame 3. -/
theorem lvcall_ok (hP : FP p) (hE : Entry p σ S SG KP pk a16 sk) (T : Thash4Impl p.family p.n)
    (t4name ln : String) {u : State} (hb : Base hE u) {h z₀ o : Nat} (hh : 1 ≤ h) (hz : z₀ + h ≤ 14)
    (hc : (2 ^ h + 8) * p.n ≤ 32 * Layout.nodeSlots) (hO : o + h * p.n ≤ p.forsSigLen) (ho : o < p.forsSigLen)
    (h0 : u.gpr .r0 = S) (h1 : u.gpr .r1 = BitVec.ofNat 32 (2 ^ h)) (h2 : u.gpr .r2 = BitVec.ofNat 32 z₀)
    (h3 : u.gpr .r3 = SG + BitVec.ofNat 32 o) (v0 : (varAt u.mem S 3 0).toNat < 2 ^ 24)
    (v1 : (varAt u.mem S 3 1).toNat < 2 ^ 24) (v4 : (varAt u.mem S 3 4).toNat < 2 ^ 31) {Q : State → Prop}
    (k : ∀ u', Base hE u' → (∀ r ∈ preserved, r ≠ .lr → u'.gpr r = u.gpr r) →
      bytesAt u'.mem (at' S Layout.oN) p.n =
        (upNodes p pk a16 (varAt u.mem S 3 2).toNat (varAt u.mem S 3 3).toNat (varAt u.mem S 3 1).toNat z₀
          (nodesAt p u.mem (at' S Layout.oN) (2 ^ h)) h).getD 0 [] →
      (∀ r < h, bytesAt u'.mem (at' SG (o + r * p.n)) p.n =
        xorB (bytesAt u.mem (at' SG (o + r * p.n)) p.n)
          (pick p.n (upNodes p pk a16 (varAt u.mem S 3 2).toNat (varAt u.mem S 3 3).toNat (varAt u.mem S 3 1).toNat z₀
            (nodesAt p u.mem (at' S Layout.oN) (2 ^ h)) r) ((varAt u.mem S 3 0).toNat / 2 ^ (z₀ + r))
            (varAt u.mem S 3 4).toNat (z₀ + r))) →
      Frame (levelsChanges p S (2 ^ h) ++ [⟨at' SG o, h * p.n⟩]) u.mem u'.mem → Q u') :
    WP isa (.call ln (Impl.SlhDsa.Arm.Tree.levels ⟨p.n, p.len⟩ t4name T.code)) u Q := by
  have hn := hP.n32
  have hsf := hE.sig_fit
  have hp32 : 2 ^ h < 2 ^ 32 := Nat.pow_lt_pow_right (by decide) (by omega_using [hz])
  generalize hwr : ([⟨State.addr S, scratchLen⟩, ⟨at' SG o, h * p.n⟩] : List Region) = wr
  generalize he : u.callEntry.withRegions [] wr = e
  have g0 : e.gpr .r0 = S := by rw [← he, Wots4.ce_gpr _ _ (by decide), h0]
  have g1 : e.gpr .r1 = BitVec.ofNat 32 (2 ^ h) := by rw [← he, Wots4.ce_gpr _ _ (by decide), h1]
  have g2 : e.gpr .r2 = BitVec.ofNat 32 z₀ := by rw [← he, Wots4.ce_gpr _ _ (by decide), h2]
  have g3 : e.gpr .r3 = SG + BitVec.ofNat 32 o := by rw [← he, Wots4.ce_gpr _ _ (by decide), h3]
  have a3 : State.addr (SG + BitVec.ofNat 32 o) = at' SG o := by
    have := hE.sig_at (d := 0) ho; rwa [Nat.add_zero, at0] at this
  have em : e.mem = u.mem := by rw [← he]; rfl
  have hhs : heightsOf e = h := by
    show (e.gpr .r1).toNat.log2 = h
    rw [g1, Wots4.toNat_small hp32, Nat.log2_two_pow]
  have hpre : (levelsContract p).pre e := by
    refine ⟨?_, ⟨pk, a16, by rw [g0, em]; exact hb.env⟩, by rw [hhs]; exact hh, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hhs, g0, g3, a3]
      refine ⟨by rw [← he]; rfl, by rw [← he, ← hwr]; rfl, by show S.toNat + scratchLen ≤ _; have := hE.scr_fit; simpa [scratchLen] using this,
        ?_, ?_, fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil⟩
      · show (at' SG o).toNat + h * p.n ≤ 2 ^ 32
        rw [← a3, Wots4.addr_toNat, hE.sig_toNat ho]; omega_using [hO, hsf]
      · have := hE.dsig (o := o) (l := h * p.n) (a := 0) (m := Layout.oSigTmp) hO (by omega_using [])
        rwa [at0] at this
    · rw [g2, hhs, Wots4.toNat_small (by omega_using [hz])]; exact hz
    · rw [hhs, g1, Wots4.toNat_small hp32]
    · rw [g1, Wots4.toNat_small hp32]; exact hc
    · rw [g0, em]; exact v0
    · rw [g0, em]; exact v1
    · rw [g0, em]; exact v4
  have cw : Covers wr u.wr := hwr ▸ Covers.pair (Covers.of_mem fun r hr => by
      rw [List.mem_singleton.mp hr]; exact hE.scr_mem hb.wr)
    (Covers.one (hE.inSig hb.wr hO (Nat.mul_pos (by omega_using [hh]) (by have := hP.n16; omega_using [this]))))
  rw [← he] at hpre
  refine Levels.levelscall_ok hP.vp.nn T hP.vp.fam t4name ln hpre (Covers.right (by simpa using cw)) cw
    fun u' hrd hwr' hsp hf hpr hpost => ?_
  rw [he] at hpost
  obtain ⟨_, hnode, hauth, hfr⟩ := hpost pk a16 (by rw [g0, em]; exact hb.env)
  rw [em] at hnode hauth hfr
  simp only [State.withRegions_mem] at hnode hauth hfr
  rw [g0, g1, g2, hhs, Wots4.toNat_small hp32, Wots4.toNat_small (by omega_using [hz])] at hnode
  rw [g0, g1, g2, g3, a3, hhs, Wots4.toNat_small hp32, Wots4.toNat_small (by omega_using [hz])] at hauth
  rw [g0, g1, g3, a3, hhs, Wots4.toNat_small hp32] at hfr
  refine k u' (hb.mono hP hrd hwr' hsp (hpr _ (by decide) (by decide)) (hpr _ (by decide) (by decide)) hfr fun r hr => ?_)
    hpr hnode (fun r hr => ?_) hfr
  · rcases List.mem_append.mp hr with hr | hr
    · exact wok_lch hP S SG hc r hr
    · rw [List.mem_singleton.mp hr]; exact wok_sig hE hO
  · rw [at'_add]; exact hauth r hr


/-! ## The parameters of `levels` -/

open VG.Impl.SlhDsa.Arm.Tree (Src) in
/-- The value of a parameter. -/
def srcVal (u : State) : Src → BitVec 32
  | .reg r => u.gpr r
  | .imm v => BitVec.ofNat 32 v

open VG.Impl.SlhDsa.Arm.Tree (Src) in
/-- A parameter to variable `i` of frame 3. -/
theorem store_ok (hP : FP p) (hE : Entry p σ S SG KP pk a16 sk) {u : State} (hb : Base hE u) {i : Nat} (hi : i < 5)
    (c : Src) {is : List Instr} {Q : State → Prop}
    (k : ∀ u', Base hE u' → (∀ g, g ≠ .r12 → u'.gpr g = u.gpr g) → varAt u'.mem S 3 i = srcVal u c →
      Frame [⟨at' S (1256 + 4 * i), 4⟩] u.mem u'.mem → WP isa (.block is) u' Q) :
    WP isa (.block (c.store (Impl.SlhDsa.Arm.Tree.var i) ++ is)) u Q := by
  have hf := hE.scr_fit
  have hW : WOk p S SG ⟨at' S (1256 + 4 * i), 4⟩ := wok_frame3 S SG (by omega_using []) (by omega_using [hi])
  cases c with
  | reg r =>
    rw [Impl.SlhDsa.Arm.Tree.Src.store, List.singleton_append]
    refine wp_str' (by rw [var_eq]; omega_using [hi]) (by rw [hb.r4, var_eq]; omega_using [hf, hi])
      (by rw [hb.r4, var_eq]; exact in_scr (hE.scr_mem hb.wr) (by omega_using [hi])) fun u' m => ?_
    rw [hb.r4, var_eq] at m
    have fr : Frame [⟨at' S (1256 + 4 * i), 4⟩] u.mem u'.mem := by rw [m.mem]; exact frame_writeW32 _ _ _
    exact k u' (hb.mono hP m.rd m.wr m.sp (by rw [m.gpr]) (by rw [m.gpr]) fr fun r hr => by
      rw [List.mem_singleton.mp hr]; exact hW) (fun g _ => by rw [m.gpr])
      (by simp only [varAt, oVar3_eq, m.mem, Mem.readW_writeW_self32, srcVal]) fr
  | imm v =>
    rw [Impl.SlhDsa.Arm.Tree.Src.store, List.append_assoc, List.singleton_append]
    refine movI_ok fun u₁ v₁ => ?_
    have hb₁ := hb.upd v₁ (by decide) (by decide)
    refine wp_str' (by rw [var_eq]; omega_using [hi]) (by rw [hb₁.r4, var_eq]; omega_using [hf, hi])
      (by rw [hb₁.r4, var_eq]; exact in_scr (hE.scr_mem hb₁.wr) (by omega_using [hi])) fun u' m => ?_
    rw [hb₁.r4, var_eq] at m
    have fr : Frame [⟨at' S (1256 + 4 * i), 4⟩] u.mem u'.mem := by rw [m.mem, v₁.mem]; exact frame_writeW32 _ _ _
    exact k u' (hb₁.mono hP m.rd m.wr m.sp (by rw [m.gpr]) (by rw [m.gpr]) (by rw [v₁.mem]; exact fr)
      fun r hr => by rw [List.mem_singleton.mp hr]; exact hW) (fun g hg => by rw [m.gpr, v₁.other _ hg])
      (by simp only [varAt, oVar3_eq, m.mem, Mem.readW_writeW_self32, srcVal, v₁.gpr]) fr

open VG.Impl.SlhDsa.Arm.Tree (Src) in
/-- `setParams`: the five parameters to frame 3's variables 0 to 4. -/
theorem params_ok (hP : FP p) (hE : Entry p σ S SG KP pk a16 sk) {u : State} (hb : Base hE u)
    (c₀ c₁ c₂ c₃ c₄ : Src) (n₁ : c₁ ≠ .reg .r12) (n₂ : c₂ ≠ .reg .r12) (n₃ : c₃ ≠ .reg .r12)
    (n₄ : c₄ ≠ .reg .r12) {is : List Instr} {Q : State → Prop}
    (k : ∀ u', Base hE u' → (∀ g, g ≠ .r12 → u'.gpr g = u.gpr g) →
      varAt u'.mem S 3 0 = srcVal u c₀ → varAt u'.mem S 3 1 = srcVal u c₁ → varAt u'.mem S 3 2 = srcVal u c₂ →
      varAt u'.mem S 3 3 = srcVal u c₃ → varAt u'.mem S 3 4 = srcVal u c₄ →
      Frame [⟨at' S 1256, 20⟩] u.mem u'.mem → WP isa (.block is) u' Q) :
    WP isa (.block (Impl.SlhDsa.Arm.Tree.setParams c₀ c₁ c₂ c₃ c₄ ++ is)) u Q := by
  have sv : ∀ {c : Src} {v v' : State}, c ≠ .reg .r12 → (∀ g, g ≠ .r12 → v'.gpr g = v.gpr g) →
      srcVal v' c = srcVal v c := fun {c v v'} hc hg => by
    cases c with
    | reg r => exact hg r fun e => hc (by rw [e])
    | imm v => rfl
  have kv : ∀ {m m' : Mem} {i j : Nat}, i < 5 → j < 5 → i ≠ j → Frame [⟨at' S (1256 + 4 * j), 4⟩] m m' →
      varAt m' S 3 i = varAt m S 3 i := fun hi hj hij hf => by
    simp only [varAt, oVar3_eq]
    exact readW_keep hf fun r hr => by
      rw [List.mem_singleton.mp hr]; exact disj_scr S (by omega_using [hij]) (by omega_using [hi]) (by omega_using [hj])
  have sf : ∀ {m m' : Mem} {j : Nat}, j < 5 → Frame [⟨at' S (1256 + 4 * j), 4⟩] m m' → Frame [⟨at' S 1256, 20⟩] m m' :=
    fun hj hf => hf.sub fun r hr => by
      rw [List.mem_singleton.mp hr]; exact ⟨_, List.mem_singleton_self _, sub_scr S (by omega_using []) (by omega_using [hj])⟩
  simp only [Impl.SlhDsa.Arm.Tree.setParams, List.append_assoc]
  refine store_ok hP hE hb (i := 0) (by decide) c₀ fun u₀ b₀ g₀ y₀ f₀ => ?_
  refine store_ok hP hE b₀ (i := 1) (by decide) c₁ fun u₁ b₁ g₁ y₁ f₁ => ?_
  refine store_ok hP hE b₁ (i := 2) (by decide) c₂ fun u₂ b₂ g₂ y₂ f₂ => ?_
  refine store_ok hP hE b₂ (i := 3) (by decide) c₃ fun u₃ b₃ g₃ y₃ f₃ => ?_
  refine store_ok hP hE b₃ (i := 4) (by decide) c₄ fun u₄ b₄ g₄ y₄ f₄ => ?_
  refine k u₄ b₄ (fun g hg => by rw [g₄ g hg, g₃ g hg, g₂ g hg, g₁ g hg, g₀ g hg]) ?_ ?_ ?_ ?_ ?_
    ((((sf (by decide) f₀).trans (sf (by decide) f₁)).trans (sf (by decide) f₂)).trans (sf (by decide) f₃) |>.trans
      (sf (by decide) f₄))
  · rw [kv (by decide) (by decide) (by decide) f₄, kv (by decide) (by decide) (by decide) f₃,
      kv (by decide) (by decide) (by decide) f₂, kv (by decide) (by decide) (by decide) f₁, y₀]
  · rw [kv (by decide) (by decide) (by decide) f₄, kv (by decide) (by decide) (by decide) f₃,
      kv (by decide) (by decide) (by decide) f₂, y₁, sv n₁ g₀]
  · rw [kv (by decide) (by decide) (by decide) f₄, kv (by decide) (by decide) (by decide) f₃, y₂, sv n₂ g₁, sv n₂ g₀]
  · rw [kv (by decide) (by decide) (by decide) f₄, y₃, sv n₃ g₂, sv n₃ g₁, sv n₃ g₀]
  · rw [y₄, sv n₄ g₃, sv n₄ g₂, sv n₄ g₁, sv n₄ g₀]

end VG.Proof.SlhDsa.Arm.Fors
