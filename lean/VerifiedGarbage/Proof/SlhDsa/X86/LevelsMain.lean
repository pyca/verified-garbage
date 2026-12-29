module

public import VerifiedGarbage.Proof.Framework.X86.KeepFp
public import VerifiedGarbage.Proof.SlhDsa.X86.LevelsHeight
public import VerifiedGarbage.Impl.SlhDsa.X86.Shake
public import VerifiedGarbage.Proof.SlhDsa.X86.TabWitness
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.MlKem.X86.Common
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.OffsetBelow
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.SlhDsa.Lemmas
import VerifiedGarbage.Proof.SlhDsa.X86.Copy

-- separate module: the internal function's proof, which its callers use through `Instances`.

/-!
# SLH-DSA on x86 (32-bit), `levels`: the whole function

The body of the leaf, from the push of its frame: the number of nodes and
the first height from the arguments (`init_piece`), then the heights
(`heights_piece`), for each number of heights (`body_piece`); the leaf
around it (`levels_piece`), and the contract's postcondition from the last
height's invariant (`post_of`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86.Levels

open VG VG.X86 VG.X86.Wp
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.X86 (Layout)
open VG.Impl.SlhDsa.X86.Tree
open VG.Proof.MlKem.X86 (Piece P0 E0 frameR LeafEnd LeafPost)

namespace Piece

variable {Pre : State → Prop} {Pub : State → State → Prop} {A B : State → State → Prop}

/-- A piece under a precondition that never holds. -/
theorem of_false {c : Prog isa} (h : ∀ s₀, ¬ Pre s₀) : Piece Pre Pub A B c where
  wp s₀ _ h₀ _ := absurd h₀ (h s₀)
  ct s₀ _ h₀ _ _ := absurd h₀ (h s₀)

end Piece

section
variable {p : Params} {stack : Nat}

/-- The leaf's frame's push keeps the arguments, `scratch` and the path. -/
theorem P0_core {s₀ : State} : Core p stack s₀ (P0 s₀) :=
  ⟨pushed_gpr _ _ (by decide), Proof.MlKem.X86.P0_esp s₀, pushed_rd _ _, rfl, Frame.refl _ _⟩

/-- The number of nodes and the first height, from the arguments. -/
theorem init_piece (hn : p.n = 16 ∨ p.n = 32) (hs : 16 ≤ stack) {H : Nat} :
    Piece (PreH p stack H) (Pub p stack) (fun s₀ s => s = P0 s₀) (HI p stack 0)
      (.block levelsInit) := by
  refine pieceSse [.esp, .ebx] (fun s₀ t ⟨hp, _⟩ ht => ?_) (fun s₀ s₀' t t' _ _ hpub a a' r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst a; subst a'
    rcases hr with rfl | rfl
    · rw [Proof.MlKem.X86.P0_esp, Proof.MlKem.X86.P0_esp]; exact congrArg (· - 16) hpub.2.1
    · rw [(P0_core (p := p) (stack := stack) (s₀ := s₀)).ebx, (P0_core (p := p) (stack := stack) (s₀ := s₀')).ebx,
        pub_ebx hpub]) init_ct
  subst ht
  have hc : Core p stack s₀ (P0 s₀) := P0_core
  have hn32 : p.n ≤ 32 := by omega_using [hn]
  have hfit := hp.scr_fit
  obtain ⟨hno, hno₁, hno₂⟩ := hp.no
  simp only [levelsInit, var, aCount, aZ0, Impl.SlhDsa.X86.argAt]
  refine wp_ldm (b := .esp) (B := (P0 s₀).gpr .esp) (o := 20 + 4 * 1) rfl (hc.argIn hp (by decide)) fun t₁ u₁ => ?_
  refine wp_ldm (b := .esp) (B := (P0 s₀).gpr .esp) (o := 20 + 4 * 2) (u₁.other _ (by decide))
    (by rw [u₁.rd, u₁.wr]; exact hc.argIn hp (by decide)) fun t₂ u₂ => ?_
  refine wp_stm (b := .ebx) (B := s₀.gpr .ebx) (o := Layout.oVar 4 1)
    (by rw [u₂.other _ (by decide), u₁.other _ (by decide), hc.ebx])
    (by rw [u₂.wr, u₁.wr, scr_addr hfit (by decide)]; exact hc.scrInW hp (by rw [oVar4]; omega_using []))
    fun t₃ u₃ => WP.block_nil ?_
  have hm : t₂.mem = (P0 s₀).mem := by rw [u₂.mem, u₁.mem]
  have f₃ : Frame [⟨at' (SA s₀) (Layout.oVar 4 1), 4⟩] (P0 s₀).mem t₃.mem := by
    rw [u₃.mem, hm, scr_addr hfit (by decide)]
    exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Region.contains_self _ _)
  have hreg : ∀ g, g ≠ .esi → g ≠ .eax → t₃.gpr g = (P0 s₀).gpr g := fun g h₁ h₂ => by
    rw [u₃.gpr, u₂.other _ h₂, u₁.other _ h₁]
  have hvar : ∀ i < 16, i ≠ 1 → vr s₀ t₃.mem i = VW s₀ i := fun i hi h1 => by
    show t₃.mem.readW (at' (SA s₀) (Layout.oVar 4 i)) 32 = _
    rw [readW_off f₃ (fun r hr => by
      rw [List.mem_singleton.mp hr]
      exact Offset.disjoint _ (by rw [oVar4, oVar4]; omega_using [h1]) (by rw [oVar4]; omega_using [hi])
        (by rw [oVar4]; omega_using []))]
    exact Mem.readW_congr fun j hj => by
      simp only [Nat.reduceDiv] at hj
      rw [add_add]
      exact hp.P0_scr hs (by rw [oVar4, show Layout.oSigTmp = 32160 from rfl]; omega_using [hi, hj])
  have v1 : vr s₀ t₃.mem 1 = BitVec.ofNat 32 (Z0 s₀ + 0) := by
    show t₃.mem.readW (at' (SA s₀) (Layout.oVar 4 1)) 32 = _
    rw [u₃.mem, ← scr_addr hfit (o := Layout.oVar 4 1) (by decide), Mem.readW_writeW_self32, u₂.gpr, u₁.mem,
      hc.arg hp hn32 hs (i := 2) (by decide), Nat.add_zero]
    simp only [Z0, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  refine ⟨hc.next (by rw [hreg _ (by decide) (by decide)]) (by rw [hreg _ (by decide) (by decide)])
      (by rw [u₃.rd, u₂.rd, u₁.rd]) (by rw [u₃.wr, u₂.wr, u₁.wr]) f₃
      (fun r hr => by
        rw [List.mem_singleton.mp hr]; exact sub_f4 (by rw [oVar4]; omega_using []) (by rw [oVar4]; omega_using [])),
    ?_, ⟨?_, ?_, ?_, hvar 7 (by decide) (by decide), hvar 8 (by decide) (by decide), v1⟩, ?_, ?_⟩
  · rw [u₃.gpr, u₂.other _ (by decide), u₁.gpr, hc.arg hp hn32 hs (i := 1) (by decide), cnt, Nat.sub_zero, ← hp.cnt]
    simp only [Cn, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · rw [hvar 0 (by decide) (by decide)]; simp only [Nat.pow_zero, Nat.div_one, V, varAt, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · rw [hvar 5 (by decide) (by decide)]; simp only [Nat.pow_zero, Nat.div_one, V, varAt, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · rw [hvar 6 (by decide) (by decide)]; simp only [Nat.pow_zero, Nat.div_one, V, varAt, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · refine NodesAt.frame (m := (P0 s₀).mem) hp ?_ (by simp only [cnt, Nat.sub_zero]; rw [hp.cnt]; omega_using [])
      f₃ (fun r hr => by
        rw [List.mem_singleton.mp hr]; exact Offset.disjoint _ (by rw [oVar4]; omega_using []) (by decide) (by decide))
    intro base _ i _ hi
    have hi' : i < Cn s₀ := by simp only [cnt, Nat.sub_zero] at hi; rw [hp.cnt]; exact hi
    have hle : (i + 1) * p.n ≤ (Cn s₀ + 8) * p.n := Nat.mul_le_mul_right _ (by omega_using [hi'])
    rw [Nat.add_mul, Nat.one_mul] at hle
    rw [up, upNodes, nodesAt, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi',
      Option.map_some, Option.getD_some]
    refine bytesAt_congr fun j hj => ?_
    rw [hno, add_add, at'_add]
    exact hp.P0_scr hs (by rw [show Layout.oSigTmp = 32160 from rfl]; omega_using [hle, hno₂, hj])
  · refine AuthAt.frame (m := (P0 s₀).mem) hp (Nat.zero_le _) ?_ f₃ (fun r hr => by
      rw [List.mem_singleton.mp hr]
      exact (hp.scr_disj hs (by rw [oVar4, show Layout.oSigTmp = 32160 from rfl]; omega_using [])).1.symm)
    refine ⟨fun _ _ _ _ _ _ r hr => absurd hr (Nat.not_lt_zero _), fun r _ hr => ?_⟩
    have hl : (r + 1) * p.n ≤ heightsOf s₀ * p.n := Nat.mul_le_mul_right _ hr
    rw [Nat.add_mul, Nat.one_mul] at hl
    rw [orig]
    refine bytesAt_congr fun j hj => ?_
    rw [add_add]
    exact hp.P0_auth hs (by omega_using [hl, hj])

/-- The body of the leaf. -/
theorem body_piece {L : Layout} (hL : L.n = p.n) (hn : p.n = 16 ∨ p.n = 32) (hf : FamOk p) {stk4 : Nat}
    (hst : stk4 + 36 ≤ stack) {t4name : String} {t4 : Prog isa}
    (hv : Verified X86.target t4 (thash4Contract (famOf p) p.n stk4)) (hsp : NoSp t4) (hsu : stackUse t4 ≤ stk4) :
    Piece (Pre p stack) (Pub p stack) (fun s₀ s => s = P0 s₀)
      (fun s₀ s => LeafEnd s₀ (Wr p stack s₀) s ∧ HI p stack (heightsOf s₀) s₀ s)
      (.seq (.block levelsInit) (.loop (heightBody L t4name t4) .ne)) := by
  have hs : 16 ≤ stack := by omega_using [hst]
  refine Piece.split heightsOf (fun s₀ s₀' _ _ hpub => pub_h hpub) fun H => ?_
  rcases Nat.eq_zero_or_pos H with rfl | hH
  · exact Piece.of_false fun s₀ ⟨hp, h⟩ => by have := hp.h1; omega_using [this, h]
  · refine (Piece.seq (init_piece hn hs) (heights_piece hL hn hf hst hv hsp hsu hH)).mono (fun _ _ _ h => h)
      fun s₀ s ⟨_, hH'⟩ hi => ⟨⟨hi.core.fr, by rw [hi.core.esp, Proof.MlKem.X86.P0_esp],
        by rw [hi.core.rd, pushed_rd], hi.core.wr⟩, by rw [hH']; exact hi⟩

/-- `Env` through a change of memory that keeps the table and the lanes'
`PK.seed` and `a16`. -/
theorem env_congr (hn32 : p.n ≤ 32) {m m' : Mem} {S : Addr} {pk a : List Byte} (h : Env p m S pk a)
    (hk : ∀ q, 1600 ≤ q → q < 10480 → m' (at' S q) = m (at' S q)) : Env p m' S pk a := by
  have hb : ∀ o l, 1600 ≤ o → o + l ≤ 10480 → bytesAt m' (at' S o) l = bytesAt m (at' S o) l := fun o l h₁ h₂ =>
    bytesAt_congr fun i hi => by rw [add_add]; exact hk _ (by omega_using [h₁]) (by omega_using [h₂, hi])
  have hLA : ∀ k, Layout.laneA k = 3296 + 128 * k := fun _ => rfl
  have hLB : ∀ k, Layout.laneB k = 3808 + 2208 * k := fun _ => rfl
  refine ⟨(famOf p).tab_congr h.rc fun q h₁ h₂ => hk q h₁ (by omega_using [h₂]), fun k hk' => ?_, fun k hk' => ?_,
    fun k hk' => ?_, fun k hk' => ?_⟩
  · rw [hb _ _ (by rw [hLA]; omega_using []) (by rw [hLA]; omega_using [hk', hn32])]; exact h.seedA k hk'
  · rw [hb _ _ (by rw [hLB]; omega_using []) (by rw [hLB]; omega_using [hk', hn32])]; exact h.seedB k hk'
  · rw [hb _ _ (by rw [hLA]; omega_using []) (by rw [hLA]; omega_using [hk', hn32])]; exact h.adrsA k hk'
  · rw [hb _ _ (by rw [hLB]; omega_using []) (by rw [hLB]; omega_using [hk', hn32])]; exact h.adrsB k hk'

/-- The contract's postcondition, from the last height's invariant and the leaf's frame. -/
theorem post_of {s₀ : State} (hp : Pre p stack s₀) (hn32 : p.n ≤ 32) (hs : 16 ≤ stack) {s s' : State}
    (hi : HI p stack (heightsOf s₀) s₀ s) (fr : Frame [frameR s₀] s.mem s'.mem) :
    (levelsContract p stack).post s₀ s' := by
  have keepS : ∀ q, q + 1 ≤ Layout.oSigTmp → s'.mem (at' (SA s₀) q) = s.mem (at' (SA s₀) q) := fun q hq =>
    byte_off fr (fun r hr => by rw [List.mem_singleton.mp hr]; exact (hp.scr_disj hs hq).2.2)
  have hAF : (frameR s₀).Disjoint ⟨AU s₀, heightsOf s₀ * p.n⟩ := hp.regs.stk_out.sub_left (hp.frame_sub hs)
  have hl : (AU s₀).toNat + heightsOf s₀ * p.n ≤ 2 ^ 32 := hp.regs.out_fit
  obtain ⟨hno, hno₁, hno₂⟩ := hp.no
  intro pkSeed a16 hE
  obtain ⟨rfl, rfl⟩ := Pre.env_eq hE
  dsimp only
  intro base cap idx h6 h5 h0
  refine ⟨env_congr hn32 (hi.core.env hp hn32 hs) fun q _ h₂ =>
      keepS q (by rw [show Layout.oSigTmp = 32160 from rfl]; omega_using [h₂]), ?_, fun r hr => ?_, ?_⟩
  · have e := hi.nodes base h6 0 (Nat.le_refl _) (by simp only [cnt]; exact Nat.two_pow_pos _)
    rw [Nat.zero_mul, show ND s₀ + BitVec.ofNat 64 0 = ND s₀ from BitVec.add_zero _] at e
    refine (bytesAt_congr fun i hi' => ?_).trans e
    rw [show (arg s₀ 0).setWidth 64 = ND s₀ from rfl, hno, at'_add]
    have : p.n ≤ (Cn s₀ + 8) * p.n := Nat.le_mul_of_pos_left _ (by omega_using [])
    exact keepS _ (by rw [show Layout.oSigTmp = 32160 from rfl]; omega_using [hi', this, hno₂])
  · have hle : (r + 1) * p.n ≤ heightsOf s₀ * p.n := Nat.mul_le_mul_right _ hr
    rw [Nat.add_mul, Nat.one_mul] at hle
    refine (bytesAt_congr fun j hj => ?_).trans (hi.auth.1 cap idx base h6 h5 h0 r hr)
    exact fr.bytes (R := ⟨AU s₀ + BitVec.ofNat 64 (r * p.n), p.n⟩)
      (fun x hx => by rw [List.mem_singleton.mp hx]; exact (hAF.sub_right (Offset.sub_base _ hle)).symm)
      (show p.n ≤ 2 ^ 64 by omega_using [hn32]) hj
  · have f0 : Frame [below (s₀.gpr .esp) 16] s₀.mem (P0 s₀).mem :=
      pushed_frame (rs := Impl.MlKem.X86.saveRegs) (by decide) (by
        simp only [Impl.MlKem.X86.saveRegs, List.length_cons, List.length_nil]; exact hp.sp16 hs)
    have hbig : Region.Sub (below (s₀.gpr .esp) 16) (below (s₀.gpr .esp) stack) := below_sub hs hp.regs.sp
    refine (f0.sub fun r hr => ⟨below (s₀.gpr .esp) stack, by simp, by rw [List.mem_singleton.mp hr]; exact hbig⟩).trans
      ((hi.core.fr.sub fun r hr => ?_).trans (fr.sub fun r hr => ⟨below (s₀.gpr .esp) stack, by simp,
        by rw [List.mem_singleton.mp hr]; exact hbig⟩))
    simp only [Wr, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hr | rfl | rfl
    · exact ⟨r, List.mem_append_left _ hr, fun _ h => h⟩
    · exact ⟨_, by simp, fun _ h => h⟩
    · exact ⟨_, by simp, hp.below1 hs⟩

/-! ## The leaf -/

/-- A block of `levels`' code keeps `esp`: each of its instructions, by its shape. -/
local macro "nosp_tac" : tactic => `(tactic| (
  intro i hi
  simp only [VG.instrs, scanInit, scanBody, toPath, halve, halveVar, nextHeight, levelLanes, levelOut, nodeLane,
    Impl.SlhDsa.X86.mulN, Impl.SlhDsa.X86.setFieldM, Impl.SlhDsa.X86.setFieldR, Impl.SlhDsa.X86.copyWords,
    List.mem_append, List.mem_cons, List.mem_map, List.mem_flatMap, List.mem_range, List.not_mem_nil,
    or_false] at hi
  repeat' first
    | refine Or.elim hi (fun hi => ?_) (fun hi => ?_)
    | refine Exists.elim hi (fun _ hi => ?_)
    | refine And.elim (fun _ hi => ?_) hi
  all_goals (subst hi; rfl)))

/-- The body of the leaf writes `esp` only through frames and calls. -/
theorem body_nosp (L : Layout) {t4name : String} {t4 : Prog isa} (hsp : NoSp t4) :
    NoSp (.seq (.block levelsInit) (.loop (heightBody L t4name t4) .ne)) := by
  unfold heightBody levelBody
  refine NoSp.seq (by unfold levelsInit; nosp_tac) (NoSp.loop (NoSp.seq (by nosp_tac) (NoSp.seq (NoSp.loop (by nosp_tac))
    (NoSp.seq (by nosp_tac) (NoSp.seq (NoSp.loop (NoSp.seq (by nosp_tac)
      (NoSp.seq (thashCall_nosp _ _ _ hsp) (by nosp_tac)))) (by nosp_tac))))))

theorem levels_nosp (L : Layout) {t4name : String} {t4 : Prog isa} (hsp : NoSp t4) :
    NoSp (levels L t4name t4) :=
  NoSp.leaf (body_nosp L hsp)

local macro "fp_tac" : tactic => `(tactic| (refine noFp_of_instrs ?_; nosp_tac))

/-- The body of the leaf writes `ebp` only if `thash4` does. -/
theorem body_fp (L : Layout) {t4name : String} {t4 : Prog isa} (hsp : noFp t4 = true) :
    noFp (.seq (.block levelsInit) (.loop (heightBody L t4name t4) .ne)) = true := by
  unfold heightBody levelBody
  refine noFp_seq (by unfold levelsInit; fp_tac) (noFp_loop (noFp_seq (by fp_tac) (noFp_seq (noFp_loop (by fp_tac))
    (noFp_seq (by fp_tac) (noFp_seq (noFp_loop (noFp_seq (by fp_tac)
      (noFp_seq (thashCall_fp _ _ _ hsp) (by fp_tac)))) (by fp_tac))))))

theorem levels_fp (L : Layout) {t4name : String} {t4 : Prog isa} (hsp : noFp t4 = true) :
    noFp (levels L t4name t4) = true :=
  Fp.leaf (body_fp L hsp)

/-- The stack `levels` uses: its frame (16), `thash4`'s argument frames
(4 and 12) and return address (4), and `thash4`'s. -/
theorem levels_stackUse (L : Layout) (t4name : String) (t4 : Prog isa) :
    stackUse (levels L t4name t4) = stackUse t4 + 36 := by
  simp only [levels, Impl.MlKem.X86.leaf, heightBody, levelBody, Impl.SlhDsa.X86.thashCall, Impl.MlKem.X86.callWith,
    stackUse, frameBytes, Impl.MlKem.X86.saveRegs, List.length_cons, List.length_nil, Nat.zero_max, Nat.max_zero,
    Nat.zero_add, Nat.add_assoc]

/-- The leaf's frame is apart from the stack below it. -/
theorem Pre.frame_below1 {s₀ : State} (hp : Pre p stack s₀) (hs : 16 ≤ stack) :
    (frameR s₀).Disjoint (below (E1 s₀) (stack - 16)) := by
  have h16 := hp.sp16 hs
  have hsp := hp.regs.sp
  have hx : stack - 16 ≤ (E0 s₀ - BitVec.ofNat 32 16).toNat := by rw [sub_toNat h16]; simp only [E0] at hsp ⊢; omega_using [hsp]
  have e1 : E1 s₀ = E0 s₀ - BitVec.ofNat 32 16 := rfl
  simp only [frameR, below, e1]
  rw [Taint.sub_setWidth (e := E0 s₀ - BitVec.ofNat 32 16) (m := stack - 16) hx]
  exact Offset.base_disjoint_below _ (by omega_using [hsp])

/-- The return address is apart from the stack below the leaf's frame. -/
theorem Pre.ret_below1 {s₀ : State} (hp : Pre p stack s₀) (hs : 16 ≤ stack) :
    (Proof.MlKem.X86.retR s₀).Disjoint (below (E1 s₀) (stack - 16)) := by
  have h16 := hp.sp16 hs
  have hsp := hp.regs.sp
  have hx : stack - 16 ≤ (E0 s₀ - BitVec.ofNat 32 16).toNat := by rw [sub_toNat h16]; simp only [E0] at hsp ⊢; omega_using [hsp]
  have e1 : E1 s₀ = E0 s₀ - BitVec.ofNat 32 16 := rfl
  simp only [Proof.MlKem.X86.retR, below, e1]
  rw [Taint.sub_setWidth (e := E0 s₀ - BitVec.ofNat 32 16) (m := stack - 16) hx,
    Taint.sub_setWidth (e := E0 s₀) (m := 16) h16]
  have h := Offset.disjoint_below ((E0 s₀).setWidth 64 - BitVec.ofNat 64 16) (n := stack - 16) (d := 16) (k := 4)
    (by omega_using [hsp])
  rw [BitVec.sub_add_cancel] at h
  exact h

/-- `levels`, from its entry: the calling convention and the postcondition. -/
theorem levels_piece {L : Layout} (hL : L.n = p.n) (hn : p.n = 16 ∨ p.n = 32) (hf : FamOk p) {stk4 : Nat}
    (hst : stk4 + 36 ≤ stack) {t4name : String} {t4 : Prog isa}
    (hv : Verified X86.target t4 (thash4Contract (famOf p) p.n stk4)) (hsp : NoSp t4)
    (hfp : noFp t4 = true) (hsu : stackUse t4 ≤ stk4) :
    Piece (Pre p stack) (Pub p stack) (fun s₀ s => s = s₀)
      (fun s₀ s' => abiPreserved s₀ s' ∧ (levelsContract p stack).post s₀ s') (levels L t4name t4) := by
  have hs : 16 ≤ stack := by omega_using [hst]
  have hn32 : p.n ≤ 32 := by omega_using [hn]
  refine (Piece.leaf (fun s₀ => Wr p stack s₀) (body_nosp _ hsp) (body_fp _ hfp)
    (fun s₀ hp => ⟨hp.sp16 hs, by have := hp.regs.sp'; simp only [E0]; omega_using [this]⟩)
    (fun s₀ hp r hr => ⟨hp.wr_disj hn32 ((hp.regs.stk_scr.sub_left (hp.frame_sub hs)).sub_right (sigTmp_sub _))
        (hp.regs.stk_out.sub_left (hp.frame_sub hs)) (hp.frame_below1 hs) r hr,
      hp.wr_disj hn32 (hp.regs.ret_scr.sub_right (sigTmp_sub _)) hp.regs.ret_out (hp.ret_below1 hs) r hr⟩)
    (fun s₀ s₀' _ _ hpub => hpub.2.1)
    (body_piece hL hn hf hst hv hsp hsu)).mono (fun _ _ _ h => h)
    fun s₀ s' hp ⟨abi, _, _, s, hi, fr, _⟩ => ⟨abi, post_of hp hn32 hs hi fr⟩

end

/-! ## A state satisfying the precondition -/

/-- The witness's memory: zero but for the arguments `nodes = 0x10000 + oN`,
`count = 2`, `z₀ = 0` and `auth = 0x20000`. -/
def lmem : Mem := fun a =>
  bif Nat.beq a.toNat 0x80000004 then 0x60 else bif Nat.beq a.toNat 0x80000005 then 0x31 else
  bif Nat.beq a.toNat 0x80000006 then 0x01 else bif Nat.beq a.toNat 0x80000008 then 0x02 else
  bif Nat.beq a.toNat 0x80000012 then 0x02 else 0

/-- `levels(0x10000 + oN, 2, 0, 0x20000)` with `scratch` at `0x10000` and `esp` at `2^31`, and the table
of `thash4` over `lmem`. -/
def lsat (p : Params) : State where
  gpr r := match r with
    | .esp => 0x80000000 | .ebx => 0x10000 | _ => 0
  cf := none
  zf := none
  sf := none
  of := none
  mem := withTab (BitVec.ofNat 64 0x10000) lmem
  rd := [⟨0x80000004, 16⟩]
  wr := [⟨0x10000, 65536⟩, ⟨0x20000, 1 * p.n⟩]

theorem larg0 : (withTab (BitVec.ofNat 64 0x10000) lmem).readW (BitVec.setWidth 64 ((0x80000000 : BitVec 32) + BitVec.ofNat 32 (4 + 4 * 0))) 32 =
    0x13160 := by decide
theorem larg1 : (withTab (BitVec.ofNat 64 0x10000) lmem).readW (BitVec.setWidth 64 ((0x80000000 : BitVec 32) + BitVec.ofNat 32 (4 + 4 * 1))) 32 = 2 := by
  decide
theorem larg2 : (withTab (BitVec.ofNat 64 0x10000) lmem).readW (BitVec.setWidth 64 ((0x80000000 : BitVec 32) + BitVec.ofNat 32 (4 + 4 * 2))) 32 = 0 := by
  decide
theorem larg3 : (withTab (BitVec.ofNat 64 0x10000) lmem).readW (BitVec.setWidth 64 ((0x80000000 : BitVec 32) + BitVec.ofNat 32 (4 + 4 * 3))) 32 =
    0x20000 := by decide
theorem laddr0 : BitVec.setWidth 64 ((0x80000000 : BitVec 32) + BitVec.ofNat 32 (4 + 4 * 0)) = 0x80000004 := by
  decide
theorem lvar0 : ((withTab (BitVec.ofNat 64 0x10000) lmem).readW (at' (BitVec.ofNat 64 0x10000) (Layout.oVar 4 0)) 32).toNat =
    0 := by decide
theorem lvar5 : ((withTab (BitVec.ofNat 64 0x10000) lmem).readW (at' (BitVec.ofNat 64 0x10000) (Layout.oVar 4 5)) 32).toNat =
    0 := by decide

theorem lsat_zero (p : Params) {o l : Nat} (h₀ : 1632 ≤ o) (h : o + l ≤ 65536) :
    bytesAt (lsat p).mem (at' (BitVec.ofNat 64 0x10000) o) l = List.replicate l 0 :=
  (bytesAt_withTab _ lmem (.inr h₀) (by omega_arith)).trans <| Proof.MlKem.bytesAt_eq (by simp) fun i hi => by
    rw [List.getElem_replicate]
    have e : (BitVec.ofNat 64 0x10000 + BitVec.ofNat 64 o + BitVec.ofNat 64 i).toNat = 0x10000 + o + i := by
      rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat, BitVec.ofNat_add_ofNat, BitVec.toNat_ofNat]; omega_arith
    have ne : ∀ c : Nat, 0x80000000 ≤ c → Nat.beq (0x10000 + o + i) c = false := fun c hc =>
      Bool.eq_false_iff.mpr fun e => by have := Nat.eq_of_beq_eq_true e; omega_arith
    show lmem _ = 0
    simp only [lmem, e, ne _ (by decide : 0x80000000 ≤ 0x80000004), ne _ (by decide : 0x80000000 ≤ 0x80000005),
      ne _ (by decide : 0x80000000 ≤ 0x80000006), ne _ (by decide : 0x80000000 ≤ 0x80000008),
      ne _ (by decide : 0x80000000 ≤ 0x80000012), Bool.cond_false]

set_option linter.unusedSimpArgs false in
theorem lsat_pre {p : Params} (hn : p.n = 16 ∨ p.n = 32) (hf : Proof.SlhDsa.Fam7 p) {stack : Nat} (hs : stack ≤ 2 ^ 30) :
    (levelsContract p stack).pre (lsat p) := by
  obtain a0 : arg (lsat p) 0 = 0x13160 := larg0
  obtain a1 : arg (lsat p) 1 = 2 := larg1
  obtain a2 : arg (lsat p) 2 = 0 := larg2
  obtain a3 : arg (lsat p) 3 = 0x20000 := larg3
  obtain e0 : argAddr (lsat p) 0 = 0x80000004 := laddr0
  obtain esp : (lsat p).gpr .esp = 0x80000000 := rfl
  obtain ebx : (lsat p).gpr .ebx = 0x10000 := rfl
  obtain h1 : heightsOf (lsat p) = 1 := by simp only [heightsOf, a1]; decide
  have hn32 : p.n ≤ 32 := by omega_arith
  have hS : (BitVec.setWidth 64 (0x10000 : BitVec 32)) = BitVec.ofNat 64 0x10000 := by decide
  have hG : (BitVec.setWidth 64 (0x20000 : BitVec 32)) = BitVec.ofNat 64 0x20000 := by decide
  have hB : ((0x80000000 : BitVec 32) - BitVec.ofNat 32 stack).setWidth 64 = BitVec.ofNat 64 (0x80000000 - stack) := by
    rw [Taint.sub_setWidth (by rw [show (0x80000000 : BitVec 32).toNat = 0x80000000 from rfl]; omega_arith)]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      show (BitVec.setWidth 64 (0x80000000 : BitVec 32)).toNat = 0x80000000 from rfl]
    omega_arith
  have dj : ∀ {a b la lb : Nat}, a + la ≤ b → b + lb < 2 ^ 64 →
      Region.Disjoint ⟨BitVec.ofNat 64 a, la⟩ ⟨BitVec.ofNat 64 b, lb⟩ := fun {a b la lb} h₁ h₂ =>
    Offset.disjoint_of_le (by
        show (BitVec.ofNat 64 a).toNat + la ≤ (BitVec.ofNat 64 b).toNat
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega_arith)
      (by show (BitVec.ofNat 64 b).toNat + lb ≤ 2 ^ 64; rw [BitVec.toNat_ofNat]; omega_arith)
  have tn : ∀ a : Nat, a < 2 ^ 64 → (BitVec.ofNat 64 a).toNat = a := fun a h => by rw [BitVec.toNat_ofNat]; omega_arith
  have hN : BitVec.setWidth 64 (0x13160 : BitVec 32) = at' (BitVec.setWidth 64 (0x10000 : BitVec 32)) Layout.oN := by
    decide
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil,
    ?_, ?_, ?_, ?_, fun _ h => absurd h List.not_mem_nil, ?_, ?_, fun _ h => absurd h List.not_mem_nil, ?_⟩,
    ⟨List.replicate p.n 0, List.replicate 16 0, ?_, fun k hk => ?_, fun k hk => ?_, fun k hk => ?_, fun k hk => ?_⟩,
    .inl ?_, ?_, ?_, ?_, ?_, ?_, fun _ => ?_, fun _ => ?_⟩
  all_goals simp only [scrR, scrA, argsR, Proof.SlhDsa.X86.retR, below, varAt, a0, a1, a2, a3, e0, esp, ebx, h1, hS,
    hG, hB, scratchLen]
  · rfl
  · rfl
  · rw [show (2147483648 : BitVec 32).toNat = 2147483648 from rfl]; omega_arith
  · decide
  · decide
  · rw [tn _ (by decide)]; omega_arith
  · exact (dj (a := 0x10000) (b := 0x20000) (by rw [show Layout.oSigTmp = 32160 from rfl]; decide)
      (by omega_arith)).symm
  · exact (dj (a := 0x10000) (b := 0x80000004) (by decide) (by decide)).symm
  · exact (dj (a := 0x20000) (b := 0x80000004) (by omega_arith) (by decide)).symm
  · rw [show BitVec.setWidth 64 (2147483648 : BitVec 32) = BitVec.ofNat 64 2147483648 by decide]
    exact (dj (a := 0x10000) (b := 0x80000000) (by decide) (by decide)).symm
  · rw [show BitVec.setWidth 64 (2147483648 : BitVec 32) = BitVec.ofNat 64 2147483648 by decide]
    exact (dj (a := 0x20000) (b := 0x80000000) (by omega_arith) (by decide)).symm
  · exact (dj (a := 0x10000) (b := 0x80000000 - stack) (by omega_arith) (by omega_arith)).symm
  · exact (dj (a := 0x20000) (b := 0x80000000 - stack) (by omega_arith) (by omega_arith)).symm
  · exact dj (a := 0x80000000 - stack) (b := 0x80000004) (by omega_arith) (by decide)
  · exact withTab_tab hf _ _
  · exact lsat_zero p (o := Layout.laneA k) (l := p.n)
      (by rw [show Layout.laneA k = 3296 + 128 * k from rfl]; omega_arith)
      (by rw [show Layout.laneA k = 3296 + 128 * k from rfl]; omega_arith)
  · exact lsat_zero p (o := Layout.laneB k) (l := p.n)
      (by rw [show Layout.laneB k = 3808 + 2208 * k from rfl]; omega_arith)
      (by rw [show Layout.laneB k = 3808 + 2208 * k from rfl]; omega_arith)
  · exact lsat_zero p (o := Layout.laneA k + p.n) (l := 16)
      (by rw [show Layout.laneA k = 3296 + 128 * k from rfl]; omega_arith)
      (by rw [show Layout.laneA k = 3296 + 128 * k from rfl]; omega_arith)
  · exact lsat_zero p (o := Layout.laneB k + p.n) (l := 16)
      (by rw [show Layout.laneB k = 3808 + 2208 * k from rfl]; omega_arith)
      (by rw [show Layout.laneB k = 3808 + 2208 * k from rfl]; omega_arith)
  · exact hN
  · decide
  · decide
  · decide
  · exact (lvar0 ▸ (by decide : 0 < 2 ^ 31))
  · rw [show BitVec.toNat (2 : BitVec 32) = 2 from rfl]; exact (lvar5 ▸ (by decide : 0 + 2 ≤ 2 ^ 31))
  · rw [show BitVec.toNat (2 : BitVec 32) = 2 from rfl, show Layout.nodeSlots = 520 from rfl]; omega_arith
  · rw [show BitVec.toNat (2 : BitVec 32) = 2 from rfl]; omega_arith

/-! ## `Verified` -/

section Final
variable {p : Params} (hn : p.n = 16 ∨ p.n = 32) (hf : Proof.SlhDsa.Fam7 p) {stk4 stack : Nat}
  {t4name : String} {t4 : Prog isa}

include hn hf in
/-- `levels` of a SHAKE parameter set or SLH-DSA-SHA2-128s with `n` 16 or 32 meets `levelsContract`
with any stack of at least `stk4 + 36` bytes (and at most `2^30`), for any
`thash4` verified against `thash4Contract` with the stack `stk4`. -/
theorem levels_verified (hst : stk4 + 36 ≤ stack) (hs30 : stack ≤ 2 ^ 30)
    (hv : Verified X86.target t4 (thash4Contract (famOf p) p.n stk4)) (hsp : NoSp t4) (hfp : noFp t4 = true)
    (hsu : stackUse t4 ≤ stk4) :
    Verified X86.target (levels (Impl.SlhDsa.X86.Shake.layout p) t4name t4) (levelsContract p stack) :=
  Piece.verified (levels_piece rfl hn (FamOk.of_fam7 hf) hst hv hsp hfp hsu) ⟨lsat p, lsat_pre hn hf hs30⟩

/-- `levels` writes `esp` only by frames and calls. -/
theorem levelsShake_nosp (hsp : NoSp t4) : NoSp (levels (Impl.SlhDsa.X86.Shake.layout p) t4name t4) :=
  levels_nosp _ hsp

theorem levelsShake_fp (hsp : noFp t4 = true) : noFp (levels (Impl.SlhDsa.X86.Shake.layout p) t4name t4) = true :=
  levels_fp _ hsp

/-- The stack `levels`' frames and calls use. -/
theorem levelsShake_stackUse (hsu : stackUse t4 ≤ stk4) :
    stackUse (levels (Impl.SlhDsa.X86.Shake.layout p) t4name t4) ≤ stk4 + 36 := by
  rw [levels_stackUse]; omega_arith

end Final

end VG.Proof.SlhDsa.X86.Levels
