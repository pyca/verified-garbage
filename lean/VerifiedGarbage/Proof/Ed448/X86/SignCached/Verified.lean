module

public import VerifiedGarbage.Impl.Ed448.X86.SignCached
public import VerifiedGarbage.Proof.Ed448.X86.BaseLocal
public import VerifiedGarbage.Proof.Ed448.X86.Callee
public import VerifiedGarbage.Proof.Ed448.X86.ScalarLit
public import VerifiedGarbage.Proof.Ed448.X86.ScalarMain
public import VerifiedGarbage.Proof.Ed448.X86.ScalarVerified
public import VerifiedGarbage.Proof.Ed448.X86.Shake.CT
public import VerifiedGarbage.Proof.Ed448.X86.Shake.Tbl
public import VerifiedGarbage.Proof.Ed448.X86.SignCached.Hash
public import VerifiedGarbage.Proof.Ed448.X86.SignCached.Layout
import VerifiedGarbage.Proof.Ed25519.X86.Whole.BlocksCT
import VerifiedGarbage.Proof.Ed25519.X86.Whole.HashPre
import VerifiedGarbage.Proof.Ed25519.X86.Whole.Wipe
import VerifiedGarbage.Proof.Ed448.ScalarWords
import VerifiedGarbage.Proof.Ed448.Signing
import VerifiedGarbage.Proof.Ed448.X86.ScalarMulAdd
import VerifiedGarbage.Proof.Ed448.X86.Shake.Prune
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.X86.CallWith
import VerifiedGarbage.Proof.Framework.X86.Lit
import VerifiedGarbage.Proof.Framework.X86.Mmx
import VerifiedGarbage.Proof.Framework.X86.RegUpd
import VerifiedGarbage.Proof.Framework.X86.Sse
import VerifiedGarbage.Proof.Framework.X86.SseTaint
import VerifiedGarbage.Proof.Framework.X86.Syms
import VerifiedGarbage.Proof.Sha256.Stream
import VerifiedGarbage.Proof.Sha3.X86.Stream.Absorb
import VerifiedGarbage.Proof.Sha512.Spec
import VerifiedGarbage.Proof.Sha512.X86.Stream.Init
import VerifiedGarbage.Proof.X25519.X86.Basic
import VerifiedGarbage.Proof.X448.Bytes
import VerifiedGarbage.Proof.X448.X86.Columns
import VerifiedGarbage.Proof.X448.X86.Copy
import VerifiedGarbage.Proof.X448.X86.FnVerified
import VerifiedGarbage.Proof.X448.X86.Frame
import VerifiedGarbage.Proof.X448.X86.Freeze
import VerifiedGarbage.Proof.X448.X86.Ops
import VerifiedGarbage.Proof.X448.X86.Restore
import VerifiedGarbage.Proof.X448.X86.Select
import VerifiedGarbage.Proof.X448.X86.Small
import VerifiedGarbage.Proof.X448.X86.Step
meta import VerifiedGarbage.Impl.Ed448.X86.SignCached
meta import VerifiedGarbage.Proof.Ed25519.X86.Whole.Wipe
meta import VerifiedGarbage.Proof.Ed448.X86.BaseLocal
meta import VerifiedGarbage.Proof.Ed448.X86.Callee
meta import VerifiedGarbage.Proof.Ed448.X86.ScalarVerified
meta import VerifiedGarbage.Proof.Ed448.X86.Shake.CT
meta import VerifiedGarbage.Proof.Ed448.X86.Shake.Tbl
meta import VerifiedGarbage.Proof.Ed448.X86.SignCached.Layout
meta import VerifiedGarbage.Proof.Framework.KernelRfl
meta import VerifiedGarbage.Proof.Framework.Offset

/-!
# Ed448 signing with a cached key on x86 (32-bit): the scalar calls

Each call's arguments set up in the outgoing slots (`…Slots`, `…_setup`),
its contract's precondition from them (`…_pre`, `…_ready`), and what it
leaves (`…_call`), for `r` (`vg_ed448_scalar_reduce` into the second half of
`out`), `R` (`base`, into the first half), `k` (`vg_ed448_scalar_reduce`
into the frame at `K`) and `S` (`vg_ed448_scalar_mul_add` over `r`).
-/

@[expose] public section

namespace VG.Proof.Ed448.X86.SignCached

open VG VG.X86 VG.Impl.Ed448.X86.SignCached
open VG.Impl.Ed25519.X86.Whole (Value)
open VG.Impl.Ed448.X86.Shake (callWith)
open VG.Proof.Ed448.X86.Shake
open VG.Impl.Ed448.X86 (combSym)
open VG.Proof.Ed25519.X86 (Whole.slots Whole.Within Whole.FR Whole.call_ok Whole.CallReady)

variable {s t u : State} {g : Reg → BitVec 32} {m : Mem}

theorem reduce_nosp : NoSp Impl.Ed448.X86.scalarReduce := NoSp.of_all (by lit_decide)
theorem reduce_stack : stackUse Impl.Ed448.X86.scalarReduce ≤ 20 := by lit_decide
theorem mulAdd_nosp : NoSp Impl.Ed448.X86.scalarMulAdd := NoSp.of_all (by lit_decide)
theorem mulAdd_stack : stackUse Impl.Ed448.X86.scalarMulAdd ≤ 20 := by lit_decide

section
variable (h : Facts s)
include h

theorem out_lo : (Lo (base s)).Disjoint (OUT s) := ((kit h).ko _ (out_in s)).sub_left (lo_sub _)
theorem out1_lo : (Lo (base s)).Disjoint (OUT1 s) := (out_lo h).sub_right (out1_within s).sub
theorem out2_lo : (Lo (base s)).Disjoint (OUT2 s) := (out_lo h).sub_right (out2_within s).sub
theorem out1_scr : (OUT1 s).Disjoint (SCR (arg s 7)) := h.oc.sub_left (out1_within s).sub
theorem out2_scr : (OUT2 s).Disjoint (SCR (arg s 7)) := h.oc.sub_left (out2_within s).sub

theorem out2_fit : (arg s 0 + BitVec.ofNat 32 57).toNat + 57 ≤ 2 ^ 32 := by
  have := h.out
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 57) (by omega_using []),
    Nat.mod_eq_of_lt (by omega_using [this])]
  omega_using [this]

omit h in
theorem ab_eq (hu : GCtx s g m u) : ∀ rd wr, argAddr (u.callEntry.withRegions rd wr) 0 = (base s).setWidth 64 :=
  VG.Proof.Ed25519.X86.Whole.arg_base hu.esp

/-! ## `r` -/

structure RSlots (s u : State) : Prop where
  a0 : Whole.slots (base s) u 0 = arg s 0 + BitVec.ofNat 32 57
  a1 : Whole.slots (base s) u 1 = base s + BitVec.ofNat 32 HASH
  a2 : Whole.slots (base s) u 2 = arg s 7

theorem r_setup (hc : GCtx s g m t) (ha : Shake.Args (base s) 8 (arg s) m) :
    WP isa (.block reduceRArgs) t fun u => GCtx s g m u ∧ Frame [⟨(base s).setWidth 64, 24⟩] t.mem u.mem ∧
      RSlots s u := by
  unfold reduceRArgs
  refine WP.mono ((kit h).setup_ok hc ha (vs := [.caller 0 57, .frame HASH, .caller SC 0]) (by decide)
    (by simp only [List.forall_mem_cons]; exact ⟨show 0 < 8 by decide, trivial, show 7 < 8 by decide,
      fun _ h => nomatch h⟩)) fun u ⟨hu, hm, hs, _⟩ => ⟨hu, hm, ?_⟩
  have a0 := hs 0 (by decide)
  have a1 := hs 1 (by decide)
  have a2 := hs 2 (by decide)
  simp only [argVal_frame, argVal_caller, List.getElem_cons_zero, List.getElem_cons_succ, BitVec.add_zero]
    at a0 a1 a2
  exact ⟨a0, a1, a2⟩

theorem r_pre (hu : GCtx s g m u) (hs : RSlots s u) :
    Proof.Ed448.X86.scalarReduceLocal.pre (u.callEntry.withRegions
      [fr (base s) HASH 114, ⟨(base s).setWidth 64, 12⟩] [OUT2 s, SCR (arg s 7)]) := by
  have hk := kit h
  have fh := hk.fr_addr (d := HASH) (by decide)
  have hb := hk.below
  have hf := hk.frame
  have e4 := hk.esp4
  simp only [Proof.Ed448.X86.scalarReduceLocal, State.withRegions_rd, State.withRegions_wr, arg_withRegions,
    State.withRegions_gpr, State.callEntry_esp, hu.esp, hk.slot_arg hu (j := 0) (by decide) hs.a0,
    hk.slot_arg hu (j := 1) (by decide) hs.a1, hk.slot_arg hu (j := 2) (by decide) hs.a2, ab_eq hu, fh,
    out2_addr h]
  exact ⟨trivial, trivial, out2_scr h, hk.fr_scr (by decide), Kit.args_disj (by decide) (out2_lo h),
    Kit.args_disj (by decide) hk.lo_scr, hk.ret_disj (out2_lo h), hk.ret_disj hk.lo_scr, out2_fit h,
    hk.fr_fit (by decide), h.scratch, by omega_using [hf, e4]⟩

omit h in
theorem r_covers (s : State) :
    Covers ([fr (base s) HASH 114, ⟨(base s).setWidth 64, 12⟩] ++ [OUT2 s, SCR (arg s 7)])
      (scRd s ++ Whole.FR (base s) :: scWr s) := by
  refine covers_of fun r hr => ?_
  simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact .inl (frame_within _ (by decide))
  · exact .inl (args_within _ (by decide))
  · exact .inr ⟨_, List.mem_append_right _ (out_in s), out2_within s⟩
  · exact .inr ⟨_, List.mem_append_right _ (scr_in s), whole _⟩

omit h in
theorem r_writes (s : State) : ∀ r ∈ [OUT2 s, SCR (arg s 7)],
    Whole.Within r (Whole.FR (base s)) ∨ ∃ R ∈ scWr s, Whole.Within r R := by
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact .inr ⟨_, out_in s, out2_within s⟩
  · exact .inr ⟨_, scr_in s, whole _⟩

def r_ready (hu : GCtx s g m u) (hs : RSlots s u) :
    Whole.CallReady Proof.Ed448.X86.scalarReduceLocal (base s) (scRd s) (scWr s) u :=
  ⟨_, _, r_pre h hu hs, r_covers s, r_writes s⟩

/-- A call's frame, into a list of the regions it may write and `Lo E`. -/
theorem call_frame3 {a b : Region} {m₁ m₂ : Mem} (hf : Frame ([a, b] ++ [VG.X86.below (base s) 24]) m₁ m₂) :
    Frame [a, b, Lo (base s)] m₁ m₂ := by
  refine Frame.sub hf fun r hr => ?_
  simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact ⟨r, List.mem_cons_self, fun _ h => h⟩
  · exact ⟨r, List.mem_cons_of_mem _ List.mem_cons_self, fun _ h => h⟩
  · exact ⟨Lo (base s), by simp, below_lo (kit h).below⟩

theorem r_call (hu : GCtx s g m u) (hs : RSlots s u) :
    WP isa (.call "vg_ed448_scalar_reduce" Impl.Ed448.X86.scalarReduce) u fun v => GCtx s g m v ∧
      Frame [OUT2 s, SCR (arg s 7), Lo (base s)] u.mem v.mem ∧
      Spec.Ed448.bytesAt v.mem ((arg s 0).setWidth 64 + BitVec.ofNat 64 57) 57 =
        Spec.Ed448.scalarReduce (Spec.Ed448.bytesAt u.mem ((base s).setWidth 64 + BitVec.ofNat 64 HASH) 114) := by
  have hk := kit h
  have fh := hk.fr_addr (d := HASH) (by decide)
  refine Whole.call_ok hu hk.below (fun s h => Proof.Ed448.X86.scalarReduce_ok s h) reduce_nosp reduce_stack
    (r_pre h hu hs) (r_covers s) (r_writes s) fun v hv hf _ ⟨s₂, hm₂, _, hpost⟩ => ⟨hv, call_frame3 h hf, ?_⟩
  simp only [Proof.Ed448.X86.scalarReduceLocal, State.withRegions_mem, arg_withRegions, hm₂,
    hk.slot_arg hu (j := 0) (by decide) hs.a0, hk.slot_arg hu (j := 1) (by decide) hs.a1, fh, out2_addr h] at hpost
  rw [hpost, hk.entry_bytes hu (D := fr (base s) HASH 114) (lo_fr _ (by decide) (by decide))
    (by show 114 ≤ 2 ^ 64; decide)]

/-! ## `R` -/

structure BSlots (s u : State) : Prop where
  a0 : Whole.slots (base s) u 0 = arg s 0
  a1 : Whole.slots (base s) u 1 = arg s 0 + BitVec.ofNat 32 57
  a2 : Whole.slots (base s) u 2 = arg s 7

theorem b_setup (hc : GCtx s g m t) (ha : Shake.Args (base s) 8 (arg s) m) :
    WP isa (.block baseArgs) t fun u => GCtx s g m u ∧ Frame [⟨(base s).setWidth 64, 24⟩] t.mem u.mem ∧
      BSlots s u := by
  unfold baseArgs
  refine WP.mono ((kit h).setup_ok hc ha (vs := [.caller 0 0, .caller 0 57, .caller SC 0]) (by decide)
    (by simp only [List.forall_mem_cons]; exact ⟨show 0 < 8 by decide, show 0 < 8 by decide,
      show 7 < 8 by decide, fun _ h => nomatch h⟩)) fun u ⟨hu, hm, hs, _⟩ => ⟨hu, hm, ?_⟩
  have a0 := hs 0 (by decide)
  have a1 := hs 1 (by decide)
  have a2 := hs 2 (by decide)
  simp only [argVal_caller, List.getElem_cons_zero, List.getElem_cons_succ, BitVec.add_zero] at a0 a1 a2
  exact ⟨a0, a1, a2⟩

theorem b_pre (hu : GCtx s g m u) (hs : BSlots s u) (hy : u.syms combSym = s.syms combSym)
    (ht : TblIn (s.syms combSym) (scRd s) u.mem) :
    scalarBaseLocal.pre (u.callEntry.withRegions [OUT2 s, ⟨(base s).setWidth 64, 12⟩, TblR ((s.syms combSym).setWidth 64)]
      [OUT1 s, SCR (arg s 7)]) := by
  have hk := kit h
  have hb := hk.below
  have hf := hk.frame
  have e4 := hk.esp4
  have held := ht.held hk hu hy (rd := [OUT2 s, ⟨(base s).setWidth 64, 12⟩, TblR ((s.syms combSym).setWidth 64)])
    (wr := [OUT1 s, SCR (arg s 7)]) (ht.away hk (out := OUT1 s) (sc := SCR (arg s 7))
      ⟨_, out_in s, (out1_within s).sub⟩ (scr_in s))
  have hy' : ∀ rd wr, (u.callEntry.withRegions rd wr).syms combSym = s.syms combSym := fun _ _ => hy
  simp only [scalarBaseLocal, State.withRegions_rd, State.withRegions_wr, arg_withRegions, hy',
    State.withRegions_gpr, State.callEntry_esp, hu.esp, hk.slot_arg hu (j := 0) (by decide) hs.a0,
    hk.slot_arg hu (j := 1) (by decide) hs.a1, hk.slot_arg hu (j := 2) (by decide) hs.a2, ab_eq hu,
    out2_addr h]
  exact ⟨trivial, trivial, out1_scr h, out2_scr h, Kit.args_disj (by decide) (out1_lo h),
    Kit.args_disj (by decide) hk.lo_scr, hk.ret_disj (out1_lo h), hk.ret_disj hk.lo_scr,
    by have := h.out; omega_using [this], out2_fit h, h.scratch, by omega_using [hf, e4], hk.callee_room, (hk.callee_stk _ (out_in s)).sub_right (out1_within s).sub,
    hk.callee_stk _ (scr_in s), held⟩

omit h in
theorem b_covers (s : State) :
    Covers ([OUT2 s, ⟨(base s).setWidth 64, 12⟩, TblR ((s.syms combSym).setWidth 64)] ++ [OUT1 s, SCR (arg s 7)]) (scRd s ++ Whole.FR (base s) :: scWr s) := by
  refine covers_of fun r hr => ?_
  simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · exact .inr ⟨_, List.mem_append_right _ (out_in s), out2_within s⟩
  · exact .inl (args_within _ (by decide))
  · exact .inr ⟨_, List.mem_append_left _ (tbl_in s), whole _⟩
  · exact .inr ⟨_, List.mem_append_right _ (out_in s), out1_within s⟩
  · exact .inr ⟨_, List.mem_append_right _ (scr_in s), whole _⟩

omit h in
theorem b_writes (s : State) : ∀ r ∈ [OUT1 s, SCR (arg s 7)],
    Whole.Within r (Whole.FR (base s)) ∨ ∃ R ∈ scWr s, Whole.Within r R := by
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact .inr ⟨_, out_in s, out1_within s⟩
  · exact .inr ⟨_, scr_in s, whole _⟩

def b_ready (hu : GCtx s g m u) (hs : BSlots s u) (hy : u.syms combSym = s.syms combSym)
    (ht : TblIn (s.syms combSym) (scRd s) u.mem) :
    Whole.CallReady scalarBaseLocal (base s) (scRd s) (scWr s) u :=
  ⟨_, _, b_pre h hu hs hy ht, b_covers s, b_writes s⟩

theorem b_call {base' : Prog isa} (hB : CalleeOk scalarBaseLocal base') (hu : GCtx s g m u) (hs : BSlots s u)
    (hy : u.syms combSym = s.syms combSym) (ht : TblIn (s.syms combSym) (scRd s) u.mem) :
    WP isa (.call "vg_ed448_scalar_base" base') u fun v => GCtx s g m v ∧
      Frame [OUT1 s, SCR (arg s 7), Lo (base s)] u.mem v.mem ∧
      Spec.Ed448.bytesAt v.mem ((arg s 0).setWidth 64) 57 =
        Spec.Ed448.scalarBase (Spec.Ed448.bytesAt u.mem ((arg s 0).setWidth 64 + BitVec.ofNat 64 57) 57) := by
  have hk := kit h
  refine Whole.call_ok hu hk.below hB.ok hB.nosp hB.stack (b_pre h hu hs hy ht) (b_covers s) (b_writes s)
    fun v hv hf _ ⟨s₂, hm₂, _, hpost⟩ => ⟨hv, call_frame3 h hf, ?_⟩
  simp only [scalarBaseLocal, State.withRegions_mem, arg_withRegions, hm₂,
    hk.slot_arg hu (j := 0) (by decide) hs.a0, hk.slot_arg hu (j := 1) (by decide) hs.a1, out2_addr h] at hpost
  rw [hpost, hk.entry_bytes hu (D := OUT2 s) (out2_lo h) (by show 57 ≤ 2 ^ 64; decide)]

/-! ## `k` -/

structure KSlots (s u : State) : Prop where
  a0 : Whole.slots (base s) u 0 = base s + BitVec.ofNat 32 K
  a1 : Whole.slots (base s) u 1 = base s + BitVec.ofNat 32 HASH
  a2 : Whole.slots (base s) u 2 = arg s 7

theorem k_setup (hc : GCtx s g m t) (ha : Shake.Args (base s) 8 (arg s) m) :
    WP isa (.block reduceKArgs) t fun u => GCtx s g m u ∧ Frame [⟨(base s).setWidth 64, 24⟩] t.mem u.mem ∧
      KSlots s u := by
  unfold reduceKArgs
  refine WP.mono ((kit h).setup_ok hc ha (vs := [.frame K, .frame HASH, .caller SC 0]) (by decide)
    (by simp only [List.forall_mem_cons]; exact ⟨trivial, trivial, show 7 < 8 by decide,
      fun _ h => nomatch h⟩)) fun u ⟨hu, hm, hs, _⟩ => ⟨hu, hm, ?_⟩
  have a0 := hs 0 (by decide)
  have a1 := hs 1 (by decide)
  have a2 := hs 2 (by decide)
  simp only [argVal_frame, argVal_caller, List.getElem_cons_zero, List.getElem_cons_succ, BitVec.add_zero]
    at a0 a1 a2
  exact ⟨a0, a1, a2⟩

theorem k_pre (hu : GCtx s g m u) (hs : KSlots s u) :
    Proof.Ed448.X86.scalarReduceLocal.pre (u.callEntry.withRegions
      [fr (base s) HASH 114, ⟨(base s).setWidth 64, 12⟩] [fr (base s) K 57, SCR (arg s 7)]) := by
  have hk := kit h
  have fk := hk.fr_addr (d := K) (by decide)
  have fh := hk.fr_addr (d := HASH) (by decide)
  have hb := hk.below
  have hf := hk.frame
  have e4 := hk.esp4
  simp only [Proof.Ed448.X86.scalarReduceLocal, State.withRegions_rd, State.withRegions_wr, arg_withRegions,
    State.withRegions_gpr, State.callEntry_esp, hu.esp, hk.slot_arg hu (j := 0) (by decide) hs.a0,
    hk.slot_arg hu (j := 1) (by decide) hs.a1, hk.slot_arg hu (j := 2) (by decide) hs.a2, ab_eq hu, fk, fh]
  exact ⟨trivial, trivial, hk.fr_scr (by decide), hk.fr_scr (by decide),
    Offset.base_disjoint _ (by decide) (by decide), Kit.args_disj (by decide) hk.lo_scr,
    hk.ret_disj (lo_fr _ (by decide) (by decide)), hk.ret_disj hk.lo_scr, hk.fr_fit (by decide),
    hk.fr_fit (by decide), h.scratch, by omega_using [hf, e4]⟩

omit h in
theorem k_covers (s : State) :
    Covers ([fr (base s) HASH 114, ⟨(base s).setWidth 64, 12⟩] ++ [fr (base s) K 57, SCR (arg s 7)])
      (scRd s ++ Whole.FR (base s) :: scWr s) := by
  refine covers_of fun r hr => ?_
  simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact .inl (frame_within _ (by decide))
  · exact .inl (args_within _ (by decide))
  · exact .inl (frame_within _ (by decide))
  · exact .inr ⟨_, List.mem_append_right _ (scr_in s), whole _⟩

omit h in
theorem k_writes (s : State) : ∀ r ∈ [fr (base s) K 57, SCR (arg s 7)],
    Whole.Within r (Whole.FR (base s)) ∨ ∃ R ∈ scWr s, Whole.Within r R := by
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact .inl (frame_within _ (by decide))
  · exact .inr ⟨_, scr_in s, whole _⟩

def k_ready (hu : GCtx s g m u) (hs : KSlots s u) :
    Whole.CallReady Proof.Ed448.X86.scalarReduceLocal (base s) (scRd s) (scWr s) u :=
  ⟨_, _, k_pre h hu hs, k_covers s, k_writes s⟩

theorem k_call (hu : GCtx s g m u) (hs : KSlots s u) :
    WP isa (.call "vg_ed448_scalar_reduce" Impl.Ed448.X86.scalarReduce) u fun v => GCtx s g m v ∧
      Frame [fr (base s) K 57, SCR (arg s 7), Lo (base s)] u.mem v.mem ∧
      Spec.Ed448.bytesAt v.mem ((base s).setWidth 64 + BitVec.ofNat 64 K) 57 =
        Spec.Ed448.scalarReduce (Spec.Ed448.bytesAt u.mem ((base s).setWidth 64 + BitVec.ofNat 64 HASH) 114) := by
  have hk := kit h
  have fk := hk.fr_addr (d := K) (by decide)
  have fh := hk.fr_addr (d := HASH) (by decide)
  refine Whole.call_ok hu hk.below (fun s h => Proof.Ed448.X86.scalarReduce_ok s h) reduce_nosp reduce_stack
    (k_pre h hu hs) (k_covers s) (k_writes s) fun v hv hf _ ⟨s₂, hm₂, _, hpost⟩ => ⟨hv, call_frame3 h hf, ?_⟩
  simp only [Proof.Ed448.X86.scalarReduceLocal, State.withRegions_mem, arg_withRegions, hm₂,
    hk.slot_arg hu (j := 0) (by decide) hs.a0, hk.slot_arg hu (j := 1) (by decide) hs.a1, fk, fh] at hpost
  rw [hpost, hk.entry_bytes hu (D := fr (base s) HASH 114) (lo_fr _ (by decide) (by decide))
    (by show 114 ≤ 2 ^ 64; decide)]

/-! ## `S` -/

structure MSlots (s u : State) : Prop where
  a0 : Whole.slots (base s) u 0 = arg s 0 + BitVec.ofNat 32 57
  a1 : Whole.slots (base s) u 1 = arg s 0 + BitVec.ofNat 32 57
  a2 : Whole.slots (base s) u 2 = base s + BitVec.ofNat 32 K
  a3 : Whole.slots (base s) u 3 = base s + BitVec.ofNat 32 S
  a4 : Whole.slots (base s) u 4 = arg s 7

theorem m_setup (hc : GCtx s g m t) (ha : Shake.Args (base s) 8 (arg s) m) :
    WP isa (.block mulAddArgs) t fun u => GCtx s g m u ∧ Frame [⟨(base s).setWidth 64, 24⟩] t.mem u.mem ∧
      MSlots s u := by
  unfold mulAddArgs
  refine WP.mono ((kit h).setup_ok hc ha (vs := [.caller 0 57, .caller 0 57, .frame K, .frame S, .caller SC 0])
    (by decide) (by simp only [List.forall_mem_cons]; exact ⟨show 0 < 8 by decide, show 0 < 8 by decide,
      trivial, trivial, show 7 < 8 by decide, fun _ h => nomatch h⟩)) fun u ⟨hu, hm, hs, _⟩ => ⟨hu, hm, ?_⟩
  have a0 := hs 0 (by decide)
  have a1 := hs 1 (by decide)
  have a2 := hs 2 (by decide)
  have a3 := hs 3 (by decide)
  have a4 := hs 4 (by decide)
  simp only [argVal_frame, argVal_caller, List.getElem_cons_zero, List.getElem_cons_succ, BitVec.add_zero]
    at a0 a1 a2 a3 a4
  exact ⟨a0, a1, a2, a3, a4⟩

theorem m_pre (hu : GCtx s g m u) (hs : MSlots s u) :
    Proof.Ed448.X86.scalarMulAddLocal.pre (u.callEntry.withRegions
      [OUT2 s, fr (base s) K 57, fr (base s) S 57, ⟨(base s).setWidth 64, 20⟩] [OUT2 s, SCR (arg s 7)]) := by
  have hk := kit h
  have fk := hk.fr_addr (d := K) (by decide)
  have fs := hk.fr_addr (d := S) (by decide)
  have hb := hk.below
  have hf := hk.frame
  have e4 := hk.esp4
  simp only [Proof.Ed448.X86.scalarMulAddLocal, State.withRegions_rd, State.withRegions_wr, arg_withRegions,
    State.withRegions_gpr, State.callEntry_esp, hu.esp, hk.slot_arg hu (j := 0) (by decide) hs.a0,
    hk.slot_arg hu (j := 1) (by decide) hs.a1, hk.slot_arg hu (j := 2) (by decide) hs.a2,
    hk.slot_arg hu (j := 3) (by decide) hs.a3, hk.slot_arg hu (j := 4) (by decide) hs.a4, ab_eq hu, fk, fs,
    out2_addr h]
  exact ⟨trivial, trivial, out2_scr h, out2_scr h, hk.fr_scr (by decide), hk.fr_scr (by decide),
    Kit.args_disj (by decide) (out2_lo h), Kit.args_disj (by decide) hk.lo_scr, hk.ret_disj (out2_lo h),
    hk.ret_disj hk.lo_scr, out2_fit h, out2_fit h, hk.fr_fit (by decide), hk.fr_fit (by decide), h.scratch,
    by omega_using [hf, e4]⟩

omit h in
theorem m_covers (s : State) :
    Covers ([OUT2 s, fr (base s) K 57, fr (base s) S 57, ⟨(base s).setWidth 64, 20⟩] ++ [OUT2 s, SCR (arg s 7)])
      (scRd s ++ Whole.FR (base s) :: scWr s) := by
  refine covers_of fun r hr => ?_
  simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · exact .inr ⟨_, List.mem_append_right _ (out_in s), out2_within s⟩
  · exact .inl (frame_within _ (by decide))
  · exact .inl (frame_within _ (by decide))
  · exact .inl (args_within _ (by decide))
  · exact .inr ⟨_, List.mem_append_right _ (out_in s), out2_within s⟩
  · exact .inr ⟨_, List.mem_append_right _ (scr_in s), whole _⟩

def m_ready (hu : GCtx s g m u) (hs : MSlots s u) :
    Whole.CallReady Proof.Ed448.X86.scalarMulAddLocal (base s) (scRd s) (scWr s) u :=
  ⟨_, _, m_pre h hu hs, m_covers s, r_writes s⟩

theorem m_call (hu : GCtx s g m u) (hs : MSlots s u) :
    WP isa (.call "vg_ed448_scalar_mul_add" Impl.Ed448.X86.scalarMulAdd) u fun v => GCtx s g m v ∧
      Frame [OUT2 s, SCR (arg s 7), Lo (base s)] u.mem v.mem ∧
      Spec.Ed448.bytesAt v.mem ((arg s 0).setWidth 64 + BitVec.ofNat 64 57) 57 =
        Spec.Ed448.scalarMulAdd (Spec.Ed448.bytesAt u.mem ((arg s 0).setWidth 64 + BitVec.ofNat 64 57) 57)
          (Spec.Ed448.bytesAt u.mem ((base s).setWidth 64 + BitVec.ofNat 64 K) 57)
          (Spec.Ed448.bytesAt u.mem ((base s).setWidth 64 + BitVec.ofNat 64 S) 57) := by
  have hk := kit h
  have fk := hk.fr_addr (d := K) (by decide)
  have fs := hk.fr_addr (d := S) (by decide)
  refine Whole.call_ok hu hk.below (fun s h => Proof.Ed448.X86.scalarMulAdd_ok s h) mulAdd_nosp mulAdd_stack
    (m_pre h hu hs) (m_covers s) (r_writes s) fun v hv hf _ ⟨s₂, hm₂, _, hpost⟩ => ⟨hv, call_frame3 h hf, ?_⟩
  simp only [Proof.Ed448.X86.scalarMulAddLocal, State.withRegions_mem, arg_withRegions, hm₂,
    hk.slot_arg hu (j := 0) (by decide) hs.a0, hk.slot_arg hu (j := 1) (by decide) hs.a1,
    hk.slot_arg hu (j := 2) (by decide) hs.a2, hk.slot_arg hu (j := 3) (by decide) hs.a3, fk, fs,
    out2_addr h] at hpost
  rw [hpost, hk.entry_bytes hu (D := OUT2 s) (out2_lo h) (by show 57 ≤ 2 ^ 64; decide),
    hk.entry_bytes hu (D := fr (base s) K 57) (lo_fr _ (by decide) (by decide)) (by show 57 ≤ 2 ^ 64; decide),
    hk.entry_bytes hu (D := fr (base s) S 57) (lo_fr _ (by decide) (by decide)) (by show 57 ≤ 2 ^ 64; decide)]

end

end VG.Proof.Ed448.X86.SignCached

end

/-!
# Ed448 signing with a cached key on x86 (32-bit): correctness

The steps of `body` in order (`Impl/Ed448/X86/SignCached.lean`), each with
what it leaves and what it writes; the values the later steps use are
carried past the steps in between (each outside what they write), and the
signature is `Spec.Ed448.sign`'s by `Proof.Ed448.sign_pipeline`.
`signCached_ok`: the whole function, in Ed25519's frame on this target.
-/

@[expose] public section

namespace VG.Proof.Ed448.X86.SignCached

open VG VG.X86 VG.Impl.Ed448.X86.SignCached
open VG.Impl.Ed448.X86.Shake (callWith hdrAt pruneAt)
open VG.Proof.Ed448.X86.Shake
open VG.Impl.Ed448.X86 (combSym)
open VG.Proof.Ed25519.X86 (Whole.Within Whole.FR Whole.Ctx.zeroWords)

variable {s t : State} {g : Reg → BitVec 32} {m : Mem}

theorem drop57 (m : Mem) (p : Addr) :
    (Spec.Ed448.bytesAt m p 114).drop 57 = Spec.Ed448.bytesAt m (p + BitVec.ofNat 64 57) 57 := by
  obtain e := Proof.X25519.bytesAt_add m p 57 57
  obtain l := Proof.X25519.length_bytesAt m p 57
  rw [Proof.Ed448.bytesAt_eq, Proof.Ed448.bytesAt_eq, show (114 : Nat) = 57 + 57 from rfl, e,
    List.drop_left' l]

theorem split114 (m : Mem) (p : Addr) :
    Spec.Ed448.bytesAt m p 114 = Spec.Ed448.bytesAt m p 57 ++ Spec.Ed448.bytesAt m (p + BitVec.ofNat 64 57) 57 := by
  rw [Proof.Ed448.bytesAt_eq, Proof.Ed448.bytesAt_eq, Proof.Ed448.bytesAt_eq,
    show (114 : Nat) = 57 + 57 from rfl, Proof.X25519.bytesAt_add]

section
variable (h : Facts s)
include h

/-! ## What each step writes, and what it does not -/

theorem dW {D : Region} {d : Nat} (hlo : (Lo (base s)).Disjoint D) (hfr : D.Disjoint (fr (base s) d 114))
    (hscr : D.Disjoint (SCR (arg s 7))) : ∀ r ∈ W s d, D.Disjoint r := by
  intro r hr
  rcases List.mem_cons.mp hr with rfl | hr
  · exact hlo.symm
  rcases List.mem_cons.mp hr with rfl | hr
  · exact hfr
  · exact hscr.sub_right ((kit h).kWr_sub r hr).sub

omit h in
theorem d3 {D a b c : Region} (ha : D.Disjoint a) (hb : D.Disjoint b) (hc : D.Disjoint c) :
    ∀ r ∈ [a, b, c], D.Disjoint r := by
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  exacts [ha, hb, hc]

omit h in
theorem d1 {D a : Region} (ha : D.Disjoint a) : ∀ r ∈ [a], D.Disjoint r := by
  intro r hr
  rw [List.mem_singleton.mp hr]; exact ha

theorem fr_out {d : Nat} (hd : d + 57 ≤ 256) : (fr (base s) d 57).Disjoint (OUT s) :=
  ((kit h).ko _ (out_in s)).sub_left (frame_sub_stk _ hd)

theorem fr_out1 {d : Nat} (hd : d + 57 ≤ 256) : (fr (base s) d 57).Disjoint (OUT1 s) :=
  (fr_out h hd).sub_right (out1_within s).sub

theorem fr_out2 {d : Nat} (hd : d + 57 ≤ 256) : (fr (base s) d 57).Disjoint (OUT2 s) :=
  (fr_out h hd).sub_right (out2_within s).sub

theorem out_fr {d l : Nat} (hd : d + l ≤ 256) : (OUT s).Disjoint (fr (base s) d l) :=
  (((kit h).ko _ (out_in s)).sub_left (frame_sub_stk _ hd)).symm

/-! ## The scalar steps -/

theorem r_step (hc : GCtx s g m t) (ha : Shake.Args (base s) 8 (arg s) m) :
    WP isa (callWith reduceRArgs "vg_ed448_scalar_reduce" Impl.Ed448.X86.scalarReduce) t fun u => GCtx s g m u ∧
      Frame [OUT2 s, SCR (arg s 7), Lo (base s)] t.mem u.mem ∧
      Spec.Ed448.bytesAt u.mem ((arg s 0).setWidth 64 + BitVec.ofNat 64 57) 57 =
        Spec.Ed448.scalarReduce (Spec.Ed448.bytesAt t.mem ((base s).setWidth 64 + BitVec.ofNat 64 HASH) 114) := by
  refine WP.seq (WP.mono (r_setup h hc ha) fun u ⟨hu, hm, hs⟩ => ?_)
  refine WP.mono (r_call h hu hs) fun v ⟨hv, hf, ho⟩ => ⟨hv, ?_, ?_⟩
  · refine (hm.sub fun r hr => ⟨Lo (base s), by simp, ?_⟩).trans hf
    rw [List.mem_singleton.mp hr]; exact args_lo _ (by decide)
  · rw [ho, frame_bytes hm (D := fr (base s) HASH 114) (d1 (Offset.disjoint_base _ (by decide) (by decide)))
      (by show 114 ≤ 2 ^ 64; decide)]

theorem b_step {base' : Prog isa} (hB : CalleeOk scalarBaseLocal base') (hc : GCtx s g m t)
    (ha : Shake.Args (base s) 8 (arg s) m) (hy : t.syms combSym = s.syms combSym)
    (ht : TblIn (s.syms combSym) (scRd s) m) :
    WP isa (callWith baseArgs "vg_ed448_scalar_base" base') t fun u => GCtx s g m u ∧
      Frame [OUT1 s, SCR (arg s 7), Lo (base s)] t.mem u.mem ∧
      Spec.Ed448.bytesAt u.mem ((arg s 0).setWidth 64) 57 =
        Spec.Ed448.scalarBase (Spec.Ed448.bytesAt t.mem ((arg s 0).setWidth 64 + BitVec.ofNat 64 57) 57) := by
  refine WP.seq (WP.mono_syms (b_setup h hc ha) fun u ⟨hu, hm, hs⟩ yu => ?_)
  refine WP.mono (b_call h hB hu hs ((congrFun yu _).trans hy) (ht.keep (kit h) hu)) fun v ⟨hv, hf, ho⟩ => ⟨hv, ?_, ?_⟩
  · refine (hm.sub fun r hr => ⟨Lo (base s), by simp, ?_⟩).trans hf
    rw [List.mem_singleton.mp hr]; exact args_lo _ (by decide)
  · rw [ho, frame_bytes hm (D := OUT2 s) (d1 ((out2_lo h).sub_left (args_lo _ (by decide))).symm)
      (by show 57 ≤ 2 ^ 64; decide)]

theorem k_step (hc : GCtx s g m t) (ha : Shake.Args (base s) 8 (arg s) m) :
    WP isa (callWith reduceKArgs "vg_ed448_scalar_reduce" Impl.Ed448.X86.scalarReduce) t fun u => GCtx s g m u ∧
      Frame [fr (base s) K 57, SCR (arg s 7), Lo (base s)] t.mem u.mem ∧
      Spec.Ed448.bytesAt u.mem ((base s).setWidth 64 + BitVec.ofNat 64 K) 57 =
        Spec.Ed448.scalarReduce (Spec.Ed448.bytesAt t.mem ((base s).setWidth 64 + BitVec.ofNat 64 HASH) 114) := by
  refine WP.seq (WP.mono (k_setup h hc ha) fun u ⟨hu, hm, hs⟩ => ?_)
  refine WP.mono (k_call h hu hs) fun v ⟨hv, hf, ho⟩ => ⟨hv, ?_, ?_⟩
  · refine (hm.sub fun r hr => ⟨Lo (base s), by simp, ?_⟩).trans hf
    rw [List.mem_singleton.mp hr]; exact args_lo _ (by decide)
  · rw [ho, frame_bytes hm (D := fr (base s) HASH 114) (d1 (Offset.disjoint_base _ (by decide) (by decide)))
      (by show 114 ≤ 2 ^ 64; decide)]

theorem m_step (hc : GCtx s g m t) (ha : Shake.Args (base s) 8 (arg s) m) :
    WP isa (callWith mulAddArgs "vg_ed448_scalar_mul_add" Impl.Ed448.X86.scalarMulAdd) t fun u => GCtx s g m u ∧
      Frame [OUT2 s, SCR (arg s 7), Lo (base s)] t.mem u.mem ∧
      Spec.Ed448.bytesAt u.mem ((arg s 0).setWidth 64 + BitVec.ofNat 64 57) 57 =
        Spec.Ed448.scalarMulAdd (Spec.Ed448.bytesAt t.mem ((arg s 0).setWidth 64 + BitVec.ofNat 64 57) 57)
          (Spec.Ed448.bytesAt t.mem ((base s).setWidth 64 + BitVec.ofNat 64 K) 57)
          (Spec.Ed448.bytesAt t.mem ((base s).setWidth 64 + BitVec.ofNat 64 S) 57) := by
  refine WP.seq (WP.mono (m_setup h hc ha) fun u ⟨hu, hm, hs⟩ => ?_)
  refine WP.mono (m_call h hu hs) fun v ⟨hv, hf, ho⟩ => ⟨hv, ?_, ?_⟩
  · refine (hm.sub fun r hr => ⟨Lo (base s), by simp, ?_⟩).trans hf
    rw [List.mem_singleton.mp hr]; exact args_lo _ (by decide)
  · rw [ho, frame_bytes hm (D := OUT2 s) (d1 ((out2_lo h).sub_left (args_lo _ (by decide))).symm)
      (by show 57 ≤ 2 ^ 64; decide),
      frame_bytes hm (D := fr (base s) K 57) (d1 (Offset.disjoint_base _ (by decide) (by decide)))
      (by show 57 ≤ 2 ^ 64; decide),
      frame_bytes hm (D := fr (base s) S 57) (d1 (Offset.disjoint_base _ (by decide) (by decide)))
      (by show 57 ≤ 2 ^ 64; decide)]

/-! ## The body -/

theorem body_ok {base' : Prog isa} (hB : CalleeOk scalarBaseLocal base') (hc : GCtx s g m t)
    (ha : Shake.Args (base s) 8 (arg s) m) (hy : t.syms combSym = s.syms combSym)
    (ht : TblIn (s.syms combSym) (scRd s) m)
    (hkey : Spec.Ed448.bytesAt m ((arg s 2).setWidth 64) 57 =
      Spec.Ed448.publicKey (Spec.Ed448.bytesAt m ((arg s 1).setWidth 64) 57)) :
    WP isa (body base') t fun u => GCtx s g m u ∧
      Spec.Ed448.bytesAt u.mem ((arg s 0).setWidth 64) 114 = Spec.Ed448.sign
        (Spec.Ed448.bytesAt m ((arg s 1).setWidth 64) 57)
        (Spec.Ed448.bytesAt m ((arg s 3).setWidth 64) (arg s 4).toNat)
        (Spec.Ed448.bytesAt m ((arg s 5).setWidth 64) (arg s 6).toNat) := by
  obtain hk := kit h
  obtain hcl : (arg s 4).toNat < 256 := by have := h.ctxlen; omega_using [this]
  -- Disjointness of the values carried.
  obtain lS := lo_fr (base s) (d := S) (l := 57) (by decide) (by decide)
  obtain lK := lo_fr (base s) (d := K) (l := 57) (by decide) (by decide)
  obtain sS : (fr (base s) S 57).Disjoint (SCR (arg s 7)) := hk.fr_scr (by decide)
  obtain sK : (fr (base s) K 57).Disjoint (SCR (arg s 7)) := hk.fr_scr (by decide)
  obtain o1W : ∀ {d : Nat}, d + 114 ≤ 256 → ∀ r ∈ W s d, (OUT1 s).Disjoint r := fun hd =>
    dW h (out1_lo h) ((out_fr h hd).sub_left (out1_within s).sub) (out1_scr h)
  obtain o2W : ∀ {d : Nat}, d + 114 ≤ 256 → ∀ r ∈ W s d, (OUT2 s).Disjoint r := fun hd =>
    dW h (out2_lo h) ((out_fr h hd).sub_left (out2_within s).sub) (out2_scr h)
  obtain n57 : (57 : Nat) ≤ 2 ^ 64 := by decide
  unfold body
  -- `SHAKE256(seed, 114)` at `S`.
  refine WP.seq (WP.mono_syms (seed_ok h hc ha) fun t1 ⟨hc1, _, hs1⟩ y1 => ?_)
  have hs1' : Spec.Ed448.bytesAt t1.mem ((base s).setWidth 64 + BitVec.ofNat 64 S) 114 =
      Spec.Sha3.shake256 (Spec.Ed448.bytesAt m ((arg s 1).setWidth 64) 57) 114 := hs1
  -- `s`, pruned in place; the prefix at `K`.
  refine WP.seq (WP.mono_syms (hk.prune_ok hc1 (q := S) (by decide)) fun t2 ⟨hc2, hf2, hp2, _⟩ y2 => ?_)
  rw [hs1'] at hp2
  obtain pf2 : Spec.Ed448.bytesAt t2.mem ((base s).setWidth 64 + BitVec.ofNat 64 K) 57 =
      (Spec.Sha3.shake256 (Spec.Ed448.bytesAt m ((arg s 1).setWidth 64) 57) 114).drop 57 := by
    rw [frame_bytes hf2 (D := fr (base s) K 57) (d1 (Offset.disjoint _ (by decide) (by decide) (by decide))) n57,
      ← hs1', drop57, Offset.add_add]
    rfl
  -- The header.
  refine WP.seq (WP.mono_syms (hk.hdr_ok hc2 ha (j := 4) (off := HASH) (by decide) hcl (by decide))
    fun t3 ⟨hc3, hf3, hh3, _⟩ y3 => ?_)
  obtain sp3 := (frame_bytes hf3 (D := fr (base s) S 57) (d1 (Offset.disjoint _ (by decide) (by decide) (by decide)))
    n57)
  obtain pf3 := (frame_bytes hf3 (D := fr (base s) K 57) (d1 (Offset.disjoint _ (by decide) (by decide) (by decide)))
    n57).trans pf2
  -- The nonce's hash at `HASH`.
  refine WP.seq (WP.mono_syms (nonce_ok h hc3 ha hh3 pf3) fun t4 ⟨hc4, hf4, hn4⟩ y4 => ?_)
  obtain sp4 := (frame_bytes hf4 (D := fr (base s) S 57)
    (dW h lS (Offset.disjoint _ (by decide) (by decide) (by decide)) sS) n57).trans sp3
  -- `r` into the second half of `out`.
  refine WP.seq (WP.mono_syms (r_step h hc4 ha) fun t5 ⟨hc5, hf5, hr5⟩ y5 => ?_)
  obtain sp5 := (frame_bytes hf5 (D := fr (base s) S 57) (d3 (fr_out2 h (by decide)) sS lS.symm) n57).trans sp4
  -- `R` into the first half.
  refine WP.seq (WP.mono (b_step h hB hc5 ha
    ((congrFun (y5.trans (y4.trans (y3.trans (y2.trans y1)))) _).trans hy) ht) fun t6 ⟨hc6, hf6, hR6⟩ => ?_)
  obtain sp6 := (frame_bytes hf6 (D := fr (base s) S 57) (d3 (fr_out1 h (by decide)) sS lS.symm) n57).trans sp5
  obtain r6 := (frame_bytes hf6 (D := OUT2 s) (d3 (out12 s).symm (out2_scr h) (out2_lo h).symm) n57).trans hr5
  -- The header again.
  refine WP.seq (WP.mono (hk.hdr_ok hc6 ha (j := 4) (off := HASH) (by decide) hcl (by decide))
    fun t7 ⟨hc7, hf7, hh7, _⟩ => ?_)
  obtain sp7 := (frame_bytes hf7 (D := fr (base s) S 57) (d1 (Offset.disjoint _ (by decide) (by decide) (by decide)))
    n57).trans sp6
  obtain r7 := (frame_bytes hf7 (D := OUT2 s) (d1 ((out_fr h (by decide)).sub_left (out2_within s).sub)) n57).trans r6
  obtain R7 := (frame_bytes hf7 (D := OUT1 s) (d1 ((out_fr h (by decide)).sub_left (out1_within s).sub)) n57).trans hR6
  -- The challenge's hash at `HASH`.
  refine WP.seq (WP.mono (chal_ok h hc7 ha hh7 R7) fun t8 ⟨hc8, hf8, hn8⟩ => ?_)
  obtain sp8 := (frame_bytes hf8 (D := fr (base s) S 57)
    (dW h lS (Offset.disjoint _ (by decide) (by decide) (by decide)) sS) n57).trans sp7
  obtain r8 := (frame_bytes hf8 (D := OUT2 s) (o2W (by decide)) n57).trans r7
  obtain R8 := (frame_bytes hf8 (D := OUT1 s) (o1W (by decide)) n57).trans R7
  -- `k` at `K`.
  refine WP.seq (WP.mono (k_step h hc8 ha) fun t9 ⟨hc9, hf9, hk9⟩ => ?_)
  obtain sp9 := (frame_bytes hf9 (D := fr (base s) S 57)
    (d3 (Offset.disjoint _ (by decide) (by decide) (by decide)) sS lS.symm) n57).trans sp8
  obtain r9 := (frame_bytes hf9 (D := OUT2 s) (d3 (fr_out2 h (by decide)).symm (out2_scr h) (out2_lo h).symm) n57).trans r8
  obtain R9 := (frame_bytes hf9 (D := OUT1 s) (d3 (fr_out1 h (by decide)).symm (out1_scr h) (out1_lo h).symm) n57).trans R8
  -- `S` over `r`.
  refine WP.seq (WP.mono (m_step h hc9 ha) fun t10 ⟨hc10, hf10, hS10⟩ => ?_)
  obtain R10 := (frame_bytes hf10 (D := OUT1 s) (d3 (out12 s) (out1_scr h) (out1_lo h).symm) n57).trans R9
  -- The frame cleared.
  refine WP.mono (Whole.Ctx.zeroWords hc10 (start := 6) (count := 58) hk.frame (by decide)) fun u ⟨hu, hf, _⟩ =>
    ⟨hu, ?_⟩
  obtain keep := frame_bytes hf (D := OUT s) (d1 (out_fr h (d := 4 * 6) (l := 4 * 58) (by decide)))
    (by show 114 ≤ 2 ^ 64; decide)
  rw [keep, split114, R10, hS10, r9, hk9, hr5]
  obtain hn8' : Spec.Ed448.bytesAt t8.mem ((base s).setWidth 64 + BitVec.ofNat 64 HASH) 114 =
      Spec.Ed448.hash (Spec.Ed448.bytesAt m ((arg s 3).setWidth 64) (arg s 4).toNat)
        (Spec.Ed448.scalarBase (Spec.Ed448.scalarReduce (Spec.Ed448.bytesAt t4.mem
            ((base s).setWidth 64 + BitVec.ofNat 64 HASH) 114)) ++
          Spec.Ed448.bytesAt m ((arg s 2).setWidth 64) 57 ++
          Spec.Ed448.bytesAt m ((arg s 5).setWidth 64) (arg s 6).toNat) := by
    rw [show Spec.Ed448.bytesAt t8.mem _ 114 = _ from hn8, ← hr5]
    rfl
  have hn4' : Spec.Ed448.bytesAt t4.mem ((base s).setWidth 64 + BitVec.ofNat 64 HASH) 114 =
      Spec.Ed448.hash (Spec.Ed448.bytesAt m ((arg s 3).setWidth 64) (arg s 4).toNat)
        ((Spec.Sha3.shake256 (Spec.Ed448.bytesAt m ((arg s 1).setWidth 64) 57) 114).drop 57 ++
          Spec.Ed448.bytesAt m ((arg s 5).setWidth 64) (arg s 6).toNat) := hn4
  rw [hn8', hn4', hkey]
  exact Proof.Ed448.sign_pipeline _ _ _ _ _ rfl (by rw [sp9]; exact hp2)

end

theorem body_nosp {base' : Prog isa} (hB : CalleeOk scalarBaseLocal base') : NoSp (body base') := by
  obtain z : NoSp (Impl.Ed448.X86.Shake.zeroState SC) := NoSp.of_all (by decide +kernel)
  obtain hdr : NoSp (.block (hdrAt 4 HASH)) := NoSp.of_all (by decide +kernel)
  obtain pr : NoSp (.block (pruneAt S)) := NoSp.of_all (by decide +kernel)
  obtain pd : NoSp (Impl.Ed448.X86.Shake.pad SC) := pad_nosp' (NoSp.of_all (by decide +kernel))
  obtain sqS : NoSp (Impl.Ed448.X86.Shake.squeeze SC S) := squeeze_nosp' (NoSp.of_all (by decide +kernel))
  obtain sqH : NoSp (Impl.Ed448.X86.Shake.squeeze SC HASH) := squeeze_nosp' (NoSp.of_all (by decide +kernel))
  obtain sh : NoSp seedHash :=
    nosp_seq z (nosp_seq (absorb_nosp' (NoSp.of_all (by decide +kernel))) (nosp_seq pd sqS))
  obtain nh : NoSp nonceHash :=
    nosp_seq z (nosp_seq (absorb_nosp' (NoSp.of_all (by decide +kernel)))
      (nosp_seq (absorb_nosp' (NoSp.of_all (by decide +kernel)))
        (nosp_seq (absorb_nosp' (NoSp.of_all (by decide +kernel)))
          (nosp_seq (absorb_nosp' (NoSp.of_all (by decide +kernel))) (nosp_seq pd sqH)))))
  obtain ch : NoSp chalHash :=
    nosp_seq z (nosp_seq (absorb_nosp' (NoSp.of_all (by decide +kernel)))
      (nosp_seq (absorb_nosp' (NoSp.of_all (by decide +kernel)))
        (nosp_seq (absorb_nosp' (NoSp.of_all (by decide +kernel)))
          (nosp_seq (absorb_nosp' (NoSp.of_all (by decide +kernel)))
            (nosp_seq (absorb_nosp' (NoSp.of_all (by decide +kernel))) (nosp_seq pd sqH))))))
  obtain rr : NoSp (callWith reduceRArgs "vg_ed448_scalar_reduce" Impl.Ed448.X86.scalarReduce) :=
    nosp_seq (NoSp.of_all (by decide +kernel)) reduce_nosp
  obtain bb : NoSp (callWith baseArgs "vg_ed448_scalar_base" base') :=
    nosp_seq (NoSp.of_all (by decide +kernel)) hB.nosp
  obtain rk : NoSp (callWith reduceKArgs "vg_ed448_scalar_reduce" Impl.Ed448.X86.scalarReduce) :=
    nosp_seq (NoSp.of_all (by decide +kernel)) reduce_nosp
  obtain ma : NoSp (callWith mulAddArgs "vg_ed448_scalar_mul_add" Impl.Ed448.X86.scalarMulAdd) :=
    nosp_seq (NoSp.of_all (by decide +kernel)) mulAdd_nosp
  obtain wp : NoSp (.block wipe) := NoSp.of_all (by decide +kernel)
  exact nosp_seq sh (nosp_seq pr (nosp_seq hdr (nosp_seq nh (nosp_seq rr (nosp_seq bb (nosp_seq hdr
    (nosp_seq ch (nosp_seq rk (nosp_seq ma wp)))))))))

theorem signCached_ok {base' : Prog isa} (hB : CalleeOk scalarBaseLocal base') {s : State} (hp : scLocal.pre s) :
    WP isa (code base') s fun t => abiPreserved s t ∧ scLocal.post s t := by
  obtain h := facts hp
  refine WP.frame (rs := List.replicate 64 .eax) (by simp) (by simp) (by decide)
    (by simp only [List.length_replicate]; have := h.below; omega_using [this]) (body_nosp hB)
    (WP.mono (body_ok h hB (push_ctx hp.1 hp.2.1 h.below) (args_val s 8) rfl (tblIn h) h.key) fun u ⟨hu, ho⟩ m v fl =>
      ⟨pop_abi (by decide) h.below hu (ret_out h) fl v, ?_⟩)
  change Spec.Ed448.bytesAt m ((arg s 0).setWidth 64) 114 = _
  refine Eq.trans (List.map_congr_left fun _ hi => fl.bytes (R := OUT s) (fun r hr => by
    rw [List.mem_singleton.mp hr, List.length_replicate]
    exact (h.ko.sub_left (below_sub (by decide) h.below)).symm)
    (by show 114 ≤ 2 ^ 64; decide) (List.mem_range.mp hi)) ?_
  exact ho

end VG.Proof.Ed448.X86.SignCached

end

/-!
# Ed448 signing with a cached key on x86 (32-bit): constant time, and `Verified`

As for the public key: two runs from the same pointers, lengths and `esp`
set up the same arguments for every call, each callee is constant time under
its own contract (the sponge functions', `scalarReduceLocal`,
`scalarMulAddLocal` and `scalarBaseLocal`), and the blocks between the calls
address memory only through `esp` (or `scratch`, the same in both runs).
`signCached_verified`: for any `base` meeting `scalarBaseLocal`
(`CalleeOk`), `code base` meets `Spec.Ed448.signCachedContract X86.abi 280`.
-/

@[expose] public section

namespace VG.Proof.Ed448.X86.SignCached

open VG VG.X86 VG.Impl.Ed448.X86.SignCached
open VG.Impl.Ed448.X86.Shake (callWith hdrAt pruneAt)
open VG.Proof.Ed448.X86.Shake
open VG.Impl.Ed448.X86 (combSym combConsts)
open VG.Proof.Ed25519.X86 (Whole.slots Whole.Ctx.zeroWords)

variable {σ₁ σ₂ : State} {g₁ g₂ : Reg → BitVec 32}

theorem base_eq (hp : scLocal.pub σ₁ σ₂) : base σ₂ = base σ₁ := by
  simp only [base, hp.1]

theorem rd_eq (hp : scLocal.pub σ₁ σ₂) : scRd σ₂ = scRd σ₁ := by
  obtain ⟨e, _, a1, a2, a3, a4, a5, a6, _, y⟩ := hp
  simp only [scRd, SEED, PK, CTX, MSG, argAddr, e, a1, a2, a3, a4, a5, a6, y]

theorem wr_eq (hp : scLocal.pub σ₁ σ₂) : scWr σ₂ = scWr σ₁ := by
  obtain ⟨_, a0, _, _, _, _, _, _, a7, _⟩ := hp
  simp only [scWr, OUT, a0, a7]

theorem args₂ (hp : scLocal.pub σ₁ σ₂) : Shake.Args (base σ₁) 8 (arg σ₁) σ₂.mem := by
  obtain ⟨_, a0, a1, a2, a3, a4, a5, a6, a7, _⟩ := id hp
  intro i hi
  rw [← base_eq hp, args_val σ₂ 8 i hi]
  rcases (by omega_using [hi] : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [a0.symm, a1.symm, a2.symm, a3.symm, a4.symm, a5.symm, a6.symm, a7.symm]

abbrev TwoT₁ (σ₁ σ₂ : State) (g₁ g₂ : Reg → BitVec 32) :=
  TwoT (σ₁.syms combSym) (base σ₁) (scRd σ₁) (scWr σ₁) g₁ g₂ σ₁.mem σ₂.mem

abbrev Two₁ (σ₁ σ₂ : State) (g₁ g₂ : Reg → BitVec 32) :=
  Two (base σ₁) (scRd σ₁) (scWr σ₁) g₁ g₂ σ₁.mem σ₂.mem

section
variable {base' : Prog isa} (hB : CalleeOk scalarBaseLocal base') (h : Facts σ₁) (hp : scLocal.pub σ₁ σ₂)

include h in
/-- Three to five equal slots, from the same values in both runs. -/
theorem eq_args {a b : State} (ea : a.gpr .esp = base σ₁) (eb : b.gpr .esp = base σ₁) {k : Nat} (hk6 : k ≤ 6)
    (hs : ∀ i < k, Whole.slots (base σ₁) a i = Whole.slots (base σ₁) b i) (ar aw br bw : List Region) :
    ∀ i < k, arg (a.callEntry.withRegions ar aw) i = arg (b.callEntry.withRegions br bw) i :=
  (kit h).args_eq ea eb hk6 hs ar aw br bw

include h hp in
theorem seed_ct :
    RelCT isa (Two₁ σ₁ σ₂ g₁ g₂ fun _ => True) seedHash (Two₁ σ₁ σ₂ g₁ g₂ fun _ => True) := by
  have hk := kit h
  have ha := args_val σ₁ 8
  have hb := args₂ hp
  have hsc := scr_at σ₁
  unfold seedHash
  exact RelCT.seq (hk.zero_ct ha hb hsc (by taint_decide))
    (RelCT.seq (hk.first_ct ha hb hsc (src := .caller 1 0) (len := .const 57) (P := arg σ₁ 1) (N := 57)
      (show 1 < 8 by decide) trivial (by rw [argVal_caller, BitVec.add_zero]) rfl
      (.inr ⟨SEED σ₁, List.mem_append_left _ (seed_in σ₁), whole _⟩) (hk.away_input (seed_in σ₁) (whole _))
      h.seed (by taint_decide))
      (RelCT.seq (hk.padStep_ct ha hb hsc (pos := 57 % 136) (by decide) (by taint_decide))
        (hk.sqzStep_ct ha hb hsc (d := S) (by decide) (by decide) (by taint_decide))))

include h hp in
theorem nonce_ct :
    RelCT isa (Two₁ σ₁ σ₂ g₁ g₂ fun _ => True) nonceHash (Two₁ σ₁ σ₂ g₁ g₂ fun _ => True) := by
  have hk := kit h
  have ha := args_val σ₁ 8
  have hb := args₂ hp
  have hsc := scr_at σ₁
  have fa := hk.fr_addr (d := HASH) (by decide)
  have fk := hk.fr_addr (d := K) (by decide)
  unfold nonceHash
  refine RelCT.seq (hk.zero_ct ha hb hsc (by taint_decide)) ?_
  refine RelCT.seq (hk.first_ct ha hb hsc (src := .frame HASH) (len := .const 10)
    (P := base σ₁ + BitVec.ofNat 32 HASH) (N := 10) trivial trivial rfl rfl
    (by rw [fa]; exact .inl (frame_within _ (by decide)))
    (by rw [fa]; exact hk.away_fr (by decide) (by decide)) (hk.fr_fit (by decide)) (by taint_decide)) ?_
  refine RelCT.seq (hk.next_ct ha hb hsc (src := .caller 3 0) (len := .caller 4 0) (P := arg σ₁ 3)
    (N := (arg σ₁ 4).toNat) (show 3 < 8 by decide) (show 4 < 8 by decide)
    (by rw [argVal_caller, BitVec.add_zero]) (by rw [argVal_caller, BitVec.add_zero])
    (.inr ⟨_, List.mem_append_left _ (ctx_in σ₁), whole _⟩) (hk.away_input (ctx_in σ₁) (whole _)) h.ctx
    (Nat.mod_lt _ (by decide)) (by taint_decide)) ?_
  refine RelCT.seq (hk.next_ct ha hb hsc (src := .frame K) (len := .const 57)
    (P := base σ₁ + BitVec.ofNat 32 K) (N := 57) trivial trivial rfl rfl
    (by rw [fk]; exact .inl (frame_within _ (by decide)))
    (by rw [fk]; exact hk.away_fr (by decide) (by decide)) (hk.fr_fit (by decide))
    (Nat.mod_lt _ (by decide)) (by taint_decide)) ?_
  refine RelCT.seq (hk.next_ct ha hb hsc (src := .caller 5 0) (len := .caller 6 0) (P := arg σ₁ 5)
    (N := (arg σ₁ 6).toNat) (show 5 < 8 by decide) (show 6 < 8 by decide)
    (by rw [argVal_caller, BitVec.add_zero]) (by rw [argVal_caller, BitVec.add_zero])
    (.inr ⟨_, List.mem_append_left _ (msg_in σ₁), whole _⟩) (hk.away_input (msg_in σ₁) (whole _)) h.msg
    (Nat.mod_lt _ (by decide)) (by taint_decide)) ?_
  exact RelCT.seq (hk.padStep_ct ha hb hsc (Nat.mod_lt _ (by decide)) (by taint_decide))
    (hk.sqzStep_ct ha hb hsc (d := HASH) (by decide) (by decide) (by taint_decide))

include h hp in
theorem chal_ct :
    RelCT isa (Two₁ σ₁ σ₂ g₁ g₂ fun _ => True) chalHash (Two₁ σ₁ σ₂ g₁ g₂ fun _ => True) := by
  have hk := kit h
  have ha := args_val σ₁ 8
  have hb := args₂ hp
  have hsc := scr_at σ₁
  have fa := hk.fr_addr (d := HASH) (by decide)
  unfold chalHash
  refine RelCT.seq (hk.zero_ct ha hb hsc (by taint_decide)) ?_
  refine RelCT.seq (hk.first_ct ha hb hsc (src := .frame HASH) (len := .const 10)
    (P := base σ₁ + BitVec.ofNat 32 HASH) (N := 10) trivial trivial rfl rfl
    (by rw [fa]; exact .inl (frame_within _ (by decide)))
    (by rw [fa]; exact hk.away_fr (by decide) (by decide)) (hk.fr_fit (by decide)) (by taint_decide)) ?_
  refine RelCT.seq (hk.next_ct ha hb hsc (src := .caller 3 0) (len := .caller 4 0) (P := arg σ₁ 3)
    (N := (arg σ₁ 4).toNat) (show 3 < 8 by decide) (show 4 < 8 by decide)
    (by rw [argVal_caller, BitVec.add_zero]) (by rw [argVal_caller, BitVec.add_zero])
    (.inr ⟨_, List.mem_append_left _ (ctx_in σ₁), whole _⟩) (hk.away_input (ctx_in σ₁) (whole _)) h.ctx
    (Nat.mod_lt _ (by decide)) (by taint_decide)) ?_
  refine RelCT.seq (hk.next_ct ha hb hsc (src := .caller 0 0) (len := .const 57) (P := arg σ₁ 0) (N := 57)
    (show 0 < 8 by decide) trivial (by rw [argVal_caller, BitVec.add_zero]) rfl
    (.inr ⟨_, List.mem_append_right _ (out_in σ₁), out1_within σ₁⟩)
    (hk.away_output (out_in σ₁) h.oc (out1_within σ₁)) (by have := h.out; omega_using [this])
    (Nat.mod_lt _ (by decide)) (by taint_decide)) ?_
  refine RelCT.seq (hk.next_ct ha hb hsc (src := .caller 2 0) (len := .const 57) (P := arg σ₁ 2) (N := 57)
    (show 2 < 8 by decide) trivial (by rw [argVal_caller, BitVec.add_zero]) rfl
    (.inr ⟨_, List.mem_append_left _ (pk_in σ₁), whole _⟩) (hk.away_input (pk_in σ₁) (whole _)) h.pk
    (Nat.mod_lt _ (by decide)) (by taint_decide)) ?_
  refine RelCT.seq (hk.next_ct ha hb hsc (src := .caller 5 0) (len := .caller 6 0) (P := arg σ₁ 5)
    (N := (arg σ₁ 6).toNat) (show 5 < 8 by decide) (show 6 < 8 by decide)
    (by rw [argVal_caller, BitVec.add_zero]) (by rw [argVal_caller, BitVec.add_zero])
    (.inr ⟨_, List.mem_append_left _ (msg_in σ₁), whole _⟩) (hk.away_input (msg_in σ₁) (whole _)) h.msg
    (Nat.mod_lt _ (by decide)) (by taint_decide)) ?_
  exact RelCT.seq (hk.padStep_ct ha hb hsc (Nat.mod_lt _ (by decide)) (by taint_decide))
    (hk.sqzStep_ct ha hb hsc (d := HASH) (by decide) (by decide) (by taint_decide))

include h hp in
theorem r_ct :
    RelCT isa (Two₁ σ₁ σ₂ g₁ g₂ fun _ => True)
      (callWith reduceRArgs "vg_ed448_scalar_reduce" Impl.Ed448.X86.scalarReduce) (Two₁ σ₁ σ₂ g₁ g₂ fun _ => True) :=
  RelCT.seq (block_ct (Q := RSlots σ₁) (by taint_decide)
      (fun _ hc _ => WP.mono (r_setup h hc (args_val σ₁ 8)) fun _ hu => ⟨hu.1, hu.2.2⟩)
      (fun _ hc _ => WP.mono (r_setup h hc (args₂ hp)) fun _ hu => ⟨hu.1, hu.2.2⟩))
    (call_ct (fun s h => Proof.Ed448.X86.scalarReduce_ok s h) Proof.Ed448.X86.scalarReduce_ct
      (fun _ _ _ hc hs => r_ready h hc hs)
      (fun a b ea eb ha hb ar aw br bw => by
        have e := eq_args h ea eb (k := 3) (by decide) (fun i hi => by
          rcases (by omega_using [hi] : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
          exacts [ha.a0.trans hb.a0.symm, ha.a1.trans hb.a1.symm, ha.a2.trans hb.a2.symm]) ar aw br bw
        exact ⟨entry_esp ea eb ar aw br bw, e 0 (by decide), e 1 (by decide), e 2 (by decide)⟩)
      (fun _ hc hs => WP.mono (r_call h hc hs) fun _ hv => ⟨hv.1, trivial⟩)
      (fun _ hc hs => WP.mono (r_call h hc hs) fun _ hv => ⟨hv.1, trivial⟩))

include hB h hp in
theorem b_ct (ht₂ : TblIn (σ₁.syms combSym) (scRd σ₁) σ₂.mem) :
    RelCT isa (TwoT₁ σ₁ σ₂ g₁ g₂ fun _ => True)
      (callWith baseArgs "vg_ed448_scalar_base" base') (Two₁ σ₁ σ₂ g₁ g₂ fun _ => True) :=
  RelCT.seq (two_syms (block_ct (Q := BSlots σ₁) (by taint_decide)
      (fun _ hc _ => WP.mono (b_setup h hc (args_val σ₁ 8)) fun _ hu => ⟨hu.1, hu.2.2⟩)
      (fun _ hc _ => WP.mono (b_setup h hc (args₂ hp)) fun _ hu => ⟨hu.1, hu.2.2⟩)))
    (RelCT.mono (call_ct (R := fun t => BSlots σ₁ t ∧ t.syms combSym = σ₁.syms combSym ∧
        TblIn (σ₁.syms combSym) (scRd σ₁) t.mem) hB.ok hB.ct
      (fun _ _ _ hc hs => b_ready h hc hs.1 hs.2.1 hs.2.2)
      (fun a b ea eb ha hb ar aw br bw => by
        have e := eq_args h ea eb (k := 3) (by decide) (fun i hi => by
          rcases (by omega_using [hi] : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
          exacts [ha.1.a0.trans hb.1.a0.symm, ha.1.a1.trans hb.1.a1.symm, ha.1.a2.trans hb.1.a2.symm]) ar aw br bw
        exact ⟨entry_esp ea eb ar aw br bw, e 0 (by decide), e 1 (by decide), e 2 (by decide),
          ha.2.1.trans hb.2.1.symm⟩)
      (fun _ hc hs => WP.mono (b_call h hB hc hs.1 hs.2.1 hs.2.2) fun _ hv => ⟨hv.1, trivial⟩)
      (fun _ hc hs => WP.mono (b_call h hB hc hs.1 hs.2.1 hs.2.2) fun _ hv => ⟨hv.1, trivial⟩))
      (fun _ _ hh => hh.two (kit h) (tblIn h) ht₂) fun _ _ q => q)

include h hp in
theorem k_ct :
    RelCT isa (Two₁ σ₁ σ₂ g₁ g₂ fun _ => True)
      (callWith reduceKArgs "vg_ed448_scalar_reduce" Impl.Ed448.X86.scalarReduce) (Two₁ σ₁ σ₂ g₁ g₂ fun _ => True) :=
  RelCT.seq (block_ct (Q := KSlots σ₁) (by taint_decide)
      (fun _ hc _ => WP.mono (k_setup h hc (args_val σ₁ 8)) fun _ hu => ⟨hu.1, hu.2.2⟩)
      (fun _ hc _ => WP.mono (k_setup h hc (args₂ hp)) fun _ hu => ⟨hu.1, hu.2.2⟩))
    (call_ct (fun s h => Proof.Ed448.X86.scalarReduce_ok s h) Proof.Ed448.X86.scalarReduce_ct
      (fun _ _ _ hc hs => k_ready h hc hs)
      (fun a b ea eb ha hb ar aw br bw => by
        have e := eq_args h ea eb (k := 3) (by decide) (fun i hi => by
          rcases (by omega_using [hi] : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
          exacts [ha.a0.trans hb.a0.symm, ha.a1.trans hb.a1.symm, ha.a2.trans hb.a2.symm]) ar aw br bw
        exact ⟨entry_esp ea eb ar aw br bw, e 0 (by decide), e 1 (by decide), e 2 (by decide)⟩)
      (fun _ hc hs => WP.mono (k_call h hc hs) fun _ hv => ⟨hv.1, trivial⟩)
      (fun _ hc hs => WP.mono (k_call h hc hs) fun _ hv => ⟨hv.1, trivial⟩))

include h hp in
theorem m_ct :
    RelCT isa (Two₁ σ₁ σ₂ g₁ g₂ fun _ => True)
      (callWith mulAddArgs "vg_ed448_scalar_mul_add" Impl.Ed448.X86.scalarMulAdd) (Two₁ σ₁ σ₂ g₁ g₂ fun _ => True) :=
  RelCT.seq (block_ct (Q := MSlots σ₁) (by taint_decide)
      (fun _ hc _ => WP.mono (m_setup h hc (args_val σ₁ 8)) fun _ hu => ⟨hu.1, hu.2.2⟩)
      (fun _ hc _ => WP.mono (m_setup h hc (args₂ hp)) fun _ hu => ⟨hu.1, hu.2.2⟩))
    (call_ct (fun s h => Proof.Ed448.X86.scalarMulAdd_ok s h) Proof.Ed448.X86.scalarMulAdd_ct
      (fun _ _ _ hc hs => m_ready h hc hs)
      (fun a b ea eb ha hb ar aw br bw => by
        have e := eq_args h ea eb (k := 5) (by decide) (fun i hi => by
          rcases (by omega_using [hi] : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl
          exacts [ha.a0.trans hb.a0.symm, ha.a1.trans hb.a1.symm, ha.a2.trans hb.a2.symm,
            ha.a3.trans hb.a3.symm, ha.a4.trans hb.a4.symm]) ar aw br bw
        exact ⟨entry_esp ea eb ar aw br bw, e 0 (by decide), e 1 (by decide), e 2 (by decide),
          e 3 (by decide), e 4 (by decide)⟩)
      (fun _ hc hs => WP.mono (m_call h hc hs) fun _ hv => ⟨hv.1, trivial⟩)
      (fun _ hc hs => WP.mono (m_call h hc hs) fun _ hv => ⟨hv.1, trivial⟩))

include hB h hp in
theorem body_ct (ht₂ : TblIn (σ₁.syms combSym) (scRd σ₁) σ₂.mem) :
    RelCT isa (TwoT₁ σ₁ σ₂ g₁ g₂ fun _ => True) (body base') (Two₁ σ₁ σ₂ g₁ g₂ fun _ => True) := by
  have hk := kit h
  have ha := args_val σ₁ 8
  have hb := args₂ hp
  have hcl : (arg σ₁ 4).toNat < 256 := by have := h.ctxlen; omega_using [this]
  have hdr := hk.hdr_ct (g₁ := g₁) (g₂ := g₂) ha hb (j := 4) (off := HASH) (by decide) hcl (by decide)
    (by taint_decide)
  unfold body
  exact (two_syms (seed_ct h hp)).seq ((two_syms (hk.prune_ct (q := S) (by decide) (by taint_decide))).seq ((two_syms hdr).seq
    ((two_syms (nonce_ct h hp)).seq ((two_syms (r_ct h hp)).seq ((b_ct hB h hp ht₂).seq (hdr.seq ((chal_ct h hp).seq ((k_ct h hp).seq
    ((m_ct h hp).seq (block_ct (by taint_decide)
      (fun _ hc _ => WP.mono (Whole.Ctx.zeroWords hc (start := 6) (count := 58) hk.frame (by decide))
        fun _ hu => ⟨hu.1, trivial⟩)
      (fun _ hc _ => WP.mono (Whole.Ctx.zeroWords hc (start := 6) (count := 58) hk.frame (by decide))
        fun _ hu => ⟨hu.1, trivial⟩)))))))))))

end

theorem signCached_ct {base' : Prog isa} (hB : CalleeOk scalarBaseLocal base') :
    ConstantTime isa scLocal.pre scLocal.pub (code base') := by
  apply RelCT.constantTime
  refine RelCT.frame (R := fun _ _ => True) (fun _ _ h => h.2.2.1) ?_
  rintro a b ta tb a' b' ⟨s₁, s₂, ⟨p₁, p₂, hp⟩, rfl, rfl⟩ ea eb
  have c₂ := push_ctx p₂.1 p₂.2.1 (facts p₂).below
  rw [base_eq hp, rd_eq hp, wr_eq hp] at c₂
  have t₂ := tblIn (facts p₂)
  have hy : s₁.syms combSym = s₂.syms combSym := hp.2.2.2.2.2.2.2.2.2
  rw [rd_eq hp, ← hy] at t₂
  exact ⟨(body_ct hB (facts p₁) hp t₂ _ _ _ _ _ _
    ⟨⟨⟨push_ctx p₁.1 p₁.2.1 (facts p₁).below, trivial⟩, ⟨c₂, trivial⟩⟩, rfl, hy.symm⟩ ea eb).1, trivial⟩

/-! ## The shared contract -/

def scWide : Contract isa := { scLocal with
  pre s :=
    let out : Region := ⟨(arg s 0).setWidth 64, 114⟩
    let seed : Region := ⟨(arg s 1).setWidth 64, 57⟩
    let pk : Region := ⟨(arg s 2).setWidth 64, 57⟩
    let ctx : Region := ⟨(arg s 3).setWidth 64, (arg s 4).toNat⟩
    let msg : Region := ⟨(arg s 5).setWidth 64, (arg s 6).toNat⟩
    let scr : Region := ⟨(arg s 7).setWidth 64, 8192⟩
    let args : Region := ⟨argAddr s 0, 32⟩
    let ret : Region := ⟨(s.gpr .esp).setWidth 64, 4⟩
    let stk : Region := ⟨(s.gpr .esp).setWidth 64 - BitVec.ofNat 64 280, 280⟩
    s.rd = [seed, pk, ctx, msg, TblR ((s.syms combSym).setWidth 64)] ∧ s.wr = [out, scr, args] ∧
      out.Disjoint seed ∧ out.Disjoint pk ∧ out.Disjoint ctx ∧ out.Disjoint msg ∧ out.Disjoint args ∧
      out.Disjoint scr ∧ stk.Disjoint out ∧ ret.Disjoint out ∧
      seed.Disjoint scr ∧ pk.Disjoint scr ∧ ctx.Disjoint scr ∧ msg.Disjoint scr ∧ args.Disjoint scr ∧
      ret.Disjoint scr ∧
      stk.Disjoint seed ∧ stk.Disjoint pk ∧ stk.Disjoint ctx ∧ stk.Disjoint msg ∧ stk.Disjoint scr ∧
      (arg s 0).toNat + 114 ≤ 2 ^ 32 ∧ (arg s 1).toNat + 57 ≤ 2 ^ 32 ∧ (arg s 2).toNat + 57 ≤ 2 ^ 32 ∧
      (arg s 3).toNat + (arg s 4).toNat ≤ 2 ^ 32 ∧ (arg s 5).toNat + (arg s 6).toNat ≤ 2 ^ 32 ∧
      (arg s 7).toNat + 8192 ≤ 2 ^ 32 ∧ 280 ≤ (s.gpr .esp).toNat ∧ (s.gpr .esp).toNat + 36 ≤ 2 ^ 32 ∧
      Spec.Ed448.bytesAt s.mem ((arg s 2).setWidth 64) 57 =
        Spec.Ed448.publicKey (Spec.Ed448.bytesAt s.mem ((arg s 1).setWidth 64) 57) ∧
      (arg s 4).toNat ≤ 255 ∧ CombHeld s [out, scr, stk] }

theorem scWide_pre (s : State) (h : scWide.pre s) :
    scLocal.pre (s.withRegions (scRd s) (scWr s)) := by
  obtain ⟨_, _, a1, a2, a3, a4, a5, a6, ko, a8, a9, a10, a11, a12, a13, a14, ks, kp, kx, km, kc,
    b1, b2, b3, b4, b5, b6, nb, b8, b9, b10, held⟩ := h
  simp only [scLocal, scRd, scWr, SEED, PK, CTX, MSG, OUT, arg_withRegions, argAddr_withRegions,
    State.withRegions_gpr, State.withRegions_rd, State.withRegions_wr, State.withRegions_mem,
    State.withRegions_syms, CombHeld, StHeld, below, Taint.sub_setWidth nb]
  exact ⟨True.intro, True.intro, a1, a2, a3, a4, a5, a6, ko, a8, a9, a10, a11, a12, a13, a14, ks, kp, kx, km, kc,
    b1, b2, b3, b4, b5, b6, nb, b8, b9, b10, held⟩

def satSeed : List Byte := Spec.Ed448.bytesAt (fun _ => 0) 0x2000 57
def satKey : List Byte := Spec.Ed448.publicKey satSeed

theorem satKey_length : satKey.length = 57 := by
  simp only [satKey, Spec.Ed448.publicKey, Spec.Ed448.encodePoint, Spec.Ed448.encodeLE, List.length_map,
    List.length_range]

/-- The public key at `0x3000`, the arguments at `0x9004`, and 0 elsewhere. -/
def satMem (a : Addr) : Byte :=
  if a.toNat < 0x3000 then 0 else if a.toNat < 0x3039 then satKey[a.toNat - 0x3000]?.getD 0
  else if a = 0x9005 then 0x10 else if a = 0x9009 then 0x20 else if a = 0x900d then 0x30 else
    if a = 0x9011 then 0x40 else if a = 0x9019 then 0x50 else if a = 0x9022 then 0x01 else 0

theorem sat_seed : Spec.Ed448.bytesAt satMem 0x2000 57 = satSeed := by
  unfold satSeed Spec.Ed448.bytesAt
  apply List.map_congr_left
  intro i hi
  have hi' := List.mem_range.mp hi
  have ha : ((0x2000 : Addr) + BitVec.ofNat 64 i).toNat = 0x2000 + i := by
    change (0x2000 + i % 2 ^ 64) % 2 ^ 64 = 0x2000 + i
    omega_using [hi']
  unfold satMem
  rw [ha]
  simp only [show 0x2000 + i < 0x3000 from by omega_using [hi'], ite_true]

theorem sat_key : Spec.Ed448.bytesAt satMem 0x3000 57 = satKey := by
  apply List.ext_getElem
  · simp only [Spec.Ed448.bytesAt, List.length_map, List.length_range, satKey_length]
  · intro i hi hj
    have hi' : i < 57 := by simpa only [Spec.Ed448.bytesAt, List.length_map, List.length_range] using hi
    have ha : ((0x3000 : Addr) + BitVec.ofNat 64 i).toNat = 0x3000 + i := by
      change (0x3000 + i % 2 ^ 64) % 2 ^ 64 = 0x3000 + i
      omega_using [hi']
    simp only [Spec.Ed448.bytesAt, List.getElem_map, List.getElem_range, satMem, ha,
      show ¬ 0x3000 + i < 0x3000 from by omega_using [], ite_false, show 0x3000 + i < 0x3039 from by omega_using [hi'], ite_true,
      Nat.add_sub_cancel_left, List.getElem?_eq_getElem hj, Option.getD_some]

theorem sat_pk' : Spec.Ed448.bytesAt satMem 0x3000 57 = Spec.Ed448.publicKey (Spec.Ed448.bytesAt satMem 0x2000 57) := by
  rw [sat_seed, sat_key]
  rfl

def satState : State where
  gpr r := match r with | .esp => 0x9000 | _ => 0
  cf := none
  zf := none
  sf := none
  of := none
  mem := satMemWith satMem
  rd := [⟨0x2000, 57⟩, ⟨0x3000, 57⟩, ⟨0x4000, 0⟩, ⟨0x5000, 0⟩, ⟨0x100000, 5376⟩]
  wr := [⟨0x1000, 114⟩, ⟨0x10000, 8192⟩, ⟨0x9004, 32⟩]
  syms _ := 0x100000

theorem sat_arg (j : Nat) (hj : j < 8) : arg satState j = Mem.readW satMem (argAddr satState j) 32 := by
  unfold arg
  apply Mem.readW_congr
  intro b hb
  change satMemWith satMem _ = _
  rw [satMemWith_out]
  have : ∀ j < 8, ∀ b < 4, 8 * 3 * 224 ≤ (argAddr satState j + BitVec.ofNat 64 b - 0x100000).toNat := by
    decide
  exact this j hj b (by omega_using [hb])

theorem satWith_bytes {p : Addr} (h : ∀ i < 57, 8 * 3 * 224 ≤ (p + BitVec.ofNat 64 i - 0x100000).toNat) :
    Spec.Ed448.bytesAt (satMemWith satMem) p 57 = Spec.Ed448.bytesAt satMem p 57 := by
  unfold Spec.Ed448.bytesAt
  exact List.map_congr_left fun i hi => satMemWith_out _ (h i (List.mem_range.mp hi))

theorem sat_pk : Spec.Ed448.bytesAt (satMemWith satMem) ((0x3000 : BitVec 32).setWidth 64) 57 =
    Spec.Ed448.publicKey (Spec.Ed448.bytesAt (satMemWith satMem) ((0x2000 : BitVec 32).setWidth 64) 57) := by
  have h2 : ∀ i < 57, 8 * 3 * 224 ≤ ((0x2000 : Addr) + BitVec.ofNat 64 i - 0x100000).toNat := by decide
  have h3 : ∀ i < 57, 8 * 3 * 224 ≤ ((0x3000 : Addr) + BitVec.ofNat 64 i - 0x100000).toNat := by decide
  exact (satWith_bytes h3).trans (sat_pk'.trans (congrArg Spec.Ed448.publicKey (satWith_bytes h2).symm))

/-- `satState` satisfies the contract, also with the stack of a frame record. -/
theorem sat {W : Nat} (hW : W = 280 ∨ W = 328) :
    (Spec.Ed448.signCachedContract (X86.abi.withConsts combConsts) W).pre satState := by
  have hl := combWords_length
  have a0 : arg satState 0 = 0x1000 := (sat_arg 0 (by decide)).trans (by decide)
  have a1 : arg satState 1 = 0x2000 := (sat_arg 1 (by decide)).trans (by decide)
  have a2 : arg satState 2 = 0x3000 := (sat_arg 2 (by decide)).trans (by decide)
  have a3 : arg satState 3 = 0x4000 := (sat_arg 3 (by decide)).trans (by decide)
  have a4 : arg satState 4 = 0 := (sat_arg 4 (by decide)).trans (by decide)
  have a5 : arg satState 5 = 0x5000 := (sat_arg 5 (by decide)).trans (by decide)
  have a6 : arg satState 6 = 0 := (sat_arg 6 (by decide)).trans (by decide)
  have a7 : arg satState 7 = 0x10000 := (sat_arg 7 (by decide)).trans (by decide)
  have held : TblWords ((satState.syms combSym).setWidth 64) satState.mem := satMemWith_held satMem
  have key : Spec.Ed448.bytesAt satState.mem ((0x3000 : BitVec 32).setWidth 64) 57 =
    Spec.Ed448.publicKey (Spec.Ed448.bytesAt satState.mem ((0x2000 : BitVec 32).setWidth 64) 57) := sat_pk
  rcases hW with rfl | rfl
  all_goals
    generalize e : satState = s
    sig_pre [Spec.Ed448.signCachedContract, Spec.Ed448.signCachedSig,
      Spec.Ed448.scratchWords, X86.abi, X86.argSlots, X86.argVal, X86.argBytes, combConsts_eq,
      Abi.withConsts, Abi.constRegions, Abi.constsHeld, stackBelow]
    subst s
    refine ⟨by decide, by decide, by rw [hl]; rfl, held, by rw [hl]; decide, ?_, ?_, ?_, by decide, ?_⟩
    · rw [hl]
      intro r hr
      change r ∈ [⟨0x1000, 114⟩, ⟨0x10000, 8192⟩, ⟨0x9004, 32⟩] at hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> exact Region.disjoint_of_sep (by decide)
    · rw [hl]; exact Region.disjoint_of_sep (by decide)
    · rw [hl]; exact Region.disjoint_of_sep (by decide)
    · rw [a0, a1, a2, a3, a4, a5, a6, a7]
      refine ⟨rfl, rfl, ?_⟩
      repeat' apply And.intro
      all_goals first | exact Region.disjoint_of_sep (by decide) | exact key | decide

theorem scWide_implies : scWide.Implies (Spec.Ed448.signCachedContract (X86.abi.withConsts combConsts) 280) where
  pre s h := by
    sig_pre [Spec.Ed448.signCachedContract, Spec.Ed448.signCachedSig,
      Spec.Ed448.scratchWords, X86.abi, X86.argSlots, X86.argVal, X86.argBytes, combConsts_eq,
      Abi.withConsts, Abi.constRegions, Abi.constsHeld, stackBelow] at h
    obtain ⟨h280, hsp, hd, held, hfit, hdw, -, hstk, -, ht, hw, os, op, ox, om, oc, oa, sc, -, pc, -, xc, -, mc, -, ca,
      ro, -, -, -, -, rc, -, ko, ks, kp, kx, km, kc, -, f0, f1, f2, f3, f4, f5, key, hctx⟩ := h
    refine ⟨?_, hw, os, op, ox, om, oa, oc, ko, ro, sc, pc, xc, mc, ca.symm, rc, ks, kp, kx, km, kc,
      f0, f1, f2, f3, f4, f5, h280, by omega_using [hsp], key, hctx, held, hfit, ?_⟩
    · rw [← List.take_append_drop (s.rd.length - 1) s.rd, ht, hd]; rfl
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact hdw _ (by rw [hw]; simp)
      · exact hdw _ (by rw [hw]; simp)
      · exact hstk
  post := by
    intro s t _ h
    sig_post [Spec.Ed448.signCachedContract, Spec.Ed448.signCachedSig, Spec.Ed448.scratchWords, X86.abi, X86.argSlots,
      X86.argVal, X86.argBytes, combConsts_eq, Abi.withConsts]
    exact h
  pub s t _ _ h := by
    sig_pub [Spec.Ed448.signCachedContract, Spec.Ed448.signCachedSig, Spec.Ed448.scratchWords, X86.abi, X86.argSlots,
      X86.argVal, X86.argBytes, combConsts_eq, Abi.withConsts] at h
    obtain ⟨hsp, hsy, h0, h1, h2, h3, h4, h5, h6, h7⟩ := h
    exact ⟨hsp, h0, h1, h2, h3, h4, h5, h6, h7, hsy⟩
  sat := ⟨satState, sat (.inl rfl)⟩

theorem signCached_verified {base' : Prog isa} (hB : CalleeOk scalarBaseLocal base') :
    Verified X86.target (code base') (Spec.Ed448.signCachedContract (X86.abi.withConsts combConsts) 280) := by
  have hsat := scWide_implies.sat_left
  have satLocal : ∃ s, scLocal.pre s := hsat.elim fun s h => ⟨_, scWide_pre s h⟩
  have verifiedLocal : Verified X86.target (code base') scLocal :=
    Verified.of_correct (fun _ h => signCached_ok hB h) (signCached_ct hB) (.refl satLocal)
  apply Verified.of_implies (Verified.narrowTo verifiedLocal scRd scWr scWide_pre
    ?_ ?_ ?_ ?_ hsat) scWide_implies
  · intro s h a n ⟨r, hr, hc⟩
    rw [h.1, h.2.1]
    refine ⟨r, ?_, hc⟩
    simp only [scRd, scWr, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    rcases hr with (rfl | rfl | rfl | rfl | rfl | rfl) | rfl | rfl <;> simp only [true_or, or_true]
  · intro s h a n ⟨r, hr, hc⟩
    rw [h.2.1]
    refine ⟨r, ?_, hc⟩
    simp only [scWr, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> simp
  · intro s t _ h
    exact h
  · intro s t _ _ h
    simpa only [scWide, scLocal, arg_withRegions, State.withRegions_gpr, State.withRegions_syms] using h

end VG.Proof.Ed448.X86.SignCached
