module

public import VerifiedGarbage.Proof.Ed448.X86.CombBase
meta import VerifiedGarbage.Proof.Ed448.X86.CombBase
import VerifiedGarbage.Proof.Framework.X86.SseTaint
meta import VerifiedGarbage.Proof.Framework.X86.SseTaint
import VerifiedGarbage.Proof.Ed448.X86.BaseLit
meta import VerifiedGarbage.Proof.Ed448.X86.BaseLit
public import VerifiedGarbage.Proof.Ed448.X86.ScalarVerified
meta import VerifiedGarbage.Proof.Ed448.X86.ScalarVerified
import VerifiedGarbage.Proof.Ed448.X86.BaseEncode
meta import VerifiedGarbage.Proof.Ed448.X86.BaseEncode
import VerifiedGarbage.Proof.X448.X86.Counters
meta import VerifiedGarbage.Proof.X448.X86.Counters
import VerifiedGarbage.Proof.X448.X86.Iter
meta import VerifiedGarbage.Proof.X448.X86.Iter
import VerifiedGarbage.Proof.Ed448.ScalarWords
import VerifiedGarbage.Proof.Ed448.X86.ScalarMulAdd
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.X86.Lit
import VerifiedGarbage.Proof.Framework.X86.Mmx
import VerifiedGarbage.Proof.Framework.X86.Syms
import VerifiedGarbage.Proof.Framework.X86.RegUpd
import VerifiedGarbage.Proof.X25519.X86.Basic
import VerifiedGarbage.Proof.X448.Bytes
import VerifiedGarbage.Proof.X448.X86.Columns
import VerifiedGarbage.Proof.X448.X86.Copy
import VerifiedGarbage.Proof.X448.X86.FnVerified
import VerifiedGarbage.Proof.X448.X86.Frame
import VerifiedGarbage.Proof.X448.X86.Freeze
import VerifiedGarbage.Proof.X448.X86.Restore
import VerifiedGarbage.Proof.X448.X86.Select
import VerifiedGarbage.Proof.X448.X86.Small
import VerifiedGarbage.Proof.X448.X86.Step
meta import VerifiedGarbage.Proof.Ed448.ScalarWords
meta import VerifiedGarbage.Proof.Ed448.X86.ScalarMulAdd
meta import VerifiedGarbage.Proof.Framework.AddrArith
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.Framework.X86.Lit
meta import VerifiedGarbage.Proof.Framework.X86.Mmx
meta import VerifiedGarbage.Proof.Framework.X86.RegUpd
meta import VerifiedGarbage.Proof.X25519.X86.Basic
meta import VerifiedGarbage.Proof.X448.Bytes
meta import VerifiedGarbage.Proof.X448.X86.Columns
meta import VerifiedGarbage.Proof.X448.X86.Copy
meta import VerifiedGarbage.Proof.X448.X86.FnVerified
meta import VerifiedGarbage.Proof.X448.X86.Frame
meta import VerifiedGarbage.Proof.X448.X86.Freeze
meta import VerifiedGarbage.Proof.X448.X86.Restore
meta import VerifiedGarbage.Proof.X448.X86.Select
meta import VerifiedGarbage.Proof.X448.X86.Small
meta import VerifiedGarbage.Proof.X448.X86.Step

/-! ### `Ed448.X86.BaseWhole`, which this module and modules that import it used -/

section

/-!
# Ed448 base-point multiplication on x86 (32-bit): the whole function

`vg_ed448_scalar_base(out = [esp + 4], scalar = [esp + 8], scratch = [esp + 12])`
against a local contract (`scalarBaseLocal`, `BaseLocal.lean`: the arguments
only read): it computes the encoding of the comb over the scalar's bits
(`scalarBase_comb`): the entry, the scalar's bits, the comb (`combBase_ok`),
the inversion of `Z` and the encoding. Every write is in the working space but
the result's, so the arguments and the scalar are read unchanged; the
callee-saved registers are restored from the working space, and the return
address is kept.
-/

@[expose] public section

namespace VG.Proof.Ed448.X86

open VG VG.X86 VG.Proof.X448.X86
open VG.Proof.Ed448 (pt)
open VG.Impl.Ed448.X86 (scalarBase initSlots baseBits baseEntry combVal combSym combBase)
open VG.Impl.X448.X86 (slot BITS ACC at_)
open VG.Spec.Ed448 (bytesAt decodeLE)

/-- The precondition, by name. -/
structure BasePre (s : State) : Prop where
  rd : s.rd = [⟨(arg s 1).setWidth 64, 57⟩, ⟨argAddr s 0, 12⟩, TblR ((s.syms combSym).setWidth 64)]
  wr : s.wr = [⟨(arg s 0).setWidth 64, 57⟩, scR (arg s 2)]
  out_sc : (⟨(arg s 0).setWidth 64, 57⟩ : Region).Disjoint (scR (arg s 2))
  scalar_sc : (⟨(arg s 1).setWidth 64, 57⟩ : Region).Disjoint (scR (arg s 2))
  args_out : (⟨argAddr s 0, 12⟩ : Region).Disjoint ⟨(arg s 0).setWidth 64, 57⟩
  args_sc : (⟨argAddr s 0, 12⟩ : Region).Disjoint (scR (arg s 2))
  ret_out : (retR s).Disjoint ⟨(arg s 0).setWidth 64, 57⟩
  ret_sc : (retR s).Disjoint (scR (arg s 2))
  out_fit : (arg s 0).toNat + 57 ≤ 2 ^ 32
  scalar_fit : (arg s 1).toNat + 57 ≤ 2 ^ 32
  sc_fit : (arg s 2).toNat + 8192 ≤ 2 ^ 32
  sp_fit : (s.gpr .esp).toNat + 16 ≤ 2 ^ 32
  sp_room : 20 ≤ (s.gpr .esp).toNat
  stk_out : (stkR s).Disjoint ⟨(arg s 0).setWidth 64, 57⟩
  stk_sc : (stkR s).Disjoint (scR (arg s 2))
  held : CombHeld s [⟨(arg s 0).setWidth 64, 57⟩, scR (arg s 2), stkR s]

theorem BasePre.of {s : State} (h : scalarBaseLocal.pre s) : BasePre s := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩

theorem BasePre.stk_args {s : State} (h : BasePre s) : (stkR s).Disjoint ⟨argAddr s 0, 12⟩ := by
  have h1 := h.sp_room
  have h2 := h.sp_fit
  refine Region.disjoint_of_le (Or.inl ?_) ?_ ?_ <;> simp only [argAddr] <;> bv_omega

theorem BasePre.stk_ret {s : State} (h : BasePre s) : (stkR s).Disjoint (retR s) := by
  have h1 := h.sp_room
  have h2 := h.sp_fit
  refine Region.disjoint_of_le (Or.inl ?_) ?_ ?_ <;> bv_omega

theorem BasePre.args {s : State} (h : BasePre s) : Args s 3 2 :=
  ⟨by rw [h.rd]; simp, by have := h.sp_fit; omega_using [this], by decide, by rw [h.wr]; simp, h.sc_fit,
    h.args_sc, h.ret_sc⟩

theorem combVal_lt (i : Nat) : combVal i < Spec.X448.P := by
  unfold combVal
  repeat (first | exact Fin.isLt _ | (split; exact Fin.isLt _) | (split; decide +kernel) | split)
  decide +kernel

section
variable (σ : State)
/-- The working space and the scalar, from the entry state `σ`. -/
abbrev bsB : Addr := (arg σ 2).setWidth 64
abbrev kB : Nat := decodeLE (bytesAt σ.mem ((arg σ 1).setWidth 64) 57)
end

/-- After the entry block, from the entry state `σ`. -/
structure BMid (σ s : State) : Prop where
  pre : BasePre σ
  fe : FE bsB σ s
  rd : s.rd = σ.rd
  syms : s.syms = σ.syms
  saved : Saved (bsB σ) σ.gpr s.mem
  bits : CombBits (bsB σ) (kB σ) s.mem
  init : CombInit (E s.mem (bsB σ))

/-- The comb's tables, from the entry state's. -/
theorem BasePre.tblMem {σ s : State} (h : BasePre σ) (fe : FE bsB σ s) (hr : s.rd = σ.rd) :
    TblMem (σ.syms combSym) s := by
  obtain ⟨w, fit, far⟩ := h.held
  have far' : ∀ r ∈ σ.wr ++ [below (σ.gpr .esp) 20], (TblR ((σ.syms combSym).setWidth 64)).Disjoint r := by
    rw [h.wr, ← stkR_below h.sp_room]
    simpa using far
  exact ⟨fit, by rw [hr, h.rd]; simp, w.frame (by rw [combWords_length]; decide) fe.frame far', by rw [fe.sp, fe.wr]; exact far'⟩

theorem entry_stage {s₀ : State} (h : BasePre s₀) :
    WP isa baseEntry s₀ (BMid s₀) := by
  refine WP.of_syms ?_
  have hA := h.args
  have hin : Input s₀ (bsB s₀) (arg s₀ 1) 57 :=
    Input.of_region h.scalar_fit (by rw [h.rd]; simp) h.scalar_sc
  refine WP.seq (WP.mono (save_ok hA) fun s₁ ⟨hs₁, sv₁, o₁, k₁⟩ => ?_)
  refine WP.seq (WP.mono (initSlots_ok hs₁ combVal) fun s₂ ⟨l₂, o₂, k₂⟩ => ?_)
  have hs₂ := hs₁.of_keeps k₂ (by decide)
  have k02 : Keeps [.eax, .ebx, .ebp, .edi] s₀ s₂ := (k₁.mono (by decide)).trans (k₂.mono (by decide))
  have o02 : Outside (bsB s₀) 0 8192 s₀.mem s₂.mem :=
    (o₁.mono (by omega_using []) (by omega_using [])).trans (o₂.mono (by omega_using []) (by omega_using []))
  refine WP.seq ?_
  unfold baseBits
  refine WP.seq (hA.load (i := 1) (k02.1 _ (by decide)) k02.2.1 k02.2.2 o02 (by decide)
    fun s₃ u₃ => WP.block_nil ?_)
  have hs₃ := hs₂.of_upd u₃ (by decide)
  refine WP.mono (baseBytes_ok (k := (arg s₀ 1).setWidth 64) hs₃ (by rw [u₃.gpr]) (by rw [u₃.gpr]; exact hin.fit)
    (by rw [u₃.rd, u₃.wr, k02.2.1, k02.2.2]; exact hin.read) hin.far) fun s₄ ⟨k₄, o₄, bits₄⟩ => ?_
  have hs₄ := hs₃.of_keeps k₄ (by decide)
  refine WP.mono_syms (zeroBits_ok hs₄ 456) fun s₅ ⟨z₅, o₅, k₅⟩ sy₅ sy => ?_
  have hs₅ := hs₄.of_keeps k₅ (by decide)
  have mem34 : bytesAt s₃.mem ((arg s₀ 1).setWidth 64) 57 = bytesAt s₀.mem ((arg s₀ 1).setWidth 64) 57 := by
    rw [u₃.mem]; exact hin.bytes o02
  rw [mem34] at bits₄
  have hB : BITS = 3072 := rfl
  have hk : VG.Proof.Ed448.Below456 (kB s₀) :=
    VG.Proof.Ed448.decodeLE_below (by simp [Spec.Ed448.bytesAt])
  have bits : CombBits (bsB s₀) (kB s₀) s₅.mem := fun t ht => by
    rcases Nat.lt_or_ge t 456 with h456 | h456
    · rw [o₅ _ (Or.inl (by rw [ofs_off' _ (by omega_using [hB, ht])]; omega_using [h456])), bits₄ t h456, bit_mod]
    · rw [show BITS + t = BITS + 456 + (t - 456) by omega_using [h456], z₅ (t - 456) (by omega_using [ht, h456]),
        ← bit_mod, show t = 456 + (t - 456) by omega_using [h456], Nat.shiftRight_add,
        VG.Proof.Ed448.shift_456 hk, Nat.zero_shiftRight]
      rfl
  have e₅ : ∀ i : Index, E s₅.mem (bsB s₀) i = Proof.X448.toFe (combVal i.val) := by
    intro i
    rw [← initSlots_E combVal_lt l₂ i]
    simp only [E, F]
    rw [o₅.fe (Or.inl (by have := i.isLt; simp only [slot, BITS]; omega_using []))
      (by have := i.isLt; simp only [slot]; omega_using []),
      o₄.fe (Or.inl (by have := i.isLt; simp only [slot, BITS]; omega_using []))
      (by have := i.isLt; simp only [slot]; omega_using []), u₃.mem]
  have k05 : Keeps [.eax, .ebx, .ebp, .edi, .esi, .edx, .ecx] s₀ s₅ :=
    (k02.mono (by decide)).trans ((u₃.rest (by decide)).trans ((k₄.mono (by decide)).trans (k₅.mono (by decide))))
  have sp₅ : s₅.gpr .esp = s₀.gpr .esp := k05.1 _ (by decide)
  have hc₅ : CallCtx s₅ (bsB s₀) := ⟨by rw [sp₅]; exact h.sp_room, by
    simp only [callStk, sp₅]; rw [← stkR_below h.sp_room]; exact h.stk_sc.symm⟩
  have o4w : Outside (bsB s₀) 0 8192 s₃.mem s₅.mem := (o₄.mono (by omega_using []) (by simp only [BITS]; omega_using [])).trans
    (o₅.mono (by omega_using []) (by simp only [BITS]; omega_using []))
  rw [u₃.mem] at o4w
  have ws : (⟨bsB s₀, 8192⟩ : Region) ∈ s₀.wr ++ [below (s₀.gpr .esp) 20] := by
    rw [h.wr]; simp
  refine ⟨h, ⟨⟨hs₅, hc₅⟩, sp₅, k05.2.2, (Outside.frame (o02.trans o4w)).mono fun r hr => by
      rw [List.mem_singleton.mp hr]; exact ws⟩, k05.2.1, sy,
    ((sv₁.outside o₂ (by decide)).outside (u₃.mem ▸ o₄) (by decide)).outside o₅ (by decide), bits, combInit _ e₅⟩

/-- After the comb, from the entry state `σ`. -/
structure BL (σ s : State) : Prop where
  pre : BasePre σ
  fe : FE bsB σ s
  rd : s.rd = σ.rd
  saved : Saved (bsB σ) σ.gpr s.mem
  r : pt (E s.mem (bsB σ)) 0 1 2 = hc53 (kB σ)

theorem comb_stage {σ s : State} (h : BMid σ s) : WP isa combBase s (BL σ) :=
  WP.mono (h.fe.wp (NoSp.of_all (by lit_decide)) (by lit_decide)
    (Q := fun t => CombKeep (bsB σ) s t ∧ pt (E t.mem (bsB σ)) 0 1 2 = hc53 (kB σ))
    (WP.mono (combBase_ok h.fe.fin.scr h.fe.fin.ctx (congrFun h.syms _) (h.pre.tblMem h.fe h.rd) h.bits h.init)
      fun t ⟨k, r⟩ => ⟨⟨h.fe.fin.scr.of_keeps k.regs (by decide), h.fe.fin.ctx.keep (k.regs.1 _ (by decide))⟩,
        k.regs.1 _ (by decide), k.regs.2.2, k, r⟩))
    fun t ⟨fe, k, r⟩ => ⟨h.pre, fe, k.regs.2.1.trans h.rd, h.saved.wsout2 k.mem (by decide) (by decide), r⟩

theorem encode_stage {σ s : State} (h : BL σ s) :
    WP isa Impl.Ed448.X86.baseEncode s fun t => abiPreserved σ t ∧
      bytesAt t.mem ((arg σ 0).setWidth 64) 57 = Spec.Ed448.encodePoint (hc53 (kB σ)) := by
  have hp := h.pre
  have fe := h.fe
  have hawr : ∀ r ∈ σ.wr ++ [below (σ.gpr .esp) 20], (⟨argAddr σ 0, 4 * 3⟩ : Region).Disjoint r := by
    rw [hp.wr, ← stkR_below hp.sp_room]
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl | rfl)
    · exact hp.args_out
    · exact hp.args_sc
    · exact hp.stk_args.symm
  refine WP.mono (baseEncode_ok hp.args (by decide) fe.sp h.rd fe.wr fe.frame hawr
    fe.fin.scr fe.fin.ctx (by rw [hp.wr]; simp) hp.out_fit hp.out_sc
    h.saved) fun t ⟨bt, rt, kt, ft⟩ => ?_
  refine ⟨⟨fun r hr => ?_, ?_⟩, ?_⟩
  · simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact rt (.ebx, 0) (by decide)
    · exact rt (.esi, 4) (by decide)
    · exact rt (.edi, 8) (by decide)
    · exact rt (.ebp, 12) (by decide)
    · rw [kt.1 _ (by decide), fe.sp]
  · have ret : (retR σ).Contains ((σ.gpr .esp).setWidth 64) 4 := by
      simpa only [BitVec.add_zero] using
        Offset.contains_base ((σ.gpr .esp).setWidth 64) (d := 0) (n := 4) (k := 4) (by decide)
          (by decide)
    refine (fe.frame.trans ft).readW ret ?_ (by decide)
    rw [hp.wr, ← stkR_below hp.sp_room]
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl | rfl)
    · exact hp.ret_out
    · exact hp.ret_sc
    · exact hp.stk_ret.symm
  · rw [bt]
    exact congrArg Spec.Ed448.encodePoint h.r

theorem scalarBase_comb {s₀ : State} (h : BasePre s₀) :
    WP isa scalarBase s₀ fun t => abiPreserved s₀ t ∧
      bytesAt t.mem ((arg s₀ 0).setWidth 64) 57 =
        Spec.Ed448.encodePoint (hc53 (decodeLE (bytesAt s₀.mem ((arg s₀ 1).setWidth 64) 57))) := by
  unfold scalarBase
  exact WP.seq (WP.mono (entry_stage h) fun _ m => WP.seq (WP.mono (comb_stage m) fun _ l => encode_stage l))

end VG.Proof.Ed448.X86

end

end

/-!
# Ed448 base-point multiplication on x86 (32-bit): constant time

The calls of the field functions are related run by run (`RelCT`,
`Proof/X448/X86/Runs.lean`), and so is the whole function: the entry block
from the arguments (`scalarTaint`), the field programs by the field
functions' constant time, the selection of the comb's entry (a scan of every
entry under masks), the counter and the encoding's last block by the taint
analysis from what each run's correctness says of its own state
(the stages above), and the loop and the inversion's runs of
squarings by `RelCT.loop`. The comb is related for any function that runs it
(`combBaseG_tr`), `vg_x448_base` too.
-/

@[expose] public section

namespace VG.Proof.Ed448.X86

open VG VG.X86 VG.Proof.X448.X86 VG.Proof.X448.Radix16
open VG.Proof.X448 (nib nib_lt mag mag_lt)
open VG.Impl.Ed448.X86 (scalarBase baseEncode toOp field baseEntry combSym TPTR BP TP JB JC tblSetup combStep
  combAdd combColumn combRounds combBase scan scanInit scanStep scanMid accStore)
open VG.Impl.Ed448 (doubleOps addOps)
open VG.Impl.X448.X86 (BITS ACC ops ld st)

/-- Two entry states the constant-time statement relates. -/
def BP₀ (σ₁ σ₂ : State) : Prop :=
  scalarBaseLocal.pre σ₁ ∧ scalarBaseLocal.pre σ₂ ∧ scalarBaseLocal.pub σ₁ σ₂

theorem BP₀.hp {σ₁ σ₂ : State} (h : BP₀ σ₁ σ₂) : bsB σ₁ = bsB σ₂ ∧ σ₁.gpr .esp = σ₂.gpr .esp :=
  ⟨by simp only [bsB, h.2.2.2.2.2.1], h.2.2.1⟩

/-! ## The entry -/

theorem scalarBase_wf {s : State} (h : scalarBaseLocal.pre s) :
    VG.X86.Taint.Wf (scalarTaint 2 3) s := by
  have hp := BasePre.of h
  exact scalarTaint_wf hp.args hp.wr hp.out_sc hp.out_fit hp.ret_out hp.args_out

theorem scalarBase_agree {s t : State} (hs : scalarBaseLocal.pre s) (ht : scalarBaseLocal.pre t)
    (hp : scalarBaseLocal.pub s t) : VG.X86.Taint.Agree (scalarTaint 2 3) s t := by
  obtain ⟨sp, a0, a1, a2, _⟩ := hp
  have ps := BasePre.of hs
  have pt := BasePre.of ht
  refine scalarTaint_agree (scalarBase_wf hs) (scalarBase_wf ht) sp ?_ (by decide)
    ps.wr pt.wr ps.args.sp_fit pt.args.sp_fit
  intro i hi
  rcases (by omega_using [hi] : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
  exacts [a0, a1, a2]

/-! ## The comb

The comb leaves the same trace in two runs whatever function runs it (`combBaseG_tr`, for
`vg_x448_base` too): from the field arithmetic's invariant (`FE bs`), the scalar's bits in the
working space and the tables, for the working space `bs` and the scalar `k` of a run, at the same
address of the static. The pointers the code loads from the working space (`BP`, `TP`) are the
same in both runs: each load is a block of its own, after which each run's correctness says what
the pointer is. -/

section
variable {P₀ : State → State → Prop} {bs : State → Addr} {k : State → Nat}

/-- What the comb's code needs of a run. -/
structure CombG (bs : State → Addr) (k : State → Nat) (σ t : State) : Prop where
  fe : FE bs σ t
  rd : t.rd = σ.rd
  bits : CombBits (bs σ) (k σ) t.mem
  tm : ∀ u, FE bs σ u → u.rd = σ.rd → TblMem (σ.syms combSym) u

/-- In column `j`, with `n` at `JC`. -/
structure ColG (bs : State → Addr) (k : State → Nat) (j n : Nat) (σ t : State) : Prop extends CombG bs k σ t where
  hj : j < 31
  ptr : word t.mem (bs σ) TPTR = σ.syms combSym
  jb : word t.mem (bs σ) JB = t.gpr .edi + BitVec.ofNat 32 (BITS + j)
  jc : word t.mem (bs σ) JC = BitVec.ofNat 32 n

/-- Before comb `c`'s step. -/
structure StepG (bs : State → Addr) (k : State → Nat) (j n c : Nat) (σ t : State) : Prop
    extends ColG bs k j n σ t where
  hc : c < 3
  esi : t.gpr .esi = BitVec.ofNat 32 (c + 1)
  bp : word t.mem (bs σ) BP = t.gpr .edi + BitVec.ofNat 32 (BITS + j + 155 * c)
  tp : word t.mem (bs σ) TP = σ.syms combSym + BitVec.ofNat 32 (1792 * c)

theorem StepG.tbl {j n c : Nat} {σ t : State} (h : StepG bs k j n c σ t) : TblAt (bs σ) (σ.syms combSym) t :=
  ⟨h.tm t h.fe h.rd, h.ptr⟩

theorem ColG.keep {j n : Nat} {σ s t : State} (h : ColG bs k j n σ s) (fe : FE bs σ t) (kp : Keep (bs σ) s t) :
    ColG bs k j n σ t := by
  have w : ∀ d, 4096 ≤ d → d + 4 ≤ 8192 → word t.mem (bs σ) d = word s.mem (bs σ) d := fun d h1 h2 =>
    kp.mem.word (Or.inr (by omega_using [h1])) (Or.inr (by simp only [ACC]; omega_using [h1])) h2
  have ed : t.gpr .edi = s.gpr .edi := kp.regs.1 _ (by decide)
  exact ⟨⟨fe, kp.regs.2.1.trans h.rd, h.bits.keep kp.mem, h.tm⟩, h.hj, by rw [w _ (by decide) (by decide)]; exact h.ptr,
    by rw [w _ (by decide) (by decide), ed]; exact h.jb, by rw [w _ (by decide) (by decide)]; exact h.jc⟩

theorem StepG.keep {j n c : Nat} {σ s t : State} (h : StepG bs k j n c σ s) (fe : FE bs σ t) (kp : Keep (bs σ) s t) :
    StepG bs k j n c σ t := by
  have w : ∀ d, 4096 ≤ d → d + 4 ≤ 8192 → word t.mem (bs σ) d = word s.mem (bs σ) d := fun d h1 h2 =>
    kp.mem.word (Or.inr (by omega_using [h1])) (Or.inr (by simp only [ACC]; omega_using [h1])) h2
  have ed : t.gpr .edi = s.gpr .edi := kp.regs.1 _ (by decide)
  exact ⟨h.toColG.keep fe kp, h.hc, by rw [kp.regs.1 _ (by decide)]; exact h.esi,
    by rw [w _ (by decide) (by decide), ed]; exact h.bp, by rw [w _ (by decide) (by decide)]; exact h.tp⟩

/-- A piece of code that keeps the field arithmetic's working space keeps `G`. -/
theorem _root_.VG.Proof.X448.X86.FE.wpK {σ s : State} (fe : FE bs σ s) {c : Prog isa} (hc : NoSp c) (hu : stackUse c ≤ 20)
    {Q : State → Prop} (hw : WP isa c s fun t => Keep (bs σ) s t ∧ Q t) :
    WP isa c s fun t => FE bs σ t ∧ Keep (bs σ) s t ∧ Q t :=
  fe.wp hc hu (Q := fun t => Keep (bs σ) s t ∧ Q t) (WP.mono hw fun t ⟨kp, q⟩ =>
    ⟨⟨kp.scr fe.fin.scr, kp.ctx fe.fin.ctx⟩, kp.regs.1 _ (by decide), kp.regs.2.2, kp, q⟩)

/-- Code that keeps `esp`, `edi` and the writable regions keeps the field arithmetic's invariant. -/
theorem _root_.VG.Proof.X448.X86.FE.wpR {σ s : State} (fe : FE bs σ s) {c : Prog isa} (hc : NoSp c) (hu : stackUse c ≤ 20)
    {rs : List Reg} (he : .edi ∉ rs) (hp : .esp ∉ rs) {Q : State → Prop}
    (hw : WP isa c s fun t => Keeps rs s t ∧ Q t) :
    WP isa c s fun t => FE bs σ t ∧ Keeps rs s t ∧ Q t :=
  fe.wp hc hu (Q := fun t => Keeps rs s t ∧ Q t) (WP.mono hw fun _ ⟨kp, q⟩ =>
    ⟨⟨fe.fin.scr.of_keeps kp he, fe.fin.ctx.keep (kp.1 _ hp)⟩, kp.1 _ hp, kp.2.2, kp, q⟩)

/-- Two entry states the comb's runs start from. -/
def CombP (P₀ : State → State → Prop) (bs : State → Addr) : Prop :=
  ∀ σ₁ σ₂, P₀ σ₁ σ₂ → bs σ₁ = bs σ₂ ∧ σ₁.gpr .esp = σ₂.gpr .esp ∧ σ₁.syms combSym = σ₂.syms combSym

theorem CombP.hp (h : CombP P₀ bs) : ∀ σ₁ σ₂, P₀ σ₁ σ₂ → bs σ₁ = bs σ₂ ∧ σ₁.gpr .esp = σ₂.gpr .esp :=
  fun _ _ hp => ⟨(h _ _ hp).1, (h _ _ hp).2.1⟩

/-- Two runs agree on `esp`, `edi` and the registers `rs`. -/
theorem agreeR (hP : CombP P₀ bs) {G : State → State → Prop} {rs : List Reg} (hG : ∀ σ t, G σ t → CombG bs k σ t)
    (hr : ∀ σ₁ σ₂ t₁ t₂, P₀ σ₁ σ₂ → G σ₁ t₁ → G σ₂ t₂ → t₁.gpr .edi = t₂.gpr .edi → ∀ r ∈ rs, t₁.gpr r = t₂.gpr r)
    {s₁ s₂ : State} (h : Runs P₀ G s₁ s₂) : VG.X86.Taint.Agree (τr (.esp :: .edi :: rs)) s₁ s₂ := by
  obtain ⟨σ₁, σ₂, hp, g₁, g₂⟩ := h
  have f₁ := hG _ _ g₁
  have f₂ := hG _ _ g₂
  have ed : s₁.gpr .edi = s₂.gpr .edi := edi_eq f₁.fe.fin.scr ((hP _ _ hp).1 ▸ f₂.fe.fin.scr)
  refine agree_regs fun r hr' => ?_
  simp only [List.mem_cons] at hr'
  rcases hr' with rfl | rfl | hr'
  · exact f₁.fe.sp.trans ((hP _ _ hp).2.1.trans f₂.fe.sp.symm)
  · exact ed
  · exact hr _ _ _ _ hp g₁ g₂ ed r hr'

/-- Field operations' traces, and what they keep. -/
theorem fieldS_rel (hP : CombP P₀ bs) {j n c : Nat}
    (l : List Impl.X448.X86.Op) (xs : List FieldOp) (hl : l = xs.map FieldOp.impl) :
    RelCT isa (Runs P₀ (StepG bs k j n c)) (ops l) (Runs P₀ (StepG bs k j n c)) := by
  rw [hl]
  exact Runs.step (ops_tr hP.hp (fun _ _ h => h.fe.fs) xs) fun σ s h =>
    WP.mono (ops_FE h.fe xs) fun t ⟨fe, kp, _⟩ => h.keep fe kp

/-- `ebp := [BP]`. -/
theorem ldBP_rel (hP : CombP P₀ bs) {j n c : Nat} :
    RelCT isa (Runs P₀ (StepG bs k j n c)) (.block [ld .ebp BP])
      (Runs P₀ fun σ t => StepG bs k j n c σ t ∧ t.gpr .ebp = t.gpr .edi + BitVec.ofNat 32 (BITS + j + 155 * c)) :=
  Runs.step (RelCT.taint (A := taint) (τr [.esp, .edi])
    (fun _ _ h => agreeR (rs := []) hP (fun _ _ g => g.toCombG) (fun _ _ _ _ _ _ _ _ _ h => (List.not_mem_nil h).elim) h)
    (by taint_decide)) fun σ s h =>
    WP.mono (h.fe.wpK (NoSp.of_all (by lit_decide)) (by lit_decide)
      (Q := fun t => t.gpr .ebp = t.gpr .edi + BitVec.ofNat 32 (BITS + j + 155 * c))
      (load_ok h.fe.fin.scr (by decide) fun u v => WP.block_nil
        ⟨⟨v.rest (by decide), by rw [v.mem]; exact WsOut2.refl _ _ _ _ _ _⟩, by rw [v.gpr, v.other _ (by decide), h.bp]⟩))
      fun t ⟨fe, kp, q⟩ => ⟨h.keep fe kp, q⟩

/-- In the scan of coordinate `co` of comb `c`'s table, before entry `m`. -/
def ScanG (bs : State → Addr) (k : State → Nat) (j n c co m : Nat) (σ t : State) : Prop :=
  m < 16 ∧ StepG bs k j n c σ t ∧ t.gpr .ecx = BitVec.ofNat 32 (HComb.idx 5 31 (k σ) c j + 1) ∧
    t.gpr .edx = BitVec.ofNat 32 (m + 1) ∧
    t.gpr .ebp = σ.syms combSym + BitVec.ofNat 32 (1792 * c) + BitVec.ofNat 32 (56 * m) ∧
    AccT c (HComb.idx 5 31 (k σ) c j) (m + 1) co t

/-- After coordinate `co`'s loop. -/
def ScanE (bs : State → Addr) (k : State → Nat) (j n c : Nat) (σ t : State) : Prop :=
  StepG bs k j n c σ t ∧ t.gpr .ecx = BitVec.ofNat 32 (HComb.idx 5 31 (k σ) c j + 1) ∧
    t.gpr .ebp = σ.syms combSym + BitVec.ofNat 32 (1792 * c) - BitVec.ofNat 32 56

/-- A coordinate's loop's trace: `ebp` and `edx` are the same in both runs at every entry. -/
theorem scanLoopG_rel (hP : CombP P₀ bs) (j n c co : Nat) (hco : co < 2) :
    RelCT isa (Runs P₀ (ScanG bs k j n c co 15)) (.loop (.block (scanStep (896 * co))) .ne)
      (Runs P₀ (ScanE bs k j n c)) := by
  refine RelCT.loop (M := isa) (fun m => Runs P₀ (ScanG bs k j n c co m)) (fun m => ?_) 15
  by_cases hm : m < 16
  case neg => exact fun _ _ _ _ _ _ ⟨_, _, _, f, _⟩ => absurd f.1 hm
  have htr : RelCT isa (Runs P₀ (ScanG bs k j n c co m)) (.block (scanStep (896 * co))) fun _ _ => True := by
    have agree : ∀ s₁ s₂, Runs P₀ (ScanG bs k j n c co m) s₁ s₂ →
        VG.X86.Taint.Agree (τr [.esp, .edi, .ebp, .edx]) s₁ s₂ := fun _ _ h => agreeR (rs := [.ebp, .edx]) hP
      (fun _ _ g => g.2.1.toCombG) (fun _ _ _ _ hp g₁ g₂ _ r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · rw [g₁.2.2.2.2.1, g₂.2.2.2.2.1, (hP _ _ hp).2.2]
        · rw [g₁.2.2.2.1, g₂.2.2.2.1]) h
    obtain rfl | rfl := (by omega_using [hco] : co = 0 ∨ co = 1)
    · exact (RelCT.taint (A := sseTaint) (τr [.esp, .edi, .ebp, .edx]) agree (by taint_decide)).mono
        (fun _ _ h => h) fun _ _ _ => trivial
    · exact (RelCT.taint (A := sseTaint) (τr [.esp, .edi, .ebp, .edx]) agree (by taint_decide)).mono
        (fun _ _ h => h) fun _ _ _ => trivial
  refine (Runs.step (G := fun σ t => (0 < m → ScanG bs k j n c co (m - 1) σ t) ∧
      (m = 0 → ScanE bs k j n c σ t) ∧ t.zf = some (decide (m = 0))) htr ?_).mono (fun _ _ h => h) ?_
  · rintro σ s ⟨hm', h, hc, he, hp, ha⟩
    have hsp : NoSp (.block (scanStep (896 * co))) := NoSp.of_all (by
      obtain rfl | rfl := (by omega_using [hco] : co = 0 ∨ co = 1) <;> lit_decide)
    have hsu : stackUse (.block (scanStep (896 * co))) ≤ 20 := by
      obtain rfl | rfl := (by omega_using [hco] : co = 0 ∨ co = 1) <;> lit_decide
    exact WP.mono (h.fe.wpK hsp hsu
      (Q := fun t => AccT c (HComb.idx 5 31 (k σ) c j) m co t ∧ t.gpr .ebp = s.gpr .ebp - BitVec.ofNat 32 56 ∧
        t.gpr .edx = BitVec.ofNat 32 m ∧ t.zf = some (decide (m = 0)) ∧ t.gpr .ecx = s.gpr .ecx)
      (WP.mono (scanStep_ok h.tbl.toStMem h.hc hco (HComb.idx_lt 5 31 (k σ) c j) hm' hc he hp ha)
        fun t ⟨ta, tk, tm, tp, te, tz⟩ =>
          ⟨⟨tk.mono (by decide), by rw [tm]; exact WsOut2.refl _ _ _ _ _ _⟩, ta, tp, te, tz, tk.1 _ (by decide)⟩))
      fun t ⟨fe, kp, ta, tp, te, tz, tc⟩ => by
        have g := h.keep fe kp
        refine ⟨fun h0 => ⟨by omega_using [hm'], g, by rw [tc, hc], ?_, ?_, ?_⟩, fun h0 => ⟨g, by rw [tc, hc], ?_⟩, tz⟩
        · rw [te, show m = m - 1 + 1 by omega_using [h0]]
          simp only [Nat.add_sub_cancel]
        · rw [tp, hp, show 56 * m = 56 * (m - 1) + 56 by omega_using [h0]]
          exact sub_ofNat _ _ _
        · rw [show m - 1 + 1 = m by omega_using [h0]]
          exact ta
        · subst h0
          rw [tp, hp, show BitVec.ofNat 32 (56 * 0) = 0#32 from rfl, BitVec.add_zero]
  · rintro t₁ t₂ ⟨σ₁, σ₂, hp, ⟨r₁, e₁, z₁⟩, ⟨r₂, e₂, z₂⟩⟩
    rw [eval_ne z₁, eval_ne z₂]
    refine ⟨rfl, fun hz => ?_, fun hz => ?_⟩
    · have h0 : m = 0 := by simpa using hz
      exact ⟨σ₁, σ₂, hp, e₁ h0, e₂ h0⟩
    · have h0 : m ≠ 0 := by simpa using hz
      exact ⟨m - 1, by omega_using [h0], σ₁, σ₂, hp, r₁ (by omega_using [h0]), r₂ (by omega_using [h0])⟩

/-- The scan's trace: its blocks' from `esp` and `edi`, its loops' by `scanLoopG_rel`. -/
theorem scanG_rel (hP : CombP P₀ bs) (j n c : Nat) :
    RelCT isa (Runs P₀ fun σ t => (StepG bs k j n c σ t ∧
        t.gpr .ecx = BitVec.ofNat 32 (HComb.idx 5 31 (k σ) c j)) ∧ t.gpr .ebp = σ.syms combSym + BitVec.ofNat 32 (1792 * c))
      scan (Runs P₀ (StepG bs k j n c)) := by
  have h8 : Impl.X448.X86.slot 8 = 1088 := rfl
  have h9 : Impl.X448.X86.slot 9 = 1216 := rfl
  unfold scan
  refine RelCT.seq (Runs.step (G := ScanG bs k j n c 0 15)
    (RelCT.taint (A := sseTaint) (τr [.esp, .edi]) (fun _ _ h => agreeR (rs := []) hP (fun _ _ g => g.1.1.toCombG)
      (fun _ _ _ _ _ _ _ _ _ h => (List.not_mem_nil h).elim) h) (by taint_decide)) ?_)
    (RelCT.seq (scanLoopG_rel (co := 0) hP j n c (by decide))
    (RelCT.seq (Runs.step (G := ScanG bs k j n c 1 15)
      (RelCT.taint (A := sseTaint) (τr [.esp, .edi]) (fun _ _ h => agreeR (rs := []) hP (fun _ _ g => g.1.toCombG)
        (fun _ _ _ _ _ _ _ _ _ h => (List.not_mem_nil h).elim) h) (by taint_decide)) ?_)
    (RelCT.seq (scanLoopG_rel (co := 1) hP j n c (by decide))
    (Runs.step (G := StepG bs k j n c)
      (RelCT.taint (A := sseTaint) (τr [.esp, .edi]) (fun _ _ h => agreeR (rs := []) hP (fun _ _ g => g.1.toCombG)
        (fun _ _ _ _ _ _ _ _ _ h => (List.not_mem_nil h).elim) h) (by taint_decide)) ?_))))
  · rintro σ s ⟨⟨h, hc⟩, hp⟩
    exact WP.mono (h.fe.wpK (NoSp.of_all (by lit_decide)) (by lit_decide)
      (Q := fun t => AccT c (HComb.idx 5 31 (k σ) c j) 16 0 t ∧
        t.gpr .ecx = BitVec.ofNat 32 (HComb.idx 5 31 (k σ) c j + 1) ∧ t.gpr .edx = BitVec.ofNat 32 (15 + 1) ∧
        t.gpr .ebp = σ.syms combSym + BitVec.ofNat 32 (1792 * c) + BitVec.ofNat 32 (56 * 15))
      (WP.mono (scanInit_ok (c := c) (co := 0) (HComb.idx_lt 5 31 (k σ) c j) hc) fun t ⟨ta, tk, tm, tc, te, tp⟩ =>
        ⟨⟨tk.mono (by decide), by rw [tm]; exact WsOut2.refl _ _ _ _ _ _⟩, ta, tc, te, by rw [tp, hp]⟩))
      fun t ⟨fe, kp, ta, tc, te, tp⟩ => ⟨by decide, h.keep fe kp, tc, te, tp, ta⟩
  · rintro σ s ⟨h, hc, hp⟩
    exact WP.mono (h.fe.wpK (NoSp.of_all (by lit_decide)) (by lit_decide)
      (Q := fun t => AccT c (HComb.idx 5 31 (k σ) c j) 16 1 t ∧
        t.gpr .ecx = BitVec.ofNat 32 (HComb.idx 5 31 (k σ) c j + 1) ∧ t.gpr .edx = BitVec.ofNat 32 (15 + 1) ∧
        t.gpr .ebp = σ.syms combSym + BitVec.ofNat 32 (1792 * c) + BitVec.ofNat 32 (56 * 15))
      (WP.mono (scanMid_ok (c := c) h.fe.fin.scr (HComb.idx_lt 5 31 (k σ) c j))
        fun t ⟨ta, tk, tO, _, te, tp⟩ =>
          ⟨⟨tk.mono (by decide), sel_wsOut (tO.mono (by omega_using []) (by omega_using [h8]))⟩, ta,
            by rw [tk.1 _ (by decide), hc], te, by rw [tp, hp, sub56_add]⟩))
      fun t ⟨fe, kp, ta, tc, te, tp⟩ => ⟨by decide, h.keep fe kp, tc, te, tp, ta⟩
  · rintro σ s ⟨h, _, _⟩
    exact WP.mono (h.fe.wpK (NoSp.of_all (by lit_decide)) (by lit_decide) (Q := fun _ => True)
      (WP.mono (accStore_ok h.fe.fin.scr (o := Impl.X448.X86.slot 9) (by omega_using [h9]))
        fun t ⟨_, tO, tg, _, tr, tw⟩ => ⟨⟨⟨fun r _ => by rw [tg], tr, tw⟩,
          sel_wsOut (tO.mono (by omega_using [h8, h9]) (by omega_using [h8, h9]))⟩, trivial⟩))
      fun t ⟨fe, kp, _⟩ => h.keep fe kp

/-- A comb's entry's trace. -/
theorem combAddG_rel (hP : CombP P₀ bs) (j n c : Nat) :
    RelCT isa (Runs P₀ (StepG bs k j n c)) combAdd (Runs P₀ (StepG bs k j n c)) := by
  unfold combAdd
  rw [neg_impl, affFields_impl]
  refine RelCT.seq (ldBP_rel hP) (RelCT.seq (Runs.step (G := fun σ t => StepG bs k j n c σ t ∧
      t.gpr .ecx = BitVec.ofNat 32 (HComb.idx 5 31 (k σ) c j))
    (RelCT.taint (A := taint) (τr [.esp, .edi, .ebp]) (fun _ _ h => agreeR (rs := [.ebp]) hP (fun _ _ g => g.1.toCombG)
      (fun _ _ _ _ _ g₁ g₂ ed r hr => by rw [List.mem_singleton.mp hr, g₁.2, g₂.2, ed]) h) (by taint_decide)) ?_)
    (RelCT.seq (Runs.step (G := fun σ t => (StepG bs k j n c σ t ∧
      t.gpr .ecx = BitVec.ofNat 32 (HComb.idx 5 31 (k σ) c j)) ∧ t.gpr .ebp = σ.syms combSym + BitVec.ofNat 32 (1792 * c))
    (RelCT.taint (A := taint) (τr [.esp, .edi])
      (fun _ _ h => agreeR (rs := []) hP (fun _ _ g => g.1.toCombG) (fun _ _ _ _ _ _ _ _ _ h => (List.not_mem_nil h).elim) h)
      (by taint_decide)) ?_)
    (RelCT.seq (scanG_rel hP j n c)
    (RelCT.seq (fieldS_rel hP _ _ rfl)
    (RelCT.seq (ldBP_rel hP)
    (RelCT.seq (Runs.step (G := StepG bs k j n c)
      (RelCT.taint (A := taint) (τr [.esp, .edi, .ebp]) (fun _ _ h => agreeR (rs := [.ebp]) hP (fun _ _ g => g.1.toCombG)
        (fun _ _ _ _ _ g₁ g₂ ed r hr => by rw [List.mem_singleton.mp hr, g₁.2, g₂.2, ed]) h) (by taint_decide)) ?_)
    (fieldS_rel hP _ _ rfl)))))))
  · -- The digit.
    rintro σ s ⟨h, hp⟩
    exact WP.mono (h.fe.wpK (NoSp.of_all (by lit_decide)) (by lit_decide)
      (Q := fun t => t.gpr .ecx = BitVec.ofNat 32 (HComb.idx 5 31 (k σ) c j))
      (WP.mono (combDigitT_ok h.fe.fin.scr h.hc h.hj hp h.bits) fun t ⟨tc, tk, tm⟩ =>
        ⟨⟨tk.mono (by decide), by rw [tm]; exact WsOut2.refl _ _ _ _ _ _⟩, tc⟩)) fun t ⟨fe, kp, q⟩ => ⟨h.keep fe kp, q⟩
  · -- The table's address.
    rintro σ s ⟨h, hc⟩
    exact WP.mono (h.fe.wpK (NoSp.of_all (by lit_decide)) (by lit_decide)
      (Q := fun t => t.gpr .ecx = BitVec.ofNat 32 (HComb.idx 5 31 (k σ) c j) ∧
        t.gpr .ebp = σ.syms combSym + BitVec.ofNat 32 (1792 * c))
      (load_ok h.fe.fin.scr (by decide) fun u v => WP.block_nil
        ⟨⟨v.rest (by decide), by rw [v.mem]; exact WsOut2.refl _ _ _ _ _ _⟩, by rw [v.other _ (by decide), hc],
          by rw [v.gpr, h.tp]⟩)) fun t ⟨fe, kp, q1, q2⟩ => ⟨⟨h.keep fe kp, q1⟩, q2⟩
  · -- The negation.
    rintro σ s ⟨h, hp⟩
    exact WP.mono (h.fe.wpK (NoSp.of_all (by lit_decide)) (by lit_decide) (Q := fun _ => True)
      (WP.mono (combNegateT_ok (k := k σ) h.fe.fin.scr h.hc h.hj hp h.bits) fun t ⟨kt, _⟩ => ⟨kt, trivial⟩))
      fun t ⟨fe, kp, _⟩ => h.keep fe kp

/-- A step's trace, and what it leaves. -/
theorem combStepG_rel (hP : CombP P₀ bs) (j n c : Nat) :
    RelCT isa (Runs P₀ (StepG bs k j n c)) combStep
      (Runs P₀ fun σ t => (0 < c → StepG bs k j n (c - 1) σ t) ∧ ColG bs k j n σ t ∧ t.zf = some (decide (c = 0))) := by
  rw [combStep_tail]
  refine RelCT.seq (combAddG_rel hP j n c)
    (Runs.step (RelCT.taint (A := taint) (τr [.esp, .edi, .esi]) (fun _ _ h => agreeR (rs := [.esi]) hP
      (fun _ _ g => g.toCombG) (fun _ _ _ _ _ g₁ g₂ _ r hr => by rw [List.mem_singleton.mp hr, g₁.esi, g₂.esi]) h)
      (by taint_decide)) ?_)
  · -- The pointers down a comb.
    intro σ s h
    refine WP.mono (h.fe.wpR (NoSp.of_all (by lit_decide)) (by lit_decide) (rs := [.eax, .esi]) (by decide) (by decide)
      (Q := fun t => word t.mem (bs σ) BP = word s.mem (bs σ) BP - BitVec.ofNat 32 155 ∧
        word t.mem (bs σ) TP = word s.mem (bs σ) TP - BitVec.ofNat 32 1792 ∧ t.gpr .esi = BitVec.ofNat 32 c ∧
        t.zf = some (decide (c = 0)) ∧ Outside (bs σ) BP 8 s.mem t.mem)
      (WP.mono (combTail_ok h.fe.fin.scr h.hc h.esi) fun t ⟨w1, w2, e, z, kt, o⟩ => ⟨kt, w1, w2, e, z, o⟩))
      fun t ⟨fe, kt, w1, w2, e, z, o⟩ => ?_
    have ed : t.gpr .edi = s.gpr .edi := kt.1 _ (by decide)
    have col : ColG bs k j n σ t := ⟨⟨fe, kt.2.1.trans h.rd, h.bits.out o (by decide), h.tm⟩, h.hj,
      by rw [o.word (Or.inl (by decide)) (by decide)]; exact h.ptr,
      by rw [o.word (Or.inr (by decide)) (by decide), ed]; exact h.jb,
      by rw [o.word (Or.inr (by decide)) (by decide)]; exact h.jc⟩
    refine ⟨fun hc0 => ⟨col, by omega_using [h.hc], by rw [e]; congr 1; omega_using [hc0], ?_, ?_⟩, col, z⟩
    · rw [w1, h.bp, ed, show BITS + j + 155 * c = BITS + j + 155 * (c - 1) + 155 by omega_using [hc0]]
      exact sub_ofNat _ _ _
    · rw [w2, h.tp, show 1792 * c = 1792 * (c - 1) + 1792 by omega_using [hc0]]
      exact sub_ofNat _ _ _

/-- A column's trace. -/
theorem combColumnG_rel (hP : CombP P₀ bs) (j n : Nat) :
    RelCT isa (Runs P₀ (ColG bs k j n)) combColumn (Runs P₀ (ColG bs k j n)) := by
  rw [combColumn_head]
  refine RelCT.seq (Runs.step (G := StepG bs k j n 2) (RelCT.taint (A := taint) (τr [.esp, .edi])
      (fun _ _ h => agreeR (rs := []) hP (fun _ _ g => g.toCombG) (fun _ _ _ _ _ _ _ _ _ h => (List.not_mem_nil h).elim) h)
      (by taint_decide)) ?_)
    (RelCT.loop (M := isa) (fun m => Runs P₀ fun σ s => m < 3 ∧ StepG bs k j n m σ s) (fun m => ?_) 2 |>.mono
      (fun _ _ ⟨σ₁, σ₂, hp, f₁, f₂⟩ => ⟨σ₁, σ₂, hp, ⟨by decide, f₁⟩, ⟨by decide, f₂⟩⟩) fun _ _ h => h)
  · intro σ s h
    refine WP.mono (h.fe.wpR (NoSp.of_all (by lit_decide)) (by lit_decide) (rs := [.eax, .esi]) (by decide) (by decide)
      (Q := fun t => word t.mem (bs σ) BP = word s.mem (bs σ) JB + BitVec.ofNat 32 310 ∧
        word t.mem (bs σ) TP = word s.mem (bs σ) TPTR + BitVec.ofNat 32 3584 ∧ t.gpr .esi = BitVec.ofNat 32 3 ∧
        Outside (bs σ) BP 8 s.mem t.mem)
      (WP.mono (colHead_ok h.fe.fin.scr) fun t ⟨w1, w2, e, kt, o⟩ => ⟨kt, w1, w2, e, o⟩))
      fun t ⟨fe, kt, w1, w2, e, o⟩ => ?_
    have ed : t.gpr .edi = s.gpr .edi := kt.1 _ (by decide)
    refine ⟨⟨⟨fe, kt.2.1.trans h.rd, h.bits.out o (by decide), h.tm⟩, h.hj,
      by rw [o.word (Or.inl (by decide)) (by decide)]; exact h.ptr,
      by rw [o.word (Or.inr (by decide)) (by decide), ed]; exact h.jb,
      by rw [o.word (Or.inr (by decide)) (by decide)]; exact h.jc⟩, by decide, e, ?_, ?_⟩
    · rw [w1, h.jb, ed]; exact add_ofNat' _ _ _
    · rw [w2, h.ptr]
  · by_cases hm : m < 3
    case neg => exact fun _ _ _ _ _ _ ⟨_, _, _, f, _⟩ => absurd f.1 hm
    refine (combStepG_rel (bs := bs) (k := k) hP j n m).mono
      (fun _ _ ⟨σ₁, σ₂, hp, f₁, f₂⟩ => ⟨σ₁, σ₂, hp, f₁.2, f₂.2⟩) ?_
    rintro t₁ t₂ ⟨σ₁, σ₂, hp, ⟨r₁, g₁, z₁⟩, ⟨r₂, g₂, z₂⟩⟩
    rw [eval_ne z₁, eval_ne z₂]
    refine ⟨rfl, fun _ => ⟨σ₁, σ₂, hp, g₁, g₂⟩, fun hz => ?_⟩
    have h0 : m ≠ 0 := by simpa using hz
    exact ⟨m - 1, by omega_using [h0], σ₁, σ₂, hp, ⟨by omega_using [hm], r₁ (by omega_using [h0])⟩,
      ⟨by omega_using [hm], r₂ (by omega_using [h0])⟩⟩

/-- After the doubling and `JB` down, before column `m - 1`. -/
theorem colG_dbl (hP : CombP P₀ bs) {m : Nat} :
    RelCT isa (Runs P₀ (ColG bs k m m)) (field doubleOps) (Runs P₀ (ColG bs k m m)) := by
  rw [field, doubleFields_impl]
  exact Runs.step (ops_tr hP.hp (fun _ _ h => h.fe.fs) doubleFields) fun σ s h =>
    WP.mono (ops_FE h.fe doubleFields) fun t ⟨fe, kp, _⟩ => h.keep fe kp

private theorem dec_fact' : ∀ m < 31, 1 ≤ m →
    BitVec.ofNat 32 m - 1 = BitVec.ofNat 32 (m - 1) ∧ (BitVec.ofNat 32 m - 1 == 0) = decide (m - 1 = 0) := by
  decide

/-- `[d] := [d] - 1`, for `JB` or `JC`. -/
theorem decW_ok {σ s : State} {j n : Nat} (h : ColG bs k j n σ s) {d : Nat} (hd : d = JB ∨ d = JC) :
    WP isa (.block [ld .eax d, .alu .sub .eax (.imm 1), st .eax d]) s fun t =>
      FE bs σ t ∧ CombG bs k σ t ∧ word t.mem (bs σ) TPTR = σ.syms combSym ∧ t.gpr .edi = s.gpr .edi ∧
      word t.mem (bs σ) d = word s.mem (bs σ) d - 1 ∧ t.zf = some (word s.mem (bs σ) d - 1 == 0) ∧
      (∀ e, e = JB ∨ e = JC → e ≠ d → word t.mem (bs σ) e = word s.mem (bs σ) e) := by
  have hd8 : d + 4 ≤ 8192 := by rcases hd with rfl | rfl <;> decide
  have hd4 : TPTR + 4 ≤ d := by rcases hd with rfl | rfl <;> decide
  refine WP.mono (h.fe.wpR (NoSp.of_all (by rcases hd with rfl | rfl <;> lit_decide))
    (by rcases hd with rfl | rfl <;> lit_decide) (rs := [.eax]) (by decide) (by decide)
    (Q := fun t => word t.mem (bs σ) d = aluVal .sub (word s.mem (bs σ) d) 1 ∧
      t.zf = some (aluVal .sub (word s.mem (bs σ) d) 1 == 0) ∧ Outside (bs σ) d 4 s.mem t.mem)
    (WP.mono (aluWord_ok h.fe.fin.scr (Or.inr rfl) hd8 hd8 1) fun t ⟨w, z, kt, o, _⟩ => ⟨kt, w, z, o⟩))
    fun t ⟨fe, kt, w, z, o⟩ => ⟨fe, ⟨fe, kt.2.1.trans h.rd, h.bits.out o (by rcases hd with rfl | rfl <;> decide), h.tm⟩,
      by rw [o.word (Or.inl hd4) (by decide)]; exact h.ptr, kt.1 _ (by decide), w, z, fun e he hne => by
        rcases he with rfl | rfl <;> rcases hd with rfl | rfl <;>
          first | exact absurd rfl hne | exact o.word (Or.inr (by decide)) (by decide) | exact o.word (Or.inl (by decide)) (by decide)⟩

/-- The columns' trace. -/
theorem combRoundsG_rel (hP : CombP P₀ bs) :
    RelCT isa (Runs P₀ fun σ t => CombG bs k σ t ∧ word t.mem (bs σ) TPTR = σ.syms combSym) combRounds
      (Runs P₀ (CombG bs k)) := by
  rw [combRounds_eq]
  refine RelCT.seq (Runs.step (G := ColG bs k 30 30) (RelCT.taint (A := taint) (τr [.esp, .edi])
      (fun _ _ h => agreeR (rs := []) hP (fun _ _ g => g.1) (fun _ _ _ _ _ _ _ _ _ h => (List.not_mem_nil h).elim) h)
      (by taint_decide)) ?_)
    (RelCT.seq (combColumnG_rel hP 30 30)
      (RelCT.loop (M := isa) (fun m => Runs P₀ fun σ s => 1 ≤ m ∧ m ≤ 30 ∧ ColG bs k m m σ s) (fun m => ?_) 30 |>.mono
        (fun _ _ ⟨σ₁, σ₂, hp, f₁, f₂⟩ => ⟨σ₁, σ₂, hp, ⟨by decide, le_rfl, f₁⟩, ⟨by decide, le_rfl, f₂⟩⟩) fun _ _ h => h))
  · rintro σ s ⟨h, hp⟩
    refine WP.mono (h.fe.wpR (NoSp.of_all (by lit_decide)) (by lit_decide) (rs := [.eax]) (by decide) (by decide)
      (Q := fun t => word t.mem (bs σ) JB = s.gpr .edi + BitVec.ofNat 32 (BITS + 30) ∧
        word t.mem (bs σ) JC = BitVec.ofNat 32 30 ∧ Outside (bs σ) JB 8 s.mem t.mem)
      (WP.mono (roundsHead_ok h.fe.fin.scr) fun t ⟨w1, w2, kt, o⟩ => ⟨kt, w1, w2, o⟩))
      fun t ⟨fe, kt, w1, w2, o⟩ => ⟨⟨fe, kt.2.1.trans h.rd, h.bits.out o (by decide), h.tm⟩, by decide,
        by rw [o.word (Or.inl (by decide)) (by decide)]; exact hp, by rw [w1, kt.1 _ (by decide)], w2⟩
  · by_cases hm : 1 ≤ m ∧ m ≤ 30
    case neg => exact fun _ _ _ _ _ _ ⟨_, _, _, f, _⟩ => absurd ⟨f.1, f.2.1⟩ hm
    obtain ⟨hm1, hm30⟩ := hm
    -- The doubling.
    refine RelCT.seq ((colG_dbl (bs := bs) (k := k) (m := m) hP).mono
      (fun _ _ ⟨σ₁, σ₂, hp, f₁, f₂⟩ => ⟨σ₁, σ₂, hp, f₁.2.2, f₂.2.2⟩) fun _ _ h => h) ?_
    -- `JB` down.
    refine RelCT.seq (Runs.step (G := ColG bs k (m - 1) m) (RelCT.taint (A := taint) (τr [.esp, .edi])
      (fun _ _ h => agreeR (rs := []) hP (fun _ _ g => g.toCombG) (fun _ _ _ _ _ _ _ _ _ h => (List.not_mem_nil h).elim) h)
      (by taint_decide)) ?_) ?_
    · intro σ s h
      have ⟨d1, _⟩ := dec_fact' m (by omega_using [hm30]) hm1
      refine WP.mono (decW_ok h (Or.inl rfl)) fun t ⟨fe, g, p, ed, w, _, o⟩ => ⟨g, by omega_using [hm30], p, ?_, ?_⟩
      · rw [w, h.jb, ed, show BITS + m = BITS + (m - 1) + 1 by omega_using [hm1]]; exact sub_ofNat _ _ _
      · rw [o JC (Or.inr rfl) (by decide), h.jc]
    -- The column, then `JC` down.
    refine RelCT.seq (combColumnG_rel hP (m - 1) m) ?_
    refine Runs.then (G := fun σ t => CombG bs k σ t ∧ t.zf = some (decide (m - 1 = 0)) ∧
        (m - 1 ≠ 0 → ColG bs k (m - 1) (m - 1) σ t)) (fun _ _ h => h)
      (RelCT.taint (A := taint) (τr [.esp, .edi])
        (fun _ _ h => agreeR (rs := []) hP (fun _ _ g => g.toCombG) (fun _ _ _ _ _ _ _ _ _ h => (List.not_mem_nil h).elim) h)
        (by taint_decide)) ?_ ?_
    · intro σ s h
      have ⟨d1, d2⟩ := dec_fact' m (by omega_using [hm30]) hm1
      refine WP.mono (decW_ok h (Or.inr rfl)) fun t ⟨fe, g, p, ed, w, z, o⟩ => ⟨g, by rw [z, h.jc, d2], fun h0 =>
        ⟨g, by omega_using [h.hj], p, by rw [o JB (Or.inl rfl) (by decide), h.jb, ed], by rw [w, h.jc, d1]⟩⟩
    · rintro σ₁ σ₂ t₁ t₂ hp - ⟨g₁, z₁, c₁⟩ ⟨g₂, z₂, c₂⟩
      rw [eval_ne z₁, eval_ne z₂]
      refine ⟨rfl, fun _ => ⟨σ₁, σ₂, hp, g₁, g₂⟩, fun hz => ?_⟩
      have h0 : m - 1 ≠ 0 := by simpa using hz
      exact ⟨m - 1, by omega_using [hm1], σ₁, σ₂, hp, ⟨by omega_using [h0], by omega_using [hm30], c₁ h0⟩,
        ⟨by omega_using [h0], by omega_using [hm30], c₂ h0⟩⟩

/-- The address of the tables: the frame's word below `esp`, and the store. -/
theorem tblSetupG_rel (hP : CombP P₀ bs) : RelCT isa
    (Runs P₀ fun σ s => CombG bs k σ s ∧ s.syms combSym = σ.syms combSym) tblSetup
    (Runs P₀ fun σ t => CombG bs k σ t ∧ word t.mem (bs σ) TPTR = σ.syms combSym) := by
  have h4 : ∀ {σ s : State}, CombG bs k σ s → 4 ≤ (s.gpr .esp).toNat := fun h => Nat.le_trans (by decide) h.fe.fin.ctx.sp
  have hB : BITS = 3072 := rfl
  refine Runs.step (R := fun _ _ => True) ?_ fun σ s ⟨h, sy⟩ => ?_
  · unfold tblSetup
    have fr : RelCT isa (Runs P₀ fun σ s => CombG bs k σ s ∧ s.syms combSym = σ.syms combSym) (.frame (.symPush .eax combSym) (.block []) (.pop .ecx 1))
        (fun _ _ => True) := by
      rintro s t tr₁ tr₂ s' t' ⟨σ₁, σ₂, hp, ⟨f₁, -⟩, ⟨f₂, -⟩⟩ e₁ e₂
      exact ⟨by rw [symFrame_trace (h4 f₁) e₁, symFrame_trace (h4 f₂) e₂, f₁.fe.sp, f₂.fe.sp, (hP _ _ hp).2.1], trivial⟩
    refine RelCT.seq (Runs.step (G := fun σ t => (t.gpr .edi).setWidth 64 = bs σ) fr fun σ s ⟨h, _⟩ => ?_)
      (RelCT.taint (A := taint) (τr [.edi]) ?_ (by taint_decide))
    · exact WP.mono (symFrame_ok combSym s (h4 h)) fun t ht => by rw [ht.gpr _ (by decide)]; exact h.fe.fin.scr.edi
    · rintro s₁ s₂ ⟨σ₁, σ₂, hp, f₁, f₂⟩
      refine agree_regs fun r hr => ?_
      rw [List.mem_singleton.mp hr]
      exact BitVec.eq_of_toNat_eq (by
        have := congrArg BitVec.toNat (f₁.trans ((hP _ _ hp).1.trans f₂.symm))
        simpa only [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (BitVec.isLt _) (by decide : 2 ^ 32 ≤ 2 ^ 64))] using this)
  · refine WP.mono (h.fe.wp (NoSp.of_all (by lit_decide)) (by lit_decide)
      (Q := fun t => Keeps [.eax, .ecx] s t ∧ word t.mem (bs σ) TPTR = s.syms combSym ∧
        WsOut2 (bs σ) TPTR 4 TPTR 4 s.mem t.mem)
      (WP.mono (tblSetup_ok h.fe.fin.scr h.fe.fin.ctx) fun t ⟨kt, pt, ot⟩ =>
        ⟨⟨h.fe.fin.scr.of_keeps kt (by decide), h.fe.fin.ctx.keep (kt.1 _ (by decide))⟩, kt.1 _ (by decide), kt.2.2, kt, pt, ot⟩))
      fun t ⟨fe, kt, pt, ot⟩ => ?_
    refine ⟨⟨fe, kt.2.1.trans h.rd, fun q hq => ?_, h.tm⟩, pt.trans sy⟩
    rw [ot _ (by rw [ofs_off' _ (by omega_using [hq, hB])]; omega_using [hq, hB])
      (Or.inl (by rw [ofs_off' _ (by omega_using [hq, hB])]; simp only [TPTR]; omega_using [hq, hB]))
      (Or.inl (by rw [ofs_off' _ (by omega_using [hq, hB])]; simp only [TPTR]; omega_using [hq, hB]))]
    exact h.bits q hq

/-- The comb's trace. -/
theorem combBaseG_tr (hP : CombP P₀ bs) :
    RelCT isa (Runs P₀ fun σ s => CombG bs k σ s ∧ s.syms combSym = σ.syms combSym) combBase fun _ _ => True := by
  unfold combBase
  exact (RelCT.seq (tblSetupG_rel hP) (combRoundsG_rel hP)).mono (fun _ _ h => h) fun _ _ _ => trivial

end

/-! ## The whole function -/

theorem baseEntry_rel :
    RelCT isa (Runs BP₀ fun σ s => s = σ ∧ BasePre σ)
      baseEntry (Runs BP₀ BMid) := by
  refine Runs.step (RelCT.taint (A := taint) (scalarTaint 2 3) ?_ (by taint_decide))
    fun σ s ⟨e, h⟩ => by subst e; exact entry_stage h
  rintro s₁ s₂ ⟨σ₁, σ₂, hP, ⟨rfl, -⟩, ⟨rfl, -⟩⟩
  exact scalarBase_agree hP.1 hP.2.1 hP.2.2

theorem BP₀.combP : CombP BP₀ bsB := fun _ _ h => ⟨h.hp.1, h.hp.2, h.2.2.2.2.2.2⟩

theorem BMid.combG {σ s : State} (h : BMid σ s) : CombG bsB kB σ s ∧ s.syms combSym = σ.syms combSym :=
  ⟨⟨h.fe, h.rd, h.bits, fun _ fe hr => h.pre.tblMem fe hr⟩, congrFun h.syms _⟩

theorem comb_rel : RelCT isa (Runs BP₀ BMid) combBase (Runs BP₀ BL) :=
  Runs.step ((combBaseG_tr (bs := bsB) (k := kB) BP₀.combP).mono
      (fun _ _ ⟨σ₁, σ₂, hP, m₁, m₂⟩ => ⟨σ₁, σ₂, hP, m₁.combG, m₂.combG⟩) fun _ _ h => h)
    fun _ _ m => comb_stage m

theorem baseEncode_tr : RelCT isa (Runs BP₀ BL) baseEncode fun _ _ => True := by
  unfold baseEncode
  refine RelCT.seq (Runs.step (G := FE bsB)
    (rf_tr (fun _ _ h => h.hp) (fun _ _ h => h.fe.fs) invert_rel) ?_)
    (RelCT.seq (R := Runs BP₀ (FE bsB)) ?_ ?_)
  · intro σ s h
    exact WP.mono (h.fe.wp (NoSp.of_all (by lit_decide)) (by lit_decide) (Q := fun _ => True)
      (WP.mono (invert_ok h.fe.fin.scr h.fe.fin.ctx) fun t ⟨k, _⟩ =>
        ⟨⟨k.scr h.fe.fin.scr, k.ctx h.fe.fin.ctx⟩, k.regs.1 _ (by decide), k.regs.2.2, trivial⟩))
      fun t ⟨fe, _⟩ => fe
  · rw [encodeFields_impl]
    exact Runs.step (ops_tr (fun _ _ h => h.hp) (fun _ _ h => h.fs) encodeFields) fun σ s h =>
      WP.mono (ops_FE h encodeFields) fun t ⟨fe, _⟩ => fe
  · refine RelCT.taint (A := taint) (τa 16) ?_ (by taint_decide)
    rintro s₁ s₂ ⟨σ₁, σ₂, hP, f₁, f₂⟩
    have p₁ := BasePre.of hP.1
    have p₂ := BasePre.of hP.2.1
    have a := scalarBase_agree hP.1 hP.2.1 hP.2.2
    have wr : ∀ {σ : State}, BasePre σ → ∀ r ∈ σ.wr, Region.Disjoint ⟨(σ.gpr .esp).setWidth 64, 16⟩ r := by
      intro σ p r hr
      have := p.sp_fit
      rw [p.wr] at hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact VG.X86.Taint.frame_disjoint (n := 12) (by omega_using [this]) p.ret_out p.args_out
      · exact VG.X86.Taint.frame_disjoint (n := 12) (by omega_using [this]) p.ret_sc p.args_sc
    have ad : ∀ {σ : State}, BasePre σ → ∀ r ∈ σ.wr ++ [below (σ.gpr .esp) 20],
        (⟨argAddr σ 0, 16 - 4⟩ : Region).Disjoint r := by
      intro σ p r hr
      rw [p.wr, ← stkR_below p.sp_room] at hr
      simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact p.args_out
      · exact p.args_sc
      · exact p.stk_args.symm
    exact f₁.agreeA f₂ hP.hp.1 hP.hp.2 (by have := p₁.sp_fit; omega_using [this]) (by have := p₂.sp_fit; omega_using [this])
      (wr p₁) (wr p₂) (ad p₁) (ad p₂) fun k h4 hk => by
        have := a.argMem k h4 hk
        simpa only [scalarTaint, VG.X86.Taint.depth, Nat.zero_add] using this

theorem scalarBase_ct : ConstantTime isa scalarBaseLocal.pre scalarBaseLocal.pub scalarBase := by
  refine RelCT.constantTime (Q := fun _ _ => True)
    ((?_ : RelCT isa (Runs BP₀ fun σ s => s = σ ∧ BasePre σ) scalarBase fun _ _ => True).mono
      (fun s₁ s₂ h => ⟨s₁, s₂, h, ⟨rfl, BasePre.of h.1⟩, ⟨rfl, BasePre.of h.2.1⟩⟩) fun _ _ h => h)
  unfold scalarBase
  exact baseEntry_rel.seq (comb_rel.seq baseEncode_tr)

end VG.Proof.Ed448.X86
