module

import VerifiedGarbage.Proof.Dsa.X86.PowCorrect
import VerifiedGarbage.Proof.Framework.Sig
import VerifiedGarbage.Proof.Framework.Lit
public import VerifiedGarbage.Proof.Dsa.X86.Comb.Correct
public import VerifiedGarbage.Proof.Dsa.X86.Comb.Layout
public import VerifiedGarbage.Proof.Dsa.X86.PowEntry
public import VerifiedGarbage.Proof.Framework.RelCT
public import VerifiedGarbage.Proof.Mont.Words32
public import VerifiedGarbage.TCB.X86.Target
import VerifiedGarbage.Proof.Dsa.X86.TimingBlocks
import VerifiedGarbage.Proof.Framework.X86.RelCT
public import VerifiedGarbage.Proof.Dsa.X86.Comb.PublicBuildTiming
import VerifiedGarbage.Proof.Mont.X86.PowerInit
import VerifiedGarbage.Proof.Mont.WordsCanonical
import VerifiedGarbage.Proof.Mont.X86.ContextInit
import VerifiedGarbage.Proof.Mont.X86.ContextLayout
import VerifiedGarbage.Proof.Mont.X86.Instr
import VerifiedGarbage.Proof.Framework.Omega
public import VerifiedGarbage.Proof.Mont.X86.DynamicTiming
import VerifiedGarbage.Proof.Mont.X86.Words
import VerifiedGarbage.Proof.Dsa.X86.Comb.SelectTable
import VerifiedGarbage.Proof.Dsa.X86.Comb.Setup
import VerifiedGarbage.Proof.Mont.X86.CombBuild
import VerifiedGarbage.Proof.Dsa.X86.EntryTiming
import VerifiedGarbage.Proof.Framework.RelCTAssoc
public import VerifiedGarbage.Proof.Framework.X86.Taint
meta import VerifiedGarbage.Impl.Dsa.X86.Comb
meta import VerifiedGarbage.Impl.Mont.X86.CombPower
meta import VerifiedGarbage.Proof.Mont.X86.DynamicTiming
meta import VerifiedGarbage.Proof.Framework.X86.Taint
meta import VerifiedGarbage.Proof.Framework.RelCT
meta import VerifiedGarbage.Proof.Dsa.X86.Comb.Layout
public import VerifiedGarbage.Proof.Mont.X86.CombTableState
import VerifiedGarbage.Proof.Dsa.X86.Comb.PowerDigits
import VerifiedGarbage.Proof.Dsa.X86.Comb.PublicSelectTiming
public import VerifiedGarbage.Proof.Dsa.X86.Comb.PowerFrame
meta import VerifiedGarbage.Proof.Mont.Words32

/-! # The trace of the comb helpers

Two runs of a helper leak the same trace from the same stack pointer `sp`,
whose 96 bytes below lie apart from the working space (`CallRoom`). The runs
are related a piece at a time (`PublicBuildTiming.lean`): the code between
products by the taint analysis, and each product by `Pow.mul_relCT`, from what
each run says of itself. Every value in the working space is secret to the
private helper; the public helper's exponent is public, so the index of each
of its table lookups is.
-/

@[expose] public section
namespace VG.Proof.Dsa.X86.Comb
open VG VG.X86 VG.X86.Wp VG.Impl.Dsa.X86.Comb VG.Impl.Mont.X86 VG.Impl.Mont.X86.Dynamic
open VG.Proof.Mont VG.Proof.Mont.X86 VG.Proof.Mont.X86.Dynamic
open VG.Proof.Mont.X86.Comb (TableAt)
open VG.Proof.Dsa.X86.Pow (Both relCT_both MulIn OutsS)

section
variable {n e : Nat} {base : Addr} {sp : BitVec 32}

/-- The setup: the seed, its branch on the modulus's top word, which is
public, then six squares, each a call. -/
theorem setup_relCT (h : Supported n e) (R : CallRoom sp base (layout n e).size) (m : Nat)
    (hm : 1<m) (odd : m%2=1) :
    RelCT isa (Both fun u => Scr u base (layout n e).size ∧ u.gpr .esp = sp ∧ wordsVal u.mem base (slot n 0) n = m)
      (setup n) (fun _ _ => True) := by
  have shape : 5 ≤ n ∧ contextBytes n ≤ (layout n e).size ∧ 128*n<2^32 := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  unfold setup
  refine RelCT.seq (R := Both fun u => ∃ k, SqRun n 4 0 base sp (layout n e).size (fun _ => True) k u) ?_ ?_
  · refine relCT_both ((VG.Proof.Dsa.X86.Pow.seed_relCT (n := n) (base := base) (sp := sp) (size := (layout n e).size)
      (m := m) (by omega_using [shape])).mono (fun s t ⟨⟨S,es,M⟩,⟨T,et,N⟩⟩ =>
        ⟨⟨S,R,es,shape.2.1,M,hm,odd⟩,⟨T,R,et,shape.2.1,N,hm,odd⟩⟩) fun _ _ _ => trivial) ?_
    rintro u ⟨S,es,M⟩
    refine WP.mono (seed_ok S (by omega_using [shape]) shape.2.2 shape.2.1 M hm odd) fun v ⟨Cv,_,Xv,_,Kv⟩ =>
      ⟨(v.gpr .esi).toNat,m,Cv,(Kv.1 _ (by decide)).trans es,by rw [Xv]; exact Nat.mod_lt _ (by omega_using [hm]),
        trivial,by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]⟩
  · change RelCT isa _ (repeatSquaresWith (VG.Impl.Dsa.X86.Pow.mul n 4 4 4) 6) _
    exact (squares_relCT R shape.1 (o := 4) (d := 0) (by decide) (by decide)
      (by simp only [VG.Proof.Dsa.X86.Pow.slot_lin]; omega_using []) (by decide) (by decide)).mono
      (fun _ _ h => h) fun _ _ _ => trivial

/-- What the power needs of a run: the context, the table, and, where
`pub`, the exponent `x`. -/
def PowIn (n e : Nat) (base : Addr) (sp : BitVec 32) (pub : Bool) (x : Nat) (u : State) : Prop :=
  ∃ m g, Context n m base (layout n e).size u ∧ u.gpr .esp = sp ∧
    TableAt n (context n) m g (32*e) base (fun _ => True) u.mem ∧ (pub = true → val32 u.mem base (slot n 8) e = x)

/-- A run of the power's loop after `i` iterations. -/
def PowLoop (n e : Nat) (base : Addr) (sp : BitVec 32) (pub : Bool) (x₀ i : Nat) (u : State) : Prop :=
  ∃ m g x u₀, (pub = true → x = x₀) ∧ u₀.gpr .esp = sp ∧ PowerLoop n e m g x i base u₀ u

/-- The digits: the square, by a call, then the code that reads the digit. -/
theorem powerDigits_trace (h : Supported n e) (R : CallRoom sp base (layout n e).size) {pub : Bool} {x₀ i : Nat} :
    RelCT isa (Both (PowLoop n e base sp pub x₀ i)) (VG.Impl.Mont.X86.Comb.powerDigits (VG.Impl.Dsa.X86.Pow.mul n) n e)
      (fun _ _ => True) := by
  have hn : 5 ≤ n := by rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  unfold VG.Impl.Mont.X86.Comb.powerDigits VG.Impl.Mont.X86.Comb.seq
  simp only [List.foldr_cons,List.foldr_nil]
  refine RelCT.seq (R := Both fun u => Scr u base (layout n e).size) (cb_mul hn (o := 6) (a := 6) (b := 6)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun u ⟨m,g,x,u₀,_,e₀,I⟩ => ⟨_,m,I.ctx,R,I.esp.trans e₀,by
      rw [I.acc]; exact Nat.mod_lt _ (by have := I.ctx.gt_one; omega_using [this])⟩)
    fun u ⟨m,g,x,u₀,_,e₀,I⟩ => WP.mono (VG.Proof.Mont.X86.Comb.mul_ok I.ctx ((I.esp.trans e₀) ▸ R) hn
      (o := 6) (a := 6) (b := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by rw [I.acc]; exact Nat.mod_lt _ (by have := I.ctx.gt_one; omega_using [this]))) fun v ⟨Cv,_⟩ => Cv.scr) ?_
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    exact RelCT.taint (A := taint) (workspaceTaint false) (fun s t ⟨S,T⟩ => agree0 S T) (by taint_decide)

/-- After the lookup: slot 7 below the modulus, the count unchanged. -/
def LookOut (n e : Nat) (base : Addr) (sp : BitVec 32) (i : Nat) (u : State) : Prop :=
  ∃ m, Context n m base (layout n e).size u ∧ u.gpr .esp = sp ∧ wordsVal u.mem base (slot n 7) n < m ∧
    u.gpr .esi = BitVec.ofNat 32 (rows e - i)

theorem powerLookup_trace (h : Supported n e) (R : CallRoom sp base (layout n e).size) (pub : Bool) {x₀ i : Nat} :
    RelCT isa (Both (PowLoop n e base sp pub x₀ i))
      (VG.Impl.Mont.X86.Comb.powerLookup (VG.Impl.Dsa.X86.Pow.mul n) n e (context n) pub) (fun _ _ => True) := by
  unfold VG.Impl.Mont.X86.Comb.powerLookup VG.Impl.Mont.X86.Comb.seq
  simp only [List.foldr_cons,List.foldr_nil]
  cases pub with
  | true =>
    simp only [ite_true]
    refine RelCT.seq (R := Both fun u => Scr u base (layout n e).size ∧
      w32 u.mem base 4 = VG.Proof.Mont.X86.Comb.partialDigit (rows e) (x₀*2^i%2^(32*expWords e)) 5)
      (relCT_both (powerDigits_trace h R) fun u ⟨m,g,x,u₀,hx,e₀,I⟩ =>
        WP.mono (powerDigits_ok h I.ctx ((I.esp.trans e₀) ▸ R) I.table I.acc) fun v ⟨Cv,_,_,_,Wv,_⟩ =>
          ⟨Cv.scr,by rw [Wv,I.exp,hx rfl]⟩) ?_
    exact RelCT.seq ((publicSelect_relCT base _ _ _ _ (power_bounds h).2.2.2.2.2.2).mono
      (fun s t ⟨⟨S,Ws⟩,⟨T,Wt⟩⟩ => ⟨S,T,Ws.trans Wt.symm⟩) fun _ _ _ => trivial) (RelCT.block_nil fun _ _ _ => trivial)
  | false =>
    simp only [Bool.false_eq_true,ite_false]
    refine RelCT.seq (R := Both fun u => Scr u base (layout n e).size)
      (relCT_both (powerDigits_trace h R) fun u ⟨m,g,x,u₀,_,e₀,I⟩ =>
        WP.mono (powerDigits_ok h I.ctx ((I.esp.trans e₀) ▸ R) I.table I.acc) fun v ⟨Cv,_⟩ => Cv.scr) ?_
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      exact RelCT.taint (A := taint) (workspaceTaint false) (fun s t ⟨S,T⟩ => agree0 S T) (by taint_decide)

theorem powerStep_trace (h : Supported n e) (R : CallRoom sp base (layout n e).size) (pub : Bool) {x₀ i : Nat} :
    RelCT isa (Both (PowLoop n e base sp pub x₀ i))
      (VG.Impl.Mont.X86.Comb.powerStep (VG.Impl.Dsa.X86.Pow.mul n) n e (context n) pub) (fun _ _ => True) := by
  have hn : 5 ≤ n := by rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  unfold VG.Impl.Mont.X86.Comb.powerStep VG.Impl.Mont.X86.Comb.seq
  simp only [List.foldr_cons,List.foldr_nil]
  refine RelCT.seq (R := Both (LookOut n e base sp i)) (relCT_both (powerLookup_trace h R pub)
    fun u ⟨m,g,x,u₀,_,e₀,I⟩ => WP.mono (powerLookup_ok h pub I.ctx ((I.esp.trans e₀) ▸ R) I.table I.acc)
      fun v ⟨Cv,_,_,Bv,_,_,Kv⟩ => ⟨m,Cv,(Kv.1 _ (by decide)).trans (I.esp.trans e₀),
        by rw [Bv]; exact Nat.mod_lt _ (by have := Cv.gt_one; omega_using [this]),(Kv.1 .esi (by decide)).trans I.count⟩) ?_
  refine RelCT.seq (R := Both fun u => Scr u base (layout n e).size ∧ u.gpr .esi = BitVec.ofNat 32 (rows e - i))
    (cb_mul hn (o := 6) (a := 6) (b := 7) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun u ⟨m,C,es,B,_⟩ => ⟨_,m,C,R,es,B⟩) fun u ⟨m,C,es,B,K⟩ =>
        WP.mono (VG.Proof.Mont.X86.Comb.mul_ok C (es ▸ R) hn (o := 6) (a := 6) (b := 7) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) B) fun v ⟨Cv,Kv,_⟩ => ⟨Cv.scr,(Kv.1 .esi (by decide)).trans K⟩) ?_
  exact RelCT.taint (A := taint) (workspaceTaint true) (fun s t ⟨S,T⟩ => agree1 S.1 T.1 S.2 T.2) (by taint_decide)

theorem powerInit_check (h : Supported n e) :
    ∃ hint, (VG.Taint.check taint (workspaceTaint false) (VG.Impl.Mont.X86.Comb.powerInit n e (context n)) hint).map
      (taint.le (workspaceTaint false))=some true := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> exact ⟨_, by taint_decide⟩

/-- The power: its start, the loop and the decoding, each product a call. -/
theorem power_relCT (h : Supported n e) (R : CallRoom sp base (layout n e).size) (pub : Bool) (x₀ : Nat) :
    RelCT isa (Both (PowIn n e base sp pub x₀))
      (VG.Impl.Mont.X86.Comb.combPower (VG.Impl.Dsa.X86.Pow.mul n) n e (context n) pub) (fun _ _ => True) := by
  have hn : 5 ≤ n := by rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  have b7 := (table_layout h).slot (i := 7) (by decide)
  have bd := (table_layout h).bound
  have s07 := slot_le (n := n) (i := 0) (j := 7) (by decide)
  simp only [stride] at s07
  unfold VG.Impl.Mont.X86.Comb.combPower VG.Impl.Mont.X86.Comb.seq
  simp only [List.foldr_cons,List.foldr_nil]
  obtain ⟨hint,check⟩ : ∃ hint, (VG.Taint.check taint (workspaceTaint false)
      (VG.Impl.Mont.X86.Comb.powerInit n e (context n)) hint).isSome = true := by
    obtain ⟨hint,H⟩ := powerInit_check h
    obtain ⟨τ,H',_⟩ := Option.map_eq_some_iff.mp H
    exact ⟨hint,by rw [H']; rfl⟩
  refine RelCT.seq (R := Both (PowLoop n e base sp pub x₀ 0)) (cb_taint (hc := hint)
    (fun s t ⟨_,_,S,_⟩ ⟨_,_,T,_⟩ => agree0 S.scr T.scr) check fun u ⟨m,g,C,es,T,X⟩ =>
      WP.mono (powerInit_ok h C T) fun v ⟨Cv,Tv,Av,Xv,Iv,_,Kv⟩ =>
        ⟨m,g,val32 u.mem base (slot n 8) e,v,fun hp => X hp,(Kv.1 _ (by decide)).trans es,
          powerLoop_initial h Cv (((Kv.1 _ (by decide)).trans es) ▸ R) Tv Av Xv (val32_lt _ _ _ _) Iv⟩) ?_
  refine RelCT.seq (VG.Proof.Bignum.X86.CrtRt.relCT_countLoop (N := rows e) (power_bounds h).1
    (I := PowLoop n e base sp pub x₀) fun j hj => relCT_both (powerStep_trace h R pub)
      fun u ⟨m,g,x,u₀,hx,e₀,I⟩ => WP.mono (powerLoop_step h pub hj I) fun v ⟨Iv,Zv⟩ => ⟨⟨m,g,x,u₀,hx,e₀,Iv⟩,Zv⟩) ?_
  refine RelCT.seq (R := Both fun u => ∃ m, Context n m base (layout n e).size u ∧ u.gpr .esp = sp ∧
      wordsVal u.mem base (slot n 7) n = 1)
    (cb_taint (σ := workspaceTaint false) (hc := oneHint false) (fun s t ⟨_,_,_,_,_,_,S⟩ ⟨_,_,_,_,_,_,T⟩ => agree0 S.ctx.scr T.ctx.scr)
      (by rw [one_check]; rfl) ?_) ?_
  · rintro u ⟨m,g,x,u₀,_,e₀,I⟩
    refine WP.mono (one_ok I.ctx.scr (by omega_using [hn]) (by omega_using [b7, bd])) fun v ⟨Ov,Vv,Kv⟩ =>
      ⟨m,I.ctx.outside_keep Kv (by decide) (by decide) Ov (.inl (by omega_using [s07]))
        (by have := slot_header n 7; omega_using [s07]),(Kv.1 _ (by decide)).trans (I.esp.trans e₀),Vv⟩
  refine RelCT.seq (cb_mul hn (o := 6) (a := 6) (b := 7) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (F := fun _ => True) (fun u ⟨m,C,es,O⟩ => ⟨_,m,C,R,es,by rw [O]; exact C.gt_one⟩) fun u ⟨m,C,es,O⟩ =>
      WP.mono (VG.Proof.Mont.X86.Comb.mul_ok C (es ▸ R) hn (o := 6) (a := 6) (b := 7) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by rw [O]; exact C.gt_one)) fun _ _ => trivial) ?_
  exact RelCT.block_nil fun _ _ _ => trivial

/-- What the private helper needs of a run: its modulus and the retained context. -/
def PrivIn (n e : Nat) (base : Addr) (mem : Mem) : Prop :=
  ∃ m, wordsVal mem base (slot n 0) n = m ∧ 1 < m ∧ m % 2 = 1 ∧
    canonical n e m (wordsVal mem base (slot n 5) n) base mem

theorem private_core_relCT (h : Supported n e) (R : CallRoom sp base (layout n e).size) :
    RelCT isa (Both fun u => Scr u base (layout n e).size ∧ u.gpr .esp = sp ∧ PrivIn n e base u.mem)
      (core false n e) (fun _ _ => True) := by
  have L := table_layout h
  have size : contextBytes n≤(layout n e).size := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  unfold core
  simp only [Bool.false_eq_true,ite_false]
  refine RelCT.seq (R := Both (PowIn n e base sp false 0)) (cb_taint (σ := workspaceTaint false)
    (hc := .seq (workspaceTaint false) (.block []) (oneHint false))
    (fun s t ⟨S,_⟩ ⟨T,_⟩ => agree0 S T) ((congrArg Option.isSome (VG.Proof.Dsa.X86.Pow.contextStart_check n)).trans rfl) ?_) (power_relCT h R false 0)
  rintro u ⟨S,es,m,hv,hm,odd,H⟩
  have T : TableAt n (context n) m (wordsVal u.mem base (slot n 5) n) (32*e) base (fun _ => True) u.mem :=
    VG.Proof.Mont.X86.Comb.table_of_context (L := layout n e) (by omega_using [hm])
      (hv ▸ wordsVal_lt u.mem base (slot n 0) n) H
  refine WP.mono (contextStart_ok S L.positive size hv hm odd) fun v ⟨Cv,_,Ov,Kv⟩ =>
    ⟨m,_,Cv,(Kv.1 _ (by decide)).trans es,T.outs L S Ov (by
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide),fun hp => Bool.noConfusion hp⟩

structure PublicCoreInput (n e m g x : Nat) (base : Addr) (s : State) : Prop where
  scr : Scr s base (layout n e).size
  modulus : wordsVal s.mem base (slot n 0) n=m
  generator : wordsVal s.mem base (slot n 5) n=g
  exponent : val32 s.mem base (slot n 8) e=x

theorem publicCore_relCT (h : Supported n e) (R : CallRoom sp base (layout n e).size) (m g x : Nat)
    (hm : 1<m) (odd : m%2=1) :
    RelCT isa (Both fun u => PublicCoreInput n e m g x base u ∧ u.gpr .esp = sp)
      (core true n e) (fun _ _ => True) := by
  have shape : 128*n<2^32 ∧ 5 ≤ n := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  have L := table_layout h
  let B := fun (u : State) => (PublicBuildInput n e m g base u ∧ u.gpr .esp = sp) ∧ val32 u.mem base (slot n 8) e=x
  unfold core
  simp only [ite_true]
  refine RelCT.seq (R := Both (PowIn n e base sp true x)) (RelCT.seq (R := Both B) ?_ ?_) (power_relCT h R true x)
  · refine relCT_both ((setup_relCT h R m hm odd).mono (fun s t ⟨⟨S,es⟩,⟨T,et⟩⟩ =>
      ⟨⟨S.scr,es,S.modulus⟩,⟨T.scr,et,T.modulus⟩⟩) fun _ _ h => h) ?_
    rintro u ⟨U,eu⟩
    refine WP.mono (setup_ok U.scr (eu ▸ R) shape.2 shape.1 (by have := L.apart; have := L.bound; omega)
      U.modulus hm odd) fun v ⟨C,R2,O,K⟩ => ?_
    have nw := U.scr.nowrap
    have G : wordsVal v.mem base (slot n 5) n=g := by
      rw [wordsVal_eq_val32,O.val32 (eu ▸ R) nw (by
        rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide) (by
        rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide),←wordsVal_eq_val32,U.generator]
    have X : val32 v.mem base (slot n 8) e=x := (O.val32 (eu ▸ R) nw (by
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide) (by
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide)).trans U.exponent
    exact ⟨⟨⟨C,R2,G⟩,(K.1 _ (by decide)).trans eu⟩,X⟩
  · refine relCT_both ((publicBuild_relCT h base sp R m g).mono (fun s t ⟨S,T⟩ => ⟨S.1,T.1⟩) fun _ _ h => h) ?_
    rintro u ⟨⟨U,eu⟩,X⟩
    refine WP.mono (VG.Proof.Mont.X86.Comb.build_ok L U.ctx (eu ▸ R) shape.2 U.r2 (power_bounds h).1 (power_bounds h).2.1)
      fun v ⟨C,_,_,T,O,K⟩ => ?_
    rw [U.generator] at T
    refine ⟨m,g,C,(K.1 _ (by decide)).trans eu,T,fun _ => (O.val32 (eu ▸ R) U.ctx.scr.nowrap (by
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide) (by
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide)).trans X⟩

end

theorem save_relCT :
    RelCT isa (fun s t => s.gpr .esp=t.gpr .esp ∧ arg s 0=arg t 0 ∧
      readSrc s (.mem (VG.Impl.Mont.X86.at_ .esp 4))=some (arg s 0) ∧
      readSrc t (.mem (VG.Impl.Mont.X86.at_ .esp 4))=some (arg t 0))
      (.block VG.Impl.Dsa.X86.Pow.save) (VG.X86.Taint.Agree (workspaceTaint false)) := by
  unfold VG.Impl.Dsa.X86.Pow.save
  rw [List.append_assoc]
  exact RelCT.block_append (RelCT.seq (scratchArgument_relCT 0)
    (checkedProgramChange (σ := workspaceTaint false) (hint := .block []) rfl rfl))

/-- A number of the working space from offset 24 keeps its value across the save. -/
theorem save_keeps {n e : Nat} {base : Addr} {s : State} (h : Supported n e) (E : Pow.Entry s base (layout n e).size) :
    WP isa (.block VG.Impl.Dsa.X86.Pow.save) s fun u => Scr u base (layout n e).size ∧ u.gpr .esp = s.gpr .esp ∧
      (∀ {d k : Nat}, 24≤d → d+4*k≤2^64 → val32 u.mem base d k=val32 s.mem base d k) ∧
      (∀ {d k : Nat}, 24≤d → d+8*k≤2^64 → wordsVal u.mem base d k=wordsVal s.mem base d k) := by
  have hz24 : 24≤(layout n e).size := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  exact WP.mono (Pow.save_ok E hz24) fun u ⟨Su,_,Ou,Ku⟩ =>
    ⟨Su,Ku.1 _ (by decide),fun hd hk => Ou.val32 (by omega_using [hd]) hk,
      fun hd hk => Ou.wordsVal (.inr (by omega_using [hd])) hk⟩

theorem privIn_save {n e : Nat} {base : Addr} {m₁ m₂ : Mem} (h : Supported n e)
    (W : ∀ {d k : Nat}, 24≤d → d+8*k≤(layout n e).size → wordsVal m₂ base d k=wordsVal m₁ base d k)
    (P : PrivIn n e base m₁) : PrivIn n e base m₂ := by
  obtain ⟨m,hv,hm,odd,H⟩ := P
  have bounds : 24≤slot n 0 ∧ slot n 0+8*n≤(layout n e).size ∧ 24≤slot n 5 ∧ slot n 5+8*n≤(layout n e).size ∧
      24≤context n ∧ context n+8*Proof.Dsa.FixedBaseComb.contextWords (layout n e)≤(layout n e).size := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  have G := W bounds.2.2.1 bounds.2.2.2.1
  refine ⟨m,(W bounds.1 bounds.2.1).trans hv,hm,odd,?_⟩
  unfold canonical at H ⊢
  rw [G,wordsAt_canonical,W bounds.2.2.2.2.1 bounds.2.2.2.2.2,←wordsAt_canonical]
  exact H

def BodyPre (n e : Nat) (base : Addr) (sp : BitVec 32) (s t : State) : Prop :=
  s.gpr .esp=sp ∧ t.gpr .esp=sp ∧ arg s 0=arg t 0 ∧
  readSrc s (.mem (VG.Impl.Mont.X86.at_ .esp 4))=some (arg s 0) ∧
  readSrc t (.mem (VG.Impl.Mont.X86.at_ .esp 4))=some (arg t 0) ∧
  Pow.Entry s base (layout n e).size ∧ Pow.Entry t base (layout n e).size

theorem restore_relCT {n e : Nat} {base : Addr} :
    RelCT isa (Both fun u => Scr u base (layout n e).size) (.block VG.Impl.Dsa.X86.Pow.restore) (fun _ _ => True) :=
  RelCT.taint (A := taint) (workspaceTaint false) (fun _ _ h => agree0 h.1 h.2) (hc := .block []) rfl

theorem private_body_relCT {n e : Nat} (h : Supported n e) (base : Addr) (sp : BitVec 32)
    (R : CallRoom sp base (layout n e).size) :
    RelCT isa (fun s t => BodyPre n e base sp s t ∧ PrivIn n e base s.mem ∧ PrivIn n e base t.mem)
      (body false n e) (fun _ _ => True) := by
  unfold body
  refine RelCT.seq (R := Both fun u => Scr u base (layout n e).size ∧ u.gpr .esp = sp ∧ PrivIn n e base u.mem) ?_
    (RelCT.seq (R := Both fun u => Scr u base (layout n e).size) (relCT_both (private_core_relCT h R)
      fun u ⟨S,eu,m,hv,hm,odd,H⟩ => WP.mono (private_core_ok h S (eu ▸ R) hv hm odd H) fun v ⟨_,_,K⟩ =>
        S.of_keeps K (by decide)) restore_relCT)
  intro s t tr ur sf tf ⟨⟨es,et,A,Rs,Rt,Es,Et⟩,Ps,Pt⟩ E F
  obtain ⟨S,eS,_,WS⟩ := wp_result (save_keeps h Es) E
  obtain ⟨T,eT,_,WT⟩ := wp_result (save_keeps h Et) F
  have nw := Es.nowrap
  exact ⟨(save_relCT _ _ _ _ _ _ ⟨es.trans et.symm,A,Rs,Rt⟩ E F).1,
    ⟨S,eS.trans es,privIn_save h (fun hd hk => WS hd (by omega_using [hk, nw])) Ps⟩,
    ⟨T,eT.trans et,privIn_save h (fun hd hk => WT hd (by have := Et.nowrap; omega_using [hk, this])) Pt⟩⟩

def PublicValues (n e m g x : Nat) (base : Addr) (mem : Mem) : Prop :=
  wordsVal mem base (slot n 0) n=m ∧ wordsVal mem base (slot n 5) n=g ∧ val32 mem base (slot n 8) e=x

theorem publicBody_relCT {n e : Nat} (h : Supported n e) (base : Addr) (sp : BitVec 32)
    (R : CallRoom sp base (layout n e).size) (m g x : Nat) (hm : 1<m) (odd : m%2=1) :
    RelCT isa (fun s t => BodyPre n e base sp s t ∧ PublicValues n e m g x base s.mem ∧ PublicValues n e m g x base t.mem)
      (body true n e) (fun _ _ => True) := by
  have bounds : 24≤slot n 0 ∧ slot n 0+8*n≤2^64 ∧ 24≤slot n 5 ∧ slot n 5+8*n≤2^64 ∧
      24≤slot n 8 ∧ slot n 8+4*e≤2^64 := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  unfold body
  refine RelCT.seq (R := Both fun u => PublicCoreInput n e m g x base u ∧ u.gpr .esp = sp) ?_
    (RelCT.seq (R := Both fun u => Scr u base (layout n e).size) (relCT_both (publicCore_relCT h R m g x hm odd)
      fun u ⟨U,eu⟩ => WP.mono (prepare_core_ok h U.scr (eu ▸ R) U.modulus hm odd) fun v ⟨_,_,_,K⟩ =>
        U.scr.of_keeps K (by decide)) restore_relCT)
  intro s t tr ur sf tf ⟨⟨es,et,A,Rs,Rt,Es,Et⟩,⟨Ms,Gs,Xs⟩,⟨Mt,Gt,Xt⟩⟩ E F
  obtain ⟨S,eS,VS,WS⟩ := wp_result (save_keeps h Es) E
  obtain ⟨T,eT,VT,WT⟩ := wp_result (save_keeps h Et) F
  exact ⟨(save_relCT _ _ _ _ _ _ ⟨es.trans et.symm,A,Rs,Rt⟩ E F).1,
    ⟨⟨S,(WS bounds.1 bounds.2.1).trans Ms,(WS bounds.2.2.1 bounds.2.2.2.1).trans Gs,
      (VS bounds.2.2.2.2.1 bounds.2.2.2.2.2).trans Xs⟩,eS.trans es⟩,
    ⟨⟨T,(WT bounds.1 bounds.2.1).trans Mt,(WT bounds.2.2.1 bounds.2.2.2.1).trans Gt,
      (VT bounds.2.2.2.2.1 bounds.2.2.2.2.2).trans Xt⟩,eT.trans et⟩⟩

/-- A run of a helper is the run of the helper in its own working space. -/
theorem narrowRun {n e m size : Nat} {base : Addr} {s t : State} {tr : List Leak}
    (h : Supported n e) (prepare : Bool) (E : Pow.Entry s base size) (R : CallRoom (s.gpr .esp) base size)
    (hz : (layout n e).size≤size)
    (hv : wordsVal s.mem base (slot n 0) n=m) (hm : 1<m) (odd : m%2=1)
    (H : prepare=false → canonical n e m (wordsVal s.mem base (slot n 5) n) base s.mem)
    (run : Exec isa (body prepare n e) s tr t) :
    ∃ u, Exec isa (body prepare n e) (narrowState n e base s) tr u := by
  obtain ⟨En,Rd,W⟩ := narrowResources E hz
  have Rn : CallRoom ((narrowState n e base s).gpr .esp) base (layout n e).size :=
    ⟨R.low, fun x h₁ h₂ => R.apart x h₁ (by simp only [Region.Contains] at h₂ ⊢; omega_using [h₂, hz])⟩
  obtain ⟨trace,u,Run,_⟩ := body_ok h prepare En Rn hv hm odd H
  obtain ⟨rfl,_⟩ := Exec.det run (regionModel.inline Run Rd W).1
  exact ⟨u,Run⟩

end VG.Proof.Dsa.X86.Comb
