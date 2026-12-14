module

public import VerifiedGarbage.Impl.Mont.X86.CombTable
public import VerifiedGarbage.Proof.Dsa.X86.Comb.Layout
public import VerifiedGarbage.Proof.Dsa.X86.Comb.PowerFrame
public import VerifiedGarbage.Proof.Bignum.X86.CrtRt.TimeBase
public import VerifiedGarbage.Proof.Framework.RelCT
public import VerifiedGarbage.Proof.Mont.Words32
public import VerifiedGarbage.Proof.Mont.X86.CombBuild
public import VerifiedGarbage.Proof.Mont.X86.CombColumns
public import VerifiedGarbage.Proof.Mont.X86.ContextFrame
public import VerifiedGarbage.Proof.Mont.X86.DynamicTiming
public import VerifiedGarbage.Proof.Mont.X86.Words
import Init.Prelude
import VerifiedGarbage.Proof.Bignum.Math
import VerifiedGarbage.Proof.Dsa.X86.Comb.PublicSelectTiming
import VerifiedGarbage.Proof.Dsa.X86.Comb.SelectTable
import VerifiedGarbage.Proof.Dsa.X86.TimingBlocks
import VerifiedGarbage.Proof.Framework.RelCTAssoc
import VerifiedGarbage.Proof.Framework.X86.RelCT
import VerifiedGarbage.Proof.Mont.X86.CombAccess
import VerifiedGarbage.Proof.Mont.X86.ContextLayout
import VerifiedGarbage.Proof.Mont.X86.PowerInit
import VerifiedGarbage.Proof.Mont.X86.Instr
import VerifiedGarbage.Proof.Framework.Omega
meta import VerifiedGarbage.Impl.Dsa.X86.Comb
meta import VerifiedGarbage.Impl.Mont.X86.CombTable
meta import VerifiedGarbage.Proof.Dsa.X86.Comb.Layout
meta import VerifiedGarbage.Proof.Dsa.X86.Comb.PowerFrame
meta import VerifiedGarbage.Proof.Framework.RelCT
meta import VerifiedGarbage.Proof.Framework.X86.Taint
meta import VerifiedGarbage.Proof.Mont.Words32
meta import VerifiedGarbage.Proof.Mont.X86.ContextFrame
meta import VerifiedGarbage.Proof.Mont.X86.DynamicTiming
meta import VerifiedGarbage.Proof.Mont.X86.Words

/-! Column construction indexes only the public single-tooth entries. -/

@[expose] public section
namespace VG.Proof.Dsa.X86.Comb
open VG VG.X86 VG.Impl.Dsa.X86.Comb VG.Impl.Mont.X86 VG.Impl.Mont.X86.Dynamic
open VG.Proof.Mont VG.Proof.Mont.X86 VG.Proof.Mont.X86.Dynamic
open VG.Proof.Dsa.X86.Pow (Both relCT_both MulIn OutsS)
open VG.Proof.Mont.X86.Comb (Columns)

def columnIndex : VG.X86.Taint.T := { regs := .ofList [.edi,.esi], flags := false }


/-! #### Pieces of two runs

Two runs of a helper are related a piece at a time: the code between products
by the taint analysis, from what each run says of `edi` (and `esi`), and each
product by `Pow.mul_relCT`, from the call's needs in each run (`MulIn`). -/

theorem agree0 {s t : State} {base : Addr} {a b : Nat} (S : Scr s base a) (T : Scr t base b) :
    VG.X86.Taint.Agree (workspaceTaint false) s t :=
  agree_regs (rs := [.edi]) fun r hr => by
    obtain rfl := List.mem_singleton.mp hr
    exact BitVec.eq_of_toNat_eq (S.edi_toNat.trans T.edi_toNat.symm)

theorem agree1 {s t : State} {base : Addr} {a b : Nat} {v : BitVec 32} (S : Scr s base a) (T : Scr t base b)
    (hs : s.gpr .esi = v) (ht : t.gpr .esi = v) : VG.X86.Taint.Agree columnIndex s t := by
  refine agree_regs (rs := [.edi, .esi]) fun r hr => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact BitVec.eq_of_toNat_eq (S.edi_toNat.trans T.edi_toNat.symm)
  · rw [hs, ht]

theorem cb_taint {σ : VG.X86.Taint.T} {P F : State → Prop} {c : Prog isa} {hc : VG.Taint.Hint VG.X86.Taint.T}
    (hag : ∀ s t, P s → P t → VG.X86.Taint.Agree σ s t) (hT : (VG.Taint.check taint σ c hc).isSome = true)
    (hw : ∀ s, P s → WP isa c s F) : RelCT isa (Both P) c (Both F) :=
  relCT_both (RelCT.taint (A := taint) σ (fun s t h => hag s t h.1 h.2) hT) hw

theorem cb_mul {n : Nat} {base : Addr} {sp : BitVec 32} {o a b : Nat} (hn : 5 ≤ n)
    (ho : 4 ≤ o) (ho7 : o ≤ 7) (ha : 4 ≤ a) (ha7 : a ≤ 7) (hb : 4 ≤ b) (hb7 : b ≤ 7) {P F : State → Prop}
    (hP : ∀ u, P u → MulIn n base sp b u) (hw : ∀ u, P u → WP isa (VG.Impl.Dsa.X86.Pow.mul n o a b) u F) :
    RelCT isa (Both P) (VG.Impl.Dsa.X86.Pow.mul n o a b) (Both F) :=
  relCT_both ((VG.Proof.Dsa.X86.Pow.mul_relCT (base := base) sp (by omega_using [hn]) ho ho7 ha ha7 hb hb7).mono
    (fun _ _ h => ⟨hP _ h.1, hP _ h.2⟩) fun _ _ h => h) hw

theorem erased_isSome {τ : VG.X86.Taint.T} (c c₀ : Prog isa) {h : VG.Taint.Hint VG.X86.Taint.T}
    (e : Code.erase c = Code.erase c₀) (hn : VG.X86.Taint.noBases τ = true)
    (H : (VG.Taint.check taint τ c₀ h).isSome = true) (hh : VG.X86.Taint.hintNoBases h = true) :
    (VG.Taint.check taint τ c h).isSome = true := by
  rw [VG.Proof.Mont.X86.Dynamic.check_of_erase_eq c c₀ τ h e hn hh]; exact H

/-- A run of a squaring loop of slot `o`: its context and the call's stack, slot
`o` below the modulus, the header word at `d` and the count `k` left. -/
def SqRun (n o d : Nat) (base : Addr) (sp : BitVec 32) (size : Nat) (H : Nat → Prop) (k : Nat) (u : State) : Prop :=
  ∃ m, Context n m base size u ∧ u.gpr .esp = sp ∧ wordsVal u.mem base (slot n o) n < m ∧
    H (w32 u.mem base d) ∧ u.gpr .esi = BitVec.ofNat 32 k

/-- `count` squarings of slot `o`, each by a call, keep the header word at `d`. -/
theorem squares_relCT {n o d size count : Nat} {H : Nat → Prop} {base : Addr} {sp : BitVec 32} (R : CallRoom sp base size)
    (hn : 5 ≤ n) (ho : 4 ≤ o) (ho7 : o ≤ 7) (hd : d + 4 ≤ slot n 1) (hc : 0 < count) (hc32 : count < 2 ^ 32) :
    RelCT isa (Both (fun u => ∃ k, SqRun n o d base sp size H k u))
      (repeatSquaresWith (VG.Impl.Dsa.X86.Pow.mul n o o o) count)
      (Both (SqRun n o d base sp size H 0)) := by
  unfold repeatSquaresWith
  refine RelCT.seq (cb_taint (σ := workspaceTaint false) (hc := .block []) (F := SqRun n o d base sp size H count)
    (fun s t ⟨_, _, S, _⟩ ⟨_, _, T, _⟩ => agree0 S.scr T.scr) rfl fun u ⟨k, m, C, e, B, Hd, _⟩ =>
      wp_movS rfl fun v U _ => WP.block_nil ⟨m, ⟨C.scr.of_keeps U.keeps (by decide), C.size_le, U.mem ▸ C.modulus,
        C.gt_one, U.mem ▸ C.inverse⟩, (U.keeps.1 _ (by decide)).trans e, U.mem ▸ B, U.mem ▸ Hd, U.gpr⟩) ?_
  refine (VG.Proof.Bignum.X86.CrtRt.relCT_countLoop (N := count) hc
    (I := fun j => SqRun n o d base sp size H (count - j)) fun j hj => ?_).mono (fun _ _ h => h) fun _ _ h => by
      simpa only [Nat.sub_self] using h
  unfold squareStepWith
  refine RelCT.seq (cb_mul hn ho ho7 ho ho7 ho ho7 (fun u ⟨m, C, e, B, _, _⟩ => ⟨size, m, C, R, e, B⟩)
    (F := SqRun n o d base sp size H (count - j)) fun u ⟨m, C, e, B, Hd, K⟩ => ?_) ?_
  · have nw := C.scr.nowrap
    refine WP.mono (VG.Proof.Mont.X86.Comb.mul_ok C (e ▸ R) hn ho ho7 ho ho7 ho ho7 B)
      fun v ⟨Cv, Kv, Ov, Lv, _⟩ => ⟨m, Cv, (Kv.1 _ (by decide)).trans e, Lv, ?_, (Kv.1 _ (by decide)).trans K⟩
    rw [e] at Ov
    have lo := Nat.mul_le_mul_right (16 * n + 8) ho
    have H' := Ov.val32 R nw (d := d) (k := 1) (fun r hr => by
      simp only [VG.Proof.Mont.X86.Comb.mulRanges, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> left <;> simp only [VG.Proof.Dsa.X86.Pow.slot_lin] at hd ⊢ <;> omega_using [hd, lo])
      (by have := C.size_le; simp only [contextBytes, VG.Proof.Dsa.X86.Pow.slot_lin] at hd this; omega_using [hd, this])
    have H'' : w32 v.mem base d = w32 u.mem base d := by simpa only [val32, Nat.mul_zero, Nat.add_zero] using H'
    rw [H'']; exact Hd
  · refine cb_taint (σ := columnIndex) (hc := .block [])
      (fun s t ⟨_, S, _, _, _, ks⟩ ⟨_, T, _, _, _, kt⟩ => agree1 S.scr T.scr ks kt) rfl fun u ⟨m, C, e, B, Hd, K⟩ => ?_
    refine wp_subS rfl fun v V _ => wp_cmpS rfl fun z F Z => WP.block_nil ?_
    have M : z.mem = u.mem := F.mem.trans V.mem
    have Kz : Keeps [.esi] u z := V.keeps.trans (F.keeps [.esi])
    refine ⟨⟨m, ⟨C.scr.of_keeps Kz (by decide), C.size_le, M ▸ C.modulus, C.gt_one, M ▸ C.inverse⟩,
      (Kz.1 _ (by decide)).trans e, M ▸ B, M ▸ Hd, ?_⟩, ?_⟩
    · rw [F.gpr, V.gpr, K, counter_sub (by omega_using [hc32]) (by omega_using [hj])]
      congr 1
    · rw [Z, V.gpr, K, counter_sub (by omega_using [hc32]) (by omega_using [hj]),
        counter_zero (by omega_using [hc32]) (by omega_using [hj])]
      simp only [show (count - j = 1) ↔ j + 1 = count by omega_using [hj]]

theorem columnCopy_relCT (n tab src : Nat) :
    RelCT isa (VG.X86.Taint.Agree columnIndex) (VG.Impl.Mont.X86.Comb.copyToComb n tab src)
      (VG.X86.Taint.Agree columnIndex) := by
  refine erased_relCT _ (VG.Impl.Mont.X86.Comb.copyToComb 1 0 0) ?h rfl rfl ?hh ?L
  case L => taint_decide
  case hh => decide

theorem columnAdvance_relCT (base : Addr) (size i : Nat) (hz : 32≤size) (hi : i<4) :
    RelCT isa (fun s t => Scr s base size ∧ Scr t base size ∧ w32 s.mem base 28=2^i ∧ w32 t.mem base 28=2^i)
      VG.Impl.Mont.X86.Comb.columnAdvance (VG.X86.Taint.Agree columnIndex) := by
  intro s t tr ur sf tf ⟨S,T,Hs,Ht⟩ E F
  have DI : s.gpr .edi=t.gpr .edi := BitVec.eq_of_toNat_eq (S.edi_toNat.trans T.edi_toNat.symm)
  have A := agree_regs (rs := [.edi]) (fun r hr => by obtain rfl := List.mem_singleton.mp hr; exact DI)
  have CT : RelCT isa (VG.X86.Taint.Agree (workspaceTaint false)) VG.Impl.Mont.X86.Comb.columnAdvance
      (VG.X86.Taint.Agree (workspaceTaint false)) := checkedProgramChange (hint := .block []) rfl rfl
  obtain ⟨_,_,Is,Ks⟩ := wp_result (VG.Proof.Mont.X86.Comb.columnAdvance_ok S hz hi Hs) E
  obtain ⟨_,_,It,Kt⟩ := wp_result (VG.Proof.Mont.X86.Comb.columnAdvance_ok T hz hi Ht) F
  refine ⟨(CT _ _ _ _ _ _ A E F).1,agree_regs (rs := [.edi,.esi]) ?_⟩
  intro r hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl
  · rw [Ks.1 _ (by decide),Kt.1 _ (by decide),DI]
  · exact Is.trans It.symm

theorem publicColumnStep_relCT {n e : Nat} (h : Supported n e) (base : Addr) (sp : BitVec 32)
    (R : CallRoom sp base (layout n e).size) (m g i : Nat)
    (hi : i<4) (s₀ t₀ : State) (e₀ : s₀.gpr .esp = sp) (f₀ : t₀.gpr .esp = sp) :
    RelCT isa (fun s t => Columns n (context n) (layout n e).size m g (rows e) i base s₀ s ∧
      Columns n (context n) (layout n e).size m g (rows e) i base t₀ t)
      (VG.Impl.Mont.X86.Comb.columnStep (VG.Impl.Dsa.X86.Pow.mul n) n (rows e) (context n+16*n))
      (VG.X86.Taint.Agree columnIndex) := by
  have hz : 32≤(layout n e).size ∧ 5 ≤ n := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  unfold VG.Impl.Mont.X86.Comb.columnStep VG.Impl.Mont.X86.Comb.seq
  simp only [List.foldr_cons,List.foldr_nil]
  refine RelCT.seq (R := fun (s t : State) => Scr s base (layout n e).size ∧ Scr t base (layout n e).size ∧
    w32 s.mem base 28=2^i ∧ w32 t.mem base 28=2^i) ?_
    (RelCT.seq (columnAdvance_relCT base _ i hz.1 hi) (RelCT.seq (columnCopy_relCT _ _ _)
      (RelCT.seq (R := VG.X86.Taint.Agree columnIndex)
        (checkedProgramChange (hint := .block []) rfl rfl) (RelCT.block_nil (fun _ _ h => h)))))
  have run {u u₀ : State} (U : Columns n (context n) (layout n e).size m g (rows e) i base u₀ u)
      (e' : u₀.gpr .esp = sp) : ∃ k, SqRun n 5 28 base sp (layout n e).size (· = 2^i) k u :=
    ⟨(u.gpr .esi).toNat, m, U.ctx, U.esp.trans e', by
      rw [U.value]; exact Nat.mod_lt _ (by have := U.ctx.gt_one; omega_using [this]), U.header, by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]⟩
  refine (squares_relCT R hz.2 (o := 5) (d := 28) (by decide) (by decide)
    (by simp only [VG.Proof.Dsa.X86.Pow.slot_lin]; omega_using []) (power_bounds h).1 (power_bounds h).2.1).mono
    (fun s t ⟨S,T⟩ => ⟨run S e₀, run T f₀⟩) ?_
  rintro s t ⟨⟨_,Cs,_,_,Hs,_⟩,⟨_,Ct,_,_,Ht,_⟩⟩
  exact ⟨Cs.scr,Ct.scr,Hs,Ht⟩

theorem publicColumnLoop_relCT {n e : Nat} (h : Supported n e) (base : Addr) (sp : BitVec 32)
    (R : CallRoom sp base (layout n e).size) (m g : Nat) (s₀ t₀ : State)
    (e₀ : s₀.gpr .esp = sp) (f₀ : t₀.gpr .esp = sp) :
    RelCT isa (fun s t => Columns n (context n) (layout n e).size m g (rows e) 0 base s₀ s ∧
      Columns n (context n) (layout n e).size m g (rows e) 0 base t₀ t)
      (.loop (VG.Impl.Mont.X86.Comb.columnStep (VG.Impl.Dsa.X86.Pow.mul n) n (rows e) (context n+16*n)) .ne)
      (VG.X86.Taint.Agree columnIndex) := by
  let I (remaining : Nat) (s t : State) : Prop := ∃ i, remaining=4-i ∧ i<4 ∧
    Columns n (context n) (layout n e).size m g (rows e) i base s₀ s ∧
    Columns n (context n) (layout n e).size m g (rows e) i base t₀ t
  refine (RelCT.loop I ?_ 4).mono ?_ (fun _ _ h => h)
  · intro remaining s t tr ur sf tf ⟨i,eq,hi,S,T⟩ E F
    subst remaining
    have hn : 5 ≤ n := by rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
    obtain ⟨Trace,Agree⟩ := publicColumnStep_relCT h base sp R m g i hi s₀ t₀ e₀ f₀ _ _ _ _ _ _ ⟨S,T⟩ E F
    obtain ⟨S',Zs⟩ := wp_result (VG.Proof.Mont.X86.Comb.columnStep_ok (table_layout h) S hn hi
      (power_bounds h).1 (power_bounds h).2.1) E
    obtain ⟨T',Zt⟩ := wp_result (VG.Proof.Mont.X86.Comb.columnStep_ok (table_layout h) T hn hi
      (power_bounds h).1 (power_bounds h).2.1) F
    refine ⟨Trace,?_,fun _ => Agree,?_⟩
    · change VG.X86.eval .ne sf=VG.X86.eval .ne tf
      simp only [VG.X86.eval,Zs,Zt]
    · intro hc
      have next : i+1<4 := by
        by_contra hn
        have eq : i+1=4 := by omega_using [hi, hn]
        change VG.X86.eval .ne sf=some true at hc
        simp only [VG.X86.eval,Zs,eq,decide_true,Option.map_some,Bool.not_true] at hc
        cases hc
      exact ⟨4-(i+1),by omega_using [hi],i+1,rfl,next,S',T'⟩
  · intro s t ⟨S,T⟩
    exact ⟨0,rfl,by decide,S,T⟩

structure PublicColumnsInput (n e m g : Nat) (base : Addr) (s : State) : Prop where
  ctx : Context n m base (layout n e).size s
  value : wordsVal s.mem base (slot n 5) n=VG.Proof.Mont.X86.Comb.columnValue n m g (rows e) 0
  entry : wordsVal s.mem base (context n+24*n) n=VG.Proof.Mont.X86.Comb.columnValue n m g (rows e) 0

theorem publicColumns_relCT {n e : Nat} (h : Supported n e) (base : Addr) (sp : BitVec 32)
    (R : CallRoom sp base (layout n e).size) (m g : Nat) :
    RelCT isa (fun s t => (PublicColumnsInput n e m g base s ∧ s.gpr .esp = sp) ∧
        (PublicColumnsInput n e m g base t ∧ t.gpr .esp = sp))
      (VG.Impl.Mont.X86.Comb.buildColumns (VG.Impl.Dsa.X86.Pow.mul n) n e (context n))
      (VG.X86.Taint.Agree columnIndex) := by
  unfold VG.Impl.Mont.X86.Comb.buildColumns
  let R' := fun (s t : State) => ∃ s₀ t₀, s₀.gpr .esp = sp ∧ t₀.gpr .esp = sp ∧
    Columns n (context n) (layout n e).size m g (rows e) 0 base s₀ s ∧
    Columns n (context n) (layout n e).size m g (rows e) 0 base t₀ t
  refine RelCT.seq (R := R') ?_ ?_
  · intro s t tr ur sf tf ⟨⟨S,es⟩,⟨T,et⟩⟩ Es Et
    have DI : s.gpr .edi=t.gpr .edi := BitVec.eq_of_toNat_eq (S.ctx.scr.edi_toNat.trans T.ctx.scr.edi_toNat.symm)
    have A := agree_regs (rs := [.edi]) (fun r hr => by obtain rfl := List.mem_singleton.mp hr; exact DI)
    have CT : RelCT isa (VG.X86.Taint.Agree (workspaceTaint false))
        (.block [.mov .eax (VG.Impl.Mont.X86.Comb.imm 1), .store (sc 28) .eax])
        (VG.X86.Taint.Agree (workspaceTaint false)) := checkedProgramChange (hint := .block []) rfl rfl
    exact ⟨(CT _ _ _ _ _ _ A Es Et).1,s,t,es,et,
      wp_result (VG.Proof.Mont.X86.Comb.buildColumns_initial (table_layout h) S.ctx (es ▸ R) S.value S.entry) Es,
      wp_result (VG.Proof.Mont.X86.Comb.buildColumns_initial (table_layout h) T.ctx (et ▸ R) T.value T.entry) Et⟩
  · intro s t tr ur sf tf ⟨s₀,t₀,e₀,f₀,S,T⟩ Es Et
    exact publicColumnLoop_relCT h base sp R m g s₀ t₀ e₀ f₀ _ _ _ _ _ _ ⟨S,T⟩ Es Et

end VG.Proof.Dsa.X86.Comb

end

/-! ### `Dsa.X86.Comb.PublicSubsetLoopTiming`, which only this module used -/

section

/-! The subset construction loop has exactly 31 public iterations. -/

-- Formerly `VerifiedGarbage/Proof/Dsa/X86/Comb/PublicSubsetAccessTiming.lean`, which only this module imported.
section

/-! The subset builder preserves its public indices across each table lookup. -/

section
namespace VG.Proof.Dsa.X86.Comb
open VG VG.X86 VG.Impl.Dsa.X86.Comb VG.Impl.Mont.X86 VG.Impl.Mont.X86.Dynamic
open VG.Proof.Mont VG.Proof.Mont.X86 VG.Proof.Mont.X86.Dynamic
open VG.Proof.Dsa.X86.Pow (Both relCT_both MulIn OutsS)

structure SubsetIndex (base : Addr) (size a lo idx : Nat) (s : State) : Prop where
  scr : Scr s base size
  count : s.gpr .esi=BitVec.ofNat 32 a
  low : w32 s.mem base 28=lo
  index : w32 s.mem base 4=idx

theorem subsetIndex_agree {base : Addr} {size a lo idx : Nat} {s t : State}
    (S : SubsetIndex base size a lo idx s) (T : SubsetIndex base size a lo idx t) :
    VG.X86.Taint.Agree columnIndex s t := by
  apply agree_regs (rs := [.edi,.esi])
  intro r hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl
  · exact BitVec.eq_of_toNat_eq (S.scr.edi_toNat.trans T.scr.edi_toNat.symm)
  · exact S.count.trans T.count.symm

theorem subsetSelect_relCT {n e : Nat} (h : Supported n e) (base : Addr) (a lo idx o : Nat)
    (hi : idx<32) (ho : o=5 ∨ o=6) :
    RelCT isa (fun s t => SubsetIndex base (layout n e).size a lo idx s ∧ SubsetIndex base (layout n e).size a lo idx t)
      (VG.Impl.Mont.X86.Comb.publicSelect n (context n+16*n) (slot n o))
      (fun s t => SubsetIndex base (layout n e).size a lo idx s ∧ SubsetIndex base (layout n e).size a lo idx t) := by
  have L := table_layout h
  have shape : 32≤slot n o ∧ slot n o+8*n≤context n ∧ slot n o+8*n≤(layout n e).size ∧ 32≤(layout n e).size := by
    rcases ho with rfl|rfl <;>
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  have step {s : State} (S : SubsetIndex base (layout n e).size a lo idx s) :
      WP isa (VG.Impl.Mont.X86.Comb.publicSelect n (context n+16*n) (slot n o)) s
        (SubsetIndex base (layout n e).size a lo idx) := by
    have ent := L.entry hi
    refine WP.mono (VG.Proof.Mont.X86.Comb.publicSelect_ok S.scr L.positive (by omega)
      (by rw [S.index]; exact Nat.le_trans ent.2 L.bound) shape.2.2.1 (.inl (by unfold entry; omega))) fun t ⟨O,_,K⟩ => ?_
    exact ⟨S.scr.of_keeps K (by decide),(K.1 .esi (by decide)).trans S.count,
      (O.w32 (by omega) (by decide)).trans S.low,(O.w32 (by omega) (by decide)).trans S.index⟩
  intro s t tr ur sf tf ⟨S,T⟩ E F
  have CT := publicSelect_relCT base (layout n e).size n (context n+16*n) (slot n o) (by omega)
  exact ⟨(CT _ _ _ _ _ _ ⟨S.scr,T.scr,S.index.trans T.index.symm⟩ E F).1,
    wp_result (step S) E,wp_result (step T) F⟩

theorem subsetLow_relCT (base : Addr) (size a lo idx : Nat) (hz : 32≤size) :
    RelCT isa (fun s t => SubsetIndex base size a lo idx s ∧ SubsetIndex base size a lo idx t)
      VG.Impl.Mont.X86.Comb.subsetLow
      (fun s t => SubsetIndex base size a lo lo s ∧ SubsetIndex base size a lo lo t) := by
  have CT : RelCT isa (VG.X86.Taint.Agree columnIndex) VG.Impl.Mont.X86.Comb.subsetLow
      (VG.X86.Taint.Agree columnIndex) := checkedProgramChange (hint := .block []) rfl rfl
  have step {s : State} (S : SubsetIndex base size a lo idx s) :
      WP isa VG.Impl.Mont.X86.Comb.subsetLow s (SubsetIndex base size a lo lo) := by
    refine WP.mono (VG.Proof.Mont.X86.Comb.subsetLow_ok S.scr hz) fun t ⟨O,V,K⟩ => ?_
    exact ⟨S.scr.of_keeps K (by decide),(K.1 .esi (by decide)).trans S.count,
      (O.w32 (by decide) (by decide)).trans S.low,V.trans S.low⟩
  intro s t tr ur sf tf ⟨S,T⟩ E F
  exact ⟨(CT _ _ _ _ _ _ (subsetIndex_agree S T) E F).1,wp_result (step S) E,wp_result (step T) F⟩

end VG.Proof.Dsa.X86.Comb
end

end

-- Formerly `VerifiedGarbage/Proof/Dsa/X86/Comb/PublicSubsetTiming.lean`, which only this module imported.
section

/-! Subset completion uses a public counter for both direct table accesses. -/

section
namespace VG.Proof.Dsa.X86.Comb
open VG VG.X86 VG.Impl.Dsa.X86.Comb VG.Impl.Mont.X86 VG.Impl.Mont.X86.Dynamic
open VG.Proof.Mont VG.Proof.Mont.X86 VG.Proof.Mont.X86.Dynamic
open VG.Proof.Dsa.X86.Pow (Both relCT_both MulIn OutsS)
open VG.Proof.Mont.X86.Comb (Subsets)
open VG.Proof.Rsa.FixedBaseComb (lowTooth)

theorem subsetIndices_relCT (base : Addr) (size a : Nat) (hz : 32≤size) (ha : a<32) :
    RelCT isa (fun s t => Scr s base size ∧ Scr t base size ∧ s.gpr .esi=BitVec.ofNat 32 a ∧ t.gpr .esi=BitVec.ofNat 32 a)
      VG.Impl.Mont.X86.Comb.subsetIndices
      (fun s t => SubsetIndex base size a (lowTooth a) (a-lowTooth a) s ∧
        SubsetIndex base size a (lowTooth a) (a-lowTooth a) t) := by
  have CT : RelCT isa (VG.X86.Taint.Agree columnIndex) VG.Impl.Mont.X86.Comb.subsetIndices
      (VG.X86.Taint.Agree columnIndex) := checkedProgramChange (hint := .block []) rfl rfl
  intro s t tr ur sf tf ⟨S,T,Is,It⟩ E F
  have A : VG.X86.Taint.Agree columnIndex s t := by
    apply agree_regs (rs := [.edi,.esi])
    intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl
    · exact BitVec.eq_of_toNat_eq (S.edi_toNat.trans T.edi_toNat.symm)
    · exact Is.trans It.symm
  obtain ⟨_,Hs,Ws,Ks⟩ := wp_result (VG.Proof.Mont.X86.Comb.subsetIndices_ok S hz ha Is) E
  obtain ⟨_,Ht,Wt,Kt⟩ := wp_result (VG.Proof.Mont.X86.Comb.subsetIndices_ok T hz ha It) F
  exact ⟨(CT _ _ _ _ _ _ A E F).1,
    ⟨S.of_keeps Ks (by decide),(Ks.1 .esi (by decide)).trans Is,Hs,Ws⟩,
    ⟨T.of_keeps Kt (by decide),(Kt.1 .esi (by decide)).trans It,Ht,Wt⟩⟩

theorem publicSubsetStep_relCT {n e : Nat} (h : Supported n e) (base : Addr) (sp : BitVec 32)
    (R : CallRoom sp base (layout n e).size) (m g a : Nat) (ha : 0<a) (ha32 : a<32) :
    RelCT isa (Both fun u => ∃ u₀ : State, u₀.gpr .esp = sp ∧
        VG.Proof.Mont.X86.Comb.Subsets n (context n) (layout n e).size m g (32*e) a base u₀ u)
      (VG.Impl.Mont.X86.Comb.subsetStep (VG.Impl.Dsa.X86.Pow.mul n) n (context n+16*n))
      (VG.X86.Taint.Agree columnIndex) := by
  have L := table_layout h
  have hz : 32≤(layout n e).size ∧ 5 ≤ n := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  have bound := L.bound
  have apart := L.apart
  obtain hdr := slot_header n 9
  obtain context32 : 32 ≤ context n := by change slot n 9 ≤ context n at apart; omega_using [hdr, apart]
  obtain ⟨_,loLe,remLt,loTooth⟩ := VG.Proof.Rsa.FixedBaseComb.lowTooth_bounds a ha32 ha
  let Q (lo idx : Nat) (u : State) : Prop := Context n m base (layout n e).size u ∧
    VG.Proof.Mont.X86.Comb.TableAt n (context n) m g (32*e) base (VG.Proof.Mont.X86.Comb.knownSubset a) u.mem ∧
    u.gpr .esp = sp ∧ SubsetIndex base (layout n e).size a lo idx u
  let Q5 (u : State) : Prop := Context n m base (layout n e).size u ∧ u.gpr .esp = sp ∧
    wordsVal u.mem base (slot n 5) n < m ∧ u.gpr .esi = BitVec.ofNat 32 a
  let Q6 (u : State) : Prop := Scr u base (layout n e).size ∧ u.gpr .esi = BitVec.ofNat 32 a
  have sel {lo idx : Nat} (o : Nat) (ho : o = 5 ∨ o = 6) (hi : idx < 32)
      (hk : VG.Proof.Mont.X86.Comb.knownSubset a idx) (u : State) (U : Q lo idx u) :
      WP isa (VG.Impl.Mont.X86.Comb.publicSelect n (context n+16*n) (slot n o)) u fun v => Q lo idx v ∧
        wordsVal v.mem base (slot n o) n = VG.Proof.Mont.X86.Comb.tableValue n m g (32*e) idx := by
    obtain ⟨C,T,es,I⟩ := U
    have shape : 32≤slot n o ∧ slot n o+8*n≤context n := by
      rcases ho with rfl|rfl <;> rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
    refine WP.mono (VG.Proof.Mont.X86.Comb.select_table_ok L C T (o := o) (by omega_using [ho])
      (by omega_using [ho]) (by rw [I.index]; exact hi) (by rw [I.index]; exact hk)) fun v ⟨Cv,Tv,Vv,Ov,Kv⟩ => ?_
    exact ⟨⟨Cv,Tv,(Kv.1 _ (by decide)).trans es,Cv.scr,(Kv.1 .esi (by decide)).trans I.count,
      (Ov.w32 (by omega_using [shape]) (by decide)).trans I.low,(Ov.w32 (by omega_using [shape]) (by decide)).trans I.index⟩,
      by rw [Vv, I.index]⟩
  unfold VG.Impl.Mont.X86.Comb.subsetStep VG.Impl.Mont.X86.Comb.seq
  simp only [List.foldr_cons,List.foldr_nil]
  refine RelCT.seq (R := Both (Q (VG.Proof.Rsa.FixedBaseComb.lowTooth a) (a-VG.Proof.Rsa.FixedBaseComb.lowTooth a))) ?_ ?_
  · refine relCT_both ((subsetIndices_relCT base _ a hz.1 ha32).mono
      (fun s t ⟨⟨_,_,S⟩,⟨_,_,T⟩⟩ => ⟨S.ctx.scr,T.ctx.scr,S.count,T.count⟩) fun _ _ _ => trivial) ?_
    rintro u ⟨_,e',I⟩
    refine WP.mono (VG.Proof.Mont.X86.Comb.subsetIndices_ok I.ctx.scr hz.1 ha32 I.count) fun v ⟨Ov,Hv,Vv,Kv⟩ => ?_
    have Cv := I.ctx.outs_keep Kv (by decide) (by decide) Ov (by
      intro r hr; simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl|rfl <;> right <;> simp [slot]) (by
      intro r hr; simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl|rfl <;> decide)
    have Tv := I.table.outs L I.ctx.scr Ov (by
      intro r hr; simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl|rfl <;> left <;> omega_using [context32])
    exact ⟨Cv,Tv,(Kv.1 _ (by decide)).trans (I.esp.trans e'),Cv.scr,(Kv.1 .esi (by decide)).trans I.count,Hv,Vv⟩
  refine RelCT.seq (relCT_both ((subsetSelect_relCT h base a _ _ 6 (by omega_using [remLt, ha32]) (.inr rfl)).mono
    (fun s t ⟨S,T⟩ => ⟨S.2.2.2,T.2.2.2⟩) fun _ _ _ => trivial)
    (fun u U => WP.mono (sel 6 (.inr rfl) (by omega_using [remLt, ha32]) (.inl remLt) u U) fun v H => H.1)) ?_
  refine RelCT.seq (R := Both (Q (VG.Proof.Rsa.FixedBaseComb.lowTooth a) (VG.Proof.Rsa.FixedBaseComb.lowTooth a))) ?_ ?_
  · refine relCT_both ((subsetLow_relCT base _ a _ _ hz.1).mono
      (fun s t ⟨S,T⟩ => ⟨S.2.2.2,T.2.2.2⟩) fun _ _ _ => trivial) ?_
    rintro u ⟨C,T,es,I⟩
    refine WP.mono (VG.Proof.Mont.X86.Comb.subsetLow_ok C.scr hz.1) fun v ⟨Ov,Vv,Kv⟩ => ?_
    have Cv := C.outside_keep Kv (by decide) (by decide) Ov (.inr (by simp [slot])) (by decide)
    exact ⟨Cv,T.outside L C.scr Ov (.inl (by omega_using [context32])),(Kv.1 _ (by decide)).trans es,Cv.scr,
      (Kv.1 .esi (by decide)).trans I.count,(Ov.w32 (by decide) (by decide)).trans I.low,Vv.trans I.low⟩
  refine RelCT.seq (R := Both Q5) (relCT_both ((subsetSelect_relCT h base a _ _ 5 (by omega_using [loLe, ha32]) (.inl rfl)).mono
    (fun s t ⟨S,T⟩ => ⟨S.2.2.2,T.2.2.2⟩) fun _ _ _ => trivial)
    (fun u U => WP.mono (sel 5 (.inl rfl) (by omega_using [loLe, ha32]) (.inr loTooth) u U) fun v ⟨⟨Cv,_,ev,Iv⟩,Vv⟩ =>
      ⟨Cv,ev,by rw [Vv]; exact Nat.mod_lt _ (by have := Cv.gt_one; omega_using [this]),Iv.count⟩)) ?_
  refine RelCT.seq (R := Both Q6) (cb_mul hz.2 (o := 7) (a := 6) (b := 5) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (fun u ⟨C,es,B,_⟩ => ⟨_,m,C,R,es,B⟩) fun u ⟨C,es,B,K⟩ =>
      WP.mono (VG.Proof.Mont.X86.Comb.mul_ok C (es ▸ R) hz.2 (o := 7) (a := 6) (b := 5) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) B) fun v ⟨Cv,Kv,_⟩ => ⟨Cv.scr,(Kv.1 .esi (by decide)).trans K⟩) ?_
  refine RelCT.seq ((columnCopy_relCT _ _ _).mono (fun s t ⟨S,T⟩ => agree1 S.1 T.1 S.2 T.2) fun _ _ h => h) ?_
  exact RelCT.seq (R := VG.X86.Taint.Agree columnIndex) (checkedProgramChange (hint := .block []) rfl rfl)
    (RelCT.block_nil (fun _ _ h => h))

end VG.Proof.Dsa.X86.Comb
end

end

@[expose] public section
namespace VG.Proof.Dsa.X86.Comb
open VG VG.X86 VG.Impl.Dsa.X86.Comb VG.Impl.Mont.X86 VG.Impl.Mont.X86.Dynamic
open VG.Proof.Mont VG.Proof.Mont.X86 VG.Proof.Mont.X86.Dynamic
open VG.Proof.Dsa.X86.Pow (Both relCT_both MulIn OutsS)
open VG.Proof.Mont.X86.Comb (Subsets TableAt knownSubset)

theorem publicSubsetLoop_relCT {n e : Nat} (h : Supported n e) (base : Addr) (sp : BitVec 32)
    (R : CallRoom sp base (layout n e).size) (m g : Nat) (s₀ t₀ : State)
    (e₀ : s₀.gpr .esp = sp) (f₀ : t₀.gpr .esp = sp) :
    RelCT isa (fun s t => Subsets n (context n) (layout n e).size m g (32*e) 1 base s₀ s ∧
      Subsets n (context n) (layout n e).size m g (32*e) 1 base t₀ t)
      (.loop (VG.Impl.Mont.X86.Comb.subsetStep (VG.Impl.Dsa.X86.Pow.mul n) n (context n+16*n)) .ne)
      (VG.X86.Taint.Agree columnIndex) := by
  let I (remaining : Nat) (s t : State) : Prop := ∃ a, remaining=32-a ∧ 0<a ∧ a<32 ∧
    Subsets n (context n) (layout n e).size m g (32*e) a base s₀ s ∧
    Subsets n (context n) (layout n e).size m g (32*e) a base t₀ t
  refine (RelCT.loop I ?_ 31).mono ?_ (fun _ _ h => h)
  · intro remaining s t tr ur sf tf ⟨a,eq,ha,hi,S,T⟩ E F
    subst remaining
    have hn : 5 ≤ n := by rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
    obtain ⟨Trace,Agree⟩ := publicSubsetStep_relCT h base sp R m g a ha hi _ _ _ _ _ _ ⟨⟨s₀,e₀,S⟩,⟨t₀,f₀,T⟩⟩ E F
    obtain ⟨S',Zs⟩ := wp_result (VG.Proof.Mont.X86.Comb.subsetStep_ok (table_layout h) S hn ha hi) E
    obtain ⟨T',Zt⟩ := wp_result (VG.Proof.Mont.X86.Comb.subsetStep_ok (table_layout h) T hn ha hi) F
    refine ⟨Trace,?_,fun _ => Agree,?_⟩
    · change VG.X86.eval .ne sf=VG.X86.eval .ne tf
      simp only [VG.X86.eval,Zs,Zt]
    · intro hc
      have next : a+1<32 := by
        by_contra hn
        have eq : a+1=32 := by omega_using [hi, hn]
        change VG.X86.eval .ne sf=some true at hc
        simp only [VG.X86.eval,Zs,eq,decide_true,Option.map_some,Bool.not_true] at hc
        cases hc
      exact ⟨32-(a+1),by omega_using [hi],a+1,rfl,by omega_using [],next,S',T'⟩
  · intro s t ⟨S,T⟩
    exact ⟨1,rfl,by decide,by decide,S,T⟩

structure PublicSubsetsInput (n e m g : Nat) (base : Addr) (s : State) : Prop where
  ctx : Context n m base (layout n e).size s
  table : TableAt n (context n) m g (32*e) base (knownSubset 1) s.mem

theorem publicSubsets_relCT {n e : Nat} (h : Supported n e) (base : Addr) (sp : BitVec 32)
    (R : CallRoom sp base (layout n e).size) (m g : Nat) :
    RelCT isa (fun s t => (PublicSubsetsInput n e m g base s ∧ s.gpr .esp = sp) ∧
        (PublicSubsetsInput n e m g base t ∧ t.gpr .esp = sp))
      (VG.Impl.Mont.X86.Comb.buildSubsets (VG.Impl.Dsa.X86.Pow.mul n) n (context n))
      (VG.X86.Taint.Agree columnIndex) := by
  unfold VG.Impl.Mont.X86.Comb.buildSubsets
  let R' := fun (s t : State) => ∃ s₀ t₀, s₀.gpr .esp = sp ∧ t₀.gpr .esp = sp ∧
    Subsets n (context n) (layout n e).size m g (32*e) 1 base s₀ s ∧
    Subsets n (context n) (layout n e).size m g (32*e) 1 base t₀ t
  refine RelCT.seq (R := R') ?_ ?_
  · intro s t tr ur sf tf ⟨⟨S,es⟩,⟨T,et⟩⟩ Es Et
    have DI : s.gpr .edi=t.gpr .edi := BitVec.eq_of_toNat_eq (S.ctx.scr.edi_toNat.trans T.ctx.scr.edi_toNat.symm)
    have A := agree_regs (rs := [.edi]) (fun r hr => by obtain rfl := List.mem_singleton.mp hr; exact DI)
    have CT : RelCT isa (VG.X86.Taint.Agree (workspaceTaint false))
        (.block [.mov .esi (VG.Impl.Mont.X86.Comb.imm 1)])
        (VG.X86.Taint.Agree (workspaceTaint false)) := checkedProgramChange (hint := .block []) rfl rfl
    exact ⟨(CT _ _ _ _ _ _ A Es Et).1,s,t,es,et,
      wp_result (VG.Proof.Mont.X86.Comb.buildSubsets_initial S.ctx (es ▸ R) S.table) Es,
      wp_result (VG.Proof.Mont.X86.Comb.buildSubsets_initial T.ctx (et ▸ R) T.table) Et⟩
  · intro s t tr ur sf tf ⟨s₀,t₀,e₀,f₀,S,T⟩ Es Et
    exact publicSubsetLoop_relCT h base sp R m g s₀ t₀ e₀ f₀ _ _ _ _ _ _ ⟨S,T⟩ Es Et

end VG.Proof.Dsa.X86.Comb

end

end

/-! Public preparation builds the shared comb table with public-only addressing. -/

@[expose] public section
namespace VG.Proof.Dsa.X86.Comb
open VG VG.X86 VG.Impl.Dsa.X86.Comb VG.Impl.Mont.X86 VG.Impl.Mont.X86.Dynamic
open VG.Proof.Mont VG.Proof.Mont.X86 VG.Proof.Mont.X86.Dynamic
open VG.Proof.Dsa.X86.Pow (Both relCT_both MulIn OutsS)

/-- What the start of the build needs of a run: the context, `R²` in slot 4
and the call's stack. -/
def StartIn (n e : Nat) (base : Addr) (sp : BitVec 32) (u : State) : Prop :=
  ∃ m, Context n m base (layout n e).size u ∧ u.gpr .esp = sp ∧
    wordsVal u.mem base (slot n 4) n = 2^(128*n)%m

theorem copy_relCT {n e : Nat} (h : Supported n e) {base : Addr} {sp : BitVec 32} {src dst : Nat}
    (hs : src+8*n ≤ (layout n e).size) (hd : context n ≤ dst) (hz : dst+8*n ≤ (layout n e).size)
    (sep : dst=src ∨ dst+8*n ≤ src ∨ src+8*n ≤ dst) (keep4 : slot n 4 + 8*n ≤ dst ∨ dst + 8*n ≤ slot n 4) :
    RelCT isa (Both (StartIn n e base sp)) (copyWords n src dst) (Both (StartIn n e base sp)) := by
  refine cb_taint (σ := workspaceTaint false) (fun s t ⟨_,S,_⟩ ⟨_,T,_⟩ => agree0 S.scr T.scr)
    (erased_isSome _ (copyWords 1 0 0) rfl rfl (by taint_decide) (by decide)) ?_
  rintro u ⟨m,C,es,X⟩
  refine WP.mono (VG.Proof.Mont.X86.Comb.high_copy_ok (table_layout h) C hs hd hz sep) fun v ⟨Cv,_,Ov,Kv⟩ =>
    ⟨m,Cv,(Kv.1 _ (by decide)).trans es,?_⟩
  have b4 := (table_layout h).slot (i := 4) (by decide)
  have nw := C.scr.nowrap
  rw [Ov.wordsVal keep4 (by have := (table_layout h).bound; omega_using [b4, nw, this]), X]

theorem encode_relCT {n e : Nat} (h : Supported n e) {base : Addr} {sp : BitVec 32}
    (R : CallRoom sp base (layout n e).size) :
    RelCT isa (Both (StartIn n e base sp)) (VG.Impl.Mont.X86.Comb.encode (VG.Impl.Dsa.X86.Pow.mul n) n)
      (Both fun u => ∃ m, Context n m base (layout n e).size u ∧ u.gpr .esp = sp) := by
  have hn : 5 ≤ n := by rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  have b7 := (table_layout h).slot (i := 7) (by decide)
  have s47 := slot_le (n := n) (i := 4) (j := 7) (by decide)
  have s07 := slot_le (n := n) (i := 0) (j := 7) (by decide)
  simp only [stride] at s47 s07
  unfold VG.Impl.Mont.X86.Comb.encode
  refine RelCT.seq (R := Both fun u => StartIn n e base sp u ∧ wordsVal u.mem base (slot n 7) n = 1)
    (cb_taint (σ := workspaceTaint false) (hc := oneHint false) (fun s t ⟨_,S,_⟩ ⟨_,T,_⟩ => agree0 S.scr T.scr)
      (by rw [one_check]; rfl) ?_) ?_
  · rintro u ⟨m,C,es,X⟩
    have nw := C.scr.nowrap
    have bd := (table_layout h).bound
    refine WP.mono (one_ok C.scr (by omega_using [hn]) (by omega_using [b7, bd])) fun v ⟨Ov,Vv,Kv⟩ => ?_
    refine ⟨⟨m,C.outside_keep Kv (by decide) (by decide) Ov (.inl (by omega_using [s07]))
      (by have := slot_header n 7; omega_using [s07]),(Kv.1 _ (by decide)).trans es,?_⟩,Vv⟩
    rw [Ov.wordsVal (.inl (by omega_using [s47])) (by omega_using [b7, bd, nw, s47]), X]
  refine RelCT.seq (R := Both (StartIn n e base sp)) (cb_mul hn (o := 6) (a := 4) (b := 7) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (fun u ⟨⟨m,C,es,_⟩,O⟩ => ⟨_,m,C,R,es,by rw [O]; exact C.gt_one⟩)
    fun u ⟨⟨m,C,es,X⟩,O⟩ => WP.mono (VG.Proof.Mont.X86.Comb.mul_ok C (es ▸ R) hn (o := 6) (a := 4) (b := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by rw [O]; exact C.gt_one))
      fun v ⟨Cv,Kv,Ov,_⟩ => ⟨m,Cv,(Kv.1 _ (by decide)).trans es,by
        rw [es] at Ov
        rw [VG.Proof.Mont.X86.Comb.mul_slot Ov R C.scr.nowrap C.size_le hn (by decide) (by decide) (by decide), X]⟩) ?_
  exact cb_mul hn (o := 5) (a := 5) (b := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun u ⟨m,C,es,X⟩ => ⟨_,m,C,R,es,by rw [X]; exact Nat.mod_lt _ (by have := C.gt_one; omega_using [this])⟩)
    fun u ⟨m,C,es,X⟩ => WP.mono (VG.Proof.Mont.X86.Comb.mul_ok C (es ▸ R) hn (o := 5) (a := 5) (b := 4)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by rw [X]; exact Nat.mod_lt _ (by have := C.gt_one; omega_using [this])))
      fun v ⟨Cv,Kv,_⟩ => ⟨m,Cv,(Kv.1 _ (by decide)).trans es⟩

theorem buildStart_relCT {n e : Nat} (h : Supported n e) {base : Addr} {sp : BitVec 32}
    (R : CallRoom sp base (layout n e).size) :
    RelCT isa (Both (StartIn n e base sp)) (VG.Impl.Mont.X86.Comb.buildStart (VG.Impl.Dsa.X86.Pow.mul n) n (context n))
      (fun _ _ => True) := by
  have L := table_layout h
  have b0 := L.slot (i := 0) (by decide)
  have b4 := L.slot (i := 4) (by decide)
  have b5 := L.slot (i := 5) (by decide)
  have b6 := L.slot (i := 6) (by decide)
  have bd := L.bound
  unfold VG.Impl.Mont.X86.Comb.buildStart VG.Impl.Mont.X86.Comb.seq
  simp only [List.foldr_cons,List.foldr_nil]
  refine RelCT.seq (copy_relCT h (by omega_using [b0, bd]) (Nat.le_refl _) (by omega_using [bd])
    (.inr (.inr b0)) (.inl (by omega_using [b4]))) ?_
  refine RelCT.seq (copy_relCT h (by omega_using [b4, bd]) (by omega_using []) (by omega_using [bd])
    (.inr (.inr (by omega_using [b4]))) (.inl (by omega_using [b4]))) ?_
  refine RelCT.seq (encode_relCT h R) ?_
  refine RelCT.seq (R := Both fun u => ∃ m, Context n m base (layout n e).size u) (cb_taint (σ := workspaceTaint false)
    (P := fun u => ∃ m, Context n m base (layout n e).size u ∧ u.gpr .esp = sp)
    (F := fun u => ∃ m, Context n m base (layout n e).size u)
    (fun s t ⟨_,S,_⟩ ⟨_,T,_⟩ => agree0 S.scr T.scr) (erased_isSome _ (copyWords 1 0 0) rfl rfl (by taint_decide) (by decide))
    fun u ⟨m,C,_⟩ => WP.mono (VG.Proof.Mont.X86.Comb.high_copy_ok L C (by omega_using [b6, bd]) (by omega_using [])
      (by omega_using [bd]) (.inr (.inr (by omega_using [b6])))) fun v ⟨Cv,_⟩ => ⟨m,Cv⟩) ?_
  refine RelCT.seq (R := Both fun u => ∃ m, Context n m base (layout n e).size u) (cb_taint (σ := workspaceTaint false)
    (P := fun u => ∃ m, Context n m base (layout n e).size u)
    (F := fun u => ∃ m, Context n m base (layout n e).size u)
    (fun s t ⟨_,S⟩ ⟨_,T⟩ => agree0 S.scr T.scr) (erased_isSome _ (copyWords 1 0 0) rfl rfl (by taint_decide) (by decide))
    fun u ⟨m,C⟩ => WP.mono (VG.Proof.Mont.X86.Comb.high_copy_ok L C (by omega_using [b5, bd])
      (by unfold entry; omega_using []) (by unfold entry; omega_using [bd]) (.inr (.inr (by unfold entry; omega_using [b5]))))
      fun v ⟨Cv,_⟩ => ⟨m,Cv⟩) ?_
  exact RelCT.block_nil fun _ _ _ => trivial

structure PublicBuildInput (n e m g : Nat) (base : Addr) (s : State) : Prop where
  ctx : Context n m base (layout n e).size s
  r2 : wordsVal s.mem base (slot n 4) n=2^(128*n)%m
  generator : wordsVal s.mem base (slot n 5) n=g

theorem publicBuild_relCT {n e : Nat} (h : Supported n e) (base : Addr) (sp : BitVec 32)
    (R : CallRoom sp base (layout n e).size) (m g : Nat) :
    RelCT isa (fun s t => (PublicBuildInput n e m g base s ∧ s.gpr .esp = sp) ∧
        (PublicBuildInput n e m g base t ∧ t.gpr .esp = sp))
      (VG.Impl.Mont.X86.Comb.combBuild (VG.Impl.Dsa.X86.Pow.mul n) n e (context n))
      (fun _ _ => True) := by
  have hn : 5 ≤ n := by rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  let P := fun (s : State) => (PublicColumnsInput n e m g base s ∧ s.gpr .esp = sp) ∧
    wordsVal s.mem base (context n+16*n) n=2^(64*n)%m
  unfold VG.Impl.Mont.X86.Comb.combBuild VG.Impl.Mont.X86.Comb.seq
  simp only [List.foldr_cons,List.foldr_nil]
  refine RelCT.seq (R := fun s t => P s ∧ P t) ?_
    (RelCT.seq (R := fun (s t : State) => (PublicSubsetsInput n e m g base s ∧ s.gpr .esp = sp) ∧
        (PublicSubsetsInput n e m g base t ∧ t.gpr .esp = sp)) ?_
      (RelCT.seq ((publicSubsets_relCT h base sp R m g).mono (fun _ _ h => h) fun _ _ _ => trivial)
        (RelCT.block_nil (fun _ _ h => h))))
  · intro s t tr ur sf tf ⟨⟨S,es⟩,⟨T,et⟩⟩ Es Et
    have step {u v : State} (U : PublicBuildInput n e m g base u) (eu : u.gpr .esp = sp) {trace}
        (E : Exec isa (VG.Impl.Mont.X86.Comb.buildStart (VG.Impl.Dsa.X86.Pow.mul n) n (context n)) u trace v) : P v := by
      obtain ⟨C,_,_,Z,G,V,_,K⟩ := wp_result (VG.Proof.Mont.X86.Comb.buildStart_ok (table_layout h) U.ctx (eu ▸ R) hn U.r2) E
      have initial : VG.Proof.Mont.X86.Comb.columnValue n m g (rows e) 0=g*2^(64*n)%m := by
        simp only [VG.Proof.Mont.X86.Comb.columnValue,Nat.mul_zero,Nat.pow_zero,
          VG.Proof.Bignum.powMod_eq,Nat.pow_one]
        exact Nat.mod_mul_mod _ _ _
      rw [U.generator] at G V
      exact ⟨⟨⟨C,V.trans initial.symm,G.trans initial.symm⟩,(K.1 _ (by decide)).trans eu⟩,Z⟩
    exact ⟨(buildStart_relCT h R _ _ _ _ _ _ ⟨⟨m,S.ctx,es,S.r2⟩,⟨m,T.ctx,et,T.r2⟩⟩ Es Et).1,step S es Es,step T et Et⟩
  · intro s t tr ur sf tf ⟨⟨S,Zs⟩,⟨T,Zt⟩⟩ Es Et
    obtain Is := wp_result (VG.Proof.Mont.X86.Comb.buildColumns_ok (table_layout h) S.1.ctx (S.2 ▸ R) hn
      (power_bounds h).1 (power_bounds h).2.1 S.1.value S.1.entry) Es
    obtain It := wp_result (VG.Proof.Mont.X86.Comb.buildColumns_ok (table_layout h) T.1.ctx (T.2 ▸ R) hn
      (power_bounds h).1 (power_bounds h).2.1 T.1.value T.1.entry) Et
    exact ⟨(publicColumns_relCT h base sp R m g _ _ _ _ _ _ ⟨S,T⟩ Es Et).1,
      ⟨⟨Is.ctx,Is.tableAt (table_layout h) S.1.ctx.scr.nowrap Zs⟩,Is.esp.trans S.2⟩,
      ⟨⟨It.ctx,It.tableAt (table_layout h) T.1.ctx.scr.nowrap Zt⟩,It.esp.trans T.2⟩⟩

end VG.Proof.Dsa.X86.Comb
