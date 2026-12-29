module

import VerifiedGarbage.Proof.Framework.X86.KeepFp
meta import VerifiedGarbage.Proof.Framework.X86.KeepFp

public import VerifiedGarbage.Impl.Mont.X86.Context
public import VerifiedGarbage.Proof.Dsa.FixedBaseCombContract
public import VerifiedGarbage.Proof.Dsa.X86.Comb.PowerDigits
public import VerifiedGarbage.Proof.Dsa.X86.Comb.PowerFrame
public import VerifiedGarbage.Proof.Dsa.X86.PowEntry
public import VerifiedGarbage.Proof.Framework.Covers
public import VerifiedGarbage.Proof.Framework.X86.Inline
public import VerifiedGarbage.Proof.Mont.Words
public import VerifiedGarbage.Proof.Mont.X86.CombBuild
public import VerifiedGarbage.Proof.Mont.X86.CombTableState
public import VerifiedGarbage.Proof.Mont.X86.ContextInit
public import VerifiedGarbage.Proof.Mont.X86.PowerStep
public import VerifiedGarbage.Proof.Rsa.FixedBaseComb
public import VerifiedGarbage.Spec.Rsa.Contract
import VerifiedGarbage.Impl.Mont.X86.CombPower
import VerifiedGarbage.Proof.Bignum.Math
import VerifiedGarbage.Proof.Bignum.X86.PublicRt.Loops
import VerifiedGarbage.Proof.Dsa.Arithmetic
import VerifiedGarbage.Proof.Dsa.X86.Comb.SelectTable
import VerifiedGarbage.Proof.Dsa.X86.Comb.Setup
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Semantics
import VerifiedGarbage.Proof.Framework.Sig
import VerifiedGarbage.Proof.Mont.Words32
import VerifiedGarbage.Proof.Mont.WordsCanonical
import VerifiedGarbage.Proof.Mont.X86.ContextMath
import VerifiedGarbage.Proof.Mont.X86.RepeatSquares
import VerifiedGarbage.Proof.Mont.X86.Loop
import VerifiedGarbage.Proof.Mont.X86.ContextLayout
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.Mont.X86.DynamicFrame
import VerifiedGarbage.Proof.Mont.X86.Instr
import VerifiedGarbage.Proof.Mont.X86.PowerInit
import VerifiedGarbage.Proof.Mont.X86.WindowSelect
import VerifiedGarbage.Proof.Mont.X86.WordOps
import VerifiedGarbage.Proof.Mont.X86.Words
import VerifiedGarbage.Proof.Rsa.FixedBaseCombMont
import VerifiedGarbage.Proof.Rsa.FixedBaseCombTable
import VerifiedGarbage.Proof.Framework.Family


/-! ### `Dsa.X86.Comb.PowerInit`, which the modules that import this one used -/

section

/-! Initialize the comb accumulator and zero-pad its exponent. -/

-- Formerly `VerifiedGarbage/Proof/Mont/X86/PadWords.lean`, which only this module imported.
section

/-! Zero padding retains the exponent's value at a wider public storage width. -/

section
namespace VG.Proof.Mont.X86.Comb
open VG VG.X86 VG.Impl.Mont.X86 VG.Proof.Mont VG.Proof.Mont.X86

theorem padWords_ok {s : State} {base : Addr} {size o used total : Nat}
    (hs : Scr s base size) (hu : used≤total) (ho : o+4*total≤size) :
    WP isa (VG.Impl.Mont.X86.Comb.padWords o used total) s fun t =>
      Outside base (o+4*used) (4*(total-used)) s.mem t.mem ∧
      val32 t.mem base o total=val32 s.mem base o used ∧ Keeps [.eax,.ebp,.edx] s t := by
  unfold VG.Impl.Mont.X86.Comb.padWords
  split
  next h =>
    refine WP.mono (zerosW_ok hs (by omega) (by omega)) fun t ⟨O,V,K⟩ => ⟨O,?_,K⟩
    have hn := hs.nowrap
    have bound : o+4*used≤2^64 := by omega
    have eq : total=used+(total-used) := by omega
    rw [eq,val32_append,O.val32 (.inl (by omega)) bound,V,Nat.mul_zero,Nat.add_zero]
  next h =>
    have eq : total=used := by omega
    subst total
    exact WP.block_nil ⟨Outside.refl _ _ _ _,rfl,Keeps.refl _ _⟩

end VG.Proof.Mont.X86.Comb
end

end

@[expose] public section
namespace VG.Proof.Dsa.X86.Comb
open VG VG.X86 VG.X86.Wp VG.Impl.Dsa.X86.Comb VG.Impl.Mont.X86 VG.Impl.Mont.X86.Dynamic
open VG.Proof.Mont VG.Proof.Mont.X86 VG.Proof.Mont.X86.Dynamic
open VG.Proof.Dsa.X86.Pow (OutsS)
open VG.Proof.Mont.X86.Comb (TableAt tableValue)

theorem powerInit_ok {n e m g : Nat} {base : Addr} {s : State}
    (h : Supported n e) (C : Context n m base (layout n e).size s)
    (T : TableAt n (context n) m g (32*e) base (fun _ => True) s.mem) :
    WP isa (VG.Impl.Mont.X86.Comb.powerInit n e (context n)) s fun t =>
      Context n m base (layout n e).size t ∧
      TableAt n (context n) m g (32*e) base (fun _ => True) t.mem ∧
      wordsVal t.mem base (slot n 6) n=2^(64*n)%m ∧
      val32 t.mem base (slot n 8) (expWords e)=val32 s.mem base (slot n 8) e ∧
      t.gpr .esi=BitVec.ofNat 32 (rows e) ∧
      Outs base (powerRanges n e) s.mem t.mem ∧ Keeps powerClob s t := by
  have shape : 0<n ∧ context n+16*n+8*n≤(layout n e).size ∧
      slot n 6+8*n≤(layout n e).size ∧ slot n 6+8*n≤context n+16*n ∧ e≤expWords e := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  unfold VG.Impl.Mont.X86.Comb.powerInit VG.Impl.Mont.X86.Comb.seq
  simp only [List.foldr_cons,List.foldr_nil]
  refine WP.seq (WP.mono (copyWords_ok C.scr shape.1 shape.2.1 shape.2.2.1 (.inr (.inl shape.2.2.2.1)))
    fun u ⟨Vu,Ou,Ku⟩ => ?_)
  have O1 : Outs base (powerRanges n e) s.mem u.mem := Outs.of_outside Ou (by simp [powerRanges])
  have K1 : Keeps powerClob s u := Ku.mono (by decide)
  have Cu := power_context h C O1 K1
  have Au : wordsVal u.mem base (slot n 6) n=2^(64*n)%m := by
    have Tv := T 0 (by decide) trivial
    simp only [entry,Nat.mul_zero,Nat.add_zero,tableValue,
      VG.Proof.Rsa.FixedBaseComb.exponent_zero,VG.Proof.Bignum.powMod_eq,Nat.pow_zero,
      Nat.mod_mul_mod,Nat.one_mul] at Tv
    exact Vu.trans Tv
  have Eu : val32 u.mem base (slot n 8) e=val32 s.mem base (slot n 8) e := Ou.val32 (by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide) (by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide)
  refine WP.seq (WP.mono (VG.Proof.Mont.X86.Comb.padWords_ok Cu.scr shape.2.2.2.2 (power_bounds h).2.2.2.2.2.1)
    fun v ⟨Ov,Vv,Kv⟩ => ?_)
  have O2 : Outs base (powerRanges n e) u.mem v.mem := VG.Proof.Mont.X86.Comb.widen
    (Outs.of_outside Ov (by simp : (slot n 8+4*e,4*(expWords e-e)) ∈ [(slot n 8+4*e,4*(expWords e-e))])) (by
      intro r hr; simp only [List.mem_singleton] at hr; subst r
      exact ⟨(slot n 8,4*expWords e),by simp [powerRanges],by omega_using [],by have := shape.2.2.2.2; omega⟩)
  have Av : wordsVal v.mem base (slot n 6) n=2^(64*n)%m := by
    rw [Ov.wordsVal (by
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide) (by
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide),Au]
  refine WP.seq (wp_movS rfl fun t U _ => WP.block_nil (WP.block_nil ?_))
  have O : Outs base (powerRanges n e) s.mem t.mem := U.mem ▸ O1.trans O2
  have K : Keeps powerClob s t := ((K1.trans (Kv.mono (by decide))).trans (U.keeps.mono (by decide)))
  exact ⟨power_context h C O K,power_preserves_table h C.scr T O,U.mem ▸ Av,
    U.mem ▸ Vv.trans Eu,U.gpr,O,K⟩

end VG.Proof.Dsa.X86.Comb

end

end

/-! ### `Dsa.X86.Comb.PowerStep`, which only this module used -/

section

/-! One complete comb iteration, including its public countdown. -/

-- Formerly `VerifiedGarbage/Proof/Dsa/X86/Comb/PowerLookup.lean`, which only this module imported.
section

/-! One square and comb lookup, with public or private table selection. -/

@[expose] public section
namespace VG.Proof.Dsa.X86.Comb
open VG VG.X86 VG.Impl.Dsa.X86.Comb VG.Impl.Mont.X86 VG.Impl.Mont.X86.Dynamic
open VG.Proof.Mont VG.Proof.Mont.X86 VG.Proof.Mont.X86.Dynamic
open VG.Proof.Dsa.X86.Pow (OutsS)
open VG.Proof.Mont.X86.Comb (TableAt tableValue partialDigit)

theorem powerLookup_ok {n e m g E : Nat} {base : Addr} {s : State}
    (h : Supported n e) (pub : Bool) (C : Context n m base (layout n e).size s)
    (R : CallRoom (s.gpr .esp) base (layout n e).size)
    (T : TableAt n (context n) m g (32*e) base (fun _ => True) s.mem)
    (A : wordsVal s.mem base (slot n 6) n = Spec.Rsa.powMod g E m * 2^(64*n)%m) :
    WP isa (VG.Impl.Mont.X86.Comb.powerLookup (VG.Impl.Dsa.X86.Pow.mul n) n e (context n) pub) s fun t =>
      Context n m base (layout n e).size t ∧
      TableAt n (context n) m g (32*e) base (fun _ => True) t.mem ∧
      wordsVal t.mem base (slot n 6) n = Spec.Rsa.powMod g (2*E) m * 2^(64*n)%m ∧
      wordsVal t.mem base (slot n 7) n =
        tableValue n m g (32*e) (partialDigit (rows e) (val32 s.mem base (slot n 8) (expWords e)) 5) ∧
      val32 t.mem base (slot n 8) (expWords e) =
        val32 s.mem base (slot n 8) (expWords e)*2%2^(32*expWords e) ∧
      OutsS base (s.gpr .esp) (powerRanges n e) s.mem t.mem ∧ Keeps [.eax,.ebx,.ecx,.edx,.ebp] s t := by
  unfold VG.Impl.Mont.X86.Comb.powerLookup VG.Impl.Mont.X86.Comb.seq
  simp only [List.foldr_cons,List.foldr_nil]
  refine WP.seq (WP.mono (powerDigits_ok h C R T A) fun w ⟨Cw,Tw,Aw,Vw,Ww,Ow,Kw⟩ => ?_)
  refine WP.seq (WP.mono (select_table_ok h pub Cw Tw (by rw [Ww]; exact VG.Proof.Mont.X86.Comb.partialDigit_lt _ _ _))
    fun t ⟨Ct,Tt,Vt,Ot,Kt⟩ => WP.block_nil ?_)
  refine ⟨Ct,Tt,?_,by rw [Vt,Ww],?_,?_,?_⟩
  · rw [wordsVal_eq_val32,Ot.val32 (by
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide) (by
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide),←wordsVal_eq_val32,Aw]
  · rw [Ot.val32 (by
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide) (by
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide),Vw]
  · exact Ow.trans (OutsS.of_outs (Ot.mono (by
      intro r hr; simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl|rfl <;> simp [powerRanges])))
  · exact Kw.trans Kt

end VG.Proof.Dsa.X86.Comb
end

end

@[expose] public section
namespace VG.Proof.Dsa.X86.Comb
open VG VG.X86 VG.X86.Wp VG.Impl.Dsa.X86.Comb VG.Impl.Mont.X86 VG.Impl.Mont.X86.Dynamic
open VG.Proof.Mont VG.Proof.Mont.X86 VG.Proof.Mont.X86.Dynamic
open VG.Proof.Dsa.X86.Pow (OutsS)
open VG.Proof.Mont.X86.Comb (TableAt tableValue partialDigit)

theorem powerStep_ok {n e m g E k : Nat} {base : Addr} {s : State}
    (h : Supported n e) (pub : Bool) (C : Context n m base (layout n e).size s)
    (R : CallRoom (s.gpr .esp) base (layout n e).size)
    (T : TableAt n (context n) m g (32*e) base (fun _ => True) s.mem)
    (A : wordsVal s.mem base (slot n 6) n = Spec.Rsa.powMod g E m * 2^(64*n)%m)
    (hk : 0<k) (hk32 : k<2^32) (ESI : s.gpr .esi=BitVec.ofNat 32 k) :
    WP isa (VG.Impl.Mont.X86.Comb.powerStep (VG.Impl.Dsa.X86.Pow.mul n) n e (context n) pub) s fun t =>
      Context n m base (layout n e).size t ∧
      TableAt n (context n) m g (32*e) base (fun _ => True) t.mem ∧
      wordsVal t.mem base (slot n 6) n = Spec.Rsa.powMod g
        (2*E+Spec.Rsa.FixedBaseComb.exponent (32*e)
          (partialDigit (rows e) (val32 s.mem base (slot n 8) (expWords e)) 5)) m * 2^(64*n)%m ∧
      val32 t.mem base (slot n 8) (expWords e) =
        val32 s.mem base (slot n 8) (expWords e)*2%2^(32*expWords e) ∧
      t.gpr .esi=BitVec.ofNat 32 (k-1) ∧ t.zf=some (decide (k=1)) ∧
      OutsS base (s.gpr .esp) (powerRanges n e) s.mem t.mem ∧ Keeps powerClob s t := by
  have nw := C.scr.nowrap
  have hn : 5 ≤ n := by rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  unfold VG.Impl.Mont.X86.Comb.powerStep VG.Impl.Mont.X86.Comb.seq
  simp only [List.foldr_cons,List.foldr_nil]
  refine WP.seq (WP.mono (powerLookup_ok h pub C R T A) fun u ⟨Cu,Tu,Au,Bu,Eu,Ou,Ku⟩ => ?_)
  have eu : u.gpr .esp = s.gpr .esp := Ku.1 _ (by decide)
  refine WP.seq (WP.mono (VG.Proof.Mont.X86.Comb.mul_ok Cu (eu ▸ R) hn (o := 6) (a := 6) (b := 7)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by rw [Bu]; exact Nat.mod_lt _ (by have := Cu.gt_one; omega_using [this]))) fun v ⟨Cv,Kv,Ov,lv,Vv⟩ => ?_)
  rw [eu] at Ov
  have Av := VG.Proof.Rsa.FixedBaseComb.mont_product_encoded Cu.coprime lv Au Bu Vv
  have Tv := Tu.mul (table_layout h) R nw (by decide) Ov
  have Ev := (VG.Proof.Mont.X86.Comb.mul_keep Ov R nw hn (by
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide) (by
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide) (by
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide)).trans Eu
  have esiv : v.gpr .esi=BitVec.ofNat 32 k := by rw [Kv.1 .esi (by decide),Ku.1 .esi (by decide),ESI]
  refine WP.seq (wp_subS rfl fun w W _ => wp_cmpS rfl fun t F Z => WP.block_nil (WP.block_nil ?_))
  have M : t.mem=v.mem := F.mem.trans W.mem
  have K : Keeps powerClob v t := (W.keeps.mono (by decide)).trans (F.keeps _)
  have Ct : Context n m base (layout n e).size t :=
    ⟨Cv.scr.of_keeps K (by decide),Cv.size_le,M ▸ Cv.modulus,Cv.gt_one,M ▸ Cv.inverse⟩
  refine ⟨Ct,M ▸ Tv,M ▸ Av,M ▸ Ev,?_,?_,?_,((Ku.mono (by decide)).trans (Kv.mono (by decide))).trans K⟩
  · rw [F.gpr,W.gpr,esiv]
    exact counter_sub hk32 hk
  · rw [Z,W.gpr,esiv]
    change some (BitVec.ofNat 32 k - 1 - 0 == 0) = _
    rw [counter_sub hk32 hk,counter_zero hk32 hk]
  · have ov : OutsS base (s.gpr .esp) (powerRanges n e) u.mem v.mem := Ov.mono (by
      intro r hr; simp only [VG.Proof.Mont.X86.Comb.mulRanges,List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl|rfl <;> simp [powerRanges])
    rw [M]; exact Ou.trans ov

end VG.Proof.Dsa.X86.Comb

end

end

/-! The fixed-count comb scan reconstructs the full secret exponent. -/

@[expose] public section
namespace VG.Proof.Dsa.X86.Comb
open VG VG.X86 VG.Impl.Dsa.X86.Comb VG.Impl.Mont.X86 VG.Impl.Mont.X86.Dynamic
open VG.Proof.Mont VG.Proof.Mont.X86 VG.Proof.Mont.X86.Dynamic
open VG.Proof.Dsa.X86.Pow (OutsS)
open VG.Proof.Mont.X86.Comb (TableAt partialDigit_shifted)
open VG.Proof.Rsa.FixedBaseComb (high high_top high_step high_zero)

structure PowerLoop (n e m g x i : Nat) (base : Addr) (s t : State) : Prop where
  ctx : Context n m base (layout n e).size t
  room : CallRoom (s.gpr .esp) base (layout n e).size
  table : TableAt n (context n) m g (32*e) base (fun _ => True) t.mem
  acc : wordsVal t.mem base (slot n 6) n = Spec.Rsa.powMod g (high (32*e) x (rows e-i)) m*2^(64*n)%m
  exp : val32 t.mem base (slot n 8) (expWords e)=x*2^i%2^(32*expWords e)
  count : t.gpr .esi=BitVec.ofNat 32 (rows e-i)
  mem : OutsS base (s.gpr .esp) (powerRanges n e) s.mem t.mem
  keeps : Keeps powerClob s t

theorem PowerLoop.esp {n e m g x i : Nat} {base : Addr} {s t : State}
    (I : PowerLoop n e m g x i base s t) : t.gpr .esp = s.gpr .esp := I.keeps.1 _ (by decide)

theorem powerLoop_step {n e m g x i : Nat} {base : Addr} {s t : State}
    (h : Supported n e) (pub : Bool) (hi : i<rows e) (I : PowerLoop n e m g x i base s t) :
    WP isa (VG.Impl.Mont.X86.Comb.powerStep (VG.Impl.Dsa.X86.Pow.mul n) n e (context n) pub) t fun u =>
      PowerLoop n e m g x (i+1) base s u ∧ u.zf=some (decide (i+1=rows e)) := by
  have hb := power_bounds h
  refine WP.mono (powerStep_ok h pub I.ctx (I.esp ▸ I.room) I.table I.acc (by omega_using [hi]) (by omega_using [hb]) I.count)
    fun u ⟨Cu,Tu,Au,Eu,ESI,Z,O,K⟩ => ?_
  rw [I.esp] at O
  refine ⟨⟨Cu,I.room,Tu,?_,?_,?_,I.mem.trans O,I.keeps.trans K⟩,?_⟩
  · rw [I.exp] at Au
    have shift : rows e-1-(rows e-1-i)=i := by omega_using [hi]
    have digit := partialDigit_shifted (32*e) x (32*expWords e) (rows e-1-i) (by change rows e-1-i<rows e; omega_using [hi]) hb.2.2.2.2.1
    change VG.Proof.Mont.X86.Comb.partialDigit (rows e) ((x*2^(rows e-1-(rows e-1-i)))%2^(32*expWords e)) 5 = _ at digit
    rw [shift] at digit
    rw [digit] at Au
    have next : rows e-(i+1)=rows e-1-i := by omega_using []
    have prev : rows e-i=(rows e-1-i)+1 := by omega_using [hi]
    rw [next]
    rw [prev,←high_step (32*e) x (rows e-1-i) (by change rows e-1-i<rows e; omega_using [hi])] at Au
    exact Au
  · rw [Eu,I.exp,Nat.mod_mul_mod,Nat.pow_succ,Nat.mul_assoc]
  · simpa only [Nat.sub_sub] using ESI
  · simpa only [show (rows e-i=1) ↔ (i+1=rows e) by omega_using []] using Z

theorem powerLoop_initial {n e m g x : Nat} {base : Addr} {s : State}
    (h : Supported n e) (C : Context n m base (layout n e).size s) (R : CallRoom (s.gpr .esp) base (layout n e).size)
    (T : TableAt n (context n) m g (32*e) base (fun _ => True) s.mem)
    (A : wordsVal s.mem base (slot n 6) n=2^(64*n)%m)
    (X : val32 s.mem base (slot n 8) (expWords e)=x)
    (bound : x<2^(32*e)) (ESI : s.gpr .esi=BitVec.ofNat 32 (rows e)) :
    PowerLoop n e m g x 0 base s s := by
  have padded : e≤expWords e := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  have xb : x<2^(32*expWords e) := Nat.lt_of_lt_of_le bound (Nat.pow_le_pow_right (by decide) (by omega_using [padded]))
  have init : PowerLoop n e m g x 0 base s s := by
    refine ⟨C,R,T,?_,?_,?_,OutsS.refl _ _ _ _,Keeps.refl _ _⟩
    · rw [Nat.sub_zero,show rows e=Spec.Rsa.FixedBaseComb.rows (32*e) from rfl,high_top,VG.Proof.Bignum.powMod_eq,Nat.pow_zero,Nat.mod_mul_mod,Nat.one_mul,A]
    · rw [Nat.pow_zero,Nat.mul_one,Nat.mod_eq_of_lt xb,X]
    · simpa only [Nat.sub_zero] using ESI
  exact init

theorem powerLoop_ok {n e m g x : Nat} {base : Addr} {s : State}
    (h : Supported n e) (pub : Bool) (C : Context n m base (layout n e).size s)
    (R : CallRoom (s.gpr .esp) base (layout n e).size)
    (T : TableAt n (context n) m g (32*e) base (fun _ => True) s.mem)
    (A : wordsVal s.mem base (slot n 6) n=2^(64*n)%m)
    (X : val32 s.mem base (slot n 8) (expWords e)=x)
    (bound : x<2^(32*e)) (ESI : s.gpr .esi=BitVec.ofNat 32 (rows e)) :
    WP isa (.loop (VG.Impl.Mont.X86.Comb.powerStep (VG.Impl.Dsa.X86.Pow.mul n) n e (context n) pub) .ne) s fun t =>
      Context n m base (layout n e).size t ∧
      TableAt n (context n) m g (32*e) base (fun _ => True) t.mem ∧
      wordsVal t.mem base (slot n 6) n=Spec.Rsa.powMod g x m*2^(64*n)%m ∧
      OutsS base (s.gpr .esp) (powerRanges n e) s.mem t.mem ∧ Keeps powerClob s t := by
  have init := powerLoop_initial h C R T A X bound ESI
  refine WP.mono (VG.Proof.Bignum.X86.PublicRt.countLoop (power_bounds h).1
    (PowerLoop n e m g x · base s) (fun i t hi I => powerLoop_step h pub hi I) init)
    fun t I => ⟨I.ctx,I.table,?_,I.mem,I.keeps⟩
  simpa only [Nat.sub_self,high_zero _ _ bound] using I.acc

end VG.Proof.Dsa.X86.Comb

end

/-! ### `Dsa.X86.Comb.Core`, which this module and modules that import it used -/

section

/-! ### `Mont.X86.CombCanonical`, which only this module used -/

section

/-! Arithmetic table invariants imply the exact shared RSA word representation. -/

@[expose] public section
namespace VG.Proof.Mont.X86.Comb
open VG VG.Proof.Mont VG.Impl.Mont.X86.Dynamic

theorem TableAt.canonical {n context m g bits : Nat} {base : Addr} {mem : Mem}
    (T : TableAt n context m g bits base (fun _ => True) mem) :
    Spec.Rsa.wordsAt mem (off base (context+16*n)) (32*n)=Spec.Rsa.FixedBaseComb.table m g bits n := by
  rw [wordsAt_blocks]
  unfold Spec.Rsa.FixedBaseComb.table
  simp only [Spec.Rsa.FixedBaseComb.entries,Spec.Rsa.FixedBaseComb.teeth]
  simp only [List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro j hj
  rw [wordsAt_canonical]
  have V := T j (List.mem_range.mp hj) trivial
  change wordsVal mem base (context+16*n+8*n*j) n = _ at V
  rw [V]
  rfl

theorem context_canonical {L : Impl.Dsa.FixedBaseComb.Layout} {m g : Nat} {base : Addr} {mem : Mem}
    (P : wordsVal mem base L.context L.n=m)
    (R : wordsVal mem base (L.context+8*L.n) L.n=2^(128*L.n)%m)
    (T : TableAt L.n L.context m g (32*L.e) base (fun _ => True) mem) :
    Spec.Rsa.wordsAt mem (off base L.context) (Proof.Dsa.FixedBaseComb.contextWords L)=
      Proof.Dsa.FixedBaseComb.context L m g := by
  have size : Proof.Dsa.FixedBaseComb.contextWords L=L.n+(L.n+32*L.n) := by
    unfold Proof.Dsa.FixedBaseComb.contextWords Spec.Rsa.FixedBaseComb.entries Spec.Rsa.FixedBaseComb.teeth
    omega_using []
  rw [size,wordsAt_append,wordsAt_append,wordsAt_canonical,wordsAt_canonical,P,R]
  have addr : L.context+8*L.n+8*L.n=L.context+16*L.n := by omega_using []
  rw [addr,T.canonical]
  simp only [Proof.Dsa.FixedBaseComb.context,List.append_assoc]

theorem table_of_context {L : Impl.Dsa.FixedBaseComb.Layout} {m g : Nat} {base : Addr} {mem : Mem}
    (mp : 0<m) (mb : m<2^(64*L.n))
    (H : Spec.Rsa.wordsAt mem (off base L.context) (Proof.Dsa.FixedBaseComb.contextWords L)=
      Proof.Dsa.FixedBaseComb.context L m g) :
    TableAt L.n L.context m g (32*L.e) base (fun _ => True) mem := by
  have size : Proof.Dsa.FixedBaseComb.contextWords L=2*L.n+32*L.n := by
    unfold Proof.Dsa.FixedBaseComb.contextWords Spec.Rsa.FixedBaseComb.entries Spec.Rsa.FixedBaseComb.teeth
    omega_using []
  have lists := congrArg (List.drop (2*L.n)) H
  rw [size,wordsAt_append,List.drop_left' (by simp only [Spec.Rsa.wordsAt,List.length_map,List.length_range])] at lists
  unfold Proof.Dsa.FixedBaseComb.context at lists
  rw [List.drop_left' (by simp only [List.length_append,Spec.Rsa.toWords,List.length_map,List.length_range]; omega_using [])] at lists
  have addr : L.context+8*(2*L.n)=L.context+16*L.n := by omega_using []
  rw [addr] at lists
  intro j hj _
  have jn : j*L.n+L.n≤32*L.n := by
    have := Nat.mul_le_mul_right L.n (show j+1≤32 by omega_using [hj])
    simpa only [Nat.add_mul,Nat.one_mul] using this
  have block := congrArg (fun l : List (BitVec 64) => (l.drop (j*L.n)).take L.n) lists
  rw [wordsAt_slice _ _ _ _ _ _ jn,VG.Proof.Rsa.FixedBaseComb.table_entry _ _ _ _ _ hj] at block
  have V := wordsAt_value block
  have entryAddr : L.context+16*L.n+8*(j*L.n)=entry L.n (L.context+16*L.n) j := by
    unfold entry; ac_rfl
  rw [entryAddr,Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ mp) mb)] at V
  exact V

end VG.Proof.Mont.X86.Comb

end

end

/-! ### `Dsa.X86.Comb.Power`, which only this module used -/

section

/-! Shared-table exponentiation, including padding and Montgomery decoding. -/

@[expose] public section
namespace VG.Proof.Dsa.X86.Comb
open VG VG.X86 VG.Impl.Dsa.X86.Comb VG.Impl.Mont.X86 VG.Impl.Mont.X86.Dynamic
open VG.Proof.Mont VG.Proof.Mont.X86 VG.Proof.Mont.X86.Dynamic
open VG.Proof.Dsa.X86.Pow (OutsS)
open VG.Proof.Mont.X86.Comb (TableAt)

theorem power_ok {n e m g : Nat} {base : Addr} {s : State}
    (h : Supported n e) (pub : Bool) (C : Context n m base (layout n e).size s)
    (R : CallRoom (s.gpr .esp) base (layout n e).size)
    (T : TableAt n (context n) m g (32*e) base (fun _ => True) s.mem) :
    WP isa (VG.Impl.Mont.X86.Comb.combPower (VG.Impl.Dsa.X86.Pow.mul n) n e (context n) pub) s fun t =>
      Context n m base (layout n e).size t ∧
      wordsVal t.mem base (slot n 6) n=g^val32 s.mem base (slot n 8) e%m ∧
      OutsS base (s.gpr .esp) (powerRanges n e) s.mem t.mem ∧ Keeps powerClob s t := by
  have nw := C.scr.nowrap
  have hn : 5 ≤ n := by rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  unfold VG.Impl.Mont.X86.Comb.combPower VG.Impl.Mont.X86.Comb.seq
  simp only [List.foldr_cons,List.foldr_nil]
  refine WP.seq (WP.mono (powerInit_ok h C T) fun u ⟨Cu,Tu,Au,Xu,ESI,Ou,Ku⟩ => ?_)
  have eu : u.gpr .esp = s.gpr .esp := Ku.1 _ (by decide)
  refine WP.seq (WP.mono (powerLoop_ok h pub Cu (eu ▸ R) Tu Au Xu (val32_lt _ _ _ _) ESI)
    fun v ⟨Cv,Tv,Av,Ov,Kv⟩ => ?_)
  rw [eu] at Ov
  have ev : v.gpr .esp = s.gpr .esp := (Kv.1 _ (by decide)).trans eu
  have b7 := slot_bound (n := n) (i := 7) (by decide)
  have s07 := slot_le (n := n) (i := 0) (j := 7) (by decide)
  have cb := Cv.size_le
  simp only [stride] at b7 s07
  refine WP.seq (WP.mono (one_ok Cv.scr (by omega_using [hn]) (by omega_using [cb, b7])) fun w ⟨Ow,Vw,Kw⟩ => ?_)
  have Cw := Cv.outside_keep Kw (by decide) (by decide) Ow (.inl (by omega_using [s07]))
    (by have := slot_header n 7; omega_using [s07])
  have ew : w.gpr .esp = s.gpr .esp := (Kw.1 _ (by decide)).trans ev
  have Aw : wordsVal w.mem base (slot n 6) n = wordsVal v.mem base (slot n 6) n := by
    have sep := slot_le (n := n) (i := 6) (j := 7) (by decide)
    simp only [stride] at sep
    exact Ow.wordsVal (.inl (by omega_using [sep])) (by omega_using [cb, nw, b7, sep])
  refine WP.seq (WP.mono (VG.Proof.Mont.X86.Comb.mul_ok Cw (ew ▸ R) hn (o := 6) (a := 6) (b := 7)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by rw [Vw]; exact C.gt_one)) fun t ⟨Ct,Kt,Ot,lt,Vt⟩ => WP.block_nil ?_)
  rw [ew] at Ot
  refine ⟨Ct,?_,?_,(Ku.trans Kv).trans ((Kw.mono (by decide)).trans (Kt.mono (by decide)))⟩
  · have decoded := VG.Proof.Dsa.mont_decode (A := wordsVal w.mem base (slot n 6) n)
      (out := wordsVal t.mem base (slot n 6) n) (a := Spec.Rsa.powMod g (val32 s.mem base (slot n 8) e) m) C.coprime
      (by rw [Aw,Av,Nat.mod_mod]) (by rw [Vt,Vw])
    rw [Nat.mod_eq_of_lt lt,VG.Proof.Bignum.powMod_eq,Nat.mod_mod] at decoded
    exact decoded
  · have ow := OutsS.of_outside (sp := s.gpr .esp) Ow (rs := powerRanges n e) (by simp [powerRanges])
    have ot : OutsS base (s.gpr .esp) (powerRanges n e) w.mem t.mem := Ot.mono (by
      intro r hr; simp only [VG.Proof.Mont.X86.Comb.mulRanges,List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl|rfl <;> simp [powerRanges])
    exact ((OutsS.of_outs Ou).trans Ov).trans (ow.trans ot)

end VG.Proof.Dsa.X86.Comb

end

end

/-! ### `Dsa.X86.Comb.PrepareCore`, which only this module used -/

section

/-! Public preparation constructs a canonical table and returns the public power. -/

@[expose] public section
namespace VG.Proof.Dsa.X86.Comb
open VG VG.X86 VG.Impl.Dsa.X86.Comb VG.Impl.Mont.X86 VG.Impl.Mont.X86.Dynamic
open VG.Proof.Mont VG.Proof.Mont.X86 VG.Proof.Mont.X86.Dynamic
open VG.Proof.Dsa.X86.Pow (OutsS)
open VG.Proof.Mont.X86.Comb (TableAt buildRanges)

/-- What the comb's setup changes: the context's setup and the squares' callee range. -/
def combSetupRanges (n : Nat) : List (Nat × Nat) := setupRanges n ++ [(slot n 1, 24*n+56)]

/-- `R² mod m` in slot 4, from the seed by six squares, each a call. -/
theorem setup_ok {n size m : Nat} {base : Addr} {s : State}
    (hs : Scr s base size) (R : CallRoom (s.gpr .esp) base size) (hn : 5 ≤ n) (hn32 : 128*n < 2^32)
    (hz : contextBytes n ≤ size) (hv : wordsVal s.mem base (slot n 0) n = m)
    (hm1 : 1 < m) (hodd : m % 2 = 1) :
    WP isa (setup n) s fun t =>
      Context n m base size t ∧ wordsVal t.mem base (slot n 4) n = 2^(128*n) % m ∧
      OutsS base (s.gpr .esp) (combSetupRanges n) s.mem t.mem ∧ Keeps powerClob s t := by
  unfold setup
  refine WP.seq (WP.mono (seed_ok hs (by omega_using [hn]) hn32 hz hv hm1 hodd) fun u ⟨Cu, _, Vu, Ou, Ku⟩ => ?_)
  let P := fun t : State => Context n m base size t ∧
    OutsS base (s.gpr .esp) (combSetupRanges n) s.mem t.mem ∧ Keeps powerClob s t
  let num := fun t : State => wordsVal t.mem base (slot n 4) n
  have stable (a b : State) (A : P a) (mem : b.mem = a.mem) (keep : Keeps [.esi] a b) : P b :=
    ⟨⟨A.1.scr.of_keeps keep (by decide), A.1.size_le, mem ▸ A.1.modulus, A.1.gt_one, mem ▸ A.1.inverse⟩,
      mem ▸ A.2.1, A.2.2.trans (keep.mono (by decide))⟩
  have step (a : State) (A : P a) (lt : num a < m) :
      WP isa (VG.Impl.Dsa.X86.Pow.mul n 4 4 4) a fun b =>
        P b ∧ Keeps VG.Proof.Mont.X86.clob a b ∧ num b < m ∧ num b * 2^(64*n) % m = num a * num a % m := by
    have ea : a.gpr .esp = s.gpr .esp := A.2.2.1 _ (by decide)
    refine WP.mono (VG.Proof.Mont.X86.Comb.mul_ok A.1 (ea ▸ R) hn (o := 4) (a := 4) (b := 4) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) lt) fun b ⟨Cb, Kb, Ob, lb, Mb⟩ => ?_
    rw [ea] at Ob
    refine ⟨⟨Cb, A.2.1.trans (Ob.mono ?_), A.2.2.trans (Kb.mono (by decide))⟩, Kb.mono (by decide), lb, Mb⟩
    intro r hr
    simp only [VG.Proof.Mont.X86.Comb.mulRanges, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> simp [combSetupRanges, setupRanges]
  have initial : P u := ⟨Cu, OutsS.of_outs (Ou.mono (fun r hr => List.mem_append_left _ hr)), Ku⟩
  have value : wordsVal u.mem base (slot n 4) n = 2^(64*n+n) % m := by
    simpa only [show 64*n+n = 65*n by omega_using []] using Vu
  change WP isa (repeatSquaresWith (VG.Impl.Dsa.X86.Pow.mul n 4 4 4) 6) u _
  refine WP.mono (repeatSquaresWith_ok _ P num (E := n) Cu.coprime stable
    (fun a b h => by dsimp only [num]; rw [h]) step (by decide) (by decide) initial
    (by dsimp only [num]; rw [value]; exact Nat.mod_lt _ (by omega_using [hm1]))
    (by dsimp only [num]; rw [value, Nat.mod_mod, ← Nat.pow_add]; congr 2; omega_using []))
    fun t ⟨T, lt, val⟩ => ⟨T.1, ?_, T.2.1, T.2.2⟩
  rw [Nat.mod_eq_of_lt lt, show 2^(6 : Nat)*n=64*n from rfl, ← Nat.pow_add] at val
  simpa only [show 64*n+64*n = 128*n by omega_using []] using val

def prepareRanges (n e : Nat) : List (Nat × Nat) :=
  combSetupRanges n ++ buildRanges n (context n) ++ powerRanges n e

theorem prepare_core_ok {n e m : Nat} {base : Addr} {s : State}
    (h : Supported n e) (hs : Scr s base (layout n e).size)
    (R : CallRoom (s.gpr .esp) base (layout n e).size)
    (hv : wordsVal s.mem base (slot n 0) n=m) (hm : 1<m) (odd : m%2=1) :
    WP isa (core true n e) s fun t =>
      wordsVal t.mem base (slot n 6) n=
        wordsVal s.mem base (slot n 5) n ^ val32 s.mem base (slot n 8) e % m ∧
      Spec.Rsa.wordsAt t.mem (off base (context n)) (Proof.Dsa.FixedBaseComb.contextWords (layout n e))=
        Proof.Dsa.FixedBaseComb.context (layout n e) m (wordsVal s.mem base (slot n 5) n) ∧
      OutsS base (s.gpr .esp) (prepareRanges n e) s.mem t.mem ∧ Keeps powerClob s t := by
  have L := table_layout h
  have nw := hs.nowrap
  have shape : 128*n<2^32 ∧ contextBytes n≤(layout n e).size ∧ 5 ≤ n := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  unfold core
  simp only [ite_true]
  refine WP.seq (WP.seq (WP.mono (setup_ok hs R shape.2.2 shape.1 shape.2.1 hv hm odd)
    fun u ⟨Cu,Ru,Ou,Ku⟩ => ?_))
  have eu : u.gpr .esp = s.gpr .esp := Ku.1 _ (by decide)
  have Gu : wordsVal u.mem base (slot n 5) n=wordsVal s.mem base (slot n 5) n := by
    rw [wordsVal_eq_val32,wordsVal_eq_val32]
    exact Ou.val32 R nw (by
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide) (by
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide)
  have Eu : val32 u.mem base (slot n 8) e=val32 s.mem base (slot n 8) e := Ou.val32 R nw (by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide) (by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide)
  refine WP.mono (VG.Proof.Mont.X86.Comb.build_ok L Cu (eu ▸ R) shape.2.2 Ru (power_bounds h).1 (power_bounds h).2.1)
    fun v ⟨Cv,Pv,Rv,Tv,Ov,Kv⟩ => ?_
  rw [eu] at Ov
  have ev : v.gpr .esp = s.gpr .esp := (Kv.1 _ (by decide)).trans eu
  rw [Gu] at Tv
  have Ev : val32 v.mem base (slot n 8) e=val32 s.mem base (slot n 8) e := (Ov.val32 R nw (by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide) (by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide)).trans Eu
  refine WP.mono (power_ok h true Cv (ev ▸ R) Tv) fun t ⟨_,Vt,Ot,Kt⟩ => ?_
  rw [ev] at Ot
  refine ⟨by rw [Vt,Ev],?_,?_,(Ku.trans Kv).trans Kt⟩
  · have Pt : wordsVal t.mem base (context n) n=m := by
      rw [wordsVal_eq_val32,Ot.val32 R nw (by
        rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide) (by
        rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide),←wordsVal_eq_val32,Pv]
    have Rt : wordsVal t.mem base (context n+8*n) n=2^(128*n)%m := by
      rw [wordsVal_eq_val32,Ot.val32 R nw (by
        rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide) (by
        rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide),←wordsVal_eq_val32,Rv]
    exact VG.Proof.Mont.X86.Comb.context_canonical (L := layout n e) Pt Rt (power_preserves_tableS h R nw Tv Ot)
  · have a : OutsS base (s.gpr .esp) (prepareRanges n e) s.mem u.mem := Ou.mono (by
      intro r hr; exact List.mem_append_left _ (List.mem_append_left _ hr))
    have b : OutsS base (s.gpr .esp) (prepareRanges n e) u.mem v.mem := Ov.mono (by
      intro r hr; exact List.mem_append_left _ (List.mem_append_right _ hr))
    have c : OutsS base (s.gpr .esp) (prepareRanges n e) v.mem t.mem := Ot.mono (fun _ hr => List.mem_append_right _ hr)
    exact (a.trans b).trans c

end VG.Proof.Dsa.X86.Comb

end

end

/-! Common functional boundary for the public and private comb helpers. -/

-- Formerly `VerifiedGarbage/Proof/Dsa/X86/Comb/PrivateCore.lean`, which only this module imported.
section

/-! Private powers reuse exactly the retained public context supplied by the caller. -/

@[expose] public section
namespace VG.Proof.Dsa.X86.Comb
open VG VG.X86 VG.Impl.Dsa.X86.Comb VG.Impl.Mont.X86 VG.Impl.Mont.X86.Dynamic
open VG.Proof.Mont VG.Proof.Mont.X86 VG.Proof.Mont.X86.Dynamic
open VG.Proof.Dsa.X86.Pow (OutsS)
open VG.Proof.Mont.X86.Comb (TableAt)

def privateRanges (n e : Nat) : List (Nat × Nat) := setupRanges n ++ powerRanges n e

theorem private_core_ok {n e m : Nat} {base : Addr} {s : State}
    (h : Supported n e) (hs : Scr s base (layout n e).size)
    (R : CallRoom (s.gpr .esp) base (layout n e).size)
    (hv : wordsVal s.mem base (slot n 0) n=m) (hm : 1<m) (odd : m%2=1)
    (H : Spec.Rsa.wordsAt s.mem (off base (context n)) (Proof.Dsa.FixedBaseComb.contextWords (layout n e))=
      Proof.Dsa.FixedBaseComb.context (layout n e) m (wordsVal s.mem base (slot n 5) n)) :
    WP isa (core false n e) s fun t =>
      wordsVal t.mem base (slot n 6) n=
        wordsVal s.mem base (slot n 5) n ^ val32 s.mem base (slot n 8) e % m ∧
      OutsS base (s.gpr .esp) (privateRanges n e) s.mem t.mem ∧ Keeps powerClob s t := by
  have L := table_layout h
  have T : TableAt n (context n) m (wordsVal s.mem base (slot n 5) n) (32*e) base (fun _ => True) s.mem :=
    VG.Proof.Mont.X86.Comb.table_of_context (L := layout n e) (by omega_using [hm])
      (hv ▸ wordsVal_lt s.mem base (slot n 0) n) H
  have size : contextBytes n≤(layout n e).size := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  unfold core
  simp only [Bool.false_eq_true,ite_false]
  refine WP.seq (WP.mono (contextStart_ok hs L.positive size hv hm odd) fun u ⟨Cu,_,Ou,Ku⟩ => ?_)
  have Tu := T.outs L hs Ou (by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide)
  have Eu : val32 u.mem base (slot n 8) e=val32 s.mem base (slot n 8) e := Ou.val32 (by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide) (by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide)
  have eu : u.gpr .esp = s.gpr .esp := Ku.1 _ (by decide)
  refine WP.mono (power_ok h false Cu (eu ▸ R) Tu) fun t ⟨_,V,O,K⟩ => ⟨by rw [V,Eu],?_,Ku.trans K⟩
  rw [eu] at O
  exact (OutsS.of_outs (Ou.mono (fun _ hr => List.mem_append_left _ hr))).trans
    (O.mono (fun _ hr => List.mem_append_right _ hr))

end VG.Proof.Dsa.X86.Comb
end

end

@[expose] public section
namespace VG.Proof.Dsa.X86.Comb
open VG VG.X86 VG.Impl.Dsa.X86.Comb VG.Impl.Mont.X86.Dynamic
open VG.Proof.Mont VG.Proof.Mont.X86 VG.Proof.Mont.X86.Dynamic
open VG.Proof.Dsa.X86.Pow (OutsS)

def coreRanges (prepare : Bool) (n e : Nat) : List (Nat × Nat) :=
  if prepare then prepareRanges n e else privateRanges n e

def canonical (n e m g : Nat) (base : Addr) (mem : Mem) : Prop :=
  Spec.Rsa.wordsAt mem (off base (context n)) (Proof.Dsa.FixedBaseComb.contextWords (layout n e))=
    Proof.Dsa.FixedBaseComb.context (layout n e) m g

theorem core_ok {n e m : Nat} {base : Addr} {s : State}
    (h : Supported n e) (prepare : Bool) (hs : Scr s base (layout n e).size)
    (R : CallRoom (s.gpr .esp) base (layout n e).size)
    (hv : wordsVal s.mem base (slot n 0) n=m) (hm : 1<m) (odd : m%2=1)
    (H : prepare=false → canonical n e m (wordsVal s.mem base (slot n 5) n) base s.mem) :
    WP isa (core prepare n e) s fun t =>
      wordsVal t.mem base (slot n 6) n=
        wordsVal s.mem base (slot n 5) n ^ val32 s.mem base (slot n 8) e % m ∧
      (prepare=true → canonical n e m (wordsVal s.mem base (slot n 5) n) base t.mem) ∧
      OutsS base (s.gpr .esp) (coreRanges prepare n e) s.mem t.mem ∧ Keeps powerClob s t := by
  cases prepare with
  | true => exact WP.mono (prepare_core_ok h hs R hv hm odd) fun t ⟨V,C,O,K⟩ => ⟨V,fun _ => C,O,K⟩
  | false => exact WP.mono (private_core_ok h hs R hv hm odd (H rfl)) fun t ⟨V,O,K⟩ => ⟨V,(fun eq => Bool.noConfusion eq),O,K⟩

end VG.Proof.Dsa.X86.Comb

end

end

/-! ### `Dsa.X86.Comb.BodyWide`, which this module and modules that import it used -/

section

/-! ### `Dsa.X86.Comb.Body`, which this module and modules that import it used -/

section

/-! Both comb helpers share the existing DSA register-save and restore boundary. -/

@[expose] public section
namespace VG.Proof.Dsa.X86.Comb
open VG VG.X86 VG.X86.Spill VG.Impl.Dsa.X86.Comb VG.Impl.Mont.X86.Dynamic
open VG.Proof.Mont VG.Proof.Mont.X86 VG.Proof.Mont.X86.Dynamic
open VG.Proof.Dsa.X86.Pow (OutsS)

def scratch (prepare : Bool) (n : Nat) : List (Nat × Nat) :=
  VG.Impl.Dsa.X86.Pow.scratch n ++ if prepare then [(context n,272*n)] else []

theorem core_ranges_scratch {n e : Nat} (h : Supported n e) (prepare : Bool) :
    ∀ r ∈ coreRanges prepare n e, ∃ w ∈ scratch prepare n, w.1≤r.1 ∧ r.1+r.2≤w.1+w.2 := by
  cases prepare <;>
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide

theorem core_saved {n e : Nat} {base : Addr} {sp : BitVec 32} {s t : State} {g : Reg → BitVec 32}
    (h : Supported n e) (prepare : Bool) (R : CallRoom sp base (layout n e).size)
    (nw : base.toNat + (layout n e).size ≤ 2 ^ 32) (O : OutsS base sp (coreRanges prepare n e) s.mem t.mem)
    (H : Saved s.mem (off base) g VG.Impl.Dsa.X86.Pow.slots) :
    Saved t.mem (off base) g VG.Impl.Dsa.X86.Pow.slots := by
  intro p hp
  have hp' : 8≤p.2 ∧ p.2+4≤24 := by
    simp only [VG.Impl.Dsa.X86.Pow.slots,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl <;> decide
  have apart : ∀ r ∈ coreRanges prepare n e, r.1+r.2≤8 ∨ 24≤r.1 := by
    cases prepare <;>
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  have hz : 24 ≤ (layout n e).size := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  rw [O.readW32 R nw (fun r hr => by have := apart r hr; omega_using [hp', this]) (by omega_using [hz, hp'])]
  exact H p hp

theorem body_ok {n e m : Nat} {base : Addr} {s : State}
    (h : Supported n e) (prepare : Bool) (E : Pow.Entry s base (layout n e).size)
    (R : CallRoom (s.gpr .esp) base (layout n e).size)
    (hv : wordsVal s.mem base (slot n 0) n=m) (hm : 1<m) (odd : m%2=1)
    (H : prepare=false → canonical n e m (wordsVal s.mem base (slot n 5) n) base s.mem) :
    WP isa (body prepare n e) s fun t =>
      wordsVal t.mem base (slot n 6) n=
        wordsVal s.mem base (slot n 5) n ^ val32 s.mem base (slot n 8) e % m ∧
      (prepare=true → canonical n e m (wordsVal s.mem base (slot n 5) n) base t.mem) ∧
      OutsS base (s.gpr .esp) (scratch prepare n) s.mem t.mem ∧
      (∀ r ∈ calleeSaved, t.gpr r=s.gpr r) ∧ t.rd=s.rd ∧ t.wr=s.wr := by
  refine WP.of_fp (show noFp (body prepare n e) = true by
    family_decide (rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> cases prepare) => lit_decide) ?_
  have nw := E.nowrap
  have hz24 : 24≤(layout n e).size := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  unfold body
  refine WP.seq (WP.mono (Pow.save_ok E hz24) fun u ⟨Su,Saved,Ou,Ku⟩ => ?_)
  have vals : ∀ {d k : Nat}, 24≤d → d+4*k≤2^64 → val32 u.mem base d k=val32 s.mem base d k :=
    fun hd hk => Ou.val32 (by omega_using [hd]) hk
  have bounds : 24≤slot n 0 ∧ slot n 0+8*n≤2^64 ∧ 24≤slot n 5 ∧ slot n 5+8*n≤2^64 ∧
      24≤slot n 8 ∧ slot n 8+4*e≤2^64 ∧ 24≤context n ∧
      context n+8*Proof.Dsa.FixedBaseComb.contextWords (layout n e)≤2^64 := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  have V : wordsVal u.mem base (slot n 0) n=m := by
    rw [wordsVal_eq_val32,vals bounds.1 (by have := bounds.2.1; omega_using [bounds]),←wordsVal_eq_val32,hv]
  have G : wordsVal u.mem base (slot n 5) n=wordsVal s.mem base (slot n 5) n := by
    rw [wordsVal_eq_val32,wordsVal_eq_val32]
    exact vals bounds.2.2.1 (by have := bounds.2.2.2.1; omega_using [bounds])
  have X : val32 u.mem base (slot n 8) e=val32 s.mem base (slot n 8) e :=
    vals bounds.2.2.2.2.1 bounds.2.2.2.2.2.1
  have Hu : prepare=false → canonical n e m (wordsVal u.mem base (slot n 5) n) base u.mem := by
    intro hp
    unfold canonical
    rw [wordsAt_canonical,Ou.wordsVal (.inr bounds.2.2.2.2.2.2.1) bounds.2.2.2.2.2.2.2,←wordsAt_canonical,G]
    exact H hp
  have uesp : u.gpr .esp = s.gpr .esp := Ku.1 _ (by decide)
  refine WP.seq (WP.mono (core_ok h prepare Su (uesp ▸ R) V hm odd Hu) fun v ⟨Vv,Cv,Ov,Kv⟩ => ?_)
  rw [uesp] at Ov
  refine WP.mono (Pow.restore_ok (Su.of_keeps Kv (by decide)) hz24 (core_saved h prepare R nw Ov Saved))
    fun t R hbp => ⟨by rw [R.mem,Vv,G,X],?_,?_,R.abiFp (by decide) (by decide) ?_ hbp,?_,?_⟩
  · intro hp
    unfold canonical
    rw [R.mem]
    simpa only [canonical,G] using Cv hp
  · rw [R.mem]
    have saveFrame : Outs base (scratch prepare n) s.mem u.mem :=
      Outs.of_outside (Ou.mono (o' := 0) (n' := 64) (by decide) (by decide)) (by simp [scratch,VG.Impl.Dsa.X86.Pow.scratch])
    exact (OutsS.of_outs saveFrame).trans (Ov.cover (core_ranges_scratch h prepare))
  · exact (Kv.1 _ (by decide)).trans (Ku.1 _ (by decide))
  · rw [R.rd,Kv.2.1,Ku.2.1]
  · rw [R.wr,Kv.2.2,Ku.2.2]

end VG.Proof.Dsa.X86.Comb

end

end

/-! Lift the fixed workspace proof to any allocation large enough for the helper. -/

@[expose] public section
namespace VG.Proof.Dsa.X86.Comb
open VG VG.X86 VG.Impl.Dsa.X86.Comb VG.Impl.Mont.X86.Dynamic
open VG.Proof.Mont VG.Proof.Mont.X86 VG.Proof.Mont.X86.Dynamic
open VG.Proof.Dsa.X86.Pow (OutsS)

theorem noSp_seq {a b : Prog isa} (A : NoSp a) (B : NoSp b) : NoSp (.seq a b) := fun i hi =>
  (List.mem_append.mp hi).elim (A i) (B i)

theorem noSp_loop {b : Prog isa} {c : Cond} (B : NoSp b) : NoSp (.loop b c) := B

theorem noSp_ite {c : Cond} {a b : Prog isa} (A : NoSp a) (B : NoSp b) : NoSp (.ite c a b) := fun i hi =>
  (List.mem_append.mp hi).elim (A i) (B i)

theorem stack_seq {a b : Prog isa} {k : Nat} (A : stackUse a ≤ k) (B : stackUse b ≤ k) :
    stackUse (.seq a b) ≤ k := Nat.max_le.mpr ⟨A, B⟩

theorem stack_loop {b : Prog isa} {c : Cond} {k : Nat} (B : stackUse b ≤ k) : stackUse (.loop b c) ≤ k := B

theorem stack_ite {c : Cond} {a b : Prog isa} {k : Nat} (A : stackUse a ≤ k) (B : stackUse b ≤ k) :
    stackUse (.ite c a b) ≤ k := Nat.max_le.mpr ⟨A, B⟩

theorem stack_block {is : List Instr} {k : Nat} : stackUse (.block is : Prog isa) ≤ k := Nat.zero_le k

section
variable {n e : Nat}

/-- The pieces of a helper, down to its products and the code between them. -/
macro "comb_pieces" : tactic => `(tactic|
  simp only [setup, setupSquares, VG.Impl.Mont.X86.Comb.combBuild, VG.Impl.Mont.X86.Comb.buildStart,
    VG.Impl.Mont.X86.Comb.encode, VG.Impl.Mont.X86.Comb.buildColumns, VG.Impl.Mont.X86.Comb.columnStep,
    repeatSquaresWith, squareStepWith, VG.Impl.Mont.X86.Comb.buildSubsets, VG.Impl.Mont.X86.Comb.subsetStep,
    VG.Impl.Mont.X86.Comb.combPower, VG.Impl.Mont.X86.Comb.powerStep, VG.Impl.Mont.X86.Comb.powerLookup,
    VG.Impl.Mont.X86.Comb.powerDigits, VG.Impl.Mont.X86.Comb.seq, List.foldr_cons, List.foldr_nil])

theorem core_noSp (h : Supported n e) (prepare : Bool) : NoSp (core prepare n e) := by
  have M : ∀ o a b, NoSp (VG.Impl.Dsa.X86.Pow.mul n o a b) := VG.Proof.Dsa.X86.Pow.mul_noSp n
  unfold core
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> cases prepare <;>
    simp only [Bool.false_eq_true, ite_true, ite_false] <;> comb_pieces <;>
    repeat (first | with_reducible exact M _ _ _ | with_reducible apply noSp_seq | with_reducible apply noSp_loop |
      with_reducible apply noSp_ite | exact NoSp.of_all (by kernel_rfl))

theorem body_noSp (h : Supported n e) (prepare : Bool) : NoSp (body prepare n e) := by
  unfold body
  exact noSp_seq (NoSp.of_all (by kernel_rfl)) (noSp_seq (core_noSp h prepare) (NoSp.of_all (by kernel_rfl)))

theorem core_stack (h : Supported n e) (prepare : Bool) : stackUse (core prepare n e) ≤ 96 := by
  have M : ∀ o a b, stackUse (VG.Impl.Dsa.X86.Pow.mul n o a b) ≤ 96 := fun o a b =>
    Nat.le_of_eq (VG.Proof.Dsa.X86.Pow.mul_stackUse n o a b)
  unfold core
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> cases prepare <;>
    simp only [Bool.false_eq_true, ite_true, ite_false] <;> comb_pieces <;>
    repeat (first | exact M _ _ _ | with_reducible apply stack_seq | with_reducible apply stack_loop |
      with_reducible apply stack_ite | exact Nat.le_of_eq_of_le (by kernel_rfl) (Nat.zero_le 96))

/-- A helper uses the 96 bytes of stack of a product's call. -/
theorem body_stack (h : Supported n e) (prepare : Bool) : stackUse (body prepare n e) ≤ 96 := by
  unfold body
  exact stack_seq stack_block (stack_seq (core_stack h prepare) stack_block)

end

def narrowState (n e : Nat) (base : Addr) (s : State) : State :=
  s.withRegions (s.rd++s.wr) [⟨base,(layout n e).size⟩]

theorem narrowResources {n e size : Nat} {base : Addr} {s : State}
    (E : Pow.Entry s base size) (hz : (layout n e).size≤size) :
    Pow.Entry (narrowState n e base s) base (layout n e).size ∧
      Covers ((s.rd++s.wr)++[⟨base,(layout n e).size⟩]) (s.rd++s.wr) ∧
      Covers [⟨base,(layout n e).size⟩] s.wr := by
  let rd := s.rd++s.wr
  let wr : List Region := [⟨base,(layout n e).size⟩]
  have En : Pow.Entry (s.withRegions rd wr) base (layout n e).size := by
    refine ⟨?_,E.base_eq,List.mem_singleton_self _,?_,?_⟩
    · obtain ⟨r,hr,hc⟩ := E.arg
      exact ⟨r,List.mem_append_left _ hr,hc⟩
    · have := E.nowrap; omega_using [hz, this]
    · have := E.stk
      change StkOk (s.gpr .esp) base (layout n e).size
      unfold StkOk at *; omega_using [hz, this]
  have writable : Covers wr s.wr := Covers.one ⟨⟨base,size⟩,E.wr,by
    change (base-base).toNat+(layout n e).size≤size
    simpa only [BitVec.sub_self,BitVec.toNat_zero,Nat.zero_add] using hz⟩
  have readable : Covers (rd++wr) (s.rd++s.wr) := Covers.append_left (Covers.refl _)
    (writable.trans (Covers.of_mem (fun _ hr => List.mem_append_right _ hr)))
  exact ⟨En,readable,writable⟩

theorem body_wide_ok {n e m size : Nat} {base : Addr} {s : State}
    (h : Supported n e) (prepare : Bool) (E : Pow.Entry s base size) (R : CallRoom (s.gpr .esp) base size)
    (hz : (layout n e).size≤size)
    (hv : wordsVal s.mem base (slot n 0) n=m) (hm : 1<m) (odd : m%2=1)
    (H : prepare=false → canonical n e m (wordsVal s.mem base (slot n 5) n) base s.mem) :
    WP isa (body prepare n e) s fun t =>
      wordsVal t.mem base (slot n 6) n=
        wordsVal s.mem base (slot n 5) n ^ val32 s.mem base (slot n 8) e % m ∧
      (prepare=true → canonical n e m (wordsVal s.mem base (slot n 5) n) base t.mem) ∧
      OutsS base (s.gpr .esp) (scratch prepare n) s.mem t.mem ∧
      (∀ r ∈ calleeSaved, t.gpr r=s.gpr r) ∧ t.rd=s.rd ∧ t.wr=s.wr := by
  obtain ⟨En,readable,writable⟩ := narrowResources E hz
  have Rn : CallRoom ((narrowState n e base s).gpr .esp) base (layout n e).size :=
    ⟨R.low, fun x h₁ h₂ => R.apart x h₁ (by simp only [Region.Contains] at h₂ ⊢; omega_using [h₂, hz])⟩
  exact WP.narrowSp (body_ok h prepare En Rn hv hm odd H) readable writable (body_noSp h prepare)
    (Nat.le_trans (body_stack h prepare) R.low) fun t R W _ ⟨V,C,O,K,_,_⟩ => ⟨V,C,O,K,R,W⟩

end VG.Proof.Dsa.X86.Comb

end

end

/-! The comb helpers' scratch regions fit in their layout. -/

@[expose] public section
namespace VG.Proof.Dsa.X86.Comb
open VG VG.X86 VG.Impl.Dsa.X86.Comb VG.Impl.Mont.X86.Dynamic
open VG.Proof.Mont VG.Proof.Mont.X86

theorem scratch_fits {n e : Nat} (h : Supported n e) (prepare : Bool) :
    ∀ r ∈ scratch prepare n, r.1+r.2≤(layout n e).size := by
  cases prepare <;>
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide

end VG.Proof.Dsa.X86.Comb
