module

public import VerifiedGarbage.Proof.Camellia.Common
public import VerifiedGarbage.Proof.Camellia.AArch64.Serial.Rounds
import VerifiedGarbage.Proof.Framework.Interleave
public import VerifiedGarbage.Proof.Camellia.AArch64.Serial.Block
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Camellia.SerialPure
public import VerifiedGarbage.Spec.Camellia.Ctr
import VerifiedGarbage.Proof.Camellia.CtrCipher
public import VerifiedGarbage.Proof.Camellia.AArch64.Serial.State
public import VerifiedGarbage.Proof.Camellia.AArch64.Serial.Lookup
import VerifiedGarbage.Proof.Sm4.AArch64.Serial.Lookup
import VerifiedGarbage.Proof.Sm4.AArch64.Serial.Load
import VerifiedGarbage.Proof.Sm4.AArch64.Imm
import VerifiedGarbage.Proof.Framework.AArch64.Tbl
import VerifiedGarbage.Proof.Framework.AArch64.SimdMem
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith

/-! ### `Camellia.AArch64.Serial.Body`, which only this module used -/

section

/-! ### `Camellia.AArch64.Serial.Kernel`, which only this module used -/

section

/-! # Composition of the serial core's read-only arithmetic kernel -/

@[expose] public section
namespace VG.Proof.Camellia.AArch64.Serial
open VG VG.AArch64 VG.Impl.Camellia.AArch64.Serial

structure Stable (s t : State) : Prop where
  regs : ∀ r, r ∉ written → t.gpr r = s.gpr r
  mem : t.mem = s.mem
  rd : t.rd = s.rd
  wr : t.wr = s.wr
  sp : t.sp = s.sp

theorem Stable.trans {s t u : State} (h : Stable s t) (g : Stable t u) : Stable s u :=
  ⟨fun r hr => (g.regs r hr).trans (h.regs r hr),g.mem.trans h.mem,
    g.rd.trans h.rd,g.wr.trans h.wr,g.sp.trans h.sp⟩

theorem Stable.keys {s t : State} (h : Stable s t) : keyWord t = keyWord s := by
  funext j
  simp only [keyWord,h.mem,h.regs .x2 (by decide)]

structure Context (s : State) : Prop where
  constants : Constants s
  masks : Masks s
  table : Table s
  read : ∀ j < 34, InRegions (s.rd ++ s.wr) (s.gpr .x2+BitVec.ofNat 64 (256+8*j)) 8

theorem Context.read_stable {s t : State} (h : Context s) (hs : Stable s t) :
    ∀ j < 34, InRegions (t.rd ++ t.wr) (t.gpr .x2+BitVec.ofNat 64 (256+8*j)) 8 := by
  intro j hj
  rw [hs.rd,hs.wr,hs.regs .x2 (by decide)]
  exact h.read j hj

theorem six_step {s : State} (h : Context s) (k : Nat) (hk : k+6 ≤ 34) :
    ∃ t, runBlock isa (six k) s = some t ∧ Context t ∧ Stable s t ∧
      halves t = pairs (keyWord s) k 3 (halves s) := by
  obtain ⟨t,he,hv,hc,hm,ht,hg,hmem,hrd,hwr,hsp⟩ :=
    six_run s k hk h.constants h.masks h.table h.read
  have hs : Stable s t := ⟨hg,hmem,hrd,hwr,hsp⟩
  exact ⟨t,he,⟨hc,hm,ht,h.read_stable hs⟩,hs,hv⟩

theorem fl_step {s : State} (h : Context s) (k : Nat) (hk : k+1 < 34) :
    ∃ t, runBlock isa (flPair k) s = some t ∧ Context t ∧ Stable s t ∧
      halves t = (Spec.Camellia.fl (halves s).1 (keyWord s k),
        Spec.Camellia.flinv (halves s).2 (keyWord s (k+1))) := by
  obtain ⟨t,he,hv,hc,hm,ht,hg,hmem,hrd,hwr,hsp⟩ :=
    flPair_run s k hk h.constants h.masks h.table h.read
  have hs : Stable s t := ⟨hg,hmem,hrd,hwr,hsp⟩
  exact ⟨t,he,⟨hc,hm,ht,h.read_stable hs⟩,hs,hv⟩

end VG.Proof.Camellia.AArch64.Serial

end

end


/-! # The complete 18- or 24-round serial kernel and output whitening -/

@[expose] public section
namespace VG.Proof.Camellia.AArch64.Serial
open VG VG.AArch64 VG.AArch64.RegUpd VG.Impl.Camellia.AArch64.Serial

/-- The subkeys in reach, for `x2` moved over up to three groups. -/
def Reach (s : State) : Prop :=
  ∀ j < 58, InRegions (s.rd ++ s.wr) (s.gpr .x2+BitVec.ofNat 64 (256+8*j)) 8

/-- `u` comes after `s`, with `x2` moved on over `i` groups. -/
structure Moved (s : State) (i : Nat) (u : State) : Prop where
  ctx : Context u
  x2 : u.gpr .x2 = s.gpr .x2+BitVec.ofNat 64 (64*i)
  regs : ∀ r, r ∉ written → r ≠ .x2 → u.gpr r = s.gpr r
  mem : u.mem = s.mem
  rd : u.rd = s.rd
  wr : u.wr = s.wr

theorem Moved.stable {s u v : State} {i : Nat} (h : Moved s i u) (hc : Context v) (hs : Stable u v) : Moved s i v :=
  ⟨hc,(hs.regs _ (by decide)).trans h.x2,fun r hr h2 => (hs.regs r hr).trans (h.regs r hr h2),
    hs.mem.trans h.mem,hs.rd.trans h.rd,hs.wr.trans h.wr⟩

theorem Moved.key {s u : State} {i : Nat} (h : Moved s i u) (j : Nat) : keyWord u j = keyWord s (j+8*i) := by
  simp only [keyWord,h.mem,h.x2]
  rw [VG.Offset.add_add,show 64*i+(256+8*j) = 256+8*(j+8*i) by omega_using []]

/-- A write of `x8`. -/
theorem write8 {s : State} (h : Context s) (v : BitVec 64) :
    Context (s.write .x .x8 v) ∧ Stable s (s.write .x .x8 v) := by
  have hs : Stable s (s.write .x .x8 v) := ⟨fun r hr => gpr_write_of_ne _ _ _ fun h =>
    hr (h ▸ (by decide : Reg.x8 ∈ written)),rfl,rfl,rfl,rfl⟩
  exact ⟨⟨h.constants,h.masks.of_regs fun r hr => hs.regs r (by revert r; decide),h.table,h.read_stable hs⟩,hs⟩

theorem test18 : ∀ i < 18/6, (BitVec.ofNat 64 18 >>> 3 <<< 6-BitVec.ofNat 64 (64*i) != 0) = decide (i+1 < 18/6) := by
  decide

theorem test24 : ∀ i < 24/6, (BitVec.ofNat 64 24 >>> 3 <<< 6-BitVec.ofNat 64 (64*i) != 0) = decide (i+1 < 24/6) := by
  decide

/-- How far `x2` is from the last group's base. -/
theorem groupTest_run {s u : State} {R i : Nat} (hR : R = 18 ∨ R = 24) (h1 : s.gpr .x1 = BitVec.ofNat 64 R)
    (h25 : s.gpr .x2 = s.gpr .x5) (hi : i < R/6) (h : Moved s i u) :
    ∃ t, runBlock isa groupTest u = some t ∧ Context t ∧ Stable u t ∧ halves t = halves u ∧
      (t.gpr .x8 != 0) = decide (i+1 < R/6) := by
  let a := u.write .x .x8 (u.gpr .x1 >>> 3)
  let b := a.write .x .x8 (a.gpr .x8 <<< 6)
  let c := b.write .x .x8 (b.gpr .x8+b.gpr .x5)
  let t := c.write .x .x8 (c.gpr .x8-c.gpr .x2)
  obtain ⟨ac,as⟩ := write8 h.ctx (u.gpr .x1 >>> 3)
  obtain ⟨bc,bs⟩ := write8 ac (a.gpr .x8 <<< 6)
  obtain ⟨cc,cs⟩ := write8 bc (b.gpr .x8+b.gpr .x5)
  obtain ⟨tc,ts⟩ := write8 cc (c.gpr .x8-c.gpr .x2)
  have hs := ((as.trans bs).trans cs).trans ts
  refine ⟨t,rfl,tc,hs,?_,?_⟩
  · simp only [halves,t,c,b,a,gpr_write_of_ne _ _ _ (by decide : Reg.x6 ≠ .x8),
      gpr_write_of_ne _ _ _ (by decide : Reg.x7 ≠ .x8)]
  · have e : t.gpr .x8 = BitVec.ofNat 64 R >>> 3 <<< 6-BitVec.ofNat 64 (64*i) := by
      simp only [t,c,b,a,gpr_write_self,BitVec.setWidth_eq,gpr_write_of_ne _ _ _ (by decide : Reg.x5 ≠ .x8),
        gpr_write_of_ne _ _ _ (by decide : Reg.x2 ≠ .x8)]
      rw [h.regs .x1 (by decide) (by decide),h.regs .x5 (by decide) (by decide),h1,h.x2,h25,
        BitVec.add_comm (_ <<< _),VG.Offset.add_sub_add_left]
    rw [e]
    rcases hR with rfl | rfl
    · exact test18 i hi
    · exact test24 i hi

/-- A group of six rounds. -/
theorem group_wp {s u : State} {R i : Nat} (hR : R = 18 ∨ R = 24) (h1 : s.gpr .x1 = BitVec.ofNat 64 R)
    (h25 : s.gpr .x2 = s.gpr .x5) (hi : i < R/6) (hr : Reach s) (h : Moved s i u)
    (hh : halves u = VG.Proof.Camellia.groupsN (R/6) (keyWord s) i (halves s)) :
    WP isa groupBody u fun t => Moved s (if i+1 < R/6 then i+1 else i) t ∧
      (t.gpr .x8 != 0) = decide (i+1 < R/6) ∧
      halves t = VG.Proof.Camellia.groupsN (R/6) (keyWord s) (i+1) (halves s) := by
  have hg : R/6 ≤ 4 := by rcases hR with rfl | rfl <;> decide
  obtain ⟨a,ae,ac,as,av⟩ := six_step h.ctx 2 (by decide)
  obtain ⟨b,be,bc,bs,bh,b8⟩ := groupTest_run hR h1 h25 hi (h.stable ac as)
  have bm := (h.stable ac as).stable bc bs
  have hv : halves b = pairs (keyWord u) 2 3 (halves u) := bh.trans av
  have hg6 : VG.Proof.Camellia.groupsN (R/6) (keyWord s) (i+1) (halves s) =
      if i+1 < R/6 then (Spec.Camellia.fl (halves b).1 (keyWord s (8+8*i)),
        Spec.Camellia.flinv (halves b).2 (keyWord s (9+8*i))) else halves b := by
    rw [VG.Proof.Camellia.groupsN_succ,← hh,hv]
    simp only [VG.Proof.Camellia.group,pairs,List.range_succ,List.range_zero,List.foldl_append,List.foldl_cons,
      List.foldl_nil,List.nil_append,Nat.reduceAdd,Nat.reduceMul,h.key]
  refine WP.seq (WP.of_runBlock ⟨b,by rw [VG.Interleave.runBlock_append,ae,Option.bind_some,be],?_⟩)
  have ev : isa.eval (.nonzero .x .x8) b = some (decide (i+1 < R/6)) := by
    change some (b.read .x .x8 != 0) = _
    simp only [State.read,Size.bits,BitVec.setWidth_eq,b8]
  refine WP.ite _ ev (fun hl => ?_) (fun hl => ?_)
  · have hl := of_decide_eq_true hl
    obtain ⟨c,ce,cc,cs,cv⟩ := fl_step bm.ctx 8 (by decide)
    have cm := bm.stable cc cs
    let e := c.write .x .x2 (c.gpr .x2+BitVec.ofNat 64 64)
    have e2 : e.gpr .x2 = s.gpr .x2+BitVec.ofNat 64 (64*(i+1)) := by
      simp only [e,gpr_write_self,BitVec.setWidth_eq]
      rw [cm.x2,VG.Offset.add_add,show 64*i+64 = 64*(i+1) by omega_using []]
    have eo : ∀ q, q ≠ .x2 → e.gpr q = c.gpr q := fun q hn => gpr_write_of_ne _ _ _ hn
    have em : Moved s (i+1) e := by
      refine ⟨⟨cm.ctx.constants,cm.ctx.masks.of_regs fun q hm => eo q (by revert q; decide),cm.ctx.table,
        fun j hj => ?_⟩,e2,fun q hn h2 => (eo q h2).trans (cm.regs q hn h2),cm.mem,cm.rd,cm.wr⟩
      rw [e2,rd_write,wr_write,cm.rd,cm.wr,VG.Offset.add_add,
        show 64*(i+1)+(256+8*j) = 256+8*(j+8*(i+1)) by omega_using []]
      exact hr _ (by omega_using [hg,hl,hj])
    let t := e.write .x .x8 ((1 : BitVec 16).setWidth 64 <<< (16*0))
    obtain ⟨tc,ts⟩ := write8 em.ctx ((1 : BitVec 16).setWidth 64 <<< (16*0))
    refine WP.of_runBlock ⟨t,by
      rw [VG.Interleave.runBlock_append,ce,Option.bind_some,runBlock_cons,exec_addImm_x (by decide),runStep_some]
      simp only [State.read,Size.bits,BitVec.setWidth_eq]
      rfl,?_,?_,?_⟩
    · rw [ite_eq_left hl]; exact em.stable tc ts
    · rw [decide_eq_true hl,show t.gpr .x8 = _ from gpr_write_self _ _ _ _]; decide
    · rw [hg6,ite_eq_left hl,show halves t = halves c by
        simp only [halves,t,e,gpr_write_of_ne _ _ _ (by decide : Reg.x6 ≠ .x8),
          gpr_write_of_ne _ _ _ (by decide : Reg.x7 ≠ .x8),gpr_write_of_ne _ _ _ (by decide : Reg.x6 ≠ .x2),
          gpr_write_of_ne _ _ _ (by decide : Reg.x7 ≠ .x2)],cv,bm.key,bm.key]
  · have hl := of_decide_eq_false hl
    refine WP.block_nil ⟨?_,b8,?_⟩
    · rw [ite_eq_right hl]; exact bm
    · rw [hg6,ite_eq_right hl]

theorem body_wp {s : State} {R : Nat} (hR : R = 18 ∨ R = 24)
    (hx1 : s.gpr .x1 = BitVec.ofNat 64 R) (h25 : s.gpr .x2 = s.gpr .x5) (hc : Context s) (hr : Reach s)
    (hw0 : InRegions s.wr (s.gpr .x5+BitVec.ofNat 64 768) 8)
    (hw1 : InRegions s.wr (s.gpr .x5+BitVec.ofNat 64 776) 8)
    (m : BitVec 128)
    (initial : halves s = ((m >>> 64).setWidth 64 ^^^ keyWord s 0,m.setWidth 64 ^^^ keyWord s 1)) :
    WP isa cryptBody s fun t =>
      (∀ r, r ∉ written → r ≠ .x2 → t.gpr r = s.gpr r) ∧
      Frame [⟨s.gpr .x5+BitVec.ofNat 64 768,16⟩] s.mem t.mem ∧
      Spec.Aes.bytesAt t.mem (s.gpr .x5+BitVec.ofNat 64 768) 16 =
        (Spec.Camellia.encodeBlock (VG.Proof.Camellia.cryptWords (R/6) (keyWord s) m)).toList ∧
      t.rd = s.rd ∧ t.wr = s.wr := by
  have hg : 3 ≤ R/6 := by rcases hR with rfl | rfl <;> decide
  refine WP.seq (WP.mono (Q := fun u : State => Moved s (R/6-1) u ∧
      halves u = VG.Proof.Camellia.groups (R/6) (keyWord s) (halves s)) ?_ fun u ⟨um,hu⟩ => ?_)
  · refine WP.loop (M := isa) (fun n u => ∃ i, n = R/6-i ∧ i < R/6 ∧ Moved s i u ∧
      halves u = VG.Proof.Camellia.groupsN (R/6) (keyWord s) i (halves s))
      (fun n u hn => ?_) (R/6) s
      ⟨0,rfl,by omega_using [hg],⟨hc,(BitVec.add_zero _).symm,fun _ _ _ => rfl,rfl,rfl,rfl⟩,rfl⟩
    obtain ⟨i,rfl,hi,um,uh⟩ := hn
    refine WP.mono (group_wp hR hx1 h25 hi hr um uh) fun t ⟨tm,t8,th⟩ => ?_
    have te : isa.eval (.nonzero .x .x8) t = some (decide (i+1 < R/6)) := by
      change some (t.read .x .x8 != 0) = _
      simp only [State.read,Size.bits,BitVec.setWidth_eq,t8]
    by_cases hl : i+1 < R/6
    · right
      rw [ite_eq_left hl] at tm
      exact ⟨by rw [te,decide_eq_true hl],R/6-(i+1),by omega_using [hl],i+1,rfl,hl,tm,th⟩
    · left
      rw [ite_eq_right hl] at tm
      refine ⟨by rw [te,decide_eq_false hl],?_,?_⟩
      · rw [show R/6-1 = i by omega_using [hl,hi]]; exact tm
      · rw [th,show i+1 = R/6 by omega_using [hl,hi]]; rfl
  · have u5 : u.gpr .x5 = s.gpr .x5 := um.regs _ (by decide) (by decide)
    obtain ⟨t,te,to,tg,tf,trd,twr,_⟩ := whitening_run um.ctx.read
      (by rw [um.wr,u5]; exact hw0) (by rw [um.wr,u5]; exact hw1)
    refine WP.of_runBlock ⟨t,te,fun r hn h2 => (tg r hn).trans (um.regs r hn h2),?_,?_,
      trd.trans um.rd,twr.trans um.wr⟩
    · simpa only [um.mem,u5] using tf
    · change _ = (Spec.Camellia.encodeBlock (((halves u).2 ^^^ keyWord u 8) ++
          ((halves u).1 ^^^ keyWord u 9))).toList at to
      rw [hu,um.key,um.key,initial,show 8+8*(R/6-1) = 8*(R/6) by omega_using [hg],
        show 9+8*(R/6-1) = 8*(R/6)+1 by omega_using [hg],u5] at to
      exact to

end VG.Proof.Camellia.AArch64.Serial

end

end

/-! ### `Camellia.AArch64.Serial.Cipher`, which only this module used -/

section

/-! # Relating the raw memory kernel to the existing public Camellia cipher -/

@[expose] public section
namespace VG.Proof.Camellia.AArch64.Serial
open VG VG.AArch64

theorem cipher_eq_words {s : State} {B : Addr} {k : Nat × List (BitVec 64)}
    (hb : s.gpr .x2 = B) (h : Ready s.mem B k) :
    Spec.Camellia.cipher (Spec.Camellia.subkeysOfWords k.1 k.2)
      (Spec.Aes.bytesAt s.mem (B+BitVec.ofNat 64 768) 16) =
    (Spec.Camellia.encodeBlock (VG.Proof.Camellia.cryptWords (k.1/6) (keyWord s)
      (Spec.Camellia.decodeBlock (Spec.Camellia.blockAt s.mem (B+BitVec.ofNat 64 768))))).toList := by
  rw [VG.Proof.Camellia.cipher_bytes h.rounds]
  apply congrArg (fun x : BitVec 128 => (Spec.Camellia.encodeBlock x).toList)
  apply VG.Proof.Camellia.Serial.cryptWords_congr _ (by rcases h.rounds with hr | hr <;> simp [hr])
  intro i hi
  rw [keyWord,hb,readBE,h.keys i (by simpa only [Spec.Camellia.scheduleLength] using hi)]

end VG.Proof.Camellia.AArch64.Serial

end

end

/-! ### `Camellia.AArch64.Serial.Constants`, which only this module used -/

section

/-! # Loading the public substitution table and rotation masks -/

@[expose] public section
namespace VG.Proof.Camellia.AArch64.Serial
open VG VG.AArch64 VG.AArch64.RegUpd VG.AArch64.Tbl
open VG.Impl.Camellia.AArch64.Serial

theorem quarterConstants_run (s : State) :
    ∃ t, runBlock isa quarterConstants s = some t ∧ Constants t ∧
      (∀ r, r ≠ .x15 → t.gpr r = s.gpr r) ∧
      t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr ∧ t.sp = s.sp ∧
      (∀ v, v ≠ .v4 → v ≠ .v5 → v ≠ .v6 → t.v v = s.v v) :=
  VG.Proof.Sm4.AArch64.Serial.quarterConstants_run s

theorem loadSbox_ok (s : State)
    (readable : InRegions (s.rd ++ s.wr) (s.gpr .x5) 256)
    (bytes : ∀ k < 256, s.mem (s.gpr .x5 + BitVec.ofNat 64 k) =
      Spec.Camellia.sbox1Table.getD k 0) :
    WP isa (.block loadSbox) s fun t => Table t ∧ t = { s with v := t.v } := by
  refine WP.mono (VG.Proof.Sm4.AArch64.Serial.loads_ok s readable 16 (by decide))
    fun t ⟨ht,_,he⟩ => ⟨?_,he⟩
  intro k hk
  rw [tbyte,ht _ (by omega_using [hk])]
  change (s.mem.read _ 16).extractLsb' (8*(k%16)) 8 = _
  rw [Mem.extractLsb'_read s.mem _ (by omega_using []),VG.Offset.add_add,
    show 16*(k/16)+k%16 = k by omega_using []]
  exact bytes k hk

theorem maskConstants_run (s : State) :
    ∃ t, runBlock isa maskConstants s = some t ∧ Masks t ∧
      (∀ r, r ∉ maskRegs → t.gpr r = s.gpr r) ∧
      t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr ∧ t.sp = s.sp ∧ t.v = s.v := by
  obtain ⟨a,ae,av,ag,am,ard,awr⟩ := VG.Proof.Sm4.AArch64.imm_ok s .x0 keepIn
  obtain ⟨b,be,bv,bg,bm,brd,bwr⟩ := VG.Proof.Sm4.AArch64.imm_ok a .x3 inHigh
  obtain ⟨c,ce,cv,cg,cm,crd,cwr⟩ := VG.Proof.Sm4.AArch64.imm_ok b .x4 inLow
  obtain ⟨d,de,dv,dg,dm,drd,dwr⟩ := VG.Proof.Sm4.AArch64.imm_ok c .x9 keepOut
  obtain ⟨e,ee,ev,eg,em,erd,ewr⟩ := VG.Proof.Sm4.AArch64.imm_ok d .x13 outHigh
  obtain ⟨f,fe,fv,fg,fm,frd,fwr⟩ := VG.Proof.Sm4.AArch64.imm_ok e .x14 outLow
  obtain ⟨t,te,tv,tg,tm,trd,twr⟩ := VG.Proof.Sm4.AArch64.imm_ok f .x15 downLow
  have run : runBlock isa maskConstants s = some t := by
    rw [maskConstants,VG.Interleave.runBlock_append,VG.Interleave.runBlock_append,
      VG.Interleave.runBlock_append,VG.Interleave.runBlock_append,VG.Interleave.runBlock_append,
      VG.Interleave.runBlock_append,ae,Option.bind_some,be,Option.bind_some,ce,Option.bind_some,
      de,Option.bind_some,ee,Option.bind_some,fe,Option.bind_some,te]
  have hsp : t.sp = s.sp := by
    obtain ⟨_,t',hex,rfl⟩ := (WP.of_runBlock ⟨t,run,rfl⟩ : WP isa (.block maskConstants) s (· = t))
    exact Exec.sp hex
  refine ⟨t,run,?_,?_,by rw [tm,fm,em,dm,cm,bm,am],by rw [trd,frd,erd,drd,crd,brd,ard],
    by rw [twr,fwr,ewr,dwr,cwr,bwr,awr],hsp,VG.AArch64.Tbl.runBlock_v (by decide) run⟩
  · refine ⟨?_,?_,?_,?_,?_,?_,tv⟩
    · rw [tg _ (by decide),fg _ (by decide),eg _ (by decide),dg _ (by decide),cg _ (by decide),
        bg _ (by decide),av]
    · rw [tg _ (by decide),fg _ (by decide),eg _ (by decide),dg _ (by decide),cg _ (by decide),bv]
    · rw [tg _ (by decide),fg _ (by decide),eg _ (by decide),dg _ (by decide),cv]
    · rw [tg _ (by decide),fg _ (by decide),eg _ (by decide),dv]
    · rw [tg _ (by decide),fg _ (by decide),ev]
    · rw [tg _ (by decide),fv]
  · intro r hr
    simp only [maskRegs,List.mem_cons,List.not_mem_nil,or_false,not_or] at hr
    rw [tg r hr.2.2.2.2.2.2,fg r hr.2.2.2.2.2.1,eg r hr.2.2.2.2.1,dg r hr.2.2.2.1,cg r hr.2.2.1,
      bg r hr.2.1,ag r hr.1]

theorem constants_wp (s : State)
    (readable : InRegions (s.rd ++ s.wr) (s.gpr .x5) 256)
    (bytes : ∀ k < 256, s.mem (s.gpr .x5+BitVec.ofNat 64 k) = Spec.Camellia.sbox1Table.getD k 0) :
    WP isa (.block constants) s fun t => Constants t ∧ Masks t ∧ Table t ∧
      (∀ r, r ∉ maskRegs → t.gpr r = s.gpr r) ∧
      t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr ∧ t.sp = s.sp := by
  rw [constants,WP.block_append_iff,WP.block_append_iff]
  refine WP.mono (loadSbox_ok s readable bytes) fun a ⟨atab,ae⟩ => ?_
  obtain ⟨b,be,bc,bg,bm,brd,bwr,bsp,bvec⟩ := quarterConstants_run a
  refine WP.of_runBlock ⟨b,be,?_⟩
  obtain ⟨c,ce,cmask,cg,cm,crd,cwr,csp,cvec⟩ := maskConstants_run b
  refine WP.of_runBlock ⟨c,ce,?_,cmask,?_,?_,?_,?_,?_,?_⟩
  · simpa only [Constants,cvec] using bc
  · intro j hj
    rw [cvec,tbyte_congr' (fun i hi => by
      have hn := VG.AArch64.Tbl.treg_ne8 i hi
      exact bvec _ hn.2.2.2.2.1 hn.2.2.2.2.2.1 hn.2.2.2.2.2.2.1) j hj]
    exact atab j hj
  · intro r hr
    rw [cg _ hr,bg _ (fun h => hr (by rw [h]; decide)),ae]
  · rw [cm,bm,ae]
  · rw [crd,brd,ae]
  · rw [cwr,bwr,ae]
  · rw [csp,bsp,ae]

end VG.Proof.Camellia.AArch64.Serial

end

end


/-! # The serial Camellia core meets the existing cipher and workspace contract -/

@[expose] public section
namespace VG.Proof.Camellia.AArch64.Serial
open VG VG.AArch64 VG.Impl.Camellia.AArch64.Serial
open VG.Proof.Modes.AArch64 (ScrIn coreRegion bufRegion)

theorem crypt_wp {s : State} {B : Addr} {k : Nat × List (BitVec 64)}
    (hB : s.gpr .x5 = B) (hs : ScrIn s B core.total) (ready : Ready s.mem B k)
    (hx1 : s.gpr .x1 = BitVec.ofNat 64 k.1) :
    WP isa core.crypt s fun t => t.gpr .x5 = B ∧
      t.gpr .x23 = s.gpr .x23 ∧ t.gpr .x24 = s.gpr .x24 ∧
      Ready t.mem B k ∧ t.gpr .x1 = BitVec.ofNat 64 k.1 ∧
      Frame [bufRegion core B] s.mem t.mem ∧
      Spec.Aes.bytesAt t.mem (B+BitVec.ofNat 64 768) 16 =
        Spec.Camellia.cipher (Spec.Camellia.subkeysOfWords k.1 k.2)
          (Spec.Aes.bytesAt s.mem (B+BitVec.ofNat 64 768) 16) ∧
      t.rd = s.rd ∧ t.wr = s.wr := by
  have readable : InRegions (s.rd ++ s.wr) (s.gpr .x5) 256 := by
    rw [hB]
    exact ⟨_,List.mem_append_right _ hs.wr,by
      change (⟨B,3344⟩ : Region).Contains B 256
      simp [Region.Contains]⟩
  have bytes : ∀ j < 256, s.mem (s.gpr .x5+BitVec.ofNat 64 j) = Spec.Camellia.sbox1Table.getD j 0 := by
    rw [hB]; exact ready.sbox
  change WP isa (.seq (.block (constants ++ loadBlock)) cryptBody) s _
  refine WP.seq ?_
  rw [WP.block_append_iff]
  refine WP.mono (constants_wp s readable bytes) fun a ⟨ac,amask,atab,ag,am,ard,awr,_⟩ => ?_
  have abase : a.gpr .x5 = B := (ag _ (by decide)).trans hB
  have ar : ∀ off ∈ [256,264,768,776], InRegions (a.rd ++ a.wr) (a.gpr .x5+BitVec.ofNat 64 off) 8 := by
    intro off hoff
    have bound : off+8 ≤ 3344 := by simp only [List.mem_cons,List.not_mem_nil,or_false] at hoff; omega_using [hoff]
    rw [ard,awr,abase]
    exact ⟨_,List.mem_append_right _ hs.wr,VG.Offset.contains_base B bound (by omega_using [bound])⟩
  obtain ⟨c,ce,cv,c2,cg,cm,crd,cwr,_,cvec⟩ := loadBlock_run a ar
  refine WP.of_runBlock ⟨c,ce,?_⟩
  have cbase : c.gpr .x5 = B := (cg _ (by decide)).trans abase
  have c2B : c.gpr .x2 = B := c2.trans abase
  have cmem : c.mem = s.mem := cm.trans am
  have crd' : c.rd = s.rd := crd.trans ard
  have cwr' : c.wr = s.wr := cwr.trans awr
  have cctx : Context c := by
    refine ⟨?_,?_,?_,?_⟩
    · simpa only [Constants,cvec] using ac
    · exact amask.of_regs fun r hr => cg r (by revert r; decide)
    · simpa only [Table,cvec] using atab
    · intro j hj
      rw [crd',cwr',c2B]
      exact ⟨_,List.mem_append_right _ hs.wr,VG.Offset.contains_base B
        (by omega_using [hj] : 256+8*j+8 ≤ 3344) (by omega_using [hj])⟩
  have cx1 : c.gpr .x1 = BitVec.ofNat 64 k.1 :=
    (cg _ (by decide)).trans ((ag _ (by decide)).trans hx1)
  let m := Spec.Camellia.decodeBlock (Spec.Camellia.blockAt s.mem (B+BitVec.ofNat 64 768))
  have initial : halves c = ((m >>> 64).setWidth 64 ^^^ keyWord c 0,m.setWidth 64 ^^^ keyWord c 1) := by
    rw [cv,am,abase]
    have d := decoded_halves s.mem (B+BitVec.ofNat 64 768)
    rw [VG.Offset.add_add] at d
    rw [show (m >>> 64).setWidth 64 = _ from d.1,show m.setWidth 64 = _ from d.2]
  have creach : Reach c := fun j hj => by
    rw [crd',cwr',c2B]
    exact ⟨_,List.mem_append_right _ hs.wr,VG.Offset.contains_base B
      (by omega_using [hj] : 256+8*j+8 ≤ 3344) (by omega_using [hj])⟩
  refine WP.mono (body_wp ready.rounds cx1 (c2B.trans cbase.symm) cctx creach
    (by rw [cwr',cbase]; exact ⟨_,hs.wr,VG.Offset.contains_base B (by decide : 768+8 ≤ 3344) (by decide)⟩)
    (by rw [cwr',cbase]; exact ⟨_,hs.wr,VG.Offset.contains_base B (by decide : 776+8 ≤ 3344) (by decide)⟩)
    m initial) fun t ⟨tg,tf,to,trd,twr⟩ => ?_
  have frame : Frame [bufRegion core B] s.mem t.mem := by
    change Frame [⟨B+BitVec.ofNat 64 768,16⟩] s.mem t.mem
    simpa only [cbase,cmem] using tf
  have rt : Ready t.mem B k := ready.frame frame (fun r hr => by
    simp only [List.mem_singleton] at hr; subst r
    exact Or.inr (fun _ h => h))
  refine ⟨(tg _ (by decide) (by decide)).trans cbase,?_,?_,rt,?_,?_,?_,trd.trans crd',twr.trans cwr'⟩
  · exact (tg _ (by decide) (by decide)).trans ((cg _ (by decide)).trans (ag _ (by decide)))
  · exact (tg _ (by decide) (by decide)).trans ((cg _ (by decide)).trans (ag _ (by decide)))
  · exact (tg _ (by decide) (by decide)).trans cx1
  · exact frame
  · rw [cbase] at to
    have e := cipher_eq_words (s := c) c2B (by rw [cmem]; exact ready)
    rw [cmem] at e
    rw [e]
    exact to

end VG.Proof.Camellia.AArch64.Serial
