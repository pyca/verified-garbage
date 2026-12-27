module

public import VerifiedGarbage.Proof.AesGcm.AArch64.Contiguous.Leaves
public import VerifiedGarbage.Spec.Gcm.Contiguous
import VerifiedGarbage.Impl.AesGcm.AArch64.DirectGather
import VerifiedGarbage.Proof.AesGcm.AArch64.Env
import VerifiedGarbage.Proof.AesGcm.AArch64.Gather.Verified
import VerifiedGarbage.Proof.AesGcm.AArch64.Loops
import VerifiedGarbage.Proof.AesGcm.AArch64.RelBase
import VerifiedGarbage.Proof.AesGcm.Rounds
import VerifiedGarbage.Proof.AesGcm.ScratchPowers8
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.AArch64.Residue
import VerifiedGarbage.Proof.Framework.AArch64.StackArgScratch
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Covers
import VerifiedGarbage.Proof.Framework.EntryBranch
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Sig
meta import VerifiedGarbage.Impl.AesGcm.AArch64.Contiguous.Prepared
meta import VerifiedGarbage.Proof.AesGcm.AArch64.RelBase
meta import VerifiedGarbage.Proof.Framework.AArch64.Exec

/-! Unsigned selection on nonce, AAD and plaintext sizes, preserving all
caller argument values and memory in either buffer arrangement. -/

@[expose] public section
namespace VG.Proof.AesGcm.AArch64.Contiguous.Guard

open VG VG.AArch64 VG.AArch64.RegUpd VG.Impl.AesGcm.AArch64.Contiguous
abbrev temps : List Reg := [.x9,.x10,.x11]

structure View (o t : State) : Prop where
  keep : Regs temps o t
  vec : ∀ r ∈ preservedV, (t.v r).extractLsb' 0 64 = (o.v r).extractLsb' 0 64
  dit : t.dit=o.dit

theorem standard_ok (s : State) : WP isa (.block standardGuard) s fun t =>
    View s t ∧ (t.gpr .x10 = 0 ↔ standard s) := by
  have run : WP isa (.block standardGuard) s fun t => (t.gpr .x10 = 0 ↔ standard s) ∧ Regs temps s t := by
    refine WP.of_runBlock ⟨_,by unfold standardGuard; arun [gpr_addWithCarry,sp_addWithCarry,rd_addWithCarry,wr_addWithCarry,mem_addWithCarry],?_,?_⟩
    · simp only [gpr_write,gpr_addWithCarry,c_addWithCarry,Size.bits,BitVec.setWidth_eq,ite_true,ite_false,
        reduceCtorEq,Bool.toNat_true,BitVec.shiftLeft_zero,decide_eq_true_eq,standard]
      have aad : (~~~BitVec.setWidth 64 17#16).toNat = 2^64-18 := by decide
      simp only [aad]
      split
      · simp; omega
      · have eq := BitVec.sub_eq_iff_eq_add (x := s.gpr .x3) (y := 12) (z := 0)
        simp at eq
        exact ⟨fun h => ⟨congrArg BitVec.toNat (eq.mp h),by omega⟩,fun h => eq.mpr (BitVec.eq_of_toNat_eq h.1)⟩
    · refine ⟨fun r hr => ?_,rfl,rfl,rfl,rfl⟩
      simp only [temps,List.mem_cons,List.not_mem_nil,or_false,not_or] at hr
      simp [gpr_write,gpr_addWithCarry,hr.1,hr.2.1,hr.2.2]
  obtain ⟨tr,t,exec,hit,keep⟩ := run
  exact ⟨tr,t,exec,⟨keep,Exec.preservedV exec (by lit_decide),Exec.dit (by lit_decide) exec⟩,hit⟩

/-- A valid destination is disjoint from the 2640-byte frame, leaving room
for the 256-byte bias even when the public payload length is unrestricted. -/
theorem room_for_bias {s : State} (h : Caller s) : (stackArg s 0).toNat + 256 < 2^64 := by
  have mem : dstR s ∈ externalRegions s := by simp [externalRegions]
  have dis := h.stack (dstR s) mem
  have nowrap := h.nowrap (dstR s) mem
  have room := h.room
  by_contra big
  apply dis (s.sp - 512)
  · simp only [Region.Contains]
    bv_omega
  · simp only [Region.Contains]
    bv_omega

abbrev limitCode (n : Nat) : List Instr :=
  if n=97 then [.addImm .x .x10 .x10 31,.lsr .x .x11 .x10 7] else
  if n=225 then [.lsr .x .x11 .x10 8] else [.addImm .x .x11 .x10 225,.lsr .x .x11 .x11 10]

private theorem shifted_zero (x : Addr) (sh : Nat) :
    x >>> sh = 0 ↔ x.toNat < 2^sh := by
  constructor
  · intro h
    have val := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow] at val
    exact (Nat.div_eq_zero_iff.mp val).resolve_left (Nat.ne_of_gt (Nat.two_pow_pos _))
  · intro h
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
    exact Nat.div_eq_of_lt h

theorem limit_ok {n : Nat} (bound : n=97 ∨ n=225 ∨ n=768) {v : Addr} (s : State)
    (room : v.toNat+256<2^64) (load : s.gpr .x10 = if n=97 then v else v+31) :
    WP isa (.block (limitCode n)) s fun t =>
      View s t ∧ t.gpr .x10=v+31 ∧ (t.gpr .x11=0 ↔ v.toNat<n) := by
  have fit : (v+31).toNat=v.toNat+31 := by
    rw [BitVec.toNat_add,Nat.mod_eq_of_lt (by simp; omega)]; rfl
  have fit' : (v+31+225).toNat=v.toNat+256 := by
    rw [BitVec.toNat_add,fit,show (225:Addr).toNat=225 from rfl,Nat.mod_eq_of_lt (by omega)]
  have short : (v+31) >>> 7 = 0 ↔ v.toNat<97 := by rw [shifted_zero,fit]; omega
  have bounded : (v+31) >>> 8 = 0 ↔ v.toNat<225 := by rw [shifted_zero,fit]; omega
  have bulk : (v+31+225) >>> 10 = 0 ↔ v.toNat<768 := by rw [shifted_zero,fit']; omega
  have run : WP isa (.block (limitCode n)) s fun t =>
      (t.gpr .x11=0 ↔ v.toNat<n) ∧ t.gpr .x10=v+31 ∧ Regs temps s t := by
    rcases bound with rfl|rfl|rfl
    all_goals
      simp at load
      refine WP.of_runBlock ⟨_,by arun [limitCode],?_,?_,?_⟩
      · simp only [gpr_write,ite_true,BitVec.setWidth_eq,load]
        first | exact short | exact bounded | exact bulk
      · simp [gpr_write,load]
      · exact ⟨by others_tac,rfl,rfl,rfl,rfl⟩
  obtain ⟨tr,t,exec,hit,x10,keep⟩ := run
  exact ⟨tr,t,exec,⟨keep,Exec.preservedV exec (by rcases bound with rfl|rfl|rfl <;> lit_decide),
    Exec.dit (by rcases bound with rfl|rfl|rfl <;> lit_decide) exec⟩,x10,hit⟩

end VG.Proof.AesGcm.AArch64.Contiguous.Guard

end

/-! The public size tests retain every input to the authenticated-encryption
specification and the two-buffer layout, including the original plaintext. -/

@[expose] public section
namespace VG.Proof.AesGcm.AArch64.Contiguous.Guard
open VG VG.AArch64

variable {o t : State} (v : View o t)
include v

theorem View.stackArg (i : Nat) : VG.AArch64.stackArg t i = VG.AArch64.stackArg o i := by
  simp only [VG.AArch64.stackArg,stackArgAddr,v.keep.mem,v.keep.sp]

theorem View.caller (c : Caller o) : Caller t := by
  have key : Gather.kR .plain t = Gather.kR .plain o := by unfold Gather.kR Gather.K; rw [v.keep.others .x0 (by decide)]
  have nonce : Gather.nR t = Gather.nR o := by unfold Gather.nR Gather.Nn Gather.NL; rw [v.keep.others .x2 (by decide),v.keep.others .x3 (by decide)]
  have aad : Gather.aR t = Gather.aR o := by unfold Gather.aR Gather.Ad Gather.AL; rw [v.keep.others .x4 (by decide),v.keep.others .x5 (by decide)]
  have src : srcR t = srcR o := by unfold srcR; rw [v.keep.others .x6 (by decide),v.stackArg]
  have dst : dstR t = dstR o := by unfold dstR; rw [v.keep.others .x7 (by decide),v.stackArg]
  have tag : tagR t = tagR o := by unfold tagR; rw [v.stackArg]
  have args : callerArgs t = callerArgs o := by simp only [callerArgs,stackArgAddr,v.keep.sp]
  have regs : externalRegions t = externalRegions o := by unfold externalRegions; rw [key,nonce,aad,src,dst,tag]
  constructor
  · simpa only [key,nonce,aad,src,args,v.keep.rd,v.keep.wr] using c.read
  · simpa only [dst,tag,v.keep.wr] using c.write
  · simpa only [key,dst] using c.kd
  · simpa only [key,tag] using c.kt
  · simpa only [nonce,dst] using c.nd
  · simpa only [nonce,tag] using c.nt
  · simpa only [aad,dst] using c.ad
  · simpa only [aad,tag] using c.atag
  · simpa only [src,dst,v.keep.others .x6 (by decide),v.keep.others .x7 (by decide)] using c.sd
  · simpa only [src,tag] using c.st
  · simpa only [dst,tag] using c.dt
  · simpa only [dst,args] using c.dstArgs
  · simpa only [regs,v.keep.sp] using c.stack
  · simpa only [regs] using c.nowrap
  · simpa only [v.keep.sp] using c.room
  · simpa only [v.keep.sp] using c.top
  · simpa only [v.keep.others .x1 (by decide)] using c.rounds
  · exact c.wroom.congr v.keep.wr v.keep.sp

theorem View.powers (p : Prepared.Powers o) : Prepared.Powers t := by
  have pow : Prepared.powerR t = Prepared.powerR o := by unfold Prepared.powerR; rw [v.stackArg]
  have dst : dstR t = dstR o := by unfold dstR; rw [v.keep.others .x7 (by decide),v.stackArg]
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [pow,v.keep.rd,v.keep.wr] using p.read
  · simpa only [pow,dst] using p.dst
  · simpa only [pow,v.keep.sp] using p.stack
  · simpa only [v.keep.mem,v.stackArg,v.keep.others .x0 (by decide)] using p.repr

theorem View.post {z : State} (h : result t z) : result o z := by
  simpa only [result,v.keep.mem,v.stackArg,v.keep.others .x0 (by decide),v.keep.others .x1 (by decide),v.keep.others .x2 (by decide),v.keep.others .x3 (by decide),v.keep.others .x4 (by decide),v.keep.others .x5 (by decide),v.keep.others .x6 (by decide),v.keep.others .x7 (by decide)] using h

theorem View.standard_iff : standard t ↔ standard o := by
  simp only [standard,v.keep.others .x3 (by decide),v.keep.others .x5 (by decide)]

theorem View.abi {z : State} (h : abiPreserved t z) : abiPreserved o z :=
  ⟨fun r hr => (h.1 r hr).trans (v.keep.others _ ((by decide : ∀ r ∈ preserved, r ∉ temps) _ hr)),
    h.2.1.trans v.keep.sp,fun r hr => (h.2.2 r hr).trans (v.vec r hr)⟩

theorem View.pub {b u : State} (w : View b u) (pub : onePub 3 o b ∧ o.dit=b.dit) :
    onePub 3 t u ∧ t.dit=u.dit := by
  obtain ⟨⟨g0,g1,g2,g3,g4,g5,g6,g7,sp,stk⟩,dit⟩ := pub
  have eq (r : Reg) (h : r ∉ temps) (p : o.gpr r=b.gpr r) :=
    (v.keep.others _ h).trans (p.trans (w.keep.others _ h).symm)
  exact ⟨⟨eq _ (by decide) g0,eq _ (by decide) g1,eq _ (by decide) g2,eq _ (by decide) g3,eq _ (by decide) g4,eq _ (by decide) g5,eq _ (by decide) g6,eq _ (by decide) g7,
    v.keep.sp.trans (sp.trans w.keep.sp.symm),fun i hi => (v.stackArg i).trans ((stk i hi).trans (w.stackArg i).symm)⟩,
    v.dit.trans (dit.trans w.dit.symm)⟩

end VG.Proof.AesGcm.AArch64.Contiguous.Guard

/-! ## Composition through public branches that preserve the contiguous inputs. -/

namespace VG.Proof.AesGcm.AArch64.Contiguous.Guard
open VG VG.AArch64
open VG.AArch64.Scrub

structure Branch (p l r : State → Prop) (code : List Instr) (cond : Cond) where
  take : State → Bool
  run : ∀ s, (leafContract p).pre s → WP isa (.block code) s fun t =>
    View s t ∧ isa.eval cond t=some (take s) ∧ (take s=true → l t) ∧ (take s=false → r t)
  same : ∀ {s t}, (leafContract p).pre s → (leafContract p).pre t → (leafContract p).pub s t → take s=take t
  trace : ∀ {s t}, (leafContract p).pre s → (leafContract p).pre t → (leafContract p).pub s t →
    RelCT isa (Eq2 s t) (.block code) TT
  residue : NoResidue (.block code) (leafContract p) 0
  noDit : code.all (fun i => !i.writesDit) = true

theorem Branch.checked {p l r : State → Prop} {code : List Instr} {cond : Cond}
    (g : Branch p l r code cond) {yes no : Prog isa} (left : Checked l yes) (right : Checked r no) :
    Checked p (.seq (.block code) (.ite cond yes no)) := by
  have nd : recAll (fun i => !i.writesDit) (.seq (.block code) (.ite cond yes no) : Prog isa) = true := by
    simp only [recAll,Bool.and_eq_true]; exact ⟨recAll_of_all (c := .block code) g.noDit,left.1.1,right.1.1⟩
  have depth : 16 * (.seq (.block code) (.ite cond yes no) : Prog isa).aarch64Depth ≤ 2640 := by
    simp only [Code.aarch64Depth, ← Nat.mul_max_mul_left, Nat.max_le]
    exact ⟨Nat.zero_le _,left.1.2,right.1.2⟩
  refine ⟨⟨nd,depth⟩,fun sat => ⟨⟨?_,ct_of ?_,sat⟩,?_,(fun ty _ h => by cases ty <;> cases h),
    fpSafe_of_recAll nd fun s hs => hs.1.wroom.mono depth⟩⟩
  · intro s ps
    refine WP.seq ((g.run s ps).mono ?_)
    intro t ⟨v,eval,hl,hr⟩
    apply WP.ite _ eval
    · intro ok
      have a : (leafContract l).pre t := ⟨v.caller ps.1,v.powers ps.2.1,hl ok⟩
      exact (show WP isa yes t _ from (left.2 ⟨_,a⟩).verified.1 t a).mono fun _ h => ⟨v.abi h.1,v.post h.2⟩
    · intro ok
      have a : (leafContract r).pre t := ⟨v.caller ps.1,v.powers ps.2.1,hr ok⟩
      exact (show WP isa no t _ from (right.2 ⟨_,a⟩).verified.1 t a).mono fun _ h => ⟨v.abi h.1,v.post h.2⟩
  · intro a b pa pb pub
    refine rel_seq (g.trace pa pb pub) (g.run a pa) (g.run b pb) ?_
    intro t u ⟨v,ev,al,ar⟩ ⟨w,ew,bl,br⟩
    have both := g.same pa pb pub
    refine rel_ite ev (both ▸ ew) ?_ ?_
    · intro ok
      have ha : (leafContract l).pre t := ⟨v.caller pa.1,v.powers pa.2.1,al ok⟩
      have hb : (leafContract l).pre u := ⟨w.caller pb.1,w.powers pb.2.1,bl (both ▸ ok)⟩
      rintro _ _ _ _ _ _ ⟨rfl,rfl⟩ ea eb
      exact ⟨(left.2 ⟨_,ha⟩).verified.2.1 _ _ _ _ _ _ ha hb (v.pub w pub) ea eb,trivial⟩
    · intro ok
      have ha : (leafContract r).pre t := ⟨v.caller pa.1,v.powers pa.2.1,ar ok⟩
      have hb : (leafContract r).pre u := ⟨w.caller pb.1,w.powers pb.2.1,br (both ▸ ok)⟩
      rintro _ _ _ _ _ _ ⟨rfl,rfl⟩ ea eb
      exact ⟨(right.2 ⟨_,ha⟩).verified.2.1 _ _ _ _ _ _ ha hb (v.pub w pub) ea eb,trivial⟩
  · intro a b τ υ x y pa pb pub out unknown ea eb
    cases ea with | seq ga ba =>
     cases eb with | seq gb bb =>
      obtain ⟨_,_,xa,v,ev,al,ar⟩ := g.run a pa
      obtain ⟨_,_,xb,w,ew,bl,br⟩ := g.run b pb
      obtain ⟨_,rfl⟩ := Exec.det xa ga
      obtain ⟨_,rfl⟩ := Exec.det xb gb
      have pu := v.pub w pub
      have ou := g.residue _ _ _ _ _ _ pa pb pub out unknown ga gb
      obtain ⟨_,ua,ub⟩ := execBlock_unknowns (Exec.block_eq (T := target) ga) (Exec.block_eq (T := target) gb)
      have un := ua.trans (unknown.trans ub.symm)
      have same := g.same pa pb pub
      cases ba with
      | iteT hit go =>
        have ok := Option.some.inj (ev.symm.trans hit)
        cases bb with
        | iteT _ go' =>
          have ha : (leafContract l).pre _ := ⟨v.caller pa.1,v.powers pa.2.1,al ok⟩
          have hb : (leafContract l).pre _ := ⟨w.caller pb.1,w.powers pb.2.1,bl (same ▸ ok)⟩
          exact (left.2 ⟨_,ha⟩).noResidue _ _ _ _ _ _ ha hb pu ou un go go'
        | iteF miss _ => rw [ew,← same,ok] at miss; cases miss
      | iteF miss go =>
        have ok := Option.some.inj (ev.symm.trans miss)
        cases bb with
        | iteT hit _ => rw [ew,← same,ok] at hit; cases hit
        | iteF _ go' =>
          have ha : (leafContract r).pre _ := ⟨v.caller pa.1,v.powers pa.2.1,ar ok⟩
          have hb : (leafContract r).pre _ := ⟨w.caller pb.1,w.powers pb.2.1,br (same ▸ ok)⟩
          exact (right.2 ⟨_,ha⟩).noResidue _ _ _ _ _ _ ha hb pu ou un go go'

end VG.Proof.AesGcm.AArch64.Contiguous.Guard

/-! ## A single sealed, scrubbed path for every record length and CPU specialization. -/

namespace VG.Proof.AesGcm.AArch64.Contiguous.Guard
open VG VG.AArch64 VG.AArch64.RegUpd VG.Impl.AesGcm.AArch64.Contiguous
open VG.Impl.Scrub.AArch64 (scrubAll)
open VG.Impl.AesGcm.AArch64.Fn (own)

abbrev any (_ : State) : Prop := True
abbrev intermediate (s : State) : Prop := standard s ∧ s.gpr .x10 = stackArg s 0 + 31

instance (s : State) : Decidable (standard s) := inferInstanceAs (Decidable (_ ∧ _))

private def nonceBranch (p : State → Prop) (accept : ∀ {s}, standard s → p s) :
    Branch any p any standardGuard (.zero .x .x10) where
  take s := decide (standard s)
  run s _ := (standard_ok s).mono fun t ⟨v,test⟩ => by
    refine ⟨v,?_,fun h => accept (v.standard_iff.mpr (of_decide_eq_true h)),fun _ => trivial⟩
    change some (t.gpr .x10 == (0 : Addr)) = _
    by_cases yes : standard s
    · simp [yes,test.mpr yes]
    · simp [yes]; exact fun h => yes (test.mp h)
  same := by
    intro a b _ _ pub
    obtain ⟨⟨_,_,_,q3,_,q5,_,_,_,_⟩,_⟩ := pub
    have eq : standard a ↔ standard b := by simp only [standard,q3,q5]
    by_cases h : standard a
    · rw [decide_eq_true h,decide_eq_true (eq.mp h)]
    · rw [decide_eq_false h,decide_eq_false (fun e => h (eq.mpr e))]
  trace := by
    intro a b _ _ pub
    exact rel_taint [] pub.1.2.2.2.2.2.2.2.2.1 (by agree_tac []) ⟨_,by taint_decide⟩
  residue := Residue.noResidue_of_blind (by decide +kernel) _ 0
  noDit := by lit_decide

private theorem limit_eval {n : Nat} {v : Addr} {t : State}
    (cond : t.gpr .x11 = 0 ↔ v.toNat<n) :
    isa.eval (.zero .x .x11) t = some (decide (v.toNat<n)) := by
  change some (t.gpr .x11 == (0 : Addr)) = _
  by_cases ok : v.toNat<n
  · simp [ok,cond.mpr ok]
  · simp [ok]; exact fun h => ok (cond.mp h)

private def boundedBranch (p : State → Prop) (accept : ∀ {s}, intermediate s → p s) :
    Branch intermediate bounded p (limitCode 225) (.zero .x .x11) where
  take s := decide ((stackArg s 0).toNat<225)
  run s h := (limit_ok (.inr (.inl rfl)) s (room_for_bias h.1) h.2.2.2).mono fun t ⟨v,x10,test⟩ => by
    refine ⟨v,limit_eval test,?_,fun _ => accept ⟨v.standard_iff.mpr h.2.2.1,by rw [x10,v.stackArg]⟩⟩
    intro yes
    have sm := of_decide_eq_true yes
    exact ⟨v.standard_iff.mpr h.2.2.1,by rw [v.stackArg]; omega⟩
  same := by intro a b _ _ p; rw [p.1.2.2.2.2.2.2.2.2.2 0 (by decide)]
  trace := by
    intro a b _ _ pub
    exact rel_taint [] pub.1.2.2.2.2.2.2.2.2.1 (by agree_tac []) ⟨_,by taint_decide⟩
  residue := Residue.noResidue_of_blind (by decide +kernel) _ 0
  noDit := by lit_decide

private def mediumBranch :
    Branch intermediate (prepared false) (prepared true) (limitCode 768) (.zero .x .x11) where
  take s := decide ((stackArg s 0).toNat<768)
  run s h := (limit_ok (.inr (.inr rfl)) s (room_for_bias h.1) h.2.2.2).mono fun t ⟨v,_,test⟩ => by
    refine ⟨v,limit_eval test,fun _ => ⟨v.standard_iff.mpr h.2.2.1,fun e => Bool.noConfusion e⟩,?_⟩
    intro miss
    have big := of_decide_eq_false miss
    exact ⟨v.standard_iff.mpr h.2.2.1,fun _ => by rw [v.stackArg]; omega⟩
  same := by intro a b _ _ p; rw [p.1.2.2.2.2.2.2.2.2.2 0 (by decide)]
  trace := by
    intro a b _ _ pub
    exact rel_taint [] pub.1.2.2.2.2.2.2.2.2.1 (by agree_tac []) ⟨_,by taint_decide⟩
  residue := Residue.noResidue_of_blind (by decide +kernel) _ 0
  noDit := by lit_decide

private abbrev firstCode : List Instr := .ldrSp .x10 0 :: limitCode 97
private abbrev loaded (s : State) := s.write .x .x10 (stackArg s 0)

private theorem loadRun {s : State} (c : Caller s) :
    exec (.ldrSp .x10 0) s = some (loaded s) := by
  apply exec_ldrSp (by decide)
  exact c.read _ _ ⟨callerArgs s,by simp,DirectGather.stackArg_contains s 0 (by decide)⟩

private theorem loadView (s : State) : View s (loaded s) := by
  refine ⟨⟨fun r hr => ?_,rfl,rfl,rfl,rfl⟩,fun _ _ => rfl,rfl⟩
  exact gpr_write_of_ne _ _ _ (fun h => hr (h ▸ (by decide : Reg.x10 ∈ temps)))

private theorem firstRun {s : State} (c : Caller s) :
    WP isa (.block firstCode) s fun t => View s t ∧ t.gpr .x10=stackArg s 0+31 ∧
      (t.gpr .x11 = 0 ↔ (stackArg s 0).toNat<97) := by
  obtain ⟨τ,t,exec,vt,x10,hit⟩ := limit_ok (.inl rfl) (loaded s) (room_for_bias c) (by exact gpr_write_self ..)
  have full : WP isa (.block firstCode) s fun u => u=t := by
    refine ⟨[.addr (s.sp+0)]++τ,t,Exec.block ?_,rfl⟩
    rw [execBlock_cons_of (loadRun c),Exec.block_eq (T := target) exec]; rfl
  refine full.mono fun u e => e ▸ ?_
  have v := loadView s
  have keep : View s t := ⟨v.keep.trans vt.keep,fun r hr => (vt.vec r hr).trans (v.vec r hr),vt.dit.trans v.dit⟩
  exact ⟨keep,x10,hit⟩

private theorem firstOutside : NoResidue (.block firstCode) (leafContract standard) 0 := by
  intro a b τ υ s t pa pb pub out un ea eb
  have ra := Exec.block_eq (T := target) ea
  have rb := Exec.block_eq (T := target) eb
  rw [execBlock_cons_of (loadRun pa.1)] at ra
  rw [execBlock_cons_of (loadRun pb.1)] at rb
  obtain ⟨⟨_,_⟩,ha,he⟩ := Option.map_eq_some_iff.mp ra
  obtain ⟨⟨_,_⟩,hb,hf⟩ := Option.map_eq_some_iff.mp rb
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hf
  have len := pub.1.2.2.2.2.2.2.2.2.2 0 (by decide)
  obtain ⟨rd,wr,rg,x0,sp,c,n,z,v,d,vec,mem⟩ := out
  have eq : Outside 0 (loaded a) (loaded b) := by
    refine ⟨rd,wr,fun r h => ?_,?_,sp,c,n,z,v,d,vec,mem⟩
    · by_cases hr : r=.x10
      · subst r; simp only [loaded,gpr_write_self,len]
      · simpa only [loaded,gpr_write_of_ne _ _ _ hr] using rg r h
    · simpa only [loaded,gpr_write_of_ne _ _ _ (by decide : Reg.x0 ≠ .x10)] using x0
  exact Residue.noResidue_of_blind (c := .block (limitCode 97)) (by decide +kernel)
    (⟨fun _ => True,fun _ _ => True,fun _ _ => True,none⟩ : Contract isa) 0 _ _ _ _ _ _ trivial trivial trivial
    eq un (.block ha) (.block hb)

private def shortBranch (p : State → Prop) (accept : ∀ {s}, intermediate s → p s) : Branch standard short p firstCode (.zero .x .x11) where
  take s := decide ((stackArg s 0).toNat<97)
  run s h := (firstRun h.1).mono fun t ⟨v,x10,hit⟩ => by
    refine ⟨v,limit_eval hit,?_,fun _ => accept ⟨v.standard_iff.mpr h.2.2,by rw [x10,v.stackArg]⟩⟩
    intro yes
    have sm := of_decide_eq_true yes
    exact ⟨v.standard_iff.mpr h.2.2,by rw [v.stackArg]; omega⟩
  same := by intro a b _ _ p; rw [p.1.2.2.2.2.2.2.2.2.2 0 (by decide)]
  trace := by
    intro a b _ _ pub
    exact rel_taint [] pub.1.2.2.2.2.2.2.2.2.1 (by agree_tac []) ⟨_,by taint_decide⟩
  residue := firstOutside
  noDit := by lit_decide

theorem selected {v : GcmImpl} {g : GhashWithImpl} (facts : BackendFacts v g) : Checked any (select v.calls g.fn) := by
  by_cases portable : (!v.calls.pmull) = true
  · simp only [select,portable,ite_true]
    exact generalLeaf facts
  · by_cases zero : v.calls.ctr.scratch=0
    · simp only [select,portable,zero,ite_true]
      exact (nonceBranch standard id).checked ((shortBranch intermediate id).checked (shortLeaf facts.hash)
        ((boundedBranch intermediate id).checked (boundedLeaf facts.hash16)
          (mediumBranch.checked (preparedLeaf facts false) (preparedLeaf facts true)))) (generalLeaf facts)
    · simp only [select,portable,zero,ite_false]
      exact (nonceBranch standard id).checked ((shortBranch intermediate id).checked (shortLeaf facts.hash)
        (mediumBranch.checked (preparedLeaf facts false) (preparedLeaf facts true))) (generalLeaf facts)

end VG.Proof.AesGcm.AArch64.Contiguous.Guard

/-! ## Nonempty caller states for both layouts. The identical case reads its
plaintext through the writable region alone. -/

namespace VG.Proof.AesGcm.AArch64.Contiguous
open VG VG.AArch64 VG.Impl.AesGcm.AArch64.Contiguous

def exampleState (same : Bool) : State where
  gpr r := match r with
    | .x0 => 0x1000 | .x1 => 10 | .x2 => 0x2000 | .x3 => 12 | .x4 => 0x3000
    | .x5 => 5 | .x6 => 0x4000 | .x7 => if same then 0x4000 else 0x5000 | _ => 0
  sp := 0x9000
  mem a := if a=0x9000 then 16 else if a=0x9009 then 0x60 else if a=0x9011 then 0x70 else 0
  rd := [⟨0x1000,256⟩,⟨0x2000,12⟩,⟨0x3000,5⟩] ++ (if same then [] else [⟨0x4000,16⟩]) ++
    [⟨0x7000,128⟩,⟨0x9000,24⟩]
  wr := [⟨if same then 0x4000 else 0x5000,16⟩,⟨0x6000,16⟩]

private theorem args (same : Bool) : stackArg (exampleState same) 0=16 ∧
    stackArg (exampleState same) 1=0x6000 ∧ stackArg (exampleState same) 2=0x7000 := by
  cases same <;> decide

private theorem caller (same : Bool) : Caller (exampleState same) := by
  cases same <;> constructor <;> first
    | exact Covers.of_mem (by simp only [List.forall_mem_cons,List.not_mem_nil,forall_false,implies_true,and_true]; decide)
    | exact Covers.refl _
    | exact Or.inr rfl
    | apply Or.inl; exact Region.disjoint_of_sep (by decide)
    | exact Region.disjoint_of_sep (by decide)
    | simp only [externalRegions,List.forall_mem_cons,List.not_mem_nil,forall_false,implies_true,and_true]
      repeat' apply And.intro
      all_goals first | exact Region.disjoint_of_sep (by decide) | decide
    | decide
    | refine .of_disjoint (by decide) ?_
      simp only [exampleState,List.forall_mem_cons,List.not_mem_nil,forall_false,implies_true,and_true]
      constructor <;> exact Region.disjoint_of_sep (by decide)

theorem examplePowers (same : Bool) : Prepared.Powers (exampleState same) := by
  constructor
  · apply Covers.of_mem
    simp only [List.mem_singleton,forall_eq,Prepared.powerR,(args same).2.2]
    cases same <;> decide
  · cases same <;> exact Region.disjoint_of_sep (by decide)
  · cases same <;> exact Region.disjoint_of_sep (by decide)
  · apply Proof.AesGcm.powers8Repr_of_zeroMem (by cases same <;> decide)
    intro i hi
    rw [(args same).2.2]
    change (if 0x7000#64+BitVec.ofNat 64 i=0x9000 then 16 else
      if 0x7000#64+BitVec.ofNat 64 i=0x9009 then 0x60 else if 0x7000#64+BitVec.ofNat 64 i=0x9011 then 0x70 else 0)=0
    have lt : (0x7000#64+BitVec.ofNat 64 i).toNat<0x9000 := by
      simp only [BitVec.toNat_add,BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow]
      rw [Nat.mod_eq_of_lt (by omega : i<18446744073709551616)]
      change (0x7000+i)%2^64 < 0x9000
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    split <;> rename_i h
    · rw [h] at lt; contradiction
    · split <;> rename_i h'
      · rw [h'] at lt; contradiction
      · split <;> rename_i h''
        · rw [h''] at lt; contradiction
        · rfl

theorem bothLayouts (same : Bool) : ∃ s, (leafContract Guard.any).pre s ∧
    (stackArg s 0).toNat=16 ∧ (s.gpr .x6 == s.gpr .x7)=same := by
  refine ⟨exampleState same,⟨caller same,examplePowers same,trivial⟩,congrArg BitVec.toNat (args same).1,?_⟩
  cases same <;> decide

theorem verified {v : GcmImpl} {g : GhashWithImpl} (facts : BackendFacts v g) :
    VerifiedScrubbed target (select v.calls g.fn) (leafContract Guard.any) 0 := by
  obtain ⟨s,p,_⟩ := bothLayouts true
  exact (Guard.selected facts).2 ⟨s,p⟩

end VG.Proof.AesGcm.AArch64.Contiguous

end

/-! The platform-independent signature supplies one writable region on pointer
equality, and two separate permissions otherwise. Both feed the same proof. -/

@[expose] public section
namespace VG.Proof.AesGcm.AArch64.Contiguous
open VG VG.AArch64 VG.Impl.AesGcm.AArch64.Contiguous

abbrev publicContract := Proof.Gcm.sealContiguousWithPowersContract abi 2640

theorem public_pre {s : State} (h : publicContract.pre s) : (leafContract Guard.any).pre s := by
  have wroom : Room 2640 s := VG.AArch64.Scrub.room_of_pre (Nat.le_refl 2640) h
  by_cases eq : s.gpr .x6=s.gpr .x7
  all_goals
    sig_pre [Sig.bufs.eq_7,Sig.lists.eq_7,Sig.descs.eq_7,Sig.alignedBufs.eq_7,
      publicContract,Proof.Gcm.sealContiguousWithPowersContract,Spec.Gcm.sealContiguousAuxSig,
      Spec.Gcm.sealContiguousSig,Proof.Gcm.withPowersParam,Proof.Gcm.sealWithPowersPre,Spec.Gcm.sealPre,
      abi,argRegs,Gather.stackArgs_three,List.cons_append,List.nil_append] at h
    simp only [eq,↓reduceIte] at h
    simp [Sig.pairFacts,Sig.conj,List.filterMap_cons,and_assoc] at h
  case pos =>
    obtain ⟨room,top,rd,wr,kd,kt,nd,nt,ad,atg,dt,dp,da,_,_,sk,sn,sa,sd,st,spw,_,bk,bn,ba,bd,bt,_,rounds,pow⟩ := h
    have ed : srcR s = dstR s := by simp only [srcR,dstR,eq]
    refine ⟨⟨?_,?_,kd,kt,nd,nt,ad,atg,.inr eq,ed ▸ dt,dt,da,?_,?_,room,by omega,rounds,wroom⟩,
      ⟨?_,dp.symm,spw.symm,pow⟩,trivial⟩
    · apply Covers.of_mem
      simp [rd,wr,Gather.kR,Gather.nR,Gather.aR,srcR,callerArgs,eq,Gather.K,Gather.Nn,Gather.NL,Gather.Ad,Gather.AL]
    · apply Covers.of_mem
      simp [wr,dstR,tagR]
    · simpa only [externalRegions,List.forall_mem_cons,List.not_mem_nil,forall_false,implies_true,and_true,ed] using
        And.intro sk ⟨sn,sa,sd,sd,st⟩
    · simp only [externalRegions,List.forall_mem_cons,List.not_mem_nil,forall_false,implies_true,and_true,ed]
      exact ⟨by change (s.gpr .x0).toNat + 256 ≤ 2^64; omega,bn,ba,bd,bd,by change (stackArg s 1).toNat +16 ≤2^64; omega⟩
    · apply Covers.of_mem
      simp [Prepared.powerR,rd,wr]
  case neg =>
    obtain ⟨room,top,rd,wr,kd,kt,nd,nt,ad,atg,sd,st,dt,dp,da,_,_,sk,sn,sa,ss,sds,sts,spw,_,bk,bn,ba,bs,bd,bt,_,rounds,pow⟩ := h
    refine ⟨⟨?_,?_,kd,kt,nd,nt,ad,atg,.inl sd,st,dt,da,?_,?_,room,by omega,rounds,wroom⟩,
      ⟨?_,dp.symm,spw.symm,pow⟩,trivial⟩
    · apply Covers.of_mem
      simp [rd,wr,Gather.kR,Gather.nR,Gather.aR,srcR,callerArgs,Gather.K,Gather.Nn,Gather.NL,Gather.Ad,Gather.AL]
    · apply Covers.of_mem
      simp [wr,dstR,tagR]
    · simpa only [externalRegions,List.forall_mem_cons,List.not_mem_nil,forall_false,implies_true,and_true] using
        And.intro sk ⟨sn,sa,ss,sds,sts⟩
    · simp only [externalRegions,List.forall_mem_cons,List.not_mem_nil,forall_false,implies_true,and_true]
      exact ⟨by change (s.gpr .x0).toNat + 256 ≤ 2^64; omega,bn,ba,bs,bd,by change (stackArg s 1).toNat +16 ≤2^64; omega⟩
    · apply Covers.of_mem
      simp [Prepared.powerR,rd,wr]

theorem public_post {s t : State} (h : result s t) : publicContract.post s t := by
  sig_post [publicContract,Proof.Gcm.sealContiguousWithPowersContract,Spec.Gcm.sealContiguousAuxSig,
    Spec.Gcm.sealContiguousSig,Proof.Gcm.withPowersParam,Spec.Gcm.sealContiguousPost,abi,argRegs,
    Gather.stackArgs_three,List.cons_append,List.nil_append]
  intro key hk
  obtain ⟨cipher,hash,_⟩ := Proof.AesGcm.keyRounds_ctx hk
  unfold result at h
  rwa [cipher,hash,← Spec.Gcm.encrypt_eq] at h

theorem public_pub {a b : State} (h : publicContract.pub a b) : (leafContract Guard.any).pub a b := by
  have arg (i : Nat) := h.2.1 i
  have sp := h.1.1
  have dit := h.1.2
  refine ⟨⟨arg 0 (by decide),arg 1 (by decide),arg 2 (by decide),
    arg 3 (by decide),arg 4 (by decide),arg 5 (by decide),
    arg 6 (by decide),arg 7 (by decide),sp,?_⟩,dit⟩
  intro i hi
  have idx : i=0 ∨ i=1 ∨ i=2 := by omega
  rcases idx with rfl|rfl|rfl
  · exact arg 8 (by decide)
  · exact arg 9 (by decide)
  · exact arg 10 (by decide)

theorem example_pre (same : Bool) : publicContract.pre (exampleState same) := by
  have pw := (examplePowers same).repr
  sig_pre [Sig.bufs.eq_7,Sig.lists.eq_7,Sig.descs.eq_7,Sig.alignedBufs.eq_7,
      publicContract,Proof.Gcm.sealContiguousWithPowersContract,Spec.Gcm.sealContiguousAuxSig,
    Spec.Gcm.sealContiguousSig,Proof.Gcm.withPowersParam,Proof.Gcm.sealWithPowersPre,Spec.Gcm.sealPre,
    abi,argRegs,Gather.stackArgs_three,List.cons_append,List.nil_append]
  cases same <;> simp only [exampleState] at *
  all_goals
    simp [Sig.pairFacts,Sig.conj,List.filterMap_cons,and_assoc]
    repeat' apply And.intro
    all_goals first | exact pw | exact Region.disjoint_of_sep (by decide) | decide

theorem public_verified {v : GcmImpl} {g : GhashWithImpl} (facts : BackendFacts v g) :
    VerifiedScrubbed target (select v.calls g.fn) publicContract 0 := by
  have raw := verified facts
  refine ⟨raw.verified.of_implies ⟨fun _ => public_pre,fun _ _ _ => public_post,fun _ _ _ _ => public_pub,
    ⟨_,example_pre true⟩⟩,?_,(fun ty _ h => by cases ty <;> cases h),
    raw.fpSafe.of_pre fun _ => public_pre⟩
  intro a b τ υ x y pa pb pub out unknown ea eb
  exact raw.noResidue _ _ _ _ _ _ (public_pre pa) (public_pre pb) (public_pub pub) out unknown ea eb

end VG.Proof.AesGcm.AArch64.Contiguous
