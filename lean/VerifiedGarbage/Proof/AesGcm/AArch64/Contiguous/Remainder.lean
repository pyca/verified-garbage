module

public import VerifiedGarbage.Impl.AesGcm.AArch64.Contiguous.CachedFront
public import VerifiedGarbage.Impl.AesGcm.AArch64.Contiguous.Prepared
public import VerifiedGarbage.Proof.AesGcm.AArch64.CalleePw
public import VerifiedGarbage.Proof.AesGcm.AArch64.Contiguous.Aligned
public import VerifiedGarbage.Proof.AesGcm.AArch64.Contiguous.TagMask
public import VerifiedGarbage.Proof.AesGcm.AArch64.Crypt
public import VerifiedGarbage.Proof.AesGcm.AArch64.Fast.Front
public import VerifiedGarbage.Proof.AesGcm.AArch64.RelBase
public import VerifiedGarbage.Proof.AesGcm.AArch64.Seal
public import VerifiedGarbage.Proof.AesGcm.AArch64.Stitch.Pre
public import VerifiedGarbage.Proof.AesGcm.AArch64.Stitch.ShortSeal
public import VerifiedGarbage.Proof.Gcm.AArch64.Pmull.PrepKey
import VerifiedGarbage.Proof.Aes.AArch64.Aese.Ctr32
import VerifiedGarbage.Proof.Aes.Bitsliced
import VerifiedGarbage.Proof.Aes.Blocks
import VerifiedGarbage.Proof.AesGcm.AArch64.DirectGather.GenericAlignedCT
import VerifiedGarbage.Proof.AesGcm.AArch64.OneEntry
import VerifiedGarbage.Proof.Cmac.Frame
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.AArch64.LaneRestore
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Gcm.AArch64.Stitch.Ok
public import VerifiedGarbage.Proof.Framework.AArch64.CallLink
meta import VerifiedGarbage.Impl.AesGcm.AArch64
meta import VerifiedGarbage.Impl.AesGcm.AArch64.Contiguous.Tag
meta import VerifiedGarbage.Impl.AesGcm.AArch64.Contiguous.Tail
meta import VerifiedGarbage.Impl.Gcm.AArch64.Stitch
meta import VerifiedGarbage.Proof.AesGcm.AArch64.RelBase
meta import VerifiedGarbage.Proof.Framework.AArch64.Exec

/-! Encrypt a live counter into the final partial block’s keystream buffer. -/
@[expose] public section
namespace VG.Proof.AesGcm.AArch64.Contiguous.Tag
open VG VG.AArch64 VG.Proof.Aes.AArch64.Aese
open VG.Impl.AesGcm.AArch64.Contiguous.Tag (counter counterCall)
open VG.Proof.Gcm.AArch64.Stitch (sch)
open VG.Impl.Gcm.AArch64.Stitch (byRounds)
open VG.Proof.AesGcm.AArch64 (Eq2 TT rel_taint)

/-- A leaf call of a by-key-size dispatch: the callee starts from the caller's
state with the linkage registers unknown, and keeps the link. -/
theorem callRounds_ok {R : Nat} (hR : R = 10 ∨ R = 12 ∨ R = 14) {f : Nat → Prog isa} {Q : State → Prop}
    {s : State} {name : String} (hx22 : s.gpr .x22 = BitVec.ofNat 64 R)
    (leaf : CallLink.Leaf [] (byRounds f))
    (hf : ∀ t : State, (∀ r, r ≠ .x13 → r ≠ .x14 → r ∉ linkRegs → t.gpr r = s.gpr r) → t.mem = s.mem →
      t.v = s.v → t.sp = s.sp → t.rd = s.rd → t.wr = s.wr → WP isa (f R) t Q) :
    WP isa (.call name (byRounds f)) s Q :=
  (CallLink.WP.callLeaf leaf (Stitch.byRoundsG_ok hR ((State.callEntry_gpr s (by decide)).trans hx22)
    fun t g m v sp rd wr => hf t (fun r a b c => (g r a b).trans (State.callEntry_gpr s c)) m v sp rd wr)).mono
    fun _ h => h.1

theorem counter_leaf : CallLink.Leaf [] (byRounds counter) := ⟨by lit_decide, by lit_decide⟩

structure CounterOut (nr : Nat) (s t : State) : Prop where
  bytes : ∃ v : BitVec 128, st v = Spec.Aes.cipher nr (sch nr s) (st (s.mem.readW (s.gpr .x20+48#64) 128)) ∧
    t.mem = s.mem.write (s.gpr .x20+64#64) 16 v
  reg : ∀ r, r ≠ .x13 → r ≠ .x14 → r ∉ linkRegs → t.gpr r = s.gpr r
  vec : ∀ r, r ∉ changed → t.v r = s.v r
  sp : t.sp = s.sp
  rd : t.rd = s.rd
  wr : t.wr = s.wr

theorem counter_ok {nr : Nat} (rounds : nr = 10 ∨ nr = 12 ∨ nr = 14) (s : State)
    (roundReg : s.gpr .x22 = BitVec.ofNat 64 nr) (key : keyReadable nr s)
    (ctrRead : InRegions (s.rd++s.wr) (s.gpr .x20+48#64) 16)
    (outWrite : InRegions s.wr (s.gpr .x20+64#64) 16) :
    WP isa counterCall s (CounterOut nr s) := by
  apply callRounds_ok rounds roundReg counter_leaf
  intro u ug um uv usp ur uw
  have stp := ug .x20 (by decide) (by decide) (by decide)
  have kp := ug .x21 (by decide) (by decide) (by decide)
  have keys : keyReadable nr u := by simpa only [keyReadable,ur,uw,kp] using key
  have rd : InRegions (u.rd++u.wr) (u.gpr .x20+48#64) 16 := by rwa [ur,uw,stp]
  unfold counter
  rw [WP.block_append_iff]
  refine (maskAt_ok (offset := 48) (by decide) (by omega_using [rounds]) u keys rd).mono ?_
  intro b ⟨val,frame⟩
  have wr : InRegions b.wr (b.gpr .x20+64#64) 16 := by rwa [frame.wr,uw,frame.gpr,stp]
  refine WP.block_cons_iff.mpr ⟨_,exec_strq (s := b) (t := .v28) (n := .x20) (off := 64) (by decide) wr,WP.block_nil ?_⟩
  refine ⟨⟨b.v .v28,?_,?_⟩,fun r h j l => (congrFun frame.gpr r).trans (ug r h j l),
    fun r h => (frame.v r h).trans (congrFun uv r),frame.sp.trans usp,frame.rd.trans ur,frame.wr.trans uw⟩
  · have ks : Proof.Gcm.AArch64.Stitch.sch nr u = Proof.Gcm.AArch64.Stitch.sch nr s := by
      unfold Proof.Gcm.AArch64.Stitch.sch Proof.Gcm.AArch64.Stitch.kp
      rw [um,kp]
    rw [ks,um,stp] at val
    exact val
  · change b.mem.write (b.gpr .x20 + 64#64) 16 _ = _
    rw [frame.mem,um,frame.gpr,stp]

private theorem cipherStore (m : Mem) (dst src : Addr) (v : BitVec 128) (nr : Nat) (keys : List Byte)
    (enc : st v = Spec.Aes.cipher nr keys (st (m.readW src 128))) :
    Spec.Gcm.blockAt (m.write dst 16 v) dst = Spec.Gcm.aesWith nr keys (Spec.Gcm.blockAt m src) := by
  apply Proof.Aes.block_ext
  intro i hi
  have stored : (m.write dst 16 v).readW dst 128 = v := Proof.Gcm.AArch64.Pmull.read_write16 m dst v
  rw [Proof.Aes.toBytes_blockAt _ _ hi,← Proof.Aes.Vector.vbyte_readW (m.write dst 16 v) dst hi,
    stored,← Proof.Aes.Vector.getD_st _ hi,enc,
    Spec.Gcm.aesWith,inputState,Proof.Aes.toBytes_ofBytes (by simp) hi,Proof.Aes.getD_eq _ hi,
    List.getD_eq_getElem?_getD,Vector.getElem?_toList,Vector.getElem?_eq_getElem hi,Option.getD_some]

theorem counterAt_ok {wn nr : Nat} {Ctx St W SP : Addr} {s : State} (e : Env wn Ctx St W SP s)
    (rounds : nr=10 ∨ nr=12 ∨ nr=14) (roundReg : s.gpr .x22=BitVec.ofNat 64 nr) :
    WP isa counterCall s fun t => CounterOut nr s t ∧ Frame [⟨St+64#64,16⟩] s.mem t.mem ∧
      Spec.Gcm.blockAt t.mem (St+64#64) = ciphOf s.mem Ctx nr (Spec.Gcm.blockAt s.mem (St+48#64)) := by
  have keys : keyReadable nr s := by
    intro j hj
    rw [e.x21]
    exact e.perm.ctxR (by omega_using [rounds,hj])
  refine (counter_ok rounds s roundReg keys (by rw [e.x20]; exact e.perm.stR (by decide))
    (by rw [e.x20]; exact e.perm.stW (by decide))).mono ?_
  intro t h
  obtain ⟨v,cipher,mem⟩ := h.bytes
  rw [e.x20] at cipher mem
  refine ⟨h,mem ▸ (Frame.refl _ _).write (r := ⟨St+64#64,16⟩) (by simp) v (Region.contains_self _ _),?_⟩
  rw [mem]
  simpa only [Proof.Gcm.AArch64.Stitch.sch,Proof.Gcm.AArch64.Stitch.kp,e.x21] using
    cipherStore s.mem (St+64#64) (St+48#64) v nr _ cipher

end VG.Proof.AesGcm.AArch64.Contiguous.Tag

end

/-! Only a streaming caller needs the incremented counter after encrypting its final
partial block. The terminal seal tracks that increment as a mathematical value. -/
@[expose] public section
namespace VG.Proof.AesGcm.AArch64.Contiguous.Tail
open VG VG.AArch64 VG.Spec.Gcm VG.Proof.Gcm
open VG.Impl.AesGcm.AArch64 (mov ptr crArgsG)
open VG.Impl.AesGcm.AArch64.Contiguous.Tail (finalAligned wordTail firstCall)
open DirectGather.Generic (EncryptedWith)
variable {wn R P n j : Nat} {Ctx St W SP D O : Addr} {k l : Reg → Addr} {iv : Block} {s t : State} {m : Mem}

abbrev terminalCounter (n : Nat) : Block → Block := if n%16 = 0 then id else inc32

private theorem counterPost (L : Lay wn Ctx St W) (h : CrMidG wn true Ctx St W SP k R iv P D O n m j s)
    (small : n-j<16) (positive : n-j ≠ 0) (o : Tag.CounterOut R s t) (f : Frame [⟨St+64#64,16⟩] s.mem t.mem)
    (val : blockAt t.mem (St+64) = ciphOf s.mem Ctx R (blockAt s.mem (St+48))) :
    Cr3Using inc32 wn true Ctx St W SP k R iv P D O n m j t := by
  have reg (r : Reg) (a : r ≠ .x13) (b : r ≠ .x14) (c : r ∉ linkRegs) := o.reg r a b c
  have env := h.env.keep (by intro r hr; simp at hr; rcases hr with rfl|rfl|rfl <;> exact reg _ (by decide) (by decide) (by decide)) o.sp o.rd o.wr
  have ow := OutAt.dataW h.outAt h.data
  have kd := ciph_frame h.frame (ctx_crFrame L ow) h.rounds
  have cf : blockAt t.mem (St+48) = blockAt s.mem (St+48) := by
    apply blockAt_frame f
    intro r hr; obtain rfl := List.mem_singleton.mp hr
    exact Offset.disjoint St (.inl (by decide)) (by decide) (by decide)
  have slot (r : Region) (sep : r.Disjoint ⟨St,80⟩) :
      ∀ q ∈ [((⟨St+64#64,16⟩ : Region))], r.Disjoint q := by
    intro q hq; obtain rfl := List.mem_singleton.mp hq
    exact sep.sub_right (Lay.stSub (by decide))
  refine ⟨env,?_,h.le,small,(reg _ (by decide) (by decide) (by decide)).trans h.x23,(reg _ (by decide) (by decide) (by decide)).trans h.x24,
    (reg _ (by decide) (by decide) (by decide)).trans h.x25,data_of_eq h.data o.rd o.wr,?_,?_,?_,?_,h.whole,?_,
    h.outAt.of_eq o.rd o.wr (reg _ (by decide) (by decide) (by decide))⟩
  · intro r hr; change r ∈ [Reg.x22,.x27,.x28] at hr
    have g := h.kept r hr
    simp at hr; rcases hr with rfl|rfl|rfl <;> exact (reg _ (by decide) (by decide) (by decide)).trans g
  · intro empty _; exact (positive empty).elim
  · intro _ hc
    exact ⟨s.mem,h.ctr hc,val.trans (by rw [kd]; rfl),congrArg inc32 cf⟩
  · intro hc
    rw [bytesAt_frame f (slot _ ((ow.take h.le).ok.st)) (by have := ow.ok.lt; omega)]
    exact h.done hc
  · rw [bytesAt_frame f (slot _ ((dataOk_of h.data).drop h.le).st) (by have := ow.ok.lt; omega)]
    exact h.rest
  · exact h.frame.trans (f.sub fun r hr => by obtain rfl := List.mem_singleton.mp hr; exact
      ⟨_,List.mem_cons_of_mem _ (List.mem_cons_self ..),Offset.sub St (by decide) (by decide)⟩)

theorem finalAligned_ok (L : Lay wn Ctx St W) (v : GcmImpl)
    (a : CrInG wn true Ctx St W SP k R P D O n s) (hP : P%16=0)
    (hc : Ctr s.mem (St+48) (St+64) (ciphOf s.mem Ctx R) iv P) (hv : v.ctr.scratch ≤ wn-512) :
    WP isa (finalAligned v.callees) s (EncryptedWith (terminalCounter n) wn Ctx St W SP k R iv P D O n s.mem) := by
  refine WP.seq ((crArgsG_ok L true (a.mid (icb := iv) hP)).mono fun _ call => WP.seq
    ((first_ok L v call (ciph_frame call.frame (ctx_crFrame L (OutAt.dataW a.outAt a.data)) a.rounds) hv).mono ?_))
  intro u ⟨h,small⟩
  refine WP.ite _ (eval_zero h.x24 (by omega_arith)) (fun e => ?_) (fun e => ?_)
  · have zero := of_decide_eq_true e
    have eqn : 0+16*((n-0)/16) = n := by omega_arith
    have complete : n%16=0 := by omega_arith
    rw [eqn] at h
    exact WP.of_runBlock ⟨_,rfl,⟨h.env,h.kept,h.x23,h.outAt.2.2,
      by rw [h.x24,Nat.sub_self]; rfl,by rw [h.x25]; congr 1; omega_arith,
      by rw [terminalCounter,ite_eq_left complete]; exact h.ctr hc,h.done hc,h.frame⟩⟩
  · have positive := of_decide_eq_false e
    have leftover : n%16≠0 := by omega_arith
    simp only [terminalCounter,ite_eq_right leftover]
    refine WP.seq ((Tag.counterAt_ok h.env h.rounds h.x22).mono ?_)
    intro t ⟨co,fr,ct⟩
    exact DirectGather.Generic.directTailWith_ok (fun a b c d e f g h => words_ok a b c d e f g h)
      (counterPost L h small positive co fr ct) hc positive

theorem finalAligned_rel (L : Lay wn Ctx St W) (v : GcmImpl)
    (a : CrInG wn true Ctx St W SP k R P D O n s) (b : CrInG wn true Ctx St W SP l R P D O n t)
    (hP : P%16=0) (hv : v.ctr.scratch ≤ wn-512) : RelCT isa (Eq2 s t) (finalAligned v.callees) TT := by
  have hc {σ : State} {k' : Reg → Addr} (h : CrInG wn true Ctx St W SP k' R P D O n σ)
      {m' : Mem} (f : Frame (crFrame wn St W O n) σ.mem m') :=
    ciph_frame f (ctx_crFrame L (OutAt.dataW h.outAt h.data)) h.rounds
  refine rel_seq (rel_taint [.x19,.x20,.x21,.x22,.x23,.x24] (a.env.sp.trans b.env.sp.symm)
      (by agree_tac [a.env.x19,b.env.x19,a.env.x20,b.env.x20,a.env.x21,b.env.x21,
        a.x22,b.x22,a.x23,b.x23,a.x24,b.x24]) ⟨_,by taint_decide⟩)
    (crArgsG_ok L true (a.mid (icb := 0) hP)) (crArgsG_ok L true (b.mid (icb := 0) hP)) ?_
  intro _ _ x y
  refine rel_seq (first_rel v x.call y.call hv (x.env.sp.trans y.env.sp.symm))
    (first_ok L v x (hc a x.frame) hv) (first_ok L v y (hc b y.frame) hv) ?_
  intro _ _ ⟨g,_⟩ ⟨h,_⟩
  exact rel_taint [.x20,.x21,.x22,.x23,.x24,.x26] (g.env.sp.trans h.env.sp.symm)
    (by agree_tac [g.env.x20,h.env.x20,g.env.x21,h.env.x21,g.x22,h.x22,g.x23,h.x23,
      g.x24,h.x24,g.outAt.2.2,h.outAt.2.2]) ⟨_,by taint_decide⟩

end VG.Proof.AesGcm.AArch64.Contiguous.Tail

end

/-! Prepared AES and AES/SHA3 records use the same entry and argument slots.
The saved source and destination remain independent throughout the record. -/

@[expose] public section
namespace VG.Proof.AesGcm.AArch64.Contiguous.Prepared

open VG VG.AArch64 VG.AArch64.RegUpd VG.Impl.AesGcm.AArch64
open VG.Impl.AesGcm.AArch64.Contiguous

abbrev word (W : Addr) (i : Nat) : Addr := W + BitVec.ofNat 64 i
abbrev slotR (W : Addr) (i : Nat) : Region := ⟨word W i,8⟩

structure Entry (wn : Nat) (o t : State) (W : Addr) : Prop where
  env : Env wn (o.gpr .x0) (word W 16) W o.sp t
  x22 : t.gpr .x22 = o.gpr .x1
  x23 : t.gpr .x23 = o.gpr .x2
  x28 : t.gpr .x28 = stackArg o 1
  x4 : t.gpr .x4 = o.gpr .x4
  x5 : t.gpr .x5 = o.gpr .x5
  x6 : t.gpr .x6 = o.gpr .x6
  x7 : t.gpr .x7 = stackArg o 0
  alen : t.mem.readW (word W 224) 64 = o.gpr .x5
  src : t.mem.readW (word W 232) 64 = o.gpr .x6
  len : t.mem.readW (word W 240) 64 = stackArg o 0
  dst : t.mem.readW (word W 320) 64 = o.gpr .x7
  saved : SavedAt t.mem W o
  frame : Frame [workR wn W] o.mem t.mem
  rd : t.rd = o.rd
  wr : t.wr = o.wr

/-- Save the ABI registers, then keep only the slots actually read by the
prepared record. The tag stays in x28 throughout. -/
theorem entry_ok {wn : Nat} {o : State} {W : Addr} (hW : stackArg o 3 = W)
    (access : ∀ i < 4, InRegions (o.rd++o.wr) (stackArgAddr o i) 8)
    (sep : ∀ i < 2, (slotR o.sp (8*i)).Disjoint (workR wn W)) (perm : Perm wn (o.gpr .x0) (word W 16) W o) :
    WP isa (.block preparedArgs) o (Entry wn o · W) := by
  obtain bounds := perm.hWn
  obtain ⟨a,ra,x9,ga,sa,ma,da,wa⟩ := ldrSp_ok (t := .x9) (k := 24) (by decide) hW (access 3 (by decide))
  obtain ⟨b,rb,gb,sb,db,wb,mb⟩ := save_ok a .x9 x9 (wa ▸ perm.w) (by omega)
  unfold preparedArgs
  rw [List.append_assoc,WP.block_append_iff]
  refine WP.of_runBlock ⟨a,ra,?_⟩
  rw [WP.block_append_iff]
  refine WP.of_runBlock ⟨b,rb,?_⟩
  have g (r : Reg) (h : r ≠ .x9) : b.gpr r = o.gpr r := by rw [gb,ga _ h]
  have base : b.gpr .x9 = W := by rw [gb,x9]
  have st := sb.trans sa
  have rd := db.trans da
  have wr := wb.trans wa
  have write (d : Nat) (h : d+8 ≤ wn) : InRegions b.wr (word W d) 8 := by rw [wr]; exact in_off perm.w h (by omega)
  have read (i : Nat) (h : i<2) : InRegions (b.rd++b.wr) (word b.sp (8*i)) 8 := by
    rw [st,rd,wr]; exact access i (by omega)
  have savedFr : Frame [workR wn W] o.mem b.mem := by
    rw [mb,ma]
    exact (savedMem_frame _ _ _).sub fun r hr => ⟨_,.head _,List.mem_singleton.mp hr ▸ Offset.sub_base _ (by omega)⟩
  let m := ((b.mem.writeW (word W 224) (o.gpr .x5)).writeW (word W 232) (o.gpr .x6)).writeW (word W 320) (o.gpr .x7)
  let m' := m.writeW (word W 240) (stackArg o 0)
  let slots : Region := ⟨word W 224,104⟩
  have contains (d : Nat) (l : 224≤d) (h : d+8≤328) : slots.Contains (word W d) 8 :=
    Offset.contains W l (by omega) (by decide)
  have fm : Frame [slots] b.mem m := (((Frame.refl _ _).writeW (.head _) _ (contains 224 (by decide) (by decide))).writeW
    (.head _) _ (contains 232 (by decide) (by decide))).writeW (.head _) _ (contains 320 (by decide) (by decide))
  have fm' : Frame [slots] b.mem m' := fm.writeW (.head _) _ (contains 240 (by decide) (by decide))
  have combine {mem : Mem} (f : Frame [slots] b.mem mem) : Frame [workR wn W] o.mem mem :=
    savedFr.trans (f.sub fun r hr => ⟨_,.head _,List.mem_singleton.mp hr ▸ Offset.sub_base W (by omega)⟩)
  have stackRead {mem : Mem} (f : Frame [slots] b.mem mem) (i : Nat) (h : i<2) :
      mem.readW (word b.sp (8*i)) 64 = stackArg o i := by
    rw [st]
    exact (combine f).readW (r := slotR o.sp (8*i)) (Region.contains_self _ _)
      (by simpa only [List.mem_singleton,forall_eq] using sep i h) (by decide)
  have r0 := read 0 (by decide)
  have r1 := read 1 (by decide)
  have n := stackRead fm 0 (by decide)
  have tag := stackRead fm' 1 (by decide)
  change InRegions _ (b.sp+0#64) 8 at r0
  change InRegions _ (b.sp+8#64) 8 at r1
  rw [BitVec.add_zero] at r0
  change m.read (b.sp+0#64) 8 = _ at n
  change m'.read (b.sp+8#64) 8 = _ at tag
  rw [BitVec.add_zero] at n
  let t := ((((((b.write .x .x19 W).write .x .x20 (word W 16)).write .x .x21 (o.gpr .x0)).write .x .x22
    (o.gpr .x1)).write .x .x7 (stackArg o 0)).write .x .x23 (o.gpr .x2)).write .x .x28 (stackArg o 1)
  have w1 := write 224 (by omega)
  have w2 := write 232 (by omega)
  have w3 := write 320 (by omega)
  have w4 := write 240 (by omega)
  simp only [word,Mem.writeW,BitVec.setWidth_eq,m',m] at w1 w2 w3 w4 n tag
  refine WP.of_runBlock ⟨{t with mem := m'},?_,?_⟩
  · arun [t,m',m,word,alenO,dataO,dstO,lenO,base,Mem.writeW,w1,w2,w3,w4,r0,r1,n,tag,BitVec.add_zero,
      g .x0 (by decide),g .x1 (by decide),g .x2 (by decide),g .x5 (by decide),g .x6 (by decide),g .x7 (by decide)]
  constructor
  · exact ⟨by simp [t,gpr_write],by simp [t,gpr_write],by simp [t,gpr_write],st,perm.of_eq rd wr⟩
  all_goals try (solve | simp [t,gpr_write,g])
  · unfold m' m word
    repeat first | rw [Mem.readW_writeW_self64] | rw [readW_writeW_other _ _ _ (by decide) (by decide) (by decide)]
  · unfold m' m word
    repeat first | rw [Mem.readW_writeW_self64] | rw [readW_writeW_other _ _ _ (by decide) (by decide) (by decide)]
  · exact Mem.readW_writeW_self64 ..
  · unfold m' m word
    repeat first | rw [Mem.readW_writeW_self64] | rw [readW_writeW_other _ _ _ (by decide) (by decide) (by decide)]
  · have saved : SavedAt b.mem W o := by
      rw [mb,ma]; exact fun p hp => (savedMem_slot _ _ _ p hp).trans (ga _ ((by decide : ∀ p ∈ VG.Impl.AesGcm.AArch64.saved, p.1 ≠ .x9) p hp))
    exact saved.frame fm' fun r hr => List.mem_singleton.mp hr ▸ Offset.disjoint W (.inl (by decide)) (by decide) (by decide)
  · exact combine fm'
  · exact rd
  · exact wr

open VG.Spec.Aes (bytesAt)
open VG.Spec.Gcm (ctxH blockAt)
open VG.Proof.Gcm.AArch64.Pmull (MulKey)

open VG.Impl.Gcm.AArch64.Pmull (C tReg sReg poly loadPw pwOff)
open VG.Proof.Gcm.AArch64.Pmull (keyV pp)

abbrev FirstPower := ∀ H, keyV H = pp H 1

theorem cachedKey_ok {u : State} {P : Addr} {H : Spec.Gcm.Block}
    (ptr : u.gpr .x8 = P)
    (take : InRegions (u.rd++u.wr) (P+16#64) 16) (key : u.mem.read (P+16#64) 16 = keyV H) :
    WP isa (.block cachedKey) u fun z => Fast.HKey H z ∧ Regs [.x0,.x5,.x6,.x7] u z := by
  have off : pwOff 1 = 16 := by decide
  refine WP.of_runBlock ⟨_,by unfold cachedKey; arun [off,ptr,take],?_⟩
  refine ⟨⟨?_,?_,?_⟩,⟨?_,rfl,rfl,rfl,rfl⟩⟩
  · simp [v_setV,gpr_write]; rfl
  · simpa [v_setV,v_write,tReg,sReg,C] using key
  · simp [v_setV,v_write,tReg,sReg,C]; rfl
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hr
    simp [gpr_setV,gpr_write,hr.2.1]

abbrev withPower (s : State) (p : Addr) := s.write .x .x8 p

theorem powerPtr_ok {wn : Nat} {o s : State} {W : Addr} (e : Entry wn o s W)
    (slot : InRegions (o.rd++o.wr) (stackArgAddr o 2) 8) (sep : (slotR o.sp 16).Disjoint (workR wn W)) :
    WP isa (.block [.ldrSp .x8 16]) s fun t => t = withPower s (stackArg o 2) := by
  have a : InRegions (s.rd++s.wr) (s.sp+16#64) 8 := by rw [e.rd,e.wr,e.env.sp]; exact slot
  have k : s.mem.read (s.sp+16#64) 8 = stackArg o 2 := by
    rw [e.env.sp]
    exact e.frame.readW (r := slotR o.sp 16) (Region.contains_self _ _)
      (by simpa only [List.mem_singleton,forall_eq] using sep) (by decide)
  exact WP.of_runBlock ⟨_,by arun [a,k],rfl⟩

theorem front_ok {wn : Nat} {o s : State} {W : Addr} (L : Lay wn (o.gpr .x0) (word W 16) W)
    (mul : MulKey) (preparedKey : FirstPower) (e : Entry wn o s W) (ha : (o.gpr .x5).toNat ≤ 16)
    (nonce : DataOk wn (word W 16) W o (o.gpr .x2) 12)
    (aad : DataOk wn (word W 16) W o (o.gpr .x4) (o.gpr .x5).toNat)
    (slot : InRegions (o.rd++o.wr) (stackArgAddr o 2) 8) (disSlot : (slotR o.sp 16).Disjoint (workR wn W))
    (powers : GhWCall o (o.gpr .x0) (word (word W 16) 16) (word W 512) (stackArg o 2))
    (disP : (⟨stackArg o 2,128⟩ : Region).Disjoint (workR wn W))
    (sub : ∀ r ∈ j0Frame (word W 16) W, r.Sub (workR wn W)) :
    WP isa cachedFront s
      (Fast.FFront wn (o.gpr .x0) (word W 16) W o.sp (ctxH o.mem (o.gpr .x0))
        (bytesAt o.mem (o.gpr .x2) 12) (bytesAt o.mem (o.gpr .x4) (o.gpr .x5).toNat)
        (o.gpr .x6) (stackArg o 0).toNat s) := by
  have hh : blockAt s.mem (word (o.gpr .x0) 240) = ctxH o.mem (o.gpr .x0) :=
    blockAt_frame e.frame (by simpa only [List.mem_singleton,forall_eq] using (L.cw'.sub_left (Offset.sub_base (o.gpr .x0) (by decide : 240 + 16 ≤ 256))))
  refine WP.seq ((powerPtr_ok e slot disSlot).mono ?_)
  rintro _ rfl
  let u := withPower s (stackArg o 2)
  have g : Regs [.x8] s u := ⟨by
    intro r hr
    have ne : r ≠ .x8 := by simpa only [List.mem_singleton] using hr
    simp [u,withPower,gpr_write,ne],rfl,rfl,rfl,rfl⟩
  have j : FixedNonceIn wn (o.gpr .x0) (word W 16) W o.sp u.gpr (ctxH o.mem (o.gpr .x0)) (o.gpr .x2) u :=
    ⟨e.env.of_regs g,fun _ _ => rfl,e.x23,nonce.of_eq e.rd e.wr,hh⟩
  have nonceBytes : bytesAt s.mem (o.gpr .x2) 12 = bytesAt o.mem (o.gpr .x2) 12 :=
    bytesAt_frame e.frame (by simpa only [List.mem_singleton,forall_eq] using nonce.w) (by decide)
  have aadBytes : bytesAt s.mem (o.gpr .x4) (o.gpr .x5).toNat = bytesAt o.mem (o.gpr .x4) (o.gpr .x5).toNat :=
    bytesAt_frame e.frame (by simpa only [List.mem_singleton,forall_eq] using aad.w) (Nat.le_of_lt (o.gpr .x5).isLt)
  rw [← nonceBytes,← aadBytes]
  apply WP.mono (Q := Fast.FFront _ _ _ _ _ _ _ _ _ _ u) (Q' := _) (s := u) (c := Impl.AesGcm.AArch64.Fast.frontWith cachedKey)
  · refine Fast.frontWith_ok L cachedKey mul (n := (stackArg o 0).toNat) j (aad.of_eq e.rd e.wr) ha e.x4 (by simpa [u,withPower,gpr_write] using e.x5) e.x6
      (by simpa [u,withPower,gpr_write] using e.x7) ?_
    intro t _ _ f rd wr x8
    have frame : Frame [workR wn W] o.mem t.mem := e.frame.trans (f.sub fun r h => ⟨_,.head _,sub r h⟩)
    have access : (⟨stackArg o 2,128⟩ : Region).Contains (stackArg o 2 + 16#64) 16 :=
      Offset.contains_base _ (by decide) (by decide)
    refine cachedKey_ok (P := stackArg o 2) (x8.trans (by simp [u,withPower,gpr_write])) ?_ ?_
    · rw [rd,wr]; change InRegions (s.rd++s.wr) _ _; rw [e.rd,e.wr]
      exact powers.reads _ _ ⟨_,.head _,access⟩
    · rw [preparedKey]
      have old := (powers.repr 0 (by decide)).2
      exact (frame.read (r := ⟨stackArg o 2,128⟩) access
        (by simpa only [List.mem_singleton,forall_eq] using disP) (by decide)).trans old
  · intro t h
    exact ⟨h.env,h.x22,h.x28,h.x23,h.x26,h.hH,h.j0,h.cb,h.y,h.key,h.frame,h.rd,h.wr⟩

end VG.Proof.AesGcm.AArch64.Contiguous.Prepared

end

/-! The prepared AES and AES/SHA3 records use the same two-pointer CTR
remainder. The SHA3 record skips the groups already encrypted and hashed. -/

@[expose] public section
namespace VG.Proof.AesGcm.AArch64.Contiguous.Prepared

open VG VG.AArch64 VG.AArch64.RegUpd VG.Impl.AesGcm.AArch64
open VG.Impl.AesGcm.AArch64.Contiguous
open DirectGather.Generic (Encrypted aligned_ok)
open VG.Proof.Gcm (Ctr)
open VG.Spec.Gcm (Block)

abbrev done (fused : Bool) (n : Nat) := if fused then Stitch.pre n else 0
abbrev tailRegs : List Reg := [.x9,.x23,.x24,.x25,.x26,.x27]

theorem done_le (fused : Bool) (n : Nat) : done fused n ≤ n := by
  cases fused
  · exact Nat.zero_le _
  · exact Nat.mul_div_le n 128

theorem done_mod (fused : Bool) (n : Nat) : done fused n % 16 = 0 := by
  cases fused
  · rfl
  · change (128*(n/128))%16 = 0; omega

structure TailArgs (fused : Bool) (n : Nat) (D O : Addr) (s t : State) : Prop extends Regs tailRegs s t where
  src : t.gpr .x23 = word D (done fused n)
  dst : t.gpr .x26 = word O (done fused n)
  start : t.gpr .x27 = word O (done fused n)
  len : t.gpr .x24 = BitVec.ofNat 64 (n-done fused n)
  cursor : t.gpr .x25 = 0

theorem remainder_ok (fused : Bool) {s : State} {n : Nat} {D O W : Addr}
    (src : s.gpr .x23 = D) (len : s.gpr .x26 = BitVec.ofNat 64 n) (hn : n < 2^64)
    (key : s.gpr .x19 = W) (rd : InRegions (s.rd++s.wr) (word W dstO) 8)
    (out : s.mem.readW (word W dstO) 64 = O) :
    WP isa (.block (remainder fused)) s (TailArgs fused n D O s) := by
  have dst : s.mem.read (W+320#64) 8 = O := out
  have read : InRegions (s.rd++s.wr) (W+320#64) 8 := rd
  have bits := Stitch.whole_eq len hn
  have hp : Stitch.pre n ≤ n := Nat.mul_div_le n 128
  cases fused
  · refine WP.of_runBlock ⟨_,by arun [remainder,dstO,key,read,dst],?_⟩
    refine ⟨⟨by others_tac, rfl,rfl,rfl,rfl⟩,?_,?_,?_,?_,?_⟩ <;> simp [gpr_write,src,len,word,done]
  · refine WP.of_runBlock ⟨_,by arun [remainder,Impl.AesGcm.AArch64.Stitch.whole,dstO,key,read,dst],?_⟩
    refine ⟨⟨by others_tac, rfl,rfl,rfl,rfl⟩,?_,?_,?_,?_,?_⟩
    · simp [gpr_write,src,bits,word,done]
    · simp [gpr_write,bits,word,done]
    · simp [gpr_write,bits,word,done]
    · rw [len] at bits
      simp [gpr_write,len,done,bits,Offset.ofNat_sub_ofNat hp]
    · simp [gpr_write]

theorem TailArgs.crIn {wn n R : Nat} {fused : Bool} {Ctx St W SP D O : Addr} {s r : State}
    (p : TailArgs fused n D O s r) (en : Env wn Ctx St W SP s)
    (rr : VG.Proof.AesGcm.AArch64.rounds (s.gpr .x22)) (nr : (s.gpr .x22).toNat = R)
    (sd : DataOk wn St W s D n) (od : DataW wn Ctx St W s O n) (mode : BufferLayout D O n) :
    CrInG wn true Ctx St W SP r.gpr R (done fused n) (word D (done fused n)) (word O (done fused n)) (n-done fused n) r := by
  have h := done_le fused n
  refine ⟨en.of_regs p.toRegs,fun _ _ => rfl,?_,?_,p.src,p.len,?_,(sd.drop h).of_eq p.rd p.wr,
    (od.drop h).of_eq p.rd p.wr,mode.sub (by omega),?_⟩
  · rw [← nr]; simpa using p.others .x22 (by decide)
  · rw [← nr]; exact rr
  · rw [done_mod]; exact p.cursor
  · simpa only [BitVec.add_zero] using p.dst

theorem encrypt_remainder {wn : Nat} (v : GcmImpl) (fused : Bool) {s : State} {n R : Nat}
    {D O Ctx St W SP : Addr} {iv : Block} (L : Lay wn Ctx St W) (en : Env wn Ctx St W SP s)
    (src : s.gpr .x23 = D) (len : s.gpr .x26 = BitVec.ofNat 64 n) (rounds : VG.Proof.AesGcm.AArch64.rounds (s.gpr .x22))
    (nr : (s.gpr .x22).toNat = R)
    (sd : DataOk wn St W s D n) (od : DataW wn Ctx St W s O n) (mode : BufferLayout D O n)
    (out : s.mem.readW (word W dstO) 64 = O)
    (ctr : Ctr s.mem (St+48) (St+64) (ciphOf s.mem Ctx R) iv (done fused n))
    (hv : v.ctr.scratch ≤ wn-512) :
    WP isa (.seq (.block (remainder fused)) (Impl.AesGcm.AArch64.Contiguous.Tail.finalAligned v.callees)) s fun t =>
      ∃ r, TailArgs fused n D O s r ∧ DirectGather.Generic.EncryptedWith (Tail.terminalCounter (n-done fused n)) wn Ctx St W SP r.gpr R iv (done fused n)
        (word D (done fused n)) (word O (done fused n)) (n-done fused n) s.mem t ∧
        t.rd = s.rd ∧ t.wr = s.wr := by
  have h := done_le fused n
  obtain bounds := en.perm.hWn
  refine WP.seq ((remainder_ok fused src len sd.lt en.x19 (in_left (rd := s.rd)
    (in_off en.perm.w (by change 320+8 ≤ wn; omega) (by omega))) out).mono ?_)
  intro r p
  have args := p.crIn en rounds nr sd od mode
  have ci := p.mem ▸ ctr
  refine (WP.with_rdwr (Tail.finalAligned_ok L v args (done_mod ..) ci hv)).mono ?_
  intro t ⟨text,rd,wr⟩
  exact ⟨r,p,p.mem ▸ text,rd.trans p.rd,wr.trans p.wr⟩

theorem authArgs_ok (fused : Bool) {s : State} {n : Nat} {O W : Addr} (hn : n < 2^64)
    (start : s.gpr .x27 = word O (done fused n)) (work : s.gpr .x19 = W)
    (read : InRegions (s.rd++s.wr) (word W lenO) 8)
    (length : s.mem.readW (word W lenO) 64 = BitVec.ofNat 64 n) :
    WP isa (.block (authArgs fused)) s fun t =>
      t.gpr .x26 = BitVec.ofNat 64 n ∧ t.gpr .x23 = word O (done fused n) ∧
      t.gpr .x24 = BitVec.ofNat 64 (n-done fused n) ∧ Regs [.x9,.x23,.x24,.x26] s t := by
  have mem : s.mem.read (W+240#64) 8 = BitVec.ofNat 64 n := length
  change InRegions _ (W+240#64) 8 at read
  cases fused
  · refine WP.of_runBlock ⟨_,by arun [authArgs,lenO,work,read,mem],?_⟩
    exact ⟨by simp [gpr_write],by simp [gpr_write,start],by simp [gpr_write,done],⟨by others_tac,rfl,rfl,rfl,rfl⟩⟩
  · have bits : (BitVec.ofNat 64 n >>> 7) <<< 7 = BitVec.ofNat 64 (Stitch.pre n) := by
      rw [Proof.Gcm.AArch64.Stitch.ushr7 hn,Stitch.shl7 (by have := Nat.mul_div_le n 128; omega)]
    refine WP.of_runBlock ⟨_,by arun [authArgs,Impl.AesGcm.AArch64.Stitch.whole,lenO,work,read,mem],?_⟩
    exact ⟨by simp [gpr_write],by simp [gpr_write,start],
      by simp [gpr_write,bits,done,Offset.ofNat_sub_ofNat (Nat.mul_div_le n 128)],⟨by others_tac,rfl,rfl,rfl,rfl⟩⟩

/-- Construct the GHASH call on all unstitched whole blocks of ciphertext. -/
theorem authCallArgs {wn : Nat} (fused : Bool) {s : State} {n : Nat} {Ctx St W SP O : Addr}
    {H : Block} {x : List Byte} (L : Lay wn Ctx St W) (env : Env wn Ctx St W SP s)
    (od : DataOk wn St W s O n) (start : s.gpr .x27 = word O (done fused n))
    (length : s.mem.readW (word W lenO) 64 = BitVec.ofNat 64 n) (hh : Spec.Gcm.blockAt s.mem (word Ctx 240) = H)
    (aligned : x.length % 16 = 0) :
    WP isa (.block (authRemainder fused)) s fun t =>
      ∃ u, Regs [.x9,.x23,.x24,.x26] s u ∧ u.gpr .x26 = BitVec.ofNat 64 n ∧
        Abs3 wn Ctx St W SP u.gpr 16 H x (word O (done fused n)) (n-done fused n) (u.gpr .x25).toNat s.mem 0 t ∧ t.mem = s.mem := by
  have hn := done_le fused n
  rw [authRemainder,WP.block_append_iff]
  refine (authArgs_ok fused od.lt start env.x19 (env.perm.wR (by decide)) length).mono ?_
  intro u ⟨n26,d23,n24,regs⟩
  have m : AbsMid wn Ctx St W SP u.gpr 16 H x (word O (done fused n)) (n-done fused n)
      (u.gpr .x25).toNat s.mem 0 u := by
    refine ⟨env.of_regs regs,fun _ _ => rfl,Nat.zero_le _,by simpa only [BitVec.add_zero] using d23,
      by simpa only [Nat.sub_zero] using n24,by simp,(od.drop hn).of_eq regs.rd regs.wr,
      regs.mem ▸ hh,?_,.inr (by simpa only [Nat.add_zero] using aligned),regs.mem ▸ Frame.refl _ _⟩
    intro ha
    simpa only [regs.mem,Spec.Aes.bytesAt,List.range_zero,List.map_nil,List.append_nil] using ha
  exact (absSeg2_mem L (.inr rfl) m).mono fun t ⟨post,mem⟩ => ⟨u,regs,n26,post,mem.trans regs.mem⟩

theorem authCall {wn : Nat} (v : GcmImpl) (g : GhashWithImpl) (fused : Bool) {s : State} {n : Nat}
    {Ctx St W SP O P : Addr} {H : Block} {x : List Byte} (L : Lay wn Ctx St W) (env : Env wn Ctx St W SP s)
    (od : DataOk wn St W s O n) (start : s.gpr .x27 = word O (done fused n))
    (length : s.mem.readW (word W lenO) 64 = BitVec.ofNat 64 n) (hh : Spec.Gcm.blockAt s.mem (word Ctx 240) = H)
    (aligned : x.length % 16 = 0) (pw : GhWCall s Ctx (word St 16) (word W 512) P)
    (slot : s.mem.readW (word s.sp 16) 64 = P) (read : InRegions (s.rd++s.wr) (word s.sp 16) 8) :
    let k := n-done fused n
    WP isa (.seq (.block (authRemainder fused)) (authBlocks v.callees g.fn)) s fun t =>
      ∃ u, Regs [.x9,.x23,.x24,.x26] s u ∧ u.gpr .x26 = BitVec.ofNat 64 n ∧
        AbsMid wn Ctx St W SP u.gpr 16 H x (word O (done fused n)) k (u.gpr .x25).toNat s.mem (16*(k/16)) t ∧
        k-16*(k/16) < 16 ∧ t.rd = s.rd ∧ t.wr = s.wr := by
  refine WP.seq ((WP.with_rdwr (authCallArgs fused L env od start length hh aligned)).mono ?_)
  intro a ⟨⟨u,r,n26,h,mem⟩,rd,wr⟩
  have sp := h.env.sp.trans env.sp.symm
  have p : GhWCall a Ctx (word St 16) (word W 512) P :=
    ⟨by rw [rd,wr]; exact pw.reads,pw.yp,pw.sp,mem ▸ pw.repr⟩
  have run : WP isa (authBlocks v.callees g.fn) a (GhPost a (word Ctx 240) (word St 16)
      (word (word O (done fused n)) 0) (word W 512) ((n-done fused n-0)/16)) := by
    refine WP.ite _ (eval_zero h.call.x3 (by have := h.call.n_lt; omega)) (fun zero => ?_) (fun _ => ?_)
    · have eq := of_decide_eq_true zero
      refine WP.block_nil ⟨rfl,rfl,rfl,fun _ _ _ => rfl,Frame.refl _ _,?_⟩
      rw [eq]
      rfl
    · exact pwSel_call v g (k := 16) (by decide)
        (by rw [sp,mem]; exact slot) (by rw [sp,rd,wr]; exact read) h.call p
  refine (WP.with_rdwr (absCall2With_ok L (.inr rfl) h run)).mono ?_
  intro t ⟨⟨m,lt⟩,tr,tw⟩
  simp only [Nat.zero_add,Nat.sub_zero] at m lt
  exact ⟨u,r,n26,m,lt,tr.trans rd,tw.trans wr⟩

end VG.Proof.AesGcm.AArch64.Contiguous.Prepared
