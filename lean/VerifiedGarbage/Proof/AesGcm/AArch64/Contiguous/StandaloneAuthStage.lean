module

public import VerifiedGarbage.Impl.AesGcm.AArch64.Contiguous.Standalone
public import VerifiedGarbage.Proof.AesGcm.AArch64.Absorb
public import VerifiedGarbage.Proof.AesGcm.AArch64.Contiguous.Aligned
public import VerifiedGarbage.Proof.AesGcm.AArch64.Contiguous.Calls
public import VerifiedGarbage.Proof.AesGcm.AArch64.Contiguous.StandaloneBatch
public import VerifiedGarbage.Proof.AesGcm.AArch64.Contiguous.StandalonePowers
public import VerifiedGarbage.Proof.AesGcm.AArch64.Crypt
public import VerifiedGarbage.Proof.AesGcm.AArch64.DirectGather.GeneralBodyCT
public import VerifiedGarbage.Proof.AesGcm.AArch64.DirectGather.GenericLoop
public import VerifiedGarbage.Proof.AesGcm.AArch64.Flush
public import VerifiedGarbage.Proof.AesGcm.AArch64.RelBase
public import VerifiedGarbage.Proof.AesGcm.AArch64.Tag
public import VerifiedGarbage.Proof.Gcm.Compose
public import VerifiedGarbage.Proof.Gcm.SealGather
import VerifiedGarbage.Proof.AesGcm.AArch64.Body
import VerifiedGarbage.Proof.AesGcm.AArch64.DirectGather.BatchesCT
import VerifiedGarbage.Proof.AesGcm.AArch64.Fn
import VerifiedGarbage.Proof.AesGcm.AArch64.Loops
import VerifiedGarbage.Proof.AesGcm.AArch64.PieceCT
import VerifiedGarbage.Proof.AesGcm.AArch64.Rel
import VerifiedGarbage.Proof.Cmac.Spec
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RelCTAssoc
import VerifiedGarbage.Proof.Gcm.Ctr
import VerifiedGarbage.Proof.Gcm.Stream
meta import VerifiedGarbage.Impl.AesGcm.AArch64.Contiguous.Standalone
meta import VerifiedGarbage.Proof.AesGcm.AArch64.DirectGather.GeneralBodyCT
meta import VerifiedGarbage.Proof.AesGcm.AArch64.RelBase
meta import VerifiedGarbage.Proof.Framework.AArch64.Exec

/-! ## AesGcm.AArch64.Contiguous.Padded -/

@[expose] public section
namespace VG.Proof.AesGcm.AArch64.Contiguous.Standalone
open VG VG.AArch64 VG.AArch64.RegUpd VG.Spec.Gcm
open VG.Spec.Aes (bytesAt)
open VG.Proof.Gcm (Absorbed)
open VG.Impl.AesGcm.AArch64
open VG.Impl.AesGcm.AArch64.Contiguous.Standalone
variable {wn n : Nat} {Ctx St W SP D : Addr} {k : Reg → Addr} {H : Block} {x : List Byte} {s : State}

/-- The final source fragment, padded to one full block, extends an aligned GHASH prefix. -/
theorem absorb_last {m m' : Mem} {y b : Addr} {pre part : List Byte}
    (ha : Absorbed m y b H pre) (aligned : pre.length % 16 = 0)
    (lo : 0 < part.length) (hi : part.length < 16)
    (hash : blockAt m' y = ghashFrom H (blockAt m y) [ofBytes (part ++ zeros (16-part.length))]) :
    Absorbed m' y b H ((pre ++ part) ++ zeros (padLen (pre ++ part).length)) := by
  have full : (part ++ zeros (16-part.length)).length = 16 := by
    simp only [List.length_append,Proof.Gcm.length_zeros]; omega
  have pad : padLen (pre ++ part).length = 16-part.length := by
    simp only [padLen,List.length_append]; omega
  rw [pad,List.append_assoc]
  apply Proof.Gcm.absorb_whole ha aligned (by rw [full])
  rw [Proof.Gcm.blocks_single full]
  exact hash

theorem hash_ok (v : GcmImpl) {P Y B S : Addr} {nb : Nat} (h : GhCall s P Y B S nb) :
    WP isa (hashBlocks v.callees) s (GhPost s P Y B S nb) := by
  refine WP.ite _ (eval_zero h.x3 (by have := h.n_lt; omega)) (fun z => ?_) (fun _ => gh_call v.gh h)
  have zn := of_decide_eq_true z
  refine WP.block_nil ⟨rfl,rfl,rfl,fun _ _ _ => rfl,Frame.refl _ _,?_⟩
  rw [zn]; rfl

/-- The complete blocks are consumed before the final source bytes are padded. -/
theorem initial
    (he : Env wn Ctx St W SP s) (hk : Kept k s) (src : s.gpr .x23 = D)
    (len : s.gpr .x24 = BitVec.ofNat 64 n) (data : DataOk wn St W s D n)
    (key : blockAt s.mem (Ctx+BitVec.ofNat 64 240) = H) (bound : x.length%16 = 0) :
    AbsMid wn Ctx St W SP k 16 H x D n (s.gpr .x25).toNat s.mem 0 s :=
  ⟨he,hk,Nat.zero_le _,by simpa using src,by simpa using len,by simp,data,key,
      fun h => by simpa [bytesAt] using h,.inr (by simpa using bound),Frame.refl _ _⟩

theorem whole_ok (L : Lay wn Ctx St W) (v : GcmImpl)
    (he : Env wn Ctx St W SP s) (hk : Kept k s) (src : s.gpr .x23 = D)
    (len : s.gpr .x24 = BitVec.ofNat 64 n) (data : DataOk wn St W s D n)
    (key : blockAt s.mem (Ctx+BitVec.ofNat 64 240) = H) (bound : x.length%16 = 0) :
    WP isa (.seq (.block (absSeg2 16)) (hashBlocks v.callees)) s
      (fun t => AbsMid wn Ctx St W SP k 16 H x D n (s.gpr .x25).toNat s.mem (16*(n/16)) t) := by
  have mid := initial he hk src len data key bound
  refine WP.seq ((absSeg2_ok L (.inr rfl) mid).mono fun u a => ?_)
  exact ((absCall2With_ok L (.inr rfl) a (hash_ok v a.call)).mono fun _ r => by simpa using r.1)

/-- Hash a nonempty tail from the original source into the padded scratch block. -/
theorem lastArgs_ok (L : Lay wn Ctx St W)
    (he : Env wn Ctx St W SP s) (hk : Kept k s) (src : s.gpr .x23 = D)
    (len : s.gpr .x24 = BitVec.ofNat 64 n) (hi : n<16)
    (data : DataOk wn St W s D n) :
    WP isa (.seq (.block [mov .x25 .x24]) (padSeg 16 [mov .x12 .x23])) s
      (Pad1 wn Ctx St W SP k 16 n D s.mem) := by
  have setup : WP isa (.block [mov .x25 .x24]) s (fun t => t.gpr .x25 = BitVec.ofNat 64 n ∧ Regs [.x25] s t) := by
    refine WP.of_runBlock ⟨_,by arun [],?_⟩
    refine ⟨?_,by others_tac,rfl,rfl,rfl,rfl⟩
    simpa [gpr_write] using len
  refine WP.seq (setup.mono fun t ⟨num,r⟩ => ?_)
  have kept := hk.of_eq fun q h => r.others q (by
    simp only [keptRegs,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl <;> decide)
  have env := he.of_regs r
  have src' : t.gpr .x23 = D := (r.others _ (by decide)).trans src
  rw [←r.mem]
  apply padSeg_ok L (.inr rfl) env kept num hi
  · refine ⟨_,by arun [],?_⟩
    refine ⟨?_,by others_tac,rfl,rfl,rfl,rfl⟩
    simp [gpr_write,src']
  · rw [r.rd,r.wr]; exact data.rd
  · exact data.w.sub_right (Lay.wSub (by have := L.hWn; omega))

/-- Hash a nonempty tail from the original source into the padded scratch block. -/
theorem last_ok (L : Lay wn Ctx St W) (v : GcmImpl)
    (he : Env wn Ctx St W SP s) (hk : Kept k s) (src : s.gpr .x23 = D)
    (len : s.gpr .x24 = BitVec.ofNat 64 n) (lo : 0<n) (hi : n<16)
    (data : DataOk wn St W s D n) :
    WP isa (.seq (.block [mov .x25 .x24]) (.seq (padSeg 16 [mov .x12 .x23]) (ghCall v.callees))) s
      (TOut wn Ctx St W SP k 16 n
        (ghashFrom (blockAt s.mem (Ctx+BitVec.ofNat 64 240)) (blockAt s.mem (St+BitVec.ofNat 64 16))
          [ofBytes (bytesAt s.mem D n ++ zeros (16-n))]) s.mem) := by
  apply WP.assoc
  refine WP.seq ((lastArgs_ok L he hk src len hi data).mono fun t h => ?_)
  apply (padCall_ok L (.inr rfl) v h).mono
  intro u h
  simpa only [show ¬ n=0 by omega,↓reduceIte] using h

structure PaddedOut (wn : Nat) (C St W SP : Addr) (k : Reg → Addr) (H : Block) (txt : List Byte)
    (m : Mem) (t : State) : Prop where
  env : Env wn C St W SP t
  kept : Kept k t
  hash : Absorbed t.mem (St+BitVec.ofNat 64 16) (St+BitVec.ofNat 64 32) H (txt ++ zeros (padLen txt.length))
  frame : Frame (absFrame St W 16 ++ tFrame St W 16) m t.mem

theorem padded_ok (L : Lay wn Ctx St W) (v : GcmImpl)
    (he : Env wn Ctx St W SP s) (hk : Kept k s) (src : s.gpr .x23 = D)
    (len : s.gpr .x24 = BitVec.ofNat 64 n) (data : DataOk wn St W s D n)
    (key : blockAt s.mem (Ctx+BitVec.ofNat 64 240) = H) (bound : x.length%16 = 0)
    (ha : Absorbed s.mem (St+BitVec.ofNat 64 16) (St+BitVec.ofNat 64 32) H x) :
    WP isa (padded v.callees) s (PaddedOut wn Ctx St W SP k H (x++bytesAt s.mem D n) s.mem) := by
  unfold padded
  apply WP.assoc
  refine WP.seq ((whole_ok L v he hk src len data key bound).mono fun t h => ?_)
  let j := 16*(n/16)
  have le : j ≤ n := by dsimp [j]; omega
  have small : n-j < 16 := by dsimp [j]; omega
  have pre : (x ++ bytesAt s.mem D j).length%16=0 := by
    simp only [List.length_append,length_bytesAt,j]; omega
  have f : Frame (absFrame St W 16 ++ tFrame St W 16) s.mem t.mem :=
    h.frame.mono fun _ hr => List.mem_append_left _ hr
  have mid := h.abs ha
  change Absorbed t.mem _ _ H (x ++ bytesAt s.mem D j) at mid
  have xt : t.gpr .x24 = BitVec.ofNat 64 (n-j) := h.x24
  refine WP.ite _ (eval_zero xt (by omega)) (fun z => ?_) (fun z => ?_)
  · have zn := of_decide_eq_true z
    have je : n=j := by omega
    have hh : (x++bytesAt s.mem D n).length%16=0 := je ▸ pre
    refine WP.block_nil ⟨h.env,h.kept,?_,f⟩
    rw [Proof.Gcm.padLen_of_mod hh]
    rw [je]; simpa only [zeros,List.replicate_zero,List.append_nil] using mid
  · have nz : 0 < n-j := by have := of_decide_eq_false z; omega
    have rem := h.data.drop le
    have unchanged := bytesAt_frame h.frame (data_absFrame L (.inr rfl) rem) (by omega)
    have split : bytesAt s.mem D n = bytesAt s.mem D j ++ bytesAt s.mem (D+BitVec.ofNat 64 j) (n-j) := by
      exact (congrArg (bytesAt s.mem D) (show n = j+(n-j) by omega)).trans (bytesAt_add ..)
    refine (last_ok L v h.env h.kept h.x23 xt nz small rem).mono fun u a => ?_
    refine ⟨a.env,a.kept,?_,f.trans (a.frame.mono fun _ hr => List.mem_append_right _ hr)⟩
    rw [split,←List.append_assoc]
    apply absorb_last mid pre (by simpa only [length_bytesAt] using nz) (by simpa only [length_bytesAt] using small)
    have out := a.out
    change blockAt u.mem _ = ghashFrom (blockAt t.mem _) (blockAt t.mem _) [ofBytes (bytesAt t.mem (D+BitVec.ofNat 64 j) (n-j) ++ zeros (16-(n-j)))] at out
    simpa only [length_bytesAt,unchanged,h.hH] using out

end VG.Proof.AesGcm.AArch64.Contiguous.Standalone

end

@[expose] public section
namespace VG.Proof.AesGcm.AArch64.Contiguous.Standalone
open VG VG.AArch64 VG.Impl.AesGcm.AArch64
open VG.Impl.AesGcm.AArch64.Contiguous.Standalone
variable {wn n : Nat} {C St W SP D : Addr} {a b : State}

theorem hash_rel (v : GcmImpl) {H Y B S : Addr} {nb : Nat} (p : GhCall a H Y B S nb)
    (q : GhCall b H Y B S nb) (sp : a.sp = b.sp) : RelCT isa (Eq2 a b) (hashBlocks v.callees) TT := by
  refine rel_ite (eval_zero p.x3 (by have := p.n_lt; omega)) (eval_zero q.x3 (by have := q.n_lt; omega))
    (fun _ => ?_) (fun _ => rel_gh v.gh p q sp)
  exact rel_taint [] sp (by agree_tac []) ⟨.block [] 256,by decide⟩

theorem padded_rel (L : Lay wn C St W) (v : GcmImpl) (ea : Env wn C St W SP a) (eb : Env wn C St W SP b)
    (sa : a.gpr .x23 = D) (sb : b.gpr .x23 = D) (na : a.gpr .x24 = BitVec.ofNat 64 n)
    (nb : b.gpr .x24 = BitVec.ofNat 64 n) (da : DataOk wn St W a D n) (db : DataOk wn St W b D n) :
    RelCT isa (Eq2 a b) (padded v.callees) TT := by
  have ia := initial (x := []) ea (k := a.gpr) (fun _ _ => rfl) sa na da rfl (by decide)
  have ib := initial (x := []) eb (k := b.gpr) (fun _ _ => rfl) sb nb db rfl (by decide)
  unfold padded
  refine rel_seq (rel_taint [.x19,.x20,.x21,.x23,.x24] (ea.sp.trans eb.sp.symm)
    (by agree_tac [ea.x19,eb.x19,ea.x20,eb.x20,ea.x21,eb.x21,sa,sb,na,nb]) ⟨_,by taint_decide⟩)
    (absSeg2_ok L (.inr rfl) ia) (absSeg2_ok L (.inr rfl) ib) ?_
  intro u z p q
  refine rel_seq (hash_rel v p.call q.call (p.env.sp.trans q.env.sp.symm))
    (absCall2With_ok L (.inr rfl) p (hash_ok v p.call)) (absCall2With_ok L (.inr rfl) q (hash_ok v q.call)) ?_
  rintro u z ⟨p,lt⟩ ⟨q,_⟩
  refine rel_ite (eval_zero p.x24 (by omega)) (eval_zero q.x24 (by omega)) (fun _ => ?_) (fun _ => ?_)
  · exact rel_taint [] (p.env.sp.trans q.env.sp.symm) (by agree_tac []) ⟨.block [] 256,by decide⟩
  apply RelCT.assoc
  refine rel_seq (rel_taint [.x19,.x20,.x21,.x23,.x24] (p.env.sp.trans q.env.sp.symm)
    (by agree_tac [p.env.x19,q.env.x19,p.env.x20,q.env.x20,p.env.x21,q.env.x21,p.x23,q.x23,p.x24,q.x24])
    ⟨_,by taint_decide⟩)
    (lastArgs_ok L p.env p.kept p.x23 p.x24 lt (p.data.drop p.le))
    (lastArgs_ok L q.env q.kept q.x23 q.x24 lt (q.data.drop q.le)) ?_
  intro u z h g
  exact rel_gh v.gh h.call g.call (h.env.sp.trans g.env.sp.symm)

end VG.Proof.AesGcm.AArch64.Contiguous.Standalone

end

/-! The contiguous source and destination use the gather kernel's two-pointer ABI
for complete stitched batches and the same counter kernel for the remainder. -/

@[expose] public section
namespace VG.Proof.AesGcm.AArch64.Contiguous.Standalone
open VG VG.AArch64 VG.AArch64.RegUpd VG.Impl.AesGcm.AArch64
open VG.Impl.AesGcm.AArch64.DirectGather (hashO descO batches)
open VG.Impl.AesGcm.AArch64.Contiguous.Standalone
open VG.Proof.Gcm.AArch64.Stitch (BatchIn BatchProgress batchFrame batchTest PendingIn GatherLaws)
open VG.Proof.AesGcm.AArch64.DirectGather.Generic (Encrypted batchDone)
open VG.Spec.Gcm (Block blockAt blocksAt ghashFrom ctxH)
open VG.Spec.Aes (bytesAt)
open VG.Proof.Gcm (Ctr xorKs)
variable {wn R n : Nat} {Ctx St W SP D O : Addr} {icb Y : Block} {s u t : State}

structure EncIn (wn R n : Nat) (Ctx St W SP D O : Addr) (icb Y : Block) (s : State) : Prop where
  env : Env wn Ctx St W SP s
  rr : R=10 ∨ R=12 ∨ R=14
  x22 : s.gpr .x22 = BitVec.ofNat 64 R
  src : DataOk wn St W s D n
  dst : DataW wn Ctx St W s O n
  mode : BufferLayout D O n
  dataSlot : s.mem.readW (W+232#64) 64 = D
  lenSlot : s.mem.readW (W+240#64) 64 = BitVec.ofNat 64 n
  outSlot : s.mem.readW (W+336#64) 64 = O
  ctr : Ctr s.mem (St+48#64) (St+64#64) (ciphOf s.mem Ctx R) icb 0
  acc : blockAt s.mem (St+16#64) = Y

abbrev encArgs : List Instr := [.ldr .x .x23 .x19 dataO,.ldr .x .x24 .x19 lenO,
  .ldr .x .x26 .x19 descO,.str .x .x26 .x19 hashO,imm .x25 0]

structure SetUp (W D O : Addr) (n : Nat) (s t : State) : Prop where
  src : t.gpr .x23 = D
  len : t.gpr .x24 = BitVec.ofNat 64 n
  dst : t.gpr .x26 = O
  cursor : t.gpr .x25 = 0
  regs : Others [.x23,.x24,.x26,.x25] s t
  mem : t.mem = s.mem.writeW (W+352#64) O
  sp : t.sp=s.sp
  rd : t.rd=s.rd
  wr : t.wr=s.wr

theorem args_ok (c : EncIn wn R n Ctx St W SP D O icb Y s) :
    WP isa (.block encArgs) s (SetUp W D O n s) := by
  have bounds := c.env.perm.hWn
  have rd (d : Nat) (h : d+8 ≤ 512) : InRegions (s.rd++s.wr) (W+BitVec.ofNat 64 d) 8 := c.env.perm.wR h
  have wr : InRegions s.wr (W+352#64) 8 := in_off c.env.perm.w (by omega) (by omega)
  have a : s.mem.read (W+232#64) 8 = D := c.dataSlot
  have b : s.mem.read (W+240#64) 8 = BitVec.ofNat 64 n := c.lenSlot
  have o : s.mem.read (W+336#64) 8 = O := c.outSlot
  have r0 := rd 232 (by decide)
  have r1 := rd 240 (by decide)
  have r2 := rd 336 (by decide)
  refine WP.of_runBlock ⟨_,by unfold encArgs; arun [c.env.x19,dataO,lenO,descO,hashO,r0,r1,r2,wr,a,b,o],?_⟩
  exact ⟨by simp [gpr_write],by simp [gpr_write],by simp [gpr_write],by simp [gpr_write],
    by others_tac,rfl,rfl,rfl,rfl⟩

theorem SetUp.batch (c : EncIn wn R n Ctx St W SP D O icb Y s) (e : SetUp W D O n s u) :
    BatchIn wn Ctx St W SP D O R n u :=
  ⟨c.env.keep (fun r h => e.regs r (by simp only [List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl <;> decide))
    e.sp e.rd e.wr,c.rr,(e.regs _ (by decide)).trans c.x22,e.src,e.len,e.dst,
    c.src.of_eq e.rd e.wr,c.dst.of_eq e.rd e.wr,c.mode⟩

theorem SetUp.pending (c : EncIn wn R n Ctx St W SP D O icb Y s) (e : SetUp W D O n s u) :
    PendingIn wn St W O O 0 u := by
  refine ⟨?_,by simp,(c.dst.ok.take (Nat.zero_le n)).of_eq e.rd e.wr⟩
  rw [e.mem]; exact Mem.readW_writeW_self64 ..

theorem batch_ok (v : GcmImpl) (stitch forward : Bool) (L : Lay wn Ctx St W) (gh : stitch=true → GatherLaws)
    {P : Addr} (power : BatchPowers wn Ctx W P u) (hs : St=W+16#64)
    (h : BatchIn wn Ctx St W SP D O R n u) (hp : PendingIn wn St W O O 0 u)
    (ctr : Ctr u.mem (St+48#64) (St+64#64) (ciphOf u.mem Ctx R) icb 0) (acc : blockAt u.mem (St+16#64) = Y) :
    WP isa (if stitch then batches v.callees forward (VG.Impl.AesGcm.AArch64.Stitch.pwTbl (wn+48)) else .block []) u fun t =>
      BatchProgress wn R n 0 Ctx St W SP D O O icb Y u t (batchDone stitch n) (batchDone stitch n / 16) := by
  cases stitch
  · apply WP.block_nil
    simp only [batchDone,Bool.false_and,Bool.false_eq_true,ite_false,Nat.zero_div]
    exact ⟨Nat.zero_le _,⟨0,rfl⟩,by simp,by rfl,ctr,acc,
      by simpa using hp.slot,
      by simpa [batchDone] using h.x23,by simpa [batchDone] using h.x26,h.x24,h.env,
      fun _ _ _ _ _ _ => rfl,Frame.refl _ _,rfl,rfl⟩
  · apply (cachedBatches_ok v h L hp power hs (gh rfl).hash forward).mono
    intro t post
    obtain ⟨b,j,e,jval,p⟩ := Proof.Gcm.AArch64.Stitch.batches_progress (B := O) (T := 0) (h := 0) (k := 0)
      h L rfl (by simp) (by simpa using h.dst) acc ctr (by simpa using hp.slot) (by simpa using post)
    have eq : batchDone true n = b := by rw [e]; by_cases z : batchTest n = 0 <;> simp [batchDone,z]
    have count : j = b/16 := by
      rw [jval]; split
      · rename_i zero; simp [e,zero]
      · simp
    rwa [eq,← count]
theorem batch_apart {p : Nat} {q : Region} (lim : 768 ≤ wn) (ho : q.Disjoint ⟨O,p⟩)
    (hs : q.Disjoint ⟨St,80⟩) (hw : q.Disjoint (workR wn W)) :
    ∀ r ∈ batchFrame wn O St W p, q.Disjoint r := by
  intro r hr
  simp only [batchFrame,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl
  · exact ho
  · exact hs.sub_right (Lay.stSub (by decide))
  · exact hs.sub_right (Lay.stSub (by decide))
  · exact hw.sub_right (Lay.wSub (by change 352+8≤wn; omega))
  · exact hw.sub_right (Lay.wSub (by omega))

theorem SetUp.frame (e : SetUp W D O n s u) :
    Frame [⟨W+352#64,8⟩] s.mem u.mem := by
  rw [e.mem]; exact (Frame.refl _ _).writeW (.head _) _ (Region.contains_self _ _)

theorem SetUp.batchState (L : Lay wn Ctx St W) (c : EncIn wn R n Ctx St W SP D O icb Y s)
    (e : SetUp W D O n s u) :
    Ctr u.mem (St+48#64) (St+64#64) (ciphOf u.mem Ctx R) icb 0 ∧ blockAt u.mem (St+16#64) = Y := by
  have fr := e.frame
  have wc : (⟨Ctx,256⟩ : Region).Disjoint ⟨W+352#64,8⟩ := L.cw'.sub_right (Offset.sub_base W (by change 352+8 ≤ wn; have := L.hWn; omega))
  have key := ciph_frame fr (by simpa only [List.mem_singleton,forall_eq] using wc) c.rr
  rw [key]
  refine ⟨Ctr.frame fr (fun q hq => ?_) c.ctr,?_⟩
  · obtain rfl := List.mem_singleton.mp hq
    exact L.st_w (by decide) (.inr ⟨by decide,by decide⟩)
  · have apart : (⟨St+16#64,16⟩ : Region).Disjoint ⟨W+352#64,8⟩ := L.st_w (by decide) (.inr ⟨by decide,by decide⟩)
    rw [blockAt_frame fr (by simpa only [List.mem_singleton,forall_eq] using apart)]
    exact c.acc

theorem tail_args {p j : Nat} (L : Lay wn Ctx St W) (h : BatchIn wn Ctx St W SP D O R n u)
    (x25 : u.gpr .x25 = 0) (progress : BatchProgress wn R n 0 Ctx St W SP D O O icb Y u t p j) :
    CrInG wn true Ctx St W SP t.gpr R p (D+BitVec.ofNat 64 p) (O+BitVec.ofNat 64 p) (n-p) t ∧
    Ctr t.mem (St+48#64) (St+64#64) (ciphOf t.mem Ctx R) icb p := by
  have hp := progress.le
  have off : p%16=0 := Nat.mod_eq_zero_of_dvd progress.whole
  have keep (r : Reg) (hr : r∈preserved) (a : r≠.x23) (b : r≠.x24) (c : r≠.x26) (d : r≠.x30) :=
    progress.saved r hr a b c d
  have key := ciph_frame progress.frame (batch_apart L.hWn.1 ((h.dst.take hp).ctx) L.cs L.cw') h.rounds
  refine ⟨⟨progress.env,fun _ _ => rfl,(keep _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.x22,
    h.rounds,progress.src,progress.rest,?_,(h.src.drop hp).of_eq progress.rd progress.wr,
    (h.dst.drop hp).of_eq progress.rd progress.wr,h.apart.sub (by omega),?_⟩,?_⟩
  · rw [off,keep _ (by decide) (by decide) (by decide) (by decide) (by decide),x25];rfl
  · simpa only [BitVec.add_zero] using progress.dst
  · rw [key]; simpa only [Nat.zero_add] using progress.ctr

theorem guardedTail_ok (L : Lay wn Ctx St W) (v : GcmImpl) {p : Nat}
    (input : CrInG wn true Ctx St W SP t.gpr R p D O n t) (hp : p%16=0)
    (ctr : Ctr t.mem (St+48#64) (St+64#64) (ciphOf t.mem Ctx R) icb p) (hv : v.ctr.scratch ≤ wn-512) :
    WP isa (.ite (.zero .x .x24) (.block []) (Impl.AesGcm.AArch64.Contiguous.Tail.aligned v.callees)) t
      (Encrypted wn Ctx St W SP t.gpr R icb p D O n t.mem) := by
  have lt := input.data.lt
  have ev : AArch64.eval (.zero .x .x24) t = some (decide (n=0)) := by
    exact Proof.Aes.AArch64.Aese.eval_zero input.x24 lt
  apply WP.ite (decide (n=0)) ev
  · intro h
    obtain rfl := of_decide_eq_true h
    refine WP.block_nil ⟨input.env,fun _ _ => rfl,by simpa using input.x23,?_,input.x24,by simpa using input.x25,
      by rw [Nat.add_zero]; exact ⟨ctr.1, ctr.2⟩,by rfl,Frame.refl _ _⟩
    simpa using input.outAt.2.2
  · intro _; exact Tail.aligned_ok L v input hp ctr hv

theorem tail_apart {p : Nat} {q : Region} (lim : 768 ≤ wn) (ho : q.Disjoint ⟨O,p⟩)
    (hs : q.Disjoint ⟨St,80⟩) (hw : q.Disjoint (workR wn W)) :
    ∀ r ∈ crFrame wn St W O p, q.Disjoint r := by
  intro r hr
  simp only [crFrame,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl
  · exact ho
  · exact hs.sub_right (Lay.stSub (by decide))
  · exact hw.sub_right (Lay.wSub (by omega))

structure EncOut (wn R n : Nat) (Ctx St W SP D O : Addr) (icb Y : Block) (s t : State) : Prop where
  env : Env wn Ctx St W SP t
  x22 : t.gpr .x22 = s.gpr .x22
  x26 : t.gpr .x26 = O+BitVec.ofNat 64 n
  x28 : t.gpr .x28 = s.gpr .x28
  cipher : bytesAt t.mem O n = xorKs (ciphOf s.mem Ctx R) icb 0 (bytesAt s.mem D n)
  auth : ∃ j, 16*j ≤ n ∧ t.mem.readW (W+352#64) 64 = O+BitVec.ofNat 64 (16*j) ∧
    blockAt t.mem (St+16#64) = ghashFrom (ctxH s.mem Ctx) Y (blocksAt t.mem O j)
  frame : Frame (batchFrame wn O St W n) s.mem t.mem
  rd : t.rd=s.rd
  wr : t.wr=s.wr

theorem join {p j : Nat} {z : State} (L : Lay wn Ctx St W) (h : BatchIn wn Ctx St W SP D O R n u)
    (q : BatchProgress wn R n 0 Ctx St W SP D O O icb Y u t p j)
    (tail : Encrypted wn Ctx St W SP t.gpr R icb p (D+BitVec.ofNat 64 p) (O+BitVec.ofNat 64 p) (n-p) t.mem z)
    (rd : z.rd=t.rd) (wr : z.wr=t.wr) : EncOut wn R n Ctx St W SP D O icb Y u z ∧
      z.mem.readW (W+352#64) 64 = O+BitVec.ofNat 64 (16*j) := by
  have hp := q.le
  have hj : 16*j ≤ p := by simpa only [Nat.zero_add] using q.hashed
  have hn := h.src.lt
  have lim := L.hWn.1
  have cp := h.dst.take hp
  have split := split_disj (D := O) hp hn
  have kept := bytesAt_frame tail.frame (tail_apart lim split cp.ok.st cp.ok.w) (by omega)
  have data := h.src.drop hp
  have dis : (⟨D+BitVec.ofNat 64 p,n-p⟩ : Region).Disjoint ⟨O,p⟩ := by
    rcases h.apart with same|d
    · rw [← same]; exact split.symm
    · exact (d.sub_left (Offset.sub_base D (by omega))).sub_right (Region.sub_prefix hp)
  have source := bytesAt_frame q.frame (batch_apart lim dis data.st data.w) (by omega)
  have key := ciph_frame q.frame (batch_apart lim cp.ctx L.cs L.cw') h.rounds
  have rem := tail.out
  rw [source,key] at rem
  have whole := done_append (j := p) (l := n-p) (kept.trans q.data) (by simpa only [Nat.zero_add] using rem)
  have total : O+BitVec.ofNat 64 p+BitVec.ofNat 64 (n-p) = O+BitVec.ofNat 64 n := by
    rw [BitVec.add_assoc,← BitVec.ofNat_add,Nat.add_sub_cancel' hp]
  have keep (r : Reg) (a : r ∈ [Reg.x22,.x28]) : z.gpr r = u.gpr r := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at a
    rcases a with rfl|rfl <;> exact (tail.kept _ (by decide)).trans (q.saved _ (by decide) (by decide) (by decide) (by decide) (by decide))
  have hashApart : ∀ r ∈ crFrame wn St W (O+BitVec.ofNat 64 p) (n-p), (⟨W+352#64,8⟩ : Region).Disjoint r := by
    intro r hr
    simp only [crFrame,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl
    · exact ((h.dst.drop hp).ok.w.sub_right (Offset.sub_base W (by change 352+8≤wn; omega))).symm
    · exact (L.st_wn (by decide) (.inr ⟨by decide,by omega⟩)).symm
    · exact Offset.disjoint W (.inl (by decide)) (by decide) (by have := L.hWn;omega)
  have cursor := (tail.frame.readW (r := ⟨W+352#64,8⟩) (Region.contains_self _ _) hashApart (by decide : 64/8<2^64)).trans q.hashPtr
  refine ⟨?_,cursor⟩
  refine ⟨tail.env,keep _ (by decide),tail.dst.trans total,keep _ (by decide),by simpa only [Nat.add_sub_cancel' hp] using whole,?_,?_,rd.trans q.rd,wr.trans q.wr⟩
  · refine ⟨j,by omega,?_,?_⟩
    · exact cursor
    · have yApart : ∀ r ∈ crFrame wn St W (O+BitVec.ofNat 64 p) (n-p), (⟨St+16#64,16⟩ : Region).Disjoint r := by
        intro r hr
        simp only [crFrame,List.mem_cons,List.not_mem_nil,or_false] at hr
        rcases hr with rfl|rfl|rfl
        · exact ((h.dst.drop hp).ok.st.sub_right (Lay.stSub (by decide))).symm
        · exact Offset.disjoint St (.inl (by decide)) (by decide) (by decide)
        · exact L.st_wn (by decide) (.inr ⟨by decide,by omega⟩)
      have aligned := h.dst.take (Nat.le_trans hj hp)
      have blocks := blocksAt_frame tail.frame (tail_apart lim (split.sub_left (Region.sub_prefix hj)) aligned.ok.st aligned.ok.w) (by omega)
      rw [blockAt_frame tail.frame yApart,q.y,blocks]
  · apply Frame.trans (q.frame.sub (fun r hr => ?_)) (tail.frame.sub (fun r hr => ?_))
    · simp only [batchFrame,List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl|rfl|rfl|rfl|rfl
      · exact ⟨_,.head _,Region.sub_prefix hp⟩
      all_goals exact ⟨_,by simp [batchFrame],fun _ h => h⟩
    · simp only [crFrame,List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl|rfl|rfl
      · exact ⟨⟨O,n⟩,.head _,Offset.sub_base _ (by omega)⟩
      all_goals exact ⟨_,by simp [batchFrame],fun _ h => h⟩

theorem SetUp.liftOut {z : State} (L : Lay wn Ctx St W) (c : EncIn wn R n Ctx St W SP D O icb Y s)
    (e : SetUp W D O n s u) (h : EncOut wn R n Ctx St W SP D O icb Y u z) :
    EncOut wn R n Ctx St W SP D O icb Y s z := by
  have sub : (⟨W+352#64,8⟩ : Region).Sub (workR wn W) := Offset.sub_base W (by change 352+8≤wn; have := L.hWn; omega)
  have apart {r : Region} (d : r.Disjoint (workR wn W)) : ∀ q ∈ [⟨W+352#64,8⟩], r.Disjoint q :=
    by simpa only [List.mem_singleton,forall_eq] using d.sub_right sub
  have key := ciph_frame e.frame (apart L.cw') c.rr
  have hash := blockAt_frame e.frame (apart (L.cw'.sub_left (Lay.ctxSub (d := 240) (n := 16) (by decide))))
  change ctxH u.mem Ctx = ctxH s.mem Ctx at hash
  refine ⟨h.env,h.x22.trans (e.regs _ (by decide)),h.x26,h.x28.trans (e.regs _ (by decide)),?_,?_,?_,h.rd.trans e.rd,h.wr.trans e.wr⟩
  · simpa only [key,bytesAt_frame e.frame (apart c.src.w) (Nat.le_of_lt c.src.lt)] using h.cipher
  · simpa only [hash] using h.auth
  · apply Frame.trans (e.frame.sub ?_) h.frame
    intro r hr
    obtain rfl := List.mem_singleton.mp hr
    exact ⟨_,by simp [batchFrame,hashO],fun _ h => h⟩

theorem SetUp.power {P : Addr} (h : 768≤wn) (p : BatchPowers wn Ctx W P s) (e : SetUp W D O n s u) :
    BatchPowers wn Ctx W P u :=
  p.after (e.frame.sub fun r hr => ⟨_,List.mem_singleton_self _,List.mem_singleton.mp hr ▸
    Lay.wSub (d := 352) (by omega)⟩) e.sp e.rd e.wr

theorem encrypt_ok (v : GcmImpl) (L : Lay wn Ctx St W) (c : EncIn wn R n Ctx St W SP D O icb Y s)
    {P : Addr} (power : BatchPowers wn Ctx W P s) (hs : St=W+16#64) (width : wn=v.calls.pwWn)
    (gh : v.calls.pmull=true → GatherLaws) (hv : v.ctr.scratch ≤ wn-512) :
    WP isa (encrypt v.calls) s fun t => EncOut wn R n Ctx St W SP D O icb Y s t ∧
      t.mem.readW (W+352#64) 64 = O+BitVec.ofNat 64 (batchDone v.calls.pmull n)  := by
  subst wn
  refine WP.seq ((args_ok c).mono ?_)
  intro u e
  have h := SetUp.batch c e
  obtain ⟨ctr,acc⟩ := SetUp.batchState L c e
  refine WP.seq ((batch_ok v _ (!v.calls.stitch) L gh (e.power c.env.perm.hWn.1 power) hs h (SetUp.pending c e) ctr acc).mono ?_)
  intro t q
  obtain ⟨input,count⟩ := tail_args L h e.cursor q
  refine (WP.with_rdwr (guardedTail_ok L v input (Nat.mod_eq_zero_of_dvd q.whole) count hv)).mono ?_
  intro z ⟨tail,rd,wr⟩
  obtain ⟨out,cursor⟩ := join L h q tail rd wr
  exact ⟨SetUp.liftOut L c e out,by simpa only [Nat.mul_div_cancel' q.whole] using cursor⟩

theorem encrypt_rel {ivA ivB yA yB : Block} (v : GcmImpl) (L : Lay wn Ctx St W)
    (a : EncIn wn R n Ctx St W SP D O ivA yA s) (b : EncIn wn R n Ctx St W SP D O ivB yB t)
    {P : Addr} (pa : BatchPowers wn Ctx W P s) (pb : BatchPowers wn Ctx W P t)
    (hs : St=W+16#64) (width : wn=v.calls.pwWn) (gh : v.calls.pmull=true → GatherLaws) (hv : v.ctr.scratch ≤ wn-512) :
    RelCT isa (Eq2 s t) (encrypt v.calls) TT := by
  subst wn
  refine rel_seq (rel_taint [.x19] (a.env.sp.trans b.env.sp.symm) (by agree_tac [a.env.x19,b.env.x19])
    ⟨_,by taint_decide⟩) (args_ok a) (args_ok b) ?_
  intro u u' ea eb
  have ha := SetUp.batch a ea
  have hb := SetUp.batch b eb
  have ba := SetUp.pending a ea
  have bb := SetUp.pending b eb
  obtain ⟨ca,ya⟩ := SetUp.batchState L a ea
  obtain ⟨cb,yb⟩ := SetUp.batchState L b eb
  have pu := ea.power a.env.perm.hWn.1 pa
  have pz := eb.power b.env.perm.hWn.1 pb
  have batchRel : RelCT isa (Eq2 u u') (if v.calls.pmull then batches v.callees (!v.calls.stitch) (VG.Impl.AesGcm.AArch64.Stitch.pwTbl (v.calls.pwWn+48)) else .block []) TT := by
    cases flag : v.calls.pmull
    · change RelCT isa _ (.block []) TT
      exact rel_taint [] (ha.env.sp.trans hb.env.sp.symm) (by agree_tac []) ⟨.block [] 256,by decide⟩
    · exact cachedBatches_rel v ha hb L ba bb pu pz hs (!v.calls.stitch)
  refine rel_seq batchRel (batch_ok v _ (!v.calls.stitch) L gh pu hs ha ba ca ya) (batch_ok v _ (!v.calls.stitch) L gh pz hs hb bb cb yb) ?_
  intro t₁ t₂ qa qb
  obtain ⟨ra,_⟩ := tail_args L ha ea.cursor qa
  obtain ⟨rb,_⟩ := tail_args L hb eb.cursor qb
  refine rel_ite (Proof.Aes.AArch64.Aese.eval_zero ra.x24 ra.data.lt)
    (Proof.Aes.AArch64.Aese.eval_zero rb.x24 rb.data.lt) ?_ ?_
  · intro _; exact rel_taint [] (ra.env.sp.trans rb.env.sp.symm) (by agree_tac []) ⟨.block [] 256,by decide⟩
  · intro _; exact Tail.aligned_rel L v ra rb (Nat.mod_eq_zero_of_dvd qa.whole) hv

end VG.Proof.AesGcm.AArch64.Contiguous.Standalone

end

/-! ## AesGcm.AArch64.Contiguous.StandaloneTag -/

@[expose] public section
namespace VG.Proof.AesGcm.AArch64.Contiguous.Standalone
open VG VG.AArch64 VG.AArch64.RegUpd VG.Impl.AesGcm.AArch64 VG.Spec.Gcm
open VG.Impl.AesGcm.AArch64.Contiguous.Standalone
open VG.Spec.Aes (bytesAt)
open VG.Proof.Gcm (lensBlock)
variable {wn R : Nat} {C St W SP Tg : Addr} {s : State} {k : Reg → Addr}

abbrev argsRegs : List Reg := [.x0,.x1,.x2,.x3,.x4,.x5,.x6]

theorem tagArgs_ok (L : Lay wn C St W) (env : Env wn C St W SP s) (tag : DataW wn C St W s Tg 16)
    (hr : R=10 ∨ R=12 ∨ R=14) (rounds : s.gpr .x22 = BitVec.ofNat 64 R)
    (slot : s.mem.readW (W+BitVec.ofNat 64 tlO) 64 = Tg) :
    WP isa (.block tagArgs) s (fun t => Regs argsRegs s t ∧
      CtrToCall t C St (St+BitVec.ofNat 64 16) Tg (W+BitVec.ofNat 64 512) R 1 (wn-512)) := by
  have read := env.perm.wR (d := tlO) (n := 8) (by decide)
  change InRegions (s.rd ++ s.wr) (W+248#64) 8 at read
  apply WP.of_runBlock
  refine ⟨_,by arun [tagArgs,env.x19,read],?_⟩
  refine ⟨⟨by others_tac,rfl,rfl,rfl,rfl⟩,?_⟩
  refine ⟨?_,?_,?_,?_,?_,?_,?_,hr,?_,tag.ok.wrap,by decide,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp [gpr_write,env.x21]
  · simp [gpr_write,rounds]
  · simp [gpr_write,env.x20]
  · simp [gpr_write,env.x20]
  · simp [gpr_write]
  · simp [gpr_write]
  · change s.mem.read (W+248#64) 8 = Tg
    exact slot
  · rw [BitVec.toNat_add_of_lt (by have := L.sw; simp; omega)]
    simp; have := L.sw; omega
  · exact L.cs.sub_left (Region.sub_prefix (by decide)) |>.sub_right (Region.sub_prefix (by decide))
  · exact tag.ctx.sub_left (Region.sub_prefix (by decide))
  · exact (L.cw'.sub_left (Region.sub_prefix (by decide))).sub_right (Lay.wSub (by have := L.hWn; omega))
  · simpa using L.st_st (a := 0) (d := 16) (by decide) (by decide) (by decide)
  · exact tag.ok.st.symm.sub_left (Region.sub_prefix (by decide))
  · simpa using L.st_wn (a := 0) (n := 16) (d := 512) (k := wn-512) (by decide) (.inr ⟨by decide,by have := L.hWn; omega⟩)
  · exact .inr (tag.ok.st.symm.sub_left (Lay.stSub (by decide)))
  · exact L.st_wn (by decide) (.inr ⟨by decide,by have := L.hWn; omega⟩)
  · exact tag.ok.w.sub_right (Lay.wSub (by have := L.hWn; omega))
  · change Covers ([⟨C,240⟩,⟨St+BitVec.ofNat 64 16,16⟩] ++ [⟨St,16⟩,⟨Tg,16⟩,⟨W+BitVec.ofNat 64 512,wn-512⟩]) (s.rd++s.wr)
    refine covers_cons ?_ (covers_cons (covers_left (env.perm.stC (by decide))) (covers_cons ?_
      (covers_cons (covers_left tag.wr) (covers_left (env.perm.wCn (by have := L.hWn; omega))))))
    · intro addr m hh
      rcases hh with ⟨r,hr,hc⟩
      simp only [List.mem_singleton] at hr; subst r
      exact env.perm.ctx addr m ⟨⟨C,256⟩,List.mem_singleton_self _,by simp only [Region.Contains] at hc ⊢; omega⟩
    · simpa using covers_left (env.perm.stC (d := 0) (n := 16) (by decide))
  · change Covers [⟨St,16⟩,⟨Tg,16⟩,⟨W+BitVec.ofNat 64 512,wn-512⟩] s.wr
    refine covers_cons ?_ (covers_cons tag.wr (env.perm.wCn (by have := L.hWn; omega)))
    simpa using env.perm.stC (d := 0) (n := 16) (by decide)

structure DirectTagOut (wn : Nat) (C St W SP Tg : Addr) (k : Reg → Addr) (value : Block)
    (m : Mem) (s : State) : Prop where
  env : Env wn C St W SP s
  kept : Kept k s
  bytes : bytesAt s.mem Tg 16 = toBytes value
  frame : Frame [⟨St,16⟩,⟨Tg,16⟩,⟨W+BitVec.ofNat 64 512,wn-512⟩] m s.mem

theorem direct_ok (L : Lay wn C St W) (v : GcmImpl) (env : Env wn C St W SP s)
    (hk : Kept k s) (tag : DataW wn C St W s Tg 16) (hr : R=10 ∨ R=12 ∨ R=14)
    (rounds : s.gpr .x22 = BitVec.ofNat 64 R) (slot : s.mem.readW (W+BitVec.ofNat 64 tlO) 64 = Tg)
    (hv : v.ctr.scratch ≤ wn-512) :
    WP isa (.seq (.block tagArgs) (ctrCallG v.callees true)) s
      (DirectTagOut wn C St W SP Tg k ((blockAt s.mem (St+BitVec.ofNat 64 16)) ^^^
        ciphOf s.mem C R (blockAt s.mem St)) s.mem) := by
  refine WP.seq ((tagArgs_ok L env tag hr rounds slot).mono fun t ⟨r,c⟩ => ?_)
  refine (ctrTo_callLe v.ctr hv c).mono fun u q => ?_
  have gout := q.out
  rw [blocksAt_one,blocksAt_one,ctr32_single,List.cons.injEq] at gout
  have e := env.of_regs r
  refine ⟨e.of_saved q.saved q.sp q.rd q.wr,(hk.of_eq fun reg h => r.others reg (by
    simp only [keptRegs,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl <;> decide)).of_saved q.saved,?_,?_⟩
  · rw [Proof.Cmac.bytesAt_blockAt,gout.1,r.mem]
  · simpa only [r.mem] using q.frame

theorem lengths_ok (L : Lay wn C St W) (v : GcmImpl) (env : Env wn C St W SP s) (hk : Kept k s) :
    WP isa (lens v.callees 16 .x26 .x27) s
      (TOut wn C St W SP k 16 (s.gpr .x25).toNat
        (ghashFrom (blockAt s.mem (C+BitVec.ofNat 64 240)) (blockAt s.mem (St+BitVec.ofNat 64 16))
          [ofBytes (lensBlock (s.gpr .x26).toNat (s.gpr .x27).toNat)]) s.mem) := by
  exact WP.seq ((lensSeg_ok L (yo := 16) (.inr rfl) env hk (by change s.gpr .x25 = BitVec.ofNat 64 (s.gpr .x25).toNat; simp) (by decide)).mono fun _ h =>
    lensCall_ok L (.inr rfl) v h)

abbrev directFrame (wn : Nat) (St W Tg : Addr) :=
  tFrame St W 16 ++ [⟨St,16⟩,⟨Tg,16⟩,⟨W+BitVec.ofNat 64 512,wn-512⟩]

theorem tagSlot {m m' : Mem} (L : Lay wn C St W) (frame : Frame (tFrame St W 16) m m') :
    m'.readW (W+BitVec.ofNat 64 tlO) 64 = m.readW (W+BitVec.ofNat 64 tlO) 64 := by
  apply frame.readW (r := ⟨W+BitVec.ofNat 64 tlO,8⟩) (Region.contains_self _ _) _ (by decide)
  intro r hr
  simp only [tFrame,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl
  · exact (L.st_w (by decide) (.inr ⟨by decide,by decide⟩)).symm
  · exact L.w_wn (by decide) (by have := L.hWn; change 248+8 ≤ wn; omega) (by have := L.hWn; omega)
  · exact L.w_wn (by decide) (by have := L.hWn; change 248+8 ≤ wn; omega) (by have := L.hWn; omega)

theorem tag_ok (L : Lay wn C St W) (v : GcmImpl) (e : Env wn C St W SP s)
    (hk : Kept k s) (tag : DataW wn C St W s Tg 16) (hr : R=10 ∨ R=12 ∨ R=14)
    (rounds : s.gpr .x22 = BitVec.ofNat 64 R) (slot : s.mem.readW (W+BitVec.ofNat 64 tlO) 64 = Tg)
    (hv : v.ctr.scratch ≤ wn-512) :
    WP isa (tagDirect v.callees) s fun t => Env wn C St W SP t ∧ Kept k t ∧
      bytesAt t.mem Tg 16 = toBytes (ghashFrom (blockAt s.mem (C+BitVec.ofNat 64 240))
        (blockAt s.mem (St+BitVec.ofNat 64 16)) [ofBytes (lensBlock (s.gpr .x26).toNat (s.gpr .x27).toNat)]
          ^^^ ciphOf s.mem C R (blockAt s.mem St)) ∧ Frame (directFrame wn St W Tg) s.mem t.mem := by
  refine WP.seq ((WP.with_rdwr (lengths_ok L v e hk)).mono fun t ⟨a,rd,wr⟩ => ?_)
  have nonce : blockAt t.mem St = blockAt s.mem St := blockAt_frame a.frame fun r h => by
    simp only [tFrame,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl
    · simpa using L.st_st (a:=0) (n:=16) (d:=16) (k:=16) (.inl (by decide)) (by decide) (by decide)
    · simpa using L.st_w (a:=0) (n:=16) (d:=96) (k:=16) (by decide) (.inr ⟨by decide,by decide⟩)
    · simpa using L.st_wn (a:=0) (n:=16) (d:=512) (k:=256) (by decide) (.inr ⟨by decide,by have := L.hWn; omega⟩)
  have cipher := ciph_frame a.frame (fun r h => by
    simp only [tFrame,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl
    · exact L.cs.sub_right (Lay.stSub (by decide))
    · exact L.cw'.sub_right (Lay.wSub (by have := L.hWn; omega))
    · exact L.cw'.sub_right (Lay.wSub (by have := L.hWn; omega))) hr
  refine (direct_ok L v a.env a.kept (tag.of_eq rd wr) hr ((a.kept _ (by decide)).trans
    ((hk _ (by decide)).symm.trans rounds)) ((tagSlot L a.frame).trans slot) hv).mono fun u b => ?_
  exact ⟨b.env,b.kept,by rw [b.bytes,a.out,nonce,cipher],
    (a.frame.mono fun _ h => List.mem_append_left _ h).trans (b.frame.mono fun _ h => List.mem_append_right _ h)⟩

end VG.Proof.AesGcm.AArch64.Contiguous.Standalone

end

/-! ## AesGcm.AArch64.Contiguous.StandaloneFront -/

@[expose] public section
namespace VG.Proof.AesGcm.AArch64.Contiguous.Standalone
open VG VG.AArch64 VG.AArch64.RegUpd VG.Impl.AesGcm.AArch64
open VG.Spec.Gcm (Block blockAt blocks ctxH inc32 ghash)
open VG.Spec.Aes (bytesAt)
open VG.Proof.Gcm (padA)
open VG.Impl.AesGcm.AArch64.Contiguous.Standalone (entry padded)
variable {wn : Nat} {W : Addr} {s u t : State}

abbrev nonce (s : State) := bytesAt s.mem (s.gpr .x2) (s.gpr .x3).toNat
abbrev aadBytes (s : State) := bytesAt s.mem (s.gpr .x4) (s.gpr .x5).toNat
abbrev J (s : State) := Spec.Gcm.j0 (ctxH s.mem (s.gpr .x0)) (nonce s)
abbrev aadHash (s : State) := ghash (ctxH s.mem (s.gpr .x0)) (blocks (padA (aadBytes s)))

structure FrontOut (wn : Nat) (W : Addr) (s t : State) : Prop where
  input : EncIn wn (s.gpr .x1).toNat (stackArg s 0).toNat (s.gpr .x0) (W+16#64) W s.sp
    (s.gpr .x6) (s.gpr .x7) (inc32 (J s)) (aadHash s) t
  j : blockAt t.mem (W+16#64) = J s
  alen : t.mem.readW (W+224#64) 64 = s.gpr .x5
  len : t.mem.readW (W+240#64) 64 = stackArg s 0
  tag : t.mem.readW (W+248#64) 64 = stackArg s 1
  x28 : t.gpr .x28 = stackArg s 1
  saved : SavedAt t.mem W s
  frame : Frame [workR wn W] s.mem t.mem
  rd : t.rd=s.rd
  wr : t.wr=s.wr

theorem jArgs (c : Inner wn W s) (e : Entry wn W s u) :
    J0In wn (s.gpr .x0) (W+16#64) W s.sp u.gpr (ctxH s.mem (s.gpr .x0)) (s.gpr .x2) (s.gpr .x3).toNat u := by
  have hc := c.lay.cw'.sub_left (Lay.ctxSub (d := 240) (n := 16) (by decide))
  exact ⟨e.env,fun _ _ => rfl,e.x23,by simpa using e.x24,by simpa using e.x26,e.x27,c.iv.of_eq e.rd e.wr,
    blockAt_frame e.frame (by simpa only [List.mem_singleton,forall_eq] using hc)⟩

abbrev aadLoads : List Instr := [.ldr .x .x23 .x19 aadO,.ldr .x .x24 .x19 alenO]

theorem aadLoads_ok {n : Nat} {Ctx St SP A : Addr} (env : Env wn Ctx St W SP s)
    (ptr : s.mem.readW (W+216#64) 64=A) (len : s.mem.readW (W+224#64) 64=BitVec.ofNat 64 n) :
    WP isa (.block aadLoads) s fun t => t.gpr .x23=A ∧ t.gpr .x24=BitVec.ofNat 64 n ∧ Regs [.x23,.x24] s t := by
  have r := env.perm.wR (d := 216) (n := 8) (by decide)
  have l := env.perm.wR (d := 224) (n := 8) (by decide)
  have p : s.mem.read (W+216#64) 8=A := ptr
  have n' : s.mem.read (W+224#64) 8=BitVec.ofNat 64 n := len
  refine WP.of_runBlock ⟨_,by arun [aadLoads,env.x19,aadO,alenO,r,l,p,n'],?_,?_,?_⟩
  · simp [gpr_write]
  · simp [gpr_write]
  · exact ⟨by others_tac,rfl,rfl,rfl,rfl⟩

abbrev jf (s u : State) (W : Addr) (wn : Nat) (z : State) :=
  J0Out wn (s.gpr .x0) (W+16#64) W s.sp u.gpr (ctxH s.mem (s.gpr .x0)) (nonce s) u.mem z

theorem runJ (v : GcmImpl) (c : Inner wn W s) (e : Entry wn W s u) :
    WP isa (j0 v.callees) u (jf s u W wn) := by
  have bytes := bytesAt_frame e.frame (by simpa only [List.mem_singleton,forall_eq] using c.iv.w) (Nat.le_of_lt c.iv.lt)
  simpa only [jf,nonce,bytes] using j0_ok c.lay v (jArgs c e)

theorem loadJ {z : State} (c : Inner wn W s) (e : Entry wn W s u) (q : jf s u W wn z) :
    WP isa (.block aadLoads) z fun t => t.gpr .x23=s.gpr .x4 ∧ t.gpr .x24=s.gpr .x5 ∧ Regs [.x23,.x24] z t := by
  have ptr := (slot_kept q.frame (slots_j0Frame c.lay) (d := 216) (by decide) (by decide)).trans e.aad
  have len := (slot_kept q.frame (slots_j0Frame c.lay) (d := 224) (by decide) (by decide)).trans e.alen
  simpa only [BitVec.ofNat_toNat,BitVec.setWidth_eq] using aadLoads_ok (n := (s.gpr .x5).toNat) q.env ptr (by simpa using len)

abbrev padFrame (St W : Addr) := absFrame St W 16 ++ tFrame St W 16
theorem pad_sub (St W : Addr) : ∀ r ∈ padFrame St W, ∃ q ∈ j0Frame St W, r.Sub q := by
  intro r h
  simp only [padFrame,absFrame,tFrame,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨⟨St, 80⟩, .head _, Offset.sub_base St (by decide)⟩
  · exact ⟨⟨St, 80⟩, .head _, Offset.sub_base St (by decide)⟩
  · exact ⟨_, .tail _ (.tail _ (.head _)), fun _ h => h⟩
  · exact ⟨⟨St, 80⟩, .head _, Offset.sub_base St (by decide)⟩
  · exact ⟨_, .tail _ (.head _), fun _ h => h⟩
  · exact ⟨_, .tail _ (.tail _ (.head _)), fun _ h => h⟩

theorem slot_jf {C St : Addr} (L : Lay wn C St W) {d : Nat} (lo : 112≤d) (hi : d+8≤512) :
    ∀ r ∈ j0Frame St W, (slotR W d).Disjoint r := by
  have bounds := L.hWn
  intro r h
  simp only [j0Frame,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · simpa using (L.st_wn (a := 0) (n := 80) (d := d) (k := 8) (by decide) (.inr ⟨by omega,by omega⟩)).symm
  · exact Offset.disjoint W (.inr (by omega)) (by omega) (by decide)
  · exact Offset.disjoint W (.inl hi) (by omega) (by decide)

theorem pad_blk {C St : Addr} (L : Lay wn C St W) {d : Nat} (pos : d=0 ∨ d=48) :
    ∀ r ∈ padFrame St W, (⟨St+BitVec.ofNat 64 d,16⟩:Region).Disjoint r := by
  have bounds := L.hWn
  intro r h
  simp only [padFrame,absFrame,tFrame,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at h
  have hd : d+16≤80 := by omega
  have st (k : Nat) (hk : d+16≤k ∨ k+16≤d) (endK : k+16≤80) := L.st_st (a := d) (n := 16) (d := k) (k := 16) hk hd endK
  have wk (k len : Nat) (start : 96≤k) (endK : k+len≤wn) := L.st_wn (a := d) (n := 16) (d := k) (k := len) hd (.inr ⟨start,endK⟩)
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact st 16 (by omega) (by decide)
  · exact st 32 (by omega) (by decide)
  · exact wk 512 256 (by decide) (by omega)
  · exact st 16 (by omega) (by decide)
  · exact wk 96 16 (by decide) (by omega)
  · exact wk 512 256 (by decide) (by omega)

abbrev frontCode (v : Calls) : Prog isa :=
  .seq (.block entry) (.seq (j0 v.callees) (.seq (.block aadLoads) (padded v.callees)))

theorem front_then_ok {v : Calls} {tail : Prog isa} {Q : State → Prop}
    (h : WP isa (.seq (frontCode v) tail) s Q) :
    WP isa (.seq (.block entry) (.seq (j0 v.callees) (.seq (.block aadLoads) (.seq (padded v.callees) tail)))) s Q := by
  simpa only [frontCode,WP.seq_iff (M := isa)] using h

theorem front_then_rel {v : Calls} {tail : Prog isa}
    (h : RelCT isa (Eq2 s t) (.seq (frontCode v) tail) TT) :
    RelCT isa (Eq2 s t) (.seq (.block entry) (.seq (j0 v.callees) (.seq (.block aadLoads) (.seq (padded v.callees) tail)))) TT := by
  intro a b tr ur x y pub aa bb
  cases aa with | seq a₁ aa =>
    cases aa with | seq a₂ aa =>
      cases aa with | seq a₃ aa =>
        cases aa with | seq a₄ az =>
          cases bb with | seq b₁ bb =>
            cases bb with | seq b₂ bb =>
              cases bb with | seq b₃ bb =>
                cases bb with | seq b₄ bz =>
                  have eq := h _ _ _ _ _ _ pub (.seq (.seq a₁ (.seq a₂ (.seq a₃ a₄))) az) (.seq (.seq b₁ (.seq b₂ (.seq b₃ b₄))) bz)
                  simpa only [List.append_assoc] using eq

theorem front_ok (v : GcmImpl) (c : Inner wn W s) :
    WP isa (frontCode v.calls) s (FrontOut wn W s) := by
  refine WP.seq ((entry_ok c).mono ?_)
  intro u e
  refine WP.seq ((WP.with_rdwr (runJ v c e)).mono ?_)
  intro z ⟨j,jr,jw⟩
  refine WP.seq ((loadJ c e j).mono ?_)
  intro a ⟨a23,a24,ar⟩
  have L := c.lay
  have permR := ar.rd.trans (jr.trans e.rd)
  have permW := ar.wr.trans (jw.trans e.wr)
  have aData := c.aad.of_eq permR permW
  have y := Proof.Gcm.absorbed_nil (b := W+16#64+32#64) (ctxH s.mem (s.gpr .x0)) ((congrArg (fun m => blockAt m _) ar.mem).trans j.y)
  have key := (congrArg (fun m => blockAt m _) ar.mem).trans j.hH
  have n : a.gpr .x24=BitVec.ofNat 64 (s.gpr .x5).toNat := by simpa using a24
  refine (WP.with_rdwr (padded_ok L v (j.env.of_regs ar) (j.kept.of_others ar.others) a23 n aData key (by decide) y)).mono ?_
  intro b ⟨p,pr,pw⟩
  have mr : Frame (j0Frame (W+16#64) W) u.mem b.mem :=
    j.frame.trans (by rw [← ar.mem]; exact p.frame.sub (pad_sub _ _))
  have ws (q : Region) (hq : q ∈ j0Frame (W+16#64) W) : q.Sub (workR wn W) :=
    frontFrame_work W L.hWn q (List.mem_append_left _ hq)
  have ff : Frame [workR wn W] s.mem b.mem := e.frame.trans (mr.sub (fun q hq => ⟨_,.head _,ws q hq⟩))
  have rd := pr.trans permR
  have wr := pw.trans permW
  have slot (d : Nat) (hd : 112≤d) (hd' : d+8≤512) := mr.readW (r := slotR W d) (a := W+BitVec.ofNat 64 d) (w := 64) (Region.contains_self _ _) (slot_jf L hd hd') (by decide)
  have cb := (blockAt_frame p.frame (pad_blk L (d := 48) (.inr rfl))).trans ((congrArg (fun m => blockAt m _) ar.mem).trans j.cb)
  have init : blockAt b.mem (W+16#64) = J s := by
    have := blockAt_frame p.frame (pad_blk L (d := 0) (.inl rfl))
    simpa using this.trans ((congrArg (fun m => blockAt m _) ar.mem).trans (by simpa using j.j0))
  have fA : Frame [workR wn W] s.mem a.mem := by
    rw [ar.mem]
    exact e.frame.trans (j.frame.sub (fun q hq => ⟨_,.head _,ws q hq⟩))
  have A : bytesAt a.mem (s.gpr .x4) (s.gpr .x5).toNat = aadBytes s :=
    bytesAt_frame fA (by simpa only [List.mem_singleton,forall_eq] using c.aad.w) (Nat.le_of_lt c.aad.lt)
  have absorbed := p.hash.1
  simp only [List.nil_append,A] at absorbed
  change blockAt b.mem _ = ghash _ (blocks ((padA (aadBytes s)).take (Proof.Gcm.whole (padA (aadBytes s)).length))) at absorbed
  rw [Proof.Gcm.whole_of_mod (Proof.Gcm.length_padA_mod _),List.take_length] at absorbed
  refine ⟨⟨p.env,c.nr,by simpa using (p.kept .x22 (by decide)).trans e.x22,c.src.of_eq rd wr,c.dst.of_eq rd wr,c.mode,
    (slot 232 (by decide) (by decide)).trans e.src,by simpa using (slot 240 (by decide) (by decide)).trans e.len,
    (slot 336 (by decide) (by decide)).trans e.dst,Proof.Gcm.ctr_zero _ _ _ _ cb,absorbed⟩,init,
    (slot 224 (by decide) (by decide)).trans e.alen,(slot 240 (by decide) (by decide)).trans e.len,
    (slot 248 (by decide) (by decide)).trans e.tag,(p.kept .x28 (by decide)).trans e.x28,
    e.saved.frame mr (saved_j0Frame L),ff,rd,wr⟩

theorem front_rel (v : GcmImpl) (ca : Inner wn W s) (cb : Inner wn W t) (pub : onePub 2 s t) :
    RelCT isa (Eq2 s t) (frontCode v.calls) TT := by
  obtain ⟨ctx,_,iv,nl,aad,al,_,_,sp,_⟩ := pub
  refine rel_seq (entry_rel ca cb sp) (entry_ok ca) (entry_ok cb) ?_
  intro u w ea eb
  have ia := jArgs ca ea
  have ib := jArgs cb eb
  rw [←ctx,←sp,←iv,←nl] at ib
  refine rel_seq (j0_rel ca.lay v ia ib) (WP.with_rdwr (runJ v ca ea)) (WP.with_rdwr (runJ v cb eb)) ?_
  intro x z ⟨ja,ra,wa⟩ ⟨jb,rb,wb⟩
  refine rel_seq (rel_taint [.x19] (ja.env.sp.trans (sp.trans jb.env.sp.symm)) (by agree_tac [ja.env.x19,jb.env.x19])
    ⟨_,by taint_decide⟩) (loadJ ca ea ja) (loadJ cb eb jb) ?_
  intro a b ⟨pa,na,ar⟩ ⟨pb,nb,br⟩
  have env := jb.env.of_regs br
  have data := cb.aad.of_eq (br.rd.trans (rb.trans eb.rd)) (br.wr.trans (wb.trans eb.wr))
  rw [←ctx,←sp] at env
  rw [←aad,←al] at data
  rw [←aad] at pb
  rw [←al] at nb
  exact padded_rel ca.lay v (ja.env.of_regs ar) env pa pb (by simpa using na) (by simpa using nb)
    (ca.aad.of_eq (ar.rd.trans (ra.trans ea.rd)) (ar.wr.trans (wa.trans ea.wr))) data

end VG.Proof.AesGcm.AArch64.Contiguous.Standalone

end

@[expose] public section
namespace VG.Proof.AesGcm.AArch64.Contiguous.Standalone
open VG VG.AArch64 VG.Impl.AesGcm.AArch64 VG.Spec.Gcm
open VG.Proof.Gcm (xorKs)
open VG.Spec.Aes (bytesAt)
open VG.Proof.Gcm.AArch64.Stitch (batchFrame)
variable {wn : Nat} {W : Addr} {s a b t z : State}

abbrev ptBytes (s : State) := bytesAt s.mem (s.gpr .x6) (stackArg s 0).toNat
abbrev ctBytes (s t : State) := bytesAt t.mem (s.gpr .x7) (stackArg s 0).toNat
abbrev origKey (s : State) := ciphOf s.mem (s.gpr .x0) (s.gpr .x1).toNat

structure ReturnPrep (wn : Nat) (W : Addr) (s t : State) : Prop where
  j : blockAt t.mem (W+16#64) = J s
  key : ciphOf t.mem (s.gpr .x0) (s.gpr .x1).toNat = origKey s
  hash : ctxH t.mem (s.gpr .x0) = ctxH s.mem (s.gpr .x0)
  alen : t.mem.readW (W+224#64) 64 = s.gpr .x5
  len : t.mem.readW (W+240#64) 64 = stackArg s 0
  tag : t.mem.readW (W+248#64) 64 = stackArg s 1
  saved : SavedAt t.mem W s
  cipher : ctBytes s t = xorKs (origKey s) (inc32 (J s)) 0 (ptBytes s)

theorem after_slot {d k : Nat} (c : Inner wn W s) (start : 112 ≤ d) (stop : d+k ≤ 352) :
    ∀ r ∈ batchFrame wn (s.gpr .x7) (W+16#64) W (stackArg s 0).toNat,
      (⟨W+BitVec.ofNat 64 d,k⟩ : Region).Disjoint r := by
  have L := c.lay
  have bounds := L.hWn
  have sub : (⟨W+BitVec.ofNat 64 d,k⟩ : Region).Sub (workR wn W) := Offset.sub_base W (by omega)
  intro r hr
  simp only [batchFrame,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl
  · exact (c.dst.ok.w.sub_right sub).symm
  · exact (L.st_wn (by decide) (.inr ⟨by omega,by omega⟩)).symm
  · exact (L.st_wn (by decide) (.inr ⟨by omega,by omega⟩)).symm
  · exact Offset.disjoint W (.inl stop) (by omega) (by decide)
  · exact Offset.disjoint W (.inl (by omega)) (by omega) (by omega)

theorem after_j (c : Inner wn W s) :
    ∀ r ∈ batchFrame wn (s.gpr .x7) (W+16#64) W (stackArg s 0).toNat, (⟨W+16#64,16⟩ : Region).Disjoint r := by
  have L := c.lay
  have bounds := L.hWn
  intro r hr
  simp only [batchFrame,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl
  · exact (c.dst.ok.st.sub_right (Region.sub_prefix (by decide))).symm
  · exact st0_disj L (by decide) (by decide)
  · exact st0_disj L (by decide) (by decide)
  · exact st0_w L ⟨by decide,by change 352+8≤wn; omega⟩
  · exact st0_w L ⟨by decide,by omega⟩

theorem returnPrep (c : Inner wn W s) (f : FrontOut wn W s a)
    (e : EncOut wn (s.gpr .x1).toNat (stackArg s 0).toNat (s.gpr .x0) (W+16#64) W s.sp
      (s.gpr .x6) (s.gpr .x7) (inc32 (J s)) (aadHash s) a b)
    (pad : Frame (padFrame (W+16#64) W) b.mem t.mem) : ReturnPrep wn W s t := by
  have L := c.lay
  have bounds := L.hWn
  have pf := pad.sub (pad_sub _ _)
  have wpad : Frame [workR wn W] b.mem t.mem :=
    pf.sub fun r hr => ⟨_,.head _,frontFrame_work W bounds r (List.mem_append_left _ hr)⟩
  have onlyWork {r : Region} (h : r.Disjoint (workR wn W)) : ∀ q ∈ [workR wn W],r.Disjoint q :=
    by simpa only [List.mem_singleton,forall_eq] using h
  have inKey := ciph_frame f.frame (onlyWork L.cw') c.nr
  have keyApart := batch_apart bounds.1 c.dst.ctx L.cs L.cw'
  have key := (ciph_frame wpad (onlyWork L.cw') c.nr).trans ((ciph_frame e.frame keyApart c.nr).trans inKey)
  have sub := Lay.ctxSub (Ctx := s.gpr .x0) (d := 240) (n := 16) (by decide)
  have hr := L.cw'.sub_left sub
  have h := (blockAt_frame wpad (onlyWork hr)).trans ((blockAt_frame e.frame (fun r h => (keyApart r h).sub_left sub)).trans (blockAt_frame f.frame (onlyWork hr)))
  have ct := (bytesAt_frame wpad (onlyWork c.dst.ok.w) (Nat.le_of_lt c.dst.ok.lt)).trans e.cipher
  rw [inKey,bytesAt_frame f.frame (onlyWork c.src.w) (Nat.le_of_lt c.src.lt)] at ct
  have jp : blockAt t.mem (W+16#64) = blockAt b.mem (W+16#64) := by simpa using blockAt_frame pad (pad_blk L (d := 0) (.inl rfl))
  have slot (d : Nat) (hd : 112 ≤ d) (k : d+8≤352) :
      t.mem.readW (W+BitVec.ofNat 64 d) 64 = a.mem.readW (W+BitVec.ofNat 64 d) 64 :=
    (pf.readW (r := slotR W d) (Region.contains_self _ _) (slot_jf L hd (by omega)) (by decide)).trans
      (e.frame.readW (r := slotR W d) (Region.contains_self _ _) (after_slot c hd k) (by decide))
  exact ⟨jp.trans ((blockAt_frame e.frame (after_j c)).trans f.j),key,h,
    (slot 224 (by decide) (by decide)).trans f.alen,(slot 240 (by decide) (by decide)).trans f.len,
    (slot 248 (by decide) (by decide)).trans f.tag,
    (f.saved.frame e.frame (after_slot c (by decide : 112 ≤ 128) (by decide : 128+88≤352))).frame pf (saved_j0Frame L),ct⟩

abbrev sealed (s t z : State) :=
  encryptWith (origKey s) (ctxH s.mem (s.gpr .x0)) 16 (nonce s) (ptBytes s) (aadBytes s) =
    (ctBytes s t,bytesAt z.mem (stackArg s 1) 16)

theorem finishReturn (c : Inner wn W s) (h : ReturnPrep wn W s t) (env : Env wn (s.gpr .x0) (W+16#64) W s.sp z)
    (direct : Frame (directFrame wn (W+16#64) W (stackArg s 1)) t.mem z.mem) (post : sealed s t z) :
    WP isa (.block restore) z (fun x => GprAbi s x ∧ result s x) := by
  have L := c.lay
  have bounds := L.hWn
  have sch : ∀ r ∈ directFrame wn (W+16#64) W (stackArg s 1),(savedR W).Disjoint r := by
    intro r hr
    rcases List.mem_append.mp hr with h|h
    · exact saved_tFrame L (.inr rfl) r h
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl|rfl
      · exact (st0_saved L).symm
      · exact (c.tagData.ok.w.sub_right (Offset.sub_base W (by change 128+88≤wn; omega))).symm
      · exact Offset.disjoint W (.inl (by decide)) (by decide) (by omega)
  have dst : ∀ r ∈ directFrame wn (W+16#64) W (stackArg s 1),(dstR s).Disjoint r := by
    intro r hr
    rcases List.mem_append.mp hr with h|h
    · have rsub := pad_sub (W+16#64) W r (List.mem_append_right _ h)
      obtain ⟨q,hq,sub⟩ := rsub
      exact (c.dst.ok.w.sub_right (frontFrame_work W bounds q (List.mem_append_left _ hq))).sub_right sub
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl|rfl
      · exact c.dst.ok.st.sub_right (Region.sub_prefix (by decide))
      · exact c.dstTag
      · exact c.dst.ok.w.sub_right (Offset.sub_base W (by omega))
  have hold := bytesAt_frame direct dst (Nat.le_of_lt c.dst.ok.lt)
  refine (exit_ok env.x19 env.sp (covers_left env.perm.w) (h.saved.frame direct sch) (by omega)).mono ?_
  intro x ⟨abi,mem,_,_,_⟩
  exact ⟨abi,by unfold result; rw [mem,hold]; exact post⟩

end VG.Proof.AesGcm.AArch64.Contiguous.Standalone

end

/-! ## AesGcm.AArch64.Contiguous.StandaloneAuth -/

@[expose] public section
namespace VG.Proof.AesGcm.AArch64.Contiguous.Standalone
open VG VG.AArch64 VG.Spec.Gcm VG.Proof.Gcm
open VG.Spec.Aes (bytesAt)
open VG.Impl.AesGcm.AArch64.Contiguous.Standalone (padded)
variable {wn n j : Nat} {C St W SP O : Addr} {s : State} {k : Reg → Addr}

private theorem pad_message (a c : List Byte) : padA (padA a ++ c) = VG.Proof.Gcm.padded a c := by
  cases c with
  | nil =>
    simp only [List.append_nil,VG.Proof.Gcm.padded,ghashInput,↓reduceIte]
    rw [show padA (padA a) = padA a by
      change padA a ++ zeros (padLen (padA a).length) = padA a; rw [padLen_of_mod (length_padA_mod a)]; simp [zeros]]
  | cons b bs =>
    rw [VG.Proof.Gcm.padded,ghashInput_of_ne (by simp)]

theorem auth_ok (L : Lay wn C St W) (v : GcmImpl) (e : Env wn C St W SP s) (keep : Kept k s)
    (dst : DataOk wn St W s O n) (le : 16*j ≤ n) (endPtr : s.gpr .x26 = O+BitVec.ofNat 64 n)
    (slot : s.mem.readW (W+352) 64 = O+BitVec.ofNat 64 (16*j)) (aad : List Byte) (H : Block)
    (key : blockAt s.mem (C+BitVec.ofNat 64 240) = H)
    (acc : blockAt s.mem (St+BitVec.ofNat 64 16) =
      ghashFrom H (ghash H (blocks (padA aad))) (blocksAt s.mem O j)) :
    WP isa (.seq (.block DirectGather.suffixStart) (VG.Impl.AesGcm.AArch64.Contiguous.Standalone.padded v.callees)) s fun z =>
      Env wn C St W SP z ∧ Kept k z ∧ blockAt z.mem (St+BitVec.ofNat 64 16) =
        ghash H (blocks (VG.Proof.Gcm.padded aad (bytesAt s.mem O n))) ∧
      Frame (absFrame St W 16 ++ tFrame St W 16) s.mem z.mem := by
  refine WP.seq ((DirectGather.suffixStart_ok e le dst.lt endPtr slot).mono fun u ⟨src,len,r⟩ => ?_)
  let pre := padA aad ++ bytesAt s.mem O (16*j)
  have aligned : pre.length%16 = 0 := by
    change ((padA aad ++ _).length % 16) = 0
    rw [List.length_append,length_bytesAt,Nat.add_mod,length_padA_mod,Nat.mul_mod_right]
  have prior : Absorbed u.mem (St+BitVec.ofNat 64 16) (St+BitVec.ofNat 64 32) H pre := by
    constructor
    · rw [r.mem,whole_of_mod aligned,List.take_of_length_le (Nat.le_refl _),acc,blocksAt_eq]
      rw [show blocks pre = blocks (padA aad) ++ blocks (bytesAt s.mem O (16*j)) from blocks_append (length_padA_mod aad)]
      exact (ghashFrom_append ..).symm
    · rw [aligned,whole_of_mod aligned,List.drop_of_length_le (Nat.le_refl _)]
      rfl
  refine (padded_ok L v (e.of_regs r) (keep.of_others r.others) src len
    ((dst.drop le).of_eq r.rd r.wr) (r.mem ▸ key) aligned prior).mono fun z out => ?_
  refine ⟨out.env,out.kept,?_,r.mem ▸ out.frame⟩
  have split : bytesAt s.mem O n = bytesAt s.mem O (16*j) ++ bytesAt s.mem (O+BitVec.ofNat 64 (16*j)) (n-16*j) :=
    (congrArg (bytesAt s.mem O) (show n=16*j+(n-16*j) by omega)).trans (bytesAt_add ..)
  have txt : pre ++ bytesAt u.mem (O+BitVec.ofNat 64 (16*j)) (n-16*j) = padA aad ++ bytesAt s.mem O n := by
    rw [r.mem,split]; exact List.append_assoc ..
  have h := out.hash.1
  change _ = ghash H (blocks ((padA _).take (whole (padA _).length))) at h
  rw [txt,pad_message,whole_of_mod (length_padded ..),List.take_of_length_le (Nat.le_refl _)] at h
  exact h

theorem auth_rel {t : State} (L : Lay wn C St W) (v : GcmImpl)
    (ea : Env wn C St W SP s) (eb : Env wn C St W SP t)
    (da : DataOk wn St W s O n) (db : DataOk wn St W t O n) (le : 16*j ≤ n)
    (oa : s.gpr .x26 = O+BitVec.ofNat 64 n) (ob : t.gpr .x26 = O+BitVec.ofNat 64 n)
    (pa : s.mem.readW (W+352) 64 = O+BitVec.ofNat 64 (16*j)) (pb : t.mem.readW (W+352) 64 = O+BitVec.ofNat 64 (16*j)) :
    RelCT isa (Eq2 s t) (.seq (.block DirectGather.suffixStart) (VG.Impl.AesGcm.AArch64.Contiguous.Standalone.padded v.callees)) TT := by
  refine rel_seq (rel_taint [.x19] (ea.sp.trans eb.sp.symm) (by agree_tac [ea.x19,eb.x19]) ⟨_,by taint_decide⟩)
    (DirectGather.suffixStart_ok ea le da.lt oa pa) (DirectGather.suffixStart_ok eb le db.lt ob pb) ?_
  rintro _ _ ⟨x,y,r⟩ ⟨z,w,q⟩
  exact padded_rel L v (ea.of_regs r) (eb.of_regs q) x z y w ((da.drop le).of_eq r.rd r.wr) ((db.drop le).of_eq q.rd q.wr)

end VG.Proof.AesGcm.AArch64.Contiguous.Standalone

end

@[expose] public section
namespace VG.Proof.AesGcm.AArch64.Contiguous.Standalone
open VG VG.AArch64 VG.Impl.AesGcm.AArch64 VG.Spec.Gcm VG.Proof.Gcm
open VG.Impl.AesGcm.AArch64.Contiguous.Standalone (padded)
variable {wn : Nat} {W : Addr} {s a b : State}

abbrev authCode (v : Calls) : Prog isa := .seq (.block DirectGather.suffixStart) (VG.Impl.AesGcm.AArch64.Contiguous.Standalone.padded v.callees)

structure AuthOut (wn : Nat) (W : Addr) (s b t : State) : Prop where
  env : Env wn (s.gpr .x0) (W+16#64) W s.sp t
  kept : Kept b.gpr t
  hash : blockAt t.mem (W+16#64+16#64) = ghash (ctxH s.mem (s.gpr .x0)) (blocks (VG.Proof.Gcm.padded (aadBytes s) (ctBytes s b)))
  frame : Frame (padFrame (W+16#64) W) b.mem t.mem
  rd : t.rd=b.rd
  wr : t.wr=b.wr

theorem auth_stage (v : GcmImpl) (c : Inner wn W s) (f : FrontOut wn W s a)
    (e : EncOut wn (s.gpr .x1).toNat (stackArg s 0).toNat (s.gpr .x0) (W+16#64) W s.sp
      (s.gpr .x6) (s.gpr .x7) (inc32 (J s)) (aadHash s) a b) :
    WP isa (authCode v.calls) b (AuthOut wn W s b) := by
  obtain ⟨j,le,slot,acc⟩ := e.auth
  have before := returnPrep (t := b) c f e (Frame.refl _ _)
  have h : ctxH a.mem (s.gpr .x0) = ctxH s.mem (s.gpr .x0) := by
    apply blockAt_frame f.frame
    intro r hr
    obtain rfl := List.mem_singleton.mp hr
    exact c.lay.cw'.sub_left (Lay.ctxSub (d := 240) (n := 16) (by decide))
  rw [h] at acc
  refine (WP.with_rdwr (auth_ok c.lay v e.env (k := b.gpr) (fun _ _ => rfl)
    (c.dst.ok.of_eq (e.rd.trans f.rd) (e.wr.trans f.wr)) le e.x26 slot (aadBytes s) _ before.hash acc)).mono ?_
  rintro t ⟨⟨env,keep,h,fr⟩,rd,wr⟩
  exact ⟨env,keep,h,fr,rd,wr⟩

end VG.Proof.AesGcm.AArch64.Contiguous.Standalone
