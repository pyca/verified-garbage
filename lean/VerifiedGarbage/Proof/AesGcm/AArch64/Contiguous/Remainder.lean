module

public import VerifiedGarbage.Proof.AesGcm.AArch64.Contiguous.PreparedEntry
public import VerifiedGarbage.Proof.AesGcm.AArch64.Contiguous.FinalTail
public import VerifiedGarbage.Proof.AesGcm.AArch64.Stitch.Pre
import VerifiedGarbage.Proof.Gcm.AArch64.Stitch.Ok
import VerifiedGarbage.Proof.Framework.AddrArith
public import VerifiedGarbage.Proof.AesGcm.AArch64.CalleePw
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.AArch64.Exec

/-! The prepared AES and AES/SHA3 records use the same two-pointer CTR
remainder. The SHA3 record skips the groups already encrypted and hashed. -/

@[expose] public section
namespace VG.Proof.AesGcm.AArch64.Contiguous.Prepared

open VG VG.AArch64 VG.AArch64.RegUpd VG.Impl.AesGcm.AArch64
open VG.Impl.AesGcm.AArch64.Contiguous
open DirectGather.Generic (Encrypted aligned_ok)
open VG.Proof.Gcm (Ctr)
open VG.Spec.Gcm (Block)

abbrev done (n : Nat) := Stitch.cut n
abbrev tailRegs : List Reg := [.x9,.x23,.x24,.x25,.x26,.x27]

theorem done_le (n : Nat) : done n ≤ n := Stitch.cut_le n

theorem done_mod (n : Nat) : done n % 16 = 0 := Stitch.cut_mod n

structure TailArgs (n : Nat) (D O : Addr) (s t : State) : Prop extends Regs tailRegs s t where
  src : t.gpr .x23 = word D (done n)
  dst : t.gpr .x26 = word O (done n)
  start : t.gpr .x27 = word O (done n)
  len : t.gpr .x24 = BitVec.ofNat 64 (n-done n)
  cursor : t.gpr .x25 = 0

theorem remainder_ok {s : State} {n : Nat} {D O W : Addr}
    (src : s.gpr .x23 = D) (len : s.gpr .x26 = BitVec.ofNat 64 n) (hn : n < 2^64)
    (key : s.gpr .x19 = W) (rd : InRegions (s.rd++s.wr) (word W dstO) 8)
    (out : s.mem.readW (word W dstO) 64 = O) :
    WP isa (.block remainder) s (TailArgs n D O s) := by
  have dst : s.mem.read (W+320#64) 8 = O := out
  have read : InRegions (s.rd++s.wr) (W+320#64) 8 := rd
  obtain ⟨a,ra,av,rr⟩ : ∃ a, runBlock isa [.ldr .x .x27 .x19 dstO] s = some a ∧ a.gpr .x27 = O ∧ Regs [.x27] s a := by
    refine ⟨_,by arun [dstO,key,read,dst],?_⟩
    exact ⟨by simp [gpr_write],⟨by others_tac,rfl,rfl,rfl,rfl⟩⟩
  obtain ⟨b,rb,bv,br⟩ := Stitch.cut_run ((rr.others .x26 (by decide)).trans len) hn
  have b23 : b.gpr .x23 = D := (br.others _ (by decide)).trans ((rr.others _ (by decide)).trans src)
  have b26 : b.gpr .x26 = BitVec.ofNat 64 n := (br.others _ (by decide)).trans ((rr.others _ (by decide)).trans len)
  have b27 : b.gpr .x27 = O := (br.others _ (by decide)).trans av
  unfold remainder
  rw [List.append_assoc,WP.block_append_iff]
  refine WP.of_runBlock ⟨a,ra,WP.block_append_iff.mpr (WP.of_runBlock ⟨b,rb,?_⟩)⟩
  refine WP.of_runBlock ⟨_,by arun [],?_⟩
  refine ⟨⟨fun r hr => ?_,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_⟩
  · simp only [tailRegs,List.mem_cons,List.not_mem_nil,or_false,not_or] at hr
    simp only [gpr_write,hr,ite_false]
    exact (br.others r (by simp [hr])).trans (rr.others r (by simp [hr]))
  · simp only [mem_write,br.mem,rr.mem]
  · simp only [sp_write,br.sp,rr.sp]
  · simp only [rd_write,br.rd,rr.rd]
  · simp only [wr_write,br.wr,rr.wr]
  · simp [gpr_write,b23,bv,word]
  · simp [gpr_write,b27,bv,word]
  · simp [gpr_write,b27,bv,word]
  · simp [gpr_write,b26,bv,Offset.ofNat_sub_ofNat (done_le n)]
  · simp [gpr_write]

theorem TailArgs.crIn {wn n R : Nat} {Ctx St W SP D O : Addr} {s r : State}
    (p : TailArgs n D O s r) (en : Env wn Ctx St W SP s)
    (rr : VG.Proof.AesGcm.AArch64.rounds (s.gpr .x22)) (nr : (s.gpr .x22).toNat = R)
    (sd : DataOk wn St W s D n) (od : DataW wn Ctx St W s O n) (mode : BufferLayout D O n) :
    CrInG wn true Ctx St W SP r.gpr R (done n) (word D (done n)) (word O (done n)) (n-done n) r := by
  have h := done_le n
  refine ⟨en.of_regs p.toRegs,fun _ _ => rfl,?_,?_,p.src,p.len,?_,(sd.drop h).of_eq p.rd p.wr,
    (od.drop h).of_eq p.rd p.wr,mode.sub (by omega),?_⟩
  · rw [← nr]; simpa using p.others .x22 (by decide)
  · rw [← nr]; exact rr
  · rw [done_mod]; exact p.cursor
  · simpa only [BitVec.add_zero] using p.dst

theorem encrypt_remainder {wn : Nat} (v : GcmImpl) {s : State} {n R : Nat}
    {D O Ctx St W SP : Addr} {iv : Block} (L : Lay wn Ctx St W) (en : Env wn Ctx St W SP s)
    (src : s.gpr .x23 = D) (len : s.gpr .x26 = BitVec.ofNat 64 n) (rounds : VG.Proof.AesGcm.AArch64.rounds (s.gpr .x22))
    (nr : (s.gpr .x22).toNat = R)
    (sd : DataOk wn St W s D n) (od : DataW wn Ctx St W s O n) (mode : BufferLayout D O n)
    (out : s.mem.readW (word W dstO) 64 = O)
    (ctr : Ctr s.mem (St+48) (St+64) (ciphOf s.mem Ctx R) iv (done n))
    (hv : v.ctr.scratch ≤ wn-512) :
    WP isa (.seq (.block remainder) (Impl.AesGcm.AArch64.Contiguous.Tail.finalAligned v.callees)) s fun t =>
      ∃ r, TailArgs n D O s r ∧ DirectGather.Generic.EncryptedWith (Tail.terminalCounter (n-done n)) wn Ctx St W SP r.gpr R iv (done n)
        (word D (done n)) (word O (done n)) (n-done n) s.mem t ∧
        t.rd = s.rd ∧ t.wr = s.wr := by
  have h := done_le n
  obtain bounds := en.perm.hWn
  refine WP.seq ((remainder_ok src len sd.lt en.x19 (in_left (rd := s.rd)
    (in_off en.perm.w (by change 320+8 ≤ wn; omega) (by omega))) out).mono ?_)
  intro r p
  have args := p.crIn en rounds nr sd od mode
  have ci := p.mem ▸ ctr
  refine (WP.with_rdwr (Tail.finalAligned_ok L v args (done_mod ..) ci hv)).mono ?_
  intro t ⟨text,rd,wr⟩
  exact ⟨r,p,p.mem ▸ text,rd.trans p.rd,wr.trans p.wr⟩

theorem authArgs_ok {s : State} {n : Nat} {O W : Addr} (hn : n < 2^64)
    (start : s.gpr .x27 = word O (done n)) (work : s.gpr .x19 = W)
    (read : InRegions (s.rd++s.wr) (word W lenO) 8)
    (length : s.mem.readW (word W lenO) 64 = BitVec.ofNat 64 n) :
    WP isa (.block authArgs) s fun t =>
      t.gpr .x26 = BitVec.ofNat 64 n ∧ t.gpr .x23 = word O (done n) ∧
      t.gpr .x24 = BitVec.ofNat 64 (n-done n) ∧ Regs [.x9,.x23,.x24,.x26] s t := by
  have mem : s.mem.read (W+240#64) 8 = BitVec.ofNat 64 n := length
  change InRegions _ (W+240#64) 8 at read
  obtain ⟨a,ra,a23,a26,rr⟩ : ∃ a, runBlock isa [.ldr .x .x26 .x19 lenO,mov .x23 .x27] s = some a ∧
      a.gpr .x23 = word O (done n) ∧ a.gpr .x26 = BitVec.ofNat 64 n ∧ Regs [.x23,.x26] s a := by
    refine ⟨_,by arun [lenO,work,read,mem],?_⟩
    exact ⟨by simp [gpr_write,start],by simp [gpr_write],⟨by others_tac,rfl,rfl,rfl,rfl⟩⟩
  obtain ⟨b,rb,bv,br⟩ := Stitch.cut_run a26 hn
  unfold authArgs
  rw [List.append_assoc,WP.block_append_iff]
  refine WP.of_runBlock ⟨a,ra,WP.block_append_iff.mpr (WP.of_runBlock ⟨b,rb,?_⟩)⟩
  refine WP.of_runBlock ⟨_,by arun [],?_⟩
  refine ⟨?_,?_,?_,⟨fun r hr => ?_,?_,?_,?_,?_⟩⟩
  · simp [gpr_write,br.others .x26 (by decide),a26]
  · simp [gpr_write,br.others .x23 (by decide),a23]
  · simp [gpr_write,br.others .x26 (by decide),a26,bv,Offset.ofNat_sub_ofNat (done_le n)]
  · simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hr
    simp only [gpr_write,hr,ite_false]
    exact (br.others r (by simp [hr])).trans (rr.others r (by simp [hr]))
  · simp only [mem_write,br.mem,rr.mem]
  · simp only [sp_write,br.sp,rr.sp]
  · simp only [rd_write,br.rd,rr.rd]
  · simp only [wr_write,br.wr,rr.wr]

/-- Construct the GHASH call on all unstitched whole blocks of ciphertext. -/
theorem authCallArgs {wn : Nat} {s : State} {n : Nat} {Ctx St W SP O : Addr}
    {H : Block} {x : List Byte} (L : Lay wn Ctx St W) (env : Env wn Ctx St W SP s)
    (od : DataOk wn St W s O n) (start : s.gpr .x27 = word O (done n))
    (length : s.mem.readW (word W lenO) 64 = BitVec.ofNat 64 n) (hh : Spec.Gcm.blockAt s.mem (word Ctx 240) = H)
    (aligned : x.length % 16 = 0) :
    WP isa (.block authRemainder) s fun t =>
      ∃ u, Regs [.x9,.x23,.x24,.x26] s u ∧ u.gpr .x26 = BitVec.ofNat 64 n ∧
        Abs3 wn Ctx St W SP u.gpr 16 H x (word O (done n)) (n-done n) (u.gpr .x25).toNat s.mem 0 t ∧ t.mem = s.mem := by
  have hn := done_le n
  rw [authRemainder,WP.block_append_iff]
  refine (authArgs_ok od.lt start env.x19 (env.perm.wR (by decide)) length).mono ?_
  intro u ⟨n26,d23,n24,regs⟩
  have m : AbsMid wn Ctx St W SP u.gpr 16 H x (word O (done n)) (n-done n)
      (u.gpr .x25).toNat s.mem 0 u := by
    refine ⟨env.of_regs regs,fun _ _ => rfl,Nat.zero_le _,by simpa only [BitVec.add_zero] using d23,
      by simpa only [Nat.sub_zero] using n24,by simp,(od.drop hn).of_eq regs.rd regs.wr,
      regs.mem ▸ hh,?_,.inr (by simpa only [Nat.add_zero] using aligned),regs.mem ▸ Frame.refl _ _⟩
    intro ha
    simpa only [regs.mem,Spec.Aes.bytesAt,List.range_zero,List.map_nil,List.append_nil] using ha
  exact (absSeg2_mem L (.inr rfl) m).mono fun t ⟨post,mem⟩ => ⟨u,regs,n26,post,mem.trans regs.mem⟩

theorem authCall {wn : Nat} (v : GcmImpl) (g : GhashWithImpl) {s : State} {n : Nat}
    {Ctx St W SP O P : Addr} {H : Block} {x : List Byte} (L : Lay wn Ctx St W) (env : Env wn Ctx St W SP s)
    (od : DataOk wn St W s O n) (start : s.gpr .x27 = word O (done n))
    (length : s.mem.readW (word W lenO) 64 = BitVec.ofNat 64 n) (hh : Spec.Gcm.blockAt s.mem (word Ctx 240) = H)
    (aligned : x.length % 16 = 0) (pw : GhWCall s Ctx (word St 16) (word W 512) P)
    (slot : s.mem.readW (word s.sp 16) 64 = P) (read : InRegions (s.rd++s.wr) (word s.sp 16) 8) :
    let k := n-done n
    WP isa (.seq (.block authRemainder) (authBlocks v.callees g.fn)) s fun t =>
      ∃ u, Regs [.x9,.x23,.x24,.x26] s u ∧ u.gpr .x26 = BitVec.ofNat 64 n ∧
        AbsMid wn Ctx St W SP u.gpr 16 H x (word O (done n)) k (u.gpr .x25).toNat s.mem (16*(k/16)) t ∧
        k-16*(k/16) < 16 ∧ t.rd = s.rd ∧ t.wr = s.wr := by
  refine WP.seq ((WP.with_rdwr (authCallArgs L env od start length hh aligned)).mono ?_)
  intro a ⟨⟨u,r,n26,h,mem⟩,rd,wr⟩
  have sp := h.env.sp.trans env.sp.symm
  have p : GhWCall a Ctx (word St 16) (word W 512) P :=
    ⟨by rw [rd,wr]; exact pw.reads,pw.yp,pw.sp,mem ▸ pw.repr⟩
  have run : WP isa (authBlocks v.callees g.fn) a (GhPost a (word Ctx 240) (word St 16)
      (word (word O (done n)) 0) (word W 512) ((n-done n-0)/16)) := by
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
